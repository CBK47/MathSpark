// Build on GB10: nvcc -O3 -arch=sm_121 regcheck-gpu.cu -o regcheck-gpu-core
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <cerrno>
#include <chrono>
using U = unsigned long long;
constexpr int N = 63;
__constant__ U adj[62];
struct Counts { U visited[N], hist[N*N], sum; };
#define CUDA(call) do { cudaError_t e = (call); if (e != cudaSuccess) { \
    fprintf(stderr, "%s: %s\n", #call, cudaGetErrorString(e)); exit(3); } } while (0)

__global__ void enumerate(U start, U end, int k, Counts *out) {
    __shared__ U visited[N];
    if (threadIdx.x < N) visited[threadIdx.x] = 0;
    __syncthreads();
    // Each lane owns 256 consecutive masks: only their low eight bits vary.
    U first = start + ((U)blockIdx.x * blockDim.x + threadIdx.x) * 256;
    U last = first + 256 < end ? first + 256 : end;
    unsigned counts[9] = {};
    int high = __popcll(first >> 8);
    U sum = 0;
    for (U S = first; S < last; ++S) {
        int low = __popcll(S & 255), size = high + low;
        counts[low]++;
        sum += S;
        if (size < k) continue;
        U members = S;
        int u = __ffsll(members) - 1;
        members &= members - 1;
        int degree = __popcll(adj[u] & S);
        bool regular = true;
        while (members) {
            u = __ffsll(members) - 1;
            members &= members - 1;
            if (__popcll(adj[u] & S) != degree) { regular = false; break; }
        }
        if (regular) atomicAdd(&out->hist[size*N + degree], 1ULL);
    }
    for (int i = 0; i < 9; ++i)
        if (counts[i]) atomicAdd(&visited[high+i], (U)counts[i]);
    for (int shift = 16; shift; shift >>= 1)
        sum += __shfl_down_sync(0xffffffff, sum, shift);
    if ((threadIdx.x & 31) == 0) atomicAdd(&out->sum, sum);
    __syncthreads();
    if (threadIdx.x < N) atomicAdd(&out->visited[threadIdx.x], visited[threadIdx.x]);
}

static U number(const char *s) {
    char *end; errno = 0; U value = strtoull(s, &end, 10);
    if (errno || *end || !*s || *s == '-') { fprintf(stderr, "bad number\n"); exit(2); }
    return value;
}
int main(int argc, char **argv) {
    if (argc != 5) return 2;
    U m = number(argv[1]), k = number(argv[2]), bits = number(argv[3]), next = number(argv[4]);
    if (m < 1 || m > 62 || k < 1 || k > 63 || bits < 8 || bits > 32) return 2;
    U rows[62] = {}, end = 1ULL << m, chunk = 1ULL << bits;
    if (next > (end + chunk - 1) / chunk) return 2;
    for (U u = 0; u < m; ++u)
        if (scanf("%llu", &rows[u]) != 1 || rows[u] >= end || (rows[u] & (1ULL << u))) return 2;
    for (U u = 0; u < m; ++u) for (U v = 0; v < m; ++v)
        if (((rows[u] >> v) & 1) != ((rows[v] >> u) & 1)) return 2;
    CUDA(cudaSetDeviceFlags(cudaDeviceScheduleBlockingSync));
    CUDA(cudaMemcpyToSymbol(adj, rows, sizeof(rows)));
    Counts *device, host;
    CUDA(cudaMalloc(&device, sizeof(Counts)));
    for (U start = next * chunk; start < end; start += chunk) {
        U stop = start + chunk < end ? start + chunk : end;
        CUDA(cudaMemset(device, 0, sizeof(Counts)));
        auto t = std::chrono::steady_clock::now();
        enumerate<<<(stop-start+65535)/65536, 256>>>(start, stop, k, device);
        CUDA(cudaGetLastError());
        CUDA(cudaMemcpy(&host, device, sizeof(Counts), cudaMemcpyDeviceToHost));
        double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count();
        printf("{\"chunk\":%llu,\"seconds\":%.9f,\"sum\":%llu,\"visited\":[", start/chunk, seconds, host.sum);
        for (U s = 0; s <= m; ++s) printf("%s%llu", s ? "," : "", host.visited[s]);
        printf("],\"hist\":[");
        bool comma = false;
        for (U s = k; s <= m; ++s) for (U d = 0; d < s; ++d) if (host.hist[s*N+d]) {
            printf("%s[%llu,%llu,%llu]", comma ? "," : "", s, d, host.hist[s*N+d]); comma = true;
        }
        puts("]}"); fflush(stdout);
    }
    CUDA(cudaFree(device));
}
