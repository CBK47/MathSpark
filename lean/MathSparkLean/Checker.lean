import MathSparkLean.Witness

/-!
# A branch-and-bound checker over bitmasks

Plain `Nat`/`Bool` code that the kernel evaluates with its built-in GMP arithmetic.
Vertex sets are bitmasks: bit `j` of `m` set means vertex `j`.

`search fuel d inc avail` explores vertex sets `S` with `inc ⊆ S ⊆ avail` and returns `true`
only if none of them is an induced `d`-regular set with at least 7 vertices. Which vertex it
branches on is a heuristic (`pick`); soundness (`Soundness.lean`) does not depend on it.

Loops are written with `Nat.rec` directly: the kernel reduces that far faster than the
`brecOn` encoding of structural recursion. The `implemented_by` twins only make `#eval`
work; the kernel never sees them.
-/

namespace MathSpark

/-- Row `v` of the witness adjacency matrix, as a bitmask. -/
def row (v : Nat) : Nat := (adjPacked >>> (31 * v)) % 2 ^ 31

def popcImpl : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => m % 2 + popcImpl k (m / 2)

/-- Number of set bits among the lowest `k` bits of `m`. -/
@[implemented_by popcImpl]
def popc (k m : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih m => m % 2 + ih (m / 2)) k m

/-- Bit counts of all bytes, 4 bits per entry: entry `b` is the number of set bits of `b`. -/
def byteTable : Nat :=
  95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224

/-- Number of set bits of a byte `b < 256`, by table lookup. -/
def pc8 (b : Nat) : Nat := (byteTable >>> (4 * b)) % 16

/-- Number of set bits among the lowest 31 bits of `m` (equal to `popc 31 m`, see
`Soundness.lean`), four table lookups instead of a 31-step loop. -/
def pc31 (m : Nat) : Nat :=
  pc8 (m % 256) + pc8 ((m >>> 8) % 256) + pc8 ((m >>> 16) % 256) + pc8 ((m >>> 24) % 128)

/-- Index of the lowest set bit of `m` (0 if `m = 0`). Only the heuristic uses it, so it
needs no correctness proof; `Nat.log2` is evaluated natively by the kernel. -/
def lowIdx (m : Nat) : Nat := Nat.log2 (m ^^^ (m &&& (m - 1)))

/-- Pruning test for one vertex `v`: if `v` is included then `deg(v, inc) ≤ d ≤ deg(v, avail)`. -/
def okV (d inc avail v : Nat) : Bool :=
  !inc.testBit v ||
    (decide (pc31 (row v &&& inc) ≤ d) && decide (d ≤ pc31 (row v &&& avail)))

def okLoopImpl (d inc avail : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => okV d inc avail (31 - (k + 1)) && okLoopImpl d inc avail k

/-- `okV` for the vertices `31 - k, …, 30`. -/
@[implemented_by okLoopImpl]
def okLoop (d inc avail k : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => okV d inc avail (31 - (k + 1)) && ih) k

/-- `false` means no admissible `S` can be `d`-regular with at least 7 vertices. -/
def ok (d inc avail : Nat) : Bool :=
  decide (7 ≤ pc31 avail) && okLoop d inc avail 31

/-- One step of the heuristic: score included vertex `v` (lower is more constrained). -/
def pickStep (d inc und v : Nat) (best : Nat × Nat) : Nat × Nat :=
  let un := row v &&& und
  if un != 0 then
    let need := d - pc31 (row v &&& inc)
    let slack := pc31 un - need
    let sc := if need == 0 || slack == 0 then 0 else min slack need + 1
    if sc < best.1 then (sc, lowIdx un) else best
  else best

def pickLoopImpl (d inc und : Nat) : Nat → Nat → Nat × Nat → Nat × Nat
  | 0, _, best => best
  | k + 1, rem, best =>
    if rem == 0 then best else
      let v := lowIdx rem
      pickLoopImpl d inc und k (rem ^^^ 2 ^ v) (pickStep d inc und v best)

/-- Runs `pickStep` over the set bits of `rem`, lowest first (at most `k` of them). -/
@[implemented_by pickLoopImpl]
def pickLoop (d inc und k rem : Nat) (best : Nat × Nat) : Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat × Nat → Nat × Nat) (fun _ b => b)
    (fun _ ih rem b =>
      if rem == 0 then b else
        let v := lowIdx rem
        ih (rem ^^^ 2 ^ v) (pickStep d inc und v b)) k rem best

/-- Heuristic branching vertex: the lowest undecided neighbour of the most constrained
included vertex, else the lowest undecided vertex. -/
def pick (d inc und : Nat) : Nat :=
  let b := pickLoop d inc und 31 inc (100, 31)
  if b.1 == 100 then lowIdx und else b.2

/-- One search node, given the results `rec` of the two recursive calls. -/
def node (rec : Nat → Nat → Bool) (d inc avail : Nat) : Bool :=
  !ok d inc avail ||
    (let und := avail ^^^ (avail &&& inc)
     und != 0 &&
       (let u := pick d inc und
        rec (inc ||| 2 ^ u) avail && rec inc (avail ^^^ 2 ^ u)))

def searchImpl : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | f + 1, d, inc, avail => node (searchImpl f d) d inc avail

/-- `true` means: no `S` with `inc ⊆ S ⊆ avail` and `|S| ≥ 7` is an induced `d`-regular set. -/
@[implemented_by searchImpl]
def search (fuel d inc avail : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih inc avail => node ih d inc avail) fuel inc avail

/-- The check for one degree `d`, from the root (nothing included, everything available). -/
def checkDeg (d : Nat) : Bool := search 32 d 0 (2 ^ 31 - 1)

end MathSpark

namespace MathSpark

/-- Glue for splitting one search into separately checked subtrees: a node whose two
children (for the branching vertex `u` that `pick` chooses) both pass, passes. -/
theorem search_split (f d inc avail u : Nat)
    (hu : pick d inc (avail ^^^ (avail &&& inc)) = u)
    (hund : (avail ^^^ (avail &&& inc) != 0) = true)
    (h1 : search f d (inc ||| 2 ^ u) avail = true)
    (h2 : search f d inc (avail ^^^ 2 ^ u) = true) :
    search (f + 1) d inc avail = true := by
  show node (search f d) d inc avail = true
  simp only [node, hu, hund, h1, h2, Bool.and_self, Bool.or_true]

end MathSpark
