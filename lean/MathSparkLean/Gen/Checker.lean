/-!
# Generic certificate checker (any number of vertices `n ≤ 64`)

Plain `Nat`/`Bool` code built from kernel-accelerated primitives (`Nat.land`, `Nat.ble`, …)
so that `decide +kernel` runs it quickly. The graph is a packed adjacency matrix `A`: row `v`
is `(A >>> (n * v)) % 2 ^ n`. Vertex sets are bitmasks.

`certSearch` explores sets `S` with `inc ⊆ S ⊆ avail`, `|S| = s`, looking for an induced
`d`-regular subgraph: every included `v` needs exactly `d` neighbours and `s - 1 - d`
non-neighbours in `S`, each bounded below via `inc` and above via `avail`. The branching
vertices are not computed here: they are read from a certificate `cert` (6 bits per branching
node, preorder), produced outside Lean by `scripts/gencert.c`. Soundness (`Soundness.lean`)
holds for any certificate; a bad one only makes the check fail.
-/

namespace MathSpark.Gen

def row (n A v : Nat) : Nat := Nat.mod (Nat.shiftRight A (Nat.mul n v)) (Nat.pow 2 n)

/-- Non-neighbours of `v` other than `v`, among vertices `< n`. -/
def comp (n A v : Nat) : Nat :=
  Nat.xor (Nat.sub (Nat.pow 2 n) 1) (Nat.lor (row n A v) (Nat.pow 2 v))

/-- `Nat.testBit` written with primitives only. -/
def tb (m v : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m v) 1) 1

/-- Bit counts of all bytes, 4 bits per entry. -/
def byteTable : Nat :=
  95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224

def pc8 (b : Nat) : Nat := Nat.mod (Nat.shiftRight byteTable (Nat.mul 4 b)) 16

/-- Set bits among the lowest `8 * b` bits of `x`, one byte (table lookup) at a time. -/
def pcBytes (b x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih x => Nat.add (pc8 (Nat.mod x 256)) (ih (Nat.shiftRight x 8))) b x

/-- Set bits among the lowest `n` bits of `m`. -/
def pcN (n m : Nat) : Nat := pcBytes (Nat.add (Nat.div n 8) 1) (Nat.mod m (Nat.pow 2 n))

/-- Index of the lowest set bit (only used to choose which vertex to test next). -/
def lowIdx (m : Nat) : Nat := Nat.log2 (Nat.xor m (Nat.land m (Nat.sub m 1)))

/-- Pruning test for vertex `v` (vacuous unless `v < n` is included). -/
def okV (n A s d inc avail v : Nat) : Bool :=
  Nat.ble n v || !tb inc v ||
    (Nat.ble (pcN n (Nat.land (row n A v) inc)) d &&
     Nat.ble d (pcN n (Nat.land (row n A v) avail)) &&
     Nat.ble (Nat.add (pcN n (Nat.land (comp n A v) inc)) (Nat.add d 1)) s &&
     Nat.ble s (Nat.add (pcN n (Nat.land (comp n A v) avail)) (Nat.add d 1)))

/-- `okV` for the set bits of `rem`, lowest first (at most `k` of them). -/
def okLoop (n A s d inc avail k rem : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih rem => Nat.beq rem 0 ||
      (okV n A s d inc avail (lowIdx rem) && ih (Nat.xor rem (Nat.pow 2 (lowIdx rem))))) k rem

/-- `false` means no admissible `S` exists. -/
def ok (n A s d inc avail : Nat) : Bool :=
  Nat.ble (pcN n inc) s && Nat.ble s (pcN n avail) && okLoop n A s d inc avail n inc

/-- One search node. `rec` is the search one level down. The result `r` codes the outcome:
`0` = failed, `c + 1` = passed with remaining certificate `c`. -/
def node (rec : Nat → Nat → Nat → Nat) (n A s d inc avail cert : Nat) : Nat :=
  cond (ok n A s d inc avail)
    (cond (Nat.beq (Nat.xor avail (Nat.land avail inc)) 0) 0
      (Nat.casesOn (motive := fun _ => Nat)
        (rec (Nat.lor inc (Nat.pow 2 (Nat.mod cert 64))) avail (Nat.div cert 64)) 0
        (fun c => rec inc (Nat.xor avail (Nat.pow 2 (Nat.mod cert 64))) c)))
    (Nat.add cert 1)

def certSearch (n A s d fuel inc avail cert : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0)
    (fun _ ih inc avail cert => node ih n A s d inc avail cert) fuel inc avail cert

end MathSpark.Gen
