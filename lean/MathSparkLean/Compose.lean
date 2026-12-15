import MathSparkLean.Theory

/-!
# Lexicographic products and the composition lemma

`lex G K` is the lexicographic product `G[K]` on `V × W`: `(v, w)` and `(v', w')` are adjacent
when `v ~ v'` in `G`, or `v = v'` and `w ~ w'` in `K`.

* `card_filter_lex_adj`: the degree identity (1) of Lemma B in
  `research/erdos82/science/LEMMAS-walkthrough.md`: the degree of `(v, w)` inside `S` is the
  degree of `w` inside the fibre of `S` over `v`, plus the number of points of `S` lying over
  `G`-neighbours of `v`.
* `isRegularInduced_lex_iff`: Lemma B for `G[K]`.
* `CapLE G c`: every induced regular subgraph of `G` has at most `c` vertices.
* `lex_numbers`: the arithmetic shadow of a regular set of `G[K]` used by the multiplier proofs.
* `capLE_transfer`: a cap bound for `H[K]` in terms of one for `K` turns non-instances of
  `ErdosProp` for `k` into non-instances for the product.

The lemma is the standard degree count for a substitution (credit: Dyson and McKay,
arXiv:2604.08215v3, Lemma 4.1, and the MathSpark notes cited above).
-/

namespace MathSpark

open Finset Classical

variable {V W : Type*}

/-- The lexicographic product `G[K]`. -/
def lex (G : SimpleGraph V) (K : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ K.Adj p.2 q.2)
  symm := ⟨fun _ _ h => Or.imp (fun h => h.symm) (fun h => ⟨h.1.symm, h.2.symm⟩) h⟩
  loopless := ⟨fun _ h => h.elim (G.loopless.irrefl _) (fun h => K.loopless.irrefl _ h.2)⟩

/-- The fibre of `S ⊆ V × W` over `v`. -/
noncomputable def fib (S : Finset (V × W)) (v : V) : Finset W :=
  (S.filter (fun p => p.1 = v)).image Prod.snd

@[simp] lemma mem_fib {S : Finset (V × W)} {v : V} {w : W} : w ∈ fib S v ↔ (v, w) ∈ S := by
  constructor
  · rintro h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    obtain ⟨hpS, rfl⟩ := mem_filter.mp hp
    exact hpS
  · intro h
    exact mem_image.mpr ⟨(v, w), mem_filter.mpr ⟨h, rfl⟩, rfl⟩

lemma card_fib (S : Finset (V × W)) (v : V) :
    (fib S v).card = (S.filter (fun p => p.1 = v)).card := by
  apply card_image_of_injOn
  intro p hp q hq h
  have hp' := (mem_filter.mp hp).2
  have hq' := (mem_filter.mp hq).2
  exact Prod.ext (hp'.trans hq'.symm) h

/-- Degree identity (1) of Lemma B. -/
lemma card_filter_lex_adj (G : SimpleGraph V) (K : SimpleGraph W) (S : Finset (V × W)) (p : V × W) :
    (S.filter ((lex G K).Adj p)).card =
      ((fib S p.1).filter (K.Adj p.2)).card + (S.filter (fun q => G.Adj p.1 q.1)).card := by
  classical
  have hsplit : S.filter ((lex G K).Adj p) =
      S.filter (fun q => p.1 = q.1 ∧ K.Adj p.2 q.2) ∪ S.filter (fun q => G.Adj p.1 q.1) := by
    ext q; simp only [mem_union, mem_filter]; simp only [lex]; tauto
  have hdisj : Disjoint (S.filter (fun q => p.1 = q.1 ∧ K.Adj p.2 q.2))
      (S.filter (fun q => G.Adj p.1 q.1)) := by
    rw [disjoint_filter]
    rintro q - ⟨h, -⟩ h'
    exact G.loopless.irrefl _ (h ▸ h')
  rw [hsplit, card_union_of_disjoint hdisj]
  congr 1
  rw [show (fib S p.1).filter (K.Adj p.2) =
      (S.filter (fun q => p.1 = q.1 ∧ K.Adj p.2 q.2)).image Prod.snd by
    ext w
    simp only [mem_filter, mem_fib, mem_image]
    constructor
    · rintro ⟨h, hK⟩; exact ⟨(p.1, w), ⟨h, rfl, hK⟩, rfl⟩
    · rintro ⟨q, ⟨hq, h, hK⟩, rfl⟩; exact ⟨h ▸ hq, hK⟩]
  symm
  apply card_image_of_injOn
  intro q hq r hr h
  exact Prod.ext (((mem_filter.mp hq).2.1).symm.trans (mem_filter.mp hr).2.1) h

/-- Lemma B for lexicographic products: `S` is regular in `G[K]` exactly when some `D` is,
at every point `(v, w)` of `S`, the degree of `w` inside the fibre over `v` plus the number of
points of `S` over `G`-neighbours of `v`. In particular every fibre is regular in `K`
(`IsRegularInduced.fibre`), with degree `D` minus the weighted neighbour count. -/
theorem isRegularInduced_lex_iff (G : SimpleGraph V) (K : SimpleGraph W) (S : Finset (V × W)) :
    IsRegularInduced (lex G K) S ↔ ∃ D : ℕ, ∀ v, ∀ w ∈ fib S v,
      ((fib S v).filter (K.Adj w)).card + (S.filter (fun q => G.Adj v q.1)).card = D := by
  classical
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨D, fun v w hw => ?_⟩
    have := hD (v, w) (mem_fib.mp hw)
    rw [card_filter_lex_adj] at this
    convert this
  · rintro ⟨D, hD⟩
    refine ⟨D, fun p hp => ?_⟩
    rw [card_filter_lex_adj]
    have := hD p.1 p.2 (mem_fib.mpr hp)
    convert this

/-- Every fibre of a regular set of `G[K]` is regular in `K`. -/
theorem IsRegularInduced.fibre {G : SimpleGraph V} {K : SimpleGraph W} {S : Finset (V × W)}
    (h : IsRegularInduced (lex G K) S) (v : V) : IsRegularInduced K (fib S v) := by
  classical
  obtain ⟨D, hD⟩ := (isRegularInduced_lex_iff G K S).mp h
  refine ⟨D - (S.filter (fun q => G.Adj v q.1)).card, fun w hw => ?_⟩
  have := hD v w hw
  convert (by omega : ((fib S v).filter (K.Adj w)).card =
    D - (S.filter (fun q => G.Adj v q.1)).card)

/-- `G` has no induced regular subgraph on more than `c` vertices. -/
def CapLE (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∀ S : Finset V, IsRegularInduced G S → S.card ≤ c

/-- The numbers behind a regular set of `G[K]` when `K` has cap at most `c`: fibre sizes
`s v ≤ c`, and for each nonempty fibre an internal degree `d < s v` with
`d + (weighted G-neighbour count) = D`. -/
theorem lex_numbers [Fintype V]
    (G : SimpleGraph V) (K : SimpleGraph W) {c : ℕ} (hK : CapLE K c)
    {S : Finset (V × W)} (hS : IsRegularInduced (lex G K) S) :
    S.card = ∑ v, (S.filter (fun p => p.1 = v)).card ∧ ∃ D : ℕ, ∀ v, (S.filter (fun p => p.1 = v)).card = 0 ∨
      ((S.filter (fun p => p.1 = v)).card ≤ c ∧
        ∃ d, d < (S.filter (fun p => p.1 = v)).card ∧
          d + ∑ u, (if G.Adj v u then (S.filter (fun p => p.1 = u)).card else 0) = D) := by
  classical
  obtain ⟨D, hD⟩ := (isRegularInduced_lex_iff G K S).mp hS
  refine ⟨card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _),
    D, fun v => ?_⟩
  rcases (fib S v).eq_empty_or_nonempty with h | ⟨w, hw⟩
  · left; rw [← card_fib, h, card_empty]
  right
  rw [← card_fib]
  refine ⟨hK _ (hS.fibre v), ((fib S v).filter (K.Adj w)).card, ?_, ?_⟩
  · apply card_lt_card
    refine filter_ssubset.mpr ⟨w, hw, K.loopless.irrefl w⟩
  · have := hD v w hw
    rw [← this]
    congr 1
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun u _ => ?_
    split_ifs with hu
    · congr 1; ext q; simp only [mem_filter, and_assoc]
      constructor
      · intro h; exact ⟨h.1, h.2 ▸ hu, h.2⟩
      · intro h; exact ⟨h.1, h.2.2⟩
    · symm
      rw [card_eq_zero, filter_eq_empty_iff]
      intro q hq hqu
      exact hu (hqu ▸ (mem_filter.mp hq).2)

/-- Pulling back along an equivalence preserves cap bounds. -/
lemma CapLE.comap {V' : Type*} {G : SimpleGraph V} {c : ℕ} (h : CapLE G c) (e : V' ≃ V) :
    CapLE (G.comap e.toEmbedding) c := by
  classical
  intro S hS
  obtain ⟨d, hd⟩ := hS
  have : IsRegularInduced G (S.map e.toEmbedding) := by
    refine ⟨d, fun x hx => ?_⟩
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
    rw [← hd v hv, filter_map, card_map]
    congr 1
  simpa using h _ this

/-- A graph on `Fin n` with cap at most `c` refutes `ErdosProp (c + 1) n`, and conversely. -/
lemma not_erdosProp_iff {c n : ℕ} :
    ¬ ErdosProp (c + 1) n ↔ ∃ G : SimpleGraph (Fin n), CapLE G c := by
  unfold ErdosProp CapLE
  push Not
  refine exists_congr fun G => ⟨fun h S hS => ?_, fun h S hc hS => ?_⟩
  · by_contra hc; exact h S (by omega) hS
  · have := h S hS; omega

/-- A witness graph gives a lower bound on `erdosG`. -/
lemma le_erdosG_of_not {k n : ℕ} (h : ¬ ErdosProp k n) : (n + 1 : ℕ∞) ≤ erdosG k := by
  refine le_iInf₂ fun m hm => ?_
  by_contra hlt
  push Not at hlt
  have h1 : ((m : ℕ) : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by push_cast; exact hlt
  have : m ≤ n := by have := (Nat.cast_lt (α := ℕ∞)).mp h1; omega
  exact h (hm.mono this)

/-- A multiplier: if every `K` with cap at most `c` gives `H[K]` cap at most `ρ c`, then
`¬ ErdosProp (c + 1) n` implies `¬ ErdosProp (ρ c + 1) (|H| n)`. -/
theorem not_erdosProp_lex {p ρ : ℕ} (H : SimpleGraph (Fin p))
    (hH : ∀ {W : Type} (K : SimpleGraph W) (c : ℕ), CapLE K c →
      CapLE (lex H K) (ρ * c))
    {c n : ℕ} (h : ¬ ErdosProp (c + 1) n) : ¬ ErdosProp (ρ * c + 1) (p * n) := by
  classical
  obtain ⟨K, hK⟩ := not_erdosProp_iff.mp h
  exact not_erdosProp_iff.mpr ⟨_, (hH K c hK).comap finProdFinEquiv.symm⟩

/-- `¬ ErdosProp 2 1`: the one-vertex graph has cap 1. -/
lemma not_erdosProp_two_one : ¬ ErdosProp (0 + 1 + 1) 1 := by
  rw [not_erdosProp_iff]
  exact ⟨⊥, fun S _ => by simpa using S.card_le_univ⟩

/-- The tower: a multiplier `H` on `p` vertices with ratio `ρ` gives
`G(ρ^t + 1) ≥ p^t + 1` for every `t`. -/
theorem erdosG_pow_of_multiplier {p ρ : ℕ} (H : SimpleGraph (Fin p))
    (hH : ∀ {W : Type} (K : SimpleGraph W) (c : ℕ), CapLE K c →
      CapLE (lex H K) (ρ * c)) (t : ℕ) :
    ((p ^ t + 1 : ℕ) : ℕ∞) ≤ erdosG (ρ ^ t + 1) := by
  have : ¬ ErdosProp (ρ ^ t + 1) (p ^ t) := by
    induction t with
    | zero => simpa using not_erdosProp_two_one
    | succ t ih =>
      rw [pow_succ', pow_succ']
      exact not_erdosProp_lex H hH ih
  simpa using le_erdosG_of_not this

/-- The step form: `G(k + 1) ≥ m + 1` implies `G(ρ k + 1) ≥ p m + 1`. -/
theorem erdosG_step_of_multiplier {p ρ : ℕ} (H : SimpleGraph (Fin p))
    (hH : ∀ {W : Type} (K : SimpleGraph W) (c : ℕ), CapLE K c →
      CapLE (lex H K) (ρ * c)) {k m : ℕ} (h : ((m + 1 : ℕ) : ℕ∞) ≤ erdosG (k + 1)) :
    ((p * m + 1 : ℕ) : ℕ∞) ≤ erdosG (ρ * k + 1) := by
  have hm : ¬ ErdosProp (k + 1) m := fun hm => by
    have := (iInf₂_le m hm : erdosG (k + 1) ≤ m)
    have := h.trans this
    norm_cast at this; omega
  exact le_erdosG_of_not (not_erdosProp_lex H hH hm)

end MathSpark
