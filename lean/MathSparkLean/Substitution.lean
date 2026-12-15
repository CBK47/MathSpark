import MathSparkLean.Compose

/-!
# Lemma B for substitutions with different modules (profile form)

A flat graph `F` on `V`, a set `U` of vertices, a part map `π : V → ι` and a template graph `T`
on `ι` with `IsModularOn F U π T`: two vertices of `U` in different parts are adjacent exactly
when their parts are adjacent in `T`. So `F` restricted to `U` is `T[F_1, ..., F_t]` with
module `F_i` on `U ∩ π⁻¹ i`, and the modules may all differ. Working relative to `U` lets
substitutions nest: a module of one level is the `U` of the next.

* `card_filter_adj_eq_of_modular`: degree identity (1) of Lemma B.
* `ProfLE F U P`: every nonempty `d`-regular `S ⊆ U` has `(|S|, d) ∈ P` (a profile superset).
* `subst_numbers`: a `D`-regular `S ⊆ U` has `|S| = ∑ s_i` and, for every `i`, either
  `s_i = 0` or `e_i ≤ D` and `(s_i, D - e_i) ∈ P i`, where `s_i = |S ∩ part i|` and
  `e_i = ∑_{j ~ i} s_j` (Lemma B, necessity, with any supersets of the module profiles).
* `isRegularInduced_of_parts`: the converse (Lemma B, sufficiency): sets chosen independently in
  the parts, with the degree equations, form a regular set.
* `profLE_subst`, `capLE_subst`: the composed profile, and the cap bound, as checkable
  conditions on size vectors; `profLE_subst` feeds the next level of a substitution tree.

Credits: the standard substitution degree count (Dyson and McKay, arXiv:2604.08215v3,
Lemma 4.1); LEMMAS-walkthrough.md, Lemma B and Remark 3 (monotonicity).
-/

namespace MathSpark

open Finset Classical

variable {V ι : Type*}

/-- `F` on `U` is a substitution into `T` along the parts of `π`. -/
def IsModularOn (F : SimpleGraph V) (U : Set V) (π : V → ι) (T : SimpleGraph ι) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, π u ≠ π v → (F.Adj u v ↔ T.Adj (π u) (π v))

/-- The part of `S` over `i`. -/
noncomputable def part (π : V → ι) (S : Finset V) (i : ι) : Finset V := S.filter (fun v => π v = i)

/-- The weighted template-neighbour count `e_i = ∑_{j ~ i} s_j`. -/
noncomputable def nbrWeight [Fintype ι] (T : SimpleGraph ι) (s : ι → ℕ) (i : ι) : ℕ :=
  ∑ j, if T.Adj i j then s j else 0

/-- `P` contains the profile of `F` on `U`: every nonempty `d`-regular `S ⊆ U` has
`(|S|, d) ∈ P`. -/
def ProfLE (F : SimpleGraph V) (U : Set V) (P : Set (ℕ × ℕ)) : Prop :=
  ∀ S : Finset V, (∀ v ∈ S, v ∈ U) → S.Nonempty → ∀ d : ℕ,
    (∀ v ∈ S, (S.filter (F.Adj v)).card = d) → (S.card, d) ∈ P

lemma card_eq_sum_part [Fintype ι] (π : V → ι) (S : Finset V) :
    S.card = ∑ i, (part π S i).card :=
  card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => mem_univ _)

/-- Degree identity (1) of Lemma B. -/
lemma card_filter_adj_eq_of_modular [Fintype ι] {F : SimpleGraph V} {U : Set V} {π : V → ι}
    {T : SimpleGraph ι} (hmod : IsModularOn F U π T) {S : Finset V} (hSU : ∀ v ∈ S, v ∈ U)
    {v : V} (hv : v ∈ U) :
    (S.filter (F.Adj v)).card = ((part π S (π v)).filter (F.Adj v)).card +
      nbrWeight T (fun j => (part π S j).card) (π v) := by
  have hsplit : S.filter (F.Adj v) =
      S.filter (fun u => π u = π v ∧ F.Adj v u) ∪ S.filter (fun u => T.Adj (π v) (π u)) := by
    ext u
    simp only [mem_union, mem_filter]
    constructor
    · rintro ⟨hu, h⟩
      by_cases hp : π u = π v
      · exact Or.inl ⟨hu, hp, h⟩
      · exact Or.inr ⟨hu, (hmod v hv u (hSU u hu) (Ne.symm hp)).mp h⟩
    · rintro (⟨hu, -, h⟩ | ⟨hu, h⟩)
      · exact ⟨hu, h⟩
      · refine ⟨hu, (hmod v hv u (hSU u hu) ?_).mpr h⟩
        rintro hp; rw [hp] at h; exact T.loopless.irrefl _ h
  have hdisj : Disjoint (S.filter (fun u => π u = π v ∧ F.Adj v u))
      (S.filter (fun u => T.Adj (π v) (π u))) := by
    rw [disjoint_filter]
    rintro u - ⟨hp, -⟩ h
    rw [hp] at h; exact T.loopless.irrefl _ h
  rw [hsplit, card_union_of_disjoint hdisj, part, filter_filter, nbrWeight]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · congr 1; ext u; simp only [mem_filter, part]
    constructor
    · intro h; exact ⟨h.1.1, h.2⟩
    · intro h; exact ⟨⟨h.1, h.2 ▸ hj⟩, h.2⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu hj'
    exact hj (hj' ▸ (mem_filter.mp hu).2)

/-- Lemma B, necessity, in profile form: the numbers behind a regular set of a substitution. -/
theorem subst_numbers [Fintype ι] {F : SimpleGraph V} {U : Set V} {π : V → ι}
    {T : SimpleGraph ι} (hmod : IsModularOn F U π T) {P : ι → Set (ℕ × ℕ)}
    (hP : ∀ i, ProfLE F (U ∩ {v | π v = i}) (P i)) {S : Finset V} (hSU : ∀ v ∈ S, v ∈ U)
    {D : ℕ} (hS : ∀ v ∈ S, (S.filter (F.Adj v)).card = D) :
    S.card = ∑ i, (part π S i).card ∧ ∀ i, (part π S i).card = 0 ∨
      (nbrWeight T (fun j => (part π S j).card) i ≤ D ∧
        ((part π S i).card, D - nbrWeight T (fun j => (part π S j).card) i) ∈ P i) := by
  refine ⟨card_eq_sum_part π S, fun i => ?_⟩
  rcases (part π S i).eq_empty_or_nonempty with h | hne
  · left; rw [h, card_empty]
  right
  have hmem : ∀ v ∈ part π S i, v ∈ S ∧ π v = i := fun v hv => mem_filter.mp hv
  have hdeg : ∀ v ∈ part π S i, ((part π S i).filter (F.Adj v)).card +
      nbrWeight T (fun j => (part π S j).card) i = D := by
    intro v hv
    obtain ⟨hvS, rfl⟩ := hmem v hv
    rw [← hS v hvS, card_filter_adj_eq_of_modular hmod hSU (hSU v hvS)]
  obtain ⟨w, hw⟩ := hne
  refine ⟨by have := hdeg w hw; omega, ?_⟩
  refine hP i _ (fun v hv => ⟨hSU v (hmem v hv).1, (hmem v hv).2⟩) ⟨w, hw⟩ _ fun v hv => ?_
  have := hdeg v hv; omega

/-- Lemma B, sufficiency: sets `R i` in the parts, with internal degree `d_i` and
`d_i + e_i = D`, together form a `D`-regular set. -/
theorem isRegularInduced_of_parts [Fintype ι] {F : SimpleGraph V} {U : Set V} {π : V → ι}
    {T : SimpleGraph ι} (hmod : IsModularOn F U π T) (R : ι → Finset V)
    (hRU : ∀ i, ∀ v ∈ R i, v ∈ U ∧ π v = i) {D : ℕ}
    (hdeg : ∀ i, ∀ v ∈ R i, ((R i).filter (F.Adj v)).card +
      nbrWeight T (fun j => (R j).card) i = D) :
    IsRegularInduced F (univ.biUnion R) := by
  set S := univ.biUnion R
  have hpart : ∀ i, part π S i = R i := by
    intro i; ext v
    simp only [part, mem_filter, S, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩; rwa [(hRU j v hj).2]
    · intro hv; exact ⟨⟨i, hv⟩, (hRU i v hv).2⟩
  have hSU : ∀ v ∈ S, v ∈ U := by
    intro v hv
    obtain ⟨j, -, hj⟩ := mem_biUnion.mp hv
    exact (hRU j v hj).1
  refine ⟨D, fun v hv => ?_⟩
  obtain ⟨j, -, hj⟩ := mem_biUnion.mp hv
  rw [card_filter_adj_eq_of_modular hmod hSU (hSU v hv), (hRU j v hj).2, hpart]
  simp only [hpart]
  exact hdeg j v hj

/-- The composed profile, for the next level of a substitution tree: if every admissible size
vector lands in `Q`, then `Q` contains the profile of `F` on `U`. -/
theorem profLE_subst [Fintype ι] {F : SimpleGraph V} {U : Set V} {π : V → ι}
    {T : SimpleGraph ι} (hmod : IsModularOn F U π T) {P : ι → Set (ℕ × ℕ)}
    (hP : ∀ i, ProfLE F (U ∩ {v | π v = i}) (P i)) {Q : Set (ℕ × ℕ)}
    (hQ : ∀ (s : ι → ℕ) (D : ℕ), (∃ i, s i ≠ 0) →
      (∀ i, s i = 0 ∨ (nbrWeight T s i ≤ D ∧ (s i, D - nbrWeight T s i) ∈ P i)) →
      (∑ i, s i, D) ∈ Q) :
    ProfLE F U Q := by
  intro S hSU hne d hd
  obtain ⟨hcard, h⟩ := subst_numbers hmod hP hSU hd
  rw [hcard]
  refine hQ _ d ?_ h
  obtain ⟨v, hv⟩ := hne
  exact ⟨π v, card_ne_zero.mpr ⟨v, mem_filter.mpr ⟨hv, rfl⟩⟩⟩

/-- A profile superset on all of `V` bounds the cap. -/
theorem ProfLE.capLE {F : SimpleGraph V} {Q : Set (ℕ × ℕ)} (h : ProfLE F Set.univ Q) {c : ℕ}
    (hc : ∀ p ∈ Q, p.1 ≤ c) : CapLE F c := by
  rintro S ⟨d, hd⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  exact hc _ (h S (fun _ _ => trivial) hne d hd)

/-- The cap bound for a substitution, as a condition on size vectors. -/
theorem capLE_subst [Fintype ι] {F : SimpleGraph V} {π : V → ι} {T : SimpleGraph ι}
    (hmod : IsModularOn F Set.univ π T) {P : ι → Set (ℕ × ℕ)}
    (hP : ∀ i, ProfLE F {v | π v = i} (P i)) {c : ℕ}
    (hc : ∀ (s : ι → ℕ) (D : ℕ),
      (∀ i, s i = 0 ∨ (nbrWeight T s i ≤ D ∧ (s i, D - nbrWeight T s i) ∈ P i)) →
      ∑ i, s i ≤ c) :
    CapLE F c := by
  refine (profLE_subst (Q := {p | p.1 ≤ c}) hmod (fun i => by simpa using hP i)
    fun s D _ h => hc s D h).capLE fun p hp => hp

/-- A cap bound gives the Int(c) profile superset (LEMMAS-walkthrough.md, H4, without parity). -/
theorem CapLE.profLE {F : SimpleGraph V} {c : ℕ} (h : CapLE F c) (U : Set V) :
    ProfLE F U {p | p.1 ≤ c ∧ p.2 < p.1} := by
  intro S _ ⟨w, hw⟩ d hd
  refine ⟨h S ⟨d, hd⟩, ?_⟩
  rw [← hd w hw]
  exact card_lt_card (filter_ssubset.mpr ⟨w, hw, F.loopless.irrefl w⟩)

/-- Handshake: the degrees inside `S` sum to an even number. -/
lemma even_sum_card_filter_adj (F : SimpleGraph V) (S : Finset V) :
    Even (∑ v ∈ S, (S.filter (F.Adj v)).card) := by
  let F' : SimpleGraph S := F.comap (Function.Embedding.subtype _)
  have hdeg : ∀ v : S, F'.degree v = (S.filter (F.Adj v)).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← card_map (Function.Embedding.subtype (· ∈ S))]
    congr 1
    ext w
    simp only [mem_map, mem_filter, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, by simpa [F'] using (SimpleGraph.mem_neighborFinset _ _ _).mp hx⟩
    · rintro ⟨hw, h⟩
      exact ⟨⟨w, hw⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr (by simpa [F'] using h), rfl⟩
  rw [← sum_coe_sort S]
  simp_rw [← hdeg]
  rw [F'.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

/-- A cap bound gives the Int(c) profile superset with parity (LEMMAS-walkthrough.md, H4):
`(s, d)` with `s ≤ c`, `d < s` and `s d` even. -/
theorem CapLE.profLE_even {F : SimpleGraph V} {c : ℕ} (h : CapLE F c) (U : Set V) :
    ProfLE F U {p | p.1 ≤ c ∧ p.2 < p.1 ∧ Even (p.1 * p.2)} := by
  intro S hU hne d hd
  obtain ⟨h1, h2⟩ := h.profLE U S hU hne d hd
  refine ⟨h1, h2, ?_⟩
  have := even_sum_card_filter_adj F S
  rwa [sum_congr rfl hd, sum_const, smul_eq_mul] at this

/-- The lexicographic product `G[K]` is the substitution of `K` at every vertex of `G`. -/
lemma isModularOn_lex {W : Type*} (G : SimpleGraph ι) (K : SimpleGraph W) :
    IsModularOn (lex G K) Set.univ Prod.fst G := by
  intro u _ v _ h
  simp only [lex, h, false_and, or_false]

end MathSpark
