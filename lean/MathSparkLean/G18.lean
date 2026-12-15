import MathSparkLean.Main
import MathSparkLean.Families
import MathSparkLean.Substitution
import MathSparkLean.Folklore

/-!
# G(18) ≥ 159

The graph `G156` on `PP ⊕ (Fin 4 × Fin 31) ⊕ PP` (156 vertices) is
`(P4[P4] join P4[W]) ⊔ P4[P4]`, where `W` is the kernel-checked 31-vertex graph of
`Main.lean`. It is isomorphic to MathSpark's `even-k-swap/phase2/graphs/k17-n156.g6`
(sha256 651a6a65...), which was checked outside Lean with networkx and the modular decomposition
of `even-k-swap/mdprof.py`. The theorems below do not depend on that check.

* `G156_capLE`: cap(G156) ≤ 16. This is one application of `capLE_subst` with the
  6-part template `T6`: part 0 is `P4[P4]` (Int(4), from `P4_capLE_lex`), parts 1 to 4 are
  copies of `W` (Int(6), from `witness_noRegular`), and part 5 is `P4[P4]` (Int(4)). The finite
  check on the size vectors is a case split closed by `omega`.
* `erdosG_eighteen_ge`: G(18) ≥ 159, from `cor_B` (one dominating and one isolated vertex).

Credits: the base graph is MathSpark's even-k-swap construction from the 15 October k = 17
graph `e130206aa236ff62`. Credits for the method: Dyson and McKay, arXiv:2604.08215v3, Lemma 4.1.
No novelty or priority claim.
-/

namespace MathSpark

open Finset Classical

/-- `P4[P4]`, written as `P4[P4[K1]]` so that `P4_capLE_lex` applies twice. -/
abbrev PP := Fin 4 × (Fin 4 × Fin 1)

def A16 : SimpleGraph PP := lex P4 (lex P4 (⊥ : SimpleGraph (Fin 1)))

theorem A16_capLE : CapLE A16 4 :=
  P4_capLE_lex _ 2 (by norm_num)
    (P4_capLE_lex _ 1 (by norm_num) (fun S _ => by simpa using S.card_le_univ))

theorem W_capLE : CapLE W 6 := by
  intro S hS
  by_contra h
  exact witness_noRegular S (by omega) hS

/-- The vertex type: `P4[P4]`, then `P4[W]`, then a second `P4[P4]`. -/
abbrev X := PP ⊕ (Fin 4 × Fin 31) ⊕ PP

def G156 : SimpleGraph X where
  Adj x y := match x, y with
    | .inl a, .inl b => A16.Adj a b
    | .inl _, .inr (.inl _) => True
    | .inr (.inl _), .inl _ => True
    | .inr (.inl b), .inr (.inl b') => (lex P4 W).Adj b b'
    | .inr (.inr c), .inr (.inr c') => A16.Adj c c'
    | _, _ => False
  symm := ⟨fun x y h => by
    rcases x with a | b | c <;> rcases y with a' | b' | c' <;>
      first | exact h.elim | trivial | exact A16.adj_symm h | exact (lex P4 W).adj_symm h⟩
  loopless := ⟨fun x h => by
    rcases x with a | b | c
    · exact A16.loopless.irrefl _ h
    · exact (lex P4 W).loopless.irrefl _ h
    · exact A16.loopless.irrefl _ h⟩

/-- The part map onto the 6-vertex template. -/
def π6 : X → Fin 6
  | .inl _ => 0
  | .inr (.inl b) => ⟨b.1.val + 1, by omega⟩
  | .inr (.inr _) => 5

/-- The template: vertex 0 joined to the path `1 - 2 - 3 - 4`; vertex 5 isolated. -/
def T6 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j =>
    (i, j) ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4)] : List _)

lemma T6_adj_zero (i : Fin 4) : T6.Adj 0 ⟨i.val + 1, by omega⟩ := by
  fin_cases i <;> simp [T6] <;> decide

lemma T6_adj_succ (i j : Fin 4) :
    T6.Adj ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ↔ P4.Adj i j := by
  fin_cases i <;> fin_cases j <;> simp [T6, P4] <;> decide

lemma T6_not_adj_five (i : Fin 4) : ¬ T6.Adj ⟨i.val + 1, by omega⟩ 5 := by
  fin_cases i <;> simp [T6] <;> decide

theorem G156_modular : IsModularOn G156 Set.univ π6 T6 := by
  intro u _ v _ hne
  rcases u with a | ⟨i, w⟩ | c <;> rcases v with a' | ⟨j, w'⟩ | c'
  · exact absurd rfl hne
  · exact iff_of_true trivial (T6_adj_zero j)
  · exact iff_of_false id (by simp [π6, T6])
  · exact iff_of_true trivial (T6.adj_symm (T6_adj_zero i))
  · have hij : i ≠ j := by
      rintro rfl; exact hne rfl
    change (lex P4 W).Adj (i, w) (j, w') ↔ _
    simp only [lex, hij, false_and, or_false]
    exact (T6_adj_succ i j).symm
  · exact iff_of_false id (T6_not_adj_five i)
  · exact iff_of_false id (by simp [π6, T6])
  · exact iff_of_false id (fun h => T6_not_adj_five j (T6.adj_symm h))
  · exact absurd rfl hne

/-- Transport of a profile bound along an embedding that is an induced copy. -/
lemma profLE_of_embedding {V W' : Type*} [Fintype W'] {F : SimpleGraph V}
    {H : SimpleGraph W'} (e : W' ↪ V) (hadj : ∀ x y, F.Adj (e x) (e y) ↔ H.Adj x y)
    {U : Set V} (hU : ∀ v ∈ U, ∃ x, e x = v) {P : Set (ℕ × ℕ)}
    (h : ProfLE H Set.univ P) : ProfLE F U P := by
  intro S hSU hne d hd
  have hsub : S ⊆ univ.map e := by
    intro v hv
    obtain ⟨x, rfl⟩ := hU v (hSU v hv)
    exact mem_map_of_mem e (mem_univ x)
  obtain ⟨T, -, rfl⟩ := subset_map_iff.mp hsub
  rw [card_map]
  refine h T (fun _ _ => trivial) (by simpa using hne) d fun x hx => ?_
  rw [← hd (e x) (mem_map_of_mem e hx), filter_map, card_map]
  congr 1
  exact filter_congr fun y _ => by simp [hadj]

/-- The Int(c) profile superset. -/
def IntP (c : ℕ) : Set (ℕ × ℕ) := {p | p.1 ≤ c ∧ p.2 < p.1}

def P6 (i : Fin 6) : Set (ℕ × ℕ) := if i = 0 ∨ i = 5 then IntP 4 else IntP 6

lemma G156_part_A : ProfLE G156 {v | π6 v = 0} (IntP 4) := by
  refine profLE_of_embedding (H := A16) ⟨Sum.inl, Sum.inl_injective⟩
    (fun _ _ => Iff.rfl) ?_ (A16_capLE.profLE Set.univ)
  rintro (a | b | c) hv
  · exact ⟨a, rfl⟩
  · change π6 (Sum.inr (Sum.inl b)) = 0 at hv
    exact absurd (congrArg Fin.val hv) (by simp [π6])
  · change π6 (Sum.inr (Sum.inr c)) = 0 at hv
    exact absurd (congrArg Fin.val hv) (by simp [π6])

lemma G156_part_C : ProfLE G156 {v | π6 v = 5} (IntP 4) := by
  refine profLE_of_embedding (H := A16)
    ⟨fun c => Sum.inr (Sum.inr c), fun _ _ h => by simpa using h⟩
    (fun _ _ => Iff.rfl) ?_ (A16_capLE.profLE Set.univ)
  rintro (a | b | c) hv
  · change π6 (Sum.inl a) = 5 at hv
    exact absurd (congrArg Fin.val hv) (by simp [π6])
  · change π6 (Sum.inr (Sum.inl b)) = 5 at hv
    have := congrArg Fin.val hv
    simp [π6] at this
    omega
  · exact ⟨c, rfl⟩

lemma G156_part_W (j : Fin 4) :
    ProfLE G156 {v | π6 v = ⟨j.val + 1, by omega⟩} (IntP 6) := by
  refine profLE_of_embedding (H := W)
    ⟨fun w => Sum.inr (Sum.inl (j, w)), fun _ _ h => by simpa using h⟩
    (fun w w' => ?_) ?_ (W_capLE.profLE Set.univ)
  · change (lex P4 W).Adj (j, w) (j, w') ↔ W.Adj w w'
    simp [lex]
  · rintro (a | ⟨i, w⟩ | c) hv
    · change π6 (Sum.inl a) = _ at hv
      exact absurd (congrArg Fin.val hv) (by simp [π6])
    · change π6 (Sum.inr (Sum.inl (i, w))) = _ at hv
      have h1 := congrArg Fin.val hv
      simp [π6] at h1
      have : i = j := Fin.ext h1
      subst this
      exact ⟨w, rfl⟩
    · change π6 (Sum.inr (Sum.inr c)) = _ at hv
      have := congrArg Fin.val hv
      simp [π6] at this
      omega

theorem G156_parts (i : Fin 6) : ProfLE G156 {v | π6 v = i} (P6 i) := by
  fin_cases i
  · simpa [P6] using G156_part_A
  · simpa [P6] using G156_part_W 0
  · simpa [P6] using G156_part_W 1
  · simpa [P6] using G156_part_W 2
  · simpa [P6] using G156_part_W 3
  · simpa [P6] using G156_part_C

/-- The finite check: every admissible size vector has total at most 16. -/
theorem G156_sizes (s : Fin 6 → ℕ) (D : ℕ)
    (h : ∀ i, s i = 0 ∨ (nbrWeight T6 s i ≤ D ∧ (s i, D - nbrWeight T6 s i) ∈ P6 i)) :
    ∑ i, s i ≤ 16 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp only [nbrWeight, Fin.sum_univ_six, T6, SimpleGraph.fromRel_adj, P6, IntP,
] at h0 h1 h2 h3 h4 h5 ⊢
  simp (config := { decide := true }) only [ite_true, ite_false] at h0 h1 h2 h3 h4 h5
  rcases h0 with h0 | ⟨h0a, h0b, h0c⟩ <;> rcases h1 with h1 | ⟨h1a, h1b, h1c⟩ <;>
    rcases h2 with h2 | ⟨h2a, h2b, h2c⟩ <;> rcases h3 with h3 | ⟨h3a, h3b, h3c⟩ <;>
    rcases h4 with h4 | ⟨h4a, h4b, h4c⟩ <;> rcases h5 with h5 | ⟨h5a, h5b, h5c⟩ <;> omega

/-- cap(G156) ≤ 16. -/
theorem G156_capLE : CapLE G156 16 :=
  capLE_subst G156_modular G156_parts G156_sizes

/-- **G(18) ≥ 159**: `G156` plus one dominating and one isolated vertex (`cor_B`). -/
theorem erdosG_eighteen_ge : (159 : ℕ∞) ≤ erdosG 18 := by
  have h := cor_B (H := G156) (k := 16) (c := 17) (a := 16) (b := 16) G156_capLE (by norm_num)
    G156_capLE.cliqueFree G156_capLE.indepSetFree (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hcard : Fintype.card X = 156 := by simp [X, PP]
  rw [hcard] at h
  simpa using h

end MathSpark
