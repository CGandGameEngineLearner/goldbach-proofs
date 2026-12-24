import Mathlib
import Conjectures.Erdos.P585.Sec3Regularization

namespace Conjectures.Erdos.P585

open Finset

/-!
# External Theorem E3: Janzer-Sudakov Almost-Regular Subgraph Theorem (K_{4,4}-free)

This file proves Theorem 5.3 of Janzer and Sudakov (Forum Math. Pi 2023) for K_{4,4}-free graphs:
every finite K_{4,4}-free graph with maximum degree at most `Δ` and average degree at least
`C_in * R^2 * log (log Δ + 2)` contains a nonempty bipartite `λ_out`-almost-regular subgraph
of average degree at least `c_out * R / log R`.

Architecture:
1. Finite product-Bernoulli expectation engine (`bernoulliWeight`, `sum_bernoulliWeight_subset`).
2. Bipartite graph API + Lemma 3.1 (`bip_k44_free_lemma31`) and Lemma 3.2
   (`bip_k44_free_codeg_reduction`).
3. Lemma 3.5 (`almost_biregular_to_almost_regular`), iterative `log*` regularization
   (`bipartite_logstar_almost_biregular`), and Case I (`Δ < 2^(100 r)`).
4. Case II (`V_high` regime): double-exponential scale pigeonhole, right-side degree-`r` cloning,
   two-sided minimum-degree cleaning, equalized non-uniform random sampling with second-moment
   control via Lemma 3.2 and K_{4,4}-freeness.
5. Final assembly (`janzer_sudakov_almost_regular_explicit` and `janzer_sudakov_almost_regular`).
-/

section FiniteBernoulli

/-- Product-Bernoulli probability weight of a subset `U ⊆ S` with inclusion probabilities `p`. -/
def bernoulliWeight {α : Type*} [DecidableEq α] (S : Finset α) (p : α → ℝ) (U : Finset α) : ℝ :=
  (∏ x ∈ U, p x) * (∏ x ∈ S \ U, (1 - p x))

lemma bernoulliWeight_nonneg {α : Type*} [DecidableEq α] {S : Finset α} {p : α → ℝ}
    (hp : ∀ x ∈ S, 0 ≤ p x ∧ p x ≤ 1) {U : Finset α} (hU : U ⊆ S) :
    0 ≤ bernoulliWeight S p U := by
  unfold bernoulliWeight
  refine mul_nonneg (Finset.prod_nonneg ?_) (Finset.prod_nonneg ?_)
  · intro x hx
    exact (hp x (hU hx)).1
  · intro x hx
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    linarith [(hp x hxS).2]

lemma sum_bernoulliWeight_subset {α : Type*} [DecidableEq α] (S : Finset α) (p : α → ℝ) :
    ∀ T : Finset α, T ⊆ S →
      ∑ U ∈ S.powerset, bernoulliWeight S p U * (if T ⊆ U then (1 : ℝ) else 0) =
        ∏ x ∈ T, p x := by
  induction S using Finset.induction_on with
  | empty =>
    intro T hT
    have hTe : T = ∅ := Finset.subset_empty.mp hT
    subst hTe
    simp [bernoulliWeight]
  | @insert a s ha ih =>
    intro T hT
    have hpow : (insert a s).powerset = s.powerset ∪ s.powerset.image (insert a) :=
      Finset.powerset_insert s a
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro U hU hUimg
      obtain ⟨U', -, rfl⟩ := Finset.mem_image.mp hUimg
      exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a U'))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro U₁ hU₁ U₂ hU₂ heq
      have ha₁ : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
      have ha₂ : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
      have h1 : (insert a U₁).erase a = (insert a U₂).erase a := congrArg (fun X => X.erase a) heq
      rwa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] at h1
    rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hw_no : ∀ U ∈ s.powerset,
        bernoulliWeight (insert a s) p U = (1 - p a) * bernoulliWeight s p U := by
      intro U hU
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      have hsdiff : insert a s \ U = insert a (s \ U) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxs, hxU⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxs, hxU⟩
        · rintro (rfl | ⟨hxs, hxU⟩)
          · exact ⟨Or.inl rfl, haU⟩
          · exact ⟨Or.inr hxs, hxU⟩
      have ha_sdiff : a ∉ s \ U := fun h => ha (Finset.mem_sdiff.mp h).1
      unfold bernoulliWeight
      rw [hsdiff, Finset.prod_insert ha_sdiff]
      ring
    have hw_yes : ∀ U ∈ s.powerset,
        bernoulliWeight (insert a s) p (insert a U) = p a * bernoulliWeight s p U := by
      intro U hU
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      have hsdiff : insert a s \ insert a U = s \ U := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        constructor
        · rintro ⟨rfl | hxs, hxa, hxU⟩
          · exact absurd rfl hxa
          · exact ⟨hxs, hxU⟩
        · rintro ⟨hxs, hxU⟩
          exact ⟨Or.inr hxs, fun h => ha (h ▸ hxs), hxU⟩
      unfold bernoulliWeight
      rw [Finset.prod_insert haU, hsdiff]
      ring
    by_cases haT : a ∈ T
    · have hTe_sub : T.erase a ⊆ s := by
        intro x hx
        rcases Finset.mem_insert.mp (hT (Finset.mem_of_mem_erase hx)) with rfl | hxs
        · exact absurd rfl (Finset.mem_erase.mp hx).1
        · exact hxs
      have hsum1 :
          ∑ U ∈ s.powerset, bernoulliWeight (insert a s) p U * (if T ⊆ U then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun U hU => ?_)
        have hnot : ¬ T ⊆ U := fun hTU => ha (Finset.mem_powerset.mp hU (hTU haT))
        simp [hnot]
      have hsum2 :
          ∑ U ∈ s.powerset,
            bernoulliWeight (insert a s) p (insert a U) * (if T ⊆ insert a U then (1 : ℝ) else 0) =
              p a * ∑ U ∈ s.powerset,
                bernoulliWeight s p U * (if T.erase a ⊆ U then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun U hU => ?_)
        have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
        have hiff : T ⊆ insert a U ↔ T.erase a ⊆ U := by
          constructor
          · intro hsub x hx
            rcases Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hx)) with rfl | hxU
            · exact absurd rfl (Finset.mem_erase.mp hx).1
            · exact hxU
          · intro hsub x hx
            by_cases hxa : x = a
            · exact hxa ▸ Finset.mem_insert_self a U
            · exact Finset.mem_insert_of_mem (hsub (Finset.mem_erase.mpr ⟨hxa, hx⟩))
        rw [hw_yes U hU]
        simp only [hiff]
        ring
      rw [hsum1, zero_add, hsum2, ih (T.erase a) hTe_sub, ← Finset.prod_insert (Finset.notMem_erase a T),
        Finset.insert_erase haT]
    · have hT_sub : T ⊆ s := by
        intro x hx
        rcases Finset.mem_insert.mp (hT hx) with rfl | hxs
        · exact absurd hx haT
        · exact hxs
      have hsum1 :
          ∑ U ∈ s.powerset, bernoulliWeight (insert a s) p U * (if T ⊆ U then (1 : ℝ) else 0) =
            (1 - p a) * ∑ U ∈ s.powerset, bernoulliWeight s p U * (if T ⊆ U then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun U hU => ?_)
        rw [hw_no U hU]
        ring
      have hsum2 :
          ∑ U ∈ s.powerset,
            bernoulliWeight (insert a s) p (insert a U) * (if T ⊆ insert a U then (1 : ℝ) else 0) =
              p a * ∑ U ∈ s.powerset, bernoulliWeight s p U * (if T ⊆ U then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun U hU => ?_)
        have hiff : T ⊆ insert a U ↔ T ⊆ U := by
          constructor
          · intro hsub x hx
            rcases Finset.mem_insert.mp (hsub hx) with rfl | hxU
            · exact absurd hx haT
            · exact hxU
          · intro hsub x hx
            exact Finset.mem_insert_of_mem (hsub hx)
        rw [hw_yes U hU]
        simp only [hiff]
        ring
      rw [hsum1, hsum2, ih T hT_sub]
      ring

lemma sum_bernoulliWeight {α : Type*} [DecidableEq α] (S : Finset α) (p : α → ℝ) :
    ∑ U ∈ S.powerset, bernoulliWeight S p U = 1 := by
  have h := sum_bernoulliWeight_subset S p ∅ (Finset.empty_subset S)
  simpa using h

lemma sum_bernoulliWeight_mem {α : Type*} [DecidableEq α] (S : Finset α) (p : α → ℝ)
    {x : α} (hx : x ∈ S) :
    ∑ U ∈ S.powerset, bernoulliWeight S p U * (if x ∈ U then (1 : ℝ) else 0) = p x := by
  have h := sum_bernoulliWeight_subset S p {x} (Finset.singleton_subset_iff.mpr hx)
  simpa only [Finset.singleton_subset_iff, Finset.prod_singleton] using h

lemma sum_bernoulliWeight_pair {α : Type*} [DecidableEq α] (S : Finset α) (p : α → ℝ)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ∑ U ∈ S.powerset, bernoulliWeight S p U * (if x ∈ U ∧ y ∈ U then (1 : ℝ) else 0) =
      p x * p y := by
  have hsub : ({x, y} : Finset α) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx
    · exact (Finset.mem_singleton.mp hz') ▸ hy
  have h := sum_bernoulliWeight_subset S p {x, y} hsub
  have hprod : ∏ z ∈ ({x, y} : Finset α), p z = p x * p y := by
    rw [Finset.prod_pair hxy]
  rw [hprod] at h
  convert h using 2 with U _
  have hiff : (x ∈ U ∧ y ∈ U) ↔ ({x, y} : Finset α) ⊆ U := by
    simp [Finset.insert_subset_iff]
  simp [hiff]

lemma exists_subset_of_sum_bernoulliWeight_pos {α : Type*} [DecidableEq α]
    {S : Finset α} {p : α → ℝ} (hp : ∀ x ∈ S, 0 ≤ p x ∧ p x ≤ 1)
    {f : Finset α → ℝ} (hpos : 0 < ∑ U ∈ S.powerset, bernoulliWeight S p U * f U) :
    ∃ U ⊆ S, 0 < f U := by
  by_contra h
  push Not at h
  have hle : ∑ U ∈ S.powerset, bernoulliWeight S p U * f U ≤ 0 := by
    refine Finset.sum_nonpos (fun U hU => ?_)
    have hUsub : U ⊆ S := Finset.mem_powerset.mp hU
    exact mul_nonpos_of_nonneg_of_nonpos (bernoulliWeight_nonneg hp hUsub) (h U hUsub)
  linarith

lemma exists_pair_subset_of_sum_bernoulliWeight_pos {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} {p : α → ℝ} {ρ : β → ℝ}
    (hp : ∀ x ∈ S, 0 ≤ p x ∧ p x ≤ 1) (hρ : ∀ y ∈ T, 0 ≤ ρ y ∧ ρ y ≤ 1)
    {f : Finset α → Finset β → ℝ}
    (hpos : 0 < ∑ U ∈ S.powerset, ∑ W ∈ T.powerset,
      bernoulliWeight S p U * bernoulliWeight T ρ W * f U W) :
    ∃ U ⊆ S, ∃ W ⊆ T, 0 < f U W := by
  by_contra h
  push Not at h
  have hle :
      ∑ U ∈ S.powerset, ∑ W ∈ T.powerset,
        bernoulliWeight S p U * bernoulliWeight T ρ W * f U W ≤ 0 := by
    refine Finset.sum_nonpos (fun U hU => Finset.sum_nonpos (fun W hW => ?_))
    have hUsub : U ⊆ S := Finset.mem_powerset.mp hU
    have hWsub : W ⊆ T := Finset.mem_powerset.mp hW
    have hw : 0 ≤ bernoulliWeight S p U * bernoulliWeight T ρ W :=
      mul_nonneg (bernoulliWeight_nonneg hp hUsub) (bernoulliWeight_nonneg hρ hWsub)
    exact mul_nonpos_of_nonneg_of_nonpos hw (h U hUsub W hWsub)
  linarith

end FiniteBernoulli

section BipartiteK44Lemmas

/-- Left degree of `u` into `B` under bipartite adjacency `adj`. -/
def degL {α β : Type*} (B : Finset β) (adj : α → β → Prop) [DecidableRel adj] (u : α) : ℕ :=
  (B.filter (fun v => adj u v)).card

/-- Right degree of `v` into `A` under bipartite adjacency `adj`. -/
def degR {α β : Type*} (A : Finset α) (adj : α → β → Prop) [DecidableRel adj] (v : β) : ℕ :=
  (A.filter (fun u => adj u v)).card

/-- Number of edges between `A` and `B` under bipartite adjacency `adj`. -/
def bipEdges {α β : Type*} (A : Finset α) (B : Finset β) (adj : α → β → Prop)
    [DecidableRel adj] : ℕ :=
  ∑ u ∈ A, degL B adj u

/-- Pair codegree of `u, u'` in `B`. -/
def codegL {α β : Type*} (B : Finset β) (adj : α → β → Prop) [DecidableRel adj]
    (u u' : α) : ℕ :=
  (B.filter (fun v => adj u v ∧ adj u' v)).card

/-- Bipartite `K_{4,4}`-freeness: no 4-set in `A` and 4-set in `B` are completely joined. -/
def BipK44Free {α β : Type*} (A : Finset α) (B : Finset β) (adj : α → β → Prop) : Prop :=
  ∀ S ⊆ A, S.card = 4 → ∀ T ⊆ B, T.card = 4 → ¬ (∀ u ∈ S, ∀ v ∈ T, adj u v)

lemma bipEdges_eq_sum_degR {α β : Type*} (A : Finset α) (B : Finset β)
    (adj : α → β → Prop) [DecidableRel adj] :
    bipEdges A B adj = ∑ v ∈ B, degR A adj v := by
  unfold bipEdges degL degR
  have h1 : ∀ u ∈ A, (B.filter (fun v => adj u v)).card = ∑ v ∈ B, if adj u v then 1 else 0 := by
    intro u _
    rw [Finset.sum_boole, Nat.cast_id]
  have h2 : ∀ v ∈ B, (A.filter (fun u => adj u v)).card = ∑ u ∈ A, if adj u v then 1 else 0 := by
    intro v _
    rw [Finset.sum_boole, Nat.cast_id]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]

lemma bipEdges_flip {α β : Type*} (A : Finset α) (B : Finset β)
    (adj : α → β → Prop) [DecidableRel adj] :
    bipEdges B A (fun v u => adj u v) = bipEdges A B adj := by
  rw [bipEdges_eq_sum_degR]
  rfl

lemma degL_flip {α β : Type*} (A : Finset α) (adj : α → β → Prop) [DecidableRel adj] (v : β) :
    degL A (fun v u => adj u v) v = degR A adj v := rfl

lemma degR_flip {α β : Type*} (B : Finset β) (adj : α → β → Prop) [DecidableRel adj] (u : α) :
    degR B (fun v u => adj u v) u = degL B adj u := rfl

lemma bipK44Free_flip {α β : Type*} {A : Finset α} {B : Finset β} {adj : α → β → Prop}
    (h : BipK44Free A B adj) : BipK44Free B A (fun v u => adj u v) := by
  intro T hTB hT4 S hSA hS4 hall
  exact h S hSA hS4 T hTB hT4 (fun u hu v hv => hall v hv u hu)

lemma bipK44Free_mono {α β : Type*} {A A' : Finset α} {B B' : Finset β}
    {adj adj' : α → β → Prop}
    (h : BipK44Free A B adj) (hA : A' ⊆ A) (hB : B' ⊆ B)
    (hadj : ∀ u ∈ A', ∀ v ∈ B', adj' u v → adj u v) :
    BipK44Free A' B' adj' := by
  intro S hSA hS4 T hTB hT4 hall
  exact h S (Finset.Subset.trans hSA hA) hS4 T (Finset.Subset.trans hTB hB) hT4
    (fun u hu v hv => hadj u (hSA hu) v (hTB hv) (hall u hu v hv))

lemma degL_le_of_subset {α β : Type*} {B' B : Finset β} (hB : B' ⊆ B)
    (adj : α → β → Prop) [DecidableRel adj] (u : α) :
    degL B' adj u ≤ degL B adj u :=
  Finset.card_le_card (Finset.filter_subset_filter _ hB)

lemma degR_le_of_subset {α β : Type*} {A' A : Finset α} (hA : A' ⊆ A)
    (adj : α → β → Prop) [DecidableRel adj] (v : β) :
    degR A' adj v ≤ degR A adj v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hA)

lemma degL_le_card {α β : Type*} (B : Finset β) (adj : α → β → Prop) [DecidableRel adj] (u : α) :
    degL B adj u ≤ B.card :=
  Finset.card_filter_le B _

lemma degR_le_card {α β : Type*} (A : Finset α) (adj : α → β → Prop) [DecidableRel adj] (v : β) :
    degR A adj v ≤ A.card :=
  Finset.card_filter_le A _

private lemma choose4_mul24 (k : ℕ) :
    24 * (k.choose 4 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
  by_cases hk : k < 4
  · interval_cases k <;> norm_num [Nat.choose]
  · push Not at hk
    have hnat : 24 * k.choose 4 = k * (k - 1) * (k - 2) * (k - 3) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose k 4
      have hfact : Nat.factorial 4 = 24 := by decide
      rw [hfact] at h1
      rw [← h1]
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
      ring
    have hcast : (24 : ℝ) * (k.choose 4 : ℝ) = ((k * (k - 1) * (k - 2) * (k - 3) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k),
      Nat.cast_sub (by omega : 3 ≤ k)]
    ring

private lemma max_sub3_pow4_le (k : ℕ) :
    (max ((k : ℝ) - 3) 0) ^ 4 ≤ 24 * (k.choose 4 : ℝ) := by
  by_cases hk : k ≤ 3
  · have hle : (k : ℝ) - 3 ≤ 0 := by
      have : (k : ℝ) ≤ 3 := by exact_mod_cast hk
      linarith
    rw [max_eq_right hle, zero_pow (by norm_num)]
    positivity
  · push Not at hk
    have hge : 0 ≤ (k : ℝ) - 3 := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [max_eq_left hge, choose4_mul24]
    have h1 : (k : ℝ) - 3 ≤ (k : ℝ) - 2 := by linarith
    have h2 : (k : ℝ) - 3 ≤ (k : ℝ) - 1 := by linarith
    have h3 : (k : ℝ) - 3 ≤ (k : ℝ) := by linarith
    nlinarith [sq_nonneg ((k : ℝ) - 3), mul_nonneg hge hge]

private lemma choose4_mul24_le_pow4 (n : ℕ) :
    24 * (n.choose 4 : ℝ) ≤ (n : ℝ) ^ 4 := by
  by_cases hn : n ≤ 3
  · have hzero : n.choose 4 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero]
    simp only [Nat.cast_zero, mul_zero]
    positivity
  · push Not at hn
    rw [choose4_mul24]
    have h0 : 0 ≤ (n : ℝ) - 3 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1 : (n : ℝ) - 3 ≤ (n : ℝ) := by linarith
    have h2 : (n : ℝ) - 2 ≤ (n : ℝ) := by linarith
    have h3 : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
    nlinarith [sq_nonneg (n : ℝ), mul_nonneg h0 (by linarith : 0 ≤ (n : ℝ) - 2)]

private lemma finset_sq_sum_le_card_mul_sum_sq {β : Type*} (B : Finset β) (f : β → ℝ) :
    (∑ v ∈ B, f v) ^ 2 ≤ (B.card : ℝ) * ∑ v ∈ B, (f v) ^ 2 := by
  have hnonneg : 0 ≤ ∑ u ∈ B, ∑ v ∈ B, (f u - f v) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexpand :
      ∑ u ∈ B, ∑ v ∈ B, (f u - f v) ^ 2 =
        2 * (B.card : ℝ) * ∑ u ∈ B, (f u) ^ 2 - 2 * (∑ u ∈ B, f u) ^ 2 := by
    have hstep : ∀ u ∈ B,
        ∑ v ∈ B, (f u - f v) ^ 2 =
          (B.card : ℝ) * (f u) ^ 2 - 2 * f u * (∑ v ∈ B, f v) + ∑ v ∈ B, (f v) ^ 2 := by
      intro u _
      calc
        ∑ v ∈ B, (f u - f v) ^ 2
            = ∑ v ∈ B, ((f u) ^ 2 - 2 * f u * f v + (f v) ^ 2) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        _ = (∑ _v ∈ B, (f u) ^ 2) - (∑ v ∈ B, 2 * f u * f v) + ∑ v ∈ B, (f v) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (B.card : ℝ) * (f u) ^ 2 - 2 * f u * (∑ v ∈ B, f v) + ∑ v ∈ B, (f v) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  linarith

private lemma finset_pow4_sum_le {β : Type*} (B : Finset β) (a : β → ℝ) :
    (∑ v ∈ B, a v) ^ 4 ≤ (B.card : ℝ) ^ 3 * ∑ v ∈ B, (a v) ^ 4 := by
  have h1 := finset_sq_sum_le_card_mul_sum_sq B a
  have h2 := finset_sq_sum_le_card_mul_sum_sq B (fun v => (a v) ^ 2)
  have hsq1 : ((∑ v ∈ B, a v) ^ 2) ^ 2 ≤ ((B.card : ℝ) * ∑ v ∈ B, (a v) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h4 : ∑ v ∈ B, ((a v) ^ 2) ^ 2 = ∑ v ∈ B, (a v) ^ 4 :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  rw [h4] at h2
  have hmul : (B.card : ℝ) ^ 2 * (∑ v ∈ B, (a v) ^ 2) ^ 2 ≤
      (B.card : ℝ) ^ 2 * ((B.card : ℝ) * ∑ v ∈ B, (a v) ^ 4) :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  calc
    (∑ v ∈ B, a v) ^ 4 = ((∑ v ∈ B, a v) ^ 2) ^ 2 := by ring
    _ ≤ ((B.card : ℝ) * ∑ v ∈ B, (a v) ^ 2) ^ 2 := hsq1
    _ = (B.card : ℝ) ^ 2 * (∑ v ∈ B, (a v) ^ 2) ^ 2 := by ring
    _ ≤ (B.card : ℝ) ^ 2 * ((B.card : ℝ) * ∑ v ∈ B, (a v) ^ 4) := hmul
    _ = (B.card : ℝ) ^ 3 * ∑ v ∈ B, (a v) ^ 4 := by ring

/-- Double-counting 4-stars centered in `B` with 4 leaves in `A` for a `K_{4,4}`-free bipartite
graph: `∑_{v ∈ B} C(degR(v), 4) ≤ 3 * C(|A|, 4)`. -/
lemma bip_sum_choose4_right_le {α β : Type*} [DecidableEq α]
    (A : Finset α) (B : Finset β) (adj : α → β → Prop) [DecidableRel adj]
    (hfree : BipK44Free A B adj) :
    ∑ v ∈ B, (degR A adj v).choose 4 ≤ 3 * A.card.choose 4 := by
  let F4 : Finset (Finset α) := A.powersetCard 4
  have hleft :
      ∑ v ∈ B, ∑ S ∈ F4, (if ∀ u ∈ S, adj u v then (1 : ℕ) else 0) =
        ∑ v ∈ B, (degR A adj v).choose 4 := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : F4.filter (fun S => ∀ u ∈ S, adj u v) = (A.filter (fun u => adj u v)).powersetCard 4 := by
      ext S
      simp only [F4, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun x hx => ⟨h1 hx, h3 x hx⟩, h2⟩,
        fun ⟨h1, h2⟩ => ⟨⟨fun x hx => (h1 hx).1, h2⟩, fun x hx => (h1 hx).2⟩⟩
    rw [hfilt, Finset.card_powersetCard]
    rfl
  have hright :
      ∑ S ∈ F4, ∑ v ∈ B, (if ∀ u ∈ S, adj u v then (1 : ℕ) else 0) ≤ 3 * A.card.choose 4 := by
    have hle : ∀ S ∈ F4, ∑ v ∈ B, (if ∀ u ∈ S, adj u v then (1 : ℕ) else 0) ≤ 3 := by
      intro S hS
      rw [Finset.sum_boole, Nat.cast_id]
      obtain ⟨hSA, hS4⟩ := Finset.mem_powersetCard.mp hS
      by_contra hgt
      push Not at hgt
      obtain ⟨T, hTsub, hT4⟩ := Finset.exists_subset_card_eq hgt
      refine hfree S hSA hS4 T (Finset.Subset.trans hTsub (Finset.filter_subset _ B)) hT4 ?_
      intro u hu v hv
      exact (Finset.mem_filter.mp (hTsub hv)).2 u hu
    calc
      ∑ S ∈ F4, ∑ v ∈ B, (if ∀ u ∈ S, adj u v then (1 : ℕ) else 0)
          ≤ ∑ _S ∈ F4, 3 := Finset.sum_le_sum hle
      _ = F4.card * 3 := by simp
      _ = 3 * A.card.choose 4 := by rw [Finset.card_powersetCard, mul_comm]
  rw [← hleft, Finset.sum_comm]
  exact hright

/-- Janzer-Sudakov Lemma 3.1 (for `K_{4,4}`-free bipartite graphs): if every vertex in `A` has
degree at least `3 * |B|^(3/4)`, then the number of edges is at most `6 * |B|`. -/
theorem bip_k44_free_lemma31 {α β : Type*} [DecidableEq α]
    (A : Finset α) (B : Finset β) (adj : α → β → Prop) [DecidableRel adj]
    (hfree : BipK44Free A B adj)
    (hdeg : ∀ u ∈ A, 3 * (B.card : ℝ) ^ ((3 : ℝ) / 4) ≤ (degL B adj u : ℝ)) :
    (bipEdges A B adj : ℝ) ≤ 6 * (B.card : ℝ) := by
  by_cases hB0 : B.card = 0
  · have hBe : B = ∅ := Finset.card_eq_zero.mp hB0
    subst hBe
    simp [bipEdges, degL]
  · by_contra hgt
    push Not at hgt
    let e : ℝ := (bipEdges A B adj : ℝ)
    let t : ℝ := (B.card : ℝ)
    let s : ℝ := (A.card : ℝ)
    have ht_pos : 0 < t := by dsimp only [t]; exact_mod_cast Nat.pos_of_ne_zero hB0
    have he_pos : 0 < e := by linarith
    have he_ge_s : s * (3 * t ^ ((3 : ℝ) / 4)) ≤ e := by
      have hsum :
          ∑ _u ∈ A, (3 * t ^ ((3 : ℝ) / 4)) ≤ ∑ u ∈ A, (degL B adj u : ℝ) :=
        Finset.sum_le_sum hdeg
      have he_eq : ∑ u ∈ A, (degL B adj u : ℝ) = e := by
        exact_mod_cast rfl
      rw [Finset.sum_const, nsmul_eq_mul, he_eq] at hsum
      exact hsum
    have hs4_bound : 81 * s ^ 4 * t ^ 3 ≤ e ^ 4 := by
      have hpow : (s * (3 * t ^ ((3 : ℝ) / 4))) ^ 4 ≤ e ^ 4 :=
        pow_le_pow_left₀ (by positivity) he_ge_s 4
      have hrhs : (s * (3 * t ^ ((3 : ℝ) / 4))) ^ 4 = 81 * s ^ 4 * t ^ 3 := by
        have ht3 : (t ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = t ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht_pos)]
          norm_num
        calc
          (s * (3 * t ^ ((3 : ℝ) / 4))) ^ 4 = 81 * s ^ 4 * (t ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) := by
            ring
          _ = 81 * s ^ 4 * t ^ 3 := by rw [ht3]
      linarith
    let a : β → ℝ := fun v => max ((degR A adj v : ℝ) - 3) 0
    have he_sumR : ∑ v ∈ B, (degR A adj v : ℝ) = e := by
      dsimp only [e]
      rw [bipEdges_eq_sum_degR]
      push_cast
      rfl
    have hsub_le_sum : e - 3 * t ≤ ∑ v ∈ B, a v := by
      have hsub : e - 3 * t = ∑ v ∈ B, ((degR A adj v : ℝ) - 3) := by
        rw [Finset.sum_sub_distrib, he_sumR, Finset.sum_const, nsmul_eq_mul]
        dsimp only [t]
        ring
      rw [hsub]
      exact Finset.sum_le_sum (fun v _ => le_max_left _ _)
    have hhalf_le : e / 2 ≤ ∑ v ∈ B, a v := by linarith
    have hpow_half : (e / 2) ^ 4 ≤ (∑ v ∈ B, a v) ^ 4 :=
      pow_le_pow_left₀ (by linarith) hhalf_le 4
    have hsum4 : ∑ v ∈ B, (a v) ^ 4 ≤ 3 * s ^ 4 := by
      have h1 : ∑ v ∈ B, (a v) ^ 4 ≤ ∑ v ∈ B, 24 * ((degR A adj v).choose 4 : ℝ) :=
        Finset.sum_le_sum (fun v _ => max_sub3_pow4_le (degR A adj v))
      have h2 :
          (∑ v ∈ B, ((degR A adj v).choose 4 : ℝ)) ≤ 3 * (A.card.choose 4 : ℝ) := by
        exact_mod_cast bip_sum_choose4_right_le A B adj hfree
      have h3 := choose4_mul24_le_pow4 A.card
      rw [← Finset.mul_sum] at h1
      linarith
    have hjensen := finset_pow4_sum_le B a
    have hchain : (e / 2) ^ 4 ≤ 3 * s ^ 4 * t ^ 3 := by
      calc
        (e / 2) ^ 4 ≤ (∑ v ∈ B, a v) ^ 4 := hpow_half
        _ ≤ t ^ 3 * ∑ v ∈ B, (a v) ^ 4 := hjensen
        _ ≤ t ^ 3 * (3 * s ^ 4) := mul_le_mul_of_nonneg_left hsum4 (by positivity)
        _ = 3 * s ^ 4 * t ^ 3 := by ring
    have he4_pos : 0 < e ^ 4 := pow_pos he_pos 4
    nlinarith

/-- Janzer-Sudakov Lemma 3.2 (for `K_{4,4}`-free bipartite graphs): if every `u ∈ A` has degree
at most `m`, then there is a spanning subgraph keeping at least `1/7` of the edges such that
every distinct pair `u, u' ∈ A` has codegree at most `⌈3 * m^(3/4)⌉`. -/
theorem bip_k44_free_codeg_reduction {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (adj : α → β → Prop) [DecidableRel adj]
    (hfree : BipK44Free A B adj) (m : ℕ) (hm : ∀ u ∈ A, degL B adj u ≤ m) :
    ∃ (adj' : α → β → Prop) (_ : DecidableRel adj'),
      (∀ u v, adj' u v → adj u v) ∧
      bipEdges A B adj ≤ 7 * bipEdges A B adj' ∧
      ∀ u ∈ A, ∀ u' ∈ A, u ≠ u' → codegL B adj' u u' ≤ Nat.ceil (3 * (m : ℝ) ^ ((3 : ℝ) / 4)) := by
  let D : ℕ := Nat.ceil (3 * (m : ℝ) ^ ((3 : ℝ) / 4))
  let Eall : Finset (α × β) := (A ×ˢ B).filter (fun p => adj p.1 p.2)
  have hEall_card : Eall.card = bipEdges A B adj := by
    unfold bipEdges degL Eall
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_boole, Nat.cast_id]
  let codegE : Finset (α × β) → α → α → ℕ :=
    fun E u u' => (B.filter (fun v => (u, v) ∈ E ∧ (u', v) ∈ E)).card
  let valid : Finset (Finset (α × β)) :=
    Eall.powerset.filter (fun E => ∀ u ∈ A, ∀ u' ∈ A, u ≠ u' → codegE E u u' ≤ D)
  have hempty_valid : (∅ : Finset (α × β)) ∈ valid := by
    simp [valid, codegE]
  obtain ⟨E', hE'_mem, hE'_max⟩ :=
    Finset.exists_max_image valid Finset.card ⟨∅, hempty_valid⟩
  obtain ⟨hE'_sub_pow, hE'_codeg⟩ := Finset.mem_filter.mp hE'_mem
  have hE'_sub : E' ⊆ Eall := Finset.mem_powerset.mp hE'_sub_pow
  let adj' : α → β → Prop := fun u v => (u, v) ∈ E'
  have hadj'_sub : ∀ u v, adj' u v → adj u v := by
    intro u v huv
    exact (Finset.mem_filter.mp (hE'_sub huv)).2
  have hE'_card : E'.card = bipEdges A B adj' := by
    unfold bipEdges degL
    have hE'_eq : E' = (A ×ˢ B).filter (fun p => adj' p.1 p.2) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, adj']
      constructor
      · intro h
        have hmem := Finset.mem_filter.mp (hE'_sub h)
        exact ⟨Finset.mem_product.mp hmem.1, h⟩
      · exact fun h => h.2
    conv_lhs => rw [hE'_eq]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_boole, Nat.cast_id]
  have hdiff_bound : ∀ p ∈ Eall \ E',
      ∃ u' ∈ A, u' ≠ p.1 ∧ (u', p.2) ∈ E' ∧ D ≤ codegE E' p.1 u' := by
    intro p hp
    obtain ⟨hp_all, hp_not⟩ := Finset.mem_sdiff.mp hp
    have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp_all).1
    let Eplus := insert p E'
    have hEplus_sub : Eplus ⊆ Eall := Finset.insert_subset_iff.mpr ⟨hp_all, hE'_sub⟩
    have hnot_valid : Eplus ∉ valid := by
      intro hval
      have hle := hE'_max Eplus hval
      rw [Finset.card_insert_of_notMem hp_not] at hle
      omega
    simp only [valid, Finset.mem_filter, Finset.mem_powerset, hEplus_sub, true_and] at hnot_valid
    push Not at hnot_valid
    obtain ⟨x, hxA, y, hyA, hxy, hgt⟩ := hnot_valid
    have hcodeg_le : codegE Eplus x y ≤ codegE E' x y + 1 := by
      have hsub_ins :
          B.filter (fun v => (x, v) ∈ Eplus ∧ (y, v) ∈ Eplus) ⊆
            insert p.2 (B.filter (fun v => (x, v) ∈ E' ∧ (y, v) ∈ E')) := by
        intro v hv
        simp only [Finset.mem_filter, Eplus, Finset.mem_insert] at hv
        by_cases hvp : v = p.2
        · subst hvp
          exact Finset.mem_insert_self p.2 _
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hv.1, ?_, ?_⟩)
          · rcases hv.2.1 with heq | hmem
            · exact absurd (congrArg Prod.snd heq) hvp
            · exact hmem
          · rcases hv.2.2 with heq | hmem
            · exact absurd (congrArg Prod.snd heq) hvp
            · exact hmem
      exact le_trans (Finset.card_le_card hsub_ins) (Finset.card_insert_le _ _)
    have hxy_old : codegE E' x y ≤ D := hE'_codeg x hxA y hyA hxy
    have hneq_eq : codegE E' x y = D := by omega
    have hmem_p2 : (x, p.2) ∈ Eplus ∧ (y, p.2) ∈ Eplus := by
      by_contra hnot
      have hsub_same :
          B.filter (fun v => (x, v) ∈ Eplus ∧ (y, v) ∈ Eplus) ⊆
            B.filter (fun v => (x, v) ∈ E' ∧ (y, v) ∈ E') := by
        intro v hv
        simp only [Finset.mem_filter] at hv ⊢
        refine ⟨hv.1, ?_, ?_⟩
        · rcases Finset.mem_insert.mp hv.2.1 with heq | hmem
          · exfalso
            have hv2 : v = p.2 := congrArg Prod.snd heq
            subst hv2
            exact hnot hv.2
          · exact hmem
        · rcases Finset.mem_insert.mp hv.2.2 with heq | hmem
          · exfalso
            have hv2 : v = p.2 := congrArg Prod.snd heq
            subst hv2
            exact hnot hv.2
          · exact hmem
      have hle2 := Finset.card_le_card hsub_same
      change codegE Eplus x y ≤ codegE E' x y at hle2
      omega
    rcases Finset.mem_insert.mp hmem_p2.1 with hxp | hx_old
    · have hxp1 : x = p.1 := congrArg Prod.fst hxp
      subst hxp1
      have hy_old : (y, p.2) ∈ E' := by
        rcases Finset.mem_insert.mp hmem_p2.2 with hyp | hmem
        · exact absurd (congrArg Prod.fst hyp).symm hxy
        · exact hmem
      exact ⟨y, hyA, hxy.symm, hy_old, by omega⟩
    · rcases Finset.mem_insert.mp hmem_p2.2 with hyp | hy_old
      · have hyp1 : y = p.1 := congrArg Prod.fst hyp
        subst hyp1
        have hsym : codegE E' p.1 x = codegE E' x p.1 := by
          unfold codegE
          congr 1
          ext v
          simp only [Finset.mem_filter]
          tauto
        exact ⟨x, hxA, hxy, hx_old, by omega⟩
      · exfalso
        have hsub_same :
            B.filter (fun v => (x, v) ∈ Eplus ∧ (y, v) ∈ Eplus) ⊆
              B.filter (fun v => (x, v) ∈ E' ∧ (y, v) ∈ E') := by
          intro v hv
          simp only [Finset.mem_filter] at hv ⊢
          by_cases hvp : v = p.2
          · subst hvp
            exact ⟨hv.1, hx_old, hy_old⟩
          · refine ⟨hv.1, ?_, ?_⟩
            · rcases Finset.mem_insert.mp hv.2.1 with heq | hmem
              · exact absurd (congrArg Prod.snd heq) hvp
              · exact hmem
            · rcases Finset.mem_insert.mp hv.2.2 with heq | hmem
              · exact absurd (congrArg Prod.snd heq) hvp
              · exact hmem
        have hle2 := Finset.card_le_card hsub_same
        change codegE Eplus x y ≤ codegE E' x y at hle2
        omega
  let S : α → Finset α := fun u' => A.filter (fun u => u ≠ u' ∧ D ≤ codegE E' u u')
  let T : α → Finset β := fun u' => B.filter (fun v => (u', v) ∈ E')
  have hdiff_sub :
      Eall \ E' ⊆ A.biUnion (fun u' => ((S u') ×ˢ (T u')).filter (fun p => adj p.1 p.2)) := by
    intro p hp
    obtain ⟨u', hu'A, hu'ne, hu'p2, hDle⟩ := hdiff_bound p hp
    have hp_all := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
    have hp_prod := Finset.mem_product.mp hp_all.1
    refine Finset.mem_biUnion.mpr ⟨u', hu'A, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_product, S, T]
    exact ⟨⟨⟨hp_prod.1, hu'ne.symm, hDle⟩, ⟨hp_prod.2, hu'p2⟩⟩, hp_all.2⟩
  have hpiece : ∀ u' ∈ A,
      (((S u') ×ˢ (T u')).filter (fun p => adj p.1 p.2)).card ≤ 6 * (T u').card := by
    intro u' hu'A
    have hcard_eq :
        (((S u') ×ˢ (T u')).filter (fun p => adj p.1 p.2)).card = bipEdges (S u') (T u') adj := by
      unfold bipEdges degL
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hcard_eq]
    have hT_le_m : (T u').card ≤ m := by
      have hsub_nb : T u' ⊆ B.filter (fun v => adj u' v) := by
        intro v hv
        simp only [T, Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, hadj'_sub u' v hv.2⟩
      exact le_trans (Finset.card_le_card hsub_nb) (hm u' hu'A)
    have hfree_sub : BipK44Free (S u') (T u') adj :=
      bipK44Free_mono hfree (Finset.filter_subset _ A) (Finset.filter_subset _ B)
        (fun _ _ _ _ h => h)
    have hdeg_ge : ∀ u ∈ S u', 3 * ((T u').card : ℝ) ^ ((3 : ℝ) / 4) ≤ (degL (T u') adj u : ℝ) := by
      intro u hu
      have hu_spec := Finset.mem_filter.mp hu
      have hsub_co : B.filter (fun v => (u, v) ∈ E' ∧ (u', v) ∈ E') ⊆
          (T u').filter (fun v => adj u v) := by
        intro v hv
        simp only [Finset.mem_filter, T] at hv ⊢
        exact ⟨⟨hv.1, hv.2.2⟩, hadj'_sub u v hv.2.1⟩
      have hcodeg_le_deg : D ≤ degL (T u') adj u :=
        le_trans hu_spec.2.2 (Finset.card_le_card hsub_co)
      have h1 : 3 * ((T u').card : ℝ) ^ ((3 : ℝ) / 4) ≤ 3 * (m : ℝ) ^ ((3 : ℝ) / 4) := by
        have hTm : ((T u').card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hT_le_m
        have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hTm (by norm_num : (0 : ℝ) ≤ 3 / 4)
        linarith
      have h2 : 3 * (m : ℝ) ^ ((3 : ℝ) / 4) ≤ (D : ℝ) := Nat.le_ceil _
      have h3 : (D : ℝ) ≤ (degL (T u') adj u : ℝ) := by exact_mod_cast hcodeg_le_deg
      linarith
    have hreal := bip_k44_free_lemma31 (S u') (T u') adj hfree_sub hdeg_ge
    exact_mod_cast hreal
  have hdiff_card : (Eall \ E').card ≤ 6 * E'.card := by
    calc
      (Eall \ E').card
          ≤ (A.biUnion (fun u' => ((S u') ×ˢ (T u')).filter (fun p => adj p.1 p.2))).card :=
        Finset.card_le_card hdiff_sub
      _ ≤ ∑ u' ∈ A, (((S u') ×ˢ (T u')).filter (fun p => adj p.1 p.2)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ u' ∈ A, 6 * (T u').card := Finset.sum_le_sum hpiece
      _ = 6 * ∑ u' ∈ A, degL B adj' u' := by rw [← Finset.mul_sum]; rfl
      _ = 6 * E'.card := by
        change 6 * bipEdges A B adj' = 6 * E'.card
        rw [hE'_card]
  have htotal : Eall.card ≤ 7 * E'.card := by
    have hsdiff : (Eall \ E').card + E'.card = Eall.card := Finset.card_sdiff_add_card_eq_card hE'_sub
    omega
  refine ⟨adj', inferInstance, hadj'_sub, ?_, ?_⟩
  · rw [← hEall_card, ← hE'_card]
    exact htotal
  · intro u huA u' hu'A hne
    exact hE'_codeg u huA u' hu'A hne

end BipartiteK44Lemmas

section AlmostBiregularAndLogStar

/-- Janzer-Sudakov Lemma 3.5 (one-sided sampling): an `M`-almost-biregular bipartite graph with
`d_B ≤ d_A` and `d_B ≥ 1` contains a nonempty subgraph with average degree strictly greater than
`d_B / 2` and maximum degree at most `8 * M * d_B` (hence `16 * M`-almost-regular). -/
theorem almost_biregular_to_almost_regular_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (adj : α → β → Prop) [DecidableRel adj]
    (M : ℝ) (hM : 1 ≤ M)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hEpos : 0 < bipEdges A B adj)
    (hdB1 : 1 ≤ (bipEdges A B adj : ℝ) / (B.card : ℝ))
    (hdBdA : (bipEdges A B adj : ℝ) / (B.card : ℝ) ≤ (bipEdges A B adj : ℝ) / (A.card : ℝ))
    (hmaxA : ∀ u ∈ A, (degL B adj u : ℝ) ≤ M * ((bipEdges A B adj : ℝ) / (A.card : ℝ)))
    (hmaxB : ∀ v ∈ B, (degR A adj v : ℝ) ≤ M * ((bipEdges A B adj : ℝ) / (B.card : ℝ))) :
    let dB : ℝ := (bipEdges A B adj : ℝ) / (B.card : ℝ)
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      0 < A'.card + B'.card ∧
      dB / 2 < (2 * (bipEdges A' B' adj : ℝ)) / ((A'.card + B'.card : ℕ) : ℝ) ∧
      (∀ u ∈ A', (degL B' adj u : ℝ) ≤ 8 * M * dB) ∧
      (∀ v ∈ B', (degR A' adj v : ℝ) ≤ M * dB) := by
  intro dB
  let e : ℝ := (bipEdges A B adj : ℝ)
  let dA : ℝ := e / (A.card : ℝ)
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
  have hepos : 0 < e := by dsimp only [e]; exact_mod_cast hEpos
  have hdB_pos : 0 < dB := div_pos hepos hBpos
  have hdA_pos : 0 < dA := div_pos hepos hApos
  let p : ℝ := dB / dA
  have hp_pos : 0 < p := div_pos hdB_pos hdA_pos
  have hp_le1 : p ≤ 1 := (div_le_one hdA_pos).mpr hdBdA
  have hp_range : ∀ v ∈ B, 0 ≤ (fun _ : β => p) v ∧ (fun _ : β => p) v ≤ 1 :=
    fun _ _ => ⟨le_of_lt hp_pos, hp_le1⟩
  have hp_card : p * (B.card : ℝ) = (A.card : ℝ) := by
    dsimp only [p, dB, dA, e]
    field_simp [ne_of_gt hApos, ne_of_gt hBpos, ne_of_gt hepos]
  have hE_B' :
      ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * (B'.card : ℝ) = (A.card : ℝ) := by
    have hcard : ∀ B' ∈ B.powerset,
        (B'.card : ℝ) = ∑ v ∈ B, if v ∈ B' then (1 : ℝ) else 0 := by
      intro B' hB'
      have hB'sub : B' ⊆ B := Finset.mem_powerset.mp hB'
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hB'sub]
    calc
      ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * (B'.card : ℝ)
          = ∑ B' ∈ B.powerset, ∑ v ∈ B,
              bernoulliWeight B (fun _ => p) B' * (if v ∈ B' then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl (fun B' hB' => ?_)
        rw [hcard B' hB', Finset.mul_sum]
      _ = ∑ v ∈ B, ∑ B' ∈ B.powerset,
            bernoulliWeight B (fun _ => p) B' * (if v ∈ B' then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ _v ∈ B, p := Finset.sum_congr rfl (fun v hv => sum_bernoulliWeight_mem B _ hv)
      _ = (B.card : ℝ) * p := by simp
      _ = (A.card : ℝ) := by rw [mul_comm, hp_card]
  have hE_deg : ∀ u ∈ A,
      ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * (degL B' adj u : ℝ) =
        p * (degL B adj u : ℝ) := by
    intro u _
    let Nu : Finset β := B.filter (fun v => adj u v)
    have hdeg_eq : ∀ B' ∈ B.powerset,
        (degL B' adj u : ℝ) = ∑ v ∈ Nu, if v ∈ B' then (1 : ℝ) else 0 := by
      intro B' hB'
      have hB'sub : B' ⊆ B := Finset.mem_powerset.mp hB'
      have hfilt : Nu.filter (fun v => v ∈ B') = B'.filter (fun v => adj u v) := by
        ext v
        simp only [Nu, Finset.mem_filter]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hB'sub h.1, h.2⟩, h.1⟩⟩
      rw [Finset.sum_boole, hfilt]
      rfl
    calc
      ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * (degL B' adj u : ℝ)
          = ∑ B' ∈ B.powerset, ∑ v ∈ Nu,
              bernoulliWeight B (fun _ => p) B' * (if v ∈ B' then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl (fun B' hB' => ?_)
        rw [hdeg_eq B' hB', Finset.mul_sum]
      _ = ∑ v ∈ Nu, ∑ B' ∈ B.powerset,
            bernoulliWeight B (fun _ => p) B' * (if v ∈ B' then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ _v ∈ Nu, p :=
        Finset.sum_congr rfl (fun v hv => sum_bernoulliWeight_mem B _ (Finset.mem_filter.mp hv).1)
      _ = p * (degL B adj u : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [mul_comm]
        rfl
  have hE_deg_sq : ∀ u ∈ A,
      ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * (degL B' adj u : ℝ) ^ 2 ≤
        p * (degL B adj u : ℝ) + (p * (degL B adj u : ℝ)) ^ 2 := by
    intro u _
    let Nu : Finset β := B.filter (fun v => adj u v)
    have hsq_eq : ∀ B' ∈ B.powerset,
        (degL B' adj u : ℝ) ^ 2 =
          ∑ v ∈ Nu, ∑ v' ∈ Nu, if v ∈ B' ∧ v' ∈ B' then (1 : ℝ) else 0 := by
      intro B' hB'
      have hB'sub : B' ⊆ B := Finset.mem_powerset.mp hB'
      have hfilt : Nu.filter (fun v => v ∈ B') = B'.filter (fun v => adj u v) := by
        ext v
        simp only [Nu, Finset.mem_filter]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hB'sub h.1, h.2⟩, h.1⟩⟩
      have h1 : (degL B' adj u : ℝ) = ∑ v ∈ Nu, if v ∈ B' then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole, hfilt]; rfl
      rw [h1, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v' _ => ?_)
      by_cases hv : v ∈ B' <;> by_cases hv' : v' ∈ B' <;> simp [hv, hv']
    have hcalc :
        ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * (degL B' adj u : ℝ) ^ 2 =
          ∑ v ∈ Nu, ∑ v' ∈ Nu,
            ∑ B' ∈ B.powerset,
              bernoulliWeight B (fun _ => p) B' * (if v ∈ B' ∧ v' ∈ B' then (1 : ℝ) else 0) := by
      calc
        ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * (degL B' adj u : ℝ) ^ 2
            = ∑ B' ∈ B.powerset, ∑ v ∈ Nu, ∑ v' ∈ Nu,
                bernoulliWeight B (fun _ => p) B' * (if v ∈ B' ∧ v' ∈ B' then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun B' hB' => ?_)
          rw [hsq_eq B' hB', Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => by rw [Finset.mul_sum])
        _ = ∑ v ∈ Nu, ∑ B' ∈ B.powerset, ∑ v' ∈ Nu,
              bernoulliWeight B (fun _ => p) B' * (if v ∈ B' ∧ v' ∈ B' then (1 : ℝ) else 0) :=
          Finset.sum_comm
        _ = ∑ v ∈ Nu, ∑ v' ∈ Nu, ∑ B' ∈ B.powerset,
              bernoulliWeight B (fun _ => p) B' * (if v ∈ B' ∧ v' ∈ B' then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hcalc]
    have hterm : ∀ v ∈ Nu, ∀ v' ∈ Nu,
        ∑ B' ∈ B.powerset,
          bernoulliWeight B (fun _ => p) B' * (if v ∈ B' ∧ v' ∈ B' then (1 : ℝ) else 0) =
            if v = v' then p else p * p := by
      intro v hv v' hv'
      have hvB := (Finset.mem_filter.mp hv).1
      have hv'B := (Finset.mem_filter.mp hv').1
      by_cases heq : v = v'
      · subst heq
        simpa [and_self] using sum_bernoulliWeight_mem B (fun _ => p) hvB
      · simp only [heq, ↓reduceIte]
        exact sum_bernoulliWeight_pair B (fun _ => p) hvB hv'B heq
    have hbound : ∀ v ∈ Nu, ∀ v' ∈ Nu,
        (if v = v' then p else p * p) ≤ (if v = v' then p else 0) + p * p := by
      intro v _ v' _
      by_cases heq : v = v'
      · simp [heq]
        positivity
      · simp [heq]
    calc
      ∑ v ∈ Nu, ∑ v' ∈ Nu,
          ∑ B' ∈ B.powerset,
            bernoulliWeight B (fun _ => p) B' * (if v ∈ B' ∧ v' ∈ B' then (1 : ℝ) else 0)
          = ∑ v ∈ Nu, ∑ v' ∈ Nu, (if v = v' then p else p * p) :=
        Finset.sum_congr rfl (fun v hv => Finset.sum_congr rfl (fun v' hv' => hterm v hv v' hv'))
      _ ≤ ∑ v ∈ Nu, ∑ v' ∈ Nu, ((if v = v' then p else 0) + p * p) :=
        Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun v' hv' => hbound v hv v' hv'))
      _ = (∑ v ∈ Nu, ∑ v' ∈ Nu, (if v = v' then p else 0)) + ∑ _v ∈ Nu, ∑ _v' ∈ Nu, (p * p) := by
        simp_rw [Finset.sum_add_distrib]
      _ = p * (Nu.card : ℝ) + (p * (Nu.card : ℝ)) ^ 2 := by
        have hdiag : ∀ v ∈ Nu, ∑ v' ∈ Nu, (if v = v' then p else 0) = p := by
          intro v hv
          simp [Finset.sum_ite_eq, hv]
        rw [Finset.sum_congr rfl hdiag]
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      _ = p * (degL B adj u : ℝ) + (p * (degL B adj u : ℝ)) ^ 2 := rfl
  let Akeep : Finset β → Finset α :=
    fun B' => A.filter (fun u => (degL B' adj u : ℝ) ≤ 8 * M * dB)
  let score : Finset β → ℝ :=
    fun B' => (bipEdges (Akeep B') B' adj : ℝ) - (dB / 4) * ((Akeep B').card + B'.card : ℝ)
  have hscore_lb : ∀ B' ∈ B.powerset,
      (bipEdges A B' adj : ℝ) -
        (∑ u ∈ A, (degL B' adj u : ℝ) ^ 2 / (8 * M * dB)) -
        (dB / 4) * ((A.card : ℝ) + (B'.card : ℝ)) ≤ score B' := by
    intro B' _
    have hAk_sub : Akeep B' ⊆ A := Finset.filter_subset _ A
    have hAk_card : ((Akeep B').card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hAk_sub
    have hloss :
        (bipEdges A B' adj : ℝ) - (bipEdges (Akeep B') B' adj : ℝ) ≤
          ∑ u ∈ A, (degL B' adj u : ℝ) ^ 2 / (8 * M * dB) := by
      have hsplit :
          (bipEdges A B' adj : ℝ) =
            (bipEdges (Akeep B') B' adj : ℝ) +
              ∑ u ∈ A.filter (fun u => ¬ (degL B' adj u : ℝ) ≤ 8 * M * dB),
                (degL B' adj u : ℝ) := by
        have hnat := Finset.sum_filter_add_sum_filter_not A
          (fun u => (degL B' adj u : ℝ) ≤ 8 * M * dB) (fun u => degL B' adj u)
        exact_mod_cast hnat.symm
      rw [hsplit]
      have hsub_le :
          ∑ u ∈ A.filter (fun u => ¬ (degL B' adj u : ℝ) ≤ 8 * M * dB), (degL B' adj u : ℝ) ≤
            ∑ u ∈ A, (degL B' adj u : ℝ) ^ 2 / (8 * M * dB) := by
        calc
          ∑ u ∈ A.filter (fun u => ¬ (degL B' adj u : ℝ) ≤ 8 * M * dB), (degL B' adj u : ℝ)
              ≤ ∑ u ∈ A.filter (fun u => ¬ (degL B' adj u : ℝ) ≤ 8 * M * dB),
                  (degL B' adj u : ℝ) ^ 2 / (8 * M * dB) := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            have hgt : 8 * M * dB < (degL B' adj u : ℝ) := by
              have := (Finset.mem_filter.mp hu).2
              linarith
            rw [le_div_iff₀ (by positivity)]
            nlinarith
          _ ≤ ∑ u ∈ A, (degL B' adj u : ℝ) ^ 2 / (8 * M * dB) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A)
              (fun _ _ _ => by positivity)
      linarith
    dsimp only [score]
    nlinarith
  have hE_edges :
      ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * (bipEdges A B' adj : ℝ) =
        dB * (A.card : ℝ) := by
    have hcast : ∀ B' : Finset β, (bipEdges A B' adj : ℝ) = ∑ u ∈ A, (degL B' adj u : ℝ) := by
      intro B'
      exact_mod_cast rfl
    calc
      ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * (bipEdges A B' adj : ℝ)
          = ∑ B' ∈ B.powerset, ∑ u ∈ A,
              bernoulliWeight B (fun _ => p) B' * (degL B' adj u : ℝ) := by
        refine Finset.sum_congr rfl (fun B' _ => by rw [hcast B', Finset.mul_sum])
      _ = ∑ u ∈ A, ∑ B' ∈ B.powerset,
            bernoulliWeight B (fun _ => p) B' * (degL B' adj u : ℝ) := Finset.sum_comm
      _ = ∑ u ∈ A, p * (degL B adj u : ℝ) := Finset.sum_congr rfl hE_deg
      _ = p * e := by
        rw [← Finset.mul_sum]
        congr 1
        dsimp only [e]
        unfold bipEdges
        push_cast
        rfl
      _ = dB * (A.card : ℝ) := by
        dsimp only [p, dB, dA, e]
        field_simp [ne_of_gt hApos, ne_of_gt hBpos, ne_of_gt hepos]
  have hE_loss :
      ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' *
          (∑ u ∈ A, (degL B' adj u : ℝ) ^ 2 / (8 * M * dB)) ≤
        (1 / 4) * dB * (A.card : ℝ) := by
    have hswap :
        ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' *
            (∑ u ∈ A, (degL B' adj u : ℝ) ^ 2 / (8 * M * dB)) =
          (∑ u ∈ A, ∑ B' ∈ B.powerset,
              bernoulliWeight B (fun _ => p) B' * (degL B' adj u : ℝ) ^ 2) / (8 * M * dB) := by
      rw [Finset.sum_div]
      calc
        ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' *
            (∑ u ∈ A, (degL B' adj u : ℝ) ^ 2 / (8 * M * dB))
            = ∑ B' ∈ B.powerset, ∑ u ∈ A,
                (bernoulliWeight B (fun _ => p) B' * (degL B' adj u : ℝ) ^ 2) / (8 * M * dB) := by
          refine Finset.sum_congr rfl (fun B' _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => by ring)
        _ = ∑ u ∈ A, ∑ B' ∈ B.powerset,
              (bernoulliWeight B (fun _ => p) B' * (degL B' adj u : ℝ) ^ 2) / (8 * M * dB) :=
          Finset.sum_comm
        _ = ∑ u ∈ A, (∑ B' ∈ B.powerset,
              bernoulliWeight B (fun _ => p) B' * (degL B' adj u : ℝ) ^ 2) / (8 * M * dB) := by
          refine Finset.sum_congr rfl (fun u _ => by rw [← Finset.sum_div])
    rw [hswap, div_le_iff₀ (by positivity)]
    have hsum_sq :
        ∑ u ∈ A, ∑ B' ∈ B.powerset,
            bernoulliWeight B (fun _ => p) B' * (degL B' adj u : ℝ) ^ 2 ≤
          ∑ u ∈ A, (p * (degL B adj u : ℝ) + (p * (degL B adj u : ℝ)) ^ 2) :=
      Finset.sum_le_sum hE_deg_sq
    have hterm_le : ∀ u ∈ A,
        p * (degL B adj u : ℝ) + (p * (degL B adj u : ℝ)) ^ 2 ≤
          (1 + M * dB) * (p * (degL B adj u : ℝ)) := by
      intro u hu
      have hμ_le : p * (degL B adj u : ℝ) ≤ M * dB := by
        have huM := hmaxA u hu
        have h1 : p * (degL B adj u : ℝ) ≤ p * (M * dA) :=
          mul_le_mul_of_nonneg_left huM (le_of_lt hp_pos)
        have h2 : p * (M * dA) = M * dB := by
          dsimp only [p]
          field_simp [ne_of_gt hdA_pos]
        linarith
      have hμ_nonneg : 0 ≤ p * (degL B adj u : ℝ) := by positivity
      nlinarith
    have hsum_pe : ∑ u ∈ A, p * (degL B adj u : ℝ) = dB * (A.card : ℝ) := by
      rw [← Finset.mul_sum]
      have h1 : (∑ u ∈ A, (degL B adj u : ℝ)) = e := by exact_mod_cast rfl
      rw [h1]
      dsimp only [p, dB, dA, e]
      field_simp [ne_of_gt hApos, ne_of_gt hBpos, ne_of_gt hepos]
    have hbound1 :
        ∑ u ∈ A, (p * (degL B adj u : ℝ) + (p * (degL B adj u : ℝ)) ^ 2) ≤
          (1 + M * dB) * (dB * (A.card : ℝ)) := by
      calc
        ∑ u ∈ A, (p * (degL B adj u : ℝ) + (p * (degL B adj u : ℝ)) ^ 2)
            ≤ ∑ u ∈ A, (1 + M * dB) * (p * (degL B adj u : ℝ)) := Finset.sum_le_sum hterm_le
        _ = (1 + M * dB) * ∑ u ∈ A, p * (degL B adj u : ℝ) := by rw [← Finset.mul_sum]
        _ = (1 + M * dB) * (dB * (A.card : ℝ)) := by rw [hsum_pe]
    have hMdB : 1 ≤ M * dB := by nlinarith
    have hdBA_pos : 0 ≤ dB * (A.card : ℝ) := by positivity
    nlinarith
  have hE_score_pos :
      0 < ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * score B' := by
    have h1 :
        ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' *
            ((bipEdges A B' adj : ℝ) -
              (∑ u ∈ A, (degL B' adj u : ℝ) ^ 2 / (8 * M * dB)) -
              (dB / 4) * ((A.card : ℝ) + (B'.card : ℝ))) ≤
          ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * score B' := by
      refine Finset.sum_le_sum (fun B' hB' => ?_)
      exact mul_le_mul_of_nonneg_left (hscore_lb B' hB')
        (bernoulliWeight_nonneg hp_range (Finset.mem_powerset.mp hB'))
    have hexp :
        ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' *
            ((bipEdges A B' adj : ℝ) -
              (∑ u ∈ A, (degL B' adj u : ℝ) ^ 2 / (8 * M * dB)) -
              (dB / 4) * ((A.card : ℝ) + (B'.card : ℝ))) =
          (∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * (bipEdges A B' adj : ℝ)) -
          (∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' *
            (∑ u ∈ A, (degL B' adj u : ℝ) ^ 2 / (8 * M * dB))) -
          (dB / 4) * ((A.card : ℝ) * (∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B') +
            ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * (B'.card : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
      have hA_term :
          ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * ((dB / 4) * (A.card : ℝ)) =
            (dB / 4) * ((A.card : ℝ) * ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B') := by
        rw [← Finset.sum_mul]
        ring
      have hB_term :
          ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * ((dB / 4) * (B'.card : ℝ)) =
            (dB / 4) * ∑ B' ∈ B.powerset, bernoulliWeight B (fun _ => p) B' * (B'.card : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hA_term, hB_term]
    rw [hexp, hE_edges, sum_bernoulliWeight, hE_B'] at h1
    have hdBA_pos : 0 < dB * (A.card : ℝ) := mul_pos hdB_pos hApos
    linarith
  obtain ⟨B', hB'sub, hscore_pos⟩ :=
    exists_subset_of_sum_bernoulliWeight_pos hp_range hE_score_pos
  have hE'_pos : 0 < bipEdges (Akeep B') B' adj := by
    by_contra h0
    have hEq0 : bipEdges (Akeep B') B' adj = 0 := by omega
    dsimp only [score] at hscore_pos
    rw [hEq0, Nat.cast_zero] at hscore_pos
    have hnn : 0 ≤ (dB / 4) * ((Akeep B').card + B'.card : ℝ) := by positivity
    linarith
  have hcard_pos : 0 < (Akeep B').card + B'.card := by
    by_contra h0
    have hA0 : Akeep B' = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hA0] at hE'_pos
    simp [bipEdges] at hE'_pos
  refine ⟨Akeep B', Finset.filter_subset _ A, B', hB'sub, hcard_pos, ?_, ?_, ?_⟩
  · have hpos_r : (0 : ℝ) < ((Akeep B').card + B'.card : ℕ) := by exact_mod_cast hcard_pos
    rw [lt_div_iff₀ hpos_r]
    dsimp only [score] at hscore_pos
    push_cast at hscore_pos ⊢
    linarith
  · intro u hu
    exact (Finset.mem_filter.mp hu).2
  · intro v hv
    have hle : degR (Akeep B') adj v ≤ degR A adj v :=
      degR_le_of_subset (Finset.filter_subset _ A) adj v
    have hcast : (degR (Akeep B') adj v : ℝ) ≤ (degR A adj v : ℝ) := by exact_mod_cast hle
    exact le_trans hcast (hmaxB v (hB'sub hv))

/-- Piecewise `log*` loss function controlling iterative bipartite regularization. -/
noncomputable def logStarLoss (M : ℕ) : ℝ :=
  if M ≤ 80 then 1
  else if M ≤ 128 then 20
  else if M ≤ 16384 then 800
  else if Real.log (M : ℝ) ≤ 1400 then 4000000
  else 10 ^ 8 * (Real.log (M : ℝ)) ^ 2

lemma logStarLoss_pos (M : ℕ) : 0 < logStarLoss M := by
  unfold logStarLoss
  split_ifs with h1 h2 h3 h4
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · push Not at h4
    have hlog_pos : 0 < Real.log (M : ℝ) := by linarith
    positivity

lemma logStarLoss_le_sq_log (M : ℕ) (hM : 2 ≤ M) :
    logStarLoss M ≤ 10 ^ 8 * (Real.log (M : ℝ)) ^ 2 := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogM : (0.69 : ℝ) < Real.log (M : ℝ) := by
    have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) h2M)
  have hsq : (0.47 : ℝ) < (Real.log (M : ℝ)) ^ 2 := by nlinarith
  unfold logStarLoss
  split_ifs <;> nlinarith

private lemma two_mul_le_pow_div8 (M : ℕ) (hM : 81 ≤ M) : 2 * M ≤ 2 ^ (M / 8 - 2) := by
  have haux : ∀ k : ℕ, 10 ≤ k → 2 * (8 * k + 7) ≤ 2 ^ (k - 2) := by
    intro k hk
    induction k with
    | zero => omega
    | succ n ih =>
      by_cases hn : n < 10
      · have hn9 : n = 9 := by omega
        subst hn9
        norm_num
      · have ih' := ih (by omega)
        have hsub : n + 1 - 2 = (n - 2) + 1 := by omega
        rw [hsub, pow_succ]
        omega
  have hk : 10 ≤ M / 8 := by omega
  have hle : M ≤ 8 * (M / 8) + 7 := by omega
  have h1 := haux (M / 8) hk
  omega

private lemma eight_q_lt (M : ℕ) (hM : 81 ≤ M) :
    8 * (Nat.ceil (Real.log (2 * (M : ℝ)) / Real.log 2) + 1) < M := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_nat := two_mul_le_pow_div8 M hM
  have hpow_real : 2 * (M : ℝ) ≤ (2 : ℝ) ^ (M / 8 - 2) := by exact_mod_cast hpow_nat
  have hlog_le : Real.log (2 * (M : ℝ)) ≤ ((M / 8 - 2 : ℕ) : ℝ) * Real.log 2 := by
    calc
      Real.log (2 * (M : ℝ)) ≤ Real.log ((2 : ℝ) ^ (M / 8 - 2)) :=
        Real.log_le_log (by positivity) hpow_real
      _ = ((M / 8 - 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
  have hdiv_le : Real.log (2 * (M : ℝ)) / Real.log 2 ≤ ((M / 8 - 2 : ℕ) : ℝ) :=
    (div_le_iff₀ hlog2_pos).mpr hlog_le
  have hceil_le : Nat.ceil (Real.log (2 * (M : ℝ)) / Real.log 2) ≤ M / 8 - 2 :=
    Nat.ceil_le.mpr hdiv_le
  omega

private lemma logStarLoss_step_le (M : ℕ) (hM : 81 ≤ M) :
    let q := Nat.ceil (Real.log (2 * (M : ℝ)) / Real.log 2) + 1
    (2 * (q : ℝ)) * logStarLoss (8 * q) ≤ logStarLoss M := by
  intro q
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hM_real_ge : (81 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hceil_bound : ∀ k : ℕ, 2 * M ≤ 2 ^ k → q ≤ k + 1 := by
    intro k hk
    have hk_real : 2 * (M : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hk
    have hlog_le : Real.log (2 * (M : ℝ)) ≤ (k : ℝ) * Real.log 2 := by
      calc
        Real.log (2 * (M : ℝ)) ≤ Real.log ((2 : ℝ) ^ k) :=
          Real.log_le_log (by positivity) hk_real
        _ = (k : ℝ) * Real.log 2 := Real.log_pow 2 k
    have hceil : Nat.ceil (Real.log (2 * (M : ℝ)) / Real.log 2) ≤ k :=
      Nat.ceil_le.mpr ((div_le_iff₀ hlog2_pos).mpr hlog_le)
    omega
  by_cases h1 : M ≤ 128
  · have hq : q ≤ 9 := hceil_bound 8 (by omega)
    have h8q : 8 * q ≤ 80 := by omega
    have hls1 : logStarLoss (8 * q) = 1 := by simp [logStarLoss, h8q]
    have hlsM : logStarLoss M = 20 := by
      have hn80 : ¬ M ≤ 80 := by omega
      simp [logStarLoss, hn80, h1]
    rw [hls1, hlsM]
    have hqr : (q : ℝ) ≤ 9 := by exact_mod_cast hq
    linarith
  · by_cases h2 : M ≤ 16384
    · have hq : q ≤ 16 := hceil_bound 15 (by omega)
      have h8q : 8 * q ≤ 128 := by omega
      have hls_le : logStarLoss (8 * q) ≤ 20 := by
        unfold logStarLoss
        split_ifs <;> norm_num
      have hlsM : logStarLoss M = 800 := by
        have hn80 : ¬ M ≤ 80 := by omega
        simp [logStarLoss, hn80, h1, h2]
      rw [hlsM]
      have hqr : (q : ℝ) ≤ 16 := by exact_mod_cast hq
      have hls_nn := le_of_lt (logStarLoss_pos (8 * q))
      nlinarith
    · by_cases h3 : Real.log (M : ℝ) ≤ 1400
      · have hlog2M : Real.log (2 * (M : ℝ)) = Real.log 2 + Real.log (M : ℝ) :=
          Real.log_mul (by norm_num) (ne_of_gt hM_pos)
        have hdiv_le : Real.log (2 * (M : ℝ)) / Real.log 2 ≤ 2030 := by
          rw [div_le_iff₀ hlog2_pos, hlog2M]
          nlinarith
        have hceil_le : Nat.ceil (Real.log (2 * (M : ℝ)) / Real.log 2) ≤ 2030 :=
          Nat.ceil_le.mpr hdiv_le
        have hq : q ≤ 2031 := by omega
        have h8q : 8 * q ≤ 16384 := by omega
        have hls_le : logStarLoss (8 * q) ≤ 800 := by
          unfold logStarLoss
          split_ifs <;> norm_num
        have hlsM : logStarLoss M = 4000000 := by
          have hn80 : ¬ M ≤ 80 := by omega
          simp [logStarLoss, hn80, h1, h2, h3]
        rw [hlsM]
        have hqr : (q : ℝ) ≤ 2031 := by exact_mod_cast hq
        have hls_nn := le_of_lt (logStarLoss_pos (8 * q))
        nlinarith
      · have hlogM_gt : 1400 < Real.log (M : ℝ) := by linarith
        have hq_real_le : (q : ℝ) ≤ 1.5 * Real.log (M : ℝ) := by
          have h2M_ge1 : (1 : ℝ) ≤ 2 * (M : ℝ) := by linarith
          have hratio_nn : 0 ≤ Real.log (2 * (M : ℝ)) / Real.log 2 :=
            div_nonneg (Real.log_nonneg h2M_ge1) (le_of_lt hlog2_pos)
          have hceil_lt : (Nat.ceil (Real.log (2 * (M : ℝ)) / Real.log 2) : ℝ) <
              Real.log (2 * (M : ℝ)) / Real.log 2 + 1 := Nat.ceil_lt_add_one hratio_nn
          have hlog2M : Real.log (2 * (M : ℝ)) = Real.log 2 + Real.log (M : ℝ) :=
            Real.log_mul (by norm_num) (ne_of_gt hM_pos)
          have hdiv_le : Real.log (M : ℝ) / Real.log 2 ≤ 1.45 * Real.log (M : ℝ) := by
            rw [div_le_iff₀ hlog2_pos]
            nlinarith
          have hq_cast : (q : ℝ) = (Nat.ceil (Real.log (2 * (M : ℝ)) / Real.log 2) : ℝ) + 1 := by
            dsimp only [q]
            push_cast
            rfl
          rw [hq_cast]
          have hsplit : Real.log (2 * (M : ℝ)) / Real.log 2 = 1 + Real.log (M : ℝ) / Real.log 2 := by
            rw [hlog2M, add_div, div_self (ne_of_gt hlog2_pos)]
          linarith
        have hlsM : logStarLoss M = 10 ^ 8 * (Real.log (M : ℝ)) ^ 2 := by
          have hn80 : ¬ M ≤ 80 := by omega
          simp [logStarLoss, hn80, h1, h2, h3]
        rw [hlsM]
        by_cases h8q_le : Real.log ((8 * q : ℕ) : ℝ) ≤ 1400
        · have hls_le : logStarLoss (8 * q) ≤ 4000000 := by
            unfold logStarLoss
            split_ifs <;> norm_num
          have hls_nn := le_of_lt (logStarLoss_pos (8 * q))
          have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          nlinarith
        · have hlog8q_gt : 1400 < Real.log ((8 * q : ℕ) : ℝ) := by linarith
          have h8q_real : ((8 * q : ℕ) : ℝ) ≤ 12 * Real.log (M : ℝ) := by
            push_cast
            linarith
          have h8q_pos : (0 : ℝ) < ((8 * q : ℕ) : ℝ) := by
            have : 0 < 8 * q := by dsimp only [q]; omega
            exact_mod_cast this
          have hlog8q_le : Real.log ((8 * q : ℕ) : ℝ) ≤ Real.log (12 * Real.log (M : ℝ)) :=
            Real.log_le_log h8q_pos h8q_real
          have hlogM_huge : 30000 < Real.log (M : ℝ) := by
            by_contra hle
            push Not at hle
            have h12_le : 12 * Real.log (M : ℝ) ≤ Real.exp 1400 := by
              have h1 : (12 * Real.log (M : ℝ)) ≤ 360000 := by linarith
              have h2 : (360000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
              have h3 : (2 : ℝ) ^ (20 : ℕ) ≤ (Real.exp 1) ^ (20 : ℕ) := by
                apply pow_le_pow_left₀ (by norm_num)
                have := Real.add_one_le_exp (1 : ℝ)
                linarith
              have h4 : (Real.exp 1) ^ (20 : ℕ) = Real.exp 20 := by
                rw [← Real.exp_nat_mul]
                norm_num
              have h5 : Real.exp 20 ≤ Real.exp 1400 := Real.exp_le_exp.mpr (by norm_num)
              linarith
            have hlog_le := Real.log_le_log (by linarith : 0 < 12 * Real.log (M : ℝ)) h12_le
            rw [Real.log_exp] at hlog_le
            linarith
          have h8q_gt_16384 : ¬ 8 * q ≤ 16384 := by
            intro hle
            have hr : ((8 * q : ℕ) : ℝ) ≤ Real.exp 1400 := by
              have h1 : ((8 * q : ℕ) : ℝ) ≤ 16384 := by exact_mod_cast hle
              have h2 : (16384 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
              have h3 : (2 : ℝ) ^ (20 : ℕ) ≤ (Real.exp 1) ^ (20 : ℕ) := by
                apply pow_le_pow_left₀ (by norm_num)
                have := Real.add_one_le_exp (1 : ℝ)
                linarith
              have h4 : (Real.exp 1) ^ (20 : ℕ) = Real.exp 20 := by
                rw [← Real.exp_nat_mul]
                norm_num
              have h5 : Real.exp 20 ≤ Real.exp 1400 := Real.exp_le_exp.mpr (by norm_num)
              linarith
            have hlog_le := Real.log_le_log h8q_pos hr
            rw [Real.log_exp] at hlog_le
            linarith
          have hls8q : logStarLoss (8 * q) = 10 ^ 8 * (Real.log ((8 * q : ℕ) : ℝ)) ^ 2 := by
            have hn1 : ¬ 8 * q ≤ 80 := by omega
            have hn2 : ¬ 8 * q ≤ 128 := by omega
            simp only [logStarLoss, hn1, hn2, h8q_gt_16384, h8q_le, ↓reduceIte]
          rw [hls8q]
          set x : ℝ := Real.log (M : ℝ)
          set y : ℝ := Real.log ((8 * q : ℕ) : ℝ)
          have hlog8q_nn : 0 ≤ y := by linarith
          have h12_pos : 0 < 12 * x := by linarith
          have hlog12_bound : Real.log (12 * x) ≤ 4 * (12 * x) ^ ((1 : ℝ) / 4) := by
            have hz_pos : 0 < (12 * x) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos h12_pos _
            have hlog_z := Real.log_le_sub_one_of_pos hz_pos
            rw [Real.log_rpow h12_pos] at hlog_z
            linarith
          have hsq_bound : 3 * (Real.log (12 * x)) ^ 2 ≤ x := by
            set t : ℝ := (12 * x) ^ ((1 : ℝ) / 2)
            have ht_nn : 0 ≤ t := Real.rpow_nonneg (le_of_lt h12_pos) _
            have h1 : (Real.log (12 * x)) ^ 2 ≤ 16 * t := by
              have hle2 := pow_le_pow_left₀ (le_trans hlog8q_nn hlog8q_le) hlog12_bound 2
              have hrp : ((12 * x) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) = t := by
                dsimp only [t]
                rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h12_pos)]
                norm_num
              calc
                (Real.log (12 * x)) ^ 2
                    ≤ (4 * (12 * x) ^ ((1 : ℝ) / 4)) ^ 2 := hle2
                _ = 16 * ((12 * x) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) := by ring
                _ = 16 * t := by rw [hrp]
            have ht_sq : t ^ 2 = 12 * x := by
              dsimp only [t]
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h12_pos)]
              norm_num
            have h2 : (48 * t) ^ 2 ≤ x ^ 2 := by
              calc
                (48 * t) ^ 2 = 2304 * t ^ 2 := by ring
                _ = 2304 * (12 * x) := by rw [ht_sq]
                _ = 27648 * x := by ring
                _ ≤ x ^ 2 := by nlinarith only [hlogM_huge]
            have h3 : 48 * t ≤ x := by nlinarith only [h2, ht_nn, hlogM_huge]
            linarith
          have hsq8q : y ^ 2 ≤ (Real.log (12 * x)) ^ 2 :=
            pow_le_pow_left₀ hlog8q_nn hlog8q_le 2
          have hy2_le : y ^ 2 ≤ x / 3 := by linarith
          calc
            2 * (q : ℝ) * (10 ^ 8 * y ^ 2)
                ≤ (3 * x) * (10 ^ 8 * (x / 3)) := by
              apply mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
            _ = 10 ^ 8 * x ^ 2 := by ring

/-- Iterative `log*` bipartite regularization: starting from a bipartite graph `(A, B, adj)` where
`A` is 4-almost-regular and `B` is `M`-almost-regular, produces a nonempty `80`-almost-biregular
sub-bipartite graph whose minimum side average degree drops by at most `logStarLoss M`. -/
theorem bipartite_logstar_almost_biregular.{u} :
    ∀ M : ℕ, ∀ {α β : Type u} [DecidableEq α] [DecidableEq β]
      (A : Finset α) (B : Finset β) (adj : α → β → Prop) [DecidableRel adj],
      A.Nonempty → B.Nonempty → 0 < bipEdges A B adj →
      (∀ u ∈ A, (degL B adj u : ℝ) ≤ 4 * ((bipEdges A B adj : ℝ) / (A.card : ℝ))) →
      (∀ v ∈ B, (degR A adj v : ℝ) ≤ (M : ℝ) * ((bipEdges A B adj : ℝ) / (B.card : ℝ))) →
      ∃ A' ⊆ A, ∃ B' ⊆ B,
        A'.Nonempty ∧ B'.Nonempty ∧ 0 < bipEdges A' B' adj ∧
        min ((bipEdges A B adj : ℝ) / (A.card : ℝ)) ((bipEdges A B adj : ℝ) / (B.card : ℝ)) /
          logStarLoss M ≤
          min ((bipEdges A' B' adj : ℝ) / (A'.card : ℝ)) ((bipEdges A' B' adj : ℝ) / (B'.card : ℝ)) ∧
        (∀ u ∈ A', (degL B' adj u : ℝ) ≤ 80 * ((bipEdges A' B' adj : ℝ) / (A'.card : ℝ))) ∧
        (∀ v ∈ B', (degR A' adj v : ℝ) ≤ 80 * ((bipEdges A' B' adj : ℝ) / (B'.card : ℝ))) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro α β _ _ A B adj _ hAne hBne hEpos hmaxA hmaxB
    let e : ℝ := (bipEdges A B adj : ℝ)
    let dA : ℝ := e / (A.card : ℝ)
    let dB : ℝ := e / (B.card : ℝ)
    have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
    have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
    have hepos : 0 < e := by dsimp only [e]; exact_mod_cast hEpos
    have hdA_pos : 0 < dA := div_pos hepos hApos
    have hdB_pos : 0 < dB := div_pos hepos hBpos
    by_cases hM80 : M ≤ 80
    · refine ⟨A, Finset.Subset.refl A, B, Finset.Subset.refl B, hAne, hBne, hEpos, ?_, ?_, ?_⟩
      · have hls1 : logStarLoss M = 1 := by simp [logStarLoss, hM80]
        rw [hls1, div_one]
      · intro u hu
        have := hmaxA u hu
        linarith
      · intro v hv
        have hMr : (M : ℝ) ≤ 80 := by exact_mod_cast hM80
        have := hmaxB v hv
        nlinarith
    · have hM81 : 81 ≤ M := by omega
      let B1 : Finset β := B.filter (fun v => dB / 2 ≤ (degR A adj v : ℝ))
      have he1_ge : e / 2 ≤ (bipEdges A B1 adj : ℝ) := by
        have hsplit :
            (bipEdges A B adj : ℝ) =
              (bipEdges A B1 adj : ℝ) +
                ∑ v ∈ B.filter (fun v => ¬ dB / 2 ≤ (degR A adj v : ℝ)), (degR A adj v : ℝ) := by
          have h1 : bipEdges A B adj = ∑ v ∈ B, degR A adj v := bipEdges_eq_sum_degR A B adj
          have h2 : bipEdges A B1 adj = ∑ v ∈ B1, degR A adj v := bipEdges_eq_sum_degR A B1 adj
          have hnat := Finset.sum_filter_add_sum_filter_not B
            (fun v => dB / 2 ≤ (degR A adj v : ℝ)) (fun v => degR A adj v)
          rw [h1, h2]
          exact_mod_cast hnat.symm
        have hsmall :
            ∑ v ∈ B.filter (fun v => ¬ dB / 2 ≤ (degR A adj v : ℝ)), (degR A adj v : ℝ) ≤ e / 2 := by
          calc
            ∑ v ∈ B.filter (fun v => ¬ dB / 2 ≤ (degR A adj v : ℝ)), (degR A adj v : ℝ)
                ≤ ∑ _v ∈ B.filter (fun v => ¬ dB / 2 ≤ (degR A adj v : ℝ)), (dB / 2) := by
              refine Finset.sum_le_sum (fun v hv => ?_)
              have := (Finset.mem_filter.mp hv).2
              linarith
            _ ≤ ∑ _v ∈ B, (dB / 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ B) (fun _ _ _ => by linarith)
            _ = (B.card : ℝ) * (dB / 2) := by simp
            _ = e / 2 := by
              dsimp only [dB]
              rw [← mul_div_assoc, mul_div_cancel₀ _ (ne_of_gt hBpos)]
        linarith
      have hB1_range : ∀ v : ↑B1, dB / 2 ≤ (degR A adj v.1 : ℝ) ∧ (degR A adj v.1 : ℝ) ≤ (M : ℝ) * dB := by
        intro v
        have hv1 := Finset.mem_filter.mp v.2
        exact ⟨hv1.2, hmaxB v.1 hv1.1⟩
      have hMr_ge : dB / 2 ≤ (M : ℝ) * dB := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
        nlinarith
      obtain ⟨k, _, Vk, hVk_mem, hVk_sum, hVk_ratio⟩ :=
        dyadic_bucket_pigeonhole (V := ↑B1) (fun v => (degR A adj v.1 : ℝ)) (dB / 2) ((M : ℝ) * dB) 2
          (by linarith) hMr_ge (by norm_num) hB1_range
      let q : ℕ := Nat.ceil (Real.log (2 * (M : ℝ)) / Real.log 2) + 1
      have hdiv_eq : ((M : ℝ) * dB) / (dB / 2) = 2 * (M : ℝ) := by
        field_simp [ne_of_gt hdB_pos]
      rw [hdiv_eq] at hVk_sum
      let B2 : Finset β := Vk.image Subtype.val
      have hB2_sub_B1 : B2 ⊆ B1 := by
        intro v hv
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
        exact x.2
      have hB2_sub : B2 ⊆ B := Finset.Subset.trans hB2_sub_B1 (Finset.filter_subset _ B)
      have hB2_sum : (bipEdges A B2 adj : ℝ) = ∑ v ∈ Vk, (degR A adj v.1 : ℝ) := by
        rw [bipEdges_eq_sum_degR]
        have hnat : ∑ v ∈ B2, degR A adj v = ∑ x ∈ Vk, degR A adj x.1 :=
          Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
        exact_mod_cast hnat
      have hB1_sum : ∑ v : ↑B1, (degR A adj v.1 : ℝ) = (bipEdges A B1 adj : ℝ) := by
        rw [bipEdges_eq_sum_degR]
        have hnat : ∑ v : ↑B1, degR A adj v.1 = ∑ v ∈ B1, degR A adj v :=
          Finset.sum_coe_sort B1 (fun v => degR A adj v)
        exact_mod_cast hnat
      rw [hB1_sum, ← hB2_sum] at hVk_sum
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.succ_pos _
      have he2_ge : e / (2 * (q : ℝ)) ≤ (bipEdges A B2 adj : ℝ) := by
        have h1 : (e / 2) / (q : ℝ) ≤ (bipEdges A B1 adj : ℝ) / (q : ℝ) :=
          div_le_div_of_nonneg_right he1_ge (le_of_lt hq_pos)
        have h2 : (e / 2) / (q : ℝ) = e / (2 * (q : ℝ)) := by ring
        change (bipEdges A B1 adj : ℝ) / (q : ℝ) ≤ (bipEdges A B2 adj : ℝ) at hVk_sum
        linarith
      have hE2_pos : 0 < bipEdges A B2 adj := by
        have hpos_r : (0 : ℝ) < (bipEdges A B2 adj : ℝ) := lt_of_lt_of_le (by positivity) he2_ge
        exact_mod_cast hpos_r
      have hB2_ne : B2.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h0 : bipEdges A B2 adj = 0 := by
          unfold bipEdges degL
          rw [hempty]
          exact Finset.sum_eq_zero (fun _ _ => rfl)
        omega
      have hB2_pos : (0 : ℝ) < (B2.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB2_ne
      let dA2 : ℝ := (bipEdges A B2 adj : ℝ) / (A.card : ℝ)
      let dB2 : ℝ := (bipEdges A B2 adj : ℝ) / (B2.card : ℝ)
      have hdA2_ge : dA / (2 * (q : ℝ)) ≤ dA2 := by
        dsimp only [dA, dA2]
        have h1 := div_le_div_of_nonneg_right he2_ge (le_of_lt hApos)
        have h2 : e / (2 * (q : ℝ)) / (A.card : ℝ) = e / (A.card : ℝ) / (2 * (q : ℝ)) := by ring
        linarith
      have hdB2_ge : dB / 2 ≤ dB2 := by
        have hsum_lb : (B2.card : ℝ) * (dB / 2) ≤ (bipEdges A B2 adj : ℝ) := by
          rw [bipEdges_eq_sum_degR]
          have h1 : ∑ _v ∈ B2, (dB / 2) ≤ ∑ v ∈ B2, (degR A adj v : ℝ) := by
            refine Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp (hB2_sub_B1 hv)).2)
          rw [Finset.sum_const, nsmul_eq_mul] at h1
          exact_mod_cast h1
        exact (le_div_iff₀ hB2_pos).mpr (by linarith)
      have hmaxB2 : ∀ v ∈ B2, (degR A adj v : ℝ) ≤ 4 * dB2 := by
        intro v hv
        obtain ⟨x, hxVk, rfl⟩ := Finset.mem_image.mp hv
        have hsum_ub : (B2.card : ℝ) * (degR A adj x.1 : ℝ) ≤ 2 * (bipEdges A B2 adj : ℝ) := by
          have h1 : ∑ _w ∈ B2, (degR A adj x.1 : ℝ) ≤ ∑ w ∈ B2, 2 * (degR A adj w : ℝ) := by
            refine Finset.sum_le_sum (fun w hw => ?_)
            obtain ⟨y, hyVk, rfl⟩ := Finset.mem_image.mp hw
            exact hVk_ratio x hxVk y hyVk
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
          have h2 : (∑ w ∈ B2, (degR A adj w : ℝ)) = (bipEdges A B2 adj : ℝ) := by
            rw [bipEdges_eq_sum_degR]
            exact_mod_cast rfl
          linarith
        have hle2 : (degR A adj x.1 : ℝ) ≤ 2 * dB2 := by
          dsimp only [dB2]
          rw [mul_div_assoc', le_div_iff₀ hB2_pos]
          linarith
        have hdB2_nn : 0 ≤ dB2 := by positivity
        linarith
      have hmaxA2 : ∀ u ∈ A, (degL B2 adj u : ℝ) ≤ ((8 * q : ℕ) : ℝ) * dA2 := by
        intro u hu
        have hle1 : (degL B2 adj u : ℝ) ≤ (degL B adj u : ℝ) := by
          exact_mod_cast degL_le_of_subset hB2_sub adj u
        have hle2 := hmaxA u hu
        have hle3 : 4 * dA ≤ (8 * (q : ℝ)) * dA2 := by
          have := mul_le_mul_of_nonneg_left hdA2_ge (by positivity : (0 : ℝ) ≤ 8 * (q : ℝ))
          have hsimp : 8 * (q : ℝ) * (dA / (2 * (q : ℝ))) = 4 * dA := by
            field_simp [ne_of_gt hq_pos]
            ring
          linarith
        push_cast
        linarith
      have h8q_lt : 8 * q < M := eight_q_lt M hM81
      have hflip2 : bipEdges B2 A (fun v u => adj u v) = bipEdges A B2 adj :=
        bipEdges_flip A B2 adj
      obtain ⟨B', hB'sub, A', hA'sub, hB'ne, hA'ne, hE'pos, hmin_ge, hmaxB', hmaxA'⟩ :=
        ih (8 * q) h8q_lt (α := β) (β := α) B2 A (fun v u => adj u v) hB2_ne hAne
          (by rw [hflip2]; exact hE2_pos)
          (fun v hv => by rw [hflip2, degL_flip]; exact hmaxB2 v hv)
          (fun u hu => by rw [hflip2, degR_flip]; exact hmaxA2 u hu)
      have hflip' : bipEdges B' A' (fun v u => adj u v) = bipEdges A' B' adj :=
        bipEdges_flip A' B' adj
      refine ⟨A', hA'sub, B', Finset.Subset.trans hB'sub hB2_sub, hA'ne, hB'ne, ?_, ?_, ?_, ?_⟩
      · rwa [← hflip']
      · have hmin2 : min dA dB / (2 * (q : ℝ)) ≤ min dB2 dA2 := by
          refine le_min ?_ ?_
          · have h1 : min dA dB ≤ dB := min_le_right _ _
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
            have h2 : dB / (2 * (q : ℝ)) ≤ dB / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
            have h3 : min dA dB / (2 * (q : ℝ)) ≤ dB / (2 * (q : ℝ)) :=
              div_le_div_of_nonneg_right h1 (by positivity)
            linarith
          · have h1 : min dA dB ≤ dA := min_le_left _ _
            have h2 : min dA dB / (2 * (q : ℝ)) ≤ dA / (2 * (q : ℝ)) :=
              div_le_div_of_nonneg_right h1 (by positivity)
            linarith
        have hstep := logStarLoss_step_le M hM81
        have hls8_pos := logStarLoss_pos (8 * q)
        have hlsM_pos := logStarLoss_pos M
        have hmin_nn : 0 ≤ min dA dB := le_min (le_of_lt hdA_pos) (le_of_lt hdB_pos)
        have hchain :
            min dA dB / logStarLoss M ≤ min dB2 dA2 / logStarLoss (8 * q) := by
          calc
            min dA dB / logStarLoss M
                ≤ min dA dB / ((2 * (q : ℝ)) * logStarLoss (8 * q)) :=
              div_le_div_of_nonneg_left hmin_nn (mul_pos (by positivity) hls8_pos) hstep
            _ = (min dA dB / (2 * (q : ℝ))) / logStarLoss (8 * q) := by rw [div_mul_eq_div_div]
            _ ≤ min dB2 dA2 / logStarLoss (8 * q) :=
              div_le_div_of_nonneg_right hmin2 (le_of_lt hls8_pos)
        rw [hflip2, hflip'] at hmin_ge
        rw [min_comm ((bipEdges A' B' adj : ℝ) / (A'.card : ℝ))]
        exact le_trans hchain hmin_ge
      · intro u hu
        have h := hmaxA' u hu
        rwa [hflip', degR_flip] at h
      · intro v hv
        have h := hmaxB' v hv
        rwa [hflip', degL_flip] at h

/-- Symmetric wrapper around Lemma 3.5: any `80`-almost-biregular bipartite graph with
`min(d_A, d_B) ≥ 1` contains a nonempty subgraph with average degree strictly greater than
`min(d_A, d_B) / 2` and maximum degree at most `640 * min(d_A, d_B)` (hence `1280`-almost-regular). -/
theorem almost_biregular80_to_almost_regular {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (adj : α → β → Prop) [DecidableRel adj]
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hEpos : 0 < bipEdges A B adj)
    (hmin1 : 1 ≤ min ((bipEdges A B adj : ℝ) / (A.card : ℝ)) ((bipEdges A B adj : ℝ) / (B.card : ℝ)))
    (hmaxA : ∀ u ∈ A, (degL B adj u : ℝ) ≤ 80 * ((bipEdges A B adj : ℝ) / (A.card : ℝ)))
    (hmaxB : ∀ v ∈ B, (degR A adj v : ℝ) ≤ 80 * ((bipEdges A B adj : ℝ) / (B.card : ℝ))) :
    let dMin : ℝ := min ((bipEdges A B adj : ℝ) / (A.card : ℝ)) ((bipEdges A B adj : ℝ) / (B.card : ℝ))
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      0 < A'.card + B'.card ∧
      dMin / 2 < (2 * (bipEdges A' B' adj : ℝ)) / ((A'.card + B'.card : ℕ) : ℝ) ∧
      (∀ u ∈ A', (degL B' adj u : ℝ) ≤ 640 * dMin) ∧
      (∀ v ∈ B', (degR A' adj v : ℝ) ≤ 640 * dMin) := by
  intro dMin
  by_cases hle : (bipEdges A B adj : ℝ) / (B.card : ℝ) ≤ (bipEdges A B adj : ℝ) / (A.card : ℝ)
  · have hdMin : dMin = (bipEdges A B adj : ℝ) / (B.card : ℝ) := min_eq_right hle
    change 1 ≤ dMin at hmin1
    rw [hdMin] at hmin1 ⊢
    obtain ⟨A', hA', B', hB', hpos, havg, hmaxA', hmaxB'⟩ :=
      almost_biregular_to_almost_regular_le A B adj 80 (by norm_num) hAne hBne hEpos hmin1 hle
        hmaxA hmaxB
    refine ⟨A', hA', B', hB', hpos, havg, ?_, ?_⟩
    · intro u hu
      have := hmaxA' u hu
      linarith
    · intro v hv
      have := hmaxB' v hv
      have hdnn : 0 ≤ (bipEdges A B adj : ℝ) / (B.card : ℝ) := by positivity
      linarith
  · push Not at hle
    have hdMin : dMin = (bipEdges A B adj : ℝ) / (A.card : ℝ) := min_eq_left (le_of_lt hle)
    change 1 ≤ dMin at hmin1
    rw [hdMin] at hmin1 ⊢
    have hflip : bipEdges B A (fun v u => adj u v) = bipEdges A B adj := bipEdges_flip A B adj
    obtain ⟨B', hB', A', hA', hpos, havg, hmaxB', hmaxA'⟩ :=
      almost_biregular_to_almost_regular_le B A (fun v u => adj u v) 80 (by norm_num) hBne hAne
        (by rw [hflip]; exact hEpos)
        (by rw [hflip]; exact hmin1)
        (by rw [hflip]; exact le_of_lt hle)
        (fun v hv => by rw [hflip, degL_flip]; exact hmaxB v hv)
        (fun u hu => by rw [hflip, degR_flip]; exact hmaxA u hu)
    have hflip' : bipEdges B' A' (fun v u => adj u v) = bipEdges A' B' adj :=
      bipEdges_flip A' B' adj
    refine ⟨A', hA', B', hB', by omega, ?_, ?_, ?_⟩
    · rw [hflip, hflip'] at havg
      have hcomm : A'.card + B'.card = B'.card + A'.card := Nat.add_comm _ _
      rwa [hcomm]
    · intro u hu
      have h := hmaxA' u hu
      rw [hflip, degR_flip] at h
      have hdnn : 0 ≤ (bipEdges A B adj : ℝ) / (A.card : ℝ) := by positivity
      linarith
    · intro v hv
      have h := hmaxB' v hv
      rw [hflip, degL_flip] at h
      linarith

end AlmostBiregularAndLogStar

end Conjectures.Erdos.P585
