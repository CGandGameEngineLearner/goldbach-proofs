import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothSpatialWeightAndCollisions
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RWIncrements

namespace TothOCW

open MeasureTheory Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

/-! ## Section 3: Forbidden Same-Slice Collision Event (Zero Real Mass) -/

/-- The measurable forbidden same-slice self-collision event `F ⊆ ℕ × (ℚ → Fin d → ℤ)`:
two distinct laps `a < b < j` occupy the exact same lattice site at some rational offset `q ∈ [0, 1)`. -/
def forbiddenEvent (d : ℕ) : Set (ℕ × (ℚ → Fin d → ℤ)) :=
  {p | ∃ a b : ℕ, a < b ∧ b < p.1 ∧ ∃ q : ℚ, 0 ≤ q ∧ q < 1 ∧
    p.2 ((a : ℚ) + q) = p.2 ((b : ℚ) + q)}

lemma measurableSet_forbiddenEvent (d : ℕ) : MeasurableSet (forbiddenEvent d) := by
  have heq : forbiddenEvent d =
      ⋃ a : ℕ, ⋃ b : ℕ, ⋃ q : ℚ,
        if a < b ∧ 0 ≤ q ∧ q < 1 then
          ({p : ℕ × (ℚ → Fin d → ℤ) | b < p.1} ∩
           {p : ℕ × (ℚ → Fin d → ℤ) | p.2 ((a : ℚ) + q) = p.2 ((b : ℚ) + q)})
        else ∅ := by
    ext ⟨j, γ⟩
    simp only [forbiddenEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨a, b, hab, hbj, q, hq0, hq1, heq⟩
      exact ⟨a, b, q, by simp [hab, hq0, hq1, hbj, heq]⟩
    · rintro ⟨a, b, q, hmem⟩
      by_cases hc : a < b ∧ 0 ≤ q ∧ q < 1
      · simp only [hc] at hmem
        exact ⟨a, b, hc.1, hmem.1, q, hc.2.1, hc.2.2, hmem.2⟩
      · simp [hc] at hmem
  rw [heq]
  refine MeasurableSet.iUnion (fun a => MeasurableSet.iUnion (fun b => MeasurableSet.iUnion (fun q => ?_)))
  split_ifs
  · refine MeasurableSet.inter ?_ ?_
    · exact measurable_fst (MeasurableSet.of_discrete (s := {j : ℕ | b < j}))
    · have hdiag : {p : ℕ × (ℚ → Fin d → ℤ) | p.2 ((a : ℚ) + q) = p.2 ((b : ℚ) + q)} =
          ⋃ z : Fin d → ℤ,
            ((fun p : ℕ × (ℚ → Fin d → ℤ) => p.2 ((a : ℚ) + q)) ⁻¹' {z} ∩
             (fun p : ℕ × (ℚ → Fin d → ℤ) => p.2 ((b : ℚ) + q)) ⁻¹' {z}) := by
        ext ⟨j, γ⟩; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h => ⟨γ ((a : ℚ) + q), rfl, h.symm⟩, fun ⟨z, h1, h2⟩ => h1.trans h2.symm⟩
      rw [hdiag]
      exact MeasurableSet.iUnion (fun z =>
        ((measurable_pi_apply ((a : ℚ) + q)).comp measurable_snd (MeasurableSet.singleton z)).inter
        ((measurable_pi_apply ((b : ℚ) + q)).comp measurable_snd (MeasurableSet.singleton z)))
  · exact MeasurableSet.empty

/-- Deterministic exclusion: no real first-hit trajectory `recX ω x j` (with `hit ω {x, y} x y j`)
can lie in `forbiddenEvent d`, because `perm (q * β) ω` and `perm β ω` are permutations! -/
lemma recX_not_mem_forbiddenEvent {d : ℕ} {Ω : Type} {β : ℝ}
    (perm : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (ω : Ω) (x y : Fin d → ℤ) (j : ℕ)
    (hhit : 0 < j ∧ (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[j] x = y ∧
      ∀ k : ℕ, 0 < k → k < j → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ∉ ({x, y} : Finset (Fin d → ℤ))) :
    (j, fun u : ℚ =>
      let t := min (j : ℝ) (max 0 (u : ℝ))
      perm ((t - (⌊t⌋₊ : ℝ)) * β) ω ((perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[⌊t⌋₊] x)) ∉
      forbiddenEvent d := by
  rintro ⟨a, b, hab, hbj, q, hq0, hq1, heq⟩
  have hq0R : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
  have hq1R : (q : ℝ) < 1 := by exact_mod_cast hq1
  have hta : min (j : ℝ) (max 0 (((a : ℚ) + q : ℚ) : ℝ)) = (a : ℝ) + (q : ℝ) := by
    push_cast
    have ha_lt : (a : ℝ) + (q : ℝ) ≤ (j : ℝ) := by
      have : (a : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show a + 1 ≤ j by omega)
      linarith
    rw [max_eq_right (by positivity), min_eq_right ha_lt]
  have htb : min (j : ℝ) (max 0 (((b : ℚ) + q : ℚ) : ℝ)) = (b : ℝ) + (q : ℝ) := by
    push_cast
    have hb_lt : (b : ℝ) + (q : ℝ) ≤ (j : ℝ) := by
      have : (b : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show b + 1 ≤ j by omega)
      linarith
    rw [max_eq_right (by positivity), min_eq_right hb_lt]
  have hfa : ⌊(a : ℝ) + (q : ℝ)⌋₊ = a := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  have hfb : ⌊(b : ℝ) + (q : ℝ)⌋₊ = b := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  dsimp only at heq
  rw [hta, htb, hfa, hfb, remove_first_term, remove_first_term] at heq
  have horb_eq : (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[a] x =
      (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[b] x := (perm ((q : ℝ) * β) ω).injective heq
  have hdecomp : (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[b] x =
      (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[a] ((perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[b - a] x) := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab.le]
  rw [hdecomp] at horb_eq
  have hret : (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[b - a] x = x :=
    ((perm β ω).injective.iterate a horb_eq).symm
  have hnot := hhit.2.2 (b - a) (by omega) (by omega)
  rw [hret] at hnot
  exact hnot (Finset.mem_insert_self x {y})

lemma realM_forbiddenEvent_eq_zero {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {β : ℝ} (perm : ℝ → Ω → Equiv.Perm (Fin d → ℤ))
    (x y : Fin d → ℤ) (flag : Bool) :
    (μ {ω | (flag = true → ∀ k : ℕ, 0 < k → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ≠ x) ∧
      ∃ j, (0 < j ∧ (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[j] x = y ∧
        ∀ k : ℕ, 0 < k → k < j → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ∉ ({x, y} : Finset (Fin d → ℤ))) ∧
      (j, fun u : ℚ =>
        let t := min (j : ℝ) (max 0 (u : ℝ))
        perm ((t - (⌊t⌋₊ : ℝ)) * β) ω ((perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[⌊t⌋₊] x)) ∈
        forbiddenEvent d}).toReal = 0 := by
  have hempty : {ω | (flag = true → ∀ k : ℕ, 0 < k → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ≠ x) ∧
      ∃ j, (0 < j ∧ (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[j] x = y ∧
        ∀ k : ℕ, 0 < k → k < j → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ∉ ({x, y} : Finset (Fin d → ℤ))) ∧
      (j, fun u : ℚ =>
        let t := min (j : ℝ) (max 0 (u : ℝ))
        perm ((t - (⌊t⌋₊ : ℝ)) * β) ω ((perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[⌊t⌋₊] x)) ∈
        forbiddenEvent d} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, j, hhit, hF⟩
    exact recX_not_mem_forbiddenEvent perm ω x y j hhit hF
  rw [hempty, measure_empty, ENNReal.toReal_zero]

/-! ## Section 4: Paley-Zygmund Bridge Lower Bound on `refM x y (forbiddenEvent d)` -/

/-- Exact first-moment identity for a single lag-`β` zero-increment event inside a `j`-lap RW bridge. -/
private lemma bridge_single_zero_inc {d : ℕ}
    (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ dir t, Measurable (Nproc dir t))
    (hN0 : ∀ dir ξ, Nproc dir 0 ξ = 0)
    (hMono : ∀ dir ξ, Monotone (fun t => Nproc dir t ξ))
    (hNlaw : ∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    {β t₀ T : ℝ} (hβ : 0 < β) (ht0 : 0 ≤ t₀) (hT : t₀ + β < T) (x y : Fin d → ℤ) :
    (ν {ξ | rwInc Nproc t₀ (t₀ + β) ξ = 0 ∧
        (fun i : Fin d => x i + (Nproc (i, true) T ξ : ℤ) - (Nproc (i, false) T ξ : ℤ)) = y}).toReal =
      TothGreen.kernel (d := d) β 0 * TothGreen.kernel (T - β) (y - x) := by
  have hiff_rw : ∀ ξ, (rwInc Nproc t₀ (t₀ + β) ξ = 0 ∧
      (fun i : Fin d => x i + (Nproc (i, true) T ξ : ℤ) - (Nproc (i, false) T ξ : ℤ)) = y) ↔
      (rwInc Nproc t₀ (t₀ + β) ξ = 0 ∧
        (if t₀ = 0 then rwInc Nproc β T ξ = y - x
         else rwInc Nproc 0 t₀ ξ + rwInc Nproc (t₀ + β) T ξ = y - x)) := by
    intro ξ
    have h0 : (fun i : Fin d => x i + (Nproc (i, true) T ξ : ℤ) - (Nproc (i, false) T ξ : ℤ)) = y ↔
        rwInc Nproc 0 T ξ = y - x := by
      rw [rwInc_zero_eq_sub Nproc hN0 x T ξ]; constructor <;> intro h <;> funext i <;>
        [have := congrFun h i; have := congrFun h i] <;> simp only [Pi.add_apply, Pi.sub_apply] at * <;> omega
    rw [h0]
    by_cases ht0z : t₀ = 0
    · subst ht0z; simp only [ite_true, zero_add]
      have hadd := rwInc_add Nproc hMono (le_refl 0) (by linarith : (0 : ℝ) ≤ β) ξ
      have hadd2 := rwInc_add Nproc hMono (by linarith : (0 : ℝ) ≤ β) (by linarith : β ≤ T) ξ
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by rw [← hadd2, h1, zero_add] at *; exact h2⟩
    · simp only [ht0z, ite_false]
      have h1 := rwInc_add Nproc hMono ht0 (by linarith : t₀ ≤ t₀ + β) ξ
      have h2 := rwInc_add Nproc hMono (by linarith : (0 : ℝ) ≤ t₀ + β) (by linarith : t₀ + β ≤ T) ξ
      constructor <;> rintro ⟨ha, hb⟩ <;> refine ⟨ha, ?_⟩
      · rw [← h2, ← h1, ha, add_zero] at hb; exact hb
      · rw [← h2, ← h1, ha, add_zero]; exact hb
  have hset : {ξ | rwInc Nproc t₀ (t₀ + β) ξ = 0 ∧
      (fun i : Fin d => x i + (Nproc (i, true) T ξ : ℤ) - (Nproc (i, false) T ξ : ℤ)) = y} =
      {ξ | rwInc Nproc t₀ (t₀ + β) ξ = 0 ∧
        (if t₀ = 0 then rwInc Nproc β T ξ = y - x
         else rwInc Nproc 0 t₀ ξ + rwInc Nproc (t₀ + β) T ξ = y - x)} := by
    ext ξ; exact hiff_rw ξ
  rw [hset]
  by_cases ht0z : t₀ = 0
  · subst ht0z; simp only [ite_true, zero_add]
    have hind := dirCnt_disjoint_indep (m := 2) Ξ ν Nproc hNm hNlaw
      ![0, β] ![β, T]
      (fun r => by fin_cases r <;> dsimp <;> [exact ⟨le_rfl, hβ⟩; exact ⟨hβ.le, by linarith⟩])
      (fun r₁ r₂ hne => by fin_cases r₁ <;> fin_cases r₂ <;> dsimp at * <;> simp_all)
      ![fun c => incOfCnt c = 0, fun c => incOfCnt c = y - x]
    have hset2 : {ξ | rwInc Nproc 0 β ξ = 0 ∧ rwInc Nproc β T ξ = y - x} =
        {ξ | ∀ r : Fin 2, (![fun c => incOfCnt c = 0, fun c => incOfCnt c = y - x] r)
          (dirCnt Nproc (![0, β] r) (![β, T] r) ξ)} := by
      ext ξ; simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, rwInc_eq_incOfCnt]
    rw [hset2, hind, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← rwInc_eq_incOfCnt]
    rw [rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw le_rfl hβ 0,
        rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw hβ.le (by linarith) (y - x), sub_zero]
  · simp only [ht0z, ite_false]
    have ht0p : 0 < t₀ := lt_of_le_of_ne ht0 (Ne.symm ht0z)
    let S : (Fin d → ℤ) → Set Ξ := fun u =>
      {ξ | rwInc Nproc 0 t₀ ξ = u ∧ rwInc Nproc t₀ (t₀ + β) ξ = 0 ∧ rwInc Nproc (t₀ + β) T ξ = (y - x) - u}
    have hS_meas : ∀ u, MeasurableSet (S u) := fun u =>
      (measurableSet_rwInc_eq Nproc hNm 0 t₀ u).inter
        ((measurableSet_rwInc_eq Nproc hNm t₀ (t₀ + β) 0).inter
          (measurableSet_rwInc_eq Nproc hNm (t₀ + β) T ((y - x) - u)))
    have hS_disj : Pairwise (Function.onFun Disjoint S) := by
      intro u₁ u₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
      exact hne (h1.1.symm.trans h2.1)
    have hunion : {ξ | rwInc Nproc t₀ (t₀ + β) ξ = 0 ∧
        rwInc Nproc 0 t₀ ξ + rwInc Nproc (t₀ + β) T ξ = y - x} = ⋃ u, S u := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨rwInc Nproc 0 t₀ ξ, rfl, h1, by rw [← h2]; abel⟩
      · rintro ⟨u, h1, h2, h3⟩; exact ⟨h2, by rw [h1, h3]; abel⟩
    rw [hunion, MeasureTheory.measure_iUnion hS_disj hS_meas,
      ENNReal.tsum_toReal_eq (fun u => MeasureTheory.measure_ne_top ν _)]
    have hterm : ∀ u : Fin d → ℤ, (ν (S u)).toReal =
        TothGreen.kernel (d := d) β 0 * (TothGreen.kernel t₀ u * TothGreen.kernel (T - (t₀ + β)) ((y - x) - u)) := by
      intro u
      have hind := dirCnt_disjoint_indep (m := 3) Ξ ν Nproc hNm hNlaw
        ![0, t₀, t₀ + β] ![t₀, t₀ + β, T]
        (fun r => by fin_cases r <;> dsimp <;> [exact ⟨le_rfl, ht0p⟩; exact ⟨ht0, by linarith⟩; exact ⟨by linarith, hT⟩])
        (fun r₁ r₂ hne => by fin_cases r₁ <;> fin_cases r₂ <;> dsimp at * <;> first
          | exact (hne rfl).elim | exact Or.inl (by linarith) | exact Or.inr (by linarith))
        ![fun c => incOfCnt c = u, fun c => incOfCnt c = 0, fun c => incOfCnt c = (y - x) - u]
      have hset3 : S u = {ξ | ∀ r : Fin 3,
          (![fun c => incOfCnt c = u, fun c => incOfCnt c = 0, fun c => incOfCnt c = (y - x) - u] r)
          (dirCnt Nproc (![0, t₀, t₀ + β] r) (![t₀, t₀ + β, T] r) ξ)} := by
        ext ξ; simp only [S, Set.mem_ofPred_eq, rwInc_eq_incOfCnt]
        constructor
        · rintro ⟨h1, h2, h3⟩ r; fin_cases r <;> dsimp <;> assumption
        · intro h; exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
      rw [hset3, hind, Fin.prod_univ_three]
      simp only [Fin.isValue, Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail, ← rwInc_eq_incOfCnt]
      rw [rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw le_rfl ht0p u,
          rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw ht0 (by linarith) 0,
          rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw (by linarith) hT ((y - x) - u),
          sub_zero, remove_first_term]
      ring
    simp_rw [hterm]
    rw [tsum_mul_left, (kernel_conv_eq ht0 (by linarith) (y - x)).2,
      show t₀ + (T - (t₀ + β)) = T - β by ring]

/-- Unconditioned pair-overlap probability for two lag-`β` zero increments separated by `0 ≤ δ < β`. -/
private lemma pair_zero_inc_prob_le {d : ℕ}
    (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ dir t, Measurable (Nproc dir t))
    (hMono : ∀ dir ξ, Monotone (fun t => Nproc dir t ξ))
    (hNlaw : ∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    {β t₁ t₂ : ℝ} (hβ2 : 2 ≤ β) (ht1 : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) (hgap : t₂ < t₁ + β) :
    (ν {ξ | rwInc Nproc t₁ (t₁ + β) ξ = 0 ∧ rwInc Nproc t₂ (t₂ + β) ξ = 0}).toReal ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) *
        (if t₂ - t₁ < 1 then 1 else (t₂ - t₁) ^ (-(d : ℝ) / 2)) := by
  have hβ0 : 0 < β := by linarith
  by_cases heq : t₁ = t₂
  · subst heq
    have hset : {ξ | rwInc Nproc t₁ (t₁ + β) ξ = 0 ∧ rwInc Nproc t₁ (t₁ + β) ξ = 0} =
        {ξ | rwInc Nproc t₁ (t₁ + β) ξ = 0} := by ext ξ; simp
    rw [hset, rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw ht1 (by linarith) 0, remove_first_term]
    simp only [sub_self, show (0 : ℝ) < 1 by norm_num, ite_true, mul_one]
    have h1 := TothGreen.kernel_le (by linarith : 1 ≤ β) (0 : Fin d → ℤ)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
    calc TothGreen.kernel β 0 ≤ 1 * β ^ (-(d : ℝ) / 2) := by linarith
      _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
  · have hlt : t₁ < t₂ := lt_of_le_of_ne ht12 heq
    set δ : ℝ := t₂ - t₁
    have hδ0 : 0 < δ := sub_pos.mpr hlt
    have hδβ : δ < β := by dsimp only [δ]; linarith
    -- Split into 3 disjoint intervals `[t₁, t₂]`, `[t₂, t₁ + β]`, `[t₁ + β, t₂ + β]`:
    let S : (Fin d → ℤ) → Set Ξ := fun u =>
      {ξ | rwInc Nproc t₁ t₂ ξ = u ∧ rwInc Nproc t₂ (t₁ + β) ξ = -u ∧ rwInc Nproc (t₁ + β) (t₂ + β) ξ = u}
    have hS_meas : ∀ u, MeasurableSet (S u) := fun u =>
      (measurableSet_rwInc_eq Nproc hNm t₁ t₂ u).inter
        ((measurableSet_rwInc_eq Nproc hNm t₂ (t₁ + β) (-u)).inter
          (measurableSet_rwInc_eq Nproc hNm (t₁ + β) (t₂ + β) u))
    have hS_disj : Pairwise (Function.onFun Disjoint S) := by
      intro u₁ u₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
      exact hne (h1.1.symm.trans h2.1)
    have hunion : {ξ | rwInc Nproc t₁ (t₁ + β) ξ = 0 ∧ rwInc Nproc t₂ (t₂ + β) ξ = 0} = ⋃ u, S u := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
      have h1 := rwInc_add Nproc hMono hlt.le hgap.le ξ
      have h2 := rwInc_add Nproc hMono hgap.le (by linarith : t₁ + β ≤ t₂ + β) ξ
      constructor
      · rintro ⟨ha, hb⟩
        refine ⟨rwInc Nproc t₁ t₂ ξ, rfl, ?_, ?_⟩
        · rw [← h1] at ha; exact eq_neg_of_add_eq_zero_right ha
        · rw [← h2] at hb
          have hmid : rwInc Nproc t₂ (t₁ + β) ξ = -rwInc Nproc t₁ t₂ ξ := eq_neg_of_add_eq_zero_right (h1.trans ha)
          rw [hmid] at hb; exact (neg_add_eq_zero.mp hb).symm
      · rintro ⟨u, ha, hb, hc⟩
        exact ⟨by rw [← h1, ha, hb, add_neg_cancel], by rw [← h2, hb, hc, neg_add_cancel]⟩
    rw [hunion, MeasureTheory.measure_iUnion hS_disj hS_meas,
      ENNReal.tsum_toReal_eq (fun u => MeasureTheory.measure_ne_top ν _)]
    have hterm : ∀ u : Fin d → ℤ, (ν (S u)).toReal =
        TothGreen.kernel δ u * TothGreen.kernel (β - δ) (-u) * TothGreen.kernel δ u := by
      intro u
      have hind := dirCnt_disjoint_indep (m := 3) Ξ ν Nproc hNm hNlaw
        ![t₁, t₂, t₁ + β] ![t₂, t₁ + β, t₂ + β]
        (fun r => by fin_cases r <;> dsimp <;> first
          | exact ⟨ht1, hlt⟩ | exact ⟨by linarith, hgap⟩ | exact ⟨by linarith, by linarith⟩)
        (fun r₁ r₂ hne => by fin_cases r₁ <;> fin_cases r₂ <;> dsimp at * <;> first
          | exact (hne rfl).elim | exact Or.inl (by linarith) | exact Or.inr (by linarith))
        ![fun c => incOfCnt c = u, fun c => incOfCnt c = -u, fun c => incOfCnt c = u]
      have hset3 : S u = {ξ | ∀ r : Fin 3,
          (![fun c => incOfCnt c = u, fun c => incOfCnt c = -u, fun c => incOfCnt c = u] r)
          (dirCnt Nproc (![t₁, t₂, t₁ + β] r) (![t₂, t₁ + β, t₂ + β] r) ξ)} := by
        ext ξ; simp only [S, Set.mem_ofPred_eq, rwInc_eq_incOfCnt]
        constructor
        · rintro ⟨h1, h2, h3⟩ r; fin_cases r <;> dsimp <;> assumption
        · intro h; exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
      rw [hset3, hind, Fin.prod_univ_three]
      simp only [Fin.isValue, Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail, ← rwInc_eq_incOfCnt]
      rw [rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw ht1 hlt u,
          rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw (by linarith) hgap (-u),
          rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw (by linarith) (by linarith) u]
      have he1 : t₂ - t₁ = δ := rfl
      have he2 : t₁ + β - t₂ = β - δ := by dsimp only [δ]; ring
      have he3 : t₂ + β - (t₁ + β) = δ := by dsimp only [δ]; ring
      rw [he1, he2, he3]
    simp_rw [hterm]
    -- Two regimes: `δ ≤ β / 2` vs `δ > β / 2`!
    have hd_neg : -(d : ℝ) / 2 ≤ 0 := by
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith
    by_cases hhalf : δ ≤ β / 2
    · -- `β - δ ≥ β / 2 ≥ 1`, so `kernel (β - δ) (-u) ≤ (β/2)^(-s)` and `∑_u kernel δ u ^ 2 = kernel (2δ) 0`!
      have hbd1 : ∀ u : Fin d → ℤ, TothGreen.kernel (β - δ) (-u) ≤ (β / 2) ^ (-(d : ℝ) / 2) := fun u =>
        (TothGreen.kernel_le (by linarith : 1 ≤ β - δ) (-u)).trans
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hd_neg)
      have hsq_eq : (fun u : Fin d → ℤ => TothGreen.kernel δ u * TothGreen.kernel δ u) =
          fun u => TothGreen.kernel δ u * TothGreen.kernel δ (0 - u) := by
        funext u; rw [zero_sub, kernel_symm]
      have hconv := kernel_conv_eq (d := d) hδ0.le hδ0.le 0
      rw [← hsq_eq] at hconv
      have hsum_lhs : Summable (fun u : Fin d → ℤ =>
          TothGreen.kernel δ u * TothGreen.kernel (β - δ) (-u) * TothGreen.kernel δ u) :=
        (hconv.1.mul_left ((β / 2) ^ (-(d : ℝ) / 2))).of_nonneg_of_le
          (fun u => mul_nonneg (mul_nonneg (TothGreen.kernel_nn hδ0.le u) (TothGreen.kernel_nn (by linarith) (-u)))
            (TothGreen.kernel_nn hδ0.le u))
          (fun u => by
            calc TothGreen.kernel δ u * TothGreen.kernel (β - δ) (-u) * TothGreen.kernel δ u
                = TothGreen.kernel (β - δ) (-u) * (TothGreen.kernel δ u * TothGreen.kernel δ u) := by ring
              _ ≤ (β / 2) ^ (-(d : ℝ) / 2) * (TothGreen.kernel δ u * TothGreen.kernel δ u) :=
                  mul_le_mul_of_nonneg_right (hbd1 u) (mul_nonneg (TothGreen.kernel_nn hδ0.le u) (TothGreen.kernel_nn hδ0.le u)))
      have hle1 : (∑' u : Fin d → ℤ, TothGreen.kernel δ u * TothGreen.kernel (β - δ) (-u) * TothGreen.kernel δ u) ≤
          (β / 2) ^ (-(d : ℝ) / 2) * TothGreen.kernel (d := d) (δ + δ) 0 := by
        calc _ ≤ ∑' u : Fin d → ℤ, (β / 2) ^ (-(d : ℝ) / 2) * (TothGreen.kernel δ u * TothGreen.kernel δ u) :=
              hsum_lhs.tsum_le_tsum (fun u => by
                calc TothGreen.kernel δ u * TothGreen.kernel (β - δ) (-u) * TothGreen.kernel δ u
                    = TothGreen.kernel (β - δ) (-u) * (TothGreen.kernel δ u * TothGreen.kernel δ u) := by ring
                  _ ≤ (β / 2) ^ (-(d : ℝ) / 2) * (TothGreen.kernel δ u * TothGreen.kernel δ u) :=
                      mul_le_mul_of_nonneg_right (hbd1 u) (mul_nonneg (TothGreen.kernel_nn hδ0.le u) (TothGreen.kernel_nn hδ0.le u)))
                (hconv.1.mul_left _)
          _ = (β / 2) ^ (-(d : ℝ) / 2) * TothGreen.kernel (d := d) (δ + δ) 0 := by rw [tsum_mul_left, hconv.2]
      have hβ2_eq : (β / 2) ^ (-(d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) := by
        rw [Real.div_rpow hβ0.le (by norm_num : (0 : ℝ) ≤ 2), neg_div,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]; ring
      rw [hβ2_eq] at hle1
      refine hle1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      split_ifs with hδ1
      · exact kernel_le_one (by linarith) 0
      · push_neg at hδ1
        exact (TothGreen.kernel_le (by linarith : 1 ≤ δ + δ) 0).trans
          (Real.rpow_le_rpow_of_nonpos hδ0 (by linarith) hd_neg)
    · -- `δ > β / 2 ≥ 1`, so `kernel δ u ≤ (β/2)^(-s)` and `∑_u kernel δ u * kernel (β-δ) (-u) = kernel β 0 ≤ β^(-s) ≤ δ^(-s)`!
      push_neg at hhalf
      have hδ1 : ¬ δ < 1 := by linarith
      simp only [hδ1, ite_false]
      have hbd1 : ∀ u : Fin d → ℤ, TothGreen.kernel δ u ≤ (β / 2) ^ (-(d : ℝ) / 2) := fun u =>
        (TothGreen.kernel_le (by linarith : 1 ≤ δ) u).trans
          (Real.rpow_le_rpow_of_nonpos (by positivity) hhalf.le hd_neg)
      have hconv := kernel_conv_eq (d := d) hδ0.le (by linarith : 0 ≤ β - δ) 0
      have hrew : (fun u : Fin d → ℤ => TothGreen.kernel δ u * TothGreen.kernel (β - δ) (0 - u)) =
          fun u => TothGreen.kernel δ u * TothGreen.kernel (β - δ) (-u) := by funext u; simp
      rw [hrew, show δ + (β - δ) = β by ring] at hconv
      have hsum_lhs : Summable (fun u : Fin d → ℤ =>
          TothGreen.kernel δ u * TothGreen.kernel (β - δ) (-u) * TothGreen.kernel δ u) :=
        (hconv.1.mul_right ((β / 2) ^ (-(d : ℝ) / 2))).of_nonneg_of_le
          (fun u => mul_nonneg (mul_nonneg (TothGreen.kernel_nn hδ0.le u) (TothGreen.kernel_nn (by linarith) (-u)))
            (TothGreen.kernel_nn hδ0.le u))
          (fun u => mul_le_mul_of_nonneg_left (hbd1 u)
            (mul_nonneg (TothGreen.kernel_nn hδ0.le u) (TothGreen.kernel_nn (by linarith) (-u))))
      calc ∑' u : Fin d → ℤ, TothGreen.kernel δ u * TothGreen.kernel (β - δ) (-u) * TothGreen.kernel δ u
          ≤ ∑' u : Fin d → ℤ, (TothGreen.kernel δ u * TothGreen.kernel (β - δ) (-u)) * (β / 2) ^ (-(d : ℝ) / 2) :=
            hsum_lhs.tsum_le_tsum (fun u => mul_le_mul_of_nonneg_left (hbd1 u)
              (mul_nonneg (TothGreen.kernel_nn hδ0.le u) (TothGreen.kernel_nn (by linarith) (-u))))
              (hconv.1.mul_right _)
        _ = TothGreen.kernel β 0 * (β / 2) ^ (-(d : ℝ) / 2) := by rw [tsum_mul_right, hconv.2]
        _ ≤ δ ^ (-(d : ℝ) / 2) * (β / 2) ^ (-(d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right
              ((TothGreen.kernel_le (by linarith : 1 ≤ β) 0).trans
                (Real.rpow_le_rpow_of_nonpos hδ0 hδβ.le hd_neg))
              (by positivity)
        _ = (2 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-(d : ℝ) / 2) * δ ^ (-(d : ℝ) / 2) := by
            rw [Real.div_rpow hβ0.le (by norm_num : (0 : ℝ) ≤ 2), neg_div,
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]; ring

/-- Standalone decoupling lemma: two zero-increment events inside `[0, T_half]` decouple from the
remaining bridge `[T_half, T_tot]` with factor `(T_tot - T_half)^(-d/2)`. -/
private lemma decouple_two_zero_inc {d : ℕ}
    (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ dir t, Measurable (Nproc dir t))
    (hN0 : ∀ dir ξ, Nproc dir 0 ξ = 0)
    (hMono : ∀ dir ξ, Monotone (fun t => Nproc dir t ξ))
    (hNlaw : ∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    {β t₁ t₂ T_half T_tot : ℝ} (hβ0 : 0 < β)
    (ht1_nn : 0 ≤ t₁) (ht2_nn : 0 ≤ t₂)
    (ht1_le : t₁ + β ≤ T_half) (ht2_le : t₂ + β ≤ T_half)
    (hThalf_pos : 0 < T_half) (hThalf_lt : T_half < T_tot) (hrem_ge1 : 1 ≤ T_tot - T_half)
    (x y : Fin d → ℤ) :
    (ν ({ξ | rwInc Nproc t₁ (t₁ + β) ξ = 0} ∩ {ξ | rwInc Nproc t₂ (t₂ + β) ξ = 0} ∩
      {ξ | (fun i : Fin d => x i + (Nproc (i, true) T_tot ξ : ℤ) -
        (Nproc (i, false) T_tot ξ : ℤ)) = y})).toReal ≤
      (T_tot - T_half) ^ (-(d : ℝ) / 2) *
        (ν ({ξ | rwInc Nproc t₁ (t₁ + β) ξ = 0} ∩ {ξ | rwInc Nproc t₂ (t₂ + β) ξ = 0})).toReal := by
  let E₁ : Set Ξ := {ξ | rwInc Nproc t₁ (t₁ + β) ξ = 0}
  let E₂ : Set Ξ := {ξ | rwInc Nproc t₂ (t₂ + β) ξ = 0}
  let E_br : Set Ξ := {ξ | (fun i : Fin d => x i + (Nproc (i, true) T_tot ξ : ℤ) -
    (Nproc (i, false) T_tot ξ : ℤ)) = y}
  have hE1_m : MeasurableSet E₁ := measurableSet_rwInc_eq Nproc hNm t₁ (t₁ + β) 0
  have hE2_m : MeasurableSet E₂ := measurableSet_rwInc_eq Nproc hNm t₂ (t₂ + β) 0
  let Su : (Fin d → ℤ) → Set Ξ := fun u =>
    E₁ ∩ E₂ ∩ {ξ | rwInc Nproc 0 T_half ξ = u} ∩ {ξ | rwInc Nproc T_half T_tot ξ = (y - x) - u}
  have hSu_meas : ∀ u, MeasurableSet (Su u) := fun u =>
    ((hE1_m.inter hE2_m).inter (measurableSet_rwInc_eq Nproc hNm 0 T_half u)).inter
      (measurableSet_rwInc_eq Nproc hNm T_half T_tot ((y - x) - u))
  have hSu_disj : Pairwise (Function.onFun Disjoint Su) := by
    intro u₁ u₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
    exact hne (h1.1.2.symm.trans h2.1.2)
  have hunion : E₁ ∩ E₂ ∩ E_br = ⋃ u, Su u := by
    ext ξ; simp only [Set.mem_inter_iff, Set.mem_iUnion, Su, E_br, Set.mem_ofPred_eq]
    have hadd := rwInc_add Nproc hMono hThalf_pos.le hThalf_lt.le ξ
    have h0 : (fun i : Fin d => x i + (Nproc (i, true) T_tot ξ : ℤ) -
        (Nproc (i, false) T_tot ξ : ℤ)) = y ↔ rwInc Nproc 0 T_tot ξ = y - x := by
      rw [rwInc_zero_eq_sub Nproc hN0]; constructor <;> intro h <;> funext i <;>
        [have := congrFun h i; have := congrFun h i] <;> simp only [Pi.add_apply, Pi.sub_apply] at * <;> omega
    rw [h0]
    constructor
    · rintro ⟨⟨hp, hq⟩, hbr⟩
      exact ⟨rwInc Nproc 0 T_half ξ, ⟨⟨⟨hp, hq⟩, rfl⟩, by rw [← hadd] at hbr; rw [← hbr]; abel⟩⟩
    · rintro ⟨u, ⟨⟨hp, hq⟩, h1⟩, h2⟩
      exact ⟨⟨hp, hq⟩, by rw [← hadd, h1, h2]; abel⟩
  change (ν (E₁ ∩ E₂ ∩ E_br)).toReal ≤ (T_tot - T_half) ^ (-(d : ℝ) / 2) * (ν (E₁ ∩ E₂)).toReal
  rw [hunion, MeasureTheory.measure_iUnion hSu_disj hSu_meas,
    ENNReal.tsum_toReal_eq (fun u => MeasureTheory.measure_ne_top ν _)]
  have hSu_fac : ∀ u : Fin d → ℤ,
      (ν (Su u)).toReal = (ν (E₁ ∩ E₂ ∩ {ξ | rwInc Nproc 0 T_half ξ = u})).toReal *
        TothGreen.kernel (T_tot - T_half) ((y - x) - u) := by
    intro u
    let pts : Finset ℝ := {0, t₁, t₁ + β, t₂, t₂ + β, T_half}
    let L : List ℝ := pts.sort (· ≤ ·)
    have hL_sorted : L.Pairwise (· < ·) :=
      ((pts.pairwise_sort (· ≤ ·)).and (pts.sort_nodup (· ≤ ·))).imp (fun h => lt_of_le_of_ne h.1 h.2)
    have hL_len : 2 ≤ L.length := by
      have hsub : ({0, T_half} : Finset ℝ) ⊆ pts := by intro z hz; simp [pts] at hz ⊢; tauto
      have hcard : 2 ≤ pts.card := by
        calc 2 = ({0, T_half} : Finset ℝ).card := (Finset.card_pair hThalf_pos.ne).symm
          _ ≤ pts.card := Finset.card_le_card hsub
      rwa [Finset.length_sort]
    let nI : ℕ := L.length - 1
    have hLlen : L.length = nI + 1 := by dsimp only [nI]; omega
    have hnI_pos : 0 < nI := by omega
    let aI : Fin (nI + 1) → ℝ := fun idx =>
      if h : idx.val < nI then L.get ⟨idx.val, by omega⟩ else T_half
    let bI : Fin (nI + 1) → ℝ := fun idx =>
      if h : idx.val < nI then L.get ⟨idx.val + 1, by omega⟩ else T_tot
    have hL_ge0 : ∀ i : Fin L.length, 0 ≤ L.get i := by
      intro i
      have hm : L.get i ∈ pts := (Finset.mem_sort _).mp (List.get_mem L i)
      simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;> linarith
    have hL_leT : ∀ i : Fin L.length, L.get i ≤ T_half := by
      intro i
      have hm : L.get i ∈ pts := (Finset.mem_sort _).mp (List.get_mem L i)
      simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;> linarith
    have hL_last : L.get ⟨nI, by omega⟩ = T_half := by
      apply le_antisymm (hL_leT _)
      have hTm : T_half ∈ L := (Finset.mem_sort _).mpr (by simp [pts])
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hTm
      have hi_lt : i.val < L.length := i.isLt
      by_cases hlt : i.val < nI
      · have hord : i < ⟨nI, by omega⟩ := hlt
        exact (List.pairwise_iff_get.mp hL_sorted i ⟨nI, by omega⟩ hord).le.trans_eq' hi
      · have heq : i = ⟨nI, by omega⟩ := Fin.ext (by show i.val = nI; omega)
        rw [← heq, hi]
    have hL_first : L.get ⟨0, by omega⟩ = 0 := by
      apply le_antisymm _ (hL_ge0 _)
      have h0m : (0 : ℝ) ∈ L := (Finset.mem_sort _).mpr (by simp [pts])
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp h0m
      have hi_lt : i.val < L.length := i.isLt
      by_cases h0 : 0 < i.val
      · have hord : (⟨0, by omega⟩ : Fin L.length) < i := h0
        exact (List.pairwise_iff_get.mp hL_sorted ⟨0, by omega⟩ i hord).le.trans_eq hi
      · have heq : i = ⟨0, by omega⟩ := Fin.ext (by show i.val = 0; omega)
        rw [← heq, hi]
    have hI_ab : ∀ r : Fin (nI + 1), 0 ≤ aI r ∧ aI r < bI r := by
      intro r; dsimp only [aI, bI]; split_ifs with hr
      · exact ⟨hL_ge0 _, List.pairwise_iff_get.mp hL_sorted ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (by simp)⟩
      · exact ⟨hThalf_pos.le, hThalf_lt⟩
    have hI_disj : ∀ r₁ r₂ : Fin (nI + 1), r₁ ≠ r₂ → bI r₁ ≤ aI r₂ ∨ bI r₂ ≤ aI r₁ := by
      intro r₁ r₂ hne
      have hlt_ord : ∀ i j : Fin (nI + 1), i.val < j.val → bI i ≤ aI j := by
        intro i j hij
        have hj_lt : j.val < nI + 1 := j.isLt
        dsimp only [aI, bI]
        have hi : i.val < nI := by omega
        rw [dif_pos hi]
        split_ifs with hj
        · by_cases heq : i.val + 1 = j.val
          · exact le_of_eq (congrArg L.get (Fin.ext heq))
          · have hord : (⟨i.val + 1, by omega⟩ : Fin L.length) < ⟨j.val, by omega⟩ := by
              show i.val + 1 < j.val; omega
            exact (List.pairwise_iff_get.mp hL_sorted ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ hord).le
        · exact hL_leT _
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact Or.inl (hlt_ord r₁ r₂ h)
      · exact Or.inr (hlt_ord r₂ r₁ h)
    have hsum_range : ∀ (i₁ i₂ : ℕ) (h12 : i₁ ≤ i₂) (h2 : i₂ ≤ nI) (ξ : Ξ),
        rwInc Nproc (L.get ⟨i₁, by omega⟩) (L.get ⟨i₂, by omega⟩) ξ =
          ∑ idx ∈ (Finset.univ : Finset (Fin nI)).filter (fun idx => i₁ ≤ idx.val ∧ idx.val < i₂),
            rwInc Nproc (aI idx.castSucc) (bI idx.castSucc) ξ := by
      intro i₁ i₂ h12 h2 ξ
      induction i₂ with
      | zero =>
        have hi1 : i₁ = 0 := by omega
        subst hi1
        have hfilt : (Finset.univ : Finset (Fin nI)).filter (fun idx => 0 ≤ idx.val ∧ idx.val < 0) = ∅ := by
          ext idx; simp
        rw [hfilt, Finset.sum_empty]; funext c; simp [rwInc]
      | succ k ih =>
        by_cases h1k : i₁ = k + 1
        · subst h1k
          have hfilt : (Finset.univ : Finset (Fin nI)).filter (fun idx => k + 1 ≤ idx.val ∧ idx.val < k + 1) = ∅ := by
            ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
          rw [hfilt, Finset.sum_empty]; funext c; simp [rwInc]
        · have h1k' : i₁ ≤ k := by omega
          have hle1 : L.get ⟨i₁, by omega⟩ ≤ L.get ⟨k, by omega⟩ := by
            by_cases he : i₁ = k
            · exact le_of_eq (congrArg L.get (Fin.ext he))
            · have hord : (⟨i₁, by omega⟩ : Fin L.length) < ⟨k, by omega⟩ := by
                show i₁ < k; omega
              exact (List.pairwise_iff_get.mp hL_sorted ⟨i₁, by omega⟩ ⟨k, by omega⟩ hord).le
          have hle2 : L.get ⟨k, by omega⟩ ≤ L.get ⟨k + 1, by omega⟩ := by
            have hord : (⟨k, by omega⟩ : Fin L.length) < ⟨k + 1, by omega⟩ := by
              show k < k + 1; omega
            exact (List.pairwise_iff_get.mp hL_sorted ⟨k, by omega⟩ ⟨k + 1, by omega⟩ hord).le
          rw [← rwInc_add Nproc hMono hle1 hle2 ξ, ih h1k' (by omega)]
          let fk : Fin nI := ⟨k, by omega⟩
          have hfilt : (Finset.univ : Finset (Fin nI)).filter (fun idx => i₁ ≤ idx.val ∧ idx.val < k + 1) =
              insert fk ((Finset.univ : Finset (Fin nI)).filter (fun idx => i₁ ≤ idx.val ∧ idx.val < k)) := by
            ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, fk, Fin.ext_iff]
            omega
          have hnot : fk ∉ (Finset.univ : Finset (Fin nI)).filter (fun idx => i₁ ≤ idx.val ∧ idx.val < k) := by
            simp [fk]
          rw [hfilt, Finset.sum_insert hnot, add_comm]
          congr 1; simp only [aI, bI, fk, Fin.val_castSucc, dite_eq_left_iff, not_lt]
          have hklt : k < nI := by omega
          rw [dif_pos hklt, dif_pos hklt]
    have ht1L : t₁ ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (by simp [pts])
    have ht1bL : t₁ + β ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (by simp [pts])
    have ht2L : t₂ ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (by simp [pts])
    have ht2bL : t₂ + β ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (by simp [pts])
    obtain ⟨ip1, hip1⟩ := List.mem_iff_get.mp ht1L
    obtain ⟨ip2, hip2⟩ := List.mem_iff_get.mp ht1bL
    obtain ⟨iq1, hiq1⟩ := List.mem_iff_get.mp ht2L
    obtain ⟨iq2, hiq2⟩ := List.mem_iff_get.mp ht2bL
    have hip1_lt : ip1.val < L.length := ip1.isLt
    have hip2_lt : ip2.val < L.length := ip2.isLt
    have hiq1_lt : iq1.val < L.length := iq1.isLt
    have hiq2_lt : iq2.val < L.length := iq2.isLt
    have hip12 : ip1.val ≤ ip2.val := by
      by_contra hgt; push_neg at hgt
      have hord : ip2 < ip1 := hgt
      have := List.pairwise_iff_get.mp hL_sorted ip2 ip1 hord; linarith
    have hiq12 : iq1.val ≤ iq2.val := by
      by_contra hgt; push_neg at hgt
      have hord : iq2 < iq1 := hgt
      have := List.pairwise_iff_get.mp hL_sorted iq2 iq1 hord; linarith
    let P_front : (Fin nI → (Fin d × Bool) → ℕ) → Prop := fun c =>
      (∑ idx ∈ (Finset.univ : Finset (Fin nI)).filter (fun idx => ip1.val ≤ idx.val ∧ idx.val < ip2.val),
          incOfCnt (c idx)) = 0 ∧
      (∑ idx ∈ (Finset.univ : Finset (Fin nI)).filter (fun idx => iq1.val ≤ idx.val ∧ idx.val < iq2.val),
          incOfCnt (c idx)) = 0 ∧
      (∑ idx ∈ (Finset.univ : Finset (Fin nI)), incOfCnt (c idx)) = u
    have hfront_iff : ∀ ξ, (ξ ∈ E₁ ∩ E₂ ∩ {ξ | rwInc Nproc 0 T_half ξ = u}) ↔
        P_front (fun idx => dirCnt Nproc (aI idx.castSucc) (bI idx.castSucc) ξ) := by
      intro ξ
      have hp_eq := hsum_range ip1.val ip2.val hip12 (by omega) ξ
      have hq_eq := hsum_range iq1.val iq2.val hiq12 (by omega) ξ
      have h0_eq := hsum_range 0 nI (Nat.zero_le _) le_rfl ξ
      have hfilt_all : (Finset.univ : Finset (Fin nI)).filter (fun idx => 0 ≤ idx.val ∧ idx.val < nI) = Finset.univ := by
        ext idx; simp [idx.isLt]
      rw [hfilt_all, hL_first, hL_last] at h0_eq
      have hp_get1 : L.get ⟨ip1.val, by omega⟩ = t₁ := hip1
      have hp_get2 : L.get ⟨ip2.val, by omega⟩ = t₁ + β := hip2
      have hq_get1 : L.get ⟨iq1.val, by omega⟩ = t₂ := hiq1
      have hq_get2 : L.get ⟨iq2.val, by omega⟩ = t₂ + β := hiq2
      rw [hp_get1, hp_get2] at hp_eq; rw [hq_get1, hq_get2] at hq_eq
      simp only [Set.mem_inter_iff, E₁, E₂, Set.mem_ofPred_eq, P_front, and_assoc]
      rw [hp_eq, hq_eq, h0_eq]
      simp only [rwInc_eq_incOfCnt]
    let Fc : (Fin nI → (Fin d × Bool) → ℕ) → Set Ξ := fun c =>
      if P_front c then {ξ | ∀ idx : Fin nI, dirCnt Nproc (aI idx.castSucc) (bI idx.castSucc) ξ = c idx} else ∅
    have hFc_meas : ∀ c, MeasurableSet (Fc c) := fun c => by
      dsimp only [Fc]; split_ifs
      · have heq : {ξ | ∀ idx : Fin nI, dirCnt Nproc (aI idx.castSucc) (bI idx.castSucc) ξ = c idx} =
            ⋂ idx : Fin nI, ⋂ dir : Fin d × Bool,
              (fun ξ => Nproc dir (bI idx.castSucc) ξ - Nproc dir (aI idx.castSucc) ξ) ⁻¹' {c idx dir} := by
          ext ξ; simp [dirCnt, funext_iff]
        rw [heq]; exact MeasurableSet.iInter (fun idx => MeasurableSet.iInter (fun dir =>
          ((hNm dir _).sub (hNm dir _)) (MeasurableSet.singleton _)))
      · exact MeasurableSet.empty
    have hFc_disj : Pairwise (Function.onFun Disjoint Fc) := by
      intro c₁ c₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
      by_cases hp1 : P_front c₁ <;> by_cases hp2 : P_front c₂ <;> simp [Fc, hp1, hp2] at h1 h2
      exact hne (funext fun idx => (h1 idx).symm.trans (h2 idx))
    have hfront_union : E₁ ∩ E₂ ∩ {ξ | rwInc Nproc 0 T_half ξ = u} = ⋃ c, Fc c := by
      ext ξ; rw [hfront_iff]; simp only [Set.mem_iUnion, Fc]
      constructor
      · intro h; exact ⟨fun idx => dirCnt Nproc (aI idx.castSucc) (bI idx.castSucc) ξ, by simp [h]⟩
      · rintro ⟨c, hc⟩; by_cases hp : P_front c
        · simp only [hp, ite_true, Set.mem_ofPred_eq] at hc
          have heq : (fun idx => dirCnt Nproc (aI idx.castSucc) (bI idx.castSucc) ξ) = c := funext hc
          rwa [heq]
        · simp [hp] at hc
    have hSu_union : Su u = ⋃ c, (Fc c ∩ {ξ | rwInc Nproc T_half T_tot ξ = (y - x) - u}) := by
      dsimp only [Su]; rw [hfront_union, Set.iUnion_inter]
    rw [hSu_union, hfront_union,
      MeasureTheory.measure_iUnion (hFc_disj.mono (fun _ _ h => h.mono Set.inter_subset_left Set.inter_subset_left))
        (fun c => (hFc_meas c).inter (measurableSet_rwInc_eq Nproc hNm T_half T_tot ((y - x) - u))),
      MeasureTheory.measure_iUnion hFc_disj hFc_meas,
      ENNReal.tsum_toReal_eq (fun c => MeasureTheory.measure_ne_top ν _),
      ENNReal.tsum_toReal_eq (fun c => MeasureTheory.measure_ne_top ν _),
      ← tsum_mul_right]
    apply tsum_congr; intro c
    dsimp only [Fc]; by_cases hp : P_front c
    · simp only [hp, ite_true]
      let Pvec : Fin (nI + 1) → ((Fin d × Bool) → ℕ) → Prop := fun r k =>
        if hr : r.val < nI then k = c ⟨r.val, hr⟩ else incOfCnt k = (y - x) - u
      have hind := dirCnt_disjoint_indep (m := nI + 1) Ξ ν Nproc hNm hNlaw aI bI hI_ab hI_disj Pvec
      have hsetA : {ξ | ∀ idx : Fin nI, dirCnt Nproc (aI idx.castSucc) (bI idx.castSucc) ξ = c idx} ∩
          {ξ | rwInc Nproc T_half T_tot ξ = (y - x) - u} =
          {ξ | ∀ r : Fin (nI + 1), Pvec r (dirCnt Nproc (aI r) (bI r) ξ)} := by
        ext ξ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pvec]
        constructor
        · rintro ⟨h1, h2⟩ r; split_ifs with hr
          · exact h1 ⟨r.val, hr⟩
          · have ha : aI r = T_half := by dsimp only [aI]; rw [dif_neg hr]
            have hb : bI r = T_tot := by dsimp only [bI]; rw [dif_neg hr]
            rw [ha, hb, ← rwInc_eq_incOfCnt]; exact h2
        · intro h; refine ⟨fun idx => ?_, ?_⟩
          · have := h idx.castSucc; simpa [idx.isLt] using this
          · have := h (Fin.last nI)
            have hn : ¬ (Fin.last nI).val < nI := by simp
            have ha : aI (Fin.last nI) = T_half := by dsimp only [aI]; rw [dif_neg hn]
            have hb : bI (Fin.last nI) = T_tot := by dsimp only [bI]; rw [dif_neg hn]
            rw [dif_neg hn, ha, hb, ← rwInc_eq_incOfCnt] at this; exact this
      have hind_front := dirCnt_disjoint_indep (m := nI) Ξ ν Nproc hNm hNlaw
        (fun idx => aI idx.castSucc) (fun idx => bI idx.castSucc)
        (fun idx => hI_ab idx.castSucc)
        (fun i₁ i₂ hne => hI_disj i₁.castSucc i₂.castSucc (Fin.castSucc_injective _ |>.ne hne))
        (fun idx k => k = c idx)
      rw [hsetA, hind, Fin.prod_univ_castSucc, hind_front]
      have hlast_eq : (ν {ξ | Pvec (Fin.last nI) (dirCnt Nproc (aI (Fin.last nI)) (bI (Fin.last nI)) ξ)}).toReal =
          TothGreen.kernel (T_tot - T_half) ((y - x) - u) := by
        have hn : ¬ (Fin.last nI).val < nI := by simp
        have ha : aI (Fin.last nI) = T_half := by dsimp only [aI]; rw [dif_neg hn]
        have hb : bI (Fin.last nI) = T_tot := by dsimp only [bI]; rw [dif_neg hn]
        simp only [Pvec, dif_neg hn, ha, hb, ← rwInc_eq_incOfCnt]
        exact rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw hThalf_pos.le hThalf_lt ((y - x) - u)
      rw [hlast_eq]; congr 1
      apply Finset.prod_congr rfl; intro idx _
      simp [Pvec, idx.isLt]
    · simp [hp]
  simp_rw [hSu_fac]
  have hk_le : ∀ u : Fin d → ℤ, TothGreen.kernel (T_tot - T_half) ((y - x) - u) ≤
      (T_tot - T_half) ^ (-(d : ℝ) / 2) := fun u => TothGreen.kernel_le hrem_ge1 _
  have hsum_u : Summable (fun u : Fin d → ℤ => (ν (E₁ ∩ E₂ ∩ {ξ | rwInc Nproc 0 T_half ξ = u})).toReal) ∧
      (∑' u : Fin d → ℤ, (ν (E₁ ∩ E₂ ∩ {ξ | rwInc Nproc 0 T_half ξ = u})).toReal) =
      (ν (E₁ ∩ E₂)).toReal := by
    let Tu : (Fin d → ℤ) → Set Ξ := fun u => E₁ ∩ E₂ ∩ {ξ | rwInc Nproc 0 T_half ξ = u}
    have hTu_m : ∀ u, MeasurableSet (Tu u) := fun u =>
      (hE1_m.inter hE2_m).inter (measurableSet_rwInc_eq Nproc hNm 0 T_half u)
    have hTu_d : Pairwise (Function.onFun Disjoint Tu) := by
      intro u₁ u₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hTu_u : E₁ ∩ E₂ = ⋃ u, Tu u := by
      ext ξ; simp only [Set.mem_iUnion, Tu, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨rwInc Nproc 0 T_half ξ, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    have hmu := MeasureTheory.measure_iUnion (μ := ν) hTu_d hTu_m
    have hne_top : ∑' u, ν (Tu u) ≠ ⊤ := by rw [← hmu]; exact MeasureTheory.measure_ne_top ν _
    have hsumm : Summable (fun u => (ν (Tu u)).toReal) := ENNReal.summable_toReal hne_top
    refine ⟨hsumm, ?_⟩
    rw [← ENNReal.tsum_toReal_eq (fun u => MeasureTheory.measure_ne_top ν _), ← hmu, ← hTu_u]
  have hsum_lhs : Summable (fun u : Fin d → ℤ =>
      (ν (E₁ ∩ E₂ ∩ {ξ | rwInc Nproc 0 T_half ξ = u})).toReal *
        TothGreen.kernel (T_tot - T_half) ((y - x) - u)) :=
    (hsum_u.1.mul_right ((T_tot - T_half) ^ (-(d : ℝ) / 2))).of_nonneg_of_le
      (fun u => mul_nonneg ENNReal.toReal_nonneg (TothGreen.kernel_nn (by linarith) _))
      (fun u => mul_le_mul_of_nonneg_left (hk_le u) ENNReal.toReal_nonneg)
  calc ∑' u : Fin d → ℤ, (ν (E₁ ∩ E₂ ∩ {ξ | rwInc Nproc 0 T_half ξ = u})).toReal *
        TothGreen.kernel (T_tot - T_half) ((y - x) - u)
      ≤ ∑' u : Fin d → ℤ, (ν (E₁ ∩ E₂ ∩ {ξ | rwInc Nproc 0 T_half ξ = u})).toReal *
          (T_tot - T_half) ^ (-(d : ℝ) / 2) :=
        hsum_lhs.tsum_le_tsum (fun u => mul_le_mul_of_nonneg_left (hk_le u) ENNReal.toReal_nonneg)
          (hsum_u.1.mul_right _)
    _ = (T_tot - T_half) ^ (-(d : ℝ) / 2) * (ν (E₁ ∩ E₂)).toReal := by
        rw [tsum_mul_right, hsum_u.2, mul_comm]

/-- Polymorphic Cauchy-Schwarz (Paley-Zygmund) inequality for a finite family of measurable events. -/
private lemma finset_indicator_cauchy_schwarz {ι Ξ : Type*} [Fintype ι] [MeasurableSpace Ξ]
    (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsFiniteMeasure ν]
    (A : ι → Set Ξ) (hA : ∀ i, MeasurableSet (A i)) :
    (∑ i : ι, (ν (A i)).toReal) ^ 2 ≤
      (ν (⋃ i : ι, A i)).toReal * ∑ i : ι, ∑ j : ι, (ν (A i ∩ A j)).toReal := by
  have hsum_int_eq : ∀ (S : Finset ι) (f : ι → Ξ → ℝ),
      (∀ a ∈ S, Integrable (f a) ν) →
      Integrable (fun ξ => ∑ a ∈ S, f a ξ) ν ∧ ∫ ξ, (∑ a ∈ S, f a ξ) ∂ν = ∑ a ∈ S, ∫ ξ, f a ξ ∂ν := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have hfa := hf a (Finset.mem_insert_self a S)
      have hih := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
      have hfn : (fun ξ => ∑ x ∈ insert a S, f x ξ) = fun ξ => f a ξ + ∑ x ∈ S, f x ξ := by
        funext ξ; exact Finset.sum_insert ha
      rw [hfn, Finset.sum_insert ha]
      exact ⟨hfa.add hih.1, (integral_add hfa hih.1).trans (by rw [hih.2])⟩
  let Z : Ξ → ℝ := fun ξ => ∑ i : ι, Set.indicator (A i) (fun _ => (1 : ℝ)) ξ
  have hZ_m : ∀ i, Integrable (Set.indicator (A i) (fun _ => (1 : ℝ))) ν := fun i =>
    (integrable_const (1 : ℝ)).indicator (hA i)
  have hZ_pair := hsum_int_eq Finset.univ (fun i => Set.indicator (A i) (fun _ => (1 : ℝ))) (fun i _ => hZ_m i)
  have hZ_int : Integrable Z ν := hZ_pair.1
  have hZ_sq_rew : (fun ξ => Z ξ ^ 2) = fun ξ => ∑ i : ι, ∑ j : ι,
      Set.indicator (A i ∩ A j) (fun _ => (1 : ℝ)) ξ := by
    funext ξ; simp only [Z, sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    by_cases h1 : ξ ∈ A i <;> by_cases h2 : ξ ∈ A j <;> simp [Set.indicator, h1, h2]
  have hZ_inner : ∀ i : ι,
      Integrable (fun ξ => ∑ j : ι, Set.indicator (A i ∩ A j) (fun _ => (1 : ℝ)) ξ) ν ∧
      ∫ ξ, (∑ j : ι, Set.indicator (A i ∩ A j) (fun _ => (1 : ℝ)) ξ) ∂ν =
        ∑ j : ι, ∫ ξ, Set.indicator (A i ∩ A j) (fun _ => (1 : ℝ)) ξ ∂ν := fun i =>
    hsum_int_eq Finset.univ (fun j => Set.indicator (A i ∩ A j) (fun _ => (1 : ℝ)))
      (fun j _ => (integrable_const (1 : ℝ)).indicator ((hA i).inter (hA j)))
  have hZ_outer := hsum_int_eq Finset.univ
    (fun i ξ => ∑ j : ι, Set.indicator (A i ∩ A j) (fun _ => (1 : ℝ)) ξ)
    (fun i _ => (hZ_inner i).1)
  have hZ_sq_int : Integrable (fun ξ => Z ξ ^ 2) ν := hZ_sq_rew ▸ hZ_outer.1
  have hEZ : ∫ ξ, Z ξ ∂ν = ∑ i : ι, (ν (A i)).toReal := by
    dsimp only [Z]; rw [hZ_pair.2]
    apply Finset.sum_congr rfl; intro i _
    rw [integral_indicator (hA i), setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hEZ2 : ∫ ξ, Z ξ ^ 2 ∂ν = ∑ i : ι, ∑ j : ι, (ν (A i ∩ A j)).toReal := by
    rw [hZ_sq_rew, hZ_outer.2]
    apply Finset.sum_congr rfl; intro i _
    rw [(hZ_inner i).2]
    apply Finset.sum_congr rfl; intro j _
    rw [integral_indicator ((hA i).inter (hA j)), setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  let U : Set Ξ := ⋃ i : ι, A i
  have hU_m : MeasurableSet U := MeasurableSet.iUnion hA
  let W : Ξ → ℝ := Set.indicator U (fun _ => (1 : ℝ))
  have hW_int : Integrable W ν := (integrable_const (1 : ℝ)).indicator hU_m
  have hZW : ∀ ξ, Z ξ * W ξ = Z ξ := by
    intro ξ; by_cases h : ξ ∈ U
    · simp [W, h]
    · simp only [W, Set.indicator_of_notMem h, mul_zero]
      symm; apply Finset.sum_eq_zero; intro i _
      have hn : ξ ∉ A i := fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩)
      simp [hn]
  have hW2 : ∀ ξ, W ξ ^ 2 = W ξ := by
    intro ξ; by_cases h : ξ ∈ U <;> simp [W, h]
  have hEW : ∫ ξ, W ξ ∂ν = (ν U).toReal := by
    dsimp only [W]; rw [integral_indicator hU_m, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hquad : ∀ t : ℝ, 0 ≤ (∫ ξ, Z ξ ^ 2 ∂ν) - 2 * t * (∫ ξ, Z ξ ∂ν) + t ^ 2 * (∫ ξ, W ξ ∂ν) := by
    intro t
    have hnn : 0 ≤ ∫ ξ, (Z ξ - t * W ξ) ^ 2 ∂ν := integral_nonneg (fun ξ => sq_nonneg _)
    have hexp : (fun ξ => (Z ξ - t * W ξ) ^ 2) = fun ξ => (Z ξ ^ 2 - (2 * t) * Z ξ) + (t ^ 2) * W ξ := by
      funext ξ
      calc (Z ξ - t * W ξ) ^ 2 = Z ξ ^ 2 - 2 * t * (Z ξ * W ξ) + t ^ 2 * W ξ ^ 2 := by ring
        _ = (Z ξ ^ 2 - (2 * t) * Z ξ) + (t ^ 2) * W ξ := by rw [hZW ξ, hW2 ξ]
    have hi1 : ∫ ξ, ((Z ξ ^ 2 - (2 * t) * Z ξ) + (t ^ 2) * W ξ) ∂ν =
        (∫ ξ, (Z ξ ^ 2 - (2 * t) * Z ξ) ∂ν) + ∫ ξ, (t ^ 2) * W ξ ∂ν :=
      MeasureTheory.integral_add (hZ_sq_int.sub (hZ_int.const_mul (2 * t))) (hW_int.const_mul (t ^ 2))
    have hi2 : ∫ ξ, (Z ξ ^ 2 - (2 * t) * Z ξ) ∂ν = (∫ ξ, Z ξ ^ 2 ∂ν) - ∫ ξ, (2 * t) * Z ξ ∂ν :=
      MeasureTheory.integral_sub hZ_sq_int (hZ_int.const_mul (2 * t))
    have hi3 : ∫ ξ, (2 * t) * Z ξ ∂ν = (2 * t) * ∫ ξ, Z ξ ∂ν := MeasureTheory.integral_const_mul _ _
    have hi4 : ∫ ξ, (t ^ 2) * W ξ ∂ν = (t ^ 2) * ∫ ξ, W ξ ∂ν := MeasureTheory.integral_const_mul _ _
    rw [hexp, hi1, hi2, hi3, hi4] at hnn
    linarith only [hnn]
  rw [← hEZ, ← hEZ2, ← hEW]
  by_cases hA0 : (∫ ξ, W ξ ∂ν) = 0
  · have hZ0 : ∫ ξ, Z ξ ∂ν = 0 := by
      by_contra hne
      have hbad := hquad (((∫ ξ, Z ξ ^ 2 ∂ν) + 1) / (2 * ∫ ξ, Z ξ ∂ν))
      rw [hA0, mul_zero, add_zero] at hbad
      have hmul : 2 * (((∫ ξ, Z ξ ^ 2 ∂ν) + 1) / (2 * ∫ ξ, Z ξ ∂ν)) * (∫ ξ, Z ξ ∂ν) =
          (∫ ξ, Z ξ ^ 2 ∂ν) + 1 := by field_simp
      linarith
    rw [hZ0, hA0]; norm_num
  · have hApos : 0 < ∫ ξ, W ξ ∂ν := lt_of_le_of_ne (hEW ▸ ENNReal.toReal_nonneg) (Ne.symm hA0)
    have hmin := hquad ((∫ ξ, Z ξ ∂ν) / (∫ ξ, W ξ ∂ν))
    have hmul := mul_nonneg hmin hApos.le
    have halg : ((∫ ξ, Z ξ ^ 2 ∂ν) - 2 * ((∫ ξ, Z ξ ∂ν) / (∫ ξ, W ξ ∂ν)) * (∫ ξ, Z ξ ∂ν) +
        ((∫ ξ, Z ξ ∂ν) / (∫ ξ, W ξ ∂ν)) ^ 2 * (∫ ξ, W ξ ∂ν)) * (∫ ξ, W ξ ∂ν) =
        (∫ ξ, W ξ ∂ν) * (∫ ξ, Z ξ ^ 2 ∂ν) - (∫ ξ, Z ξ ∂ν) ^ 2 := by field_simp; ring
    linarith only [hmul, halg]

set_option maxHeartbeats 800000 in
/-- Bridge Paley-Zygmund lower bound on `refM x y (forbiddenEvent d)` for every lap `j ≥ ⌈4 * J⌉₊`! -/
theorem refM_forbidden_lap_lower {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ b₀ c_PZ : ℝ, 1 < b₀ ∧ 0 < c_PZ ∧
      ∀ {β : ℝ}, b₀ ≤ β →
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
        (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ),
        (∀ dir t, Measurable (Nproc dir t)) →
        (∀ dir ξ, Nproc dir 0 ξ = 0) →
        (∀ dir ξ, Monotone (fun t => Nproc dir t ξ)) →
        (∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
          (∀ i, 0 ≤ a i ∧ a i < b i) →
          (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
          (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
            ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
        ∀ (x y : Fin d → ℤ) (j : ℕ),
          let s : ℝ := (d : ℝ) / 2
          let D : ℝ := β ^ (s - 1)
          let J : ℝ := 1 + TothGreen.radius (y - x) ^ 2 / β
          Nat.ceil (4 * J) ≤ j →
          c_PZ * β ^ (-s) * (j : ℝ) ^ (-s) * min 1 ((j : ℝ) / D) ≤
            (ν {ξ | (fun i : Fin d => x i + (Nproc (i, true) ((j : ℝ) * β) ξ : ℤ) -
              (Nproc (i, false) ((j : ℝ) * β) ξ : ℤ)) = y ∧
              (j, fun u : ℚ => fun i : Fin d => x i +
                (Nproc (i, true) (min (j : ℝ) (max 0 (u : ℝ)) * β) ξ : ℤ) -
                (Nproc (i, false) (min (j : ℝ) (max 0 (u : ℝ)) * β) ξ : ℤ)) ∈
                forbiddenEvent d}).toReal := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  let s : ℝ := (d : ℝ) / 2
  have hs1 : 1 < s := by dsimp only [s]; linarith
  obtain ⟨b_low, c₀, hb_low, hc0, hlow⟩ := kernel_lower_of_ratio hd3
  let b₀ : ℝ := max 2 b_low
  have hb0 : 1 < b₀ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  let S_p : ℝ := 1 + (1 + 1 / (s - 1))
  have hSp : 0 < S_p := by dsimp only [S_p]; positivity
  let C_var : ℝ := 2 ^ s * (1 + 2 * 2 ^ s * S_p)
  have hCvar : 0 < C_var := by dsimp only [C_var]; positivity
  let c_PZ : ℝ := (c₀ ^ 2 / 16) ^ 2 / (2 * C_var)
  have hcPZ : 0 < c_PZ := by dsimp only [c_PZ]; positivity
  refine ⟨b₀, c_PZ, hb0, hcPZ, ?_⟩
  intro β hβ Ξ _ ν _ Nproc hNm hN0 hMono hNlaw x y j _s D J hj_ge
  have hβ2 : 2 ≤ β := (le_max_left _ _).trans hβ
  have hβ_low : b_low ≤ β := (le_max_right _ _).trans hβ
  have hβ0 : 0 < β := by linarith
  have hJ1 : 1 ≤ J := by
    dsimp only [J]
    have hnn : 0 ≤ TothGreen.radius (y - x) ^ 2 / β := by positivity
    linarith
  have hj_ge4J : 4 * J ≤ (j : ℝ) := (Nat.le_ceil (4 * J)).trans (by exact_mod_cast hj_ge)
  have hj4 : 4 ≤ j := by
    have : (4 : ℝ) ≤ (j : ℝ) := by linarith
    exact_mod_cast this
  have hj0 : (0 : ℝ) < (j : ℝ) := by positivity
  -- Discrete sampling parameters: `K = j / 4 ≥ 1`, `m = ⌊β⌋₊ ≥ 2`, step `h = β / m ∈ [1, 2)`:
  let K : ℕ := j / 4
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hK_ge : (j : ℝ) / 8 ≤ (K : ℝ) := by
    have : j ≤ 8 * K := by dsimp only [K]; omega
    have hR : (j : ℝ) ≤ 8 * (K : ℝ) := by exact_mod_cast this
    linarith
  have hK_le : (K : ℝ) ≤ (j : ℝ) / 4 := by
    have : 4 * K ≤ j := by dsimp only [K]; omega
    have hR : 4 * (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast this
    linarith
  let m : ℕ := Nat.floor β
  have hm2 : 2 ≤ m := Nat.le_floor hβ2
  have hm_le : (m : ℝ) ≤ β := Nat.floor_le hβ0.le
  have hm_ge : β / 2 ≤ (m : ℝ) := by
    have hsub : β < (m : ℝ) + 1 := Nat.lt_floor_add_one β
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  let h : ℝ := β / (m : ℝ)
  have hh_ge1 : 1 ≤ h := (one_le_div (by positivity : (0 : ℝ) < (m : ℝ))).mpr hm_le
  have hh_lt2 : h < 2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))).mpr (by
    have hsub : β < (m : ℝ) + 1 := Nat.lt_floor_add_one β
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith)
  -- Index set `I = Fin K × Fin m`, time start `tIdx (k, r) = 2 * k * β + r * h`:
  let tIdx : Fin K × Fin m → ℝ := fun p => 2 * (p.1.val : ℝ) * β + (p.2.val : ℝ) * h
  let E_br : Set Ξ := {ξ | (fun i : Fin d => x i + (Nproc (i, true) ((j : ℝ) * β) ξ : ℤ) -
    (Nproc (i, false) ((j : ℝ) * β) ξ : ℤ)) = y}
  let E_idx : Fin K × Fin m → Set Ξ := fun p => {ξ | rwInc Nproc (tIdx p) (tIdx p + β) ξ = 0}
  let E_F : Set Ξ := {ξ | (j, fun u : ℚ => fun i : Fin d => x i +
    (Nproc (i, true) (min (j : ℝ) (max 0 (u : ℝ)) * β) ξ : ℤ) -
    (Nproc (i, false) (min (j : ℝ) (max 0 (u : ℝ)) * β) ξ : ℤ)) ∈ forbiddenEvent d}
  have hEbr_m : MeasurableSet E_br := by
    have heq : E_br = {ξ | rwInc Nproc 0 ((j : ℝ) * β) ξ = y - x} := by
      ext ξ; simp only [E_br, Set.mem_ofPred_eq, rwInc_zero_eq_sub Nproc hN0]
      constructor <;> intro h <;> funext i <;> [have := congrFun h i; have := congrFun h i] <;>
        simp only [Pi.add_apply, Pi.sub_apply] at * <;> omega
    rw [heq]; exact measurableSet_rwInc_eq Nproc hNm 0 ((j : ℝ) * β) (y - x)
  have hEidx_m : ∀ p, MeasurableSet (E_idx p) := fun p =>
    measurableSet_rwInc_eq Nproc hNm (tIdx p) (tIdx p + β) 0
  -- Any `ξ ∈ E_idx p` implies `ξ ∈ E_F`!
  have hsub_F : ∀ p : Fin K × Fin m, E_idx p ⊆ E_F := by
    intro ⟨k, r⟩ ξ hξ
    refine ⟨2 * k.val, 2 * k.val + 1, by omega, by dsimp only [K] at *; omega,
      (r.val : ℚ) / (m : ℚ), by positivity, ?_, ?_⟩
    · exact (div_lt_one (by exact_mod_cast (show 0 < m by omega) : (0 : ℚ) < (m : ℚ))).mpr
        (by exact_mod_cast r.isLt)
    · have hq0 : (0 : ℝ) ≤ ((r.val : ℚ) / (m : ℚ) : ℝ) := by positivity
      have hq1 : ((r.val : ℚ) / (m : ℚ) : ℝ) < 1 := by
        push_cast; exact (div_lt_one (by positivity : (0 : ℝ) < (m : ℝ))).mpr (by exact_mod_cast r.isLt)
      have ha_eq : min (j : ℝ) (max 0 ((((2 * k.val : ℕ) : ℚ) + (r.val : ℚ) / (m : ℚ) : ℚ) : ℝ)) * β =
          tIdx (k, r) := by
        push_cast
        have hle : (2 * (k.val : ℝ) + (r.val : ℝ) / (m : ℝ)) ≤ (j : ℝ) := by
          have : (2 * k.val + 1 : ℕ) ≤ j := by dsimp only [K] at *; omega
          have hR : 2 * (k.val : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast this
          have hrm : (r.val : ℝ) / (m : ℝ) < 1 := by simpa using hq1
          linarith
        rw [max_eq_right (by positivity), min_eq_right hle]
        dsimp only [tIdx, h]; ring
      have hb_eq : min (j : ℝ) (max 0 ((((2 * k.val + 1 : ℕ) : ℚ) + (r.val : ℚ) / (m : ℚ) : ℚ) : ℝ)) * β =
          tIdx (k, r) + β := by
        push_cast
        have hle : (2 * (k.val : ℝ) + 1 + (r.val : ℝ) / (m : ℝ)) ≤ (j : ℝ) := by
          have : (2 * k.val + 2 : ℕ) ≤ j := by dsimp only [K] at *; omega
          have hR : 2 * (k.val : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast this
          have hrm : (r.val : ℝ) / (m : ℝ) < 1 := by simpa using hq1
          linarith
        rw [max_eq_right (by positivity), min_eq_right hle]
        dsimp only [tIdx, h]; ring
      dsimp only
      rw [ha_eq, hb_eq]
      have hsub := rw_sub_eq_rwInc Nproc hMono x (by linarith : tIdx (k, r) ≤ tIdx (k, r) + β) ξ
      have hz : rwInc Nproc (tIdx (k, r)) (tIdx (k, r) + β) ξ = 0 := hξ
      rw [hz] at hsub
      funext i; have hi := congrFun hsub i; simp only [Pi.zero_apply] at hi; omega
  -- Define `Z(ξ) = ∑ p : Fin K × Fin m, indicator (E_idx p) 1 ξ`:
  let E_pos : Set Ξ := ⋃ p : Fin K × Fin m, E_idx p
  have hEpos_m : MeasurableSet E_pos := MeasurableSet.iUnion hEidx_m
  have hEpos_sub : E_br ∩ E_pos ⊆ {ξ | ξ ∈ E_br ∧ ξ ∈ E_F} := by
    rintro ξ ⟨h1, h2⟩
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp h2
    exact ⟨h1, hsub_F p hp⟩
  -- Step A: First moment `M₁ := ∑ p, (ν (E_idx p ∩ E_br)).toReal`:
  have htIdx_le : ∀ p : Fin K × Fin m, tIdx p + β < (2 * (K : ℝ)) * β := by
    intro ⟨k, r⟩; dsimp only [tIdx, h]
    have hrm : (r.val : ℝ) * (β / (m : ℝ)) < β := by
      have hlt : (r.val : ℝ) < (m : ℝ) := by exact_mod_cast r.isLt
      have h1 : (r.val : ℝ) / (m : ℝ) < 1 := (div_lt_one (by positivity : (0 : ℝ) < (m : ℝ))).mpr hlt
      calc (r.val : ℝ) * (β / (m : ℝ)) = ((r.val : ℝ) / (m : ℝ)) * β := by ring
        _ < 1 * β := mul_lt_mul_of_pos_right h1 hβ0
        _ = β := one_mul β
    have hk : (k.val : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast k.isLt
    nlinarith
  have h2K_le : 2 * (K : ℝ) * β ≤ (j : ℝ) * β / 2 := by nlinarith
  have hM1_lo : (c₀ ^ 2 / 16) * β ^ (-s) * (j : ℝ) ^ (-s) * ((j : ℝ) / D) ≤
      ∑ p : Fin K × Fin m, (ν (E_idx p ∩ E_br)).toReal := by
    have hterm : ∀ p : Fin K × Fin m,
        c₀ ^ 2 * β ^ (-s) * ((j : ℝ) * β) ^ (-s) ≤ (ν (E_idx p ∩ E_br)).toReal := by
      intro p
      have h0 : 0 ≤ tIdx p := by dsimp only [tIdx, h]; positivity
      have hlt : tIdx p + β < (j : ℝ) * β := lt_of_lt_of_le (htIdx_le p) (by
        have hjp : 0 < (j : ℝ) * β := by positivity
        linarith [h2K_le])
      have hex := bridge_single_zero_inc Ξ ν Nproc hNm hN0 hMono hNlaw hβ0 h0 hlt x y
      have hset : E_idx p ∩ E_br = {ξ | rwInc Nproc (tIdx p) (tIdx p + β) ξ = 0 ∧
          (fun i : Fin d => x i + (Nproc (i, true) ((j : ℝ) * β) ξ : ℤ) -
            (Nproc (i, false) ((j : ℝ) * β) ξ : ℤ)) = y} := rfl
      rw [hset, hex]
      have hk1 : c₀ * β ^ (-s) ≤ TothGreen.kernel (d := d) β 0 := by
        have h := hlow hβ_low 0 (by simp [TothGreen.r_sq]; linarith)
        simpa [s, neg_div] using h
      have hk2 : c₀ * ((j : ℝ) * β) ^ (-s) ≤ TothGreen.kernel ((j : ℝ) * β - β) (y - x) := by
        have ht_ge : b_low ≤ (j : ℝ) * β - β := by
          have : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj4
          nlinarith
        have hrat : TothGreen.radius (y - x) ^ 2 ≤ (j : ℝ) * β - β := by
          have h1 : TothGreen.radius (y - x) ^ 2 ≤ J * β := (div_le_iff₀ hβ0).mp (by dsimp only [J]; linarith)
          nlinarith
        have h1 := hlow ht_ge (y - x) hrat
        have h2 : ((j : ℝ) * β) ^ (-s) ≤ ((j : ℝ) * β - β) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by nlinarith) (by linarith) (by linarith)
        have hneg : -(d : ℝ) / 2 = -s := by dsimp only [s]; ring
        rw [hneg] at h1
        exact (mul_le_mul_of_nonneg_left h2 hc0.le).trans h1
      calc c₀ ^ 2 * β ^ (-s) * ((j : ℝ) * β) ^ (-s)
          = (c₀ * β ^ (-s)) * (c₀ * ((j : ℝ) * β) ^ (-s)) := by ring
        _ ≤ TothGreen.kernel β 0 * TothGreen.kernel ((j : ℝ) * β - β) (y - x) :=
            mul_le_mul hk1 hk2 (by positivity) (TothGreen.kernel_nn hβ0.le 0)
    have hcard : (j : ℝ) * β / 16 ≤ ((Finset.univ : Finset (Fin K × Fin m)).card : ℝ) := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      nlinarith
    calc (c₀ ^ 2 / 16) * β ^ (-s) * (j : ℝ) ^ (-s) * ((j : ℝ) / D)
        = (c₀ ^ 2 * β ^ (-s) * ((j : ℝ) * β) ^ (-s)) * ((j : ℝ) * β / 16) := by
            rw [Real.mul_rpow hj0.le hβ0.le]
            have hD_eq : D = β ^ (s - 1) := rfl
            rw [hD_eq, div_eq_mul_inv (j : ℝ), ← Real.rpow_neg hβ0.le, show -(s - 1) = 1 - s by ring,
              Real.rpow_sub hβ0, Real.rpow_one, Real.rpow_neg hβ0.le]
            have : β ^ s ≠ 0 := (Real.rpow_pos_of_pos hβ0 s).ne'
            field_simp
      _ ≤ (c₀ ^ 2 * β ^ (-s) * ((j : ℝ) * β) ^ (-s)) * ((Finset.univ : Finset (Fin K × Fin m)).card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = ∑ _p : Fin K × Fin m, (c₀ ^ 2 * β ^ (-s) * ((j : ℝ) * β) ^ (-s)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p : Fin K × Fin m, (ν (E_idx p ∩ E_br)).toReal := Finset.sum_le_sum (fun p _ => hterm p)
  -- Step B: Second moment `M₂ := ∑ p, ∑ q, (ν (E_idx p ∩ E_idx q ∩ E_br)).toReal`:
  -- First, decouple the second half `[2Kβ, jβ]` (length `≥ jβ / 2`):
  let T_half : ℝ := 2 * (K : ℝ) * β
  have hThalf_pos : 0 < T_half := by dsimp only [T_half]; positivity
  have hThalf_lt : T_half < (j : ℝ) * β := by
    have : (2 * K : ℝ) ≤ (j : ℝ) / 2 := by nlinarith
    dsimp only [T_half]; nlinarith
  have hdecouple : ∀ p q : Fin K × Fin m,
      (ν (E_idx p ∩ E_idx q ∩ E_br)).toReal ≤
        ((j : ℝ) * β / 2) ^ (-s) * (ν (E_idx p ∩ E_idx q)).toReal := by
    intro p q
    have hrem_ge : (j : ℝ) * β / 2 ≤ (j : ℝ) * β - T_half := by dsimp only [T_half]; linarith
    have hrem_ge1 : 1 ≤ (j : ℝ) * β - T_half := by
      have : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj4
      nlinarith
    have hdec := decouple_two_zero_inc Ξ ν Nproc hNm hN0 hMono hNlaw hβ0
      (by dsimp only [tIdx, h]; positivity) (by dsimp only [tIdx, h]; positivity)
      (htIdx_le p).le (htIdx_le q).le hThalf_pos hThalf_lt hrem_ge1 x y
    refine hdec.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    rw [show -(d : ℝ) / 2 = -s by dsimp only [s]; ring]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hrem_ge (by linarith)
  -- Now bound unconditioned `∑ p, ∑ q, (ν (E_idx p ∩ E_idx q)).toReal`:
  have hM2_uncond : ∑ p : Fin K × Fin m, ∑ q : Fin K × Fin m, (ν (E_idx p ∩ E_idx q)).toReal ≤
      ((j : ℝ) / D) ^ 2 + 2 * 2 ^ s * S_p * ((j : ℝ) / D) := by
    -- Split into `p.1 ≠ q.1` (independent!) and `p.1 = q.1` (same pair!):
    have hsplit_pq : ∀ p : Fin K × Fin m,
        (∑ q : Fin K × Fin m, (ν (E_idx p ∩ E_idx q)).toReal) =
        (∑ q ∈ Finset.univ.filter (fun q : Fin K × Fin m => p.1 ≠ q.1), (ν (E_idx p ∩ E_idx q)).toReal) +
        (∑ q ∈ Finset.univ.filter (fun q : Fin K × Fin m => p.1 = q.1), (ν (E_idx p ∩ E_idx q)).toReal) := by
      intro p
      have h := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin K × Fin m))
        (fun q => p.1 ≠ q.1) (fun q => (ν (E_idx p ∩ E_idx q)).toReal)).symm
      simpa using h
    simp_rw [hsplit_pq, Finset.sum_add_distrib]
    -- Part 1: Different pairs `p.1 ≠ q.1` → disjoint intervals `[tIdx p, tIdx p + β]` and `[tIdx q, tIdx q + β]`!
    have hdiff_le : ∑ p : Fin K × Fin m,
        ∑ q ∈ Finset.univ.filter (fun q : Fin K × Fin m => p.1 ≠ q.1), (ν (E_idx p ∩ E_idx q)).toReal ≤
        ((j : ℝ) / D) ^ 2 := by
      have hind_pq : ∀ p q : Fin K × Fin m, p.1 ≠ q.1 →
          (ν (E_idx p ∩ E_idx q)).toReal ≤ β ^ (-s) * β ^ (-s) := by
        intro p q hne
        have hdisj : tIdx p + β ≤ tIdx q ∨ tIdx q + β ≤ tIdx p := by
          have h1 : ∀ a b : Fin K × Fin m, a.1.val < b.1.val → tIdx a + β ≤ tIdx b := by
            intro a b hlt
            have hstep : (a.1.val : ℝ) + 1 ≤ (b.1.val : ℝ) := by exact_mod_cast hlt
            have ha_r : (a.2.val : ℝ) * h ≤ β := by
              dsimp only [h]
              calc (a.2.val : ℝ) * (β / (m : ℝ)) = ((a.2.val : ℝ) / (m : ℝ)) * β := by ring
                _ ≤ 1 * β := mul_le_mul_of_nonneg_right
                    ((div_le_one (by positivity : (0 : ℝ) < (m : ℝ))).mpr (by exact_mod_cast a.2.isLt.le)) hβ0.le
                _ = β := one_mul β
            dsimp only [tIdx]; have : 0 ≤ (b.2.val : ℝ) * h := by dsimp only [h]; positivity
            nlinarith
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact Or.inl (h1 p q hlt)
          · exact Or.inr (h1 q p hgt)
        have hind := dirCnt_disjoint_indep (m := 2) Ξ ν Nproc hNm hNlaw
          ![tIdx p, tIdx q] ![tIdx p + β, tIdx q + β]
          (fun r => by fin_cases r <;> dsimp <;> [exact ⟨by dsimp only [tIdx, h]; positivity, by linarith⟩;
              exact ⟨by dsimp only [tIdx, h]; positivity, by linarith⟩])
          (fun r₁ r₂ hne' => by fin_cases r₁ <;> fin_cases r₂ <;> dsimp at * <;> first
            | exact (hne' rfl).elim | exact hdisj | exact hdisj.symm)
          ![fun c => incOfCnt c = 0, fun c => incOfCnt c = 0]
        have hset : E_idx p ∩ E_idx q = {ξ | ∀ r : Fin 2, (![fun c => incOfCnt c = 0, fun c => incOfCnt c = 0] r)
            (dirCnt Nproc (![tIdx p, tIdx q] r) (![tIdx p + β, tIdx q + β] r) ξ)} := by
          ext ξ; simp only [Set.mem_inter_iff, E_idx, Set.mem_ofPred_eq, Fin.forall_fin_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, rwInc_eq_incOfCnt]
        rw [hset, hind, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← rwInc_eq_incOfCnt]
        rw [rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw (by dsimp only [tIdx, h]; positivity) (by linarith) 0,
            rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw (by dsimp only [tIdx, h]; positivity) (by linarith) 0,
            remove_first_term, remove_first_term]
        have hkl := TothGreen.kernel_le (by linarith : 1 ≤ β) (0 : Fin d → ℤ)
        rw [show -(d : ℝ) / 2 = -s by dsimp only [s]; ring] at hkl
        exact mul_le_mul hkl hkl (TothGreen.kernel_nn hβ0.le 0) (by positivity)
      have hcard_le : ((Finset.univ : Finset (Fin K × Fin m)).card : ℝ) ≤ (j : ℝ) * β := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; nlinarith
      calc ∑ p : Fin K × Fin m, ∑ q ∈ Finset.univ.filter (fun q : Fin K × Fin m => p.1 ≠ q.1),
              (ν (E_idx p ∩ E_idx q)).toReal
          ≤ ∑ _p : Fin K × Fin m, ∑ _q : Fin K × Fin m, (β ^ (-s) * β ^ (-s)) := by
            apply Finset.sum_le_sum; intro p _
            calc ∑ q ∈ Finset.univ.filter (fun q : Fin K × Fin m => p.1 ≠ q.1), (ν (E_idx p ∩ E_idx q)).toReal
                ≤ ∑ _q ∈ Finset.univ.filter (fun q : Fin K × Fin m => p.1 ≠ q.1), (β ^ (-s) * β ^ (-s)) :=
                  Finset.sum_le_sum (fun q hq => hind_pq p q (Finset.mem_filter.mp hq).2)
              _ ≤ ∑ _q : Fin K × Fin m, (β ^ (-s) * β ^ (-s)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = ((Finset.univ : Finset (Fin K × Fin m)).card : ℝ) ^ 2 * (β ^ (-s) * β ^ (-s)) := by
            simp [sq]; ring
        _ ≤ ((j : ℝ) * β) ^ 2 * (β ^ (-s) * β ^ (-s)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard_le 2) (by positivity)
        _ = ((j : ℝ) / D) ^ 2 := by
            dsimp only [D]
            rw [div_pow, ← Real.rpow_natCast (β ^ (s - 1)) 2, ← Real.rpow_mul hβ0.le,
              div_eq_mul_inv, ← Real.rpow_neg hβ0.le]
            have h1 : β ^ (2 : ℕ) * (β ^ (-s) * β ^ (-s)) = β ^ (-((s - 1) * 2)) := by
              rw [← Real.rpow_natCast β 2, ← Real.rpow_add hβ0, ← Real.rpow_add hβ0]
              congr 1; push_cast; ring
            calc ((j : ℝ) * β) ^ 2 * (β ^ (-s) * β ^ (-s))
                = (j : ℝ) ^ 2 * (β ^ 2 * (β ^ (-s) * β ^ (-s))) := by ring
              _ = (j : ℝ) ^ 2 * β ^ (-((s - 1) * 2)) := by rw [h1]
    -- Part 2: Same pair `p.1 = q.1`:
    have hsame_le : ∑ p : Fin K × Fin m,
        ∑ q ∈ Finset.univ.filter (fun q : Fin K × Fin m => p.1 = q.1), (ν (E_idx p ∩ E_idx q)).toReal ≤
        2 * 2 ^ s * S_p * ((j : ℝ) / D) := by
      have hrow_r : ∀ (k : Fin K) (r₁ : Fin m),
          ∑ r₂ : Fin m, (ν (E_idx (k, r₁) ∩ E_idx (k, r₂))).toReal ≤
            2 * 2 ^ s * β ^ (-s) * S_p := by
        intro k r₁
        have hpt : ∀ r₂ : Fin m, (ν (E_idx (k, r₁) ∩ E_idx (k, r₂))).toReal ≤
            2 ^ s * β ^ (-s) * (if r₁ = r₂ then 1 else ((Int.natAbs ((r₂.val : ℤ) - (r₁.val : ℤ)) : ℕ) : ℝ) ^ (-s)) := by
          intro r₂
          by_cases he : r₁ = r₂
          · subst he; simp only [ite_true, mul_one]
            have ht0 : 0 ≤ tIdx (k, r₁) := by dsimp only [tIdx, h]; positivity
            have h1 := pair_zero_inc_prob_le Ξ ν Nproc hNm hMono hNlaw hβ2 ht0 le_rfl (by linarith)
            simp only [sub_self, show (0 : ℝ) < 1 by norm_num, ite_true, mul_one] at h1
            have hneg : -(d : ℝ) / 2 = -s := by dsimp only [s]; ring
            rw [hneg] at h1
            exact h1
          · simp only [he, ite_false]
            have hsym : ∀ a b : Fin m, a.val < b.val →
                (ν (E_idx (k, a) ∩ E_idx (k, b))).toReal ≤
                  2 ^ s * β ^ (-s) * ((b.val - a.val : ℕ) : ℝ) ^ (-s) := by
              intro a b hab
              have ht_le : tIdx (k, a) ≤ tIdx (k, b) := by
                dsimp only [tIdx]; have : (a.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hab.le
                nlinarith [hh_ge1]
              have hgap : tIdx (k, b) < tIdx (k, a) + β := by
                dsimp only [tIdx, h]
                have hlt : (b.val : ℝ) < (m : ℝ) := by exact_mod_cast b.isLt
                have h1 : (b.val : ℝ) * (β / (m : ℝ)) < β := by
                  calc (b.val : ℝ) * (β / (m : ℝ)) = ((b.val : ℝ) / (m : ℝ)) * β := by ring
                    _ < 1 * β := mul_lt_mul_of_pos_right ((div_lt_one (by positivity : (0 : ℝ) < (m : ℝ))).mpr hlt) hβ0
                    _ = β := one_mul β
                have : 0 ≤ (a.val : ℝ) * (β / (m : ℝ)) := by positivity
                linarith
              have hsub_ge : ((b.val - a.val : ℕ) : ℝ) ≤ tIdx (k, b) - tIdx (k, a) := by
                dsimp only [tIdx]
                have hdiff : ((b.val - a.val : ℕ) : ℝ) = (b.val : ℝ) - (a.val : ℝ) := by
                  rw [Nat.cast_sub hab.le]
                rw [hdiff]; nlinarith [hh_ge1, show (1 : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) by
                  have : 1 ≤ b.val - a.val := by omega
                  rw [← hdiff]; exact_mod_cast this]
              have h1 := pair_zero_inc_prob_le Ξ ν Nproc hNm hMono hNlaw hβ2
                (by dsimp only [tIdx, h]; positivity) ht_le hgap
              have hge1 : ¬ (tIdx (k, b) - tIdx (k, a) < 1) := by
                have : (1 : ℝ) ≤ ((b.val - a.val : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ b.val - a.val by omega)
                linarith
              simp only [hge1, ite_false] at h1
              refine h1.trans ?_
              have hneg : -(d : ℝ) / 2 = -s := by dsimp only [s]; ring
              rw [hneg]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < b.val - a.val by omega)) hsub_ge (by linarith))
                (by positivity)
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne he) with hlt | hgt
            · have hna : Int.natAbs ((r₂.val : ℤ) - (r₁.val : ℤ)) = r₂.val - r₁.val := by omega
              rw [hna]; exact hsym r₁ r₂ hlt
            · have hna : Int.natAbs ((r₂.val : ℤ) - (r₁.val : ℤ)) = r₁.val - r₂.val := by omega
              rw [hna, Set.inter_comm]; exact hsym r₂ r₁ hgt
        -- Sum over `r₂`: `r₂ = r₁` gives `1`, `r₂ > r₁` gives `≤ ∑_{l≥1} l^(-s)`, `r₂ < r₁` gives `≤ ∑_{l≥1} l^(-s)`!
        have hpser := pseries_tail_from_le hs1 (M := 1) le_rfl
        have hsum_pos_int : ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) →
            ∑ n ∈ S, (n : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
          intro S hS1
          let S' : Finset ℕ := S.image (fun n => n - 1)
          have hrew : ∑ n ∈ S, (n : ℝ) ^ (-s) = ∑ l ∈ S', ((1 + l : ℕ) : ℝ) ^ (-s) := by
            rw [Finset.sum_image]
            · apply Finset.sum_congr rfl; intro n hn
              have h1 := hS1 n hn; congr 1; exact_mod_cast (by omega : n = 1 + (n - 1))
            · intro a ha b hb hab; have ha1 := hS1 a ha; have hb1 := hS1 b hb; dsimp only at hab; omega
          rw [hrew]
          exact (hpser.1.sum_le_tsum S' (fun _ _ => by positivity)).trans (by simpa using hpser.2)
        have hsplit_r : ∑ r₂ : Fin m, (if r₁ = r₂ then (1 : ℝ) else
              ((Int.natAbs ((r₂.val : ℤ) - (r₁.val : ℤ)) : ℕ) : ℝ) ^ (-s)) ≤ 2 * S_p := by
          let S_lt := Finset.univ.filter (fun r₂ : Fin m => r₂.val < r₁.val)
          let S_gt := Finset.univ.filter (fun r₂ : Fin m => r₁.val < r₂.val)
          have hpart : ∑ r₂ : Fin m, (if r₁ = r₂ then (1 : ℝ) else
                ((Int.natAbs ((r₂.val : ℤ) - (r₁.val : ℤ)) : ℕ) : ℝ) ^ (-s)) =
              1 + (∑ r₂ ∈ S_lt, ((r₁.val - r₂.val : ℕ) : ℝ) ^ (-s)) +
                  (∑ r₂ ∈ S_gt, ((r₂.val - r₁.val : ℕ) : ℝ) ^ (-s)) := by
            have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
              (fun r₂ => r₁ = r₂) (fun r₂ => if r₁ = r₂ then (1 : ℝ) else
                ((Int.natAbs ((r₂.val : ℤ) - (r₁.val : ℤ)) : ℕ) : ℝ) ^ (-s))).symm
            rw [h1]
            have hsing : Finset.univ.filter (fun r₂ : Fin m => r₁ = r₂) = {r₁} := by
              ext r₂; simp [eq_comm]
            rw [hsing, Finset.sum_singleton, if_pos rfl]
            have h2 := (Finset.sum_filter_add_sum_filter_not
              (Finset.univ.filter (fun r₂ : Fin m => ¬ r₁ = r₂))
              (fun r₂ => r₂.val < r₁.val) (fun r₂ => if r₁ = r₂ then (1 : ℝ) else
                ((Int.natAbs ((r₂.val : ℤ) - (r₁.val : ℤ)) : ℕ) : ℝ) ^ (-s))).symm
            rw [h2, add_assoc]
            congr 1; congr 1
            · have hf1 : (Finset.univ.filter (fun r₂ : Fin m => ¬ r₁ = r₂)).filter (fun r₂ => r₂.val < r₁.val) = S_lt := by
                ext r₂; simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; omega
              rw [hf1]; apply Finset.sum_congr rfl; intro r₂ hr₂
              have hlt : r₂.val < r₁.val := (Finset.mem_filter.mp hr₂).2
              have hne : r₁ ≠ r₂ := fun h => by subst h; omega
              rw [if_neg hne]; congr 2; omega
            · have hf2 : (Finset.univ.filter (fun r₂ : Fin m => ¬ r₁ = r₂)).filter (fun r₂ => ¬ r₂.val < r₁.val) = S_gt := by
                ext r₂; simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; omega
              rw [hf2]; apply Finset.sum_congr rfl; intro r₂ hr₂
              have hgt : r₁.val < r₂.val := (Finset.mem_filter.mp hr₂).2
              have hne : r₁ ≠ r₂ := fun h => by subst h; omega
              rw [if_neg hne]; congr 2; omega
          rw [hpart]
          have hlt_le : ∑ r₂ ∈ S_lt, ((r₁.val - r₂.val : ℕ) : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
            have hrew : ∑ r₂ ∈ S_lt, ((r₁.val - r₂.val : ℕ) : ℝ) ^ (-s) =
                ∑ n ∈ S_lt.image (fun r₂ => r₁.val - r₂.val), (n : ℝ) ^ (-s) := by
              rw [Finset.sum_image]
              intro a ha b hb hab
              have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
              dsimp only at hab; exact Fin.ext (by omega)
            rw [hrew]; apply hsum_pos_int; intro n hn
            obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hn
            have := (Finset.mem_filter.mp hr₂).2; omega
          have hgt_le : ∑ r₂ ∈ S_gt, ((r₂.val - r₁.val : ℕ) : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
            have hrew : ∑ r₂ ∈ S_gt, ((r₂.val - r₁.val : ℕ) : ℝ) ^ (-s) =
                ∑ n ∈ S_gt.image (fun r₂ => r₂.val - r₁.val), (n : ℝ) ^ (-s) := by
              rw [Finset.sum_image]
              intro a ha b hb hab
              have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
              dsimp only at hab; exact Fin.ext (by omega)
            rw [hrew]; apply hsum_pos_int; intro n hn
            obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hn
            have := (Finset.mem_filter.mp hr₂).2; omega
          dsimp only [S_p]; linarith
        calc ∑ r₂ : Fin m, (ν (E_idx (k, r₁) ∩ E_idx (k, r₂))).toReal
            ≤ ∑ r₂ : Fin m, (2 ^ s * β ^ (-s) * (if r₁ = r₂ then (1 : ℝ) else
                ((Int.natAbs ((r₂.val : ℤ) - (r₁.val : ℤ)) : ℕ) : ℝ) ^ (-s))) :=
              Finset.sum_le_sum (fun r₂ _ => hpt r₂)
          _ = 2 ^ s * β ^ (-s) * ∑ r₂ : Fin m, (if r₁ = r₂ then (1 : ℝ) else
                ((Int.natAbs ((r₂.val : ℤ) - (r₁.val : ℤ)) : ℕ) : ℝ) ^ (-s)) := by rw [Finset.mul_sum]
          _ ≤ 2 ^ s * β ^ (-s) * (2 * S_p) := mul_le_mul_of_nonneg_left hsplit_r (by positivity)
          _ = 2 * 2 ^ s * β ^ (-s) * S_p := by ring
      have hcard_le : ((Finset.univ : Finset (Fin K × Fin m)).card : ℝ) ≤ (j : ℝ) * β := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; nlinarith
      calc ∑ p : Fin K × Fin m, ∑ q ∈ Finset.univ.filter (fun q : Fin K × Fin m => p.1 = q.1),
              (ν (E_idx p ∩ E_idx q)).toReal
          = ∑ p : Fin K × Fin m, ∑ r₂ : Fin m, (ν (E_idx p ∩ E_idx (p.1, r₂))).toReal := by
            apply Finset.sum_congr rfl; intro p _
            refine Finset.sum_bij (fun q _ => q.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro q₁ h1 q₂ h2 heq
              have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
              exact Prod.ext (e1.symm.trans e2) heq
            · intro r₂ _; exact ⟨(p.1, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
            · intro q hq; have e := (Finset.mem_filter.mp hq).2
              rw [show q = (p.1, q.2) from Prod.ext e.symm rfl]
        _ ≤ ∑ _p : Fin K × Fin m, (2 * 2 ^ s * β ^ (-s) * S_p) :=
            Finset.sum_le_sum (fun p _ => hrow_r p.1 p.2)
        _ = ((Finset.univ : Finset (Fin K × Fin m)).card : ℝ) * (2 * 2 ^ s * β ^ (-s) * S_p) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((j : ℝ) * β) * (2 * 2 ^ s * β ^ (-s) * S_p) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 2 * 2 ^ s * S_p * ((j : ℝ) / D) := by
            have hD_eq : D = β ^ (s - 1) := rfl
            rw [hD_eq, div_eq_mul_inv (j : ℝ), ← Real.rpow_neg hβ0.le, show -(s - 1) = 1 - s by ring,
              Real.rpow_sub hβ0, Real.rpow_one, Real.rpow_neg hβ0.le]
            have : β ^ s ≠ 0 := (Real.rpow_pos_of_pos hβ0 s).ne'
            field_simp
    exact sum_mono_pair hdiff_le hsame_le
  -- Combine `hdecouple` + `hM2_uncond`:
  have hM2_le : ∑ p : Fin K × Fin m, ∑ q : Fin K × Fin m, (ν (E_idx p ∩ E_idx q ∩ E_br)).toReal ≤
      C_var * β ^ (-s) * (j : ℝ) ^ (-s) * (((j : ℝ) / D) ^ 2 + ((j : ℝ) / D)) := by
    have h1 : ∑ p : Fin K × Fin m, ∑ q : Fin K × Fin m, (ν (E_idx p ∩ E_idx q ∩ E_br)).toReal ≤
        ((j : ℝ) * β / 2) ^ (-s) * ∑ p : Fin K × Fin m, ∑ q : Fin K × Fin m, (ν (E_idx p ∩ E_idx q)).toReal := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro p _
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro q _; exact hdecouple p q
    have hpow : ((j : ℝ) * β / 2) ^ (-s) = 2 ^ s * β ^ (-s) * (j : ℝ) ^ (-s) := by
      rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
        Real.mul_rpow hj0.le hβ0.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]; ring
    rw [hpow] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hM2_uncond (by positivity))
    refine h2.trans ?_
    have hC1 : (1 : ℝ) ≤ 1 + 2 * 2 ^ s * S_p := by linarith [show 0 < 2 * 2 ^ s * S_p by positivity]
    have hC2 : 2 * 2 ^ s * S_p ≤ 1 + 2 * 2 ^ s * S_p := by linarith
    have hnn1 : 0 ≤ ((j : ℝ) / D) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ (j : ℝ) / D := by dsimp only [D]; positivity
    have hle : ((j : ℝ) / D) ^ 2 + 2 * 2 ^ s * S_p * ((j : ℝ) / D) ≤
        (1 + 2 * 2 ^ s * S_p) * (((j : ℝ) / D) ^ 2 + ((j : ℝ) / D)) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 ^ s * β ^ (-s) * (j : ℝ) ^ (-s))
    dsimp only [C_var]; linarith only [h2, h3]
  -- Step C: Cauchy-Schwarz (Paley-Zygmund) `M₁^2 ≤ (ν (E_br ∩ E_pos)).toReal * M₂`!
  have hCS : (∑ p : Fin K × Fin m, (ν (E_idx p ∩ E_br)).toReal) ^ 2 ≤
      (ν (E_br ∩ E_pos)).toReal *
        ∑ p : Fin K × Fin m, ∑ q : Fin K × Fin m, (ν (E_idx p ∩ E_idx q ∩ E_br)).toReal := by
    have hraw := finset_indicator_cauchy_schwarz ν (fun p : Fin K × Fin m => E_idx p ∩ E_br)
      (fun p => (hEidx_m p).inter hEbr_m)
    have hun : (⋃ p : Fin K × Fin m, E_idx p ∩ E_br) = E_br ∩ E_pos := by
      ext ξ; simp only [Set.mem_iUnion, Set.mem_inter_iff, E_pos]; tauto
    have hinter : ∀ p q : Fin K × Fin m, (E_idx p ∩ E_br) ∩ (E_idx q ∩ E_br) = E_idx p ∩ E_idx q ∩ E_br := by
      intro p q; ext ξ; simp only [Set.mem_inter_iff]; tauto
    rw [hun] at hraw
    simp_rw [hinter] at hraw
    exact hraw
  -- Deduce lower bound on `(ν (E_br ∩ E_pos)).toReal`, hence on `(ν (E_br ∩ E_F)).toReal`!
  have hmono_F : (ν (E_br ∩ E_pos)).toReal ≤
      (ν {ξ | (fun i : Fin d => x i + (Nproc (i, true) ((j : ℝ) * β) ξ : ℤ) -
        (Nproc (i, false) ((j : ℝ) * β) ξ : ℤ)) = y ∧
        (j, fun u : ℚ => fun i : Fin d => x i +
          (Nproc (i, true) (min (j : ℝ) (max 0 (u : ℝ)) * β) ξ : ℤ) -
          (Nproc (i, false) (min (j : ℝ) (max 0 (u : ℝ)) * β) ξ : ℤ)) ∈
          forbiddenEvent d}).toReal :=
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top ν _) (measure_mono hEpos_sub)
  set xR : ℝ := (j : ℝ) / D
  have hxR_pos : 0 < xR := by dsimp only [xR, D]; positivity
  have hM1_nn : 0 ≤ (c₀ ^ 2 / 16) * β ^ (-s) * (j : ℝ) ^ (-s) * xR := by positivity
  have hM1_sq : ((c₀ ^ 2 / 16) * β ^ (-s) * (j : ℝ) ^ (-s) * xR) ^ 2 ≤
      (ν (E_br ∩ E_pos)).toReal * (C_var * β ^ (-s) * (j : ℝ) ^ (-s) * (xR ^ 2 + xR)) := by
    have h1 := pow_le_pow_left₀ hM1_nn hM1_lo 2
    have h2 := mul_le_mul_of_nonneg_left hM2_le (ENNReal.toReal_nonneg : 0 ≤ (ν (E_br ∩ E_pos)).toReal)
    exact h1.trans (hCS.trans h2)
  have hdenom_pos : 0 < C_var * β ^ (-s) * (j : ℝ) ^ (-s) * (xR ^ 2 + xR) := by positivity
  have hratio : min 1 xR ≤ 2 * (xR ^ 2 / (xR ^ 2 + xR)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < xR ^ 2 + xR)]
    rcases le_total 1 xR with h1 | h1
    · rw [min_eq_left h1]; nlinarith
    · rw [min_eq_right h1]; nlinarith
  have hfinal : c_PZ * β ^ (-s) * (j : ℝ) ^ (-s) * min 1 xR ≤ (ν (E_br ∩ E_pos)).toReal := by
    have hdiv := (div_le_iff₀ hdenom_pos).mpr hM1_sq
    refine le_trans ?_ hdiv
    have hsimp : ((c₀ ^ 2 / 16) * β ^ (-s) * (j : ℝ) ^ (-s) * xR) ^ 2 /
        (C_var * β ^ (-s) * (j : ℝ) ^ (-s) * (xR ^ 2 + xR)) =
        (c₀ ^ 2 / 16) ^ 2 / C_var * β ^ (-s) * (j : ℝ) ^ (-s) * (xR ^ 2 / (xR ^ 2 + xR)) := by
      have hne1 : β ^ (-s) ≠ 0 := (Real.rpow_pos_of_pos hβ0 _).ne'
      have hne2 : (j : ℝ) ^ (-s) ≠ 0 := (Real.rpow_pos_of_pos hj0 _).ne'
      have hne3 : C_var ≠ 0 := hCvar.ne'
      have hne4 : xR ^ 2 + xR ≠ 0 := by positivity
      field_simp
    rw [hsimp]
    calc c_PZ * β ^ (-s) * (j : ℝ) ^ (-s) * min 1 xR
        ≤ c_PZ * β ^ (-s) * (j : ℝ) ^ (-s) * (2 * (xR ^ 2 / (xR ^ 2 + xR))) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (c₀ ^ 2 / 16) ^ 2 / C_var * β ^ (-s) * (j : ℝ) ^ (-s) * (xR ^ 2 / (xR ^ 2 + xR)) := by
          have h2C : c_PZ * 2 = (c₀ ^ 2 / 16) ^ 2 / C_var := by
            dsimp only [c_PZ]; have : C_var ≠ 0 := hCvar.ne'; field_simp
          calc c_PZ * β ^ (-s) * (j : ℝ) ^ (-s) * (2 * (xR ^ 2 / (xR ^ 2 + xR)))
              = (c_PZ * 2) * β ^ (-s) * (j : ℝ) ^ (-s) * (xR ^ 2 / (xR ^ 2 + xR)) := by ring
            _ = _ := by rw [h2C]
  exact hfinal.trans hmono_F

/-! ## Section 5: Optimal Window Lower Bound (`J ≤ D`) & Far-Distance Failure (`a * β^(d/4) ≤ R`) -/

/-- Optimal lower bound `c * err ≤ H F / G x y` for `J ≤ D`, and far-distance lower bound
`c ≤ H F / G x y` for `a * β^(d/4) ≤ R`! -/
theorem forbidden_lower_bounds {d : ℕ} (hd3 : 3 ≤ d) {a : ℝ} (ha : 0 < a) :
    ∃ b₀ c_lo : ℝ, 1 < b₀ ∧ 0 < c_lo ∧
      ∀ {β : ℝ}, b₀ ≤ β →
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
        (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ),
        (∀ dir t, Measurable (Nproc dir t)) →
        (∀ dir ξ, Nproc dir 0 ξ = 0) →
        (∀ dir ξ, Monotone (fun t => Nproc dir t ξ)) →
        (∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a_t b_t : Fin n → ℝ) (k : Fin n → ℕ),
          (∀ i, 0 ≤ a_t i ∧ a_t i < b_t i) →
          (∀ i j, i ≠ j → e i = e j → b_t i ≤ a_t j ∨ b_t j ≤ a_t i) →
          (ν {ξ | ∀ i, Nproc (e i) (b_t i) ξ - Nproc (e i) (a_t i) ξ = k i}).toReal =
            ∏ i, Real.exp (-(b_t i - a_t i)) * (b_t i - a_t i) ^ k i / (Nat.factorial (k i) : ℝ)) →
        ∀ x y : Fin d → ℤ,
          let s : ℝ := (d : ℝ) / 2
          let D : ℝ := β ^ (s - 1)
          let R2 : ℝ := ∑ i : Fin d, ((x i : ℝ) - y i) ^ 2
          let J : ℝ := 1 + R2 / β
          let u : ℝ := J / D
          let err : ℝ := if s < 2 then u ^ (s - 1) else if s = 2 then u * (1 - Real.log u) else u
          let Gxy : ℝ := ∑' i : ℕ, (ν {ξ | (fun k : Fin d => x k +
            (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
            (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y}).toReal
          let HF : ℝ := ∑' i : ℕ, (ν {ξ | (fun k : Fin d => x k +
            (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
            (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y ∧
            (i + 1, fun q : ℚ => fun k : Fin d => x k +
              (Nproc (k, true) (min ((i + 1 : ℕ) : ℝ) (max 0 (q : ℝ)) * β) ξ : ℤ) -
              (Nproc (k, false) (min ((i + 1 : ℕ) : ℝ) (max 0 (q : ℝ)) * β) ξ : ℤ)) ∈
              forbiddenEvent d}).toReal
          0 < Gxy ∧
          (J ≤ D → c_lo * err ≤ HF / Gxy) ∧
          (a * β ^ ((d : ℝ) / 4) ≤ Real.sqrt R2 → c_lo ≤ HF / Gxy) := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  let s : ℝ := (d : ℝ) / 2
  have hs1 : 1 < s := by dsimp only [s]; linarith
  obtain ⟨b₁, c_G, C_G, hb1, hcG, hCG, hGreen⟩ := green_two_sided_bounds hd3
  obtain ⟨b₂, c_PZ, hb2, hcPZ, hPZ⟩ := refM_forbidden_lap_lower hd3
  obtain ⟨c_col, _, hc_col, _, hCol⟩ :=
    Conjectures.EdgePublic.TothSpatialWeightAndCollisions s (2 * s) hs1 (by positivity) (by linarith)
  let b₀ : ℝ := max b₁ b₂
  have hb0 : 1 < b₀ := lt_of_lt_of_le hb1 (le_max_left _ _)
  let c_win : ℝ := c_PZ * c_col / C_G
  let c_far : ℝ := c_PZ * min 1 (4 * a ^ 2) * 3 * (8 : ℝ) ^ (-s) / C_G
  let c_lo : ℝ := min c_win c_far
  have hc_win : 0 < c_win := by dsimp only [c_win]; positivity
  have hc_far : 0 < c_far := by dsimp only [c_far]; positivity
  have hclo : 0 < c_lo := lt_min hc_win hc_far
  refine ⟨b₀, c_lo, hb0, hclo, ?_⟩
  intro β hβ Ξ _ ν _ Nproc hNm hN0 hMono hNlaw x y _s D R2 J u err Gxy HF
  have hβ1 : b₁ ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : b₂ ≤ β := (le_max_right _ _).trans hβ
  have hβ_ge1 : 1 ≤ β := hb0.le.trans hβ
  have hβ0 : 0 < β := by linarith
  have hR2_eq : R2 = TothGreen.radius (y - x) ^ 2 := by
    rw [TothGreen.r_sq]; dsimp only [R2]
    apply Finset.sum_congr rfl; intro i _; simp only [Pi.sub_apply, Int.cast_sub]; ring
  have hJ_eq : J = 1 + TothGreen.radius (y - x) ^ 2 / β := by dsimp only [J]; rw [hR2_eq]
  have hJ1 : 1 ≤ J := by
    rw [hJ_eq]
    have hnn : 0 ≤ TothGreen.radius (y - x) ^ 2 / β := by positivity
    linarith
  have hJ0 : 0 < J := by linarith
  have hG_eq : Gxy = ∑' i : ℕ, TothGreen.kernel (((i : ℝ) + 1) * β) (y - x) := by
    dsimp only [Gxy]; apply tsum_congr; intro i
    have hset : {ξ | (fun k : Fin d => x k + (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
        (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y} =
        {ξ | rwInc Nproc 0 (((i : ℝ) + 1) * β) ξ = y - x} := by
      ext ξ; simp only [Set.mem_ofPred_eq, rwInc_zero_eq_sub Nproc hN0]
      constructor <;> intro h <;> funext k <;> [have := congrFun h k; have := congrFun h k] <;>
        simp only [Pi.add_apply, Pi.sub_apply] at * <;> omega
    rw [hset, rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw le_rfl (by positivity) (y - x), sub_zero]
  obtain ⟨hG_pos, _, hG_hi⟩ := hGreen hβ1 (y - x)
  rw [← hG_eq] at hG_pos hG_hi
  rw [← hJ_eq] at hG_hi
  have hG_sum : Summable (fun i : ℕ => (ν {ξ | (fun k : Fin d => x k +
      (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
      (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y}).toReal) := by
    have hsum_k : Summable (fun i : ℕ => TothGreen.kernel (((i : ℝ) + 1) * β) (y - x)) := by
      have hp : Summable (fun i : ℕ => ((i : ℝ) + 1) ^ (-s) * β ^ (-s)) :=
        (TothGreen.powers (by linarith : -s < -1)).mul_right _
      refine hp.of_nonneg_of_le (fun i => TothGreen.kernel_nn (by positivity) _) (fun i => ?_)
      have h1 := TothGreen.kernel_le (TothGreen.mesh_lower hβ_ge1 i) (y - x)
      rw [Real.mul_rpow (by positivity) hβ0.le] at h1
      simpa [s, neg_div] using h1
    refine hsum_k.congr (fun i => ?_)
    have hset : {ξ | (fun k : Fin d => x k + (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
        (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y} =
        {ξ | rwInc Nproc 0 (((i : ℝ) + 1) * β) ξ = y - x} := by
      ext ξ; simp only [Set.mem_ofPred_eq, rwInc_zero_eq_sub Nproc hN0]
      constructor <;> intro h <;> funext k <;> [have := congrFun h k; have := congrFun h k] <;>
        simp only [Pi.add_apply, Pi.sub_apply] at * <;> omega
    rw [hset, rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw le_rfl (by positivity) (y - x), sub_zero]
  have hHF_sum : Summable (fun i : ℕ => (ν {ξ | (fun k : Fin d => x k +
      (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
      (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y ∧
      (i + 1, fun q : ℚ => fun k : Fin d => x k +
        (Nproc (k, true) (min ((i + 1 : ℕ) : ℝ) (max 0 (q : ℝ)) * β) ξ : ℤ) -
        (Nproc (k, false) (min ((i + 1 : ℕ) : ℝ) (max 0 (q : ℝ)) * β) ξ : ℤ)) ∈
        forbiddenEvent d}).toReal) :=
    hG_sum.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) (fun i =>
      ENNReal.toReal_mono (MeasureTheory.measure_ne_top ν _) (measure_mono (fun _ h => h.1)))
  -- Helper: lower bound `HF` by summing `c_PZ * β^(-s) * j^(-s) * min 1 (j / D)` over any Finset `S ⊆ [⌈4J⌉, ∞)`:
  have hHF_fin_lo : ∀ S : Finset ℕ, (∀ j ∈ S, Nat.ceil (4 * J) ≤ j) →
      c_PZ * β ^ (-s) * ∑ j ∈ S, (j : ℝ) ^ (-s) * min 1 ((j : ℝ) / D) ≤ HF := by
    intro S hS
    let S' : Finset ℕ := S.image (fun j => j - 1)
    have hge1 : ∀ j ∈ S, 1 ≤ j := by
      intro j hj
      have h1 : 4 * J ≤ (j : ℝ) := (Nat.le_ceil (4 * J)).trans (by exact_mod_cast hS j hj)
      have h2 : (1 : ℝ) ≤ (j : ℝ) := by linarith
      exact_mod_cast h2
    have hle := hHF_sum.sum_le_tsum S' (fun _ _ => ENNReal.toReal_nonneg)
    refine le_trans ?_ hle
    rw [Finset.sum_image (fun a ha b hb hab => by have := hge1 a ha; have := hge1 b hb; omega), Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    have hj1 := hge1 j hj
    have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by rw [Nat.cast_sub hj1]; push_cast; ring
    have hnat : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    have hpz := hPZ hβ2 Ξ ν Nproc hNm hN0 hMono hNlaw x y j (by rw [← hJ_eq]; exact hS j hj)
    simp only [hcast, hnat]
    linarith only [hpz]
  refine ⟨hG_pos, ?_, ?_⟩
  · -- Part 3: Window lower bound `J ≤ D → c_lo * err ≤ HF / Gxy`!
    intro hJD
    have hcol_lo := (hCol D J hJ1 hJD).2
    have hHF_lo : c_PZ * c_col * β ^ (-s) * J ^ (1 - s) * err ≤ HF := by
      have h1 := hHF_fin_lo (Finset.Icc (Nat.ceil (4 * J)) (Nat.floor (8 * D)))
        (fun j hj => (Finset.mem_Icc.mp hj).1)
      have h2 := mul_le_mul_of_nonneg_left hcol_lo (by positivity : 0 ≤ c_PZ * β ^ (-s))
      dsimp only [err, u] at h2 ⊢
      linarith only [h1, h2]
    rw [le_div_iff₀ hG_pos]
    calc c_lo * err * Gxy
        ≤ c_win * err * (C_G * β ^ (-s) * J ^ (1 - s)) := by
            have herr_nn : 0 ≤ err := by
              have hu0 : 0 < u := by dsimp only [u, D]; positivity
              have hu1 : u ≤ 1 := (div_le_one (by dsimp only [D]; positivity)).mpr hJD
              dsimp only [err]; split_ifs
              · positivity
              · have : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
                have : 0 ≤ 1 - Real.log u := by linarith
                positivity
              · positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_right (min_le_left _ _) herr_nn) hG_hi
              hG_pos.le (by positivity)
      _ = c_PZ * c_col * β ^ (-s) * J ^ (1 - s) * err := by
            dsimp only [c_win]; have : C_G ≠ 0 := hCG.ne'; field_simp
      _ ≤ HF := hHF_lo
  · -- Part 4: Far-distance lower bound `a * β^(d/4) ≤ √R2 → c_lo ≤ HF / Gxy`!
    intro hfar
    have hJ_ge_a2D : a ^ 2 * D ≤ J := by
      have hsq : (a * β ^ ((d : ℝ) / 4)) ^ 2 ≤ R2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hfar 2
        rwa [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at h1
      have hβ_pow : (β ^ ((d : ℝ) / 4)) ^ 2 = β ^ s := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hβ0.le]; congr 1; dsimp only [s]; push_cast; ring
      rw [mul_pow, hβ_pow] at hsq
      have hdiv : a ^ 2 * β ^ s / β ≤ R2 / β := div_le_div_of_nonneg_right hsq hβ0.le
      have hD_eq : β ^ s / β = D := by
        dsimp only [D]; rw [Real.rpow_sub hβ0, Real.rpow_one]
      dsimp only [J]; rw [mul_div_assoc, hD_eq] at hdiv; linarith
    let lo : ℕ := Nat.ceil (4 * J)
    let hi : ℕ := Nat.floor (8 * J)
    have hlo_le : (lo : ℝ) < 4 * J + 1 := Nat.ceil_lt_add_one (by positivity)
    have hhi_ge : 8 * J - 1 < (hi : ℝ) := Nat.sub_one_lt_floor (8 * J)
    have hhi_le : (hi : ℝ) ≤ 8 * J := Nat.floor_le (by positivity)
    have hcard_ge : 3 * J ≤ ((Finset.Icc lo hi).card : ℝ) := by
      have hlo_le_hi : lo ≤ hi := by
        have : (lo : ℝ) ≤ (hi : ℝ) := by linarith
        exact_mod_cast this
      rw [Nat.card_Icc]
      have heq : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
        rw [Nat.cast_sub (by omega : lo ≤ hi + 1)]; push_cast; ring
      linarith
    have hterm_lo : ∀ j ∈ Finset.Icc lo hi,
        (8 : ℝ) ^ (-s) * J ^ (-s) * min 1 (4 * a ^ 2) ≤ (j : ℝ) ^ (-s) * min 1 ((j : ℝ) / D) := by
      intro j hj
      have hj_ge4J : 4 * J ≤ (j : ℝ) := (Nat.le_ceil (4 * J)).trans (by exact_mod_cast (Finset.mem_Icc.mp hj).1)
      have hj_le8J : (j : ℝ) ≤ 8 * J := (by exact_mod_cast (Finset.mem_Icc.mp hj).2 : (j : ℝ) ≤ (hi : ℝ)).trans hhi_le
      have h1 : (8 : ℝ) ^ (-s) * J ^ (-s) ≤ (j : ℝ) ^ (-s) := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hJ0.le]
        exact Real.rpow_le_rpow_of_nonpos (by linarith) hj_le8J (by linarith)
      have h2 : min 1 (4 * a ^ 2) ≤ min 1 ((j : ℝ) / D) := by
        apply min_le_min_left 1
        rw [le_div_iff₀ (by dsimp only [D]; positivity)]
        nlinarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hsum_lo : 3 * (8 : ℝ) ^ (-s) * min 1 (4 * a ^ 2) * J ^ (1 - s) ≤
        ∑ j ∈ Finset.Icc lo hi, (j : ℝ) ^ (-s) * min 1 ((j : ℝ) / D) := by
      calc 3 * (8 : ℝ) ^ (-s) * min 1 (4 * a ^ 2) * J ^ (1 - s)
          = ((8 : ℝ) ^ (-s) * J ^ (-s) * min 1 (4 * a ^ 2)) * (3 * J) := by
              rw [show (1 : ℝ) - s = -s + 1 by ring, Real.rpow_add hJ0, Real.rpow_one]; ring
        _ ≤ ((8 : ℝ) ^ (-s) * J ^ (-s) * min 1 (4 * a ^ 2)) * ((Finset.Icc lo hi).card : ℝ) :=
              mul_le_mul_of_nonneg_left hcard_ge (by positivity)
        _ = ∑ _j ∈ Finset.Icc lo hi, ((8 : ℝ) ^ (-s) * J ^ (-s) * min 1 (4 * a ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ Finset.Icc lo hi, (j : ℝ) ^ (-s) * min 1 ((j : ℝ) / D) := Finset.sum_le_sum hterm_lo
    have hHF_lo : c_PZ * min 1 (4 * a ^ 2) * 3 * (8 : ℝ) ^ (-s) * β ^ (-s) * J ^ (1 - s) ≤ HF := by
      have h1 := hHF_fin_lo (Finset.Icc lo hi) (fun j hj => (Finset.mem_Icc.mp hj).1)
      have h2 := mul_le_mul_of_nonneg_left hsum_lo (by positivity : 0 ≤ c_PZ * β ^ (-s))
      linarith only [h1, h2]
    rw [le_div_iff₀ hG_pos]
    calc c_lo * Gxy
        ≤ c_far * (C_G * β ^ (-s) * J ^ (1 - s)) :=
            mul_le_mul (min_le_right _ _) hG_hi hG_pos.le (by positivity)
      _ = c_PZ * min 1 (4 * a ^ 2) * 3 * (8 : ℝ) ^ (-s) * β ^ (-s) * J ^ (1 - s) := by
            dsimp only [c_far]; have : C_G ≠ 0 := hCG.ne'; field_simp
      _ ≤ HF := hHF_lo

end
end TothOCW
