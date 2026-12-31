import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.GoodPathLoss
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LayeredNetwork

noncomputable section

namespace TothOCW

open scoped BigOperators Classical
open Finset MeasureTheory

abbrev GridDir (d : ℕ) := Fin d × Bool

/-- For `Q` disjoint Poisson increments with rates summing to `Λ`, the probability that
their sum is `≥ 2` is at most `Λ ^ 2`. -/
lemma rw_poisson_sum_ge_two_le {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : GridDir d → ℝ → Ξ → ℕ)
    (hMeas : ∀ e t, Measurable (N e t))
    (hPois : ∀ (n : ℕ) (e : Fin n → GridDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (Q : ℕ) (eQ : Fin Q → GridDir d) (aQ bQ : Fin Q → ℝ)
    (hab : ∀ q, 0 ≤ aQ q ∧ aQ q < bQ q)
    (hdisj : ∀ q₁ q₂, q₁ ≠ q₂ → eQ q₁ = eQ q₂ → bQ q₁ ≤ aQ q₂ ∨ bQ q₂ ≤ aQ q₁) :
    (ν {ξ | 2 ≤ ∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)}).toReal ≤
      (∑ q : Fin Q, (bQ q - aQ q)) ^ 2 := by
  set Λ : ℝ := ∑ q : Fin Q, (bQ q - aQ q)
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun q _ => by linarith [(hab q).2]
  let S0 : Set Ξ := {ξ | ∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = 0}
  let S1 : Fin Q → Set Ξ := fun q0 =>
    {ξ | ∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = if q = q0 then 1 else 0}
  let S2 : Set Ξ := {ξ | 2 ≤ ∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)}
  have hm_cell : ∀ k : Fin Q → ℕ, MeasurableSet {ξ | ∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = k q} :=
    fun k => by
      have hrew : {ξ | ∀ q : Fin Q, N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = k q} =
          ⋂ q : Fin Q, {ξ | N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ = k q} := by ext ξ; simp
      rw [hrew]; exact MeasurableSet.iInter fun q =>
        ((hMeas (eQ q) (bQ q)).sub (hMeas (eQ q) (aQ q))) (MeasurableSet.singleton _)
  have hP0 : (ν S0).toReal = Real.exp (-Λ) := by
    have h := hPois Q eQ aQ bQ (fun _ => 0) hab hdisj
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      ← Real.exp_sum, Finset.sum_neg_distrib] at h
    exact h
  have hP1 : ∀ q0 : Fin Q, (ν (S1 q0)).toReal = (bQ q0 - aQ q0) * Real.exp (-Λ) := fun q0 => by
    have h := hPois Q eQ aQ bQ (fun q => if q = q0 then 1 else 0) hab hdisj
    rw [h]
    have hfac : ∀ q : Fin Q,
        Real.exp (-(bQ q - aQ q)) * (bQ q - aQ q) ^ (if q = q0 then 1 else 0) /
          (Nat.factorial (if q = q0 then 1 else 0) : ℝ) =
        Real.exp (-(bQ q - aQ q)) * (if q = q0 then (bQ q - aQ q) else 1) := fun q => by
      split_ifs <;> simp
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hdisj1 : Set.PairwiseDisjoint (Finset.univ : Finset (Fin Q)) S1 := by
    intro q1 _ q2 _ hne; rw [Function.onFun, Set.disjoint_left]
    intro ξ h1 h2
    have e1 := h1 q1; have e2 := h2 q1
    simp only [↓reduceIte, eq_false hne] at e1 e2; omega
  have hdisj01 : Disjoint S0 (⋃ q0 ∈ (Finset.univ : Finset (Fin Q)), S1 q0) := by
    rw [Set.disjoint_left]; intro ξ h0 h1
    rcases Set.mem_iUnion₂.mp h1 with ⟨q0, _, hq0⟩
    have e0 := h0 q0; have e1 := hq0 q0; simp only [↓reduceIte] at e1; omega
  have hdisj_all : Disjoint (S0 ∪ ⋃ q0 ∈ (Finset.univ : Finset (Fin Q)), S1 q0) S2 := by
    rw [Set.disjoint_left]; intro ξ h01 h2
    change 2 ≤ ∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ) at h2
    rcases h01 with h0 | h1
    · have hsum : (∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)) = 0 :=
        Finset.sum_eq_zero fun q _ => h0 q
      omega
    · rcases Set.mem_iUnion₂.mp h1 with ⟨q0, _, hq0⟩
      have hsum : (∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)) = 1 := by
        rw [Finset.sum_congr rfl fun q _ => hq0 q]; simp
      omega
  have hmU1 : MeasurableSet (⋃ q0 ∈ (Finset.univ : Finset (Fin Q)), S1 q0) :=
    MeasurableSet.biUnion (Finset.countable_toSet (Finset.univ : Finset (Fin Q))) fun q0 _ => hm_cell _
  have hmS2 : MeasurableSet S2 := by
    have hm : Measurable (fun ξ => ∑ q : Fin Q, (N (eQ q) (bQ q) ξ - N (eQ q) (aQ q) ξ)) :=
      Finset.measurable_sum _ fun q _ => (hMeas (eQ q) (bQ q)).sub (hMeas (eQ q) (aQ q))
    exact measurableSet_le measurable_const hm
  have hle1 : (ν S0).toReal + (∑ q0 : Fin Q, (ν (S1 q0)).toReal) + (ν S2).toReal ≤ 1 := by
    have hmu : ν ((S0 ∪ ⋃ q0 ∈ (Finset.univ : Finset (Fin Q)), S1 q0) ∪ S2) =
        ν S0 + (∑ q0 : Fin Q, ν (S1 q0)) + ν S2 := by
      rw [measure_union hdisj_all hmS2, measure_union hdisj01 hmU1,
        measure_biUnion_finset hdisj1 fun q0 _ => hm_cell _]
    have hle : ν ((S0 ∪ ⋃ q0 ∈ (Finset.univ : Finset (Fin Q)), S1 q0) ∪ S2) ≤ 1 := by
      rw [← measure_univ (μ := ν)]; exact measure_mono (Set.subset_univ _)
    rw [hmu] at hle
    have htr := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rw [ENNReal.toReal_one, ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _⟩)
      (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _),
      ENNReal.toReal_sum fun _ _ => measure_ne_top _ _] at htr
    exact htr
  rw [hP0, Finset.sum_congr rfl fun q0 _ => hP1 q0, ← Finset.sum_mul] at hle1
  have hS2_le : (ν S2).toReal ≤ 1 - (1 + Λ) * Real.exp (-Λ) := by linarith
  have hexp_ge : 1 - Λ ^ 2 ≤ (1 + Λ) * Real.exp (-Λ) := by
    have h1 := Real.add_one_le_exp (-Λ)
    have h2 : (1 + Λ) * (1 - Λ) = 1 - Λ ^ 2 := by ring
    nlinarith only [h1, h2, hΛ_nn, Real.exp_pos (-Λ)]
  linarith


def gridTime (β : ℝ) (N a r : ℕ) : ℝ := (a : ℝ) * β + (r : ℝ) * (β / N)

def gridCounts {d N j : ℕ} {Ξ : Type} (Nproc : GridDir d → ℝ → Ξ → ℕ)
    (β : ℝ) (ξ : Ξ) (i : Fin j × Fin N) : GridDir d → ℕ :=
  dirCnt Nproc (gridTime β N i.1.val i.2.val) (gridTime β N i.1.val (i.2.val + 1)) ξ

lemma gridTime_diff (β : ℝ) (N a r : ℕ) :
    gridTime β N a (r + 1) - gridTime β N a r = β / N := by
  unfold gridTime
  push_cast
  ring

lemma gridTime_end (β : ℝ) {N : ℕ} (hN : 0 < N) (a : ℕ) :
    gridTime β N a N = ((a + 1 : ℕ) : ℝ) * β := by
  unfold gridTime
  rw [mul_div_cancel₀ β (Nat.cast_ne_zero.mpr hN.ne')]
  push_cast
  ring

lemma gridTime_step {β : ℝ} (hb : 0 < β) {N : ℕ} (hN : 0 < N) (a r : ℕ) :
    0 ≤ gridTime β N a r ∧ gridTime β N a r < gridTime β N a (r+1) := by
  constructor
  · unfold gridTime
    positivity
  · rw [← sub_pos, gridTime_diff]
    positivity

lemma gridTime_bound {β : ℝ} (hb : 0 < β) {N : ℕ} (hN : 0 < N) (a : ℕ)
    {r : ℕ} (hr : r ≤ N) : gridTime β N a r ≤ ((a+1 : ℕ) : ℝ) * β := by
  rw [← gridTime_end β hN]
  unfold gridTime
  gcongr

lemma gridTime_disjoint {j N : ℕ} {β : ℝ} (hb : 0 < β) (hN : 0 < N)
    (i k : Fin j × Fin N) (hne : i ≠ k) :
    gridTime β N i.1.val (i.2.val+1) ≤ gridTime β N k.1.val k.2.val ∨
    gridTime β N k.1.val (k.2.val+1) ≤ gridTime β N i.1.val i.2.val := by
  have aux (u v : Fin j × Fin N) (h : u.1.val < v.1.val) :
      gridTime β N u.1.val (u.2.val+1) ≤ gridTime β N v.1.val v.2.val := by
    refine (gridTime_bound hb hN _ u.2.isLt).trans ?_
    unfold gridTime
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hb.le).trans (le_add_of_nonneg_right (by positivity))
  rcases lt_trichotomy i.1.val k.1.val with h | h | h
  · exact Or.inl (aux _ _ h)
  · have h' : i.2.val ≠ k.2.val := fun he => hne (Prod.ext (Fin.ext h) (Fin.ext he))
    rw [h]
    rcases lt_or_gt_of_ne h' with hlt | hgt
    · left
      unfold gridTime
      gcongr <;> omega
    · right
      unfold gridTime
      gcongr <;> omega
  · exact Or.inr (aux _ _ h)

def GridSimple {d : ℕ} {Ξ : Type} (Nproc : GridDir d → ℝ → Ξ → ℕ)
    (β : ℝ) (N j : ℕ) (ξ : Ξ) : Prop :=
  ∀ i : Fin j × Fin N, jumpsOfCnt (gridCounts Nproc β ξ i) ≤ 1

def gridPatternWeight {d j N : ℕ} (β : ℝ) (k : Fin j × Fin N → GridDir d → ℕ) : ℝ :=
  ∏ i : Fin j × Fin N, ∏ δ : GridDir d, if k i δ = 0 then 1 - pEdge β N else pEdge β N

lemma poisP_one_le_edge {β : ℝ} (hb : 0 < β) {N : ℕ} (hN : 0 < N) {n : ℕ} (hn : n ≤ 1) :
    poisP (β / N) n ≤ if n = 0 then 1 - pEdge β N else pEdge β N := by
  interval_cases n
  · simp [poisP, pEdge, neg_div]
  · simp only [poisP, pEdge, Nat.factorial_one, Nat.cast_one, div_one, pow_one, neg_div,
      Nat.one_ne_zero, ite_false]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (β / N))
      (Real.exp_pos (-(β / N))).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith

section Law
variable {d j N : ℕ} {β : ℝ} {Ξ : Type} [MeasurableSpace Ξ]
  (ν : Measure Ξ) [IsProbabilityMeasure ν] (Nproc : GridDir d → ℝ → Ξ → ℕ)
  (hNlaw : ∀ (n : ℕ) (e : Fin n → GridDir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
    (∀ i, 0 ≤ a i ∧ a i < b i) →
    (∀ i l, i ≠ l → e i = e l → b i ≤ a l ∨ b l ≤ a i) →
    (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
      ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
include hNlaw

lemma grid_pattern_mass (hb : 0 < β) (hN : 0 < N)
    (k : Fin j × Fin N → GridDir d → ℕ) (hk : ∀ i, jumpsOfCnt (k i) ≤ 1) :
    (ν {ξ | gridCounts Nproc β ξ = k}).toReal ≤ gridPatternWeight β k := by
  let e := (Fintype.equivFin (Fin j × Fin N)).symm
  let a := fun i => gridTime β N (e i).1.val (e i).2.val
  let b := fun i => gridTime β N (e i).1.val ((e i).2.val+1)
  have heq : {ξ | gridCounts Nproc β ξ = k} =
      {ξ | ∀ i, dirCnt Nproc (a i) (b i) ξ = k (e i)} := by
    ext ξ
    change gridCounts Nproc β ξ = k ↔ ∀ i, gridCounts Nproc β ξ (e i) = k (e i)
    exact ⟨fun h i => congrFun h _, fun h => funext (e.surjective.forall.mpr h)⟩
  rw [heq, dirCnt_multi_exact Ξ ν Nproc hNlaw a b (fun i => gridTime_step hb hN _ _)
    (fun i l h => gridTime_disjoint hb hN (e i) (e l) (e.injective.ne h))]
  unfold gridPatternWeight
  rw [← Equiv.prod_comp e (fun i => ∏ δ : GridDir d, if k i δ = 0 then 1 - pEdge β N else pEdge β N)]
  have hdiff (i) : b i - a i = β / N := gridTime_diff _ _ _ _
  simp_rw [hdiff]
  refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => poisP_nonneg (by positivity) _) ?_
  intro i _
  apply Finset.prod_le_prod₀ (fun _ _ => poisP_nonneg (by positivity) _)
  intro δ _
  apply poisP_one_le_edge hb hN
  exact (Finset.single_le_sum (f := k (e i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ δ)).trans (hk _)


lemma grid_simple_loss (hNm : ∀ e t, Measurable (Nproc e t)) (hb : 0 < β) (hN : 0 < N) (j : ℕ) :
    (ν {ξ | ¬ GridSimple Nproc β N j ξ}).toReal ≤
      (j : ℝ) * (2 * (d : ℝ) * β) ^ 2 / N := by
  let bad := fun i : Fin j × Fin N => {ξ | 2 ≤ jumpsOfCnt (gridCounts Nproc β ξ i)}
  have hsub : {ξ | ¬ GridSimple Nproc β N j ξ} ⊆ ⋃ i, bad i := by
    intro ξ hξ
    rw [Set.mem_iUnion]
    by_contra h
    apply hξ
    intro i
    exact Nat.le_of_not_gt (fun hi => h ⟨i, hi⟩)
  have hi (i : Fin j × Fin N) : ν.real (bad i) ≤ (2 * (d : ℝ) * (β / N)) ^ 2 := by
    let e := (Fintype.equivFin (GridDir d)).symm
    let a := gridTime β N i.1.val i.2.val
    let b := gridTime β N i.1.val (i.2.val + 1)
    have heq : bad i = {ξ | 2 ≤ ∑ t, (Nproc (e t) b ξ - Nproc (e t) a ξ)} := by
      ext ξ
      change (2 ≤ ∑ δ : GridDir d, (Nproc δ b ξ - Nproc δ a ξ)) ↔ _
      rw [← Equiv.sum_comp e (fun δ => Nproc δ b ξ - Nproc δ a ξ)]
      rfl
    rw [heq]
    have h := rw_poisson_sum_ge_two_le ν Nproc hNm hNlaw _ e (fun _ => a) (fun _ => b)
      (fun _ => gridTime_step hb hN _ _) (fun _ _ h h' => (h (e.injective h')).elim)
    have hdif : b - a = β / N := gridTime_diff _ _ _ _
    simpa only [Measure.real,hdif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      GridDir, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
      mul_comm (d : ℝ) 2] using h
  refine (measureReal_mono (μ := ν) hsub).trans
    ((measureReal_iUnion_fintype_le bad).trans ((Finset.sum_le_sum fun i _ => hi i).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

end Law

lemma jumpsOfCnt_unique {d : ℕ} {k l : GridDir d → ℕ} (hk : jumpsOfCnt k ≤ 1)
    (hl : jumpsOfCnt l ≤ 1) (he : incOfCnt k = incOfCnt l) : k = l := by
  have pair (v : GridDir d → ℕ) (hv : jumpsOfCnt v ≤ 1) (i : Fin d) :
      v (i,true) + v (i,false) ≤ 1 := by
    have h := Finset.sum_le_univ_sum_of_nonneg (s := {(i,true), (i,false)}) (f := v)
      (fun _ => Nat.zero_le _)
    simpa using h.trans hv
  funext δ
  obtain ⟨i, b⟩ := δ
  have h := congrFun he i
  dsimp only [incOfCnt] at h
  have := pair k hk i
  have := pair l hl i
  cases b <;> omega

lemma grid_sum_jumps {d : ℕ} {Ξ : Type} (Nproc : GridDir d → ℝ → Ξ → ℕ)
    (hmon : ∀ e ξ, Monotone (fun t => Nproc e t ξ)) {β : ℝ} (hb : 0 < β)
    {N : ℕ} (hN : 0 < N) (j : ℕ) (ξ : Ξ) :
    ∑ i : Fin j × Fin N, jumpsOfCnt (gridCounts Nproc β ξ i) =
      totalJumps Nproc 0 ((j : ℝ) * β) ξ := by
  have tel (m : ℕ) (f : ℕ → ℕ) (hf : Monotone f) :
      (∑ i : Fin m, (f (i.val+1) - f i.val)) = f m - f 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      have h1 := hf (Nat.zero_le m)
      have h2 : f m ≤ f (m + 1) := hf (Nat.le_succ m)
      change f m - f 0 + (f (m + 1) - f m) = f (m + 1) - f 0
      omega
  rw [Fintype.sum_prod_type]
  simp only [gridCounts, jumpsOfCnt, dirCnt, totalJumps]
  have hrow (a : Fin j) :
      (∑ r : Fin N, ∑ δ : GridDir d, (Nproc δ (gridTime β N a.val (r.val + 1)) ξ -
        Nproc δ (gridTime β N a.val r.val) ξ)) =
      ∑ δ : GridDir d, (Nproc δ (((a.val+1 : ℕ) : ℝ) * β) ξ - Nproc δ ((a.val : ℝ) * β) ξ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro δ _
    have h := tel N (fun r => Nproc δ (gridTime β N a.val r) ξ)
      ((hmon δ ξ).comp (by intro a b hab; unfold gridTime; gcongr))
    simpa only [gridTime_end β hN, show gridTime β N a.val 0 = (a.val : ℝ) * β by simp [gridTime]] using h
  simp_rw [hrow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro δ _
  simpa only [Nat.cast_zero, zero_mul] using
    tel j (fun a => Nproc δ ((a : ℝ) * β) ξ) ((hmon δ ξ).comp (by intro a b hab; dsimp only; gcongr))

end TothOCW
end
