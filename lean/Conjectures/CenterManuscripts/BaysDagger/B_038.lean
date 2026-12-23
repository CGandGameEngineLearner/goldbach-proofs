import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_037
import Conjectures.CenterManuscripts.BaysDagger.B_035
import Conjectures.CenterManuscripts.BaysDagger.B_024
import Conjectures.CenterManuscripts.BaysDagger.B_037
import Conjectures.CenterManuscripts.BaysDagger.B_036
import Conjectures.CenterManuscripts.BaysDagger.B_023

section BaysSec_248




 




















































 

 public section

open OnePoint

namespace OnePoint

variable {F : Type*} [Field F]

open scoped Classical in

 
noncomputable def formRoot (a b : F) : OnePoint F :=
  if b = 0 then ∞ else ((-(a / b) : F) : OnePoint F)

set_option maxHeartbeats 800000 in
theorem formRoot_of_eq_zero (a : F) : formRoot a (0 : F) = ∞ := by
  rw [formRoot, ite_eq_left rfl]

set_option maxHeartbeats 800000 in
theorem formRoot_of_ne_zero (a : F) {b : F} (hb : b ≠ 0) :
    formRoot a b = ((-(a / b) : F) : OnePoint F) := by
  rw [formRoot, ite_eq_right hb]

end OnePoint




 
set_option maxHeartbeats 800000 in
theorem min_le_mul_of_inv_le_max {u v D : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hD : 0 < D)
    (h : D⁻¹ ≤ max u v) : min u v ≤ D * (u * v) := by
  have hmm : min u v * max u v = u * v := by
    rcases le_total u v with huv | huv
    · rw [min_eq_left huv, max_eq_right huv]
    · rw [min_eq_right huv, max_eq_left huv, mul_comm]
  have hmin : (0 : ℝ) ≤ min u v := le_min hu hv
  have hstep : min u v * D⁻¹ ≤ min u v * max u v := mul_le_mul_of_nonneg_left h hmin
  rw [hmm] at hstep
  have hmul : min u v * D⁻¹ * D ≤ u * v * D := mul_le_mul_of_nonneg_right hstep hD.le
  calc min u v = min u v * D⁻¹ * D := by field_simp
    _ ≤ u * v * D := hmul
    _ = D * (u * v) := by ring

namespace AbsoluteValue

variable {F : Type*} [Field F] (W : AbsoluteValue F ℝ)

open scoped Classical in

 
noncomputable def formConst (a b : F) : ℝ :=
  if b = 0 then (W a)⁻¹ else (2 + 2 * W (a / b)) / W b

set_option maxHeartbeats 800000 in
theorem formConst_of_eq_zero (a : F) : W.formConst a (0 : F) = (W a)⁻¹ := by
  rw [formConst, ite_eq_left rfl]

set_option maxHeartbeats 800000 in
theorem formConst_of_ne_zero (a : F) {b : F} (hb : b ≠ 0) :
    W.formConst a b = (2 + 2 * W (a / b)) / W b := by
  rw [formConst, ite_eq_right hb]

 
set_option maxHeartbeats 800000 in
theorem formConst_pos {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) : 0 < W.formConst a b := by
  rcases eq_or_ne b 0 with rfl | hb
  · have ha : a ≠ 0 := hab.resolve_right fun h ↦ h rfl
    rw [W.formConst_of_eq_zero]
    exact inv_pos.mpr (W.pos ha)
  · rw [W.formConst_of_ne_zero a hb]
    have : (0 : ℝ) ≤ W (a / b) := W.nonneg _
    exact div_pos (by linarith) (W.pos hb)

 
set_option maxHeartbeats 800000 in
theorem formConst_nonneg (a b : F) : 0 ≤ W.formConst a b := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [W.formConst_of_eq_zero]
    exact inv_nonneg.mpr (W.nonneg a)
  · rw [W.formConst_of_ne_zero a hb]
    exact div_nonneg (by linarith [W.nonneg (a / b)]) (W.nonneg b)


 
set_option maxHeartbeats 800000 in
theorem min_one_sub_mul_max_one_le (t β : F) :
    min 1 (W (β - t)) * max 1 (W β) ≤ (2 + 2 * W t) * W (β - t) := by
  have hT : (0 : ℝ) ≤ W t := W.nonneg t
  have hX : (0 : ℝ) ≤ W (β - t) := W.nonneg _
  have hB : (0 : ℝ) ≤ W β := W.nonneg β
  have hlow : W β ≤ W (β - t) + W t := by
    calc W β = W (β - t + t) := by ring_nf
      _ ≤ W (β - t) + W t := W.add_le _ _
  rcases le_or_gt (W β) (2 + 2 * W t) with hcase | hcase
  · have h1 : max 1 (W β) ≤ 2 + 2 * W t := max_le (by linarith) hcase
    have h2 : min 1 (W (β - t)) ≤ W (β - t) := min_le_right _ _
    have h3 : (0 : ℝ) ≤ min 1 (W (β - t)) := le_min zero_le_one hX
    nlinarith
  · have hXbig : 1 < W (β - t) := by linarith
    rw [min_eq_left hXbig.le, one_mul, max_eq_right (by linarith)]
    nlinarith



 
set_option maxHeartbeats 800000 in
theorem onePointApprox_formRoot_le {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) (β : F) :
    W.onePointApprox (OnePoint.formRoot a b) β
      ≤ W.formConst a b * (W (a + b * β) / max 1 (W β)) := by
  have hA : (0 : ℝ) < max 1 (W β) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rcases eq_or_ne b 0 with rfl | hb
  · have ha : a ≠ 0 := hab.resolve_right fun h ↦ h rfl
    have ha0 : W a ≠ 0 := (W.pos ha).ne'
    rw [OnePoint.formRoot_of_eq_zero, W.formConst_of_eq_zero, onePointApprox_infty, zero_mul, add_zero, show (W a)⁻¹ * (W a / max 1 (W β)) = (max 1 (W β))⁻¹ by field_simp]
  · have hb0 : W b ≠ 0 := (W.pos hb).ne'
    rw [OnePoint.formRoot_of_ne_zero a hb, W.formConst_of_ne_zero a hb, onePointApprox_coe]
    have hfac : a + b * β = b * (β - -(a / b)) := by field_simp; ring
    rw [hfac, map_mul, show (2 + 2 * W (a / b)) / W b * (W b * W (β - -(a / b)) / max 1 (W β))
      = (2 + 2 * W (a / b)) * W (β - -(a / b)) / max 1 (W β) by field_simp, le_div_iff₀ hA]
    have key := W.min_one_sub_mul_max_one_le (-(a / b)) β
    rw [AbsoluteValue.map_neg] at key
    exact key



 
set_option maxHeartbeats 800000 in
theorem apply_add_mul_div_le (a b β : F) : W (a + b * β) / max 1 (W β) ≤ W a + W b := by
  have hA : (0 : ℝ) < max 1 (W β) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 : (1 : ℝ) ≤ max 1 (W β) := le_max_left _ _
  have h2 : W β ≤ max 1 (W β) := le_max_right _ _
  have ha : (0 : ℝ) ≤ W a := W.nonneg a
  have hb : (0 : ℝ) ≤ W b := W.nonneg b
  rw [div_le_iff₀ hA]
  calc W (a + b * β) ≤ W a + W (b * β) := W.add_le _ _
    _ = W a + W b * W β := by rw [map_mul]
    _ ≤ (W a + W b) * max 1 (W β) := by nlinarith



 
set_option maxHeartbeats 800000 in
theorem le_max_apply_add_mul (a₀ b₀ a₁ b₁ β : F) :
    W (a₀ * b₁ - a₁ * b₀) * max 1 (W β)
      ≤ (W a₀ + W a₁ + W b₀ + W b₁) * max (W (a₀ + b₀ * β)) (W (a₁ + b₁ * β)) := by
  set u₀ : F := a₀ + b₀ * β with hu₀
  set u₁ : F := a₁ + b₁ * β with hu₁
  set M : ℝ := max (W u₀) (W u₁) with hM
  have hM₀ : W u₀ ≤ M := le_max_left _ _
  have hM₁ : W u₁ ≤ M := le_max_right _ _
  have hMnn : (0 : ℝ) ≤ M := le_trans (W.nonneg _) hM₀
  have ha₀ : (0 : ℝ) ≤ W a₀ := W.nonneg _
  have ha₁ : (0 : ℝ) ≤ W a₁ := W.nonneg _
  have hb₀ : (0 : ℝ) ≤ W b₀ := W.nonneg _
  have hb₁ : (0 : ℝ) ≤ W b₁ := W.nonneg _
  have hd : (0 : ℝ) ≤ W (a₀ * b₁ - a₁ * b₀) := W.nonneg _
  
  have e₀ : a₀ * b₁ - a₁ * b₀ = b₁ * u₀ - b₀ * u₁ := by rw [hu₀, hu₁]; ring
  have e₁ : (a₀ * b₁ - a₁ * b₀) * β = a₀ * u₁ - a₁ * u₀ := by rw [hu₀, hu₁]; ring
  have h₀ : W (a₀ * b₁ - a₁ * b₀) ≤ (W b₀ + W b₁) * M := by
    calc W (a₀ * b₁ - a₁ * b₀) = W (b₁ * u₀ - b₀ * u₁) := by rw [e₀]
      _ ≤ W (b₁ * u₀) + W (b₀ * u₁) := W.sub_le_add _ _
      _ = W b₁ * W u₀ + W b₀ * W u₁ := by rw [map_mul, map_mul]
      _ ≤ (W b₀ + W b₁) * M := by nlinarith
  have h₁ : W (a₀ * b₁ - a₁ * b₀) * W β ≤ (W a₀ + W a₁) * M := by
    calc W (a₀ * b₁ - a₁ * b₀) * W β = W ((a₀ * b₁ - a₁ * b₀) * β) := (map_mul _ _ _).symm
      _ = W (a₀ * u₁ - a₁ * u₀) := by rw [e₁]
      _ ≤ W (a₀ * u₁) + W (a₁ * u₀) := W.sub_le_add _ _
      _ = W a₀ * W u₁ + W a₁ * W u₀ := by rw [map_mul, map_mul]
      _ ≤ (W a₀ + W a₁) * M := by nlinarith
  rcases le_or_gt (W β) 1 with hβ | hβ
  · rw [max_eq_left hβ, mul_one]
    nlinarith
  · rw [max_eq_right hβ.le]
    nlinarith






 
set_option maxHeartbeats 800000 in
theorem onePointApprox_min_le {a₀ b₀ a₁ b₁ : F} (hd : a₀ * b₁ - a₁ * b₀ ≠ 0) (β : F) :
    min (W.onePointApprox (OnePoint.formRoot a₀ b₀) β)
        (W.onePointApprox (OnePoint.formRoot a₁ b₁) β)
      ≤ (W.formConst a₀ b₀ + W.formConst a₁ b₁)
          * ((W a₀ + W a₁ + W b₀ + W b₁) / W (a₀ * b₁ - a₁ * b₀))
          * (W (a₀ + b₀ * β) / max 1 (W β) * (W (a₁ + b₁ * β) / max 1 (W β))) := by
  have hA : (0 : ℝ) < max 1 (W β) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hab₀ : a₀ ≠ 0 ∨ b₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hd (by rw [hcon.1, hcon.2]; ring)
  have hab₁ : a₁ ≠ 0 ∨ b₁ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hd (by rw [hcon.1, hcon.2]; ring)
  set u₀ : ℝ := W (a₀ + b₀ * β) / max 1 (W β) with hu₀
  set u₁ : ℝ := W (a₁ + b₁ * β) / max 1 (W β) with hu₁
  have hu₀nn : (0 : ℝ) ≤ u₀ := div_nonneg (W.nonneg _) hA.le
  have hu₁nn : (0 : ℝ) ≤ u₁ := div_nonneg (W.nonneg _) hA.le
  set C₀ : ℝ := W.formConst a₀ b₀ with hC₀
  set C₁ : ℝ := W.formConst a₁ b₁ with hC₁
  have hC₀pos : 0 < C₀ := W.formConst_pos hab₀
  have hC₁pos : 0 < C₁ := W.formConst_pos hab₁
  set Sc : ℝ := W a₀ + W a₁ + W b₀ + W b₁ with hSc
  have hScpos : 0 < Sc := by
    have h₁ : (0 : ℝ) ≤ W a₁ := W.nonneg _
    have h₂ : (0 : ℝ) ≤ W b₁ := W.nonneg _
    have h₃ : (0 : ℝ) ≤ W a₀ := W.nonneg _
    have h₄ : (0 : ℝ) ≤ W b₀ := W.nonneg _
    rcases hab₀ with h | h
    · have := W.pos h; rw [hSc]; linarith
    · have := W.pos h; rw [hSc]; linarith
  have hdpos : 0 < W (a₀ * b₁ - a₁ * b₀) := W.pos hd
  
  have hmax : (Sc / W (a₀ * b₁ - a₁ * b₀))⁻¹ ≤ max u₀ u₁ := by
    have key := W.le_max_apply_add_mul a₀ b₀ a₁ b₁ β
    have hdiv : max u₀ u₁ = max (W (a₀ + b₀ * β)) (W (a₁ + b₁ * β)) / max 1 (W β) := by
      rw [hu₀, hu₁, max_div_div_right hA.le]
    rw [hdiv, inv_div, le_div_iff₀ hA, div_mul_eq_mul_div, div_le_iff₀ hScpos]
    calc W (a₀ * b₁ - a₁ * b₀) * max 1 (W β)
        ≤ Sc * max (W (a₀ + b₀ * β)) (W (a₁ + b₁ * β)) := key
      _ = max (W (a₀ + b₀ * β)) (W (a₁ + b₁ * β)) * Sc := by ring
  have hminuv : min u₀ u₁ ≤ Sc / W (a₀ * b₁ - a₁ * b₀) * (u₀ * u₁) :=
    min_le_mul_of_inv_le_max hu₀nn hu₁nn (div_pos hScpos hdpos) hmax
  
  have hstep₀ : W.onePointApprox (OnePoint.formRoot a₀ b₀) β ≤ C₀ * u₀ :=
    W.onePointApprox_formRoot_le hab₀ β
  have hstep₁ : W.onePointApprox (OnePoint.formRoot a₁ b₁) β ≤ C₁ * u₁ :=
    W.onePointApprox_formRoot_le hab₁ β
  have hmin : min (C₀ * u₀) (C₁ * u₁) ≤ (C₀ + C₁) * min u₀ u₁ := by
    rcases le_total u₀ u₁ with h | h
    · rw [min_eq_left h]
      exact le_trans (min_le_left _ _) (by nlinarith)
    · rw [min_eq_right h]
      exact le_trans (min_le_right _ _) (by nlinarith)
  calc min (W.onePointApprox (OnePoint.formRoot a₀ b₀) β)
        (W.onePointApprox (OnePoint.formRoot a₁ b₁) β)
      ≤ min (C₀ * u₀) (C₁ * u₁) := min_le_min hstep₀ hstep₁
    _ ≤ (C₀ + C₁) * min u₀ u₁ := hmin
    _ ≤ (C₀ + C₁) * (Sc / W (a₀ * b₁ - a₁ * b₀) * (u₀ * u₁)) := by
        exact mul_le_mul_of_nonneg_left hminuv (by linarith)
    _ = (C₀ + C₁) * (Sc / W (a₀ * b₁ - a₁ * b₀)) * (u₀ * u₁) := by ring

end AbsoluteValue

 



 
example {F : Type*} [Field F] (a : F) : OnePoint.formRoot a (0 : F) = ∞ :=
  OnePoint.formRoot_of_eq_zero a


 
example {F : Type*} [Field F] (t : F) : OnePoint.formRoot (-t) (1 : F) = (t : OnePoint F) := by
  rw [OnePoint.formRoot_of_ne_zero _ one_ne_zero, div_one, neg_neg]



 
example {F : Type*} [Field F] (W : AbsoluteValue F ℝ) {a : F} (ha : a ≠ 0) (β : F) :
    W.onePointApprox (OnePoint.formRoot a 0) β
      = W.formConst a 0 * (W (a + 0 * β) / max 1 (W β)) := by
  have hA : (0 : ℝ) < max 1 (W β) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha0 : W a ≠ 0 := (W.pos ha).ne'
  rw [OnePoint.formRoot_of_eq_zero, W.formConst_of_eq_zero,
    AbsoluteValue.onePointApprox_infty, zero_mul, add_zero]
  field_simp




 
example (c : ℝ) : ∃ t β : ℝ, ¬(min 1 |β - t| * max 1 |β| ≤ c * |β - t|) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max c 0)
  have hn0 : (0 : ℝ) ≤ n := le_trans (le_max_right c 0) hn.le
  have hnc : c < n := lt_of_le_of_lt (le_max_left c 0) hn
  refine ⟨(n : ℝ), (n : ℝ) + 1, ?_⟩
  rw [show ((n : ℝ) + 1 - n) = 1 by ring, abs_one, min_self,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1), max_eq_right (by linarith), one_mul,
    mul_one]
  linarith
end
end BaysSec_248

section BaysSec_249




 



























































































































 

 public section

open Filter Finset Module NumberField NumberField.mixedEmbedding exteriorPower

universe u

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type u} [Fintype ι]
  {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}

omit [Fintype ι] in



 
set_option maxHeartbeats 800000 in
theorem approxAbsWeight_gridExponent_le {ρ : Type*} [Fintype ρ] (Sfin : Finset (FinitePlace K))
    (cT : AbsoluteValue K ℝ → ρ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {g : InfinitePlace K → ρ → ℤ} {X : ℝ}
    (hg : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |(g w i : ℝ)| ≤ X) :
    approxAbsWeight Sfin (gridExponent cT γ g) ≤ approxAbsWeight Sfin cT + γ * X := by
  classical
  have hfin : ∀ v ∈ Sfin, ∀ i, gridExponent cT γ g v.1 i = cT v.1 i := fun v _ i ↦
    gridExponent_of_forall_ne cT g (fun w hcc ↦ InfinitePlace.not_isNonarchimedean w
      (by rw [hcc]; exact fun a b ↦ v.add_le a b)) i
  have hinf : ∀ (w : InfinitePlace K) (i : ρ),
      |gridExponent cT γ g w.1 i| ≤ |cT w.1 i| + γ * |(g w i : ℝ)| := fun w i ↦ by
    rw [gridExponent_infinitePlace]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg hγ]
  have hle : ∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i, |gridExponent cT γ g v.1 i|
      ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i, |cT v.1 i| +
        γ * ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, |(g w i : ℝ)| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    calc (v.mult : ℝ) * ∑ i, |gridExponent cT γ g v.1 i|
        ≤ (v.mult : ℝ) * ∑ i, (|cT v.1 i| + γ * |(g v i : ℝ)|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hinf v i) (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hfin' : ∑ v ∈ Sfin, ∑ i, |gridExponent cT γ g v.1 i| = ∑ v ∈ Sfin, ∑ i, |cT v.1 i| :=
    Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hfin v hv i]
  rw [approxAbsWeight, approxAbsWeight, hfin']
  nlinarith [mul_le_mul_of_nonneg_left hg hγ]


 
set_option maxHeartbeats 800000 in
theorem approxAbsWeight_sum_le (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (p : ℕ) :
    approxAbsWeight Sfin (fun v (T : Set.powersetCard ι p) ↦ ∑ t ∈ (T : Finset ι), c v t)
      ≤ Fintype.card (Set.powersetCard ι p) * approxAbsWeight Sfin c := by
  have hv : ∀ v : AbsoluteValue K ℝ,
      ∑ T : Set.powersetCard ι p, |∑ t ∈ (T : Finset ι), c v t|
        ≤ Fintype.card (Set.powersetCard ι p) * ∑ i, |c v i| := by
    intro v
    calc ∑ T : Set.powersetCard ι p, |∑ t ∈ (T : Finset ι), c v t|
        ≤ ∑ _T : Set.powersetCard ι p, ∑ i, |c v i| :=
          Finset.sum_le_sum fun T _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun i _ _ ↦ abs_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [approxAbsWeight, approxAbsWeight, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun w _ ↦ ?_) (Finset.sum_le_sum fun v _ ↦ hv v.1)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hv w.1) (Nat.cast_nonneg _)






 



 
noncomputable def parametricMinimaExp (N d : ℕ) (A : ℝ) : ℝ :=
  N * (A + 1) / d

 
noncomputable def parametricDelta (N : ℕ) (ε : ℝ) : ℝ :=
  ε / (2 * (N : ℝ) ^ 2)



 
noncomputable def parametricMesh (N d p : ℕ) (ε : ℝ) : ℝ :=
  parametricDelta N ε / (2 * ((d : ℝ) * (N.choose p : ℝ) * ((N : ℝ) + 2)))



 
noncomputable def parametricBox (N d p : ℕ) (ε A : ℝ) : ℤ :=
  ⌈parametricMinimaExp N d A / parametricMesh N d p ε⌉


 
noncomputable def parametricGridCount (N d p : ℕ) (ε A : ℝ) : ℕ :=
  N.factorial * (2 * parametricBox N d p ε A + 1).toNat ^ N



 
noncomputable def parametricWedgeAbsWeight (N d p : ℕ) (ε A : ℝ) : ℝ :=
  N.choose p * A
    + parametricMesh N d p ε * (1 + N * parametricBox N d p ε A) * (N.choose p * d)



 
noncomputable def parametricChainLength (N d s p : ℕ) (ε A : ℝ) : ℕ :=
  subspaceChainLength (N.choose p - 1) (s ^ p) (parametricDelta N ε)
    (parametricWedgeAbsWeight N d p ε A)


 
noncomputable def parametricStepRatio (R : RothParams) (N d s p : ℕ) (ε A : ℝ) : ℝ :=
  4 * (R.ratio (N.choose p - 1) (s ^ p) (parametricDelta N ε)
    (parametricWedgeAbsWeight N d p ε A))⁻¹


 
noncomputable def parametricIntervalCount (N d s : ℕ) (ε A : ℝ) : ℕ :=
  ∑ p ∈ Finset.range N, parametricGridCount N d p ε A * parametricChainLength N d s p ε A



 
noncomputable def parametricSubspaceCount (N d _s : ℕ) (ε A : ℝ) : ℕ :=
  1 + ∑ p ∈ Finset.range N, parametricGridCount N d p ε A


 
noncomputable def parametricRatio (R : RothParams) (N d s : ℕ) (ε A : ℝ) : ℝ :=
  ∑ p ∈ Finset.range N, parametricStepRatio R N d s p ε A

set_option maxHeartbeats 800000 in
theorem parametricDelta_pos {N : ℕ} {ε : ℝ} (hN : 0 < N) (hε : 0 < ε) :
    0 < parametricDelta N ε := by
  rw [parametricDelta]
  positivity

set_option maxHeartbeats 800000 in
theorem parametricMesh_nonneg (N d p : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ parametricMesh N d p ε := by
  rw [parametricMesh, parametricDelta]
  positivity

set_option maxHeartbeats 800000 in
theorem parametricWedgeAbsWeight_nonneg (N d p : ℕ) {ε A : ℝ} (hε : 0 ≤ ε) (hA : 0 ≤ A) :
    0 ≤ parametricWedgeAbsWeight N d p ε A := by
  have hγ := parametricMesh_nonneg N d p hε
  have hm0 : 0 ≤ parametricBox N d p ε A := by
    refine Int.ceil_nonneg (div_nonneg ?_ hγ)
    rw [parametricMinimaExp]
    positivity
  have hm : (0 : ℝ) ≤ parametricBox N d p ε A := by exact_mod_cast hm0
  rw [parametricWedgeAbsWeight]
  positivity

set_option maxHeartbeats 800000 in
theorem parametricStepRatio_pos (R : RothParams) {N : ℕ} (d s p : ℕ) {ε A : ℝ} (hN : 0 < N)
    (hε : 0 < ε) (hA : 0 ≤ A) : 0 < parametricStepRatio R N d s p ε A :=
  mul_pos four_pos (inv_pos.2 (R.ratio_pos (parametricDelta_pos hN hε)
    (parametricWedgeAbsWeight_nonneg N d p hε.le hA)))

section Wedge

variable [LinearOrder ι] [Nonempty ι]

omit [Nonempty ι] in

 
set_option maxHeartbeats 800000 in
theorem formCount_wedgeForms_le (p : ℕ) :
    formCount Sfin (fun v ↦ wedgeForms (L v) p) ≤ formCount Sfin L ^ p := by
  classical
  set F := Set.range fun q : (InfinitePlace K ⊕ ↥Sfin) × ι ↦ L (sPlace Sfin q.1) q.2 with hF
  have hsub : (Set.range fun q : (InfinitePlace K ⊕ ↥Sfin) × Set.powersetCard ι p ↦
      wedgeForms (L (sPlace Sfin q.1)) p q.2)
      ⊆ Set.range fun l : Fin p → ↥F ↦ wedgeForm p (fun a ↦ (l a : Dual K (ι → K))) := by
    rintro _ ⟨⟨w, T⟩, rfl⟩
    exact ⟨fun a ↦ ⟨L (sPlace Sfin w) (Set.powersetCard.ofFinEmbEquiv.symm T a), (w, _), rfl⟩,
      rfl⟩
  rw [formCount, formCount]
  refine (Set.ncard_le_ncard hsub (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans_eq ?_
  rw [Set.ncard_univ, Nat.card_fun, Nat.card_fin, Nat.card_coe_set_eq]

open scoped Classical in





 
noncomputable def parametricStepThreshold (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (R : RothParams) (s : ℕ) (ε A : ℝ) (p : ℕ) :
    ℝ :=
  letI : LinearOrder (Set.powersetCard ι p) :=
    LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  max 1 (max (Real.log (minimaThreshold Sfin L))
    (max (max (Real.log 2)
        (2 * Real.log (wedgeWeightConst Sfin L (pluckerConstAt K (Fintype.card ι)) p) / ε))
      (max (Real.log (pluckerConstAt K (Fintype.card ι))
          / parametricMesh (Fintype.card ι) (finrank ℚ K) p ε)
        (max (Real.log (rankThreshold Sfin (fun v ↦ wedgeForms (L v) p)
            (parametricDelta (Fintype.card ι) ε / 2)))
          (penultimateThreshold Sfin (fun v ↦ wedgeForms (L v) p) R
            ((Fintype.card ι).choose p - 1) (s ^ p) (parametricDelta (Fintype.card ι) ε)
            (parametricWedgeAbsWeight (Fintype.card ι) (finrank ℚ K) p ε A))))))

open scoped Classical in






 
set_option maxHeartbeats 800000 in
theorem exists_forall_mem_interval_approxSpan_le (R : SubspaceRoth.{u} K)
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hc : approxWeight Sfin c ≤ -ε) {A : ℝ}
    (hA : approxAbsWeight Sfin c ≤ A) {s : ℕ} (hs : formCount Sfin L ≤ s) {k p : ℕ}
    (hkp : k + p = Fintype.card ι) (hk : 0 < k) (hp : 0 < p) :
    ∃ 𝒮 : Finset (Submodule K (ι → K)),
      (Finset.card 𝒮) ≤ parametricGridCount (Fintype.card ι) (finrank ℚ K) p ε A ∧
      (∀ Z ∈ 𝒮, Z ≠ ⊤) ∧ ∃ Q₀ : ℝ, 0 < Q₀ ∧
      Q₀ = parametricStepThreshold Sfin L R.toRothParams s ε A p ∧
      ∀ Q₀' : ℝ, Q₀ ≤ Q₀' →
      ∃ 𝒯 : Finset ℝ, (Finset.card 𝒯) ≤ parametricGridCount (Fintype.card ι) (finrank ℚ K) p ε A
          * parametricChainLength (Fintype.card ι) (finrank ℚ K) s p ε A ∧
        (∀ t ∈ 𝒯, Q₀' ≤ t) ∧
        ∀ Q : ℝ, 1 < Q → Q₀' ≤ Real.log Q →
        ∀ r : ℕ, finrank K (approxSpan Sfin L c Q) = r → 1 ≤ r → r ≤ k →
          (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
              successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k) ^
                (Fintype.card ι - r)
            ≤ (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)
                (Fintype.card ι - 1))⁻¹ →
          (∃ Z ∈ 𝒮, approxSpan Sfin L c Q ≤ Z) ∨
            ∃ t ∈ 𝒯, t ≤ Real.log Q ∧ Real.log Q < parametricStepRatio R.toRothParams
              (Fintype.card ι) (finrank ℚ K) s p ε A * t := by
  set N := Fintype.card ι with hN
  set d := finrank ℚ K with hd
  set M := Fintype.card (Set.powersetCard ι p) with hM
  have hMch : M = N.choose p := by
    rw [hM, Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_eq_fintype_card]
  have hNpos : 0 < N := Fintype.card_pos
  have hkN : k < N := by omega
  have hpN : p ≤ N := by omega
  have hd0 : 0 < d := finrank_pos
  
  set L' : AbsoluteValue K ℝ → Set.powersetCard ι p → Dual K (Set.powersetCard ι p → K) :=
    fun v ↦ wedgeForms (L v) p with hL'
  have hL'Inf : ∀ w : InfinitePlace K, LinearIndependent K (L' w.1) :=
    fun w ↦ linearIndependent_wedgeForms (hLInf w) p
  have hL'Fin : ∀ v ∈ Sfin, LinearIndependent K (L' v.1) :=
    fun v hv ↦ linearIndependent_wedgeForms (hLFin v hv) p
  set cT : AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ :=
    fun v T ↦ ∑ t ∈ (T : Finset ι), c v t with hcT
  
  obtain ⟨C, hC, hCeq, hplucker⟩ := exists_plucker_mem_approxDomain_wedgeForms_at K ι
  
  obtain ⟨w₀, a, ha'⟩ := exists_mult_dvd_finrank (K := K)
  have ha : a * w₀.mult = d := by rw [hd, ha', mul_comm]
  set B : ℝ := parametricMinimaExp N d A with hBdef
  obtain ⟨B₀, hB₀, hB₀le, Q₁, hQ₁, hQ₁eq, hminima₀⟩ :=
    exists_pos_forall_rpow_le_successiveMinimum_le hLInf hLFin c
  have hB₀B : B₀ ≤ B := by
    refine hB₀le.trans ?_
    rw [hBdef, parametricMinimaExp]
    rw [approxAbsWeight] at hA
    gcongr
  have hB : 0 < B := hB₀.trans_le hB₀B
  have hminima : ∀ Q : ℝ, Q₁ ≤ Q → ∀ j < N,
      Q ^ (-B) ≤ successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j ∧
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j ≤ Q ^ B := by
    intro Q hQ j hj
    have hQ1 : 1 ≤ Q := hQ₁.trans hQ
    obtain ⟨h1, h2⟩ := hminima₀ Q hQ j hj
    exact ⟨(Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)).trans h1,
      h2.trans (Real.rpow_le_rpow_of_exponent_le hQ1 hB₀B)⟩
  have hcneg : approxWeight Sfin c < 0 := by linarith
  obtain ⟨Q₂, hQ₂1, hQ₂eq, hwt⟩ :=
    exists_forall_approxWeight_wedgeExponent_le hLInf hLFin hcneg hC hkp hp
  have hM2 : 2 ≤ M := by
    have h1 : Nontrivial (Set.powersetCard ι p) := by
      rw [← not_subsingleton_iff_nontrivial, Set.powersetCard.subsingleton_iff]
      push Not
      exact ⟨by omega, by rw [Nat.card_eq_fintype_card]; omega⟩
    exact Fintype.one_lt_card
  have hMpos : 0 < M := by omega
  set δ : ℝ := parametricDelta N ε with hδ
  have hδ0 : 0 < δ := parametricDelta_pos hNpos hε
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hMpos
  set γ : ℝ := parametricMesh N d p ε with hγ
  have hγeq : γ = δ / (2 * ((d : ℝ) * (M : ℝ) * ((N : ℝ) + 2))) := by
    rw [hγ, parametricMesh, hMch]
  have hγ0 : 0 < γ := by rw [hγeq]; positivity
  set m : ℤ := parametricBox N d p ε A with hm
  have hmG : m = ⌈B / γ⌉ := by rw [hm, parametricBox]
  have hm0 : 0 ≤ m := by
    rw [hmG]
    exact Int.ceil_nonneg (div_nonneg hB.le hγ0.le)
  
  set A' : ℝ := parametricWedgeAbsWeight N d p ε A with hA'
  set pool : Set (InfinitePlace K → Set.powersetCard ι p → ℤ) :=
    {g | g ∈ minimaGridSet K ι w₀ a k p m ∧ approxAbsWeight Sfin (gridExponent cT γ g) ≤ A' ∧
      approxWeight Sfin (gridExponent cT γ g) ≤ -δ / 2} with hpool
  have hpoolfin : pool.Finite :=
    Set.Finite.subset (finite_minimaGridSet w₀ a k p m) fun g hg ↦ hg.1
  set P := hpoolfin.toFinset with hP
  have hpoolcard : (Finset.card P) ≤ parametricGridCount N d p ε A := by
    rw [hP, ← Set.ncard_eq_toFinset_card pool hpoolfin]
    refine (Set.ncard_le_ncard (s := pool) (fun g hg ↦ hg.1)
      (finite_minimaGridSet w₀ a k p m)).trans ?_
    exact ncard_minimaGridSet_le w₀ a k p m
  
  have hAW' : ∀ g ∈ pool, approxAbsWeight Sfin (gridExponent cT γ g) ≤ A' :=
    fun g hg ↦ hg.2.1
  
  have hne : Nonempty (Set.powersetCard ι p) := Fintype.card_pos_iff.1 hMpos
  let _ : LinearOrder (Set.powersetCard ι p) :=
    LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  have hM1 : 1 ≤ M - 1 := by omega
  have hcardM : Fintype.card (Set.powersetCard ι p) = M - 1 + 1 := by omega
  set Q56 : ℝ := penultimateThreshold Sfin L' R.toRothParams (M - 1) (s ^ p) δ A' with hQ56
  have hs' : formCount Sfin L' ≤ (M - 1 + 1) * s ^ p :=
    (formCount_wedgeForms_le p).trans ((Nat.pow_le_pow_left hs p).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  have h56 : ∀ g : InfinitePlace K → Set.powersetCard ι p → ℤ,
      ∃ 𝒲 : Set (Submodule K (Set.powersetCard ι p → K)), 𝒲.Finite ∧
        𝒲.ncard ≤ 1 ∧ ∀ Q₀' : ℝ, Q56 ≤ Q₀' →
          ∃ 𝒯 : Finset ℝ, (Finset.card 𝒯) ≤ parametricChainLength N d s p ε A ∧ (∀ t ∈ 𝒯, Q₀' ≤ t) ∧
          (g ∈ pool → ∀ Q : ℝ, 1 < Q → Q₀' ≤ Real.log Q →
            finrank K (approxSpan Sfin L' (gridExponent cT γ g) Q) = M - 1 →
            approxSpan Sfin L' (gridExponent cT γ g) Q ∉ 𝒲 →
            ∃ t ∈ 𝒯, t ≤ Real.log Q ∧ Real.log Q
              < parametricStepRatio R.toRothParams N d s p ε A * t) := by
    intro g
    by_cases hg : g ∈ pool
    · obtain ⟨𝒲, Q₀, hfin, hcard, -, hQ₀eq, hint⟩ :=
        exists_forall_mem_interval_approxSpan R hM1 hcardM hL'Inf hL'Fin hδ0 hg.2.2 (hAW' g hg) hs'
      refine ⟨𝒲, hfin, hcard, fun Q₀' hQ₀' ↦ ?_⟩
      obtain ⟨j, hj, t, ht, hint'⟩ := hint Q₀' (hQ₀eq ▸ hQ₀')
      refine ⟨Finset.univ.image t, ?_, ?_, fun _ Q hQ1 hQ hrank hnot ↦ ?_⟩
      · refine Finset.card_image_le.trans ?_
        rw [Finset.card_univ, Fintype.card_fin, parametricChainLength, ← hMch]
        exact hj
      · simpa using ht
      · obtain ⟨i, hi1, hi2⟩ := hint' Q hQ1 hQ hrank hnot
        refine ⟨t i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi1, ?_⟩
        rwa [parametricStepRatio, ← hMch]
    · exact ⟨∅, Set.finite_empty, by simp,
        fun _ _ ↦ ⟨∅, by simp, by simp, fun h ↦ absurd h hg⟩⟩
  choose 𝒲 h𝒲fin h𝒲card 𝒯g h𝒯gcard h𝒯gge h𝒯gint using h56
  
  set 𝒮 : Finset (Submodule K (ι → K)) :=
    (P.biUnion fun g ↦ (h𝒲fin g).toFinset.image (recoverSpan p)).filter (· ≠ ⊤) with h𝒮
  have h𝒮card : (Finset.card 𝒮) ≤ parametricGridCount N d p ε A := by
    refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul P _ 1 fun g _ ↦ ?_).trans ?_
    · refine Finset.card_image_le.trans ?_
      rw [← Set.ncard_eq_toFinset_card _ (h𝒲fin g)]
      exact h𝒲card g
    · rw [smul_eq_mul, mul_one]
      exact hpoolcard
  
  have hC1 : 1 ≤ C := by
    rw [hCeq, pluckerConstAt, pluckerConst]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
      (one_le_pow₀ (le_max_left _ _))) (one_le_pow₀ one_le_unitConst)
  set wWC : ℝ := wedgeWeightConst Sfin L C p with hwWC
  have hwWC1 : 1 ≤ wWC := le_max_right _ _
  set aT : ℝ := rankThreshold Sfin L' (δ / 2) with haT
  have haT0 : 0 < aT := by
    rw [haT, rankThreshold]
    positivity
  have hQ₁0 : 0 < Q₁ := lt_of_lt_of_le one_pos hQ₁
  set Q₀ : ℝ := max 1 (max (Real.log Q₁) (max (max (Real.log 2) (2 * Real.log wWC / ε))
    (max (Real.log C / γ) (max (Real.log aT) Q56)))) with hQ₀
  refine ⟨𝒮, h𝒮card, fun Z hZ ↦ (Finset.mem_filter.1 hZ).2, Q₀,
    lt_of_lt_of_le one_pos (le_max_left _ _), ?_, fun Q₀' hQ₀' ↦ ?_⟩
  · rw [hQ₀, hQ₁eq, hwWC, hCeq, haT, hQ56, parametricStepThreshold, hMch]
  have hle : ∀ x, x ≤ max (Real.log Q₁) (max (max (Real.log 2) (2 * Real.log wWC / ε))
      (max (Real.log C / γ) (max (Real.log aT) Q56))) → x ≤ Q₀' := fun x hx ↦
    (hx.trans (le_max_right _ _)).trans hQ₀'
  have hQ₀1 : 1 ≤ Q₀' := (le_max_left _ _).trans hQ₀'
  have hlQ₁ : Real.log Q₁ ≤ Q₀' := hle _ (le_max_left _ _)
  have hl2 : Real.log 2 ≤ Q₀' :=
    hle _ ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hlW : 2 * Real.log wWC / ε ≤ Q₀' :=
    hle _ ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hlC : Real.log C / γ ≤ Q₀' :=
    hle _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hlaT : Real.log aT ≤ Q₀' := hle _ ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hQ56' : Q56 ≤ Q₀' := hle _ ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  set 𝒯 : Finset ℝ := P.biUnion fun g ↦ 𝒯g g Q₀' hQ56' with h𝒯
  refine ⟨𝒯, ?_, fun t ht ↦ ?_, ?_⟩
  · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul P _ _
      fun g _ ↦ h𝒯gcard g _ _).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hpoolcard
  · obtain ⟨g, -, htg⟩ := Finset.mem_biUnion.1 ht
    exact h𝒯gge g _ _ t htg
  intro Q hQ1 hQlog r hrank hR1 hRk hjump
  have hQ0 : (0 : ℝ) < Q := lt_trans one_pos hQ1
  have hQQ₁ : Q₁ ≤ Q := (Real.log_le_log_iff hQ₁0 hQ0).1 (hlQ₁.trans hQlog)
  have hQC : Real.logb Q C ≤ γ := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos hQ1)]
    have := hlC.trans hQlog
    rw [div_le_iff₀ hγ0] at this
    linarith
  have hQC0 : 0 ≤ Real.logb Q C := Real.logb_nonneg hQ1 hC1
  have hQaT : aT ≤ Q := (Real.log_le_log_iff haT0 hQ0).1 (hlaT.trans hQlog)
  have hQQ₂ : Q₂ ≤ Q := by
    rw [hQ₂eq]
    refine max_le ((Real.log_le_log_iff two_pos hQ0).1 (hl2.trans hQlog)) ?_
    rw [← Real.le_log_iff_exp_le hQ0]
    refine le_trans ?_ (hlW.trans hQlog)
    exact div_le_div_of_nonneg_left (by linarith [Real.log_nonneg hwWC1]) hε (by linarith)
  have hrank' : ∀ g ∈ P, finrank K (approxSpan Sfin L' (gridExponent cT γ g) Q) < M := by
    intro g hg
    rw [hP, Set.Finite.mem_toFinset] at hg
    exact finrank_approxSpan_lt_of_rankThreshold_le hL'Inf hL'Fin (half_pos hδ0)
      (by have := hg.2.2; rw [neg_div] at this; exact this) hQaT
  have hna : ∀ v : FinitePlace K, IsNonarchimedean v.1 := fun v a b ↦ v.add_le a b
  have hDt : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hDt
  have hZl : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZl
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  set μ := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hμ
  have hμpos : ∀ j, j < N → 0 < μ j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz) hB₂
      (isBounded_approxBody hLInf c Q) hj
  have hmono : MonotoneOn μ (Set.Iio N) := fun i _ j hj hij ↦
    successiveMinimum_le_of_le _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz)
      hB₂ (isBounded_approxBody hLInf c Q) hij (Set.mem_Iio.1 hj)
  obtain ⟨x, hxind, hx⟩ := exists_linearIndependent_mem_smul_successiveMinimum
    (approxModule Sfin L c Q) (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz) hB₂
    (isBounded_approxBody hLInf c Q) (isClosed_approxBody L c Q)
  obtain ⟨β, hβ0, ξ, hξ, π, hmem⟩ :=
    hplucker Sfin L hLInf hLFin c Q hQ1 w₀ a ha x hxind μ hmono hμpos hx
  set x' : Fin N → ι → K := fun j ↦ β j • x j with hx'
  have hx'ind : LinearIndependent K x' := linearIndependent_smul_of_ne_zero hxind hβ0
  set y : Fin N → ι → K := fun j ↦ x' j + ∑ l ∈ Finset.Iio j, ξ j l • x' l with hy
  have hyind : LinearIndependent K y := linearIndependent_add_sum_smul hx'ind ξ
  set cw := wedgeExponentAt c w₀ a π μ C Q k p with hcw
  set bμ : Fin N → ℤ := fun i ↦ ⌈Real.logb Q (μ i) / γ⌉ with hbμ
  set g := minimaGrid w₀ a k p π 1 (minimaJump k bμ) bμ with hg
  set c' := gridExponent cT γ g with hc'
  have hC0 : 0 < C := by linarith
  have hk1 : k - 1 < N := by omega
  
  have hlogμ : ∀ i, i < N → |Real.logb Q (μ i)| ≤ B := fun i hi ↦
    Real.abs_logb_le hQ1 (hμpos i hi) (hminima Q hQQ₁ i hi).1 (hminima Q hQQ₁ i hi).2
  have hbμ : ∀ i, |bμ i| ≤ m := fun i ↦ hmG ▸ abs_ceil_div_le hγ0 (hlogμ i i.2)
  have hfinex : ∀ v ∈ Sfin, ∀ T : Set.powersetCard ι p, cw v.1 T = cT v.1 T := by
    intro v _ T
    rw [hcw, wedgeExponentAt]
    simp only [hna v, ↓reduceIte, add_zero]
    rfl
  have hgridfin : ∀ v ∈ Sfin, ∀ T : Set.powersetCard ι p, c' v.1 T = cT v.1 T := by
    intro v _ T
    exact gridExponent_of_forall_ne cT g
      (fun w hcc ↦ InfinitePlace.not_isNonarchimedean w (by rw [hcc]; exact hna v)) T
  
  have hgpool : g ∈ pool := by
    refine ⟨⟨π, bμ, hbμ, rfl⟩, ?_, ?_⟩
    · 
      have hbox : ∀ T : Set.powersetCard ι p,
          |((1 : ℤ) : ℝ)| + |(((∑ t ∈ (T : Finset ι), bμ (π.symm t) +
            if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then minimaJump k bμ else 0 : ℤ)) : ℝ)|
            ≤ 1 + N * m := by
        intro T
        have h := abs_sum_add_minimaJump_le hk hkN hkp π hbμ (T : Finset ι)
          (Set.powersetCard.card_eq T)
        have h' : |(((∑ t ∈ (T : Finset ι), bμ (π.symm t) +
            if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then minimaJump k bμ else 0 : ℤ)) : ℝ)|
            ≤ p * m := by
          rw [← Int.cast_abs]; exact_mod_cast h
        have hpm : (p : ℝ) * m ≤ N * m :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hpN) (by exact_mod_cast hm0)
        rw [Int.cast_one, abs_one]
        linarith
      have hsum := sum_mult_abs_minimaGrid_le (π := π) (z := 1) (j := minimaJump k bμ) (b := bμ)
        (m' := 1 + N * (m : ℝ)) ha hbox
      have hab := approxAbsWeight_gridExponent_le Sfin cT hγ0.le (g := g) hsum
      have h1 := approxAbsWeight_sum_le Sfin c p
      have h2 : (M : ℝ) * approxAbsWeight Sfin c ≤ M * A := mul_le_mul_of_nonneg_left hA hM0'.le
      have h3 : approxAbsWeight Sfin (gridExponent cT γ g) ≤ M * A +
          γ * (d * M * (1 + N * (m : ℝ))) := by
        rw [← hM] at h1
        linarith
      refine h3.trans (le_of_eq ?_)
      rw [hA', parametricWedgeAbsWeight, ← hMch]
      ring
    · have h1 := approxWeight_gridExponent_minimaGrid_le (Sfin := Sfin) (c := c) (C := C)
        (Q := Q) (p := p) ha (π := π) hγ0 hμpos hk hkN hkp hQC0
      have h2 : approxWeight Sfin cw ≤ -δ := by
        refine (hwt Q hQQ₂ r hR1 hRk hjump cw
          (rpow_approxWeight_wedgeExponentAt Sfin c w₀ ha π hQ1 hC0 hμpos hkp hp)).trans ?_
        rw [hδ, parametricDelta, ← neg_div]
        exact div_le_div_of_nonneg_right hc (by positivity)
      have h3 : γ * ((d : ℝ) * (M : ℝ) * ((p : ℝ) + 1)) ≤ δ / 2 := by
        have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
        have hpN' : (p : ℝ) ≤ N := by exact_mod_cast hpN
        have : γ * ((d : ℝ) * (M : ℝ) * ((N : ℝ) + 2)) = δ / 2 := by
          rw [hγeq]
          field_simp
        have h4 : γ * ((d : ℝ) * (M : ℝ) * ((p : ℝ) + 1)) ≤
            γ * ((d : ℝ) * (M : ℝ) * ((N : ℝ) + 2)) := by gcongr; linarith
        linarith
      have h1' : approxWeight Sfin c' ≤
          approxWeight Sfin cw + γ * ((d : ℝ) * (M : ℝ) * ((p : ℝ) + 1)) := h1
      change approxWeight Sfin c' ≤ -δ / 2
      linarith
  have hgP : g ∈ P := hpoolfin.mem_toFinset.2 hgpool
  
  have hsub : approxDomain Sfin L' cw Q ⊆ approxDomain Sfin L' c' Q :=
    approxDomain_subset_of_le hQ1.le
      (fun w T ↦ le_gridExponent_minimaGrid hγ0 hμpos hk hkN hkp hQC w T)
      (fun v hv T ↦ le_of_eq ((hfinex v hv T).trans (hgridfin v hv T).symm))
  have hwedgele : wedgeSpan k p y ≤ approxSpan Sfin L' c' Q := by
    rw [wedgeSpan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨J, hJ, rfl⟩
    exact Submodule.subset_span (hsub (hmem k p J hJ))
  have hrk : finrank K (wedgeSpan k p y) + 1 = M := finrank_wedgeSpan_add_one hyind hkp
  have hlt : finrank K (approxSpan Sfin L' c' Q) < M := hrank' g hgP
  have heq : wedgeSpan k p y = approxSpan Sfin L' c' Q :=
    Submodule.eq_of_le_of_finrank_le hwedgele (by omega)
  have hrankM : finrank K (approxSpan Sfin L' c' Q) = M - 1 := by rw [← heq]; omega
  have hZ : recoverSpan p (approxSpan Sfin L' c' Q)
      = Submodule.span K (x '' {j | (j : ℕ) < k}) := by
    rw [← heq, recoverSpan_wedgeSpan hyind hkp, hy, Submodule.span_image_add_sum_smul_eq, hx',
      span_image_smul_of_ne_zero x hβ0]
  by_cases hin : approxSpan Sfin L' c' Q ∈ 𝒲 g
  · refine Or.inl ⟨recoverSpan p (approxSpan Sfin L' c' Q), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨g, hgP, Finset.mem_image_of_mem _
        ((h𝒲fin g).mem_toFinset.2 hin)⟩, ?_⟩
      rw [hZ]
      exact Submodule.span_image_setOf_lt_ne_top x hkN
    · rw [hZ, approxSpan_eq_span_image hLInf hLFin c hQ0 hxind hx]
      refine Submodule.span_mono (Set.image_mono fun j hj ↦ ?_)
      have hjR : (j : ℕ) < finrank K (approxSpan Sfin L c Q) :=
        (successiveMinimum_approx_le_one_iff hLInf hLFin c hQ0 j.2).1 hj
      rw [hrank] at hjR
      exact lt_of_lt_of_le hjR hRk
  · obtain ⟨t, ht, h1, h2⟩ := h𝒯gint g _ _ hgpool Q hQ1 hQlog hrankM hin
    exact Or.inr ⟨t, Finset.mem_biUnion.2 ⟨g, hgP, ht⟩, h1, h2⟩

end Wedge

open scoped Classical in



 
noncomputable def parametricThreshold (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (R : RothParams) (s : ℕ) (ε A : ℝ) : ℝ :=
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Equiv.injective _)
  max 1 (max (Real.log (rankThreshold Sfin L ε))
    (∑ p ∈ Finset.range (Fintype.card ι),
      if 0 < p then parametricStepThreshold Sfin L R s ε A p else 1))

open scoped Classical in








 
set_option maxHeartbeats 800000 in
theorem exists_forall_mem_interval_approxDomain [Nontrivial ι] (R : SubspaceRoth.{u} K)
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hc : approxWeight Sfin c ≤ -ε) {A : ℝ}
    (hA : approxAbsWeight Sfin c ≤ A) {s : ℕ} (hs : formCount Sfin L ≤ s) :
    ∃ T : Finset (Submodule K (ι → K)),
      (Finset.card T) ≤ parametricSubspaceCount (Fintype.card ι) (finrank ℚ K) s ε A ∧
      (∀ W ∈ T, W ≠ ⊤) ∧ ∃ Q₀ : ℝ, 0 < Q₀ ∧ Q₀ = parametricThreshold Sfin L R.toRothParams s ε A ∧
      ∀ Q₀' : ℝ, Q₀ ≤ Q₀' →
      ∃ 𝒯 : Finset ℝ, (Finset.card 𝒯) ≤ parametricIntervalCount (Fintype.card ι) (finrank ℚ K) s ε A ∧
        (∀ t ∈ 𝒯, Q₀' ≤ t) ∧ ∀ Q : ℝ, 1 < Q → Q₀' ≤ Real.log Q →
          (∃ W ∈ T, approxDomain Sfin L c Q ⊆ W) ∨
            ∃ t ∈ 𝒯, t ≤ Real.log Q ∧ Real.log Q < parametricRatio R.toRothParams (Fintype.card ι)
              (finrank ℚ K) s ε A * t := by
  have hne : Nonempty ι := ⟨Classical.arbitrary ι⟩
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Equiv.injective _)
  set N := Fintype.card ι with hN
  set d := finrank ℚ K with hd
  have hN2 : 2 ≤ N := Fintype.one_lt_card
  have hA0 : 0 ≤ A := (approxAbsWeight_nonneg Sfin c).trans hA
  
  have hfam : ∀ p : ℕ, ∃ 𝒮 : Finset (Submodule K (ι → K)),
      (Finset.card 𝒮) ≤ parametricGridCount N d p ε A ∧ (∀ Z ∈ 𝒮, Z ≠ ⊤) ∧
      ∃ Q₀ : ℝ, 0 < Q₀ ∧
      Q₀ = (if 0 < p ∧ p < N then parametricStepThreshold Sfin L R.toRothParams s ε A p else 1) ∧
      ∀ Q₀' : ℝ, Q₀ ≤ Q₀' →
      ∃ 𝒯 : Finset ℝ, (Finset.card 𝒯) ≤ parametricGridCount N d p ε A * parametricChainLength N d s p ε A ∧
        (∀ t ∈ 𝒯, Q₀' ≤ t) ∧ (0 < p → p < N →
        ∀ Q : ℝ, 1 < Q → Q₀' ≤ Real.log Q →
        ∀ r : ℕ, finrank K (approxSpan Sfin L c Q) = r → 1 ≤ r → r ≤ N - p →
          (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (N - p - 1) /
              successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (N - p)) ^ (N - r)
            ≤ (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (N - 1))⁻¹ →
          (∃ Z ∈ 𝒮, approxSpan Sfin L c Q ≤ Z) ∨
            ∃ t ∈ 𝒯, t ≤ Real.log Q ∧ Real.log Q
              < parametricStepRatio R.toRothParams N d s p ε A * t) := by
    intro p
    by_cases hp : 0 < p ∧ p < N
    · obtain ⟨𝒮, h1, h2, Q₀, h3, h3', h4⟩ := exists_forall_mem_interval_approxSpan_le R hLInf
        hLFin hε hc hA hs (k := N - p) (p := p) (by omega) (by omega) hp.1
      refine ⟨𝒮, h1, h2, Q₀, h3, by simp only [hp, and_self, ↓reduceIte, h3'],
        fun Q₀' hQ₀' ↦ ?_⟩
      obtain ⟨𝒯, h5, h6, h7⟩ := h4 Q₀' hQ₀'
      exact ⟨𝒯, h5, h6, fun _ _ ↦ h7⟩
    · exact ⟨∅, by simp, by simp, 1, one_pos, by simp only [hp, ↓reduceIte],
        fun _ _ ↦ ⟨∅, by simp, by simp, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hp⟩⟩
  choose 𝒮 h𝒮card h𝒮top Q₀p hQ₀p hQ₀peq 𝒯p h𝒯pcard h𝒯pge h𝒯pint using hfam
  set T : Finset (Submodule K (ι → K)) := insert ⊥ ((Finset.range N).biUnion 𝒮) with hT
  set a : ℝ := rankThreshold Sfin L ε with ha
  have ha0 : 0 < a := by
    rw [ha, rankThreshold]
    positivity
  set Q₀ : ℝ := max 1 (max (Real.log a) (∑ p ∈ Finset.range N, Q₀p p)) with hQ₀
  refine ⟨T, ?_, ?_, Q₀, lt_of_lt_of_le one_pos (le_max_left _ _), ?_, fun Q₀' hQ₀' ↦ ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    rw [parametricSubspaceCount, add_comm 1]
    exact Nat.add_le_add_right
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ ↦ h𝒮card p)) 1
  · intro W hW
    rcases Finset.mem_insert.1 hW with rfl | hW
    · exact bot_ne_top
    · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hW
      exact h𝒮top p W hp
  · rw [hQ₀, parametricThreshold]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun p hp ↦ ?_))
    rw [hQ₀peq p]
    by_cases h0 : 0 < p
    · have hpN : p < N := Finset.mem_range.1 hp
      simp only [h0, hpN, and_self, ↓reduceIte]
    · simp only [h0, false_and, ↓reduceIte]
  have hQ₀1 : 1 ≤ Q₀' := (le_max_left _ _).trans hQ₀'
  have hQ₀a : Real.log a ≤ Q₀' := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ₀'
  have hQ₀p' : ∀ p ∈ Finset.range N, Q₀p p ≤ Q₀' := fun p hp ↦
    (Finset.single_le_sum (f := Q₀p) (fun p _ ↦ (hQ₀p p).le) hp).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hQ₀'))
  set 𝒯 : Finset ℝ := (Finset.range N).biUnion fun p ↦
    𝒯p p (max Q₀' (Q₀p p)) (le_max_right _ _) with h𝒯
  refine ⟨𝒯, ?_, fun t ht ↦ ?_, fun Q hQ1 hQlog ↦ ?_⟩
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ ↦ h𝒯pcard p _ _)
  · obtain ⟨p, -, htp⟩ := Finset.mem_biUnion.1 ht
    exact (le_max_left _ _).trans (h𝒯pge p _ _ t htp)
  have hQ0 : (0 : ℝ) < Q := lt_trans one_pos hQ1
  have hrank := finrank_approxSpan_lt_of_rankThreshold_le hLInf hLFin hε hc
    ((Real.log_le_log_iff ha0 hQ0).1 (hQ₀a.trans hQlog))
  have hDt : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hDt
  have hZl : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZl
  have hB₂ : (interior (approxBody L c Q)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
  set μ := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hμ
  have hμpos : ∀ j, j < N → 0 < μ j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz) hB₂
      (isBounded_approxBody hLInf c Q) hj
  rcases Nat.eq_zero_or_pos (finrank K (approxSpan Sfin L c Q)) with hR0 | hR1
  · refine Or.inl ⟨⊥, Finset.mem_insert_self _ _, fun z hz ↦ ?_⟩
    have hmem : z ∈ approxSpan Sfin L c Q := Submodule.subset_span hz
    rwa [Submodule.finrank_eq_zero.1 hR0] at hmem
  obtain ⟨k, hkR, hkN, hjump⟩ := exists_div_pow_le_inv (μ := μ)
    (R := finrank K (approxSpan Sfin L c Q)) (N := N) hR1 hrank hμpos
    ((successiveMinimum_approx_le_one_iff hLInf hLFin c hQ0 (by omega)).2 (by omega))
  obtain ⟨p, rfl⟩ : ∃ p, k = N - p := ⟨N - k, by omega⟩
  have hpN : p < N := by omega
  have hp0 : 0 < p := by omega
  have hpr : p ∈ Finset.range N := Finset.mem_range.2 hpN
  rcases h𝒯pint p _ _ hp0 hpN Q hQ1 (max_le hQlog ((hQ₀p' p hpr).trans hQlog)) _ rfl hR1 hkR
      hjump with ⟨Z, hZ, hle⟩ | ⟨t, ht, h1, h2⟩
  · exact Or.inl ⟨Z, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨p, hpr, hZ⟩),
      Submodule.span_le.1 hle⟩
  · refine Or.inr ⟨t, Finset.mem_biUnion.2 ⟨p, hpr, ht⟩, h1, h2.trans_le ?_⟩
    have ht0 : 0 ≤ t := by linarith [h𝒯pge p _ _ t ht, le_max_left Q₀' (Q₀p p)]
    refine mul_le_mul_of_nonneg_right ?_ ht0
    exact Finset.single_le_sum (f := fun p ↦ parametricStepRatio R.toRothParams N d s p ε A)
      (fun p _ ↦ (parametricStepRatio_pos R.toRothParams d s p (by omega) hε hA0).le) hpr







 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_forall_approxDomain_subset [Nontrivial ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight Sfin c < 0) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∃ W ∈ T, approxDomain Sfin L c Q ⊆ W := by
  obtain ⟨T, -, hT, Q₀, hQ₀, -, hint⟩ := exists_forall_mem_interval_approxDomain
    (SubspaceRoth.bombieriGubler K) hLInf hLFin (neg_pos.2 hc) (neg_neg _).ge le_rfl le_rfl
  obtain ⟨𝒯, -, h𝒯, hQint⟩ := hint Q₀ le_rfl
  set ρ := parametricRatio (SubspaceRoth.bombieriGubler.{u} K).toRothParams (Fintype.card ι)
    (finrank ℚ K) (formCount Sfin L) (-approxWeight Sfin c)
    (approxAbsWeight Sfin c)
  set X : ℝ := Q₀ + ∑ t ∈ 𝒯, |ρ * t| with hX
  have hsum0 : 0 ≤ ∑ t ∈ 𝒯, |ρ * t| := Finset.sum_nonneg fun t _ ↦ abs_nonneg _
  refine ⟨T, hT, Real.exp (X + 1), fun Q hQ ↦ ?_⟩
  have hQ0 : 0 < Q := (Real.exp_pos _).trans_le hQ
  have hlog : X + 1 ≤ Real.log Q := by rwa [Real.le_log_iff_exp_le hQ0]
  have hQ1 : 1 < Q := by
    rw [← Real.log_pos_iff hQ0.le]
    linarith
  rcases hQint Q hQ1 (by linarith) with h | ⟨t, ht, -, h2⟩
  · exact h
  · have h1 : ρ * t ≤ ∑ t ∈ 𝒯, |ρ * t| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun t ↦ |ρ * t|)
        (fun t _ ↦ abs_nonneg _) ht)
    linarith

end NumberField
end
end BaysSec_249

section BaysSec_250




 
























































 

 public section

open Height Module

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K]


 
set_option maxHeartbeats 800000 in
theorem iSup_eq_max_of_forall_eq_or {ι : Type*} [Finite ι] {i₀ i₁ : ι}
    (hall : ∀ i, i = i₀ ∨ i = i₁) (f : ι → ℝ) : ⨆ i, f i = max (f i₀) (f i₁) := by
  have : Nonempty ι := ⟨i₀⟩
  have hbdd : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le (le_ciSup hbdd i₀) (le_ciSup hbdd i₁))
  rcases hall i with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

 
set_option maxHeartbeats 800000 in
theorem mulHeight_eq_mulHeight_pair {ι : Type*} [Finite ι] {i₀ i₁ : ι}
    (hall : ∀ i, i = i₀ ∨ i = i₁) (x : ι → K) :
    mulHeight x = mulHeight ![x i₀, x i₁] := by
  have hsup : ∀ v : AbsoluteValue K ℝ,
      (⨆ i, v (x i)) = ⨆ j : Fin 2, v (![x i₀, x i₁] j) := by
    intro v
    rw [iSup_eq_max_of_forall_eq_or hall fun i ↦ v (x i),
      iSup_eq_max_of_forall_eq_or (i₀ := (0 : Fin 2)) (i₁ := 1) (fun j ↦ by omega)
        fun j ↦ v (![x i₀, x i₁] j)]
    simp
  rcases eq_or_ne x 0 with rfl | hx
  · have : ![(0 : K), 0] = 0 := by
      funext j
      fin_cases j <;> rfl
    simp [this]
  · have hx' : ![x i₀, x i₁] ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      rcases hall i with rfl | rfl
      · exact fun h ↦ hi (by simpa using congrFun h 0)
      · exact fun h ↦ hi (by simpa using congrFun h 1)
    rw [mulHeight_eq hx, mulHeight_eq hx']
    simp only [hsup]

 
set_option maxHeartbeats 800000 in
theorem mulHeight_eq_mulHeight₁_div {ι : Type*} [Finite ι] {i₀ i₁ : ι}
    (hall : ∀ i, i = i₀ ∨ i = i₁) (x : ι → K) :
    mulHeight x = mulHeight₁ (x i₁ / x i₀) := by
  rw [mulHeight₁_div_eq_mulHeight, mulHeight_eq_mulHeight_pair hall x, mulHeight_swap]

end Height

 
set_option maxHeartbeats 800000 in
theorem Finset.univ_eq_pair_of_forall_eq_or {ι : Type*} [Fintype ι] [DecidableEq ι] {i₀ i₁ : ι}
    (hall : ∀ i, i = i₀ ∨ i = i₁) : (Finset.univ : Finset ι) = {i₀, i₁} :=
  (Finset.eq_univ_of_forall fun i ↦ by
    rcases hall i with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)).symm

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι]





 
noncomputable def approxProd (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) : ℝ :=
  (∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult) *
    ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)

omit [NumberField F] in
 
set_option maxHeartbeats 800000 in
theorem approxProd_nonneg (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) :
    0 ≤ approxProd Sinf Sfin w L x := by
  have hfac : ∀ (v : AbsoluteValue K ℝ) (W : AbsoluteValue F ℝ),
      (0 : ℝ) ≤ ∏ i, W (L v i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := by
    intro v W
    exact Finset.prod_nonneg fun i _ ↦
      div_nonneg (W.nonneg _) (Real.iSup_nonneg fun j ↦ v.nonneg _)
  exact mul_nonneg (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hfac v.1 (w v.1)) _)
    (Finset.prod_nonneg fun v _ ↦ hfac v.1 (w v.1))


 
set_option maxHeartbeats 800000 in
theorem approxProd_smul (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) {c : K} (hc : c ≠ 0) :
    approxProd Sinf Sfin w L (c • x) = approxProd Sinf Sfin w L x := by
  have hfac : ∀ (v : AbsoluteValue K ℝ) (W : AbsoluteValue F ℝ), W.LiesOver v →
      (∏ i, W (L v i fun j ↦ algebraMap K F ((c • x) j)) / ⨆ j, v ((c • x) j))
        = ∏ i, W (L v i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := by
    intro v W hW
    have : W.LiesOver v := hW
    have hcv : 0 < v c := v.pos hc
    have hnum : ∀ i, W (L v i fun j ↦ algebraMap K F ((c • x) j))
        = v c * W (L v i fun j ↦ algebraMap K F (x j)) := by
      intro i
      have harg : (fun j ↦ algebraMap K F ((c • x) j))
          = algebraMap K F c • fun j ↦ algebraMap K F (x j) := by
        funext j
        simp
      rw [harg, map_smul, smul_eq_mul, map_mul,
        AbsoluteValue.apply_algebraMap_of_liesOver (v := v) W c]
    have hden : (⨆ j, v ((c • x) j)) = v c * ⨆ j, v (x j) := by
      have : ∀ j, v ((c • x) j) = v c * v (x j) := fun j ↦ by
        simp [smul_eq_mul, map_mul]
      simp only [this]
      exact Real.mul_iSup_of_nonneg (v.nonneg c) _ |>.symm
    simp only [hnum, hden]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [mul_div_mul_left _ _ hcv.ne']
  rw [approxProd, approxProd]
  congr 1
  · exact Finset.prod_congr rfl fun v hv ↦
      congrArg (fun t : ℝ ↦ t ^ v.mult) (hfac v.1 (w v.1) (hwInf v hv))
  · exact Finset.prod_congr rfl fun v hv ↦ hfac v.1 (w v.1) (hwFin v hv)

omit [NumberField F] [Fintype ι] in


 
set_option maxHeartbeats 800000 in
theorem det_ne_zero_of_linearIndependent [Finite ι] {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (hall : ∀ i, i = i₀ ∨ i = i₁) {L : ι → Dual F (ι → F)} (hL : LinearIndependent F L)
    {a b : ι → F} (hab : ∀ i, ∀ y : ι → F, L i y = a i * y i₀ + b i * y i₁) :
    a i₀ * b i₁ - a i₁ * b i₀ ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  intro hd
  have key : ∀ c₀ c₁ : F, (∀ y : ι → F, c₀ * L i₀ y + c₁ * L i₁ y = 0) → c₀ = 0 ∧ c₁ = 0 := by
    intro c₀ c₁ hrel
    set g : ι → F := fun i ↦ if i = i₀ then c₀ else c₁ with hg
    have hg₀ : g i₀ = c₀ := by rw [hg]; exact ite_eq_left rfl
    have hg₁ : g i₁ = c₁ := by rw [hg]; exact ite_eq_right (Ne.symm hne)
    have hsum : ∑ i, g i • L i = 0 := by
      refine LinearMap.ext fun y ↦ ?_
      rw [LinearMap.sum_apply, LinearMap.zero_apply,
        Finset.univ_eq_pair_of_forall_eq_or hall, Finset.sum_pair hne]
      simp only [LinearMap.smul_apply, smul_eq_mul, hg₀, hg₁]
      exact hrel y
    have hzero := Fintype.linearIndependent_iff.mp hL g hsum
    exact ⟨hg₀ ▸ hzero i₀, hg₁ ▸ hzero i₁⟩
  by_cases hb : b i₀ = 0 ∧ b i₁ = 0
  · obtain ⟨ha₁, ha₀⟩ := key (a i₁) (-a i₀) fun y ↦ by
      rw [hab i₀ y, hab i₁ y, hb.1, hb.2]
      ring
    have ha₀' : a i₀ = 0 := by
      have := neg_eq_zero.mp ha₀
      exact this
    refine hL.ne_zero i₀ (LinearMap.ext fun y ↦ ?_)
    rw [hab i₀ y, ha₀', hb.1, LinearMap.zero_apply]
    ring
  · obtain ⟨hb₁, hb₀⟩ := key (b i₁) (-b i₀) fun y ↦ by
      rw [hab i₀ y, hab i₁ y]
      have : b i₁ * (a i₀ * y i₀ + b i₀ * y i₁) + -b i₀ * (a i₁ * y i₀ + b i₁ * y i₁)
          = (a i₀ * b i₁ - a i₁ * b i₀) * y i₀ := by ring
      rw [this, hd, zero_mul]
    exact hb ⟨neg_eq_zero.mp hb₀, hb₁⟩



 
set_option maxHeartbeats 800000 in
theorem onePointApprox_min_le_localFactor {u : AbsoluteValue K ℝ} (W : AbsoluteValue F ℝ)
    [W.LiesOver u] {i₀ i₁ : ι} (hne : i₀ ≠ i₁) (hall : ∀ i, i = i₀ ∨ i = i₁)
    {L : ι → Dual F (ι → F)} {a b : ι → F}
    (hab : ∀ i, ∀ y : ι → F, L i y = a i * y i₀ + b i * y i₁)
    (hd : a i₀ * b i₁ - a i₁ * b i₀ ≠ 0) {x : ι → K} (hx : x i₀ ≠ 0) :
    min (W.onePointApprox (OnePoint.formRoot (a i₀) (b i₀)) (algebraMap K F (x i₁ / x i₀)))
        (W.onePointApprox (OnePoint.formRoot (a i₁) (b i₁)) (algebraMap K F (x i₁ / x i₀)))
      ≤ (W.formConst (a i₀) (b i₀) + W.formConst (a i₁) (b i₁))
          * ((W (a i₀) + W (a i₁) + W (b i₀) + W (b i₁)) / W (a i₀ * b i₁ - a i₁ * b i₀))
        * ∏ i, W (L i fun j ↦ algebraMap K F (x j)) / ⨆ j, u (x j) := by
  classical
  set β : F := algebraMap K F (x i₁ / x i₀) with hβ
  have hux : 0 < u (x i₀) := u.pos hx
  have hx' : algebraMap K F (x i₀) ≠ 0 := fun h ↦
    hx ((algebraMap K F).injective (by rw [h, map_zero]))
  have hmap : algebraMap K F (x i₁) = algebraMap K F (x i₀) * β := by
    rw [hβ, map_div₀]
    field_simp
  have hWβ : W β = u (x i₁) / u (x i₀) := by
    rw [hβ, AbsoluteValue.apply_algebraMap_of_liesOver (v := u) W, map_div₀]
  have hden : (⨆ j, u (x j)) = u (x i₀) * max 1 (W β) := by
    rw [Height.iSup_eq_max_of_forall_eq_or hall fun j ↦ u (x j), hWβ,
      mul_max_of_nonneg _ _ hux.le, mul_one, mul_div_cancel₀ _ hux.ne']
  have hfac : ∀ i, W (L i fun j ↦ algebraMap K F (x j)) / ⨆ j, u (x j)
      = W (a i + b i * β) / max 1 (W β) := by
    intro i
    have hval : (L i fun j ↦ algebraMap K F (x j))
        = algebraMap K F (x i₀) * (a i + b i * β) := by
      rw [hab i, hmap]
      ring
    rw [hval, map_mul, AbsoluteValue.apply_algebraMap_of_liesOver (v := u) W, hden,
      mul_div_mul_left _ _ hux.ne']
  rw [Finset.univ_eq_pair_of_forall_eq_or hall, Finset.prod_pair hne, hfac i₀, hfac i₁]
  exact W.onePointApprox_min_le hd β

end NumberField

 



 
example {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {ι : Type*} [Fintype ι] (Sinf : Finset (NumberField.InfinitePlace K))
    (Sfin : Finset (NumberField.FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) {c : K} (hc : c ≠ 0) :
    NumberField.approxProd Sinf Sfin w L (c • x) = NumberField.approxProd Sinf Sfin w L x :=
  NumberField.approxProd_smul Sinf Sfin w hwInf hwFin L x hc

 
example {K : Type*} [Field K] [AdmissibleAbsValues K] (β : K) :
    mulHeight (![1, β] : Fin 2 → K) = mulHeight₁ β := by
  rw [Height.mulHeight_eq_mulHeight₁_div (i₀ := 0) (i₁ := 1)
    (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1)]
  simp




 
example {K : Type*} [Field K] [AdmissibleAbsValues K] (y : K) :
    mulHeight (![0, y] : Fin 2 → K) = 1 := by
  rw [Height.mulHeight_eq_mulHeight₁_div (i₀ := 0) (i₁ := 1)
    (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1)]
  simp
end
end BaysSec_250

section BaysSec_251




 








































































 

 public section

open Height IsDedekindDomain Module

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι]






 
noncomputable def affineProd (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) : ℝ :=
  (∏ v : InfinitePlace K, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j))) ^ v.mult) *
    ∏ v ∈ S, ∏ i, w (FinitePlace.mk v).1
      (L (FinitePlace.mk v).1 i fun j ↦ algebraMap K F (x j))

omit [NumberField F] in
 
set_option maxHeartbeats 800000 in
theorem affineProd_nonneg (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) :
    0 ≤ affineProd S w L x :=
  mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _) _)
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _)


 
set_option maxHeartbeats 800000 in
theorem FinitePlace.mk_injective :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 K) → FinitePlace K) :=
  Function.LeftInverse.injective FinitePlace.maximalIdeal_mk

omit [NumberField F] in
open scoped Classical in


 
set_option maxHeartbeats 800000 in
theorem affineProd_eq_approxProd_mul (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) {x : ι → K} (hx : x ≠ 0) :
    affineProd S w L x = approxProd Finset.univ (S.image FinitePlace.mk) w L x *
      ((∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) *
        ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i)) ^ Fintype.card ι := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ i, v (x i) := fun v ↦
    lt_of_lt_of_le (v.pos hi₀) (le_ciSup_of_le (Finite.bddAbove_range _) i₀ le_rfl)
  have hloc : ∀ (d : ℝ) (W : AbsoluteValue F ℝ) (M : ι → Dual F (ι → F)),
      (∏ i, W (M i fun j ↦ algebraMap K F (x j)) / d)
        = (∏ i, W (M i fun j ↦ algebraMap K F (x j))) / d ^ Fintype.card ι := fun d W M ↦ by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  have himg : ∀ f : FinitePlace K → ℝ,
      ∏ v ∈ S.image FinitePlace.mk, f v = ∏ v ∈ S, f (FinitePlace.mk v) :=
    fun f ↦ Finset.prod_image fun a _ b _ h ↦ FinitePlace.mk_injective h
  have hApos : (0 : ℝ) < ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult :=
    Finset.prod_pos fun v _ ↦ pow_pos (hpos v.1) _
  have hBpos : (0 : ℝ) < ∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i) :=
    Finset.prod_pos fun v _ ↦ hpos (FinitePlace.mk v).1
  have hinf : (∏ v : InfinitePlace K,
        (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult)
      = (∏ v : InfinitePlace K, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j))) ^ v.mult)
        / (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ Fintype.card ι := by
    simp only [hloc, div_pow]
    rw [Finset.prod_div_distrib, ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun v _ ↦ by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hfin : (∏ v ∈ S, ∏ i, w (FinitePlace.mk v).1
        (L (FinitePlace.mk v).1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, FinitePlace.mk v (x j))
      = (∏ v ∈ S, ∏ i, w (FinitePlace.mk v).1
          (L (FinitePlace.mk v).1 i fun j ↦ algebraMap K F (x j)))
        / (∏ v ∈ S, ⨆ i, FinitePlace.mk v (x i)) ^ Fintype.card ι := by
    simp only [hloc]
    rw [Finset.prod_div_distrib, ← Finset.prod_pow]
  rw [approxProd, himg, hinf, hfin, affineProd, div_mul_div_comm, mul_pow, div_mul_cancel₀]
  exact (mul_pos (pow_pos hApos _) (pow_pos hBpos _)).ne'

omit [NumberField F] in
omit [NumberField F] in
open scoped Classical in


 
set_option maxHeartbeats 800000 in
theorem approxProd_le_of_affineProd_le (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) {x : ι → K} (hx : x ≠ 0)
    (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) {ε : ℝ}
    (h : affineProd S w L x ≤ mulHeight x ^ (-ε)) :
    approxProd Finset.univ (S.image FinitePlace.mk) w L x
      ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) := by
  have hH0 : (0 : ℝ) < mulHeight x := lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight x)
  have hnn : 0 ≤ approxProd Finset.univ (S.image FinitePlace.mk) w L x :=
    approxProd_nonneg _ _ _ _ _
  have hstep : approxProd Finset.univ (S.image FinitePlace.mk) w L x * mulHeight x ^ Fintype.card ι
      ≤ mulHeight x ^ (-ε) := by
    refine le_trans ?_ (le_trans (le_of_eq (affineProd_eq_approxProd_mul S w L hx).symm) h)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hH0.le (mulHeight_le_prod_of_forall_mem_integer S hx hxS) _) hnn
  rwa [show -(Fintype.card ι : ℝ) - ε = -ε - (Fintype.card ι : ℝ) by ring, Real.rpow_sub hH0,
    Real.rpow_natCast, le_div_iff₀ (pow_pos hH0 _)]

omit [NumberField F] in
omit [NumberField F] in
open scoped Classical in



 
set_option maxHeartbeats 800000 in
theorem affineProd_le_iff_of_isPrimitive (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) {x : ι → K}
    (hprim : (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive x) {ε : ℝ} :
    affineProd S w L x ≤ mulHeight x ^ (-ε) ↔
      approxProd Finset.univ (S.image FinitePlace.mk) w L x
        ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) := by
  have hH0 : (0 : ℝ) < mulHeight x := lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight x)
  have heq : affineProd S w L x
      = approxProd Finset.univ (S.image FinitePlace.mk) w L x * mulHeight x ^ Fintype.card ι := by
    rw [affineProd_eq_approxProd_mul S w L hprim.ne_zero,
      ← mulHeight_eq_prod_of_isPrimitive S hprim]
  rw [heq, show -(Fintype.card ι : ℝ) - ε = -ε - (Fintype.card ι : ℝ) by ring, Real.rpow_sub hH0,
    Real.rpow_natCast, le_div_iff₀ (pow_pos hH0 _)]

end NumberField
end
end BaysSec_251
