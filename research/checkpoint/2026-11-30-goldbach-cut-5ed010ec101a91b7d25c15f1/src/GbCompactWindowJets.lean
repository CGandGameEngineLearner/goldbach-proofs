import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Bounded.Normed

namespace GoldbachCompactWindowJets

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff SchwartzMap BigOperators

abbrev BoundedWindow := BoundedContinuousFunction ℝ ℂ
abbrev JetProduct := ℕ → BoundedWindow

private noncomputable def integralTo (x : ℝ) : BoundedWindow →L[ℂ] ℂ :=
  ({ toFun F := ∫ t in (0:ℝ)..x, F t
     map_add' := fun F G => by
       exact intervalIntegral.integral_add (F.continuous.intervalIntegrable _ _)
         (G.continuous.intervalIntegrable _ _)
     map_smul' := fun c F => by
       exact intervalIntegral.integral_smul c (fun t => F t) } : BoundedWindow →ₗ[ℂ] ℂ).mkContinuous |x| (by
    intro F
    change ‖∫ t in (0:ℝ)..x, F t‖ ≤ |x| * ‖F‖
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
      (f := fun t => F t) (fun t _ => F.norm_coe_le_norm t)
    simpa only [sub_zero,mul_comm] using h)

private noncomputable def jetEval (n : ℕ) (x : ℝ) : JetProduct →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM (𝕜 := ℂ) x).comp (ContinuousLinearMap.proj n)

private noncomputable def jetDifference (n : ℕ) (x : ℝ) : JetProduct →L[ℂ] ℂ :=
  jetEval n x - jetEval n 0 - (integralTo x).comp (ContinuousLinearMap.proj (n+1))

/-- A smooth window and all its bounded derivatives, with closed compatibility conditions. -/
noncomputable def windowSpace (a b : ℝ) : Submodule ℂ JetProduct :=
  (⨅ n : ℕ, ⨅ x : ℝ, (jetDifference n x).ker) ⊓
    (⨅ x : {x : ℝ // x ∉ Icc a b}, (jetEval 0 x.val).ker)

theorem windowSpace_isClosed (a b : ℝ) : IsClosed (windowSpace a b : Set JetProduct) := by
  simp only [windowSpace,Submodule.coe_inf,Submodule.coe_iInf]
  exact (isClosed_iInter fun n => isClosed_iInter fun x => (jetDifference n x).isClosed_ker).inter
    (isClosed_iInter fun x => (jetEval 0 x.val).isClosed_ker)

noncomputable instance (a b : ℝ) : IsCompletelyMetrizableSpace (windowSpace a b) :=
  (windowSpace_isClosed a b).isCompletelyMetrizableSpace

theorem integral_compatibility {a b : ℝ} (F : windowSpace a b) (n : ℕ) (x : ℝ) :
    F.val n x - F.val n 0 = ∫ t in (0:ℝ)..x, F.val (n+1) t := by
  have h : F.val ∈ ⨅ n : ℕ, ⨅ x : ℝ, (jetDifference n x).ker := F.property.1
  simp only [Submodule.mem_iInf] at h
  exact sub_eq_zero.mp (show F.val n x - F.val n 0 - (∫ t in (0:ℝ)..x, F.val (n+1) t) = 0 from h n x)

theorem support_window {a b : ℝ} (F : windowSpace a b) :
    Function.support (fun x => F.val 0 x) ⊆ Icc a b := by
  intro x hx
  by_contra hn
  have h : F.val ∈ ⨅ x : {x : ℝ // x ∉ Icc a b}, (jetEval 0 x.val).ker := F.property.2
  simp only [Submodule.mem_iInf] at h
  exact hx (show F.val 0 x = 0 from h ⟨x,hn⟩)

theorem hasDerivAt_jet {a b : ℝ} (F : windowSpace a b) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => F.val n y) (F.val (n+1) x) x := by
  have hc := (F.val (n+1)).continuous
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he (y : ℝ) : (∫ t in (0:ℝ)..y, F.val (n+1) t) + F.val n 0 = F.val n y := by
    rw [← integral_compatibility F n y, sub_add_cancel]
  simpa only [he] using hi.add_const (F.val n 0)

theorem smooth_window {a b : ℝ} (F : windowSpace a b) :
    ContDiff ℝ ∞ (fun x => F.val 0 x) := by
  have h (m : ℕ) : ∀ n : ℕ, ContDiff ℝ (m : ℕ) (fun x => F.val n x) := by
    induction m with
    | zero =>
      intro n
      exact contDiff_zero.mpr (F.val n).continuous
    | succ m hm =>
      intro n
      rw [Nat.cast_succ,contDiff_succ_iff_deriv]
      refine ⟨fun x => (hasDerivAt_jet F n x).differentiableAt, ?_, ?_⟩
      · simp
      · have he : deriv (fun x => F.val n x) = fun x => F.val (n+1) x :=
          funext (fun x => (hasDerivAt_jet F n x).deriv)
        rw [he]
        exact hm (n+1)
  exact contDiff_iff_forall_nat_le.mpr (fun m _ => h m 0)

private noncomputable def schwartzDerivative (W : 𝓢(ℝ, ℂ)) (n : ℕ) : BoundedWindow :=
  BoundedContinuousFunction.ofNormedAddCommGroup (iteratedDeriv n W)
    ((W.smooth ⊤).continuous_iteratedDeriv n (by simp)) (SchwartzMap.seminorm ℝ 0 n W)
    (fun x => by simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm' ℝ 0 n W x)

noncomputable def fromSchwartz {a b : ℝ} (W : 𝓢(ℝ, ℂ)) (hW : Function.support W ⊆ Icc a b) : windowSpace a b := by
  refine ⟨schwartzDerivative W, ?_, ?_⟩
  · change schwartzDerivative W ∈ ⨅ n : ℕ, ⨅ x : ℝ, (jetDifference n x).ker
    simp only [Submodule.mem_iInf]
    intro n x
    change iteratedDeriv n W x - iteratedDeriv n W 0 -
      (∫ t in (0:ℝ)..x, iteratedDeriv (n+1) W t) = 0
    apply sub_eq_zero.mpr
    symm
    have hd : Differentiable ℝ (iteratedDeriv n W) :=
      (W.smooth ⊤).differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n)
    have hcont : Continuous (iteratedDeriv (n+1) W) := (schwartzDerivative W (n+1)).continuous
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => by rw [iteratedDeriv_succ]; exact (hd t).hasDerivAt)
      (hcont.intervalIntegrable _ _)
  · change schwartzDerivative W ∈ ⨅ x : {x : ℝ // x ∉ Icc a b}, (jetEval 0 x.val).ker
    simp only [Submodule.mem_iInf]
    intro x
    change iteratedDeriv 0 W x.val = 0
    rw [iteratedDeriv_zero]
    exact Function.notMem_support.mp (fun h => x.property (hW h))

theorem fromSchwartz_apply {a b : ℝ} (W : 𝓢(ℝ, ℂ)) (hW : Function.support W ⊆ Icc a b)
    (x : ℝ) : (fromSchwartz W hW).val 0 x = W x := by
  change iteratedDeriv 0 W x = W x
  rw [iteratedDeriv_zero]

theorem fromSchwartz_derivative_norm {a b : ℝ} (W : 𝓢(ℝ, ℂ))
    (hW : Function.support W ⊆ Icc a b) (n : ℕ) :
    ‖(fromSchwartz W hW).val n‖ ≤ SchwartzMap.seminorm ℝ 0 n W := by
  apply (BoundedContinuousFunction.norm_le (apply_nonneg _ _)).mpr
  intro x
  change ‖iteratedDeriv n W x‖ ≤ _
  simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm' ℝ 0 n W x

noncomputable def evalWindow (a b x : ℝ) : windowSpace a b →L[ℂ] ℂ :=
  (jetEval 0 x).comp (windowSpace a b).subtypeL

theorem evalWindow_apply {a b : ℝ} (x : ℝ) (F : windowSpace a b) :
    evalWindow a b x F = F.val 0 x := rfl

set_option maxHeartbeats 700000 in
/-- Pointwise bounded linear functionals on fixed-support smooth windows have a common finite seminorm bound. -/
theorem uniform_schwartz_bound {ι : Type*} (a b : ℝ) (L : ι → windowSpace a b →L[ℂ] ℂ)
    (hL : ∀ F : windowSpace a b, ∃ C : ℝ, ∀ i : ι, ‖L i F‖ ≤ C) :
    ∃ S : Finset (ℕ×ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ (W : 𝓢(ℝ, ℂ)) (hW : Function.support W ⊆ Icc a b) (i : ι),
        ‖L i (fromSchwartz W hW)‖ ≤ C * S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
  let P (i : ι) : Seminorm ℂ (windowSpace a b) := (normSeminorm ℂ ℂ).comp (L i).toLinearMap
  have hP : BddAbove (Set.range P) := Seminorm.bddAbove_range_iff.mpr (fun F => by
    obtain ⟨C,hC⟩ := hL F
    refine ⟨C,?_⟩
    intro u hu
    obtain ⟨i,hi⟩ := hu
    rw [← hi]
    exact hC i)
  have hp : Continuous (⇑(⨆ i, P i)) := by
    have he : (⇑(⨆ i, P i)) = (⨆ i, ⇑(P i)) := by
      funext F
      rw [Seminorm.iSup_apply hP, iSup_apply]
    rw [he]
    exact Seminorm.continuous_iSup P (fun i => continuous_norm.comp (L i).continuous) hP
  let Q : SeminormFamily ℂ JetProduct (Σ _ : ℕ, Unit) :=
    SeminormFamily.sigma (fun n => SeminormFamily.comp (fun _ : Unit => normSeminorm ℂ BoundedWindow)
      (LinearMap.proj n))
  have hQ : WithSeminorms Q := withSeminorms_pi (fun _ : ℕ => norm_withSeminorms ℂ BoundedWindow)
  obtain ⟨s,K,hK,hbound⟩ := Seminorm.bound_comp_of_isInducing hp hQ
    (f := (windowSpace a b).subtype) Topology.IsInducing.subtypeVal
  classical
  let T : Finset (ℕ×ℕ) := s.image (fun i => (0,i.1))
  have hKpos : 0 < (K:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hK)
  refine ⟨T,K,hKpos,?_⟩
  intro W hW i
  let F := fromSchwartz W hW
  have h₁ : P i F ≤ (⨆ i, P i) F := (le_ciSup hP i) F
  have h₂ : (⨆ i, P i) F ≤ (K:ℝ)*(s.sup Q) F.val := hbound F
  have h₃ : (s.sup Q) F.val ≤ T.sup (schwartzSeminormFamily ℝ ℝ ℂ) W := by
    apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
    intro n hn
    change ‖F.val n.1‖ ≤ _
    have hnt : ((0:ℕ), n.1) ∈ T := Finset.mem_image.mpr ⟨n,hn,rfl⟩
    have hp' : schwartzSeminormFamily ℝ ℝ ℂ ((0:ℕ), n.1) ≤
        T.sup (schwartzSeminormFamily ℝ ℝ ℂ) :=
      Finset.le_sup (f := schwartzSeminormFamily ℝ ℝ ℂ) hnt
    have hval := hp' W
    change SchwartzMap.seminorm ℝ 0 n.1 W ≤ _ at hval
    exact (fromSchwartz_derivative_norm W hW n.1).trans hval
  exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left h₃ hKpos.le))

set_option maxHeartbeats 700000 in
/-- A finite sum of evaluations at moving points inherits one seminorm bound after normalization. -/
theorem uniform_finite_evaluation_bound {ι α : Type*} (a b : ℝ)
    (terms : ι → Finset α) (arg : ι → α → ℝ) (coeff : ι → α → ℂ)
    (weight : ι → ℝ) (hWeight : ∀ i, 0 < weight i)
    (h : ∀ (W : ℝ → ℂ), Function.support W ⊆ Icc a b → ContDiff ℝ ∞ W →
      ∃ C : ℝ, ∀ i : ι, ‖∑ j ∈ terms i, coeff i j * W (arg i j)‖ ≤ C * weight i) :
    ∃ T : Finset (ℕ×ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ (W : 𝓢(ℝ, ℂ)), Function.support W ⊆ Icc a b → ∀ i : ι,
        ‖∑ j ∈ terms i, coeff i j * W (arg i j)‖ ≤
          C * T.sup (schwartzSeminormFamily ℝ ℝ ℂ) W * weight i := by
  let L (i : ι) : windowSpace a b →L[ℂ] ℂ :=
    ((weight i : ℂ)⁻¹) • ∑ j ∈ terms i, coeff i j • evalWindow a b (arg i j)
  have hEval (i : ι) (F : windowSpace a b) :
      ‖L i F‖ = ‖∑ j ∈ terms i, coeff i j * F.val 0 (arg i j)‖ / weight i := by
    simp [L,evalWindow_apply,smul_eq_mul,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (hWeight i).le,div_eq_mul_inv,mul_comm]
  have hL (F : windowSpace a b) : ∃ C : ℝ, ∀ i : ι, ‖L i F‖ ≤ C := by
    obtain ⟨C,hC⟩ := h (fun x => F.val 0 x) (support_window F) (smooth_window F)
    refine ⟨C,?_⟩
    intro i
    rw [hEval]
    exact (div_le_iff₀ (hWeight i)).mpr (hC i)
  obtain ⟨T,C,hC,hTC⟩ := uniform_schwartz_bound a b L hL
  refine ⟨T,C,hC,?_⟩
  intro W hW i
  have hh := hTC W hW i
  rw [hEval] at hh
  simp only [fromSchwartz_apply] at hh
  exact (div_le_iff₀ (hWeight i)).mp hh

#print axioms windowSpace_isClosed
#print axioms smooth_window
#print axioms uniform_schwartz_bound
#print axioms uniform_finite_evaluation_bound

end GoldbachCompactWindowJets
