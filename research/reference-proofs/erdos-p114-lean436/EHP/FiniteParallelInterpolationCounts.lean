module

public import EHP.FiniteDerivativeSliceCounts

@[expose] public section
noncomputable section
open Complex Polynomial Set MeasureTheory

namespace EHP

theorem segmentPhaseDrop_lower {m : ℕ} (ξ : Fin m → ℂ) (θ h s : ℝ)
    (hs : 0<s) (hh : 0<h) (hex : ∀ i, normalProjection θ (ξ i)≠h) :
    (m:ℝ)*(2/Real.pi)*Real.arctan (s/h) - (∑ i, ‖ξ i‖)/s -
      2*(rootsAboveHeight ξ θ h:ℝ) ≤ segmentPhaseDrop ξ (exp ((θ:ℂ)*I)) h s := by
  classical
  let u := exp ((θ:ℂ)*I)
  let ζ (i : Fin m) := u⁻¹*ξ i
  have him (i) : (ζ i).im=normalProjection θ (ξ i) := by
    simp only [ζ,u,normalProjection,neg_mul,Complex.exp_neg]
  have hn (i) : ‖ζ i‖=‖ξ i‖ := by simp [ζ,u]
  have hsum := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) =>
    horizontalRootArgument_loss (ζ i) s h hs hh (by rw [him]; exact hex i))
  have hind : (∑ i, if h<(ζ i).im then 2*Real.pi else 0)=
      2*Real.pi*(rootsAboveHeight ξ θ h:ℝ) := by
    simp only [him,rootsAboveHeight,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    ring
  have hnorm : (∑ i, Real.pi*‖ζ i‖/s)=Real.pi*(∑ i, ‖ξ i‖)/s := by
    simp only [hn,div_eq_mul_inv,←Finset.sum_mul,←Finset.mul_sum]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    hnorm,hind] at hsum
  apply (le_div_iff₀ Real.pi_pos).mpr
  change _≤∑ i, (horizontalRootArgument (ζ i) h (-s)-horizontalRootArgument (ζ i) h s)
  rw [Finset.sum_sub_distrib]
  convert hsum using 1
  field_simp [Real.pi_ne_zero,hs.ne']

/-- A sufficient scalar condition giving M+j distinct zeros of every
derivative of order j<k on the same segment on a set of good heights.
The angular estimate here is pointwise in height. -/
theorem finite_parallel_interpolation_counts (F : ℂ[X]) (hF : F.Monic) (hn : 0<F.natDegree)
    (k M : ℕ) (hk : k≤F.natDegree) (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (s H γ S L c : ℝ) (hs : 0<s) (hH : 0<H) (hγ : 0≤γ) (hγ₁ : γ<1) (hc : 0<c)
    (hS : (∑ i, ‖ξ i‖)≤S) (hL : lineDeficit F≤L) (hbudget : 2*S+L≤Real.pi*c)
    (hcount : (M:ℝ)-1 < ((F.natDegree-k:ℕ):ℝ)*(2/Real.pi)*Real.arctan (s/H)-
      k-1-S/s-c/((1-γ)*H)) :
    ∃ θ : ℝ, ∃ E : Set ℝ, E⊆Ioo 0 H ∧ ENNReal.ofReal (γ*H)≤volume E ∧
      ∀ h∈E, ∀ j<k, M+j≤realRootCountIn
        (derivative^[j] (realSlice F (exp ((θ:ℂ)*I)) h)) (Icc (-s) s) := by
  classical
  have hb : 2*(2*(∑ i, ‖ξ i‖)+lineDeficit F)≤2*Real.pi*c := by linarith only [hS,hL,hbudget]
  obtain ⟨θ,_,hdir,E,_,hsub,hvol,hgood⟩ :=
    exists_parallel_slices_cost_le F hF hn ξ H γ c hH hγ hγ₁ hc hb
  refine ⟨θ,E,hsub,hvol,?_⟩
  intro h hh j hj
  let u := exp ((θ:ℂ)*I)
  obtain ⟨hex,hcost⟩ := hgood h hh
  have h₀ := (hsub hh).1
  have hH' := (hsub hh).2
  have hangle := Real.arctan_mono (div_le_div_of_nonneg_left hs.le h₀ hH'.le)
  have hscaled := mul_le_mul_of_nonneg_left hangle
    (show 0≤((F.natDegree-k:ℕ):ℝ)*(2/Real.pi) by positivity)
  have hphase := segmentPhaseDrop_lower ξ θ h s hs h₀ hex
  have hdegree : ((monicIteratedDerivative F k).natDegree:ℝ)=((F.natDegree-k:ℕ):ℝ) := by
    exact_mod_cast monicIteratedDerivative_natDegree F hF k hk
  rw [hdegree] at hphase
  have hupper := ENNReal.toReal_le_of_le_ofReal
    (div_nonneg hc.le (mul_nonneg (sub_nonneg.mpr hγ₁.le) hH.le)) hcost
  rw [parallelSliceCost_toReal F hF ξ θ h hdir] at hupper
  have hroots := finite_slice_counts_from_phase F hF k hk ξ hξ u (Complex.norm_exp_ofReal_mul_I θ)
    h s hs hdir (fun i => by simpa [u,normalProjection,neg_mul,Complex.exp_neg] using hex i) j hj.le
  have hSS := div_le_div_of_nonneg_right hS hs.le
  have hnat : ((M+j:ℕ):ℝ)<(realRootCountIn (derivative^[j] (realSlice F u h)) (Icc (-s) s):ℝ)+1 := by
    push_cast
    dsimp only [u] at hroots ⊢
    linarith only [hcount,hscaled,hphase,hupper,hroots,hSS]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hnat)

end EHP
