module

public import EHP.AveragedSliceCost

@[expose] public section
noncomputable section
open Complex MeasureTheory Set Polynomial

namespace EHP

/-- One direction and a positive proportion of heights work simultaneously
for every derivative order below k. The parameter C bounds the angular
mean of the height integral, before division by the height interval. -/
theorem finite_averaged_interpolation_counts (F : ℂ[X]) (hF : F.Monic)
    (hn : 0<F.natDegree) (k M : ℕ) (hk : k≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (s H γ C : ℝ) (hs : 0<s) (hH : 0<H) (hγ : 0≤γ) (hγ₁ : γ<1) (hC : 0<C)
    (hbudget : ((F.natDegree-k:ℕ):ℝ)*(2*H^2/s)+4*(∑ i,‖ξ i‖)+2*lineDeficit F≤2*Real.pi*C)
    (hcount : (M:ℝ)-1<((F.natDegree-k:ℕ):ℝ)-k-1-C/((1-γ)*H)) :
    ∃ θ : ℝ, ∃ E : Set ℝ, E⊆Ioo 0 H ∧ ENNReal.ofReal (γ*H)≤volume E ∧
      ∀ h∈E, ∀ j<k, M+j≤realRootCountIn
        (derivative^[j] (realSlice F (Complex.exp ((θ:ℂ)*I)) h)) (Icc (-s) s) := by
  classical
  let cost := averagedSliceCost F ξ s
  have hm := measurable_averagedSliceCost F ξ s
  have hb := averagedSliceCost_integral_le F hF hn ξ s H hs hH
  have hdeg : ((monicIteratedDerivative F k).natDegree:ℝ)=((F.natDegree-k:ℕ):ℝ) :=
    congrArg Nat.cast (monicIteratedDerivative_natDegree F hF k hk)
  rw [hdeg] at hb
  have hbd := hb.trans (ENNReal.ofReal_le_ofReal hbudget)
  obtain ⟨θ,_,hdir,hθ⟩ := exists_direction_integral_le cost hm (2*Real.pi) H C
    (by positivity) hC.le _ (ae_slice_regular_direction F.natDegree hn) hbd
  have hden := mul_pos (sub_pos.mpr hγ₁) hH
  have hcm : Measurable (cost θ) := by
    simpa only [Function.uncurry,Function.comp_def] using! hm.comp
      (show Measurable (fun h : ℝ => (θ,h)) by fun_prop)
  obtain ⟨E,_,hE,hvol,hgood⟩ := exists_many_heights_le (cost θ) hcm H (C/((1-γ)*H)) γ hH
    (div_pos hC hden) hγ hγ₁.le (by simpa only [div_mul_cancel₀ _ hden.ne'] using hθ)
  let B := range (fun i => normalProjection θ (ξ i))
  have hB : volume B=0 := (Set.finite_range _).measure_zero volume
  refine ⟨θ,E\B,sdiff_subset.trans hE,by rwa [measure_sdiff_null hB],?_⟩
  intro h he j hj
  have hex (i) : normalProjection θ (ξ i)≠h := fun hi => he.2 ⟨i,hi⟩
  have hc := ENNReal.toReal_le_of_le_ofReal (div_nonneg hC.le hden.le) (hgood h he.1)
  change (averagedSliceCost F ξ s θ h).toReal≤_ at hc
  rw [averagedSliceCost_toReal F hF ξ s θ h hdir hex,hdeg] at hc
  let u := Complex.exp ((θ:ℂ)*I)
  have hroots := finite_slice_counts_from_phase F hF k hk ξ hξ u (Complex.norm_exp_ofReal_mul_I θ)
    h s hs hdir (fun i => by simpa [u,normalProjection,neg_mul,Complex.exp_neg] using hex i) j hj.le
  have ht : ((M+j:ℕ):ℝ)<(realRootCountIn (derivative^[j] (realSlice F u h)) (Icc (-s) s):ℝ)+1 := by
    push_cast
    dsimp only [u] at hroots ⊢
    linarith only [hcount,hc,hroots]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast ht)

end EHP
