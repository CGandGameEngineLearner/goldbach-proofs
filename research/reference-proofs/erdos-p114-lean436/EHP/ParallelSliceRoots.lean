module

public import EHP.ParallelSliceSelection
public import EHP.SliceRolle

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Set
open scoped ENNReal

namespace EHP

theorem parallelSliceCost_toReal {m : ℕ} (F : ℂ[X]) (hF : F.Monic)
    (ξ : Fin m → ℂ) (θ h : ℝ)
    (hdir : (Complex.exp ((θ : ℂ)*I)^F.natDegree).im ≠ 0) :
    (parallelSliceCost F ξ θ h).toReal =
      2*(rootsAboveHeight ξ θ h : ℝ) + F.natDegree -
        (realSlice F (Complex.exp ((θ : ℂ)*I)) h).roots.toFinset.card := by
  have hnon := realSlice_ne_zero F hF (Complex.exp_ne_zero _) h hdir
  rw [parallelSliceCost, polynomialAngularCount_zero_eq,
    polynomial_intersection_count_eq_root_card F θ h hnon, ← ENNReal.natCast_sub,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  rw [Nat.cast_sub (R:=ℝ) (sliceIntersection_count_le F (Complex.exp ((θ:ℂ)*I)) h)]
  ring

/-- Parallel slices of the *same* polynomial, with many distinct intersection
points on a specified source segment. Heights can be used pointwise, including
when the higher derivative has multiple roots. -/
theorem exists_parallel_slices_root_lower_bound (F : ℂ[X]) (hF : F.Monic)
    (hn : 0<F.natDegree) (k : ℕ) (hk : k≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = (monicIteratedDerivative F k).roots)
    (s H γ B : ℝ) (hs : 0<s) (hH : 0<H) (hγ : 0≤γ) (hγ1 : γ<1) (hB : 0<B)
    (hbudget : 2*(2*(∑ i,‖ξ i‖)+lineDeficit F) ≤ 2*Real.pi*B) :
    ∃ θ ∈ Icc (0:ℝ) (2*Real.pi), (Complex.exp ((θ:ℂ)*I)^F.natDegree).im≠0 ∧
      ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioo 0 H ∧ ENNReal.ofReal (γ*H) ≤ volume E ∧
        ∀ h∈E, ((F.natDegree-k : ℕ) : ℝ)*(2/Real.pi)*Real.arctan (s/H) -
          k - (∑ i,‖ξ i‖)/s - 1 - B/((1-γ)*H) ≤
          (realRootCountIn (realSlice F (Complex.exp ((θ:ℂ)*I)) h) (Icc (-s) s) : ℝ) := by
  classical
  obtain ⟨θ,hθ,hdir,E,hEm,hEs,hEv,hgood⟩ :=
    exists_parallel_slices_cost_le F hF hn ξ H γ B hH hγ hγ1 hB hbudget
  refine ⟨θ,hθ,hdir,E,hEm,hEs,hEv,?_⟩
  let u := Complex.exp ((θ:ℂ)*I)
  have hproj (z : ℂ) : (u⁻¹*z).im = normalProjection θ z := by
    simp only [u,normalProjection,neg_mul,Complex.exp_neg]
  intro h hh
  obtain ⟨hheight,hcost⟩ := hgood h hh
  obtain ⟨hh0,hhH⟩ := hEs hh
  have hupper := ENNReal.toReal_le_of_le_ofReal
    (div_nonneg hB.le (mul_nonneg (sub_nonneg.mpr hγ1.le) hH.le)) hcost
  rw [parallelSliceCost_toReal F hF ξ θ h hdir] at hupper
  have hroots := real_slice_inner_root_lower_bound F (monicIteratedDerivative F k) hF
    (monicIteratedDerivative_monic F hF k hk) k hk (F.natDegree.descFactorial k : ℝ)
    (by simpa using monicIteratedDerivative_identity F k hk) ξ hξ u
    (Complex.norm_exp_ofReal_mul_I θ) s h hs hh0 hdir (fun i => by
      rw [hproj]; exact hheight i)
  simp only [hproj,monicIteratedDerivative_natDegree F hF k hk] at hroots
  change 2*((Finset.univ.filter (fun i => h<normalProjection θ (ξ i))).card : ℝ) +
    F.natDegree - (realSlice F u h).roots.toFinset.card ≤ _ at hupper
  have hangle := Real.arctan_mono (div_le_div_of_nonneg_left hs.le hh0 hhH.le)
  have hscaled := mul_le_mul_of_nonneg_left hangle
    (show 0≤((F.natDegree-k : ℕ) : ℝ)*(2/Real.pi) by positivity)
  change _ ≤ (realRootCountIn (realSlice F u h) (Icc (-s) s) : ℝ)
  linarith only [hroots,hupper,hscaled]

end EHP
