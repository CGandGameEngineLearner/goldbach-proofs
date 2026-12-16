module

public import EHP.LargeDerivativeRoots
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal

namespace EHP

theorem large_derivative_choice (n : ℕ) (hn : 256≤n) :
    let k := Nat.ceil (2*Real.sqrt (n:ℝ))
    0<k ∧ 256*k≤33*n ∧ 4*n≤k^2 ∧ 223≤n-k := by
  let k := Nat.ceil (2*Real.sqrt (n:ℝ))
  have hnR : (256:ℝ)≤n := by exact_mod_cast hn
  have hs := Real.sqrt_nonneg (n:ℝ)
  have hs2 := Real.sq_sqrt (show 0≤(n:ℝ) by positivity)
  have hs16 : (16:ℝ)≤Real.sqrt (n:ℝ) := by nlinarith
  have hlow : 2*Real.sqrt (n:ℝ)≤(k:ℝ) := Nat.le_ceil _
  have hupp : (k:ℝ)<2*Real.sqrt (n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hkR : (0:ℝ)<k := by linarith
  have hk : 0<k := by exact_mod_cast hkR
  have hratioR : 256*(k:ℝ)≤33*(n:ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs16)
      (show 0≤33*Real.sqrt (n:ℝ)+16 by positivity)]
  have hratio : 256*k≤33*n := by exact_mod_cast hratioR
  have hsquareR : 4*(n:ℝ)≤(k:ℝ)^2 := by nlinarith
  have hsquare : 4*n≤k^2 := by exact_mod_cast hsquareR
  have hdegree : 223≤n-k := by omega
  exact ⟨hk,hratio,hsquare,hdegree⟩

theorem large_degree_derivative_root_caps (F : ℂ[X]) (hF : F.Monic)
    (hc : IsCentered F) (hn : 256≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F
      (Nat.ceil (2*Real.sqrt (F.natDegree:ℝ)))).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F
      (Nat.ceil (2*Real.sqrt (F.natDegree:ℝ)))).roots)
    (w₀ u : ℂ) (hu : ‖u‖=1) (hD : affineLineDeficit F w₀ u≤(4/5:ℝ)) :
    (∀ j, ‖ξ j‖<(577/1000:ℝ)) ∧ (∑ j, ‖ξ j‖)<(229/100:ℝ) := by
  obtain ⟨hk,_,hsquare,hm⟩ := large_derivative_choice F.natDegree hn
  exact sampled_derivative_root_caps F hF hc hn _ hk hm hsquare ξ hξ w₀ u hu hD

end EHP
