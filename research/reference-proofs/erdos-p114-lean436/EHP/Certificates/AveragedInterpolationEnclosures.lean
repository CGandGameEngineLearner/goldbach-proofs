module

public import EHP.Certificates.AveragedInterpolationData
public import EHP.FiniteEnclosedInterpolation
public import EHP.AveragedInterpolationCounts
public import EHP.RootEnumeration

@[expose] public section
noncomputable section
open Polynomial Complex Finset Set Metric MeasureTheory

namespace EHP.Certificates.AveragedInterpolationRow

/-- Bounds for the roots of the normalized derivative and for all coefficients
recoverable from that derivative. Roots are counted with multiplicity. -/
theorem rootData (w : AveragedInterpolationRow) (n : ℕ) (hw : w.validBounds n)
    (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F) (hd : F.natDegree=n)
    (ξ : Fin (monicIteratedDerivative F w.k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F w.k).roots)
    (hδ : lineDeficit F≤4/5) :
    (∑ i, ξ i)=0 ∧ (∀ i, ‖ξ i‖≤w.A) ∧ (∑ i, ‖ξ i‖)≤w.mass ∧
    (∑ i, ‖ξ i‖^2)≤w.secondMoment n ∧
    ∀ i, i≤n-w.k → ‖(monicIteratedDerivative F w.k).coeff (n-w.k-i)‖≤w.root i ∧
      ‖(polynomialHighPart F w.k).coeff (n-i)‖≤w.high n i := by
  obtain ⟨hn,hk,hkn,hA,_,_,_,_,_,_,_,hcap,_,hg₀,hg₁,hrec,_⟩ := hw
  have hA' : (0:ℝ)<w.A := by exact_mod_cast hA
  have hcap' := Rat.cast_le (K:=ℝ) |>.mpr hcap
  push_cast at hcap'
  have he := finite_enclosed_root_energy F hF hc n w.k hd hn hk hkn ξ hξ w.A hA' hcap' hδ
  have hm : (monicIteratedDerivative F w.k).natDegree=n-w.k := by
    rw [monicIteratedDerivative_natDegree F hF w.k (by omega),hd]
  obtain ⟨hcent,hS,h₂,hg⟩ := finite_enclosed_high_coefficients F hF hc n w.k hd hkn ξ hξ w.A hA' he
    (fun j => (w.root j:ℝ)) (by exact_mod_cast hg₀) (by exact_mod_cast hg₁) (by
      intro i hi him
      obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
      have hh := Rat.cast_le (K:=ℝ) |>.mpr (hrec (⟨j,by omega⟩ : Fin (n-w.k-1)))
      push_cast [Rat.cast_min,apply_ite,←Nat.choose_eq_fast_choose] at hh
      simpa only [mul_ite,Nat.cast_add,Nat.cast_ofNat] using hh)
  refine ⟨hcent,(ordered_root_radii (by omega) ξ hcent _ hA' he).1,?_,?_,?_⟩
  · simpa [mass] using hS
  · simpa [secondMoment,mass] using h₂
  · intro i hi
    simpa [high,←Nat.choose_eq_fast_choose] using hg i hi

/-- Each of the disk estimates used by the rational checker gives a bound
for the normalized derivative at every point of the interpolation rectangle. -/
theorem derivative_disk_bound (w : AveragedInterpolationRow) (n : ℕ) (hw : w.validBounds n)
    (G : ℂ[X]) (hG : G.Monic) (hm : G.natDegree=n-w.k)
    (ξ : Fin G.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=G.roots)
    (hcent : ∑ i,ξ i=0) (hS : (∑ i,‖ξ i‖)≤w.mass) (h₂ : (∑ i,‖ξ i‖^2)≤w.secondMoment n)
    (hg : ∀ i, i≤n-w.k → ‖G.coeff (n-w.k-i)‖≤w.root i)
    (z : ℂ) (hz : ‖z‖≤Real.sqrt ((w.s:ℝ)^2+(w.H:ℝ)^2)) : ‖G.eval z‖≤w.B := by
  obtain ⟨_,_,hkn,_,_,_,_,_,_,hv,hB,_,_,_,_,_,hrad,hdisk,_⟩ := hw
  have hv' : (0:ℝ)≤w.v := by exact_mod_cast hv
  have hB' : (0:ℝ)≤w.B := by exact_mod_cast hB
  have hrad' := Rat.cast_le (K:=ℝ) |>.mpr hrad
  push_cast at hrad'
  have h := finite_monic_root_disk_growth G hG (by omega) ξ hξ hcent w.v w.mass (w.secondMoment n)
    hv' hS h₂ (fun i => (w.root i:ℝ)) (by rwa [hm]) z (hz.trans ((Real.sqrt_le_iff).mpr ⟨hv',hrad'⟩))
  rw [hm] at h
  rcases hdisk with h₁|h₂'|h₃
  · have h₁' := Rat.cast_le (K:=ℝ) |>.mpr h₁
    push_cast at h₁'
    exact h.trans ((min_le_left _ _).trans h₁')
  · have h₂r := Rat.cast_le (K:=ℝ) |>.mpr h₂'
    push_cast at h₂r
    apply (h.trans ((min_le_right _ _).trans (min_le_left _ _))).trans
    simpa [mass] using h₂r
  · have h₃r := Rat.cast_le (K:=ℝ) |>.mpr h₃
    push_cast at h₃r
    apply (h.trans ((min_le_right _ _).trans (min_le_right _ _))).trans
    have hpos : (0:ℝ)≤w.secondMoment n := (sum_nonneg (fun i _ => sq_nonneg ‖ξ i‖)).trans h₂
    apply (sq_le_sq₀ (pow_nonneg (Real.sqrt_nonneg _) _) hB').mp
    rw [←pow_mul,mul_comm (n-w.k) 2,pow_mul,Real.sq_sqrt (by positivity)]
    simpa [secondMoment,mass] using h₃r

/-- The verified angular mean yields one admissible direction for every
derivative order at once. -/
theorem parallel_counts (w : AveragedInterpolationRow) (n : ℕ) (hw : w.validBounds n)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n)
    (ξ : Fin (monicIteratedDerivative F w.k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F w.k).roots)
    (hS : (∑ i,‖ξ i‖)≤w.mass) (hδ : lineDeficit F≤4/5) :
    ∃ θ : ℝ, ∃ E : Set ℝ, E⊆Ioo 0 (w.H:ℝ) ∧ ENNReal.ofReal ((w.γ:ℝ)*w.H)≤volume E ∧
      ∀ h∈E, ∀ j<w.k, w.M+j≤realRootCountIn
        (derivative^[j] (realSlice F (Complex.exp ((θ:ℂ)*I)) h)) (Icc (-(w.s:ℝ)) w.s) := by
  obtain ⟨hn,_,hkn,hA,hs,hH,hγ,hγ₁,_,_,_,_,hcount,_⟩ := hw
  let m := n-w.k
  let C := ((m:ℝ)*(w.H:ℝ)^2/(w.s:ℝ)+2*(w.mass:ℝ)+4/5)/(157/50)
  have hs' : (0:ℝ)<w.s := by exact_mod_cast hs
  have hS' : (0:ℝ)≤w.mass := (sum_nonneg fun i _ => norm_nonneg (ξ i)).trans hS
  have hC : 0<C := by dsimp only [C]; positivity
  apply finite_averaged_interpolation_counts F hF (by omega) w.k w.M (by omega) ξ hξ w.s w.H w.γ C
    hs' (by exact_mod_cast hH) (by exact_mod_cast hγ.le) (by exact_mod_cast hγ₁) hC
  · rw [hd]
    have hπ := mul_le_mul_of_nonneg_right Real.pi_gt_d2.le hC.le
    have he : (157/50)*C=(m:ℝ)*(w.H:ℝ)^2/(w.s:ℝ)+2*(w.mass:ℝ)+4/5 := by dsimp only [C]; ring
    have he' : (m:ℝ)*(2*(w.H:ℝ)^2/(w.s:ℝ))=2*((m:ℝ)*(w.H:ℝ)^2/(w.s:ℝ)) := by ring
    change (m:ℝ)*_+_+_≤_
    rw [he']
    linarith only [hπ,he,hS,hδ]
  · have hh := Rat.cast_lt (K:=ℝ) |>.mpr hcount
    push_cast at hh
    rw [hd]
    simpa [C,m,mass] using hh

end EHP.Certificates.AveragedInterpolationRow
