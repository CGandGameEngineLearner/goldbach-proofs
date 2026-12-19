module

public import EHP.Certificates.AveragedInterpolation
public import EHP.ReverseCoefficientComparison

@[expose] public section
noncomputable section
open Polynomial Complex Finset Set Metric

namespace EHP.Certificates.AveragedInterpolationRow

private def modelCoeff (G : ℂ[X]) (m : ℕ) (a : ℚ) (i : ℕ) : ℂ :=
  if i≤m then G.coeff (m-i)*(a:ℂ)^i else 0

private theorem derivative_difference (w : AveragedInterpolationRow) (n : ℕ) (F : ℂ[X])
    (hd : F.natDegree=n) (_hk : 0<w.k) (hkn : w.k≤n) (a : ℚ)
    (hG : ∀ i, i≤n-w.k → ‖(monicIteratedDerivative F w.k).coeff (n-w.k-i)‖≤w.root i)
    (hcoef : ∀ j, 0<j → j<n → ‖F.coeff j‖≤w.coeffBound n j) (i : ℕ) (hi : i<n) :
    ‖modelCoeff (monicIteratedDerivative F w.k) (n-w.k) a i-F.derivative.coeff (n-1-i)/(n:ℂ)‖
      ≤w.dilationError n a i := by
  let G := monicIteratedDerivative F w.k
  let t : ℚ := ((n-i:ℕ):ℚ)/(n:ℚ)
  have ht : 0≤t := by dsimp [t]; positivity
  have ht₀ : ((t:ℚ):ℂ)=((n-i:ℕ):ℂ)/(n:ℂ) := by simp [t]
  have hdc : F.derivative.coeff (n-1-i)/(n:ℂ)=(t:ℂ)*F.coeff (n-i) := by
    rw [coeff_derivative,←Nat.cast_succ,show n-1-i+1=n-i by omega,
      show (n-1-i).succ=n-i by omega,ht₀]
    ring
  rw [hdc]
  by_cases him : i≤n-w.k
  · let q := (Nat.fast_choose n i:ℚ)/(Nat.fast_choose (n-w.k) i:ℚ)
    have hq : (q:ℂ)*G.coeff (n-w.k-i)=F.coeff (n-i) := by
      have h := monicIteratedDerivative_coefficient_ratio F w.k i (by omega) (by omega)
      simpa [q,G,hd,←Nat.choose_eq_fast_choose] using h
    change ‖modelCoeff G (n-w.k) a i-(t:ℂ)*F.coeff (n-i)‖≤_
    rw [modelCoeff,ite_eq_left him,←hq]
    have he : G.coeff (n-w.k-i)*(a:ℂ)^i-(t:ℂ)*((q:ℂ)*G.coeff (n-w.k-i))=
        -(G.coeff (n-w.k-i)*((t*q-a^i:ℚ):ℂ)) := by push_cast; ring
    rw [he,norm_neg,norm_mul,Complex.norm_ratCast]
    apply (mul_le_mul_of_nonneg_right (hG i him) (abs_nonneg _)).trans_eq
    simp only [dilationError,ite_eq_left him,Rat.cast_mul,Rat.cast_abs]
    rfl
  · rw [modelCoeff,ite_eq_right him,zero_sub,norm_neg,norm_mul,Complex.norm_ratCast,abs_of_nonneg
      (show (0:ℝ)≤t by exact_mod_cast ht)]
    have hh := mul_le_mul_of_nonneg_left (hcoef (n-i) (by omega) (by omega))
      (show (0:ℝ)≤t by exact_mod_cast ht)
    simpa only [dilationError,ite_eq_right him,Rat.cast_mul] using hh

/-- An alternative soundness theorem for rows where the lower powers of
the derivative are too large for domination by the leading monomial.
The comparison polynomial retains the phases of the higher derivative. -/
theorem product_line_deficit (w : AveragedInterpolationRow) (n : ℕ) (hw : w.validBounds n)
    (a : ℚ) (hproduct : w.productDominates n a) (hval : w.valueSumSmall n)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (hD : diam (criticalValues F)=2) : 4/5<lineDeficit F := by
  by_contra! hδ
  let G := monicIteratedDerivative F w.k
  let m := n-w.k
  obtain ⟨ξ,hξ⟩ := exists_root_enumeration G
  obtain ⟨hcent,hA,_,hP₂,hg⟩ := w.rootData n hw F hF hc hd ξ hξ hδ
  have hb := w.coefficient_bounds n hw F hF hc hd hδ
  have ⟨hn,hk,hkn,_,_,_,_,_,hr,_⟩ := hw
  obtain ⟨ha,hsep,herr⟩ := hproduct
  have hr' : (0:ℝ)<w.r := by exact_mod_cast hr
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hsep' := Rat.cast_le (K:=ℝ) |>.mpr hsep
  have herr' := Rat.cast_lt (K:=ℝ) |>.mpr herr
  push_cast at hsep' herr'
  let K := (1-((a:ℝ)/w.r*w.A)^2)*(1+((a:ℝ)/w.r*w.A)^2-((a:ℝ)/w.r)^2*w.secondMoment n)
  have hgm : G.natDegree=m := (monicIteratedDerivative_natDegree F hF w.k (by omega)).trans
    (by rw [hd])
  have hloc (z : ℂ) (hz : IsCriticalPoint F z) : ‖z‖<w.r := by
    apply root_radius_of_reverse_comparison F.derivative (n-1) (hd ▸ natDegree_derivative_le F)
      (n:ℂ) (modelCoeff G m a) (fun i => (w.dilationError n a i:ℝ)) w.r K hr'
      (fun i hi => derivative_difference w n F hd (by omega) (by omega) a (fun j hj => (hg j hj).1)
        hb i (by omega)) ?_ ?_ z hz
    · intro x hx
      have hx₀ := norm_pos_iff.mp (hr'.trans_le hx)
      have hp := dilated_root_product_lower ξ hcent (a:ℝ) w.r w.A (w.secondMoment n)
        ha'.le hr' hA hP₂ hsep' x hx
      have he := dilated_root_product_expansion G (monicIteratedDerivative_monic F hF w.k (by omega))
        ξ hξ (a:ℂ) x (by exact_mod_cast ha.ne') hx₀
      change K≤‖∏ i,(1-((a:ℂ)/x)*ξ i)‖ at hp
      rw [he,hgm] at hp
      rw [show n-1+1=n by omega]
      have hs : (∑ i∈range n, modelCoeff G m a i/x^i)=
          ∑ i∈range n, if i≤m then G.coeff (m-i)*(a:ℂ)^i/x^i else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i≤m <;> simp [modelCoeff,hi]
      rw [hs,sum_supported_prefix _ m n (by dsimp only [m]; omega)]
      exact hp
    · rw [show n-1+1=n by omega]
      exact herr'
  unfold valueSumSmall at hval
  have hy := Rat.cast_lt (K:=ℝ) |>.mpr hval
  push_cast at hy
  apply (ne_of_lt (critical_value_diameter_of_critical_radius F n (by omega) hd _ hb w.r hr' hloc ?_)) hD
  simpa only [Nat.cast_succ] using hy

end EHP.Certificates.AveragedInterpolationRow
