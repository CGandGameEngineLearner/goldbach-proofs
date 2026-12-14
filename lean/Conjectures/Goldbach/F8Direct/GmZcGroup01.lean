import Conjectures.Goldbach.F8Direct.GmZcGroup00

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.IEANTNGamma.Oscillation
section
namespace GammaSolution

open Complex

theorem summable_telescope {t : ℝ} (ht : 1 ≤ t) :
    Summable (fun k : ℕ ↦ (((k : ℝ) + t) * ((k : ℝ) + t + 1))⁻¹) := by
  have hcomp : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  refine Summable.of_norm_bounded_eventually_nat hcomp ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : (0 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < ((k : ℝ) + t) * ((k : ℝ) + t + 1) := by nlinarith
  rw [Real.norm_of_nonneg (by positivity), inv_eq_one_div, div_le_div_iff₀ hpos hsq]
  nlinarith

theorem tsum_telescope {t : ℝ} (ht : 1 ≤ t) :
    ∑' k : ℕ, (((k : ℝ) + t) * ((k : ℝ) + t + 1))⁻¹ = t⁻¹ := by
  set f : ℕ → ℝ := fun k ↦ ((k : ℝ) + t)⁻¹ with hf
  have hne : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + t := fun k ↦ by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hdiff : ∀ k : ℕ, f k - f (k + 1) = (((k : ℝ) + t) * ((k : ℝ) + t + 1))⁻¹ := by
    intro k
    have h1 : ((k : ℝ) + t) ≠ 0 := (hne k).ne'
    have h2 : (((k : ℕ) + 1 : ℕ) : ℝ) + t ≠ 0 := (hne (k + 1)).ne'
    simp only [hf]
    push_cast at h2 ⊢
    field_simp
    ring
  have hsum : Summable (fun k : ℕ ↦ f k - f (k + 1)) := by
    simpa only [hdiff] using summable_telescope ht
  have hlim : Filter.Tendsto f Filter.atTop (nhds 0) := by
    simp only [hf]
    exact Filter.Tendsto.inv_tendsto_atTop
      (Filter.tendsto_atTop_add_const_right _ t tendsto_natCast_atTop_atTop)
  have h := hasSum_sub_succ hsum hlim
  have hf0 : f 0 = t⁻¹ := by simp [hf]
  rw [hf0] at h
  simpa only [hdiff] using h.tsum_eq

theorem hasSum_comparison {t : ℝ} (ht : 1 ≤ t) (c : ℝ) :
    HasSum (fun k : ℕ ↦ c * (2 * (((k : ℝ) + t) * ((k : ℝ) + t + 1))⁻¹)) (c * (2 * t⁻¹)) := by
  have h : HasSum (fun k : ℕ ↦ (((k : ℝ) + t) * ((k : ℝ) + t + 1))⁻¹) t⁻¹ := by
    rw [← tsum_telescope ht]
    exact (summable_telescope ht).hasSum
  exact (h.mul_left 2).mul_left c

theorem gaussTerm_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    gaussTerm (a : ℂ) k - gaussTerm (b : ℂ) k
      = ((a : ℂ) - b) / (((k : ℂ) + a) * ((k : ℂ) + b)) := by
  have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : ((k : ℂ) + a) ≠ 0 := by
    intro h
    have : (k : ℝ) + a = 0 := by exact_mod_cast congrArg Complex.re h
    linarith
  have h2 : ((k : ℂ) + b) ≠ 0 := by
    intro h
    have : (k : ℝ) + b = 0 := by exact_mod_cast congrArg Complex.re h
    linarith
  simp only [gaussTerm]
  field_simp
  ring

theorem norm_gaussSum_sub_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : (n : ℝ) ≤ a) (hb : (n : ℝ) ≤ b) :
    ‖gaussSum (a : ℂ) - gaussSum (b : ℂ)‖ ≤ |a - b| * (2 / n) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hapos : (0 : ℝ) < a := by linarith
  have hbpos : (0 : ℝ) < b := by linarith
  have habs : (0 : ℝ) ≤ |a - b| := abs_nonneg _
  have hsa : ∀ m : ℕ, (a : ℂ) ≠ -m := fun m h ↦ by
    have h' : a = -(m : ℝ) := by exact_mod_cast h
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hsb : ∀ m : ℕ, (b : ℂ) ≠ -m := fun m h ↦ by
    have h' : b = -(m : ℝ) := by exact_mod_cast h
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith

  have hHS : HasSum (fun k ↦ gaussTerm (a : ℂ) k - gaussTerm (b : ℂ) k)
      (gaussSum (a : ℂ) - gaussSum (b : ℂ)) := by
    have h := (summable_gaussTerm hsa).hasSum.sub (summable_gaussTerm hsb).hasSum
    simpa only [gaussSum, add_sub_add_left_eq_sub] using h

  have hbound : ∀ k : ℕ, ‖gaussTerm (a : ℂ) k - gaussTerm (b : ℂ) k‖
      ≤ |a - b| * (2 * (((k : ℝ) + n) * ((k : ℝ) + n + 1))⁻¹) := by
    intro k
    have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hka : (0 : ℝ) < (k : ℝ) + a := by linarith
    have hkb : (0 : ℝ) < (k : ℝ) + b := by linarith
    have hknpos : (0 : ℝ) < (k : ℝ) + n := by linarith
    have hprod : (0 : ℝ) < ((k : ℝ) + a) * ((k : ℝ) + b) := mul_pos hka hkb
    have hnprod : (0 : ℝ) < ((k : ℝ) + n) * ((k : ℝ) + n + 1) := by positivity
    rw [gaussTerm_sub hapos hbpos k, norm_div, norm_mul]
    have hna : ‖((k : ℂ) + a)‖ = (k : ℝ) + a := by
      have hc : ((k : ℂ) + a) = (((k : ℝ) + a : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_of_nonneg hka.le]
    have hnb : ‖((k : ℂ) + b)‖ = (k : ℝ) + b := by
      have hc : ((k : ℂ) + b) = (((k : ℝ) + b : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_of_nonneg hkb.le]
    have hnum : ‖((a : ℂ) - b)‖ = |a - b| := by
      have hc : ((a : ℂ) - b) = ((a - b : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_eq_abs]
    rw [hna, hnb, hnum]
    have hcmp : 1 / (((k : ℝ) + a) * ((k : ℝ) + b))
        ≤ 2 / (((k : ℝ) + n) * ((k : ℝ) + n + 1)) := by
      rw [div_le_div_iff₀ hprod hnprod]
      nlinarith
    calc |a - b| / (((k : ℝ) + a) * ((k : ℝ) + b))
        = |a - b| * (1 / (((k : ℝ) + a) * ((k : ℝ) + b))) := by ring
      _ ≤ |a - b| * (2 / (((k : ℝ) + n) * ((k : ℝ) + n + 1))) :=
          mul_le_mul_of_nonneg_left hcmp habs
      _ = |a - b| * (2 * (((k : ℝ) + n) * ((k : ℝ) + n + 1))⁻¹) := by ring
  have hle := hHS.norm_le_of_bounded (hasSum_comparison hn1 |a - b|) hbound
  refine hle.trans_eq ?_
  field_simp

theorem abs_log_sub_log_le {n : ℝ} (hn : 0 < n) {a b : ℝ} (ha : n ≤ a) (hb : n ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / n := by

  have key : ∀ u v : ℝ, n ≤ u → n ≤ v → v ≤ u → Real.log u - Real.log v ≤ (u - v) / n := by
    intro u v hu hv hvu
    have hvpos : (0 : ℝ) < v := lt_of_lt_of_le hn hv
    have hupos : (0 : ℝ) < u := lt_of_lt_of_le hn hu
    rw [← Real.log_div hupos.ne' hvpos.ne']
    have h1 : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : u / v - 1 = (u - v) / v := by field_simp
    have h3 : (u - v) / v ≤ (u - v) / n := by gcongr
    linarith
  rcases le_total b a with h | h
  · have hlog : Real.log b ≤ Real.log a := Real.log_le_log (lt_of_lt_of_le hn hb) h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact key a b ha hb h
  · have hlog : Real.log a ≤ Real.log b := Real.log_le_log (lt_of_lt_of_le hn ha) h
    rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    exact key b a hb ha h

theorem abs_deriv_log_Gamma_sub_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : (n : ℝ) ≤ a) (hb : (n : ℝ) ≤ b) (hab : |a - b| ≤ 1) :
    |deriv (fun t ↦ Real.log (Real.Gamma t)) a - deriv (fun t ↦ Real.log (Real.Gamma t)) b|
      ≤ 3 / n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hapos : (0 : ℝ) < a := by linarith
  have hbpos : (0 : ℝ) < b := by linarith
  have h1 := abs_deriv_log_Gamma_sub_log_le hapos
  have h2 := abs_deriv_log_Gamma_sub_log_le hbpos
  have h3 := abs_log_sub_log_le hnpos ha hb
  have h1n : (1 : ℝ) / a ≤ 1 / n := by gcongr
  have h2n : (1 : ℝ) / b ≤ 1 / n := by gcongr
  have h3n : |a - b| / n ≤ 1 / n := by gcongr

  have t1 := abs_sub_le (deriv (fun t ↦ Real.log (Real.Gamma t)) a) (Real.log a)
    (deriv (fun t ↦ Real.log (Real.Gamma t)) b)
  have t2 := abs_sub_le (Real.log a) (Real.log b)
    (deriv (fun t ↦ Real.log (Real.Gamma t)) b)
  have t3 : |Real.log b - deriv (fun t ↦ Real.log (Real.Gamma t)) b|
      = |deriv (fun t ↦ Real.log (Real.Gamma t)) b - Real.log b| := abs_sub_comm _ _
  have hthree : (3 : ℝ) / n = 1 / n + 1 / n + 1 / n := by ring
  linarith

theorem norm_error_sub_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : (n : ℝ) ≤ a) (hb : (n : ℝ) ≤ b) (hab : |a - b| ≤ 1) :
    ‖(Complex.digamma (a : ℂ) - gaussSum (a : ℂ))
        - (Complex.digamma (b : ℂ) - gaussSum (b : ℂ))‖ ≤ 5 / n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hapos : (0 : ℝ) < a := by linarith
  have hbpos : (0 : ℝ) < b := by linarith

  have hsplit : (Complex.digamma (a : ℂ) - gaussSum (a : ℂ))
      - (Complex.digamma (b : ℂ) - gaussSum (b : ℂ))
      = (Complex.digamma (a : ℂ) - Complex.digamma (b : ℂ))
        - (gaussSum (a : ℂ) - gaussSum (b : ℂ)) := by ring

  have hpsi : ‖Complex.digamma (a : ℂ) - Complex.digamma (b : ℂ)‖ ≤ 3 / n := by
    rw [digamma_ofReal hapos, digamma_ofReal hbpos, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_deriv_log_Gamma_sub_le hn ha hb hab
  have hG : ‖gaussSum (a : ℂ) - gaussSum (b : ℂ)‖ ≤ 2 / n := by
    refine (norm_gaussSum_sub_le hn ha hb).trans ?_
    have hle : |a - b| * (2 / n) ≤ 1 * (2 / n) := by gcongr
    simpa using hle
  have hfive : (5 : ℝ) / n = 3 / n + 2 / n := by ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  linarith

end GammaSolution
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.IEANTNGamma.Periodic
section
namespace GammaSolution

theorem eq_zero_of_periodic_of_nat_of_oscillation {F : Type*} [NormedAddCommGroup F]
    {E : ℝ → F} {C : ℝ}
    (hper : ∀ x : ℝ, 0 < x → E (x + 1) = E x)
    (hnat : ∀ n : ℕ, E ((n : ℝ) + 1) = 0)
    (hosc : ∀ n : ℕ, 1 ≤ n → ∀ a b : ℝ, (n : ℝ) ≤ a → (n : ℝ) ≤ b → |a - b| ≤ 1 →
      ‖E a - E b‖ ≤ C / n)
    {x : ℝ} (hx : 0 < x) : E x = 0 := by

  have hshift : ∀ n : ℕ, ∀ y : ℝ, 0 < y → E (y + n) = E y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy
      have hyn : (0 : ℝ) < y + n := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hre : y + ((n + 1 : ℕ) : ℝ) = (y + (n : ℝ)) + 1 := by push_cast; ring
      rw [hre, hper (y + n) hyn, ih y hy]
  have key : ∀ n : ℕ, 1 ≤ n → ‖E x‖ ≤ C / n := by
    intro n hn
    set m : ℕ := ⌊x⌋₊ with hm
    have hmx : (m : ℝ) ≤ x := Nat.floor_le hx.le
    have hxm : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hnnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n

    have hEx : E x = E (x + n) := (hshift n x hx).symm
    have hzero : E (((m + n : ℕ) : ℝ) + 1) = 0 := hnat (m + n)
    have hle_a : (n : ℝ) ≤ x + n := by linarith
    have hle_b : (n : ℝ) ≤ ((m + n : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hclose : |(x + n) - (((m + n : ℕ) : ℝ) + 1)| ≤ 1 := by
      push_cast
      rw [abs_le]
      constructor <;> linarith
    have hb := hosc n hn (x + n) (((m + n : ℕ) : ℝ) + 1) hle_a hle_b hclose
    rwa [hzero, sub_zero, ← hEx] at hb

  have hlim : Filter.Tendsto (fun n : ℕ ↦ C / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  have hle : ‖E x‖ ≤ 0 :=
    ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ key n hn⟩)
  exact norm_le_zero_iff.mp hle

end GammaSolution
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.IEANTNGamma.RealIdentity
section
namespace GammaSolution

open Complex

noncomputable def gaussError (x : ℝ) : ℂ :=
  Complex.digamma (x : ℂ) - gaussSum (x : ℂ)

theorem ofReal_ne_neg_nat {x : ℝ} (hx : 0 < x) (m : ℕ) : (x : ℂ) ≠ -(m : ℂ) :=
  ofReal_ne_neg_natCast hx m

theorem gaussError_add_one {x : ℝ} (hx : 0 < x) : gaussError (x + 1) = gaussError x := by
  have hne := ofReal_ne_neg_nat hx
  have hcast : ((x + 1 : ℝ) : ℂ) = (x : ℂ) + 1 := by push_cast; ring
  have hx0 : (x : ℂ) ≠ 0 := by simpa using hne 0
  simp only [gaussError, hcast]
  rw [Complex.digamma_apply_add_one _ hne, gaussSum_add_one hne]
  ring

theorem gaussError_nat_add_one (n : ℕ) : gaussError ((n : ℝ) + 1) = 0 := by
  have hcast : (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
  simp only [gaussError, hcast]
  rw [digamma_eq_gaussSum_nat_add_one n, sub_self]

theorem norm_gaussError_sub_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : (n : ℝ) ≤ a) (hb : (n : ℝ) ≤ b) (hab : |a - b| ≤ 1) :
    ‖gaussError a - gaussError b‖ ≤ 5 / n :=
  norm_error_sub_le hn ha hb hab

theorem digamma_eq_gaussSum_of_pos {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = gaussSum (x : ℂ) := by
  have h : gaussError x = 0 :=
    eq_zero_of_periodic_of_nat_of_oscillation
      (fun y hy ↦ gaussError_add_one hy)
      gaussError_nat_add_one
      (fun n hn a b ha hb hab ↦ norm_gaussError_sub_le hn ha hb hab)
      hx
  rwa [gaussError, sub_eq_zero] at h

end GammaSolution
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.IEANTNGamma.Analytic
section
namespace GammaSolution

open Complex

def rightHalfPlane : Set ℂ := {s : ℂ | 0 < s.re}

theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

theorem isPreconnected_rightHalfPlane : IsPreconnected rightHalfPlane :=
  (convex_halfSpace_re_gt 0).isPreconnected

theorem mem_rightHalfPlane_iff {s : ℂ} : s ∈ rightHalfPlane ↔ 0 < s.re := Iff.rfl

theorem ne_neg_natCast_of_mem {s : ℂ} (hs : s ∈ rightHalfPlane) (m : ℕ) : s ≠ -(m : ℂ) := by
  intro h
  have hre : s.re = -(m : ℝ) := by rw [h]; simp
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have := mem_rightHalfPlane_iff.mp hs
  linarith

theorem norm_gaussTerm_le_of_re {δ M : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {s : ℂ}
    (hre : δ ≤ s.re) (hM : ‖s‖ ≤ M) (k : ℕ) :
    ‖gaussTerm s k‖ ≤ (M + 1) / (δ * ((k : ℝ) + 1) ^ 2) := by
  have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hspos : (0 : ℝ) < s.re := lt_of_lt_of_le hδ0 hre
  have hne : ∀ m : ℕ, s ≠ -(m : ℂ) := ne_neg_natCast_of_mem (mem_rightHalfPlane_iff.mpr hspos)
  have hMnn : (0 : ℝ) ≤ M := le_trans (norm_nonneg s) hM

  have hk1 : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
    have hc : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hks : (k : ℝ) + δ ≤ ‖(k : ℂ) + s‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  have hkspos : (0 : ℝ) < ‖(k : ℂ) + s‖ := lt_of_lt_of_le (by linarith) hks

  have hnum : ‖s - 1‖ ≤ M + 1 := by
    refine le_trans (norm_sub_le s 1) ?_
    simpa using hM
  rw [gaussTerm_eq hne k, norm_div, norm_mul, hk1]
  have hden : (0 : ℝ) < ((k : ℝ) + 1) * ‖(k : ℂ) + s‖ := by positivity
  have hden2 : (0 : ℝ) < δ * ((k : ℝ) + 1) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden hden2]

  have hstep : δ * ((k : ℝ) + 1) ≤ ‖(k : ℂ) + s‖ := by nlinarith
  have hM1 : (0 : ℝ) ≤ (M + 1) * ((k : ℝ) + 1) := by positivity
  calc ‖s - 1‖ * (δ * ((k : ℝ) + 1) ^ 2)
      = (‖s - 1‖ * ((k : ℝ) + 1)) * (δ * ((k : ℝ) + 1)) := by ring
    _ ≤ ((M + 1) * ((k : ℝ) + 1)) * ‖(k : ℂ) + s‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hnum (by linarith)) hstep (by positivity) hM1
    _ = (M + 1) * (((k : ℝ) + 1) * ‖(k : ℂ) + s‖) := by ring

theorem summable_gaussTerm_bound {δ M : ℝ} (hδ0 : 0 < δ) :
    Summable (fun k : ℕ ↦ (M + 1) / (δ * ((k : ℝ) + 1) ^ 2)) := by
  have hbase : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using h
  have hEq : ∀ k : ℕ, (M + 1) / (δ * ((k : ℝ) + 1) ^ 2)
      = ((M + 1) / δ) * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    field_simp
  simpa only [hEq] using hbase.mul_left ((M + 1) / δ)

theorem differentiableOn_gaussTerm (k : ℕ) {V : Set ℂ} (hV : V ⊆ rightHalfPlane) :
    DifferentiableOn ℂ (fun s ↦ gaussTerm s k) V := by
  intro s hs
  have hne : ((k : ℂ) + s) ≠ 0 := by
    intro h
    have hre : (k : ℝ) + s.re = 0 := by
      have := congrArg Complex.re h
      simpa using this
    have h1 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h2 := mem_rightHalfPlane_iff.mp (hV hs)
    linarith
  refine DifferentiableAt.differentiableWithinAt ?_
  simp only [gaussTerm]
  exact (differentiableAt_const _).sub (((differentiableAt_const _).add differentiableAt_id).inv hne)

theorem differentiableAt_gaussSum {s₀ : ℂ} (hs₀ : s₀ ∈ rightHalfPlane) :
    DifferentiableAt ℂ gaussSum s₀ := by
  have hre₀ : 0 < s₀.re := mem_rightHalfPlane_iff.mp hs₀
  set δ : ℝ := min (s₀.re / 2) 1 with hδ
  set M : ℝ := ‖s₀‖ + 1 with hM
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδre : δ < s₀.re := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set V : Set ℂ := {s : ℂ | δ < s.re} ∩ Metric.ball 0 M with hV
  have hVopen : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hs₀V : s₀ ∈ V := by
    refine ⟨hδre, ?_⟩
    simp [Metric.mem_ball, dist_zero_right, hM]
  have hVsub : V ⊆ rightHalfPlane := fun s hs ↦
    mem_rightHalfPlane_iff.mpr (lt_trans hδ0 hs.1)

  have hbound : ∀ (k : ℕ) (w : ℂ), w ∈ V → ‖gaussTerm w k‖ ≤ (M + 1) / (δ * ((k : ℝ) + 1) ^ 2) := by
    intro k w hw
    refine norm_gaussTerm_le_of_re hδ0 hδ1 (le_of_lt hw.1) ?_ k
    have := hw.2
    simp only [Metric.mem_ball, dist_zero_right] at this
    exact this.le
  have hsum : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' k : ℕ, gaussTerm w k) V :=
    Complex.differentiableOn_tsum_of_summable_norm (summable_gaussTerm_bound (M := M) hδ0)
      (fun k ↦ differentiableOn_gaussTerm k hVsub) hVopen hbound
  have hat : DifferentiableAt ℂ (fun w : ℂ ↦ ∑' k : ℕ, gaussTerm w k) s₀ :=
    hsum.differentiableAt (hVopen.mem_nhds hs₀V)
  have hres : DifferentiableAt ℂ
      (fun w : ℂ ↦ -(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, gaussTerm w k) s₀ :=
    (differentiableAt_const _).add hat
  exact hres

theorem differentiableOn_gaussSum : DifferentiableOn ℂ gaussSum rightHalfPlane :=
  fun _ hs ↦ (differentiableAt_gaussSum hs).differentiableWithinAt

theorem analyticOnNhd_gaussSum : AnalyticOnNhd ℂ gaussSum rightHalfPlane :=
  differentiableOn_gaussSum.analyticOnNhd isOpen_rightHalfPlane

theorem differentiableOn_Gamma_rightHalfPlane :
    DifferentiableOn ℂ Complex.Gamma rightHalfPlane := fun s hs ↦
  (Complex.differentiableAt_Gamma s (ne_neg_natCast_of_mem hs)).differentiableWithinAt

theorem differentiableOn_digamma : DifferentiableOn ℂ Complex.digamma rightHalfPlane := by
  have hΓ := differentiableOn_Gamma_rightHalfPlane
  have hd : DifferentiableOn ℂ (deriv Complex.Gamma) rightHalfPlane :=
    hΓ.deriv isOpen_rightHalfPlane
  have hne : ∀ s ∈ rightHalfPlane, Complex.Gamma s ≠ 0 := fun s hs ↦
    Complex.Gamma_ne_zero (ne_neg_natCast_of_mem hs)
  have := hd.div hΓ hne
  simpa only [Complex.digamma_def, logDeriv] using this

theorem analyticOnNhd_digamma : AnalyticOnNhd ℂ Complex.digamma rightHalfPlane :=
  differentiableOn_digamma.analyticOnNhd isOpen_rightHalfPlane

theorem frequently_digamma_eq_gaussSum :
    ∃ᶠ z in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, Complex.digamma z = gaussSum z := by
  set u : ℕ → ℂ := fun n ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hu
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by
    intro n
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    positivity
  have htend : Filter.Tendsto u Filter.atTop (nhds (1 : ℂ)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hc : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds (1 : ℝ)) :=
      tendsto_const_nhds
    have hr : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) Filter.atTop
        (nhds (1 : ℝ)) := by simpa using hc.add h0
    simpa [hu, Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hr
  have hne : ∀ n : ℕ, u n ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
    intro n
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [hu, Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have : (1 : ℝ) + 1 / ((n : ℝ) + 1) = 1 := by exact_mod_cast h
    linarith
  have hwithin : Filter.Tendsto u Filter.atTop (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u htend
      (Filter.Eventually.of_forall hne)
  refine hwithin.frequently (Filter.Frequently.of_forall fun n ↦ ?_)
  simpa [hu] using digamma_eq_gaussSum_of_pos (hpos n)

theorem digamma_eq_gaussSum {s : ℂ} (hs : 0 < s.re) : Complex.digamma s = gaussSum s := by
  have h1 : (1 : ℂ) ∈ rightHalfPlane := by simp [mem_rightHalfPlane_iff]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_digamma
    analyticOnNhd_gaussSum isPreconnected_rightHalfPlane h1 frequently_digamma_eq_gaussSum
    (mem_rightHalfPlane_iff.mpr hs)

end GammaSolution
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundDigammaSeriesAdapter
section
open Complex

namespace TernaryGoldbach.RSBounds.BacklundZeta23.DigammaSeries

lemma harmonic_cast_eq (N : ℕ) :
    ((harmonic N : ℚ) : ℝ) = ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) := by
  rw [harmonic]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_div]

theorem hasSum_digamma_series {z : ℂ} (hz : 0 < z.re) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z) := by
  have hz' : 0 < (z + 1).re := by simp; linarith
  have hne := GammaSolution.ne_neg_natCast_of_mem hz
  have hne' := GammaSolution.ne_neg_natCast_of_mem (s := z + 1) hz'
  have hs := (GammaSolution.summable_gaussTerm hne').hasSum
  have he : (∑' k, GammaSolution.gaussTerm (z + 1) k) =
      Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z := by
    have h := GammaSolution.digamma_eq_gaussSum hz'
    rw [Complex.digamma_apply_add_one z hne, GammaSolution.gaussSum] at h
    simp only [one_div]
    linear_combination -h
  rw [he] at hs
  change HasSum (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + (z + 1))⁻¹)
    (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z) at hs
  simpa only [GammaSolution.gaussTerm, one_div, add_assoc, add_comm, add_left_comm] using hs

end TernaryGoldbach.RSBounds.BacklundZeta23.DigammaSeries
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundDigammaStirling
section
noncomputable section

namespace TernaryGoldbach.RSBounds.BacklundZeta23
namespace StirlingVert

open Complex Filter Topology MeasureTheory intervalIntegral Set

theorem intervalIntegral_mul_const_C (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, f x * c = (∫ x in a..b, f x) * c :=
  intervalIntegral.integral_mul_const c f

theorem abs_im_le_norm_add {w : ℂ} (x : ℝ) : |w.im| ≤ ‖(x : ℂ) + w‖ := by
  have := Complex.abs_im_le_norm ((x : ℂ) + w)
  simpa using this

theorem re_add_pos {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : 0 < ((x : ℂ) + w).re := by
  simp; linarith

theorem add_mem_slitPlane {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) + w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_add_pos hw hx))

theorem add_ne_zero {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) + w ≠ 0 :=
  fun h => by have := re_add_pos hw hx; rw [h] at this; simp at this

theorem hasDerivAt_log_add {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => Complex.log ((y : ℂ) + w)) (((x : ℂ) + w)⁻¹) x := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.log (z + w)) (((x : ℂ) + w)⁻¹) (x : ℂ) := by
    have := (Complex.hasDerivAt_log (add_mem_slitPlane hw hx)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const w)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal

theorem integral_inv_add_eq_log_sub {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = Complex.log (((m + 1 : ℝ) : ℂ) + w) - Complex.log ((m : ℂ) + w) := by
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ) + w)⁻¹) (uIcc m (m + 1)) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact add_ne_zero hw (by linarith [hx.1])
  rw [integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Complex.log ((y : ℂ) + w))
    (fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      exact hasDerivAt_log_add hw (by linarith [hx.1]))
    (hcont.intervalIntegrable)]

theorem inv_add_expand {w : ℂ} {x m : ℝ} (hxw : (x : ℂ) + w ≠ 0) (hmw : (m : ℂ) + w ≠ 0) :
    ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)) := by
  field_simp
  push_cast
  ring

def eps (w : ℂ) (m : ℝ) : ℂ :=
  ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))

set_option maxHeartbeats 1200000 in
theorem integral_inv_add_eq {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - (1 / 2 : ℂ) / ((m : ℂ) + w) ^ 2 + eps w m := by
  have hmw := add_ne_zero hw hm
  have hcongr : ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹ = ∫ x in m..(m + 1),
      (((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact inv_add_expand (add_ne_zero hw (by linarith [hx.1])) hmw
  rw [hcongr]
  have hI : ∀ {f : ℝ → ℂ}, Continuous f → IntervalIntegrable f volume m (m + 1) :=
    fun hf => hf.intervalIntegrable _ _
  have hR : IntervalIntegrable (fun x : ℝ =>
      ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) volume m (m + 1) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (f := fun x : ℝ => ((x - m : ℝ) : ℂ) ^ 2)
      (g := fun x : ℝ => ((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)) (((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).pow _).continuousOn) ((continuous_const.mul (Complex.continuous_ofReal.add continuous_const)).continuousOn)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact mul_ne_zero (pow_ne_zero _ hmw) (add_ne_zero hw (by linarith [hx.1]))
  have hmid : ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
      = ((1 / 2 : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
    have e : (fun x : ℝ => ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2)
        = fun x : ℝ => ((x - m : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
      funext x; rw [div_eq_mul_inv]
    rw [e, intervalIntegral_mul_const_C, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u) m]
    simp only [sub_self, add_sub_cancel_left, integral_id]
    norm_num
  rw [integral_add ((hI (by fun_prop)).sub (hI (by fun_prop))) hR,
    integral_sub (hI (by fun_prop)) (hI (by fun_prop)), intervalIntegral.integral_const, hmid,
    show m + 1 - m = (1 : ℝ) by ring, one_smul]
  unfold eps
  push_cast
  ring

set_option maxHeartbeats 1200000 in
theorem norm_eps_le {w : ℂ} (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) {m : ℝ} (hm : 0 ≤ m) :
    ‖eps w m‖ ≤ 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
  have hmw := add_ne_zero hw hm
  have hM : 0 < ‖(m : ℂ) + w‖ := norm_pos_iff.mpr hmw
  have ht0 : 0 < |w.im| := by linarith
  unfold eps
  calc ‖∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖
      ≤ ∫ x in m..(m + 1), ‖((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ x in m..(m + 1), (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · refine (ContinuousOn.intervalIntegrable ?_).norm
          apply ContinuousOn.div (f := fun x : ℝ => ((x - m : ℝ) : ℂ) ^ 2)
            (g := fun x : ℝ => ((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)) (((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).pow _).continuousOn) ((continuous_const.mul (Complex.continuous_ofReal.add continuous_const)).continuousOn)
          intro x hx
          rw [uIcc_of_le (by linarith)] at hx
          exact mul_ne_zero (pow_ne_zero _ hmw) (add_ne_zero hw (by linarith [hx.1]))
        · exact (by fun_prop : Continuous fun x : ℝ => (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|))
            |>.intervalIntegrable _ _
        · intro x hx
          have hx0 : 0 ≤ x := by linarith [hx.1]
          have hxw : |w.im| ≤ ‖(x : ℂ) + w‖ := abs_im_le_norm_add x
          rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            sq_abs]
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hxw (by positivity)
    _ = 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ 2) m]
        simp only [sub_self, add_sub_cancel_left, integral_pow]
        norm_num
        field_simp

section Seq
variable {w : ℂ}

theorem natp1_re_pos (hw : 0 < w.re) (n : ℕ) : 0 < ((n : ℂ) + 1 + w).re := by
  simp; positivity

theorem natp1_ne_zero (hw : 0 < w.re) (n : ℕ) : (n : ℂ) + 1 + w ≠ 0 := fun h => by
  have := natp1_re_pos hw n; rw [h] at this; simp at this

theorem natp1_le_norm (hw : 0 < w.re) (n : ℕ) : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + w‖ := by
  have h := Complex.re_le_norm ((n : ℂ) + 1 + w)
  simp at h; linarith

theorem inv_natp1_eq (hw : 0 < w.re) (n : ℕ) :
    ((n : ℂ) + 1 + w)⁻¹
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) / ((n : ℂ) + 1 + w) ^ 2 - eps w ((n : ℝ) + 1) := by
  have hm : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h1 := integral_inv_add_eq hw hm
  have h2 := integral_inv_add_eq_log_sub hw hm
  rw [h2] at h1
  have e1 : ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w := by push_cast; ring
  have e2 : ((((n : ℝ) + 1 + 1 : ℝ)) : ℂ) + w = ((n + 1 : ℕ) : ℂ) + 1 + w := by push_cast; ring
  rw [e1, e2] at h1
  linear_combination (-1 : ℂ) * h1

def rho (w : ℂ) (n : ℕ) : ℂ := 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))

theorem inv_natp1_sq_eq (hw : 0 < w.re) (n : ℕ) :
    1 / ((n : ℂ) + 1 + w) ^ 2
      = (((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n := by
  have h1 := natp1_ne_zero hw n
  have h2 := natp1_ne_zero hw (n + 1)
  have e : ((n + 1 : ℕ) : ℂ) + 1 + w = (n : ℂ) + 2 + w := by push_cast; ring
  rw [e] at h2 ⊢
  unfold rho
  field_simp
  ring

theorem norm_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖rho w n‖ ≤ 1 / (‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have h1 := natp1_ne_zero hw n
  have hn2 : |w.im| ≤ ‖(n : ℂ) + 2 + w‖ := by
    have := Complex.abs_im_le_norm ((n : ℂ) + 2 + w); simpa using this
  have ht0 : 0 < |w.im| := by linarith
  unfold rho
  rw [norm_div, norm_one, norm_mul, norm_pow]
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  exact mul_le_mul_of_nonneg_left hn2 (by positivity)

theorem norm_eps_natp1_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖eps w ((n : ℝ) + 1)‖ ≤ 1 / (3 * ‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have := norm_eps_le hw ht (m := (n : ℝ) + 1) (by positivity)
  rw [show ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w by push_cast; ring] at this
  exact this

theorem partial_sum_eq (hw : 0 < w.re) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
      = (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
        - (Complex.log ((N : ℂ) + 1 + w) - Complex.log ((0 : ℕ) + 1 + w : ℂ))
        - (1 / 2 : ℂ) * (((0 : ℕ) + 1 + w : ℂ)⁻¹ - ((N : ℂ) + 1 + w)⁻¹
            + ∑ n ∈ Finset.range N, rho w n)
        + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
  rw [Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.range N, (1 : ℂ) / (w + n + 1)
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) * ((((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n)
        - eps w ((n : ℝ) + 1) := by
    intro n _
    have A := inv_natp1_eq hw n
    have B := inv_natp1_sq_eq hw n
    rw [show (1 : ℂ) / (w + n + 1) = ((n : ℂ) + 1 + w)⁻¹ by rw [one_div]; ring_nf]
    linear_combination A + (1 / 2 : ℂ) * B
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun n => Complex.log ((n : ℂ) + 1 + w)) N, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_range_sub' (fun n => ((n : ℂ) + 1 + w)⁻¹) N]
  push_cast
  ring

theorem norm_sq_natp1_ge (hw : 0 < w.re) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 + w.im ^ 2 ≤ ‖(n : ℂ) + 1 + w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((n : ℂ) + 1 + w).re = (n : ℝ) + 1 + w.re := by simp
  have him : ((n : ℂ) + 1 + w).im = w.im := by simp
  rw [hre, him]
  nlinarith

theorem inv_norm_sq_le_telescope (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) := by
  have h1 := norm_sq_natp1_ge hw n
  have ht0 : 0 < |w.im| := by linarith
  have hpos : 0 < ((n : ℝ) + 1) ^ 2 + w.im ^ 2 := by positivity
  have htele : 1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)
      = 1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|)) := by
    field_simp; ring
  rw [htele]
  have hsq : w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
  calc 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 1 / (((n : ℝ) + 1) ^ 2 + w.im ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one hpos h1
    _ ≤ 2 * (1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|))) := by
        rw [hsq, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((n : ℝ) + 1 - |w.im|)]

theorem sum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| := by
  have ht0 : 0 < |w.im| := by linarith
  calc ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2
      ≤ ∑ n ∈ Finset.range N, 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) :=
        Finset.sum_le_sum fun n _ => inv_norm_sq_le_telescope hw ht n
    _ = 2 * (1 / |w.im| - 1 / ((N : ℝ) + |w.im|)) := by
        rw [← Finset.mul_sum, Finset.sum_congr rfl (fun (i : ℕ) _ => by
          rw [show ((i : ℝ) + 1 + |w.im|) = (((i + 1 : ℕ) : ℝ) + |w.im|) by push_cast; ring]),
          Finset.sum_range_sub' (fun n : ℕ => 1 / ((n : ℝ) + |w.im|)) N]
        push_cast
        ring
    _ ≤ 2 / |w.im| := by
        have : 0 ≤ 1 / ((N : ℝ) + |w.im|) := by positivity
        rw [div_eq_mul_one_div 2]
        linarith

theorem summable_inv_norm_sq (hw : 0 < w.re) :
    Summable (fun n : ℕ => 1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact_mod_cast (summable_nat_add_iff 1).mpr this
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ (by positivity) (natp1_le_norm hw n) 2)

theorem summable_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (rho w) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / |w.im|)) fun n => ?_
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

theorem summable_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => eps w ((n : ℝ) + 1)) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
    fun n => ?_
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp

theorem summable_norm_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (fun n => ‖rho w n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / |w.im|))
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

theorem summable_norm_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => ‖eps w ((n : ℝ) + 1)‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp

theorem tsum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| :=
  Real.tsum_le_of_sum_range_le (fun n => by positivity) (sum_inv_norm_sq_le hw ht)

theorem norm_tsum_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n, rho w n‖ ≤ 2 / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n, rho w n‖ ≤ ∑' n, ‖rho w n‖ := norm_tsum_le_tsum_norm (summable_norm_rho hw ht)
    _ ≤ ∑' n : ℕ, (1 / |w.im|) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_rho hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / |w.im|) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / |w.im|) * (2 / |w.im|) := by gcongr
    _ = 2 / w.im ^ 2 := by rw [← sq_abs]; field_simp

theorem norm_tsum_eps_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ (2 / 3) / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ ∑' n : ℕ, ‖eps w ((n : ℝ) + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_eps hw ht)
    _ ≤ ∑' n : ℕ, (1 / (3 * |w.im|)) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_eps hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / (3 * |w.im|)) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / (3 * |w.im|)) * (2 / |w.im|) := by gcongr
    _ = (2 / 3) / w.im ^ 2 := by rw [← sq_abs]; field_simp

theorem tendsto_harmonic_sub_clog (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)) atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by

  have hdecomp : ∀ N : ℕ, (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)
      = (((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ)
        - Complex.log (1 + w / ((N : ℂ) + 1)) := by
    intro N
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
    have hq' : 1 + w / ((N : ℂ) + 1) = ((N : ℂ) + 1 + w) / ((N : ℂ) + 1) := by
      field_simp
    have hq : 1 + w / ((N : ℂ) + 1) ≠ 0 := by
      rw [hq']; exact div_ne_zero (natp1_ne_zero hw N) hN1
    have hlog : Complex.log ((N : ℂ) + 1 + w)
        = Real.log ((N : ℝ) + 1) + Complex.log (1 + w / ((N : ℂ) + 1)) := by
      rw [← Complex.log_ofReal_mul hN hq, hq']
      congr 1
      push_cast
      field_simp
    rw [hlog, TernaryGoldbach.RSBounds.BacklundZeta23.DigammaSeries.harmonic_cast_eq]
    push_cast
    ring
  simp_rw [hdecomp]
  have h1 : Tendsto (fun N : ℕ => ((((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ) : ℂ))
      atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log_add_one
  have h2 : Tendsto (fun N : ℕ => Complex.log (1 + w / ((N : ℂ) + 1))) atTop (𝓝 0) := by
    have hq : Tendsto (fun N : ℕ => w / ((N : ℂ) + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun N : ℕ => ‖w / ((N : ℂ) + 1)‖) = fun N : ℕ => ‖w‖ * (1 / ((N : ℝ) + 1)) := by
        funext N
        rw [norm_div, show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        ring
      rw [this]
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖w‖
    have hcont : ContinuousAt Complex.log 1 := continuousAt_clog (by simp)
    have := hcont.tendsto.comp (by simpa using hq.const_add 1)
    simpa [Function.comp_def] using this
  simpa using h1.sub h2

theorem tendsto_inv_natp1 (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => ((N : ℂ) + 1 + w)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun N => norm_nonneg _) (fun N => ?_)
  rw [norm_inv]
  have h := natp1_le_norm hw N
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le hpos h

theorem digamma_eq (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Complex.digamma w = Complex.log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹
      - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
  have hL := (TernaryGoldbach.RSBounds.BacklundZeta23.DigammaSeries.hasSum_digamma_series hw).tendsto_sum_nat

  have hR : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1)))
      atTop (𝓝 ((Real.eulerMascheroniConstant : ℂ) + Complex.log (1 + w)
        - (1 / 2 : ℂ) * ((1 + w)⁻¹ - 0 + ∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1))) := by
    have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
        = ((∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1)) - Complex.log ((N : ℂ) + 1 + w))
          + Complex.log (1 + w)
          - (1 / 2 : ℂ) * ((1 + w)⁻¹ - ((N : ℂ) + 1 + w)⁻¹ + ∑ n ∈ Finset.range N, rho w n)
          + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
      intro N
      rw [partial_sum_eq hw N]
      push_cast
      ring
    simp_rw [e]
    refine (((tendsto_harmonic_sub_clog hw).add tendsto_const_nhds).sub
      (((tendsto_const_nhds.sub (tendsto_inv_natp1 hw)).add
        (summable_rho hw ht).hasSum.tendsto_sum_nat).const_mul _)).add
      (summable_eps hw ht).hasSum.tendsto_sum_nat
  have := tendsto_nhds_unique hL hR
  rw [sub_zero] at this
  linear_combination this

theorem log_one_add_sub_log (hw : 0 < w.re) :
    Complex.log (1 + w) - Complex.log w = w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0 := by
  have h1 := integral_inv_add_eq hw (m := 0) le_rfl
  have h2 := integral_inv_add_eq_log_sub hw (m := 0) le_rfl
  rw [h2] at h1
  simpa [add_comm] using h1

theorem norm_eps_zero_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : ‖eps w 0‖ ≤ (1 / 3) / |w.im| ^ 3 := by
  have h := norm_eps_le hw ht (m := 0) le_rfl
  have ht0 : 0 < |w.im| := by linarith
  have hw' : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  simp only [Complex.ofReal_zero, zero_add] at h
  calc ‖eps w 0‖ ≤ 1 / (3 * ‖w‖ ^ 2 * |w.im|) := h
    _ ≤ 1 / (3 * |w.im| ^ 2 * |w.im|) := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        gcongr
    _ = (1 / 3) / |w.im| ^ 3 := by field_simp

theorem digamma_stirling (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ ≤ 3 / w.im ^ 2 := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h1w : 1 + w ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ht0 : 0 < |w.im| := by linarith
  have hwn : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have h1wn : |w.im| ≤ ‖1 + w‖ := by have := Complex.abs_im_le_norm (1 + w); simpa using this
  have hid := digamma_eq hw ht
  have hlog := log_one_add_sub_log hw

  have key : Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w
      = -(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0
        - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
    rw [hid, show Complex.log (1 + w) = Complex.log w + (w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0) by
      rw [← hlog]; ring]
    field_simp
    ring
  rw [key]
  have hsq : |w.im| ^ 2 = w.im ^ 2 := sq_abs _
  have b1 : ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ ≤ (1 / 2) / w.im ^ 2 := by
    rw [norm_div, norm_neg, norm_mul, norm_pow]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this, ← hsq]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1 : 1 ≤ ‖1 + w‖ := le_trans (by simp; linarith) (Complex.re_le_norm (1 + w))
    calc |w.im| ^ 2 = |w.im| ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖w‖ ^ 2 * ‖1 + w‖ := by gcongr
  have b2 : ‖eps w 0‖ ≤ (2 / 3) / w.im ^ 2 := by
    refine le_trans (norm_eps_zero_le hw ht) ?_
    rw [← hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : |w.im| ^ 3 = |w.im| ^ 2 * |w.im| := by ring
    rw [h3]
    have : 0 < |w.im| ^ 2 := by positivity
    nlinarith
  have b3 : ‖(1 / 2 : ℂ) * ∑' n, rho w n‖ ≤ 1 / w.im ^ 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h := mul_le_mul_of_nonneg_left (norm_tsum_rho_le hw ht) (by norm_num : (0:ℝ) ≤ 1 / 2)
    calc 1 / 2 * ‖∑' n, rho w n‖ ≤ 1 / 2 * (2 / w.im ^ 2) := h
      _ = 1 / w.im ^ 2 := by ring
  have b4 := norm_tsum_eps_le hw ht
  calc ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n
        + ∑' n : ℕ, eps w ((n : ℝ) + 1)‖
      ≤ ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ + ‖eps w 0‖ + ‖(1 / 2 : ℂ) * ∑' n, rho w n‖
        + ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ := by
        have s1 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n)
          (∑' n : ℕ, eps w ((n : ℝ) + 1))
        have s2 := norm_sub_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0) ((1 / 2 : ℂ) * ∑' n, rho w n)
        have s3 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))) (eps w 0)
        linarith
    _ ≤ (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2 := by
        gcongr
    _ ≤ 3 / w.im ^ 2 := by
        have hpos : 0 < w.im ^ 2 := by rw [← hsq]; positivity
        rw [show (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2
          = (17 / 6) / w.im ^ 2 by ring]
        apply div_le_div_of_nonneg_right _ hpos.le
        norm_num

end Seq

end StirlingVert
end TernaryGoldbach.RSBounds.BacklundZeta23
end
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundGammaModulusDigamma
section
open Complex Real

namespace TernaryGoldbach.RSBounds.BacklundGammaModulus

theorem abs_digamma_re_sub_log_le {a t : ℝ}
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 3 / 2) (ht : 50 ≤ t) :
    |(Complex.digamma ((a : ℂ) + t * I)).re - Real.log t| ≤ 9 / (2 * t ^ 2) := by
  let w : ℂ := (a : ℂ) + t * I
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < t := by linarith
  have hre : w.re = a := by simp [w]
  have him : w.im = t := by simp [w]
  have hw : 0 < w.re := by simpa [hre] using ha0
  have hD : 0 < a ^ 2 + t ^ 2 := by positivity
  have hmain := TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling hw
    (by rw [him, abs_of_pos ht0]; linarith)
  rw [him] at hmain
  have hlogre : (Complex.log w).re = Real.log (a ^ 2 + t ^ 2) / 2 := by
    rw [Complex.log_re, show ‖w‖ = Real.sqrt (a ^ 2 + t ^ 2) by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him], Real.log_sqrt hD.le]
  have hinvre : ((1 / 2 : ℂ) / w).re = a / (2 * (a ^ 2 + t ^ 2)) := by
    rw [show (1 / 2 : ℂ) / w = ((1 / 2 : ℝ) : ℂ) * w⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply, hre, him]
    field_simp
  have hR : |(Complex.digamma w).re - Real.log (a ^ 2 + t ^ 2) / 2 +
      a / (2 * (a ^ 2 + t ^ 2))| ≤ 3 / t ^ 2 := by
    have h := (Complex.abs_re_le_norm _).trans hmain
    simpa only [Complex.add_re, Complex.sub_re, hlogre, hinvre] using h
  have hlog : 0 ≤ Real.log (a ^ 2 + t ^ 2) / 2 - Real.log t ∧
      Real.log (a ^ 2 + t ^ 2) / 2 - Real.log t ≤ 9 / (8 * t ^ 2) := by
    have he : a ^ 2 + t ^ 2 = t ^ 2 * (1 + a ^ 2 / t ^ 2) := by
      field_simp
      ring
    rw [he, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hl0 : 0 ≤ Real.log (1 + a ^ 2 / t ^ 2) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hl1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + a ^ 2 / t ^ 2)
    have ha2 : a ^ 2 ≤ 9 / 4 := by nlinarith
    have hq : a ^ 2 / t ^ 2 ≤ (9 / 4) / t ^ 2 :=
      div_le_div_of_nonneg_right ha2 (sq_nonneg t)
    ring_nf at hq hl0 hl1 ⊢
    constructor <;> linarith
  have hi : 0 ≤ a / (2 * (a ^ 2 + t ^ 2)) ∧
      a / (2 * (a ^ 2 + t ^ 2)) ≤ 3 / (4 * t ^ 2) := by
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 3 / 2 - a) (sq_nonneg t)]
  rw [abs_le] at hR ⊢
  change -(9 / (2 * t ^ 2)) ≤ (Complex.digamma w).re - Real.log t ∧
    (Complex.digamma w).re - Real.log t ≤ 9 / (2 * t ^ 2)
  have ht2 : 0 < t ^ 2 := by positivity
  ring_nf at hR hlog hi ⊢
  constructor <;> nlinarith [hR.1, hR.2, hlog.1, hlog.2, hi.1, hi.2,
    sq_nonneg t⁻¹]

end TernaryGoldbach.RSBounds.BacklundGammaModulus
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundGammaModulusHorizontal
section
open Complex Real Set
open scoped RealInnerProductSpace

namespace TernaryGoldbach.RSBounds.BacklundGammaModulus

theorem hasDerivAt_log_norm {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
    HasDerivAt (fun u => Real.log ‖f u‖) (f' / f x).re x := by
  have hn : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have h := (hf.norm_sq.log (pow_ne_zero 2 hn)).div_const 2
  convert h using 1
  · funext u
    rw [Real.log_pow]
    ring
  · rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.div_re,
      Complex.sq_norm]
    change f'.re * (f x).re / Complex.normSq (f x) +
      f'.im * (f x).im / Complex.normSq (f x) =
      2 * (f' * (starRingEnd ℂ) (f x)).re / Complex.normSq (f x) / 2
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

theorem hasDerivAt_log_norm_Gamma {a t : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x : ℝ => Real.log ‖Complex.Gamma ((x : ℂ) + t * I)‖)
      (Complex.digamma ((a : ℂ) + t * I)).re a := by
  have hz : 0 < ((a : ℂ) + t * I).re := by simpa using ha
  have hne := GammaSolution.ne_neg_natCast_of_mem (s := (a : ℂ) + t * I) hz
  have hG := (Complex.differentiableAt_Gamma _ hne).hasDerivAt
  have hC := hG.comp (a : ℂ) ((hasDerivAt_id (a : ℂ)).add_const ((t : ℂ) * I))
  have hreal : HasDerivAt (fun x : ℝ => Complex.Gamma ((x : ℂ) + t * I))
      (deriv Complex.Gamma ((a : ℂ) + t * I)) a := by
    simpa using hC.comp_ofReal
  have h := hasDerivAt_log_norm hreal (Complex.Gamma_ne_zero hne)
  simpa [Complex.digamma_def, logDeriv_apply] using h

theorem abs_log_norm_Gamma_sub_le {a t : ℝ}
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 3 / 2) (ht : 50 ≤ t) :
    |Real.log ‖Complex.Gamma ((a : ℂ) + t * I)‖ -
      Real.log ‖Complex.Gamma (1 + t * I)‖ - (a - 1) * Real.log t| ≤
      9 / (4 * t ^ 2) := by
  let f : ℝ → ℝ := fun x => Real.log ‖Complex.Gamma ((x : ℂ) + t * I)‖ - x * Real.log t
  let f' : ℝ → ℝ := fun x => (Complex.digamma ((x : ℂ) + t * I)).re - Real.log t
  have hd : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2), HasDerivWithinAt f (f' x)
      (Icc (1 / 2 : ℝ) (3 / 2)) x := by
    intro x hx
    convert! ((hasDerivAt_log_norm_Gamma (t := t)
      (by linarith [hx.1] : 0 < x)).sub
        ((hasDerivAt_id x).mul_const (Real.log t))).hasDerivWithinAt using 1
    simp [f']
  have hb : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 2), ‖f' x‖ ≤ 9 / (2 * t ^ 2) := by
    intro x hx
    simpa [f', Real.norm_eq_abs] using abs_digamma_re_sub_log_le hx.1 hx.2 ht
  have h := (convex_Icc (1 / 2 : ℝ) (3 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (x := 1) (y := a) (by norm_num) ⟨ha, ha'⟩
  have hdist : |a - 1| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hc : 0 ≤ 9 / (2 * t ^ 2) := by positivity
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (show ‖a - 1‖ ≤ (1 / 2 : ℝ) by simpa [Real.norm_eq_abs] using hdist) hc)
  rw [Real.norm_eq_abs] at h'
  convert h' using 1
  · congr 1
    dsimp [f]
    norm_num
    ring
  · ring

theorem norm_Gamma_horizontal_le {a t : ℝ}
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 3 / 2) (ht : 50 ≤ t) :
    ‖Complex.Gamma ((a : ℂ) + t * I)‖ ≤
      ‖Complex.Gamma (1 + t * I)‖ * t ^ (a - 1) * Real.exp (9 / (4 * t ^ 2)) := by
  have h := (abs_le.mp (abs_log_norm_Gamma_sub_le ha ha' ht)).2
  have hGa : 0 < ‖Complex.Gamma ((a : ℂ) + t * I)‖ := by
    apply norm_pos_iff.mpr
    apply Complex.Gamma_ne_zero_of_re_pos
    simp
    linarith
  have hG1 : 0 < ‖Complex.Gamma (1 + t * I)‖ := by
    apply norm_pos_iff.mpr
    apply Complex.Gamma_ne_zero_of_re_pos
    norm_num
  have ht0 : 0 < t := by linarith
  have he := Real.exp_le_exp.mpr (show
    Real.log ‖Complex.Gamma ((a : ℂ) + t * I)‖ ≤
      Real.log ‖Complex.Gamma (1 + t * I)‖ + (a - 1) * Real.log t +
        9 / (4 * t ^ 2) by linarith)
  rw [Real.exp_log hGa, Real.exp_add, Real.exp_add, Real.exp_log hG1] at he
  rw [Real.rpow_def_of_pos ht0]
  simpa [mul_comm (a - 1) (Real.log t)] using he

end TernaryGoldbach.RSBounds.BacklundGammaModulus
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundFunctionalStrip
section
open Complex Real
open scoped ComplexConjugate

namespace TernaryGoldbach.RSBounds.BacklundFunctionalMultiplier

theorem norm_cos_le_cosh_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  calc
    _ ≤ (‖Complex.exp (z * I)‖ + ‖Complex.exp (-z * I)‖) / 2 := by
      gcongr
      exact norm_add_le _ _
    _ = Real.cosh z.im := by
      rw [Complex.norm_exp_mul_I, Complex.norm_exp_mul_I, Complex.neg_im, neg_neg,
        Real.cosh_eq]
      ring

theorem cosh_div_sinh_half_eq {t : ℝ} (ht : 0 < t) :
    Real.cosh (Real.pi * t / 2) / Real.sinh (Real.pi * t / 2) =
      (1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t)) := by
  have h : 0 < Real.pi * t / 2 := by positivity
  have he : Real.exp (-Real.pi * t) = (Real.exp (Real.pi * t / 2))⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    ring
  have hp : 1 < Real.exp (Real.pi * t / 2) := Real.one_lt_exp_iff.mpr h
  have hn : Real.exp (Real.pi * t / 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [he, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  field_simp <;> ring

theorem gamma_cosh_ratio_eq {t : ℝ} (ht : 0 < t) :
    ‖Complex.Gamma (1 + (t : ℂ) * I)‖ * Real.cosh (Real.pi * t / 2) / Real.pi =
      Real.sqrt (t / (2 * Real.pi)) *
        Real.sqrt ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t))) := by
  have hs : 0 < Real.sinh (Real.pi * t / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hc : 0 < Real.cosh (Real.pi * t / 2) := Real.cosh_pos _
  have hd : Real.sinh (Real.pi * t) =
      2 * Real.sinh (Real.pi * t / 2) * Real.cosh (Real.pi * t / 2) := by
    convert Real.sinh_two_mul (x := Real.pi * t / 2) using 1 <;> ring
  have hq : 0 ≤ (1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t)) := by
    rw [← cosh_div_sinh_half_eq ht]
    positivity
  have he : (‖Complex.Gamma (1 + (t : ℂ) * I)‖ * Real.cosh (Real.pi * t / 2) / Real.pi) ^ 2 =
      t / (2 * Real.pi) * ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t))) := by
    rw [div_pow, mul_pow, BacklundGammaBaseline.norm_Gamma_one_add_mul_I_sq ht,
      ← cosh_div_sinh_half_eq ht, hd]
    field_simp <;> ring
  have hs1 := Real.sq_sqrt (by positivity : 0 ≤ t / (2 * Real.pi))
  have hs2 := Real.sq_sqrt hq
  have hprod : (Real.sqrt (t / (2 * Real.pi)) *
      Real.sqrt ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t)))) ^ 2 =
      t / (2 * Real.pi) * ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t))) := by
    rw [mul_pow, hs1, hs2]
  have hL : 0 ≤ ‖Complex.Gamma (1 + (t : ℂ) * I)‖ * Real.cosh (Real.pi * t / 2) / Real.pi := by positivity
  have hR : 0 ≤ Real.sqrt (t / (2 * Real.pi)) *
      Real.sqrt ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t))) := by positivity
  nlinarith

theorem power_normalization {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    (2 * Real.pi) ^ σ * t ^ (-σ) * Real.sqrt (t / (2 * Real.pi)) =
      (t / (2 * Real.pi)) ^ (1 / 2 - σ) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hd : 0 < t / (2 * Real.pi) := div_pos ht hp
  rw [Real.sqrt_eq_rpow]
  simp only [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos ht,
    Real.rpow_def_of_pos hd]
  rw [← Real.exp_add, ← Real.exp_add, Real.log_div ht.ne' hp.ne']
  congr 1
  ring

theorem norm_multiplier_strip_le {σ t : ℝ}
    (hσ : -(1 / 2 : ℝ) ≤ σ) (hσ' : σ ≤ 1 / 2) (ht : 50 ≤ t) :
    ‖multiplier ((σ : ℂ) + t * I)‖ ≤
      (t / (2 * Real.pi)) ^ (1 / 2 - σ) * Real.exp (5 / (2 * t ^ 2)) := by
  have ht0 : 0 < t := by linarith
  have hp : 0 < 2 * Real.pi := by positivity
  have hG : ‖Complex.Gamma (1 - ((σ : ℂ) + t * I))‖ ≤
      ‖Complex.Gamma (1 + (t : ℂ) * I)‖ * t ^ (-σ) * Real.exp (9 / (4 * t ^ 2)) := by
    have he : 1 - ((σ : ℂ) + t * I) = conj (((1 - σ : ℝ) : ℂ) + t * I) := by
      simp
      push_cast
      ring
    rw [he, Complex.Gamma_conj, norm_conj]
    convert BacklundGammaModulus.norm_Gamma_horizontal_le
      (a := 1 - σ) (t := t) (by linarith) (by linarith) ht using 1 <;> ring
  have hP : ‖(2 * (Real.pi : ℂ)) ^ (-(1 - ((σ : ℂ) + t * I)))‖ =
      (2 * Real.pi) ^ (σ - 1) := by
    have he : 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [he, Complex.norm_cpow_eq_rpow_re_of_pos hp]
    congr 1
    simp <;> ring
  have hC : ‖Complex.cos ((Real.pi : ℂ) * (1 - ((σ : ℂ) + t * I)) / 2)‖ ≤
      Real.cosh (Real.pi * t / 2) := by
    have he : (((Real.pi : ℂ) * (1 - ((σ : ℂ) + t * I)) / 2)).im = -(Real.pi * t / 2) := by
      simp [Complex.div_ofNat_im, Complex.mul_im] <;> ring
    simpa [he, Real.cosh_neg] using norm_cos_le_cosh_im
      ((Real.pi : ℂ) * (1 - ((σ : ℂ) + t * I)) / 2)
  have hpow : 2 * (2 * Real.pi) ^ (σ - 1) = (2 * Real.pi) ^ σ / Real.pi := by
    rw [Real.rpow_sub hp, Real.rpow_one]
    field_simp
  unfold multiplier
  rw [norm_mul, norm_mul, norm_mul, hP, Complex.norm_ofNat]
  calc
    _ ≤ 2 * (2 * Real.pi) ^ (σ - 1) *
        (‖Complex.Gamma (1 + (t : ℂ) * I)‖ * t ^ (-σ) * Real.exp (9 / (4 * t ^ 2))) *
        Real.cosh (Real.pi * t / 2) := by gcongr
    _ = ((2 * Real.pi) ^ σ * t ^ (-σ) * Real.sqrt (t / (2 * Real.pi))) *
        Real.sqrt ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t))) *
        Real.exp (9 / (4 * t ^ 2)) := by
      rw [hpow]
      have he := gamma_cosh_ratio_eq ht0
      calc
        _ = ((2 * Real.pi) ^ σ * t ^ (-σ)) *
            (‖Complex.Gamma (1 + (t : ℂ) * I)‖ * Real.cosh (Real.pi * t / 2) / Real.pi) *
            Real.exp (9 / (4 * t ^ 2)) := by ring
        _ = _ := by rw [he]; ring
    _ ≤ (t / (2 * Real.pi)) ^ (1 / 2 - σ) * Real.exp (1 / (4 * t ^ 2)) *
        Real.exp (9 / (4 * t ^ 2)) := by
      rw [power_normalization ht0]
      gcongr
      exact BacklundHyperbolicFactor.sqrt_exp_ratio_le ht
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem norm_zeta_reflected_strip_le {σ t : ℝ}
    (hσ : -(1 / 2 : ℝ) ≤ σ) (hσ' : σ ≤ 1 / 2) (ht : 50 ≤ t) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤
      (t / (2 * Real.pi)) ^ (1 / 2 - σ) * Real.exp (5 / (2 * t ^ 2)) *
        ‖riemannZeta (((1 - σ : ℝ) : ℂ) + t * I)‖ := by
  have ht0 : 0 < t := by linarith
  rw [functional_equation (by simpa using ht0.ne'), norm_mul]
  have he : 1 - ((σ : ℂ) + t * I) = conj (((1 - σ : ℝ) : ℂ) + t * I) := by
    simp
    push_cast
    ring
  rw [he, riemannZeta_conj, norm_conj]
  exact mul_le_mul_of_nonneg_right (norm_multiplier_strip_le hσ hσ' ht) (norm_nonneg _)

end TernaryGoldbach.RSBounds.BacklundFunctionalMultiplier
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundEulerMaclaurin
section
open Complex MeasureTheory Set Filter
open scoped Interval Topology

namespace TernaryGoldbach.RSBounds.BacklundEulerMaclaurin

noncomputable def firstWeight (a x : ℝ) : ℂ := ((x - a - 1 / 2 : ℝ) : ℂ)

noncomputable def secondWeight (a x : ℝ) : ℂ :=
  (((x - a) ^ 2 - (x - a) + 1 / 6 : ℝ) / 2 : ℝ)

theorem hasDerivAt_firstWeight (a x : ℝ) :
    HasDerivAt (firstWeight a) 1 x := by
  unfold firstWeight
  convert (((hasDerivAt_id x).sub_const a).sub_const (1 / 2)).ofReal_comp using 1 <;> simp

theorem hasDerivAt_secondWeight (a x : ℝ) :
    HasDerivAt (secondWeight a) (firstWeight a x) x := by
  unfold secondWeight firstWeight
  convert ((((hasDerivAt_id x).sub_const a).pow 2).sub
    ((hasDerivAt_id x).sub_const a) |>.add_const (1 / 6) |>.div_const 2).ofReal_comp using 1 <;>
    simp <;> ring

theorem norm_secondWeight_le (a : ℝ) {x : ℝ} (hx : x ∈ Icc a (a + 1)) :
    ‖secondWeight a x‖ ≤ 1 / 12 := by
  rw [secondWeight, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hu : 0 ≤ x - a := by linarith [hx.1]
  have hv : x - a ≤ 1 := by linarith [hx.2]
  have hp : (x - a) ^ 2 ≤ x - a := by nlinarith
  constructor <;> nlinarith [sq_nonneg (x - a - 1 / 2)]

theorem local_identity {f g h : ℝ → ℂ} {a : ℝ}
    (hf : ∀ x ∈ Icc a (a + 1), HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc a (a + 1), HasDerivAt g (h x) x)
    (hgi : IntervalIntegrable g volume a (a + 1))
    (hhi : IntervalIntegrable h volume a (a + 1)) :
    (f a + f (a + 1)) / 2 - (∫ x in a..a + 1, f x)
      - (g (a + 1) - g a) / 12 =
      -(∫ x in a..a + 1, secondWeight a x * h x) := by
  have hab : a ≤ a + 1 := by linarith
  have hfi : IntervalIntegrable f volume a (a + 1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := firstWeight a) (u' := fun _ => (1 : ℂ)) (v := f) (v' := g)
    (fun x _ => hasDerivAt_firstWeight a x)
    (fun x hx => hf x (by simpa [uIcc_of_le hab] using hx))
    intervalIntegrable_const hgi
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := secondWeight a) (u' := firstWeight a) (v := g) (v' := h)
    (fun x _ => hasDerivAt_secondWeight a x)
    (fun x hx => hg x (by simpa [uIcc_of_le hab] using hx))
    ((show Continuous (firstWeight a) by unfold firstWeight; fun_prop).intervalIntegrable _ _) hhi
  simp only [one_mul] at h1
  rw [h1] at h2
  norm_num [firstWeight, secondWeight] at h2
  unfold secondWeight
  push_cast
  linear_combination h2

theorem local_error_le {f g h : ℝ → ℂ} {a : ℝ}
    (hf : ∀ x ∈ Icc a (a + 1), HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc a (a + 1), HasDerivAt g (h x) x)
    (hgi : IntervalIntegrable g volume a (a + 1))
    (hhi : IntervalIntegrable h volume a (a + 1)) :
    ‖(f a + f (a + 1)) / 2 - (∫ x in a..a + 1, f x)
      - (g (a + 1) - g a) / 12‖ ≤
      (1 / 12 : ℝ) * ∫ x in a..a + 1, ‖h x‖ := by
  rw [local_identity hf hg hgi hhi, norm_neg, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le (by linarith) _ (hhi.norm.const_mul _)
  · filter_upwards with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_secondWeight_le a ⟨hx.1.le, hx.2⟩) (norm_nonneg _)

theorem finite_error_le {f g h : ℝ → ℂ} (N M : ℕ) (hNM : N ≤ M)
    (hf : ∀ x : ℝ, (N : ℝ) ≤ x → HasDerivAt f (g x) x)
    (hg : ∀ x : ℝ, (N : ℝ) ≤ x → HasDerivAt g (h x) x)
    (hc : ContinuousOn h (Ici (N : ℝ))) :
    ‖(∑ k ∈ Finset.Ico N M, f k) + (f M - f N) / 2
        - (∫ x in (N : ℝ)..M, f x) - (g M - g N) / 12‖ ≤
      (1 / 12 : ℝ) * ∫ x in (N : ℝ)..M, ‖h x‖ := by
  have hfc : ContinuousOn f (Ici (N : ℝ)) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Ici (N : ℝ)) :=
    fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hint {u v : ℝ} (hu : (N : ℝ) ≤ u) (huv : u ≤ v) :
      IntervalIntegrable f volume u v ∧ IntervalIntegrable g volume u v ∧
        IntervalIntegrable h volume u v := by
    have hsub : uIcc u v ⊆ Ici (N : ℝ) := by
      rw [uIcc_of_le huv]
      exact fun x hx => hu.trans hx.1
    exact ⟨(hfc.mono hsub).intervalIntegrable,
      (hgc.mono hsub).intervalIntegrable, (hc.mono hsub).intervalIntegrable⟩
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
    have hM1 : (M : ℝ) ≤ M + 1 := by linarith
    have hI1 := hint (u := N) (v := M) le_rfl hNM'
    have hI2 := hint (u := M) (v := M + 1) hNM' hM1
    have hloc := local_error_le (a := (M : ℝ))
      (fun x hx => hf x (hNM'.trans hx.1))
      (fun x hx => hg x (hNM'.trans hx.1)) hI2.2.1 hI2.2.2
    have hsumF := intervalIntegral.integral_add_adjacent_intervals hI1.1 hI2.1
    have hsumH := intervalIntegral.integral_add_adjacent_intervals hI1.2.2.norm hI2.2.2.norm
    rw [Finset.sum_Ico_succ_top hNM]
    push_cast
    calc
      _ = ‖((∑ k ∈ Finset.Ico N M, f k) + (f M - f N) / 2
          - (∫ x in (N : ℝ)..M, f x) - (g M - g N) / 12)
          + ((f M + f (M + 1)) / 2 - (∫ x in (M : ℝ)..M + 1, f x)
            - (g (M + 1) - g M) / 12)‖ := by
        congr 1
        rw [← hsumF]
        ring
      _ ≤ ‖(∑ k ∈ Finset.Ico N M, f k) + (f M - f N) / 2
          - (∫ x in (N : ℝ)..M, f x) - (g M - g N) / 12‖
          + ‖(f M + f (M + 1)) / 2 - (∫ x in (M : ℝ)..M + 1, f x)
            - (g (M + 1) - g M) / 12‖ := norm_add_le _ _
      _ ≤ (1 / 12 : ℝ) * (∫ x in (N : ℝ)..M, ‖h x‖)
          + (1 / 12 : ℝ) * (∫ x in (M : ℝ)..M + 1, ‖h x‖) := add_le_add ih hloc
      _ = (1 / 12 : ℝ) * ∫ x in (N : ℝ)..M + 1, ‖h x‖ := by
        rw [← mul_add, hsumH]

theorem regularized_infinite_error_le {f g h : ℝ → ℂ} (N : ℕ) {L : ℂ}
    (hf : ∀ x : ℝ, (N : ℝ) ≤ x → HasDerivAt f (g x) x)
    (hg : ∀ x : ℝ, (N : ℝ) ≤ x → HasDerivAt g (h x) x)
    (hc : ContinuousOn h (Ici (N : ℝ)))
    (hsumint : Tendsto (fun M : ℕ => (∑ k ∈ Finset.Ico N M, f k) -
      (∫ x in (N : ℝ)..M, f x)) atTop (𝓝 L))
    (hf0 : Tendsto (fun M : ℕ => f M) atTop (𝓝 0))
    (hg0 : Tendsto (fun M : ℕ => g M) atTop (𝓝 0))
    (hhi : IntegrableOn h (Ioi (N : ℝ))) :
    ‖L - f N / 2 + g N / 12‖ ≤
      (1 / 12 : ℝ) * ∫ x in Ioi (N : ℝ), ‖h x‖ := by
  have hIH := intervalIntegral_tendsto_integral_Ioi (N : ℝ) hhi.norm
    tendsto_natCast_atTop_atTop
  have hL := ((hsumint.add ((hf0.sub_const (f N)).div_const 2)).sub
    ((hg0.sub_const (g N)).div_const 12)).norm
  have hR := hIH.const_mul (1 / 12 : ℝ)
  have hlim := le_of_tendsto_of_tendsto hL hR
    (show ∀ᶠ M : ℕ in atTop,
      ‖((∑ k ∈ Finset.Ico N M, f k) - (∫ x in (N : ℝ)..M, f x)) +
        (f M - f N) / 2 - (g M - g N) / 12‖ ≤
        (1 / 12 : ℝ) * ∫ x in (N : ℝ)..M, ‖h x‖ from by
      filter_upwards [eventually_ge_atTop N] with M hM
      convert finite_error_le N M hM hf hg hc using 1 <;> congr 1 <;> ring)
  convert hlim using 1 <;> congr 1 <;> ring

end TernaryGoldbach.RSBounds.BacklundEulerMaclaurin
end


end Conjectures.Goldbach.GmDirichletZeroCountAux
