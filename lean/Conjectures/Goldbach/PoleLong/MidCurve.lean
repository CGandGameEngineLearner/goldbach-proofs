import Conjectures.Goldbach.PoleLong.MidDifference

/-! The adaptive step size works even at the smallest nonzero integer height.
It is chosen once per centre, before extracting any differences. -/
noncomputable section
namespace HeckeShadow.Mid
open Finset

private theorem down {n : ℕ} {a b l u : ℝ} (ha : 0 < a) (c p : ℝ)
    (h : jet n (fun x => c*p*x^(p-1)) a b l u) :
    jet (n+1) (fun x => c*x^p) a b l u := by
  refine ⟨_,?_,h⟩
  intro x hx _
  rw [mul_assoc]
  exact (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hx).ne')).const_mul c

theorem curve_jet {c Y : ℝ} (hc : 0 < c) (hy : 0 < Y) :
    jet 6 (fun x => c*x^(11/2:ℝ)) (Y/3) Y (c/√Y) (512*(c/√Y)) := by
  have ha : 0 < Y/3 := by positivity
  iterate 6 apply down ha
  intro x hx hx'
  have hp := ha.trans_le hx
  have hs := Real.sqrt_le_sqrt hx'
  have ht : √Y ≤ 2*√x := by
    rw [← Real.sqrt_sq (show 0 ≤ 2*√x by positivity),mul_pow,Real.sq_sqrt hp.le]
    exact Real.sqrt_le_sqrt (by linarith)
  norm_num
  rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
  constructor <;> field_simp <;> nlinarith [Real.sqrt_pos_of_pos hp]

private theorem step_size {Y K : ℕ} {l : ℝ} (hy : 0 < Y) (hk : 0 < K)
    (hl : 0 < l) (hmin : 1 ≤ l*(Y:ℝ)^6) (hmax : 4096*l*(K:ℝ)^6 ≤ 1) :
    ∃ T : ℕ, 0 < T ∧ K*T ≤ Y ∧ 1 < 262144*(K:ℝ)^6 * (l*(T:ℝ)^6) ∧
      4096*l*((K:ℝ)*T)^6 ≤ 1 := by
  classical
  let P := fun t : ℕ => 4096*l*((K:ℝ)*t)^6 ≤ 1
  let T := Nat.findGreatest P Y
  have h₁ : P 1 := by simpa [P] using hmax
  have ht : 1 ≤ T := Nat.le_findGreatest hy h₁
  have hh : P T := Nat.findGreatest_spec hy h₁
  have hs : K*T < Y := by
    by_contra! h
    have he : (Y:ℝ) ≤ (K:ℝ)*T := by exact_mod_cast h
    have hb := hmin.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) he 6) hl.le)
    unfold P at hh
    linarith
  have hty : T+1 ≤ Y := (Nat.le_mul_of_pos_left T hk).trans_lt hs
  have he : ¬P (T+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self T) hty
  refine ⟨T,ht,hs.le,lt_of_lt_of_le (lt_of_not_ge he) ?_,hh⟩
  calc
    _ ≤ 4096*l*((K:ℝ)*(2*T))^6 := by
      have : ((T+1:ℕ):ℝ) ≤ 2*T := by exact_mod_cast (show T+1 ≤ 2*T by omega)
      gcongr
    _ = _ := by ring

def error (K : ℕ) : ℝ := 1/(2^26*(K:ℝ)^6)

theorem curve_sparse {Y D K : ℕ} {c : ℝ} {S : Finset ℕ}
    (hy : 0 < Y) (hd : 0 < D) (hk : (8*D)^64 ≤ K)
    (hsize : (8192*K^6)^2 ≤ Y) (hc : 0 < c) (hc' : c ≤ 2)
    (hmin : 1 ≤ c*(Y:ℝ)^(11/2:ℝ))
    (hs : ∀ x ∈ S, 0 < x ∧ x ≤ Y ∧ (Y:ℝ)/3 ≤ x ∧
      close (fun t => c*t^(11/2:ℝ)) (error K) x) :
    D*S.card ≤ Y := by
  have hy' : 0 < (Y:ℝ) := by positivity
  have hk' : 0 < K := lt_of_lt_of_le (by positivity) hk
  have hl : 0 < c/√(Y:ℝ) := by positivity
  have hm : 1 ≤ c/√(Y:ℝ)*(Y:ℝ)^6 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have he : (Y:ℝ)^(11/2:ℝ)*√Y = (Y:ℝ)^6 := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hy']
      norm_num
    simpa only [mul_assoc,he] using mul_le_mul_of_nonneg_right hmin
      (Real.sqrt_nonneg (Y:ℝ))
  have hx : 4096*(c/√(Y:ℝ))*(K:ℝ)^6 ≤ 1 := by
    have h : 8192*(K:ℝ)^6 ≤ √Y := Real.le_sqrt_of_sq_le (by exact_mod_cast hsize)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (K:ℝ)^6)]
  obtain ⟨T,ht,hty,h₁,h₂⟩ := step_size hy hk' hl hm hx
  refine sparse (n:=6) (e:=error K) hd ht hk hty (fun x hx => ?_) (curve_jet hc hy') hl
    (by positivity) ?_ ?_
  · obtain ⟨ha,hb,hc₀,he⟩ := hs x hx
    exact ⟨ha,hb,hc₀,by exact_mod_cast hb,he⟩
  · unfold error
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  · have he : 2^6 * error K ≤ 1/4 := by
      have ho : (1:ℝ) ≤ (K:ℝ)^6 := one_le_pow₀ (by exact_mod_cast hk')
      unfold error
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    linarith only [he,h₂]

end HeckeShadow.Mid
