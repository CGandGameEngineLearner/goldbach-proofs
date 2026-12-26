import Conjectures.TriangleLogSaving.Fb08.Foundation
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.ExponentialSums.VaughanIdentity

noncomputable section
namespace FB08.Minor
open Filter Real
open scoped Classical

def view (α : ℝ) (q : ℕ) : Prop :=
  ∃ a : ℤ, 1 ≤ q ∧ a.natAbs.Coprime q ∧ |α - a/(q:ℝ)| ≤ 1/(q:ℝ)^2

private theorem dirichlet_view {X : ℕ} (hx : 1 ≤ (X:ℝ)) (α d : ℝ)
    (hd : 0 ≤ d) :
    ∃ (a : ℤ) (q : ℕ) (β : ℝ), α = a / (q:ℝ) + β ∧
      view α q ∧ 1 ≤ q ∧ (q:ℝ) ≤ (X:ℝ)^d ∧
      (q:ℝ) * X * |β| ≤ (X:ℝ)^(1-d) := by
  let n := ⌊(X:ℝ)^d⌋₊
  have hx' : 0 < (X:ℝ) := by linarith
  have hn : 0 < n := Nat.floor_pos.mpr (one_le_rpow hx hd)
  obtain ⟨r,hr,hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn
  have hdr : (r.den:ℝ) ≤ n := by exact_mod_cast hden
  have hd0 : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.pos
  refine ⟨r.num, r.den, α-r, by rw [← Rat.cast_def, add_sub_cancel],
    ⟨r.num,r.pos,r.reduced,?_⟩, r.pos, hdr.trans (Nat.floor_le (by positivity)), ?_⟩
  · rw [← Rat.cast_def]
    refine hr.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) hd0.le
  · have ht : |α - (r:ℝ)| * r.den ≤ 1 / ((n:ℝ)+1) := by
      refine (mul_le_mul_of_nonneg_right hr hd0.le).trans_eq ?_
      field_simp
    calc
      _ = |α - (r:ℝ)| * r.den * X := by ring
      _ ≤ (1 / ((n:ℝ) + 1)) * X := mul_le_mul_of_nonneg_right ht hx'.le
      _ ≤ (1 / (X:ℝ)^d) * X :=
        mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le (by positivity) (Nat.lt_floor_add_one _).le) hx'.le
      _ = (X:ℝ)^(1-d) := by rw [rpow_sub hx', rpow_one]; ring

private theorem shift_size {X s : ℕ} (hs : s ≤ D X) :
    (s:ℝ) ≤ 2 * (X:ℝ)^(1/4:ℝ) := by
  have h : s^4 ≤ 2*X := (Nat.le_nthRoot_iff (by decide : (4:ℕ) ≠ 0)).mp hs
  have h' : (s:ℝ)^4 ≤ 2*(X:ℝ) := by exact_mod_cast h
  have ht := Real.rpow_le_rpow (by positivity) h' (by norm_num : (0:ℝ) ≤ ((4:ℕ):ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by decide),
      Real.mul_rpow (by norm_num) (by positivity), Nat.cast_ofNat] at ht
  rw [one_div]
  exact ht.trans (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show (4:ℝ)⁻¹ ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)) (by positivity))

def bound (X : ℕ) : Prop :=
  ∀ (a : ℤ) (q : ℕ) (β : ℝ), 1 ≤ q →
    (q:ℝ) * (1 + X * |β|) ≤ 4 * Real.sqrt X →
    ‖F X ((a:ℝ)/q + β)‖ ≤ (X:ℝ)^(1/200:ℝ) *
      (Real.sqrt (q * (1+X*|β|) * X : ℝ) + (X:ℝ)^(715/1000:ℝ))

private theorem apply_bound {X : ℕ} (hx : 1 ≤ (X:ℝ))
    (hbig : 3 ≤ (X:ℝ)^(1/200:ℝ)) (h : bound X)
    (a : ℤ) (q : ℕ) (β d : ℝ) (hq : 1 ≤ q)
    (hd : 45/100 ≤ d) (hu : d ≤ 1/2)
    (hm : (q:ℝ) * (1 + X * |β|) ≤ 4 * (X:ℝ)^d) :
    ‖F X ((a:ℝ)/q + β)‖ ≤ (X:ℝ)^((1+d)/2+1/100:ℝ) := by
  have hx' : 0 < (X:ℝ) := by linarith
  have hu' : (X:ℝ)^d ≤ Real.sqrt X := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hx hu
  apply (h a q β hq (hm.trans (mul_le_mul_of_nonneg_left hu' (by norm_num)))).trans
  have hs : Real.sqrt (q * (1 + X * |β|) * X : ℝ) ≤ 2 * (X:ℝ)^((1+d)/2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (mul_le_mul_of_nonneg_right hm hx'.le).trans_eq ?_⟩
    rw [mul_pow, ← Real.rpow_mul_natCast hx'.le]
    push_cast
    rw [show (1+d)/2*2 = d+1 by ring, Real.rpow_add_one hx'.ne']
    ring
  have hw : (X:ℝ)^(715/1000:ℝ) ≤ (X:ℝ)^((1+d)/2) :=
    rpow_le_rpow_of_exponent_le hx (by linarith)
  calc
    _ ≤ (X:ℝ)^(1/200:ℝ) * (3 * (X:ℝ)^((1+d)/2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs,hw]) (by positivity)
    _ ≤ (X:ℝ)^(1/200:ℝ) * ((X:ℝ)^(1/200:ℝ) * (X:ℝ)^((1+d)/2)) := by gcongr
    _ = _ := by rw [← rpow_add hx', ← rpow_add hx']; congr 1; ring

theorem all_freq {X : ℕ} (hx : 1 ≤ (X:ℝ))
    (hbig : 3 ≤ (X:ℝ)^(1/200:ℝ)) (h : bound X) (α : ℝ) :
    ‖freq X (f X) α‖ ≤ (X:ℝ)^(76/100:ℝ) := by
  obtain ⟨a,q,β,he,_,hq,hd,he'⟩ := dirichlet_view hx α (1/2) (by norm_num)
  rw [he]
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at he'
  have hm : (q:ℝ) * (1 + X * |β|) ≤ 4 * (X:ℝ)^(1/2:ℝ) := by
    rw [mul_add,mul_one,← mul_assoc]
    linarith only [hd,he',Nat.cast_nonneg (α:=ℝ) q]
  have hb := apply_bound hx hbig h a q β (1/2) hq (by norm_num) le_rfl hm
  rw [show ((1:ℝ)+1/2)/2+1/100 = 76/100 by norm_num] at hb
  exact hb

private theorem rational_shift {q s : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s)
    (a b : ℤ) (β : ℝ) :
    (a:ℝ)/q + β + b/s = (((a*s + b*q : ℤ):ℝ) / (↑(q*s):ℝ)) + β := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  push_cast
  field_simp
  ring

theorem shift_freq {X : ℕ} (hx : 1 ≤ (X:ℝ)) (hbig : 3 ≤ (X:ℝ)^(1/200:ℝ))
    (h : bound X) {α : ℝ}
    (hpush : ∀ q : ℕ, view α q → (X:ℝ)^(1/5:ℝ) ≤ q →
      (q:ℝ) ≤ (X:ℝ)^(4/5:ℝ) → False)
    (b : ℤ) (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ D X) :
    ‖freq X (f X) (α + b / (s:ℝ))‖ ≤ (X:ℝ)^(74/100:ℝ) := by
  obtain ⟨a,q,β,he,hv,hq,hd,he'⟩ := dirichlet_view hx α (4/5) (by norm_num)
  have hq' := (not_le.mp fun ht => hpush q hv ht hd).le
  rw [show (1:ℝ)-4/5 = 1/5 by norm_num] at he'
  have hm : (q:ℝ) * (1 + X * |β|) ≤ 2 * (X:ℝ)^(1/5:ℝ) := by
    rw [mul_add,mul_one,← mul_assoc]
    linarith only [hq',he']
  have hsize : (↑(q*s):ℝ) * (1 + X * |β|) ≤ 4 * (X:ℝ)^(45/100:ℝ) := by
    calc
      _ = (s:ℝ) * (q * (1 + X * |β|)) := by push_cast; ring
      _ ≤ (2 * (X:ℝ)^(1/4:ℝ)) * (2 * (X:ℝ)^(1/5:ℝ)) :=
        mul_le_mul (shift_size hs') hm (by positivity) (by positivity)
      _ = _ := by
        rw [show (45/100:ℝ) = 1/4 + 1/5 by norm_num, rpow_add (by linarith : (0:ℝ) < X)]
        ring
  rw [he, rational_shift hq hs]
  refine (apply_bound hx hbig h (a*s+b*q) (q*s) β (45/100)
    (Nat.mul_pos hq hs) le_rfl (by norm_num) hsize).trans ?_
  exact rpow_le_rpow_of_exponent_le hx (by norm_num)

end FB08.Minor
end

noncomputable section
namespace FB08.Minor
open Filter Real LixiangAnalyticNumberTheory.ExponentialSums
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)
open scoped Classical

-- The prime power correction and the estimate of the initial sum follow
-- our earlier FB10 MinorTheta argument, with new power cutoffs here.
private def theta (x : ℕ) : ℝ := if x.Prime then Real.log x else 0

private def phase (α : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * ↑(α * (n:ℝ)) * Complex.I)

private def arcSum (α : ℝ) (v : ℕ → ℝ) (b : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 b, (v n : ℂ) * phase α n

private theorem amp_phase (α : ℝ) (n : ℕ) : ‖phase α n‖ = 1 := by
  simp [phase, Complex.norm_exp]

private theorem amp_error (α : ℝ) (b : ℕ) (hb : 2 ≤ (b:ℝ)) :
    ‖arcSum α vonMangoldt b - arcSum α theta b‖ ≤
      2 * Real.sqrt b * Real.log b := by
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x := b) (by linarith))
  rw [arcSum, arcSum, ← Finset.sum_sub_distrib, Chebyshev.psi, Chebyshev.theta,
    Finset.sum_filter, Nat.floor_natCast, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have h : theta n ≤ vonMangoldt n := by
    by_cases hn : n.Prime
    · rw [theta, ite_eq_left hn, vonMangoldt_apply_prime hn]
    · rw [theta, ite_eq_right hn]
      exact vonMangoldt_nonneg
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, amp_phase, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]
  exact le_rfl

private theorem amp_vinogradov (α : ℝ) (b q : ℕ) (hb : 2 ≤ (b:ℝ)) (h : view α q) :
    ‖arcSum α theta b‖ ≤
      10000 * ((b:ℝ) * (q:ℝ)^(-(1/2:ℝ)) + (b:ℝ)^(4/5:ℝ) +
        (b:ℝ)^(1/2:ℝ) * (q:ℝ)^(1/2:ℝ)) * Real.log b ^ 4 + 2 * Real.sqrt b * Real.log b := by
  obtain ⟨a,hq,hc,ha⟩ := h
  have hv := vinogradov_prime_exp_sum_bound hq hc ha hb
  have hi : Finset.Icc 1 b = Finset.Ioc 0 b := by
    ext i
    rw [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [Nat.floor_natCast, hi] at hv
  have ht := norm_sub_le (arcSum α vonMangoldt b)
    (arcSum α vonMangoldt b - arcSum α theta b)
  rw [sub_sub_cancel] at ht
  exact ht.trans (add_le_add hv (amp_error α b hb))

private theorem two_rpow {b x d : ℝ} (hb : 0 ≤ b) (h : b ≤ 2*x) (hx : 1 ≤ x)
    (hd : 0 ≤ d) (hu : d ≤ 1) : b^d ≤ 2 * x^d := by
  have hx' : 0 < x := by linarith
  refine (rpow_le_rpow hb h hd).trans ?_
  rw [mul_rpow (by norm_num) hx'.le]
  exact mul_le_mul_of_nonneg_right
    ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu).trans_eq (rpow_one _))
    (by positivity)

private theorem first_term {b x q : ℝ} (hx : 1 ≤ x) (hbx : b ≤ 2*x)
    (hq : x^(1/5:ℝ) ≤ q) :
    b * q^(-(1/2:ℝ)) ≤ 2 * x^(9/10:ℝ) := by
  have hx' : 0 < x := by linarith
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  calc
    _ ≤ 2*x * (x^(1/5:ℝ))^(-(1/2:ℝ)) := by
      rw [rpow_neg hq'.le, rpow_neg (by positivity : 0 ≤ x^(1/5:ℝ))]
      have h := rpow_le_rpow (by positivity) hq (show (0:ℝ) ≤ 1/2 by norm_num)
      exact mul_le_mul hbx (inv_anti₀ (by positivity) h) (by positivity) (by positivity)
    _ = _ := by
      rw [← rpow_mul hx'.le, mul_assoc, mul_comm x, ← rpow_add_one hx'.ne']
      norm_num

private theorem last_term {b x q : ℝ} (hx : 1 ≤ x) (hb : 2 ≤ b) (hbx : b ≤ 2*x)
    (hq : 0 ≤ q) (hu : q ≤ x^(4/5:ℝ)) :
    b^(1/2:ℝ) * q^(1/2:ℝ) ≤ 2 * x^(9/10:ℝ) := by
  have hx' : 0 < x := by linarith
  calc
    _ ≤ (2 * x^(1/2:ℝ)) * (x^(4/5:ℝ))^(1/2:ℝ) :=
      mul_le_mul (two_rpow (by linarith) hbx hx (by norm_num) (by norm_num))
        (rpow_le_rpow hq hu (by norm_num)) (by positivity) (by positivity)
    _ = _ := by
      rw [← rpow_mul hx'.le, mul_assoc, ← rpow_add hx', show (1/2:ℝ) + 4/5*(1/2) = 9/10 by norm_num]

private theorem block_size {b x q K : ℝ} (hx : 1 ≤ x) (hb : 2 ≤ b) (hbx : b ≤ 2*x)
    (hq : x^(1/5:ℝ) ≤ q) (hu : q ≤ x^(4/5:ℝ)) (hk : 1 ≤ K) (hl : log b ≤ K) :
    10000 * (b * q^(-(1/2:ℝ)) + b^(4/5:ℝ) +
        b^(1/2:ℝ) * q^(1/2:ℝ)) * log b ^ 4 + 2 * sqrt b * log b ≤
      60004 * x^(9/10:ℝ) * K^4 := by
  have hx' : 0 < x := by linarith
  have hb' : 0 < b := by linarith
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hf := first_term hx hbx hq
  have hg := last_term hx hb hbx hq'.le hu
  have hm : b^(4/5:ℝ) ≤ 2 * x^(9/10:ℝ) :=
    (two_rpow hb'.le hbx hx (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx (by norm_num)) (by norm_num))
  have hs : sqrt b ≤ 2 * x^(9/10:ℝ) := by
    rw [sqrt_eq_rpow]
    exact (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ b)
      (by norm_num : (1/2:ℝ) ≤ 4/5)).trans hm
  have hl0 : 0 ≤ log b := log_nonneg (by linarith)
  have hm' : log b ≤ K^4 := hl.trans (le_self_pow₀ hk (by decide))
  calc
    _ ≤ 10000 * (2 * x^(9/10:ℝ) + 2 * x^(9/10:ℝ) +
        2 * x^(9/10:ℝ)) * K ^ 4 + 2 * (2 * x^(9/10:ℝ)) * K ^ 4 := by
      gcongr
    _ = _ := by ring

private theorem L_ge {X : ℕ} (hx : 1 ≤ (X:ℝ)) : 1 ≤ L X := by
  unfold L
  linarith only [log_nonneg (show 1 ≤ 2*(X:ℝ) by linarith)]

private theorem absorb_log :
    ∀ᶠ X : ℕ in atTop, 120008 * (L X)^4 ≤ (X:ℝ)^(1/50:ℝ) := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/250 by norm_num)).def zero_lt_one
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^(1/250:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/250)).comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    ht.eventually (eventually_ge_atTop 10000000), eventually_ge_atTop 1] with X h1 h2 hX
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have hu : log X ≤ (X:ℝ)^(1/250:ℝ) := by
    simpa only [Real.norm_of_nonneg (Real.log_natCast_nonneg X),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) (1/250:ℝ)), one_mul] using h1
  have hl : L X ≤ 3 * (X:ℝ)^(1/250:ℝ) := by
    rw [L, log_mul (by norm_num) hx.ne']
    linarith only [hu, h2, Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)]
  have hL := L_ge (show 1 ≤ (X:ℝ) by exact_mod_cast hX)
  calc
    _ ≤ 120008 * (3 * (X:ℝ)^(1/250:ℝ))^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hl 4) (by norm_num)
    _ ≤ (X:ℝ)^(1/250:ℝ) * ((X:ℝ)^(1/250:ℝ))^4 := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [h2]) (by positivity)
    _ = _ := by
      rw [← rpow_mul_natCast hx.le, ← rpow_add hx]
      congr 1
      norm_num

private theorem window_identity {X m : ℕ} (hx : 1 ≤ (X:ℝ))
    (hm : m < 2*X) (α : ℝ) :
    freq X (pw X m) α * (L X : ℂ) =
      arcSum α theta (3*m/4) - arcSum α theta (m/2) := by
  have hw : ∀ q : ℕ, q ∈ win m ↔ q ∈ Finset.Ioc (m/2) (3*m/4) := by
    intro q
    rw [win, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    omega
  have hs : Finset.Ioc (m/2) (3*m/4) ⊆ Finset.Icc 1 (2*X) := by
    intro q hq
    rw [Finset.mem_Ioc] at hq
    rw [Finset.mem_Icc]
    omega
  have hL : (L X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [L_ge hx])
  rw [arcSum, arcSum, ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le (m/2))
      (show m/2 ≤ 3*m/4 by omega), Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), add_sub_cancel_left,
      freq, Finset.sum_mul]
  refine (Finset.sum_subset hs (f := fun q => (pw X m q:ℂ) * e (α * q) * L X) ?_).symm.trans ?_
  · intro q _ hq
    have h : q ∉ Q m := by rw [Q, Finset.mem_filter, hw]; exact fun z => hq z.1
    simp [pw,h]
  · refine Finset.sum_congr rfl ?_
    intro q hq
    have he : e (α * q) = phase α q := by unfold e phase; congr 1; ring
    rw [he]
    by_cases hp : Nat.Prime q
    · have hh : q ∈ Q m := Finset.mem_filter.mpr ⟨(hw q).mpr hq,hp⟩
      rw [pw, ite_eq_left hh, theta, ite_eq_left hp, Complex.ofReal_div]
      field_simp
    · have hh : q ∉ Q m := fun h => hp (Finset.mem_filter.mp h).2
      simp [pw,hh,theta,hp]

theorem no_peak : ∀ᶠ X : ℕ in atTop, ∀ m ∈ Finset.Ico X (2*X),
    ∀ α : ℝ, (X:ℝ)^(92/100:ℝ) < ‖freq X (pw X m) α‖ →
    ∀ q : ℕ, view α q → (X:ℝ)^(1/5:ℝ) ≤ q →
      (q:ℝ) ≤ (X:ℝ)^(4/5:ℝ) → False := by
  filter_upwards [eventually_ge_atTop 4,absorb_log] with X hX hL
  intro m hm α hpeak q hv hq hu
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hm
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx' : 0 < (X:ℝ) := by linarith
  have hk := L_ge hx
  have hs : ∀ b : ℕ, 2 ≤ b → b ≤ 2*X →
      ‖arcSum α theta b‖ ≤ 60004 * (X:ℝ)^(9/10:ℝ) * (L X)^4 := by
    intro b hb hbx
    have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
    have hbx' : (b:ℝ) ≤ 2*X := by exact_mod_cast hbx
    have hl : log b ≤ L X := by
      unfold L
      linarith only [log_le_log (by linarith : 0 < (b:ℝ)) hbx']
    exact (amp_vinogradov α b q hb' hv).trans (block_size hx hb' hbx' hq hu hk hl)
  apply hpeak.not_ge
  calc
    _ ≤ ‖freq X (pw X m) α * (L X:ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ L X)]
      exact le_mul_of_one_le_right (norm_nonneg _) hk
    _ ≤ 60004 * (X:ℝ)^(9/10:ℝ) * (L X)^4 + 60004 * (X:ℝ)^(9/10:ℝ) * (L X)^4 := by
      rw [window_identity hx hhi]
      exact (norm_sub_le _ _).trans (add_le_add
        (hs (3*m/4) (by omega) (by omega)) (hs (m/2) (by omega) (by omega)))
    _ = (X:ℝ)^(9/10:ℝ) * (120008 * (L X)^4) := by ring
    _ ≤ (X:ℝ)^(9/10:ℝ) * (X:ℝ)^(1/50:ℝ) := mul_le_mul_of_nonneg_left hL (by positivity)
    _ = (X:ℝ)^(92/100:ℝ) := by rw [← rpow_add hx']; congr 1; norm_num

end FB08.Minor

namespace FB08
open Filter

theorem peak_control_of_grh_F
    (hF : ∀ᶠ X : ℕ in Filter.atTop, ∀ (a : ℤ) (q : ℕ) (β : ℝ),
      1 ≤ q → (q : ℝ) * (1 + X * |β|) ≤ 4 * Real.sqrt X →
      ‖F X ((a:ℝ)/q + β)‖ ≤ (X:ℝ)^(1/200:ℝ) *
        (Real.sqrt (q * (1+X*|β|) * X : ℝ) + (X:ℝ)^(715/1000:ℝ))) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ m ∈ Finset.Ico X (2*X), PeakControl X (pw X m) (f X) := by
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^(1/200:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/200)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hF, Minor.no_peak, ht.eventually (eventually_ge_atTop 3),
    eventually_ge_atTop 1] with X hf hp hbig hx
  intro m hm
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  refine ⟨Minor.all_freq hx' hbig hf, ?_⟩
  intro α hα
  exact Minor.shift_freq hx' hbig hf (hp m hm α hα)

end FB08
end
