import Conjectures.TriangleLogSaving.Fb11.Basic

noncomputable section
namespace FB11
open Filter Finset
open scoped Classical

namespace CoefCalc
variable {q : ℕ} [NeZero q]

private lemma e_add_integer (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  have h : ((2 * Real.pi * (x + k) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  unfold e
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma phase_val (a : ℤ) (n : ℕ) :
    e (((n : ZMod q).val : ℝ) * ((a:ℝ)/q)) = e (n * ((a:ℝ)/q)) := by
  rw [ZMod.val_natCast]
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let k : ℕ := n/q
  have hn : ((n % q : ℕ) : ℝ) + (q:ℝ) * k = n := by
    exact_mod_cast (show n % q + q * k = n from Nat.mod_add_div n q)
  have hk : (n:ℝ) * ((a:ℝ)/q) = ((n % q : ℕ) : ℝ) * ((a:ℝ)/q) + ((a * (k : ℤ) : ℤ) : ℝ) := by
    push_cast
    field_simp
    linear_combination - (a:ℝ) * hn
  rw [hk, e_add_integer]

private def coef (b : (ZMod q)ˣ → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ x : (ZMod q)ˣ, b x * χ (x : ZMod q)⁻¹

private lemma expansion (b : (ZMod q)ˣ → ℂ) (y : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, coef b χ * χ y) = (q.totient : ℂ) * b y := by
  simp only [coef, Finset.sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ
    (Units.isUnit _), Units.val_inj, mul_ite, mul_zero]
  rw [Fintype.sum_ite_eq', mul_comm]

private lemma coef_norm (b : (ZMod q)ˣ → ℂ) (hb : ∀ u, ‖b u‖ = 1)
    (χ : DirichletCharacter ℂ q) : ‖coef b χ‖ ≤ (q.totient : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, hb, ZMod.inv_coe_unit, DirichletCharacter.unit_norm_eq_one,
    mul_one, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, le_refl]

private lemma invert_unit (a : ℤ) (s : Finset ℕ) (h : ℕ → ℂ)
    (hs : ∀ n ∈ s, ¬ n.Coprime q → h n = 0) :
    let b : (ZMod q)ˣ → ℂ := fun x => e ((x : ZMod q).val * ((a:ℝ)/q))
    (∑ χ : DirichletCharacter ℂ q, coef b χ * (∑ n ∈ s, χ (n : ZMod q) * h n)) =
    (q.totient : ℂ) * ∑ n ∈ s, h n * e (n * ((a:ℝ)/q)) := by
  intro b
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro n hn
  rw [← Finset.sum_mul]
  by_cases hcop : n.Coprime q
  · have he := expansion b (ZMod.unitOfCoprime n hcop)
    rw [ZMod.coe_unitOfCoprime] at he
    rw [he, show b (ZMod.unitOfCoprime n hcop) = e (n * ((a:ℝ)/q)) by
      exact phase_val a n]
    ring
  · simp only [hs n hn hcop, mul_zero, zero_mul]

theorem transfer (a : ℤ) (s : Finset ℕ) (h : ℕ → ℂ)
    (hs : ∀ n ∈ s, ¬ n.Coprime q → h n = 0) (Z : ℝ) (hz : 0 ≤ Z)
    (hc : ∀ χ : DirichletCharacter ℂ q,
      ‖∑ n ∈ s, χ (n : ZMod q) * h n‖ ≤ Z) :
    ‖∑ n ∈ s, h n * e (n * ((a:ℝ)/q))‖ ≤ (q : ℝ) * Z := by
  let b : (ZMod q)ˣ → ℂ := fun x => e ((x : ZMod q).val * ((a:ℝ)/q))
  have hb (x) : ‖b x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  apply le_of_mul_le_mul_left _ hφ
  rw [← Complex.norm_natCast, ← norm_mul, ← invert_unit a s h hs, Complex.norm_natCast]
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, (q.totient : ℝ) * Z := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro χ _
      rw [norm_mul]
      exact mul_le_mul (coef_norm b hb χ) (hc χ) (norm_nonneg _) hφ.le
    _ ≤ _ := by
      rw [sum_const, card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) hz) hφ.le

end CoefCalc

theorem coef_K : ∀ᶠ X : ℕ in atTop, 4 ≤ K X ∧ K X ^ 4 ≤ X := by
  have h := (isLittleO_log_rpow_rpow_atTop ((20:ℕ):ℝ) (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (16:ℝ))] with X hX hlog
  change (16:ℝ) ≤ Real.log X at hlog
  simp only [Real.rpow_natCast,Real.rpow_one] at hX
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hX
  have h16 : (16:ℝ) ≤ (Real.log X)^10 :=
    hlog.trans (le_self_pow₀ (by linarith) (by decide : (10:ℕ) ≠ 0))
  have hl : (16:ℝ) ≤ (H X:ℝ) := h16.trans (Nat.le_ceil _)
  have hu : (H X:ℝ) ≤ 2 * (Real.log X)^10 := by
    have hi := Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.log X)^10)
    unfold H
    linarith only [hi,h16]
  constructor
  · exact Nat.le_sqrt'.mpr (show 16 ≤ H X by exact_mod_cast hl)
  · have hs : (H X : ℝ) ^ 2 ≤ X := calc
      _ ≤ (2 * (Real.log X)^10) ^ 2 := by gcongr
      _ = 4 * (Real.log X)^20 := by ring
      _ ≤ _ := by linarith only [hX]
    have hk : (K X)^2 ≤ H X := Nat.sqrt_le' _
    rw [show (4:ℕ) = 2 * 2 by decide, pow_mul]
    exact (Nat.pow_le_pow_left hk 2).trans (by exact_mod_cast hs)

private lemma coef_band {X Y q p : ℕ} {b : ℝ} (hb : exponent b) (hv : valid X Y)
    (hk : 4 ≤ K X ∧ K X ^ 4 ≤ X) (hq : q ≤ K X) (hp : p ∈ band Y b) :
    p.Prime ∧ q < p ∧ p^2 ≤ Y := by
  obtain ⟨hi,hpr⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have h4 : K X ^ 4 ≤ Y := hk.2.trans hv.1
  have h3 : K X ^ 3 ≤ Y := (Nat.pow_le_pow_right (by omega : 0 < K X) (by decide : 3 ≤ 4)).trans h4
  have hbase : 1 ≤ (Y : ℝ) := by
    exact_mod_cast (one_le_pow₀ (by omega : 1 ≤ K X) (n := 4)).trans h4
  have hxp : (Y:ℝ)^(1/3:ℝ) < p := Nat.lt_of_floor_lt hl
  have hr : (p:ℝ) ≤ (Y:ℝ)^b := (Nat.le_floor_iff (by positivity)).mp hu
  refine ⟨hpr,hq.trans_lt ?_,?_⟩
  · have h3r : (K X:ℝ)^3 ≤ Y := by exact_mod_cast h3
    have hr' : (K X:ℝ) ≤ (Y:ℝ)^(1/3:ℝ) := by
      have hc := Real.rpow_le_rpow (by positivity) h3r (by norm_num : (0:ℝ) ≤ 1/3)
      rw [show (1/3 : ℝ) = ((3:ℕ) : ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast (by positivity) (by decide : (3:ℕ) ≠ 0)] at hc
      rw [show (1/3 : ℝ) = ((3:ℕ) : ℝ)⁻¹ by norm_num]
      exact hc
    exact_mod_cast hr'.trans_lt hxp
  · have hb2 : b ≤ 1/2 := by rcases hb with rfl | rfl <;> norm_num
    have hs := hr.trans (Real.rpow_le_rpow_of_exponent_le hbase hb2)
    have he : (p:ℝ)^2 ≤ (Y:ℝ) := calc
      _ ≤ ((Y:ℝ)^(1/2:ℝ))^2 := by gcongr
      _ = _ := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    exact_mod_cast he

theorem coef_small (b : ℝ) (hb : exponent b) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y → ∀ q : ℕ, 1 ≤ q → q ≤ K X →
      ∀ p ∈ band Y b, q < p := by
  filter_upwards [coef_K] with X hk Y hv q _ hq p hp
  exact (coef_band hb hv hk hq hp).2.1

private lemma coef_prod {X Y p q : ℕ} (hv : valid X Y)
    (hk : 4 ≤ K X ∧ K X ^ 4 ≤ X) (hq : q ≤ K X) (hp : p^2 ≤ Y) :
    p * q ≤ Y / 4 := by
  have hq4 : 4*q ≤ K X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hk.1 hq
  have hq2 : (4*q)^2 ≤ Y := calc
    _ ≤ (K X ^ 2)^2 := Nat.pow_le_pow_left hq4 2
    _ = (K X)^4 := by ring
    _ ≤ _ := hk.2.trans hv.1
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  have hprod : p * (4*q) ≤ Y := by
    have h₁ := Nat.le_sqrt'.mpr hp
    have h₂ := Nat.le_sqrt'.mpr hq2
    exact (Nat.mul_le_mul h₁ h₂).trans (Nat.sqrt_le _)
  rwa [show p * q * 4 = p * (4*q) by ring]

private lemma coef_vanish {X Y x q : ℕ} {b : ℝ} (hb : exponent b) (hv : valid X Y)
    (hk : 4 ≤ K X ∧ K X ^ 4 ≤ X) (h1 : 1 ≤ q) (hq : q ≤ K X)
    (hx : Y / 4 < x) (hn : ¬ x.Coprime q) : f Y b x = 0 := by
  have hY : 1 ≤ Y := by
    exact (one_le_pow₀ (by omega : 1 ≤ K X) (n := 4)).trans (hk.2.trans hv.1)
  have hqx : q < x := by
    have h := coef_prod (p := 1) hv hk hq (by simpa using hY)
    omega
  have hxnp : ¬ x.Prime := fun h =>
    hn (h.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h1 hqx))
  rw [f, ite_eq_right hxnp]
  suffices hs : semi Y b x = 0 by rw [hs, sub_zero]
  unfold semi
  apply sum_eq_zero
  intro p hp
  refine ite_eq_right ?_
  rintro ⟨hd,hr⟩
  obtain ⟨hpr,hqp,hp2⟩ := coef_band hb hv hk hq hp
  have hqr : q < x / p := by
    by_contra! h
    have hle : x ≤ p * q :=
      (Nat.mul_div_cancel' hd).symm.le.trans (Nat.mul_le_mul_left _ h)
    exact hx.not_ge (hle.trans (coef_prod hv hk hq hp2))
  have hpc := hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h1 hqp)
  have hrc := hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h1 hqr)
  exact hn ((Nat.mul_div_cancel' hd) ▸ (Nat.coprime_mul_iff_left.mpr ⟨hpc,hrc⟩))

theorem coef_transfer (b : ℝ) (hb : exponent b) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y →
    ∀ (q : ℕ) [NeZero q], 1 ≤ q → q ≤ K X →
    ∀ (a : ℤ) (u : ℕ), u ∈ box Y → ∀ Z : ℝ, 0 ≤ Z →
      (∀ χ : DirichletCharacter ℂ q,
        ‖∑ x ∈ Finset.Ioc (Y/4) u, χ (x : ZMod q) * (f Y b x : ℂ)‖ ≤ Z) →
      ‖∑ x ∈ Finset.Ioc (Y/4) u, (f Y b x : ℂ) * e ((x:ℝ)*((a:ℝ)/q))‖ ≤
        (q:ℝ) * Z := by
  filter_upwards [coef_K] with X hk Y hv q _ h1 hq a u _ Z hZ hc
  refine CoefCalc.transfer a _ _ ?_ Z hZ hc
  intro x hx hn
  exact_mod_cast coef_vanish hb hv hk h1 hq (mem_Ioc.mp hx).1 hn

end FB11
end
