import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Core
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Counting
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.WindowBounds
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.GridControl

noncomputable section
open scoped Classical
open Finset
namespace BH01

/-- Uniform normalized bounds for the kernels with prescribed exceptional blocks. -/
structure IncData (B : Blocks) (A b : ℝ) : Prop where
  one : 1 ≤ A
  pos : 0 < b
  tiny : b ≤ β / 32
  point : ∀ I : Finset ℕ, ∀ t : ℝ, 0 < t →
    (E B I t / t^θ)^2 ≤ A^(I.card+1)
  step : ∀ I : Finset ℕ, ∀ h t t' : ℝ, 0 < h → h ≤ 1/2 → 0 < t → t ≤ t' → t' ≤ (1+h)*t →
    ((E B I t' - E B I t)/t^θ)^2 ≤ A^(I.card+1) * (h^b + jumpMass h t)

lemma inc_large (B : Blocks) (I : Finset ℕ) {C t : ℝ} (hC : 1 ≤ C)
    (ht : 1 ≤ t) (he : |E B I t| ≤ C * t^θ / Real.sqrt (Real.log (2+t))) :
    |E B I t| ≤ 2 * C * t^θ := by
  have hlog : 1/2 ≤ Real.log (2+t) :=
    (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by linarith))
  have hsq : 1/2 ≤ Real.sqrt (Real.log (2+t)) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by linarith)]
    linarith
  have ht0 : 0 ≤ t := by linarith
  have hc0 : 0 ≤ C := by linarith
  apply he.trans
  rw [div_le_iff₀ (by linarith : 0 < Real.sqrt (Real.log (2+t)))]
  have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*C*t^θ by positivity)
  linarith

private lemma inc_small (B : Blocks) (I : Finset ℕ) {t : ℝ}
    (ht : 0 < t) (hs : t < 1) : |E B I t| ≤ t^θ := by
  have hz : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr hs
  have h := Real.rpow_le_rpow_of_exponent_ge ht hs.le (show θ ≤ 1 by norm_num [θ])
  rw [Real.rpow_one] at h
  simp only [E, hz, show Icc 1 (0:ℕ) = ∅ by simp, sum_empty, zero_sub, abs_neg,
    abs_mul, abs_of_pos ht]
  exact (mul_le_of_le_one_left ht.le (arith_slope_le B I)).trans h

private lemma inc_low_lin {h t b : ℝ}
    (hh : 0 < h) (hu : h ≤ 1/2) (ht : 0 < t)
    (hs : t < h^(-(1/1600:ℝ))) (hb : b ≤ β/32) :
    h*t/t^θ ≤ h^b := by
  calc
    _ = h * t^(1-θ) := by rw [Real.rpow_sub ht, Real.rpow_one, mul_div_assoc]
    _ ≤ h * (h^(-(1/1600:ℝ)))^(1-θ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht.le hs.le (by norm_num [θ])) hh.le
    _ = h^((1:ℝ)+(-(1/1600:ℝ))*(1-θ)) := by
      rw [Real.rpow_add hh, Real.rpow_one, Real.rpow_mul hh.le]
    _ ≤ h^b := Real.rpow_le_rpow_of_exponent_ge hh (by linarith)
      (hb.trans (by norm_num [θ, β]))

private lemma inc_low_step (B : Blocks) (I : Finset ℕ) {h t t' b : ℝ}
    (hh : 0 < h) (hu : h ≤ 1/2) (ht : 0 < t) (ht' : t ≤ t') (hx : t' ≤ (1+h)*t)
    (hs : t < h^(-(1/1600:ℝ))) (hb : b ≤ β/32) (hb0 : 0 < b) :
    ((E B I t' - E B I t)/t^θ)^2 ≤ 9 * (h^b + jumpMass h t) := by
  have hw := Real.rpow_pos_of_pos ht θ
  have hl := inc_low_lin hh hu ht hs hb
  have hb1 : h^b ≤ 1 := Real.rpow_le_one hh.le (by linarith) hb0.le
  have he := E_jump B I t t' ht ht'
  have hl' : (t'-t)/t^θ ≤ h^b :=
    (div_le_div_of_nonneg_right (by linarith : t'-t ≤ h*t) hw.le).trans hl
  have hm := jumpMass_nonneg h t
  rw [← sq_abs, abs_div, abs_of_pos hw]
  by_cases hj : ⌊t⌋₊ = ⌊t'⌋₊
  · rw [ite_eq_left hj, add_zero] at he
    have hv := (div_le_div_of_nonneg_right he hw.le).trans hl'
    apply (pow_le_pow_left₀ (by positivity) hv 2).trans
    have hb2 : (h^b)^2 ≤ h^b := by
      rw [sq]
      exact mul_le_of_le_one_right (by positivity) hb1
    exact hb2.trans (by linarith [show 0 < h^b by positivity])
  · rw [ite_eq_right hj] at he
    obtain ⟨hj1,ht2⟩ := jump_event ht ht' hu hx hs hj
    have hw1 : 1/2 ≤ t^θ := by
      apply le_trans _ (Real.rpow_le_rpow (by norm_num) ht2 (show 0 ≤ θ by norm_num [θ]))
      have h1 := Real.rpow_le_rpow_of_exponent_ge (show (0:ℝ) < 1/2 by norm_num)
        (by norm_num) (show θ ≤ 1 by norm_num [θ])
      rwa [Real.rpow_one] at h1
    have hv := div_le_div_of_nonneg_right he hw.le
    rw [add_div] at hv
    have hv' : 1 / t^θ ≤ 2 := (div_le_iff₀ hw).mpr (by linarith)
    apply (pow_le_pow_left₀ (by positivity)
      (show |E B I t' - E B I t| / t^θ ≤ 3 by linarith) 2).trans
    linarith [show 0 < h^b by positivity]

private lemma inc_scale {C : ℝ} (hC : 1 ≤ C) (r : ℕ) :
    (2 * C^(r+1))^2 ≤ (9*C^2)^(r+1) := by
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  exact mul_le_mul_of_nonneg_right (by
    have h9 := le_self_pow₀ (by norm_num : (1:ℝ) ≤ 9) (Nat.succ_ne_zero r)
    exact (show (2:ℝ)^2 ≤ 9 by norm_num).trans h9) (pow_nonneg (by linarith) _)

theorem inc_data {B : Blocks} (hk : Kernel B) :
    ∃ A b : ℝ, IncData B A b := by
  obtain ⟨C, δ, hC, hd, hpt, hstep⟩ := hk
  have hC0 : 0 < C := by linarith
  have hC2 : 9 ≤ 9*C^2 := by nlinarith
  let b := min δ (β/32)
  have hb : 0 < b := lt_min hd (by norm_num [β])
  have h1 : 1 ≤ 9*C^2 := by linarith
  refine ⟨9*C^2,b,h1,hb,min_le_right _ _,?_,?_⟩
  · intro I t ht
    have hc : 1 ≤ C^(I.card+1) := one_le_pow₀ hC
    have h : |E B I t| ≤ 2*C^(I.card+1)*t^θ := by
      rcases le_or_gt 1 t with hl | hs
      · exact inc_large B I hc hl (hpt I t hl)
      · exact (inc_small B I ht hs).trans (le_mul_of_one_le_left (by positivity) (by linarith))
    rw [← sq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht θ)]
    exact (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr h) 2).trans
      (inc_scale hC I.card)
  · intro I h t t' hh hu ht ht' hx
    have hm := jumpMass_nonneg h t
    rcases lt_or_ge t (h^(-(1/1600:ℝ))) with hs | hl
    · exact (inc_low_step B I hh hu ht ht' hx hs (min_le_right _ _) hb).trans
        (mul_le_mul_of_nonneg_right (hC2.trans (le_self_pow₀ h1 (Nat.succ_ne_zero _)))
          (by positivity))
    have hvs : |(E B I t' - E B I t) / t^θ| ≤ C^(I.card+1) * h^δ := by
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos ht θ), div_le_iff₀ (by positivity)]
      rw [mul_right_comm]
      exact hstep I h t t' hh hu hl ht' hx
    have hex : (h^δ)^2 ≤ h^b := by
      rw [← Real.rpow_mul_natCast hh.le]
      apply Real.rpow_le_rpow_of_exponent_ge hh (by linarith)
      push_cast
      exact (min_le_left _ _).trans (by linarith)
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hvs 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul ?_ (hex.trans (by linarith)) (sq_nonneg _) (by positivity)
    apply le_trans _ (inc_scale hC I.card)
    exact pow_le_pow_left₀ (by positivity) (by linarith [show 0 < C^(I.card+1) by positivity]) _

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

lemma inc_reweight {x y d M W : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hd : 0 < d)
    (hw : d^(-β) ≤ W) (z : ℝ) (hz : (z/(x/d)^θ)^2 ≤ M) :
    (z/y^θ)^2 ≤ W * M := by
  have hy := hx.trans_le hxy
  have hθx := Real.rpow_pos_of_pos hx θ
  have hθd := Real.rpow_pos_of_pos hd θ
  have hpow : d^β = (d^θ)^2 := by
    rw [← Real.rpow_mul_natCast hd.le]
    norm_num [β, θ]
  calc
    _ ≤ (z / x^θ)^2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hθx)
        (pow_le_pow_left₀ hθx.le (Real.rpow_le_rpow hx.le hxy (by norm_num [θ])) _)
    _ = d^(-β) * (z/(x/d)^θ)^2 := by
      rw [Real.rpow_neg hd.le, hpow, Real.div_rpow hx.le hd.le]
      field_simp
    _ ≤ W * M := mul_le_mul hw hz (sq_nonneg _)
      (le_trans (Real.rpow_nonneg hd.le _) hw)

lemma inc_ratio {x y d M : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hd : 0 < d)
    (z : ℝ) (hz : (z/(x/d)^θ)^2 ≤ M) :
    (z/y^θ)^2 ≤ d^(-β) * M :=
  inc_reweight hx hxy hd le_rfl z hz

lemma inc_event {x d h : ℝ} (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) :
    x/d ≤ (n:ℝ) ∧ (n:ℝ) ≤ (1+h)*(x/d) ↔
    x/n ≤ d ∧ d ≤ (1+h)*(x/n) := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hd, le_div_iff₀ hd,
    div_le_iff₀ hn', le_div_iff₀ hn']
  simp [mul_comm]

lemma inc_event_prod {x d z h : ℝ} (_hd : 0 < d) (hz : 0 < z) {n : ℕ} (hn : 1 ≤ n)
    (he : x/(d*z) ≤ (n:ℝ) ∧ (n:ℝ) ≤ (1+h)*(x/(d*z))) :
    x/(d*n) ≤ z ∧ z ≤ (1+h)*(x/(d*n)) := by
  rw [← div_div] at he
  rw [← div_div]
  exact (inc_event hz hn).mp he

def incWind (z z' : ℕ → ℕ) (I J : Finset ℕ) (h x : ℝ) (n : ℕ) : ℝ :=
  if x/n ≤ (choiceProd z z' I J : ℝ) ∧ (choiceProd z z' I J : ℝ) ≤ (1+h)*(x/n)
    then 1 else 0

lemma incWind_nonneg (z z' : ℕ → ℕ) (I J : Finset ℕ) (h x : ℝ) (n : ℕ) :
    0 ≤ incWind z z' I J h x n := by
  unfold incWind
  split_ifs <;> norm_num

def incJumps (z z' : ℕ → ℕ) (I : Finset ℕ) (h x : ℝ) : ℝ :=
  ∑ n ∈ jumpList h, ∑ J ∈ I.powerset, incWind z z' I J h x n

lemma incJumps_nonneg (z z' : ℕ → ℕ) (I : Finset ℕ) (h x : ℝ) :
    0 ≤ incJumps z z' I h x := by
  exact sum_nonneg fun n _ => sum_nonneg fun J _ => incWind_nonneg _ _ _ _ _ _ _

lemma inc_atom_piece {B : Blocks} {A b : ℝ} (data : IncData B A b)
    {z z' : ℕ → ℕ} (hz : Valid B z) (hz' : Valid B z')
    {x x' h : ℝ} (hx : 0 < x) (hx' : x ≤ x') (hs : x' ≤ (1+h)*x)
    (hh : 0 < h) (hu : h ≤ 1/2) (I J : Finset ℕ) :
    ((E B I (x'/choiceProd z z' I J) - E B I (x/choiceProd z z' I J)) / x'^θ)^2 ≤
      wt B I * (A^(I.card+1) * (h^b + ∑ n ∈ jumpList h, incWind z z' I J h x n)) := by
  let d := (choiceProd z z' I J : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (choice_pos hz hz' I J)
  apply inc_reweight hx hx' hd (choice_wt hz hz' I J)
  have hx1 : x'/d ≤ (1+h)*(x/d) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hs hd.le
  have heq : jumpMass h (x/d) = ∑ n ∈ jumpList h, incWind z z' I J h x n := by
    apply sum_congr rfl
    intro n hn
    simp only [inc_event hd (mem_Icc.mp hn).1]
    rfl
  rw [← heq]
  exact data.step I h (x/d) (x'/d) hh hu (div_pos hx hd)
    (div_le_div_of_nonneg_right hx' hd.le) hx1

private lemma inc_pow_neg (m : ℕ) (x : ℝ) : ((-1:ℝ)^m * x)^2 = x^2 := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

lemma inc_atom_sq {B : Blocks} {A b : ℝ} (data : IncData B A b)
    {z z' : ℕ → ℕ} (hz : Valid B z) (hz' : Valid B z')
    {x x' h : ℝ} (hx : 0 < x) (hx' : x ≤ x') (hs : x' ≤ (1+h)*x)
    (hh : 0 < h) (hu : h ≤ 1/2) (I : Finset ℕ) :
    ((atom B z z' I x' - atom B z z' I x)/x'^θ)^2 ≤
      (2:ℝ)^I.card * (wt B I * (A^(I.card+1) *
        ((2:ℝ)^I.card * h^b + incJumps z z' I h x))) := by
  rw [atom, atom, ← sum_sub_distrib, Finset.sum_div]
  simp only [← mul_sub, mul_div_assoc]
  apply le_trans sq_sum_le_card_mul_sum_sq
  rw [card_powerset]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ J ∈ I.powerset,
      wt B I * (A^(I.card+1) * (h^b + ∑ n ∈ jumpList h, incWind z z' I J h x n)) := by
        refine sum_le_sum fun J _ => ?_
        rw [inc_pow_neg]
        exact inc_atom_piece data hz hz' hx hx' hs hh hu I J
    _ = _ := by
      rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_const, card_powerset, nsmul_eq_mul]
      simp only [Nat.cast_pow, Nat.cast_ofNat, incJumps]
      rw [Finset.sum_comm (s := I.powerset)]

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

def incSet (B : Blocks) (s : Finset ℕ) (k : ℕ) : Finset ℕ :=
  s.filter fun i => (B.y i:ℝ) < 2 * dy k

lemma incSet_lt (B : Blocks) (s : Finset ℕ) (k : ℕ) (i : ℕ)
    (hi : i ∈ incSet B s k) : (B.y i:ℝ) ≤ 2 * dy k :=
  (mem_filter.mp hi).2.le

lemma incSet_group (B : Blocks) (s : Finset ℕ) (k : ℕ) :
    group B s k ⊆ (incSet B s k).powerset := by
  intro I hI
  obtain ⟨hs,hY,_⟩ := mem_filter.mp hI
  exact mem_powerset.mpr fun i hi => mem_filter.mpr ⟨mem_powerset.mp hs hi, hY i hi⟩

lemma inc_event_min {x h : ℝ} (hmin : 1 / h ≤ x) (hh : 0 < h) (hu : h ≤ 1/2)
    {n : ℕ} (hn : n ∈ jumpList h) :
    (1/2:ℝ)*h^(-(1/2:ℝ)) ≤ x/n := by
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  have hn' : 0 < (n:ℝ) := by positivity
  have he : (n:ℝ) ≤ 2*h^(-(1/1600:ℝ)) :=
    (Nat.cast_le.mpr hn2).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ hn']
  calc
    _ ≤ 1/2*h^(-(1/2:ℝ))*(2*h^(-(1/1600:ℝ))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = h^(-(1/2:ℝ)+ -(1/1600:ℝ)) := by rw [Real.rpow_add hh]; ring
    _ ≤ h^(-(1:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hh (by linarith) (by norm_num)
    _ = 1/h := by rw [Real.rpow_neg hh.le, Real.rpow_one, one_div]
    _ ≤ x := hmin

lemma inc_jump_sum {B : Blocks} {M b h x K : ℝ} (F : Finset ℕ) (z z' : ℕ → ℕ)
    (hb : b ≤ β/32) (hK : 0 ≤ K) (hmin : 1 / h ≤ x) (hh : 0 < h) (hu : h ≤ 1/2)
    (hw : ∀ V₀ : ℝ, (1/2:ℝ)*h^(-(1/2:ℝ)) ≤ V₀ →
      (∑ I ∈ F.powerset, M^I.card * (∏ i ∈ I, (B.y i:ℝ)^(-β)) *
        ∑ J ∈ I.powerset,
          if V₀ ≤ (choiceProd z z' I J : ℝ) ∧ (choiceProd z z' I J : ℝ) ≤ (1+h)*V₀
          then (1:ℝ) else 0) ≤ K * h^(β/8)) :
    (∑ I ∈ F.powerset, M^I.card * wt B I * incJumps z z' I h x) ≤ 2 * K * h^b := by
  unfold incJumps
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _n ∈ jumpList h, K * h^(β/8) := by
      refine sum_le_sum fun n hn => ?_
      simpa only [incWind, wt, mul_sum] using hw (x/n) (inc_event_min hmin hh hu hn)
    _ ≤ (2 * h^(-(1/1600:ℝ))) * (K * h^(β/8)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (jump_card hh) (by positivity)
    _ = 2 * K * h^(-(1/1600:ℝ) + β/8) := by rw [Real.rpow_add hh]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh (by linarith)
        (hb.trans (by norm_num [β]))) (by positivity)

def incM (p : ℕ) (A : ℝ) : ℝ := 2 * p * 2 * A

lemma incM_one {p : ℕ} {A : ℝ} (hp : 1 ≤ p) (hA : 1 ≤ A) :
    1 ≤ incM p A := by
  unfold incM
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  exact one_le_mul_of_one_le_of_one_le (by linarith) hA

lemma inc_fine_sum {B : Blocks} {A b : ℝ} (data : IncData B A b)
    (s : Finset ℕ) (p k : ℕ) {z z' : ℕ → ℕ} (hz : Valid B z) (hz' : Valid B z')
    {x x' h : ℝ} (hx : 0 < x) (hx' : x ≤ x') (hs : x' ≤ (1+h)*x)
    (hh : 0 < h) (hu : h ≤ 1/2) :
    V B s p k z z' x x' ≤ A *
      (((∑ I ∈ (incSet B s k).powerset, (2 * incM p A)^I.card * wt B I) * h^b) +
        ∑ I ∈ (incSet B s k).powerset, (incM p A)^I.card * wt B I * incJumps z z' I h x) := by
  rw [sum_mul, ← sum_add_distrib, mul_sum]
  have hA := zero_lt_one.trans_le data.one
  have hM : 0 ≤ incM p A := by unfold incM; positivity
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (incSet_group B s k) ?_)
  · refine sum_le_sum fun I _ => ?_
    apply le_trans (mul_le_mul_of_nonneg_left (inc_atom_sq data hz hz' hx hx' hs hh hu I)
      (show 0 ≤ (2*(p:ℝ))^I.card by positivity))
    rw [pow_succ A]
    simp only [incM, mul_pow]
    exact le_of_eq (by ring)
  · intro I _ _
    have ht := wt_pos B I
    have hj := incJumps_nonneg z z' I h x
    positivity

theorem inc_fine {B : Blocks} {A b ε : ℝ} (data : IncData B A b)
    {p : ℕ} (hp : 1 ≤ p) (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : Finset ℕ) (k : ℕ) (z z' : ℕ → ℕ),
      Valid B z → Valid B z' → ∀ x x' h : ℝ,
      0 < h → h ≤ 1/2 → 1/h ≤ x → x ≤ x' → x' ≤ (1+h)*x →
      V B s p k z z' x x' ≤ C * (dy k)^ε * h^b := by
  have hM := incM_one hp data.one
  obtain ⟨L,hL,all⟩ := shift_all B (by linarith : 1 ≤ 2 * incM p A) he
  obtain ⟨K,hK,window⟩ := shift_short B hM he
  have hA := zero_lt_one.trans_le data.one
  refine ⟨A * (L + 2*K), one_le_mul_of_one_le_of_one_le data.one (by linarith), ?_⟩
  intro s k z z' hz hz' x x' h hh hu hmin hx' hs
  have hx := lt_of_lt_of_le (by positivity) hmin
  have hw := window _ _ (dy_two k) (incSet_lt B s k) z z' hz hz' h
  have hK' : 0 ≤ K * (dy k)^ε := by
    have := dy_positive k
    positivity
  have hj := inc_jump_sum (B := B) (M := incM p A) (incSet B s k) z z'
    data.tiny hK' hmin hh hu (fun v hv => hw v hh hu hv)
  apply (inc_fine_sum data s p k hz hz' hx hx' hs hh hu).trans
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right (all _ _ (dy_two k) (incSet_lt B s k)) (by positivity)) hj)
     hA.le) ?_
  exact le_of_eq (by ring)

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

def SquareBudget (B : Blocks) : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (s : Finset ℕ) (k : ℕ) (z z' : ℕ → ℕ), Valid B z → Valid B z' →
    (∀ N : ℕ, (∑ L ∈ range N, (V B s p k z z' 0 (2^L))^2) ≤ C * dy k) ∧
    (∀ N j i : ℕ, i < 2^j →
      (∑ L ∈ Icc (j+1) N, (V B s p k z z' (gridPt L j i) (gridPt L (j+1) (2*i+1)))^2)
        ≤ C * dy k)

namespace GridSquare

def Fourth (B : Blocks) (C : ℝ) : Prop :=
  ∀ I : Finset ℕ, ∀ d : ℕ, 0 < d →
    ∀ r : ℝ, 1 ≤ r → r ≤ 2 → ∀ N : ℕ,
    (∑ L ∈ range N, (E B I ((2^L*r)/d)/(2^L*r)^θ)^4) ≤ C^(I.card+1)*(d:ℝ)^(-4*θ)

lemma fourth_sum {α : Type} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i)^4 ≤ (s.card:ℝ)^3 * ∑ i ∈ s, f i^4 := by
  calc
    _ = ((∑ i ∈ s, f i)^2)^2 := by ring
    _ ≤ ((s.card:ℝ) * ∑ i ∈ s, f i^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) sq_sum_le_card_mul_sum_sq _
    _ = (s.card:ℝ)^2 * (∑ i ∈ s, f i^2)^2 := mul_pow _ _ _
    _ ≤ (s.card:ℝ)^2 * ((s.card:ℝ) * ∑ i ∈ s, (f i^2)^2) :=
      mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg _)
    _ = _ := by simp_rw [← pow_mul]; ring

lemma triangle (s : Finset (Finset ℕ)) (N : ℕ)
    (f : Finset ℕ → ℕ → ℝ) (g : Finset ℕ → ℝ)
    (hg : ∀ I, 0 ≤ g I)
    (h : ∀ I ∈ s, (∑ L ∈ range N, f I L ^ 2) ≤ (g I)^2) :
    (∑ L ∈ range N, (∑ I ∈ s, f I L)^2) ≤ (∑ I ∈ s, g I)^2 := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun I hI => ?_
  rw [sum_comm]
  refine sum_le_sum fun J hJ => ?_
  refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg (hg I) (hg J))).mp ?_)
  rw [sq_abs, mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul (h I hI) (h J hJ) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

variable {B : Blocks} {z z' : ℕ → ℕ} {C r : ℝ}

lemma choice_fourth (hz : Valid B z) (hz' : Valid B z') (hC : 1 ≤ C)
    (hg : Fourth B C) (hr : 1 ≤ r) (hr' : r ≤ 2) (I J : Finset ℕ) (N : ℕ) :
    (∑ L ∈ range N,
      ((-1:ℝ)^J.card * E B I ((2^L*r)/(choiceProd z z' I J : ℝ)) / (2^L*r)^θ)^4) ≤
    C^(I.card+1) * (wt B I)^2 := by
  have he : ((-1:ℝ)^J.card)^4 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  simp_rw [mul_div_assoc ((-1:ℝ)^J.card) _ _, mul_pow, he, one_mul]
  apply (hg I _ (choice_pos hz hz' I J) r hr hr' N).trans
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hC) _)
  have h4 : (choiceProd z z' I J : ℝ)^(-4*θ) =
      ((choiceProd z z' I J : ℝ)^(-β))^2 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num [θ, β]
  rw [h4]
  exact pow_le_pow_left₀ (by positivity) (choice_wt hz hz' I J) _

lemma atom_fourth (hz : Valid B z) (hz' : Valid B z') (hC : 1 ≤ C)
    (hg : Fourth B C) (hr : 1 ≤ r) (hr' : r ≤ 2) (I : Finset ℕ) (N : ℕ) :
    (∑ L ∈ range N, (atom B z z' I (2^L*r) / (2^L*r)^θ)^4) ≤
      ((2:ℝ)^I.card)^4 * (C^(I.card+1) * (wt B I)^2) := by
  let f := fun L : ℕ => fun J : Finset ℕ =>
    (-1:ℝ)^J.card * E B I ((2^L*r)/(choiceProd z z' I J : ℝ)) / (2^L*r)^θ
  calc
    _ ≤ ∑ L ∈ range N, (I.powerset.card:ℝ)^3 * ∑ J ∈ I.powerset, f L J ^ 4 := by
      refine sum_le_sum fun L _ => ?_
      rw [atom, sum_div]
      exact fourth_sum I.powerset (f L)
    _ = (I.powerset.card:ℝ)^3 * ∑ J ∈ I.powerset, ∑ L ∈ range N, f L J ^ 4 := by
      rw [← mul_sum, sum_comm]
    _ ≤ (I.powerset.card:ℝ)^3 * ∑ _J ∈ I.powerset, C^(I.card+1) * (wt B I)^2 :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun J _ => choice_fourth hz hz' hC hg hr hr' I J N)
        (by positivity)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      ring

lemma piece (hz : Valid B z) (hz' : Valid B z') (hC : 1 ≤ C)
    (hg : Fourth B C) (hr : 1 ≤ r) (hr' : r ≤ 2) (I : Finset ℕ) (N p : ℕ) :
    (∑ L ∈ range N, ((2*(p:ℝ))^I.card *
      ((atom B z z' I (2^L*r) - atom B z z' I 0) / (2^L*r)^θ)^2)^2) ≤
       (C * ((8*(p:ℝ)*C)^I.card * wt B I))^2 := by
  have he (x : ℝ) : (x^2)^2 = x^4 := by ring
  simp_rw [atom_zero, sub_zero, mul_pow _ (_ ^ 2) 2, he]
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (atom_fourth hz hz' hC hg hr hr' I N) (sq_nonneg _)).trans
  have hl : C^(I.card+1) ≤ (C^(I.card+1))^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hC)
  calc
    _ ≤ ((2*(p:ℝ))^I.card)^2 *
        (((2:ℝ)^I.card)^4 * ((C^(I.card+1))^2 * (wt B I)^2)) := by gcongr
    _ = _ := by
      rw [show (8:ℝ) = 2^3 by norm_num, pow_succ C]
      simp_rw [mul_pow, ← pow_mul]
      ring

def Uniform (B : Blocks) (p : ℕ) (A : ℝ) : Prop :=
  ∀ s : Finset ℕ, ∀ k : ℕ, ∀ (z z' : ℕ → ℕ), Valid B z → Valid B z' →
    ∀ r : ℝ, 1 ≤ r → r ≤ 2 → ∀ N : ℕ,
      (∑ L ∈ range N, (V B s p k z z' 0 (2^L*r))^2) ≤ A * dy k

lemma uniform (h : Kernel B) (p : ℕ) (hp : 1 ≤ p) : ∃ A : ℝ, 1 ≤ A ∧ Uniform B p A := by
  obtain ⟨C, hC, hg⟩ := grid_fourth h
  let M := 8 * (p:ℝ) * C
  have hm : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast hp)) hC
  obtain ⟨K,hK,hb⟩ := shift_all B hm (show (0:ℝ) < 1/2 by norm_num)
  have hc0 := zero_le_one.trans hC
  have hm0 := zero_le_one.trans hm
  refine ⟨(C*K)^2,one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC hK),?_⟩
  intro s k z z' hz hz' r hr hr' N
  let F := s.filter (fun i => (B.y i:ℝ) < 2 * dy k)
  let g := fun I : Finset ℕ => M^I.card * wt B I
  have hg0 (I : Finset ℕ) : 0 ≤ g I := mul_nonneg (pow_nonneg hm0 _) (wt_pos _ _).le
  have hsub : group B s k ⊆ F.powerset := by
    intro I hI
    obtain ⟨hs,hlo,_⟩ := mem_filter.mp hI
    refine mem_powerset.mpr fun i hi => ?_
    exact mem_filter.mpr ⟨mem_powerset.mp hs hi, hlo i hi⟩
  have hsum : (∑ I ∈ group B s k, g I) ≤ K * (dy k)^(1/2:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hg0 i)).trans
      (hb (dy k) F (dy_two k) fun _ hi => (mem_filter.mp hi).2.le)
  unfold V
  apply (triangle (group B s k) N
    (fun I L => (2*(p:ℝ))^I.card *
      ((atom B z z' I (2^L*r) - atom B z z' I 0) / (2^L*r)^θ)^2)
    (fun I => C * g I) (fun I => mul_nonneg hc0 (hg0 I))
    (fun I _ => piece hz hz' hC hg hr hr' I N p)).trans
  rw [← mul_sum]
  apply (pow_le_pow_left₀ (mul_nonneg hc0 (sum_nonneg (fun i _ => hg0 i)))
    (mul_le_mul_of_nonneg_left hsum hc0) 2).trans
  rw [← mul_assoc, mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (dy_positive k).le]

lemma norm_increment (a b : ℝ) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    ((b-a)/y^θ)^2 ≤ 2*((a/x^θ)^2+(b/y^θ)^2) := by
  have hp : 0 < x^θ := by positivity
  have hu : x^θ ≤ y^θ := Real.rpow_le_rpow hx.le hy (by norm_num [θ])
  have ha : (a/y^θ)^2 ≤ (a/x^θ)^2 := by
    rw [div_pow,div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hp.le hu _)
  rw [sub_div]
  nlinarith only [ha,sq_nonneg (b/y^θ + a/y^θ)]

lemma edge_square (s : Finset ℕ) (p k : ℕ) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    (V B s p k z z' x y)^2 ≤ 8 * ((V B s p k z z' 0 x)^2 + (V B s p k z z' 0 y)^2) := by
  have hv : V B s p k z z' x y ≤ 2 * (V B s p k z z' 0 x + V B s p k z z' 0 y) := by
    unfold V
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun I _ => ?_
    rw [atom_zero, sub_zero, sub_zero, ← mul_add, mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (norm_increment _ _ hx hy) (by positivity)
  have h0 : 0 ≤ V B s p k z z' x y := sum_nonneg fun _ _ => by positivity
  apply (pow_le_pow_left₀ h0 hv 2).trans
  nlinarith only [sq_nonneg (V B s p k z z' 0 x - V B s p k z z' 0 y)]

def frac (j i : ℕ) : ℝ := 1 + (i:ℝ)/(2:ℝ)^j

lemma frac_lo (j i : ℕ) : 1 ≤ frac j i :=
  le_add_of_nonneg_right (by positivity)

lemma frac_hi {j i : ℕ} (hi : i < 2^j) : frac j i ≤ 2 := by
  have hl : (i:ℝ)/(2:ℝ)^j ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hi.le)
  unfold frac
  linarith only [hl]

lemma frac_step (j i : ℕ) : frac j i ≤ frac (j+1) (2*i+1) := by
  unfold frac
  apply add_le_add_right
  rw [pow_succ]
  push_cast
  field_simp
  linarith

lemma edge_sum {A : ℝ} {p : ℕ} (hs : Uniform B p A) (s : Finset ℕ) (k : ℕ)
    (hz : Valid B z) (hz' : Valid B z') (N j i : ℕ) (hi : i < 2^j) :
    (∑ L ∈ Icc (j+1) N, (V B s p k z z' (gridPt L j i) (gridPt L (j+1) (2*i+1)))^2)
      ≤ (16*A) * dy k := by
  have hi' : 2*i+1 < 2^(j+1) := by rw [pow_succ]; omega
  let f := fun j i L : ℕ => V B s p k z z' 0 (gridPt L j i)
  have hf (l t : ℕ) (hlt : t < 2^l) :
      (∑ L ∈ range (N+1), (f l t L)^2) ≤ A * dy k :=
    hs s k z z' hz hz' (frac l t) (frac_lo _ _) (frac_hi hlt) _
  have hsub : Icc (j+1) N ⊆ range (N+1) := by
    intro L hL
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hL).2)
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
  calc
    _ ≤ ∑ L ∈ range (N+1), 8 * ((f j i L)^2 + (f (j+1) (2*i+1) L)^2) := by
      refine sum_le_sum fun L _ => edge_square s p k ?_ ?_
      · unfold gridPt
        positivity
      · exact mul_le_mul_of_nonneg_left (frac_step j i) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      linarith only [hf j i hi, hf _ _ hi']

end GridSquare

open GridSquare in
theorem square_budget (B : Blocks) (h : Kernel B) : SquareBudget B := by
  intro p hp
  obtain ⟨A,hA,hs⟩ := uniform h p hp
  refine ⟨16*A,one_le_mul_of_one_le_of_one_le (by norm_num) hA,?_⟩
  intro s k z z' hz hz'
  refine ⟨?_,edge_sum hs s k hz hz'⟩
  intro N
  have h0 := hs s k z z' hz hz' 1 le_rfl (by norm_num) N
  simp only [mul_one] at h0
  exact h0.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (zero_le_one.trans hA) (by norm_num)) (dy_positive k).le)

end BH01
end

noncomputable section
open scoped Classical
open Finset
namespace BH01

def incWide (B : Blocks) (i : ℕ) (h : ℝ) : Prop :=
  (B.y i:ℝ)*(1+h) < (B.y (i+1):ℝ)

private lemma inc_charge {B : Blocks} {b h T : ℝ} (_hh : 0 < h)
    {i p : ℕ} (hp : p ∈ cell B i) :
    (B.y i:ℝ)^(-β) * (h^b + jumpMass h (T/p)) ≤ roughFee B b h T i := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
  unfold roughFee
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add (le_add_of_nonneg_right (by split_ifs <;> norm_num))
  unfold jumpMass
  refine sum_le_sum fun n hn => ?_
  have hn' := (mem_Icc.mp hn).1
  by_cases hit : T/p ≤ (n:ℝ) ∧ (n:ℝ) ≤ (1+h)*(T/p)
  · rw [ite_eq_left hit, ite_eq_left (show ∃ r ∈ cell B i,
      T/n ≤ (r:ℝ) ∧ (r:ℝ) ≤ (1+h)*(T/n) from ⟨p, hp, (inc_event hp' hn').mp hit⟩)]
  · rw [ite_eq_right hit]
    split_ifs <;> norm_num

private lemma inc_charge_long {B : Blocks} {b h T : ℝ} (hh : 0 < h)
    {i : ℕ} (hL : incWide B i h) :
    (B.y i:ℝ)^(-β) ≤ roughFee B b h T i := by
  unfold roughFee
  apply le_mul_of_one_le_right (by positivity)
  unfold incWide at hL
  rw [ite_eq_left hL]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity))
    (sum_nonneg fun _ _ => by split_ifs <;> norm_num)

private lemma inc_pair_one {B : Blocks} {A b : ℝ} (data : IncData B A b)
    {i p : ℕ} (hp : p ∈ cell B i) {T : ℝ} (hT : 0 < T) (I : Finset ℕ) :
    (E B I (T/p) / T^θ)^2 ≤ (B.y i:ℝ)^(-β) * A^(I.card+1) := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
  have hle := (mem_Ico.mp (mem_filter.mp hp).1).1
  exact inc_reweight hT le_rfl hp'
    (Real.rpow_le_rpow_of_nonpos (bh_y_pos B i) (Nat.cast_le.mpr hle) (by norm_num [β]))
    _ (data.point I (T/p) (div_pos hT hp'))

private lemma inc_pair_ordered {B : Blocks} {A b h : ℝ} (data : IncData B A b)
    {i p q : ℕ} (hp : p ∈ cell B i) (hq : q ∈ cell B i) (hqp : q ≤ p)
    {T : ℝ} (hT : 0 < T) (hh : 0 < h) (hu : h ≤ 1/2) (I : Finset ℕ)
    (hL : ¬ incWide B i h) :
    ((E B I (T/q) - E B I (T/p)) / T^θ)^2 ≤
      A^(I.card+1) * roughFee B b h T i := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hq).2.pos
  have hle := (mem_Ico.mp (mem_filter.mp hp).1).1
  have hw : (p:ℝ)^(-β) ≤ (B.y i:ℝ)^(-β) :=
    Real.rpow_le_rpow_of_nonpos (bh_y_pos B i) (Nat.cast_le.mpr hle) (by norm_num [β])
  have hqp' : T / p ≤ T / q :=
    div_le_div_of_nonneg_left hT.le hq' (Nat.cast_le.mpr hqp)
  have hx : T / q ≤ (1+h)*(T/p) := by
    have hqL : (B.y i:ℝ) ≤ q := Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp hq).1).1
    have hpH : (p:ℝ) ≤ (B.y (i+1):ℝ) := Nat.cast_le.mpr
      (mem_Ico.mp (mem_filter.mp hp).1).2.le
    have hb := hpH.trans ((le_of_not_gt hL).trans
      (mul_le_mul_of_nonneg_right hqL (by positivity)))
    rw [← mul_div_assoc, div_le_div_iff₀ hq' hp']
    exact (mul_le_mul_of_nonneg_left hb hT.le).trans_eq (by ring)
  have hstep := data.step I h (T/p) (T/q) hh hu (div_pos hT hp') hqp' hx
  apply (inc_reweight hT le_rfl hp' hw _ hstep).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (inc_charge hh hp)
    (pow_nonneg (zero_le_one.trans data.one) _)

private lemma inc_pair {B : Blocks} {A b h : ℝ} (data : IncData B A b)
    {i p q : ℕ} (hp : p ∈ cell B i) (hq : q ∈ cell B i)
    {T : ℝ} (hT : 0 < T) (hh : 0 < h) (hu : h ≤ 1/2) (I : Finset ℕ) :
    ((E B I (T/q) - E B I (T/p)) / T^θ)^2 ≤
      4 * A^(I.card+1) * roughFee B b h T i := by
  have hA := zero_lt_one.trans_le data.one
  by_cases hL : incWide B i h
  · have h1 := inc_pair_one data hp hT I
    have h2 := inc_pair_one data hq hT I
    have h3 := mul_le_mul_of_nonneg_right
      (inc_charge_long (b:=b) (T:=T) hh hL) (pow_nonneg hA.le (I.card+1))
    rw [sub_div]
    have hs := sq_nonneg (E B I (T/q) / T^θ + E B I (T/p) / T^θ)
    nlinarith only [h1,h2,h3,hs]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (pow_nonneg hA.le (I.card+1)) (by norm_num : (1:ℝ) ≤ 4))
    (roughFee_nonneg B b h T i hh))
  rcases le_total q p with hqp|hpq
  · exact inc_pair_ordered data hp hq hqp hT hh hu I hL
  · rw [div_pow, sub_sq_comm, ← div_pow]
    exact inc_pair_ordered data hq hp hpq hT hh hu I hL

private lemma inc_choice_prod {z z' : ℕ → ℕ} {i : ℕ} {U J : Finset ℕ}
    (hi : i ∉ U) (hJ : J ⊆ U) :
    choiceProd z z' (insert i U) J = choiceProd z z' U J * z' i ∧
    choiceProd z z' (insert i U) (insert i J) = choiceProd z z' U J * z i := by
  have hij : i ∉ J := fun h => hi (hJ h)
  constructor
  · unfold choiceProd
    rw [prod_insert hi, ite_eq_right hij, mul_comm]
  · unfold choiceProd
    rw [prod_insert hi, ite_eq_left (mem_insert_self i J), mul_comm]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
    simp [hji]

private lemma inc_atom_insert (B : Blocks) (z z' : ℕ → ℕ) {i : ℕ} {U : Finset ℕ}
    (hi : i ∉ U) (x : ℝ) :
    atom B z z' (insert i U) x =
    ∑ J ∈ U.powerset, (-1:ℝ)^J.card *
      (E B (insert i U) (x / (choiceProd z z' U J:ℝ) / z' i) -
       E B (insert i U) (x / (choiceProd z z' U J:ℝ) / z i)) := by
  rw [atom, sum_powerset_insert hi, ← sum_add_distrib]
  refine sum_congr rfl fun J hJ => ?_
  have hs := mem_powerset.mp hJ
  obtain ⟨h1,h2⟩ := inc_choice_prod (z:=z) (z':=z') hi hs
  rw [h1,h2, Nat.cast_mul, Nat.cast_mul, ← div_div, ← div_div,
    card_insert_of_notMem (fun h => hi (hs h)), pow_succ]
  ring

private lemma inc_rough_piece {B : Blocks} {A b h : ℝ} (data : IncData B A b)
    {z z' : ℕ → ℕ} (hz : Valid B z) (hz' : Valid B z') {U : Finset ℕ} {i : ℕ}
    (hi : i ∉ U) {x : ℝ} (hx : 0 < x) (hh : 0 < h) (hu : h ≤ 1/2) :
    (atom B z z' (insert i U) x / x^θ)^2 ≤ (2:ℝ)^U.card *
      (wt B U * (4 * A^(U.card+2)) *
        ∑ J ∈ U.powerset, roughFee B b h (x / choiceProd z z' U J) i) := by
  rw [inc_atom_insert B z z' hi, Finset.sum_div]
  apply le_trans sq_sum_le_card_mul_sum_sq
  rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun J _ => ?_
  rw [mul_div_assoc, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul,
    show (-1:ℝ)^2 = 1 by norm_num, one_pow, one_mul, mul_assoc (wt B U)]
  have hd : 0 < (choiceProd z z' U J:ℝ) := Nat.cast_pos.mpr (choice_pos hz hz' U J)
  have hc : (insert i U).card + 1 = U.card + 2 := by rw [card_insert_of_notMem hi]
  have he := inc_pair data (hz i) (hz' i) (div_pos hx hd) hh hu (insert i U)
  rw [hc] at he
  exact inc_reweight hx le_rfl hd (choice_wt hz hz' U J) _ he

lemma inc_rough_factor {B : Blocks} {A b h : ℝ} (data : IncData B A b)
    {z z' : ℕ → ℕ} (hz : Valid B z) (hz' : Valid B z') {U : Finset ℕ} {i : ℕ}
    (hi : i ∉ U) {x : ℝ} (hx : 0 < x) (hh : 0 < h) (hu : h ≤ 1/2) (p : ℕ) :
    (2*(p:ℝ))^(insert i U).card * (atom B z z' (insert i U) x / x^θ)^2 ≤
      8*p*A^2 * (incM p A)^U.card * wt B U *
        ∑ J ∈ U.powerset, roughFee B b h (x / choiceProd z z' U J) i := by
  refine (mul_le_mul_of_nonneg_left (inc_rough_piece data hz hz' hi hx hh hu)
    (show 0 ≤ (2*(p:ℝ))^(insert i U).card by positivity)).trans_eq ?_
  rw [card_insert_of_notMem hi, pow_succ, pow_add A]
  simp only [incM, mul_pow]
  ring

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

def incBand (B : Blocks) (s : Finset ℕ) (k : ℕ) : Finset ℕ :=
  s.filter fun i => dy k ≤ (B.y i:ℝ) ∧ (B.y i:ℝ) < 2 * dy k

lemma inc_group_le (B : Blocks) (s : Finset ℕ) (k : ℕ)
    (f : Finset ℕ → ℝ) (g : Finset ℕ → ℕ → ℝ)
    (hn : ∀ U i, 0 ≤ g U i) (hf : ∀ U i, i ∉ U → f (insert i U) ≤ g U i) :
    (∑ I ∈ group B s k, f I) ≤
      ∑ U ∈ (incSet B s k).powerset, ∑ i ∈ incBand B s k, g U i := by
  have hh : ∀ I ∈ group B s k, ∃ i, i ∈ I ∧ i ∈ incBand B s k := by
    intro I hI
    obtain ⟨h1,h2,i,hi,hi'⟩ := mem_filter.mp hI
    exact ⟨i,hi,mem_filter.mpr ⟨mem_powerset.mp h1 hi,hi',h2 i hi⟩⟩
  let e (I : Finset ℕ) := if hI : I ∈ group B s k then (hh I hI).choose else 0
  have he (I : Finset ℕ) (hI : I ∈ group B s k) : e I ∈ I ∧ e I ∈ incBand B s k := by
    simp only [e, dite_eq_left hI]
    exact (hh I hI).choose_spec
  let E (I : Finset ℕ) := (I.erase (e I), e I)
  have hE (I : Finset ℕ) (hI : I ∈ group B s k) : insert (E I).2 (E I).1 = I :=
    insert_erase (he I hI).1
  have hinj : Set.InjOn E ↑(group B s k) := by
    intro I hI J hJ h
    exact (hE I hI).symm.trans ((congrArg (fun x : Finset ℕ × ℕ => insert x.2 x.1) h).trans
      (hE J hJ))
  let G := fun x : Finset ℕ × ℕ => g x.1 x.2
  let S := (incSet B s k).powerset ×ˢ incBand B s k
  have hsub : (group B s k).image E ⊆ S := by
    intro p hp
    obtain ⟨I,hI,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_powerset.mpr
      ((erase_subset _ _).trans (mem_powerset.mp (incSet_group B s k hI))), (he I hI).2⟩
  have hsum : (∑ I ∈ group B s k, f I) ≤ ∑ r ∈ S, G r := by
    apply sum_le_sum_of_injOn E hinj hsub
    · intro I hI
      exact (congrArg f (hE I hI).symm).trans_le (hf (I.erase (e I)) (e I) (notMem_erase _ _))
    · exact fun r _ _ => hn _ _
  simpa only [S, G, sum_product] using hsum

private lemma inc_cost_total (B : Blocks) (b Y T C K : ℝ) (U : Finset ℕ)
    (L : Finset ℕ) (p : ℕ) {z z' : ℕ → ℕ} (hz : Valid B z) (hz' : Valid B z')
    (hC : 0 ≤ C) (hT : 0 < T)
    (h : ∀ x : ℝ, 0 < x →
      (∑ i ∈ L, roughFee B b (Y^(-θ)/2) x i) ≤ K * Y^(-(θ*b))) :
    (∑ i ∈ L, 8*p*C^2 * (incM p C)^U.card * wt B U *
       ∑ J ∈ U.powerset, roughFee B b (Y^(-θ)/2) (T/choiceProd z z' U J) i) ≤
      8*p*C^2 * K * Y^(-(θ*b)) * ((2*incM p C)^U.card * wt B U) := by
  have hM : 0 ≤ incM p C := by unfold incM; positivity
  have hw := wt_pos B U
  rw [← mul_sum, sum_comm]
  calc
    _ ≤ (8*p*C^2 * (incM p C)^U.card * wt B U) *
        ∑ _J ∈ U.powerset, K * Y^(-(θ*b)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun J _ => h _ (div_pos hT (Nat.cast_pos.mpr (choice_pos hz hz' U J)))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
      ring

theorem inc_rough {B : Blocks} {A b ε : ℝ} (data : IncData B A b)
    {p : ℕ} (hp : 1 ≤ p) (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : Finset ℕ) (k : ℕ) (z z' : ℕ → ℕ),
      Valid B z → Valid B z' → ∀ x : ℝ, 0 < x →
      V B s p k z z' 0 x ≤ C * (dy k)^(ε - θ*b) := by
  have hM := incM_one hp data.one
  obtain ⟨L,hL,all⟩ := shift_all B (by linarith : 1 ≤ 2 * incM p A) he
  obtain ⟨K,hK,charge⟩ := roughFee_sum B data.pos data.tiny
  have hA := zero_lt_one.trans_le data.one
  have hD : 1 ≤ 8*(p:ℝ)*A^2 := one_le_mul_of_one_le_of_one_le
    (by have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
        linarith) (one_le_pow₀ data.one)
  refine ⟨8*p*A^2*K*L, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hD hK) hL, ?_⟩
  intro s k z z' hz hz' x hx
  have hY := dy_two k
  have hY' := dy_positive k
  have hh : 0 < (dy k)^(-θ)/2 := by positivity
  have hu : (dy k)^(-θ)/2 ≤ (1:ℝ)/2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num [θ])
  let g (U : Finset ℕ) (i : ℕ) := 8*p*A^2 * (incM p A)^U.card * wt B U *
    ∑ J ∈ U.powerset, roughFee B b ((dy k)^(-θ)/2) (x/choiceProd z z' U J) i
  have g0 (U : Finset ℕ) (i : ℕ) : 0 ≤ g U i := by
    have hw := wt_pos B U
    have hM0 := zero_lt_one.trans_le hM
    exact mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => roughFee_nonneg B b _ _ i hh)
  unfold V
  simp only [atom_zero, sub_zero]
  refine (inc_group_le B s k _ g g0 (fun _ _ hi =>
    inc_rough_factor data hz hz' hi hx hh hu p)).trans ?_
  have lim : ∀ T : ℝ, 0 < T →
      (∑ i ∈ incBand B s k, roughFee B b ((dy k)^(-θ)/2) T i) ≤
      K * (dy k)^(-(θ*b)) := fun T hT =>
    charge (dy k) T hY hT (incBand B s k) (fun _ hi => (mem_filter.mp hi).2)
  apply le_trans (sum_le_sum fun U _ =>
    inc_cost_total B b _ x A K U _ p hz hz' hA.le hx lim)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (all _ _ hY (incSet_lt B s k)) (by positivity)).trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add hY']
  ring

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

private lemma inc_V_triangle (B : Blocks) (s : Finset ℕ) (p k : ℕ) (z z' : ℕ → ℕ)
    {x x' : ℝ} (hx : 0 < x) (hx' : x ≤ x') :
    V B s p k z z' x x' ≤ 2 * (V B s p k z z' 0 x' + V B s p k z z' 0 x) := by
  rw [V, V, V, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro I _
  rw [atom_zero, sub_zero, sub_zero, sub_div, ← mul_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsq : (atom B z z' I x / x'^θ)^2 ≤ (atom B z z' I x / x^θ)^2 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow hx.le hx' (by norm_num [θ])) _)
  nlinarith only [hsq, sq_nonneg (atom B z z' I x' / x'^θ + atom B z z' I x / x'^θ)]

private lemma inc_grid {L j i : ℕ} (hj : j < L) :
    1/(dy j)⁻¹ ≤ gridPt L j i ∧
    gridPt L j i ≤ gridPt L (j+1) (2*i+1) ∧
    gridPt L (j+1) (2*i+1) ≤ (1 + (dy j)⁻¹) * gridPt L j i := by
  have hdy : dy j ≤ (2:ℝ)^L := pow_le_pow_right₀ (by norm_num) hj
  have hl : (2:ℝ)^L ≤ gridPt L j i := by
    unfold gridPt
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have heq : gridPt L (j+1) (2*i+1) = gridPt L j i + (dy j)⁻¹ * (2:ℝ)^L := by
    unfold gridPt dy
    push_cast
    rw [pow_succ (2:ℝ) j]
    field_simp
    ring
  have hy := dy_positive j
  rw [heq, add_mul, one_mul, one_div, inv_inv]
  refine ⟨hdy.trans hl, le_add_of_nonneg_right (by positivity), ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by positivity))

private lemma inc_interpolate {x C Y H b : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (hY : 1 ≤ Y) (hH : 1 ≤ H) (hx : 0 ≤ x)
    (h1 : x ≤ C * Y^(θ*b/8 - θ*b))
    (h2 : x ≤ C * Y^(θ*b/8) * H^(-b)) :
    x ≤ C * Y^(-(θ*b/4)) * H^(-(θ*b/4)) := by
  have hY' := zero_lt_one.trans_le hY
  have hH' := zero_lt_one.trans_le hH
  apply le_of_sq_le_sq _ (by positivity)
  calc
    x^2 ≤ (C * Y^(θ*b/8 - θ*b)) * (C * Y^(θ*b/8) * H^(-b)) := by
      rw [sq]
      exact mul_le_mul h1 h2 hx (by positivity)
    _ = C^2 * Y^(θ*b/8 - θ*b + θ*b/8) * H^(-b) := by
      rw [Real.rpow_add hY']
      ring
    _ ≤ C^2 * (Y^(-(θ*b/4)))^2 * (H^(-(θ*b/4)))^2 := by
      rw [← Real.rpow_mul_natCast hY'.le, ← Real.rpow_mul_natCast hH'.le]
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hY ?_) (sq_nonneg _))
        (Real.rpow_le_rpow_of_exponent_le hH ?_) (by positivity) (by positivity)
      all_goals norm_num [θ]; linarith
    _ = _ := by rw [mul_pow, mul_pow]

private lemma inc_grid_data {B : Blocks} {p : ℕ} {b C : ℝ}
    (hb : 0 < b) (hC : 0 ≤ C)
    (s : Finset ℕ) (k : ℕ) (z z' : ℕ → ℕ)
    (hrough : ∀ x : ℝ, 0 < x → V B s p k z z' 0 x ≤ C * (dy k)^(θ*b/8 - θ*b))
    (hentry : ∀ x x' : ℝ, 0 < x → x ≤ x' →
      V B s p k z z' x x' ≤ C * (dy k)^(θ*b/8 - θ*b))
    (hfine : ∀ x x' h : ℝ, 0 < h → h ≤ 1/2 → 1/h ≤ x → x ≤ x' → x' ≤ (1+h)*x →
      V B s p k z z' x x' ≤ C * (dy k)^(θ*b/8) * h^b) :
    (∀ L : ℕ, V B s p k z z' 0 (2^L) ≤ C * (dy k)^(-(θ*b/4))) ∧
    (∀ L j i : ℕ, j < L → i < 2^j →
      V B s p k z z' (gridPt L j i) (gridPt L (j+1) (2*i+1)) ≤
      C * (dy k)^(-(θ*b/4)) * (dy j)^(-(θ*b/4))) := by
  have hY : 1 ≤ dy k := (by norm_num : (1:ℝ) ≤ 2).trans (dy_two k)
  constructor
  · intro L
    exact (hrough _ (by positivity)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hY (by unfold θ; linarith)) hC)
  · intro L j i hj _
    obtain ⟨hx0,hx',hu⟩ := inc_grid (i:=i) hj
    have hH := dy_two j
    have hpj := dy_positive j
    apply inc_interpolate hb hC hY (by linarith)
    · exact sum_nonneg fun I _ => by positivity
    · exact hentry _ _ ((by positivity : 0 < 1/(dy j)⁻¹).trans_le hx0) hx'
    · rw [Real.rpow_neg hpj.le, ← Real.inv_rpow hpj.le]
      exact hfine _ _ _ (by positivity)
        (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hH) hx0 hx' hu

theorem inc_budget (B : Blocks) (hk : Kernel B) : GridBudget B := by
  obtain ⟨A,b,data⟩ := inc_data hk
  have hb := data.pos
  have hθ : 0 < θ := by norm_num [θ]
  have he : 0 < θ*b/8 := by positivity
  refine ⟨θ*b/4,by positivity,?_⟩
  intro p hp
  obtain ⟨D,hD,rough⟩ := inc_rough data hp he
  obtain ⟨F,hF,fine⟩ := inc_fine data hp he
  obtain ⟨G,hG,msq⟩ := square_budget B hk p hp
  let C := 4*D + F + G
  have hC : 1 ≤ C := by unfold C; linarith
  refine ⟨C,hC,?_⟩
  intro s k z z' hz hz'
  have hY := dy_positive k
  have hr := rough s k z z' hz hz'
  have hf := fine s k z z' hz hz'
  have hpt := inc_grid_data (B:=B) (p:=p) hb (zero_le_one.trans hC) s k z z'
  have h1 : ∀ x : ℝ, 0 < x → V B s p k z z' 0 x ≤ C * (dy k)^(θ*b/8 - θ*b) := by
    intro x hx
    exact (hr _ hx).trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity))
  have h2 : ∀ x x' : ℝ, 0 < x → x ≤ x' →
        V B s p k z z' x x' ≤ C * (dy k)^(θ*b/8 - θ*b) := by
    intro x x' hx hx'
    apply (inc_V_triangle B s p k z z' hx hx').trans
    have hd := mul_le_mul_of_nonneg_right (by unfold C; linarith : 4*D ≤ C)
      (show 0 ≤ (dy k)^(θ*b/8 - θ*b) by positivity)
    linarith only [hd, hr x hx, hr x' (hx.trans_le hx')]
  obtain ⟨h3,h4⟩ := hpt h1 h2 (fun x x' h hh hu hmin hx' hs =>
    (hf x x' h hh hu hmin hx' hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)) (by positivity)))
  obtain ⟨h5,h6⟩ := msq s k z z' hz hz'
  have hg := mul_le_mul_of_nonneg_right (by unfold C; linarith : G ≤ C) hY.le
  exact ⟨h3,h4,fun N => (h5 N).trans hg, fun N j i hi => (h6 N j i hi).trans hg⟩

end BH01

end
