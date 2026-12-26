import Mathlib
import Conjectures.TriangleLogSaving.Dy17.Switch

open Finset ArithmeticFunction Filter
open scoped BigOperators
noncomputable section
namespace DYSeparation

def U (L : ℝ) (f : ℝ → ℝ) := weighted L f * squareK

lemma U_eq (L : ℝ) (f : ℝ → ℝ) : U L f = G L f * Z := by
  unfold U G squareK
  rw [mul_assoc, mul_comm Z]

lemma model_eq (L θ : ℝ) (f : ℝ → ℝ) (m : ℕ) :
    model L θ f m =
    (∑ d ∈ m.divisors, lm d / L * U L f (m/d)) - (1-θ)*U L f m := by
  have h (z : ℕ) (hz : z ∈ m.divisors) :
      G L f z * (normL L (m/z) - (1-θ)) =
      G L f z * ArithmeticFunction.log (m/z) / L - (1-θ) * (G L f z * Z (m/z)) := by
    rw [zpos (Nat.pos_of_mem_divisors (div_mem hz)), ArithmeticFunction.log_apply]
    unfold normL lg
    ring
  have he : G L f * ArithmeticFunction.log = lm * U L f := by
    rw [U_eq, ← lm_Z, mul_left_comm]
  unfold model
  rw [sum_congr rfl h, sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← mulDiv, ← mulDiv,
    he, ← U_eq, mulDiv lm, Finset.sum_div]
  congr 1
  exact sum_congr rfl fun d _ => by ring

variable {X : ℕ} {θ : ℝ} {I : Finset ℕ} {h : ℕ → ℝ}

def err (X m : ℕ) := (4 + 2*sqError X m) / lg X

lemma err_nn (s : Tests X θ I h) (m : ℕ) : 0 ≤ err X m :=
  div_nonneg (by linarith [sqError_nn X m]) s.pos.le

lemma norm_le_one {d : ℕ} (hl : 0 < lg X) (hd : d ∈ box X) :
    normL (lg X) d ≤ 1 :=
  (div_le_one hl).mpr (lg_mono (box_pos hd) (box_le hd))

lemma U_approx (s : Tests X θ I h) (w : Window θ) {m d : ℕ}
    (hm : m ∈ I) (hd : d ∈ m.divisors) :
    |U (lg X) w.f (m/d) - w.f (normL (lg X) d)| ≤ w.C * err X m := by
  have hmi := s.sub hm
  have hl := s.pos
  have hd' := Nat.pos_of_mem_divisors hd
  have hz := Nat.pos_of_mem_divisors (div_mem hd)
  have hs : (∑ x ∈ (m/d).divisorsAntidiagonal, sf x.1 * squareK x.2) = 1 := by
    rw [← ArithmeticFunction.mul_apply, sf_squareK, zpos hz]
  have hgg : 0 ≤ w.C * err X m := mul_nonneg w.reg.pos (err_nn s m)
  unfold U
  rw [ArithmeticFunction.mul_apply, ← one_mul (w.f (normL (lg X) d)), ← hs, Finset.sum_mul,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hc : (∑ x ∈ (m/d).divisorsAntidiagonal, sf x.1 * squareK x.2 * (w.C * err X m)) =
      w.C * err X m := by rw [← Finset.sum_mul, hs, one_mul]
  refine le_trans ?_ hc.le
  refine sum_le_sum fun x hx => ?_
  change |sf x.1 * liftW _ _ x.1 * squareK x.2 - _| ≤ _
  rw [mul_right_comm, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (sf_nonneg x.1) (squareK_nonneg x.2))]
  rcases squareK_values x.2 with h0|⟨_,j,hj⟩
  · simp [h0]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sf_nonneg x.1) (squareK_nonneg x.2))
  obtain ⟨h1,h2,h12⟩ := ad_product hx
  unfold liftW
  have h3 := normL_nonneg hl x.1
  have h4 := norm_le_one hl (box_sub (box_le hmi) hd)
  refine (w.reg.first _ _ (by linarith) h4).trans (mul_le_mul_of_nonneg_left ?_ w.reg.pos)
  have h5 := normL_mul (lg X) h1 h2
  rw [h12] at h5
  have h6 := normL_mul (lg X) hd' hz
  rw [dmem hd] at h6
  have h7 : normL (lg X) x.2 ≤ 2 * sqError X m / lg X := by
    have hdiv : x.2 ∣ m := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1.trans
      (Nat.mem_divisors.mp (div_mem hd)).1
    rw [hj] at hdiv ⊢
    unfold normL
    rw [lg_pow]
    norm_num
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sqError_ge hmi hdiv) (by norm_num)) hl.le
  rw [show 1 - normL (lg X) x.1 - normL (lg X) d =
      (1 - normL (lg X) m) + normL (lg X) x.2 by linarith]
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg (normL_nonneg hl x.2), err, add_div]
  exact add_le_add (s.near hm) h7

lemma U_small (s : Tests X θ I h) (w : Window θ) {m : ℕ} (hm : m ∈ I) :
    |U (lg X) w.f m| ≤ w.C * err X m := by
  have hd : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,(box_pos (s.sub hm)).ne'⟩
  have hh := U_approx s w hm hd
  rwa [Nat.div_one, show normL (lg X) 1 = 0 by simp [normL,lg], w.zero, sub_zero] at hh

def primeWeight (L : ℝ) (f : ℝ → ℝ) (d : ℕ) :=
  if d.Prime then normL L d * f (normL L d) else 0

lemma elem_error (s : Tests X θ I h) (w : Window θ) {m d : ℕ} (hm : m ∈ I)
    (hd : d ∈ m.divisors) :
    |lm d / lg X * U (lg X) w.f (m/d) - primeWeight (lg X) w.f d| ≤
      lm d / lg X * (3*w.C*err X m) := by
  have hp := w.reg.pos
  have he := err_nn s m
  have hl := s.pos
  have hh := U_approx s w hm hd
  have hv := div_nonneg (lm_nonneg d) hl.le
  unfold primeWeight
  split
  next hpr =>
    rw [show normL (lg X) d = lm d / lg X from
      congrArg (fun x : ℝ => x / lg X) (vonMangoldt_apply_prime hpr).symm, ← mul_sub,
      abs_mul, abs_of_nonneg hv]
    rw [← show normL (lg X) d = lm d / lg X from
      congrArg (fun x : ℝ => x / lg X) (vonMangoldt_apply_prime hpr).symm] at *
    exact mul_le_mul_of_nonneg_left (hh.trans (by nlinarith)) hv
  next hnp =>
    rw [sub_zero, abs_mul, abs_of_nonneg hv]
    by_cases h0 : lm d = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ hv
    have ht : normL (lg X) d ≤ 2 * err X m := by
      unfold normL err
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by
        linarith [pow_sqError (s.sub hm) (Nat.mem_divisors.mp hd).1 hnp h0,sqError_nn X m]) hl.le
    have h1 := (w.bound (normL_nonneg hl d) (norm_le_one hl (box_sub (box_le (s.sub hm)) hd))).trans
      (mul_le_mul_of_nonneg_left ht hp)
    have hr := (abs_sub_abs_le_abs_sub _ _).trans hh
    linarith

def mainTerm (L : ℝ) (f : ℝ → ℝ) (m : ℕ) := ∑ d ∈ m.divisors, primeWeight L f d

lemma weight_error (s : Tests X θ I h) (w : Window θ) {m : ℕ} (hm : m ∈ I) :
    |mainTerm (lg X) w.f m - model (lg X) θ w.f m| ≤ 4*w.C*err X m := by
  rw [abs_sub_comm, model_eq, sub_right_comm, mainTerm, ← sum_sub_distrib]
  have hp := w.reg.pos
  have he := err_nn s m
  have hco : |1-θ| ≤ 1 := by
    have ht := s.lt; have ht' := s.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  have hb := (mul_le_of_le_one_left (abs_nonneg (U (lg X) w.f m)) hco).trans (U_small s w hm)
  refine (add_le_add ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd =>
    elem_error s w hm hd)) hb).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_div, lm_sum]
  have hc := mul_le_of_le_one_left (show 0 ≤ 3*w.C*err X m by positivity) (norm_le_one s.pos (s.sub hm))
  unfold normL at hc
  linarith

lemma sum_err (s : Tests X θ I h) :
    ∑ m ∈ I, err X m ≤ (X:ℝ) * (4+2*sqMass)/lg X := by
  simp only [err]
  rw [← Finset.sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hc : (I.card : ℝ) ≤ X := Nat.cast_le.mpr ((card_le_card s.sub).trans_eq (box_card X))
  exact div_le_div_of_nonneg_right (by linarith [total_sqError s.sub]) s.pos.le

lemma weighted_bound (s : Tests X θ I h) (w : Window θ) {u : ℝ} (hu : 1 ≤ u)
    (hL : lg X = u^3) :
    |∑ m ∈ I, h m * mainTerm (lg X) w.f m| ≤
      4*w.C*((X:ℝ)*(4+2*sqMass)/lg X) +
      4/lg X * ((X:ℝ)*(1 + w.C * (1+(8*u)^2))) := by
  have hp := w.reg.pos
  let S := ∑ m ∈ I, h m * model (lg X) θ w.f m
  rw [← sub_add_cancel (∑ m ∈ I, h m * mainTerm (lg X) w.f m) S]
  refine (abs_add_le ..).trans (add_le_add ?_ (model_bound s w hu hL))
  unfold S
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_err s) (by positivity : 0 ≤ 4*w.C))
  rw [← sum_sub_distrib, Finset.mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => ?_)
  rw [← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (s.bdd m hm)).trans (weight_error s w hm)

end DYSeparation

