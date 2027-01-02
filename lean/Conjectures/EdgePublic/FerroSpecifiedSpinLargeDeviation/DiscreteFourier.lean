import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.HighBeta

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

open scoped Classical BigOperators

abbrev Vec3 := Fin 3 → ℝ
abbrev Field (l : ℕ) := X l → Vec3

def vdot (u v : Vec3) : ℝ := ∑ a : Fin 3, u a * v a
def vnormSq (u : Vec3) : ℝ := vdot u u
noncomputable def vnorm (u : Vec3) : ℝ := Real.sqrt (vnormSq u)
def vcross (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
def gradF {l : ℕ} (u : Field l) (e : E l) : Vec3 := fun a => u (tip e) a - u e.1 a

noncomputable def phase (l : ℕ) (k x : X l) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin 3, ((k i).val * (x i).val : ℕ) : ℕ) : ℂ) / (R l : ℂ))

noncomputable def fHat (l : ℕ) (u : Field l) (k : X l) (a : Fin 3) : ℂ :=
  ((V l : ℂ)⁻¹) * ∑ x : X l, (u x a : ℂ) * star (phase l k x)

noncomputable def fHatNormSq (l : ℕ) (u : Field l) (k : X l) : ℝ :=
  ∑ a : Fin 3, ‖fHat l u k a‖ ^ 2

noncomputable def lapEig (l : ℕ) (k : X l) : ℝ :=
  ∑ i : Fin 3, 2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) / R l))

def symDist (l : ℕ) (z : ZMod (l + 3)) : ℕ := min z.val (l + 3 - z.val)

def modeInfNorm (l : ℕ) (k : X l) : ℕ :=
  max (symDist l (k 0)) (max (symDist l (k 1)) (symDist l (k 2)))

def lowModes (l K : ℕ) : Finset (X l) :=
  Finset.univ.filter fun k => 0 < modeInfNorm l k ∧ modeInfNorm l k ≤ K

def fundModes (l : ℕ) : Finset (X l) :=
  Finset.univ.filter fun k => (∑ i : Fin 3, symDist l (k i)) = 1

noncomputable def lowField (l K : ℕ) (u : Field l) : Field l :=
  fun x a => (∑ k ∈ lowModes l K, fHat l u k a * phase l k x).re

lemma card_X (l : ℕ) : Fintype.card (X l) = V l := by
  simp [X, V, ZMod.card]

lemma R_cast_eq (l : ℕ) : ((l + 3 : ℕ) : ℝ) = R l := by
  unfold R
  push_cast
  ring

lemma R_complex_eq (l : ℕ) : ((l + 3 : ℕ) : ℂ) = (R l : ℂ) := by
  rw [← R_cast_eq]
  push_cast
  rfl

lemma R_complex_ne_zero (l : ℕ) : (R l : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (R_pos l).ne'

lemma V_complex_ne_zero (l : ℕ) : (V l : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by unfold V; positivity)

lemma vnormSq_nonneg (u : Vec3) : 0 ≤ vnormSq u := by
  unfold vnormSq vdot
  exact Finset.sum_nonneg fun a _ => mul_self_nonneg (u a)

lemma vnorm_nonneg (u : Vec3) : 0 ≤ vnorm u :=
  Real.sqrt_nonneg _

lemma vnorm_sq (u : Vec3) : vnorm u ^ 2 = vnormSq u :=
  Real.sq_sqrt (vnormSq_nonneg u)

lemma vdot_le_vnorm_mul (u v : Vec3) : vdot u v ≤ vnorm u * vnorm v := by
  have hlag : vnormSq u * vnormSq v - vdot u v ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 := by
    unfold vnormSq vdot
    simp only [Fin.sum_univ_three]
    ring
  have hsq : vdot u v ^ 2 ≤ (vnorm u * vnorm v) ^ 2 := by
    rw [mul_pow, vnorm_sq, vnorm_sq]
    have hnn : 0 ≤ (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 := by
      positivity
    linarith
  have hnn : 0 ≤ vnorm u * vnorm v := mul_nonneg (vnorm_nonneg u) (vnorm_nonneg v)
  nlinarith

lemma vnorm_add_le (u v : Vec3) : vnorm (fun a => u a + v a) ≤ vnorm u + vnorm v := by
  have hexp : vnormSq (fun a => u a + v a) = vnormSq u + 2 * vdot u v + vnormSq v := by
    unfold vnormSq vdot
    simp only [Fin.sum_univ_three]
    ring
  have hcs := vdot_le_vnorm_mul u v
  have hsq : vnorm (fun a => u a + v a) ^ 2 ≤ (vnorm u + vnorm v) ^ 2 := by
    rw [vnorm_sq, hexp, show (vnorm u + vnorm v) ^ 2 = vnorm u ^ 2 + 2 * (vnorm u * vnorm v) + vnorm v ^ 2 by ring,
      vnorm_sq, vnorm_sq]
    linarith
  have hnn : 0 ≤ vnorm u + vnorm v := by linarith [vnorm_nonneg u, vnorm_nonneg v]
  have hnn2 : 0 ≤ vnorm (fun a => u a + v a) := vnorm_nonneg _
  nlinarith

lemma vnorm_sub_le (u v w : Vec3) :
    vnorm (fun a => u a - w a) ≤ vnorm (fun a => u a - v a) + vnorm (fun a => v a - w a) := by
  have heq : (fun a => u a - w a) = (fun a => (u a - v a) + (v a - w a)) := by
    funext a; ring
  rw [heq]
  exact vnorm_add_le _ _

lemma vnorm_neg (u : Vec3) : vnorm (fun a => -u a) = vnorm u := by
  unfold vnorm vnormSq vdot
  congr 1
  refine Finset.sum_congr rfl fun a _ => by ring

lemma vnorm_zero_vec : vnorm (fun _ : Fin 3 => (0 : ℝ)) = 0 := by
  unfold vnorm vnormSq vdot
  simp

lemma vnorm_sub_le_add (u v : Vec3) : vnorm (fun a => u a - v a) ≤ vnorm u + vnorm v := by
  have heq : (fun a => u a - v a) = (fun a => u a + (-v a)) := by funext a; ring
  rw [heq]
  exact (vnorm_add_le u (fun a => -v a)).trans_eq (by rw [vnorm_neg])

lemma abs_coord_le_vnorm (u : Vec3) (a : Fin 3) : |u a| ≤ vnorm u := by
  have hle : u a * u a ≤ vnormSq u :=
    Finset.single_le_sum (fun b _ => mul_self_nonneg (u b)) (Finset.mem_univ a)
  have hsq : |u a| ^ 2 ≤ vnorm u ^ 2 := by
    rw [sq_abs, sq, vnorm_sq]
    exact hle
  have h1 : 0 ≤ |u a| := abs_nonneg _
  have h2 : 0 ≤ vnorm u := vnorm_nonneg _
  nlinarith

lemma vnorm_le_of_coord_le (u : Vec3) {c : ℝ} (hc : 0 ≤ c) (h : ∀ a : Fin 3, |u a| ≤ c) :
    vnorm u ≤ c * Real.sqrt 3 := by
  have hsq_coord : ∀ a : Fin 3, u a * u a ≤ c ^ 2 := fun a => by
    have h1 := h a
    have h2 : |u a| ^ 2 ≤ c ^ 2 := by nlinarith [abs_nonneg (u a)]
    rwa [sq_abs, sq] at h2
  have hsum : vnormSq u ≤ 3 * c ^ 2 := by
    unfold vnormSq vdot
    simp only [Fin.sum_univ_three]
    linarith [hsq_coord 0, hsq_coord 1, hsq_coord 2]
  have hsq : vnorm u ^ 2 ≤ (c * Real.sqrt 3) ^ 2 := by
    rw [vnorm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  have h1 : 0 ≤ vnorm u := vnorm_nonneg u
  have h2 : 0 ≤ c * Real.sqrt 3 := mul_nonneg hc (Real.sqrt_nonneg 3)
  nlinarith

lemma star_mul_complex (z w : ℂ) : star (z * w) = star z * star w := by
  rw [Complex.star_def, map_mul]

lemma star_ofReal_complex (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

lemma star_natCast_complex (n : ℕ) : star (n : ℂ) = (n : ℂ) := by
  rw [Complex.star_def, map_natCast]

lemma star_inv_complex (z : ℂ) : star z⁻¹ = (star z)⁻¹ := by
  rw [Complex.star_def, map_inv₀]

lemma star_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := by
  rw [Complex.star_def, map_sum]

lemma mul_star_complex (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']
  push_cast
  rfl

lemma fHatNormSq_nonneg (l : ℕ) (u : Field l) (k : X l) : 0 ≤ fHatNormSq l u k :=
  Finset.sum_nonneg fun a _ => sq_nonneg _

noncomputable def phase1D (l : ℕ) (a b : ZMod (l + 3)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / (R l : ℂ))

lemma exp_two_pi_I : Complex.exp (2 * Real.pi * Complex.I) = 1 := by
  rw [show (2 * Real.pi * Complex.I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_two_pi, Real.sin_two_pi]
  simp

lemma exp_phase_nat_eq_zmod (l n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (R l : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (((n : ZMod (l + 3)).val : ℕ) : ℂ) / (R l : ℂ)) := by
  have hdiv := Nat.div_add_mod n (l + 3)
  rw [← ZMod.val_natCast (n := l + 3) n] at hdiv
  have hcast : (n : ℂ) = (R l : ℂ) * ((n / (l + 3) : ℕ) : ℂ) + (((n : ZMod (l + 3)).val : ℕ) : ℂ) := by
    rw [← R_complex_eq]
    exact_mod_cast hdiv.symm
  have hRne := R_complex_ne_zero l
  have hsplit : 2 * Real.pi * Complex.I * (n : ℂ) / (R l : ℂ) =
      ((n / (l + 3) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
      2 * Real.pi * Complex.I * (((n : ZMod (l + 3)).val : ℕ) : ℂ) / (R l : ℂ) := by
    rw [hcast, mul_add, add_div]
    congr 1
    rw [show 2 * Real.pi * Complex.I * ((R l : ℂ) * ((n / (l + 3) : ℕ) : ℂ)) / (R l : ℂ) =
        (((n / (l + 3) : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) * ((R l : ℂ) / (R l : ℂ)) by ring,
      div_self hRne, mul_one]
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, exp_two_pi_I, one_pow, one_mul]

lemma phase1D_eq (l : ℕ) (a b : ZMod (l + 3)) :
    phase1D l a b = Complex.exp (2 * Real.pi * Complex.I * (((a * b).val : ℕ) : ℂ) / (R l : ℂ)) := by
  unfold phase1D
  rw [exp_phase_nat_eq_zmod]
  have hcast : ((a.val * b.val : ℕ) : ZMod (l + 3)) = a * b := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hcast]

lemma norm_phase1D (l : ℕ) (a b : ZMod (l + 3)) : ‖phase1D l a b‖ = 1 := by
  unfold phase1D
  rw [show 2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / (R l : ℂ) =
      ((2 * Real.pi * ((a.val * b.val : ℕ) : ℝ) / R l : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma phase1D_zero_left (l : ℕ) (b : ZMod (l + 3)) : phase1D l 0 b = 1 := by
  rw [phase1D_eq]
  simp

lemma phase1D_zero_right (l : ℕ) (a : ZMod (l + 3)) : phase1D l a 0 = 1 := by
  rw [phase1D_eq]
  simp

lemma phase1D_add_left (l : ℕ) (a b c : ZMod (l + 3)) :
    phase1D l (a + b) c = phase1D l a c * phase1D l b c := by
  rw [phase1D_eq, phase1D_eq, phase1D_eq, ← Complex.exp_add]
  have harg : 2 * Real.pi * Complex.I * (((a * c).val : ℕ) : ℂ) / (R l : ℂ) +
      2 * Real.pi * Complex.I * (((b * c).val : ℕ) : ℂ) / (R l : ℂ) =
      2 * Real.pi * Complex.I * ((((a * c).val + (b * c).val : ℕ) : ℂ)) / (R l : ℂ) := by
    push_cast; ring
  rw [harg, exp_phase_nat_eq_zmod l ((a * c).val + (b * c).val)]
  have hcast : (((a * c).val + (b * c).val : ℕ) : ZMod (l + 3)) = (a + b) * c := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  rw [hcast]

lemma phase1D_add_right (l : ℕ) (a b c : ZMod (l + 3)) :
    phase1D l a (b + c) = phase1D l a b * phase1D l a c := by
  rw [phase1D_eq, phase1D_eq, phase1D_eq, ← Complex.exp_add]
  have harg : 2 * Real.pi * Complex.I * (((a * b).val : ℕ) : ℂ) / (R l : ℂ) +
      2 * Real.pi * Complex.I * (((a * c).val : ℕ) : ℂ) / (R l : ℂ) =
      2 * Real.pi * Complex.I * ((((a * b).val + (a * c).val : ℕ) : ℂ)) / (R l : ℂ) := by
    push_cast; ring
  rw [harg, exp_phase_nat_eq_zmod l ((a * b).val + (a * c).val)]
  have hcast : (((a * b).val + (a * c).val : ℕ) : ZMod (l + 3)) = a * (b + c) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  rw [hcast]

lemma star_phase1D (l : ℕ) (a b : ZMod (l + 3)) : star (phase1D l a b) = phase1D l (-a) b := by
  have h1 : phase1D l a b * phase1D l (-a) b = 1 := by
    rw [← phase1D_add_left, add_neg_cancel, phase1D_zero_left]
  have h2 : star (phase1D l a b) * phase1D l a b = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', norm_phase1D]
    norm_num
  calc star (phase1D l a b)
      = star (phase1D l a b) * (phase1D l a b * phase1D l (-a) b) := by rw [h1, mul_one]
    _ = (star (phase1D l a b) * phase1D l a b) * phase1D l (-a) b := by ring
    _ = phase1D l (-a) b := by rw [h2, one_mul]

lemma phase1D_neg_right (l : ℕ) (a b : ZMod (l + 3)) : phase1D l a (-b) = star (phase1D l a b) := by
  rw [star_phase1D, phase1D_eq, phase1D_eq]
  rw [show a * (-b) = (-a) * b by ring]

lemma phase1D_natCast_eq (l : ℕ) (z : ZMod (l + 3)) (s : ℕ) :
    phase1D l z (s : ZMod (l + 3)) =
      Complex.exp (((2 * Real.pi * (z.val : ℝ) * (s : ℝ) / R l : ℝ) : ℂ) * Complex.I) := by
  rw [phase1D_eq]
  have hcast : ((z.val * s : ℕ) : ZMod (l + 3)) = z * (s : ZMod (l + 3)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [← hcast, ← exp_phase_nat_eq_zmod]
  congr 1
  push_cast
  ring

lemma norm_exp_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.one_re,
    Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im]
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith

lemma phase1D_one_ne_one {l : ℕ} {a : ZMod (l + 3)} (ha : a ≠ 0) : phase1D l a 1 ≠ 1 := by
  have hval_pos : 0 < a.val := by
    by_contra h0
    have hz : a.val = 0 := by omega
    apply ha
    rw [← ZMod.natCast_zmod_val a, hz, Nat.cast_zero]
  have hval_lt : a.val < l + 3 := ZMod.val_lt a
  have hRpos : 0 < R l := R_pos l
  set θ : ℝ := 2 * Real.pi * (a.val : ℝ) / R l
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    have h1 : (0 : ℝ) < a.val := Nat.cast_pos.mpr hval_pos
    positivity
  have hθ_lt : θ < 2 * Real.pi := by
    dsimp only [θ]
    rw [div_lt_iff₀ hRpos]
    have h1 : (a.val : ℝ) < R l := by rw [← R_cast_eq]; exact_mod_cast hval_lt
    have hpi : 0 < 2 * Real.pi := by positivity
    nlinarith
  have hcos_lt : Real.cos θ < 1 := by
    by_cases hle : θ ≤ Real.pi
    · rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hle⟩ hθ_pos
    · push Not at hle
      rw [← Real.cos_two_pi_sub, ← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  intro heq
  have h1 : phase1D l a ((1 : ℕ) : ZMod (l + 3)) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [phase1D_natCast_eq]
    congr 1
    dsimp only [θ]
    push_cast
    ring
  simp only [Nat.cast_one] at h1
  have hsq := norm_exp_I_sub_one_sq θ
  rw [← h1, heq, sub_self, norm_zero, zero_pow two_ne_zero] at hsq
  linarith

lemma phase1D_sum (l : ℕ) (a : ZMod (l + 3)) :
    ∑ b : ZMod (l + 3), phase1D l a b = if a = 0 then (R l : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [↓reduceIte, phase1D_zero_left, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, R_complex_eq]
  · simp only [ha, ↓reduceIte]
    set S : ℂ := ∑ b : ZMod (l + 3), phase1D l a b
    have hshift : S = S * phase1D l a 1 := by
      dsimp only [S]
      rw [Finset.sum_mul]
      refine (Fintype.sum_equiv (Equiv.addRight (1 : ZMod (l + 3))) _ _ fun b => ?_).symm
      change phase1D l a b * phase1D l a 1 = phase1D l a (b + 1)
      rw [phase1D_add_right]
    have hmul : (phase1D l a 1 - 1) * S = 0 := by
      calc (phase1D l a 1 - 1) * S
          = S * phase1D l a 1 - S := by ring
        _ = 0 := by rw [← hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (phase1D_one_ne_one ha))

lemma phase_eq_prod (l : ℕ) (k x : X l) : phase l k x = ∏ i : Fin 3, phase1D l (k i) (x i) := by
  unfold phase phase1D
  rw [← Complex.exp_sum]
  congr 1
  rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]

lemma phase_comm (l : ℕ) (k x : X l) : phase l k x = phase l x k := by
  unfold phase
  have hsum : (∑ i : Fin 3, ((k i).val * (x i).val : ℕ)) = ∑ i : Fin 3, ((x i).val * (k i).val : ℕ) :=
    Finset.sum_congr rfl fun i _ => Nat.mul_comm (k i).val (x i).val
  rw [hsum]

lemma norm_phase (l : ℕ) (k x : X l) : ‖phase l k x‖ = 1 := by
  rw [phase_eq_prod, norm_prod]
  simp [norm_phase1D]

lemma phase_zero_left (l : ℕ) (x : X l) : phase l 0 x = 1 := by
  rw [phase_eq_prod]
  simp [phase1D_zero_left]

lemma phase_zero_right (l : ℕ) (k : X l) : phase l k 0 = 1 := by
  rw [phase_comm, phase_zero_left]

lemma phase_add_left (l : ℕ) (k k' x : X l) : phase l (k + k') x = phase l k x * phase l k' x := by
  rw [phase_eq_prod, phase_eq_prod, phase_eq_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => phase1D_add_left l (k i) (k' i) (x i)

lemma phase_add_right (l : ℕ) (k x y : X l) : phase l k (x + y) = phase l k x * phase l k y := by
  rw [phase_eq_prod, phase_eq_prod, phase_eq_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => phase1D_add_right l (k i) (x i) (y i)

lemma star_phase (l : ℕ) (k x : X l) : star (phase l k x) = phase l (-k) x := by
  rw [phase_eq_prod, phase_eq_prod, Complex.star_def, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [← Complex.star_def, star_phase1D]; rfl

lemma phase_sum (l : ℕ) (k : X l) :
    ∑ x : X l, phase l k x = if k = 0 then (V l : ℂ) else 0 := by
  have hprod : ∑ x : X l, phase l k x = ∏ i : Fin 3, ∑ z : ZMod (l + 3), phase1D l (k i) z := by
    simp_rw [phase_eq_prod]
    exact (Fintype.prod_sum (fun i z => phase1D l (k i) z)).symm
  rw [hprod]
  simp_rw [phase1D_sum]
  by_cases hk : k = 0
  · subst hk
    simp only [Pi.zero_apply, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hV : (V l : ℂ) = (R l : ℂ) ^ 3 := by
      have h1 := V_eq_R_pow l
      exact_mod_cast h1
    rw [hV]
  · simp only [hk, ↓reduceIte]
    have hex : ∃ i : Fin 3, k i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hk (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem phase_orth (l : ℕ) (k k' : X l) :
    ∑ x : X l, phase l k x * star (phase l k' x) = if k = k' then (V l : ℂ) else 0 := by
  have hterm : ∀ x : X l, phase l k x * star (phase l k' x) = phase l (k - k') x := fun x => by
    rw [star_phase, ← phase_add_left, sub_eq_add_neg]
  simp_rw [hterm]
  rw [phase_sum]
  by_cases h : k = k' <;> simp [h, sub_eq_zero]

lemma phase_orth_k (l : ℕ) (x y : X l) :
    ∑ k : X l, phase l k x * star (phase l k y) = if x = y then (V l : ℂ) else 0 := by
  have hterm : ∀ k : X l, phase l k x * star (phase l k y) = phase l x k * star (phase l y k) := fun k => by
    rw [phase_comm l k x, phase_comm l k y]
  simp_rw [hterm]
  exact phase_orth l x y

lemma symDist_neg (l : ℕ) (z : ZMod (l + 3)) : symDist l (-z) = symDist l z := by
  unfold symDist
  by_cases hz : z = 0
  · subst hz; simp
  · have hval_pos : 0 < z.val := by
      by_contra h0
      apply hz
      rw [← ZMod.natCast_zmod_val z, show z.val = 0 by omega, Nat.cast_zero]
    have hval_lt : z.val < l + 3 := ZMod.val_lt z
    have hneg_val : (-z).val = l + 3 - z.val := by
      have hsum : ((l + 3 - z.val : ℕ) : ZMod (l + 3)) = -z := by
        have h1 : (l + 3 - z.val) + z.val = l + 3 := by omega
        have h2 : (((l + 3 - z.val) + z.val : ℕ) : ZMod (l + 3)) = 0 := by
          rw [h1, ZMod.natCast_self]
        push_cast at h2
        rw [ZMod.natCast_zmod_val] at h2
        calc ((l + 3 - z.val : ℕ) : ZMod (l + 3))
            = ((l + 3 - z.val : ℕ) : ZMod (l + 3)) + z - z := by abel
          _ = 0 - z := by rw [h2]
          _ = -z := by abel
      rw [← hsum, ZMod.val_natCast_of_lt (by omega)]
    rw [hneg_val, show l + 3 - (l + 3 - z.val) = z.val by omega, min_comm]

lemma modeInfNorm_neg (l : ℕ) (k : X l) : modeInfNorm l (-k) = modeInfNorm l k := by
  unfold modeInfNorm
  simp only [Pi.neg_apply, symDist_neg]

lemma mem_lowModes_iff (l K : ℕ) (k : X l) :
    k ∈ lowModes l K ↔ 0 < modeInfNorm l k ∧ modeInfNorm l k ≤ K := by
  unfold lowModes
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma symDist_le_modeInfNorm (l : ℕ) (k : X l) (i : Fin 3) :
    symDist l (k i) ≤ modeInfNorm l k := by
  unfold modeInfNorm
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem fHat_neg (l : ℕ) (u : Field l) (k : X l) (a : Fin 3) :
    fHat l u (-k) a = star (fHat l u k a) := by
  unfold fHat
  have h1 : star ((V l : ℂ)⁻¹) = (V l : ℂ)⁻¹ := by
    rw [star_inv_complex, star_natCast_complex]
  have h2 : star (∑ x : X l, (u x a : ℂ) * star (phase l k x)) =
      ∑ x : X l, (u x a : ℂ) * star (phase l (-k) x) := by
    rw [star_sum_complex Finset.univ (fun x : X l => (u x a : ℂ) * star (phase l k x))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_mul_complex, star_ofReal_complex, star_star, star_phase, neg_neg]
  rw [star_mul_complex ((V l : ℂ)⁻¹) (∑ x : X l, (u x a : ℂ) * star (phase l k x)), h1, h2]

theorem lowField_ofReal (l K : ℕ) (u : Field l) (x : X l) (a : Fin 3) :
    (lowField l K u x a : ℂ) = ∑ k ∈ lowModes l K, fHat l u k a * phase l k x := by
  unfold lowField
  set S : ℂ := ∑ k ∈ lowModes l K, fHat l u k a * phase l k x
  have hconj : star S = S := by
    dsimp only [S]
    rw [star_sum_complex]
    have hterm : ∀ k ∈ lowModes l K,
        star (fHat l u k a * phase l k x) = fHat l u (-k) a * phase l (-k) x := fun k _ => by
      rw [star_mul_complex, fHat_neg, star_phase]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_lowModes_iff, modeInfNorm_neg]
      exact (mem_lowModes_iff l K k).mp hk
    · intro k₁ _ k₂ _ h; exact neg_injective h
    · intro k hk
      refine ⟨-k, ?_, neg_neg k⟩
      rw [mem_lowModes_iff, modeInfNorm_neg]
      exact (mem_lowModes_iff l K k).mp hk
    · intro _ _; rfl
  have him : S.im = 0 := by
    have h1 := congr_arg Complex.im hconj
    rw [Complex.star_def, Complex.conj_im] at h1
    linarith
  exact Complex.ext (by simp) (by simp [him])

lemma plancherel_complex (l : ℕ) (f g : X l → ℂ) :
    ∑ k : X l,
      (((V l : ℂ)⁻¹ * ∑ x : X l, f x * star (phase l k x)) *
       star ((V l : ℂ)⁻¹ * ∑ y : X l, g y * star (phase l k y))) =
    (V l : ℂ)⁻¹ * ∑ x : X l, f x * star (g x) := by
  have hVne := V_complex_ne_zero l
  have hterm : ∀ k : X l,
      ((V l : ℂ)⁻¹ * ∑ x : X l, f x * star (phase l k x)) *
       star ((V l : ℂ)⁻¹ * ∑ y : X l, g y * star (phase l k y)) =
      (V l : ℂ)⁻¹ * (V l : ℂ)⁻¹ *
        ∑ x : X l, ∑ y : X l, f x * star (g y) * (phase l k y * star (phase l k x)) := by
    intro k
    have hstar : star ((V l : ℂ)⁻¹ * ∑ y : X l, g y * star (phase l k y)) =
        (V l : ℂ)⁻¹ * ∑ y : X l, star (g y) * phase l k y := by
      rw [star_mul_complex, star_inv_complex, star_natCast_complex, star_sum_complex]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul_complex, star_star]
    rw [hstar]
    rw [show (V l : ℂ)⁻¹ * (∑ x : X l, f x * star (phase l k x)) *
        ((V l : ℂ)⁻¹ * ∑ y : X l, star (g y) * phase l k y) =
        (V l : ℂ)⁻¹ * (V l : ℂ)⁻¹ *
          ((∑ x : X l, f x * star (phase l k x)) *
           (∑ y : X l, star (g y) * phase l k y)) by ring]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ x : X l,
      ∑ k : X l, ∑ y : X l, f x * star (g y) * (phase l k y * star (phase l k x)) =
        f x * star (g x) * (V l : ℂ) := by
    intro x
    rw [Finset.sum_comm]
    have hy : ∀ y : X l,
        ∑ k : X l, f x * star (g y) * (phase l k y * star (phase l k x)) =
          if y = x then f x * star (g x) * (V l : ℂ) else 0 := by
      intro y
      rw [← Finset.mul_sum, phase_orth_k]
      split_ifs with hyx
      · subst hyx; rfl
      · ring
    simp_rw [hy]
    simp
  simp_rw [hinner]
  rw [← Finset.sum_mul]
  rw [show (V l : ℂ)⁻¹ * (V l : ℂ)⁻¹ * ((∑ x : X l, f x * star (g x)) * (V l : ℂ)) =
      ((V l : ℂ)⁻¹ * (V l : ℂ)) * ((V l : ℂ)⁻¹ * ∑ x : X l, f x * star (g x)) by ring,
    inv_mul_cancel₀ hVne, one_mul]

theorem parseval_field (l : ℕ) (u : Field l) :
    (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (u x) = ∑ k : X l, fHatNormSq l u k := by
  have hcoord : ∀ a : Fin 3,
      (V l : ℝ)⁻¹ * ∑ x : X l, u x a * u x a = ∑ k : X l, ‖fHat l u k a‖ ^ 2 := by
    intro a
    have hp := plancherel_complex l (fun x => (u x a : ℂ)) (fun x => (u x a : ℂ))
    have hL : ∀ k : X l,
        ((V l : ℂ)⁻¹ * ∑ x : X l, (u x a : ℂ) * star (phase l k x)) *
         star ((V l : ℂ)⁻¹ * ∑ y : X l, (u y a : ℂ) * star (phase l k y)) =
        ((‖fHat l u k a‖ ^ 2 : ℝ) : ℂ) := fun k => by
      change fHat l u k a * star (fHat l u k a) = ((‖fHat l u k a‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.star_def, Complex.mul_conj']
      push_cast
      rfl
    have hR : (V l : ℂ)⁻¹ * ∑ x : X l, (u x a : ℂ) * star (u x a : ℂ) =
        (((V l : ℝ)⁻¹ * ∑ x : X l, u x a * u x a : ℝ) : ℂ) := by
      have hterm : ∀ x : X l, (u x a : ℂ) * star (u x a : ℂ) = ((u x a * u x a : ℝ) : ℂ) := fun x => by
        rw [Complex.star_def, Complex.conj_ofReal]
        push_cast
        rfl
      simp_rw [hterm]
      push_cast
      rfl
    simp_rw [hL] at hp
    rw [hR, ← Complex.ofReal_sum] at hp
    exact (Complex.ofReal_injective hp).symm
  unfold vnormSq vdot fHatNormSq
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => hcoord a

theorem fHat_zero (l : ℕ) (u : Field l) :
    fHatNormSq l u 0 = vnormSq (fun a => (V l : ℝ)⁻¹ * ∑ x : X l, u x a) := by
  unfold fHatNormSq vnormSq vdot
  refine Finset.sum_congr rfl fun a _ => ?_
  have h0 : fHat l u 0 a = (((V l : ℝ)⁻¹ * ∑ x : X l, u x a : ℝ) : ℂ) := by
    unfold fHat
    simp only [phase_zero_left, star_one, mul_one]
    push_cast
    rfl
  rw [h0, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]

def axisStep (l : ℕ) (i : Fin 3) (s : ℕ) : X l :=
  fun j => if j = i then (s : ZMod (l + 3)) else 0

lemma axisStep_zero (l : ℕ) (i : Fin 3) : axisStep l i 0 = 0 := by
  ext j
  unfold axisStep
  split_ifs <;> simp

lemma axisStep_succ (l : ℕ) (x : X l) (i : Fin 3) (s : ℕ) :
    x + axisStep l i (s + 1) = tip (x + axisStep l i s, i) := by
  ext j
  unfold axisStep tip
  dsimp only [Pi.add_apply]
  split_ifs with h
  · push_cast; ring
  · simp

lemma tip_eq_add_axisStep (l : ℕ) (x : X l) (i : Fin 3) :
    tip (x, i) = x + axisStep l i 1 := by
  ext j
  unfold tip axisStep
  dsimp only [Pi.add_apply]
  split_ifs <;> simp

lemma phase_axisStep (l : ℕ) (k : X l) (i : Fin 3) (s : ℕ) :
    phase l k (axisStep l i s) = phase1D l (k i) (s : ZMod (l + 3)) := by
  rw [phase_eq_prod, Finset.prod_eq_single i]
  · simp [axisStep]
  · intro j _ hji
    simp [axisStep, hji, phase1D_zero_right]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma fHat_shift (l : ℕ) (u : Field l) (w k : X l) (a : Fin 3) :
    (V l : ℂ)⁻¹ * ∑ x : X l, ((u (x + w) a - u x a : ℝ) : ℂ) * star (phase l k x) =
      (phase l k w - 1) * fHat l u k a := by
  have hsub : ∀ x : X l, ((u (x + w) a - u x a : ℝ) : ℂ) * star (phase l k x) =
      (u (x + w) a : ℂ) * star (phase l k x) - (u x a : ℂ) * star (phase l k x) := by
    intro x; push_cast; ring
  simp_rw [hsub]
  rw [Finset.sum_sub_distrib, mul_sub]
  have hshift : ∑ x : X l, (u (x + w) a : ℂ) * star (phase l k x) =
      phase l k w * ∑ y : X l, (u y a : ℂ) * star (phase l k y) := by
    have heq := Fintype.sum_equiv (Equiv.addRight w)
      (fun x : X l => (u (x + w) a : ℂ) * star (phase l k x))
      (fun y : X l => (u y a : ℂ) * (star (phase l k y) * phase l k w))
      (fun x => by
        change (u (x + w) a : ℂ) * star (phase l k x) =
          (u (x + w) a : ℂ) * (star (phase l k (x + w)) * phase l k w)
        congr 1
        rw [phase_add_right, star_mul_complex]
        have hmul : star (phase l k w) * phase l k w = 1 := by
          rw [mul_comm, mul_star_complex, norm_phase]
          norm_num
        rw [show star (phase l k x) * star (phase l k w) * phase l k w =
            star (phase l k x) * (star (phase l k w) * phase l k w) by ring,
          hmul, mul_one])
    rw [heq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hshift]
  unfold fHat
  ring

lemma fHat_lowField (l K : ℕ) (u : Field l) (k : X l) (a : Fin 3) :
    fHat l (lowField l K u) k a = if k ∈ lowModes l K then fHat l u k a else 0 := by
  conv_lhs => unfold fHat
  simp_rw [lowField_ofReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ k' ∈ lowModes l K,
      ∑ x : X l, fHat l u k' a * phase l k' x * star (phase l k x) =
        if k' = k then fHat l u k a * (V l : ℂ) else 0 := by
    intro k' _
    have h1 : ∀ x : X l, fHat l u k' a * phase l k' x * star (phase l k x) =
        fHat l u k' a * (phase l k' x * star (phase l k x)) := fun _ => by ring
    simp_rw [h1]
    rw [← Finset.mul_sum, phase_orth]
    split_ifs with hk'
    · subst hk'; rfl
    · ring
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_ite_eq']
  split_ifs with hk
  · have hVne := V_complex_ne_zero l
    rw [show (V l : ℂ)⁻¹ * (fHat l u k a * (V l : ℂ)) = ((V l : ℂ)⁻¹ * (V l : ℂ)) * fHat l u k a by ring,
      inv_mul_cancel₀ hVne, one_mul]
  · ring

lemma parseval_grad_inner (l : ℕ) (v u : Field l) :
    ∑ e : E l, vdot (gradF v e) (gradF u e) =
      (V l : ℝ) * ∑ k : X l, lapEig l k * (∑ a : Fin 3, (fHat l v k a * star (fHat l u k a)).re) := by
  have hcoord : ∀ (i a : Fin 3),
      ∑ x : X l, gradF v (x, i) a * gradF u (x, i) a =
        (V l : ℝ) * ∑ k : X l,
          2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) / R l)) *
            (fHat l v k a * star (fHat l u k a)).re := by
    intro i a
    have hgrad_v : ∀ x : X l, gradF v (x, i) a = v (x + axisStep l i 1) a - v x a := fun x => by
      unfold gradF; rw [tip_eq_add_axisStep]
    have hgrad_u : ∀ x : X l, gradF u (x, i) a = u (x + axisStep l i 1) a - u x a := fun x => by
      unfold gradF; rw [tip_eq_add_axisStep]
    have hp := plancherel_complex l
      (fun x => ((v (x + axisStep l i 1) a - v x a : ℝ) : ℂ))
      (fun x => ((u (x + axisStep l i 1) a - u x a : ℝ) : ℂ))
    simp_rw [fHat_shift] at hp
    have hL : ∀ k : X l,
        ((phase l k (axisStep l i 1) - 1) * fHat l v k a) *
         star ((phase l k (axisStep l i 1) - 1) * fHat l u k a) =
        ((2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) / R l)) : ℝ) : ℂ) *
          (fHat l v k a * star (fHat l u k a)) := fun k => by
      rw [star_mul_complex]
      rw [show (phase l k (axisStep l i 1) - 1) * fHat l v k a *
          (star (phase l k (axisStep l i 1) - 1) * star (fHat l u k a)) =
          ((phase l k (axisStep l i 1) - 1) * star (phase l k (axisStep l i 1) - 1)) *
            (fHat l v k a * star (fHat l u k a)) by ring]
      congr 1
      rw [mul_star_complex, phase_axisStep, phase1D_natCast_eq]
      have harg : (2 * Real.pi * ((k i).val : ℝ) * ((1 : ℕ) : ℝ) / R l) =
          2 * Real.pi * ((k i).val : ℝ) / R l := by norm_num
      rw [harg, norm_exp_I_sub_one_sq]
    simp_rw [hL] at hp
    have hR : (V l : ℂ)⁻¹ * ∑ x : X l,
        ((v (x + axisStep l i 1) a - v x a : ℝ) : ℂ) *
          star ((u (x + axisStep l i 1) a - u x a : ℝ) : ℂ) =
        (((V l : ℝ)⁻¹ * ∑ x : X l, gradF v (x, i) a * gradF u (x, i) a : ℝ) : ℂ) := by
      have hterm : ∀ x : X l,
          ((v (x + axisStep l i 1) a - v x a : ℝ) : ℂ) *
            star ((u (x + axisStep l i 1) a - u x a : ℝ) : ℂ) =
          ((gradF v (x, i) a * gradF u (x, i) a : ℝ) : ℂ) := fun x => by
        rw [hgrad_v x, hgrad_u x, Complex.star_def, Complex.conj_ofReal]
        push_cast
        rfl
      simp_rw [hterm]
      push_cast
      rfl
    rw [hR] at hp
    have hre := congr_arg Complex.re hp
    simp only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul] at hre
    have hVne : (V l : ℝ) ≠ 0 := (V_real_pos l).ne'
    calc ∑ x : X l, gradF v (x, i) a * gradF u (x, i) a
        = (V l : ℝ) * ((V l : ℝ)⁻¹ * ∑ x : X l, gradF v (x, i) a * gradF u (x, i) a) := by
            rw [← mul_assoc, mul_inv_cancel₀ hVne, one_mul]
      _ = _ := by rw [← hre]
  calc ∑ e : E l, vdot (gradF v e) (gradF u e)
      = ∑ x : X l, ∑ i : Fin 3, ∑ a : Fin 3, gradF v (x, i) a * gradF u (x, i) a := by
          rw [Fintype.sum_prod_type]
          rfl
    _ = ∑ i : Fin 3, ∑ a : Fin 3, ∑ x : X l, gradF v (x, i) a * gradF u (x, i) a := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ a : Fin 3, (V l : ℝ) * ∑ k : X l,
          2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) / R l)) *
            (fHat l v k a * star (fHat l u k a)).re := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => hcoord i a
    _ = (V l : ℝ) * ∑ k : X l, lapEig l k * (∑ a : Fin 3, (fHat l v k a * star (fHat l u k a)).re) := by
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          have hswap : ∑ a : Fin 3, ∑ i : Fin 3, ∑ k : X l,
              2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) / R l)) *
                (fHat l v k a * star (fHat l u k a)).re =
              ∑ k : X l, ∑ i : Fin 3, ∑ a : Fin 3,
                2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) / R l)) *
                  (fHat l v k a * star (fHat l u k a)).re := by
            calc ∑ a : Fin 3, ∑ i : Fin 3, ∑ k : X l,
                  2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) / R l)) *
                    (fHat l v k a * star (fHat l u k a)).re
                = ∑ a : Fin 3, ∑ k : X l, ∑ i : Fin 3,
                    2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) / R l)) *
                      (fHat l v k a * star (fHat l u k a)).re :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ k : X l, ∑ a : Fin 3, ∑ i : Fin 3,
                    2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) / R l)) *
                      (fHat l v k a * star (fHat l u k a)).re := Finset.sum_comm
              _ = ∑ k : X l, ∑ i : Fin 3, ∑ a : Fin 3,
                    2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) / R l)) *
                      (fHat l v k a * star (fHat l u k a)).re :=
                  Finset.sum_congr rfl fun k _ => Finset.sum_comm
          rw [hswap]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold lapEig
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

theorem parseval_grad_low (l K : ℕ) (u : Field l) :
    ∑ e : E l, vdot (gradF (lowField l K u) e) (gradF u e) =
      (V l : ℝ) * ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l u k := by
  rw [parseval_grad_inner]
  congr 1
  have hterm : ∀ k : X l,
      lapEig l k * (∑ a : Fin 3, (fHat l (lowField l K u) k a * star (fHat l u k a)).re) =
        if k ∈ lowModes l K then lapEig l k * fHatNormSq l u k else 0 := fun k => by
    simp_rw [fHat_lowField]
    split_ifs with hk
    · congr 1
      unfold fHatNormSq
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp

theorem parseval_grad_low_self (l K : ℕ) (u : Field l) :
    ∑ e : E l, vnormSq (gradF (lowField l K u) e) =
      (V l : ℝ) * ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l u k := by
  unfold vnormSq
  rw [parseval_grad_inner]
  congr 1
  have hterm : ∀ k : X l,
      lapEig l k * (∑ a : Fin 3, (fHat l (lowField l K u) k a * star (fHat l (lowField l K u) k a)).re) =
        if k ∈ lowModes l K then lapEig l k * fHatNormSq l u k else 0 := fun k => by
    simp_rw [fHat_lowField]
    split_ifs with hk
    · congr 1
      unfold fHatNormSq
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp

lemma card_symDist_le (l K : ℕ) :
    (Finset.univ.filter (fun z : ZMod (l + 3) => symDist l z ≤ K)).card ≤ 2 * K + 1 := by
  let A : Finset (ZMod (l + 3)) := (Finset.range (K + 1)).image (fun j : ℕ => (j : ZMod (l + 3)))
  let B : Finset (ZMod (l + 3)) := (Finset.range K).image (fun j : ℕ => -((j + 1 : ℕ) : ZMod (l + 3)))
  have hsub : Finset.univ.filter (fun z : ZMod (l + 3) => symDist l z ≤ K) ⊆ A ∪ B := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, symDist, min_le_iff] at hz
    rw [Finset.mem_union]
    rcases hz with h1 | h2
    · left
      exact Finset.mem_image.mpr ⟨z.val, Finset.mem_range.mpr (by omega), ZMod.natCast_zmod_val z⟩
    · right
      have hlt : z.val < l + 3 := ZMod.val_lt z
      have hpos : 1 ≤ l + 3 - z.val := by omega
      refine Finset.mem_image.mpr ⟨l + 3 - z.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hsum : (l + 3 - z.val - 1 + 1) + z.val = l + 3 := by omega
      have hcast : (((l + 3 - z.val - 1 + 1) + z.val : ℕ) : ZMod (l + 3)) = 0 := by
        rw [hsum, ZMod.natCast_self]
      push_cast at hcast
      rw [ZMod.natCast_zmod_val] at hcast
      have hneg : ((l + 3 - z.val - 1 : ℕ) : ZMod (l + 3)) + 1 = -z := by
        calc ((l + 3 - z.val - 1 : ℕ) : ZMod (l + 3)) + 1
            = ((l + 3 - z.val - 1 : ℕ) : ZMod (l + 3)) + 1 + z - z := by abel
          _ = 0 - z := by rw [hcast]
          _ = -z := by abel
      have h1 : (((l + 3 - z.val - 1 + 1 : ℕ) : ZMod (l + 3))) =
          ((l + 3 - z.val - 1 : ℕ) : ZMod (l + 3)) + 1 := by push_cast; rfl
      rw [h1, hneg, neg_neg]
  calc (Finset.univ.filter (fun z : ZMod (l + 3) => symDist l z ≤ K)).card
      ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ (Finset.range (K + 1)).card + (Finset.range K).card := by
        have hA : A.card ≤ (Finset.range (K + 1)).card := Finset.card_image_le
        have hB : B.card ≤ (Finset.range K).card := Finset.card_image_le
        omega
    _ = 2 * K + 1 := by rw [Finset.card_range, Finset.card_range]; omega

lemma card_lowModes_le (l K : ℕ) : (lowModes l K).card ≤ (2 * K + 1) ^ 3 := by
  let S1D : Finset (ZMod (l + 3)) := Finset.univ.filter fun z => symDist l z ≤ K
  have hsub : lowModes l K ⊆ Fintype.piFinset (fun _ : Fin 3 => S1D) := by
    intro k hk
    rw [Fintype.mem_piFinset]
    intro i
    have hk2 : modeInfNorm l k ≤ K := ((mem_lowModes_iff l K k).mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (symDist_le_modeInfNorm l k i).trans hk2⟩
  calc (lowModes l K).card
      ≤ (Fintype.piFinset (fun _ : Fin 3 => S1D)).card := Finset.card_le_card hsub
    _ = ∏ _ : Fin 3, S1D.card := Fintype.card_piFinset _
    _ = S1D.card ^ 3 := by simp
    _ ≤ (2 * K + 1) ^ 3 := Nat.pow_le_pow_left (card_symDist_le l K) 3

lemma norm_fHat_le_one {l : ℕ} {u : Field l} (hu : ∀ x : X l, vnorm (u x) ≤ 1) (k : X l) (a : Fin 3) :
    ‖fHat l u k a‖ ≤ 1 := by
  unfold fHat
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ x : X l, (u x a : ℂ) * star (phase l k x)‖ ≤ (V l : ℝ) := by
    calc ‖∑ x : X l, (u x a : ℂ) * star (phase l k x)‖
        ≤ ∑ x : X l, ‖(u x a : ℂ) * star (phase l k x)‖ := norm_sum_le _ _
      _ ≤ ∑ _x : X l, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, norm_phase, mul_one]
          exact le_trans (abs_coord_le_vnorm (u x) a) (hu x)
      _ = (V l : ℝ) := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_one]
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  calc (V l : ℝ)⁻¹ * ‖∑ x : X l, (u x a : ℂ) * star (phase l k x)‖
      ≤ (V l : ℝ)⁻¹ * (V l : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hVpos.le)
    _ = 1 := inv_mul_cancel₀ hVpos.ne'

lemma cos_zmod_eq_symDist (l : ℕ) (z : ZMod (l + 3)) (s : ℕ) :
    Real.cos (2 * Real.pi * (z.val : ℝ) * (s : ℝ) / R l) =
      Real.cos (2 * Real.pi * (symDist l z : ℝ) * (s : ℝ) / R l) := by
  unfold symDist
  by_cases h : z.val ≤ l + 3 - z.val
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega)]
    have hlt : z.val < l + 3 := ZMod.val_lt z
    have hsum : (z.val : ℝ) + ((l + 3 - z.val : ℕ) : ℝ) = R l := by
      rw [← R_cast_eq]
      exact_mod_cast (by omega : z.val + (l + 3 - z.val) = l + 3)
    have hRne : R l ≠ 0 := (R_pos l).ne'
    have harg : 2 * Real.pi * (z.val : ℝ) * (s : ℝ) / R l =
        -(2 * Real.pi * ((l + 3 - z.val : ℕ) : ℝ) * (s : ℝ) / R l) + (s : ℕ) * (2 * Real.pi) := by
      have hz : (z.val : ℝ) = R l - ((l + 3 - z.val : ℕ) : ℝ) := by linarith
      rw [hz, show 2 * Real.pi * (R l - ((l + 3 - z.val : ℕ) : ℝ)) * (s : ℝ) / R l =
          (s : ℝ) * (2 * Real.pi) * (R l / R l) -
            2 * Real.pi * ((l + 3 - z.val : ℕ) : ℝ) * (s : ℝ) / R l by ring,
        div_self hRne, mul_one]
      ring
    rw [harg, Real.cos_periodic.nat_mul s, Real.cos_neg]

lemma norm_phase_tip_sub_le (l : ℕ) (k : X l) (e : E l) :
    ‖phase l k (tip e) - phase l k e.1‖ ≤ 2 * Real.pi * (symDist l (k e.2) : ℝ) / R l := by
  have htip : tip e = e.1 + axisStep l e.2 1 := tip_eq_add_axisStep l e.1 e.2
  rw [htip, phase_add_right, show phase l k e.1 * phase l k (axisStep l e.2 1) - phase l k e.1 =
      phase l k e.1 * (phase l k (axisStep l e.2 1) - 1) by ring,
    norm_mul, norm_phase, one_mul, phase_axisStep, phase1D_natCast_eq]
  set θ : ℝ := 2 * Real.pi * (symDist l (k e.2) : ℝ) / R l
  have hθ_nn : 0 ≤ θ := by
    dsimp only [θ]
    have hR := R_pos l
    positivity
  have hsq : ‖Complex.exp (((2 * Real.pi * ((k e.2).val : ℝ) * ((1 : ℕ) : ℝ) / R l : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 =
      4 * Real.sin (θ / 2) ^ 2 := by
    rw [norm_exp_I_sub_one_sq, cos_zmod_eq_symDist]
    have h1 : 2 * Real.pi * (symDist l (k e.2) : ℝ) * ((1 : ℕ) : ℝ) / R l = 2 * (θ / 2) := by
      dsimp only [θ]; norm_num; ring
    rw [h1]
    linarith [Real.cos_two_mul (θ / 2), Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin_le : |Real.sin (θ / 2)| ≤ θ / 2 := by
    have h1 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    rwa [abs_of_nonneg (by positivity : 0 ≤ θ / 2)] at h1
  have hsq_le : ‖Complex.exp (((2 * Real.pi * ((k e.2).val : ℝ) * ((1 : ℕ) : ℝ) / R l : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 ≤ θ ^ 2 := by
    rw [hsq]
    have h1 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin (θ / 2))]
    linarith
  have hnn : 0 ≤ ‖Complex.exp (((2 * Real.pi * ((k e.2).val : ℝ) * ((1 : ℕ) : ℝ) / R l : ℝ) : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  nlinarith

theorem grad_lowField_bound {l K : ℕ} {u : Field l} (hu : ∀ x : X l, vnorm (u x) ≤ 1) (e : E l) :
    vnorm (gradF (lowField l K u) e) ≤
      (2 * Real.pi * (K : ℝ) * ((2 * K + 1 : ℕ) : ℝ) ^ 3 * Real.sqrt 3) / R l := by
  have hRpos : 0 < R l := R_pos l
  have hcoord : ∀ a : Fin 3,
      |gradF (lowField l K u) e a| ≤ (2 * Real.pi * (K : ℝ) * ((2 * K + 1 : ℕ) : ℝ) ^ 3) / R l := by
    intro a
    have heq : gradF (lowField l K u) e a =
        (∑ k ∈ lowModes l K, fHat l u k a * (phase l k (tip e) - phase l k e.1)).re := by
      unfold gradF lowField
      rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    calc |(∑ k ∈ lowModes l K, fHat l u k a * (phase l k (tip e) - phase l k e.1)).re|
        ≤ ‖∑ k ∈ lowModes l K, fHat l u k a * (phase l k (tip e) - phase l k e.1)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∑ k ∈ lowModes l K, ‖fHat l u k a * (phase l k (tip e) - phase l k e.1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ lowModes l K, (2 * Real.pi * (K : ℝ) / R l) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul]
          have hd_le : symDist l (k e.2) ≤ K :=
            (symDist_le_modeInfNorm l k e.2).trans ((mem_lowModes_iff l K k).mp hk).2
          have hd_real : (symDist l (k e.2) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hd_le
          have hph : ‖phase l k (tip e) - phase l k e.1‖ ≤ 2 * Real.pi * (K : ℝ) / R l :=
            (norm_phase_tip_sub_le l k e).trans
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hd_real (by positivity)) hRpos.le)
          calc ‖fHat l u k a‖ * ‖phase l k (tip e) - phase l k e.1‖
              ≤ 1 * (2 * Real.pi * (K : ℝ) / R l) :=
                mul_le_mul (norm_fHat_le_one hu k a) hph (norm_nonneg _) zero_le_one
            _ = 2 * Real.pi * (K : ℝ) / R l := one_mul _
      _ = ((lowModes l K).card : ℝ) * (2 * Real.pi * (K : ℝ) / R l) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((2 * K + 1 : ℕ) : ℝ) ^ 3) * (2 * Real.pi * (K : ℝ) / R l) := by
          have hcard : ((lowModes l K).card : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) ^ 3 := by
            exact_mod_cast card_lowModes_le l K
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 * Real.pi * (K : ℝ) * ((2 * K + 1 : ℕ) : ℝ) ^ 3) / R l := by ring
  have h1 := vnorm_le_of_coord_le (gradF (lowField l K u) e) (by positivity) hcoord
  refine h1.trans_eq ?_
  ring

lemma symDist_two_mul_le (l : ℕ) (z : ZMod (l + 3)) : 2 * symDist l z ≤ l + 3 := by
  unfold symDist
  omega

lemma symDist_eq_zero_iff (l : ℕ) (z : ZMod (l + 3)) : symDist l z = 0 ↔ z = 0 := by
  unfold symDist
  have hlt : z.val < l + 3 := ZMod.val_lt z
  constructor
  · intro h
    have hz : z.val = 0 := by omega
    rw [← ZMod.natCast_zmod_val z, hz, Nat.cast_zero]
  · intro h
    subst h
    simp

lemma lapEig_term_nonneg (l : ℕ) (z : ZMod (l + 3)) :
    0 ≤ 2 * (1 - Real.cos (2 * Real.pi * (z.val : ℝ) / R l)) := by
  linarith [Real.cos_le_one (2 * Real.pi * (z.val : ℝ) / R l)]

lemma lapEig_term_ge_two_gap {l : ℕ} {z : ZMod (l + 3)} (hz : 1 ≤ symDist l z) :
    2 * gap l ≤ 2 * (1 - Real.cos (2 * Real.pi * (z.val : ℝ) / R l)) := by
  have hcos_eq : Real.cos (2 * Real.pi * (z.val : ℝ) / R l) =
      Real.cos (2 * Real.pi * (symDist l z : ℝ) / R l) := by
    have h1 := cos_zmod_eq_symDist l z 1
    simpa only [Nat.cast_one, mul_one] using h1
  rw [hcos_eq]
  unfold gap
  have hRpos : 0 < R l := R_pos l
  have h1 : 2 * Real.pi / R l ≤ 2 * Real.pi * (symDist l z : ℝ) / R l := by
    have hd : (1 : ℝ) ≤ symDist l z := by exact_mod_cast hz
    rw [show 2 * Real.pi / R l = 2 * Real.pi * 1 / R l by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) hRpos.le
  have h2 : 2 * Real.pi * (symDist l z : ℝ) / R l ≤ Real.pi := by
    rw [div_le_iff₀ hRpos]
    have hd : 2 * (symDist l z : ℝ) ≤ R l := by
      rw [← R_cast_eq]
      exact_mod_cast symDist_two_mul_le l z
    nlinarith [Real.pi_pos]
  have hcos_le : Real.cos (2 * Real.pi * (symDist l z : ℝ) / R l) ≤ Real.cos (2 * Real.pi / R l) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩ ⟨by positivity, h2⟩ h1
  linarith

theorem lapEig_ge_two_gap {l : ℕ} {k : X l} (hk : k ≠ 0) : 2 * gap l ≤ lapEig l k := by
  have hex : ∃ i : Fin 3, k i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hk (funext hall)
  rcases hex with ⟨i, hi⟩
  have hge1 : 1 ≤ symDist l (k i) := by
    have hne0 : symDist l (k i) ≠ 0 := mt (symDist_eq_zero_iff l (k i)).mp hi
    omega
  unfold lapEig
  exact (lapEig_term_ge_two_gap hge1).trans
    (Finset.single_le_sum (fun j _ => lapEig_term_nonneg l (k j)) (Finset.mem_univ i))

theorem lapEig_ge_three_gap {l : ℕ} (hl : 9 ≤ l) {k : X l} (hk : k ≠ 0) (hnf : k ∉ fundModes l) :
    3 * gap l ≤ lapEig l k := by
  have hgap_nn : 0 ≤ gap l := by
    rw [gap_eq_gap]
    exact (FerroSpinGap.gap_pos l).le
  have hsum_ge2 : 2 ≤ ∑ i : Fin 3, symDist l (k i) := by
    have hne1 : (∑ i : Fin 3, symDist l (k i)) ≠ 1 := by
      intro h1
      exact hnf (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩)
    have hne0 : (∑ i : Fin 3, symDist l (k i)) ≠ 0 := by
      intro h0
      apply hk
      ext i
      have hi0 : symDist l (k i) = 0 := by
        have hle : symDist l (k i) ≤ ∑ j : Fin 3, symDist l (k j) :=
          Finset.single_le_sum (f := fun j : Fin 3 => symDist l (k j)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      exact (symDist_eq_zero_iff l (k i)).mp hi0
    omega
  by_cases hge2 : ∃ i : Fin 3, 2 ≤ symDist l (k i)
  · rcases hge2 with ⟨i, hi⟩
    have hterm : 4 * gap l ≤ 2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) / R l)) := by
      have hcos_eq : Real.cos (2 * Real.pi * ((k i).val : ℝ) / R l) =
          Real.cos (2 * Real.pi * (symDist l (k i) : ℝ) / R l) := by
        have h1 := cos_zmod_eq_symDist l (k i) 1
        simpa only [Nat.cast_one, mul_one] using h1
      rw [hcos_eq]
      have hRpos : 0 < R l := R_pos l
      have hR12 : (12 : ℝ) ≤ R l := by unfold R; exact_mod_cast (by omega : 12 ≤ l + 3)
      set θ : ℝ := 2 * Real.pi / R l
      have hθ_nn : 0 ≤ θ := by dsimp only [θ]; positivity
      have hθ_le : θ ≤ Real.pi / 2 := by
        dsimp only [θ]
        rw [div_le_div_iff₀ hRpos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.pi_pos]
      have h2θ_le : 2 * θ ≤ 2 * Real.pi * (symDist l (k i) : ℝ) / R l := by
        dsimp only [θ]
        have hd : (2 : ℝ) ≤ symDist l (k i) := by exact_mod_cast hi
        rw [show 2 * (2 * Real.pi / R l) = 2 * Real.pi * 2 / R l by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) hRpos.le
      have hpi_le : 2 * Real.pi * (symDist l (k i) : ℝ) / R l ≤ Real.pi := by
        rw [div_le_iff₀ hRpos]
        have hd : 2 * (symDist l (k i) : ℝ) ≤ R l := by
          rw [← R_cast_eq]
          exact_mod_cast symDist_two_mul_le l (k i)
        nlinarith [Real.pi_pos]
      have hcos_mono : Real.cos (2 * Real.pi * (symDist l (k i) : ℝ) / R l) ≤ Real.cos (2 * θ) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by positivity, hpi_le⟩ h2θ_le
      have hcos_nn : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le⟩
      have hdouble : 1 - Real.cos (2 * θ) = 2 * (1 - Real.cos θ) * (1 + Real.cos θ) := by
        rw [Real.cos_two_mul]; ring
      have hge : 2 * gap l ≤ 1 - Real.cos (2 * θ) := by
        unfold gap
        change 2 * (1 - Real.cos θ) ≤ 1 - Real.cos (2 * θ)
        rw [hdouble]
        have h1c : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
        nlinarith
      linarith
    have hle_sum : 2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) / R l)) ≤ lapEig l k :=
      Finset.single_le_sum (fun j _ => lapEig_term_nonneg l (k j)) (Finset.mem_univ i)
    linarith
  · push Not at hge2
    have hsum3 : symDist l (k 0) + symDist l (k 1) + symDist l (k 2) = ∑ i : Fin 3, symDist l (k i) := by
      simp only [Fin.sum_univ_three]
    have h0 := hge2 0
    have h1 := hge2 1
    have h2 := hge2 2
    have hlap : lapEig l k =
        2 * (1 - Real.cos (2 * Real.pi * ((k 0).val : ℝ) / R l)) +
        2 * (1 - Real.cos (2 * Real.pi * ((k 1).val : ℝ) / R l)) +
        2 * (1 - Real.cos (2 * Real.pi * ((k 2).val : ℝ) / R l)) := by
      unfold lapEig
      simp only [Fin.sum_univ_three]
    have hnn0 := lapEig_term_nonneg l (k 0)
    have hnn1 := lapEig_term_nonneg l (k 1)
    have hnn2 := lapEig_term_nonneg l (k 2)
    by_cases h01 : 1 ≤ symDist l (k 0) ∧ 1 ≤ symDist l (k 1)
    · have ha := lapEig_term_ge_two_gap h01.1
      have hb := lapEig_term_ge_two_gap h01.2
      linarith
    · by_cases h02 : 1 ≤ symDist l (k 0) ∧ 1 ≤ symDist l (k 2)
      · have ha := lapEig_term_ge_two_gap h02.1
        have hb := lapEig_term_ge_two_gap h02.2
        linarith
      · have h12 : 1 ≤ symDist l (k 1) ∧ 1 ≤ symDist l (k 2) := by omega
        have ha := lapEig_term_ge_two_gap h12.1
        have hb := lapEig_term_ge_two_gap h12.2
        linarith

lemma geom_sum_mul_sub (z : ℂ) (S : ℕ) :
    (z - 1) * ∑ s ∈ Finset.range S, z ^ s = z ^ S - 1 := by
  induction S with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

lemma dirichlet_cos_sum_le {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi) (S : ℕ) :
    ∑ s ∈ Finset.range S, Real.cos (θ * (s : ℝ)) ≤ Real.pi / θ := by
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hzm1_lb : 2 * θ / Real.pi ≤ ‖z - 1‖ := by
    have hsq : ‖z - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      rw [norm_exp_I_sub_one_sq]
      have h1 : θ = 2 * (θ / 2) := by ring
      conv_lhs => rw [h1]
      linarith [Real.cos_two_mul (θ / 2), Real.sin_sq_add_cos_sq (θ / 2)]
    have hsin_lb : 2 / Real.pi * (θ / 2) ≤ Real.sin (θ / 2) :=
      Real.mul_le_sin (by linarith) (by linarith)
    have hsin_nn : 0 ≤ Real.sin (θ / 2) := le_trans (by positivity) hsin_lb
    have hsq_lb : (2 * θ / Real.pi) ^ 2 ≤ ‖z - 1‖ ^ 2 := by
      rw [hsq, show 2 * θ / Real.pi = 2 * (2 / Real.pi * (θ / 2)) by ring, mul_pow]
      have ha : 0 ≤ 2 / Real.pi * (θ / 2) := by positivity
      have hsq_sin : (2 / Real.pi * (θ / 2)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
        rw [sq, sq]
        exact mul_le_mul hsin_lb hsin_lb ha hsin_nn
      linarith
    have hnn1 : 0 ≤ 2 * θ / Real.pi := by positivity
    have hnn2 : 0 ≤ ‖z - 1‖ := norm_nonneg _
    nlinarith
  have hzm1_pos : 0 < ‖z - 1‖ := lt_of_lt_of_le (by positivity) hzm1_lb
  have hsum_norm : ‖∑ s ∈ Finset.range S, z ^ s‖ ≤ Real.pi / θ := by
    have hmul : ‖z - 1‖ * ‖∑ s ∈ Finset.range S, z ^ s‖ ≤ 2 := by
      rw [← norm_mul, geom_sum_mul_sub]
      calc ‖z ^ S - 1‖
          ≤ ‖z ^ S‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num
    have hstep : (2 * θ / Real.pi) * ‖∑ s ∈ Finset.range S, z ^ s‖ ≤ 2 :=
      (mul_le_mul_of_nonneg_right hzm1_lb (norm_nonneg _)).trans hmul
    rw [le_div_iff₀ hθ0]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmul_pi := mul_le_mul_of_nonneg_right hstep hpi.le
    rw [show 2 * θ / Real.pi * ‖∑ s ∈ Finset.range S, z ^ s‖ * Real.pi =
        2 * (‖∑ s ∈ Finset.range S, z ^ s‖ * θ) * (Real.pi / Real.pi) by ring,
      div_self Real.pi_ne_zero, mul_one] at hmul_pi
    linarith
  have hre_eq : ∑ s ∈ Finset.range S, Real.cos (θ * (s : ℝ)) = (∑ s ∈ Finset.range S, z ^ s).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [z]
    have harg : (s : ℂ) * ((θ : ℂ) * Complex.I) = ((θ * (s : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_mul, Complex.ofReal_natCast]
      ring
    rw [← Complex.exp_nat_mul, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  rw [hre_eq]
  exact (Complex.re_le_norm _).trans hsum_norm

lemma parseval_axisStep (l : ℕ) (u : Field l) (i : Fin 3) (s : ℕ) :
    (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (fun a => u (x + axisStep l i s) a - u x a) =
      ∑ k : X l, 2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) * (s : ℝ) / R l)) *
        fHatNormSq l u k := by
  have hcoord : ∀ a : Fin 3,
      (V l : ℝ)⁻¹ * ∑ x : X l, (u (x + axisStep l i s) a - u x a) * (u (x + axisStep l i s) a - u x a) =
        ∑ k : X l, 2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) * (s : ℝ) / R l)) *
          ‖fHat l u k a‖ ^ 2 := by
    intro a
    have hp := plancherel_complex l
      (fun x => ((u (x + axisStep l i s) a - u x a : ℝ) : ℂ))
      (fun x => ((u (x + axisStep l i s) a - u x a : ℝ) : ℂ))
    simp_rw [fHat_shift] at hp
    have hL : ∀ k : X l,
        ((phase l k (axisStep l i s) - 1) * fHat l u k a) *
         star ((phase l k (axisStep l i s) - 1) * fHat l u k a) =
        ((2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) * (s : ℝ) / R l)) *
          ‖fHat l u k a‖ ^ 2 : ℝ) : ℂ) := fun k => by
      rw [star_mul_complex]
      rw [show (phase l k (axisStep l i s) - 1) * fHat l u k a *
          (star (phase l k (axisStep l i s) - 1) * star (fHat l u k a)) =
          ((phase l k (axisStep l i s) - 1) * star (phase l k (axisStep l i s) - 1)) *
            (fHat l u k a * star (fHat l u k a)) by ring]
      rw [mul_star_complex, mul_star_complex,
        phase_axisStep, phase1D_natCast_eq, norm_exp_I_sub_one_sq]
      push_cast
      rfl
    have hR : (V l : ℂ)⁻¹ * ∑ x : X l,
        ((u (x + axisStep l i s) a - u x a : ℝ) : ℂ) *
          star ((u (x + axisStep l i s) a - u x a : ℝ) : ℂ) =
        (((V l : ℝ)⁻¹ * ∑ x : X l,
          (u (x + axisStep l i s) a - u x a) * (u (x + axisStep l i s) a - u x a) : ℝ) : ℂ) := by
      have hterm : ∀ x : X l,
          ((u (x + axisStep l i s) a - u x a : ℝ) : ℂ) *
            star ((u (x + axisStep l i s) a - u x a : ℝ) : ℂ) =
          (((u (x + axisStep l i s) a - u x a) * (u (x + axisStep l i s) a - u x a) : ℝ) : ℂ) := fun x => by
        rw [Complex.star_def, Complex.conj_ofReal]
        push_cast
        rfl
      simp_rw [hterm]
      push_cast
      rfl
    simp_rw [hL] at hp
    rw [hR, ← Complex.ofReal_sum] at hp
    exact (Complex.ofReal_injective hp).symm
  unfold vnormSq vdot fHatNormSq
  calc (V l : ℝ)⁻¹ * ∑ x : X l, ∑ a : Fin 3,
        (u (x + axisStep l i s) a - u x a) * (u (x + axisStep l i s) a - u x a)
      = ∑ a : Fin 3, (V l : ℝ)⁻¹ * ∑ x : X l,
          (u (x + axisStep l i s) a - u x a) * (u (x + axisStep l i s) a - u x a) := by
          rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ a : Fin 3, ∑ k : X l,
          2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) * (s : ℝ) / R l)) * ‖fHat l u k a‖ ^ 2 :=
        Finset.sum_congr rfl fun a _ => hcoord a
    _ = ∑ k : X l, 2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) * (s : ℝ) / R l)) *
          ∑ a : Fin 3, ‖fHat l u k a‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm

lemma vnorm_axisStep_le_sum (l : ℕ) (u : Field l) (x : X l) (i : Fin 3) (s : ℕ) :
    vnorm (fun a => u (x + axisStep l i s) a - u x a) ≤
      ∑ t ∈ Finset.range s, vnorm (gradF u (x + axisStep l i t, i)) := by
  induction s with
  | zero =>
    rw [axisStep_zero, add_zero, Finset.sum_range_zero]
    have h0 : (fun a => u x a - u x a) = fun _ => (0 : ℝ) := by funext a; ring
    rw [h0, vnorm_zero_vec]
  | succ n ih =>
    rw [Finset.sum_range_succ, axisStep_succ]
    have htri := vnorm_sub_le (u (tip (x + axisStep l i n, i))) (u (x + axisStep l i n)) (u x)
    change vnorm (fun a => u (tip (x + axisStep l i n, i)) a - u x a) ≤
      ∑ t ∈ Finset.range n, vnorm (gradF u (x + axisStep l i t, i)) +
      vnorm (fun a => u (tip (x + axisStep l i n, i)) a - u (x + axisStep l i n) a)
    linarith

lemma sum_vnorm_axisStep_le (l : ℕ) (u : Field l) (i : Fin 3) (s : ℕ) :
    ∑ x : X l, vnorm (fun a => u (x + axisStep l i s) a - u x a) ≤
      (s : ℝ) * ∑ x : X l, vnorm (gradF u (x, i)) := by
  calc ∑ x : X l, vnorm (fun a => u (x + axisStep l i s) a - u x a)
      ≤ ∑ x : X l, ∑ t ∈ Finset.range s, vnorm (gradF u (x + axisStep l i t, i)) :=
        Finset.sum_le_sum fun x _ => vnorm_axisStep_le_sum l u x i s
    _ = ∑ t ∈ Finset.range s, ∑ x : X l, vnorm (gradF u (x + axisStep l i t, i)) := Finset.sum_comm
    _ = ∑ _t ∈ Finset.range s, ∑ x : X l, vnorm (gradF u (x, i)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        exact Fintype.sum_equiv (Equiv.addRight (axisStep l i t)) _ _ (fun _ => rfl)
    _ = (s : ℝ) * ∑ x : X l, vnorm (gradF u (x, i)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma high_mode_dirichlet_lower {l K S : ℕ} (hK : 0 < K)
    (hRK : R l / (K : ℝ) ≤ (5 / 4 : ℝ) * (S : ℝ)) (i : Fin 3) {k : X l} (hk : K < symDist l (k i)) :
    (3 / 4 : ℝ) * (S : ℝ) ≤
      ∑ s ∈ Finset.range S, 2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) * (s : ℝ) / R l)) := by
  have hKreal : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hRpos : 0 < R l := R_pos l
  set θ : ℝ := 2 * Real.pi * (symDist l (k i) : ℝ) / R l
  have hθ_ge : 2 * Real.pi * (K : ℝ) / R l ≤ θ := by
    dsimp only [θ]
    have hd : (K : ℝ) ≤ symDist l (k i) := by exact_mod_cast hk.le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) hRpos.le
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hθ_ge
  have hθ_pi : θ ≤ Real.pi := by
    dsimp only [θ]
    rw [div_le_iff₀ hRpos]
    have hd : 2 * (symDist l (k i) : ℝ) ≤ R l := by
      rw [← R_cast_eq]
      exact_mod_cast symDist_two_mul_le l (k i)
    nlinarith [Real.pi_pos]
  have hcos_sum : ∑ s ∈ Finset.range S, Real.cos (θ * (s : ℝ)) ≤ Real.pi / θ :=
    dirichlet_cos_sum_le hθ_pos hθ_pi S
  have hpi_θ : Real.pi / θ ≤ R l / (2 * (K : ℝ)) := by
    calc Real.pi / θ
        ≤ Real.pi / (2 * Real.pi * (K : ℝ) / R l) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hθ_ge
      _ = R l / (2 * (K : ℝ)) := by
          rw [div_div_eq_mul_div,
            show Real.pi * R l / (2 * Real.pi * (K : ℝ)) =
              (R l / (2 * (K : ℝ))) * (Real.pi / Real.pi) by ring,
            div_self Real.pi_ne_zero, mul_one]
  have hsum_eq : ∑ s ∈ Finset.range S,
      2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) * (s : ℝ) / R l)) =
      2 * ((S : ℝ) - ∑ s ∈ Finset.range S, Real.cos (θ * (s : ℝ))) := by
    have hterm : ∀ s : ℕ,
        2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) * (s : ℝ) / R l)) =
          2 * (1 - Real.cos (θ * (s : ℝ))) := fun s => by
      have harg : 2 * Real.pi * (symDist l (k i) : ℝ) * (s : ℝ) / R l = θ * (s : ℝ) := by
        dsimp only [θ]; ring
      rw [cos_zmod_eq_symDist, harg]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  rw [hsum_eq]
  have hhalf : R l / (2 * (K : ℝ)) = (1 / 2 : ℝ) * (R l / (K : ℝ)) := by ring
  linarith only [hcos_sum, hpi_θ, hRK, hhalf]

lemma high_mode_axis_bound {l K S : ℕ} (hK : 0 < K) (hS : 0 < S)
    (hSK : (S : ℝ) ≤ R l / (K : ℝ)) (hRK : R l / (K : ℝ) ≤ (5 / 4 : ℝ) * (S : ℝ))
    {u : Field l} (hu : ∀ x : X l, vnorm (u x) ≤ 1) (i : Fin 3) :
    ∑ k ∈ Finset.univ.filter (fun k : X l => K < symDist l (k i)), fHatNormSq l u k ≤
      (8 / 3 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ x : X l, vnorm (gradF u (x, i))) := by
  let filt : Finset (X l) := Finset.univ.filter (fun k : X l => K < symDist l (k i))
  change ∑ k ∈ filt, fHatNormSq l u k ≤ _
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hlow_sum : (3 / 4 : ℝ) * (S : ℝ) * ∑ k ∈ filt, fHatNormSq l u k ≤
      ∑ s ∈ Finset.range S, ∑ k : X l,
        2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) * (s : ℝ) / R l)) * fHatNormSq l u k := by
    rw [Finset.mul_sum, Finset.sum_comm]
    have hsub : ∑ k ∈ filt, ∑ s ∈ Finset.range S,
        2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) * (s : ℝ) / R l)) * fHatNormSq l u k ≤
        ∑ k : X l, ∑ s ∈ Finset.range S,
          2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) * (s : ℝ) / R l)) * fHatNormSq l u k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun k : X l => K < symDist l (k i)) Finset.univ)
        (fun k _ _ => Finset.sum_nonneg fun s _ =>
          mul_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * ((k i).val : ℝ) * (s : ℝ) / R l)])
            (fHatNormSq_nonneg l u k))
    refine le_trans ?_ hsub
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← Finset.sum_mul]
    have hk_lt : K < symDist l (k i) := (Finset.mem_filter.mp hk).2
    exact mul_le_mul_of_nonneg_right (high_mode_dirichlet_lower hK hRK i hk_lt) (fHatNormSq_nonneg l u k)
  have hhi_sum : ∑ s ∈ Finset.range S, ∑ k : X l,
        2 * (1 - Real.cos (2 * Real.pi * ((k i).val : ℝ) * (s : ℝ) / R l)) * fHatNormSq l u k ≤
      2 * (S : ℝ) * (S : ℝ) * (V l : ℝ)⁻¹ * ∑ x : X l, vnorm (gradF u (x, i)) := by
    simp_rw [← parseval_axisStep l u i]
    have hterm : ∀ s ∈ Finset.range S,
        (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (fun a => u (x + axisStep l i s) a - u x a) ≤
          (V l : ℝ)⁻¹ * (2 * (S : ℝ) * ∑ x : X l, vnorm (gradF u (x, i))) := by
      intro s hs
      have hs_le : (s : ℝ) ≤ S := by exact_mod_cast (Finset.mem_range.mp hs).le
      have hsq_le : ∀ x : X l,
          vnormSq (fun a => u (x + axisStep l i s) a - u x a) ≤
            2 * vnorm (fun a => u (x + axisStep l i s) a - u x a) := fun x => by
        have hv2 : vnorm (fun a => u (x + axisStep l i s) a - u x a) ≤ 2 := by
          have h1 := vnorm_sub_le_add (u (x + axisStep l i s)) (u x)
          linarith [hu (x + axisStep l i s), hu x]
        rw [← vnorm_sq, sq]
        exact mul_le_mul_of_nonneg_right hv2 (vnorm_nonneg _)
      have hsum_x : ∑ x : X l, vnormSq (fun a => u (x + axisStep l i s) a - u x a) ≤
          2 * (S : ℝ) * ∑ x : X l, vnorm (gradF u (x, i)) := by
        calc ∑ x : X l, vnormSq (fun a => u (x + axisStep l i s) a - u x a)
            ≤ ∑ x : X l, 2 * vnorm (fun a => u (x + axisStep l i s) a - u x a) :=
              Finset.sum_le_sum fun x _ => hsq_le x
          _ = 2 * ∑ x : X l, vnorm (fun a => u (x + axisStep l i s) a - u x a) := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * ((s : ℝ) * ∑ x : X l, vnorm (gradF u (x, i))) :=
              mul_le_mul_of_nonneg_left (sum_vnorm_axisStep_le l u i s) (by norm_num)
          _ ≤ 2 * ((S : ℝ) * ∑ x : X l, vnorm (gradF u (x, i))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hs_le (Finset.sum_nonneg fun x _ => vnorm_nonneg _))
                (by norm_num)
          _ = 2 * (S : ℝ) * ∑ x : X l, vnorm (gradF u (x, i)) := by ring
      exact mul_le_mul_of_nonneg_left hsum_x (inv_nonneg.mpr hVpos.le)
    calc ∑ s ∈ Finset.range S, (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (fun a => u (x + axisStep l i s) a - u x a)
        ≤ ∑ _s ∈ Finset.range S, (V l : ℝ)⁻¹ * (2 * (S : ℝ) * ∑ x : X l, vnorm (gradF u (x, i))) :=
          Finset.sum_le_sum hterm
      _ = (S : ℝ) * ((V l : ℝ)⁻¹ * (2 * (S : ℝ) * ∑ x : X l, vnorm (gradF u (x, i)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 2 * (S : ℝ) * (S : ℝ) * (V l : ℝ)⁻¹ * ∑ x : X l, vnorm (gradF u (x, i)) := by ring
  have hcomb := hlow_sum.trans hhi_sum
  have hdiv : ∑ k ∈ filt, fHatNormSq l u k ≤
      (8 / 3 : ℝ) * (S : ℝ) * (V l : ℝ)⁻¹ * ∑ x : X l, vnorm (gradF u (x, i)) := by
    have hfac : 0 < (3 / 4 : ℝ) * (S : ℝ) := by positivity
    have h1 : ((3 / 4 : ℝ) * (S : ℝ)) * (∑ k ∈ filt, fHatNormSq l u k) ≤
        ((3 / 4 : ℝ) * (S : ℝ)) *
        ((8 / 3 : ℝ) * (S : ℝ) * (V l : ℝ)⁻¹ * ∑ x : X l, vnorm (gradF u (x, i))) := by
      refine hcomb.trans_eq ?_
      ring
    exact le_of_mul_le_mul_left h1 hfac
  have hGi_nn : 0 ≤ (V l : ℝ)⁻¹ * ∑ x : X l, vnorm (gradF u (x, i)) :=
    mul_nonneg (inv_nonneg.mpr hVpos.le) (Finset.sum_nonneg fun x _ => vnorm_nonneg _)
  calc ∑ k ∈ filt, fHatNormSq l u k
      ≤ (8 / 3 : ℝ) * (S : ℝ) * ((V l : ℝ)⁻¹ * ∑ x : X l, vnorm (gradF u (x, i))) := by
        refine hdiv.trans_eq ?_; ring
    _ ≤ (8 / 3 : ℝ) * (R l / (K : ℝ)) * ((V l : ℝ)⁻¹ * ∑ x : X l, vnorm (gradF u (x, i))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSK (by norm_num)) hGi_nn
    _ = (8 / 3 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ x : X l, vnorm (gradF u (x, i))) := by
        rw [div_eq_mul_inv (R l) (V l : ℝ)]; ring

theorem high_mode_tail_bound {l K : ℕ} (hK1 : 1 ≤ K) (hK4 : 4 * K ≤ l + 3)
    {u : Field l} (hu : ∀ x : X l, vnorm (u x) ≤ 1) :
    ∑ k ∈ Finset.univ.filter (fun k => K < modeInfNorm l k), fHatNormSq l u k ≤
      (24 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF u e)) := by
  let S : ℕ := (l + 3) / K
  have hKpos : 0 < K := by omega
  have hKreal : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  have hRpos : 0 < R l := R_pos l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hS_ge4 : 4 ≤ S := (Nat.le_div_iff_mul_le hKpos).mpr (by omega)
  have hS_pos : 0 < S := by omega
  have hSK_le : (S : ℝ) ≤ R l / (K : ℝ) := by
    rw [le_div_iff₀ hKreal, ← R_cast_eq]
    exact_mod_cast Nat.div_mul_le_self (l + 3) K
  have hRK_lt : R l / (K : ℝ) ≤ (5 / 4 : ℝ) * (S : ℝ) := by
    have hdiv := Nat.div_add_mod (l + 3) K
    have hmod := Nat.mod_lt (l + 3) hKpos
    have hlt_nat : l + 3 ≤ K * (S + 1) := by
      dsimp only [S]
      rw [mul_add, mul_one]
      omega
    have h1 : R l / (K : ℝ) ≤ (S : ℝ) + 1 := by
      rw [div_le_iff₀ hKreal, ← R_cast_eq]
      have h2 : ((l + 3 : ℕ) : ℝ) ≤ ((K * (S + 1) : ℕ) : ℝ) := by exact_mod_cast hlt_nat
      push_cast at h2 ⊢
      have hcomm : ((S : ℝ) + 1) * (K : ℝ) = (K : ℝ) * ((S : ℝ) + 1) := by ring
      linarith only [h2, hcomm]
    have hS4 : (4 : ℝ) ≤ S := by exact_mod_cast hS_ge4
    linarith only [h1, hS4]
  have haxis : ∀ i : Fin 3,
      ∑ k ∈ Finset.univ.filter (fun k : X l => K < symDist l (k i)), fHatNormSq l u k ≤
        (8 / 3 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ x : X l, vnorm (gradF u (x, i))) :=
    fun i => high_mode_axis_bound hKpos hS_pos hSK_le hRK_lt hu i
  have hpt : ∀ k ∈ Finset.univ.filter (fun k : X l => K < modeInfNorm l k),
      fHatNormSq l u k ≤ ∑ i : Fin 3, (if K < symDist l (k i) then fHatNormSq l u k else 0) := by
    intro k hk
    have hnn := fHatNormSq_nonneg l u k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, modeInfNorm, lt_max_iff] at hk
    have hex : ∃ i : Fin 3, K < symDist l (k i) := by
      rcases hk with h0 | h1 | h2
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    rcases hex with ⟨i, hi⟩
    calc fHatNormSq l u k
        = if K < symDist l (k i) then fHatNormSq l u k else 0 := by rw [if_pos hi]
      _ ≤ ∑ j : Fin 3, (if K < symDist l (k j) then fHatNormSq l u k else 0) :=
          Finset.single_le_sum
            (f := fun j : Fin 3 => if K < symDist l (k j) then fHatNormSq l u k else 0)
            (fun j _ => by split_ifs; exact hnn; exact le_rfl) (Finset.mem_univ i)
  have hG_sum : ∑ i : Fin 3, ∑ x : X l, vnorm (gradF u (x, i)) = ∑ e : E l, vnorm (gradF u e) := by
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type (fun e : E l => vnorm (gradF u e))).symm
  have hG_nn : 0 ≤ (R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF u e) :=
    mul_nonneg (div_nonneg hRpos.le hVpos.le) (Finset.sum_nonneg fun e _ => vnorm_nonneg _)
  calc ∑ k ∈ Finset.univ.filter (fun k => K < modeInfNorm l k), fHatNormSq l u k
      ≤ ∑ k ∈ Finset.univ.filter (fun k => K < modeInfNorm l k),
          ∑ i : Fin 3, (if K < symDist l (k i) then fHatNormSq l u k else 0) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ k : X l, ∑ i : Fin 3, (if K < symDist l (k i) then fHatNormSq l u k else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun k _ _ => Finset.sum_nonneg fun i _ => by split_ifs; exact fHatNormSq_nonneg l u k; exact le_rfl)
    _ = ∑ i : Fin 3, ∑ k : X l, (if K < symDist l (k i) then fHatNormSq l u k else 0) := Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ k ∈ Finset.univ.filter (fun k : X l => K < symDist l (k i)), fHatNormSq l u k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter]
    _ ≤ ∑ i : Fin 3, (8 / 3 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ x : X l, vnorm (gradF u (x, i))) :=
        Finset.sum_le_sum fun i _ => haxis i
    _ = (8 / 3 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF u e)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hG_sum]
    _ ≤ (24 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF u e)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hKreal.le) hG_nn

lemma axisStep_sum_three (l : ℕ) (x w : X l) :
    x + axisStep l 0 (w 0).val + axisStep l 1 (w 1).val + axisStep l 2 (w 2).val = x + w := by
  ext j
  fin_cases j <;> simp [axisStep, ZMod.natCast_zmod_val]

theorem global_polarization_bound {l : ℕ} {u : Field l} (hu : ∀ x : X l, vnorm (u x) ≤ 1) :
    let ubar : Vec3 := fun a => (V l : ℝ)⁻¹ * ∑ x : X l, u x a
    1 - vnormSq ubar ≤
      2 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnorm (u x))) +
      2 * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF u e)) := by
  dsimp only
  set ubar : Vec3 := fun a => (V l : ℝ)⁻¹ * ∑ x : X l, u x a
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hVne : (V l : ℝ) ≠ 0 := hVpos.ne'
  have hRpos : 0 < R l := R_pos l
  have hvar : 1 - vnormSq ubar =
      (V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (u x)) +
      (1 / 2 : ℝ) * (V l : ℝ)⁻¹ * (V l : ℝ)⁻¹ *
        ∑ x : X l, ∑ y : X l, vnormSq (fun a => u x a - u y a) := by
    have hcoord_var : ∀ a : Fin 3,
        (1 / 2 : ℝ) * (V l : ℝ)⁻¹ * (V l : ℝ)⁻¹ *
          ∑ x : X l, ∑ y : X l, (u x a - u y a) * (u x a - u y a) =
        (V l : ℝ)⁻¹ * (∑ x : X l, u x a * u x a) - ubar a * ubar a := by
      intro a
      set S : ℝ := ∑ x : X l, u x a
      have hexp : ∑ x : X l, ∑ y : X l, (u x a - u y a) * (u x a - u y a) =
          2 * (V l : ℝ) * (∑ x : X l, u x a * u x a) - 2 * S * S := by
        have h1 : ∀ x y : X l, (u x a - u y a) * (u x a - u y a) =
            u x a * u x a - 2 * (u x a * u y a) + u y a * u y a := fun _ _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have ha : ∑ x : X l, ∑ _y : X l, u x a * u x a = (V l : ℝ) * ∑ x : X l, u x a * u x a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]
        have hb : ∑ _x : X l, ∑ y : X l, u y a * u y a = (V l : ℝ) * ∑ y : X l, u y a * u y a := by
          rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]
        have hc : ∑ x : X l, ∑ y : X l, 2 * (u x a * u y a) = 2 * S * S := by
          have hc1 : ∀ x : X l, ∑ y : X l, 2 * (u x a * u y a) = 2 * u x a * S := fun x => by
            dsimp only [S]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          simp_rw [hc1, ← Finset.sum_mul, ← Finset.mul_sum]
          rfl
        rw [ha, hb, hc]
        ring
      rw [hexp]
      dsimp only [ubar, S]
      rw [show (1 / 2 : ℝ) * (V l : ℝ)⁻¹ * (V l : ℝ)⁻¹ *
          (2 * (V l : ℝ) * (∑ x : X l, u x a * u x a) -
            2 * (∑ x : X l, u x a) * (∑ x : X l, u x a)) =
          ((V l : ℝ)⁻¹ * (V l : ℝ)) * ((V l : ℝ)⁻¹ * ∑ x : X l, u x a * u x a) -
          ((V l : ℝ)⁻¹ * ∑ x : X l, u x a) * ((V l : ℝ)⁻¹ * ∑ x : X l, u x a) by ring,
        inv_mul_cancel₀ hVne, one_mul]
    have hsum_var : (1 / 2 : ℝ) * (V l : ℝ)⁻¹ * (V l : ℝ)⁻¹ *
        ∑ x : X l, ∑ y : X l, vnormSq (fun a => u x a - u y a) =
        (V l : ℝ)⁻¹ * (∑ x : X l, vnormSq (u x)) - vnormSq ubar := by
      unfold vnormSq vdot
      have hswap : ∑ x : X l, ∑ y : X l, ∑ a : Fin 3, (u x a - u y a) * (u x a - u y a) =
          ∑ a : Fin 3, ∑ x : X l, ∑ y : X l, (u x a - u y a) * (u x a - u y a) := by
        calc ∑ x : X l, ∑ y : X l, ∑ a : Fin 3, (u x a - u y a) * (u x a - u y a)
            = ∑ x : X l, ∑ a : Fin 3, ∑ y : X l, (u x a - u y a) * (u x a - u y a) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ a : Fin 3, ∑ x : X l, ∑ y : X l, (u x a - u y a) * (u x a - u y a) := Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      calc ∑ a : Fin 3, (1 / 2 : ℝ) * (V l : ℝ)⁻¹ * (V l : ℝ)⁻¹ *
            ∑ x : X l, ∑ y : X l, (u x a - u y a) * (u x a - u y a)
          = ∑ a : Fin 3, ((V l : ℝ)⁻¹ * (∑ x : X l, u x a * u x a) - ubar a * ubar a) :=
            Finset.sum_congr rfl fun a _ => hcoord_var a
        _ = (∑ a : Fin 3, (V l : ℝ)⁻¹ * ∑ x : X l, u x a * u x a) - ∑ a : Fin 3, ubar a * ubar a :=
            Finset.sum_sub_distrib _ _
        _ = (V l : ℝ)⁻¹ * (∑ x : X l, ∑ a : Fin 3, u x a * u x a) - ∑ a : Fin 3, ubar a * ubar a := by
            congr 1
            rw [← Finset.mul_sum]
            congr 1
            exact Finset.sum_comm
    have h1_avg : (V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (u x)) =
        1 - (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (u x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul,
        mul_one, mul_sub, inv_mul_cancel₀ hVne]
    linarith
  have hterm1 : (V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (u x)) ≤
      2 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnorm (u x))) := by
    rw [show 2 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnorm (u x))) =
        (V l : ℝ)⁻¹ * ∑ x : X l, 2 * (1 - vnorm (u x)) by rw [← Finset.mul_sum]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (inv_nonneg.mpr hVpos.le)
    rw [← vnorm_sq]
    have hux := hu x
    have hnn := vnorm_nonneg (u x)
    nlinarith
  have hterm2 : (1 / 2 : ℝ) * (V l : ℝ)⁻¹ * (V l : ℝ)⁻¹ *
      ∑ x : X l, ∑ y : X l, vnormSq (fun a => u x a - u y a) ≤
      2 * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF u e)) := by
    have hreidx : ∑ x : X l, ∑ y : X l, vnormSq (fun a => u x a - u y a) =
        ∑ w : X l, ∑ x : X l, vnormSq (fun a => u (x + w) a - u x a) := by
      have h1 : ∀ x : X l, ∑ y : X l, vnormSq (fun a => u x a - u y a) =
          ∑ w : X l, vnormSq (fun a => u (x + w) a - u x a) := fun x => by
        refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun w => ?_).symm
        change vnormSq (fun a => u (x + w) a - u x a) = vnormSq (fun a => u x a - u (x + w) a)
        unfold vnormSq vdot
        refine Finset.sum_congr rfl fun a _ => by ring
      simp_rw [h1]
      exact Finset.sum_comm
    have hshift_bd : ∀ w : X l,
        ∑ x : X l, vnormSq (fun a => u (x + w) a - u x a) ≤
          2 * R l * ∑ e : E l, vnorm (gradF u e) := by
      intro w
      have hsq_le : ∀ x : X l,
          vnormSq (fun a => u (x + w) a - u x a) ≤ 2 * vnorm (fun a => u (x + w) a - u x a) := fun x => by
        have hv2 : vnorm (fun a => u (x + w) a - u x a) ≤ 2 := by
          have h1 := vnorm_sub_le_add (u (x + w)) (u x)
          linarith [hu (x + w), hu x]
        rw [← vnorm_sq, sq]
        exact mul_le_mul_of_nonneg_right hv2 (vnorm_nonneg _)
      have hpath : ∀ x : X l,
          vnorm (fun a => u (x + w) a - u x a) ≤
            vnorm (fun a => u (x + axisStep l 0 (w 0).val) a - u x a) +
            vnorm (fun a => u (x + axisStep l 0 (w 0).val + axisStep l 1 (w 1).val) a -
              u (x + axisStep l 0 (w 0).val) a) +
            vnorm (fun a => u (x + axisStep l 0 (w 0).val + axisStep l 1 (w 1).val +
              axisStep l 2 (w 2).val) a -
              u (x + axisStep l 0 (w 0).val + axisStep l 1 (w 1).val) a) := fun x => by
        set x1 := x + axisStep l 0 (w 0).val
        set x2 := x1 + axisStep l 1 (w 1).val
        have hx3 : x2 + axisStep l 2 (w 2).val = x + w := axisStep_sum_three l x w
        have h1 := vnorm_sub_le (u (x + w)) (u x2) (u x)
        have h2 := vnorm_sub_le (u x2) (u x1) (u x)
        have h3 : vnorm (fun a => u (x + w) a - u x2 a) =
            vnorm (fun a => u (x2 + axisStep l 2 (w 2).val) a - u x2 a) := by rw [hx3]
        linarith
      have hsum0 : ∑ x : X l, vnorm (fun a => u (x + axisStep l 0 (w 0).val) a - u x a) ≤
          R l * ∑ x : X l, vnorm (gradF u (x, 0)) := by
        have hw0 : ((w 0).val : ℝ) ≤ R l := by
          rw [← R_cast_eq]; exact_mod_cast (ZMod.val_lt (w 0)).le
        exact (sum_vnorm_axisStep_le l u 0 (w 0).val).trans
          (mul_le_mul_of_nonneg_right hw0 (Finset.sum_nonneg fun x _ => vnorm_nonneg _))
      have hsum1 : ∑ x : X l, vnorm (fun a => u (x + axisStep l 0 (w 0).val + axisStep l 1 (w 1).val) a -
            u (x + axisStep l 0 (w 0).val) a) ≤
          R l * ∑ x : X l, vnorm (gradF u (x, 1)) := by
        have heq := Fintype.sum_equiv (Equiv.addRight (axisStep l 0 (w 0).val))
          (fun x : X l => vnorm (fun a => u (x + axisStep l 0 (w 0).val + axisStep l 1 (w 1).val) a -
            u (x + axisStep l 0 (w 0).val) a))
          (fun y : X l => vnorm (fun a => u (y + axisStep l 1 (w 1).val) a - u y a))
          (fun _ => rfl)
        rw [heq]
        have hw1 : ((w 1).val : ℝ) ≤ R l := by
          rw [← R_cast_eq]; exact_mod_cast (ZMod.val_lt (w 1)).le
        exact (sum_vnorm_axisStep_le l u 1 (w 1).val).trans
          (mul_le_mul_of_nonneg_right hw1 (Finset.sum_nonneg fun x _ => vnorm_nonneg _))
      have hsum2 : ∑ x : X l, vnorm (fun a => u (x + axisStep l 0 (w 0).val + axisStep l 1 (w 1).val +
            axisStep l 2 (w 2).val) a -
            u (x + axisStep l 0 (w 0).val + axisStep l 1 (w 1).val) a) ≤
          R l * ∑ x : X l, vnorm (gradF u (x, 2)) := by
        have heq := Fintype.sum_equiv
          (Equiv.addRight (axisStep l 0 (w 0).val + axisStep l 1 (w 1).val))
          (fun x : X l => vnorm (fun a => u (x + axisStep l 0 (w 0).val + axisStep l 1 (w 1).val +
            axisStep l 2 (w 2).val) a -
            u (x + axisStep l 0 (w 0).val + axisStep l 1 (w 1).val) a))
          (fun y : X l => vnorm (fun a => u (y + axisStep l 2 (w 2).val) a - u y a))
          (fun x => by
            change vnorm (fun a => u (x + axisStep l 0 (w 0).val + axisStep l 1 (w 1).val +
              axisStep l 2 (w 2).val) a -
              u (x + axisStep l 0 (w 0).val + axisStep l 1 (w 1).val) a) =
              vnorm (fun a => u (x + (axisStep l 0 (w 0).val + axisStep l 1 (w 1).val) +
                axisStep l 2 (w 2).val) a -
                u (x + (axisStep l 0 (w 0).val + axisStep l 1 (w 1).val)) a)
            have hadd : x + (axisStep l 0 (w 0).val + axisStep l 1 (w 1).val) =
                x + axisStep l 0 (w 0).val + axisStep l 1 (w 1).val := by abel
            rw [hadd])
        rw [heq]
        have hw2 : ((w 2).val : ℝ) ≤ R l := by
          rw [← R_cast_eq]; exact_mod_cast (ZMod.val_lt (w 2)).le
        exact (sum_vnorm_axisStep_le l u 2 (w 2).val).trans
          (mul_le_mul_of_nonneg_right hw2 (Finset.sum_nonneg fun x _ => vnorm_nonneg _))
      have hE_sum : ∑ x : X l, vnorm (gradF u (x, 0)) + ∑ x : X l, vnorm (gradF u (x, 1)) +
          ∑ x : X l, vnorm (gradF u (x, 2)) = ∑ e : E l, vnorm (gradF u e) := by
        have h1 : ∑ e : E l, vnorm (gradF u e) = ∑ i : Fin 3, ∑ x : X l, vnorm (gradF u (x, i)) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [h1]
        simp only [Fin.sum_univ_three]
      have hsum_vnorm : ∑ x : X l, vnorm (fun a => u (x + w) a - u x a) ≤
          R l * ∑ e : E l, vnorm (gradF u e) := by
        have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpath x
        simp only [Finset.sum_add_distrib] at h1
        rw [← hE_sum]
        linarith
      calc ∑ x : X l, vnormSq (fun a => u (x + w) a - u x a)
          ≤ ∑ x : X l, 2 * vnorm (fun a => u (x + w) a - u x a) := Finset.sum_le_sum fun x _ => hsq_le x
        _ = 2 * ∑ x : X l, vnorm (fun a => u (x + w) a - u x a) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (R l * ∑ e : E l, vnorm (gradF u e)) := mul_le_mul_of_nonneg_left hsum_vnorm (by norm_num)
        _ = 2 * R l * ∑ e : E l, vnorm (gradF u e) := by ring
    rw [hreidx]
    have hsum_w : ∑ w : X l, ∑ x : X l, vnormSq (fun a => u (x + w) a - u x a) ≤
        (V l : ℝ) * (2 * R l * ∑ e : E l, vnorm (gradF u e)) := by
      calc ∑ w : X l, ∑ x : X l, vnormSq (fun a => u (x + w) a - u x a)
          ≤ ∑ _w : X l, (2 * R l * ∑ e : E l, vnorm (gradF u e)) := Finset.sum_le_sum fun w _ => hshift_bd w
        _ = (V l : ℝ) * (2 * R l * ∑ e : E l, vnorm (gradF u e)) := by
            rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]
    have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * (V l : ℝ)⁻¹ * (V l : ℝ)⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsum_w hcoeff_nn
    have heq : (1 / 2 : ℝ) * (V l : ℝ)⁻¹ * (V l : ℝ)⁻¹ *
        ((V l : ℝ) * (2 * R l * ∑ e : E l, vnorm (gradF u e))) =
        (R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF u e) := by
      rw [show (1 / 2 : ℝ) * (V l : ℝ)⁻¹ * (V l : ℝ)⁻¹ *
          ((V l : ℝ) * (2 * R l * ∑ e : E l, vnorm (gradF u e))) =
          ((V l : ℝ)⁻¹ * (V l : ℝ)) * (R l * (V l : ℝ)⁻¹ * ∑ e : E l, vnorm (gradF u e)) by ring,
        inv_mul_cancel₀ hVne, one_mul, div_eq_mul_inv]
    have hE_nn : 0 ≤ (R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF u e) :=
      mul_nonneg (div_nonneg hRpos.le hVpos.le) (Finset.sum_nonneg fun e _ => vnorm_nonneg _)
    linarith
  linarith

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
