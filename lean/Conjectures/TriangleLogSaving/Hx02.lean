import Conjectures.Goldbach.JointThetaVariance
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.SingularWheel

-- SPDX-License-Identifier: Apache-2.0
/-
Residue coverage on almost all even rows.

The single-modulus prime discrepancy estimate is the verified JointThetaVariance
by archetto-o.
The elementary primorial and singular-product lemmas are from the SingularWheel
module by caciniep,
including the lower estimate for its finite Euler product and wheel_ratio_le.

The proof uses finite Fourier sums of prime weights on labelled classes. Rational
approximation is applied after multiplying the frequency by the label modulus.
This makes the grouping cost only the ratio of the two moduli. At a denominator
containing a new prime the full-period main term cancels up to one residue.
The resulting uniform energy bound transfers to pairs by finite Parseval.
-/

/-
Basic additive characters, orthogonality and elementary estimates.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))

@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

lemma phase_neg (x : ℝ) : phase (-x) = (phase x)⁻¹ := by
  simp [phase, Complex.exp_neg]

lemma phase_conj (x : ℝ) : conj (phase x) = phase (-x) := by
  simp [phase, ← Complex.exp_conj, map_ofNat]

@[simp] lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase, show (x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
    ((x * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma phase_eq {x : ℝ} : phase x = 1 ↔ ∃ m : ℤ, x = (m : ℝ) := by
  rw [phase, Complex.exp_eq_one_iff]
  have h : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  apply exists_congr
  intro m
  rw [mul_left_inj' h]
  exact_mod_cast Iff.rfl

lemma phase_int (x : ℤ) : phase (x : ℝ) = 1 := phase_eq.mpr ⟨x, rfl⟩

lemma phase_mul_nat (x : ℝ) (n : ℕ) : phase (x * n) = phase x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, phase_add, ih, pow_succ]

lemma phase_dist (x : ℝ) (n : ℕ) :
    ‖phase (x * (↑(n+1 : ℕ) : ℝ)) - phase (x * n)‖ ≤ 8 * |x| := by
  rw [Nat.cast_succ, mul_add, mul_one, phase_add, ← mul_sub_one,
    norm_mul, norm_phase, one_mul]
  have h : ‖phase x - 1‖ ≤ ‖2 * Real.pi * x‖ := by
    rw [phase, show (x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) by push_cast; ring]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  apply h.trans
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

lemma char_period (r : ℤ) (q : ℕ) (hq : 0 < q) (n : ℕ) :
    phase (r / (q : ℝ) * n) = phase (r / (q : ℝ) * (n % q : ℕ)) := by
  have hn : (n : ℝ) = (n % q : ℕ) + (q : ℝ) * (n / q : ℕ) := by
    exact_mod_cast (Nat.mod_add_div n q).symm
  have hq' : (q : ℝ) ≠ 0 := by positivity
  calc
    _ = phase (r / (q : ℝ) * ((n % q : ℕ) + (q : ℝ) * (n / q : ℕ))) := by rw [← hn]
    _ = _ := by
      rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hq', phase_add]
      rw [show (r : ℝ) * (n / q : ℕ) = ((r * (n / q : ℕ) : ℤ) : ℝ) by push_cast; rfl,
        phase_int, mul_one]

lemma phase_cross {T n m : ℕ} (hn : n < T) (hm : m < T) :
    (∑ t ∈ range T, phase ((t : ℝ) / T * n) * conj (phase ((t : ℝ) / T * m))) =
      if n = m then (T : ℂ) else 0 := by
  split_ifs with heq
  · subst m
    simp [phase_conj, ← phase_add]
  let δ := ((n : ℝ) - m) / T
  have hT : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hδ : phase δ ≠ 1 := by
    rw [Ne, phase_eq]
    rintro ⟨u,hu⟩
    have hn' : (n : ℝ) < T := by exact_mod_cast hn
    have hm' : (m : ℝ) < T := by exact_mod_cast hm
    have h1 : (u : ℝ) < 1 := by
      rw [← hu, div_lt_iff₀ hT]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : (-1 : ℝ) < u := by
      rw [← hu, lt_div_iff₀ hT]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hh : u = 0 := by
      have : u < 1 := by exact_mod_cast h1
      have : -1 < u := by exact_mod_cast h2
      omega
    rw [hh, Int.cast_zero] at hu
    have h3 := (div_eq_zero_iff.mp hu).resolve_right hT.ne'
    exact heq (by exact_mod_cast sub_eq_zero.mp h3)
  have hs : phase δ ^ T = 1 := by
    rw [← phase_mul_nat, show δ * T = (n : ℝ) - m by
      exact div_mul_cancel₀ _ hT.ne']
    exact phase_eq.mpr ⟨(n : ℤ) - m, by push_cast; rfl⟩
  calc
    _ = ∑ t ∈ range T, phase δ ^ t := by
      refine sum_congr rfl fun t _ => ?_
      rw [phase_conj, ← phase_add, ← phase_mul_nat]
      congr 1
      dsimp [δ]
      ring
    _ = 0 := by rw [geom_sum_eq hδ, hs, sub_self, zero_div]

lemma sq_norm_sum_le {ι : Type*} (s : Finset ι) (F : ι → ℂ) :
    ‖∑ i ∈ s, F i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖F i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s F) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖F i‖)

lemma sq_norm_sub_le (x y : ℂ) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans ?_
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

lemma sq_norm_add_le (x y : ℂ) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simpa only [sub_neg_eq_add, norm_neg] using sq_norm_sub_le x (-y)

end
end LabelCover

/-
Finite Parseval with labels. Both factors in a convolution keep their labels.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

def fibre (s : Finset ℕ) (A y : ℕ) := s.filter fun x => x % A = y

@[simp] lemma mem_fibre {s : Finset ℕ} {A y x : ℕ} :
    x ∈ fibre s A y ↔ x ∈ s ∧ x % A = y := by simp [fibre]

def ft (s : Finset ℕ) (f : ℕ → ℂ) (θ : ℝ) :=
  ∑ i ∈ s, f i * phase (θ * i)

def energy (A : ℕ) (s : Finset ℕ) (f : ℕ → ℂ) (θ : ℝ) :=
  ∑ y ∈ range A, ‖ft (fibre s A y) f θ‖ ^ 2

def pairs (s v : Finset ℕ) (f g : ℕ → ℂ) (n : ℕ) :=
  ∑ ij ∈ (s ×ˢ v).filter (fun ij => ij.1 + ij.2 = n), f ij.1 * g ij.2

lemma ft_sub (s : Finset ℕ) (f g : ℕ → ℂ) (θ : ℝ) :
    ft s (f - g) θ = ft s f θ - ft s g θ := by simp [ft, sub_mul, sum_sub_distrib]

lemma ft_pairs {s v : Finset ℕ} {T : ℕ}
    (h : ∀ i ∈ s, ∀ j ∈ v, i + j < T) (f g : ℕ → ℂ) (θ : ℝ) :
    ft (range T) (pairs s v f g) θ = ft s f θ * ft v g θ := by
  let p : ℕ × ℕ → ℕ := fun ij => ij.1 + ij.2
  have hp : ∀ x ∈ s ×ˢ v, p x ∈ range T := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_product.mp hx
    exact mem_range.mpr (h _ hx₁ _ hx₂)
  let F : ℕ × ℕ → ℂ := fun x => f x.1 * g x.2 * phase (θ * p x)
  calc
    _ = ∑ n ∈ range T, ∑ x ∈ (s ×ˢ v).filter (fun x => p x = n), F x := by
      refine sum_congr rfl fun n _ => ?_
      rw [pairs, sum_mul]
      refine sum_congr rfl fun ij hij => ?_
      exact congrArg (fun r : ℕ => f ij.1 * g ij.2 * phase (θ * r))
        (mem_filter.mp hij).2.symm
    _ = ∑ x ∈ s ×ˢ v, F x := sum_fiberwise_of_maps_to hp F
    _ = _ := by
      rw [sum_product, ft, ft, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [F, p, Nat.cast_add, mul_add, phase_add]
      ring

private lemma ft_diag (s : Finset ℕ) (f : ℕ → ℂ) (θ : ℝ) :
    ((‖ft s f θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, f i * conj (f j) * (phase (θ*i) * conj (phase (θ*j))) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ft, map_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul]
  ring

lemma sParseval {s : Finset ℕ} {T : ℕ} (h : ∀ i ∈ s, i < T) (f : ℕ → ℂ) :
    (∑ t ∈ range T, ‖ft s f ((t : ℝ) / T)‖ ^ 2) =
      (T : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  simp_rw [ft_diag]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  rw [sum_eq_single_of_mem i hi]
  · rw [← mul_sum, phase_cross (h _ hi) (h _ hi), ite_eq_left rfl, Complex.mul_conj',
      Complex.ofReal_pow, Complex.ofReal_natCast, mul_comm]
  · intro j hj hji
    rw [← mul_sum, phase_cross (h _ hi) (h _ hj), ite_eq_right (Ne.symm hji), mul_zero]

lemma energyParseval {s : Finset ℕ} {A T : ℕ} (hA : 0 < A)
    (h : ∀ i ∈ s, i < T) (f : ℕ → ℂ) :
    (∑ t ∈ range T, energy A s f ((t : ℝ) / T)) =
      (T : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  unfold energy
  rw [sum_comm]
  have H (y : ℕ) := sParseval (s := fibre s A y) (T := T)
    (fun i hi => h i (mem_fibre.mp hi).1) f
  simp_rw [H]
  rw [← mul_sum]
  congr 1
  exact sum_fiberwise_of_maps_to (s := s) (g := fun x => x % A)
    (t := range A) (fun i _ => mem_range.mpr (Nat.mod_lt i hA)) _

lemma energy_nonneg (A : ℕ) (s : Finset ℕ) (f : ℕ → ℂ) (θ : ℝ) :
    0 ≤ energy A s f θ := sum_nonneg fun _ _ => sq_nonneg _

lemma pair_error_one {s v : Finset ℕ} {T : ℕ} (f g : ℕ → ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ v, i + j < T) :
    (T : ℝ) * ∑ n ∈ range T, ‖pairs s v f f n - pairs s v g g n‖ ^ 2 ≤
      ∑ t ∈ range T,
        (2 * (‖ft s (f - g) (t / (T : ℝ))‖ ^ 2 * ‖ft v f (t / (T : ℝ))‖ ^ 2) +
         2 * (‖ft s g (t / (T : ℝ))‖ ^ 2 * ‖ft v (f - g) (t / (T : ℝ))‖ ^ 2)) := by
  have hT : ∀ n ∈ range T, n < T := fun _ hn => mem_range.mp hn
  change (T : ℝ) * (∑ n ∈ range T, ‖(pairs s v f f - pairs s v g g) n‖ ^ 2) ≤ _
  rw [← sParseval hT]
  refine sum_le_sum fun t _ => ?_
  rw [ft_sub, ft_pairs h, ft_pairs h, ft_sub, ft_sub]
  set θ := (t : ℝ) / T
  rw [show ft s f θ * ft v f θ - ft s g θ * ft v g θ =
      (ft s f θ - ft s g θ) * ft v f θ + ft s g θ * (ft v f θ - ft v g θ) by ring]
  exact (sq_norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, mul_pow, mul_pow])

private lemma grid_fact (A T : ℕ) (s v : Finset ℕ) (f g : ℕ → ℂ) :
    (∑ y ∈ range A, ∑ z ∈ range A, ∑ t ∈ range T,
       2 * (‖ft (fibre s A y) f (t / (T : ℝ))‖ ^ 2 *
            ‖ft (fibre v A z) g (t / (T : ℝ))‖ ^ 2)) =
     ∑ t ∈ range T, 2 * (energy A s f (t / (T : ℝ)) * energy A v g (t / (T : ℝ))) := by
  calc
    _ = ∑ y ∈ range A, ∑ t ∈ range T, 2 *
          (‖ft (fibre s A y) f (t / (T : ℝ))‖ ^ 2 * energy A v g (t / (T : ℝ))) := by
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← mul_sum, ← mul_sum, energy]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← mul_sum, ← sum_mul]
      rfl

def pairError (A T : ℕ) (s v : Finset ℕ) (f g : ℕ → ℂ) : ℝ :=
  ∑ y ∈ range A, ∑ z ∈ range A, ∑ n ∈ range T,
    ‖pairs (fibre s A y) (fibre v A z) f f n -
     pairs (fibre s A y) (fibre v A z) g g n‖ ^ 2

set_option maxHeartbeats 600000 in
theorem pair_error {A T : ℕ} {s v : Finset ℕ} (f g : ℕ → ℂ)
    {B D : ℝ} (hd : 0 ≤ D)
    (hA : 0 < A) (hT : 0 < T) (hs : ∀ i ∈ s, i < T) (hv : ∀ j ∈ v, j < T)
    (h : ∀ i ∈ s, ∀ j ∈ v, i + j < T)
    (hsB : ∑ i ∈ s, ‖g i‖ ^ 2 ≤ B) (hvB : ∑ j ∈ v, ‖f j‖ ^ 2 ≤ B)
    (hsD : ∀ θ : ℝ, energy A s (f - g) θ ≤ D)
    (hvD : ∀ θ : ℝ, energy A v (f - g) θ ≤ D) :
    pairError A T s v f g ≤ 4 * B * D := by
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < T)
  have aux (y z : ℕ) := pair_error_one (s := fibre s A y) (v := fibre v A z)
      (T := T) f g (fun i hi j hj => h i (mem_fibre.mp hi).1 j (mem_fibre.mp hj).1)
  have ls := sum_le_sum (s := range A) (fun y _ =>
      sum_le_sum (s := range A) (fun z _ => aux y z))
  conv_lhs at ls => simp only [← mul_sum]
  simp only [sum_add_distrib] at ls
  rw [grid_fact, grid_fact] at ls
  apply ls.trans
  calc
    _ ≤ (∑ t ∈ range T, 2 * D * energy A v f (t / (T : ℝ))) +
          ∑ t ∈ range T, 2 * D * energy A s g (t / (T : ℝ)) := by
        apply add_le_add
        · refine sum_le_sum fun t _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hsD _) (energy_nonneg ..)) (by norm_num)
        · refine sum_le_sum fun t _ => ?_
          rw [mul_assoc, mul_comm D]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hvD _) (energy_nonneg ..)) (by norm_num)
    _ ≤ (2 * D) * (T * B) + (2 * D) * (T * B) := by
      rw [← mul_sum, ← mul_sum, energyParseval hA hv, energyParseval hA hs]
      have hh : 0 ≤ 2 * D := by positivity
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvB (by positivity)) hh)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsB (by positivity)) hh)
    _ = _ := by ring

end
end LabelCover

/-
Elementary residue counting and grouping at a coarser modulus.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

lemma cop_congr {x y m : ℕ} (h : x % m = y % m) :
    x.Coprime m ↔ y.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
    Nat.gcd_comm x, Nat.gcd_comm y, Nat.gcd_rec m x, Nat.gcd_rec m y, h]

lemma cop_mod {x m q : ℕ} (hd : m ∣ q) :
    (x % q).Coprime m ↔ x.Coprime m := cop_congr (Nat.mod_mod_of_dvd x hd)

lemma fibre_div_inj (s : Finset ℕ) (q r : ℕ) :
    Set.InjOn (fun i => i / q) (↑(fibre s q r) : Set ℕ) := by
  intro i hi j hj he
  have hi' := (mem_fibre.mp hi).2
  have hj' := (mem_fibre.mp hj).2
  calc
    i = i % q + q * (i / q) := (Nat.mod_add_div i q).symm
    _ = j % q + q * (j / q) := by rw [hi', hj', show i / q = j / q from he]
    _ = j := Nat.mod_add_div j q

lemma fibre_card_ub {n q b : ℕ} (r : ℕ) (hq : 0 < q) (hb : n ≤ b*q) :
    (fibre (range n) q r).card ≤ b := by
  rw [← card_image_of_injOn (fibre_div_inj _ _ _)]
  refine le_trans (card_le_card ?_) (card_range b).le
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr
    ((mem_range.mp (mem_fibre.mp hj).1).trans_le hb))

lemma fibre_card_lb {n q r : ℕ} (hr : r < q) :
    n / q ≤ (fibre (range n) q r).card := by
  rw [← card_image_of_injOn (fibre_div_inj _ _ _)]
  refine le_trans (card_range (n/q)).symm.le (card_le_card ?_)
  intro i hi
  have hq := (Nat.zero_le r).trans_lt hr
  have hi' : q * (i+1) ≤ q * (n/q) := Nat.mul_le_mul_left _ (mem_range.mp hi)
  rw [mul_add, mul_one] at hi'
  refine mem_image.mpr ⟨r + q*i, mem_fibre.mpr ⟨mem_range.mpr ?_, ?_⟩, ?_⟩
  · have := Nat.mul_div_le n q
    omega
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr, zero_add]

lemma fibre_card_approx (n : ℕ) {q r : ℕ} (hr : r < q) :
    |((fibre (range n) q r).card : ℝ) - n / (q : ℝ)| ≤ 1 := by
  have hq : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by positivity
  have hlow := fibre_card_lb (n := n) hr
  have hhigh := fibre_card_ub (n := n) (b := n/q+1) r hq
    (by simpa [add_mul] using (Nat.lt_div_mul_add (a := n) hq).le)
  have hu : ((fibre (range n) q r).card : ℝ) ≤ ((n/q : ℕ) : ℝ) + 1 := by
    exact_mod_cast hhigh
  have hl : ((n/q : ℕ) : ℝ) ≤ (fibre (range n) q r).card := by exact_mod_cast hlow
  have hd1 : ((n/q : ℕ) : ℝ) ≤ (n : ℝ)/q := by
    rw [le_div_iff₀ hq', mul_comm]
    exact_mod_cast Nat.mul_div_le n q
  have hd2 : (n : ℝ)/q < ((n/q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hq', add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add hq
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma ioc_sum_mod {α : Type*} [AddCommGroup α] {a b : ℕ} (hab : a ≤ b)
    (q r : ℕ) (f : ℕ → α) :
    (∑ i ∈ fibre (Ioc a b) q r, f i) =
      (∑ i ∈ fibre (range (b+1)) q r, f i) - ∑ i ∈ fibre (range (a+1)) q r, f i := by
  have h : Ioc a b = Ico (a+1) (b+1) := by ext i; simp
  simp only [h, fibre, sum_filter]
  exact sum_Ico_eq_sub _ (Nat.succ_le_succ hab)

lemma ioc_card_approx {a b q r : ℕ} (hr : r < q) (hab : a ≤ b) :
    |((fibre (Ioc a b) q r).card : ℝ) - ((b-a : ℕ) : ℝ)/q| ≤ 2 := by
  have hh := ioc_sum_mod hab q r (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at hh
  rw [hh, Nat.cast_sub hab]
  have hb := abs_le.mp (fibre_card_approx (b+1) hr)
  have ha := abs_le.mp (fibre_card_approx (a+1) hr)
  simp only [Nat.cast_add, Nat.cast_one, add_div] at ha hb
  rw [sub_div]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma regroup_mod {α : Type*} [AddCommMonoid α] (s : Finset ℕ)
    {A Q : ℕ} (h : A ∣ Q) (hQ : 0 < Q) (y : ℕ) (f : ℕ → α) :
    (∑ x ∈ fibre s A y, f x) =
      ∑ r ∈ fibre (range Q) A y, ∑ x ∈ fibre s Q r, f x := by
  have hm {x : ℕ} (hx : x ∈ fibre s A y) : x % Q ∈ fibre (range Q) A y :=
    mem_fibre.mpr ⟨mem_range.mpr (Nat.mod_lt _ hQ),
      (Nat.mod_mod_of_dvd x h).trans (mem_fibre.mp hx).2⟩
  rw [← sum_fiberwise_of_maps_to (g := fun x : ℕ => x % Q) (fun _ hx => hm hx) f]
  refine sum_congr rfl fun r hr => ?_
  congr 1
  ext x
  simp only [mem_filter, mem_fibre]
  exact ⟨fun hh => ⟨hh.1.1, hh.2⟩, fun hh => ⟨⟨hh.1,
    by rw [← Nat.mod_mod_of_dvd x h, hh.2, (mem_fibre.mp hr).2]⟩, hh.2⟩⟩

lemma grid_cauchy {A Q m : ℕ} (hA : 0 < A) (hQ : Q = A*m) (f : ℕ → ℂ) :
    (∑ y ∈ range A, ‖∑ r ∈ fibre (range Q) A y, f r‖ ^ 2) ≤
      (m : ℝ) * ∑ r ∈ range Q, ‖f r‖ ^ 2 := by
  have hm (r : ℕ) (_ : r ∈ range Q) : r % A ∈ range A :=
    mem_range.mpr (Nat.mod_lt _ hA)
  rw [← sum_fiberwise_of_maps_to hm (fun r => ‖f r‖ ^ 2), mul_sum]
  refine sum_le_sum fun y _ => (sq_norm_sum_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (fibre_card_ub y hA (by rw [hQ, mul_comm] : Q ≤ m*A)))
    (sum_nonneg fun _ _ => sq_nonneg _)

end
end LabelCover

/-
Sum by parts in a residue vector with a uniform bound for the energy on every initial interval.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

private lemma parts {a b : ℕ} (hab : a < b) (h f : ℕ → ℂ) :
    (∑ x ∈ Ioc a b, h x * f x) =
      h b * (∑ x ∈ Ioc a b, f x) -
        ∑ j ∈ Ioc a (b-1), (h (j+1) - h j) * (∑ x ∈ Ioc a j, f x) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [show a.succ - 1 = a by omega, Finset.Ioc_eq_empty_of_le le_rfl]
    simp
  | succ b hb ih =>
    rw [sum_Ioc_succ_top (by omega : a ≤ b), ih, sum_Ioc_succ_top (by omega : a ≤ b),
      Nat.add_sub_cancel, show Ioc a b = Ioc a (b-1) ∪ {b} by
        ext x
        simp only [mem_Ioc, mem_union, mem_singleton]
        omega]
    have he : Disjoint (Ioc a (b-1)) {b} := by
      simp only [disjoint_singleton_right, mem_Ioc]
      omega
    simp only [sum_union he, sum_singleton]
    have he' := sum_Ioc_succ_top (f := f) (by omega : a ≤ b-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at he'
    rw [he']
    ring

private lemma parts_base {a b A : ℕ} {E : ℝ} (hab : a < b) (hE : 0 ≤ E)
    (F : ℕ → ℕ → ℂ) (δ : ℝ)
    (hp : ∀ j ∈ Ioc a b, ∑ y ∈ range A, ‖∑ x ∈ Ioc a j, F y x‖ ^ 2 ≤ E) :
    (∑ y ∈ range A, ‖∑ x ∈ Ioc a b, phase (δ*x) * F y x‖ ^ 2) ≤
      2 * E + 2 * ((b : ℝ) ^ 2 * (8 * |δ|) ^ 2 * E) := by
  let h (j : ℕ) := phase (δ*j)
  let s (j : ℕ) (y : ℕ) := ∑ x ∈ Ioc a j, F y x
  let t := Ioc a (b-1)
  have hc : (t.card : ℝ) ≤ b := by
    exact_mod_cast (by simp [t]; omega : t.card ≤ b)
  have H (j : ℕ) (hj : j ∈ t) : (∑ y ∈ range A, ‖(h (j+1) - h j) * s j y‖ ^ 2)
      ≤ (8 * |δ|) ^ 2 * E := by
    conv_lhs => simp only [norm_mul, mul_pow, ← mul_sum]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (phase_dist δ j) _) (hp j ?_)
      (by positivity) (by positivity)
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1, le_trans (mem_Ioc.mp hj).2 (Nat.sub_le _ _)⟩
  have hR : (∑ y ∈ range A, ‖∑ j ∈ t, (h (j+1) - h j) * s j y‖ ^ 2)
      ≤ (b : ℝ) ^ 2 * (8 * |δ|) ^ 2 * E := by
    refine (sum_le_sum fun y _ =>
      sq_norm_sum_le t (fun j => (h (j+1) - h j) * s j y)).trans ?_
    rw [← mul_sum, sum_comm]
    have hs := sum_le_sum H
    rw [sum_const, nsmul_eq_mul] at hs
    refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
    calc
      _ ≤ (b : ℝ) * (b * ((8 * |δ|) ^ 2 * E)) := by gcongr
      _ = _ := by ring
  have hB : (∑ y ∈ range A, ‖h b * s b y‖ ^ 2) ≤ E := by
    simp only [h, norm_mul, norm_phase, one_mul]
    exact hp _ (mem_Ioc.mpr ⟨hab, le_rfl⟩)
  calc
    _ ≤ ∑ y ∈ range A, (2 * ‖h b * s b y‖ ^ 2 +
         2 * ‖∑ j ∈ t, (h (j+1) - h j) * s j y‖ ^ 2) := by
      refine sum_le_sum fun y _ => ?_
      rw [parts hab h (F y)]
      exact sq_norm_sub_le _ _
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      gcongr

set_option maxHeartbeats 500000 in
theorem parts_mean {a b A : ℕ} {E D : ℝ} (hab : a < b)
    (hE : 0 ≤ E) (F : ℕ → ℕ → ℂ) (m : ℕ → ℂ) (δ : ℝ)
    (hp : ∀ j ∈ Ioc a b,
      ∑ y ∈ range A, ‖(∑ x ∈ Ioc a j, F y x) - ((j-a : ℕ) : ℂ) * m y‖ ^ 2 ≤ E)
    (hm : ∀ y ∈ range A, ‖m y‖ ≤ D) :
    (∑ y ∈ range A, ‖∑ x ∈ Ioc a b, phase (δ*x) * F y x‖ ^ 2) ≤
      (4 + 256 * (b : ℝ)^2 * δ^2) * E + 2 * A * ((b : ℝ) * D) ^ 2 := by
  let G (y x : ℕ) := F y x - m y
  have hG := parts_base hab hE G δ (by
    intro j hj
    simp only [G, sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul]
    exact hp j hj)
  have aux (y : ℕ) (hy : y ∈ range A) :
      ‖∑ x ∈ Ioc a b, phase (δ*x) * F y x‖ ^ 2 ≤
       2 * ‖∑ x ∈ Ioc a b, phase (δ*x) * G y x‖ ^ 2 + 2 * ((b : ℝ) * D) ^ 2 := by
    have he : (∑ x ∈ Ioc a b, phase (δ*x) * F y x) =
        (∑ x ∈ Ioc a b, phase (δ*x) * G y x) + (∑ x ∈ Ioc a b, phase (δ*x)) * m y := by
      simp only [G, mul_sub, sum_sub_distrib, ← sum_mul, sub_add_cancel]
    rw [he]
    refine (sq_norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hu : ‖∑ x ∈ Ioc a b, phase (δ*x)‖ ≤ (b : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simp
    gcongr
    exact hm y hy
  refine (sum_le_sum aux).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hG (by norm_num : (0 : ℝ) ≤ 2)) le_rfl).trans_eq ?_
  rw [mul_pow (8 : ℝ) |δ|, sq_abs]
  ring

end
end LabelCover

/-
Bounds on units in one residue after deleting the multiples of a new prime.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

private lemma unit_fibre_count {A t : ℕ} [NeZero A] [NeZero t] (h : A ∣ t)
    (y : (ZMod A)ˣ) :
    A.totient * (univ.filter (fun u : (ZMod t)ˣ => ZMod.unitsMap h u = y)).card =
      t.totient := by
  let g := ZMod.unitsMap h
  have hall (v : (ZMod A)ˣ) : v ∈ Set.range g := ZMod.unitsMap_surjective h v
  have he (v : (ZMod A)ˣ) : (univ.filter (fun u : (ZMod t)ˣ => g u = v)).card =
      (univ.filter (fun u : (ZMod t)ˣ => g u = y)).card :=
    MonoidHom.card_fiber_eq_of_mem_range g (hall v) (hall y)
  have H := card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod t)ˣ))
    (t := (univ : Finset (ZMod A)ˣ)) (f := g) (fun _ _ => mem_univ _)
  simp only [he, sum_const, card_univ, ZMod.card_units_eq_totient, smul_eq_mul] at H
  exact H.symm

def missing (A y t p : ℕ) : Finset ℕ :=
  (fibre (range (p*t)) A y).filter (fun r => r.Coprime t ∧ p ∣ r)

lemma missing_card {A y t p : ℕ} (hA : 0 < A) (ht : 0 < t) (hd : A ∣ t)
    (hp : p.Prime) :
    A.totient * (p-1) * (missing A y t p).card ≤ (p*t).totient := by
  by_cases h : (missing A y t p).Nonempty
  · let : NeZero t := ⟨ht.ne'⟩
    let : NeZero A := ⟨hA.ne'⟩
    obtain ⟨v,hv⟩ := h
    obtain ⟨hv',hc,hvdiv⟩ := mem_filter.mp hv
    have hpt : p.Coprime t := Nat.Coprime.of_dvd_left hvdiv hc
    have hy : y.Coprime A := by
      rw [← (mem_fibre.mp hv').2]
      exact (cop_mod (dvd_refl A)).mpr (Nat.Coprime.of_dvd_right hd hc)
    let Y := ZMod.unitOfCoprime y hy
    let S := (univ : Finset (ZMod t)ˣ).filter (fun u => ZMod.unitsMap hd u = Y)
    have he : A.totient * S.card = t.totient := unit_fibre_count hd Y
    have hle : (missing A y t p).card ≤ S.card := by
      let f (r : ℕ) := if hr : r.Coprime t then ZMod.unitOfCoprime r hr else 1
      have hf {r : ℕ} (hr : r ∈ missing A y t p) :
          ((f r : (ZMod t)ˣ) : ZMod t) = (r : ZMod t) := by
        simp only [f, dite_eq_left (mem_filter.mp hr).2.1, ZMod.coe_unitOfCoprime]
      refine card_le_card_of_injOn f ?_ ?_
      · intro r hr
        have hmod := (mem_fibre.mp (mem_filter.mp hr).1).2
        refine mem_filter.mpr ⟨mem_univ _,Units.ext ?_⟩
        rw [ZMod.unitsMap_val, hf hr, ZMod.cast_natCast hd]
        change (r : ZMod A) = ↑(ZMod.unitOfCoprime y hy)
        rw [ZMod.coe_unitOfCoprime, ← hmod, ← ZMod.val_natCast, ZMod.natCast_zmod_val]
      · intro r hr s hs hrs
        have heq := congrArg (fun x : (ZMod t)ˣ => (x : ZMod t).val) hrs
        simp only [hf hr, hf hs, ZMod.val_natCast] at heq
        obtain ⟨hr',_,hrd⟩ := mem_filter.mp hr
        obtain ⟨hs',_,hsd⟩ := mem_filter.mp hs
        have hpe : r ≡ s [MOD p] :=
          (Nat.modEq_zero_iff_dvd.mpr hrd).trans (Nat.modEq_zero_iff_dvd.mpr hsd).symm
        have hrt : r ≡ s [MOD p*t] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hpt).mp ⟨hpe, heq⟩
        change r % (p*t) = s % (p*t) at hrt
        rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_fibre.mp hr').1),
          Nat.mod_eq_of_lt (mem_range.mp (mem_fibre.mp hs').1)] at hrt
    rw [Nat.totient_mul hpt, Nat.totient_prime hp, ← he, mul_comm A.totient (p-1),
      mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
  · simp [not_nonempty_iff_eq_empty.mp h]

end
end LabelCover

/-
Exact cancellation on a complete period with an uncancelled prime in the denominator.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

lemma mod_shift {m t : ℕ} (h : m ∣ t) (n : ℕ) : (t+n) % m = n % m := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod]

lemma cop_shift {m t : ℕ} (h : m ∣ t) (n : ℕ) :
    (t+n).Coprime m ↔ n.Coprime m := cop_congr (mod_shift h n)

lemma nontriv_root {p t : ℕ} {u : ℤ} (hp : 0 < p) (ht : 0 < t)
    (hn : ¬ p ∣ u.natAbs) :
    phase (u / (((p*t : ℕ) : ℝ)) * t) ≠ 1 := by
  intro he
  obtain ⟨a,ha⟩ := phase_eq.mp he
  apply hn
  apply Int.natCast_dvd.mp
  refine ⟨a, ?_⟩
  have hp' : (0 : ℝ) < p := by positivity
  have ht' : (0 : ℝ) < t := by positivity
  rw [Nat.cast_mul] at ha
  field_simp at ha
  exact_mod_cast (by linarith : (u : ℝ) = p * (a : ℝ))

lemma period_vanish {p t A : ℕ} {u : ℤ} (hp : 0 < p) (ht : 0 < t)
    (hn : ¬ p ∣ u.natAbs) (ha : A ∣ t) (y : ℕ)
    (f : ℕ → ℂ) (hf : ∀ i, f (t+i) = f i) :
    (∑ i ∈ fibre (range (p*t)) A y, f i * phase (u / (((p*t : ℕ) : ℝ)) * i)) = 0 := by
  let α : ℝ := u / (((p*t : ℕ) : ℝ))
  let F (i : ℕ) := if i % A = y then f i * phase (α * i) else 0
  have H (i : ℕ) : F (t+i) = phase (α * t) * F i := by
    simp only [F, mod_shift ha, hf, Nat.cast_add, mul_add, phase_add]
    split_ifs <;> ring
  have H' (i v : ℕ) : f (v*t+i) = f i := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [Nat.succ_mul, add_comm (v*t), add_assoc, hf, ih]
  have heq : phase (α * (p*t : ℕ)) = 1 := by
    dsimp only [α]
    rw [div_mul_cancel₀ _ (by positivity), phase_int]
  have H0 (i : ℕ) : F (p*t+i) = F i := by
    simp only [F, mod_shift (dvd_mul_of_dvd_right ha p), H', Nat.cast_add, mul_add,
      phase_add, heq, one_mul]
  have hs := congrArg (fun n => ∑ i ∈ range n, F i) (Nat.add_comm t (p*t))
  rw [sum_range_add, sum_range_add] at hs
  simp only [H, H0, ← mul_sum] at hs
  have H1 : phase (α*t) * (∑ i ∈ range (p*t), F i) = ∑ i ∈ range (p*t), F i := by
    rw [add_comm] at hs
    exact add_right_cancel hs
  have Hz : (phase (α*t) - 1) * (∑ i ∈ range (p*t), F i) = 0 := by
    rw [sub_mul, H1, one_mul, sub_self]
  rw [fibre, sum_filter]
  exact (mul_eq_zero.mp Hz).resolve_left (sub_ne_zero.mpr (nontriv_root hp ht hn))

lemma period_units {p t A : ℕ} {u : ℤ} (hp : p.Prime) (ht : 0 < t)
    (hn : ¬ p ∣ u.natAbs) (ha : A ∣ t) (y : ℕ) (c : ℂ) :
    ‖∑ i ∈ fibre (range (p*t)) A y, (if i.Coprime (p*t) then c else 0) *
       phase (u / (((p*t : ℕ) : ℝ)) * i)‖ ≤ ((missing A y t p).card : ℝ) * ‖c‖ := by
  let E (i : ℕ) := phase (u / (((p*t : ℕ) : ℝ)) * i)
  let s := fibre (range (p*t)) A y
  have hS : (∑ i ∈ s, (if i.Coprime t then c else 0) * E i) = 0 :=
    period_vanish hp.pos ht hn ha y (fun i => if i.Coprime t then c else 0)
      (fun i => by simp only [cop_shift (dvd_refl t)])
  have he : (∑ i ∈ s, (if i.Coprime (p*t) then c else 0) * E i) +
      (∑ i ∈ missing A y t p, c * E i) = 0 := by
    refine Eq.trans ?_ hS
    rw [missing, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have ep : i.Coprime p ↔ ¬p ∣ i := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    simp only [Nat.coprime_mul_iff_right, ep]
    by_cases h : p ∣ i <;> by_cases hi : i.Coprime t <;> simp [h, hi]
  rw [eq_neg_of_add_eq_zero_left he, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  simp [E]

end
end LabelCover

/-
Prime and wheel weights, their interval masses and elementary mean-square bounds.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open KcDev.SingularWheel

def primeWt (n : ℕ) : ℂ := (w n : ℂ)
def wheelWt (z n : ℕ) : ℂ := (betaV z n : ℂ)
def pMean (q r : ℕ) : ℂ := if r.Coprime q then 1 / (q.totient : ℂ) else 0
def wMean (z q r : ℕ) : ℂ := wheelWt z r / q
def base (z : ℕ) : ℝ := (V z : ℝ) / (V z).totient

lemma base_pos (z : ℕ) : 0 < base z :=
  div_pos (by exact_mod_cast V_pos z) (by exact_mod_cast V_totient_pos z)

lemma primeWt_ne {n : ℕ} (h : primeWt n ≠ 0) : n.Prime := by
  by_contra hn
  exact h (by simp [primeWt, w, hn])

lemma wheelWt_norm (z n : ℕ) : ‖wheelWt z n‖ ≤ base z := by
  rw [wheelWt, Complex.norm_real, Real.norm_of_nonneg (betaV_nonneg z n)]
  exact betaV_le_ratio _ _

lemma wheelWt_mod {z q : ℕ} (h : V z ∣ q) (n : ℕ) :
    wheelWt z (n % q) = wheelWt z n := by
  simp only [wheelWt, betaV, cop_mod h]

lemma wMean_dev {z q r a b : ℕ} (hd : V z ∣ q) (hr : r < q) (hab : a ≤ b) :
    ‖(∑ i ∈ fibre (Ioc a b) q r, wheelWt z i) -
      ((b-a : ℕ) : ℂ) * wMean z q r‖ ^ 2 ≤ 4 * base z ^ 2 := by
  let s := fibre (Ioc a b) q r
  have hh : (∑ i ∈ s, wheelWt z i) = (s.card : ℂ) * wheelWt z r := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => by
      rw [← wheelWt_mod hd i, (mem_fibre.mp hi).2]
  rw [hh, wMean, show (s.card : ℂ) * wheelWt z r -
      ((b-a : ℕ) : ℂ) * (wheelWt z r / q) =
      (((s.card : ℝ) - ((b-a : ℕ) : ℝ) / q : ℝ) : ℂ) * wheelWt z r by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (ioc_card_approx hr hab) (wheelWt_norm z r)
      (norm_nonneg _) (by norm_num)) 2).trans_eq ?_
  ring

lemma primeWt_sum_le (B : ℕ) :
    (∑ i ∈ range (B+1), w i) ≤ 2 * (B : ℝ) := by
  have hh := Chebyshev.theta_le_log4_mul_x (x := B) (by positivity)
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast] at hh
  have h : Icc 0 B = range (B+1) := by ext i; simp
  rw [h, sum_filter] at hh
  have hl : Real.log 4 ≤ 2 := by
    have he : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    exact Real.log_le_iff_le_exp (by norm_num) |>.mpr he
  exact hh.trans (mul_le_mul_of_nonneg_right hl (by positivity))

lemma primeWt_energy_le {B : ℕ} {L : ℝ} {s : Finset ℕ}
    (hB : 0 < B) (hL : Real.log B ≤ L) (hs : ∀ i ∈ s, i ≤ B) :
    ∑ i ∈ s, ‖primeWt i‖ ^ 2 ≤ 2 * (B : ℝ) * L := by
  have hL0 := (Real.log_nonneg (x := B) (by exact_mod_cast hB)).trans hL
  calc
    _ ≤ ∑ i ∈ s, w i * L := by
      refine sum_le_sum fun i hi => ?_
      rw [primeWt, Complex.norm_real, Real.norm_of_nonneg (w_nonneg _), sq]
      exact mul_le_mul_of_nonneg_left ((w_le_log (by exact_mod_cast hs i hi : (i : ℝ) ≤ B)
        (by exact_mod_cast hB)).trans hL) (w_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ hL0
      refine le_trans ?_ (primeWt_sum_le B)
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hs i hi))) (fun i _ _ => w_nonneg i)

lemma wheelWt_energy_le {B z : ℕ} {L : ℝ} {s : Finset ℕ}
    (hB : 0 < B) (hL : base z ^ 2 ≤ L) (hs : ∀ i ∈ s, i ≤ B) :
    ∑ i ∈ s, ‖wheelWt z i‖ ^ 2 ≤ 2 * (B : ℝ) * L := by
  have hsub : s ⊆ range (B+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hs i hi))
  have hc := (card_le_card hsub).trans (card_range _).le
  refine (sum_le_sum fun i (_ : i ∈ s) =>
    (pow_le_pow_left₀ (norm_nonneg _) (wheelWt_norm z i) 2).trans hL).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : s.card ≤ 2*B))
    ((sq_nonneg _).trans hL)

end
end LabelCover

/-
Use the verified single-modulus theta variance on both endpoints of an interval.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open KcDev.SingularWheel

def thetaErr (b q r : ℕ) : ℝ :=
  (∑ i ∈ (Icc 1 b).filter (fun i => i.Prime ∧ i ≡ r [MOD q]), Real.log (i : ℝ)) -
    (b : ℝ) / (q.totient : ℝ)

private lemma theta_sum {q r : ℕ} (hr : r < q) (b : ℕ) :
    (∑ i ∈ fibre (range (b+1)) q r, primeWt i) =
       (((∑ i ∈ (Icc 1 b).filter (fun i => i.Prime ∧ i ≡ r [MOD q]),
        Real.log (i : ℝ)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  have he : (Icc 1 b).filter (fun i => i.Prime ∧ i ≡ r [MOD q]) =
      (fibre (range (b+1)) q r).filter Nat.Prime := by
    ext i
    simp only [mem_filter, mem_Icc, mem_fibre, mem_range, Nat.ModEq, Nat.mod_eq_of_lt hr]
    constructor
    · rintro ⟨⟨_, h⟩,hp,hmod⟩
      exact ⟨⟨Nat.lt_succ_of_le h,hmod⟩,hp⟩
    · rintro ⟨⟨h,hmod⟩,hp⟩
      exact ⟨⟨hp.one_le, Nat.le_of_lt_succ h⟩,hp,hmod⟩
  rw [he, sum_filter]
  exact sum_congr rfl fun i _ => by by_cases h : i.Prime <;> simp [primeWt, w, h]

lemma prime_dev {a b q r : ℕ} (hr : r < q) (hab : a ≤ b) (hqa : q ≤ a) :
    ‖(∑ i ∈ fibre (Ioc a b) q r, primeWt i) -
      ((b-a : ℕ) : ℂ) * pMean q r‖ ^ 2 =
      if r.Coprime q then (thetaErr b q r - thetaErr a q r)^2 else 0 := by
  by_cases hc : r.Coprime q
  · have hh : (∑ i ∈ fibre (Ioc a b) q r, primeWt i) -
        ((b-a : ℕ) : ℂ) * pMean q r = ((thetaErr b q r - thetaErr a q r : ℝ) : ℂ) := by
      rw [ioc_sum_mod hab, theta_sum hr, theta_sum hr, pMean, ite_eq_left hc,
        Nat.cast_sub hab, thetaErr, thetaErr]
      push_cast
      ring
    rw [hh, ite_eq_left hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · have he : (∑ i ∈ fibre (Ioc a b) q r, primeWt i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      by_contra h
      obtain ⟨hi', hir⟩ := mem_fibre.mp hi
      have hqi : q < i := lt_of_le_of_lt hqa (mem_Ioc.mp hi').1
      have hc' := (primeWt_ne h).coprime_iff_not_dvd.mpr
        (fun hd => hqi.not_ge (Nat.le_of_dvd (show 0 < q by omega) hd))
      apply hc
      rw [← hir]
      exact (cop_mod (dvd_refl q)).mpr hc'
    simp [he, pMean, hc]

def ThetaBound (C : ℝ) : Prop :=
  ∀ {B a q : ℕ} {L : ℝ}, 0 < q → 4 ≤ a → a ≤ B → Real.log B ≤ L →
    (∑ r ∈ (range q).filter fun r => r.Coprime q, thetaErr a q r ^ 2) ≤
      C * (B : ℝ) * L^4

theorem exists_theta : ∃ C : ℝ, 0 < C ∧ ThetaBound C := by
  obtain ⟨C, hC, h⟩ := Conjectures.Goldbach.JointThetaVariance
  refine ⟨C, hC, ?_⟩
  intro B a q L hq ha hab hl
  let : NeZero q := ⟨hq.ne'⟩
  have hh := h q a (by exact_mod_cast ha)
  simp only [Nat.floor_natCast] at hh
  apply hh.trans
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have hlog := Real.log_nonneg ha'
  have hlog' := (Real.log_le_log (by positivity : (0 : ℝ) < a)
    (show (a : ℝ) ≤ B by exact_mod_cast hab)).trans hl
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hab : (a : ℝ) ≤ B) hC.le)
    (pow_le_pow_left₀ hlog hlog' _) (by positivity) (by positivity)

lemma prime_var {B a b q : ℕ} {L C : ℝ} (h : ThetaBound C) (ha : 4 ≤ a)
    (hab : a ≤ b) (hb : b ≤ B) (hq : 0 < q) (hqa : q ≤ a) (hl : Real.log B ≤ L) :
    (∑ r ∈ range q, ‖(∑ i ∈ fibre (Ioc a b) q r, primeWt i) -
      ((b-a : ℕ) : ℂ) * pMean q r‖ ^ 2) ≤ 4 * (C * (B : ℝ) * L ^ 4) := by
  let u := (range q).filter fun r => r.Coprime q
  have h1 := h hq ha (hab.trans hb) hl
  have h2 := h hq (ha.trans hab) hb hl
  calc
    _ = ∑ r ∈ u, (thetaErr b q r - thetaErr a q r)^2 := by
      unfold u
      rw [sum_filter]
      exact sum_congr rfl fun r hr => prime_dev (mem_range.mp hr) hab hqa
    _ ≤ ∑ r ∈ u, (2 * thetaErr a q r ^ 2 + 2 * thetaErr b q r ^ 2) := by
      exact sum_le_sum fun r _ => by nlinarith [sq_nonneg (thetaErr a q r + thetaErr b q r)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      simp only [u]
      linarith

lemma wheel_var {B a b z q : ℕ} {L : ℝ} (hV : V z ∣ q) (hl : base z ^ 2 ≤ L)
    (h1 : 1 ≤ L) (hQ : q ≤ B) (hab : a ≤ b) :
    (∑ r ∈ range q, ‖(∑ i ∈ fibre (Ioc a b) q r, wheelWt z i) -
      ((b-a : ℕ) : ℂ) * wMean z q r‖ ^ 2) ≤ 4 * ((B : ℝ) * L ^ 4) := by
  have h2 : base z ^ 2 ≤ L ^ 4 := hl.trans (le_self_pow₀ h1 (by norm_num))
  refine (sum_le_sum fun r hr => wMean_dev hV (mem_range.mp hr) hab).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, mul_comm _ (4 : ℝ), mul_assoc]
  gcongr

def drift (z q r : ℕ) : ℂ := pMean q r - wMean z q r

theorem weight_var {B a b q z : ℕ} {L C : ℝ} (h : ThetaBound C) (ha : 4 ≤ a)
    (hab : a ≤ b) (hb : b ≤ B) (hq : 0 < q) (hqa : q ≤ a) (hl : Real.log B ≤ L)
    (hV : V z ∣ q) (hbase : base z ^ 2 ≤ L) (h1 : 1 ≤ L) :
    (∑ r ∈ range q, ‖(∑ i ∈ fibre (Ioc a b) q r, (primeWt - wheelWt z) i) -
      ((b-a : ℕ) : ℂ) * drift z q r‖ ^ 2) ≤ (8*C + 8) * B * L ^ 4 := by
  have h2 := wheel_var hV hbase h1 (hqa.trans (hab.trans hb)) hab
  have h3 := prime_var h ha hab hb hq hqa hl
  let X (r : ℕ) := (∑ i ∈ fibre (Ioc a b) q r, primeWt i) - ((b-a : ℕ) : ℂ) * pMean q r
  let Y (r : ℕ) := (∑ i ∈ fibre (Ioc a b) q r, wheelWt z i) - ((b-a : ℕ) : ℂ) * wMean z q r
  calc
    _ ≤ ∑ r ∈ range q, (2 * ‖X r‖ ^ 2 + 2 * ‖Y r‖ ^ 2) := by
      refine sum_le_sum fun r _ => ?_
      rw [show (∑ i ∈ fibre (Ioc a b) q r, (primeWt - wheelWt z) i) -
          ((b-a : ℕ) : ℂ) * drift z q r = X r - Y r by
        simp only [drift, Pi.sub_apply, sum_sub_distrib, X, Y]
        ring]
      exact sq_norm_sub_le _ _
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      dsimp only [X, Y]
      linarith

end
end LabelCover

/-
Mean terms at a rational frequency. An unrepresented prime factor forces cancellation.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open KcDev.SingularWheel

def smallSupport (A z : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ A → p ≤ z

lemma smallSupport.mul {A B z : ℕ} (ha : smallSupport A z) (hb : smallSupport B z) :
    smallSupport (A*B) z := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (ha _ hp) (hb _ hp)

lemma smallSupport.prim (z : ℕ) : smallSupport (V z) z :=
  fun _ hp h => hp.dvd_primorial_iff.mp h

lemma drift_zero {z q : ℕ} (hq : 0 < q) (hd : V z ∣ q) (hs : smallSupport q z)
    (r : ℕ) : drift z q r = 0 := by
  have hc : r.Coprime q ↔ r.Coprime (V z) := by
    refine ⟨Nat.Coprime.of_dvd_right hd, fun hv => Nat.coprime_of_dvd ?_⟩
    intro p hp hpr hpq
    have hn : p.Coprime (V z) := Nat.Coprime.of_dvd_left hpr hv
    exact hp.coprime_iff_not_dvd.mp hn (hp.dvd_primorial_iff.mpr (hs p hp hpq))
  by_cases hr : r.Coprime q
  · have he : q.primeFactors = z.primesLE := by
      ext p
      rw [Nat.mem_primeFactors, Nat.mem_primesLE]
      refine ⟨fun hh => ⟨hs _ hh.1 hh.2.1, hh.1⟩, ?_⟩
      rintro ⟨hp,h'⟩
      exact ⟨h', dvd_trans (h'.dvd_primorial_iff.mpr hp) hd, hq.ne'⟩
    have heq : q.totient * V z = q * (V z).totient := by
      have ht := Nat.totient_mul_prod_primeFactors q
      rw [he] at ht
      rw [V_eq_prod_primesLE,
        totient_prod_primes _ (fun p hp => Nat.prime_of_mem_primesLE hp)]
      exact ht
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hv0 : ((V z).totient : ℂ) ≠ 0 := by exact_mod_cast (V_totient_pos _).ne'
    have ht0 : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    rw [drift, sub_eq_zero, pMean, wMean, wheelWt, betaV, ite_eq_left hr,
      ite_eq_left (hc.mp hr)]
    push_cast
    field_simp
    exact_mod_cast (by nlinarith : (V z).totient * q = q.totient * V z)
  · simp [drift, pMean, hr, wMean, wheelWt, betaV, mt hc.mpr hr]

def arcMean (A z q : ℕ) (u : ℤ) (y : ℕ) : ℂ :=
  ∑ r ∈ fibre (range q) A y, drift z q r * phase (u / (q : ℝ) * r)

lemma arc_large {p A z t : ℕ} {u : ℤ}
    (hp : p.Prime) (ht : 0 < t) (hz : 0 < z) (hpz : z < p)
    (hA : 0 < A) (hphi : A ≤ 3 * A.totient)
    (hn : ¬ p ∣ u.natAbs) (hAt : A ∣ t) (hVt : V z ∣ t) (y : ℕ) :
    ‖arcMean A z (p*t) u y‖ ≤ 3 / ((A : ℝ)*z) := by
  have hw : (∑ r ∈ fibre (range (p*t)) A y, wMean z (p*t) r *
      phase (u / (((p*t : ℕ) : ℝ)) * r)) = 0 := by
    refine period_vanish hp.pos ht hn hAt y _ ?_
    intro i
    simp only [wMean, wheelWt, betaV, cop_shift hVt]
  rw [arcMean]
  simp only [drift, sub_mul, sum_sub_distrib, hw, sub_zero]
  refine (period_units hp ht hn hAt y (1 / ((p*t).totient : ℂ))).trans ?_
  have hh : ((p*t).totient : ℝ) > 0 := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hp.pos ht)
  have hcard := missing_card (y := y) hA ht hAt hp
  have hb : A * z * (missing A y t p).card ≤ 3 * (p*t).totient := by
    calc
      _ ≤ 3 * A.totient * (p-1) * (missing A y t p).card := by
        have : z ≤ p-1 := by omega
        gcongr
      _ = 3 * (A.totient * (p-1) * (missing A y t p).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcard
  rw [norm_div, norm_one, Complex.norm_natCast, ← mul_div_assoc, mul_one]
  rw [div_le_div_iff₀ hh (by positivity), mul_comm]
  exact_mod_cast hb

theorem mean_bound {A z d : ℕ} {a : ℤ}
    (hA : 0 < A) (hz : 0 < z) (hd : 0 < d) (hphi : A ≤ 3 * A.totient)
    (hs : smallSupport A z) (hr : a.natAbs.Coprime d) (y : ℕ) :
    ‖arcMean A z (A*(d*V z)) (a * (V z : ℤ)) y‖ ≤ 3 / ((A : ℝ)*z) := by
  by_cases h : smallSupport d z
  · have hq := hs.mul (h.mul (smallSupport.prim z))
    have hv := V_pos z
    have hed : V z ∣ A*(d*V z) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    simp only [arcMean, drift_zero (by positivity) hed hq, zero_mul, sum_const_zero, norm_zero]
    positivity
  unfold smallSupport at h
  push Not at h
  obtain ⟨p,hp,hpd,hpz⟩ := h
  have he : ¬p ∣ (a * (V z : ℤ)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, hp.dvd_mul]
    exact not_or.mpr ⟨hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hpd hr.symm),
      fun hdv => hpz.not_ge (hp.dvd_primorial_iff.mp hdv)⟩
  obtain ⟨k,hk⟩ := hpd
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hk; omega)
  have hv := V_pos z
  rw [show A*(d*V z) = p*(A*(k*V z)) by rw [hk]; ring]
  exact arc_large hp (by positivity) hz hpz hA hphi he (dvd_mul_right _ _)
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) y

end
end LabelCover

/-
Transfer the interval discrepancy from progressions to arbitrary frequencies.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open KcDev.SingularWheel

def twist (A q : ℕ) (u : ℤ) (f : ℕ → ℂ) (y x : ℕ) : ℂ :=
  if x % A = y then f x * phase (u / (q : ℝ) * x) else 0

lemma twist_sum (s : Finset ℕ) {A q : ℕ} (h : A ∣ q) (hq : 0 < q)
    (u : ℤ) (f : ℕ → ℂ) (y : ℕ) :
    (∑ x ∈ s, twist A q u f y x) =
      ∑ r ∈ fibre (range q) A y, (∑ x ∈ fibre s q r, f x) * phase (u / (q : ℝ) * r) := by
  simp only [twist, ← sum_filter]
  rw [show s.filter (fun x => x % A = y) = fibre s A y from rfl, regroup_mod s h hq]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [char_period _ q hq x, (mem_fibre.mp hx).2]

lemma ft_twist (s : Finset ℕ) (A q : ℕ) (u : ℤ) (f : ℕ → ℂ)
    (θ δ : ℝ) (he : θ = δ + u / (q : ℝ)) (y : ℕ) :
    ft (fibre s A y) f θ = ∑ x ∈ s, phase (δ*x) * twist A q u f y x := by
  rw [ft, fibre, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [twist, he, add_mul, phase_add]
  split_ifs <;> ring

def pref (s : Finset ℕ) (z q : ℕ) (u : ℤ) (r : ℕ) :=
  ((∑ i ∈ fibre s q r, (primeWt - wheelWt z) i) - (s.card : ℂ) * drift z q r) *
     phase (u / (q : ℝ) * r)

theorem pref_sum (s : Finset ℕ) {A q : ℕ} (h : A ∣ q) (hq : 0 < q)
    (u : ℤ) (z y : ℕ) :
    (∑ x ∈ s, twist A q u (primeWt - wheelWt z) y x) - (s.card : ℂ) * arcMean A z q u y =
      ∑ r ∈ fibre (range q) A y, pref s z q u r := by
  rw [twist_sum s h hq, arcMean, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun r _ => by rw [pref, sub_mul, mul_assoc]

theorem prefix_energy {B a b q A m z : ℕ} {L C : ℝ} (h : ThetaBound C) (ha : 4 ≤ a)
    (hab : a ≤ b) (hb : b ≤ B) (hq : 0 < q) (hqa : q ≤ a) (hl : Real.log B ≤ L)
    (hV : V z ∣ q) (hbase : base z ^ 2 ≤ L) (h1 : 1 ≤ L) (hA : 0 < A)
    (hQ : q = A*m) (u : ℤ) :
    (∑ y ∈ range A, ‖(∑ x ∈ Ioc a b, twist A q u (primeWt - wheelWt z) y x) -
         ((b-a : ℕ) : ℂ) * arcMean A z q u y‖ ^ 2) ≤
        (m : ℝ) * ((8*C + 8) * B * L ^ 4) := by
  have hd : A ∣ q := ⟨m, hQ⟩
  rw [← Nat.card_Ioc a b]
  simp_rw [pref_sum (Ioc a b) hd hq]
  refine (grid_cauchy hA hQ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [pref, norm_mul, norm_phase, mul_one, Nat.card_Ioc]
  exact weight_var h ha hab hb hq hqa hl hV hbase h1

structure Scale (B a A z R : ℕ) (L : ℝ) : Prop where
  hA : 0 < A
  hz : 0 < z
  hR : 0 < R
  ha : 4 ≤ a
  hphi : A ≤ 3 * A.totient
  hs : smallSupport A z
  hbase : base z ^ 2 ≤ L
  h1 : 1 ≤ L
  hl : Real.log B ≤ L
  hsize : A * (R * V z) ≤ a
  hleft : (A : ℝ) * R * V z * L ^ 4 * (z : ℝ)^2 ≤ B
  hright : (B : ℝ) * V z * L ^ 4 * (z : ℝ)^2 ≤ (A : ℝ)* (R : ℝ)^2

lemma twist_energy {B a b A z R : ℕ} {L C : ℝ} (h : ThetaBound C) (hc : 0 < C)
    (H : Scale B a A z R L) (hab : a < b) (hb : b ≤ B)
    {d : ℕ} {r : ℤ} (hr : r.natAbs.Coprime d) (hd : 0 < d) (hdR : d ≤ R)
    (θ δ : ℝ) (hδ : θ = δ + r / ((A : ℝ) * d)) :
    energy A (Ioc a b) (primeWt - wheelWt z) θ ≤
      (4 + 256 * (b : ℝ)^2 * δ^2) * (((d : ℝ)*V z) * ((8*C+8) * B * L^4)) +
       2 * A * ((b : ℝ) * (3 / ((A : ℝ)*z)))^2 := by
  let q := A*(d*V z)
  let u := r * (V z : ℤ)
  have hv := V_pos z
  have hA := H.hA
  have hq : 0 < q := by unfold q; positivity
  have hqa : q ≤ a := le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdR)) H.hsize
  have hdv : V z ∣ q := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hu : θ = δ + u / (q : ℝ) := by
    rw [hδ]
    simp only [u, q, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    congr 1
    field_simp
  have hl0 : 0 ≤ L := (zero_le_one.trans H.h1)
  have Hp := parts_mean (A := A) (E := ((d*V z : ℕ) : ℝ) * ((8*C+8) * B * L^4))
    hab (by positivity) (twist A q u (primeWt - wheelWt z)) (arcMean A z q u) δ
    (fun _ hx => prefix_energy h H.ha (mem_Ioc.mp hx).1.le
      ((mem_Ioc.mp hx).2.trans hb) hq hqa H.hl hdv H.hbase H.h1 hA rfl u)
    (fun y _ => mean_bound hA H.hz hd H.hphi H.hs hr y)
  unfold energy
  simp_rw [ft_twist _ A q u _ θ δ hu]
  rw [Nat.cast_mul d (V z)] at Hp
  exact Hp

end
end LabelCover

/-
Uniform energy at every additive frequency by rational approximation.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open KcDev.SingularWheel

set_option maxHeartbeats 600000 in
private lemma collect {A d R V L z B b δ K : ℝ} (ha : 0 < A) (hz : 0 < z)
    (hd : 1 ≤ d) (hr : d ≤ R) (hv : 0 < V) (hb : 0 ≤ b) (hB : b ≤ B)
    (hk : 0 < K)
    (he : |δ| ≤ 1 / (A * d * R))
    (hu : A * R * V * L ^ 4 * z^2 ≤ B) (hv' : B * V * L ^ 4 * z^2 ≤ A * R^2) :
    (4 + 256 * b^2 * δ^2) * (d*V * (K * B * L^4)) + 2*A * (b*(3/(A*z)))^2 ≤
       (260*K + 18) * B^2 / (A * z^2) := by
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) (hd.trans hr)
  have hd' : 0 < d := by linarith
  have hB0 := hb.trans hB
  have h1' : 4 * (d*V * (K * B * L^4)) * (A * z^2) ≤ 4*K * B^2 := by
    calc
      _ = 4*K * B * (A * d * V * L^4 * z^2) := by ring
      _ ≤ 4*K * B * (A * R * V * L^4 * z^2) := by gcongr
      _ ≤ 4*K * B * B := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by ring
  have h2 : 256 * b^2 * δ^2 * (d*V * (K * B * L^4)) * (A * z^2) ≤
      256*K * B^2 := by
    have hδ : δ^2 ≤ (1/(A*d*R))^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
    calc
      _ ≤ 256 * B^2 * (1/(A*d*R))^2 * (d*V * (K * B * L^4)) * (A * z^2) := by gcongr
      _ = 256*K * B^2 * ((B * V * L^4 * z^2) / (A * R^2 * d)) := by
        field_simp
      _ ≤ 256*K * B^2 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ (by positivity), one_mul]
        exact hv'.trans (le_mul_of_one_le_right (by positivity) hd)
      _ = _ := mul_one _
  have h3 : 2*A * (b*(3/(A*z)))^2 * (A*z^2) ≤ 18 * B^2 := by
    calc
      _ = 18 * b^2 := by field_simp; ring
      _ ≤ _ := by gcongr
  apply (le_div_iff₀ (by positivity)).mpr
  rw [add_mul, add_mul, add_mul, add_mul]
  linarith only [h1',h2,h3]

private lemma approx {A R : ℕ} (hA : 0 < A) (hR : 0 < R) (θ : ℝ) :
    ∃ r : ℚ, ∃ δ : ℝ, r.den ≤ R ∧
      θ = δ + (r.num : ℝ) / ((A : ℝ)*r.den) ∧ |δ| ≤ 1 / ((A : ℝ)*r.den*R) := by
  obtain ⟨r,he,hR'⟩ := Real.exists_rat_abs_sub_le_and_den_le (A * θ) hR
  have hdr := r.den_pos
  have hap : (0 : ℝ) < A := by positivity
  refine ⟨r, (A * θ - r) / A, hR', ?_, ?_⟩
  · rw [Rat.cast_def]
    field_simp
    ring
  · rw [abs_div, abs_of_pos hap]
    calc
      _ ≤ (1 / (((R : ℝ)+1)*r.den)) / A :=
        div_le_div_of_nonneg_right he hap.le
      _ = 1 / ((A : ℝ) * r.den * (R+1 : ℝ)) := by field_simp
      _ ≤ _ := by gcongr; linarith

def loss (C : ℝ) := 260 * (8*C+8) + 18

theorem energy_bound {B a b A z R : ℕ} {L C : ℝ} (h : ThetaBound C)
    (hc : 0 < C) (H : Scale B a A z R L) (hab : a < b) (hb : b ≤ B)
    (θ : ℝ) :
    energy A (Ioc a b) (primeWt - wheelWt z) θ ≤
      loss C * (B : ℝ)^2 / ((A : ℝ) * (z : ℝ)^2) := by
  obtain ⟨r,δ,hr,he,hδ⟩ := approx H.hA H.hR θ
  refine (twist_energy h hc H hab hb r.reduced r.den_pos hr θ δ he).trans ?_
  exact collect (by exact_mod_cast H.hA) (by exact_mod_cast H.hz)
    (by exact_mod_cast r.den_pos) (by exact_mod_cast hr)
    (by exact_mod_cast V_pos z) (Nat.cast_nonneg _) (by exact_mod_cast hb)
    (by positivity : 0 < 8*C+8) hδ H.hleft H.hright

theorem grid_pair_bound {B a b A z R : ℕ} {L C : ℝ} (h : ThetaBound C)
    (hc : 0 < C) (H : Scale B a A z R L) (hab : a < b) (hb : b ≤ B) :
    pairError A (2*B+1) (Ioc a b) (Ioc a B) primeWt (wheelWt z) ≤
       8 * loss C * (B : ℝ)^3 * L / ((A : ℝ) * (z : ℝ)^2) := by
  have hB : 0 < B := by omega
  let D := loss C * (B : ℝ)^2 / ((A : ℝ)*(z : ℝ)^2)
  have hd : 0 ≤ D := by unfold D loss; positivity
  have hs (i : ℕ) (hi : i ∈ Ioc a b) : i ≤ B := (mem_Ioc.mp hi).2.trans hb
  have hv (j : ℕ) (hj : j ∈ Ioc a B) : j ≤ B := (mem_Ioc.mp hj).2
  have hh := pair_error primeWt (wheelWt z) hd H.hA
    (by omega : 0 < 2*B+1) (fun i hi => by have := hs i hi; omega)
    (fun j hj => by have := hv j hj; omega)
    (fun i hi j hj => by have := hs i hi; have := hv j hj; omega)
    (wheelWt_energy_le hB H.hbase hs) (primeWt_energy_le hB H.hl hv)
    (energy_bound h hc H hab hb) (energy_bound h hc H (hab.trans_le hb) le_rfl)
  refine hh.trans_eq ?_
  unfold D
  ring

end
end LabelCover

/-
A uniform lower bound for the wheel count on removing two and five.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open KcDev.SingularWheel

def strip (z : ℕ) := V z / 10

lemma wheel_eq {z : ℕ} (hz : 5 ≤ z) : V z = 10 * strip z := by
  have h2 := two_dvd_V (by omega : 2 ≤ z)
  have h5 : 5 ∣ V z := (by decide : Nat.Prime 5).dvd_primorial_iff.mpr hz
  have h10 : 10 ∣ V z := by omega
  exact (Nat.mul_div_cancel' h10).symm

lemma strip_pos {z : ℕ} (hz : 5 ≤ z) : 0 < strip z := by
  have := V_pos z
  rw [wheel_eq hz] at this
  omega

lemma strip_cop {z : ℕ} (hz : 5 ≤ z) : Nat.Coprime 10 (strip z) :=
  Nat.coprime_of_squarefree_mul (by rw [← wheel_eq hz]; exact V_squarefree z)

lemma strip_cop_pow {z : ℕ} (hz : 5 ≤ z) (l : ℕ) :
    Nat.Coprime (10 * 2^l) (strip z) := by
  have h := strip_cop hz
  exact Nat.coprime_mul_iff_left.mpr ⟨h, (Nat.Coprime.of_dvd_left (by decide : 2 ∣ 10) h).pow_left l⟩

private lemma singular_product (s : Finset ℕ) (h : ∀ i ∈ s, 2 < i) :
    1 ≤ ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    rw [prod_insert hp]
    apply one_le_mul_of_one_le_of_one_le
    · have h' : (2 : ℝ) < p := by exact_mod_cast h p (mem_insert_self ..)
      exact (one_le_div (by linarith)).mpr (by linarith)
    · exact ih fun i hi => h i (mem_insert_of_mem hi)

lemma sv_lower {z n : ℕ} (hz : 2 ≤ z) (hn : Even n) (hn0 : 0 < n) :
    2 * C2 ≤ SV z n := by
  rw [SV_even_euler hz hn hn0]
  have hh := (one_le_div C2_pos).mp (C2_tail_bound hz).1
  refine le_trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)) ?_
  exact le_mul_of_one_le_right
    (mul_nonneg (by norm_num) (C2_pos.le.trans hh))
    (singular_product _ fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2)

theorem local_count {z n : ℕ} (hz : 5 ≤ z) (hn : Even n) (hn0 : 0 < n) :
    2 * C2 * (strip z : ℝ) ≤ base z ^ 2 * (goldbachCoprimeCount n (strip z) : ℝ) := by
  have h := sv_lower (by omega : 2 ≤ z) hn hn0
  have hv := V_pos z
  have hh : 2 * C2 * (V z : ℝ) ≤
      base z ^ 2 * (goldbachCoprimeCount n (V z) : ℝ) := by
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (V z : ℝ))).trans_eq ?_
    unfold SV base
    ring
  have eq : (goldbachCoprimeCount n (V z) : ℝ) ≤
      10 * (goldbachCoprimeCount n (strip z) : ℝ) := by
    have h10 : goldbachCoprimeCount n 10 ≤ 10 :=
      (goldbachCoprimeCount_le_totient _ _).trans (Nat.totient_le _)
    rw [wheel_eq hz, goldbachCoprimeCount_mul n 10 _ (strip_cop hz)]
    exact_mod_cast Nat.mul_le_mul_right (goldbachCoprimeCount n (strip z)) h10
  have hb := hh.trans (mul_le_mul_of_nonneg_left eq (sq_nonneg _))
  have he : (V z : ℝ) = 10 * (strip z : ℝ) := by exact_mod_cast wheel_eq hz
  rw [he] at hb
  linarith

end
end LabelCover

/-
Counting weighted candidates at each admissible label by the Chinese remainder theorem.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open KcDev.SingularWheel

def sift (s : Finset ℕ) (P n : ℕ) [NeZero P] : Finset ℕ :=
  s.filter fun x => (x : ZMod P) ∈ goldbachUnitSet P n

lemma mem_sift {s : Finset ℕ} {P n x : ℕ} [NeZero P] (hx : x ≤ n) :
    x ∈ sift s P n ↔ x ∈ s ∧ x.Coprime P ∧ (n-x).Coprime P := by
  rw [sift, mem_filter, mem_goldbachUnitSet, ← Nat.cast_sub hx, ZMod.isUnit_iff_coprime,
    ZMod.isUnit_iff_coprime]

lemma sum_sift (s : Finset ℕ) (P n : ℕ) [NeZero P] :
    ∑ r ∈ goldbachUnitSet P n, (fibre s P r.val).card = (sift s P n).card := by
  rw [sift, ← sum_card_fiberwise_eq_card_filter s _ (fun x : ℕ => (x : ZMod P))]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  ext x
  simp only [mem_fibre, mem_filter]
  exact and_congr_right fun _ => ⟨fun h => by
    rw [← ZMod.val_natCast] at h
    rw [← ZMod.natCast_zmod_val r, ← h, ZMod.natCast_zmod_val],
    fun h => by rw [← ZMod.val_natCast, h]⟩

lemma crt_fibre {A P y r : ℕ} (s : Finset ℕ) (hc : A.Coprime P) (hA : 0 < A)
    (hP : 0 < P) (hy : y < A) (hr : r < P) :
    fibre (fibre s A y) P r = fibre s (A*P) (Nat.chineseRemainder hc y r).val := by
  let c := Nat.chineseRemainder hc y r
  have hl : c.val < A * P := Nat.chineseRemainder_lt_mul hc y r hA.ne' hP.ne'
  ext x
  simp only [mem_fibre]
  have hay : x % A = y ↔ x ≡ c.val [MOD A] := by
    rw [Nat.ModEq, show c.val % A = y by exact Eq.trans c.property.1 (Nat.mod_eq_of_lt hy)]
  have hbr : x % P = r ↔ x ≡ c.val [MOD P] := by
    rw [Nat.ModEq, show c.val % P = r by exact Eq.trans c.property.2 (Nat.mod_eq_of_lt hr)]
  rw [and_assoc, hay, hbr, Nat.modEq_and_modEq_iff_modEq_mul hc,
    Nat.ModEq, Nat.mod_eq_of_lt hl]

lemma count_fibre {N q r : ℕ} (hN : 16 ≤ N) (hr : r < q) (hq : 40*q ≤ N) :
    (N : ℝ) / (16 * q) ≤ ((fibre (Ioc (N/4) (N/2)) q r).card : ℝ) := by
  have hqp : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlow := (abs_le.mp (ioc_card_approx (a := N/4) (b := N/2) hr (by omega))).1
  have h : (N : ℝ) ≤ 16 * ((N/2-N/4 : ℕ) : ℝ) - 32*q := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : N + 32*q ≤ 16*(N/2-N/4))
  rw [div_le_iff₀ (by positivity)]
  have he := (div_le_iff₀ hqp).mp (show ((N/2-N/4 : ℕ) : ℝ) / q ≤
      (fibre (Ioc (N/4) (N/2)) q r).card + (2 : ℝ) by linarith)
  linarith

lemma sift_count {N A P y n : ℕ} [NeZero P] (hA : 0 < A) (hy : y < A)
    (hc : A.Coprime P) (hN : 16 ≤ N) (hq : 40*(A*P) ≤ N) :
    (goldbachCoprimeCount n P : ℝ) * ((N : ℝ) / (16 * ((A*P : ℕ) : ℝ))) ≤
      ((sift (fibre (Ioc (N/4) (N/2)) A y) P n).card : ℝ) := by
  have hP := NeZero.pos P
  rw [goldbachCoprimeCount_eq_card, ← sum_sift, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun r _ => ?_
  rw [crt_fibre _ hc hA hP hy (ZMod.val_lt r)]
  exact count_fibre hN (Nat.chineseRemainder_lt_mul hc y r.val hA.ne' hP.ne') hq

lemma weighted_sift {N A z y n : ℕ} [NeZero (strip z)] (hz : 5 ≤ z)
    (hA : 0 < A) (hy : y < A) (hc : A.Coprime (strip z))
    (hN : 16 ≤ N) (hq : 40*(A*strip z) ≤ N) (hn : Even n) (hn0 : 0 < n) :
    C2 * (N : ℝ) / (8 * A) ≤
      ((sift (fibre (Ioc (N/4) (N/2)) A y) (strip z) n).card : ℝ) * base z ^ 2 := by
  have hp := strip_pos hz
  have he := local_count hz hn hn0
  calc
    _ = (2 * C2 * (strip z : ℝ)) * ((N : ℝ) / (16 * ((A * strip z : ℕ) : ℝ))) := by
      rw [Nat.cast_mul]
      field_simp
      ring
    _ ≤ (base z ^ 2 * (goldbachCoprimeCount n (strip z) : ℝ)) *
        ((N : ℝ) / (16 * ((A * strip z : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, mul_comm (base z ^ 2)]
      exact mul_le_mul_of_nonneg_right (sift_count hA hy hc hN hq) (sq_nonneg _)

end
end LabelCover

/-
A missing prime label incurs a definite cost in the quadratic error.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open KcDev.SingularWheel

def left (N : ℕ) := Ioc (N/4) (N/2)
def right (N : ℕ) := Ioc (N/4) (2*N)

def allowed (n y : ℕ) : Prop := y.Coprime 10 ∧ (n-y).Coprime 10

def hit (N A n y : ℕ) : Prop :=
  ∃ p ∈ fibre (left N) A y, p.Prime ∧ (n-p).Prime

def missed (N A n : ℕ) := (range A).filter fun y => allowed n y ∧ ¬ hit N A n y

def atSum (N A y t n : ℕ) :=
  ((fibre (left N) A y) ×ˢ (fibre (right N) A t)).filter fun ij => ij.1 + ij.2 = n

def price (N A z n y t : ℕ) :=
  ‖pairs (fibre (left N) A y) (fibre (right N) A t) primeWt primeWt n -
    pairs (fibre (left N) A y) (fibre (right N) A t) (wheelWt z) (wheelWt z) n‖ ^ 2

lemma price_nonneg (N A z n y t : ℕ) : 0 ≤ price N A z n y t := sq_nonneg _

lemma no_pair {N A n y : ℕ} (t : ℕ) (hm : ¬ hit N A n y) :
    pairs (fibre (left N) A y) (fibre (right N) A t) primeWt primeWt n = 0 := by
  refine sum_eq_zero fun ij hij => ?_
  obtain ⟨hxy,he⟩ := mem_filter.mp hij
  by_contra h
  have h₁ := primeWt_ne (left_ne_zero_of_mul h)
  have h₂ := primeWt_ne (right_ne_zero_of_mul h)
  apply hm
  exact ⟨ij.1, (mem_product.mp hxy).1, h₁, by rw [← he, Nat.add_sub_cancel_left]; exact h₂⟩

def weightPair (z : ℕ) (ij : ℕ × ℕ) := betaV z ij.1 * betaV z ij.2

lemma pair_real (N A z y t n : ℕ) :
    pairs (fibre (left N) A y) (fibre (right N) A t) (wheelWt z) (wheelWt z) n =
      ((∑ ij ∈ atSum N A y t n, weightPair z ij : ℝ) : ℂ) := by
  simp only [pairs, atSum, weightPair, wheelWt, Complex.ofReal_sum, Complex.ofReal_mul]

lemma pair_real_nonneg (z : ℕ) (ij : ℕ × ℕ) : 0 ≤ weightPair z ij :=
  mul_nonneg (betaV_nonneg _ _) (betaV_nonneg _ _)

lemma mod_sub {A y p n : ℕ} (hp : p ≤ n) (hy : y ≤ n) (he : p % A = y) :
    (n-p) % A = (n-y) % A := by
  have hm : p ≡ y [MOD A] := by
    change p % A = y % A
    rw [← he, Nat.mod_mod]
  exact Nat.ModEq.sub_left hp hy hm

lemma pair_witness {N A x n y : ℕ} (hn : N ≤ n) (hn' : n < 2*N) (hy : y ≤ n)
    (hx : x ∈ fibre (left N) A y) :
    (x,n-x) ∈ atSum N A y ((n-y) % A) n := by
  obtain ⟨h1,hm⟩ := mem_fibre.mp hx
  have he := mem_Ioc.mp h1
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_fibre.mpr ⟨mem_Ioc.mpr ?_, ?_⟩⟩, ?_⟩
  · dsimp; omega
  · exact mod_sub (by omega) hy hm
  · dsimp; omega

lemma sift_weight {N A z x n y : ℕ} [NeZero (strip z)] (hz : 5 ≤ z) (hd : 10 ∣ A)
    (hn : N ≤ n) (hy : y ≤ n) (hw : allowed n y)
    (hx : x ∈ sift (fibre (left N) A y) (strip z) n) :
    weightPair z (x,n-x) = base z ^ 2 := by
  obtain ⟨hx',_⟩ := mem_filter.mp hx
  obtain ⟨hi,hm⟩ := mem_fibre.mp hx'
  have hxN := mem_Ioc.mp hi
  have hxn : x ≤ n := by omega
  obtain ⟨_,hc,he⟩ := (mem_sift hxn).mp hx
  have hxc : x.Coprime 10 := by
    rw [← cop_mod hd, hm]
    exact hw.1
  have hnc : (n-x).Coprime 10 := by
    rw [← cop_mod hd, mod_sub hxn hy hm, cop_mod hd]
    exact hw.2
  have hX : x.Coprime (V z) := by rw [wheel_eq hz, Nat.coprime_mul_iff_right]; exact ⟨hxc,hc⟩
  have hY : (n-x).Coprime (V z) := by rw [wheel_eq hz, Nat.coprime_mul_iff_right]; exact ⟨hnc,he⟩
  change betaV z x * betaV z (n-x) = _
  rw [betaV, betaV, ite_eq_left hX, ite_eq_left hY, base, sq]

lemma model_lower {N A z n y : ℕ} (hz : 5 ≤ z) (hA : 0 < A) (hd : 10 ∣ A)
    (hc : A.Coprime (strip z)) (hN : 16 ≤ N) (hq : 40*(A*strip z) ≤ N)
    (hn : Even n) (h₁ : N ≤ n) (h₂ : n < 2*N)
    (hy : y < A) (hy' : y ≤ n) (hw : allowed n y) :
    C2 * (N : ℝ) / (8 * A) ≤ ∑ ij ∈ atSum N A y ((n-y) % A) n, weightPair z ij := by
  let : NeZero (strip z) := ⟨(strip_pos hz).ne'⟩
  let s := sift (fibre (left N) A y) (strip z) n
  let f (x : ℕ) := (x,n-x)
  have hi : Set.InjOn f (s : Set ℕ) := fun _ _ _ _ heq => congrArg Prod.fst heq
  have hs : s.image f ⊆ atSum N A y ((n-y) % A) n := by
    intro ij hij
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hij
    exact pair_witness h₁ h₂ hy' (mem_filter.mp hx).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun ij _ _ => pair_real_nonneg _ ij))
  rw [sum_image hi]
  refine (weighted_sift hz hA hy hc hN hq hn (by omega)).trans_eq ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx => (sift_weight hz hd h₁ hy' hw hx).symm

theorem price_lower {N A z n y : ℕ} (hz : 5 ≤ z) (hA : 0 < A) (hd : 10 ∣ A)
    (hc : A.Coprime (strip z)) (hN : 16 ≤ N) (hq : 40*(A*strip z) ≤ N)
    (hn : Even n) (h₁ : N ≤ n) (h₂ : n < 2*N) (hmiss : y ∈ missed N A n) :
    (C2 * (N : ℝ) / (8 * A))^2 ≤ price N A z n y ((n-y) % A) := by
  obtain ⟨hy,hw,hm⟩ := mem_filter.mp hmiss
  have hyr := mem_range.mp hy
  have hy' : y ≤ n := by
    have h := Nat.le_mul_of_pos_right A (strip_pos hz)
    omega
  have hh := model_lower hz hA hd hc hN hq hn h₁ h₂ hyr hy' hw
  have hpos := C2_pos
  rw [price, no_pair _ hm, zero_sub, norm_neg, pair_real, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  exact pow_le_pow_left₀ (by positivity) hh _

end
end LabelCover

/-
Sum the lower bound for all deficient labels before applying the Fourier bound.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open KcDev.SingularWheel

def band (N : ℕ) := (Ico N (2*N)).filter Even

@[simp] lemma mem_band {n N : ℕ} : n ∈ band N ↔ N ≤ n ∧ n < 2*N ∧ Even n := by
  simp [band, and_assoc]

lemma band_lower {N : ℕ} (hN : 16 ≤ N) : N ≤ 4 * (band N).card := by
  have hs : (range (N/2-1)).card ≤ (band N).card := by
    apply card_le_card_of_injOn (fun x => 2*(N/2+1+x))
    · intro x hx
      have hx' := mem_range.mp hx
      change 2 * (N/2+1+x) ∈ band N
      exact mem_band.mpr ⟨by omega, by omega, even_two_mul _⟩
    · intro x _ y _ he
      dsimp only at he
      omega
  rw [card_range] at hs
  omega

def totalAt (N A z n : ℕ) : ℝ :=
  ∑ y ∈ range A, ∑ t ∈ range A, price N A z n y t

lemma totalAt_nonneg (N A z n : ℕ) : 0 ≤ totalAt N A z n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => price_nonneg ..

lemma totalAt_bound {N A z n : ℕ} (hz : 5 ≤ z) (hA : 0 < A) (hd : 10 ∣ A)
    (hc : A.Coprime (strip z)) (hN : 16 ≤ N) (hq : 40*(A*strip z) ≤ N)
    (hn : n ∈ band N) :
    ((missed N A n).card : ℝ) * (C2 * (N : ℝ) / (8 * A))^2 ≤ totalAt N A z n := by
  obtain ⟨h1,h2,hn⟩ := mem_band.mp hn
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show missed N A n ⊆ range A from filter_subset _ _)
    (fun y _ _ => sum_nonneg (fun _ _ => price_nonneg ..)))
  refine sum_le_sum fun y hy => ?_
  exact (price_lower hz hA hd hc hN hq hn h1 h2 hy).trans
    (single_le_sum (fun t _ => price_nonneg N A z n y t)
      (mem_range.mpr (Nat.mod_lt _ hA)))

lemma sum_cost (N A z T : ℕ) :
    ∑ n ∈ range T, totalAt N A z n =
      pairError A T (left N) (right N) primeWt (wheelWt z) := by
  unfold totalAt
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  rfl

lemma deficient_cost {N A z : ℕ} (hz : 5 ≤ z) (hA : 0 < A) (hd : 10 ∣ A)
    (hc : A.Coprime (strip z)) (hN : 16 ≤ N) (hq : 40*(A*strip z) ≤ N)
    (S : Finset ℕ) (hs : S ⊆ band N) (hm : ∀ n ∈ S, A ≤ 40 * (missed N A n).card) :
    (S.card : ℝ) * ((A : ℝ)/40 * (C2 * (N : ℝ) / (8 * A))^2) ≤
      pairError A (2*(2*N)+1) (left N) (right N) primeWt (wheelWt z) := by
  have hsub : S ⊆ range (2*(2*N)+1) := by
    intro n hn
    have hh := (mem_band.mp (hs hn)).2.1
    exact mem_range.mpr (by omega)
  rw [← sum_cost, ← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => totalAt_nonneg ..))
  refine sum_le_sum fun n hn => le_trans ?_ (totalAt_bound hz hA hd hc hN hq (hs hn))
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_iff₀ (by norm_num), mul_comm]
  exact_mod_cast hm n hn

def penalty (C : ℝ) : ℝ := (655360 * loss C / C2 ^ 2)

private lemma cancel_price {N s A L z U : ℝ} (hN : 0 < N) (hA : 0 < A) (hz : 0 < z)
    (h : s * (A/40 * (C2 * N / (8*A))^2) ≤ 8 * U * (2*N)^3 * L / (A*z^2))
    (hs : 0 ≤ U) (hL : 0 ≤ L) {w : ℝ} (hw : N ≤ 4*w) :
    s ≤ (655360 * U / C2 ^ 2) * L / z^2 * w := by
  have hc := C2_pos
  have h' : s ≤ (163840 * U / C2^2) * L / z^2 * N := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < A/40 * (C2*N/(8*A))^2)
    apply h.trans_eq
    field_simp
    ring
  refine h'.trans ?_
  calc
    _ ≤ (163840 * U / C2^2) * L / z^2 * (4*w) := by gcongr
    _ = _ := by ring

theorem small_bad {N A z R : ℕ} {L C : ℝ} (h : ThetaBound C) (hC : 0 < C)
    (H : Scale (2*N) (N/4) A z R L) (hz : 5 ≤ z) (hN : 16 ≤ N)
    (hd : 10 ∣ A) (hc : A.Coprime (strip z))
    (S : Finset ℕ) (hs : S ⊆ band N) (hm : ∀ n ∈ S, A ≤ 40 * (missed N A n).card) :
    (S.card : ℝ) ≤ penalty C * L / (z : ℝ)^2 * (band N).card := by
  have hsize : 40*(A*strip z) ≤ N := by
    have hh := H.hsize
    have hu : A * V z ≤ A * (R * V z) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ H.hR)
    have hu' := hu.trans hh
    rw [wheel_eq hz, ← mul_assoc, mul_comm A 10, mul_assoc] at hu'
    omega
  have he := (deficient_cost hz H.hA hd hc hN hsize S hs hm).trans
    (grid_pair_bound h hC H (by omega : N/4 < N/2) (by omega))
  rw [Nat.cast_mul, Nat.cast_ofNat] at he
  exact cancel_price (by positivity) (by exact_mod_cast H.hA) (by exact_mod_cast H.hz) he
    (by unfold loss; positivity) (zero_le_one.trans H.h1) (by exact_mod_cast band_lower hN)

end
end LabelCover

/-
Realizing either quadratic residue bit over a fixed label.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

def bit (q l : ℕ) :=
  if ∃ x : ℕ, x < q ∧ (x*x) % q = l % q then (0 : ℕ) else 1

def colour (N M n e : ℕ) :=
  ((((Finset.Icc 5 (N/2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))).filter
    fun p => bit (n-p) 5 = e).image fun p => p/2 % M)

lemma square_mod (q l : ℕ) [NeZero q] :
    (∃ x : ℕ, x < q ∧ (x*x) % q = l % q) ↔ IsSquare (l : ZMod q) := by
  constructor
  · rintro ⟨x,_,he⟩
    refine ⟨x, ?_⟩
    rw [← Nat.cast_mul]
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr he).symm
  · rintro ⟨x,he⟩
    refine ⟨x.val, ZMod.val_lt _, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, he]

lemma square_five (q : ℕ) : IsSquare (q : ZMod 5) ↔
    q % 5 = 0 ∨ q % 5 = 1 ∨ q % 5 = 4 := by
  rw [← square_mod]
  constructor
  · rintro ⟨x,hx,he⟩
    rw [← he]
    interval_cases x <;> norm_num
  · rintro (he | he | he)
    · exact ⟨0,by decide,he.symm⟩
    · exact ⟨1,by decide,he.symm⟩
    · exact ⟨2,by decide,he.symm⟩

lemma bit_five {q : ℕ} (hp : q.Prime) (hq : 5 < q) :
    bit q 5 = if q % 5 = 1 ∨ q % 5 = 4 then 0 else 1 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact q.Prime := ⟨hp⟩
  have h0 : q % 5 ≠ 0 := fun h => by
    have hd : 5 ∣ q := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  have h : (∃ x : ℕ, x < q ∧ (x*x) % q = 5 % q) ↔ q % 5 = 1 ∨ q % 5 = 4 := by
    rw [square_mod, ← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q := q)
       (p := 5) (by decide) (by omega), square_five]
    tauto
  exact if_congr h rfl rfl

private lemma choose_five (n e : ℕ) (he : e ≤ 1) :
    ∃ v : ℕ, v < 5 ∧ v ≠ 0 ∧ n % 5 ≠ v ∧
      (if v = 1 ∨ v = 4 then 0 else 1) = e := by
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · by_cases h : n % 5 = 1
    · exact ⟨4,by decide,by decide,by omega,by decide⟩
    · exact ⟨1,by decide,by decide,h,by decide⟩
  · by_cases h : n % 5 = 2
    · exact ⟨3,by decide,by decide,by omega,by decide⟩
    · exact ⟨2,by decide,by decide,h,by decide⟩

private lemma cop_ten {x : ℕ} (hx : x % 2 = 1) (hy : x % 5 ≠ 0) : x.Coprime 10 := by
  change x.Coprime (2 * 5)
  rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right, Nat.odd_iff, Nat.coprime_comm,
      Nat.prime_five.coprime_iff_not_dvd]
  exact ⟨hx,fun hh => hy (Nat.mod_eq_zero_of_dvd hh)⟩

lemma lab_mod {M y p : ℕ} (hp : p % (10*M) = y) :
    p / 2 % M = y / 2 % M := by
  have hd : 2*M ∣ 10*M := mul_dvd_mul (by decide : 2 ∣ 10) (dvd_refl _)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y,
      ← Nat.mod_mod_of_dvd p hd, hp]

private lemma good_lift {M n r e : ℕ} (hM : 0 < M) (hm : M.Coprime 5)
    (hn : Even n) (hN : 10*M ≤ n) (hr : r < M) (he : e ≤ 1) :
    ∃ y : ℕ, y < 10*M ∧ y/2 % M = r ∧ allowed n y ∧
      (if (n-y) % 5 = 1 ∨ (n-y) % 5 = 4 then 0 else 1) = e := by
  obtain ⟨v,hv,hv',hneq,heq⟩ := choose_five n e he
  have hc : Nat.Coprime (2*M) 5 := Nat.coprime_mul_iff_left.mpr ⟨by decide,hm⟩
  let k := n % 5 + 5 - v
  let y := (Nat.chineseRemainder hc (2*r+1) k).val
  have hy : y < 10*M := by
    have h := Nat.chineseRemainder_lt_mul hc (2*r+1) k (by omega) (by decide)
    unfold y
    omega
  have hyn : y ≤ n := by omega
  have hres : y % (2*M) = 2*r+1 :=
    Eq.trans (Nat.chineseRemainder hc (2*r+1) k).property.1 (Nat.mod_eq_of_lt (by omega))
  have hy5 : y % 5 = k % 5 := (Nat.chineseRemainder hc (2*r+1) k).property.2
  have h2 : y % 2 = 1 := by
    rw [← Nat.mod_mod_of_dvd y (dvd_mul_right 2 M), hres]
    omega
  have hY : (n-y) % 5 = v := by unfold k at hy5; omega
  refine ⟨y,hy,?_,⟨cop_ten h2 ?_,cop_ten ?_ ?_⟩,?_⟩
  · rw [← Nat.mod_mul_right_div_self, hres]
    omega
  · unfold k at hy5
    omega
  · have := Nat.even_iff.mp hn
    omega
  · omega
  · rw [hY]
    exact heq

theorem lift_or_missed {N M n r e : ℕ} (hM : 0 < M) (hm : M.Coprime 5)
    (hN : 32 ≤ N) (hsize : 10*M ≤ N) (hn : n ∈ band N)
    (hr : r < M) (he : e ≤ 1) :
    r ∈ colour N M n e ∨
      r ∈ (missed N (10*M) n).image (fun y => y / 2 % M) := by
  obtain ⟨h1,_,hn⟩ := mem_band.mp hn
  obtain ⟨y,hy,hl,ha,hbit⟩ := good_lift hM hm hn (hsize.trans h1) hr he
  by_cases hh : hit N (10*M) n y
  · left
    obtain ⟨p,hp,hpp,hq⟩ := hh
    obtain ⟨hi,hpmod⟩ := mem_fibre.mp hp
    have hpi := mem_Ioc.mp hi
    have h5 : 5 ∣ 10*M := dvd_mul_of_dvd_left (by decide : 5 ∣ 10) _
    have hqmod := mod_sub (n := n) (by omega) (by omega) hpmod
    have hq5 : (n-p) % 5 = (n-y) % 5 := Nat.ModEq.of_dvd h5 hqmod
    refine mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hpi.2⟩,
        hpp,hq⟩, ?_⟩,(lab_mod hpmod).trans hl⟩
    rw [bit_five hq (by omega), hq5]
    exact hbit
  · right
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr hy,ha,hh⟩,hl⟩

def covered (N M d n : ℕ) : Prop :=
  4 * (colour N M n 0 ∩ colour N M n 1).card + 2 * Nat.choose (2*d) d > 3*M

lemma count_misses {N M n d : ℕ} (hM : 0 < M) (hm : M.Coprime 5)
    (hN : 32 ≤ N) (hsize : 10*M ≤ N) (hn : n ∈ band N)
    (hf : ¬ covered N M d n) :
    10*M ≤ 40 * (missed N (10*M) n).card := by
  let Y := (missed N (10*M) n).image (fun y => y / 2 % M)
  let V := colour N M n 0 ∩ colour N M n 1
  have hsub : range M ⊆ V ∪ Y := by
    intro i hi
    have h {e : ℕ} := lift_or_missed (e := e) hM hm hN hsize hn (mem_range.mp hi)
    rcases h (by decide : 0 ≤ 1) with h0 | h0
    · rcases h (by decide : 1 ≤ 1) with h1 | h1
      · exact mem_union_left _ (mem_inter.mpr ⟨h0,h1⟩)
      · exact mem_union_right _ h1
    · exact mem_union_right _ h0
  have hcard := (card_le_card hsub).trans (card_union_le V Y)
  rw [card_range] at hcard
  have hY : Y.card ≤ (missed N (10*M) n).card := card_image_le
  change ¬ (4 * V.card + 2 * Nat.choose (2*d) d > 3*M) at hf
  omega

end
end LabelCover

/-
Dyadic choices of the sieve and approximation parameters.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open KcDev.SingularWheel Filter

def d (k : ℕ) := (k-2)/3
def cells (k : ℕ) := (2^d k)^2
def block (k : ℕ) := 10 * cells k
def height (k : ℕ) := 2^(2*k/9)
def rad (k : ℕ) := k.sqrt.sqrt
def cutoff (k : ℕ) := (rad k)^3

lemma cells_eq (k : ℕ) : cells k = 2^(2*d k) := by
  rw [cells, mul_comm 2, pow_mul]

lemma cell_pos (k : ℕ) : 0 < cells k := by rw [cells_eq]; positivity
lemma block_pos (k : ℕ) : 0 < block k := Nat.mul_pos (by decide) (cell_pos _)
lemma height_pos (k : ℕ) : 0 < height k := by unfold height; positivity
lemma cell_cop (k : ℕ) : (cells k).Coprime 5 := by
  rw [cells_eq]
  exact (by decide : Nat.Coprime 2 5).pow_left _

lemma block_phi (k : ℕ) : block k ≤ 3 * (block k).totient := by
  let l := 2*d k
  have h : block k = 5 * 2^(l+1) := by
    rw [block, cells_eq, pow_succ]
    unfold l
    ring
  rw [h, Nat.totient_mul ((by decide : Nat.Coprime 5 2).pow_right _),
    Nat.totient_prime Nat.prime_five, Nat.totient_prime_pow Nat.prime_two (by omega),
    Nat.add_sub_cancel, pow_succ]
  omega

lemma block_support (k : ℕ) {z : ℕ} (hz : 5 ≤ z) : smallSupport (block k) z := by
  have h : block k = (2*5) * 2^(2*d k) := by rw [block, cells_eq]
  rw [h]
  have h2 : smallSupport 2 z := by
    intro p hp hd
    rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd]
    omega
  have h5 : smallSupport 5 z := by
    intro p hp hd
    rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hd]
    exact hz
  exact (h2.mul h5).mul (fun p hp hd => h2 p hp (hp.dvd_of_dvd_pow hd))

lemma rad_le (k : ℕ) : rad k ^ 4 ≤ k := by
  have h := Nat.sqrt_le k.sqrt
  have h' := (Nat.mul_le_mul h h).trans (Nat.sqrt_le k)
  simpa only [rad, show ∀ x : ℕ, x^4 = x*x*(x*x) from fun x => by ring] using h'

lemma rad_upper (k : ℕ) : k < (rad k + 1) ^ 4 := by
  have h := Nat.lt_succ_sqrt k.sqrt
  have hh := Nat.lt_succ_sqrt k
  calc
    k < k.sqrt.succ * k.sqrt.succ := hh
    _ ≤ (k.sqrt.sqrt.succ * k.sqrt.sqrt.succ) * (k.sqrt.sqrt.succ * k.sqrt.sqrt.succ) :=
        Nat.mul_le_mul h h
    _ = _ := by simp only [rad, Nat.succ_eq_add_one]; ring

lemma rad_grows : Tendsto rad atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (n*n*(n*n))] with k hk
  rw [rad, Nat.le_sqrt, Nat.le_sqrt]
  exact hk

lemma cutoff_size {k : ℕ} (hk : 64 ≤ rad k) :
    5 ≤ cutoff k ∧ 2 * cutoff k ≤ k/32 ∧ cutoff k ≤ k := by
  have h : rad k ≤ cutoff k := Nat.le_self_pow (by decide : 3 ≠ 0) _
  have e : 64 * cutoff k ≤ k := by
    calc
      _ ≤ rad k * cutoff k := Nat.mul_le_mul_right _ hk
      _ = rad k^4 := by unfold cutoff; ring
      _ ≤ k := rad_le k
  omega

lemma base_bound {k : ℕ} (hk : 64 ≤ rad k) (hc : Real.exp 162 ^ 2 ≤ (rad k : ℝ)) :
    base (cutoff k) ^ 2 ≤ ((k+1 : ℕ) : ℝ) := by
  have hz := (cutoff_size hk).1
  have hbase := wheel_ratio_le (show 2 ≤ cutoff k by omega)
  have hr : (1 : ℝ) ≤ (rad k : ℝ) := by exact_mod_cast (by omega : 1 ≤ rad k)
  have hpow : (((cutoff k : ℝ) ^ (1/20 : ℝ)))^2 ≤ (rad k : ℝ) := by
    rw [cutoff, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_mul_natCast (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le hr
      (by norm_num : (↑(3:ℕ) * (1/20 : ℝ)) * ↑(2:ℕ) ≤ (1 : ℝ))).trans_eq (Real.rpow_one _)
  calc
    _ ≤ (Real.exp 162 * ((cutoff k : ℝ) ^ (1/20 : ℝ)))^2 :=
      pow_le_pow_left₀ (base_pos _).le hbase 2
    _ ≤ (rad k : ℝ) * rad k := by rw [mul_pow]; gcongr
    _ ≤ _ := by
      have hrp : 0 < rad k := by omega
      have he : rad k ^ 2 ≤ rad k^4 := Nat.pow_le_pow_right hrp (by decide)
      rw [sq] at he
      exact_mod_cast (he.trans ((rad_le k).trans (Nat.le_succ _)))

lemma poly_small : ∀ᶠ k : ℕ in atTop, (k+1)^6 ≤ 2^(k/32) := by
  have hm := tendsto_pow_const_div_const_pow_of_one_lt 12 (by norm_num : (1 : ℝ) < 2)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [eventually_ge_atTop (32*t), eventually_ge_atTop (32*64)] with k hk hk'
  have h := ht (k/32) (by omega)
  change ((k/32 : ℕ) : ℝ)^12 / 2^(k/32) < (1 : ℝ) at h
  have he : (k/32)^12 ≤ (2 : ℕ)^(k/32) := by
    rw [div_lt_iff₀ (by positivity), one_mul] at h
    exact_mod_cast h.le
  have hb : k + 1 ≤ (k/32)^2 := by
    have hu : k+1 ≤ (k/32) * 32 + 32 := by omega
    nlinarith [show 64 ≤ k/32 by omega]
  exact (Nat.pow_le_pow_left hb 6).trans (by rw [← pow_mul]; exact he)

lemma size_product {k : ℕ} (hr : 64 ≤ rad k) (hp : (k+1)^6 ≤ 2^(k/32)) :
    V (cutoff k) * (k+1)^4 * cutoff k ^ 2 ≤ 2^(2*(k/32)) := by
  obtain ⟨_, hz, h₁⟩ := cutoff_size hr
  have hv : V (cutoff k) ≤ 2 ^ (k/32) := by
    refine le_trans (primorial_le_four_pow _) ?_
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hz
  have he : (k+1)^4 * cutoff k ^ 2 ≤ 2^(k/32) := by
    refine le_trans ?_ hp
    rw [show 6 = 4+2 by decide, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  rw [mul_assoc, two_mul (k/32), pow_add]
  exact Nat.mul_le_mul hv he

lemma size_upper {k : ℕ} (hk : 256 ≤ k) {u : ℕ} (hu : u ≤ 2^(2*(k/32))) :
    block k * height k * u ≤ 2^k / 4 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4), block, cells_eq, height, d]
  calc
    _ ≤ (2^4 * 2^(2*((k-2)/3))) * 2^(2*k/9) * 2^(2*(k/32)) * 2^2 := by
      have h : (10:ℕ) ≤ 2^4 := by decide
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ h)) hu) (by decide)
    _ ≤ _ := by
      simp only [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

lemma size_lower {k : ℕ} (hk : 256 ≤ k) {u : ℕ} (hu : u ≤ 2^(2*(k/32))) :
    (2*2^k) * u ≤ block k * height k ^ 2 := by
  rw [block, cells_eq, height, d]
  calc
    _ ≤ 2^(k+1) * 2^(2*(k/32)) :=
      Nat.mul_le_mul (by rw [pow_succ, mul_comm]) hu
    _ ≤ 2^(2*((k-2)/3)) * (2^(2*k/9))^2 := by
      rw [← pow_add, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))

lemma log_upper (k : ℕ) :
    Real.log ((2*2^k : ℕ) : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by
  rw [mul_comm, ← pow_succ, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

theorem large_scale : ∀ᶠ k : ℕ in atTop,
    Scale (2*2^k) (2^k/4) (block k) (cutoff k) (height k) ((k+1 : ℕ) : ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp 162 ^ 2)
  filter_upwards [rad_grows.eventually (eventually_ge_atTop 64),
    rad_grows.eventually (eventually_ge_atTop m), poly_small, eventually_ge_atTop 256]
    with k hr hk' hp hk
  have hz := (cutoff_size hr).1
  have hu := size_product hr hp
  have hi := size_upper hk hu
  have hj := size_lower hk hu
  have hN : 16 ≤ 2^k := le_trans (show 16 ≤ 2^4 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨block_pos k, by omega, height_pos k, by omega, block_phi k, block_support k hz,
    base_bound hr (hm.le.trans (by exact_mod_cast hk')), by exact_mod_cast Nat.le_add_left 1 k,
    log_upper _, ?_, ?_, ?_⟩
  · rw [← mul_assoc]
    have hv := V_pos (cutoff k)
    refine le_trans ?_ hi
    apply Nat.mul_le_mul_left
    exact le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (k+1)^4))
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < cutoff k ^ 2))
  · have hh : block k * height k * V (cutoff k) * (k+1)^4 * cutoff k^2 ≤ 2 * 2^k := by
      simpa only [mul_assoc] using hi.trans (by omega : 2^k / 4 ≤ 2 * 2^k)
    exact_mod_cast hh
  · have hh : 2*2^k * V (cutoff k) * (k+1)^4 * cutoff k^2 ≤ block k * height k ^ 2 := by
      simpa only [mul_assoc] using hj
    exact_mod_cast hh

end
end LabelCover

/-
Density one for the residue coverage criterion.
-/

namespace LabelCover
open Finset
open scoped Classical ComplexConjugate
noncomputable section

open KcDev.SingularWheel Filter

lemma density_budget (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      penalty C * ((k+1 : ℕ) : ℝ) / (cutoff k : ℝ)^2 < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (16 * penalty C / ε)
  filter_upwards [rad_grows.eventually (eventually_ge_atTop m),
    rad_grows.eventually (eventually_ge_atTop 1)] with k hk hk'
  have hbig : 16 * penalty C / ε < (rad k : ℝ) :=
    lt_of_lt_of_le hm (by exact_mod_cast hk)
  have hp : 1 ≤ (rad k : ℝ) := by exact_mod_cast hk'
  have hr : 0 < (rad k : ℝ) := by linarith
  have hb : ((k+1 : ℕ) : ℝ) ≤ 16 * (rad k : ℝ)^4 := by
    calc
      _ ≤ (((rad k + 1)^4 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (rad_upper k))
      _ ≤ (2 * (rad k : ℝ))^4 := by
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = _ := by ring
  have hc := C2_pos
  have hpen : 0 ≤ penalty C := by unfold penalty loss; positivity
  have hz : 0 < cutoff k := by unfold cutoff; positivity
  rw [div_lt_iff₀ (by positivity), cutoff, Nat.cast_pow]
  have hlt : 16 * penalty C < (rad k : ℝ) ^ 2 * ε := by
    refine ((div_lt_iff₀ hε).mp hbig).trans_le ?_
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hp (by decide : 2 ≠ 0)) hε.le
  calc
    _ ≤ penalty C * (16 * (rad k : ℝ)^4) := mul_le_mul_of_nonneg_left hb hpen
    _ = 16 * penalty C * (rad k : ℝ)^4 := by ring
    _ < ((rad k : ℝ)^2 * ε) * (rad k : ℝ)^4 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    _ = _ := by ring

def fails (k : ℕ) :=
  (band (2^k)).filter fun n => ¬covered (2^k) (cells k) (d k) n

theorem density_one : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 20 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    ((fails k).card : ℝ) < ε * (band (2^k)).card := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := exists_theta
  obtain ⟨K,hK⟩ := eventually_atTop.mp (large_scale.and
    ((density_budget C ε hC hε).and (rad_grows.eventually (eventually_ge_atTop 64))))
  refine ⟨max K 20, by omega, ?_⟩
  intro k hk
  obtain ⟨H,hbudget,hr⟩ := hK k (by omega)
  have hN : 32 ≤ 2^k := le_trans (by decide : 32 ≤ 2^5)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hz := (cutoff_size hr).1
  have hsize : block k ≤ 2^k := by
    have hb := Nat.le_mul_of_pos_right (block k) (Nat.mul_pos H.hR (V_pos (cutoff k)))
    exact hb.trans (H.hsize.trans (by omega))
  have hd : 10 ∣ block k := dvd_mul_right 10 _
  have hc : (block k).Coprime (strip (cutoff k)) := by
    rw [block, cells_eq]
    exact strip_cop_pow hz _
  have hmn (n : ℕ) (hn : n ∈ fails k) : block k ≤ 40 * (missed (2^k) (block k) n).card :=
    count_misses (cell_pos k) (cell_cop k) hN hsize (mem_filter.mp hn).1 (mem_filter.mp hn).2
  have hN16 : 16 ≤ 2^k := by omega
  have hbp : 0 < ((band (2^k)).card : ℝ) := by
    have := band_lower hN16
    exact_mod_cast (by omega : 0 < (band (2^k)).card)
  exact lt_of_le_of_lt (small_bad h hC H hz hN16 hd hc (fails k) (filter_subset _ _) hmn)
    (mul_lt_mul_of_pos_right hbudget hbp)

end
end LabelCover

theorem Conjectures.TriangleLogSaving.Hx02 : open scoped Classical in
let bit := fun (q l : ℕ) =>
  if ∃ x : ℕ, x < q ∧ (x*x) % q = l % q then (0 : ℕ) else 1
let ps := fun (k n : ℕ) => (Finset.Icc 5 (2^k/2)).filter fun p =>
  Nat.Prime p ∧ Nat.Prime (n-p)
let band := fun k : ℕ => (Finset.Ico (2^k) (2^(k+1))).filter Even
let d := fun k : ℕ => (k-2)/3
let m := fun k : ℕ => 2^(d k)
let M := fun k : ℕ => (m k)^2
let lab := fun (k p : ℕ) => p/2 % (M k)
let good := fun (k n : ℕ) =>
  let Y := fun e : ℕ => ((ps k n).filter fun p => bit (n-p) 5 = e).image (lab k)
  4 * (Y 0 ∩ Y 1).card + 2 * Nat.choose (2*d k) (d k) > 3*M k
∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 20 ≤ K ∧ ∀ k : ℕ, K ≤ k →
  (((band k).filter fun n => ¬ good k n).card : ℝ) < ε * (band k).card := by
  classical
  intro bit ps band d m M lab good ε hε
  obtain ⟨K,hK,h⟩ := LabelCover.density_one ε hε
  refine ⟨K,hK,?_⟩
  intro k hk
  have he : band k = LabelCover.band (2^k) := by
    unfold band LabelCover.band
    rw [pow_succ, mul_comm (2^k)]
  have eq : ((band k).filter fun n => ¬good k n) = LabelCover.fails k := by
    ext n
    rw [he]
    simp only [LabelCover.fails, Finset.mem_filter]
    rfl
  rw [eq, he]
  exact h k hk
