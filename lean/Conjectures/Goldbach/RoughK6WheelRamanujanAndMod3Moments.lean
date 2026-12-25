import Mathlib
import Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity
import Conjectures.Goldbach.SynthRamanujanSumEulerProductSingularSeries

/-!
# K=6 Ramanujan wheel, mod-three moments and entropy

Independent formalization of the supplied statements from
goldbach-grh-circle-toolkit, revision b93f61a8556796f78ecc8457fe823c8c1aab58d0
(Apache-2.0). The wheel uses the verified divisor-phase identity
and Euler product. The moments and coefficient weights use order-three
orthogonality. The entropy criterion takes logs of positive products.
-/


namespace KSix
theorem wheel : (by
  classical
  let cRam (q h : ℕ) : ℂ :=
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Complex.exp (2 * Real.pi * Complex.I * ((a * h : ℕ) : ℂ) / (q : ℂ))
  exact ∀ M h : ℕ, 1 ≤ M → Squarefree M →
      (∑ q ∈ M.divisors, cRam q h / ((Nat.totient q : ℂ) ^ 2)) =
        (M : ℂ) * (∏ p ∈ M.primeFactors, ((p : ℂ) - 2 + if p ∣ h then 1 else 0)) /
          ((Nat.totient M : ℂ) ^ 2)) := by
  classical
  intro cRam M h hM hs
  have he := congrArg Complex.ofReal
    (Conjectures.Goldbach.SynthRamanujanSumEulerProductSingularSeries M h hM hs).1
  push_cast at he
  refine Eq.trans ?_ (he.trans ?_)
  · refine Finset.sum_congr rfl fun q hq => ?_
    congr 1
    have hr := Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity q (h:ℤ)
      (Nat.pos_of_mem_divisors hq)
    simp only [Int.natAbs_natCast, Int.cast_natCast] at hr
    rw [hr]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    push_cast
    ring
  · have hp := Nat.prod_primeFactors_of_squarefree hs
    have hp' : ∏ p ∈ M.primeFactors, (p:ℂ) = M := by rw [← Nat.cast_prod, hp]
    have ht : (M.totient:ℂ) = ∏ p ∈ M.primeFactors, ((p:ℂ)-1) := by
      rw [Nat.totient_eq_div_primeFactors_mul, hp, Nat.div_self hM, one_mul, Nat.cast_prod]
      exact Finset.prod_congr rfl fun p hP => by
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hP).one_lt.le, Nat.cast_one]
    conv_rhs => lhs; lhs; rw [← hp']
    rw [ht, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hP => ?_
    have hx : (p:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hP).ne_one)
    by_cases hh : p ∣ h <;> simp [hh] <;> field_simp <;> ring
end KSix

namespace KSix
open scoped ComplexConjugate

set_option maxHeartbeats 2000000 in
private lemma triad (z : ℂ) (hz : IsPrimitiveRoot z 3) (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 + ‖a + z * b + z ^ 2 * c‖ ^ 2 +
    ‖a + z ^ 2 * b + z * c‖ ^ 2 = 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h3 := hz.pow_eq_one
  have h4 : z ^ 4 = z := by rw [show 4 = 3 + 1 by decide, pow_succ, h3, one_mul]
  have hs : z + z ^ 2 + 1 = 0 := by
    apply (mul_eq_zero.mp (show (z - 1) * (z + z ^ 2 + 1) = 0 by
      linear_combination h3)).resolve_left (sub_ne_zero.mpr (hz.ne_one (by decide)))
  have hc : conj z = z ^ 2 := by
    rw [← Complex.inv_eq_conj (hz.norm'_eq_one (by decide))]
    exact inv_eq_of_mul_eq_one_right (by linear_combination h3)
  have hd : conj (z ^ 2) = z := by rw [← hc, starRingEnd_self_apply]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, ← Complex.conj_mul', map_add, map_mul, hd, hc]
  linear_combination
    2 * (conj b * b + conj c * c) * h3 +
    (conj a * b + conj a * c + conj b * a + conj c * a + conj b * c + conj c * b) * hs +
    (conj b * c + conj c * b) * h4

set_option maxHeartbeats 2000000 in
private lemma fourth (z : ℂ) (hz : IsPrimitiveRoot z 3) (w : ℂ) :
    ‖w + 1‖ ^ 4 + ‖z * w + z ^ 2‖ ^ 4 + ‖z ^ 2 * w + z‖ ^ 4 =
    3 * (1 + 4 * ‖w‖ ^ 2 + (‖w‖ ^ 2) ^ 2) := by
  have h3 := hz.pow_eq_one
  have h4 : z ^ 4 = z := by rw [show 4 = 3 + 1 by decide, pow_succ, h3, one_mul]
  have h := triad z hz (2*w) 1 (w^2)
  rw [show 2*w + 1 + w^2 = (w + 1)^2 by ring,
    show 2*w + z * 1 + z^2 * w^2 = (z*w + z^2)^2 by
      linear_combination -2*w*h3 - h4,
    show 2*w + z^2 * 1 + z * w^2 = (z^2*w + z)^2 by
      linear_combination -2*w*h3 - w^2*h4] at h
  simp only [norm_pow, norm_mul, norm_one, Complex.norm_ofNat] at h
  linear_combination h

set_option maxHeartbeats 2000000 in
private lemma sixth (z : ℂ) (hz : IsPrimitiveRoot z 3) (w : ℂ) :
    ‖w + 1‖ ^ 6 + ‖z * w + z ^ 2‖ ^ 6 + ‖z ^ 2 * w + z‖ ^ 6 =
    3 * (‖1 + w ^ 3‖ ^ 2 + 9 * ‖w‖ ^ 2 + 9 * (‖w‖ ^ 2) ^ 2) := by
  have h3 := hz.pow_eq_one
  have h4 : z ^ 4 = z := by rw [show 4 = 3 + 1 by decide, pow_succ, h3, one_mul]
  have h5 : z ^ 5 = z ^ 2 := by rw [show 5 = 3 + 2 by decide, pow_add, h3, one_mul]
  have h6 : z ^ 6 = 1 := by rw [show 6 = 3 + 3 by decide, pow_add, h3, one_mul]
  have h := triad z hz (1+w^3) (3*w^2) (3*w)
  rw [show 1+w^3 + 3*w^2 + 3*w = (w + 1)^3 by ring,
    show 1+w^3 + z*(3*w^2) + z^2*(3*w) = (z*w + z^2)^3 by
      linear_combination -w^3*h3 - 3*w^2*h4 - 3*w*h5 - h6,
    show 1+w^3 + z^2*(3*w^2) + z*(3*w) = (z^2*w + z)^3 by
      linear_combination -h3 - 3*w*h4 - 3*w^2*h5 - w^3*h6] at h
  simp only [norm_pow, norm_mul, Complex.norm_ofNat] at h
  linear_combination h

private lemma lower (w : ℂ) : (1 - ‖w‖) ^ 2 ≤ ‖1 + w‖ ^ 2 := by
  have h := abs_norm_sub_norm_le (1 : ℂ) (-w)
  rw [norm_one, norm_neg, sub_neg_eq_add] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

set_option maxHeartbeats 2000000 in
theorem moments : (by
  let omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  let D4 (x y : ℂ) : ℝ :=
    ‖x + y‖ ^ 4 + (1 / 4 : ℝ) * ‖omega * x + omega ^ 2 * y‖ ^ 4 +
      (1 / 4 : ℝ) * ‖omega ^ 2 * x + omega * y‖ ^ 4
  let D6 (x y : ℂ) : ℝ :=
    ‖x + y‖ ^ 6 + (1 / 4 : ℝ) * ‖omega * x + omega ^ 2 * y‖ ^ 6 +
      (1 / 4 : ℝ) * ‖omega ^ 2 * x + omega * y‖ ^ 6
  exact
    (∀ x y : ℂ, y ≠ 0 →
      let w : ℂ := x / y
      let R : ℝ := ‖w‖ ^ 2
      let S : ℝ := ‖1 + w‖ ^ 2
      let r : ℝ := ‖w‖
      4 * D4 x y / (3 * ‖y‖ ^ 4) = S ^ 2 + 1 + 4 * R + R ^ 2 ∧
      (1 - r) ^ 4 + 1 + 4 * r ^ 2 + r ^ 4 ≤ 4 * D4 x y / (3 * ‖y‖ ^ 4) ∧
      4 * D6 x y / (3 * ‖y‖ ^ 6) = S ^ 3 + ‖1 + w ^ 3‖ ^ 2 + 9 * R + 9 * R ^ 2 ∧
      (1 - r) ^ 6 + (1 - r ^ 3) ^ 2 + 9 * r ^ 2 + 9 * r ^ 4 ≤ 4 * D6 x y / (3 * ‖y‖ ^ 6))) := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hz : IsPrimitiveRoot z 3 := by
    simpa only [z, Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp 3 (by decide)
  intro _ω _D4 _D6 x y hy
  let w := x / y
  let a := ‖w + 1‖
  let b := ‖z * w + z ^ 2‖
  let c := ‖z ^ 2 * w + z‖
  have hxy : x = w*y := (div_mul_cancel₀ x hy).symm
  have ha : ‖x + y‖ = a * ‖y‖ := by
    unfold a
    rw [hxy, ← norm_mul, show (w+1)*y = w*y+y by ring]
  have hb : ‖z*x + z^2*y‖ = b * ‖y‖ := by
    unfold b
    rw [hxy, ← norm_mul, show (z*w+z^2)*y = z*(w*y)+z^2*y by ring]
  have hc : ‖z^2*x + z*y‖ = c * ‖y‖ := by
    unfold c
    rw [hxy, ← norm_mul, show (z^2*w+z)*y = z^2*(w*y)+z*y by ring]
  have hscale (k : ℕ) :
      4 * (‖x + y‖ ^ k + (1/4:ℝ)*‖z*x + z^2*y‖^k + (1/4:ℝ)*‖z^2*x + z*y‖^k) /
       (3*‖y‖^k) = a^k + (a^k + b^k + c^k)/3 := by
    rw [ha, hb, hc, mul_pow, mul_pow, mul_pow]
    have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    field_simp
    ring
  have h₄ : a^4 + b^4 + c^4 = 3 * (1 + 4 * ‖w‖ ^ 2 + (‖w‖ ^ 2) ^ 2) :=
    fourth z hz w
  have h₆ : a^6 + b^6 + c^6 = 3 * (‖1 + w^3‖^2 + 9*‖w‖^2 + 9*(‖w‖^2)^2) :=
    sixth z hz w
  have hw₄ : (1-‖w‖)^4 ≤ a^4 := by
    have h := pow_le_pow_left₀ (sq_nonneg _) (lower w) 2
    simpa only [← pow_mul, show 2 * 2 = 4 by decide, a, add_comm w 1] using h
  have hw₆ : (1-‖w‖)^6 ≤ a^6 := by
    have h := pow_le_pow_left₀ (sq_nonneg _) (lower w) 3
    simpa only [← pow_mul, show 2 * 3 = 6 by decide, a, add_comm w 1] using h
  have hw₃ := lower (w^3)
  rw [norm_pow] at hw₃
  have ha' : ‖1 + w‖ = a := by rw [add_comm]
  change
    4 * (‖x+y‖^4 + 1/4*‖z*x+z^2*y‖^4 + 1/4*‖z^2*x+z*y‖^4) / (3*‖y‖^4) =
      (‖1+w‖^2)^2+1+4*‖w‖^2+(‖w‖^2)^2 ∧
    (1-‖w‖)^4+1+4*‖w‖^2+‖w‖^4 ≤
      4 * (‖x+y‖^4 + 1/4*‖z*x+z^2*y‖^4 + 1/4*‖z^2*x+z*y‖^4) / (3*‖y‖^4) ∧
    4 * (‖x+y‖^6 + 1/4*‖z*x+z^2*y‖^6 + 1/4*‖z^2*x+z*y‖^6) / (3*‖y‖^6) =
      (‖1+w‖^2)^3+‖1+w^3‖^2+9*‖w‖^2+9*(‖w‖^2)^2 ∧
    (1-‖w‖)^6+(1-‖w‖^3)^2+9*‖w‖^2+9*‖w‖^4 ≤
      4 * (‖x+y‖^6 + 1/4*‖z*x+z^2*y‖^6 + 1/4*‖z^2*x+z*y‖^6) / (3*‖y‖^6)
  rw [hscale 4, hscale 6, h₄, h₆, ha']
  exact ⟨by ring, by linarith only [hw₄], by ring, by linarith only [hw₆, hw₃]⟩

end KSix

namespace KSix

theorem poly :
    (∀ (k N : ℕ) (p : ℕ → ℂ) (x y : ℂ),
      let P : ℂ → ℂ → ℂ := fun u v => ∑ a ∈ Finset.range (k + 1), p a * u ^ a * v ^ (k - a)
      P x y + (1 / 4 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ (-(N : ℤ)) * P ((Complex.exp (2 * Real.pi * Complex.I / 3)) * x) ((Complex.exp (2 * Real.pi * Complex.I / 3)) ^ 2 * y) +
        (1 / 4 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ (-(2 * (N : ℤ))) * P ((Complex.exp (2 * Real.pi * Complex.I / 3)) ^ 2 * x) ((Complex.exp (2 * Real.pi * Complex.I / 3)) * y) =
        (3 / 4 : ℂ) * ∑ a ∈ Finset.range (k + 1),
          (1 + if ((2 * (a : ℤ) - (k : ℤ)) ≡ (N : ℤ) [ZMOD 3]) then (1 : ℂ) else 0) *
            p a * x ^ a * y ^ (k - a)) := by
  intro k N p x y
  let ω := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hw : IsPrimitiveRoot ω 3 := by
    simpa [ω] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have hn : ω ≠ 0 := Complex.exp_ne_zero _
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hak : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  let d := 2 * (a : ℤ) - k - N
  have he (b : ℤ) (t : ℕ) : ω ^ (b + 3 * (t : ℤ)) = ω ^ b := by
    rw [zpow_add₀ hn, zpow_mul]
    have hc : ω ^ (3 : ℤ) = 1 := by simpa using hw.zpow_eq_one
    rw [hc, one_zpow, mul_one]
  have h1 : ω ^ (-(N : ℤ)) * ω ^ a * (ω ^ 2) ^ (k - a) = ω ^ d := by
    rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hn, ← zpow_add₀ hn]
    rw [show -(N : ℤ) + a + ↑(2 * (k - a)) = d + 3 * ↑(k - a) by dsimp [d]; omega, he]
  have h2 : ω ^ (-(2 * (N : ℤ))) * (ω ^ 2) ^ a * ω ^ (k - a) = (ω ^ d) ^ 2 := by
    rw [← pow_mul, ← zpow_natCast ω (2*a), ← zpow_natCast ω (k-a),
      ← zpow_add₀ hn, ← zpow_add₀ hn]
    rw [show -(2 * (N : ℤ)) + ↑(2 * a) + ↑(k - a) = d * 2 + 3 * ↑(k - a)
      by dsimp [d]; omega, he, zpow_mul, show (2 : ℤ) = ↑(2 : ℕ) by rfl, zpow_natCast]
  have hz : ω ^ d = 1 ↔ 2 * (a : ℤ) - k ≡ (N : ℤ) [ZMOD 3] := by
    rw [hw.zpow_eq_one_iff_dvd, Int.modEq_iff_dvd, ← dvd_neg]
    dsimp [d]
    norm_num
  have hcoeff : 1 + (1/4:ℂ) * ω ^ d + 1/4 * (ω ^ d) ^ 2 =
      (3/4:ℂ) * (1 + if 2 * (a:ℤ) - k ≡ (N:ℤ) [ZMOD 3] then (1:ℂ) else 0) := by
    split_ifs with h
    · rw [hz.mpr h]
      norm_num
    · have ht : (ω ^ d) ^ 3 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, hw.zpow_eq_one_iff_dvd]
        exact dvd_mul_left _ _
      have hu := sub_ne_zero.mpr (mt hz.mp h)
      have hv : (ω ^ d)^2 + ω ^ d + 1 = 0 := by
        apply (mul_eq_zero.mp (show (ω ^ d - 1) * ((ω ^ d)^2 + ω ^ d + 1) = 0 by
          linear_combination ht)).resolve_left hu
      linear_combination hv / 4
  rw [mul_pow, mul_pow, mul_pow, mul_pow]
  calc
    _ = (1 + (1/4:ℂ) * (ω ^ (-(N : ℤ)) * ω ^ a * (ω ^ 2) ^ (k - a)) +
        1/4 * (ω ^ (-(2 * (N : ℤ))) * (ω ^ 2) ^ a * ω ^ (k - a))) *
          p a * x ^ a * y ^ (k - a) := by dsimp [ω]; ring
    _ = _ := by rw [h1, h2, hcoeff]; ring

end KSix

namespace KSix

theorem entropy :
    (∀ {S : Type} [Fintype S] (f : S → S → ℕ),
      let r : S → ℕ := fun s => ∑ d : S, f s d
      let E : ℕ := ∑ s : S, r s
      0 < E →
      let h : ℝ :=
        (1 / (E : ℝ)) * ∑ s : S, ∑ d : S, (f s d : ℝ) * Real.log ((r s : ℝ) / (f s d : ℝ))
      (((2 ^ E * ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : S × S => 0 < f p.1 p.2),
          (f p.1 p.2) ^ (f p.1 p.2)) <
        ∏ s ∈ Finset.univ.filter (fun s : S => 0 < r s), (r s) ^ (r s)) ↔
      Real.log 2 < h)) := by
  classical
  intro S _ f r E hE h
  have hprod {α : Type} (t : Finset α) (g : α → ℕ) :
      0 < (↑(∏ i ∈ t.filter (fun i => 0 < g i), g i ^ g i) : ℝ) ∧
      Real.log (↑(∏ i ∈ t.filter (fun i => 0 < g i), g i ^ g i) : ℝ) =
        ∑ i ∈ t, (g i : ℝ) * Real.log (g i : ℝ) := by
    have hp (i : α) (hi : i ∈ t.filter (fun i => 0 < g i)) :
        0 < (g i : ℝ) ^ g i := by
      have hgi := (Finset.mem_filter.mp hi).2
      positivity
    simp only [Nat.cast_prod, Nat.cast_pow]
    refine ⟨Finset.prod_pos hp, ?_⟩
    rw [Real.log_prod (fun i hi => (hp i hi).ne')]
    simp only [Real.log_pow]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    have hgi : g i = 0 := Nat.eq_zero_of_not_pos fun hpos =>
      hnot (Finset.mem_filter.mpr ⟨hi,hpos⟩)
    simp [hgi]
  have hR := hprod Finset.univ r
  have hF := hprod (Finset.univ ×ˢ Finset.univ) (fun p : S × S => f p.1 p.2)
  have hE' : 0 < (E : ℝ) := by exact_mod_cast hE
  have hs (s : S) :
      (∑ d : S, (f s d : ℝ) * Real.log ((r s : ℝ) / (f s d : ℝ))) =
        (r s : ℝ) * Real.log (r s : ℝ) -
          ∑ d : S, (f s d : ℝ) * Real.log (f s d : ℝ) := by
    have hr : (r s : ℝ) = ∑ d : S, (f s d : ℝ) := by simp [r]
    rw [hr, Finset.sum_mul, ← Finset.sum_sub_distrib, ← hr]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : f s d = 0
    · simp [hd]
    have hr' : 0 < r s := (Nat.pos_of_ne_zero hd).trans_le
      (Finset.single_le_sum (f := f s) (fun i _ => Nat.zero_le _) (Finset.mem_univ d))
    rw [Real.log_div (by positivity) (by positivity), mul_sub]
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.log_lt_log_iff (mul_pos (by positivity) hF.1) hR.1,
      Real.log_mul (by positivity) hF.1.ne', Real.log_pow, hF.2, hR.2, Finset.sum_product]
  dsimp only [h]
  simp only [hs, Finset.sum_sub_distrib]
  rw [one_div, lt_inv_mul_iff₀ hE', lt_sub_iff_add_lt]

end KSix

theorem Conjectures.Goldbach.RoughK6WheelRamanujanAndMod3Moments : (by
  classical
  let cRam (q h : ℕ) : ℂ :=
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Complex.exp (2 * Real.pi * Complex.I * ((a * h : ℕ) : ℂ) / (q : ℂ))
  let omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  let D4 (x y : ℂ) : ℝ :=
    ‖x + y‖ ^ 4 + (1 / 4 : ℝ) * ‖omega * x + omega ^ 2 * y‖ ^ 4 +
      (1 / 4 : ℝ) * ‖omega ^ 2 * x + omega * y‖ ^ 4
  let D6 (x y : ℂ) : ℝ :=
    ‖x + y‖ ^ 6 + (1 / 4 : ℝ) * ‖omega * x + omega ^ 2 * y‖ ^ 6 +
      (1 / 4 : ℝ) * ‖omega ^ 2 * x + omega * y‖ ^ 6
  exact
    (∀ M h : ℕ, 1 ≤ M → Squarefree M →
      (∑ q ∈ M.divisors, cRam q h / ((Nat.totient q : ℂ) ^ 2)) =
        (M : ℂ) * (∏ p ∈ M.primeFactors, ((p : ℂ) - 2 + if p ∣ h then 1 else 0)) /
          ((Nat.totient M : ℂ) ^ 2)) ∧
    (∀ x y : ℂ, y ≠ 0 →
      let w : ℂ := x / y
      let R : ℝ := ‖w‖ ^ 2
      let S : ℝ := ‖1 + w‖ ^ 2
      let r : ℝ := ‖w‖
      4 * D4 x y / (3 * ‖y‖ ^ 4) = S ^ 2 + 1 + 4 * R + R ^ 2 ∧
      (1 - r) ^ 4 + 1 + 4 * r ^ 2 + r ^ 4 ≤ 4 * D4 x y / (3 * ‖y‖ ^ 4) ∧
      4 * D6 x y / (3 * ‖y‖ ^ 6) = S ^ 3 + ‖1 + w ^ 3‖ ^ 2 + 9 * R + 9 * R ^ 2 ∧
      (1 - r) ^ 6 + (1 - r ^ 3) ^ 2 + 9 * r ^ 2 + 9 * r ^ 4 ≤ 4 * D6 x y / (3 * ‖y‖ ^ 6)) ∧
    (∀ (k N : ℕ) (p : ℕ → ℂ) (x y : ℂ),
      let P : ℂ → ℂ → ℂ := fun u v => ∑ a ∈ Finset.range (k + 1), p a * u ^ a * v ^ (k - a)
      P x y + (1 / 4 : ℂ) * omega ^ (-(N : ℤ)) * P (omega * x) (omega ^ 2 * y) +
        (1 / 4 : ℂ) * omega ^ (-(2 * (N : ℤ))) * P (omega ^ 2 * x) (omega * y) =
        (3 / 4 : ℂ) * ∑ a ∈ Finset.range (k + 1),
          (1 + if ((2 * (a : ℤ) - (k : ℤ)) ≡ (N : ℤ) [ZMOD 3]) then (1 : ℂ) else 0) *
            p a * x ^ a * y ^ (k - a)) ∧
    (∀ {S : Type} [Fintype S] (f : S → S → ℕ),
      let r : S → ℕ := fun s => ∑ d : S, f s d
      let E : ℕ := ∑ s : S, r s
      0 < E →
      let h : ℝ :=
        (1 / (E : ℝ)) * ∑ s : S, ∑ d : S, (f s d : ℝ) * Real.log ((r s : ℝ) / (f s d : ℝ))
      (((2 ^ E * ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : S × S => 0 < f p.1 p.2),
          (f p.1 p.2) ^ (f p.1 p.2)) <
        ∏ s ∈ Finset.univ.filter (fun s : S => 0 < r s), (r s) ^ (r s)) ↔
      Real.log 2 < h))) := by
  exact ⟨KSix.wheel, KSix.moments, KSix.poly, KSix.entropy⟩
