import Mathlib

/-!
# Lattice boxes and exponential matrices

Statements supplied from the Poisson–Dirichlet project (openai/math,
Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2).
Dirichlet approximation bounds the two coordinates. A geometric sum
bounds the Gram matrix, then the two tensor coordinates separate.
-/

namespace KZero
theorem box :
    ((∀ r z1 z2 w1 w2 : ℝ, z1 + r * z2 ≠ 0 → w1 + r * w2 ≠ 0 →
        w2 / (w1 + r * w2) - z2 / (z1 + r * z2) =
          (z1 * w2 - z2 * w1) / ((z1 + r * z2) * (w1 + r * w2))) ∧
      (∀ (z1 z2 w1 w2 h j : ℤ) (D : ℕ), 1 ≤ D → Squarefree D → z1 * w2 - z2 * w1 = 1 →
        ((∀ p : ℕ, Nat.Prime p → p ∣ D →
            (p : ℤ) ∣ (z1 * (h * z2 + j * w2) - z2 * (h * z1 + j * w1))) ↔ ((D : ℤ) ∣ j)))) ∧
    ((∀ Y α : ℝ, 1 ≤ Y →
        ∃ (l : ℕ) (h : ℤ), 1 ≤ l ∧ (l : ℝ) ≤ Real.sqrt Y ∧
          |(h : ℝ) + (l : ℝ) * α| ≤ 1 / ((Nat.floor (Real.sqrt Y) : ℝ) + 1) ∧
          ((h : ℝ) + (l : ℝ) * α) ^ 2 + ((l : ℝ) / Y) ^ 2 ≤ 2 / Y) ∧
      (∀ Y lam : ℝ, 1 ≤ Y → Y ^ (-(4 : ℝ) / 5) ≤ lam → lam ≤ Real.sqrt 2 * Y ^ (-(1 : ℝ) / 2) →
        Y ^ ((1 : ℝ) / 2) / Real.sqrt 2 ≤ 1 / lam ∧
        1 / lam ≤ Y ^ ((4 : ℝ) / 5) ∧
        Y ^ ((1 : ℝ) / 5) ≤ Y * lam ∧
        Y * lam ≤ Real.sqrt 2 * Y ^ ((1 : ℝ) / 2) ∧
        (1 / lam) * (Y * lam) = Y)) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro r z₁ z₂ w₁ w₂ hz hw
    rw [div_sub_div _ _ hw hz]
    congr 1 <;> ring
  · intro z₁ z₂ w₁ w₂ h j D _ hs he
    have e : z₁ * (h * z₂ + j * w₂) - z₂ * (h * z₁ + j * w₁) = j := by
      linear_combination j * he
    rw [e]
    refine ⟨fun k => ?_, fun hd p _ hpd => dvd_trans (Int.natCast_dvd_natCast.mpr hpd) hd⟩
    rw [Int.natCast_dvd]
    by_cases hz : j.natAbs = 0
    · rw [hz]; exact dvd_zero _
    rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hz]
    intro p hp
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h1,Int.natCast_dvd.mp (k p h1 h2),hz⟩
  · intro Y α hY
    have h : 0 < Y := by linarith
    have h' : 0 < Real.sqrt Y := Real.sqrt_pos.mpr h
    obtain ⟨l,hl,hn,he⟩ := Real.exists_nat_abs_mul_sub_round_le α
      (Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hY))
    have hb : (l : ℝ) ≤ Real.sqrt Y :=
      (Nat.cast_le.mpr hn).trans (Nat.floor_le h'.le)
    have he' : |((-round ((l : ℝ) * α) : ℤ) : ℝ) + (l : ℝ) * α| ≤
        1 / (↑⌊Real.sqrt Y⌋₊ + 1) := by simpa only [Int.cast_neg,add_comm,← sub_eq_add_neg] using he
    refine ⟨l,-round ((l : ℝ) * α),hl,hb,he',?_⟩
    have eq : (1 / Real.sqrt Y) ^ 2 = 1 / Y := by
      rw [div_pow,one_pow,Real.sq_sqrt h.le]
    have e1 := pow_le_pow_left₀ (abs_nonneg _)
      (he'.trans (one_div_le_one_div_of_le h' (Nat.lt_floor_add_one (Real.sqrt Y)).le)) 2
    rw [sq_abs,eq] at e1
    have e2 := pow_le_pow_left₀ (by positivity : 0 ≤ (l : ℝ) / Y)
      (div_le_div_of_nonneg_right hb h.le) 2
    rw [Real.sqrt_div_self',eq] at e2
    exact (add_le_add e1 e2).trans_eq (by ring)
  · intro Y L hY hl hu
    have hy : 0 < Y := by linarith
    have hl' : 0 < L := lt_of_lt_of_le (by positivity) hl
    have hn (a b : ℝ) : Y ^ (-a / b) = 1 / Y ^ (a / b) := by
      rw [neg_div,Real.rpow_neg hy.le,one_div]
    rw [hn] at hl hu
    have hp (a : ℝ) : Y * (1 / Y ^ a) = Y ^ (1 - a) := by
      rw [Real.rpow_sub hy,Real.rpow_one,mul_one_div]
    refine ⟨?_,?_,?_,?_,?_⟩
    · refine le_trans ?_ (one_div_le_one_div_of_le hl' hu)
      apply le_of_eq
      field_simp
    · simpa only [one_div_one_div] using
        one_div_le_one_div_of_le (by positivity) hl
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hy.le)
      rw [hp,show (1:ℝ)-4/5 = 1/5 by norm_num]
    · refine le_trans (mul_le_mul_of_nonneg_left hu hy.le) ?_
      rw [mul_left_comm, hp, show (1:ℝ)-1/2=1/2 by norm_num]
    · field_simp
end KZero

namespace KZero

open Finset
noncomputable section

/- Geometric series, phase identities and the finite Schur estimate adapted from
   goldbach-proofs, Conjectures.Goldbach.BdgBourgain2017MinorArcWeylSumKTimesKMinus1
   (Apache-2.0). The signed finite indices and the row majorant below are specialized here. -/

private def phase (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

private lemma phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  rw [phase, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

private lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  unfold phase
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem phase_integer (z : ℤ) : phase (z : ℝ) = 1 := by
  rw [phase]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I z using 1
  congr 1
  ring

private theorem phase_nat_mul (n : ℕ) (t : ℝ) : phase ((n : ℝ) * t) = phase t ^ n := by
  rw [phase, phase, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private theorem chord (t : ℝ) :
    4 * |t - round t| ≤ ‖phase t - 1‖ := by
  let u := t - (round t : ℝ)
  have htu : phase t = phase u := by
    rw [show t = u + (round t : ℤ) by dsimp [u]; ring, phase_add, phase_integer, mul_one]
  rw [htu]
  have h : phase u = Complex.exp (Complex.I * ↑(2 * Real.pi * u)) := by
    rw [phase]
    push_cast
    congr 1
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * u / 2 = Real.pi * u by ring]
  have hu : |u| ≤ 1 / 2 := abs_sub_round t
  have hb : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ)),
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos] : |Real.pi * u| ≤ Real.pi),
    abs_mul, abs_of_pos Real.pi_pos]
  have hl := Real.mul_le_sin (show 0 ≤ Real.pi * |u| by positivity)
    (by simpa [abs_mul, abs_of_pos Real.pi_pos] using hb)
  have hcoef : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
    field_simp
  rw [hcoef] at hl
  change 4 * |u| ≤ 2 * Real.sin (Real.pi * |u|)
  linarith

private theorem geom_range (N : ℕ) {t : ℝ} (ht : 0 < |t - round t|) :
    ‖∑ n ∈ Finset.range N, phase ((n : ℝ) * t)‖ ≤ (2 * |t - round t|)⁻¹ := by
  have hc := chord t
  have hn : phase t ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hc
    linarith
  simp_rw [phase_nat_mul]
  rw [geom_sum_eq hn, norm_div]
  apply (div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)).trans
  rw [norm_pow, norm_phase, one_pow, norm_one]
  calc (1 + 1) / ‖phase t - 1‖ ≤ 2 / (4 * |t - round t|) := by
        norm_num
        gcongr
    _ = _ := by field_simp; norm_num

private theorem phase_star (x : ℝ) : star (phase x) = phase (-x) := by
  rw [Complex.star_def, phase, phase, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private theorem norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

-- A finite Schur bound and Cauchy–Schwarz for the coefficient vectors.
private theorem sample_matrix {ι κ : Type*} [Fintype ι]
    (D : Finset κ) (A : ι → κ → ℂ) (a : κ → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hrow : ∀ u, (∑ v, ‖∑ m ∈ D, A u m * star (A v m)‖) ≤ R) :
    (∑ u, ‖∑ m ∈ D, a m * A u m‖ ^ 2) ≤ (∑ m ∈ D, ‖a m‖ ^ 2) * R := by
  let B (u : ι) := ∑ m ∈ D, a m * A u m
  let T (m : κ) := ∑ u, star (B u) * A u m
  let K (u v : ι) := ∑ m ∈ D, A u m * star (A v m)
  let E := ∑ u, ‖B u‖ ^ 2
  have hE : 0 ≤ E := by positivity
  have hEs : E = ‖(E : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hE]
  have hK (u v : ι) : ‖K u v‖ = ‖K v u‖ := by
    have h : star (K u v) = K v u := by
      simp [K, star_sum, star_mul]
    rw [← h, norm_star]
  have hpair : (E : ℂ) = ∑ m ∈ D, a m * T m := by
    simp only [E, T, B, Complex.ofReal_sum, norm_sq, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hdual : (∑ m ∈ D, ‖T m‖ ^ 2) ≤ E * R := by
    have hexpand : ((∑ m ∈ D, ‖T m‖ ^ 2 : ℝ) : ℂ) =
        ∑ u, ∑ v, (star (B u) * B v) * K u v := by
      simp only [T, K, Complex.ofReal_sum, norm_sq, star_sum, star_mul, star_star, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun m _ => by ring
    let G (u v : ι) := ‖B u‖ ^ 2 * ‖K u v‖
    have hsym : (∑ u, ∑ v, ‖B v‖ ^ 2 * ‖K u v‖) = ∑ u, ∑ v, G u v := by
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp only [G, hK u v]
    calc
      (∑ m ∈ D, ‖T m‖ ^ 2) =
          ‖∑ u, ∑ v, (star (B u) * B v) * K u v‖ := by
            rw [← hexpand, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∑ u, ∑ v, (G u v + ‖B v‖ ^ 2 * ‖K u v‖) / 2 := by
        apply (norm_sum_le _ _).trans
        refine sum_le_sum fun u _ => (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
        simp only [norm_mul, norm_star, G, ← add_mul]
        rw [mul_comm (_ + _) ‖K u v‖, mul_div_assoc, mul_comm ‖K u v‖]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        nlinarith only [sq_nonneg (‖B u‖ - ‖B v‖)]
      _ = ∑ u, ∑ v, G u v := by simp only [← sum_div, sum_add_distrib, hsym]; ring
      _ ≤ E * R := by
        simp only [G, ← mul_sum, E, sum_mul]
        exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hrow u) (by positivity)
  have hpair_bound : E ≤ ∑ m ∈ D, ‖a m‖ * ‖T m‖ := by
    rw [hEs, hpair]
    exact (norm_sum_le _ _).trans (sum_le_sum fun m _ => (norm_mul _ _).le)
  have hc := (pow_le_pow_left₀ hE hpair_bound 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq D (fun m => ‖a m‖) (fun m => ‖T m‖))
  have h := hc.trans (mul_le_mul_of_nonneg_left hdual (by positivity))
  change E ≤ (∑ m ∈ D, ‖a m‖ ^ 2) * R
  by_cases hzero : E = 0
  · rw [hzero]
    positivity
  apply le_of_mul_le_mul_right (a := E) _ (lt_of_le_of_ne hE (Ne.symm hzero))
  calc
    E * E = E ^ 2 := (pow_two _).symm
    _ ≤ (∑ m ∈ D, ‖a m‖ ^ 2) * (E * R) := h
    _ = (∑ m ∈ D, ‖a m‖ ^ 2) * R * E := by ring

private lemma finite_geom (t : ℝ) (B : ℕ) :
    ‖∑ k : Fin (2 * B + 1), phase (((k.val : ℝ) - B) * t)‖ ≤
      if |t - (round t : ℝ)| = 0 then (2 * (B : ℝ) + 1)
      else min (2 * (B : ℝ) + 1) (1 / (2 * |t - (round t : ℝ)|)) := by
  have hc : ‖∑ k : Fin (2 * B + 1), phase (((k.val : ℝ) - B) * t)‖ ≤
      2 * (B : ℝ) + 1 := by
    apply (norm_sum_le _ _).trans_eq
    simp [norm_phase]
  split
  · exact hc
  · rename_i h
    refine le_min hc ?_
    rw [Fin.sum_univ_eq_sum_range (fun k => phase (((k : ℝ) - B) * t))]
    simp_rw [sub_mul, sub_eq_add_neg, phase_add, ← sum_mul, norm_mul, norm_phase, mul_one]
    rw [one_div]
    exact geom_range _ (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h))

theorem norm (ϑ : ℝ) (A B : ℕ) :
      let distZ : ℝ → ℝ := fun x => |x - (round x : ℝ)|
      let T : Fin (2 * A + 1) → Fin (2 * B + 1) → ℂ := fun h k =>
        Complex.exp (2 * Real.pi * Complex.I * (ϑ : ℂ) *
          (((h.val : ℤ) - (A : ℤ) : ℤ) : ℂ) * (((k.val : ℤ) - (B : ℤ) : ℤ) : ℂ))
      let S : ℝ := ∑ m ∈ Finset.Icc (-(2 * (A : ℤ))) (2 * (A : ℤ)),
        if distZ ((m : ℝ) * ϑ) = 0 then (2 * (B : ℝ) + 1)
        else min (2 * (B : ℝ) + 1) (1 / (2 * distZ ((m : ℝ) * ϑ)))
      (∀ v : Fin (2 * B + 1) → ℂ,
        (∑ h : Fin (2 * A + 1), ‖∑ k : Fin (2 * B + 1), T h k * v k‖ ^ 2) ≤
          S * (∑ k : Fin (2 * B + 1), ‖v k‖ ^ 2)) := by
  intro distZ T S v
  let M := Icc (-(2 * (A : ℤ))) (2 * (A : ℤ))
  let F (m : ℤ) := if distZ ((m : ℝ) * ϑ) = 0 then (2 * (B : ℝ) + 1)
        else min (2 * (B : ℝ) + 1) (1 / (2 * distZ ((m : ℝ) * ϑ)))
  have hf (m : ℤ) : 0 ≤ F m := by unfold F distZ; split <;> positivity
  have hs : 0 ≤ S := sum_nonneg fun m _ => hf m
  have ht (h : Fin (2 * A + 1)) (k : Fin (2 * B + 1)) :
      T h k = phase (((k.val : ℝ) - B) * ((h.val : ℝ) - A) * ϑ) := by
    unfold T phase
    push_cast
    congr 1
    ring
  have hr (h : Fin (2 * A + 1)) :
      (∑ j, ‖∑ k, T h k * star (T j k)‖) ≤ S := by
    let d (j : Fin (2 * A + 1)) := (h.val : ℤ) - (j.val : ℤ)
    have hw (j : Fin (2 * A + 1)) (k : Fin (2 * B + 1)) :
        T h k * star (T j k) = phase (((k.val : ℝ) - B) * ((d j : ℝ) * ϑ)) := by
      rw [ht, ht, phase_star, ← phase_add]
      unfold d
      push_cast
      congr 1
      ring
    have hd : (univ.image d) ⊆ M := by
      intro m hm
      obtain ⟨j, _, rfl⟩ := mem_image.mp hm
      have hh := h.isLt
      have hj := j.isLt
      unfold M d
      rw [mem_Icc]
      omega
    have hi : Set.InjOn d (↑(univ : Finset (Fin (2 * A + 1)))) := by
      intro j _ l _ e
      unfold d at e
      apply Fin.ext
      omega
    calc
      _ ≤ ∑ j : Fin (2 * A + 1), F (d j) := by
        refine sum_le_sum fun j _ => ?_
        simp_rw [hw]
        exact finite_geom ((d j : ℝ) * ϑ) B
      _ = ∑ m ∈ univ.image d, F m := (sum_image hi).symm
      _ ≤ S := sum_le_sum_of_subset_of_nonneg hd (fun m _ _ => hf m)
  have h := sample_matrix univ T v hs hr
  simpa only [mul_comm] using h

end
end KZero

namespace KZero
open Finset

private lemma separate (ϑ : ℝ) (c : ℤ) (d : ℕ) (hd : 1 ≤ d)
    (hc : Nat.Coprime c.natAbs d) (h : |ϑ - (c : ℝ) / (d : ℝ)| ≤ 1 / (d : ℝ) ^ 2)
    (u z : ℤ) (hu : 2*u.natAbs ≤ d)
    (hz : |2 * (d : ℝ) * ((u:ℝ)*ϑ - z)| < 1) : u = 0 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hu' : |(u : ℝ)| ≤ (d:ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hu
  have hv : |(d:ℝ)*(u*ϑ-z)| < 1/2 := by
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hz
    linarith
  have he : |(u:ℝ)*(ϑ-c/d)*d| ≤ 1/2 := by
    rw [abs_mul, abs_mul, abs_of_pos hd']
    calc
      _ ≤ ((d:ℝ)/2) * (1 / (d:ℝ)^2) * d := by gcongr
      _ = _ := by field_simp
  have small : |(c:ℝ)*u - d*z| < 1 := by
    rw [show (c:ℝ)*u - d*z = (d:ℝ)*(u*ϑ-z) - u*(ϑ-c/d)*d by field_simp; ring]
    exact (abs_sub _ _).trans_lt (by linarith)
  have hz0 : |c*u - (d:ℤ)*z| < 1 := by exact_mod_cast small
  have heq : c*u = (d:ℤ)*z := by
    have := abs_lt.mp hz0
    omega
  have hdiv : (d:ℤ) ∣ c*u := ⟨z, heq⟩
  have hnat := Int.natAbs_dvd_natAbs.mpr hdiv
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hnat
  have hdu : d ∣ u.natAbs := hc.symm.dvd_of_dvd_mul_left hnat
  by_contra hn
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdu
  omega

private lemma close (d : ℕ) (x y : ℝ)
    (hs : (if x < 0 then 1 else 0 : ℕ) = (if y < 0 then 1 else 0))
    (hj : ⌊2 * (d : ℝ) * |x|⌋₊ = ⌊2 * (d : ℝ) * |y|⌋₊) :
    |2 * (d : ℝ) * (x-y)| < 1 := by
  have h1 := Nat.floor_le (a:= 2 * (d:ℝ) * |x|) (by positivity)
  have h2 := Nat.floor_le (a:= 2 * (d:ℝ) * |y|) (by positivity)
  have h3 := Nat.lt_floor_add_one (2 * (d:ℝ) * |x|)
  have h4 := Nat.lt_floor_add_one (2 * (d:ℝ) * |y|)
  have he : |x-y| = |(|x| - |y|)| := by
    split_ifs at hs with hx hy hy
    · rw [abs_of_neg hx, abs_of_neg hy, show -x - -y = -(x-y) by ring, abs_neg]
    · rw [abs_of_nonneg (le_of_not_gt hx), abs_of_nonneg (le_of_not_gt hy)]
  rw [abs_mul, he, ← abs_mul, abs_lt]
  rw [hj] at h1 h3
  constructor <;> linarith

private lemma blockgap (A d : ℕ) (m n : ℤ)
    (hm : m ∈ Icc (-(2 * (A : ℤ))) (2 * (A : ℤ)))
    (hn : n ∈ Icc (-(2 * (A : ℤ))) (2 * (A : ℤ)))
    (he : (m+2*A).toNat / (d/2+1) = (n+2*A).toNat / (d/2+1)) :
    2*(m-n).natAbs ≤ d := by
  rw [mem_Icc] at hm hn
  have h1 := Nat.mod_add_div (m+2*A).toNat (d/2+1)
  have h2 := Nat.mod_add_div (n+2*A).toNat (d/2+1)
  have h3 := Nat.mod_lt (m+2*A).toNat (show 0 < d/2+1 by omega)
  have h4 := Nat.mod_lt (n+2*A).toNat (show 0 < d/2+1 by omega)
  rw [he] at h1
  omega

private lemma bound (B d : ℕ) (x : ℝ) :
    (if |x| = 0 then (2 * (B:ℝ) + 1) else min (2 * (B:ℝ) + 1) (1 / (2 * |x|))) ≤
      (if ⌊2*(d:ℝ)*|x|⌋₊ = 0 then (2 * (B:ℝ)+1) else (d:ℝ) / ⌊2*(d:ℝ)*|x|⌋₊) := by
  by_cases hx : |x| = 0
  · simp [hx]
  rw [ite_eq_right hx]
  split
  · exact min_le_left _ _
  · rename_i hj
    have hx' := lt_of_le_of_ne (abs_nonneg x) (Ne.symm hx)
    have hj' : 0 < (⌊2*(d:ℝ)*|x|⌋₊ : ℝ) := by positivity
    refine (min_le_right _ _).trans ((div_le_div_iff₀ (by positivity) hj').mpr ?_)
    linarith only [Nat.floor_le (a:= 2*(d:ℝ)*|x|) (by positivity)]

theorem dist (ϑ : ℝ) (A B : ℕ) :
      let distZ : ℝ → ℝ := fun x => |x - (round x : ℝ)|
      let S : ℝ := ∑ m ∈ Finset.Icc (-(2 * (A : ℤ))) (2 * (A : ℤ)),
        if distZ ((m : ℝ) * ϑ) = 0 then (2 * (B : ℝ) + 1)
        else min (2 * (B : ℝ) + 1) (1 / (2 * distZ ((m : ℝ) * ϑ)))
      (∀ (c : ℤ) (d : ℕ), 1 ≤ d → Nat.Coprime c.natAbs d → |ϑ - (c : ℝ) / (d : ℝ)| ≤ 1 / (d : ℝ) ^ 2 →
        S ≤ (((4 * A + 1 + d / 2) / (d / 2 + 1) : ℕ) : ℝ) *
          (2 * (2 * (B : ℝ) + 1) + 2 * (d : ℝ) * (∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / (j : ℝ))))
    := by
  intro distZ S c d hd hc h
  let I := Icc (-(2 * (A : ℤ))) (2 * (A : ℤ))
  let len := d/2 + 1
  let count := (4 * A + 1 + d/2) / len
  let x (m : ℤ) := (m : ℝ)*ϑ - (round ((m:ℝ)*ϑ) : ℝ)
  let j (m : ℤ) := ⌊2 * (d:ℝ) * |x m|⌋₊
  let side (m : ℤ) := if x m < 0 then 1 else 0
  let key (m : ℤ) : ℕ × ℕ × ℕ := ((m + 2*A).toNat / len, side m, j m)
  let wt (u : ℕ) : ℝ := if u = 0 then 2 * (B : ℝ) + 1 else (d : ℝ)/u
  let W (y : ℕ × ℕ × ℕ) := wt y.2.2
  let J := insert 0 (Icc 1 d)
  let box := range count ×ˢ (range 2 ×ˢ J)
  have inj : Set.InjOn key (I : Set ℤ) := by
    intro m hm n hn he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg (fun y : ℕ × ℕ × ℕ => y.2.1) he
    have h3 := congrArg (fun y : ℕ × ℕ × ℕ => y.2.2) he
    have hu := blockgap A d m n hm hn h1
    have hz := close d (x m) (x n) h2 h3
    apply sub_eq_zero.mp
    refine separate ϑ c d hd hc h (m-n)
      (round ((m:ℝ)*ϑ) - round ((n:ℝ)*ϑ)) hu ?_
    rw [Int.cast_sub, Int.cast_sub, show ((m:ℝ)-n)*ϑ -
      ((round ((m:ℝ)*ϑ):ℝ) - (round ((n:ℝ)*ϑ):ℝ)) = x m - x n by unfold x; ring]
    exact hz
  have subset : I.image key ⊆ box := by
    intro y hy
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
    rw [mem_Icc] at hm
    refine mem_product.mpr ⟨mem_range.mpr ?_, mem_product.mpr ⟨mem_range.mpr ?_, ?_⟩⟩
    · change (m+2*A).toNat / len < count
      rw [Nat.lt_iff_add_one_le, ← Nat.add_div_right _ (show 0 < len by unfold len; omega)]
      exact Nat.div_le_div_right (by unfold len; omega)
    · change side m < 2
      unfold side
      split <;> decide
    · have h₁ : |x m| ≤ 1/2 := abs_sub_round _
      have h₂ : j m ≤ d := by
        apply Nat.floor_le_of_le
        nlinarith [Nat.cast_nonneg (α:=ℝ) d]
      change j m ∈ insert 0 (Icc 1 d)
      rw [mem_insert, mem_Icc]
      omega
  have hsum : (∑ u ∈ J, wt u) =
      2*(B:ℝ)+1 + d * (∑ j ∈ Icc 1 d, (1:ℝ)/j) := by
    rw [show J = insert 0 (Icc 1 d) by rfl, sum_insert (by simp), mul_sum]
    simp only [wt, ite_true]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hne : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
    rw [ite_eq_right hne, mul_one_div]
  calc
    S ≤ ∑ m ∈ I, W (key m) := sum_le_sum fun m _ => bound B d (x m)
    _ = ∑ y ∈ I.image key, W y := (sum_image inj).symm
    _ ≤ ∑ y ∈ box, W y := by
      refine sum_le_sum_of_subset_of_nonneg subset ?_
      intro y _ _
      unfold W wt
      split <;> positivity
    _ = _ := by
      simp only [box, sum_product, W, hsum, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
      unfold count len
      ring

end KZero

namespace KZero

theorem tensor (ϑ : ℝ) (A B : ℕ) :
      let T : Fin (2 * A + 1) → Fin (2 * B + 1) → ℂ := fun h k =>
        Complex.exp (2 * Real.pi * Complex.I * (ϑ : ℂ) *
          (((h.val : ℤ) - (A : ℤ) : ℤ) : ℂ) * (((k.val : ℤ) - (B : ℤ) : ℤ) : ℂ))
      let D : (Fin (2 * A + 1) × Fin (2 * A + 1)) → (Fin (2 * B + 1) × Fin (2 * B + 1)) → ℂ :=
        fun h l => Complex.exp (2 * Real.pi * Complex.I * (ϑ : ℂ) *
          (((((h.1.val : ℤ) - (A : ℤ)) * ((l.2.val : ℤ) - (B : ℤ)) -
            ((h.2.val : ℤ) - (A : ℤ)) * ((l.1.val : ℤ) - (B : ℤ)) : ℤ) : ℂ)))
      (∀ h l, D h l = T h.1 l.2 * starRingEnd ℂ (T h.2 l.1)) ∧
      (∀ C : ℝ, 0 ≤ C →
        (∀ v : Fin (2 * B + 1) → ℂ,
          (∑ h : Fin (2 * A + 1), ‖∑ k : Fin (2 * B + 1), T h k * v k‖ ^ 2) ≤
            C * (∑ k : Fin (2 * B + 1), ‖v k‖ ^ 2)) →
        (∀ w : Fin (2 * B + 1) × Fin (2 * B + 1) → ℂ,
          (∑ h : Fin (2 * A + 1) × Fin (2 * A + 1),
            ‖∑ l : Fin (2 * B + 1) × Fin (2 * B + 1), D h l * w l‖ ^ 2) ≤
            C ^ 2 * (∑ l : Fin (2 * B + 1) × Fin (2 * B + 1), ‖w l‖ ^ 2))) ∧
      (∀ v : Fin (2 * B + 1) → ℂ,
        (∑ h : Fin (2 * A + 1) × Fin (2 * A + 1),
          ‖∑ l : Fin (2 * B + 1) × Fin (2 * B + 1),
            D h l * (starRingEnd ℂ (v l.1) * v l.2)‖ ^ 2) =
          (∑ h1 : Fin (2 * A + 1), ‖∑ k : Fin (2 * B + 1), T h1 k * v k‖ ^ 2) ^ 2) := by
  intro T D
  have hd : ∀ h l, D h l = T h.1 l.2 * starRingEnd ℂ (T h.2 l.1) := by
    intro h l
    dsimp only [D,T]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul]
    ring
  refine ⟨hd, ?_, ?_⟩
  · intro C hC hT w
    let Y : Fin (2 * A + 1) → Fin (2 * B + 1) → ℂ :=
      fun i j => ∑ k, starRingEnd ℂ (T i k) * w (k,j)
    have hy (j : Fin (2 * B + 1)) :
        (∑ i, ‖Y i j‖ ^ 2) ≤ C * ∑ k, ‖w (k,j)‖ ^ 2 := by
      have he (i : Fin (2 * A + 1)) :
          Y i j = starRingEnd ℂ (∑ k, T i k * starRingEnd ℂ (w (k,j))) := by
        simp [Y]
      simp only [he, Complex.norm_conj]
      simpa only [Complex.norm_conj] using hT (fun k => starRingEnd ℂ (w (k,j)))
    have he (i j : Fin (2 * A + 1)) :
        (∑ l, D (i,j) l * w l) = ∑ k, T i k * Y j k := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [Y]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hd, mul_assoc]
    rw [Fintype.sum_prod_type_right]
    simp only [he]
    refine le_trans (Finset.sum_le_sum fun j _ => hT (Y j)) ?_
    rw [← Finset.mul_sum, sq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun j _ => hy j) ?_
    rw [← Finset.mul_sum, Fintype.sum_prod_type_right]
  · intro v
    let X (i : Fin (2 * A + 1)) := ∑ k, T i k * v k
    have he (i j : Fin (2 * A + 1)) :
        (∑ l : Fin (2 * B + 1) × Fin (2 * B + 1),
          D (i,j) l * (starRingEnd ℂ (v l.1) * v l.2)) = X i * starRingEnd ℂ (X j) := by
      dsimp only [X]
      rw [Fintype.sum_prod_type_right, map_sum, Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [hd, map_mul]
      ring
    rw [Fintype.sum_prod_type, pow_two (∑ i, ‖X i‖ ^ 2), Fintype.sum_mul_sum]
    simp only [he, norm_mul, Complex.norm_conj, mul_pow]

end KZero

theorem Conjectures.Goldbach.RoughDeterminantLatticeBoxAndExponentialMatrixNorm : (by
  classical
  exact
    ((∀ r z1 z2 w1 w2 : ℝ, z1 + r * z2 ≠ 0 → w1 + r * w2 ≠ 0 →
        w2 / (w1 + r * w2) - z2 / (z1 + r * z2) =
          (z1 * w2 - z2 * w1) / ((z1 + r * z2) * (w1 + r * w2))) ∧
      (∀ (z1 z2 w1 w2 h j : ℤ) (D : ℕ), 1 ≤ D → Squarefree D → z1 * w2 - z2 * w1 = 1 →
        ((∀ p : ℕ, Nat.Prime p → p ∣ D →
            (p : ℤ) ∣ (z1 * (h * z2 + j * w2) - z2 * (h * z1 + j * w1))) ↔ ((D : ℤ) ∣ j)))) ∧
    ((∀ Y α : ℝ, 1 ≤ Y →
        ∃ (l : ℕ) (h : ℤ), 1 ≤ l ∧ (l : ℝ) ≤ Real.sqrt Y ∧
          |(h : ℝ) + (l : ℝ) * α| ≤ 1 / ((Nat.floor (Real.sqrt Y) : ℝ) + 1) ∧
          ((h : ℝ) + (l : ℝ) * α) ^ 2 + ((l : ℝ) / Y) ^ 2 ≤ 2 / Y) ∧
      (∀ Y lam : ℝ, 1 ≤ Y → Y ^ (-(4 : ℝ) / 5) ≤ lam → lam ≤ Real.sqrt 2 * Y ^ (-(1 : ℝ) / 2) →
        Y ^ ((1 : ℝ) / 2) / Real.sqrt 2 ≤ 1 / lam ∧
        1 / lam ≤ Y ^ ((4 : ℝ) / 5) ∧
        Y ^ ((1 : ℝ) / 5) ≤ Y * lam ∧
        Y * lam ≤ Real.sqrt 2 * Y ^ ((1 : ℝ) / 2) ∧
        (1 / lam) * (Y * lam) = Y)) ∧
    (∀ (ϑ : ℝ) (A B : ℕ),
      let distZ : ℝ → ℝ := fun x => |x - (round x : ℝ)|
      let T : Fin (2 * A + 1) → Fin (2 * B + 1) → ℂ := fun h k =>
        Complex.exp (2 * Real.pi * Complex.I * (ϑ : ℂ) *
          (((h.val : ℤ) - (A : ℤ) : ℤ) : ℂ) * (((k.val : ℤ) - (B : ℤ) : ℤ) : ℂ))
      let S : ℝ := ∑ m ∈ Finset.Icc (-(2 * (A : ℤ))) (2 * (A : ℤ)),
        if distZ ((m : ℝ) * ϑ) = 0 then (2 * (B : ℝ) + 1)
        else min (2 * (B : ℝ) + 1) (1 / (2 * distZ ((m : ℝ) * ϑ)))
      let D : (Fin (2 * A + 1) × Fin (2 * A + 1)) → (Fin (2 * B + 1) × Fin (2 * B + 1)) → ℂ :=
        fun h l => Complex.exp (2 * Real.pi * Complex.I * (ϑ : ℂ) *
          (((((h.1.val : ℤ) - (A : ℤ)) * ((l.2.val : ℤ) - (B : ℤ)) -
            ((h.2.val : ℤ) - (A : ℤ)) * ((l.1.val : ℤ) - (B : ℤ)) : ℤ) : ℂ)))
      (∀ v : Fin (2 * B + 1) → ℂ,
        (∑ h : Fin (2 * A + 1), ‖∑ k : Fin (2 * B + 1), T h k * v k‖ ^ 2) ≤
          S * (∑ k : Fin (2 * B + 1), ‖v k‖ ^ 2)) ∧
      (∀ (c : ℤ) (d : ℕ), 1 ≤ d → Nat.Coprime c.natAbs d → |ϑ - (c : ℝ) / (d : ℝ)| ≤ 1 / (d : ℝ) ^ 2 →
        S ≤ (((4 * A + 1 + d / 2) / (d / 2 + 1) : ℕ) : ℝ) *
          (2 * (2 * (B : ℝ) + 1) + 2 * (d : ℝ) * (∑ j ∈ Finset.Icc 1 d, (1 : ℝ) / (j : ℝ)))) ∧
      (∀ h l, D h l = T h.1 l.2 * starRingEnd ℂ (T h.2 l.1)) ∧
      (∀ C : ℝ, 0 ≤ C →
        (∀ v : Fin (2 * B + 1) → ℂ,
          (∑ h : Fin (2 * A + 1), ‖∑ k : Fin (2 * B + 1), T h k * v k‖ ^ 2) ≤
            C * (∑ k : Fin (2 * B + 1), ‖v k‖ ^ 2)) →
        (∀ w : Fin (2 * B + 1) × Fin (2 * B + 1) → ℂ,
          (∑ h : Fin (2 * A + 1) × Fin (2 * A + 1),
            ‖∑ l : Fin (2 * B + 1) × Fin (2 * B + 1), D h l * w l‖ ^ 2) ≤
            C ^ 2 * (∑ l : Fin (2 * B + 1) × Fin (2 * B + 1), ‖w l‖ ^ 2))) ∧
      (∀ v : Fin (2 * B + 1) → ℂ,
        (∑ h : Fin (2 * A + 1) × Fin (2 * A + 1),
          ‖∑ l : Fin (2 * B + 1) × Fin (2 * B + 1),
            D h l * (starRingEnd ℂ (v l.1) * v l.2)‖ ^ 2) =
          (∑ h1 : Fin (2 * A + 1), ‖∑ k : Fin (2 * B + 1), T h1 k * v k‖ ^ 2) ^ 2))) := by
  refine ⟨KZero.box.1,KZero.box.2,?_⟩
  intro ϑ A B
  exact ⟨KZero.norm ϑ A B, KZero.dist ϑ A B, KZero.tensor ϑ A B⟩
