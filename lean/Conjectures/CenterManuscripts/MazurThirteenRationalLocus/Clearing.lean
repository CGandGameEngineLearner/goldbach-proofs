import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Isotropic

namespace X13.Cover

open Polynomial NumberField

noncomputable section

open scoped nonZeroDivisors

theorem rat_deg (u : ℤ[X]) : (rat u).natDegree = u.natDegree :=
  natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) _

theorem integral_form {q : ℚ[X]} (hd : q.natDegree ≤ 2) (hq : q ≠ 0) :
    ∃ (p : ℤ[X]) (b : ℚ), Form p ∧ b ≠ 0 ∧ q = C b * rat p := by
  let Q := IsLocalization.integerNormalization ℤ⁰ q
  obtain ⟨n,hn,hh⟩ := IsLocalization.integerNormalization_spec ℤ⁰ q
  have h0 : (n : ℚ) ≠ 0 := by exact_mod_cast (nonZeroDivisors.ne_zero hn)
  have he : rat Q = C (n : ℚ)*q := by
    rw [C_eq_intCast, ← zsmul_eq_mul]
    exact hh
  have hdQ : Q.natDegree ≤ 2 := by rw [← rat_deg, he, natDegree_C_mul h0]; exact hd
  let b : ℚ := (Q.content : ℚ)/n
  have hq' : q = C b * rat Q.primPart := by
    apply mul_left_cancel₀ (C_ne_zero.mpr h0)
    rw [← he, ← mul_assoc, ← map_mul, show (n : ℚ)*b = Q.content from mul_div_cancel₀ _ h0]
    have h := congrArg rat (eq_C_content_mul_primPart Q)
    simpa only [rat, Polynomial.map_mul, map_C, Int.coe_castRingHom] using h
  refine ⟨Q.primPart, b, ⟨Q.isPrimitive_primPart, ?_⟩, ?_, hq'⟩
  · rwa [natDegree_primPart]
  · intro h
    apply hq
    rw [hq', h, map_zero, zero_mul]

theorem rat_pos {u : ℤ[X]} (hns : ¬ SquareForm u) : 0 < (rat u).natDegree := by
  by_contra! h
  apply hns
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  exact ⟨c, 1, by simp, by simp [hc]⟩

theorem rat_nonzero {u : ℤ[X]} (hns : ¬ SquareForm u) : rat u ≠ 0 := by
  intro h
  have := rat_pos hns
  simp [h] at this

theorem rat_not_dvd {u : ℤ[X]} (hu : Form u) (hns : ¬ SquareForm u) : ¬ rat u ∣ F := by
  rintro ⟨w, hw⟩
  have hun := not_isUnit_of_natDegree_pos _ (rat_pos hns)
  have hwu := (irred_F.isUnit_or_isUnit hw).resolve_left hun
  have he := deg_F
  rw [hw, natDegree_mul (rat_nonzero hns) hwu.ne_zero,
    natDegree_eq_zero_of_isUnit hwu, rat_deg] at he
  have := hu.2
  omega

theorem C_unit {a : ℚ} (ha : a ≠ 0) : IsUnit (C a) :=
  isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)

private theorem lin_cancel {l q : ℚ[X]} (hl : l.natDegree ≤ 1) (hl0 : l ≠ 0)
    (h : l ∣ q^2) : l ∣ q := by
  by_cases hh : l.natDegree = 0
  · obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp hh
    exact (C_unit (C_ne_zero.mp hl0)).dvd
  have hi := irreducible_of_degree_eq_one (p := l)
    (by rw [degree_eq_natDegree hl0, show l.natDegree = 1 by omega]; rfl)
  exact hi.prime.dvd_of_dvd_pow h

private theorem lin_ne {a : V} (ha : a ≠ 0) (h : a 0 = 0) : lin a ≠ 0 := by
  intro hl
  have h1 := congrArg (fun p : ℚ[X] => p.coeff 0) hl
  have h2 := congrArg (fun p : ℚ[X] => p.coeff 1) hl
  simp [lin, coeff_add, coeff_C, coeff_C_mul_X] at h1 h2
  apply ha
  funext i
  fin_cases i <;> simp [h,h1,h2]

theorem transversal {u : ℤ[X]} {v q : ℚ[X]} {a : V} {σ : ℚ}
    (hu : Form u) (hns : ¬ SquareForm u) (ha : a ≠ 0)
    (hq : q.natDegree ≤ 2) (hσ : σ ≠ 0)
    (hd : F ∣ (pencil (rat u) v a)^2 - C σ*rat u*q^2) :
    a 0 ≠ 0 := by
  intro ht
  have hl : lin a ≠ 0 := lin_ne ha ht
  have hdu : (rat u).natDegree ≤ 2 := by rw [rat_deg]; exact hu.2
  have hs : F ∣ rat u * (rat u*(lin a)^2 - C σ*q^2) := by
    rw [pencil, ht, map_zero, zero_mul, zero_add] at hd
    convert hd using 1
    ring
  have hr : F ∣ rat u*(lin a)^2 - C σ*q^2 :=
    (irred_F.prime.dvd_or_dvd hs).resolve_left
      (fun h => by have := natDegree_le_of_dvd h (rat_nonzero hns); rw [deg_F] at this; omega)
  have he : rat u*(lin a)^2 = C σ*q^2 := by
    apply sub_eq_zero.mp
    by_contra hh
    have hle := natDegree_le_of_dvd hr hh
    rw [deg_F] at hle
    have hdeg : (rat u*(lin a)^2 - C σ*q^2).natDegree ≤ 4 := by
      unfold lin
      compute_degree!; omega
    omega
  have hdiv : lin a ∣ q^2 := (C_unit hσ).dvd_mul_left.mp (by
    rw [← he]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  obtain ⟨l,rfl⟩ := lin_cancel (lin_deg a) hl hdiv
  have hu' : rat u = C σ*l^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hl)
    rw [he]
    ring
  apply hns
  rw [hu', natDegree_C_mul hσ, natDegree_pow] at hdu
  exact ⟨σ, l, by omega, hu'⟩

end
end X13.Cover
