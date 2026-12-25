import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Norm

namespace CircleAux
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

-- Finite geometric sum for two frequencies in the same complete residue interval.
lemma orth (P a b : ℕ) (ha : a < P) (hb : b < P) :
    (∑ j : Fin P, e ((a:ℝ) * j.val / P) * e (-(b:ℝ) * j.val / P)) =
    if a = b then (P:ℂ) else 0 := by
  have hp : 0 < P := by omega
  have hpc : (P:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let w : ℂ := 2 * Real.pi * Complex.I
  have hw : w ≠ 0 := by
    unfold w
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let z := Complex.exp (((a:ℂ)-b) * w / P)
  have he (j : Fin P) : e ((a:ℝ) * j.val / P) * e (-(b:ℝ) * j.val / P) = z ^ j.val := by
    unfold z e w
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp_rw [he]
  by_cases hab : a = b
  · subst b
    simp [z]
  rw [ite_eq_right hab, Fin.sum_univ_eq_sum_range (fun j => z^j)]
  have hpow : z^P = 1 := by
    unfold z
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hpc]
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨(a:ℤ)-b,?_⟩
    push_cast
    rfl
  have hne : z ≠ 1 := by
    intro hh
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hh
    change ((a:ℂ) - b) * w / P = k * w at hk
    have heq : (a:ℂ) - b = k * (P:ℂ) := by
      apply mul_right_cancel₀ hw
      rw [(div_eq_iff hpc).mp hk]
      ring
    have hi : (a:ℤ)-b = k*P := by exact_mod_cast heq
    have hi' : (0:ℤ) < P := by omega
    rcases lt_trichotomy k 0 with h|h|h
    · have ht := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) hi'.le
      omega
    · simp [h] at hi
      omega
    · have ht := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) hi'.le
      omega
  have hgeom := geom_sum_mul_neg z P
  rw [hpow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne.symm)

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp]
  simp
end CircleAux

namespace CircleAux

open Finset
open scoped ComplexConjugate

lemma first (N P : ℕ) (hN : 1 ≤ N) (hP : 4*N<P) (R₂ rD : ℕ → ℝ)
    (S : Finset ℕ) (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ N) :
    let E₂ : Fin P → ℂ := fun j =>
      ∑ m ∈ Finset.range (4 * N + 1),
        ((R₂ m - rD m : ℝ) : ℂ) * e ((m : ℝ) * (j.1 : ℝ) / (P : ℝ))
    let H : Fin P → ℂ := fun j =>
      ∑ s ∈ S, e ((s : ℝ) * (j.1 : ℝ) / (P : ℝ))
    (∑ s ∈ S, (R₂ (2 * N - s) - rD (2 * N - s))) =
      ((1 / (P : ℂ)) *
        ∑ j : Fin P, E₂ j * H j * e (-((2 * N : ℕ) : ℝ) * (j.1 : ℝ) / (P : ℝ))).re := by
  intro E₂ H
  have he (x y : ℝ) : e x * e y = e (x + y) := by
    unfold e
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have hs (s : ℕ) (hs : s ∈ S) :
      (∑ j : Fin P, E₂ j * e ((s:ℝ) * j.val / P) *
        e (-((2 * N : ℕ) : ℝ) * j.val / P)) =
        (P : ℂ) * ((R₂ (2 * N - s) - rD (2 * N - s) : ℝ) : ℂ) := by
    have hsn : s ≤ 2 * N := by have := (hS s hs).2; omega
    have hshift (j : Fin P) :
        e ((s:ℝ) * j.val / P) * e (-((2 * N : ℕ) : ℝ) * j.val / P) =
          e (-((2 * N - s : ℕ) : ℝ) * j.val / P) := by
      rw [he, Nat.cast_sub hsn]
      congr 1
      ring
    simp_rw [mul_assoc (E₂ _), hshift]
    unfold E₂
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem (2 * N - s)
      (Finset.mem_range.mpr (by omega))]
    · rw [← Finset.mul_sum, orth P _ _ (by omega) (by omega), ite_eq_left rfl, mul_comm]
    · intro m hm hne
      have hm' := Finset.mem_range.mp hm
      rw [← Finset.mul_sum, orth P _ _ (by omega) (by omega), ite_eq_right hne, mul_zero]
  have hp : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht :
      (∑ j : Fin P, E₂ j * H j * e (-((2 * N : ℕ) : ℝ) * (j.1 : ℝ) / (P : ℝ))) =
        (P : ℂ) * ((∑ s ∈ S, (R₂ (2 * N - s) - rD (2 * N - s)) : ℝ) : ℂ) := by
    unfold H
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl hs
  rw [ht, ← mul_assoc, one_div, inv_mul_cancel₀ hp, one_mul, Complex.ofReal_re]

end CircleAux

namespace CircleAux

open Finset
open scoped ComplexConjugate

lemma energy (N k P : ℕ) (hP : 4*N<P) (hkP : k*N<P)
    (S : Finset ℕ) (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ N) :
    let H : Fin P → ℂ := fun j =>
      ∑ s ∈ S, e ((s : ℝ) * (j.1 : ℝ) / (P : ℝ))
    let E2k : ℝ :=
      (((Fintype.piFinset (fun _ : Fin k => S) ×ˢ
          Fintype.piFinset (fun _ : Fin k => S)).filter
        (fun p => ∑ i : Fin k, p.1 i = ∑ i : Fin k, p.2 i)).card : ℝ)
    (1 / (P : ℝ)) * ∑ j : Fin P, ‖H j‖ ^ (2 * k) = E2k := by
  classical
  intro H E2k
  let A := Fintype.piFinset (fun _ : Fin k => S)
  let total := fun f : Fin k → ℕ => ∑ i, f i
  have hlt (f : Fin k → ℕ) (hf : f ∈ A) : total f < P := by
    calc
      total f ≤ ∑ _ : Fin k, N := sum_le_sum fun i _ => (hS _ (Fintype.mem_piFinset.mp hf i)).2
      _ = k*N := by simp
      _ < P := hkP
  have hpow (j : Fin P) :
      H j ^ k = ∑ f ∈ A, e ((total f:ℝ) * j.val / P) := by
    dsimp only [H]
    rw [Finset.sum_pow']
    apply sum_congr rfl
    intro f _
    unfold e total
    rw [← Complex.exp_sum, Nat.cast_sum, sum_mul, div_eq_mul_inv, sum_mul, Complex.ofReal_sum, mul_sum]
    simp only [div_eq_mul_inv]
  have hc (m : ℕ) (j : Fin P) :
      conj (e ((m:ℝ) * j.val / P)) = e (-(m:ℝ) * j.val / P) := by
    unfold e
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      neg_mul, neg_div, Complex.ofReal_neg]
    ring_nf
  have hterm (j : Fin P) :
      ((‖H j‖ ^ (2*k) : ℝ) : ℂ) =
        ∑ p ∈ A ×ˢ A, e ((total p.1:ℝ) * j.val / P) * e (-(total p.2:ℝ) * j.val / P) := by
    rw [show 2*k = k*2 by omega, pow_mul, ← norm_pow, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, hpow, map_sum, sum_mul_sum, sum_product]
    simp only [hc]
  have hs : ((∑ j : Fin P, ‖H j‖ ^ (2*k) : ℝ) : ℂ) = (E2k : ℂ) * (P:ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [hterm]
    rw [sum_comm]
    calc
      _ = ∑ p ∈ A ×ˢ A, if total p.1 = total p.2 then (P:ℂ) else 0 := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨h₁,h₂⟩ := mem_product.mp hp
        exact orth P _ _ (hlt _ h₁) (hlt _ h₂)
      _ = _ := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        dsimp only [E2k,A,total]
        rw [Complex.ofReal_natCast]
  have hr : (∑ j : Fin P, ‖H j‖ ^ (2*k)) = E2k * (P:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
    exact hs
  have hp : (P:ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le (4*N)) hP).ne'
  rw [hr, mul_comm E2k, ← mul_assoc, one_div, inv_mul_cancel₀ hp, one_mul]

end CircleAux

namespace CircleAux

lemma estimate (P : ℕ) (x : ℝ) (E H : Fin P → ℂ) (t : Fin P → ℝ)
    (hx : x = ((1/(P:ℂ)) * ∑ j : Fin P, E j * H j * e (t j)).re) :
    |x| ≤ (1 / (P:ℝ)) * ∑ j : Fin P, ‖E j‖ * ‖H j‖ := by
  rw [hx]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_e, mul_one, le_refl]

lemma positive (N : ℕ) (R r : ℕ → ℝ) (S : Finset ℕ) (B : ℝ)
    (he : |∑ s ∈ S, (R (2*N-s) - r (2*N-s))| ≤ B)
    (hb : B < ∑ s ∈ S, r (2*N-s)) : ∃ s ∈ S, 0 < R (2*N-s) := by
  by_contra! h
  have hle := Finset.sum_nonpos h
  rw [Finset.sum_sub_distrib] at he
  have := (abs_le.mp he).1
  linarith
end CircleAux

namespace CircleAux

private lemma geometricMean {ι : Type} [Fintype ι] (f g : ι → ℝ) {w a b : ℝ}
    (hw : 0 < w) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    w * ∑ i, (f i) ^ a * (g i) ^ b ≤
      (w * ∑ i, f i) ^ a * (w * ∑ i, g i) ^ b := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := fun i => (f i) ^ a) (g := fun i => (g i) ^ b)
    (Real.HolderConjugate.inv_inv ha hb hab)
    (fun i _ => Real.rpow_nonneg (hf i) _) (fun i _ => Real.rpow_nonneg (hg i) _)
  have hfa (i : ι) : ((f i)^a)^a⁻¹ = f i := Real.rpow_rpow_inv (hf i) ha.ne'
  have hgb (i : ι) : ((g i)^b)^b⁻¹ = g i := Real.rpow_rpow_inv (hg i) hb.ne'
  simp only [hfa, hgb, one_div, inv_inv] at h
  refine (mul_le_mul_of_nonneg_left h hw.le).trans_eq ?_
  rw [Real.mul_rpow hw.le (Finset.sum_nonneg (fun i _ => hf i)),
      Real.mul_rpow hw.le (Finset.sum_nonneg (fun i _ => hg i)),
      mul_mul_mul_comm (w^a), ← Real.rpow_add hw, hab, Real.rpow_one]

lemma interpolate (P k : ℕ) (hp : 0 < P) (hk : 2 ≤ k) (E H : Fin P → ℂ) :
    (1 / (P:ℝ)) * ∑ j : Fin P, ‖E j‖ * ‖H j‖ ≤
      ((1 / (P:ℝ)) * ∑ j : Fin P, ‖E j‖) ^ (1 - 1 / (k : ℝ)) *
      ((1 / (P:ℝ)) * ∑ j : Fin P, ‖E j‖ ^ 2) ^ (1 / (2 * (k : ℝ))) *
      ((1 / (P:ℝ)) * ∑ j : Fin P, ‖H j‖ ^ (2*k)) ^ (1 / (2 * (k : ℝ))) := by
  let w : ℝ := 1 / (P : ℝ)
  let a : ℝ := 1 - 1 / (k : ℝ)
  let b : ℝ := 1 / (k : ℝ)
  have hw : 0 < w := by unfold w; positivity
  have hk1 : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hkp : 0 < (k : ℝ) := by linarith
  have hb : 0 < b := by unfold b; positivity
  have ha : 0 < a := sub_pos.mpr ((div_lt_one hkp).mpr hk1)
  have hab : a + b = 1 := sub_add_cancel _ _
  have left (j : Fin P) : ‖E j‖ ^ a * (‖E j‖ * ‖H j‖ ^ k) ^ b = ‖E j‖ * ‖H j‖ := by
    rw [Real.mul_rpow (norm_nonneg _) (by positivity), ← mul_assoc,
        ← Real.rpow_add_of_nonneg (norm_nonneg _) ha.le hb.le, hab, Real.rpow_one,
        ← Real.rpow_natCast_mul (norm_nonneg _), show (k : ℝ) * b = 1 by
          unfold b; field_simp, Real.rpow_one]
  have h₁ := geometricMean (fun j => ‖E j‖) (fun j => ‖E j‖ * ‖H j‖ ^ k)
    hw ha hb hab (fun _ => norm_nonneg _) (fun _ => by positivity)
  simp only [left] at h₁
  have h₂ := geometricMean (fun j => ‖E j‖ ^ 2) (fun j => ‖H j‖ ^ (2*k))
    hw (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (fun _ => by positivity) (fun _ => by positivity)
  have he (j : Fin P) : (‖E j‖ ^ 2) ^ ((1:ℝ)/2) = ‖E j‖ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  have hh (j : Fin P) : (‖H j‖ ^ (2*k)) ^ ((1:ℝ)/2) = ‖H j‖ ^ k := by
    rw [Nat.mul_comm, pow_mul, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  simp only [he,hh] at h₂
  have hA : 0 ≤ w * ∑ i, ‖E i‖ :=
    mul_nonneg hw.le (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hB : 0 ≤ w * ∑ i, ‖E i‖ * ‖H i‖ ^ k :=
    mul_nonneg hw.le (Finset.sum_nonneg (fun _ _ => by positivity))
  have hC : 0 ≤ w * ∑ i, ‖E i‖ ^ 2 :=
    mul_nonneg hw.le (Finset.sum_nonneg (fun _ _ => by positivity))
  have hD : 0 ≤ w * ∑ i, ‖H i‖ ^ (2*k) :=
    mul_nonneg hw.le (Finset.sum_nonneg (fun _ _ => by positivity))
  refine h₁.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    hB h₂ hb.le) (Real.rpow_nonneg hA a)).trans_eq ?_)
  rw [Real.mul_rpow (Real.rpow_nonneg hC ((1:ℝ)/2)) (Real.rpow_nonneg hD ((1:ℝ)/2)),
      ← Real.rpow_mul hC, ← Real.rpow_mul hD, show (1:ℝ) / 2 * b = 1 / (2 * (k : ℝ)) by
        unfold b; ring, ← mul_assoc]

end CircleAux

theorem Conjectures.Goldbach.RoughFullCircleHolderSmoothBridge : (by
  classical
  exact
    ∀ (N k P : ℕ), 1 ≤ N → 2 ≤ k → 4 * N < P → k * N < P →
      ∀ (R₂ rD : ℕ → ℝ) (S : Finset ℕ), (∀ s ∈ S, 1 ≤ s ∧ s ≤ N) →
      let e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
      let E₂ : Fin P → ℂ := fun j =>
        ∑ m ∈ Finset.range (4 * N + 1),
          ((R₂ m - rD m : ℝ) : ℂ) * e ((m : ℝ) * (j.1 : ℝ) / (P : ℝ))
      let H : Fin P → ℂ := fun j =>
        ∑ s ∈ S, e ((s : ℝ) * (j.1 : ℝ) / (P : ℝ))
      let E2k : ℝ :=
        (((Fintype.piFinset (fun _ : Fin k => S) ×ˢ
            Fintype.piFinset (fun _ : Fin k => S)).filter
          (fun p => ∑ i : Fin k, p.1 i = ∑ i : Fin k, p.2 i)).card : ℝ)
      ((∑ s ∈ S, (R₂ (2 * N - s) - rD (2 * N - s))) =
        ((1 / (P : ℂ)) *
          ∑ j : Fin P, E₂ j * H j * e (-((2 * N : ℕ) : ℝ) * (j.1 : ℝ) / (P : ℝ))).re) ∧
      ((1 / (P : ℝ)) * ∑ j : Fin P, ‖H j‖ ^ (2 * k) = E2k) ∧
      (|∑ s ∈ S, (R₂ (2 * N - s) - rD (2 * N - s))| ≤
        ((1 / (P : ℝ)) * ∑ j : Fin P, ‖E₂ j‖) ^ (1 - 1 / (k : ℝ)) *
        ((1 / (P : ℝ)) * ∑ j : Fin P, ‖E₂ j‖ ^ 2) ^ (1 / (2 * (k : ℝ))) *
        E2k ^ (1 / (2 * (k : ℝ)))) ∧
      (((1 / (P : ℝ)) * ∑ j : Fin P, ‖E₂ j‖) ^ (1 - 1 / (k : ℝ)) *
          ((1 / (P : ℝ)) * ∑ j : Fin P, ‖E₂ j‖ ^ 2) ^ (1 / (2 * (k : ℝ))) *
          E2k ^ (1 / (2 * (k : ℝ))) <
        ∑ s ∈ S, rD (2 * N - s) →
        ∃ s ∈ S, 0 < R₂ (2 * N - s))) := by
  intro N k P hN hk hP hkP R₂ rD S hS e E₂ H E2k
  have hfirst := CircleAux.first N P hN hP R₂ rD S hS
  have henergy := CircleAux.energy N k P hP hkP S hS
  have hb := CircleAux.estimate P (∑ s ∈ S, (R₂ (2*N-s) - rD (2*N-s))) E₂ H
    (fun j => -((2*N:ℕ):ℝ) * j.val / P) hfirst
  have hu := hb.trans (CircleAux.interpolate P k (by omega) hk E₂ H)
  have he : (1 / (P : ℝ)) * ∑ j : Fin P, ‖H j‖ ^ (2 * k) = E2k := henergy
  rw [he] at hu
  exact ⟨hfirst,he,hu,CircleAux.positive N R₂ rD S _ hu⟩
