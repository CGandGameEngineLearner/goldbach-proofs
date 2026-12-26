import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Decoder.Group
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Transport.HermiteMatrix
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Vec
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.Place.Value
import Conjectures.Erdos.P388.Part012
import Conjectures.Erdos.P388.Part042
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.GammaSchur
section FileGammaSchur
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial

theorem schur (F : ℤ[X]) (hF : 0 < F.natDegree) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ ∃ x : ℤ, (p : ℤ) ∣ F.eval x := by
  let c := F.eval 0
  by_cases hc : c = 0
  · obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (N+1)
    exact ⟨p, hp, hp', 0, show (p : ℤ) ∣ c by rw [hc]; exact dvd_zero _⟩
  let a : ℤ := c * N.factorial
  have ha : a ≠ 0 := mul_ne_zero hc (by exact_mod_cast (Nat.factorial_pos N).ne')
  have h : ∃ k : ℤ, (F.eval (a*k))^2 ≠ c^2 := by
    by_contra! hn
    have hpoly : (F.comp (C a * X))^2 = C (c^2) := by
      apply Polynomial.funext
      intro x
      rw [eval_pow, eval_comp, eval_mul, eval_C, eval_X, eval_C, hn x]
    have he := congrArg natDegree hpoly
    rw [natDegree_pow, natDegree_comp, natDegree_C_mul ha, natDegree_X, natDegree_C] at he
    omega
  obtain ⟨k, hk⟩ := h
  have hd : a*k ∣ F.eval (a*k) - c := by
    simpa only [sub_zero] using sub_dvd_eval_sub (a*k) 0 F
  obtain ⟨w, hw⟩ := hd
  let u : ℤ := 1 + (N.factorial : ℤ) * k * w
  have he : F.eval (a*k) = c * u := by
    rw [sub_eq_iff_eq_add.mp hw]
    unfold a u
    ring
  have hu : u.natAbs ≠ 1 := by
    intro heq
    apply hk
    rw [he, mul_pow]
    rcases Int.natAbs_eq_iff.mp heq with h|h <;> simp [h]
  obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu
  have hdiv : (p : ℤ) ∣ u := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpu)
  refine ⟨p, ?_, hp, a*k, he.symm ▸ dvd_mul_of_dvd_right hdiv c⟩
  by_contra! hsmall
  have hd : (p : ℤ) ∣ N.factorial :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hsmall)
  have h1 : (p : ℤ) ∣ 1 := by
    simpa only [u, add_sub_cancel_right] using dvd_sub hdiv ((hd.mul_right k).mul_right w)
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using h1))

end Consecutive.Gamma
end
end
end FileGammaSchur

-- Runs.GammaDenom
section FileGammaDenom
section
noncomputable section
namespace Consecutive.Gamma

open Polynomial
open scoped nonZeroDivisors

theorem clear_rat (P : ℚ[X]) :
    ∃ Q : ℤ[X], ∃ c : ℤ, c ≠ 0 ∧ Q.map (Int.castRingHom ℚ) = C (c : ℚ) * P := by
  obtain ⟨c, hc, hQ⟩ := IsLocalization.integerNormalization_spec ℤ⁰ P
  refine ⟨IsLocalization.integerNormalization ℤ⁰ P, c, mem_nonZeroDivisors_iff_ne_zero.mp hc, ?_⟩
  rw [algebraMap_int_eq, zsmul_eq_mul] at hQ
  rw [C_eq_intCast]
  exact hQ

theorem integral_bezout {P : ℚ[X]} (hP : P.Separable) {F : ℤ[X]} {c : ℤ} (hc : c ≠ 0)
    (hF : F.map (Int.castRingHom ℚ) = C (c : ℚ) * P) :
    ∃ D : ℤ, D ≠ 0 ∧ ∃ A B : ℤ[X], A * F + B * F.derivative = C D := by
  obtain ⟨a, b, hab⟩ := (separable_def P).mp hP
  obtain ⟨A, u, hu, hA⟩ := clear_rat a
  obtain ⟨B, v, hv, hB⟩ := clear_rat b
  refine ⟨u * v * c, mul_ne_zero (mul_ne_zero hu hv) hc, C v * A, C u * B, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hA, hB, ← derivative_map, hF,
    derivative_C_mul, Int.coe_castRingHom, map_mul]
  calc
    _ = C (u : ℚ) * C (v : ℚ) * C (c : ℚ) * (a * P + b * P.derivative) := by ring
    _ = _ := by rw [hab, mul_one]

theorem primitive_integral_equation (K : Type) [Field K] [NumberField K] :
    ∃ F : ℤ[X], 0 < F.natDegree ∧
      (∃ D : ℤ, D ≠ 0 ∧ ∃ A B : ℤ[X], A * F + B * F.derivative = C D) ∧
      ∀ (L : Type) [Field L] [CharZero L] (z : L), (F.map (Int.castRingHom L)).eval z = 0 →
        Nonempty (K →+* L) := by
  let p := Field.powerBasisOfFiniteOfSeparable ℚ K
  let P := minpoly ℚ p.gen
  have hP : P.Separable := Algebra.IsSeparable.isSeparable ℚ p.gen
  obtain ⟨F, c, hc, hF⟩ := clear_rat P
  refine ⟨F, ?_, integral_bezout hP hc hF, ?_⟩
  · rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective F, hF,
      natDegree_C_mul (Int.cast_ne_zero.mpr hc)]
    exact minpoly.natDegree_pos p.isIntegral_gen
  · intro L _ _ z hz
    have he : aeval z P = 0 := by
      have hm := congrArg (aeval z) hF
      rw [← eval_map_algebraMap, Polynomial.map_map,
        show (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L from
          Subsingleton.elim _ _, hz, map_mul, aeval_C, map_intCast] at hm
      exact (mul_eq_zero.mp hm.symm).resolve_left (Int.cast_ne_zero.mpr hc)
    exact ⟨(p.lift z he).toRingHom⟩

end Consecutive.Gamma
end
end
end FileGammaDenom

-- Runs.GammaCertificate
section FileGammaCertificate
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField Filter OAI.NumberTheory.ABC.Witt

theorem simple_of_bezout {F A B : ℤ[X]} {D x : ℤ}
    (hD : D ≠ 0) (he : A * F + B * F.derivative = C D)
    {p : ℕ} [Fact p.Prime] (hp : D.natAbs < p) (hx : (p : ℤ) ∣ F.eval x) :
    ∃ z : ℤ_[p], (F.map (Int.castRingHom ℤ_[p])).eval z = 0 := by
  have hz : ‖aeval (x : ℤ_[p]) F‖ < 1 := by
    rw [← eval_map_algebraMap, algebraMap_int_eq, PadicInt.norm_lt_one_iff_dvd]
    change (p : ℤ_[p]) ∣ eval (Int.castRingHom _ x) _
    rw [eval_map_apply]
    simpa only [map_natCast] using map_dvd (Int.castRingHom ℤ_[p]) hx
  have hd : IsUnit (aeval (x : ℤ_[p]) F.derivative) := by
    by_contra h
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, ← eval_map_algebraMap, algebraMap_int_eq] at h
    change PadicInt.toZMod (eval (Int.castRingHom _ x) _) = 0 at h
    rw [eval_map_apply, Int.coe_castRingHom, map_intCast] at h
    have hx' : ((F.eval x : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
    have h0 := congrArg (fun Q : ℤ[X] => ((Q.eval x : ℤ) : ZMod p)) he
    simp only [eval_add, eval_mul, eval_C, Int.cast_add, Int.cast_mul, hx', h,
      mul_zero, add_zero] at h0
    have hdiv : p ∣ D.natAbs := Int.natCast_dvd_natCast.mp
      (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0.symm))
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hD) hdiv)
  have h : ‖aeval (x : ℤ_[p]) F‖ < ‖aeval (x : ℤ_[p]) F.derivative‖ ^ 2 := by
    rw [PadicInt.isUnit_iff.mp hd, one_pow]
    exact hz
  obtain ⟨z, hz', _⟩ := hensels_lemma h
  rw [← eval_map_algebraMap, algebraMap_int_eq] at hz'
  exact ⟨z, hz'⟩

theorem frequently_padic (K : Type) [Field K] [NumberField K] :
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, Nonempty (K →+* ℚ_[p]) := by
  obtain ⟨F, hF, ⟨D, hD, A, B, he⟩, root⟩ := primitive_integral_equation K
  apply frequently_atTop.mpr
  intro N
  obtain ⟨p, hp, hp', x, hx⟩ := schur F hF (max N D.natAbs)
  let : Fact p.Prime := ⟨hp'⟩
  obtain ⟨z, hz⟩ := simple_of_bezout hD he (lt_of_le_of_lt (le_max_right ..) hp) hx
  refine ⟨p, (le_max_left _ _).trans hp.le, inferInstance, root ℚ_[p] (z : ℚ_[p]) ?_⟩
  have h := congrArg (algebraMap ℤ_[p] ℚ_[p]) hz
  rw [← eval_map_apply, Polynomial.map_map, map_zero] at h
  rw [Subsingleton.elim ((algebraMap ℤ_[p] ℚ_[p]).comp (Int.castRingHom _))
    (Int.castRingHom ℚ_[p])] at h
  exact h

def padicRestriction {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    (f : K →+* ℚ_[p]) : 𝓞 K →+* ℤ_[p] :=
  (f.comp (algebraMap (𝓞 K) K)).codRestrict (PadicInt.subring p) (by
    intro x
    have hi : IsIntegral ℤ (f (x : K)) := IsIntegral.map f.toIntAlgHom x.isIntegral_coe
    obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hi.tower_top (A := ℤ_[p]))
    change f (x : K) ∈ PadicInt.subring p
    rw [← hu]
    exact u.property)

def wittReduction {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    (s : ℕ) (i : K →+* ℚ_[p]) : 𝓞 K →+* W p s (ZMod p) :=
  W.ofFull.comp ((WittVector.fromPadicInt p).comp (padicRestriction i))

theorem frequently_witt (K : Type) [Field K] [NumberField K] (s : ℕ) :
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, Nonempty (𝓞 K →+* W p s (ZMod p)) := by
  refine (frequently_padic K).mono ?_
  rintro p ⟨hp, ⟨i⟩⟩
  exact ⟨hp, ⟨wittReduction s i⟩⟩

theorem certificate_primes {K : Type} [Field K] [NumberField K] {s : ℕ}
    {P : ∀ p : ℕ, [Fact p.Prime] → (𝓞 K →+* W p s (ZMod p)) → Prop}
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)), P p φ) :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (φ : 𝓞 K →+* W p s (ZMod p)), P p φ := by
  refine ((frequently_witt K s).and_eventually h).mono ?_
  rintro p ⟨⟨hp, ⟨φ⟩⟩, hφ⟩
  exact ⟨hp, φ, hφ φ⟩

end Consecutive.Gamma
end
end
end FileGammaCertificate

-- Runs.GammaLocal
section FileGammaLocal
section
noncomputable section

namespace Consecutive.Gamma

open NumberField OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {p b : ℕ} {S : Finset ℕ}

theorem residue_prime_iff (w : FinPlace K) (hp : p.Prime) :
    w.abv (p : K) < 1 ↔ w.resPrime.val = p := by
  rw [← w.prime_mem_iff _ hp, ← FinPlace.abv_lt_one_iff]
  simp

theorem residue_unit (w : FinPlace K) (hp : p.Prime) (hn : w.resPrime.val ≠ p) :
    w.abv (p : K) = 1 := by
  have he := (w.abv_eq_one_iff (p : 𝓞 K)).mpr (mt (w.prime_mem_iff _ hp).mp hn)
  simpa using he

theorem local_modulus (w : FinPlace K) (hS : ∀ p ∈ S, Nat.Prime p)
    (hw : w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) < 1) :
    w.resPrime.val ∈ S ∧
    w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) = w.abv ((w.resPrime.val : K)^b) := by
  simp only [Int.cast_prod, Int.cast_pow, Int.cast_natCast, map_prod, map_pow] at hw ⊢
  have hm : w.resPrime.val ∈ S := by
    by_contra h
    have he : ∏ p ∈ S, w.abv (p : K) ^ b = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      rw [residue_unit w (hS p hp) (by rintro rfl; contradiction), one_pow]
    exact hw.ne he
  refine ⟨hm, Finset.prod_eq_single_of_mem _ hm ?_⟩
  intro p hp hne
  rw [residue_unit w (hS p hp) hne.symm, one_pow]

theorem local_match {ι X : Type} (hS : ∀ p ∈ S, Nat.Prime p) {T : X → K} {V : ι → X → K}
    (h : ∀ p ∈ S, ∀ w : PPlace K p, ∃ i, ∀ x,
      w.val.abv (T x - V i x) ≤ w.val.abv ((p : K) ^ b)) :
    ∀ w : FinPlace K, w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) < 1 →
      ∃ i, ∀ x, w.abv (T x - V i x) ≤ w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) := by
  intro w hw
  obtain ⟨hp, he⟩ := local_modulus w hS hw
  rw [he]
  exact h _ hp ⟨w, rfl⟩

theorem local_test (hS : ∀ p ∈ S, Nat.Prime p) {P : FinPlace K → ℝ → Prop}
    (h : ∀ p ∈ S, ∀ w : PPlace K p, P w.val (w.val.abv ((p : K) ^ b))) :
    ∀ w : FinPlace K, w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) < 1 →
      P w (w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K))) := by
  intro w hw
  obtain ⟨hp, he⟩ := local_modulus w hS hw
  rw [he]
  exact h _ hp ⟨w, rfl⟩

end Consecutive.Gamma
end
end
end FileGammaLocal

-- Runs.GammaTaylor
section FileGammaTaylor
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial Finset

def expCoeff (s k : ℕ) : ℕ := s.factorial ^ k / k.factorial

@[simp] theorem expCoeff_zero (s : ℕ) : expCoeff s 0 = 1 := by
  simp [expCoeff]

theorem expCoeff_mul_factorial {s k : ℕ} (h : k ≤ s) :
    expCoeff s k * k.factorial = s.factorial ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    exact Nat.div_mul_cancel ((Nat.factorial_dvd_factorial h).trans
      (dvd_pow_self _ (Nat.succ_ne_zero k)))

theorem expCoeff_choose {s n k : ℕ} (h : n ≤ s) (hk : k ≤ n) :
    expCoeff s n * n.choose k = expCoeff s k * expCoeff s (n - k) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k)
    (Nat.factorial_pos (n - k)))
  calc
    _ = expCoeff s n * (n.choose k * k.factorial * (n - k).factorial) := by ring
    _ = s.factorial ^ n := by
      rw [Nat.choose_mul_factorial_mul_factorial hk, expCoeff_mul_factorial h]
    _ = s.factorial ^ k * s.factorial ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
    _ = _ := by
      rw [← expCoeff_mul_factorial (hk.trans h),
        ← expCoeff_mul_factorial ((Nat.sub_le n k).trans h)]
      ring

variable {R : Type*} [CommRing R]

def expTerm (s k : ℕ) (x : R) : R := expCoeff s k * x ^ k

@[simp] theorem expTerm_zero (s : ℕ) (x : R) : expTerm s 0 x = 1 := by
  simp [expTerm]

theorem expTerm_add {s n : ℕ} (h : n ≤ s) (x z : R) :
    expTerm s n (x + z) =
      ∑ k ∈ range (n + 1), expTerm s k x * expTerm s (n-k) z := by
  simp only [expTerm, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hc := congrArg (fun m : ℕ => (m : R))
    (expCoeff_choose h (Nat.le_of_lt_succ (mem_range.mp hk)))
  simp only [Nat.cast_mul] at hc
  calc
    _ = (expCoeff s n * (n.choose k : R)) * x ^ k * z ^ (n-k) := by ring
    _ = _ := by rw [hc]; ring

def jet (s i : ℕ) (P : R[X]) (x : R) : R :=
  (-(s.factorial : R)) ^ (s - 1 - i) * (derivative^[i] P).eval x

theorem jet_map {A : Type*} [CommRing A] (f : R →+* A) (s i : ℕ) (P : R[X]) (x : R) :
    f (jet s i P x) = jet s i (P.map f) (f x) := by
  simp [jet, iterate_derivative_map]

theorem jet_add (s i : ℕ) (P Q : R[X]) (x : R) :
    jet s i (P + Q) x = jet s i P x + jet s i Q x := by
  have hd : derivative^[i] (P + Q) = derivative^[i] P + derivative^[i] Q := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply', ih, map_add]
  simp only [jet, hd, eval_add, mul_add]

theorem derivative_iterate_taylor (i : ℕ) (P : R[X]) (t : R) :
    derivative^[i] (taylor t P) = taylor t (derivative^[i] P) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Function.iterate_succ_apply', ih]
    simp only [taylor_apply, derivative_comp,
      map_add, derivative_X, derivative_C, add_zero, one_mul]

theorem jet_taylor (s i : ℕ) (P : R[X]) (t x : R) :
    jet s i (taylor t P) x = jet s i P (x + t) := by
  simp only [jet, derivative_iterate_taylor, taylor_eval]

theorem eval_iterate_derivative (P : R[X]) (x : R) (k : ℕ) :
    (derivative^[k] P).eval x = (k.factorial : R) * (taylor x P).coeff k := by
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, nsmul_eq_mul,
    eval_mul, eval_natCast, taylor_coeff]

theorem taylor_remainder (P : R[X]) (x z : R) (n : ℕ) :
    z ^ n ∣ (∑ k ∈ range n, (taylor (x + z) P).coeff k * (-z) ^ k) - P.eval x := by
  let Q := taylor (x + z) P
  have heval : Q.eval (-z) = P.eval x := by
    rw [show Q = _ from rfl, taylor_eval, show -z + (x + z) = x by ring]
  have hd : Q.natDegree < n + (Q.natDegree + 1) := by omega
  rw [← heval, eval_eq_sum_range' hd, sum_range_add]
  change z ^ n ∣ (∑ k ∈ range n, Q.coeff k * (-z) ^ k) - _
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, dvd_neg]
  apply Finset.dvd_sum
  intro k _
  rw [pow_add, neg_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

theorem expTerm_mul_jet {s i k : ℕ} (h : i + k < s) (P : R[X]) (x z : R) :
    expTerm s k z * jet s (i + k) P x =
      (-(s.factorial : R)) ^ (s - 1 - i) *
        ((taylor x (derivative^[i] P)).coeff k * (-z) ^ k) := by
  have hc : (expCoeff s k : R) * k.factorial = (s.factorial : R) ^ k := by
    rw [← Nat.cast_mul, expCoeff_mul_factorial (show k ≤ s by omega), Nat.cast_pow]
  have hd : derivative^[i+k] P = derivative^[k] (derivative^[i] P) := by
    rw [Nat.add_comm, Function.iterate_add_apply]
  unfold expTerm jet
  rw [hd, eval_iterate_derivative _ _ k]
  generalize (taylor x (derivative^[i] P)).coeff k = b
  calc
    _ = (expCoeff s k * (k.factorial : R)) * z ^ k *
        (-(s.factorial : R)) ^ (s - 1 - (i + k)) * b := by ring
    _ = ((-(s.factorial : R)) ^ k * (-z) ^ k) *
        (-(s.factorial : R)) ^ (s - 1 - (i + k)) * b := by
      rw [hc, ← mul_pow, ← mul_pow, neg_mul_neg]
    _ = _ := by
      rw [show s - 1 - i = (s - 1 - (i + k)) + k by omega, pow_add]
      ring

theorem jet_increment (s i : ℕ) (P : R[X]) (x z : R) :
    z ^ (s - i) ∣
      (∑ k ∈ range (s - i), expTerm s k z * jet s (i + k) P (x + z)) -
        jet s i P x := by
  have heq :
      (∑ k ∈ range (s - i), expTerm s k z * jet s (i + k) P (x + z)) =
        (-(s.factorial : R)) ^ (s - 1 - i) *
          ∑ k ∈ range (s - i), (taylor (x + z) (derivative^[i] P)).coeff k * (-z) ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => expTerm_mul_jet (by
      have := mem_range.mp hk
      omega) P (x + z) z
  rw [heq, jet, ← mul_sub]
  exact dvd_mul_of_dvd_right (taylor_remainder _ _ _ _) _

end Consecutive.Gamma
end
end
end FileGammaTaylor

-- Runs.GammaGroup
section FileGammaGroup
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial Finset OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder

variable {s : ℕ} {R A : Type*} [CommRing R] [CommRing A]

theorem sum_range_step (r : Root s) (f : ℕ → R) :
    (∑ k ∈ range r.step, f k) = f 0 + ∑ k : r.Mid, f (r.left k).step := by
  have h := r.lt
  have hs : r.step = r.step - 1 + 1 := by have := r.step_pos; omega
  conv_lhs => rw [hs, sum_range_succ', add_comm]
  congr 1
  symm
  refine Finset.sum_bij (fun k _ => (r.left k).step - 1) ?_ ?_ ?_ ?_
  · intro k _
    have := r.step_left_lt k
    have := (r.left k).step_pos
    rw [mem_range]
    omega
  · intro k _ l _ hkl
    apply Subtype.ext
    apply Fin.ext
    have := k.property
    have := l.property
    simp only [Root.step, Root.left_i, Root.left_j] at hkl
    omega
  · intro k hk
    rw [mem_range, Root.step] at hk
    let j : Fin (s+1) := ⟨r.i.val + (k+1), by omega⟩
    refine ⟨⟨j, by simp only [j, Fin.lt_def]; omega⟩, mem_univ _, ?_⟩
    simp [Root.step, j]
  · intro k _
    have := (r.left k).step_pos
    rw [show (r.left k).step - 1 + 1 = (r.left k).step by omega]

def block (s : ℕ) (x : R) : G s R :=
  G.ofEntry fun r => if r.j.val = s then 0 else expTerm s r.step x

def column (s : ℕ) (P : R[X]) (x : R) : G s R :=
  G.ofEntry fun r => if r.j.val = s then jet s r.i.val P x else 0

theorem entry_block (x : R) (r : Root s) :
    entry (block s x) r = if r.j.val = s then 0 else expTerm s r.step x :=
  entry_ofEntry _ _

theorem entry_column (P : R[X]) (x : R) (r : Root s) :
    entry (column s P x) r = if r.j.val = s then jet s r.i.val P x else 0 :=
  entry_ofEntry _ _

theorem block_map (f : R →+* A) (s : ℕ) (x : R) :
    Unitriangular.map f (block s x) = block s (f x) := by
  apply entry_ext
  intro r
  simp only [entry_map, entry_block, apply_ite f, map_zero, expTerm, map_mul, map_pow, map_natCast]

theorem column_map (f : R →+* A) (s : ℕ) (P : R[X]) (x : R) :
    Unitriangular.map f (column s P x) = column s (P.map f) (f x) := by
  apply entry_ext
  intro r
  simp only [entry_map, entry_column, apply_ite f, map_zero, jet_map]

theorem mid_ne_last (r : Root s) (k : r.Mid) : k.val.val ≠ s := by
  have := k.property
  omega

@[simp] theorem block_zero (s : ℕ) : block s (0 : R) = 1 := by
  apply entry_ext
  intro r
  simp [entry_block, expTerm, zero_pow r.step_pos.ne']

theorem block_add (s : ℕ) (x z : R) : block s (x + z) = block s x * block s z := by
  apply entry_ext
  intro r
  rw [entry_mul]
  by_cases hj : r.j.val = s
  · simp [entry_block, hj]
  simp only [entry_block, hj, ite_false, Root.left_j, Root.right_j, mid_ne_last]
  rw [expTerm_add r.step_le, sum_range_succ, sum_range_step r, Nat.sub_zero,
    Nat.sub_self, expTerm_zero, expTerm_zero, one_mul, mul_one]
  rw [add_comm _ (expTerm s r.step x), ← add_assoc]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro k _
  rw [show r.step - (r.left k).step = (r.right k).step by
    have := r.step_add k
    omega]

theorem entry_column_mul (P : R[X]) (x : R) (g : G s R) (r : Root s) :
    entry (column s P x * g) r = entry (column s P x) r + entry g r := by
  rw [entry_mul, add_eq_left]
  exact Finset.sum_eq_zero fun k _ => by simp [entry_column, mid_ne_last]

@[simp] theorem column_zero (s : ℕ) (x : R) : column s (0 : R[X]) x = 1 := by
  apply entry_ext
  intro r
  simp [entry_column, jet]

theorem column_add (s : ℕ) (P Q : R[X]) (x : R) :
    column s (P + Q) x = column s P x * column s Q x := by
  apply entry_ext
  intro r
  rw [entry_column_mul]
  by_cases hj : r.j.val = s <;> simp [entry_column, hj, jet_add]

theorem column_neg (s : ℕ) (P : R[X]) (x : R) : column s (-P) x = (column s P x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← column_add, neg_add_cancel, column_zero]

theorem column_taylor (s : ℕ) (P : R[X]) (t x : R) :
    column s (taylor t P) x = column s P (x + t) := by
  apply entry_ext
  intro r
  simp only [entry_column, jet_taylor]

theorem entry_inv_column_mul (P : R[X]) (x : R) (g : G s R) (r : Root s) :
    entry ((column s P x)⁻¹ * g) r = entry g r - entry (column s P x) r := by
  rw [← column_neg, entry_column_mul, sub_eq_neg_add]
  by_cases hj : r.j.val = s <;> simp [entry_column, hj, jet]

theorem entry_block_column_of_lt (P : R[X]) (x z : R) (r : Root s) (hj : r.j.val ≠ s) :
    entry (block s z * column s P x) r = expTerm s r.step z := by
  simp [entry_mul, entry_block, entry_column, hj]

theorem entry_block_column_last (P : R[X]) (x z : R) (r : Root s) (hj : r.j.val = s) :
    entry (block s z * column s P x) r =
      ∑ k ∈ range r.step, expTerm s k z * jet s (r.i.val + k) P x := by
  rw [entry_mul, sum_range_step r]
  simp only [entry_block, entry_column, hj, ite_true, Root.left_j, Root.right_j,
    mid_ne_last, ite_false, zero_add, expTerm_zero, Nat.add_zero, one_mul, Root.right_i]
  apply congrArg (fun r₀ : R => jet s r.i.val P x + r₀)
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Root.step, Root.left_i, Root.left_j, Nat.add_sub_of_le (show r.i.val ≤ k.val.val
    from k.property.1.le)]

def mask (s : ℕ) (P : R[X]) (x : R) : G s R := block s x * column s P x

theorem mask_map (f : R →+* A) (s : ℕ) (P : R[X]) (x : R) :
    Unitriangular.map f (mask s P x) = mask s (P.map f) (f x) := by
  rw [mask, map_mul, column_map, block_map, mask]

@[simp] theorem mask_zero (s : ℕ) (P : R[X]) : mask s P 0 = column s P 0 := by
  rw [mask, block_zero, one_mul]

theorem mask_shift (s : ℕ) (P : R[X]) (x t : R) :
    mask s P (x + t) = block s t * mask s (taylor t P) x := by
  rw [mask, mask, column_taylor, ← mul_assoc, ← block_add, add_comm t x]

theorem mask_increment (s : ℕ) (P : R[X]) (x z : R) :
    (mask s P x)⁻¹ * mask s P (x + z) = (column s P x)⁻¹ *
      (block s z * column s P (x + z)) := by
  rw [mask, mask, mul_inv_rev, block_add, mul_assoc, mul_assoc (block s x),
    inv_mul_cancel_left]

theorem dvd_mask_increment (P : R[X]) (x z : R) (r : Root s) :
    z ^ r.step ∣ entry ((mask s P x)⁻¹ * mask s P (x + z)) r := by
  rw [mask_increment, entry_inv_column_mul, entry_column]
  by_cases hj : r.j.val = s
  · rw [ite_eq_left hj, entry_block_column_last P (x + z) z r hj,
      show r.step = s - r.i.val by rw [Root.step, hj]]
    exact jet_increment s r.i.val P x z
  · rw [ite_eq_right hj, sub_zero, entry_block_column_of_lt P (x + z) z r hj]
    exact dvd_mul_left _ _

section Endpoints

variable [NeZero s] {Q : R[X]} {x b : R}

theorem column_of_flat (h : ∀ i < s, (derivative^[i] Q).eval x = if i = 0 then b else 0) :
    column s Q x = central s ((-(s.factorial : R)) ^ (s-1) * b) := by
  apply entry_ext
  intro r
  have hlt : r.i.val < s := by have := r.lt; omega
  have htop : Root.top s = r ↔ r.i.val = 0 ∧ r.j.val = s := by
    simp only [Root.ext_iff, Root.top_i, Root.top_j, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    exact and_congr eq_comm eq_comm
  simp only [entry_column, entry_central, htop, jet, h _ hlt]
  by_cases hj : r.j.val = s
  · by_cases hi : r.i.val = 0 <;> simp [hj, hi]
  · simp [hj]

theorem mask_add_of_flat (P : R[X])
    (h : ∀ i < s, (derivative^[i] Q).eval x = if i = 0 then b else 0) :
    mask s (P + Q) x = central s ((-(s.factorial : R)) ^ (s-1) * b) * mask s P x := by
  rw [mask, column_add, ← mul_assoc, column_of_flat h, ← central_comm, mask]

omit [NeZero s] in
theorem flat_of_dvd (h : (X - C x) ^ s ∣ Q - C b) (i : ℕ) (hi : i < s) :
    (derivative^[i] Q).eval x = if i = 0 then b else 0 := by
  have hd := pow_sub_dvd_iterate_derivative_of_pow_dvd i h
  obtain ⟨u, hu⟩ := hd
  have heval := congrArg (Polynomial.eval x) hu
  rw [iterate_derivative_sub, eval_sub, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
    sub_self, zero_pow (Nat.sub_pos_of_lt hi).ne', zero_mul, sub_eq_zero] at heval
  rw [heval]
  by_cases hi0 : i = 0
  · simp [hi0]
  · simp [hi0, iterate_derivative_C (Nat.pos_of_ne_zero hi0)]

theorem mask_add_of_dvd (P : R[X]) (h : (X - C x) ^ s ∣ Q - C b) :
    mask s (P + Q) x = central s ((-(s.factorial : R)) ^ (s-1) * b) * mask s P x :=
  mask_add_of_flat P (flat_of_dvd h)

theorem mask_add_zero_of_dvd (P : R[X]) (h : X ^ s ∣ Q) :
    mask s (P + Q) 0 = mask s P 0 := by
  have h0 : (X - C (0 : R)) ^ s ∣ Q - C 0 := by simpa using h
  simpa using mask_add_of_dvd P h0

theorem mask_endpoints (P : R[X]) (h0 : X ^ s ∣ Q)
    (hx : (X - C x) ^ s ∣ Q - C b) :
    mask s (P + Q) 0 = mask s P 0 ∧
    mask s (P + Q) x = central s ((-(s.factorial : R)) ^ (s-1) * b) * mask s P x :=
  ⟨mask_add_zero_of_dvd P h0, mask_add_of_dvd P hx⟩

end Endpoints

end Consecutive.Gamma
end
end
end FileGammaGroup

-- Runs.Gamma
section FileGamma
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

variable {s t : ℕ} {R A : Type} [CommRing R] [CommRing A]

def curve (s : ℕ) (P : R[X]) : G s (Polynomial R) :=
  mask s (P.map C) X

theorem eval₂_curve (s : ℕ) (P : R[X]) (f : R →+* A) (x : A) :
    Unitriangular.map (eval₂RingHom f x) (curve s P) = mask s (P.map f) x := by
  rw [curve, mask_map, Polynomial.map_map]
  have he : (eval₂RingHom f x).comp C = f := by ext; simp
  rw [he, coe_eval₂RingHom, eval₂_X]

theorem eval_curve (s : ℕ) (P : R[X]) (x : R) :
    Unitriangular.map (evalRingHom x) (curve s P) = mask s P x := by
  rw [curve, mask_map, Polynomial.map_map]
  have he : (evalRingHom x).comp C = RingHom.id R := by ext; simp
  rw [he, map_id, coe_evalRingHom, eval_X]

theorem curve_map (s : ℕ) (P : R[X]) (f : R →+* A) :
    Unitriangular.map (mapRingHom f) (curve s P) = curve s (P.map f) := by
  simp only [curve, mask_map, Polynomial.map_map]
  have he : (mapRingHom f).comp C = C.comp f := by ext; simp
  rw [he, coe_mapRingHom, map_X]

theorem jet_X (s i : ℕ) (P : R[X]) :
    jet s i (P.map C) X =
      C ((-(s.factorial : R)) ^ (s-1-i)) * derivative^[i] P := by
  simp [jet, iterate_derivative_map, eval_map, eval₂_C_X]

theorem block_degree (r : Root s) :
    (entry (block s (X : R[X])) r).natDegree ≤ r.step := by
  rw [entry_block]
  split
  · simp
  · rw [expTerm, ← C_eq_natCast]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)

theorem column_degree (P : R[X]) (r : Root s) :
    (entry (column s (P.map C) X) r).natDegree ≤ P.natDegree := by
  rw [entry_column]
  split
  · rw [jet_X]
    exact (natDegree_C_mul_le _ _).trans
      ((natDegree_iterate_derivative P _).trans (Nat.sub_le ..))
  · simp

theorem curve_degree (P : R[X]) (r : Root s) :
    (entry (curve s P) r).natDegree ≤ P.natDegree + s := by
  rw [curve, mask, entry_mul]
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact (block_degree r).trans (r.step_le.trans (Nat.le_add_left ..))
    · exact (column_degree P r).trans (Nat.le_add_right ..)
  · apply natDegree_sum_le_of_forall_le
    intro k _
    apply natDegree_mul_le.trans
    rw [add_comm P.natDegree]
    exact Nat.add_le_add ((block_degree (r.left k)).trans (r.left k).step_le)
      (column_degree P (r.right k))

theorem jump_le_step (S : Shape s t) (r : Root s) : S.jump r ≤ r.step := by
  have hr := r.lt
  have hi : r.i.val < s := by omega
  let i : Fin s := ⟨r.i.val, hi⟩
  by_cases hs : r.j.val = r.i.val + 1
  · have heq : r = Root.simple i := Root.ext (Fin.ext rfl) (Fin.ext hs)
    rw [heq, Root.step_simple]
    exact S.jump_simple i
  · let k : r.Mid := ⟨i.succ, by simp only [Fin.lt_def, i, Fin.val_succ]; omega⟩
    rw [← S.jump_add r k, ← r.step_add k]
    exact Nat.add_le_add (jump_le_step S (r.left k)) (jump_le_step S (r.right k))
termination_by r.step
decreasing_by
  · exact r.step_left_lt k
  · exact r.step_right_lt k

theorem horizontal (S : Shape s t) (P : R[X]) {D : ℕ}
    (hD : 0 < D) (hdeg : P.natDegree + s ≤ D) :
    Horizontal S (curve s P) D where
  pos := hD
  deg r := (curve_degree P r).trans hdeg
  dvd f x z r := by
    rw [eval₂_curve, eval₂_curve]
    exact (pow_dvd_pow z (jump_le_step S r)).trans (dvd_mask_increment _ x z r)

theorem horizontal_of_degree [NeZero s] (S : Shape s t) (P : R[X]) {N : ℕ}
    (hP : P.natDegree ≤ N) : Horizontal S (curve s P) (N + s) :=
  horizontal S P ((NeZero.pos s).trans_le (Nat.le_add_left ..)) (Nat.add_le_add_right hP s)

end Consecutive.Gamma
end
end
end FileGamma

-- Runs.GammaOffsets
section FileGammaOffsets
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder

variable {s : ℕ} {R A : Type} [CommRing R] [CommRing A]

def offset (Q : R[X]) (t : R) (P : R[X]) : R[X] := taylor t (P + Q) - Q

@[simp] theorem offset_add (Q : R[X]) (t : R) (P : R[X]) :
    offset Q t P + Q = taylor t (P + Q) := sub_add_cancel _ _

@[simp] theorem offset_zero (Q P : R[X]) : offset Q 0 P = P := by
  simp [offset]

theorem offset_comp (Q P : R[X]) (u t : R) :
    offset Q u (offset Q t P) = offset Q (u + t) P := by
  simp [offset, taylor_taylor]

theorem offset_degree {P Q : R[X]} {N : ℕ} (t : R) (hP : P.natDegree ≤ N)
    (hQ : Q.natDegree ≤ N) : (offset Q t P).natDegree ≤ N := by
  unfold offset
  apply (natDegree_sub_le _ _).trans
  apply max_le _ hQ
  rw [natDegree_taylor]
  exact natDegree_add_le_of_degree_le hP hQ

theorem offset_map (Q P : R[X]) (t : R) (f : R →+* A) :
    (offset Q t P).map f = offset (Q.map f) (f t) (P.map f) := by
  simp [offset]

def offsetEquiv (Q : R[X]) (t : R) : R[X] ≃ R[X] where
  toFun := offset Q t
  invFun := offset Q (-t)
  left_inv P := by simp [offset_comp]
  right_inv P := by simp [offset_comp]

def nodeEquiv (s : ℕ) (Q : R[X]) (t : R) : G s R × R[X] ≃ G s R × R[X] :=
  (Equiv.mulRight (block s t)).prodCongr (offsetEquiv Q t)

theorem node_identity (h : G s R) (Q P : R[X]) (t x : R) :
    h * mask s (P + Q) (x + t) =
      (h * block s t) * mask s (offset Q t P + Q) x := by
  rw [mask_shift, offset_add, mul_assoc]

theorem node_map_identity (f : R →+* A) (h : G s R) (Q P : R[X]) (t : R) (x : A) :
    Unitriangular.map f h * mask s ((P + Q).map f) (x + f t) =
      Unitriangular.map f (h * block s t) *
        mask s ((offset Q t P + Q).map f) x := by
  rw [Polynomial.map_add, Polynomial.map_add, offset_map, map_mul, block_map, node_identity]

theorem signed_endpoints [NeZero s] (f : ℤ →+* R) (P : ℤ[X]) {Q : ℤ[X]}
    {x Y y : R} {D₀ : ℕ} (h0 : X ^ s ∣ Q)
    (hx : (X - C x) ^ s ∣ Q.map f - C ((-1 : R) ^ (s-1) * D₀ * (Y - y))) :
    mask s ((P + Q).map f) 0 = mask s (P.map f) 0 ∧
    mask s ((P + Q).map f) x =
      central s ((D₀ : R) * (s.factorial : R) ^ (s-1) * (Y-y)) * mask s (P.map f) x := by
  have h0' : (X : R[X]) ^ s ∣ Q.map f := by
    simpa using map_dvd (mapRingHom f) h0
  have heq : (-(s.factorial : R)) ^ (s-1) * ((-1 : R) ^ (s-1) * D₀ * (Y-y)) =
      D₀ * (s.factorial : R) ^ (s-1) * (Y-y) := by
    calc
      _ = ((-(s.factorial : R)) ^ (s-1) * (-1 : R) ^ (s-1)) * D₀ * (Y-y) := by ring
      _ = _ := by rw [← mul_pow, neg_mul_neg, mul_one]; ring
  rw [Polynomial.map_add, ← heq]
  exact mask_endpoints (P.map f) h0' hx

theorem derivative_jet_cancel {i : ℕ} (h : i+1 < s) (P : R[X]) :
    derivative (jet s i (P.map C) X) +
      C (s.factorial : R) * jet s (i+1) (P.map C) X = 0 := by
  rw [jet_X, derivative_C_mul, jet_X, Function.iterate_succ_apply',
    show s - 1 - i = s - 1 - (i+1) + 1 by omega, pow_succ, map_mul, map_neg]
  ring

theorem derivative_jet_last [NeZero s] (P : R[X]) :
    derivative (jet s (s-1) (P.map C) X) = derivative^[s] P := by
  rw [jet_X, Nat.sub_self, pow_zero, C_1, one_mul,
    ← Function.iterate_succ_apply' (derivative : R[X] → R[X]) (s-1) P]
  rw [show (s - 1).succ = s by have := NeZero.pos s; omega]

end Consecutive.Gamma
end
end
end FileGammaOffsets

-- Runs.GammaNodes
section FileGammaNodes
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport NumberField
open OAI.NumberTheory.ABC.Transport (Match EvenFibers)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {δ ε : ℝ}

theorem match_pairs {B C : Type} {h h' : ι → B} {p p' : κ → C}
    (hh : Match h h' δ) (hp : Match p p' ε) :
    Match (fun a : ι × κ => (h a.1, p a.2)) (fun a => (h' a.1, p' a.2)) (δ + ε) := by
  classical
  obtain ⟨e, he⟩ := hh
  obtain ⟨f, hf⟩ := hp
  let b (i : ι) := h i ≠ h' (e i)
  let c (k : κ) := p k ≠ p' (f k)
  let B' := {i // b i}
  let C' := {k // c k}
  refine ⟨e.prodCongr f, ?_⟩
  have hinj : Nat.card {a : ι × κ //
        (h a.1, p a.2) ≠ (h' ((e.prodCongr f) a).1, p' ((e.prodCongr f) a).2)} ≤
      Nat.card {a : ι × κ // b a.1 ∨ c a.2} := by
    apply Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
    intro a ha
    by_contra! hn
    exact ha (Prod.ext (not_ne_iff.mp hn.1) (not_ne_iff.mp hn.2))
  have hb : Nat.card {a : ι × κ // b a.1 ∨ c a.2} ≤
      Nat.card (B' × κ) + Nat.card (ι × C') := by
    let ef : {a : ι × κ // b a.1} ≃ B' × κ :=
      ⟨fun a => (⟨a.val.1, a.property⟩, a.val.2), fun a => ⟨(a.1.val,a.2), a.1.property⟩,
        fun _ => rfl, fun _ => rfl⟩
    let eg : {a : ι × κ // c a.2} ≃ ι × C' :=
      ⟨fun a => (a.val.1, ⟨a.val.2, a.property⟩), fun a => ⟨(a.1,a.2.val), a.2.property⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [← Nat.card_congr ef, ← Nat.card_congr eg]
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_or (fun a : ι × κ => b a.1) (fun a => c a.2)
  apply (Nat.cast_le.mpr (hinj.trans hb)).trans
  rw [Nat.cast_add, Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul,
    Nat.card_eq_fintype_card (α := ι), Nat.card_eq_fintype_card (α := κ),
    Fintype.card_prod, Nat.cast_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (Fintype.card κ)))
    (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (Fintype.card ι)))).trans (le_of_eq (by ring))

variable {s m ν : ℕ} {R : Type} [CommRing R]

def labels (h : ι → G s ℤ) (p : κ → ℤ[X]) (a : ι × κ) : G s ℤ × ℤ[X] :=
  (h a.1, p a.2)

def realize (f : ℤ →+* R) (Q : ℤ[X]) (x : R) (a : G s ℤ × ℤ[X]) : G s R :=
  Unitriangular.map f a.1 * mask s ((a.2 + Q).map f) x

def points (f : ℤ →+* R) (h : ι → G s ℤ) (p : κ → ℤ[X]) (Q : ℤ[X]) (x : R) :
    ι × κ → G s R := realize f Q x ∘ labels h p

theorem nodeEquiv_apply (Q : ℤ[X]) (t : ℤ) (a : G s ℤ × ℤ[X]) :
    nodeEquiv s Q t a = (a.1 * block s t, offset Q t a.2) := rfl

omit [Fintype ι] [Fintype κ] in
theorem points_node (f : ℤ →+* R) (Q : ℤ[X]) (h : ι → G s ℤ) (p : κ → ℤ[X])
    (j : ℕ) (x : R) :
    points f h p Q (x + j) =
      realize f Q x ∘ (nodeEquiv s Q (j : ℤ)) ∘ labels h p := by
  funext a
  simp only [points, realize, Function.comp_apply, nodeEquiv_apply, labels]
  simpa only [map_natCast] using node_map_identity f (h a.1) Q (p a.2) (j : ℤ) x

theorem node_match {h : ι → G s ℤ} {p : κ → ℤ[X]} {Q : ℤ[X]} {j : ℕ}
    (hh : Match (fun i => h i * block s (j : ℤ)) h δ)
    (hp : Match (fun k => offset Q (j : ℤ) (p k)) p ε) :
    Match ((nodeEquiv s Q (j : ℤ)) ∘ labels h p) (labels h p) (δ + ε) := by
  have hm := match_pairs hh hp
  unfold labels
  simpa only [Function.comp_def, nodeEquiv_apply] using hm

theorem simultaneous_node_match (f : ℤ →+* R) {h : ι → G s ℤ} {p : κ → ℤ[X]}
    {Q : ℤ[X]} {j : ℕ} (hm : Match ((nodeEquiv s Q (j : ℤ)) ∘ labels h p) (labels h p) δ) :
    ∃ e : Equiv.Perm (ι × κ), (Nat.card {a //
      ∃ x : R, points f h p Q (x + j) a ≠ points f h p Q x (e a)} : ℝ) ≤
        δ * Fintype.card (ι × κ) := by
  obtain ⟨e, he⟩ := hm
  refine ⟨e, (Nat.cast_le.mpr ?_).trans he⟩
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  rintro a ⟨x, hne⟩ ha
  rw [points_node] at hne
  exact hne (congrArg (realize f Q x) ha)

end Consecutive.Gamma
end
end
end FileGammaNodes

-- Runs.GammaSweep
section FileGammaSweep
section
noncomputable section

namespace Consecutive.Gamma

open Polynomial NumberField OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (Match EvenFibers)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {s t m ν : ℕ}
    {R : Type} [CommRing R] {K : Type} [Field K] [Algebra (𝓞 K) R]
    [NeZero t] {P : Family s t} {δ ε cost loss : ℝ}

theorem ride_columns {x y : ι × κ → G s R}
    (h : ∀ k, Ride K P (fun i => x (i,k)) (fun i => y (i,k)) cost loss) :
    Ride K P x y cost loss := by
  have swapped : Ride K P (x ∘ Prod.swap) (y ∘ Prod.swap) cost loss := Ride.batch h
  exact swapped.reindex (Equiv.prodComm ι κ)

def samples (m ν : ℕ) (f : ℤ →+* R) (h : ι → G s ℤ) (p : κ → ℤ[X])
    (Q : ℤ[X]) (x : R) (a : (ι × κ) × Fin m × Fin ν) : G s R :=
  points f h p Q (x + a.2.1.val) a.1

def repeated (m ν : ℕ) (g : ι × κ → G s R) : (ι × κ) × Fin m × Fin ν → G s R :=
  g ∘ Prod.fst

variable {h : ι → G s ℤ} {p : κ → ℤ[X]} {Q : ℤ[X]}

theorem insert_nodes (f : ℤ →+* R) (x : R)
    (hm : ∀ j : Fin m,
      Match (nodeEquiv s Q (j.val : ℤ) ∘ labels h p) (labels h p) δ) :
    Ride K P (repeated m ν (points f h p Q x)) (samples m ν f h p Q x) 0 δ := by
  apply ride_columns
  intro j
  apply Ride.of_match
  change Match (points f h p Q x) (points f h p Q (x + j.1.val)) δ
  rw [points_node]
  exact ((hm j.1).map (realize f Q x)).symm

theorem along_nodes (f : ℤ →+* R) (η : R) (h : ι → G s ℤ)
    (lines : ∀ k, Ride K P
      (fun j : Fin m × Fin ν => mask s ((p k + Q).map f) (j.1.val : R))
      (fun j => mask s ((p k + Q).map f) (η + j.1.val)) cost loss) :
    Ride K P (samples m ν f h p Q 0) (samples m ν f h p Q η) cost loss := by
  apply Ride.batch
  intro a
  simpa only [samples, zero_add, points, Function.comp_apply, labels, realize] using
    (lines a.2).leftTranslate (Unitriangular.map f (h a.1))

theorem sweep (f : ℤ →+* R) (η : R)
    (hm : ∀ j : Fin m,
      Match (nodeEquiv s Q (j.val : ℤ) ∘ labels h p) (labels h p) δ)
    (lines : ∀ k, Ride K P
      (fun j : Fin m × Fin ν => mask s ((p k + Q).map f) (j.1.val : R))
      (fun j => mask s ((p k + Q).map f) (η + j.1.val)) cost loss) :
    Ride K P (repeated m ν (points f h p Q 0)) (repeated m ν (points f h p Q η))
      cost (2 * δ + loss) := by
  have along := along_nodes f η h lines
  have r := ((insert_nodes f 0 hm).trans along).trans (insert_nodes f η hm).symm
  exact r.mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem insert_initial (f : ℤ →+* R)
    (hm : ∀ k, Match (fun i => h i * mask s (p k) 0) h ε) :
    Ride K P (repeated m ν (fun a : ι × κ => Unitriangular.map f (h a.1)))
      (repeated m ν (points f h p 0 0)) 0 ε := by
  apply Ride.pullback (f := Prod.fst) _ EvenFibers.fst
  apply ride_columns
  intro k
  apply Ride.of_match
  simpa only [points, Function.comp_apply, realize, labels, add_zero, map_mul, mask_map, map_zero]
    using ((hm k).map (Unitriangular.map f)).symm

variable [NeZero s] {η b : R}

omit [Fintype ι] [Fintype κ] in
theorem points_endpoints (f : ℤ →+* R) (h : ι → G s ℤ) (p : κ → ℤ[X])
    (h0 : X ^ s ∣ Q) (hx : (X - C η) ^ s ∣ Q.map f - C b) :
    points f h p Q 0 = points f h p 0 0 ∧
    points f h p Q η = fun a => central s ((-(s.factorial : R)) ^ (s-1) * b) *
      points f h p 0 η a := by
  have h0' : (X : R[X]) ^ s ∣ Q.map f := by simpa using map_dvd (mapRingHom f) h0
  constructor
  · funext a
    simp only [points, Function.comp_apply, realize, labels, add_zero, Polynomial.map_add,
      mask_add_zero_of_dvd _ h0']
  · funext a
    simp only [points, Function.comp_apply, realize, labels, add_zero, Polynomial.map_add,
      mask_add_of_dvd _ hx, ← mul_assoc, central_comm s _ (Unitriangular.map f (h a.1))]

theorem shuttle_of_sweeps [Nonempty ι] [Nonempty κ] [NeZero m] [NeZero ν]
    (f : ℤ →+* R) (h0 : X ^ s ∣ Q) (hx : (X - C η) ^ s ∣ Q.map f - C b)
    (hm : ∀ k, Match (fun i => h i * mask s (p k) 0) h ε)
    (viaQ : Ride K P (repeated m ν (points f h p Q 0))
      (repeated m ν (points f h p Q η)) cost loss)
    (via0 : Ride K P (repeated m ν (points f h p 0 0))
      (repeated m ν (points f h p 0 η)) cost loss) :
    Shuttle K P (fun i => Unitriangular.map f (h i))
      (fun i => central s ((-(s.factorial : R)) ^ (s-1) * b) * Unitriangular.map f (h i))
      (2 * cost) (2 * ε + 2 * loss) (Fintype.card ((ι × κ) × Fin m × Fin ν)) := by
  obtain ⟨e0, eη⟩ := points_endpoints f h p h0 hx
  rw [e0, eη] at viaQ
  have first : Ride K P (repeated m ν (fun a : ι × κ => Unitriangular.map f (h a.1)))
      (repeated m ν (points f h p 0 0)) 0 ε := insert_initial f hm
  have back := (first.trans via0).symm.leftTranslate
    (central s ((-(s.factorial : R)) ^ (s-1) * b))
  have all := (first.trans viaQ).trans back
  have even : EvenFibers (fun a : (ι × κ) × Fin m × Fin ν => a.1.1) :=
    EvenFibers.fst.comp EvenFibers.fst
  exact Shuttle.of_ride even even (all.mono (le_of_eq (by ring)) (le_of_eq (by ring)))

end Consecutive.Gamma
end
end
end FileGammaSweep

-- Runs.GammaFixed
section FileGammaFixed
section
noncomputable section

namespace Consecutive.Gamma.Correction

open NumberField Matrix OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

variable {s t M : ℕ} [NeZero t] {K R : Type} [Field K] [CommRing R] [Algebra (𝓞 K) R]
    {ι κ : Type} [Fintype ι] [Fintype κ]

def FixedTrip (φ : 𝓞 K →+* ZMod M) (P : Family s t) (x y : ι → G s R) (h δ : ℝ) : Prop :=
  ∃ U, Good K P x y U h δ ∧ ∀ [DecidableEq ι], U.map φ = 1

structure FixedRide (φ : 𝓞 K →+* ZMod M) (P : Family s t) (x y : ι → G s R) (h δ : ℝ) :
    Prop where
  forward : FixedTrip φ P x y h δ
  backward : FixedTrip φ P y x h δ

variable {φ : 𝓞 K →+* ZMod M} {P : Family s t} {x y z : ι → G s R} {h h' δ δ' : ℝ}

namespace FixedTrip

theorem mk [i : DecidableEq ι] {U : Matrix ι ι (𝓞 K)}
    (hg : Good K P x y U h δ) (he : U.map φ = 1) : FixedTrip φ P x y h δ := by
  refine ⟨U, hg, ?_⟩
  intro i'
  obtain rfl : i' = i := Subsingleton.elim _ _
  exact he

theorem trip (r : FixedTrip φ P x y h δ) : Trip K P x y h δ := by
  obtain ⟨U, hg, _⟩ := r
  exact ⟨U, hg⟩

theorem mono (r : FixedTrip φ P x y h δ) (hh : h ≤ h') (hd : δ ≤ δ') :
    FixedTrip φ P x y h' δ' := by
  obtain ⟨U, hg, he⟩ := r
  exact ⟨U, hg.mono hh hd, he⟩

theorem trans (r : FixedTrip φ P x y h δ) (r' : FixedTrip φ P y z h' δ') :
    FixedTrip φ P x z (h + h') (δ + δ') := by
  classical
  obtain ⟨U, hu, he⟩ := r
  obtain ⟨V, hv, hf⟩ := r'
  exact mk (hu.trans hv) (by rw [Matrix.map_mul, hf, he, one_mul])

theorem reindex (r : FixedTrip φ P x y h δ) (e : κ ≃ ι) :
    FixedTrip φ P (x ∘ e) (y ∘ e) h δ := by
  classical
  obtain ⟨U, hu, he⟩ := r
  apply mk (hu.reindex e e)
  change (U.map φ).submatrix e e = 1
  rw [he, Matrix.submatrix_one_equiv]

theorem translate (r : FixedTrip φ P x y h δ) (g : G s R) :
    FixedTrip φ P (g * x ·) (g * y ·) h δ := by
  obtain ⟨U, hu, he⟩ := r
  exact ⟨U, hu.leftTranslate g, he⟩

theorem columns {u v : ι × κ → G s R}
    (r : ∀ k, FixedTrip φ P (fun i => u (i,k)) (fun i => v (i,k)) h δ) :
    FixedTrip φ P u v h δ := by
  classical
  choose U hu he using r
  apply mk (Good.blockDiagonal hu)
  rw [Matrix.blockDiagonal_map _ _ (map_zero _)]
  have eq : (fun k => (U k).map φ) = (1 : κ → Matrix ι ι (ZMod M)) := funext fun k => he k
  rw [eq, Matrix.blockDiagonal_one]

theorem batch {u v : ι × κ → G s R}
    (r : ∀ i, FixedTrip φ P (fun k => u (i,k)) (fun k => v (i,k)) h δ) :
    FixedTrip φ P u v h δ := by
  have swapped : FixedTrip φ P (u ∘ Prod.swap) (v ∘ Prod.swap) h δ := columns r
  exact swapped.reindex (Equiv.prodComm _ _)

theorem agree (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ δ * Fintype.card ι) :
    FixedTrip φ P x y 0 δ := by
  classical
  exact mk (Good.one P hxy) (Matrix.map_one _ (map_zero _) (map_one _))

end FixedTrip

namespace FixedRide

theorem ride (r : FixedRide φ P x y h δ) : Ride K P x y h δ :=
  ⟨r.forward.trip, r.backward.trip⟩

theorem mono (r : FixedRide φ P x y h δ) (hh : h ≤ h') (hd : δ ≤ δ') :
    FixedRide φ P x y h' δ' :=
  ⟨r.forward.mono hh hd, r.backward.mono hh hd⟩

theorem symm (r : FixedRide φ P x y h δ) : FixedRide φ P y x h δ :=
  ⟨r.backward, r.forward⟩

theorem trans (r : FixedRide φ P x y h δ) (r' : FixedRide φ P y z h' δ') :
    FixedRide φ P x z (h + h') (δ + δ') := by
  refine ⟨r.forward.trans r'.forward, ?_⟩
  rw [add_comm h, add_comm δ]
  exact r'.backward.trans r.backward

theorem reindex (r : FixedRide φ P x y h δ) (e : κ ≃ ι) :
    FixedRide φ P (x ∘ e) (y ∘ e) h δ :=
  ⟨r.forward.reindex e, r.backward.reindex e⟩

theorem translate (r : FixedRide φ P x y h δ) (g : G s R) :
    FixedRide φ P (g * x ·) (g * y ·) h δ :=
  ⟨r.forward.translate g, r.backward.translate g⟩

theorem columns {u v : ι × κ → G s R}
    (r : ∀ k, FixedRide φ P (fun i => u (i,k)) (fun i => v (i,k)) h δ) :
    FixedRide φ P u v h δ :=
  ⟨FixedTrip.columns (fun k => (r k).forward), FixedTrip.columns (fun k => (r k).backward)⟩

theorem batch {u v : ι × κ → G s R}
    (r : ∀ i, FixedRide φ P (fun k => u (i,k)) (fun k => v (i,k)) h δ) :
    FixedRide φ P u v h δ :=
  ⟨FixedTrip.batch (fun i => (r i).forward), FixedTrip.batch (fun i => (r i).backward)⟩

theorem agree (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ δ * Fintype.card ι) :
    FixedRide φ P x y 0 δ := by
  refine ⟨FixedTrip.agree hxy, FixedTrip.agree ?_⟩
  simpa only [ne_comm (a := y _)] using hxy

end FixedRide

end Consecutive.Gamma.Correction
end
end
end FileGammaFixed

-- Runs.GammaMix
section FileGammaMix
section
noncomputable section

namespace Consecutive.Gamma.Correction

open Polynomial Finset OAI.NumberTheory.ABC.Transport.Hermite

variable {m ν b M ℓ : ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem finite_taylor (Q : R[X]) {z : R} (hz : z ^ b = 0) {i : ℕ} (hi : i+b ≤ ν) :
    (∑ k : Fin ν, z ^ (k.val-i) * (k.val.choose i : R) * Q.coeff k.val) =
       (taylor z Q).coeff i := by
  have hd : Q.natDegree < ν + (Q.natDegree + 1) := by omega
  conv_rhs => rw [Q.as_sum_range_C_mul_X_pow' hd]
  simp only [map_sum, taylor_mul, taylor_C, taylor_X_pow, finsetSum_coeff, coeff_C_mul,
    coeff_X_add_C_pow]
  rw [sum_range_add, sum_eq_zero (s := range (Q.natDegree + 1)), add_zero]
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · intro k _
    rw [show ν + k - i = b + (ν + k - i - b) by omega, pow_add, hz]
    simp

def mix (z : R) : Matrix (Slot m ν) (Slot m ν) R :=
  Matrix.of fun i j => if i.1 = j.1 then
    (-z) ^ (j.2.val-i.2.val) * (j.2.val.choose i.2.val : R) else 0

theorem mix_off (z : R) (i j : Slot m ν) (h : i.1 ≠ j.1) : mix z i j = 0 := by
  simp [mix, h]

theorem mix_low {z : R} (hz : z ^ b = 0) (i j : Slot m ν) (hi : i.2.val + b ≤ ν) :
    (mix (m := m) (ν := ν) z * matrix (m := m) (ν := ν) z) i j = matrix (0 : R) i j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem i.1 (mem_univ _) ?_]
  · have hn : (-z) ^ b = 0 := by rw [neg_pow, hz, mul_zero]
    simp only [mix, Matrix.of_apply, ite_true, matrix, sample_apply]
    rw [finite_taylor _ hn hi, taylor_taylor, neg_add_cancel_left, zero_add]
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro n _
    simp [mix, hk.symm]

theorem basis_unit [Fact ℓ.Prime] (hl : m ≤ ℓ) (hb : 0 < b) :
    IsUnit (matrix (m := m) (ν := ν) (0 : ZMod (ℓ ^ b))).det := by
  let φ := ZMod.castHom (dvd_pow_self ℓ hb.ne') (ZMod ℓ)
  let d := (matrix (m := m) (ν := ν) (0 : ZMod (ℓ^b))).det
  have hn : φ d ≠ 0 := by
    unfold d
    rw [φ.map_det]
    change ((matrix (m := m) (ν := ν) (0 : ZMod (ℓ^b))).map φ).det ≠ 0
    rw [matrix_map, map_zero]
    have hinj : Function.Injective (fun i : Fin m => (i.val : ZMod ℓ)) :=
      fun i j e => Fin.ext
        (CharP.natCast_injOn_Iio _ ℓ (i.isLt.trans_le hl) (j.isLt.trans_le hl) e)
    exact det_ne_zero hinj 0
  have hd : (d.val : ZMod (ℓ^b)) = d := ZMod.natCast_zmod_val _
  change IsUnit d
  rw [← hd, ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : ℓ.Prime) hb]
  intro h
  apply hn
  rw [← hd, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr h

theorem inv_off {U : Matrix (Slot m ν) (Slot m ν) R} (hU : IsUnit U.det)
    (hoff : ∀ i j : Slot m ν, i.1 ≠ j.1 → U i j = 0)
    (i j : Slot m ν) (h : i.1 ≠ j.1) : U⁻¹ i j = 0 := by
  let d : Slot m ν → R := fun k => if i.1 = k.1 then 1 else 0
  let D := Matrix.diagonal d
  have hc : D * U = U * D := by
    ext k l
    rw [show D = _ from rfl, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases he : k.1 = l.1
    · simp only [d, he, mul_comm]
    · rw [hoff _ _ he, zero_mul, mul_zero]
  have hc' : D * U⁻¹ = U⁻¹ * D := by
    calc
      _ = (U⁻¹ * U) * (D * U⁻¹) := by rw [Matrix.nonsing_inv_mul _ hU, one_mul]
      _ = U⁻¹ * ((U * D) * U⁻¹) := by simp only [mul_assoc]
      _ = U⁻¹ * D := by rw [← hc, mul_assoc D, Matrix.mul_nonsing_inv _ hU, mul_one]
  have he := congrArg (fun A : Matrix (Slot m ν) (Slot m ν) R => A i j) hc'
  simpa [D, Matrix.diagonal_mul, Matrix.mul_diagonal, d, h] using he

end Consecutive.Gamma.Correction
end
end
end FileGammaMix

-- Runs.GammaCorrect
section FileGammaCorrect
section
noncomputable section

namespace Consecutive.Gamma.Correction

open OAI.NumberTheory.ABC.Transport.Hermite

variable {m ν b M ℓ : ℕ} {R S : Type} [CommRing R] [CommRing S]

def NodeLocal (U : Matrix (Slot m ν) (Slot m ν) R) : Prop :=
  ∀ i j : Slot m ν, i.1 ≠ j.1 → U i j = 0

theorem NodeLocal.map {U : Matrix (Slot m ν) (Slot m ν) R} (h : NodeLocal U)
    (f : R →+* S) : NodeLocal (U.map f) := by
  intro i j hij
  rw [Matrix.map_apply, h i j hij, map_zero]

def liftMatrix (R : Type) [CommRing R] (U : Matrix (Slot m ν) (Slot m ν) (ZMod M)) :
    Matrix (Slot m ν) (Slot m ν) R :=
  U.map fun z => (z.val : R)

theorem NodeLocal.lift {U : Matrix (Slot m ν) (Slot m ν) (ZMod M)}
    (h : NodeLocal U) (R : Type) [CommRing R] : NodeLocal (liftMatrix R U) := by
  intro i j hij
  simp [liftMatrix, h i j hij]

theorem lift_map [NeZero M] (φ : R →+* ZMod M)
    (U : Matrix (Slot m ν) (Slot m ν) (ZMod M)) :
    (liftMatrix R U).map φ = U := by
  ext i j
  simp [liftMatrix]

def normalize (R : Type) [CommRing R] (M : ℕ) : Matrix (Slot m ν) (Slot m ν) R :=
  liftMatrix R (matrix (m := m) (ν := ν) (0 : ZMod M))⁻¹

theorem normalize_local (hunit : IsUnit (matrix (m := m) (ν := ν) (0 : ZMod M)).det) :
    NodeLocal (normalize (m := m) (ν := ν) R M) :=
  NodeLocal.lift (inv_off hunit (fun i j h => fundamental_off i j h)) R

def mixed (φ : R →+* ZMod M) (x : R) : Matrix (Slot m ν) (Slot m ν) R :=
  liftMatrix R (mix (m := m) (ν := ν) (φ x)) *
    matrix (m := m) (ν := ν) x * normalize (m := m) (ν := ν) R M

def patch (b : ℕ) (U : Matrix (Slot m ν) (Slot m ν) R) : Matrix (Slot m ν) (Slot m ν) R :=
  Matrix.of fun i j => if i.2.val + b ≤ ν then U i j else (1 : Matrix _ _ R) i j

def corrected (m ν b : ℕ) (φ : R →+* ZMod M) (x : R) : Matrix (Slot m ν) (Slot m ν) R :=
  patch b (mixed φ x)

theorem mixed_low [NeZero M] (φ : R →+* ZMod M) {x : R} (hx : (φ x)^b = 0)
    (hunit : IsUnit (matrix (m := m) (ν := ν) (0 : ZMod M)).det)
    (i j : Slot m ν) (hi : i.2.val + b ≤ ν) :
    ((mixed (m := m) (ν := ν) φ x).map φ) i j = (1 : Matrix _ _ (ZMod M)) i j := by
  rw [mixed, normalize, Matrix.map_mul, Matrix.map_mul, lift_map, lift_map, matrix_map]
  have heq := Matrix.mul_nonsing_inv _ hunit
  conv_rhs => rw [← heq]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg (· * _) (mix_low hx i k hi)

theorem corrected_map [NeZero M] (φ : R →+* ZMod M) {x : R} (hx : (φ x)^b = 0)
    (hunit : IsUnit (matrix (m := m) (ν := ν) (0 : ZMod M)).det) :
    (corrected m ν b φ x).map φ = 1 := by
  ext i j
  rw [corrected, patch, Matrix.map_apply, Matrix.of_apply]
  split
  · exact mixed_low φ hx hunit i j ‹_›
  · simp [Matrix.one_apply, apply_ite φ]

theorem corrected_det [NeZero M] [Nontrivial (ZMod M)] (φ : R →+* ZMod M)
    {x : R} (hx : (φ x)^b = 0)
    (hunit : IsUnit (matrix (m := m) (ν := ν) (0 : ZMod M)).det) :
    (corrected m ν b φ x).det ≠ 0 := by
  intro h
  have he := congrArg φ h
  rw [φ.map_det, map_zero] at he
  change ((corrected m ν b φ x).map φ).det = 0 at he
  rw [corrected_map φ hx hunit, Matrix.det_one] at he
  exact one_ne_zero he

end Consecutive.Gamma.Correction
end
end
end FileGammaCorrect

-- Runs.GammaRealize
section FileGammaRealize
section
namespace Consecutive.Gamma

open OAI.NumberTheory.ABC.Decoder
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

def fullFlag (s : ℕ) : Shape s s := ⟨id, monotone_id, Function.surjective_id⟩

@[simp] theorem jump_fullFlag {s : ℕ} (u : Root s) : (fullFlag s).jump u = u.step := rfl

theorem realize_packets {s t q : ℕ} [NeZero s] [NeZero t] (S : Shape s t) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/4) (hq : s^3 ≤ q) :
    ∃ P : Families s t, P.Strong S a q ∧ ∀ (p : ℕ) [Fact p.Prime], Robust (P p) a q := by
  have make (p : ℕ) [Fact p.Prime] :
      ∃ P : Packet (Reduct s t p) p, Supports S P a q ∧ Robust P a q := by
    obtain ⟨o⟩ := NormalForm.nonempty_orbit p S
    obtain ⟨fr, hfr⟩ := frame_realize o q a hq ha ha'
    exact ⟨_, hfr, fr.robust ha.le (ha'.trans (by norm_num))⟩
  exact ⟨fun p _ => (make p).choose, fun p _ => (make p).choose_spec.1,
    fun p _ => (make p).choose_spec.2⟩

end Consecutive.Gamma
end
end FileGammaRealize
