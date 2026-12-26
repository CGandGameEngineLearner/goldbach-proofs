import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import Conjectures.Erdos.P388.Part054
import Conjectures.Erdos.P388.Part057
import Conjectures.Erdos.P388.Part075
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.AdjoinRoot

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

-- Runs.FibreSelection
section FileFibreSelection
section
namespace Consecutive.Fibre

open Real Filter Finset

lemma half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h₁ := Nat.lt_floor_add_one x
  have h₂ : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hx
  linarith

theorem simPrimes_spec {x : ℝ} (hx : 0 ≤ x) {D ℓ : ℕ} (h : ℓ ∈ simPrimes ⌊x⌋₊ D) :
    ℓ.Prime ∧ x < ℓ ∧ (ℓ : ℝ) ≤ 2 * x ∧ ¬ ℓ ∣ D := by
  obtain ⟨hp, hl, hu, hD⟩ := mem_simPrimes.mp h
  refine ⟨hp, ?_, ?_, hD⟩
  · apply (Nat.lt_floor_add_one x).trans_le
    exact_mod_cast hl
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num : (0 : ℝ) ≤ 2))
    exact_mod_cast hu

theorem eventually_prime_mass {A B C : ℝ} (hA : 0 < A)
    (hsize : B + C ≤ log 4 / 24 * A) :
    ∀ᶠ H : ℝ in atTop, ∀ D : ℕ, 0 < D → log D ≤ C * H →
      B * H ≤ (simPrimes ⌊A * H⌋₊ D).card * log (A * H) := by
  have ht : Tendsto (fun H : ℝ => A * H) atTop atTop := tendsto_id.const_mul_atTop hA
  have ht' : Tendsto (fun H : ℝ => ⌊A * H⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ht
  filter_upwards [eventually_ge_atTop 0, ht.eventually_ge_atTop 1,
    ht'.eventually eventually_log_simPrimes] with H hH hAH h
  intro D hD hC
  have h₁ := h D hD
  have h₂ := mul_le_mul_of_nonneg_right hsize hH
  have h₃ := mul_le_mul_of_nonneg_left (half_le_floor hAH)
    (div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) (by norm_num : (0 : ℝ) ≤ 12))
  have hf : (0 : ℝ) < ⌊A * H⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hAH
  have h₄ := mul_le_mul_of_nonneg_left
    (Real.log_le_log hf (Nat.floor_le (by positivity)))
    (Nat.cast_nonneg (simPrimes ⌊A * H⌋₊ D).card)
  linarith only [h₁, h₂, h₃, h₄, hC]

theorem exists_prime_scale (B C : ℝ) : ∃ A : ℝ, 1 ≤ A ∧ B + C ≤ log 4 / 24 * A := by
  have h₄ := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  exact ⟨max 1 ((B + C) / (log 4 / 24)), le_max_left _ _,
    (div_le_iff₀' (by positivity)).mp (le_max_right _ _)⟩

noncomputable def simOrders (χ T : ℝ) : ℕ := ⌊exp (-400 * χ) * T⌋₊

theorem simulation_order_bound {χ H T W : ℝ} (hH : 0 ≤ H)
    (hT : 1 ≤ exp (-400 * χ) * T) (hW : 2 * exp (900 * χ) * H ≤ W) :
    exp (500 * χ) * T * H ≤ simOrders χ T * W := by
  calc
    _ = (exp (-400 * χ) * T / 2) * (2 * exp (900 * χ) * H) := by
      rw [show (500 : ℝ) * χ = -400 * χ + 900 * χ by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul (half_le_floor hT) hW (by positivity) (Nat.cast_nonneg _)

theorem simulation_prime_selection (χ C : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ H : ℝ in atTop, ∀ D : ℕ, 0 < D → log D ≤ C * H →
      let S := simPrimes ⌊A * H⌋₊ D
      S.Nonempty ∧
      (∀ ℓ ∈ S, ℓ.Prime ∧ A * H < ℓ ∧ (ℓ : ℝ) ≤ 2 * A * H ∧ ¬ ℓ ∣ D) ∧
      ∀ T : ℝ, H ≤ T →
        exp (500 * χ) * T * H ≤ simOrders χ T * (S.card : ℝ) * log (A * H) := by
  obtain ⟨A, hA, hsize⟩ := exists_prime_scale (2 * exp (900 * χ)) C
  have hA' := zero_lt_one.trans_le hA
  have ht : Tendsto (fun H : ℝ => exp (-400 * χ) * H) atTop atTop :=
    tendsto_id.const_mul_atTop (Real.exp_pos _)
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_gt_atTop 0, ht.eventually_ge_atTop 1,
    eventually_prime_mass hA' hsize] with H hH hT h
  intro D hD hC
  have hu := h D hD hC
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    rw [hn, Finset.card_empty, Nat.cast_zero, zero_mul] at hu
    exact (show 0 < 2 * exp (900 * χ) * H by positivity).not_ge hu
  · intro ℓ hℓ
    rw [mul_assoc 2 A H]
    exact simPrimes_spec (by positivity) hℓ
  · intro T hHT
    rw [mul_assoc (simOrders χ T : ℝ)]
    exact simulation_order_bound hH.le
      (hT.trans (mul_le_mul_of_nonneg_left hHT (Real.exp_pos _).le)) hu

end Consecutive.Fibre
end
end FileFibreSelection

-- Runs.FibreDivisor
section FileFibreDivisor
section
namespace Consecutive.Fibre

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {σ K : Type*} [Field K]

theorem eval_liftUniv (z : σ → K) (q : σ) (p : Polynomial K) :
    MvPolynomial.eval z (liftUniv q p) = p.eval (z q) := by
  rw [liftUniv, Polynomial.aeval_def, MvPolynomial.algebraMap_eq,
    Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum, Polynomial.eval_eq_sum,
    Polynomial.sum_def]
  simp only [map_mul, eval_C, map_pow, eval_X]

variable [CharZero K]

theorem eval_shiftedFactor (z : σ → K) (q : σ) (B n : ℕ) (v : ℤ) :
    MvPolynomial.eval z (shiftedFactor K q B n v) =
      (basisFactor B n : K) * Ring.multichoose (z q + v) n := by
  rw [shiftedFactor, eval_liftUniv, binomialPoly_comp, ← Polynomial.coe_evalRingHom,
    map_mul, map_natCast, Ring.map_multichoose, Polynomial.coe_evalRingHom,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

theorem eval_integerPoly (K : Type*) [Field K] (z : σ → ℤ) (D : MvPolynomial σ ℤ) :
    MvPolynomial.eval (fun i => (z i : K)) (MvPolynomial.map (Int.castRingHom K) D) =
      (MvPolynomial.eval z D : K) :=
  (MvPolynomial.map_eval (Int.castRingHom K) z D).symm

def commonCore (x n h D b y m : ℕ) : ℕ :=
  D ^ b * (Detect.binomCore x n h * y ^ m)

variable {q : σ} {z : σ → ℤ} {D Y : MvPolynomial σ ℤ}
  {X₀ D₀ y x n h N T J B : ℕ}

theorem eval_multiplier_target (K : Type*) [Field K] [CharZero K]
    (hz : z q = X₀) (hD : MvPolynomial.eval z D = D₀) (hY : MvPolynomial.eval z Y = y)
    (hn : 0 < n) (B b m : ℕ) :
    MvPolynomial.eval (fun i => (z i : K)) (multiplier K q B n b m D Y) =
      ((D₀ ^ b * (B * Detect.binom X₀ n * y ^ m) : ℕ) : K) := by
  rw [multiplier, map_mul, map_pow, eval_integerPoly, map_mul, eval_shiftedFactor,
    map_pow, eval_integerPoly, hz, hD, hY, basisFactor, ite_eq_right hn.ne',
    Int.cast_one, Int.cast_natCast X₀, ← Detect.binom_eq_multichoose K X₀ n]
  simp only [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]

theorem target_probeEntry (K : Type*) [Field K] [CharZero K]
    (hz : z q = X₀) (hD : MvPolynomial.eval z D = D₀) (hY : MvPolynomial.eval z Y = y)
    (hn : 0 < n) (hnN : n ≤ N) (hh : 2 * h ≤ n) (h₁ : X₀ ≤ x + h) (h₂ : x ≤ X₀ + h)
    {i u : σ →₀ ℕ} {a c : ℕ} (hT : 0 < T) (hi : i q < N * T) (ha : a < N * T)
    (hc : c < N * T) (hu : u.degree ≤ J) (B b m : ℕ) (alt : Bool) :
    ∃ r : ℤ, (commonCore x n h D₀ b y m : ℤ) ^ (if alt then T - 3 * J else 0) ∣ r ∧
      (r : K) = probeEntry q B N T J (fun j => (z j : K)) u
        (multiplier K q B n b m D Y ^ blockExponent T J alt) i a c := by
  have hlabel := integer_jetLabel K q B N z
  have hP := hlabel.multiplier_mem hnN b m D Y
  cases alt with
  | false =>
    have hp : MvPolynomial.translate (fun j => (z j : K))
        (multiplier K q B n b m D Y ^ blockExponent T J false) ∈
        integralJets σ (Int.castRingHom K) N.lcmUpto := by
      rw [map_pow]
      exact Subring.pow_mem _ hP _
    obtain ⟨r, hr⟩ := hlabel.probeEntry_mem hT hi ha hc hu hp
    exact ⟨r, by simp, hr⟩
  | true =>
    let t := D₀ ^ b * (B * Detect.binom X₀ n * y ^ m)
    have hd : (commonCore x n h D₀ b y m : ℤ) ∣ (t : ℤ) :=
      Nat.cast_dvd_cast (Detect.binomCore_target hh h₁ h₂ (D₀ ^ b) y m B)
    have he : Int.castRingHom K (t : ℤ) =
        MvPolynomial.eval (fun j => (z j : K)) (multiplier K q B n b m D Y) := by
      change ((t : ℤ) : K) = _
      rw [Int.cast_natCast, eval_multiplier_target K hz hD hY hn]
    exact hlabel.probeEntry_dvd Int.cast_injective hT hi ha hc hu hP he hd

theorem target_coupledProbe (K : Type*) [Field K] [CharZero K]
    (hz : z q = X₀) (hD : MvPolynomial.eval z D = D₀) (hY : MvPolynomial.eval z Y = y)
    (hn : 0 < n) (hnN : n ≤ N) (hh : 2 * h ≤ n) (h₁ : X₀ ≤ x + h) (h₂ : x ≤ X₀ + h)
    {I : Bool → Finset (σ →₀ ℕ)} {a c j : ℕ}
    (hT : 0 < T) (hi : ∀ t, ∀ i ∈ I t, i q < N * T) (ha : a < N * T)
    (hc : c < N * T) (hj : j ≤ J) (B b m : ℕ) (alt : Bool)
    (row : Decode.Row I) (u : Mon σ j) :
    ∃ r : ℤ, (commonCore x n h D₀ b y m : ℤ) ^ (if alt then T - 3 * J else 0) ∣ r ∧
      (r : K) = coupledProbe q B N T J j I (multiplier K q B n b m D Y)
        (fun i => (z i : K)) alt a c row u := by
  rw [coupledProbe, Matrix.of_apply]
  by_cases he : row.1 = alt
  · rw [ite_eq_left he]
    exact target_probeEntry K hz hD hY hn hnN hh h₁ h₂ hT
      (hi _ _ row.2.property) ha hc (u.le.trans hj) B b m alt
  · rw [ite_eq_right he]
    exact ⟨0, dvd_zero _, Int.cast_zero⟩

theorem helper_coupledProbe_mem {α : K} {d : ℕ} {r : ℤ} {Z : σ → K}
    (hd : 0 < d) (hroot : (ascPochhammer K d).eval (α + 1) =
      (d.factorial : K) * (r : K))
    (v : ℤ) (hzq : Z q = α + v) (hZ : ∀ i, Z i ∈ Algebra.adjoin ℤ ({α} : Set K))
    (hnN : n ≤ N) {I : Bool → Finset (σ →₀ ℕ)} {a c j : ℕ}
    (hT : 0 < T) (hi : ∀ t, ∀ i ∈ I t, i q < N * T)
    (ha : a < N * T) (hc : c < N * T) (hj : j ≤ J)
    (b m : ℕ) (D Y : MvPolynomial σ ℤ) (alt : Bool)
    (row : Decode.Row I) (u : Mon σ j) :
    coupledProbe q (clearing d N) N T J j I
      (multiplier K q (clearing d N) n b m D Y) Z alt a c row u ∈
      Algebra.adjoin ℤ ({α} : Set K) := by
  have hlabel := fibre_jetLabel hd hroot v hzq hZ N
  have hP := hlabel.multiplier_mem hnN b m D Y
  rw [coupledProbe, Matrix.of_apply]
  by_cases he : row.1 = alt
  · rw [ite_eq_left he]
    have hp := Subring.pow_mem _ hP (blockExponent T J alt)
    rw [← map_pow] at hp
    have hh := hlabel.probeEntry_mem hT (hi _ _ row.2.property) ha hc (u.le.trans hj) hp
    rw [Subring.range_subtype] at hh
    exact hh
  · rw [ite_eq_right he]
    exact zero_mem _

end Consecutive.Fibre
end
end FileFibreDivisor

-- Runs.FibreRemainder
section FileFibreRemainder
section
namespace Consecutive.Fibre

open Polynomial

noncomputable def fibrePolynomial (R : Type*) [CommRing R] (d : ℕ) (a : ℤ) : R[X] :=
  (ascPochhammer R d).comp (X + 1) - C ((d.factorial : R) * (a : R))

theorem map_fibrePolynomial {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (d : ℕ) (a : ℤ) :
    (fibrePolynomial R d a).map f = fibrePolynomial T d a := by
  simp [fibrePolynomial, map_comp]

theorem eval₂_fibrePolynomial {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (d : ℕ) (a : ℤ) (α : T) :
    (fibrePolynomial R d a).eval₂ f α =
      (ascPochhammer T d).eval (α + 1) - (d.factorial : T) * (a : T) := by
  rw [fibrePolynomial, eval₂_sub, eval₂_comp, eval₂_add, eval₂_X, eval₂_one,
    eval₂_C, ← ascPochhammer_eval₂, map_mul, map_natCast, map_intCast]

section Degree

variable (R : Type*) [CommRing R] [IsDomain R]

theorem natDegree_fibrePolynomial (d : ℕ) (a : ℤ) :
    (fibrePolynomial R d a).natDegree = d := by
  rw [fibrePolynomial, natDegree_sub_C, natDegree_comp, ascPochhammer_natDegree,
    natDegree_add_one, natDegree_X, mul_one]

theorem monic_fibrePolynomial {d : ℕ} (hd : 0 < d) (a : ℤ) :
    (fibrePolynomial R d a).Monic := by
  have h : (X + 1 : R[X]).Monic := by simpa using monic_X_add_C (1 : R)
  apply ((monic_ascPochhammer R d).comp h (by simp)).sub_of_left
  apply degree_lt_degree
  rw [natDegree_C, natDegree_comp, ascPochhammer_natDegree, natDegree_add_one,
    natDegree_X, mul_one]
  exact hd

theorem fibrePolynomial_ne_one {d : ℕ} (hd : 0 < d) (a : ℤ) :
    fibrePolynomial R d a ≠ 1 := by
  intro h
  have hh := natDegree_fibrePolynomial R d a
  rw [h, natDegree_one] at hh
  exact hd.ne hh

end Degree

theorem integral_remainder_of_mem {p : ℤ[X]} (hp : p.Monic) (hp₁ : p ≠ 1) {q : ℚ[X]}
    (h : AdjoinRoot.mk (p.map (algebraMap ℤ ℚ)) q ∈
      Algebra.adjoin ℤ {AdjoinRoot.root (p.map (algebraMap ℤ ℚ))}) :
    ∃ r : ℤ[X], r.natDegree < p.natDegree ∧
      r.map (algebraMap ℤ ℚ) = q %ₘ (p.map (algebraMap ℤ ℚ)) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨s, hs⟩ := h
  change aeval (AdjoinRoot.root (p.map (algebraMap ℤ ℚ))) s = _ at hs
  rw [AdjoinRoot.aeval_eq_of_algebra, AdjoinRoot.mk_eq_mk] at hs
  refine ⟨s %ₘ p, natDegree_modByMonic_lt _ hp hp₁, ?_⟩
  rw [map_modByMonic _ hp]
  exact modByMonic_eq_of_dvd_sub (hp.map _) hs

theorem universal_root (d : ℕ) (a : ℤ) :
    let p := fibrePolynomial ℚ d a
    (ascPochhammer (AdjoinRoot p) d).eval (AdjoinRoot.root p + 1) =
      (d.factorial : AdjoinRoot p) * (a : AdjoinRoot p) := by
  let p := fibrePolynomial ℚ d a
  have h : aeval (AdjoinRoot.root p) p = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [aeval_def] at h
  exact sub_eq_zero.mp ((eval₂_fibrePolynomial (algebraMap ℚ (AdjoinRoot p)) d a
    (AdjoinRoot.root p)).symm.trans h)

theorem integral_remainder {d N m : ℕ} (hd : 0 < d) (hm : m ≤ N) (a v : ℤ) :
    ∃ r : ℤ[X], r.natDegree < d ∧
      r.map (algebraMap ℤ ℚ) =
        normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a := by
  have h : AdjoinRoot.mk ((fibrePolynomial ℤ d a).map (algebraMap ℤ ℚ))
      (normalized d N (X + (v : ℚ[X])) m) ∈
      Algebra.adjoin ℤ {AdjoinRoot.root ((fibrePolynomial ℤ d a).map (algebraMap ℤ ℚ))} := by
    rw [map_fibrePolynomial, map_normalized, map_add, AdjoinRoot.mk_X, map_intCast]
    exact normalized_mem_adjoin hd (universal_root d a) hm v
  have h' := integral_remainder_of_mem (monic_fibrePolynomial ℤ hd a)
    (fibrePolynomial_ne_one ℤ hd a) h
  rwa [map_fibrePolynomial, natDegree_fibrePolynomial] at h'

end Consecutive.Fibre
end
end FileFibreRemainder

-- Runs.FibreNorm
section FileFibreNorm
section
namespace Consecutive.Fibre

open Polynomial Finset

section Norm

variable {R : Type*} [NormedRing R]

noncomputable def coeffNorm (p : R[X]) : ℝ := p.sum fun _ a => ‖a‖

theorem coeffNorm_nonneg (p : R[X]) : 0 ≤ coeffNorm p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem coeffNorm_eq_sum {p : R[X]} {n : ℕ} (h : p.natDegree < n) :
    coeffNorm p = ∑ i ∈ range n, ‖p.coeff i‖ :=
  Polynomial.sum_over_range' p (f := fun _ a => ‖a‖) (fun _ => norm_zero) n h

@[simp] theorem coeffNorm_C (a : R) : coeffNorm (C a) = ‖a‖ :=
  Polynomial.sum_C_index (f := fun _ b => ‖b‖) norm_zero

@[simp] theorem coeffNorm_one [NormOneClass R] : coeffNorm (1 : R[X]) = 1 := by
  rw [← C_1, coeffNorm_C, norm_one]

theorem coeffNorm_add_le (p q : R[X]) : coeffNorm (p + q) ≤ coeffNorm p + coeffNorm q := by
  let n := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < n := Nat.lt_succ_of_le (le_max_left _ _)
  have hq : q.natDegree < n := Nat.lt_succ_of_le (le_max_right _ _)
  rw [coeffNorm_eq_sum (Nat.lt_succ_of_le (natDegree_add_le p q)), coeffNorm_eq_sum hp,
    coeffNorm_eq_sum hq, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact norm_add_le _ _

theorem coeffNorm_C_mul [NormMulClass R] (a : R) (p : R[X]) :
    coeffNorm (C a * p) = ‖a‖ * coeffNorm p := by
  rw [coeffNorm_eq_sum (Nat.lt_succ_of_le (natDegree_C_mul_le a p)),
    coeffNorm_eq_sum (Nat.lt_succ_self p.natDegree), Finset.mul_sum]
  simp only [coeff_C_mul, norm_mul]

theorem coeffNorm_X_mul (p : R[X]) : coeffNorm (X * p) = coeffNorm p := by
  have h : (X * p).natDegree < p.natDegree + 1 + 1 := by
    apply Nat.lt_succ_of_le
    exact (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_X_le _)).trans_eq (add_comm _ _)
  rw [coeffNorm_eq_sum h, coeffNorm_eq_sum (Nat.lt_succ_self p.natDegree),
    Finset.sum_range_succ']
  simp only [coeff_X_mul, coeff_X_mul_zero, norm_zero, add_zero]

theorem coeffNorm_X_add_C_mul_le [NormMulClass R] (a : R) (p : R[X]) :
    coeffNorm ((X + C a) * p) ≤ (1 + ‖a‖) * coeffNorm p := by
  rw [add_mul]
  apply (coeffNorm_add_le _ _).trans
  rw [coeffNorm_X_mul, coeffNorm_C_mul, add_mul, one_mul]

theorem coeffNorm_map_int (p : ℤ[X]) :
    coeffNorm (p.map (algebraMap ℤ ℂ)) = coeffNorm p := by
  rw [coeffNorm_eq_sum (Nat.lt_succ_of_le natDegree_map_le),
    coeffNorm_eq_sum (Nat.lt_succ_self p.natDegree)]
  simp only [coeff_map, algebraMap_int_eq, Int.coe_castRingHom, Complex.norm_intCast, Int.norm_eq_abs]

end Norm

section Rising

variable {R : Type*} [CommRing R]

noncomputable def rising (x : R) (m : ℕ) : R[X] :=
  (ascPochhammer R m).comp (X + C x)

@[simp] theorem rising_zero (x : R) : rising x 0 = 1 := by simp [rising]

theorem rising_succ (x : R) (m : ℕ) :
    rising x (m + 1) = (X + C (x + m)) * rising x m := by
  rw [rising, rising, ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp,
    map_add, C_eq_natCast, ← add_assoc, mul_comm]

theorem natDegree_rising [IsDomain R] (x : R) (m : ℕ) :
    (rising x m).natDegree = m := by
  rw [rising, natDegree_comp, ascPochhammer_natDegree, natDegree_add_C, natDegree_X, mul_one]

theorem fibrePolynomial_eq_rising (R : Type*) [CommRing R] (d : ℕ) (a : ℤ) :
    fibrePolynomial R d a = rising (1 : R) d - C ((d.factorial : R) * (a : R)) := by
  rw [fibrePolynomial, rising, C_1]

theorem factorial_mul_multichoose_poly [BinomialRing R[X]] (x : R) (m : ℕ) :
    (m.factorial : R[X]) * Ring.multichoose (X + C x) m = rising x m := by
  rw [factorial_mul_multichoose, ascPochhammer_eval₂ (C : R →+* R[X])]
  rfl

end Rising

theorem coeffNorm_rising_le {m : ℕ} {x : ℂ} {T : ℝ}
    (hT : 0 ≤ T) (h : ∀ i < m, 1 + ‖x + i‖ ≤ T) : coeffNorm (rising x m) ≤ T ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rising_succ, pow_succ']
    apply (coeffNorm_X_add_C_mul_le _ _).trans
    exact mul_le_mul (h m (Nat.lt_succ_self m))
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (coeffNorm_nonneg _) hT

end Consecutive.Fibre
end
end FileFibreNorm

-- Runs.FibreHeight
section FileFibreHeight
section
namespace Consecutive.Fibre

open Polynomial

theorem rising_mul_step {R : Type*} [CommRing R] (x : R) (j m : ℕ) :
    rising 1 j * rising x (m + 1) =
      rising 1 (j + 1) * rising x m +
        C (x + m - (1 + j)) * (rising 1 j * rising x m) := by
  rw [rising_succ x m, rising_succ 1 j, map_sub]
  ring

theorem C_mul_modByMonic {R : Type*} [CommRing R] (c : R) (p q : R[X]) :
    (C c * p) %ₘ q = C c * (p %ₘ q) := by
  rw [← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]

theorem rising_top_modByMonic {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (hd : 0 < d) (a : ℤ) (p : R[X]) :
    (rising 1 d * p) %ₘ fibrePolynomial R d a =
      C ((d.factorial : R) * (a : R)) * (p %ₘ fibrePolynomial R d a) := by
  have h : rising (1 : R) d = fibrePolynomial R d a + C ((d.factorial : R) * (a : R)) := by
    rw [fibrePolynomial_eq_rising, sub_add_cancel]
  rw [h, add_mul, add_modByMonic, self_mul_modByMonic (monic_fibrePolynomial R hd a),
    zero_add, C_mul_modByMonic]

theorem coeffNorm_rising_mul_modByMonic_le {d m : ℕ} {a : ℤ} {x : ℂ} {T H : ℝ}
    (hd : 0 < d) (hT : (d : ℝ) ≤ T) (hH : 0 ≤ H)
    (ha : ‖(d.factorial : ℂ) * (a : ℂ)‖ ≤ T ^ d)
    (hc : ∀ i < m, ∀ j < d, T + ‖x + i - (1 + j)‖ ≤ H)
    {j : ℕ} (hj : j < d) :
    coeffNorm ((rising 1 j * rising x m) %ₘ fibrePolynomial ℂ d a) ≤ T ^ j * H ^ m := by
  have hT₀ : 0 ≤ T := (Nat.cast_nonneg _).trans hT
  induction m generalizing j with
  | zero =>
    rw [rising_zero, mul_one, pow_zero, mul_one,
      (modByMonic_eq_self_iff (monic_fibrePolynomial ℂ hd a)).mpr]
    · apply coeffNorm_rising_le hT₀
      intro i hi
      apply (add_le_add_right (norm_add_le (1 : ℂ) (i : ℂ)) _).trans
      rw [norm_one, Complex.norm_natCast]
      have hi' : i + 2 ≤ d := by omega
      have hc' : (i : ℝ) + 2 ≤ d := by exact_mod_cast hi'
      linarith
    · apply degree_lt_degree
      rw [natDegree_rising, natDegree_fibrePolynomial]
      exact hj
  | succ m ih =>
    have ih' := @ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    have hnext :
        coeffNorm ((rising 1 (j + 1) * rising x m) %ₘ fibrePolynomial ℂ d a) ≤
          T ^ (j + 1) * H ^ m := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with he | hlt
      · change j + 1 = d at he
        rw [he, rising_top_modByMonic hd, coeffNorm_C_mul]
        have h0 := ih' hd
        rw [rising_zero, one_mul, pow_zero, one_mul] at h0
        exact mul_le_mul ha h0 (coeffNorm_nonneg _) (pow_nonneg hT₀ _)
      · exact ih' hlt
    rw [rising_mul_step, add_modByMonic, C_mul_modByMonic]
    apply (coeffNorm_add_le _ _).trans
    rw [coeffNorm_C_mul]
    apply (add_le_add hnext (mul_le_mul_of_nonneg_left (ih' hj) (norm_nonneg _))).trans
    calc
      _ = (T + ‖x + m - (1 + j)‖) * (T ^ j * H ^ m) := by ring
      _ ≤ H * (T ^ j * H ^ m) :=
        mul_le_mul_of_nonneg_right (hc m (Nat.lt_succ_self m) j hj) (by positivity)
      _ = T ^ j * H ^ (m + 1) := by ring

lemma factorial_mul_norm_le {d : ℕ} {a : ℤ} {A : ℝ} (ha : ‖a‖ ≤ A ^ d) :
    ‖(d.factorial : ℂ) * (a : ℂ)‖ ≤ ((d : ℝ) * A) ^ d := by
  rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast, mul_pow]
  rw [Int.norm_eq_abs] at ha
  exact mul_le_mul (by exact_mod_cast Nat.factorial_le_pow d) ha (abs_nonneg _) (by positivity)

theorem coeffNorm_rising_modByMonic_le {d : ℕ} {a : ℤ} {A : ℝ}
    (hd : 0 < d) (hA : 1 ≤ A) (ha : ‖a‖ ≤ A ^ d) (x : ℂ) (m : ℕ) :
    coeffNorm (rising x m %ₘ fibrePolynomial ℂ d a) ≤
      ((2 * d + ‖x‖ + m) * A) ^ m := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hT : (d : ℝ) ≤ d * A := le_mul_of_one_le_right (by positivity) hA
  have h :=
    coeffNorm_rising_mul_modByMonic_le (m := m) (x := x)
      (H := (2 * d + ‖x‖ + m) * A) hd hT (by positivity) (factorial_mul_norm_le ha)
  have hc : ∀ i < m, ∀ j < d,
      (d : ℝ) * A + ‖x + i - (1 + j)‖ ≤ (2 * d + ‖x‖ + m) * A := by
    intro i hi j hj
    have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi.le
    have hj' : 1 + (j : ℝ) ≤ d := by exact_mod_cast (show 1 + j ≤ d by omega)
    have h₁ := norm_sub_le (x + (i : ℂ)) (1 + (j : ℂ))
    have h₂ := norm_add_le (1 : ℂ) (j : ℂ)
    have h₃ := norm_add_le x (i : ℂ)
    rw [norm_one, Complex.norm_natCast] at h₂
    rw [Complex.norm_natCast] at h₃
    have h₄ := le_mul_of_one_le_right
      (show 0 ≤ (d : ℝ) + ‖x‖ + m by positivity) hA
    linarith
  simpa only [rising_zero, one_mul, pow_zero] using h hc hd

lemma factorial_bound_to_exp {m : ℕ} {x B Y A : ℝ}
    (hB : 0 ≤ B) (hY : 0 ≤ Y) (hA : 0 ≤ A)
    (h : (m.factorial : ℝ) * x ≤ B * (Y * A) ^ m) :
    x ≤ B * Real.exp Y * A ^ m := by
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have he := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp Y hY m)
  apply (mul_le_mul_iff_right₀ hf).mp
  apply h.trans
  rw [mul_pow]
  calc
    _ ≤ B * (Real.exp Y * m.factorial * A ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (pow_nonneg hA _)) hB
    _ = _ := by ring

theorem one_le_clearing_exp (d N : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    1 ≤ (clearing d N : ℝ) * Real.exp Y := by
  have h₁ : 1 ≤ (clearing d N : ℝ) := by exact_mod_cast clearing_pos d N
  exact one_le_mul_of_one_le_of_one_le h₁ (Real.one_le_exp hY)

theorem coeffNorm_normalized_modByMonic_le {d : ℕ} {a : ℤ} {A : ℝ}
    (hd : 0 < d) (hA : 1 ≤ A) (ha : ‖a‖ ≤ A ^ d) (N : ℕ) (x : ℂ) (m : ℕ) :
    coeffNorm (normalized d N (X + C x) m %ₘ fibrePolynomial ℂ d a) ≤
      (clearing d N : ℝ) * Real.exp (2 * d + ‖x‖ + m) * A ^ m := by
  unfold normalized
  split
  next h =>
    subst m
    have hdeg : (1 : ℂ[X]).degree < (fibrePolynomial ℂ d a).degree := by
      apply degree_lt_degree
      rw [natDegree_one, natDegree_fibrePolynomial]
      exact hd
    rw [(modByMonic_eq_self_iff (monic_fibrePolynomial ℂ hd a)).mpr hdeg,
      coeffNorm_one, pow_zero, mul_one]
    exact one_le_clearing_exp _ _ (by positivity)
  next =>
    apply factorial_bound_to_exp (by positivity) (by positivity) (zero_le_one.trans hA)
    rw [← Complex.norm_natCast m.factorial, ← coeffNorm_C_mul, ← C_mul_modByMonic,
      C_eq_natCast, mul_left_comm, factorial_mul_multichoose_poly, ← C_eq_natCast,
      C_mul_modByMonic, coeffNorm_C_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (coeffNorm_rising_modByMonic_le hd hA ha x m)
      (by positivity)

theorem integral_remainder_bound {d N m : ℕ} {a : ℤ} {A : ℝ}
    (hd : 0 < d) (hm : m ≤ N) (hA : 1 ≤ A) (ha : ‖a‖ ≤ A ^ d) (v : ℤ) :
    ∃ r : ℤ[X], r.natDegree < d ∧
      r.map (algebraMap ℤ ℚ) =
        normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a ∧
      coeffNorm r ≤ (clearing d N : ℝ) * Real.exp (2 * d + ‖v‖ + m) * A ^ m := by
  obtain ⟨r, hr, he⟩ := integral_remainder hd hm a v
  refine ⟨r, hr, he, ?_⟩
  have h := congrArg (Polynomial.map (algebraMap ℚ ℂ)) he
  rw [map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ,
    map_modByMonic _ (monic_fibrePolynomial ℚ hd a), map_fibrePolynomial] at h
  have he' : (normalized d N (X + (v : ℚ[X])) m).map (algebraMap ℚ ℂ) =
      normalized d N (X + C (v : ℂ)) m := by
    change (mapRingHom (algebraMap ℚ ℂ)) _ = _
    rw [map_normalized, coe_mapRingHom, Polynomial.map_add, map_X, Polynomial.map_intCast,
      C_eq_intCast]
  rw [he'] at h
  rw [← coeffNorm_map_int, h]
  simpa only [Complex.norm_intCast, Int.norm_eq_abs] using
    coeffNorm_normalized_modByMonic_le hd hA ha N (v : ℂ) m

end Consecutive.Fibre
end
end FileFibreHeight

-- Runs.FibreArch
section FileFibreArch
section
namespace Consecutive.Fibre

open Polynomial Real

lemma norm_ascPochhammer_ge {m : ℕ} {x : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i < m, r ≤ ‖x + i‖) :
    r ^ m ≤ ‖(ascPochhammer ℂ m).eval x‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ascPochhammer_succ_eval, norm_mul]
    exact mul_le_mul (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
      (h m (Nat.lt_succ_self m)) hr (norm_nonneg _)

theorem norm_root_le {d : ℕ} {a : ℤ} {β : ℂ} {R : ℝ} (hd : 0 < d)
    (hroot : (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ))
    (hR : 0 ≤ R) (ha : ‖(d.factorial : ℂ) * (a : ℂ)‖ ≤ R ^ d) :
    ‖β‖ ≤ d + R := by
  by_contra! h
  have hlt : R < ‖β‖ - d := by linarith
  have hpow := pow_lt_pow_left₀ hlt hR hd.ne'
  apply hpow.not_ge
  apply le_trans _ ha
  rw [← hroot]
  apply norm_ascPochhammer_ge (hR.trans hlt.le)
  intro i hi
  have hi' : 1 + (i : ℝ) ≤ d := by exact_mod_cast (show 1 + i ≤ d by omega)
  have h₁ := norm_sub_le (β + 1 + (i : ℂ)) (1 + i)
  rw [add_assoc, add_sub_cancel_right] at h₁
  have h₂ := norm_add_le (1 : ℂ) (i : ℂ)
  rw [norm_one, Complex.norm_natCast] at h₂
  rw [add_assoc]
  linarith

theorem norm_root_le_mul {d : ℕ} {a : ℤ} {β : ℂ} {A : ℝ} (hd : 0 < d)
    (hroot : (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ))
    (hA : 1 ≤ A) (ha : ‖a‖ ≤ A ^ d) :
    ‖β‖ ≤ 2 * d * A := by
  have hA₀ := zero_le_one.trans hA
  apply (norm_root_le hd hroot (by positivity) (factorial_mul_norm_le ha)).trans
  linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) d) hA]

theorem coeffNorm_normalized_taylor_le {d : ℕ} {a : ℤ} {β : ℂ} {A : ℝ}
    (hd : 0 < d)
    (hroot : (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ))
    (hA : 1 ≤ A) (ha : ‖a‖ ≤ A ^ d) (N m : ℕ) (v : ℤ) :
    coeffNorm (normalized d N (C (β + v) + X) m) ≤
      (clearing d N : ℝ) * exp (2 * d + ‖v‖ + m) * A ^ m := by
  have hA₀ := zero_le_one.trans hA
  unfold normalized
  split
  next hm =>
    subst m
    rw [coeffNorm_one, pow_zero, mul_one]
    exact one_le_clearing_exp _ _ (by positivity)
  next =>
    apply factorial_bound_to_exp (by positivity) (by positivity) hA₀
    rw [← Complex.norm_natCast m.factorial, ← coeffNorm_C_mul, C_eq_natCast,
      mul_left_comm, add_comm (C _), factorial_mul_multichoose_poly,
      ← C_eq_natCast, coeffNorm_C_mul, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply coeffNorm_rising_le (by positivity)
    intro i hi
    have hi' : 1 + (i : ℝ) ≤ m := by exact_mod_cast (show 1 + i ≤ m by omega)
    have h₁ := norm_add_le (β + (v : ℂ)) (i : ℂ)
    have h₂ := norm_add_le β (v : ℂ)
    rw [Complex.norm_natCast] at h₁
    rw [Complex.norm_intCast, ← Int.norm_eq_abs] at h₂
    have h₃ := le_mul_of_one_le_right (show 0 ≤ ‖v‖ + m by positivity) hA
    linarith [norm_root_le_mul hd hroot hA ha]

theorem norm_coeff_le_coeffNorm {R : Type*} [NormedRing R] (p : R[X]) (h : ℕ) :
    ‖p.coeff h‖ ≤ coeffNorm p := by
  let n := max h p.natDegree + 1
  have hp : p.natDegree < n := Nat.lt_succ_of_le (le_max_right _ _)
  rw [coeffNorm_eq_sum hp]
  exact Finset.single_le_sum (f := fun i => ‖p.coeff i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr (show h < n from Nat.lt_succ_of_le (le_max_left _ _)))

theorem norm_normalized_le_coeffNorm (d N m : ℕ) (x : ℂ) :
    ‖normalized d N x m‖ ≤ coeffNorm (normalized d N (C x + X) m) := by
  have h := norm_coeff_le_coeffNorm (normalized d N (C x + X) m) 0
  rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, map_normalized, coe_evalRingHom,
    eval_add, eval_C, eval_X, add_zero] at h
  exact h

lemma exp_scale_spec {d : ℕ} (hd : 0 < d) (a : ℤ) :
    1 ≤ exp (log⁺ ‖a‖ / d) ∧ ‖a‖ ≤ exp (log⁺ ‖a‖ / d) ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · exact Real.one_le_exp (div_nonneg Real.posLog_nonneg hd'.le)
  · rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hd'.ne',
      Real.posLog_eq_log_max_one (norm_nonneg _), Real.exp_log (by positivity)]
    exact le_max_right _ _

lemma log_bound_of_exp_bound {d N m : ℕ} {x Y : ℝ} {a : ℤ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (h : x ≤ (clearing d N : ℝ) * exp Y * exp (log⁺ ‖a‖ / d) ^ m) :
    log⁺ x ≤ log (clearing d N : ℝ) + Y + (m : ℝ) / d * log⁺ ‖a‖ := by
  have hc : 0 < (clearing d N : ℝ) := by exact_mod_cast clearing_pos d N
  have he : 1 ≤ exp (log⁺ ‖a‖ / d) := Real.one_le_exp (div_nonneg Real.posLog_nonneg
    (Nat.cast_nonneg d))
  have hu := one_le_mul_of_one_le_of_one_le (one_le_clearing_exp d N hY) (one_le_pow₀ he (n := m))
  rw [Real.posLog_eq_log_max_one hx]
  apply (Real.log_le_log (by positivity) (max_le hu h)).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hc.ne' (by positivity),
    Real.log_pow, Real.log_exp, Real.log_exp]
  exact le_of_eq (by ring)

theorem simultaneous_log_bounds {d N m : ℕ} (hd : 0 < d) (hm : m ≤ N) (a v : ℤ) :
    let B := log (clearing d N : ℝ) + (2 * d + ‖v‖ + m) + (m : ℝ) / d * log⁺ ‖a‖
    (∃ r : ℤ[X], r.natDegree < d ∧
      r.map (algebraMap ℤ ℚ) =
        normalized d N (X + (v : ℚ[X])) m %ₘ fibrePolynomial ℚ d a ∧
      log⁺ (coeffNorm r) ≤ B) ∧
    ∀ β : ℂ, (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ) →
      log⁺ (coeffNorm (normalized d N (C (β + v) + X) m)) ≤ B ∧
      log⁺ ‖normalized d N (β + v) m‖ ≤ B := by
  obtain ⟨hA, ha⟩ := exp_scale_spec hd a
  obtain ⟨r, hr, he, hbound⟩ := integral_remainder_bound hd hm hA ha v
  refine ⟨⟨r, hr, he, log_bound_of_exp_bound (coeffNorm_nonneg _) (by positivity) hbound⟩, ?_⟩
  intro β hβ
  have ht := coeffNorm_normalized_taylor_le hd hβ hA ha N m v
  exact ⟨log_bound_of_exp_bound (coeffNorm_nonneg _) (by positivity) ht,
    log_bound_of_exp_bound (norm_nonneg _) (by positivity)
      ((norm_normalized_le_coeffNorm _ _ _ _).trans ht)⟩

end Consecutive.Fibre
end
end FileFibreArch

-- Runs.FibrePrice
section FileFibrePrice
section
namespace Consecutive.Fibre

open MvPolynomial Real Finset
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ : Type*}

def Cost (P : MvPolynomial σ ℂ) (b : ℝ) : Prop := ‖P‖ ≤ exp b

namespace Cost

variable {P Q : MvPolynomial σ ℂ} {a b : ℝ}

theorem mono (hp : Cost P a) (hab : a ≤ b) : Cost P b :=
  le_trans hp (Real.exp_le_exp.mpr hab)

theorem mul (hp : Cost P a) (hq : Cost Q b) : Cost (P * Q) (a + b) := by
  rw [Cost, Real.exp_add]
  exact (norm_mul_le _ _).trans (mul_le_mul hp hq (norm_nonneg _) (Real.exp_nonneg _))

theorem pow (hp : Cost P a) (n : ℕ) : Cost (P ^ n) (n * a) := by
  rw [Cost, Real.exp_nat_mul]
  exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hp n)

theorem prod {ι : Type*} {I : Finset ι} {P : ι → MvPolynomial σ ℂ} {a : ι → ℝ}
    (hp : ∀ i ∈ I, Cost (P i) (a i)) : Cost (∏ i ∈ I, P i) (∑ i ∈ I, a i) := by
  rw [Cost, Real.exp_sum]
  exact (Finset.norm_prod_le I P).trans
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hp)

theorem coeff_le (hp : Cost P a) (u : σ →₀ ℕ) : ‖coeff u P‖ ≤ exp a :=
  (MvPolynomial.norm_coeff_le _ _).trans hp

theorem scaled_coeff_le (hp : Cost P a) (N J : ℕ) (u : σ →₀ ℕ) :
    ‖(N.lcmUpto : ℂ) ^ J * coeff u P‖ ≤ exp (J * log N.lcmUpto + a) := by
  rw [norm_mul, norm_pow, Complex.norm_natCast, Real.exp_add, Real.exp_nat_mul,
    Real.exp_log (by exact_mod_cast Nat.lcmUpto_pos N)]
  exact mul_le_mul_of_nonneg_left (hp.coeff_le u) (by positivity)

end Cost

theorem norm_liftUniv_le (q : σ) (p : Polynomial ℂ) :
    ‖liftUniv q p‖ ≤ coeffNorm p := by
  rw [liftUniv_eq_sum, coeffNorm, Polynomial.sum_def]
  exact norm_sum_le_of_le _ fun i _ => (MvPolynomial.norm_monomial _ _).le

theorem shiftedFactor_cost {B n : ℕ} {Y g : ℝ} (z : σ → ℂ) (q : σ) (v : ℤ)
    (hB : 0 < B) (hY : 0 ≤ Y) (h :
      ∀ i < n, 1 + ‖z q + (v : ℂ) + i‖ ≤ Y * exp g) :
    Cost (MvPolynomial.translate z (shiftedFactor ℂ q B n v))
      (n * g + (log B + Y)) := by
  rw [Cost, translate_shiftedFactor, binomialPoly_comp]
  apply (norm_liftUniv_le _ _).trans
  rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity), mul_comm (exp g ^ n)]
  apply factorial_bound_to_exp (by positivity) hY (Real.exp_nonneg _)
  rw [← Complex.norm_natCast n.factorial, ← coeffNorm_C_mul, Polynomial.C_eq_natCast,
    mul_left_comm, add_comm (Polynomial.C _), factorial_mul_multichoose_poly,
    ← Polynomial.C_eq_natCast, coeffNorm_C_mul, Complex.norm_natCast]
  have hfac : (basisFactor B n : ℝ) ≤ B := by
    apply Nat.cast_le.mpr
    unfold basisFactor
    split
    · exact hB
    · exact le_rfl
  exact mul_le_mul hfac (coeffNorm_rising_le (by positivity) h)
    (coeffNorm_nonneg _) (Nat.cast_nonneg _)

structure TranslationCost (q : σ) (B N : ℕ) (z : σ → ℂ) (w : σ → ℝ) (E : ℝ) : Prop where
  binomial : ∀ n ≤ N, ∀ v : ℤ, ‖v‖ ≤ 1 →
    Cost (MvPolynomial.translate z (shiftedFactor ℂ q B n v)) (n * w q + E)
  other : ∀ i, i ≠ q → ‖z i‖ + 1 ≤ exp (w i)

namespace TranslationCost

variable {q : σ} {B N T a c : ℕ} {z : σ → ℂ} {w : σ → ℝ} {E : ℝ}

theorem tag_cost (hz : TranslationCost q B N z w E) (hT : 0 < T) (ha : a < N * T) :
    Cost (MvPolynomial.translate z (tag ℂ q B T a)) (a * w q + T * E) := by
  have he := (Nat.div_lt_iff_lt_mul hT).mpr ha
  rw [tag_eq, map_mul, map_pow, map_pow]
  apply Cost.mono (((hz.binomial _ he.le 0 (by simp)).pow _).mul
    ((hz.binomial _ (Nat.succ_le_of_lt he) 0 (by simp)).pow _))
  have h₁ := congrArg (fun x : ℕ => (x : ℝ)) (basis_exponent_eq hT a)
  have h₂ := congrArg (fun x : ℕ => (x : ℝ)) (Nat.sub_add_cancel (Nat.mod_lt a hT).le)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_succ] at h₁ h₂ ⊢
  linarith only [congrArg (fun x : ℝ => x * w q) h₁, congrArg (fun x : ℝ => x * E) h₂]

theorem other_cost (hz : TranslationCost q B N z w E) {i : σ} (hi : i ≠ q) :
    Cost (MvPolynomial.translate z (X i)) (w i) := by
  rw [Cost, translate_X]
  apply (norm_add_le _ _).trans
  rw [norm_C, norm_X]
  exact hz.other i hi

theorem residual_cost (hz : TranslationCost q B N z w E) (i : σ →₀ ℕ) :
    Cost (MvPolynomial.translate z (monomial (i.erase q) 1))
      (Finsupp.weight w (i.erase q)) := by
  rw [monic_monomial_eq, Finsupp.prod, map_prod, Finsupp.weight_apply, Finsupp.sum]
  apply Cost.prod
  intro j hj
  have hne : j ≠ q := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hj) Finsupp.erase_same
  rw [map_pow, nsmul_eq_mul]
  exact (hz.other_cost hne).pow _

theorem row_cost (hz : TranslationCost q B N z w E)
    {i : σ →₀ ℕ} (hT : 0 < T) (hi : i q < N * T) :
    Cost (MvPolynomial.translate z (basisMonomial ℂ q B T i))
      (Finsupp.weight w i + T * E) := by
  rw [basisMonomial_eq, map_mul, weight_decompose w i q, add_right_comm]
  exact (hz.tag_cost hT hi).mul (hz.residual_cost i)

theorem free_cost (hz : TranslationCost q B N z w E)
    {i : σ →₀ ℕ} (hT : 0 < T) (hi : i q < N * T) (ha : a < N * T) (hc : c < N * T) :
    Cost (MvPolynomial.translate z (freeProduct ℂ q B T i a c))
      (Finsupp.weight w i + ((a : ℝ) + c) * w q + 3 * T * E) := by
  rw [freeProduct, map_mul, map_mul]
  apply Cost.mono ((hz.row_cost hT hi).mul ((hz.tag_cost hT ha).mul (hz.tag_cost hT hc)))
  exact le_of_eq (by ring)

end TranslationCost

end Consecutive.Fibre
end
end FileFibrePrice

-- Runs.FibreCharge
section FileFibreCharge
section
namespace Consecutive.Fibre

open MvPolynomial Real Finset
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ : Type*} {q : σ} {z : σ → ℂ} {w : σ → ℝ} {B N U k : ℕ}

theorem translationCost_of_le {Y g E : ℝ} (hB : 0 < B) (hY : 0 ≤ Y)
    (hfac : ‖z q‖ + N + 2 ≤ Y * exp g)
    (hcost : ∀ n ≤ N, n * g + (log B + Y) ≤ n * w q + E)
    (hcoord : ∀ i, i ≠ q → ‖z i‖ + 1 ≤ exp (w i)) :
    TranslationCost q B N z w E := by
  refine ⟨?_, hcoord⟩
  intro n hn v hv
  apply Cost.mono _ (hcost n hn)
  apply shiftedFactor_cost _ _ _ hB hY
  intro i hi
  have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi.le.trans hn
  have h₁ := norm_add_le (z q + (v : ℂ)) (i : ℂ)
  have h₂ := norm_add_le (z q) (v : ℂ)
  rw [Complex.norm_natCast] at h₁
  rw [Complex.norm_intCast, ← Int.norm_eq_abs] at h₂
  linarith only [hi', h₁, h₂, hfac, hv]

noncomputable def targetCharge (B U k : ℕ) : ℝ := log B + (U + 5) * k

theorem target_translationCost {x X₀ : ℕ}
    (hB : 0 < B) (hk : 0 < k) (hx : k ≤ x) (hX : X₀ ≤ x + k)
    (hz : z q = (X₀ : ℂ)) (hw : w q = log x - log k)
    (hcoord : ∀ i, i ≠ q → ‖z i‖ + 1 ≤ exp (w i)) (U : ℕ) :
    TranslationCost q B (U * k) z w (targetCharge B U k) := by
  have hx₀ := hk.trans_le hx
  refine translationCost_of_le (Y := (U + 5) * k) (g := log x - log k)
    hB (by positivity) ?_ (by intro n _; rw [hw]; exact le_rfl) hcoord
  rw [hz, Complex.norm_natCast, Nat.cast_mul, Real.exp_sub,
    Real.exp_log (by positivity), Real.exp_log (by positivity), mul_assoc,
    mul_div_cancel₀ _ (show (k : ℝ) ≠ 0 by positivity)]
  have h₁ : (X₀ : ℝ) ≤ x + (k : ℝ) := by exact_mod_cast hX
  have h₂ : (k : ℝ) ≤ x := by exact_mod_cast hx
  have h₃ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg U)]

noncomputable def helperCharge (B U k d : ℕ) (a : ℤ) : ℝ :=
  targetCharge B U k + U * (k : ℝ) * (log⁺ ‖a‖ / d)

theorem helper_translationCost {a v : ℤ} {d : ℕ} {β : ℂ}
    (hB : 0 < B) (hd : 0 < d) (hdk : d ≤ k)
    (hroot : (ascPochhammer ℂ d).eval (β + 1) = (d.factorial : ℂ) * (a : ℂ))
    (hz : z q = β + v) (hv : ‖v‖ ≤ k) (hw : w q = 0)
    (hcoord : ∀ i, i ≠ q → ‖z i‖ + 1 ≤ exp (w i)) (U : ℕ) :
    TranslationCost q B (U * k) z w (helperCharge B U k d a) := by
  let g := log⁺ ‖a‖ / d
  obtain ⟨hA, ha⟩ := exp_scale_spec hd a
  have hg : 0 ≤ g := div_nonneg Real.posLog_nonneg (Nat.cast_nonneg _)
  refine translationCost_of_le (Y := (U + 5) * k) (g := g)
    hB (by positivity) ?_ ?_ hcoord
  · have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hd.trans_le hdk
    have hdk' : (d : ℝ) ≤ k := by exact_mod_cast hdk
    have hz₁ := norm_add_le β (v : ℂ)
    rw [Complex.norm_intCast, ← Int.norm_eq_abs] at hz₁
    have hz₂ : ‖β‖ ≤ 2 * k * exp g :=
      (norm_root_le_mul hd hroot hA ha).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdk' (by norm_num)) (Real.exp_nonneg _))
    have h₃ := le_mul_of_one_le_right
      (show (0 : ℝ) ≤ (U + 3) * (k : ℝ) by positivity) hA
    rw [hz, Nat.cast_mul]
    unfold g at *
    linarith only [hk₁, hv, hz₁, hz₂, h₃]
  · intro n hn
    have hn' : (n : ℝ) ≤ U * (k : ℝ) := by exact_mod_cast hn
    rw [hw, mul_zero, zero_add, helperCharge, targetCharge]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right hn' hg) _).trans_eq (add_comm _ _)

theorem digits_cost {n : ℕ} (θ : σ) (y : Fin n → σ) {V : ℝ} (hV : 0 ≤ V)
    (hθ : ‖z θ‖ + 1 ≤ exp V) (hy : ∀ i, ‖z (y i)‖ + 1 ≤ exp V) :
    Cost (MvPolynomial.translate z (MvPolynomial.map (Int.castRingHom ℂ)
      (Detect.digits θ y))) (n * V + log n) := by
  have hvar : ∀ i, ‖z i‖ + 1 ≤ exp V → Cost (MvPolynomial.translate z (X i)) V := by
    intro i hi
    rw [Cost, translate_X]
    apply (norm_add_le _ _).trans
    rwa [norm_C, norm_X]
  rw [Cost, Detect.digits, map_sum, map_sum]
  apply le_trans (b := ∑ _i : Fin n, exp (n * V))
  · apply norm_sum_le_of_le
    intro i _
    rw [map_mul, map_pow, map_X, map_X, map_mul, map_pow]
    apply Cost.mono ((hvar _ (hy i)).mul ((hvar _ hθ).pow _))
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    linarith only [mul_le_mul_of_nonneg_right hi hV]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.exp_add, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Real.exp_log (by positivity)]

end Consecutive.Fibre
end
end FileFibreCharge

-- Runs.FibreBounds
section FileFibreBounds
section
namespace Consecutive.Fibre

lemma factorial_pow_dvd_factorial_mul (d q : ℕ) :
    d.factorial ^ q ∣ (q * d).factorial := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

lemma prime_log_le {p d N : ℕ} (hp : p.Prime) (hpd : p ≤ d)
    (hdN : d ≤ N) (hN : N ≤ d ^ 2) :
    Nat.log p N ≤ 3 * Nat.log p d := by
  have hpos := Nat.log_pos hp.one_lt hpd
  have hlt : N < p ^ ((Nat.log p d + 1) * 2) := by
    rw [pow_mul]
    exact hN.trans_lt (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self hp.one_lt d)
      (by decide))
  have h := Nat.log_lt_of_lt_pow ((hp.pos.trans_le hpd).trans_le hdN).ne' hlt
  omega

theorem clearing_mul_factorial_dvd {d N : ℕ} (hdN : d ≤ N) (hN : N ≤ d ^ 2) :
    clearing d N * d.factorial ^ (N / d) ∣
      d.factorial * d.lcmUpto ^ (3 * (N / d)) * N.factorial := by
  have hd := Nat.factorial_ne_zero d
  have hNF := Nat.factorial_ne_zero N
  have hL := pow_ne_zero (3 * (N / d)) (Nat.lcmUpto_ne_zero d)
  have hF := pow_ne_zero (N / d) hd
  have hdiv : d.factorial ^ (N / d) ∣ N.factorial :=
    (factorial_pow_dvd_factorial_mul d _).trans
      (Nat.factorial_dvd_factorial (Nat.div_mul_le_self N d))
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero (clearing_ne_zero d N) hF)
    (mul_ne_zero (mul_ne_zero hd hL) hNF)).mp
  intro p hp
  rw [Nat.factorization_mul (clearing_ne_zero d N) hF,
    Nat.factorization_mul (mul_ne_zero hd hL) hNF,
    Nat.factorization_mul hd hL, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_pow d.lcmUpto, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_lcmUpto d hp]
  by_cases hpd : p ≤ d
  · apply Nat.add_le_add _ ((Nat.factorization_le_iff_dvd hF hNF).mpr hdiv p)
    rw [factorization_clearing hp (hpd.trans hdN) d, clearingExponent, ite_eq_left hpd]
    apply Nat.add_le_add_left
    rw [mul_assoc, mul_left_comm]
    exact Nat.mul_le_mul_left _ (prime_log_le hp hpd hdN hN)
  · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_factorial_eq_zero_of_lt (lt_of_not_ge hpd), mul_zero, add_zero]
    apply le_add_left
    by_cases hpN : p ≤ N
    · rw [factorization_clearing hp hpN d, clearingExponent, ite_eq_right hpd]
    · have hn := hp.coprime_iff_not_dvd.mp (coprime_clearing hp (lt_of_not_ge hpN) d)
      rw [Nat.factorization_eq_zero_of_not_dvd hn]
      exact Nat.zero_le _

open Real

lemma log_factorial_le (n : ℕ) :
    log (n.factorial : ℝ) ≤ n * log n := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
    (by exact_mod_cast Nat.factorial_le_pow n)

lemma le_log_factorial {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * log n - n ≤ log (n.factorial : ℝ) := by
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := Real.log_le_log (show 0 < (n : ℝ) ^ n / (n.factorial : ℝ) by positivity)
    (Real.pow_div_factorial_le_exp n (by positivity) n)
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow, Real.log_exp] at h
  linarith

lemma log_lcmUpto_le (d : ℕ) : log (d.lcmUpto : ℝ) ≤ 7 * d := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  apply (Chebyshev.psi_le_const_mul_self (by positivity)).trans
  have h₄ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem log_clearing_le {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) (hN : N ≤ d ^ 2) :
    log (clearing d N : ℝ) ≤
      2 * d * log d + 22 * N + N * log ((N : ℝ) / d) := by
  have hNpos := hd.trans_le hdN
  have hc : 0 < (clearing d N : ℝ) := by exact_mod_cast clearing_pos d N
  have hf : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hF : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hl : 0 < (d.lcmUpto : ℝ) := by exact_mod_cast Nat.lcmUpto_pos d
  have hu := Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos d) (Nat.pow_pos (Nat.lcmUpto_pos d)))
      (Nat.factorial_pos N)) (clearing_mul_factorial_dvd hdN hN)
  have hu' := (Nat.cast_le (α := ℝ)).mpr hu
  push_cast at hu'
  have hh := Real.log_le_log (by positivity) hu'
  rw [Real.log_mul hc.ne' (by positivity), Real.log_mul (by positivity) hF.ne',
    Real.log_mul hf.ne' (by positivity), Real.log_pow, Real.log_pow] at hh
  push_cast at hh
  have hq : ((N / d : ℕ) : ℝ) * d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
  have hq' : (N : ℝ) ≤ ((N / d : ℕ) : ℝ) * d + d := by
    exact_mod_cast (Nat.lt_div_mul_add (a := N) hd).le
  have h₁ := mul_le_mul_of_nonneg_left (le_log_factorial hd)
    (show (0 : ℝ) ≤ (N / d : ℕ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (log_lcmUpto_le d)
    (show (0 : ℝ) ≤ 3 * (↑(N / d : ℕ) : ℝ) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hq' (Real.log_natCast_nonneg d)
  rw [Real.log_div (by positivity) (by positivity)]
  linarith only [hh, hq, h₁, h₂, h₃, log_factorial_le d, log_factorial_le N]

end Consecutive.Fibre
end
end FileFibreBounds

-- Runs.FibreEntryBound
section FileFibreEntryBound
section
namespace Consecutive.Fibre

open MvPolynomial Real Finset OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ : Type*} {q : σ} {z : σ → ℂ} {w : σ → ℝ} {B N T J j a c : ℕ}
  {E : ℝ}

theorem weight_mono_scaled {w v : σ → ℝ} {M : ℝ}
    (h : ∀ i, w i ≤ v i * M) (m : σ →₀ ℕ) :
    Finsupp.weight w m ≤ Finsupp.weight v m * M := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [nsmul_eq_mul, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

namespace TranslationCost

theorem multiplier_cost (hz : TranslationCost q B N z w E) {n : ℕ}
    (hn : n ≤ N) {D Y : MvPolynomial σ ℤ} {V W : ℝ}
    (hD : Cost (MvPolynomial.translate z (MvPolynomial.map (Int.castRingHom ℂ) D)) V)
    (hY : Cost (MvPolynomial.translate z (MvPolynomial.map (Int.castRingHom ℂ) Y)) W)
    (b m : ℕ) :
    Cost (MvPolynomial.translate z (multiplier ℂ q B n b m D Y))
      (b * V + (n * w q + E + m * W)) := by
  rw [multiplier, map_mul, map_pow, map_mul, map_pow]
  exact (hD.pow b).mul ((hz.binomial _ hn 1 (by simp)).mul (hY.pow m))

theorem probeEntry_le (hz : TranslationCost q B N z w E) {i : σ →₀ ℕ}
    (hT : 0 < T) (hi : i q < N * T) (ha : a < N * T) (hc : c < N * T)
    {P : MvPolynomial σ ℂ} {V : ℝ}
    (hP : Cost (MvPolynomial.translate z P) V) (J : ℕ) (u : σ →₀ ℕ) :
    ‖probeEntry q B N T J z u P i a c‖ ≤
      exp (J * log N.lcmUpto +
        (V + (Finsupp.weight w i + ((a : ℝ) + c) * w q + 3 * T * E))) := by
  rw [probeEntry, map_mul]
  exact (hP.mul (hz.free_cost hT hi ha hc)).scaled_coeff_le N J u

theorem weighted_probe_le (hz : TranslationCost q B N z w E)
    {I : Bool → Finset (σ →₀ ℕ)}
    (hT : 0 < T) (hi : ∀ b, ∀ i ∈ I b, i q < N * T)
    (ha : a < N * T) (hc : c < N * T)
    {P : MvPolynomial σ ℂ} {V : ℝ} (hP : Cost (MvPolynomial.translate z P) V)
    {R : Bool → ℝ} (hrow : ∀ b, ∀ i ∈ I b, Finsupp.weight w i ≤ R b)
    {G : ℝ} (hTag : ((a : ℝ) + c) * w q ≤ G)
    (J : ℕ) (alt : Bool) (row : Decode.Row I) (u : Mon σ j) :
    ‖coupledProbe q B N T J j I P z alt a c row u‖ ≤
      exp (J * log N.lcmUpto + ((blockExponent T J alt : ℝ) * V +
        (R alt + G + 3 * T * E))) := by
  rw [coupledProbe, Matrix.of_apply]
  split
  next hr =>
    have h := hP.pow (blockExponent T J alt)
    rw [← map_pow] at h
    apply (hz.probeEntry_le hT (hi _ _ row.2.property) ha hc h J u.val).trans
    apply Real.exp_le_exp.mpr
    have hh := (hrow _ _ row.2.property).trans_eq (congrArg R hr)
    linarith only [hh, hTag]
  next =>
    rw [norm_zero]
    exact Real.exp_nonneg _

end TranslationCost

noncomputable def probeBudget (N T : ℕ) (R : Bool → ℝ) (G V E : ℝ) (alt : Bool) : ℝ :=
  R alt + G + (if alt then T * V else 0) + 4 * T * E + 7 * T * N

theorem coarse_budget_le {R : Bool → ℝ} {G V : ℝ}
    (hJ : J ≤ T) (hV : 0 ≤ V) (hE : 0 ≤ E) (alt : Bool) :
    J * log N.lcmUpto + ((blockExponent T J alt : ℝ) * (V + E) +
      (R alt + G + 3 * T * E)) ≤ probeBudget N T R G V E alt := by
  have h₁ := mul_le_mul_of_nonneg_left (log_lcmUpto_le N) (Nat.cast_nonneg J)
  have h₂ := mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α := ℝ)).mpr hJ) (Nat.cast_nonneg (α := ℝ) N)
  have h₃ : ((T - 2 * J : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T (2 * J)
  have h₄ := mul_le_mul_of_nonneg_right h₃ (add_nonneg hV hE)
  have h₅ := mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hE
  cases alt <;> simp only [probeBudget, blockExponent, Bool.false_eq_true,
    ite_false, ite_true, Nat.cast_zero, zero_mul] <;> linarith only [h₁, h₂, h₄, h₅]

theorem coupledProbe_bound (hz : TranslationCost q B N z w E)
    {I : Bool → Finset (σ →₀ ℕ)}
    (hT : 0 < T) (hJ : J ≤ T) (hi : ∀ b, ∀ i ∈ I b, i q < N * T)
    (ha : a < N * T) (hc : c < N * T)
    {P : MvPolynomial σ ℂ} {V : ℝ} (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hP : Cost (MvPolynomial.translate z P) (V + E))
    {R : Bool → ℝ} (hrow : ∀ b, ∀ i ∈ I b, Finsupp.weight w i ≤ R b)
    {G : ℝ} (hTag : ((a : ℝ) + c) * w q ≤ G)
    (alt : Bool) (row : Decode.Row I) (u : Mon σ j) :
    ‖coupledProbe q B N T J j I P z alt a c row u‖ ≤ exp (probeBudget N T R G V E alt) :=
  (hz.weighted_probe_le hT hi ha hc hP hrow hTag J alt row u).trans
    (Real.exp_le_exp.mpr (coarse_budget_le hJ hV hE alt))

end Consecutive.Fibre
end
end FileFibreEntryBound
