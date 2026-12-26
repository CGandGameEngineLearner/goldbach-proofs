import Conjectures.Erdos.P388.Part041
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Binomial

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

-- Runs.FibreBasis
section FileFibreBasis
section
noncomputable section

namespace Consecutive.Fibre

open Polynomial

def basisFactor (B m : ℕ) : ℕ := if m = 0 then 1 else B

def binomialPoly (K : Type*) [Field K] (B m : ℕ) : K[X] :=
  C ((basisFactor B m : K) / (m.factorial : K)) * ascPochhammer K m

def basisPoly (K : Type*) [Field K] (B T a : ℕ) : K[X] :=
  binomialPoly K B (a / T) ^ (T - a % T) *
    binomialPoly K B (a / T + 1) ^ (a % T)

variable {K L : Type*} [Field K] [Field L]
  {B T N a m : ℕ}

@[simp] theorem binomialPoly_zero (K : Type*) [Field K] (B : ℕ) :
    binomialPoly K B 0 = 1 := by
  simp [binomialPoly, basisFactor]

@[simp] theorem basisPoly_zero (K : Type*) [Field K] (B T : ℕ) :
    basisPoly K B T 0 = 1 := by
  simp [basisPoly]

theorem map_binomialPoly (f : K →+* L) (B m : ℕ) :
    (binomialPoly K B m).map f = binomialPoly L B m := by
  simp [binomialPoly]

theorem map_basisPoly (f : K →+* L) (B T a : ℕ) :
    (basisPoly K B T a).map f = basisPoly L B T a := by
  simp [basisPoly, map_binomialPoly]

theorem cast_ne_zero_of_dvd {m n : ℕ} (hn : (n : K) ≠ 0) (hd : m ∣ n) :
    (m : K) ≠ 0 := by
  rintro h
  obtain ⟨k, hk⟩ := hd
  apply hn
  rw [hk, Nat.cast_mul, h, zero_mul]

theorem basis_nonzero_of_prime (K : Type*) [Field K] {p : ℕ} [CharP K p]
    (hp : p.Prime) (hpN : N < p) (hpB : ¬p ∣ B) :
    (B : K) ≠ 0 ∧ (N.factorial : K) ≠ 0 := by
  rw [ne_eq, ne_eq, CharP.cast_eq_zero_iff K p, CharP.cast_eq_zero_iff K p,
    hp.dvd_factorial]
  exact ⟨hpB, hpN.not_ge⟩

theorem basisFactor_ne_zero (hB : (B : K) ≠ 0) (m : ℕ) :
    (basisFactor B m : K) ≠ 0 := by
  unfold basisFactor
  split
  · simp
  · exact hB

theorem binomialPoly_ne_zero (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hm : m ≤ N) : binomialPoly K B m ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr (div_ne_zero (basisFactor_ne_zero hB m)
    (cast_ne_zero_of_dvd hN (Nat.factorial_dvd_factorial hm))))
    (monic_ascPochhammer K m).ne_zero

theorem natDegree_binomialPoly (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hm : m ≤ N) : (binomialPoly K B m).natDegree = m := by
  rw [binomialPoly, natDegree_C_mul (div_ne_zero (basisFactor_ne_zero hB m)
    (cast_ne_zero_of_dvd hN (Nat.factorial_dvd_factorial hm))), ascPochhammer_natDegree]

theorem basis_exponent_eq (hT : 0 < T) (a : ℕ) :
    (T - a % T) * (a / T) + a % T * (a / T + 1) = a := by
  calc
    _ = a % T + (T - a % T + a % T) * (a / T) := by ring
    _ = a := by rw [Nat.sub_add_cancel (Nat.mod_lt a hT).le, Nat.mod_add_div]

theorem basisPoly_ne_zero (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (ha : a < N * T) : basisPoly K B T a ≠ 0 := by
  have he := (Nat.div_lt_iff_lt_mul hT).mpr ha
  exact mul_ne_zero (pow_ne_zero _ (binomialPoly_ne_zero hB hN he.le))
    (pow_ne_zero _ (binomialPoly_ne_zero hB hN (Nat.succ_le_of_lt he)))

theorem natDegree_basisPoly (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (ha : a < N * T) : (basisPoly K B T a).natDegree = a := by
  have he := (Nat.div_lt_iff_lt_mul hT).mpr ha
  rw [basisPoly, natDegree_mul (pow_ne_zero _ (binomialPoly_ne_zero hB hN he.le))
    (pow_ne_zero _ (binomialPoly_ne_zero hB hN (Nat.succ_le_of_lt he))),
    natDegree_pow, natDegree_pow, natDegree_binomialPoly hB hN he.le,
    natDegree_binomialPoly hB hN (Nat.succ_le_of_lt he), basis_exponent_eq hT]

theorem coeff_basisPoly_ne_zero (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (ha : a < N * T) : (basisPoly K B T a).coeff a ≠ 0 := by
  have h := leadingCoeff_ne_zero.mpr (basisPoly_ne_zero hB hN hT ha)
  rwa [← coeff_natDegree, natDegree_basisPoly hB hN hT ha] at h

end Consecutive.Fibre
end
end
end FileFibreBasis

-- Runs.FibreMono
section FileFibreMono
section
noncomputable section

namespace Consecutive.Fibre

open MvPolynomial Finset

variable {σ K : Type*} [Field K]

def liftUniv (q : σ) (p : Polynomial K) : MvPolynomial σ K := Polynomial.aeval (X q) p

def basisMonomial (K : Type*) [Field K] (q : σ) (B T : ℕ) (m : σ →₀ ℕ) :
    MvPolynomial σ K :=
  liftUniv q (basisPoly K B T (m q)) * monomial (m.erase q) 1

theorem liftUniv_eq_sum (q : σ) (p : Polynomial K) :
    liftUniv q p = ∑ i ∈ p.support, monomial (Finsupp.single q i) (p.coeff i) := by
  rw [liftUniv, Polynomial.aeval_def, MvPolynomial.algebraMap_eq,
    Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp only [C_mul_X_pow_eq_monomial]

theorem liftUniv_mul_eq_sum (q : σ) (p : Polynomial K) (m : σ →₀ ℕ) :
    liftUniv q p * monomial m 1 =
      ∑ i ∈ p.support, monomial (Finsupp.single q i + m) (p.coeff i) := by
  rw [liftUniv_eq_sum, Finset.sum_mul]
  simp only [monomial_mul_monomial, mul_one]

theorem coeff_basisMonomial [DecidableEq σ] (K : Type*) [Field K] (q : σ) (B T : ℕ)
    (m n : σ →₀ ℕ) :
    coeff n (basisMonomial K q B T m) =
      if Finsupp.single q (n q) + m.erase q = n then
        (basisPoly K B T (m q)).coeff (n q) else 0 := by
  rw [basisMonomial, liftUniv_mul_eq_sum, coeff_sum_apply]
  simp only [coeff_monomial]
  rw [sum_eq_single (n q)]
  · intro i _ hi
    apply ite_eq_right
    intro he
    have hx := congrArg (fun s : σ →₀ ℕ => s q) he
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.erase_same, add_zero] at hx
    exact hi hx
  · intro hn
    rw [Polynomial.mem_support_iff, not_ne_iff] at hn
    rw [hn, ite_self]

theorem coeff_basisMonomial_self (K : Type*) [Field K] (q : σ) (B T : ℕ)
    (m : σ →₀ ℕ) :
    coeff m (basisMonomial K q B T m) = (basisPoly K B T (m q)).coeff (m q) := by
  classical
  rw [coeff_basisMonomial, ite_eq_left (Finsupp.single_add_erase _ _)]

variable {B N T : ℕ} {q : σ} {m n : σ →₀ ℕ}

theorem support_basisMonomial (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hm : m q < N * T)
    (hn : n ∈ (basisMonomial K q B T m).support) :
    Finsupp.single q (n q) + m.erase q = n ∧ n q ≤ m q := by
  classical
  have hn : coeff n (basisMonomial K q B T m) ≠ 0 := MvPolynomial.mem_support_iff.mp hn
  rw [coeff_basisMonomial] at hn
  split at hn
  next he =>
    have hn' := Polynomial.le_natDegree_of_mem_supp _ (Polynomial.mem_support_iff.mpr hn)
    rw [natDegree_basisPoly hB hN hT hm] at hn'
    exact ⟨he, hn'⟩
  next => exact False.elim (hn rfl)

theorem strict_drop_basisMonomial (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hm : m q < N * T)
    (hn : n ∈ (basisMonomial K q B T m).support) :
    m = n ∨ n q < m q := by
  obtain ⟨he, hle⟩ := support_basisMonomial hB hN hT hm hn
  rcases eq_or_lt_of_le hle with h | h
  · left
    rwa [h, Finsupp.single_add_erase] at he
  · exact Or.inr h

theorem weight_basisMonomial {w : σ → ℝ} (hw : 0 ≤ w q)
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hm : m q < N * T)
    (hn : n ∈ (basisMonomial K q B T m).support) :
    Finsupp.weight w n ≤ Finsupp.weight w m := by
  obtain ⟨he, hle⟩ := support_basisMonomial hB hN hT hm hn
  calc
    _ = Finsupp.weight w (Finsupp.single q (n q) + m.erase q) := by rw [he]
    _ ≤ Finsupp.weight w (Finsupp.single q (m q) + m.erase q) := by
      rw [map_add, map_add, Finsupp.weight_single, Finsupp.weight_single,
        nsmul_eq_mul, nsmul_eq_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hw) _
    _ = _ := by rw [Finsupp.single_add_erase]

theorem basisMonomial_support_rowset [Finite σ] {w : σ → ℝ} (hw : ∀ i, 0 < w i)
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0) (hT : 0 < T)
    (hm : m q < N * T) {L : ℝ} (hmL : m ∈ Decode.rowset hw L) :
    (basisMonomial K q B T m).support ⊆ Decode.rowset hw L := by
  intro n hn
  exact (Decode.mem_rowset hw).mpr ((weight_basisMonomial (hw q).le hB hN hT hm hn).trans
    ((Decode.mem_rowset hw).mp hmL))

end Consecutive.Fibre
end
end
end FileFibreMono

-- Runs.FibreRows
section FileFibreRows
section
noncomputable section

namespace Consecutive.Fibre

open MvPolynomial Finset OAI.NumberTheory.Transcendence.PolyAction

variable {K σ τ : Type*} [Field K]

theorem det_of_strict_drop {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (w : ι → ℕ)
    (h : ∀ i j, A i j ≠ 0 → i = j ∨ w j < w i) :
    A.det = ∏ i, A i i := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro e _ he
    suffices hz : ∃ i, A (e i) i = 0 by
      obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (f := fun j => A (e j) j) (Finset.mem_univ i) hi, smul_zero]
    by_contra! hn
    have hle : ∀ i, w i ≤ w (e i) := by
      intro i
      rcases h _ _ (hn i) with hi | hi
      · rw [hi]
      · exact hi.le
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ i := by
      by_contra! hh
      exact he (Equiv.ext hh)
    have hlt : ∑ i, w i < ∑ i, w (e i) :=
      Finset.sum_lt_sum (fun i _ => hle i)
        ⟨i, Finset.mem_univ _, (h _ _ (hn i)).resolve_left hi⟩
    rw [Equiv.sum_comp e w] at hlt
    exact lt_irrefl _ hlt
  · simp

variable [DecidableEq τ]

def rowChange (K : Type*) [Field K] (q : σ) (B N T J₀ : ℕ)
    (I : τ → Finset (σ →₀ ℕ)) : Matrix (Decode.Row I) (Decode.Row I) K :=
  Matrix.of fun r c => (N.lcmUpto : K) ^ J₀ *
    coeff c.2.val (if r.1 = c.1 then basisMonomial K q B T r.2.val else 0)

def binomialProbe (q : σ) (B N T J₀ J : ℕ) (I : τ → Finset (σ →₀ ℕ))
    (h : τ → MvPolynomial σ K) (x : σ → K) (b : τ) :
    Matrix (Decode.Row I) (Mon σ J) K :=
  Matrix.of fun r j => if r.1 = b then
    (N.lcmUpto : K) ^ J₀ *
      coeff j.val (translate x (h b * basisMonomial K q B T r.2.val)) else 0

variable [Fintype τ] {I : τ → Finset (σ →₀ ℕ)} {q : σ} {B N T : ℕ}

omit [Fintype τ] in
theorem rowChange_strict_drop (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hm : ∀ b, ∀ m ∈ I b, m q < N * T) (J₀ : ℕ)
    (r c : Decode.Row I) (h : rowChange K q B N T J₀ I r c ≠ 0) :
    r = c ∨ c.2.val q < r.2.val q := by
  obtain ⟨b, m⟩ := r
  obtain ⟨u, n⟩ := c
  by_cases hu : b = u
  · subst u
    simp only [rowChange, Matrix.of_apply] at h
    have hn : n.val ∈ (basisMonomial K q B T m.val).support :=
      MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h)
    rcases strict_drop_basisMonomial hB hN hT (hm b m.val m.property) hn with he | he
    · exact Or.inl (congrArg (Sigma.mk b) (Subtype.ext he))
    · exact Or.inr he
  · simp [rowChange, hu] at h

theorem rowChange_det_ne_zero [DecidableEq σ]
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hm : ∀ b, ∀ m ∈ I b, m q < N * T) (J₀ : ℕ) :
    (rowChange K q B N T J₀ I).det ≠ 0 := by
  rw [det_of_strict_drop _ (fun r : Decode.Row I => r.2.val q)
    (rowChange_strict_drop hB hN hT hm J₀)]
  apply Finset.prod_ne_zero_iff.mpr
  intro r _
  rw [rowChange, Matrix.of_apply, ite_eq_left rfl, coeff_basisMonomial_self]
  exact mul_ne_zero
    (pow_ne_zero _ (cast_ne_zero_of_dvd hN (Nat.lcmUpto_dvd_factorial _)))
    (coeff_basisPoly_ne_zero hB hN hT (hm _ _ r.2.property))

theorem rowChange_inv_mul [DecidableEq σ]
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hm : ∀ b, ∀ m ∈ I b, m q < N * T) (J₀ : ℕ) :
    (rowChange K q B N T J₀ I)⁻¹ * rowChange K q B N T J₀ I = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (rowChange_det_ne_zero hB hN hT hm J₀))

theorem rowChange_mul_probe_of_support
    (hs : ∀ b, ∀ m ∈ I b, (basisMonomial K q B T m).support ⊆ I b)
    (N J₀ J : ℕ) (h : τ → MvPolynomial σ K) (x : σ → K) (b : τ) :
    rowChange K q B N T J₀ I * Decode.probe J I h x b =
      binomialProbe q B N T J₀ J I h x b := by
  ext r j
  let P : τ → MvPolynomial σ K :=
    fun t => if r.1 = t then basisMonomial K q B T r.2.val else 0
  have hp : ∀ t, (P t).support ⊆ I t := by
    intro t
    unfold P
    split
    next he =>
      subst t
      exact hs _ _ r.2.property
    next => simp
  rw [Matrix.mul_apply]
  change (∑ c : Decode.Row I, ((N.lcmUpto : K) ^ J₀ *
    coeff c.2.val (P c.1)) * Decode.probe J I h x b c j) = _
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [Decode.blockPair hp x h b j]
  by_cases he : r.1 = b <;> simp [P, binomialProbe, he]

theorem rowChange_mul_probe [Finite σ] {w : σ → ℝ}
    (hw : ∀ i, 0 < w i) (L : τ → ℝ)
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0) (hT : 0 < T)
    (hm : ∀ b, ∀ m ∈ Decode.rowset hw (L b), m q < N * T)
    (J₀ J : ℕ) (h : τ → MvPolynomial σ K) (x : σ → K) (b : τ) :
    rowChange K q B N T J₀ (fun t => Decode.rowset hw (L t)) *
      Decode.probe J (fun t => Decode.rowset hw (L t)) h x b =
    binomialProbe q B N T J₀ J (fun t => Decode.rowset hw (L t)) h x b :=
  rowChange_mul_probe_of_support
    (fun t m htm => basisMonomial_support_rowset hw hB hN hT (hm t m htm) htm) _ _ _ _ _ _

end Consecutive.Fibre
end
end
end FileFibreRows

-- Runs.FibreTags
section FileFibreTags
section
noncomputable section

namespace Consecutive.Fibre

open Polynomial Finset

variable {K : Type*} [Field K] {B N T L : ℕ}

def tagChange (K : Type*) [Field K] (B T L : ℕ) : Matrix (Fin L) (Fin L) K :=
  Matrix.of fun i j => (basisPoly K B T i.val).coeff j.val

theorem tagChange_det_ne_zero (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hL : L ≤ N * T) : (tagChange K B T L).det ≠ 0 := by
  rw [det_of_strict_drop _ Fin.val]
  · apply Finset.prod_ne_zero_iff.mpr
    exact fun i _ => coeff_basisPoly_ne_zero hB hN hT (i.isLt.trans_le hL)
  · intro i j hij
    have hj : j.val ∈ (basisPoly K B T i.val).support := Polynomial.mem_support_iff.mpr hij
    have h := Polynomial.le_natDegree_of_mem_supp _ hj
    rw [natDegree_basisPoly hB hN hT (i.isLt.trans_le hL)] at h
    exact (eq_or_lt_of_le h).imp_left (fun he => Fin.ext he.symm)

theorem tagChange_inv_mul (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hL : L ≤ N * T) :
    (tagChange K B T L)⁻¹ * tagChange K B T L = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (tagChange_det_ne_zero hB hN hT hL))

theorem tagChange_eval₂ {R : Type*} [CommRing R] (f : K →+* R) (x : R)
    (hB : (B : K) ≠ 0) (hN : (N.factorial : K) ≠ 0)
    (hT : 0 < T) (hL : L ≤ N * T) (i : Fin L) :
    ∑ j : Fin L, f (tagChange K B T L i j) * x ^ j.val =
      (basisPoly K B T i.val).eval₂ f x := by
  have hdeg : (basisPoly K B T i.val).natDegree < L :=
    (natDegree_basisPoly hB hN hT (i.isLt.trans_le hL)).trans_lt i.isLt
  rw [eval₂_eq_sum, Polynomial.sum_over_range' _ (by simp) _ hdeg,
    ← Fin.sum_univ_eq_sum_range]
  rfl

variable {σ : Type*} {w : σ → ℝ}

theorem weight_nonneg (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) : 0 ≤ Finsupp.weight w m := by
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun i _ => nsmul_nonneg (hw i) _

theorem weight_decompose (w : σ → ℝ) (m : σ →₀ ℕ) (q : σ) :
    Finsupp.weight w m = (m q : ℝ) * w q + Finsupp.weight w (m.erase q) := by
  simpa only [map_add, Finsupp.weight_single, nsmul_eq_mul] using
    congrArg (Finsupp.weight w) (Finsupp.single_add_erase q m).symm

theorem index_of_budget {k U : ℕ} {c C : ℝ} (hw : ∀ i, 0 ≤ w i)
    {q : σ} (hq : c ≤ k * w q) (hU : C < U * c) (hT : 0 < T)
    {m : σ →₀ ℕ} (hm : Finsupp.weight w m ≤ C * T) : m q < U * k * T := by
  rw [weight_decompose w m q] at hm
  by_contra! h
  have h' : (U : ℝ) * k * T ≤ m q := by exact_mod_cast h
  have h₁ := mul_lt_mul_of_pos_right hU (show (0 : ℝ) < T by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hq (show 0 ≤ (U : ℝ) * T by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h' (hw q)
  linarith only [h₁, h₂, h₃, hm, weight_nonneg hw (m.erase q)]

theorem rowset_index_lt [Finite σ] {τ : Type*} {k U : ℕ} {c C : ℝ}
    (hw : ∀ i, 0 < w i) {q : σ} (hq : c ≤ k * w q) (hU : C < U * c) (hT : 0 < T)
    {L : τ → ℝ} (hL : ∀ b, L b ≤ C * T) :
    ∀ b, ∀ m ∈ Decode.rowset hw (L b), m q < U * k * T :=
  fun b _ hm => index_of_budget (fun i => (hw i).le) hq hU hT
    (((Decode.mem_rowset hw).mp hm).trans (hL b))

end Consecutive.Fibre
end
end
end FileFibreTags

-- Runs.FibreDilate
section FileFibreDilate
section
noncomputable section

namespace Consecutive.Fibre

open MvPolynomial Finset

variable {σ A K : Type*} [CommRing A] [CommRing K]

def dilate (L : ℕ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  bind₁ fun i => C (L : K) * X i

theorem dilate_monomial (L : ℕ) (m : σ →₀ ℕ) (c : K) :
    dilate L (monomial m c) = monomial m ((L : K) ^ m.degree * c) := by
  rw [dilate, bind₁_monomial, monomial_eq]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.prod,
    Finsupp.degree_apply, map_mul, map_pow]
  ring

theorem coeff_dilate (L : ℕ) (m : σ →₀ ℕ) (p : MvPolynomial σ K) :
    coeff m (dilate L p) = (L : K) ^ m.degree * coeff m p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum_apply]
  rw [Finset.sum_eq_single m]
  · rw [dilate_monomial]
    exact (MvPolynomial.coeff_monomial _ _ _).trans (ite_eq_left rfl)
  · intro i _ hi
    rw [dilate_monomial]
    exact (MvPolynomial.coeff_monomial _ _ _).trans (ite_eq_right hi)
  · intro hm
    have hz := MvPolynomial.notMem_support_iff.mp hm
    rw [dilate_monomial, hz, mul_zero, map_zero, coeff_zero_apply]

theorem constantCoeff_dilate (L : ℕ) (p : MvPolynomial σ K) :
    constantCoeff (dilate L p) = constantCoeff p := by
  change coeff 0 (dilate L p) = coeff 0 p
  rw [coeff_dilate, map_zero, pow_zero, one_mul]

def integralJets (σ : Type*) (f : A →+* K) (L : ℕ) : Subring (MvPolynomial σ K) :=
  (MvPolynomial.map f).range.comap (dilate L).toRingHom

variable {L J : ℕ} {f : A →+* K} {p q : MvPolynomial σ K}

theorem mem_integralJets_iff :
    p ∈ integralJets σ f L ↔ ∃ P : MvPolynomial σ A, MvPolynomial.map f P = dilate L p :=
  Iff.rfl

theorem monomial_mem_integralJets {m : σ →₀ ℕ} {c : K}
    (h : (L : K) ^ m.degree * c ∈ f.range) : monomial m c ∈ integralJets σ f L := by
  obtain ⟨r, hr⟩ := h
  exact mem_integralJets_iff.mpr ⟨monomial m r, by rw [map_monomial, hr, dilate_monomial]⟩

theorem C_mem_integralJets {x : K} (hx : x ∈ f.range) (L : ℕ) :
    C x ∈ integralJets σ f L := by
  obtain ⟨r, hr⟩ := hx
  exact mem_integralJets_iff.mpr ⟨C r, by rw [map_C, hr, dilate, bind₁_C_right]⟩

theorem X_mem_integralJets (f : A →+* K) (L : ℕ) (i : σ) :
    X i ∈ integralJets σ f L := by
  apply mem_integralJets_iff.mpr
  exact ⟨C (L : A) * X i, by rw [map_mul, map_C, map_natCast, map_X, dilate, bind₁_X_right]⟩

theorem integralJets_coeff (hp : p ∈ integralJets σ f L)
    {k : σ →₀ ℕ} (hk : k.degree ≤ J) :
    ∃ r : A, f r = (L : K) ^ J * coeff k p := by
  obtain ⟨P, hP⟩ := mem_integralJets_iff.mp hp
  refine ⟨(L : A) ^ (J - k.degree) * coeff k P, ?_⟩
  rw [map_mul, map_pow, map_natCast, ← coeff_map_apply, hP, coeff_dilate,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

theorem constantCoeff_of_scaled {P : MvPolynomial σ A} (hP : MvPolynomial.map f P = dilate L p) :
    f (constantCoeff P) = constantCoeff p := by
  rw [← constantCoeff_map, hP, constantCoeff_dilate]

theorem integralJets_dvd (hf : Function.Injective f) (hp : p ∈ integralJets σ f L)
    (hq : q ∈ integralJets σ f L) {M c : A} (hc : f c = constantCoeff p)
    (hMc : M ∣ c) (b : ℕ) {k : σ →₀ ℕ} (hk : k.degree ≤ J) :
    ∃ r : A, M ^ (b - J) ∣ r ∧ f r = (L : K) ^ J * coeff k (p ^ b * q) := by
  obtain ⟨P, hP⟩ := mem_integralJets_iff.mp hp
  obtain ⟨Q, hQ⟩ := mem_integralJets_iff.mp hq
  have hP₀ : constantCoeff P = c := hf ((constantCoeff_of_scaled hP).trans hc.symm)
  have hdiv : constantCoeff P ^ (b - J) ∣ coeff k (P ^ b * Q) := by
    simpa only [Finset.prod_singleton] using
      OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul
        ({()} : Finset Unit) (fun _ => P) (fun _ => b) Q k hk
  rw [hP₀] at hdiv
  refine ⟨(L : A) ^ (J - k.degree) * coeff k (P ^ b * Q),
    dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hMc _).trans hdiv) _, ?_⟩
  have he : MvPolynomial.map f (P ^ b * Q) = dilate L (p ^ b * q) := by
    rw [map_mul, map_pow, hP, hQ, map_mul, map_pow]
  rw [map_mul, map_pow, map_natCast, ← coeff_map_apply, he, coeff_dilate,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

end Consecutive.Fibre
end
end
end FileFibreDilate

-- Runs.FibreForms
section FileFibreForms
section
noncomputable section

namespace Consecutive.Fibre

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {σ K : Type*} [Field K]

def shiftedFactor (K : Type*) [Field K] (q : σ) (B n : ℕ) (v : ℤ) : MvPolynomial σ K :=
  liftUniv q ((binomialPoly K B n).comp (Polynomial.X + Polynomial.C (v : K)))

def multiplier (K : Type*) [Field K] (q : σ) (B n b m : ℕ) (D Y : MvPolynomial σ ℤ) :
    MvPolynomial σ K :=
  MvPolynomial.map (Int.castRingHom K) D ^ b *
    (shiftedFactor K q B n 1 * MvPolynomial.map (Int.castRingHom K) Y ^ m)

def tag (K : Type*) [Field K] (q : σ) (B T a : ℕ) : MvPolynomial σ K :=
  liftUniv q (basisPoly K B T a)

def freeProduct (K : Type*) [Field K] (q : σ) (B T : ℕ) (i : σ →₀ ℕ) (a c : ℕ) :
    MvPolynomial σ K :=
  basisMonomial K q B T i * (tag K q B T a * tag K q B T c)

def probeEntry (q : σ) (B N T J : ℕ) (z : σ → K) (u : σ →₀ ℕ)
    (P : MvPolynomial σ K) (i : σ →₀ ℕ) (a c : ℕ) : K :=
  (N.lcmUpto : K) ^ J * coeff u (translate z (P * freeProduct K q B T i a c))

def blockExponent (T J : ℕ) (b : Bool) : ℕ := if b then T - 2 * J else 0

def coupledProbe (q : σ) (B N T J j : ℕ)
    (I : Bool → Finset (σ →₀ ℕ)) (P : MvPolynomial σ K)
    (z : σ → K) (b : Bool) (a c : ℕ) : Matrix (Decode.Row I) (Mon σ j) K :=
  Matrix.of fun r u => if r.1 = b then
    probeEntry q B N T J z u.val (P ^ blockExponent T J b) r.2.val a c else 0

@[simp] theorem tag_zero (K : Type*) [Field K] (q : σ) (B T : ℕ) : tag K q B T 0 = 1 := by
  rw [tag, liftUniv, basisPoly_zero, map_one]

@[simp] theorem freeProduct_zero (K : Type*) [Field K] (q : σ) (B T : ℕ) (i : σ →₀ ℕ) :
    freeProduct K q B T i 0 0 = basisMonomial K q B T i := by
  rw [freeProduct, tag_zero, one_mul, mul_one]

theorem coupledProbe_zero (q : σ) (B N T J j : ℕ) (I : Bool → Finset (σ →₀ ℕ))
    (P : MvPolynomial σ K) (z : σ → K) (b : Bool) :
    coupledProbe q B N T J j I P z b 0 0 =
      binomialProbe q B N T J j I (fun t => P ^ blockExponent T J t) z b := by
  ext r u
  simp only [coupledProbe, Matrix.of_apply, binomialProbe, probeEntry, freeProduct_zero]

theorem translate_liftUniv (z : σ → K) (q : σ) (p : Polynomial K) :
    translate z (liftUniv q p) =
      liftUniv q (p.comp (Polynomial.C (z q) + Polynomial.X)) := by
  have he : (translate z).comp (Polynomial.aeval (X q)) = Polynomial.aeval (C (z q) + X q) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, Polynomial.aeval_X, translate_X, Polynomial.aeval_X]
  rw [liftUniv, liftUniv, ← AlgHom.comp_apply, he, Polynomial.aeval_comp, map_add,
    Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]

theorem translate_shiftedFactor (z : σ → K) (q : σ) (B n : ℕ) (v : ℤ) :
    translate z (shiftedFactor K q B n v) =
      liftUniv q ((binomialPoly K B n).comp (Polynomial.C (z q + v) + Polynomial.X)) := by
  rw [shiftedFactor, translate_liftUniv, Polynomial.comp_assoc, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.C_comp, map_add, add_right_comm]

theorem liftUniv_mul (q : σ) (p r : Polynomial K) :
    liftUniv q (p * r) = liftUniv q p * liftUniv q r := map_mul _ _ _

theorem liftUniv_pow (q : σ) (p : Polynomial K) (a : ℕ) :
    liftUniv q (p ^ a) = liftUniv q p ^ a := map_pow _ _ _

theorem tag_eq (K : Type*) [Field K] (q : σ) (B T a : ℕ) :
    tag K q B T a =
      shiftedFactor K q B (a / T) 0 ^ (T - a % T) *
      shiftedFactor K q B (a / T + 1) 0 ^ (a % T) := by
  unfold tag shiftedFactor
  rw [basisPoly, liftUniv_mul, liftUniv_pow, liftUniv_pow, Int.cast_zero, Polynomial.C_0, add_zero, Polynomial.comp_X, Polynomial.comp_X]

theorem basisMonomial_eq (K : Type*) [Field K] (q : σ) (B T : ℕ) (i : σ →₀ ℕ) :
    basisMonomial K q B T i = tag K q B T (i q) * monomial (i.erase q) 1 := rfl

end Consecutive.Fibre
end
end
end FileFibreForms

-- Runs.FibreBasic
section FileFibreBasic
section
namespace Consecutive.Fibre

open Polynomial

variable {R : Type*} [CommRing R] {S : Subring R}

lemma mul_mem_of_dvd {m n : ℕ} {y : R} (hm : (m : R) * y ∈ S) (h : m ∣ n) :
    (n : R) * y ∈ S := by
  obtain ⟨t, rfl⟩ := h
  rw [Nat.cast_mul, mul_comm (m : R), mul_assoc]
  exact S.mul_mem (natCast_mem S t) hm

lemma gcd_mul_mem {m n : ℕ} {y : R} (hm : (m : R) * y ∈ S) (hn : (n : R) * y ∈ S) :
    (m.gcd n : R) * y ∈ S := by
  have h := congrArg (Int.cast : ℤ → R) (Nat.gcd_eq_gcd_ab m n)
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at h
  rw [h, add_mul, mul_comm (m : R), mul_comm (n : R), mul_assoc, mul_assoc (m.gcdB n : R)]
  exact S.add_mem (S.mul_mem (intCast_mem S _) hm) (S.mul_mem (intCast_mem S _) hn)

variable [BinomialRing R]

lemma factorial_mul_multichoose (x : R) (m : ℕ) :
    (m.factorial : R) * Ring.multichoose x m = (ascPochhammer R m).eval x := by
  rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    ascPochhammer_smeval_eq_eval]

lemma factorial_mul_multichoose_mem {x : R} (hx : x ∈ S) (m : ℕ) :
    (m.factorial : R) * Ring.multichoose x m ∈ S := by
  rw [factorial_mul_multichoose]
  induction m with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_eval]
    exact S.mul_mem ih (S.add_mem hx (natCast_mem S i))

lemma split_multichoose (x : R) (d j : ℕ) :
    ((d + j).choose d : R) * Ring.multichoose x (d + j) =
      Ring.multichoose x d * Ring.multichoose (x + d) j := by
  have h := Ring.choose_add_smul_choose (x + d - 1) d j
  rw [nsmul_eq_mul] at h
  rw [Nat.choose_symm_add, Ring.multichoose_eq, Ring.multichoose_eq x d,
    Ring.multichoose_eq (x + d) j, mul_comm (Ring.choose (x + d - 1) d)]
  rw [show x + ↑d - 1 + ↑j = x + ↑d + ↑j - 1 by abel] at h
  rw [Nat.cast_add, ← add_assoc]
  exact h

lemma translate {b x : R} {m : ℕ} (h : ∀ i ≤ m, b * Ring.multichoose x i ∈ S)
    (v : ℤ) : b * Ring.multichoose (x + v) m ∈ S := by
  induction m generalizing v with
  | zero => simpa using h 0 le_rfl
  | succ m ih =>
    have hsmall := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    induction v using Int.induction_on with
    | zero => simpa only [Int.cast_zero, add_zero] using h (m + 1) le_rfl
    | succ i hi =>
      have ht := hsmall ((i : ℤ) + 1)
      rw [Int.cast_add, Int.cast_one, ← add_assoc] at ht ⊢
      rw [Ring.multichoose_succ_succ, mul_add]
      exact S.add_mem hi ht
    | pred i hi =>
      have ht := Ring.multichoose_succ_succ (x + ↑(-(i : ℤ)) - 1) m
      rw [sub_add_cancel] at ht
      rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, eq_sub_of_add_eq ht.symm, mul_sub]
      exact S.sub_mem hi (hsmall (-(i : ℤ)))

def stage (d L m : ℕ) : ℕ := d.factorial * L ^ (m / d)

lemma stage_dvd {d L i j : ℕ} (hij : i ≤ j) : stage d L i ∣ stage d L j :=
  mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.div_le_div_right hij))

lemma stage_mul_multichoose_mem {d N L : ℕ} {x : R} (hd : 0 < d)
    (hx : x ∈ S) (ha : Ring.multichoose x d ∈ S)
    (hL : ∀ j, d ≤ j → j ≤ N → j.choose d ∣ L) {m : ℕ} (hm : m ≤ N) :
    (stage d L m : R) * Ring.multichoose x m ∈ S := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m d with hlt | hge
    · exact mul_mem_of_dvd (factorial_mul_multichoose_mem hx m)
        ((Nat.factorial_dvd_factorial hlt.le).trans (dvd_mul_right _ _))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
    have ht : (stage d L j : R) * Ring.multichoose (x + d) j ∈ S := by
      have hh : ∀ i ≤ j, (stage d L j : R) * Ring.multichoose x i ∈ S :=
        fun i hi => mul_mem_of_dvd (ih i (by omega) (by omega)) (stage_dvd hi)
      simpa only [Int.cast_natCast] using translate hh (d : ℤ)
    have hc : ((stage d L j * (d + j).choose d : ℕ) : R) *
        Ring.multichoose x (d + j) ∈ S := by
      rw [Nat.cast_mul, mul_assoc, split_multichoose, mul_left_comm]
      exact S.mul_mem ha ht
    refine mul_mem_of_dvd hc ?_
    rw [stage, stage, Nat.add_div_left j hd, pow_succ, ← mul_assoc]
    exact mul_dvd_mul_left _ (hL _ hge hm)

theorem gcd_mul_multichoose_mem {d N L : ℕ} {x : R} (hd : 0 < d)
    (hx : x ∈ S) (ha : Ring.multichoose x d ∈ S)
    (hL : ∀ j, d ≤ j → j ≤ N → j.choose d ∣ L) {m : ℕ} (hm : m ≤ N) (v : ℤ) :
    (N.factorial.gcd (stage d L N) : R) * Ring.multichoose (x + v) m ∈ S := by
  apply translate
  intro i hi
  have hiN := hi.trans hm
  exact gcd_mul_mem
    (mul_mem_of_dvd (factorial_mul_multichoose_mem hx i) (Nat.factorial_dvd_factorial hiN))
    (mul_mem_of_dvd (stage_mul_multichoose_mem hd hx ha hL hiN) (stage_dvd hiN))

local instance (K : Type*) [CommRing K] [BinomialRing K] : HasUniqueDiv K := BinomialRing.toHasUniqueDiv

lemma multichoose_of_root {α a : R} {d : ℕ}
    (h : (ascPochhammer R d).eval (α + 1) = (d.factorial : R) * a) :
    Ring.multichoose (α + 1) d = a := by
  apply (nsmul_right_inj (Nat.factorial_ne_zero d)).mp
  rw [nsmul_eq_mul, nsmul_eq_mul, factorial_mul_multichoose, h]

end Consecutive.Fibre
end
end FileFibreBasic

-- Runs.Fibre
section FileFibre
section
namespace Consecutive.Fibre

open Finset Polynomial

def clearingExponent (d N p : ℕ) : ℕ :=
  if p ≤ d then d.factorial.factorization p + N / d * Nat.log p N
  else N.factorial.factorization p

def clearing (d N : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE N, p ^ clearingExponent d N p

theorem clearing_ne_zero (d N : ℕ) : clearing d N ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero

theorem clearing_pos (d N : ℕ) : 0 < clearing d N :=
  Nat.pos_of_ne_zero (clearing_ne_zero d N)

theorem coprime_clearing {ℓ N : ℕ} (hℓ : ℓ.Prime) (hN : N < ℓ) (d : ℕ) :
    ℓ.Coprime (clearing d N) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  have hlt := (Nat.le_of_mem_primesLE hp).trans_lt hN
  simpa using Nat.coprime_pow_primes 1 (clearingExponent d N p) hℓ
    (Nat.prime_of_mem_primesLE hp) hlt.ne'

theorem factorization_clearing {p N : ℕ} (hp : p.Prime) (hpN : p ≤ N) (d : ℕ) :
    (clearing d N).factorization p = clearingExponent d N p := by
  rw [clearing, Nat.factorization_prod_apply
    (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primesLE hq).ne_zero)]
  rw [Finset.sum_eq_single_of_mem p (Nat.mem_primesLE.mpr ⟨hpN, hp⟩)]
  · rw [hp.factorization_pow, Finsupp.single_eq_same]
  · intro q hq hqp
    rw [(Nat.prime_of_mem_primesLE hq).factorization_pow, Finsupp.single_eq_of_ne hqp.symm]

theorem choose_dvd_lcmUpto {d j N : ℕ} (hd : d ≤ j) (hj : j ≤ N) :
    j.choose d ∣ N.lcmUpto := by
  apply (Nat.factorization_prime_le_iff_dvd (Nat.choose_pos hd).ne'
    (Nat.lcmUpto_ne_zero N)).mp
  intro p hp
  rw [Nat.factorization_lcmUpto N hp]
  exact Nat.factorization_choose_le_log.trans (Nat.log_mono_right hj)

theorem gcd_stage_dvd_clearing (d N : ℕ) :
    N.factorial.gcd (stage d N.lcmUpto N) ∣ clearing d N := by
  have hfac := Nat.factorial_ne_zero N
  have hpow := pow_ne_zero (N / d) (Nat.lcmUpto_ne_zero N)
  apply (Nat.factorization_prime_le_iff_dvd (Nat.gcd_ne_zero_left hfac)
    (clearing_ne_zero d N)).mp
  intro p hp
  rw [stage, Nat.factorization_gcd hfac (mul_ne_zero (Nat.factorial_ne_zero d) hpow),
    Finsupp.inf_apply]
  by_cases hpN : p ≤ N
  · rw [factorization_clearing hp hpN d, clearingExponent]
    split
    · apply inf_le_of_right_le
      rw [Nat.factorization_mul (Nat.factorial_ne_zero d) hpow, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_lcmUpto N hp]
    · exact inf_le_left
  · apply inf_le_of_left_le
    rw [Nat.factorization_factorial_eq_zero_of_lt (lt_of_not_ge hpN)]
    exact Nat.zero_le _

section Values

variable {R : Type*} [CommRing R] [BinomialRing R]

theorem clearing_mul_multichoose_mem {S : Subring R} {α : R} {d N m : ℕ}
    (hd : 0 < d) (hα : α ∈ S) (ha : Ring.multichoose (α + 1) d ∈ S)
    (hm : m ≤ N) (v : ℤ) :
    (clearing d N : R) * Ring.multichoose (α + v) m ∈ S := by
  have h := gcd_mul_multichoose_mem hd (S.add_mem hα S.one_mem) ha
    (fun _ hj hjN => choose_dvd_lcmUpto hj hjN) hm (v - 1)
  rw [Int.cast_sub, Int.cast_one, add_add_sub_cancel] at h
  exact mul_mem_of_dvd h (gcd_stage_dvd_clearing d N)

theorem clearing_mul_multichoose_mem_adjoin {α : R} {a : ℤ} {d N m : ℕ}
    (hd : 0 < d)
    (hroot : (ascPochhammer R d).eval (α + 1) = (d.factorial : R) * (a : R))
    (hm : m ≤ N) (v : ℤ) :
    (clearing d N : R) * Ring.multichoose (α + v) m ∈ Algebra.adjoin ℤ ({α} : Set R) := by
  apply Subalgebra.mem_toSubring.mp
  apply clearing_mul_multichoose_mem hd _ _ hm
  · exact Algebra.subset_adjoin (Set.mem_singleton α)
  · rw [multichoose_of_root hroot]
    exact intCast_mem _ _

noncomputable def normalized (d N : ℕ) (x : R) (m : ℕ) : R :=
  if m = 0 then 1 else (clearing d N : R) * Ring.multichoose x m

theorem normalized_mem_adjoin {α : R} {a : ℤ} {d N m : ℕ}
    (hd : 0 < d)
    (hroot : (ascPochhammer R d).eval (α + 1) = (d.factorial : R) * (a : R))
    (hm : m ≤ N) (v : ℤ) :
    normalized d N (α + v) m ∈ Algebra.adjoin ℤ ({α} : Set R) := by
  unfold normalized
  split
  · exact one_mem _
  · exact clearing_mul_multichoose_mem_adjoin hd hroot hm v

end Values

theorem map_normalized {R T : Type*} [CommRing R] [CommRing T] [BinomialRing R]
    [BinomialRing T] (f : R →+* T) (d N : ℕ) (x : R) (m : ℕ) :
    f (normalized d N x m) = normalized d N (f x) m := by
  unfold normalized
  split <;> simp [Ring.map_multichoose]

end Consecutive.Fibre
end
end FileFibre

-- Runs.FibreJets
section FileFibreJets
section
namespace Consecutive.Fibre

open Polynomial

variable {R : Type*} [CommRing R] {S : Subring R}

section Binomial

variable [BinomialRing R]

lemma add_multichoose_mem {x y b : R} {m : ℕ}
    (hx : ∀ i ≤ m, b * Ring.multichoose x i ∈ S)
    (hy : ∀ i ≤ m, Ring.multichoose y i ∈ S) :
    b * Ring.multichoose (x + y) m ∈ S := by
  rw [Ring.multichoose_eq, show x + y + ↑m - 1 = x + ↑m - 1 + y by abel,
    Ring.add_choose_eq _ (Commute.all _ _), Finset.mul_sum]
  apply S.sum_mem
  intro ij hij
  have hi := Finset.HasAntidiagonal.antidiagonal.fst_le hij
  have hj := Finset.HasAntidiagonal.antidiagonal.snd_le hij
  rw [← mul_assoc, Ring.choose, Ring.choose]
  apply S.mul_mem
  · have he : x + ↑m - 1 - ↑ij.1 + 1 = x + (↑((m : ℤ) - ij.1) : R) := by
      push_cast
      abel
    rw [he]
    exact translate (fun i h => hx i (h.trans hi)) _
  · have he : y - ↑ij.2 + 1 = y + (↑(1 - (ij.2 : ℤ)) : R) := by
      push_cast
      abel
    rw [he]
    have h : ∀ i ≤ ij.2, (1 : R) * Ring.multichoose y i ∈ S := by
      intro i hi
      rw [one_mul]
      exact hy i (hi.trans hj)
    simpa only [one_mul] using translate h (1 - (ij.2 : ℤ))

local instance (K : Type*) [CommRing K] [BinomialRing K] : HasUniqueDiv K := BinomialRing.toHasUniqueDiv

lemma multichoose_lcmUpto_mul_mem {z : R} (hz : z ∈ S) {m N : ℕ} (hm : m ≤ N) :
    Ring.multichoose ((N.lcmUpto : R) * z) m ∈ S := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rw [Ring.multichoose_zero_right]; exact S.one_mem
    | succ j =>
      have ha : ∀ i ≤ j, (1 : R) * Ring.multichoose ((N.lcmUpto : R) * z) i ∈ S := by
        intro i hi
        rw [one_mul]
        exact ih i (Nat.lt_succ_of_le hi) (Nat.le_succ_of_le hi |>.trans hm)
      have hb : Ring.multichoose ((N.lcmUpto : R) * z + 1) j ∈ S := by
        simpa only [one_mul, Int.cast_one] using translate ha 1
      have hdiv : j + 1 ∣ N.lcmUpto :=
        Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hm⟩)
      obtain ⟨k, hk⟩ := hdiv
      suffices he : Ring.multichoose ((N.lcmUpto : R) * z) (j + 1) =
          (k : R) * z * Ring.multichoose ((N.lcmUpto : R) * z + 1) j by
        rw [he]
        exact S.mul_mem (S.mul_mem (natCast_mem S _) hz) hb
      apply (nsmul_right_inj (Nat.succ_ne_zero j)).mp
      have hsplit := split_multichoose ((N.lcmUpto : R) * z) 1 j
      rw [Nat.add_comm, Nat.choose_one_right, Ring.multichoose_one_right, Nat.cast_one] at hsplit
      rw [nsmul_eq_mul, nsmul_eq_mul, hsplit, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← hk]

end Binomial

noncomputable def jetSubring (S : Subring R) (L : ℕ) : Subring R[X] :=
  (mapRingHom S.subtype).range.comap (compRingHom (C (L : R) * X))

theorem mem_jetSubring_iff {L : ℕ} {p : R[X]} :
    p ∈ jetSubring S L ↔ ∀ h : ℕ, (L : R) ^ h * p.coeff h ∈ S := by
  rw [jetSubring, Subring.mem_comap, Polynomial.mem_map_range, S.range_subtype]
  change (∀ h : ℕ, (p.comp (C (L : R) * X)).coeff h ∈ S) ↔ _
  simp only [comp_C_mul_X_coeff]
  simp only [mul_comm]

theorem jetSubring_coeff_mem {L h J : ℕ} {p : R[X]} (hp : p ∈ jetSubring S L) (hh : h ≤ J) :
    (L : R) ^ J * p.coeff h ∈ S := by
  rw [← Nat.cast_pow]
  apply mul_mem_of_dvd _ (pow_dvd_pow L hh)
  rw [Nat.cast_pow]
  exact mem_jetSubring_iff.mp hp h

theorem C_mem_jetSubring {x : R} (hx : x ∈ S) (L : ℕ) : C x ∈ jetSubring S L := by
  apply mem_jetSubring_iff.mpr
  intro h
  cases h with
  | zero => simpa using hx
  | succ n => simp

theorem X_mem_jetSubring (S : Subring R) (L : ℕ) : (X : R[X]) ∈ jetSubring S L := by
  apply mem_jetSubring_iff.mpr
  intro h
  rw [coeff_X]
  split
  · rw [mul_one]
    exact S.pow_mem (natCast_mem S _) _
  · rw [mul_zero]
    exact S.zero_mem

variable [BinomialRing R] [BinomialRing R[X]]

omit [BinomialRing R] in
theorem multichoose_X_mem_jetSubring (S : Subring R) {N m : ℕ} (hm : m ≤ N) :
    Ring.multichoose (X : R[X]) m ∈ jetSubring S N.lcmUpto := by
  rw [jetSubring, Subring.mem_comap, Ring.map_multichoose]
  change Ring.multichoose (X.comp (C (N.lcmUpto : R) * X)) m ∈ _
  rw [X_comp, C_eq_natCast]
  apply multichoose_lcmUpto_mul_mem _ hm
  exact ⟨X, by simp⟩

theorem normalized_mem_jetSubring {d N m : ℕ} {α : R} (hd : 0 < d)
    (hα : α ∈ S) (ha : Ring.multichoose (α + 1) d ∈ S) (hm : m ≤ N) (v : ℤ) :
    normalized d N (C (α + v) + X) m ∈ jetSubring S N.lcmUpto := by
  unfold normalized
  split
  · exact one_mem _
  apply add_multichoose_mem
  · intro i hi
    have h := C_mem_jetSubring (clearing_mul_multichoose_mem hd hα ha (hi.trans hm) v)
      N.lcmUpto
    rw [map_mul, map_natCast, Ring.map_multichoose] at h
    exact h
  · exact fun _ hi => multichoose_X_mem_jetSubring S (hi.trans hm)

theorem normalized_coeff_mem_adjoin {d N m h J : ℕ} {α : R} {a : ℤ}
    (hd : 0 < d)
    (hroot : (ascPochhammer R d).eval (α + 1) = (d.factorial : R) * (a : R))
    (hm : m ≤ N) (hh : h ≤ J) (v : ℤ) :
    (N.lcmUpto : R) ^ J * (normalized d N (C (α + v) + X) m).coeff h ∈
      Algebra.adjoin ℤ ({α} : Set R) := by
  apply Subalgebra.mem_toSubring.mp
  apply jetSubring_coeff_mem _ hh
  apply normalized_mem_jetSubring hd _ _ hm
  · exact Algebra.subset_adjoin (Set.mem_singleton α)
  · rw [multichoose_of_root hroot]
    exact intCast_mem _ _

end Consecutive.Fibre
end
end FileFibreJets

-- Runs.FibreTranslate
section FileFibreTranslate
section
namespace Consecutive.Fibre

open MvPolynomial Finset

variable {σ A K : Type*} [CommRing A] [Field K] [CharZero K]

theorem binomialPoly_comp (K : Type*) [Field K] [CharZero K] (B n : ℕ)
    (x : Polynomial K) :
    (binomialPoly K B n).comp x =
      (basisFactor B n : Polynomial K) * Ring.multichoose x n := by
  have h : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr h)
  rw [binomialPoly, Polynomial.mul_comp, Polynomial.C_comp, ← mul_assoc, ← map_mul,
    mul_div_cancel₀ _ h, Polynomial.C_eq_natCast, Polynomial.C_eq_natCast,
    mul_left_comm (n.factorial : Polynomial K), factorial_mul_multichoose,
    ascPochhammer_eval₂ (Polynomial.C : K →+* Polynomial K)]
  rfl

variable {f : A →+* K} {L N B : ℕ} {q : σ} {z : σ → K}

omit [CharZero K] in
theorem liftUniv_mem_integralJets {p : Polynomial K} (q : σ)
    (hp : p ∈ jetSubring f.range L) : liftUniv q p ∈ integralJets σ f L := by
  rw [liftUniv_eq_sum]
  apply Subring.sum_mem
  intro i _
  apply monomial_mem_integralJets
  rw [Finsupp.degree_single]
  exact mem_jetSubring_iff.mp hp i

omit [CharZero K] in
theorem translate_monomial_mem (hz : ∀ i, z i ∈ f.range) (m : σ →₀ ℕ) (L : ℕ) :
    MvPolynomial.translate z (monomial m 1) ∈ integralJets σ f L := by
  rw [monic_monomial_eq, Finsupp.prod, map_prod]
  apply Subring.prod_mem
  intro i _
  rw [map_pow, translate_X]
  exact Subring.pow_mem _ (Subring.add_mem _ (C_mem_integralJets (hz i) L)
    (X_mem_integralJets _ _ _)) _

omit [CharZero K] in
theorem translate_integerPoly_mem (hz : ∀ i, z i ∈ f.range) (P : MvPolynomial σ ℤ) (L : ℕ) :
    MvPolynomial.translate z (MvPolynomial.map (Int.castRingHom K) P) ∈ integralJets σ f L := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, translate_C, Int.coe_castRingHom]
    exact C_mem_integralJets (intCast_mem _ _) L
  | add p r hp hr =>
    rw [map_add, map_add]
    exact Subring.add_mem _ hp hr
  | mul_X p i hp =>
    rw [map_mul, map_X, map_mul, translate_X]
    exact Subring.mul_mem _ hp (Subring.add_mem _ (C_mem_integralJets (hz i) L)
      (X_mem_integralJets _ _ _))

structure JetLabel (f : A →+* K) (q : σ) (B N : ℕ) (z : σ → K) : Prop where
  entries : ∀ i, z i ∈ f.range
  binomials : ∀ n ≤ N, ∀ v : ℤ,
    (B : K) * Ring.multichoose (z q + v) n ∈ f.range

theorem integer_jetLabel (K : Type*) [Field K] [CharZero K]
    (q : σ) (B N : ℕ) (x : σ → ℤ) :
    JetLabel (Int.castRingHom K) q B N (fun i => (x i : K)) := by
  refine ⟨fun i => intCast_mem _ _, ?_⟩
  intro n _ v
  refine ⟨(B : ℤ) * Ring.multichoose (x q + v) n, ?_⟩
  rw [map_mul, map_natCast, Ring.map_multichoose, map_add, Int.coe_castRingHom]

theorem fibre_jetLabel {α : K} {a : ℤ} {d : ℕ}
    (hd : 0 < d) (hroot : (ascPochhammer K d).eval (α + 1) = (d.factorial : K) * (a : K))
    (u : ℤ) (hzq : z q = α + u)
    (hz : ∀ i, z i ∈ Algebra.adjoin ℤ ({α} : Set K)) (N : ℕ) :
    JetLabel (Algebra.adjoin ℤ ({α} : Set K)).toSubring.subtype q (clearing d N) N z := by
  constructor
  · intro i
    rw [Subring.range_subtype]
    exact hz i
  · intro n hn v
    rw [Subring.range_subtype, hzq, add_assoc, ← Int.cast_add]
    exact clearing_mul_multichoose_mem_adjoin hd hroot hn (u + v)

namespace JetLabel

theorem shifted (h : JetLabel f q B N z) {n : ℕ} (hn : n ≤ N) (v : ℤ) :
    MvPolynomial.translate z (shiftedFactor K q B n v) ∈ integralJets σ f N.lcmUpto := by
  rw [translate_shiftedFactor, binomialPoly_comp]
  apply liftUniv_mem_integralJets
  by_cases hn₀ : n = 0
  · subst n
    simp [basisFactor]
  rw [basisFactor, ite_eq_right hn₀]
  apply add_multichoose_mem
  · intro i hi
    have h₁ := C_mem_jetSubring (h.binomials i (hi.trans hn) v) N.lcmUpto
    rw [map_mul, map_natCast, Ring.map_multichoose] at h₁
    exact h₁
  · exact fun _ hi => multichoose_X_mem_jetSubring _ (hi.trans hn)

theorem tag_mem (h : JetLabel f q B N z) {T a : ℕ} (hT : 0 < T) (ha : a < N * T) :
    MvPolynomial.translate z (tag K q B T a) ∈ integralJets σ f N.lcmUpto := by
  have he := (Nat.div_lt_iff_lt_mul hT).mpr ha
  rw [tag_eq, map_mul, map_pow, map_pow]
  exact Subring.mul_mem _ (Subring.pow_mem _ (h.shifted he.le _) _)
    (Subring.pow_mem _ (h.shifted (Nat.succ_le_of_lt he) _) _)

theorem multiplier_mem (h : JetLabel f q B N z) {n : ℕ} (hn : n ≤ N)
    (b m : ℕ) (D Y : MvPolynomial σ ℤ) :
    MvPolynomial.translate z (multiplier K q B n b m D Y) ∈ integralJets σ f N.lcmUpto := by
  rw [multiplier, map_mul, map_pow, map_mul, map_pow]
  exact Subring.mul_mem _
    (Subring.pow_mem _ (translate_integerPoly_mem h.entries D _) _)
    (Subring.mul_mem _ (h.shifted hn 1)
      (Subring.pow_mem _ (translate_integerPoly_mem h.entries Y _) _))

theorem freeProduct_mem (h : JetLabel f q B N z) {T a c : ℕ} {i : σ →₀ ℕ}
    (hT : 0 < T) (hi : i q < N * T) (ha : a < N * T) (hc : c < N * T) :
    MvPolynomial.translate z (freeProduct K q B T i a c) ∈ integralJets σ f N.lcmUpto := by
  rw [freeProduct, basisMonomial_eq, map_mul, map_mul, map_mul]
  exact Subring.mul_mem _
    (Subring.mul_mem _ (h.tag_mem hT hi) (translate_monomial_mem h.entries _ _))
    (Subring.mul_mem _ (h.tag_mem hT ha) (h.tag_mem hT hc))

theorem probeEntry_mem (h : JetLabel f q B N z) {T J a c : ℕ} {i u : σ →₀ ℕ}
    (hT : 0 < T) (hi : i q < N * T) (ha : a < N * T) (hc : c < N * T)
    (hu : u.degree ≤ J) {P : MvPolynomial σ K}
    (hP : MvPolynomial.translate z P ∈ integralJets σ f N.lcmUpto) :
    probeEntry q B N T J z u P i a c ∈ f.range := by
  rw [probeEntry, map_mul]
  exact integralJets_coeff (Subring.mul_mem _ hP (h.freeProduct_mem hT hi ha hc)) hu

theorem probeEntry_dvd (h : JetLabel f q B N z) (hf : Function.Injective f)
    {T J a c : ℕ} {i u : σ →₀ ℕ}
    (hT : 0 < T) (hi : i q < N * T) (ha : a < N * T) (hc : c < N * T)
    (hu : u.degree ≤ J) {P : MvPolynomial σ K}
    (hP : MvPolynomial.translate z P ∈ integralJets σ f N.lcmUpto)
    {M y : A} (hy : f y = MvPolynomial.eval z P) (hM : M ∣ y) :
    ∃ r : A, M ^ (T - 3 * J) ∣ r ∧
      f r = probeEntry q B N T J z u (P ^ (T - 2 * J)) i a c := by
  rw [probeEntry, map_mul, map_pow, show T - 3 * J = T - 2 * J - J by omega]
  exact integralJets_dvd hf hP (h.freeProduct_mem hT hi ha hc)
    (hy.trans (constantCoeff_translate _ _).symm) hM _ hu

end JetLabel

end Consecutive.Fibre
end
end FileFibreTranslate

-- Runs.FibrePrimes
section FileFibrePrimes
section
namespace Consecutive.Fibre

open Finset Real Filter

def simPrimes (n D : ℕ) : Finset ℕ :=
  (Nat.primesLE (2 * n)).filter (fun p => n < p ∧ ¬ p ∣ D)

theorem mem_simPrimes {p n D : ℕ} :
    p ∈ simPrimes n D ↔ p.Prime ∧ n < p ∧ p ≤ 2 * n ∧ ¬ p ∣ D := by
  rw [simPrimes, Finset.mem_filter, Nat.mem_primesLE]
  tauto

private lemma centralBinom_factor_bound {n p : ℕ} (hn : 2 < n)
    (hp : p ∈ Nat.primesLE (2 * n)) (D : ℕ) :
    p ^ n.centralBinom.factorization p ≤
      (if p ≤ (2 * n).sqrt then 2 * n else 1) *
      (if p ≤ 2 * n / 3 then p else 1) *
      (if p ∣ D then p else 1) *
      (if n < p ∧ ¬ p ∣ D then 2 * n else 1) := by
  have hp₁ := (Nat.prime_of_mem_primesLE hp).one_le
  have hp₂ := Nat.le_of_mem_primesLE hp
  have h₁ : 1 ≤ (if p ≤ (2 * n).sqrt then 2 * n else 1) := by split <;> omega
  have h₂ : 1 ≤ (if p ≤ 2 * n / 3 then p else 1) := by split <;> omega
  have h₃ : 1 ≤ (if p ∣ D then p else 1) := by split <;> omega
  have h₄ : 1 ≤ (if n < p ∧ ¬ p ∣ D then 2 * n else 1) := by split <;> omega
  by_cases hsmall : p ≤ (2 * n).sqrt
  · have h : p ^ n.centralBinom.factorization p ≤ 2 * n :=
      Nat.pow_factorization_choose_le (by omega)
    rw [ite_eq_left hsmall]
    simpa only [mul_one] using Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h h₂) h₃) h₄
  have hpow : p ^ n.centralBinom.factorization p ≤ p := by
    apply le_trans _ (pow_one p).le
    exact pow_right_mono₀ hp₁ (Nat.factorization_choose_le_one
      (Nat.sqrt_lt'.mp (lt_of_not_ge hsmall)))
  by_cases hmid : p ≤ 2 * n / 3
  · rw [ite_eq_left hmid]
    simpa only [one_mul, mul_one] using
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ hpow) h₃) h₄
  by_cases hlow : p ≤ n
  · rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hlow (by omega),
      pow_zero]
    simpa only [one_mul] using Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃) h₄
  by_cases hD : p ∣ D
  · rw [ite_eq_left hD]
    simpa only [one_mul, mul_one] using
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) hpow) h₄
  · rw [ite_eq_left (show n < p ∧ ¬p ∣ D from ⟨lt_of_not_ge hlow, hD⟩)]
    simpa only [one_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃) (hpow.trans hp₂)

theorem centralBinom_le_simPrimes {n D : ℕ} (hn : 2 < n) (hD : 0 < D) :
    n.centralBinom ≤
      (2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3) * D * (2 * n) ^ (simPrimes n D).card := by
  have he : n.centralBinom = ∏ p ∈ Nat.primesLE (2 * n), p ^ n.centralBinom.factorization p := by
    rw [Nat.primesLE_eq_filter_range]
    apply Eq.trans n.prod_pow_factorization_centralBinom.symm
    symm
    apply prod_filter_of_ne
    intro p _ h
    by_contra hnp
    exact h (by rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero])
  apply he.le.trans
  apply (Finset.prod_le_prod (fun p hp => centralBinom_factor_bound hn hp D)).trans
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib,
    ← prod_filter, ← prod_filter, ← prod_filter, ← prod_filter, prod_const, prod_const]
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) le_rfl
  · apply pow_right_mono₀ (by omega : 1 ≤ 2 * n)
    have hcard : (Finset.Icc 1 (2 * n).sqrt).card = (2 * n).sqrt := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    apply le_trans _ hcard.le
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, hp'⟩
  · apply le_trans _ (primorial_le_four_pow _)
    rw [primorial_eq_prod_primesLE]
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hp', Nat.prime_of_mem_primesLE hp⟩
    · exact fun _ hp _ => (Nat.prime_of_mem_primesLE hp).one_le
  · apply le_trans _ (Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D))
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp, hp', hD.ne'⟩
    · exact fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_le

end Consecutive.Fibre
end
end FileFibrePrimes

-- Runs.FibrePrimeLog
section FileFibrePrimeLog
section
namespace Consecutive.Fibre

open Real Filter

theorem centralBinom_log_bound {n D : ℕ} (hn : 4 ≤ n) (hD : 0 < D) :
    (n : ℝ) * log 4 ≤
      (1 + √(2 * n)) * log (2 * n) + (2 * n / 3) * log 4 + log D +
        (simPrimes n D).card * log (2 * n) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hD₀ : (0 : ℝ) < D := by exact_mod_cast hD
  have hnat := (Nat.four_pow_lt_mul_centralBinom n hn).le.trans
    (Nat.mul_le_mul_left _ (centralBinom_le_simPrimes (by omega) hD))
  have hreal := (Nat.cast_le (α := ℝ)).mpr hnat
  push_cast at hreal
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_mul hn₀.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hD₀.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hs : ((2 * n).sqrt : ℝ) ≤ √(2 * n) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Real.nat_sqrt_le_real_sqrt (a := 2 * n))
  have hq : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * n / 3 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3))
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h₁ := Real.log_le_log hn₀ (show (n : ℝ) ≤ 2 * n by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hs
    (Real.log_nonneg (show (1 : ℝ) ≤ 2 * n by linarith))
  have h₃ := mul_le_mul_of_nonneg_right hq (Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num))
  linarith only [hlog, h₁, h₂, h₃]

lemma eventually_sqrt_log_small :
    ∀ᶠ n : ℕ in atTop, (1 + √(2 * n)) * log (2 * n) ≤ log 4 / 6 * n := by
  have h₄ := Real.log_pos (show (1 : ℝ) < 4 by norm_num)
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show 0 < log 4 / 24 by positivity)
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, ht.eventually h] with n hn hs
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (1 : ℝ) ≤ 2 * n := by linarith
  have hlog := Real.log_nonneg h₂
  change ‖log (2 * n)‖ ≤ log 4 / 24 * ‖(2 * (n : ℝ)) ^ (1 / 2 : ℝ)‖ at hs
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hs
  have h₁ := Real.one_le_sqrt.mpr h₂
  apply (mul_le_mul (show 1 + √(2 * n) ≤ 2 * √(2 * n) by linarith)
    hs hlog (by positivity)).trans
  apply le_of_eq
  calc
    _ = log 4 / 12 * (√(2 * n)) ^ 2 := by ring
    _ = log 4 / 6 * n := by rw [Real.sq_sqrt (by positivity)]; ring

theorem eventually_log_simPrimes :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 0 < D →
      log 4 / 12 * n ≤ log D + (simPrimes n D).card * log n := by
  filter_upwards [eventually_ge_atTop 4, eventually_sqrt_log_small] with n hn hs
  intro D hD
  have h₁ := centralBinom_log_bound hn hD
  have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hlog := Real.log_le_log (show 0 < 2 * (n : ℝ) by linarith)
    (show 2 * (n : ℝ) ≤ n ^ 2 by nlinarith)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have h₃ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (simPrimes n D).card)
  linarith only [hs, h₁, h₃, Real.log_natCast_nonneg D]

end Consecutive.Fibre
end
end FileFibrePrimeLog
