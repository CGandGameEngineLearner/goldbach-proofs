import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.CanonicalEmbeddingHouse
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.SubSubMonomialOneHom
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg

open scoped BigOperators

noncomputable section

namespace ExplicitBounds

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField

private theorem addBound_678 {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s)
    (hw : 1 ≤ w) (hy : 0 ≤ y) (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y)
    (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) +
      22 * w * y ≤ T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have hL : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have hwy : y ≤ w * y := le_mul_of_one_le_left hy hw
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) +
      22 * w * y ≤ (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (by positivity :
        0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w)),
      mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ 3 * s + 1),
      mul_le_mul_of_nonneg_left hwy hs, mul_nonneg hs hy, le_mul_of_one_le_right hs hw]
  have hdT : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  nlinarith [mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) hL),
    le_mul_of_one_le_left (by positivity : 0 ≤ 22 * w * y) hdT,
    mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)]

private theorem addLeMul_34 {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ)
    (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G) (hS0 : 0 ≤ S) (ho : 0 ≤ o)
    (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o) (hN : d * (h - o) ≤ N) :
    d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have hsMem : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have hMap_15 : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)]
  have hN' : d * h - h / 8 ≤ N := by nlinarith
  have hμ' : μ ≤ 9 / 8 * h := by nlinarith
  have hAlgebraMapEqBy_4 : 8 * (d * κ) ≤ G := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G),
    mul_le_mul_of_nonneg_left hS h0, mul_le_mul_of_nonneg_left hN' (by linarith : 0 ≤ G),
    mul_le_mul_of_nonneg_left hμ' (by positivity : 0 ≤ d * κ),
    mul_le_mul_of_nonneg_left hAlgebraMapEqBy_4 h0, mul_le_mul_of_nonneg_left hMap_15 h0, mul_nonneg h0 hS0]

theorem arithmeticIdentity_3 (d r s l m κ : ℕ) (τ : Arithmetic.modularFormCard.LtImpl r → ℝ) {J : ℝ} (hJImpl : 0 < J)
    (j : ℕ) : Arithmetic.modularFormCard.gam d r s l m κ (fun x => τ x / J) j = Arithmetic.modularFormCard.gam d r s l m κ τ j / J := by
  cases j with
  | zero => simp only [Arithmetic.modularFormCard.gam]; ring
  | succ j => simp only [Arithmetic.modularFormCard.gam, max_div_div_right hJImpl.le]; ring

theorem arithmeticNonneg_2 {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {τ : Arithmetic.modularFormCard.LtImpl r → ℝ}
    (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) : 0 ≤ Arithmetic.modularFormCard.gam d r s l m κ τ j := by
  have := hτ Arithmetic.modularFormCard.LtImpl.aevalEqCoeff
  have := hτ Arithmetic.modularFormCard.LtImpl.b0Impl
  have := hτ Arithmetic.modularFormCard.LtImpl.coeffGt
  have := hτ Arithmetic.modularFormCard.LtImpl.equivPerm_2
  have := hτ Arithmetic.modularFormCard.LtImpl.c
  have := hτ Arithmetic.modularFormCard.LtImpl.m
  have : 0 ≤ max (τ Arithmetic.modularFormCard.LtImpl.a) (max (τ Arithmetic.modularFormCard.LtImpl.b) (τ Arithmetic.modularFormCard.LtImpl.c)) :=
    (hτ _).trans (le_max_left _ _)
  have : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j <;> simp only [Arithmetic.modularFormCard.gam] <;> positivity

theorem mulLeArithmetic (d t : ℕ) : 8 * d ≤ Arithmetic.modularFormCard.lamIdentityMatrix d t := by
  have : d < 2 ^ d := Nat.lt_two_pow_self
  rw [Arithmetic.modularFormCard.lamIdentityMatrix, pow_add]
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem addLeArithmetic_2 (s d t : ℕ) :
    2 * s + 1 ≤ Arithmetic.modularFormCard.lamIdentity s d t := by
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) (by positivity : 0 < (t + 2) * 2 ^ (d + 2))
  rw [Arithmetic.modularFormCard.lamIdentity, mul_assoc]
  omega

variable {F : Type} [Field F] [NumberField F]

theorem arithmeticBound_16 {s m κ d t : ℕ} {h o : ℝ}
    {z : Arithmetic.modularFormCard.LtImpl (Arithmetic.modularFormCard.lamIdentityMatrix d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : Arithmetic.modularFormCard.RelAevalAllRelData d (Arithmetic.modularFormCard.lamIdentityMatrix d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o)
    (hr : Arithmetic.modularFormCard.lamIdentityMatrix d t * o ≤ h) (j : ℕ) :
    Arithmetic.modularFormCard.gam d (Arithmetic.modularFormCard.lamIdentityMatrix d t) s (Arithmetic.modularFormCard.lamIdentity s d t) m κ (fun x => Arithmetic.modularFormCard.varLocalHeight (z x)) j +
        h ≤
      Arithmetic.modularFormCard.germFilter d s (Arithmetic.modularFormCard.lamIdentity s d t) m κ j *
        Arithmetic.intLogHeight (Algebra.norm ℤ (z (Arithmetic.modularFormCard.mvPolynomialIffValuation (Arithmetic.modularFormCard.lamIdentityMatrix d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le
      (by linarith [t.cast_nonneg (α := ℝ)]) (one_le_pow₀ one_le_two)
    have erImpl : (Arithmetic.modularFormCard.lamIdentityMatrix d t : ℝ) = 22 * w := by rw [hw, Arithmetic.modularFormCard.lamIdentityMatrix]; push_cast; ring
    have el : (Arithmetic.modularFormCard.lamIdentity s d t : ℝ) = 40 * (s + 1) * w := by
      rw [hw, Arithmetic.modularFormCard.lamIdentity]; push_cast; ring
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have hPrimrecSuccEqZero_6 : o ≤ y := by rwa [hy, le_div_iff₀ (by positivity), mul_comm, ← erImpl]
    have hy0 : 0 ≤ y := ho.trans hPrimrecSuccEqZero_6
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have submoduleGt_4 : h = 22 * w * y := by rw [hy]; field_simp
    have h1 := fd.factorialBound Arithmetic.modularFormCard.LtImpl.aevalEqCoeff (by simp)
    have h2 := fd.factorialBound Arithmetic.modularFormCard.LtImpl.b0Impl (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [erImpl, ← hy] at h3 h4
    have e6 : h * (1 / (t + 2) / 2 ^ (d + 2) - 6 / (22 * w)) = 16 * y := by
      rw [hy, hw]; field_simp; ring
    rw [erImpl, e6] at h5
    have hT : (1 : ℝ) ≤ Arithmetic.modularFormCard.submoduleInProof_26 m :=
      Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold Arithmetic.modularFormCard.submoduleInProof_26; positivity))
    have := addBound_678 (S := Arithmetic.modularFormCard.varLocalHeight (z .aevalEqCoeff) + Arithmetic.modularFormCard.varLocalHeight (z .b0Impl))
      (a := Arithmetic.modularFormCard.varLocalHeight (z .coeffGt) + Arithmetic.modularFormCard.varLocalHeight (z .equivPerm_2))
      (N := Arithmetic.intLogHeight (Algebra.norm ℤ (z .maxLeRange))) hd' hT (Nat.cast_nonneg s) hw1 hy0
      (by linarith) (by linarith)
      ((mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans h5)
    have polynomialEqMvPolynomial : ((Arithmetic.modularFormCard.submoduleInProof_26 m * (Arithmetic.modularFormCard.lamIdentity s d t - (2 * s + 1)) : ℕ) : ℝ) =
        Arithmetic.modularFormCard.submoduleInProof_26 m * (40 * (s + 1) * w - (2 * s + 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub (addLeArithmetic_2 s d t), el]
      push_cast
      ring
    dsimp only [Arithmetic.modularFormCard.gam, Arithmetic.modularFormCard.germFilter, Arithmetic.modularFormCard.mvPolynomialIffValuation]
    rw [polynomialEqMvPolynomial, erImpl, el]
    linarith
  | succ j =>
    have h1 := fd.factorialBound Arithmetic.modularFormCard.LtImpl.a (by simp)
    have h2 := fd.factorialBound Arithmetic.modularFormCard.LtImpl.b (by simp)
    have h3 := fd.factorialBound Arithmetic.modularFormCard.LtImpl.c (by simp)
    have h4 : (8 * d : ℝ) ≤ Arithmetic.modularFormCard.lamIdentityMatrix d t := by exact_mod_cast mulLeArithmetic d t
    dsimp only [Arithmetic.modularFormCard.gam, Arithmetic.modularFormCard.germFilter, Arithmetic.modularFormCard.mvPolynomialIffValuation]
    rw [Finset.sum_range_succ]
    exact addLeMul_34 hd' κ.cast_nonneg (by exact_mod_cast addLeArithmetic hd κ j)
      (by exact_mod_cast rangeLeArithmetic hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3
      fd.small fd.notBallCountable

end ExplicitBounds
