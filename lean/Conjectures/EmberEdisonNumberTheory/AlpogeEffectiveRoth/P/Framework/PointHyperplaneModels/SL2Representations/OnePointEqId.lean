module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.GEqMul

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory

variable {p : ℕ} [Fact p.Prime]

theorem zModIdentity_198 (v : ZMod p) (i : ℕ) : (C v : (ZMod p)[X]) ^ p ^ i = C v := by
  rw [← C_pow, ZMod.pow_card_pow]

theorem elimVAddIdentity_3 (v : OnePoint (ZMod p)) (f g : (ZMod p)[X]) (i : ℕ) :
    elimVAdd v (f ^ p ^ i) (g ^ p ^ i) = elimVAdd v f g ^ p ^ i := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => rw [elimVAddEqMul, elimVAddEqMul, sub_pow_char_pow, mul_pow, zModIdentity_198]

theorem fEqPow {f : (ZMod p)[X]} (hf : derivative f = 0) : ∃ f₀, f = f₀ ^ p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out : p.Prime).ne_zero]⟩

theorem polynomialNeZero {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : maxNatDegree f g ≠ 0) :
    ∃ (i : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ i ∧ g = g₀ ^ p ^ i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  induction hn : maxNatDegree f g using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
    by_cases hW : wronskian f g = 0
    swap
    · exact ⟨0, f, g, by simp, by simp, h, hW⟩
    obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := fEqPow hf
    obtain ⟨g₁, rfl⟩ := fEqPow hg
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    rw [powEqMul_12] at hD hn
    have hPowBound_73 : maxNatDegree f₁ g₁ ≠ 0 := right_ne_zero_of_mul hD
    have h₁ : IsCoprime f₁ g₁ := (IsCoprime.pow_iff (by omega) (by omega)).1 h
    have hlt : maxNatDegree f₁ g₁ < n := hn ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hPowBound_73) hp
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, monicInProof_36⟩ := ih _ hlt h₁ hPowBound_73 rfl
    exact ⟨i + 1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, monicInProof_36⟩

theorem vAddIdentity_9 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : maxNatDegree f g ≠ 0) (i : ℕ)
    (v : OnePoint (ZMod p)) : vAdd v (maxNatDegree (f ^ p ^ i) (g ^ p ^ i)) (elimVAdd v (f ^ p ^ i) (g ^ p ^ i)) =
      p ^ i * vAdd v (maxNatDegree f g) (elimVAdd v f g) := by
  rw [powEqMul_12, elimVAddIdentity_3, vAddIdentity_3 fun e => hD (valueEqZero_142 h e)]

theorem powLeMul_25 (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hW : wronskian f g ≠ 0) (i : ℕ) :
    (2 * maxNatDegree f g + 1) * matrixIdentityOnePoint (fun _ => a) N (f ^ p ^ i) (g ^ p ^ i) ≤ 3 * a := by
  have hdegImpl := wronskianLeMul hW
  have hD : maxNatDegree f g ≠ 0 := by omega
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hsum := vAddLeCard hW N
  rw [minIdentity_2 a N h.pow (by rw [powEqMul_12]; exact mul_ne_zero hq hD)]
  simp only [vAddIdentity_9 h hD]
  rw [powEqMul_12]
  set D := maxNatDegree f g
  set q := p ^ i
  set o : OnePoint (ZMod p) → ℕ := fun v => vAdd v D (elimVAdd v f g)
  have htermImpl : ∀ v ∈ N, (2 * D + 1 : ℤ) * min (a : ℤ) (2 * (q * o v : ℕ) - a) ≤ a + 2 * D * q * o v := by
    intro v _
    have h₁ := min_le_left (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₂ := min_le_right (a : ℤ) (2 * (q * o v : ℕ) - a)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℤ) ≤ D + 1 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℤ) ≤ D by positivity)
    push_cast at h₃ h₄ ⊢
    linarith
  have hs := Finset.sum_le_sum htermImpl
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hs
  have hsum' : (∑ v ∈ N, (o v : ℤ)) ≤ 2 * D + 1 := by
    have : ∑ v ∈ N, o v ≤ 2 * D + 1 := by
      change ∑ v ∈ N, o v + 2 ≤ 2 * D + N.card at hsum
      omega
    exact_mod_cast this
  have h₅ := mul_le_mul_of_nonneg_left hsum' (show (0 : ℤ) ≤ 2 * D * q by positivity)
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  linarith

theorem valueNonpos_24 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    {f g : k[X]} (h : IsCoprime f g) (hD : maxNatDegree f g ≠ 0) {v : OnePoint k} (hvImpl : v ∈ N)
    (ho : vAdd v (maxNatDegree f g) (elimVAdd v f g) = 0) : matrixIdentityOnePoint (fun _ => a) N f g ≤ 0 := by
  classical
  rw [minIdentity_2 a N h hD, ← Finset.add_sum_erase N _ hvImpl, ho]
  have htermImpl : ∀ w ∈ N.erase v, min (a : ℤ) (2 * vAdd w (maxNatDegree f g) (elimVAdd w f g) - a) ≤ maxNatDegree f g := by
    intro w _
    have := vAddBound h hD w
    omega
  have hs := Finset.sum_le_sum htermImpl
  rw [Finset.sum_const, Finset.card_erase_of_mem hvImpl, h3] at hs
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  omega

theorem powEqN {k : Type} [Field k] {f : k[X]} {n : ℕ} (h : IsCoprime f (f * X ^ n)) :
    maxNatDegree f (f * X ^ n) = n := by
  have hu : IsUnit f := h.isUnit_of_dvd (dvd_mul_right _ _)
  rw [maxNatDegree, natDegree_mul_X_pow _ hu.ne_zero, natDegree_eq_zero_of_isUnit hu]
  simp

theorem powLeMin_2 {k : Type} [Field k] (a : ℕ) {N : Finset (OnePoint k)} (h3 : N.card = 3) {f : k[X]}
    {n : ℕ} (hn : n ≠ 0) (h : IsCoprime f (f * X ^ n)) :
    matrixIdentityOnePoint (fun _ => a) N f (f * X ^ n) ≤ min (3 * a - 2 * n : ℤ) (4 * n - 3 * a) := by
  have := cardBound_92 a N h (by rwa [powEqN h])
  rw [powEqN h, h3] at this
  omega

theorem mulEqPow_11 (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) :
    5 * matrixIdentityOnePoint (fun _ => a) N f g ≤ 3 * a ∨ ∃ e, g = f * X ^ p ^ e ∧ 2 * p ^ e < 3 * a ∧ 3 * a < 4 * p ^ e := by
  by_cases hD : maxNatDegree f g = 0
  · have := cardBound_52 a N h hD
    rw [h3] at this
    left
    omega
  by_cases hneg : matrixIdentityOnePoint (fun _ => a) N f g ≤ 0
  · left
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hW⟩ := polynomialNeZero h hD
  have hq : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hFactorialIdentity : maxNatDegree f₀ g₀ ≠ 0 := fun e => hD (by rw [powEqMul_12, e, mul_zero])
  by_cases h₁ : maxNatDegree f₀ g₀ = 1
  · have hfix : ∀ v ∈ N, vAdd v 1 (elimVAdd v f₀ g₀) ≠ 0 := fun v hvImpl e =>
      hneg (valueNonpos_24 a h3 h hD hvImpl (by rw [vAddIdentity_9 h₀ hFactorialIdentity, h₁, e, mul_zero]))
    obtain rfl := gEqMul_2 h₁ h3 hfix
    rw [mul_pow] at h hneg ⊢
    have := powLeMin_2 a h3 hq h
    exact Or.inr ⟨i, rfl, by omega, by omega⟩
  · have hb := powLeMul_25 a h3 h₀ hW i
    have h₂ : (2 : ℤ) ≤ maxNatDegree f₀ g₀ := by omega
    left
    nlinarith

theorem powEqCard_3 (a e : ℕ) (N : Finset (OnePoint (ZMod p))) :
    matrixIdentityOnePoint (fun _ => a) N 1 (X ^ p ^ e) = N.card * min (a : ℤ) (2 * p ^ e - a) - 2 * p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hX : maxNatDegree (1 : (ZMod p)[X]) X = 1 := by simp [maxNatDegree]
  have hD : maxNatDegree (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [maxNatDegree]
  have ho : ∀ v : OnePoint (ZMod p), vAdd v (p ^ e) (elimVAdd v 1 (X ^ p ^ e)) = p ^ e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [vAddEqMultiplicity, elimVAddEqMul, mul_one, ← zModIdentity_198 v e, ← sub_pow_char_pow, rootMultiplicity_X_sub_C_pow]
  rw [minIdentity_2 a N isCoprime_one_left (by rwa [hD]), hD]
  simp [ho]

theorem onePointEqId (e : ℕ) : onePoint_4 (1 : (ZMod p)[X]) (X ^ p ^ e) = id := by
  have hD : maxNatDegree (1 : (ZMod p)[X]) (X ^ p ^ e) = p ^ e := by simp [maxNatDegree]
  funext s
  induction s using OnePoint.rec with
  | infty => simp [onePoint_4, hD, matrixIdentity_3, coeff_one, (Fact.out : p.Prime).ne_zero]
  | coe v => simp [onePoint_4, matrixIdentity_3, ZMod.pow_card_pow]

end ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory
