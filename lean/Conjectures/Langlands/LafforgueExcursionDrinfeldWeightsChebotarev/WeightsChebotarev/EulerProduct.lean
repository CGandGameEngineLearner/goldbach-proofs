
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.WeightsChebotarev.ArtinFactorization



/-! Euler products in the X-adic topology. A tail after degree n is
one through order n. Differentiation loses one order and multiplication
by X restores it. This gives the prime-power trace identity. -/
noncomputable section
namespace LanglandsGaloisGeo.WeightsChebotarev.Artin
open scoped ComplexConjugate
open Finset
variable {G I : Type*} [Group G] [Fintype G] [DecidableEq I]
open PowerSeries

def geometricAt (a : ℂ) (d : ℕ) := mk fun n => if d ∣ n then a ^ (n/d) else 0

theorem inverseAt (a : ℂ) {d : ℕ} (hd : 0 < d) :
    (1-C a * X ^ d) * geometricAt a d = 1 := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  rw [map_sub, coeff_C_mul, coeff_X_pow_mul']
  by_cases hn : d ≤ n
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm] at hk
    subst n
    rw [ite_eq_left hn, Nat.add_sub_cancel, geometricAt, coeff_mk, coeff_mk,
      Nat.add_div_right k hd, coeff_one, ite_eq_right (by omega : k+d ≠ 0)]
    simp only [Nat.dvd_add_self_right, pow_succ']
    split <;> ring
  rw [ite_eq_right hn, mul_zero, sub_zero, geometricAt, coeff_mk, coeff_one]
  by_cases h : n = 0
  · simp [h]
  rw [ite_eq_right h, ite_eq_right (fun he => hn (Nat.le_of_dvd (by omega) he))]

def eulerFactor (a : ℂ) {d : ℕ} (hd : 0 < d) : Series :=
  (Units.mkOfMulEqOne _ _ (inverseAt a hd))⁻¹

theorem euler_const (a : ℂ) {d : ℕ} (hd : 0 < d) :
    constantCoeff (eulerFactor a hd).val = 1 := by
  change constantCoeff (geometricAt a d) = 1
  rw [← coeff_zero_eq_constantCoeff,geometricAt,coeff_mk]
  simp

theorem euler_ghost (a : ℂ) {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ghost (eulerFactor a hd) n = if d ∣ n then d * a ^ (n/d) else 0 := by
  rw [eulerFactor,ghost_inv]
  change -coeff n (X * (derivative (1-C a * X ^ d) * geometricAt a d)) = _
  rw [map_sub,derivative_one,derivative_C_mul_X_pow,zero_sub,neg_mul,mul_neg,
    map_neg, neg_neg]
  have he : X * (C (a * (d : ℂ)) * X ^ (d-1) * geometricAt a d) =
      C (a * (d : ℂ)) * (X ^ d * geometricAt a d) := by
    conv => rhs; arg 2; arg 1; rw [← Nat.sub_add_cancel hd, pow_succ]
    ring
  rw [he, coeff_C_mul, coeff_X_pow_mul']
  by_cases h : d ≤ n
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm] at hk
    subst n
    rw [ite_eq_left h, Nat.add_sub_cancel, geometricAt, coeff_mk, Nat.add_div_right k hd]
    simp only [Nat.dvd_add_self_right]
    split <;> ring
  rw [ite_eq_right h, ite_eq_right (fun e => h (Nat.le_of_dvd hn e)),mul_zero]

theorem tail_zero (R : Series) {n : ℕ} (hn : 0 < n)
    (h : ∀ k, 0 < k → k ≤ n → coeff k R.val = 0) : ghost R n = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [ghost,coeff_succ_X_mul,coeff_mul]
    apply sum_eq_zero
    intro p hp
    rw [mem_antidiagonal] at hp
    rw [coeff_derivative,h _ (by omega) (by omega), zero_mul,zero_mul]

variable {P : Type*} {T : Table G I} {X : Places G P}

/-- The finite product takes degrees 1 through n. -/
def partialEuler (T : Table G I) (X : Places G P)
    (a : ∀ i, P → Fin (T.dim i) → ℂ) (n : ℕ) (i : I) : Series :=
  ∏ k ∈ range n, ∏ v ∈ X.U (k+1), ∏ j, eulerFactor (a i v j) (Nat.succ_pos k)

theorem partial_trace (a : ∀ i, P → Fin (T.dim i) → ℂ)
    (ha : ∀ i v e, (∑ j, a i v j ^ e) = T.χ i (X.fr v ^ e))
    (i : I) {n : ℕ} (hn : 0 < n) :
    ghost (partialEuler T X a n i) n = X.unram T n i := by
  have he : (range n).image Nat.succ = Icc 1 n := by
    ext k
    rw [mem_image,mem_Icc]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [mem_range] at hx
      omega
    rintro ⟨h₁,h₂⟩
    exact ⟨k-1,mem_range.mpr (by omega),by omega⟩
  have hd : n.divisors = (Icc 1 n).filter (· ∣ n) := by
    ext k
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,Nat.le_of_dvd hn h.1⟩,h.1⟩,
      fun h => ⟨h.2,hn.ne'⟩⟩
  rw [partialEuler, ghost_prod, Places.unram, hd, sum_filter, ← he,
    sum_image (Function.Injective.injOn Nat.succ_injective)]
  refine sum_congr rfl fun k _ => ?_
  simp only [ghost_prod, euler_ghost _ _ hn]
  by_cases hk : k+1 ∣ n
  · simp only [Nat.succ_eq_add_one, hk, ↓reduceIte, ← mul_sum, ha]
  simp [hk]

structure EulerProduct (T : Table G I) (X : Places G P) where
  L : I → Series
  badPart : I → Series
  badConst : ∀ i, constantCoeff (badPart i).val = 1
  eigen : ∀ i, P → Fin (T.dim i) → ℂ
  traces : ∀ i v e, (∑ j, eigen i v j ^ e) = T.χ i (X.fr v ^ e)
  truncation : ∀ n i, ∃ R : Series, constantCoeff R.val = 1 ∧
    (∀ k, 0 < k → k ≤ n → coeff k R.val = 0) ∧
    L i = partialEuler T X eigen n i * badPart i * R

def EulerProduct.toEuler (E : EulerProduct T X) : Euler T X where
  L := E.L
  ram n i := ghost (E.badPart i) n
  normalized i := by
    obtain ⟨R,hR,_,he⟩ := E.truncation 0 i
    simp [he,partialEuler,E.badConst,hR]
  trace n hn i := by
    obtain ⟨R,_,hR,he⟩ := E.truncation n i
    rw [he,ghost_mul,ghost_mul,tail_zero R hn hR,add_zero,partial_trace _ E.traces i hn]

end LanglandsGaloisGeo.WeightsChebotarev.Artin
