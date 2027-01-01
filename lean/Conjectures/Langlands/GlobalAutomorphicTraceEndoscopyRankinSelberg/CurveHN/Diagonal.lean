
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.CurveHN.BlockScattering


/-! Uniform parameters and exact signed orders. The Picard functional equation by itself
does not imply the two nonvanishing conditions at 1 and q. -/

noncomputable section
namespace LFInfra.CurveHN.Picard

open Polynomial Filter Topology

variable {k : ℕ} (S : Picard) (B : Blocks k)

def diagonal : Fraction := S.scattering B (fun _ => X)

theorem diagonal_eq :
    S.diagonal B = ⟨S.N ^ B.cross, S.D ^ B.cross⟩ := by
  simp only [diagonal, scattering, Blocks.pull, comp_X, Finset.prod_pow_eq_pow_sum, Blocks.cross]

theorem diagonal_value (z : ℂ) :
    (S.diagonal B).value z = S.factor z ^ B.cross := by
  rw [diagonal_eq]
  simp [Fraction.value, factor, div_pow]

theorem diagonal_order (z : ℂ) :
    meromorphicOrderAt (S.diagonal B).value z =
      B.cross * ord S.N z - B.cross * ord S.D z := by
  rw [diagonal_eq, Fraction.value_order, ord_pow, ord_pow]

theorem distinct_of_size {n : ℕ} (hn : 2 ≤ n) : (n : ℂ) ≠ (n : ℂ)⁻¹ := by
  have h₁ : 4 ≤ n * n := Nat.mul_le_mul hn hn
  have h₂ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro he
  have hh : (n : ℂ) * n = 1 := by
    calc
      _ = (n : ℂ) * (n : ℂ)⁻¹ := congrArg (fun a => (n : ℂ) * a) he
      _ = 1 := mul_inv_cancel₀ h₂
  rw [← Nat.cast_mul] at hh
  exact Nat.cast_ne_one.mpr (by omega) hh

theorem ord_N_at_q (hp : S.P.eval S.q ≠ 0) : ord S.N S.q = 1 := by
  rw [N, ord_mul, ord_unit hp, add_zero,
    show C S.q - X = C (-1 : ℂ) * (X - C S.q) by rw [C_neg, C_1]; ring,
    ord_mul, ord_unit (by simp), ord_linear, zero_add]

theorem D_at_q (hd : S.q ≠ S.q⁻¹) (hp : S.P.eval 1 ≠ 0) : S.D.eval S.q ≠ 0 := by
  rw [eval_D, div_self S.nq]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr fun h =>
    hd (eq_inv_of_mul_eq_one_left h.symm)) (pow_ne_zero _ S.nq)) hp

theorem ord_D_at_inv (hp : S.P.eval (S.q⁻¹ / S.q) ≠ 0) : ord S.D S.q⁻¹ = 1 := by
  have hlin : 1 - C S.q * X = C (-S.q) * (X - C S.q⁻¹) := by
    rw [C_neg, mul_sub, neg_mul, neg_mul, ← C_mul, mul_inv_cancel₀ S.nq, C_1]
    ring
  have hu : (S.P.comp (C S.q⁻¹ * X)).eval S.q⁻¹ ≠ 0 := by
    simpa [eval_comp, div_eq_mul_inv] using hp
  have hn : (C (S.q ^ S.g)).eval S.q⁻¹ ≠ 0 := by
    rw [eval_C]
    exact pow_ne_zero _ S.nq
  rw [D, hlin, ord_mul, ord_unit hu, add_zero, ord_mul, ord_unit hn, add_zero,
    ord_mul, ord_unit (by simpa using S.nq), zero_add, ord_linear]

theorem zero_order (hd : S.q ≠ S.q⁻¹) (h₁ : S.P.eval 1 ≠ 0) (hq : S.P.eval S.q ≠ 0) :
    meromorphicOrderAt (S.diagonal B).value S.q = B.cross := by
  rw [diagonal_order, S.ord_N_at_q hq, ord_unit (S.D_at_q hd h₁), mul_one, mul_zero, sub_zero]

theorem pole_order (hd : S.q ≠ S.q⁻¹)
    (hi : S.P.eval S.q⁻¹ ≠ 0) (hii : S.P.eval (S.q⁻¹ / S.q) ≠ 0) :
    meromorphicOrderAt (S.diagonal B).value S.q⁻¹ = -(B.cross : WithTop ℤ) := by
  have hn : S.N.eval S.q⁻¹ ≠ 0 := by
    rw [eval_N]
    exact mul_ne_zero (sub_ne_zero.mpr hd) hi
  rw [diagonal_order, ord_unit hn, S.ord_D_at_inv hii, mul_one, mul_zero, zero_sub]

theorem sharp (h : S.FE) (hd : S.q ≠ S.q⁻¹) (h₁ : S.P.eval 1 ≠ 0) (hq : S.P.eval S.q ≠ 0) :
    meromorphicOrderAt (S.diagonal B).value S.q⁻¹ = -(B.cross : WithTop ℤ) ∧
    meromorphicOrderAt (S.diagonal B).value S.q = B.cross := by
  have hi : S.P.eval S.q⁻¹ ≠ 0 := by
    intro he
    apply h₁
    rw [h 1 one_ne_zero, mul_one, one_div, he, mul_zero]
  have hii : S.P.eval (S.q⁻¹ / S.q) ≠ 0 := by
    intro he
    apply hq
    rw [h _ S.nq, one_div, mul_inv_rev, ← div_eq_mul_inv, he, mul_zero]
  exact ⟨S.pole_order B hd hi hii, S.zero_order B hd h₁ hq⟩

theorem vanishes (hd : S.q ≠ S.q⁻¹) (h₁ : S.P.eval 1 ≠ 0) (hq : S.P.eval S.q ≠ 0) :
    (S.diagonal B).value S.q = 0 ∧ (S.diagonal B).regularized S.q = 0 ∧
    Tendsto (S.diagonal B).value (𝓝[≠] S.q) (𝓝 0) := by
  have ho : 0 < meromorphicOrderAt (S.diagonal B).value S.q := by
    rw [S.zero_order B hd h₁ hq, ← WithTop.coe_natCast, WithTop.coe_pos]
    exact_mod_cast B.cross_pos
  refine ⟨?_, toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero ho.ne',
    tendsto_zero_of_meromorphicOrderAt_pos ho⟩
  rw [diagonal_value, factor_formula, sub_self, zero_mul, zero_div,
    zero_pow B.cross_pos.ne']

theorem genuine_pole (h : S.FE) (hd : S.q ≠ S.q⁻¹)
    (h₁ : S.P.eval 1 ≠ 0) (hq : S.P.eval S.q ≠ 0) : S.q⁻¹ ∈ (S.diagonal B).poles := by
  apply (tendsto_cobounded_iff_meromorphicOrderAt_neg ((S.diagonal B).meromorphic _)).mpr
  rw [(S.sharp B h hd h₁ hq).1, ← WithTop.coe_natCast, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
    ← WithTop.coe_zero, WithTop.coe_lt_coe]
  have := B.cross_pos
  omega

end LFInfra.CurveHN.Picard
