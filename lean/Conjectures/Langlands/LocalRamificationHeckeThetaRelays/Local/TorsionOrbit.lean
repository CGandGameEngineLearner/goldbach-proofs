import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.IndexValuation

namespace LanglandsBCKit.LocalInterfaces

/-! Values of a primitive orbit for the Lubin–Tate polynomial
π X + X^q. A backward comparison from the last nonzero point rules
out cancellation at every earlier step, including residue size two. -/

noncomputable section
namespace LanglandsBCLocal.Local

open ValuativeRel

variable {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field E] [ValuativeRel E]
  [Algebra K E] [(valuation K).HasExtension (valuation E)]

structure TorsionOrbit (π : K) (x : ℕ → E) (d : ℕ) : Prop where
  base : valuation K π = uniformizer K
  step : ∀ k ≤ d, x (k+1) = algebraMap K E π * x k + x k ^ residueSize K
  last : x d ≠ 0
  zero : x (d+1) = 0

namespace TorsionOrbit

variable {π : K} {x : ℕ → E} {d : ℕ} (o : TorsionOrbit π x d)
include o

omit [(valuation K).HasExtension (valuation E)] [ValuativeRel E] in
theorem terminal : algebraMap K E π = -(x d ^ (residueSize K - 1)) := by
  apply mul_right_cancel₀ o.last
  rw [neg_mul, ← pow_succ, Nat.sub_add_cancel (residueSizeGt K).le, eq_neg_iff_add_eq_zero,
    ← o.step d le_rfl, o.zero]

omit [(valuation K).HasExtension (valuation E)] [ValuativeRel E] in
theorem nonzero {k : ℕ} (hk : k ≤ d) : x k ≠ 0 := by
  induction hk using Nat.decreasingInduction with
  | self => exact o.last
  | of_succ k h ih =>
    intro e
    apply ih
    rw [o.step k h.le,e,mul_zero,zero_pow (ne_of_gt (lt_trans Nat.zero_lt_one
      (residueSizeGt K))),add_zero]

theorem dominates {k : ℕ} (hk : k ≤ d) :
    valuation E (algebraMap K E π) ≤ valuation E (x k) ^ (residueSize K - 1) ∧
    (k < d → valuation E (algebraMap K E π) < valuation E (x k) ^ (residueSize K - 1)) := by
  let v := valuation E
  let a := algebraMap K E π
  let q := residueSize K
  have hq : 1 < q := residueSizeGt K
  have ha : v a < 1 :=
    (Valuation.HasExtension.val_map_lt_one_iff (valuation K) v π).mpr
      (o.base.trans_lt uniformizer_lt_one)
  induction hk using Nat.decreasingInduction with
  | self =>
    exact ⟨le_of_eq (by rw [o.terminal,Valuation.map_neg,map_pow]),
      fun h => (lt_irrefl _ h).elim⟩
  | of_succ k h ih =>
    have strict : v a < v (x k) ^ (q-1) := by
      by_contra! he
      have hx : 0 < v (x k) := v.pos_iff.mpr (o.nonzero h.le)
      have lt : v (x (k+1)) < v (x k) := by
        rw [o.step k h.le]
        apply (v.map_add _ _).trans_lt
        rw [map_mul,map_pow]
        have ht := mul_lt_of_lt_one_left hx ha
        refine max_lt ht ?_
        rw [show residueSize K = q - 1 + 1 from (Nat.sub_add_cancel hq.le).symm, pow_succ]
        exact (mul_le_mul_of_nonneg_right he zero_le).trans_lt ht
      exact (ih.1.trans_lt (pow_lt_pow_left₀ lt zero_le (show q-1 ≠ 0 by omega))).not_ge he
    exact ⟨strict.le,fun _ => strict⟩

theorem values {k : ℕ} (hk : k ≤ d) :
    valuation E (x k) = valuation E (x 0) ^ (residueSize K ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hq := residueSizeGt K
    have hj : k ≤ d := Nat.le_of_lt hk
    have h := (o.dominates hj).2 hk
    have hx := (valuation E).pos_iff.mpr (o.nonzero hj)
    rw [pow_succ, pow_mul, ← ih hj, ← map_pow]
    apply (valuation E).map_eq_of_sub_lt
    rw [o.step k hj,add_sub_cancel_right,map_mul,map_pow]
    have e := mul_lt_mul_of_pos_right h hx
    rwa [← pow_succ, Nat.sub_add_cancel hq.le] at e

theorem baseValue :
    valuation E (algebraMap K E π) =
      valuation E (x 0) ^ (residueSize K ^ (d+1) - residueSize K ^ d) := by
  rw [o.terminal,Valuation.map_neg,map_pow,o.values le_rfl, ← pow_mul, Nat.mul_sub,Nat.mul_one,
    ← pow_succ]

theorem small {k : ℕ} (hk : k ≤ d) : valuation E (x k) < 1 := by
  have hx : valuation E (x 0) < 1 := by
    by_contra! he
    have h := (Valuation.HasExtension.val_map_lt_one_iff (valuation K) (valuation E) π).mpr
      (o.base.trans_lt uniformizer_lt_one)
    exact (one_le_pow₀ he).not_gt (o.baseValue.symm.trans_lt h)
  rw [o.values hk]
  exact pow_lt_one₀ zero_le hx (pow_ne_zero _ (ne_of_gt (Nat.zero_lt_of_lt (residueSizeGt K))))

end TorsionOrbit
end LanglandsBCLocal.Local
end

end LanglandsBCKit.LocalInterfaces
