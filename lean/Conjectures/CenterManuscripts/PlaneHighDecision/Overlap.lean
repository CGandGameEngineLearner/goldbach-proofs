import Conjectures.CenterManuscripts.PlaneHighDecision.Generation

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem regular_eval (x : F) (p : K[X]) : regular K x (aeval x p) := by
  rw [regular_adjoin]
  exact isIntegral_algebraMap (x := (⟨_, aeval_mem_adjoin_singleton K x⟩ :
    Algebra.adjoin K ({x} : Set F)))

theorem eval_unit {t : F} (p : K[X]) (hp : p.coeff 0 ≠ 0)
    (V : ValuationSubring F) (hK : ∀ k : K, algebraMap K F k ∈ V) (ht : t ∉ V) :
    V.valuation (aeval t⁻¹ p) = 1 := by
  have hu := (V.mem_or_inv_mem t).resolve_left ht
  have hl : V.valuation t⁻¹ < 1 :=
    (V.valuation.val_le_one_or_val_inv_lt_one t).resolve_left
      (fun he => ht ((V.valuation_le_one_iff t).mp he))
  have hb := (V.valuation_le_one_iff _).mpr (regular_eval _ p.divX V hK hu)
  have h₀ : V.valuation (algebraMap K F (p.coeff 0)) = 1 :=
    (Valuation.IsTrivialOn.of_le_one V.valuation
      (fun k => (V.valuation_le_one_iff _).mpr (hK k))).eq_one _ hp
  have hh : V.valuation (t⁻¹ * aeval t⁻¹ p.divX) <
      V.valuation (algebraMap K F (p.coeff 0)) := by
    rw [map_mul, h₀]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb zero_le) (by simpa using hl)
  conv_lhs => rw [← p.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C]
  exact (V.valuation.map_add_eq_of_lt_right hh).trans h₀

theorem simple_overlap (hd : dimensionOne K F) {t z : F} (ht : Transcendental K t)
    (hz : regular K t (t * z)) : overlap K t z := by
  have hu : Transcendental K t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  obtain ⟨p, hp, h⟩ := clear_over hd hu z
  have hp0 : p ≠ 0 := fun he => hp (by rw [he, map_zero])
  obtain ⟨q, hq, hq0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  rw [map_zero, sub_zero] at hq hq0
  let n := p.rootMultiplicity 0
  have hc : q.coeff 0 ≠ 0 := fun he => hq0 (X_dvd_iff.mpr he)
  refine ⟨n + 1, ?_, ?_⟩
  · intro V hK htv
    rw [pow_succ, mul_assoc]
    exact V.mul_mem _ _ (V.toSubring.pow_mem htv _) (hz V hK htv)
  · intro V hK huv
    rw [← inv_pow, pow_succ', mul_assoc]
    refine V.mul_mem _ _ huv ?_
    by_cases htv : t ∈ V
    · have hm := V.mul_mem _ _ huv (hz V hK htv)
      rw [inv_mul_cancel_left₀ ht.ne_zero] at hm
      exact V.mul_mem _ _ (V.toSubring.pow_mem huv _) hm
    · have he := h V hK huv
      rw [hq, map_mul, map_pow, aeval_X, mul_right_comm, ← V.valuation_le_one_iff,
        map_mul, eval_unit q hc V hK htv, mul_one] at he
      exact (V.valuation_le_one_iff _).mp he

end Conjectures.CenterManuscripts.PlaneHighAux
