import Conjectures.Goldbach.BsdClosurePlaceCompleteApprox
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/RankCircuits/Place/Complete.lean, via the accepted
BsdClosurePlaceCompleteApprox port (blob b4ab314c02ea4da8e0e32a76ac35f219c2346e62).
The nonzero restriction is generalized to exclusion of any one field element. -/
noncomputable section
namespace DOT1.PlaceAvoid
open NumberField Filter Real
open Conjectures.Bsd.SeedPlace
open Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux
open Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.AdFrame
theorem exists_approx_ne {K : Type*} [Field K] [NumberField K]
    (a : Divisor K) (ha : adelicCost K ≤ a.deg)
    (b : Place K → K) (hb : ∀ᶠ v in cofinite, b v = 0)
    (hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w)
    (z : K) : ∃ y : K, y ≠ z ∧ ∀ v : Place K, v.abs (y - b v) ≤ exp (a v) := by
  obtain ⟨x,hx⟩ := weak_fin (fun v => b (.fin v)) (fun _ _ => hb')
    (fun v => exp (a (.fin v))) (fun _ => exp_pos _) (by
      simpa using (cofinite_place _).mp (hb.and a.cofinite))
  obtain ⟨t,hne,ht⟩ := round_arch a ha (z - x) (fun σ => coord a σ (b (.arch σ) - x))
  have he (σ : Arch K) : |coord a σ (t + x - b (.arch σ))| ≤ 1 := by
    rw [show t + x - b (.arch σ) = (t : K) - (b (.arch σ) - x) by abel, map_sub]
    exact ht σ
  refine ⟨t + x, ?_, ?_⟩
  · intro h
    apply hne
    calc
      (t : K) = ((t : K) + x) - x := by abel
      _ = z - x := congrArg (fun q : K => q - x) h
  · rintro (σ | v)
    · have h' := he (star σ)
      rw [hb' (arch_abs_star _)] at h'
      have h := norm_scaled _ _ _ _ (he σ) h'
      rwa [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one] at h
    · rw [add_sub_assoc]
      exact (FinPlace.ultra v ..).trans (max_le (t.prop v) (hx v))
theorem exists_two_approx {K : Type*} [Field K] [NumberField K]
    (a : Divisor K) (ha : adelicCost K ≤ a.deg)
    (b : Place K → K) (hb : ∀ᶠ v in cofinite, b v = 0)
    (hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w) :
    ∃ u v : K, u ≠ 0 ∧ v ≠ u ∧
      (∀ w : Place K, w.abs (u - b w) ≤ exp (a w)) ∧
      (∀ w : Place K, w.abs (v - b w) ≤ exp (a w)) := by
  obtain ⟨u,hu,hbu⟩ := exists_approx_ne a ha b hb (fun h => hb' h) 0
  obtain ⟨v,hv,hbv⟩ := exists_approx_ne a ha b hb (fun h => hb' h) u
  exact ⟨u,v,hu,hv,hbu,hbv⟩
end DOT1.PlaceAvoid
