import Mathlib
import Conjectures.Goldbach.FqMonicThreeIrreducibles.CurveCounts

noncomputable section
open Polynomial Finset GoldbachDesk.Hayes
namespace SunLow

variable {k : Type} [Field k] {ι : Type}

/-- Equality for a complete set of distinct branches, including multiplicities.
Uses the branch translations of the verified FqMonicThreeIrreducibles proof. -/
theorem branch_equality (F H : Polynomial k[X]) (hm : F.Monic)
    (hr : F.resultant H ≠ 0) (a : k) (S : Finset ι) (y : ι → PowerSeries k)
    (hc : S.card = F.natDegree)
    (hi : Set.InjOn (fun i => PowerSeries.constantCoeff (y i)) (S : Set ι))
    (he : ∀ i ∈ S, (F.map (branchTranslate a)).eval (y i) = 0) :
    ∑ i ∈ S, ((H.map (branchTranslate a)).eval (y i)).order =
      ((F.resultant H).rootMultiplicity a : ℕ∞) := by
  classical
  let f := F.map (branchTranslate a)
  let g := H.map (branchTranslate a)
  let u := fun i => X - C (y i)
  have hu : ∀ i, (u i).Monic := fun i => monic_X_sub_C _
  have hd : (∏ i ∈ S, u i) ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ (fun i h => dvd_iff_isRoot.mpr (he i h))
    intro i h j h' hij
    apply isCoprime_X_sub_C_of_isUnit_sub
    rw [PowerSeries.isUnit_iff_constantCoeff,map_sub,isUnit_iff_ne_zero,sub_ne_zero]
    exact fun h0 => hij (hi h h' h0)
  have hdeg : (∏ i ∈ S, u i).natDegree = F.natDegree := by
    rw [natDegree_prod _ _ (fun i _ => (hu i).ne_zero)]
    simp [u,hc]
  have hprod : f = ∏ i ∈ S, u i := by
    refine eq_of_monic_of_dvd_of_natDegree_le
      (monic_prod_of_monic _ _ (fun i _ => hu i)) (hm.map _) hd ?_
    rw [hdeg]
    exact natDegree_map_le
  have hres : f.resultant g = branchTranslate a (F.resultant H) := by
    unfold f g
    rw [natDegree_map_eq_of_injective (branchTranslateInjective a),
        natDegree_map_eq_of_injective (branchTranslateInjective a),resultant_map_map]
  have heq : f.resultant g = ∏ i ∈ S, g.eval (y i) := by
    rw [hprod,resultant_prod_left _ _ _ _ (by simp [u]) le_rfl]
    refine prod_congr rfl fun i _ => ?_
    dsimp only [u]
    rw [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ le_rfl]
  rw [← branchTranslateOrder a _ hr,← hres,heq]
  change ∑ i ∈ S, (g.eval (y i)).order = _
  clear hc hi he hd hdeg hprod heq
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [prod_insert h,sum_insert h,PowerSeries.order_mul,ih]

end SunLow
