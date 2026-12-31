-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Descent.AlgebraicFamilies
import GaussianModel.MaassForms.Defs.Model
import GaussianModel.MaassForms.AdicConstants.Tensor
import GaussianModel.MaassForms.RichFields.MixtureHeight
import GaussianModel.MaassForms.AdicConstants.Completion.Defs
import GaussianModel.MaassForms.TwoLegs.Boxes.Defs
import GaussianModel.MaassForms.RichFields.SiteRelations
import GaussianModel.MaassForms.TwoLegs.Frobenius.Main
import GaussianModel.MaassForms.Line.Values.Count
import GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers
import GaussianModel.MaassForms.AdicConstants.LargeMatrices.AllNumberFields

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Galois Filter Topology NumberField
open GaussianFoundations.Integers (Cover)
open GaussianFoundations.Motives (Qbar)

variable {ℓ : ℕ} [Fact ℓ.Prime] {τ : Scale} {F E : Type} [Field F] [NumberField F] [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E]
  {L : Lin} [World L] {𝒱 : Ultrafilter ℕ} (W : AllFields τ L)

theorem factors {D : PrimeDivisors L Nat.Primes} (e : ∀ p, D.div p = W.splitting.div p) (i : F →+* Qbar) : Factors D fun 𝔭 => (W.wide i).div (some 𝔭) := by
  refine ⟨fun _ => Wide.div_nonneg _ _, fun _ => (Wide.divisorDegree_div ..).trans (W.unit_wide i), fun h => Wide.div_inf _ (by simpa), ?_⟩
  filter_upwards [Subtype.val_injective.tendsto_cofinite (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop (discr F).natAbs)] with p (l : _ < p.1)
  have mem (𝔭 : Ideles.Place F) : some 𝔭 ∈ Adic.placesAbove₂ (Rat.castHom F) (some (GaussianFoundations.Theta.ratPrimes p).1) ↔ (p.1 : 𝓞 F) ∈ 𝔭.asIdeal := by
    simp [Motives.Fields.NumberFieldEmbedding.under_rat]
  rw [sub_eq_zero.2 ?_, abs_zero, map_zero]
  rw [e, W.splitting_div, ← W.part_rat (i.comp (Rat.castHom F)), ← W.sum_part,
    ← Finset.sum_preimage some _ (Option.some_injective _).injOn _ fun v => by cases v <;> simp]
  refine .trans (Finset.sum_congr rfl fun 𝔭 m => ?_) (finsum_cond_eq_sum_of_cond_iff _ fun _ => (Finset.mem_preimage.trans (mem _)).symm).symm
  replace m := (mem 𝔭).1 (Finset.mem_preimage.1 m)
  have prime := Nat.prime_iff_prime_int.1 p.2
  have := (not_dvd_discr_iff_forall_mem F (𝓞 F) prime).1 (fun d => l.not_ge (Int.natAbs_le_of_dvd_ne_zero d (discr_ne_zero F))) 𝔭.asIdeal 𝔭.isPrime (by simpa)
  have : 𝔭.asIdeal.LiesOver (.span {(p.1 : ℤ)}) := (Ideal.liesOver_span_iff 𝔭.isPrime.ne_top prime).2 (by simpa)
  simp [AllFields.part, Motives.Fields.NumberFieldEmbedding.weight, Ideal.ramificationIdx_eq_one, Ideles.pnorm, ← Ideal.pow_inertiaDeg p.1, Real.logb_pow,
    Real.logb_self_eq_one (Nat.one_lt_cast.2 p.2.one_lt)]

end Maass.Legs
