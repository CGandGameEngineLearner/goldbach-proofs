module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.FinrankAndSaturationBounds.IdealInclusionBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArakelovDegree
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem tendstoGtLam_20 {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (hlam : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have h₁ : Tendsto (fun J => (lam J : ℝ) * (1 / (|c| + 1))) 𝒰 atTop :=
    (tendsto_natCast_atTop_atTop.comp hlam).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [hc, hlam.eventually_ge_atTop 1] with J hJImpl h1
  have h1Impl : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have hl : 0 ≤ Real.log (u J) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self c]

theorem lamInProof_34 (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (hlam : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.UltrafilterLamPlaceClsData 𝒰 u lam) := by
  let σ : UltrafilterFilterAtTopExpNonnegData := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendstoGtLam_20 hlam hu⟩
  have hl : SubMatrixWordWordData.SignIdentityWittVectorCondition σ lam := ⟨hlam, hu.imp fun c hc => hc.mono fun J hJImpl => by
    have := mul_le_mul_of_nonneg_left hJImpl (Nat.cast_nonneg (α := ℝ) (lam J))
    change (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J))
    nlinarith⟩
  have e : ∀ J, (lam J : ℝ) ^ 2 * Real.log (u J) = lam J * σ.u J := fun J => by simp only [σ]; ring
  obtain ⟨R⟩ := (SubMatrixWordWordData.linearIndependentEqInl d σ).localResolutionDataNeZero_2
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ := CompleteRankLattice.subGt σ.𝒰 (fun _ => A.M.Sub Unit) 1 (SubMatrixWordWordData.rangeLeAdd A)
  obtain ⟨a, ha⟩ := SubMatrixWordWordData.subEqApp R
  obtain ⟨mv, algebraMapInProof_147⟩ := a.existsToFunInvFun
  have zMod_5 : ∀ c y (g : ℕ → renamingGroup MixedAlphabetIndex), A.SubmoduleSubmoduleConditionCondition_2 lam c y → ∀ n,
      (SubMatrixWordWordData.surjectiveIffValuation R 𝔘).isUnitIffEval (SubMatrixWordWordData.idealInclusion 𝔘 lam fun J => A.toGaussianGeometry.actFiltration (g J) (y J)) =
        a.shiftBoundSubtype g ((SubMatrixWordWordData.surjectiveIffValuation R 𝔘).isUnitIffEval (SubMatrixWordWordData.idealInclusion 𝔘 lam y)) ∧
      (SubMatrixWordWordData.surjectiveIffValuation R 𝔘).b (SubMatrixWordWordData.idealInclusion 𝔘 lam fun J => A.toGaussianGeometry.actFiltration (g J) (y J)) (a.shiftBoundSubtype g n) =
        (SubMatrixWordWordData.surjectiveIffValuation R 𝔘).b (SubMatrixWordWordData.idealInclusion 𝔘 lam y) n := fun c y g hy n => by
    obtain ⟨γ₀, γ, h₀, h₁, -, h₂⟩ := SubMatrixWordWordData.clsIdentity_4 R 𝔘 a ha g
    have : (SubMatrixWordWordData.idealInclusion 𝔘 lam fun J => A.toGaussianGeometry.actFiltration (g J) (y J)) = γ (SubMatrixWordWordData.idealInclusion 𝔘 lam y) :=
      L2Filtration.ext (funext fun β => by rw [h₁, SubMatrixWordWordData.idealInclusionIdentity_18 𝔘 hl hy g h₀])
    rw [this]
    exact h₂ _ n
  refine ⟨{ 𝔏 := 𝔏, v := SubMatrixWordWordData.surjectiveIffValuation R 𝔘, cls := SubMatrixWordWordData.idealInclusion 𝔘 lam, mv := mv
            subsemiringDepMemOfEqOfMemMem := fun g n hn => (algebraMapInProof_147 g n).symm ▸ SubMatrixWordWordData.closureMembership R a ha g hn
            hIntegralIdentityIdentity := fun g n => (algebraMapInProof_147 g n).symm ▸ a.integralIdentity g n.pt.2
            oIdentity := fun g => (algebraMapInProof_147 g _).trans (a.baseIdentityMulActionEq g)
            tendstoGtMatrix_4 := fun c y z => SubMatrixWordWordData.tendstoGtMatrix_4 𝔘 hl
            tendstoGtLam_10 := fun c y => SubMatrixWordWordData.tendstoGtLam_10 𝔘 hl
            idealInclusionIdentity_7 := fun c y z => SubMatrixWordWordData.idealInclusionIdentity_7 𝔘 hl
            tendstoGtDist_4 := fun c y z ξ hy hz => SubMatrixWordWordData.tendstoGtDist_4 𝔘 hl hy hz ξ
            artinLSeriesEq := fun c y g hy => (zMod_5 c y g hy L2Point.o).1.trans (algebraMapInProof_147 g _).symm
            sumCongrEq := fun c y g n hy => (algebraMapInProof_147 g n).symm ▸ (zMod_5 c y g hy n).2
            naturalInProof_18 := fun c y z r' r x ξ h hx => ?_
            lamInProof_30 := fun c y z κ hy hz h => SubMatrixWordWordData.idealInclusionBound R 𝔘 hl hy hz (by simpa only [e] using h) }⟩
  simp only [e]
  refine SubMatrixWordWordData.tendstoGtLam_13 R 𝔘 hl h (hx.congr' ?_)
  filter_upwards [hlam.eventually_ge_atTop 1] with J h1
  have : (lam J : ℝ) ≠ 0 := by positivity
  simp only [σ]
  rw [mul_div_mul_left _ _ this]

end ArakelovDegree
end ArithmeticProofFramework
