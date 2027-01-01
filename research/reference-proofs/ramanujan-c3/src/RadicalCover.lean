import CuspEscape
import CompactAdeles
import Conjectures.GeneralizedRamanujan.AdelicGroupTopology
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem additive_cocompact :
    ∃ D : Set (Adeles F), IsCompact D ∧ ∀ x, ∃ a : F, x - globalDiagonal k a ∈ D :=
  global_cover k (Conjectures.GeneralizedRamanujan.CompactLocalIntegers k F)

namespace C3
open GroupModel
variable {n : ℕ} {H : GroupModel F n} {a : InnerCocycle H} (P : InnerPresentation a)

def RadicalSteps : Prop :=
  ∀ R U : GroupModel F n, U.geom ≤ P.model.geom → R.geom < P.model.geom →
    (∃ B, IsBorelOf B P.model.geom ∧ B ≤ R.geom) →
    IsUnipotentRadicalOf U.geom R.geom →
    AdditiveSteps (F := F) k (U.diagonal k).range ⊤

theorem compact_radicals (h : RadicalSteps k P) : RadicalCompact k P := by
  intro R U j hr hb hu
  have : IsTopologicalGroup U.adelic :=
    Conjectures.GeneralizedRamanujan.AdelicGroupTopology F n U
  obtain ⟨C,hC,hc⟩ := steps_cover k _ (h R U j hr hb hu)
    (Conjectures.GeneralizedRamanujan.CompactLocalIntegers k F)
  refine ⟨C,hC,fun x => ?_⟩
  obtain ⟨_,⟨r,rfl⟩,hr⟩ := hc x (Subgroup.mem_top x)
  exact ⟨r,hr⟩

variable {G : QuasiSplitModel F n}
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]

def ReductionData {b : InnerCocycle G.group} (Q : InnerPresentation b) :=
  RadicalSteps k Q ∧ ∀ K, SiegelEscape k Q Λ K

def AllReduction :=
  ReductionData (G := G) k Λ (InnerPresentation.identity G.group) ∧
    ∀ i (e : i ≠ I.neutral), ReductionData (G := G) k Λ (J i e)

theorem finite_by_escape (h : AllReduction (G := G) k I J Λ) :
    BundleFinite (G := G) k I J Λ := by
  apply finite_from_reduction
  exact fun K => ⟨⟨h.1.2 K,compact_radicals k _ h.1.1⟩,
    fun i e => ⟨(h.2 i e).2 K,compact_radicals k _ (h.2 i e).1⟩⟩

end C3
end
end ResearchSupport.Defs.Ramanujan
