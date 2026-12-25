module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.OverValuationCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.Length

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] (M : FiniteMassSubmoduleSystem.{u} R)
abbrev Sub (ι : Type) := M.toSubmoduleSystem.Sub ι
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
def rank (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal
theorem existsIsLUB_3 (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := RelAddEdistTheory.existsIsLUB s
theorem existsIsGLB_3 (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := RelAddEdistTheory.existsIsGLB s
theorem rank_sup_add_rank_inf (A B : M.Sub ι) : rank (A ⊔ B) + rank (A ⊓ B) = rank A + rank B := RelAddEdistTheory.addIdentity_263 A B
theorem strictMono_rank : StrictMono (rank : M.Sub ι → ℝ) := RelAddEdistTheory.strictMonoSub_2
theorem tendstoBound_6 (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n => rank (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => rank (a n)) atTop (𝓝 (rank b)) := RelAddEdistTheory.tendstoBound_10 a h
theorem tendstoBound_4 (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n => rank (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => rank (a n)) atTop (𝓝 (rank b)) := RelAddEdistTheory.tendstoBound_11 a h
theorem rank_bot : rank (⊥ : M.Sub ι) = 0 := by rw [rank, M.rel_eq_zero_of_le le_rfl]; rfl
instance : CompleteRankLattice (M.Sub ι) where
  __ := (inferInstance : Lattice (M.toSubmoduleSystem.Sub ι))
  __ := (inferInstance : BoundedOrder (M.toSubmoduleSystem.Sub ι))
  sSup s := (existsIsLUB_3 s).choose
  sInf s := (existsIsGLB_3 s).choose
  isLUB_sSup s := (existsIsLUB_3 s).choose_spec
  isGLB_sInf s := (existsIsGLB_3 s).choose_spec
  val := rank
  val_sup_add_val_inf := rank_sup_add_rank_inf
  strict := strictMono_rank
  up := tendstoBound_6
  down := tendstoBound_4
  val_bot := rank_bot
theorem subCardEq (A : M.Sub ι) : val A = rank A := rfl
def mass (M : FiniteMassSubmoduleSystem.{u} R) : ℝ := rank (⊤ : M.Sub Unit)
theorem rank_top_eq_card_mul_mass : rank (⊤ : M.Sub ι) = Fintype.card ι * M.mass := by
  rw [rank, RelAddEdistTheory.relEqCard_4, ENNReal.toReal_mul, ENNReal.toReal_natCast, mass, rank]
theorem rank_eq_rank_map_add_rank_inf_ker (t : Matrix κ ι R) (A : M.Sub ι) : rank A = rank (A.map t) + rank (A ⊓ SubmoduleSystem.Sub.comap t ⊥) :=
  RelAddEdistTheory.addIdentity_220 (RelAddEdistTheory.relIdentity_6 _ t A ⊥)
theorem rank_directSum (A : M.Sub ι) (B : M.Sub κ) : rank (A.directSum B : M.Sub (ι ⊕ κ)) = rank A + rank B := by
  rw [rank, RelAddEdistTheory.relIdentity_43, ENNReal.toReal_add (RelAddEdistTheory.relDistinct _ _) (RelAddEdistTheory.relDistinct _ _), rank, rank]
abbrev F (M : FiniteMassSubmoduleSystem.{u} R) := L2Filtration (M.Sub Unit)
theorem relDistinct (A B : M.Sub ι) : M.rel A B ≠ ∞ := RelAddEdistTheory.relDistinct A B
theorem relEqENNReal_2 (A B : M.Sub ι) : M.rel A B = ENNReal.ofReal (RealValuedLattice.rel A B) := by
  have h : RealValuedLattice.rel A B = (M.rel A B).toReal := sub_eq_of_eq_add (RelAddEdistTheory.relIdentity_41 A B)
  rw [h, ENNReal.ofReal_toReal (relDistinct A B)]
theorem relIdentity_4 (A B : M.Sub ι) : (M.rel A B).toReal = RealValuedLattice.rel A B := by
  rw [relEqENNReal_2, ENNReal.toReal_ofReal (RealValuedLattice.relNonneg A B)]
theorem matrixEqRange : ArithmeticProofFramework.totalRank (M.Sub Unit) = M.mass := rfl
theorem subEqCard_3 : ArithmeticProofFramework.totalRank (M.Sub ι) = Fintype.card ι * M.mass := rank_top_eq_card_mul_mass
theorem submoduleSystemEqSum {J : Type} [Fintype J] (A : J → M.Sub ι) : rank (SubmoduleSystem.Sub.pi A : M.Sub (ι × J)) = ∑ j, rank (A j) := by
  rw [rank, ← SubmoduleSystem.Sub.subEqBot_10, M.relIdentity_12, ENNReal.toReal_sum fun _ _ => relDistinct _ _]
  rfl
theorem subEqCard_2 (U : M.Sub Unit) : rank (U.pow ι : M.Sub ι) = Fintype.card ι * rank U := by
  rw [rank, ← SubmoduleSystem.Sub.subEqBot_8, RelAddEdistTheory.relEqCard_3, ENNReal.toReal_mul, ENNReal.toReal_natCast, rank]
theorem subBound_3 (t : Matrix κ ι R) (A : M.Sub ι) : rank (A.map t : M.Sub κ) ≤ rank A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (rank_eq_rank_map_add_rank_inf_ker t A).ge
theorem subIdentity_6 (f : M.toSubmoduleSystem.subalgebraEnd) (A : M.Sub ι) :
    rank A = rank (A.subInProof_3 f : M.Sub ι) + rank (A ⊓ SubmoduleSystem.Sub.subInProof_18 f ⊥) :=
  RelAddEdistTheory.addIdentity_220 (RelAddEdistTheory.relIdentity_24 _ f A ⊥)
theorem subBound_7 (t : Matrix κ ι R) (A B : M.Sub ι) : RealValuedLattice.rankDistance (A.map t : M.Sub κ) (B.map t) ≤ RealValuedLattice.rankDistance A B := by
  simp only [RealValuedLattice.relIdentity_2, ← relIdentity_4]
  gcongr
  exacts [relDistinct _ _, M.relBound_5 t A B, relDistinct _ _, M.relBound_5 t B A]
theorem comapSubmoduleBound (t : Matrix κ ι R) (A B : M.Sub κ) :
    RealValuedLattice.rankDistance (A.comap t : M.Sub ι) (B.comap t) ≤ RealValuedLattice.rankDistance A B := by
  simp only [RealValuedLattice.relIdentity_2, ← relIdentity_4]
  gcongr
  exacts [relDistinct _ _, M.relBound_8 t A B, relDistinct _ _, M.relBound_8 t B A]
theorem submoduleSystemEqSub {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub ι) :
    ((⨆ j, A j).map t : M.Sub κ) = ⨆ j, ((A j).map t : M.Sub κ) := (SubmoduleSystem.Sub.galoisConnectionSub_2 t).l_iSup
theorem comap_iInfImpl {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub κ) :
    ((⨅ j, A j).comap t : M.Sub ι) = ⨅ j, ((A j).comap t : M.Sub ι) := (SubmoduleSystem.Sub.galoisConnectionSub_2 t).u_iInf
theorem ofFiniteSupUnivEqISupEq {J : Type} [Finite J] (A : J → M.Sub ι) : (⨆ j, A j).1 = ⨆ j, (A j).1 := by
  have := Fintype.ofFinite J
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, SubmoduleSystem.Sub.supIdentity_2]
theorem submoduleSystemIdentity_2 (t : Matrix κ ι R) (U : ι → M.Sub Unit) : (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (U i) : M.Sub κ) =
    (SubmoduleSystem.Sub.pi U).map (Matrix.of fun k (p : Unit × ι) => t k p.2) :=
  Subtype.ext ((ofFiniteSupUnivEqISupEq _).trans (RelAddEdistTheory.submoduleSystemIdentity_2 t U))
theorem subLeCard_9 (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) := by
  simp only [subCardEq, subEqCard_2, mul_sub, le_refl]
def subInProof_49 (ι : Type) [Fintype ι] (x : M.F) : L2Filtration (M.Sub ι) :=
  L2Filtration.stepStepGt ⟨SubmoduleSystem.Sub.pow ι, fun _ _ => SubmoduleSystem.Sub.spanBound_2⟩ (Fintype.card ι) subLeCard_9 SubmoduleSystem.Sub.subEqTop_3 SubmoduleSystem.Sub.subEqBot_8 x
@[simp] theorem stepIdentity_9 (x : M.F) (a : ℝ) : (subInProof_49 ι x).step a = (x.step a).pow ι := rfl

def SubAppCondition {M N : FiniteMassSubmoduleSystem.{u} R} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) : Prop :=
  ∀ ι [Fintype ι] (A : M.Sub ι), rank (M := N) (φ.app ι A) = rank A
namespace SubAppCondition
variable {M N P : FiniteMassSubmoduleSystem.{u} R} {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (h : SubAppCondition φ)
theorem idImpl (M : FiniteMassSubmoduleSystem.{u} R) : SubAppCondition (SubmoduleSystem.Hom.idImpl M.toSubmoduleSystem) := fun _ _ _ => rfl
include h
theorem comp {ψ : N.toSubmoduleSystem.Hom P.toSubmoduleSystem} (h' : SubAppCondition ψ) : SubAppCondition (ψ.comp φ) := fun ι _ A => (h' ι _).trans (h ι A)
theorem relInProof_7 (A B : M.Sub ι) : RealValuedLattice.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = RealValuedLattice.rel A B := by
  simp only [RealValuedLattice.rel, subCardEq, ← φ.appIdentity, h ι]
theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [relEqENNReal_2, relEqENNReal_2, h.relInProof_7]
theorem inrLeCard (A B : M.Sub ι) : RealValuedLattice.rankDistance (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = RealValuedLattice.rankDistance A B := by
  rw [RealValuedLattice.relIdentity_2, RealValuedLattice.relIdentity_2, h.relInProof_7, h.relInProof_7]
theorem valuationIffComap {A B : M.Sub ι} : φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun l => RealValuedLattice.aLeB ((h.relInProof_7 A B).symm.trans (RealValuedLattice.relEqZero l)).le, φ.mono⟩
theorem injectiveAlgebraMap : Function.Injective (φ.app ι) := fun _ _ e => le_antisymm (h.valuationIffComap.1 e.le) (h.valuationIffComap.1 e.ge)
theorem eNNRealLeMetric : N.mass = M.mass := by rw [FiniteMassSubmoduleSystem.mass, ← φ.appEqTop, h, FiniteMassSubmoduleSystem.mass]
theorem appIdentity_7 {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  RelAddEdistTheory.iSupLeOrderHomClassEq (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A
theorem appIdentity_17 {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j) : N.Sub ι) :=
  RelAddEdistTheory.leIInfOrderHomClassEq (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A
end SubAppCondition
theorem coneSub {M N : FiniteMassSubmoduleSystem.{u} R} {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem}
    (h : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : SubAppCondition φ := fun ι _ A => by
  rw [rank, ← φ.appEqBot, h, rank]
def mapFiltration {M N : FiniteMassSubmoduleSystem.{u} R} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (h : ∀ A : M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A)
    (x : M.F) : N.F :=
  L2Filtration.mapRankPreserving (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o N.Sub Unit) h (φ.app Unit).map_top' x
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
