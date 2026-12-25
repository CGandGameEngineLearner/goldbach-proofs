module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.PreorderMatrixRowFromRowsData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.FromColsFromRows
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.DirectSumSubmodules

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.PreorderOrderTopTheory

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : PreorderMatrixRowFromRowsData R T) {ι κ : Type} [Fintype ι] [Fintype κ]

def MatrixAttributeFromColsData.lengthInProof (w : MatrixAttributeFromColsData R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem MatrixAttributeFromColsData.relIdentityLeOfMulLeMulLeft {w w' : MatrixAttributeFromColsData R T ι} (h : w.val (submoduleGeneralPosition R) ≤ w'.val (submoduleGeneralPosition R)) : w.lengthInProof r ≤ w'.lengthInProof r := by
  obtain ⟨y, hy⟩ := ncardEqAlgebraMap w.a w.k
  obtain ⟨z, hz, hk, hp⟩ := arithmeticActionIff_4.1 (h (arithmeticActionIff_4.2 ⟨y, hy.mem, hy.ker, rfl⟩))
  obtain ⟨θ, hθ, lift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := lift w'.k 0 (hk.trans (arithmeticActionEqZero y).symm)
  obtain ⟨l', hl'⟩ := lift w'.p w.p hp
  exact r.elimBound_5 hθ (hl.trans (zero_add _)) hl'

variable (R T) in
@[reducible] def linearIndependentEqInl : SubmoduleSystem.{0} R :=
  SubmoduleSystem.subringLinearMap (GeneralPositionImpl R T) (fun ι => Set.range (MatrixAttributeFromColsData.val (submoduleGeneralPosition R) : MatrixAttributeFromColsData R T ι → _)) (rangeInProof_35 topIdentity_19)

def lengthInProof (A : (linearIndependentEqInl R T).Sub ι) : ℝ := A.2.choose.lengthInProof r

theorem len_eqImpl (A : (linearIndependentEqInl R T).Sub ι) (w : MatrixAttributeFromColsData R T ι) (h : w.val (submoduleGeneralPosition R) = A.1) : lengthInProof r A = w.lengthInProof r :=
  le_antisymm (MatrixAttributeFromColsData.relIdentityLeOfMulLeMulLeft r (A.2.choose_spec.trans h.symm).le) (MatrixAttributeFromColsData.relIdentityLeOfMulLeMulLeft r (A.2.choose_spec.trans h.symm).ge)

theorem monoLeTrans_2 : ValuationSubringMvPolynomial (M := linearIndependentEqInl R T) (lengthInProof r) where
  mono {_ _ A B} h := MatrixAttributeFromColsData.relIdentityLeOfMulLeMulLeft r (A.2.choose_spec.le.trans (le_trans h B.2.choose_spec.ge))
  matrixSub_14 t A := by
    obtain ⟨w, hw⟩ := A.2
    have hkerImpl : MatrixAttributeFromColsData.val (submoduleGeneralPosition R) ⟨w.a, fromRows w.k (t * w.p), w.p⟩ = (A ⊓ SubmoduleSystem.Sub.comap t ⊥).1 := by
      rw [SubmoduleSystem.Sub.subMatrixEq, SubmoduleSystem.Sub.comapSubmoduleEqComap, SubmoduleSystem.Sub.subEqBot_3, ← hw]
      exact (comapEqFromRows w.a w.k w.p t).symm
    have himImpl : MatrixAttributeFromColsData.val (submoduleGeneralPosition R) ⟨w.a, w.k, t * w.p⟩ = (A.map t).1 := by
      rw [SubmoduleSystem.Sub.arithmeticActionIdentity_14, ← hw]
      exact (aevalIdentity_55 w.a w.k w.p t).symm
    rw [len_eqImpl r A w hw, len_eqImpl r _ _ hkerImpl, len_eqImpl r _ _ himImpl]
    simp only [MatrixAttributeFromColsData.lengthInProof, r.fromRowsIdentity_2]
    ring

variable (R) in
def subInProof_69 (t : T) : (linearIndependentEqInl R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem iffSupUnivEqISup {t : T} {x : Unit → GeneralPositionImpl R T} : x ∈ (subInProof_69 R t).1 ↔ x () ∈ submoduleGeneralPosition R t := by
  refine arithmeticActionIff_4.trans ⟨?_, fun h => ⟨x, fun _ => h, arithmeticActionEqZero _, arithmeticActionEqEval _⟩⟩
  rintro ⟨y, hy, -, rfl⟩
  rw [arithmeticActionEqEval]
  exact hy ()

theorem monotoneInProof_46 : Monotone (subInProof_69 R : T → _) := fun _ _ h _ hx => iffSupUnivEqISup.2 (monotoneSubmodule_2 h (iffSupUnivEqISup.1 hx))

theorem topIdentity_42 : subInProof_69 R (⊤ : T) = ⊤ := top_unique fun _ _ => iffSupUnivEqISup.2 (topIdentity_19 (R := R) (T := T) ▸ trivial)

theorem univIdentity_49 (a : ι → T) (t : Matrix κ ι R) :
    lengthInProof r (Finset.univ.sup fun i => SubmoduleSystem.Sub.columnImage (fun k => t k i) (subInProof_69 R (a i))) = r.N a t := by
  rw [len_eqImpl r _ ⟨a, (0 : Matrix Empty ι R), t⟩]
  · simp only [MatrixAttributeFromColsData.lengthInProof, r.fromRowsIdentity, r.zero, sub_zero]
  · rw [SubmoduleSystem.Sub.supIdentity_2, Finset.sup_univ_eq_iSup]
    refine (matrixEqLinearMap_2 a t).trans (iSup_congr fun i => Submodule.ext fun x => ?_)
    simp only [SubmoduleSystem.Sub.scalarColumnImageIff, iffSupUnivEqISup, Submodule.mem_map, eq_comm (a := x)]
    rfl

theorem relIdentity_42 {M : FiniteMassSubmoduleSystem.{0} R} (A : ι → M.Sub κ) :
    FiniteMassSubmoduleSystem.rank (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [← Finset.sup_univ_eq_iSup]
  rfl

theorem PreorderMatrixRowFromRowsData.surjectiveEqRel : ∃ (M : FiniteMassSubmoduleSystem.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      FiniteMassSubmoduleSystem.rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (U (a i))) = r.N a t := by
  have h := monoLeTrans_2 r
  obtain ⟨N, φ, hφ⟩ := (MeasuredSubmoduleSystem.subringLinearMap (linearIndependentEqInl R T) _ h.towGt).algebraicIndependentLeCard
  have hlen : ∀ (ι : Type) [Fintype ι] (A : (linearIndependentEqInl R T).Sub ι), N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (lengthInProof r A) := by
    intro ι _ A
    rw [← φ.appEqBot, hφ]
    simp only [inf_bot_eq, h.numberFieldEqOne, sub_zero]
  have hfin : N.rel (⊤ : N.toSubmoduleSystem.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.appEqTop, hlen]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨N, hfin⟩, fun t => φ.app Unit (subInProof_69 R t), fun _ _ e => φ.mono (monotoneInProof_46 e), ?_, fun a t => ?_⟩
  · simp only [topIdentity_42, φ.appEqTop]
  · rw [relIdentity_42, ← univIdentity_49, ← ENNReal.toReal_ofReal (r := lengthInProof r _) (h.numberFieldEqOne.ge.trans (h.mono bot_le)), ← hlen,
      φ.appEqSup]
    simp only [φ.appIdentity_6]

end ArithmeticProofFramework.PreorderOrderTopTheory
