import Conjectures.YesMetaSetTheory.SharpDevlinEmPresentationWellFounded.DevlinWellFoundedCode
import Conjectures.YesMetaSetTheory.SharpDevlinCodedSourceRows.BlueprintCodedOperator
import Conjectures.YesMetaSetTheory.SharpDevlinCodedSourceRows.BlueprintCodedRowValue
import Conjectures.YesMetaSetTheory.SharpDevlinCodedSourceRows.BlueprintCodedAtom
import Conjectures.YesMetaSetTheory.SharpDevlinCodedSourceRows.BlueprintCodedAssignment
import Conjectures.YesMetaSetTheory.SharpDevlinCodedSourceRows.BlueprintCodedComparison
import Conjectures.YesMetaSetTheory.SharpDevlinCodedSourceRows.BlueprintCodedTermRows
import Conjectures.YesMetaSetTheory.SharpDevlinCodedSourceRows.DevlinCodedRows

theorem Conjectures.YesMetaSetTheory.SharpDevlinCodedSourceRows :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let KP := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l KP
  let Name := fun X : M.Domain => {x : M.Domain // M.mem x X}
  let Term := YesMetaZFC.SetTheory.Definitional.Project.Term
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {ω θ₀ κ θ B H E c₀ X₀ R₀ C S T D K J Δ Cf Q S₀ P Tf A Ff : M.Domain}
    (hw : M.IsOmega ω) (std : YesMetaZFC.SetTheory.Internal.Omega_std_d ω)
    (empty : ∀ x, ¬ M.mem x B) (cover : M.MemberSubset ω θ₀)
    (ord : M.IsOrdinal κ) (oθ : M.IsOrdinal θ)
    (en : M.IsSetFunctionFromTo I E θ₀ H) (inc : M.IsIncreasingOrdinalSequence I E θ₀)
    (src : YesMetaZFC.SetTheory.Internal.Smdl_d I c₀ X₀ R₀)
    (ext : YesMetaZFC.SetTheory.Extensional
      (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R₀) src.2.1))
    (weak : YesMetaZFC.SetTheory.Internal.Wsk_d I ω c₀ X₀ B C S T D K)
    (HX : M.MemberSubset H X₀) (cap : M.MemberSubset H κ)
    (family : YesMetaZFC.SetTheory.Internal.Mc_family_d KP ω κ c₀ X₀ B B Cf Q S₀ P Tf J A Ff)
    (bp : YesMetaZFC.SetTheory.Internal.Bp_set_d I ω c₀ X₀ B B H J Δ)
    (ind : YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c₀ X₀ B B H)
    (qM : YesMetaZFC.SetTheory.Internal.Bl_model_m (YesMetaZFC.SetTheory.Internal.Bp_atom_d I ω B θ T Δ))
    (nameOrder : ∀ i k : Name θ, M.mem i.val k.val ↔
      qM.model.mem (qM.term (.gen (.inr i))) (qM.term (.gen (.inr k)))),
    ∃ o p B₀ A W F Eq MemRows, ∃ row,
      YesMetaZFC.SetTheory.Internal.Bl_coded_term_rows_d Z ω B θ T Δ o p B₀ A W F Eq MemRows row ∧
      ∃ X R c g, ∃ repr : qM.model.Domain → Name X,
        YesMetaZFC.SetTheory.Internal.Smdl_d I c X R ∧ (Function.Injective repr ∧ Function.Surjective repr) ∧
        (∀ x y, qM.model.mem x y ↔ entry (repr x).val (repr y).val R) ∧
        (∀ i : Name θ, (repr (qM.term (.gen (.inr i)))).val = i.val) ∧
        YesMetaZFC.SetTheory.InnerModel.Fn0_d F X g ∧
        (∀ a s, row a s → entry a.val (repr (qM.term s)).val g) ∧
        (∀ a b x y, entry a x g → entry b y g → (entry x y R ↔ entry a b MemRows)) ∧
        (YesMetaZFC.SetTheory.Wf_rel_d X R ↔ YesMetaZFC.SetTheory.Wf_rel_d F MemRows) ∧
        (∀ {n} (ρ : YesMetaZFC.SetTheory.Env M n) (x r : Term n), x.eval ρ = X → r.eval ρ = R →
          (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ
            (YesMetaZFC.SetTheory.wf_rel_pi_m x r) ↔ YesMetaZFC.SetTheory.Wf_rel_d F MemRows) ∧
          (YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ
            (YesMetaZFC.SetTheory.wf_rank_sigma_m x r) ↔ YesMetaZFC.SetTheory.Wf_rel_d F MemRows) ∧
          ((∃ α f, YesMetaZFC.SetTheory.Wf_rank0_d X R α f) ↔ YesMetaZFC.SetTheory.Wf_rel_d F MemRows)) := by
  intro M Z
  dsimp only
  intro ω θ₀ κ θ B H E c₀ X₀ R₀ C S T D K J Δ Cf Q S₀ P Tf A Ff
  intro hw std empty cover ord oθ en inc src ext weak HX cap family bp ind qM nameOrder
  exact YesMetaZFC.SetTheory.InnerModel.sharp_em_standardized_coded_source_l Z
    hw std empty cover ord oθ en inc src ext weak HX cap family bp ind qM nameOrder
