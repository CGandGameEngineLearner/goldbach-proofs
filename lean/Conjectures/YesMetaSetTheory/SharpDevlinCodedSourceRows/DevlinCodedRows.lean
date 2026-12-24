import Conjectures.YesMetaSetTheory.SharpDevlinCodedSourceRows.BlueprintCodedTermRows
import Conjectures.YesMetaSetTheory.SharpDevlinEmPresentationWellFounded.DevlinWellFoundedCode

/-! # 从原编码实现到 Devlin V.3.1 的标准呈示 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在同一个原 EM 码上构造商行和字面序数呈示，并读出源自该关系的
    内部良基性与秩条件。输入实现只要求是编码外延结构。 -/
theoremₛ sharp_em_standardized_coded_source_l
    {ω θ₀ κ θ B H E c₀ X₀ R₀ C S T D K J Δ Cf Q S₀ P Tf A Ff : M.Domain}
    (hw : M.IsOmega ω) (std : Omega_std_d ω) (empty : ∀ x, ¬ M.mem x B)
    (cover : M.MemberSubset ω θ₀) (ord : M.IsOrdinal κ) (oθ : M.IsOrdinal θ)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ₀ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ₀)
    (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c₀ X₀ R₀) (ext : Extensional (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) src.2.1))
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ X₀ B C S T D K)
    (HX : M.MemberSubset H X₀) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c₀ X₀ B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ X₀ B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ X₀ B B H)
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B θ T Δ))
    (nameOrder : ∀ i k : (fun X : M.Domain => {x // M.mem x X}) θ, M.mem i.val k.val ↔
      qM.model.mem (qM.term (.gen (.inr i))) (qM.term (.gen (.inr k)))) :
    ∃ o p B₀ A W F Eq MemRows, ∃ row,
      Bl_coded_term_rows_d Z ω B θ T Δ o p B₀ A W F Eq MemRows row ∧
      ∃ X R c g, ∃ repr : qM.model.Domain → (fun X : M.Domain => {x // M.mem x X}) X,
        Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ (Function.Injective repr ∧ Function.Surjective repr) ∧
        (∀ x y, qM.model.mem x y ↔ Rd_entry_d (repr x).val (repr y).val R) ∧
        (∀ i : (fun X : M.Domain => {x // M.mem x X}) θ, (repr (qM.term (.gen (.inr i)))).val = i.val) ∧
        Fn0_d F X g ∧ (∀ a s, row a s → Rd_entry_d a.val (repr (qM.term s)).val g) ∧
        (∀ a b x y, Rd_entry_d a x g → Rd_entry_d b y g →
          (Rd_entry_d x y R ↔ Rd_entry_d a b MemRows)) ∧
        (Wf_rel_d X R ↔ Wf_rel_d F MemRows) ∧
        (∀ {n} (ρ : Env M n) (x r : Term n), x.eval ρ = X → r.eval ρ = R →
          (Formula.satisfies ρ (wf_rel_pi_m x r) ↔ Wf_rel_d F MemRows) ∧
          (Formula.satisfies ρ (wf_rank_sigma_m x r) ↔ Wf_rel_d F MemRows) ∧
          ((∃ α f, Wf_rank0_d X R α f) ↔ Wf_rel_d F MemRows)) := by
  obtain_dep ⟨o, p, B₀, A, W, F, Eq, MemRows, row, rows⟩ :=
    bl_coded_term_rows_l Z hw std empty cover ord oθ en inc src ext weak HX cap family bp ind
  exact ⟨o, p, B₀, A, W, F, Eq, MemRows, row, rows,
    sharp_em_standardized_candidate_l Z hw oθ weak qM row rows nameOrder⟩

end YesMetaZFC.SetTheory.InnerModel
