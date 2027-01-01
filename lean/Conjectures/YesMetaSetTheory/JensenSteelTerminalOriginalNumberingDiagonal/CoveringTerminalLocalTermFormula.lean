import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermComplete
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaWitnesses


/-! # 源模型内的原项读取 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF)

/-- 源内部的局部核验读取原标签上的项值。量化的传递界和证书都处于源内。 -/
theoremₛ pr_terminal_local_term_read_l {A B α β S L c R : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d A α S)
    (ob : M.IsOrdinal β) (order : Ra_order_value_d A β S L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B R) (same : ∀ a, M.mem a S → (M.mem a A ↔ M.mem a B))
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 6)
    (label : M.mem (ρ.bound 1).val (ρ.bound 2).val) :
    Formula.satisfies ρ pr_terminal_local_term_m ↔
      Ra_term_d (ZF.modelsKP Z) (ρ.bound 2).val A L (ρ.bound 3).val (ρ.bound 4).val (ρ.bound 5).val
        S (ρ.bound 1).val (ρ.bound 0).val := by
  have tr : M.TransitiveSet S := ja_value_trans_l (ZF.models_kpi_l Z) level
  refine (pr_terminal_local_term_witnesses_l (ZF.modelsKP Z) hs tr ρ).trans ⟨?_, ?_⟩
  · rintro ⟨_, _, localProof⟩
    exact js_term_found_sound_l Z oa level ob order hs same label localProof
  · rintro ⟨_, G, _, n, nS, original, root⟩
    have localProof := js_term_found_complete_l Z oa level ob order hs same original
      n (ρ.bound 1).val (ρ.bound 0).val root
    exact ⟨n, nS, localProof⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
