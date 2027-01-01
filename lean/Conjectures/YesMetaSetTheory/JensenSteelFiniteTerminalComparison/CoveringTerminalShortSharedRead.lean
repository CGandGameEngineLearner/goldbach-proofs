import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoveringTerminalSharedNumbering

/-! # 原码位的共同编号读取

对固定的实际支撑和测试集，连接原行号与共同平方编号。-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_cover_short_member_iff_shared_bit_l
    {μ H T D number P qSquare f g C a test α β z r : M.Domain} {holds : Prop}
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D H T)
    (numberE : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) number D μ)
    (numberQ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) qSquare P μ)
    (common : ∀ p s a' b' d i, M.mem p H → M.mem s T →
      Rd_entry_d p a' f → Rd_entry_d s b' g → KPair_d M d p s → Rd_entry_d d i number →
        ∃ w, KPair_d M w a' b' ∧ Rd_entry_d w i qSquare)
    (ha : M.mem a H) (ht : M.mem test T)
    (hα : Rd_entry_d a α f) (hβ : Rd_entry_d test β g)
    (pair : KPair_d M z α β) (entry : Rd_entry_d z r qSquare)
    (read : holds ↔ ∃ d i, KPair_d M d a test ∧ Rd_entry_d d i number ∧ M.mem i C) :
    holds ↔ M.mem r C := by
  obtain_dep ⟨d, hd⟩ := (kp_pair_l (ZF.modelsKP Z)).total a test
  have hdD := (product d).mpr ⟨a, ha, test, ht, hd⟩
  obtain_dep ⟨i, _, hdi⟩ := numberE.2.2 d hdD
  obtain_dep ⟨w, hw, hwi⟩ := common a test α β d i ha ht hα hβ hd hdi
  have samePair := kpair_unique_l M Z.1 hw pair
  subst w
  have sameBit := numberQ.1.2 z i r hwi entry
  subst i
  constructor
  · intro hit
    obtain_dep ⟨d', r', hd', hd'r', hr'C⟩ := read.mp hit
    have same := kpair_unique_l M Z.1 hd' hd
    subst d'
    exact numberE.1.2 d r' r hd'r' hdi ▸ hr'C
  · intro hrC
    exact read.mpr ⟨d, r, hd, hdi, hrC⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
