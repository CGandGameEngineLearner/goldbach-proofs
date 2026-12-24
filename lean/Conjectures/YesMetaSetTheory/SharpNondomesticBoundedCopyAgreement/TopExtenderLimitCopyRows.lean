import Conjectures.YesMetaSetTheory.SharpNondomesticLimitCopyCoherence.TopExtenderLimitCopyGraph
import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderClassStages

/-! # 极限复制从原入腿逐行回读 -/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原两条入腿与较早的内部阶段复制图共同确定一个极限行。 -/
def Nd_top_limit_copy_row_d {ω c₀ : M.Domain} (h : Nd_top_prefix_family_d Z ω c₀)
    (i k H U x y : M.Domain) : Prop :=
  ∃ j l f g s a b, M.mem j i ∧ M.mem l k ∧ Rd_entry_d j l H ∧ Rd_entry_d j s U ∧
    h.edge j i f ∧ h.edge l k g ∧ Rd_entry_d a x f ∧ Rd_entry_d a b s ∧ Rd_entry_d b y g

/-- 将覆盖锥构造的极限复制行改用同一顶迭代的原箭头回读。限制较早
    复制表时只需截取源指标，两个极限的原入腿保持原样。 -/
theoremₛ Nd_top_limit_copy_d.original_rows_l
    {ω c₀ i k d X d' Y P R H U T t : M.Domain}
    (history : Nd_top_prefix_family_d Z ω c₀)
    (copy : Nd_top_limit_copy_d Z ω d X d' Y P R H T t)
    (left : ∀ j f, Rd_entry_d j f P ↔ M.mem j i ∧ history.edge j i f)
    (right : ∀ l g, Rd_entry_d l g R ↔ M.mem l k ∧ history.edge l k g)
    (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) T U i) :
    ∀ x y, Rd_entry_d x y t ↔ Nd_top_limit_copy_row_d Z history i k H U x y := by
  intro x y
  constructor
  · intro xy
    obtain_dep ⟨j, l, f, g, s, a, b, jl, js, jf, lg, ax, ab, by'⟩ := (copy.rows x y).mp xy
    obtain ⟨ji, originalLeft⟩ := (left j f).mp jf
    obtain ⟨lk, originalRight⟩ := (right l g).mp lg
    exact ⟨j, l, f, g, s, a, b, ji, lk, jl, ((restriction.2 j s).mp js).2,
      originalLeft, originalRight, ax, ab, by'⟩
  · rintro ⟨j, l, f, g, s, a, b, ji, lk, jl, js, jf, lg, ax, ab, by'⟩
    exact (copy.rows x y).mpr ⟨j, l, f, g, s, a, b, jl, (restriction.2 j s).mpr ⟨ji, js⟩,
      (left j f).mpr ⟨ji, jf⟩, (right l g).mpr ⟨lk, lg⟩, ax, ab, by'⟩

end YesMetaZFC.SetTheory.LargeCardinal
