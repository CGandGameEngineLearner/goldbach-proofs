import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHierarchy

/-! # Jensen–Steel 4.9 的共同坍塌比较

两个坍塌层是同一谓词下的 Jensen 层。先比较其序数索引，再沿同一环境
嵌入搬运严格隶属与两个谓词之间的截迹等式。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一次环境坍塌若将两候选送至同一谓词的 Jensen 层，则其载体与所给谓词截迹可比较。 -/
theoremₛ js_stack_compare_collapse_l
    {ω H U c d R T j E a b X₀ Y₀ X Y P₀ Q₀ P Q : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c H R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U T) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H U j)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (lx : Ja_value_d E a X₀) (ly : Ja_value_d E b Y₀)
    (cutX : Ra_cut_d E X₀ P₀) (cutY : Ra_cut_d E Y₀ Q₀)
    (xx : Rd_entry_d X₀ X j) (yy : Rd_entry_d Y₀ Y j)
    (pp : Rd_entry_d P₀ P j) (qq : Rd_entry_d Q₀ Q j) :
    (X = Y ∧ P = Q) ∨ (M.mem X Y ∧ Ra_cut_d Q X P) ∨ (M.mem Y X ∧ Ra_cut_d P Y Q) := by
  have moveCut {D B F D' B' F'} (dd : Rd_entry_d D D' j) (bb : Rd_entry_d B B' j)
      (ff : Rd_entry_d F F' j) : Ra_cut_d D B F ↔ Ra_cut_d D' B' F' := by
    let ρ (D B F : M.Domain) : Env M 3 :=
      ⟨Fin.cases D (Fin.cases B (fun _ => F)), fun _ => D⟩
    have tr := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw th tu src dst map (n := 3)
      (ra_cut_m (.bound 0) (.bound 1) (.bound 2))
      (ra_cut_m_freeClosed _ _ _ rfl rfl rfl) (ra_cut_delta_l ..)
      (ρ D B F) (ρ D' B' F') (Fin.cases dd (Fin.cases bb (fun _ => ff)))
    have read (D B F : M.Domain) :
        Formula.satisfies (ρ D B F) (ra_cut_m (.bound 0) (.bound 1) (.bound 2)) ↔
          Ra_cut_d D B F := by
      rw [ra_cut_sat_l] <;> rfl
    exact (read D B F).symm.trans (tr.trans (read D' B' F'))
  have restrict {B C F G} (sub : M.MemberSubset B C)
      (small : Ra_cut_d E B F) (large : Ra_cut_d E C G) : Ra_cut_d G B F := by
    apply ra_cut_iff_l.mpr
    intro x
    exact ((ra_cut_iff_l.mp small) x).trans (and_congr_right fun xb =>
      (((ra_cut_iff_l.mp large) x).trans (and_iff_right (sub x xb))).symm)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa ob with eq | lt | gt
  · subst b
    have carriers := ja_value_unique_l (ZF.models_kpi_l Z) lx ly
    subst Y₀
    have traces := ra_cut_unique_l Z.1 cutX cutY
    subst Q₀
    exact Or.inl ⟨map.1.1.1.2 _ _ _ xx yy, map.1.1.1.2 _ _ _ pp qq⟩
  · have mem := ja_value_mem_l (ZF.models_kpi_l Z) lt lx ly
    have cut := restrict (ja_value_trans_l (ZF.models_kpi_l Z) ly X₀ mem) cutX cutY
    exact Or.inr (Or.inl ⟨(Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst map xx yy).mp mem, (moveCut qq xx pp).mp cut⟩)
  · have mem := ja_value_mem_l (ZF.models_kpi_l Z) gt ly lx
    have cut := restrict (ja_value_trans_l (ZF.models_kpi_l Z) lx Y₀ mem) cutY cutX
    exact Or.inr (Or.inr ⟨(Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst map yy xx).mp mem, (moveCut pp yy qq).mp cut⟩)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
