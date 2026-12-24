import Conjectures.YesMetaSetTheory.StackingRegularCoreSequenceFactor.RegularCoreSequenceFactor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation

/-! # 短坍塌的原测量域

将原主图的像限制回临界点，逐项取得源中原有的子集。若短载体经凝聚
落入原核心模型的初段，而且原源已穷尽其中的低子集，同一个认证见证
便覆盖短载体的准确测量域。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 短主图逐点固定临界点下的序数。在短载体内部把原子集的同一主图像
    分离至临界点，得到原子集本身。 -/
theoremₛ stacking_short_contains_original_measured_subsets_l
    {κ α A E a V P b c R d S q : M.Domain}
    (ob : M.IsOrdinal b) (levA : Ja_value_d E a A) (levV : Ja_value_d P b V)
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c A E R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d V P S)
    (qMap : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S q src.1 dst.1)
    (above : M.mem κ α) (qMove : Rd_entry_d κ α q)
    (qFixed : ∀ t, M.mem t κ → Rd_entry_d t t q) :
    ∀ x, M.mem x A → M.MemberSubset x κ → M.mem x V := by
  let L := ZF.models_kpi_l Z
  have trV := ja_value_trans_l L levV
  have fm := qMap.s0_l.fin_map_l (ZF.modelsKP Z) src dst (ja_value_trans_l L levA) trV
  have κV := trV α (fm.inject.1.output_mem_of_pairMember qMove) κ above
  intro x xA small
  obtain_dep ⟨u, uV, xu⟩ := fm.inject.1.2.2 x xA
  let φ : Delta0UnarySchema 1 :=
    { code := closedₛ .mem .newest (.bound 1), delta0 := deltaₛ .mem .. }
  let ρ : Env M 1 := ⟨fun _ => κ, fun _ => κ⟩
  obtain_dep ⟨B, BV, spec⟩ := ja_separation_l Z ob levV uV φ ρ (fun _ => κV)
  have cut t : M.mem t B ↔ M.mem t u ∧ M.mem t κ := by
    refine (spec t).trans (and_congr_right fun _ => ?_)
    simp only [φ, ρ, schema_read, Formula.satisfies_mem_iff]
    rfl
  have eq := Z.1.eq_of_same_members B x fun t => (cut t).trans
    ⟨fun ⟨tu, tκ⟩ => (fm.member (qFixed t tκ) xu).mpr tu,
      fun tx => ⟨(fm.member (qFixed t (small t tx)) xu).mp tx, small t tx⟩⟩
  exact eq ▸ BV

/-- 在凝聚识别的小初段上，重新验证原短扩张子认证的精确测量域。在源和
    短载体上使用同一原幂集算子，同一原序列临界点截取与同一认证嵌入。 -/
theoremₛ stacking_certified_short_domain_l
    {ω κ α γ A E a V P b B c R d S q D Eκ F : M.Domain}
    (ob : M.IsOrdinal b) (levA : Ja_value_d E a A) (levV : Ja_value_d P b V)
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c A E R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d V P S)
    (qMap : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S q src.1 dst.1)
    (above : M.mem κ α) (qMove : Rd_entry_d κ α q)
    (qFixed : ∀ t, M.mem t κ → Rd_entry_d t t q)
    (initial : M.MemberSubset V B)
    (oldSubsets : ∀ x, M.mem x B → M.MemberSubset x κ → M.mem x A)
    (domain : ∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ)
    (cert : Stacking_collapse_cert_2_2_d Z ω κ γ α A Eκ F) :
    (∀ x, M.mem x D ↔ M.mem x V ∧ M.MemberSubset x κ) ∧
      Stacking_collapse_cert_2_2_d Z ω κ γ α V Eκ F := by
  have into := stacking_short_contains_original_measured_subsets_l Z ob levA levV
    src dst qMap above qMove qFixed
  have back x (xV : M.mem x V) (small : M.MemberSubset x κ) := oldSubsets x (initial x xV) small
  refine ⟨fun x => (domain x).trans ⟨fun ⟨xa, small⟩ => ⟨into x xa small, small⟩,
    fun ⟨xv, small⟩ => ⟨back x xv small, small⟩⟩, ?_⟩
  obtain_dep ⟨bound, regular, closed, power, κγ, critical, χ, H₀, H₁, c₀, c₁, r, s, j,
    next, target, tr, mark, edge, fixed, left, right, map, closure, measured, rows⟩ := cert
  refine ⟨bound, regular, closed, power, κγ, critical, χ, H₀, H₁, c₀, c₁, r, s, j, next, target,
    tr, mark, edge, fixed, left, right, map, closure, fun x xv small => measured x (back x xv small) small, ?_⟩
  intro x z
  refine (rows x z).trans ⟨?_, ?_⟩
  · rintro ⟨xa, small, witness⟩
    exact ⟨into x xa small, small, witness⟩
  · rintro ⟨xv, small, witness⟩
    exact ⟨back x xv small, small, witness⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
