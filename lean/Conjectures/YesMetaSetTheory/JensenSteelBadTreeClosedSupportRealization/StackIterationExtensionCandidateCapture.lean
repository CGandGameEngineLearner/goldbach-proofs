import Conjectures.YesMetaSetTheory.JensenSteelStackInComparisonLast.StackComparisonLast
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.StackIterationExtensionRepresentatives

/-! # 并栈候选对有限代表数据的覆盖

从实际候选并集的成员读法出发，把有限多件源数据收进同一个原候选。
严格较高的候选包含较低候选，因此两候选有共同上界；对有限列表归纳即得
单候选覆盖。随后保留代表函数的有限支撑，并把该支撑交给已有的实际限制
超幂构造。末模型读法版本同时把候选送回比较末模型的实际被动序列。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- 实际并栈的有限列表被某一个原候选完整包含。 -/
theoremₛ js_stack_candidate_finite_cover_l
    {C U : M.Domain}
    (seed : ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A)
    (members : ∀ x, M.mem x U ↔ ∃ r X η P A,
      M.mem r C ∧ Rd_quad_d r X η P A ∧ M.mem x X)
    (layers : ∀ {r X η P A : M.Domain}, M.mem r C → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (comparable : ∀ {r s X η P A Y ζ Q B : M.Domain}, M.mem r C → M.mem s C →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (xs : List M.Domain) (inside : ∀ x, x ∈ xs → M.mem x U) :
    ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A ∧
      ∀ x, x ∈ xs → M.mem x X := by
  revert inside
  induction xs with
  | nil =>
      intro _inside
      obtain_dep ⟨r, X, η, P, A, hr, cr⟩ := seed
      refine ⟨r, X, η, P, A, hr, cr, ?_⟩
      intro x hx
      simp at hx
  | cons x xs ih =>
      intro inside
      have hxU : M.mem x U := inside x (by simp)
      obtain_dep ⟨r, X, η, P, A, hr, cr, hxX⟩ := (members x).mp hxU
      have tailInside : ∀ y, y ∈ xs → M.mem y U := by
        intro y hy
        exact inside y (by simp [hy])
      obtain_dep ⟨s, Y, ζ, Q, B, hs, cs, tail⟩ := ih tailInside
      have join (W : M.Domain) (hXW : M.MemberSubset X W) (hYW : M.MemberSubset Y W) :
          ∀ y, y ∈ x :: xs → M.mem y W := by
        intro y hy
        rcases List.mem_cons.mp hy with same | rest
        · exact same.symm ▸ hXW x hxX
        · exact hYW y (tail y rest)
      rcases comparable hr hs cr cs with same | ⟨xy, _, _, _⟩ | ⟨yx, _, _, _⟩
      · exact ⟨s, Y, ζ, Q, B, hs, cs, join Y (same.1 ▸ fun _ h => h) (fun _ h => h)⟩
      · obtain_dep ⟨b, _ob, lev⟩ := (layers hs cs).1
        exact ⟨s, Y, ζ, Q, B, hs, cs, join Y (ja_value_trans_l (ZF.models_kpi_l Z) lev X xy) (fun _ h => h)⟩
      · obtain_dep ⟨b, _ob, lev⟩ := (layers hr cr).1
        exact ⟨r, X, η, P, A, hr, cr, join X (fun _ h => h) (ja_value_trans_l (ZF.models_kpi_l Z) lev Y yx)⟩

/-- 有限源数据所在的候选同时在比较末模型的真实被动序列中读出。 -/
theoremₛ js_stack_candidate_finite_cover_last_l
    {ω Ω len T Q J lastCode lastRel N θ G B C U : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω len T Q J)
    (lastRow : Rd_entry_d Ω lastCode Q) (lastTag : KPair_d M lastCode N lastRel)
    (seed : ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A)
    (members : ∀ x, M.mem x U ↔ ∃ r X η P A,
      M.mem r C ∧ Rd_quad_d r X η P A ∧ M.mem x X)
    (layers : ∀ {r X η P A : M.Domain}, M.mem r C → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (comparable : ∀ {r s X η P A Y ζ Q B : M.Domain}, M.mem r C → M.mem s C →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (reflected : ∀ {r X η P A : M.Domain}, M.mem r C → Rd_quad_d r X η P A →
      Js_stack_candidate_reflection_d Z ω Ω Q θ G B X η P A)
    (xs : List M.Domain) (inside : ∀ x, x ∈ xs → M.mem x U) :
    ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A ∧
      (∀ x, x ∈ xs → M.mem x X) ∧ M.TransitiveSet X ∧
      ((X = N ∧ η = θ ∧ P = G ∧ A = B) ∨
        (M.mem X N ∧ M.mem η θ ∧ Je_seq_passive_cut_d G η P ∧
          Js_stack_top_rows_d G η A)) := by
  obtain_dep ⟨r, X, η, P, A, hr, cr, cover⟩ :=
    js_stack_candidate_finite_cover_l Z seed members layers comparable xs inside
  obtain_dep ⟨a, _oa, lev⟩ := (layers hr cr).1
  refine ⟨r, X, η, P, A, hr, cr, cover, ja_value_trans_l (ZF.models_kpi_l Z) lev, ?_⟩
  exact js_stack_candidate_in_comparison_last_l Z hw diagram lastRow lastTag (reflected hr cr)

/-- 候选包含代表函数时，也包含该函数的实际有限支撑。 -/
theoremₛ js_stack_candidate_support_subset_l
    {L B X a : M.Domain}
    (trX : M.TransitiveSet X)
    (read : ∀ b, M.mem b B ↔ M.mem b L ∧ ∃ i, Rd_entry_d i b a)
    (haX : M.mem a X) : M.MemberSubset B X := by
  intro b hb
  obtain_dep ⟨_hbL, i, ib⟩ := (read b).mp hb
  exact (rd_entry_transitive_l trX haX ib).2

/-- 有限代表数据落入同一候选，且实际支撑限制算子在该候选之外保持原支撑。 -/
theoremₛ js_stack_candidate_support_factor_l
    {ω Ω alphabet L X R F J O U A p T V q c C W Cstack B n a D f E : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω alphabet X R)
    (family : Em_source_d ω Ω L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω L X R F J O U A p T V)
    (limit : Di_limit_d A p T V q C W) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W)
    (oldRep : Ep_repr_d q a f E)
    (hn : M.mem n ω) (ha : Fn0_d n L a) (space : Ep_space_d Ω n D)
    (hfX : M.mem f X) (hf : Fn0_d D X f)
    (supportRead : ∀ b, M.mem b B ↔ M.mem b L ∧ ∃ i, Rd_entry_d i b a)
    (seed : ∃ r Xc η P A, M.mem r Cstack ∧ Rd_quad_d r Xc η P A)
    (members : ∀ x, M.mem x X ↔ ∃ r Xc η P A,
      M.mem r Cstack ∧ Rd_quad_d r Xc η P A ∧ M.mem x Xc)
    (layers : ∀ {r Xc η P A : M.Domain}, M.mem r Cstack →
      Rd_quad_d r Xc η P A → Ra_level_d P Xc ∧ Ra_height_d η Xc)
    (comparable : ∀ {r s Xc η P A Y ζ Q B' : M.Domain},
      M.mem r Cstack → M.mem s Cstack →
      Rd_quad_d r Xc η P A → Rd_quad_d s Y ζ Q B' →
      Js_stack_sequence_comparison_d Xc η P A Y ζ Q B')
    (dataInside : ∀ x, x ∈ [n, a, D, f] → M.mem x X) :
    ∃ r Xc η P A, M.mem r Cstack ∧ Rd_quad_d r Xc η P A ∧
      (∀ x, x ∈ [n, a, D, f] → M.mem x Xc) ∧ M.MemberSubset B Xc ∧
      M.TransitiveSet Xc ∧ M.mem a J ∧ M.mem n ω ∧ Fn0_d n L a ∧
      Ep_space_d Ω n D ∧ M.mem f X ∧ Fn0_d D X f ∧
      ∃ H G J₀ O₀ U₀ A₀ p₀ T₀ V₀ q₀ c₀ C₀ W₀ g,
        Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F H ∧
        Em_source_d ω Ω B X G ∧
        Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω Ω B X R G J₀ O₀ U₀ A₀ p₀ T₀ V₀ ∧
        Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀ ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c₀ C₀ W₀ ∧
        Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω O₀ A₀ p₀ T₀ V₀ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ c C₀ C g ∧
        ∀ a' f' E₀ E', Ep_repr_d q₀ a' f' E₀ →
          (Rd_entry_d E₀ E' g ↔ Ep_repr_d q a' f' E') := by
  have haJ : M.mem a J := oldRep.index_l Z full limit
  obtain_dep ⟨r, Xc, η, P, A, hr, cr, cover⟩ :=
    js_stack_candidate_finite_cover_l Z seed members layers comparable
      [n, a, D, f] dataInside
  obtain_dep ⟨i, _oi, lev⟩ := (layers hr cr).1
  have trXc : M.TransitiveSet Xc := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have haXc : M.mem a Xc := cover a (by simp)
  have supportInside : M.MemberSubset B Xc :=
    js_stack_candidate_support_subset_l trXc supportRead haXc
  have below : M.MemberSubset B L := fun b hb => ((supportRead b).mp hb).1
  obtain_dep ⟨H, G, J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, g,
    supports, restricted, family₀, small, limit₀, model₀, elem₀, hg, reps⟩ :=
    ep_support_factor_l Z source family coherent below full limit model
  refine ⟨r, Xc, η, P, A, hr, cr, cover, supportInside, trXc, haJ,
    hn, ha, space, hfX, hf,
    H, G, J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, g,
    supports, restricted, family₀, small, limit₀, model₀, elem₀, hg, reps⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
