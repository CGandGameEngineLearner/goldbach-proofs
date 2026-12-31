import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.StackCandidateCollapsedPassiveRows
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Bounded

/-! # 坍塌因子的低层实际图与被动标签读回

固定低层的每个对象经常值代表进入实际像，并由同一个 `σ` 取得原像。低层
成员关系与真实比较关系 `W` 一致，故可把实际像图 `S` 拉回到这些原像上。
下面的被动标签读回只使用这个受限图；它不声称整个坍塌域上的有界真值反射，
也不假设因子像传递或低层逐点固定。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Js_stack_candidate_low_index_bounds_d /
    js_stack_candidate_low_index0_m (p η) in M
    satisfies js_stack_candidate_low_index0_read_l :=
  ⟪∃ i ∈ η, ∃ s ∈ p, ∃ q ∈ s, kpair0_sat_l(p, i, q) ∧ ri_valid_sat_l(q)⟫

theoremₛ js_stack_candidate_low_index_bounds_iff_l {p η : M.Domain} :
    Js_stack_candidate_low_index_bounds_d p η ↔ Je_seq_index_below_d p η := by
  simp only [Js_stack_candidate_low_index_bounds_d, Je_seq_index_below_d, Ri_valid_d]
  constructor
  · rintro ⟨i, hi, _, _, q, _, hp, x, y, hq⟩
    exact ⟨i, hi, x, y, q, hq, hp⟩
  · rintro ⟨i, hi, x, y, q, hq, hp⟩
    obtain_dep ⟨s, hs, hqs⟩ := (kpair_union_l M hp q).mpr (Or.inr rfl)
    exact ⟨i, hi, s, hs, q, hqs, hp, x, y, hq⟩

/-- 固定低层在实际坍塌原像上的拉回图。`Rlow` 的边由两端的 `σ` 边和
    低层像标签之间的实际图 `S` 边共同给出。 -/
def Js_stack_candidate_low_graph_d (N Y S σ Rlow : M.Domain) : Prop :=
  ∃ YN, M.MemberSubset YN Y ∧
    (∀ y, M.mem y YN ↔ ∃ x, M.mem x N ∧ Rd_entry_d y x σ) ∧
    (∀ x, M.mem x N → ∃ y, M.mem y YN ∧ Rd_entry_d y x σ) ∧
    (∀ x' y', Rd_entry_d x' y' Rlow ↔ M.mem x' YN ∧ M.mem y' YN ∧
      ∃ x y, M.mem x N ∧ M.mem y N ∧
        Rd_entry_d x' x σ ∧ Rd_entry_d y' y σ ∧ Rd_entry_d x y S) ∧
    (∀ x y x' y', M.mem x N → M.mem y N →
      Rd_entry_d x' x σ → Rd_entry_d y' y σ →
      (M.mem x y ↔ Rd_entry_d x' y' Rlow))

include Z in
theoremₛ js_stack_candidate_low_graph_l
    {ω κ K L X R F J O Usys A p T V q b C W i m a D Xc U P idx code
      CC TC g Img S Y h inv σ α heights N : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X F)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (constants : Ep_constants_d X q i)
    (oidx : M.IsOrdinal idx) (level : Ja_value_d P idx Xc)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) code X R) (inside : M.MemberSubset Xc X) (hD : M.mem D Xc)
    (witness : Js_stack_candidate_membership_witness_d Z (q := q) (b := b) (C := C)
      (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R) (CC := CC) (TC := TC) (g := g))
    (collapse : Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC)
      (W := W) (g := g) (Img := Img) (S := S) (Y := Y) (h := h) (inv := inv)
      (σ := σ) (α := α) (F := heights))
    (haJ : M.mem a J) (ha : Fn0_d m L a) (space : Ep_space_d κ m D)
    (hNmem : M.mem N Xc) (hfixN : Rd_entry_d N N i)
    (hfix : ∀ x, M.mem x N → Rd_entry_d x x i) :
    ∃ Rlow, Js_stack_candidate_low_graph_d N Y S σ Rlow := by
  have collapseData := collapse
  obtain_dep ⟨_image, _inj, _wfCC, _wfImg, _rank, _iso, _canonical, _invBij,
    _inverse, σFn, _σRead, _sigma_image, _sigma_onto, image_target, _sigma_compare⟩ := collapseData
  obtainₛ YN, read := ⟪y ∈ Y | ∃ x ∈ N, Rd_entry_d(y, x, σ)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have intoY : M.MemberSubset YN Y := fun y hy => ((read y).mp hy).1
  have inverse (y : M.Domain) :
      M.mem y YN ↔ ∃ x, M.mem x N ∧ Rd_entry_d y x σ := by
    constructor
    · intro hy
      exact ((read y).mp hy).2
    · rintro ⟨x, hx, hyx⟩
      exact (read y).mpr ⟨(σFn.bound_l hyx).1, x, hx, hyx⟩
  obtainₛ Rlow, _relation, edge := ⟪x', y' ∈ Y |
    ∃ x ∈ N, ∃ y ∈ N, Rd_entry_d(x', x, σ) ∧
      Rd_entry_d(y', y, σ) ∧ Rd_entry_d(x, y, S)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have edgeRead (x' y' : M.Domain) :
      Rd_entry_d x' y' Rlow ↔ M.mem x' Y ∧ M.mem y' Y ∧
        ∃ x y, M.mem x N ∧ M.mem y N ∧
          Rd_entry_d x' x σ ∧ Rd_entry_d y' y σ ∧ Rd_entry_d x y S := by
    constructor
    · intro h
      obtain_dep ⟨hx', hy', x, hx, y, hy, hxσ, hyσ, hS⟩ := (edge x' y').mp h
      exact ⟨hx', hy', x, y, hx, hy, hxσ, hyσ, hS⟩
    · rintro ⟨hx', hy', x, y, hx, hy, hxσ, hyσ, hS⟩
      exact (edge x' y').mpr ⟨hx', hy', x, hx, y, hy, hxσ, hyσ, hS⟩
  have edgeLow (x' y' : M.Domain) :
      Rd_entry_d x' y' Rlow ↔ M.mem x' YN ∧ M.mem y' YN ∧
        ∃ x y, M.mem x N ∧ M.mem y N ∧
          Rd_entry_d x' x σ ∧ Rd_entry_d y' y σ ∧ Rd_entry_d x y S := by
    constructor
    · intro h
      obtain_dep ⟨hx'Y, hy'Y, x, y, hx, hy, hx', hy', hS⟩ := (edgeRead x' y').mp h
      exact ⟨(inverse x').mpr ⟨x, hx, hx'⟩, (inverse y').mpr ⟨y, hy, hy'⟩,
        x, y, hx, hy, hx', hy', hS⟩
    · rintro ⟨hx'YN, hy'YN, x, y, hx, hy, hx', hy', hS⟩
      exact (edgeRead x' y').mpr ⟨intoY x' hx'YN, intoY y' hy'YN,
        x, y, hx, hy, hx', hy', hS⟩
  obtain_dep ⟨_hNImg, _yN, hrange⟩ :=
    js_stack_candidate_fixed_lower_layer_range_l Z source family full limit constants
      oidx level inside hD witness collapse haJ ha space hNmem hfixN hfix
  have onto (x : M.Domain) (hx : M.mem x N) :
      ∃ y, M.mem y YN ∧ Rd_entry_d y x σ := by
    obtain_dep ⟨_hxImg, y, hy, yx⟩ := hrange x hx
    exact ⟨y, (inverse y).mpr ⟨x, hx, yx⟩, yx⟩
  have compare (x y x' y' : M.Domain) (hx : M.mem x N) (hy : M.mem y N)
      (hx' : Rd_entry_d x' x σ) (hy' : Rd_entry_d y' y σ) :
      M.mem x y ↔ Rd_entry_d x' y' Rlow := by
    have hxImg := (hrange x hx).1
    have hyImg := (hrange y hy).1
    have trXc : M.TransitiveSet Xc := ja_value_trans_l (ZF.models_kpi_l Z) level
    have low := js_stack_candidate_low_factor_mem_l Z source family full limit constants
      oidx level sourceCode inside hD witness haJ ha space
        (trXc N hNmem x hx) (trXc N hNmem y hy) (hfix x hx) (hfix y hy)
    have image : Rd_entry_d x y S ↔ Rd_entry_d x y W := by
      constructor
      · intro hS
        exact ((image_target x y).mp hS).2.2
      · intro hW
        exact (image_target x y).mpr ⟨hxImg, hyImg, hW⟩
    have pulled : Rd_entry_d x' y' Rlow ↔ Rd_entry_d x y S := by
      constructor
      · intro hR
        obtain_dep ⟨_, _, x₀, y₀, _, _, hx'₀, hy'₀, hS⟩ := (edgeLow x' y').mp hR
        have hxeq : x₀ = x := (fn0_function_l (ZF.modelsKP Z) σFn).1.2 x' x₀ x hx'₀ hx'
        have hyeq : y₀ = y := (fn0_function_l (ZF.modelsKP Z) σFn).1.2 y' y₀ y hy'₀ hy'
        subst x₀
        subst y₀
        exact hS
      · intro hS
        exact (edgeLow x' y').mpr
          ⟨(inverse x').mpr ⟨x, hx, hx'⟩, (inverse y').mpr ⟨y, hy, hy'⟩,
            x, y, hx, hy, hx', hy', hS⟩
    exact low.trans (image.symm.trans pulled.symm)
  exact ⟨Rlow, YN, intoY, inverse, onto, edgeLow, compare⟩

/-- 被动行在实际拉回图中的标签：两个原像、实际图边和有界索引公式。 -/
def Js_stack_candidate_low_passive_label_d (N Y σ Rlow F η p : M.Domain) : Prop :=
  M.mem p N ∧
    ∃ yP yF, M.mem yP Y ∧ M.mem yF Y ∧
      Rd_entry_d yP p σ ∧ Rd_entry_d yF F σ ∧
      Rd_entry_d yP yF Rlow ∧ Js_stack_candidate_low_index_bounds_d p η

theoremₛ js_stack_candidate_low_passive_label_iff_l
    {N Y S σ Rlow F η p : M.Domain}
    (graph : Js_stack_candidate_low_graph_d N Y S σ Rlow)
    (hF : M.mem F N) (hp : M.mem p N) :
    Js_stack_candidate_low_passive_label_d N Y σ Rlow F η p ↔
      M.mem p F ∧ Js_stack_candidate_low_index_bounds_d p η := by
  obtain_dep ⟨YN, intoY, _inverse, onto, _edge, compare⟩ := graph
  constructor
  · rintro ⟨_hp, yP, yF, _hyP, _hyF, yPp, yFF, hR, bound⟩
    exact ⟨(compare p F yP yF hp hF yPp yFF).mpr hR, bound⟩
  · rintro ⟨hpF, bound⟩
    obtain_dep ⟨yP, _hyP, yPp⟩ := onto p hp
    obtain_dep ⟨yF, _hyF, yFF⟩ := onto F hF
    exact ⟨hp, yP, yF, intoY yP _hyP, intoY yF _hyF, yPp, yFF,
      (compare p F yP yF hp hF yPp yFF).mp hpF, bound⟩

/-- 有界索引公式的所有顶层见证都留在真实传递低层中。这里只证明受限公式
    的见证闭包，不把该结论扩展为整个坍塌域上的真值反射。 -/
theoremₛ js_stack_candidate_low_index_bounds_witness_l
    {N p η : M.Domain} (trN : M.TransitiveSet N)
    (hη : M.mem η N) (hp : M.mem p N)
    (bound : Js_stack_candidate_low_index_bounds_d p η) :
    ∃ i s q, M.mem i N ∧ M.mem s N ∧ M.mem q N ∧
      M.mem i η ∧ M.mem s p ∧ M.mem q s ∧
      KPair_d M p i q ∧ Ri_valid_d q := by
  obtain_dep ⟨i, hi, s, hs, q, hq, hpair, hvalid⟩ := bound
  exact ⟨i, s, q, trN η hη i hi, trN p hp s hs, trN s (trN p hp s hs) q hq,
    hi, hs, hq, hpair, hvalid⟩

/-- 消费实际拉回图的行标签读回，恢复固定 `P` 的被动截取合取；同时明确
    保留 `P` 是低层子集这一合取。 -/
theoremₛ js_stack_candidate_low_passive_cut_of_graph_l
    {N Y S σ Rlow F η P : M.Domain}
    (graph : Js_stack_candidate_low_graph_d N Y S σ Rlow)
    (hF : M.mem F N) (rows : M.MemberSubset F N)
    (read : ∀ p, M.mem p P ↔
      Js_stack_candidate_low_passive_label_d N Y σ Rlow F η p) :
    Je_seq_passive_cut_d F η P ∧ M.MemberSubset P N := by
  have cut : Je_seq_passive_cut_d F η P := by
    intro p
    constructor
    · intro hp
      have hlabel := (read p).mp hp
      have hlow := (js_stack_candidate_low_passive_label_iff_l graph hF hlabel.1).mp hlabel
      exact ⟨hlow.1, js_stack_candidate_low_index_bounds_iff_l.mp hlow.2⟩
    · rintro ⟨hpF, hbelow⟩
      exact (read p).mpr ((js_stack_candidate_low_passive_label_iff_l graph hF (rows p hpF)).mpr
        ⟨hpF, js_stack_candidate_low_index_bounds_iff_l.mpr hbelow⟩)
  exact ⟨cut, fun p hp => rows p ((cut p).mp hp).1⟩

include Z in
/-- 从同一个拉回图实际分离出被动行集。输出同时记录被动截取、低层子集、
    每个行标签的图读回，以及有界公式见证的低层闭包。 -/
theoremₛ js_stack_candidate_low_passive_cut_graph_exists_l
    {N Y S σ Rlow F η : M.Domain}
    (graph : Js_stack_candidate_low_graph_d N Y S σ Rlow)
    (hF : M.mem F N) (hη : M.mem η N) (trN : M.TransitiveSet N) :
    ∃ P, Je_seq_passive_cut_d F η P ∧ M.MemberSubset P N ∧
      (∀ p, M.mem p P ↔
        Js_stack_candidate_low_passive_label_d N Y σ Rlow F η p) ∧
      (∀ p, M.mem p P → ∃ i s q,
        M.mem i N ∧ M.mem s N ∧ M.mem q N ∧
        M.mem i η ∧ M.mem s p ∧ M.mem q s ∧
        KPair_d M p i q ∧ Ri_valid_d q) := by
  have rows : M.MemberSubset F N := fun p hp => trN F hF p hp
  obtainₛ P, read := ⟪p ∈ F | Js_stack_candidate_low_index_bounds_d(p, η)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have labels (p : M.Domain) :
      M.mem p P ↔ Js_stack_candidate_low_passive_label_d N Y σ Rlow F η p := by
    constructor
    · intro hp
      exact (js_stack_candidate_low_passive_label_iff_l graph hF (rows p ((read p).mp hp).1)).mpr
        ((read p).mp hp)
    · intro hlabel
      have hlow := (js_stack_candidate_low_passive_label_iff_l graph hF hlabel.1).mp hlabel
      exact (read p).mpr hlow
  obtain_dep ⟨cut, sub⟩ := js_stack_candidate_low_passive_cut_of_graph_l graph hF rows labels
  refine ⟨P, cut, sub, labels, ?_⟩
  intro p hp
  exact js_stack_candidate_low_index_bounds_witness_l trN hη (sub p hp)
    (js_stack_candidate_low_index_bounds_iff_l.mpr ((cut p).mp hp).2)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
