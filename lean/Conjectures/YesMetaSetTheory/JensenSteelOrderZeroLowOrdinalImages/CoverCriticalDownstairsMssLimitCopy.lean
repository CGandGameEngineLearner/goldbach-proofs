import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxCleanBranchSystem
import Conjectures.YesMetaSetTheory.JensenSteelCoverWitnessPrefixUnionAndLimit.PhalanxCoverPrefixUnion
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.PhalanxLimitTableMerge
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.ComparisonSupport_SpecialPhalanxCopyLimitCone
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimitFactor
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimitProjection
import YesMetaZFC.Model.SetTheory.Relations.Collapse

/-! # MSS 3.16 的原枝极限复制

MSS 的两个迭代树有各自的阶段编号。以下用已登记的阶段对应读取上方原入腿，
沿下方原稀疏枝构造直极限。 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- `Idx` 将下方旧阶段送到上方原阶段。`F` 按下方阶段存放已登记的复制图。
    交换律只涉及这批旧阶段之间的两侧原箭头。 -/
structure Js_cover_mss_stage_copies_d (ω B Q G Q' G' Idx F : M.Domain) : Prop where
  indices : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Idx
  indexDomain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B Idx
  copies : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F
  copyDomain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B F
  typed : ∀ i i' p c X R d Y S,
    Rd_entry_d i i' Idx → Rd_entry_d i p F → Rd_entry_d i c Q → Rd_entry_d i' d Q' →
    Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R → Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S → Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y p
  square : ∀ i i' j j' f,
    Rd_entry_d i i' Idx → Rd_entry_d j j' Idx → It_map_d G i j f →
    ∃ g, It_map_d G' i' j' g ∧ ∀ p q, Rd_entry_d i p F → Rd_entry_d j q F →
      ∀ x x' y y', Rd_entry_d x x' p → Rd_entry_d x y f → Rd_entry_d y y' q → Rd_entry_d x' y' g

private theoremₛ js_mss_original_map_clear_l
    {ω a h i j r f : M.Domain} {v : Fin 11 → M.Domain}
    (rows : Js_cover_tree_row_d Z ω a h v) (leg : It_map_d (v 3) i j f)
    (ir : Rd_entry_d i r (v 1)) (rj : Rd_entry_d r j (v 1)) (different : r ≠ i) :
    ¬ (M.mem r a ∨ r = a ∨ M.mem r (v 9)) := by
  rintro (root | root | drop)
  · exact different (rows.tree.map_root i j f r leg (Or.inl root) ir rj).symm
  · exact different (rows.tree.map_root i j f r leg (Or.inr root) ir rj).symm
  · exact different (rows.tree.map_drop i j f r leg drop ir rj)

/-- 把 R125 的原早根超幂方块与已登记的旧方块复合，生产进到该后继的方块。
    `i` 与 `i'`、`β` 与 `β'` 分别是两树的实际旧阶段和施加前驱。 -/
theoremₛ js_cover_downstairs_mss_successor_square_l
    {ω a a' h h' Scope Idx F i i' β β' s s' u π j j' k f
      c X R c' X' R' d Y S d' Y' : M.Domain} {v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a h v) (upper : Js_cover_tree_row_d Z ω a' h' w)
    (copy : Js_cover_mss_stage_copies_d Z ω Scope (v 2) (v 3) (w 2) (w 3) Idx F)
    (oldIndex : Rd_entry_d i i' Idx) (predIndex : Rd_entry_d β β' Idx)
    (oldCopy : Rd_entry_d i u F) (rootCopy : Rd_entry_d β π F)
    (before : M.mem i s) (pred : It_pred_d (v 1) β s)
    (leg : It_map_d (v 3) i s f) (left : It_map_d (v 3) β s j)
    (right : It_map_d (w 3) β' s' j')
    (leftRoot : Rd_entry_d β c (v 2)) (rightRoot : Rd_entry_d β' c' (w 2))
    (leftTip : Rd_entry_d s d (v 2))
    (rootModel : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (rootModel' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c' X' R')
    (tipModel : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (leftArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j) (rightArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c' d' X' Y' j')
    (tipCopy : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' k)
    (native : ∀ x x' z z', Rd_entry_d x x' π → Rd_entry_d x z j →
      Rd_entry_d x' z' j' → Rd_entry_d z z' k) :
    ∃ g, It_map_d (w 3) i' s' g ∧ ∀ x x' y y', Rd_entry_d x x' u →
      Rd_entry_d x y f → Rd_entry_d y y' k → Rd_entry_d x' y' g := by
  have isTree := lower.tree.map_order i s f leg
  have bsTree := lower.tree.map_order β s j left
  have iβ := ((pred.2 i).mp isTree).resolve_left (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) s (eq ▸ before))
  obtain_dep ⟨t, lowerOld⟩ := lower.maps.available i β iβ (by
    intro r ir rb different
    exact js_mss_original_map_clear_l Z lower leg ir (lower.tree.order.trans r β s rb bsTree) different)
  obtain_dep ⟨t', upperOld, oldSquare⟩ := copy.square i i' β β' t oldIndex predIndex lowerOld
  have i'b' := upper.tree.map_order i' β' t' upperOld
  have b's' := upper.tree.map_order β' s' j' right
  have i's' := upper.tree.order.trans i' β' s' i'b' b's'
  obtain_dep ⟨g, upperLeg⟩ := upper.maps.available i' s' i's' (by
    intro r ir rs different blocked
    rcases upper.tree.order.chain r β' s' rs b's' with rb | br
    · exact js_mss_original_map_clear_l Z upper upperOld ir rb different blocked
    · by_cases same : r = β'
      · subst r
        have diag := upper.tree.order.refl β' (upper.tree.order.bound β' s' b's').1
        exact js_mss_original_map_clear_l Z upper upperOld ir diag different blocked
      · exact js_mss_original_map_clear_l Z upper right br rs same blocked)
  have hi := (lower.tree.order.bound i s isTree).1
  obtain_dep ⟨e, ie⟩ := (lower.tree.model_domain i).mp hi
  obtain_dep ⟨W, V, oldModel, _⟩ := lower.literal i e ie
  have oldMap := lower.maps.typed i β t e W V c X R lowerOld ie leftRoot oldModel.1 rootModel
  have lowerLeg := lower.maps.typed i s f e W V d Y S leg ie leftTip oldModel.1 tipModel
  have rootMap := copy.typed β β' π c X R c' X' R' predIndex rootCopy leftRoot rightRoot rootModel rootModel'
  refine ⟨g, upperLeg, ?_⟩
  intro x x' y y' xx' xy yy'
  obtain_dep ⟨z, hz, xz⟩ := oldMap.1.1.2.2 x (lowerLeg.1.1.input_mem_of_pairMember xy)
  obtain_dep ⟨z', hz', zz'⟩ := rootMap.1.1.2.2 z hz
  have x'z' := oldSquare u π oldCopy rootCopy x x' z z' xx' xz zz'
  obtain_dep ⟨y₀, _, zy₀⟩ := leftArrow.1.1.2.2 z hz
  obtain_dep ⟨y₀', _, z'y₀'⟩ := rightArrow.1.1.2.2 z' hz'
  have sameY := lowerLeg.1.1.1.2 x y₀ y (lower.maps.commute i β s t j f lowerOld left leg x z y₀ xz zy₀) xy
  have yImage := native z z' y y₀' zz' (sameY ▸ zy₀) z'y₀'
  have sameY' := tipCopy.1.1.1.2 y y₀' y' yImage yy'
  exact upper.maps.commute i' β' s' t' j' g upperOld right upperLeg x' z' y' x'z' (sameY' ▸ z'y₀')

private theoremₛ js_mss_add_stage_l
    {B B' s F p : M.Domain} (below : M.MemberSubset B s)
    (extend : ∀ i, M.mem i B' ↔ M.mem i B ∨ i = s)
    (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F) (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B F) :
    ∃ F', M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F' ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B' F' ∧
      ∀ i q, Rd_entry_d i q F' ↔ Rd_entry_d i q F ∨ i = s ∧ q = p := by
  have fresh q (sq : Rd_entry_d s q F) : False :=
    KP.mem_irrefl_d (ZF.modelsKP Z) s (below s ((domain s).mpr ⟨q, sq⟩))
  obtain_dep ⟨F', ff, readF⟩ := it_move_push_l (ZF.modelsKP Z) function fresh (p := p)
  refine ⟨F', ff, ?_, readF⟩
  intro i
  constructor
  · intro hi
    rcases (extend i).mp hi with old | eq
    · obtain_dep ⟨q, iq⟩ := (domain i).mp old
      exact ⟨q, (readF i q).mpr (Or.inl iq)⟩
    · exact ⟨p, (readF i p).mpr (Or.inr ⟨eq, rfl⟩)⟩
  · rintro ⟨q, iq⟩
    rcases (readF i q).mp iq with old | ⟨eq, _⟩
    · exact (extend i).mpr (Or.inl ((domain i).mpr ⟨q, old⟩))
    · exact (extend i).mpr (Or.inr eq)

private theoremₛ js_mss_diagonal_value_l
    {ω a h i c X R f x y : M.Domain} {v : Fin 11 → M.Domain}
    (rows : Js_cover_tree_row_d Z ω a h v) (ic : Rd_entry_d i c (v 2)) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (edge : It_map_d (v 3) i i f) (xy : Rd_entry_d x y f) : x = y := by
  have map := rows.maps.typed i i f c X R c X R edge ic ic model model
  obtain_dep ⟨z, _, yz⟩ := map.1.1.2.2 y (map.1.1.output_mem_of_pairMember xy)
  have xz := rows.maps.commute i i i f f f edge edge edge x y z xy yz
  have same := map.1.1.1.2 x z y xz xy
  exact map.1.2 x y y xy (same ▸ yz)

/-- 将 R125 返回的实际后继复制图登记到两树已有的阶段表。
    新表给出进到下方新结点的所有旧原腿的方块，并可直接用于极限复制。 -/
theoremₛ js_cover_downstairs_mss_append_successor_l
    {ω a a' h h' Scope Scope' Idx F β β' s s' π j j' k
      c X R c' X' R' d Y S d' Y' S' : M.Domain} {v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a h v) (upper : Js_cover_tree_row_d Z ω a' h' w)
    (copy : Js_cover_mss_stage_copies_d Z ω Scope (v 2) (v 3) (w 2) (w 3) Idx F)
    (below : M.MemberSubset Scope s) (extend : ∀ i, M.mem i Scope' ↔ M.mem i Scope ∨ i = s)
    (predIndex : Rd_entry_d β β' Idx) (rootCopy : Rd_entry_d β π F)
    (pred : It_pred_d (v 1) β s) (left : It_map_d (v 3) β s j) (right : It_map_d (w 3) β' s' j')
    (leftRoot : Rd_entry_d β c (v 2)) (rightRoot : Rd_entry_d β' c' (w 2))
    (leftTip : Rd_entry_d s d (v 2)) (rightTip : Rd_entry_d s' d' (w 2))
    (rootModel : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (rootModel' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c' X' R')
    (tipModel : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (tipModel' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (leftArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j) (rightArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c' d' X' Y' j')
    (tipCopy : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' k)
    (native : ∀ x x' z z', Rd_entry_d x x' π → Rd_entry_d x z j →
      Rd_entry_d x' z' j' → Rd_entry_d z z' k) :
    ∃ Idx' F', Js_cover_mss_stage_copies_d Z ω Scope' (v 2) (v 3) (w 2) (w 3) Idx' F' ∧
      (∀ i t, Rd_entry_d i t Idx' ↔ Rd_entry_d i t Idx ∨ i = s ∧ t = s') ∧
      ∀ i p, Rd_entry_d i p F' ↔ Rd_entry_d i p F ∨ i = s ∧ p = k := by
  obtain_dep ⟨Idx', ii, iDomain, readI⟩ := js_mss_add_stage_l Z below extend copy.indices copy.indexDomain (p := s')
  obtain_dep ⟨F', ff, fDomain, readF⟩ := js_mss_add_stage_l Z below extend copy.copies copy.copyDomain (p := k)
  have tipEntry := (readF s k).mpr (Or.inr ⟨rfl, rfl⟩)
  have no : ¬ M.mem s s := KP.mem_irrefl_d (ZF.modelsKP Z) s
  have hs := (lower.tree.model_domain s).mpr ⟨d, leftTip⟩
  have oldValue {i p E E' t : M.Domain} (hi : M.mem i Scope)
      (read : Rd_entry_d i p E' ↔ Rd_entry_d i p E ∨ i = s ∧ p = t)
      (entry : Rd_entry_d i p E') : Rd_entry_d i p E :=
    (read.mp entry).resolve_right (fun eq => no (eq.1 ▸ below i hi))
  refine ⟨Idx', F', ⟨ii, iDomain, ff, fDomain, ?_, ?_⟩, readI, readF⟩
  · intro i i' p c₀ X₀ R₀ d₀ Y₀ S₀ ii' ip ic₀ id₀ mc₀ md₀
    rcases (readI i i').mp ii' with old | ⟨eq, eq'⟩
    · have hi := (copy.indexDomain i).mpr ⟨i', old⟩
      exact copy.typed i i' p c₀ X₀ R₀ d₀ Y₀ S₀ old (oldValue hi (readF i p) ip) ic₀ id₀ mc₀ md₀
    · subst i i'
      have sameP := ff.2 s p k ip tipEntry
      have sameC := lower.tree.models.2 s c₀ d ic₀ leftTip
      have sameD := upper.tree.models.2 s' d₀ d' id₀ rightTip
      subst p c₀ d₀
      rw [(smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mc₀ tipModel).1, (smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) md₀ tipModel').1]
      exact tipCopy
  · intro m m' n n' f mm' nn' edge
    rcases (readI n n').mp nn' with oldN | ⟨sameN, sameN'⟩
    · have hn := (copy.indexDomain n).mpr ⟨n', oldN⟩
      have nBefore := below n hn
      have mBefore : M.mem m s :=
        (lower.tree.order.forward m n (lower.tree.map_order m n f edge)).elim
          (fun eq => eq.symm ▸ nBefore) ((lower.tree.order.ordinal.mem hs).transitive n nBefore m)
      have oldM := ((readI m m').mp mm').resolve_right (fun eq => no (eq.1 ▸ mBefore))
      have hm := (copy.indexDomain m).mpr ⟨m', oldM⟩
      obtain_dep ⟨g, hg, square⟩ := copy.square m m' n n' f oldM oldN edge
      exact ⟨g, hg, fun p q mp nq => square p q (oldValue hm (readF m p) mp) (oldValue hn (readF n q) nq)⟩
    · subst n n'
      rcases (readI m m').mp mm' with oldM | ⟨sameM, sameM'⟩
      · have hm := (copy.indexDomain m).mpr ⟨m', oldM⟩
        obtain_dep ⟨p, mp⟩ := (copy.copyDomain m).mp hm
        obtain_dep ⟨g, hg, square⟩ := js_cover_downstairs_mss_successor_square_l Z lower upper copy
          oldM predIndex mp rootCopy (below m hm) pred edge left right leftRoot rightRoot leftTip
          rootModel rootModel' tipModel leftArrow rightArrow tipCopy native
        refine ⟨g, hg, ?_⟩
        intro p₀ q mp₀ sq x x' y y' xx' xy yy'
        have pEq := ff.2 m p₀ p mp₀ ((readF m p).mpr (Or.inl mp))
        have qEq := ff.2 s q k sq tipEntry
        subst p₀ q
        exact square x x' y y' xx' xy yy'
      · subst m m'
        have hs' := (upper.tree.model_domain s').mpr ⟨d', rightTip⟩
        obtain_dep ⟨g, hg⟩ := upper.maps.available s' s' (upper.tree.order.refl s' hs') (by
          intro r sr rs different _
          rcases upper.tree.order.forward r s' rs with eq | before
          · exact different eq
          · have after := (upper.tree.order.forward s' r sr).resolve_left (fun eq => different eq.symm)
            exact KP.mem_irrefl_d (ZF.modelsKP Z) s' ((upper.tree.order.ordinal.mem hs').transitive r before s' after))
        have diag := upper.maps.typed s' s' g d' Y' S' d' Y' S' hg rightTip rightTip tipModel' tipModel'
        refine ⟨g, hg, ?_⟩
        intro p q sp sq x x' y y' xx' xy yy'
        have pEq := ff.2 s p k sp tipEntry
        have qEq := ff.2 s q k sq tipEntry
        subst p q
        have same := js_mss_diagonal_value_l Z lower leftTip tipModel edge xy
        subst y
        have same' := tipCopy.1.1.1.2 x x' y' xx' yy'
        subst y'
        obtain_dep ⟨z, _, x'z⟩ := diag.1.1.2.2 x' (tipCopy.1.1.output_mem_of_pairMember xx')
        have fixed := js_mss_diagonal_value_l Z upper rightTip tipModel' hg x'z
        subst z
        exact x'z

private set_predicate Js_mss_incoming_comp_d / js_mss_incoming_comp_m (Idx F P i h) in M using Z.1 :=
  ⟪∃ j p q, rd_entry_sat_l(i, j, Idx) ∧ rd_entry_sat_l(i, p, F) ∧
    rd_entry_sat_l(j, q, P) ∧ it_comp_sat_l(p, q, h)⟫

private theoremₛ js_mss_reindexed_incoming_l
    {ω B B' Scope Q G Q' G' Idx F d Y S P : M.Domain}
    (copy : Js_cover_mss_stage_copies_d Z ω Scope Q G Q' G' Idx F)
    (inside : M.MemberSubset B Scope)
    (live : ∀ i j, M.mem i B → Rd_entry_d i j Idx → M.mem j B')
    (lowerRows : ∀ i, M.mem i B → ∃ c X R, Rd_entry_d i c Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (upperRows : ∀ j, M.mem j B' → ∃ c X R, Rd_entry_d j c Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (lowerMaps : ∀ i j f c X R e W V, It_map_d G i j f → Rd_entry_d i c Q → Rd_entry_d j e Q →
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R → Smdl_d (kp_pair_l (ZF.modelsKP Z)) e W V → Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X W f)
    (upper : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B' Q' G' d Y S P) :
    ∃ C, It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S C ∧
      ∀ i h, Rd_entry_d i h C ↔ M.mem i B ∧
        ∃ j p q, Rd_entry_d i j Idx ∧ Rd_entry_d i p F ∧ Rd_entry_d j q P ∧ It_comp_d p q h := by
  have stage i j c X R p q (hi : M.mem i B) (ic : Rd_entry_d i c Q)
      (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (ij : Rd_entry_d i j Idx)
      (ip : Rd_entry_d i p F) (jq : Rd_entry_d j q P) :
      ∃ e W V, Rd_entry_d j e Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) e W V ∧
        Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X W p ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e d W Y q := by
    obtain_dep ⟨e, W, V, he, model⟩ := upperRows j (live i j hi ij)
    exact ⟨e, W, V, he, model, copy.typed i j p c X R e W V ij ip ic he mx model,
      upper.elementary j q e W V jq he model⟩
  obtainₛ Ran, range, C, cf, read := ⟪i ∈ B ↦ h | Js_mss_incoming_comp_d(Idx, F, P, i, h)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨j, ij⟩ := (copy.indexDomain i).mp (inside i hi)
    obtain_dep ⟨p, ip⟩ := (copy.copyDomain i).mp (inside i hi)
    obtain_dep ⟨q, jq⟩ := (upper.domain j).mp (live i j hi ij)
    obtain_dep ⟨c, X, R, ic, mx⟩ := lowerRows i hi
    obtain_dep ⟨_, _, _, _, _, first, last⟩ := stage i j c X R p q hi ic mx ij ip jq
    obtain_dep ⟨h, _, comp⟩ := it_comp_elementary_l Z first last
    exact ⟨h, j, p, q, ij, ip, jq, comp⟩
  case unique =>
    intro i _ h h' old new
    obtain_dep ⟨j, p, q, ij, ip, jq, comp⟩ := old
    obtain_dep ⟨j', p', q', ij', ip', jq', comp'⟩ := new
    have indexEq := copy.indices.2 i j' j ij' ij
    subst j'
    have copyEq := copy.copies.2 i p' p ip' ip
    have legEq := upper.function.2 j q' q jq' jq
    subst p' q'
    exact comp.unique_l Z.1 comp'
  have typed i h c X R (ih : Rd_entry_d i h C) (ic : Rd_entry_d i c Q)
      (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y h := by
    obtain_dep ⟨hi, j, p, q, ij, ip, jq, comp⟩ := (read i h).mp ih
    obtain_dep ⟨_, _, _, _, _, first, last⟩ := stage i j c X R p q hi ic mx ij ip jq
    obtain_dep ⟨g, hg, native⟩ := it_comp_elementary_l Z first last
    exact native.unique_l Z.1 comp ▸ hg
  refine ⟨C, ⟨upper.model, cf.1, cf.2.1, typed, ?_⟩, read⟩
  intro i j f u v edge iu jv x y z xy yz
  obtain_dep ⟨hi, i', p, q, ii', ip, i'q, first⟩ := (read i u).mp iu
  obtain_dep ⟨hj, j', p', q', jj', jp', j'q', last⟩ := (read j v).mp jv
  obtain_dep ⟨c, X, R, ic, mx⟩ := lowerRows i hi
  obtain_dep ⟨e, W, V, je, mw⟩ := lowerRows j hj
  obtain_dep ⟨_, _, _, _, _, atI, _⟩ := stage i i' c X R p q hi ic mx ii' ip i'q
  have source := (lowerMaps i j f c X R e W V edge ic je mx mw).1.1.input_mem_of_pairMember xy
  obtain_dep ⟨x', _, xx'⟩ := atI.1.1.2.2 x source
  obtain_dep ⟨y', yy', y'z⟩ := (last.2 y z).mp yz
  obtain_dep ⟨g, copiedEdge, square⟩ := copy.square i i' j j' f ii' jj' edge
  have x'y' := square p p' ip jp' x x' y y' xx' xy yy'
  exact (first.2 x z).mpr ⟨x', xx', upper.commute i' j' g q q' copiedEdge i'q j'q' x' y' z x'y' y'z⟩

private theoremₛ js_mss_materialize_lower_limit_l
    {ω a h b B d Y S P : M.Domain} {v : Fin 11 → M.Domain} (degree : M.Domain)
    (lower : Js_cover_tree_row_d Z ω a h v)
    (limit : M.IsLimitOrdinal (v 0)) (branch : It_branch_d (v 0) (v 1) b)
    (readB : ∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (v 1) (v 9) i)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B (v 2) (v 3) d Y S P) :
    ∃ α Tnew Qnew Gnew DegreeNew id,
      M.SuccessorOf α (v 0) ∧
      Js_phalanx_tables_d Z a α Tnew Qnew Gnew (v 4) (v 5) DegreeNew (v 7) (v 8) (v 9) ∧
      Js_phalanx_actual_maps_d Z ω a Tnew Qnew Gnew (v 9) ∧ It_limit_d Tnew Qnew Gnew (v 0) ∧
      Rd_entry_d (v 0) d Qnew ∧
      (∀ i j f, It_map_d Gnew i j f ↔ It_finish_d (v 0) (v 3) P id i j f) ∧
      ∀ i f, Rd_entry_d i f P ↔ M.mem i (v 0) ∧ It_map_d Gnew i (v 0) f := by
  obtain_dep ⟨α, Tnew, Qnew, Gnew, DegreeNew, id, next, tree, maps, cover, _, readQ, readG, _, _⟩ :=
    js_phalanx_merge_limit_l Z (k := degree) lower.tree lower.maps limit branch readB cone
  refine ⟨α, Tnew, Qnew, Gnew, DegreeNew, id, next, tree, maps, cover,
    (readQ (v 0) d).mpr (Or.inr ⟨rfl, rfl⟩), readG, ?_⟩
  intro i f
  constructor
  · intro hf
    have hi := (cone.domain i).mpr ⟨f, hf⟩
    exact ⟨branch.subset i ((readB i).mp hi).1, (readG i (v 0) f).mpr (Or.inr ⟨rfl, Or.inr hf⟩)⟩
  · rintro ⟨hi, hf⟩
    have no : ¬ M.mem (v 0) (v 0) := KP.mem_irrefl_d (ZF.modelsKP Z) (v 0)
    rcases (readG i (v 0) f).mp hf with old | ⟨_, diag | incoming⟩
    · exact (no (lower.tree.order.bound i (v 0) (lower.tree.map_order i (v 0) f old)).2).elim
    · exact (no (diag.1 ▸ hi)).elim
    · exact incoming

/-- 上方原极限行覆盖其枝。阶段对应把下方清洁指标送到有原入腿的上方指标。
    在下方原标签商证明良基，再坍塌并恢复实际入腿。极限复制图逐值由这两边
    的入腿和该阶段的已登记复制图决定。 -/
theoremₛ js_cover_downstairs_mss_native_limit_copy_l
    {ω a a' h h' b b' Δ s' Scope Idx F d' Y' S' : M.Domain}
    {v w : Fin 11 → M.Domain} (degree : M.Domain)
    (lower : Js_cover_tree_row_d Z ω a h v) (upper : Js_cover_tree_row_d Z ω a' h' w)
    (limit : M.IsLimitOrdinal (v 0)) (branch : It_branch_d (v 0) (v 1) b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ) (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (v 9))
    (rootBound' : M.mem a' s') (limit' : M.IsLimitOrdinal s')
    (dropSteps' : ∀ r, M.mem r (w 9) → ∃ i, M.SuccessorOf r i)
    (branch' : ∀ i, M.mem i b' ↔ M.mem i s' ∧ Rd_entry_d i s' (w 1))
    (coverage' : It_limit_d (w 1) (w 2) (w 3) s')
    (upperRow : Rd_entry_d s' d' (w 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (copy : Js_cover_mss_stage_copies_d Z ω Scope (v 2) (v 3) (w 2) (w 3) Idx F)
    (inside : ∀ i, Js_phalanx_limit_index_d a b (v 1) (v 9) i → M.mem i Scope)
    (live : ∀ i j, Js_phalanx_limit_index_d a b (v 1) (v 9) i →
      Rd_entry_d i j Idx → Js_phalanx_limit_index_d a' b' (w 1) (w 9) j) :
    ∃ B B' J A p H R q C V d Y S e r P P' k α Tnew Qnew Gnew DegreeNew id,
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b (v 1) (v 9) i) ∧
      (∀ j, M.mem j B' ↔ Js_phalanx_limit_index_d a' b' (w 1) (w 9) j) ∧
      (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j (v 1)) ∧
      It_system_d B J (v 2) (v 3) A p H R ∧ Di_limit_d A p H R q C V ∧ Di_classes_d A H q ∧
      Wf_rel_d C V ∧ Wc_graph_d C V e ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y ∧
      M.TransitiveSet Y ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ Di_limit_d A p H R r Y S ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B (v 2) (v 3) d Y S P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_project_d r i f) ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B' (w 2) (w 3) d' Y' S' P' ∧
      (∀ j g, Rd_entry_d j g P' ↔ M.mem j s' ∧ It_map_d (w 3) j s' g) ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' k ∧ M.SuccessorOf α (v 0) ∧
      Js_phalanx_tables_d Z a α Tnew Qnew Gnew (v 4) (v 5) DegreeNew (v 7) (v 8) (v 9) ∧
      Js_phalanx_actual_maps_d Z ω a Tnew Qnew Gnew (v 9) ∧ It_limit_d Tnew Qnew Gnew (v 0) ∧
      Rd_entry_d (v 0) d Qnew ∧
      (∀ i j f, It_map_d Gnew i j f ↔ It_finish_d (v 0) (v 3) P id i j f) ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i (v 0) ∧ It_map_d Gnew i (v 0) f) ∧
      ∀ y y', Rd_entry_d y y' k ↔
        ∃ i j f u g x x', M.mem i (v 0) ∧ It_map_d Gnew i (v 0) f ∧ Rd_entry_d i j Idx ∧
          Rd_entry_d i u F ∧ M.mem j s' ∧ It_map_d (w 3) j s' g ∧
          Rd_entry_d x y f ∧ Rd_entry_d x x' u ∧ Rd_entry_d x' y' g := by
  obtain_dep ⟨B', P', readB', upperCone, upperIncoming⟩ :=
    js_phalanx_full_limit_cone_l Z upper.tree upper.maps rootBound' limit' dropSteps'
      branch' coverage' upperRow target
  obtain_dep ⟨B, J, readB, order, readJ, cofinal, available⟩ :=
    js_phalanx_clean_branch_l Z lower.tree lower.maps limit branch finite readDrop
  have lowerStage i (hi : M.mem i B) : ∃ c X S, Rd_entry_d i c (v 2) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c X S ∧ M.TransitiveSet X := by
    obtain_dep ⟨c, ic⟩ := (lower.tree.model_domain i).mp (branch.subset i ((readB i).mp hi).1)
    obtain_dep ⟨X, S, mx, tx⟩ := lower.literal i c ic
    exact ⟨c, X, S, ic, mx, tx⟩
  have lowerRows i (hi : M.mem i B) : ∃ c X S, Rd_entry_d i c (v 2) ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S := by
    obtain_dep ⟨c, X, S, ic, mx, _⟩ := lowerStage i hi
    exact ⟨c, X, S, ic, mx.1⟩
  have upperRows j (hj : M.mem j B') : ∃ c X S, Rd_entry_d j c (w 2) ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S := by
    have hs' := (upper.tree.model_domain s').mpr ⟨d', upperRow⟩
    have hj' := ((branch' j).mp ((readB' j).mp hj).1).1
    obtain_dep ⟨c, jc⟩ := (upper.tree.model_domain j).mp (upper.tree.order.ordinal.transitive s' hs' j hj')
    obtain_dep ⟨X, S, my, _⟩ := upper.literal j c jc
    exact ⟨c, X, S, jc, my.1⟩
  have inScope i (hi : M.mem i B) := inside i ((readB i).mp hi)
  have atUpper i j (hi : M.mem i B) (ij : Rd_entry_d i j Idx) :=
    (readB' j).mpr (live i j ((readB i).mp hi) ij)
  obtain_dep ⟨A, p, H, R, system, elementary⟩ :=
    js_phalanx_clean_labelled_system_l Z lower.tree lower.maps lower.literal order readJ available
  obtain_dep ⟨U, family⟩ := it_model_family_l (ZF.modelsKP Z) lower.tree.models lower.tree.model_domain
  obtain_dep ⟨i₀, hi₀, _⟩ := cofinal a lower.tree.last_root
  obtain_dep ⟨c₀, X₀, S₀, ic₀, mx, tx⟩ := lowerStage i₀ hi₀
  obtain_dep ⟨x₀, hx₀⟩ := mx.1.2.1
  obtain_dep ⟨t₀, pair₀⟩ := (kp_pair_l (ZF.modelsKP Z)).total i₀ x₀
  have ht₀ := (system.tags.nodes t₀).mpr ⟨i₀, x₀, hi₀, pair₀, c₀, X₀, S₀, ic₀, mx.1.1, hx₀⟩
  obtain_dep ⟨q, C, V, quotient, classes⟩ := di_canonical_limit_l (ZF.modelsKP Z) system.system
  obtain_dep ⟨z₀, hz₀, _⟩ := quotient.projection.2.1 t₀ ht₀
  obtain_dep ⟨c, modelCode⟩ := (kp_pair_l (ZF.modelsKP Z)).total C V
  have model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C V := ⟨modelCode, ⟨z₀, hz₀⟩, quotient.graph, quotient.bounded⟩
  obtain_dep ⟨legs, composed, readLegs⟩ := js_mss_reindexed_incoming_l Z copy inScope atUpper
    lowerRows upperRows lower.maps.typed upperCone.toIt_embedding_d
  obtain_dep ⟨g₀, quotientCopy, law⟩ := js_cover_labelled_factor_l Z lower.maps.omega family lowerRows
    system elementary quotient model composed
  have upperWF := (it_wf_mem_l (ZF.modelsKP Z) target).read_l (kp_pair_l (ZF.modelsKP Z)) target.1
  have wf : Wf_rel_d C V := wf_of_map_l Z upperWF (fn0_of_function_l (ZF.modelsKP Z) quotientCopy.1.1)
    (fun _ _ _ _ xy xx' yy' => (quotientCopy.relation_l (kp_pair_l (ZF.modelsKP Z)) Z lower.maps.omega model target.1 xx' yy').mp xy)
  obtain_dep ⟨_, stageMap, _⟩ := js_cover_sparse_stage_project_l Z lower.maps.omega family system elementary
    quotient model hi₀ ic₀ mx.1
  have ext := stageMap.extensional_l Z lower.maps.omega mx.1 model (rf_ext_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 tx mx)
  obtain_dep ⟨Y, e, inverse, d, S, transitive, collapse, bij, native, collapseMap, _, readInv, inverseMap⟩ :=
    wc_smaps_l Z lower.maps.omega model wf ext
  obtainₛ r, rf, readR := ⟪e ∘ q⟫ via (fn0_function_l (ZF.modelsKP Z) quotient.projection), collapseMap.1.1
  have lim := di_limit_iso_l (ZF.modelsKP Z) quotient bij (fn0_of_function_l (ZF.modelsKP Z) rf) readR native.1.2.2
    (fun _ _ _ _ xx' yy' => collapseMap.relation_l (kp_pair_l (ZF.modelsKP Z)) Z lower.maps.omega model native.1 xx' yy')
  obtain_dep ⟨P, cone, readP⟩ := js_cover_sparse_limit_projections_l Z lower.maps.omega family lowerRows
    lower.maps.typed system elementary lim native.1
  obtain_dep ⟨k, copied, readK⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z inverseMap quotientCopy
  have square {i j f u g x x' y y' : M.Domain}
      (ifp : Rd_entry_d i f P) (ij : Rd_entry_d i j Idx) (iu : Rd_entry_d i u F)
      (jg : Rd_entry_d j g P') (xy : Rd_entry_d x y f) (xx' : Rd_entry_d x x' u)
      (x'y' : Rd_entry_d x' y' g) : Rd_entry_d y y' k := by
    obtain ⟨hi, project⟩ := (readP i f).mp ifp
    obtain_dep ⟨t, label, ty⟩ := (project.2 x y).mp xy
    obtain_dep ⟨_, z, tz, zy⟩ := (readR t y).mp ty
    obtain_dep ⟨a₀, ia₀⟩ := (composed.domain i).mp hi
    obtain_dep ⟨_, j₀, u₀, g₁, ij₀, iu₀, j₀g₁, comp⟩ := (readLegs i a₀).mp ia₀
    have sameIndex := copy.indices.2 i j₀ j ij₀ ij
    subst j₀
    have sameCopy := copy.copies.2 i u₀ u iu₀ iu
    have sameLeg := upperCone.function.2 j g₁ g j₀g₁ jg
    subst u₀ g₁
    have xy' := (comp.2 x y').mpr ⟨x', xx', x'y'⟩
    exact (readK y y').mpr ⟨collapseMap.1.1.output_mem_of_pairMember zy, z,
      (readInv z y).mpr zy, law t i x a₀ z y' label ia₀ tz xy'⟩
  obtain_dep ⟨α, Tnew, Qnew, Gnew, DegreeNew, id, next, tree, maps, cover, lowerRow, readG, lowerIncoming⟩ :=
    js_mss_materialize_lower_limit_l Z degree lower limit branch readB cone
  refine ⟨B, B', J, A, p, H, R, q, C, V, d, Y, S, e, r, P, P', k, α, Tnew, Qnew, Gnew, DegreeNew, id,
    readB, readB', readJ, system, quotient, classes, wf, collapse, bij, transitive, native, lim,
    cone, readP, upperCone, upperIncoming, copied, next, tree, maps, cover, lowerRow, readG, lowerIncoming, ?_⟩
  intro y y'
  constructor
  · intro yy'
    obtain_dep ⟨i, f, x, ifp, xy⟩ := cone.cover y (copied.1.1.input_mem_of_pairMember yy')
    have hi := ((readP i f).mp ifp).1
    obtain_dep ⟨j, ij⟩ := (copy.indexDomain i).mp (inScope i hi)
    obtain_dep ⟨u, iu⟩ := (copy.copyDomain i).mp (inScope i hi)
    obtain_dep ⟨g, jg⟩ := (upperCone.domain j).mp (atUpper i j hi ij)
    obtain_dep ⟨c, X, R₀, ic, modelX⟩ := lowerRows i hi
    obtain_dep ⟨e', W, V₀, je', modelW⟩ := upperRows j (atUpper i j hi ij)
    have lx := cone.elementary i f c X R₀ ifp ic modelX
    have ux := copy.typed i j u c X R₀ e' W V₀ ij iu ic je' modelX modelW
    have gx := upperCone.elementary j g e' W V₀ jg je' modelW
    obtain_dep ⟨x', hx', xx'⟩ := ux.1.1.2.2 x (lx.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨y₀, _, x'y₀⟩ := gx.1.1.2.2 x' hx'
    have same := copied.1.1.1.2 y y₀ y' (square ifp ij iu jg xy xx' x'y₀) yy'
    obtain ⟨iMem, iLeg⟩ := (lowerIncoming i f).mp ifp
    obtain ⟨jMem, jLeg⟩ := (upperIncoming j g).mp jg
    exact ⟨i, j, f, u, g, x, x', iMem, iLeg, ij, iu, jMem, jLeg, xy, xx', same ▸ x'y₀⟩
  · rintro ⟨i, j, f, u, g, x, x', iMem, iLeg, ij, iu, jMem, jLeg, xy, xx', x'y'⟩
    exact square ((lowerIncoming i f).mpr ⟨iMem, iLeg⟩) ij iu ((upperIncoming j g).mpr ⟨jMem, jLeg⟩) xy xx' x'y'

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

