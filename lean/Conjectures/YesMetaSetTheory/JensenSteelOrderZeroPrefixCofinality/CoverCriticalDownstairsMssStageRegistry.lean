import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoverCriticalDownstairsMssLimitCopy
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail.PhalanxLimitTailCone

/-! # MSS 3.16 的有界逐阶段登记

每行按下方原阶段存放上方原编号和已选复制图。有界替代构造两张投影图。
用下方原编号上的内部最小反例，从原后继方块或原极限的代表方块推出交换律。
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原下方编号 `i` 的档案行是原上方编号 `j` 与复制图 `p` 的有序对。 -/
set_predicate Js_cover_mss_archive_entry_d / js_cover_mss_archive_entry_m (A i j p) in M :=
  ⟪∃ r, Rd_entry_d(i, r, A) ∧ KPair_d(r, j, p)⟫

private set_predicate Js_mss_archive_index_d / js_mss_archive_index_m (A i j) in M :=
  ⟪∃ p, Js_cover_mss_archive_entry_d(A, i, j, p)⟫

private set_predicate Js_mss_archive_map_d / js_mss_archive_map_m (A i p) in M :=
  ⟪∃ j, Js_cover_mss_archive_entry_d(A, i, j, p)⟫

def Js_cover_mss_archive_typed_d (ω A : M.Domain) (v w : Fin 11 → M.Domain) : Prop :=
  ∀ i j p, Js_cover_mss_archive_entry_d A i j p →
    ∃ c X R d Y S, Rd_entry_d i c (v 2) ∧ Rd_entry_d j d (w 2) ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y p

/-- 后继行的两条原活动腿和局部交换律。前驱复制从同一档案读取。
    R125 的原后继复制给出 `j`、`j'`、`k` 及最后三项的映射读回。 -/
def Js_cover_mss_successor_registry_row_d (ω A s s' k : M.Domain)
    (v w : Fin 11 → M.Domain) : Prop :=
  ∃ β β' π j j' c X R c' X' R' d Y S d' Y' S',
    Js_cover_mss_archive_entry_d A β β' π ∧ It_pred_d (v 1) β s ∧
    It_map_d (v 3) β s j ∧ It_map_d (w 3) β' s' j' ∧
    Rd_entry_d β c (v 2) ∧ Rd_entry_d β' c' (w 2) ∧
    Rd_entry_d s d (v 2) ∧ Rd_entry_d s' d' (w 2) ∧
    Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c' X' R' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S' ∧
    Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c' d' X' Y' j' ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' k ∧
    ∀ x x' z z', Rd_entry_d x x' π → Rd_entry_d x z j →
      Rd_entry_d x' z' j' → Rd_entry_d z z' k

/-- 旧极限的复制图由原入腿上的阶段代表读回。每条旧腿可经过档案中的一个
    较早代表阶段。所用方块在代表阶段上读回，递推补出经过该阶段的方块。 -/
structure Js_cover_mss_limit_registry_row_d (Scope A C s s' k : M.Domain)
    (v w : Fin 11 → M.Domain) : Prop where
  anchor : ∀ i f, M.mem i Scope → M.mem i s → It_map_d (v 3) i s f →
    ∃ t t' p u f₀ g₀, M.mem t C ∧ M.mem i t ∧ M.mem t s ∧ M.mem t' s' ∧
      Js_cover_mss_archive_entry_d A t t' p ∧ It_map_d (v 3) i t u ∧
      It_map_d (v 3) t s f₀ ∧ It_map_d (w 3) t' s' g₀
  commute : ∀ t t' p f₀ g₀ x x' y y', M.mem t C → M.mem t s → M.mem t' s' →
    Js_cover_mss_archive_entry_d A t t' p → It_map_d (v 3) t s f₀ → It_map_d (w 3) t' s' g₀ →
    Rd_entry_d x y f₀ → Rd_entry_d x x' p → Rd_entry_d x' y' g₀ → Rd_entry_d y y' k

/-- 从原下方极限的有限下降和原覆盖构造代表尾段。对每条原入腿，
    尾段给出严格较晚的代表阶段及其原过渡腿。 -/
theoremₛ js_cover_downstairs_mss_limit_row_from_tail_l
    {ω a h Scope A s s' k d Y S : M.Domain} {v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a h v)
    (hs : M.mem s (v 0)) (ha : M.mem a s) (limit : M.IsLimitOrdinal s)
    (dropSteps : ∀ r, M.mem r (v 9) → ∃ i, M.SuccessorOf r i)
    (finiteDrops : ∃ Δ, Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ ∧
      ∀ i, M.mem i Δ ↔ M.mem i s ∧ Rd_entry_d i s (v 1) ∧ M.mem i (v 9))
    (coverage : It_limit_d (v 1) (v 2) (v 3) s)
    (row : Rd_entry_d s d (v 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (live : ∀ t f, M.mem t s → It_map_d (v 3) t s f →
      ∃ t' p g, M.mem t' s' ∧ Js_cover_mss_archive_entry_d A t t' p ∧ It_map_d (w 3) t' s' g)
    (representativeSquare : ∀ t t' p f g x x' y y', M.mem t s → M.mem t' s' →
      Js_cover_mss_archive_entry_d A t t' p → It_map_d (v 3) t s f → It_map_d (w 3) t' s' g →
      Rd_entry_d x y f → Rd_entry_d x x' p → Rd_entry_d x' y' g → Rd_entry_d y y' k) :
    ∃ C, Js_cover_mss_limit_registry_row_d Scope A C s s' k v w := by
  obtain_dep ⟨C, _, _, _, inside, cofinal, _, _, _, _, cone, readP, _⟩ :=
    js_phalanx_limit_tail_cone_l Z lower.tree lower.maps hs ha limit dropSteps finiteDrops
      coverage lower.literal row target
  refine ⟨C, ⟨?_, ?_⟩⟩
  · intro i f _ his edge
    obtain_dep ⟨t, tC, it⟩ := cofinal i his
    have ts := inside t tC
    obtain_dep ⟨f₀, tf₀⟩ := (cone.domain t).mp tC
    have tf := ((readP t f₀).mp tf₀).2
    have sEdge := lower.tree.map_order i s f edge
    have tEdge := lower.tree.map_order t s f₀ tf
    have itEdge : Rd_entry_d i t (v 1) := by
      rcases lower.tree.order.chain i t s sEdge tEdge with forward | back
      · exact forward
      · rcases lower.tree.order.forward t i back with same | ti
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (same ▸ it)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) t ((limit.1.mem ts).transitive i it t ti)).elim
    obtain_dep ⟨u, iu⟩ := lower.maps.available i t itEdge (by
      intro r ir rt different blocked
      have rs := lower.tree.order.trans r t s rt tEdge
      rcases blocked with root | root | drop
      · exact different (lower.tree.map_root i s f r edge (Or.inl root) ir rs).symm
      · exact different (lower.tree.map_root i s f r edge (Or.inr root) ir rs).symm
      · exact different (lower.tree.map_drop i s f r edge drop ir rs))
    obtain_dep ⟨t', p, g, t's', tp, tg⟩ := live t f₀ ts tf
    exact ⟨t, t', p, u, f₀, g, tC, it, ts, t's', tp, iu, tf, tg⟩
  · intro t t' p f g x x' y y' _
    exact representativeSquare t t' p f g x x' y y'

/-- 有界档案只要求逐行资料。根行的对角方块由原图构造。 -/
structure Js_cover_mss_stage_archive_d (ω a Scope A : M.Domain)
    (v w : Fin 11 → M.Domain) : Prop where
  bounded : M.MemberSubset Scope (v 0)
  function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) A
  domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) Scope A
  layout : ∀ i r, Rd_entry_d i r A → ∃ j p, KPair_d M r j p
  typed : Js_cover_mss_archive_typed_d Z ω A v w
  localRows : ∀ s s' k, M.mem a s → Js_cover_mss_archive_entry_d A s s' k →
    Js_cover_mss_successor_registry_row_d Z ω A s s' k v w ∨
      ∃ C, Js_cover_mss_limit_registry_row_d Scope A C s s' k v w

private theoremₛ js_mss_archive_projections_l {Scope A : M.Domain}
    (archive : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) A) (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) Scope A)
    (layout : ∀ i r, Rd_entry_d i r A → ∃ j p, KPair_d M r j p) :
    ∃ Idx F, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Idx ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) Scope Idx ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) Scope F ∧
      (∀ i j, Rd_entry_d i j Idx ↔ Js_mss_archive_index_d A i j) ∧
      (∀ i p, Rd_entry_d i p F ↔ Js_mss_archive_map_d A i p) ∧
      ∀ i j p, Rd_entry_d i j Idx → Rd_entry_d i p F → Js_cover_mss_archive_entry_d A i j p := by
  have existsRow i (hi : M.mem i Scope) : ∃ j p, Js_cover_mss_archive_entry_d A i j p := by
    obtain_dep ⟨r, ir⟩ := (domain i).mp hi
    obtain_dep ⟨j, p, code⟩ := layout i r ir
    exact ⟨j, p, r, ir, code⟩
  have inScope {i j p : M.Domain} (entry : Js_cover_mss_archive_entry_d A i j p) : M.mem i Scope := by
    obtain_dep ⟨r, ir, _⟩ := entry
    exact (domain i).mpr ⟨r, ir⟩
  have unique {i j j' p p' : M.Domain} (left : Js_cover_mss_archive_entry_d A i j p)
      (right : Js_cover_mss_archive_entry_d A i j' p') : j = j' ∧ p = p' := by
    obtain_dep ⟨r, ir, code⟩ := left
    obtain_dep ⟨r', ir', code'⟩ := right
    have same := archive.2 i r r' ir ir'
    subst r'
    exact kpair_injective_l M code code'
  obtainₛ _RI, _indexRange, Idx, idx, readI := ⟪i ∈ Scope ↦ j | Js_mss_archive_index_d(A, i, j)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨j, p, entry⟩ := existsRow i hi
    exact ⟨j, p, entry⟩
  case unique =>
    intro i _ j j' left right
    obtain_dep ⟨p, old⟩ := left
    obtain_dep ⟨p', new⟩ := right
    exact (unique old new).1
  obtainₛ _RF, _copyRange, F, copies, readF := ⟪i ∈ Scope ↦ p | Js_mss_archive_map_d(A, i, p)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨j, p, entry⟩ := existsRow i hi
    exact ⟨p, j, entry⟩
  case unique =>
    intro i _ p p' left right
    obtain_dep ⟨j, old⟩ := left
    obtain_dep ⟨j', new⟩ := right
    exact (unique old new).2
  have indexEntry i j : Rd_entry_d i j Idx ↔ Js_mss_archive_index_d A i j :=
    (readI i j).trans ⟨And.right, fun ⟨p, row⟩ => ⟨inScope row, p, row⟩⟩
  have graphEntry i p : Rd_entry_d i p F ↔ Js_mss_archive_map_d A i p :=
    (readF i p).trans ⟨And.right, fun ⟨j, row⟩ => ⟨inScope row, j, row⟩⟩
  refine ⟨Idx, F, idx.1, idx.2.1, copies.1, copies.2.1, indexEntry, graphEntry, ?_⟩
  intro i j p ij ip
  obtain_dep ⟨p', left⟩ := (indexEntry i j).mp ij
  obtain_dep ⟨j', right⟩ := (graphEntry i p).mp ip
  exact (unique left right).2 ▸ left

private set_predicate Js_mss_target_square_d / js_mss_target_square_m (G G' Idx F s) in M :=
  ⟪∀ i i' s' f, Rd_entry_d(i, i', Idx) → Rd_entry_d(s, s', Idx) → It_map_d(G, i, s, f) →
    ∃ g, It_map_d(G', i', s', g) ∧ ∀ p k, Rd_entry_d(i, p, F) → Rd_entry_d(s, k, F) →
      ∀ x x' y y', Rd_entry_d(x, x', p) → Rd_entry_d(x, y, f) →
        Rd_entry_d(y, y', k) → Rd_entry_d(x', y', g)⟫

private theoremₛ js_mss_registry_add_target_l
    {ω a a' h h' Scope A s s' k Idx F : M.Domain} {v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a h v) (upper : Js_cover_tree_row_d Z ω a' h' w)
    (hs : M.mem s Scope)
    (idx : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Idx) (idxDomain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) Scope Idx)
    (copies : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F) (copyDomain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) Scope F)
    (indexEntry : ∀ i j, Rd_entry_d i j Idx ↔ Js_mss_archive_index_d A i j)
    (graphEntry : ∀ i p, Rd_entry_d i p F ↔ Js_mss_archive_map_d A i p)
    (typed : ∀ i i' p c X R d Y S,
      Rd_entry_d i i' Idx → Rd_entry_d i p F → Rd_entry_d i c (v 2) → Rd_entry_d i' d (w 2) →
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R → Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S → Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y p)
    (result : Js_cover_mss_archive_entry_d A s s' k)
    (native : Js_cover_mss_successor_registry_row_d Z ω A s s' k v w)
    (older : ∀ t, M.mem t Scope → M.mem t s → Js_mss_target_square_d (v 3) (w 3) Idx F t) :
    Js_mss_target_square_d (v 3) (w 3) Idx F s := by
  obtain_dep ⟨β, β', π, j, j', c, X, R, c', X', R', d, Y, S, d', Y', S',
    predRow, pred, left, right, leftRoot, rightRoot, leftTip, rightTip,
    rootModel, rootModel', tipModel, tipModel', leftArrow, rightArrow, tipCopy, square⟩ := native
  obtainₛ B, before := ⟪i ∈ Scope | i ∈ s⟫
  obtainₛ C, through := ⟪i ∈ Scope | i ∈ s ∨ i = s⟫
  have inside : M.MemberSubset B Scope := fun i hi => ((before i).mp hi).1
  have extend i : M.mem i C ↔ M.mem i B ∨ i = s := by
    constructor
    · rintro hi
      rcases (through i).mp hi with ⟨member, earlier | same⟩
      · exact Or.inl ((before i).mpr ⟨member, earlier⟩)
      · exact Or.inr same
    · rintro (earlier | same)
      · obtain ⟨member, lt⟩ := (before i).mp earlier
        exact (through i).mpr ⟨member, Or.inl lt⟩
      · exact (through i).mpr ⟨same.symm ▸ hs, Or.inr same⟩
  obtain_dep ⟨Idx₀, ifn₀, idom₀, _, readI₀⟩ := Pmax.il_table_prefix_l Z idx idxDomain inside
  obtain_dep ⟨F₀, ff₀, fdom₀, _, readF₀⟩ := Pmax.il_table_prefix_l Z copies copyDomain inside
  have prefixCopies : Js_cover_mss_stage_copies_d Z ω B (v 2) (v 3) (w 2) (w 3) Idx₀ F₀ := by
    refine ⟨ifn₀, idom₀, ff₀, fdom₀, ?_, ?_⟩
    · intro i i' p e U V e' U' V' ii' ip ie i'e' m m'
      exact typed i i' p e U V e' U' V' ((readI₀ i i').mp ii').2 ((readF₀ i p).mp ip).2 ie i'e' m m'
    · intro i i' t t' f ii' tt' it
      obtain ⟨tB, tt'₀⟩ := (readI₀ t t').mp tt'
      obtain ⟨tScope, ts⟩ := (before t).mp tB
      obtain_dep ⟨g, gg, law⟩ := older t tScope ts i i' t' f ((readI₀ i i').mp ii').2 tt'₀ it
      exact ⟨g, gg, fun p q ip tq => law p q ((readF₀ i p).mp ip).2 ((readF₀ t q).mp tq).2⟩
  have βIndex := (indexEntry β β').mpr ⟨π, predRow⟩
  have βScope := (idxDomain β).mpr ⟨β', βIndex⟩
  have βB : M.mem β B := (before β).mpr ⟨βScope, pred.1⟩
  have sIndex := (indexEntry s s').mpr ⟨k, result⟩
  have sCopy := (graphEntry s k).mpr ⟨s', result⟩
  obtain_dep ⟨_, _, next, readI₁, readF₁⟩ := js_cover_downstairs_mss_append_successor_l Z
    lower upper prefixCopies (fun i hi => ((before i).mp hi).2) extend
    ((readI₀ β β').mpr ⟨βB, βIndex⟩) ((readF₀ β π).mpr ⟨βB, (graphEntry β π).mpr ⟨β', predRow⟩⟩)
    pred left right leftRoot rightRoot leftTip rightTip rootModel rootModel' tipModel tipModel'
    leftArrow rightArrow tipCopy square
  intro i i' t' f ii' st' leg
  have same := idx.2 s t' s' st' sIndex
  subst t'
  have send {T T₀ T₁ x y p : M.Domain} (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) T) (actual : Rd_entry_d s p T)
      (cut : Rd_entry_d x y T₀ ↔ M.mem x B ∧ Rd_entry_d x y T)
      (push : Rd_entry_d x y T₁ ↔ Rd_entry_d x y T₀ ∨ x = s ∧ y = p)
      (scope : M.mem x Scope) (bound : x = s ∨ M.mem x s) (xy : Rd_entry_d x y T) :
      Rd_entry_d x y T₁ := by
    rcases bound with eq | lt
    · subst x
      exact push.mpr (Or.inr ⟨rfl, function.2 s y p xy actual⟩)
    · exact push.mpr (Or.inl (cut.mpr ⟨(before x).mpr ⟨scope, lt⟩, xy⟩))
  have iScope := (idxDomain i).mpr ⟨i', ii'⟩
  have bound := lower.tree.order.forward i s (lower.tree.map_order i s f leg)
  have copiedI := send idx sIndex (readI₀ i i') (readI₁ i i') iScope bound ii'
  have copiedS := (readI₁ s s').mpr (Or.inr ⟨rfl, rfl⟩)
  obtain_dep ⟨g, gg, law⟩ := next.square i i' s s' f copiedI copiedS leg
  exact ⟨g, gg, fun p q ip sq => law p q
    (send copies sCopy (readF₀ i p) (readF₁ i p) iScope bound ip)
    (send copies sCopy (readF₀ s q) (readF₁ s q) hs (Or.inl rfl) sq)⟩

private theoremₛ js_mss_registry_diagonal_l
    {ω a a' h h' s s' f k d Y S d' Y' S' : M.Domain} {v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a h v) (upper : Js_cover_tree_row_d Z ω a' h' w)
    (sd : Rd_entry_d s d (v 2)) (s'd' : Rd_entry_d s' d' (w 2))
    (my : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (my' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S') (tipCopy : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' k)
    (edge : It_map_d (v 3) s s f) :
    ∃ g, It_map_d (w 3) s' s' g ∧ ∀ x x' y y', Rd_entry_d x x' k → Rd_entry_d x y f →
      Rd_entry_d y y' k → Rd_entry_d x' y' g := by
  have fixed {a₀ h₀ t c X R f x y : M.Domain} {u : Fin 11 → M.Domain}
      (tree : Js_cover_tree_row_d Z ω a₀ h₀ u) (tc : Rd_entry_d t c (u 2)) (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
      (map : It_map_d (u 3) t t f) (xy : Rd_entry_d x y f) : x = y := by
    have diag := tree.maps.typed t t f c X R c X R map tc tc mx mx
    obtain_dep ⟨z, _, yz⟩ := diag.1.1.2.2 y (diag.1.1.output_mem_of_pairMember xy)
    have xz := tree.maps.commute t t t f f f map map map x y z xy yz
    have same := diag.1.1.1.2 x z y xz xy
    exact diag.1.2 x y y xy (same ▸ yz)
  have hs' := (upper.tree.model_domain s').mpr ⟨d', s'd'⟩
  obtain_dep ⟨g, gg⟩ := upper.maps.available s' s' (upper.tree.order.refl s' hs') (by
    intro r sr rs distinct _
    rcases upper.tree.order.forward r s' rs with eq | lt
    · exact distinct eq
    · have after := (upper.tree.order.forward s' r sr).resolve_left (fun eq => distinct eq.symm)
      exact KP.mem_irrefl_d (ZF.modelsKP Z) s' ((upper.tree.order.ordinal.mem hs').transitive r lt s' after))
  have diag := upper.maps.typed s' s' g d' Y' S' d' Y' S' gg s'd' s'd' my' my'
  refine ⟨g, gg, ?_⟩
  intro x x' y y' xx' xy yy'
  have sameY := fixed lower sd my edge xy
  subst y
  have sameY' := tipCopy.1.1.1.2 x x' y' xx' yy'
  subst y'
  obtain_dep ⟨z, _, x'z⟩ := diag.1.1.2.2 x' (tipCopy.1.1.output_mem_of_pairMember xx')
  have sameZ := fixed upper s'd' my' gg x'z
  subst z
  exact x'z

private theoremₛ js_mss_registry_limit_target_l
    {ω a a' h h' Scope A C s s' k Idx F : M.Domain} {v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a h v) (upper : Js_cover_tree_row_d Z ω a' h' w)
    (idx : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Idx) (idxDomain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) Scope Idx)
    (copies : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (indexEntry : ∀ i j, Rd_entry_d i j Idx ↔ Js_mss_archive_index_d A i j)
    (graphEntry : ∀ i p, Rd_entry_d i p F ↔ Js_mss_archive_map_d A i p)
    (together : ∀ i j p, Rd_entry_d i j Idx → Rd_entry_d i p F → Js_cover_mss_archive_entry_d A i j p)
    (typed : Js_cover_mss_archive_typed_d Z ω A v w)
    (row : Js_cover_mss_archive_entry_d A s s' k)
    (native : Js_cover_mss_limit_registry_row_d Scope A C s s' k v w)
    (older : ∀ t, M.mem t Scope → M.mem t s → Js_mss_target_square_d (v 3) (w 3) Idx F t) :
    Js_mss_target_square_d (v 3) (w 3) Idx F s := by
  obtain_dep ⟨d, Y, S, d', Y', S', sd, s'd', my, my', tipCopy⟩ := typed s s' k row
  have sIndex := (indexEntry s s').mpr ⟨k, row⟩
  have sCopy := (graphEntry s k).mpr ⟨s', row⟩
  intro i i' t' f ii' st' edge
  have same := idx.2 s t' s' st' sIndex
  subst t'
  rcases lower.tree.order.forward i s (lower.tree.map_order i s f edge) with same | earlier
  · subst i
    have same' := idx.2 s i' s' ii' sIndex
    subst i'
    obtain_dep ⟨g, gg, law⟩ := js_mss_registry_diagonal_l Z lower upper sd s'd' my my' tipCopy edge
    refine ⟨g, gg, ?_⟩
    intro p q ip sq x x' y y' xx' xy yy'
    have pi := copies.2 s p k ip sCopy
    have qk := copies.2 s q k sq sCopy
    subst p q
    exact law x x' y y' xx' xy yy'
  · have iScope := (idxDomain i).mpr ⟨i', ii'⟩
    obtain_dep ⟨t, t', p, u, f₀, g₀, tC, _, ts, t's', tp, iu, tf, tg⟩ := native.anchor i f iScope earlier edge
    have tt' := (indexEntry t t').mpr ⟨p, tp⟩
    have tpF := (graphEntry t p).mpr ⟨t', tp⟩
    have tScope := (idxDomain t).mpr ⟨t', tt'⟩
    obtain_dep ⟨u', iu', law⟩ := older t tScope ts i i' t' u ii' tt' iu
    have it' := upper.tree.map_order i' t' u' iu'
    have ts' := upper.tree.map_order t' s' g₀ tg
    have is' := upper.tree.order.trans i' t' s' it' ts'
    have excludes {m n r f : M.Domain} (map : It_map_d (w 3) m n f)
        (mr : Rd_entry_d m r (w 1)) (rn : Rd_entry_d r n (w 1)) (distinct : r ≠ m)
        (blocked : M.mem r a' ∨ r = a' ∨ M.mem r (w 9)) : False := by
      rcases blocked with root | root | drop
      · exact distinct (upper.tree.map_root m n f r map (Or.inl root) mr rn).symm
      · exact distinct (upper.tree.map_root m n f r map (Or.inr root) mr rn).symm
      · exact distinct (upper.tree.map_drop m n f r map drop mr rn)
    obtain_dep ⟨g, gg⟩ := upper.maps.available i' s' is' (by
      intro r ir rs distinct blocked
      rcases upper.tree.order.chain r t' s' rs ts' with rt | tr
      · exact excludes iu' ir rt distinct blocked
      · by_cases eq : r = t'
        · subst r
          exact excludes iu' ir (upper.tree.order.refl t' (upper.tree.order.bound t' s' ts').1) distinct blocked
        · exact excludes tg tr rs eq blocked)
    refine ⟨g, gg, ?_⟩
    intro q q' iq sq x x' y y' xx' xy yy'
    have sameCopy := copies.2 s q' k sq sCopy
    subst q'
    obtain_dep ⟨c, X, R, _, _, _, ic, _, mx, _, first⟩ := typed i i' q (together i i' q ii' iq)
    obtain_dep ⟨e, U, V, e', U', V', te, t'e', mt, mt', atT⟩ := typed t t' p tp
    have step := lower.maps.typed i t u c X R e U V iu ic te mx mt
    have endF := lower.maps.typed i s f c X R d Y S edge ic sd mx my
    have last := lower.maps.typed t s f₀ e U V d Y S tf te sd mt my
    have last' := upper.maps.typed t' s' g₀ e' U' V' d' Y' S' tg t'e' s'd' mt' my'
    obtain_dep ⟨z, hz, xz⟩ := step.1.1.2.2 x (first.1.1.input_mem_of_pairMember xx')
    obtain_dep ⟨z', hz', zz'⟩ := atT.1.1.2.2 z hz
    obtain_dep ⟨y₀, _, zy₀⟩ := last.1.1.2.2 z hz
    obtain_dep ⟨y₀', _, z'y₀'⟩ := last'.1.1.2.2 z' hz'
    have x'z' := law q p iq tpF x x' z z' xx' xz zz'
    have sameY := endF.1.1.1.2 x y₀ y (lower.maps.commute i t s u f₀ f iu tf edge x z y₀ xz zy₀) xy
    have out := native.commute t t' p f₀ g₀ z z' y y₀' tC ts t's' tp tf tg (sameY ▸ zy₀) zz' z'y₀'
    have sameY' := tipCopy.1.1.1.2 y y₀' y' out yy'
    exact upper.maps.commute i' t' s' u' g₀ g iu' tg gg x' z' y' x'z' (sameY' ▸ z'y₀')

/-- 从根登记、后继局部方块和旧极限代表构造整个有界范围的复制表。
    根的方块由原对角腿给出。对最早未交换的其余目标，使用较早阶段的方块。 -/
theoremₛ js_cover_downstairs_mss_stage_registry_l
    {ω a a' h h' Scope A : M.Domain} {v w : Fin 11 → M.Domain}
    (lower : Js_cover_tree_row_d Z ω a h v) (upper : Js_cover_tree_row_d Z ω a' h' w)
    (archive : Js_cover_mss_stage_archive_d Z ω a Scope A v w) :
    ∃ Idx F, Js_cover_mss_stage_copies_d Z ω Scope (v 2) (v 3) (w 2) (w 3) Idx F ∧
      (∀ i j, Rd_entry_d i j Idx ↔ ∃ p, Js_cover_mss_archive_entry_d A i j p) ∧
      (∀ i p, Rd_entry_d i p F ↔ ∃ j, Js_cover_mss_archive_entry_d A i j p) ∧
      ∀ i j p, Rd_entry_d i j Idx → Rd_entry_d i p F → Js_cover_mss_archive_entry_d A i j p := by
  classical
  obtain_dep ⟨Idx, F, idx, idxDomain, copies, copyDomain, indexEntry, graphEntry, together⟩ :=
    js_mss_archive_projections_l Z archive.function archive.domain archive.layout
  have typedProjection i j p c X R d Y S
      (ij : Rd_entry_d i j Idx) (ip : Rd_entry_d i p F)
      (ic : Rd_entry_d i c (v 2)) (jd : Rd_entry_d j d (w 2))
      (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S) : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y p := by
    obtain_dep ⟨c₀, X₀, R₀, d₀, Y₀, S₀, ic₀, jd₀, mx₀, my₀, cp⟩ := archive.typed i j p (together i j p ij ip)
    have sameC := lower.tree.models.2 i c₀ c ic₀ ic
    have sameD := upper.tree.models.2 j d₀ d jd₀ jd
    subst c₀ d₀
    rw [(smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx mx₀).1, (smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) my my₀).1]
    exact cp
  have squareAtRoot {s : M.Domain} (hs : M.mem s Scope) (root : M.mem s a ∨ s = a) :
      Js_mss_target_square_d (v 3) (w 3) Idx F s := by
    intro i i' s' f ii' ss' leg
    have isEq := lower.tree.map_root i s f s leg root (lower.tree.map_order i s f leg)
      (lower.tree.order.refl s (archive.bounded s hs))
    subst i
    have indexEq := idx.2 s i' s' ii' ss'
    subst i'
    obtain_dep ⟨k, sk⟩ := (copyDomain s).mp hs
    obtain_dep ⟨d, Y, S, d', Y', S', sd, s'd', my, my', tipCopy⟩ :=
      archive.typed s s' k (together s s' k ss' sk)
    obtain_dep ⟨g, gg, law⟩ := js_mss_registry_diagonal_l Z lower upper sd s'd' my my' tipCopy leg
    refine ⟨g, gg, ?_⟩
    intro p q sp sq x x' y y' xx' xy yy'
    have sameP := copies.2 s p k sp sk
    have sameQ := copies.2 s q k sq sk
    subst p q
    exact law x x' y y' xx' xy yy'
  have allTargets s (hs : M.mem s Scope) : Js_mss_target_square_d (v 3) (w 3) Idx F s := by
    apply Classical.byContradiction
    intro failed
    let G := v 3
    let G' := w 3
    obtainₛ Bad, read := ⟪t ∈ Scope | ¬ Js_mss_target_square_d(G, G', Idx, F, t)⟫
    have sBad := (read s).mpr ⟨hs, failed⟩
    obtain_dep ⟨t, tBad, least⟩ := lower.tree.order.ordinal.wellOrder.least Bad
      (fun i hi => archive.bounded i ((read i).mp hi).1) ⟨s, sBad⟩
    obtain ⟨tScope, tFails⟩ := (read t).mp tBad
    have ot := lower.tree.order.ordinal.mem (archive.bounded t tScope)
    have older j (hj : M.mem j Scope) (jt : M.mem j t) : Js_mss_target_square_d (v 3) (w 3) Idx F j := by
      apply Classical.byContradiction
      intro fails
      rcases least j ((read j).mpr ⟨hj, fails⟩) with same | tj
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) t ((Z.1.eq_of_same_members t j same).symm ▸ jt)
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) t (ot.transitive j jt t tj)
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ot (lower.tree.order.ordinal.mem lower.tree.last_root) with same | ta | atStage
    · exact tFails (squareAtRoot tScope (Or.inr same))
    · exact tFails (squareAtRoot tScope (Or.inl ta))
    · obtain_dep ⟨t', tt'⟩ := (idxDomain t).mp tScope
      obtain_dep ⟨k, tk⟩ := (copyDomain t).mp tScope
      have row := together t t' k tt' tk
      rcases archive.localRows t t' k atStage row with successor | ⟨C, limit⟩
      · exact tFails (js_mss_registry_add_target_l Z lower upper tScope idx idxDomain copies copyDomain
          indexEntry graphEntry typedProjection row successor older)
      · exact tFails (js_mss_registry_limit_target_l Z lower upper idx idxDomain copies
          indexEntry graphEntry together archive.typed row limit older)
  refine ⟨Idx, F, ⟨idx, idxDomain, copies, copyDomain, typedProjection, ?_⟩, indexEntry, graphEntry, together⟩
  intro i i' s s' f ii' ss' edge
  exact allTargets s ((idxDomain s).mpr ⟨s', ss'⟩) i i' s' f ii' ss' edge

/-- 将有界档案产生的阶段表交给 R126 的原枝极限复制。
    新极限图逐值回读同一档案中的上方编号和复制图。 -/
theoremₛ js_cover_downstairs_mss_native_limit_from_registry_l
    {ω a a' h h' b b' Δ s' Scope Archive d' Y' S' : M.Domain}
    {v w : Fin 11 → M.Domain} (degree : M.Domain)
    (lower : Js_cover_tree_row_d Z ω a h v) (upper : Js_cover_tree_row_d Z ω a' h' w)
    (limit : M.IsLimitOrdinal (v 0)) (branch : It_branch_d (v 0) (v 1) b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ) (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (v 9))
    (rootBound' : M.mem a' s') (limit' : M.IsLimitOrdinal s')
    (dropSteps' : ∀ r, M.mem r (w 9) → ∃ i, M.SuccessorOf r i)
    (branch' : ∀ i, M.mem i b' ↔ M.mem i s' ∧ Rd_entry_d i s' (w 1))
    (coverage' : It_limit_d (w 1) (w 2) (w 3) s')
    (upperRow : Rd_entry_d s' d' (w 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (archive : Js_cover_mss_stage_archive_d Z ω a Scope Archive v w)
    (inside : ∀ i, Js_phalanx_limit_index_d a b (v 1) (v 9) i → M.mem i Scope)
    (live : ∀ i j p, Js_phalanx_limit_index_d a b (v 1) (v 9) i →
      Js_cover_mss_archive_entry_d Archive i j p → Js_phalanx_limit_index_d a' b' (w 1) (w 9) j) :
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
      (∀ i j f u g x x' y y', M.mem i (v 0) → It_map_d Gnew i (v 0) f →
        Js_cover_mss_archive_entry_d Archive i j u → M.mem j s' → It_map_d (w 3) j s' g →
        Rd_entry_d x y f → Rd_entry_d x x' u → Rd_entry_d x' y' g → Rd_entry_d y y' k) ∧
      ∀ y y', Rd_entry_d y y' k ↔
        ∃ i j f u g x x', M.mem i (v 0) ∧ It_map_d Gnew i (v 0) f ∧
          Js_cover_mss_archive_entry_d Archive i j u ∧ M.mem j s' ∧ It_map_d (w 3) j s' g ∧
          Rd_entry_d x y f ∧ Rd_entry_d x x' u ∧ Rd_entry_d x' y' g := by
  obtain_dep ⟨Idx, F, copy, readIndex, readCopy, together⟩ :=
    js_cover_downstairs_mss_stage_registry_l Z lower upper archive
  have projectedLive i j (hi : Js_phalanx_limit_index_d a b (v 1) (v 9) i)
      (ij : Rd_entry_d i j Idx) : Js_phalanx_limit_index_d a' b' (w 1) (w 9) j := by
    obtain_dep ⟨p, entry⟩ := (readIndex i j).mp ij
    exact live i j p hi entry
  obtain_dep ⟨B, B', J, A, p, H, R, q, C, V, d, Y, S, e, r, P, P', k, α, Tnew, Qnew, Gnew, DegreeNew, id,
    readB, readB', readJ, system, quotient, classes, wf, collapse, bij, transitive, native, lim,
    cone, readP, upperCone, upperIncoming, copied, next, tree, maps, cover, lowerRow, readG,
    lowerIncoming, readK⟩ :=
    js_cover_downstairs_mss_native_limit_copy_l Z degree lower upper limit branch finite readDrop
      rootBound' limit' dropSteps' branch' coverage' upperRow target copy inside projectedLive
  refine ⟨B, B', J, A, p, H, R, q, C, V, d, Y, S, e, r, P, P', k, α, Tnew, Qnew, Gnew, DegreeNew, id,
    readB, readB', readJ, system, quotient, classes, wf, collapse, bij, transitive, native, lim,
    cone, readP, upperCone, upperIncoming, copied, next, tree, maps, cover, lowerRow, readG, lowerIncoming, ?_, ?_⟩
  · intro i j f u g x x' y y' hi lowerLeg entry hj upperLeg xy xx' x'y'
    exact (readK y y').mpr ⟨i, j, f, u, g, x, x', hi, lowerLeg, (readIndex i j).mpr ⟨u, entry⟩,
      (readCopy i u).mpr ⟨j, entry⟩, hj, upperLeg, xy, xx', x'y'⟩
  · intro y y'
    refine (readK y y').trans ⟨?_, ?_⟩
    · rintro ⟨i, j, f, u, g, x, x', hi, lowerLeg, ij, iu, hj, upperLeg, xy, xx', x'y'⟩
      exact ⟨i, j, f, u, g, x, x', hi, lowerLeg, together i j u ij iu, hj, upperLeg, xy, xx', x'y'⟩
    · rintro ⟨i, j, f, u, g, x, x', hi, lowerLeg, entry, hj, upperLeg, xy, xx', x'y'⟩
      exact ⟨i, j, f, u, g, x, x', hi, lowerLeg, (readIndex i j).mpr ⟨u, entry⟩,
        (readCopy i u).mpr ⟨j, entry⟩, hj, upperLeg, xy, xx', x'y'⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

