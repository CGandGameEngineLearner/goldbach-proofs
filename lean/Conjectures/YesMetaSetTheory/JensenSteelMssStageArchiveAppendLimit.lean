import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CoverCriticalDownstairsMssStageRegistry

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
  YesMetaZFC.SetTheory.InnerModel.NoWoodin YesMetaZFC.SetTheory.Internal
  YesMetaZFC.SetTheory.LargeCardinal Definitional.Project

namespace Conjectures.YesMetaSetTheory.JensenSteelMssStageArchiveAppendLimit

universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

theorem appendArchiveRow
    {ω a Scope Scope' A s s' k code : M.Domain} {v w : Fin 11 → M.Domain}
    (archive : Js_cover_mss_stage_archive_d Z ω a Scope A v w)
    (scopeRead : ∀ i, M.mem i Scope' ↔ M.mem i Scope ∨ i = s)
    (fresh : ¬ M.mem s Scope)
    (newAboveOld : ∀ t, M.mem t Scope → ¬ M.mem s t)
    (stageBound : M.mem s (v 0))
    (pair : KPair_d M code s' k)
    (typed : ∃ c X R d Y S, Rd_entry_d s c (v 2) ∧ Rd_entry_d s' d (w 2) ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y k)
    (localRow : Js_cover_mss_successor_registry_row_d Z ω A s s' k v w ∨
      ∃ C, Js_cover_mss_limit_registry_row_d Scope A C s s' k v w) :
    ∃ A', Js_cover_mss_stage_archive_d Z ω a Scope' A' v w ∧
      ∀ i j p, Js_cover_mss_archive_entry_d A' i j p ↔
        Js_cover_mss_archive_entry_d A i j p ∨ i = s ∧ j = s' ∧ p = k := by
  let Kp := ZF.modelsKP Z
  let I := kp_pair_l Kp
  obtain_dep ⟨A', function', read'⟩ := it_move_push_l Kp archive.function
    (by
      intro x old
      exact fresh ((archive.domain s).mpr ⟨x, old⟩)) (p := code)

  have liftEntry {i j p : M.Domain}
      (entry : Js_cover_mss_archive_entry_d A i j p) :
      Js_cover_mss_archive_entry_d A' i j p := by
    obtain_dep ⟨row, old, pairing⟩ := entry
    exact ⟨row, (read' i row).mpr (Or.inl old), pairing⟩

  have readEntry i j p : Js_cover_mss_archive_entry_d A' i j p ↔
      Js_cover_mss_archive_entry_d A i j p ∨ i = s ∧ j = s' ∧ p = k := by
    constructor
    · rintro ⟨row, edge, pairing⟩
      rcases (read' i row).mp edge with old | ⟨rfl, rfl⟩
      · exact Or.inl ⟨row, old, pairing⟩
      · exact Or.inr ⟨rfl, kpair_injective_l M pairing pair⟩
    · rintro (old | ⟨rfl, rfl, rfl⟩)
      · exact liftEntry old
      · exact ⟨code, (read' _ code).mpr (Or.inr ⟨rfl, rfl⟩), pair⟩

  have domain' : M.IsDomainOf I Scope' A' := by
    intro i
    constructor
    · intro inside
      rcases (scopeRead i).mp inside with old | same
      · obtain_dep ⟨row, edge⟩ := (archive.domain i).mp old
        exact ⟨row, (read' i row).mpr (Or.inl edge)⟩
      · subst i
        exact ⟨code, (read' s code).mpr (Or.inr ⟨rfl, rfl⟩)⟩
    · rintro ⟨row, edge⟩
      rcases (read' i row).mp edge with old | added
      · exact (scopeRead i).mpr (Or.inl ((archive.domain i).mpr ⟨row, old⟩))
      · rcases added with ⟨rfl, rfl⟩
        exact (scopeRead i).mpr (Or.inr rfl)

  have layout' : ∀ i row, Rd_entry_d i row A' → ∃ j p, KPair_d M row j p := by
    intro i row edge
    rcases (read' i row).mp edge with old | added
    · exact archive.layout i row old
    · rcases added with ⟨rfl, rfl⟩
      exact ⟨s', k, pair⟩

  have typed' : Js_cover_mss_archive_typed_d Z ω A' v w := by
    intro i j p entry
    obtain_dep ⟨row, edge, pairing⟩ := entry
    rcases (read' i row).mp edge with old | added
    · exact archive.typed i j p ⟨row, old, pairing⟩
    · rcases added with ⟨rfl, rfl⟩
      have same := kpair_injective_l M pairing pair
      rcases same with ⟨rfl, rfl⟩
      exact typed

  have liftSuccessor {i i' q : M.Domain}
      (row : Js_cover_mss_successor_registry_row_d Z ω A i i' q v w) :
      Js_cover_mss_successor_registry_row_d Z ω A' i i' q v w := by
    rcases row with ⟨β, β', π, j, j', c, X, R, c', X', R', d, Y, S, d', Y', S',
      predRow, pred, left, right, leftRoot, rightRoot, leftTip, rightTip,
      rootModel, rootModel', tipModel, tipModel', leftArrow, rightArrow, tipCopy, square⟩
    exact ⟨β, β', π, j, j', c, X, R, c', X', R', d, Y, S, d', Y', S',
      liftEntry predRow, pred, left, right, leftRoot, rightRoot, leftTip, rightTip,
      rootModel, rootModel', tipModel, tipModel', leftArrow, rightArrow, tipCopy, square⟩

  have liftLimit {i i' q C : M.Domain} (newNotEarlier : ¬ M.mem s i)
      (row : Js_cover_mss_limit_registry_row_d Scope A C i i' q v w) :
      Js_cover_mss_limit_registry_row_d Scope' A' C i i' q v w := by
    constructor
    · intro t f inScope' before edge
      rcases (scopeRead t).mp inScope' with inScope | same
      · obtain_dep ⟨u, u', p, leg, f₀, g₀, uC, tu, us, u's, oldEntry, tf₀, ug, u'g⟩ :=
          row.anchor t f inScope before edge
        exact ⟨u, u', p, leg, f₀, g₀, uC, tu, us, u's,
          liftEntry oldEntry, tf₀, ug, u'g⟩
      · subst t
        exact False.elim (newNotEarlier before)
    · intro t t' p f₀ g₀ x x' y y' tC ts t's entry tf₀ g₀' xy xx' x'y'
      rcases (readEntry t t' p).mp entry with old | ⟨same, _⟩
      · exact row.commute t t' p f₀ g₀ x x' y y' tC ts t's old tf₀ g₀' xy xx' x'y'
      · exact False.elim (newNotEarlier (same ▸ ts))

  have localRows' : ∀ i i' q, M.mem a i →
      Js_cover_mss_archive_entry_d A' i i' q →
      Js_cover_mss_successor_registry_row_d Z ω A' i i' q v w ∨
        ∃ C, Js_cover_mss_limit_registry_row_d Scope' A' C i i' q v w := by
    intro i i' q root entry
    obtain_dep ⟨rowCode, edge, pairing⟩ := entry
    rcases (read' i rowCode).mp edge with old | added
    · rcases archive.localRows i i' q root ⟨rowCode, old, pairing⟩ with
        successorRow | ⟨C, limitRow⟩
      · exact Or.inl (liftSuccessor successorRow)
      · refine Or.inr ⟨C, ?_⟩
        have targetScope := (archive.domain i).mpr ⟨rowCode, old⟩
        exact liftLimit (newAboveOld i targetScope) limitRow
    · rcases added with ⟨rfl, rfl⟩
      have same := kpair_injective_l M pairing pair
      rcases same with ⟨rfl, rfl⟩
      rcases localRow with successor | ⟨C, limitRow⟩
      · exact Or.inl (liftSuccessor successor)
      · exact Or.inr ⟨C, liftLimit (KP.mem_irrefl_d Kp _) limitRow⟩

  refine ⟨A', ⟨?_, function', domain', layout', typed', localRows'⟩, readEntry⟩
  intro i inside
  rcases (scopeRead i).mp inside with old | same
  · exact archive.bounded i old
  · subst i
    exact stageBound

end Conjectures.YesMetaSetTheory.JensenSteelMssStageArchiveAppendLimit

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
  YesMetaZFC.SetTheory.InnerModel.NoWoodin YesMetaZFC.SetTheory.Internal
  YesMetaZFC.SetTheory.LargeCardinal Definitional.Project

theorem Conjectures.YesMetaSetTheory.JensenSteelMssStageArchiveAppendLimit : (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω a a' h h' Scope A s s' k d Y S d' Y' S' : M.Domain}
    {v w : Fin 11 → M.Domain}
    (lower : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_row_d Z ω a h v)
    (upper : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_row_d Z ω a' h' w)
    (archive : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_mss_stage_archive_d Z ω a Scope A v w)
    (below : M.MemberSubset Scope s)
    (stageBound : M.mem s (v 0)) (root : M.mem a s) (limit : M.IsLimitOrdinal s)
    (dropSteps : ∀ r, M.mem r (v 9) → ∃ i, M.SuccessorOf r i)
    (finiteDrops : ∃ Δ, YesMetaZFC.SetTheory.Finite_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω Δ ∧
      ∀ i, M.mem i Δ ↔ M.mem i s ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i s (v 1) ∧ M.mem i (v 9))
    (coverage : YesMetaZFC.SetTheory.LargeCardinal.It_limit_d (v 1) (v 2) (v 3) s)
    (lowerRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s d (v 2)) (upperRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s' d' (w 2))
    (source : YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d Y S) (target : YesMetaZFC.SetTheory.Internal.Smdl_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d' Y' S')
    (copy : YesMetaZFC.SetTheory.Internal.Smap_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω d d' Y Y' k)
    (live : ∀ t f, M.mem t s →
      YesMetaZFC.SetTheory.LargeCardinal.It_map_d (v 3) t s f →
      ∃ t' p g, M.mem t' s' ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_mss_archive_entry_d A t t' p ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_map_d (w 3) t' s' g)
    (square : ∀ t t' p f g x x' y y', M.mem t s → M.mem t' s' →
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_mss_archive_entry_d A t t' p →
      YesMetaZFC.SetTheory.LargeCardinal.It_map_d (v 3) t s f →
      YesMetaZFC.SetTheory.LargeCardinal.It_map_d (w 3) t' s' g →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x' p →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x' y' g →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y y' k),
    ∃ Scope' A' Idx F,
      (∀ i, M.mem i Scope' ↔ M.mem i Scope ∨ i = s) ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_mss_stage_archive_d Z ω a Scope' A' v w ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_mss_stage_copies_d Z ω Scope' (v 2) (v 3) (w 2) (w 3) Idx F ∧
      (∀ i j p, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_mss_archive_entry_d A' i j p ↔
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_mss_archive_entry_d A i j p ∨ i = s ∧ j = s' ∧ p = k) ∧
      (∀ i j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j Idx ↔ ∃ p, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_mss_archive_entry_d A' i j p) ∧
      (∀ i p, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p F ↔ ∃ j, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_mss_archive_entry_d A' i j p) ∧
      ∀ i j p, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j Idx →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p F →
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_mss_archive_entry_d A' i j p) := by
  intro M Z ω a a' h h' Scope A s s' k d Y S d' Y' S' v w
    lower upper archive below stageBound root limit dropSteps finiteDrops coverage
    lowerRow upperRow source target copy live square
  let Kp := ZF.modelsKP Z
  let I := kp_pair_l Kp
  let α := v 0
  obtainₛ Scope', readScope := ⟪i ∈ α | i ∈ Scope ∨ i = s⟫
  have scopeRead i : M.mem i Scope' ↔ M.mem i Scope ∨ i = s := by
    refine (readScope i).trans ⟨And.right, ?_⟩
    rintro (old | rfl)
    · exact ⟨archive.bounded i old, Or.inl old⟩
    · exact ⟨stageBound, Or.inr rfl⟩
  have fresh : ¬ M.mem s Scope := fun old => KP.mem_irrefl_d Kp s (below s old)
  have newAboveOld i (old : M.mem i Scope) : ¬ M.mem s i :=
    fun earlier => KP.mem_irrefl_d Kp s (limit.1.transitive i (below i old) s earlier)
  obtain_dep ⟨C, row⟩ := js_cover_downstairs_mss_limit_row_from_tail_l Z
    lower (Scope := Scope) stageBound root limit dropSteps finiteDrops coverage lowerRow source live square
  obtain_dep ⟨code, pair⟩ := I.total s' k
  obtain_dep ⟨A', extended, readEntry⟩ := Conjectures.YesMetaSetTheory.JensenSteelMssStageArchiveAppendLimit.appendArchiveRow Z
    archive scopeRead fresh newAboveOld stageBound pair
    ⟨d, Y, S, d', Y', S', lowerRow, upperRow, source.1, target, copy⟩ (Or.inr ⟨C, row⟩)
  obtain_dep ⟨Idx, F, copies, indexRead, copyRead, together⟩ :=
    js_cover_downstairs_mss_stage_registry_l Z lower upper extended
  exact ⟨Scope', A', Idx, F, scopeRead, extended, copies, readEntry, indexRead, copyRead, together⟩
