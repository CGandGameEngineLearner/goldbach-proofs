import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Push
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Cells of finitely many linear forms are disjoint unions of open simplicial cones

For the cited input `ERH.DeligneRibetInput` (`New/Congruences/FirstOrder/OddClasses.lean`), on the
elementary route of Shintani and Cassou-Noguès
(`erh/designs/formalisation-split-odd-class-inputs-erh-27.md`, prerequisite DR-3). This file is the
part of Shintani's cone decomposition that involves no number field.

Let `𝕜` be a linearly ordered field, `V` a `𝕜`-vector space and `l i : V →ₗ[𝕜] 𝕜`, `i : ι`, finitely
many linear forms with no common zero except `0`. A *cell* is the set of `x` with prescribed signs
of all `l i x`. The cells partition `V`.

* `New.OddPart.Arrangement.exists_simplicial_decomposition`: every cell is the disjoint union of
  finitely many open simplicial cones `openCone s = {∑ v ∈ s, c v • v | c v > 0}`, `s` a linearly
  independent finite set of vectors of the closed cell.
* `New.OddPart.Arrangement.exists_simplicial_decomposition_of_union`: the same for every set that
  is a union of cells.
* `New.OddPart.Arrangement.openCone_image_smul`, `linearIndepOn_image_smul`: an open cone does not
  change when its generators are multiplied by positive scalars.

The proof is by induction on the number of forms that do not vanish on the cell. Choose a point `p`
of the cell `F`. For `x ∈ F` let `t > 0` be the largest number with `x - t • p` in the closed cell:
then `x - t • p` lies in a cell `F'` on which strictly more forms vanish, and conversely
`F' + (0, ∞) • p ⊆ F` for every such `F'`; so `F` is the disjoint union of the sets
`F' + (0, ∞) • p`, and a decomposition of `F'` into cones on `s` gives the cones on `insert p s`.
No topology and no dimension theory is used; in particular the argument works over `ℚ`, which is
the case needed (points of a totally real field).
-/

open Finset

namespace New.OddPart.Arrangement

variable {𝕜 V ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The cell of the forms `l` with sign vector `ε`: all `x` with `sign (l i x) = ε i`. -/
def cell (l : ι → V →ₗ[𝕜] 𝕜) (ε : ι → SignType) : Set V :=
  {x | ∀ i, SignType.sign (l i x) = ε i}

/-- The closed cell: every form either has the prescribed sign or vanishes. -/
def closedCell (l : ι → V →ₗ[𝕜] 𝕜) (ε : ι → SignType) : Set V :=
  {x | ∀ i, SignType.sign (l i x) = ε i ∨ l i x = 0}

/-- The open cone on a finite set of vectors: all combinations with positive coefficients. The
open cone on the empty set is `{0}`. -/
def openCone (𝕜 : Type*) {V : Type*} [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (s : Finset V) : Set V :=
  {x | ∃ c : V → 𝕜, (∀ v ∈ s, 0 < c v) ∧ x = ∑ v ∈ s, c v • v}

/-- `ε'` is a face of `ε`: it agrees with `ε` wherever it is not zero. -/
def IsFace (ε' ε : ι → SignType) : Prop := ∀ i, ε' i = ε i ∨ ε' i = 0

lemma cell_subset_closedCell (l : ι → V →ₗ[𝕜] 𝕜) (ε : ι → SignType) :
    cell l ε ⊆ closedCell l ε := fun _ hx i ↦ Or.inl (hx i)

lemma closedCell_mono (l : ι → V →ₗ[𝕜] 𝕜) {ε' ε : ι → SignType} (h : IsFace ε' ε) :
    closedCell l ε' ⊆ closedCell l ε := by
  intro x hx i
  rcases hx i with h1 | h1
  · rcases h i with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (sign_eq_zero_iff.1 (h1.trans h2))
  · exact Or.inr h1

lemma eq_of_mem_cell {l : ι → V →ₗ[𝕜] 𝕜} {ε ε' : ι → SignType} {x : V} (h : x ∈ cell l ε)
    (h' : x ∈ cell l ε') : ε = ε' :=
  funext fun i ↦ (h i).symm.trans (h' i)

@[simp]
lemma openCone_empty : openCone 𝕜 (∅ : Finset V) = {0} := by
  ext x
  simp [openCone]

lemma mem_openCone_insert [DecidableEq V] {s : Finset V} {p : V} (hp : p ∉ s) {x : V} :
    x ∈ openCone 𝕜 (insert p s) ↔ ∃ y ∈ openCone 𝕜 s, ∃ t : 𝕜, 0 < t ∧ x = y + t • p := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨∑ v ∈ s, c v • v, ⟨c, fun v hv ↦ hc v (mem_insert_of_mem hv), rfl⟩, c p,
      hc p (mem_insert_self p s), ?_⟩
    rw [sum_insert hp, add_comm]
  · rintro ⟨y, ⟨c, hc, rfl⟩, t, ht, rfl⟩
    refine ⟨Function.update c p t, fun v hv ↦ ?_, ?_⟩
    · rcases mem_insert.1 hv with rfl | hv
      · simpa using ht
      · rw [Function.update_of_ne (fun h ↦ hp (by rw [← h]; exact hv))]
        exact hc v hv
    · rw [sum_insert hp, Function.update_self, add_comm]
      congr 1
      refine sum_congr rfl fun v hv ↦ ?_
      rw [Function.update_of_ne (fun h ↦ hp (by rw [← h]; exact hv))]

variable [IsStrictOrderedRing 𝕜]

/-- If `a` has the sign of `b` or vanishes, then `a + t * b` has the sign of `b` for `t > 0`. -/
lemma sign_add_mul_eq {a b t : 𝕜} (ht : 0 < t)
    (h : SignType.sign a = SignType.sign b ∨ a = 0) :
    SignType.sign (a + t * b) = SignType.sign b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have ha : a ≤ 0 := by
      rcases h with h | rfl
      · exact (sign_eq_neg_one_iff.1 (h.trans (sign_neg hb))).le
      · exact le_rfl
    rw [sign_neg hb, sign_neg]
    have : t * b < 0 := mul_neg_of_pos_of_neg ht hb
    linarith
  · have ha : a = 0 := by
      rcases h with h | rfl
      · exact sign_eq_zero_iff.1 (h.trans sign_zero)
      · rfl
    simp [ha]
  · have ha : 0 ≤ a := by
      rcases h with h | rfl
      · exact (sign_eq_one_iff.1 (h.trans (sign_pos hb))).le
      · exact le_rfl
    rw [sign_pos hb, sign_pos]
    have : 0 < t * b := mul_pos ht hb
    linarith

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Rescaling the generators by nonzero scalars keeps them linearly independent, and distinct. -/
lemma linearIndepOn_image_smul [DecidableEq V] {s : Finset V}
    (hs : LinearIndepOn 𝕜 id (s : Set V)) {n : V → 𝕜} (hn : ∀ v ∈ s, n v ≠ 0) :
    LinearIndepOn 𝕜 id ((s.image fun v ↦ n v • v : Finset V) : Set V) ∧
      Set.InjOn (fun v ↦ n v • v) (s : Set V) := by
  have h1 : LinearIndepOn 𝕜 (fun v ↦ n v • v) (s : Set V) := by
    have h := LinearIndependent.units_smul hs
      (fun v : (s : Set V) ↦ Units.mk0 (n v) (hn v v.2))
    exact h
  refine ⟨?_, h1.injOn⟩
  rw [coe_image]
  exact h1.id_image

/-- Rescaling the generators by positive scalars does not change an open cone. -/
lemma openCone_image_smul [DecidableEq V] {s : Finset V} {n : V → 𝕜} (hn : ∀ v ∈ s, 0 < n v)
    (hinj : Set.InjOn (fun v ↦ n v • v) (s : Set V)) :
    openCone 𝕜 (s.image fun v ↦ n v • v) = openCone 𝕜 s := by
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun v ↦ c (n v • v) * n v,
      fun v hv ↦ mul_pos (hc _ (mem_image_of_mem _ hv)) (hn v hv), ?_⟩
    rw [sum_image hinj]
    exact sum_congr rfl fun v _ ↦ by rw [mul_smul]
  · rintro ⟨c, hc, rfl⟩
    have hinv : ∀ v ∈ s, Function.invFunOn (fun v ↦ n v • v) (s : Set V) (n v • v) = v :=
      fun v hv ↦ hinj.leftInvOn_invFunOn (mem_coe.2 hv)
    refine ⟨fun v' ↦ c (Function.invFunOn (fun v ↦ n v • v) (s : Set V) v') /
      n (Function.invFunOn (fun v ↦ n v • v) (s : Set V) v'), fun v' hv' ↦ ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hv'
      simp only [hinv v hv]
      exact div_pos (hc v hv) (hn v hv)
    · rw [sum_image hinj]
      refine sum_congr rfl fun v hv ↦ ?_
      simp only [hinv v hv]
      rw [smul_smul, div_mul_cancel₀ _ (hn v hv).ne']

/-- Moving from a face into the cell: `F' + (0, ∞) • p ⊆ F` for `p ∈ F` and `F'` a face of `F`. -/
lemma add_smul_mem_cell {l : ι → V →ₗ[𝕜] 𝕜} {ε' ε : ι → SignType} (h : IsFace ε' ε) {p y : V}
    (hp : p ∈ cell l ε) (hy : y ∈ cell l ε') {t : 𝕜} (ht : 0 < t) : y + t • p ∈ cell l ε := by
  intro i
  rw [map_add, map_smul, smul_eq_mul, ← hp i]
  refine sign_add_mul_eq ht ?_
  rcases h i with h1 | h1
  · exact Or.inl ((hy i).trans (h1.trans (hp i).symm))
  · exact Or.inr (sign_eq_zero_iff.1 ((hy i).trans h1))

/-- Moving from the cell to its boundary along `p`: every `x` of a cell `F` on which some form
does not vanish is `y + t • p` with `t > 0` and `y` in a proper face of `F`. -/
lemma exists_sub_smul_mem_face [Fintype ι] {l : ι → V →ₗ[𝕜] 𝕜} {ε : ι → SignType}
    (hε : ∃ i, ε i ≠ 0) {p x : V} (hp : p ∈ cell l ε) (hx : x ∈ cell l ε) :
    ∃ t : 𝕜, 0 < t ∧ ∃ ε' : ι → SignType, IsFace ε' ε ∧ ε' ≠ ε ∧ x - t • p ∈ cell l ε' := by
  classical
  obtain ⟨j, hj⟩ := hε
  have hne : (univ.filter fun i ↦ ε i ≠ 0).Nonempty := ⟨j, by simp [hj]⟩
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image _ (fun i ↦ l i x / l i p) hne
  have hi₀' : ε i₀ ≠ 0 := (mem_filter.1 hi₀).2
  -- on a form that does not vanish on the cell, `l i x / l i p > 0`
  have hpos : ∀ i, ε i ≠ 0 → l i p ≠ 0 ∧ 0 < l i x / l i p := by
    intro i hi
    have hp0 : l i p ≠ 0 := fun h0 ↦ hi ((hp i).symm.trans (sign_eq_zero_iff.2 h0))
    refine ⟨hp0, ?_⟩
    rcases lt_or_gt_of_ne hp0 with hneg | hpos
    · have : l i x < 0 := sign_eq_neg_one_iff.1 ((hx i).trans ((hp i).symm.trans (sign_neg hneg)))
      exact div_pos_of_neg_of_neg this hneg
    · have : 0 < l i x := sign_eq_one_iff.1 ((hx i).trans ((hp i).symm.trans (sign_pos hpos)))
      exact div_pos this hpos
  set t : 𝕜 := l i₀ x / l i₀ p with ht
  refine ⟨t, (hpos i₀ hi₀').2, fun i ↦ SignType.sign (l i (x - t • p)), fun i ↦ ?_, ?_,
    fun i ↦ rfl⟩
  · by_cases hi : ε i = 0
    · right
      have h1 : l i x = 0 := sign_eq_zero_iff.1 ((hx i).trans hi)
      have h2 : l i p = 0 := sign_eq_zero_iff.1 ((hp i).trans hi)
      simp [h1, h2]
    · have h : l i (x - t • p) = (l i x / l i p - t) * l i p := by
        rw [map_sub, map_smul, smul_eq_mul, sub_mul, div_mul_cancel₀ _ (hpos i hi).1]
      have hge : 0 ≤ l i x / l i p - t := sub_nonneg.2 (hmin i (by simp [hi]))
      rcases hge.eq_or_lt with h0 | h0
      · right
        simp only
        rw [h, ← h0, zero_mul, sign_zero]
      · left
        simp only
        rw [h, sign_mul, sign_pos h0, one_mul, hp i]
  · intro h
    have h1 : SignType.sign (l i₀ (x - t • p)) = ε i₀ := congrFun h i₀
    have h2 : l i₀ (x - t • p) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ (hpos i₀ hi₀').1, sub_self]
    exact hi₀' (h1.symm.trans (sign_eq_zero_iff.2 h2))

/-- **Every cell is a disjoint union of open simplicial cones.** For finitely many linear forms
with no common zero but `0`, each cell is the disjoint union of the open cones on finitely many
linearly independent finite sets of vectors of the closed cell. -/
theorem exists_simplicial_decomposition [Fintype ι] (l : ι → V →ₗ[𝕜] 𝕜)
    (hl : ∀ x : V, (∀ i, l i x = 0) → x = 0) (ε : ι → SignType) :
    ∃ T : Finset (Finset V),
      (∀ s ∈ T, LinearIndepOn 𝕜 id (s : Set V)) ∧
      (∀ s ∈ T, ∀ v ∈ s, v ∈ closedCell l ε) ∧
      (∀ s ∈ T, openCone 𝕜 s ⊆ cell l ε) ∧
      ∀ x ∈ cell l ε, ∃! s, s ∈ T ∧ x ∈ openCone 𝕜 s := by
  classical
  induction hn : #(univ.filter fun i ↦ ε i ≠ 0) using Nat.strong_induction_on generalizing ε with
  | _ n ih =>
  subst hn
  -- an empty cell
  by_cases hempty : cell l ε = ∅
  · exact ⟨∅, by simp, by simp, by simp, by simp [hempty]⟩
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 hempty
  -- the cell `{0}`
  by_cases hε : ∀ i, ε i = 0
  · have hcell : cell l ε = {0} := by
      ext x
      refine ⟨fun hx ↦ hl x fun i ↦ sign_eq_zero_iff.1 ((hx i).trans (hε i)), ?_⟩
      rintro rfl i
      simp [hε i]
    refine ⟨{∅}, ?_, by simp, by simp [hcell], fun x hx ↦ ⟨∅, by simpa [hcell] using hx, ?_⟩⟩
    · intro s hs
      rw [mem_singleton.1 hs, coe_empty]
      exact linearIndepOn_empty 𝕜 id
    · rintro s ⟨hs, -⟩
      exact mem_singleton.1 hs
  push Not at hε
  -- the proper faces, each with its decomposition
  have hlt : ∀ ε' : ι → SignType, IsFace ε' ε → ε' ≠ ε →
      #(univ.filter fun i ↦ ε' i ≠ 0) < #(univ.filter fun i ↦ ε i ≠ 0) := by
    intro ε' hface hne
    refine card_lt_card ⟨fun i hi ↦ ?_, fun hsub ↦ hne (funext fun i ↦ ?_)⟩
    · have hi' : ε' i ≠ 0 := (mem_filter.1 hi).2
      rcases hface i with h | h
      · simpa [h] using hi'
      · exact absurd h hi'
    · rcases hface i with h | h
      · exact h
      · by_contra hcon
        have : i ∈ univ.filter fun i ↦ ε i ≠ 0 := by
          simp only [mem_filter, mem_univ, true_and]
          intro h0
          exact hcon (h.trans h0.symm)
        exact (mem_filter.1 (hsub this)).2 h
  have hdec : ∀ ε' : ι → SignType, ∃ T : Finset (Finset V), IsFace ε' ε → ε' ≠ ε →
      (∀ s ∈ T, LinearIndepOn 𝕜 id (s : Set V)) ∧
      (∀ s ∈ T, ∀ v ∈ s, v ∈ closedCell l ε') ∧
      (∀ s ∈ T, openCone 𝕜 s ⊆ cell l ε') ∧
      ∀ x ∈ cell l ε', ∃! s, s ∈ T ∧ x ∈ openCone 𝕜 s := by
    intro ε'
    by_cases h : IsFace ε' ε ∧ ε' ≠ ε
    · obtain ⟨T, hT⟩ := ih _ (hlt ε' h.1 h.2) ε' rfl
      exact ⟨T, fun _ _ ↦ hT⟩
    · exact ⟨∅, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose T' hT' using hdec
  -- `p` is outside the span of each cone of a proper face
  have hspan : ∀ ε', IsFace ε' ε → ε' ≠ ε → ∀ s ∈ T' ε',
      p ∉ Submodule.span 𝕜 ((s : Set V)) := by
    intro ε' hface hne s hs hmem
    obtain ⟨i₁, hi₁⟩ : ∃ i, ε' i ≠ ε i := by
      by_contra hcon
      push Not at hcon
      exact hne (funext hcon)
    have hi₁0 : ε' i₁ = 0 := (hface i₁).resolve_left hi₁
    have hle : Submodule.span 𝕜 ((s : Set V)) ≤ LinearMap.ker (l i₁) := by
      refine Submodule.span_le.2 fun v hv ↦ ?_
      rcases (hT' ε' hface hne).2.1 s hs v hv i₁ with h | h
      · exact sign_eq_zero_iff.1 (h.trans hi₁0)
      · exact h
    have h0 : l i₁ p = 0 := hle hmem
    exact hi₁ (hi₁0.trans ((sign_eq_zero_iff.2 h0).symm.trans (hp i₁)))
  have hnotin : ∀ ε', IsFace ε' ε → ε' ≠ ε → ∀ s ∈ T' ε', p ∉ s :=
    fun ε' hface hne s hs hps ↦ hspan ε' hface hne s hs (Submodule.subset_span hps)
  let E : Finset (ι → SignType) := univ.filter fun ε' ↦ IsFace ε' ε ∧ ε' ≠ ε
  refine ⟨E.biUnion fun ε' ↦ (T' ε').image (insert p), ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨ε', hε', hs⟩ := mem_biUnion.1 hs
    obtain ⟨hface, hne⟩ := (mem_filter.1 hε').2
    obtain ⟨s₀, hs₀, rfl⟩ := mem_image.1 hs
    rw [coe_insert]
    refine ((hT' ε' hface hne).1 s₀ hs₀).insert ?_
    simpa using hspan ε' hface hne s₀ hs₀
  · intro s hs v hv
    obtain ⟨ε', hε', hs⟩ := mem_biUnion.1 hs
    obtain ⟨hface, hne⟩ := (mem_filter.1 hε').2
    obtain ⟨s₀, hs₀, rfl⟩ := mem_image.1 hs
    rcases mem_insert.1 hv with rfl | hv
    · exact cell_subset_closedCell l ε hp
    · exact closedCell_mono l hface ((hT' ε' hface hne).2.1 s₀ hs₀ v hv)
  · intro s hs x hx
    obtain ⟨ε', hε', hs⟩ := mem_biUnion.1 hs
    obtain ⟨hface, hne⟩ := (mem_filter.1 hε').2
    obtain ⟨s₀, hs₀, rfl⟩ := mem_image.1 hs
    obtain ⟨y, hy, t, ht, rfl⟩ := (mem_openCone_insert (hnotin ε' hface hne s₀ hs₀)).1 hx
    exact add_smul_mem_cell hface hp ((hT' ε' hface hne).2.2.1 s₀ hs₀ hy) ht
  · intro x hx
    obtain ⟨t, ht, ε', hface, hne, hy⟩ := exists_sub_smul_mem_face hε hp hx
    obtain ⟨s₀, ⟨hs₀, hys₀⟩, -⟩ := (hT' ε' hface hne).2.2.2 _ hy
    have hE : ε' ∈ E := mem_filter.2 ⟨mem_univ _, hface, hne⟩
    refine ⟨insert p s₀, ⟨mem_biUnion.2 ⟨ε', hE, mem_image_of_mem _ hs₀⟩,
      (mem_openCone_insert (hnotin ε' hface hne s₀ hs₀)).2 ⟨_, hys₀, t, ht, by simp⟩⟩, ?_⟩
    -- uniqueness
    rintro s ⟨hs, hxs⟩
    obtain ⟨ε'', hε'', hs⟩ := mem_biUnion.1 hs
    obtain ⟨hface', hne'⟩ := (mem_filter.1 hε'').2
    obtain ⟨s₁, hs₁, rfl⟩ := mem_image.1 hs
    obtain ⟨y', hy', t', ht', hx'⟩ := (mem_openCone_insert (hnotin ε'' hface' hne' s₁ hs₁)).1 hxs
    have hy'c : y' ∈ cell l ε'' := (hT' ε'' hface' hne').2.2.1 s₁ hs₁ hy'
    -- the two parameters agree: otherwise one of the two boundary points would lie in the cell
    have htt : t' = t := by
      rcases lt_trichotomy t' t with hlt' | heq | hlt'
      · exfalso
        have : y' = (x - t • p) + (t - t') • p := by rw [hx']; module
        have hmem : y' ∈ cell l ε := this ▸ add_smul_mem_cell hface hp hy (sub_pos.2 hlt')
        exact hne' (eq_of_mem_cell hy'c hmem)
      · exact heq
      · exfalso
        have : x - t • p = y' + (t' - t) • p := by rw [hx']; module
        have hmem : x - t • p ∈ cell l ε := this ▸ add_smul_mem_cell hface' hp hy'c (sub_pos.2 hlt')
        exact hne (eq_of_mem_cell hy hmem)
    have hyy : y' = x - t • p := by rw [hx', htt]; module
    have hεε : ε'' = ε' := eq_of_mem_cell hy'c (hyy ▸ hy)
    subst hεε
    have : s₁ = s₀ := ((hT' ε'' hface hne).2.2.2 _ hy).unique ⟨hs₁, hyy ▸ hy'⟩ ⟨hs₀, hys₀⟩
    rw [this]

/-- **Unions of cells are disjoint unions of open simplicial cones.** If membership of `D` depends
only on the signs of the forms, then `D` is the disjoint union of finitely many open simplicial
cones, each generator lying in the closure of a cell contained in `D`. -/
theorem exists_simplicial_decomposition_of_union [Fintype ι] (l : ι → V →ₗ[𝕜] 𝕜)
    (hl : ∀ x : V, (∀ i, l i x = 0) → x = 0) (D : Set V)
    (hD : ∀ x y : V, (∀ i, SignType.sign (l i x) = SignType.sign (l i y)) → x ∈ D → y ∈ D) :
    ∃ T : Finset (Finset V),
      (∀ s ∈ T, LinearIndepOn 𝕜 id (s : Set V)) ∧
      (∀ s ∈ T, ∀ v ∈ s, ∃ x ∈ D, ∀ i, SignType.sign (l i v) = SignType.sign (l i x) ∨ l i v = 0) ∧
      (∀ s ∈ T, openCone 𝕜 s ⊆ D) ∧
      ∀ x ∈ D, ∃! s, s ∈ T ∧ x ∈ openCone 𝕜 s := by
  classical
  choose T' hT' using exists_simplicial_decomposition l hl
  let E : Finset (ι → SignType) := univ.filter fun ε ↦ ∃ x ∈ D, x ∈ cell l ε
  have hsub : ∀ ε ∈ E, cell l ε ⊆ D := by
    intro ε hε y hy
    obtain ⟨x, hxD, hx⟩ := (mem_filter.1 hε).2
    exact hD x y (fun i ↦ (hx i).trans (hy i).symm) hxD
  refine ⟨E.biUnion T', ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨ε, -, hs⟩ := mem_biUnion.1 hs
    exact (hT' ε).1 s hs
  · intro s hs v hv
    obtain ⟨ε, hε, hs⟩ := mem_biUnion.1 hs
    obtain ⟨x, hxD, hx⟩ := (mem_filter.1 hε).2
    refine ⟨x, hxD, fun i ↦ ?_⟩
    rcases (hT' ε).2.1 s hs v hv i with h | h
    · exact Or.inl (h.trans (hx i).symm)
    · exact Or.inr h
  · intro s hs
    obtain ⟨ε, hε, hs⟩ := mem_biUnion.1 hs
    exact ((hT' ε).2.2.1 s hs).trans (hsub ε hε)
  · intro x hx
    have hxc : x ∈ cell l (fun i ↦ SignType.sign (l i x)) := fun i ↦ rfl
    have hE : (fun i ↦ SignType.sign (l i x)) ∈ E := mem_filter.2 ⟨mem_univ _, x, hx, hxc⟩
    obtain ⟨s, ⟨hs, hxs⟩, huniq⟩ := (hT' _).2.2.2 x hxc
    refine ⟨s, ⟨mem_biUnion.2 ⟨_, hE, hs⟩, hxs⟩, ?_⟩
    rintro s' ⟨hs', hxs'⟩
    obtain ⟨ε, -, hs'⟩ := mem_biUnion.1 hs'
    have : ε = fun i ↦ SignType.sign (l i x) := eq_of_mem_cell ((hT' ε).2.2.1 s' hs' hxs') hxc
    subst this
    exact huniq s' ⟨hs', hxs'⟩

end New.OddPart.Arrangement
