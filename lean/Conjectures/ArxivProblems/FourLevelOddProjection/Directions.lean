import Mathlib
import Conjectures.ArxivProblems.FourLevelOddProjection.Scalar

/-! Projections of finite real configurations on a connected space of directions. -/
namespace LayerParity

open Finset
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X Y : Finset E}

def project (X : Finset E) (v : E) := X.image (fun p => inner ℝ p v)

theorem project_ne (hX : X.Nonempty) (v : E) : (project X v).Nonempty :=
  hX.image _

def support (X : Finset E) (hX : X.Nonempty) (v : E) : ℝ :=
  (project X v).max' (project_ne hX v)

theorem support_mem (hX : X.Nonempty) (v : E) : support X hX v ∈ project X v :=
  max'_mem _ _

theorem le_support (hX : X.Nonempty) (v : E) : ∀ x ∈ project X v, x ≤ support X hX v :=
  fun x h => le_max' _ x h

theorem support_neg (hX : X.Nonempty) (v : E) :
    -support X hX v ≤ support X hX (-v) := by
  obtain ⟨x, hx, e⟩ := mem_image.mp (support_mem hX v)
  exact le_support hX _ _ (mem_image.mpr ⟨x, hx, by simp [e]⟩)

theorem continuous_support (hX : X.Nonempty) : Continuous (support X hX) := by
  have e : support X hX = X.sup' hX (fun x v => inner ℝ x v) := by
    funext v
    rw [Finset.sup'_apply]
    exact Finset.sup'_image (s := X) (f := fun x => inner ℝ x v) (project_ne hX v) id
  rw [e]
  exact Continuous.finset_sup' hX fun _ _ => continuous_const.inner continuous_id

theorem project_union (X Y : Finset E) (v : E) :
    project (X ∪ Y) v = project X v ∪ project Y v := image_union _ _

theorem closed_contact (X : Finset E) {s : E → ℝ} (hs : Continuous s) :
    IsClosed {v | s v ∈ project X v} := by
  have e : {v | s v ∈ project X v} = ⋃ x ∈ (X : Set E), {v | inner ℝ x v = s v} := by
    ext
    simp [project]
  rw [e]
  exact X.finite_toSet.isClosed_biUnion fun x _ =>
    isClosed_eq (continuous_const.inner continuous_id) hs

/-- A finite set can be projected injectively along a nonzero normal. -/
theorem separating (X : Finset E) {b : E} (hb : b ≠ 0) :
    ∃ v : E, v ≠ 0 ∧ ∀ p ∈ X, ∀ q ∈ X, inner ℝ p v = inner ℝ q v → p = q := by
  let D := insert b (((X ×ˢ X).image (fun z => z.1 - z.2)).erase 0)
  have nz : ∀ d ∈ D, d ≠ 0 := by
    intro d hd
    rcases mem_insert.mp hd with rfl | h
    · exact hb
    · exact (mem_erase.mp h).1
  let K : D → Submodule ℝ E := fun d => LinearMap.ker (innerₗ E d.val)
  have proper : ∀ d, K d ≠ ⊤ := by
    intro d he
    have dz : (d : E) ∈ K d := he.symm ▸ Submodule.mem_top
    exact nz _ d.property (inner_self_eq_zero.mp (LinearMap.mem_ker.mp dz))
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top K proper
  have nv : ∀ d ∈ D, inner ℝ d v ≠ 0 := fun d hd e =>
    hv ⟨d, hd⟩ (LinearMap.mem_ker.mpr e)
  refine ⟨v, fun e => nv b (mem_insert_self _ _) (by rw [e, inner_zero_right]), ?_⟩
  intro p hp q hq e
  by_contra h
  have hm : p - q ∈ D := mem_insert_of_mem <| mem_erase.mpr
    ⟨sub_ne_zero.mpr h, mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hp, hq⟩, rfl⟩⟩
  exact nv _ hm (by rw [inner_sub_left, e, sub_self])

end
end LayerParity

/-! Contact at the last cross collision forces the two support functions to agree. -/
namespace LayerParity

open Finset
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X Y Z : Finset E}

private theorem contact (D : IsPreconnected ({0}ᶜ : Set E)) {s : E → ℝ} (cs : Continuous s)
    (hs : ∀ v, -s v ≤ s (-v)) {v : E} (hv : v ≠ 0)
    (h : ∃ x ∈ project X v, s v ≤ x) : ∃ w : E, w ≠ 0 ∧ s w ∈ project X w := by
  obtain ⟨x, hx, l⟩ := h
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  have hu : inner ℝ p (-v) ≤ s (-v) := by
    rw [inner_neg_right]
    exact (neg_le_neg l).trans (hs v)
  have cp : Continuous (fun w => inner ℝ p w) := continuous_const.inner continuous_id
  obtain ⟨w, hw, e⟩ := D.intermediate_value₂ (a := v) (b := -v) hv (neg_ne_zero.mpr hv)
    cs.continuousOn cp.continuousOn l hu
  exact ⟨w, hw, mem_image.mpr ⟨p, hp, e.symm⟩⟩

theorem strict_below (D : IsPreconnected ({0}ᶜ : Set E)) {s : E → ℝ} (cs : Continuous s)
    (hs : ∀ v, -s v ≤ s (-v)) (cover : ∀ v, v ≠ 0 → ∃ x ∈ project X v, s v ≤ x)
    (part : ∀ v, v ≠ 0 → (s v ∈ project Z v ↔ s v ∉ project X v)) :
    ∀ v, v ≠ 0 → ∀ z ∈ project Z v, z < s v := by
  intro v hv z hz
  by_contra! ge
  obtain ⟨w, hw, ew⟩ := contact D cs hs hv (cover _ hv)
  obtain ⟨u, hu, eu⟩ := contact (X := Z) D cs hs hv ⟨z, hz, ge⟩
  have all : ({0}ᶜ : Set E) ⊆ {x | s x ∈ project X x} ∪ {x | s x ∈ project Z x} := by
    intro x hx
    exact or_iff_not_imp_left.mpr (part x hx).mpr
  have disj : ({0}ᶜ : Set E) ∩ ({x | s x ∈ project X x} ∩ {x | s x ∈ project Z x}) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun x h => (part x h.1).mp h.2.2 h.2.1
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp D _ _
      (closed_contact X cs) (closed_contact Z cs) all disj with h | h
  · exact (part _ hu).mp eu (h hu)
  · exact (part _ hw).mp (h hw) ew

/-- A parity correction that is itself a finite projection forces identical supports. -/
theorem support_eq (D : IsPreconnected ({0}ᶜ : Set E)) (hX : X.Nonempty) (hY : Y.Nonempty)
    (h : ∀ v, v ≠ 0 → Matches (project X v) (project Y v) (project Z v)) :
    ∀ v, v ≠ 0 → support X hX v = support Y hY v := by
  let s := fun v => (support X hX v + support Y hY v) / 2
  have cs : Continuous s := ((continuous_support hX).add (continuous_support hY)).div_const _
  have hs : ∀ v, -s v ≤ s (-v) := by
    intro v
    dsimp only [s]
    linarith [support_neg hX v, support_neg hY v]
  have cover : ∀ v, v ≠ 0 → ∃ x ∈ project (X ∪ Y) v, s v ≤ x := by
    intro v _
    rw [project_union]
    dsimp only [s]
    rcases le_total (support X hX v) (support Y hY v) with l | l
    · exact ⟨_, mem_union_right _ (support_mem hY v), by linarith⟩
    · exact ⟨_, mem_union_left _ (support_mem hX v), by linarith⟩
  have part : ∀ v, v ≠ 0 → (s v ∈ project Z v ↔ s v ∉ project (X ∪ Y) v) := by
    intro v hv
    rw [project_union]
    exact (h _ hv).boundary (support_mem hX v) (support_mem hY v)
      (le_support hX v) (le_support hY v) (by dsimp only [s]; ring)
  intro v hv
  have bound := strict_below D cs hs cover part v hv
  have up : ∀ x ∈ project X v ∪ project Y v, x ≤ s v := by
    intro x hx
    by_contra! ht
    have he := (h v hv).above (le_support hX v) (le_support hY v)
      (show support X hX v + support Y hY v < 2 * x by dsimp only [s] at ht; linarith)
    exact ht.not_ge (bound _ (he.mpr hx)).le
  have a := up _ (mem_union_left _ (support_mem hX v))
  have b := up _ (mem_union_right _ (support_mem hY v))
  dsimp only [s] at a b
  linarith

end
end LayerParity

/-! A nonempty finite set cannot correct all collision parities in connected directions. -/
namespace LayerParity

open Finset
open scoped Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X Y Z : Finset E}

/-- No projected correction set can account for the parity of all reflected ties. -/
theorem impossible (D : IsConnected ({0}ᶜ : Set E))
    (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (h : ∀ v, v ≠ 0 → Matches (project X v) (project Y v) (project Z v)) : False := by
  let d : E → ℝ := fun v => 2 * support Z hZ v - support X hX v
  have cd : Continuous d :=
    (continuous_const.mul (continuous_support hZ)).sub (continuous_support hX)
  have same := support_eq D.isPreconnected hX hY h
  have dd : ∀ v, v ≠ 0 →
      d v ∈ diff (project X v) (project Y v) ∧ d v < support X hX v := by
    intro v hv
    have my := support_mem hY v
    have ly := le_support hY v
    rw [← same v hv] at my ly
    exact max_difference (h v hv) (project_ne hZ v)
      (support_mem hX v) my (le_support hX v) ly
  obtain ⟨b, hb⟩ := D.nonempty
  obtain ⟨v, hv, sep⟩ := separating (X ∪ Y) (b := b) hb
  obtain ⟨p, hp, ep⟩ := mem_image.mp (support_mem hX v)
  obtain ⟨q, hq, eq⟩ := mem_image.mp (support_mem hY v)
  have epq := sep p (mem_union_left _ hp) q (mem_union_right _ hq)
    (ep.trans ((same v hv).trans eq.symm))
  subst q
  have lower : ∀ T : Finset E, ∀ x ∈ project T (-v), T = X ∨ T = Y →
      inner ℝ p (-v) ≤ x := by
    intro T x hx ht
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    simp only [inner_neg_right, neg_le_neg_iff, ep]
    rcases ht with rfl | rfl
    · exact le_support hX v _ (mem_image.mpr ⟨r, hr, rfl⟩)
    · rw [same v hv]
      exact le_support hY v _ (mem_image.mpr ⟨r, hr, rfl⟩)
  have high : d v ≤ inner ℝ p v := by rw [ep]; exact (dd v hv).2.le
  have low : inner ℝ p (-v) ≤ d (-v) := by
    rcases mem_diff.mp (dd (-v) (neg_ne_zero.mpr hv)).1 with a | a
    · exact lower X _ a.1 (.inl rfl)
    · exact lower Y _ a.1 (.inr rfl)
  have cp : Continuous (fun w => inner ℝ p w) := continuous_const.inner continuous_id
  obtain ⟨w, hw, e⟩ := D.isPreconnected.intermediate_value₂ (a := v) (b := -v)
    hv (neg_ne_zero.mpr hv) cd.continuousOn cp.continuousOn high low
  rcases mem_diff.mp (dd w hw).1 with a | a
  · exact a.2 (mem_image.mpr ⟨p, hq, e.symm⟩)
  · exact a.2 (mem_image.mpr ⟨p, hp, e.symm⟩)

end
end LayerParity
