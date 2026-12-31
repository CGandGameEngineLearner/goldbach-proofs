import Conjectures.TriangleLogSaving.Gj08.Control

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

def border (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, 8000001 ≤ x ∧ x ≤ 15999943) ∧
    8000001 ∈ S ∧ 15999943 ∈ S ∧ 8000019 ∈ S ∧ 15999925 ∉ S

namespace Geometry

/-- The end cells are fixed. For a right-hand point which shares a radius
    with a left-hand point, shift the left endpoint by 18. Its counterpart
    on the right is then absent, breaking the tie. -/
private lemma extra {S T : Finset ℕ} {x : ℕ} (bs : border S)
    (hs : x ∈ S) (ht : x ∉ T) :
    ∃ a ∈ S.filter (fun a => a + distAt x ∈ S), a ∉ T.filter (fun a => a + distAt x ∈ T) := by
  have bx := bs.1 x hs
  obtain ⟨-,hl,hr,hl',-⟩ := bs
  by_cases h : skip x = 0
  · by_cases h' : x ≤ 11999972
    · have e : x + distAt x = 15999943 := by
        rw [distAt,h,rad]
        omega
      exact ⟨x,mem_filter.mpr ⟨hs,e.symm ▸ hr⟩,fun hh => ht (mem_filter.mp hh).1⟩
    · have e : 8000001 + distAt x = x := by
        rw [distAt,h,rad]
        omega
      exact ⟨8000001,mem_filter.mpr ⟨hl,by rwa [e]⟩,fun hh =>
        ht (e ▸ (mem_filter.mp hh).2)⟩
  · obtain ⟨-,hm,hj⟩ := moved h
    have e : 8000019 + distAt x = x := by
      rw [distAt,hj,rad]
      omega
    exact ⟨8000019,mem_filter.mpr ⟨hl',by rwa [e]⟩,fun hh =>
      ht (e ▸ (mem_filter.mp hh).2)⟩

private lemma strict {v w f : Finset ℕ} (g : Geometry v w f)
    {S T : Finset ℕ} (bs : border S) (bt : border T)
    {x : ℕ} (hx : x ∈ w) (hs : x ∈ S) (ht : x ∉ T)
    (hp : ∀ y, ¬(y ∈ S ↔ y ∈ T) →
      y ∈ v ∧ (rad y < rad x ∨ rad y = rad x ∧ y ≤ x)) :
    R T (distAt x) < R S (distAt x) := by
  have sameCell (y : ℕ) (hy : y ∈ T) (hr : distAt x ≤ rad y)
      (hm : x+y = 23999944 → 14571951 ≤ x → skip x = 18 → False) : y ∈ S := by
    by_contra hw
    obtain ⟨hv,ho⟩ := hp y (fun he => hw (he.mpr hy))
    rcases g.atRadius (g.fromW hx).1 hv ho hr with rfl|⟨h,h',h''⟩
    · exact ht hy
    · exact hm h h' h''
  apply Finset.card_lt_card
  have hsub : T.filter (fun a => a + distAt x ∈ T) ⊆ S.filter (fun a => a + distAt x ∈ S) := by
    intro a ha
    obtain ⟨hl,hr⟩ := mem_filter.mp ha
    have b₁ := bt.1 _ hl
    have b₂ := bt.1 _ hr
    refine mem_filter.mpr ⟨sameCell _ hl ?_ ?_,sameCell _ hr ?_ ?_⟩
    · unfold rad
      omega
    · intro he he' hd
      have eq : a + distAt x = 15999925 := by
        rw [distAt,hd,rad]
        omega
      rw [eq] at hr
      exact bt.2.2.2.2 hr
    · unfold rad
      omega
    · intro he he' hd
      rw [distAt,hd,rad] at he
      omega
  exact (ssubset_iff_of_subset hsub).mpr (extra bs hs ht)

lemma separates {v w f : Finset ℕ} (g : Geometry v w f)
    {S T : Finset ℕ} (bs : border S) (bt : border T)
    (eq : ∀ d ∈ f, R S d = R T d)
    (h : ∃ x ∈ w, (¬(x ∈ S ↔ x ∈ T)) ∧ ∀ y, ¬(y ∈ S ↔ y ∈ T) →
      y ∈ v ∧ (rad y < rad x ∨ rad y = rad x ∧ y ≤ x)) : False := by
  obtain ⟨x,hx,hm,hp⟩ := h
  have e := eq _ (g.intoF hx)
  by_cases hs : x ∈ S
  · exact (strict g bs bt hx hs (fun t => hm (iff_of_true hs t)) hp).ne e.symm
  · have ht : x ∈ T := by
      by_contra hh
      exact hm (iff_of_false hs hh)
    exact (strict g bt bs hx ht hs (fun y hh => hp y (fun he => hh he.symm))).ne e
end Geometry

end JG8
end
