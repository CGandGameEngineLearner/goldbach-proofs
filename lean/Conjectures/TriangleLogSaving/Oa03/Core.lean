import Conjectures.TriangleLogSaving.Oa01.P8
open Finset WOa01
namespace WOa03
abbrev Z := Finset ℕ × Finset ℕ × Finset ℕ
abbrev W := ℕ → ℝ
def y0 : Z := ({19,21,110,112},{24,52,93,126},{7,128,169})
def pool := S1TQF ×ˢ (S2TQF ×ˢ S3TQF)
def cfg (a b c : ℕ) : Z := ((S1TQL.getD a []).toFinset,(S2TQL.getD b []).toFinset,(S3TQL.getD c []).toFinset)
lemma ymem : y0 ∈ pool ∧ cfg 1 0 2 = y0 := by decide +kernel

def collide (z : Z) (w v : W) : Prop := (∀ x ∈ D, 0 < w x) ∧ (∀ x ∈ D, 0 < v x) ∧
  ¬(∀ x ∈ D, w x = v x) ∧ ∀ i ∈ I, (lin (tab z i) w)^2 = (lin (tab z i) v)^2

def dif (z : Z) (w v : W) (i : ℕ) := lin (tab z i) w - lin (tab z i) v

lemma cfg_of_mem (z : Z) (hz : z ∈ pool) : ∃ a ∈ range 2, ∃ b ∈ range 8, ∃ c ∈ range 4, z = cfg a b c := by
  rcases z with ⟨c1, c2, c3⟩
  obtain ⟨h1F, h23F⟩ := mem_product.mp hz
  obtain ⟨h2F, h3F⟩ := mem_product.mp h23F
  obtain ⟨U1, hU1, rfl⟩ := mem_toFinsetSet h1F
  obtain ⟨U2, hU2, rfl⟩ := mem_toFinsetSet h2F
  obtain ⟨U3, hU3, rfl⟩ := mem_toFinsetSet h3F
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hU1
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hU2
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hU3
  have ha2 : a ∈ range 2 := mem_range.mpr (tq_lens.1 ▸ ha)
  have hb8 : b ∈ range 8 := mem_range.mpr (tq_lens.2.1 ▸ hb)
  have hk4 : k ∈ range 4 := mem_range.mpr (tq_lens.2.2 ▸ hk)
  have hU1eq : S1TQL[a] = S1TQL.getD a [] := (List.getD_eq_getElem _ _ ha).symm
  have hU2eq : S2TQL[b] = S2TQL.getD b [] := (List.getD_eq_getElem _ _ hb).symm
  have hU3eq : S3TQL[k] = S3TQL.getD k [] := (List.getD_eq_getElem _ _ hk).symm
  rw [hU1eq, hU2eq, hU3eq]
  exact ⟨a,ha2,b,hb8,k,hk4,rfl⟩
end WOa03
