import Conjectures.TriangleLogSaving.Ol04.RiskYes
import Conjectures.TriangleLogSaving.Ol04.RiskNo

namespace OL
open Finset
namespace RiskData

private theorem triangle_distinct {h : ℕ → Finset ℕ} {a b c d : ℕ}
    (ho : ∀ v : Fin 16, (33055 : ℕ).testBit v.val = true ↔
      ∃ x ∈ D, code h a b c d x = v.val) :
    h b ≠ h c ∧ h b ≠ h d ∧ h c ≠ h d := by
  obtain ⟨x,_,hx⟩ := (ho ⟨2,by decide⟩).mp (by decide)
  obtain ⟨y,_,hy⟩ := (ho ⟨4,by decide⟩).mp (by decide)
  change code h a b c d x = 2 at hx
  change code h a b c d y = 4 at hy
  refine ⟨?_,?_,?_⟩
  · intro hbc
    unfold code at hx
    rw [hbc] at hx
    split_ifs at hx <;> omega
  · intro hbd
    unfold code at hx
    rw [hbd] at hx
    split_ifs at hx <;> omega
  · intro hcd
    unfold code at hy
    rw [hcd] at hy
    split_ifs at hy <;> omega

private theorem table_eq {a : ℕ} (V : Finset ℕ) (ha : a ∈ I \ L) :
    table V a = r a := by
  have hl : a < 175 := mem_range.mp (mem_sdiff.mp ha).1
  simp [table,hl.ne]

private theorem lt_N {a : ℕ} (ha : a ∈ I \ L) : a ∈ N :=
  mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (mem_sdiff.mp ha).1))

private theorem realize_triangle {V : Finset ℕ} {v a b c : ℕ}
    (hv : fits V v) (ha : a ∈ I \ L) (hb : b ∈ I \ L) (hc : c ∈ I \ L)
    (hw : occ (rep v) 175 a b c = 33055) : risk V := by
  have hr : ∀ i ∈ N, ∀ x ∈ D, (rep v i).testBit x = true ↔ x ∈ table V i := by
    intro i hi x hx
    have hi' : i < 176 := mem_range.mp hi
    by_cases h : i = 175
    · simpa only [rep,table,h,ite_true] using hv x hx
    · simpa only [rep,table,h,ite_false] using R_eq i (mem_range.mpr (by omega)) x hx
  have ho := occ_correct hr (a := 175) (by decide) (lt_N ha) (lt_N hb) (lt_N hc)
  rw [hw] at ho
  obtain ⟨m,hm,hl⟩ := lower_sound ho masses valid_mass
  have hd := triangle_distinct ho
  rw [table_eq V ha,table_eq V hb,table_eq V hc] at hd
  refine ⟨{r a,r b,r c}, mem_powersetCard.mpr ⟨?_,card_eq_three.mpr
    ⟨r a,r b,r c,hd.1,hd.2.1,hd.2.2,rfl⟩⟩,m,hm,?_,?_⟩
  · intro U hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact mem_image.mpr ⟨a,ha,rfl⟩
    · exact mem_image.mpr ⟨b,hb,rfl⟩
    · exact mem_image.mpr ⟨c,hc,rfl⟩
  · simpa only [table,ite_true] using hl 175 (by simp)
  · intro U hU
    simp only [mem_insert,mem_singleton] at hU
    rcases hU with rfl|rfl|rfl
    · rw [← table_eq V ha]; exact hl a (by simp)
    · rw [← table_eq V hb]; exact hl b (by simp)
    · rw [← table_eq V hc]; exact hl c (by simp)

theorem possible {i x : ℕ} (hi : i ∈ L) (hx : x ∈ allowed i)
    (he : i ≠ 21 ∨ x ≠ 134) : risk (insert x (r i)) := by
  have hiI := (show L ⊆ I by decide +kernel) hi
  have hw := verified_all i hi x hx he
  unfold verified at hw
  generalize choices3 i x = p at hw
  obtain ⟨a,b,c⟩ := p
  exact realize_triangle (fits_RR hiI x) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2

end RiskData

theorem risk_iff (f : ℕ → ℕ) (hs : shape f) (i : ℕ) (hi : i ∈ L) :
    risk (row f i) ↔ i ≠ 21 ∨ f 21 ≠ 134 := by
  rw [row,ite_eq_left hi]
  constructor
  · intro h
    by_cases he : i = 21
    · right
      intro hx
      rw [he,hx] at h
      exact RiskData.impossible h
    · exact Or.inl he
  · intro h
    apply RiskData.possible hi (hs.1 i hi)
    by_cases he : i = 21
    · subst i; exact h
    · exact Or.inl he

end OL
