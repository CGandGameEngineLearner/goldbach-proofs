import Conjectures.TriangleLogSaving.Ov03.New
import Conjectures.TriangleLogSaving.Ov03.Balance
import Conjectures.TriangleLogSaving.Ov03.ExactLists

namespace OV03
open PairErasure Finset OV01

def fresh (C : Finset ℕ) := OV03.pairs.filter (hit C)

def additions (C : Finset ℕ) := (fresh C).toFinset.image fun p => insert C (two p)

private lemma mem_fresh {C : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ fresh C ↔ p ∈ doublets ∧ hit C p = true := by
  rw [fresh,List.mem_filter,mem_p]

/- Erasing the new cut recovers the original pair, which has a unique
   increasing presentation by OV01.faithful2. -/
set_option maxRecDepth 8192 in
theorem fresh_size {C : Finset ℕ} (hc : C ∈ OU02.fixes) :
    (additions C).card = (fresh C).length := by
  have valid {p : ℕ × ℕ} (hp : p ∈ (fresh C).toFinset) : p ∈ doublets :=
    (mem_fresh.mp (List.mem_toFinset.mp hp)).1
  have old {p : ℕ × ℕ} (hp : p ∈ (fresh C).toFinset) : C ∉ two p :=
    fun h => fix_out hc ((gives2 (valid hp)).1 h)
  unfold additions
  refine (card_image_of_injOn ?_).trans (List.toFinset_card_of_nodup (nd₂.filter _))
  intro p hp q hq e
  apply faithful2 (List.mem_toFinset.mpr (valid hp)) (List.mem_toFinset.mpr (valid hq))
  change insert C (two p) = insert C (two q) at e
  have a := congrArg (fun F : Rows => F.erase C) e
  change (insert C (two p)).erase C = (insert C (two q)).erase C at a
  rwa [erase_insert (old hp),erase_insert (old hq)] at a

set_option maxRecDepth 8192 in
theorem new_modes {C : Finset ℕ} (hc : C ∈ OU02.fixes)
    (h : ∀ p ∈ fresh C, balanced C p = true) {F : Rows} :
    F ∈ modes C ∧ C ∈ F ↔ F ∈ additions C := by
  constructor
  · rintro ⟨hf,mem⟩
    obtain ⟨p,hp,ok,eq⟩ := new_only hc hf mem
    exact mem_image.mpr ⟨p,List.mem_toFinset.mpr (mem_fresh.mpr ⟨hp,ok⟩),eq.symm⟩
  · intro hf
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hf
    have good := List.mem_toFinset.mp hp
    obtain ⟨pair,ok⟩ := mem_fresh.mp good
    exact ⟨new_gives hc pair ok (balanced_bits (h p good)),mem_insert_self _ _⟩

end OV03
