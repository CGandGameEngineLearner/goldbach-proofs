import Conjectures.TriangleLogSaving.Gj08.Radii

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8


private lemma spared (e v w : Finset ℕ) (r : ℕ → ℕ)
    (hi : Set.InjOn r (↑e : Set ℕ)) (he : e ⊆ v)
    (hw : ∀ y ∈ w, ∃ z ∈ v, r z = r y ∧ rad z < rad y) : e.card ≤ (v \ w).card := by
  have hsub : e.image r ⊆ (v \ w).image r := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    let L := v.filter fun y => r y = r x
    have hl : L.Nonempty := ⟨x,mem_filter.mpr ⟨he hx,rfl⟩⟩
    obtain ⟨y,hy,hmin⟩ := exists_min_image L rad hl
    obtain ⟨hyv,he⟩ := mem_filter.mp hy
    refine mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hyv,?_⟩,he⟩
    intro hyw
    obtain ⟨z,hz,hzy,hle⟩ := hw y hyw
    exact (not_lt_of_ge (hmin z (mem_filter.mpr ⟨hz,hzy.trans he⟩))) hle
  rw [← card_image_of_injOn hi]
  exact (card_le_card hsub).trans card_image_le


private lemma countBound (e v w : Finset ℕ) (r : ℕ → ℕ)
    (hi : Set.InjOn r (↑e : Set ℕ)) (he : e ⊆ v)
    (hw : ∀ y ∈ w, ∃ z ∈ v, r z = r y ∧ rad z < rad y)
    (hwe : w ⊆ v) (hne : e.card = 1989) (hnv : v.card = 4094) :
    (w.image distAt).card ≤ 2105 := by
  have hq := spared e v w r hi he hw
  have hsum := card_sdiff_add_card_eq_card hwe
  exact le_trans (show (w.image distAt).card ≤ w.card from card_image_le) (by omega)

private def moved (v : Finset ℕ) : Finset ℕ :=
  v.filter fun x => ∃ y ∈ v, y % 1048576 = x % 1048576 ∧ rad y < rad x

private lemma moved_eq : W = moved V := by
  ext x
  rw [W,moved,mem_filter,mem_filter]
  exact Iff.rfl

private lemma countMoved (e v : Finset ℕ) (hv : v = e.biUnion groupAt)
    (hi : Set.InjOn (fun x : ℕ => x % 1048576) (↑e : Set ℕ))
    (hne : e.card = 1989) (hnv : v.card = 4094) :
    ((moved v).image distAt).card ≤ 2105 := by
  refine countBound e v (moved v) _ hi ?_ ?_ (filter_subset _ _) hne hnv
  · intro x hx
    rw [hv,mem_biUnion]
    exact ⟨x,hx,mem_insert_self _ _⟩
  · exact fun _ hy => (mem_filter.mp hy).2

lemma fcard (hne : E.card = 1989) (hnv : V.card = 4094) : F.card ≤ 2105 := by
  let r := fun x : ℕ => x % 1048576
  have hi : Set.InjOn r (↑E : Set ℕ) := by
    intro x hx y hy he
    have hx' := (mem_filter.mp (show x ∈ E from hx)).1
    have hy' := (mem_filter.mp (show y ∈ E from hy)).2.2.2.1
    apply hy' x hx'
    unfold r at he
    unfold m
    omega
  rw [F,moved_eq]
  exact countMoved E V rfl hi hne hnv

namespace Fibres

private lemma residue {a x : ℕ} (hx : x ∈ groupAt a) :
    a % 1048576 = x % 1048576 := by
  rcases mem_insert.mp hx with rfl | h
  · rfl
  · exact (mem_filter.mp h).2.1

private lemma oddE {a : ℕ} (ha : a ∈ E) : a % 2 = 1 := by
  rw [E,mem_filter,A,mem_filter] at ha
  have hl := (memI.mp ha.1.1).1
  exact ha.1.2.eq_two_or_odd.resolve_left (by omega)

private lemma rad_sep {a x y : ℕ} (ha : a % 2 = 1)
    (hx : a % 1048576 = x % 1048576) (hy : a % 1048576 = y % 1048576)
    (hne : y ≠ x) : rad y ≠ rad x := by
  unfold rad
  omega

private lemma swapOne {S T G : Finset ℕ} {x : ℕ} (hx : x ∈ G)
    (h : (S ∩ G).card = (T ∩ G).card) (hs : x ∈ S) (ht : x ∉ T) :
    ∃ y ∈ G, y ≠ x ∧ ¬(y ∈ S ↔ y ∈ T) := by
  have hn : 0 < ((S ∩ G) \ (T ∩ G)).card := by
    exact card_pos.mpr ⟨x,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hs,hx⟩,
      fun h' => ht (mem_inter.mp h').1⟩⟩
  rw [card_sdiff_comm h] at hn
  obtain ⟨y,hy⟩ := card_pos.mp hn
  obtain ⟨hy,hs'⟩ := mem_sdiff.mp hy
  obtain ⟨hyt,hyg⟩ := mem_inter.mp hy
  exact ⟨y,hyg,fun he => ht (he ▸ hyt),fun hf => hs' (mem_inter.mpr ⟨hf.mpr hyt,hyg⟩)⟩

private lemma swap {S T G : Finset ℕ} {x : ℕ} (hx : x ∈ G)
    (h : (S ∩ G).card = (T ∩ G).card) (hd : ¬(x ∈ S ↔ x ∈ T)) :
    ∃ y ∈ G, y ≠ x ∧ ¬(y ∈ S ↔ y ∈ T) := by
  by_cases hs : x ∈ S
  · exact swapOne hx h hs (fun ht => hd (iff_of_true hs ht))
  · obtain ⟨y,hy,hyx,hf⟩ := swapOne hx h.symm (by by_contra ht; exact hd (iff_of_false hs ht)) hs
    exact ⟨y,hy,hyx,fun he => hf he.symm⟩



private lemma pickAux (e v w S T : Finset ℕ)
    (odd : ∀ a ∈ e, a % 2 = 1)
    (inFibre : ∀ x ∈ v, ∃ a ∈ e, x ∈ groupAt a)
    (toW : ∀ x ∈ v, (∃ y ∈ v, y % 1048576 = x % 1048576 ∧ rad y < rad x) → x ∈ w)
    (heq : S \ v = T \ v)
    (hh : ∀ a ∈ e, (S ∩ groupAt a).card = (T ∩ groupAt a).card)
    (hne : S ≠ T) :
    ∃ x ∈ w, (¬(x ∈ S ↔ x ∈ T)) ∧
      ∀ y : ℕ, ¬(y ∈ S ↔ y ∈ T) → y ∈ v ∧ (rad y < rad x ∨ rad y = rad x ∧ y ≤ x) := by
  let D := (S \ T) ∪ (T \ S)
  have hd (x : ℕ) : x ∈ D ↔ ¬(x ∈ S ↔ x ∈ T) := by
    simp only [D,mem_union,mem_sdiff]
    tauto
  have hn : D.Nonempty := by
    by_contra! hem
    apply hne
    ext j
    by_contra hj
    have hv := (hd j).mpr hj
    rw [hem] at hv
    exact notMem_empty _ hv
  have hv (y : ℕ) (hy : ¬(y ∈ S ↔ y ∈ T)) : y ∈ v := by
    by_contra hn
    have e' : y ∈ S \ v ↔ y ∈ T \ v := by rw [heq]
    exact hy (by simpa only [mem_sdiff,hn,not_false_eq_true,and_true] using e')
  obtain ⟨u,hu,hmax⟩ := exists_max_image D rad hn
  let L := D.filter fun y => rad y = rad u
  have hl : L.Nonempty := ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨x,hx,hlarge⟩ := exists_max_image L id hl
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have hdx := (hd x).mp hx
  have hxv := hv x hdx
  refine ⟨x,?_,hdx,?_⟩
  · obtain ⟨a,ha,hxa⟩ := inFibre x hxv
    obtain ⟨y,hya,hne',hy⟩ := swap hxa (hh a ha) hdx
    have hle := (hmax y ((hd y).mpr hy)).trans_eq he.symm
    have hn' := rad_sep (odd a ha) (residue hxa) (residue hya) hne'
    exact toW x hxv ⟨y,hv y hy,(residue hya).symm.trans (residue hxa),lt_of_le_of_ne hle hn'⟩
  · intro y hy
    have hy' := (hd y).mpr hy
    refine ⟨hv y hy,?_⟩
    rcases ((hmax y hy').trans_eq he.symm).lt_or_eq with h|h
    · exact .inl h
    · exact .inr ⟨h,hlarge y (mem_filter.mpr ⟨hy',h.trans he⟩)⟩


private lemma pickMoved (e v S T : Finset ℕ)
    (hv : v = e.biUnion groupAt)
    (odd : ∀ a ∈ e, a % 2 = 1)
    (heq : S \ v = T \ v)
    (hh : ∀ a ∈ e, (S ∩ groupAt a).card = (T ∩ groupAt a).card)
    (hne : S ≠ T) :
    ∃ x ∈ moved v, (¬(x ∈ S ↔ x ∈ T)) ∧
      ∀ y : ℕ, ¬(y ∈ S ↔ y ∈ T) → y ∈ v ∧ (rad y < rad x ∨ rad y = rad x ∧ y ≤ x) := by
  refine pickAux e v (moved v) S T odd ?_ (fun _ h h' => mem_filter.mpr ⟨h,h'⟩) heq hh hne
  intro x hx
  rwa [hv,mem_biUnion] at hx

end Fibres

lemma pick {S T : Finset ℕ} (hs : legal S) (ht : legal T) (hne : S ≠ T) :
    ∃ x ∈ W, (¬(x ∈ S ↔ x ∈ T)) ∧ ∀ y : ℕ, ¬(y ∈ S ↔ y ∈ T) →
      y ∈ V ∧ (rad y < rad x ∨ rad y = rad x ∧ y ≤ x) := by
  rw [moved_eq]
  refine Fibres.pickMoved E V S T rfl (fun _ h => Fibres.oddE h)
    (hs.2.1.trans ht.2.1.symm) ?_ hne
  exact fun a ha => Nat.add_right_cancel ((hs.2.2 a ha).trans (ht.2.2 a ha).symm)

end JG8
end
