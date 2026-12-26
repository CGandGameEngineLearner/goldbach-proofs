import Conjectures.TriangleLogSaving.Oy02.Admissible

namespace F.OX
open Finset


namespace Enumeration

/- Two of the 68 pairs are excluded by the compatibility test. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def paired : Finset (ℕ × ℕ) :=
  ((group 17).toFinset ×ˢ (group 22).toFinset).filter fun p =>
    p.1 = 1848 ∨ (p.2 ≠ 3085 ∧ p.2 ≠ 3095)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
abbrev Param := ℕ × (ℕ × ℕ) × ℕ × ℕ

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def choices : Finset Param :=
  ({7, 11} : Finset ℕ) ×ˢ paired ×ˢ (group 23).toFinset ×ˢ (group 25).toFinset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem mem_choices {k i j u v : ℕ} :
    (k, (i, j), u, v) ∈ choices ↔ (k = 7 ∨ k = 11) ∧ Params i j u v := by
  simp only [choices, paired, mem_product, mem_insert, mem_singleton, mem_filter,
    List.mem_toFinset, Params]
  tauto

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem card_choices : choices.card = 26400 := by
  unfold choices
  rw [card_product, card_product, card_product,
    show ({7, 11} : Finset ℕ).card = 2 by decide,
    show paired.card = 66 by decide +kernel,
    show (group 23).toFinset.card = 25 by decide +kernel,
    show (group 25).toFinset.card = 8 by decide +kernel]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def assemble (p : Param) := deck p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem couple_ne : couple 7 ≠ couple 11 := by
  have hs : showrow 7 1 ∈ couple 7 := mem_image.mpr ⟨1, by decide, rfl⟩
  intro h
  rw [h] at hs
  obtain ⟨i, hi, he⟩ := mem_image.mp hs
  have : i = 0 ∨ i = 1 := by have := mem_range.mp hi; omega
  rcases this with rfl | rfl
  · exact FourCert.unequal (a := word 11 0) (b := word 7 1) (by decide +kernel) he
  · exact FourCert.unequal (a := word 11 1) (b := word 7 1) (by decide +kernel) he

/- Recover both parts of a deck by separating passive rows from the couple. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem recover {α : Type} [DecidableEq α] {A B C D P : Finset α}
    (ha : Disjoint A P) (hb : Disjoint B P) (hc : C ⊆ P) (hd : D ⊆ P)
    (h : A ∪ C = B ∪ D) : A = B ∧ C = D := by
  have swap (x : α) : x ∈ A ∨ x ∈ C ↔ x ∈ B ∨ x ∈ D := by
    rw [← mem_union, ← mem_union, h]
  constructor
  · ext x
    exact ⟨fun e => ((swap x).mp (.inl e)).resolve_right
      (fun d => disjoint_left.mp ha e (hd d)),
      fun e => ((swap x).mpr (.inl e)).resolve_right
      (fun c => disjoint_left.mp hb e (hc c))⟩
  · ext x
    exact ⟨fun e => ((swap x).mp (.inr e)).resolve_left
      (fun b => disjoint_left.mp hb b (hc e)),
      fun e => ((swap x).mpr (.inr e)).resolve_left
      (fun a => disjoint_left.mp ha a (hd e))⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def tag (x : ℕ) :=
  if x ∈ group 17 then 1 else if x ∈ group 22 then 2 else
  if x ∈ group 23 then 3 else if x ∈ group 25 then 4 else 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem slots :
    (∀ x ∈ group 17, tag x = 1) ∧ (∀ x ∈ group 22, tag x = 2) ∧
    (∀ x ∈ group 23, tag x = 3) ∧ (∀ x ∈ group 25, tag x = 4) ∧
    tag 4690 = 0 ∧ tag 2672 = 0 ∧ tag 849 = 0 ∧ tag 4117 = 0 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem read_slots {i j u v : ℕ} (h : Params i j u v) :
    let s := passive i j u v
    (s.filter fun x => tag x = 1) = {i} ∧ (s.filter fun x => tag x = 2) = {j} ∧
    (s.filter fun x => tag x = 3) = {u} ∧ (s.filter fun x => tag x = 4) = {v} := by
  obtain ⟨a,b,c,d,e,f,g,l⟩ := slots
  obtain ⟨hi,hj,hu,hv,_⟩ := h
  simp [passive, filter_insert, filter_singleton, a _ hi, b _ hj, c _ hu, d _ hv, e, f, g, l]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem injective : Set.InjOn assemble (↑choices : Set Param) := by
  rintro ⟨k,⟨i,j⟩,u,v⟩ h ⟨k',⟨i',j'⟩,u',v'⟩ h' e
  obtain ⟨hk,hp⟩ := mem_choices.mp h
  obtain ⟨hk',hp'⟩ := mem_choices.mp h'
  have ha := passive_subset hp
  have hb := passive_subset hp'
  obtain ⟨he,hs⟩ := recover (disjointCouple hk) (disjointCouple hk')
    (image_mono (f := cut) ha) (image_mono (f := cut) hb) e
  have ek : k = k' := by
    rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
    · rfl
    · exact (couple_ne he).elim
    · exact (couple_ne he.symm).elim
    · rfl
  have ep : passive i j u v = passive i' j' u' v' :=
    image_injOn_powerset_of_injOn cut_inj (mem_powerset.mpr ha) (mem_powerset.mpr hb) hs
  have r := read_slots hp
  dsimp only at r
  rw [ep] at r
  obtain ⟨a,b,c,d⟩ := read_slots hp'
  simp only [a,b,c,d,singleton_inj] at r
  obtain ⟨rfl,rfl,rfl,rfl⟩ := r
  rw [ek]

end Enumeration

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem countAll {L : Finset (Finset (Finset ℕ))}
    (h : ∀ H, H ∈ L ↔ ∃ k i j u v : ℕ, (k = 7 ∨ k = 11) ∧ Params i j u v ∧
      H = deck k i j u v) : L.card = 26400 := by
  have eq : L = Enumeration.choices.image Enumeration.assemble := by
    ext H
    rw [h, mem_image]
    constructor
    · rintro ⟨k,i,j,u,v,hk,hp,rfl⟩
      exact ⟨(k,(i,j),u,v), Enumeration.mem_choices.mpr ⟨hk,hp⟩, rfl⟩
    · rintro ⟨⟨k,⟨i,j⟩,u,v⟩,hm,rfl⟩
      obtain ⟨hk,hp⟩ := Enumeration.mem_choices.mp hm
      exact ⟨k,i,j,u,v,hk,hp,rfl⟩
  rw [eq, card_image_of_injOn Enumeration.injective, Enumeration.card_choices]

end F.OX
