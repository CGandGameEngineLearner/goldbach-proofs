import Conjectures.TriangleLogSaving.Oy02.Passive
import Conjectures.TriangleLogSaving.Oy02.Defs

namespace F.OX
open Finset Entry Probe

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
def testsFor : Bool → ℕ → List ℕ
  | false, 0 => [86,0]
  | false, 10 => [129,133,134,139]
  | false, 21 => [168,170,171,174,179,704]
  | false, 23 => [596]
  | false, 25 => [408]
  | false, 26 => [341,357,358,371]
  | true, 17 => [317,297,302,567,700]
  | true, 21 => [404]
  | _, _ => []

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
def passed (b : Bool) (i : ℕ) := ∀ t ∈ testsFor b (color i), selection i t = true
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
instance (b : Bool) (i : ℕ) : Decidable (passed b i) := by unfold passed; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
def checks (i : ℕ) : Prop :=
  (Slot i ∨ i ∈ ends) →
    (∀ b ∈ [false,true], (b = true → Slot i → passed false i) → ∀ k ∈ keys, ∀ t ∈ testsFor b k,
      selection i t = true → color i = k ∧ (gMask i &&& side) ≠ 0) ∧
    (Slot i → passed false i → passed true i → i ∈ group (color i))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
instance (i : ℕ) : Decidable (checks i) := by unfold checks; infer_instance

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 65536 in
theorem rowChecks : (List.range 4777).all (fun i => decide (checks i)) = true := by
  decide +kernel
open scoped Classical

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
open scoped Classical in
theorem requests {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ}
    (ha : Encodes H a) (ht : ten H) {t : ℕ} (h : t < 784) :
    ∃ i ∈ H.image a, selection i t = true := by
  have hg : bad t ∈ gaps := by
    rw [gaps_eq]
    exact mem_image_of_mem _ (mem_range.mpr h)
  obtain ⟨C,hc,hh⟩ := Request.scarce ht.2.2 hg
  exact ⟨a C,mem_image_of_mem a hc,Request.flagged (ha.2 _ hc) hg hh⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem aliveEnds : ∀ i ∈ ends, alive i = true ∧ ¬ Slot i := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem classes {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ}
    (ha : Encodes H a) (ht : ten H) (hf : fullRank (B ∪ H)) :
    (∀ i ∈ H.image a, i ∈ Off (H.image a) ∨ i ∈ ends) ∧
    (∀ i ∈ Off (H.image a), alive i = false) ∧
    ∃ f : ℕ → ℕ, (∀ k ∈ keys, f k ∈ group k) ∧
      Off (H.image a) = keys.toFinset.image f := by
  let J := H.image a
  have bound : ∀ i ∈ J, i < 4777 := fun _ hi => (inside ha hi).1
  have cover := Request.coverage ht.2.2 ha
  have n : J.card = 10 := (card_image_of_injOn ha.1).trans ht.2.1
  have det : detects := fun {_ _} hx => live_axis hx
  have low : 2 ≤ (J.filter fun i => alive i = true).card := by
    have sub : act H ⊆ H := filter_subset _ _
    unfold J
    rw [← active_image det ha,card_image_of_injOn (ha.1.mono sub)]
    exact live_min (full_active hf)
  obtain ⟨mark,slot,inj⟩ := distribution n bound cover low
  refine ⟨mark,fun i hi => (slot i hi).2,?_⟩
  have facts (i : ℕ) (hi : i ∈ J) :=
    (show checks i from of_decide_eq_true
      (List.all_eq_true.mp rowChecks i (List.mem_range.mpr (bound i hi))))
      ((mark i hi).imp_left fun h => (slot _ h).1)
  have roundStep (b : Bool) (prev : b = true → ∀ i ∈ Off J, passed false i) :
      ∀ i ∈ Off J, passed b i := by
    have aux : ∀ e ∈ [false,true], ∀ k ∈ keys, ∀ t ∈ testsFor e k, t < 784 := by
      decide +kernel
    have hb : b ∈ [false,true] := by cases b <;> simp
    intro i hi t ht'
    have hk := (slot i hi).1.1
    obtain ⟨j,hj,v⟩ := requests ha ht (aux b hb _ hk _ ht')
    have r : b = true → Slot j → passed false j := by
      intro he hs
      exact prev he j ((mark j hj).resolve_right (fun endj => (aliveEnds j endj).2 hs))
    have info := (facts j hj).1 b hb r _ hk _ ht' v
    have hjo : j ∈ Off J := mem_filter.mpr ⟨hj,info.2⟩
    exact (inj hjo hi info.1) ▸ v
  have pass0 := roundStep false (fun e => Bool.noConfusion e)
  have pass1 := roundStep true (fun _ => pass0)
  have find (k : ℕ) (hk : k ∈ keys) : ∃ i ∈ Off J, color i = k := by
    have hs : ∀ t ∈ keys, side.testBit t = true := by decide
    obtain ⟨i,hi,bit⟩ := cover k (within (by decide) (hs k hk))
    have hn : gMask i &&& side ≠ 0 := fun e => F.Entry.blocked e (hs k hk) bit
    have row := List.all_eq_true.mp marks_ok i (List.mem_range.mpr (bound i hi))
    unfold marks at row
    exact ⟨i,mem_filter.mpr ⟨hi,hn⟩,(((of_decide_eq_true row).2.1 hn).2 k hk).1 (.inl bit)⟩
  choose! f mem col using find
  refine ⟨f,?_,?_⟩
  · intro k hk
    have hi := mem k hk
    have res := (facts _ (mem_filter.mp hi).1).2 (slot _ hi).1 (pass0 _ hi) (pass1 _ hi)
    rwa [col k hk] at res
  apply Subset.antisymm
  · intro i hi
    have hk := (slot i hi).1.1
    exact mem_image.mpr ⟨color i,List.mem_toFinset.mpr hk,inj (mem _ hk) hi (col _ hk)⟩
  exact image_subset_iff.mpr fun k hk => mem k (List.mem_toFinset.mp hk)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem eight {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ}
    (ha : Encodes H a) (ht : ten H) (hf : fullRank (B ∪ H)) :
    ∃ i j u v : ℕ, Params i j u v ∧ Off (H.image a) = passive i j u v ∧
      H = act H ∪ (passive i j u v).image cut := by
  obtain ⟨mark,quiet,f,chosen,exactOff⟩ := classes ha ht hf
  have z0 : f 0 = 4690 := by simpa [group] using chosen 0 (by decide)
  have z1 : f 10 = 2672 := by simpa [group] using chosen 10 (by decide)
  have z3 : f 21 = 849 := by simpa [group] using chosen 21 (by decide)
  have z7 : f 26 = 4117 := by simpa [group] using chosen 26 (by decide)
  have hp : Off (H.image a) = passive (f 17) (f 22) (f 23) (f 25) := by
    rw [exactOff]
    simp only [keys,List.toFinset_cons,List.toFinset_nil,image_insert,image_empty,
      z0,z1,z3,z7,passive,Finset.insert_empty,image_singleton]
  refine ⟨f 17,f 22,f 23,f 25,⟨chosen _ (by decide),chosen _ (by decide),chosen _ (by decide),
    chosen _ (by decide),?_⟩,hp,?_⟩
  · have check : ∀ k ∈ keys, ∀ x ∈ group k, selection x 547 = true →
        (k = 17 ∧ x = 1848) ∨ (k = 22 ∧ x ≠ 3085 ∧ x ≠ 3095) := by decide +kernel
    have endNo : ∀ x ∈ ends, selection x 547 = false := by decide +kernel
    obtain ⟨i,hi,v⟩ := requests ha ht (show 547 < 784 by decide)
    rcases mark i hi with hj|hj
    · rw [exactOff] at hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      have k' := List.mem_toFinset.mp hk
      rcases check k k' _ (chosen _ k') v with ⟨rfl,eq⟩|⟨rfl,ne⟩
      · exact .inl eq
      exact .inr ne
    exact Bool.noConfusion (v.symm.trans (endNo _ hj))
  · have cutEq (U : Finset ℕ) (hu : U ∈ H) : cut (a U) = U := by
      have small := (mem_filter.mp (ht.1 hu)).2.1.2.2
      have complement := flip_card (V := paint (extra (a U))) (filter_subset _ _)
      unfold cut
      rcases (ha.2 U hu).2 with e|e
      · rw [e] at small
        rw [if_pos small]
        exact e.symm
      rw [e] at small
      rw [if_neg (by omega)]
      exact e.symm
    rw [← hp]
    ext U
    rw [mem_union,mem_image]
    constructor
    · intro hu
      rcases mark (a U) (mem_image_of_mem a hu) with hx|hx
      · exact .inr ⟨a U,hx,cutEq U hu⟩
      exact .inl (mem_filter.mpr ⟨hu,(live_axis (ha.2 U hu)).mpr (aliveEnds _ hx).1⟩)
    rintro (hm|⟨i,hi,rfl⟩)
    · exact (mem_filter.mp hm).1
    obtain ⟨W,hw,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    rwa [cutEq W hw]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem classified {H : Finset (Finset ℕ)} (ht : ten H) (hf : fullRank (B ∪ H)) :
    ∃ k i j u v : ℕ, k ∈ range 12 ∧ keep k = true ∧ Params i j u v ∧ H = deck k i j u v := by
  obtain ⟨a,ha⟩ := encode ht.1
  obtain ⟨i,j,u,v,hp,_,eq⟩ := eight ha ht hf
  have det : detects := fun {_ _} hx => live_axis hx
  obtain ⟨low,booked⟩ := upper_rows det H ht
  obtain ⟨k,hk,he⟩ := mem_image.mp (booked (le_antisymm low (live_min (full_active hf))))
  have rank := full_active hf
  rw [← he] at rank eq
  exact ⟨k,i,j,u,v,hk,(rank_sample k hk).mp rank,hp,eq⟩

end F.OX
