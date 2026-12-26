import Conjectures.TriangleLogSaving.Oy02.Defs

namespace F.OX
open Finset
open scoped Classical


namespace Quad

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
def shortCode (i : ℕ) :=
  if lawWt (extra i) ≤ 85 then extra i else extra i ^^^ full

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem paint_shortCode (i : ℕ) : paint (shortCode i) = cut i := by
  rw [cut, shortCode, lawWt_eq]
  split
  · rfl
  ext x
  by_cases hx : x ∈ D
  · have e : full.testBit x = true := by
      rw [full, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (mem_range.mp hx)
    simp [paint, hx, Nat.testBit_xor, e]
  · simp [paint, hx]

/- Each pair augments the two active rows. The label 175 denotes the
    additional passive row selected from group 25. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
def pairs (k : ℕ) : List (ℕ × ℕ) :=
  if k = 7 then
    [(3,10),(3,12),(3,14),(3,71),(3,140),(3,152),(5,12),(5,152),
     (8,10),(8,12),(8,14),(8,140),(10,54),(10,132),(12,109),(14,132),
     (54,140),(71,132),(109,152),(10,175),(12,175),(14,175),(140,175),(152,175)]
  else
    [(0,9),(0,16),(0,17),(0,78),(0,115),(0,136),(4,9),(4,136),
     (7,9),(7,16),(7,17),(7,115),(9,100),(9,120),(16,114),(16,120),
     (17,120),(78,120),(100,136),(114,115),(9,175),(16,175),(17,175),(78,175)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
def lastCode (v q : ℕ) := if q = 175 then shortCode v else code q

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
def block (k v : ℕ) (t : ℕ × ℕ) : Finset ℕ :=
  {word k 0, word k 1, code t.1, lastCode v t.2}

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
def catalog (k v : ℕ) := (pairs k).toFinset.image (block k v)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
def possible (k v : ℕ) (t : ℕ × ℕ) : Bool :=
  decide (t.1 ∈ I \ L) && decide (t.2 = 175 ∨ t.2 ∈ I \ L) &&
    Family.can (word k 0) (word k 1) (code t.1) (lastCode v t.2)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem cert :
    ∀ k ∈ [7,11], ∀ v ∈ group 25,
      (catalog k v).card = 24 ∧
      (∀ s ∈ catalog k v, s.card = 4 ∧ ∀ a ∈ s, a < 2^171) ∧
      ∀ t ∈ pairs k, possible k v t = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem paint_inj {a b : ℕ} (ha : a < 2^171) (hb : b < 2^171)
    (e : paint a = paint b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < 171
  · have g : x ∈ paint a ↔ x ∈ paint b := by rw [e]
    exact Bool.eq_iff_iff.mpr (by simpa [paint, show x ∈ D from mem_range.mpr hx] using g)
  have atBit (z : ℕ) (hz : z < 2^171) : z.testBit x = false := by
    have h : (z % (2 ^ 171)).testBit x = false := by
      rw [Nat.testBit_mod_two_pow]
      simp [hx]
    rw [Nat.mod_eq_of_lt hz] at h
    exact h
  exact (atBit a ha).trans (atBit b hb).symm

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
def asRows (s : Finset ℕ) := s.image paint

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem recover {s t : Finset ℕ} (hs : ∀ z ∈ s, z < 2^171)
    (ht : ∀ z ∈ t, z < 2^171) (e : asRows s = asRows t) : s ⊆ t := by
  intro x hx
  have h : paint x ∈ asRows s := mem_image_of_mem paint hx
  rw [e] at h
  obtain ⟨y, hy, eq⟩ := mem_image.mp h
  exact paint_inj (ht y hy) (hs x hx) eq ▸ hy

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem realize {k i j u v : ℕ} {t : ℕ × ℕ}
    (h : possible k v t = true) (hc : (asRows (block k v t)).card = 4) :
    asRows (block k v t) ∈ quads (B ∪ deck k i j u v) := by
  simp only [possible, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hx, hy⟩, ok⟩ := h
  have sub : couple k ⊆ B ∪ deck k i j u v :=
    fun _ hu => mem_union_right _ (mem_union_left _ hu)
  have ha : paint (word k 0) ∈ B ∪ deck k i j u v :=
    sub (mem_image_of_mem (showrow k) (mem_range.mpr (by decide : 0 < 2)))
  have hb : paint (word k 1) ∈ B ∪ deck k i j u v :=
    sub (mem_image_of_mem (showrow k) (mem_range.mpr (by decide : 1 < 2)))
  have hc' : paint (code t.1) ∈ B ∪ deck k i j u v := mem_union_left _ (mem_image_of_mem r hx)
  have hd : paint (lastCode v t.2) ∈ B ∪ deck k i j u v := by
    unfold lastCode
    split
    · rw [paint_shortCode]
      exact mem_union_right _ (mem_union_right _ (mem_image_of_mem cut (by simp [passive])))
    next hn => exact mem_union_left _ (mem_image_of_mem r (hy.resolve_left hn))
  obtain ⟨m, hp, ea, eb, ec, ed⟩ := Family.together ok
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, hc⟩, m, hp, ?_⟩
  · rw [asRows, block, image_insert, image_insert, image_insert, image_singleton,
      insert_subset_iff, insert_subset_iff, insert_subset_iff, singleton_subset_iff]
    exact ⟨ha, hb, hc', hd⟩
  · rw [asRows, block, image_insert, image_insert, image_insert, image_singleton]
    simp [ea, eb, ec, ed]

end Quad

open Quad in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem quadBound {k i j u v : ℕ} (hk : k = 7 ∨ k = 11) (hp : Params i j u v) :
    24 ≤ (quads (B ∪ deck k i j u v)).card := by
  have km : k ∈ [7,11] := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hk
  obtain ⟨size, info, good⟩ := Quad.cert k km v hp.2.2.2.1
  have inj : Set.InjOn asRows (↑(catalog k v) : Set (Finset ℕ)) := by
    intro s hs t ht e
    exact Subset.antisymm (recover (info s hs).2 (info t ht).2 e)
      (recover (info t ht).2 (info s hs).2 e.symm)
  have sub : (catalog k v).image asRows ⊆ quads (B ∪ deck k i j u v) := by
    intro C hC
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hC
    have sz : (asRows s).card = 4 := by
      have ii : Set.InjOn paint (↑s : Set ℕ) :=
        fun a ha b hb => paint_inj ((info s hs).2 a ha) ((info s hs).2 b hb)
      exact (card_image_of_injOn ii).trans (info s hs).1
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    exact realize (good t (List.mem_toFinset.mp ht)) sz
  simpa only [card_image_of_injOn inj, size] using card_le_card sub

end F.OX
