import Conjectures.TriangleLogSaving.Oo02.Final

namespace ON04
open OO02 OF04 OF05 Finset
open scoped Classical
noncomputable section

def changeable (t : Bool) (k : ℕ) (C E : Finset ℕ) :=
  ∀ H ∈ (V t).powerset, C ∉ H → E ∉ H → 1 ≤ H.card → H.card ≤ k →
    (works t (insert C H) ↔ works t (insert E H))

def cls (t : Bool) (k : ℕ) (C : Finset ℕ) :=
  (V t).filter fun E => changeable t k C E

-- Adding cuts preserves recovery even when the erased cut is new.
lemma monotone {t : Bool} {H K : Family} (hc : H.Nonempty) (sub : H ⊆ K)
    (hw : works t H) : works t K := by
  obtain ⟨C,hC⟩ := hc
  intro E _ w v pw pv hs
  have hsub : OF02Frame.oldS ∪ H ⊆ OF02Frame.oldS ∪ K := union_subset_union Subset.rfl sub
  by_cases he : E ∈ OF02Frame.oldS ∪ H
  · apply hw E he w v pw pv
    intro A ha
    obtain ⟨hne,hm⟩ := mem_erase.mp ha
    exact hs A (mem_erase.mpr ⟨hne,hsub hm⟩)
  · apply hw C (mem_union.mpr (.inr hC)) w v pw pv
    intro A ha
    have hm := (mem_erase.mp ha).2
    exact hs A (mem_erase.mpr ⟨fun h => he (h ▸ hm),hsub hm⟩)

lemma fail_iff {t : Bool} {H : Family} (h : H ⊆ V t) (hc : 2 ≤ H.card) :
    ¬ works t H ↔ ∃ i < size t, H ⊆ block t i := by
  refine ⟨cover t H h hc,?_⟩
  rintro ⟨i,hi,hsub⟩ hw
  exact bad_all t i hi (monotone (card_pos.mp (by omega)) hsub hw)

def univMask (t : Bool) : ℕ := 2 ^ size t - 1
def labels (t : Bool) := (items t).map Prod.snd
def joint (t : Bool) (L : List ℕ) := L.foldl (· &&& ·) (univMask t)

lemma fold_iff {L : List ℕ} {a i : ℕ} :
    (L.foldl (· &&& ·) a).testBit i = true ↔
      a.testBit i = true ∧ ∀ v ∈ L, v.testBit i = true := by
  induction L generalizing a with
  | nil => simp
  | cons v L ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_and,Bool.and_eq_true,List.forall_mem_cons,and_assoc]

lemma joint_iff {t : Bool} {L : List ℕ} {i : ℕ} :
    (joint t L).testBit i = true ↔ i < size t ∧ ∀ v ∈ L, v.testBit i = true := by
  rw [joint,fold_iff,univMask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

lemma item_mem {t : Bool} {e : Item} (he : e ∈ items t) : pairSet e.1 ∈ V t :=
  mem_filter.mpr (OF04.one (in_candidates he))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
lemma insert_iff {t : Bool} {H : Family} {e : Item} {L : List ℕ}
    (he : e ∈ items t) (hv : H ⊆ V t) (hH : H.Nonempty) (ha : pairSet e.1 ∉ H)
    (hl : ∀ i, H ⊆ block t i ↔ ∀ v ∈ L, v.testBit i = true) :
    works t (insert (pairSet e.1) H) ↔ (e.2 &&& joint t L) = 0 := by
  have hsize : 2 ≤ (insert (pairSet e.1) H).card := by
    rw [card_insert_of_notMem ha]
    have := card_pos.mpr hH
    omega
  have hp := fail_iff (insert_subset (item_mem he) hv) hsize
  have bit (i : ℕ) : (e.2 &&& joint t L).testBit i = true ↔
      i < size t ∧ insert (pairSet e.1) H ⊆ block t i := by
    rw [Nat.testBit_and,Bool.and_eq_true,joint_iff,insert_subset_iff,has_bit he,hl]
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩, fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
  constructor
  · intro hw
    apply Nat.eq_of_testBit_eq
    intro i
    have hz : (e.2 &&& joint t L).testBit i ≠ true := by
      intro hi
      exact hp.mpr ⟨i,(bit i).mp hi⟩ hw
    simpa using Bool.eq_false_iff.mpr hz
  · intro hz
    by_contra hn
    obtain ⟨i,hi,hs⟩ := hp.mp hn
    have h := (bit i).mpr ⟨hi,hs⟩
    rw [hz] at h
    simp at h

lemma use_context {t : Bool} {k : ℕ} {e f : Item} (he : e ∈ items t) (hf : f ∈ items t)
    (hc : changeable t k (pairSet e.1) (pairSet f.1)) {L : List ℕ}
    (hl : ∀ v ∈ L, v ∈ labels t) (hne : 0 < L.length) (hk : L.length ≤ k)
    (ha : e.2 ∉ L) (hb : f.2 ∉ L) :
    (e.2 &&& joint t L = 0 ↔ f.2 &&& joint t L = 0) := by
  have ex (v : ℕ) (h : v ∈ L) : ∃ g ∈ items t, g.2 = v := List.mem_map.mp (hl v h)
  let pick : ℕ → Item := fun v => if h : v ∈ L then (ex v h).choose else ((0,0),0)
  have spec (v : ℕ) (h : v ∈ L) : pick v ∈ items t ∧ (pick v).2 = v := by
    simpa only [pick,dite_eq_left h] using (ex v h).choose_spec
  let row := fun v => pairSet (pick v).1
  let H := L.toFinset.image row
  have hrow (v : ℕ) (h : v ∈ L) : row v ∈ H :=
    mem_image_of_mem _ (List.mem_toFinset.mpr h)
  have hV : H ⊆ V t := by
    intro C hC
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hC
    exact item_mem (spec v (List.mem_toFinset.mp hv)).1
  have hH : H.Nonempty := by
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil L (List.ne_nil_of_length_pos hne)
    exact ⟨_,hrow v hv⟩
  have hsize : H.card ≤ k := card_image_le.trans ((List.toFinset_card_le L).trans hk)
  have notin {g : Item} (hg : g ∈ items t) (hn : g.2 ∉ L) : pairSet g.1 ∉ H := by
    intro h
    obtain ⟨v,hv,eq⟩ := mem_image.mp h
    have hvl := List.mem_toFinset.mp hv
    obtain ⟨h1,h2⟩ := spec v hvl
    have heq : pick v = g := OO02.inject h1 hg eq
    rw [heq] at h2
    exact hn (h2.symm ▸ hvl)
  have hbits (i : ℕ) : H ⊆ block t i ↔ ∀ v ∈ L, v.testBit i = true := by
    constructor
    · intro hs v hv
      obtain ⟨h1,h2⟩ := spec v hv
      have b := (has_bit (i:=i) h1).mp (hs (hrow v hv))
      rwa [h2] at b
    · intro hs C hC
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hC
      have hvl := List.mem_toFinset.mp hv
      obtain ⟨h1,h2⟩ := spec v hvl
      exact (has_bit (i:=i) h1).mpr (by rw [h2]; exact hs v hvl)
  have hA := notin he ha
  have hB := notin hf hb
  exact (insert_iff he hV hH hA hbits).symm.trans
    ((hc H (mem_powerset.mpr hV) hA hB (card_pos.mpr hH) hsize).trans
      (insert_iff hf hV hH hB hbits))

end
end ON04
