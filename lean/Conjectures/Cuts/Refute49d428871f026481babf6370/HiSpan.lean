import Conjectures.Cuts.Refute49d428871f026481babf6370.HiSphere

namespace RH.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S : Finset ℕ}

open scoped symmDiff

def Closed (W : Finset ℕ) :=
  W ⊆ L ∧ 0 ∈ W ∧ ∀ i ∈ W, ∀ j ∈ W, i ^^^ j ∈ W

def extend (W : Finset ℕ) (x : ℕ) := W ∪ W.image (fun j => j ^^^ x)

lemma closed0 : Closed {0} := by
  simp [Closed,L]

lemma enlarge {W : Finset ℕ} {x : ℕ} (h : Closed W) (hx : x < 16) (hn : x ∉ W) :
    Closed (extend W x) ∧ (extend W x).card = W.card * 2 := by
  have left {v : ℕ} (hv : v ∈ W) : v ∈ extend W x := mem_union_left _ hv
  have right {v : ℕ} (hv : v ∈ W) : v ^^^ x ∈ extend W x :=
    mem_union_right _ (mem_image_of_mem _ hv)
  refine ⟨⟨?_,left h.2.1,?_⟩,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact h.1 hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (lim (mem_range.mp (h.1 hv)) hx)
  · intro i hi j hj
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact left (h.2.2 i hi j hj)
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
      rw [← Nat.xor_assoc]
      exact right (h.2.2 i hi v hv)
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      rw [Nat.xor_comm _ j,←Nat.xor_assoc]
      exact right (h.2.2 j hj v hv)
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
      rw [Nat.xor_assoc,Nat.xor_left_comm x w,Nat.xor_self,Nat.xor_zero]
      exact left (h.2.2 v hv w hw)
  · have hd : Disjoint W (W.image fun j => j ^^^ x) := by
      rw [Finset.disjoint_left]
      intro i hi hm
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      apply hn
      simpa using h.2.2 v hv _ hi
    have hi : Function.Injective (fun j => j ^^^ x) := by
      intro i j he
      simpa using congrArg (fun k => k ^^^ x) he
    rw [extend,card_union_of_disjoint hd,card_image_of_injective _ hi,mul_two]

lemma span_facts {a b c : ℕ} (ha : a < 16) (hb : b < 16) (hc : c < 16)
    (ha0 : a ≠ 0) (hab : a < b) (hbc : b < c) (hcx : c ≠ a ^^^ b) :
    Closed (spans a b c) ∧ (spans a b c).card = 8 := by
  have he : spans a b c = extend (extend (extend {0} a) b) c := by
    ext x
    simp [spans,extend]
    tauto
  rw [he]
  obtain ⟨h1,e1⟩ := enlarge closed0 ha (by simp [ha0])
  obtain ⟨h2,e2⟩ := enlarge h1 hb (by simp [extend];omega)
  obtain ⟨h3,e3⟩ := enlarge h2 hc (by simp [extend];omega)
  exact ⟨h3,by rw [e3,e2,e1,card_singleton]⟩

/- A representative outside a three-dimensional subspace can be taken
with at most three active rows. Otherwise there are at most two free rows,
so two of the eight labels agree outside the chosen support. Their sum
gives a nonzero subspace vector supported inside it. -/
lemma fourth (h : O3.Model U Y S) (hz : (Z Y).card = 1)
    {W : Finset ℕ} (hw : Closed W) (h8 : W.card = 8) :
    ∃ d ∈ few Y 3, d ∉ W := by
  let A := L \ W
  have hA : A.Nonempty := by
    rw [← card_pos,show A = L \ W from rfl,card_sdiff_of_subset hw.1,h8,L,card_range]
    decide
  obtain ⟨d,hd,hmin⟩ := exists_min_image A (fun i => count (Y i)) hA
  obtain ⟨hdL,hdW⟩ := mem_sdiff.mp hd
  have hd1 := mem_range.mp hdL
  have hd0 : Y d ≠ 0 := by
    intro he
    have he' := O3.Hi.injective h hz hd1 (by decide : 0 < 16)
      (he.trans (O3.Hi.yi0 h).symm)
    exact hdW (he'.symm ▸ hw.2.1)
  let f := fun i => support (Y i) \ support (Y d)
  have hin : Set.InjOn f ↑W := by
    intro i hi j hj he
    have hi1 := mem_range.mp (hw.1 hi)
    have hj1 := mem_range.mp (hw.1 hj)
    have hx := lim hi1 hj1
    have hu : support (Y (i ^^^ j)) ⊆ support (Y d) := by
      rw [h.yxor _ hi1 _ hj1,O3.Hi.xor_diff]
      intro t ht
      have he' := Finset.ext_iff.mp he t
      simp only [f,mem_sdiff] at he'
      rw [mem_symmDiff] at ht
      tauto
    have hm : d ^^^ (i ^^^ j) ∈ A := by
      refine mem_sdiff.mpr ⟨mem_range.mpr (lim hd1 hx),fun hm => hdW ?_⟩
      simpa using hw.2.2 _ hm _ (hw.2.2 i hi j hj)
    have hsub : support (Y (d ^^^ (i ^^^ j))) ⊆ support (Y d) := by
      rw [h.yxor _ hd1 _ hx,O3.Hi.xor_diff]
      exact symmDiff_subset_union.trans (union_subset Subset.rfl hu)
    have hs := eq_of_subset_of_card_le hsub (hmin _ hm)
    have hy := support_eq (h.ybound _ (lim hd1 hx)) (h.ybound d hd1) hs
    have heq := O3.Hi.injective h hz (lim hd1 hx) hd1 hy
    exact Nat.xor_eq_zero_iff.mp (by simpa using congrArg (fun x => d ^^^ x) heq)
  have hc : W.card ≤ (S \ support (Y d)).powerset.card := by
    apply card_le_card_of_injOn f _ hin
    intro i hi
    exact mem_powerset.mpr (sdiff_subset_sdiff (h.sub i (mem_range.mp (hw.1 hi))) Subset.rfl)
  rw [h8,card_powerset,card_sdiff_of_subset (h.sub _ hd1)] at hc
  refine ⟨d,mem_filter.mpr ⟨hdL,hd0,?_⟩,hdW⟩
  unfold count
  have hs := h.small
  by_contra! hn
  have hh : 2^(S.card - (support (Y d)).card) ≤ 2^2 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

end RH.Hi

