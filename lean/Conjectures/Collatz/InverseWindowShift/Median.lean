import Conjectures.Collatz.InverseWindowShift.Defs

/- Windows are half-open. Place their common boundary at the upper median
of the cluster so that neither side loses more than the rounding error. -/
namespace IWIN
open Branch26 Finset IRAD

def tight (m : ℕ) (C : Finset ℕ) : Prop := ∀ x ∈ C, ∀ y ∈ C, y < x + 2^m

variable {m n p k y : ℕ} {C S : Finset ℕ}

theorem cluster (hm : m ≤ n) (hlo : 3^k < y) (hhi : y < 2*3^k) :
    let C := hits n m k y (3^k)
    C ⊆ pool n y ∧ (∀ x ∈ C, 2^m ≤ x) ∧ tight m C := by
  intro C
  refine ⟨fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩,?_,?_⟩
  · intro x hx
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans (mem_Ico.mp (mem_filter.mp hx).1).1
  · intro x hx z hz
    have hb := (mem_filter.mp hx).2.2
    obtain ⟨hzi,hz',_⟩ := mem_filter.mp hz
    have hw := Branch26.weight hzi (by rw [hz'];exact hlo) (by rw [hz'];exact hhi)
    have he := affine n z
    rw [hw,hz'] at he
    apply Nat.lt_of_mul_lt_mul_left (a:=3^k)
    rw [Nat.mul_add,mul_comm (3^k) (2^m)]
    omega

private theorem split_cluster (hs : C ⊆ S) (hc : 0 < C.card)
    (hm : ∀ x ∈ C, 2^m ≤ x) (ht : tight m C) :
    ∃ t, 2^m ≤ t ∧ C.card / 2 ≤ (win m (t-2^m) S).card ∧
      C.card / 2 ≤ (win m t S).card := by
  let j : Fin C.card := ⟨C.card / 2,by omega⟩
  let f : Fin C.card ↪o ℕ := C.orderEmbOfFin rfl
  have hf (i) : f i ∈ C := C.orderEmbOfFin_mem rfl i
  have hp := hm _ (hf j)
  refine ⟨f j,hp,?_,?_⟩
  · have he : C.card / 2 = (Iio j).card := by rw [Fin.card_Iio]
    rw [he]
    apply card_le_card_of_injOn f _ f.injective.injOn
    intro i hi
    have hl : f i < f j := f.strictMono (mem_Iio.mp hi)
    have hu := ht _ (hf i) _ (hf j)
    exact mem_filter.mpr ⟨hs (hf i),by omega,by omega⟩
  · have he : C.card / 2 ≤ (Ici j).card := by rw [Fin.card_Ici];unfold j;dsimp;omega
    apply he.trans
    apply card_le_card_of_injOn f _ f.injective.injOn
    intro i hi
    exact mem_filter.mpr ⟨hs (hf i),f.monotone (mem_Ici.mp hi),ht _ (hf j) _ (hf i)⟩

theorem attain (hs : C ⊆ S) (hm : ∀ x ∈ C, 2^m ≤ x) (ht : tight m C)
    (hp : 0 < p) (hp' : p ≤ 2) :
    ∃ a : Fin p → ℕ, sep m a ∧ ∀ i, C.card / p ≤ (win m (a i) S).card := by
  by_cases hc : C.card = 0
  · refine ⟨fun i => i.val * 2^m,?_,fun _ => by simp [hc]⟩
    intro i j hij
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hij
  have hn := card_pos.mp (Nat.pos_of_ne_zero hc)
  rcases show p = 1 ∨ p = 2 by omega with rfl | rfl
  · refine ⟨fun _ => C.min' hn,fun i j hij => by omega,fun i => ?_⟩
    rw [Nat.div_one]
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨hs hx,C.min'_le _ hx,ht _ (C.min'_mem hn) _ hx⟩
  · obtain ⟨t,ht',hl,hu⟩ := split_cluster hs (Nat.pos_of_ne_zero hc) hm ht
    refine ⟨fun i => if i.val = 0 then t-2^m else t,?_,?_⟩
    · intro i j hij
      dsimp only
      rw [ite_eq_left (by omega : i.val = 0),ite_eq_right (by omega : j.val ≠ 0)]
      omega
    · intro i
      dsimp only
      split
      · exact hl
      · exact hu

theorem empty_window (ht : tight m C) (hp : 3 ≤ p)
    {a : Fin p → ℕ} (ha : sep m a) : ∃ i, win m (a i) C = ∅ := by
  let u : Fin p := ⟨0,by omega⟩
  let v : Fin p := ⟨1,by omega⟩
  let w : Fin p := ⟨2,by omega⟩
  have huv := ha u v (by exact Nat.zero_lt_one)
  have hvw := ha v w (by exact Nat.lt_succ_self 1)
  by_contra! hall
  obtain ⟨x,hx⟩ := hall u
  obtain ⟨y,hy⟩ := hall w
  obtain ⟨hx,_,hux⟩ := mem_filter.mp hx
  obtain ⟨hy,hwy,_⟩ := mem_filter.mp hy
  have h := ht _ hx _ hy
  omega

theorem total_windows (C : Finset ℕ) {a : Fin p → ℕ} (ha : sep m a) :
    (∑ i, (win m (a i) C).card) ≤ C.card := by
  have hd : (↑(univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint
      (fun i => win m (a i) C) := by
    intro i _ j _ hne
    rw [Function.onFun,disjoint_left]
    intro x hx hy
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hx
    obtain ⟨_,hl',hu'⟩ := mem_filter.mp hy
    rcases lt_or_gt_of_ne hne with h|h
    · have := ha _ _ h; omega
    · have := ha _ _ h; omega
  rw [← card_biUnion hd]
  apply card_le_card
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp hi).1

end IWIN
