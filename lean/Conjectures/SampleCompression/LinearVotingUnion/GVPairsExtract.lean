import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion.GVPairsMany

namespace GV.Pairs

open Finset

variable {P : Type} [LinearOrder P] {S W : Finset P} {b : P → Bool} {m : ℕ}

namespace Slots

variable (q : Slots S W b m)

def coords (v : Fin m → Bool) : (Fin m ⊕ ↥W) → P
  | .inl i => q.pt i (v i)
  | .inr x => x.val

theorem coords_inj (v : Fin m → Bool) : Function.Injective (q.coords v) := by
  have ne (i : Fin m) (x : ↥W) : q.pt i (v i) ≠ x.val := by
    rcases q.clear i x.val x.property with h | h
    · exact (h (v i)).ne
    · exact (h (v i)).ne'
  have inc : StrictMono (fun i => q.pt i (v i)) :=
    fun i j hij => q.sep i j hij _ _
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (inc.injective h)
    | inr x => exact (ne i x h).elim
  | inr x =>
    cases b with
    | inl j => exact (ne j x h.symm).elim
    | inr y => exact congrArg Sum.inr (Subtype.ext h)

theorem coords_lt (v w : Fin m → Bool) (x y : Fin m ⊕ ↥W)
    (h : q.coords v x < q.coords v y) : q.coords w x < q.coords w y := by
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      have inc : StrictMono (fun i => q.pt i (v i)) :=
        fun i j hij => q.sep i j hij _ _
      exact q.sep i j (inc.lt_iff_lt.mp h) _ _
    | inr y =>
      rcases q.clear i y.val y.property with h' | h'
      · exact h' _
      · exact ((h' (v i)).not_ge h.le).elim
  | inr x =>
    cases y with
    | inl j =>
      rcases q.clear j x.val x.property with h' | h'
      · exact ((h' (v j)).not_ge h.le).elim
      · exact h' _
    | inr y => exact h

end Slots

theorem enumLift {A : Type} [Fintype A] {n : ℕ} (g : A → P) (hg : Function.Injective g)
    (hn : Fintype.card A = n) : ∃ o : Fin n ≃ A, StrictMono (fun i => g (o i)) := by
  let _ : LinearOrder A := LinearOrder.lift' g hg
  let o := Fintype.orderIsoFinOfCardEq _ hn
  exact ⟨o.toEquiv, fun i j h => o.strictMono h⟩

theorem extract {S T R : Finset P} {b : P → Bool} {m k : ℕ}
    (hT : T ⊆ S) (hR : R ⊆ S) (t : T.card ≤ k) (r : R.card ≤ k)
    (h : Many S b (m + 2*k)) :
    ∃ f : (Fin m → Bool) → (Fin (m + 2*k) ↪o P),
    ∃ J L : Finset (Fin (m + 2*k)),
      (∀ v, (univ.image (f v)) ⊆ S ∧ J.image (f v) = T ∧ L.image (f v) = R) ∧
      ∀ v v', (∀ i, b (f v i) = b (f v' i)) → v = v' := by
  classical
  have hsize : (T ∪ R).card ≤ 2*k := (card_union_le T R).trans (by omega)
  have hn : 2*k ≤ S.card := by have := many_card h; omega
  obtain ⟨W,hw,hs,hc⟩ := exists_subsuperset_card_eq (union_subset hT hR) hsize hn
  obtain ⟨q⟩ := find_slots (W := W) (m := m) h (by omega)
  let base : Fin m → Bool := fun _ => false
  have hd : Fintype.card (Fin m ⊕ ↥W) = m + 2*k := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hc]
  obtain ⟨o,ho⟩ := enumLift _ (q.coords_inj base) hd
  have hi (v : Fin m → Bool) : StrictMono (fun i => q.coords v (o i)) := by
    intro i j hij
    exact q.coords_lt base v (o i) (o j) (ho hij)
  let f (v : Fin m → Bool) := OrderEmbedding.ofStrictMono _ (hi v)
  have rep {A : Finset P} (hA : A ⊆ W) :
      ∃ I : Finset (Fin (m + 2*k)), ∀ v, I.image (f v) = A := by
    let I := univ.filter fun i => ∃ x : ↥W, o i = Sum.inr x ∧ x.val ∈ A
    refine ⟨I, ?_⟩
    intro v
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨x,hx,ha⟩ := (mem_filter.mp hi).2
      change q.coords v (o i) ∈ A
      rw [hx]
      exact ha
    · intro hp
      let x : ↥W := ⟨p,hA hp⟩
      obtain ⟨i,hi⟩ := o.surjective (Sum.inr x)
      refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, x, hi, hp⟩, ?_⟩
      change q.coords v (o i) = p
      rw [hi]
      rfl
  obtain ⟨J,hJ⟩ := rep (subset_union_left.trans hw)
  obtain ⟨L,hL⟩ := rep (subset_union_right.trans hw)
  refine ⟨f,J,L, fun v => ⟨?_,hJ v,hL v⟩, ?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    change q.coords v (o i) ∈ S
    cases o i with
    | inl j => exact q.mem _ _
    | inr x => exact hs x.property
  · intro v w he
    funext j
    obtain ⟨i,hi⟩ := o.surjective (Sum.inl j)
    have hh : b (q.coords v (o i)) = b (q.coords w (o i)) := he i
    rw [hi] at hh
    change b (q.pt j (v j)) = b (q.pt j (w j)) at hh
    cases hv : v j <;> cases hw : w j <;> simp only [hv,hw] at hh
    · rfl
    · exact (q.diff j hh).elim
    · exact (q.diff j hh.symm).elim
    · rfl

end GV.Pairs
