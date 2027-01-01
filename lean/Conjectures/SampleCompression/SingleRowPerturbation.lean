import Mathlib
namespace Replay111


open Finset
variable {α β γ : Type} [DecidableEq β] [DecidableEq γ]

theorem untouched (K : Finset α) (bad : α → Finset β) (copies : Finset β)
    (t : ℕ) (cost : ∀ a ∈ K, (bad a).card ≤ t)
    (protect : K.card*t < copies.card) :
    ∃ b ∈ copies, ∀ a ∈ K, b ∉ bad a := by
  have ub : (K.biUnion bad).card ≤ K.card*t := by
    calc
      _ ≤ ∑ a ∈ K, (bad a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ K, t := sum_le_sum cost
      _ = _ := by simp
  by_contra! h
  have hs : copies ⊆ K.biUnion bad := by
    intro b hb
    obtain ⟨a,ha,hb'⟩ := h b hb
    exact mem_biUnion.mpr ⟨a,ha,hb'⟩
  exact (not_le.mpr protect) ((card_le_card hs).trans ub)

theorem earlier_hit (K U : Finset α) (bad : α → Finset β)
    (π : α → γ) (old : Finset γ) (copies : Finset β) (t : ℕ)
    (hu : U ⊆ K) (cost : ∀ a ∈ K, (bad a).card ≤ t)
    (protect : K.card*t < copies.card)
    (blocked : ∀ b ∈ copies, ∃ a ∈ U, π a ∈ old ∨ b ∈ bad a) :
    ∃ x ∈ U.image π, x ∈ old := by
  obtain ⟨b,hb,h0⟩ := untouched K bad copies t cost protect
  obtain ⟨a,ha,h⟩ := blocked b hb
  exact ⟨π a, mem_image.mpr ⟨a,ha,rfl⟩,h.resolve_right (h0 a (hu ha))⟩

theorem preferred_row (U : Finset α) (π : α → γ) (B : ℕ → Finset γ) (i : ℕ)
    (correct : ∀ a ∈ U, π a ∉ B i)
    (earlier : ∀ j < i, ∃ x ∈ U.image π, x ∈ B j) :
    Disjoint (U.image π) (B i) ∧
    ∀ j, Disjoint (U.image π) (B j) → i ≤ j := by
  constructor
  · refine disjoint_left.mpr ?_
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact correct a ha
  · intro j hj
    by_contra! h
    obtain ⟨x,hx,hb⟩ := earlier j h
    exact disjoint_left.mp hj hx hb

theorem protection_size (b k t : ℕ) (h : b < k) :
    b*t < (k-1)*t+1 := by
  have h0 : b ≤ k-1 := by omega
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right t h0)





end Replay111

set_option maxHeartbeats 2000000 in
theorem Conjectures.SampleCompression.SingleRowPerturbation : (by
  classical
  exact ∀ (X Z B I : Type) [DecidableEq X] [DecidableEq B] [Fintype I]
    (E : ℕ → Finset X) (π : Z → X) (D : Z → Finset (ℕ × B)) (C : Finset B)
    (K : Finset Z) (U : I → Finset Z) (r : I → ℕ) (c : I → B) (w : I → ℝ),
    K.card < C.card → (∀ z, (D z).card ≤ 1) →
    (∀ x (i : I), ∃ z, π z = x ∧ D z = {(r i,c i)}) →
    (∀ i, c i ∈ C ∧ U i ⊆ K) →
    (∀ i, ∀ z ∈ U i, π z ∉ E (r i) ∧ (r i,c i) ∉ D z) →
    (∀ i, ∀ j < r i, ∀ b ∈ C, ∃ z ∈ U i, π z ∈ E j ∨ (j,b) ∈ D z) →
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∀ z, (∑ i, if π z ∈ E (r i) ∨ (r i,c i) ∈ D z then w i else 0) ≤ 1/2) →
    (K.image π).card ≤ K.card ∧
    (∀ i, (U i).image π ⊆ K.image π ∧ Disjoint ((U i).image π) (E (r i)) ∧
      ∀ j, Disjoint ((U i).image π) (E j) → r i ≤ j) ∧
    ∀ x, (∑ i, if x ∈ E (r i) then w i else 0) < 1/2) := by
  classical
  intro X Z B I _ _ _ E π D C K U r c w size cost variants msg fit early nn total err
  refine ⟨Finset.card_image_le,?_,?_⟩
  · intro i
    refine ⟨Finset.image_mono π (msg i).2,Replay111.preferred_row (U i) π E (r i)
      (fun z h => (fit i z h).1) ?_⟩
    intro j lt
    let A := C.image (fun b => (j,b))
    have card : A.card = C.card := Finset.card_image_of_injective _
      (fun _ _ e => (Prod.mk.inj e).2)
    apply Replay111.earlier_hit K (U i) D π (E j) A 1 (msg i).2 (fun z _ => cost z)
    · simpa [card] using size
    intro y hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact early i j lt b hb
  intro x
  have aux : ∀ z, π z = x → ∀ i, (if x ∈ E (r i) then w i else 0) ≤
      (if π z ∈ E (r i) ∨ (r i,c i) ∈ D z then w i else 0) := by
    intro z hz i
    rw [hz]
    by_cases h : x ∈ E (r i)
    · simp [h]
    simp only [h, false_or, ite_false]
    split <;> simp [nn]
  have hit : ∃ i, 0 < w i ∧ x ∉ E (r i) := by
    by_contra! no
    have vi : Nonempty I := by
      by_contra empty
      have : IsEmpty I := not_nonempty_iff.mp empty
      simp at total
    obtain ⟨z,hz,_⟩ := variants x (Classical.choice vi)
    have u : (∑ i, w i) ≤ 1/2 := by
      refine le_trans (Finset.sum_le_sum ?_) (err z)
      intro i _
      by_cases h : 0 < w i
      · simp [hz,no i h]
      · simp [le_antisymm (not_lt.mp h) (nn i)]
    linarith
  obtain ⟨i,hi,clean⟩ := hit
  obtain ⟨z,hz,hd⟩ := variants x i
  refine lt_of_lt_of_le (Finset.sum_lt_sum (fun j _ => aux z hz j) ?_) (err z)
  exact ⟨i,Finset.mem_univ _,by simp [clean,hd,hi]⟩
