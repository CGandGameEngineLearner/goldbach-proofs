import Mathlib

open ConjClasses

private lemma centralTrivial {G : Type} [Group G] [Fintype G]
    (hd : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    (x : G) (hx : x ∈ Subgroup.center G) : x = 1 := by
  have hs (z : G) (hz : z ∈ Subgroup.center G) : (ConjClasses.mk z).carrier = {z} := by
    ext y
    rw [mem_carrier_iff_mk_eq,mk_eq_mk_iff_isConj,Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨g,eg⟩ := isConj_iff.mp h.symm
      rw [← eg, Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]
    · rintro rfl
      exact IsConj.refl _
  have e := hd (ConjClasses.mk x) (ConjClasses.mk (1:G)) (by
    rw [hs x hx, hs 1 (Subgroup.one_mem _), Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      Set.ncard_singleton, Set.ncard_singleton])
  simpa [mk_eq_mk_iff_isConj] using e

private lemma noncentral : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ¬ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ Subgroup.center G) := by
  rintro G _ _ hd ⟨x,hx⟩ h
  apply hx
  apply centralTrivial hd
  rw [Subgroup.mem_center_iff]
  intro g
  have e := centralTrivial hd _ (h (Subgroup.commutator_mem_commutator
    (Subgroup.mem_top g) (Subgroup.mem_top x)))
  rw [commutatorElement_def, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at e
  exact e

private lemma twoInDerived : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ x y : G, x ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ y ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y) := by
  intro G _ _ hd hx
  have h := noncentral G hd hx
  rw [SetLike.le_def] at h
  push Not at h
  obtain ⟨x,dx,hx'⟩ := h
  have nx : x ≠ 1 := by rintro rfl; exact hx' (Subgroup.one_mem _)
  rw [Subgroup.mem_center_iff] at hx'
  push Not at hx'
  obtain ⟨g,hg⟩ := hx'
  refine ⟨x,g*x*g⁻¹,dx,Subgroup.Normal.conj_mem _ dx g,nx,?_,?_⟩
  · intro e
    rw [mul_inv_eq_one] at e
    exact nx (mul_left_cancel (e.trans (mul_one g).symm))
  · intro e
    exact hg (mul_inv_eq_iff_eq_mul.mp e.symm)

theorem Conjectures.PaperProblems.MarkelDistinctDerivedCardGeThree : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → 3 ≤ Nat.card ↥⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆) := by
  classical
  intro G _ _ hd hx
  obtain ⟨x,y,hx,hy,nx,ny,ne⟩ := twoInDerived G hd hx
  let D := ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆
  let X : D := ⟨x,hx⟩
  let Y : D := ⟨y,hy⟩
  have a : X ≠ Y := fun e => ne (congrArg Subtype.val e)
  have b : X ≠ 1 := fun e => nx (congrArg Subtype.val e)
  have c : Y ≠ 1 := fun e => ny (congrArg Subtype.val e)
  have h := Finset.card_le_univ ({X,Y,1} : Finset D)
  rw [Nat.card_eq_fintype_card]
  simpa [a,b,c] using h
