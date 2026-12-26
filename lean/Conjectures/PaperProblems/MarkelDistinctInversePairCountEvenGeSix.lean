import Mathlib

open ConjClasses Finset

private lemma existsMoving : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ x : G, x⁻¹ ≠ x) := by
  classical
  rintro G _ _ hd ⟨z,hz⟩
  by_contra! inv
  have comm (x y : G) : x*y = y*x := by
    calc
      _ = (x*y)⁻¹ := (inv _).symm
      _ = _ := by rw [mul_inv_rev,inv y,inv x]
  have hs (x : G) : (ConjClasses.mk x).carrier = {x} := by
    ext y
    rw [mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj, Set.mem_singleton_iff]
    constructor
    · intro hy
      obtain ⟨g,he⟩ := isConj_iff.mp hy.symm
      rw [← he, comm g x, mul_inv_cancel_right]
    · rintro rfl
      exact IsConj.refl _
  have h := hd (ConjClasses.mk z) (ConjClasses.mk (1:G)) (by
    simp only [Nat.card_coe_set_eq,hs,Set.ncard_singleton])
  exact hz (by simpa [mk_eq_mk_iff_isConj] using h)

private lemma evenClass : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ c : ConjClasses G, c ≠ ConjClasses.mk (1 : G) ∧ Even (Nat.card c.carrier)) := by
  classical
  rintro G _ _ hd ⟨z,hz⟩
  have ex := existsMoving G hd ⟨z,hz⟩
  obtain ⟨x,hx⟩ := ex
  have inverse (a b : G) (he : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
    obtain ⟨g,rfl⟩ := isConj_iff.mp he
    exact isConj_iff.mpr ⟨g,by group⟩
  have eq : ConjClasses.mk x = ConjClasses.mk x⁻¹ := by
    apply hd
    simp only [Nat.card_coe_set_eq]
    apply Set.ncard_congr (fun z _ => z⁻¹)
    · intro z hz
      simp only [mem_carrier_iff_mk_eq,mk_eq_mk_iff_isConj] at *
      exact inverse _ _ hz
    · intro a b _ _ e
      exact inv_injective e
    · intro z hz
      refine ⟨z⁻¹,?_,inv_inv _⟩
      simp only [mem_carrier_iff_mk_eq,mk_eq_mk_iff_isConj] at hz ⊢
      simpa using inverse _ _ hz
  have nx : x ≠ 1 := by rintro rfl; simp at hx
  refine ⟨ConjClasses.mk x,by simpa [mk_eq_mk_iff_isConj] using nx,?_⟩
  let S := (ConjClasses.mk x).carrier.toFinset
  have count : ∑ _i ∈ S, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun g _ => g⁻¹) ?_ ?_ ?_ ?_
    · intros; decide
    · intro y hy _ e
      have cy := (Set.mem_toFinset.mp hy)
      rw [mem_carrier_iff_mk_eq,mk_eq_mk_iff_isConj] at cy
      obtain ⟨a,rfl⟩ := isConj_iff.mp cy
      apply hx
      rw [mul_inv_rev,mul_inv_rev,inv_inv,e,mul_assoc]
    · intro y hy
      apply Set.mem_toFinset.mpr
      rw [mem_carrier_iff_mk_eq,eq,mk_eq_mk_iff_isConj]
      apply inverse
      simpa only [S,Set.mem_toFinset,mem_carrier_iff_mk_eq,mk_eq_mk_iff_isConj] using hy
    · exact fun _ _ => inv_inv _
  rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
  simpa [S] using count

private lemma invMoves : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ z g : G, orderOf z = 2 ∧ g * z * g⁻¹ ≠ z) := by
  classical
  intro G _ _ hd hx
  obtain ⟨c,_,he⟩ := evenClass G hd hx
  obtain ⟨x,rfl⟩ := c.exists_rep
  have e := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
  rw [ConjAct.card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, ConjAct.orbit_eq_carrier_conjClasses] at e
  have dv : 2 ∣ Nat.card G := (even_iff_two_dvd.mp he).trans ⟨_,e.symm⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' 2 dv
  by_contra! bad
  have sz : (ConjClasses.mk z).carrier = {z} := by
    ext y
    rw [mem_carrier_iff_mk_eq,mk_eq_mk_iff_isConj,Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨g,eg⟩ := isConj_iff.mp h.symm
      exact eg.symm.trans (bad z g hz)
    · rintro rfl
      exact IsConj.refl _
  have s1 : (ConjClasses.mk (1:G)).carrier = {1} := by
    ext y
    simp [mem_carrier_iff_mk_eq,mk_eq_mk_iff_isConj]
  have same := hd (ConjClasses.mk z) (ConjClasses.mk (1:G)) (by
    rw [sz,s1,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_singleton,Set.ncard_singleton])
  have h : z = 1 := by simpa [mk_eq_mk_iff_isConj] using same
  simp [h] at hz

private theorem pairInv : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ z w : G, orderOf z = 2 ∧ orderOf w = 2 ∧ z ≠ w) := by
  intro G _ _ h e
  obtain ⟨z,g,hz,hg⟩ := invMoves G h e
  exact ⟨z,g*z*g⁻¹,hz, ((MulAut.conj g).orderOf_eq z).trans hz, Ne.symm hg⟩


/-- A symmetric layer containing no square roots of one misses at least four elements
as soon as the ambient finite group has two distinct involutions. -/
private theorem even_gap {G : Type} [Group G] [Fintype G] (P : G → Prop)
    (one : ¬P 1) (inv : ∀ x, P x⁻¹ ↔ P x) (two : ∀ x, orderOf x = 2 → ¬P x)
    {a b : G} (ha : orderOf a = 2) (hb : orderOf b = 2) (ne : a ≠ b) :
    Even (Nat.card {x // P x}) ∧ Nat.card {x // P x} + 4 ≤ Nat.card G := by
  classical
  let U := Finset.univ.filter P
  have e : Even (Fintype.card G) := even_iff_two_dvd.mpr (ha ▸ orderOf_dvd_card)
  have eq : Nat.card {x // P x} = U.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have count : ∑ _x ∈ U, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
    · intros; decide
    · intro x hx _ he
      have h := (Finset.mem_filter.mp hx).2
      have hne : x ≠ 1 := by rintro rfl; exact one h
      apply two x _ h
      apply orderOf_eq_prime _ hne
      rw [sq]
      exact mul_eq_one_iff_eq_inv.mpr he.symm
    · intro x hx
      simpa [U, inv] using hx
    · exact fun _ _ => inv_inv _
  have ev : Even U.card := by
    rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
    simpa using count
  have large : 3 ≤ (Finset.univ.filter (fun x => ¬P x)).card := by
    have an : a ≠ 1 := by rintro rfl; simp at ha
    have bn : b ≠ 1 := by rintro rfl; simp at hb
    have c : ({1,a,b} : Finset G) ⊆ Finset.univ.filter (fun x => ¬P x) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp [one]
      · simp [two x ha]
      · simp [two x hb]
    simpa [ne, an.symm,bn.symm] using Finset.card_le_card c
  have cut := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [Finset.card_univ] at cut
  rw [eq, Nat.card_eq_fintype_card]
  refine ⟨ev, ?_⟩
  obtain ⟨i,hi⟩ := ev
  obtain ⟨j,hj⟩ := e
  unfold U at *
  omega

private lemma countBound (G : Type) [Group G] [Fintype G] [Nontrivial G]
    (hd : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    Even (Nat.card G) ∧ 6 ≤ Nat.card G := by
  classical
  obtain ⟨z,hz⟩ := exists_ne (1:G)
  obtain ⟨a,b,ha,hb,ne⟩ := pairInv G hd ⟨z,hz⟩
  have e : Even (Fintype.card G) := even_iff_two_dvd.mpr (ha ▸ orderOf_dvd_card)
  have two (x : G) (h : orderOf x = 2) : ¬(x⁻¹ ≠ x) := by
    have q := pow_orderOf_eq_one x
    rw [h, sq] at q
    exact not_not.mpr (mul_eq_one_iff_eq_inv.mp q).symm
  obtain ⟨ev,bound⟩ := even_gap (fun x : G => x⁻¹ ≠ x) (by simp)
    (by intro x; simp [ne_comm]) two ha hb ne
  obtain ⟨x,hx⟩ := existsMoving G hd ⟨z,hz⟩
  let _ : Nonempty {x : G // x⁻¹ ≠ x} := ⟨⟨x,hx⟩⟩
  have pos : 0 < Nat.card {x : G // x⁻¹ ≠ x} := Nat.card_pos
  obtain ⟨i,hi⟩ := ev
  refine ⟨by rwa [Nat.card_eq_fintype_card], by omega⟩

theorem Conjectures.PaperProblems.MarkelDistinctInversePairCountEvenGeSix : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {p : G × G // p.2 = p.1⁻¹}) ∧ 6 ≤ Nat.card {p : G × G // p.2 = p.1⁻¹}) := by
  classical
  intro G _ _ _ hd
  let e : {p : G × G // p.2 = p.1⁻¹} ≃ G :=
    { toFun := fun p => p.val.1
      invFun := fun x => ⟨(x,x⁻¹),rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl p.property.symm)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  exact countBound G hd
