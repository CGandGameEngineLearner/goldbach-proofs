import Mathlib

open ConjClasses Finset

private lemma evenClass : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ c : ConjClasses G, c ≠ ConjClasses.mk (1 : G) ∧ Even (Nat.card c.carrier)) := by
  classical
  rintro G _ _ hd ⟨z,hz⟩
  have ex : ∃ x : G, x⁻¹ ≠ x := by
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

theorem Conjectures.PaperProblems.MarkelDistinctSylowTwoProperNontrivial : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ P : Sylow 2 G, (P : Subgroup G) ≠ ⊥ ∧ (P : Subgroup G) ≠ ⊤) := by
  classical
  intro G _ _ hd hx
  obtain ⟨c,_,he⟩ := evenClass G hd hx
  obtain ⟨x,rfl⟩ := c.exists_rep
  have e := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
  rw [ConjAct.card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, ConjAct.orbit_eq_carrier_conjClasses] at e
  have dv : 2 ∣ Nat.card G := (even_iff_two_dvd.mp he).trans ⟨_,e.symm⟩
  let P : Sylow 2 G := Classical.arbitrary _
  refine ⟨P,?_,?_⟩
  · intro h
    apply P.not_dvd_index
    rw [h, Subgroup.index_bot]
    exact dv
  · intro h
    obtain ⟨y,hy⟩ := hx
    letI : Nontrivial G := ⟨y,1,hy⟩
    have hg : IsPGroup 2 G := P.isPGroup.of_surjective (P : Subgroup G).subtype
      (fun z => ⟨⟨z,h.symm ▸ Subgroup.mem_top z⟩,rfl⟩)
    exact hg.bot_lt_center.not_ge (fun z hz => Subgroup.mem_bot.mpr (centralTrivial hd z hz))
