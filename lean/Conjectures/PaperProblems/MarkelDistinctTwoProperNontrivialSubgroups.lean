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

private lemma largeCyclic : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ H : Subgroup G, H ≠ ⊤ ∧ 3 ≤ Nat.card H) := by
  intro G _ _ h e
  obtain ⟨z,g,_,hg⟩ := invMoves G h e
  have nc : ¬ Commute g z := fun c => hg (by rw [c.eq,mul_inv_cancel_right])
  obtain ⟨x,hx⟩ : ∃ x : G, 3 ≤ orderOf x := by
    by_contra! small
    have inv (x : G) : x⁻¹ = x := by
      have po := orderOf_pos x
      rcases show orderOf x = 1 ∨ orderOf x = 2 by have := small x; omega with a|a
      · simp [orderOf_eq_one_iff.mp a]
      · apply inv_eq_of_mul_eq_one_right
        simpa only [a,pow_two] using pow_orderOf_eq_one x
    apply nc
    change g*z = z*g
    exact (inv (g*z)).symm.trans (by rw [mul_inv_rev, inv z, inv g])
  refine ⟨Subgroup.zpowers x,?_,by rwa [Nat.card_zpowers]⟩
  intro top
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (show g ∈ Subgroup.zpowers x by simp [top])
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (show z ∈ Subgroup.zpowers x by simp [top])
  exact nc (hi ▸ hj ▸ (Commute.refl x).zpow_zpow i j)

theorem Conjectures.PaperProblems.MarkelDistinctTwoProperNontrivialSubgroups : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ H K : Subgroup G, H ≠ K ∧ H ≠ ⊥ ∧ K ≠ ⊥ ∧ H ≠ ⊤ ∧ K ≠ ⊤) := by
  intro G _ _ h e
  obtain ⟨z,g,hz,hg⟩ := invMoves G h e
  obtain ⟨K,kt,ks⟩ := largeCyclic G h e
  have sz := (Nat.card_zpowers z).trans hz
  refine ⟨Subgroup.zpowers z,K,fun hi => by rw [hi] at sz; omega,
    fun hb => ?_,fun hb => ?_,fun ht => ?_,kt⟩
  · rw [hb] at sz
    simp at sz
  · rw [hb] at ks
    simp at ks
  · obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp (show g ∈ Subgroup.zpowers z by simp [ht])
    exact hg (by rw [((Commute.refl z).zpow_left i).eq,mul_inv_cancel_right])
