import Mathlib

open ConjClasses Finset

theorem Conjectures.PaperProblems.MarkelDistinctExistsEvenNonidentityClass : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ c : ConjClasses G, c ≠ ConjClasses.mk (1 : G) ∧ Even (Nat.card c.carrier)) := by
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
