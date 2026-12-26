import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixMusuppCardLattice : (∀ {a : ℕ}, 0 < a → ∀ s t : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a), (Conjectures.Bsd.MegaC14C15.Mix.muSupp s ∩ Conjectures.Bsd.MegaC14C15.Mix.muSupp t).card = 4 * (s ∩ t).card ∧ (Conjectures.Bsd.MegaC14C15.Mix.muSupp s ∪ Conjectures.Bsd.MegaC14C15.Mix.muSupp t).card + (Conjectures.Bsd.MegaC14C15.Mix.muSupp s ∩ Conjectures.Bsd.MegaC14C15.Mix.muSupp t).card = (Conjectures.Bsd.MegaC14C15.Mix.muSupp s).card + (Conjectures.Bsd.MegaC14C15.Mix.muSupp t).card ∧ (Conjectures.Bsd.MegaC14C15.Mix.muSupp ((s \ t) ∪ (t \ s))).card = 4 * ((s \ t) ∪ (t \ s)).card ∧ ((s \ t) ∪ (t \ s)).card + 2 * (s ∩ t).card = s.card + t.card) := by
  intro a ha s t
  have count (u : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a)) :
      (Conjectures.Bsd.MegaC14C15.Mix.muSupp u).card = 4 * u.card := by
    let v := Finset.univ (α := Fin 4)
    have hc : (u ×ˢ v).card = (Conjectures.Bsd.MegaC14C15.Mix.muSupp u).card := by
      apply Finset.card_bij (fun x _ => Conjectures.Bsd.MegaC14C15.Mix.mu x.1 x.2)
      · intro x hx
        obtain ⟨hl, hj⟩ := Finset.mem_product.mp hx
        exact Finset.mem_biUnion.mpr ⟨x.1, hl, Finset.mem_image.mpr ⟨x.2, hj, rfl⟩⟩
      · rintro ⟨⟨i,m⟩,j⟩ _ ⟨⟨k,n⟩,l⟩ _ h
        simp only [Conjectures.Bsd.MegaC14C15.Mix.mu] at h
        have hmn : m = n := by
          rcases lt_trichotomy m n with hlt | he | hgt
          · have hh := Nat.mul_le_mul_left a (show m + 1 ≤ n by omega)
            rw [Nat.mul_add, Nat.mul_one] at hh
            omega
          · exact he
          · have hh := Nat.mul_le_mul_left a (show n + 1 ≤ m by omega)
            rw [Nat.mul_add, Nat.mul_one] at hh
            omega
        subst n
        have hik : i = k := by omega
        have hjl : j = l := by omega
        subst k
        subst l
        rfl
      · intro y hy
        obtain ⟨i,hi,hy⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
        exact ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩, rfl⟩
    rw [← hc, Finset.card_product]
    simp [v, Nat.mul_comm]

  have hu : Conjectures.Bsd.MegaC14C15.Mix.muSupp (s ∪ t) =
      Conjectures.Bsd.MegaC14C15.Mix.muSupp s ∪ Conjectures.Bsd.MegaC14C15.Mix.muSupp t := by
    unfold Conjectures.Bsd.MegaC14C15.Mix.muSupp
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_union]
    grind
  have h := Finset.card_union_add_card_inter
    (Conjectures.Bsd.MegaC14C15.Mix.muSupp s) (Conjectures.Bsd.MegaC14C15.Mix.muSupp t)
  refine ⟨?_, h, count _, ?_⟩
  · rw [← hu, count, count s, count t] at h
    have hst := Finset.card_union_add_card_inter s t
    omega
  · have hd : Disjoint (s \ t) (t \ s) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
    rw [Finset.card_union_of_disjoint hd]
    have hs := Finset.card_sdiff_add_card_inter s t
    have ht := Finset.card_sdiff_add_card_inter t s
    rw [Finset.inter_comm t s] at ht
    omega
