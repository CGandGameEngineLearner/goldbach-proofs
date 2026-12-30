import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.EllipticParameterLeviCollapse : (by
  classical
  exact
    ∀ (k H W : Type) [Field k] [IsAlgClosed k] [Group H] [Group W]
      (ρ : W →* H) (D : Subgroup H) (Z : Subgroup H) (n : ℕ)
      (ι : (Fin n → kˣ) →* H),
      let C := D ⊓ Subgroup.centralizer (Set.range ρ)
      Z ≤ Subgroup.centralizer (D : Set H) → Z ≤ C →
      (∃ s : Finset H, ∀ x : H, x ∈ C → ∃ y ∈ s, y⁻¹ * x ∈ Z) →
      ι.range ≤ C →
      (∀ x : H, ∃ g ∈ D, ∃ w, x = g * ρ w) →
      ι.range ≤ Z ∧ Subgroup.centralizer (ι.range : Set H) = ⊤ ∧
        D ⊓ Subgroup.centralizer (ι.range : Set H) = D) := by
  classical
  intro k H W _ _ _ _ ρ D Z n ι C hz hc hf hi he
  obtain ⟨S,hS⟩ := hf
  have sub : ι.range ≤ Z := by
    rintro _ ⟨x,rfl⟩
    have rt (i : Fin n) : ∃ z : kˣ, z ^ S.card.factorial = x i := by
      obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (x i).val (Nat.factorial_pos S.card)
      have ne : a ≠ 0 := by intro e; exact (x i).ne_zero (ha.symm.trans (by rw [e,zero_pow (Nat.factorial_pos _).ne']))
      exact ⟨Units.mk0 a ne,Units.ext ha⟩
    choose y hy using rt
    have hy' : y ^ S.card.factorial = x := by ext i; exact congrArg Units.val (hy i)
    rw [← hy',map_pow]
    have a (j : ℕ) : ∃ t ∈ S, t⁻¹ * (ι y)^j ∈ Z :=
      hS _ (hi (ι.range.pow_mem ⟨y,rfl⟩ j))
    choose t ht ht' using a
    have ex : ∃ i j, i < j ∧ j ≤ S.card ∧ t i = t j := by
      obtain ⟨i,hi',j,hj,hij,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
        (s := range (S.card+1)) (t := S) (f := t) (by simp) (fun i _ => ht i)
      rw [mem_range] at hi' hj
      rcases lt_or_gt_of_ne hij with h|h
      · exact ⟨i,j,h,by omega,eq⟩
      · exact ⟨j,i,h,by omega,eq.symm⟩
    obtain ⟨i,j,hij,hj,eq⟩ := ex
    have h : ι y ^ (j-i) ∈ Z := by
      have h1 := ht' i
      rw [eq] at h1
      have h2 := Z.mul_mem (Z.inv_mem h1) (ht' j)
      rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at h2
      rw [show j = i+(j-i) by omega,pow_add,inv_mul_cancel_left] at h2
      exact h2
    obtain ⟨b,hb⟩ := Nat.dvd_factorial (show 0 < j-i by omega) (by omega : j-i ≤ S.card)
    rw [hb,pow_mul]
    exact Z.pow_mem h b
  have eq : Subgroup.centralizer (ι.range : Set H) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    obtain ⟨g,hg,w,rfl⟩ := he x
    have h₁ := Subgroup.mem_centralizer_iff.mp (hz (sub hy)) g hg
    have h₂ := Subgroup.mem_centralizer_iff.mp (hc (sub hy)).2 (ρ w) ⟨w,rfl⟩
    rw [← mul_assoc,← h₁,mul_assoc,← h₂,mul_assoc]
  exact ⟨sub,eq,by rw [eq,inf_top_eq]⟩
