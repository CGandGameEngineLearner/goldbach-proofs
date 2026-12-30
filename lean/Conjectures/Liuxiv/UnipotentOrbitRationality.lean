import Conjectures.Liuxiv.E6OppositionRootLattice

/-!
# Unipotent orbit rationality

Jihao Liu, liuxiv:2612.0205v2, Lemma 12.7, pp. 155–158. The geometric
hypotheses enter as stabilizer, uniqueness and signed coordinate relations.
-/

namespace Liuxiv.UnipotentOrbitRationality

open Liuxiv.E6OppositionRootLattice (oppIndex)

universe u v u₁ u₂

theorem lemma12_7_step2_orbit_injective
    {N : Type u₁} {X : Type u₂} [Group N] [MulAction N X]
    (ξ : X) (hstab : ∀ v : N, v • ξ = ξ → v = 1) :
    Function.Injective (fun v : N => v • ξ) := by
  intro a b hab
  apply inv_mul_eq_one.mp
  apply hstab
  change a • ξ = b • ξ at hab
  rw [mul_smul, ← hab, inv_smul_smul]

theorem lemma12_7_step2_positive_weights (ht : ℤ) (hpos : 1 ≤ ht) :
    1 ≤ ht ∧ 2 ≤ 1 + ht ∧ (ht = 1 → (1 : ℤ) - ht = 0) := by
  omega

theorem lemma12_7_step3_bruhat_w_eq_one
    {SimpleRoot : Type u₁} {Weyl : Type u₂} {k : Type u} [One Weyl] [Zero k] [One k] [NeZero (1 : k)]
    (sendsNeg : Weyl → SimpleRoot → Prop)
    (hcoxeter : ∀ w : Weyl, w ≠ 1 → ∃ α : SimpleRoot, sendsNeg w α)
    (phiAd : SimpleRoot → k) (hphi_one : ∀ α : SimpleRoot, phiAd α = 1)
    (w : Weyl) (hneg_zero : ∀ α : SimpleRoot, sendsNeg w α → phiAd α = 0) :
    w = 1 := by
  by_contra hw
  obtain ⟨α, hα⟩ := hcoxeter w hw
  exact NeZero.ne (1 : k) ((hphi_one α).symm.trans (hneg_zero α hα))

theorem lemma12_7_step4_galois_fixed_of_unique
    {Γ : Type u₁} {Borel : Type u₂} [Group Γ] [MulAction Γ Borel]
    (P : Borel → Prop) (hP_inv : ∀ (γ : Γ) (B : Borel), P B → P (γ • B))
    (Bϕ : Borel) (hPB : P Bϕ) (huniq : ∀ B : Borel, P B → B = Bϕ) :
    ∀ γ : Γ, γ • Bϕ = Bϕ := by
  intro γ
  exact huniq _ (hP_inv γ Bϕ hPB)

-- Multiplying back by the inverse works even in the presence of torsion.
private theorem cancelSign {R : Type u} [AddCommGroup R] {O : AddSubgroup R}
    {x : R} (s : ℤˣ) (hx : (s : ℤ) • x ∈ O) : x ∈ O := by
  simpa only [smul_smul, Units.inv_mul, one_smul] using O.zsmul_mem hx (↑s⁻¹ : ℤ)

private theorem dropTerm {R : Type u} [AddCommGroup R] {O : AddSubgroup R}
    {x y : R} (s : ℤˣ) (hy : y ∈ O) (h : x + (s : ℤ) • y ∈ O) : x ∈ O := by
  simpa only [add_sub_cancel_right] using O.sub_mem h (O.zsmul_mem hy (s : ℤ))

theorem lemma12_7_step7_typeA_height_descent
    {R : Type u} [AddCommGroup R] (O : AddSubgroup R) {L : ℕ} (v : Fin L → R) (ε₀ : ℤˣ)
    (h0 : ∀ hL : 0 < L, (ε₀ : ℤ) • v ⟨0, hL⟩ ∈ O)
    (ε η : Fin L → ℤˣ)
    (hstep : ∀ (a : ℕ) (ha : a + 1 < L),
      (ε ⟨a, Nat.lt_of_succ_lt ha⟩ : ℤ) • v ⟨a, Nat.lt_of_succ_lt ha⟩ +
      (η ⟨a + 1, ha⟩ : ℤ) • v ⟨a + 1, ha⟩ ∈ O) :
    ∀ i : Fin L, v i ∈ O := by
  rintro ⟨a, ha⟩
  induction a with
  | zero => exact cancelSign ε₀ (h0 ha)
  | succ a ih =>
    have h := hstep a ha
    rw [add_comm] at h
    exact cancelSign (η ⟨a + 1, ha⟩)
      (dropTerm (ε ⟨a, Nat.lt_of_succ_lt ha⟩) (ih (Nat.lt_of_succ_lt ha)) h)

theorem lemma12_7_step7_typeD_height_descent
    {R : Type u} [AddCommGroup R] (O : AddSubgroup R)
    (v v₀ : R)
    (ε η : ℤˣ)
    (hcase : (ε : ℤ) • v ∈ O ∨ (v₀ ∈ O ∧ (ε : ℤ) • v + (η : ℤ) • v₀ ∈ O)) :
    v ∈ O := by
  apply cancelSign ε
  rcases hcase with h | ⟨h₀, h⟩
  · exact h
  · exact dropTerm η h₀ h

def e6FixedRoots : Fin 10 → (Fin 6 → ℕ) :=
  ![![0, 1, 0, 1, 0, 0],
    ![0, 0, 1, 1, 1, 0],
    ![0, 1, 1, 1, 1, 0],
    ![1, 0, 1, 1, 1, 1],
    ![0, 1, 1, 2, 1, 0],
    ![1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 2, 1, 1],
    ![1, 1, 2, 2, 2, 1],
    ![1, 1, 2, 3, 2, 1],
    ![1, 2, 2, 3, 2, 1]]

def e6TableRoots : Fin 10 → (Fin 6 → ℕ) :=
  ![![1, 0, 1, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0],
    ![1, 0, 1, 1, 0, 0],
    ![0, 1, 1, 1, 0, 0],
    ![1, 1, 1, 1, 0, 0],
    ![1, 0, 1, 1, 1, 0],
    ![1, 1, 1, 1, 1, 0],
    ![1, 1, 1, 2, 1, 0],
    ![1, 1, 2, 2, 1, 0],
    ![1, 1, 2, 2, 1, 1]]

def e6OppAct (α : Fin 6 → ℕ) : Fin 6 → ℕ := fun i => α (oppIndex i)

def e6RootHeight (α : Fin 6 → ℕ) : ℕ := ∑ i : Fin 6, α i

theorem lemma12_7_step7_typeE6_orbits :
    (∀ i : Fin 10, e6OppAct (e6FixedRoots i) = e6FixedRoots i) ∧
    Function.Injective e6FixedRoots ∧
    (∀ i : Fin 10, e6OppAct (e6TableRoots i) ≠ e6TableRoots i) ∧
    Function.Injective e6TableRoots ∧
    (∀ i j : Fin 10, e6OppAct (e6TableRoots i) ≠ e6TableRoots j) ∧
    (∀ i : Fin 10, e6RootHeight (e6TableRoots i) =
      (![2, 2, 3, 3, 4, 4, 5, 6, 7, 8] : Fin 10 → ℕ) i) := by
  have hdisj : ∀ i j : Fin 10, e6OppAct (e6TableRoots i) ≠ e6TableRoots j := by
    decide
  refine ⟨?_, ?_, fun i => hdisj i i, ?_, hdisj, ?_⟩
  · decide
  · change ∀ ⦃i j : Fin 10⦄, e6FixedRoots i = e6FixedRoots j → i = j
    decide
  · change ∀ ⦃i j : Fin 10⦄, e6TableRoots i = e6TableRoots j → i = j
    decide
  · intro i
    fin_cases i <;> simp [e6RootHeight, Fin.sum_univ_succ, e6TableRoots]

theorem lemma12_7_step7_typeE6_table
    {R : Type u} [AddCommGroup R] (O : AddSubgroup R)
    (vFix vTab : Fin 10 → R) (hFix : ∀ i : Fin 10, vFix i ∈ O)
    (s0 s1 s1' s2 s3 s3a s3b s4 s4' s5 s5' s6 s7 s7' s8 s8' s9 : ℤˣ)
    (hr0 : (s0 : ℤ) • vTab 0 ∈ O)
    (hr1 : (s1 : ℤ) • vTab 1 + (s1' : ℤ) • vTab 0 ∈ O)
    (hr2 : (s2 : ℤ) • vTab 2 ∈ O)
    (hr3 : (s3 : ℤ) • vTab 3 + (s3a : ℤ) • vTab 2 + (s3b : ℤ) • vFix 1 ∈ O)
    (hr4 : (s4 : ℤ) • vTab 4 + (s4' : ℤ) • vFix 2 ∈ O)
    (hr5 : (s5 : ℤ) • vTab 5 + (s5' : ℤ) • vTab 4 ∈ O)
    (hr6 : (s6 : ℤ) • vTab 6 ∈ O)
    (hr7 : (s7 : ℤ) • vTab 7 + (s7' : ℤ) • vFix 5 ∈ O)
    (hr8 : (s8 : ℤ) • vTab 8 + (s8' : ℤ) • vFix 6 ∈ O)
    (hr9 : (s9 : ℤ) • vTab 9 ∈ O) :
    ∀ i : Fin 10, vTab i ∈ O := by
  have h0 := cancelSign s0 hr0
  have h1 := cancelSign s1 (dropTerm s1' h0 hr1)
  have h2 := cancelSign s2 hr2
  have h3 := cancelSign s3 (dropTerm s3a h2 (dropTerm s3b (hFix 1) hr3))
  have h4 := cancelSign s4 (dropTerm s4' (hFix 2) hr4)
  have h5 := cancelSign s5 (dropTerm s5' h4 hr5)
  have h6 := cancelSign s6 hr6
  have h7 := cancelSign s7 (dropTerm s7' (hFix 5) hr7)
  have h8 := cancelSign s8 (dropTerm s8' (hFix 6) hr8)
  have h9 := cancelSign s9 hr9
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9

theorem lemma12_7_step8_triality_D4_descent
    {R : Type u} [AddCommGroup R] (Ox O1 O2 O3 : AddSubgroup R)
    (hsub1 : Ox ≤ O1) (hsub2 : Ox ≤ O2) (hsub3 : Ox ≤ O3)
    (v12 v13 v23 : R) (c : ℤˣ)
    (hvPlus : v12 + v13 + v23 ∈ Ox)
    (heq1 : (c : ℤ) • (v12 + v13) ∈ O1)
    (heq2 : (c : ℤ) • (v12 + v23) ∈ O2)
    (heq3 : (c : ℤ) • (v13 + v23) ∈ O3) :
    v23 ∈ O1 ∧ v13 ∈ O2 ∧ v12 ∈ O3 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [add_sub_cancel_left] using O1.sub_mem (hsub1 hvPlus) (cancelSign c heq1)
  · rw [add_right_comm] at hvPlus
    simpa only [add_sub_cancel_left] using O2.sub_mem (hsub2 hvPlus) (cancelSign c heq2)
  · rw [add_assoc] at hvPlus
    simpa only [add_sub_cancel_right] using O3.sub_mem (hsub3 hvPlus) (cancelSign c heq3)

end Liuxiv.UnipotentOrbitRationality
