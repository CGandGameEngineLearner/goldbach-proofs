import Mathlib

theorem Conjectures.LanglandsBridges.WeilCentralPowerBeforeTwist : (by
  classical
  exact
    ∀ (W H D : Type) [Group W] [Group H] [Group D] [Finite D]
      (d : W →* Multiplicative ℤ) (a : W →* H) (p : H →* D)
      (t : W) (C : Subgroup H),
      d t = Multiplicative.ofAdd 1 → Set.Finite (a '' (d.ker : Set W)) →
      (∀ x ∈ p.ker, (∀ w, Commute x (a w)) → ∃ n : ℕ, 0 < n ∧ x ^ n ∈ C) →
      ∃ m : ℕ, 0 < m ∧ a t ^ m ∈ C ∧ p (a t ^ m) = 1 ∧
        (∀ w, Commute (a t ^ m) (a w)) ∧
        ∃ T : Finset H, ∀ w, ∃ z ∈ T, ∃ j : ℤ, a w = z * (a t ^ m) ^ j) := by
  classical
  intro W H D _ _ _ _ d a p t C ht hF hC
  let F : Set H := a '' (d.ker : Set W)
  have : Finite F := hF.to_subtype
  have hconj : ∀ n : ℕ, ∀ f ∈ F, a t ^ n * f * (a t ^ n)⁻¹ ∈ F := by
    rintro n _ ⟨w, hw, rfl⟩
    refine ⟨t ^ n * w * (t ^ n)⁻¹, (inferInstance : d.ker.Normal).conj_mem w hw _, ?_⟩
    rw [map_mul, map_mul, map_inv, map_pow]
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => fun f : F => (⟨_, hconj n f.1 f.2⟩ : F))
  have hdec : ∀ w : W, ∃ f ∈ F, a w = f * a t ^ (d w).toAdd := by
    intro w
    refine ⟨a (w * (t ^ (d w).toAdd)⁻¹), ⟨_, ?_, rfl⟩, ?_⟩
    · change d _ = 1
      rw [map_mul, map_inv, map_zpow, ht, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd, mul_inv_cancel]
    · rw [← map_zpow, ← map_mul, inv_mul_cancel_right]
  have hcom : ∃ n1 : ℕ, 0 < n1 ∧ ∀ f ∈ F, Commute (a t ^ n1) f := by
    have aux : ∀ i j : ℕ, i < j → (∀ f ∈ F, a t ^ i * f * (a t ^ i)⁻¹ = a t ^ j * f * (a t ^ j)⁻¹) →
        ∃ n1 : ℕ, 0 < n1 ∧ ∀ f ∈ F, Commute (a t ^ n1) f := by
      intro i j hlt h
      refine ⟨j - i, Nat.sub_pos_of_lt hlt, fun f hf => ?_⟩
      have h1 := h f hf
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      rw [show i + e + 1 - i = e + 1 by omega]
      rw [show i + e + 1 = i + (e+1) by omega, pow_add] at h1
      have h2 : a t ^ i * f * (a t ^ i)⁻¹ = a t ^ i * (a t ^ (e+1) * f * (a t ^ (e+1))⁻¹) * (a t ^ i)⁻¹ := by
        rw [h1]; group
      have h3 := mul_left_cancel (mul_right_cancel h2)
      exact (eq_mul_inv_iff_mul_eq.mp h3).symm
    have h' : ∀ f ∈ F, a t ^ i * f * (a t ^ i)⁻¹ = a t ^ j * f * (a t ^ j)⁻¹ := fun f hf =>
      congrArg Subtype.val (congrFun he ⟨f, hf⟩)
    rcases lt_or_gt_of_ne hij with h | h
    · exact aux i j h h'
    · exact aux j i h fun f hf => (h' f hf).symm
  obtain ⟨n1, hn1, hc1⟩ := hcom
  have hcw : ∀ w, Commute (a t ^ n1) (a w) := by
    intro w
    obtain ⟨f, hf, hw⟩ := hdec w
    rw [hw]
    exact (hc1 f hf).mul_right (((Commute.refl (a t)).pow_left n1).zpow_right _)
  have hp : p ((a t ^ n1) ^ Nat.card D) = 1 := by rw [map_pow, pow_card_eq_one']
  obtain ⟨n, hn, hnC⟩ := hC ((a t ^ n1) ^ Nat.card D) hp (fun w => (hcw w).pow_left _)
  have hm : a t ^ (n1 * Nat.card D * n) = ((a t ^ n1) ^ Nat.card D) ^ n := by rw [pow_mul, pow_mul]
  have hmpos : 0 < n1 * Nat.card D * n := Nat.mul_pos (Nat.mul_pos hn1 Nat.card_pos) hn
  refine ⟨n1 * Nat.card D * n, hmpos, hm ▸ hnC, by rw [hm, map_pow, hp, one_pow],
    fun w => by rw [hm]; exact ((hcw w).pow_left _).pow_left _, ?_⟩
  generalize n1 * Nat.card D * n = m at hmpos
  refine ⟨Finset.image₂ (fun f (r : ℕ) => f * a t ^ r) hF.toFinset (Finset.range m), fun w => ?_⟩
  obtain ⟨f, hf, hw⟩ := hdec w
  have hm' : (0 : ℤ) < m := by exact_mod_cast hmpos
  have r0 := Int.emod_nonneg (d w).toAdd hm'.ne'
  have r1 := Int.emod_lt_of_pos (d w).toAdd hm'
  have r2 := Int.emod_add_mul_ediv (d w).toAdd m
  refine ⟨f * a t ^ ((d w).toAdd % m).toNat, Finset.mem_image₂.mpr ⟨f, hF.mem_toFinset.mpr hf, _, Finset.mem_range.mpr (by omega), rfl⟩, (d w).toAdd / m, ?_⟩
  rw [hw, mul_assoc]
  congr 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, Int.toNat_of_nonneg r0, r2]
