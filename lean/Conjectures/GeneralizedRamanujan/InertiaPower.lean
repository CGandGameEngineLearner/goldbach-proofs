import Mathlib

theorem Conjectures.GeneralizedRamanujan.InertiaPower : (by
  classical
  exact ∀ (G : Type) [Group G] (I : Subgroup G) [Finite I] (F : G), F ∈ Subgroup.normalizer (I : Set G) → ∀ (i : I) (d : ℤ), ∃ n : ℕ, 0 < n ∧ (i.val*F^d)^n=(F^d)^n ∧ ∀ x ∈ I, Commute ((F^d)^n) x) := by
  classical
  intro G _ I _ F hF i d
  let g : G := F ^ d
  have hg : g ∈ Subgroup.normalizer (I : Set G) := Subgroup.zpow_mem _ hF d
  have hconj : ∀ x ∈ I, g * x * g⁻¹ ∈ I := fun x hx =>
    (Subgroup.mem_normalizer_iff.mp hg x).mp hx
  let φ : Equiv.Perm I :=
    { toFun := fun x => ⟨g * x.val * g⁻¹, hconj x.val x.property⟩
      invFun := fun x => ⟨g⁻¹ * x.val * g, by
        have hinv : g⁻¹ ∈ Subgroup.normalizer (I : Set G) := Subgroup.inv_mem _ hg
        have := (Subgroup.mem_normalizer_iff.mp hinv x.val).mp x.property
        simpa using this⟩
      left_inv := fun x => Subtype.ext (by group)
      right_inv := fun x => Subtype.ext (by group) }
  have hpow : ∀ (k : ℕ) (x : I), ((φ ^ k) x).val = g ^ k * x.val * (g ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply]
      change g * ((φ ^ k) x).val * g⁻¹ = g ^ (k + 1) * x.val * (g ^ (k + 1))⁻¹
      rw [ih x, pow_succ']
      group
  let m : ℕ := orderOf φ
  have hm_pos : 0 < m := orderOf_pos_iff.mpr (isOfFinOrder_of_finite φ)
  have hcomm_m : ∀ x ∈ I, Commute (g ^ m) x := by
    intro x hx
    have h1 := hpow m ⟨x, hx⟩
    rw [show φ ^ m = 1 from pow_orderOf_eq_one φ] at h1
    change x = g ^ m * x * (g ^ m)⁻¹ at h1
    show g ^ m * x = x * g ^ m
    have h2 := congrArg (fun t => t * g ^ m) h1
    rw [mul_assoc, inv_mul_cancel, mul_one] at h2
    exact h2.symm
  have hfactor : ∀ k : ℕ, ∃ c : I, (i.val * g) ^ k = c.val * g ^ k := by
    intro k
    induction k with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      rcases ih with ⟨c, hc⟩
      refine ⟨⟨i.val * (g * c.val * g⁻¹), I.mul_mem i.property (hconj c.val c.property)⟩, ?_⟩
      rw [pow_succ', hc, pow_succ']
      group
  rcases hfactor m with ⟨c, hc⟩
  let s : ℕ := orderOf c
  have hs_pos : 0 < s := orderOf_pos_iff.mpr (isOfFinOrder_of_finite c)
  refine ⟨m * s, Nat.mul_pos hm_pos hs_pos, ?_, ?_⟩
  · change (i.val * g) ^ (m * s) = g ^ (m * s)
    rw [pow_mul, hc, (hcomm_m c.val c.property).symm.mul_pow]
    have hcs : c.val ^ s = 1 := by
      have h := congrArg Subtype.val (pow_orderOf_eq_one c)
      exact h
    rw [hcs, one_mul, ← pow_mul]
  · intro x hx
    change Commute (g ^ (m * s)) x
    rw [pow_mul]
    exact (hcomm_m x hx).pow_left s
