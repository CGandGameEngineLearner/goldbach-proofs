import Mathlib

theorem Conjectures.GeneralizedRamanujan.TwistedProjector : (by
  classical
  exact ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (χ : G →* ℂˣ), let P := fun v : V => (Fintype.card G:ℂ)⁻¹ • ∑ g, ((χ g:ℂ)⁻¹) • ρ g v; (∀ v, P (P v)=P v) ∧ ∀ v, (P v=v ↔ ∀ g, ρ g v=(χ g:ℂ) • v)) := by
  classical
  intro G _ _ V _ _ ρ χ
  dsimp only
  set P : V → V := fun v => (Fintype.card G : ℂ)⁻¹ • ∑ g, ((χ g : ℂ)⁻¹) • ρ g v with hP
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- P maps everything into the χ-eigenspace
  have hP_eig : ∀ (h : G) (v : V), ρ h (P v) = (χ h : ℂ) • P v := by
    intro h v
    have hterm : ∀ g : G, ρ h (((χ g : ℂ)⁻¹) • ρ g v) = ((χ g : ℂ)⁻¹) • ρ (h * g) v := by
      intro g
      rw [map_smul]
      congr 1
      change (ρ h * ρ g) v = ρ (h * g) v
      rw [map_mul]
    have hreindex : ∑ g : G, ((χ g : ℂ)⁻¹) • ρ (h * g) v =
        ∑ k : G, ((χ (h⁻¹ * k) : ℂ)⁻¹) • ρ k v := by
      refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
      intro g
      rw [Equiv.coe_mulLeft, inv_mul_cancel_left]
    have hcoef : ∀ k : G, ((χ (h⁻¹ * k) : ℂ)⁻¹) = (χ h : ℂ) * ((χ k : ℂ)⁻¹) := by
      intro k
      have hmul : (χ (h⁻¹ * k) : ℂ) = (χ h⁻¹ : ℂ) * (χ k : ℂ) := by
        rw [map_mul]
        rfl
      have hinv : (χ h⁻¹ : ℂ) = ((χ h : ℂ))⁻¹ := by
        rw [map_inv]
        simp
      rw [hmul, hinv, mul_inv]
      simp
    have hsum : ∑ k : G, ((χ (h⁻¹ * k) : ℂ)⁻¹) • ρ k v =
        (χ h : ℂ) • ∑ k : G, ((χ k : ℂ)⁻¹) • ρ k v := by
      simp_rw [hcoef, mul_smul]
      rw [Finset.smul_sum]
    calc ρ h (P v)
        = (Fintype.card G : ℂ)⁻¹ • ρ h (∑ g : G, ((χ g : ℂ)⁻¹) • ρ g v) := by
          rw [hP]
          rw [map_smul]
      _ = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, ((χ g : ℂ)⁻¹) • ρ (h * g) v := by
          rw [map_sum]
          simp_rw [hterm]
      _ = (Fintype.card G : ℂ)⁻¹ • ∑ k : G, ((χ (h⁻¹ * k) : ℂ)⁻¹) • ρ k v := by
          rw [hreindex]
      _ = (Fintype.card G : ℂ)⁻¹ • ((χ h : ℂ) • ∑ k : G, ((χ k : ℂ)⁻¹) • ρ k v) := by
          rw [hsum]
      _ = (χ h : ℂ) • P v := by
          rw [hP]
          rw [smul_comm]
  -- fixed points of the averaging map are exactly the χ-eigenspace
  have hP_fix : ∀ v : V, (∀ g : G, ρ g v = (χ g : ℂ) • v) → P v = v := by
    intro v hv
    have hterm : ∀ g : G, ((χ g : ℂ)⁻¹) • ρ g v = v := by
      intro g
      rw [hv g, smul_smul]
      have hone : ((χ g : ℂ)⁻¹) * (χ g : ℂ) = 1 :=
        inv_mul_cancel₀ (Units.ne_zero (χ g))
      rw [hone, one_smul]
    rw [hP]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    rw [smul_smul, inv_mul_cancel₀ hcard, one_smul]
  constructor
  · intro v
    exact hP_fix (P v) (fun g => hP_eig g v)
  · intro v
    constructor
    · intro hp g
      rw [← hp]
      exact hP_eig g v
    · intro hv
      exact hP_fix v hv
