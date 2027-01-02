import Mathlib
import Conjectures.LanglandsBridges.V4EllipticLeviDegreeUntwisting.AutomorphicTwist

namespace V4ELDU
noncomputable section

open scoped BigOperators Classical

/-- Twisting the Satake parameter `z_η` by a central torus element `z_g` preserves
the twisted Jordan decomposition in `L₀` and shifts `φ` by the character `ψ`. -/
theorem twist_satake_and_hecke
    {n r : ℕ} {k : Type} [Field k] (ι : k ≃+* ℂ)
    {P : Type} {H : ∀ _v : P, Type} [∀ v, Group (H v)]
    (K : ∀ v : P, Subgroup (H v))
    (L₀ : Subgroup (Matrix (Fin n) (Fin n) k)ˣ)
    (u : Fin n → Fin r → ℤ)
    (act_g : Matrix (Fin n) (Fin n) k → Matrix (Fin n) (Fin n) k)
    (v : P)
    (ρ_g η_g : L₀) (z_g : Fin r → kˣ)
    (ev : (Fin r → kˣ) → (Fin r → ℤ) → kˣ)
    (hev : ∀ t x, ev t x = ∏ i, t i ^ x i)
    (T : (Fin r → kˣ) → Matrix (Fin n) (Fin n) k)
    (hT : ∀ t, T t = Matrix.diagonal fun i => (ev t (u i)).val)
    (hρ_eq : ρ_g.val.val = T z_g * η_g.val.val)
    (hT_comm : ∀ a : L₀, T z_g * a.val.val = a.val.val * T z_g)
    (A : Type) [Group A]
    (mulSingle : H v → A)
    (hmulSingle_mul : ∀ x y : H v, mulSingle (x * y) = mulSingle x * mulSingle y)
    (ψ : A →* ℂˣ)
    (hψ_K : ∀ a : H v, a ∈ K v → ψ (mulSingle a) = 1)
    (upper : H v → (Fin r → ℤ) → Prop)
    (hψ_upper : ∀ b e, upper b e →
      (ψ (mulSingle b)).val = ∏ i, ι (z_g i).val ^ e i)
    (f' : A → ℂ)
    (tr : A → (A → ℂ) → (A → ℂ))
    (htr : ∀ a g x, tr a g x = g (x * a))
    (qfac : (Fin r → ℤ) → ℂ)
    (z_η : Fin r → kˣ) (φ_η : H v → ℂ)
    (hjordan : ∃ a b : L₀,
      let s := a.val.val * T z_η * act_g a.val.inv
      (b.val.val - 1) ^ n = 0 ∧ b.val.val * s = s * act_g b.val.val ∧ η_g.val.val = b.val.val * s)
    (hφ_η : ∀ b e, upper b e → ∀ a ∈ K v,
      φ_η (b * a) = (∏ i, ι (z_η i).val ^ e i) * qfac e)
    (hhecke : ∀ b : H v,
      let reps := fun R : Finset (H v) =>
        (∀ a ∈ R, a ∈ DoubleCoset.doubleCoset b (K v) (K v)) ∧
        ∀ a : H v, a ∈ DoubleCoset.doubleCoset b (K v) (K v) →
          ∃! y : ↥R, y.val⁻¹ * a ∈ K v
      (∃ R, reps R) ∧ ∀ R, reps R →
        (∑ y ∈ R, tr (mulSingle y) f') = (∑ y ∈ R, φ_η y) • f') :
    let f := mulBy ψ f'
    ∃ (z_ρ : Fin r → kˣ) (φ_ρ : H v → ℂ),
      (∃ a b : L₀,
        let s := a.val.val * T z_ρ * act_g a.val.inv
        (b.val.val - 1) ^ n = 0 ∧ b.val.val * s = s * act_g b.val.val ∧
          ρ_g.val.val = b.val.val * s) ∧
      (∀ b e, upper b e → ∀ a ∈ K v,
        φ_ρ (b * a) = (∏ i, ι (z_ρ i).val ^ e i) * qfac e) ∧
      ∀ b : H v,
        let reps := fun R : Finset (H v) =>
          (∀ a ∈ R, a ∈ DoubleCoset.doubleCoset b (K v) (K v)) ∧
          ∀ a : H v, a ∈ DoubleCoset.doubleCoset b (K v) (K v) →
            ∃! y : ↥R, y.val⁻¹ * a ∈ K v
        (∃ R, reps R) ∧ ∀ R, reps R →
          (∑ y ∈ R, tr (mulSingle y) f) = (∑ y ∈ R, φ_ρ y) • f := by
  intro f
  let z_ρ : Fin r → kˣ := fun i => z_g i * z_η i
  let φ_ρ : H v → ℂ := fun y => (ψ (mulSingle y)).val * φ_η y
  have hT_mul : T z_ρ = T z_g * T z_η := by
    rw [hT, hT, hT, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [hev, hev, hev, ← Units.val_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    exact mul_zpow (z_g j) (z_η j) (u i j)
  refine ⟨z_ρ, φ_ρ, ?_, ?_, ?_⟩
  · rcases hjordan with ⟨a, b, hnil, hcomm, hη⟩
    refine ⟨a, b, hnil, ?_, ?_⟩
    · have hs : a.val.val * T z_ρ * act_g a.val.inv =
          T z_g * (a.val.val * T z_η * act_g a.val.inv) := by
        rw [hT_mul, ← Matrix.mul_assoc a.val.val, ← hT_comm a, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc a.val.val]
      rw [hs, ← Matrix.mul_assoc b.val.val, ← hT_comm b, Matrix.mul_assoc, hcomm]
      simp only [Matrix.mul_assoc]
    · have hs : a.val.val * T z_ρ * act_g a.val.inv =
          T z_g * (a.val.val * T z_η * act_g a.val.inv) := by
        rw [hT_mul, ← Matrix.mul_assoc a.val.val, ← hT_comm a, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc a.val.val]
      rw [hs, ← Matrix.mul_assoc b.val.val, ← hT_comm b, Matrix.mul_assoc, ← hη, hρ_eq]
  · intro b e hb a ha
    dsimp only [φ_ρ]
    rw [hmulSingle_mul, map_mul, hψ_K a ha, mul_one, hψ_upper b e hb, hφ_η b e hb a ha,
      ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [z_ρ, Units.val_mul, map_mul, mul_zpow]
  · intro b
    obtain ⟨hex, hact⟩ := hhecke b
    refine ⟨hex, fun R hR => ?_⟩
    have hψ_const : ∀ y ∈ R, ψ (mulSingle y) = ψ (mulSingle b) := by
      intro y hy
      have hmem := hR.1 y hy
      rw [DoubleCoset.mem_doubleCoset] at hmem
      rcases hmem with ⟨k₁, hk₁, k₂, hk₂, rfl⟩
      rw [hmulSingle_mul, hmulSingle_mul, map_mul, map_mul, hψ_K k₁ hk₁, hψ_K k₂ hk₂,
        one_mul, mul_one]
    have hlhs : (∑ y ∈ R, tr (mulSingle y) f) =
        (ψ (mulSingle b)).val • mulBy ψ (∑ y ∈ R, tr (mulSingle y) f') := by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      ext x
      rw [htr]
      dsimp only [f]
      rw [mulBy_apply, Pi.smul_apply, smul_eq_mul, mulBy_apply, htr, map_mul,
        Units.val_mul, hψ_const y hy]
      ring
    have hrhs : (∑ y ∈ R, φ_ρ y) = (ψ (mulSingle b)).val * ∑ y ∈ R, φ_η y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [φ_ρ, hψ_const y hy]
    rw [hlhs, hact R hR, map_smul, smul_smul, hrhs]

end
end V4ELDU
