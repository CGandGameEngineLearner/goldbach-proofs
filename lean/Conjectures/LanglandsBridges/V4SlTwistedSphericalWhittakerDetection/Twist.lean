import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Defs

namespace TW

theorem twist {F : Type} [Field F] {n : ℕ} (O : ValuationSubring F)
    (ψ : F → ℂˣ) (ζ : Fˣ →* ℂˣ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (G F n) V) (v : V) (L : V →ₗ[ℂ] ℂ) :
    let χ := fun g : G F n => ζ (Units.map (Matrix.detMonoidHom :
      Matrix (Fin n) (Fin n) F →* F) g)
    let W := fun g => (χ g : ℂ) * L (π g v)
    (∀ k, K O k → (χ k : ℂ) • π k v = v) →
    (∀ u, N u → ∀ y, L (π u y) = (θ ψ u : ℂ) * L y) →
    (∀ u, N u → ∀ g, W (u * g) = (θ ψ u : ℂ) * W g) ∧
    (∀ k, K O k → ∀ g, W (g*k) = W g) := by
  intro χ W hk hl
  have hm (x y : G F n) : χ (x*y) = χ x * χ y := by
    unfold χ
    rw [map_mul, map_mul]
  constructor
  · intro u hu g
    have hdet : Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) F →* F) u = 1 := by
      apply Units.ext
      change u.val.det = 1
      have h : u.val.IsUpperTriangular := fun {_ _} hij => hu.1 _ _ hij
      rw [Matrix.det_of_isUpperTriangular h]
      simp [hu.2]
    have hχ : χ u = 1 := by unfold χ; rw [hdet, map_one]
    unfold W
    rw [hm, hχ, one_mul, map_mul, mul_apply_eq_comp, hl u hu, mul_left_comm]
  · intro k h g
    have he := congrArg (fun x => L (π g x)) (hk k h)
    change L (π g ((χ k : ℂ) • π k v)) = L (π g v) at he
    rw [map_smul, map_smul, smul_eq_mul] at he
    unfold W
    rw [hm, Units.val_mul, map_mul, mul_apply_eq_comp, mul_assoc, he]

end TW
