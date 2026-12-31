import Conjectures.LanglandsBridges.Assembly.EigenExponents
import Conjectures.LanglandsBridges.Assembly.Core.Radical
namespace V1Assembly
open LiuAssembly LiuSynthesis
noncomputable section
set_option maxHeartbeats 3200000
variable {Z G Y : Type} [Group Z] [Group G]

def inverseHalf (δ : Z →* ℝ) (pos : ∀ a, 0 < δ a) : Z →* ℂ where
  toFun a := ((Real.sqrt (δ a) : ℂ)⁻¹)
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul,Real.sqrt_mul (pos a).le,Complex.ofReal_mul,mul_inv]

def normalizedLeft (δ : Z →* ℝ) (z : Z →* G) (a : Z) : Module.End ℂ (G → ℂ) where
  toFun F g := (Real.sqrt (δ a) : ℂ)⁻¹ * F (z a * g)
  map_add' F H := by ext g; simp [mul_add]
  map_smul' t F := by ext g; simp [mul_left_comm]

omit [Group G] in
theorem pullWord {I : Type} (P : (Y → ℂ) →ₗ[ℂ] (G → ℂ))
    (A : I → Module.End ℂ (Y → ℂ)) (B : I → Module.End ℂ (G → ℂ))
    (h : ∀ i f, P (A i f) = B i (P f)) (l : List I) (f : Y → ℂ) :
    P ((l.map A).prod f) = (l.map B).prod (P f) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.prod_cons,mul_apply_eq_comp,h,ih]

theorem normalizedExponents {S R T W : Type}
    [CommRing R] [Algebra ℂ R] [Algebra (MvPolynomial S ℂ) R]
    [IsScalarTower ℂ (MvPolynomial S ℂ) R]
    [CommRing T] [Algebra (MvPolynomial S ℂ) T] [Group W] [Finite W] [MulSemiringAction W T]
    [SMulCommClass W (MvPolynomial S ℂ) T] [Algebra.IsInvariant (MvPolynomial S ℂ) T W]
    (inc : R →ₐ[MvPolynomial S ℂ] T) (hi : Function.Injective inc)
    (ρ : R →ₐ[ℂ] Module.End ℂ (Y → ℂ)) {r : ℕ} (L : Multiplicative (Fin r → ℤ) →* R)
    (δ : Multiplicative (Fin r → ℤ) →* ℝ) (pos : ∀ a, 0 < δ a)
    (z : Multiplicative (Fin r → ℤ) →* G) (cl : G → Y)
    (ht : ∀ a F x, ρ (L a) F (cl x) = F (cl (z a*x)))
    (g : Y → ℂ) (c : S → ℂ)
    (he : ∀ j, ρ (algebraMap (MvPolynomial S ℂ) R (MvPolynomial.X j)) g = c j • g) :
    ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Fin r → ℤ) →* ℂˣ)),
      ∀ a : Fin b → Multiplicative (Fin r → ℤ),
        (List.ofFn (fun i => normalizedLeft δ z (a i) -
          (χ i (a i) : ℂ) • (1 : Module.End ℂ (G → ℂ)))).prod (g ∘ cl) = 0 := by
  let L' := ((algebraMap ℂ R).toMonoidHom.comp (inverseHalf δ pos)) * L
  obtain ⟨b,χ,hχ⟩ := eigenExponents (W:=W) inc hi ρ L' g c he
  refine ⟨b,χ,?_⟩
  intro a
  let P : (Y → ℂ) →ₗ[ℂ] (G → ℂ) := { toFun := fun f => f ∘ cl,
                                        map_add' := fun _ _ => rfl,
                                        map_smul' := fun _ _ => rfl }
  let A := fun i => ρ (L' (a i)) - (χ i (a i) : ℂ) • (1 : Module.End ℂ (Y → ℂ))
  let B := fun i => normalizedLeft δ z (a i) - (χ i (a i) : ℂ) • (1 : Module.End ℂ (G → ℂ))
  have h (i) (f) : P (A i f) = B i (P f) := by
    funext x
    change ρ (algebraMap ℂ R (inverseHalf δ pos (a i)) * L (a i)) f (cl x) -
      (χ i (a i) : ℂ) * f (cl x) = _
    rw [map_mul,AlgHom.commutes,mul_apply_eq_comp]
    change inverseHalf δ pos (a i) * ρ (L (a i)) f (cl x) - _ = _
    rw [ht]
    rfl
  have e := pullWord P A B h (List.ofFn id) g
  simp only [List.map_ofFn,Function.comp_id] at e
  have ha : (List.ofFn A).prod g = 0 := hχ (fun i => (a i).toAdd)
  rw [ha,map_zero] at e
  exact e.symm
#print axioms normalizedExponents
end
end V1Assembly
