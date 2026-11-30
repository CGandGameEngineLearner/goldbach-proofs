import Lib.Shimura.WeakNeron.ProperTorsion.TorusImage.Weights

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Opposite
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X]
def chV {Z : Over S} (t : Z ⟶ splitTorus S X) (χ : X) : Γ(Z.left, ⊤)ˣ :=
  splitTorusPointsEquiv S X Z t (Multiplicative.ofAdd χ)

theorem chV_val {Z : Over S} (t : Z ⟶ splitTorus S X) (χ : X) :
    (chV t χ).val = t.left.appTop.hom (charUnit S X χ).val := by exact splitTorusPointsEquiv_val S X Z t χ

theorem chV_mul {Z : Over S} (t t' : Z ⟶ splitTorus S X) (χ : X) : chV (t * t') χ = chV t χ * chV t' χ := by simp only [chV, map_mul, MonoidHom.mul_apply]

theorem chV_inv {Z : Over S} (t : Z ⟶ splitTorus S X) (χ : X) : chV t⁻¹ χ = (chV t χ)⁻¹ := by simp only [chV, map_inv, MonoidHom.inv_apply]

theorem chV_add {Z : Over S} (t : Z ⟶ splitTorus S X) (χ χ' : X) : chV t (χ + χ') = chV t χ * chV t χ' := by simp only [chV, ofAdd_add, map_mul]

theorem chV_zero {Z : Over S} (t : Z ⟶ splitTorus S X) : chV t 0 = 1 := by simp only [chV, ofAdd_zero, map_one]

section Wt
variable {G : Over S} [GrpObj G] {i : splitTorus S X ⟶ G} {V V' : G.left.Opens}

theorem isWt_one : Wt i V 1 0 := by
  intro Z t g h₁ h₂; rw [← chV_val, chV_zero]; simp

theorem isWt_zero (χ : X) : Wt i V 0 χ := by intro Z t g h₁ h₂; simp only [map_zero, mul_zero]

theorem Wt.mul {u v : Γ(G.left, V)} {χ χ' : X} (hu : Wt i V u χ) (hv : Wt i V v χ') :
    Wt i V (u * v) (χ + χ') := by
  intro Z t g h₁ h₂; simp only [map_mul]
  rw [hu Z t g h₁ h₂, hv Z t g h₁ h₂, ← chV_val, ← chV_val, ← chV_val, chV_add, Units.val_mul]; ring

theorem Wt.add {u v : Γ(G.left, V)} {χ : X} (hu : Wt i V u χ) (hv : Wt i V v χ) : Wt i V (u + v) χ := by
  intro Z t g h₁ h₂
  simp only [map_add (f := _)]
  rw [hu Z t g h₁ h₂, hv Z t g h₁ h₂]; ring

theorem Wt.inv {u : Γ(G.left, V)ˣ} {χ : X} (hu : Wt i V u.val χ) : Wt i V (u⁻¹).val (-χ) := by
  intro Z t g h₁ h₂
  have e1 : (((t ≫ i) * g).left.appLE V ⊤ h₁).hom (u⁻¹).val * (((t ≫ i) * g).left.appLE V ⊤ h₁).hom u.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have e2 : (g.left.appLE V ⊤ h₂).hom (u⁻¹).val * (g.left.appLE V ⊤ h₂).hom u.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have e3 : t.left.appTop.hom (charUnit S X (-χ)).val * t.left.appTop.hom (charUnit S X χ).val = 1 := by
    rw [← chV_val, ← chV_val, ← Units.val_mul, ← chV_add, neg_add_cancel, chV_zero, Units.val_one]
  have e4 := hu Z t g h₁ h₂
  linear_combination (-((((t ≫ i) * g).left.appLE V ⊤ h₁).hom (u⁻¹).val * (g.left.appLE V ⊤ h₂).hom (u⁻¹).val *
      (g.left.appLE V ⊤ h₂).hom u.val)) * e3 - (((t ≫ i) * g).left.appLE V ⊤ h₁).hom (u⁻¹).val * e2 -
    t.left.appTop.hom (charUnit S X (-χ)).val * (g.left.appLE V ⊤ h₂).hom (u⁻¹).val *
      (((t ≫ i) * g).left.appLE V ⊤ h₁).hom (u⁻¹).val * e4 +
    t.left.appTop.hom (charUnit S X (-χ)).val * (g.left.appLE V ⊤ h₂).hom (u⁻¹).val * e1

theorem Wt.res {u : Γ(G.left, V)} {χ : X} (hu : Wt i V u χ) (h : V' ≤ V) :
    Wt i V' ((G.left.presheaf.map (homOfLE h).op).hom u) χ := by
  intro Z t g h₁ h₂
  have k : ∀ (f : Z.left ⟶ G.left) (e : ⊤ ≤ f ⁻¹ᵁ V'),
      (f.appLE V' ⊤ e).hom ((G.left.presheaf.map (homOfLE h).op).hom u) =
        (f.appLE V ⊤ (e.trans (f.preimage_mono h))).hom u := by
    intro f e
    exact congrArg (fun φ => φ.hom u) (Scheme.Hom.map_appLE f e (homOfLE h).op)
  rw [k, k]; exact hu Z t g _ _

end Wt
end New.WeakNeron.ProperTorsion
