import Rational119
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
open Field GroupModel InnerForms
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
variable {G : QuasiSplitModel F n} {a : InnerCocycle G.group} (P : InnerPresentation a)
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (K : BundleLevel G.group.adelic)

theorem translate {H U V : GroupModel F n} (y : H.points F) (j : U.geom ≤ H.geom)
    (i : V.geom ≤ (moved y.val U).geom) (l : V.geom ≤ H.geom) (u : V.adelic) :
    ∃ z : U.adelic, adelicMap j z =
      H.diagonal k y * adelicMap l u * (H.diagonal k y)⁻¹ := by
  let b := fun v : Ramanujan.Place F => Matrix.GeneralLinearGroup.map (embedLocal v) y.val
  have hb : ∀ᶠ v in Filter.cofinite, b v ∈ integralGL (LocalIntegers v) n :=
    H.integralAtAlmostAll k y
  have he : ∀ v, ∀ x ∈ (moved y.val U).localPoints v,
      b v * x * (b v)⁻¹ ∈ U.localPoints v :=
    fun v x hx => (conjugation U (bar y.val⁻¹) (sep _) (inside _ _) v _ (chart _ _ v) x).mp hx
  refine ⟨InnerForms.conjMap (H := U) (D := moved y.val U) b he hb (adelicMap i u),?_⟩
  apply RestrictedProduct.ext
  intro v
  rfl

lemma undo {A : Type} [Group A] {Γ L : Subgroup A} {y r g x : A}
    (hy : y ∈ Γ) (hr : r ∈ Γ)
    (h : (y*g)⁻¹ * ((y*x*y⁻¹)⁻¹ * r) * (y*g) ∈ L) :
    ∃ b ∈ Γ, ∃ t ∈ L, x = b * g * t * g⁻¹ := by
  exact ⟨y⁻¹*r*y,Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hy) hr) hy,_,L.inv_mem h,by group⟩

#print axioms translate
