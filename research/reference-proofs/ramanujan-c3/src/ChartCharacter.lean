import InnerScalar
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Matrix.GeneralLinearGroup Field
noncomputable section
variable {F K E : Type} [Field F] [Field K] [Field E] {n : ℕ} (H : GroupModel F n)

theorem char_across [Algebra F K] [Algebra F E] (c : RationalCharacter H)
    (i : AlgebraicClosure F →ₐ[F] E) (j : K →+* E)
    (hj : j.comp (algebraMap F K) = algebraMap F E)
    (x : H.points K) (y : H.geom) (z : H.points E)
    (h : map j x.val = z.val * map i.toRingHom y.val * z.val⁻¹)
    (r : Fˣ) (hr : algebraMap F (AlgebraicClosure F) r.val = (c.χ _ y).val) :
    (c.χ K x).val = algebraMap F K r.val := by
  have hi : i.toRingHom.comp (algebraMap F (AlgebraicClosure F)) = algebraMap F E :=
    RingHom.ext i.commutes
  have hy : map i.toRingHom y.val ∈ H.points E := by
    apply (H.cut E _).mpr
    intro p hp
    rw [← hi,← eval_change,(H.cut _ _).mp y.property p hp,map_zero]
  let Y : H.points E := ⟨_,hy⟩
  apply j.injective
  rw [char_natural H c j hj x (z*Y*z⁻¹) h,
    char_conj H c Y (z*Y*z⁻¹) z⁻¹ (by simp),← char_natural H c i.toRingHom hi y Y rfl,← hr]
  exact (i.commutes _).trans (DFunLike.congr_fun hj r.val).symm

theorem chart_matrix [Algebra F K] [Algebra F E]
    (i : AlgebraicClosure F →ₐ[F] E) (j : K →+* E)
    (hj : j.comp (algebraMap F K) = algebraMap F E)
    (x : MatGroup n F) (b : MatGroup n K) (u : MatGroup n (AlgebraicClosure F)) :
    map j (b * map (algebraMap F K) x * b⁻¹) =
      (map j b * map i.toRingHom u) *
      map i.toRingHom (u⁻¹ * map (algebraMap F (AlgebraicClosure F)) x * u) *
      (map j b * map i.toRingHom u)⁻¹ := by
  have he : map j (map (algebraMap F K) x) =
      map i.toRingHom (map (algebraMap F (AlgebraicClosure F)) x) :=
    Units.ext (Matrix.ext fun a b => (DFunLike.congr_fun hj (x.val a b)).trans (i.commutes _).symm)
  rw [map_mul,map_mul,map_inv,he,map_mul (map i.toRingHom),map_mul (map i.toRingHom),map_inv,mul_inv_rev]
  simp [mul_assoc]
