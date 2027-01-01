import InnerEvalSep
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Matrix.GeneralLinearGroup Field
noncomputable section
variable {F K E : Type} [Field F] [Field K] [Field E] {n : ℕ} (H : GroupModel F n)

variable {H} {a : InnerCocycle H} (P : InnerPresentation a)

def innerPoint (x : P.model.points F) : H.geom :=
  ⟨_,(P.descent _).mp (base_point P.model x)⟩

theorem inner_galois (x : P.model.points F) (g : absoluteGaloisGroup F) :
    galMatrix g (innerPoint P x).val = (a.z g)⁻¹ * (innerPoint P x).val * a.z g := by
  let y := map (algebraMap F (AlgebraicClosure F)) x.val
  have e : galMatrix g y = y := Units.ext (Matrix.ext fun i j => g.commutes (x.val.val i j))
  have h : galMatrix g P.u = P.u * a.z g := by rw [← P.splits g,mul_inv_cancel_left]
  change galMatrix g (P.u⁻¹*y*P.u) = (a.z g)⁻¹ * (P.u⁻¹*y*P.u) * a.z g
  rw [_root_.map_mul,_root_.map_mul,map_inv,h,e,mul_inv_rev]
  simp only [mul_assoc]

theorem inner_scalar (x : P.model.points F) (c : RationalCharacter H) :
    ∃ r : Fˣ, algebraMap F (AlgebraicClosure F) r.val =
      (c.χ (AlgebraicClosure F) (innerPoint P x)).val := by
  let y := innerPoint P x
  let b := c.χ (AlgebraicClosure F) y
  have hs : IsSeparable F b.val := by
    unfold b
    rw [c.value]
    exact inner_eval_sep P.u P.separable x.val c.p
  have hf (g : Gal(AlgebraicClosure F/F)) : g b.val = b.val := by
    let z : H.geom := ⟨_,a.inside g⟩
    have e : g.toRingEquiv.toRingHom.comp (algebraMap F (AlgebraicClosure F)) =
        algebraMap F (AlgebraicClosure F) := RingHom.ext g.commutes
    exact (char_natural H c _ e y (z⁻¹*y*z) (inner_galois P x g)).trans
      (congrArg Units.val (char_conj H c y (z⁻¹*y*z) z rfl))
  obtain ⟨r,hr⟩ := InnerForms.descend_scalar hs hf
  have hn : r ≠ 0 := by
    intro h
    exact b.ne_zero (by rw [← hr,h,map_zero])
  exact ⟨Units.mk0 r hn,hr⟩
