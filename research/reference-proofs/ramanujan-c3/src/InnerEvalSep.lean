import CharNatural
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Matrix.GeneralLinearGroup Field
noncomputable section
variable {F K E : Type} [Field F] [Field K] [Field E] {n : ℕ} (H : GroupModel F n)

theorem inner_eval_sep (u : MatGroup n (AlgebraicClosure F)) (hu : SepEntries u)
    (x : MatGroup n F) (p : Reg n F) :
    IsSeparable F (MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F))
      (entriesInv (u⁻¹ * map (algebraMap F (AlgebraicClosure F)) x * u)) p) := by
  let S := separableClosure F (AlgebraicClosure F)
  let i := algebraMap S (AlgebraicClosure F)
  obtain ⟨w,hw⟩ := InnerForms.lift_matrix i u
    (fun a b => ⟨⟨_,mem_separableClosure_iff.mpr (hu a b)⟩,rfl⟩)
  let y := w⁻¹ * map (algebraMap F S) x * w
  have h : map i y = u⁻¹ * map (algebraMap F (AlgebraicClosure F)) x * u := by
    unfold y
    rw [map_mul,map_mul,map_inv,hw]
    rfl
  let z := MvPolynomial.eval₂ (algebraMap F S) (entriesInv y) p
  have e : IsSeparable F (i z) := mem_separableClosure_iff.mp z.property
  unfold z at e
  rw [eval_change,h] at e
  exact e
