import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Pad_Defs
import Mathlib.FieldTheory.Minpoly.IsConjRoot
/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/ShaFiniteness/Pad/Transport.lean (Apache-2.0).
   Changes: private namespace; direct spectral-norm equality on algebraic lifts. -/
noncomputable section
namespace DOT1.S1PadNorm
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits Polynomial IntermediateField
open scoped OAI.NumberTheory.RankCircuits
variable {p : Nat.Primes}
private theorem existsLift {x : Cp p} (hx : IsAlgebraic (Padic p.val) x) :
    ∃ z : PadicAlgCl p.val, algebraMap _ _ z = x := by
  have h : x ∈ algebraicClosure (PadicAlgCl p.val) (Cp p) :=
    mem_algebraicClosure_iff.mpr (hx.tower_top _)
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure _ _)] at h
  exact h
private theorem conjNorm {x y : Cp p} (hx : IsAlgebraic (Padic p.val) x)
    (h : IsConjRoot (Padic p.val) x y) : ‖y‖ = ‖x‖ := by
  have hy := (h.isIntegral_iff.mp hx.isIntegral).isAlgebraic
  obtain ⟨x,rfl⟩ := existsLift hx
  obtain ⟨y,rfl⟩ := existsLift hy
  have h' : IsConjRoot (Padic p.val) y x := by
    let φ : PadicAlgCl p.val →ₐ[Padic p.val] Cp p := IsScalarTower.toAlgHom _ _ _
    have hmin : minpoly (Padic p.val) (φ y) = minpoly (Padic p.val) (φ x) := h.symm
    rw [minpoly.algHom_eq φ φ.injective y, minpoly.algHom_eq φ φ.injective x] at hmin
    exact hmin
  obtain ⟨σ,rfl⟩ := h'.exists_algEquiv
  simp only [norm_algebraMap']
  exact (spectralNorm_eq_of_equiv σ x).symm
private theorem applyPadMap (e : Pad p) (x : Padic p.val) :
    e (padMap e x) = algebraMap _ _ x := e.apply_symm_apply _
private theorem fixesPadMap {e : Pad p} {g : AutC} (hg : Fixes g (padQ e))
    (x : Padic p.val) : g (padMap e x) = padMap e x :=
  hg _ ⟨x,rfl⟩
private theorem fixConj {e : Pad p} {g : AutC} (hg : Fixes g (padQ e)) (z : ℂ) :
    IsConjRoot (Padic p.val) (e z) (e (g z)) := by
  let σ : Gal(Cp p/Padic p.val) :=
    { e.symm.trans (g.trans e) with
      commutes' := fun y => show e (g (padMap e y)) = _ by
        rw [fixesPadMap hg, applyPadMap] }
  have he : σ (e z) = e (g z) := congrArg (fun w => e (g w)) (e.symm_apply_apply _)
  exact he ▸ isConjRoot_of_algEquiv _ σ
theorem norm_of_fixes {e : Pad p} {g : AutC} (hg : Fixes g (padQ e))
    (z : ℂ) (hz : IsAlgebraic (Padic p.val) (e z)) : ‖e (g z)‖ = ‖e z‖ :=
  conjNorm hz (fixConj hg z)
theorem residue_strict {e : Pad p} {g : AutC} (hg : Fixes g (padQ e))
    (z : ℂ) (hz : IsAlgebraic (Padic p.val) (e z)) (hsmall : ‖e z‖ < 1) :
    ‖e (g z - z)‖ < 1 := by
  rw [map_sub, sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
  rw [norm_of_fixes hg z hz, norm_neg, max_self]
  exact hsmall
end DOT1.S1PadNorm
