import WordSpectrum127
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η) (p : PlaceLift v)

variable (C : PinnedAction D) (Q : LocalWD p.frame (localDual B p))
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B)
include C in
theorem word_anchor (op : Q.openOrbit) (h : SphericalTriple p Q)
    (eq : DegreeWords d p s Q) : UnitRoots (labelAction s (p.toGlobal p.frame.frob)) := by
  intro x hx
  let _ : Nontrivial (Fin m → ℂ) := ⟨x,0,hx⟩
  let gen := (Reynolds.based_orbit D).generates
  have hn : 2 ≤ 2 * finrank ℂ (End ℂ (Fin m → ℂ)) :=
    Nat.le_mul_of_pos_right 2 Module.finrank_pos
  exact SatakeTest.same_roots (J := B.J) p.frame.frob (s.σ.comp p.toGlobal)
    (d.shiftedWeil p C gen Q.r) hn
    (fun b hb => (eq b hb).trans (d.degreeWord_value C gen p Q b))
    (satake_unit d p C Q op h) x hx

#print axioms word_anchor
