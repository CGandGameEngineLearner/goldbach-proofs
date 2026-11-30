import New.Derivatives.Vacuum.ReferencePolarizationFrame
import New.Derivatives.Vacuum.TraceOneThetaLine

/-! # Recover the marked reference polarization from its algebraic Weil pairings -/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Space New.Variety NumberField FourierTransform
open ERH.VacuumDescent.AppellHumbertLine

namespace ERH.VacuumDescent.CubicalFibreModel

variable {E : Type} [Field E] [CMType E] [WeilData E]
    {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
    {I J : Type} {R : LineBundle A.left I} {N : LineBundle A.left J}

/-- The ordinary theta-group commutator on the `m`-division points of the
marked lattice. This is an identity of algebraic operators on sections.
For each pair of periods one may use any unbounded set of levels. -/
def HasMarkedDivisionPairing
    (u : Uniformisation A (InfinitePlace E × Unit → ℂ)) (N : LineBundle A.left J) (d : ℕ) : Prop :=
  ∀ a ∈ idealLattice E Unit, ∀ b ∈ idealLattice E Unit, ∀ k : ℕ, ∃ m > k,
    HasPowerCommutator N m (u.expMap ((m : ℝ)⁻¹ • realImage a)) (u.expMap ((m : ℝ)⁻¹ • realImage b))
      (Real.fourierChar ((d : ℝ) * ratRiemannForm a b / m) : ℂ)

/-- A symmetric linear system with the marked algebraic Weil
pairings supplies Appell–Humbert coordinates with the actual Fock
polarization. At large division level the integer ambiguity in the phase,
divided by the level, has absolute value strictly less than one. -/
theorem HasPolarizedProjectivePower.of_linearSystemDivisionPairing
    (u : Uniformisation A (InfinitePlace E × Unit → ℂ)) (lat : u.lattice = realLattice E Unit)
    {d : ℕ} (cls : N.picClass = d • R.picClass) (gen : N.IsLinearSystem)
    (par : N.picClass.ParallelogramLaw) (mark : HasMarkedDivisionPairing u N d) :
    HasPolarizedProjectivePower (E := E) R (atGeneric (O := ℂ) u.expMap) d := by
  obtain ⟨B, χ, θ, coords⟩ := u.appell_humbert_of_linearSystem gen par
  refine ⟨J, N, θ, B, χ, cls, ⟨lat ▸ coords⟩, ?_⟩
  apply LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := realLattice E Unit))
  intro x hx
  apply LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := realLattice E Unit))
  intro y hy
  obtain ⟨a, ha, rfl⟩ := mem_realLattice.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_realLattice.mp hy
  let r := B.riemannForm (realImage a) (realImage b)
  let s := (d : ℝ) * ratRiemannForm a b
  simp only [LinearMap.smul_apply, nsmul_eq_mul]
  change r = s
  apply sub_eq_zero.mp
  apply eq_zero_of_unbounded_integral_quotients
  intro k
  obtain ⟨m, hm, comm⟩ := mark a ha b hb k
  have phase := (hasPowerCommutator_iff_of_thetaCoords u coords par ((Nat.zero_le k).trans_lt hm)
    (lat ▸ hx) (lat ▸ hy) _).mp comm
  change (Real.fourierChar (s / m) : ℂ) = (Real.fourierChar (r / m) : ℂ) at phase
  refine ⟨m, hm, ?_⟩
  rw [sub_div, AddChar.map_sub_eq_div, div_eq_one]
  exact (Circle.ext phase).symm
/-- Specialization to a projectively embedded reference power. -/
theorem HasPolarizedProjectivePower.of_divisionPairing [Finite J]
    (u : Uniformisation A (InfinitePlace E × Unit → ℂ)) (lat : u.lattice = realLattice E Unit)
    {d : ℕ} (cls : N.picClass = d • R.picClass) (emb : N.IsProjEmbedding A.hom)
    (par : N.picClass.ParallelogramLaw) (mark : HasMarkedDivisionPairing u N d) :
    HasPolarizedProjectivePower (E := E) R (atGeneric (O := ℂ) u.expMap) d := by
  exact HasPolarizedProjectivePower.of_linearSystemDivisionPairing u lat cls emb.isLinearSystem par mark

end ERH.VacuumDescent.CubicalFibreModel
