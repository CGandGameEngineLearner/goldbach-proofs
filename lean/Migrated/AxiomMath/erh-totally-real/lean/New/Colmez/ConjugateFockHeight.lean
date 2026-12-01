import New.Colmez.ConjugateMarkedPeriods

/-! # The geometric stage height from the conjugate Fock scales -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov
open scoped Classical
namespace ERH.Colmez

/-- Across all embeddings the actual Fock derivatives have determinant mean
twice the stage height plus the integral index. Both the fractional-ideal
lattice and the polarisation datum may vary with the embedding. -/
theorem conjugate_fock_height_sum
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {A : Over (Spec (of (𝓞 L)))} [AddObj A] {O : Type} [Ring O] [hMod : ModuleObj O A]
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} {w : ι → Γ(A.left,V)}
    {m : O → Matrix ι ι (of L)} {d : ℕ}
    (hsm : SmoothOfRelativeDimension d A.hom) (hw : IsLieChart A (genericBase L) V w m)
    (integ : ∀ i, (Pi.single i 1 : ι → L) ∈ lieLattice A w)
    (E : (L →+* ℂ) → Type) [∀ σ, Field (E σ)] [∀ σ, CMType (E σ)] [∀ σ, WeilData (E σ)]
    (B : (L →+* ℂ) → Over (Spec (of ℂ))) [∀ σ, AddObj (B σ)] [∀ σ, ModuleObj O (B σ)]
    {p : ∀ σ : L →+* ℂ, (Over.map (complexBase σ)).obj (B σ) ⟶ A}
    (hp : ∀ σ, IsGroupBaseChange (R := O) _ (p σ))
    (u : ∀ σ, Uniformisation (B σ) (InfinitePlace (E σ) × Unit → ℂ))
    (lat : ∀ σ, (u σ).lattice = realLattice (E σ) Unit)
    (mark : ∀ σ, ι ≃ InfinitePlace (E σ) × Unit)
    (χ : ∀ σ, O → InfinitePlace (E σ) × Unit → ℂ)
    (hm : ∀ σ a, ((m a).submatrix (mark σ).symm (mark σ).symm).map σ = Matrix.diagonal (χ σ a))
    (act : ∀ σ a v, (u σ).expMap ((Matrix.diagonal (χ σ a)).mulVec v) = a • (u σ).expMap v)
    (sep : ∀ σ i j, i ≠ j → ∃ a, χ σ a i ≠ χ σ a j) :
    let t (σ : L →+* ℂ) i := (fderiv ℂ (fun v ↦ PointFn.ofSection (w i) (of ℂ)
      (fibrePointEquiv (hp σ) ((u σ).expMap v)).left) 0 (Pi.single (mark σ i) 1))⁻¹
    ∑ i, avgOverComplexEmbs L (fun e ↦ Real.log (‖t e.toRingHom i‖ ^ 2)) =
      2 * faltingsHeight A + 2 * Real.log
        ((Submodule.span (𝓞 L) (Set.range fun i : ι ↦ (Pi.single i 1 : ι → L))).toAddSubgroup.relIndex
          (lieLattice A w).toAddSubgroup : ℝ) / Module.finrank ℚ L := by
  intro t
  have fibre (σ) := periodDatum_of_conjugate_fock hw (hp σ) (u σ) (lat σ) (mark σ)
    (χ σ) (hm σ) (act σ) (sep σ)
  let : ModuleObj ℤ A := instModuleObjInt
  exact sum_avgOverComplexEmbs_log_sq_norm_eq hsm (hw.restrictInt hMod)
    (t := fun e i ↦ t e.toRingHom i) (fun e ↦ (fibre e.toRingHom).1) (fun σ ↦ (fibre σ).2.1) integ

end ERH.Colmez
