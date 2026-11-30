import New.Colmez.ConjugateFockHeight

/-! # The averaged height and the marked scales on the conjugate fibres -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov
open scoped Classical
namespace ERH.Colmez

/-- Use the labelled inverse derivatives in the conjugates' own Fock
coordinates to supply the determinant identity of the geometric Colmez
consumer. The comparison with the jet scales is required at each reading. -/
theorem scaleMean_of_conjugate_fock
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)
    (M : BottomCMModelFamily P) (hAvg : YuanZhangAveraged P M.height)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {A : Over (Spec (of (𝓞 L)))} [AddObj A] {O : Type} [Ring O] [hMod : ModuleObj O A]
    {V : A.left.Opens} {w : P.Φ s → Γ(A.left,V)}
    {m : O → Matrix (P.Φ s) (P.Φ s) (of L)} {d : ℕ}
    (hsm : SmoothOfRelativeDimension d A.hom) (hw : IsLieChart A (genericBase L) V w m)
    (integ : ∀ i, (Pi.single i 1 : P.Φ s → L) ∈ lieLattice A w)
    (E : (L →+* ℂ) → Type) [∀ σ, Field (E σ)] [∀ σ, CMType (E σ)] [∀ σ, WeilData (E σ)]
    (B : (L →+* ℂ) → Over (Spec (of ℂ))) [∀ σ, AddObj (B σ)] [∀ σ, ModuleObj O (B σ)]
    {p : ∀ σ : L →+* ℂ, (Over.map (complexBase σ)).obj (B σ) ⟶ A}
    (hp : ∀ σ, IsGroupBaseChange (R := O) _ (p σ))
    (u : ∀ σ, Uniformisation (B σ) (InfinitePlace (E σ) × Unit → ℂ))
    (lat : ∀ σ, (u σ).lattice = realLattice (E σ) Unit)
    (mark : ∀ σ, (P.Φ s) ≃ InfinitePlace (E σ) × Unit)
    (χ : ∀ σ, O → InfinitePlace (E σ) × Unit → ℂ)
    (hm : ∀ σ a, ((m a).submatrix (mark σ).symm (mark σ).symm).map σ = Matrix.diagonal (χ σ a))
    (act : ∀ σ a v, (u σ).expMap ((Matrix.diagonal (χ σ a)).mulVec v) = a • (u σ).expMap v)
    (sep : ∀ σ i j, i ≠ j → ∃ a, χ σ a i ≠ χ σ a j)
    (t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ)
    (hread : ∀ (e : L →ₐ[ℚ] ℂ) i, ‖t e i‖ = ‖(fderiv ℂ (fun v ↦ PointFn.ofSection (w i) (of ℂ)
      (fibrePointEquiv (hp e.toRingHom) ((u e.toRingHom).expMap v)).left) 0
      (Pi.single (mark e.toRingHom i) 1))⁻¹‖)
    (equiv : ∀ (σ : ℂ ≃+* ℂ), P.PreservesCMType s σ → ∀ (g : P.E s ≃ₐ[P.F] P.E s)
      (i j : P.Φ s), (∀ x : P.E s, σ (Φ i x) = Φ j (g x)) →
      ∃ a : (𝓞 L)ˣ, ∀ e : L →ₐ[ℚ] ℂ, ‖t ((σ.toRingHom.comp e.toRingHom).toRatAlgHom) j‖ =
        ‖e ((a : 𝓞 L) : L)‖ * ‖t e i‖)
    (height : faltingsHeight A = (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType)
    (idx : 2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun i : P.Φ s ↦
      (Pi.single i 1 : P.Φ s → L))).toAddSubgroup.relIndex (lieLattice A w).toAddSubgroup : ℝ) /
        Module.finrank ℚ L = MarkedCotangent.stageDiscrCorrection P s) (i : P.Φ s) :
    avgOverComplexEmbs L (fun e ↦ Real.log (‖t e i‖ ^ 2)) = -Real.log (P.bigOmega s) := by
  have hn (e : L →ₐ[ℚ] ℂ) (i) : t e i ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hread]
    exact norm_ne_zero_iff.mpr ((periodDatum_of_conjugate_fock hw (hp e.toRingHom) (u e.toRingHom)
      (lat e.toRingHom) (mark e.toRingHom) (χ e.toRingHom) (hm e.toRingHom)
      (act e.toRingHom) (sep e.toRingHom)).1 i)
  apply MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight P s M hAvg
    (fun e j ↦ Real.log (‖t e j‖ ^ 2)) (MarkedCotangent.avgOverComplexEmbs_const_of_stagePlace_unit_equivariant
      P s t hn equiv) _ i
  rw [← idx, mul_assoc, ← height]
  simp_rw [hread]
  exact conjugate_fock_height_sum hsm hw integ E B hp u lat mark χ hm act sep

end ERH.Colmez
