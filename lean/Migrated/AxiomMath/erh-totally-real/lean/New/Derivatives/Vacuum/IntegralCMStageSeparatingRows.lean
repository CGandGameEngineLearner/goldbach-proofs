import New.Derivatives.Vacuum.IntegralCMStageRaynaud
import Lib.General.NumberTheory.TotallyRealBase

/-! # Separating Raynaud rows on one stage chart at every prime above p -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField New New.Space New.Raynaud Matrix MvPowerSeries
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage

private theorem exists_embedding_at_prime {E : Type} [Field E] [NumberField E]
    (p : ℕ) [hp : Fact p.Prime] [PadicPlace p] (w : FinPlace E) (hw : w ∈ finPlacesAbove E p) :
    ∃ τ : E →+* ℂ, placeOfEmb (ιₚ.comp τ) = w := by
  classical
  let e (τ : E →+* ℂ) := (padicEmbOfPlace (galoisClosureC E) (p := p)).comp (toGaloisClosureC E τ)
  have eval (τ : E →+* ℂ) (x : E) : algebraMap (PadicAlgCl p) ℂ_[p] (e τ x) = ιₚ (τ x) :=
    algebraMap_padicEmbOfPlace _ _
  have inj : Function.Injective e := by
    intro τ σ h
    ext x
    exact ιₚ.injective ((eval τ x).symm.trans (h ▸ eval σ x))
  have onto : Function.Surjective e := ((Fintype.bijective_iff_injective_and_card e).2
    ⟨inj, by rw [NumberField.Embeddings.card E ℂ, AlgHom.card ℚ E (PadicAlgCl p)]⟩).2
  have pos : 0 < (Finset.univ.filter fun f : E →ₐ[ℚ] PadicAlgCl p ↦ placeOfEmb f.toRingHom = w).card := by
    rw [card_filter_placeOfEmb_eq_localDeg E hw]
    exact Nat.mul_pos (w.asIdeal.ramificationIdx_pos ℤ) (w.asIdeal.inertiaDeg_pos ℤ)
  obtain ⟨f, hf⟩ := Finset.card_pos.mp pos
  obtain ⟨τ, rfl⟩ := onto f
  refine ⟨τ, Eq.trans ?_ (Finset.mem_filter.mp hf).2⟩
  ext x
  rw [mem_placeOfEmb,mem_placeOfEmb]
  change ‖ιₚ (τ (x : E))‖ < 1 ↔ ‖e τ (x : E)‖ < 1
  rw [← eval, norm_algebraMap']

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (M : IntegralCMStage P s K)

/-- On any fixed integral Lie chart of the stage the reduced Raynaud gradients separate
the common nullspace of the prime ideal, at every prime over p. One actual order scalar
acts on these rows by distinct residue-field eigenvalues. -/
theorem separating_rows_at_primes (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    letI := M.action
    letI := geometricChartAlgebra p
    let R := embValRing (p := p)
    let D := valRingCp p
    let Ω := IsLocalRing.ResidueField D
    let f := (IsLocalRing.residue D).comp (algebraMap R D)
    let A := (Over.pullback (integralBase K.val.toRingHom p)).obj M.principal.group
    ∀ {I : Type} [Fintype I] [DecidableEq I] {U : A.left.Opens} {z : I → Γ(A.left,U)}
      {m : 𝓞 (P.E s) → Matrix I I R}, IsLieChart A (𝟙 _) U z m →
      ∀ w ∈ finPlacesAbove (P.E s) p, ∃ (r : ℕ+) (H : Fin r → I → Ω) (μ : Fin r → Ω) (a : 𝓞 (P.E s)),
        Function.Injective μ ∧ (∀ j v, H j ⬝ᵥ ((m a).map f *ᵥ v) = μ j * (H j ⬝ᵥ v)) ∧
        ∀ v, (∀ b ∈ w.asIdeal, (m b).map f *ᵥ v = 0) → (∀ j, H j ⬝ᵥ v = 0) → v = 0 := by
  classical
  let := M.action
  let := geometricChartAlgebra p
  let R := embValRing (p := p)
  let D := valRingCp p
  let Ω := IsLocalRing.ResidueField D
  let ρ := IsLocalRing.residue D
  let f := ρ.comp (algebraMap R D)
  let : Algebra R Ω := f.toAlgebra
  let : IsScalarTower R D Ω := .of_algebraMap_eq' rfl
  dsimp only
  intro I _ _ U z m chart w hw
  obtain ⟨τ, rfl⟩ := exists_embedding_at_prime p w hw
  let w := placeOfEmb (ιₚ.comp τ)
  let F := 𝓞 (P.E s) ⧸ w.asIdeal
  obtain ⟨B,j,grp,act,kernel,_,r,χ,x,δ,_,_,_,_,card,lift,coords,_⟩ := M.hasMarkedCartierTowerAt p τ
  let := grp
  let := act
  obtain ⟨Y,hY⟩ := exists_formalScalarChart chart
  have dim := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
    (.of_hasPullback M.principal.group.hom (integralBase K.val.toRingHom p)) M.relativeDimension
  obtain ⟨T,H,family,jets⟩ := kernel.exists_tameKernelLiftFamily coords hY dim
  have sep := jets.separates family.2.1 kernel.2.2.2.2.1 chart hY
  have hp : (p : Ω) = 0 := by
    rw [← map_natCast ρ]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr (fun h ↦
      (New.norm_p_lt_one (p := p) (F := ℂ_[p])).ne (New.isUnit_integer_iff_norm_eq_one.mp h))
  obtain ⟨u,ord⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Fˣ)).mp inferInstance
  obtain ⟨a,_,_,rep⟩ := family.1.exists_jacobian_representative (hY := hY) (p := p) (w := w) chart ρ hp u
  let row (k : Fin r) (i : I) := ρ (coeff (Finsupp.single i 1) (H k))
  let μ (k : Fin r) := f (χ u ^ p ^ k.val)
  refine ⟨r,row,μ,a,?_,?_,sep Ω hp⟩
  · intro i j eq
    by_contra ne
    have unit := (unit_sub_of_tame_generator card (cmPrimeResidue p τ) χ lift u ord i j ne).map f
    rw [map_sub,show f (χ u ^ p ^ i.val) = _ from eq,sub_self] at unit
    exact not_isUnit_zero unit
  · intro j v
    have eig : row j ᵥ* (m a).map f = μ j • row j := by
      rw [← rep]
      exact family.gradient_eigen ρ u j
    rw [dotProduct_mulVec,eig,smul_dotProduct,smul_eq_mul]

end ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage
