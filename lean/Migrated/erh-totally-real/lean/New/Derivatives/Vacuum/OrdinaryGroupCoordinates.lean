import New.Derivatives.Sharpness.LeastValuation
import New.Derivatives.Vacuum.MarkedOrdinaryChart

/-! # Physical ordinary coordinates from the integral group law

Use the same addition law for the marked Lie parametrization and the Poincaré frame.
Differentiating its second argument constructs the vector fields in smooth parameters.
The calculation uses `New.copySubst` and the argument of
`New.MarkedFrame.SmoothChart.ofGroupLaw` on Team E's branch.
-/

noncomputable section

namespace ERH.VacuumDescent

open New MvPowerSeries NumberField Finset

variable {σ : Type} [Fintype σ] {p : ℕ} [Fact p.Prime]

/-- Insert the two marked Lie parametrizations in their respective sets of variables. -/
def ordinaryCoordinatePair {R : Type} [CommRing R] (T : σ → MvPowerSeries σ R) :
    σ ⊕ σ → MvPowerSeries (σ × Fin 2) R :=
  Sum.elim (fun j ↦ copySubst (Pi.single (0 : Fin 2) (1 : R)) (T j))
    (fun j ↦ copySubst (Pi.single (1 : Fin 2) (1 : R)) (T j))

private lemma pair_zero {R : Type} [CommRing R] (T : σ → MvPowerSeries σ R)
    (hT : ∀ j, constantCoeff (T j) = 0) : ∀ v, constantCoeff (ordinaryCoordinatePair T v) = 0 := by
  rintro (j | j) <;> simp only [ordinaryCoordinatePair, Sum.elim_inl, Sum.elim_inr, copySubst_apply]
  all_goals exact (constantCoeff_subst_at_origin (fun _ ↦ by simp) _).trans (hT j)

private abbrev firstAxis {R : Type} [CommRing R] : σ ⊕ σ → MvPowerSeries σ R :=
  Sum.elim MvPowerSeries.X 0

omit [Fintype σ] in
private lemma firstAxis_zero {R : Type} [CommRing R] (v : σ ⊕ σ) :
    constantCoeff (firstAxis (R := R) v) = 0 := by cases v <;> simp [firstAxis]

private lemma restrict_pair {R : Type} [CommRing R] (T : σ → MvPowerSeries σ R)
    (hT : ∀ j, constantCoeff (T j) = 0) (v : σ ⊕ σ) :
    killCompl (Function.Embedding.sectL σ (0 : Fin 2)) (ordinaryCoordinatePair T v) =
      (firstAxis (R := R) v).subst T := by
  have hs := hasSubst_of_constantCoeff_zero hT
  cases v with
  | inl j =>
    change killCompl _ (copySubst _ (T j)) = (MvPowerSeries.X j).subst T
    rw [killCompl_copySubst, subst_X hs]
    simp [← Pi.one_def]
  | inr j =>
    change killCompl _ (copySubst _ (T j)) = (0 : MvPowerSeries σ R).subst T
    rw [killCompl_copySubst, ← coe_substAlgHom hs, map_zero]
    simp [← Pi.zero_def, hT]

private lemma restrict_pair_subst (T : σ → MvPowerSeries σ ℂ_[p])
    (hT : ∀ j, constantCoeff (T j) = 0) (F : MvPowerSeries (σ ⊕ σ) (valRingCp p)) :
    killCompl (Function.Embedding.sectL σ (0 : Fin 2)) ((seriesToCp F).subst (ordinaryCoordinatePair T)) =
      (seriesToCp (F.subst (firstAxis (R := valRingCp p)))).subst T := by
  have ha := hasSubst_of_constantCoeff_zero (firstAxis_zero (σ := σ) (R := valRingCp p))
  have hs := hasSubst_of_constantCoeff_zero hT
  have hb := hasSubst_of_constantCoeff_zero (pair_zero T hT)
  have hcomp : (fun v ↦ (map (valRingCp p).subtype (firstAxis v)).subst T) =
      (fun v ↦ killCompl (Function.Embedding.sectL σ (0 : Fin 2)) (ordinaryCoordinatePair T v)) := by
    funext v
    rw [restrict_pair T hT]
    cases v <;> simp [firstAxis]
  rw [seriesToCp, map_subst ha, subst_comp_subst_apply (ha.map _) hs, hcomp]
  have hz : HasSubst fun v ↦ killCompl (Function.Embedding.sectL σ (0 : Fin 2)) (ordinaryCoordinatePair T v) :=
    hasSubst_of_constantCoeff_zero fun v ↦ by rw [restrict_pair T hT, constantCoeff_subst_at_origin hT, firstAxis_zero]
  ext d
  rw [coeff_killCompl, coeff_subst hb, coeff_subst hz]
  refine finsum_congr fun _ ↦ ?_
  simp only [← coeff_killCompl, map_finsuppProd, map_pow]

/-- The differential of an integral addition law supplies the full system of invariant
vector fields for a fixed marked parametrization. Only its tangent entries at zero are used. -/
theorem exists_vectorFields_of_integral_addition
    (T : σ → MvPowerSeries σ ℂ_[p]) (hT : ∀ j, constantCoeff (T j) = 0)
    (G : σ → MvPowerSeries (σ ⊕ σ) (valRingCp p))
    (hadd : ∀ j, copySubst (1 : Fin 2 → ℂ_[p]) (T j) = (seriesToCp (G j)).subst (ordinaryCoordinatePair T))
    (J : σ → σ → valRingCp p) (hJ : ∀ i j, constantCoeff (pderiv i (T j)) = (J i j : ℂ_[p])) :
    ∃ V : σ → σ → MvPowerSeries σ (valRingCp p),
      ∀ i j, pderiv i (T j) = (seriesToCp (V i j)).subst T := by
  classical
  let axis := Function.Embedding.sectL σ (0 : Fin 2)
  let c (i : σ) : σ ⊕ σ → valRingCp p := Sum.elim 0 (J i)
  let V (i j : σ) := ∑ v, ((pderiv v (G j)).subst firstAxis) * C (c i v)
  refine ⟨V, fun i j ↦ ?_⟩
  have hder (v : σ ⊕ σ) : killCompl axis (pderiv (i, (1 : Fin 2)) (ordinaryCoordinatePair T v)) =
      C (c i v : ℂ_[p]) := by
    cases v <;> simp [ordinaryCoordinatePair, axis, pderiv_copySubst, killCompl_copySubst, c,
      ← Pi.zero_def, hJ]
  have h := congrArg (fun f ↦ killCompl axis (pderiv (i, (1 : Fin 2)) f)) (hadd j)
  simp only [pderiv_copySubst, Pi.one_apply, one_smul, axis, killCompl_copySubst, ← Pi.one_def,
    rescale_one, RingHom.id_apply, pderiv_subst (hasSubst_of_constantCoeff_zero (pair_zero T hT)), map_sum, map_mul,
    hder, ← map_pderiv, restrict_pair_subst T hT] at h
  dsimp only [V]
  rw [h, map_sum, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hT), map_sum]
  apply sum_congr rfl
  intro v _
  simp only [map_mul, seriesToCp, map_C, substAlgHom_apply, subst_C]
  rfl

open ERH.GeometricSuppliers AlgebraicGeometry CategoryTheory

/-- Build the local input for the physical theta model from one integral addition law.
The marked Lie parametrization intertwines addition and has the quotient-dual tangent
pairing at the identity. The Poincaré and doubling frames are read on that same law. -/
def OrdinaryFrameChart.ofIntegralAddition
    {E : Type} [Field E] [CMType E] [PadicPlace p]
    {B : AlgebraicGeometry.Scheme.{0}} (model : CubicalFibreModel B)
    {M : Type*} [AddCommGroup M] [Module (valRingCp p) M] [Module (𝓞 E) M]
    [SMulCommClass (valRingCp p) (𝓞 E) M]
    (Q : QuotientDualMarkedTangents (valRingCp p) (𝓞 E) M (InfinitePlace E) (integralMark (p := p)))
    (b : Module.Basis (InfinitePlace E) (valRingCp p) M) (hspl : SplitsCompletely E p)
    (U : MvPowerSeries (InfinitePlace E) ℂ_[p]) (T : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p])
    (hT : ∀ j, constantCoeff (T j) = 0)
    (G : InfinitePlace E → MvPowerSeries (InfinitePlace E ⊕ InfinitePlace E) (valRingCp p))
    (hadd : ∀ j, copySubst (1 : Fin 2 → ℂ_[p]) (T j) = (seriesToCp (G j)).subst (ordinaryCoordinatePair T))
    (hpair : ∀ i j, constantCoeff (pderiv i (T j)) =
      (((Q.markedTangent i : Module.Dual (valRingCp p) M) (b j) : valRingCp p) : ℂ_[p]))
    (F : MvPowerSeries (InfinitePlace E) ℂ_[p]) (hF : constantCoeff F = 1) (hU : U = F.subst T)
    (P : MvPowerSeries (InfinitePlace E ⊕ InfinitePlace E) (valRingCp p))
    (hP : F.subst (fun j ↦ seriesToCp (G j)) = rename Sum.inl F * rename Sum.inr F * seriesToCp P)
    (pt : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E) (valRingCp p))) ⟶ model.X)
    (charts : (Fin (2 ^ 2) → model.chart) × model.chart)
    (lands : LandsIn pt (((model.line.pow (2 ^ 2)).mul (model.line.pull (model.multiple 2)).inv).opens charts))
    (hQ : F.subst (fun j ↦ (seriesToCp (G j)).subst (Sum.elim MvPowerSeries.X MvPowerSeries.X)) =
      F ^ 4 * seriesToCp (model.normalizedDoubling pt charts lands)) : OrdinaryFrameChart model U T := by
  classical
  let fields := exists_vectorFields_of_integral_addition T hT G hadd _ hpair
  let V := fields.choose
  have hV : ∀ i j, pderiv i (T j) = (seriesToCp (V i j)).subst T := fields.choose_spec
  let D (i : InfinitePlace E) := ∑ j, V i j • pderiv (R := valRingCp p) j
  have hD (i j : InfinitePlace E) : D i (MvPowerSeries.X j) = V i j := by
    simp [D, pderiv_X, Pi.single_apply]
  have hp (i j : InfinitePlace E) : constantCoeff (D i (MvPowerSeries.X j)) =
      (Q.markedTangent i : Module.Dual (valRingCp p) M) (b j) := by
    apply Subtype.ext
    rw [hD, ← hpair]
    have h := congrArg constantCoeff (hV i j)
    rw [constantCoeff_subst_at_origin hT, seriesToCp, constantCoeff_map] at h
    exact h.symm
  have hG (j : InfinitePlace E) : constantCoeff (seriesToCp (G j)) = 0 := by
    have h := congrArg constantCoeff (hadd j)
    rw [copySubst_apply, constantCoeff_subst_at_origin (fun _ ↦ by simp), hT] at h
    exact (h.trans (constantCoeff_subst_at_origin (pair_zero T hT) _)).symm
  exact ofQuotientDualMarkedTangents model Q b hspl D hp U T hT
    (fun i j ↦ (hV i j).trans (by rw [hD])) F hF hU (fun j ↦ seriesToCp (G j)) hG P hP pt charts lands hQ

end ERH.VacuumDescent
