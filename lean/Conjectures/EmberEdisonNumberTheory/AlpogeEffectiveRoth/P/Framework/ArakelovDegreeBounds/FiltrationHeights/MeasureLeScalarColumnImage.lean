module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.StepBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ToFunElim
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

theorem mulEqOne_56 {ι κ : Type} [Fintype κ] [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (R : Type) [CommRing R] (h : s * t = 1) : intMatrixCast R s * intMatrixCast R t = 1 := by
  have := Matrix.map_mul (L := s) (M := t) (f := Int.castRingHom R)
  rw [h, Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this.symm

theorem applyIteCastEq {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : intMatrixCast R (reindexMatrix ℤ e) = reindexMatrix R e := by
  ext k i
  simp [reindexMatrix]

theorem matrixEqOne_36 {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : reindexMatrix ℤ e.symm * reindexMatrix ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [reindexMatrix, hk.symm]) (by simp)]
  simp [reindexMatrix, Matrix.one_apply, eq_comm]

theorem SubmoduleSystem.Sub.submoduleSystemEqUniv {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (SubmoduleSystem.Sub.pi U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  refine (SubmoduleSystem.Sub.subIdentity_17 (fun (_ : Unit) (_ : J) => (1 : R)) U).symm.trans ?_
  refine Finset.sup_congr rfl fun j _ => ?_
  have one : (fun _ _ => 1 : Matrix Unit Unit R) = 1 := by ext; simp
  exact (congrArg (fun t : Matrix Unit Unit R => (U j).map t) one).trans (SubmoduleSystem.Sub.matrixEqS _)

namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem botIdentity_19 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    restrictedKernel t S = ⊥ := by
  rw [restrictedKernel, SubmoduleSystem.Sub.comapSubmoduleEqBot (mulEqOne_56 ℚ h), inf_bot_eq]

theorem subEqZero_5 (n : A.X ℓ) : A.grpOverPrimes ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [grpOverPrimes, subEqBot, ClosedSubmoduleSystem.subEqZero_2 n.pt.2]

theorem subEqZero_4 {n : A.X ℓ} (hn : (A.pl ℓ).integralIdentity n = 0) : A.grpOverPrimes ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [grpOverPrimes, subIdentity_2, ClosedSubmoduleSystem.cardIdentity_6 n.pt.2, ← GeometryPlace.integralIdentity, hn, mul_zero]

theorem addIdentity_266 (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.grpOverPrimes ℓ (directSumSubspace S S') n = A.grpOverPrimes ℓ S n + A.grpOverPrimes ℓ S' n := by
  rw [grpOverPrimes, directSumSubspace, A.realize_directSum, ClosedSubmoduleSystem.directSumSubmodulesEqAdd_3 (A.isPure_and_localRank_eq_rank ℓ S).1 (A.isPure_and_localRank_eq_rank ℓ S').1 n.pt.2, grpOverPrimes, grpOverPrimes]

theorem evalDistinctIdentity_6 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.grpOverPrimes ℓ (rationalImage t S) n = A.grpOverPrimes ℓ S n := by
  rw [grpOverPrimes, grpOverIdentity_3 ℓ h, ClosedSubmoduleSystem.limUnderEqInfCommEq h (A.isPure_and_localRank_eq_rank ℓ S).1 n.pt.2, grpOverPrimes]

theorem evalDistinctEq (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.grpOverPrimes ℓ (reindexSubspace e S) n = A.grpOverPrimes ℓ S n := by
  classical
  rw [← evalDistinctIdentity_6 ℓ (matrixEqOne_36 e) S n, rationalImage, applyIteCastEq]

theorem sumIdentity_69 (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.grpOverPrimes ℓ (BinaryForms.piSubspace U) n = ∑ j, A.grpOverPrimes ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ U : ι → A.M.Sub Unit,
    A.grpOverPrimes ℓ (BinaryForms.piSubspace U) n = ∑ j, A.grpOverPrimes ℓ (U j) n) (fun α β _ e ih U => ?_) (fun U => ?_) (fun α _ ih U => ?_) ι
  · let : Fintype α := .ofEquiv β e.symm
    have h := evalDistinctEq ℓ e (BinaryForms.piSubspace (U ∘ e)) n
    rw [AnalyticOnNhdBallMapsToKroneckerData.sIdentityEq_2, Function.comp_assoc, e.self_comp_symm, Function.comp_id, ih] at h
    rw [h, ← e.sum_comp]
    rfl
  · rw [AnalyticOnNhdBallMapsToKroneckerData.sIdentity_2 (BinaryForms.piSubspace U) ⊥, subEqZero_5, Fintype.sum_empty]
  · have h := evalDistinctEq ℓ (Equiv.optionEquivSumPUnit α) (BinaryForms.piSubspace U) n
    have e : U ∘ (Equiv.optionEquivSumPUnit α).symm = Sum.elim (U ∘ some) fun _ : Unit => U none := by
      funext j
      cases j <;> rfl
    rw [AnalyticOnNhdBallMapsToKroneckerData.sIdentityEq_2, e, AnalyticOnNhdBallMapsToKroneckerData.elimIdentity_5, AnalyticOnNhdBallMapsToKroneckerData.uIdentity, addIdentity_266, ih] at h
    rw [← h, Fintype.sum_option, add_comm]
    rfl

theorem stepIdentity_5 {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).integralIdentity n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.grpOverPrimes ℓ (y.step a) n := by
  simp only [(A.pl ℓ).grpOverIdentity_2 y hy n hn, grpOverPrimes, A.realize_eq_pl]

theorem matrixEqRel [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (directSumSubspace S S') =
      (A.pl ℓ).T.rel (A.realize ℓ (S ⊔ S')) (A.realize ℓ S ⊔ A.realize ℓ S') := by
  have cast : intMatrixCast ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [Matrix.one_apply]
  simp only [localImageDefectENNReal, directSumSubspace, cast, A.realize_directSum, SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS]

theorem addBound_86 (d : ArakelovDegree A) {S S' : A.M.Sub ι} (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (n : A.X ℓ) :
    A.grpOverPrimes ℓ S n + A.grpOverPrimes ℓ S' n - A.localJoinDefect ℓ S S' ≤ A.grpOverPrimes ℓ (S ⊔ S') n + A.grpOverPrimes ℓ (S ⊓ S') n := by
  classical
  have fin := matrixDistinct ℓ (d.summable (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) _ (submoduleSystemDirectSumSubmodules hS hS'))
  rw [matrixEqRel] at fin
  simp only [grpOverPrimes, comapMatrixEq]
  exact ClosedSubmoduleSystem.relLeS (A.isPure_and_localRank_eq_rank ℓ S).1 (A.isPure_and_localRank_eq_rank ℓ S').1 (A.isPure_and_localRank_eq_rank ℓ _).1 ((A.realize ℓ).mono.le_map_sup S S') fin n.pt.2

theorem resLeRel (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.realize P (s.sup S)) (s.sup fun j => A.realize P (S j)) := by
  have h := (A.map_red_le_and_rel_le P (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (SubmoduleSystem.Sub.pi fun j : s => S j)).2
  have cast : ∀ (R : Type) [CommRing R],
      intMatrixCast R (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 := fun R _ => by
    funext _ _
    exact Int.cast_one
  rw [redEqSubmoduleSystem, grpOverEqSubmoduleSystem, cast, cast, SubmoduleSystem.Sub.submoduleSystemEqUniv, SubmoduleSystem.Sub.submoduleSystemEqUniv, SubmoduleSystem.Sub.submoduleSystemEqUniv] at h
  simpa only [Finset.univ_eq_attach, Finset.sup_attach s S, Finset.sup_attach s fun j => A.red P (S j),
    Finset.sup_attach s fun j => A.realize P (S j)] using h

theorem resInProof_11 (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : StepLogCondition y δ R) : StepLogCondition (A.reduceFiltration P y) δ R :=
  hy.isometryOfDistEq _ _ _

end ArithmeticGaussianGeometry

namespace ArakelovDegree
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {y z : A.M.F} {δ R : ℝ}
include d

theorem relBound_59 (hδ : 0 < δ) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R)
    (P : Nat.Primes) (i : ℤ) :
    RealValuedLattice.rel ((A.reduceFiltration P (y ⊞₂ z)).step (i * δ)) ((A.reduceFiltration P y ⊞₂ A.reduceFiltration P z).step (i * δ)) ≤
      ((A.pl P).T.rel (A.realize P ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.realize P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  have fin := d.relDistinct_13 hδ xEqZero subringInProof_8 hy hz P i
  rw [resEqRed, (resInProof_11 P hy).stepEqIcc hδ (resInProof_11 P hz)]
  rw [hy.stepEqIcc hδ hz] at fin ⊢
  set s := Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊
  set S : ℤ → A.M.Sub Unit := fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)
  have low : (s.sup fun j => A.red P (S j)) ≤ A.red P (s.sup S) :=
    Finset.sup_le fun j hj => (A.red P).mono (Finset.le_sup hj)
  refine (RealValuedLattice.relBound _ (b := s.sup fun j => A.red P (S j))
    (Finset.sup_mono_fun fun j _ => (A.red P).mono.map_inf_le _ _)).trans ?_
  rw [RealValuedLattice.rel, inf_eq_right.2 low, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, ← FiniteMassSubmoduleSystem.relEqSub low]
  exact ENNReal.toReal_mono fin (resLeRel P s S)

theorem measureLeScalarColumnImage (hδ : 0 < δ) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂ L2Filtration.jointRankMeasure (A.reduceFiltration P (y ⊞₂ z)) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P z) ≤ 2 * A.scalarColumnImage P y z := by
  have hw := resInProof_11 P ((hy.leOrGtNegDiv hδ).box hδ (hz.leOrGtNegDiv hδ))
  have hw' := (resInProof_11 P (hy.leOrGtNegDiv hδ)).box hδ (resInProof_11 P (hz.leOrGtNegDiv hδ))
  have two : ((2 * ⌊R / δ⌋₊ : ℕ) : ℝ) * δ = ⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ := by push_cast; ring
  rw [L2Filtration.measureEqRel (by simp only [resIdentity_2, L2Filtration.addIdentity]), scalarColumnImageEqIoc P hδ hy hz,
    integralEqIoc hδ (r := 2 * ⌊R / δ⌋₊) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => RealValuedLattice.relEqZero (by rw [hw'.existsComputableEffectiveCase.low a (two ▸ ha)]; exact le_top))
      (fun a ha => RealValuedLattice.relEqZero (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hδ.le) zero_le_two
  push_cast
  exact Finset.sum_le_sum fun i _ => by exact_mod_cast d.relBound_59 hδ xEqZero subringInProof_8 hy hz P i

end ArakelovDegree
end ArithmeticProofFramework
