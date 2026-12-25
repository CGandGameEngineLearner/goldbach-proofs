module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace MatrixDegreeCalculus
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem oneIdentity_8 [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrixEqZero_27 : intMatrixCast ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem castIdentity_3 [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

theorem castIdentity_4 (s t : Matrix κ ι ℤ) : intMatrixCast ℚ (s - t) = intMatrixCast ℚ s - intMatrixCast ℚ t := Matrix.map_sub _ Int.cast_sub _ _

theorem matrixIdentity_148 (q : ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (q • t) = (q : ℚ) • intMatrixCast ℚ t := by ext; simp

theorem matrixIdentity_118 (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    intMatrixCast ℚ (fromCols t t') = fromCols (intMatrixCast ℚ t) (intMatrixCast ℚ t') := Matrix.fromCols_map _ _ _

theorem matrixEqFromRows (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    intMatrixCast ℚ (fromRows t t') = fromRows (intMatrixCast ℚ t) (intMatrixCast ℚ t') := Matrix.fromRows_map _ _ _

theorem matrixIdentity_140 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    intMatrixCast ℚ (fromBlocks t 0 0 t') = fromBlocks (intMatrixCast ℚ t) 0 0 (intMatrixCast ℚ t') := by
  simp [intMatrixCast, Matrix.fromBlocks_map]

theorem injectiveMatrix_11 : Function.Injective (intMatrixCast ℚ : Matrix κ ι ℤ → _) := Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem valuePos_34 (t : Matrix κ ι ℚ) : 0 < denMatrix t := Finset.prod_pos fun _ _ => Rat.den_pos _

theorem matrixEqDenMatrix (t : Matrix κ ι ℚ) : intMatrixCast ℚ (matrixInProof_195 t) = (denMatrix t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ denMatrix t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have int : (denMatrix t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [map_apply, matrixInProof_195, Matrix.smul_apply, smul_eq_mul, int, Rat.num_intCast]

theorem finitePlaceEqAlgebraMap (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ intMatrixCast ℚ u = (q : ℚ) • t :=
  ⟨denMatrix t, matrixInProof_195 t, by exact_mod_cast (valuePos_34 t).ne', by exact_mod_cast matrixEqDenMatrix t⟩

theorem qNeMatrix (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ intMatrixCast ℚ u = (q : ℚ) • t ∧ intMatrixCast ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, h⟩ := finitePlaceEqAlgebraMap t
  obtain ⟨q', u', hq', h'⟩ := finitePlaceEqAlgebraMap t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩
  · rw [matrixIdentity_148, h, smul_smul, Int.cast_mul, mul_comm]
  · rw [matrixIdentity_148, h', smul_smul, Int.cast_mul]

section Ring
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem arithmeticActionIdentity_88 (h : X ≤ comap (t - t') ⊥) {x} (hx : x ∈ X.1) : arithmeticAction M.W t x = arithmeticAction M.W t' x := by
  have := subIff_3.1 (submoduleSystemIffArithmeticAction.1 (h hx))
  rwa [arithmeticActionIdentity_8, sub_eq_zero] at this

theorem coeInjectiveImageCongrEq (h : X ≤ comap (t - t') ⊥) : X.map t = X.map t' :=
  aEqB fun _ => exists_congr fun _ => and_congr_right fun hx => by rw [arithmeticActionIdentity_88 h hx]

theorem ker_congr (h : X ≤ comap (t - t') ⊥) : X ⊓ comap t ⊥ = X ⊓ comap t' ⊥ :=
  aEqB fun _ => and_congr_right fun hx => submoduleSystemIffArithmeticAction.trans (arithmeticActionIdentity_88 h hx ▸ submoduleSystemIffArithmeticAction.symm)

theorem directSumSubmodulesEqComap_4 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.directSum X' ⊓ comap (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ comap t' (X.map t) := aEqB fun y => by
  simp only [specIffTop, iffIff, directSumSubmodulesIffInl, submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_6, arithmeticActionEqZero, arithmeticActionEqEval, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, e⟩, rfl⟩
    exact ⟨h', _, X.1.neg_mem h, by rw [map_neg, neg_eq_iff_add_eq_zero, e]⟩
  · rintro ⟨h', x, h, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem h, h'⟩, ?_⟩, rfl⟩
    change arithmeticAction M.W t (-x) + arithmeticAction M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem directSumSubmodulesEqComap_3 [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.directSum X' ⊓ comap (fromCols t t') ⊥ ⊓ comap (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ comap t ⊥).directSum ⊥ := aEqB fun x => by
  simp only [iffIff, directSumSubmodulesIffInl, submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_6, arithmeticActionEqZero, arithmeticActionEqEval, zero_add]
  refine and_congr_left fun e => ?_
  simp only [e, map_zero, add_zero, X'.1.zero_mem, and_true]

theorem directSumSubmodulesEqComap_2 (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.directSum X' ⊓ comap (fromBlocks t 0 0 t') ⊥ = (X ⊓ comap t ⊥).directSum (X' ⊓ comap t' ⊥) := aEqB fun x => by
  simp only [iffIff, directSumSubmodulesIffInl, submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionEqElim_2, arithmeticActionEqZero, add_zero, zero_add,
    funext_iff (f := Sum.elim _ _), Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  exact and_and_and_comm.trans (and_congr (and_congr_right fun _ => funext_iff.symm)
    (and_congr_right fun _ => funext_iff.symm))
end Ring

variable {A : ArithmeticGaussianGeometry} {S : A.M.Sub ι}

theorem supportMonomialEqStep {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : intMatrixCast ℚ u = q • t)
    (S : A.M.Sub ι) : rationalImage u S = S.map t := by rw [rationalImage, h, smulMemMapSmulEq hq.isUnit]

theorem idealEqRingHom {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : intMatrixCast ℚ u = q • t)
    (S : A.M.Sub ι) : restrictedKernel u S = S ⊓ comap t ⊥ := by rw [restrictedKernel, h, comapSubmoduleIdentity_6 hq.isUnit]

theorem evalDistinctIdentity (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : rationalImage (s * t) S = rationalImage s (rationalImage t S) := by
  rw [rationalImage, castIdentity_3, ← SubmoduleSystem.Sub.hIdentity]

theorem evalDistinctIdentity_4 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    rationalImage t (restrictedKernel (s * t) S) = restrictedKernel s (rationalImage t S) := by rw [restrictedKernel, castIdentity_3, ← comapEqV, rationalImage, comapSubmoduleIdentity_2]

theorem submoduleSystemIdentity_8 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : restrictedKernel t (restrictedKernel (s * t) S) = restrictedKernel t S := by
  rw [restrictedKernel, restrictedKernel, castIdentity_3, ← comapEqV, inf_assoc, ← comapSubmoduleIdentity_3, inf_bot_eq]

omit [Fintype κ] in
theorem arithmeticActionIdentity_15 (e : ι ≃ κ) (x : ι → A.M.W) : arithmeticAction A.M.W (reindexMatrix ℚ e) x = fun k => x (e.symm k) :=
  arithmeticActionIdentity_10 e.symm _ (fun k => by simp [reindexMatrix]) (fun k i h => by simp [reindexMatrix, ← Equiv.eq_symm_apply, h]) x

theorem iffSub {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (reindexSubspace e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [arithmeticActionIdentity_15] using hz
  · exact fun h => ⟨_, h, by simp [arithmeticActionIdentity_15]⟩

theorem arithmeticActionEqInl (x : ι ⊕ κ → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (projLeftMatrix ι κ)) x = fun i => x (.inl i) :=
  arithmeticActionIdentity_10 Sum.inl _ (fun k => by simp [projLeftMatrix]) (fun k i h => by simp [projLeftMatrix, h]) x

omit [Fintype ι] in
theorem arithmeticActionCastRingHom (x : κ → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  ext (i | k) <;> simp [arithmeticActionEqSum, inclRightMatrix]

omit [Fintype ι] [Fintype κ] in
theorem elimEqX {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

theorem matrixEqEvalDistinct (X : A.M.Sub (ι ⊕ κ)) : restrictedKernel (projLeftMatrix ι κ) X = directSumSubspace ⊥ (flat X) := aEqB fun x => by
  simp only [iffIff, submoduleSystemIffArithmeticAction, directSumSubmodulesIffInl, subIff_3, arithmeticActionEqInl, arithmeticActionCastRingHom]
  rw [and_comm]
  refine and_congr_right fun h => ?_
  rw [← h, elimEqX]

theorem evalDistinctEqBot (X : A.M.Sub κ) : rationalImage (inclRightMatrix ι κ) X = directSumSubspace ⊥ X := aEqB fun y => by
  simp only [specIffTop, directSumSubmodulesIffInl, subIff_3, arithmeticActionCastRingHom]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨e, h⟩
    exact ⟨_, h, by rw [← e, elimEqX]⟩

theorem submatrixIdentity_11 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (reindexSubspace e S).map (t.submatrix f.symm e.symm) = reindexSubspace f (S.map t) := by
  refine Subtype.ext ?_
  simp only [arithmeticActionIdentity_14, ← Submodule.map_comp]
  congr 1
  ext1 x
  simp [arithmeticActionIdentity_15, arithmeticActionIdentity_18, Function.comp_def]

theorem comapSubmoduleIdentity_37 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    reindexSubspace e S ⊓ comap (t.submatrix f.symm e.symm) ⊥ = reindexSubspace e (S ⊓ comap t ⊥) := aEqB fun x => by
  simp only [iffIff, iffSub, submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_18, Equiv.symm_symm, funext_iff, Function.comp_def,
    Pi.zero_apply]
  exact and_congr_right fun _ => f.symm.forall_congr_right (q := fun k => arithmeticAction A.M.W t (fun i => x (e i)) k = 0)

theorem subMatrixEq_3 (e : ι ≃ κ) (S : A.M.Sub ι) : FiniteMassSubmoduleSystem.rank (reindexSubspace e S) = FiniteMassSubmoduleSystem.rank S := by
  have : S ⊓ comap (reindexMatrix ℚ e) ⊥ = ⊥ := le_bot_iff.1 fun x hx => by
    have h := subIff_3.1 (submoduleSystemIffArithmeticAction.1 hx.2)
    rw [arithmeticActionIdentity_15] at h
    exact funext fun i => by simpa using congrFun h (e i)
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (reindexMatrix ℚ e) S, this, FiniteMassSubmoduleSystem.rank_bot, add_zero]

variable (d : ArakelovDegree A)

theorem degIdentity_8 (e : ι ≃ κ) (hS : A.IsStepGenerated S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [← d.reindex e S hS]
  exact congrArg _ (aEqB fun x => (h x).trans iffSub.symm)

theorem degEqZero_3 [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have hS : A.IsStepGenerated S := sIdentity_2 ⊥ S ▸ subInProof_21
  have h := d.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (submoduleSystemDirectSumSubmodules hS hS)
  rw [sIdentity_2 (reindexSubspace _ _) S, d.directSum S S hS hS] at h
  linarith

theorem subEqDeg (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.IsStepGenerated (S j)) →
    d.deg (pi S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι, (∀ j, A.IsStepGenerated (S j)) →
    d.deg (pi S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine degIdentity_8 d ((Equiv.refl ι).prodCongr e) (submoduleSystemSub_3 fun j => hS (e j)) fun x => ?_
    rw [submoduleSystemIff, submoduleSystemIff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (degEqZero_3 d _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.IsStepGenerated (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← d.directSum _ _ (hS none) (submoduleSystemSub_3 hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine degIdentity_8 d e (submoduleSystemDirectSumSubmodules (hS none) (submoduleSystemSub_3 hS')) fun x => ?_
    rw [submoduleSystemIff, directSumSubmodulesIffInl, submoduleSystemIff, Option.forall]
    rfl

theorem degIdentity_3 {U : ι → A.M.Sub Unit} (h : ∀ j, A.IsStepGenerated (U j)) : d.deg (BinaryForms.piSubspace U) = ∑ j, d.deg (U j) := by
  rw [← subEqDeg d ι U h]
  refine degIdentity_8 d (Equiv.uniqueProd ι Unit) (submoduleSystemSub_3 h) fun x => ?_
  rw [BinaryForms.iffEquivIdentity, submoduleSystemIff]
  rfl

theorem degEqZero : d.deg (⊥ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊥ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ subInProof_21) (by
    simpa [FiniteMassSubmoduleSystem.rank_bot] using d.step ⊥ A.subMembership_3)
  have e : (⊥ : A.M.Sub ι) = BinaryForms.piSubspace fun _ => ⊥ := aEqB fun x => by
    simp only [BinaryForms.iffEquivIdentity, subIff_3, funext_iff, forall_const, Pi.zero_apply]
  rw [e, degIdentity_3 d fun _ => subInProof_21, unit, Finset.sum_const_zero]

theorem degEqZero_2 : d.deg (⊤ : A.M.Sub ι) = 0 := by
  have unit : d.deg (⊤ : A.M.Sub Unit) = 0 := le_antisymm (d.nonpos _ subInProof_24) (by
    simpa [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass] using d.step ⊤ A.subMembership_2)
  have e : (⊤ : A.M.Sub ι) = BinaryForms.piSubspace fun _ => ⊤ := aEqB fun x => by
    simp only [BinaryForms.iffEquivIdentity, xMemSub, implies_true]
  rw [e, degIdentity_3 d fun _ => subInProof_24, unit, Finset.sum_const_zero]

end MatrixDegreeCalculus
end ArithmeticProofFramework
