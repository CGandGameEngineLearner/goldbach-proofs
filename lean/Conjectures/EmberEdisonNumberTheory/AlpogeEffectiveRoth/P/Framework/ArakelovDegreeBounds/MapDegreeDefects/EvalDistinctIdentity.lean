module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddNeTopNeTopOfLeNeTop

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.WordSumSumSumCommTheory
open ArithmeticGaussianGeometry

variable {A : ArithmeticGaussianGeometry} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

section Action
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

omit [Fintype κ] in
theorem arithmeticActionEqSum (t : Matrix κ ι R) (x : ι → W) (k : κ) : arithmeticAction W t x k = ∑ i, t k i • x i := rfl

omit [Fintype μ] in
theorem arithmeticActionIdentity (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) := by
  ext m
  simp only [arithmeticActionEqSum, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

omit [Fintype κ] in
theorem arithmeticActionIdentity_15 (e : ι ≃ κ) (x : ι → W) : arithmeticAction W (reindexMatrix R e) x = x ∘ e.symm := by
  ext k
  rw [arithmeticActionEqSum, Finset.sum_eq_single (e.symm k)]
  · simp [reindexMatrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, e.symm_apply_apply])
    simp [reindexMatrix, this]
  · simp

omit [Fintype κ] [Fintype κ'] in
theorem arithmeticActionEqElim_2 (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    arithmeticAction W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (arithmeticAction W t (x ∘ .inl)) (arithmeticAction W t' (x ∘ .inr)) := by
  ext (k | k) <;> simp [arithmeticActionEqSum]

theorem arithmeticActionEqInl (x : ι ⊕ κ → W) : arithmeticAction W (intMatrixCast R (projLeftMatrix ι κ)) x = x ∘ .inl := by
  ext i
  rw [arithmeticActionEqSum, Finset.sum_eq_single (.inl i)]
  · simp [projLeftMatrix]
  · intro j _ hj
    simp [projLeftMatrix, hj]
  · simp

omit [Fintype ι] in
theorem arithmeticActionCastRingHom (x : κ → W) : arithmeticAction W (intMatrixCast R (inclRightMatrix ι κ)) x = Sum.elim (fun _ => 0) x := by
  ext (i | k)
  · simp [arithmeticActionEqSum, inclRightMatrix]
  · rw [arithmeticActionEqSum, Finset.sum_eq_single k]
    · simp [inclRightMatrix]
    · intro j _ hj
      simp [inclRightMatrix, hj.symm]
    · simp
end Action

omit [Fintype ι] in
theorem sIdentity_6 {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem specIffTop {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, arithmeticAction A.M.W t x = y := Submodule.mem_map

theorem iffSub {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (reindexSubspace e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [specIffTop]
  refine ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [arithmeticActionIdentity_15]
    convert hx using 1
    ext i; simp
  · rw [arithmeticActionIdentity_15]
    ext k; simp

theorem inlIff {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (directSumSubspace S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem flatIffElim {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [← arithmeticActionCastRingHom (R := ℚ)]; rfl

theorem castRingHomIffElim {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (firstProjection S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [specIffTop]
  refine ⟨?_, fun ⟨z, h⟩ => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ .inr, ?_⟩
    rwa [arithmeticActionEqInl, Sum.elim_comp_inl_inr]
  · rw [arithmeticActionEqInl]; rfl

omit [Fintype κ] in
theorem iffKeyInf [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : A.M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem iffEquivIdentity {U : ι → A.M.Sub Unit} {y} : y ∈ (BinaryForms.piSubspace U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  rw [BinaryForms.piSubspace, iffKeyInf]
  refine forall_congr' fun j => ?_
  have : arithmeticAction A.M.W (fun (_ : Unit) i => open Classical in if i = j then (1 : ℚ) else 0) y = fun _ => y j := by
    funext u
    refine (arithmeticActionEqSum _ y u).trans ?_
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [← this]; rfl

theorem equivEqS (S : A.M.Sub ι) : reindexSubspace (.refl ι) S = S := sIdentity_6 fun _ => iffSub

theorem sIdentityEq (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : reindexSubspace f (reindexSubspace e S) = reindexSubspace (e.trans f) S :=
  sIdentity_6 fun _ => by simp only [iffSub]; rfl

theorem sumCongrIdentity (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    reindexSubspace (e.sumCongr f) (directSumSubspace S S') = directSumSubspace (reindexSubspace e S) (reindexSubspace f S') :=
  sIdentity_6 fun _ => by simp only [iffSub, inlIff]; rfl

theorem sumCommIdentity (S : A.M.Sub ι) (S' : A.M.Sub κ) : reindexSubspace (.sumComm ι κ) (directSumSubspace S S') = directSumSubspace S' S :=
  sIdentity_6 fun _ => by simp only [iffSub, inlIff]; exact and_comm

theorem sumAssocEqS (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    reindexSubspace (.sumAssoc ι κ μ) (directSumSubspace (directSumSubspace S S') S'') = directSumSubspace S (directSumSubspace S' S'') :=
  sIdentity_6 fun _ => by simp only [iffSub, inlIff]; exact and_assoc

theorem emptySumIdentity [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : reindexSubspace (.emptySum ι κ) (directSumSubspace S S') = S' :=
  sIdentity_6 fun y => by
    simp only [iffSub, inlIff]
    refine and_iff_right_of_imp fun _ => ?_
    convert S.1.zero_mem using 1

theorem uIdentity (U : A.M.Sub Unit) : BinaryForms.piSubspace (fun _ : Unit => U) = U :=
  sIdentity_6 fun y => by rw [iffEquivIdentity]; exact ⟨fun h => h (), fun h _ => h⟩

theorem elimIdentity_5 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    BinaryForms.piSubspace (Sum.elim U U') = directSumSubspace (BinaryForms.piSubspace U) (BinaryForms.piSubspace U') :=
  sIdentity_6 fun y => by simp only [iffEquivIdentity, inlIff, Sum.forall]; rfl

theorem evalDistinctIdentity (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : rationalImage (s * t) S = rationalImage s (rationalImage t S) := by
  have h : intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t := Matrix.map_mul (f := Int.castRingHom ℚ)
  refine sIdentity_6 fun y => ?_
  simp only [specIffTop, h, arithmeticActionIdentity]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩⟩

theorem evalDistinctEqS [DecidableEq ι] (S : A.M.Sub ι) : rationalImage (1 : Matrix ι ι ℤ) S = S := by
  have h (x : ι → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (1 : Matrix ι ι ℤ)) x = x := by
    ext i; simp [arithmeticActionEqSum, Matrix.one_apply]
  exact sIdentity_6 fun y => by simp only [specIffTop, h, exists_eq_right]

theorem evalDistinctIdentity_8 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : rationalImage (q • t) S = rationalImage t S := by
  have h (x : ι → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (q • t)) x = arithmeticAction A.M.W (intMatrixCast ℚ t) ((q : ℚ) • x) := by
    ext k; simp [arithmeticActionEqSum, smul_smul, mul_comm]
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine sIdentity_6 fun y => ?_
  simp only [specIffTop, h]
  refine ⟨fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem _ hx, e⟩, fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem (q : ℚ)⁻¹ hx, ?_⟩⟩
  rwa [smul_inv_smul₀ hq']

theorem evalDistinctIdentity_7 (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    rationalImage (t.submatrix f.symm id) S = reindexSubspace f (rationalImage t S) := by
  refine sIdentity_6 fun y => ?_
  rw [iffSub, specIffTop, specIffTop]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  change arithmeticAction A.M.W (intMatrixCast ℚ t) x ∘ f.symm = y ↔ _
  rw [Equiv.comp_symm_eq]

theorem evalDistinctIdentity_5 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    rationalImage (Matrix.fromBlocks t 0 0 t') (directSumSubspace S S') = directSumSubspace (rationalImage t S) (rationalImage t' S') := by
  have h : intMatrixCast ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (intMatrixCast ℚ t) 0 0 (intMatrixCast ℚ t') := by
    simp [Matrix.fromBlocks_map]
  refine sIdentity_6 fun y => ?_
  simp only [specIffTop, inlIff, h, arithmeticActionEqElim_2]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨_, h₁, rfl⟩, _, h₂, rfl⟩
  · rintro ⟨⟨x, hx, e⟩, x', hx', e'⟩
    refine ⟨Sum.elim x x', ⟨hx, hx'⟩, ?_⟩
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, e, e', Sum.elim_comp_inl_inr]

theorem elimIdentity_30 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    firstProjection (reindexSubspace (.sumSumSumComm ι κ ι' κ') (directSumSubspace X Y)) = directSumSubspace (firstProjection X) (firstProjection Y) := by
  refine sIdentity_6 fun y => ?_
  simp only [castRingHomIffElim, iffSub, inlIff]
  have e₁ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (y ∘ .inl) (z ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (y ∘ .inr) (z ∘ .inr) := by ext (i | i) <;> rfl
  simp only [e₁, e₂]
  exact ⟨fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩, fun ⟨⟨z, h⟩, z', h'⟩ => ⟨Sum.elim z z', h, h'⟩⟩

theorem flatIdentity_7 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (reindexSubspace (.sumSumSumComm ι κ ι' κ') (directSumSubspace X Y)) = directSumSubspace (flat X) (flat Y) := by
  refine sIdentity_6 fun y => ?_
  simp only [flatIffElim, iffSub, inlIff]
  have e₁ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (fun _ => 0) (y ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (fun _ => 0) (y ∘ .inr) := by ext (i | i) <;> rfl
  rw [e₁, e₂]

theorem comapSubmoduleIdentity_81 (S : A.M.Sub ι) (S' : A.M.Sub κ) : directSumSubspace S S' =
    S.comap (intMatrixCast ℚ (projLeftMatrix ι κ)) ⊓ S'.comap (intMatrixCast ℚ (projLeftMatrix κ ι) * reindexMatrix ℚ (.sumComm ι κ)) := by
  refine sIdentity_6 fun y => ?_
  change _ ↔ arithmeticAction A.M.W _ y ∈ S.1 ∧ arithmeticAction A.M.W _ y ∈ S'.1
  rw [arithmeticActionIdentity, arithmeticActionIdentity_15, arithmeticActionEqInl, arithmeticActionEqInl]
  rfl

theorem appIdentity_23 (φ : A.M.toSubmoduleSystem.Hom A.M.toSubmoduleSystem) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (directSumSubspace S S') = directSumSubspace (φ.app ι S) (φ.app κ S') := by
  rw [comapSubmoduleIdentity_81, comapSubmoduleIdentity_81, map_inf, φ.app_comap, φ.app_comap]

theorem valueNonneg_29 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.IsStepGenerated S) : 0 ≤ A.globalImageDefect t S := by
  rw [primesENNRealIdentity (summableFinrankNe t h)]; exact ENNReal.toReal_nonneg

theorem actIdentity_3 (g : renamingGroup MixedAlphabetIndex) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.globalImageDefect t ((A.act.hom g).app ι S) = A.globalImageDefect t S := by
  simp only [globalImageDefect, toRealIdentity, actIdentity_5]

theorem submatrixIdentity_10 (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalImageDefect (t.submatrix f.symm e.symm) (reindexSubspace e S) = A.globalImageDefect t S := by
  simp only [globalImageDefect, toRealIdentity, submatrixIdentity_4]

theorem matrixEqAdd_11 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.IsStepGenerated S)
    (h' : A.IsStepGenerated S') : A.globalImageDefect (Matrix.fromBlocks t 0 0 t') (directSumSubspace S S') = A.globalImageDefect t S + A.globalImageDefect t' S' := by
  rw [primesENNRealIdentity (summableFinrankNe _ (submoduleSystemDirectSumSubmodules h h')), primesENNRealIdentity (summableFinrankNe _ h), primesENNRealIdentity (summableFinrankNe _ h'),
    ← ENNReal.toReal_add (summableFinrankNe _ h) (summableFinrankNe _ h')]
  simp only [globalImageDefectENNReal, localImageDefectENNReal_blockDiagonal, mul_add, ENNReal.tsum_add]

theorem mulLeEvalDistinct_2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.IsStepGenerated S) :
    A.globalImageDefect (s * t) S ≤ A.globalImageDefect s (rationalImage t S) + A.globalImageDefect t S := by
  have h' : A.IsStepGenerated (rationalImage t S) := subInProof_16 _ h
  rw [primesENNRealIdentity (summableFinrankNe _ h), primesENNRealIdentity (summableFinrankNe _ h), primesENNRealIdentity (summableFinrankNe _ h'),
    ← ENNReal.toReal_add (summableFinrankNe _ h') (summableFinrankNe _ h)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨summableFinrankNe _ h', summableFinrankNe _ h⟩) ?_
  simp only [globalImageDefectENNReal, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact localImageDefectENNReal_mul_le ℓ s t S

theorem evalDistinctIdentity_2 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (rationalImage t S) = FiniteMassSubmoduleSystem.rank S := by
  classical
  have le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
      FiniteMassSubmoduleSystem.rank (rationalImage t S) ≤ FiniteMassSubmoduleSystem.rank S := by
    rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hdetImpl : (t.conjTranspose * t).det ≠ 0 := fun h => by
    obtain ⟨v, hvImpl, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    rw [Matrix.conjTranspose_mul_self_mulVec_eq_zero] at h0
    exact hvImpl (ht (h0.trans (Matrix.mulVec_zero t).symm))
  have hS : rationalImage ((t.conjTranspose * t).adjugate * t.conjTranspose) (rationalImage t S) = S := by
    rw [← evalDistinctIdentity, Matrix.mul_assoc, Matrix.adjugate_mul, evalDistinctIdentity_8 hdetImpl, evalDistinctEqS]
  have h := le ((t.conjTranspose * t).adjugate * t.conjTranspose) (rationalImage t S)
  rw [hS] at h
  exact (le t S).antisymm h

theorem evalDistinctIdentity_3 {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.IsStepGenerated S) : A.globalImageDefect ((q : ℤ) • t) S = A.globalImageDefect t S + FiniteMassSubmoduleSystem.rank S * Real.log q := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have h0 : 0 ≤ FiniteMassSubmoduleSystem.rank S * Real.log q :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by exact_mod_cast hq))
  rw [primesENNRealIdentity (summableFinrankNe _ h), primesENNRealIdentity (summableFinrankNe _ h), primesENNRealIdentity_2 hq', evalDistinctIdentity_2 ht,
    ENNReal.toReal_add (summableFinrankNe _ h) ENNReal.ofReal_ne_top, Int.cast_natCast, Nat.abs_cast,
    ENNReal.toReal_ofReal h0]

end ArithmeticProofFramework.WordSumSumSumCommTheory
