module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.IffEquivIdentity

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
namespace FinSubfieldOverData
variable {A : ArithmeticGaussianGeometry} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def subsemiringDep (S : A.M.Sub ι) (S' : A.M.Sub κ) : Prop := ∃ e : ι ≃ κ, reindexSubspace e S = S'

theorem sIdentityEq_4 {S : A.M.Sub ι} {S' : A.M.Sub κ} (e : ι ≃ κ)
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : reindexSubspace e S = S' :=
  sIdentity_6 fun x => (iffSub e S x).trans (h x)

theorem iffIffSub_6 {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : reindexSubspace e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  rw [← h, iffSub]

theorem subsemiringDep.reflImpl (S : A.M.Sub ι) : subsemiringDep S S := ⟨.refl ι, sIdentityEq_4 _ fun _ => Iff.rfl⟩

theorem subsemiringDep.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : subsemiringDep S S') : subsemiringDep S' S := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, sIdentityEq_4 _ fun x => ?_⟩
  rw [← iffIffSub_6 h]
  simp

theorem subsemiringDep.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : subsemiringDep S S') (h' : subsemiringDep S' S'') :
    subsemiringDep S S'' := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.trans e', sIdentityEq_4 _ fun x => ?_⟩
  rw [← iffIffSub_6 h', ← iffIffSub_6 h]
  rfl

theorem subsemiringDep.subInProof_5 {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : subsemiringDep S S') (h' : subsemiringDep T T') :
    subsemiringDep (directSumSubspace S T) (directSumSubspace S' T') := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.sumCongr e', sIdentityEq_4 _ fun x => ?_⟩
  rw [inlIff, inlIff, ← iffIffSub_6 h', ← iffIffSub_6 h]
  rfl

theorem subsemiringDep.existsMatrixDiagonal {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : subsemiringDep S S') (n : ℕ) : subsemiringDep (existsMatrixDiagonal n S) (existsMatrixDiagonal n S') := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.prodCongr (.refl _), sIdentityEq_4 _ fun x => ?_⟩
  rw [submoduleSystemIff, submoduleSystemIff]
  refine forall_congr' fun j => ?_
  rw [← iffIffSub_6 h]
  rfl

theorem subsemiringDep_14 (S : A.M.Sub ι) (T : A.M.Sub κ) : subsemiringDep (directSumSubspace S T) (directSumSubspace T S) :=
  ⟨Equiv.sumComm ι κ, sIdentityEq_4 _ fun x => by rw [inlIff, inlIff, and_comm]; rfl⟩

theorem subsemiringDep_13 (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    subsemiringDep (directSumSubspace (directSumSubspace S T) V) (directSumSubspace S (directSumSubspace T V)) :=
  ⟨Equiv.sumAssoc ι κ μ, sIdentityEq_4 _ fun x => by simp only [inlIff, and_assoc]; rfl⟩

theorem subsemiringDep_15 [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : subsemiringDep (directSumSubspace S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, sIdentityEq_4 _ fun x => ?_⟩
  rw [inlIff, Subsingleton.elim (fun k => x (Equiv.sumEmpty ι κ (.inr k))) 0]
  exact and_iff_left T.1.zero_mem

theorem subsemiringDep_19 (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    subsemiringDep (existsMatrixDiagonal n (directSumSubspace S T)) (directSumSubspace (existsMatrixDiagonal n S) (existsMatrixDiagonal n T)) :=
  ⟨Equiv.sumProdDistrib ι κ _, sIdentityEq_4 _ fun x => by simp only [inlIff, submoduleSystemIff, forall_and]; rfl⟩

theorem sIdentityForallCommGt (n : ℕ) (U : ι → A.M.Sub Unit) :
    existsMatrixDiagonal n (BinaryForms.piSubspace U) = BinaryForms.piSubspace fun p : ι × Fin n => U p.1 :=
  sIdentity_6 fun x => by
    simp only [submoduleSystemIff, iffEquivIdentity, Prod.forall]
    exact forall_comm

theorem subsemiringDep_17 (m n : ℕ) (S : A.M.Sub ι) : subsemiringDep (existsMatrixDiagonal m (existsMatrixDiagonal n S)) (existsMatrixDiagonal (n * m) S) := by
  refine ⟨(Equiv.prodAssoc _ _ _).trans ((Equiv.refl ι).prodCongr finProdFinEquiv), sIdentityEq_4 _ fun x => ?_⟩
  simp only [submoduleSystemIff]
  rw [forall_comm, ← finProdFinEquiv.forall_congr_right, Prod.forall]
  rfl

def toFunElim_2 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem submoduleSystemIdentity_27 {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    reindexSubspace (toFunElim_2 ι n) (directSumSubspace (S 0) (SubmoduleSystem.Sub.pi fun j : Fin n => S j.succ)) = SubmoduleSystem.Sub.pi S :=
  sIdentityEq_4 _ fun x => by
    rw [inlIff, submoduleSystemIff, submoduleSystemIff, Fin.forall_fin_succ]
    rfl

theorem subsemiringDep_18 (n : ℕ) (S : A.M.Sub ι) : subsemiringDep (directSumSubspace S (existsMatrixDiagonal n S)) (existsMatrixDiagonal (n + 1) S) :=
  ⟨toFunElim_2 ι n, submoduleSystemIdentity_27 fun _ => S⟩

theorem submoduleSystemIdentity_12 {t : Matrix κ ι ℚ} (ht : Function.Injective (arithmeticAction A.M.W t)) (S : A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.map t S : A.M.Sub κ) = FiniteMassSubmoduleSystem.rank S := by
  have hk : S ⊓ SubmoduleSystem.Sub.comap t ⊥ = ⊥ := sIdentity_6 fun x => by
    rw [iffIff, submoduleSystemIffArithmeticAction, subIff_3, subIff_3, map_eq_zero_iff _ ht]
    exact and_iff_right_of_imp fun h => h ▸ S.1.zero_mem
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t S, hk, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem subsemiringDep.relIdentity_11 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : subsemiringDep S S') : FiniteMassSubmoduleSystem.rank S = FiniteMassSubmoduleSystem.rank S' := by
  obtain ⟨e, rfl⟩ := h
  refine (submoduleSystemIdentity_12 (fun x y h => ?_) S).symm
  rw [arithmeticActionIdentity_15, arithmeticActionIdentity_15] at h
  ext i
  simpa using congrFun h (e i)

theorem valueEqZero_666 [IsEmpty ι] (S : A.M.Sub ι) : FiniteMassSubmoduleSystem.rank S = 0 := by
  have : S = ⊥ := sIdentity_6 fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  rw [this, FiniteMassSubmoduleSystem.rank_bot]

theorem submoduleSystemEqSum_5 {n : ℕ} (S : Fin n → A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × Fin n)) = ∑ j, FiniteMassSubmoduleSystem.rank (S j) := by
  induction n with
  | zero => simp [valueEqZero_666]
  | succ n ih => rw [← subsemiringDep.relIdentity_11 ⟨_, submoduleSystemIdentity_27 S⟩, FiniteMassSubmoduleSystem.rank_directSum, ih, Fin.sum_univ_succ]

theorem mulIdentity_209 (n : ℕ) (S : A.M.Sub ι) : FiniteMassSubmoduleSystem.rank (existsMatrixDiagonal n S) = n * FiniteMassSubmoduleSystem.rank S := by
  simp [submoduleSystemEqSum_5]

theorem sumIdentity_7 (U : ι → A.M.Sub Unit) : FiniteMassSubmoduleSystem.rank (BinaryForms.piSubspace U) = ∑ j, FiniteMassSubmoduleSystem.rank (U j) := by
  let e := (Fintype.equivFin ι).symm
  have : subsemiringDep (SubmoduleSystem.Sub.pi (fun j => U (e j)) : A.M.Sub (Unit × Fin _)) (BinaryForms.piSubspace U) :=
    ⟨(Equiv.uniqueProd _ _).trans e, sIdentityEq_4 _ fun x => by
      rw [submoduleSystemIff, iffEquivIdentity, ← e.forall_congr_right]
      rfl⟩
  rw [← this.relIdentity_11, submoduleSystemEqSum_5, e.sum_comp fun j => FiniteMassSubmoduleSystem.rank (U j)]

theorem flatIdentity_3 (S : A.M.Sub (ι ⊕ κ)) : FiniteMassSubmoduleSystem.rank (flat S) + FiniteMassSubmoduleSystem.rank (firstProjection S) = FiniteMassSubmoduleSystem.rank S := by
  have hk : S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ (projLeftMatrix ι κ)) ⊥ = rationalImage (inclRightMatrix ι κ) (flat S) := sIdentity_6 fun x => by
    rw [iffIff, submoduleSystemIffArithmeticAction, subIff_3, specIffTop, arithmeticActionEqInl]
    constructor
    · rintro ⟨hx, h0⟩
      have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        ext (i | k)
        · exact (congrFun h0 i).symm
        · rfl
      exact ⟨fun k => x (.inr k), by rwa [flatIffElim, e], by rwa [arithmeticActionCastRingHom]⟩
    · rintro ⟨y, hy, rfl⟩
      rw [arithmeticActionCastRingHom]
      exact ⟨(flatIffElim S y).1 hy, rfl⟩
  have hi : Function.Injective (arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ))) := fun x y h => by
    rw [arithmeticActionCastRingHom, arithmeticActionCastRingHom] at h
    ext k
    exact congrFun h (.inr k)
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ (projLeftMatrix ι κ)) S, hk, submoduleSystemIdentity_12 hi, add_comm]

omit [Fintype κ] in
theorem arithmeticActionIdentity (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    arithmeticAction A.M.W (s * t) x = arithmeticAction A.M.W s (arithmeticAction A.M.W t x) := by
  ext k
  simp only [arithmeticActionEqSum, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem injectiveArithmeticAction_2 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (arithmeticAction A.M.W (intMatrixCast ℚ g)) := by
  classical
  have hq : Function.Injective (intMatrixCast ℚ g).mulVec := by
    rw [Matrix.mulVec_injective_iff] at hg ⊢
    have e : (intMatrixCast ℚ g).col = fun i => algebraMap ℤ ℚ ∘ g.col i := by
      ext i k
      simp
    rw [e]
    exact linearIndependent_algebraMap_comp_iff.2 hg
  obtain ⟨s, hs⟩ := (Matrix.toLin' (intMatrixCast ℚ g)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hq)
  have h1 : LinearMap.toMatrix' s * intMatrixCast ℚ g = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hs, Matrix.toLin'_one]
  have h2 (x : ι → A.M.W) : arithmeticAction A.M.W (LinearMap.toMatrix' s) (arithmeticAction A.M.W (intMatrixCast ℚ g) x) = x := by
    rw [← arithmeticActionIdentity, h1]
    ext i
    simp [arithmeticActionEqSum, Matrix.one_apply]
  exact Function.LeftInverse.injective h2

theorem evalDistinctIdentity_2 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (rationalImage g S) = FiniteMassSubmoduleSystem.rank S := submoduleSystemIdentity_12 (injectiveArithmeticAction_2 hg) S

theorem binEntropyNonneg (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (FiniteMassSubmoduleSystem.rank U) :=
  Real.binEntropy_nonneg ENNReal.toReal_nonneg ((FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top).trans A.mass.le)

end FinSubfieldOverData
end ArithmeticGaussianGeometry
end ArithmeticProofFramework
