module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.CountEqProd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubEqTop

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace DetFinTwoValSuccTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem ComapEqTruncTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem addIdentity_326 (p q : K[X]) (e e' : ℕ) : polyMulMatrix (p + q) e e' = polyMulMatrix p e e' + polyMulMatrix q e e' := by
  ext i j
  simp [polyMulMatrix, add_mul]

theorem mulIdentity_392 (c : K) (p : K[X]) (e e' : ℕ) : polyMulMatrix (C c * p) e e' = c • polyMulMatrix p e e' := by
  ext i j
  simp [polyMulMatrix, mul_assoc]

theorem powIdentity_389 (p : K × K) {d j : ℕ} (h : j ≤ d) : ValInjValAddNatTheory.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [ValInjValAddNatTheory.rangeIdentity_11, Finset.sum_eq_single ⟨j, by omega⟩ (fun i _ hi => ?_) (by simp)]
  · simp
  · rw [coeff_X_pow, ite_eq_right fun h' => hi (Fin.ext h'), mul_zero]

theorem mulEqEval_2 (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    monomialRow p e' * polyMulMatrix q e e' = ValInjValAddNatTheory.val p m q • monomialRow p e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  obtain rfl : e' = m + d + 1 := by omega
  have hj : (j : ℕ) ≤ d := Nat.lt_succ_iff.1 j.2
  have h := ValInjValAddNatTheory.algebraMapInProof_2 p hq ((natDegree_X_pow_le (j : ℕ)).trans hj)
  rw [ValInjValAddNatTheory.rangeIdentity_11, powIdentity_389 p hj] at h
  exact h

theorem powNeZero_6 {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, ValInjValAddNatTheory.val p m (X ^ j) ≠ 0 := by
  by_cases h : p.1 = 0
  · refine ⟨0, m.zero_le, ?_⟩
    rw [powIdentity_389 p m.zero_le, pow_zero, one_mul]
    exact pow_ne_zero _ fun h₂ => hp (Prod.ext h h₂)
  · exact ⟨m, le_rfl, by simp [powIdentity_389 p le_rfl, h]⟩

theorem isHomogeneousEqAdd {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = rowPolynomial g 0 * u + C c * rowPolynomial g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := ValInjValAddNatTheory.xEqMatrix hg (ValInjValAddNatTheory.prodGt (n + 2) p)
  rw [ValInjValAddNatTheory.matrixEqProdGt_2] at hy
  have deg : p.degree < (n + 2 : ℕ) := degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))
  refine ⟨_, y 0, natDegree_le_iff_degree_le.2
    (Order.le_of_lt_succ (ValInjValAddNatTheory.matrixMatrixLtE_2 g fun j : Fin (n + 1) => y j.succ)), ?_⟩
  rw [ValInjValAddNatTheory.fIdentity_4 deg (ValInjValAddNatTheory.matrixMatrixLtE_2 g y) hy, Fin.sum_univ_succ, add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, show n + 2 - 1 - (j + 1) = n + 1 - 1 - j by omega]
    ring
  · simp

theorem comapSubmoduleEqSub_4 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q m : ℕ) :
    comap (matrixInProof_66 g q (m + q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (polyMulMatrix (rowPolynomial g 0 ^ q) m (m + q)) := by
  refine comapSubmoduleEqTop_2 ?_ fun x hx => ?_
  · ext i j
    exact congrFun (ValInjValAddNatTheory.matrixEqZero_62 hg q (ValInjValAddNatTheory.degreeLtE_3 j)) i
  · obtain ⟨f, hf, rfl⟩ := ValInjValAddNatTheory.degreeEqProdGt x
    obtain ⟨u, hu, rfl⟩ := ValInjValAddNatTheory.analyticAtNeAnalyticOrderNatAt hg hf hx
    exact ⟨_, ValInjValAddNatTheory.matrixEqProdGt _ hu _⟩

section CMFieldPropertiesImpl
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem submoduleSystemSub (h : ∀ j, SubmoduleSystem.GeneratedBy 𝒰 ι (A j)) : SubmoduleSystem.GeneratedBy 𝒰 ι (⨅ j, A j : M.Sub ι) :=
  Finset.inf_univ_eq_iInf A ▸ SubmoduleSystem.GeneratedBy.infGtPow _ fun j _ => h j

theorem submoduleSystemSub_12 (h : ∀ j, SubmoduleSystem.GeneratedBy 𝒰 ι (A j)) : SubmoduleSystem.GeneratedBy 𝒰 ι (⨆ j, A j : M.Sub ι) :=
  Finset.sup_univ_eq_iSup A ▸ SubmoduleSystem.GeneratedBy.subringMemSup _ fun j _ => h j
end CMFieldPropertiesImpl

variable {e e' e'' : ℕ}

def isUnitGtElim (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (polyMulMatrix (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem atomBound (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (polyMulMatrix (X ^ i) e e') ≤ B) : isUnitGtElim A e' ≤ B :=
  iSup_le fun i => h i (by have := i.2; omega)

theorem sumRangeLe {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (polyMulMatrix p e e') ≤ isUnitGtElim A e' := by
  have sum : polyMulMatrix p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • polyMulMatrix (X ^ i) e e' := by
    ext i j
    conv_lhs => rw [polyMulMatrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, polyMulMatrix, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [sum]
  refine sumLeB_2 _ _ fun i hi => (matrixLeS _ _ _).trans ?_
  exact le_iSup_of_le (α := M.Sub _) ⟨i, by have := Finset.mem_range.1 hi; omega⟩ le_rfl

theorem aIdentity_22 (A : M.Sub (Fin e)) : isUnitGtElim A e = A := by
  refine le_antisymm (atomBound le_rfl fun i hi => ?_) ?_
  · rw [show i = 0 by omega, pow_zero, oneIdentity_11, SubmoduleSystem.Sub.matrixEqS]
  · simpa [oneIdentity_11] using sumRangeLe (A := A) (p := 1) (e' := e) (by simp)

theorem subEqBot_17 (e e' : ℕ) : isUnitGtElim (⊥ : M.Sub (Fin e)) e' = ⊥ := by simp [isUnitGtElim]

theorem iSupMonoLe {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : isUnitGtElim A e' ≤ isUnitGtElim B e' :=
  iSup_mono fun _ => monoIdentity _ h

theorem atomBoundNatDegreeXPowLe {a : GradedFamily M} (ha : a.FamIsSaturatedCondition) (he : e ≤ e') : isUnitGtElim (a e) e' ≤ a e' :=
  atomBound he fun i hi => eqZeroOrPosSubsingletonLe ha fun j hj => by rw [natDegree_X_pow]; omega

theorem eBound_3 (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (isUnitGtElim A e').map (polyMulMatrix q e' e'') ≤ isUnitGtElim A e'' := by
  refine comapSubmoduleIff.2 (atomBound he fun i hi => comapSubmoduleIff.1 ?_)
  rw [hIdentity, eIdentity_2 q (by simpa using hi)]
  exact sumRangeLe (by have := natDegreeBound_11 q i; omega)

theorem eBound_4 (he : e ≤ e') (heImpl : e' ≤ e'') : isUnitGtElim A e'' ≤ isUnitGtElim (isUnitGtElim A e') e'' := by
  refine atomBound (he.trans heImpl) fun i hi => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, i = b + a ∧ a + e ≤ e' ∧ b + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  rw [pow_add, ← eIdentity_2 _ (e' := e') (by simpa using ha), ← hIdentity]
  exact (monoIdentity _ (sumRangeLe (by simpa using ha))).trans (sumRangeLe (by simpa using hb))

theorem existsEqAddOfLeLeAntisymmEq {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (isUnitGtElim A e').map (monomialRow p e') = A.map (monomialRow p e) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
  apply le_antisymm
  · refine comapSubmoduleIff.2 (atomBound he fun i hi => comapSubmoduleIff.1 ?_)
    rw [hIdentity, mulEqEval_2 p (m := m) (by rw [natDegree_X_pow]; omega) rfl]
    exact matrixLeS _ _ _
  · obtain ⟨j, hj, val⟩ := powNeZero_6 hp m
    rw [← smulMemMapSmulEq val.isUnit, ← mulEqEval_2 p (by simpa using hj) rfl, ← hIdentity]
    exact monoIdentity _ (sumRangeLe (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem addLePow_97 (j : ℕ) : isUnitGtElim A (e + j + 1) ≤
    (isUnitGtElim A (e + j)).map (linearMulMatrix (g 0 0) (g 0 1) (e + j)) ⊔ A.map (polyMulMatrix (rowPolynomial g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine atomBound (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, eq⟩ := isHomogeneousEqAdd hg (p := X ^ i) (n := j) (by rw [natDegree_X_pow]; omega)
  rw [eq, addIdentity_326, mulIdentity_392]
  refine (addBound_21 _ _ _).trans (sup_le_sup ?_ (matrixLeS _ _ _))
  rw [← eIdentity_2 _ (e' := e + j) (by omega), ← hIdentity, matrixIdentity_30]
  exact monoIdentity _ (sumRangeLe (by omega))

theorem comapSubmoduleLeSub (n : ℕ) :
    comap (polyMulMatrix (rowPolynomial g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (linearMulMatrix (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (linearMulMatrix (g 0 0) (g 0 1) e) := by
  have hp : onePointMatrix g ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₁, neg_eq_zero.1 h₀])
  have ker : ∀ d, (⊤ : M.Sub _).map (linearMulMatrix (g 0 0) (g 0 1) d) = comap (monomialRow (onePointMatrix g) (d + 1)) ⊥ := fun d => by
    rw [submoduleSystemSub_2 hp, onePointMatrix, neg_neg]
  have val : ValInjValAddNatTheory.val (onePointMatrix g) n (rowPolynomial g 1 ^ n) ≠ 0 := by
    rw [ValInjValAddNatTheory.matrixMatrixEqPow]
    refine pow_ne_zero _ fun h => hg ?_
    rw [Matrix.det_fin_two]
    simp only [onePointMatrix] at h
    linear_combination h
  rw [ker, ker, comapEqV, mulEqEval_2 _ (ValInjValAddNatTheory.natDegreeLeN g 1 n) (by omega),
    comapSubmoduleIdentity_6 val.isUnit]

theorem addBound_175 {a : GradedFamily M} (ha : a.FamIsSaturatedCondition) (sat : FamDegNatDegreeTruncData a (rowPolynomial g 1) 1) (e j : ℕ) :
    isUnitGtElim (a e) (e + j + 1) ⊓ (a (e + j)).map (linearMulMatrix (g 0 0) (g 0 1) (e + j)) ≤
      (isUnitGtElim (a e) (e + j)).map (linearMulMatrix (g 0 0) (g 0 1) (e + j)) := by
  have hl : (g 0 0, g 0 1) ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁])
  have low := monoIdentity (linearMulMatrix (g 0 0) (g 0 1) (e + j)) (atomBoundNatDegreeXPowLe ha (Nat.le_add_right e j))
  refine (inf_le_inf_right _ (addLePow_97 hg j)).trans ((sup_inf_assoc_of_le _ low).trans_le (sup_le le_rfl ?_))
  rcases e with _ | d
  · rw [sIdentity_2 (a 0) ⊥, SubmoduleSystem.Sub.subEqBot_2, bot_inf_eq]
    exact bot_le
  rintro _ ⟨⟨f, hf, rfl⟩, f₁, hf₁, e₁⟩
  have deg := ValInjValAddNatTheory.natDegreeLeN g 1
  have eReal_5 := ValInjValAddNatTheory.natDegreeLeOne_2 g 0
  have logInProof_16 := ValInjValAddNatTheory.natDegreeLeOne_2 g 1
  obtain ⟨f₂, -, rfl⟩ : f ∈ ((⊤ : M.Sub _).map (linearMulMatrix (g 0 0) (g 0 1) d)).1 := by
    have := comapSubmoduleLeSub (M := M) hg (e := d) (j + 1)
    rw [show d + (j + 1) = d + 1 + j by omega] at this
    exact this (submoduleSystemIffArithmeticAction.2 ⟨f₁, xMemSub _, e₁⟩)
  have comm : polyMulMatrix (rowPolynomial g 1 ^ (j + 1)) (d + 1) (d + 1 + j + 1) * linearMulMatrix (g 0 0) (g 0 1) d =
      linearMulMatrix (g 0 0) (g 0 1) (d + 1 + j) * polyMulMatrix (rowPolynomial g 1 ^ (j + 1)) d (d + 1 + j) := by
    rw [matrixIdentity_30, matrixIdentity_30, eIdentity_2 _ (by have := natDegreeLeOne (g 0 0) (g 0 1); omega),
      eIdentity_2 _ (by have := deg (j + 1); omega), mul_comm]
  rw [arithmeticActionIdentity_4, comm, ← arithmeticActionIdentity_4] at e₁ ⊢
  have e₂ : f₁ = arithmeticAction M.W (polyMulMatrix (rowPolynomial g 1 ^ (j + 1)) d (d + 1 + j)) f₂ :=
    sub_eq_zero.1 (subIff_3.1 ((ValCastSuccValSuccTheory.comapSubmoduleEqBot_3 hl _).le (submoduleSystemIffArithmeticAction.2 (subIff_3.2 (by rw [map_sub, e₁, sub_self])))))
  have hf₂ : f₂ ∈ (a d).1 := ((sat.pow (j + 1)).comap_eq d _ (by omega)).le (submoduleSystemIffArithmeticAction.2 (e₂ ▸ hf₁))
  refine ⟨_, ?_, rfl⟩
  rw [pow_succ, ← eIdentity_2 _ (e' := d + 1) (by omega), ← arithmeticActionIdentity_4]
  exact sumRangeLe (by have := deg j; omega) ⟨_, (sat.comap_eq d _ rfl).ge hf₂, rfl⟩
end Pair

end DetFinTwoValSuccTheory
end BinaryForms
end ArithmeticProofFramework
