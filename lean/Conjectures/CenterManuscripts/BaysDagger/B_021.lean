import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_017
import Conjectures.CenterManuscripts.BaysDagger.B_017
import Conjectures.CenterManuscripts.BaysDagger.B_015
import Conjectures.CenterManuscripts.BaysDagger.B_017
import Conjectures.CenterManuscripts.BaysDagger.B_017
import Conjectures.CenterManuscripts.BaysDagger.B_018
import Conjectures.CenterManuscripts.BaysDagger.B_018
import Conjectures.CenterManuscripts.BaysDagger.B_018

section BaysSec_180




 










































 

 public section

open Height AdmissibleAbsValues

open scoped ENNReal

namespace Polynomial

variable {K : Type*} [Field K] [NumberField K]


 
theorem mulHeight₁_pow_le_mulHeight_X_sub_C_pow (a : K) (k : ℕ) :
    mulHeight₁ a ^ k ≤ ((X - C a) ^ k).mulHeight := by
  have hmonic : (((X : K[X]) - C a) ^ k).Monic := (monic_X_sub_C a).pow k
  have hc0 : (((X : K[X]) - C a) ^ k).coeff 0 = (-a) ^ k := by
    rw [coeff_zero_eq_eval_zero]
    simp
  have hck : (((X : K[X]) - C a) ^ k).coeff (((X : K[X]) - C a) ^ k).natDegree = 1 :=
    hmonic.coeff_natDegree
  have hcomp : ![(-a) ^ k, (1 : K)]
      = (fun i : Fin ((((X : K[X]) - C a) ^ k).natDegree + 1) ↦
          (((X : K[X]) - C a) ^ k).coeff (i : ℕ))
        ∘ ![0, Fin.last _] := by
    funext i
    fin_cases i
    · simpa using hc0.symm
    · simpa using hck.symm
  have hle : Height.mulHeight ![(-a) ^ k, (1 : K)] ≤ ((X - C a) ^ k).mulHeight := by
    rw [mulHeight_eq_mulHeight_coeff, hcomp]
    exact Height.mulHeight_comp_le _ _
  refine le_of_eq_of_le ?_ hle
  rw [← mulHeight₁_eq_mulHeight, mulHeight₁_pow, mulHeight₁_neg]

 
theorem rootMultiplicity_mul_logHeight₁_le {q : K[X]} (hq : q ≠ 0) (a : K) :
    (q.rootMultiplicity a : ℝ) * logHeight₁ a
      ≤ q.logHeight + (q.natDegree : ℝ) * totalWeight K * Real.log 2 := by
  obtain ⟨R, hR⟩ := pow_rootMultiplicity_dvd q a
  have hp0 : (((X : K[X]) - C a) ^ q.rootMultiplicity a) ≠ 0 :=
    pow_ne_zero _ (X_sub_C_ne_zero a)
  have hR0 : R ≠ 0 := fun h ↦ hq (by rw [hR, h, mul_zero])
  have hdegsum : (((X : K[X]) - C a) ^ q.rootMultiplicity a).natDegree + R.natDegree
      = q.natDegree := by
    conv_rhs => rw [hR]
    rw [natDegree_mul hp0 hR0]
  have hgel := mulHeight_mul_mulHeight_le hp0 hR0
  rw [hdegsum, ← hR] at hgel
  have hstep : mulHeight₁ a ^ q.rootMultiplicity a
      ≤ 2 ^ (q.natDegree * totalWeight K) * q.mulHeight := by
    refine le_trans (mulHeight₁_pow_le_mulHeight_X_sub_C_pow a _) (le_trans ?_ hgel)
    exact le_mul_of_one_le_right (mulHeight_pos _).le R.one_le_mulHeight
  have hlog := Real.log_le_log (by positivity) hstep
  rw [Real.log_pow, ← logHeight₁_eq_log_mulHeight₁, ← logHeight₁_pow,
    Real.log_mul (by positivity) (mulHeight_ne_zero q), Real.log_pow,
    ← logHeight_eq_log_mulHeight] at hlog
  refine le_trans (le_of_eq ?_) (le_of_le_of_eq hlog (by push_cast; ring))
  rw [logHeight₁_pow]

end Polynomial

namespace MvPolynomial

variable {σ : Type*} [Unique σ] {K : Type*} [Field K] [NumberField K]

 
noncomputable def uniqueSingleEquiv (σ : Type*) [Unique σ] : ℕ ≃ (σ →₀ ℕ) where
  toFun n := Finsupp.single default n
  invFun ν := ν default
  left_inv n := by simp
  right_inv ν := (Finsupp.unique_single ν).symm


 
theorem mulHeight_uniqueAlgEquiv (P : MvPolynomial σ K) :
    (uniqueAlgEquiv K σ P).mulHeight = P.mulHeight := by
  rw [Polynomial.mulHeight, MvPolynomial.mulHeight, ← Finsupp.mulHeight_coe_eq,
    ← Finsupp.mulHeight_coe_eq, ← Height.mulHeight_comp_equiv (uniqueSingleEquiv σ)]
  exact congrArg Height.mulHeight (baysFunext fun n ↦ coeff_uniqueAlgEquiv (R := K) (σ := σ) P n)

omit [NumberField K] in
 
theorem natDegree_uniqueAlgEquiv_le {P : MvPolynomial σ K} {e : ℕ} (hdeg : P.degreeOf default ≤ e) :
    (uniqueAlgEquiv K σ P).natDegree ≤ e := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  rw [coeff_uniqueAlgEquiv]
  by_contra hc
  have hle := degreeOf_le_iff.mp (le_refl (P.degreeOf default)) _ (mem_support_iff.mpr hc)
  rw [Finsupp.single_eq_same] at hle
  omega

 
theorem index_le_base {P : MvPolynomial σ K} (hP : P ≠ 0) {e : ℕ} (he : 1 ≤ e)
    (hdeg : P.degreeOf default ≤ e) (ξ : σ → K) {s : ℝ} (hs : 0 < s)
    (hheight : P.logHeight + 4 * e * totalWeight K ≤ s * (e * logHeight₁ (ξ default))) :
    index (fun _ ↦ (e : ℝ)) ξ P ≤ ENNReal.ofReal s := by
  set q : Polynomial K := uniqueAlgEquiv K σ P with hqdef
  have hq0 : q ≠ 0 := fun h ↦ hP ((uniqueAlgEquiv K σ).injective (by rw [← hqdef, h, map_zero]))
  have hep : (0 : ℝ) < e := by exact_mod_cast he
  have htw : (0 : ℝ) < totalWeight K := by
    rw [NumberField.totalWeight_eq_finrank]
    exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ P.logHeight := MvPolynomial.logHeight_nonneg P
  have h4 : (0 : ℝ) < 4 * e * totalWeight K := by positivity
  have hh1 : 0 < logHeight₁ (ξ default) := by
    by_contra hle
    push Not at hle
    nlinarith [hheight, hL, h4, mul_pos hs hep, hle]
  have hbase := Polynomial.rootMultiplicity_mul_logHeight₁_le hq0 (ξ default)
  rw [Polynomial.logHeight_eq_log_mulHeight, mulHeight_uniqueAlgEquiv,
    ← MvPolynomial.logHeight_eq_log_mulHeight] at hbase
  have hdq : (q.natDegree : ℝ) ≤ e := by exact_mod_cast natDegree_uniqueAlgEquiv_le hdeg
  have hlog2 : Real.log 2 ≤ 4 := le_trans (Real.log_le_sub_one_of_pos two_pos) (by norm_num)
  have hk : (q.rootMultiplicity (ξ default) : ℝ) ≤ s * e := by
    have h1 : (q.rootMultiplicity (ξ default) : ℝ) * logHeight₁ (ξ default)
        ≤ s * (e * logHeight₁ (ξ default)) := by
      refine le_trans hbase (le_trans ?_ hheight)
      have hlog0 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hstep : (q.natDegree : ℝ) * Real.log 2 ≤ (e : ℝ) * 4 :=
        mul_le_mul hdq hlog2 hlog0 (by positivity)
      have hfin : (q.natDegree : ℝ) * totalWeight K * Real.log 2 ≤ 4 * e * totalWeight K := by
        nlinarith [hstep, htw.le]
      linarith
    nlinarith [h1, hh1]
  have hidx : index (fun _ ↦ (e : ℝ)) ξ P
      = ENNReal.ofReal (e : ℝ)⁻¹ * (q.rootMultiplicity (ξ default) : ℝ≥0∞) := by
    have hξ : ξ = fun _ ↦ ξ default := baysFunext fun j ↦ by rw [Subsingleton.elim j default]
    rw [show (fun _ : σ ↦ (e : ℝ)) = fun _ : σ ↦ (e : ℝ) * 1 by funext; ring,
      index_const_mul_weights _ hep (fun _ ↦ zero_le_one), hξ, index_of_unique _ hP]
  rw [hidx, ← ENNReal.ofReal_natCast]
  calc ENNReal.ofReal (e : ℝ)⁻¹ * ENNReal.ofReal (q.rootMultiplicity (ξ default) : ℝ)
      ≤ ENNReal.ofReal (e : ℝ)⁻¹ * ENNReal.ofReal (s * e) := by
        gcongr
    _ = ENNReal.ofReal s := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

end MvPolynomial
end
end BaysSec_180

section BaysSec_181




 








































 

 public section

noncomputable section

open Finset Finsupp Function

 

namespace Module

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]





 
theorem exists_basis_repr {n : ℕ} (c : Fin n → M) :
    ∃ (p : ℕ) (f : Fin p → M) (a : Fin n → Fin p → K),
      p ≤ n ∧ LinearIndependent K f ∧ (∀ k, c k = ∑ l, a k l • f l) ∧
      ∀ lam : Fin p → K, (∀ k, ∑ l, lam l * a k l = 0) → lam = 0 := by
  classical
  set W := Submodule.span K (Set.range c) with hW
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range c)
  set p := Module.finrank K W with hp
  set b : Module.Basis (Fin p) K W := Module.finBasis K W with hb
  set c' : Fin n → W := fun k ↦ ⟨c k, Submodule.subset_span ⟨k, rfl⟩⟩ with hc'
  have hspan : Submodule.span K (Set.range c') = ⊤ := by
    refine Submodule.map_injective_of_injective W.injective_subtype ?_
    rw [Submodule.map_span, Submodule.map_subtype_top]
    congr 1
    rw [← Set.range_comp]
    rfl
  refine ⟨p, fun l ↦ (b l : M), fun k l ↦ b.repr (c' k) l,
    le_of_le_of_eq (finrank_range_le_card c) (Fintype.card_fin n),
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W), fun k ↦ ?_, fun lam hlam ↦ ?_⟩
  · have := congrArg (W.subtype) (b.sum_repr (c' k))
    rw [map_sum] at this
    simpa using this.symm
  · set ψ : W →ₗ[K] K := (Finsupp.linearCombination K lam).comp b.repr.toLinearMap with hψ
    have hker : ∀ k, c' k ∈ LinearMap.ker ψ := by
      intro k
      simp only [LinearMap.mem_ker, hψ, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Finsupp.linearCombination_apply]
      rw [Finsupp.sum_fintype _ _ (fun i ↦ zero_smul K (lam i))]
      simp only [smul_eq_mul]
      simpa [mul_comm] using hlam k
    have htop : LinearMap.ker ψ = ⊤ :=
      top_le_iff.mp (hspan ▸ Submodule.span_le.mpr (Set.range_subset_iff.mpr hker))
    funext l
    have hbl : ψ (b l) = lam l := by
      simp [hψ, Module.Basis.repr_self, Finsupp.linearCombination_single]
    rw [← hbl]
    exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)

end Module

namespace MvPolynomial

variable {K : Type*} [Field K] {m : ℕ}

 
def lastVar (m : ℕ) : Fin 1 → Fin (m + 1) := fun _ ↦ 0

theorem lastVar_injective (m : ℕ) : Injective (lastVar m) :=
  fun a b _ ↦ Subsingleton.elim a b

@[simp]
theorem lastVar_apply (m : ℕ) (i : Fin 1) : lastVar m i = 0 := rfl

theorem range_lastVar (m : ℕ) : Set.range (lastVar m) = {0} := by
  ext j
  exact ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun h ↦ ⟨0, h ▸ rfl⟩⟩

theorem notMem_range_lastVar {j : Fin (m + 1)} (hj : j ≠ 0) : j ∉ Set.range (lastVar m) := by
  rw [range_lastVar]
  simpa using hj

theorem zero_notMem_range_succ : (0 : Fin (m + 1)) ∉ Set.range (Fin.succ : Fin m → Fin (m + 1)) :=
  fun ⟨i, hi⟩ ↦ absurd hi (Fin.succ_ne_zero i)

 

section Decomposition


 
theorem finSuccEquiv_rename_succ (q : MvPolynomial (Fin m) K) :
    finSuccEquiv K m (rename Fin.succ q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C r => rw [rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | mul_X a j ha => rw [map_mul, rename_X, map_mul, ha, finSuccEquiv_X_succ, ← map_mul]

 
theorem eq_sum_rename_succ_mul_pow (P : MvPolynomial (Fin (m + 1)) K) (N : ℕ)
    (hN : (finSuccEquiv K m P).natDegree < N + 1) :
    P = ∑ k ∈ Finset.range (N + 1),
      rename Fin.succ ((finSuccEquiv K m P).coeff k)
        * (X 0 : MvPolynomial (Fin (m + 1)) K) ^ k := by
  refine (finSuccEquiv K m).injective ?_
  rw [map_sum]
  simp only [map_mul, map_pow, finSuccEquiv_rename_succ, finSuccEquiv_X_zero]
  simp only [Polynomial.C_mul_X_pow_eq_monomial]
  exact Polynomial.as_sum_range' _ _ hN

 
theorem rename_lastVar_monomial (k : ℕ) (x : K) :
    rename (lastVar m) (monomial (Finsupp.single 0 k) x : MvPolynomial (Fin 1) K)
      = C x * (X 0 : MvPolynomial (Fin (m + 1)) K) ^ k := by
  rw [rename_monomial, Finsupp.mapDomain_single, lastVar_apply, monomial_eq,
    Finsupp.prod_single_index (by rw [pow_zero])]

 
theorem coeff_sum_monomial_single {n : ℕ} (u : Fin n → K) (k : Fin n) :
    (∑ j : Fin n, monomial (Finsupp.single (0 : Fin 1) (j : ℕ)) (u j)).coeff
        (Finsupp.single 0 (k : ℕ)) = u k := by
  classical
  rw [coeff_sum, Finset.sum_eq_single k]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro j _ hj
    refine (coeff_monomial _ _ _).trans (ite_eq_right fun h ↦ hj ?_)
    exact Fin.val_injective (Finsupp.single_injective 0 h)
  · intro h
    exact absurd (Finset.mem_univ k) h

 
theorem exists_tensor_decomposition {P : MvPolynomial (Fin (m + 1)) K} (hP : P ≠ 0) :
    ∃ (p : ℕ) (f : Fin p → MvPolynomial (Fin m) K) (g : Fin p → MvPolynomial (Fin 1) K),
      0 < p ∧ p ≤ P.degreeOf 0 + 1 ∧ LinearIndependent K f ∧ LinearIndependent K g ∧
      P = ∑ l, rename Fin.succ (f l) * rename (lastVar m) (g l) := by
  classical
  obtain ⟨p, f, a, hple, hf, hrepr, hnd⟩ := Module.exists_basis_repr (K := K)
    (fun k : Fin (P.degreeOf 0 + 1) ↦ (finSuccEquiv K m P).coeff (k : ℕ))
  set g : Fin p → MvPolynomial (Fin 1) K :=
    fun l ↦ ∑ k : Fin (P.degreeOf 0 + 1), monomial (Finsupp.single 0 (k : ℕ)) (a k l) with hg
  have hgrename : ∀ l, rename (lastVar m) (g l)
      = ∑ k : Fin (P.degreeOf 0 + 1),
        C (a k l) * (X 0 : MvPolynomial (Fin (m + 1)) K) ^ (k : ℕ) := by
    intro l
    rw [hg, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ rename_lastVar_monomial _ _
  have hdecomp : P = ∑ l, rename Fin.succ (f l) * rename (lastVar m) (g l) := by
    rw [eq_sum_rename_succ_mul_pow P (P.degreeOf 0) (by rw [natDegree_finSuccEquiv]; omega),
      ← Fin.sum_univ_eq_sum_range (fun k ↦ rename Fin.succ ((finSuccEquiv K m P).coeff k)
        * (X 0 : MvPolynomial (Fin (m + 1)) K) ^ k)]
    simp only [hgrename, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hrepr k, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, MvPolynomial.smul_eq_C_mul]
    ring
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h
      exact absurd (by simpa using hdecomp) hP
    · exact h
  refine ⟨p, f, g, hp0, hple, hf, ?_, hdecomp⟩
  refine Fintype.linearIndependent_iff.mpr fun lam hlam ↦ ?_
  have hcoeff : ∀ k : Fin (P.degreeOf 0 + 1), ∑ l, lam l * a k l = 0 := by
    intro k
    have := congrArg (fun Q : MvPolynomial (Fin 1) K ↦ Q.coeff (Finsupp.single 0 (k : ℕ))) hlam
    simp only [coeff_sum, coeff_smul, smul_eq_mul] at this
    have h2 : ∑ l, lam l * (g l).coeff (Finsupp.single 0 (k : ℕ)) = 0 := by simpa using this
    rw [← h2]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hg, coeff_sum_monomial_single]
  exact congrFun (hnd lam hcoeff)

end Decomposition

 

section Determinant

 
theorem mapDomain_succ_apply_zero (ρ : Fin m →₀ ℕ) :
    (ρ.mapDomain (Fin.succ : Fin m → Fin (m + 1))) 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ zero_notMem_range_succ

theorem mapDomain_lastVar_apply_ne (τ : Fin 1 →₀ ℕ) {j : Fin (m + 1)} (hj : j ≠ 0) :
    (τ.mapDomain (lastVar m)) j = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (notMem_range_lastVar hj)


 
theorem hasseDeriv_rename_mul_eq_zero_of_ne {ρ : Fin m →₀ ℕ} {τ : Fin 1 →₀ ℕ}
    (u : MvPolynomial (Fin m) K) (w : MvPolynomial (Fin 1) K) {x y : Fin (m + 1) →₀ ℕ}
    (hxy : x + y = ρ.mapDomain Fin.succ + τ.mapDomain (lastVar m))
    (hne : (x, y) ≠ (ρ.mapDomain Fin.succ, τ.mapDomain (lastVar m))) :
    hasseDeriv x (rename Fin.succ u) * hasseDeriv y (rename (lastVar m) w) = 0 := by
  by_cases hx0 : x 0 = 0
  swap
  · rw [hasseDeriv_rename_eq_zero hx0 zero_notMem_range_succ, zero_mul]
  by_cases hy : ∃ j, j ≠ 0 ∧ y j ≠ 0
  · obtain ⟨j, hj, hyj⟩ := hy
    rw [hasseDeriv_rename_eq_zero hyj (notMem_range_lastVar hj), mul_zero]
  · refine absurd ?_ hne
    push Not at hy
    have hyt : y = τ.mapDomain (lastVar m) := by
      refine Finsupp.ext fun j ↦ ?_
      rcases eq_or_ne j 0 with rfl | hj
      · have h0 : x 0 + y 0 = (ρ.mapDomain Fin.succ) 0 + (τ.mapDomain (lastVar m)) 0 := by
          rw [← Finsupp.add_apply, ← Finsupp.add_apply, hxy]
        rw [hx0, mapDomain_succ_apply_zero] at h0
        omega
      · rw [hy j hj, mapDomain_lastVar_apply_ne τ hj]
    exact Prod.ext (add_right_cancel (hxy.trans (by rw [hyt]))) hyt


 
theorem hasseDeriv_add_rename_mul (ρ : Fin m →₀ ℕ) (τ : Fin 1 →₀ ℕ)
    (u : MvPolynomial (Fin m) K) (w : MvPolynomial (Fin 1) K) :
    hasseDeriv (ρ.mapDomain Fin.succ + τ.mapDomain (lastVar m))
        (rename Fin.succ u * rename (lastVar m) w)
      = rename Fin.succ (hasseDeriv ρ u) * rename (lastVar m) (hasseDeriv τ w) := by
  rw [hasseDeriv_mul]
  have hmem : (ρ.mapDomain Fin.succ, τ.mapDomain (lastVar m))
      ∈ Finset.HasAntidiagonal.antidiagonal (ρ.mapDomain Fin.succ + τ.mapDomain (lastVar m)) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  refine (Finset.sum_eq_single_of_mem _ hmem ?_).trans ?_
  · rintro ⟨x, y⟩ hxy hne
    exact hasseDeriv_rename_mul_eq_zero_of_ne u w (Finset.HasAntidiagonal.mem_antidiagonal.mp hxy) hne
  · rw [hasseDeriv_rename (Fin.succ_injective m), hasseDeriv_rename (lastVar_injective m)]


 
def hasseDerivMatrix {p : ℕ} (μ : Fin p → (Fin m →₀ ℕ)) (ν : Fin p → (Fin 1 →₀ ℕ))
    (P : MvPolynomial (Fin (m + 1)) K) :
    Matrix (Fin p) (Fin p) (MvPolynomial (Fin (m + 1)) K) :=
  .of fun i j ↦ hasseDeriv ((μ i).mapDomain Fin.succ + (ν j).mapDomain (lastVar m)) P

@[simp]
theorem hasseDerivMatrix_apply {p : ℕ} (μ : Fin p → (Fin m →₀ ℕ)) (ν : Fin p → (Fin 1 →₀ ℕ))
    (P : MvPolynomial (Fin (m + 1)) K) (i j : Fin p) :
    hasseDerivMatrix μ ν P i j
      = hasseDeriv ((μ i).mapDomain Fin.succ + (ν j).mapDomain (lastVar m)) P := rfl




 
theorem det_hasseDerivMatrix {p : ℕ} {P : MvPolynomial (Fin (m + 1)) K}
    (f : Fin p → MvPolynomial (Fin m) K) (g : Fin p → MvPolynomial (Fin 1) K)
    (hP : P = ∑ l, rename Fin.succ (f l) * rename (lastVar m) (g l))
    (μ : Fin p → (Fin m →₀ ℕ)) (ν : Fin p → (Fin 1 →₀ ℕ)) :
    (hasseDerivMatrix μ ν P).det
      = rename Fin.succ (genWronskian μ f) * rename (lastVar m) (genWronskian ν g) := by
  have hmat : hasseDerivMatrix μ ν P
      = (genWronskianMatrix μ f).map (rename Fin.succ)
        * Matrix.transpose ((genWronskianMatrix ν g).map (rename (lastVar m))) := by
    ext i j
    have hij : hasseDerivMatrix μ ν P i j
        = ∑ l, rename Fin.succ (hasseDeriv (μ i) (f l))
            * rename (lastVar m) (hasseDeriv (ν j) (g l)) := by
      rw [hasseDerivMatrix_apply, hP, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ hasseDeriv_add_rename_mul _ _ _ _
    rw [hij, Matrix.mul_apply]
    rfl
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, genWronskian, genWronskian,
    AlgHom.map_det, AlgHom.map_det]
  rfl

end Determinant

end MvPolynomial

end
end
end BaysSec_181

section BaysSec_182




 





































 

 public section

namespace MvPolynomial

variable {σ : Type*} [Fintype σ] {K F : Type*} [Field K] [Field F] [Algebra K F]




 
theorem exists_apply_eval_le_of_liesOver {v : AbsoluteValue K ℝ} {W : AbsoluteValue F ℝ}
    (hW : W.LiesOver v) {d : σ → ℕ} {Q : MvPolynomial σ K} (hQ : ∀ j, Q.degreeOf j ≤ d j)
    (α : σ → F) {β : σ → K} (hβ : eval β Q ≠ 0) :
    ∃ ν : σ →₀ ℕ, (∀ j, ν j ≤ d j) ∧
      eval α (hasseDeriv ν (Q.map (algebraMap K F))) ≠ 0 ∧
      v (eval β Q) ≤ (∏ j, ((d j : ℝ) + 1)) * (⨆ μ, v (Q.coeff μ))
          * (∏ j, max (v (β j)) 1 ^ d j)
        * ((∏ j, ((d j : ℝ) + 1)) * 4 ^ (∑ j, d j) * (∏ j, max (W (α j)) 1 ^ d j) ^ 2
          * ∏ j, min 1 (W (algebraMap K F (β j) - α j)) ^ ν j) := by
  have hWv : ∀ z : K, W (algebraMap K F z) = v z := fun z ↦ by
    rw [show W (algebraMap K F z) = (W.under K) z from rfl, AbsoluteValue.LiesOver.under_eq W v]
  have hQFdeg : ∀ j, (Q.map (algebraMap K F)).degreeOf j ≤ d j := fun j ↦
    le_trans (degreeOf_map_le _ Q j) (hQ j)
  have hkey : ∀ P : MvPolynomial σ K,
      eval₂ (algebraMap K F) (fun j ↦ algebraMap K F (β j)) P = algebraMap K F (eval β P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp]
  have hevalb : eval (fun j ↦ algebraMap K F (β j)) (Q.map (algebraMap K F))
      = algebraMap K F (eval β Q) := by
    rw [eval_map]
    exact hkey Q
  have hbne : eval (fun j ↦ algebraMap K F (β j)) (Q.map (algebraMap K F)) ≠ 0 := by
    rw [hevalb]
    exact fun h ↦ hβ ((map_eq_zero_iff _ (algebraMap K F).injective).mp h)
  obtain ⟨ν, hν, hνne, hbound⟩ :=
    exists_apply_eval_le_of_sub W hQFdeg α (fun j ↦ algebraMap K F (β j)) hbne
  refine ⟨ν, hν, hνne, ?_⟩
  have hcoeff : (⨆ μ, W ((Q.map (algebraMap K F)).coeff μ)) = ⨆ μ, v (Q.coeff μ) := by
    refine iSup_congr fun μ ↦ ?_
    rw [coeff_map, hWv]
  have hb : ∀ j, max (W (algebraMap K F (β j))) 1 = max (v (β j)) 1 := fun j ↦ by rw [hWv]
  rw [hevalb, hWv] at hbound
  rw [hcoeff] at hbound
  simp only [hb] at hbound
  refine le_trans hbound (le_of_eq ?_)
  ring

end MvPolynomial

end
end BaysSec_182

section BaysSec_183




 



























































































 

public section

open Height IsDedekindDomain MeasureTheory Module NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem Real

namespace NumberField.SUnit

variable {K : Type*} [Field K] [NumberField K]
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))


 
abbrev logSpace : Type _ := ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) → ℝ

 
 noncomputable def logHom : Additive Kˣ →+ logSpace S :=
  AddMonoidHom.mk'
    (fun x => Sum.elim (fun w => (w.1.mult : ℝ) * Real.log (w.1 ((x.toMul : Kˣ) : K)))
      (fun v => Real.log (FinitePlace.mk v.1 ((x.toMul : Kˣ) : K))))
    (fun x y => by
      have hx : (x.toMul : Kˣ).val ≠ 0 := Units.ne_zero _
      have hy : (y.toMul : Kˣ).val ≠ 0 := Units.ne_zero _
      funext i
      cases i with
      | inl w =>
        simp only [Sum.elim_inl, Pi.add_apply]
        rw [show ((x + y).toMul : Kˣ) = (x.toMul : Kˣ) * (y.toMul : Kˣ) from rfl,
          Units.val_mul, map_mul,
          Real.log_mul (InfinitePlace.pos_iff.mpr hx).ne' (InfinitePlace.pos_iff.mpr hy).ne',
          mul_add]
      | inr v =>
        simp only [Sum.elim_inr, Pi.add_apply]
        rw [show ((x + y).toMul : Kˣ) = (x.toMul : Kˣ) * (y.toMul : Kˣ) from rfl,
          Units.val_mul, map_mul,
          Real.log_mul (FinitePlace.pos_iff.mpr hx).ne' (FinitePlace.pos_iff.mpr hy).ne'])

 
 noncomputable def logEmbedding :
    Additive ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K) →+ logSpace S :=
  (logHom S).comp
    (MonoidHom.toAdditive ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K).subtype)

variable {S}

@[simp]
theorem logEmbedding_apply_inl
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K))
    (w : {w : InfinitePlace K // w ≠ w₀}) :
    logEmbedding S (Additive.ofMul x) (Sum.inl w)
      = (w.1.mult : ℝ) * Real.log (w.1 ((x : Kˣ) : K)) := rfl

@[simp]
theorem logEmbedding_apply_inr
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K))
    (v : ↥S) :
    logEmbedding S (Additive.ofMul x) (Sum.inr v)
      = Real.log (FinitePlace.mk v.1 ((x : Kˣ) : K)) := rfl


 
theorem logEmbedding_unitOfUnits (u : (𝓞 K)ˣ) :
    logEmbedding S
        (Additive.ofMul ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits u))
      = Sum.elim (Units.logEmbedding K (Additive.ofMul u)) 0 := by
  funext i
  cases i with
  | inl w =>
    rw [logEmbedding_apply_inl, Sum.elim_inl,
      Units.dirichletUnitTheorem.logEmbedding_component]
    rfl
  | inr v =>
    rw [logEmbedding_apply_inr, Sum.elim_inr, Pi.zero_apply,
      show FinitePlace.mk v.1
          (((((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits u) :
            ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) : Kˣ) : K)
        = FinitePlace.mk v.1 ((u : 𝓞 K) : K) from rfl,
      NumberField.FinitePlace.apply_units_eq_one _ u, Real.log_one]



 



 
theorem finprod_apply_eq_prod
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    ∏ᶠ w : FinitePlace K, w ((x : Kˣ) : K)
      = ∏ v ∈ S, FinitePlace.mk v ((x : Kˣ) : K) := by
  rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]
  rw [← finprod_mem_univ, finprod_mem_inter_mulSupport_eq' _ Set.univ
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) ?_, finprod_mem_coe_finset]
  intro v hv
  simp only [Set.mem_univ, true_iff]
  by_contra hvS
  exact hv ((FinitePlace.mk_apply_eq_one_iff v _).mpr (x.2 v hvS))


 
theorem sum_mult_mul_log_add_sum_log
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w ((x : Kˣ) : K)))
      + ∑ v ∈ S, Real.log (FinitePlace.mk v ((x : Kˣ) : K)) = 0 := by
  have hx : (((x : Kˣ) : K)) ≠ 0 := Units.ne_zero _
  have key := NumberField.prod_abs_eq_one hx
  rw [finprod_apply_eq_prod x] at key
  have h1 : (∏ w : InfinitePlace K, w ((x : Kˣ) : K) ^ w.mult) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'
  have h2 : (∏ v ∈ S, FinitePlace.mk v ((x : Kˣ) : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr hx).ne'
  have hlog := congrArg Real.log key
  rw [Real.log_mul h1 h2, Real.log_one,
    Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'),
    Real.log_prod (fun v _ => (FinitePlace.pos_iff.mpr hx).ne')] at hlog
  simpa only [Real.log_pow] using hlog



 


 
theorem logHeight₁_eq_sum (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    logHeight₁ ((x : Kˣ) : K)
      = (∑ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (w ((x : Kˣ) : K)))
        + ∑ v ∈ S, log⁺ (FinitePlace.mk v ((x : Kˣ) : K)) := by
  rw [NumberField.logHeight₁_eq_of_mem_integer _ (Set.mem_integer_of_mem_unit x.2),
    finsum_mem_coe_finset]

 
private theorem bp183_mul_posLog_eq_posPart {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    c * log⁺ t = (c * Real.log t)⁺ := by
  rw [posLog_apply, posPart_def, mul_max_of_nonneg _ _ hc, mul_zero, max_comm]

 
private theorem bp183_two_mul_posPart (a : ℝ) : 2 * a⁺ = |a| + a := by
  rw [posPart_def]
  rcases le_total 0 a with h | h
  · rw [sup_eq_left.mpr h, abs_of_nonneg h]; ring
  · rw [sup_eq_right.mpr h, abs_of_nonpos h]; ring



 
theorem two_mul_logHeight₁_eq_sum_abs
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    2 * logHeight₁ ((x : Kˣ) : K)
      = (∑ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w ((x : Kˣ) : K))|)
        + ∑ v ∈ S, |Real.log (FinitePlace.mk v ((x : Kˣ) : K))| := by
  have hinf : ∀ w : InfinitePlace K,
      2 * ((w.mult : ℝ) * log⁺ (w ((x : Kˣ) : K)))
        = |(w.mult : ℝ) * Real.log (w ((x : Kˣ) : K))|
          + (w.mult : ℝ) * Real.log (w ((x : Kˣ) : K)) := fun w => by
    rw [bp183_mul_posLog_eq_posPart (Nat.cast_nonneg w.mult), bp183_two_mul_posPart]
  have hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      2 * log⁺ (FinitePlace.mk v ((x : Kˣ) : K))
        = |Real.log (FinitePlace.mk v ((x : Kˣ) : K))|
          + Real.log (FinitePlace.mk v ((x : Kˣ) : K)) := fun v => by
    rw [show log⁺ (FinitePlace.mk v ((x : Kˣ) : K))
        = 1 * log⁺ (FinitePlace.mk v ((x : Kˣ) : K)) from (one_mul _).symm,
      bp183_mul_posLog_eq_posPart zero_le_one, bp183_two_mul_posPart, one_mul]
  rw [logHeight₁_eq_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_congr rfl fun w _ => hinf w, Finset.sum_congr rfl fun v _ => hfin v,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hzero := sum_mult_mul_log_add_sum_log x
  linarith







 

open scoped Classical in

 
theorem sum_logEmbedding_eq
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    ∑ i, logEmbedding S (Additive.ofMul x) i
      = -((w₀ : InfinitePlace K).mult : ℝ) * Real.log (w₀ ((x : Kˣ) : K)) := by
  rw [Fintype.sum_sum_type]
  simp only [logEmbedding_apply_inl, logEmbedding_apply_inr]
  rw [Finset.sum_coe_sort S (fun v => Real.log (FinitePlace.mk v ((x : Kˣ) : K)))]
  have h := sum_mult_mul_log_add_sum_log x
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)] at h
  linarith

open scoped Classical in



 
theorem two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    2 * logHeight₁ ((x : Kˣ) : K)
      = (∑ i, |logEmbedding S (Additive.ofMul x) i|)
        + |∑ i, logEmbedding S (Additive.ofMul x) i| := by
  rw [two_mul_logHeight₁_eq_sum_abs, Fintype.sum_sum_type]
  simp only [logEmbedding_apply_inl, logEmbedding_apply_inr]
  rw [Finset.sum_coe_sort S (fun v => |Real.log (FinitePlace.mk v ((x : Kˣ) : K))|),
    sum_logEmbedding_eq, neg_mul, abs_neg,
    Fintype.sum_eq_add_sum_subtype_ne
      (fun w : InfinitePlace K => |(w.mult : ℝ) * Real.log (w ((x : Kˣ) : K))|)
      (w₀ : InfinitePlace K)]
  ring

open scoped Classical in

 
theorem sum_abs_logEmbedding_le_two_mul_logHeight₁
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    (∑ i, |logEmbedding S (Additive.ofMul x) i|) ≤ 2 * logHeight₁ ((x : Kˣ) : K) := by
  rw [two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum]
  linarith [abs_nonneg (∑ i, logEmbedding S (Additive.ofMul x) i)]

open scoped Classical in

 
theorem logHeight₁_le_sum_abs_logEmbedding
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    logHeight₁ ((x : Kˣ) : K) ≤ ∑ i, |logEmbedding S (Additive.ofMul x) i| := by
  have htri := Finset.abs_sum_le_sum_abs
    (fun i => logEmbedding S (Additive.ofMul x) i) Finset.univ
  have h := two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum x
  linarith

open scoped Classical in

 
theorem norm_logEmbedding_le_two_mul_logHeight₁
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    ‖logEmbedding S (Additive.ofMul x)‖ ≤ 2 * logHeight₁ ((x : Kˣ) : K) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  refine le_trans ?_ (sum_abs_logEmbedding_le_two_mul_logHeight₁ x)
  exact Finset.single_le_sum (f := fun i => |logEmbedding S (Additive.ofMul x) i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i)

open scoped Classical in
 
theorem logHeight₁_le_card_mul_norm_logEmbedding
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    logHeight₁ ((x : Kˣ) : K)
      ≤ (Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) : ℝ)
          * ‖logEmbedding S (Additive.ofMul x)‖ := by
  refine (logHeight₁_le_sum_abs_logEmbedding x).trans ?_
  have h := Finset.sum_le_card_nsmul
    (Finset.univ : Finset ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S))
    (fun i => |logEmbedding S (Additive.ofMul x) i|) ‖logEmbedding S (Additive.ofMul x)‖
    fun i _ => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (logEmbedding S (Additive.ofMul x)) i
  rwa [Finset.card_univ, nsmul_eq_mul] at h



 

 
noncomputable def unitLattice (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Submodule ℤ (logSpace S) :=
  Submodule.map (logEmbedding S).toIntLinearMap ⊤

 
theorem mem_unitLattice_iff {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
    {z : logSpace S} : z ∈ unitLattice S ↔ ∃ x, logEmbedding S x = z := by
  rw [unitLattice, Submodule.map_top]
  rfl


 
theorem finite_setOf_logHeight₁_le (B : ℝ) :
    {x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K) |
      logHeight₁ ((x : Kˣ) : K) ≤ B}.Finite := by
  refine Set.Finite.of_finite_image
    (f := fun x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K) =>
      ((x : Kˣ) : K)) ?_ ?_
  · exact (NumberField.finite_setOfPred_logHeight₁_le K B).subset
      (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  · exact Set.injOn_of_injective fun a b h => Subtype.ext (Units.ext h)

open scoped Classical in


 
theorem unitLattice_inter_ball_finite (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (r : ℝ) :
    ((unitLattice S : Set (logSpace S)) ∩ Metric.closedBall 0 r).Finite := by
  obtain hr | hr := lt_or_ge r 0
  · convert! Set.finite_empty
    rw [Metric.closedBall_eq_empty.mpr hr]
    exact Set.inter_empty _
  refine ((finite_setOf_logHeight₁_le
    ((Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) : ℝ) * r)).image
      (fun x => logEmbedding S (Additive.ofMul x))).subset ?_
  rintro z ⟨⟨y, -, rfl⟩, hz⟩
  refine ⟨Additive.toMul y, ?_, rfl⟩
  refine (logHeight₁_le_card_mul_norm_logEmbedding (Additive.toMul y)).trans ?_
  have hnorm : ‖logEmbedding S (Additive.ofMul (Additive.toMul y))‖ ≤ r :=
    mem_closedBall_zero_iff.mp hz
  have hcard : (0 : ℝ) ≤ (Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) : ℝ) :=
    Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left hnorm hcard

open scoped Classical in
instance instDiscrete_unitLattice
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    DiscreteTopology (unitLattice S) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  refine isOpen_singleton_of_finite_mem_nhds 0 (s := Metric.closedBall 0 1) ?_ ?_
  · exact Metric.closedBall_mem_nhds _ (by simp)
  · refine Set.Finite.of_finite_image ?_ (Set.injOn_of_injective Subtype.val_injective)
    convert! unitLattice_inter_ball_finite S 1
    ext z
    refine ⟨?_, fun ⟨h1, h2⟩ => ⟨⟨z, h1⟩, h2, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨Subtype.mem y, hy⟩






 

 
 def inlₗ (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ({w : InfinitePlace K // w ≠ w₀} → ℝ) →ₗ[ℝ] logSpace S where
  toFun a := Sum.elim a 0
  map_add' a b := by funext i; cases i <;> simp
  map_smul' c a := by funext i; cases i <;> simp


 
 def inrₗ (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    (↥S → ℝ) →ₗ[ℝ] logSpace S where
  toFun b := Sum.elim 0 b
  map_add' a b := by funext i; cases i <;> simp
  map_smul' c a := by funext i; cases i <;> simp

private theorem bp183_inl__mem_span (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (a : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    inlₗ S a ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
  have hmap : (inlₗ S) '' (Units.unitLattice K : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ))
      ⊆ (unitLattice S : Set (logSpace S)) := by
    rintro _ ⟨z, ⟨u, -, rfl⟩, rfl⟩
    refine ⟨Additive.ofMul
        ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits (Additive.toMul u)),
      trivial, ?_⟩
    have h := logEmbedding_unitOfUnits (S := S) (Additive.toMul u)
    exact h
  have hle : Submodule.map (inlₗ S)
        (Submodule.span ℝ (Units.unitLattice K : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ)))
      ≤ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
    rw [← Submodule.span_image]
    exact Submodule.span_mono hmap
  rw [NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top] at hle
  exact hle ⟨a, trivial, rfl⟩

open scoped Classical in
private theorem bp183_inr__single_mem_span (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (v₀ : ↥S) :
    inrₗ S (Pi.single v₀ 1) ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
  obtain ⟨y, hy0, hy⟩ :=
    Set.exists_mem_unit_finitePlace (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
      ⟨v₀.1, Finset.mem_coe.mpr v₀.2⟩
  set c : ℝ := Real.log (FinitePlace.mk (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    ((y : Kˣ) : K)) with hc
  have hcne : c ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (FinitePlace.pos_iff.mpr (Units.ne_zero _)) hy0
  have hsplit : inrₗ S (Pi.single v₀ c)
      = logEmbedding S (Additive.ofMul y)
        - inlₗ S (fun w => logEmbedding S (Additive.ofMul y) (Sum.inl w)) := by
    funext i
    cases i with
    | inl w =>
      simp only [inrₗ, inlₗ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.sub_apply,
        Pi.zero_apply, sub_self]
    | inr v =>
      simp only [inrₗ, inlₗ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Pi.sub_apply,
        Pi.zero_apply, sub_zero, logEmbedding_apply_inr]
      by_cases hv : v = v₀
      · subst hv; rw [Pi.single_eq_same, hc]
      · rw [Pi.single_eq_of_ne hv,
          hy ⟨v.1, Finset.mem_coe.mpr v.2⟩ (fun h => hv (Subtype.ext (congrArg Subtype.val h))),
          Real.log_one]
  have hmem : logEmbedding S (Additive.ofMul y)
      ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) :=
    Submodule.subset_span ⟨Additive.ofMul y, trivial, rfl⟩
  have hdiff : inrₗ S (Pi.single v₀ c)
      ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
    rw [hsplit]
    exact Submodule.sub_mem _ hmem (bp183_inl__mem_span S _)
  have hsm := Submodule.smul_mem _ c⁻¹ hdiff
  rwa [← LinearMap.map_smul, show c⁻¹ • (Pi.single v₀ c : ↥S → ℝ) = Pi.single v₀ 1 by
    rw [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hcne]] at hsm

open scoped Classical in
 
theorem unitLattice_span_eq_top (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Submodule.span ℝ (unitLattice S : Set (logSpace S)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hsplit : f = inlₗ S (fun w => f (Sum.inl w)) + inrₗ S (fun v => f (Sum.inr v)) := by
    funext i; cases i <;> simp [inlₗ, inrₗ]
  have hB : ∀ b : ↥S → ℝ, inrₗ S b ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
    intro b
    have hb : b = ∑ v : ↥S, b v • Pi.single v 1 := by
      funext v
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hb, map_sum]
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (bp183_inr__single_mem_span S v)
  rw [hsplit]
  exact Submodule.add_mem _ (bp183_inl__mem_span S _) (hB _)



 

open scoped Classical in
instance instZLattice_unitLattice (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    IsZLattice ℝ (unitLattice S) where
  span_top := unitLattice_span_eq_top S

open scoped Classical in
 
theorem finrank_logSpace (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    finrank ℝ (logSpace S) = NumberField.Units.rank K + S.card := by
  have hcard : Fintype.card {w : InfinitePlace K // w ≠ w₀} = NumberField.Units.rank K :=
    (Module.finrank_fintype_fun_eq_card (R := ℝ)).symm.trans (NumberField.Units.finrank_eq_rank K)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe, hcard]

open scoped Classical in



 
theorem finrank_unitLattice (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    finrank ℤ (unitLattice S) = NumberField.Units.rank K + S.card := by
  rw [ZLattice.rank ℝ, finrank_logSpace]

open scoped Classical in

 
noncomputable def regulator (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) : ℝ :=
  ZLattice.covolume (unitLattice S)

open scoped Classical in
theorem regulator_pos (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    0 < regulator S :=
  ZLattice.covolume_pos _ _

open scoped Classical in
theorem regulator_ne_zero (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    regulator S ≠ 0 :=
  (regulator_pos S).ne'



 

open scoped Classical in

 
 noncomputable def emptyEquiv :
    ({w : InfinitePlace K // w ≠ w₀} → ℝ)
      ≃L[ℝ] logSpace (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun a => Sum.elim a 0
      map_add' := fun a b => by funext i; cases i <;> simp
      map_smul' := fun c a => by funext i; cases i <;> simp
      invFun := fun g w => g (Sum.inl w)
      left_inv := fun a => rfl
      right_inv := fun g => by
        funext i
        cases i with
        | inl w => rfl
        | inr v => exact absurd v.2 (Finset.notMem_empty _) }

open scoped Classical in
@[simp] theorem emptyEquiv_apply (a : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    emptyEquiv a = Sum.elim a 0 := rfl

open scoped Classical in
theorem measurePreserving_emptyEquiv :
    MeasurePreserving (emptyEquiv (K := K)) volume volume := by
  have h := MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : ({w : InfinitePlace K // w ≠ w₀} ⊕
      ↥(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))) => ℝ)
    (Equiv.sumEmpty {w : InfinitePlace K // w ≠ w₀}
      ↥(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))).symm
  have hfun : (emptyEquiv (K := K) : ({w : InfinitePlace K // w ≠ w₀} → ℝ) →
      logSpace (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))))
      = ⇑(MeasurableEquiv.piCongrLeft
        (fun _ : ({w : InfinitePlace K // w ≠ w₀} ⊕
          ↥(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))) => ℝ)
        (Equiv.sumEmpty {w : InfinitePlace K // w ≠ w₀}
          ↥(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))).symm) := by
    funext a i
    rw [MeasurableEquiv.coe_piCongrLeft]
    cases i with
    | inl w =>
      exact (Equiv.piCongrLeft_apply_apply
        (fun _ : ({w : InfinitePlace K // w ≠ w₀} ⊕
          ↥(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))) => ℝ)
        (Equiv.sumEmpty {w : InfinitePlace K // w ≠ w₀}
          ↥(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))).symm a w).symm
    | inr v => exact absurd v.2 (Finset.notMem_empty _)
  rw [hfun]
  exact h

open scoped Classical in

 
theorem comap_unitLattice_empty :
    ZLattice.comap ℝ (unitLattice (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))))
        (emptyEquiv (K := K)).toLinearMap
      = NumberField.Units.unitLattice K := by
  ext a
  rw [ZLattice.comap, Submodule.mem_comap]
  change Sum.elim a 0 ∈ unitLattice (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    ↔ a ∈ NumberField.Units.unitLattice K
  constructor
  · rintro ⟨z, -, hz⟩
    have hall : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        v.valuation K (((Additive.toMul z : ↥((↑(∅ :
          Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
          : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) : Kˣ) : K) = 1 :=
      fun v => (Additive.toMul z).2 v (by simp)
    obtain ⟨u, hu⟩ := Set.mem_unit_empty_iff.mp fun v _ => hall v
    have hz' : (↑(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
        : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits u = Additive.toMul z :=
      Subtype.ext (Units.ext hu)
    have h := logEmbedding_unitOfUnits
      (S := (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))) u
    rw [hz'] at h
    refine ⟨Additive.ofMul u, trivial, ?_⟩
    funext w
    have hw := congrFun (h.symm.trans hz) (Sum.inl w)
    rw [Sum.elim_inl, Sum.elim_inl] at hw
    exact hw
  · rintro ⟨u, -, rfl⟩
    refine ⟨Additive.ofMul ((↑(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
      : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits (Additive.toMul u)),
      trivial, ?_⟩
    exact logEmbedding_unitOfUnits
      (S := (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))) (Additive.toMul u)

open scoped Classical in
 
theorem regulator_empty :
    regulator (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
      = NumberField.Units.regulator K := by
  rw [regulator, ← ZLattice.covolume_comap _ _ volume measurePreserving_emptyEquiv,
    comap_unitLattice_empty]
  rfl



 

section Examples

open scoped Classical in


 
example (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    finrank ℤ (unitLattice S)
      = finrank ℤ (Additive ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) := by
  rw [finrank_unitLattice, Set.unit_finrank_numberField _ S.finite_toSet]
  congr 1
  simp

open scoped Classical in

 
example : regulator (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    = NumberField.Units.regulator K := regulator_empty

open scoped Classical in


 
example (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    ‖logEmbedding S (Additive.ofMul x)‖ ≤ 2 * logHeight₁ ((x : Kˣ) : K) ∧
      logHeight₁ ((x : Kˣ) : K)
        ≤ (Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) : ℝ)
            * ‖logEmbedding S (Additive.ofMul x)‖ :=
  ⟨norm_logEmbedding_le_two_mul_logHeight₁ x, logHeight₁_le_card_mul_norm_logEmbedding x⟩





 
example : (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w ((2 : ℚ) : K)))
    + ∑ v ∈ (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))),
        Real.log (FinitePlace.mk v ((2 : ℚ) : K)) ≠ 0 := by
  have hd : 0 < finrank ℚ K := Module.finrank_pos
  have htwo : ∀ w : InfinitePlace K, w ((2 : ℚ) : K) = 2 := fun w => by
    rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real]
    push_cast
    rw [Real.norm_eq_abs]
    norm_num
  have hsum : (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w ((2 : ℚ) : K)))
      = (finrank ℚ K : ℝ) * Real.log 2 := by
    calc (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w ((2 : ℚ) : K)))
        = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log 2 :=
          Finset.sum_congr rfl fun w _ => by rw [htwo w]
      _ = (∑ w : InfinitePlace K, (w.mult : ℝ)) * Real.log 2 := by rw [Finset.sum_mul]
      _ = (finrank ℚ K : ℝ) * Real.log 2 := by
          rw [← Nat.cast_sum, ← totalWeight_eq_sum_mult, totalWeight_eq_finrank]
  rw [Finset.sum_empty, add_zero, hsum]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (Real.log_ne_zero_of_pos_of_ne_one
    (by norm_num) (by norm_num))

end Examples

end NumberField.SUnit
end
end BaysSec_183

section BaysSec_184




 


















































































 

public section

open IsDedekindDomain
open scoped nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))



 



 
end NumberField
end
section BaysRootTmp_184_112
open NumberField
open IsDedekindDomain
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
def Set.integerSubmonoid : Submonoid (𝓞 K) where
  carrier := {a | a ≠ 0 ∧ ∀ v ∉ S, a ∉ v.asIdeal}
  mul_mem' := by
    rintro a b ⟨ha0, ha⟩ ⟨hb0, hb⟩
    exact ⟨mul_ne_zero ha0 hb0, fun v hv hmem ↦
      (v.isPrime.mem_or_mem hmem).elim (ha v hv) (hb v hv)⟩
  one_mem' := ⟨one_ne_zero, fun v _ h ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩

end BaysRootTmp_184_112
section
open IsDedekindDomain
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_184_120
open NumberField
open IsDedekindDomain
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
theorem Set.mem_integerSubmonoid {a : 𝓞 K} :
    a ∈ S.integerSubmonoid ↔ a ≠ 0 ∧ ∀ v ∉ S, a ∉ v.asIdeal := Iff.rfl

end BaysRootTmp_184_120
section
open IsDedekindDomain
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_184_123
open NumberField
open IsDedekindDomain
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
theorem Set.integerSubmonoid_le_nonZeroDivisors : S.integerSubmonoid ≤ (𝓞 K)⁰ :=
  fun _ ha ↦ mem_nonZeroDivisors_of_ne_zero ha.1








 

end BaysRootTmp_184_123
section
open IsDedekindDomain
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

variable {S}


 
private noncomputable def bp184_ord (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) : ℤ :=
  Multiplicative.toAdd (v.valuationOfNeZero x)

private theorem bp184_ord_mul (v : HeightOneSpectrum (𝓞 K)) (x y : Kˣ) :
    bp184_ord v (x * y) = bp184_ord v x + bp184_ord v y := by
  simp only [bp184_ord, map_mul]
  rfl

private theorem bp184_ord_pow (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) (n : ℕ) :
    bp184_ord v (x ^ n) = n * bp184_ord v x := by
  simp only [bp184_ord, map_pow]
  simp

private theorem bp184_valuation_le_one_iff_ord (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    v.valuation K (x : K) ≤ 1 ↔ bp184_ord v x ≤ 0 := by
  rw [← v.valuationOfNeZero_eq x, ← WithZero.coe_one, WithZero.coe_le_coe]
  rfl

private theorem bp184_valuation_eq_one_iff_ord (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    v.valuation K (x : K) = 1 ↔ bp184_ord v x = 0 := by
  rw [← v.valuationOfNeZero_eq x, ← WithZero.coe_one, WithZero.coe_inj]
  rfl

private theorem bp184_valuation_lt_one_iff_ord (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    v.valuation K (x : K) < 1 ↔ bp184_ord v x < 0 := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, bp184_valuation_le_one_iff_ord,
    ne_eq, ne_eq, bp184_valuation_eq_one_iff_ord]



 

variable (S)



 
theorem exists_mem_integerSubmonoid (hS : S.Finite) {z : K} (hz : ∀ v ∉ S, v.valuation K z ≤ 1) :
    ∃ m : 𝓞 K, m ∈ S.integerSubmonoid ∧
      ∃ a : 𝓞 K, z * algebraMap (𝓞 K) K m = algebraMap (𝓞 K) K a := by
  classical
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨1, one_mem _, 0, by simp⟩
  choose π hπ0 hπ using exists_mem_asIdeal_iff_eq (K := K)
  have hπK : ∀ v, algebraMap (𝓞 K) K (π v) ≠ 0 := fun v ↦ by
    simpa using (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr (hπ0 v)
  set T := hS.toFinset with hT
  set k : HeightOneSpectrum (𝓞 K) → ℕ := fun v ↦ (bp184_ord v (Units.mk0 z hz0)).toNat with hk
  set m : 𝓞 K := ∏ v ∈ T, π v ^ k v with hm
  have hprod : ∀ (U : Finset (HeightOneSpectrum (𝓞 K))) (w : HeightOneSpectrum (𝓞 K)),
      w ∉ U → (∏ v ∈ U, π v ^ k v) ∉ w.asIdeal := by
    intro U w hw
    have : (∏ v ∈ U, π v ^ k v) ∈ Ideal.primeCompl w.asIdeal :=
      Submonoid.prod_mem _ fun v hv ↦
        pow_mem (show π v ∉ w.asIdeal from fun h ↦ hw ((hπ v w).mp h ▸ hv)) _
    exact this
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ (hπ0 v)
  have hmS : ∀ w ∉ S, m ∉ w.asIdeal := fun w hw ↦ hprod T w (by simpa [hT] using hw)
  refine ⟨m, ⟨hm0, hmS⟩, ?_⟩
  have hint : ∀ w : HeightOneSpectrum (𝓞 K),
      w.valuation K (z * algebraMap (𝓞 K) K m) ≤ 1 := fun w ↦ ?_
  · obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K
      (z * algebraMap (𝓞 K) K m) hint
    exact ⟨a, ha.symm⟩
  by_cases hwS : w ∈ S
  · have hwT : w ∈ T := by simpa [hT] using hwS
    set m' : 𝓞 K := ∏ v ∈ T.erase w, π v ^ k v with hm'
    have hm'mem : m' ∉ w.asIdeal := hprod _ w (Finset.notMem_erase w T)
    have hm'0 : m' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ (hπ0 v)
    have hm'K : algebraMap (𝓞 K) K m' ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr hm'0
    have hsplit : π w ^ k w * m' = m := Finset.mul_prod_erase T (fun v ↦ π v ^ k v) hwT
    set uz := Units.mk0 z hz0
    set up := Units.mk0 (algebraMap (𝓞 K) K (π w)) (hπK w)
    set um' := Units.mk0 (algebraMap (𝓞 K) K m') hm'K
    have hcast : z * algebraMap (𝓞 K) K m = ((uz * up ^ k w * um' : Kˣ) : K) := by
      rw [← hsplit]
      push_cast [Units.val_mul, Units.val_pow_eq_pow_val]
      simp only [uz, up, um', Units.val_mk0]
      ring
    rw [hcast, bp184_valuation_le_one_iff_ord, bp184_ord_mul, bp184_ord_mul, bp184_ord_pow]
    have hup : bp184_ord w up ≤ -1 := by
      have h1 : w.valuation K ((up : Kˣ) : K) < 1 := by
        simp only [up, Units.val_mk0]
        exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) w (π w)).mpr ((hπ w w).mpr rfl)
      rw [bp184_valuation_lt_one_iff_ord] at h1
      omega
    have hum' : bp184_ord w um' = 0 := by
      rw [← bp184_valuation_eq_one_iff_ord]
      simpa [um'] using (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) w).mpr hm'mem
    have hkz : bp184_ord w uz ≤ (k w : ℤ) := by
      simp only [hk, uz]
      exact Int.self_le_toNat _
    have := mul_le_mul_of_nonneg_left hup (Int.natCast_nonneg (k w))
    omega
  · rw [map_mul, (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) w).mpr (hmS w hwS),
      mul_one]
    exact hz w hwS



 

theorem coe_algebraMap_integer (a : 𝓞 K) :
    ((algebraMap (𝓞 K) ↥(S.integer K) a : ↥(S.integer K)) : K) = algebraMap (𝓞 K) K a := rfl

 
theorem isUnit_algebraMap_integer {a : 𝓞 K} (ha : a ∈ S.integerSubmonoid) :
    IsUnit (algebraMap (𝓞 K) ↥(S.integer K) a) := by
  have h0 : algebraMap (𝓞 K) K a ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr ha.1
  have hinv : (algebraMap (𝓞 K) K a)⁻¹ ∈ S.integer K := fun v hv ↦ by
    rw [map_inv₀, (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) v).mpr (ha.2 v hv),
      inv_one]
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by
    simpa [coe_algebraMap_integer] using mul_inv_cancel₀ h0))

 
theorem isLocalization_integer (hS : S.Finite) :
    IsLocalization S.integerSubmonoid ↥(S.integer K) := by
  refine (isLocalization_iff _ _).mpr ⟨fun m ↦ isUnit_algebraMap_integer S m.2, fun z ↦ ?_,
    ?_⟩
  · obtain ⟨m, hm, a, ha⟩ := exists_mem_integerSubmonoid S hS (z := (z : K)) z.2
    exact ⟨⟨a, ⟨m, hm⟩⟩, Subtype.ext (by simpa [coe_algebraMap_integer] using ha)⟩
  · intro x y h
    refine ⟨1, congrArg _ (FaithfulSMul.algebraMap_injective (𝓞 K) K ?_)⟩
    simpa [coe_algebraMap_integer] using congrArg (fun t : ↥(S.integer K) ↦ (t : K)) h

 
theorem isDedekindDomain_integer (hS : S.Finite) : IsDedekindDomain ↥(S.integer K) :=
  haveI := isLocalization_integer S hS
  IsLocalization.isDedekindDomain (𝓞 K) S.integerSubmonoid_le_nonZeroDivisors _



 


 
theorem finite_setOf_mem_asIdeal {g : 𝓞 K} (hg : g ≠ 0) :
    {w : HeightOneSpectrum (𝓞 K) | g ∈ w.asIdeal}.Finite := by
  have h : {w : HeightOneSpectrum (𝓞 K) | g ∈ w.asIdeal}
      = {w : HeightOneSpectrum (𝓞 K) | w.asIdeal ∣ Ideal.span {g}} := by
    ext w
    simp only [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  rw [h]
  exact Ideal.finite_factors (by simpa using hg)




 
theorem exists_finite_superset_isPrincipalIdealRing (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : S.Finite) :
    ∃ S' : Set (HeightOneSpectrum (𝓞 K)), S ⊆ S' ∧ S'.Finite ∧
      IsPrincipalIdealRing ↥(S'.integer K) := by
  classical
  choose I hI using (ClassGroup.mk0_surjective (R := 𝓞 K))
  have hIne : ∀ c : ClassGroup (𝓞 K), (I c : Ideal (𝓞 K)) ≠ ⊥ := fun c ↦
    nonZeroDivisors.ne_zero (I c).2
  choose g hgmem hgne using fun c : ClassGroup (𝓞 K) ↦
    Submodule.exists_mem_ne_zero_of_ne_bot (p := (I c : Ideal (𝓞 K))) (hIne c)
  set T : Set (HeightOneSpectrum (𝓞 K)) :=
    ⋃ c : ClassGroup (𝓞 K), {w | g c ∈ w.asIdeal} with hT
  have hTfin : T.Finite := Set.finite_iUnion fun c ↦ finite_setOf_mem_asIdeal (hgne c)
  set S' : Set (HeightOneSpectrum (𝓞 K)) := S ∪ T with hS'def
  have hS'fin : S'.Finite := hS.union hTfin
  refine ⟨S', Set.subset_union_left, hS'fin, ?_⟩
  have := isLocalization_integer S' hS'fin
  set f := algebraMap (𝓞 K) ↥(S'.integer K) with hf
  have hgM : ∀ c, g c ∈ S'.integerSubmonoid := fun c ↦
    ⟨hgne c, fun w hw hmem ↦ hw (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨c, hmem⟩))⟩
  have hmapI : ∀ c, Ideal.map f (I c : Ideal (𝓞 K)) = ⊤ := fun c ↦
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f (hgmem c))
      (isUnit_algebraMap_integer S' (hgM c))
  constructor
  intro 𝔞
  rcases eq_or_ne 𝔞 ⊥ with rfl | h𝔞
  · exact ⟨0, by simp⟩
  obtain ⟨z, hz𝔞, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := 𝔞) h𝔞
  obtain ⟨⟨a, m⟩, hzm⟩ := IsLocalization.surj (M := S'.integerSubmonoid) z
  set J := 𝔞.under (𝓞 K) with hJdef
  have haJ : a ∈ J := by
    rw [hJdef, Ideal.mem_under, ← hzm]
    exact Ideal.mul_mem_right _ _ hz𝔞
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hzm
    exact hz0 ((mul_eq_zero.mp hzm).resolve_right
      (IsUnit.ne_zero (IsLocalization.map_units ↥(S'.integer K) m)))
  have hJne : J ≠ ⊥ := fun h ↦ ha0 (by simpa [h] using haJ)
  have hJmem : J ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hJne
  set c := (ClassGroup.mk0 (⟨J, hJmem⟩ : (Ideal (𝓞 K))⁰))⁻¹ with hc
  have hprin : (J * (I c : Ideal (𝓞 K))).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (Submonoid.mul_mem _ hJmem (I c).2)]
    have he : (⟨J * (I c : Ideal (𝓞 K)), Submonoid.mul_mem _ hJmem (I c).2⟩ :
        (Ideal (𝓞 K))⁰) = (⟨J, hJmem⟩ : (Ideal (𝓞 K))⁰) * I c := rfl
    rw [he, map_mul, hI c, hc, mul_inv_cancel]
  obtain ⟨b, hb⟩ := hprin
  refine ⟨⟨f b, ?_⟩⟩
  calc 𝔞 = Ideal.map f J := (IsLocalization.map_under (M := S'.integerSubmonoid) _ 𝔞).symm
    _ = Ideal.map f J * ⊤ := (Ideal.mul_top _).symm
    _ = Ideal.map f J * Ideal.map f (I c : Ideal (𝓞 K)) := by rw [hmapI c]
    _ = Ideal.map f (J * (I c : Ideal (𝓞 K))) := (Ideal.map_mul f _ _).symm
    _ = Ideal.map f (Ideal.span {b}) := by rw [hb]
    _ = _ := by rw [Ideal.map_span, Set.image_singleton]

 



 
example : (Set.univ : Set (HeightOneSpectrum (𝓞 K))).integerSubmonoid = (𝓞 K)⁰ := by
  ext a
  simp [Set.mem_integerSubmonoid]




 
example (v₀ : HeightOneSpectrum (𝓞 K)) (hv₀ : v₀ ∉ S) {a : 𝓞 K} (h : ∀ v ∉ S, a ∉ v.asIdeal) :
    a ≠ 0 := fun h0 ↦ h v₀ hv₀ (h0 ▸ Submodule.zero_mem _)

example : ∀ v ∉ (Set.univ : Set (HeightOneSpectrum (𝓞 K))), (0 : 𝓞 K) ∉ v.asIdeal :=
  fun v hv ↦ absurd (Set.mem_univ v) hv



 
example (u : (𝓞 K)ˣ) : (u : 𝓞 K) ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).integerSubmonoid :=
  ⟨u.ne_zero, fun v _ hmem ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem u.isUnit)⟩

 
example : IsLocalization (∅ : Set (HeightOneSpectrum (𝓞 K))).integerSubmonoid
    ↥((∅ : Set (HeightOneSpectrum (𝓞 K))).integer K) :=
  isLocalization_integer _ Set.finite_empty

end NumberField
end
end BaysSec_184
