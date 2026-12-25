import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

noncomputable section

namespace ExplicitBounds.DepFactTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem supportIdentity_5 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natDegreeBound p v) := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem qMemDep {x y : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω x) (h : x ≤ y) :
    Q ∈ submoduleDep p dep K ω y :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem depBound {x y : ℝ} (h : x ≤ y) : submoduleDep p dep K ω x ≤ submoduleDep p dep K ω y :=
  fun _ hQ => qMemDep hQ h

theorem depMembership_2 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0

theorem depBound_8 (x y : ℝ) :
    submoduleDep p dep K ω x * submoduleDep p dep K ω y ≤ submoduleDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mulMemDep ha hb

theorem prodMemDep {α : Type} (S : Finset α) (f : α → idealMvPowerSeries K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ submoduleDep p dep K ω (c i)) : ∏ i ∈ S, f i ∈ submoduleDep p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using depMembership_2
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mulMemDep (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pMemDep (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P : idealMvPowerSeries K dep}
    (hP : P ∈ M * submoduleDep p dep K ω x) (h : x ≤ y) : P ∈ M * submoduleDep p dep K ω y :=
  mul_le_mul' le_rfl (depBound h) hP

theorem pMemSubmoduleDep_5 (M : Submodule K (idealMvPowerSeries K dep)) {P : idealMvPowerSeries K dep} (hP : P ∈ M) :
    P ∈ M * submoduleDep p dep K ω 0 :=
  mul_one P ▸ Submodule.mul_mem_mul hP depMembership_2

theorem mulMemDep_10 (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ M * submoduleDep p dep K ω x) (hQ : Q ∈ submoduleDep p dep K ω y) :
    P * Q ∈ M * submoduleDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * submoduleDep p dep K ω x * submoduleDep p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mul_le_mul' le_rfl (depBound_8 x y) h1

theorem mulMemDep_7 (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ submoduleDep p dep K ω x) (hQ : Q ∈ M * submoduleDep p dep K ω y) :
    P * Q ∈ M * submoduleDep p dep K ω (y + x) := by
  rw [mul_comm P Q]
  exact mulMemDep_10 M hQ hP

theorem mulMemDep_8 (A B : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ A * submoduleDep p dep K ω x) (hQ : Q ∈ B * submoduleDep p dep K ω y) :
    P * Q ∈ (A * B) * submoduleDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * submoduleDep p dep K ω x * (B * submoduleDep p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mul_le_mul' le_rfl (depBound_8 x y) h1

theorem depMembership_23 {α : Type} (M : Submodule K (idealMvPowerSeries K dep))
    (A : α → Submodule K (idealMvPowerSeries K dep)) (y : α → idealMvPowerSeries K dep) {a b c e β : ℝ} (hAddBound_15 : e + a ≤ β)
    (hBBound_7 : b ≤ β) (hCBound_5 : c ≤ β) (hA : ∀ i, A i ≤ submoduleDep p dep K ω e)
    (hy : ∀ i, y i ∈ A i * submoduleDep p dep K ω a ⊔ M * submoduleDep p dep K ω b)
    (hc : ∀ i, y i ∈ submoduleDep p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ submoduleDep p dep K ω (S.card * e)) ∧
      ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * submoduleDep p dep K ω (S.card * a) ⊔
        M * submoduleDep p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨Submodule.one_le.2 depMembership_2,
      Submodule.mem_sup_left (pMemSubmoduleDep_5 1 (Submodule.one_le.1 le_rfl))⟩
  | insert j S hj ih =>
    obtain ⟨hIhy, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨(mul_le_mul' (hA j) hIhy).trans ((depBound_8 _ _).trans (depBound ?_)), ?_⟩
    · push_cast
      linarith
    obtain ⟨x1, hx1, x2Impl, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1Impl, hy1, y2, hy2, hyyImpl⟩ := Submodule.mem_sup.1 (hy j)
    have hDepIdentity_7 : x1 ∈ submoduleDep p dep K ω (S.card * e + S.card * a) :=
      (mul_le_mul' hIhy le_rfl).trans (depBound_8 _ _) hx1
    have e1 : y j * (x1 + x2Impl) = y1Impl * x1 + y2 * x1 + y j * x2Impl := by rw [← hyyImpl]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact pMemDep _ (mulMemDep_8 _ _ hy1 hx1) (by push_cast; linarith)
    · exact pMemDep _ (mulMemDep_10 M hy2 hDepIdentity_7)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hAddBound_15 hn])
    · exact pMemDep _ (mulMemDep_7 M (hc j) hx2) (by push_cast; nlinarith)

private theorem aevalEqPow_4 (U : Fin 2 → idealMvPowerSeries K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two,
    Algebra.smul_def]

private theorem addBound_46 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ)
    {s : Fin 2 →₀ ℕ} (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at this
  omega

private theorem powMemDep_3 (M : Submodule K (idealMvPowerSeries K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : idealMvPowerSeries K dep}
    (hu : u ∈ submoduleDep p dep K ω e) (hu' : u' ∈ submoduleDep p dep K ω e) (hd : u - u' ∈ M * submoduleDep p dep K ω 0)
    (n : ℕ) : u ^ n - u' ^ n ∈ M * submoduleDep p dep K ω (n * e) := by
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ submoduleDep p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i hi => qMemDep (mulMemDep (powMemDep hu i) (powMemDep hu' _)) ?_
    have h1 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (by omega : i + (n - 1 - i) ≤ n)
    nlinarith [mul_le_mul_of_nonneg_right h1 he]
  rw [← geom_sum₂_mul, mul_comm _ (u - u')]
  simpa using mulMemDep_10 M hd hs

theorem aevalMemDep {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → idealMvPowerSeries K dep)
    (hU : ∀ i, U i ∈ submoduleDep p dep K ω e) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h ∈ submoduleDep p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aevalEqPow_4]
  refine Submodule.smul_mem _ _ (qMemDep (mulMemDep (powMemDep (hU 0) _) (powMemDep (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast addBound_46 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem aevalMemDep_2 (M : Submodule K (idealMvPowerSeries K dep)) {e : ℝ} (he : 0 ≤ e)
    (U U' : Fin 2 → idealMvPowerSeries K dep) (hU : ∀ i, U i ∈ submoduleDep p dep K ω e) (hU' : ∀ i, U' i ∈ submoduleDep p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * submoduleDep p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h - aeval U' h ∈ M * submoduleDep p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aevalEqPow_4, aevalEqPow_4, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [show U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) by ring]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast addBound_46 hh hs
  refine add_mem (pMemDep M (mulMemDep_10 M
      (powMemDep_3 M he (hU 0) (hU' 0) (hd 0) _) (powMemDep (hU 1) _)) ?_)
    (pMemDep M (mulMemDep_7 M (powMemDep (hU' 0) _)
      (powMemDep_3 M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem submoduleDepMembership_9 {σ : Type} (φ : MvPolynomial σ K →ₐ[K] idealMvPowerSeries K dep) {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ submoduleDep p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : φ f ∈ submoduleDep p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hdegImpl : ∑ i ∈ a.support, (a i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] at h1
    exact_mod_cast h1
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, ← hdegImpl, Finset.sum_mul]
  exact Submodule.smul_mem _ _
    (prodMemDep _ _ _ fun i _ => by rw [map_pow]; exact powMemDep (hX i) _)

private theorem depMembership_4 {l : ι} (hl : 1 ≤ dep l) : grpOver p dep K (X l) ∈ submoduleDep p dep K 1 1 := by
  rw [grpOver, aeval_X, DepWittVectorTheory.aevalIdentityIdentity hl, X_pow_eq_monomial]
  refine depIffSupport.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), asIdealEqP, Finsupp.weight_single,
    nsmul_eq_mul]
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound, DepWittVectorTheory.elimInrDep_4, Pi.one_apply, one_mul, hk, Nat.add_sub_cancel, Nat.cast_pow,
    zero_add, pow_one]
  field_simp
  exact (pow_succ (p : ℝ) k).ge

theorem grpOverMemSubmoduleDep_7 (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : grpOver p dep K f ∈ submoduleDep p dep K 1 δ := by
  simpa using submoduleDepMembership_9 (grpOver p dep K) (fun l => depMembership_4 (h0 l)) hf

end ExplicitBounds.DepFactTheory

end
