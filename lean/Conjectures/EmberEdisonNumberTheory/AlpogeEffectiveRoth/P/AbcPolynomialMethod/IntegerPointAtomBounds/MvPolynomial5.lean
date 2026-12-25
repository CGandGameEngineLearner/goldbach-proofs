import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.GIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomial4
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.SubmoduleDepEqPow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.NumberFieldEqOne

open scoped BigOperators
noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

private theorem finsuppIdentity_6 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem finsuppIdentity_45 {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem finsuppIdentity_9 {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (FinsuppWeightTheory.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k =>
    rw [FinsuppWeightTheory.finsuppIdentity_26, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul,
      smul_eq_mul]
    ring

private theorem finsuppBound_3 {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

section grpOver
variable (p : ℕ) (hn : 0 < n)

private abbrev depInProof_126 : (ExplicitBoundsCarrier_3 ι φ s →₀ ℕ) →+ ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) :=
  FinsuppWeightTheory.up (FinsuppWeightTheory.numberFieldEqOne (dep := fun _ : ExplicitBoundsCarrier_3 ι φ s => n) fun _ => hn)
    fun _ => p ^ (n - 1)

private theorem depIdentity_4 (K : Type) [Field K] (l : ExplicitBoundsCarrier_3 ι φ s) :
    grpOver p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) K (X l) =
      X (FinsuppWeightTheory.numberFieldEqOne (dep := fun _ : ExplicitBoundsCarrier_3 ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [grpOver, aeval_X]
  simp only [aevalIdentity, WittVector.coeff_mk, hn, ↓reduceDIte]
  rfl

private theorem castRingHomEqMonomial (K : Type) [Field K] {α : Type} (S : Finset α)
    (m : α → ExplicitBoundsCarrier_3 ι φ s →₀ ℕ) (c : α → ℤ) :
    grpOver p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) K
            (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (depInProof_126 p hn (m a)) (Int.castRingHom K (c a)) := by
  simp only [map_sum, map_monomial]
  exact Finset.sum_congr rfl fun a _ => FinsuppWeightTheory.monomialIdentity_2 (depIdentity_4 p hn K) _ _

private theorem renameInl (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → ExplicitBoundsCarrier_3 ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  simp only [map_sum, rename_monomial]

private theorem prodDep (τ : ι → ℝ) (a : ι →₀ ℕ) :
    prodInProof p n k τ (depInProof_126 (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (explicitBounds_20 n k τ) a := by
  rw [prodInProof, finsuppIdentity_9, finsuppIdentity_6, ← finsuppIdentity_45]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [FinsuppWeightTheory.numberFieldEqOne, pow_zero, mul_one]
  rfl

end grpOver

section homogenize
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (hn : 0 < n) (τ : ι → ℝ)

omit [Fact p.Prime] in
private theorem monomialIdentity_33 (N : ℕ) (m : ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) (c : K) :
    supportMonomial_25 p K n k hn τ N (monomial m c) =
      monomial (m + Finsupp.single (inlInr_27 n hn) (N - prodInProof p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [supportMonomial_25, hc]
  · simp [supportMonomial_25, support_monomial, hc]

private theorem sumIdentity_299 (N : ℕ) {α : Type} (S : Finset α)
    (F : α → idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) :
    supportMonomial_25 p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, supportMonomial_25 p K n k hn τ N (F a) :=
  map_sum (AddMonoidHom.mk' _ (addIdentity_228 (hn := hn) (τ := τ) N)) F S

private theorem powIdentity_991 {B : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)} {E : ℕ}
    (hB : B ∈ submoduleDep p _ K (lexInProof n k τ) E) (m : ℕ) :
    supportMonomial_25 p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) =
      supportMonomial_25 p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, inlInrCApply, pow_zero]
  | succ m ih =>
    have hMatrixBound_2 := (submoduleDepIffPow _ _).1
      (by simpa only [← Nat.cast_mul] using powMemDep hB m)
    rw [pow_succ, pow_succ, ← ih, ← addEqMul_17 hMatrixBound_2 ((submoduleDepIffPow _ _).1 hB)]
    congr 1
    ring

variable (p)

private theorem grpOverIdentity_49 (U : MvPolynomial ι ℤ) :
    supportMonomial_25 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (p ^ (n - 1) * supportSup_4 (explicitBounds_20 n k τ) U)
        (grpOver p _ (ResidueGeometry.PrimeFieldClosure p)
          (map (Int.castRingHom _) (rename (Sum.inl : ι → ExplicitBoundsCarrier_3 ι φ s) U))) =
      grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) (aevalIdentity_19 (s := s) (φ := φ)
        (explicitBounds_20 n k τ) (supportSup_4 (explicitBounds_20 n k τ) U) U)) := by
  rw [renameInl, aevalIdentity_19, castRingHomEqMonomial p hn, castRingHomEqMonomial p hn, sumIdentity_299]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomialIdentity_33, prodDep, map_add, FinsuppWeightTheory.finsuppIdentity_26,
    ← mul_tsub]
  rfl

include hn in
private theorem subfieldMembership_17 (U : MvPolynomial ι ℤ) :
    grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ExplicitBoundsCarrier_3 ι φ s) U)) ∈
      addSubgroupMvPolynomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k τ (p ^ (n - 1) * supportSup_4 (explicitBounds_20 n k τ) U) := by
  rw [renameInl, castRingHomEqMonomial p hn]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change prodInProof p n k τ _ ≤ _
  rw [prodDep]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)

include hn in
private theorem grpOverMemSubmoduleDep_26 {d : ℕ} (V : MvPolynomial (ExplicitBoundsCarrier_3 ι φ s) ℤ)
    (hV : V.totalDegree ≤ d) :
    grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) V) ∈
      submoduleDep p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) 1 d := by
  have h := castRingHomEqMonomial p hn (ResidueGeometry.PrimeFieldClosure p) V.support id V.coeff
  simp only [id, ← V.as_sum] at h
  rw [h]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change asIdealEqP p 1 _ ≤ (d : ℝ)
  rw [FinsuppWeightTheory.depFinsupp (fun _ => hn)]
  have h1 : Finsupp.weight (fun _ => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hV
  exact_mod_cast h1

end homogenize

private theorem addBound_255 {c G U : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc : c = (n + 1) * k ^ 2) (hU : U ≤ c * k) :
    G * U + c * k + n * k ≤ explicitBounds_44 n k ∧ G * k + 2 * G + n * k ≤ explicitBounds_44 n k := by
  have hE : explicitBounds_44 n k = 12 * (c * k ^ 3) := by rw [explicitBounds_44, explicitBounds_26, hc]; ring
  have hk2Impl : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have hk3 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have hc2Impl : k ^ 2 ≤ c := hc ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have e1 : G * U ≤ c * k ^ 3 :=
    calc G * U ≤ k * (c * k) := Nat.mul_le_mul hG hU
      _ = c * k ^ 2 := by ring
      _ ≤ c * k ^ 3 := Nat.mul_le_mul_left _ hk3
  have e2 : c * k ≤ c * k ^ 3 := Nat.mul_le_mul_left _ (hk2Impl.trans hk3)
  have e3Impl : k ^ 2 ≤ c * k ^ 3 := hc2Impl.trans (Nat.le_mul_of_pos_right _ (pow_pos hk 3))
  have e4 : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have e5 : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem mvPolynomialInProof_556 (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} (p : ℕ) [Fact p.Prime]
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) {j : ℕ} (hj : j < s) (f : φ)
    (hu : (u j f).totalDegree ≤ k) (hg : g j f ≤ k) {A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n}
    (hA : A ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k) :
    mvPolynomialInProof_50 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ (subfieldInProof_62 p n u g j f * A) ∈
        submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (lexInProof n k τ) (explicitBounds_44 n k) ∧
      supportMonomial_18 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (explicitBounds_44 n k)
          (mvPolynomialInProof_50 (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k τ (subfieldInProof_62 p n u g j f * A)) ∈
        (Submodule.span _ {subfieldInProof_72 (s := s) p n g j f} ⊔
            Arithmetic.submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (explicitBounds_17 k) (subfieldInProof_35 (s := s) p n k τ ρ
                u)) *
          submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (2 * (explicitBounds_44 n k : ℝ)) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c, hc⟩ : ∃ c, c = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have hw : ∀ l, explicitBounds_20 n k τ l ≤ c := fun l => by
    rw [explicitBounds_20, Nat.ceil_le, hc, explicitBounds_26]
    push_cast
    nlinarith [(hτ l).2, (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2)]
  set w := explicitBounds_20 n k τ
  set U := supportSup_4 w (u j f)
  set G := g j f
  have hU : U ≤ c * k := Finset.sup_le fun a ha => by
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans hu
    calc Finsupp.weight w a ≤ Finsupp.weight (fun _ => c * 1) a :=
          finsuppBound_3 (fun l => by rw [mul_one]; exact hw l) a
      _ = c * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := finsuppIdentity_45 c _ a
      _ ≤ c * k := Nat.mul_le_mul_left _ h1
  obtain ⟨hNumIdentity, hCardEqBy_25⟩ := addBound_255 hk hnk hg hc hU
  have hGU : G * U ≤ explicitBounds_44 n k := by omega
  have hMem_22 : A ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (fun l => (w l : ℝ)) ((c : ℝ) * k) := by
    refine SupportMonomialSubsetWeightTheory.qMemDep_2 (ω' := fun _ => (c : ℝ)) (fun l => by exact_mod_cast hw l)
      le_rfl (depIffSupport.2 fun a ha => ?_)
    rw [SupportMonomialSubsetWeightTheory.mulIdentity_103]
    exact mul_le_mul_of_nonneg_left (depIffSupport.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, hHdimLe⟩ := mvPolynomialInProof_324 (s := s) (φ := φ) k τ hn hA hMem_22
  set Φ := mvPolynomialInProof_50 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ A
  set B := grpOver p _ (ResidueGeometry.PrimeFieldClosure p)
    (map (Int.castRingHom _) (rename (Sum.inl : ι → ExplicitBoundsCarrier_3 ι φ s) (u j f)))
  have hφ : mvPolynomialInProof_50 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ (subfieldInProof_62 p n u g j f * A) =
      B ^ G * Φ := by
    simp only [subfieldInProof_62, map_mul, map_pow, mvPolynomialInProof_468, B, Φ, G]
  have hLogBound_49 := subfieldMembership_17 (s := s) (φ := φ) (k := k) p hn τ (u j f)
  have hB := (submoduleDepIffPow _ _).2 hLogBound_49
  have hAddIdentity_305 : (G : ℝ) * U + c * k + n * k ≤ explicitBounds_44 n k := by exact_mod_cast hNumIdentity
  have hk0Impl : (0 : ℝ) ≤ k := k.cast_nonneg
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl) ?_ (mulMemDep (powMemDep hB G) hφA)
    linarith
  have hΦ : Φ ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (lexInProof n k τ)
      ((explicitBounds_44 n k - G * U : ℕ) : ℝ) := by
    refine SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl) ?_ hφA
    rw [Nat.cast_sub hGU]
    push_cast
    linarith
  have hbasisApply : B ^ G ∈ addSubgroupMvPolynomial_2 p (ResidueGeometry.PrimeFieldClosure p) n k τ (p ^ (n - 1) * (G * U)) :=
    (submoduleDepIffPow _ _).1 (by simpa only [← Nat.cast_mul] using powMemDep hB G)
  have hsplit := addEqMul_17 (hn := hn) hbasisApply ((submoduleDepIffPow _ _).1 hΦ)
  rw [← mul_add, Nat.add_sub_cancel' hGU] at hsplit
  rw [hφ, supportMonomial_18, hsplit, powIdentity_991 hn τ hB, grpOverIdentity_49 p hn τ]
  have hdivImpl : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  have hH := submoduleDepMembership_7 (k := k) (hn := hn) (τ := τ)
    (N := p ^ (n - 1) * (explicitBounds_44 n k - G * U)) hHdimLe
  rw [hdivImpl] at hH
  have hY := submoduleDepMembership_7 (k := k) (hn := hn) (τ := τ) (N := p ^ (n - 1) * U)
    (grpOverMemSubmoduleDep_26 p hn (rename (Sum.inl : ι → ExplicitBoundsCarrier_3 ι φ s) (u j f))
      ((totalDegree_rename_le _ _).trans hu))
  rw [hdivImpl, grpOverIdentity_49 p hn τ] at hY
  have hX : ∀ l : ExplicitBoundsCarrier_3 ι φ s, grpOver p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) (X l) ∈
      submoduleDep p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) (ResidueGeometry.PrimeFieldClosure p) 1 1 := fun l => by
    simpa using grpOverMemSubmoduleDep_26 p hn (X l) (totalDegree_X l).le
  have hrel := subfieldInProof_85 (s := s) (k := k) hn hk τ ρ u p
    (Sum.inr ((⟨j, hj⟩, f), 0))
  rw [subfieldInProof_98 hn τ ρ u p] at hrel
  have hInrIdentity_3 : mvPolynomialInProof_147 n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      aevalIdentity_19 (s := s) (φ := φ) w U (u j f) -
        X (arithmeticAllDegreesForm_6 ⟨j, hj⟩ f 0) * X (arithmeticAllDegreesForm_6 ⟨j, hj⟩ f 1) := rfl
  rw [hInrIdentity_3] at hrel
  simp only [map_sub, map_mul, map_X] at hrel
  have hOverBound : subfieldInProof_72 (s := s) p n g j f =
      grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (arithmeticAllDegreesForm_6 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ G := by
    simp only [subfieldInProof_72, inrInl_13, hj, ↓reduceDIte, map_X, G]
  rw [hOverBound]
  generalize grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _)
    (aevalIdentity_19 (s := s) (φ := φ) w U (u j f))) = Y at hY hrel ⊢
  generalize supportMonomial_25 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (p ^ (n - 1) * (explicitBounds_44 n k - G * U))
    Φ = H at hH ⊢
  have hvImpl := hX (arithmeticAllDegreesForm_6 ⟨j, hj⟩ f 0)
  have he := hX (arithmeticAllDegreesForm_6 ⟨j, hj⟩ f 1)
  generalize grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (arithmeticAllDegreesForm_6 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = v
    at hvImpl hrel ⊢
  generalize grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (arithmeticAllDegreesForm_6 (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = e
    at he hrel ⊢
  set D : ℝ := k + U + 2
  have hYEqMul : Y ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 D := SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl)
    (by simp only [D]; linarith) hY
  have hSubmoduleDepEqLeRfl : v * e ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 D := SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl)
    (by simp only [D]; linarith [(U.cast_nonneg : (0 : ℝ) ≤ U)])
    (mulMemDep hvImpl he)
  have hQ : ∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i) ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (G * D) := by
    refine Submodule.sum_mem _ fun i hi => SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl) ?_
      (mulMemDep (powMemDep hYEqMul i) (powMemDep hSubmoduleDepEqLeRfl _))
    have hi' : i + (G - 1 - i) ≤ G := by have := Finset.mem_range.1 hi; omega
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (by positivity)
  have heq : Y ^ G * H = v ^ G * (e ^ G * H) +
      (Y - v * e) * ((∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i)) * H) := by
    linear_combination (-H) * geom_sum₂_mul Y (v * e) G
  have hcs : ((explicitBounds_44 n k - G * U : ℕ) : ℝ) = explicitBounds_44 n k - (G : ℝ) * U := by
    rw [Nat.cast_sub hGU, Nat.cast_mul]
  have hAddIdentity_283 : (G : ℝ) * k + 2 * G + n * k ≤ explicitBounds_44 n k := by exact_mod_cast hCardEqBy_25
  rw [hcs] at hH
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) ?_)
  · refine SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl) ?_ (mulMemDep (powMemDep he _) hH)
    nlinarith [(G.cast_nonneg : (0 : ℝ) ≤ G), (U.cast_nonneg : (0 : ℝ) ≤ U)]
  · refine SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl) ?_ (mulMemDep hQ hH)
    simp only [D]
    linarith

end ExplicitBounds.IntegerPointReduction
