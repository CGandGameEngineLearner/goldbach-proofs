import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.ExplicitBounds2

open scoped BigOperators
noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k : ℕ} {hn : 0 < n}
  {τ : ι → ℝ}

omit [Fact p.Prime] in
private theorem prodInProof_7 (m : ℕ) :
    prodInProof (φ := φ) (s := s) p n k τ (Finsupp.single (inlInr_27 n hn) m) = m := by
  rw [prodInProof, Finsupp.weight_single]
  simp [inlInr_27, inrInl_7, inlInr_45]

omit [Fact p.Prime] in
private theorem prodIdentity_158 (a b : ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) :
    prodInProof p n k τ (a + b) = prodInProof p n k τ a + prodInProof p n k τ b :=
  map_add _ a b

omit [Fact p.Prime] in
private theorem monomialIdentity_52 (N : ℕ) (F : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n))
    {S : Finset (ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n))} (hS : F.support ⊆ S) :
    supportMonomial_25 p K n k hn τ N F = ∑ a ∈ S,
      monomial (a + Finsupp.single (inlInr_27 n hn) (N - prodInProof p n k τ a)) (F.coeff a) :=
  Finset.sum_subset hS fun a _ ha => by rw [notMem_support_iff.mp ha, monomial_zero]

omit [Fact p.Prime] in
theorem addIdentity_228 (N : ℕ) (F G : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) :
    supportMonomial_25 p K n k hn τ N (F + G) =
      supportMonomial_25 p K n k hn τ N F + supportMonomial_25 p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := fun a ha => by
    contrapose! ha
    simp_all [Finset.mem_union, not_or]
  rw [monomialIdentity_52 N _ hS,
    monomialIdentity_52 N F Finset.subset_union_left,
    monomialIdentity_52 N G Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => map_add _ _ _

omit [Fact p.Prime] in
theorem monomialIdentitySupportSmulEq (N : ℕ) (c : K) (F : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) :
    supportMonomial_25 p K n k hn τ N (c • F) = c • supportMonomial_25 p K n k hn τ N F := by
  rw [monomialIdentity_52 N _ support_smul, supportMonomial_25, Finset.smul_sum]
  simp only [coeff_smul, smul_monomial]

private def toFunMapAdd_38 (N : ℕ) :
    idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) →ₗ[K] idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) where
  toFun := supportMonomial_25 p K n k hn τ N
  map_add' := addIdentity_228 N
  map_smul' := monomialIdentitySupportSmulEq N

omit [Fact p.Prime] in
private theorem sumIdentity_299 {α : Type*} (N : ℕ) (S : Finset α)
    (f : α → idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) :
    supportMonomial_25 p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, supportMonomial_25 p K n k hn τ N (f i) :=
  map_sum (toFunMapAdd_38 (p := p) (k := k) (hn := hn) (τ := τ) N) f S

omit [Fact p.Prime] in
private theorem monomialIdentity_33 (N : ℕ) (b : ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) (c : K) :
    supportMonomial_25 p K n k hn τ N (monomial b c) =
      monomial (b + Finsupp.single (inlInr_27 n hn) (N - prodInProof p n k τ b)) c := by
  classical
  rw [monomialIdentity_52 N _ support_monomial_subset, Finset.sum_singleton]
  simp

omit [Fact p.Prime] in
private theorem restrictSupportMembership_2 (N : ℕ) (F : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n))
    {S : Set (ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n))}
    (h : ∀ a ∈ F.support,
      a + Finsupp.single (inlInr_27 n hn) (N - prodInProof p n k τ a) ∈ S) :
    supportMonomial_25 p K n k hn τ N F ∈ restrictSupport K S :=
  Submodule.sum_mem _ fun a ha => (mem_restrictSupport_iff K).mpr fun x hx => by
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact h a ha

omit [Fact p.Prime] in
private theorem prodLeN {N : ℕ}
    {F : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)} (hF : F ∈ addSubgroupMvPolynomial_2 p K n k τ N)
    {a : ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)} (ha : a ∈ F.support) :
    prodInProof p n k τ a ≤ N :=
  (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
theorem addEqMul_17 {N N' : ℕ} {F G : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)}
    (hF : F ∈ addSubgroupMvPolynomial_2 p K n k τ N) (hG : G ∈ addSubgroupMvPolynomial_2 p K n k τ N') :
    supportMonomial_25 p K n k hn τ (N + N') (F * G) =
      supportMonomial_25 p K n k hn τ N F * supportMonomial_25 p K n k hn τ N' G := by
  have hFG : F * G =
      ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [F.as_sum, G.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [hFG, monomialIdentity_52 N F subset_rfl,
    monomialIdentity_52 N' G subset_rfl, Finset.sum_mul_sum, sumIdentity_299]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [sumIdentity_299]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [monomialIdentity_33]
  have := prodLeN hF ha
  have := prodLeN hG hb
  rw [monomial_mul_monomial, prodIdentity_158,
    show N + N' - (prodInProof p n k τ a + prodInProof p n k τ b) =
      (N - prodInProof p n k τ a) + (N' - prodInProof p n k τ b) by omega,
    Finsupp.single_add, add_add_add_comm]

omit [Fact p.Prime] in
theorem inlInrCApply (N : ℕ) :
    supportMonomial_25 (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (inlInr_27 n hn) ^ N := by
  rw [← C_1, C_apply, monomialIdentity_33, X_pow_eq_monomial]
  simp [prodInProof]

omit [Fact p.Prime] in
theorem memOfPredEqProdIdentityMem {N : ℕ} {F : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)}
    (hF : F ∈ addSubgroupMvPolynomial_2 p K n k τ N) :
    supportMonomial_25 p K n k hn τ N F ∈ submoduleInProof_237 p K n k τ N := by
  refine restrictSupportMembership_2 N F fun a ha => ?_
  have := prodLeN hF ha
  simp only [Set.mem_ofPred_eq, prodIdentity_158, prodInProof_7]
  omega

private theorem finsuppEqPow_11 (ω : ExplicitBoundsCarrier_3 ι φ s → ℝ)
    (a : ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) (m : ℕ) :
    asIdealEqP p ω (a + Finsupp.single (inlInr_27 n hn) m) =
      asIdealEqP p ω a + m * (ω inrInl_7 / (p : ℝ) ^ (n - 1)) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have hRangeNotMem : natDegreeBound p (inlInr_27 (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
    simp only [natDegreeBound, inlInr_27, zero_add, pow_one, hpn]
    field_simp
  rw [asIdealEqP, asIdealEqP, map_add, Finsupp.weight_single, nsmul_eq_mul, hRangeNotMem, mul_one_div]
  rfl

theorem submoduleDepMembership_7 {N : ℕ} {F : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)} {d : ℝ}
    (hF : F ∈ submoduleDep p _ K 1 d) :
    supportMonomial_25 p K n k hn τ N F ∈ submoduleDep p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  refine restrictSupportMembership_2 N F fun a ha => ?_
  have h1 : asIdealEqP p 1 a ≤ d := (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)
  have h2 : ((N - prodInProof p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  simp only [Set.mem_ofPred_eq, finsuppEqPow_11, Pi.one_apply, mul_one_div]
  gcongr

theorem submoduleDepMemOfPredEq {N : ℕ} {F : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)}
    {d : ℝ}
    (hF : F ∈ submoduleDep p _ K (inrInProof_10 (ι := ι) (φ := φ) (s := s)) d) :
    supportMonomial_25 p K n k hn τ N F ∈ submoduleDep p _ K inrInProof_10 d := by
  refine restrictSupportMembership_2 N F fun a ha => ?_
  rw [Set.mem_ofPred_eq, finsuppEqPow_11]
  simpa [inrInProof_10, inrInl_7] using
    (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
private theorem lexIdentity_2 (l : ExplicitBoundsCarrier_3 ι φ s) :
    lexInProof n k τ l = inlInr_45 n k τ l := by
  rcases l with l | _ | _ <;> simp [lexInProof, inlInr_45]

private theorem lexEqProd (a : ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) :
    asIdealEqP p (lexInProof n k τ) a = (prodInProof p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, prodInProof, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.zero_lt_of_lt hj)]
  simp only [natDegreeBound, lexIdentity_2, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, hpn, pow_succ]
  field_simp
  push_cast
  ring

theorem submoduleDepIffPow (E : ℕ) (F : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) :
    F ∈ submoduleDep p _ K (lexInProof n k τ) E ↔ F ∈ addSubgroupMvPolynomial_2 p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hsetImpl : {a : ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) | asIdealEqP p (lexInProof n k τ) a ≤ E} =
      {a | prodInProof p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, lexEqProd, div_le_iff₀ hp, mul_comm]
    exact_mod_cast Iff.rfl
  rw [submoduleDep, addSubgroupMvPolynomial_2, hsetImpl]

omit [Fact p.Prime] in
private theorem monomialIdentity_55 (e : ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n))
    (he : e (inlInr_27 n hn) = 0) (m : ℕ) (c : K) :
    mvPolynomialPolynomial_5 K n hn (monomial (e + Finsupp.single (inlInr_27 n hn) m) c) = monomial e c := by
  have h1 : mvPolynomialPolynomial_5 K n hn (X (inlInr_27 (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by
    simp [mvPolynomialPolynomial_5]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one, mvPolynomialPolynomial_5, aeval_monomial,
    monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v hvImpl => ?_
  have : v ≠ inlInr_27 n hn := by rintro rfl; exact Finsupp.mem_support_iff.mp hvImpl he
  simp [this]

omit [Fact p.Prime] in
theorem gIdentity_33 {N : ℕ} {G : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)}
    (hG : G ∈ submoduleInProof_237 p K n k τ N) :
    supportMonomial_25 p K n k hn τ N (mvPolynomialPolynomial_5 K n hn G) = G := by
  classical
  conv_rhs => rw [G.as_sum]
  conv_lhs => rw [G.as_sum, map_sum, sumIdentity_299]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hw : prodInProof p n k τ b = N :=
    (mem_restrictSupport_iff K).mp hG (Finset.mem_coe.mpr hb)
  have hsplit := Finsupp.erase_add_single (inlInr_27 n hn) b
  rw [← hsplit, prodIdentity_158, prodInProof_7] at hw
  conv_lhs => rw [← hsplit]
  rw [monomialIdentity_55 _ Finsupp.erase_same, monomialIdentity_33,
    show N - prodInProof p n k τ (b.erase (inlInr_27 n hn)) = b (inlInr_27 n hn) by omega,
    hsplit]

end

end ExplicitBounds.IntegerPointReduction
