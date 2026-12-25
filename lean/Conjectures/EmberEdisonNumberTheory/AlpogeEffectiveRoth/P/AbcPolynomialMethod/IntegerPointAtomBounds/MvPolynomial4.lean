import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.ExplicitBounds2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

open scoped BigOperators
noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem powEqFinsupp_2 {σ : Type} (c : σ → ℕ) (a : ProjectiveVarietiesCondition (fun _ : σ => n)) :
    asIdealEqP p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : elimInr (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [asIdealEqP]
  | add a b ha hb =>
    simp only [asIdealEqP, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [asIdealEqP, Finsupp.weight_single, natDegreeBound, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

private theorem qMemSubmoduleDep_14 {σ : Type} (c : σ → ℕ) {x : ℤ}
    {Q : idealMvPowerSeries K (fun _ : σ => n)}
    (h : Q ∈ (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ submoduleDep p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine depIffSupport.2 fun a ha => ?_
  have h1 := WittVectorDegrees.mvPolynomialIffSupport.1 h a ha
  rw [WittVectorDegrees.finsuppIdentity_2] at h1
  have h2 : ((Finsupp.weight (fun v : elimInr (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) : ℝ)
      ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), powEqFinsupp_2]
  exact mul_le_mul_of_nonneg_right h2 hp.le

private theorem finsuppIdentity_44 {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_add_distrib, Finset.mul_sum, mul_add,
    mul_left_comm]

private theorem finsuppIdentity_122 {σ : Type} (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (Finsupp.single w (1 : ℤ)) a = a w := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finsupp.mem_support_iff]
  split_ifs with h <;> simp_all

variable {ι φ : Type} {s : ℕ}

private def inrInProof_31 : ExplicitBoundsCarrier_3 ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

private theorem wittVectorCastRingHom (u : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    WittVectorDegrees.AnalyticAtCondition (p := p) (WittVectorDegrees.mvPolynomialInProof_14 K u) 0 m
      (c : WittVector p (idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n))) := fun j _ => by
  have e : (c : WittVector p (idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
    ← map_intCast (C : K →+* idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n))]
  exact WittVectorDegrees.mvPolynomialMembership u _

omit [Fact p.Prime] in
private theorem aevalIdentityGtInl (u : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) γ m (aevalIdentity p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) K (Sum.inl l)) :=
  fun j _ => by
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs with hj
  · exact WittVectorDegrees.monotoneMvPolynomial u (h j hj) (WittVectorDegrees.mvPolynomialMembership_2 u _)
  · exact zero_mem _

omit [Fact p.Prime] in
private theorem mvPolynomialInProof_764 (u : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(inrInl_7, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) γ m (wittVector_53 (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [wittVector_53, WittVector.coeff_mk]
  split_ifs with hj
  · exact WittVectorDegrees.monotoneMvPolynomial u (h j hj) (WittVectorDegrees.mvPolynomialMembership_2 u _)
  · exact zero_mem _

private theorem mvPolynomialHi (u : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) → ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (m j : ℕ)
    (hν : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) γ j (wittVector_53 (ι := ι) (φ := φ) (s := s) p K n)) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) (((n : ℤ) - 1) * γ) j
      (wittVector_48 (ι := ι) (φ := φ) (s := s) p K n m) := by
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((wittVectorCastRingHom u j _).mul (hν.pow i)).of_eqImpl (zero_add _)).mono (WittVectorDegrees.monotoneMvPolynomial u)
    (mul_le_mul_of_nonneg_right hi' hγ)

private theorem aevalIdentityInl_9
    (u : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) → ℤ) (integerInProof_31 : ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (l : ι) (m j : ℕ)
    (hx : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) integerInProof_31 j (aevalIdentity p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) K (Sum.inl l)))
    (hν : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) γ j (wittVector_53 (ι := ι) (φ := φ) (s := s) p K n)) :
    (aevalIdentity p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) K (Sum.inl l) * wittVector_48 p K n m).coeff j ∈
      (WittVectorDegrees.mvPolynomialInProof_14 K u).F ((integerInProof_31 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (mvPolynomialHi u hγ m j hν)) j le_rfl

private theorem mvPolynomialInProof_844 (k : ℕ) (τ : ι → ℝ)
    (u : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) → ℤ) (G : elimInr (fun _ : ι => n) → ℤ)
    (hG : ∀ v : elimInr (fun _ : ι => n), (aevalIdentity p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_48 p K n (explicitBounds_20 n k τ v.1.1)).coeff v.1.2 ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (G v))
    (a : ProjectiveVarietiesCondition (fun _ : ι => n)) (c : K) :
    mvPolynomialInProof_50 (s := s) (φ := φ) p K n k τ (monomial a c) ∈
      (WittVectorDegrees.mvPolynomialInProof_14 K u).F (Finsupp.weight G a) := by
  have hC : ∀ c : K, algebraMap K (idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) c ∈
      (WittVectorDegrees.mvPolynomialInProof_14 K u).F 0 := fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact WittVectorDegrees.mvPolynomialMembership u c
  exact WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport (WittVectorDegrees.mvPolynomialInProof_14 K u) (WittVectorDegrees.monotoneMvPolynomial u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

private theorem mvPolynomialInProof_983 (k : ℕ) (τ : ι → ℝ)
    (u : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(inrInl_7, j), hj.2⟩ ≤ 0) (P : idealMvPowerSeries K (fun _ : ι => n)) :
    mvPolynomialInProof_50 (s := s) (φ := φ) p K n k τ P ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have h := mvPolynomialInProof_844 (p := p) (K := K) k τ u (fun _ => 0) (fun v =>
    WittVectorDegrees.monotoneMvPolynomial u (le_of_eq (by simp))
      (aevalIdentityInl_9 u 0 le_rfl v.1.1 _ v.1.2
        (aevalIdentityGtInl u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (mvPolynomialInProof_764 u 0 (fun j hj => (hν j hj).trans (by simp)) _))) a (P.coeff a)
  rwa [show Finsupp.weight (fun _ : elimInr (fun _ : ι => n) => (0 : ℤ)) a = 0 by
    simp [Finsupp.weight_apply]] at h

private theorem mvPolynomialInProof_936 (k : ℕ) (τ : ι → ℝ) (padicIntDistinct : ExplicitBoundsCarrier_3 ι φ s → ℕ)
    (c : ι → ℕ) (g : ℕ) (hc : ∀ l, padicIntDistinct (Sum.inl l) ≤ c l) (hg : padicIntDistinct inrInl_7 ≤ g)
    (a : ProjectiveVarietiesCondition (fun _ : ι => n)) (c₀ : K) :
    mvPolynomialInProof_50 (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ submoduleDep p _ K (fun l => (padicIntDistinct l : ℝ))
      (asIdealEqP p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * asIdealEqP p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) → ℤ := fun v => ((padicIntDistinct v.1.1 * p ^ v.1.2 : ℕ) : ℤ)
    with hu
  have hG : ∀ v : elimInr (fun _ : ι => n),
      (aevalIdentity p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) K (Sum.inl v.1.1) *
        wittVector_48 p K n (explicitBounds_20 n k τ v.1.1)).coeff v.1.2 ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F
        (((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) + ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) := fun v =>
    WittVectorDegrees.monotoneMvPolynomial u (le_of_eq (by push_cast; ring))
      (aevalIdentityInl_9 u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (aevalIdentityGtInl u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (mvPolynomialInProof_764 u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := qMemSubmoduleDep_14 padicIntDistinct (mvPolynomialInProof_844 k τ u _ hG a c₀)
  rw [finsuppIdentity_44, WittVectorDegrees.finsuppIdentity_2, WittVectorDegrees.finsuppIdentity_2] at h
  refine depIffSupport.2 fun b hb => (depIffSupport.1 h b hb).trans (le_of_eq ?_)
  have subalgebraInProof_29 := powEqFinsupp_2 (p := p) c a
  have AevalCondition_6 := powEqFinsupp_2 (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -subalgebraInProof_29 - ((n : ℝ) - 1) * AevalCondition_6

private theorem coeffWittVector_2 (hn : 0 < n) (m : ℕ) :
    (wittVector_48 (ι := ι) (φ := φ) (s := s) p K n m).coeff 0 = 1 := by
  have hν : WittVector.constantCoeff (wittVector_53 (ι := ι) (φ := φ) (s := s) p K n) = 0 := by
    simp [wittVector_53]
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  rw [← WittVector.constantCoeff_apply, wittVector_48, map_sum, Finset.sum_range_succ']
  simp [-WittVector.constantCoeff_apply, hν]

private theorem mvPolynomialInProof_854 (k : ℕ) (τ : ι → ℝ) :
    (mvPolynomialInProof_50 (s := s) (φ := φ) p K n k τ).comp (grpOver p (fun _ : ι => n) K) =
      (grpOver p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : mvPolynomialInProof_50 (s := s) (φ := φ) p K n k τ ((aevalIdentity p (fun _ : ι => n) K l).coeff 0) =
      (aevalIdentity p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) K (Sum.inl l)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ (σ : Type) (l : σ), (aevalIdentity p (fun _ : σ => 0) K l).coeff 0 = 0 := by
        simp [aevalIdentity]
      rw [h0, h0, map_zero]
    · calc mvPolynomialInProof_50 (s := s) (φ := φ) p K n k τ ((aevalIdentity p (fun _ : ι => n) K l).coeff 0)
          _ = mvPolynomialInProof_50 (s := s) (φ := φ) p K n k τ (X ⟨(l, 0), hn⟩) := by
            rw [show (aevalIdentity p (fun _ : ι => n) K l).coeff 0 = X ⟨(l, 0), hn⟩ by simp [aevalIdentity, hn]]
          _ = (aevalIdentity p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) K (Sum.inl l) *
              wittVector_48 p K n (explicitBounds_20 n k τ l)).coeff 0 := by
            exact aeval_X _ _
          _ = _ := by rw [WittVector.mul_coeff_zero, coeffWittVector_2 hn, mul_one]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow, e]

end

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (k : ℕ)
  (τ : ι → ℝ)

theorem mvPolynomialInProof_958 (hn : 0 < n) (P : idealMvPowerSeries K (fun _ : ι => n)) :
    mvPolynomialInProof_50 (s := s) (φ := φ) p K n k τ P ∈
      restrictSupport K {a | a (inlInr_27 n hn) = 0} := by
  have h := mvPolynomialInProof_983 (s := s) (φ := φ) (p := p) (K := K) k τ
    (Finsupp.single (inlInr_27 n hn) 1)
    (fun l j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) => v.1.1) h) Sum.inl_ne_inr).le)
    (fun j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) => v.1.2) h) hj.1.ne').le) P
  refine (mem_restrictSupport_iff K).2 fun b hb => ?_
  have h1 := WittVectorDegrees.mvPolynomialIffSupport.1 h b hb
  rw [finsuppIdentity_122] at h1
  change b (inlInr_27 n hn) = 0
  omega

theorem mvPolynomialInProof_493 (P : idealMvPowerSeries K (fun _ : ι => n)) :
    mvPolynomialInProof_50 (s := s) (φ := φ) p K n k τ P ∈ submoduleDep p _ K inrInProof_10 0 := by
  have h := qMemSubmoduleDep_14 (p := p) inrInProof_31
    (mvPolynomialInProof_983 (s := s) (φ := φ) (p := p) (K := K) k τ _
      (fun l j hj => by simp [inrInProof_31])
      (fun j hj => by simp [inrInProof_31, inrInl_7]) P)
  have hω : ∀ l, inrInProof_10 (ι := ι) (φ := φ) (s := s) l ≤ (inrInProof_31 l : ℝ) := by
    rintro (l | _ | _) <;> simp [inrInProof_10, inrInProof_31]
  exact depIffSupport.2 fun b hb => (supportIdentitySumLeSumLe hω b).trans ((depIffSupport.1 h b hb).trans (by simp))

theorem mvPolynomialInProof_324 {P : idealMvPowerSeries K (fun _ : ι => n)} {d e : ℝ} (hn : 0 < n)
    (hd : P ∈ submoduleDep p _ K 1 d) (he : P ∈ submoduleDep p _ K (fun l => (explicitBounds_20 n k τ l : ℝ)) e) :
    mvPolynomialInProof_50 (s := s) (φ := φ) p K n k τ P ∈ submoduleDep p _ K (lexInProof n k τ) (e + (n - 1) * d) ∧
      mvPolynomialInProof_50 (s := s) (φ := φ) p K n k τ P ∈ submoduleDep p _ K 1 (n * d) := by
  rw [P.as_sum, map_sum]
  constructor
  · refine sum_mem fun a ha => ?_
    have h := mvPolynomialInProof_936 (s := s) (φ := φ) (p := p) (K := K) k τ
      (inlInr_45 n k τ) (explicitBounds_20 n k τ) 1 (fun l => le_rfl)
      (by simp [inlInr_45, inrInl_7]) a (P.coeff a)
    rw [Nat.cast_one] at h
    have hn1 : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hn)
    have hω : ∀ l, lexInProof (ι := ι) (φ := φ) (s := s) n k τ l ≤
        (inlInr_45 n k τ l : ℝ) := by
      rintro (l | _ | _) <;> simp [lexInProof, inlInr_45]
    refine depIffSupport.2 fun b hb => (supportIdentitySumLeSumLe hω b).trans ((depIffSupport.1 h b hb).trans ?_)
    exact add_le_add (depIffSupport.1 he a ha) (mul_le_mul_of_nonneg_left (depIffSupport.1 hd a ha) hn1)
  · refine sum_mem fun a ha => ?_
    have h := mvPolynomialInProof_936 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun _ => 1) (fun _ => 1) 1 (fun l => le_rfl) le_rfl a (P.coeff a)
    rw [Nat.cast_one] at h
    refine depIffSupport.2 fun b hb => (depIffSupport.1 h b hb).trans ?_
    calc asIdealEqP p 1 a + ((n : ℝ) - 1) * asIdealEqP p 1 a = n * asIdealEqP p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (depIffSupport.1 hd a ha) n.cast_nonneg

theorem mvPolynomialInProof_468 (U : MvPolynomial ι ℤ) :
    mvPolynomialInProof_50 (s := s) (φ := φ) p K n k τ (grpOver p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
      grpOver p _ K (MvPolynomial.map (Int.castRingHom K)
        (rename (Sum.inl : ι → ExplicitBoundsCarrier_3 ι φ s) U)) := by
  rw [map_rename]
  exact AlgHom.congr_fun (mvPolynomialInProof_854 k τ) _

end

end ExplicitBounds.IntegerPointReduction
