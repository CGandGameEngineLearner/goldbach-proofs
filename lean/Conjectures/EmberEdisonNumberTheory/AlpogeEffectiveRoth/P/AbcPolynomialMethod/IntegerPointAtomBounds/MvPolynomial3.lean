import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.GIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomial4
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.InlCoeff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.Subfield3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.ValueEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {τ : ι → ℝ}

private theorem depBound {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ} (h : x ≤ y) :
    submoduleDep p dep K ω x ≤ submoduleDep p dep K ω y :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

omit [Fact p.Prime] in
private theorem zMembership_24 {L A : Type} [CommRing A] [Algebra K A]
    (ψ : MvPolynomial L K →ₐ[K] A) {Z : Submodule K A} {B : MvPolynomial L K}
    (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  rw [← mul_one (B.coeff a), ← smul_eq_mul, ← smul_monomial, map_smul]
  exact Z.smul_mem _ (h a ha)

private theorem powIdentity_602 {L : Type} (v : elimInr fun _ : L => m + 1) :
    natDegreeBound p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [natDegreeBound]
  field_simp
  ring

private theorem powIdentity_1147 {L : Type} (v : elimInr fun _ : L => m + 1) :
    natDegreeBound p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m :=
  eq_div_of_mul_eq (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m).ne' (powIdentity_602 v)

omit [Fact p.Prime] in
private theorem mulIdentity_103 {L : Type} {dep : L → ℕ} (c : ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (fun _ => c) a = c * asIdealEqP p 1 a := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem lexEqProd_2 (a : ProjectiveVarietiesCondition fun _ : ExplicitBoundsCarrier_3 ι φ s => m + 1) :
    asIdealEqP p (lexInProof (m + 1) k τ) a * (p : ℝ) ^ m = prodInProof p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [asIdealEqP, prodInProof]
  | add a b ha hb => rw [mLeAdd, add_mul, ha, hb, prodInProof, prodInProof,
      prodInProof, map_add, Nat.cast_add]
  | single v c =>
    have e : lexInProof (m + 1) k τ v.1.1 = inlInr_45 (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [lexInProof, inlInr_45]
    rw [SigDepTheory.finsuppEqMul, prodInProof, Finsupp.weight_single, mul_assoc, mul_assoc,
      powIdentity_602, e, smul_eq_mul]
    push_cast
    rfl

private theorem addIffSubmoduleDep {N : ℕ} {F : idealMvPowerSeries K fun _ : ExplicitBoundsCarrier_3 ι φ s => m + 1} :
    F ∈ addSubgroupMvPolynomial_2 p K (m + 1) k τ N ↔ F ∈ submoduleDep p _ K (lexInProof (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  change prodInProof p (m + 1) k τ a ≤ N ↔ asIdealEqP p _ a ≤ _
  rw [le_div_iff₀ hp, lexEqProd_2, Nat.cast_le]

omit [Fact p.Prime] in
private theorem succPosMemAdd_2 {N : ℕ} {T : idealMvPowerSeries K fun _ : ExplicitBoundsCarrier_3 ι φ s => m + 1}
    (h : T ∈ submoduleInProof_237 p K (m + 1) k τ N) :
    mvPolynomialPolynomial_5 K (m + 1) m.succ_pos T ∈ addSubgroupMvPolynomial_2 p K (m + 1) k τ N := by
  classical
  have key := (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => m + 1) =>
      ((inlInr_45 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).mvPolynomialEqAlgebraMap_2 (WittVectorDegrees.mvPolynomialMembership _)
    (fun v => ((inlInr_45 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => mvPolynomialPolynomial_5 K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [mvPolynomialPolynomial_5, aeval_X]
      split_ifs
      · exact WittVectorDegrees.monotoneMvPolynomial _ (Int.natCast_nonneg _) (WittVectorDegrees.MulCompatibleAddSubgroups.one _)
      · exact WittVectorDegrees.mvPolynomialMembership_2 _ v)
    fun a ha => by rw [WittVectorDegrees.finsuppIdentity_2]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => mvPolynomialPolynomial_5 K (m + 1) m.succ_pos (X v)) T =
      mvPolynomialPolynomial_5 K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := WittVectorDegrees.mvPolynomialIffSupport.1 (e ▸ key) a ha
  rw [WittVectorDegrees.finsuppIdentity_2] at this
  exact Int.ofNat_le.1 this

private theorem powBoundInProof_445 (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    explicitBounds_20 n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [explicitBounds_20, Nat.ceil_le, explicitBounds_26]
  push_cast
  nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

private theorem totalDegreeBound_14 {L : Type} (w : L → ℕ) (U : MvPolynomial L ℤ) (B : ℕ)
    (hw : ∀ l, w l ≤ B) : supportSup_4 w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a = ∑ l ∈ a.support, a l * w l := by
        simp [Finsupp.weight_apply, Finsupp.sum]
    _ ≤ ∑ l ∈ a.support, a l * B := Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ (hw l)
    _ = (∑ l ∈ a.support, a l) * B := (Finset.sum_mul ..).symm
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private def elimInProof_82 (κ : Type) : κ ⊕ κ → ℝ := Sum.elim (fun _ => 0) fun _ => 1

private def aevalIdentityInl_10 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (κ : Type) :
    Pt p κ (idealMvPowerSeries K fun _ : κ ⊕ κ => m + 1) :=
  fun i => aevalIdentity p _ K (.inl i) * aevalIdentity p _ K (.inr i)

private theorem isWeightedHomogeneousGtCoeff (ω : κ ⊕ κ → ℝ) (i : κ) {j : ℕ}
    (hj : j < m + 1) :
    IsWeightedHomogeneous (fun v : elimInr (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * natDegreeBound p v)
      ((aevalIdentityInl_10 p K m κ i).coeff j)
      ((ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m)) := by
  classical
  have hf : ∀ (b : Fin 2) (t : ℕ) (ht : t < m + 1),
      Function.uncurry ![(aevalIdentity p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
        (aevalIdentity p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] (b, t) =
        X (⟨(![Sum.inl i, Sum.inr i] b, t), ht⟩ : elimInr fun _ : κ ⊕ κ => m + 1) := by
    intro b t ht
    fin_cases b <;> simp [aevalIdentity, Nat.lt_succ_iff.1 ht] <;> rfl
  rw [aevalIdentityInl_10, WittVector.mul_coeff, WittVector.peval, aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hw := fun b => ExplicitBounds.valueEqZero_715 p j hd b
  have hle : ∀ x ∈ d.support, x.2 ≤ j := fun x hx =>
    not_lt.1 fun h => Finsupp.mem_support_iff.1 hx ((hw x.1).2 x.2 h)
  have hsum : ∀ b : Fin 2, ∑ t ∈ Finset.range (j + 1),
      d (b, t) • (ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ t / (p : ℝ) ^ m)) =
        ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := fun b => by
    have h := congrArg (Nat.cast : ℕ → ℝ) (hw b).1
    push_cast at h
    rw [← h, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [nsmul_eq_mul]; ring
  have key : ∑ x ∈ d.support,
      d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)) =
        (ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := by
    rw [Finset.sum_subset (s₂ := Finset.univ ×ˢ Finset.range (j + 1))
      (fun x hx => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
        (Nat.lt_succ_of_le (hle x hx))⟩)
      (fun x _ hx => by rw [Finsupp.notMem_support_iff.1 hx, zero_smul]),
      Finset.sum_product, Fin.sum_univ_two, hsum, hsum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h := (isWeightedHomogeneous_C (fun v : elimInr (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * natDegreeBound p v)
    (((WittVector.wittMul p j).coeff d : ℤ) : K)).mul
      (IsWeightedHomogeneous.prod d.support (fun x => Function.uncurry
        ![(aevalIdentity p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
          (aevalIdentity p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] x ^ d x)
        (fun x => d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)))
        fun x hx => by
        obtain ⟨b, t⟩ := x
        rw [hf b t ((hle _ hx).trans_lt hj)]
        have := (isWeightedHomogeneous_X K (fun v : elimInr (fun _ : κ ⊕ κ => m + 1) =>
          ω v.1.1 * natDegreeBound p v) ⟨(![Sum.inl i, Sum.inr i] b, t), (hle _ hx).trans_lt hj⟩).pow (d (b, t))
        convert this using 2
        · rfl
        · exact congrArg (HMul.hMul _) (powIdentity_1147 (p := p) (⟨(![Sum.inl i, Sum.inr i] b, t),
            (hle _ hx).trans_lt hj⟩ : elimInr fun _ : κ ⊕ κ => m + 1)).symm)
  rw [zero_add, key, map_intCast] at h
  rwa [eq_intCast]

private theorem isWeightedHomogeneousGtMonomial_2 (ω : κ ⊕ κ → ℝ)
    (a : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    IsWeightedHomogeneous (fun v : elimInr (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * natDegreeBound p v)
      (ev K _ (aevalIdentityInl_10 p K m κ) (monomial a 1))
      (asIdealEqP p (fun i => ω (.inl i) + ω (.inr i)) a) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod]
  simp only [map_pow, depEqCoeff]
  convert IsWeightedHomogeneous.prod a.support _ _ fun v _ =>
    (isWeightedHomogeneousGtCoeff (K := K) ω v.1.1 v.2).pow (a v) using 1
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, powIdentity_1147]

private theorem elimEqSuccPos {b : Pt p κ (idealMvPowerSeries K fun _ : ExplicitBoundsCarrier_3 ι φ s => m + 1)}
    {r : Pt p (ExplicitBoundsCarrier_4 κ φ s) (idealMvPowerSeries K fun _ : ExplicitBoundsCarrier_3 ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ}
    (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ addSubgroupMvPolynomial_2 p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => m + 1) |
        ∀ v, a v ≠ 0 → v.1.1 = inrInl_7 ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ submoduleInProof_237 p K (m + 1) k τ (e i * p ^ j))
    (a : ProjectiveVarietiesCondition fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : idealMvPowerSeries K fun _ : ExplicitBoundsCarrier_3 ι φ s => m + 1)
      (a' : ProjectiveVarietiesCondition fun _ : ExplicitBoundsCarrier_4 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i =>
          WittVector.map (mvPolynomialPolynomial_5 K (m + 1) m.succ_pos).toRingHom (r (.inl i)))
          (monomial a 1) =
        mvPolynomialPolynomial_5 K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ submoduleInProof_237 p K (m + 1) k τ N ∧
      asIdealEqP p 1 a' = asIdealEqP p (elimInProof_82 κ) a ∧ (N : ℝ) ≤ c * asIdealEqP p 1 a * (p : ℝ) ^ m ∧
      β ∈ submoduleDep p _ K (lexInProof (m + 1) k τ) (m * asIdealEqP p 1 a) ∧
      β ∈ submoduleDep p _ K 1 (m * asIdealEqP p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : ExplicitBoundsCarrier_3 ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : idealMvPowerSeries K fun _ : ExplicitBoundsCarrier_3 ι φ s => m + 1) ∈ submoduleDep p _ K ω x := fun ω x hx => by
    have h := powMemDep (Q := (0 : idealMvPowerSeries K fun _ : ExplicitBoundsCarrier_3 ι φ s => m + 1)) (γ := x) (p := p)
      (ω := ω) (Submodule.zero_mem _) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    exact depBound hx h
  have one' : ev K (fun _ : ExplicitBoundsCarrier_4 κ φ s => m + 1) r (monomial 0 1) ∈
      submoduleInProof_237 p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure
      (Set.range fun v => (Finsupp.single v 1 : ProjectiveVarietiesCondition fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [asIdealEqP], by simp [asIdealEqP], one _ (by simp [asIdealEqP]),
      one _ (by simp [asIdealEqP])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, e3Impl, e4, e5, e6⟩ := hx
    obtain ⟨N', β', a'', f1, f2, f3Impl, f4, f5, pairIdentity_2⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ),
        (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, hvImpl, rfl⟩ := supportEqAdd hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 hvImpl))
    · rw [mLeAdd, mLeAdd, e3Impl, f3Impl]
    · rw [mLeAdd, Nat.cast_add]
      linarith
    · rw [mLeAdd, mul_add]
      exact mulMemDep e5 f5
    · rw [mLeAdd, mul_add]
      exact mulMemDep e6 pairIdentity_2
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := powIdentity_602 (p := p) v
    have h0 := (valuePos_16 (p := p) v).le
    simp only [SigDepTheory.finsuppEqMul v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : idealMvPowerSeries K fun _ : κ ⊕ κ => m + 1) = X v from rfl, depEqCoeff]
    generalize hvImpl : natDegreeBound p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := addIffSubmoduleDep.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [asIdealEqP, elimInProof_82],
        by rw [Nat.cast_zero]; positivity, h1,
        depIffSupport.2 fun z hz => le_trans (le_of_eq ?_) (depIffSupport.1 h1 z hz)⟩
      simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : elimInr fun _ : ExplicitBoundsCarrier_4 κ φ s => m + 1, w.1 = (.inl i, j) :=
        ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have vAddRingChar : ev K (fun _ : ExplicitBoundsCarrier_4 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : idealMvPowerSeries K fun _ : ExplicitBoundsCarrier_4 κ φ s => m + 1) =
          X w from rfl, depEqCoeff, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [vAddRingChar, mul_one]; rfl, vAddRingChar ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [SigDepTheory.finsuppEqMul, ← hvImpl]
        simp [elimInProof_82, natDegreeBound, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)

end

theorem mvPolynomialInProof_563 (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k) {c : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n}
    (hc : c ∈ Arithmetic.submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_51 p n ρ)) {A : idealMvPowerSeries
      (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n}
    (hA : A ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k) :
    mvPolynomialInProof_50 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ (c * A) ∈
        submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (lexInProof n k τ) (explicitBounds_44 n k) ∧
      supportMonomial_18 p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (explicitBounds_44 n k)
          (mvPolynomialInProof_50 (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k τ (c * A)) ∈
        Arithmetic.submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n (explicitBounds_17 k) (subfieldInProof_35 (s := s) p n k τ ρ u) *
          submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (2 * (explicitBounds_44 n k : ℝ)) := by
  classical
  obtain ⟨B, hB, rfl⟩ := hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hκ := fun l => powBoundInProof_445 (m + 1) k τ l (hτ l).2
  have hSubmoduleDepEqBy : A ∈ submoduleDep p _ _ (fun l => (explicitBounds_20 (m + 1) k τ l : ℝ))
      (((m + 1 + 1) * k ^ 2 : ℕ) * k) := depIffSupport.2 fun a ha =>
    (supportIdentitySumLeSumLe (fun l => Nat.cast_le.2 (hκ l)) a).trans <| by
      rw [mulIdentity_103]
      exact mul_le_mul_of_nonneg_left (depIffSupport.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨dA, hHasFDerivAtContinuousLinear⟩ := mvPolynomialInProof_324 (s := s) (φ := φ) k τ (hn := hn) (hd := hA) (he := hSubmoduleDepEqBy)
  have fac := elimEqSuccPos (r := subfieldInProof_35 (s := s) p (m + 1) k τ ρ u)
    (b := fun i => wittVector_48 p _ (m + 1) (supportSup_4 (explicitBounds_20 (m + 1) k τ) (ρ i)))
    (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (totalDegreeBound_14 _ (ρ i) _ hκ).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i j hj => coeffRestrictSupport _ (m + 1) k τ _ hj)
    (fun i j hj => inlCoeff_3 (m + 1) k τ ρ u i hj)
  have logBound : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤
      explicitBounds_44 (m + 1) k := by
    have finrankEqSubmodule : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := finrankEqSubmodule 4 (by norm_num)
    have h3 := finrankEqSubmodule 3 (by norm_num)
    have h4 := finrankEqSubmodule 1 (by norm_num)
    rw [explicitBounds_44, explicitBounds_26]
    nlinarith
  have factorialBound : k ≤ explicitBounds_17 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [explicitBounds_17]
    omega
  have hAddIdentity_346 := fun i j (hj : j < m + 1) =>
    wittVectorMvPolynomial_6 (s := s) (φ := φ) (p := p) k τ ρ i hj
  have hAddIdentity_212 := fun i j (hj : j < m + 1) =>
    subfieldInProof_96 (s := s) (p := p) k τ ρ hn u i hj
  generalize mvPolynomialInProof_50 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) (m + 1) k τ = Φ at dA hHasFDerivAtContinuousLinear hAddIdentity_346 ⊢
  generalize hz : (Sum.elim (fun i => wittVector_48 (ι := ι) (φ := φ) (s := s) p
    (ResidueGeometry.PrimeFieldClosure p) (m + 1) (supportSup_4 (explicitBounds_20 (m + 1) k τ) (ρ i))) fun i =>
      WittVector.map (mvPolynomialPolynomial_5 (ResidueGeometry.PrimeFieldClosure p) (m + 1) m.succ_pos).toRingHom
        (subfieldInProof_35 (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ.comp (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => m + 1) (subfieldInProof_51 p (m + 1) ρ)) =
      (ev (ResidueGeometry.PrimeFieldClosure p) _ z).comp (ev _ _ (aevalIdentityInl_10 p (ResidueGeometry.PrimeFieldClosure p) m κ)) := by
    refine AlgHom.ext fun Q => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, subfieldIdentity, subfieldIdentity]
    refine DFunLike.congr_fun (evalIdentity_5 fun i => ?_) Q
    have t := fun y => wittVectorIdentity_2 (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WittVectorDegrees.wittVectorIffCoeff.2 fun j hj => hAddIdentity_346 i j (Nat.lt_succ_of_le hj)
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (inrInl_34 p (ResidueGeometry.PrimeFieldClosure p) (m + 1)) (aevalIdentity_19 (s := s)
          (explicitBounds_20 (m + 1) k τ) (supportSup_4 (explicitBounds_20 (m + 1) k τ) (ρ i)) (ρ i))) :=
      WittVectorDegrees.wittVectorIffCoeff.2 fun j hj => by rw [← hz]; exact hAddIdentity_212 i j (Nat.lt_succ_of_le hj)
    refine t1.trans ?_
    simp only [Pt.map, aevalIdentityInl_10] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p)
      fun _ : ExplicitBoundsCarrier_3 ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ submoduleDep p _ _ (lexInProof (m + 1) k τ) (explicitBounds_44 (m + 1) k) ∧
        supportMonomial_18 p _ (m + 1) k hn τ (explicitBounds_44 (m + 1) k) (X * Φ A) ∈
          Arithmetic.submoduleInProof_15 p _ (m + 1) (explicitBounds_17 k) (subfieldInProof_35 (s := s) p (m + 1) k τ ρ u) *
            submoduleDep p _ _ 1 (2 * (explicitBounds_44 (m + 1) k : ℝ)) :=
    ⟨(submoduleDep p _ _ (lexInProof (m + 1) k τ) (explicitBounds_44 (m + 1) k) ⊓
      (Arithmetic.submoduleInProof_15 p _ (m + 1) (explicitBounds_17 k) (subfieldInProof_35 (s := s) p (m + 1) k τ ρ u) *
        submoduleDep p _ _ 1 (2 * (explicitBounds_44 (m + 1) k : ℝ))).comap
      ({ toFun := supportMonomial_18 p _ (m + 1) k hn τ (explicitBounds_44 (m + 1) k)
         map_add' := addIdentity_228 _
         map_smul' := monomialIdentitySupportSmulEq _ } : _ →ₗ[ResidueGeometry.PrimeFieldClosure p] _)).comap
        (LinearMap.mulRight _ (Φ A)),
      fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← hZImpl, ← AlgHom.comp_apply, e]
  refine zMembership_24 _ fun a ha => ?_
  rw [AlgHom.comp_apply]
  refine zMembership_24 _ fun b hb => ?_
  have lo : asIdealEqP p (elimInProof_82 κ) b = asIdealEqP p 1 a :=
    (isWeightedHomogeneousGtMonomial_2 _ a (mem_support_iff.1 hb)).trans
      (by simp [elimInProof_82, mulIdentity_103])
  have hi : asIdealEqP p 1 b = 2 * asIdealEqP p 1 a :=
    (isWeightedHomogeneousGtMonomial_2 1 a (mem_support_iff.1 hb)).trans
      (by rw [← mulIdentity_103]; norm_num)
  have ha1Impl := depIffSupport_3.1 hB.1 a ha
  have hak := depIffSupport.1 hB.2 a ha
  obtain ⟨N, β, a', e1, e2, e3Impl, e4, e5, e6⟩ := fac b
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * (2 * (k : ℝ)) := by
    rw [div_le_iff₀ hp]
    refine e4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      hp.le)
    linarith
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have n2Impl : (m : ℝ) * asIdealEqP p 1 b ≤ m * (2 * k) := mul_le_mul_of_nonneg_left (by linarith) m0
  have scInProof_2 := (Nat.cast_le (α := ℝ)).2 logBound
  have q1Impl : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have q2Impl : (0 : ℝ) ≤ (m + 1) * k := by positivity
  push_cast at n1 scInProof_2 dA hHasFDerivAtContinuousLinear
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * explicitBounds_44 (m + 1) k = N + N' :=
    Nat.exists_eq_add_of_le (by
      have : (N : ℝ) ≤ explicitBounds_44 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
      rw [mul_comm]
      exact_mod_cast this)
  have toNNRealSubmodule : (N' : ℝ) / (p : ℝ) ^ m = explicitBounds_44 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have w1Impl := succPosMemAdd_2 e2
  have w2Impl : β * Φ A ∈ submoduleDep p _ _ (lexInProof (m + 1) k τ) (N' / (p : ℝ) ^ m) :=
    depBound (by linarith) (mulMemDep e5 dA)
  rw [hZImpl, e1, mul_assoc]
  refine ⟨depBound (by linarith) (mulMemDep (addIffSubmoduleDep.1 w1Impl) w2Impl), ?_⟩
  rw [supportMonomial_18, Nat.add_sub_cancel, hN', addEqMul_17 w1Impl (addIffSubmoduleDep.2 w2Impl),
    gIdentity_33 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨depIffSupport_3.2 fun x hx => ?_, depIffSupport.2 fun x hx => ?_⟩,
    rfl⟩ (depBound ?_ (submoduleDepMembership_7 (mulMemDep e6 hHasFDerivAtContinuousLinear)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), e3Impl, lo]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), e3Impl, lo]
    exact hak.trans (by exact_mod_cast factorialBound)
  · rw [Nat.add_sub_cancel]
    linarith

end ExplicitBounds.IntegerPointReduction
