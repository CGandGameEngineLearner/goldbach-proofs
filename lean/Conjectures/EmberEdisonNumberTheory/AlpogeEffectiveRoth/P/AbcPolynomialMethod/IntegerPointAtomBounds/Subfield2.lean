import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomialPrimeCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.AddBound

section

noncomputable section
namespace ExplicitBounds.DepZMODTheory
open scoped BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)

private theorem finsuppIdentity_16 {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WittVectorDegrees.finsuppIdentity_2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

private theorem finsuppIdentity_36 {σ : Type} (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WittVectorDegrees.finsuppIdentity_2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem pMembership_6 {σ K : Type} [CommRing K] (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WittVectorDegrees.mvPolynomialInProof_14 K fun v => -(w v : ℤ)).F 0 :=
  WittVectorDegrees.mvPolynomialIffSupport.2 fun a _ => by rw [finsuppIdentity_16]; exact neg_nonpos.2 (Int.natCast_nonneg _)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem addIdentity_111 (ω₁ ω₂ : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (fun l => ω₁ l + ω₂ l) a = asIdealEqP p ω₁ a + asIdealEqP p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [asIdealEqP]
  | add a b ha hb => rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v c => simp only [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]; ring

omit [Fact p.Prime] in
private theorem depMemFinsupp {S : Type} [CommRing S] [Algebra K S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : elimInr dep → ℤ) (z : Pt p ι S)
    (hz : ∀ v : elimInr dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : ProjectiveVarietiesCondition dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialEqAlgebraMap_2 Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

variable [DecidableEq ι] {n : ℕ}

theorem finsuppIdentity_14 (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (valuationLtOne_2 T) a = Finsupp.weight (depInProof_3 p n T) a * ((p : ℝ) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [mul_div_assoc', finsuppEqPow hn T a, mul_div_cancel_right₀ _ hp]

private theorem pMemSubmoduleDep_9 (hn : ∀ l, dep l ≤ n) (T : Finset ι) {x : ℕ} {P : idealMvPowerSeries K dep}
    (h : P ∈ (WittVectorDegrees.mvPolynomialInProof_14 K fun v => -(depInProof_3 p n T v : ℤ)).F (-(x : ℤ))) :
    P ∈ submoduleDep_3 p dep K (valuationLtOne_2 T) (x * ((p : ℝ) / (p : ℝ) ^ n)) :=
  depIffSupport_3.2 fun b hb => by
    have hb' := WittVectorDegrees.mvPolynomialIffSupport.1 h b hb
    rw [finsuppIdentity_16, neg_le_neg_iff] at hb'
    rw [finsuppIdentity_14 hn]
    gcongr
    exact_mod_cast hb'

end degrees

section existsMvPolynomialAeval_3
variable (p : ℕ) [Fact p.Prime] {τ : Type} {dep : τ → ℕ} {n : ℕ}

private theorem aevalIdentityEqElimInr_2 (l : τ) {j : ℕ} (hj : j < dep l) :
    (aevalIdentity p dep (ResidueGeometry.PrimeFieldClosure p) l).coeff j = X (⟨(l, j), hj⟩ : elimInr dep) := by
  simp [aevalIdentity, hj]
  rfl

private theorem aevalIdentityEqZero_14 (l : τ) {j : ℕ} (hj : dep l ≤ j) :
    (aevalIdentity p dep (ResidueGeometry.PrimeFieldClosure p) l).coeff j = 0 := by
  simp [aevalIdentity, not_lt.2 hj]

variable [DecidableEq τ]

private theorem monotoneDep_2 (T : Finset τ) (y : Pt p τ (ResidueGeometry.PrimeFieldClosure p)) :
    Monotone (depInProof_10 dep (ResidueGeometry.PrimeFieldClosure p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WittVectorDegrees.monotoneMvPolynomial _ h (AddSubgroup.mem_comap.1 hP))

private theorem pMemDep_6 (T : Finset τ) (y : Pt p τ (ResidueGeometry.PrimeFieldClosure p))
    (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep) : P ∈ (depInProof_10 dep (ResidueGeometry.PrimeFieldClosure p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (pMembership_6 _ _)

variable [Fintype τ]

private theorem depSubfield_14 (l : τ) (hl : dep l = n) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep (ResidueGeometry.PrimeFieldClosure p) n Finset.univ) 1 m (aevalIdentity p dep (ResidueGeometry.PrimeFieldClosure p) l) := by
  simpa [hl] using depMembership_3 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := dep) (n := n) .univ l m

private theorem subfieldGtDep (l : τ) (hl : dep l = n) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 (ResidueGeometry.PrimeFieldClosure p) fun v : elimInr dep => -(depInProof_3 p n Finset.univ v : ℤ)) (-1) m
      (aevalIdentity p dep (ResidueGeometry.PrimeFieldClosure p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [aevalIdentityEqElimInr_2 p l hj, show -1 * (p : ℤ) ^ j = -(depInProof_3 p n .univ ⟨(l, j), hj⟩ : ℤ) by
      simp [depInProof_3, hl]]
    exact WittVectorDegrees.mvPolynomialMembership_2 _ _
  · rw [aevalIdentityEqZero_14 p l (not_lt.1 hj)]; exact zero_mem _

end existsMvPolynomialAeval_3

section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ}
  (p : ℕ) [Fact p.Prime]

variable (κ n) in
def explicitBounds_99 : Bool × κ → ℕ := fun _ => n

variable (κ) in
def univFilter_59 : Finset (Bool × κ) := Finset.univ.filter fun toAffinePoint => toAffinePoint.1 = false

variable (κ) in
def univFilter_70 : Finset (Bool × κ) := Finset.univ.filter fun toAffinePoint => toAffinePoint.1 = true

variable (φ n s) in
def subfieldInProof_117 (ρ : κ → MvPolynomial ι ℤ) :
    Pt p (Bool × κ) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ n s)) := fun toAffinePoint =>
  if toAffinePoint.1 then aeval (fun m => aevalIdentity p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (.inl m)) (ρ toAffinePoint.2) -
      aevalIdentity p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (.inr (.inl toAffinePoint.2))
  else aevalIdentity p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (.inr (.inl toAffinePoint.2))

private theorem subfieldMemMvPolynomial (ρ : κ → MvPolynomial ι ℤ)
    (v : elimInr (explicitBounds_99 κ n)) :
    (subfieldInProof_117 φ n s p ρ v.1.1).coeff v.1.2 ∈
      (WittVectorDegrees.mvPolynomialInProof_14 (ResidueGeometry.PrimeFieldClosure p) fun w : elimInr (depthInProof_3 ι κ φ n s) =>
        -(depInProof_3 p n (univFilter_29 (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F
        (-(depInProof_3 p n (univFilter_59 κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · have hj' : j < depthInProof_3 ι κ φ n s (.inr (.inl c)) := hj
    have hw : (depInProof_3 p n (univFilter_59 κ) ⟨((false, c), j), hj⟩ : ℤ) =
        depInProof_3 p n (univFilter_29 (ι := ι) (φ := φ) (s := s) κ) ⟨(.inr (.inl c), j), hj'⟩ := by
      have h1 : (false, c) ∈ univFilter_59 κ := by simp [univFilter_59]
      have h2 : (.inr (.inl c) : BGtPrimePrimeSetoidData ι κ φ s) ∈ univFilter_29 κ := by simp [univFilter_29]
      simp only [depInProof_3, h1, h2, ↓reduceIte]
      rfl
    rw [hw, show (subfieldInProof_117 φ n s p ρ (false, c)).coeff j = X ⟨(.inr (.inl c), j), hj'⟩ from
      aevalIdentityEqElimInr_2 p _ hj']
    exact WittVectorDegrees.mvPolynomialMembership_2 _ _
  · rw [show (depInProof_3 p n (univFilter_59 κ) ⟨((true, c), j), hj⟩ : ℤ) = 0 by simp [depInProof_3, univFilter_59]]
    exact pMembership_6 _ _

private theorem subfieldMemDep (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (constantTupleConstantFamily ι n s k + 1)) (v : elimInr (explicitBounds_99 κ n)) :
    (subfieldInProof_117 φ n s p ρ v.1.1).coeff v.1.2 ∈
      (depInProof_10 (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) n (univFilter_5 κ i)
        (wittVector_2 p _ (aevalMatrixDependent (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(depInProof_3 p n (univFilter_70 κ) v : ℤ)) := by
  let y := wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (aevalMatrixDependent (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · rw [show (depInProof_3 p n (univFilter_70 κ) ⟨((false, c), j), hj⟩ : ℤ) = 0 by simp [depInProof_3, univFilter_70]]
    exact pMemDep_6 p _ _ _
  let subIffAsIdeal := Pt.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ n s)) y
  have hU : ∀ l ∈ univFilter_5 κ i, depthInProof_3 ι κ φ n s l = n →
      WittVectorDegrees.AnalyticAtCondition (depInProof_10 (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) n (univFilter_5 κ i) y) (-1) (n - 1)
        (aevalIdentity p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) l - subIffAsIdeal l) := fun l hl hd => by
    exact (depMembership_9 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := depthInProof_3 ι κ φ n s) (n := n)
      (univFilter_5 κ i) y l (m := n - 1) (by rw [hd]; omega)).of_eqImpl (by simp [hl, hd])
  have hcyImpl : ∀ l, subIffAsIdeal l = ((aevalMatrixDependent (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) :
      WittVector p _) := fun l => map_intCast (WittVector.map _) _
  have continuousInProof_99 : aeval (fun m => subIffAsIdeal (.inl m)) (ρ c) = subIffAsIdeal (.inr (.inl c)) := by
    rw [show (fun m => subIffAsIdeal (.inl m)) = wittVector_2 p _ fun m =>
      aevalMatrixDependent (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m) from
      funext fun m => hcyImpl (.inl m), ArithmeticAllDegreesFormCondition.aevalEqEval_6, hcyImpl]
    rfl
  have hsub := ArithmeticAllDegreesFormCondition.aevalInProof_10 (monotoneDep_2 p (univFilter_5 κ i) y)
    (by norm_num : (-1 : ℤ) ≤ 0) (c := fun m => subIffAsIdeal (.inl m))
    (u := fun m => aevalIdentity p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (.inl m))
    (fun m => by rw [hcyImpl]; exact ArithmeticAllDegreesFormCondition.wittVector_34 _)
    (fun m => hU (.inl m) (by simp [univFilter_5]) rfl) (ρ c)
  have he : subfieldInProof_117 φ n s p ρ (true, c) = (aeval (fun m => aevalIdentity p (depthInProof_3 ι κ φ n s)
      (ResidueGeometry.PrimeFieldClosure p) (.inl m)) (ρ c) - aeval (fun m => subIffAsIdeal (.inl m)) (ρ c)) +
      -(aevalIdentity p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (.inr (.inl c)) - subIffAsIdeal (.inr (.inl c))) := by
    rw [continuousInProof_99]; simp only [subfieldInProof_117, ↓reduceIte]; ring
  rw [show -(depInProof_3 p n (univFilter_70 κ) ⟨((true, c), j), hj⟩ : ℤ) = -1 * (p : ℤ) ^ j by
    simp [depInProof_3, univFilter_70, explicitBounds_99], he]
  exact (hsub.add (hU _ (by simp [univFilter_5]) rfl).existsCharZeroIsAlgClosed) j (by have : j < n := hj; omega)

variable (κ n) in
def subfieldInProof_53 : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_99 κ n)) := fun c =>
  aevalIdentity p (explicitBounds_99 κ n) (ResidueGeometry.PrimeFieldClosure p) (false, c) +
    aevalIdentity p (explicitBounds_99 κ n) (ResidueGeometry.PrimeFieldClosure p) (true, c)

theorem finsuppIdentity_125 (B : ProjectiveVarietiesCondition (fun _ : κ => n)) (a : ProjectiveVarietiesCondition (explicitBounds_99 κ n))
    (ha : a ∈ (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (subfieldInProof_53 κ n p) (monomial B 1)).support) :
    Finsupp.weight (depInProof_3 p n (.univ : Finset (Bool × κ))) a =
      Finsupp.weight (depInProof_3 p n (.univ : Finset κ)) B := by
  apply le_antisymm
  · have h := depMemFinsupp (depInProof_4 p (explicitBounds_99 κ n) (ResidueGeometry.PrimeFieldClosure p) n .univ)
      (WittVectorDegrees.mvPolynomialMembership _) (fun v => (depInProof_3 p n .univ v : ℤ)) (subfieldInProof_53 κ n p) (fun v => by
        rw [show (depInProof_3 p n .univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 by simp [depInProof_3]]
        exact ((depSubfield_14 p (dep := explicitBounds_99 κ n) (false, v.1.1) rfl v.1.2).add
          (depSubfield_14 p (dep := explicitBounds_99 κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := WittVectorDegrees.mvPolynomialIffSupport.1 h a ha
    rw [WittVectorDegrees.finsuppIdentity_2, WittVectorDegrees.finsuppIdentity_2] at h2
    exact_mod_cast h2
  · have h := depMemFinsupp
      (WittVectorDegrees.mvPolynomialInProof_14 (ResidueGeometry.PrimeFieldClosure p) fun v : elimInr (explicitBounds_99 κ n) => -(depInProof_3 p n .univ v : ℤ))
      (WittVectorDegrees.mvPolynomialMembership _) (fun v => -(depInProof_3 p n .univ v : ℤ)) (subfieldInProof_53 κ n p) (fun v => by
        rw [show -(depInProof_3 p n .univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 by simp [depInProof_3]]
        exact ((subfieldGtDep p (dep := explicitBounds_99 κ n) (false, v.1.1) rfl v.1.2).add
          (subfieldGtDep p (dep := explicitBounds_99 κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := WittVectorDegrees.mvPolynomialIffSupport.1 h a ha
    rw [finsuppIdentity_16, finsuppIdentity_16, neg_le_neg_iff] at h2
    exact_mod_cast h2

omit [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] in
theorem subfieldIdentity_52 (ρ : κ → MvPolynomial ι ℤ) (B : ProjectiveVarietiesCondition (fun _ : κ => n)) :
    ev (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_99 κ n) (subfieldInProof_117 φ n s p ρ)
        (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (subfieldInProof_53 κ n p) (monomial B 1)) =
      subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n)
        (fun c => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_99 κ n) →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ n s) :=
    (ev (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_99 κ n) (subfieldInProof_117 φ n s p ρ)).toRingHom
  let ε : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ n s) :=
    (subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n).toRingHom
  have hε : ∀ m, WittVector.map ε (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) m) =
      aevalIdentity p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    by_cases hjm : j < n
    · rw [WittVector.map_coeff, aevalIdentityEqElimInr_2 p (dep := fun _ : ι => n) m hjm,
        aevalIdentityEqElimInr_2 p (dep := depthInProof_3 ι κ φ n s) (.inl m) hjm]
      exact rename_X _ _
    · simp [aevalIdentity, hjm, ε, subfieldInProof_20, depthInProof_3]
  have htrImpl : WittVector.truncate n (WittVector.map σ (subfieldInProof_53 κ n p c)) =
      WittVector.truncate n
        (WittVector.map ε (aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ c))) := by
    have hb : ∀ b : Bool, WittVector.truncate n
        (WittVector.map σ (aevalIdentity p (explicitBounds_99 κ n) (ResidueGeometry.PrimeFieldClosure p) (b, c))) =
        WittVector.truncate n (subfieldInProof_117 φ n s p ρ (b, c)) := fun b =>
      wittVectorIdentity_2 (dep := explicitBounds_99 κ n) (subfieldInProof_117 φ n s p ρ) (b, c)
    rw [ArithmeticAllDegreesFormCondition.mvPolynomialIdentity_7, funext hε, subfieldInProof_53, map_add, map_add, hb, hb, ← map_add]
    congr 1
    simp [subfieldInProof_117]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) htrImpl
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
    WittVector.map_coeff] at h

theorem subfieldMemSubmoduleDep_21 (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k)
    (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : ProjectiveVarietiesCondition (explicitBounds_99 κ n)) :
    ev (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_99 κ n) (subfieldInProof_117 φ n s p ρ) (monomial a 1) ∈
      submoduleDep p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (valuationLtOne_2 .univ) (k * asIdealEqP p (valuationLtOne_2 .univ) a) := by
  have hm : Monotone (depInProof_4 p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) n .univ).F :=
    WittVectorDegrees.monotoneMvPolynomial _
  have hw : ∀ l : BGtPrimePrimeSetoidData ι κ φ s, depthInProof_3 ι κ φ n s l = n → ∀ m, WittVectorDegrees.AnalyticAtCondition
      (depInProof_4 p _ (ResidueGeometry.PrimeFieldClosure p) n .univ) 1 m (aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) l) :=
    fun l hl m => depSubfield_14 p l hl m
  have hsplit : ∀ toAffinePoint m, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p _ (ResidueGeometry.PrimeFieldClosure p) n .univ) k m
      (subfieldInProof_117 φ n s p ρ toAffinePoint) := fun ⟨b, c⟩ m => by
    have hy := (hw (.inr (.inl c)) rfl m).mono hm (by exact_mod_cast hk : (1 : ℤ) ≤ k)
    cases b
    · exact hy
    · have hr := ArithmeticAllDegreesFormCondition.totalDegreeAeval hm zero_le_one (fun l => hw (.inl l) rfl m) (hρ c)
      change WittVectorDegrees.AnalyticAtCondition _ _ _ (_ - _)
      rw [sub_eq_add_neg]
      exact (hr.of_eqImpl (by ring)).add hy.existsCharZeroIsAlgClosed
  have h := depMemFinsupp (depInProof_4 p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) n .univ)
    (WittVectorDegrees.mvPolynomialMembership _)
    (fun v => (k : ℤ) * (depInProof_3 p n .univ v : ℤ)) (subfieldInProof_117 φ n s p ρ) (fun v => by
      rw [show (k : ℤ) * (depInProof_3 p n .univ v : ℤ) = k * (p : ℤ) ^ v.1.2 by simp [depInProof_3, explicitBounds_99]]
      exact hsplit v.1.1 v.1.2 v.1.2 le_rfl) a
  rw [finsuppIdentity_36] at h
  refine depIffSupport.2 fun b hb => ?_
  have h2 := WittVectorDegrees.mvPolynomialIffSupport.1 h b hb
  rw [WittVectorDegrees.finsuppIdentity_2] at h2
  rw [finsuppIdentity_14 (nBound_19 hn), finsuppIdentity_14 (dep := explicitBounds_99 κ n) (fun _ => le_rfl),
    ← mul_assoc]
  gcongr
  exact_mod_cast h2

theorem subfieldMemSubmoduleDep_26 (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ)
    (a : ProjectiveVarietiesCondition (explicitBounds_99 κ n)) :
    ev (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_99 κ n) (subfieldInProof_117 φ n s p ρ) (monomial a 1) ∈
      submoduleDep_3 p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (valuationLtOne_2 (univFilter_29 κ))
        (asIdealEqP p (valuationLtOne_2 (univFilter_59 κ)) a) := by
  have h := depMemFinsupp (K := ResidueGeometry.PrimeFieldClosure p) _
    (WittVectorDegrees.mvPolynomialMembership _)
    _ (subfieldInProof_117 φ n s p ρ) (subfieldMemMvPolynomial p ρ) a
  rw [finsuppIdentity_16] at h
  rw [finsuppIdentity_14 (dep := explicitBounds_99 κ n) (fun _ => le_rfl)]
  exact pMemSubmoduleDep_9 (nBound_19 hn) _ h

theorem subfieldWittVector_3 (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (constantTupleConstantFamily ι n s k + 1)) (a : ProjectiveVarietiesCondition (explicitBounds_99 κ n)) :
    algebraicIndependentEqZero (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p)
             (wittVector_2 p _ (aevalMatrixDependent (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
             (ev (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_99 κ n) (subfieldInProof_117 φ n s p ρ) (monomial a 1)) ∈
      submoduleDep_3 p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (valuationLtOne_2 (univFilter_5 κ i))
        (asIdealEqP p (valuationLtOne_2 (univFilter_70 κ)) a) := by
  have h := depMemFinsupp (K := ResidueGeometry.PrimeFieldClosure p) _ (fun _ => pMemDep_6 p _ _ _) _
    (subfieldInProof_117 φ n s p ρ)
    (subfieldMemDep p hn z ρ u i g) a
  rw [finsuppIdentity_16] at h
  rw [finsuppIdentity_14 (dep := explicitBounds_99 κ n) (fun _ => le_rfl)]
  exact pMemSubmoduleDep_9 (nBound_19 hn) _ (AddSubgroup.mem_comap.1 h)

end split

private theorem qMemSubmoduleSubfield (p : ℕ) [Fact p.Prime] {τ V : Type} [DecidableEq τ]
    (dep : τ → ℕ) (N : ℝ) (y : V → τ → ℤ) (x₀ : submoduleInProof_6 (Arithmetic.IhCases τ V)) (l : List (submoduleInProof_6 (Arithmetic.IhCases τ
        V)))
    {q : submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N} (h₀ : q ∈ Arithmetic.ConstantTuple.submoduleSubmodule_3 p dep N y x₀)
    (h : ∀ x ∈ l, q ∈ Arithmetic.ConstantTuple.submoduleSubmodule_3 p dep N y x) :
    q ∈ Arithmetic.ConstantTuple.submoduleSubmodule_3 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    change q ∈ Arithmetic.ConstantTuple.submoduleSubmodule_3 p dep N y x ⊓ Arithmetic.ConstantTuple.submoduleSubmodule_3 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (.tail _ hx')⟩

theorem mulEqSupport_6 {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (σ : MvPolynomial τ K →ₐ[K] S) (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop)
    [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem supLeSupRight_2 : CardMvPolynomialCondition_15 := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (BGtPrimePrimeSetoidData ι κ φ s)) l, 0 ≤ valuationLtOne_2 T l := fun T l => by
    unfold valuationLtOne_2; split_ifs <;> norm_num
  have hmodImpl : ∀ v l, aevalMatrixDependent (s := s) (k := k) n z ρ u v l ≡ y' v l
      [ZMOD (p : ℤ) ^ depthInProof_3 ι κ φ n s l] := fun v l =>
    (hcong v l).symm.of_dvd (pow_dvd_pow _ (nBound_19 hn l))
  rw [← subfieldIdentity_52 p ρ B,
    mulEqSupport_6 _ _ A (fun a => explicitBounds_12 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_59 κ)) a)]
  set G := ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (subfieldInProof_53 κ n p) (monomial B 1)
  set σ := ev (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_99 κ n) (subfieldInProof_117 φ n s p ρ)
  have hdegImpl : ∀ a ∈ G.support, asIdealEqP p (valuationLtOne_2 .univ) a = asIdealEqP p 1 B := fun a ha => by
    rw [show (1 : κ → ℝ) = valuationLtOne_2 .univ from funext fun l => by simp [valuationLtOne_2],
      finsuppIdentity_14 (dep := explicitBounds_99 κ n) (fun _ => le_rfl),
      finsuppIdentity_14 (dep := fun _ : κ => n) (fun _ => le_rfl),
      finsuppIdentity_125 p B a ha]
  have hOT : ∀ S ⊆ G.support, ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈
      submoduleDep_5 p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) N := fun S hS =>
    Submodule.sum_mem _ fun a ha => by
      have h1 := subfieldMemSubmoduleDep_21 (φ := φ) (s := s) p hn hk ρ hρ a
      rw [hdegImpl a (hS ha), show (valuationLtOne_2 .univ : BGtPrimePrimeSetoidData ι κ φ s → ℝ) = 1 from
        funext fun l => by simp [valuationLtOne_2]] at h1
      have h2 := mulMemDep (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact depIffSupport_4.2 fun b hb => (depIffSupport.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => explicitBounds_12 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_59 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        submoduleDep_4 (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (wittVector_2 p _ (y' (.inl ())))
          (valuationLtOne_2 (univFilter_29 κ)) (explicitBounds_12 k s * N) := by
    refine hmono p _ (aevalMatrixDependent (s := s) (k := k) n z ρ u (.inl ())) _ _ _ _
      (fun l _ => hmodImpl _ l) subset_rfl ?_
    rw [show wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (aevalMatrixDependent (s := s) (k := k) n z ρ u (.inl ())) = 0 from
      funext fun l => by simp [wittVector_2, aevalMatrixDependent], depIdentity_9]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 : σ (monomial a 1) ∈ submoduleDep_7 p (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p)
        (valuationLtOne_2 (univFilter_29 κ)) (explicitBounds_12 k s * N) :=
      depIffSupport_5.2 fun b hb => (Finset.mem_filter.1 ha).2.trans_le
        (depIffSupport_3.1 (subfieldMemSubmoduleDep_26 (φ := φ) (s := s) p hn ρ a) b hb)
    have h2 := mulMemDep_6 h1 (depIffSupport_3.2 fun b _ => degreeNonneg (hω _) b : A ∈ submoduleDep_3 p _ _ _ 0)
    rw [add_zero] at h2
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h2
  have hspecInProof : ∀ g : ι → Fin (constantTupleConstantFamily ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ explicitBounds_12 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_59 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        submoduleDep_4 (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (wittVector_2 p _ (y' (.inr (.inr (i, g)))))
          (valuationLtOne_2 (univFilter_5 κ i)) (2 * explicitBounds_12 k s * N) := fun g => by
    refine hmono p _ (aevalMatrixDependent (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) _ _ _ _
      (fun l _ => hmodImpl _ l) subset_rfl (Submodule.sum_mem _ fun a ha => ?_)
    obtain ⟨ha1Impl, ha2Impl⟩ := Finset.mem_filter.1 ha
    have hsplit : asIdealEqP p (valuationLtOne_2 .univ) a =
        asIdealEqP p (valuationLtOne_2 (univFilter_59 κ)) a + asIdealEqP p (valuationLtOne_2 (univFilter_70 κ)) a := by
      rw [← addIdentity_111]; congr 1; funext ⟨b, c⟩
      cases b <;> simp [valuationLtOne_2, univFilter_59, univFilter_70]
    have hE : 2 * explicitBounds_12 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_70 κ)) a := by
      have := hdegImpl a ha1Impl; have := not_lt.1 ha2Impl; linarith
    have h1 : σ (monomial a 1) ∈ submoduleDep_4 (depthInProof_3 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p)
        (wittVector_2 p _ (aevalMatrixDependent (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (valuationLtOne_2 (univFilter_5 κ i)) (2 * explicitBounds_12 k s * N) :=
      Submodule.mem_comap.2 (depIffSupport_5.2 fun b hb =>
        hE.trans_le (depIffSupport_3.1 (subfieldWittVector_3 p hn z ρ u i g a) b hb))
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (mulMemDep_5 (hω _) h1 A)
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  change _ ∈ Arithmetic.ConstantTuple.submoduleSubmodule_3 p (depthInProof_3 ι κ φ n s) N y' (submoduleArithmetic κ n i) ⊔
    Arithmetic.ConstantTuple.submoduleSubmodule_3 p (depthInProof_3 ι κ φ n s) N y' (submoduleArithmetic_2 κ n)
  refine Submodule.mem_sup.2
    ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  refine qMemSubmoduleSubfield p _ N y' _ _ (hspecInProof _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hspecInProof g

end ExplicitBounds.DepZMODTheory
