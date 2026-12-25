module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem castPosOutLt : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

omit [Fact p.Prime] in
private theorem finsuppEqMul (ω : ι → ℝ) (v : elimInr dep) (k : ℕ) :
    asIdealEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natDegreeBound p v) := by
  rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem depEqZero_3 (ω : ι → ℝ) : asIdealEqP p ω (0 : ProjectiveVarietiesCondition dep) = 0 := map_zero _

omit [Fact p.Prime] in
private theorem supportIdentity_6 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natDegreeBound p v) := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem addIdentity_111 (ω₁ ω₂ : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (fun l => ω₁ l + ω₂ l) a = asIdealEqP p ω₁ a + asIdealEqP p ω₂ a := by
  simp only [supportIdentity_6, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] in
private theorem depEqZero [DecidableEq ι] (l : ι) : mapDomainEqDegree p (0 : ProjectiveVarietiesCondition dep) l = 0 := map_zero _

omit [Fact p.Prime] in
private theorem addIdentity_15 [DecidableEq ι] (a b : ProjectiveVarietiesCondition dep) (l : ι) : mapDomainEqDegree p (a + b) l = mapDomainEqDegree p a l + mapDomainEqDegree p b l :=
  map_add _ _ _

omit [Fact p.Prime] in
private theorem finsuppEqSingle [DecidableEq ι] (v : elimInr dep) (k : ℕ) (l : ι) :
    mapDomainEqDegree p (Finsupp.single v k) l = if v.1.1 = l then k * p ^ v.1.2 else 0 := by
  rw [mapDomainEqDegree, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]

theorem valuePos_16 (v : elimInr dep) : 0 < natDegreeBound p v := by
  exact div_pos (pow_pos castPosOutLt _) (pow_pos castPosOutLt _)
theorem oneBound_93 (v : elimInr dep) : natDegreeBound p v ≤ 1 := by
  rw [natDegreeBound, div_le_one (pow_pos castPosOutLt _)]
  exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) v.2
theorem mLeAdd (ω : ι → ℝ) (a b : ProjectiveVarietiesCondition dep) : asIdealEqP p ω (a + b) = asIdealEqP p ω a + asIdealEqP p ω b := map_add _ _ _
theorem degreeNonneg {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : ProjectiveVarietiesCondition dep) : 0 ≤ asIdealEqP p ω a := by
  rw [supportIdentity_6]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (valuePos_16 v).le)
theorem supportIdentitySumLeSumLe {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : ProjectiveVarietiesCondition dep) : asIdealEqP p ω a ≤ asIdealEqP p ω' a := by
  rw [supportIdentity_6, supportIdentity_6]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (valuePos_16 v).le) (Nat.cast_nonneg _)
theorem depIdentity [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p ω a = ∑ l, ω l * ((mapDomainEqDegree p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [depEqZero_3, depEqZero]
  | add a b ha hb =>
    rw [mLeAdd, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [addIdentity_15]; push_cast; ring
  | single v k =>
    rw [finsuppEqMul, Finset.sum_eq_single v.1.1]
    · rw [finsuppEqSingle, ite_eq_left rfl, natDegreeBound]; push_cast; ring
    · intro l _ hl
      rw [finsuppEqSingle, ite_eq_right hl.symm]; simp
    · simp
theorem depBound_4 [Finite ι] (γ : ℝ) : {a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a ≤ γ}.Finite := by
  classical
  let b : ProjectiveVarietiesCondition dep := Finsupp.equivFunOnFinite.symm fun v => ⌈γ / natDegreeBound p v⌉₊
  refine (Set.finite_Iic b).subset fun a ha v => ?_
  have hsplit : asIdealEqP p 1 a = asIdealEqP p 1 (a.erase v) + asIdealEqP p 1 (Finsupp.single v (a v)) := by
    rw [← mLeAdd, Finsupp.erase_add_single]
  have hrestImpl : 0 ≤ asIdealEqP p 1 (a.erase v) := degreeNonneg (fun _ => zero_le_one) _
  have hvImpl : (a v : ℝ) * natDegreeBound p v ≤ γ := by
    have ha' : asIdealEqP p 1 a ≤ γ := ha
    rw [hsplit, finsuppEqMul, Pi.one_apply, one_mul] at ha'
    linarith
  have hceil : (a v : ℝ) ≤ (⌈γ / natDegreeBound p v⌉₊ : ℕ) := ((le_div_iff₀ (valuePos_16 v)).2 hvImpl).trans (Nat.le_ceil _)
  exact_mod_cast hceil

section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : idealMvPowerSeries K dep}

theorem depIffSupport : Q ∈ submoduleDep p dep K ω γ ↔ ∀ a ∈ Q.support, asIdealEqP p ω a ≤ γ := Iff.rfl
theorem depIffSupport_4 : Q ∈ submoduleDep_6 p dep K ω γ ↔ ∀ a ∈ Q.support, asIdealEqP p ω a < γ := Iff.rfl
theorem depIffSupport_3 : Q ∈ submoduleDep_3 p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ asIdealEqP p ω a := Iff.rfl
theorem depIffSupport_5 : Q ∈ submoduleDep_7 p dep K ω γ ↔ ∀ a ∈ Q.support, γ < asIdealEqP p ω a := Iff.rfl
theorem depIffSupport_2 : Q ∈ submoduleDep_2 p dep K ω γ ↔ ∀ a ∈ Q.support, asIdealEqP p ω a = γ := Iff.rfl

theorem supportEqAdd {a : ProjectiveVarietiesCondition dep} (ha : a ∈ (Q * R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
  classical
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul Q R ha)
  exact ⟨b, hb, c, hc, rfl⟩
theorem mulMemDep (h : Q ∈ submoduleDep p dep K ω γ) (h' : R ∈ submoduleDep p dep K ω γ') : Q * R ∈ submoduleDep p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := supportEqAdd ha
  exact (mLeAdd ω b c).trans_le (add_le_add (depIffSupport.1 h b hb) (depIffSupport.1 h' c hc))
theorem mulMemDep_9 (h : Q ∈ submoduleDep p dep K ω γ) (h' : R ∈ submoduleDep_6 p dep K ω γ') : Q * R ∈ submoduleDep_6 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := supportEqAdd ha
  exact (mLeAdd ω b c).trans_lt (add_lt_add_of_le_of_lt (depIffSupport.1 h b hb) (depIffSupport_4.1 h' c hc))
theorem mulMemDep_4 (h : Q ∈ submoduleDep_3 p dep K ω γ) (h' : R ∈ submoduleDep_3 p dep K ω γ') : Q * R ∈ submoduleDep_3 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := supportEqAdd ha
  exact (add_le_add (depIffSupport_3.1 h b hb) (depIffSupport_3.1 h' c hc)).trans_eq (mLeAdd ω b c).symm
theorem mulMemDep_6 (h : Q ∈ submoduleDep_7 p dep K ω γ) (h' : R ∈ submoduleDep_3 p dep K ω γ') : Q * R ∈ submoduleDep_7 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := supportEqAdd ha
  exact (add_lt_add_of_lt_of_le (depIffSupport_5.1 h b hb) (depIffSupport_3.1 h' c hc)).trans_eq (mLeAdd ω b c).symm
theorem mulMemDep_3 (h : Q ∈ submoduleDep_2 p dep K ω γ) (h' : R ∈ submoduleDep_2 p dep K ω γ') : Q * R ∈ submoduleDep_2 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := supportEqAdd ha
  exact (mLeAdd ω b c).trans (congrArg₂ (· + ·) (depIffSupport_2.1 h b hb) (depIffSupport_2.1 h' c hc))

omit [Fact p.Prime] in
private theorem valueEqZero_480 {a : ProjectiveVarietiesCondition dep} (ha : a ∈ (1 : idealMvPowerSeries K dep).support) : asIdealEqP p ω a = 0 := by
  rw [← C_1] at ha
  rw [WittVectorDegrees.WeightedHomogeneousComponentEqZeroTheory.aEqZero_4 ha, depEqZero_3]

theorem powMemDep (h : Q ∈ submoduleDep p dep K ω γ) (k : ℕ) : Q ^ k ∈ submoduleDep p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact depIffSupport.2 fun a ha => (valueEqZero_480 ha).le
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulMemDep ih h
theorem powMemDep_5 (h : Q ∈ submoduleDep_3 p dep K ω γ) (k : ℕ) : Q ^ k ∈ submoduleDep_3 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact depIffSupport_3.2 fun a ha => (valueEqZero_480 ha).ge
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulMemDep_4 ih h
theorem powMemDep_2 (h : Q ∈ submoduleDep_2 p dep K ω γ) (k : ℕ) : Q ^ k ∈ submoduleDep_2 p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact depIffSupport_2.2 fun a ha => valueEqZero_480 ha
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulMemDep_3 ih h

variable [Fintype ι] [DecidableEq ι]

private theorem subIdentity_176 {I a : ProjectiveVarietiesCondition dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, asIdealEqP p ω a = asIdealEqP p ω b - asIdealEqP p ω I := by
  obtain ⟨b, hb, e⟩ := addIdentity_12 ha
  refine ⟨b, hb, eq_sub_of_add_eq ?_⟩
  simp only [depIdentity, e, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun l _ => by push_cast; ring

private theorem existsSupport_2 (hω : ∀ l, 0 ≤ ω l) {y : Pt p ι K} {a : ProjectiveVarietiesCondition dep} (ha : a ∈ (algebraicIndependentEqZero dep K y Q).support) :
    ∃ b ∈ Q.support, asIdealEqP p ω a ≤ asIdealEqP p ω b := by
  obtain ⟨b, hb, e, -⟩ := existsSupport ha
  refine ⟨b, hb, ?_⟩
  rw [depIdentity, depIdentity]
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hω l)
  have hl : (mapDomainEqDegree p a l : ℝ) ≤ mapDomainEqDegree p b l := Nat.cast_le.2 (e l)
  have hp : (0 : ℝ) < p := castPosOutLt
  gcongr

private theorem existsSupport_3 {y : Pt p ι K} (hy : ∀ l, ω l ≠ 0 → y l = 0) {a : ProjectiveVarietiesCondition dep}
    (ha : a ∈ (algebraicIndependentEqZero dep K y Q).support) : ∃ b ∈ Q.support, asIdealEqP p ω a = asIdealEqP p ω b := by
  obtain ⟨b, hb, -, e⟩ := existsSupport ha
  refine ⟨b, hb, ?_⟩
  rw [depIdentity, depIdentity]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ω l = 0
  · rw [hl, zero_mul, zero_mul]
  · rw [e l (hy l hl)]

theorem depMembership (I : ProjectiveVarietiesCondition dep) (h : Q ∈ submoduleDep p dep K ω γ) : D p K I Q ∈ submoduleDep p dep K ω (γ - asIdealEqP p ω I) := by
  refine depIffSupport.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := subIdentity_176 ha ω
  linarith [depIffSupport.1 h b hb]
theorem depMembership_10 (I : ProjectiveVarietiesCondition dep) (h : Q ∈ submoduleDep_2 p dep K ω γ) : D p K I Q ∈ submoduleDep_2 p dep K ω (γ - asIdealEqP p ω I) := by
  refine depIffSupport_2.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := subIdentity_176 ha ω
  rw [e, depIffSupport_2.1 h b hb]
theorem depMembership_16 (hω : ∀ l, 0 ≤ ω l) (y : Pt p ι K) (h : Q ∈ submoduleDep_6 p dep K ω γ) : algebraicIndependentEqZero dep K y Q ∈ submoduleDep_6 p dep K ω γ := by
  refine depIffSupport_4.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := existsSupport_2 hω ha
  exact e.trans_lt (depIffSupport_4.1 h b hb)

omit [Fintype ι] [DecidableEq ι] in
private theorem depIff_7 {y : Pt p ι K} : Q ∈ submoduleDep_4 dep K y ω γ ↔ algebraicIndependentEqZero dep K y Q ∈ submoduleDep_7 p dep K ω γ := Iff.rfl

theorem depEqZero_2 {y : Pt p ι K} :
    Q ∈ submoduleDep_4 dep K y ω γ ↔ ∀ I : ProjectiveVarietiesCondition dep, asIdealEqP p ω I ≤ γ → ev K dep y (D p K I Q) = 0 := by
  rw [depIff_7, depIffSupport_5]
  refine forall_congr' fun I => ?_
  rw [mem_support_iff, depIdentity_14, ← not_le, not_imp_not]
theorem depIdentity_9 : submoduleDep_4 dep K (0 : Pt p ι K) ω γ = submoduleDep_7 p dep K ω γ := by
  ext Q
  rw [depIff_7, depEqAlgHom, AlgHom.id_apply]
theorem mulMemDep_5 (hω : ∀ l, 0 ≤ ω l) {y : Pt p ι K} (h : Q ∈ submoduleDep_4 dep K y ω γ) (R : idealMvPowerSeries K dep) :
    Q * R ∈ submoduleDep_4 dep K y ω γ := by
  rw [depIff_7, map_mul, ← add_zero γ]
  exact mulMemDep_6 (depIff_7.1 h) (depIffSupport_3.2 fun a _ => degreeNonneg hω a)
theorem depMembership_14 {y : Pt p ι K} (I : ProjectiveVarietiesCondition dep) (h : Q ∈ submoduleDep_4 dep K y ω γ) :
    D p K I Q ∈ submoduleDep_4 dep K y ω (γ - asIdealEqP p ω I) := by
  rw [depIff_7, depIdentity_38]
  refine depIffSupport_5.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := subIdentity_176 ha ω
  linarith [depIffSupport_5.1 (depIff_7.1 h) b hb]

private theorem depBound_24 {y y' : Pt p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    submoduleDep_4 dep K y ω γ ≤ submoduleDep_4 dep K y' ω γ := by
  classical
  intro Q hQ
  let δ : Pt p ι K := fun l => if ω l = 0 then y' l - y l else 0
  have hδ : algebraicIndependentEqZero dep K y' = algebraicIndependentEqZero dep K (δ + y) := by
    refine depIdentity_27 fun l => ?_
    by_cases hl : ω l = 0
    · simp [δ, hl]
    · simp [δ, hl, h l hl]
  rw [depIff_7, hδ, trdegIdentity_2]
  refine depIffSupport_5.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := existsSupport_3 (ω := ω) (fun l hl => ite_eq_right hl) ha
  exact (depIffSupport_5.1 (depIff_7.1 hQ) b hb).trans_eq e.symm

theorem depIdentity_11 {y y' : Pt p ι K}
    (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    submoduleDep_4 dep K y ω γ = submoduleDep_4 dep K y' ω γ := by
  exact le_antisymm (depBound_24 h) (depBound_24 fun l hl => (h l hl).symm)
theorem qMemDep_10 {y : Pt p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ submoduleDep_4 dep K y ω (γ + γ')) (h' : Q ∈ submoduleDep_6 p dep K ω₂ γ') : Q ∈ submoduleDep_4 dep K y ω₁ γ := by
  refine depIff_7.2 (depIffSupport_5.2 fun a ha => ?_)
  have h1 : γ + γ' < asIdealEqP p ω a := depIffSupport_5.1 (depIff_7.1 h) a ha
  have h2 : asIdealEqP p ω₂ a < γ' := depIffSupport_4.1 (depMembership_16 h₂ y h') a ha
  have h3 : asIdealEqP p ω a ≤ asIdealEqP p ω₁ a + asIdealEqP p ω₂ a := (supportIdentitySumLeSumLe hω a).trans_eq (addIdentity_111 ω₁ ω₂ a)
  linarith

variable (p) in
def depInProof_3 (n : ℕ) (T : Finset ι) (v : elimInr dep) : ℕ := if v.1.1 ∈ T then p ^ (v.1.2 + (n - dep v.1.1)) else 0

omit [Fintype ι] in
theorem finsuppEqPow {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : ProjectiveVarietiesCondition dep) :
    (Finsupp.weight (depInProof_3 p n T) a : ℝ) * p = asIdealEqP p (valuationLtOne_2 T) a * (p : ℝ) ^ n := by
  induction a using Finsupp.induction_linear with
  | zero => simp [depEqZero_3]
  | add a b ha hb => rw [map_add, mLeAdd, Nat.cast_add, add_mul, add_mul, ha, hb]
  | single v k =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hn v.1.1)
    have hp : (p : ℝ) ≠ 0 := castPosOutLt.ne'
    rw [Finsupp.weight_single, finsuppEqMul, depInProof_3, valuationLtOne_2, natDegreeBound, hd, Nat.add_sub_cancel_left]
    split_ifs
    · simp only [smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp

variable (p dep K) in
def depInProof_4 (n : ℕ) (T : Finset ι) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep) := WittVectorDegrees.mvPolynomialInProof_14 K fun v => (depInProof_3 p n T v : ℤ)

variable (dep K) in
def depInProof_10 (n : ℕ) (T : Finset ι) (y : Pt p ι K) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep) where
  F x := ((WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr dep => -(depInProof_3 p n T v : ℤ)).F x).comap (algebraicIndependentEqZero dep K y : idealMvPowerSeries K dep →+* idealMvPowerSeries K dep).toAddMonoidHom
  one := by simpa using (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr dep => -(depInProof_3 p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr dep => -(depInProof_3 p n T v : ℤ)).mul ha hb

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem aevalIdentityEqElimInr (l : ι) {j : ℕ} (hj : j < dep l) :
    (aevalIdentity p dep K l).coeff j = X (⟨(l, j), hj⟩ : elimInr dep) :=
  dite_eq_left hj

omit [Fact p.Prime] [Fintype ι] in
private theorem depIdentity_75 (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) :
    (depInProof_3 p n T (⟨(l, j), hj⟩ : elimInr dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j := by
  by_cases hl : l ∈ T
  · simp [depInProof_3, hl, pow_add, mul_comm]
  · simp [depInProof_3, hl]

theorem depMembership_3 {n : ℕ} (T : Finset ι) (l : ι) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep K n T) (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) m (aevalIdentity p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [aevalIdentityEqElimInr l hj, ← depIdentity_75 n T l hj]
    exact WittVectorDegrees.mvPolynomialMembership_2 (fun v => (depInProof_3 p n T v : ℤ)) _
  · have h0 : (aevalIdentity p dep K l).coeff j = 0 := by simp [aevalIdentity, hj]
    rw [h0]
    exact zero_mem _

omit [Fintype ι] [DecidableEq ι] in
private theorem depEqElimInr_2 (y : Pt p ι K) (l : ι) {j : ℕ} (hj : j < dep l) :
    algebraicIndependentEqZero dep K y ((aevalIdentity p dep K l - Pt.map (C : K →+* idealMvPowerSeries K dep) y l).coeff j) = X (⟨(l, j), hj⟩ : elimInr dep) := by
  have hC : WittVector.map (algebraicIndependentEqZero dep K y : idealMvPowerSeries K dep →+* idealMvPowerSeries K dep) (Pt.map (C : K →+* idealMvPowerSeries K dep) y l) =
      Pt.map (C : K →+* idealMvPowerSeries K dep) y l := by
    ext1 i
    simp only [Pt.map, WittVector.map_coeff]
    exact (algebraicIndependentEqZero dep K y).commutes _
  have hu : WittVector.truncate (dep l) (WittVector.map (algebraicIndependentEqZero dep K y : idealMvPowerSeries K dep →+* idealMvPowerSeries K dep) (aevalIdentity p dep K l)) =
      WittVector.truncate (dep l) (Pt.map (C : K →+* idealMvPowerSeries K dep) y l + aevalIdentity p dep K l) :=
    wittVectorIdentity_2 (Pt.map (C : K →+* idealMvPowerSeries K dep) y + aevalIdentity p dep K) l
  have htrImpl : WittVector.truncate (dep l) (WittVector.map (algebraicIndependentEqZero dep K y : idealMvPowerSeries K dep →+* idealMvPowerSeries K dep)
      (aevalIdentity p dep K l - Pt.map (C : K →+* idealMvPowerSeries K dep) y l)) = WittVector.truncate (dep l) (aevalIdentity p dep K l) := by
    rw [map_sub, map_sub, hC, hu, map_add, add_sub_cancel_left]
  have hj' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) htrImpl
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, aevalIdentityEqElimInr l hj] at hj'
  exact hj'

theorem depMembership_9 {n : ℕ} (T : Finset ι) (y : Pt p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_10 dep K n T y) (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (aevalIdentity p dep K l - Pt.map (C : K →+* idealMvPowerSeries K dep) y l) := by
  intro j hjm
  have hj : j < dep l := hjm.trans_lt hm
  have hw : (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j =
      -(depInProof_3 p n T (⟨(l, j), hj⟩ : elimInr dep) : ℤ) := by
    rw [depIdentity_75]
    split_ifs <;> ring
  have hX := WittVectorDegrees.mvPolynomialMembership_2 (R := K) (fun v : elimInr dep => -(depInProof_3 p n T v : ℤ)) ⟨(l, j), hj⟩
  rw [hw]
  change algebraicIndependentEqZero dep K y _ ∈ (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr dep => -(depInProof_3 p n T v : ℤ)).F _
  rw [depEqElimInr_2 y l hj]
  exact hX

omit [Fact p.Prime] in
private theorem finsuppEqSum_5 (g : ι → ℤ) (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (fun v : elimInr dep => g v.1.1 * (p : ℤ) ^ v.1.2) a = ∑ l, g l * (mapDomainEqDegree p a l : ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [depEqZero]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [addIdentity_15]; push_cast; ring
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · rw [finsuppEqSingle, ite_eq_left rfl, nsmul_eq_mul]; push_cast; ring
    · intro l _ hl
      rw [finsuppEqSingle, ite_eq_right hl.symm]; simp
    · simp

theorem depMembership_7 {S : Type} [CommRing S] [Algebra K S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p ι S} {g : ι → ℤ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ Φ.F (g l * (p : ℤ) ^ j)) {x : ℤ}
    (hQ : ∀ a ∈ Q.support, ∑ l, g l * (mapDomainEqDegree p a l : ℤ) ≤ x) : ev K dep z Q ∈ Φ.F x := by
  refine Φ.mvPolynomialLeSupport hm hK (fun v : elimInr dep => g v.1.1 * (p : ℤ) ^ v.1.2) _ x Q (fun v _ => hz _ _ v.2) fun a ha => ?_
  rw [finsuppEqSum_5]
  exact hQ a ha
end ring

section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}

theorem depInProof_91 (N : ℝ) : Module.Finite K (submoduleDep_5 p dep K N) := by
  have hfin : {a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N}.Finite :=
    (depBound_4 (p := p) N).subset fun a (ha : asIdealEqP p 1 a < N) => ha.le
  have := hfin.to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport K {a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N})

instance (N : ℝ) : Module.Finite K (submoduleDep_5 p dep K N) := depInProof_91 N

variable (p dep K) in
def mvPolynomialIffAeval (N : ℝ) (b : Submodule K (DualSubmoduleDepCarrier p dep K N)) : Submodule K (idealMvPowerSeries K dep) :=
  b.dualCoannihilator.map (submoduleDep_5 p dep K N).subtype

theorem depIdentity_12 (M : Submodule K (idealMvPowerSeries K dep)) : mvPolynomialIffAeval p dep K N (natDegreeEqPolynomial p dep K N M) = M ⊓ submoduleDep_5 p dep K N := by
  rw [mvPolynomialIffAeval, natDegreeEqPolynomial, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype, inf_comm]
theorem depIdentity_34 (a b : Submodule K (DualSubmoduleDepCarrier p dep K N)) : mvPolynomialIffAeval p dep K N (a ⊔ b) = mvPolynomialIffAeval p dep K N a ⊓ mvPolynomialIffAeval p dep K N b := by
  rw [mvPolynomialIffAeval, Submodule.dualCoannihilator_sup_eq, Submodule.map_inf _ (submoduleDep_5 p dep K N).injective_subtype]
  rfl

private theorem dualCoannihilatorIdentity {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  rw [← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_sup_eq]
  simp only [Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem depIdentity_53 (a b : Submodule K (DualSubmoduleDepCarrier p dep K N)) : mvPolynomialIffAeval p dep K N (a ⊓ b) = mvPolynomialIffAeval p dep K N a ⊔ mvPolynomialIffAeval p dep K N b := by
  rw [mvPolynomialIffAeval, dualCoannihilatorIdentity, Submodule.map_sup]
  rfl
theorem depIff {a b : Submodule K (DualSubmoduleDepCarrier p dep K N)} : a ≤ b ↔ mvPolynomialIffAeval p dep K N b ≤ mvPolynomialIffAeval p dep K N a := by
  rw [mvPolynomialIffAeval, mvPolynomialIffAeval, Submodule.map_le_map_iff_of_injective (submoduleDep_5 p dep K N).injective_subtype,
    ← Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := a.dualCoannihilator), Subspace.dualCoannihilator_dualAnnihilator_eq,
    Subspace.dualCoannihilator_dualAnnihilator_eq]

private theorem depInProof_87 (b : Submodule K (DualSubmoduleDepCarrier p dep K N)) : Module.Finite K (mvPolynomialIffAeval p dep K N b) :=
  Module.Finite.map _ _

private theorem finrankIdentity_60 (b : Submodule K (DualSubmoduleDepCarrier p dep K N)) :
    Module.finrank K b + Module.finrank K (mvPolynomialIffAeval p dep K N b) = Module.finrank K (submoduleDep_5 p dep K N) := by
  rw [mvPolynomialIffAeval, Submodule.finrank_map_subtype_eq, Subspace.finrank_add_finrank_dualCoannihilator_eq]

theorem finrankBound_25 {a b : Submodule K (DualSubmoduleDepCarrier p dep K N)} {M : Submodule K (idealMvPowerSeries K dep)} (hb : M ≤ mvPolynomialIffAeval p dep K N b)
    (ha : Disjoint M (mvPolynomialIffAeval p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := depInProof_87 b
  have := depInProof_87 (a ⊔ b)
  have : Module.Finite K M := Submodule.finiteDimensional_of_le hb
  have hle : M ⊔ mvPolynomialIffAeval p dep K N (a ⊔ b) ≤ mvPolynomialIffAeval p dep K N b := sup_le hb (depIff.1 le_sup_right)
  have hdis : M ⊓ mvPolynomialIffAeval p dep K N (a ⊔ b) = ⊥ := (ha.mono_right (depIff.1 le_sup_left)).eq_bot
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq M (mvPolynomialIffAeval p dep K N (a ⊔ b))
  rw [hdis, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_mono hle
  have h3 := finrankIdentity_60 b
  have h4 := finrankIdentity_60 (a ⊔ b)
  omega

private theorem depIff_6 [DecidableEq ι] (γ : ℝ) : ∃ (w : elimInr dep → ℕ) (s : ℕ),
    ∀ Q : idealMvPowerSeries K dep, Q ∈ submoduleDep_7 p dep K 1 γ ↔ WittVectorDegrees.SupportFinsuppCondition w s Q := by
  have := Fintype.ofFinite ι
  let n := Finset.univ.sup dep
  have hn : ∀ l, dep l ≤ n := fun l => Finset.le_sup (Finset.mem_univ l)
  have honeImpl : valuationLtOne_2 (Finset.univ : Finset ι) = 1 := funext fun l => ite_eq_left (Finset.mem_univ l)
  refine ⟨depInProof_3 p n Finset.univ, (⌊γ * (p : ℝ) ^ n / p⌋ + 1).toNat, fun Q => ?_⟩
  refine forall₂_congr fun a _ => ?_
  have hw := finsuppEqPow (p := p) hn Finset.univ a
  rw [honeImpl] at hw
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ castPosOutLt, hw,
    mul_lt_mul_iff_left₀ (pow_pos castPosOutLt n)]
  rfl

theorem qMemDep_7 [DecidableEq ι] {y : Pt p ι K} {F Q : idealMvPowerSeries K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ submoduleDep_4 dep K y 1 γ) : Q ∈ submoduleDep_4 dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := depIff_6 (p := p) (dep := dep) (K := K) γ
  rw [depIff_7, hw] at h ⊢
  rw [map_mul] at h
  refine h.aInProof ?_
  have hc : constantCoeff (algebraicIndependentEqZero dep K y F) = ev K dep y F := by
    rw [constantCoeff_eq, depIdentity_14, depEqOne, Module.End.one_apply]
  rwa [hc]
end field

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
