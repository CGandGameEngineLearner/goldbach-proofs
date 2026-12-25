module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.TightAtom

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

abbrev depInProof (d n : ℕ) : Fin d → ℕ := fun _ => n

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def sigInProof (v : Fin 3) (e : ℕ) : Pt p (Fin 2) (idealMvPowerSeries K (depInProof 3 (m + 1))) :=
  ![sig v e (aevalIdentity p (depInProof 3 (m + 1)) K) 0, sig v e (aevalIdentity p (depInProof 3 (m + 1)) K) 1]

def succPos : elimInr (depInProof 3 (m + 1)) := ⟨(1, 0), Nat.succ_pos m⟩

def submoduleInProof_101 (s : ℝ) : Submodule K (idealMvPowerSeries K (depInProof 3 (m + 1))) := restrictSupport K {a | s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m}

def submoduleInProof_122 (v : Fin 3) (e : ℕ) (g : ℝ) : Submodule K (idealMvPowerSeries K (depInProof 2 (m + 1))) :=
  ⨅ I : ProjectiveVarietiesCondition (depInProof 2 (m + 1)), (submoduleInProof_101 p K m (g - (e + m + 1) * asIdealEqP p 1 I)).comap
    ((ev K _ (sigInProof p K m v e)).toLinearMap ∘ₗ D p K I)

def submoduleInProof_14 (r : ℕ) (l T s : ℝ) : Submodule K (idealMvPowerSeries K (depInProof 2 (m + 1))) :=
  (⨅ i : Fin 2, submoduleDep p _ K (valuationLtOne_2 {i}) (T * (l + s))) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), submoduleInProof_122 p K m v e (T * ((e - 1) * l - s * e))

def submoduleInProof_123 (r : ℕ) (l T s δ : ℝ) : Submodule K (idealMvPowerSeries K (depInProof 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ submoduleInProof_14 p K m r l T s, ∃ A ∈ submoduleDep p _ K 1 δ, x = P * A}

variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : idealMvPowerSeries K (depInProof 2 (m + 1))}

theorem submoduleIffSig {v : Fin 3} {e : ℕ} {g : ℝ} : P ∈ submoduleInProof_122 p K m v e g ↔
    ∀ I, ev K _ (sigInProof p K m v e) (D p K I P) ∈ submoduleInProof_101 p K m (g - (e + m + 1) * asIdealEqP p 1 I) := by
  simp [submoduleInProof_122, Submodule.mem_iInf]

theorem pMemSubmodule : P ∈ submoduleInProof_14 p K m r l T s ↔ (∀ i : Fin 2, P ∈ submoduleDep p _ K (valuationLtOne_2 {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ submoduleInProof_122 p K m v e (T * ((e - 1) * l - s * e)) := by
  simp [submoduleInProof_14, Submodule.mem_iInf]

omit [Fact p.Prime] in
private theorem submoduleIffSupport {Q : idealMvPowerSeries K (depInProof 3 (m + 1))} :
    Q ∈ submoduleInProof_101 p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := Iff.rfl

omit [Fact p.Prime] in
private theorem qMemSubmodule {Q : idealMvPowerSeries K (depInProof 3 (m + 1))} (h : Q ∈ submoduleInProof_101 p K m s) (hs : s' ≤ s) :
    Q ∈ submoduleInProof_101 p K m s' :=
  submoduleIffSupport.2 fun a ha => hs.trans (submoduleIffSupport.1 h a ha)

omit [Fact p.Prime] in
private theorem qMemSubmodule_3 (Q : idealMvPowerSeries K (depInProof 3 (m + 1))) (hs : s ≤ 0) : Q ∈ submoduleInProof_101 p K m s :=
  submoduleIffSupport.2 fun _ _ => hs.trans (by positivity)

omit [Fact p.Prime] in
private theorem mulMemSubmodule_9 {Q R : idealMvPowerSeries K (depInProof 3 (m + 1))} (h : Q ∈ submoduleInProof_101 p K m s) (h' : R ∈ submoduleInProof_101 p K m s') :
    Q * R ∈ submoduleInProof_101 p K m (s + s') := by
  refine submoduleIffSupport.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := supportEqAdd ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (submoduleIffSupport.1 h b hb) (submoduleIffSupport.1 h' c hc)

private theorem depBound {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : idealMvPowerSeries K dep}
    (h : Q ∈ submoduleDep p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hγ

private theorem depMembership_2 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  simpa using powMemDep (p := p) (ω := ω) (γ := 0) (Q := (0 : idealMvPowerSeries K dep)) (zero_mem _) 0

private theorem valueNonneg_32 {ι : Type} {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) : 0 ≤ asIdealEqP p 1 a :=
  degreeNonneg (fun _ => zero_le_one) a

private theorem pMemSubmodule_8 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ submoduleInProof_122 p K m v e g) (hg : g' ≤ g) :
    P ∈ submoduleInProof_122 p K m v e g' :=
  submoduleIffSig.2 fun I => qMemSubmodule (submoduleIffSig.1 h I) (by linarith)

private theorem pMemSubmodule_6 (v : Fin 3) (e : ℕ) (P : idealMvPowerSeries K (depInProof 2 (m + 1))) : P ∈ submoduleInProof_122 p K m v e 0 := by
  refine submoduleIffSig.2 fun I => qMemSubmodule_3 _ ?_
  have : 0 ≤ ((e : ℝ) + m + 1) * asIdealEqP p 1 I := mul_nonneg (by positivity) (valueNonneg_32 I)
  linarith

theorem mulMemSubmodule_18 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ submoduleInProof_122 p K m v e g) (h' : P' ∈ submoduleInProof_122 p K m v e g') :
    P * P' ∈ submoduleInProof_122 p K m v e (g + g') := by
  refine submoduleIffSig.2 fun I => ?_
  rw [mulEqHasAntidiagonal, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hI : asIdealEqP p 1 I = asIdealEqP p 1 q.1 + asIdealEqP p 1 q.2 := by
    rw [← mLeAdd, Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  rw [map_mul]
  refine qMemSubmodule (mulMemSubmodule_9 (submoduleIffSig.1 h q.1) (submoduleIffSig.1 h' q.2)) (le_of_eq ?_)
  rw [hI]; ring

theorem submoduleMembership_31 {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ submoduleInProof_122 p K m v e g) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    D p K I P ∈ submoduleInProof_122 p K m v e (g - (e + m + 1) * asIdealEqP p 1 I) := by
  refine submoduleIffSig.2 fun J => ?_
  rw [← Module.End.mul_apply, mulEqDepIdentity, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (qMemSubmodule (submoduleIffSig.1 h L) (le_of_eq ?_))
  have htwImpl : mapDomainEqDegree p L = mapDomainEqDegree p J + mapDomainEqDegree p I := by simpa using hL
  have hdegImpl : asIdealEqP p 1 L = asIdealEqP p 1 J + asIdealEqP p 1 I := by
    simp only [depIdentity, htwImpl, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hdegImpl]; ring

theorem addMemSubmodule_7 : (1 : idealMvPowerSeries K (depInProof 2 (m + 1))) ∈ submoduleInProof_14 p K m r l 0 s := by
  refine pMemSubmodule.2 ⟨fun i => ?_, fun v e _ _ => ?_⟩
  · rw [zero_mul]; exact depMembership_2
  · rw [zero_mul]; exact pMemSubmodule_6 v e 1

theorem mulMemSubmodule_24 (h : P ∈ submoduleInProof_14 p K m r l T s) (h' : P' ∈ submoduleInProof_14 p K m r l T' s) : P * P' ∈ submoduleInProof_14 p K m r l (T + T') s := by
  obtain ⟨hd, hvImpl⟩ := pMemSubmodule.1 h
  obtain ⟨hd', hv'⟩ := pMemSubmodule.1 h'
  refine pMemSubmodule.2 ⟨fun i => ?_, fun v e he torsionPoints_2 => ?_⟩
  · rw [add_mul]; exact mulMemDep (hd i) (hd' i)
  · rw [add_mul]; exact mulMemSubmodule_18 (hvImpl v e he torsionPoints_2) (hv' v e he torsionPoints_2)

theorem submoduleMembership_23 (h : P ∈ submoduleInProof_14 p K m r l T s) {I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))} (hI : 2 * (m + 1) * asIdealEqP p 1 I ≤ T) :
    D p K I P ∈ submoduleInProof_14 p K m r l T (s + 1) := by
  obtain ⟨hd, hvImpl⟩ := pMemSubmodule.1 h
  have hI0 : 0 ≤ asIdealEqP p 1 I := valueNonneg_32 I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  refine pMemSubmodule.2 ⟨fun i => depBound (depMembership I (hd i)) ?_, fun v e he torsionPoints_2 => pMemSubmodule_8 (submoduleMembership_31 (hvImpl v e he torsionPoints_2) I) ?_⟩
  · have : 0 ≤ asIdealEqP p (valuationLtOne_2 {i}) I := degreeNonneg (fun l => by unfold valuationLtOne_2; split_ifs <;> norm_num) I
    linarith
  · have heImpl : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2     * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) *     asIdealEqP p 1 I ≤ 2 * (m + 1) * e * asIdealEqP p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * asIdealEqP p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    linarith

theorem submoduleBound_33 (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    submoduleInProof_14 p K m r l T' s ≤ submoduleInProof_14 p K m r l T (s + 1) := by
  intro P h
  obtain ⟨hdegImpl, hvImpl⟩ := pMemSubmodule.1 h
  refine pMemSubmodule.2 ⟨fun i => depBound (hdegImpl i) ?_, fun v e he torsionPoints_2 => pMemSubmodule_8 (hvImpl v e he torsionPoints_2) ?_⟩
  · have : T' * (l + s) ≤ T * (l + s) := mul_le_mul_of_nonneg_right hT (by linarith)
    linarith
  · have heImpl : (1 : ℝ) ≤ e := by exact_mod_cast he
    have h1 : (T - T') * l * (e -     1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right hd (by linarith)
    have h2 : 0 ≤ (T - T') * s * e    := mul_nonneg (mul_nonneg (by linarith) hs) (by linarith)
    linarith

theorem submoduleLeAdd : submoduleInProof_14 p K m r l T s ≤ submoduleDep p _ K 1 (2 * (T * (l + s))) := by
  intro P h
  obtain ⟨hd, -⟩ := pMemSubmodule.1 h
  refine depIffSupport.2 fun a ha => ?_
  have hsum : asIdealEqP p 1 a = asIdealEqP p (valuationLtOne_2 {0}) a + asIdealEqP p (valuationLtOne_2 {1}) a := by
    simp [depIdentity, valuationLtOne_2, Fin.sum_univ_two]
  have h0 := depIffSupport.1 (hd 0) a ha
  have h1 := depIffSupport.1 (hd 1) a ha
  linarith

variable (p m) in
private def depInProof_41 (v : elimInr (depInProof 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem univGt (σ : ℤ) (t : Fin 3) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) (if t = 1 then 0 else σ) m (aevalIdentity p (depInProof 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < depInProof 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : elimInr (depInProof 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aevalIdentity p (depInProof 3 (m + 1)) K t).coeff j = X w := by
    rw [aevalIdentity, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * depInProof_41 p m w := by
    by_cases ht : t = 1 <;> simp [depInProof_41, w, ht]
  rw [hc, hw]
  exact WittVectorDegrees.mvPolynomialMembership_2 (R := K) (fun v => σ * depInProof_41 p m v) w

private theorem univSig (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) σ m (sigInProof p K m v e i) := by
  have h0 := univGt (p := p) (K := K) (m := m) σ 0
  have h1 := univGt (p := p) (K := K) (m := m) σ 1
  have h2 := univGt (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hl := ((h1.pow e).mul h2).of_eqImpl (δ := σ) (by ring)
  have hsub := hl.add h0.existsCharZeroIsAlgClosed
  rw [← sub_eq_add_neg] at hsub
  fin_cases v <;> fin_cases i
  exacts [hl, h0, h0, hl, hsub, h0]

private theorem finsuppEqSum_12 {v : Fin 3} {e : ℕ} {a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))} {c : K}
    {b : ProjectiveVarietiesCondition (depInProof 3 (m + 1))} (hb : b ∈ (ev K _ (sigInProof p K m v e) (monomial a c)).support) :
    Finsupp.weight (depInProof_41 p m) b = ∑ i, (mapDomainEqDegree p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (depInProof_41 p m) b ≤ σ * ∑ i, (mapDomainEqDegree p a i : ℤ) := by
    intro σ
    have logHeightLeFinrank : ev K _ (sigInProof p K m v e) (monomial a c) ∈
        (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v).F (σ * ∑ i, (mapDomainEqDegree p a i : ℤ)) := by
      refine depMembership_7 (K := K) (dep := depInProof 2 (m + 1)) (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) (WittVectorDegrees.monotoneMvPolynomial _)
        (fun c => ?_) (z := sigInProof p K m v e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WittVectorDegrees.mvPolynomialMembership _ c
      · exact univSig σ v e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WittVectorDegrees.mvPolynomialIffSupport.1 logHeightLeFinrank b hb
    have hσ : Finsupp.weight (fun v => σ * depInProof_41 p m v) b = σ * Finsupp.weight (depInProof_41 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

private theorem finsuppIdentity_32 {v : Fin 3} {e : ℕ} {I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))} {b : ProjectiveVarietiesCondition (depInProof 3 (m + 1))}
    (hb : b ∈ (ev K _ (sigInProof p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, asIdealEqP p 1 a = (Finsupp.weight (depInProof_41 p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + asIdealEqP p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htwImpl⟩ := addIdentity_12 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsuppEqSum_12 hb']
  simp only [depIdentity, htwImpl, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem pMemSubmodule_5 {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ submoduleInProof_122 p K m v e g)
    (hP : ∀ a ∈ P.support, asIdealEqP p 1 a = γ) (hP' : ∀ a ∈ P'.support, asIdealEqP p 1 a ≠ γ) : P ∈ submoduleInProof_122 p K m v e g := by
  refine submoduleIffSig.2 fun I => submoduleIffSupport.2 fun b hb => submoduleIffSupport.1 (submoduleIffSig.1 h I) b ?_
  have hb' : b ∉ (ev K _ (sigInProof p K m v e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := finsuppIdentity_32 hb
    obtain ⟨a', ha', hd'⟩ := finsuppIdentity_32 hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

theorem submoduleDistinct (h : P ∈ submoduleInProof_14 p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ submoduleInProof_14 p K m r l T s ∧ P₁ ∈ submoduleDep_2 p _ K 1 γ := by
  classical
  obtain ⟨hd, hvImpl⟩ := pMemSubmodule.1 h
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * natDegreeBound p v) (asIdealEqP p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if asIdealEqP p 1 a = asIdealEqP p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, asIdealEqP p 1 a = asIdealEqP p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have hrestImpl : ∀ a ∈ (P - P₁).support, asIdealEqP p 1 a ≠ asIdealEqP p 1 a₀ := fun a ha hdegImpl => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hdegImpl, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, asIdealEqP p 1 a₀, fun hz => ?_, pMemSubmodule.2 ⟨fun i => ?_, fun v e he torsionPoints_2 => ?_⟩,
    depIffSupport_2.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  · exact depIffSupport.2 fun a ha => depIffSupport.1 (hd i) a (hsupp a ha).2
  · refine pMemSubmodule_5 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrestImpl
    rw [add_sub_cancel]
    exact hvImpl v e he torsionPoints_2

theorem mulMemSubmodule_25 (h : P ∈ submoduleInProof_123 p K m r l T s δ) (h' : P' ∈ submoduleInProof_123 p K m r l T' s δ') :
    P * P' ∈ submoduleInProof_123 p K m r l (T + T') s (δ + δ') := by
  have hmul : submoduleInProof_123 p K m r l T s δ * submoduleInProof_123 p K m r l T' s δ' ≤ submoduleInProof_123 p K m r l (T + T') s (δ + δ') := by
    rw [submoduleInProof_123, submoduleInProof_123, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨Q, hQ, A, hA, rfl⟩, _, ⟨Q', hQ', A', hA', rfl⟩, rfl⟩
    exact ⟨Q * Q', mulMemSubmodule_24 hQ hQ', A * A', mulMemDep hA hA', by ring⟩
  exact hmul (Submodule.mul_mem_mul h h')

theorem powMemSubmodule_8 (h : P ∈ submoduleInProof_123 p K m r l T s δ) (k : ℕ) : P ^ k ∈ submoduleInProof_123 p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, addMemSubmodule_7, 1, depMembership_2, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact mulMemSubmodule_25 ih h

theorem submoduleBound_40 (h : submoduleInProof_14 p K m r l T s ≤ submoduleInProof_14 p K m r l T' s') (hδ : δ ≤ δ') :
    submoduleInProof_123 p K m r l T s δ ≤ submoduleInProof_123 p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨Q, hQ, A, hA, rfl⟩
  exact ⟨Q, h hQ, A, depBound hA hδ, rfl⟩

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
