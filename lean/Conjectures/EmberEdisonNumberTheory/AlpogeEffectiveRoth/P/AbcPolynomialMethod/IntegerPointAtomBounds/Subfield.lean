import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomialPrimeCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.AddBound

section

noncomputable section
namespace ExplicitBounds.DepZMODTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory (qMemDep_2 qMemSubmoduleDep_4 depMemSubmoduleDep_7 qMemSubmoduleDep_2
  univEqOne valueNonneg_21)

section carrierCoeff
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ}
  {L : Type} [DecidableEq L] {dep : L → ℕ} {K : Type} [CommRing K] {γ : ℝ}

private theorem subEqAddNeg_4 {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {g : ℤ} {a b : WittVector p S}
    (ha : WittVectorDegrees.AnalyticAtCondition Φ g m a) (hb : WittVectorDegrees.AnalyticAtCondition Φ g m b) : WittVectorDegrees.AnalyticAtCondition Φ g m (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.existsCharZeroIsAlgClosed

private theorem monomialMemSum_2 [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]
    [Algebra K S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0)
    {z : Pt p σ S} {g : ℤ} (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition Φ g m (z l)) (I : ProjectiveVarietiesCondition (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (mapDomainEqDegree p I l : ℤ)) :=
  depMembership_7 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem sumEqMul_15 [Fintype σ] [DecidableEq σ] (g : ℤ)
    (I : ProjectiveVarietiesCondition (fun _ : σ => m + 1)) :
    ((g * ∑ l, (mapDomainEqDegree p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * asIdealEqP p 1 I := by
  rw [depIdentity]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem monomialMemDep_4 [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : Pt p σ (idealMvPowerSeries K dep)} {g : ℤ} (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep K (m + 1) T) g m (z l))
    (I : ProjectiveVarietiesCondition (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ submoduleDep p dep K (valuationLtOne_2 T) (g * asIdealEqP p 1 I) := by
  classical
  have := Fintype.ofFinite σ
  rw [← sumEqMul_15]
  exact qMemSubmoduleDep_4 hn (monomialMemSum_2 (Φ := depInProof_4 p dep K (m + 1) T)
    (WittVectorDegrees.monotoneMvPolynomial _) (fun c => WittVectorDegrees.mvPolynomialMembership _ c) hz I c)

theorem submoduleDepMembership_29 [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : Pt p σ (idealMvPowerSeries K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p dep K (m + 1) T) g m (z l)) {A : idealMvPowerSeries K (fun _ : σ => m + 1)}
    (hA : A ∈ submoduleDep p _ K 1 γ) :
    ev K _ z A ∈ submoduleDep p dep K (valuationLtOne_2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => qMemDep_2 (fun _ => le_rfl) ?_
    (monomialMemDep_4 hn hz a _)
  exact mul_le_mul_of_nonneg_left (depIffSupport.1 hA a ha) (by exact_mod_cast hg)

theorem monomialMemSubmoduleDep_6 [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {y : Pt p L K} {z : Pt p σ (idealMvPowerSeries K dep)}
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_10 dep K (m + 1) T y) (-1) m (z l)) {I : ProjectiveVarietiesCondition (fun _ : σ => m + 1)}
    (hI : γ < asIdealEqP p 1 I) :
    ev K _ z (monomial I 1) ∈ submoduleDep_4 dep K y (valuationLtOne_2 T) γ := by
  classical
  have := Fintype.ofFinite σ
  have h := monomialMemSum_2 (K := K) (Φ := depInProof_10 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WittVectorDegrees.monotoneMvPolynomial _ hxy hP)
    (fun c => by
      change algebraicIndependentEqZero dep K y (algebraMap K _ c) ∈ (WittVectorDegrees.mvPolynomialInProof_14 K _).F 0
      rw [AlgHom.commutes]
      exact WittVectorDegrees.mvPolynomialMembership _ c) hz I 1
  rw [neg_mul] at h
  have h' := depMemSubmoduleDep_7 hn h
  rw [sumEqMul_15, Int.cast_one, one_mul] at h'
  exact qMemSubmoduleDep_2 hI h'

end carrierCoeff

private theorem qMemSubmoduleSubfield {L V : Type} [DecidableEq L] {p : ℕ}
    [Fact p.Prime] {dep : L → ℕ} {N : ℝ} {y : V → L → ℤ} {q : submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N}
    (x₀ : submoduleInProof_6 (Arithmetic.IhCases L V)) (l : List (submoduleInProof_6 (Arithmetic.IhCases L V)))
    (h0 : q ∈ Arithmetic.ConstantTuple.submoduleSubmodule_3 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ Arithmetic.ConstantTuple.submoduleSubmodule_3 p dep N y w) :
    q ∈ Arithmetic.ConstantTuple.submoduleSubmodule_3 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..),
      ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

section points
variable {ι κ φ : Type} {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def subfieldInProof_107 (i : Fin s) : Pt p ι (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ (m + 1) s)) :=
  fun l => subfieldInProof_95 (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def subfieldInProof_115 : Pt p ι (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ (m + 1) s)) :=
  fun l => subfieldInProof_95 (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem subfieldInProof_118 (i : Fin s) :
    subfieldInProof_107 (κ := κ) (φ := φ) (m := m) p i + subfieldInProof_70 (κ := κ) (φ := φ) (n := m + 1) p i =
      subfieldInProof_115 (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, subfieldInProof_107, subfieldInProof_115, subfieldInProof_70]
  abel

theorem subfieldGt_6 :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (subfieldInProof_115 (κ := κ) (φ := φ) (m := m) (s := s) p) =
      subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p (m + 1) := by
  refine algHom_ext fun v => ?_
  rw [depEqCoeff, subfieldInProof_20, rename_X]
  change (aevalIdentity p (depthInProof_3 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (.inl v.1.1)).coeff v.1.2 = _
  simp only [aevalIdentity, WittVector.coeff_mk,
    show v.1.2 < depthInProof_3 ι κ φ (m + 1) s (.inl v.1.1) from v.2, ↓reduceDIte]
  rfl

theorem subfieldGt_5 (i : Fin s) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (subfieldInProof_107 (κ := κ) (φ := φ) (m := m) p i) =
      subfieldInProof_65 (κ := κ) (φ := φ) p i := by
  refine algHom_ext fun v => ?_
  rw [depEqCoeff, subfieldInProof_65, rename_X]
  change (aevalIdentity p (depthInProof_3 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p)
    (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
  simp only [aevalIdentity, WittVector.coeff_mk,
    show v.1.2 < depthInProof_3 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2,
    ↓reduceDIte]
  rfl

private theorem depMembership_35 [Finite (BGtPrimePrimeSetoidData ι κ φ s)] (T : Finset (BGtPrimePrimeSetoidData ι κ φ s))
    (t : BGtPrimePrimeSetoidData ι κ φ s) (ht : depthInProof_3 ι κ φ (m + 1) s t = m + 1) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (depthInProof_3 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) T)
      (if t ∈ T then 1 else 0) m (subfieldInProof_95 (κ := κ) (φ := φ) (n := m + 1) p t) :=
  have := Fintype.ofFinite (BGtPrimePrimeSetoidData ι κ φ s)
  (depMembership_3 T t m).of_eqImpl (by rw [ht, Nat.sub_self, pow_zero])

theorem depSubfield_12 [Finite (BGtPrimePrimeSetoidData ι κ φ s)] (T : Finset (BGtPrimePrimeSetoidData ι κ φ s))
    (i : Fin s) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (depthInProof_3 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) T) 1 m
      (subfieldInProof_70 (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  have h t (ht : depthInProof_3 ι κ φ (m + 1) s t = m + 1) :=
    (depMembership_35 (p := p) T t ht).mono (WittVectorDegrees.monotoneMvPolynomial _) (by split_ifs <;> norm_num)
  subEqAddNeg_4 (h _ rfl) (h _ rfl)

variable [Fintype ι] [Fintype κ] [Fintype φ]

theorem depSubfield_15 (i : Fin s) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (depthInProof_3 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) Finset.univ) 1 m
      (subfieldInProof_107 (κ := κ) (φ := φ) (m := m) p i l) :=
  (depMembership_35 Finset.univ _ rfl).of_eqImpl (by simp)

theorem depSubfield_11 {i i' : Fin s} (hi : i' < i) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (depthInProof_3 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) (univFilter_5 κ i'))
      0 m (subfieldInProof_107 (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : BGtPrimePrimeSetoidData ι κ φ s) ∉ univFilter_5 κ i' := by
    simp [univFilter_5, not_le.2 hi]
  exact (depMembership_35 (univFilter_5 κ i') _ rfl).of_eqImpl (by simp [h])

theorem depSubfield_13 (i : Fin s) (y : BGtPrimePrimeSetoidData ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)])
    (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_10 (depthInProof_3 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) (univFilter_5 κ i)
      (wittVector_2 p _ y)) (-1) m (subfieldInProof_70 (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  set R := idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ (m + 1) s)
  set Φ := depInProof_10 (depthInProof_3 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (m + 1) (univFilter_5 κ i)
    (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) y)
  have hmem (t : BGtPrimePrimeSetoidData ι κ φ s) (ht : t ∈ univFilter_5 κ i)
      (hd : depthInProof_3 ι κ φ (m + 1) s t = m + 1) :
      WittVectorDegrees.AnalyticAtCondition Φ (-1) m (aevalIdentity p (depthInProof_3 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) t - wittVector_2 p R y t) := by
    have h := depMembership_9 (dep := depthInProof_3 ι κ φ (m + 1) s) (K := ResidueGeometry.PrimeFieldClosure p)
      (n := m + 1) (univFilter_5 κ i) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) y) t (m := m) (by omega)
    rw [ite_eq_left ht, hd, Nat.sub_self, pow_zero, Pt.wittVectorIdentity_4] at h
    exact h
  have hE :
      WittVectorDegrees.AnalyticAtCondition Φ (-1) m (wittVector_2 p R y (.inl l) - wittVector_2 p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have ht : WittVector.truncate (m + 1)
        (wittVector_2 p R y (.inl l) - wittVector_2 p R y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, wittVectorIdentity_5 (z' := fun _ => y (.inl l)) (hy l), sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have hmainImpl := hmem (.inl l) (by simp [univFilter_5]) rfl
  have hElimIdentity_3 := hmem (.inr (.inr (.inr (.inl (i, l))))) (by simp [univFilter_5]) rfl
  have key : subfieldInProof_70 (κ := κ) (φ := φ) (n := m + 1) p i l =
      (aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (.inl l) - wittVector_2 p R y (.inl l) -
        (aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (.inr (.inr (.inr (.inl (i, l))))) -
          wittVector_2 p R y (.inr (.inr (.inr (.inl (i, l))))))) +
      (wittVector_2 p R y (.inl l) - wittVector_2 p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    unfold subfieldInProof_70 subfieldInProof_95
    abel
  rw [key]
  exact (subEqAddNeg_4 hmainImpl hElimIdentity_3).add hE

end points

theorem explicitBounds_66 : CardMvPolynomialCondition_12 := by
  intro _ ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A ElimCardValuationSubringCondition DA _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hDepPos_3 := nBound_19 (ι := ι) (κ := κ) (φ := φ) (s := s) hn
  set hNMembership_3 := 2 * explicitBounds_12 k s * N
  set term : ProjectiveVarietiesCondition (fun _ : ι => m + 1) → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ (m + 1) s) := fun J =>
    subfieldInProof_65 (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (subfieldInProof_70 (κ := κ) (φ := φ) (n := m + 1) p i)
        (monomial J 1) with htermImpl
  set S := (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support
  have hZModIdentity_7 : subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p (m + 1) C = ∑ J ∈ S, term J := by
    rw [← subfieldGt_6 (κ := κ) (φ := φ) (m := m) (s := s) (p := p),
      ← subfieldInProof_118 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      aevalIdentity_10 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [subfieldGt_5]
  have hdegImpl (J : ProjectiveVarietiesCondition (fun _ : ι => m + 1)) : term J ∈ submoduleDep p _ _ 1 ElimCardValuationSubringCondition := by
    have hB := submoduleDepMembership_29 hDepPos_3 zero_le_one (depSubfield_15 (p := p) i) (depMembership J hC)
    have hH := monomialMemDep_4 hDepPos_3 (depSubfield_12 (p := p) Finset.univ i) J 1
    rw [subfieldGt_5, univEqOne] at hB
    rw [univEqOne] at hH
    exact qMemDep_2 (fun _ => le_rfl) (by simp) (mulMemDep hB hH)
  have hoff (J : ProjectiveVarietiesCondition (fun _ : ι => m + 1)) (hJImpl : asIdealEqP p 1 J ≤ hNMembership_3) (i' : Fin s) (hi' : i' < i) :
      term J ∈ submoduleDep p _ _ (valuationLtOne_2 (univFilter_5 κ i')) hNMembership_3 := by
    have hB := submoduleDepMembership_29 hDepPos_3 le_rfl (depSubfield_11 (p := p) hi') (depMembership J hC)
    have hH := monomialMemDep_4 hDepPos_3 (depSubfield_12 (p := p) (univFilter_5 κ i') i) J 1
    rw [subfieldGt_5] at hB
    exact qMemDep_2 (fun _ => le_rfl) (by simpa using hJImpl) (mulMemDep hB hH)
  refine ⟨S.filter (fun J => asIdealEqP p 1 J ≤ hNMembership_3), fun J hJImpl => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJImpl).2
    exact ⟨hJ', hdegImpl J, hoff J hJ'⟩
  have hsplit : subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
      ∑ J ∈ S.filter (fun J => asIdealEqP p 1 J ≤ hNMembership_3), term J * A =
        ∑ J ∈ S.filter (fun J => ¬ asIdealEqP p 1 J ≤ hNMembership_3), term J * A := by
    rw [hZModIdentity_7, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not S (fun J => asIdealEqP p 1 J ≤ hNMembership_3)]
    exact add_sub_cancel_left _ _
  rw [hsplit]
  have hptImpl (g : ι → Fin (constantTupleConstantFamily ι (m + 1) s k + 1)) :
      ∑ J ∈ S.filter (fun J => ¬ asIdealEqP p 1 J ≤ hNMembership_3), term J * A ∈
        submoduleDep_4 (depthInProof_3 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (wittVector_2 p _ (y' (.inr (.inr (i, g)))))
          (valuationLtOne_2 (univFilter_5 κ i)) hNMembership_3 := by
    have hy (l : ι) : y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
        y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
      have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
      simp only [aevalMatrixDependent, le_refl, ↓reduceIte] at h2
      exact h2.trans (hcong (.inr (.inr (i, g))) (.inl l)).symm
    refine Submodule.sum_mem _ fun J hJImpl => ?_
    have hI := monomialMemSubmoduleDep_6 hDepPos_3 (depSubfield_13 (p := p) i _ hy)
      (not_le.1 (Finset.mem_filter.1 hJImpl).2)
    have e : term J * A = ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1)
        (subfieldInProof_70 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) *
          (subfieldInProof_65 (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) * A) := by
      simp only [htermImpl]
      ring
    rw [e]
    exact mulMemDep_5 (valueNonneg_21 _) hI _
  refine ⟨Submodule.sum_mem _ fun J _ => depIffSupport_4.2 fun a ha =>
    (depIffSupport.1 (mulMemDep (hdegImpl J) hA) a ha).trans_lt hN, ?_⟩
  exact qMemSubmoduleSubfield _ _ (hptImpl _) fun w hw => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hptImpl g

end ExplicitBounds.DepZMODTheory
