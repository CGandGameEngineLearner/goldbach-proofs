import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.SubmoduleSubfield
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.SubfieldSupMono
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

section

noncomputable section
namespace ExplicitBounds.DepZMODTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def elimInrDep_8 (l : L) (h : 0 < dep l) : elimInr dep := ⟨(l, 0), h⟩

omit [Fact p.Prime] in
private theorem aevalIdentityEqBottom (l : L) (h : 0 < dep l) :
    (aevalIdentity p dep K l).coeff 0 = X (elimInrDep_8 l h) := by
  simp [aevalIdentity, WittVector.coeff_mk, h, elimInrDep_8]

theorem depIdentity_101 (y : L → ℤ) (l : L) (h : 0 < dep l) :
    algebraicIndependentEqZero dep K (wittVector_2 p K y) (X (elimInrDep_8 l h)) = (y l : idealMvPowerSeries K dep) + X (elimInrDep_8 l h) := by
  rw [algebraicIndependentEqZero, Pt.wittVectorIdentity_4, depEqCoeff]
  change ((wittVector_2 p (idealMvPowerSeries K dep) y + aevalIdentity p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, wittVectorIdentity_8, aevalIdentityEqBottom l h]

private theorem evalMemSubmoduleDep {ι : Type} (hω : ∀ l, 0 ≤ ω l)
    (ψ : MvPolynomial ι ℤ →+* idealMvPowerSeries K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : idealMvPowerSeries K dep) ∈ submoduleDep_3 p dep K ω 1) (F : MvPolynomial ι ℤ) :
    ψ F - ((eval g F : ℤ) : idealMvPowerSeries K dep) ∈ submoduleDep_3 p dep K ω 1 := by
  have mul {Q : idealMvPowerSeries K dep} (R : idealMvPowerSeries K dep) (hQ : Q ∈ submoduleDep_3 p dep K ω 1) : Q * R ∈ submoduleDep_3 p dep K ω 1 := by
    simpa using mulMemDep_4 hQ (depIffSupport_3.2 fun a _ => degreeNonneg hω a : R ∈ submoduleDep_3 p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact add_mem hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : idealMvPowerSeries K dep) =
        (ψ F - ((eval g F : ℤ) : idealMvPowerSeries K dep)) * ψ (X l) +
          (ψ (X l) - (g l : idealMvPowerSeries K dep)) * ((eval g F : ℤ) : idealMvPowerSeries K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact add_mem (mul _ hF) (mul _ (h l))

theorem depMemSubmoduleDep_29 {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1)
    (j : ℕ) : ((X (elimInrDep_8 l h) ^ p ^ m) ^ j : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * natDegreeBound p (elimInrDep_8 l h)) = ω l := by
    change ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact powMemDep_2 (e ▸ SigDepTheory.depMemSubmoduleDep_2 (p := p) (K := K) (ω := ω) (elimInrDep_8 l h) (p ^ m)) j

theorem powMemSubmoduleDep_7 [Finite L] (hω : ∀ l, 0 ≤ ω l)
    {y : Pt p L K} {Q : idealMvPowerSeries K dep} (h : algebraicIndependentEqZero dep K y Q ∈ submoduleDep_3 p dep K ω 1) {a : ℕ} {θ : ℝ}
    (hθ : θ < a) (R R' : idealMvPowerSeries K dep) : R * Q ^ a * R' ∈ submoduleDep_4 dep K y ω θ := by
  classical
  have := Fintype.ofFinite L
  rw [mul_comm R, mul_assoc]
  refine mulMemDep_5 hω ?_ _
  rw [submoduleDep_4, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact SigDepTheory.qMemSubmoduleDep_2 (powMemDep_5 h a) (by rwa [mul_one])

variable {ι κ φ : Type} {m s : ℕ}

theorem wittVectorMemSubmoduleDep_3 {T : Finset (BGtPrimePrimeSetoidData ι κ φ s)}
    (hT : ∀ l, Sum.inl l ∈ T) (y : BGtPrimePrimeSetoidData ι κ φ s → ℤ) (F : MvPolynomial ι ℤ) :
    algebraicIndependentEqZero (depthInProof_3 ι κ φ (m + 1) s) _ (wittVector_2 p _ y) (subfieldInProof_20 p (m + 1)
             (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ (m + 1) s)) ∈
        submoduleDep_3 p _ _ (valuationLtOne_2 T) 1 := by
  refine evalMemSubmoduleDep (SigDepTheory.valueNonneg_21 T)
    ((((algebraicIndependentEqZero (depthInProof_3 ι κ φ (m + 1) s) _ (wittVector_2 p _ y)).comp ((subfieldInProof_20 p (m + 1)).comp
      (grpOver p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p)))).toRingHom).comp
        (MvPolynomial.map (Int.castRingHom _))) _ (fun l => ?_) F
  have h0 : 0 < depthInProof_3 ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p (m + 1)
      ((aevalIdentity p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) l).coeff 0) = X (elimInrDep_8 _ h0) := by
    rw [aevalIdentityEqBottom l (Nat.succ_pos m)]
    exact rename_X _ _
  have e3Impl : ((y (.inl l) : ℤ) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ (m + 1) s)) ^ p ^ m =
      y (.inl l) :=
    map_intCast (iterateFrobenius (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ (m + 1) s)) p m) _
  change algebraicIndependentEqZero (depthInProof_3 ι κ φ (m + 1) s) _ (wittVector_2 p _ y) (subfieldInProof_20 p (m + 1)
    (grpOver p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p)
      (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, grpOver, aeval_X, map_pow, map_pow, e2, depIdentity_101, Nat.add_sub_cancel,
    add_pow_char_pow, e3Impl, add_sub_cancel_left]
  have := SigDepTheory.qMemSubmoduleDep_5
    (depMemSubmoduleDep_29 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ω := valuationLtOne_2 T) h0 rfl 1)
  simpa [valuationLtOne_2, hT l] using this

theorem supLeSupRight : CardMvPolynomialCondition_13 := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hu hy i f gg E A DA _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have idealIdentity_2 : ∀ v l, aevalMatrixDependent (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l
      [ZMOD (p : ℤ) ^ depthInProof_3 ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold depthInProof_3; split <;> omega))
  have logDetGt := (subfieldSupMono ι κ φ (m + 1) s k (fun _ => 0) u p hn (fun _ => by simp)
    hu).1 i i.2 f
  have iU := fun y : BGtPrimePrimeSetoidData ι κ φ s → ℤ => wittVectorMemSubmoduleDep_3 (p := p) (m := m)
    (T := univFilter_5 (ι := ι) (φ := φ) κ i) (fun l => by simp [univFilter_5]) y (u i f)
  generalize subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p (m + 1)
    (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U at logDetGt iU ⊢
  have h0 : 0 < depthInProof_3 ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have hSubfieldIdentity_8 := fun y => depIdentity_101 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) y _ h0
  have hDepMembershipIdentity := fun ω j => depMemSubmoduleDep_29 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ω := ω) (m := 0)
    h0 rfl j
  simp only [pow_zero, pow_one] at hDepMembershipIdentity
  generalize (X (elimInrDep_8 _ h0) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 ι κ φ (m + 1) s)) = π at hSubfieldIdentity_8 hDepMembershipIdentity
  have hBottomEqBy : π ∈ submoduleDep p _ _ 1 k := by
    have := SigDepTheory.qMemSubmoduleDep (hDepMembershipIdentity 1 1)
    rw [pow_one] at this
    exact depBound_6 (by simpa using hk) this
  refine submoduleSubfieldIffSubmoduleDep.1 ?_
  rw [submoduleSubfieldIdentity_6, ← add_sub_cancel π U, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hOT : π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDep_5 p (depthInProof_3 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) N :=
    SigDepTheory.qMemSubmoduleDep_3 (mulMemDep (mulMemDep (powMemDep hBottomEqBy j) (powMemDep (sub_mem logDetGt hBottomEqBy) _)) hA) (by
      rw [Nat.cast_sub hjE]
      linarith)
  by_cases hj' : (gg + explicitBounds_12 k s) * N < j
  · refine Submodule.mem_sup_right (submoduleSubfieldIffSubmoduleDep.2 ⟨hOT, hmono p _ _ _ _ _ _
      (fun l _ => idealIdentity_2 (.inl ()) l) subset_rfl ?_⟩)
    have e : wittVector_2 p (ResidueGeometry.PrimeFieldClosure p)
        (aevalMatrixDependent (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    change π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, depIdentity_9, mul_assoc]
    refine SigDepTheory.mulMemSubmoduleDep (SigDepTheory.valueNonneg_21 _)
      (SigDepTheory.qMemSubmoduleDep_2 (SigDepTheory.qMemSubmoduleDep_5 (hDepMembershipIdentity _ j)) ?_) _
    simpa [valuationLtOne_2] using hj'
  · have idx (y : BGtPrimePrimeSetoidData ι κ φ s → ℤ)
        (e : y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f)) :
        π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDep_4 (depthInProof_3 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p)
          (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) y) (valuationLtOne_2 (univFilter_5 κ i)) (2 * explicitBounds_12 k s * N) := by
      have h1 : π ∈ submoduleDep_3 p _ _ (valuationLtOne_2 (univFilter_5 κ i)) 1 := by
        simpa [valuationLtOne_2, univFilter_5] using SigDepTheory.qMemSubmoduleDep_5 (hDepMembershipIdentity (valuationLtOne_2 (univFilter_5 κ i)) 1)
      refine powMemSubmoduleDep_7 (SigDepTheory.valueNonneg_21 _) ?_ ?_ _ _
      · rw [map_sub, hSubfieldIdentity_8, ← sub_sub, e]
        exact sub_mem (iU y) h1
      · rw [Nat.cast_sub hjE]
        linarith
    have normLePow (g) : π ^ j * (U - π) ^ (E - j) * A ∈ submoduleSubfield_28 p (depthInProof_3 ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (univFilter_5 κ i) (2 * explicitBounds_12 k s))) :=
      submoduleSubfieldIffSubmoduleDep.2 ⟨hOT, hmono p _ _ _ _ _ _ (fun l _ => idealIdentity_2 (.inr (.inr (i, g))) l)
        subset_rfl (idx _ (by simp only [aevalMatrixDependent]))⟩
    refine Submodule.mem_sup_left (qMemSubmoduleSubfield_4 (normLePow _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact normLePow g

end ExplicitBounds.DepZMODTheory
