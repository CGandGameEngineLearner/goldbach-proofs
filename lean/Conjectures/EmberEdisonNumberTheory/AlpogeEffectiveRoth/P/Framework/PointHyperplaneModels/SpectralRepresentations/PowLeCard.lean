module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.ConCardSdiffOfSubset
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.Approx

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms

theorem powEqMatrix_7 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' x : X} (h : n ⊞₂ n' = 0)
    (hx : IdealIndRenameBindData n n' x) (a b : ℝ≥0) :
    radius (x ⊞₂ a • n ⊞₂ b • n') ^ 2 = radius x ^ 2 + 2 * (a - b) * conePairing x n + (a - b) ^ 2 * radius n ^ 2 := by
  have hn : IdealIndRenameBindData n n' (a • n) := (matrixIdentitySmul h).smul a
  have h₁ : conePairing (x ⊞₂ a • n) n + conePairing (x ⊞₂ a • n) n' = 0 := IdealIndRenameBindData.box h hx hn
  have h₂ := IdealIndRenameBindData.matrixIdentity_15 h hx hn
  rw [matrixIdentity_2, matrixEqPow, matrixIdentity, matrixIdentity n x] at h₂
  rw [powEqMatrix, powEqMatrix, valuationIdentity_3, valuationIdentity_3, matrixIdentity_2, matrixIdentity_2, (matrixIdentity_21 h).1,
    show conePairing (x ⊞₂ a • n) n' = -(conePairing x n + a * radius n ^ 2) by linarith]
  ring

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → OneCoordFiltration M} {n n' : OneCoordFiltration M}

omit [Infinite K] in
theorem iffStepAddComm (h : L2Filtration.IsOpposite n n') {x : OneCoordFiltration M} : L2Filtration.PairingsCancelOnSteps n n' x ↔ IdealIndRenameBindData n n' x := h.sEqStep x
omit [Infinite K] in
theorem evalIffSmul_4 (h : L2Filtration.IsOpposite n n') : L2Filtration.IsOpposite n' n := (boxMidIdentityEq _ _).trans h

theorem matrixIdentity_468 (h : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (s) :
    conePairing (frobeniusLimit p N z s) n = ∑ v ∈ N, conePairing (z v) n := by
  have h₁ := matrixBound_6 p N z s n
  have h₂ := matrixBound_6 p N z s n'
  have h₃ := h.matrixNonpos (frobeniusLimit p N z s)
  have h₄ : ∑ v ∈ N, conePairing (z v) n + ∑ v ∈ N, conePairing (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v hvImpl => (h.sEqStep _).1 (hk v hvImpl)
  linarith

theorem powEqMatrix_6 (h : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (a b : OnePoint K → ℝ≥0) (s) :
    radius (frobeniusLimit p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = radius (frobeniusLimit p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, conePairing (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * radius n ^ 2 := by
  have hk' : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n' n (z v ⊞₂ a v • n) := fun v hvImpl => (iffStepAddComm (evalIffSmul_4 h)).2
    (IdealIndRenameBindData.box h ((iffStepAddComm h).1 (hk v hvImpl)) ((matrixIdentitySmul h).smul _)).symm
  rw [sumIdentity_6 p N _ s (evalIffSmul_4 h) hk' b, sumIdentity_6 p N z s h hk a,
    powEqMatrix_7 h ((iffStepAddComm h).1 (onePointLab p N z s h hk)), matrixIdentity_468 h hk]

section cardEraseOfMem
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem sumEqOne_6 (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem onePointEqSum (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase _ _ ha, ite_eq_left rfl, zero_add,
    Finset.sum_congr rfl (g := fun _ => c) fun v hvImpl => ite_eq_right (Finset.ne_of_mem_erase hvImpl), Finset.sum_const,
    Finset.card_erase_of_mem ha, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_sub (Finset.card_pos.2 ⟨a, ha⟩), Nat.cast_one]

theorem eraseBound_2 (h : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (ha : a ∈ N) (hza : z a = n)
    {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    radius (frobeniusLimit p N z s) ≤ ∑ v ∈ N.erase a, radius (z v ⊞₂ c • n) := by
  set u : OnePoint K → OneCoordFiltration M := fun v => if v = a then 0 else z v ⊞₂ c • n with hu
  have hku : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (u v) := fun v hvImpl => (iffStepAddComm h).2 <| by
    simp only [hu]
    split_ifs
    exacts [evalIff_2 _ _, IdealIndRenameBindData.box h ((iffStepAddComm h).1 (hk v hvImpl)) ((matrixIdentitySmul h).smul _)]
  have e : ∀ v ∈ N, z v = u v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else c) • n' := by
    intro v hvImpl
    by_cases hva : v = a
    · simp [hu, hva, hza]
    · simpa [hu, hva] using
        (IdealIndRenameBindData.equivEqZero (valueEqZero_12 h c) (x := z v) (((iffStepAddComm h).1 (hk v hvImpl)).stepCondition c)).symm
  have h₁ := powEqMatrix_6 (p := p) h hku (fun v => if v = a then 1 else 0) (fun v => if v = a then 0 else c) s
  rw [← rangeConditionOnePointEq p N z _ s e, sumEqOne_6 ha, onePointEqSum ha, hc] at h₁
  have h₂ : radius (frobeniusLimit p N z s) = radius (frobeniusLimit p N u s) :=
    (sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 (by simpa using h₁)
  refine h₂.trans_le ((sumBound_5 p N u s).trans_eq ?_)
  rw [← Finset.add_sum_erase _ _ ha, show u a = 0 from ite_eq_left rfl, valueEqZero_8, zero_add]
  exact Finset.sum_congr rfl fun v hvImpl => congrArg radius (ite_eq_right (Finset.ne_of_mem_erase hvImpl))

theorem powBoundInProof_325 {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ} (hm : ∀ v ∈ N, radius (z v) ^ 2 = m)
    (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → conePairing (z v) (z v') = t) (s) :
    radius (frobeniusLimit p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  obtain ⟨M', d, V', hd⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M (z a)
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have h₁ := eraseBound_2 (p := p) (z := fun v => d.mapFiltration (z v)) hd.topInProof (fun v _ => hd.comapBound _) ha rfl
    (c := (q : ℝ≥0)⁻¹) (by rw [hq]; push_cast; field_simp; ring) s
  set r := √(m + m / q ^ 2 + 2 * t / q) with hr
  have powNeZero : ∀ v ∈ N.erase a, radius (d.mapFiltration (z v) ⊞₂ (q : ℝ≥0)⁻¹ • d.mapFiltration (z a)) ^ 2 = m + m / q ^ 2 + 2 * t / q := by
    intro v hvImpl
    have hNMembership := Finset.mem_of_mem_erase hvImpl
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_2, hd.lowIdentity, matrixIdentityLipschitzWithEq, matrixIdentityLipschitzWithEq, mul_pow, hm v hNMembership, hm a ha,
      ht v hNMembership a ha (Finset.ne_of_mem_erase hvImpl)]
    push_cast
    ring
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < (N.erase a).card by rw [Finset.card_erase_of_mem ha]; omega)
  have hr2Impl : r ^ 2 = m + m / q ^ 2 + 2 * t / q := Real.sq_sqrt (powNeZero b hb ▸ sq_nonneg _)
  rw [Finset.sum_congr rfl (g := fun _ => r) fun v hvImpl => by rw [hr, ← powNeZero v hvImpl, Real.sqrt_sq (valueNonneg _)],
    Finset.sum_const, Finset.card_erase_of_mem ha, hq, Nat.add_sub_cancel, nsmul_eq_mul] at h₁
  calc radius (frobeniusLimit p N z s) ^ 2 ≤ (q * r) ^ 2 :=
        pow_le_pow_left₀ (valueNonneg _) ((smulContLe p N z s d s).trans h₁) 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by rw [mul_pow, hr2Impl]; field_simp

theorem powEqCard_6 (h : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (h0 : ∀ v ∈ N, conePairing (z v) n = 0)
    (ha : a ∈ N) (hya : y a = z a ⊞₂ n) (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    radius (frobeniusLimit p N y s) ^ 2 = radius (frobeniusLimit p N z s) ^ 2 + (N.card - 2) ^ 2 * radius n ^ 2 := by
  have e : ∀ v ∈ N, y v = z v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else 1 : ℝ≥0) • n' := by
    intro v hvImpl
    by_cases hva : v = a
    · simp [hva, hya]
    · simp [hva, hy v hvImpl hva]
  rw [rangeConditionOnePointEq p N y _ s e, powEqMatrix_6 h hk, sumEqOne_6 ha, onePointEqSum ha, Finset.sum_eq_zero h0]
  push_cast
  ring
end cardEraseOfMem

omit [Infinite K] in
theorem existsSub_11 (hM : M.mass = 1) {b b' : OneCoordFiltration M} (h : L2Filtration.IsOpposite b b') :
    ∃ (M' : FiniteMassSubmoduleSystem.{0} K) (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem) (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
      (c : FiniteMassSubmoduleSystem.LaxHom M M'), FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c b (FiniteMassSubmoduleSystem.mapFiltration φ hφ b') ∧
        ∀ x, L2Filtration.PairingsCancelOnSteps b b' x → c.mapFiltration x = FiniteMassSubmoduleSystem.mapFiltration φ hφ x := by
  let a : Action PUnit.{1} M :=
    { hom _ := { app ι _ := BoundedLatticeHom.id _, app_map _ _ := rfl, app_comap _ _ := rfl }
      one _ _ _ := rfl, mul _ _ _ _ _ := rfl, rank_hom_app _ _ _ _ := rfl }
  obtain ⟨T, E, c, h₁, h₂, -⟩ := existsExtSrc (FamIsClosedIInterData.dataAt ⟨M, a, hM⟩) b b' h (fun _ => rfl) fun _ => rfl
  exact ⟨T.src.M, E.i.hom, E.i.logLeNatAbs Unit, c.toLaxHom, h₁, h₂⟩

theorem powLeCard_4 (hM : M.mass = 1) {m : ℝ} (hy : OnePointTopNormConData N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, conePairing (z v) (y v') = 0) (s) :
    radius (frobeniusLimit p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤ radius (frobeniusLimit p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have ho := hy.topInProof a ha b hb hab
  obtain ⟨M', φ, hφ, c, hc, hi⟩ := existsSub_11 hM ho
  have mulLeCast : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps (y a) (y b) (z v) := fun v hvImpl =>
    (ho.sEqStep _).2 (by rw [h0 v hvImpl a ha, h0 v hvImpl b hb, add_zero])
  have caImpl : c.mapFiltration (y a) = FiniteMassSubmoduleSystem.mapFiltration φ hφ (y a) := hi _ ((iffStepAddComm ho).2 (matrixIdentitySmul ho))
  have comapIffValuation : ∀ v ∈ N, v ≠ a → c.mapFiltration (y v) = FiniteMassSubmoduleSystem.mapFiltration φ hφ (y b) := fun v hvImpl hva => by
    have hav := hy.topInProof a ha v hvImpl hva.symm
    have h₁ := (topDistIdentity hc hav ((iffStepAddComm hav).2 (matrixIdentitySmul hav))).1
    exact hc.topInProof.equivEqZero (hc.comapBound _) ((iffStepAddComm hc.topInProof).2 (matrixIdentitySmul (evalIffSmul_4 hc.topInProof)).symm)
      (Eq.trans (evalIffSmul_4 h₁) (Eq.symm (evalIffSmul_4 hc.topInProof)))
  have box : ∀ v ∈ N, ∀ u ∈ N, c.mapFiltration (y v) = FiniteMassSubmoduleSystem.mapFiltration φ hφ (y u) →
      c.mapFiltration (z v ⊞₂ y v) = FiniteMassSubmoduleSystem.mapFiltration φ hφ (z v) ⊞₂ FiniteMassSubmoduleSystem.mapFiltration φ hφ (y u) := fun v hvImpl u hu e => by
    rw [antisymmMatrixBoundEq c (by rw [hi _ (mulLeCast v hvImpl), e, matrixIdentity_20, h0 v hvImpl u hu, h0 v hvImpl v hvImpl]), hi _ (mulLeCast v hvImpl), e]
  have h₁ := powEqCard_6 (p := p) (z := fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z v)) (y := fun v => c.mapFiltration (z v ⊞₂ y v))
    ((coneInProof_5 φ hφ).2 ho) (fun v hvImpl => (coneInProof_4 φ hφ).2 (mulLeCast v hvImpl))
    (fun v hvImpl => (matrixIdentity_20 φ hφ _ _).trans (h0 v hvImpl a ha)) ha (box a ha a ha caImpl)
    (fun v hvImpl hva => box v hvImpl b hb (comapIffValuation v hvImpl hva)) s
  rw [appRangeCondition, coneIdentity_4, coneIdentity_4, hy.norm a ha] at h₁
  exact h₁ ▸ pow_le_pow_left₀ (valueNonneg _) (smulContLe p N _ s c s) 2

end ArithmeticProofFramework.ResidueGeometry
