module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Action
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → OneCoordFiltration M} {n n' : ℝ} {w w' : MonotoneCharZeroCondition p M}

structure OnePointTopNormConData (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (n : ℝ) : Prop where
  topInProof : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → L2Filtration.IsOpposite (z a) (z b)
  norm : ∀ a ∈ N, radius (z a) = n
omit [Infinite K] in
theorem OnePointTopNormConData.mono (h : OnePointTopNormConData N z n) (hT : T ⊆ N) : OnePointTopNormConData T z n :=
  ⟨fun a ha b hb => h.topInProof a (hT ha) b (hT hb), fun a ha => h.norm a (hT ha)⟩

theorem OnePointTopNormConData.cardBound_34 (h : OnePointTopNormConData N z n) (h2 : 2 ≤ N.card) : radius (submoduleInProof_34 p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, ha, hb]
  set u : OnePoint K → OneCoordFiltration M := fun v => if v ∈ ({a, b} : Finset (OnePoint K)) then z v else 0 with hu
  have zero : frobeniusLimit p N u a = 0 := by
    rw [offRangeConditionEq p u a sub fun v _ hvImpl => ite_eq_right hvImpl, injInjectiveEq p u a hab]
    simpa [hu, L2Filtration.IsOpposite] using h.topInProof a ha b hb hab
  have evalBoundInProof := distBound_8 p N z u a
  rw [zero, ← Finset.sum_sdiff sub] at evalBoundInProof
  have h₁ : ∑ v ∈ N \ {a, b}, dist (z v) (u v) = (N.card - 2) * n := by
    rw [Finset.sum_congr rfl (g := fun _ => n) fun v hvImpl => ?_, Finset.sum_const, Finset.card_sdiff_of_subset sub,
      Finset.card_pair hab, nsmul_eq_mul, Nat.cast_sub h2, Nat.cast_ofNat]
    rw [Finset.mem_sdiff] at hvImpl
    rw [hu]
    exact (congrArg (dist (z v)) (ite_eq_right hvImpl.2)).trans (h.norm v hvImpl.1)
  have h₂ : ∑ v ∈ ({a, b} : Finset (OnePoint K)), dist (z v) (u v) = 0 :=
    Finset.sum_eq_zero fun v hvImpl => dist_eq_zero.2 (ite_eq_left hvImpl).symm
  rw [submoduleIdentity_7 p N z a]
  change dist _ _ ≤ _
  linarith

theorem addBound_427 {a b : OnePoint K} (hab : a ≠ b) {x y : OneCoordFiltration M} (h : L2Filtration.IsOpposite x y) {ξ : MonotoneCharZeroCondition p M}
    (hξ : ξ.MatrixSubmonoidEndCondition) : submonoidEnd.isIntegralToSubring a x ξ + submonoidEnd.isIntegralToSubring b y ξ ≤ ξ.ringHomEqSupport := by
  have h₁ := addLeMatrix p hab x y hξ
  have h₀ : submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) (0 : OneCoordFiltration M) = 0 := by
    simpa using submonoidEnd.matrixLintegralCongrEq (Λ := Frobenius.ofPerfectRing K p) (0 : OneCoordFiltration M) 0
  rw [show x ⊞₂ y = 0 from h, h₀, matrixEqZero] at h₁
  linarith

theorem mulBoundInProof_159 (s : OnePoint K) (x : OneCoordFiltration M) (ξ : MonotoneCharZeroCondition p M) : submonoidEnd.isIntegralToSubring s x ξ ≤ radius x * radius ξ :=
  (submonoidEnd.matrixBound_3 ξ s x).trans ((le_abs_self _).trans (submonoidEnd.matrixIdentityMatrixEq ξ s ▸ matrixLeMul _ _))

theorem starIdentity_5 (a : ℝ≥0) (ξ : MonotoneCharZeroCondition p M) : submonoidEnd.ringHomEqSupport (a • ξ) = a * ξ.ringHomEqSupport := by
  rw [submonoidEnd.ringHomEqSupport, submonoidEnd.matrixIdentity_64, ENNReal.toReal_mul, ENNReal.coe_toReal, submonoidEnd.ringHomEqSupport]

structure submoduleInProof_80 (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (n : ℝ) (w : MonotoneCharZeroCondition p M) : Prop where
  fin : w.MatrixSubmonoidEndCondition
  norm : radius w = n
  con : ∀ v ∈ N, submonoidEnd.isIntegralToSubring v (z v) w = n ^ 2
  dg : w.ringHomEqSupport = 2 * n ^ 2
theorem submoduleInProof_80.mono (h : submoduleInProof_80 N z n w) (hT : T ⊆ N) : submoduleInProof_80 T z n w :=
  ⟨h.fin, h.norm, fun v hvImpl => h.con v (hT hvImpl), h.dg⟩
theorem submoduleInProof_80.asIdealEqP (h : submoduleInProof_80 N z n w) : submonoidEnd.TotalDegreeTopCondition N z w = (N.card - 2) * n ^ 2 := by
  rw [submonoidEnd.TotalDegreeTopCondition, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring
theorem submoduleInProof_80.ringHomBound (h : submoduleInProof_80 N z n w) {v} (hvImpl : v ∈ N) (hn : radius (z v) = n) : w.ringHomBound v = z v := by
  have h₁ := submonoidEnd.matrixBound_3 w v (z v)
  have h₂ := integrableOnEqIoi (z v) (w.ringHomBound v)
  rw [h.con v hvImpl] at h₁
  rw [submonoidEnd.matrixIdentityMatrixEq, hn, h.norm] at h₂
  exact (dist_le_zero.1 (by nlinarith [dist_nonneg (x := z v) (y := w.ringHomBound v)])).symm

private theorem OnePointTopNormConData.subIdentity_13 (h : OnePointTopNormConData N z n) (h3 : 3 ≤ N.card) (hS : radius (submoduleInProof_34 p N z) = (N.card - 2) * n)
    {v} (hvImpl : v ∈ N) : submonoidEnd.isIntegralToSubring v (z v) (submoduleInProof_34 p N z) = n * radius (submoduleInProof_34 p N z) := by
  classical
  have H := submoduleInProof_52 p N z
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (N.erase v).card by
    rw [Finset.card_erase_of_mem hvImpl]; omega)
  have haN := Finset.mem_of_mem_erase ha
  have isIntegralAdjoin_72 := Finset.mem_of_mem_erase hb
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, haN, isIntegralAdjoin_72]
  have le : ∀ u ∈ N \ {a, b}, submonoidEnd.isIntegralToSubring u (z u) (submoduleInProof_34 p N z) ≤ n * radius (submoduleInProof_34 p N z) := fun u hu =>
    h.norm u (Finset.mem_sdiff.1 hu).1 ▸ mulBoundInProof_159 u (z u) _
  have pair := addBound_427 hab (h.topInProof a haN b isIntegralAdjoin_72 hab) H.fin
  have eq := H.eq
  rw [submonoidEnd.TotalDegreeTopCondition, ← Finset.sum_sdiff sub, Finset.sum_pair hab] at eq
  have card : ((N \ {a, b}).card : ℝ) = N.card - 2 := by
    rw [Finset.card_sdiff_of_subset sub, Finset.card_pair hab, Nat.cast_sub (by omega), Nat.cast_ofNat]
  refine (Finset.sum_eq_sum_iff_of_le le).1 (le_antisymm (Finset.sum_le_sum le) ?_) v ?_
  · rw [Finset.sum_const, nsmul_eq_mul, card, ← mul_assoc, ← hS]
    nlinarith
  · simp [hvImpl, (Finset.ne_of_mem_erase ha).symm, (Finset.ne_of_mem_erase hb).symm]

theorem OnePointTopNormConData.submoduleGtSetoid (h : OnePointTopNormConData N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ radius (submoduleInProof_34 p N z)) :
    ∃ w : MonotoneCharZeroCondition p M, submoduleInProof_80 N z n w := by
  have H := submoduleInProof_52 p N z
  have eSImpl := le_antisymm (h.cardBound_34 (p := p) (by omega)) hS
  have pos : (0 : ℝ) < N.card - 2 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    linarith
  have con := fun v hvImpl => h.subIdentity_13 h3 eSImpl (v := v) hvImpl
  have dg : (submoduleInProof_34 p N z).ringHomEqSupport = 2 * n * radius (submoduleInProof_34 p N z) := by
    have eq := H.eq
    rw [submonoidEnd.TotalDegreeTopCondition, Finset.sum_congr rfl con, Finset.sum_const, nsmul_eq_mul, eSImpl] at eq
    rw [eSImpl]
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = ((N.card : ℝ) - 2)⁻¹ := ⟨⟨_, inv_nonneg.2 pos.le⟩, rfl⟩
  refine ⟨c • submoduleInProof_34 p N z, H.fin.smul c, ?_, fun v hvImpl => ?_, ?_⟩
  · rw [valuationIdentity_3, eSImpl, hc]; field_simp
  · rw [submonoidEnd.mulIdentity_37, con v hvImpl, eSImpl, hc]; field_simp
  · rw [starIdentity_5, dg, eSImpl, hc]; field_simp

theorem powLeSubmodule_5 {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) (c : ℝ≥0) {r : ℝ} (h₁ : radius ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ submonoidEnd.TotalDegreeTopCondition N z ξ) : c ^ 2 * r ≤ radius (submoduleInProof_34 p N z) ^ 2 := by
  have h := (submoduleInProof_52 p N z).powLeDist (hξ.smul c)
  rw [submonoidEnd.mulIdentity_38, valuationIdentity_3] at h
  nlinarith [mul_le_mul_of_nonneg_left h₂ c.2, mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ)),
    sq_nonneg (dist (c • ξ) (submoduleInProof_34 p N z))]

theorem submoduleInProof_80.submoduleEqCard_2 (hw : submoduleInProof_80 N z n w) (h : OnePointTopNormConData N z n) (h2 : 2 ≤ N.card) :
    submoduleInProof_34 p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat]
  refine ((submoduleInProof_52 p N z).sIdentity_3 (hw.fin.smul _) ?_).symm
  rw [submonoidEnd.mulIdentity_38, valuationIdentity_3, hc, hw.asIdealEqP, hw.norm]
  nlinarith [h.cardBound_34 (p := p) h2, valueNonneg (submoduleInProof_34 p N z)]

theorem submoduleInProof_80.mvPolynomialEqLam (hw : submoduleInProof_80 N z n w) {v} (hvImpl : v ∈ N) (hn : radius (z v) = n) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : MonotoneCharZeroCondition p M) : (1 - θ) * conePairing w η ≤ submonoidEnd.isIntegralToSubring v (z v) η - submonoidEnd.isIntegralToSubring v (θ • z v) η := by
  have hIcoMembership : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (θ • z v) (z v) = (1 - θ) * n := by
    have := dist_smul_smul_eq_abs_sub θ 1 (z v)
    rwa [one_smul, NNReal.coe_one, abs_sub_comm, abs_of_nonneg (by linarith), ← radius, hn] at this
  have h₁ := mulBoundInProof_159 v (θ • z v) w
  rw [valuationIdentity_3, hn, hw.norm] at h₁
  have h₂ := submonoidEnd.matrixLeGam w η v (θ • z v) (z v) (by rw [hd, hw.norm, hw.con v hvImpl]; linarith)
  rw [hd, hw.norm] at h₂
  exact le_of_mul_le_mul_left (by linarith) h0

theorem submoduleInProof_80.cardBound_183 (hw : submoduleInProof_80 N z n w) (h : OnePointTopNormConData N z n) (h2 : 2 ≤ N.card) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) {η : MonotoneCharZeroCondition p M} (hη : η.MatrixSubmonoidEndCondition) :
    submonoidEnd.TotalDegreeTopCondition N (fun v => θ • z v) η ≤ (N.card * θ - 2) * conePairing w η := by
  have h₁ := (submoduleInProof_52 p N z).le η hη
  rw [hw.submoduleEqCard_2 h h2, matrixIdentity_2, NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat, matrixIdentity] at h₁
  have h₂ := Finset.sum_le_sum fun v hvImpl => hw.mvPolynomialEqLam hvImpl (h.norm v hvImpl) h0 hθ η
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib] at h₂
  rw [submonoidEnd.TotalDegreeTopCondition] at h₁ ⊢
  linarith

theorem OnePointTopNormConData.submoduleEqZero_7 (h : OnePointTopNormConData N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ radius (submoduleInProof_34 p N z))
    {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) : radius (submoduleInProof_34 p N fun v => θ • z v) = 0 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  rcases (h.norm a ha ▸ valueNonneg (z a) : 0 ≤ n).eq_or_lt with h0 | h0
  · refine le_antisymm ?_ (valueNonneg _)
    rw [submoduleIdentity_7 p N _ a]
    refine (sumBound_5 p N _ a).trans (Finset.sum_eq_zero fun v hvImpl => ?_).le
    rw [valuationIdentity_3, h.norm v hvImpl, ← h0, mul_zero]
  obtain ⟨w, hw⟩ := h.submoduleGtSetoid h3 hS
  have hOneLeExp : θ ≤ 1 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    have : (θ : ℝ) ≤ 1 := by nlinarith [θ.2]
    exact_mod_cast this
  have H := submoduleInProof_52 p N fun v => θ • z v
  have h₁ := hw.cardBound_183 h (by omega) h0 hOneLeExp H.fin
  rw [H.eq, hθ, sub_self, zero_mul] at h₁
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))

theorem submoduleInProof_80.matrixNonneg_44 (hw : submoduleInProof_80 N z n w) (h : OnePointTopNormConData N z n) (h3 : 3 ≤ N.card) {y : OneCoordFiltration M}
    (hy : 0 ≤ ∑ v ∈ N, conePairing (z v) y) : 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ y) w := by
  have h₁ := (submoduleInProof_52 p N z).le (submonoidEnd.coeffEqSupport _ y) (by rw [submonoidEnd.MatrixSubmonoidEndCondition, submonoidEnd.matrixEqZero_9]; exact ENNReal.zero_ne_top)
  rw [submonoidEnd.matrixIdentity_49, hw.submoduleEqCard_2 h (by omega), matrixIdentity_2] at h₁
  have pos : (0 : ℝ) < ((N.card - 2 : ℕ) : ℝ≥0) := by
    rw [NNReal.coe_natCast]; exact Nat.cast_pos.2 (by omega)
  exact nonneg_of_mul_nonneg_right (hy.trans h₁) pos

private theorem submoduleInProof_80.cardBound_151 (hw : submoduleInProof_80 N z n w) (h : OnePointTopNormConData N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, conePairing (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ submonoidEnd.TotalDegreeTopCondition N (fun v => z v ⊞₂ z' v) w := by
  rw [← hw.asIdealEqP, submonoidEnd.TotalDegreeTopCondition, submonoidEnd.TotalDegreeTopCondition]
  refine sub_le_sub_right (Finset.sum_le_sum fun v hvImpl => ?_) _
  have h₁ := hw.matrixNonneg_44 h h3 (y := z' v) (Finset.sum_eq_zero fun a ha => h0 a ha v hvImpl).ge
  linarith [submonoidEnd.addBound_8 w v (z v) (z' v)]

theorem submoduleInProof_80.cardLeSubmodule_2 (hw : submoduleInProof_80 N z n w) (hw' : submoduleInProof_80 N z' n' w') (h : OnePointTopNormConData N z n) (h' : OnePointTopNormConData N z' n')
    (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, conePairing (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ radius (submoduleInProof_34 p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by
    rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [← hc]
  refine powLeSubmodule_5 (hw.fin.box hw'.fin) _ ?_ ?_
  · have h₁ := submonoidEnd.matrixBound_5 w w' a
    rw [hw.ringHomBound ha (h.norm a ha), hw'.ringHomBound ha (h'.norm a ha), h0 a ha a ha] at h₁
    rw [powEqMatrix, hw.norm, hw'.norm]
    linarith
  · have h₁ := hw.cardBound_151 h h3 h0
    have h₂ := hw'.cardBound_151 h' h3 fun a ha b hb => (matrixIdentity _ _).trans (h0 b hb a ha)
    simp only [boxMidIdentityEq (z' _)] at h₂
    rw [hc]
    linarith [submonoidEnd.addBound_18 N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin]

end ArithmeticProofFramework.ResidueGeometry
