module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.WittLinearExtension.WittFrames.DepthClip
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

theorem topEqMul_2 {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [top, ite_eq_left (by simp only; omega)]
  · intro j _ hj
    rw [top, ite_eq_right fun h => hj (Fin.ext (by simp only; omega)), NNReal.coe_zero, zero_mul]
  · simp
theorem topEqMul {n : ℕ} (κ : ℝ) (t : ℝ≥0) : eNNRealLeMetric n κ (top n t) = t * (n * κ) := by
  cases n with
  | zero => simp [eNNRealLeMetric]
  | succ m => simpa [eNNRealLeMetric, mul_assoc] using topEqMul_2 m.succ_pos t fun j => (j + 1) * κ
theorem subMembershipEqZero_2 {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : subMembership a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
theorem subMembershipIdentity_3 {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : subMembership a l = a l + subMembership a (l + 1) := by
  rw [subMembership, subMembership, ← Finset.sum_ite_eq_of_mem' Finset.univ l a (Finset.mem_univ l), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem subMembershipIdentity {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : subMembership (a + a') l = subMembership a l + subMembership a' l := by
  rw [subMembership, subMembership, subMembership, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem subMembershipLeT (n : ℕ) (t : ℝ≥0) (l : ℕ) : subMembership (top n t) l ≤ t := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [subMembership]
  · refine (Finset.sum_le_sum fun j _ => ite_le_sup _ _ _).trans (le_of_eq (NNReal.eq ?_))
    simpa using topEqMul_2 hn t fun _ => 1
theorem addEqTop (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j
  simp only [wt, top, Pi.add_apply]
  split_ifs <;> simp
theorem subMembershipAddLeAdd (n i : ℕ) : SubMembershipCondition (wt n (i + 1)) (wt n i) := fun l => by
  have up : ∀ l, subMembership (wt n (i + 1)) l ≤ subMembership (wt n i) l + 1 := fun l => by
    rw [addEqTop, subMembershipIdentity]
    exact add_le_add le_rfl (subMembershipLeT n 1 l)
  refine ⟨?_, up l, ?_⟩
  · rw [addEqTop, subMembershipIdentity]
    exact le_self_add
  · rcases lt_or_ge (l + 1) n with h | h
    · have := subMembershipIdentity_3 (wt n i) ⟨l, by omega⟩
      rw [wt, ite_eq_right h.ne, add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [subMembershipEqZero_2 _ h]
      exact zero_le
theorem sumEqMin {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * cardEqT σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, cardEqT, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_right_comm (f _)]
theorem rangeEqAdd_8 (m : ℕ) : ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have side : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    have row : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
      rw [← side]
      exact Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib (g := fun j => ((min j m : ℕ) + 1 : ℝ)), ih, row,
      min_comm m, min_self]
    push_cast
    ring
theorem topLePow_2 (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤ n ^ 3 / 3 := by
  cases n with
  | zero => simp
  | succ m =>
    have last : (wt (m + 1) i (Fin.last m) : ℝ) - top (m + 1) i (Fin.last m) = 0 := by simp [wt, top]
    have init : ∀ j : Fin m, (wt (m + 1) i j.castSucc : ℝ) - top (m + 1) i j.castSucc = 1 := fun j => by
      simp [wt, top, j.2.ne]
    simp only [Fin.sum_univ_castSucc, last, init, Fin.val_castSucc, mul_zero, zero_mul, add_zero, one_mul,
      Finset.sum_const_zero]
    have := rangeEqAdd_8 m
    simp only [Finset.sum_range] at this
    rw [this]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    nlinarith [mul_nonneg hm hm]

namespace ConeActMulActionDepthData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R)
def FamImpl {σ : Type} [Fintype σ] (R : UltrafilterFilterAtTopUniformOnData) (Z : σ → submoduleProjectiveVarieties) : Prop := (∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) ∧ R.MeasureUniformOnCondition_2 Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → submoduleProjectiveVarieties}
theorem FamImpl.famInProof_2 {z} (h : R.LocMeasureCondition_2 Z z) : FamImpl R Z := ⟨fun α => ⟨_, h.addGtLog α⟩, h.cardCompTendsto⟩
theorem FamImpl.detLog (h : FamImpl R Z) (α i) : Loc (Z α i) := (h.1 α).elim fun _ hz => hz.1 () i
theorem FamImpl.comp (h : FamImpl R Z) (e : τ ↪ σ) : FamImpl R (Z ∘ e) := ⟨fun β => h.1 (e β), h.2.comp h.detLog e⟩
theorem FamImpl.mvPolynomialDvdAeval [DecidableEq σ] (h : FamImpl R Z) {α γ : σ} (hNeInProof : α ≠ γ) {β χ : uniformOnInProof} (hβ : R.FilterExpCondition_2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.MeasureUniformOnCondition (β • Z α + χ • Z γ) z) :
    FamImpl R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.mvPolynomialDvdAeval h.detLog hNeInProof hβ h0⟩
  by_cases hδ : δ = α
  · rwa [hδ, Function.update_self]
  · rw [Function.update_of_ne hδ]
    exact h.1 δ
theorem valueEqZero_4 (g : ProjectiveVarietiesImpl) : g • (0 : W.X) = 0 := by
  rw [← MetricSpaceZeroMulActionCombClass.zero_smul' (0 : W.X), W.projectiveVarieties_8, MetricSpaceZeroMulActionCombClass.zero_smul', MetricSpaceZeroMulActionCombClass.zero_smul']
theorem distIdentity_85 (g : ProjectiveVarietiesImpl) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricSpaceZeroMulActionCombClass.distEqSubmodule, MetricSpaceZeroMulActionCombClass.distEqSubmodule, W.matrixIdentity_11, W.matrixIdentity_11, W.matrixIdentity_11]
theorem valueEqZero_197 (h : FamImpl R Z) : W.K Z 0 = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.combIdentity_2 Z h.1 h.2
  rw [← hc, c.combEqZero]
theorem addIdentity_24 (h : FamImpl R Z) (a b) : W.K Z (a + b) = W.K Z a ⊞ W.K Z b := by
  classical
  obtain ⟨c, hc⟩ := W.combIdentity_2 Z h.1 h.2
  rw [← hc, c.addIdentity_7]
theorem combIdentityFamEq (h : FamImpl R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.combIdentity_2 Z h.1 h.2
  rw [← hc, c.spanIdentityEq]
theorem matrixEqMin (h : FamImpl R Z) (a b) : matrixInProof (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n, (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.combIdentity_2 Z h.1 h.2
  rw [← hc, c.matrixIdentity_95, sumEqMin]
theorem distEqMin (h : FamImpl R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.combIdentity_2 Z h.1 h.2
  rw [← hc, c.distEqSum, sumEqMin]
theorem continuousInProof_12 (h : FamImpl R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.combIdentity_2 Z h.1 h.2
  exact hc ▸ c.continuousComb
theorem toEmbeddingAbsurdGt (h : FamImpl R Z) (e : τ ≃ σ) (a) : W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.locLamGt Z e.toEmbedding a h.1 h.2 fun p hp => absurd (e.surjective p.1) hp).symm
theorem embeddingSubtypeEq {Z' : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) (h' : FamImpl R Z') (a) (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) :
    W.K Z a = W.K Z' a := by
  classical
  let i : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have off : ∀ p, p.1 ∉ Set.range i → a p = 0 := fun p hp => by
    by_contra hNeInProof
    exact hp ⟨⟨p.1, p.2, hNeInProof⟩, rfl⟩
  rw [W.locLamGt Z i a h.1 h.2 off, W.locLamGt Z' i a h'.1 h'.2 off]
  exact congrArg (W.K · _) (funext fun α => e α α.2)
theorem iteEqRightIteEqLeftGt [DecidableEq σ] (h : FamImpl R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  rw [W.locLamGt Z ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ h.1 h.2 fun p hp => ite_eq_right fun e => hp ⟨(), e.symm⟩]
  exact congrArg (W.K _) (funext fun p => ite_eq_left rfl)
theorem finCasesConvLhsGt {X Y : submoduleProjectiveVarieties} (h : FamImpl R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    W.K (fun _ : Unit => X) (fun p => a (0, p.2)) ⊞ W.K (fun _ : Unit => Y) fun p => a (1, p.2) := by
  have split : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) + fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨α, j⟩
    fin_cases α <;> simp
  conv_lhs => rw [split]
  rw [W.addIdentity_24 h, W.iteEqRightIteEqLeftGt h 0 fun j => a (0, j), W.iteEqRightIteEqLeftGt h 1 fun j => a (1, j)]
  rfl
theorem famFamEq {X z} (h : R.MeasureUniformOnCondition X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [ζ, ζ, ← W.combIdentityFamEq (FamImpl.famInProof_2 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [top]
theorem matrixIdentity_218 (h : FamImpl R Z) (a) (α : σ) : matrixInProof (W.K Z a) (W.ζ 1 (Z α)) = eNNRealLeMetric R.n W.κ fun j => a (α, j) := by
  classical
  rw [ζ, ← W.iteEqRightIteEqLeftGt h α (top R.n 1), W.matrixEqMin h, Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have last := topEqMul_2 j.pos 1 fun j' => ((min (j : ℕ) j' : ℕ) + 1) * W.κ
  rw [min_eq_left (by omega), NNReal.coe_one, one_mul] at last
  simp only [ite_true, mul_assoc, ← Finset.mul_sum, last]
theorem mulIdentity_122 {X z} (h : R.MeasureUniformOnCondition X z) (t : ℝ≥0) : idealEqLog (W.ζ t X) = t * √W.z2Impl := by
  have one : idealEqLog (W.ζ 1 X) ^ 2 = W.z2Impl := by
    rw [MetricSpaceZeroMulActionCombClass.powEqFinrank]
    exact (W.matrixIdentity_218 (FamImpl.famInProof_2 h) _ ()).trans ((topEqMul _ _).trans (one_mul _))
  rw [W.famFamEq h, MetricSpaceZeroMulActionCombClass.valuationIdentity_3, ← one, Real.sqrt_sq dist_nonneg]
theorem addBound_47 (x y : W.X) : W.D (x ⊞ y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) (fun a => a.elim) (fun a => a.elim) x y (fun a => a.elim) fun a => a.elim
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at this
  linarith
theorem depEqOne : W.D 0 = 0 := by
  rw [← MetricSpaceZeroMulActionCombClass.zero_smul' (0 : W.X), W.natAbsEqMul_2, NNReal.coe_zero, zero_mul]
theorem sumBound_48 {z : σ → ℕ → ℝ} (h : ∀ α, R.MeasureUniformOnCondition (Z α) (z α)) (hi : R.MeasureUniformOnCondition_2 Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, eNNRealLeMetric R.n W.κ (fun j => a (α, j)) * R.logHeightLeFinrank_2 (z α) := by
  classical
  have hZImpl : FamImpl R Z := ⟨fun α => ⟨_, h α⟩, hi⟩
  have part : ∀ s : Finset σ, W.D (W.K Z fun p => if p.1 ∈ s then a p else 0) ≤
      ∑ α ∈ s, eNNRealLeMetric R.n W.κ (fun j => a (α, j)) * R.logHeightLeFinrank_2 (z α) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ((congrArg W.D (W.valueEqZero_197 hZImpl)).trans W.depEqOne).le
    | insert α s hα ih =>
      have split : (fun p : σ × Fin R.n => if p.1 ∈ insert α s then a p else 0) =
          (fun p => if p.1 = α then a (α, p.2) else 0) + fun p => if p.1 ∈ s then a p else 0 := by
        funext ⟨β, j⟩
        by_cases hβ : β = α <;> simp [hβ, hα]
      rw [split, W.addIdentity_24 hZImpl, W.iteEqRightIteEqLeftGt hZImpl α fun j => a (α, j), Finset.sum_insert hα]
      exact (W.addBound_47 _ _).trans (add_le_add (W.mulBoundInProof_50 _ _ (fun j => a (α, j)) (h α)) ih)
  simpa using part Finset.univ
theorem fderivIdentity {Z' : σ → submoduleProjectiveVarieties} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i)) (hl : R.FilterLogCondition_2 Z Z') :
    ∃ g : ProjectiveVarietiesImpl, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.MeasureUniformOnCondition (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a = W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := UltrafilterFilterAtTopUniformOnData.existsProjectiveVarietiesReal l l' hl
  refine ⟨g, fun f hf a => ?_⟩
  rw [W.impSmulGt _ g a hf]
  exact W.impLocEq _ _ a (fun γ => (hf γ).imp fun _ hy => hy.smul g)
    (fun γ i => (ResidueGeometry.Loc.productSubmodules fun α => l' α i).comp (f γ i)) fun γ => UltrafilterFilterAtTopUniformOnData.RealCondition_2.comp hg (f γ)
end ConeActMulActionDepthData

end ArithmeticProofFramework.Ultralimits
