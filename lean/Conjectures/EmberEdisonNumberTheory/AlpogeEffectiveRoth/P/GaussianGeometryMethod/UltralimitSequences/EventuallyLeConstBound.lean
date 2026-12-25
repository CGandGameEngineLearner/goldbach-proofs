module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.TowerConstants
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.IsCMCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.SqrtBound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

private theorem distStrictBound (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ depthInProof_6 n r ≤ 1 ∧ c * depthInProof_6 n r ≤ ε := by
  have h : Tendsto (fun r => c * depthInProof_6 n r) atTop (𝓝 0) := by simpa using (tendstoAtTop_8 n).const_mul c
  exact ((eventually_gt_atTop 0).and (((tendstoAtTop_8 n).eventually_le_const one_pos).and
    (h.eventually_le_const hε))).exists

private theorem powPos_3 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

private theorem powBoundInProof_174 {m v T : ℝ} (hm : 0 ≤ m) (hvImpl : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hvImpl]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm hvImpl.le]
  gcongr

namespace DistGtValuationSubringFilterDepth
variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)
set_option linter.unusedVariables false in
theorem filterLeMvPolynomial (hn : 0 < R.n) (d : BaseRedAlgebraMapOnFunData R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.FilterExpCondition_2 (coeffEqSupport N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toConeActMulActionDepthData.CharZeroInjectiveCondition, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.submoduleRatFunc d x - ε * idealEqLog x ≤ τ.mvPolynomialInProof_4 x := by
  set T := ∑ k, d.t k
  set M := ∑ k, idealEqLog (AsymptoticsMeasureRealNonnegTheory.subringIdentity W d k)
  set s := √W.toConeActMulActionDepthData.z2Impl
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨T * (M + s), fun N hN inlInr ε hε => ?_⟩
  obtain ⟨r, hr, hr₁, hr₂⟩ := distStrictBound R.n (T * s) (half_pos hε)
  obtain ⟨v, hvImpl, hv₁, hv₂⟩ := powPos_3 M (5 * T ^ (3 / 4 : ℝ) * (M + s)) (half_pos hε)
  obtain ⟨τ, off, count, hValuationSubringBound, mvPolynomialInProof_4⟩ := AsymptoticsMeasureRealNonnegTheory.tNeZMod W d hN inlInr hr hvImpl
  have hAddEqBy_134 : τ.𝔞 ≤ v * (M + s) := by
    rw [hValuationSubringBound]
    gcongr
    exact mul_le_of_le_one_left hs hr₁
  refine ⟨τ, fun k => Eventually.of_forall (off k), ?_, ?_, fun x => le_trans ?_ (mvPolynomialInProof_4 x)⟩
  · calc τ.bound ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (v * (M + s)) := by
          rw [ConeActMulActionDepthData.CharZeroInjectiveCondition.bound]
          gcongr
      _ = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (M + s) := by ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (M + s) := by
          gcongr 5 * ?_ * _
          exact powBoundInProof_174 τ.m.cast_nonneg hvImpl count
      _ ≤ ε := by linarith
  · calc τ.m * τ.𝔞 ≤ τ.m * (v * (M + s)) := by gcongr
      _ = τ.m * v * (M + s) := by ring
      _ ≤ T * (M + s) := by gcongr
  · gcongr
    linarith

theorem distNonnegLeOfForallPosLeAddLe_2 (hn : 0 < R.n) (d : BaseRedAlgebraMapOnFunData R) (x : W.X) : W.submoduleRatFunc d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.filterLeMvPolynomial hn d
  have hx : 0 ≤ idealEqLog x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, -, bound, -, mvPolynomialInProof_4⟩ := hC 1 (UltrafilterFilterAtTopUniformOnData.cGt 1) (fun _ => one_pos) (δ / (2 * idealEqLog x + 1)) (by positivity)
  have small : δ / (2 * idealEqLog x + 1) * (2 * idealEqLog x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.hMvPolynomialLeBound τ x, mvPolynomialInProof_4 x, mul_le_mul_of_nonneg_right bound hx]

theorem matrixBound_68 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.MeasureUniformOnCondition (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.logHeightLeFinrank_2 (z α)) (hu : R.subfieldInProof_2 Z t) (x : W.X) :
    ∑ α, t α * matrixInProof x (W.toConeActMulActionDepthData.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let e : ∀ k : {α // 0 < t α}, Unit ≃ {α // id α = k} := fun k =>
    ⟨fun _ => ⟨k, rfl⟩, fun _ => (), fun _ => rfl, fun α => Subtype.ext α.2.symm⟩
  have hElimGt : ∀ k : {α // 0 < t α}, R.LocMeasureCondition_2 (fun α : {α // id α = k} => Z α.1) fun α => z α.1 := fun k => by
    convert UltrafilterFilterAtTopUniformOnData.LocMeasureCondition_2.comp (h k) (e k).symm.toEmbedding using 2 with α α
    exacts [congrArg (fun β => Z β.1) α.2, congrArg (fun β => z β.1) α.2]
  let d : BaseRedAlgebraMapOnFunData R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, detEqFromCols := id, Z := fun α => Z α, z := fun α => z α,
      t := fun α => t α, valuePos_5 := fun k => k.2, hElimGt := hElimGt
      card := fun k => (Finset.card_le_one.2 fun α hα β hβ =>
        (Finset.mem_filter.1 hα).2.trans (Finset.mem_filter.1 hβ).2.symm).trans one_le_two
      valuePos_32 := fun α => α.2.trans_le (ht α).2
      valuationIdentity_2 := fun Q h1 hQ => hu.comp (fun α => (h α).1 ()) (Function.Embedding.subtype _) Q h1
        (fun k => (hQ k).1) fun k => Or.inr (hQ k).2 }
  refine le_trans (le_of_eq ?_) (W.distNonnegLeOfForallPosLeAddLe_2 hn d x)
  rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ hα =>
    (ht α).1.lt_of_ne' (left_ne_zero_of_mul hα), Finset.sum_subtype _ (p := fun α => 0 < t α) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← W.toConeActMulActionDepthData.toEmbeddingAbsurdGt (ConeActMulActionDepthData.FamImpl.famInProof_2 (hElimGt k)) (e k)]
  rfl

theorem sumIdentity_75 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, eNNRealLeMetric R.n W.κ (fun j => w (α, j)) * R.logHeightLeFinrank_2 (z α) := by
  refine le_antisymm (W.toConeActMulActionDepthData.sumBound_48 h.addGtLog h.cardCompTendsto w) (le_trans (le_of_eq ?_)
    (W.matrixBound_68 hn h.addGtLog (fun α => ⟨(h.2.1 α).valueNonneg_55.1, le_rfl⟩) h.detNeAlgebraMap _))
  exact Finset.sum_congr rfl fun α _ => by rw [W.toConeActMulActionDepthData.matrixIdentity_218 (ConeActMulActionDepthData.FamImpl.famInProof_2 h), mul_comm]

theorem univInProof_4 (hn : 0 < R.n) {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) : W.toConeActMulActionDepthData.RangeValuationSubringCondition 𝔭 Set.univ := by
  intro σ _ Z z hZImpl _
  have evalEqZero_3 := ConeActMulActionDepthData.FamImpl.famInProof_2 hZImpl
  refine W.toConeActMulActionDepthData.boundSubsingleton h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ t
  rw [← W.toConeActMulActionDepthData.combIdentityFamEq evalEqZero_3, ← W.toConeActMulActionDepthData.addIdentity_24 evalEqZero_3, W.sumIdentity_75 hn hZImpl, W.sumIdentity_75 hn hZImpl, W.sumIdentity_75 hn hZImpl,
    ← Finset.sum_add_distrib]
  simp only [eNNRealLeMetric, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
end DistGtValuationSubringFilterDepth

end ArithmeticProofFramework.Ultralimits
