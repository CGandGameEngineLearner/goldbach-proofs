module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.DistLePow
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.TightAtom
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.DifferentiableOnIccCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.AdjoinRootMaximalIdeal
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.SubfieldGtElim

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.PrimePowerModules.FramesWeightsTheory
open Ultralimits Ultralimits.UltrafilterFilterAtTopUniformOnData

section Frames
variable {n : ℕ}

theorem zIdentity_14 (Z : matrixInProof_2 n → submoduleProjectiveVarieties) : finrankIdentity (0 : Pt uniformOnInProof) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [finrankIdentity]

def isTranscendenceBasisElim_2 (s : Finset (FamElimInrDepNilData n)) (y : Pt uniformOnInProof) (Z : matrixInProof_2 n → submoduleProjectiveVarieties) : matrixInProof_2 n → submoduleProjectiveVarieties
  | (β, false) => if β ∈ s then Z (β, false) + y β.submatrixIdentity • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem emptyEqZ (y : Pt uniformOnInProof) (Z : matrixInProof_2 n → submoduleProjectiveVarieties) : isTranscendenceBasisElim_2 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [isTranscendenceBasisElim_2]

theorem univEqFinrankIdentity_2 (y : Pt uniformOnInProof) (Z : matrixInProof_2 n → submoduleProjectiveVarieties) : isTranscendenceBasisElim_2 Finset.univ y Z = finrankIdentity y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [isTranscendenceBasisElim_2, finrankIdentity]

theorem insertIdentity_6 {s : Finset (FamElimInrDepNilData n)} {β : FamElimInrDepNilData n} (hβ : β ∉ s) (y : Pt uniformOnInProof) (Z : matrixInProof_2 n → submoduleProjectiveVarieties) :
    isTranscendenceBasisElim_2 (insert β s) y Z = MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval (β, false) (β, true) (y β.submatrixIdentity) (isTranscendenceBasisElim_2 s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval, hγ, hβ]
    · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval, hγ]
  · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval]

theorem finrankIdentityDep_3 {P : (matrixInProof_2 n → submoduleProjectiveVarieties) → Prop} {y : Pt uniformOnInProof} {Z : matrixInProof_2 n → submoduleProjectiveVarieties} (base : P Z)
    (step : ∀ V β, P V → P (MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval (β, false) (β, true) (y β.submatrixIdentity) V)) : P (finrankIdentity y Z) := by
  rw [← univEqFinrankIdentity_2]
  induction (Finset.univ : Finset (FamElimInrDepNilData n)) using Finset.induction_on with
  | empty => rwa [emptyEqZ]
  | insert β s hβ ih => exact insertIdentity_6 hβ y Z ▸ step _ β ih

def matrixInProof_388 {A : Type} [CommRing A] (y : Pt A) : (matrixInProof_2 n → A) →+ (matrixInProof_2 n → A) where
  toFun := finrankIdentity y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [finrankIdentity]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [finrankIdentity, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem surjectiveDep {A : Type} [CommRing A] (y : Pt A) : Function.Surjective (matrixInProof_388 (n := n) y) := fun v =>
  ⟨finrankIdentity (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [matrixInProof_388, finrankIdentity]⟩

end Frames

section Weights
variable {n : ℕ}

theorem iffCastSuccLtLast {β : FamElimInrDepNilData n} : β.submatrixIdentity = 6 ↔ β = none := by
  rcases β with _ | ⟨l, j⟩
  · simp [FamElimInrDepNilData.submatrixIdentity]
  · simpa [FamElimInrDepNilData.submatrixIdentity] using (Fin.castSucc_lt_last l).ne

theorem nStrictBound_2 (hn : 0 < n) (β : FamElimInrDepNilData n) : β.matrixDep < n := by
  rcases β with _ | ⟨l, j⟩
  exacts [hn, j.2]

def valuationIdentity (hn : 0 < n) (β : FamElimInrDepNilData n) : Fin n := ⟨β.matrixDep, nStrictBound_2 hn β⟩

def comapEqValuation (s t : FamElimInrDepNilData n → ℝ≥0) (α : matrixInProof_2 n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem depInProof_40 (hn : 0 < n) (s t : FamElimInrDepNilData n → ℝ≥0) : wt s t = elimInProof_19 (fun α => valuationIdentity hn α.1) (comapEqValuation s t) := by
  funext q
  simp [wt, elimInProof_19, elimInProof_7, valuationIdentity, comapEqValuation, Fin.ext_iff]

theorem depEqElim (hn : 0 < n) (s t : FamElimInrDepNilData n → ℝ≥0) (β : FamElimInrDepNilData n) (j : Fin n) :
    wt s t ((β, false), j) = elimInProof_7 (valuationIdentity hn β) (s β) j := by
  simp [depInProof_40 hn, elimInProof_19, comapEqValuation]

theorem depEqElim_2 (hn : 0 < n) (s t : FamElimInrDepNilData n → ℝ≥0) (β : FamElimInrDepNilData n) (j : Fin n) :
    wt s t ((β, true), j) = elimInProof_7 (valuationIdentity hn β) (t β) j := by
  simp [depInProof_40 hn, elimInProof_19, comapEqValuation]

theorem depInProof_22 (s s' t t' : FamElimInrDepNilData n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem depInProof_36 (ξ : ℝ≥0) (s t : FamElimInrDepNilData n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem depInProof_38 (hn : 0 < n) {s t : FamElimInrDepNilData n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [depEqElim hn, elimInProof_7] using congrFun h ((β, false), valuationIdentity hn β)
  · simpa [depEqElim_2 hn, elimInProof_7] using congrFun h ((β, true), valuationIdentity hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem elimIdentity_20 (hn : 0 < n) {s : FamElimInrDepNilData n → ℝ≥0} (hs : ∀ β, s β = if FamElimInrDepNilData.submatrixIdentity β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then elimInProof_7 (valuationIdentity hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = none <;> simp [depEqElim hn, hs, iffCastSuccLtLast, hβ, elimInProof_7]
  · simp [wt]

end Weights

theorem aEqZero_7 {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R) {σ : Type} [Fintype σ] {Z : σ → submoduleProjectiveVarieties} (h : ConeActMulActionDepthData.FamImpl R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  have sum := W.matrixEqMin h a a
  rw [e, MetricSpaceZeroMulActionCombClass.matrixEqZero_37, eq_comm] at sum
  have κ := W.hValuePos_7
  funext ⟨α, j⟩
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 sum α (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₁ j (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₂ j (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.1 h₃).resolve_right (by positivity)
  simpa using h₄

variable {R : UltrafilterFilterAtTopUniformOnData}

theorem tendstoGtLog_26 : Tendsto (fun i => R.logInProof_17 i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendstoFilter

theorem tendstoGtFilter_4 (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendstoFilter.eventually_gt_atTop 0] with i hJImpl
  rw [mul_div_cancel_right₀ _ hJImpl.ne']

theorem logEqZero : R.FilterLogCondition R.logInProof_17 ∧ R.logHeightLeFinrank_2 R.logInProof_17 = 0 :=
  tIdentity_2 (Eventually.of_forall fun _ => le_rfl) two_pos tendstoGtLog_26

theorem mulEqT {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.FilterLogCondition (fun i => t * R.J i) ∧ R.logHeightLeFinrank_2 (fun i => t * R.J i) = t := by
  refine tIdentity_2 ?_ h2 (tendstoGtFilter_4 t)
  filter_upwards [tendstoGtLog_26.eventually_le_const h0, tendstoFilter.eventually_gt_atTop 0] with i hi hJImpl
  rwa [div_le_iff₀ hJImpl] at hi

theorem tendstoGtLog_4 {u : uniformOnInProof} (h : R.FilterExpCondition_2 u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (FilterExpCondition_2.filterGtLog ⟨C, hC.mono fun i hi => by simpa using hi⟩).1

theorem tendstoGtLog_5 (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendstoFilter

theorem expBound_21 {u : uniformOnInProof} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.logInProof_17 i) ≤ Real.exp (t * R.J i) := by
  have lim := (OfDiscreteFiniteIcoTheory.tendstoGtLog_8.add h).add tendstoGtLog_26
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, tendstoFilter.eventually_gt_atTop 0] with i hi hJImpl
  rw [← add_div, ← add_div, div_le_iff₀ hJImpl] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log hJImpl, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _

theorem filterUpwardsExpBound {X : submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition X R.logInProof_17) (c : ℤ) : R.MatrixDerivationCondition ((c : uniformOnInProof) • X) := fun ε hε => by
  refine MeasureRealNonnegMeasureRealMonoTheory.belowInProof_2 h.finitePlaceEqFinrank _ ?_
  filter_upwards [expBound_21 (u := c) (tendstoGtLog_5 c) hε, tendstoFilter.eventually_ge_atTop 1] with i hi hJImpl
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hJImpl

theorem prodGt_11 {σ : Type} [Fintype σ] {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) {α γ : σ} (hNeInProof : γ ≠ α)
    (u : uniformOnInProof) : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((productUniformMeasure.map (Z α i)).prod (productUniformMeasure.map ((u • Z γ) i))) :=
  ProbabilityTheoryMeasurableIdTheory.expGt_4 (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.measureGtMono α (fun _ : Unit => γ) fun _ => hNeInProof).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()

end ArithmeticProofFramework.PrimePowerModules.FramesWeightsTheory
