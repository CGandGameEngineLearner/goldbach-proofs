module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.FinUniv

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.UltrafilterLamPlaceClsData
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : UltrafilterFilterAtTopUniformOnData} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → submoduleProjectiveVarieties} {z : ρ → ℕ → ℝ}

theorem updateGtAdd (h : R.LocMeasureCondition_2 V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.MeasureUniformOnCondition (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.LocMeasureCondition_2 (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (UltrafilterFilterAtTopUniformOnData.updateGt_3 h α f hf ⟨1, UltrafilterFilterAtTopUniformOnData.FilterRealCondition.mono' hs.finitePlaceEqFinrank (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_gt_atTop 0] with i hi hJImpl
  have small : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ hJImpl, ← Real.exp_log hJImpl, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun ω hω => small.trans_lt hω

theorem updateInProof_4 (h : R.LocMeasureCondition_2 V z) {α γ : ρ} (hNeInProof : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.LocMeasureCondition_2 (update V α (V α + V γ)) z :=
  updateGtAdd h α (fun _ x => x γ) (fun _ _ _ e => e γ hNeInProof.symm) (h.addGtLog γ) hle

theorem updateIdentity_23 (W : ConeActMulActionDepthData R) (h : ConeActMulActionDepthData.FamImpl R V) {α γ : ρ} (hNeInProof : α ≠ γ)
    (hs : ∃ s, R.MeasureUniformOnCondition (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, subMembership (fun j => b (α, j)) l ≤ subMembership (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  have := W.updateIdentity_2 V α γ 1 1 b hNeInProof h.1 h.2 (UltrafilterFilterAtTopUniformOnData.cGt 1) (UltrafilterFilterAtTopUniformOnData.cGt 1)
    (Eventually.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb
  simpa only [one_smul] using this

structure PairFilterLogUpdateCommData (R : UltrafilterFilterAtTopUniformOnData) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  hPDistinct : α ≠ p
  hQDistinct_2 : α ≠ q
  hNeInProof_3 : α ≠ γ
  natDegreeEqEval : p ≠ q
  hQDistinct : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem logNonneg_10 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_ge_atTop 1).mono fun _ hJImpl => Real.log_nonneg hJImpl

theorem filterUpwardsInProof_2 {x y w : ℕ → ℝ} (hy : R.FilterLogCondition y) (hw : R.FilterLogCondition w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.FilterLogCondition x := by
  obtain ⟨c, hc, hw⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h₁ h₂ using h₁.trans h₂.1
  · filter_upwards [hw, h] with i h₁ h₂ using h₂.2.trans h₁

omit [DecidableEq ρ] in
theorem PairFilterLogUpdateCommData.logGt_3 (s : PairFilterLogUpdateCommData R u z α p q γ) (h : R.LocMeasureCondition_2 V z) : R.FilterLogCondition fun i => z p i + Real.log (u i) := by
  refine filterUpwardsInProof_2 (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, logNonneg_10] with i h₁ h₂
  exact ⟨le_add_of_nonneg_right (Real.log_natCast_nonneg _), by linarith⟩

omit [Fintype ρ] [DecidableEq ρ] in
theorem PairFilterLogUpdateCommData.signIdentity (s : PairFilterLogUpdateCommData R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
  filter_upwards [s.pair, s.top, s.low, logNonneg_10] with i h₁ h₂ h₃ h₄
  linarith [h₁.1, Real.log_natCast_nonneg (u i)]

omit [DecidableEq ρ] in
theorem PairFilterLogUpdateCommData.addGtLog (s : PairFilterLogUpdateCommData R u z α p q γ) (hu : (valuationSubringInProof.inf u).SubringLamCondition R) (h : R.LocMeasureCondition_2 V z) :
    R.MeasureUniformOnCondition (coeffEqSupport u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ Unit ⊕ Empty ↪ ρ := ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
    rintro (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩) e
    exacts [rfl, absurd e s.natDegreeEqEval, absurd e.symm s.natDegreeEqEval, rfl]⟩
  have mvPolynomialLeCard : R.IsCMCondition (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty → submoduleProjectiveVarieties) (z p) (z q) Empty.elim u :=
    { hElimGt := by
        convert h.comp e using 1 <;> funext k <;> rcases k with _ | _ | ⟨⟨⟩⟩ <;> rfl
      idealQuotient := s.pair.mono fun _ h => h.1
      hLogBound_4 := hu.1.and (s.pair.mono fun _ h => h.2)
      depth := hu.2.2 u rfl
      transLt := h.2.1 q
      size := s.logGt_3 h }
  exact mvPolynomialLeCard.addGtLog_2 ()

theorem PairFilterLogUpdateCommData.updateInProof_12 (s : PairFilterLogUpdateCommData R u z α p q γ) (hu : (valuationSubringInProof.inf u).SubringLamCondition R) (h : R.LocMeasureCondition_2 V z) :
    R.LocMeasureCondition_2 (update V α (V α + (coeffEqSupport u • V p + V q))) z :=
  updateGtAdd h α (fun i x => u i * x p + x q) (fun _ _ _ e => by simp only [e p s.hPDistinct.symm, e q s.hQDistinct_2.symm])
    (s.addGtLog hu h) s.top

variable {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem infIdentity_7 (hn : 0 < R.n) (hu : (valuationSubringInProof.inf u).SubringLamCondition R) (s : PairFilterLogUpdateCommData R u z α p q γ) (h : R.LocMeasureCondition_2 V z)
    (hpq : SubMembershipCondition (fun j => w (p, j)) fun j => w (q, j)) (updateComm : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (coeffEqSupport u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have h' := s.updateInProof_12 hu h
  have toFunInvFun := W.updateIdentity_12 hn hu (hu.2.2 u rfl) h s.natDegreeEqEval s.pair (s.logGt_3 h) w hpq
  have back := W.updateIdentity_12 hn hu (hu.2.2 u rfl) h' s.natDegreeEqEval s.pair (s.logGt_3 h) w hpq
  have evalEqZero_3 : ConeActMulActionDepthData.FamImpl R (update V p (coeffEqSupport u • V p + V q)) := by
    have := (ConeActMulActionDepthData.FamImpl.famInProof_2 h).mvPolynomialDvdAeval s.natDegreeEqEval (β := coeffEqSupport u) (χ := 1) hu.2.1
      (hu.1.mono fun i hi => Int.natCast_ne_zero.2 (two_pos.trans_le hi).ne')
      ⟨_, by simpa only [one_smul] using s.addGtLog hu h⟩
    simpa only [one_smul] using this
  have flat := updateIdentity_23 W.toConeActMulActionDepthData evalEqZero_3 s.hPDistinct (b := w)
    ⟨_, by simpa only [update_self, update_of_ne s.hPDistinct] using h'.addGtLog α⟩ fun l => by simp only [updateComm, le_refl]
  simp only [valuationSubringInProof.natDegreeIdentity, update_of_ne s.hPDistinct.symm, update_of_ne s.hQDistinct_2.symm] at toFunInvFun back
  rw [update_self, update_of_ne s.hPDistinct, update_comm s.hPDistinct.symm] at flat
  rw [← back, flat, toFunInvFun]

theorem infIdentity_4 (hn : 0 < R.n) (hu : (valuationSubringInProof.inf u).SubringLamCondition R) (s : PairFilterLogUpdateCommData R u z α p q γ) (h : R.LocMeasureCondition_2 V z)
    (hpq : SubMembershipCondition (fun j => w (p, j)) fun j => w (q, j)) (updateComm : ∀ j, w (α, j) = w (p, j))
    (updateComm_2 : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have low : ∀ {V' : ρ → submoduleProjectiveVarieties}, R.LocMeasureCondition_2 V' z → W.K (update V' q (V' q + V' γ)) w = W.K V' w := fun h' =>
    updateIdentity_23 W.toConeActMulActionDepthData (.famInProof_2 h') s.hQDistinct
      ⟨_, by simpa only [update_self] using (updateInProof_4 h' s.hQDistinct s.low).addGtLog q⟩ fun l => by simp only [updateComm_2, le_refl]
  have h' := updateInProof_4 h s.hNeInProof_3 s.signIdentity
  rw [← infIdentity_7 W hn hu s h' hpq updateComm, ← low (s.updateInProof_12 hu h'), ← low h,
    ← infIdentity_7 W hn hu s (updateInProof_4 h s.hQDistinct s.low) hpq updateComm]
  congr 2
  simp only [update_self, update_idem, update_of_ne s.hPDistinct.symm, update_of_ne s.hQDistinct_2.symm, update_of_ne s.hNeInProof_3.symm,
    update_of_ne s.hQDistinct_2, update_of_ne s.natDegreeEqEval, update_comm s.hQDistinct_2]
  congr 1
  abel

end ArithmeticProofFramework.Ultralimits.UltrafilterLamPlaceClsData
