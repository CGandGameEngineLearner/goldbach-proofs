module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.Low
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.Matrix

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace SupCommLeSupOfLeLeftTheory
open SubmoduleSystem SubmoduleSystem.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def linearIndependentEqInl (x : ρ → PartitionPath MixedAlphabetIndex) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) : FilteredColumnSystem MixedAlphabetIndex ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).dilate ξ) fun _ => PartitionPath.zero, rootInProof n b ξ ϑ⟩

def expExpPos_3 (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem valueNeZero_227 (t : ℝ) : expExpPos_3 t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

variable {Z : PowerInvariantGaussianModel} {x : ρ → PartitionPath MixedAlphabetIndex} (hx : ∀ j, (x j).IsFinitelySupportedFiltration) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} (h : MatrixSubStepIntervalIntegralData (fun j => Z.F (x j)) b v S) {ϑ : ℝ} (hValuePos_4 : 0 < ϑ)

omit [Fintype ρ] in
include hx in
theorem expIsAdmissible (t : ℝ) : (linearIndependentEqInl x b v (Real.exp t) ϑ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration := by
  refine ⟨?_, matrixFromCols_2 v⟩
  rintro (j | i)
  · exact aevalIffImpMap.scale (hx j) (Real.exp_pos t)
  · exact aevalIffImpMap.zero

omit [Fintype ρ] in
include hx in
theorem expIdentity_87 (t : ℝ) :
    (fun i => Z.F ((linearIndependentEqInl x b v (Real.exp t) ϑ).x i)) = elimInProof_74 n (fun j => Z.F (x j)) (expExpPos_3 t) := by
  funext i
  rcases i with j | i
  · exact Z.rep.evalIffEqScaleRoots aevalIffImpMap Z.model (hx j) (valueNeZero_227 t)
  · exact Z.rep.zero

section Local
variable {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.LocalImpl ℓ)

def relGrpOver_10 (D : Z.LocalImpl ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.grpOverPrimes_2.grpOver (S (i + 1)))
    (D.R.T.subInProof ϑ (D.grpOverPrimes_2.grpOver (S i) ⊔ columnImage (fun j => v j i) D.R.T.o))

def relInProof_11 (D : Z.LocalImpl ℓ) (x : ρ → PartitionPath MixedAlphabetIndex) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.subInProof_76 (x j) (b j) t) (D.R.T.subInProof φ (D.R.mvPolynomialEqLam (x j) (b j)))

omit [DecidableEq ρ] in
include hx hℓ in
theorem tendstoRel (φ : ℝ) : Tendsto (relInProof_11 D x b φ) atTop (𝓝 0) := by
  have one : ∀ j, Tendsto (fun t => D.R.T.rel (D.R.subInProof_76 (x j) (b j) t) (D.R.T.subInProof φ (D.R.mvPolynomialEqLam (x j) (b j))))
      atTop (𝓝 0) := fun j =>
    (ClosedSubmoduleSystem.rangeGtRel (fun t => (D.R.T.C Unit).inf_mem hSSIdentityMem (D.R.T.scale_mem_C _ _
      (D.R.T.L_le_C _ (D.R.fMembershipMem (aevalIffImpMap.scale (hx j) (Real.exp_pos t))))))
      (D.R.antitoneInProof_6 aevalIffImpMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R) (hx j) (b j))).2 φ
  have lim := tendsto_finsetSum Finset.univ fun j _ => one j
  rwa [Finset.sum_const_zero] at lim

omit [DecidableEq ρ] in
theorem tendstoGt_18 : Tendsto (relGrpOver_10 D v S) atTop (𝓝 (∑ i : Fin n, D.R.T.rel (D.grpOverPrimes_2.grpOver (S (i + 1)))
    (D.grpOverPrimes_2.grpOver (S i) ⊔ columnImage (fun j => v j i) D.R.T.o))) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  refine (ClosedSubmoduleSystem.tendstoGtRel_2 (D.grpOverPrimes_2.pure (S (i + 1))).1.1
    ((D.R.T.C ρ).sup_mem (D.grpOverPrimes_2.pure (S i)).1.1 (scalarColumnImageMembership _ hSSIdentityMem))).congr fun φ => ?_
  rw [ClosedSubmoduleSystem.subInProof, sup_comm]
  exact D.R.T.toMeasuredSubmoduleSystem.relIdentity_9 le_sup_right _

include hx h in
theorem relBound_58 (hValuePos_4 : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((isUnitGtElim (linearIndependentEqInl x b v (Real.exp t) ϑ).v fun i => D.R.T.scale (-(linearIndependentEqInl x b v (Real.exp t) ϑ).β i)
        (D.R.U ((linearIndependentEqInl x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.grpOverPrimes_2.grpOver (S 0)) (fun i : Fin n => columnImage (fun j => v j i) D.R.T.o) ϑ) ≤ relInProof_11 D x b (ϑ * (n + 1)) t := by
  set Y : D.R.T.Sub ρ := Finset.univ.sup fun i : Fin n =>
    D.R.T.scale (ϑ * ((i : ℕ) + 1)) (columnImage (fun j => v j i) D.R.T.o) with hY
  have hYSubsetMulAction : Y ≤ D.R.T.o.pow ρ := Finset.sup_le fun i _ =>
    (D.R.T.scale_le _ (by positivity) _ (scalarColumnImageMembership _ hSSIdentityMem)).trans (scalarColumnImageBound _ _)
  have e : (isUnitGtElim (linearIndependentEqInl x b v (Real.exp t) ϑ).v fun i => D.R.T.scale (-(linearIndependentEqInl x b v (Real.exp t) ϑ).β i)
      (D.R.U ((linearIndependentEqInl x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ =
      Y ⊔ isUnitGtElim 1 fun j => D.R.subInProof_76 (x j) (b j) t := by
    simp only [linearIndependentEqInl, matrixEqInl, rootInProof, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    have mvPolynomialInProof_12 : (isUnitGtElim v fun i : Fin n => D.R.T.scale (ϑ * ((i : ℕ) + 1)) D.R.T.o) = Y := by
      simp only [hY, scalarColumnImageIdentity_2 _ _ hSSIdentityMem, isUnitGtElim]
    rw [mvPolynomialInProof_12, sup_comm, sup_inf_assoc_of_le _ hYSubsetMulAction, matrixIdentity_334]
    rfl
  have hTraceIdentity : Y ≤ low (D.grpOverPrimes_2.grpOver (S 0)) (fun i : Fin n => columnImage (fun j => v j i) D.R.T.o) ϑ :=
    le_sup_of_le_left le_sup_right
  rw [e, D.R.T.toMeasuredSubmoduleSystem.relIdentity_9 hTraceIdentity]
  refine (relBound_22 _ _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (D.R.T.toMeasuredSubmoduleSystem.relBound _ ?_) (D.R.T.toMeasuredSubmoduleSystem.relBound_5 _ _ _)
  rw [ClosedSubmoduleSystem.subInProof, SubmoduleSystem.Sub.subDirectSumSubmodules, nIdentity]
  refine sup_le_sup (le_sup_of_le_left ?_) ?_
  · rw [← D.hGrpOverIdentity_3 _ _ (hx j)]
    refine (grpOverBound_6 D.grpOverPrimes_2 _ _).trans (D.grpOverPrimes_2.grpOver.monotone ?_)
    rw [h.zero]
    refine le_trans (le_of_eq ?_) (scalarColumnImageBound_2 (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j)
    exact congrArg (columnImage · _) (matrixIdentity_419 v j)
  · rw [ClosedSubmoduleSystem.univIdentitySupIdentityEq _ hSSIdentityMem]
    exact scalarColumnImageBound _ _

include hx h hValuePos_4 hℓ in
theorem eNNRealBound_34 (t : ℝ) : relGrpOver_10 D v S ϑ ≤
    ENNReal.ofReal (Z.J (linearIndependentEqInl x b v (Real.exp t) ϑ) - Z.Δ ℓ (linearIndependentEqInl x b v (Real.exp t) ϑ)) +
      relInProof_11 D x b (ϑ * (n + 1)) t := by
  obtain ⟨B, hB, hrel⟩ := grpOverEqENNReal hℓ D (expIsAdmissible hx (b := b) (v := v) (ϑ := ϑ) t)
  rw [expIdentity_87 hx] at hB
  have hpure := fun k => (D.grpOverPrimes_2.pure (S k)).1
  have h₁ := relBound_41 (P := fun k => D.grpOverPrimes_2.grpOver (S k))
    (V := fun i : Fin n => columnImage (fun j => v j i) D.R.T.o) hpure
    (fun i k hik hk => D.grpOverPrimes_2.grpOver.monotone (h.mono hik hk)) (fun i => scalarColumnImageMembership _ hSSIdentityMem) (fun i => ?_) hValuePos_4.le
    (B := B ⊓ D.R.T.o.pow ρ) fun k hk => le_inf ?_ ?_
  · refine h₁.trans ((D.R.T.toMeasuredSubmoduleSystem.relBound_2 _ _ _).trans (add_le_add ?_ (relBound_58 hx h D hValuePos_4.le t)))
    exact (D.R.T.toMeasuredSubmoduleSystem.relBound_7 _ _ _).trans hrel.le
  · have ho : D.grpOverPrimes_2.grpOver (⊤ : Z.M.Sub Unit) = D.R.T.o := (D.grpOverPrimes_2.subIdentity_2 Z.rep.mass).trans (nIdentity _)
    rw [← ho]
    exact (grpOverBound_6 D.grpOverPrimes_2 _ _).trans (D.grpOverPrimes_2.grpOver.monotone (h.scalarColumnImageLeAdd i))
  · have h₂ := hB (-(ϑ * k))
    rw [neg_neg] at h₂
    exact ((ClosedSubmoduleSystem.monotoneInProof _ (hpure k).1 (D.grpOverPrimes_2.pure _).1.1).2
      (D.grpOverPrimes_2.grpOver.monotone (h.matrixBound_67 (valueNeZero_227 t) hValuePos_4 hk le_rfl))).trans h₂
  · exact (D.R.T.scale_le _ (by positivity) _ (hpure k).1).trans (hpure k).2.1
end Local

include hx h hValuePos_4 in
theorem eNNRealBound_7 (D : ∀ ℓ : Nat.Primes, Z.LocalImpl ℓ) (P : Finset Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ matrixInProof_370 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => FiniteMassSubmoduleSystem.rank ((Z.F (x j)).step (b j)))
        (fun i : Fin n => FiniteMassSubmoduleSystem.rank (S (i + 1)) - FiniteMassSubmoduleSystem.rank (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * relGrpOver_10 (D ℓ) v S ϑ ≤
        ENNReal.ofReal (logWeightPlusEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε' := half_pos hε
  have hMap_296 : ∀ᶠ t in atTop, ∀ j, FiniteMassSubmoduleSystem.rank ((Z.F (x j)).step (b j - (ϑ * n + 1) / Real.exp t)) ≤
      FiniteMassSubmoduleSystem.rank ((Z.F (x j)).step (b j)) + ε := eventually_all.2 fun j =>
    (tendstoGtStep_10 _ _ (by positivity)).eventually (eventually_le_nhds (lt_add_of_pos_right _ hε))
  have hMap_303 : ∀ᶠ t in atTop, ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * relInProof_11 (D ℓ) x b (ϑ * (n + 1)) t ≤
      ENNReal.ofReal (ε / 2) := by
    have lim := tendsto_finsetSum P fun ℓ _ => ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.log ℓ))
      (tendstoRel hx (b := b) ℓ.2 (D ℓ) (ϑ * (n + 1))) (.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero, Finset.sum_const_zero] at lim
    exact lim.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hε'))
  obtain ⟨t, h₁, h₂⟩ := (hMap_296.and hMap_303).exists
  have hs := expIsAdmissible hx (b := b) (v := v) (ϑ := ϑ) t
  set s := linearIndependentEqInl x b v (Real.exp t) ϑ with hsdef
  obtain ⟨sh, w, hsh, hw, hle⟩ := Z.model.primeDefectAxioms.star s hs
    (P.map ⟨fun ℓ : Nat.Primes => (ℓ : ℕ), Nat.Primes.coe_nat_injective⟩)
    (fun ℓ hℓ => by obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hℓ; exact p.2) _ hε'
  have hEDistinct : ∀ β', jd (Matrix.fromCols 1 v) (elimInProof_74 n (fun j => Z.F (x j)) (expExpPos_3 t)) (rootInProof n b (expExpPos_3 t) ϑ) +
      ∑ i, sh i * (β' i - rootInProof n b (expExpPos_3 t) ϑ i) ≤
      jd (Matrix.fromCols 1 v) (elimInProof_74 n (fun j => Z.F (x j)) (expExpPos_3 t)) β' := fun β' => by
    have : Z.J s + ∑ i, sh i * (β' i - s.β i) ≤ Z.J (s.withShifts β') := hsh β'
    rw [repDegGt hs, repDegGt (s := s.withShifts β') hs] at this
    rw [← expIdentity_87 hx (b := b) (v := v) (ϑ := ϑ) t]
    exact this
  refine ⟨w, wMemMatrix hw ?_, ?_⟩
  · rintro (j | i)
    · exact (h.inlLeStep (valueNeZero_227 t) hValuePos_4 Z.rep.mass hEDistinct j).trans (h₁ j)
    · exact (h.inrLeAdd (valueNeZero_227 t) hValuePos_4 Z.rep.mass hEDistinct i).trans (le_add_of_nonneg_right hε.le)
  · have differentiableOnEqExp : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
    have hJImpl : ∀ ℓ : Nat.Primes, 0 ≤ Z.J s - Z.Δ ℓ s := fun ℓ => sub_nonneg.2 (Z.model.primeDefectAxioms.le ℓ ℓ.2 s hs)
    rw [Finset.sum_map] at hle
    calc _ ≤ ∑ ℓ ∈ P, (ENNReal.ofReal (Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
          ENNReal.ofReal (Real.log ℓ) * relInProof_11 (D ℓ) x b (ϑ * (n + 1)) t) := Finset.sum_le_sum fun ℓ _ => by
          rw [ENNReal.ofReal_mul (differentiableOnEqExp ℓ), ← mul_add]
          exact mul_le_mul_right (eNNRealBound_34 hx h hValuePos_4 ℓ.2 (D ℓ) t) _
      _ ≤ ENNReal.ofReal (logWeightPlusEntropy s.v w + ε / 2) + ENNReal.ofReal (ε / 2) := by
          rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun ℓ _ => mul_nonneg (differentiableOnEqExp ℓ) (hJImpl ℓ)]
          exact add_le_add (ENNReal.ofReal_le_ofReal hle) h₂
      _ ≤ _ := by
          refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
          rw [add_assoc, ← ENNReal.ofReal_add hε'.le hε'.le, add_halves]
          rfl

end SupCommLeSupOfLeLeftTheory
end ArithmeticProofFramework
