module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.SubmoduleEqTop
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.AddBound2

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
open L2Point ShiftLattice RealValuedLattice
variable {L : Type*} [Lattice L] [ShiftLattice L] (F G H : L2Point L)

def oneLeValuation (β γ : ℝ) : L2Point L := (F.shift β).degreeOfLeN (G.shift γ)
def term (τ s : ℝ) : L2Point L := oneLeValuation F G (τ * s) (-(1 - τ) * s)
def of_applyInProof (τ a δ : ℝ) : ℕ → L2Point L
  | 0 => term F G τ a
  | k + 1 => (of_applyInProof τ a δ k).submoduleEqTop (term F G τ (a + (k + 1) * δ))
def aevalEqRange (s : ℝ) : ℝ := ((F.shift s).degreeOfLeN G).integralIdentity
def contDiffAtIdentity (τ s : ℝ) : ℝ :=
  dist H ((F.shift s).degreeOfLeN G) ^ 2 - 2 * (1 - τ) * (s * aevalEqRange F G s - ∫ r in (0:ℝ)..s, aevalEqRange F G r)

theorem expLeRange_2 (β γ : ℝ) : (oneLeValuation F G β γ).pt = ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ G.pt := rfl

theorem shiftIdentity_15 (β γ : ℝ) : oneLeValuation F G β γ = ((F.shift (β - γ)).degreeOfLeN G).shift γ :=
  L2Point.ext (by simp only [expLeRange_2, shiftIdentity_2, orderIsoEq, OrderIso.map_inf, ← shift_add, add_sub_cancel])

theorem distIdentity_117 (β γ : ℝ) : dist H (oneLeValuation F G β γ) ^ 2 = dist H ((F.shift (β - γ)).degreeOfLeN G) ^ 2 +
    2 * γ * (aevalEqRange F G (β - γ) - H.integralIdentity) + γ ^ 2 * rank L := by
  rw [shiftIdentity_15, dist_comm, distIdentity_43, dist_comm, aevalEqRange]

theorem distIdentity_119 (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).degreeOfLeN G) ^ 2 -
    2 * (1 - τ) * s * (aevalEqRange F G s - H.integralIdentity) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, distIdentity_117, show τ * s - -(1 - τ) * s = s by ring]; ring

theorem iocIdentity (s : ℝ) : aevalEqRange F G s = G.integralIdentity - shiftedRelativeRank G F s := by
  simp only [aevalEqRange, integralIdentity, shiftedRelativeRank, rel, orderIsoEq, shiftIdentity_2, inf_comm G.pt, sub_sub_cancel]

theorem shiftIdentity_22 (r : ℝ) : (F.shift (-r)).degreeOfLeN G = ((G.shift r).degreeOfLeN F).shift (-r) :=
  L2Point.ext (by simp only [shiftIdentity_2, orderIsoEq, OrderIso.map_inf, shiftEqA_2, inf_comm])

theorem rankIdentity_6 (r : ℝ) : aevalEqRange F G (-r) = aevalEqRange G F r - r * rank L := by
  rw [aevalEqRange, shiftIdentity_22, integralIdentityIdentity_9, aevalEqRange]; ring

theorem monotoneInProof_40 : Monotone (aevalEqRange F G) := fun _ _ h => strictMonotoneLe (inf_le_inf_right _ (F.monotoneGtShift h))

theorem continuousInProof_30 : Continuous (aevalEqRange F G) := continuousIntegralIdentity.comp (continuousGtShift F G)

theorem continuousInProof_15 (τ : ℝ) : Continuous (contDiffAtIdentity F G H τ) := by
  have h₁ := continuousGtShift F G
  have h₂ := continuousInProof_30 F G
  have h₃ : Continuous fun s => ∫ r in (0:ℝ)..s, aevalEqRange F G r :=
    continuous_iff_continuousAt.2 fun s => (h₂.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  unfold contDiffAtIdentity
  fun_prop

theorem continuousGtDist (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  have h₁ := continuousGtShift F G
  have h₂ := continuousInProof_30 F G
  simp only [distIdentity_119]
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem termLeOfApply (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) : (term F G τ (a + j * δ)).pt ≤ (of_applyInProof F G τ a δ k).pt := by
  induction k, h using Nat.le_induction with
  | base =>
    rcases j with _ | j
    · simp [of_applyInProof]
    · rw [Nat.cast_succ]; exact le_sup_right
  | succ k _ ih => exact ih.trans le_sup_left

theorem ofApplyLeENNReal {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (of_applyInProof F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [of_applyInProof] using h 0 le_rfl
  | succ k ih => exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by simpa using h (k + 1) le_rfl)

include hτ

theorem ofApplyEqAdd (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (of_applyInProof F G τ a δ k).degreeOfLeN (term F G τ (a + (k + 1) * δ)) =
      oneLeValuation F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have upper : (of_applyInProof F G τ a δ k).pt ≤ ShiftLattice.shift (τ * (a + k * δ)) F.pt := ofApplyLeENNReal F G fun j hj =>
    inf_le_left.trans (F.monotoneGtShift (by have := hτ.1; gcongr))
  refine L2Point.ext (le_antisymm (inf_le_inf upper inf_le_right)
    (le_inf (le_trans ?_ (termLeOfApply F G τ a δ le_rfl)) ?_))
  · exact inf_le_inf_left _ (G.monotoneGtShift (by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) hδ]))
  · exact inf_le_inf_right _ (F.monotoneGtShift (by nlinarith [mul_nonneg hτ.1 hδ]))

theorem coeffLeCard (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (oneLeValuation F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤ contDiffAtIdentity F G H τ s - contDiffAtIdentity F G H τ (s - τ * δ) := by
  have t₀ : 0 ≤ τ * δ := mul_nonneg hτ.1 hδ
  have int := fun a b => (monotoneInProof_40 F G).intervalIntegrable (μ := volume) (a := a) (b := b)
  have low : ∫ _ in (s - τ * δ)..s, aevalEqRange F G (s - τ * δ) ≤ ∫ r in (s - τ * δ)..s, aevalEqRange F G r :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (int ..) fun r hr => monotoneInProof_40 F G hr.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul,
    ← intervalIntegral.integral_interval_sub_left (int 0 s) (int 0 _)] at low
  rw [distIdentity_119, distIdentity_117, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, contDiffAtIdentity, contDiffAtIdentity]
  nlinarith [mul_le_mul_of_nonneg_left low (sub_nonneg.2 hτ.2)]

theorem distBound_155 (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (of_applyInProof F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k, (contDiffAtIdentity F G H τ (a + (j + 1) * δ) - contDiffAtIdentity F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [of_applyInProof]
  | succ k ih =>
    have sub := distBound_131 H (of_applyInProof F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have step := coeffLeCard F G H hτ (a + (k + 1) * δ) hδ
    rw [show a + (k + 1) * δ - δ = a + k * δ by ring] at step
    rw [ofApplyEqAdd F G hτ a hδ] at sub
    rw [Finset.sum_range_succ, of_applyInProof]
    linarith

theorem relLeRank_2 (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  have h₁ := (relBound_3 (inf_le_left : (term F G τ s).pt ≤ _) _).trans (relLeRank F (τ * s) (τ * t))
  have h₂ := (relBound_3 (inf_le_right : (term F G τ s).pt ≤ _) _).trans
    (relLeRank G (-(1 - τ) * s) (-(1 - τ) * t))
  rw [← mul_sub, abs_mul, abs_of_nonneg hτ.1] at h₁
  rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hτ.2)] at h₂
  exact (relBound_14 ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

omit hτ

theorem distIdentity_53 (τ c : ℝ) : dist H (term F G τ (-c)) ^ 2 + τ * (contDiffAtIdentity F G H τ c - contDiffAtIdentity F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).degreeOfLeN F) ^ 2 + τ * dist H ((F.shift c).degreeOfLeN G) ^ 2 - τ * (1 - τ) *
      (2 * (((∫ r in (0:ℝ)..c, shiftedRelativeRank F G r) - c * shiftedRelativeRank F G c) + ((∫ r in (0:ℝ)..c, shiftedRelativeRank G F r) - c * shiftedRelativeRank G F c))) := by
  have right : ∀ F G : L2Point L, ∫ r in (0:ℝ)..c, aevalEqRange F G r = c * G.integralIdentity - ∫ r in (0:ℝ)..c, shiftedRelativeRank G F r := fun F G => by
    simp only [iocIdentity]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (antitoneInProof_3 G F).intervalIntegrable]
    simp
  have left : ∫ r in (0:ℝ)..(-c), aevalEqRange F G r = c ^ 2 / 2 * rank L - ∫ r in (0:ℝ)..c, aevalEqRange G F r := by
    have flip := intervalIntegral.integral_comp_neg (a := 0) (b := c) (aevalEqRange F G)
    simp only [rankIdentity_6] at flip
    rw [intervalIntegral.integral_sub (monotoneInProof_40 G F).intervalIntegrable
      ((continuous_mul_const (rank L)).intervalIntegrable ..), intervalIntegral.integral_mul_const,
      integral_id, neg_zero, intervalIntegral.integral_symm 0 (-c)] at flip
    linarith
  have signIdentity : dist H ((F.shift (-c)).degreeOfLeN G) ^ 2 =
      dist H ((G.shift c).degreeOfLeN F) ^ 2 - 2 * c * (aevalEqRange G F c - H.integralIdentity) + c ^ 2 * rank L := by
    rw [shiftIdentity_22, dist_comm, distIdentity_43, dist_comm, aevalEqRange]; ring
  rw [distIdentity_119, contDiffAtIdentity, contDiffAtIdentity, signIdentity, left, right, right, rankIdentity_6, iocIdentity, iocIdentity]
  ring

theorem tendstoGtLog_3 (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (contDiffAtIdentity F G H τ c - contDiffAtIdentity F G H τ (-c))) atTop
      (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  have tail := fun F G : L2Point L => tendstoGtAtTop_34 (antitoneInProof_3 F G) (valueNonneg_34 F G) (integrableOnIoi F G)
  have isOpenMemTarget := fun F G : L2Point L => (tendsto_const_nhds (x := H).dist (tendstoGtShift F G)).pow 2
  simp only [distIdentity_53]
  rw [distEqSubmodule F G, integral_add (integrableOnIoi F G) (integrableOnIoi G F)]
  exact (((isOpenMemTarget G F).const_mul _).add ((isOpenMemTarget F G).const_mul _)).sub
    ((((tail F G).add (tail G F)).const_mul 2).const_mul _)

end ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
