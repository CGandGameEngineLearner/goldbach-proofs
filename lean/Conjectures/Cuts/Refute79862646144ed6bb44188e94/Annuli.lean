import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Deterministic
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Frame
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.MarkedLaw
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Strip
import Mathlib.Analysis.Complex.Norm
import Mathlib.Probability.Independence.Basic

/-!
# Simultaneous success of the surrounding annuli

This module proves the counting, geometric and weak-limit steps of the
coarse cone estimate. All probability bounds concern deterministic center
lists. The marked point is used only after obtaining a common full-measure
event. The local field laws and the frame data remain inputs.

The last section gives a direct proof of the required oscillation bound
from finite nets of centered Gaussian increments and local energy estimates.
It uses one-dimensional Gaussian tails and a finite family of integer weights.

A list is a sequence of centers, relevant only on the current window.
The single-level failure parameter is written as `ρ ^ 100` to avoid
fractional powers in the summable bound.
-/

noncomputable section

open MeasureTheory Filter
open scoped Classical

namespace Peres
namespace Annuli

variable {Ω Z : Type*}

/-- Separation by at least four scales makes the annuli of a fixed list
disjoint. The geometric implication is used in the probabilistic input. -/
def Separated (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → i + 4 ≤ j

/-- Failure at every member of a fixed set of levels. -/
def failures (success : Ω → ℕ → Z → Prop) (z : ℕ → Z) (s : Finset ℕ) : Set Ω :=
  {ω | ∀ j ∈ s, ¬ success ω j (z j)}

/-- Candidate blocks of at least one percent of the window in a single
residue class. Blocks need not consist of consecutive levels. -/
def blocks (J r : ℕ) : Finset (Finset ℕ) :=
  (Finset.Ico J (2 * J)).powerset.filter
    (fun s => J ≤ 100 * s.card ∧ ∀ j ∈ s, j % 4 = r)

theorem blocks_card (J r : ℕ) : ((blocks J r).card : ℝ) ≤ 2 ^ J := by
  have h : (blocks J r).card ≤ 2 ^ J := by
    apply (Finset.card_filter_le _ _).trans
    rw [Finset.card_powerset, Nat.card_Ico, show 2 * J - J = J by omega]
  exact_mod_cast h

theorem blocks_separated {J r : ℕ} {s : Finset ℕ} (hs : s ∈ blocks J r) :
    Separated s := by
  have hr := (Finset.mem_filter.mp hs).2.2
  intro i hi j hj hij
  have hi' := hr i hi
  have hj' := hr j hj
  omega

/-- Finite union of all witnesses that a residue class contains too many
failures on some list. -/
def bad (lists : ℕ → Finset (ℕ → Z)) (success : Ω → ℕ → Z → Prop) (J : ℕ) : Set Ω :=
  ⋃ z ∈ lists J, ⋃ r ∈ Finset.range 4, ⋃ s ∈ blocks J r, failures success z s

variable {lists : ℕ → Finset (ℕ → Z)} {success : Ω → ℕ → Z → Prop}
  {osc : Ω → ℕ → Z → ℝ} {ω : Ω} {J : ℕ} {z : ℕ → Z}

section Probability

variable [MeasurableSpace Ω] {μ : Measure Ω} {K ρ : ℝ}

/-- On disjoint annuli only the failure events at the prescribed levels
must be mutually independent. The index type is precisely the chosen block. -/
theorem failures_le_of_iIndepSet {s : Finset ℕ} {ε : ℝ}
    (hind : ProbabilityTheory.iIndepSet
      (fun j : ↥s => {ω | ¬ success ω j (z j)}) μ)
    (hp : ∀ j ∈ s, μ.real {ω | ¬ success ω j (z j)} ≤ ε) :
    μ.real (failures success z s) ≤ ε ^ s.card := by
  let f : ↥s → Set Ω := fun j => {ω | ¬ success ω j (z j)}
  have he : failures success z s = ⋂ j ∈ (Finset.univ : Finset ↥s), f j := by
    ext ω
    simp [failures, f, Subtype.forall]
  change ProbabilityTheory.iIndepSet f μ at hind
  rw [he, Measure.real, hind.meas_biInter, ENNReal.toReal_prod]
  calc
    _ ≤ ∏ _j : ↥s, ε := Finset.prod_le_prod₀
      (fun _ _ => ENNReal.toReal_nonneg) (fun j _ => hp j j.property)
    _ = ε ^ s.card := by simp

theorem bad_bound (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hn : ((lists J).card : ℝ) ≤ K ^ J)
    (hp : ∀ z ∈ lists J, ∀ s ⊆ Finset.Ico J (2 * J), Separated s →
      μ.real (failures success z s) ≤ (ρ ^ 100) ^ s.card) :
    μ.real (bad lists success J) ≤ 4 * (2 * K * ρ) ^ J := by
  have hr : ((Finset.range 4).card : ℝ) ≤ 4 := by simp
  calc
    _ ≤ K ^ J * (4 * (2 ^ J * ρ ^ J)) := by
      unfold bad
      refine Strip.union_bound hn (by positivity) fun z hz => ?_
      refine Strip.union_bound hr (by positivity) fun r _ => ?_
      refine Strip.union_bound (blocks_card J r) (by positivity) fun s hs => ?_
      obtain ⟨hsub, hsize, _⟩ := Finset.mem_filter.mp hs
      refine (hp z hz s (Finset.mem_powerset.mp hsub) (blocks_separated hs)).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hρ.le hρ' hsize
    _ = _ := by rw [mul_pow, mul_pow]; ring

theorem ae_avoid_bad [IsFiniteMeasure μ] (hK : 1 ≤ K)
    (hρ : 0 < ρ) (hd : 2 * K * ρ < 1)
    (h : ∀ᶠ J : ℕ in atTop, ((lists J).card : ℝ) ≤ K ^ J ∧
      ∀ z ∈ lists J, ∀ s ⊆ Finset.Ico J (2 * J), Separated s →
        μ.real (failures success z s) ≤ (ρ ^ 100) ^ s.card) :
    ∀ᵐ ω ∂μ, ∀ᶠ J in atTop, ω ∉ bad lists success J := by
  have hρ' : ρ ≤ 1 := by nlinarith
  apply Strip.ae_avoid ((summable_geometric_of_lt_one (by positivity) hd).mul_left 4)
  filter_upwards [h] with J hJ
  exact bad_bound hρ hρ' hJ.1 hJ.2

end Probability

/-- Summing the four residue classes costs four percent of the window.
The estimate holds simultaneously for all lists on the complement of `bad`. -/
theorem few_failures (h : ω ∉ bad lists success J) (hz : z ∈ lists J) :
    100 * ((Finset.Ico J (2 * J)).filter
      (fun j => ¬ success ω j (z j))).card < 4 * J := by
  let F := (Finset.Ico J (2 * J)).filter (fun j => ¬ success ω j (z j))
  let s (r : ℕ) := F.filter (fun j => j % 4 = r)
  have hpart : F.card = ∑ r ∈ Finset.range 4, (s r).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun j : ℕ => j % 4)
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hres : ∀ r ∈ Finset.range 4, 100 * (s r).card < J := by
    intro r hr
    by_contra! hlarge
    have hsub : s r ⊆ Finset.Ico J (2 * J) :=
      (Finset.filter_subset _ F).trans (Finset.filter_subset _ _)
    have hs : s r ∈ blocks J r :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hlarge,
        fun _ hj => (Finset.mem_filter.mp hj).2⟩
    apply h
    unfold bad
    refine Set.mem_iUnion₂.mpr ⟨z, hz, Set.mem_iUnion₂.mpr ⟨r, hr,
      Set.mem_iUnion₂.mpr ⟨s r, hs, ?_⟩⟩⟩
    intro j hj
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
  have hsum : (∑ r ∈ Finset.range 4, 100 * (s r).card) < ∑ _ ∈ Finset.range 4, J :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by decide)⟩ hres
  rw [← Finset.mul_sum, ← hpart, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  exact hsum

/-- The sum-of-squares estimate bounds the number of large oscillations
without assuming independence among them. -/
theorem few_oscillations {u : ℕ → ℝ} {B C : ℝ} (hB : 0 < B) (hBC : 25 * C ≤ B ^ 2)
    (he : (∑ j ∈ Finset.Ico J (2 * J), (u j) ^ 2) ≤ C * J) :
    25 * ((Finset.Ico J (2 * J)).filter (fun j => ¬ |u j| ≤ B)).card ≤ J := by
  let F := (Finset.Ico J (2 * J)).filter (fun j => ¬ |u j| ≤ B)
  have hsum : (F.card : ℝ) * B ^ 2 ≤ C * J := by
    calc
      _ = ∑ _ ∈ F, B ^ 2 := by simp
      _ ≤ ∑ j ∈ F, (u j) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        rw [sq_le_sq, abs_of_pos hB]
        exact (not_le.mp (Finset.mem_filter.mp hj).2).le
      _ ≤ ∑ j ∈ Finset.Ico J (2 * J), (u j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)
      _ ≤ C * J := he
  have hcount : 25 * (F.card : ℝ) ≤ J := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < B ^ 2)
    nlinarith [mul_le_mul_of_nonneg_right hBC (Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  exact_mod_cast hcount

/-- A usable level has both frames and controlled oscillations. One scalar
can majorize all four oscillations at a center. -/
def goodLevels (success : Ω → ℕ → Z → Prop) (osc : Ω → ℕ → Z → ℝ)
    (B : ℝ) (ω : Ω) (z : ℕ → Z) (J : ℕ) : Finset ℕ :=
  (Finset.Ico J (2 * J)).filter
    (fun j => success ω j (z j) ∧ |osc ω j (z j)| ≤ B)

/-- The two losses total at most eight percent, leaving room in the
ninety-percent bound. -/
theorem many_good {B C : ℝ} (hB : 0 < B) (hBC : 25 * C ≤ B ^ 2)
    (h : ω ∉ bad lists success J) (hz : z ∈ lists J)
    (he : (∑ j ∈ Finset.Ico J (2 * J), (osc ω j (z j)) ^ 2) ≤ C * J) :
    90 * J ≤ 100 * (goodLevels success osc B ω z J).card := by
  let I := Finset.Ico J (2 * J)
  let F := I.filter (fun j => ¬ success ω j (z j))
  let D := I.filter (fun j => ¬ |osc ω j (z j)| ≤ B)
  let G := goodLevels success osc B ω z J
  have hf : 100 * F.card < 4 * J := few_failures h hz
  have hd : 25 * D.card ≤ J := few_oscillations
    (u := fun j => osc ω j (z j)) hB hBC he
  have hs : I ⊆ G ∪ (F ∪ D) := by
    intro j hj
    by_cases hjf : success ω j (z j)
    · by_cases hjd : |osc ω j (z j)| ≤ B
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hjf, hjd⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hj, hjd⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hj, hjf⟩))
  have hcard : I.card ≤ G.card + (F.card + D.card) :=
    (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hi : I.card = J := by unfold I; rw [Nat.card_Ico]; omega
  change 90 * J ≤ 100 * G.card
  omega

end Annuli

variable {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {lists : ℕ → Finset (ℕ → Z)} {success : Ω → ℕ → Z → Prop}
  {osc : Ω → ℕ → Z → ℝ} {B C : ℝ}

/-- Uniform oscillation energy from a one-list concentration inequality.
The last hypothesis has the usual Gaussian concentration form for the
square root of the sum of squares, with mean bound `m * √J` and scale `σ`.
There is no independence requirement on the oscillations or lists. -/
theorem uniform_energy_of_concentration [IsFiniteMeasure μ] {K m σ : ℝ}
    (hK : 1 ≤ K)
    (hn : ∀ᶠ J : ℕ in atTop, ((lists J).card : ℝ) ≤ K ^ J)
    (ht : ∀ᶠ J : ℕ in atTop, ∀ z ∈ lists J, ∀ t : ℝ, 0 < t →
      μ.real {ω | (m * Real.sqrt J + σ * t) ^ 2 <
        ∑ j ∈ Finset.Ico J (2 * J), (osc ω j (z j)) ^ 2} ≤ Real.exp (-(t ^ 2) / 2)) :
    ∀ᵐ ω ∂μ, ∀ᶠ J : ℕ in atTop, ∀ z ∈ lists J,
      (∑ j ∈ Finset.Ico J (2 * J), (osc ω j (z j)) ^ 2) ≤ (m + 2 * K * σ) ^ 2 * J := by
  let E (J : ℕ) := ⋃ z ∈ lists J, {ω | (m + 2 * K * σ) ^ 2 * J <
    ∑ j ∈ Finset.Ico J (2 * J), (osc ω j (z j)) ^ 2}
  have hd : K * Real.exp (-K) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp K]
  have hu : ∀ᵐ ω ∂μ, ∀ᶠ J in atTop, ω ∉ E J := by
    apply Strip.ae_avoid (summable_geometric_of_lt_one (by positivity) hd)
    filter_upwards [hn, ht, eventually_ge_atTop 1] with J hJ htJ hpos
    rw [mul_pow]
    unfold E
    refine Strip.union_bound hJ (by positivity) fun z hz => ?_
    have hs := Real.sq_sqrt (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
    have he : (m + 2 * K * σ) ^ 2 * J =
        (m * Real.sqrt J + σ * (2 * K * Real.sqrt J)) ^ 2 := by
      rw [show m * Real.sqrt J + σ * (2 * K * Real.sqrt J) =
        (m + 2 * K * σ) * Real.sqrt J by ring, mul_pow, hs]
    have hj : 0 < J := hpos
    rw [he]
    refine (htJ z hz (2 * K * Real.sqrt J) (by positivity)).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_pow, hs]
    have ha : K ≤ 2 * K ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  filter_upwards [hu] with ω hω
  filter_upwards [hω] with J hj
  exact fun z hz => le_of_not_gt fun h => hj (Set.mem_iUnion₂.mpr ⟨z, hz, h⟩)

/-- Inputs on the base law. The product estimate is required only for
separated levels of a deterministic list. No estimate on the law of a
randomly selected list is assumed. -/
def AnnulusNet (μ : Measure Ω) (lists : ℕ → Finset (ℕ → Z))
    (success : Ω → ℕ → Z → Prop) (osc : Ω → ℕ → Z → ℝ) (C : ℝ) : Prop :=
  IsFiniteMeasure μ ∧
  (∃ K ρ : ℝ, 1 ≤ K ∧ 0 < ρ ∧ 2 * K * ρ < 1 ∧
    ∀ᶠ J : ℕ in atTop, ((lists J).card : ℝ) ≤ K ^ J ∧
      ∀ z ∈ lists J, ∀ s ⊆ Finset.Ico J (2 * J), Annuli.Separated s →
        μ.real (Annuli.failures success z s) ≤ (ρ ^ 100) ^ s.card) ∧
  (∀ᵐ ω ∂μ, ∀ᶠ J : ℕ in atTop, ∀ z ∈ lists J,
    (∑ j ∈ Finset.Ico J (2 * J), (osc ω j (z j)) ^ 2) ≤ C * J)

/-- Taking the single-level failure bound sufficiently small beats the
entropy of the lists. The frame allowance is fixed before sampling. -/
theorem annulusNet_of_small_failure [IsFiniteMeasure μ]
    {L : Type*} {frame : L → Ω → ℕ → Z → Prop} {K : ℝ}
    (hK : 1 ≤ K) (hn : ∀ᶠ J : ℕ in atTop, ((lists J).card : ℝ) ≤ K ^ J)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ l : L, ∀ᶠ J : ℕ in atTop,
      ∀ z ∈ lists J, ∀ s ⊆ Finset.Ico J (2 * J), Annuli.Separated s →
        μ.real (Annuli.failures (frame l) z s) ≤ ε ^ s.card)
    (he : ∀ᵐ ω ∂μ, ∀ᶠ J : ℕ in atTop, ∀ z ∈ lists J,
      (∑ j ∈ Finset.Ico J (2 * J), (osc ω j (z j)) ^ 2) ≤ C * J) :
    ∃ l : L, AnnulusNet μ lists (frame l) osc C := by
  let ρ := 1 / (4 * K)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hd : 2 * K * ρ < 1 := by
    dsimp [ρ]
    rw [← mul_div_assoc, div_lt_one (by positivity)]
    linarith
  obtain ⟨l, hl⟩ := hp (ρ ^ 100) (by positivity)
  exact ⟨l, inferInstance, ⟨K, ρ, hK, hρ, hd, hn.and hl⟩, he⟩

/-- Build the net hypothesis directly from one-center failure estimates and
independence on each separated block. The allowance parameter `l` is shared
by every level, center and sample. -/
theorem annulusNet_of_iIndepSet [IsFiniteMeasure μ]
    {L : Type*} {frame : L → Ω → ℕ → Z → Prop} {K : ℝ}
    (hK : 1 ≤ K) (hn : ∀ᶠ J : ℕ in atTop, ((lists J).card : ℝ) ≤ K ^ J)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ l : L, ∀ᶠ J : ℕ in atTop,
      ∀ z ∈ lists J, ∀ j ∈ Finset.Ico J (2 * J),
        μ.real {ω | ¬ frame l ω j (z j)} ≤ ε)
    (hind : ∀ l : L, ∀ᶠ J : ℕ in atTop, ∀ z ∈ lists J,
      ∀ s ⊆ Finset.Ico J (2 * J), Annuli.Separated s →
        ProbabilityTheory.iIndepSet (fun j : ↥s => {ω | ¬ frame l ω j (z j)}) μ)
    (he : ∀ᵐ ω ∂μ, ∀ᶠ J : ℕ in atTop, ∀ z ∈ lists J,
      (∑ j ∈ Finset.Ico J (2 * J), (osc ω j (z j)) ^ 2) ≤ C * J) :
    ∃ l : L, AnnulusNet μ lists (frame l) osc C := by
  refine annulusNet_of_small_failure hK hn ?_ he
  intro ε hε
  obtain ⟨l, hl⟩ := hp ε hε
  refine ⟨l, ?_⟩
  filter_upwards [hl, hind l] with J hJ hi
  intro z hz s hs hsep
  exact Annuli.failures_le_of_iIndepSet (hi z hz s hs hsep) (fun j hj => hJ z hz j (hs hj))

/-- Every list in every sufficiently late window has at least ninety
percent usable levels. There is one random onset for all choices. -/
theorem annulusSuccess_ae (A : AnnulusNet μ lists success osc C)
    (hB : 0 < B) (hBC : 25 * C ≤ B ^ 2) :
    ∀ᵐ ω ∂μ, ∀ᶠ J : ℕ in atTop, ∀ z ∈ lists J,
      90 * J ≤ 100 * (Annuli.goodLevels success osc B ω z J).card := by
  obtain ⟨hμ, ⟨K, ρ, hK, hρ, hd, h⟩, he⟩ := A
  filter_upwards [Annuli.ae_avoid_bad hK hρ hd h, he] with ω hw he'
  filter_upwards [hw, he'] with J hb heJ
  exact fun z hz => Annuli.many_good hB hBC hb hz (heJ z hz)

/-- In particular a deterministic choice of the oscillation cutoff suffices. -/
theorem exists_annulusSuccess_ae (A : AnnulusNet μ lists success osc C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ ω ∂μ, ∀ᶠ J : ℕ in atTop, ∀ z ∈ lists J,
      90 * J ≤ 100 * (Annuli.goodLevels success osc B ω z J).card := by
  have hB : 0 < 25 * |C| + 1 := by positivity
  exact ⟨_, hB, annulusSuccess_ae A hB (by nlinarith [le_abs_self C, abs_nonneg C])⟩

/-- The cone inequality before shifting levels. -/
def DenseConeWindows (b C : ℝ) (h g : ℕ → ℝ) : Prop :=
  ∀ᶠ J : ℕ in atTop,
    90 * J ≤ 100 * ((Finset.Ico J (2 * J)).filter
      (fun j => abs (h j - b * |g j|) ≤ C)).card

/-- Shifting a fixed number of levels loses at most one percent once
`J ≥ 90 * a`. The old window of length `J - a` embeds in the new one. -/
theorem DenseConeWindows.shift {b D : ℝ} {h g : ℕ → ℝ}
    (hw : DenseConeWindows b D h g) (a : ℕ) :
    ConeWindows b D (fun j => h (j - a)) (fun j => g (j - a)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hw
  filter_upwards [eventually_ge_atTop (N + a), eventually_ge_atTop (90 * a)]
    with J hJ hJa
  have ht := hN (J - a) (by omega)
  refine (show 89 * J ≤ 90 * (J - a) by omega).trans (ht.trans ?_)
  apply Nat.mul_le_mul_left
  refine Finset.card_le_card_of_injOn (fun j : ℕ => j + a) ?_ ?_
  · intro j hj
    obtain ⟨hj', hgood⟩ := Finset.mem_filter.mp hj
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj'
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
    simpa only [Nat.add_sub_cancel] using hgood
  · intro j _ k _ heq
    exact Nat.add_right_cancel heq

namespace Annuli

/-- Transfer a center estimate to the selected point. The two oscillation
bounds contribute at most `2 * B` when the aperture has modulus at most one. -/
theorem cone_of_center {h g H G b D B : ℝ}
    (hb : |b| ≤ 1) (hh : |h - H| ≤ B) (hg : |g - G| ≤ B)
    (hc : abs (H - b * |G|) ≤ D) :
    abs (h - b * |g|) ≤ D + 2 * B := by
  have he : |b * (|g| - |G|)| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans
      ((abs_abs_sub_abs_le_abs_sub g G).trans hg)
  rw [show h - b * |g| = (H - b * |G|) + (h - H) - b * (|g| - |G|) by ring]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add hc hh)) he).trans (by linarith))

omit [MeasurableSpace Ω] in
/-- Any point admitting suitable center lists inherits the
ninety-percent estimate. Lists may depend on the point and the sample. -/
theorem dense_of_levels {ω : Ω} {b D : ℝ} {h g : ℕ → ℝ}
    (hw : ∀ᶠ J : ℕ in atTop, ∀ z ∈ lists J,
      90 * J ≤ 100 * (goodLevels success osc B ω z J).card)
    (hlocal : ∀ᶠ J : ℕ in atTop, ∃ z ∈ lists J, ∀ j ∈ Finset.Ico J (2 * J),
      success ω j (z j) → |osc ω j (z j)| ≤ B → abs (h j - b * |g j|) ≤ D) :
    DenseConeWindows b D h g := by
  filter_upwards [hw, hlocal] with J hJ hl
  obtain ⟨z, hz, hp⟩ := hl
  apply (hJ z hz).trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj', hs, ho⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj', hp j hj' hs ho⟩

end Annuli

/-- An application on a dominated marked space. A local implication on
successful, bounded levels suffices. Nothing about the measurability or
independence of the list selection is needed. -/
theorem coneWindows_of_annuli {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {base : Ξ → Ω} {R : Set Ξ} {b : Ξ → ℝ} {h g : ℕ → Ξ → ℝ} {D : ℝ}
    (hbase : AEMeasurable base ν) (hdom : ν.map base ≤ μ)
    (A : AnnulusNet μ lists success osc C) (hB : 0 < B) (hBC : 25 * C ≤ B ^ 2)
    (hlocal : ∀ᵐ ξ ∂ν, ξ ∈ R → ∀ᶠ J : ℕ in atTop, ∃ z ∈ lists J,
      ∀ j ∈ Finset.Ico J (2 * J), success (base ξ) j (z j) →
        |osc (base ξ) j (z j)| ≤ B → abs (h j ξ - b ξ * |g j ξ|) ≤ D) :
    ∀ᵐ ξ ∂ν, ξ ∈ R → ∀ a : ℕ, ConeWindows (b ξ) D
      (fun j => h (j - a) ξ) (fun j => g (j - a) ξ) := by
  have hu := (annulusSuccess_ae A hB hBC).filter_mono (ae_mono hdom)
  filter_upwards [ae_of_ae_map hbase hu, hlocal] with ξ hw hl
  intro hξ
  exact (Annuli.dense_of_levels (h := fun j => h j ξ) (g := fun j => g j ξ)
    hw (hl hξ)).shift

omit [MeasurableSpace Ω] in
/-- A local estimate for each deterministic center may have its own null set.
Only countably many list entries are needed. No measurability is required of
the point, the list chosen to cover it, or the near-center relation. -/
theorem annulus_exclusion_of_fixed_centers {Ξ X : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {base : Ξ → Ω} {R : Set Ξ} {b : Ξ → ℝ} {H G : Ω → X → ℕ → ℝ}
    {near : ℕ → X → Z → Prop} {D : ℝ} (x : Ξ → X)
    (hcover : ∀ᶠ J : ℕ in atTop, ∀ ξ ∈ R, ∃ z ∈ lists J,
      ∀ j ∈ Finset.Ico J (2 * J), near j (x ξ) (z j))
    (hframe : ∀ᶠ j : ℕ in atTop, ∀ y : Z, ∀ᵐ ξ ∂ν,
      ξ ∈ R → near j (x ξ) y → success (base ξ) j y → |osc (base ξ) j y| ≤ B →
        abs (H (base ξ) (x ξ) j - b ξ * |G (base ξ) (x ξ) j|) ≤ D) :
    ∀ᵐ ξ ∂ν, ξ ∈ R → ∀ᶠ J : ℕ in atTop, ∃ z ∈ lists J,
      ∀ j ∈ Finset.Ico J (2 * J), success (base ξ) j (z j) →
        |osc (base ξ) j (z j)| ≤ B →
        abs (H (base ξ) (x ξ) j - b ξ * |G (base ξ) (x ξ) j|) ≤ D := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hframe
  have hsim : ∀ᵐ ξ ∂ν, ∀ J : ℕ, ∀ z ∈ lists J, ∀ j : ℕ, N ≤ j →
      ξ ∈ R → near j (x ξ) (z j) → success (base ξ) j (z j) →
      |osc (base ξ) j (z j)| ≤ B →
        abs (H (base ξ) (x ξ) j - b ξ * |G (base ξ) (x ξ) j|) ≤ D := by
    refine ae_all_iff.mpr fun J => ?_
    refine (ae_ball_iff (lists J).countable_toSet).mpr fun z _ => ?_
    refine ae_all_iff.mpr fun j => ?_
    by_cases hj : N ≤ j
    · exact (hN j hj (z j)).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ hn => (hj hn).elim
  filter_upwards [hsim] with ξ hs
  intro hξ
  filter_upwards [hcover, eventually_ge_atTop N] with J hc hJ
  obtain ⟨z, hz, hn⟩ := hc ξ hξ
  exact ⟨z, hz, fun j hj => hs J z hz j (hJ.trans (Finset.mem_Ico.mp hj).1) hξ (hn j hj)⟩

namespace Annuli

open scoped Topology

section Planar

/-- Dyadic observation radius. -/
def radius (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

theorem radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

theorem radius_antitone : Antitone radius :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem radius_small : ∀ᶠ j in atTop, 6 * radius j < 1 / 4 := by
  filter_upwards [eventually_ge_atTop 5] with j hj
  have h := radius_antitone hj
  have h₀ : 6 * radius 5 < 1 / 4 := by norm_num [radius]
  linarith

/-- The real and imaginary grid spacings are both `radius j / 20`. -/
def grid (N j : ℕ) : Finset ℂ :=
  let d := Strip.mesh N (20 * 2 ^ j)
  (d.product d).image (fun p => (⟨p.1, p.2⟩ : ℂ))

theorem grid_card (N j : ℕ) :
    ((grid N j).card : ℝ) ≤ ((40 * (N : ℝ) + 1) * 2 ^ j) ^ 2 := by
  let d := Strip.mesh N (20 * 2 ^ j)
  have h : (grid N j).card ≤ d.card * d.card :=
    Finset.card_image_le.trans (Finset.card_product _ _).le
  have hd : (d.card : ℝ) ≤ (40 * (N : ℝ) + 1) * 2 ^ j := by
    apply (Strip.mesh_card N (20 * 2 ^ j)).trans
    push_cast
    linarith [one_le_pow₀ (n := j) (show (1 : ℝ) ≤ 2 by norm_num)]
  rw [sq]
  exact (show ((grid N j).card : ℝ) ≤ (d.card : ℝ) * d.card by exact_mod_cast h).trans
    (mul_self_le_mul_self (Nat.cast_nonneg _) hd)

theorem grid_inside {N j : ℕ} {x : ℂ} (hx : x ∈ grid N j) :
    x ∈ Frame.Grid.square 0 N := by
  have mesh_bound {d : ℕ} (hd : 0 < d) {y : ℝ} (hy : y ∈ Strip.mesh N d) :
      |y| ≤ N := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hi' : i ≤ 2 * N * d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have ht : (i : ℝ) / d ≤ 2 * N :=
      (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hi')
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ (i : ℝ) / d by positivity]
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  rw [Frame.Grid.mem_square, Complex.zero_re, Complex.zero_im, sub_zero, sub_zero]
  exact ⟨mesh_bound (by positivity) ha, mesh_bound (by positivity) hb⟩

theorem grid_cover {N : ℕ} (j : ℕ) {x : ℂ} (hx : x ∈ Frame.Grid.square 0 N) :
    ∃ y ∈ grid N j, dist x y ≤ radius j / 10 := by
  rw [Frame.Grid.mem_square, Complex.zero_re, Complex.zero_im, sub_zero, sub_zero] at hx
  have hd : 0 < 20 * 2 ^ j := by positivity
  obtain ⟨a, ha, har⟩ := Strip.exists_mesh N (20 * 2 ^ j) hd hx.1
  obtain ⟨b, hb, hbi⟩ := Strip.exists_mesh N (20 * 2 ^ j) hd hx.2
  refine ⟨⟨a, b⟩, Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, ?_⟩
  rw [Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add har hbi).trans ?_)
  unfold radius
  push_cast
  rw [div_pow, one_pow]
  field_simp
  norm_num

/-- Round a fine net point to a deterministic center at every coarser scale. -/
def snap (N j : ℕ) (x : ℂ) : ℂ :=
  if h : x ∈ Frame.Grid.square 0 N then (grid_cover j h).choose else 0

theorem snap_spec {N : ℕ} (j : ℕ) {x : ℂ} (hx : x ∈ Frame.Grid.square 0 N) :
    snap N j x ∈ grid N j ∧ dist x (snap N j x) ≤ radius j / 10 := by
  rw [snap, dite_eq_left hx]
  exact (grid_cover j hx).choose_spec

/-- One deterministic rounded list per fine grid point suffices. Discard
lists that cannot come from a common point in the interior region. -/
def planarLists (N : ℕ) (R : Set ℂ) (J : ℕ) : Finset (ℕ → ℂ) :=
  ((grid N (2 * J)).image fun y j => snap N j y).filter fun z =>
    ∃ x ∈ R, ∀ j ∈ Finset.Ico J (2 * J),
      z j ∈ grid N j ∧ x ∈ Metric.ball (z j) (radius j / 4)

/-- Exponential rate for the number of planar lists. -/
def rate (N : ℕ) : ℝ := ((40 * (N : ℝ) + 1) * 4) ^ 2

theorem rate_ge_one (N : ℕ) : 1 ≤ rate N := by
  unfold rate
  apply one_le_pow₀
  linarith [Nat.cast_nonneg N (α := ℝ)]

theorem planarLists_card (N : ℕ) (R : Set ℂ) {J : ℕ} (hJ : 0 < J) :
    ((planarLists N R J).card : ℝ) ≤ rate N ^ J := by
  have h : (planarLists N R J).card ≤ (grid N (2 * J)).card :=
    (Finset.card_filter_le _ _).trans Finset.card_image_le
  apply (show ((planarLists N R J).card : ℝ) ≤ (grid N (2 * J)).card
    by exact_mod_cast h).trans
  apply (grid_card N (2 * J)).trans
  have ht : (40 * (N : ℝ) + 1) ≤ (40 * (N : ℝ) + 1) ^ J :=
    le_self_pow₀ (by linarith [Nat.cast_nonneg N (α := ℝ)]) hJ.ne'
  calc
    _ ≤ ((40 * (N : ℝ) + 1) ^ J * 2 ^ (2 * J)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ht (by positivity)) _
    _ = rate N ^ J := by
      rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, ← mul_pow, ← pow_mul, mul_comm J 2,
        pow_mul]
      rfl

/-- Strict containment in the inner ball, including points on the boundary
of the square. Rounding twice costs at most one fifth of a radius. -/
theorem planarLists_cover {N : ℕ} {R : Set ℂ} (hR : R ⊆ Frame.Grid.square 0 N)
    (J : ℕ) {x : ℂ} (hx : x ∈ R) :
    ∃ z ∈ planarLists N R J, ∀ j ∈ Finset.Ico J (2 * J),
      z j ∈ grid N j ∧ x ∈ Metric.ball (z j) (radius j / 4) := by
  obtain ⟨y, hy, hxy⟩ := grid_cover (2 * J) (hR hx)
  let z (j : ℕ) := snap N j y
  have hz : ∀ j ∈ Finset.Ico J (2 * J),
      z j ∈ grid N j ∧ x ∈ Metric.ball (z j) (radius j / 4) := by
    intro j hj
    obtain ⟨hmem, hdist⟩ := snap_spec j (grid_inside hy)
    refine ⟨hmem, Metric.mem_ball.mpr ((dist_triangle x y (z j)).trans_lt ?_)⟩
    change dist y (z j) ≤ radius j / 10 at hdist
    linarith [radius_antitone (Finset.mem_Ico.mp hj).2.le, radius_pos j]
  exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y, hy, rfl⟩, x, hx, hz⟩, hz⟩

/-- A local field lives on this open annulus. -/
def annulus (j : ℕ) (y : ℂ) : Set ℂ :=
  {w | radius j < dist w y ∧ dist w y < 4 * radius j}

theorem annulus_disjoint {i j : ℕ} {x y z : ℂ} (hij : i + 4 ≤ j)
    (hy : x ∈ Metric.ball y (radius i / 4)) (hz : x ∈ Metric.ball z (radius j / 4)) :
    Disjoint (annulus i y) (annulus j z) := by
  have hrad : radius j ≤ radius i * (1 / 2 : ℝ) ^ 4 := by
    rw [radius, radius, ← pow_add]
    exact radius_antitone hij
  refine Set.disjoint_left.mpr fun w hwi hwj => ?_
  have h₁ := dist_triangle w z y
  have h₂ := dist_triangle z x y
  rw [dist_comm z x] at h₂
  linarith [hwi.1, hwj.2, Metric.mem_ball.mp hy, Metric.mem_ball.mp hz, radius_pos i]

theorem planarLists_disjoint {N J : ℕ} {R : Set ℂ} {z : ℕ → ℂ} {s : Finset ℕ}
    (hz : z ∈ planarLists N R J) (hs : s ⊆ Finset.Ico J (2 * J)) (hsep : Separated s) :
    Pairwise fun i j : ↥s => Disjoint (annulus i (z i)) (annulus j (z j)) := by
  obtain ⟨x, _, hx⟩ := (Finset.mem_filter.mp hz).2
  intro i j hij
  have hi := (hx i (hs i.property)).2
  have hj := (hx j (hs j.property)).2
  rcases lt_or_gt_of_ne (show (i : ℕ) ≠ (j : ℕ) from fun e => hij (Subtype.ext e)) with h | h
  · exact annulus_disjoint (hsep i i.property j j.property h) hi hj
  · exact (annulus_disjoint (hsep j j.property i i.property h) hj hi).symm

/-- The larger shell needed for all four local oscillation functionals. -/
def shell (j : ℕ) (y : ℂ) : Set ℂ :=
  {w | radius j / 2 < dist w y ∧ dist w y < 5 * radius j}

theorem shell_measurable (j : ℕ) (y : ℂ) : MeasurableSet (shell j y) := by
  have hm : Measurable (fun w : ℂ => dist w y) := (continuous_id.dist continuous_const).measurable
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)

/-- The enlarged shells are disjoint after a gap of five dyadic scales. -/
theorem shell_disjoint {i j : ℕ} {x y z : ℂ} (hij : i + 5 ≤ j)
    (hy : x ∈ Metric.ball y (radius i / 4)) (hz : x ∈ Metric.ball z (radius j / 4)) :
    Disjoint (shell i y) (shell j z) := by
  have hr : radius j ≤ radius i * (1 / 2 : ℝ) ^ 5 := by
    rw [radius, radius, ← pow_add]
    exact radius_antitone hij
  refine Set.disjoint_left.mpr fun w hwi hwj => ?_
  have h₁ := dist_triangle w z y
  have h₂ := dist_triangle z x y
  rw [dist_comm z x] at h₂
  linarith [hwi.1, hwj.2, Metric.mem_ball.mp hy, Metric.mem_ball.mp hz, radius_pos i]

theorem shell_overlap {N J : ℕ} {R : Set ℂ} {z : ℕ → ℂ}
    (hz : z ∈ planarLists N R J) (w : ℂ) :
    ((Finset.Ico J (2 * J)).filter (fun j => w ∈ shell j (z j))).card ≤ 5 := by
  obtain ⟨x, _, hx⟩ := (Finset.mem_filter.mp hz).2
  apply le_trans _ (Finset.card_range 5).le
  refine Finset.card_le_card_of_injOn (fun j : ℕ => j % 5)
    (fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) ?_
  intro i hi j hj hij
  obtain ⟨hi', hwi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj', hwj⟩ := Finset.mem_filter.mp hj
  have hxi := (hx i hi').2
  have hxj := (hx j hj').2
  change i % 5 = j % 5 at hij
  rcases lt_trichotomy i j with h | h | h
  · exact (Set.disjoint_left.mp (shell_disjoint (by omega) hxi hxj) hwi hwj).elim
  · exact h
  · exact (Set.disjoint_left.mp (shell_disjoint (by omega) hxj hxi) hwj hwi).elim

/-- A local square bound by energy on a shell adds up with a factor of five.
The finite measure may, for example, be the gradient energy of one fixed
Cameron–Martin function. -/
theorem shell_energy {N J : ℕ} {R : Set ℂ} {z : ℕ → ℂ} (hz : z ∈ planarLists N R J)
    (η : Measure ℂ) [IsFiniteMeasure η] {v : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ j ∈ Finset.Ico J (2 * J), (v j) ^ 2 ≤ D * η.real (shell j (z j))) :
    (∑ j ∈ Finset.Ico J (2 * J), (v j) ^ 2) ≤ D * (5 * η.real Set.univ) := by
  let I := Finset.Ico J (2 * J)
  let f (j : ℕ) := (shell j (z j)).indicator (fun _ => (1 : ℝ))
  have hi (j : ℕ) (_ : j ∈ I) : Integrable (f j) η :=
    (integrable_const _).indicator (shell_measurable j (z j))
  have he (j : ℕ) : (∫ w, f j w ∂η) = η.real (shell j (z j)) := by
    unfold f
    rw [integral_indicator (shell_measurable _ _), setIntegral_const, smul_eq_mul, mul_one]
  have hp (w : ℂ) : (∑ j ∈ I, f j w) ≤ 5 := by
    simp only [f, Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast shell_overlap hz w
  refine (Finset.sum_le_sum hv).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hD
  calc
    _ = ∫ w, ∑ j ∈ I, f j w ∂η := by
      rw [integral_finsetSum I hi]
      exact Finset.sum_congr rfl fun j _ => (he j).symm
    _ ≤ ∫ _w, (5 : ℝ) ∂η := integral_mono (integrable_finsetSum I hi) (integrable_const _) hp
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- Only grid centers whose open inner ball meets the interior region
need to support the field estimates. -/
def relevant (N : ℕ) (R : Set ℂ) (j : ℕ) (y : ℂ) : Prop :=
  y ∈ grid N j ∧ ∃ x ∈ R, x ∈ Metric.ball y (radius j / 4)

theorem planarLists_relevant {N J j : ℕ} {R : Set ℂ} {z : ℕ → ℂ}
    (hz : z ∈ planarLists N R J) (hj : j ∈ Finset.Ico J (2 * J)) :
    relevant N R j (z j) := by
  obtain ⟨x, hx, hc⟩ := (Finset.mem_filter.mp hz).2
  exact ⟨(hc j hj).1, x, hx, (hc j hj).2⟩

/-- The planar net requires only one-center failure probabilities,
independence of events on disjoint annuli, and the oscillation budget. -/
theorem planarNet_of_independent [IsFiniteMeasure μ] {N : ℕ} {R : Set ℂ}
    {L : Type*} {frame : L → Ω → ℕ → ℂ → Prop} {u : Ω → ℕ → ℂ → ℝ}
    (hp : ∀ ε : ℝ, 0 < ε → ∃ l : L, ∀ᶠ j : ℕ in atTop,
      ∀ y : ℂ, relevant N R j y → μ.real {ω | ¬ frame l ω j y} ≤ ε)
    (hind : ∀ l : L, ∀ᶠ J : ℕ in atTop, ∀ z ∈ planarLists N R J,
      ∀ s ⊆ Finset.Ico J (2 * J),
        (Pairwise fun i j : ↥s => Disjoint (annulus i (z i)) (annulus j (z j))) →
        ProbabilityTheory.iIndepSet (fun j : ↥s => {ω | ¬ frame l ω j (z j)}) μ)
    (he : ∀ᵐ ω ∂μ, ∀ᶠ J : ℕ in atTop, ∀ z ∈ planarLists N R J,
      (∑ j ∈ Finset.Ico J (2 * J), (u ω j (z j)) ^ 2) ≤ C * J) :
    ∃ l : L, AnnulusNet μ (planarLists N R) (frame l) u C := by
  refine annulusNet_of_iIndepSet (rate_ge_one N) ?_ ?_ ?_ he
  · filter_upwards [eventually_ge_atTop 1] with J hJ
    exact planarLists_card N R hJ
  · intro ε hε
    obtain ⟨l, hl⟩ := hp ε hε
    obtain ⟨n, hn⟩ := eventually_atTop.mp hl
    refine ⟨l, ?_⟩
    filter_upwards [eventually_ge_atTop n] with J hJ
    exact fun z hz j hj => hn j (hJ.trans (Finset.mem_Ico.mp hj).1)
      (z j) (planarLists_relevant hz hj)
  · intro l
    filter_upwards [hind l] with J hJ
    exact fun z hz s hs hsep => hJ z hz s hs (planarLists_disjoint hz hs hsep)

end Planar

section MarkedLimit

variable {E M : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [PolishSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {π : Measure E} [IsFiniteMeasure π] {ν : FiniteMeasure (E × M)}
  {A : ℕ → Set E} {m : ℕ → E → M} {φ : ℕ → ℕ}

/-- Geometry and eventual field estimates at a fixed center. These are
precisely the inputs for the two deterministic frame exclusions. -/
def FramePair (z : ℂ) (r H G b B L e : ℝ) (h g : ℕ → ℂ → ℝ) : Prop :=
  ∃ (P N : Set ℂ) (u v : ℕ → ℂ → ℝ),
    P ⊆ Frame.Grid.square 0 4 ∧ IsPreconnected P ∧
    Frame.Separates P (Metric.ball z (r / 4)) (Metric.closedBall z (3 * r))ᶜ ∧
    Frame.Separates N (Metric.ball z (r / 4)) (Metric.closedBall z (3 * r))ᶜ ∧
    (∀ᶠ n in atTop, Frame.Control P N (h n) (g n) (u n) (v n) H G B L) ∧
    (∀ᶠ n in atTop, (Frame.Grid.grid (Frame.Grid.resolution n)).Oscillation
      (P ∪ N) (apertureScore (h n) (g n) b) e)

/-- A common subsequence of graph laws with their actual finite-grid marks.
The score and location conditions are needed only on the selected event. -/
structure GraphSelection (π : Measure E) [IsFiniteMeasure π]
    (ν : FiniteMeasure (E × M)) (A : ℕ → Set E) (m : ℕ → E → M)
    (φ : ℕ → ℕ) (Y : M → ℂ) (b : E → ℝ) (h g : E → ℕ → ℂ → ℝ)
    (K : ℝ) : Prop where
  events : ∀ n, MeasurableSet (A n)
  marks : ∀ n, Measurable (m n)
  mono : StrictMono φ
  limit : Tendsto (fun n => MarkedLaw.graph π (A (φ n)) (m (φ n))) atTop (𝓝 ν)
  position : Continuous Y
  measurable : Measurable b
  aperture : ∀ᵐ x ∂π, b x ∈ Set.Icc (0 : ℝ) 1
  injective : ∀ᵐ x ∂π, ∀ᶠ n in atTop, Function.Injective
    (apertureScore (h x n) (g x n) (b x) ∘ (Frame.Grid.grid (Frame.Grid.resolution n)).center)
  selected : ∀ᵐ x ∂π, ∀ᶠ n in atTop, x ∈ A n →
    |Frame.Grid.level n (apertureScore (h x n) (g x n) (b x))| ≤ K ∧
    Y (m n x) = Frame.Grid.location n (apertureScore (h x n) (g x n) (b x))

/-- Local input on a deterministic center. The oscillation bound compares
both center values with all nearby values simultaneously. The two frames
can be chosen separately for each successful base sample. -/
structure CenterControl (π : Measure E) (b : E → ℝ) (h g : E → ℕ → ℂ → ℝ)
    (H G : E → ℂ → ℕ → ℝ) (success : E → ℕ → ℂ → Prop) (u : E → ℕ → ℂ → ℝ)
    (B L e : ℝ) (j : ℕ) (y : ℂ) : Prop where
  success_meas : MeasurableSet {x | success x j y}
  osc_meas : Measurable (fun x => u x j y)
  first_meas : Measurable (fun x => H x y j)
  second_meas : Measurable (fun x => G x y j)
  frames : ∀ᵐ x ∂π, success x j y → |u x j y| ≤ B →
    FramePair y (radius j) (H x y j) (G x y j) (b x) B L e (h x) (g x)
  nearby : ∀ᵐ x ∂π, |u x j y| ≤ B → ∀ t ∈ Metric.ball y (radius j / 4),
    |H x t j - H x y j| ≤ B ∧ |G x t j - G x y j| ≤ B

namespace GraphSelection

variable {Y : M → ℂ} {b : E → ℝ} {h g : E → ℕ → ℂ → ℝ} {K L e : ℝ}
  (S : GraphSelection π ν A m φ Y b h g K)

include S

omit [CompactSpace M] in
/-- The same domination transports the simultaneous annulus estimates
and the bound on the aperture. -/
theorem dominated : (ν : Measure (E × M)).map Prod.fst ≤ π :=
  MarkedLaw.dominated_limit (fun n => MarkedLaw.graph_dominated (S.marks (φ n))) S.limit

omit [CompactSpace M] in
theorem ae_aperture : ∀ᵐ p ∂(ν : Measure (E × M)), |b p.1| ≤ 1 := by
  have ha := S.aperture.filter_mono (ae_mono S.dominated)
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ha] with p hp
  exact (abs_of_nonneg hp.1).le.trans hp.2

/-- Exclusion at the fixed center passes through the weak limit. The
threshold event is a measurable event in the base, so the limit tests it
without any continuity assumption on the two center values. -/
theorem ae_center_bound {z : ℂ} {r : ℝ} {H G u : E → ℝ} {good : E → Prop}
    (hr : 0 < r) (hd : 6 * r < 1 / 4)
    (hs : MeasurableSet {x | good x}) (hu : Measurable u)
    (hH : Measurable H) (hG : Measurable G)
    (hp : ∀ᵐ x ∂π, good x → |u x| ≤ B →
      FramePair z r (H x) (G x) (b x) B L e (h x) (g x)) :
    ∀ᵐ p ∂(ν : Measure (E × M)), Y p.2 ∈ Metric.ball z (r / 4) →
      good p.1 → |u p.1| ≤ B →
        abs (H p.1 - b p.1 * |G p.1|) ≤ K + L + 2 * B + e := by
  let T : Set E := {x | good x ∧ |u x| ≤ B ∧ K + L + 2 * B + e < abs (H x - b x * |G x|)}
  have hT : MeasurableSet T := hs.inter ((measurableSet_le hu.norm measurable_const).inter
    (measurableSet_lt measurable_const (hH.sub (S.measurable.mul hG.norm)).norm))
  have hex : ∀ᵐ x ∂π, x ∈ T → ∀ᶠ n in atTop, x ∈ A n → Y (m n x) ∉ Metric.ball z (r / 4) := by
    filter_upwards [S.aperture, S.injective, S.selected, hp] with x hb hf hsel hpair
    rintro ⟨hgood, hosc, hbad⟩
    obtain ⟨P, N, u', v', hwin, hconn, hpos, hneg, hctl, ho⟩ := hpair hgood hosc
    have hx := Frame.Grid.eventually_excluded (K := K) hr hd hwin hconn hpos hneg hb hctl ho hf
    filter_upwards [hx, hsel] with n hn hm'
    intro ha
    rw [(hm' ha).2]
    exact hn (hm' ha).1 hbad
  have hu : IsOpen (Y ⁻¹' Metric.ball z (r / 4)) := Metric.isOpen_ball.preimage S.position
  filter_upwards [MarkedLaw.ae_eventual_exclusion S.events S.marks S.mono S.limit hT hu hex]
    with p hp'
  exact fun hnear hgood hosc => le_of_not_gt fun hbad => hp' ⟨hgood, hosc, hbad⟩ hnear

variable {N : ℕ} {R : Set ℂ} {H G : E → ℂ → ℕ → ℝ}
  {success : E → ℕ → ℂ → Prop} {u : E → ℕ → ℂ → ℝ}

/-- The center threshold plus the two location errors give the stated
deterministic constant, with `e = 3` for the paper's margin. -/
theorem ae_one_center {j : ℕ} {y : ℂ} (hd : 6 * radius j < 1 / 4)
    (hc : CenterControl π b h g H G success u B L e j y) :
    ∀ᵐ p ∂(ν : Measure (E × M)), Y p.2 ∈ Metric.ball y (radius j / 4) →
      success p.1 j y → |u p.1 j y| ≤ B →
      abs (H p.1 (Y p.2) j - b p.1 * |G p.1 (Y p.2) j|) ≤ K + L + 4 * B + e := by
  have ht := S.ae_center_bound (z := y) (H := fun x => H x y j) (G := fun x => G x y j)
    (u := fun x => u x j y) (good := fun x => success x j y)
    (radius_pos j) hd hc.success_meas hc.osc_meas hc.first_meas hc.second_meas hc.frames
  have hu := ae_of_ae_map measurable_fst.aemeasurable
    (hc.nearby.filter_mono (ae_mono S.dominated))
  filter_upwards [ht, hu, S.ae_aperture] with p hp hnear hb
  intro hy hs ho
  obtain ⟨hh, hg⟩ := hnear ho (Y p.2) hy
  exact (cone_of_center hb hh hg (hp hy hs ho)).trans (by linarith)

/-- The unshifted local implication used by `coneWindows_of_annuli`.
It is enough to supply the frame and oscillation data one center at a time. -/
theorem local_exclusion (hR : R ⊆ Frame.Grid.square 0 N)
    (hc : ∀ᶠ j : ℕ in atTop, ∀ y : ℂ, relevant N R j y →
      CenterControl π b h g H G success u B L e j y) :
    ∀ᵐ p ∂(ν : Measure (E × M)), Y p.2 ∈ R → ∀ᶠ J : ℕ in atTop,
      ∃ z ∈ planarLists N R J, ∀ j ∈ Finset.Ico J (2 * J),
        success p.1 j (z j) → |u p.1 j (z j)| ≤ B →
        abs (H p.1 (Y p.2) j - b p.1 * |G p.1 (Y p.2) j|) ≤ K + L + 4 * B + e := by
  refine annulus_exclusion_of_fixed_centers (base := Prod.fst)
    (b := fun p => b p.1) (H := H) (G := G) (R := {p | Y p.2 ∈ R})
    (success := success) (osc := u) (near := fun j x y =>
      y ∈ grid N j ∧ x ∈ Metric.ball y (radius j / 4))
    (fun p => Y p.2) (Eventually.of_forall fun J _ hp => planarLists_cover hR J hp) ?_
  filter_upwards [hc, radius_small] with j hj hd
  intro y
  by_cases hy : relevant N R j y
  · exact (S.ae_one_center hd (hj y hy)).mono fun _ h _ hn => h hn.2
  · exact Eventually.of_forall fun p hp hn => (hy ⟨hn.1, Y p.2, hp, hn.2⟩).elim

/-- Adding auxiliary labels does not affect the local implication when
the projection to the original marks has dominated law. -/
theorem local_exclusion_map {Ξ : Type*} [MeasurableSpace Ξ] {η : Measure Ξ} {p : Ξ → E × M}
    (hp : AEMeasurable p η) (hpν : η.map p ≤ (ν : Measure (E × M)))
    (hR : R ⊆ Frame.Grid.square 0 N)
    (hc : ∀ᶠ j : ℕ in atTop, ∀ y : ℂ, relevant N R j y →
      CenterControl π b h g H G success u B L e j y) :
    ∀ᵐ ξ ∂η, Y (p ξ).2 ∈ R → ∀ᶠ J : ℕ in atTop,
      ∃ z ∈ planarLists N R J, ∀ j ∈ Finset.Ico J (2 * J),
        success (p ξ).1 j (z j) → |u (p ξ).1 j (z j)| ≤ B →
        abs (H (p ξ).1 (Y (p ξ).2) j - b (p ξ).1 * |G (p ξ).1 (Y (p ξ).2) j|) ≤
          K + L + 4 * B + e :=
  ae_of_ae_map hp ((S.local_exclusion hR hc).filter_mono (ae_mono hpν))

/-- Combined cone conclusion for the selected graph limit, simultaneously
for every fixed shift. -/
theorem coneWindows (hR : R ⊆ Frame.Grid.square 0 N)
    (net : AnnulusNet π (planarLists N R) success u C) (hB : 0 < B) (hBC : 25 * C ≤ B ^ 2)
    (hc : ∀ᶠ j : ℕ in atTop, ∀ y : ℂ, relevant N R j y →
      CenterControl π b h g H G success u B L e j y) :
    ∀ᵐ p ∂(ν : Measure (E × M)), Y p.2 ∈ R → ∀ a : ℕ,
      ConeWindows (b p.1) (K + L + 4 * B + e)
        (fun j => H p.1 (Y p.2) (j - a)) (fun j => G p.1 (Y p.2) (j - a)) :=
  coneWindows_of_annuli (R := {p | Y p.2 ∈ R}) (b := fun p => b p.1)
    (h := fun j p => H p.1 (Y p.2) j) (g := fun j p => G p.1 (Y p.2) j)
    measurable_fst.aemeasurable S.dominated net hB hBC (S.local_exclusion hR hc)

end GraphSelection

end MarkedLimit
end Annuli

end Peres
end

/-! ## Oscillation energy from Gaussian increments on shells -/

noncomputable section
open MeasureTheory Filter ProbabilityTheory
open scoped Classical ENNReal Topology

namespace Peres.Annuli.Chains

section Weights

variable {ι : Type*} [Fintype ι]

/-- A discrete family of nonnegative weights for testing the norm of a
vector of oscillations, with a quadratic budget of four per coordinate. -/
def weights (ι : Type*) [Fintype ι] : Finset (ι → ℕ) :=
  (Fintype.piFinset (fun _ : ι => Finset.range (4 * Fintype.card ι + 1))).filter
    (fun w => ∑ i, w i ^ 2 ≤ 4 * Fintype.card ι)

theorem weight_sum (w : ι → ℕ) :
    ∑ i, w i ≤ ∑ i, w i ^ 2 :=
  Finset.sum_le_sum fun i _ => by nlinarith [Nat.zero_le (w i)]

theorem mem_weights {w : ι → ℕ} :
    w ∈ weights ι ↔ ∑ i, w i ^ 2 ≤ 4 * Fintype.card ι := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
  exact (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    ((weight_sum w).trans h)

/-- A geometric mass per coordinate counts the weight vectors without a
dimension-dependent mesh. -/
theorem weights_card (ι : Type*) [Fintype ι] :
    ((weights ι).card : ℝ) ≤ 32 ^ Fintype.card ι := by
  let n := Fintype.card ι
  let t := Finset.range (4 * n + 1)
  have ht : (∑ k ∈ t, (1 / 2 : ℝ) ^ k) ≤ 2 := by
    have hs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    exact (hs.sum_le_tsum t (fun _ _ => by positivity)).trans
      (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
  have hh : ∀ w ∈ weights ι, (1 / 2 : ℝ) ^ (4 * n) ≤ ∏ i, (1 / 2 : ℝ) ^ w i := by
    intro w hw
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ((weight_sum w).trans
      (mem_weights.mp hw))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1 / 2 : ℝ) ^ (4 * n))
  calc
    _ = ∑ _w ∈ weights ι, (1 / 2 : ℝ) ^ (4 * n) := by simp
    _ ≤ ∑ w ∈ weights ι, ∏ i, (1 / 2 : ℝ) ^ w i := Finset.sum_le_sum hh
    _ ≤ ∑ w ∈ Fintype.piFinset (fun _ : ι => t), ∏ i, (1 / 2 : ℝ) ^ w i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = ∏ _i : ι, ∑ k ∈ t, (1 / 2 : ℝ) ^ k :=
      (Finset.prod_univ_sum (fun _ : ι => t) (fun _ k => (1 / 2 : ℝ) ^ k)).symm
    _ ≤ 2 ^ n := by
      rw [Finset.prod_const, Finset.card_univ]
      exact pow_le_pow_left₀ (by positivity) ht _
    _ = _ := by
      change (2 : ℝ) ^ n = 32 ^ n * (1 / 2) ^ (4 * n)
      rw [pow_mul, ← mul_pow, show (32 : ℝ) * (1 / 2) ^ 4 = 2 by norm_num]

/-- Rounding the normalized coordinates upward loses only a factor four in
the squared weight budget. A bound for all weighted tests gives a square
bound with exactly the original constant. -/
theorem energy_of_weighted {a : ι → ℝ} {D : ℝ}
    (h : ∀ w ∈ weights ι, ∑ i, (w i : ℝ) * |a i| ≤ D * Fintype.card ι) :
    ∑ i, (a i) ^ 2 ≤ D ^ 2 * Fintype.card ι := by
  by_cases hn : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    simp
  let n : ℝ := Fintype.card ι
  have hn' : 0 < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let s := ∑ i, (a i) ^ 2
  by_cases hs : s ≤ 0
  · exact hs.trans (mul_nonneg (sq_nonneg _) hn'.le)
  have hs' : 0 < s := lt_of_not_ge hs
  let t := Real.sqrt (s / n)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ^ 2 * n = s := (congrArg (· * n) (Real.sq_sqrt
    (div_nonneg hs'.le hn'.le))).trans (div_mul_cancel₀ _ hn'.ne')
  let w (i : ι) := ⌈|a i| / t⌉₊
  have hw₁ (i : ι) : |a i| ≤ (w i : ℝ) * t := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hw₂ (i : ι) : (w i : ℝ) * t ≤ |a i| + t := by
    have hk := Nat.ceil_lt_add_one (div_nonneg (abs_nonneg (a i)) ht.le)
    have hk' := mul_le_mul_of_nonneg_right hk.le ht.le
    rwa [add_mul, div_mul_cancel₀ _ ht.ne', one_mul] at hk'
  have hsq : (∑ i, (w i : ℝ) ^ 2) * t ^ 2 ≤ 4 * n * t ^ 2 := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ i, (2 * (a i) ^ 2 + 2 * t ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hk := pow_le_pow_left₀ (by positivity) (hw₂ i) 2
        rw [mul_pow] at hk
        nlinarith [sq_nonneg (|a i| - t), sq_abs (a i)]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        change 2 * s + n * (2 * t ^ 2) = _
        nlinarith
  have hmem : w ∈ weights ι := by
    have ht₀ := le_of_mul_le_mul_right hsq (by positivity : 0 < t ^ 2)
    apply mem_weights.mpr
    dsimp [n] at ht₀
    exact_mod_cast ht₀
  have huv : s ≤ D * n * t := by
    calc
      _ ≤ (∑ i, (w i : ℝ) * |a i|) * t := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs]
        nlinarith [mul_le_mul_of_nonneg_left (hw₁ i) (abs_nonneg (a i))]
      _ ≤ _ := mul_le_mul_of_nonneg_right (h w hmem) ht.le
  have hd : t ≤ D := by
    apply le_of_mul_le_mul_right _ (mul_pos hn' ht)
    nlinarith
  exact ht'.symm.le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hd _) hn'.le)

end Weights

abbrev Level (J : ℕ) := ↥(Finset.Ico J (2 * J))

@[simp] theorem level_card (J : ℕ) : Fintype.card (Level J) = J := by
  unfold Level
  rw [Fintype.card_coe, Nat.card_Ico]
  omega

variable {Ω Z ι : Type*} {J d : ℕ} {z : ℕ → Z} {ω : Ω}
  {options : ℕ → ℕ → Z → Finset ι}
  {Y : ℕ → ℕ → Z → ι → Ω → ℝ} {u : Ω → ℕ → Z → ℝ}
  {K Q A V q : ℝ}

/-- One link at each level. Both signs can be included in the options,
and the variables attached to them may be dependent. -/
def choices (options : ℕ → ℕ → Z → Finset ι) (J d : ℕ) (z : ℕ → Z) :
    Finset (Level J → ι) :=
  Fintype.piFinset (fun j : Level J => options d j (z j))

theorem choices_card (hc : ∀ j : Level J, ((options d j (z j)).card : ℝ) ≤ Q ^ (d + 1)) :
    ((choices options J d z).card : ℝ) ≤ Q ^ ((d + 1) * J) := by
  rw [choices, Fintype.card_piFinset, Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hc j)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, level_card, pow_mul]

/-- The tested variable is a finite linear combination of links. -/
def projection (Y : ℕ → ℕ → Z → ι → Ω → ℝ) (d : ℕ) (z : ℕ → Z)
    (w : Level J → ℕ) (p : Level J → ι) (ω : Ω) : ℝ :=
  ∑ j : Level J, (w j : ℝ) * Y d j (z j) (p j) ω

/-- A finite initial segment of chains approximates the oscillations to within one.
Its length can depend on the entire sample and list. -/
def Covered (options : ℕ → ℕ → Z → Finset ι)
    (Y : ℕ → ℕ → Z → ι → Ω → ℝ) (u : Ω → ℕ → Z → ℝ)
    (ω : Ω) (J : ℕ) (z : ℕ → Z) : Prop :=
  ∃ (n : ℕ) (p : ℕ → Level J → ι),
    (∀ d < n, p d ∈ choices options J d z) ∧
    ∀ j : Level J, |u ω j (z j)| ≤ 1 + ∑ d ∈ Finset.range n, Y d j (z j) (p d j) ω

/-- A continuous family on a parameter space can be discretized by
successive nets. Only one signed value within half a unit of the maximum
is needed at each level. The same horizon works for the finite window. -/
theorem Covered.of_nets {T : Type*} [TopologicalSpace T]
    (F : Level J → T → ℝ) (snap : ℕ → Level J → T → T)
    (hF : ∀ j, Continuous (F j))
    (hs : ∀ j t, Tendsto (fun d => snap d j t) atTop (𝓝 t))
    (hclose : ∀ j : Level J, ∃ t : T, |u ω j (z j)| ≤ F j t + 1 / 2)
    (hzero : ∀ (j : Level J) (t : T), ∃ i ∈ options 0 j (z j),
      Y 0 j (z j) i ω = F j (snap 0 j t))
    (hstep : ∀ d (j : Level J) (t : T), ∃ i ∈ options (d + 1) j (z j),
      Y (d + 1) j (z j) i ω = F j (snap (d + 1) j t) - F j (snap d j t)) :
    Covered options Y u ω J z := by
  choose t ht using hclose
  choose i hi hi' using (fun j : Level J => hzero j (t j))
  choose l hl hl' using (fun d (j : Level J) => hstep d j (t j))
  let p : ℕ → Level J → ι
    | 0 => i
    | d + 1 => l d
  have hm (d : ℕ) : p d ∈ choices options J d z := by
    apply Fintype.mem_piFinset.mpr
    cases d
    · exact hi
    · exact hl _
  have htel (n : ℕ) (j : Level J) :
      (∑ d ∈ Finset.range (n + 1), Y d j (z j) (p d j) ω) = F j (snap n j (t j)) := by
    induction n with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      exact hi' j
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      change F j (snap n j (t j)) + Y (n + 1) j (z j) (l n j) ω = _
      rw [hl' n j, add_sub_cancel]
  have hs' : ∀ j : Level J, ∀ᶠ n in atTop, F j (t j) - 1/2 < F j (snap n j (t j)) := by
    intro j
    exact (((hF j).tendsto (t j)).comp (hs j (t j))).eventually_const_lt (by linarith)
  obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr hs').exists
  refine ⟨n + 1, p, fun d _ => hm d, fun j => ?_⟩
  rw [htel]
  linarith [ht j, hn j]

/-- The bound increases linearly with depth before the geometric decay. -/
def cost (A V q : ℝ) (d : ℕ) : ℝ := (A * ((d : ℝ) + 1) + V / 2) * q ^ d

theorem cost_summable (A V : ℝ) (hq : 0 < q) (hq' : q < 1) : Summable (cost A V q) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖q‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hq])
  have h' := summable_geometric_of_lt_one hq.le hq'
  refine ((h.mul_left A).add (h'.mul_left (A + V / 2))).congr fun d => ?_
  unfold cost
  ring

theorem energy_of_covered (hA : 1 ≤ A) (hV : 0 ≤ V) (hq : 0 < q) (hq' : q < 1)
    (hc : Covered options Y u ω J z)
    (hp : ∀ d : ℕ, ∀ w ∈ weights (Level J), ∀ p ∈ choices options J d z,
      |projection Y d z w p ω| ≤ cost A V q d * J) :
    (∑ j ∈ Finset.Ico J (2 * J), (u ω j (z j)) ^ 2) ≤
      (4 + ∑' d, cost A V q d) ^ 2 * J := by
  obtain ⟨n, p, hm, hu⟩ := hc
  rw [← Finset.sum_attach, Finset.attach_eq_univ]
  refine (energy_of_weighted (D := 4 + ∑' d, cost A V q d)
    (a := fun j : Level J => u ω j (z j)) ?_).trans ?_
  · intro w hw
    have hsum : (∑ j, (w j : ℝ)) ≤ 4 * J := by
      have h := (weight_sum w).trans (mem_weights.mp hw)
      rw [level_card] at h
      exact_mod_cast h
    have hcost : ∑ d ∈ Finset.range n, cost A V q d ≤ ∑' d, cost A V q d :=
      (cost_summable A V hq hq').sum_le_tsum _ (fun _ _ => by unfold cost; positivity)
    rw [level_card, add_mul]
    calc
      _ ≤ ∑ j : Level J, (w j : ℝ) * (1 + ∑ d ∈ Finset.range n, Y d j (z j) (p d j) ω) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu j) (Nat.cast_nonneg _)
      _ = (∑ j, (w j : ℝ)) + ∑ d ∈ Finset.range n, projection Y d z w (p d) ω := by
        simp only [mul_add, mul_one, Finset.mul_sum, Finset.sum_add_distrib, projection]
        rw [Finset.sum_comm (s := Finset.univ)]
      _ ≤ _ := by
        refine add_le_add hsum ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg J))
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun d hd =>
          (le_abs_self _).trans (hp d w hw (p d) (hm d (Finset.mem_range.mp hd)))
  · rw [level_card]

section Tails

variable [MeasurableSpace Ω] {μ : Measure Ω} {lists : ℕ → Finset (ℕ → Z)}

/-- A union over every depth is still summable in the window length.
The product exponent is bounded below by the sum `J + d` for `J ≥ 1`. -/
theorem union_depth_le [IsFiniteMeasure μ] {E : ℕ → Set Ω} {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hJ : 1 ≤ J)
    (h : ∀ d : ℕ, μ.real (E d) ≤ 2 * r ^ ((d + 1) * J)) :
    μ.real (⋃ d, E d) ≤ (2 * ∑' d : ℕ, r ^ d) * r ^ J := by
  have hs : Summable (fun d : ℕ => 2 * r ^ J * r ^ d) :=
    (summable_geometric_of_lt_one hr hr').mul_left _
  have hm : μ (⋃ d, E d) ≤ ENNReal.ofReal (∑' d : ℕ, 2 * r ^ J * r ^ d) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    refine (measure_iUnion_le E).trans (tsum_le_tsum fun d => ?_)
    rw [← ofReal_measureReal (measure_ne_top μ (E d))]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc, ← pow_add]
    exact (h d).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr hr'.le (show J + d ≤ (d + 1) * J by nlinarith)) (by norm_num))
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ => by positivity), tsum_mul_left] at hu
  exact hu.trans_eq (by ring)

/-- Weighted tests have variance of order `J q^(2d)`. The choice of
exponential parameter cancels the geometric factor before applying the tail. -/
theorem projection_arithmetic {v : ℝ} (hq : 0 < q)
    (hv : v ≤ V * J * (q ^ d) ^ 2) :
    A * (((d + 1) * J : ℕ) : ℝ) + v * ((q ^ d)⁻¹) ^ 2 / 2 ≤
      (q ^ d)⁻¹ * (cost A V q d * J) := by
  have hq' : 0 < q ^ d := pow_pos hq d
  have hu : v * ((q ^ d)⁻¹) ^ 2 ≤ V * J := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr hv
  have he : (q ^ d)⁻¹ * (cost A V q d * J) =
      (A * ((d : ℝ) + 1) + V / 2) * J := by
    unfold cost
    field_simp
  rw [he]
  push_cast
  linarith

/-- At each depth and level the number of candidate signed increments
grows at most geometrically in depth. Gaussianity and variance bounds are
tested at deterministic choices only. -/
def GaussianRows (μ : Measure Ω) (lists : ℕ → Finset (ℕ → Z))
    (options : ℕ → ℕ → Z → Finset ι) (Y : ℕ → ℕ → Z → ι → Ω → ℝ)
    (K Q V q : ℝ) (J : ℕ) : Prop :=
  ((lists J).card : ℝ) ≤ K ^ J ∧
  ∀ z ∈ lists J, ∀ d : ℕ,
    (∀ j : Level J, ((options d j (z j)).card : ℝ) ≤ Q ^ (d + 1)) ∧
    ∀ w ∈ weights (Level J), ∀ p ∈ choices options J d z,
      HasGaussianLaw (projection Y d z w p) μ ∧ μ[projection Y d z w p] = 0 ∧
      Var[projection Y d z w p; μ] ≤ V * J * (q ^ d) ^ 2

def badLinks (lists : ℕ → Finset (ℕ → Z)) (options : ℕ → ℕ → Z → Finset ι)
    (Y : ℕ → ℕ → Z → ι → Ω → ℝ) (A V q : ℝ) (J d : ℕ) : Set Ω :=
  ⋃ z ∈ lists J, ⋃ w ∈ weights (Level J), ⋃ p ∈ choices options J d z,
    {ω | cost A V q d * J ≤ |projection Y d z w p ω|}

theorem badLinks_bound (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hq : 0 < q)
    (h : GaussianRows μ lists options Y K Q V q J) (d : ℕ) :
    μ.real (badLinks lists options Y (K * 32 * Q) V q J d) ≤
      2 * (K * 32 * Q * Real.exp (-(K * 32 * Q))) ^ ((d + 1) * J) := by
  let n := (d + 1) * J
  have hn : J ≤ n := by unfold n; nlinarith
  have hL := h.1.trans (pow_le_pow_right₀ hK hn)
  have hw : ((weights (Level J)).card : ℝ) ≤ 32 ^ n := by
    have h' := weights_card (Level J)
    rw [level_card] at h'
    exact h'.trans (pow_le_pow_right₀ (by norm_num) hn)
  calc
    _ ≤ K ^ n * (32 ^ n * (Q ^ n * (2 * Real.exp (-(K * 32 * Q)) ^ n))) := by
      unfold badLinks
      refine Strip.union_bound hL (by positivity) fun z hz => ?_
      refine Strip.union_bound hw (by positivity) fun w hw' => ?_
      obtain ⟨hcount, hp⟩ := h.2 z hz d
      refine Strip.union_bound (choices_card hcount) (by positivity) fun p hp' => ?_
      obtain ⟨hgauss, hmean, hvar⟩ := hp w hw' p hp'
      exact Strip.gaussian_tail hgauss hmean (by positivity : 0 < (q ^ d)⁻¹)
        (projection_arithmetic hq hvar)
    _ = _ := by
      unfold n
      rw [mul_pow (K * 32 * Q) (Real.exp _), mul_pow (K * 32) Q, mul_pow K 32]
      ring

/-- A direct chain estimate from one-dimensional Gaussian tails. This
form does not use a Gaussian supremum theorem. The bound is simultaneous
over the exponentially many locations and every depth of the nets. -/
theorem uniform_energy [IsFiniteMeasure μ] (hK : 1 ≤ K) (hQ : 1 ≤ Q)
    (hV : 0 ≤ V) (hq : 0 < q) (hq' : q < 1)
    (hg : ∀ᶠ J in atTop, GaussianRows μ lists options Y K Q V q J)
    (hc : ∀ᵐ ω ∂μ, ∀ᶠ J in atTop, ∀ z ∈ lists J, Covered options Y u ω J z) :
    ∀ᵐ ω ∂μ, ∀ᶠ J : ℕ in atTop, ∀ z ∈ lists J,
      (∑ j ∈ Finset.Ico J (2 * J), (u ω j (z j)) ^ 2) ≤
        (4 + ∑' d, cost (K * 32 * Q) V q d) ^ 2 * J := by
  let a := K * 32 * Q
  let r := a * Real.exp (-a)
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hK (by norm_num)) hQ
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := by
    unfold r
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp a]
  let E J := ⋃ d, badLinks lists options Y a V q J d
  have he : ∀ᵐ ω ∂μ, ∀ᶠ J in atTop, ω ∉ E J := by
    apply Strip.ae_avoid ((summable_geometric_of_lt_one hr hr').mul_left (2 * ∑' d : ℕ, r ^ d))
    filter_upwards [hg, eventually_ge_atTop 1] with J hJ hj
    exact union_depth_le hr hr' hj (badLinks_bound hK hQ hq hJ)
  filter_upwards [he, hc] with ω hω hw
  filter_upwards [hω, hw] with J hJ hw'
  intro z hz
  refine energy_of_covered ha hV hq hq' (hw' z hz) ?_
  intro d w hw p hp
  apply le_of_not_gt
  intro hlarge
  apply hJ
  exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion₂.mpr ⟨z, hz,
    Set.mem_iUnion₂.mpr ⟨w, hw, Set.mem_iUnion₂.mpr ⟨p, hp, hlarge.le⟩⟩⟩⟩

end Tails

section Local

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {N : ℕ} {R : Set ℂ} {centers : ℕ → ℂ} {D : ℝ}

/-- A local energy bound can be checked against a deterministic
Cameron–Martin vector. No common optimizing vector is posited. -/
def ShellControl (centers : ℕ → ℂ) (v : Level J → H) (D : ℝ) : Prop :=
  ∀ f : H, ∃ η : Measure ℂ, IsFiniteMeasure η ∧ η.real Set.univ ≤ ‖f‖ ^ 2 ∧
    ∀ j : Level J, ⟪v j, f⟫_ℝ ^ 2 ≤ D * η.real (shell j (centers j))

theorem weighted_norm {v : Level J → H} {w : Level J → ℕ}
    (hz : centers ∈ planarLists N R J) (hw : w ∈ weights (Level J))
    (hD : 0 ≤ D) (hv : ShellControl centers v D) :
    ‖∑ j : Level J, (w j : ℝ) • v j‖ ^ 2 ≤ 20 * D * J := by
  let f := ∑ j : Level J, (w j : ℝ) • v j
  obtain ⟨η, hfin, hη, hh⟩ := hv f
  let a (j : ℕ) := if hj : j ∈ Finset.Ico J (2 * J) then ⟪v ⟨j, hj⟩, f⟫_ℝ else 0
  have ha : ∀ j ∈ Finset.Ico J (2 * J),
      (a j) ^ 2 ≤ D * η.real (shell j (centers j)) := by
    intro j hj
    simpa only [a, dite_eq_left hj] using hh ⟨j, hj⟩
  have hss : ∑ j : Level J, ⟪v j, f⟫_ℝ ^ 2 ≤ D * (5 * ‖f‖ ^ 2) := by
    have h := shell_energy hz η hD ha
    rw [← Finset.sum_attach, Finset.attach_eq_univ] at h
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hη (by norm_num)) hD))
    exact Finset.sum_le_sum fun j _ => by simp only [a, dite_eq_left j.property, le_refl]
  have he : ‖f‖ ^ 2 = ∑ j : Level J, (w j : ℝ) * ⟪v j, f⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪∑ j : Level J, (w j : ℝ) • v j, f⟫_ℝ = _
    rw [sum_inner]
    simp only [real_inner_smul_left]
  have hweights : ∑ j : Level J, (w j : ℝ) ^ 2 ≤ 4 * J := by
    have ht := mem_weights.mp hw
    rw [level_card] at ht
    exact_mod_cast ht
  have hcs : (‖f‖ ^ 2) ^ 2 ≤ (20 * D * J) * ‖f‖ ^ 2 := by
    calc
      _ = (∑ j : Level J, (w j : ℝ) * ⟪v j, f⟫_ℝ) ^ 2 := congrArg (· ^ 2) he
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Level J => (w j : ℝ)) (fun j => ⟪v j, f⟫_ℝ)
      _ ≤ (4 * J : ℝ) * (D * (5 * ‖f‖ ^ 2)) := mul_le_mul hweights hss
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  change ‖f‖ ^ 2 ≤ _
  by_cases hf : ‖f‖ ^ 2 = 0
  · rw [hf]
    positivity
  · rw [sq (‖f‖ ^ 2)] at hcs
    exact le_of_mul_le_mul_right hcs (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hf))

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- Gaussianity, centering and covariance on individual links suffice.
The quadratic inequality follows by bounded shell overlap. -/
theorem weighted_gaussian {X : Level J → Ω → ℝ} {v : Level J → H} {w : Level J → ℕ}
    (hz : centers ∈ planarLists N R J) (hw : w ∈ weights (Level J))
    (hD : 0 ≤ D) (hv : ShellControl centers v D)
    (hg : IsGaussianProcess X μ) (hm : ∀ j, μ[X j] = 0)
    (hc : ∀ i j, cov[X i, X j; μ] = ⟪v i, v j⟫_ℝ) :
    let W := fun ω => ∑ j : Level J, (w j : ℝ) * X j ω
    HasGaussianLaw W μ ∧ μ[W] = 0 ∧ Var[W; μ] ≤ 20 * D * J := by
  let W := fun ω => ∑ j : Level J, (w j : ℝ) * X j ω
  have hμ := hg.isProbabilityMeasure
  have hwg : HasGaussianLaw W μ :=
    (hg.smul (fun j => (w j : ℝ))).hasGaussianLaw_fun_sum
  have hm' (j : Level J) : MemLp (fun ω => (w j : ℝ) * X j ω) 2 μ :=
    (hg.hasGaussianLaw_eval j).memLp_two.const_mul _
  refine ⟨hwg, ?_, ?_⟩
  · rw [integral_finsetSum Finset.univ (f := fun j ω => (w j : ℝ) * X j ω)
      (fun j _ => (hg.hasGaussianLaw_eval j).integrable.const_mul _)]
    simp only [integral_const_mul, hm, mul_zero, Finset.sum_const_zero]
  · change Var[W; μ] ≤ _
    refine le_trans (le_of_eq ?_) (weighted_norm hz hw hD hv)
    rw [← covariance_self hwg.aemeasurable, ← real_inner_self_eq_norm_sq]
    unfold W
    rw [covariance_fun_sum_fun_sum hm' hm', sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [covariance_const_mul_left, covariance_const_mul_right, hc, real_inner_smul_right]

/-- A direct sufficient condition for the oscillation input in
`planarNet_of_independent`. The geometric decay in `d` is imposed on
the deterministic local action of each signed increment. -/
theorem planar_energy [IsFiniteMeasure μ]
    {options : ℕ → ℕ → ℂ → Finset ι} {Y : ℕ → ℕ → ℂ → ι → Ω → ℝ}
    {u : Ω → ℕ → ℂ → ℝ} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hQ : 1 ≤ Q) (hD : 0 ≤ D) (hq : 0 < q) (hq' : q < 1)
    (hg : ∀ᶠ J : ℕ in atTop, ∀ z ∈ planarLists N R J, ∀ d : ℕ,
      (∀ j : Level J, ((options d j (z j)).card : ℝ) ≤ Q ^ (d + 1)) ∧
      ∀ p ∈ choices options J d z,
        let X := fun j : Level J => Y d j (z j) (p j)
        IsGaussianProcess X μ ∧ (∀ j, μ[X j] = 0) ∧
        ∃ v : Level J → H, ShellControl z v (D * (q ^ d) ^ 2) ∧
          ∀ i j, cov[X i, X j; μ] = ⟪v i, v j⟫_ℝ)
    (hc : ∀ᵐ ω ∂μ, ∀ᶠ J in atTop, ∀ z ∈ planarLists N R J,
      Covered options Y u ω J z) :
    ∀ᵐ ω ∂μ, ∀ᶠ J : ℕ in atTop, ∀ z ∈ planarLists N R J,
      (∑ j ∈ Finset.Ico J (2 * J), (u ω j (z j)) ^ 2) ≤
        (4 + ∑' d, cost (rate N * 32 * Q) (20 * D) q d) ^ 2 * J := by
  refine uniform_energy (rate_ge_one N) hQ (by positivity : 0 ≤ 20 * D) hq hq' ?_ hc
  filter_upwards [hg, eventually_ge_atTop 1] with J hJ hj
  refine ⟨planarLists_card N R hj, ?_⟩
  intro z hz d
  obtain ⟨hcard, hlinks⟩ := hJ z hz d
  refine ⟨hcard, ?_⟩
  intro w hw p hp
  obtain ⟨hgauss, hm, v, hv, hcov⟩ := hlinks p hp
  obtain ⟨hwg, hwm, hwv⟩ := weighted_gaussian hz hw (by positivity : 0 ≤ D * (q ^ d) ^ 2)
    hv hgauss hm hcov
  exact ⟨hwg, hwm, hwv.trans_eq (by ring)⟩

end Local

end Peres.Annuli.Chains
end

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Peres.Annuli

open Chains

variable {Ω M ι : Type*}
  [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [TopologicalSpace M] [PolishSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure Ω} [IsFiniteMeasure μ] {ν : FiniteMeasure (Ω × M)}
  {N : ℕ} {R : Set ℂ} {K e Q D q : ℝ}
  {A : ℕ → Set Ω} {m : ℕ → Ω → M} {φ : ℕ → ℕ}
  {point : M → ℂ} {b : Ω → ℝ} {h g : Ω → ℕ → ℂ → ℝ}
  {F G : Ω → ℂ → ℕ → ℝ} {frame : ℝ≥0 → Ω → ℕ → ℂ → Prop}
  {options : ℕ → ℕ → ℂ → Finset ι} {Y : ℕ → ℕ → ℂ → ι → Ω → ℝ}
  {u : Ω → ℕ → ℂ → ℝ}

/-- The cone estimate on the selected weak limit, from Gaussian increments,
small individual failure probabilities, independence on disjoint annuli and
fixed-center frame data. Both the list count and the energy bound are derived. -/
theorem GraphSelection.coneWindows_of_chains (S : GraphSelection μ ν A m φ point b h g K)
    (hR : R ⊆ Frame.Grid.square 0 N) (hK : 0 ≤ K) (he : 0 ≤ e)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hQ : 1 ≤ Q) (hD : 0 ≤ D) (hq : 0 < q) (hq' : q < 1)
    (hg : ∀ᶠ J : ℕ in atTop, ∀ z ∈ planarLists N R J, ∀ d : ℕ,
      (∀ j : Level J, ((options d j (z j)).card : ℝ) ≤ Q ^ (d + 1)) ∧
      ∀ p ∈ choices options J d z,
        let X := fun j : Level J => Y d j (z j) (p j)
        IsGaussianProcess X μ ∧ (∀ j, μ[X j] = 0) ∧
        ∃ v : Level J → H, ShellControl z v (D * (q ^ d) ^ 2) ∧
          ∀ i j, cov[X i, X j; μ] = ⟪v i, v j⟫_ℝ)
    (hc : ∀ᵐ ω ∂μ, ∀ᶠ J in atTop, ∀ z ∈ planarLists N R J, Covered options Y u ω J z)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ l : ℝ≥0, ∀ᶠ j : ℕ in atTop,
      ∀ y : ℂ, relevant N R j y → μ.real {ω | ¬ frame l ω j y} ≤ ε)
    (hind : ∀ l : ℝ≥0, ∀ᶠ J : ℕ in atTop, ∀ z ∈ planarLists N R J,
      ∀ s ⊆ Finset.Ico J (2 * J),
        (Pairwise fun i j : ↥s => Disjoint (annulus i (z i)) (annulus j (z j))) →
        iIndepSet (fun j : ↥s => {ω | ¬ frame l ω j (z j)}) μ)
    (hctl : ∀ l : ℝ≥0, ∀ B : ℝ, 0 < B → ∀ᶠ j : ℕ in atTop,
      ∀ y : ℂ, relevant N R j y →
      CenterControl μ b h g F G (frame l) u B l e j y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ p ∂(ν : Measure (Ω × M)), point p.2 ∈ R → ∀ a : ℕ,
      ConeWindows (b p.1) C (fun j => F p.1 (point p.2) (j - a))
        (fun j => G p.1 (point p.2) (j - a)) := by
  have henergy := planar_energy H hQ hD hq hq' hg hc
  obtain ⟨l, net⟩ := planarNet_of_independent hp hind henergy
  let C := (4 + ∑' d, cost (rate N * 32 * Q) (20 * D) q d) ^ 2
  let B := 25 * |C| + 1
  have hB : 0 < B := by unfold B; positivity
  have hBC : 25 * C ≤ B ^ 2 := by unfold B; nlinarith [le_abs_self C, abs_nonneg C]
  exact ⟨K + l + 4 * B + e, by positivity, S.coneWindows hR net hB hBC (hctl l B hB)⟩

end Peres.Annuli
