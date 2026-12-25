import Mathlib
import Conjectures.Bsd.ClosureHwMeetKernelExact
import Conjectures.Bsd.ClosureHwLegalSpanKernelSupport
import Conjectures.Bsd.ClosureHwGaussianRewardStepSum

/- Meet-overlap trapezoid sharpening and fiber bounds for the
two-color scalar bound behind `ClutchGameSupply`.  The meet volume
is the trapezoid function of the offset, at most `min ell ell'` and
at most the tent, with support `-ell' < delta < ell`; the bank and
ff integrals have exact formulas with the factor `1 - exp (-vol)`.
At fiber level the reward sum is at most the coefficient times the
trapezoid sum `sum weight * vol`, which is at most the tent kernel.
The factor the tent bound loses at small `ell` is recovered. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly

namespace ClosureHwMeetTrapezoidFiberAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by linarith [q.bank, q.clip]

lemma tent_nonneg' (x : ℝ) : 0 ≤ tent x := le_max_right _ _

lemma vol_formula (q q' : Strip) (p : PPIdx) :
    (MeasureTheory.volume (q.meet q' p)).toReal =
      max (min (q.x + q.ℓ) (q'.x + q'.ℓ - shift p) -
        max q.x (q'.x - shift p)) 0 :=
  (Conjectures.Bsd.ClosureHwMeetKernelExact.1 q q' p).2.1

lemma vol_trap (q q' : Strip) (p : PPIdx) :
    (MeasureTheory.volume (q.meet q' p)).toReal =
      max (min q.ℓ ((q'.x - q.x - shift p) + q'.ℓ) -
        max 0 (q'.x - q.x - shift p)) 0 := by
  rw [vol_formula]
  have hmin : min (q.x + q.ℓ) (q'.x + q'.ℓ - shift p) =
      q.x + min q.ℓ ((q'.x - q.x - shift p) + q'.ℓ) := by
    rcases le_total q.ℓ ((q'.x - q.x - shift p) + q'.ℓ) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith only [h])]
    · rw [min_eq_right h, min_eq_right (by linarith only [h])]
      ring
  have hmax : max q.x (q'.x - shift p) =
      q.x + max 0 (q'.x - q.x - shift p) := by
    rcases le_total (0 : ℝ) (q'.x - q.x - shift p) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith only [h])]
      ring
    · rw [max_eq_left h, max_eq_left (by linarith only [h])]
      ring
  rw [hmin, hmax]
  have hdiff : q.x + min q.ℓ ((q'.x - q.x - shift p) + q'.ℓ) -
        (q.x + max 0 (q'.x - q.x - shift p)) =
      min q.ℓ ((q'.x - q.x - shift p) + q'.ℓ) -
        max 0 (q'.x - q.x - shift p) := by ring
  rw [hdiff]

lemma vol_le_min (q q' : Strip) (p : PPIdx) :
    (MeasureTheory.volume (q.meet q' p)).toReal ≤ min q.ℓ q'.ℓ := by
  rw [vol_trap]
  refine max_le ?_ ?_
  · have h1 : min q.ℓ ((q'.x - q.x - shift p) + q'.ℓ) ≤ q.ℓ :=
      min_le_left _ _
    have h2 : min q.ℓ ((q'.x - q.x - shift p) + q'.ℓ) ≤
        (q'.x - q.x - shift p) + q'.ℓ := min_le_right _ _
    have h3 : (0 : ℝ) ≤ max 0 (q'.x - q.x - shift p) :=
      le_max_left _ _
    have h4 : q'.x - q.x - shift p ≤ max 0 (q'.x - q.x - shift p) :=
      le_max_right _ _
    refine le_min ?_ ?_ <;> linarith only [h1, h2, h3, h4]
  · exact le_min q.pos.le q'.pos.le

lemma vol_le_tent (q q' : Strip) (p : PPIdx) :
    (MeasureTheory.volume (q.meet q' p)).toReal ≤
      tent ((q'.x - q.x) - shift p) := by
  rw [vol_formula]
  unfold tent width
  apply max_le_max _ (le_refl 0)
  by_cases hcase : q.x ≤ q'.x - shift p
  · have hmax : max q.x (q'.x - shift p) = q'.x - shift p :=
      max_eq_right hcase
    have hmin : min (q.x + q.ℓ) (q'.x + q'.ℓ - shift p) ≤ q.x + 1 / 10 :=
      le_trans (min_le_left _ _) (by linarith [q.short])
    have habs : |(q'.x - q.x) - shift p| = (q'.x - q.x) - shift p :=
      abs_of_nonneg (by linarith only [hcase])
    rw [hmax, habs]
    linarith only [hmin]
  · have hcase' : q'.x - shift p < q.x := lt_of_not_ge hcase
    have hmax : max q.x (q'.x - shift p) = q.x :=
      max_eq_left hcase'.le
    have hmin : min (q.x + q.ℓ) (q'.x + q'.ℓ - shift p) ≤
        q'.x - shift p + 1 / 10 :=
      le_trans (min_le_right _ _) (by linarith [q'.short])
    have habs : |(q'.x - q.x) - shift p| = -((q'.x - q.x) - shift p) :=
      abs_of_neg (by linarith only [hcase'])
    rw [hmax, habs]
    linarith only [hmin]

lemma vol_support (q q' : Strip) (p : PPIdx)
    (hvol : 0 < (MeasureTheory.volume (q.meet q' p)).toReal) :
    -q'.ℓ < q'.x - q.x - shift p ∧ q'.x - q.x - shift p < q.ℓ := by
  rw [vol_trap] at hvol
  have hdiff : 0 < min q.ℓ ((q'.x - q.x - shift p) + q'.ℓ) -
      max 0 (q'.x - q.x - shift p) := by
    rcases lt_max_iff.mp hvol with h | h
    · exact h
    · linarith only [h]
  have h1 : max 0 (q'.x - q.x - shift p) <
      min q.ℓ ((q'.x - q.x - shift p) + q'.ℓ) := by
    linarith only [hdiff]
  have h2 : max 0 (q'.x - q.x - shift p) < q.ℓ :=
    lt_of_lt_of_le h1 (min_le_left _ _)
  have h3 : max 0 (q'.x - q.x - shift p) <
      (q'.x - q.x - shift p) + q'.ℓ :=
    lt_of_lt_of_le h1 (min_le_right _ _)
  have h4 : q'.x - q.x - shift p ≤ max 0 (q'.x - q.x - shift p) :=
    le_max_right _ _
  have h5 : (0 : ℝ) ≤ max 0 (q'.x - q.x - shift p) := le_max_left _ _
  constructor <;> linarith only [h2, h3, h4, h5]

lemma bank_exact (q q' : Strip) (p : PPIdx) :
    (MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p))
        (fun x => q.f x * q'.f (x + shift p) *
          (q.bankAt x * q'.bankAt (x + shift p)))) =
      (q.m * q.b * q'.m * q'.b) *
        Real.exp (-|shift p - (q'.x - q.x)| / 2) *
        (1 - Real.exp (-(MeasureTheory.volume (q.meet q' p)).toReal)) := by
  have hbank := (Conjectures.Bsd.ClosureHwMeetKernelExact.1 q q' p).2.2.2.2.2.1
  have hint := (Conjectures.Bsd.ClosureHwMeetKernelExact.1 q q' p).2.2.1
  rw [hbank, hint, ← vol_formula q q' p]
  have harg : (q.x + q'.x - shift p) / 2 +
        (-(max q.x (q'.x - shift p))) =
        -|shift p - (q'.x - q.x)| / 2 := by
    rcases le_total q.x (q'.x - shift p) with h | h
    · rw [max_eq_right h,
        abs_of_nonpos (by linarith only [h] : shift p - (q'.x - q.x) ≤ 0)]
      ring
    · rw [max_eq_left h,
        abs_of_nonneg (by linarith only [h] : (0:ℝ) ≤ shift p - (q'.x - q.x))]
      ring
  calc q.m * q.b * q'.m * q'.b * Real.exp ((q.x + q'.x - shift p) / 2) *
        (Real.exp (-(max q.x (q'.x - shift p))) *
          (1 - Real.exp (-(MeasureTheory.volume (q.meet q' p)).toReal)))
      = (q.m * q.b * q'.m * q'.b) *
          (Real.exp ((q.x + q'.x - shift p) / 2) *
            Real.exp (-(max q.x (q'.x - shift p)))) *
          (1 - Real.exp (-(MeasureTheory.volume (q.meet q' p)).toReal)) := by
        ring
    _ = (q.m * q.b * q'.m * q'.b) *
          Real.exp (-|shift p - (q'.x - q.x)| / 2) *
          (1 - Real.exp (-(MeasureTheory.volume (q.meet q' p)).toReal)) := by
        rw [← Real.exp_add, harg]

lemma ff_exact (q q' : Strip) (p : PPIdx) :
    (MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p))
        (fun x => q.f x * q'.f (x + shift p))) =
      ((q.m * q'.m) / 2) * Real.exp (-|shift p - (q'.x - q.x)|) *
        (1 - Real.exp (-2 * (MeasureTheory.volume (q.meet q' p)).toReal)) := by
  have hff := (Conjectures.Bsd.ClosureHwMeetKernelExact.1 q q' p).2.2.2.2.1
  have hint := (Conjectures.Bsd.ClosureHwMeetKernelExact.1 q q' p).2.2.2.1
  rw [hff, hint, ← vol_formula q q' p]
  have harg : (q.x + q'.x - shift p) +
        (-2 * (max q.x (q'.x - shift p))) =
        -|shift p - (q'.x - q.x)| := by
    rcases le_total q.x (q'.x - shift p) with h | h
    · rw [max_eq_right h,
        abs_of_nonpos (by linarith only [h] : shift p - (q'.x - q.x) ≤ 0)]
      ring
    · rw [max_eq_left h,
        abs_of_nonneg (by linarith only [h] : (0:ℝ) ≤ shift p - (q'.x - q.x))]
      ring
  calc q.m * q'.m * Real.exp (q.x + q'.x - shift p) *
        ((Real.exp (-2 * (max q.x (q'.x - shift p))) / 2) *
          (1 - Real.exp
            (-2 * (MeasureTheory.volume (q.meet q' p)).toReal)))
      = ((q.m * q'.m) / 2) *
          (Real.exp (q.x + q'.x - shift p) *
            Real.exp (-2 * (max q.x (q'.x - shift p)))) *
          (1 - Real.exp
            (-2 * (MeasureTheory.volume (q.meet q' p)).toReal)) := by
        ring
    _ = ((q.m * q'.m) / 2) * Real.exp (-|shift p - (q'.x - q.x)|) *
          (1 - Real.exp
            (-2 * (MeasureTheory.volume (q.meet q' p)).toReal)) := by
        rw [← Real.exp_add, harg]

lemma fiber_tent_sum {I E : Type} [Fintype I] [Fintype E]
    [DecidableEq I] {S : Set Nat.Primes} (L : Layout I E)
    (hL : L.Legal S) (j k : I × Bool) :
    (∑ a ∈ Finset.univ.filter
        (fun a => (L.step a).low = j ∧ (L.step a).high = k),
        weight (L.step a).q *
          tent (((L.slot k).x - (L.slot j).x) - shift (L.step a).q)) ≤
      kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) := by
  classical
  set D : ℝ := (L.slot k).x - (L.slot j).x with hD
  set FIB : Finset E := Finset.univ.filter
    (fun a => (L.step a).low = j ∧ (L.step a).high = k) with hFIB
  set NEAR : Finset E := FIB.filter
    (fun a => |D - shift (L.step a).q| ≤ 1) with hNEAR
  have hsum_eq : (∑ a ∈ FIB, weight (L.step a).q *
        tent (D - shift (L.step a).q)) =
      ∑ a ∈ NEAR, weight (L.step a).q * tent (D - shift (L.step a).q) := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a haFIB ha
    have hnot : ¬ |D - shift (L.step a).q| ≤ 1 := by
      intro hle
      exact ha (Finset.mem_filter.mpr ⟨haFIB, hle⟩)
    have ht : tent (D - shift (L.step a).q) = 0 := by
      unfold tent width
      apply max_eq_right
      have h1 : (1:ℝ) < |D - shift (L.step a).q| := lt_of_not_ge hnot
      linarith only [h1]
    rw [ht, mul_zero]
  rw [hsum_eq]
  unfold kernel
  refine Finset.sum_le_sum_of_injOn (fun a => (L.step a).q) ?_ ?_ ?_ ?_
  · intro a ha a' ha' hq
    have ha2 : a ∈ NEAR := Finset.mem_coe.mp ha
    have ha2' : a' ∈ NEAR := Finset.mem_coe.mp ha'
    rw [hNEAR, Finset.mem_filter, hFIB, Finset.mem_filter] at ha2 ha2'
    obtain ⟨⟨-, hlow, hhigh⟩, -⟩ := ha2
    obtain ⟨⟨-, hlow', hhigh'⟩, -⟩ := ha2'
    apply hL.injective
    have h1 : (L.step a).low = (L.step a').low := by rw [hlow, hlow']
    have h2 : (L.step a).high = (L.step a').high := by rw [hhigh, hhigh']
    calc L.step a = (⟨(L.step a).q, (L.step a).low,
            (L.step a).high⟩ : Step (I × Bool)) := rfl
      _ = (⟨(L.step a').q, (L.step a').low,
            (L.step a').high⟩ : Step (I × Bool)) := by
          have hq2 : (L.step a).q = (L.step a').q := hq
          rw [hq2, h1, h2]
      _ = L.step a' := rfl
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [hNEAR, Finset.mem_filter] at ha
    have hqS : (L.step a).q.1 ∈ S := (hL.edges a).1
    unfold patch
    rw [Set.Finite.mem_toFinset]
    exact ⟨hqS, ha.2⟩
  · intro a _
    simp
  · intro q _ _
    exact mul_nonneg (mul_nonneg (weight_pos q).le (tent_nonneg' _))
      (by norm_num)

end ClosureHwMeetTrapezoidFiberAux

open ClosureHwMeetTrapezoidFiberAux in
theorem Conjectures.Bsd.ClosureHwMeetTrapezoidFiber : (∀ (q q' : OAI.NumberTheory.RankCircuits.Assembly.Strip) (p : Conjectures.Bsd.SeedTests.Window.PPIdx), (MeasureTheory.volume (q.meet q' p)).toReal = max (min q.ℓ ((q'.x - q.x - Conjectures.Bsd.SeedTests.Window.shift p) + q'.ℓ) - max 0 (q'.x - q.x - Conjectures.Bsd.SeedTests.Window.shift p)) 0 ∧ (MeasureTheory.volume (q.meet q' p)).toReal ≤ min q.ℓ q'.ℓ ∧ (MeasureTheory.volume (q.meet q' p)).toReal ≤ Conjectures.Bsd.SeedTests.Window.tent ((q'.x - q.x) - Conjectures.Bsd.SeedTests.Window.shift p) ∧ (0 < (MeasureTheory.volume (q.meet q' p)).toReal → -q'.ℓ < (q'.x - q.x - Conjectures.Bsd.SeedTests.Window.shift p) ∧ (q'.x - q.x - Conjectures.Bsd.SeedTests.Window.shift p) < q.ℓ) ∧ (MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p)))) = (q.m * q.b * q'.m * q'.b) * Real.exp (-|Conjectures.Bsd.SeedTests.Window.shift p - (q'.x - q.x)| / 2) * (1 - Real.exp (-(MeasureTheory.volume (q.meet q' p)).toReal)) ∧ (MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p))) = ((q.m * q'.m) / 2) * Real.exp (-|Conjectures.Bsd.SeedTests.Window.shift p - (q'.x - q.x)|) * (1 - Real.exp (-2 * (MeasureTheory.volume (q.meet q' p)).toReal)) ∧ (MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p)))) ≤ (q.m * q.b * q'.m * q'.b) * (MeasureTheory.volume (q.meet q' p)).toReal ∧ (MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p))) ≤ (q.m * q'.m) * (MeasureTheory.volume (q.meet q' p)).toReal ∧ (MeasureTheory.integral (MeasureTheory.volume.restrict (q.meet q' p)) (fun x => q.f x * q'.f (x + Conjectures.Bsd.SeedTests.Window.shift p) * (q.bankAt x * q'.bankAt (x + Conjectures.Bsd.SeedTests.Window.shift p)))) ≤ (q.m * q.b * q'.m * q'.b) * min q.ℓ q'.ℓ) ∧ (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color) (j k : I × Bool), (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x => (L.slot j).f x * (L.slot k).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q) * ((L.slot j).bankAt x * (L.slot k).bankAt (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q))))) ≤ ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) * (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ∧ (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x => (L.slot j).f x * (L.slot k).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q)))) ≤ ((L.slot j).m * (L.slot k).m) * (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ∧ (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤ (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) + 3 * ((L.slot j).m * (L.slot k).m)) * (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ∧ (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ≤ Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) ∧ (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤ (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) + 3 * ((L.slot j).m * (L.slot k).m)) * Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) ∧ (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x => (L.slot j).f x * (L.slot k).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q) * ((L.slot j).bankAt x * (L.slot k).bankAt (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q))))) ≤ ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) * min (L.slot j).ℓ (L.slot k).ℓ * (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q)) := by
  constructor
  · intro q q' p
    have hbank_le := (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.1
      q q' p).1
    have hff_le := (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.1
      q q' p).2.1
    have hcoeff : (0 : ℝ) ≤ q.m * q.b * q'.m * q'.b :=
      mul_nonneg (mul_nonneg (mul_nonneg q.weight.le
        (strip_b_pos q).le) q'.weight.le) (strip_b_pos q').le
    refine ⟨vol_trap q q' p, vol_le_min q q' p, vol_le_tent q q' p,
      vol_support q q' p, bank_exact q q' p, ff_exact q q' p,
      hbank_le, hff_le, ?_⟩
    exact hbank_le.trans
      (mul_le_mul_of_nonneg_left (vol_le_min q q' p) hcoeff)
  · intro S θ
    obtain ⟨R, hgauss, hstrip, -⟩ :=
      Conjectures.Bsd.ClosureHwGaussianRewardStepSum S θ
    refine ⟨R, hgauss, ?_⟩
    intro I E _ _ _ L hL χ j k
    classical
    set FIB : Finset E := Finset.univ.filter
      (fun a => (L.step a).low = j ∧ (L.step a).high = k) with hFIB
    have hCC : (0 : ℝ) ≤ (L.slot j).m * (L.slot k).m * (L.slot j).b *
        (L.slot k).b :=
      mul_nonneg (mul_nonneg (mul_nonneg (L.slot j).weight.le
        (L.slot k).weight.le) (strip_b_pos (L.slot j)).le)
        (strip_b_pos (L.slot k)).le
    have hMM : (0 : ℝ) ≤ (L.slot j).m * (L.slot k).m :=
      mul_nonneg (L.slot j).weight.le (L.slot k).weight.le
    have hbank_step : ∀ a : E,
        weight (L.step a).q *
          (MeasureTheory.integral (MeasureTheory.volume.restrict
            ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
              (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q) *
                ((L.slot j).bankAt x *
                  (L.slot k).bankAt (x + shift (L.step a).q)))) ≤
        ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
          (weight (L.step a).q *
            (MeasureTheory.volume
              ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) := by
      intro a
      have h1 := (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.1
        (L.slot j) (L.slot k) (L.step a).q).1
      have h2 := mul_le_mul_of_nonneg_left h1 (weight_pos (L.step a).q).le
      calc weight (L.step a).q *
            (MeasureTheory.integral (MeasureTheory.volume.restrict
              ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q) *
                  ((L.slot j).bankAt x *
                    (L.slot k).bankAt (x + shift (L.step a).q))))
          ≤ weight (L.step a).q *
              (((L.slot j).m * (L.slot j).b * (L.slot k).m *
                  (L.slot k).b) *
                (MeasureTheory.volume
                  ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) := h2
        _ = ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
              (weight (L.step a).q *
                (MeasureTheory.volume
                  ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) := by
            ring
    have hff_step : ∀ a : E,
        weight (L.step a).q *
          (MeasureTheory.integral (MeasureTheory.volume.restrict
            ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
              (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q))) ≤
        ((L.slot j).m * (L.slot k).m) *
          (weight (L.step a).q *
            (MeasureTheory.volume
              ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) := by
      intro a
      have h1 := (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.1
        (L.slot j) (L.slot k) (L.step a).q).2.1
      have h2 := mul_le_mul_of_nonneg_left h1 (weight_pos (L.step a).q).le
      calc weight (L.step a).q *
            (MeasureTheory.integral (MeasureTheory.volume.restrict
              ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q)))
          ≤ weight (L.step a).q *
              (((L.slot j).m * (L.slot k).m) *
                (MeasureTheory.volume
                  ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) := h2
        _ = ((L.slot j).m * (L.slot k).m) *
              (weight (L.step a).q *
                (MeasureTheory.volume
                  ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) := by
            ring
    have hbank_fiber :
        (∑ a ∈ FIB, weight (L.step a).q *
          (MeasureTheory.integral (MeasureTheory.volume.restrict
            ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
              (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q) *
                ((L.slot j).bankAt x *
                  (L.slot k).bankAt (x + shift (L.step a).q))))) ≤
        ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
          (∑ a ∈ FIB, weight (L.step a).q *
            (MeasureTheory.volume
              ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => hbank_step a
    have hff_fiber :
        (∑ a ∈ FIB, weight (L.step a).q *
          (MeasureTheory.integral (MeasureTheory.volume.restrict
            ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
              (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q)))) ≤
        ((L.slot j).m * (L.slot k).m) *
          (∑ a ∈ FIB, weight (L.step a).q *
            (MeasureTheory.volume
              ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => hff_step a
    have hreward_fiber :
        (∑ a ∈ FIB, (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) +
          3 * ((L.slot j).m * (L.slot k).m)) *
          (∑ a ∈ FIB, weight (L.step a).q *
            (MeasureTheory.volume
              ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) := by
      calc (∑ a ∈ FIB, (L.slot j).reward (L.slot k) L.d R χ (L.step a).q)
          ≤ ∑ a ∈ FIB, (weight (L.step a).q *
              (MeasureTheory.integral (MeasureTheory.volume.restrict
                ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                  (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q) *
                    ((L.slot j).bankAt x *
                      (L.slot k).bankAt (x + shift (L.step a).q)))) +
              3 * (weight (L.step a).q *
                (MeasureTheory.integral (MeasureTheory.volume.restrict
                  ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                    (L.slot j).f x *
                      (L.slot k).f (x + shift (L.step a).q))))) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hup := (hstrip (L.slot j) (L.slot k) L.d χ (L.step a).q
              (hL.edges a).1).2.1
            have hff_nn : 0 ≤ MeasureTheory.integral
                (MeasureTheory.volume.restrict
                  ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                    (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q)) :=
              (Conjectures.Bsd.ClosureHwMeetKernelExact.1 (L.slot j)
                (L.slot k) (L.step a).q).2.2.2.2.2.2.1
            have hC : 2 + 2 * (L.d.η ^ 2 / 3) ≤ 3 := by
              nlinarith [L.d.jitter, L.d.small, sq_nonneg L.d.η]
            have hw := (weight_pos (L.step a).q).le
            have hclip : weight (L.step a).q *
                  ((2 + 2 * (L.d.η ^ 2 / 3)) *
                    (MeasureTheory.integral (MeasureTheory.volume.restrict
                      ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                        (L.slot j).f x *
                          (L.slot k).f (x + shift (L.step a).q)))) ≤
                3 * (weight (L.step a).q *
                  (MeasureTheory.integral (MeasureTheory.volume.restrict
                    ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                      (L.slot j).f x *
                        (L.slot k).f (x + shift (L.step a).q)))) := by
              have h1 : (2 + 2 * (L.d.η ^ 2 / 3)) *
                    (MeasureTheory.integral (MeasureTheory.volume.restrict
                      ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                        (L.slot j).f x *
                          (L.slot k).f (x + shift (L.step a).q))) ≤
                  3 * (MeasureTheory.integral (MeasureTheory.volume.restrict
                    ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                      (L.slot j).f x *
                        (L.slot k).f (x + shift (L.step a).q))) :=
                mul_le_mul_of_nonneg_right hC hff_nn
              have h2 := mul_le_mul_of_nonneg_left h1 hw
              calc weight (L.step a).q *
                    ((2 + 2 * (L.d.η ^ 2 / 3)) *
                      (MeasureTheory.integral (MeasureTheory.volume.restrict
                        ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                          (L.slot j).f x *
                            (L.slot k).f (x + shift (L.step a).q))))
                  ≤ weight (L.step a).q *
                      (3 * (MeasureTheory.integral
                        (MeasureTheory.volume.restrict
                          ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                            (L.slot j).f x *
                              (L.slot k).f (x + shift (L.step a).q)))) := h2
                _ = 3 * (weight (L.step a).q *
                      (MeasureTheory.integral (MeasureTheory.volume.restrict
                        ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                          (L.slot j).f x *
                            (L.slot k).f (x + shift (L.step a).q)))) := by ring
            calc (L.slot j).reward (L.slot k) L.d R χ (L.step a).q
                ≤ weight (L.step a).q *
                    ((MeasureTheory.integral (MeasureTheory.volume.restrict
                        ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                          (L.slot j).f x *
                            (L.slot k).f (x + shift (L.step a).q) *
                            ((L.slot j).bankAt x *
                              (L.slot k).bankAt
                                (x + shift (L.step a).q)))) +
                      (2 + 2 * (L.d.η ^ 2 / 3)) *
                        (MeasureTheory.integral (MeasureTheory.volume.restrict
                          ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                            (L.slot j).f x *
                              (L.slot k).f (x + shift (L.step a).q)))) := hup
              _ = weight (L.step a).q *
                    (MeasureTheory.integral (MeasureTheory.volume.restrict
                      ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                        (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q) *
                          ((L.slot j).bankAt x *
                            (L.slot k).bankAt (x + shift (L.step a).q)))) +
                  weight (L.step a).q *
                    ((2 + 2 * (L.d.η ^ 2 / 3)) *
                      (MeasureTheory.integral (MeasureTheory.volume.restrict
                        ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                          (L.slot j).f x *
                            (L.slot k).f (x + shift (L.step a).q)))) := by ring
              _ ≤ weight (L.step a).q *
                    (MeasureTheory.integral (MeasureTheory.volume.restrict
                      ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                        (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q) *
                          ((L.slot j).bankAt x *
                            (L.slot k).bankAt (x + shift (L.step a).q)))) +
                  3 * (weight (L.step a).q *
                    (MeasureTheory.integral (MeasureTheory.volume.restrict
                      ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                        (L.slot j).f x *
                          (L.slot k).f (x + shift (L.step a).q)))) := by
                  linarith only [hclip]
        _ = (∑ a ∈ FIB, weight (L.step a).q *
              (MeasureTheory.integral (MeasureTheory.volume.restrict
                ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                  (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q) *
                    ((L.slot j).bankAt x *
                      (L.slot k).bankAt (x + shift (L.step a).q))))) +
            3 * (∑ a ∈ FIB, weight (L.step a).q *
              (MeasureTheory.integral (MeasureTheory.volume.restrict
                ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
                  (L.slot j).f x *
                    (L.slot k).f (x + shift (L.step a).q)))) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) +
              3 * ((L.slot j).m * (L.slot k).m)) *
              (∑ a ∈ FIB, weight (L.step a).q *
                (MeasureTheory.volume
                  ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) := by
            have h3 := mul_le_mul_of_nonneg_left hff_fiber
              (show (0:ℝ) ≤ 3 by norm_num)
            have heq : (((L.slot j).m * (L.slot k).m * (L.slot j).b *
                    (L.slot k).b) + 3 * ((L.slot j).m * (L.slot k).m)) *
                  (∑ a ∈ FIB, weight (L.step a).q *
                    (MeasureTheory.volume
                      ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) =
                ((L.slot j).m * (L.slot k).m * (L.slot j).b *
                    (L.slot k).b) *
                  (∑ a ∈ FIB, weight (L.step a).q *
                    (MeasureTheory.volume
                      ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) +
                3 * (((L.slot j).m * (L.slot k).m) *
                  (∑ a ∈ FIB, weight (L.step a).q *
                    (MeasureTheory.volume
                      ((L.slot j).meet (L.slot k) (L.step a).q)).toReal)) := by
              ring
            rw [heq]
            linarith only [hbank_fiber, h3]
    have htrap_kernel :
        (∑ a ∈ FIB, weight (L.step a).q *
            (MeasureTheory.volume
              ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ≤
          kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) := by
      refine le_trans ?_ (fiber_tent_sum L hL j k)
      refine Finset.sum_le_sum fun a _ => ?_
      exact mul_le_mul_of_nonneg_left
        (vol_le_tent (L.slot j) (L.slot k) (L.step a).q)
        (weight_pos (L.step a).q).le
    have hcoeff_nn : (0 : ℝ) ≤
        ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) +
          3 * ((L.slot j).m * (L.slot k).m) := by
      have h3 : (0 : ℝ) ≤ 3 * ((L.slot j).m * (L.slot k).m) :=
        mul_nonneg (by norm_num) hMM
      linarith only [hCC, h3]
    have hreward_kernel :
        (∑ a ∈ FIB, (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) +
          3 * ((L.slot j).m * (L.slot k).m)) *
          kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) :=
      hreward_fiber.trans
        (mul_le_mul_of_nonneg_left htrap_kernel hcoeff_nn)
    have hbank_min :
        (∑ a ∈ FIB, weight (L.step a).q *
          (MeasureTheory.integral (MeasureTheory.volume.restrict
            ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x =>
              (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q) *
                ((L.slot j).bankAt x *
                  (L.slot k).bankAt (x + shift (L.step a).q))))) ≤
        ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
          min (L.slot j).ℓ (L.slot k).ℓ *
          (∑ a ∈ FIB, weight (L.step a).q) := by
      refine hbank_fiber.trans ?_
      have hmin_nn : (0 : ℝ) ≤ min (L.slot j).ℓ (L.slot k).ℓ :=
        le_min (L.slot j).pos.le (L.slot k).pos.le
      calc ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
            (∑ a ∈ FIB, weight (L.step a).q *
              (MeasureTheory.volume
                ((L.slot j).meet (L.slot k) (L.step a).q)).toReal)
          ≤ ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
              (min (L.slot j).ℓ (L.slot k).ℓ *
                (∑ a ∈ FIB, weight (L.step a).q)) := by
            refine mul_le_mul_of_nonneg_left ?_ hCC
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun a _ => ?_
            calc weight (L.step a).q *
                  (MeasureTheory.volume
                    ((L.slot j).meet (L.slot k) (L.step a).q)).toReal
                ≤ weight (L.step a).q * min (L.slot j).ℓ (L.slot k).ℓ :=
                  mul_le_mul_of_nonneg_left
                    (vol_le_min (L.slot j) (L.slot k) (L.step a).q)
                    (weight_pos (L.step a).q).le
              _ = min (L.slot j).ℓ (L.slot k).ℓ * weight (L.step a).q := by
                  ring
        _ = ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
              min (L.slot j).ℓ (L.slot k).ℓ *
              (∑ a ∈ FIB, weight (L.step a).q) := by ring
    exact ⟨hbank_fiber, hff_fiber, hreward_fiber, htrap_kernel,
      hreward_kernel, hbank_min⟩
