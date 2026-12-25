import Mathlib
import Conjectures.Bsd.ClosureHwGaussianRewardStepSum
import Conjectures.Bsd.ClosureHwLegalSpanKernelSupport
import Conjectures.Bsd.ClosureHwMeetKernelExact

open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly

private lemma vol_meet_le_tent (q q' : Strip) (p : PPIdx) :
    (MeasureTheory.volume (q.meet q' p)).toReal ≤ tent ((q'.x - q.x) - shift p) := by
  have hvol := (Conjectures.Bsd.ClosureHwMeetKernelExact.1 q q' p).2.1
  rw [hvol]
  unfold tent width
  have h1 : q.ℓ ≤ 1 / 10 := q.short
  have h2 : q'.ℓ ≤ 1 / 10 := q'.short
  apply max_le_max_right 0
  by_cases hsign : 0 ≤ (q'.x - q.x) - shift p
  · rw [abs_of_nonneg hsign]
    have hmin : min (q.x + q.ℓ) (q'.x + q'.ℓ - shift p) ≤ q.x + q.ℓ := min_le_left _ _
    have hmax : q'.x - shift p ≤ max q.x (q'.x - shift p) := le_max_right _ _
    linarith
  · rw [abs_of_neg (lt_of_not_ge hsign)]
    have hmin : min (q.x + q.ℓ) (q'.x + q'.ℓ - shift p) ≤ q'.x + q'.ℓ - shift p := min_le_right _ _
    have hmax : q.x ≤ max q.x (q'.x - shift p) := le_max_left _ _
    linarith

private lemma mem_patch_of_vol_pos {S : Set Nat.Primes} {q q' : Strip} {p : PPIdx}
    (hpS : p.1 ∈ S) (hpos : 0 < (MeasureTheory.volume (q.meet q' p)).toReal) :
    p ∈ patch S (q'.x - q.x) := by
  have hle := vol_meet_le_tent q q' p
  have htpos : 0 < tent ((q'.x - q.x) - shift p) := lt_of_lt_of_le hpos hle
  unfold tent width at htpos
  have habs : |(q'.x - q.x) - shift p| < 1 / 10 := by
    by_contra hge
    have hle0 : 1 / 10 - |(q'.x - q.x) - shift p| ≤ 0 := by linarith
    have : max (1 / 10 - |(q'.x - q.x) - shift p|) 0 = 0 := max_eq_right hle0
    linarith
  unfold patch
  rw [Set.Finite.mem_toFinset]
  exact ⟨hpS, by linarith⟩

private lemma tent_nn_local (x : ℝ) : 0 ≤ tent x := le_max_right _ _

private lemma tent_le_tenth (x : ℝ) : tent x ≤ 1 / 10 := by
  unfold tent width
  have habs : 0 ≤ |x| := abs_nonneg x
  exact max_le (by linarith) (by norm_num)

private lemma fiber_sum_le_kernel {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {S : Set Nat.Primes} (L : Layout I E) (hL : L.Legal S) (j k : I × Bool)
    (g : E → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ a : E, (L.step a).low = j → (L.step a).high = k →
      g a ≤ C * (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal)
    (hzero : ∀ a : E, (L.step a).low = j → (L.step a).high = k →
      (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal = 0 → g a = 0) :
    ∑ a ∈ Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k),
      weight (L.step a).q * g a ≤
    C * kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) := by
  classical
  let F := Finset.univ.filter (fun a : E => (L.step a).low = j ∧ (L.step a).high = k)
  let Fpos := F.filter (fun a => 0 < (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal)
  have hsum_eq : ∑ a ∈ F, weight (L.step a).q * g a = ∑ a ∈ Fpos, weight (L.step a).q * g a := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a haF haNot
    have hjk := (Finset.mem_filter.mp haF).2
    have hnotpos : ¬ 0 < (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal := by
      intro hpos
      exact haNot (Finset.mem_filter.mpr ⟨haF, hpos⟩)
    have hvol0 : (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal = 0 :=
      le_antisymm (not_lt.mp hnotpos) ENNReal.toReal_nonneg
    rw [hzero a hjk.1 hjk.2 hvol0, mul_zero]
  rw [hsum_eq]
  have hstep1 : ∑ a ∈ Fpos, weight (L.step a).q * g a ≤
      ∑ a ∈ Fpos, C * (weight (L.step a).q * tent (((L.slot k).x - (L.slot j).x) - shift (L.step a).q) * 1) := by
    apply Finset.sum_le_sum
    intro a ha
    have haF := (Finset.mem_filter.mp ha).1
    have hjk := (Finset.mem_filter.mp haF).2
    have hwpos : 0 ≤ weight (L.step a).q := le_of_lt (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.2 (L.step a).q).1
    have hg1 := hbound a hjk.1 hjk.2
    have hvt := vol_meet_le_tent (L.slot j) (L.slot k) (L.step a).q
    have hg2 : g a ≤ C * tent (((L.slot k).x - (L.slot j).x) - shift (L.step a).q) :=
      le_trans hg1 (mul_le_mul_of_nonneg_left hvt hC)
    have hm := mul_le_mul_of_nonneg_left hg2 hwpos
    linarith
  have hstep2 : ∑ a ∈ Fpos, C * (weight (L.step a).q * tent (((L.slot k).x - (L.slot j).x) - shift (L.step a).q) * 1) =
      C * ∑ a ∈ Fpos, weight (L.step a).q * tent (((L.slot k).x - (L.slot j).x) - shift (L.step a).q) * 1 := by
    rw [← Finset.mul_sum]
  have hstep3 : ∑ a ∈ Fpos, weight (L.step a).q * tent (((L.slot k).x - (L.slot j).x) - shift (L.step a).q) * 1 ≤
      kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) := by
    unfold kernel
    have hinj : Set.InjOn (fun a : E => (L.step a).q) (Fpos : Set E) := by
      intro a1 ha1 a2 ha2 hqeq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).2
      apply hL.injective
      cases hs1 : L.step a1 with
      | mk q1 l1 h1' =>
        cases hs2 : L.step a2 with
        | mk q2 l2 h2' =>
          simp only [hs1, hs2] at hqeq h1 h2
          subst hqeq
          rw [h1.1, h1.2, h2.1, h2.2]
    have himg_sub : Fpos.image (fun a : E => (L.step a).q) ⊆ patch S ((L.slot k).x - (L.slot j).x) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      exact mem_patch_of_vol_pos (hL.edges a).1 (Finset.mem_filter.mp ha).2
    have hsum_img : ∑ a ∈ Fpos, weight (L.step a).q * tent (((L.slot k).x - (L.slot j).x) - shift (L.step a).q) * 1 =
        ∑ p ∈ Fpos.image (fun a : E => (L.step a).q), weight p * tent (((L.slot k).x - (L.slot j).x) - shift p) * 1 := by
      symm
      exact Finset.sum_image (fun a1 ha1 a2 ha2 h => hinj ha1 ha2 h)
    rw [hsum_img]
    apply Finset.sum_le_sum_of_subset_of_nonneg himg_sub
    intro p _ _
    have hw := le_of_lt (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.2 p).1
    have ht := tent_nn_local (((L.slot k).x - (L.slot j).x) - shift p)
    nlinarith
  exact le_trans hstep1 (by rw [hstep2]; exact mul_le_mul_of_nonneg_left hstep3 hC)

theorem Conjectures.Bsd.ClosureHwPairFiberTentKernel : (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ Cp Cz : ℝ, 0 < Cp ∧ 0 < Cz ∧ ∃ n : ℕ, ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color) (j k : I × Bool), (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x => (L.slot j).f x * (L.slot k).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q) * ((L.slot j).bankAt x * (L.slot k).bankAt (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q))))) ≤ ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) * Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) ∧ (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot j).meet (L.slot k) (L.step a).q)) (fun x => (L.slot j).f x * (L.slot k).f (x + Conjectures.Bsd.SeedTests.Window.shift (L.step a).q)))) ≤ ((L.slot j).m * (L.slot k).m) * Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) ∧ (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤ (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) + 3 * ((L.slot j).m * (L.slot k).m)) * Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) ∧ Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) = Conjectures.Bsd.SeedTests.Window.Z S ((L.slot k).x - (L.slot j).x) + Conjectures.Bsd.SeedTests.Window.tentMoment * (Real.exp (((L.slot k).x - (L.slot j).x) / 2) + Real.exp (-((L.slot k).x - (L.slot j).x) / 2)) ∧ 0 ≤ Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) ∧ Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) ≤ Cp * Real.exp (((L.slot k).x - (L.slot j).x) / 2) / 10 ∧ (0 ≤ ((L.slot k).x - (L.slot j).x) → Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) ≤ Conjectures.Bsd.SeedTests.Window.tentMoment * (Real.exp (((L.slot k).x - (L.slot j).x) / 2) + Real.exp (-((L.slot k).x - (L.slot j).x) / 2)) + Cz * (1 + ((L.slot k).x - (L.slot j).x)) ^ n)) := by
  intro S hKF
  obtain ⟨Cp, hCp_pos, hpatch⟩ := hKF.patch_mass
  obtain ⟨Cz, n, hCz_pos, hpolyZ⟩ := hKF.poly_Z
  refine ⟨Cp, Cz, hCp_pos, hCz_pos, n, ?_⟩
  intro θ
  obtain ⟨R, hμ, hstrip, _⟩ := Conjectures.Bsd.ClosureHwGaussianRewardStepSum S θ
  refine ⟨R, hμ, ?_⟩
  intro I E _ _ _ L hL χ j k
  have hmj : 0 < (L.slot j).m := (L.slot j).weight
  have hmk : 0 < (L.slot k).m := (L.slot k).weight
  have hbj : 0 < (L.slot j).b := lt_of_lt_of_le zero_lt_one (L.slot j).bank_one
  have hbk : 0 < (L.slot k).b := lt_of_lt_of_le zero_lt_one (L.slot k).bank_one
  have hbank_le :
      (∑ a ∈ Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k),
        weight (L.step a).q *
          (MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot j).meet (L.slot k) (L.step a).q))
            (fun x => (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q) *
              ((L.slot j).bankAt x * (L.slot k).bankAt (x + shift (L.step a).q))))) ≤
      ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
        kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) := by
    apply fiber_sum_le_kernel L hL j k _ _ (by positivity)
    · intro a _ _
      have hb := (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.1 (L.slot j) (L.slot k) (L.step a).q).1
      linarith
    · intro a _ _ h0
      exact ((Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.1 (L.slot j) (L.slot k) (L.step a).q).2.2.1 h0).1
  have hff_le :
      (∑ a ∈ Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k),
        weight (L.step a).q *
          (MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot j).meet (L.slot k) (L.step a).q))
            (fun x => (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q)))) ≤
      ((L.slot j).m * (L.slot k).m) *
        kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) := by
    apply fiber_sum_le_kernel L hL j k _ _ (by positivity)
    · intro a _ _
      exact (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.1 (L.slot j) (L.slot k) (L.step a).q).2.1
    · intro a _ _ h0
      exact ((Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.1 (L.slot j) (L.slot k) (L.step a).q).2.2.1 h0).2
  have hrew_le :
      (∑ a ∈ Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k),
        (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
      (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) + 3 * ((L.slot j).m * (L.slot k).m)) *
        kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) := by
    have hη_pos : 0 < L.d.η := L.d.jitter
    have hη_le : L.d.η ≤ 1 / 10 := L.d.small
    have hc3 : 2 + 2 * (L.d.η ^ 2 / 3) ≤ 3 := by nlinarith
    have hterm : ∀ a ∈ Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k),
        (L.slot j).reward (L.slot k) L.d R χ (L.step a).q ≤
        weight (L.step a).q *
          (MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot j).meet (L.slot k) (L.step a).q))
            (fun x => (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q) *
              ((L.slot j).bankAt x * (L.slot k).bankAt (x + shift (L.step a).q)))) +
        3 * (weight (L.step a).q *
          (MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot j).meet (L.slot k) (L.step a).q))
            (fun x => (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q)))) := by
      intro a _
      have hr := (hstrip (L.slot j) (L.slot k) L.d χ (L.step a).q (hL.edges a).1).2.1
      have hw := le_of_lt (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.2 (L.step a).q).1
      have hff_nn := (Conjectures.Bsd.ClosureHwMeetKernelExact.1 (L.slot j) (L.slot k) (L.step a).q).2.2.2.2.2.2.1
      have h1 : (2 + 2 * (L.d.η ^ 2 / 3)) *
          MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot j).meet (L.slot k) (L.step a).q))
            (fun x => (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q)) ≤
          3 * MeasureTheory.integral (MeasureTheory.volume.restrict ((L.slot j).meet (L.slot k) (L.step a).q))
            (fun x => (L.slot j).f x * (L.slot k).f (x + shift (L.step a).q)) :=
        mul_le_mul_of_nonneg_right hc3 hff_nn
      have h2 := mul_le_mul_of_nonneg_left h1 hw
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    linarith
  have hkern_eq :
      kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) =
      Z S ((L.slot k).x - (L.slot j).x) +
        tentMoment * (Real.exp (((L.slot k).x - (L.slot j).x) / 2) + Real.exp (-((L.slot k).x - (L.slot j).x) / 2)) := by
    unfold Z
    ring
  have hkern_nn : 0 ≤ kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) := by
    unfold kernel
    apply Finset.sum_nonneg
    intro p _
    have hw := le_of_lt (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.2 p).1
    have ht := tent_nn_local (((L.slot k).x - (L.slot j).x) - shift p)
    nlinarith
  have hkern_patch :
      kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) ≤
      Cp * Real.exp (((L.slot k).x - (L.slot j).x) / 2) / 10 := by
    have h1 : kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) ≤
        (1 / 10 : ℝ) * ∑ p ∈ patch S ((L.slot k).x - (L.slot j).x), weight p := by
      unfold kernel
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      have hw := le_of_lt (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.2 p).1
      have ht := tent_le_tenth (((L.slot k).x - (L.slot j).x) - shift p)
      nlinarith
    have h2 := hpatch ((L.slot k).x - (L.slot j).x)
    linarith
  have hkern_poly :
      0 ≤ (L.slot k).x - (L.slot j).x →
      kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) ≤
      tentMoment * (Real.exp (((L.slot k).x - (L.slot j).x) / 2) + Real.exp (-((L.slot k).x - (L.slot j).x) / 2)) +
        Cz * (1 + ((L.slot k).x - (L.slot j).x)) ^ n := by
    intro hD_nn
    have hz := (abs_le.mp (hpolyZ ((L.slot k).x - (L.slot j).x) hD_nn)).2
    linarith
  exact ⟨hbank_le, hff_le, hrew_le, hkern_eq, hkern_nn, hkern_patch, hkern_poly⟩
