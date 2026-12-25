import Mathlib
import Conjectures.Bsd.ClosureHwMeetTrapezoidFiber
import Conjectures.Bsd.ClosureHwPairSumCoverCross

/- Aggregate factorization of the total reward for the two-color scalar
bound behind `ClutchGameSupply`.  Bounding `min ell` by either side and
factoring the double sum shows cover absorbs the reward whenever either
weighted average `ell` is bounded below; the remaining region is both
weighted average `ell`s small. -/


noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly

namespace ClosureHwAggregateFactorCoverAux

lemma strip_b_ge (q : Strip) : 1000 ≤ q.b := by
  have h := q.bank
  have hc := q.clip
  linarith only [h, hc]

lemma coeff_absorb (q q' : Strip) :
    q.m * q'.m * q.b * q'.b + 3 * (q.m * q'.m) ≤
      2 * (q.m * q'.m * q.b * q'.b) := by
  have hb : (1000 : ℝ) ≤ q.b := strip_b_ge q
  have hb' : (1000 : ℝ) ≤ q'.b := strip_b_ge q'
  have hmm : (0 : ℝ) ≤ q.m * q'.m :=
    mul_nonneg q.weight.le q'.weight.le
  have hprod : (3 : ℝ) ≤ q.b * q'.b := by
    calc (3 : ℝ) ≤ 1000 * 1000 := by norm_num
      _ ≤ q.b * q'.b :=
          mul_le_mul hb hb' (by norm_num) (by linarith only [hb])
  have h1 : 3 * (q.m * q'.m) ≤ (q.m * q'.m) * (q.b * q'.b) := by
    rw [mul_comm 3 (q.m * q'.m)]
    exact mul_le_mul_of_nonneg_left hprod hmm
  have h2 : q.m * q'.m * q.b * q'.b = (q.m * q'.m) * (q.b * q'.b) := by
    ring
  linarith only [h1, h2]

lemma cc_nonneg (q q' : Strip) :
    (0 : ℝ) ≤ q.m * q'.m * q.b * q'.b := by
  have hb : (0 : ℝ) ≤ q.b := by linarith only [strip_b_ge q]
  have hb' : (0 : ℝ) ≤ q'.b := by linarith only [strip_b_ge q']
  exact mul_nonneg (mul_nonneg (mul_nonneg q.weight.le q'.weight.le) hb) hb'

lemma one_sub_exp_ge {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    ℓ / 2 ≤ 1 - Real.exp (-ℓ) := by
  have hexp : ℓ + 1 ≤ Real.exp ℓ := Real.add_one_le_exp ℓ
  have hneg : Real.exp (-ℓ) ≤ (ℓ + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith only [hℓ]) hexp
  have hdiv : ℓ / 2 ≤ ℓ / (1 + ℓ) := by
    apply div_le_div_of_nonneg_left hℓ.le (by linarith only [hℓ])
    linarith only [hℓ1]
  have heq : (1 : ℝ) - (ℓ + 1)⁻¹ = ℓ / (1 + ℓ) := by
    field_simp
    ring
  linarith only [hneg, hdiv, heq]

lemma shift_ge_half (q : PPIdx) : (1 : ℝ) / 2 ≤ shift q := by
  unfold shift ppow
  by_cases h : q.2 = true <;> simp [h] <;>
    nlinarith [half_le_logp q.1, logp_pos q.1]

lemma vol_eq_zero_of_far {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (j k : I × Bool) (a : E)
    (hfar : ¬ |((L.slot k).x - (L.slot j).x) - shift (L.step a).q| ≤ 1) :
    (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal
      = 0 := by
  by_contra hne
  have hpos : 0 < (MeasureTheory.volume
      ((L.slot j).meet (L.slot k) (L.step a).q)).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
  have hsupp := (Conjectures.Bsd.ClosureHwMeetTrapezoidFiber.1
    (L.slot j) (L.slot k) (L.step a).q).2.2.2.1 hpos
  apply hfar
  rw [abs_le]
  constructor <;> linarith only [hsupp.1, hsupp.2, (L.slot j).short,
    (L.slot k).short, (L.slot j).pos, (L.slot k).pos]

lemma trap_patch_bound {I E : Type} [Fintype I] [Fintype E]
    [DecidableEq I] {S : Set Nat.Primes} {C : ℝ}
    (hpatch : ∀ d : ℝ, ∑ q ∈ patch S d, weight q ≤ C * Real.exp (d / 2))
    (L : Layout I E) (hL : L.Legal S) (j k : I × Bool) :
    (∑ a ∈ Finset.univ.filter
        (fun a => (L.step a).low = j ∧ (L.step a).high = k),
        weight (L.step a).q *
          (MeasureTheory.volume
            ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ≤
      C * min (L.slot j).ℓ (L.slot k).ℓ *
        Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by
  classical
  set D : ℝ := (L.slot k).x - (L.slot j).x with hD
  set FIB : Finset E := Finset.univ.filter
    (fun a => (L.step a).low = j ∧ (L.step a).high = k) with hFIB
  set NEAR : Finset E := FIB.filter
    (fun a => |D - shift (L.step a).q| ≤ 1) with hNEAR
  have hmin_nonneg : (0 : ℝ) ≤ min (L.slot j).ℓ (L.slot k).ℓ :=
    le_min (L.slot j).pos.le (L.slot k).pos.le
  have hsum_eq : (∑ a ∈ FIB, weight (L.step a).q *
        (MeasureTheory.volume
          ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) =
      ∑ a ∈ NEAR, weight (L.step a).q *
        (MeasureTheory.volume
          ((L.slot j).meet (L.slot k) (L.step a).q)).toReal := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a haFIB ha
    have hnot : ¬ |D - shift (L.step a).q| ≤ 1 := by
      intro hle
      exact ha (Finset.mem_filter.mpr ⟨haFIB, hle⟩)
    rw [vol_eq_zero_of_far L j k a hnot, mul_zero]
  have hnear_le : (∑ a ∈ NEAR, weight (L.step a).q *
        (MeasureTheory.volume
          ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ≤
      min (L.slot j).ℓ (L.slot k).ℓ *
        ∑ a ∈ NEAR, weight (L.step a).q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hvol := (Conjectures.Bsd.ClosureHwMeetTrapezoidFiber.1
      (L.slot j) (L.slot k) (L.step a).q).2.1
    have h1 := mul_le_mul_of_nonneg_left hvol (weight_pos (L.step a).q).le
    calc weight (L.step a).q *
          (MeasureTheory.volume
            ((L.slot j).meet (L.slot k) (L.step a).q)).toReal
        ≤ weight (L.step a).q * min (L.slot j).ℓ (L.slot k).ℓ := h1
      _ = min (L.slot j).ℓ (L.slot k).ℓ * weight (L.step a).q := by ring
  have hweight_le : (∑ a ∈ NEAR, weight (L.step a).q) ≤
      ∑ q ∈ patch S D, weight q := by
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
      exact (weight_pos q).le
  calc (∑ a ∈ FIB, weight (L.step a).q *
        (MeasureTheory.volume
          ((L.slot j).meet (L.slot k) (L.step a).q)).toReal)
      = ∑ a ∈ NEAR, weight (L.step a).q *
          (MeasureTheory.volume
            ((L.slot j).meet (L.slot k) (L.step a).q)).toReal := hsum_eq
    _ ≤ min (L.slot j).ℓ (L.slot k).ℓ *
          ∑ a ∈ NEAR, weight (L.step a).q := hnear_le
    _ ≤ min (L.slot j).ℓ (L.slot k).ℓ *
          ∑ q ∈ patch S D, weight q :=
        mul_le_mul_of_nonneg_left hweight_le hmin_nonneg
    _ ≤ min (L.slot j).ℓ (L.slot k).ℓ * (C * Real.exp (D / 2)) :=
        mul_le_mul_of_nonneg_left (hpatch D) hmin_nonneg
    _ = C * min (L.slot j).ℓ (L.slot k).ℓ * Real.exp (D / 2) := by ring

lemma trap_nonneg {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (L : Layout I E) (j k : I × Bool) :
    (0 : ℝ) ≤ ∑ a ∈ Finset.univ.filter
        (fun a => (L.step a).low = j ∧ (L.step a).high = k),
        weight (L.step a).q *
          (MeasureTheory.volume
            ((L.slot j).meet (L.slot k) (L.step a).q)).toReal :=
  Finset.sum_nonneg fun a _ =>
    mul_nonneg (weight_pos _).le ENNReal.toReal_nonneg

lemma cross_ge (q q' : Strip) :
    (1 / 2) * (q.m * q'.m * q.b * q'.b) * Real.exp ((q'.x - q.x) / 2) *
        q.ℓ * q'.ℓ ≤
      (q.m * q.b) * (q'.m * q'.b) * Real.exp ((q'.x - q.x) / 2) *
        (1 - Real.exp (-q.ℓ)) * q'.ℓ := by
  have hcc : (0 : ℝ) ≤ (q.m * q'.m * q.b * q'.b) *
      Real.exp ((q'.x - q.x) / 2) :=
    mul_nonneg (cc_nonneg q q') (Real.exp_pos _).le
  have h1 : (q.ℓ / 2) * q'.ℓ ≤ (1 - Real.exp (-q.ℓ)) * q'.ℓ :=
    mul_le_mul_of_nonneg_right
      (one_sub_exp_ge q.pos (by linarith only [q.short])) q'.pos.le
  have h2 := mul_le_mul_of_nonneg_left h1 hcc
  calc (1 / 2) * (q.m * q'.m * q.b * q'.b) *
        Real.exp ((q'.x - q.x) / 2) * q.ℓ * q'.ℓ
      = ((q.m * q'.m * q.b * q'.b) * Real.exp ((q'.x - q.x) / 2)) *
          ((q.ℓ / 2) * q'.ℓ) := by ring
    _ ≤ ((q.m * q'.m * q.b * q'.b) * Real.exp ((q'.x - q.x) / 2)) *
          ((1 - Real.exp (-q.ℓ)) * q'.ℓ) := h2
    _ = (q.m * q.b) * (q'.m * q'.b) * Real.exp ((q'.x - q.x) / 2) *
          (1 - Real.exp (-q.ℓ)) * q'.ℓ := by ring

lemma min_sq_le (q q' : Strip) :
    (min q.ℓ q'.ℓ) ^ 2 ≤ q.ℓ * q'.ℓ := by
  have h := mul_le_mul (min_le_left q.ℓ q'.ℓ) (min_le_right q.ℓ q'.ℓ)
    (le_min q.pos.le q'.pos.le) q.pos.le
  nlinarith only [h]

lemma partition {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} (R : Tracks S θ)
    (L : Layout I E) (χ : Color) :
    L.reward R χ = ∑ j, ∑ k, (∑ a ∈ Finset.univ.filter
        (fun a => (L.step a).low = j ∧ (L.step a).high = k),
        (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) := by
  classical
  unfold Layout.reward
  calc (∑ a, (L.slot (L.step a).low).reward (L.slot (L.step a).high)
          L.d R χ (L.step a).q)
      = ∑ jk ∈ (Finset.univ : Finset (I × Bool)) ×ˢ
            (Finset.univ : Finset (I × Bool)),
          ∑ a ∈ Finset.univ.filter
              (fun a => ((L.step a).low, (L.step a).high) = jk),
            (L.slot (L.step a).low).reward (L.slot (L.step a).high)
              L.d R χ (L.step a).q :=
        (Finset.sum_fiberwise_of_maps_to
          (g := fun a => ((L.step a).low, (L.step a).high))
          (fun a _ => Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
          (fun a => (L.slot (L.step a).low).reward
            (L.slot (L.step a).high) L.d R χ (L.step a).q)).symm
    _ = ∑ j, ∑ k, (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr ?_ fun a ha => ?_
        · refine Finset.filter_congr fun a _ => ?_
          constructor
          · intro h1
            exact ⟨(Prod.ext_iff.mp h1).1, (Prod.ext_iff.mp h1).2⟩
          · rintro ⟨h1, h2⟩
            exact Prod.ext h1 h2
        · rw [Finset.mem_filter] at ha
          rw [ha.2.1, ha.2.2]

end ClosureHwAggregateFactorCoverAux

open ClosureHwAggregateFactorCoverAux in
theorem Conjectures.Bsd.ClosureHwAggregateFactorCover : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 2 * C * (∑ j, ((L.slot j).m * (L.slot j).b * Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) * (∑ k, ((L.slot k).m * (L.slot k).b * Real.exp ((L.slot k).x / 2))) ∧ L.reward R χ ≤ 2 * C * (∑ j, ((L.slot j).m * (L.slot j).b * Real.exp (-(L.slot j).x / 2))) * (∑ k, ((L.slot k).m * (L.slot k).b * Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ) ∧ (1 / 2) * (∑ j, ((L.slot j).m * (L.slot j).b * Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) * (∑ k, ((L.slot k).m * (L.slot k).b * Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ) ≤ L.cover ∧ (∀ T : ℝ, 0 ≤ T → (∑ k, ((L.slot k).m * (L.slot k).b * Real.exp ((L.slot k).x / 2))) ≤ T * (∑ k, ((L.slot k).m * (L.slot k).b * Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ) → L.reward R χ ≤ 4 * C * T * L.cover) ∧ (∀ T : ℝ, 0 ≤ T → (∑ j, ((L.slot j).m * (L.slot j).b * Real.exp (-(L.slot j).x / 2))) ≤ T * (∑ j, ((L.slot j).m * (L.slot j).b * Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) → L.reward R χ ≤ 4 * C * T * L.cover) := by
  intro S hKF
  obtain ⟨C, hC, hpatch⟩ := hKF.patch_mass
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hfiber⟩ :=
    Conjectures.Bsd.ClosureHwMeetTrapezoidFiber.2 S θ
  refine ⟨R, hgauss, ?_⟩
  intro I E _ _ _ L hL χ
  classical
  -- cover cross-term sum
  obtain ⟨Cp, Cz, -, -, nPS, hPS⟩ :=
    Conjectures.Bsd.ClosureHwPairSumCoverCross S hKF
  obtain ⟨Rps, -, hps⟩ := hPS θ
  have hcover_eq : L.cover = ∑ j, ∑ k,
      (((L.slot j).m * (L.slot j).b) * ((L.slot k).m * (L.slot k).b) *
        Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
        (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ) :=
    (hps L hL χ).2.2.2.2.1
  have ham_pos : ∀ j : I × Bool, (0 : ℝ) <
      (L.slot j).m * (L.slot j).b * Real.exp (-(L.slot j).x / 2) := by
    intro j
    have hb : (0 : ℝ) < (L.slot j).b := by
      linarith only [strip_b_ge (L.slot j)]
    exact mul_pos (mul_pos (L.slot j).weight hb) (Real.exp_pos _)
  have hap_pos : ∀ k : I × Bool, (0 : ℝ) <
      (L.slot k).m * (L.slot k).b * Real.exp ((L.slot k).x / 2) := by
    intro k
    have hb : (0 : ℝ) < (L.slot k).b := by
      linarith only [strip_b_ge (L.slot k)]
    exact mul_pos (mul_pos (L.slot k).weight hb) (Real.exp_pos _)
  have hid : ∀ j k : I × Bool,
      ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
          Real.exp (((L.slot k).x - (L.slot j).x) / 2) =
        ((L.slot j).m * (L.slot j).b * Real.exp (-(L.slot j).x / 2)) *
          ((L.slot k).m * (L.slot k).b * Real.exp ((L.slot k).x / 2)) := by
    intro j k
    have hexp : Real.exp (((L.slot k).x - (L.slot j).x) / 2) =
        Real.exp (-(L.slot j).x / 2) * Real.exp ((L.slot k).x / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have hpair : ∀ j k : I × Bool,
      (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
          min (L.slot j).ℓ (L.slot k).ℓ *
          Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by
    intro j k
    have htrap := trap_patch_bound hpatch L hL j k
    have hfib0 := (hfiber L hL χ j k).2.2.1
    have hcc := cc_nonneg (L.slot j) (L.slot k)
    have htrap0 := trap_nonneg L j k
    have hstep1 := hfib0.trans (mul_le_mul_of_nonneg_right
      (coeff_absorb (L.slot j) (L.slot k)) htrap0)
    have hstep2 := mul_le_mul_of_nonneg_left htrap
      (show (0 : ℝ) ≤ 2 * ((L.slot j).m * (L.slot k).m * (L.slot j).b *
        (L.slot k).b) from mul_nonneg (by norm_num) hcc)
    refine hstep1.trans ?_
    calc (2 * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b)) *
          (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            weight (L.step a).q *
              (MeasureTheory.volume
                ((L.slot j).meet (L.slot k) (L.step a).q)).toReal)
        ≤ (2 * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b)) *
            (C * min (L.slot j).ℓ (L.slot k).ℓ *
              Real.exp (((L.slot k).x - (L.slot j).x) / 2)) := hstep2
      _ = 2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
            min (L.slot j).ℓ (L.slot k).ℓ *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by ring
  have hbound1 : ∀ j k : I × Bool,
      (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        2 * C * (((L.slot j).m * (L.slot j).b *
            Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) *
          ((L.slot k).m * (L.slot k).b * Real.exp ((L.slot k).x / 2)) := by
    intro j k
    refine (hpair j k).trans ?_
    have hcoef : (0 : ℝ) ≤ 2 * C *
        (((L.slot j).m * (L.slot j).b * Real.exp (-(L.slot j).x / 2)) *
          ((L.slot k).m * (L.slot k).b * Real.exp ((L.slot k).x / 2))) :=
      mul_nonneg (mul_nonneg (by norm_num) hC.le)
        (mul_nonneg (ham_pos j).le (hap_pos k).le)
    have h1 := mul_le_mul_of_nonneg_left
      (min_le_left (L.slot j).ℓ (L.slot k).ℓ) hcoef
    calc 2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
            min (L.slot j).ℓ (L.slot k).ℓ *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2)
        = (2 * C * (((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) *
            ((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)))) *
            min (L.slot j).ℓ (L.slot k).ℓ := by
          rw [← hid j k]; ring
      _ ≤ (2 * C * (((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) *
            ((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)))) * (L.slot j).ℓ := h1
      _ = 2 * C * (((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) *
            ((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)) := by ring
  have hbound2 : ∀ j k : I × Bool,
      (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        2 * C * ((L.slot j).m * (L.slot j).b *
            Real.exp (-(L.slot j).x / 2)) *
          (((L.slot k).m * (L.slot k).b *
            Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ) := by
    intro j k
    refine (hpair j k).trans ?_
    have hcoef : (0 : ℝ) ≤ 2 * C *
        (((L.slot j).m * (L.slot j).b * Real.exp (-(L.slot j).x / 2)) *
          ((L.slot k).m * (L.slot k).b * Real.exp ((L.slot k).x / 2))) :=
      mul_nonneg (mul_nonneg (by norm_num) hC.le)
        (mul_nonneg (ham_pos j).le (hap_pos k).le)
    have h1 := mul_le_mul_of_nonneg_left
      (min_le_right (L.slot j).ℓ (L.slot k).ℓ) hcoef
    calc 2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
            min (L.slot j).ℓ (L.slot k).ℓ *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2)
        = (2 * C * (((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) *
            ((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)))) *
            min (L.slot j).ℓ (L.slot k).ℓ := by
          rw [← hid j k]; ring
      _ ≤ (2 * C * (((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) *
            ((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)))) * (L.slot k).ℓ := h1
      _ = 2 * C * ((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) *
            (((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ) := by ring
  have hreward1 : L.reward R χ ≤
      2 * C * (∑ j, ((L.slot j).m * (L.slot j).b *
          Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) *
        (∑ k, (L.slot k).m * (L.slot k).b * Real.exp ((L.slot k).x / 2)) := by
    calc L.reward R χ
        = ∑ j, ∑ k, (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) :=
          partition R L χ
      _ ≤ ∑ j, ∑ k, 2 * C * (((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) *
            ((L.slot k).m * (L.slot k).b * Real.exp ((L.slot k).x / 2)) :=
          Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => hbound1 j k
      _ = 2 * C * (∑ j, ((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) *
            (∑ k, (L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)) := by
          rw [← Finset.sum_mul_sum, ← Finset.mul_sum]
  have hreward2 : L.reward R χ ≤
      2 * C * (∑ j, (L.slot j).m * (L.slot j).b *
          Real.exp (-(L.slot j).x / 2)) *
        (∑ k, ((L.slot k).m * (L.slot k).b *
          Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ) := by
    calc L.reward R χ
        = ∑ j, ∑ k, (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) :=
          partition R L χ
      _ ≤ ∑ j, ∑ k, 2 * C * ((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) *
            (((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ) :=
          Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => hbound2 j k
      _ = 2 * C * (∑ j, (L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) *
            (∑ k, ((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ) := by
          rw [← Finset.sum_mul_sum, ← Finset.mul_sum]
  have hcover_lower : (1 / 2) * (∑ j, ((L.slot j).m * (L.slot j).b *
          Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) *
        (∑ k, ((L.slot k).m * (L.slot k).b *
          Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ) ≤ L.cover := by
    calc (1 / 2) * (∑ j, ((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) *
            (∑ k, ((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ)
        = ∑ j, ∑ k, (1 / 2) * (((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) *
            (((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ) := by
          rw [← Finset.sum_mul_sum, ← Finset.mul_sum]
      _ ≤ ∑ j, ∑ k, (((L.slot j).m * (L.slot j).b) *
              ((L.slot k).m * (L.slot k).b) *
              Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
              (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ) := by
          refine Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => ?_
          have hcross := cross_ge (L.slot j) (L.slot k)
          have heq : (1 / 2) * (((L.slot j).m * (L.slot j).b *
                  Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) *
                (((L.slot k).m * (L.slot k).b *
                  Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ) =
              (1 / 2) * ((L.slot j).m * (L.slot k).m * (L.slot j).b *
                  (L.slot k).b) *
                Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
                (L.slot j).ℓ * (L.slot k).ℓ := by
            linear_combination
              -(1 / 2 * (L.slot j).ℓ * (L.slot k).ℓ) * (hid j k)
          rw [heq]
          exact hcross
      _ = L.cover := hcover_eq.symm
  have hsaml_nonneg : (0 : ℝ) ≤ ∑ j, ((L.slot j).m * (L.slot j).b *
      Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (ham_pos j).le (L.slot j).pos.le
  have hsapl_nonneg : (0 : ℝ) ≤ ∑ k, ((L.slot k).m * (L.slot k).b *
      Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ :=
    Finset.sum_nonneg fun k _ =>
      mul_nonneg (hap_pos k).le (L.slot k).pos.le
  refine ⟨hreward1, hreward2, hcover_lower, ?_, ?_⟩
  · intro T hT havg
    have hcoef : (0 : ℝ) ≤ 2 * C * (∑ j, ((L.slot j).m * (L.slot j).b *
        Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) :=
      mul_nonneg (mul_nonneg (by norm_num) hC.le) hsaml_nonneg
    have h1 := mul_le_mul_of_nonneg_left havg hcoef
    have hcoef2 : (0 : ℝ) ≤ 4 * C * T :=
      mul_nonneg (mul_nonneg (by norm_num) hC.le) hT
    have h2 := mul_le_mul_of_nonneg_left hcover_lower hcoef2
    refine hreward1.trans ?_
    calc 2 * C * (∑ j, ((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) *
            (∑ k, (L.slot k).m * (L.slot k).b * Real.exp ((L.slot k).x / 2))
        ≤ (2 * C * (∑ j, ((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ)) *
            (T * ∑ k, ((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ) := h1
      _ = (4 * C * T) * ((1 / 2) * (∑ j, ((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) *
            (∑ k, ((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ)) := by ring
      _ ≤ (4 * C * T) * L.cover := h2
      _ = 4 * C * T * L.cover := by ring
  · intro T hT havg
    have hcoef : (0 : ℝ) ≤ 2 * C * (∑ k, ((L.slot k).m * (L.slot k).b *
        Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ) :=
      mul_nonneg (mul_nonneg (by norm_num) hC.le) hsapl_nonneg
    have h1 : (2 * C * (∑ k, ((L.slot k).m * (L.slot k).b *
            Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ)) *
          (∑ j, (L.slot j).m * (L.slot j).b * Real.exp (-(L.slot j).x / 2)) ≤
        (2 * C * (∑ k, ((L.slot k).m * (L.slot k).b *
            Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ)) *
          (T * ∑ j, ((L.slot j).m * (L.slot j).b *
            Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) :=
      mul_le_mul_of_nonneg_left havg hcoef
    have hcoef2 : (0 : ℝ) ≤ 4 * C * T :=
      mul_nonneg (mul_nonneg (by norm_num) hC.le) hT
    have h2 := mul_le_mul_of_nonneg_left hcover_lower hcoef2
    refine hreward2.trans ?_
    calc 2 * C * (∑ j, (L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) *
            (∑ k, ((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ)
        = (2 * C * (∑ k, ((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ)) *
            (∑ j, (L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) := by ring
      _ ≤ (2 * C * (∑ k, ((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ)) *
            (T * ∑ j, ((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) := h1
      _ = (4 * C * T) * ((1 / 2) * (∑ j, ((L.slot j).m * (L.slot j).b *
              Real.exp (-(L.slot j).x / 2)) * (L.slot j).ℓ) *
            (∑ k, ((L.slot k).m * (L.slot k).b *
              Real.exp ((L.slot k).x / 2)) * (L.slot k).ℓ)) := by ring
      _ ≤ (4 * C * T) * L.cover := h2
      _ = 4 * C * T * L.cover := by ring
