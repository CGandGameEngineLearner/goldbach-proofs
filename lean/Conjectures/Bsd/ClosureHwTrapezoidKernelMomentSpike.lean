import Mathlib
import Conjectures.Bsd.ClosureHwMeetTrapezoidFiber

/- Tent-kernel moment decomposition of the trapezoid sum for the
two-color scalar bound behind `ClutchGameSupply`.  The trapezoid sum is
bounded by the tent kernel main term plus polynomial error and by the
patch bound, a single prime spike decays exponentially, and the moment
main-coefficient gap is isolated as fixed `tentMoment` against
`ell_j * ell_k`.  The ell-dependent main term itself is not claimed. -/


noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly

namespace ClosureHwTrapezoidKernelMomentSpikeAux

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

end ClosureHwTrapezoidKernelMomentSpikeAux

open ClosureHwTrapezoidKernelMomentSpikeAux in
theorem Conjectures.Bsd.ClosureHwTrapezoidKernelMomentSpike :
    ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C Cz : ℝ, 0 < C ∧ 0 < Cz ∧ ∃ n : ℕ, ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color) (j k : I × Bool), (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ≤ C * (min (L.slot j).ℓ (L.slot k).ℓ) * Real.exp (((L.slot k).x - (L.slot j).x) / 2) ∧ (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ≤ Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) ∧ Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) = Conjectures.Bsd.SeedTests.Window.tentMoment * (Real.exp (((L.slot k).x - (L.slot j).x) / 2) + Real.exp (-((L.slot k).x - (L.slot j).x) / 2)) + Conjectures.Bsd.SeedTests.Window.Z S ((L.slot k).x - (L.slot j).x) ∧ (0 ≤ ((L.slot k).x - (L.slot j).x) → (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ≤ Conjectures.Bsd.SeedTests.Window.tentMoment * Real.exp (((L.slot k).x - (L.slot j).x) / 2) + (Conjectures.Bsd.SeedTests.Window.tentMoment + Cz) * (1 + ((L.slot k).x - (L.slot j).x)) ^ n) ∧ (0 ≤ ((L.slot k).x - (L.slot j).x) → (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ^ 2 ≤ (C * (min (L.slot j).ℓ (L.slot k).ℓ) * Real.exp (((L.slot k).x - (L.slot j).x) / 2)) * (Conjectures.Bsd.SeedTests.Window.tentMoment * Real.exp (((L.slot k).x - (L.slot j).x) / 2) + (Conjectures.Bsd.SeedTests.Window.tentMoment + Cz) * (1 + ((L.slot k).x - (L.slot j).x)) ^ n)) ∧ (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤ 2 * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) * (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ∧ (∀ a : E, (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal ≤ Real.sqrt ((min (L.slot j).ℓ (L.slot k).ℓ) * Conjectures.Bsd.SeedTests.Window.tent (((L.slot k).x - (L.slot j).x) - Conjectures.Bsd.SeedTests.Window.shift (L.step a).q))) ∧ (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ≤ Real.sqrt (min (L.slot j).ℓ (L.slot k).ℓ) * (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * Real.sqrt (Conjectures.Bsd.SeedTests.Window.tent (((L.slot k).x - (L.slot j).x) - Conjectures.Bsd.SeedTests.Window.shift (L.step a).q))) ∧ (0 ≤ ((L.slot k).x - (L.slot j).x) → ∀ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal ≤ (min (L.slot j).ℓ (L.slot k).ℓ) * (((L.slot k).x - (L.slot j).x) + 1 / 10) * Real.exp (-(((L.slot k).x - (L.slot j).x) - 1 / 10) / 2)) ∧ (0 ≤ ((L.slot k).x - (L.slot j).x) → ∀ A : ℝ, Conjectures.Bsd.SeedTests.Window.tentMoment ≤ A * (L.slot j).ℓ * (L.slot k).ℓ → (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), Conjectures.Bsd.SeedTests.Window.weight (L.step a).q * (MeasureTheory.volume ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ≤ A * (L.slot j).ℓ * (L.slot k).ℓ * Real.exp (((L.slot k).x - (L.slot j).x) / 2) + (Conjectures.Bsd.SeedTests.Window.tentMoment + Cz) * (1 + ((L.slot k).x - (L.slot j).x)) ^ n) := by
  intro S hKF
  obtain ⟨C, hC, hpatch⟩ := hKF.patch_mass
  obtain ⟨Cz, n, hCz, hpoly⟩ := hKF.poly_Z
  refine ⟨C, Cz, hC, hCz, n, fun θ => ?_⟩
  obtain ⟨R, hgauss, hfiber⟩ :=
    Conjectures.Bsd.ClosureHwMeetTrapezoidFiber.2 S θ
  refine ⟨R, hgauss, ?_⟩
  intro I E _ _ _ L hL χ j k
  have htrap_patch := trap_patch_bound hpatch L hL j k
  have htrap_kernel := (hfiber L hL χ j k).2.2.2.1
  have htrap0 := trap_nonneg L j k
  have hcc := cc_nonneg (L.slot j) (L.slot k)
  have hmin_nonneg : (0 : ℝ) ≤ min (L.slot j).ℓ (L.slot k).ℓ :=
    le_min (L.slot j).pos.le (L.slot k).pos.le
  have htm_nonneg : (0 : ℝ) ≤ tentMoment := by
    unfold tentMoment
    apply mul_nonneg <;>
      apply MeasureTheory.integral_nonneg_of_ae <;>
      filter_upwards with x <;> exact (Real.exp_pos _).le
  have hkernel_eq : kernel S (fun _ => 1) ((L.slot k).x - (L.slot j).x) =
      tentMoment * (Real.exp (((L.slot k).x - (L.slot j).x) / 2) +
        Real.exp (-((L.slot k).x - (L.slot j).x) / 2)) +
        Z S ((L.slot k).x - (L.slot j).x) := by
    unfold Z
    ring
  have hmoment : 0 ≤ (L.slot k).x - (L.slot j).x →
      (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          weight (L.step a).q *
            (MeasureTheory.volume
              ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ≤
        tentMoment * Real.exp (((L.slot k).x - (L.slot j).x) / 2) +
          (tentMoment + Cz) * (1 + ((L.slot k).x - (L.slot j).x)) ^ n := by
    intro hD
    have hZ : Z S ((L.slot k).x - (L.slot j).x) ≤
        Cz * (1 + ((L.slot k).x - (L.slot j).x)) ^ n :=
      le_trans (le_abs_self _) (hpoly _ hD)
    have hexp_le : Real.exp (-((L.slot k).x - (L.slot j).x) / 2) ≤
        (1 + ((L.slot k).x - (L.slot j).x)) ^ n := by
      calc Real.exp (-((L.slot k).x - (L.slot j).x) / 2)
            ≤ Real.exp 0 :=
              Real.exp_le_exp.mpr (by linarith only [hD])
          _ = 1 := Real.exp_zero
          _ = 1 ^ n := (one_pow n).symm
          _ ≤ (1 + ((L.slot k).x - (L.slot j).x)) ^ n :=
              pow_le_pow_left₀ (by norm_num) (by linarith only [hD]) n
    have htm_exp : tentMoment *
          Real.exp (-((L.slot k).x - (L.slot j).x) / 2) ≤
        tentMoment * (1 + ((L.slot k).x - (L.slot j).x)) ^ n :=
      mul_le_mul_of_nonneg_left hexp_le htm_nonneg
    refine htrap_kernel.trans ?_
    rw [hkernel_eq]
    linarith only [hZ, htm_exp]
  have hsquare : 0 ≤ (L.slot k).x - (L.slot j).x →
      (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          weight (L.step a).q *
            (MeasureTheory.volume
              ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ^ 2 ≤
        (C * min (L.slot j).ℓ (L.slot k).ℓ *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2)) *
          (tentMoment * Real.exp (((L.slot k).x - (L.slot j).x) / 2) +
            (tentMoment + Cz) * (1 + ((L.slot k).x - (L.slot j).x)) ^ n) := by
    intro hD
    have hU_nonneg : (0 : ℝ) ≤ C * min (L.slot j).ℓ (L.slot k).ℓ *
        Real.exp (((L.slot k).x - (L.slot j).x) / 2) :=
      mul_nonneg (mul_nonneg hC.le hmin_nonneg) (Real.exp_pos _).le
    rw [pow_two]
    exact mul_le_mul htrap_patch (hmoment hD) htrap0 hU_nonneg
  have hfiber_le : (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        2 * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
          (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            weight (L.step a).q *
              (MeasureTheory.volume
                ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) :=
    (hfiber L hL χ j k).2.2.1.trans
      (mul_le_mul_of_nonneg_right (coeff_absorb (L.slot j) (L.slot k))
        htrap0)
  have hvol_sqrt : ∀ a : E,
      (MeasureTheory.volume
          ((L.slot j).meet (L.slot k) (L.step a).q)).toReal ≤
        Real.sqrt (min (L.slot j).ℓ (L.slot k).ℓ *
          tent (((L.slot k).x - (L.slot j).x) - shift (L.step a).q)) := by
    intro a
    have hvol_min := (Conjectures.Bsd.ClosureHwMeetTrapezoidFiber.1
      (L.slot j) (L.slot k) (L.step a).q).2.1
    have hvol_tent := (Conjectures.Bsd.ClosureHwMeetTrapezoidFiber.1
      (L.slot j) (L.slot k) (L.step a).q).2.2.1
    apply Real.le_sqrt_of_sq_le
    rw [pow_two]
    exact mul_le_mul hvol_min hvol_tent ENNReal.toReal_nonneg hmin_nonneg
  have htrap_sqrt : (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          weight (L.step a).q *
            (MeasureTheory.volume
              ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ≤
        Real.sqrt (min (L.slot j).ℓ (L.slot k).ℓ) *
          (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            weight (L.step a).q *
              Real.sqrt (tent (((L.slot k).x - (L.slot j).x) -
                shift (L.step a).q))) := by
    calc (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            weight (L.step a).q *
              (MeasureTheory.volume
                ((L.slot j).meet (L.slot k) (L.step a).q)).toReal)
        ≤ ∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            Real.sqrt (min (L.slot j).ℓ (L.slot k).ℓ) *
              (weight (L.step a).q *
                Real.sqrt (tent (((L.slot k).x - (L.slot j).x) -
                  shift (L.step a).q))) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1 := mul_le_mul_of_nonneg_left (hvol_sqrt a)
            (weight_pos (L.step a).q).le
          refine h1.trans_eq ?_
          rw [Real.sqrt_mul hmin_nonneg]
          ring
      _ = Real.sqrt (min (L.slot j).ℓ (L.slot k).ℓ) *
            (∑ a ∈ Finset.univ.filter
              (fun a => (L.step a).low = j ∧ (L.step a).high = k),
              weight (L.step a).q *
                Real.sqrt (tent (((L.slot k).x - (L.slot j).x) -
                  shift (L.step a).q))) := by
          rw [Finset.mul_sum]
  have hspike : 0 ≤ (L.slot k).x - (L.slot j).x →
      ∀ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
        weight (L.step a).q *
            (MeasureTheory.volume
              ((L.slot j).meet (L.slot k) (L.step a).q)).toReal ≤
          min (L.slot j).ℓ (L.slot k).ℓ *
            (((L.slot k).x - (L.slot j).x) + 1 / 10) *
            Real.exp (-(((L.slot k).x - (L.slot j).x) - 1 / 10) / 2) := by
    intro hD a _
    have hvol_min := (Conjectures.Bsd.ClosureHwMeetTrapezoidFiber.1
      (L.slot j) (L.slot k) (L.step a).q).2.1
    have hRHS_nonneg : (0 : ℝ) ≤ min (L.slot j).ℓ (L.slot k).ℓ *
        (((L.slot k).x - (L.slot j).x) + 1 / 10) *
        Real.exp (-(((L.slot k).x - (L.slot j).x) - 1 / 10) / 2) :=
      mul_nonneg (mul_nonneg hmin_nonneg (by linarith only [hD]))
        (Real.exp_pos _).le
    by_cases hvol : (MeasureTheory.volume
        ((L.slot j).meet (L.slot k) (L.step a).q)).toReal = 0
    · rw [hvol, mul_zero]
      exact hRHS_nonneg
    · have hvol_pos : 0 < (MeasureTheory.volume
          ((L.slot j).meet (L.slot k) (L.step a).q)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hvol)
      have hsupp := (Conjectures.Bsd.ClosureHwMeetTrapezoidFiber.1
        (L.slot j) (L.slot k) (L.step a).q).2.2.2.1 hvol_pos
      have hshift_hi : shift (L.step a).q ≤
          ((L.slot k).x - (L.slot j).x) + 1 / 10 := by
        linarith only [hsupp.1, (L.slot k).short]
      have hshift_lo : ((L.slot k).x - (L.slot j).x) - 1 / 10 ≤
          shift (L.step a).q := by
        linarith only [hsupp.2, (L.slot j).short]
      have hlogp_le : logp (L.step a).q.1 ≤
          ((L.slot k).x - (L.slot j).x) + 1 / 10 :=
        le_trans (logp_le_shift (L.step a).q) hshift_hi
      have hexp_le : Real.exp (-shift (L.step a).q / 2) ≤
          Real.exp (-(((L.slot k).x - (L.slot j).x) - 1 / 10) / 2) :=
        Real.exp_le_exp.mpr (by linarith only [hshift_lo])
      have hweight_le : weight (L.step a).q ≤
          (((L.slot k).x - (L.slot j).x) + 1 / 10) *
            Real.exp (-(((L.slot k).x - (L.slot j).x) - 1 / 10) / 2) := by
        unfold weight
        exact mul_le_mul hlogp_le hexp_le (Real.exp_pos _).le
          (by linarith only [hD])
      have h1 := mul_le_mul_of_nonneg_left hvol_min
        (weight_pos (L.step a).q).le
      have h2 := mul_le_mul_of_nonneg_right hweight_le hmin_nonneg
      refine h1.trans ?_
      calc weight (L.step a).q * min (L.slot j).ℓ (L.slot k).ℓ
          ≤ ((((L.slot k).x - (L.slot j).x) + 1 / 10) *
              Real.exp (-(((L.slot k).x - (L.slot j).x) - 1 / 10) / 2)) *
              min (L.slot j).ℓ (L.slot k).ℓ := h2
        _ = min (L.slot j).ℓ (L.slot k).ℓ *
              (((L.slot k).x - (L.slot j).x) + 1 / 10) *
              Real.exp (-(((L.slot k).x - (L.slot j).x) - 1 / 10) / 2) := by
            ring
  have hcoeff_gap : 0 ≤ (L.slot k).x - (L.slot j).x → ∀ A : ℝ,
      tentMoment ≤ A * (L.slot j).ℓ * (L.slot k).ℓ →
      (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          weight (L.step a).q *
            (MeasureTheory.volume
              ((L.slot j).meet (L.slot k) (L.step a).q)).toReal) ≤
        A * (L.slot j).ℓ * (L.slot k).ℓ *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) +
          (tentMoment + Cz) * (1 + ((L.slot k).x - (L.slot j).x)) ^ n := by
    intro hD A hA
    have h1 := mul_le_mul_of_nonneg_right hA
      (Real.exp_pos (((L.slot k).x - (L.slot j).x) / 2)).le
    have h2 := hmoment hD
    linarith only [h1, h2]
  exact ⟨htrap_patch, htrap_kernel, hkernel_eq, hmoment, hsquare,
    hfiber_le, hvol_sqrt, htrap_sqrt, hspike, hcoeff_gap⟩
