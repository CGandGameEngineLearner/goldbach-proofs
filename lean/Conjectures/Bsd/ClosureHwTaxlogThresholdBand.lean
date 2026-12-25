import Mathlib
import Conjectures.Bsd.ClosureHwMeetTrapezoidFiber
import Conjectures.Bsd.ClosureHwBlemishExactCostCover

/- taxLog threshold band merge for the two-color scalar bound behind
`ClutchGameSupply`.  Below the taxLog threshold diag absorbs the fiber
reward and the moment polynomial error with constants independent of the
slot separation; the remaining region is large separation with both
`ell` small.  The moment bound itself is not claimed. -/


noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwTaxlogThresholdBandAux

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


lemma diag_exact (q : Strip) (d : Recipe) :
    q.diag d = q.ℓ * (q.b * q.m) ^ 2 * q.taxLog d := by
  unfold Strip.diag
  ring

lemma tax_ge_log (q : Strip) (d : Recipe) :
    Real.log (2 / q.ℓ) ≤ q.taxLog d := by
  unfold Strip.taxLog
  apply Real.log_le_log (div_pos (by norm_num) q.pos)
  rw [div_le_div_iff₀ q.pos (mul_pos d.jitter q.pos)]
  have hηn : d.η ≤ (d.N : ℝ) := by linarith only [d.small, d.casts]
  have h := mul_le_mul_of_nonneg_right hηn q.pos.le
  nlinarith only [h]

lemma log20_pos : (0 : ℝ) < Real.log 20 :=
  Real.log_pos (by norm_num)

lemma tax_ge_log20 (q : Strip) (d : Recipe) :
    Real.log 20 ≤ q.taxLog d := by
  refine le_trans ?_ (tax_ge_log q d)
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ q.pos]
  linarith only [q.short]

lemma blemish_lower (q : Strip) (d : Recipe) :
    32 * Real.log 20 * (q.m * q.b) ^ 2 * q.ℓ ≤ blemish q := by
  have hexact := (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1 q d).1
  have h1 : q.ℓ / 2 ≤ 1 - Real.exp (-q.ℓ) :=
    one_sub_exp_ge q.pos (by linarith only [q.short])
  have h2 : Real.log 20 ≤ Real.log (2 / q.ℓ) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ q.pos]
    linarith only [q.short]
  have hcoef : (0 : ℝ) ≤ 64 * (q.m * q.b) ^ 2 := by positivity
  have hprod : (q.ℓ / 2) * Real.log 20 ≤
      (1 - Real.exp (-q.ℓ)) * Real.log (2 / q.ℓ) :=
    mul_le_mul h1 h2 log20_pos.le (by linarith only [h1, q.pos])
  calc 32 * Real.log 20 * (q.m * q.b) ^ 2 * q.ℓ
      = (64 * (q.m * q.b) ^ 2) * ((q.ℓ / 2) * Real.log 20) := by ring
    _ ≤ (64 * (q.m * q.b) ^ 2) *
          ((1 - Real.exp (-q.ℓ)) * Real.log (2 / q.ℓ)) :=
        mul_le_mul_of_nonneg_left hprod hcoef
    _ = blemish q := by rw [hexact]; ring

lemma sqrt_blemish_ge (q q' : Strip) (d : Recipe) :
    32 * Real.log 20 * (q.m * q'.m * q.b * q'.b) * min q.ℓ q'.ℓ ≤
      Real.sqrt (blemish q * blemish q') := by
  have hcc := cc_nonneg q q'
  have hmin : (0 : ℝ) ≤ min q.ℓ q'.ℓ := le_min q.pos.le q'.pos.le
  have hleft_nonneg : (0 : ℝ) ≤
      32 * Real.log 20 * (q.m * q'.m * q.b * q'.b) * min q.ℓ q'.ℓ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) log20_pos.le) hcc) hmin
  refine Real.le_sqrt_of_sq_le ?_
  have hlow := blemish_lower q d
  have hlow' := blemish_lower q' d
  have hlow_nonneg : (0 : ℝ) ≤ 32 * Real.log 20 * (q.m * q.b) ^ 2 * q.ℓ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) log20_pos.le)
      (sq_nonneg _)) q.pos.le
  have hlow'_nonneg : (0 : ℝ) ≤
      32 * Real.log 20 * (q'.m * q'.b) ^ 2 * q'.ℓ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) log20_pos.le)
      (sq_nonneg _)) q'.pos.le
  have hprod := mul_le_mul hlow hlow' hlow'_nonneg
    (le_trans hlow_nonneg hlow)
  have hminsq := min_sq_le q q'
  have hfactor : (0 : ℝ) ≤ (32 * Real.log 20) ^ 2 *
      (q.m * q'.m * q.b * q'.b) ^ 2 := by positivity
  have hstep := mul_le_mul_of_nonneg_left hminsq hfactor
  calc (32 * Real.log 20 * (q.m * q'.m * q.b * q'.b) * min q.ℓ q'.ℓ) ^ 2
      = ((32 * Real.log 20) ^ 2 * (q.m * q'.m * q.b * q'.b) ^ 2) *
          (min q.ℓ q'.ℓ) ^ 2 := by ring
    _ ≤ ((32 * Real.log 20) ^ 2 * (q.m * q'.m * q.b * q'.b) ^ 2) *
          (q.ℓ * q'.ℓ) := hstep
    _ = (32 * Real.log 20 * (q.m * q.b) ^ 2 * q.ℓ) *
          (32 * Real.log 20 * (q'.m * q'.b) ^ 2 * q'.ℓ) := by ring
    _ ≤ blemish q * blemish q' := hprod

lemma sqrt_diag_ge (q q' : Strip) (d : Recipe) :
    (q.m * q'.m * q.b * q'.b) * min q.ℓ q'.ℓ *
        Real.sqrt (q.taxLog d * q'.taxLog d) ≤
      Real.sqrt (q.diag d * q'.diag d) := by
  have hcc := cc_nonneg q q'
  have hmin : (0 : ℝ) ≤ min q.ℓ q'.ℓ := le_min q.pos.le q'.pos.le
  have htax : (0 : ℝ) ≤ q.taxLog d :=
    le_trans log20_pos.le (tax_ge_log20 q d)
  have htax' : (0 : ℝ) ≤ q'.taxLog d :=
    le_trans log20_pos.le (tax_ge_log20 q' d)
  have hleft_nonneg : (0 : ℝ) ≤ (q.m * q'.m * q.b * q'.b) *
      min q.ℓ q'.ℓ * Real.sqrt (q.taxLog d * q'.taxLog d) :=
    mul_nonneg (mul_nonneg hcc hmin) (Real.sqrt_nonneg _)
  refine Real.le_sqrt_of_sq_le ?_
  have hminsq := min_sq_le q q'
  have hfactor : (0 : ℝ) ≤ (q.m * q'.m * q.b * q'.b) ^ 2 *
      (q.taxLog d * q'.taxLog d) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg htax htax')
  have hstep := mul_le_mul_of_nonneg_left hminsq hfactor
  calc ((q.m * q'.m * q.b * q'.b) * min q.ℓ q'.ℓ *
        Real.sqrt (q.taxLog d * q'.taxLog d)) ^ 2
      = ((q.m * q'.m * q.b * q'.b) ^ 2 *
          (q.taxLog d * q'.taxLog d)) * (min q.ℓ q'.ℓ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg htax htax')]
        ring
    _ ≤ ((q.m * q'.m * q.b * q'.b) ^ 2 *
          (q.taxLog d * q'.taxLog d)) * (q.ℓ * q'.ℓ) := hstep
    _ = q.diag d * q'.diag d := by
        rw [diag_exact q d, diag_exact q' d]; ring

end ClosureHwTaxlogThresholdBandAux

open ClosureHwTaxlogThresholdBandAux in
theorem Conjectures.Bsd.ClosureHwTaxlogThresholdBand : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color) (j k : I × Bool), (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤ 2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) * (min (L.slot j).ℓ (L.slot k).ℓ) * Real.exp (((L.slot k).x - (L.slot j).x) / 2) ∧ Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) * (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤ 2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2) * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) ∧ (Real.exp (((L.slot k).x - (L.slot j).x) / 2) ≤ Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) → (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤ 2 * C * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d)) ∧ (Real.exp (((L.slot k).x - (L.slot j).x) / 2) ≤ Real.sqrt (Real.log (2 / (L.slot j).ℓ) * Real.log (2 / (L.slot k).ℓ)) → (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤ 2 * C * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d)) ∧ (32 * Real.log 20) * (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤ 2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2) * Real.sqrt (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot j) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot k)) ∧ (Real.exp (((L.slot k).x - (L.slot j).x) / 2) ≤ 16 * Real.log 20 → (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤ C * Real.sqrt (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot j) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot k))) ∧ (∀ B : ℝ, ∀ n : ℕ, 0 ≤ B → (1 + |((L.slot k).x - (L.slot j).x)|) ^ n ≤ Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) → (2 * B * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) * (1 + |((L.slot k).x - (L.slot j).x)|) ^ n * (min (L.slot j).ℓ (L.slot k).ℓ)) ≤ 2 * B * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d)) ∧ (∀ B : ℝ, ∀ n : ℕ, 0 ≤ B → (1 + |((L.slot k).x - (L.slot j).x)|) ^ n ≤ Real.sqrt (Real.log (2 / (L.slot j).ℓ) * Real.log (2 / (L.slot k).ℓ)) → (2 * B * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) * (1 + |((L.slot k).x - (L.slot j).x)|) ^ n * (min (L.slot j).ℓ (L.slot k).ℓ)) ≤ 2 * B * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d)) ∧ (∀ δ T : ℝ, 0 < δ → T < ((L.slot k).x - (L.slot j).x) → (max (L.slot j).ℓ (L.slot k).ℓ) < δ → Real.log (2 / δ) < (L.slot j).taxLog L.d ∧ Real.log (2 / δ) < (L.slot k).taxLog L.d ∧ Real.exp (T / 2) < Real.exp (((L.slot k).x - (L.slot j).x) / 2) ∧ (min (L.slot j).ℓ (L.slot k).ℓ) < δ ∧ (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤ 2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) * (min (L.slot j).ℓ (L.slot k).ℓ) * Real.exp (((L.slot k).x - (L.slot j).x) / 2)) ∧ (∀ δ : ℝ, 0 < δ → δ ≤ (max (L.slot j).ℓ (L.slot k).ℓ) → (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤ (4 * C / δ) * (((L.slot j).m * (L.slot j).b) * ((L.slot k).m * (L.slot k).b) * Real.exp (((L.slot k).x - (L.slot j).x) / 2) * (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ)) ∧ (∀ T : ℝ, ((L.slot k).x - (L.slot j).x) ≤ T → (32 * Real.log 20) * (∑ a ∈ (Finset.univ.filter (fun a => (L.step a).low = j ∧ (L.step a).high = k)), (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤ 2 * C * Real.exp (T / 2) * Real.sqrt (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot j) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot k))) := by
  intro S hKF
  obtain ⟨C, hC, hpatch⟩ := hKF.patch_mass
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hfiber⟩ :=
    Conjectures.Bsd.ClosureHwMeetTrapezoidFiber.2 S θ
  refine ⟨R, hgauss, ?_⟩
  intro I E _ _ _ L hL χ j k
  have htrap := trap_patch_bound hpatch L hL j k
  have hfib0 := (hfiber L hL χ j k).2.2.1
  have hcc := cc_nonneg (L.slot j) (L.slot k)
  have htrap0 := trap_nonneg L j k
  have hfib : (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
          min (L.slot j).ℓ (L.slot k).ℓ *
          Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by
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
  have hexp0 : (0 : ℝ) ≤ Real.exp (((L.slot k).x - (L.slot j).x) / 2) :=
    (Real.exp_pos _).le
  have hblem : (32 * Real.log 20) *
        (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
      2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
        Real.sqrt (blemish (L.slot j) * blemish (L.slot k)) := by
    have h1 := mul_le_mul_of_nonneg_left hfib
      (show (0 : ℝ) ≤ 32 * Real.log 20 from
        mul_nonneg (by norm_num) log20_pos.le)
    have h2 := mul_le_mul_of_nonneg_left
      (sqrt_blemish_ge (L.slot j) (L.slot k) L.d)
      (show (0 : ℝ) ≤ 2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2) from
        mul_nonneg (mul_nonneg (by norm_num) hC.le) hexp0)
    refine h1.trans ?_
    calc (32 * Real.log 20) *
          (2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
            min (L.slot j).ℓ (L.slot k).ℓ *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2))
        = (2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2)) *
            (32 * Real.log 20 *
              ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
              min (L.slot j).ℓ (L.slot k).ℓ) := by ring
      _ ≤ (2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2)) *
            Real.sqrt (blemish (L.slot j) * blemish (L.slot k)) := h2
      _ = 2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
            Real.sqrt (blemish (L.slot j) * blemish (L.slot k)) := by ring
  have hdiag : Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) *
        (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
      2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
        Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) := by
    have h1 := mul_le_mul_of_nonneg_left hfib
      (show (0 : ℝ) ≤ Real.sqrt ((L.slot j).taxLog L.d *
        (L.slot k).taxLog L.d) from Real.sqrt_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left
      (sqrt_diag_ge (L.slot j) (L.slot k) L.d)
      (show (0 : ℝ) ≤ 2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2) from
        mul_nonneg (mul_nonneg (by norm_num) hC.le) hexp0)
    refine h1.trans ?_
    calc Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) *
          (2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
            min (L.slot j).ℓ (L.slot k).ℓ *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2))
        = (2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2)) *
            (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
              min (L.slot j).ℓ (L.slot k).ℓ *
              Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d)) := by
          ring
      _ ≤ (2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2)) *
            Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) := h2
      _ = 2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
            Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) := by ring
  have hband : ∀ T : ℝ, (L.slot k).x - (L.slot j).x ≤ T →
      (32 * Real.log 20) *
          (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        2 * C * Real.exp (T / 2) *
          Real.sqrt (blemish (L.slot j) * blemish (L.slot k)) := by
    intro T hT
    refine hblem.trans ?_
    have hexp_le : Real.exp (((L.slot k).x - (L.slot j).x) / 2) ≤
        Real.exp (T / 2) :=
      Real.exp_le_exp.mpr (by linarith only [hT])
    have hcoef : (0 : ℝ) ≤ 2 * C *
        Real.sqrt (blemish (L.slot j) * blemish (L.slot k)) :=
      mul_nonneg (mul_nonneg (by norm_num) hC.le) (Real.sqrt_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hexp_le hcoef
    calc 2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
          Real.sqrt (blemish (L.slot j) * blemish (L.slot k))
        = (2 * C * Real.sqrt (blemish (L.slot j) * blemish (L.slot k))) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by ring
      _ ≤ (2 * C * Real.sqrt (blemish (L.slot j) * blemish (L.slot k))) *
            Real.exp (T / 2) := h1
      _ = 2 * C * Real.exp (T / 2) *
            Real.sqrt (blemish (L.slot j) * blemish (L.slot k)) := by ring
  have hcover : ∀ δ : ℝ, 0 < δ →
      δ ≤ max (L.slot j).ℓ (L.slot k).ℓ →
      (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        (4 * C / δ) * (((L.slot j).m * (L.slot j).b) *
          ((L.slot k).m * (L.slot k).b) *
          Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
          (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ) := by
    intro δ hδ hδmax
    have hcross := cross_ge (L.slot j) (L.slot k)
    have hmin_nonneg : (0 : ℝ) ≤ min (L.slot j).ℓ (L.slot k).ℓ :=
      le_min (L.slot j).pos.le (L.slot k).pos.le
    have hprod : min (L.slot j).ℓ (L.slot k).ℓ * δ ≤
        (L.slot j).ℓ * (L.slot k).ℓ := by
      calc min (L.slot j).ℓ (L.slot k).ℓ * δ
          ≤ min (L.slot j).ℓ (L.slot k).ℓ *
              max (L.slot j).ℓ (L.slot k).ℓ :=
            mul_le_mul_of_nonneg_left hδmax hmin_nonneg
        _ = (L.slot j).ℓ * (L.slot k).ℓ := min_mul_max _ _
    have hcoef : (0 : ℝ) ≤ (1 / 2) *
        ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
        Real.exp (((L.slot k).x - (L.slot j).x) / 2) :=
      mul_nonneg (mul_nonneg (by norm_num) hcc) hexp0
    have hcross2 : (1 / 2) *
          ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
          Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
          (min (L.slot j).ℓ (L.slot k).ℓ * δ) ≤
        ((L.slot j).m * (L.slot j).b) * ((L.slot k).m * (L.slot k).b) *
          Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
          (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ := by
      refine le_trans ?_ hcross
      have h1 := mul_le_mul_of_nonneg_left hprod hcoef
      calc (1 / 2) *
            ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
            (min (L.slot j).ℓ (L.slot k).ℓ * δ)
          = ((1 / 2) *
              ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
              Real.exp (((L.slot k).x - (L.slot j).x) / 2)) *
              (min (L.slot j).ℓ (L.slot k).ℓ * δ) := by ring
        _ ≤ ((1 / 2) *
              ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
              Real.exp (((L.slot k).x - (L.slot j).x) / 2)) *
              ((L.slot j).ℓ * (L.slot k).ℓ) := h1
        _ = (1 / 2) *
              ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
              Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
              (L.slot j).ℓ * (L.slot k).ℓ := by ring
    have hdiv_nonneg : (0 : ℝ) ≤ 4 * C / δ :=
      div_nonneg (mul_nonneg (by norm_num) hC.le) hδ.le
    have h1 := mul_le_mul_of_nonneg_left hcross2 hdiv_nonneg
    refine hfib.trans ?_
    calc 2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
          min (L.slot j).ℓ (L.slot k).ℓ *
          Real.exp (((L.slot k).x - (L.slot j).x) / 2)
        = (4 * C / δ) * ((1 / 2) *
            ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
            (min (L.slot j).ℓ (L.slot k).ℓ * δ)) := by
          field_simp
          ring
      _ ≤ (4 * C / δ) * (((L.slot j).m * (L.slot j).b) *
            ((L.slot k).m * (L.slot k).b) *
            Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
            (1 - Real.exp (-(L.slot j).ℓ)) * (L.slot k).ℓ) := h1
  have htax_pos : (0 : ℝ) < Real.sqrt ((L.slot j).taxLog L.d *
      (L.slot k).taxLog L.d) := by
    apply Real.sqrt_pos.mpr
    exact mul_pos
      (lt_of_lt_of_le log20_pos (tax_ge_log20 (L.slot j) L.d))
      (lt_of_lt_of_le log20_pos (tax_ge_log20 (L.slot k) L.d))
  have hlog_le_tax : Real.sqrt (Real.log (2 / (L.slot j).ℓ) *
        Real.log (2 / (L.slot k).ℓ)) ≤
      Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) := by
    apply Real.sqrt_le_sqrt
    have hlogj : (0 : ℝ) ≤ Real.log (2 / (L.slot j).ℓ) :=
      le_trans log20_pos.le (by
        apply Real.log_le_log (by norm_num)
        rw [le_div_iff₀ (L.slot j).pos]
        linarith only [(L.slot j).short])
    have hlogk : (0 : ℝ) ≤ Real.log (2 / (L.slot k).ℓ) :=
      le_trans log20_pos.le (by
        apply Real.log_le_log (by norm_num)
        rw [le_div_iff₀ (L.slot k).pos]
        linarith only [(L.slot k).short])
    exact mul_le_mul (tax_ge_log (L.slot j) L.d)
      (tax_ge_log (L.slot k) L.d) hlogk
      (le_trans hlogj (tax_ge_log (L.slot j) L.d))
  have hthresh_tax : Real.exp (((L.slot k).x - (L.slot j).x) / 2) ≤
        Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) →
      (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        2 * C * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) := by
    intro hthr
    have hcoef : (0 : ℝ) ≤ 2 * C *
        Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) :=
      mul_nonneg (mul_nonneg (by norm_num) hC.le) (Real.sqrt_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hthr hcoef
    have h2 : Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) *
          (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) *
          (2 * C * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d)) := by
      refine hdiag.trans ?_
      calc 2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
              Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d)
          = (2 * C * Real.sqrt ((L.slot j).diag L.d *
              (L.slot k).diag L.d)) *
              Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by ring
        _ ≤ (2 * C * Real.sqrt ((L.slot j).diag L.d *
              (L.slot k).diag L.d)) *
              Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) := h1
        _ = Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) *
              (2 * C * Real.sqrt ((L.slot j).diag L.d *
                (L.slot k).diag L.d)) := by ring
    exact le_of_mul_le_mul_left h2 htax_pos
  have hthresh_log : Real.exp (((L.slot k).x - (L.slot j).x) / 2) ≤
        Real.sqrt (Real.log (2 / (L.slot j).ℓ) *
          Real.log (2 / (L.slot k).ℓ)) →
      (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        2 * C * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) :=
    fun hthr => hthresh_tax (le_trans hthr hlog_le_tax)
  have hthresh_blem : Real.exp (((L.slot k).x - (L.slot j).x) / 2) ≤
        16 * Real.log 20 →
      (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        C * Real.sqrt (blemish (L.slot j) * blemish (L.slot k)) := by
    intro hthr
    have hcoef : (0 : ℝ) ≤ 2 * C *
        Real.sqrt (blemish (L.slot j) * blemish (L.slot k)) :=
      mul_nonneg (mul_nonneg (by norm_num) hC.le) (Real.sqrt_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hthr hcoef
    have hpos : (0 : ℝ) < 32 * Real.log 20 :=
      mul_pos (by norm_num) log20_pos
    have h2 : (32 * Real.log 20) *
          (∑ a ∈ Finset.univ.filter
            (fun a => (L.step a).low = j ∧ (L.step a).high = k),
            (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        (32 * Real.log 20) *
          (C * Real.sqrt (blemish (L.slot j) * blemish (L.slot k))) := by
      refine hblem.trans ?_
      calc 2 * C * Real.exp (((L.slot k).x - (L.slot j).x) / 2) *
              Real.sqrt (blemish (L.slot j) * blemish (L.slot k))
          = (2 * C * Real.sqrt (blemish (L.slot j) *
              blemish (L.slot k))) *
              Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by ring
        _ ≤ (2 * C * Real.sqrt (blemish (L.slot j) *
              blemish (L.slot k))) * (16 * Real.log 20) := h1
        _ = (32 * Real.log 20) *
              (C * Real.sqrt (blemish (L.slot j) * blemish (L.slot k))) := by
            ring
    exact le_of_mul_le_mul_left h2 hpos
  have herr_tax : ∀ B : ℝ, ∀ n : ℕ, 0 ≤ B →
      (1 + |(L.slot k).x - (L.slot j).x|) ^ n ≤
        Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) →
      2 * B * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
          (1 + |(L.slot k).x - (L.slot j).x|) ^ n *
          min (L.slot j).ℓ (L.slot k).ℓ ≤
        2 * B * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) := by
    intro B n hB hthr
    have hmin_nonneg : (0 : ℝ) ≤ min (L.slot j).ℓ (L.slot k).ℓ :=
      le_min (L.slot j).pos.le (L.slot k).pos.le
    have hcoef : (0 : ℝ) ≤ 2 * B *
        (((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
          min (L.slot j).ℓ (L.slot k).ℓ) :=
      mul_nonneg (mul_nonneg (by norm_num) hB)
        (mul_nonneg hcc hmin_nonneg)
    have h1 := mul_le_mul_of_nonneg_left hthr hcoef
    have h2 := mul_le_mul_of_nonneg_left
      (sqrt_diag_ge (L.slot j) (L.slot k) L.d)
      (show (0 : ℝ) ≤ 2 * B from mul_nonneg (by norm_num) hB)
    calc 2 * B * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
            (1 + |(L.slot k).x - (L.slot j).x|) ^ n *
            min (L.slot j).ℓ (L.slot k).ℓ
        = (2 * B * (((L.slot j).m * (L.slot k).m * (L.slot j).b *
              (L.slot k).b) * min (L.slot j).ℓ (L.slot k).ℓ)) *
            (1 + |(L.slot k).x - (L.slot j).x|) ^ n := by ring
      _ ≤ (2 * B * (((L.slot j).m * (L.slot k).m * (L.slot j).b *
              (L.slot k).b) * min (L.slot j).ℓ (L.slot k).ℓ)) *
            Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d) := h1
      _ = (2 * B) * (((L.slot j).m * (L.slot k).m * (L.slot j).b *
              (L.slot k).b) * min (L.slot j).ℓ (L.slot k).ℓ *
            Real.sqrt ((L.slot j).taxLog L.d * (L.slot k).taxLog L.d)) := by
          ring
      _ ≤ (2 * B) * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) :=
          h2
      _ = 2 * B * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) := by
          ring
  have herr_log : ∀ B : ℝ, ∀ n : ℕ, 0 ≤ B →
      (1 + |(L.slot k).x - (L.slot j).x|) ^ n ≤
        Real.sqrt (Real.log (2 / (L.slot j).ℓ) *
          Real.log (2 / (L.slot k).ℓ)) →
      2 * B * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
          (1 + |(L.slot k).x - (L.slot j).x|) ^ n *
          min (L.slot j).ℓ (L.slot k).ℓ ≤
        2 * B * Real.sqrt ((L.slot j).diag L.d * (L.slot k).diag L.d) :=
    fun B n hB hthr => herr_tax B n hB (le_trans hthr hlog_le_tax)
  have hremaining : ∀ δ T : ℝ, 0 < δ → T < (L.slot k).x - (L.slot j).x →
      max (L.slot j).ℓ (L.slot k).ℓ < δ →
      Real.log (2 / δ) < (L.slot j).taxLog L.d ∧
      Real.log (2 / δ) < (L.slot k).taxLog L.d ∧
      Real.exp (T / 2) < Real.exp (((L.slot k).x - (L.slot j).x) / 2) ∧
      min (L.slot j).ℓ (L.slot k).ℓ < δ ∧
      (∑ a ∈ Finset.univ.filter
          (fun a => (L.step a).low = j ∧ (L.step a).high = k),
          (L.slot j).reward (L.slot k) L.d R χ (L.step a).q) ≤
        2 * C * ((L.slot j).m * (L.slot k).m * (L.slot j).b * (L.slot k).b) *
          min (L.slot j).ℓ (L.slot k).ℓ *
          Real.exp (((L.slot k).x - (L.slot j).x) / 2) := by
    intro δ T hδ hT hmax
    have hℓj : (L.slot j).ℓ < δ :=
      lt_of_le_of_lt (le_max_left _ _) hmax
    have hℓk : (L.slot k).ℓ < δ :=
      lt_of_le_of_lt (le_max_right _ _) hmax
    have hlogj : Real.log (2 / δ) < Real.log (2 / (L.slot j).ℓ) := by
      apply Real.log_lt_log (div_pos (by norm_num) hδ)
      rw [div_lt_div_iff₀ hδ (L.slot j).pos]
      nlinarith only [hℓj]
    have hlogk : Real.log (2 / δ) < Real.log (2 / (L.slot k).ℓ) := by
      apply Real.log_lt_log (div_pos (by norm_num) hδ)
      rw [div_lt_div_iff₀ hδ (L.slot k).pos]
      nlinarith only [hℓk]
    refine ⟨lt_of_lt_of_le hlogj (tax_ge_log (L.slot j) L.d),
      lt_of_lt_of_le hlogk (tax_ge_log (L.slot k) L.d),
      Real.exp_lt_exp.mpr (by linarith only [hT]),
      lt_of_le_of_lt (min_le_left _ _) hℓj, hfib⟩
  exact ⟨hfib, hdiag, hthresh_tax, hthresh_log, hblem, hthresh_blem,
    herr_tax, herr_log, hremaining, hcover, hband⟩
