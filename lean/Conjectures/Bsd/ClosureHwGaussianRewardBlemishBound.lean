import Mathlib
import Conjectures.Bsd.ClosureHwStepAggregationCauchy
import Conjectures.Bsd.ClosureHwGaussianRewardStepSum
import Conjectures.Bsd.ClosureUpperAirBudgetV1.AbLedgerAirIfaces

/- Gaussian reward aggregation against layout blemish for the two-color
scalar bound behind `ClutchGameSupply`.  Grouping the effective steps
(positive meet volume, hence shift below `logp ret.p + gap + 1`) by their
prime-power index and applying the per-index Cauchy aggregation bounds the
Gaussian layout reward by the total effective weight times
`layoutBlemish / 16`, since `32 (m b)^2 ell <= blemish` per slot.  Also
`8 (m b)^2 ell <= buy * loss`, `2 r <= charge` for a gear over `r > 0`, and
consequently the allocation scalar bound holds whenever `K` dominates the
effective weight over `16` and the recipe-edge debit is covered by the
charge fee plus twice the buy-loss allowance; the remaining obstruction to
the full scalar bound is exactly that debit-versus-charge inequality and
the uniformity of the effective weight in the return data. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwGaussianRewardBlemishBoundAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by linarith [q.bank, q.clip]

lemma exp_ge_one_add {x : ℝ} (hx : -1 < x) : 1 + x ≤ exp x := by
  have hlog : log (1 + x) ≤ x := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + x by linarith)
    linarith
  exact Real.le_exp_of_log_le hlog

lemma one_le_log_of_exp_le {y : ℝ} (h : exp 1 ≤ y) : 1 ≤ log y := by
  have h1 : log (exp 1) ≤ log y :=
    Real.log_le_log (exp_pos 1) h
  rwa [Real.log_exp] at h1

lemma log_ge_one_of_ge {y : ℝ} (h : 20 ≤ y) : 1 ≤ log y := by
  apply one_le_log_of_exp_le
  have h1 := Real.exp_one_lt_d9
  linarith

/-- `amp^2 * invWidth = 64 (m b)^2 (1 - exp (-ell))`. -/
lemma amp_sq_invWidth (q : Strip) :
    q.amp ^ 2 * invWidth q = 64 * (q.m * q.b) ^ 2 * (1 - exp (-q.ℓ)) := by
  have hs : 0 < q.s := q.s_pos
  have hamp : q.amp ^ 2 = 64 * (q.m * q.b) ^ 2 * q.s := by
    unfold Strip.amp
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hs.le]
    ring
  have hinv : q.s * invWidth q = 1 - exp (-q.ℓ) := by
    unfold invWidth Strip.s
    rw [mul_sub, mul_inv_cancel₀ (exp_pos q.x).ne']
    have h1 : exp q.x * (exp (q.x + q.ℓ))⁻¹ = exp (-q.ℓ) := by
      rw [← div_eq_mul_inv, ← exp_sub]
      congr 1
      ring
    rw [h1]
  calc q.amp ^ 2 * invWidth q
      = 64 * (q.m * q.b) ^ 2 * (q.s * invWidth q) := by
        rw [hamp]
        ring
    _ = 64 * (q.m * q.b) ^ 2 * (1 - exp (-q.ℓ)) := by rw [hinv]

lemma blemish_lower (q : Strip) :
    32 * (q.m * q.b) ^ 2 * q.ℓ ≤ blemish q := by
  have hℓ := q.pos
  have hℓ10 := q.short
  have hexp : exp (-q.ℓ) ≤ 1 - q.ℓ / 2 := by
    have h1 : 1 + q.ℓ ≤ exp q.ℓ := exp_ge_one_add (by linarith)
    have h2 : exp (-q.ℓ) = (exp q.ℓ)⁻¹ := by rw [exp_neg]
    rw [h2]
    have h3 : (exp q.ℓ)⁻¹ ≤ (1 + q.ℓ)⁻¹ :=
      inv_anti₀ (by linarith) h1
    refine h3.trans ?_
    rw [inv_le_iff_one_le_mul₀ (by linarith : (0:ℝ) < 1 + q.ℓ)]
    nlinarith [sq_nonneg q.ℓ, hℓ, hℓ10]
  have hlog : 1 ≤ log (2 / q.ℓ) := by
    apply log_ge_one_of_ge
    rw [le_div_iff₀ hℓ]
    linarith
  have hcoef : 0 ≤ 64 * (q.m * q.b) ^ 2 := by positivity
  have hblemish : blemish q =
      64 * (q.m * q.b) ^ 2 * (1 - exp (-q.ℓ)) * log (2 / q.ℓ) := by
    unfold blemish hor
    have h := amp_sq_invWidth q
    calc q.amp * (q.amp * invWidth q) * log (2 / q.ℓ)
        = (q.amp ^ 2 * invWidth q) * log (2 / q.ℓ) := by ring
      _ = 64 * (q.m * q.b) ^ 2 * (1 - exp (-q.ℓ)) * log (2 / q.ℓ) := by
          rw [h]
  rw [hblemish]
  have h1 : 64 * (q.m * q.b) ^ 2 * (q.ℓ / 2) ≤
      64 * (q.m * q.b) ^ 2 * (1 - exp (-q.ℓ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hcoef
  have h2 : 64 * (q.m * q.b) ^ 2 * (1 - exp (-q.ℓ)) ≤
      64 * (q.m * q.b) ^ 2 * (1 - exp (-q.ℓ)) * log (2 / q.ℓ) := by
    apply le_mul_of_one_le_right _ hlog
    have h3 : 0 ≤ 1 - exp (-q.ℓ) := by
      have h4 : exp (-q.ℓ) ≤ exp 0 := exp_le_exp.mpr (by linarith)
      simpa using h4
    positivity
  have h3 : 32 * (q.m * q.b) ^ 2 * q.ℓ =
      64 * (q.m * q.b) ^ 2 * (q.ℓ / 2) := by ring
  rw [h3]
  exact h1.trans h2

lemma buy_loss_lower (q : Strip) (d : Recipe) :
    8 * (q.m * q.b) ^ 2 * q.ℓ ≤ buy q * loss q d := by
  have hs : 0 < q.s := q.s_pos
  have hb := strip_b_pos q
  have hbuy : 0 < buy q := by
    unfold buy
    exact mul_pos (mul_pos q.weight hs) q.pos
  have hstore : 0 < store q := by
    unfold store
    exact div_pos hb (Real.sqrt_pos.mpr hs)
  have htail : 0 < q.tail := by
    unfold Strip.tail
    exact inv_pos.mpr (pow_pos (by linarith [q.clip]) 2)
  have hsecond : 0 ≤ (q.b / d.N + q.tail + Real.sqrt d.η) / Real.sqrt q.s := by
    apply div_nonneg _ (Real.sqrt_pos.mpr hs).le
    have hN : (0:ℝ) < d.N := by exact_mod_cast d.pos
    exact add_nonneg (add_nonneg (div_nonneg hb.le hN.le) htail.le)
      (Real.sqrt_nonneg _)
  have hloss : store q * premium q d ≤ loss q d := by
    unfold loss
    have h : store q * (premium q d + 0) ≤
        store q * (premium q d +
          (q.b / d.N + q.tail + Real.sqrt d.η) / Real.sqrt q.s) :=
      mul_le_mul_of_nonneg_left
        (by simpa using le_add_of_nonneg_right hsecond (a := premium q d))
        hstore.le
    calc store q * premium q d = store q * (premium q d + 0) := by ring
      _ ≤ store q * (premium q d +
            (q.b / d.N + q.tail + Real.sqrt d.η) / Real.sqrt q.s) := h
  have hmain : buy q * (store q * premium q d) =
      8 * d.N * (q.m * q.b) ^ 2 * q.ℓ * q.taxLog d := by
    unfold buy store premium Strip.amp Strip.s
    have hsqrt : Real.sqrt (exp q.x) ≠ 0 :=
      (Real.sqrt_pos.mpr (exp_pos q.x)).ne'
    have hexp : exp q.x ≠ 0 := (exp_pos q.x).ne'
    field_simp
    try rw [Real.sq_sqrt (exp_pos q.x).le]
    try ring
  have htax : 1 ≤ q.taxLog d := by
    unfold Strip.taxLog
    apply log_ge_one_of_ge
    have hN : (1:ℝ) ≤ d.N := by exact_mod_cast d.pos
    have hη := d.jitter
    have hη10 := d.small
    have hℓ := q.pos
    have hℓ10 := q.short
    rw [le_div_iff₀ (by positivity : (0:ℝ) < d.η * q.ℓ)]
    nlinarith [mul_le_mul hη10 hℓ10 hℓ.le (by norm_num : (0:ℝ) ≤ 1 / 10)]
  have hN : (1:ℝ) ≤ d.N := by exact_mod_cast d.pos
  calc 8 * (q.m * q.b) ^ 2 * q.ℓ
      ≤ 8 * d.N * (q.m * q.b) ^ 2 * q.ℓ * q.taxLog d := by
        have hcoef : 0 ≤ 8 * (q.m * q.b) ^ 2 * q.ℓ := by
          have := q.pos
          positivity
        nlinarith [mul_le_mul hN htax (by norm_num : (0:ℝ) ≤ 1)
          (by linarith : (0:ℝ) ≤ d.N), hcoef]
    _ = buy q * (store q * premium q d) := hmain.symm
    _ ≤ buy q * loss q d :=
        mul_le_mul_of_nonneg_left hloss hbuy.le

lemma charge_lower {r : ℝ} (G : Gear r) (hr : 0 < r) :
    2 * r ≤ G.charge := by
  have hm : (1:ℝ) ≤ G.m := G.hm
  have hm0 : 0 < G.m := by linarith
  have hexp : 1 + 2 / G.m ≤ exp (2 / G.m) :=
    exp_ge_one_add (by have h := div_pos (show (0:ℝ) < 2 by norm_num) hm0; linarith)
  unfold Gear.charge
  have h : G.m * r * (2 / G.m) ≤ G.m * r * (exp (2 / G.m) - 1) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hm0.le hr.le)
    linarith
  refine (le_of_eq ?_).trans h
  field_simp

lemma wind_bounds (d : Recipe) :
    0 ≤ wind d ∧ wind d ≤ 1 := by
  have hN : (1:ℝ) ≤ d.N := by exact_mod_cast d.pos
  unfold wind
  constructor
  · positivity
  · rw [div_le_one (by linarith : (0:ℝ) < 2 * d.N)]
    linarith

lemma band_measurable' (q : Strip) : MeasurableSet q.band := by
  unfold Strip.band
  exact measurableSet_Ioc

lemma moment_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (a : ℝ) : 0 ≤ L.moment a := by
  unfold Layout.moment Strip.moment
  apply Finset.sum_nonneg
  intro j _
  apply MeasureTheory.setIntegral_nonneg (band_measurable' _)
  intro x _
  have hb : 0 < (L.slot j).b := strip_b_pos _
  unfold Strip.f Strip.bankAt
  exact mul_nonneg (mul_nonneg (mul_nonneg (L.slot j).weight.le
    (exp_pos _).le) (mul_nonneg hb.le (exp_pos _).le)) (exp_pos _).le

lemma cover_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) : 0 ≤ L.cover :=
  mul_nonneg (moment_nonneg L _) (moment_nonneg L _)

lemma layoutError_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (θ : Nat.Primes → ℝ) :
    0 ≤ layoutError L θ := by
  unfold layoutError Return.error
  apply mul_nonneg _ (cover_nonneg L)
  have hζ : L.ret.ζ = 1 ∨ L.ret.ζ = -1 := L.ret.sign
  have hη := L.d.jitter
  apply add_nonneg (Real.sqrt_nonneg _)
  apply mul_nonneg _ hη.le
  rcases hζ with h | h <;> rw [h] <;> norm_num

lemma layoutBlemish_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) : 0 ≤ layoutBlemish L := by
  unfold layoutBlemish
  apply Finset.sum_nonneg
  intro j _
  refine (le_trans ?_ (blemish_lower (L.slot j)))
  have := (L.slot j).pos
  positivity



/-- Slot coefficient sums against layout blemish. -/
lemma coeff_sums_le {I E : Type} [Fintype I] [Fintype E] (L : Layout I E) :
    (∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ) ≤
      layoutBlemish L / 32 ∧
    (∑ j, (L.slot j).m ^ 2 * (L.slot j).ℓ) ≤
      (∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ) / 1000000 := by
  constructor
  · have h : ∑ j, 32 * ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ ≤
        layoutBlemish L := by
      unfold layoutBlemish
      apply Finset.sum_le_sum
      intro j _
      have h1 := blemish_lower (L.slot j)
      have h2 : 32 * ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ =
          32 * ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ := rfl
      linarith [h1]
    have hsum : ∑ j, 32 * ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ =
        32 * ∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum] at h
    linarith
  · have h : ∑ j, (L.slot j).m ^ 2 * (L.slot j).ℓ ≤
        ∑ j, (((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ) / 1000000 := by
      apply Finset.sum_le_sum
      intro j _
      have hb : (1000:ℝ) ≤ (L.slot j).b := by
        have h1 := (L.slot j).bank
        have h2 := (L.slot j).clip
        linarith
      have hm : 0 ≤ (L.slot j).m := (L.slot j).weight.le
      have hℓ : 0 ≤ (L.slot j).ℓ := (L.slot j).pos.le
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1000000)]
      have h3 : (1000000:ℝ) * ((L.slot j).m ^ 2 * (L.slot j).ℓ) ≤
          ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ := by
        have h4 : (1000:ℝ) ^ 2 * (L.slot j).m ^ 2 ≤
            ((L.slot j).m * (L.slot j).b) ^ 2 := by
          rw [mul_pow]
          calc (1000:ℝ) ^ 2 * (L.slot j).m ^ 2
              = (L.slot j).m ^ 2 * (1000:ℝ) ^ 2 := by ring
            _ ≤ (L.slot j).m ^ 2 * (L.slot j).b ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by norm_num) hb 2) (sq_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_right h4 hℓ]
      linarith [h3]
    refine h.trans (le_of_eq ?_)
    rw [Finset.sum_div]

/-- Layout reward only depends on the rail measures at primes in `S`. -/
lemma reward_eq_of_rail_mu {I E : Type} [Fintype I] [Fintype E]
    {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (R R0 : Tracks S θ)
    (hR : ∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ =
      volume.prod (gauss.prod gauss))
    (hR0 : ∀ (p : Nat.Primes) (hp : p ∈ S), (R0.rail p hp).μ =
      volume.prod (gauss.prod gauss))
    (L : Layout I E) (hL : L.Legal S) (χ : Color) :
    L.reward R χ = L.reward R0 χ := by
  unfold Layout.reward
  apply Finset.sum_congr rfl
  intro a _
  have hp : (L.step a).q.1 ∈ S := (hL.edges a).1
  have hstrip : R.strip (L.step a).q.1
        ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q) =
      R0.strip (L.step a).q.1
        ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q) := by
    unfold Tracks.strip Rail.strip
    rw [dif_pos hp, dif_pos hp, hR _ hp, hR0 _ hp]
  unfold Strip.reward
  rw [hstrip]

/-- Gaussian reward bound by effective weight times layout blemish. -/
lemma reward_bound {I E : Type} [Fintype I] [Fintype E]
    {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (R : Tracks S θ)
    (hR : ∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ =
      volume.prod (gauss.prod gauss))
    (L : Layout I E) (hL : L.Legal S) (χ : Color) :
    L.reward R χ ≤
      (∑ q ∈ (finite_shift_le (logp L.ret.p + L.ret.gap + 1)).toFinset,
        weight q) * (layoutBlemish L / 16) := by
  classical
  obtain ⟨R0, hR0, -, hlayout⟩ :=
    Conjectures.Bsd.ClosureHwGaussianRewardStepSum S θ
  rw [reward_eq_of_rail_mu R R0 hR hR0 L hL χ]
  have hsteps : ∀ a, (L.step a).q.1 ∈ S := fun a => (hL.edges a).1
  have hupper := (hlayout L χ hsteps).2.2.1
  set C : ℝ := 2 + 2 * (L.d.η ^ 2 / 3) with hCdef
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    positivity
  have hC3 : C ≤ 3 := by
    rw [hCdef]
    have hη := L.d.jitter
    have hη10 := L.d.small
    nlinarith [sq_nonneg L.d.η]
  set Tb : ℝ := ∑ j, ((L.slot j).m * (L.slot j).b) ^ 2 * (L.slot j).ℓ with hTbdef
  set Tm : ℝ := ∑ j, (L.slot j).m ^ 2 * (L.slot j).ℓ with hTmdef
  have hTb0 : 0 ≤ Tb := by
    rw [hTbdef]
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (sq_nonneg _) (L.slot j).pos.le
  have hTm0 : 0 ≤ Tm := by
    rw [hTmdef]
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (sq_nonneg _) (L.slot j).pos.le
  set bankInt : E → ℝ := fun a =>
    ∫ x in (L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q,
      (L.slot (L.step a).low).f x *
        (L.slot (L.step a).high).f (x + shift (L.step a).q) *
        ((L.slot (L.step a).low).bankAt x *
          (L.slot (L.step a).high).bankAt (x + shift (L.step a).q)) with hbankdef
  set ffInt : E → ℝ := fun a =>
    ∫ x in (L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q,
      (L.slot (L.step a).low).f x *
        (L.slot (L.step a).high).f (x + shift (L.step a).q) with hffdef
  set vol : E → ℝ := fun a =>
    (volume ((L.slot (L.step a).low).meet (L.slot (L.step a).high)
      (L.step a).q)).toReal with hvoldef
  have hbank_nn : ∀ a, 0 ≤ bankInt a := by
    intro a
    have h := (Conjectures.Bsd.ClosureHwMeetKernelExact.1
      (L.slot (L.step a).low) (L.slot (L.step a).high) (L.step a).q).2.2.2.2.2.2.2.2.1
    exact h
  have hff_nn : ∀ a, 0 ≤ ffInt a := by
    intro a
    have h := (Conjectures.Bsd.ClosureHwMeetKernelExact.1
      (L.slot (L.step a).low) (L.slot (L.step a).high) (L.step a).q).2.2.2.2.2.2.1
    exact h
  have hzero : ∀ a, vol a = 0 → bankInt a = 0 ∧ ffInt a = 0 := by
    intro a ha
    have h := (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.1
      (L.slot (L.step a).low) (L.slot (L.step a).high) (L.step a).q).2.2.1 ha
    exact h
  set term : E → ℝ := fun a => weight (L.step a).q * (bankInt a + C * ffInt a)
    with htermdef
  have hterm_nn : ∀ a, 0 ≤ term a := by
    intro a
    rw [htermdef]
    simp only []
    exact mul_nonneg (weight_pos _).le
      (add_nonneg (hbank_nn a) (mul_nonneg hC0 (hff_nn a)))
  have hreward_le : L.reward R0 χ ≤ ∑ a, term a := hupper
  set Eff : Finset E := Finset.univ.filter (fun a => 0 < vol a) with hEffdef
  have hsum_eff : ∑ a ∈ Eff, term a = ∑ a, term a := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a _ ha
    have ha' : ¬ (0 < vol a) := fun hv =>
      ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hv⟩)
    have hvol0 : vol a = 0 :=
      le_antisymm (not_lt.mp ha') ENNReal.toReal_nonneg
    obtain ⟨hb0, hf0⟩ := hzero a hvol0
    rw [htermdef]
    simp only []
    rw [hb0, hf0]
    simp
  have hper_q : ∀ q0 : PPIdx,
      ∑ a ∈ Eff.filter (fun a => (L.step a).q = q0), term a ≤
        weight q0 * Tb + C * (weight q0 * Tm) := by
    intro q0
    have hagg := Conjectures.Bsd.ClosureHwStepAggregationCauchy L S hL q0
    have hsplit : ∑ a ∈ Eff.filter (fun a => (L.step a).q = q0), term a =
        (∑ a ∈ Eff.filter (fun a => (L.step a).q = q0),
          weight q0 * bankInt a) +
        C * ∑ a ∈ Eff.filter (fun a => (L.step a).q = q0),
          weight q0 * ffInt a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      have hqa : (L.step a).q = q0 := (Finset.mem_filter.mp ha).2
      rw [htermdef]
      simp only []
      rw [hqa]
      ring
    rw [hsplit]
    have hbank_le : ∑ a ∈ Eff.filter (fun a => (L.step a).q = q0),
          weight q0 * bankInt a ≤ weight q0 * Tb := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans hagg.1
      · intro a ha
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨Finset.mem_univ a, ha.2⟩
      · intro a _ _
        exact mul_nonneg (weight_pos q0).le (hbank_nn a)
    have hff_le : ∑ a ∈ Eff.filter (fun a => (L.step a).q = q0),
          weight q0 * ffInt a ≤ weight q0 * Tm := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans hagg.2.1
      · intro a ha
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨Finset.mem_univ a, ha.2⟩
      · intro a _ _
        exact mul_nonneg (weight_pos q0).le (hff_nn a)
    exact add_le_add hbank_le (mul_le_mul_of_nonneg_left hff_le hC0)
  have hgroup : ∑ a ∈ Eff, term a =
      ∑ q0 ∈ Eff.image (fun a => (L.step a).q),
        ∑ a ∈ Eff.filter (fun a => (L.step a).q = q0), term a :=
    (Finset.sum_fiberwise_of_maps_to
      (fun a ha => Finset.mem_image_of_mem _ ha) term).symm
  have himage_sub : Eff.image (fun a => (L.step a).q) ⊆
      (finite_shift_le (logp L.ret.p + L.ret.gap + 1)).toFinset := by
    intro q0 hq0
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq0
    rw [hEffdef, Finset.mem_filter] at ha
    have heff := (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.1
      L S hL).2.2.2.2.2 a ha.2
    rw [Set.Finite.mem_toFinset]
    show shift (L.step a).q ≤ logp L.ret.p + L.ret.gap + 1
    linarith [heff]
  have hW0 : 0 ≤ ∑ q ∈ (finite_shift_le (logp L.ret.p + L.ret.gap + 1)).toFinset,
      weight q :=
    Finset.sum_nonneg fun q _ => (weight_pos q).le
  have hcoeff := coeff_sums_le L
  have hLB0 := layoutBlemish_nonneg L
  have hTB : Tb + C * Tm ≤ layoutBlemish L / 16 := by
    have h1 : C * Tm ≤ 3 * Tm :=
      mul_le_mul_of_nonneg_right hC3 hTm0
    have h2 : Tm ≤ Tb / 1000000 := hcoeff.2
    have h3 : Tb ≤ layoutBlemish L / 32 := hcoeff.1
    nlinarith [h1, h2, h3, hLB0, hTb0]
  calc L.reward R0 χ ≤ ∑ a, term a := hreward_le
    _ = ∑ a ∈ Eff, term a := hsum_eff.symm
    _ = ∑ q0 ∈ Eff.image (fun a => (L.step a).q),
          ∑ a ∈ Eff.filter (fun a => (L.step a).q = q0), term a := hgroup
    _ ≤ ∑ q0 ∈ Eff.image (fun a => (L.step a).q),
          (weight q0 * Tb + C * (weight q0 * Tm)) :=
        Finset.sum_le_sum fun q0 _ => hper_q q0
    _ = (∑ q0 ∈ Eff.image (fun a => (L.step a).q), weight q0) *
          (Tb + C * Tm) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q0 _
        ring
    _ ≤ (∑ q ∈ (finite_shift_le (logp L.ret.p + L.ret.gap + 1)).toFinset,
          weight q) * (Tb + C * Tm) :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg himage_sub
            (fun q _ _ => (weight_pos q).le))
          (add_nonneg hTb0 (mul_nonneg hC0 hTm0))
    _ ≤ (∑ q ∈ (finite_shift_le (logp L.ret.p + L.ret.gap + 1)).toFinset,
          weight q) * (layoutBlemish L / 16) :=
        mul_le_mul_of_nonneg_left hTB hW0

end ClosureHwGaussianRewardBlemishBoundAux

open ClosureHwGaussianRewardBlemishBoundAux in
theorem Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound : (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ χ : Conjectures.Bsd.SeedTests.Window.Color, L.reward R χ ≤ (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 16)) ∧ (∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip) (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe), 32 * (q.m * q.b) ^ 2 * q.ℓ ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish q ∧ 8 * (q.m * q.b) ^ 2 * q.ℓ ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy q * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss q d) ∧ (∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), 0 < r → 2 * r ≤ G.charge) ∧ (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ), (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) → ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (K : ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color), (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Conjectures.Bsd.SeedTests.Window.weight q) / 16 ≤ K → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ∧ ((∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ ∑ i, (G.charge * (16 * L.d.fee) + 2 * K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d)) → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ ∑ i, (G.charge * (16 * L.d.fee) + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d)) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S θ
    obtain ⟨R0, hR0, -, -⟩ :=
      Conjectures.Bsd.ClosureHwGaussianRewardStepSum S θ
    refine ⟨R0, hR0, ?_⟩
    intro I E _ _ L hL χ
    exact reward_bound R0 hR0 L hL χ
  · intro q d
    exact ⟨blemish_lower q, buy_loss_lower q d⟩
  · intro r G hr
    exact charge_lower G hr
  · intro S θ R hR I E _ _ L hL r G K χ hK
    classical
    have hreward := reward_bound R hR L hL χ
    have hW0 : 0 ≤ ∑ q ∈ (finite_shift_le (logp L.ret.p + L.ret.gap + 1)).toFinset,
        weight q :=
      Finset.sum_nonneg fun q _ => (weight_pos q).le
    have hLB0 := layoutBlemish_nonneg L
    have hK0 : 0 ≤ K := by linarith [hK, hW0]
    have hwind := wind_bounds L.d
    have hX : L.reward R χ - L.cover - K * layoutError L θ ≤
        K * layoutBlemish L := by
      have h1 : (∑ q ∈ (finite_shift_le (logp L.ret.p + L.ret.gap + 1)).toFinset,
            weight q) * (layoutBlemish L / 16) ≤ K * layoutBlemish L := by
        have h2 := mul_le_mul_of_nonneg_right hK hLB0
        linarith [h2]
      have hcover := cover_nonneg L
      have herr := layoutError_nonneg L θ
      have hKerr : 0 ≤ K * layoutError L θ := mul_nonneg hK0 herr
      linarith [hreward, h1, hcover, hKerr]
    have hwind_le : wind L.d *
        (L.reward R χ - L.cover - K * layoutError L θ) ≤
        K * layoutBlemish L :=
      (mul_le_mul_of_nonneg_left hX hwind.1).trans
        (mul_le_of_le_one_left (mul_nonneg hK0 hLB0) hwind.2)
    refine ⟨hwind_le, ?_⟩
    intro hdebit
    have h1 : ∑ i : I × Bool, (G.charge * (16 * L.d.fee) +
          K * (blemish (L.slot i) + 2 * (buy (L.slot i) * loss (L.slot i) L.d)) -
          recipeEdge L.d G * (L.slot i).mass) =
        (∑ i : I × Bool, G.charge * (16 * L.d.fee)) +
          (∑ i : I × Bool, K * (blemish (L.slot i) +
            2 * (buy (L.slot i) * loss (L.slot i) L.d))) -
          ∑ i : I × Bool, recipeEdge L.d G * (L.slot i).mass := by
      calc ∑ i : I × Bool, (G.charge * (16 * L.d.fee) +
              K * (blemish (L.slot i) +
                2 * (buy (L.slot i) * loss (L.slot i) L.d)) -
              recipeEdge L.d G * (L.slot i).mass)
          = (∑ i : I × Bool, (G.charge * (16 * L.d.fee) +
              K * (blemish (L.slot i) +
                2 * (buy (L.slot i) * loss (L.slot i) L.d)))) -
              ∑ i : I × Bool, recipeEdge L.d G * (L.slot i).mass :=
            Finset.sum_sub_distrib (s := (Finset.univ : Finset (I × Bool))) _ _
        _ = (∑ i : I × Bool, G.charge * (16 * L.d.fee)) +
              (∑ i : I × Bool, K * (blemish (L.slot i) +
                2 * (buy (L.slot i) * loss (L.slot i) L.d))) -
              ∑ i : I × Bool, recipeEdge L.d G * (L.slot i).mass := by
            rw [Finset.sum_add_distrib]
    have h2 : ∑ i : I × Bool, K * (blemish (L.slot i) +
          2 * (buy (L.slot i) * loss (L.slot i) L.d)) =
        K * layoutBlemish L +
          2 * K * ∑ i : I × Bool, buy (L.slot i) * loss (L.slot i) L.d := by
      calc ∑ i : I × Bool, K * (blemish (L.slot i) +
              2 * (buy (L.slot i) * loss (L.slot i) L.d))
          = ∑ i : I × Bool, (K * blemish (L.slot i) +
              2 * K * (buy (L.slot i) * loss (L.slot i) L.d)) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = (∑ i : I × Bool, K * blemish (L.slot i)) +
              ∑ i : I × Bool, 2 * K * (buy (L.slot i) * loss (L.slot i) L.d) :=
            Finset.sum_add_distrib (s := (Finset.univ : Finset (I × Bool)))
        _ = K * layoutBlemish L +
              2 * K * ∑ i : I × Bool, buy (L.slot i) * loss (L.slot i) L.d := by
            unfold layoutBlemish
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h3 : ∑ i : I × Bool, (G.charge * (16 * L.d.fee) +
          2 * K * (buy (L.slot i) * loss (L.slot i) L.d)) =
        (∑ i : I × Bool, G.charge * (16 * L.d.fee)) +
          2 * K * ∑ i : I × Bool, buy (L.slot i) * loss (L.slot i) L.d := by
      calc ∑ i : I × Bool, (G.charge * (16 * L.d.fee) +
              2 * K * (buy (L.slot i) * loss (L.slot i) L.d))
          = (∑ i : I × Bool, G.charge * (16 * L.d.fee)) +
              ∑ i : I × Bool, 2 * K * (buy (L.slot i) * loss (L.slot i) L.d) :=
            Finset.sum_add_distrib (s := (Finset.univ : Finset (I × Bool)))
        _ = (∑ i : I × Bool, G.charge * (16 * L.d.fee)) +
              2 * K * ∑ i : I × Bool, buy (L.slot i) * loss (L.slot i) L.d := by
            rw [Finset.mul_sum]
    rw [h1, h2]
    linarith [hwind_le, hdebit, h3]
