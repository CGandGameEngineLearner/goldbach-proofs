import Conjectures.Bsd.ClosureStage2WindowFoundation.Ledgers

/- SPDX-License-Identifier: Apache-2.0
   Window U. The lower bound for the real diagonal cost is on the strips of a
   tiled picture. The price identity is adapted from UpperAbLedgerClutchBudget
   in goldbach-proofs 2d64e3328556d68d871e4b17370b919dae6abd12, using
   openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, Assembly/Price.
   We keep the actual return and do not replace the angular data. -/
noncomputable section
namespace Conjectures.Bsd.WindowU

open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open Conjectures.Bsd.W29
open Real MeasureTheory Filter Classical

variable {I E : Type} [Fintype I] [Fintype E] {A : Set Nat.Primes}
  {θ : Nat.Primes → ℝ} {ρ : ℝ}

/-- The buyer pays the full diagonal price in both the bank and the net leg. -/
theorem purchase (q : Strip) (d : Recipe) :
    buy q * loss q d = 8 * (d.N : ℝ) * q.diag d + q.lin d := by
  have hs := Real.sqrt_pos.mpr q.s_pos
  have hn := lt_of_lt_of_le zero_lt_one d.casts
  unfold buy loss store premium Strip.amp Strip.diag Strip.lin
  rw [← Real.sq_sqrt q.s_pos.le]
  simp only [Real.sqrt_sq hs.le]
  field_simp

theorem blemish_ge (q : Strip) : 0 ≤ blemish q := by
  have hw : 0 ≤ invWidth q := by
    unfold invWidth Strip.s
    exact sub_nonneg.mpr (inv_anti₀ (exp_pos _) (exp_le_exp.mpr (le_add_of_nonneg_right q.pos.le)))
  exact mul_nonneg (mul_nonneg q.amp_pos.le (mul_nonneg q.amp_pos.le hw))
    (log_nonneg ((one_le_div q.pos).mpr (by linarith only [q.short])))

theorem linear_ge (q : Strip) (d : Recipe) : 0 ≤ q.lin d := by
  have := q.pos
  have := q.weight
  have hb := zero_lt_one.trans_le q.bank_one
  unfold Strip.lin Strip.tail
  positivity

theorem error_ge (L : Layout I E) (θ : Nat.Primes → ℝ) : 0 ≤ layoutError L θ := by
  have hm (a : ℝ) : 0 ≤ L.moment a := by
    refine Finset.sum_nonneg fun i _ => integral_nonneg fun x => ?_
    have hb := zero_lt_one.trans_le (L.slot i).bank_one
    have hw := (L.slot i).weight
    change 0 ≤ (L.slot i).f x * (L.slot i).bankAt x * exp (a*x)
    unfold Strip.f Strip.bankAt
    positivity
  exact mul_nonneg (L.ret.error_nonneg _ _) (mul_nonneg (hm _) (hm _))

/-- Exact sum over registers. The factor of one fourth uses the true pulse. -/
def sweep (d : Recipe) : ℝ := ∑ j : Run d, peak d j ^ 2 / tag d j

theorem sweep_lower (d : Recipe) : wind d ≤ sweep d := by
  rw [← (UpperAbLedgerClutchBudget.1 d).1]
  refine Finset.sum_le_sum fun j _ => ?_
  have ht : 0 < tag d j := by unfold tag; positivity
  have hp : load d j ≤ peak d j :=
    div_le_div_of_nonneg_right (by linarith : tag d j ≤ tag d j + 3) (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg ht.le (Nat.cast_nonneg _)) hp 2) ht.le

theorem capacity_total (L : Layout I E) (G : Gear ρ) (R : Tracks A θ) (k : ℝ) :
    ∑ j, capacity L G R clear k j =
      G.charge * sweep L.d + k * layoutBlemish L / 4 +
        wind L.d * (L.cover + k * layoutError L θ - L.reward R clear) := by
  obtain ⟨hw, _, hl, _⟩ := UpperAbLedgerClutchBudget.1 L.d
  calc
    _ = ∑ j : Run L.d, (G.charge * (peak L.d j ^ 2 / tag L.d j) +
        load L.d j / tag L.d j * (k * layoutBlemish L / 4) +
        load L.d j ^ 2 / tag L.d j * (L.cover + k * layoutError L θ - L.reward R clear)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [capacity, rush, pulse, add_div]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.sum_mul, hl, hw, one_mul, sweep]

def purchases (L : Layout I E) : ℝ :=
  ∑ i, buy (L.slot i) * loss (L.slot i) L.d

def entries (L : Layout I E) (G : Gear ρ) : ℝ :=
  ∑ _i : I × Bool, G.charge * rush L.d none

theorem need_total (L : Layout I E) (G : Gear ρ) (k : ℝ) :
    ∑ i, need L G k i = recipeEdge L.d G * L.mass - entries L G -
      k * layoutBlemish L - 2 * k * purchases L := by
  unfold Layout.mass entries layoutBlemish purchases
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [need, bankLimit]
  ring

/-- Exact criterion without any per-slot allocation variables. -/
theorem balance_iff (L : Layout I E) (G : Gear ρ) (R : Tracks A θ) (k : ℝ) :
    Balance L G R clear k ↔
    wind L.d * (L.reward R clear - L.cover - k * layoutError L θ) +
      recipeEdge L.d G * L.mass ≤
        entries L G + G.charge * sweep L.d + 5/4 * k * layoutBlemish L + 2*k*purchases L := by
  rw [Balance, need_total, capacity_total]
  constructor <;> intro h <;> linarith only [h]

theorem balance_of_excess (L : Layout I E) (G : Gear ρ) (R : Tracks A θ)
    {k : ℝ} (hr : 0 < ρ) (hk : 0 ≤ k)
    (he : wind L.d * (L.reward R clear - L.cover - G.charge) +
      recipeEdge L.d G * L.mass ≤ 2*k*purchases L) :
    Balance L G R clear k := by
  have hw := (UpperAbLedgerClutchBudget.1 L.d).2.1.1
  have hw0 : 0 ≤ wind L.d := by linarith only [hw]
  have hc := G.charge_nonneg hr
  have hb : 0 ≤ layoutBlemish L := Finset.sum_nonneg fun _ _ => blemish_ge _
  have ha : 0 ≤ entries L G := by
    have hf : 0 ≤ L.d.fee := by unfold Recipe.fee; split <;> positivity
    exact Finset.sum_nonneg fun _ _ => mul_nonneg hc (mul_nonneg (by norm_num) hf)
  apply (balance_iff L G R k).mpr
  linarith only [he, ha, mul_nonneg hk hb, mul_le_mul_of_nonneg_left (sweep_lower L.d) hc,
    mul_nonneg hw0 (mul_nonneg hk (error_ge L θ))]

/-- The jitter supplies a full factor of X even for a single tile. -/
theorem tax_lower (S : Scene) (d : Recipe) (hj : d.η = jitter S.X) (q : Strip) :
    100 * S.X ≤ q.taxLog d := by
  have hp := mul_pos d.jitter q.pos
  have h : d.η * exp (100*S.X) ≤ 1 := by
    rw [hj]
    exact (le_div_iff₀ (exp_pos _)).mp (jitter_high _)
  have he : exp (100*S.X) ≤ 2*d.N / (d.η*q.ℓ) := by
    rw [le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h q.pos.le, q.short, d.casts]
  exact (Real.le_log_iff_exp_le (div_pos (by linarith [d.casts]) hp)).mpr he

theorem buy_lower (S : Scene) (d : Recipe) (hj : d.η = jitter S.X) (q : Strip) :
    800 * (d.N : ℝ) * S.X * (q.b * q.m)^2 * q.ℓ ≤ buy q * loss q d := by
  rw [purchase]
  have h := mul_le_mul_of_nonneg_left (tax_lower S d hj q)
    (mul_nonneg q.pos.le (sq_nonneg (q.b*q.m)))
  unfold Strip.diag
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d.N : (0:ℝ) ≤ d.N),
    linear_ge q d]

theorem norm_upper (P : Palette) : P.norm ≤ 1 := by
  have hi : Integrable (fun x => exp (-P.wrap x)) P.unif :=
    intable_c P.measurable_wrap.neg.exp.aestronglyMeasurable 1
      (fun x => by rw [abs_of_pos (exp_pos _)]; exact P.expWrap_le x)
  calc
    _ ≤ ∫ _x, (1:ℝ) ∂P.unif := integral_mono hi (integrable_const _) P.expWrap_le
    _ = _ := by simp

theorem weight_lower (C : Cell) (S : Scene) (v : ℝ) (u : C.Tiles S) :
    bank S.X * (C.m / 2) ≤ (C.strip S v u).b * (C.strip S v u).m := by
  have hb : bank S.X ≤ (C.strip S v u).b :=
    le_mul_of_one_le_right (bank_nonneg _)
      (one_le_exp (div_nonneg u.start_mem.1 (by norm_num)))
  have h : 1/2 ≤ exp (-u.start) / S.P.norm := by
    rw [le_div_iff₀ S.P.norm_pos]
    linarith only [norm_upper S.P, add_one_le_exp (-u.start), u.start_mem.2, width_lt_half]
  have hm : C.m/2 ≤ (C.strip S v u).m := by
    change C.m/2 ≤ C.m * (exp (-u.start) / S.P.norm)
    linarith only [mul_le_mul_of_nonneg_left h C.pos.le]
  exact mul_le_mul hb hm (by linarith only [C.pos]) ((bank_nonneg _).trans hb)

theorem lengths (C : Cell) (S : Scene) (v : ℝ) :
    ∑ u, (C.strip S v u).ℓ = width := by
  have h := C.stitch S v (fun _ => 1) (fun _ _ => 1)
    (fun _ => continuous_const) (fun _ _ _ => rfl)
  have he (q : Strip) : (∫ _x in q.band, (1:ℝ)) = q.ℓ := by
    rw [setIntegral_const, Strip.band, Real.volume_real_Ioc_of_le
      (le_add_of_nonneg_right q.pos.le), smul_eq_mul, mul_one, add_sub_cancel_left]
  simp_rw [he] at h
  rw [h, setIntegral_const, band, Real.volume_real_Ioc_of_le width_pos.le,
    sub_zero, smul_eq_mul, mul_one]

theorem cell_purchases (C : Cell) (S : Scene) (v : ℝ) (d : Recipe)
    (hj : d.η = jitter S.X) :
    10^11 * (d.N:ℝ) * S.X^9 * C.m^2 ≤
      ∑ u, buy (C.strip S v u) * loss (C.strip S v u) d := by
  have hx := zero_lt_one.trans_le S.big
  let B := 800 * (d.N:ℝ) * S.X * (bank S.X * (C.m/2))^2
  calc
    _ ≤ B * width := by
      have hp : 0 ≤ (d.N:ℝ) * S.X^9 * C.m^2 := by positivity
      unfold B bank width
      linarith only [hp]
    _ = ∑ u, B * (C.strip S v u).ℓ := by rw [← Finset.mul_sum, lengths]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun u _ => ?_
      apply le_trans _ (buy_lower S d hj _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (bank_nonneg S.X) (by linarith only [C.pos]))
            (weight_lower C S v u) 2) (by positivity)) (C.strip S v u).pos.le

/-- Uniform lower bound for the actual purchase sum. Echo strips only help. -/
theorem picture_purchases (P : Picture I A) :
    10^11 * (P.d.N:ℝ) * P.S.X^9 * P.Q ≤ purchases P.plan := by
  change _ ≤ ∑ i, buy (P.plan.slot i) * loss (P.plan.slot i) P.d
  rw [P.sum_slot (fun q => buy q * loss q P.d), Picture.Q, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hx := zero_lt_one.trans_le P.S.big
  have he := cell_purchases ((P.C i).echo P.e) P.S P.t P.d P.jitter_ok
  exact (cell_purchases (P.C i) P.S P.t P.d P.jitter_ok).trans
    (le_add_of_nonneg_right (le_trans (by positivity) he))

/-- Count each unordered interaction once, keeping both spin signs. -/
def crossSum (P : Picture I A) (R : Tracks A θ) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else P.pair R clear i j) / 2

def allowance (P : Picture I A) : ℝ := (P.d.N:ℝ) * P.S.X^10 * P.Q / 10^13

theorem allowance_paid (P : Picture I A) :
    allowance P ≤ 2 * (P.S.X/10^24) * purchases P.plan := by
  have hx := zero_lt_one.trans_le P.S.big
  have hp : 0 ≤ (P.d.N:ℝ) * P.S.X^10 * P.Q :=
    mul_nonneg (by positivity) P.Q_nonneg
  unfold allowance
  linarith only [hp,mul_le_mul_of_nonneg_left (picture_purchases P) hx.le]

theorem excess_le (P : Picture I A) (R : Tracks A θ) :
    P.plan.reward R clear - P.plan.cover ≤ crossSum P R := by
  unfold crossSum
  rw [P.residual]
  linarith only [mul_nonneg P.z_bound.1 P.area_nonneg,
    mul_nonneg (add_nonneg (by norm_num : (0:ℝ) ≤ 2) P.z_bound.1) P.stake_nonneg]

/-- On a rank picture the extra echo mass is paid by the exact finite-round wind. -/
theorem mass_rank (P : Picture I A) (hm : P.M = P.S.target P.d)
    (hr : P.d.rank = true) (hN : (P.d.N:ℝ) ≤ P.U) :
    P.plan.mass ≤ 4 * wind P.d := by
  have hn := zero_lt_one.trans_le P.d.casts
  have he : exp (-P.e.gap/2) ≤ 1 / (P.d.N:ℝ) := by
    rw [neg_div, exp_neg, one_div]
    apply inv_anti₀ hn
    linarith only [hN,P.span,P.e.large,add_one_le_exp (P.e.gap/2),hn]
  rw [P.mass, hm, Scene.target, ite_eq_left hr, width, wind]
  rw [show 4 * (((P.d.N : ℝ) + 1) / (2 * P.d.N)) = 2*(1+1/(P.d.N:ℝ)) by
    field_simp; ring]
  linarith only [he]

theorem paid_balance (P : Picture I A) (G : Gear ρ) (R : Tracks A θ)
    {c : ℝ} (hρ : 0 < ρ) (hm : P.M = P.S.target P.d)
    (hN : P.d.rank = true → (P.d.N:ℝ) ≤ P.U)
    (hzero : P.d.rank = false → c = 0)
    (hc : P.d.rank = true → G.charge - 4*G.g = -2*c)
    (hcross : crossSum P R + 2*c ≤ allowance P) :
    Balance P.plan G R clear (P.S.X/10^24) := by
  have hx := zero_lt_one.trans_le P.S.big
  have hw := (UpperAbLedgerClutchBudget.1 P.d).2.1
  have hw0 : 0 ≤ wind P.d := by linarith only [hw.1]
  have hdebit : recipeEdge P.d G * P.plan.mass ≤ wind P.d * (G.charge + 2*c) := by
    unfold recipeEdge
    cases h : P.d.rank with
    | false =>
      rw [ite_eq_right (by decide : false ≠ true),zero_mul,hzero h,mul_zero,add_zero]
      exact mul_nonneg hw0 (G.charge_nonneg hρ)
    | true =>
      rw [ite_eq_left rfl]
      have eg : G.charge + 2*c = 4*G.g := by linarith only [hc h]
      rw [eg]
      linarith only [mul_le_mul_of_nonneg_left (mass_rank P hm h (hN h)) G.hg.le]
  have hn : 0 ≤ allowance P := div_nonneg (mul_nonneg (by positivity) P.Q_nonneg) (by norm_num)
  apply balance_of_excess P.plan G R hρ (by positivity)
  change wind P.d * (P.plan.reward R clear - P.plan.cover - G.charge) +
    recipeEdge P.d G * P.plan.mass ≤ _
  linarith only [hdebit, mul_le_mul_of_nonneg_left (excess_le P R) hw0,
    mul_le_mul_of_nonneg_left hcross hw0, mul_le_mul_of_nonneg_right hw.2.1 hn, allowance_paid P]

theorem mass_sq (P : Picture I A) : P.M^2 ≤ (Fintype.card I : ℝ) * P.Q := by
  simpa only [Picture.M, Picture.Q, Finset.card_univ] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (P.C i).m))

/-- A sufficient local test for U1. There is no absolute value or bound on the echo gap. -/
theorem short_of_pairs (P : Picture I A) (R : Tracks A θ) (hU : P.U = P.S.X)
    (hb : ∀ i j, i ≠ j → P.pair R clear i j ≤
      (P.C i).m * (P.C j).m * (P.S.X^9 / 10^13)) :
    crossSum P R ≤ allowance P := by
  have hx := zero_lt_one.trans_le P.S.big
  let B := P.S.X^9 / 10^13
  have hp : 0 ≤ B := by unfold B; positivity
  have hcard : (Fintype.card I : ℝ) ≤ 2 * P.S.X := by
    have h := P.count
    rw [hU,max_eq_left hx.le] at h
    linarith only [h, P.S.big]
  have hq := (mass_sq P).trans (mul_le_mul_of_nonneg_right hcard P.Q_nonneg)
  unfold crossSum
  calc
    _ ≤ (∑ i, ∑ j, (P.C i).m * (P.C j).m * B) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split
      · exact mul_nonneg (mul_nonneg (P.C i).pos.le (P.C j).pos.le) hp
      · exact hb i j ‹_›
    _ = P.M^2 * B / 2 := by
      rw [sq, Picture.M, Finset.sum_mul_sum, Finset.sum_mul]
      simp_rw [Finset.sum_mul]
    _ ≤ _ := by
      have hn := mul_le_mul_of_nonneg_right P.d.casts
        (mul_nonneg (pow_nonneg hx.le 10) P.Q_nonneg)
      unfold allowance
      unfold B at *
      linarith only [hn, mul_le_mul_of_nonneg_right hq hp]

/-- U3 adds the positive rank term only off the diagonal. -/
def tilted (P : Picture I A) (R : Tracks A θ) (t : ℝ) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else
    P.pair R clear i j + (P.C i).m * (P.C j).m * (width^2 * t)) / 2

theorem tilted_eq (P : Picture I A) (R : Tracks A θ) (t : ℝ) :
    tilted P R t = crossSum P R + (P.M^2 - P.Q) * (width^2 * t) / 2 := by
  let z := width^2 * t
  have term (i j : I) :
      (if i=j then 0 else P.pair R clear i j + (P.C i).m*(P.C j).m*z) =
        (if i=j then 0 else P.pair R clear i j) + (P.C i).m*(P.C j).m*z -
          (if i=j then (P.C i).m^2*z else 0) := by
    by_cases h : i = j
    · subst j; simp only [↓reduceIte]; ring
    · simp only [ite_eq_right h]; ring
  have h1 : ∑ i, ∑ j, (P.C i).m*(P.C j).m*z = P.M^2*z := by
    rw [sq, Picture.M, Finset.sum_mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
  have h2 : ∑ i, (P.C i).m^2*z = P.Q*z := by rw [Picture.Q, Finset.sum_mul]
  unfold tilted crossSum
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => term i j]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [h1, h2]
  unfold z
  ring

theorem rank_of_tilted (P : Picture I A) (R : Tracks A θ) {t : ℝ}
    (hM : P.M = 20) (hX : 10^13 * t ≤ P.S.X)
    (hb : tilted P R t ≤ allowance P / 2) :
    crossSum P R + 2*t ≤ allowance P := by
  have hx := P.S.big
  have hn : P.S.X ≤ (P.d.N:ℝ) * P.S.X^10 :=
    (le_self_pow₀ hx (by decide : (10:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) P.d.casts)
  have h := mul_le_mul_of_nonneg_right (hX.trans hn) P.Q_nonneg
  have hp : 0 ≤ allowance P := div_nonneg (mul_nonneg (by positivity) P.Q_nonneg) (by norm_num)
  rw [tilted_eq, hM, width] at hb
  unfold allowance at *
  linarith only [h,hp,hb]

end Conjectures.Bsd.WindowU
