import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M18Edge

/-!
ShaAV EdgeCollisionV port part 19/20 (9 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Raw ===
/-!
## The probed game compared to classical switch risk
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Bin
open MeasureTheory
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L} (b : Bin D)

def leftPrice (p : Param) (s z r : ℝ) := exp ((z - s*r)/ρ p)
def rightPrice (p : Param) (s z x : ℝ) := exp ((s*x - z)/θ p)

def classical (s z : ℝ) :=
  b.E fun w => min (leftPrice p s z (D.R w)) (rightPrice p s z (D.X w))

lemma classical_int (s) : Integrable (b.classical s) :=
  b.E.integrable fun _ => integrable_tent ..

lemma classical_integral (s) : (∫ z, b.classical s z) = b.free s := by
  change (∫ z, b.E (fun w => tent p (s * D.R w) (s * D.X w) z)) = _
  rw [b.E.integral (f := fun z w => tent p (s * D.R w) (s * D.X w) z)
    (fun w => integrable_tent ..)]
  exact b.E.congr fun w => by rw [integral_tent, mul_sub]

variable (n : ℕ)

/-- Probed game. -/
def test (s : ℝ) := (b.X.kick s (D.reg (b.j n))).game

variable {s c : ℝ}

lemma post_total (hs : 0 < s) (l) {k f} (h : D.Reads k (D.probe l) f) (z : ℝ) :
    exp (-α p l * z) * b.postM n l s (D.probe l) b.I.snd =
      b.m l b.I.snd * D.law k (fun w => exp (α p l * (s*f w - z))) := by
  have g := b.post_gate n l s (D.probe_cap l) (D.probe_lives l) D.base.top_mem
  rw [gate_top, h.mass (D.reads_top k) (α_ne p l) hs.le (D.probe_cap _)] at g
  rw [g, mul_left_comm, ← Read.mul]
  congr 1
  refine Read.congr _ fun w => ?_
  rw [one_mul, ← exp_add]
  ring_nf

lemma root_total (hs : 0 < s) (i : ι) (z) :
    D.law (some i) (fun w => leftPrice p s z (D.R w)) =
      (b.test n s).cost b.I z b.I.snd := by
  have g := b.post_total n hs none (D.reads_R (some i)) z
  rw [m_root, one_mul, α, neg_neg, one_div_mul_eq_div] at g
  rw [Game.cost_snd]
  refine (D.law _).congr ?_ |>.trans g.symm
  intro w
  unfold leftPrice
  ring_nf

lemma end_total (hs : 0 < s) (z) :
    b.E (fun w => rightPrice p s z (D.X w)) =
      (b.test n s).cost b.I z b.I.fst := by
  rw [E_run, Game.cost_fst, test, Lab.d_b, Finset.mul_expect]
  refine avg_congr fun i => ?_
  have g := b.post_total n hs (some i) (D.reads_X (some i)) z
  simp only [α, neg_mul, one_div_mul_eq_div] at g
  rw [neg_div]
  exact g.symm

lemma classical_snd (hs : 0 < s) (z) :
    b.classical s z ≤ (b.test n s).cost b.I z b.I.snd := by
  have g : b.classical s z ≤ b.E (fun w => leftPrice p s z (D.R w)) :=
    b.E.mono fun _ => min_le_left ..
  refine g.trans ?_
  simp_rw [E_run, b.root_total n hs, ← Finset.expect_mul]
  exact mul_le_of_le_one_left ((b.test n s).cost_nn _ _ b.I.snd_mem)
    (by simpa [Lab.d_b] using! b.btotal_le)

lemma classical_fst (hs : 0 < s) (z) :
    b.classical s z ≤ (b.test n s).cost b.I z b.I.fst := by
  rw [← b.end_total n hs]
  exact b.E.mono fun _ => min_le_right ..

/-- Shock at a common threshold. -/
def play (c z : ℝ) := b.shock n c (shift (D.probe none) (-z))
  (fun i => shift (D.probe (some i)) (-z))

lemma play_eq (hc : 0 < c) (z x) :
    b.play n c z x =
      ((b.test n (b.t*c)).cost b.I (b.t*c*z) x -
       (b.test n (b.t*c)).cost b.I (b.t*c*z) b.I.fst) / (K p * (b.t*c)) := by
  have u :=
    (show (𝔼 i, b.postM n (some i) (b.t*c) (D.probe (some i)) x) =
      (b.test n (b.t*c)).b x - (b.test n (b.t*c)).b b.I.fst from Finset.expect_sub_distrib ..)
  simp only [play, shock, b.post_shift n _ (mul_pos b.pos hc) (D.probe_cap _), α, neg_mul,
    one_div_mul_eq_div, mul_neg, neg_neg, ← Finset.mul_expect, u]
  rw [Game.cost, Game.cost, neg_div,
    show b.postM n none (b.t*c) (D.probe none) x =
      (b.test n (b.t*c)).a x - (b.test n (b.t*c)).a b.I.fst from rfl]
  ring

/-- Normalized call on classical prices (bottom excess). -/
def cash (s z : ℝ) :=
  b.E fun w => max ((rightPrice p s (s*z) (D.X w) - leftPrice p s (s*z) (D.R w)) /
    (K p * s)) 0

/-- Normalized excess at scaled threshold. -/
def excess (s z : ℝ) :=
  ((b.test n s).risk b.I (s*z) - b.classical s (s*z)) / (K p * s)

lemma cash_eq (hs : 0 < s) (z) :
    b.cash s z =
      ((b.test n s).cost b.I (s*z) b.I.fst - b.classical s (s*z)) / (K p * s) := by
  rw [← b.end_total n hs, classical, ← Read.sub, ← Read.div]
  refine b.E.congr fun w => ?_
  rw [← zero_div (K p*s), max_div_div_right (mul_pos (K_pos p) hs).le]
  rw [sub_inf, sub_self]

lemma excess_eq (hc : 0 < c) {z x}
    (h : (b.test n (b.t*c)).Opt b.I (b.t*c*z) x) :
    b.excess n (b.t*c) z = b.play n c z x + b.cash (b.t*c) z := by
  rw [excess, h.risk, b.play_eq n hc, b.cash_eq n (mul_pos b.pos hc), ← add_div,
    sub_add_sub_cancel]

lemma band_probe (hs : 0 < s) :
    (b.test n s).Band b.I (-(b.t^4)-s*M p) (s*M p) := by
  simpa using! b.band.perturb (b.X.near_kick hs.le (D.reg_bound (b.j n)))

lemma excess_tail (hs : 0 < s) (ht : b.t^4 ≤ s*M p) {z}
    (hz : z ∉ Set.Icc (-(2*M p)) (2*M p)) :
    0 ≤ b.excess n s z := by
  refine div_nonneg (sub_nonneg.mpr ?_) (mul_pos (K_pos p) hs).le
  rcases (show z < -(2*M p) ∨ 2*M p < z from
    (not_and_or.mp hz).imp not_le.mp not_le.mp) with h|h
  · have l : s*z ≤ -(b.t^4)-s*M p := by
      linear_combination s * h.le + ht
    exact (b.classical_snd n hs _).trans_eq ((b.band_probe n hs).low.lower l).risk.symm
  · have l : s*M p ≤ s*z := mul_le_mul_of_nonneg_left (by linarith [M_pos p]) hs.le
    exact (b.classical_fst n hs _).trans_eq ((b.band_probe n hs).high.higher l).risk.symm

lemma excess_int (hs : 0 < s) : Integrable (b.excess n s) :=
  ((((b.test n s).risk_int b.I).sub (b.classical_int s)).comp_mul_left' hs.ne').div_const _

lemma excess_integral (hs : 0 < s) :
    K p * (∫ z, b.excess n s z) =
      ((b.test n s).value b.I - b.free s) / s^2 := by
  unfold excess
  rw [integral_div, Measure.integral_comp_mul_left
        (fun z => (b.test n s).risk b.I z - b.classical s z) s,
    integral_sub ((b.test n s).risk_int _) (b.classical_int s),
    abs_of_pos (inv_pos.mpr hs), classical_integral, smul_eq_mul, Game.value]
  have := K_pos p
  field_simp

/-- Localized gain (cash plus excess, on the bounded window for the latter). -/
def gain (s : ℝ) :=
  (b.free s - 1) / s^2 + K p * ∫ z in Set.Icc (-(2*M p)) (2*M p), b.excess n s z

lemma gain_le (hs : 0 < s) (ht : b.t^4 ≤ s*M p) :
    b.gain n s ≤ ((b.test n s).value b.I - b.X.game.value b.I) / s^2 := by
  have h : (∫ z in Set.Icc (-(2*M p)) (2*M p), b.excess n s z) ≤ ∫ z, b.excess n s z :=
    LE.le.trans_eq (le_add_of_nonneg_right
      (setIntegral_nonneg measurableSet_Icc.compl fun _ hz => b.excess_tail n hs ht hz))
      (integral_add_compl measurableSet_Icc (b.excess_int n hs))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (K_pos p).le)).trans ?_
  rw [b.excess_integral n hs, ← add_div, add_comm, sub_add_sub_cancel]
  exact div_le_div_of_nonneg_right (sub_le_sub_left b.value_le _) (sq_nonneg _)

end OAI.NumberTheory.ShaFiniteness.Thermal.Bin
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Raw ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Shear.Compare ===
/-!
## Simultaneous comparison via shear
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ) {c a : ℝ}

lemma Q_sorts (hc : 0 < c) (ha : 0 < a) : Sorts (r.ν none) (r.Q n c a) where
  nn := r.Q_nn n hc ha
  cont := r.Q_cont n c a
  sub := r.Q_sub n hc ha
  slope := by intros; unfold Q; ring
  low := by
    filter_upwards [eventually_all.mpr fun w => eventually_le_atBot (D.switch a w)] with z hz
    have e : r.call a z = r.E (fun w => D.switch a w - z) :=
      r.E.congr fun w => max_eq_left (sub_nonneg.mpr (hz w))
    rw [r.Q_top n hc ha, e, Read.sub, E_switch, E_const]
    ring
  high := by
    filter_upwards [eventually_all.mpr fun w => eventually_ge_atTop (D.switch a w)] with z hz
    rw [Q_bot]
    exact (r.E.congr fun w => max_eq_right (sub_nonpos.mpr (hz w))).trans r.E.zero

variable (X : Track r.Tan)

lemma cell_zero (hc : 0 < c) (ha : 0 < a) (j z x) (h : r.Q n c a z x = 0) :
    r.cell n c a j z x = 0 := by
  rw [← sum_cell, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => r.cell_nn n hc ha _ z x)] at h
  exact h _ (Finset.mem_univ _)

lemma int_cell (hc : 0 < c) (ha : 0 < a) (j) :
    Integrable fun z => r.cell n c a j z (X z) :=
  X.integrable (r.cell_cont n c a j)
    ((r.Q_sorts n hc ha).low.mono fun _ => r.cell_zero n hc ha _ _ _)
    ((r.Q_sorts n hc ha).high.mono fun _ => r.cell_zero n hc ha _ _ _)

def loom : Loom r.Tan D.count where
  wall := r.wall n
  mono := r.wall_mono n
  zero := r.wall_zero n
  last := r.wall_last n
  shift j := θ p * D.score j
  anti _ _ h := mul_le_mul_of_nonneg_left (D.score_anti.antitone h) (θ_pos p).le

abbrev shear := (r.loom n).shear X

lemma shear_error : error (r.ν none) X (r.shear n X) ≤ 2 * (θ p * M p) := by
  have h : ∀ j, |(r.loom n).shift j| ≤ θ p * M p := by
    intro j
    change |θ p * D.score j| ≤ _
    rw [abs_mul, abs_of_pos (θ_pos p)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (D.R_bound (j,j))) (θ_pos p).le
  simpa using (r.loom n).shear_error X (r.ν none) (mul_pos (θ_pos p) (M_pos p)).le h

private def tile (c : ℝ) (j : D.Slot) (z) :=
  r.cell n c 2 j (z+(r.loom n).shift j) (X z)

private lemma int_tile (hc : 0 < c) (j) : Integrable (r.tile n X c j) := by
  let b := (r.loom n).shift j
  refine ((r.int_cell n (X.later (-b)) hc two_pos j).comp_add_right b).congr (Filter.Eventually.of_forall fun z => ?_)
  simp [tile, Track.later, b]

lemma int_tilted (hc : 0 < c) : Integrable (fun z => r.tilted n c z (X z)) :=
  integrable_finsetSum _ fun _ _ => r.int_tile n X hc _

private lemma charge (hc : 0 < c) (z) :
    r.Q n c 2 z (r.shear n X z) ≤
      ∑ j, r.tile n X c j (z + -(r.loom n).shift j) := by
  unfold tile
  simp only [neg_add_cancel_right, cell, Finset.sum_add_distrib, sum_ribbon]
  rw [← Q_bot (n := n) (c := c), ← sub_le_iff_le_add]
  exact (r.loom n).charge _ ((r.loom n).thread_anti X z) (r.Q_sub n hc two_pos z)

def loss (c a : ℝ) := ∫ z, r.Q n c a z (X z)

lemma shear_cost (hc : 0 < c) :
    r.loss n (r.shear n X) c 2 ≤ ∫ z, r.tilted n c z (X z) := by
  change _ ≤ ∫ z, ∑ j, r.tile n X c j z
  apply (integral_mono ((r.Q_sorts n hc two_pos).integrable _)
    (integrable_finsetSum _ fun j _ =>
      (r.int_tile n X hc j).comp_add_right _) (r.charge n X hc)).trans_eq
  rw [integral_finsetSum _ (fun j _ => (r.int_tile n X hc j).comp_add_right _),
      integral_finsetSum _ (fun j _ => r.int_tile n X hc j)]
  simp only [integral_add_right_eq_self]

lemma shear_small (hc : 0 < c) :
    r.loss n (r.shear n X) c 2 ≤ r.loss n X c 1 :=
  (r.shear_cost n X hc).trans (integral_mono (r.int_tilted n X hc)
    ((r.Q_sorts n hc one_pos).integrable X) fun _ => r.tilted_lower_scale n hc ..)

lemma shear_large (hc : 0 < c) :
    r.loss n (r.shear n X) c 2 ≤ 2 * r.loss n X (2*c) 1 := by
  rw [loss, loss, ← integral_const_mul]
  exact (r.shear_cost n X hc).trans (integral_mono (r.int_tilted n X hc)
    (((r.Q_sorts n (mul_pos two_pos hc) one_pos).integrable X).const_mul 2)
    fun _ => r.tilted_upper_scale n hc ..)

/-- Sorting at doubled-root scale compares two tracks trained at adjacent scales. -/
lemma adjacent (Y) (hc : 0 < c) {t} (ht : 0 < t) :
    error (r.ν none) (r.shear n X) (r.shear n Y) ≤
      2*t + (2/t) * (2 * r.loss n X (2*c) 1 + r.loss n Y c 1) := by
  apply ((r.Q_sorts n hc two_pos).bound _ _ ht).trans
  rw [ν_total, ν_bot, sub_zero, mul_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (r.shear_large n X hc) (r.shear_small n Y hc)) (by positivity)) _

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Shear.Compare ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Minimum ===
/-!
## Passing test optimizers to the tangent

At any convergent thresholds the fresh-perturbation optimizers have
finite limiting charge (by comparison with the bottom cut). Thus
the limiting excess attains the minimum regret there.
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

omit [FlagTheory.{u}] in
private lemma limit_spread (p : Param) {B : Type*} {u : Filter B} {s z : B → ℝ} {t}
    (hs : Tendsto s u (𝓝 0)) (hp : ∀ b, 0 < s b) (hz : Tendsto z u (𝓝 t)) (x y : ℝ) :
    Tendsto (fun b =>
      (Bin.rightPrice p (s b) (s b*z b) x - Bin.leftPrice p (s b) (s b*z b) y) /
        (K p * s b)) u (𝓝 (ρ p*x + θ p*y - t)) := by
  rw [show ρ p*x + θ p*y - t = (ρ p * (x-t)) - (θ p * (t-y)) by
    linear_combination t * ρ_add_θ p]
  refine ((pulse_limit (K p) hs ((hz.const_sub x).const_mul (ρ p))).sub
    (pulse_limit (K p) hs ((hz.sub_const y).const_mul (θ p)))).congr fun b => ?_
  rw [pulse_div (K_pos p).ne' (hp b).ne', pulse_div (K_pos p).ne' (hp b).ne',
    ← sub_div, sub_sub_sub_cancel_right, mul_left_comm (s b) (ρ p), mul_left_comm (s b) (θ p),
    ← mul_assoc, K_ρ, ← mul_assoc (K p), K_θ]
  rw [one_div_mul_eq_div, one_div_mul_eq_div, mul_sub, mul_sub, Bin.leftPrice, Bin.rightPrice]

namespace Bin
variable (b : Bin D) (n : ℕ)

lemma exists_best (s z : ℝ) :
    ∃ x ∈ D.box (b.j (n+1)), (b.test n s).Opt b.I (s*z) x :=
  Lab.optimal _ ((b.supp (n+1)).kick (D.reg_supported (b.inc (Nat.lt_succ_self n))) s)
    (b.left _) (b.right _) _

def best (s z : ℝ) := (b.exists_best n s z).choose

lemma best_mem (s z) {k} (h : n < k) : b.best n s z ∈ D.box (b.j k) :=
  D.box_mono (b.inc.monotone h) (b.exists_best n s z).choose_spec.1

lemma best_opt (s z) : (b.test n s).Opt b.I (s*z) (b.best n s z) :=
  (b.exists_best n s z).choose_spec.2

lemma best_anti {s} (hs : 0 < s) : Antitone (b.best n s) := by
  intro z z' h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (b.best_opt n s z).antitone (b.best_opt n s z') (Lab.strict _ _)
    (mul_lt_mul_of_pos_left h hs)

lemma best_play {c} (hc : 0 < c) (z) {x} (hx : x ∈ b.I) :
    b.play n c z (b.best n (b.t*c) z) ≤ b.play n c z x := by
  rw [b.play_eq n hc, b.play_eq n hc, ← (b.best_opt ..).risk]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (Game.risk_le_cost _ _ _ hx) _)
    (mul_pos (K_pos p) (mul_pos b.pos hc)).le

lemma best_nonpos {c} (hc : 0 < c) (z) : b.play n c z (b.best n (b.t*c) z) ≤ 0 :=
  (b.best_play n hc z b.I.fst_mem).trans_eq (by rw [b.play_eq n hc, sub_self, zero_div])

def feePart (n : ℕ) (c z : ℝ) (x : L) (l : Option ι) :=
  b.reply n l (b.t*c) (shift (D.probe l) (-z)) x

lemma play_split {c} (hc : 0 < c) (z x) :
    b.play n c z x = b.charge x / c - θ p * b.feePart n c z x none -
      ρ p * (𝔼 i, b.feePart n c z x (some i)) :=
  b.shock_eq n hc ..

end Bin

namespace Frame
variable (r : Frame D) (n : ℕ) {c : ℝ}
  {z : Bin D → ℝ} {t : ℝ}

lemma lim_cash (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) :
    Tendsto (fun b => b.cash (b.t*c) (z b)) r.u (𝓝 (r.call 1 t)) := by
  refine r.lim_E fun w => ?_
  rw [Input.switch, one_mul]
  exact (limit_spread p (r.lim_scale c) (fun b => mul_pos b.pos hc) hz ..).max tendsto_const_nhds

lemma best_finite (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) :
    ∃ v, Tendsto (fun b => b.charge (b.best n (b.t*c) (z b))) r.u (𝓝 v) := by
  let x (b : Bin D) := b.best n (b.t*c) (z b)
  have hx (b) : x b ∈ b.I := (b.best_opt ..).mem
  have tf (l) : ∃ v, Tendsto (fun b => b.feePart n c (z b) (x b) l) r.u (𝓝 v) :=
    ⟨_, r.lim_shift n l hc (D.probe_cap _) hz.neg hx⟩
  choose v hv using tf
  refine converges_between (tendsto_const_nhds (x := 0))
    ((((hv none).const_mul (θ p)).add
      ((tendsto_avg fun i => hv (some i)).const_mul (ρ p))).mul_const c)
    fun b => ⟨b.charge_nn (hx b), (div_le_iff₀ hc).mp ?_⟩
  have g := b.best_nonpos n hc (z b)
  rwa [b.play_split n hc, sub_sub, sub_nonpos] at g

lemma lim_test (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) (x : r.Tan) :
    Tendsto (fun b => b.play n c (z b) (x.val b) + b.cash (b.t*c) (z b))
      r.u (𝓝 (r.Q n c 1 t x)) := by
  have h (l) : Tendsto (fun b => b.feePart n c (z b) (x.val b) l) r.u
      (𝓝 (r.P n l c x + (-t) * r.ν l x)) :=
    r.lim_shift n l hc (D.probe_cap _) hz.neg x.mem
  simp_rw [Bin.play_split _ _ hc]
  rw [Q, H_one]
  refine Tendsto.add ?_ (r.lim_cash hc hz)
  have g := (((r.lim_h x).div_const c).sub ((h none).const_mul (θ p))).sub
    ((tendsto_avg fun i => h (some i)).const_mul (ρ p))
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ν_avg] at g
  convert g using 2
  linear_combination -(t * r.ν none x) * ρ_add_θ p

def picked (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) : r.Tan where
  val b := b.best n (b.t*c) (z b)
  mem b := (b.best_opt ..).mem
  depth := (eventually_gt_atTop n).mono fun _ h b => b.best_mem n _ _ h
  finite := r.best_finite n hc hz

lemma picked_opt (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) (x : r.Tan) :
    r.Q n c 1 t (r.picked n hc hz) ≤ r.Q n c 1 t x :=
  le_of_tendsto_of_tendsto' (r.lim_test n hc hz _) (r.lim_test n hc hz x)
    fun b => add_le_add_left (b.best_play n hc _ (x.mem b)) _

/-- An antitone family of exact optimizers in the tangent. -/
def route (hc : 0 < c) (z : ℝ) :=
  r.picked n hc (tendsto_const_nhds (x := z))

lemma route_anti (hc : 0 < c) : Antitone (r.route n hc) :=
  fun _ _ h b => b.best_anti n (mul_pos b.pos hc) h

/-- Optimal regret. -/
def q (c z : ℝ) := ⨅ x, r.Q n c 1 z x

lemma q_picked (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) :
    r.q n c t = r.Q n c 1 t (r.picked n hc hz) :=
  IsLeast.csInf_eq ⟨Set.mem_range_self _, by rintro _ ⟨x,rfl⟩; exact r.picked_opt n hc hz x⟩

lemma q_route (hc : 0 < c) (t) :
    r.q n c t = r.Q n c 1 t (r.route n hc t) :=
  r.q_picked n hc tendsto_const_nhds

lemma q_le (hc : 0 < c) (t x) : r.q n c t ≤ r.Q n c 1 t x := by
  rw [r.q_route n hc]
  exact r.picked_opt n hc _ _

lemma q_nn (hc : 0 < c) (t) : 0 ≤ r.q n c t := by
  rw [r.q_route n hc]
  exact r.Q_nn n hc one_pos ..

lemma q_lip (hc : 0 < c) (s t) :
    r.q n c s ≤ r.q n c t + 2 * |s - t| := by
  rw [r.q_route n hc t]
  exact (r.q_le n hc s _).trans (r.Q_lip ..)

lemma q_cont (hc : 0 < c) : Continuous (r.q n c) := by
  refine LipschitzWith.continuous (K := 2) (LipschitzWith.of_dist_le_mul fun s t => ?_)
  have h := r.q_lip n hc t s
  rw [abs_sub_comm] at h
  simp only [Real.dist_eq, abs_le, NNReal.coe_ofNat]
  constructor <;> linarith [r.q_lip n hc s t]

lemma lim_excess (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) :
    Tendsto (fun b => b.excess n (b.t*c) (z b)) r.u (𝓝 (r.q n c t)) := by
  rw [r.q_picked n hc hz]
  refine (r.lim_test n hc hz (r.picked n hc hz)).congr fun b => ?_
  exact (b.excess_eq n hc (b.best_opt n _ _)).symm

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Minimum ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Limit ===
/-!
## Passing the multiscale budget to the tangent

Over the bounded threshold window, convergence of the excess is
uniform and the integral of minimum regret therefore enters the
second-order gain. This gives small total budgets both for guessing and
for regret (at each dyadic scale and each probe).
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open MeasureTheory
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L} (r : Frame D) (n : ℕ)

/-- Integrated regret on the window. -/
def bill (c : ℝ) := ∫ z in Set.Icc (-(2*M p)) (2*M p), r.q n c z

lemma bill_nn {c} (hc : 0 < c) : 0 ≤ r.bill n c :=
  integral_nonneg (r.q_nn n hc)

lemma lim_gain {c} (hc : 0 < c) :
    Tendsto (fun b => b.gain n (b.t*c)) r.u (𝓝 (r.baseline + K p * r.bill n c)) := by
  refine (r.lim_free hc).add (Tendsto.const_mul _ ?_)
  let s := Set.Icc (-(2*M p)) (2*M p)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let d := ε / (volume.real s + 1)
  have dp : 0 < d := by unfold d; positivity
  have h : ∀ᶠ b in r.u, ∀ z ∈ s, dist (b.excess n (b.t*c) z) (r.q n c z) < d := by
    refine ultra_uniform isCompact_Icc fun _ _ z _ hz => ?_
    have e := (r.lim_excess n hc hz).dist (((r.q_cont n hc).tendsto _).comp hz)
    rw [dist_self] at e
    exact e.eventually (gt_mem_nhds dp)
  filter_upwards [h] with b hb
  rw [bill, dist_eq_norm, ← integral_sub
    (b.excess_int n (mul_pos b.pos hc)).integrableOn
    ((r.q_cont n hc).continuousOn.integrableOn_compact isCompact_Icc)]
  refine (norm_setIntegral_le_of_norm_le_const (C := d)
    (s := s) isCompact_Icc.measure_lt_top (fun z hz => ?_)).trans_lt ?_
  · rw [← dist_eq_norm]
    exact (hb z hz).le
  · refine (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) dp).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)

theorem bill_budget :
    ∀ᶠ b in r.u,
      K p * (𝔼 k : Scales p, r.bill n (scale k)) + b.aux b.I ≤ 5 * δ p := by
  have step (c) (hc : 0 < c) :
      ∀ᶠ b in r.u, (1/2 - 2*δ p) + K p * r.bill n c ≤
        ((b.test n (b.t*c)).value b.I - b.X.game.value b.I) / (b.t*c)^2 := by
    have h : Tendsto (fun b => b.t^3) r.u (𝓝 0) := by simpa using r.lim.pow 3
    filter_upwards [
      (r.lim_gain n hc).eventually (le_mem_nhds (add_lt_add_left
        (show 1/2 - 2*δ p < r.baseline by linarith [r.baseline_ge, δ_pos p]) _)),
      h.eventually (ge_mem_nhds (mul_pos hc (M_pos p)))]
      with b hb ht
    refine hb.trans (b.gain_le n (mul_pos b.pos hc) ?_)
    rw [mul_assoc, show b.t^4 = b.t * b.t^3 by ring]
    exact mul_le_mul_of_nonneg_left ht b.pos.le
  filter_upwards [eventually_all.mpr (fun k : Scales p => step _ (scale_pos k))]
    with b hb
  have e := (add_le_add_left (avg_le hb) (b.aux b.I)).trans_lt (b.pays n)
  have := δ_pos p
  replace e := e.trans_le (mul_le_of_le_one_right (by positivity) b.value_le)
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at e
  linarith

lemma aux_small : ∀ᶠ b in r.u, b.aux b.I ≤ 5 * δ p :=
  (r.bill_budget 0).mono fun _ hb => le_of_add_le_of_nonneg_right hb
    (mul_nonneg (K_pos p).le (avg_nn fun k => r.bill_nn _ (scale_pos k)))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
lemma bill_small (k : Scales p) : r.bill n (scale k) ≤ 1 / p.P^850 := by
  obtain ⟨b,hb⟩ := (r.bill_budget n).exists
  have h := (le_div_iff₀' (K_pos p)).mpr
    (le_of_add_le_of_nonneg_left hb (b.budget.nn _))
  refine (single_le_avg (fun i : Scales p => r.bill_nn n (scale_pos i)) k).trans
    ((mul_le_mul_of_nonneg_left h (N_pos _).le).trans ?_)
  simp only [N, Scales, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have hδt : δ p = 1 / p.P ^ 1000 := by exact δ_eq p
  have hθt : θ p = 1 / p.P ^ 80 := by exact θ_eq p
  have hK : 1 / K p ≤ 1 / p.P ^ 80 := by
    rw [K_eq, one_div_one_div, hθt]
    exact mul_le_of_le_one_left (one_div_pos.mpr (pow_pos p.P_pos _)).le (ρ_lt_one p).le
  have hP2 : (2 : ℝ) ≤ p.P := Edge.P_ge_two p
  have hst : ((steps p : ℝ) + 1) ≤ 2 * p.P ^ 110 := by
    have hc : (steps p : ℝ) ≤ p.P ^ 110 + 1 := (Nat.ceil_lt_add_one (pow_nonneg p.P_pos.le 110)).le
    have h1 : (2 : ℝ) ≤ p.P ^ 110 := hP2.trans (le_self_pow₀ (by linarith only [hP2]) (by omega))
    linarith only [hc, h1]
  calc ((steps p : ℝ) + 1) * (5 * δ p / K p)
      ≤ (2 * p.P ^ 110) * (5 * (1 / p.P ^ 1000) * (1 / p.P ^ 80)) := by
          rw [div_eq_mul_one_div, ← hδt]; have := (δ_pos p).le; have := (K_pos p).le; gcongr
    _ = 10 * p.P ^ 110 / p.P ^ 1080 := by ring_nf
    _ = 10 / p.P ^ 970 := by field_simp [p.P_pos.ne']
    _ ≤ 1 / p.P ^ 850 := Edge.c_div_P_pow p (by linarith only [Edge.P_ge_100 p]) (by decide)

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Limit ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Prediction.Cohere ===
/-!
## Coherence across scales

Train a track at each scale by sampling exact minimum routes.
Shear all of them (fixed loom, independent of scale), telescope once,
then unshear paying just two interleaving errors.
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)

lemma Q_out {X} (bx : Boxed p X) {c} (hc : 0 < c) {z} (hz : z ∉ strip p) :
    r.Q n c 1 z (X z) = 0 := by
  rcases outside hz with h|h
  · rw [bx.lo h, r.Q_low n hc (by linarith [M_pos p])]
  · rw [bx.hi h, r.Q_high n _ (by linarith [M_pos p])]

/-- Trained at the k-th scale. -/
def model (k : ℕ) := train p (r.route_anti n (scale_pos k))

lemma model_box (k) : Boxed p (r.model n k) := train_box ..

lemma model_in (k) {z} (hz : z ∈ strip p) :
    r.Q n (scale k) 1 z (r.model n k z) ≤ r.q n (scale k) z + 4 * δ p := by
  rw [model, train_in _ _ hz]
  apply (r.Q_lip n _ _ _ (snap p z * δ p) _).trans
  rw [← q_route]
  have h := r.q_lip n (scale_pos k) (snap p z * δ p) z
  rw [abs_sub_comm] at h
  linarith [snap_err p z]

set_option maxRecDepth 20000 in
lemma model_loss {k} (hk : k ≤ steps p) :
    r.loss n (r.model n k) (scale k) 1 ≤ 1/p.P^800 := by
  have hc := scale_pos k
  have iq : IntegrableOn (r.q n (scale k)) (strip p) :=
    (r.q_cont n hc).continuousOn.integrableOn_compact isCompact_Icc
  have ic : IntegrableOn (fun _ => 4 * δ p) (strip p) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  rw [loss, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ => r.Q_out n (r.model_box n k) hc)]
  apply (setIntegral_mono_on
    ((r.Q_sorts n hc one_pos).integrable _).integrableOn
    (iq.add ic) measurableSet_Icc (fun _ hz => r.model_in n k hz)).trans
  rw [integral_add' iq ic, strip_const]
  change r.bill n _ + _ ≤ _
  refine (add_le_add_left (r.bill_small n ⟨k,Nat.lt_succ_of_le hk⟩) _).trans ?_
  have hδt : δ p = 1 / p.P ^ 1000 := by exact δ_eq p
  have hM : M p = p.P ^ 2 := rfl
  rw [hδt, hM]
  have h1 : 4 * p.P ^ 2 * (4 * (1 / p.P ^ 1000)) = 16 / p.P ^ 998 := by
    field_simp [p.P_pos.ne']; norm_num
  rw [h1]
  have h2 : (16 : ℝ) / p.P ^ 998 ≤ 1 / p.P ^ 850 := Edge.c_div_P_pow p (by linarith only [Edge.P_ge_100 p]) (by decide)
  calc 1 / p.P ^ 850 + 16 / p.P ^ 998 ≤ 1 / p.P ^ 850 + 1 / p.P ^ 850 := by gcongr
    _ = 2 / p.P ^ 850 := by ring
    _ ≤ 1 / p.P ^ 800 := Edge.c_div_P_pow p (Edge.P_ge_two p) (by decide)

def sheared (k) := r.shear n (r.model n k)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
lemma link {k} (hk : k+1 ≤ steps p) :
    error (r.ν none) (r.sheared n k) (r.sheared n (k+1)) ≤ 1/p.P^390 := by
  have ht : 0 < 1/p.P^400 := one_div_pos.mpr (pow_pos p.P_pos _)
  refine (r.adjacent n _ _ (scale_pos (k+1)) ht).trans ?_
  rw [scale_succ]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (r.model_loss n (Nat.le_of_succ_le hk)) zero_le_two)
    (r.model_loss n hk)) (by positivity)) _).trans
  have hP10 : (10 : ℝ) ≤ p.P := Edge.P_ge_ten p
  have heq : 2 * (1 / p.P ^ 400) + 2 / (1 / p.P ^ 400) * (2 * (1 / p.P ^ 800) + 1 / p.P ^ 800) = 8 / p.P ^ 400 := by
    field_simp [p.P_pos.ne']; norm_num
  rw [heq]
  exact Edge.c_div_P_pow p (by linarith only [hP10]) (by decide)

lemma walk_links {k} (hk : k ≤ steps p) :
    error (r.ν none) (r.sheared n 0) (r.sheared n k) ≤ k * (1/p.P^390) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_one_mul]
    exact (error_triangle ..).trans (add_le_add (ih (Nat.le_of_succ_le hk)) (r.link n hk))

/-- The common predictor. -/
abbrev predictor := r.model n (steps p)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
lemma cohere :
    error (r.ν none) (r.model n 0) (r.predictor n) ≤ 1/p.P^76 := by
  have tri := (error_triangle ..).trans (add_le_add (r.shear_error n (r.model n 0))
    ((error_triangle ..).trans (add_le_add (r.walk_links n le_rfl)
      ((error_symm ..).trans_le (r.shear_error n (r.predictor n))))))
  refine tri.trans ?_
  have hθt : θ p = 1 / p.P ^ 80 := by exact θ_eq p
  have hM : M p = p.P ^ 2 := rfl
  have hsh : 2 * (θ p * M p) = 2 / p.P ^ 78 := by
    rw [hθt, hM]; field_simp [p.P_pos.ne']
  have hst : (steps p : ℝ) ≤ 2 * p.P ^ 110 := by
    have hc : (steps p : ℝ) ≤ p.P ^ 110 + 1 := (Nat.ceil_lt_add_one (pow_nonneg p.P_pos.le 110)).le
    have h1 : (1 : ℝ) ≤ p.P ^ 110 := one_le_pow₀ (by linarith only [Edge.P_ge_two p])
    linarith only [hc, h1]
  have hw : (steps p : ℝ) * (1 / p.P ^ 390) ≤ 1 / p.P ^ 78 := by
    calc (steps p : ℝ) * (1 / p.P ^ 390) ≤ (2 * p.P ^ 110) * (1 / p.P ^ 390) := by gcongr
      _ = 2 / p.P ^ 280 := by field_simp [p.P_pos.ne']
      _ ≤ 1 / p.P ^ 78 := Edge.c_div_P_pow p (Edge.P_ge_two p) (by decide)
  rw [hsh]
  calc 2 / p.P ^ 78 + ((steps p : ℝ) * (1 / p.P ^ 390) + 2 / p.P ^ 78)
      ≤ 2 / p.P ^ 78 + (1 / p.P ^ 78 + 2 / p.P ^ 78) := by gcongr
    _ = 5 / p.P ^ 78 := by ring
    _ ≤ 1 / p.P ^ 76 := Edge.c_div_P_pow p (by linarith only [Edge.P_ge_ten p]) (by decide)

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Prediction.Cohere ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Prediction.Transfer ===
/-!
## Transfer to endpoint regret

Use scale one to read endpoints (at cost O(θ) plus tangent loss), the
last scale to pay the charge for one-endpoint submodularity (which
involves a factor N). Coherence bridges the two.
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ) {c z : ℝ}

lemma premium_le (z) :
    (𝔼 i, r.premium (some i) z) ≤ r.call 1 z + 2 * θ p * M p := by
  unfold premium
  rw [← E_run, call, ← r.E_const (2 * θ p * M p), ← Read.add]
  refine r.E.mono fun w => max_le ?_ (add_nonneg (le_max_right ..)
    (mul_pos (mul_pos two_pos (θ_pos p)) (M_pos p)).le)
  refine le_trans ?_ (add_le_add_left (le_max_left (D.switch 1 w - z) 0) _)
  rw [Input.switch]
  have := θ_pos p
  linear_combination θ p * (D.X_bound w).2 + θ p * (D.R_bound w).1 -
    D.X w * ρ_add_θ p

lemma voices_lip (hc : 0 < c) (x y) :
    |r.voices n c x - r.voices n c y| ≤ M p * (r.ν none).d1 x y := by
  rw [voices, voices, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  refine (avg_le fun i => r.P_lip n (some i) hc x y).trans_eq ?_
  simp only [← Finset.mul_expect, Val.d1_eq_sub, Finset.expect_sub_distrib, ν_avg]

lemma voices_cap (hc : 0 < c) (x) : |r.voices n c x| ≤ M p := by
  have h := r.voices_lip n hc x ⊥
  rw [voices_bot, sub_zero, Val.d1_of_ge _ bot_le, ν_bot, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (M_pos p).le (r.ν_root_le x))

lemma root_cap (hc : 0 < c) (x) : |r.P n none c x| ≤ M p :=
  (r.P_bound n none hc x).trans (mul_le_of_le_one_right (M_pos p).le (r.ν_root_le x))

lemma charge_le (hc : 0 < c) (hz : z ∈ strip p) (x) :
    r.h x ≤ c * (r.Q n c 1 z x + 3 * M p) := by
  rw [← div_le_iff₀' hc, Q, H, one_mul, one_mul]
  have h := (mul_le_mul_of_nonneg_right hz.1 (r.ν_nn none x)).trans'
    (mul_le_mul_of_nonpos_left (r.ν_root_le x) (neg_nonpos.mpr (mul_pos two_pos (M_pos p)).le))
  have := ρ_pos p
  have := θ_pos p
  linear_combination ρ p * (abs_le.mp (r.voices_cap n hc x)).2 +
    θ p * (abs_le.mp (r.root_cap n hc x)).2 + h + r.call_nn 1 z + M p * ρ_add_θ p

variable [Nonempty ι]

lemma transfer (hc : 0 < c) (hz : z ∈ strip p) (x y) :
    r.penalty n z y ≤
      r.Q n 1 1 z x + 4 * θ p * M p + 3 * M p * (r.ν none).d1 x y +
      (N ι / ρ p * c) * (r.Q n c 1 z y + 3 * M p) := by
  have err : z * (r.ν none y - r.ν none x) ≤ 2 * M p * (r.ν none).d1 x y := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul (abs_le.mpr hz) ((r.ν none).abs_sub_le_d1 x y) (abs_nonneg _)
      (mul_pos two_pos (M_pos p)).le
  rw [penalty_eq, Q, H, div_one, one_mul, one_mul]
  have := N_pos ι
  have := ρ_pos p
  have := θ_pos p
  linear_combination err + r.h_nn x +
    (N ι / ρ p) * r.charge_le n hc hz y + r.premium_le z +
    (abs_le.mp (r.voices_lip n one_pos x y)).2 +
    θ p * (abs_le.mp (r.voices_cap n one_pos x)).1 +
    θ p * (abs_le.mp (r.root_cap n one_pos x)).2 +
    r.voices n 1 x * ρ_add_θ p

private def pad (p : Param) (c : ℝ) := (strip p).indicator (fun _ => c)

omit [FlagTheory] in
private lemma int_pad (p : Param) (c) : Integrable (pad p c) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)

omit [FlagTheory] in
private lemma pad_eq (p : Param) (c) : (∫ z, pad p c z) = 4 * M p * c := by
  rw [pad, integral_indicator measurableSet_Icc, strip_const]

lemma transfer_track (hc : 0 < c) (X) {Y} (b : Boxed p Y) :
    (∫ z, r.penalty n z (Y z)) ≤
      r.loss n X 1 1 + 4*M p * (4 * θ p * M p) + 3 * M p * error (r.ν none) X Y +
      (N ι / ρ p * c) * (r.loss n Y c 1 + 4*M p * (3 * M p)) := by
  have x := (r.Q_sorts n one_pos one_pos).integrable X
  have y := (r.Q_sorts n hc one_pos).integrable Y
  have d := (int_error (r.ν none) X Y).const_mul (3*M p)
  unfold loss error
  rw [← pad_eq, ← pad_eq, ← integral_add x (int_pad ..), ← integral_add y (int_pad ..),
    ← integral_const_mul, ← integral_add (x.fun_add (int_pad ..)) d, ← integral_const_mul,
    ← integral_add ((x.fun_add (int_pad ..)).fun_add d) ((y.fun_add (int_pad ..)).const_mul _)]
  refine integral_mono (r.int_penalty n Y) (((x.fun_add (int_pad ..)).fun_add d).fun_add
    ((y.fun_add (int_pad ..)).const_mul _)) ?_
  intro z
  by_cases hz : z ∈ strip p
  · simpa [pad, hz] using r.transfer n hc hz (X z) (Y z)
  · simp only [penalty_out _ _ b hz, Q_out _ _ b hc hz, pad, Set.indicator_of_notMem hz, add_zero, mul_zero]
    exact add_nonneg (r.Q_nn n one_pos one_pos ..)
      (mul_nonneg (by have := M_pos p; positivity) ((r.ν none).d1_nonneg ..))

include r in
set_option maxRecDepth 20000 in
lemma tiny_scale : N ι * scale (steps p) ≤ 1 / p.P^100 := by
  have := p.P_pos
  rw [← log_le_log_iff (mul_pos (N_pos ι) (scale_pos _)) (by positivity),
    log_mul (N_pos ι).ne' (scale_pos _).ne', one_div, log_inv, log_pow,
    scale, log_pow, one_div, log_inv, mul_neg, ← sub_eq_add_neg, sub_le_comm, sub_neg_eq_add]
  refine (add_le_add_left r.logN _).trans ?_
  have hst : p.P ^ 110 ≤ (steps p : ℝ) := by
    have := Nat.le_ceil ((p.P ^ 10) ^ 11)
    rwa [show (p.P ^ 10) ^ 11 = p.P ^ 110 by simp only [← pow_mul]] at this
  have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlp : Real.log p.P ≤ p.P := by linarith only [Real.log_le_sub_one_of_pos p.P_pos]
  have hP : (1000 : ℝ) ≤ p.P := by have h3 := Edge.P_ge_pow_le p 3 (by omega); rwa [show (10 : ℝ) ^ 3 = 1000 by norm_num] at h3
  have h1 : p.P ^ 105 + 100 * p.P ≤ p.P ^ 110 * 0.69 := by
    have h105 : p.P ^ 105 ≤ p.P ^ 109 := pow_le_pow_right₀ (by linarith only [hP]) (by omega)
    have hP1 : p.P ≤ p.P ^ 109 := le_self_pow₀ (by linarith only [hP]) (by omega)
    have hbig : (200 : ℝ) ≤ p.P := by linarith only [hP]
    nlinarith only [h105, hP1, hbig, pow_pos p.P_pos 109, show p.P ^ 110 = p.P * p.P ^ 109 by rw [← pow_succ']]
  rw [Nat.cast_ofNat]
  nlinarith only [hst, hl2, hlp, h1, pow_pos p.P_pos 110]

set_option maxRecDepth 20000 in
lemma penalty_small :
    (∫ z, r.penalty n z (r.predictor n z)) ≤ 1/p.P^70 := by
  have h := r.model_loss n (Nat.zero_le _)
  rw [scale_zero] at h
  have := ρ_pos p
  have := N_pos ι
  have := M_pos p
  have := scale_pos (steps p)
  have := p.P_pos
  apply (r.transfer_track n (scale_pos (steps p)) (r.model n 0) (r.model_box n _)).trans
  rw [div_mul_eq_mul_div]
  apply (add_le_add (add_le_add (add_le_add_left h _)
    (mul_le_mul_of_nonneg_left (r.cohere n) (by positivity)))
    ((mul_le_mul_of_nonneg_left (add_le_add_left (r.model_loss n le_rfl) _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right r.tiny_scale (ρ_pos p).le) (by positivity)))).trans
  have hθt : θ p = 1 / p.P ^ 80 := by exact θ_eq p
  have hM : M p = p.P ^ 2 := rfl
  have hρ : 1 / 2 ≤ ρ p := (ρ_half p).le
  have hP : (100 : ℝ) ≤ p.P := Edge.P_ge_100 p
  have h2 := Edge.P_ge_two p
  have hdiv : 1 / p.P ^ 100 / ρ p ≤ 2 / p.P ^ 100 := by
    rw [div_le_div_iff₀ (ρ_pos p) (pow_pos p.P_pos _)]
    calc 1 / p.P ^ 100 * p.P ^ 100 = 1 := by field_simp [p.P_pos.ne']
      _ ≤ 2 * ρ p := by linarith only [hρ]
  have t1 : 4 * M p * (4 * θ p * M p) = 16 / p.P ^ 76 := by
    rw [hθt, hM]; field_simp [p.P_pos.ne']; norm_num
  have t1b : (16 : ℝ) / p.P ^ 76 ≤ 1 / p.P ^ 74 := Edge.c_div_P_pow p (by linarith only [hP]) (by decide)
  have t2 : 3 * M p * (1 / p.P ^ 76) = 3 / p.P ^ 74 := by
    rw [hM]; field_simp [p.P_pos.ne']
  have t3 : (1 / p.P ^ 100 / ρ p) * (1 / p.P ^ 800 + 4 * M p * (3 * M p)) ≤ 1 / p.P ^ 74 := by
    have h800_1 : 1 / p.P ^ 800 ≤ p.P ^ 4 :=
      (one_div_le_one_div_of_le one_pos (one_le_pow₀ (by linarith only [h2]))).trans
        (by rw [div_one]; exact one_le_pow₀ (by linarith only [h2]))
    have hmid : 1 / p.P ^ 800 + 4 * M p * (3 * M p) ≤ 13 * p.P ^ 4 := by
      rw [hM]; nlinarith only [h800_1]
    calc (1 / p.P ^ 100 / ρ p) * (1 / p.P ^ 800 + 4 * M p * (3 * M p))
        ≤ (2 / p.P ^ 100) * (13 * p.P ^ 4) := by gcongr
      _ = 26 / p.P ^ 96 := by field_simp [p.P_pos.ne']; norm_num
      _ ≤ 1 / p.P ^ 74 := Edge.c_div_P_pow p (by linarith only [hP]) (by decide)
  have h800 : 1 / p.P ^ 800 ≤ 1 / p.P ^ 74 := one_div_le_one_div_of_le (pow_pos p.P_pos _) (pow_le_pow_right₀ (by linarith only [h2]) (by omega))
  rw [t1, t2]
  calc 1 / p.P ^ 800 + 16 / p.P ^ 76 + 3 / p.P ^ 74 + (1 / p.P ^ 100 / ρ p) * (1 / p.P ^ 800 + 4 * M p * (3 * M p))
      ≤ 1 / p.P ^ 74 + 1 / p.P ^ 74 + 3 / p.P ^ 74 + 1 / p.P ^ 74 := by gcongr
    _ = 6 / p.P ^ 74 := by ring
    _ ≤ 1 / p.P ^ 70 := Edge.c_div_P_pow p (by linarith only [hP]) (by decide)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
/-- Prediction from a common track, measured in endpoint valuations. -/
theorem prediction :
    (𝔼 i, error (r.ν (some i)) (r.predictor n) (r.signal n i)) ≤ 1/p.P^30 := by
  have ht : 0 < 1/p.P^34 := one_div_pos.mpr (pow_pos p.P_pos _)
  refine (r.error_mean n _ ht).trans
    ((add_le_add_right (mul_le_mul_of_nonneg_left (r.penalty_small n) (by positivity)) _).trans ?_)
  have hP10 : (10 : ℝ) ≤ p.P := Edge.P_ge_ten p
  have h1 : 2 / (1 / p.P ^ 34) * (1 / p.P ^ 70) = 2 / p.P ^ 36 := by
    field_simp [p.P_pos.ne']
  have h2 : (2 : ℝ) / p.P ^ 36 ≤ 1 / p.P ^ 34 := Edge.c_div_P_pow p (by linarith only [hP10]) (by decide)
  have h3 : (3 : ℝ) / p.P ^ 34 ≤ 1 / p.P ^ 30 := Edge.c_div_P_pow p (by linarith only [hP10]) (by decide)
  rw [h1]
  linarith only [h2, h3, show 2 * (1 / p.P ^ 34) + 1 / p.P ^ 34 = 3 / p.P ^ 34 by ring]

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Prediction.Transfer ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Window ===
/-!
## Isolating an inexpensive, diffuse, homogeneous window

Charge both guessing and prediction expense. They must be small
throughout the isolated interval (fresh index chosen *after*
isolation). Thus posterior has no heavy atom. By local homogeneity
we can measure prediction error using this posterior and the *root*
rank.
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

open Filter
open scoped Topology

lemma Draw.isolate_fresh {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} [Fintype ι]
    (d : Draw L ι) (total : d.mass ⊤ = 1)
    (cost : ℕ → Seg L → ℝ) (b : ∀ n, Budget (cost n)) (cheap : ∀ n, cost n ⊤ ≤ 1)
    {fresh : ℕ → Seg L → Prop} (f : ∀ I, ∀ᶠ n in atTop, fresh n I)
    {e : ℝ} (pos : 0 < e) (small : e ≤ 1) :
    ∃ I n, 0 < d.mass I ∧ fresh n I ∧ cost n I ≤ 4 * d.mass I ∧
      ∀ J ≤ I, ∀ i, d.post I i * d.mass J ≤ d.color i J + e * d.mass I := by
  have lim I : ∃ c, Tendsto (fun n => cost n I) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 c) :=
    converges_bounded (.of_forall fun n =>
      ⟨(b n).nn _, ((b n).mono le_top).trans (cheap n)⟩)
  choose c tend using lim
  have bc : Budget c := by
    constructor
    · exact fun I => ge_of_tendsto' (tend I) (fun n => (b n).nn _)
    · intro I x h
      exact le_of_tendsto_of_tendsto' ((tend _).add (tend _)) (tend I) fun n => (b n).split I h
  obtain ⟨I,m,h,t⟩ := d.isolate bc (le_of_tendsto' (tend _) cheap) total pos small
  have h' : c I < 4 * d.mass I := by linarith
  obtain ⟨n,hc,hf⟩ := (((tend I).eventually (ge_mem_nhds h')).and
    ((f I).filter_mono (Ultrafilter.of_le atTop))).exists
  exact ⟨I,n,m,hf,hc,t⟩

namespace Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)

def mistakes (I) :=
  𝔼 i, localErr (r.ν (some i)) (r.predictor n) (r.signal n i) I

lemma mistakes_budget : Budget (r.mistakes n) where
  nn _ := avg_nn fun _ => localErr_nn ..
  split I _ h := by
    rw [mistakes, mistakes, mistakes, ← Finset.expect_add_distrib]
    exact avg_le fun _ => (localErr_budget ..).split I h

variable [Nonempty ι]

lemma mistakes_top : r.mistakes n ⊤ ≤ 1/p.P^30 := by
  simp only [mistakes, localErr_top]
  exact r.prediction n

/-- Combined cost with guessing resource g. -/
def cost (g : Seg r.Tan → ℝ) (I) := 10 * g I + p.P^20 * r.mistakes n I

omit [Nonempty ι] in
lemma cost_budget {g} (h : Budget g) : Budget (r.cost n g) := by
  have := p.P_pos
  constructor
  · exact fun I => add_nonneg (mul_nonneg (by norm_num) (h.nn _))
      (mul_nonneg (by positivity) ((r.mistakes_budget n).nn _))
  · intro I x hx
    unfold cost
    linear_combination 10 * h.split I hx + p.P^20 * (r.mistakes_budget n).split I hx

set_option maxRecDepth 20000 in
lemma cost_top {g} (cheap : g ⊤ ≤ 5 * δ p) : r.cost n g ⊤ ≤ 1 := by
  refine (add_le_add (mul_le_mul_of_nonneg_left cheap (by norm_num))
    (mul_le_mul_of_nonneg_left (r.mistakes_top n) (pow_pos p.P_pos _).le)).trans ?_
  have hδt : δ p = 1 / p.P ^ 1000 := by exact δ_eq p
  have hP100 : (100 : ℝ) ≤ p.P := Edge.P_ge_100 p
  have hP2 : (2 : ℝ) ≤ p.P := Edge.P_ge_two p
  have h1 : 10 * (5 * δ p) ≤ 1 / 2 := by
    rw [hδt]
    have hp100 : (100 : ℝ) ≤ p.P ^ 1000 := hP100.trans (le_self_pow₀ (by linarith only [hP100]) (by omega))
    rw [show 10 * (5 * (1 / p.P ^ 1000)) = 50 / p.P ^ 1000 by ring, div_le_div_iff₀ (pow_pos p.P_pos _) (by norm_num)]
    linarith only [hp100]
  have h2 : p.P ^ 20 * (1 / p.P ^ 30) ≤ 1 / 2 := by
    have h10 : (2 : ℝ) ≤ p.P ^ 10 := hP2.trans (le_self_pow₀ (by linarith only [hP2]) (by omega))
    rw [show p.P ^ 20 * (1 / p.P ^ 30) = 1 / p.P ^ 10 by field_simp [p.P_pos.ne']]
    exact one_div_le_one_div_of_le (by norm_num) h10
  linarith only [h1, h2]

def draw : Draw r.Tan ι where
  color i I := I.d (r.ν (some i)) / N ι
  nn i I := div_nonneg (I.d_nonneg (r.ν _).mono) (N_pos ι).le
  split i I _ h := by rw [← add_div, I.d_split]

lemma mass (I) : r.draw.mass I = I.d (r.ν none) := by
  change (∑ i, I.d (r.ν (some i)) / N ι) = _
  rw [← Finset.sum_div, ← N_mul_avg, d_avg, mul_div_cancel_left₀ _ (N_pos ι).ne']


lemma draw_total : r.draw.mass ⊤ = 1 := by
  simp [mass, Seg.d, Seg.top_fst, Seg.top_snd]

def err (I) (i) :=
  localErr (r.ν none) (r.predictor n) (r.signal n i) I

lemma transfer_error {I} {t}
    (h : ∀ J ≤ I, ∀ i, r.draw.post I i * r.draw.mass J ≤ r.draw.color i J + t) :
    (∑ i, r.draw.post I i * r.err n I i) ≤ r.mistakes n I + N ι * (4*M p * t) := by
  simp only [r.mass] at h
  refine (Finset.sum_le_sum fun i _ => localErr_change (r.ν none) I
    (r.model_box n (steps p)) (r.signal_box n i) (r.ν (some i)) (fun J s => h J s i)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← N_mul_avg,
    mul_div_cancel_left₀ _ (N_pos ι).ne', ← N_mul_avg, Fintype.expect_const]
  rfl

set_option maxRecDepth 20000 in
theorem window : ∃ I n, 0 < r.draw.mass I ∧ r.Early n I ∧
    (∀ i, r.draw.post I i ≤ 1/2) ∧
    (∑ i, r.draw.post I i * r.err n I i) ≤ 1/p.P^19 * r.draw.mass I := by
  have hp := p.P_pos
  have hn : 1 ≤ N ι := by unfold N; exact_mod_cast Fintype.card_pos
  have := N_pos ι
  have eplus : 0 < δ p / N ι := div_pos (δ_pos p) this
  obtain ⟨g,b,q,guess⟩ := r.guess r.aux_small
  obtain ⟨I,n,m,f,c,t⟩ := r.draw.isolate_fresh r.draw_total _
    (fun n => r.cost_budget n b) (fun n => r.cost_top n q)
    r.eventually_early eplus (by
    have hδt : δ p = 1 / p.P ^ 1000 := by exact δ_eq p
    have hP2 : (2 : ℝ) ≤ p.P := Edge.P_ge_two p
    rw [hδt]
    exact div_le_one_of_le₀ ((one_div_le_one_div_of_le one_pos (one_le_pow₀ (by linarith only [hP2]))).trans (by rw [div_one]; exact_mod_cast hn)) (by positivity))
  unfold cost at c
  refine ⟨I,n,m,f,?_,?_⟩
  · intro i
    rw [Draw.post, div_le_iff₀ m]
    refine (guess I i).trans ?_
    linarith [mul_nonneg (pow_pos hp 20).le ((r.mistakes_budget n).nn I)]
  · apply (r.transfer_error n t).trans
    have e : r.mistakes n I ≤ 4/p.P^20 * r.draw.mass I := by
      rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hp _)]
      linarith [b.nn I]
    apply (add_le_add_left e _).trans
    rw [← mul_assoc (4 * M p), ← mul_assoc (N ι), ← add_mul, mul_left_comm (N ι),
      mul_div_cancel₀ _ (N_pos ι).ne']
    exact mul_le_mul_of_nonneg_right (by
      have hδt : δ p = 1 / p.P ^ 1000 := by exact δ_eq p
      have hM : M p = p.P ^ 2 := rfl
      have hP10 : (10 : ℝ) ≤ p.P := Edge.P_ge_ten p
      rw [hδt, hM]
      have h1 : 4 * p.P ^ 2 * (1 / p.P ^ 1000) = 4 / p.P ^ 998 := by field_simp [p.P_pos.ne']
      rw [h1]
      have h2 : (4 : ℝ) / p.P ^ 998 ≤ 1 / p.P ^ 20 := Edge.c_div_P_pow p (by linarith only [hP10]) (by decide)
      calc 4 / p.P ^ 20 + 4 / p.P ^ 998 ≤ 4 / p.P ^ 20 + 1 / p.P ^ 20 := by gcongr
        _ = 5 / p.P ^ 20 := by ring
        _ ≤ 1 / p.P ^ 19 := Edge.c_div_P_pow p (by linarith only [hP10]) (by decide)) m.le

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Window ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Collision ===
/-!
## Collision

Two distinct tracks have low prediction error measured with the root
valuation, so are close in the isolated window. But for a fresh index,
local distance is a copy of original distance (in L¹).
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

private lemma two {ι : Type*} [Fintype ι] [Nonempty ι]
    (b x : ι → ℝ) (nn : ∀ i, 0 ≤ b i) (total : ∑ i, b i = 1) (small : ∀ i, b i ≤ 1/2)
    (pos : ∀ i, 0 ≤ x i) {e} (he : 0 < e) (h : ∑ i, b i * x i ≤ e) :
    ∃ i j, i ≠ j ∧ x i ≤ 3*e ∧ x j ≤ 3*e := by
  classical
  have get j : ∃ i, i ≠ j ∧ x i ≤ 3*e := by
    by_contra! ht
    have g : ∀ i, b i * (3*e) - (if i = j then b j * (3*e) else 0) ≤ b i * x i := by
      intro i
      split
      · subst i; rw [sub_self]; exact mul_nonneg (nn _) (pos _)
      · rename_i ne
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (ht i ne).le (nn i)
    have k := (Finset.sum_le_sum fun i _ => g i).trans h
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, total, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _)] at k
    linarith [mul_le_mul_of_nonneg_right (small j) he.le]
  obtain ⟨j,_,hj⟩ := get (Classical.ofNonempty)
  obtain ⟨i,ne,hi⟩ := get j
  exact ⟨i,j,ne,hi,hj⟩

namespace Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)

lemma signal_fresh {I} (f : r.Early n I) (i j) :
    localErr (r.ν none) (r.signal n i) (r.signal n j) I =
      I.d (r.ν none) * d1 (D.probe (some i)) (D.probe (some j)) := by
  rw [← integral_dist_cut, ← integral_const_mul, localErr]
  simp_rw [dist_eq_d1]
  exact integral_congr_ae (Eventually.of_forall fun z => f.d1 none
    (D.probe_lives (some i) z) (D.probe_lives (some j) z))

include r in
set_option maxRecDepth 20000 in
theorem collision [Nonempty ι] :
    ∃ i j, i ≠ j ∧ dist (D.probe (some i)) (D.probe (some j)) ≤ 1 / p.P^6 := by
  obtain ⟨I,k,m,f,small,h⟩ := r.window
  have := p.P_pos
  obtain ⟨i,j,ne,hi,hj⟩ := two _ (r.err k I) (r.draw.post_nn I) (r.draw.post_sum I m)
    small (fun i => localErr_nn ..) (by positivity) h
  have e : d1 (D.probe (some i)) (D.probe (some j)) ≤ 6 * (1 / p.P^19) := by
    apply le_of_mul_le_mul_left _ m
    rw [mass, ← r.signal_fresh k f, ← r.mass I]
    apply (localErr_triangle _ _ (r.predictor k) _ _).trans
    rw [localErr_comm _ (r.signal k i)]
    exact (add_le_add hi hj).trans_eq (by ring)
  refine ⟨i,j,ne,(sq_le_sq₀ dist_nonneg (by positivity)).mp ?_⟩
  apply (dist_sq_cap (D.probe_bound _) (D.probe_bound _)).trans
  rw [sub_neg_eq_add]
  apply (mul_le_mul_of_nonneg_left e (add_nonneg (M_pos p).le (M_pos p).le)).trans
  have hM : M p = p.P ^ 2 := rfl
  rw [hM]
  calc (p.P ^ 2 + p.P ^ 2) * (6 * (1 / p.P ^ 19)) = 12 * p.P ^ 2 / p.P ^ 19 := by ring
    _ = 12 / p.P ^ 17 := by field_simp [p.P_pos.ne']
    _ ≤ 1 / p.P ^ 12 := Edge.c_div_P_pow p (by linarith only [Edge.P_ge_100 p]) (by decide)
    _ = (1 / p.P ^ 6) ^ 2 := by rw [div_pow, one_pow, ← pow_mul]

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Collision ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Packing ===
section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

universe u

/-- Thermal packing rigorously, as used by the edge argument. -/
theorem packing : Packing.{u} where
  collision D h := (D.frame h).some.collision

end OAI.NumberTheory.ShaFiniteness.Thermal
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Packing ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
