import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M16Edge

/-!
ShaAV EdgeCollisionV port part 17/20 (7 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Grid.Law ===
/-!
## Joint score law of a probe leg and the probe root
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Input
open MeasureTheory
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

variable (D)

abbrev Ω := D.Slot × D.Slot

def R (x : D.Ω) := D.score x.1
def X (x : D.Ω) := D.score x.2

lemma R_bound (x) : D.R x ∈ Set.Icc (-M p) (M p) := D.bound _
lemma X_bound (x) : D.X x ∈ Set.Icc (-M p) (M p) := D.bound _

variable (l : Option ι)

/-- Witnessing flat for one leg. -/
structure Witness where
  S : Set (F L)
  hs : MaxFlat S
  root : D.probe none ∈ S
  leg : D.probe l ∈ S
  μ : Measure (F L → ℝ)
  m : ScoreLaw S μ

def wit : D.Witness l := Classical.choice (by
  obtain ⟨S,hs,r,x⟩ := exists_maxFlat_pair (D.probe none) (D.probe l)
  obtain ⟨μ,m⟩ := hs.scores
  exact ⟨⟨S,hs,r,x,μ,m⟩⟩)

def readSlot (ω : F L → ℝ) : D.Ω := (D.slot (ω (D.probe none)), D.slot (ω (D.probe l)))

def law := Read.ofMap (D.wit l).μ (D.readSlot l)

lemma law_run (f) : D.law l f = ∫ ω, f (D.readSlot l ω) ∂(D.wit l).μ := by
  have := (D.wit l).m.finite
  refine Read.ofMap_run _ ?_ _
  exact (D.slot_measurable.comp (measurable_pi_apply _)).prodMk
    (D.slot_measurable.comp (measurable_pi_apply _))

lemma law_const (c) : D.law l (fun _ => c) = c := by
  rw [law_run, integral_const, (D.wit l).m.mass, rate_F, D.S.total_eq, one_mul, one_smul]

lemma law_diag {f g} (h : ∀ j, f (j,j) = g (j,j)) : D.law none f = D.law none g := by
  rw [law_run, law_run]
  exact integral_congr_ae (.of_forall fun _ => h _)

/-- Representation of a flag on the joint law. -/
structure Reads (T : F L) (f : D.Ω → ℝ) : Prop where
  mem : T ∈ (D.wit l).S
  ae : ∀ᵐ ω ∂(D.wit l).μ, ω T = f (D.readSlot l ω)

lemma reads_R : D.Reads l (D.probe none) D.R :=
  ⟨(D.wit l).root, D.ae_score (D.wit l).m (D.wit l).root⟩

lemma reads_X : D.Reads l (D.probe l) D.X :=
  ⟨(D.wit l).leg, D.ae_score (D.wit l).m (D.wit l).leg⟩

lemma reads_anchor (z) : D.Reads l (anchor z) (fun _ => z) :=
  ⟨(D.wit l).hs.anchor_mem _, (D.wit l).m.ae_anchor z⟩

lemma reads_top : D.Reads l (indic (⊤ : L)) (fun _ => 1) := by
  rw [show indic (⊤ : L) = anchor 1 from ind_top]
  exact D.reads_anchor ..

namespace Reads
variable {D l} {T Y : F L} {f g : D.Ω → ℝ} (h : D.Reads l T f)

include h

lemma shift (z) : D.Reads l (shift T z) (fun x => f x + z) := by
  refine ⟨(D.wit l).hs.shift_mem h.mem _, ?_⟩
  filter_upwards [h.ae, (D.wit l).m.ae_shift h.mem z] with ω h₁ h₂
  rw [h₂,h₁]

lemma sup (h' : D.Reads l Y g) : D.Reads l (T ⊔ Y) (fun x => max (f x) (g x)) := by
  refine ⟨(D.wit l).hs.sup_mem h.mem h'.mem, ?_⟩
  filter_upwards [h.ae, h'.ae, (D.wit l).m.ae_sup h.mem h'.mem] with ω hx hy e
  rw [e,hx,hy]

lemma ind_cut (z) :
    D.Reads l (indic (cut T z)) (fun x => if z ≤ f x then 1 else 0) := by
  refine ⟨(D.wit l).hs.cut_mem h.mem z, ?_⟩
  filter_upwards [h.ae, (D.wit l).m.ae_ind_cut (D.wit l).hs h.mem z] with ω hx e
  rw [hx] at e
  exact e

lemma law : D.law l f = len T := by
  have e := (D.wit l).m.integral h.mem
  rw [one_mul] at e
  rw [← e, law_run]
  exact (integral_congr_ae h.ae).symm

lemma pair (h' : D.Reads l Y g) : D.law l (fun x => f x * g x) = pair T Y := by
  have e := (D.wit l).m.integral_mul h.mem h'.mem
  rw [one_mul] at e
  rw [← e, law_run]
  exact (integral_congr_ae (h.ae.and h'.ae |>.mono fun _ he => congrArg₂ _ he.1 he.2)).symm

/-- Scalar expression for fresh thermal mass. -/
lemma mass {U} (hu : D.Reads l (indic U) g) {a s : ℝ} (ha : a ≠ 0) (hs : 0 ≤ s) (c : Capped T) :
    mass a (dil s T) U = D.law l (fun x => g x * exp (a * (s * f x))) := by
  rw [law_run, mass_eq (D.wit l).hs (D.wit l).m ((D.wit l).hs.flat.dil_mem h.mem s)
    (c.dil s) hu.mem ha]
  apply integral_congr_ae
  filter_upwards [h.ae, hu.ae, (D.wit l).m.ae_dil h.mem hs] with ω hx hu e
  rw [e,hx,hu]

end Reads

lemma X_mean : D.law l D.X = 0 := (D.reads_X l).law.trans (D.centered _)
lemma R_mean : D.law l D.R = 0 := (D.reads_R l).law.trans (D.centered _)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
lemma variance (i : ι) : 1 - δ p ≤ D.law (some i) (fun x => (D.X x - D.R x)^2) := by
  have r := D.reads_R (some i)
  have x := D.reads_X (some i)
  have hrad : 1 - 1 / p.P ^ 1000 ≤ dist (D.probe none) (D.probe (some i)) ^ 2 := D.radius i
  have h1 : pair (D.probe none) (D.probe none) = D.law (some i) (fun w => D.R w * D.R w) := (r.pair r).symm
  have h2 : pair (D.probe (some i)) (D.probe (some i)) = D.law (some i) (fun w => D.X w * D.X w) := (x.pair x).symm
  have h3 : pair (D.probe none) (D.probe (some i)) = D.law (some i) (fun w => D.R w * D.X w) := (r.pair x).symm
  have heq : dist (D.probe none) (D.probe (some i)) ^ 2 = D.law (some i) (fun w => (D.X w - D.R w)^2) := by
    rw [dist_sq_eq, ← pair_self, ← pair_self, h1, h2, h3, ← Read.add, ← Read.mul, ← Read.sub]
    exact Read.congr _ (fun _ => by ring)
  rw [δ_eq p]
  exact hrad.trans_eq heq

/-- Indicator of the first j root slots (j ranges over the boundaries). -/
def stripe (j : D.Edge) (x : D.Ω) : ℝ := if x.1.castSucc < j then 1 else 0

lemma stripe_succ (j : D.Slot) (x) :
    D.stripe j.succ x = if x.1 ≤ j then 1 else 0 := by
  simp [stripe, Fin.castSucc_lt_succ_iff]

lemma stripe_diff (j : D.Slot) (x) :
    D.stripe j.succ x - D.stripe j.castSucc x = if x.1 = j then 1 else 0 := by
  rw [stripe_succ, stripe]
  rcases lt_trichotomy x.1 j with h|h|h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [h.not_ge, h.not_gt, h.ne']

lemma reads_wall (j) : D.Reads l (indic (D.wall j)) (D.stripe j) := by
  induction j using Fin.cases with
  | zero =>
    rw [wall_zero, show indic (⊥ : L) = 0 from ind_bot,
      show D.stripe 0 = fun _ => 0 from funext fun x => by simp [stripe]]
    exact ⟨(D.wit l).hs.flat.zero_mem, (D.wit l).m.ae_zero⟩
  | succ j =>
    rw [wall_succ, show D.stripe j.succ = (fun x => if D.score j ≤ D.R x then 1 else 0) from
      funext fun x => by simp only [stripe_succ, R, D.score_anti.le_iff_ge]]
    exact (D.reads_R l).ind_cut _

end OAI.NumberTheory.ShaFiniteness.Thermal.Input
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Grid.Law ===

-- === BEGIN OAI.NumberTheory.ShaAV.SF.Edge.Price ===
/- Modified from ShaFiniteness.Edge.Price; see also credits in ShaFiniteness. -/

/-!
# Priced rays and approximate gate covariance
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.EdgeV

open OAI.NumberTheory.HeckeWeil.AR Ops Real

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} (T : TensorModel s) {u : ParamV} (p : PacketV u) (q : V → Key u)

def R := T.phi (fun v => root s.meter p (q v))

def E (e) := T.phi (fun v => point s.meter p (q v) e)

lemma phi_bit : T.phi (fun _ => bit s.meter p) = bit s.meter p := by
  obtain ⟨c,_,hc⟩ := bit_ch s.meter p
  rw [←hc, T.law.diag]

lemma R_eq : R T p q = cadd (E T p q 0) (bit s.meter p) := by
  unfold R E
  simp_rw [fun v => split s.meter p (q v) 0]
  rw [T.phi_add (Finset.disjoint_coe.mpr p.disj) (fun _ => base_ch ..) (fun _ => bit_ch ..),
    phi_bit]

lemma base_dist : dist (R T p q) (E T p q 0) = 1 := by
  rw [R_eq, dist_cadd_left, bit_size _ _ s.normalized]

set_option maxRecDepth 20000 in
lemma translate (i : Vertex u) : ∃ g : Gate,
    dist (s.meter.act g (R T p q)) (R T p q) ≤ 1/u.P^10000 ∧
    ∀ e, dist (s.meter.act g (E T p q e)) (E T p q (e - dir i)) ≤ 1/u.P^10000 := by
  obtain ⟨g, hb, hg⟩ := gate p i
  have hbit : s.meter.act g (bit s.meter p) = bit s.meter p := by
    rw [bit, s.meter.act_f_eq _ p.b.balanced, funext hb]
  have pointwise (v e) : dist (s.meter.act g (point s.meter p (q v) e))
      (point s.meter p (q v) (e - dir i)) ≤ 1/u.P^10000 := by
    rw [point, point, s.meter.act_f_eq _ (p.balanced_tag ..), s.meter.dist_f]
    refine (mul_le_mul_of_nonneg_left (T.tensor.dist_read_le ((p.balanced_tag ..).gate _)
      (p.balanced_tag ..) (hg (q v) e)) u.base.ratio_pos.le).trans ?_
    rw [s.normalized, ← ParamV.g]
    have hsq : √√(1 / u.P ^ 59000 : ℝ) = 1 / u.P ^ 14750 := by
      have h1 : √(1 / u.P ^ 59000 : ℝ) = 1 / u.P ^ 29500 := by
        rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, one_pow, ← pow_mul]
      rw [h1, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, one_pow, ← pow_mul]
    rw [Real.sqrt_one, mul_one, hsq]
    have hr1 : u.base.ratio ≤ 1 := by
      unfold Param.ratio
      have hh1 : 1 ≤ u.h := by
        have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hr : u.X = ((2 ^ u.t : ℕ) : ℝ) := by change (u.r : ℝ) = _; rw [u.r_eq]
        have htbig : (10 : ℝ) ≤ u.t := by linarith [Real.add_one_le_exp (1e100 : ℝ), u.t_big]
        change 1 ≤ Real.log u.X; rw [hr, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; nlinarith
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hh1)
    have hgP : u.g ≤ u.P := by
      rw [u.g_eq]; unfold ParamV.steps ParamV.stride Param.B
      have hdim : (u.dim : ℝ) ≤ u.Y := by exact_mod_cast u.dim_bounds.2
      have ht1 : (1 : ℝ) ≤ u.t := by exact_mod_cast u.t_pos
      have hYt : (u.Y : ℝ) ≤ u.t := by
        have h1 : (u.Y : ℝ) ≤ (u.t : ℝ) ^ (1e-8 : ℝ) := u.y_small
        have h2 : (u.t : ℝ) ^ (1e-8 : ℝ) ≤ (u.t : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
        rw [Real.rpow_one] at h2; exact h1.trans h2
      have htX : (u.t : ℝ) ≤ u.X := by change (u.t : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast (Nat.lt_two_pow_self (n := u.t)).le
      have hX1 : (1 : ℝ) ≤ u.X := ht1.trans htX
      have hh : u.h ≤ u.X := by change Real.log u.X ≤ u.X; linarith only [Real.log_le_sub_one_of_pos u.X_pos]
      have hdimX : (u.dim : ℝ) ≤ u.X := hdim.trans (hYt.trans htX)
      have hXt : (1e20 : ℝ) ≤ u.X := by linarith only [Real.add_one_le_exp (1e100 : ℝ), u.t_big, htX]
      have hXP : u.X ^ 4 ≤ u.P := by rw [u.P_eq]; exact pow_le_pow_right₀ hX1 (by omega)
      push_cast
      have h1 : 100 * (1 + (u.dim : ℝ)) * 200000000 * (2 * (u.dim : ℝ)) * u.h ≤ 80000000000 * u.X ^ 3 := by
        have hs1 : (1 + (u.dim : ℝ)) ≤ 2 * u.X := by linarith only [hdimX, hX1]
        have h2 : (1 + (u.dim : ℝ)) * (u.dim : ℝ) * u.h ≤ (2 * u.X) * u.X * u.X := by
          have hdnn : (0 : ℝ) ≤ u.dim := Nat.cast_nonneg _
          have hhnn : 0 ≤ u.h := u.h_pos.le
          exact mul_le_mul (mul_le_mul hs1 hdimX hdnn (by linarith only [hX1])) hh (hhnn) (by nlinarith only [u.X_pos])
        nlinarith only [h2, pow_nonneg u.X_pos.le 3]
      have h2 : (80000000000 : ℝ) * u.X ^ 3 ≤ u.X ^ 4 := by nlinarith only [pow_pos u.X_pos 3, hXt]
      exact h1.trans (h2.trans hXP)
    have h100 : (100 : ℝ) ≤ u.P := Edge.P_ge_100 u.big
    have hP2 : (2 : ℝ) ≤ u.P := Edge.P_ge_two u.big
    have auxP (r g P : ℝ) (hPpos : 0 < P) (hP1 : 1 ≤ P) (h100' : 100 ≤ P)
        (hr0 : 0 ≤ r) (hr1' : r ≤ 1) (hg0 : 0 ≤ g) (hgP' : g ≤ P) (a b : ℕ) (hab : 2 + b ≤ a) :
        r * (100 * g * (1 / P ^ a)) ≤ 1 / P ^ b := by
      have hmul : r * (100 * g * (1 / P ^ a)) ≤ 1 * (P * P * (1 / P ^ a)) := by
        have hg1 : 100 * g ≤ P * P := mul_le_mul h100' hgP' hg0 (by linarith only [hPpos])
        have hg2 : 100 * g * (1 / P ^ a) ≤ P * P * (1 / P ^ a) :=
          mul_le_mul_of_nonneg_right hg1 (one_div_pos.mpr (pow_pos hPpos a)).le
        exact mul_le_mul hr1' hg2 (by positivity) (by norm_num)
      have heq : 1 * (P * P * (1 / P ^ a)) = 1 / P ^ (a - 2) := by
        have ha : a = 2 + (a - 2) := by omega
        have hne : P ≠ 0 := hPpos.ne'
        conv_lhs => rw [ha]
        rw [pow_add, sq]
        field_simp [hne]
      exact hmul.trans (heq ▸ one_div_le_one_div_of_le (pow_pos hPpos b) (pow_le_pow_right₀ hP1 (by omega)))
    exact auxP u.base.ratio u.g u.P u.P_pos (by linarith only [hP2]) h100 u.base.ratio_pos.le hr1 u.g_pos.le hgP 14750 10000 (by omega)
  refine ⟨g, Edge.phi_gate T g (fun v => ?_), fun e => Edge.phi_gate T g (fun v => pointwise v e)⟩
  nth_rw 1 [split s.meter p (q v) 0]
  unfold Meter.act at hbit ⊢
  rw [gateAct_cadd, hbit, split s.meter p (q v) (0 - dir i)]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self, add_zero]
  exact pointwise v 0

lemma radius (i : Vertex u) :
    1 - 1/u.P^2000 ≤ dist (R T p q) (E T p q (dir i)) := by
  obtain ⟨g, hr, he⟩ := translate T p q i
  have h := dist_triangle4 (R T p q) (s.meter.act g (R T p q))
    (s.meter.act g (E T p q (dir i))) (E T p q 0)
  rw [base_dist, dist_comm (R ..), dist_gateAct] at h
  specialize he (dir i)
  rw [sub_self] at he
  have : 1 / u.P^10000 + 1 / u.P^10000 ≤ 1/u.P^2000 := by
    rw [show (1 : ℝ) / u.P ^ 10000 + 1 / u.P ^ 10000 = 2 / u.P ^ 10000 by ring]
    exact Edge.c_div_P_pow u.big (Edge.P_ge_two u.big) (by decide)
  linarith

lemma digit (e) : T.digitV q p e = u.h * (
    pair (E T p q e) (s.meter.f u.base p.full) - pair (E T p q e) (s.meter.f u.base p.m)) := by
  unfold E point Meter.f
  rw [T.dilate]
  have eq (x y : s.X) : u.h * pair (dil u.base.ratio x) (dil u.base.ratio y) = pair x y := by
    rw [pair_dil_left u.base.ratio_pos.le, pair_dil_right u.base.ratio_pos.le,
      ← mul_assoc u.base.ratio, ← sq, u.base.ratio_sq, mul_inv_cancel_left₀ u.h_pos.ne']
  rw [mul_sub, eq, eq]
  rfl

lemma full : s.meter.f u.base p.full = cadd (s.meter.f u.base p.m) (s.meter.f u.base p.b) :=
  s.meter.f_prod _ p.full.balanced

lemma base_pair :
    pair (E T p q 0) (s.meter.f u.base p.full) = pair (E T p q 0) (s.meter.f u.base p.m) := by
  have on : T.block.On p.m.bits (E T p q 0) :=
    T.phi_on (fun _ => base_ch ..)
  have h := T.block.pair_rect (Finset.disjoint_coe.mpr p.disj)
    on (T.block.on_zero _) (T.ch_on (s.meter.ch_f u.base p.m.balanced p.m.dep))
    (T.ch_on (s.meter.ch_f u.base p.b.balanced p.b.dep))
  rw [full]
  simpa using h

lemma digit_le (e) : |T.digitV q p e| ≤ u.h * dist (E T p q e) (E T p q 0) := by
  have h := four_point (E T p q e) (E T p q 0) (s.meter.f u.base p.full) (s.meter.f u.base p.m)
  have k := four_point (E T p q 0) (E T p q e) (s.meter.f u.base p.full) (s.meter.f u.base p.m)
  have d : dist (s.meter.f u.base p.full) (s.meter.f u.base p.m) = 1 := by
    rw [full, dist_cadd_left]
    exact bit_size s.meter p s.normalized
  rw [dist_comm] at k
  rw [d, base_pair] at h k
  rw [digit, abs_mul, abs_of_pos u.h_pos]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) u.h_pos.le

set_option maxRecDepth 20000 in
lemma digit_small (i j : Vertex u)
    (h : dist (E T p q (dir i)) (E T p q (dir j)) ≤ 2/u.P^6) :
    |T.digitV q p (dir i - dir j)| ≤ 1/u.P^4 := by
  obtain ⟨g, -, hg⟩ := translate T p q j
  have tri := dist_triangle4 (E T p q (dir i - dir j)) (s.meter.act g (E T p q (dir i)))
    (s.meter.act g (E T p q (dir j))) (E T p q 0)
  rw [dist_gateAct] at tri
  have hj := hg (dir j)
  rw [sub_self] at hj
  have b := tri.trans (add_le_add (add_le_add ((dist_comm ..).trans_le (hg (dir i))) h) hj)
  refine (digit_le ..).trans ((mul_le_mul_of_nonneg_left b u.h_pos.le).trans ?_)
  have hP2 : (2 : ℝ) ≤ u.P := Edge.P_ge_two u.big
  have h1 : 1 / u.P ^ 10000 ≤ 1 / u.P ^ 6 := one_div_le_one_div_of_le (pow_pos u.P_pos _) (pow_le_pow_right₀ (by linarith only [hP2]) (by omega))
  have h4 : (4 : ℝ) ≤ u.P := by have h10 : (10 : ℝ) ≤ u.P := Edge.P_ge_ten u.big; linarith only [h10]
  have hh : u.h ≤ u.P := by
    have h1' := Edge.h_le_P u.base
    have hXP : u.base.P ≤ u.P := by
      dsimp [ParamV.P, Param.P]; rw [u.big_X]; simp only [← pow_mul]
      exact pow_le_pow_right₀ (by change (1 : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast Nat.one_le_two_pow) (by omega)
    exact h1'.trans hXP
  calc u.h * (1 / u.P ^ 10000 + 2 / u.P ^ 6 + 1 / u.P ^ 10000)
      ≤ u.P * (1 / u.P ^ 6 + 2 / u.P ^ 6 + 1 / u.P ^ 6) := by gcongr
    _ = 4 * u.P / u.P ^ 6 := by ring
    _ = 4 / u.P ^ 5 := by field_simp [u.P_pos.ne']
    _ ≤ 1 / u.P ^ 4 := Edge.c_div_P_pow u.big h4 (by decide)

end OAI.NumberTheory.ShaFiniteness.EdgeV
end
end

-- === END OAI.NumberTheory.ShaAV.SF.Edge.Price ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Bin.Localize ===
/-!
## Localization to one bin

Bisect the score band without losing budget: split at an optimizer
(game value adds exactly; values after the probes and values of the
auxiliary game are superadditive). Keep infinitely many probe registers
through this finite process. We won't need a product decomposition by all
bins: continue with one normalized bin for each small step size.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter

private lemma bisect {s : Set ℝ} (hs : s.Nonempty) (step : ∀ x ∈ s, x/2 ∈ s)
    (e : ℝ) (he : 0 < e) : ∃ x ∈ s, x ≤ e := by
  by_contra! h
  have lb : e ∈ lowerBounds s := fun x hx => (h x hx).le
  have pos := he.trans_le (le_csInf hs (fun _ hx => lb hx))
  obtain ⟨x,hx,hlt⟩ := exists_lt_of_csInf_lt hs (show sInf s < sInf s * 2 by linarith)
  linarith [csInf_le (show BddBelow s from ⟨_,lb⟩) (step x hx)]

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  (D : Input p ι L)

/-- A normalized thermal bin with an infinite supply of probes. -/
structure Bin where
  t : ℝ
  pos : 0 < t
  X : Lab p ι L
  Y : Lab p ι L
  covers : Y.Covers X
  I : Seg L
  j : ℕ → ℕ
  inc : StrictMono j
  supp (n) : X.Supported (D.box (j n))
  left (n) : I.fst ∈ D.box (j n)
  right (n) : I.snd ∈ D.box (j n)
  band : X.game.Band I (-(t^4)) 0
  norm : I.d X.game.a = 1
  pays (n) : X.Pays Y (D.reg (j n)) t I

variable [Nonempty ι]

lemma Input.exists_bin (hN : p.P^95 ≤ log (N ι)) (t : ℝ) (ht : 0 < t)
    (ht' : t ≤ min D.eta (δ p)) :
    ∃ b : Bin D, b.t = t := by
  obtain ⟨k,X,Y,hx,hy,hp⟩ := D.select hN t ht ht'
  let good (I : Seg L) := ∃ᶠ j in atTop, X.Pays Y (D.reg j) t I
  let widths : Set ℝ := {w | ∃ (I : Seg L) (z : ℝ), I.fst ∈ D.box k ∧ I.snd ∈ D.box k ∧
                              good I ∧ X.game.Band I (z-w) z}
  have init : widths.Nonempty := by
    obtain ⟨z,hz⟩ := X.exists_band ⊤
    exact ⟨z - -z, ⊤, z, (D.box k).bot_mem, (D.box k).top_mem,
      ((eventually_ge_atTop k).mono (fun _ => hp _)).frequently, by rwa [sub_sub_cancel]⟩
  have step (w) : w ∈ widths → w/2 ∈ widths := by
    rintro ⟨I,z,l,r,g,b⟩
    obtain ⟨x,xm,o⟩ := X.optimal hx l r (z-w/2)
    have hsplit : good (I.left o.mem) ∨ good (I.right o.mem) :=
      frequently_or_distrib.mp (g.mono (fun _ h => h.split o))
    rcases hsplit with h|h
    · exact ⟨I.left o.mem, z, l,xm,h,b.left o⟩
    · refine ⟨I.right o.mem, z-w/2,xm,r,h,?_⟩
      rw [show z-w/2-w/2 = z-w by ring]
      exact b.right o
  obtain ⟨w,⟨I,z,l,r,g,b⟩,hw⟩ := bisect init step (t^4) (pow_pos ht _)
  obtain ⟨j,hj,ok⟩ := extraction_of_frequently_atTop (g.and_eventually (eventually_ge_atTop k))
  have apos : 0 < I.d X.game.a := by
    by_contra! h
    exact (ok 0).1.pos.not_ge (X.game.value_le _ h (b.upper.trans
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h)))
  let c := (exp (z / ρ p) * I.d X.game.a)⁻¹
  have cp : 0 < c := by unfold c; positivity
  have re := X.rebase z cp
  refine ⟨⟨t,ht, X.move z c, Y.move z c, hy.move .., I, j, hj, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact fun n => (hx.move z c).mono (D.box_mono (ok n).2)
  · exact fun n => D.box_mono (ok n).2 l
  · exact fun n => D.box_mono (ok n).2 r
  · exact (b.rebase re).widen (by linarith) (by linarith)
  · rw [re.a, mul_assoc, inv_mul_cancel₀ (by positivity : exp (z / ρ p) * I.d X.game.a ≠ 0)]
  · exact fun n => (ok n).1.move z cp

open Topology

/-- Ultrafiltered sequence of bins at the origin. -/
structure Frame where
  logN : log (N ι) ≤ p.P^105
  ultra : Ultrafilter (Bin D)
  lim : Tendsto Bin.t (ultra : Filter (Bin D)) (𝓝 0)

lemma Input.frame (hN : log (N ι) ∈ Set.Icc (p.P^95) (p.P^105)) :
    Nonempty (Frame D) := by
  let f := comap (Bin.t : Bin D → ℝ) (𝓝 0)
  have : f.NeBot := by
    refine comap_neBot_iff.mpr (fun s hs => ?_)
    have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ s ∧ 0 < t ∧ t ≤ min D.eta (δ p) :=
      Eventually.and (mem_nhdsWithin_of_mem_nhds hs)
        (Ioc_mem_nhdsGT (lt_min D.eta_pos (δ_pos p)))
    obtain ⟨t,ht,h₁,h₂⟩ := near.exists
    obtain ⟨b,e⟩ := D.exists_bin hN.1 t h₁ h₂
    exact ⟨b,e.symm ▸ ht⟩
  exact ⟨⟨hN.2, Ultrafilter.of f, tendsto_iff_comap.mpr (Ultrafilter.of_le _)⟩⟩

end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Bin.Localize ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Tangent.Basic ===
/-!
## The lattice of finite-charge cut germs

We use an unquotiented ultraproduct. The upper band threshold
(zero) is optimal at the lower cut; the charge of a cut is the
corresponding regret divided by Kt. The tangent lattice consists
of cut sequences with finite limiting charge and bounded register
depth.
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

section Limits

omit [FlagTheory.{u}] in
lemma tendsto_avg {J : Type*} [Fintype J] {B : Type*} {u : Filter B} {f : J → B → ℝ} {a : J → ℝ}
    (h : ∀ i, Tendsto (f i) u (𝓝 (a i))) :
    Tendsto (fun b => 𝔼 i, f i b) u (𝓝 (𝔼 i, a i)) := by
  simp only [Finset.expect]
  exact (tendsto_finsetSum _ (fun i _ => h i)).const_mul _

variable {B : Type*} {u : Ultrafilter B} {f g k : B → ℝ} {a b : ℝ}
omit [FlagTheory.{u}]

lemma converges_bounded (h : ∀ᶠ x in (u : Filter B), a ≤ f x ∧ f x ≤ b) :
    ∃ z, Tendsto f u (𝓝 z) := by
  obtain ⟨z,-,hz⟩ := isCompact_Icc (a := a) (b := b) |>.ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr h)
  exact ⟨_,hz⟩

lemma converges_between (hl : Tendsto g u (𝓝 a)) (hr : Tendsto k u (𝓝 b))
    (h : ∀ x, g x ≤ f x ∧ f x ≤ k x) :
    ∃ z, Tendsto f u (𝓝 z) := by
  obtain ⟨a',ha⟩ := exists_lt a
  obtain ⟨b',hb⟩ := exists_gt b
  refine converges_bounded (a := a') (b := b') ?_
  filter_upwards [hl.eventually (le_mem_nhds ha), hr.eventually (ge_mem_nhds hb)]
    with x l r using ⟨l.trans (h x).1, (h x).2.trans r⟩

lemma ultr_eq {l : Filter B} [l.NeBot]
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (h : ∀ x, f x = g x) :
    a = b := tendsto_nhds_unique (hf.congr h) hg

end Limits

namespace Bin
variable (b : Bin D)

def m (l : Option ι) (x : L) : ℝ := b.X.μ l x - b.X.μ l b.I.fst

@[simp] lemma m_fst (l) : b.m l b.I.fst = 0 := sub_self _

lemma m_mono (l) : Monotone (b.m l) :=
  fun _ _ h => sub_le_sub_right ((b.X.strict _).monotone h) _

lemma m_nn (l) {x} (hx : x ∈ b.I) : 0 ≤ b.m l x :=
  sub_nonneg.mpr ((b.X.strict _).monotone hx.1)

lemma m_root : b.m none b.I.snd = 1 := b.norm

lemma btotal_le : b.I.d b.X.game.b ≤ 1 :=
  b.band.upper_zero.trans_eq b.norm

lemma btotal_ge : 1 - K p * b.t ^ 4 ≤ b.I.d b.X.game.b := by
  refine le_trans ?_ b.band.lower
  rw [b.norm, mul_one, mul_neg, sub_eq_neg_add]
  exact add_one_le_exp _

lemma value_le : b.X.game.value b.I ≤ 1 :=
  b.X.game.value_le b.I b.norm.le b.btotal_le

def g (x : L) := b.X.game.obj 0 x - b.X.game.obj 0 b.I.fst

lemma g_eq (x) : b.g x = b.m none x - 𝔼 i, b.m (some i) x := by
  simp [g, m, Game.obj, Lab.game_a, Lab.game_b, Finset.expect_sub_distrib]
  ring

def charge (x : L) := b.g x / (K p * b.t)

lemma charge_sub : Submod b.charge := by
  intro x y
  unfold charge g
  rw [← add_div, ← add_div, sub_add_sub_comm, sub_add_sub_comm (b.X.game.obj _ x)]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (b.X.game.obj_sub 0 x y) _)
    (mul_pos (K_pos p) b.pos).le

lemma charge_nn {x} (hx : x ∈ b.I) : 0 ≤ b.charge x :=
  div_nonneg (sub_nonneg.mpr (b.band.high.le hx)) (mul_pos (K_pos p) b.pos).le

@[simp] lemma charge_fst : b.charge b.I.fst = 0 := by simp [charge, g]

lemma charge_snd : b.charge b.I.snd ≤ b.t ^ 3 := by
  rw [charge, div_le_iff₀ (mul_pos (K_pos p) b.pos)]
  change b.I.d (b.X.game.obj 0) ≤ _
  rw [Game.d_obj, mul_zero, exp_zero, one_mul, b.norm]
  linarith [b.btotal_ge]

end Bin

namespace Frame
variable (r : Frame D)

abbrev u : Filter (Bin D) := r.ultra

lemma lim_left : Tendsto (fun b => b.charge b.I.fst) r.u (𝓝 0) :=
  tendsto_const_nhds.congr (fun b => b.charge_fst.symm)

lemma lim_right : Tendsto (fun b => b.charge b.I.snd) r.u (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun b => b.charge_nn b.I.snd_mem) (fun b => b.charge_snd)
  simpa using r.lim.pow 3

structure Tan where
  val : Bin D → L
  mem (b) : val b ∈ b.I
  depth : ∀ᶠ n in atTop, ∀ b, val b ∈ D.box (b.j n)
  finite : ∃ z, Tendsto (fun b => b.charge (val b)) r.u (𝓝 z)

def h (x : r.Tan) := limUnder r.u (fun b => b.charge (x.val b))

lemma lim_h (x : r.Tan) : Tendsto (fun b => b.charge (x.val b)) r.u (𝓝 (r.h x)) :=
  tendsto_nhds_limUnder x.finite

namespace Tan
variable {r}

lemma inj : Function.Injective (@Tan.val _ _ _ _ _ _ _ r) := fun a b h => by cases a; cases b; congr

instance : PartialOrder r.Tan := PartialOrder.lift val inj

lemma le_iff {x y : r.Tan} : x ≤ y ↔ ∀ b, x.val b ≤ y.val b := Iff.rfl

instance : Min r.Tan where
  min x y := {
    val := x.val ⊓ y.val
    mem b := b.I.inf_mem (x.mem b) (y.mem b)
    depth := by
      filter_upwards [x.depth, y.depth] with n hx hy b
      exact (D.box _).inf_mem (hx b) (hy b)
    finite := by
      refine converges_between (tendsto_const_nhds (x := 0)) ((r.lim_h x).add (r.lim_h y))
        (fun b => ⟨b.charge_nn (b.I.inf_mem (x.mem b) (y.mem b)), ?_⟩)
      exact le_of_add_le_of_nonneg_left (b.charge_sub ..)
        (b.charge_nn (b.I.sup_mem (x.mem b) (y.mem b)))
  }

instance : Max r.Tan where
  max x y := {
    val := x.val ⊔ y.val
    mem b := b.I.sup_mem (x.mem b) (y.mem b)
    depth := by
      filter_upwards [x.depth, y.depth] with n hx hy b
      exact (D.box _).sup_mem (hx b) (hy b)
    finite := by
      refine converges_between (tendsto_const_nhds (x := 0)) ((r.lim_h x).add (r.lim_h y))
        (fun b => ⟨b.charge_nn (b.I.sup_mem (x.mem b) (y.mem b)), ?_⟩)
      exact le_of_add_le_of_nonneg_right (b.charge_sub ..)
        (b.charge_nn (b.I.inf_mem (x.mem b) (y.mem b)))
  }

instance : Lattice r.Tan :=
  Function.Injective.lattice val inj Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsModularLattice r.Tan :=
  ⟨fun {_} y {_} h b => (sup_inf_assoc_of_le (y.val b) (h b)).le⟩

instance : BoundedOrder r.Tan where
  bot := ⟨fun b => b.I.fst, fun b => b.I.fst_mem,
    .of_forall (fun n b => b.left n), _, r.lim_left⟩
  top := ⟨fun b => b.I.snd, fun b => b.I.snd_mem,
    .of_forall (fun n b => b.right n), _, r.lim_right⟩
  bot_le x b := (x.mem b).1
  le_top x b := (x.mem b).2

@[simp] lemma val_inf (x y : r.Tan) (b) : (x ⊓ y).val b = x.val b ⊓ y.val b := rfl
@[simp] lemma val_sup (x y : r.Tan) (b) : (x ⊔ y).val b = x.val b ⊔ y.val b := rfl
@[simp] lemma val_bot (b) : (⊥ : r.Tan).val b = b.I.fst := rfl
@[simp] lemma val_top (b) : (⊤ : r.Tan).val b = b.I.snd := rfl

end Tan

lemma h_nn (x) : 0 ≤ r.h x :=
  ge_of_tendsto' (r.lim_h x) (fun b => b.charge_nn (x.mem b))

@[simp] lemma h_bot : r.h ⊥ = 0 := r.lim_left.limUnder_eq
@[simp] lemma h_top : r.h ⊤ = 0 := r.lim_right.limUnder_eq

lemma h_sub : Submod r.h := fun x y =>
  le_of_tendsto_of_tendsto' ((r.lim_h _).add (r.lim_h _)) ((r.lim_h _).add (r.lim_h _))
    fun b => b.charge_sub (x.val b) (y.val b)

lemma lim_g (x : r.Tan) : Tendsto (fun b => b.g (x.val b)) r.u (𝓝 0) := by
  have h := (r.lim_h x).mul (r.lim.const_mul (K p))
  rw [mul_zero, mul_zero] at h
  exact h.congr fun b => div_mul_cancel₀ _ (mul_pos (K_pos p) b.pos).ne'

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Tangent.Basic ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Tangent.Rank ===
/-!
## The tangent ranks and guessing budget

On finite-charge cuts the root mass agrees in the limit with the
mixture of endpoint masses. By sub/supermodularity this forces all
limiting masses to be valuations.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

lemma Bin.m_bound (b : Bin D) (l : Option ι) {x} (hx : x ∈ b.I) :
    b.m l x ≤ 1 + N ι := by
  refine (b.m_mono l hx.2).trans ?_
  cases l with
  | none => rw [b.m_root]; simp [N]
  | some i =>
    refine (b.X.d_le_b i b.I).trans ?_
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) b.btotal_le).trans
      (le_add_of_nonneg_left zero_le_one)

namespace Frame
variable (r : Frame D)

/-- Raw limit for any bin family (without the finite charge requirement). -/
def weight (l : Option ι) (x : Bin D → L) :=
  limUnder r.u (fun b => b.m l (x b))

lemma lim_weight (l) {x} (hx : ∀ b, x b ∈ b.I) :
    Tendsto (fun b => b.m l (x b)) r.u (𝓝 (r.weight l x)) :=
  tendsto_nhds_limUnder (converges_bounded
    (.of_forall fun b => ⟨b.m_nn l (hx b), b.m_bound l (hx b)⟩))

def w (l : Option ι) (x : r.Tan) := r.weight l x.val

lemma lw (l) (x) :
    Tendsto (fun b => b.m l (x.val b)) r.u (𝓝 (r.w l x)) :=
  r.lim_weight l x.mem

lemma balance (x) : (𝔼 i, r.w (some i) x) = r.w none x :=
  (sub_eq_zero.mp (ultr_eq ((r.lw none x).sub (tendsto_avg fun i => r.lw (some i) x))
    (r.lim_g x) (fun b => (b.g_eq _).symm))).symm

lemma mod_w (x y) (l) :
    r.w l (x ⊓ y) + r.w l (x ⊔ y) = r.w l x + r.w l y := by
  have hr : r.w none (x ⊓ y) + r.w none (x ⊔ y) ≤ r.w none x + r.w none y := by
    refine le_of_tendsto_of_tendsto' ((r.lw _ _).add (r.lw _ _)) ((r.lw _ _).add (r.lw _ _))
      fun b => ?_
    unfold Bin.m
    rw [sub_add_sub_comm, sub_add_sub_comm _ _ _ (b.X.μ _ b.I.fst)]
    exact sub_le_sub_right (b.X.sub ..) _
  have he i : r.w (some i) x + r.w (some i) y ≤
      r.w (some i) (x ⊓ y) + r.w (some i) (x ⊔ y) := by
    refine le_of_tendsto_of_tendsto' ((r.lw _ _).add (r.lw _ _)) ((r.lw _ _).add (r.lw _ _))
      fun b => ?_
    unfold Bin.m
    rw [sub_add_sub_comm, sub_add_sub_comm _ _ _ (b.X.μ _ b.I.fst)]
    exact sub_le_sub_right (b.X.supermod ..) _
  cases l with
  | none =>
    apply le_antisymm hr
    simp only [← balance, ← Finset.expect_add_distrib]
    exact avg_le he
  | some i =>
    refine le_antisymm ?_ (he i)
    by_contra! h
    apply hr.not_gt
    simp only [← balance, ← Finset.expect_add_distrib]
    exact Finset.expect_lt_expect (fun j _ => he j) ⟨i, Finset.mem_univ _, h⟩

/-- The rank contributed by each leg on the tangent lattice. -/
def ν (l : Option ι) : Val r.Tan where
  eval x := r.weight l x.val
  mono := fun {x y} h => le_of_tendsto_of_tendsto' (r.lw l x) (r.lw l y)
    fun b => b.m_mono l (h b)
  add x y := r.mod_w x y l

lemma lim_ν (l) (x) :
    Tendsto (fun b => b.m l (x.val b)) r.u (𝓝 (r.ν l x)) :=
  r.lw l x

@[simp] lemma ν_bot (l) : r.ν l ⊥ = 0 :=
  ultr_eq (r.lim_ν l _) tendsto_const_nhds (fun b => b.m_fst l)

@[simp] lemma ν_total : r.ν none ⊤ = 1 :=
  ultr_eq (r.lim_ν none _) tendsto_const_nhds (fun b => b.m_root)

lemma ν_nn (l) (x) : 0 ≤ r.ν l x := (r.ν_bot l).symm.trans_le ((r.ν l).mono bot_le)

lemma ν_avg (x) : (𝔼 i, r.ν (some i) x) = r.ν none x := r.balance x

lemma d1_avg (x y) : (𝔼 i, (r.ν (some i)).d1 x y) = (r.ν none).d1 x y := by
  simp only [Val.d1_eq_sub, Finset.expect_sub_distrib, ν_avg]

lemma d_avg (I : Seg r.Tan) : (𝔼 i, I.d (r.ν (some i))) = I.d (r.ν none) := by
  simp [Seg.d, Finset.expect_sub_distrib, ν_avg]

/-- A segment at component b. -/
def raw (I : Seg r.Tan) (b : Bin D) : Seg L :=
  Seg.mk (Tan.le_iff.mp I.fst_le_snd b)

lemma raw_le (I) (b) : r.raw I b ≤ b.I := ⟨(I.fst.mem b).1, (I.snd.mem b).2⟩

lemma raw_mem {I : Seg r.Tan} {x : r.Tan} (hx : x ∈ I) (b) : x.val b ∈ r.raw I b :=
  ⟨Tan.le_iff.mp hx.1 b, Tan.le_iff.mp hx.2 b⟩

lemma lim_inc (I) (l) :
    Tendsto (fun b => (r.raw I b).d (b.X.μ l)) r.u (𝓝 (I.d (r.ν l))) :=
  ((r.lim_ν l I.snd).sub (r.lim_ν l I.fst)).congr fun _ => sub_sub_sub_cancel_right ..

end Frame

/-- Raw guessing resource on segments. -/
def Bin.aux (b : Bin D) (I : Seg L) := b.Y.game.value I / N ι ^ θ p

lemma Bin.budget (b : Bin D) : Budget b.aux where
  nn I := div_nonneg (b.Y.game.budget.nn I) (rpow_nonneg (Nat.cast_nonneg _) _)
  split I _ h := by
    unfold Bin.aux
    rw [← add_div]
    exact div_le_div_of_nonneg_right (b.Y.game.budget.split I h)
      (rpow_nonneg (Nat.cast_nonneg _) _)

namespace Frame
variable (r : Frame D)

theorem guess [Nonempty ι] {c : ℝ} (h : ∀ᶠ b in r.u, b.aux b.I ≤ c) :
    ∃ G, Budget G ∧ G ⊤ ≤ c ∧ ∀ (I : Seg r.Tan) (i : ι), I.d (r.ν (some i)) / N ι ≤ G I := by
  have lim (I : Seg r.Tan) : ∃ v, Tendsto (fun b => b.aux (r.raw I b)) r.u (𝓝 v) :=
    converges_bounded (h.mono fun b hb => ⟨b.budget.nn _, (b.budget.mono (r.raw_le I b)).trans hb⟩)
  choose G hg using lim
  refine ⟨G, ⟨fun I => ge_of_tendsto' (hg I) (fun b => b.budget.nn _), ?_⟩,
    le_of_tendsto (hg ⊤) h, ?_⟩
  · intro I x hx
    exact le_of_tendsto_of_tendsto' ((hg _).add (hg _)) (hg I) fun b =>
      b.budget.split _ (r.raw_mem hx b)
  · intro I i
    rw [← add_zero (G I)]
    exact le_of_tendsto_of_tendsto' ((r.lim_inc I _).div_const _) ((hg I).add (r.lim_g I.fst))
      fun b => b.covers.guess b.band (r.raw_le I b) i

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Tangent.Rank ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Tangent.Gate ===
/-!
## The fresh probe inside the tangent lattice

Probe cuts have zero charge. More generally restricting *inside*
any older tangent interval they pull back all ranks in proportion
to their length.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

namespace Bin
variable (b : Bin D) (n : ℕ) {U : L}

/-- Gate the probe cut to the bin. -/
def gate (U : L) := b.I.res (D.copy (b.j n) U)

lemma gate_mem (U : L) : b.gate n U ∈ b.I := b.I.res_mem _

@[simp] lemma gate_bot : b.gate n ⊥ = b.I.fst := by simp [gate]
@[simp] lemma gate_top : b.gate n ⊤ = b.I.snd := by simp [gate]

lemma gate_mono : Monotone (b.gate n) :=
  b.I.res_mono.comp (D.copy _).toOrderIso.monotone

lemma gate_box (hu : U ∈ D.base) {k} (h : n < k) : b.gate n U ∈ D.box (b.j k) :=
  (D.box _).sup_mem (b.left _) ((D.box _).inf_mem
    (D.single_box (b.inc h) (D.copy_on_base hu _)) (b.right _))

lemma disjoint : Disjoint (Set.Iio (b.j n)) {b.j n} := by simp

lemma factor (l) {I : Seg L} (hl : I.fst ∈ D.box (b.j n)) (hr : I.snd ∈ D.box (b.j n))
    (hu : U ∈ D.base) :
    b.X.μ l (I.res (D.copy (b.j n) U)) - b.X.μ l I.fst = I.d (b.X.μ l) * len U := by
  rw [← (D.copy (b.j n)).len_eq U]
  exact mass_res D.S (b.disjoint n) (b.supp n l) hl hr
    (D.copy_on_base hu _) (b.X.cap l) (α_ne p l)

lemma m_gate (hu : U ∈ D.base) (l) :
    b.m l (b.gate n U) = b.m l b.I.snd * len U :=
  b.factor n l (b.left n) (b.right n) hu

lemma charge_gate (hu : U ∈ D.base) :
    b.charge (b.gate n U) = b.charge b.I.snd * len U := by
  simp only [charge, g_eq, b.m_gate n hu, ← Finset.expect_mul, ← sub_mul]
  rw [mul_div_right_comm]

end Bin

namespace Frame
variable (r : Frame D) (n : ℕ) {U V : L}

lemma lim_gate (hu : U ∈ D.base) :
    Tendsto (fun b => b.charge (b.gate n U)) r.u (𝓝 0) := by
  simp_rw [Bin.charge_gate _ n hu]
  simpa using r.lim_right.mul_const (len U)

end Frame

namespace Input
variable (D)

omit [Fintype ι]

def hull (U : L) := sInf {V | V ∈ D.base ∧ U ≤ V}

lemma hull_mem (U) : D.hull U ∈ D.base :=
  D.base.sInfClosed' (fun _ h => h.1)

lemma hull_eq {U} (hu : U ∈ D.base) : D.hull U = U :=
  le_antisymm (sInf_le (show _ ∈ {V | V ∈ D.base ∧ U ≤ V} from ⟨hu,le_rfl⟩))
    (le_sInf fun _ h => h.2)

lemma hull_mono : Monotone D.hull := fun _ _ h =>
  sInf_le_sInf fun _ hv => ⟨hv.1, h.trans hv.2⟩

end Input

namespace Frame
variable (r : Frame D) (n : ℕ) {U V : L}

/-- Lift probe cuts into the bin; on cuts outside the probe use their upper hull. -/
def gate (U : L) : r.Tan where
  val b := b.gate n (D.hull U)
  mem b := b.gate_mem ..
  depth := (eventually_gt_atTop n).mono fun _ h b => b.gate_box n (D.hull_mem U) h
  finite := ⟨_, r.lim_gate n (D.hull_mem U)⟩

lemma val_gate (hu : U ∈ D.base) (b) : (r.gate n U).val b = b.gate n U :=
  congrArg (b.gate n) (D.hull_eq hu)

lemma gate_mono : Monotone (r.gate n) :=
  fun _ _ h b => b.gate_mono n (D.hull_mono h)

@[simp] lemma gate_bot : r.gate n ⊥ = ⊥ := by
  apply Tan.inj; funext b; rw [r.val_gate n D.base.bot_mem, Bin.gate_bot, Tan.val_bot]

@[simp] lemma gate_top : r.gate n ⊤ = ⊤ := by
  apply Tan.inj; funext b; rw [r.val_gate n D.base.top_mem, Bin.gate_top, Tan.val_top]

@[simp] lemma h_gate (U) : r.h (r.gate n U) = 0 :=
  (r.lim_gate n (D.hull_mem U)).limUnder_eq

lemma ν_gate (l) (hu : U ∈ D.base) :
    r.ν l (r.gate n U) = r.ν l ⊤ * len U := by
  refine ultr_eq (r.lim_ν _ _) ((r.lim_ν _ _).mul_const _) fun b => ?_
  rw [r.val_gate n hu, b.m_gate n hu, Tan.val_top]

/-- The segment is supported strictly before the probe register. -/
def Early (I : Seg r.Tan) := ∀ b,
  (r.raw I b).fst ∈ D.box (b.j n) ∧ (r.raw I b).snd ∈ D.box (b.j n)

lemma eventually_early (I : Seg r.Tan) : ∀ᶠ n in atTop, r.Early n I :=
  (I.fst.depth.and I.snd.depth).mono fun _ h b => ⟨h.1 b, h.2 b⟩

lemma val_res_gate (I : Seg r.Tan) (hu : U ∈ D.base) (b) :
    (I.res (r.gate n U)).val b = (r.raw I b).res (D.copy (b.j n) U) := by
  change (r.raw I b).res ((r.gate n U).val b) = _
  rw [r.val_gate n hu, Bin.gate, Seg.res_res (r.raw_le I b)]

variable {r n} {I : Seg r.Tan}

lemma Early.ν_res (e : r.Early n I) (l) (hu : U ∈ D.base) :
    r.ν l (I.res (r.gate n U)) - r.ν l I.fst = I.d (r.ν l) * len U := by
  refine ultr_eq ((r.lim_ν _ _).sub (r.lim_ν _ _)) ((r.lim_inc _ _).mul_const _) fun b => ?_
  rw [r.val_res_gate n I hu, Bin.m, Bin.m, sub_sub_sub_cancel_right]
  exact b.factor n l (e b).1 (e b).2 hu

lemma Early.sup (e : r.Early n I) (hu : U ∈ D.base) (hv : V ∈ D.base) :
    I.res (r.gate n (U ⊔ V)) = I.res (r.gate n U) ⊔ I.res (r.gate n V) := by
  apply Tan.inj; funext b
  rw [r.val_res_gate n I (D.base.sup_mem hu hv), Tan.val_sup,
    r.val_res_gate n I hu, r.val_res_gate n I hv, OrderIso.map_sup]
  exact res_probe_sup D.S (b.disjoint n) (e b).2 (D.copy_on_base hu _) (D.copy_on_base hv _)

lemma Early.gap (e : r.Early n I) (l) (hu : U ∈ D.base) (hv : V ∈ D.base) :
    (r.ν l).gap (I.res (r.gate n U)) (I.res (r.gate n V)) = I.d (r.ν l) * gap U V := by
  rw [Val.gap_eq_sup, ← e.sup hu hv, gap_eq_sup, mul_sub, ← e.ν_res l (D.base.sup_mem hu hv),
    ← e.ν_res l hv, sub_sub_sub_cancel_right]

lemma Early.d1 (e : r.Early n I) (l) (hu : U ∈ D.base) (hv : V ∈ D.base) :
    (r.ν l).d1 (I.res (r.gate n U)) (I.res (r.gate n V)) = I.d (r.ν l) * d1 U V := by
  rw [Val.d1_eq, e.gap l hu hv, e.gap l hv hu, d1_eq, mul_add]

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Tangent.Gate ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Response.Raw ===
/-!
## Response of a thermal leg to a fresh flag
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}


section Exp
omit [FlagTheory.{u}]

/-- Continuous thermal slope at the origin. -/
def pulse (a s x : ℝ) := x * dslope exp 0 (a * (s * x))

lemma pulse_limit {B : Type*} {u : Filter B} {s x : B → ℝ} {v}
    (a : ℝ) (hs : Tendsto s u (𝓝 0)) (hx : Tendsto x u (𝓝 v)) :
    Tendsto (fun b => pulse a (s b) (x b)) u (𝓝 v) := by
  have h := (hs.mul hx).const_mul a
  rw [zero_mul, mul_zero] at h
  simpa [pulse] using! hx.mul ((continuousAt_dslope_same.mpr differentiableAt_exp).tendsto.comp h)

lemma pulse_eq (a s x) : a * s * pulse a s x = exp (a * (s * x)) - 1 := by
  simpa [pulse, mul_assoc] using sub_smul_dslope exp 0 (a * (s * x))

lemma pulse_div {a s} (ha : a ≠ 0) (hs : s ≠ 0) (x) :
    pulse a s x = (exp (a * (s * x)) - 1) / (a*s) :=
  (eq_div_iff (mul_ne_zero ha hs)).mpr ((mul_comm ..).trans (pulse_eq ..))

end Exp

namespace Bin
variable (b : Bin D) (n : ℕ) (l : Option ι) (s : ℝ)

def after (T : F L) := cadd (b.X.x l) (dil s (D.send (b.j n) T))

def post (T : F L) := mass (α p l) (b.after n l s T)

def postM (T : F L) (x : L) :=
  b.post n l s T x - b.post n l s T b.I.fst

def reply (T : F L) (x : L) :=
  (b.postM n l s T x - b.m l x) / (α p l * s)

@[simp] lemma reply_zero (x) : b.reply n l s 0 x = 0 := by
  simp [reply, postM, post, after, Input.send_zero, m, Lab.μ]

@[simp] lemma reply_left (T) : b.reply n l s T b.I.fst = 0 := by simp [reply, postM]

variable {s} {T T' : F L}

lemma after_cap (h : Capped T) : Capped (b.after n l s T) :=
  (b.X.cap _).cadd ((D.send_cap _ h).dil _)

lemma post_shift (hs : 0 < s) (c : Capped T) (z : ℝ) (x) :
    b.postM n l s (shift T z) x =
      exp (α p l * (s * z)) * b.postM n l s T x := by
  have e (y) :
      b.post n l s (shift T z) y = exp (α p l * (s*z)) * b.post n l s T y := by
    rw [post, show b.after n l s (shift T z) = shift (b.after n l s T) (s*z) by
        simp [after, Input.send_shift, dil_shift hs.le, cadd_shift_right],
      post, mass, mass, pot_shift _ (b.after_cap n l c), mul_left_comm]
  rw [postM, e, e, ← mul_sub, postM]

lemma reply_shift (hs : 0 < s) (c : Capped T) (z : ℝ) (x) :
    b.reply n l s (shift T z) x =
      exp (α p l * (s * z)) * b.reply n l s T x + pulse (α p l) s z * b.m l x := by
  rw [reply, b.post_shift n l hs c, reply, pulse_div (α_ne p l) hs.ne']
  ring

lemma reply_anchor (hs : 0 < s) (z : ℝ) (x) :
    b.reply n l s (anchor z) x = pulse (α p l) s z * b.m l x := by
  rw [anchor, b.reply_shift n l hs capped_zero, reply_zero, mul_zero, zero_add]

lemma d_reply (s T) (I : Seg L) :
    I.d (b.reply n l s T) =
      (I.d (pot (α p l) (b.after n l s T)) - I.d (pot (α p l) (b.X.x l))) / s := by
  simp only [Seg.d, reply, ← sub_div, postM, m, sub_sub_sub_comm _ (_ - _),
    sub_sub_sub_cancel_right, post, Lab.μ, mass, ← mul_sub]
  rw [mul_div_mul_left _ _ (α_ne p l)]

lemma d_reply_mono (hs : 0 < s) (c : Capped T) (c' : Capped T') (h : T ≤ T') (I : Seg L) :
    I.d (b.reply n l s T) ≤ I.d (b.reply n l s T') := by
  rw [d_reply, d_reply]
  exact div_le_div_of_nonneg_right (sub_le_sub_right
    (pot_mono _ (b.after_cap n l c) (b.after_cap n l c') (cadd_mono le_rfl
      (dil_mono _ (D.send_mono _ h))) I) _) hs.le

lemma reply_mono (hs : 0 < s) (c : Capped T) (c' : Capped T') (h : T ≤ T') {x} (hx : x ∈ b.I) :
    b.reply n l s T x ≤ b.reply n l s T' x := by
  simpa [Seg.d] using b.d_reply_mono n l hs c c' h (b.I.left hx)

lemma reply_dil (hs : 0 < s) {d : ℝ} (hd : 0 < d) (T x) :
    b.reply n l s (dil d T) x = d * b.reply n l (s*d) T x := by
  have e : b.post n l s (dil d T) = b.post n l (s*d) T := by
    simp [post, after, Input.send_dil, dil_mul hs.le hd.le]
  rw [reply, postM, e, reply, postM, ← mul_assoc, ← div_div _ _ d, mul_div_cancel₀ _ hd.ne']

variable {U : L}

lemma post_gate (s) (c : Capped T) (ht : Lives D.base T) (hu : U ∈ D.base) :
    b.postM n l s T (b.gate n U) = b.m l b.I.snd * mass (α p l) (dil s T) U := by
  rw [postM, post, after, ← D.send_dil, ← D.mass_send (b.j n) (α p l) (c.dil s)]
  exact mass_factor D.S (b.disjoint n) (b.supp n l) (D.send_on _ (ht.dil s))
    (b.left n) (b.right n) (D.copy_on_base hu _) (b.X.cap _) (D.send_cap _ (c.dil s))
    (α_ne p l)

lemma reply_gate (hs : 0 < s) (c : Capped T) (ht : Lives D.base T) (hu : U ∈ D.base)
    {f g} (rf : D.Reads l T f) (rg : D.Reads l (indic U) g) :
    b.reply n l s T (b.gate n U) =
      b.m l b.I.snd * D.law l (fun x => g x * pulse (α p l) s (f x)) := by
  have e : D.law l g = len U := rg.law.trans (len_ind _)
  rw [reply, b.post_gate n l s c ht hu, rf.mass rg (α_ne p l) hs.le c,
    b.m_gate n hu, ← mul_sub, mul_div_assoc, ← e, ← Read.sub, ← Read.div]
  congr 1
  refine Read.congr _ fun x => ?_
  rw [pulse_div (α_ne p l) hs.ne']
  ring


lemma postM_eq (hs : 0 < s) (T x) :
    b.postM n l s T x = b.m l x + (α p l * s) * b.reply n l s T x := by
  rw [reply, mul_div_cancel₀ _ (mul_ne_zero (α_ne p l) hs.ne'), add_sub_cancel]

def shock (c : ℝ) (R : F L) (X : ι → F L) (x : L) :=
  (b.postM n none (b.t*c) R x - 𝔼 i, b.postM n (some i) (b.t*c) (X i) x) / (K p * (b.t*c))

lemma shock_eq {c : ℝ} (hc : 0 < c) (R X x) :
    b.shock n c R X x = b.charge x / c - θ p * b.reply n none (b.t*c) R x -
      ρ p * (𝔼 i, b.reply n (some i) (b.t*c) (X i) x) := by
  have hs := mul_pos b.pos hc
  simp only [shock, b.postM_eq n _ hs, α, Finset.expect_add_distrib, ← Finset.mul_expect,
    ← K_ρ, ← K_θ, charge, g_eq]
  field_simp [(K_pos p).ne', b.pos.ne']
  ring

lemma shock_sub {c : ℝ} (hc : 0 < c) (R X) :
    Submod (b.shock n c R X) := by
  have h (l) (T) (x y) :
      b.postM n l (b.t*c) T x + b.postM n l (b.t*c) T y =
      α p l * (pot (α p l) (b.after n l (b.t*c) T) x + pot (α p l) (b.after n l (b.t*c) T) y) -
        2 * b.post n l (b.t*c) T b.I.fst := by
    rw [postM, postM, sub_add_sub_comm, ← two_mul, post, mass, mass, ← mul_add]
  intro x y
  unfold shock
  rw [← add_div, ← add_div, sub_add_sub_comm, sub_add_sub_comm _ _ _ (𝔼 i, _)]
  refine div_le_div_of_nonneg_right (sub_le_sub ?_ ?_)
    (mul_pos (K_pos p) (mul_pos b.pos hc)).le
  · rw [h,h]
    exact sub_le_sub_right (mul_le_mul_of_nonpos_left (pot_supermod ..) (α_neg p).le) _
  · rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    refine avg_le fun i => ?_
    rw [h,h]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (pot_supermod ..) (α_pos p i).le) _

end Bin
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Response.Raw ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
