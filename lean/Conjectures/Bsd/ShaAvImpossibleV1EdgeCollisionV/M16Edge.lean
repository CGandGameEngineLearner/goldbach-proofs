import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M15Edge

/-!
ShaAV EdgeCollisionV port part 16/20 (8 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Edge.Shift ===
/-!
# Box shifts

A simultaneous finite gate across all cells, with mismatch probability controlled
by a small boundary layer.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR

/-- Vertices of the direction cube. -/
abbrev Vertex (u : Param) := Fin u.d → Fin 2

variable {u : Param}

def dir (i : Vertex u) : Dir u := fun k => i k

lemma edge {i j : Vertex u} (h : i ≠ j) : IsEdge (dir i - dir j) := by
  refine ⟨fun k => ?_, sub_ne_zero.mpr (fun eq => h ?_)⟩
  · change |(i k:ℤ) - j k| ≤ 1
    rw [abs_le]
    omega
  · funext k
    apply Fin.ext
    exact_mod_cast show (i k:ℤ) = (j k:ℤ) from congrFun eq k

set_option maxRecDepth 20000 in
lemma log_card : Real.log (Fintype.card (Vertex u)) ∈ Set.Icc (u.P^95) (u.P^105) := by
  unfold Vertex
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  constructor
  · rw [u.d_real]; unfold Param.P
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hX1 : (1 : ℝ) ≤ u.X := by
      change (1 : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast Nat.one_le_two_pow
    calc ((u.X ^ 10) ^ 10) ^ 95 = u.X ^ 9500 := by rw [← pow_mul, ← pow_mul]
      _ ≤ u.X ^ 10000 * 0.69 := by
          have hX500 : (2 : ℝ) ≤ u.X ^ 500 := by
            have hX2 : (2 : ℝ) ≤ u.X := by
              change (2 : ℝ) ≤ u.r; rw [u.r_eq]
              exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) u.t_pos
            calc (2 : ℝ) ≤ u.X := hX2
              _ = u.X ^ 1 := (pow_one _).symm
              _ ≤ u.X ^ 500 := pow_le_pow_right₀ hX1 (by decide)
          calc u.X ^ 9500 = u.X ^ 9500 * 1 := (mul_one _).symm
            _ ≤ u.X ^ 9500 * (0.69 * u.X ^ 500) := by
                refine mul_le_mul_of_nonneg_left ?_ (pow_pos u.X_pos _).le
                nlinarith only [hX500]
            _ = u.X ^ 10000 * 0.69 := by rw [← mul_assoc, mul_comm (u.X ^ 9500) 0.69, mul_assoc, ← pow_add]; ring
      _ ≤ u.X ^ 10000 * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 (pow_pos u.X_pos _).le
  · rw [u.d_real]; unfold Param.P
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hX1 : (1 : ℝ) ≤ u.X := by
      change (1 : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast Nat.one_le_two_pow
    calc u.X ^ 10000 * Real.log 2 ≤ u.X ^ 10000 * 1 := mul_le_mul_of_nonneg_left hlog2 (pow_pos u.X_pos _).le
      _ = u.X ^ 10000 := mul_one _
      _ ≤ u.X ^ 10500 := pow_le_pow_right₀ hX1 (by decide)
      _ = ((u.X ^ 10) ^ 10) ^ 105 := by rw [← pow_mul, ← pow_mul]

lemma r_lt_W : u.r < u.W := by
  rw [u.r_eq, u.W_dyadic]
  exact Nat.pow_lt_pow_right (by decide) (by have := u.t_pos; omega)

lemma step_lt (i : Vertex u) (b : Fin u.r) (k : Fin u.d) : (b:ℕ) * (i k:ℕ) < u.r :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (show (i k:ℕ) ≤ 1 by omega))
    (by rw [mul_one]; exact b.isLt)

def step (i : Vertex u) (b : Fin u.r) : u.Box :=
  fun k => ⟨_, (step_lt i b k).trans r_lt_W⟩

lemma tag_sub (q : Key u) (i : Vertex u) (e : Dir u) (x : u.Box) (z : u.Γ)
    (b : Fin u.r) (hx : ∀ k, u.r ≤ (x k:ℕ)) :
    tag q e (x - step i b) z b = tag q (e - dir i) x z b := by
  rw [tag, tag]
  refine congrArg (· + z) (Finset.sum_congr rfl fun k _ => ?_)
  refine congrArg (fun c : ℤ => c • q k) ?_
  have h : step i b k ≤ x k := (step_lt i b k).le.trans (hx k)
  rw [Pi.sub_apply, Fin.sub_val_of_le h, Nat.cast_sub h, Pi.sub_apply]
  simp only [step, dir, Nat.cast_mul]
  ring

def rotate (i : Vertex u) : Equiv.Perm ((u.Box × u.Γ) × Fin u.r) where
  toFun w := ((w.1.1 - step i w.2, w.1.2), w.2)
  invFun w := ((w.1.1 + step i w.2, w.1.2), w.2)
  left_inv := by intro w; simp
  right_inv := by intro w; simp

variable (p : Packet u)

set_option maxRecDepth 20000 in
lemma boundary :
    prob (fun w => ∃ k, ((p.m w).1 k:ℕ) < u.r) ≤ 1/u.P^59000 := by
  refine (prob_exists_le (fun k w => ((p.m w).1 k:ℕ) < u.r)).trans ?_
  have e (k : Fin u.d) : prob (fun w => ((p.m w).1 k:ℕ) < u.r) = (u.r:ℝ)/u.W := by
    let b : Fin u.W := ⟨u.r, r_lt_W⟩
    have he : Finset.univ.filter (· < b) = Finset.Iio b := by ext; simp
    refine ((p.m.balanced.fst.apply k).prob_eq_frac (· < b)).trans ?_
    rw [frac_card, he, Fin.card_Iio, Fintype.card_fin]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (u.r : ℝ) = u.X from rfl, u.d_real, u.W_real]
  rw [mul_div_assoc', ← pow_succ, div_le_div_iff₀ (pow_pos u.X_pos _) (pow_pos u.P_pos _), one_mul]
  dsimp [Param.P]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  have hX1 : (1 : ℝ) ≤ u.X := by
    change (1 : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast Nat.one_le_two_pow
  exact pow_le_pow_right₀ hX1 (by omega)

/-- Simultaneous gate to translate all tag directions by minus one vertex.
Orientation chosen for the left action: on readings precompose by inverse. -/
lemma gate (i : Vertex u) : ∃ g : Gate,
    (∀ w, p.b (g⁻¹ w) = p.b w) ∧
    ∀ (q : Key u) (e : Dir u),
      prob (fun w => p.tag q e (g⁻¹ w) ≠ p.tag q (e - dir i) w) ≤ 1/u.P^59000 := by
  obtain ⟨g, hg⟩ := p.full.balanced.exists_gate (p.full.balanced.equiv (rotate i))
  have hm (w) : p.m (g w) = ((p.m w).1 - step i (p.b w), (p.m w).2) :=
    congrArg Prod.fst (hg w)
  have hb (w) : p.b (g w) = p.b w := congrArg Prod.snd (hg w)
  refine ⟨g⁻¹, ?_⟩
  rw [inv_inv]
  refine ⟨hb, fun q e => (prob_mono ?_).trans (boundary p)⟩
  intro w h
  by_contra! hx
  rw [Packet.tag, hm, hb, Packet.tag] at h
  exact h (tag_sub _ _ _ _ _ _ hx)

end OAI.NumberTheory.ShaFiniteness.Edge
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Edge.Shift ===

-- === BEGIN OAI.NumberTheory.ShaAV.SF.Edge.Cluster ===
/- Modified from ShaFiniteness.Edge.Cluster; see also credits in ShaFiniteness. -/

/-!
# Clusters for thermal packing

The main price moment bound for block sums will survive rounding. For this,
a cluster keeps both the sum of rounded rays and cellwise data for a companion
block of the original, unrounded rays -- preserving the product identity.
The two sums are related by a low-temperature, low-budget moment bound.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory Ops Filter Topology

namespace StarsV
variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Param} {Γ : Type} {ι : Type}

/-- Cluster of rounded and unrounded block sums, with moment bounds. -/
structure Cluster (D : StarsV T p Γ ι) (B : ℝ) (A : Set ℕ) (X : Option ι → s.X) where
  x : V → Option Γ → s.X
  nn : 0 ≤ B
  ch (v c) : s.meter.Ch A (x v c)
  diff (v c) : Bnd (x v none) (x v (some c)) (θ p) (B/(2*θ p))
  cap (l) : Capped (X l)
  supp (l) : T.block.On A (X l)
  upper (l) : Bnd (starV T D.code x l) (X l) (δ p) (δ p * B)
  lower (l) : Bnd (X l) (starV T D.code x l) (δ p) (δ p * B)

variable {D : StarsV T p Γ ι} {B B' : ℝ} {A A' : Set ℕ} {X X' : Option ι → s.X}

lemma empty (D : StarsV T p Γ ι) (A) : Nonempty (D.Cluster 0 A (fun _ => 0)) := by
  have e (l) : starV T D.code (fun _ _ => 0) l = 0 := T.law.zero
  exact ⟨{
    x := fun _ _ => 0
    nn := le_rfl
    ch _ _ := s.meter.ch_zero _
    diff _ _ := by rw [zero_div]; exact Bnd.self s.normalized (θ_pos p) _
    cap _ := capped_zero
    supp _ := T.block.on_zero _
    upper _ := by rw [e, mul_zero]; exact Bnd.self s.normalized (δ_pos p) _
    lower _ := by rw [e, mul_zero]; exact Bnd.self s.normalized (δ_pos p) _
  }⟩

lemma Cluster.cell_on (C : D.Cluster B A X) (v c) : T.block.On A (C.x v c) :=
  T.ch_on (C.ch v c)

lemma Cluster.star_on (C : D.Cluster B A X) (l) : T.block.On A (starV T D.code C.x l) :=
  T.phi_on (fun v => C.ch v _)

lemma Cluster.add (C : D.Cluster B A X) (C' : D.Cluster B' A' X') (hd : Disjoint A A')
    {E} (hA : A ⊆ E) (hA' : A' ⊆ E) :
    Nonempty (D.Cluster (B+B') E (fun l => cadd (X l) (X' l))) := by
  have e (l) : starV T D.code (fun v c => cadd (C.x v c) (C'.x v c)) l =
      cadd (starV T D.code C.x l) (starV T D.code C'.x l) :=
    T.phi_add hd (fun v => C.ch v _) (fun v => C'.ch v _)
  exact ⟨{
    x v c := cadd (C.x v c) (C'.x v c)
    nn := add_nonneg C.nn C'.nn
    ch v c := ((C.ch v c).cadd (C'.ch v c) hd).mono (Set.union_subset hA hA')
    diff v c := by
      rw [add_div]
      exact (C.diff v c).add (C'.diff v c) hd (C.cell_on v _) (C.cell_on v _)
        (C'.cell_on v _) (C'.cell_on v _)
    cap l := (C.cap l).cadd (C'.cap l)
    supp l := ((C.supp l).mono hA).cadd ((C'.supp l).mono hA')
    upper l := by
      rw [e, mul_add]
      exact (C.upper l).add (C'.upper l) hd (C.star_on l) (C.supp l) (C'.star_on l) (C'.supp l)
    lower l := by
      rw [e, mul_add]
      exact (C.lower l).add (C'.lower l) hd (C.supp l) (C.star_on l) (C'.supp l) (C'.star_on l)
  }⟩

lemma scaled (D : StarsV T p Γ ι) (v c) {a : ℝ} (ha : 0 ≤ a) :
    Bnd (dil a (D.x v none)) (dil a (D.x v (some c))) (θ p) (a^2/(2*θ p)) := by
  refine ⟨θ_pos p, moment_dil ha ?_⟩
  rw [D.diff, show a^2/(2*θ p)/θ p = ((1:NNReal):ℝ) * ((θ p)⁻¹ * a)^2/2 by
    rw [NNReal.coe_one]; ring]
  exact Moment.gaussian ..

/-- Single-register clusters for sufficiently small weights, simultaneously
for the finitely many legs and all fresh copies. -/
lemma fresh [Finite ι] (D : StarsV T p Γ ι) :
    ∃ η : ℝ, 0 < η ∧ ∀ (j : ℕ) {a}, 0 < a → a ≤ η →
      Nonempty (D.Cluster (a^2) (D.bits j)
        (fun l => dil a (s.meter.act (D.copy j) (D.probe l)))) := by
  obtain ⟨η, hη, hk⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (eventually_all.mpr (fun l => (D.regular l).cost_mesh))
  refine ⟨η, hη, fun j a ha ha' => ?_⟩
  have k := hk (x := a) (by simpa [Real.dist_eq, abs_of_pos ha])
  have e (l) : starV T D.code (fun v c => dil a (s.meter.act (D.copy j) (D.x v c))) l =
      s.meter.act (D.copy j) (dil a (D.ray l)) := by
    rw [starV, T.dilate, T.law.act, ← gateAct_dil]
    rfl
  exact ⟨{
    x v c := dil a (s.meter.act (D.copy j) (D.x v c))
    nn := sq_nonneg _
    ch v c := (D.ch j v c).dil _
    diff v c := by
      rw [←gateAct_dil, ←gateAct_dil]
      exact (D.scaled v c ha.le).act _
    cap l := (D.probe_act_cap j l).dil _
    supp l := (D.probe_on j l).dil _
    upper l := by rw [e, ← gateAct_dil]; exact (k l ha.le).1.act _
    lower l := by rw [e, ← gateAct_dil]; exact (k l ha.le).2.act _
  }⟩

end StarsV
end OAI.NumberTheory.ShaFiniteness.Edge
end
end

-- === END OAI.NumberTheory.ShaAV.SF.Edge.Cluster ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Bin.Budget ===
/-!
## The multiscale budget
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped BigOperators

/-- We telescope along this many dyadic scales to reach below 1/N. -/
def steps (p : Param) : ℕ := ⌈p.P ^ 110⌉₊

abbrev Scales (p : Param) := Fin (steps p + 1)

def scale (n : ℕ) : ℝ := (1/2)^n

lemma scale_pos (n : ℕ) : 0 < scale n := pow_pos (by norm_num) _

lemma scale_anti : Antitone scale :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma scale_zero : scale 0 = 1 := pow_zero _

lemma scale_succ (n : ℕ) : 2 * scale (n+1) = scale n := by
  rw [scale, pow_succ, scale]; ring

lemma scale_le (n : ℕ) : scale n ≤ 1 := (scale_anti n.zero_le).trans_eq scale_zero

namespace Lab
universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  (X Y P : Lab p ι L)

/-- The budget inequality: average normalized thermal increment
and auxiliary guessing budget. -/
def Pays (t : ℝ) (I : Seg L) : Prop :=
  (𝔼 n : Scales p,
    ((X.kick (t * scale n) P).game.value I - X.game.value I) / (t * scale n)^2)
    + Y.game.value I / N ι ^ θ p <
  (1/2 + 3*δ p) * X.game.value I

variable {X Y P} {t : ℝ} {I : Seg L}

lemma Pays.move (h : X.Pays Y P t I) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    (X.move r c).Pays (Y.move r c) P t I := by
  unfold Pays at *
  have hv (Z : Lab p ι L) := (Z.rebase r hc).value I
  simp_rw [move_kick, hv, ← mul_sub, mul_div_assoc, ← Finset.mul_expect, ← mul_add]
  exact (mul_lt_mul_of_pos_left h hc).trans_eq (mul_left_comm ..)

variable [Nonempty ι]

lemma Pays.pos (h : X.Pays Y P t I) : 0 < X.game.value I := by
  by_contra! hn
  unfold Pays at h
  simp only [le_antisymm hn (X.game.value_nn _), sub_zero, mul_zero] at h
  exact h.not_ge (add_nonneg
    (avg_nn fun _ => div_nonneg (Game.value_nn ..) (sq_nonneg _))
    (div_nonneg (Game.value_nn ..) (rpow_nonneg (N_pos _).le _)))

lemma Pays.split (h : X.Pays Y P t I) {z x} (ho : X.game.Opt I z x) :
    X.Pays Y P t (I.left ho.mem) ∨ X.Pays Y P t (I.right ho.mem) := by
  unfold Pays at *
  by_contra! hn
  have b := add_le_add hn.1 hn.2
  rw [← mul_add, ho.value_split, add_add_add_comm, ← Finset.expect_add_distrib, ← add_div] at b
  refine h.not_ge (b.trans (add_le_add (avg_le fun n => ?_) ?_))
  · rw [← add_div, sub_add_sub_comm, ho.value_split]
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      ((kick X _ P).game.budget.split _ ho.mem) _) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (Y.game.budget.split _ ho.mem) (rpow_nonneg (N_pos _).le _)

end Lab

lemma small_exp {p : Param} {s : ℝ} (hs : 0 < s) (hs' : s ≤ δ p) :
    exp ((1/2 + δ p) * s^2) ≤ 1 + (1/2 + 2*δ p) * s^2 := by
  have hδt : δ p = 1 / p.P ^ 1000 := by exact δ_eq p
  have hδ1 : δ p ≤ 1 / 4 := by
    rw [hδt]; refine one_div_le_one_div_of_le (by norm_num) ?_
    have h4 : (4 : ℝ) ≤ p.P := by linarith only [Edge.P_ge_ten p]
    calc (4 : ℝ) ≤ p.P := h4
      _ = p.P ^ 1 := (pow_one _).symm
      _ ≤ p.P ^ 1000 := pow_le_pow_right₀ (by linarith only [h4]) (by omega)
  exact (show ∀ d : ℝ, 0 < d → d ≤ 1 / 4 → s ≤ d → exp ((1/2 + d) * s^2) ≤ 1 + (1/2 + 2*d) * s^2 from fun d hd hd1 hsd => by
    have hs4 : s ≤ 1 / 4 := hsd.trans hd1
    have hs2 : s ^ 2 ≤ 1 / 16 := by nlinarith only [hs, hs4]
    have h : (1/2 + d) * s^2 < 1 := by nlinarith only [hd1, hd, hs2]
    refine (exp_bound_div_one_sub_of_interval (by positivity) h).trans ?_
    rw [div_le_iff₀ (sub_pos.mpr h)]
    have hds : s ^ 2 ≤ d := by nlinarith only [hs, hsd, hs4]
    have hprod : (1/2 + 2*d) * (1/2 + d) ≤ 1 := by nlinarith only [hd, hd1]
    have b : (1/2 + 2*d) * (1/2 + d) * s^2 ≤ d := by nlinarith only [hprod, hds, hd]
    linear_combination s ^ 2 * b) (δ p) (δ_pos p) hδ1 hs'

end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Bin.Budget ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Grid.Slot ===
/-!
## A common descending score grid for all probes
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Input
open MeasureTheory Set
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

variable (D)

lemma exists_grid :
    ∃ g : Levels, range g ⊆ Icc (-M p) (M p) ∧ ∀ l, g.Supports (D.probe l) := by
  obtain ⟨g,s⟩ := exists_common_levels (show ∀ l, Simple (D.probe l) from D.step)
  obtain ⟨b,hb⟩ := Levels.exists_range
    (((finite_range g).inter_of_left (Icc (-M p) (M p))).insert 0)
    (insert_nonempty ..)
  refine ⟨b, hb.symm ▸ insert_subset (by simp [(M_pos p).le]) inter_subset_right, fun l => ?_⟩
  obtain ⟨_,hs,hx,-⟩ := exists_maxFlat_pair (D.probe l) (D.probe l)
  obtain ⟨μ,m⟩ := hs.scores
  apply Levels.supports_of_ae
  have e := m.map_eval hx
  rw [ENNReal.ofReal_one, one_smul] at e
  have mea : Measurable (fun ω : F L → ℝ => ω (D.probe l)) := measurable_pi_apply _
  rw [← e, ae_map_iff (p := fun x => x ∈ range b) mea.aemeasurable
      (finite_range b).measurableSet, hb]
  filter_upwards [(s l).score_mem m hx, m.ae_cap hs hx (D.probe_bound l)]
    with ω h h' using Or.inr ⟨h,h'⟩

def grid := D.exists_grid.choose

lemma grid_supports (l) : D.grid.Supports (D.probe l) :=
  D.exists_grid.choose_spec.2 l

abbrev count := D.grid.n + 1
abbrev Slot := Fin D.count

def score (j : D.Slot) := D.grid j.rev

lemma bound (j) : D.score j ∈ Icc (-M p) (M p) :=
  D.exists_grid.choose_spec.1 (mem_range_self _)

lemma score_anti : StrictAnti D.score :=
  D.grid.strictMono.comp_strictAnti Fin.rev_strictAnti

def slot (t : ℝ) : D.Slot := (D.grid.index t).rev

lemma slot_measurable : Measurable D.slot := by
  refine Antitone.measurable fun x y h => Fin.rev_strictAnti.antitone ?_
  rw [Levels.le_index]
  exact (D.grid.le_index.mp le_rfl).trans (max_le_max_left _ h)

lemma score_slot {t} (ht : t ∈ range D.grid) : D.score (D.slot t) = t := by
  obtain ⟨i,rfl⟩ := ht
  rw [score, slot, Fin.rev_rev]
  apply le_antisymm
  · simpa [max_eq_right (D.grid.lo_le i)] using (D.grid.le_index (t := D.grid i)).mp le_rfl
  · exact D.grid.strictMono.monotone (D.grid.le_index.mpr (le_max_right ..))

lemma ae_score {l S μ} (m : ScoreLaw S μ) (h : D.probe l ∈ S) :
    ∀ᵐ ω ∂μ, ω (D.probe l) = D.score (D.slot (ω (D.probe l))) :=
  ((D.grid_supports l).score_mem m h).mono (fun _ hx => (D.score_slot hx).symm)

abbrev Edge := Fin (D.count + 1)

/-- Root cut chain. -/
def wall : D.Edge → L :=
  Fin.cases ⊥ (fun j => cut (D.probe none) (D.score j))

@[simp] lemma wall_zero : D.wall 0 = ⊥ := rfl

lemma wall_succ (j : D.Slot) :
    D.wall j.succ = cut (D.probe none) (D.score j) := Fin.cases_succ ..

@[simp] lemma wall_last : D.wall (Fin.last _) = ⊤ := by
  change D.wall (Fin.last _).succ = _
  rw [wall_succ, score, Fin.rev_last]
  exact (D.grid_supports _).lo le_rfl

lemma wall_mono : Monotone D.wall := by
  intro j
  induction j using Fin.cases with
  | zero => exact fun _ _ => bot_le
  | succ j =>
    intro k h
    induction k using Fin.cases with
    | zero => simp at h
    | succ k =>
      rw [wall_succ, wall_succ]
      exact antitone_cut _ (D.score_anti.antitone (Fin.succ_le_succ_iff.mp h))

lemma wall_mem (j) : D.wall j ∈ D.base := by
  induction j using Fin.cases with
  | zero => exact D.base.bot_mem
  | succ j => rw [wall_succ]; exact D.probe_lives _ _

end OAI.NumberTheory.ShaFiniteness.Thermal.Input
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Grid.Slot ===

-- === BEGIN OAI.NumberTheory.ShaAV.SF.Edge.Shift ===
/- Modified from ShaFiniteness.Edge.Shift; see also credits in ShaFiniteness. -/

/-!
# Box shifts

A simultaneous finite gate across all cells, with mismatch probability controlled
by a small boundary layer.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.EdgeV

open OAI.NumberTheory.HeckeWeil.AR

/-- Vertices of the direction cube. -/
abbrev Vertex (u : ParamV) := Fin u.d → Fin 2

variable {u : ParamV}

def dir (i : Vertex u) : Dir u := fun k => i k

lemma edge {i j : Vertex u} (h : i ≠ j) : IsEdgeV (dir i - dir j) := by
  refine ⟨fun k => ?_, sub_ne_zero.mpr (fun eq => h ?_)⟩
  · change |(i k:ℤ) - j k| ≤ 1
    rw [abs_le]
    omega
  · funext k
    apply Fin.ext
    exact_mod_cast show (i k:ℤ) = (j k:ℤ) from congrFun eq k

lemma log_card : Real.log (Fintype.card (Vertex u)) ∈ Set.Icc (u.P^95) (u.P^105) := by
  unfold Vertex
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  constructor
  · rw [u.d_real]
    have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hl2p : 0 < Real.log 2 := by linarith only [hl2]
    have hX2 : (2 : ℝ) ≤ u.big.X := by
      change (2 : ℝ) ≤ u.big.r; rw [u.big.r_eq]
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) u.big.t_pos
    have hlogX : Real.log 2 ≤ Real.log u.big.X := Real.log_le_log (by norm_num) hX2
    have hlogP : Real.log u.P = 100 * Real.log u.big.X := by
      change Real.log ((u.big.X ^ 10) ^ 10) = _; rw [Real.log_pow, Real.log_pow]; norm_num; ring
    rw [← Real.log_le_log_iff (pow_pos u.P_pos _) (mul_pos (pow_pos u.P_pos _) hl2p),
      Real.log_pow, Real.log_mul (pow_pos u.P_pos _).ne' hl2p.ne', Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    have hll : (-1 : ℝ) ≤ Real.log (Real.log 2) := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1/2) (by linarith only [hl2] : (1/2 : ℝ) ≤ Real.log 2)
      rw [one_div, Real.log_inv] at h; linarith only [h, Real.log_two_lt_d9]
    linarith only [hl2, hlogX, hlogP, hll]
  · rw [u.d_real]
    have hl2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hP2 : (2 : ℝ) ≤ u.P := Edge.P_ge_two u.big
    calc u.P ^ 100 * Real.log 2 ≤ u.P ^ 100 * 1 := mul_le_mul_of_nonneg_left hl2 (pow_pos u.P_pos _).le
      _ = u.P ^ 100 := mul_one _
      _ ≤ u.P ^ 105 := pow_le_pow_right₀ (by linarith only [hP2]) (by omega)

lemma r_lt_W : u.r < u.W := by
  rw [u.r_eq, ParamV.W, u.big.W_dyadic]
  exact Nat.pow_lt_pow_right (by decide) (by
    have ht := u.t_pos; have hbt : u.t ≤ u.big.t := Nat.le_mul_of_pos_right u.t (by omega)
    omega)

lemma step_lt (i : Vertex u) (b : Fin u.r) (k : Fin u.d) : (b:ℕ) * (i k:ℕ) < u.r :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (show (i k:ℕ) ≤ 1 by omega))
    (by rw [mul_one]; exact b.isLt)

def step (i : Vertex u) (b : Fin u.r) : u.Box :=
  fun k => ⟨_, (step_lt i b k).trans r_lt_W⟩

lemma tag_sub (q : Key u) (i : Vertex u) (e : Dir u) (x : u.Box) (z : u.Γ)
    (b : Fin u.r) (hx : ∀ k, u.r ≤ (x k:ℕ)) :
    tagV q e (x - step i b) z b = tagV q (e - dir i) x z b := by
  rw [tagV, tagV]
  refine congrArg (· + z) (Finset.sum_congr rfl fun k _ => ?_)
  refine congrArg (fun c : ℤ => c • q k) ?_
  have h : step i b k ≤ x k := (step_lt i b k).le.trans (hx k)
  rw [Pi.sub_apply, Fin.sub_val_of_le h, Nat.cast_sub h, Pi.sub_apply]
  simp only [step, dir, Nat.cast_mul]
  ring

def rotate (i : Vertex u) : Equiv.Perm ((u.Box × u.Γ) × Fin u.r) where
  toFun w := ((w.1.1 - step i w.2, w.1.2), w.2)
  invFun w := ((w.1.1 + step i w.2, w.1.2), w.2)
  left_inv := by intro w; simp
  right_inv := by intro w; simp

variable (p : PacketV u)

lemma boundary :
    prob (fun w => ∃ k, ((p.m w).1 k:ℕ) < u.r) ≤ 1/u.P^59000 := by
  refine (prob_exists_le (fun k w => ((p.m w).1 k:ℕ) < u.r)).trans ?_
  have e (k : Fin u.d) : prob (fun w => ((p.m w).1 k:ℕ) < u.r) = (u.r:ℝ)/u.W := by
    let b : Fin u.W := ⟨u.r, r_lt_W⟩
    have he : Finset.univ.filter (· < b) = Finset.Iio b := by ext; simp
    refine ((p.m.balanced.fst.apply k).prob_eq_frac (· < b)).trans ?_
    rw [frac_card, he, Fin.card_Iio, Fintype.card_fin]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (u.r : ℝ) = u.X from rfl, u.d_real, u.W_real]
  have hX1 : (1 : ℝ) ≤ u.X := by change (1 : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast Nat.one_le_two_pow
  have hXP : u.X ≤ u.P := by
    have h1 : u.X ≤ u.big.X := by rw [u.big_X]; exact le_self_pow₀ hX1 (by omega)
    have h2 : u.big.X ≤ u.big.P := by
      have hb1 : (1 : ℝ) ≤ u.big.X := hX1.trans h1
      change u.big.X ≤ (u.big.X ^ 10) ^ 10
      calc u.big.X ≤ u.big.X ^ 10 := le_self_pow₀ hb1 (by omega)
        _ ≤ (u.big.X ^ 10) ^ 10 := le_self_pow₀ (one_le_pow₀ hb1) (by omega)
    exact h1.trans h2
  have hP1 : (1 : ℝ) ≤ u.P := hX1.trans hXP
  have aux (x P : ℝ) (hPpos : 0 < P) (hP1' : 1 ≤ P) (hx : x ≤ P) (a b c : ℕ)
      (h1 : a + 1 ≤ b) (h2 : a + 1 + c ≤ b) :
      P ^ a * (x / P ^ b) ≤ 1 / P ^ c := by
    have hs1 : P ^ a * (x / P ^ b) ≤ P ^ a * (P / P ^ b) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx (pow_pos hPpos b).le) (pow_pos hPpos a).le
    have hs2 : P ^ a * (P / P ^ b) = 1 / P ^ (b - (a + 1)) := by
      have hb : b = (a + 1) + (b - (a + 1)) := by omega
      have hne : P ≠ 0 := hPpos.ne'
      conv_lhs => rw [hb]
      rw [pow_add, pow_succ]
      field_simp [hne]
    have hs3 : 1 / P ^ (b - (a + 1)) ≤ 1 / P ^ c :=
      one_div_le_one_div_of_le (pow_pos hPpos c) (pow_le_pow_right₀ hP1' (by omega))
    exact hs1.trans (hs2 ▸ hs3)
  exact aux u.X u.P u.P_pos hP1 hXP 100 60001 59000 (by omega) (by omega)

/-- Simultaneous gate to translate all tag directions by minus one vertex.
Orientation chosen for the left action: on readings precompose by inverse. -/
lemma gate (i : Vertex u) : ∃ g : Gate,
    (∀ w, p.b (g⁻¹ w) = p.b w) ∧
    ∀ (q : Key u) (e : Dir u),
      prob (fun w => p.tag q e (g⁻¹ w) ≠ p.tag q (e - dir i) w) ≤ 1/u.P^59000 := by
  obtain ⟨g, hg⟩ := p.full.balanced.exists_gate (p.full.balanced.equiv (rotate i))
  have hm (w) : p.m (g w) = ((p.m w).1 - step i (p.b w), (p.m w).2) :=
    congrArg Prod.fst (hg w)
  have hb (w) : p.b (g w) = p.b w := congrArg Prod.snd (hg w)
  refine ⟨g⁻¹, ?_⟩
  rw [inv_inv]
  refine ⟨hb, fun q e => (prob_mono ?_).trans (boundary p)⟩
  intro w h
  by_contra! hx
  rw [PacketV.tag, hm, hb, PacketV.tag] at h
  exact h (tag_sub _ _ _ _ _ _ hx)

end OAI.NumberTheory.ShaFiniteness.EdgeV
end
end

-- === END OAI.NumberTheory.ShaAV.SF.Edge.Shift ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Edge.Price ===
/-!
# Priced rays and approximate gate covariance
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR Ops Real

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} (T : TensorModel s) {u : Param} (p : Packet u) (q : V → Key u)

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

lemma phi_gate (g : Gate) {x y : V → s.X} {a : ℝ}
    (h : ∀ v, dist (s.meter.act g (x v)) (y v) ≤ a) :
    dist (s.meter.act g (T.phi x)) (T.phi y) ≤ a := by
  rw [← T.law.act]
  refine (T.law.lip ..).trans ((Finset.sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (h v) (s.w_pos v).le)).trans_eq ?_)
  rw [← Finset.sum_mul, s.w_sum, one_mul]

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
      (p.balanced_tag ..) (hg (q v) e)) u.ratio_pos.le).trans ?_
    rw [s.normalized, ← Param.g]
    have hsq : √√(1 / u.P ^ 59000 : ℝ) = 1 / u.P ^ 14750 := by
      have h1 : √(1 / u.P ^ 59000 : ℝ) = 1 / u.P ^ 29500 := by
        rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, one_pow, ← pow_mul]
      rw [h1, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, one_pow, ← pow_mul]
    rw [Real.sqrt_one, mul_one, hsq]
    have hr1 : u.ratio ≤ 1 := by
      unfold Param.ratio
      have hh1 : 1 ≤ u.h := by
        have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hr : u.X = ((2 ^ u.t : ℕ) : ℝ) := by change (u.r : ℝ) = _; rw [u.r_eq]
        have htbig : (10 : ℝ) ≤ u.t := by linarith [Real.add_one_le_exp (1e100 : ℝ), u.t_big]
        change 1 ≤ Real.log u.X; rw [hr, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; nlinarith
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hh1)
    have hgP : u.g ≤ u.P := by
      rw [u.g_eq]; unfold Param.B
      have hh : u.h ≤ u.X := by change Real.log u.X ≤ u.X; linarith only [Real.log_le_sub_one_of_pos u.X_pos]
      have htX : (u.t : ℝ) ≤ u.X := by change (u.t : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast (Nat.lt_two_pow_self (n := u.t)).le
      have hX1 : (1 : ℝ) ≤ u.X := by
        have : (1 : ℝ) ≤ u.t := by exact_mod_cast u.t_pos
        linarith only [this, htX]
      have hXt : (1e20 : ℝ) ≤ u.X := by linarith only [Real.add_one_le_exp (1e100 : ℝ), u.t_big, htX]
      have hXP : u.X ^ 2 ≤ u.P := by dsimp [Param.P]; rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by decide)
      have h40 : (40000000000 : ℝ) ≤ u.X := by linarith only [hXt]
      calc (200 : ℝ) * 200000000 * u.h ≤ 40000000000 * u.X := by linarith only [hh]
        _ ≤ u.X * u.X := mul_le_mul_of_nonneg_right h40 u.X_pos.le
        _ = u.X ^ 2 := (sq u.X).symm
        _ ≤ u.P := hXP
    have h100 : (100 : ℝ) ≤ u.P := P_ge_100 u
    have hr0 : 0 ≤ u.ratio := u.ratio_pos.le
    have hg0 : 0 ≤ u.g := u.g_pos.le
    have hPpos : 0 < u.P := u.P_pos
    have hP2 : (2 : ℝ) ≤ u.P := P_ge_two u
    generalize u.P = P at h100 hgP hPpos hP2 ⊢
    have hinv0 : 0 ≤ (1 : ℝ) / P ^ 14750 := by positivity
    calc u.ratio * (100 * u.g * (1 / P ^ 14750))
        ≤ 1 * (P * P * (1 / P ^ 14750)) := by
          refine mul_le_mul hr1 ?_ (by positivity) zero_le_one
          refine mul_le_mul_of_nonneg_right (mul_le_mul h100 hgP hg0 (by linarith only [h100])) hinv0
      _ = P ^ 2 / P ^ 14750 := by ring
      _ = 1 / P ^ 14748 := by
          rw [show (14750 : ℕ) = 2 + 14748 by omega, pow_add, div_mul_eq_div_div, div_self (pow_pos hPpos 2).ne']
      _ ≤ 1 / P ^ 10000 := one_div_le_one_div_of_le (pow_pos hPpos _) (pow_le_pow_right₀ (by linarith only [hP2]) (by omega))
  refine ⟨g, phi_gate T g (fun v => ?_), fun e => phi_gate T g (fun v => pointwise v e)⟩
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
    exact c_div_P_pow u (P_ge_two u) (by decide)
  linarith

lemma digit (e) : T.digit q p e = u.h * (
    pair (E T p q e) (s.meter.f u p.full) - pair (E T p q e) (s.meter.f u p.m)) := by
  unfold E point Meter.f
  rw [T.dilate]
  have eq (x y : s.X) : u.h * pair (dil u.ratio x) (dil u.ratio y) = pair x y := by
    rw [pair_dil_left u.ratio_pos.le, pair_dil_right u.ratio_pos.le,
      ← mul_assoc u.ratio, ← sq, u.ratio_sq, mul_inv_cancel_left₀ u.h_pos.ne']
  rw [mul_sub, eq, eq]
  rfl

lemma full : s.meter.f u p.full = cadd (s.meter.f u p.m) (s.meter.f u p.b) :=
  s.meter.f_prod _ p.full.balanced

lemma base_pair :
    pair (E T p q 0) (s.meter.f u p.full) = pair (E T p q 0) (s.meter.f u p.m) := by
  have on : T.block.On p.m.bits (E T p q 0) :=
    T.phi_on (fun _ => base_ch ..)
  have h := T.block.pair_rect (Finset.disjoint_coe.mpr p.disj)
    on (T.block.on_zero _) (T.ch_on (s.meter.ch_f u p.m.balanced p.m.dep))
    (T.ch_on (s.meter.ch_f u p.b.balanced p.b.dep))
  rw [full]
  simpa using h

lemma digit_le (e) : |T.digit q p e| ≤ u.h * dist (E T p q e) (E T p q 0) := by
  have h := four_point (E T p q e) (E T p q 0) (s.meter.f u p.full) (s.meter.f u p.m)
  have k := four_point (E T p q 0) (E T p q e) (s.meter.f u p.full) (s.meter.f u p.m)
  have d : dist (s.meter.f u p.full) (s.meter.f u p.m) = 1 := by
    rw [full, dist_cadd_left]
    exact bit_size s.meter p s.normalized
  rw [dist_comm] at k
  rw [d, base_pair] at h k
  rw [digit, abs_mul, abs_of_pos u.h_pos]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) u.h_pos.le

set_option maxRecDepth 20000 in
lemma digit_small (i j : Vertex u)
    (h : dist (E T p q (dir i)) (E T p q (dir j)) ≤ 2/u.P^6) :
    |T.digit q p (dir i - dir j)| ≤ 1/u.P^4 := by
  obtain ⟨g, -, hg⟩ := translate T p q j
  have tri := dist_triangle4 (E T p q (dir i - dir j)) (s.meter.act g (E T p q (dir i)))
    (s.meter.act g (E T p q (dir j))) (E T p q 0)
  rw [dist_gateAct] at tri
  have hj := hg (dir j)
  rw [sub_self] at hj
  have b := tri.trans (add_le_add (add_le_add ((dist_comm ..).trans_le (hg (dir i))) h) hj)
  refine (digit_le ..).trans ((mul_le_mul_of_nonneg_left b u.h_pos.le).trans ?_)
  have h1 : 1 / u.P ^ 10000 ≤ 1 / u.P ^ 6 := one_div_le_one_div_of_le (pow_pos u.P_pos _) (pow_le_pow_right₀ (by linarith [P_ge_two u]) (by decide))
  have h4 : (4 : ℝ) ≤ u.P := by linarith only [P_ge_ten u]
  have hh := h_le_P u
  calc u.h * (1 / u.P ^ 10000 + 2 / u.P ^ 6 + 1 / u.P ^ 10000)
      ≤ u.P * (1 / u.P ^ 6 + 2 / u.P ^ 6 + 1 / u.P ^ 6) := by gcongr
    _ = 4 * u.P / u.P ^ 6 := by ring
    _ = 4 / u.P ^ 5 := by field_simp [u.P_pos.ne']
    _ ≤ 1 / u.P ^ 4 := c_div_P_pow u h4 (by decide)

end OAI.NumberTheory.ShaFiniteness.Edge
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Edge.Price ===

-- === BEGIN OAI.NumberTheory.ShaAV.SF.Edge.Packing ===
/- Modified from ShaFiniteness.Edge.Packing; see also credits in ShaFiniteness. -/

/-!
# Thermal packing applied to stars
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Real Ops

namespace StarsV

private lemma allowance {p : Param} {g N B : ℝ} (hg : g ≤ p.P) (hN : N ≤ p.P ^ 105)
    (hB : 0 ≤ B) (hB' : B ≤ p.P ^ 2000) :
    δ p*B + (B/(2*θ p) + θ p*g) + (δ p*B + δ p*N) ≤ B/2 + p.P^2 := by
  have hd := δ_pos p
  have ht := θ_pos p
  have ht' : θ p ≤ 1 := by unfold θ; linarith
  have h : B/(2*θ p) ≤ B/2 + 2*δ p*B := by
    rw [div_le_iff₀ (by positivity)]
    have k := mul_nonneg (sub_nonneg.mpr (θ_half p)) (mul_nonneg hd.le hB)
    unfold θ at *
    linarith
  have i : θ p * g ≤ p.P := (mul_le_mul_of_nonneg_left hg ht.le).trans
    (mul_le_of_le_one_left p.P_pos.le ht')
  have m := mul_le_mul_of_nonneg_left hN hd.le
  have b := mul_le_mul_of_nonneg_left hB' hd.le
  have : 4 * (δ p * p.P^2000) + δ p * p.P ^ 105 + p.P ≤ p.P^2 := by
    have hδ := Edge.δ_eq p
    have h2 : (2 : ℝ) ≤ p.P := Edge.P_ge_two p
    have h6 : (6 : ℝ) ≤ p.P := by linarith only [Edge.P_ge_ten p]
    rw [hδ]
    have t1 : (1 : ℝ) / p.P ^ 3000 * p.P ^ 2000 ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (pow_pos p.P_pos _)]; exact pow_le_pow_right₀ (by linarith) (by decide)
    have t2 : (1 : ℝ) / p.P ^ 3000 * p.P ^ 105 ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (pow_pos p.P_pos _)]; exact pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith
  linarith

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Param} {Γ : Type} {ι : Type}

variable [Fintype Γ] [Nonempty Γ] [Fintype ι] [Nonempty ι]

lemma Cluster.witness {D : StarsV T p Γ ι} {B A X} (C : D.Cluster B A X)
    (hg : log (Nat.card Γ) ≤ p.P)
    (hN : log (Nat.card ι) ≤ p.P ^ 105) (hB : B ≤ p.P ^ 2000) :
    ∃ J, (∀ i, X (some i) ≤ J) ∧ Capped J ∧
      (∫ t, exp t ∂displ (X none) J) ≤ exp (B/2 + p.P ^ 2) := by
  let J := Finset.univ.sup' Finset.univ_nonempty (fun i => X (some i))
  refine ⟨J, (fun i => Finset.le_sup' (fun j => X (some j)) (Finset.mem_univ i)),
    Finset.sup'_induction _ _ (fun _ ha _ hb => ha.sup hb) (fun i _ => C.cap (some i)), ?_⟩
  let y (v) := Finset.univ.sup' Finset.univ_nonempty (fun c => C.x v (some c))
  let g := log (Nat.card Γ)
  have h : Bnd (starV T D.code C.x none) (T.phi y) (θ p) (B/(2*θ p) + θ p*g) :=
    Bnd.phi T (θ_pos p) (fun v => Bnd.union (C.diff v))
  have k : Bnd (T.phi y) J (δ p) (δ p*B + δ p*log (Nat.card ι)) :=
    Bnd.union (fun i => (C.upper (some i)).mono_left (T.law.mono fun v =>
      Finset.le_sup' (fun c => C.x v (some c)) (Finset.mem_univ (D.code v i))))
  have m := (((C.lower none).trans h).trans k).weaken (allowance hg hN C.nn hB)
  rw [show δ p + θ p + δ p = 1 by unfold θ; ring] at m
  simpa using m.moment.bound

/-- In a large priced star over cellwise stars indexed by a small alphabet,
find two very close endpoints. -/
theorem collision [Thermal.Packing.{1}] (D : StarsV T p Γ ι)
    (hg : log (Nat.card Γ) ≤ p.P)
    (hN : log (Fintype.card ι) ∈ Set.Icc (p.P ^ 95) (p.P ^ 105)) :
    ∃ i j : ι, i ≠ j ∧ dist (D.ray (some i)) (D.ray (some j)) ≤ 2 / p.P ^ 6 := by
  obtain ⟨η, hη, fresh⟩ := D.fresh
  let A (I : Set ℕ) := ⋃ j ∈ I, D.bits j
  have mono : Monotone A := fun _ _ h => Set.biUnion_subset_biUnion_left h
  have sub {I} {j} (hj : j ∈ I) : D.bits j ⊆ A I := Set.subset_biUnion_of_mem hj
  have disj {I J} (h : Disjoint I J) : Disjoint (A I) (A J) := by
    simp only [A, Set.disjoint_iUnion_left]
    simp only [Set.disjoint_iUnion_right]
    exact fun _ hi _ hj => D.disj (h.ne_of_mem hi hj)
  let S : BlockSystem s.L := {
    total_eq := s.total_one
    lattice I := T.block.lattice (A I)
    mono := T.block.mono.comp mono
    indep h := T.block.indep (disj h)
  }
  let inp : Thermal.Input p ι s.L := {
    S := S
    probe := D.probe
    centered l := mesh_len p s.normalized _
    bounded := D.cap
    step l := mesh_simple p _
    radius := D.probe_radius
    copy j := s.meter.action (D.copy j)
    copy_on j l := (D.probe_on j l).mono (sub (Set.mem_singleton j))
    adm B k X := B ≤ p.P ^ 2000 ∧ Nonempty (D.Cluster B (A (Set.Iio k)) X)
    eta := η
    eta_pos := hη
    empty := ⟨pow_nonneg p.P_pos.le _, D.empty _⟩
    extend {B k X j a} h hj ha ha' h' := by
      obtain ⟨C⟩ := h.2
      obtain ⟨C'⟩ := fresh j ha ha'
      have dis : Disjoint (Set.Iio k) ({j} : Set ℕ) := by simpa
      exact ⟨h', C.add C' ((disj dis).mono_right (sub (Set.mem_singleton j)))
        (mono (Set.Iio_subset_Iio (by omega))) (sub (Nat.lt_succ_self j))⟩
    data h := by
      obtain ⟨C⟩ := h.2
      exact ⟨C.nn, C.supp, C.cap, C.witness hg (by simpa using hN.2) h.1⟩
  }
  obtain ⟨i,j,hij,h⟩ := Thermal.Packing.collision inp hN
  change dist (D.probe _) (D.probe _) ≤ _ at h
  refine ⟨i,j,hij, (dist_triangle4 _ (D.probe (some i)) (D.probe (some j)) _).trans
    ((add_le_add (add_le_add (D.dist_probe _) h)
      ((dist_comm ..).trans_le (D.dist_probe _))).trans ?_)⟩
  suffices δ p + δ p ≤ 1 / p.P ^ 6 by linear_combination this
  rw [Edge.δ_eq, show (1 : ℝ) / p.P ^ 3000 + 1 / p.P ^ 3000 = 2 / p.P ^ 3000 by ring]
  exact Edge.c_div_P_pow p (Edge.P_ge_two p) (by decide)

end StarsV
end OAI.NumberTheory.ShaFiniteness.Edge
end
end

-- === END OAI.NumberTheory.ShaAV.SF.Edge.Packing ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Bin.Select ===
/-!
## Selecting near extremality in variance

Call a block high if its game value is at least exp((1/2+δ)B). Take
a high block near the supremal B; the moment bound leaves room in B.
It follows that the game value on any of the probe extensions cannot
grow faster than the target exponential.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Input
open OAI.NumberTheory.HeckeWeil.AR Real

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  (D : Input p ι L)

private def high : Set ℝ :=
  {B | ∃ k, ∃ X : Lab p ι L, D.adm B k X.x ∧
        exp ((1/2 + δ p) * B) ≤ X.game.value ⊤}

variable [Nonempty ι] {B : ℝ} {k : ℕ} {X : Lab p ι L}

private lemma high_nonempty : (high D).Nonempty :=
  ⟨0, 0, 0, D.empty, by rw [Lab.zero_value, D.S.total_eq, mul_zero, exp_zero]⟩

private lemma cover (h : D.adm B k X.x) :
    ∃ Y, Lab.Covers Y X ∧ Y.game.value ⊤ ≤ exp (B/2 + p.P^2) := by
  obtain ⟨J,hJ,hc,hb⟩ := (D.data h).2.2.2
  obtain ⟨Y,hy,hv⟩ := X.exists_cover J hJ hc
  exact ⟨Y,hy,hv.trans hb⟩

set_option maxRecDepth 20000 in
private lemma high_bound (h : B ∈ high D) : B ≤ p.P ^ 2000 - 1 := by
  obtain ⟨k,X,ha,hv⟩ := h
  obtain ⟨Y,hy,hb⟩ := cover D ha
  have e := exp_le_exp.mp ((hv.trans (hy.value ⊤)).trans hb)
  have : δ p * B ≤ p.P ^ 2 := by linear_combination e
  have hp := p.P_pos
  have hδt : δ p = 1 / p.P ^ 1000 := by exact δ_eq p
  rw [hδt] at this
  have hB : B ≤ p.P ^ 1002 := by
    rw [one_div_mul_eq_div, div_le_iff₀ (pow_pos hp 1000)] at this
    linarith only [this, show p.P ^ 2 * p.P ^ 1000 = p.P ^ 1002 by rw [← pow_add]]
  have h1 : (2 : ℝ) ≤ p.P := Edge.P_ge_two p
  have hgap : p.P ^ 1002 ≤ p.P ^ 2000 - 1 := by
    have h2 : p.P ^ 1002 * 2 ≤ p.P ^ 2000 := by
      calc p.P ^ 1002 * 2 ≤ p.P ^ 1002 * p.P := by gcongr
        _ = p.P ^ 1003 := (pow_succ p.P 1002).symm
        _ ≤ p.P ^ 2000 := pow_le_pow_right₀ (by linarith only [h1]) (by decide)
    have h3 : (1 : ℝ) ≤ p.P ^ 1002 := one_le_pow₀ (by linarith only [h1])
    linarith only [h2, h3]
  linarith only [hB, hgap]

set_option maxRecDepth 20000 in
private lemma select_hm_aux {P Nv d θv : ℝ} (hP : 10000 ≤ P) (hNpos : 0 < Nv)
    (hN : P ^ 95 ≤ log Nv) (hd : 0 < d) (hdt : d = 1 / P ^ 1000)
    (hθ : 0 < θv) (hθt : θv = 1 / P ^ 80) : exp (P ^ 2) < d * Nv ^ θv := by
  have hPpos : 0 < P := by linarith only [hP]
  have h1 : (2 : ℝ) ≤ P := by linarith only [hP]
  have hterm : P ^ 15 ≤ θv * log Nv := by
    have heq : P ^ 15 = (1 / P ^ 80) * P ^ 95 := by
      rw [one_div_mul_eq_div, eq_div_iff (pow_pos hPpos 80).ne', ← pow_add]
    calc P ^ 15 = θv * P ^ 95 := by rw [heq, hθt]
      _ ≤ θv * log Nv := mul_le_mul_of_nonneg_left hN hθ.le
  have h15 : P ^ 2 + 1000 * P < P ^ 15 := by
    have h2 : P ^ 2 ≤ P ^ 14 := pow_le_pow_right₀ (by linarith only [h1]) (by omega)
    have h3 : P ≤ P ^ 14 := calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 14 := pow_le_pow_right₀ (by linarith only [h1]) (by omega)
    have h15eq : P ^ 15 = P * P ^ 14 := pow_succ' P 14
    nlinarith only [h2, h3, hP, h15eq, pow_pos hPpos 14]
  have hlp : Real.log P ≤ P := by linarith only [Real.log_le_sub_one_of_pos hPpos]
  rw [← Real.log_lt_log_iff (exp_pos _) (mul_pos hd (rpow_pos_of_pos hNpos _)),
    Real.log_exp, Real.log_mul hd.ne' (rpow_pos_of_pos hNpos _).ne',
    Real.log_rpow hNpos, hdt, one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat]
  linarith only [hterm, h15, hlp]

private lemma select_gx_aux {d B v : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B) (hv : exp ((1 / 2 + d) * B) ≤ v) :
    exp (B / 2) ≤ v :=
  (exp_le_exp.mpr (by linarith only [mul_nonneg hd hB])).trans hv

set_option maxHeartbeats 800000 in
lemma select (hN : p.P^95 ≤ log (N ι)) (t : ℝ) (ht : 0 < t) (ht' : t ≤ min D.eta (δ p)) :
    ∃ k, ∃ X Y : Lab p ι L, X.Supported (D.box k) ∧ Y.Covers X ∧
      ∀ j, k ≤ j → X.Pays Y (D.reg j) t ⊤ := by
  have hbdd : BddAbove (high D) := ⟨_, fun _ => high_bound D⟩
  obtain ⟨B,hB,near⟩ := exists_lt_of_lt_csSup (high_nonempty D)
    (sub_lt_self _ (pow_pos (mul_pos ht (scale_pos (steps p))) 2))
  have bound := high_bound D hB
  obtain ⟨k,X,ha,hv⟩ := hB
  obtain ⟨Y,hy,hb⟩ := cover D ha
  refine ⟨k,X,Y,(D.data ha).2.1,hy, fun j hj => ?_⟩
  have pw : Y.game.value ⊤ / N ι ^ θ p < δ p * X.game.value ⊤ := by
    have hm : exp (p.P^2) < δ p * N ι ^ θ p := by
      have h4' : (10 : ℝ) ^ 4 ≤ p.P := Edge.P_ge_pow_le p 4 (by omega)
      rw [show (10 : ℝ) ^ 4 = 10000 by norm_num] at h4'
      exact select_hm_aux h4' (N_pos ι) hN (δ_pos p) (by exact δ_eq p) (θ_pos p) (by exact θ_eq p)
    have gx : exp (B/2) ≤ X.game.value ⊤ :=
      select_gx_aux (δ_pos p).le (D.data ha).1 hv
    rw [div_lt_iff₀ (rpow_pos_of_pos (N_pos ι) _), mul_right_comm]
    rw [exp_add, mul_comm] at hb
    exact hb.trans_lt (mul_lt_mul hm gx (exp_pos _) ((exp_pos _).trans hm).le)
  unfold Lab.Pays
  rw [show (1/2 + 3*δ p) * X.game.value ⊤ =
      (1/2 + 2*δ p) * X.game.value ⊤ + δ p * X.game.value ⊤ by ring]
  refine add_lt_add_of_le_of_lt (avg_le_const fun n => ?_) pw
  let s := t * scale n
  have hs : 0 < s := mul_pos ht (scale_pos _)
  have hs' : s ≤ t := mul_le_of_le_one_right ht.le (scale_le _)
  have hsd := hs'.trans (le_min_iff.mp ht').2
  have hw : D.adm (B + s^2) (j+1) (X.kick s (D.reg j)).x := by
    refine D.extend ha hj hs (hs'.trans (le_min_iff.mp ht').1) ?_
    have : s^2 ≤ 1 := by
      have hδ1 : δ p ≤ 1 := by
        have hδt : δ p = 1 / p.P ^ 1000 := by exact δ_eq p
        rw [hδt]
        exact (one_div_le_one_div_of_le one_pos (one_le_pow₀ (by linarith only [Edge.P_ge_two p]))).trans_eq (by norm_num)
      have hs1 : s ≤ 1 := hsd.trans hδ1
      nlinarith only [hs, hs1]
    exact (add_le_add_right this B).trans (le_sub_iff_add_le.mp bound)
  have low : (X.kick s (D.reg j)).game.value ⊤ < exp ((1/2 + δ p) * (B + s^2)) := by
    by_contra! hh
    have e : B + s^2 ≤ sSup (high D) :=
      le_csSup hbdd ⟨_, X.kick s (D.reg j), hw, hh⟩
    refine (sub_lt_iff_lt_add.mp near).not_ge ((add_le_add_right ?_ B).trans e)
    exact pow_le_pow_left₀ (mul_pos ht (scale_pos _)).le
      (mul_le_mul_of_nonneg_left (scale_anti (Nat.lt_succ_iff.mp n.isLt)) ht.le) _
  rw [div_le_iff₀ (pow_pos hs _), sub_le_iff_le_add]
  refine low.le.trans ?_
  rw [mul_add, exp_add]
  refine (mul_le_mul hv (small_exp hs hsd) (exp_pos _).le (X.game.value_nn _)).trans ?_
  exact le_of_eq (by ring)

end OAI.NumberTheory.ShaFiniteness.Thermal.Input
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Bin.Select ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
