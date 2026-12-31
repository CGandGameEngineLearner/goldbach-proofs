import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part013
-- SPDX-License-Identifier: Apache-2.0

-- Shift
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Edge.Shift.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)
noncomputable section

namespace OAI.NumberTheory.RFS.EdgeVBc

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

abbrev Vertex (u : ParamV) := Fin u.d → Fin 2

variable {u : ParamV}

def dir (i : Vertex u) : Dir u := fun k => i k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma edge {i j : Vertex u} (h : i ≠ j) : IsEdgeV (dir i - dir j) := by
  refine ⟨fun k => ?_, sub_ne_zero.mpr (fun eq => h ?_)⟩
  · change |(i k:ℤ) - j k| ≤ 1
    rw [abs_le]
    omega
  · funext k
    apply Fin.ext
    exact_mod_cast show (i k:ℤ) = (j k:ℤ) from congrFun eq k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma log_card : Real.log (Fintype.card (Vertex u)) ∈ Set.Icc (u.P^95) (u.P^105) := by
  unfold Vertex
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact u.logarithm_twoBc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma r_lt_W : u.r < u.W := u.edge_r_lt_WBc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma step_lt (i : Vertex u) (b : Fin u.r) (k : Fin u.d) : (b:ℕ) * (i k:ℕ) < u.r :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (show (i k:ℕ) ≤ 1 by omega))
    (by rw [mul_one]; exact b.isLt)

def step (i : Vertex u) (b : Fin u.r) : u.BoxBc :=
  fun k => ⟨_, (step_lt i b k).trans r_lt_W⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma tag_sub (q : Key u) (i : Vertex u) (e : Dir u) (x : u.BoxBc) (z : u.ΓBc)
    (b : Fin u.r) (hx : ∀ k, u.r ≤ (x k:ℕ)) :
    tagV q e (x - step i b) z b = tagV q (e - dir i) x z b := by
  rw [tagV, tagV]
  refine congrArg (· + z) (Finset.sum_congr rfl fun k _ => ?_)
  refine congrArg (fun c : ℤ => c • q k) ?_
  have h : step i b k ≤ x k := (step_lt i b k).le.trans (hx k)
  rw [Pi.sub_apply, Fin.sub_val_of_le h, Nat.cast_sub h, Pi.sub_apply]
  simp only [step, dir, Nat.cast_mul]
  ring

def rotate (i : Vertex u) : Equiv.Perm ((u.BoxBc × u.ΓBc) × Fin u.r) where
  toFun w := ((w.1.1 - step i w.2, w.1.2), w.2)
  invFun w := ((w.1.1 + step i w.2, w.1.2), w.2)
  left_inv := by intro w; simp
  right_inv := by intro w; simp

variable (p : PacketVBc u)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma boundary :
    prob (fun w => ∃ k, ((p.m w).1 k:ℕ) < u.r) ≤ 1/u.P^59000 := by
  refine (prob_exists_le (fun k w => ((p.m w).1 k:ℕ) < u.r)).trans ?_
  have e (k : Fin u.d) : prob (fun w => ((p.m w).1 k:ℕ) < u.r) = (u.r:ℝ)/u.W := by
    let b : Fin u.W := ⟨u.r, r_lt_W⟩
    have he : Finset.univ.filter (· < b) = Finset.Iio b := by ext; simp
    refine ((p.m.balanced.fst.apply k).prob_eq_frac (· < b)).trans ?_
    rw [frac_card, he, Fin.card_Iio, Fintype.card_fin]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact u.boundary_boundBc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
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
  rw [PacketVBc.tag, hm, hb, PacketVBc.tag] at h
  exact h (tag_sub _ _ _ _ _ _ hx)

end OAI.NumberTheory.RFS.EdgeVBc
end
end

-- Price
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Edge.Price.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)
noncomputable section

namespace OAI.NumberTheory.RFS.EdgeVBc

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Real

variable  {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} (T : TensorModel s) {u : ParamV} (p : PacketVBc u) (q : V → Key u)

def R := T.phi (fun v => root s.meter p (q v))

def E (e) := T.phi (fun v => point s.meter p (q v) e)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma phi_bit : T.phi (fun _ => bit s.meter p) = bit s.meter p := by
  obtain ⟨c,_,hc⟩ := bit_ch s.meter p
  rw [←hc, T.law.diag]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma R_eq : R T p q = cadd (E T p q 0) (bit s.meter p) := by
  unfold R E
  simp_rw [fun v => split s.meter p (q v) 0]
  rw [T.phi_add (Finset.disjoint_coe.mpr p.disj) (fun _ => base_ch ..) (fun _ => bit_ch ..),
    phi_bit]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma base_dist : dist (R T p q) (E T p q 0) = 1 := by
  rw [R_eq, dist_cadd_left, bit_size _ _ s.normalized]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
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
      (p.balanced_tag ..) (hg (q v) e)) u.rbaseBc.ratio_pos.le).trans ?_
    rw [s.normalized, ← ParamV.gBc]
    have hp := u.P_posBc
    have hh := u.h_posBc
    have v : √√(1/u.P^59000) ≤ 1/u.P^12000 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
      rw [div_pow,div_pow,one_pow,one_pow,← pow_mul,← pow_mul]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ u.P0Bc (by decide))
    rw [Param.ratio,u.rbase_hBc,Real.sqrt_one,mul_one]
    have hv := u.g_posBc
    have r : (√u.h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr u.h1Bc)
    refine (mul_le_mul r (mul_le_mul (mul_le_mul_of_nonneg_left u.gpBc (by norm_num : (0:ℝ) ≤ 100)) v
      (by positivity) (by positivity)) (by positivity) zero_le_one).trans ?_
    rw [one_mul]
    field_simp
    exact le_trans (b := u.P) (by linarith only [u.ubPBc]) (le_self_pow₀ u.P0Bc (by decide))
  refine ⟨g, Edge.phi_gate T g (fun v => ?_), fun e => Edge.phi_gate T g (fun v => pointwise v e)⟩
  nth_rw 1 [split s.meter p (q v) 0]
  unfold Meter.act at hbit ⊢
  rw [gateAct_cadd, hbit, split s.meter p (q v) (0 - dir i)]
  refine (dist_cadd_le ..).trans ?_
  rw [dist_self, add_zero]
  exact pointwise v 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma radius (i : Vertex u) :
    1 - 1/u.P^2000 ≤ dist (R T p q) (E T p q (dir i)) := by
  obtain ⟨g, hr, he⟩ := translate T p q i
  have h := dist_triangle4 (R T p q) (s.meter.act g (R T p q))
    (s.meter.act g (E T p q (dir i))) (E T p q 0)
  rw [base_dist, dist_comm (R ..), dist_gateAct] at h
  specialize he (dir i)
  rw [sub_self] at he
  have : 1 / u.P^10000 + 1 / u.P^10000 ≤ 1/u.P^2000 := by
    rw [← add_div]
    exact u.divPBc (by decide) (by norm_num)
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma digit (e) : T.digitVBc q p e = u.h * (
    pair (E T p q e) (s.meter.f u.rbaseBc p.full) - pair (E T p q e) (s.meter.f u.rbaseBc p.m)) := by
  unfold E point Meter.f
  rw [T.dilate]
  have eq (x y : s.X) : u.h * pair (dil u.rbaseBc.ratio x) (dil u.rbaseBc.ratio y) = pair x y := by
    rw [pair_dil_left u.rbaseBc.ratio_pos.le, pair_dil_right u.rbaseBc.ratio_pos.le,
      ← mul_assoc u.rbaseBc.ratio, ← sq, u.rbaseBc.ratio_sq, u.rbase_hBc, mul_inv_cancel_left₀ u.h_posBc.ne']
  rw [mul_sub, eq, eq]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma full : s.meter.f u.rbaseBc p.full = cadd (s.meter.f u.rbaseBc p.m) (s.meter.f u.rbaseBc p.b) :=
  s.meter.f_prod _ p.full.balanced

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma base_pair :
    pair (E T p q 0) (s.meter.f u.rbaseBc p.full) = pair (E T p q 0) (s.meter.f u.rbaseBc p.m) := by
  have on : T.block.On p.m.bits (E T p q 0) :=
    T.phi_on (fun _ => base_ch ..)
  have h := T.block.pair_rect (Finset.disjoint_coe.mpr p.disj)
    on (T.block.on_zero _) (T.ch_on (s.meter.ch_f u.rbaseBc p.m.balanced p.m.dep))
    (T.ch_on (s.meter.ch_f u.rbaseBc p.b.balanced p.b.dep))
  rw [full]
  simpa using h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma digit_le (e) : |T.digitVBc q p e| ≤ u.h * dist (E T p q e) (E T p q 0) := by
  have h := four_point (E T p q e) (E T p q 0) (s.meter.f u.rbaseBc p.full) (s.meter.f u.rbaseBc p.m)
  have k := four_point (E T p q 0) (E T p q e) (s.meter.f u.rbaseBc p.full) (s.meter.f u.rbaseBc p.m)
  have d : dist (s.meter.f u.rbaseBc p.full) (s.meter.f u.rbaseBc p.m) = 1 := by
    rw [full, dist_cadd_left]
    exact bit_size s.meter p s.normalized
  rw [dist_comm] at k
  rw [d, base_pair] at h k
  rw [digit, abs_mul, abs_of_pos u.h_posBc]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) u.h_posBc.le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma digit_small (i j : Vertex u)
    (h : dist (E T p q (dir i)) (E T p q (dir j)) ≤ 2/u.P^6) :
    |T.digitVBc q p (dir i - dir j)| ≤ 1/u.P^4 := by
  obtain ⟨g, -, hg⟩ := translate T p q j
  have tri := dist_triangle4 (E T p q (dir i - dir j)) (s.meter.act g (E T p q (dir i)))
    (s.meter.act g (E T p q (dir j))) (E T p q 0)
  rw [dist_gateAct] at tri
  have hj := hg (dir j)
  rw [sub_self] at hj
  have b := tri.trans (add_le_add (add_le_add ((dist_comm ..).trans_le (hg (dir i))) h) hj)
  refine (digit_le ..).trans ((mul_le_mul_of_nonneg_left b u.h_posBc.le).trans ?_)
  have hp := u.P_posBc
  have d := one_div_le_one_div_of_le (pow_pos hp 6) (pow_le_pow_right₀ u.P0Bc (show 6 ≤ 10000 by decide))
  refine (mul_le_mul u.hPBc (add_le_add (add_le_add d le_rfl) d) (by positivity) hp.le).trans ?_
  rw [← add_div, ← add_div]
  field_simp
  linarith only [u.ubPBc]

end OAI.NumberTheory.RFS.EdgeVBc
end
end

-- Stars
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Edge.Stars.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open Conjectures.Bsd.ShaAvArenaV2 (tagV horizV IsEdgeV)
noncomputable section

namespace OAI.NumberTheory.RFS.Edge

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory ProbabilityTheory Ops

variable  {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Param} {Γ : Type} {ι : Type}

def starVBc (T : TensorModel s) (code : V → ι → Γ) (x : V → Option Γ → s.X)
    (l : Option ι) : s.X :=
  T.phi (fun v => x v (l.map (code v)))

structure StarsVBc (T : TensorModel s) (p : Param) (Γ ι : Type) where
  code : V → ι → Γ
  x : V → Option Γ → s.X
  center (v c) : len (x v c) = 0
  gaussian (v c) : ∃ V : NNReal, (V:ℝ) ≤ p.P ∧ displ 0 (x v c) = gaussianReal 0 V
  diff (v c) : displ (x v none) (x v (some c)) = gaussianReal 0 1
  radius (i) : 1 - 1/p.P^2000 ≤ dist (starVBc T code x none) (starVBc T code x (some i))
  bits : ℕ → Set ℕ
  disj : Pairwise (fun i j => Disjoint (bits i) (bits j))
  copy : ℕ → Gate
  ch (j v c) : s.meter.Ch (bits j) (s.meter.act (copy j) (x v c))

namespace StarsVBc
variable (D : StarsVBc T p Γ ι)

abbrev ray := starVBc T D.code D.x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma regular (l) : Regular p (D.ray l) where
  norm := s.normalized
  center := by simp [ray, starVBc, T.law.trace, D.center]
  upper := by
    rw [← T.law.zero]
    refine Bnd.phi T one_pos fun v => ?_
    obtain ⟨V, hv, hg⟩ := D.gaussian v (l.map (D.code v))
    exact (Bnd.gaussian one_pos hg).weaken (by linarith [p.P_pos])
  lower := by
    rw [← T.law.zero]
    refine Bnd.phi T one_pos fun v => ?_
    obtain ⟨V, hv, hg⟩ := D.gaussian v (l.map (D.code v))
    have hg' : displ (D.x v (l.map (D.code v))) 0 = gaussianReal 0 V := by
      rw [← displ_rev, hg, gaussianReal_map_neg, neg_zero]
    exact (Bnd.gaussian one_pos hg').weaken (by linarith [p.P_pos])

def probe (l) := mesh p (D.ray l)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma dist_probe (l) : dist (D.ray l) (D.probe l) ≤ δ p :=
  (D.regular l).dist_mesh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma cap (l) : InCap (-(p.P^2)) (p.P^2) (D.probe l) :=
  mesh_cap p s.normalized _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma ray_on (j l) : T.block.On (D.bits j) (s.meter.act (D.copy j) (D.ray l)) := by
  rw [ray, starVBc, ← T.law.act]
  exact T.phi_on (fun v => D.ch j v _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma probe_on (j l) : T.block.On (D.bits j) (s.meter.act (D.copy j) (D.probe l)) := by
  intro t
  rw [cut_gateAct]
  let A := T.block.lattice (D.bits j)
  let e := s.meter.action (D.copy j)
  refine mesh_cut p (D.ray l) (fun U => e U ∈ A) ?_ ?_ ?_ t
  · rw [e.toPush.top]
    exact A.top_mem
  · rw [e.toPush.bot]
    exact A.bot_mem
  · intro s
    have h := D.ray_on j l s
    rw [cut_gateAct] at h
    exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma probe_act_cap (j l) : Capped (s.meter.act (D.copy j) (D.probe l)) := by
  apply Simple.capped
  refine ((mesh_simple p (D.ray l)).finite.image (s.meter.action (D.copy j))).subset ?_
  rintro _ ⟨t, rfl⟩
  rw [cut_gateAct]
  exact ⟨_,⟨_,rfl⟩,rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1700000 in
lemma probe_radius (i) :
    1 - 1/p.P^1000 ≤ dist (D.probe none) (D.probe (some i)) ^ 2 := by
  have h := (D.radius i).trans ((dist_triangle4 (D.ray none) (D.probe none)
    (D.probe (some i)) (D.ray (some i))).trans (add_le_add
      (add_le_add (D.dist_probe none) le_rfl) ((dist_comm ..).trans_le (D.dist_probe _))))
  have : 2 * (1/p.P^2000 + 2 * δ p) ≤ 1/p.P^1000 := by
    rw [δ_eq]
    have h₁ := p.divP (a := 2000) (b := 1000) (c := 4) (by decide) (by norm_num)
    have h₂ := p.divP (a := 3000) (b := 1000) (c := 8) (by decide) (by norm_num)
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  linarith [sq_nonneg (dist (D.probe none) (D.probe (some i)) - 1)]

end StarsVBc
end OAI.NumberTheory.RFS.Edge
end
end
