import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part046
import Conjectures.Erdos.P99.Part051
import Conjectures.Erdos.P99.Part053
import Conjectures.Erdos.P99.Part054
import Conjectures.Erdos.P99.Part056
import Conjectures.Erdos.P99.Part058
import Conjectures.Erdos.P99.Part060
import Conjectures.Erdos.P99.Part061
import Conjectures.Erdos.P99.Part062
import Conjectures.Erdos.P99.Part065

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Slim.S02.KSmall
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.Kn
open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
noncomputable section
def layL (J : Nat) : Lay :=
  ⟨⟨64, 32, 3 * 2 ^ (J - 3), 30, 24, 28, 26, 1024, 30, 7, 11⟩, ⟨128, 32, 3 * 2 ^ (J - 3), 60, 10, 61, 34, 1024, 62, 7, 11⟩, ⟨64, 32, 12, 50, 58, 50, 64, 64, 30⟩,
    J, 16, 3 * 2 ^ (J - 4), 5, 9, 0, 1, 0⟩
variable (l : Lay) (K : List Nat) (gs : List (List PairCert.Wave))
def gP : Glob := globF l.P l.J l.b l.m l.M (Trig.mk List.nil List.nil List.nil) gs
def encK (T : List IntWave) : Nat :=
  (fun G : Glob => catL (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc)) (List.cons G.sinT (List.cons G.cosT (fT (circK K l.Q l.k (l.H gs) (groupsI T)))))) (gP l gs)
def decK (y : Nat) : Glob :=
  (fun (v : Nat) (G : Glob) => Glob.mk (cutR v y 0) (cutR v y 1) G.cs G.sn G.cl G.sl G.one G.zero G.tr G.groups) (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc)) (gP l gs)
def decC (z : List Nat) (y : Nat) : Circ :=
  dT (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc)) y z (Nat.div (Nat.mul 12 (Nat.pow 2 l.P.L)) (Nat.mul l.P.c l.P.nc)) 2
abbrev OKK : Prop :=
  goodOK l.P = true ∧ powOK l.P (gP l gs) l.M l.J l.b l.m = true ∧ powOK l.Q (l.H gs) l.M' l.J l.b l.m = true ∧ goodOK l.Q = true ∧ NumOK l.Q l.k l.P ∧
    Nat.blt (gP l gs).sinT (Nat.pow 2 (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc))) = true ∧ Nat.blt (gP l gs).cosT (Nat.pow 2 (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc))) = true ∧
      2560000 ≤ 2 ^ l.P.su
variable {l} {K} {gs}
theorem tabL_of {s : List ℤ} {T : List IntWave} {g : ℝ} {z : List ℕ} (hT : ∀ p < 5, ∀ w ∈ (groupsI T).getD p [], WOK K s w) (hWs : WavesOK (groupsC s T)) (hg0 : 0 ≤ g)
    (hg : g ≤ 3 / 10) (hS : ∀ β : ℝ, ((groupsC s T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ g) (hgs : wavesOf (groupsC s T) = gs) (hG : Lev.GrpOK gs)
    (hz : gs.map List.length = z) (h : OKK l gs) {y : ℕ} (hy : encK l K gs T = y) : Lev.TabL (groupsC s T) l.P (decK l gs y) (decC l z y) g := by
  obtain ⟨h0, h1, h2, h3, ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10', a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩, c1, c2⟩, b2, b3, b4⟩ := h
  have hQ := good_of h3
  have hP := good_of h0
  obtain ⟨td, d1, d2, d3⟩ := circK_sound hT hWs (fun β => (hS β).trans hg)
    ⟨hQ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10', a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩ c1 (pow_of hQ h2)
    (show (l.H gs).groups = wavesOf (groupsC s T) from hgs.symm) c2
  rw [hgs] at d1 d2
  have hs := circ_small hP hG.len d1 d2
  rw [hz] at hs
  generalize hU : circK K l.Q l.k (l.H gs) (groupsI T) = U at d1 hs
  have h0' : y >>> (l.P.F * l.P.n * 0) = catL (l.P.F * l.P.n) (((gP l gs).sinT :: (gP l gs).cosT :: fT U) ++ [0]) := by
    have e : encK l K gs T = catL (l.P.F * l.P.n) ((gP l gs).sinT :: (gP l gs).cosT :: fT U) := by
      rw [← hU]
      rfl
    rw [mul_zero, Nat.shiftRight_zero, ← hy, e, catL_append]
    simp [catL_cons, catL_nil]
  obtain ⟨x1, -⟩ := st_cat _ 0 h0' fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Nat.blt_eq.mp b2
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Nat.blt_eq.mp b3
    simp only [fT_eq, fC_eq, fG_eq, List.mem_flatMap] at ha
    obtain ⟨c, hc, g, hg, v, hv, ha⟩ := ha
    obtain ⟨k1, k2⟩ := (hs c hc).2 g hg v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption
  obtain ⟨x1, x2⟩ := List.cons.inj x1
  obtain ⟨x2, x3⟩ := List.cons.inj x2
  have eT : decC l z y = U := by
    have := dT_eq U 2 (fun c hc => (hs c hc).1) x3
    rw [d1.1] at this
    exact this
  have eG : decK l gs y = gP l gs := by
    have key : ∀ (G : Glob) {a b : ℕ}, a = G.sinT → b = G.cosT → Glob.mk a b G.cs G.sn G.cl G.sl G.one G.zero G.tr G.groups = G := by
      rintro G _ _ rfl rfl
      rfl
    exact key (gP l gs) x1 x2
  rw [eG, eT]
  refine ⟨hP, hWs, hgs.symm, (by rw [hgs]; exact hG), ⟨l.M, pow_of hP h1⟩, ⟨td, ?_, ?_, d3⟩, fun i => hS _, ⟨hg0, hg.trans (by norm_num)⟩, ?_⟩
  · exact d1
  · exact d2
  · rw [le_div_iff₀ (by norm_num)]
    have b5 : ((2560000 : ℕ) : ℝ) ≤ ((2 ^ l.P.su : ℕ) : ℝ) := Nat.cast_le.2 b4
    push_cast at b5
    linarith
def K24 : List Nat := [11000634, 10888660, 10575194, 10086614]
theorem wavesOK_of {s : List ℤ} {T : List IntWave} (h : ∀ p < 5, ((groupsI T).getD p []).length ≤ 9 ∧ ∀ r ∈ (groupsI T).getD p [], r.p = (p : ℤ) ∧ r.q.natAbs ≤ 4) :
    WavesOK (groupsC s T) := by
  refine ⟨by simp [groupsC, groupsI], fun p hp => ?_⟩
  rw [groupsC_getD, List.length_map]
  refine ⟨(h p hp).1, fun w hw => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact (h p hp).2 r hr
theorem wavesOf_groupsC (s : List ℤ) (T : List IntWave) : wavesOf (groupsC s T) =
    ((groupsI T).map fun g : List IntWave => g.map fun r : IntWave => (r.q.natAbs, decide (0 ≤ r.q))).map fun g : List (ℕ × Bool) =>
      g.map fun x : ℕ × Bool => (⟨x.1, x.2⟩ : PairCert.Wave) := by
  simp only [wavesOf, groupsC, List.map_map]
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply, List.map_map]
  rfl
def wR : List (List PairCert.Wave) :=
  [[⟨1, true⟩, ⟨2, true⟩], [⟨0, true⟩, ⟨1, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨2, false⟩, ⟨3, true⟩], [⟨1, true⟩, ⟨0, true⟩, ⟨2, true⟩, ⟨1, false⟩, ⟨3, true⟩], [⟨1, true⟩, ⟨2, true⟩], []]
def wA : List (List PairCert.Wave) :=
  [[⟨1, true⟩, ⟨2, true⟩], [⟨1, true⟩, ⟨0, true⟩, ⟨2, true⟩, ⟨1, false⟩, ⟨3, true⟩, ⟨2, false⟩], [⟨1, true⟩, ⟨2, true⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨1, false⟩], [⟨2, true⟩, ⟨1, true⟩], []]
theorem wavesOf_R : wavesOf (groupsC s24 W15b198.tableR) = wR := by
  have h : ((groupsI W15b198.tableR).map fun g : List IntWave => g.map fun r : IntWave => (r.q.natAbs, decide (0 ≤ r.q))) =
      [[(1, true), (2, true)], [(0, true), (1, true), (1, false), (2, true), (2, false), (3, true)], [(1, true), (0, true), (2, true), (1, false), (3, true)], [(1, true), (2, true)], []] := by
    decide +kernel
  rw [wavesOf_groupsC, h]
  rfl
theorem wavesOf_A : wavesOf (groupsC s24 W15b198.tableA) = wA := by
  have h : ((groupsI W15b198.tableA).map fun g : List IntWave => g.map fun r : IntWave => (r.q.natAbs, decide (0 ≤ r.q))) =
      [[(1, true), (2, true)], [(1, true), (0, true), (2, true), (1, false), (3, true), (2, false)], [(1, true), (2, true), (0, true), (3, true), (1, false)], [(2, true), (1, true)], []] := by
    decide +kernel
  rw [wavesOf_groupsC, h]
  rfl
theorem grp_R : Lev.GrpOK wR := ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem grp_A : Lev.GrpOK wA := ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem tabL_R (h : OKK l wR) {y : ℕ} (hy : encK l K24 wR W15b198.tableR = y) : Lev.TabL (groupsC s24 W15b198.tableR) l.P (decK l wR y) (decC l [2, 6, 5, 2, 0] y) (29 / 100) :=
  tabL_of (by decide +kernel) (wavesOK_of (by decide +kernel)) (by norm_num) (by norm_num) KBnd.gsum24_R wavesOf_R grp_R rfl h hy
theorem tabL_A (h : OKK l wA) {y : ℕ} (hy : encK l K24 wA W15b198.tableA = y) : Lev.TabL (groupsC s24 W15b198.tableA) l.P (decK l wA y) (decC l [2, 6, 5, 2, 0] y) (29 / 100) :=
  tabL_of (by decide +kernel) (wavesOK_of (by decide +kernel)) (by norm_num) (by norm_num) KBnd.gsum24_A wavesOf_A grp_A rfl h hy
theorem ch_R : ChBounds (groupsC s24 W15b198.tableR).flatten constR15N24 (233 / 100) := KBnd.ch24_R
theorem ch_A : ChBounds (groupsC s24 W15b198.tableA).flatten constA15N24 (233 / 100) := KBnd.ch24_A
end
end E99Hoop.Slim.S02.Kn
end

section -- E99Hoop.Slim.S04.Five15
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds E99Hoop.Slim.S05 E99Hoop.Slim.S04.FB_
namespace E99Hoop.Slim.S04
theorem five_R15N24 : FiveBounds ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) const5R15N24 := by
  refine ⟨fiveLow_R15N24, fun t => ?_⟩
  have h1 : ∀ r ∈ W15b198.tableR, r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 ∧ r.p.natAbs + r.q.natAbs ≤ 5 := by decide
  have h2 := Pos_.derivSum_chg_le s24 (1101 / 1000) (rat_s24 (ws := W15b198.tableR.map IntWave.toCoef) fun w hw => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
    exact h1 r hr) 5 0 t
  have h3 := k50_R15 t
  have h4 : const5R15N24.c50 = 105000 := rfl
  rw [h4]
  linarith
theorem five_A15N32 : FiveBounds ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) const5A15N32 := by
  refine ⟨fiveLow_A15N32, fun t => ?_⟩
  have h1 : ∀ r ∈ W15b198.tableA, r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 ∧ r.p.natAbs + r.q.natAbs ≤ 5 := by decide
  have h2 := Pos_.derivSum_chg_le s32 (1039 / 1000) (rat_s32 (ws := W15b198.tableA.map IntWave.toCoef) fun w hw => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
    exact h1 r hr) 5 0 t
  have h3 := k50_A15 t
  have h4 : const5A15N32.c50 = 105000 := rfl
  rw [h4]
  linarith
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.W3.RayUnit
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.W3
noncomputable section
def slow {F : Type} [Field F] (r U : F) : F := (1 - U ^ 2) / ((r + (1 - U ^ 2) / r) / 2)
theorem slow_ok {r U : ℝ} (hr : 0 < r) (h : U ^ 2 < 1) : 0 < slow r U ∧ slow r U ^ 2 ≤ 1 - U ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 - U ^ 2 := ⟨_, rfl⟩
  have q0 : 0 < q := by linarith
  have e : slow r U = q / ((r + q / r) / 2) := by rw [slow, hq]
  have h1 : 0 < (r + q / r) / 2 := by positivity
  have h3 : r * (q / r) = q := by field_simp
  have h2 : q ≤ ((r + q / r) / 2) ^ 2 := by nlinarith only [h3, sq_nonneg (r - q / r)]
  refine ⟨by rw [e]; positivity, ?_⟩
  rw [e, div_pow, div_le_iff₀ (by positivity), ← hq, pow_two q]
  exact mul_le_mul_of_nonneg_left h2 q0.le
def sU {F : Type} [Field F] (W b g : F) : SB F := sideU (slow (866 / 1000) (sideU 1 W b g).U) W b g
def rnU {F : Type} [Field F] [LinearOrder F] (θ w u₀ u₁ v₀ v₁ : F) : RN F where
  n1 := sU (θ * w) (θ * u₁) (θ * (3 * w - u₀))
  n2 := sU (θ * w) (θ * v₁) (θ * (3 * w - v₀))
  n3 := sU (θ * w) (θ * (3 * w - u₀ - v₀)) (θ * (u₁ + v₁))
  q1 := θ * max |u₀ - w| |u₁ - w|
  q2 := θ * max |v₀ - w| |v₁ - w|
  q3 := θ * max |u₀ + v₀ - 2 * w| |u₁ + v₁ - 2 * w|
  l3 := θ * (3 * w - u₀ - v₀) / 3
  t1p := θ * max |w - v₁ - u₁ / 3| |w - v₀ - u₀ / 3|
  t1m := θ * max |w - v₁ + u₀ / 3| |w - v₀ + u₁ / 3|
  t2p := θ * max |u₀ - w - v₁ / 3| |u₁ - w - v₀ / 3|
  t2m := θ * max |u₀ - w + v₀ / 3| |u₁ - w + v₁ / 3|
theorem SideBd.congr {f g : ℝ → ℝ} {n : SB ℝ} {b : ℝ} (h : SideBd f n b) (e : ∀ s : ℝ, g s = f s) : SideBd g n b := by rwa [show g = f from funext e]
theorem lin_le {t θ' θ c₀ c₁ : ℝ} (h0 : 0 ≤ θ') (hθ : θ' ≤ θ) (h1 : θ' * c₀ ≤ t) (h2 : t ≤ θ' * c₁) : |t| ≤ θ * max |c₀| |c₁| := by
  have h3 := abs_le_max_abs_abs h1 h2
  rw [abs_mul, abs_mul, abs_of_nonneg h0, ← mul_max_of_nonneg _ _ h0] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right hθ (le_max_of_le_left (abs_nonneg _)))
theorem excess_unit : excess (π / 3) (π / 3) (π / 3) = 0 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [excess, circR_sixty, show π - π / 3 - π / 3 = π / 3 by ring, Real.sin_pi_div_three, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  linear_combination (√3 / 12) * h3
theorem sU_ok {W b g w β γ : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ W) (h2 : 0 ≤ β) (h3 : β ≤ b) (h4 : 0 ≤ γ) (h5 : γ ≤ g) (h6 : 3 * w = β + γ) (hW : W ≤ 1 / 25)
    (hU : (sideU 1 W b g).U < 1) : SideBd (fun s : ℝ => circR (π / 3 + -w * s) * Real.sin (π / 3 + (β - w) * s)) (sU W b g) (-(β / 3)) := by
  have hW0 : 0 ≤ W := h0.trans h1
  have hb0 : 0 ≤ b := h2.trans h3
  have hg0 : 0 ≤ g := h4.trans h5
  have hU0 : 0 ≤ (sideU 1 W b g).U := by
    simp only [sideU, mkSB]
    positivity
  obtain ⟨s0, s1⟩ := slow_ok (r := 866 / 1000) (by norm_num) (show (sideU 1 W b g).U ^ 2 < 1 by nlinarith)
  exact (sideU_ok (slow (866 / 1000) (sideU 1 W b g).U) W b g w β γ h0 h1 h2 h3 h4 h5 h6 hW s0 s1).congr fun s => by
    rw [show π / 3 + -w * s = π / 3 - w * s by ring]
theorem unit_box {ws : List WaveCoef} {K : K3 ℝ} (hK : Three ws K) {θ' θ w u₀ u₁ v₀ v₁ β₁ β₂ : ℝ} (h0' : 0 < θ') (hθ : θ' ≤ θ) (hw0 : 0 ≤ w) (hW : θ * w ≤ 1 / 25)
    (hu0 : 0 ≤ u₀) (hv0 : 0 ≤ v₀) (y0 : θ' * u₀ ≤ β₁) (y1 : β₁ ≤ θ' * u₁) (z0 : θ' * v₀ ≤ β₂) (z1 : β₂ ≤ θ' * v₁) (hs : β₁ + β₂ ≤ 3 * (θ' * w))
    (hU1 : (sideU 1 (θ * w) (θ * u₁) (θ * (3 * w - u₀))).U < 1) (hU2 : (sideU 1 (θ * w) (θ * v₁) (θ * (3 * w - v₀))).U < 1)
    (hU3 : (sideU 1 (θ * w) (θ * (3 * w - u₀ - v₀)) (θ * (u₁ + v₁))).U < 1) {l m₀ m₁ κ L : ℝ} (l0 : 0 < l) (l1 : l < 1)
    (hL : (1 - l) ^ 2 / 24 * rayP K (rnU θ w u₀ u₁ v₀ v₁) ≤ L) (e0 : κ ^ 2 * L * l ≤ m₀) (e1 : (2 - κ) ^ 2 * L ≤ m₁)
    (c0 : Claim (tablePhi ws) (π / 3 + -(θ' * w) * l) (π / 3 + (β₁ - θ' * w) * l) (π / 3 + (β₂ - θ' * w) * l) m₀)
    (c1 : Claim (tablePhi ws) (π / 3 + -(θ' * w) * 1) (π / 3 + (β₁ - θ' * w) * 1) (π / 3 + (β₂ - θ' * w) * 1) m₁) {s : ℝ} (s0 : l ≤ s) (s1 : s ≤ 1) :
    Claim (tablePhi ws) (π / 3 + -(θ' * w) * s) (π / 3 + (β₁ - θ' * w) * s) (π / 3 + (β₂ - θ' * w) * s) 0 := by
  have hpi := Real.pi_gt_three
  have h0 : 0 ≤ θ' := h0'.le
  have b1 : 0 ≤ β₁ := (mul_nonneg h0 hu0).trans y0
  have b2 : 0 ≤ β₂ := (mul_nonneg h0 hv0).trans z0
  have w0 : 0 ≤ θ' * w := mul_nonneg h0 hw0
  have w1 : θ' * w ≤ θ * w := mul_le_mul_of_nonneg_right hθ hw0
  have hθ0 : 0 ≤ θ := h0.trans hθ
  have up : ∀ {x c : ℝ}, x ≤ θ' * c → 0 ≤ x → x ≤ θ * c := fun {x c} i1 i2 => by
    have hc : 0 ≤ c := by
      by_contra hc
      have := mul_neg_of_pos_of_neg h0' (not_le.1 hc)
      linarith
    exact i1.trans (mul_le_mul_of_nonneg_right hθ hc)
  obtain ⟨β₃, hβ⟩ : ∃ β₃ : ℝ, β₃ = 3 * (θ' * w) - β₁ - β₂ := ⟨_, rfl⟩
  have b3 : 0 ≤ β₃ := by linarith
  have t1 := sU_ok (γ := β₂ + β₃) w0 w1 b1 (up y1 b1) (by linarith) (up (c := 3 * w - u₀) (by linarith) (by linarith)) (by linarith) hW hU1
  have t2 := sU_ok (γ := β₁ + β₃) w0 w1 b2 (up z1 b2) (by linarith) (up (c := 3 * w - v₀) (by linarith) (by linarith)) (by linarith) hW hU2
  have t3 := sU_ok (γ := β₁ + β₂) w0 w1 b3 (up (c := 3 * w - u₀ - v₀) (by linarith) b3) (by linarith) (up (c := u₁ + v₁) (by linarith) (by linarith)) (by linarith) hW hU3
  have hok : (rnU θ w u₀ u₁ v₀ v₁).Ok (β₁ - θ' * w) (β₂ - θ' * w) (-(β₁ / 3)) (-(β₂ / 3)) (-(β₃ / 3)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lin_le h0 hθ (by linarith) (by linarith)
    · exact lin_le h0 hθ (by linarith) (by linarith)
    · exact lin_le h0 hθ (by linarith) (by linarith)
    · show |-(β₃ / 3)| ≤ θ * (3 * w - u₀ - v₀) / 3
      rw [abs_neg, abs_of_nonneg (by linarith)]
      have := up (c := 3 * w - u₀ - v₀) (by linarith) b3
      linarith
    · exact lin_le h0 hθ (by linarith) (by linarith)
    · exact lin_le h0 hθ (by linarith) (by linarith)
    · exact lin_le h0 hθ (by linarith) (by linarith)
    · exact lin_le h0 hθ (by linarith) (by linarith)
  have hw25 : θ' * w ≤ 1 / 25 := w1.trans hW
  have pos : ∀ {β t : ℝ}, 0 ≤ β → β ≤ 3 * (θ' * w) → 0 ≤ t → t ≤ 1 → 0 < Real.sin (π / 3 + (β - θ' * w) * t) := fun {β t} i0 i1 i2 i3 => by
    have k1 : -(θ' * w) ≤ (β - θ' * w) * t := by nlinarith
    have k2 : (β - θ' * w) * t ≤ 2 * (θ' * w) := by nlinarith
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hR : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → 0 < circR (π / 3 + -(θ' * w) * t) := fun {t} i2 i3 => by
    have k := pos (β := 0) le_rfl (by linarith) i2 i3
    rw [zero_sub] at k
    rw [circR]
    positivity
  refine ray_claim hK t1 t2 (t3.congr fun t => ?_) hok (fun t i0 i1 => ⟨mul_pos (hR i0 i1) (pos b1 (by linarith) i0 i1), mul_pos (hR i0 i1) (pos b2 (by linarith) i0 i1), ?_⟩)
    (fun O ω => ?_) l0 l1 hL e0 e1 c0 c1 s0 s1
  · rw [show π - (π / 3 + (β₁ - θ' * w) * t) - (π / 3 + (β₂ - θ' * w) * t) = π / 3 + (β₃ - θ' * w) * t by rw [hβ]; ring]
  · rw [show π - (π / 3 + (β₁ - θ' * w) * t) - (π / 3 + (β₂ - θ' * w) * t) = π / 3 + (β₃ - θ' * w) * t by rw [hβ]; ring]
    exact mul_pos (hR i0 i1) (pos b3 (by linarith) i0 i1)
  · rw [Tip5.Geo_.circ_unit, excess_unit]
end
end E99Hoop.Slim.W3
end

section -- Erdos99Lean.HullFrontier
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem corner_alg {g0 g1 f0 f1 w0 w1 : ℝ} (hg : g0 ^ 2 + g1 ^ 2 = 1) (hA1 : 0 ≤ g0 * w0 + g1 * w1)
    (hA3 : w0 * f0 + w1 * f1 ≤ 0) (hA2 : 0 ≤ g0 * w1 - g1 * w0) (hA4 : 0 ≤ f0 * w1 - f1 * w0)
    (hA5 : 0 < g0 * f1 - g1 * f0) : g0 * w0 + g1 * w1 = 0 ∧ g0 * w1 - g1 * w0 = 0 := by
  obtain ⟨α, hα⟩ : ∃ α, α = g0 * w0 + g1 * w1 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = g0 * w1 - g1 * w0 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = g0 * f0 + g1 * f1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = g0 * f1 - g1 * f0 := ⟨_, rfl⟩
  have i1 : w0 * f0 + w1 * f1 = α * c + β * s := by
    rw [hα, hβ, hc, hs]; linear_combination (-(w0 * f0 + w1 * f1)) * hg
  have i2 : f0 * w1 - f1 * w0 = c * β - s * α := by
    rw [hα, hβ, hc, hs]; linear_combination (-(f0 * w1 - f1 * w0)) * hg
  rw [i1] at hA3
  rw [i2] at hA4
  rw [← hα] at hA1 ⊢
  rw [← hβ] at hA2 ⊢
  rw [← hs] at hA5
  have k1 : β * (α * c + β * s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA2 hA3
  have k2 : 0 ≤ α * (c * β - s * α) := mul_nonneg hA1 hA4
  have e : (α ^ 2 + β ^ 2) * s = β * (α * c + β * s) - α * (c * β - s * α) := by ring
  have k3 : (α ^ 2 + β ^ 2) * s ≤ 0 := by rw [e]; linarith
  have k4 : α ^ 2 + β ^ 2 ≤ 0 := by
    rcases le_or_gt (α ^ 2 + β ^ 2) 0 with h | h
    · exact h
    · have := mul_pos h hA5
      linarith
  have ha2 : α ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg β]) (sq_nonneg α)
  have hb2 : β ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg α]) (sq_nonneg β)
  exact ⟨(pow_eq_zero_iff two_ne_zero).1 ha2, (pow_eq_zero_iff two_ne_zero).1 hb2⟩
section Depth
variable {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
include hX h3
theorem mem_segment_of_depth {z b : R2d} (hb : b ∈ X)
    (hall : ∀ c ∈ X, 0 ≤ inner ℝ (Erdos99.rot (edgeDir X c)) (z - c))
    (h0 : inner ℝ (Erdos99.rot (edgeDir X b)) (z - b) = 0) : z ∈ segment ℝ b (polySucc X b) := by
  set e := edgeDir X b with he
  set ℓ := edgeLen X b with hℓ
  have hl : 0 < ℓ := edgeLen_pos hX h3 hb
  have heu : ‖e‖ = 1 := norm_edgeDir hX h3 hb
  set x := inner ℝ e (z - b) with hx
  have hq0 : z - b = x • e := by
    have h := frame_decomp heu (z - b)
    rw [h0, zero_smul, zero_add] at h
    exact h
  have hxℓ : x ≤ ℓ := by
    by_contra hgt
    push_neg at hgt
    set c := polySucc X b with hc
    have hcX : c ∈ X := polySucc_mem hX h3 hb
    have hcb : c - b = ℓ • e := polySucc_sub_eq hX h3 hb
    have e1 : z - c = (x - ℓ) • e := by
      have : z - c = (z - b) - (c - b) := by abel
      rw [this, hq0, hcb, sub_smul]
    have h1 := hall c hcX
    rw [e1, inner_smul_right, inner_rot_eq_det2] at h1
    have h2 : 0 < Erdos99.det2 e (edgeDir X c) := det2_edgeDir_pos hX h3 hb
    have h3' : Erdos99.det2 (edgeDir X c) e = -Erdos99.det2 e (edgeDir X c) := by
      unfold Erdos99.det2; ring
    rw [h3'] at h1
    nlinarith
  have hx0 : 0 ≤ x := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨a', ha', hab⟩ := exists_pred hX h3 hb
    have hba : b - a' = edgeLen X a' • edgeDir X a' := by
      rw [← hab]; exact polySucc_sub_eq hX h3 ha'
    have e1 : z - a' = x • e + edgeLen X a' • edgeDir X a' := by
      have : z - a' = (z - b) + (b - a') := by abel
      rw [this, hq0, hba]
    have h1 := hall a' ha'
    rw [e1, inner_add_right, inner_smul_right, inner_smul_right, inner_rot_self, inner_rot_eq_det2] at h1
    have h2 : 0 < Erdos99.det2 (edgeDir X a') e := by
      have h2' := det2_edgeDir_pos hX h3 ha'
      rw [hab] at h2'
      exact h2'
    nlinarith
  rw [segment_eq_image']
  refine ⟨x / ℓ, ⟨div_nonneg hx0 hl.le, (div_le_one hl).2 hxℓ⟩, ?_⟩
  show b + (x / ℓ) • (polySucc X b - b) = z
  rw [polySucc_sub_eq hX h3 hb, ← hℓ, ← he, smul_smul, div_mul_cancel₀ _ hl.ne', ← hq0]
  abel
theorem mem_convexHull_of_depth_nonneg {z : R2d}
    (hall : ∀ c ∈ X, 0 ≤ inner ℝ (Erdos99.rot (edgeDir X c)) (z - c)) :
    z ∈ convexHull ℝ (X : Set R2d) := by
  by_contra hzK
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨q, hq, -, hvar⟩ := exists_nearest hne z
  set w := z - q with hwdef
  have hw0 : w ≠ 0 := by
    intro h; apply hzK; rw [sub_eq_zero.1 h]; exact hq
  have hmax : ∀ x ∈ X, inner ℝ w x ≤ inner ℝ w q := by
    intro x hx
    have := hvar x (subset_convexHull ℝ _ (Finset.mem_coe.2 hx))
    rw [inner_sub_right] at this
    linarith
  rcases face_of_max hX h3 hw0 hq hmax with hqX | ⟨a, ha, θ, ⟨hθ0, hθ1⟩, hqa, hperp⟩
  ·
    obtain ⟨p', hp', hpv⟩ := exists_pred hX h3 hqX
    have hgu : ‖edgeDir X p'‖ = 1 := norm_edgeDir hX h3 hp'
    have hA3 : inner ℝ w (edgeDir X q) ≤ 0 := by
      have h1 := hvar (polySucc X q) (subset_convexHull ℝ _ (Finset.mem_coe.2 (polySucc_mem hX h3 hqX)))
      rw [polySucc_sub_eq hX h3 hqX, inner_smul_right] at h1
      have hlf := edgeLen_pos hX h3 hqX
      nlinarith
    have hA1 : 0 ≤ inner ℝ (edgeDir X p') w := by
      have h1 := hvar p' (subset_convexHull ℝ _ (Finset.mem_coe.2 hp'))
      have e1 : p' - q = -(edgeLen X p' • edgeDir X p') := by
        rw [← polySucc_sub_eq hX h3 hp', hpv, neg_sub]
      rw [e1, inner_neg_right, inner_smul_right, real_inner_comm] at h1
      have hlg := edgeLen_pos hX h3 hp'
      nlinarith
    have hA4 : 0 ≤ Erdos99.det2 (edgeDir X q) w := by
      have h1 := hall q hqX
      rw [inner_rot_eq_det2] at h1
      exact h1
    have hA2 : 0 ≤ Erdos99.det2 (edgeDir X p') w := by
      have h1 := hall p' hp'
      have e1 : z - p' = w + edgeLen X p' • edgeDir X p' := by
        rw [← polySucc_sub_eq hX h3 hp', hpv, hwdef]; abel
      rw [e1, inner_add_right, inner_smul_right, inner_rot_self, mul_zero, add_zero,
        inner_rot_eq_det2] at h1
      exact h1
    have hA5 : 0 < Erdos99.det2 (edgeDir X p') (edgeDir X q) := by
      have h2' := det2_edgeDir_pos hX h3 hp'
      rw [hpv] at h2'
      exact h2'
    have hg2 := unit_coord hgu
    rw [Erdos99.inner_coord] at hA1 hA3
    unfold Erdos99.det2 at hA2 hA4 hA5
    obtain ⟨hαz, hβz⟩ := corner_alg hg2 hA1 hA3 hA2 hA4 hA5
    apply hw0
    have hdec := frame_decomp hgu w
    have hr : inner ℝ (Erdos99.rot (edgeDir X p')) w = 0 := by
      rw [inner_rot_eq_det2]; unfold Erdos99.det2; exact hβz
    have hl : inner ℝ (edgeDir X p') w = 0 := by rw [Erdos99.inner_coord]; exact hαz
    rw [hdec, hr, hl, zero_smul, zero_smul, add_zero]
  ·
    set e := edgeDir X a with he
    have heu : ‖e‖ = 1 := norm_edgeDir hX h3 ha
    have hl := edgeLen_pos hX h3 ha
    have hd : polySucc X a - a = edgeLen X a • e := polySucc_sub_eq hX h3 ha
    have hwe : inner ℝ e w = 0 := by
      rw [hd, inner_smul_right] at hperp
      rw [real_inner_comm]
      exact (mul_eq_zero.1 hperp).resolve_left hl.ne'
    obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ X, c ≠ a ∧ c ≠ polySucc X a := by
      by_contra hno
      push_neg at hno
      have hsub : X ⊆ {a, polySucc X a} := by
        intro c hc
        by_cases h : c = a
        · rw [h]; simp
        · rw [hno c hc h]; simp
      have := Finset.card_le_card hsub
      have := Finset.card_le_two (a := a) (b := polySucc X a)
      omega
    have hpos := det2_edgeDir_pos_of_mem hX h3 ha hc hca hcb
    have hwc : inner ℝ w (c - a) ≤ 0 := by
      have h1 := hvar c (subset_convexHull ℝ _ (Finset.mem_coe.2 hc))
      have h2 : c - a = (c - q) + θ • (polySucc X a - a) := by rw [hqa]; abel
      rw [h2, inner_add_right, inner_smul_right, hperp, mul_zero, add_zero]
      exact h1
    have hdecw : w = inner ℝ (Erdos99.rot e) w • Erdos99.rot e := by
      have := frame_decomp heu w
      rw [hwe, zero_smul, add_zero] at this
      exact this
    have hsign : inner ℝ (Erdos99.rot e) w < 0 := by
      have h1 : inner ℝ w (c - a) = inner ℝ (Erdos99.rot e) w * Erdos99.det2 e (c - a) := by
        conv_lhs => rw [hdecw]
        rw [real_inner_smul_left, inner_rot_eq_det2 e (c - a)]
      rw [h1] at hwc
      rcases lt_trichotomy (inner ℝ (Erdos99.rot e) w) 0 with hlt | heq | hgt
      · exact hlt
      · exfalso; apply hw0; rw [hdecw, heq, zero_smul]
      · have := mul_pos hgt hpos; linarith
    have hz : inner ℝ (Erdos99.rot e) (z - a) = inner ℝ (Erdos99.rot e) w := by
      have e1 : z - a = w + (θ * edgeLen X a) • e := by
        rw [hwdef, hqa, hd, smul_smul]; abel
      rw [e1, inner_add_right, inner_smul_right, inner_rot_self, mul_zero, add_zero]
    have := hall a ha
    rw [hz] at this
    linarith
theorem abs_depth_sub_le {b : R2d} (hb : b ∈ X) (y z : R2d) :
    |inner ℝ (Erdos99.rot (edgeDir X b)) (y - b) - inner ℝ (Erdos99.rot (edgeDir X b)) (z - b)| ≤
      dist y z := by
  rw [← inner_sub_right, show y - b - (z - b) = y - z by abel]
  have h := abs_real_inner_le_norm (Erdos99.rot (edgeDir X b)) (y - z)
  rw [norm_rot, norm_edgeDir hX h3 hb, one_mul, ← dist_eq_norm] at h
  exact h
theorem frontier_subset_sides {z : R2d} (hz : z ∈ frontier (convexHull ℝ (X : Set R2d))) :
    ∃ a ∈ X, z ∈ segment ℝ a (polySucc X a) := by
  have hcl : IsClosed (convexHull ℝ (X : Set R2d)) :=
    (X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hzK : z ∈ convexHull ℝ (X : Set R2d) := hcl.frontier_subset hz
  have hall : ∀ c ∈ X, 0 ≤ inner ℝ (Erdos99.rot (edgeDir X c)) (z - c) := fun c hc =>
    depth_nonneg hX h3 hc hzK
  by_cases hex : ∃ b ∈ X, inner ℝ (Erdos99.rot (edgeDir X b)) (z - b) = 0
  · obtain ⟨b, hb, h0⟩ := hex
    exact ⟨b, hb, mem_segment_of_depth hX h3 hb hall h0⟩
  · exfalso
    push_neg at hex
    have hpos : ∀ c ∈ X, 0 < inner ℝ (Erdos99.rot (edgeDir X c)) (z - c) := fun c hc =>
      lt_of_le_of_ne (hall c hc) (Ne.symm (hex c hc))
    have hne : X.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image X
      (fun c => inner ℝ (Erdos99.rot (edgeDir X c)) (z - c)) hne
    set δ := inner ℝ (Erdos99.rot (edgeDir X b)) (z - b) with hδ
    have hδ0 : 0 < δ := hpos b hb
    have hball : Metric.ball z δ ⊆ convexHull ℝ (X : Set R2d) := by
      intro y hy
      apply mem_convexHull_of_depth_nonneg hX h3
      intro c hc
      have h1 := abs_depth_sub_le hX h3 hc y z
      have h2 : δ ≤ inner ℝ (Erdos99.rot (edgeDir X c)) (z - c) := hbmin c hc
      rw [Metric.mem_ball] at hy
      have h3' := neg_abs_le (inner ℝ (Erdos99.rot (edgeDir X c)) (y - c) -
        inner ℝ (Erdos99.rot (edgeDir X c)) (z - c))
      linarith
    have hint : z ∈ interior (convexHull ℝ (X : Set R2d)) :=
      interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self hδ0)
    exact hz.2 hint
theorem frontierCollar_subset_innerCollar {w : ℝ} :
    {p | p ∈ convexHull ℝ (X : Set R2d) ∧ ∃ q ∈ frontier (convexHull ℝ (X : Set R2d)), dist p q ≤ w} ⊆
      innerCollar X w := by
  rintro p ⟨hpK, q, hq, hpq⟩
  obtain ⟨a, ha, hqa⟩ := frontier_subset_sides hX h3 hq
  exact ⟨hpK, a, ha, q, hqa, hpq⟩
end Depth
noncomputable def hullWalk (X : Finset R2d) (x₀ : R2d) : ℕ → R2d := fun i => (polySucc X)^[i] x₀
theorem walkLength_hullWalk {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {x₀ : R2d}
    (hx₀ : x₀ ∈ X) : walkLength (hullWalk X x₀) X.card = cornerPerimeter X := by
  unfold walkLength cornerPerimeter hullWalk
  rw [sum_eq_sum_range_iterate hX h3 hx₀ (fun a => ‖polySucc X a - a‖)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Function.iterate_succ_apply', dist_eq_norm, norm_sub_rev]
theorem sides_subset_walk {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {x₀ : R2d}
    (hx₀ : x₀ ∈ X) {a : R2d} (ha : a ∈ X) :
    ∃ i < X.card, hullWalk X x₀ i = a ∧ hullWalk X x₀ (i + 1) = polySucc X a := by
  obtain ⟨himg, -⟩ := image_range_iterate hX h3 hx₀
  rw [← himg] at ha
  obtain ⟨i, hi, hia⟩ := Finset.mem_image.1 ha
  refine ⟨i, Finset.mem_range.1 hi, hia, ?_⟩
  unfold hullWalk
  rw [Function.iterate_succ_apply']
  exact congrArg (polySucc X) hia
theorem planeArea_hullCollar_le {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {w : ℝ}
    (hw : 0 ≤ w) :
    planeArea {p | ∃ q ∈ frontier (convexHull ℝ (X : Set R2d)), dist p q ≤ w} ≤
      2 * w * cornerPerimeter X + Real.pi * w ^ 2 := by
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x₀, hx₀⟩ := hne
  have hsub : {p | ∃ q ∈ frontier (convexHull ℝ (X : Set R2d)), dist p q ≤ w} ⊆
      walkTube (hullWalk X x₀) X.card w := by
    rintro p ⟨q, hq, hpq⟩
    obtain ⟨a, ha, hqa⟩ := frontier_subset_sides hX h3 hq
    obtain ⟨i, hi, h1, h2⟩ := sides_subset_walk hX h3 hx₀ ha
    exact ⟨i, hi, q, by rw [h1, h2]; exact hqa, hpq⟩
  have hp : 0 ≤ cornerPerimeter X := Finset.sum_nonneg fun a _ => norm_nonneg _
  have h := (MeasureTheory.measure_mono hsub).trans (volume_walkTube_le (hullWalk X x₀) hw X.card)
  rw [walkLength_hullWalk hX h3 hx₀] at h
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
theorem planeArea_hullCollar_le_diam {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {w : ℝ}
    (hw : 0 ≤ w) :
    planeArea {p | ∃ q ∈ frontier (convexHull ℝ (X : Set R2d)), dist p q ≤ w} ≤
      2 * w * (Real.pi * Metric.diam (X : Set R2d)) + Real.pi * w ^ 2 := by
  have h1 := planeArea_hullCollar_le hX h3 hw
  have h2 := cornerPerimeter_le_pi_mul_diam hX h3
  nlinarith
end Erdos99Lean
end

section -- Erdos99Lean.TruncCells
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem dist_sq_segment_ge {a b x q : R2d} (hab : dist a b ≤ 1) (ha : 1 ≤ dist x a) (hb : 1 ≤ dist x b)
    (hq : q ∈ segment ℝ a b) : 3 / 4 ≤ dist x q ^ 2 := by
  rw [segment_eq_image'] at hq
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hq
  have hA : 1 ≤ dist x a ^ 2 := by nlinarith
  have hB : 1 ≤ dist x b ^ 2 := by nlinarith
  have hC : dist a b ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := a) (y := b)]
  rw [Erdos99.dist_sq_coord] at hA hB hC ⊢
  have e0 : (a + t • (b - a)) 0 = a 0 + t * (b 0 - a 0) := by simp
  have e1 : (a + t • (b - a)) 1 = a 1 + t * (b 1 - a 1) := by simp
  rw [e0, e1]
  have hid : (x 0 - (a 0 + t * (b 0 - a 0))) ^ 2 + (x 1 - (a 1 + t * (b 1 - a 1))) ^ 2 =
      (1 - t) * ((x 0 - a 0) ^ 2 + (x 1 - a 1) ^ 2) + t * ((x 0 - b 0) ^ 2 + (x 1 - b 1) ^ 2) -
        t * (1 - t) * ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) := by ring
  rw [hid]
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hA), mul_nonneg ht0 (sub_nonneg.2 hB),
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (sub_nonneg.2 hC), sq_nonneg (t - 1 / 2)]
theorem sqrt3_half_le_dist_segment {a b x q : R2d} (hab : dist a b ≤ 1) (ha : 1 ≤ dist x a)
    (hb : 1 ≤ dist x b) (hq : q ∈ segment ℝ a b) : Real.sqrt 3 / 2 ≤ dist x q := by
  have h := dist_sq_segment_ge hab ha hb hq
  have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  nlinarith [Real.sqrt_nonneg 3, dist_nonneg (x := x) (y := q)]
theorem voronoiCell_subset_ball (X : Finset R2d) (p : R2d) :
    E99.DensityBound.voronoiCell X p ⊆ Metric.ball p (Real.sqrt 3 / 2) := by
  intro z hz
  have h1 : dist z p ^ 2 < 1 / 3 := hz.1
  have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  rw [Metric.mem_ball]
  nlinarith [Real.sqrt_nonneg 3, dist_nonneg (x := z) (y := p)]
theorem voronoiCell_disjoint (X : Finset R2d) {p q : R2d} (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q) :
    Disjoint (E99.DensityBound.voronoiCell X p) (E99.DensityBound.voronoiCell X q) := by
  rw [Set.disjoint_left]
  intro z hzp hzq
  have a := hzp.2 q hq (Ne.symm hpq)
  have b := hzq.2 p hp hpq
  linarith
theorem card_mul_le_volume {X Y : Finset R2d} (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) (hYX : Y ⊆ X)
    {R : Set R2d} (hR : ∀ y ∈ Y, E99.DensityBound.voronoiCell X y ⊆ R) :
    ENNReal.ofReal ((Y.card : ℝ) * (Real.sqrt 3 / 2)) ≤ MeasureTheory.volume R := by
  have hdisj : (Y : Set R2d).PairwiseDisjoint (E99.DensityBound.voronoiCell X) := by
    intro p hp q hq hpq
    exact voronoiCell_disjoint X (hYX hp) (hYX hq) hpq
  have hsum := MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume) hdisj
    (fun p _ => E99.DensityBound.measurableSet_voronoiCell X p)
  have hcard : Y.card • ENNReal.ofReal (Real.sqrt 3 / 2) ≤
      ∑ p ∈ Y, MeasureTheory.volume (E99.DensityBound.voronoiCell X p) :=
    Finset.card_nsmul_le_sum _ _ _ fun p hp => E99.DensityBound.volume_voronoiCell_ge hX (hYX hp)
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcard
  calc ENNReal.ofReal ((Y.card : ℝ) * (Real.sqrt 3 / 2))
      ≤ ∑ p ∈ Y, MeasureTheory.volume (E99.DensityBound.voronoiCell X p) := hcard
    _ = MeasureTheory.volume (⋃ p ∈ Y, E99.DensityBound.voronoiCell X p) := hsum.symm
    _ ≤ MeasureTheory.volume R := MeasureTheory.measure_mono (Set.iUnion₂_subset fun p hp => hR p hp)
theorem ball_subset_compl_drawing {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {x : R2d} (hx : x ∈ rattlers A) :
    Erdos99.toC '' Metric.ball x (Real.sqrt 3 / 2) ⊆
      (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ := by
  have hxA : x ∈ A := (Finset.mem_sdiff.1 hx).1
  have hxC : x ∉ core A := (Finset.mem_sdiff.1 hx).2
  have hs3 : Real.sqrt 3 / 2 < 1 := by
    have : Real.sqrt 3 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hcore : ∀ v ∈ core A, v ∈ A := fun v hv => (Finset.mem_filter.1 hv).1
  rintro _ ⟨z, hz, rfl⟩
  rw [Set.mem_compl_iff]
  intro hdraw
  unfold EstablishedExternalResults.drawing at hdraw
  rw [Metric.mem_ball] at hz
  rcases hdraw with hv | he
  ·
    obtain ⟨v, hvC, hvz⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    have hvz' : v = z := Erdos99.toC.injective hvz
    subst hvz'
    have hvx : v ≠ x := fun h => hxC (h ▸ hvC)
    have := hsep v (hcore v hvC) x hxA hvx
    linarith
  ·
    obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 he
    have he' := Finset.mem_filter.1 he
    induction e using Sym2.ind with
    | h a' b' =>
      obtain ⟨ha', hb'⟩ := Finset.mk_mem_sym2_iff.1 he'.1
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
      have hlen : dist a b = 1 := by
        have h1 : EstablishedExternalResults.edgeLen s(Erdos99.toC a, Erdos99.toC b) = 1 := he'.2
        rw [EstablishedExternalResults.edgeLen_mk, LinearIsometryEquiv.dist_map] at h1
        exact h1
      have hzs : z ∈ segment ℝ a b := by
        have h1 : Erdos99.toC z ∈ segment ℝ (Erdos99.toC a) (Erdos99.toC b) := hze
        rw [segment_eq_image'] at h1 ⊢
        obtain ⟨θ, hθ, hθz⟩ := h1
        refine ⟨θ, hθ, Erdos99.toC.injective ?_⟩
        rw [← hθz, map_add, map_smul, map_sub]
      have hxa : x ≠ a := fun h => hxC (h ▸ ha)
      have hxb : x ≠ b := fun h => hxC (h ▸ hb)
      have h1 := hsep x hxA a (hcore a ha) hxa
      have h2 := hsep x hxA b (hcore b hb) hxb
      have := sqrt3_half_le_dist_segment hlen.le h1 h2 hzs
      rw [dist_comm] at hz
      linarith
theorem ball_subset_face {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {x : R2d} (hx : x ∈ rattlers A) {F : Set ℂ} (hF : F ∈ coreFaces A) (hxF : Erdos99.toC x ∈ F) :
    Erdos99.toC '' Metric.ball x (Real.sqrt 3 / 2) ⊆ F := by
  set D := EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A))
  obtain ⟨y, -, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hF
  rw [connectedComponentIn_eq hxF]
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  apply IsPreconnected.subset_connectedComponentIn
  · exact ((convex_ball x _).isPreconnected).image _ Erdos99.toC.continuous.continuousOn
  · exact ⟨x, Metric.mem_ball_self hpos, rfl⟩
  · exact ball_subset_compl_drawing hsep hx
theorem voronoiCell_subset_face {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {x : R2d} (hx : x ∈ rattlers A) {F : Set ℂ} (hF : F ∈ coreFaces A) (hxF : Erdos99.toC x ∈ F) :
    Erdos99.toC '' E99.DensityBound.voronoiCell A x ⊆ F :=
  (Set.image_mono (voronoiCell_subset_ball A x)).trans (ball_subset_face hsep hx hF hxF)
end Erdos99Lean
end

section -- E99Hoop.Slim.W4.PosQF
namespace E99Hoop.Slim.W4.Q
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL)
open E99Hoop.Slim.S02.Lev
open E99Hoop.Slim.W4.H E99Hoop.Slim.W4.E
def cQ8 : List SI := [
  SI.mk false 4538422767885193812270626564109724026517487691114131698220230237295910456967710912230657029013537638350501,
  SI.mk false 4538422767885193812270626564109724026517487691114131698220230237295910456967710912230657029013537638350501,
  SI.mk true 635306783259428472849745794771944752596075948794368062192494290499430270638721912962191210119108914935142660425284625422086037598708317913633979626154210063921900215185946068406328085955700273931105406517595,
  SI.mk false 635306783259428472849745794771944752596075948794368062192494290499430270638721912962191210119108914935142660425285028054978235141552863307084111526009963049554653789463107921074948940398910083267991554784933,
  SI.mk true 55279492912951521473423019890537617797592384717843688409718346489660093060659322088515838206733218337357486238683039522980911266833222016710077193745179282310574233814762576633480163973589336411,
  SI.mk false 55279492912951521473423019890537617797592384717843688409718346489660093060659322088515829129887682567126968097104845988146236865766637278354476293498885385984042740375960817303837462585409568421,
  SI.mk false 635306783259406903733505631442937443205383447608903931432935896947472060397653674267302035736967701959420284890219199151014459839651348569158037269835250532582041106901306340353098286500998980361356700581541,
  SI.mk true 635306783259406903733505631442937443205383447608903931432935896947472060397653674267302035736967701959420284890220345747639639547047213036296048396672783197486244568309017449822967947001949930954159592276315]
def cQ (w : PairCert.Wave) : SI := nthL (SI.mk false 0) cQ8 (Nat.add (Nat.mul 2 w.q) (@Bool.rec (fun _ => Nat) 0 1 w.up))
def txQ (par : Nat) (f : Nat → Nat) (h : PairCert.Wave → SI) (g : List PairCert.Wave) (st : Nat) : List Tx :=
  @List.rec PairCert.Wave (fun _ => Nat → List Tx) (fun _ => List.nil)
    (fun w _ ih i => @Bool.rec (fun _ => List Tx) (ih (Nat.succ i)) (List.cons (Tx.mk (f i) (h w)) (ih (Nat.succ i))) (Nat.beq (Nat.mod w.q 2) par)) g st
structure Cq where
  lo : Nat
  mi : Nat
  hi : Nat
  kp : Nat
  kn : Nat
  jp : Nat
  jn : Nat
  rd : Nat
def cqOf (n : Nat) : Cq :=
  (fun r s e : Nat =>
    { lo := Nat.mul (Nat.sub (Nat.shiftLeft 1 378) 1) r
      mi := Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 336) 1) 42) r
      hi := Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 336) 1) 378) r
      kp := Nat.mul (Nat.add (Nat.shiftLeft s 42) e) r
      kn := Nat.mul (Nat.shiftLeft s 378) r
      jp := Nat.mul (Nat.add (Nat.shiftLeft s 378) e) r
      jn := Nat.mul (Nat.shiftLeft s 42) r
      rd := Nat.mul (Nat.mul 65536 (repS 42 24)) r }) (repR n n) (Nat.mul 2199023255552 (repS 42 8)) (Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 7)) 714)
section
variable (E : Ce) (Q : Cq) (C : Cm)
def rowQ (Z par e : Nat) (g : List PairCert.Wave) (st : Nat) : Nat :=
  accX (txQ par (fun i : Nat => digE E.m0 Z (Nat.add (Nat.mul 2 i) e)) cQ g st) (accX (txQ par (fun _ : Nat => E.bz) (fun w : PairCert.Wave => negS (cQ w)) g 0) E.a0)
def reQ (U W : Nat) : Nat :=
  (fun h : Nat => Nat.sub (Nat.add (Nat.add (Nat.add (Nat.land U Q.lo) (Nat.shiftLeft (Nat.land U Q.mi) 336)) h) Q.kp) (Nat.add (Nat.shiftRight h 336) Q.kn)) (Nat.land W Q.hi)
def imQ (U W : Nat) : Nat :=
  (fun h : Nat => Nat.sub (Nat.add (Nat.add (Nat.add (Nat.land W Q.lo) (Nat.shiftLeft (Nat.land W Q.mi) 336)) (Nat.shiftRight h 336)) Q.jp) (Nat.add h Q.jn)) (Nat.land U Q.hi)
def halfQ (b : Bool) (A B : Nat) : Nat := @Bool.rec (fun _ => Nat) (Nat.sub (Nat.add (Nat.add A B) Q.rd) C.tp) (Nat.sub (Nat.add (Nat.add A C.tp) Q.rd) B) b
def xOKQ (R R1 R2 R3 I1 I2 I3 : Nat) : Bool :=
  andB (ok2N C (Nat.add R (Nat.mul 32421 R2)) (Nat.add (Nat.mul 32421 R1) (Nat.mul 32421 R3)))
  (andB (ok2N C (Nat.sub R (Nat.mul 32421 R2)) (Nat.sub (Nat.mul 32421 I1) (Nat.mul 32421 I3)))
  (andB (ok4N C (Nat.add R (Nat.mul 29953 R2)) (Nat.add (Nat.mul 31798 R1) (Nat.mul 26957 R3)) (Nat.mul 12407 I2) (Nat.add (Nat.mul 6325 I1) (Nat.mul 18012 I3)))
  (andB (ok4N C (Nat.add R (Nat.mul 22925 R2)) (Nat.add (Nat.mul 29953 R1) (Nat.mul 12407 R3)) (Nat.mul 22925 I2) (Nat.add (Nat.mul 12407 I1) (Nat.mul 29953 I3)))
  (andB (ok4N C (Nat.add R (Nat.mul 12407 R2)) (Nat.sub (Nat.mul 26957 R1) (Nat.mul 6325 R3)) (Nat.mul 29953 I2) (Nat.add (Nat.mul 18012 I1) (Nat.mul 31798 I3)))
  (andB (ok4N C R (Nat.sub (Nat.mul 22925 R1) (Nat.mul 22925 R3)) (Nat.mul 32421 I2) (Nat.add (Nat.mul 22925 I1) (Nat.mul 22925 I3)))
  (andB (ok4N C (Nat.sub R (Nat.mul 12407 R2)) (Nat.sub (Nat.mul 18012 R1) (Nat.mul 31798 R3)) (Nat.mul 29953 I2) (Nat.add (Nat.mul 26957 I1) (Nat.mul 6325 I3)))
  (andB (ok4N C (Nat.sub R (Nat.mul 22925 R2)) (Nat.sub (Nat.mul 12407 R1) (Nat.mul 29953 R3)) (Nat.mul 22925 I2) (Nat.sub (Nat.mul 29953 I1) (Nat.mul 12407 I3)))
  (ok4N C (Nat.sub R (Nat.mul 29953 R2)) (Nat.sub (Nat.mul 6325 R1) (Nat.mul 18012 R3)) (Nat.mul 12407 I2) (Nat.sub (Nat.mul 31798 I1) (Nat.mul 26957 I3))))))))))
end
def c0Q (a θ : Nat) : Nat := Nat.shiftRight (Nat.sub (Nat.add 288230386833489920 (Nat.mul 32421 a)) θ) 17
def rowsQ (gs : List (List PairCert.Wave)) : Bool :=
  andB (andB (Nat.beq (lenL gs) 5) (andB (Nat.beq (lenL (nthL List.nil gs 4)) 0)
      (Nat.ble (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (Nat.add (lenL (nthL List.nil gs 2)) (lenL (nthL List.nil gs 3)))) 15)))
    (allL (fun p : Nat => andB (andB (Nat.ble (lenL (nthL List.nil gs p)) 8) (allL (fun w : PairCert.Wave => Nat.ble w.q 3) (nthL List.nil gs p)))
      (allL (fun y : Nat => Nat.ble (sumL (mapL (fun w : PairCert.Wave => nthL 0 [32421, 38123, 42360, 44969, 45850, 44969, 42360, 38123] (Nat.mod (Nat.mul w.q y) 8)) (nthL List.nil gs p))) 262143) (iota 0 32))) (iota 0 4))
def posQ (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool :=
  (fun (E : Ce) (Q : Cq) (D : Cm) (c0 s1 s2 s3 : Nat) =>
    (fun (re im : Nat → Nat → Nat → Nat) =>
      (fun (r i : Bool → Nat → Nat → Nat → Nat) =>
        andB (andB (Nat.ble 1374389534720 c0) (Nat.ble c0 3023656976384))
          (allL (fun b : Bool => xOKQ D (Nat.add (Nat.mul 32421 (r b 64 0 0)) (Nat.mul c0 D.on)) (r b 4 1 s1) (r b 16 2 s2) (r b 1 3 s3) (i b 4 1 s1) (i b 16 2 s2) (i b 1 3 s3))
            (List.cons false (List.cons true List.nil))))
        (fun b g p st => cutE E D g (halfQ Q D b (re 0 p st) (re 1 p st))) (fun b g p st => cutE E D g (halfQ Q D b (im 0 p st) (im 1 p st))))
      (fun par p st => reQ Q (rowQ E Z par 0 (nthL List.nil gs p) st) (rowQ E Z par 1 (nthL List.nil gs p) st))
      (fun par p st => imQ Q (rowQ E Z par 0 (nthL List.nil gs p) st) (rowQ E Z par 1 (nthL List.nil gs p) st)))
    (ceOf n) (cqOf n) (cmD n) (c0Q a θ) (lenL (nthL List.nil gs 0)) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)))
    (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)))
def posGQ (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool := posQ n gs (convD n Z) a θ
end E99Hoop.Slim.W4.Q
end

section -- E99Hoop.Slim.W4.ConvG
namespace E99Hoop.Slim.W4
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0 part kwOf wd waveAt2)
open E99Hoop.Slim.S02.Lev
set_option maxRecDepth 100000 in
def swp (p w b : ℕ) : ℕ × ℕ :=
  if (!(Nat.ble p (w % (2 * p))) && Nat.ble p (b % (2 * p))) = true then (w + p, b - p)
  else if (Nat.ble p (w % (2 * p)) && !(Nat.ble p (b % (2 * p)))) = true then (w - p, b + p) else (w, b)
set_option maxRecDepth 100000 in
theorem swp_fin : ∀ p ∈ [1, 2, 4, 8], ∀ w < 16, ∀ b < 16, ((swp p w b).1 < 16 ∧ (swp p w b).2 < 16) ∧
    ((!(Nat.ble p (w % (2 * p))) && Nat.ble p (b % (2 * p))) = true → w + p < 16 ∧ p ≤ b ∧ (Nat.ble p ((w + p) % (2 * p)) && !(Nat.ble p ((b - p) % (2 * p)))) = true) ∧
    ((Nat.ble p (w % (2 * p)) && !(Nat.ble p (b % (2 * p)))) = true → p ≤ w ∧ b + p < 16 ∧ (!(Nat.ble p ((w - p) % (2 * p))) && Nat.ble p ((b + p) % (2 * p))) = true) := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem swp_all : ∀ w < 16, ∀ b < 16, swp 1 (swp 2 (swp 4 (swp 8 w b).1 (swp 8 w b).2).1 (swp 4 (swp 8 w b).1 (swp 8 w b).2).2).1
    (swp 2 (swp 4 (swp 8 w b).1 (swp 8 w b).2).1 (swp 4 (swp 8 w b).1 (swp 8 w b).2).2).2 = (b, w) := by decide +kernel
set_option maxRecDepth 100000 in
theorem wB_eq {n p w r : ℕ} (hn : 0 < n) (hr : r < n) : wB n p (w * n + r) = Nat.ble p (w % (2 * p)) := by
  have e : (w * n + r) % (2 * (n * p)) = r + n * (w % (2 * p)) := by
    rw [show 2 * (n * p) = n * (2 * p) by ring, Nat.mod_mul, show w * n + r = r + n * w by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt hr, zero_add]
  unfold wB
  rw [e]
  generalize w % (2 * p) = v
  rcases Nat.lt_or_ge v p with h | h
  · have h1 : n * (v + 1) ≤ n * p := Nat.mul_le_mul_left n h
    have h2 : n * (v + 1) = n * v + n := by ring
    have h3 : ¬ n * p ≤ r + n * v := by omega
    have h4 : ¬ p ≤ v := by omega
    rw [Bool.eq_false_iff.2 fun h' => h3 (Nat.le_of_ble_eq_true h'), Bool.eq_false_iff.2 fun h' => h4 (Nat.le_of_ble_eq_true h')]
  · have h1 : n * p ≤ n * v := Nat.mul_le_mul_left n h
    rw [Nat.ble_eq_true_of_le (by omega : n * p ≤ r + n * v), Nat.ble_eq_true_of_le h]
variable {m : ℕ}
set_option maxRecDepth 100000 in
theorem bB_eq {p w a b : ℕ} (hp : p = 1 ∨ p = 2 ∨ p = 4 ∨ p = 8) : bB p (w * (16 * m) + 16 * a + b) = Nat.ble p (b % (2 * p)) := by
  have e : w * (16 * m) + 16 * a + b = 16 * (w * m + a) + b := by ring
  unfold bB
  rw [e]
  generalize w * m + a = K
  have h : (16 * K + b) % (2 * p) = b % (2 * p) := by rcases hp with rfl | rfl | rfl | rfl <;> omega
  rw [h]
set_option maxRecDepth 100000 in
theorem up_eq {p w a b : ℕ} (hp : p = 1 ∨ p = 2 ∨ p = 4 ∨ p = 8) (ha : a < m) (hb : b < 16) :
    upB (16 * m) p (w * (16 * m) + 16 * a + b) = (!(Nat.ble p (w % (2 * p))) && Nat.ble p (b % (2 * p))) := by
  unfold upB
  rw [bB_eq hp, show w * (16 * m) + 16 * a + b = w * (16 * m) + (16 * a + b) by ring, wB_eq (by omega) (by omega)]
set_option maxRecDepth 100000 in
theorem dn_eq {p w a b : ℕ} (hp : p = 1 ∨ p = 2 ∨ p = 4 ∨ p = 8) (ha : a < m) (hb : b < 16) :
    dnB (16 * m) p (w * (16 * m) + 16 * a + b) = (Nat.ble p (w % (2 * p)) && !(Nat.ble p (b % (2 * p)))) := by
  unfold dnB
  rw [bB_eq hp, show w * (16 * m) + 16 * a + b = w * (16 * m) + (16 * a + b) by ring, wB_eq (by omega) (by omega)]
set_option maxRecDepth 100000 in
theorem up_arith (hm : 0 < m) {p w a b : ℕ} (h : p ≤ b) : w * (16 * m) + 16 * a + b + p * (16 * m - 1) = (w + p) * (16 * m) + 16 * a + (b - p) := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : p * (16 * m - 1) = p * (16 * m) - p := by rw [Nat.mul_sub, mul_one]
  have h2 : p ≤ p * (16 * m) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : (w + p) * (16 * m) = w * (16 * m) + p * (16 * m) := by ring
  rw [h1, h3]
  omega
set_option maxRecDepth 100000 in
theorem dn_arith (hm : 0 < m) {p w a b : ℕ} (h : p ≤ w) :
    p * (16 * m - 1) ≤ w * (16 * m) + 16 * a + b ∧ w * (16 * m) + 16 * a + b - p * (16 * m - 1) = (w - p) * (16 * m) + 16 * a + (b + p) := by
  obtain ⟨w', rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : p * (16 * m - 1) = p * (16 * m) - p := by rw [Nat.mul_sub, mul_one]
  have h2 : p ≤ p * (16 * m) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : (p + w') * (16 * m) = p * (16 * m) + w' * (16 * m) := by ring
  rw [h1, h3, Nat.add_sub_cancel_left]
  constructor <;> omega
set_option maxRecDepth 100000 in
theorem lane_form {D : ℕ} (hD : D < 16 * (16 * m)) : ∃ w a b : ℕ, D = w * (16 * m) + 16 * a + b ∧ w < 16 ∧ a < m ∧ b < 16 := by
  have h1 := Nat.div_add_mod D (16 * m)
  have h2 : D % (16 * m) < 16 * m := Nat.mod_lt _ (by omega)
  have h3 : D / (16 * m) < 16 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hD)
  generalize D / (16 * m) = w at *
  generalize D % (16 * m) = r at *
  refine ⟨w, r / 16, r % 16, ?_, h3, by omega, by omega⟩
  rw [mul_comm w (16 * m)]
  omega
set_option maxRecDepth 100000 in
theorem swOK_of (hm : 0 < m) {p : ℕ} (hp : p = 1 ∨ p = 2 ∨ p = 4 ∨ p = 8) : SwOK (16 * m) p := by
  have hp' : p ∈ [1, 2, 4, 8] := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  constructor
  · intro D hD hu
    obtain ⟨w, a, b, rfl, hw, ha, hb⟩ := lane_form hD
    rw [up_eq hp ha hb] at hu
    obtain ⟨h1, h2, h3⟩ := (swp_fin p hp' w hw b hb).2.1 hu
    rw [up_arith hm h2, dn_eq hp ha (by omega : b - p < 16)]
    have h4 : (w + p) * (16 * m) ≤ 15 * (16 * m) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨by omega, h3⟩
  · intro D hD hu
    obtain ⟨w, a, b, rfl, hw, ha, hb⟩ := lane_form hD
    rw [dn_eq hp ha hb] at hu
    obtain ⟨h1, h2, h3⟩ := (swp_fin p hp' w hw b hb).2.2 hu
    have h4 := dn_arith hm (a := a) (b := b) h1
    rw [h4.2, up_eq hp ha h2]
    exact ⟨h4.1, h3⟩
set_option maxRecDepth 100000 in
theorem srcB_eq (hm : 0 < m) {p w a b : ℕ} (hp : p = 1 ∨ p = 2 ∨ p = 4 ∨ p = 8) (hw : w < 16) (ha : a < m) (hb : b < 16) :
    srcB (16 * m) p (w * (16 * m) + 16 * a + b) = (swp p w b).1 * (16 * m) + 16 * a + (swp p w b).2 := by
  have hp' : p ∈ [1, 2, 4, 8] := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  have F := (swp_fin p hp' w hw b hb).2
  unfold srcB swp
  rw [up_eq hp ha hb, dn_eq hp ha hb]
  split_ifs with h1 h2
  · exact up_arith hm (F.1 h1).2.1
  · exact (dn_arith hm (F.2 h2).1).2
  · rfl
set_option maxRecDepth 100000 in
theorem srcA (hm : 0 < m) {w a b : ℕ} (hw : w < 16) (ha : a < m) (hb : b < 16) :
    srcB (16 * m) 1 (srcB (16 * m) 2 (srcB (16 * m) 4 (srcB (16 * m) 8 (w * (16 * m) + 16 * a + b)))) = b * (16 * m) + 16 * a + w := by
  have b8 := (swp_fin 8 (by decide) w hw b hb).1
  have b4 := (swp_fin 4 (by decide) _ b8.1 _ b8.2).1
  have b2 := (swp_fin 2 (by decide) _ b4.1 _ b4.2).1
  rw [srcB_eq hm (by norm_num) hw ha hb, srcB_eq hm (by norm_num) b8.1 ha b8.2, srcB_eq hm (by norm_num) b4.1 ha b4.2, srcB_eq hm (by norm_num) b2.1 ha b2.2]
  simp only [swp_all w hw b hb]
set_option maxRecDepth 100000 in
def g0F (N : ℕ) (f : ℕ → ℤ) (D : ℕ) : ℤ := if D < N then f D + 2 ^ 32 * f (N + D) else 0
set_option maxRecDepth 100000 in
theorem fold_pack {n Z : ℕ} {f : ℕ → ℤ} (h : IsPack 64 (15 * n + 15 * n) Z f) (h0 : ∀ D < 15 * n + 15 * n, 0 ≤ f D) (h1 : ∀ D < 15 * n + 15 * n, f D < 2 ^ 64) :
    IsPack 64 (16 * n) (foldG n Z) (g0F (15 * n) f) := by
  have e : foldG n Z = (Z &&& (2 ^ (64 * (15 * n)) - 1)) + 2 ^ 32 * (Z >>> (64 * (15 * n))) := by
    show (Z &&& ((1 <<< (960 * n)) - 1)) + ((Z >>> (960 * n)) <<< 32) = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, show 64 * (15 * n) = 960 * n by ring, mul_comm (2 ^ 32)]
  rw [e]
  have a := h.take h0 h1 (Nat.le_add_right _ _)
  have b := h.drop h0 h1 (15 * n)
  rw [Nat.add_sub_cancel_left] at b
  refine ((a.add (b.smul (2 ^ 32))).pad (by omega : 15 * n ≤ 16 * n)).congr fun D _ => ?_
  simp only [g0F, Nat.cast_pow, Nat.cast_ofNat]
set_option maxRecDepth 100000 in
theorem g0F_bd {N : ℕ} {f : ℕ → ℤ} (h0 : ∀ D < N + N, 0 ≤ f D) (h1 : ∀ D < N + N, f D < 2 ^ 23) (D : ℕ) : 0 ≤ g0F N f D ∧ g0F N f D < 2 ^ 64 := by
  unfold g0F
  split_ifs with h
  · have a0 := h0 D (by omega); have a1 := h1 D (by omega); have b0 := h0 (N + D) (by omega); have b1 := h1 (N + D) (by omega)
    norm_num at *
    constructor <;> linarith
  · norm_num
set_option maxRecDepth 100000 in
theorem convG_pack (hm : 0 < m) {Z : ℕ} {f : ℕ → ℤ} (h : IsPack 64 (15 * (16 * m) + 15 * (16 * m)) Z f) (h0 : ∀ D < 15 * (16 * m) + 15 * (16 * m), 0 ≤ f D)
    (h1 : ∀ D < 15 * (16 * m) + 15 * (16 * m), f D < 2 ^ 23) :
    IsPack 64 (16 * (16 * m)) (convG (16 * m) Z) fun D => g0F (15 * (16 * m)) f (srcB (16 * m) 1 (srcB (16 * m) 2 (srcB (16 * m) 4 (srcB (16 * m) 8 D)))) := by
  have hb := g0F_bd h0 h1
  have hn : 0 < 16 * m := by omega
  have a := fold_pack h h0 fun D hD => (h1 D hD).trans (by norm_num)
  have a1 := swap1_pack (n := 16 * m) (p := 1) (c := 8) (c' := 8 * (16 * m)) (by norm_num) hn (by ring) (by ring) (swOK_of hm (by norm_num)) a (fun D _ => (hb D).1) (fun D _ => (hb D).2)
  have a2 := swap1_pack (n := 16 * m) (p := 2) (c := 4) (c' := 4 * (16 * m)) (by norm_num) hn (by ring) (by ring) (swOK_of hm (by norm_num)) a1 (fun D _ => (hb _).1) (fun D _ => (hb _).2)
  have a4 := swap1_pack (n := 16 * m) (p := 4) (c := 2) (c' := 2 * (16 * m)) (by norm_num) hn (by ring) (by ring) (swOK_of hm (by norm_num)) a2 (fun D _ => (hb _).1) (fun D _ => (hb _).2)
  exact swap1_pack (n := 16 * m) (p := 8) (c := 1) (c' := 16 * m) (by norm_num) hn (by ring) (by ring) (swOK_of hm (by norm_num)) a4 (fun D _ => (hb _).1) (fun D _ => (hb _).2)
set_option maxRecDepth 100000 in
theorem split2 {N x : ℕ} {lo hi : ℕ → ℤ} (h : IsPack 64 N x fun D => lo D + 2 ^ 32 * hi D) : IsPack 32 (2 * N) x fun i => if i % 2 = 0 then lo (i / 2) else hi (i / 2) := by
  unfold IsPack at h ⊢
  rw [h]
  clear h
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    beta_reduce
    rw [if_pos (by omega : 2 * N % 2 = 0), if_neg (by omega : ¬ (2 * N + 1) % 2 = 0), show 2 * N / 2 = N by omega, show (2 * N + 1) / 2 = N by omega,
      show 64 * N = 32 * (2 * N) by ring, show 32 * (2 * N + 1) = 32 * (2 * N) + 32 by ring, pow_add]
    ring
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem posGL_sound (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a θ : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (hF : P.F = 64) (h16 : 16 ∣ P.n) (h0 : 0 < P.n)
    (hl : l.H = 12 ∧ l.tt = 32312 ∧ l.bw = 22) (hg : rowsN groups = true) (hk : kwOf groups = 15) (hZ : ZHolds P l groups Z z) (h : posGL P.n groups Z a θ = true) :
    ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * a ≤ θ := by
  obtain ⟨m, hm⟩ := h16
  obtain ⟨hH, htt, hbw⟩ := hl
  have e24 : 2 * l.H = 24 := by rw [hH]
  obtain ⟨hP, hb⟩ := hZ
  rw [hF, hk, hm, hbw] at hP
  rw [hbw, hm] at hb
  rw [hm] at h h0
  intro x y j hx hy hj
  unfold Vz
  rw [e24] at hx hy ⊢
  rw [htt]
  rw [hm] at hj
  have hm0 : 0 < m := by omega
  clear hm hF hH htt hbw e24 l P
  have hn : 0 < 16 * m := h0
  obtain ⟨g0, g1, g2, g3, hgs, -, -⟩ := rowsN_iff hg
  have h5 : groups.length = 5 := by rw [hgs]; rfl
  obtain ⟨sl1, sl2, -⟩ := S03.slotStmt groups
  rw [hk] at sl1 sl2
  set f : ℕ → ℤ := wd groups (16 * m) fun im p i j => part im (z p i j) + 2 ^ 22 with hf
  have hP' : IsPack 64 (15 * (16 * m) + 15 * (16 * m)) Z f := by
    rw [show 15 * (16 * m) + 15 * (16 * m) = 2 * 15 * (16 * m) by ring]; exact hP
  have hfD : ∀ D, f D = part (decide (15 ≤ D / (16 * m))) (z (waveAt2 groups (D / (16 * m) % 15)).1 (waveAt2 groups (D / (16 * m) % 15)).2 (D % (16 * m))) + 2 ^ 22 := fun D => by
    rw [hf]; unfold wd; rw [hk]
  have hfb : ∀ D, 0 ≤ f D ∧ f D < 2 ^ 23 := fun D => by
    obtain ⟨c1, c2, -⟩ := sl2 (D / (16 * m) % 15) (Nat.mod_lt _ (by norm_num))
    have h1 := hb _ (h5 ▸ c1) _ c2 (D % (16 * m)) (Nat.mod_lt _ hn) (decide (15 ≤ D / (16 * m)))
    rw [hfD]
    constructor <;> linarith [h1.1, h1.2]
  have hfv : ∀ p < 5, ∀ i < waveNum groups p, ∀ t < 16 * m, f ((slot0 groups p + i) * (16 * m) + t) = (z p i t).1 + 2 ^ 22 ∧
      f (15 * (16 * m) + ((slot0 groups p + i) * (16 * m) + t)) = (z p i t).2 + 2 ^ 22 := fun p hp i hi t ht => by
    obtain ⟨c1, c2⟩ := sl1 p (by omega) i hi
    have d1 : ∀ s, (s * (16 * m) + t) / (16 * m) = s := fun s => by rw [mul_comm s, Nat.mul_add_div hn, Nat.div_eq_of_lt ht, add_zero]
    have d2 : ∀ s, (s * (16 * m) + t) % (16 * m) = t := fun s => by rw [mul_comm s, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    have e1 : (slot0 groups p + i) % 15 = slot0 groups p + i := Nat.mod_eq_of_lt c1
    have e2 : (15 + (slot0 groups p + i)) % 15 = slot0 groups p + i := by rw [Nat.add_mod_left]; exact e1
    constructor
    · rw [hfD, d1, d2, e1, c2, decide_eq_false (by omega)]; rfl
    · rw [show 15 * (16 * m) + ((slot0 groups p + i) * (16 * m) + t) = (15 + (slot0 groups p + i)) * (16 * m) + t by ring, hfD, d1, d2, e2, c2, decide_eq_true (by omega)]; rfl
  have hc := convG_pack hm0 hP' (fun D _ => (hfb D).1) (fun D _ => (hfb D).2)
  set S : ℕ → ℕ := fun D => srcB (16 * m) 1 (srcB (16 * m) 2 (srcB (16 * m) 4 (srcB (16 * m) 8 D))) with hS
  have hc2 := split2 (N := 16 * (16 * m)) (lo := fun D => if S D < 15 * (16 * m) then f (S D) else 0) (hi := fun D => if S D < 15 * (16 * m) then f (15 * (16 * m) + S D) else 0)
    (hc.congr fun D _ => by
      show g0F (15 * (16 * m)) f (S D) = _
      unfold g0F
      split_ifs
      · rfl
      · norm_num)
  rw [show 2 * (16 * (16 * m)) = 32 * (16 * m) by ring] at hc2
  set u : ℕ → ℤ := fun i => if i % 2 = 0 then (fun D => if S D < 15 * (16 * m) then f (S D) else 0) (i / 2) else (fun D => if S D < 15 * (16 * m) then f (15 * (16 * m) + S D) else 0) (i / 2) with hu
  have hub : ∀ i, 0 ≤ u i ∧ u i < 2 ^ 23 := fun i => by
    simp only [hu]
    split_ifs
    · exact hfb _
    · norm_num
    · exact hfb _
    · norm_num
  set π : ℕ → ℕ := fun j => 16 * (j % m) + j / m with hπ
  have hz : ∀ p < 5, ∀ i < waveNum groups p, ∀ j < 16 * m, u (32 * j + 2 * (slot0 groups p + i)) - 2 ^ 22 = (z p i (π j)).1 ∧ u (32 * j + (2 * (slot0 groups p + i) + 1)) - 2 ^ 22 = (z p i (π j)).2 := by
    intro p hp i hi j hj
    obtain ⟨c1, -⟩ := sl1 p (by omega) i hi
    have q1 : j / m < 16 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
    have q2 : j % m < m := Nat.mod_lt _ hm0
    have hπj : π j < 16 * m := by simp only [hπ]; omega
    have q3 : 16 * j + (slot0 groups p + i) = j / m * (16 * m) + 16 * (j % m) + (slot0 groups p + i) := by
      have := Nat.div_add_mod j m
      calc 16 * j + (slot0 groups p + i) = 16 * (m * (j / m) + j % m) + (slot0 groups p + i) := by rw [this]
        _ = _ := by ring
    have hSj : S (16 * j + (slot0 groups p + i)) = (slot0 groups p + i) * (16 * m) + π j := by
      simp only [hS]
      rw [q3, srcA hm0 q1 q2 (by omega)]
      simp only [hπ]; ring
    have hlt : (slot0 groups p + i) * (16 * m) + π j < 15 * (16 * m) := by
      have : (slot0 groups p + i) * (16 * m) ≤ 14 * (16 * m) := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨v1, v2⟩ := hfv p hp i hi (π j) hπj
    constructor
    · simp only [hu]
      rw [if_pos (by omega : (32 * j + 2 * (slot0 groups p + i)) % 2 = 0), show (32 * j + 2 * (slot0 groups p + i)) / 2 = 16 * j + (slot0 groups p + i) by omega, hSj, if_pos hlt, v1]
      ring
    · simp only [hu]
      rw [if_neg (by omega : ¬ (32 * j + (2 * (slot0 groups p + i) + 1)) % 2 = 0),
        show (32 * j + (2 * (slot0 groups p + i) + 1)) / 2 = 16 * j + (slot0 groups p + i) by omega, hSj, if_pos hlt, v2]
      ring
  have fin := posG_sound (d := fun k j => u (32 * j + k) - 2 ^ 22) (z := fun p i j => z p i (π j)) hn hg hc2 (fun i _ => (hub i).1) (fun i _ => (hub i).2) (fun k _ j _ => by ring) hz h
    x y (m * (j % 16) + j / 16) hx hy (by
      have h1 : j % 16 ≤ 15 := by omega
      have h2 : m * (j % 16) ≤ m * 15 := Nat.mul_le_mul_left _ h1
      omega)
  have hj' : π (m * (j % 16) + j / 16) = j := by
    have h1 : j / 16 < m := by omega
    simp only [hπ]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mul_add_div hm0, Nat.div_eq_of_lt h1]
    omega
  have e : Vint groups (ctN 32312 24) (snN 32312 24) (fun p i j => z p i (π j)) 1 x y (m * (j % 16) + j / 16) = Vint groups (ctN 32312 24) (snN 32312 24) z 1 x y (π (m * (j % 16) + j / 16)) := rfl
  rw [e, hj'] at fin
  exact fin
end E99Hoop.Slim.W4
end

section -- E99Hoop.Slim.W4.PackH
namespace E99Hoop.Slim.W4.H
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S02.Lev
variable {n Z : ℕ} {u : ℕ → ℤ} {d : ℕ → ℕ → ℤ} {T : List Tn}
set_option maxRecDepth 100000 in
theorem cm_m0 (n : ℕ) : (cmD n).m0 = (cmOf n).m0 := by
  show Nat.mul 4294967295 (repR n n) = Nat.mul 4294967295 (repS 1024 n)
  rw [repR_eq, repS_eq]
set_option maxRecDepth 100000 in
theorem cm_zb (n : ℕ) : (cmD n).zb = (cmOf n).zb := by
  show Nat.mul 4194304 (Nat.mul (repS 32 30) (repR n n)) = Nat.mul 4194304 (Nat.mul (repS 32 30) (repS 1024 n))
  rw [repR_eq, repS_eq, repS_eq]
set_option maxRecDepth 100000 in
theorem cm_on (n : ℕ) : (cmD n).on = (cmOf n).on := by
  show Nat.mul (repS 42 24) (repR n n) = Nat.mul (repS 42 24) (repS 1024 n)
  rw [repR_eq, repS_eq, repS_eq]
set_option maxRecDepth 100000 in
theorem cm_tp (n : ℕ) : (cmD n).tp = (cmOf n).tp := by
  show Nat.mul 2199023255552 (Nat.mul (repS 42 24) (repR n n)) = Nat.mul 2199023255552 (Nat.mul (repS 42 24) (repS 1024 n))
  rw [repR_eq, repS_eq, repS_eq]
set_option maxRecDepth 100000 in
theorem a0_val (n : ℕ) : ((cmD n).a0 : ℤ) = 2 ^ 1024 * (64 * 2 ^ (1024 * n) + (2 ^ 41 + 2 ^ 16) * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ))) := by
  have e : (cmD n).a0 = (64 * 2 ^ (1024 * n) + 2199023321088 * (rep 42 24 * rep 1024 n)) * 2 ^ 1024 := by
    show Nat.shiftLeft (Nat.add (Nat.mul 64 (Nat.shiftLeft 1 (Nat.mul 1024 n))) (Nat.mul 2199023321088 (Nat.mul (repS 42 24) (repR n n)))) 1024 = _
    rw [repR_eq, repS_eq]
    show ((64 * (1 <<< (1024 * n)) + 2199023321088 * (rep 42 24 * rep 1024 n)) <<< 1024 : ℕ) = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
  rw [e]
  generalize rep 42 24 = o
  generalize rep 1024 n = R
  generalize 1024 * n = m
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, mul_comm]
  norm_num
set_option maxRecDepth 100000 in
theorem a0_ge (n : ℕ) : 32 * (2 ^ 1024 * (2 ^ 1005 * rep 1024 n)) ≤ (cmD n).a0 := by
  have h1 := rep1024 n
  have hRp : (0 : ℤ) ≤ (rep 1024 n : ℕ) := Int.natCast_nonneg _
  have hop : (0 : ℤ) ≤ (rep 42 24 : ℕ) := Int.natCast_nonneg _
  have h2 := a0_val n
  have key : ((32 * (2 ^ 1024 * (2 ^ 1005 * rep 1024 n)) : ℕ) : ℤ) ≤ ((cmD n).a0 : ℤ) := by
    rw [h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    clear h2
    generalize ((rep 1024 n : ℕ) : ℤ) = R at *
    generalize ((rep 42 24 : ℕ) : ℤ) = o at *
    generalize (2 : ℤ) ^ (1024 * n) = U at *
    have h3 : (0 : ℤ) ≤ (2 ^ 41 + 2 ^ 16) * (o * R) := mul_nonneg (by norm_num) (mul_nonneg hop hRp)
    have h4 : (32 * 2 ^ 1005 : ℤ) ≤ 64 * (2 ^ 1024 - 1) := by
      have hp : (2 : ℤ) ^ 1005 * 2 ≤ 2 ^ 1024 := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      have hpos : (1 : ℤ) ≤ 2 ^ 1005 := one_le_pow₀ (by norm_num)
      have hsub : (2 : ℤ) ^ 1005 ≤ 2 ^ 1024 - 1 :=
        le_sub_iff_add_le.2 (((add_le_add (le_refl _) hpos).trans_eq (mul_two _).symm).trans hp)
      have h0 : (0 : ℤ) ≤ 2 ^ 1024 - 1 := (zero_le_one.trans hpos).trans hsub
      exact (mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℤ) ≤ 32)).trans
        (mul_le_mul_of_nonneg_right (by norm_num : (32 : ℤ) ≤ 64) h0)
    have h5 : (32 * 2 ^ 1005 : ℤ) * R ≤ 64 * (2 ^ 1024 - 1) * R := mul_le_mul_of_nonneg_right h4 hRp
    have h6 : 64 * ((2 : ℤ) ^ 1024 - 1) * R = 64 * (U - 1) := by rw [← h1]; ring
    have h7 : (32 * 2 ^ 1005 : ℤ) * R ≤ 64 * U + (2 ^ 41 + 2 ^ 16) * (o * R) :=
      (h5.trans_eq h6).trans (by linarith only [h3])
    calc 32 * ((2 : ℤ) ^ 1024 * (2 ^ 1005 * R)) = 2 ^ 1024 * (32 * 2 ^ 1005 * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (pow_nonneg (by norm_num) _)
  exact_mod_cast key
set_option maxRecDepth 100000 in
theorem row_acc (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23) (hT : T.length ≤ 16) (hk : ∀ t ∈ T, t.k < 30)
    (hq : ∀ t ∈ T, t.q < 4) : ((rowN (cmD n) Z T : ℕ) : ℤ) = ((cmD n).a0 : ℤ) + (((T.map flipT).map (teN (cmOf n).m0)).map (fun t => ((Nat.land (cmOf n).zb t.m : ℕ) : ℤ) * t.c.z)).sum +
      ((T.map (teN (cmOf n).m0)).map (fun t => ((Nat.land Z t.m : ℕ) : ℤ) * t.c.z)).sum := by
  have hzb := zb_pack hn
  have hzb0 : ∀ i < 32 * n, (0 : ℤ) ≤ (if i % 32 < 30 then 2 ^ 22 else 0) := fun i _ => by split_ifs <;> norm_num
  have hzb1 : ∀ i < 32 * n, (if i % 32 < 30 then (2 : ℤ) ^ 22 else 0) < 2 ^ 23 := fun i _ => by split_ifs <;> norm_num
  have l1 : ∀ t ∈ (T.map flipT).map (teN (cmOf n).m0), Nat.land (cmOf n).zb t.m * t.c.v ≤ 2 ^ 1024 * (2 ^ 1005 * rep 1024 n) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    exact te_leN hn hzb hzb0 hzb1 (t := flipT s') ((hk s' hs').trans (by norm_num)) (hq s' hs')
  have l2 : ∀ t ∈ T.map (teN (cmOf n).m0), Nat.land Z t.m * t.c.v ≤ 2 ^ 1024 * (2 ^ 1005 * rep 1024 n) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact te_leN hn hZ hu0 hu1 ((hk s hs).trans (by norm_num)) (hq s hs)
  have hB32 := a0_ge n
  have e : rowN (cmD n) Z T = accT Z (T.map (teN (cmOf n).m0)) (accT (cmOf n).zb ((T.map flipT).map (teN (cmOf n).m0)) (cmD n).a0) := by
    unfold rowN
    rw [cm_m0, cm_zb, mapL_eq, mapL_eq, mapL_eq]
  have n1 : ((T.map flipT).map (teN (cmOf n).m0)).length = T.length := by rw [List.length_map, List.length_map]
  have n2 : (T.map (teN (cmOf n).m0)).length = T.length := List.length_map _
  rw [e]
  generalize 2 ^ 1024 * (2 ^ 1005 * rep 1024 n) = B at l1 l2 hB32
  generalize (T.map flipT).map (teN (cmOf n).m0) = L1 at l1 n1 ⊢
  generalize T.map (teN (cmOf n).m0) = L2 at l2 n2 ⊢
  generalize (cmD n).a0 = a0 at hB32 ⊢
  have h16 : T.length * B ≤ 16 * B := Nat.mul_le_mul_right _ hT
  have h1 := accT_int (Z := (cmOf n).zb) (B := B) L1 a0 l1 (by rw [n1]; omega)
  have h1' := h1.2
  rw [n1] at h1'
  have h2 := accT_int (Z := Z) (B := B) L2 (accT (cmOf n).zb L1 a0) l2 (by
    rw [n2]
    generalize accT (cmOf n).zb L1 a0 = acc1 at h1' ⊢
    generalize T.length * B = TB at h1' h16 ⊢
    omega)
  rw [h2.1, h1.1]
set_option maxRecDepth 100000 in
theorem rowD_val (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) (hT : T.length ≤ 16) (hk : ∀ t ∈ T, t.k < 30) (hq : ∀ t ∈ T, t.q < 4) :
    ((rowN (cmD n) Z T : ℕ) : ℤ) = 2 ^ 1024 * (64 * 2 ^ (1024 * n) + pn n (fun j y => 2 ^ 41 + 2 ^ 16 + rvN d T j y)) := by
  have hc := pn_const n (2 ^ 41 + 2 ^ 16)
  have hsum : pn n (fun j y => (T.map fun t => -(2 ^ 22 * (fN t y).z)).sum) + pn n (fun j y => (T.map fun t => (d t.k j + 2 ^ 22) * (fN t y).z).sum) = pn n (rvN d T) := by
    rw [← pn_add]
    refine pn_congr fun j _ y _ => ?_
    rw [rvN, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    ring
  rw [row_acc hn hZ hu0 hu1 hT hk hq, a0_val, row_neg hn hk hq, row_pos hn hZ hu0 hu1 hd hk hq, list_mul_sum, list_mul_sum, pn_list, pn_list, pn_add, hc]
  generalize (2 : ℤ) ^ 1024 = Q
  linear_combination Q * hsum
set_option maxRecDepth 100000 in
theorem cut_blocks {n Y μ s : ℕ} (hs : s ≤ 1024) (hμ : μ < 2 ^ (1024 - s)) {B : ℕ → ℤ} (hY : IsPack 1024 n Y B) (h0 : ∀ j < n, 0 ≤ B j) (h1 : ∀ j < n, B j < 2 ^ 1024) :
    IsPack 1024 n ((Y >>> s) &&& (μ * rep 1024 n)) (fun j => (((B j).toNat >>> s &&& μ : ℕ) : ℤ)) := by
  have hμ' : μ < 2 ^ 1024 := hμ.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hN := natsum_pack 1024 n fun j => (B j).toNat >>> s &&& μ
  have e : (Y >>> s) &&& (μ * rep 1024 n) = ∑ i ∈ Finset.range n, ((B i).toNat >>> s &&& μ) * 2 ^ (1024 * i) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, natsum_bit (by norm_num) _ n (fun j _ => Nat.and_le_right.trans_lt hμ'),
      (const_pack (w := 1024) (by norm_num) n μ).testBit (by norm_num) (fun _ _ => Int.natCast_nonneg _) (fun _ _ => by exact_mod_cast hμ'), Nat.testBit_and,
      Nat.testBit_shiftRight, Int.toNat_natCast]
    by_cases hb : μ.testBit (i % 1024) = true
    · have hr : i % 1024 < 1024 - s := by
        by_contra hc
        rw [Nat.testBit_lt_two_pow (hμ.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))] at hb
        exact Bool.false_ne_true hb
      rw [hY.testBit (by norm_num) h0 h1, show (s + i) / 1024 = i / 1024 by omega, show (s + i) % 1024 = s + i % 1024 by omega, hb]
      simp only [Bool.and_true]
      generalize decide (i / 1024 < n) = p
      generalize (B (i / 1024)).toNat.testBit (s + i % 1024) = q
      cases p <;> cases q <;> rfl
    · have hb' : μ.testBit (i % 1024) = false := by simpa using hb
      rw [hb']; simp only [Bool.and_false]
  rw [e]
  exact hN
set_option maxRecDepth 100000 in
theorem cutD_val (hn : 0 < n) {g : ℕ} (hg : 1 ≤ g) {x : ℕ} {r : ℕ → ℕ → ℤ} (hr : ∀ j < n, ∀ y < 24, |r j y| ≤ 2 ^ 40)
    (hx : (x : ℤ) = 2 ^ 1024 * (64 * 2 ^ (1024 * n) + pn n (fun j y => 2 ^ 41 + 2 ^ 16 + r j y))) :
    ((cutD (cmD n) g x : ℕ) : ℤ) = g * 2 ^ (1024 * n) + pn n (fun j y => (r j y + 2 ^ 16) / 2 ^ 17) := by
  set e : ℕ → ℕ → ℤ := fun j y => 2 ^ 41 + 2 ^ 16 + r j y with he
  have he0 : ∀ j < n, ∀ y < 24, 0 ≤ e j y ∧ e j y < 2 ^ 42 := fun j hj y hy => by
    have := abs_le.1 (hr j hj y hy)
    simp only [he]
    constructor <;> linarith [this.1, this.2]
  set B : ℕ → ℤ := fun j => if j < n then pz 42 24 (e j) else 64 with hB
  have hb0 : ∀ j < n, 0 ≤ pz 42 24 (e j) := fun j hj => Finset.sum_nonneg fun y hy => mul_nonneg (he0 j hj y (Finset.mem_range.1 hy)).1 (by positivity)
  have hb1 : ∀ j < n, pz 42 24 (e j) < 2 ^ 1024 := fun j hj => by
    have h1 := abs_block fun y hy => abs_lt.2 ⟨by linarith [(he0 j hj y hy).1], (he0 j hj y hy).2⟩
    have h2 : (2 : ℤ) ^ 1008 ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact lt_of_le_of_lt ((abs_le.1 h1).2.trans (sub_le_sub_right h2 1)) (sub_lt_self _ zero_lt_one)
  have hB0 : ∀ j < n + 1, 0 ≤ B j := fun j hj => by
    by_cases h : j < n
    · simp only [hB, if_pos h]; exact hb0 j h
    · simp only [hB, if_neg h]; norm_num
  have hB1 : ∀ j < n + 1, B j < 2 ^ 1024 := fun j hj => by
    by_cases h : j < n
    · simp only [hB, if_pos h]; exact hb1 j h
    · simp only [hB, if_neg h]; exact lt_of_lt_of_le (by norm_num : (64 : ℤ) < 2 ^ 7) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hY : pz 1024 (n + 1) B = 64 * 2 ^ (1024 * n) + pn n e := by
    rw [pz, Finset.sum_range_succ, ← pz, add_comm]
    congr 1
    · simp only [hB, lt_irrefl, if_false]
    · exact pz_congr fun j hj => by simp only [hB, if_pos hj]
  have hY0 : 0 ≤ pz 1024 (n + 1) B := Finset.sum_nonneg fun i hi => mul_nonneg (hB0 i (Finset.mem_range.1 hi)) (by positivity)
  obtain ⟨Y, hYn⟩ := Int.eq_ofNat_of_zero_le hY0
  have hxY : x = 2 ^ 1024 * Y := by
    have : (x : ℤ) = ((2 ^ 1024 * Y : ℕ) : ℤ) := by rw [hx, ← hY, hYn, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact_mod_cast this
  have hYp : IsPack 1024 (n + 1) Y B := hYn.symm
  have hsh : x >>> 1041 = Y >>> 17 := by
    rw [hxY, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show 2 ^ 1041 = 2 ^ 1024 * 2 ^ 17 by rw [← pow_add], Nat.mul_div_mul_left _ _ (by positivity)]
  have hu1 : rep 1024 (n + 1) = rep 1024 n + 2 ^ (1024 * n) := by
    have h1 := rep_pack (w := 1024) (by norm_num) (n + 1)
    have h2 := rep_pack (w := 1024) (by norm_num) n
    unfold IsPack at h1 h2
    have : ((rep 1024 (n + 1) : ℕ) : ℤ) = ((rep 1024 n + 2 ^ (1024 * n) : ℕ) : ℤ) := by
      rw [h1, Finset.sum_range_succ, ← h2]; push_cast; ring
    exact_mod_cast this
  have hml : (cmD n).ml = 33554431 * rep 42 24 * rep 1024 (n + 1) := by
    show Nat.mul 33554431 (Nat.mul (repS 42 24) (Nat.add (repR n n) (Nat.shiftLeft 1 (Nat.mul 1024 n)))) = _
    rw [repS_eq, repR_eq, hu1]
    show 33554431 * (rep 42 24 * (rep 1024 n + 1 <<< (1024 * n))) = _
    rw [Nat.shiftLeft_eq, one_mul]; ring
  have hm := cut_blocks (n := n + 1) (μ := 33554431 * rep 42 24) (s := 17) (by norm_num) (by decide +kernel) hYp hB0 hB1
  have hbl : ∀ j < n, (((B j).toNat >>> 17 &&& (33554431 * rep 42 24) : ℕ) : ℤ) = pz 42 24 (fun y => e j y / 2 ^ 17) := fun j hj => by
    have hp : IsPack 42 24 (B j).toNat (e j) := by
      show (((B j).toNat : ℕ) : ℤ) = pz 42 24 (e j)
      rw [Int.toNat_of_nonneg (hB0 j (by omega))]; simp only [hB, if_pos hj]
    have h2 := hp.mask (s := 17) (m := 25) (by norm_num) (fun y hy => (he0 j hj y hy).1) (fun y hy => (he0 j hj y hy).2) (by norm_num) (fun y hy => (he0 j hj y hy).2)
    exact h2
  have hlast : (((B n).toNat >>> 17 &&& (33554431 * rep 42 24) : ℕ) : ℤ) = 0 := by
    have h64 : (B n).toNat = 64 := by simp only [hB, lt_irrefl, if_false]; rfl
    rw [h64, show 64 >>> 17 = 0 from rfl, Nat.zero_and]; rfl
  have hR := rep1024 n
  have hkf : (((cmD n).kf g : ℕ) : ℤ) = g * 2 ^ (1024 * n) - 2 ^ 24 * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ)) := by
    have e1 : (cmD n).kf g = g * 2 ^ (1024 * n) - 16777216 * (rep 42 24 * rep 1024 n) := by
      show Nat.sub (Nat.mul g (Nat.shiftLeft 1 (Nat.mul 1024 n))) (Nat.mul 16777216 (Nat.mul (repS 42 24) (repR n n))) = _
      rw [repS_eq, repR_eq]
      show g * (1 <<< (1024 * n)) - 16777216 * (rep 42 24 * rep 1024 n) = _
      rw [Nat.shiftLeft_eq, one_mul]
    have hle : 16777216 * (rep 42 24 * rep 1024 n) ≤ g * 2 ^ (1024 * n) := by
      have hr : 16777216 * rep 42 24 ≤ 2 ^ 1024 - 1 := by decide +kernel
      have h3 : ((16777216 * (rep 42 24 * rep 1024 n) : ℕ) : ℤ) ≤ ((g * 2 ^ (1024 * n) : ℕ) : ℤ) := by
        have h4 : ((16777216 * rep 42 24 : ℕ) : ℤ) ≤ 2 ^ 1024 - 1 := by
          have := (Nat.cast_le (α := ℤ)).2 hr
          rw [Nat.cast_sub (Nat.one_le_two_pow)] at this
          exact_mod_cast this
        have h5 : ((16777216 * rep 42 24 : ℕ) : ℤ) * (rep 1024 n : ℕ) ≤ (2 ^ 1024 - 1) * (rep 1024 n : ℕ) := mul_le_mul_of_nonneg_right h4 (Int.natCast_nonneg _)
        have h6 : (2 : ℤ) ^ (1024 * n) ≤ g * 2 ^ (1024 * n) :=
          le_mul_of_one_le_left (by positivity) (by exact_mod_cast hg)
        have h7 : ((2 : ℤ) ^ 1024 - 1) * (rep 1024 n : ℕ) = 2 ^ (1024 * n) - 1 := by rw [← hR]; ring
        push_cast at h5 ⊢
        linarith
      exact_mod_cast h3
    rw [e1, Nat.cast_sub hle]
    push_cast; ring
  have e1 : cutD (cmD n) g x = ((Y >>> 17) &&& (33554431 * rep 42 24 * rep 1024 (n + 1))) + (cmD n).kf g := by
    show ((x >>> 1041) &&& (cmD n).ml) + (cmD n).kf g = _
    rw [hsh, hml]
  have hc := pn_const n (2 ^ 24)
  unfold IsPack at hm
  rw [e1, Nat.cast_add, hkf, hm, Finset.sum_range_succ]
  beta_reduce
  rw [hlast, zero_mul, add_zero]
  have e2 : ∑ j ∈ Finset.range n, (((B j).toNat >>> 17 &&& (33554431 * rep 42 24) : ℕ) : ℤ) * 2 ^ (1024 * j) = pn n (fun j y => e j y / 2 ^ 17) :=
    Finset.sum_congr rfl fun j hj => by rw [hbl j (Finset.mem_range.1 hj)]
  have e3 : pn n (fun j y => e j y / 2 ^ 17) = pn n (fun j y => (r j y + 2 ^ 16) / 2 ^ 17) + pn n (fun _ _ => 2 ^ 24) := by
    rw [← pn_add]
    refine pn_congr fun j hj y hy => ?_
    simp only [he]
    rw [show (2 : ℤ) ^ 41 + 2 ^ 16 + r j y = r j y + 2 ^ 16 + 2 ^ 24 * 2 ^ 17 by ring, Int.add_mul_ediv_right _ _ (by positivity)]
  rw [e2, e3, hc]
  ring
end E99Hoop.Slim.W4.H
end

section -- E99Hoop.Slim.S02.KRoom
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.Kn
open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
noncomputable section
def lpL : Lev.LP :=
  { H := 12, ld := 5, m1 := 13, bw := 22, kR := 70368744177664, Wm := 6400, tt := 32312, e1 := 13775000000000, er := 2111062325329920, ext := 40, m2 := 27 }
theorem trig_lp : Lev.TrigN 32312 24 (Lev.ctN 32312 24) (Lev.snN 32312 24) (391 / 10000) :=
  Lev.trigN_of (e := 57144714019638304101764076959206666068530418686) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
theorem eside_le (J : ℕ) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) : Lev.ESide (layL J).P C (233 / 100) (391 / 10000) (29 / 100) 32312 15 ≤ 71684 / 10000000000 := by
  have hp := Real.pi_pos
  have h4 := Real.pi_lt_d4
  norm_num at h4
  have e : Lev.ESide (layL J).P C (233 / 100) (391 / 10000) (29 / 100) 32312 15 =
      40 * 15 / 2 ^ 30 + 40 * (29 / 100) / 2 ^ 24 + 4 * (29 / 100) * (1 / 2 ^ 28 + 2560 / 2 ^ 30) + 3 / 4 * 15 / 2 ^ 26 + 8 * (29 / 100) * (391 / 10000) / 32312 +
        2 * (3 / 128 * (2 * π / 1536) ^ 4 * C.d4 (1 / 2)) + 2 * (233 / 100) * (π / 6 * (1 / 2 ^ 31)) := by
    have hn : (((layL J).P.nn : ℕ) : ℝ) = 1536 := by
      show ((12 * 2 ^ 7 : ℕ) : ℝ) = 1536
      norm_num
    rw [Lev.ESide, hn, fine]
    simp only [layL, Nat.cast_one, Nat.cast_ofNat]
  have h5 : (2 * π / 1536) ^ 4 ≤ (4091 / 1000000) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h6 : (2 * π / 1536) ^ 4 * C.d4 (1 / 2) ≤ (4091 / 1000000) ^ 4 * 13103 :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (mul_le_mul_of_nonneg_right h5 (by norm_num))
  rw [e, mul_assoc (3 / 128 : ℝ)]
  norm_num at h6 ⊢
  linarith
theorem d4_R : constR15N24.d4 (1 / 2) ≤ 13103 := by norm_num [StepConst.d4, constR15N24]
theorem d4_A : constA15N24.d4 (1 / 2) ≤ 13103 := by norm_num [StepConst.d4, constA15N24]
theorem len_groupsC (s : List ℤ) (T : List IntWave) : (groupsC s T).flatten.length = (groupsI T).flatten.length := by rw [groupsC_flatten, List.length_map]
theorem levRoom_of {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) {T : List IntWave} (hT : (groupsI T).flatten.length = 15) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103)
    (hC : ChBounds (groupsC s24 T).flatten C (233 / 100)) : Lev.LevRoom (groupsC s24 T) (layL J).P C (233 / 100) (29 / 100) lpL 324 where
  pack := by
    have h : ∀ J ∈ [4, 5, 6], ((layL J).P.sx + 9 ≤ (layL J).P.F ∧ 96 * 2 ^ (layL J).P.sx * lpL.Wm ≤ lpL.kR ∧ 64 * lpL.kR ≤ 2 ^ (layL J).P.F ∧ 324 ≤ lpL.Wm) ∧ 1 ≤ lpL.m1 ∧
        lpL.m1 ≤ (layL J).P.sx ∧ 2 ^ lpL.m1 ∣ Lev.bR (layL J).P lpL 324 ∧ lpL.bw + 3 ≤ (layL J).P.F := by decide +kernel
    obtain ⟨⟨a, b, c, d⟩, e, f, g, i⟩ := h J (by simpa using hJ)
    exact ⟨a, b, c, d, e, f, g, i⟩
  trans := by
    have h : ∀ J ∈ [4, 5, 6], (0 < lpL.H ∧ 2 ∣ lpL.H ∧ 2 * lpL.H ∣ 12582912 ∧ 2 * lpL.H ≤ 2 ^ lpL.ld) ∧ 0 < lpL.tt ∧ lpL.tt ≤ 2 ^ 140 ∧ 2 ^ (lpL.bw + 12) * lpL.tt ^ 2 ≤ 2 ^ (layL J).P.F ∧
        16 ≤ (layL J).P.F ∧ lpL.ext ≤ (layL J).P.n := by decide +kernel
    obtain ⟨⟨a, b, c, d⟩, e, f, g, i, j⟩ := h J (by simpa using hJ)
    exact ⟨a, b, c, d, e, f, g, i, j⟩
  tab := by
    have h : ∀ J ∈ [4, 5, 6], 2 ∣ (layL J).P.F ∧ 16 ≤ (layL J).P.F ∧ lpL.m2 + (layL J).P.F / 2 ≤ (layL J).P.F + 2 := by decide +kernel
    obtain ⟨a, b, c⟩ := h J (by simpa using hJ)
    exact ⟨a, b, c⟩
  θ_le := by
    have h : ∀ J ∈ [4, 5, 6], 4 * (Lev.thMax (layL J).P lpL 324 + 1) ≤ 2 ^ (layL J).P.F := by decide +kernel
    exact h J (by simpa using hJ)
  ch := hC
  ff_hi := show 11 ≤ 42 by norm_num
  tt_lo := show 1024 ≤ 32312 by norm_num
  err := by
    refine ⟨391 / 10000, by norm_num, by norm_num, trig_lp, ?_⟩
    rw [len_groupsC, hT]
    have h := eside_le J hd
    have h1 : ((lpL.e1 : ℕ) : ℝ) = 13775000000000 := by
      show ((13775000000000 : ℕ) : ℝ) = 13775000000000
      norm_num
    rw [h1]
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)) 3) (by norm_num)
  cut := by
    rw [len_groupsC, hT]
    show (2 : ℝ) ^ 60 * (((15 : ℕ) : ℝ) / 2 ^ (26 - 13)) ≤ ((2111062325329920 : ℕ) : ℝ)
    norm_num
theorem levRoom_R {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) : Lev.LevRoom (groupsC s24 W15b198.tableR) (layL J).P constR15N24 (233 / 100) (29 / 100) lpL 324 :=
  levRoom_of hJ (by decide +kernel) d4_R ch_R
theorem levRoom_A {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) : Lev.LevRoom (groupsC s24 W15b198.tableA) (layL J).P constA15N24 (233 / 100) (29 / 100) lpL 324 :=
  levRoom_of hJ (by decide +kernel) d4_A ch_A
end
end E99Hoop.Slim.S02.Kn
end

section -- E99Hoop.Slim.S02.KRoomF
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.Kn
open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
noncomputable section
def lpF8 : Lev.LP :=
  { H := 12, ld := 5, m1 := 15, bw := 34, kR := 576460752303423488, Wm := 6400, tt := 1099511627776, e1 := 20696070000, er := 1030792151040, ext := 40, m2 := 56 }
def lpF9 : Lev.LP :=
  { H := 12, ld := 5, m1 := 15, bw := 34, kR := 576460752303423488, Wm := 6400, tt := 1099511627776, e1 := 1333138000, er := 1030792151040, ext := 40, m2 := 56 }
theorem trig_lpF : Lev.TrigN 1099511627776 24 (Lev.ctN 1099511627776 24) (Lev.snN 1099511627776 24) (501 / 1000) :=
  Lev.trigN_half (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem esideF_le (L J : ℕ) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) {q E : ℝ} (hq : 2 * π / ((12 * 2 ^ L : ℕ) : ℝ) ≤ q)
    (hE : 22 / 10 ^ 12 + 2 * (3 / 128 * (q ^ 4 * 13103)) ≤ E) : Lev.ESide (layF L J 0).P C (233 / 100) (501 / 1000) (29 / 100) 1099511627776 15 ≤ E := by
  have hp := Real.pi_pos
  have h4 := Real.pi_lt_d4
  norm_num at h4
  have e : Lev.ESide (layF L J 0).P C (233 / 100) (501 / 1000) (29 / 100) 1099511627776 15 =
      40 * 15 / 2 ^ 62 + 40 * (29 / 100) / 2 ^ 50 + 4 * (29 / 100) * (1 / 2 ^ 60 + 2560 / 2 ^ 61) + 3 / 4 * 15 / 2 ^ 39 + 8 * (29 / 100) * (501 / 1000) / 1099511627776 +
        2 * (3 / 128 * (2 * π / ((12 * 2 ^ L : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2)) + 2 * (233 / 100) * (π / 6 * (1 / 2 ^ 60)) := by
    have hn : (((layF L J 0).P.nn : ℕ) : ℝ) = ((12 * 2 ^ L : ℕ) : ℝ) := rfl
    rw [Lev.ESide, hn, fine]
    simp only [layF, Nat.cast_one, Nat.cast_ofNat]
  have h0 : 0 ≤ 2 * π / ((12 * 2 ^ L : ℕ) : ℝ) := by positivity
  have h5 : (2 * π / ((12 * 2 ^ L : ℕ) : ℝ)) ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ h0 hq 4
  have h6 : (2 * π / ((12 * 2 ^ L : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2) ≤ q ^ 4 * 13103 :=
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans (mul_le_mul_of_nonneg_right h5 (by norm_num))
  rw [e, mul_assoc (3 / 128 : ℝ)]
  generalize (2 * π / ((12 * 2 ^ L : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2) = X at h6 ⊢
  generalize q ^ 4 * 13103 = Y at h6 hE
  norm_num at hE ⊢
  linarith
theorem q8 : 2 * π / ((12 * 2 ^ 8 : ℕ) : ℝ) ≤ 2045313 / 10 ^ 9 := by
  have h4 := Real.pi_lt_d4
  norm_num at h4 ⊢
  linarith
theorem q9 : 2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ) ≤ 1022657 / 10 ^ 9 := by
  have h4 := Real.pi_lt_d4
  norm_num at h4 ⊢
  linarith
theorem eside8 (J : ℕ) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) :
    Lev.ESide (layF 8 J 0).P C (233 / 100) (501 / 1000) (29 / 100) 1099511627776 15 ≤ 10770585 / 10 ^ 15 := esideF_le 8 J hd q8 (by norm_num)
theorem eside9 (J : ℕ) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) :
    Lev.ESide (layF 9 J 0).P C (233 / 100) (501 / 1000) (29 / 100) 1099511627776 15 ≤ 6937877 / 10 ^ 16 := esideF_le 9 J hd q9 (by norm_num)
theorem d4_FR : constR15N24.d4 (1 / 2) ≤ 13103 := by norm_num [StepConst.d4, constR15N24]
theorem d4_FA : constA15N24.d4 (1 / 2) ≤ 13103 := by norm_num [StepConst.d4, constA15N24]
theorem lenF_groupsC (s : List ℤ) (T : List IntWave) : (groupsC s T).flatten.length = (groupsI T).flatten.length := by rw [groupsC_flatten, List.length_map]
abbrev RoomF (l : Lev.LP) (P : Par) : Prop :=
  ((P.sx + 9 ≤ P.F ∧ 96 * 2 ^ P.sx * l.Wm ≤ l.kR ∧ 64 * l.kR ≤ 2 ^ P.F ∧ 324 ≤ l.Wm) ∧ 1 ≤ l.m1 ∧ l.m1 ≤ P.sx ∧ 2 ^ l.m1 ∣ Lev.bR P l 324 ∧ l.bw + 3 ≤ P.F) ∧
    ((0 < l.H ∧ 2 ∣ l.H ∧ 2 * l.H ∣ 12582912 ∧ 2 * l.H ≤ 2 ^ l.ld) ∧ 0 < l.tt ∧ l.tt ≤ 2 ^ 140 ∧ 2 ^ (l.bw + 12) * l.tt ^ 2 ≤ 2 ^ P.F ∧ 16 ≤ P.F ∧ l.ext ≤ P.n) ∧
      (2 ∣ P.F ∧ 16 ≤ P.F ∧ l.m2 + P.F / 2 ≤ P.F + 2) ∧ 4 * (Lev.thMax P l 324 + 1) ≤ 2 ^ P.F
theorem levRoomF_of {L J : ℕ} {T : List IntWave} (hT : (groupsI T).flatten.length = 15) {C : StepConst} (hC : ChBounds (groupsC s24 T).flatten C (233 / 100)) {l : Lev.LP}
    (h : RoomF l (layF L J 0).P) (hH : l.H = 12) (ht : l.tt = 1099511627776) (hm : l.m1 = 15) (hr : l.er = 1030792151040) {E : ℝ}
    (hE : Lev.ESide (layF L J 0).P C (233 / 100) (501 / 1000) (29 / 100) 1099511627776 15 ≤ E) (he : 2 ^ 60 * (5 / 3 * E) + 3 ≤ (l.e1 : ℝ)) :
    Lev.LevRoom (groupsC s24 T) (layF L J 0).P C (233 / 100) (29 / 100) l 324 where
  pack := by
    obtain ⟨⟨⟨a, b, c, d⟩, e, f, g, i⟩, -⟩ := h
    exact ⟨a, b, c, d, e, f, g, i⟩
  trans := by
    obtain ⟨-, ⟨⟨a, b, c, d⟩, e, f, g, i, j⟩, -⟩ := h
    exact ⟨a, b, c, d, e, f, g, i, j⟩
  tab := by
    obtain ⟨-, -, ⟨a, b, c⟩, -⟩ := h
    exact ⟨a, b, c⟩
  θ_le := h.2.2.2
  ch := hC
  ff_hi := show 40 ≤ 42 by norm_num
  tt_lo := by rw [ht]; norm_num
  err := by
    refine ⟨501 / 1000, by norm_num, by norm_num, ?_, ?_⟩
    · rw [hH, ht]
      exact trig_lpF
    · rw [lenF_groupsC, hT, ht]
      exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by norm_num)) (by positivity)) 3) he
  cut := by
    rw [lenF_groupsC, hT, hm, hr]
    show (2 : ℝ) ^ 60 * (((15 : ℕ) : ℝ) / 2 ^ (39 - 15)) ≤ ((1030792151040 : ℕ) : ℝ)
    norm_num
theorem roomF8 {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8) : RoomF lpF8 (layF 8 J 0).P := by rcases hJ with rfl | rfl | rfl <;> decide +kernel
theorem roomF9 {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8) : RoomF lpF9 (layF 9 J 0).P := by rcases hJ with rfl | rfl | rfl <;> decide +kernel
theorem e1_8 : (2 : ℝ) ^ 60 * (5 / 3 * (10770585 / 10 ^ 15)) + 3 ≤ ((lpF8.e1 : ℕ) : ℝ) := by
  show (2 : ℝ) ^ 60 * (5 / 3 * (10770585 / 10 ^ 15)) + 3 ≤ ((20696070000 : ℕ) : ℝ)
  norm_num
theorem e1_9 : (2 : ℝ) ^ 60 * (5 / 3 * (6937877 / 10 ^ 16)) + 3 ≤ ((lpF9.e1 : ℕ) : ℝ) := by
  show (2 : ℝ) ^ 60 * (5 / 3 * (6937877 / 10 ^ 16)) + 3 ≤ ((1333138000 : ℕ) : ℝ)
  norm_num
theorem levRoom_FR8 {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8) : Lev.LevRoom (groupsC s24 W15b198.tableR) (layF 8 J 0).P constR15N24 (233 / 100) (29 / 100) lpF8 324 :=
  levRoomF_of (by decide +kernel) ch_R (roomF8 hJ) rfl rfl rfl rfl (eside8 J d4_FR) e1_8
theorem levRoom_FA8 {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8) : Lev.LevRoom (groupsC s24 W15b198.tableA) (layF 8 J 0).P constA15N24 (233 / 100) (29 / 100) lpF8 324 :=
  levRoomF_of (by decide +kernel) ch_A (roomF8 hJ) rfl rfl rfl rfl (eside8 J d4_FA) e1_8
theorem levRoom_FR9 {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8) : Lev.LevRoom (groupsC s24 W15b198.tableR) (layF 9 J 0).P constR15N24 (233 / 100) (29 / 100) lpF9 324 :=
  levRoomF_of (by decide +kernel) ch_R (roomF9 hJ) rfl rfl rfl rfl (eside9 J d4_FR) e1_9
theorem levRoom_FA9 {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8) : Lev.LevRoom (groupsC s24 W15b198.tableA) (layF 9 J 0).P constA15N24 (233 / 100) (29 / 100) lpF9 324 :=
  levRoomF_of (by decide +kernel) ch_A (roomF9 hJ) rfl rfl rfl rfl (eside9 J d4_FA) e1_9
end
end E99Hoop.Slim.S02.Kn
end

section -- E99Hoop.Slim.S02.KSmall32
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.Kn
open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
noncomputable section
def K32 : List Nat := [15003032, 14920842, 14686203, 14312410]
theorem kb_le : ∀ i ≤ 3, ∀ j ≤ 3, kb s24 i * kb s24 j ≤ kb s32 i * kb s32 j := by
  intro i hi j hj
  interval_cases i <;> interval_cases j <;>
    simp only [Pos_.kb24_0, Pos_.kb24_1, Pos_.kb24_2, Pos_.kb24_3, Pos_.kb32_0, Pos_.kb32_1, Pos_.kb32_2, Pos_.kb32_3] <;> norm_num
theorem le_s24 {T : List IntWave} (hT : ∀ r ∈ T, KBnd.Row r) (j i : ℕ) (t : ℝ) :
    derivSum ((T.map IntWave.toCoef).map (chg s32)) j i t ≤ derivSum ((T.map IntWave.toCoef).map (chg s24)) j i t := by
  rw [Sound.derivSum_eq, Sound.derivSum_eq, List.map_map, List.map_map, List.map_map, List.map_map]
  refine List.sum_le_sum fun r hr => ?_
  obtain ⟨h1, h2, -⟩ := hT r hr
  have a : 0 < kb s24 r.toCoef.p.natAbs * kb s24 r.toCoef.q.natAbs := mul_pos (kb_s24_pos _ h1) (kb_s24_pos _ h2)
  have b : 0 < kb s32 r.toCoef.p.natAbs * kb s32 r.toCoef.q.natAbs := mul_pos (kb_s32_pos _ h1) (kb_s32_pos _ h2)
  have hp := Real.pi_pos
  simp only [Function.comp_apply, Pos_.k_chg, Pos_.iteratedDeriv_wt_chg]
  rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos a, abs_of_pos b]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (norm_nonneg _) a (kb_le _ h1 _ h2)) (by positivity)
theorem gsum32_A (β : ℝ) : ((groupsC s32 W15b198.tableA).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 29 / 100 :=
  (KBnd.gsum_gC s32 KBnd.perm_A β).trans_le ((le_s24 KBnd.row_A 0 0 β).trans (KBnd.sum_A β))
theorem ch32_A : ChBounds (groupsC s32 W15b198.tableA).flatten constA15N32 (233 / 100) :=
  KBnd.ch_gC s32 KBnd.perm_A four_A15N32
    (fun t => (le_s24 KBnd.row_A 1 0 t).trans ((KBnd.raw_le KBnd.row_A 1 0 t).trans (mul_le_mul_of_nonneg_left (stepBounds_A15.h10 t) (by norm_num)))) four_A15N32.k01
    (by norm_num [constA15, constA15N32])
theorem d4_A32 : constA15N32.d4 (1 / 2) ≤ 13103 := by norm_num [StepConst.d4, constA15N32]
theorem wavesOf32_A : wavesOf (groupsC s32 W15b198.tableA) = wA := by rw [← wavesOf_A, wavesOf_groupsC, wavesOf_groupsC]
theorem tabL32_A {l : Lay} (h : OKK l wA) {y : ℕ} (hy : encK l K32 wA W15b198.tableA = y) :
    Lev.TabL (groupsC s32 W15b198.tableA) l.P (decK l wA y) (decC l [2, 6, 5, 2, 0] y) (29 / 100) :=
  tabL_of (by decide +kernel) (wavesOK_of (by decide +kernel)) (by norm_num) (by norm_num) gsum32_A wavesOf32_A grp_A rfl h hy
end
end E99Hoop.Slim.S02.Kn
end

section -- E99Hoop.Slim.S04.Tip5Ok
open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S05
namespace E99Hoop.Slim.S04.Tip5
theorem tipRunit : kRunit.Ok ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) := okRunit five_R15N24
theorem tipRzero : kRzero.Ok ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) := okRzero five_R15N24
theorem tipAunit : kAunit.Ok ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) := okAunit five_A15N32
theorem tipAzero : kAzero.Ok ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) := okAzero five_A15N32
end E99Hoop.Slim.S04.Tip5
end

section -- E99Hoop.Slim.W3.RayQ
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.W3
noncomputable section
def SB.cast (n : SB ℚ) : SB ℝ := ⟨n.U, n.H1, n.H2, n.H3, n.e2, n.e3⟩
def RN.cast (x : RN ℚ) : RN ℝ := ⟨x.n1.cast, x.n2.cast, x.n3.cast, x.q1, x.q2, x.q3, x.l3, x.t1p, x.t1m, x.t2p, x.t2m⟩
theorem sq_cast (x y : ℚ) : ((sq x y : ℚ) : ℝ) = sq (x : ℝ) (y : ℝ) := by
  simp only [sq]
  push_cast
  rfl
theorem slow_cast (r U : ℚ) : ((slow r U : ℚ) : ℝ) = slow (r : ℝ) (U : ℝ) := by
  simp only [slow]
  push_cast
  rfl
theorem mkSB_cast (S u0 y1 y2 H3 z2 : ℚ) : (mkSB S u0 y1 y2 H3 z2).cast = mkSB (S : ℝ) (u0 : ℝ) (y1 : ℝ) (y2 : ℝ) (H3 : ℝ) (z2 : ℝ) := by
  simp only [mkSB, SB.cast, e3F]
  push_cast
  rfl
theorem sideU_cast (S W b g : ℚ) : (sideU S W b g).cast = sideU (S : ℝ) (W : ℝ) (b : ℝ) (g : ℝ) := by
  rw [sideU, mkSB_cast, sideU]
  push_cast
  rfl
theorem sideU_U (S W b g : ℚ) : (((sideU S W b g).U : ℚ) : ℝ) = (sideU (S : ℝ) (W : ℝ) (b : ℝ) (g : ℝ)).U := congrArg SB.U (sideU_cast S W b g)
theorem sU_cast (W b g : ℚ) : (sU W b g).cast = sU (W : ℝ) (b : ℝ) (g : ℝ) := by
  have h := sideU_U 1 W b g
  rw [Rat.cast_one] at h
  rw [sU, sideU_cast, slow_cast, h, sU]
  push_cast
  rfl
theorem pr_cast (K : K3 ℚ) (T b a r e2 e3 C2 C3 : ℚ) :
    ((pr K T b a r e2 e3 C2 C3 : ℚ) : ℝ) = pr K.cast (T : ℝ) (b : ℝ) (a : ℝ) (r : ℝ) (e2 : ℝ) (e3 : ℝ) (C2 : ℝ) (C3 : ℝ) := by
  simp only [pr, K3.cast]
  push_cast
  rfl
theorem sideP_cast (K : K3 ℚ) (n o : SB ℚ) (q tp tm : ℚ) : ((sideP K n o q tp tm : ℚ) : ℝ) = sideP K.cast n.cast o.cast (q : ℝ) (tp : ℝ) (tm : ℝ) := by
  simp only [sideP, SB.cast]
  push_cast [pr_cast, sq_cast]
  rfl
theorem x3F_cast (m n : SB ℚ) (q : ℚ) : ((x3F m n q : ℚ) : ℝ) = x3F m.cast n.cast (q : ℝ) := by
  simp only [x3F, SB.cast]
  push_cast
  rfl
theorem rayP_cast (K : K3 ℚ) (x : RN ℚ) : ((rayP K x : ℚ) : ℝ) = rayP K.cast x.cast := by
  simp only [rayP]
  push_cast [pr_cast, sideP_cast, x3F_cast]
  rfl
theorem rnU_cast (θ w u₀ u₁ v₀ v₁ : ℚ) : (rnU θ w u₀ u₁ v₀ v₁).cast = rnU (θ : ℝ) (w : ℝ) (u₀ : ℝ) (u₁ : ℝ) (v₀ : ℝ) (v₁ : ℝ) := by
  simp only [rnU, RN.cast, sU_cast]
  push_cast
  rfl
def θq : ℚ := 3141593 / 6291456000000
theorem ang_eq (n : ℕ) : ang n = ang 1 * (n : ℝ) := by
  rw [ang, ang]
  push_cast
  ring
theorem ang1_pos : 0 < ang 1 := by
  have := Real.pi_pos
  rw [ang]
  positivity
theorem ang1_le : ang 1 ≤ ((θq : ℚ) : ℝ) := by
  have := Real.pi_lt_d6
  rw [ang, θq]
  push_cast
  linarith
def upN (q : ℚ) : ℕ := q.num.toNat / q.den + 1
theorem upN_ge (q : ℚ) : (q : ℝ) ≤ (upN q : ℝ) := by
  have hd : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have h1 : q.num.toNat < (q.num.toNat / q.den + 1) * q.den := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) q.den_pos
  have h2 : (q.num : ℝ) ≤ (q.num.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat q.num
  have h3 : (q.num.toNat : ℝ) < ((q.num.toNat / q.den + 1 : ℕ) : ℝ) * (q.den : ℝ) := by exact_mod_cast h1
  have h4 : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
  rw [h4, upN, div_le_iff₀ hd]
  linarith
inductive BT where
  | o : BT
  | l (k x : ℕ) : BT
  | u (x : ℕ) (a b : BT) : BT
  | v (x : ℕ) (a b : BT) : BT
def lossU (K : K3 ℚ) (w₀ w₁ u₀ u₁ v₀ v₁ : ℕ) : ℚ :=
  (1 - (w₀ : ℚ) / (w₁ : ℚ)) ^ 2 / 24 * rayP K (rnU θq (w₁ : ℚ) (u₀ : ℚ) (u₁ : ℚ) (v₀ : ℚ) (v₁ : ℚ)) * 2 ^ 60
def halfU (w₁ u₀ u₁ v₀ v₁ : ℕ) : Bool :=
  decide ((sideU 1 (θq * (w₁ : ℚ)) (θq * (u₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (u₀ : ℚ)))).U < 1) &&
    decide ((sideU 1 (θq * (w₁ : ℚ)) (θq * (v₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (v₀ : ℚ)))).U < 1) &&
    decide ((sideU 1 (θq * (w₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (u₀ : ℚ) - (v₀ : ℚ))) (θq * ((u₁ : ℚ) + (v₁ : ℚ)))).U < 1)
def cdN (n d : ℕ) : ℕ := (n + d - 1) / d
def twoT (S : Cov_.RT) (a u₀ u₁ v₀ v₁ m x : ℕ) : Bool :=
  Cov_.hasT S a u₀ u₁ v₀ v₁ m || (Cov_.hasT S a u₀ u₁ v₀ x m && Cov_.hasT S a u₀ u₁ x v₁ m)
def leafU (K : K3 ℚ) (S : Cov_.RT) (w₀ w₁ k x u₀ u₁ v₀ v₁ : ℕ) : Bool :=
  halfU w₁ u₀ u₁ v₀ v₁ && Cov_.hasT S (1048576 - w₁) u₀ u₁ v₀ v₁ (upN ((2 - (k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁)) &&
    twoT S (1048576 - w₀) (u₀ * w₀ / w₁) (cdN (u₁ * w₀) w₁) (v₀ * w₀ / w₁) (cdN (v₁ * w₀) w₁)
      (upN (((k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁ * ((w₀ : ℚ) / (w₁ : ℚ)))) x
def unitT (K : K3 ℚ) (S : Cov_.RT) (w₀ w₁ : ℕ) : BT → ℕ → ℕ → ℕ → ℕ → Bool
  | .o, u₀, _, v₀, v₁ => decide (v₁ < u₀) || decide (3 * w₁ < u₀ + 2 * v₀)
  | .l k x, u₀, u₁, v₀, v₁ => leafU K S w₀ w₁ k x u₀ u₁ v₀ v₁
  | .u x a b, u₀, u₁, v₀, v₁ => unitT K S w₀ w₁ a u₀ x v₀ v₁ && unitT K S w₀ w₁ b x u₁ v₀ v₁
  | .v x a b, u₀, u₁, v₀, v₁ => unitT K S w₀ w₁ a u₀ u₁ v₀ x && unitT K S w₀ w₁ b u₀ u₁ x v₁
def unitB (K : K3 ℚ) (S : Cov_.RT) (w₀ w₁ : ℕ) (T : BT) : Bool :=
  decide (0 < w₀) && decide (w₀ < w₁) && decide (θq * (w₁ : ℚ) ≤ 1 / 25) && unitT K S w₀ w₁ T 0 w₁ 0 (Ray_.hw w₁)
def Rays (Φ : R2d → R2d → ℝ) (w₀ w₁ u₀ u₁ v₀ v₁ : ℕ) : Prop := ∀ β₁ β₂ : ℝ, ang u₀ ≤ β₁ → β₁ ≤ ang u₁ → ang v₀ ≤ β₂ → β₂ ≤ ang v₁ → β₁ ≤ β₂ →
  β₁ + 2 * β₂ ≤ 3 * ang w₁ → ∀ s : ℝ, (w₀ : ℝ) / (w₁ : ℝ) ≤ s → s ≤ 1 →
    Claim Φ (π / 3 + -ang w₁ * s) (π / 3 + (β₁ - ang w₁) * s) (π / 3 + (β₂ - ang w₁) * s) 0
section
variable {ws : List WaveCoef} {K : K3 ℚ} {S : Cov_.RT}
theorem cdN_ge (n : ℕ) {d : ℕ} (h : 0 < d) : n ≤ cdN n d * d := by
  have h1 := Nat.div_add_mod (n + d - 1) d
  have h2 := Nat.mod_lt (n + d - 1) h
  rw [cdN, Nat.mul_comm]
  omega
theorem twoT_ok (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) {a u₀ u₁ v₀ v₁ m x : ℕ} (h : twoT S a u₀ u₁ v₀ v₁ m x = true) :
    Rec.Claim (tablePhi ws) ⟨a, u₀, u₁, v₀, v₁, m⟩ := by
  simp only [twoT, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h1, h2⟩
  · exact Cov_.hasT_ok hS h
  · intro y z y0 y1 z0 z1 hs
    rcases le_total z (ang x) with hz | hz
    · exact Cov_.hasT_ok hS h1 y z y0 y1 z0 hz hs
    · exact Cov_.hasT_ok hS h2 y z y0 y1 hz z1 hs
theorem ang_scale {n w₀ w₁ : ℕ} (h : 0 < w₁) : ang (n * w₀ / w₁) ≤ ang n * ((w₀ : ℝ) / (w₁ : ℝ)) ∧ ang n * ((w₀ : ℝ) / (w₁ : ℝ)) ≤ ang (cdN (n * w₀) w₁) := by
  have h1 := ang1_pos
  have hw : (0 : ℝ) < (w₁ : ℝ) := by exact_mod_cast h
  rw [ang_eq (n * w₀ / w₁), ang_eq n, ang_eq (cdN (n * w₀) w₁), mul_assoc]
  have e : (n : ℝ) * ((w₀ : ℝ) / (w₁ : ℝ)) = ((n * w₀ : ℕ) : ℝ) / (w₁ : ℝ) := by
    push_cast
    ring
  rw [e]
  refine ⟨mul_le_mul_of_nonneg_left Nat.cast_div_le h1.le, mul_le_mul_of_nonneg_left ?_ h1.le⟩
  rw [div_le_iff₀ hw]
  exact_mod_cast cdN_ge (n * w₀) h
theorem ang_low {w : ℕ} (h : w ≤ 1048576) : ang (1048576 - w) = π / 6 - ang w := by
  rw [Tree_.ang_sub h, ang_30]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem leafU_ok (hK : Three ws K.cast) (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) {w₀ w₁ k x u₀ u₁ v₀ v₁ : ℕ} (h0 : 0 < w₀) (h01 : w₀ < w₁)
    (hw : w₁ ≤ 1048576) (hW : θq * (w₁ : ℚ) ≤ 1 / 25) (h : leafU K S w₀ w₁ k x u₀ u₁ v₀ v₁ = true) : Rays (tablePhi ws) w₀ w₁ u₀ u₁ v₀ v₁ := by
  simp only [leafU, halfU, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, r1⟩, r0⟩ := h
  have c1 := Cov_.hasT_ok hS r1
  have c0 := twoT_ok hS r0
  intro β₁ β₂ y0 y1 z0 z1 hyz hb s s0 s1
  have hw1 : (0 : ℝ) < (w₁ : ℝ) := by exact_mod_cast h0.trans h01
  have hw0 : (0 : ℝ) < (w₀ : ℝ) := by exact_mod_cast h0
  have l0 : (0 : ℝ) < (w₀ : ℝ) / (w₁ : ℝ) := div_pos hw0 hw1
  have l1 : (w₀ : ℝ) / (w₁ : ℝ) < 1 := (div_lt_one hw1).2 (by exact_mod_cast h01)
  have a1 := Tree_.ang_nonneg u₀
  have a2 := Tree_.ang_nonneg v₀
  have a3 := Tree_.ang_nonneg w₁
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (1 - (w₀ : ℝ) / (w₁ : ℝ)) ^ 2 / 24 * rayP K.cast (rnU ((θq : ℚ) : ℝ) (w₁ : ℝ) (u₀ : ℝ) (u₁ : ℝ) (v₀ : ℝ) (v₁ : ℝ)) := ⟨_, rfl⟩
  have eL : ((lossU K w₀ w₁ u₀ u₁ v₀ v₁ : ℚ) : ℝ) = L * 2 ^ 60 := by
    rw [lossU, hL]
    push_cast [rayP_cast, rnU_cast]
    ring
  have m1 := upN_ge ((2 - (k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁)
  have m0 := upN_ge (((k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁ * ((w₀ : ℚ) / (w₁ : ℚ)))
  push_cast at m1 m0
  rw [eL] at m1 m0
  have f1 : (((sideU 1 (θq * (w₁ : ℚ)) (θq * (u₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (u₀ : ℚ)))).U : ℚ) : ℝ) < 1 := by exact_mod_cast g1
  have f2 : (((sideU 1 (θq * (w₁ : ℚ)) (θq * (v₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (v₀ : ℚ)))).U : ℚ) : ℝ) < 1 := by exact_mod_cast g2
  have f3 : (((sideU 1 (θq * (w₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (u₀ : ℚ) - (v₀ : ℚ))) (θq * ((u₁ : ℚ) + (v₁ : ℚ)))).U : ℚ) : ℝ) < 1 := by exact_mod_cast g3
  rw [sideU_U] at f1 f2 f3
  push_cast at f1 f2 f3
  have fW : ((θq : ℚ) : ℝ) * (w₁ : ℝ) ≤ 1 / 25 := by
    have h := (Rat.cast_le (K := ℝ)).2 hW
    push_cast at h
    exact h
  have e1 := ang_eq w₁
  rw [e1]
  refine unit_box hK (θ' := ang 1) (θ := ((θq : ℚ) : ℝ)) (w := (w₁ : ℝ)) (u₀ := (u₀ : ℝ)) (u₁ := (u₁ : ℝ)) (v₀ := (v₀ : ℝ)) (v₁ := (v₁ : ℝ)) (l := (w₀ : ℝ) / (w₁ : ℝ))
    (κ := (k : ℝ) / 64) (L := L) ang1_pos ang1_le hw1.le fW (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by rwa [← ang_eq]) (by rwa [← ang_eq]) (by rwa [← ang_eq])
    (by rwa [← ang_eq]) (by rw [← ang_eq]; linarith) f1 f2 f3 l0 l1 hL.symm.le
    (m₀ := ((upN (((k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁ * ((w₀ : ℚ) / (w₁ : ℚ))) : ℕ) : ℝ) / 2 ^ 60)
    (m₁ := ((upN ((2 - (k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁) : ℕ) : ℝ) / 2 ^ 60) ?_ ?_ ?_ ?_ s0 s1
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [← e1]
    obtain ⟨i1, -⟩ := ang_scale (n := u₀) (w₀ := w₀) (h0.trans h01)
    obtain ⟨-, i2⟩ := ang_scale (n := u₁) (w₀ := w₀) (h0.trans h01)
    obtain ⟨i3, -⟩ := ang_scale (n := v₀) (w₀ := w₀) (h0.trans h01)
    obtain ⟨-, i4⟩ := ang_scale (n := v₁) (w₀ := w₀) (h0.trans h01)
    have ew : ang w₁ * ((w₀ : ℝ) / (w₁ : ℝ)) = ang w₀ := by
      rw [ang_eq w₁, ang_eq w₀]
      field_simp
    have k0 := c0 (β₁ * ((w₀ : ℝ) / (w₁ : ℝ))) (β₂ * ((w₀ : ℝ) / (w₁ : ℝ))) (i1.trans (mul_le_mul_of_nonneg_right y0 l0.le))
      ((mul_le_mul_of_nonneg_right y1 l0.le).trans i2) (i3.trans (mul_le_mul_of_nonneg_right z0 l0.le)) ((mul_le_mul_of_nonneg_right z1 l0.le).trans i4) (by
        show 3 * ang (1048576 - w₀) + _ + _ ≤ _
        rw [ang_low (h01.le.trans hw), ← ew]
        have hmul := mul_le_mul_of_nonneg_right hb l0.le
        have hβ2 : 0 ≤ β₂ * ((w₀ : ℝ) / (w₁ : ℝ)) := mul_nonneg (a2.trans z0) l0.le
        linarith only [hmul, hβ2])
    simp only at k0
    rw [Tree_.RClaim, ang_low (h01.le.trans hw), ← ew] at k0
    rw [show π / 3 + -ang w₁ * ((w₀ : ℝ) / (w₁ : ℝ)) = π / 6 + (π / 6 - ang w₁ * ((w₀ : ℝ) / (w₁ : ℝ))) by ring,
      show π / 3 + (β₁ - ang w₁) * ((w₀ : ℝ) / (w₁ : ℝ)) = π / 6 + (π / 6 - ang w₁ * ((w₀ : ℝ) / (w₁ : ℝ))) + β₁ * ((w₀ : ℝ) / (w₁ : ℝ)) by ring,
      show π / 3 + (β₂ - ang w₁) * ((w₀ : ℝ) / (w₁ : ℝ)) = π / 6 + (π / 6 - ang w₁ * ((w₀ : ℝ) / (w₁ : ℝ))) + β₂ * ((w₀ : ℝ) / (w₁ : ℝ)) by ring]
    exact k0
  · rw [← e1]
    have k1 := c1 β₁ β₂ y0 y1 z0 z1 (by
      show 3 * ang (1048576 - w₁) + _ + _ ≤ _
      rw [ang_low hw]
      linarith)
    simp only at k1
    rw [Tree_.RClaim, ang_low hw] at k1
    rw [show π / 3 + -ang w₁ * 1 = π / 6 + (π / 6 - ang w₁) by ring, show π / 3 + (β₁ - ang w₁) * 1 = π / 6 + (π / 6 - ang w₁) + β₁ by ring,
      show π / 3 + (β₂ - ang w₁) * 1 = π / 6 + (π / 6 - ang w₁) + β₂ by ring]
    exact k1
theorem unitT_ok (hK : Three ws K.cast) (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) {w₀ w₁ : ℕ} (h0 : 0 < w₀) (h01 : w₀ < w₁) (hw : w₁ ≤ 1048576)
    (hW : θq * (w₁ : ℚ) ≤ 1 / 25) : ∀ (T : BT) (u₀ u₁ v₀ v₁ : ℕ), unitT K S w₀ w₁ T u₀ u₁ v₀ v₁ = true → Rays (tablePhi ws) w₀ w₁ u₀ u₁ v₀ v₁
  | .o, u₀, u₁, v₀, v₁, h => by
    intro β₁ β₂ y0 y1 z0 z1 hyz hb
    exfalso
    simp only [unitT, Bool.or_eq_true, decide_eq_true_eq] at h
    have h1 := ang1_pos
    rcases h with h | h
    · have h2 := Tree_.ang_lt h
      linarith
    · have h2 := Tree_.ang_lt h
      rw [ang_eq (3 * w₁), ang_eq (u₀ + 2 * v₀)] at h2
      rw [ang_eq u₀] at y0
      rw [ang_eq v₀] at z0
      rw [ang_eq w₁] at hb
      push_cast at h2
      nlinarith
  | .l k x, u₀, u₁, v₀, v₁, h => leafU_ok hK hS h0 h01 hw hW h
  | .u x a b, u₀, u₁, v₀, v₁, h => by
    simp only [unitT, Bool.and_eq_true] at h
    intro β₁ β₂ y0 y1 z0 z1 hyz hb
    rcases le_total β₁ (ang x) with hx | hx
    · exact unitT_ok hK hS h0 h01 hw hW a _ _ _ _ h.1 β₁ β₂ y0 hx z0 z1 hyz hb
    · exact unitT_ok hK hS h0 h01 hw hW b _ _ _ _ h.2 β₁ β₂ hx y1 z0 z1 hyz hb
  | .v x a b, u₀, u₁, v₀, v₁, h => by
    simp only [unitT, Bool.and_eq_true] at h
    intro β₁ β₂ y0 y1 z0 z1 hyz hb
    rcases le_total β₂ (ang x) with hx | hx
    · exact unitT_ok hK hS h0 h01 hw hW a _ _ _ _ h.1 β₁ β₂ y0 y1 z0 hx hyz hb
    · exact unitT_ok hK hS h0 h01 hw hW b _ _ _ _ h.2 β₁ β₂ y0 y1 hx z1 hyz hb
theorem unit_step (hK : Three ws K.cast) {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {w₀ w₁ : ℕ} {T : BT} (h : unitB K (Cov_.insRecs R) w₀ w₁ T = true)
    (ht : Ray_.Top (tablePhi ws) w₀) : Ray_.Top (tablePhi ws) w₁ := by
  simp only [unitB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h01⟩, hW⟩, hT⟩ := h
  have hw1 : (0 : ℝ) < (w₁ : ℝ) := by exact_mod_cast h0.trans h01
  have hw : w₁ ≤ 1048576 := by
    have h1 : (w₁ : ℚ) ≤ 1048576 := by
      rw [θq] at hW
      linarith
    exact_mod_cast h1
  have hr := unitT_ok hK (Cov_.insRecs_all R hR) h0 h01 hw hW T _ _ _ _ hT
  intro x y z hx hxw hy hyz hzb
  by_cases hin : π / 6 - ang w₀ ≤ x
  · exact ht x y z hx hin hy hyz hzb
  have hin' : x < π / 6 - ang w₀ := not_le.1 hin
  have hW0 : 0 < ang w₁ := by
    rw [ang_eq]
    exact mul_pos ang1_pos hw1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (π / 6 - x) / ang w₁ := ⟨_, rfl⟩
  have hsW : ang w₁ * s = π / 6 - x := by
    rw [hs]
    field_simp
  have hw0' := Tree_.ang_nonneg w₀
  have s0 : 0 < s := by
    rw [hs]
    exact div_pos (by linarith) hW0
  have s1 : s ≤ 1 := by
    rw [hs, div_le_one hW0]
    linarith
  have sl : (w₀ : ℝ) / (w₁ : ℝ) ≤ s := by
    rw [div_le_iff₀ hw1]
    have e1 : ang 1 * (w₀ : ℝ) ≤ ang 1 * (s * (w₁ : ℝ)) := by
      rw [← ang_eq w₀, show ang 1 * (s * (w₁ : ℝ)) = ang 1 * (w₁ : ℝ) * s by ring, ← ang_eq w₁, hsW]
      linarith
    exact le_of_mul_le_mul_left e1 ang1_pos
  have ey : y / s * s = y := by field_simp
  have ez : z / s * s = z := by field_simp
  have hz0 : 0 ≤ z := hy.trans hyz
  have b1 : 0 ≤ y / s := by positivity
  have b12 : y / s ≤ z / s := by gcongr
  have b3 : y / s + 2 * (z / s) ≤ 3 * ang w₁ := by
    have k : (y / s + 2 * (z / s)) * s ≤ 3 * ang w₁ * s := by
      rw [add_mul, mul_assoc, ey, ez, mul_assoc, hsW]
      linarith
    exact le_of_mul_le_mul_right k s0
  have eh : 3 / 2 * ang w₁ ≤ ang (Ray_.hw w₁) := by
    have i1 : 3 * w₁ ≤ 2 * Ray_.hw w₁ := by
      change 3 * w₁ ≤ 2 * ((3 * w₁ + 1) / 2)
      omega
    have i2 := Tree_.ang_mono i1
    rw [ang_eq (3 * w₁), ang_eq (2 * Ray_.hw w₁)] at i2
    rw [ang_eq w₁, ang_eq (Ray_.hw w₁)]
    push_cast at i2
    linarith
  have a0 : ang 0 = 0 := by simp [ang]
  have h1 := hr (y / s) (z / s) (by rw [a0]; exact b1) (by linarith) (by rw [a0]; linarith) (by linarith) b12 b3 s sl s1
  have e1 : π / 3 + -ang w₁ * s = π / 6 + x := by
    rw [neg_mul, hsW]
    ring
  have e2 : ∀ t : ℝ, t / s * s = t → π / 3 + (t / s - ang w₁) * s = π / 6 + x + t := fun t ht => by
    rw [sub_mul, ht, hsW]
    ring
  rw [e1, e2 y ey, e2 z ez] at h1
  exact h1
theorem top_of_raysB {C : StepConst} {KL : LConst} (hKL : KL.Is C) (hC : StepBounds ws C) {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {w : ℕ} (hw : 0 < w)
    {l : List (ℕ × ℕ)} (h : raysB KL R w l = true) : Ray_.Top (tablePhi ws) w := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  exact (Ray_.raysT_ok hKL hC (Cov_.insRecs_all R hR) l w (ble_iff.1 h1) h2).resolve_right hw.ne'
theorem cov_of_top {Φ : R2d → R2d → ℝ} {w : ℕ} (hw : w ≤ 1048576) (ht : Ray_.Top Φ w) (a₁ u₀ u₁ v₀ v₁ : ℕ) : Cov Φ (1048576 - w) a₁ u₀ u₁ v₀ v₁ := by
  intro x y z hm hx hy hyz hzb
  have hx0 : ang (1048576 - w) ≤ x := Tree_.lower hx hm.x0
  rw [ang_low hw] at hx0
  exact ht x y z hx hx0 hy hyz hzb
end
end
end E99Hoop.Slim.W3
end

section -- E99Hoop.Slim.W3.RayZero
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Tree_ E99Hoop.Slim.S04
namespace E99Hoop.Slim.W3
noncomputable section
def sZ {F : Type} [Field F] (D b : F) : SB F := shortZ (slow (866 / 1000) (shortZ 1 D b).U) D b
def fZ {F : Type} [Field F] (D t l : F) : SB F := farZ (slow (1 / 2) (farZ 1 D t l).U) D t l
def rnZ {F : Type} [Field F] [LinearOrder F] (θ x₀ x₁ y₀ y₁ z₀ z₁ : F) : RN F where
  n1 := sZ (θ * x₁) (θ * y₁)
  n2 := sZ (θ * x₁) (θ * z₁)
  n3 := fZ (θ * x₁) (θ * (y₁ + z₁)) (θ * max |y₀ + z₀ - x₁| |y₁ + z₁ - x₀|)
  q1 := θ * (x₁ + y₁)
  q2 := θ * (x₁ + z₁)
  q3 := θ * (2 * x₁ + y₁ + z₁)
  l3 := θ * max |y₀ + z₀ - x₁| |y₁ + z₁ - x₀|
  t1p := θ * (x₁ + y₁ + z₁)
  t1m := θ * max |x₀ + z₀ - y₁| |x₁ + z₁ - y₀|
  t2p := θ * max |x₀ + y₀ - z₁| |x₁ + y₁ - z₀|
  t2m := θ * (x₁ + y₁ + z₁)
theorem excess_zero : excess (π / 6) (π / 6) (π / 6) = 0 := by
  rw [excess, circR_thirty, Real.sin_pi_div_six, show π - π / 6 - π / 6 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  ring
theorem sZ_ok {D b Δ β : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ D) (h2 : 0 ≤ β) (h3 : β ≤ b) (hD : D ≤ 1 / 20) (hb : b ≤ 1 / 20) (hU : (shortZ 1 D b).U < 1) :
    SideBd (fun s : ℝ => circR (π / 6 + Δ * s) * Real.sin (π / 6 + (Δ + β) * s)) (sZ D b) (-β) := by
  have hD0 : 0 ≤ D := h0.trans h1
  have hb0 : 0 ≤ b := h2.trans h3
  have hU0 : 0 ≤ (shortZ 1 D b).U := by
    simp only [shortZ, mkSB]
    positivity
  obtain ⟨s0, s1⟩ := slow_ok (r := 866 / 1000) (by norm_num) (show (shortZ 1 D b).U ^ 2 < 1 by nlinarith)
  exact shortZ_ok (slow (866 / 1000) (shortZ 1 D b).U) D b Δ β h0 h1 h2 h3 hD hb s0 s1
theorem fZ_ok {D t l Δ σ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ D) (h2 : 0 ≤ σ) (h3 : σ ≤ t) (h4 : |σ - Δ| ≤ l) (hD : D ≤ 1 / 20) (ht : t ≤ 1 / 10) (hU : (farZ 1 D t l).U < 1) :
    SideBd (fun s : ℝ => circR (π / 6 + Δ * s) * Real.sin (π / 3 + (2 * Δ + σ) * s)) (fZ D t l) (Δ - σ) := by
  have hD0 : 0 ≤ D := h0.trans h1
  have ht0 : 0 ≤ t := h2.trans h3
  have hl0 : 0 ≤ l := (abs_nonneg _).trans h4
  have hU0 : 0 ≤ (farZ 1 D t l).U := by
    simp only [farZ, mkSB]
    positivity
  obtain ⟨s0, s1⟩ := slow_ok (r := 1 / 2) (by norm_num) (show (farZ 1 D t l).U ^ 2 < 1 by nlinarith)
  exact farZ_ok (slow (1 / 2) (farZ 1 D t l).U) D t l Δ σ h0 h1 h2 h3 h4 hD ht s0 s1
set_option maxHeartbeats 800000 in
theorem zero_box {ws : List WaveCoef} {K : K3 ℝ} (hK : Three ws K) {θ' θ x₀ x₁ y₀ y₁ z₀ z₁ X Y Z : ℝ} (h0' : 0 < θ') (hθ : θ' ≤ θ) (hx0 : 0 ≤ x₀) (hy0 : 0 ≤ y₀)
    (hz0 : 0 ≤ z₀) (i0 : θ' * x₀ ≤ X) (i1 : X ≤ θ' * x₁) (j0 : θ' * y₀ ≤ Y) (j1 : Y ≤ θ' * y₁) (k0 : θ' * z₀ ≤ Z) (k1 : Z ≤ θ' * z₁) (hD : θ * x₁ ≤ 1 / 20)
    (hY : θ * y₁ ≤ 1 / 20) (hZ : θ * z₁ ≤ 1 / 20) (hU1 : (shortZ 1 (θ * x₁) (θ * y₁)).U < 1) (hU2 : (shortZ 1 (θ * x₁) (θ * z₁)).U < 1)
    (hU3 : (farZ 1 (θ * x₁) (θ * (y₁ + z₁)) (θ * max |y₀ + z₀ - x₁| |y₁ + z₁ - x₀|)).U < 1) {l m₀ m₁ κ L : ℝ} (l0 : 0 < l) (l1 : l < 1)
    (hL : (1 - l) ^ 2 / 24 * rayP K (rnZ θ x₀ x₁ y₀ y₁ z₀ z₁) ≤ L) (e0 : κ ^ 2 * L * l ≤ m₀) (e1 : (2 - κ) ^ 2 * L ≤ m₁)
    (c0 : RClaim (tablePhi ws) (X * l) (Y * l) (Z * l) m₀) (c1 : RClaim (tablePhi ws) X Y Z m₁) {s : ℝ} (s0 : l ≤ s) (s1 : s ≤ 1) :
    RClaim (tablePhi ws) (X * s) (Y * s) (Z * s) 0 := by
  have hpi := Real.pi_gt_three
  have h0 : 0 ≤ θ' := h0'.le
  have b0 : 0 ≤ X := (mul_nonneg h0 hx0).trans i0
  have b1 : 0 ≤ Y := (mul_nonneg h0 hy0).trans j0
  have b2 : 0 ≤ Z := (mul_nonneg h0 hz0).trans k0
  have up : ∀ {x c : ℝ}, x ≤ θ' * c → 0 ≤ x → x ≤ θ * c := fun {x c} i1 i2 => by
    have hc : 0 ≤ c := by
      by_contra hc
      have := mul_neg_of_pos_of_neg h0' (not_le.1 hc)
      linarith
    exact i1.trans (mul_le_mul_of_nonneg_right hθ hc)
  have ua : ∀ {x c : ℝ}, x ≤ θ' * c → 0 ≤ x → |x| ≤ θ * c := fun {x c} i1 i2 => by
    rw [abs_of_nonneg i2]
    exact up i1 i2
  have far : |Y + Z - X| ≤ θ * max |y₀ + z₀ - x₁| |y₁ + z₁ - x₀| := lin_le h0 hθ (by linarith) (by linarith)
  have x1 := up i1 b0
  have y1 := up j1 b1
  have z1 := up k1 b2
  have t1 := sZ_ok b0 x1 b1 y1 hD hY hU1
  have t2 := sZ_ok b0 x1 b2 z1 hD hZ hU2
  have t3 := fZ_ok (σ := Y + Z) b0 x1 (by linarith) (up (c := y₁ + z₁) (by linarith) (by linarith)) far hD (by linarith) hU3
  have hok : (rnZ θ x₀ x₁ y₀ y₁ z₀ z₁).Ok (X + Y) (X + Z) (-Y) (-Z) (X - (Y + Z)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ua (c := x₁ + y₁) (by linarith) (by linarith)
    · exact ua (c := x₁ + z₁) (by linarith) (by linarith)
    · exact ua (c := 2 * x₁ + y₁ + z₁) (by linarith) (by linarith)
    · show |X - (Y + Z)| ≤ θ * max |y₀ + z₀ - x₁| |y₁ + z₁ - x₀|
      rw [abs_sub_comm]
      exact far
    · rw [show -(X + Z) + -Y = -(X + Y + Z) by ring, abs_neg]
      exact ua (c := x₁ + y₁ + z₁) (by linarith) (by linarith)
    · rw [show -(X + Z) - -Y = -(X + Z - Y) by ring, abs_neg]
      exact lin_le h0 hθ (by linarith) (by linarith)
    · exact lin_le h0 hθ (by linarith) (by linarith)
    · exact ua (c := x₁ + y₁ + z₁) (by linarith) (by linarith)
  have pos : ∀ {β t : ℝ}, 0 ≤ β → β ≤ 1 / 20 → 0 ≤ t → t ≤ 1 → 0 < Real.sin (π / 6 + (X + β) * t) := fun {β t} i0 i1 i2 i3 => by
    have k1 : 0 ≤ (X + β) * t := by positivity
    have k2 : (X + β) * t ≤ X + β := mul_le_of_le_one_right (add_nonneg b0 i0) i3
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hR : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → 0 < circR (π / 6 + X * t) := fun {t} i2 i3 => by
    have k := pos (β := 0) le_rfl (by norm_num) i2 i3
    rw [add_zero] at k
    rw [circR]
    positivity
  have h := ray_claim hK t1 t2 (t3.congr fun t => ?_) hok
    (fun t i0 i1 => ⟨mul_pos (hR i0 i1) (pos b1 (y1.trans hY) i0 i1), mul_pos (hR i0 i1) (pos b2 (z1.trans hZ) i0 i1), ?_⟩) (fun O ω => ?_) l0 l1 hL e0 e1
    (show Claim (tablePhi ws) (π / 6 + X * l) (π / 6 + (X + Y) * l) (π / 6 + (X + Z) * l) m₀ by
      rw [RClaim] at c0
      rw [show π / 6 + (X + Y) * l = π / 6 + X * l + Y * l by ring, show π / 6 + (X + Z) * l = π / 6 + X * l + Z * l by ring]
      exact c0)
    (show Claim (tablePhi ws) (π / 6 + X * 1) (π / 6 + (X + Y) * 1) (π / 6 + (X + Z) * 1) m₁ by
      rw [RClaim] at c1
      rw [show π / 6 + (X + Y) * 1 = π / 6 + X + Y by ring, show π / 6 + (X + Z) * 1 = π / 6 + X + Z by ring, mul_one]
      exact c1) s0 s1
  · rw [RClaim]
    rw [show π / 6 + (X + Y) * s = π / 6 + X * s + Y * s by ring, show π / 6 + (X + Z) * s = π / 6 + X * s + Z * s by ring] at h
    exact h
  · rw [show π - (π / 6 + (X + Y) * t) - (π / 6 + (X + Z) * t) = π - (π / 3 + (2 * X + (Y + Z)) * t) by ring, Real.sin_pi_sub]
  · have k1 : 0 ≤ (X + Y) * t := by positivity
    have k2 : (X + Y) * t ≤ X + Y := mul_le_of_le_one_right (add_nonneg b0 b1) i1
    have k3 : 0 ≤ (X + Z) * t := by positivity
    have k4 : (X + Z) * t ≤ X + Z := mul_le_of_le_one_right (add_nonneg b0 b2) i1
    exact mul_pos (hR i0 i1) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · rw [Tip5.Geo_.circ_zero, excess_zero]
def seg {F : Type} [Field F] [LinearOrder F] (m₀ m₁ L t₀ t₁ : F) : F :=
  let σ : F := (t₀ + t₁) / 2
  min ((1 - t₀) * m₀ + t₀ * m₁ - 4 * L * (σ ^ 2 + t₀ * (1 - 2 * σ))) ((1 - t₁) * m₀ + t₁ * m₁ - 4 * L * (σ ^ 2 + t₁ * (1 - 2 * σ)))
theorem seg_le {m₀ m₁ L t₀ t₁ t : ℝ} (hL : 0 ≤ L) (h0 : t₀ ≤ t) (h1 : t ≤ t₁) : seg m₀ m₁ L t₀ t₁ ≤ (1 - t) * m₀ + t * m₁ - 4 * L * (t * (1 - t)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (t₀ + t₁) / 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = m₁ - m₀ - 4 * L * (1 - 2 * σ) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = m₀ - 4 * L * σ ^ 2 := ⟨_, rfl⟩
  have e0 : (1 - t₀) * m₀ + t₀ * m₁ - 4 * L * (σ ^ 2 + t₀ * (1 - 2 * σ)) = d + t₀ * c := by rw [hc, hd]; ring
  have e1 : (1 - t₁) * m₀ + t₁ * m₁ - 4 * L * (σ ^ 2 + t₁ * (1 - 2 * σ)) = d + t₁ * c := by rw [hc, hd]; ring
  have e2 : (1 - t) * m₀ + t * m₁ - 4 * L * (t * (1 - t)) = d + t * c + 4 * L * (t - σ) ^ 2 := by rw [hc, hd]; ring
  have k : 0 ≤ 4 * L * (t - σ) ^ 2 := by positivity
  have es : seg m₀ m₁ L t₀ t₁ = min (d + t₀ * c) (d + t₁ * c) := by
    simp only [seg]
    rw [← hσ, e0, e1]
  rw [es, e2]
  rcases le_total 0 c with hc0 | hc0
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)
theorem seg_line {p q x M m₀ m₁ L t₀ t₁ : ℝ} (hpq : p < q) (hM : 0 ≤ M) (hL : (q - p) ^ 2 / 8 * M ≤ L) (h0 : t₀ * (q - p) ≤ x - p) (h1 : x - p ≤ t₁ * (q - p))
    (hx0 : p ≤ x) (hx1 : x ≤ q) : seg m₀ m₁ L t₀ t₁ ≤ ((q - x) * m₀ + (x - p) * m₁) / (q - p) - M * ((x - p) * (q - x)) / 2 := by
  have hw : 0 < q - p := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (x - p) / (q - p) := ⟨_, rfl⟩
  have ex : x - p = t * (q - p) := by
    rw [ht]
    field_simp
  have ey : q - x = (1 - t) * (q - p) := by linarith
  have L0 : 0 ≤ L := le_trans (by positivity) hL
  have t0 : 0 ≤ t := by
    rw [ht]
    exact div_nonneg (by linarith) hw.le
  have t1 : t ≤ 1 := by
    rw [ht, div_le_one hw]
    linarith
  rw [ex] at h0 h1
  refine (seg_le L0 (le_of_mul_le_mul_right h0 hw) (le_of_mul_le_mul_right h1 hw)).trans ?_
  rw [ex, ey]
  have e1 : ((1 - t) * (q - p) * m₀ + t * (q - p) * m₁) / (q - p) = (1 - t) * m₀ + t * m₁ := by field_simp
  have e2 : M * (t * (q - p) * ((1 - t) * (q - p))) / 2 = 4 * ((q - p) ^ 2 / 8 * M) * (t * (1 - t)) := by ring
  rw [e1, e2]
  have k := mul_le_mul_of_nonneg_right hL (mul_nonneg t0 (by linarith : 0 ≤ 1 - t))
  linarith
section lines
variable {ws : List WaveCoef} {C : StepConst}
theorem segU (hC : StepBounds ws C) (hB : LineBLemma ws C) {x v y z m₀ m₁ L t₀ t₁ : ℝ} (hx : 0 ≤ x) (hv : 0 < v) (hz : 0 ≤ z) (hsum : 3 * x + v + z ≤ π / 2)
    (hL : v ^ 2 / 8 * boundB C (circR (π / 6 + x)) ≤ L) (c0 : RClaim (tablePhi ws) x 0 z m₀) (c1 : RClaim (tablePhi ws) x v z m₁) (h0 : t₀ * v ≤ y) (h1 : y ≤ t₁ * v)
    (y0 : 0 ≤ y) (y1 : y ≤ v) : RClaim (tablePhi ws) x y z (seg m₀ m₁ L t₀ t₁) := by
  have hpi := Real.pi_pos
  have h := hB (π / 6 + x) (π / 6 + x + z) (π / 6 + x + 0) (π / 6 + x + v) m₀ m₁ (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) c0 c1 (π / 6 + x + y) (by linarith) (by linarith)
  refine E99Hoop.PairCert.Claim.mono h ?_
  have e : π / 6 + x + v - (π / 6 + x + 0) = v := by ring
  have e' : π / 6 + x + y - (π / 6 + x + 0) = y := by ring
  exact seg_line (by linarith) (boundB_nonneg hC (circR_nonneg (by linarith) (by linarith)).1) (by rwa [e]) (by rwa [e, e']) (by rwa [e, e']) (by linarith) (by linarith)
theorem segV (hC : StepBounds ws C) (hB : LineBLemma ws C) {x v y z m₀ m₁ L t₀ t₁ : ℝ} (hx : 0 ≤ x) (hv : 0 < v) (hy : 0 ≤ y) (hsum : 3 * x + y + v ≤ π / 2)
    (hL : v ^ 2 / 8 * boundB C (circR (π / 6 + x)) ≤ L) (c0 : RClaim (tablePhi ws) x y 0 m₀) (c1 : RClaim (tablePhi ws) x y v m₁) (h0 : t₀ * v ≤ z) (h1 : z ≤ t₁ * v)
    (z0 : 0 ≤ z) (z1 : z ≤ v) : RClaim (tablePhi ws) x y z (seg m₀ m₁ L t₀ t₁) := by
  have hpi := Real.pi_pos
  have turn : ∀ ζ μ : ℝ, RClaim (tablePhi ws) x y ζ μ →
      Claim (tablePhi ws) (π / 6 + x) (π - (π / 6 + x + y) - (π / 6 + x + ζ)) (π / 6 + x + y) μ := by
    intro ζ μ hc
    have h2 := (E99Hoop.PairCert.Claim.rot (E99Hoop.PairCert.Claim.rot hc))
    rwa [show π - (π / 6 + x + ζ) - (π - (π / 6 + x + y) - (π / 6 + x + ζ)) = π / 6 + x + y by ring] at h2
  have h := hB (π / 6 + x) (π / 6 + x + y) (π - (π / 6 + x + y) - (π / 6 + x + v)) (π - (π / 6 + x + y) - (π / 6 + x + 0)) m₁ m₀ (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (turn _ _ c1) (turn _ _ c0) (π - (π / 6 + x + y) - (π / 6 + x + z)) (by linarith)
    (by linarith)
  have h2 := E99Hoop.PairCert.Claim.rot h
  rw [show π - (π - (π / 6 + x + y) - (π / 6 + x + z)) - (π / 6 + x + y) = π / 6 + x + z by ring] at h2
  refine E99Hoop.PairCert.Claim.mono h2 ?_
  have h3 := seg_line (p := 0) (q := v) (x := z) (M := boundB C (circR (π / 6 + x))) (L := L) (m₀ := m₀) (m₁ := m₁) (t₀ := t₀) (t₁ := t₁) hv
    (boundB_nonneg hC (circR_nonneg (by linarith : π / 6 ≤ π / 6 + x) (by linarith)).1) (by rwa [sub_zero]) (by rwa [sub_zero, sub_zero]) (by rwa [sub_zero, sub_zero]) z0 z1
  refine h3.trans (le_of_eq ?_)
  rw [show π - (π / 6 + x + y) - (π / 6 + x + 0) - (π - (π / 6 + x + y) - (π / 6 + x + v)) = v - 0 by ring]
  ring
theorem segA (hC : StepBounds ws C) (hF : FourBounds ws C) (hA : LineALemma ws C) {a v x y z m₀ m₁ L t₀ t₁ : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (hyv : y ≤ v)
    (hz : 0 ≤ z) (hzv : z ≤ v) (hsum : 3 * a + (v + v) ≤ π / 2) (hv : v < π / 3) (hL : a ^ 2 / 8 * boundA C (π / 6) (π / 6 + a) v v 0 (v + v) ≤ L)
    (c0 : RClaim (tablePhi ws) 0 y z m₀) (c1 : RClaim (tablePhi ws) a y z m₁) (h0 : t₀ * a ≤ x) (h1 : x ≤ t₁ * a) (x0 : 0 ≤ x) (x1 : x ≤ a) :
    RClaim (tablePhi ws) x y z (seg m₀ m₁ L t₀ t₁) := by
  have hpi := Real.pi_pos
  have h := hA (π / 6) (π / 6 + a) y z v v 0 (v + v) m₀ m₁ le_rfl (by linarith) hy hyv hz hzv le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by rw [RClaim] at c0; rwa [add_zero] at c0) c1 (π / 6 + x) (by linarith) (by linarith)
  refine E99Hoop.PairCert.Claim.mono h ?_
  have e : π / 6 + a - π / 6 = a := by ring
  have e' : π / 6 + x - π / 6 = x := by ring
  exact seg_line (by linarith) (boundA_nonneg hC hF le_rfl (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith) (by linarith))
    (by rwa [e]) (by rwa [e, e']) (by rwa [e, e']) (by linarith) (by linarith)
end lines
end
end E99Hoop.Slim.W3
end
