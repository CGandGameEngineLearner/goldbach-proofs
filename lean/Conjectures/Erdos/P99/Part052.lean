import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part020
import Conjectures.Erdos.P99.Part031
import Conjectures.Erdos.P99.Part041
import Conjectures.Erdos.P99.Part044
import Conjectures.Erdos.P99.Part050
import Conjectures.Erdos.P99.Part051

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

section -- E99Hoop.Slim.S04.PanNumDef
open E99Hoop.PairCert
namespace E99Hoop.Slim.S04
noncomputable section
namespace Num_
def mulL (x y : Nat) : Nat := Nat.shiftRight (Nat.mul x y) 100
def divL (x y : Nat) : Nat := Nat.div (Nat.shiftLeft x 100) y
def unN (sU x : Nat) : Nat := Nat.div (Nat.shiftLeft x 99) sU
def mxN (x y : Nat) : Nat := letN x (fun x : Nat => letN y (fun y : Nat => maxN x y))
def quartN (cn : KConst) (T b2 b3 b4 Z1 Z2 Z3 Z4 : Nat) : Nat :=
  letN Z1 (fun Z1 : Nat => letN Z2 (fun Z2 : Nat => letN Z3 (fun Z3 : Nat => letN Z4 (fun Z4 : Nat =>
    letN (mulN T T) (fun t2 : Nat => letN (mulN Z1 Z1) (fun z2 : Nat =>
      Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
        (Nat.mul cn.k40 (mulN t2 t2))
        (cmN 275665 1000000 (Nat.add (Nat.add (Nat.mul 6 (Nat.mul cn.k31 (mulN t2 b2)))
          (Nat.mul cn.k21 (Nat.add (Nat.mul 3 (mulN b2 b2)) (Nat.mul 4 (mulN T b3))))) (Nat.mul cn.k11 b4))))
        (Nat.mul 4 (mulN Z1 (Nat.add (Nat.add (Nat.mul cn.k31 (mulN t2 T)) (Nat.mul 3 (Nat.mul cn.k21 (mulN T b2)))) (Nat.mul cn.k11 b3)))))
        (Nat.mul 6 (Nat.add (mulN t2 (Nat.add (Nat.mul cn.k22 z2) (Nat.mul cn.k21 Z2))) (mulN b2 (Nat.add (Nat.mul cn.k12 z2) (Nat.mul cn.k11 Z2))))))
        (Nat.mul 4 (mulN T (Nat.add (Nat.add (Nat.mul cn.k13 (mulN z2 Z1)) (Nat.mul 3 (Nat.mul cn.k12 (mulN Z1 Z2)))) (Nat.mul cn.k11 Z3)))))
        (Nat.add (Nat.add (Nat.add (Nat.mul cn.k04 (mulN z2 z2)) (Nat.mul 6 (Nat.mul cn.k03 (mulN z2 Z2))))
          (Nat.mul cn.k02 (Nat.add (Nat.mul 3 (mulN Z2 Z2)) (Nat.mul 4 (mulN Z1 Z3))))) (Nat.mul cn.k01 Z4))))))))
def ejN (v b2 b3 b4 : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  letN (mulN v v) (fun v2 : Nat => letN (Nat.add v2 b2) (fun e2 : Nat => letN (Nat.add (mulN v (Nat.add v2 (Nat.mul 3 b2))) b3) (fun e3 : Nat =>
    letN (Nat.add (Nat.add (Nat.add (mulN v2 (Nat.add v2 (Nat.mul 6 b2))) (Nat.mul 3 (mulN b2 b2))) (Nat.mul 4 (mulN v b3))) b4) (fun e4 : Nat => f e2 e3 e4))))
def sideN (cn : KConst) (v w b2 b3 b4 : Nat) : Nat :=
  ejN v b2 b3 b4 (fun e2 e3 e4 : Nat => ejN w b2 b3 b4 (fun f2 f3 f4 : Nat =>
    Nat.add (Nat.add (Nat.add (quartN cn v b2 b3 b4 v e2 e3 e4) (quartN cn w b2 b3 b4 w f2 f3 f4))
      (quartN cn v b2 b3 b4 (Nat.add (Nat.mul 2 w) v) (Nat.add (Nat.mul 2 f2) e2) (Nat.add (Nat.mul 2 f3) e3) (Nat.add (Nat.mul 2 f4) e4)))
      (quartN cn w b2 b3 b4 (Nat.add (Nat.mul 2 v) w) (Nat.add (Nat.mul 2 e2) f2) (Nat.add (Nat.mul 2 e3) f3) (Nat.add (Nat.mul 2 e4) f4))))
def polL (k q : Nat) : Nat := Nat.add (Nat.add (Nat.add (Nat.mul 4 q) (Nat.mul 4 (mulL q q))) (Nat.mul 9 k)) (Nat.mul 6 (mulL k q))
def polU (k q : Nat) : Nat := Nat.add (Nat.add (Nat.add (Nat.mul 4 q) (Nat.mul 4 (mulN q q))) (Nat.mul 9 k)) (Nat.mul 6 (mulN k q))
def pieceN (cn : KConst) (kU kL co cL v w : Nat) : Nat :=
  letN (letN (cosq co) isqN) (fun i : Nat => letN (mulN co co) (fun qU : Nat => letN (mulL cL cL) (fun qL : Nat =>
    letN (mulN i i) (fun i2 : Nat => letN (mulN i2 i2) (fun i4 : Nat => letN (mulN (mulN kU co) (mulN i2 i)) (fun b2 : Nat =>
      letN (mulN (mulN (mulN kU (mxN (Nat.sub v DD) (Nat.sub w DD))) (Nat.add DD (Nat.mul 2 qU))) i4) (fun b3 : Nat =>
        letN (mulN (mulN b2 i4) (mxN (Nat.sub (Nat.mul 8 DD) (polL kL qL)) (Nat.sub (polU kU qU) (Nat.mul 8 DD)))) (fun b4 : Nat =>
          sideN cn v w b2 b3 b4))))))))
def ptN (sL sU RU x : Nat) (f : Nat → Nat → Nat → Nat → Bool) : Bool :=
  @Cs.rec (fun _ => Bool) (fun c s : Nat => letN c (fun c : Nat => letN s (fun s : Nat =>
      letN (ovN sL (upN s)) (fun cU : Nat => letN (unN sU (loN s)) (fun cL : Nat => letN (cosq cU) (fun X : Nat =>
        andB (andB (Nat.ble x 6291456) (Nat.ble 1 X))
          (letN (Nat.add DD (mulN (mulN RU (upN c)) (isqN X))) (fun p : Nat => letN (Nat.sub DD (divL (unN sU (loN c)) (rtN (Nat.sub DD (mulL cL cL))))) (fun m : Nat =>
            @Bool.rec (fun _ => Bool) (f cU cL p m) (f cU cL m p) (Nat.ble x 3145728))))))))))
    (letN (ifN (Nat.ble x 3145728) x (Nat.sub 6291456 x)) csU)
def goS (cn : KConst) (sL sU RU kU kL st x1 : Nat) (ih : Nat → Nat → Nat → Nat → Nat → Bool) (y cU cL p acc : Nat) : Bool :=
  letN (letN (Nat.add y st) (fun z : Nat => minN z x1)) (fun y1 : Nat => ptN sL sU RU y1 (fun cU' cL' m' p' : Nat =>
    letN (ifN (andB (Nat.ble y 3145728) (Nat.ble 3145728 y1)) RU (maxN cU cU')) (fun co : Nat =>
      letN (mxN acc (pieceN cn kU kL co (minN cL cL') m' p)) (fun acc : Nat => ih y1 cU' cL' p' acc))))
def goN (cn : KConst) (sL sU RU kU kL st x1 : Nat) (k : Nat → Bool) (n : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Bool) (fun y _ _ _ acc => andB (Nat.ble x1 y) (k acc)) (fun _ ih => goS cn sL sU RU kU kL st x1 ih) n
def finN (RU acc : Nat) : Nat := Nat.add (cmN 1 32000 acc) (cmN 1 2 (mulN RU RU))
def sideB (cn : KConst) (a sL sU RU kU kL x0 x1 n : Nat) (k : Nat → Bool) : Bool :=
  @Bool.rec (fun _ => Bool)
    (andB (andB (Nat.ble 1 kL) (Nat.ble 1 n)) (ptN sL sU RU x0 (fun cU cL _ p : Nat => letN (Nat.succ (Nat.div (Nat.sub x1 x0) n)) (fun st : Nat =>
      goN cn sL sU RU kU kL st x1 (fun acc : Nat => letN (finN RU acc) k) n x0 cU cL p 0))))
    (letN (finN RU (sideN cn 0 (Nat.mul 2 DD) 0 0 0)) k) (Nat.beq a 0)
def rhoN (sL : Nat) : Nat :=
  letN (divN DD (mulL sL sL)) (fun t : Nat => Nat.succ (Nat.succ (Nat.shiftRight (rtN (Nat.add t (rtN (Nat.mul 3 (Nat.sub t DD))))) 80)))
def e1N (cn : KConst) (n rho : Nat) : Nat := Nat.succ (Nat.div (Nat.mul 35 (turnN cn n rho)) 27)
def e2N (kk g Mc : Nat) : Nat := Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.mul 779272730 kk) (Nat.pow g 4)) Mc) (Nat.mul 4031078400000 (Nat.pow 2 20)))
end Num_
open Num_
def panErrB (cn : KConst) (p : Pan) (n1 n3 m' : Nat) : Bool :=
  letN p.a (fun a : Nat => letN p.n (fun n : Nat => letN p.g (fun g : Nat => letN p.lx (fun lx : Nat => letN p.hx (fun hx : Nat => letN p.ly (fun ly : Nat =>
    letN p.hy (fun hy : Nat => letN (Nat.add (Nat.mul 2 a) (Nat.mul g (Nat.add hx hy))) (fun z1 : Nat =>
      andB (andB (andB (Nat.ble 1 n) (Nat.ble 1 g)) (andB (Nat.ble a 1048576) (Nat.ble p.j₀ p.j₁))) (andB (andB (Nat.ble p.k₀ p.k₁) (Nat.ble z1 4194304))
        (letN (Cs.s (csU (Nat.add 1048576 a))) (fun sa : Nat => letN (loN sa) (fun sL : Nat => letN (upN sa) (fun sU : Nat => letN (ovN sL DD) (fun RU : Nat =>
          letN (letN (unN sU DD) (fun r : Nat => Nat.sub DD (mulL r r))) (fun kU : Nat => letN (cosq RU) (fun kL : Nat => letN (rhoN sL) (fun rho : Nat =>
            andB (rhoOK sa rho)
              (sideB cn a sL sU RU kU kL (Nat.add (Nat.add 1048576 a) (Nat.mul g (minN lx ly))) (Nat.add (Nat.add 1048576 a) (Nat.mul g (maxN hx hy))) n1 (fun M1 : Nat =>
                sideB cn a sL sU RU kU kL (Nat.sub 4194304 z1) (Nat.sub 4194304 (Nat.add (Nat.mul 2 a) (Nat.mul g (Nat.add lx ly)))) n3 (fun M3 : Nat =>
                  Nat.ble (Nat.add (Nat.add (Nat.mul m' (Nat.pow 2 100)) (e1N cn n rho)) (e2N (Nat.add (Nat.mul 9 p.Kx) (Nat.mul p.νx p.Ky)) g (Nat.add M1 M3)))
                    (Nat.mul p.m (Nat.pow 2 100))))))))))))))))))))))
end
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S04.PanRule
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound
namespace E99Hoop.Slim.S04
noncomputable section
namespace Pan_
theorem exists_zero_in {F F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 F F1 F2 F3 F4) {a b c d f : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hdf : d < f) (ha : F a = 0) (hb : F b = 0) (hc : F c = 0) (hd : F d = 0) (hf : F f = 0) : ∃ x : ℝ, a < x ∧ x < f ∧ F4 x = 0 := by
  obtain ⟨p1, l1, u1, z1⟩ := TurnH.rolle h.d1 hab ha hb
  obtain ⟨p2, l2, u2, z2⟩ := TurnH.rolle h.d1 hbc hb hc
  obtain ⟨p3, l3, u3, z3⟩ := TurnH.rolle h.d1 hcd hc hd
  obtain ⟨p4, l4, u4, z4⟩ := TurnH.rolle h.d1 hdf hd hf
  obtain ⟨q1, m1, v1, y1⟩ := TurnH.rolle h.d2 (u1.trans l2) z1 z2
  obtain ⟨q2, m2, v2, y2⟩ := TurnH.rolle h.d2 (u2.trans l3) z2 z3
  obtain ⟨q3, m3, v3, y3⟩ := TurnH.rolle h.d2 (u3.trans l4) z3 z4
  obtain ⟨r1, n1, w1, x1⟩ := TurnH.rolle h.d3 (v1.trans m2) y1 y2
  obtain ⟨r2, n2, w2, x2⟩ := TurnH.rolle h.d3 (v2.trans m3) y2 y3
  obtain ⟨x, k1, k2, hx⟩ := TurnH.rolle h.d4 (w1.trans n2) x1 x2
  exact ⟨x, by linarith, by linarith, hx⟩
def cb (a b c d z : ℝ) : ℝ :=
  a + ((b - a) - (c - 2 * b + a) / 2 + (d - 3 * c + 3 * b - a) / 3) * z + ((c - 2 * b + a) / 2 - (d - 3 * c + 3 * b - a) / 2) * z ^ 2 +
    (d - 3 * c + 3 * b - a) / 6 * z ^ 3
def wz (z : ℝ) : ℝ := z * (z - 1) * (z - 2) * (z - 3)
theorem wz_abs {z : ℝ} (h0 : 0 ≤ z) (h3 : z ≤ 3) : |wz z| ≤ 1 := by
  have e : wz z = (z ^ 2 - 3 * z + 1) ^ 2 - 1 := by
    rw [wz]
    ring
  have h1 : 0 ≤ z * (3 - z) := mul_nonneg h0 (by linarith)
  have h2 : z * (3 - z) ≤ 9 / 4 := by nlinarith [sq_nonneg (z - 3 / 2)]
  rw [e, abs_le]
  constructor
  · linarith [sq_nonneg (z ^ 2 - 3 * z + 1)]
  · nlinarith [mul_nonneg h1 (by linarith : 0 ≤ 9 / 4 - z * (3 - z))]
theorem cubic_core {g G1 G2 G3 G4 : ℝ → ℝ} (h : TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ s : ℝ, 0 ≤ s → s ≤ 3 → |G4 s| ≤ M) {z : ℝ}
    (h0 : 0 ≤ z) (h3 : z ≤ 3) (hz : wz z ≠ 0)
    (hx : ∀ H H1 H2 H3 H4 : ℝ → ℝ, TurnH.Chain4 H H1 H2 H3 H4 → H 0 = 0 → H 1 = 0 → H 2 = 0 → H 3 = 0 → H z = 0 → ∃ x : ℝ, 0 < x ∧ x < 3 ∧ H4 x = 0) :
    g z ≤ cb (g 0) (g 1) (g 2) (g 3) z + 1 / 24 * M := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, g z - cb (g 0) (g 1) (g 2) (g 3) z = K * wz z :=
    ⟨(g z - cb (g 0) (g 1) (g 2) (g 3) z) / wz z, (div_mul_cancel₀ _ hz).symm⟩
  have hw := wz_abs h0 h3
  generalize ha : g 0 = a at *
  generalize hb : g 1 = b at *
  generalize hc : g 2 = c at *
  generalize hd : g 3 = d at *
  have hch := h.add (TurnH.chain4_poly (-a) (-((b - a) - (c - 2 * b + a) / 2 + (d - 3 * c + 3 * b - a) / 3) + 6 * K)
    (-((c - 2 * b + a) / 2 - (d - 3 * c + 3 * b - a) / 2) - 11 * K) (-((d - 3 * c + 3 * b - a) / 6) + 6 * K) (-K))
  obtain ⟨x, x0, x3, hx4⟩ := hx _ _ _ _ _ hch (by rw [ha]; ring) (by rw [hb]; ring) (by rw [hc]; ring) (by rw [hd]; ring)
    (by rw [cb, wz] at hK; linear_combination hK)
  have hx5 : G4 x + 24 * -K = 0 := hx4
  have h4 := abs_le.1 (hM x x0.le x3.le)
  have hKa : |K| ≤ M / 24 := abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have h5 : K * wz z ≤ M / 24 * 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hKa hw (abs_nonneg _) (by linarith)
  linarith
theorem cubic_le {g G1 G2 G3 G4 : ℝ → ℝ} (h : TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ s : ℝ, 0 ≤ s → s ≤ 3 → |G4 s| ≤ M) {z : ℝ}
    (h0 : 0 ≤ z) (h3 : z ≤ 3) : g z ≤ cb (g 0) (g 1) (g 2) (g 3) z + 1 / 24 * M := by
  have hw : ∀ {y : ℝ}, y ≠ 0 → y ≠ 1 → y ≠ 2 → y ≠ 3 → wz y ≠ 0 := fun k0 k1 k2 k3 =>
    mul_ne_zero (mul_ne_zero (mul_ne_zero k0 (sub_ne_zero.2 k1)) (sub_ne_zero.2 k2)) (sub_ne_zero.2 k3)
  rcases eq_or_ne z 0 with rfl | k0
  · rw [cb]
    linarith
  rcases eq_or_ne z 1 with rfl | k1
  · rw [cb]
    linarith
  rcases eq_or_ne z 2 with rfl | k2
  · rw [cb]
    linarith
  rcases eq_or_ne z 3 with rfl | k3
  · rw [cb]
    linarith
  have p0 : 0 < z := lt_of_le_of_ne h0 k0.symm
  have p3 : z < 3 := lt_of_le_of_ne h3 k3
  refine cubic_core h hM0 hM h0 h3 (hw k0 k1 k2 k3) fun H H1 H2 H3 H4 hH z0 z1 z2 z3 zz => ?_
  rcases lt_or_gt_of_ne k1 with p1 | p1
  · exact exists_zero_in hH p0 p1 (by norm_num) (by norm_num) z0 zz z1 z2 z3
  rcases lt_or_gt_of_ne k2 with p2 | p2
  · exact exists_zero_in hH (by norm_num) p1 p2 (by norm_num) z0 z1 zz z2 z3
  · exact exists_zero_in hH (by norm_num) (by norm_num) p2 p3 z0 z1 z2 zz z3
end Pan_
theorem rule_T2 : Rule rowsT2 0 2 (1 / 24) (31 / 9) 0 3 := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
  · intro r hr
    simp only [rowsT2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [Row.raw]
  · intro r hr
    simp only [rowsT2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [Row.raw]
  · intro r hr
    simp only [rowsT2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num [Row.raw]
  · intro f F1 F2 F3 F4 M s hf hM0 hM hr z z0 z2
    rw [rowsT2, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_singleton] at hr
    obtain ⟨r0, r1, r2, r3⟩ := hr
    simp only [Row.app, Row.raw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg,
      Nat.cast_one, Nat.cast_ofNat] at r0 r1 r2 r3
    have k := Pan_.cubic_le hf hM0 (fun y h0 h3 => hM y (by simpa using h0) (by simpa using h3)) z0 (by linarith : z ≤ 3)
    have b : Pan_.cb (f 0) (f 1) (f 2) (f 3) z ≤ s :=
      le_trans (le_of_eq (by rw [Pan_.cb]; ring)) (TurnH.bernstein_le (t := z / 2) r0 r1 r2 r3 (by linarith) (by linarith))
    linarith
theorem rule_T3 : Rule rowsT3 0 3 (1 / 24) (17 / 3) 0 3 := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
  · intro r hr
    simp only [rowsT3, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [Row.raw]
  · intro r hr
    simp only [rowsT3, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [Row.raw]
  · intro r hr
    simp only [rowsT3, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num [Row.raw]
  · intro f F1 F2 F3 F4 M s hf hM0 hM hr z z0 z3
    rw [rowsT3, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_singleton] at hr
    obtain ⟨r0, r1, r2, r3⟩ := hr
    simp only [Row.app, Row.raw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg,
      Nat.cast_one, Nat.cast_ofNat] at r0 r1 r2 r3
    have k := Pan_.cubic_le hf hM0 (fun y h0 h3 => hM y (by simpa using h0) (by simpa using h3)) z0 z3
    have b : Pan_.cb (f 0) (f 1) (f 2) (f 3) z ≤ s :=
      le_trans (le_of_eq (by rw [Pan_.cb]; ring)) (TurnH.bernstein_le (t := z / 3) r0 r1 r2 r3 (by linarith) (by linarith))
    linarith
theorem rule_raw (j : ℤ) : Rule [.raw j] (j : ℝ) (j : ℝ) 0 1 j j := by
  refine ⟨?_, ?_, ⟨le_refl _, le_refl _⟩, ?_, ?_⟩
  · intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    simp [Row.raw]
  · intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    simp [Row.raw]
  · intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    simp [Row.raw]
  · intro f F1 F2 F3 F4 M s hf hM0 hM hr z z0 z1
    have r0 := hr _ (List.mem_singleton_self _)
    simp only [Row.app, Row.raw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Nat.cast_one] at r0
    have e : z = (j : ℝ) := le_antisymm z1 z0
    rw [e]
    linarith
end
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S04.Pos
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound
namespace E99Hoop.Slim.S04
noncomputable section
namespace Pos_
def num (s : List ℤ) (n : ℕ) : ℤ := ((List.range s.length).map fun j : ℕ => s.getD j 0 * s.getD (j + n) 0).sum
theorem kb_num (s : List ℤ) (n : ℕ) : kb s n = (num s n : ℝ) / (num s 0 : ℝ) := rfl
theorem list_sum (f : ℕ → ℤ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp
theorem num_eq (s : List ℤ) (n : ℕ) : num s n = ∑ j ∈ Finset.range s.length, s.getD j 0 * s.getD (j + n) 0 := list_sum _ _
theorem num_zero_pos {s : List ℤ} (h : 0 < kb s 0) : 0 < num s 0 := by
  have h1 : 0 ≤ num s 0 := by
    rw [num_eq]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  refine lt_of_le_of_ne h1 fun h2 => ?_
  rw [kb_num, ← h2] at h
  simp at h
theorem sum_ep {N : ℕ} (hN : 0 < N) (n : ℤ) (h : n.natAbs < N) :
    ∑ i ∈ Finset.range N, Pos.ep (n * ((i : ℝ) / (N : ℝ))) = if n = 0 then (N : ℂ) else 0 := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  split_ifs with h0
  · subst h0
    simp [Pos.ep_zero]
  · have h1 : ∀ i ∈ Finset.range N, Pos.ep (n * ((i : ℝ) / (N : ℝ))) = Pos.ep ((n : ℝ) / (N : ℝ)) ^ i := fun i _ => by
      rw [← Pos.ep_nat_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl h1]
    have h2 : Pos.ep ((n : ℝ) / (N : ℝ)) ≠ 1 := by
      rw [Ne, Pos.ep_eq_one_iff]
      rintro ⟨m, hm⟩
      have h3 : (n : ℝ) = (m : ℝ) * (N : ℝ) := (div_eq_iff hNr).1 hm
      have h4 : n = m * (N : ℤ) := by exact_mod_cast h3
      have h5 : n.natAbs = m.natAbs * N := by rw [h4, Int.natAbs_mul, Int.natAbs_natCast]
      rcases Nat.eq_zero_or_pos m.natAbs with h6 | h6
      · rw [h6, zero_mul] at h5
        exact h0 (Int.natAbs_eq_zero.1 h5)
      · have h7 : N ≤ m.natAbs * N := Nat.le_mul_of_pos_left N h6
        omega
    have h5 : Pos.ep ((n : ℝ) / (N : ℝ)) ^ N = 1 := by
      rw [← Pos.ep_nat_mul, Pos.ep_eq_one_iff]
      exact ⟨n, by field_simp⟩
    have h6 := geom_sum_mul (Pos.ep ((n : ℝ) / (N : ℝ))) N
    rw [h5, sub_self] at h6
    exact (mul_eq_zero.1 h6).resolve_right (sub_ne_zero.2 h2)
theorem row_sum (s : List ℤ) (j n : ℕ) :
    (∑ l ∈ Finset.range s.length, if l = j + n then s.getD j 0 * s.getD l 0 else 0) = s.getD j 0 * s.getD (j + n) 0 := by
  rw [Finset.sum_ite_eq' (Finset.range s.length) (j + n) fun l : ℕ => s.getD j 0 * s.getD l 0]
  split_ifs with h
  · rfl
  · have h1 : s.length ≤ j + n := by simpa using h
    rw [List.getD_eq_default _ _ h1, mul_zero]
theorem num_pairs (s : List ℤ) (p : ℤ) :
    (∑ j ∈ Finset.range s.length, ∑ l ∈ Finset.range s.length, if p - ((j : ℤ) - (l : ℤ)) = 0 then s.getD j 0 * s.getD l 0 else 0) =
      num s p.natAbs := by
  rw [num_eq]
  rcases le_total 0 p with hp | hp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← row_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = l + p.natAbs
    · rw [if_pos h, if_pos (by omega), mul_comm]
    · rw [if_neg h, if_neg (by omega)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← row_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l = j + p.natAbs
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
def amp (s : List ℤ) (x : ℝ) : ℂ := ∑ j ∈ Finset.range s.length, ((s.getD j 0 : ℤ) : ℂ) * Pos.ep (j * x)
def ker (s : List ℤ) (N : ℕ) (x : ℝ) (i : ℕ) : ℝ := Complex.normSq (amp s (x - (i : ℝ) / (N : ℝ))) / ((N : ℝ) * (num s 0 : ℝ))
theorem ker_nonneg {s : List ℤ} (h0 : 0 < num s 0) (N : ℕ) (x : ℝ) (i : ℕ) : 0 ≤ ker s N x i := by
  have h : (0 : ℝ) < (num s 0 : ℝ) := by exact_mod_cast h0
  exact div_nonneg (Complex.normSq_nonneg _) (by positivity)
theorem normSq_amp (s : List ℤ) (u : ℝ) : ((Complex.normSq (amp s u) : ℝ) : ℂ) =
    ∑ j ∈ Finset.range s.length, ∑ l ∈ Finset.range s.length,
      ((s.getD j 0 * s.getD l 0 : ℤ) : ℂ) * Pos.ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * u) := by
  rw [← Complex.mul_conj, amp, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_intCast, Pos.ep_conj, show (((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * u = j * u + -(l * u) by push_cast; ring, Pos.ep_add]
  push_cast
  ring
theorem pair_sum {L N : ℕ} (hN : 0 < N) (p : ℤ) (hp : L + p.natAbs ≤ N) (x : ℝ) {j l : ℕ} (hj : j < L) (hl : l < L) :
    ∑ i ∈ Finset.range N, Pos.ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * (x - (i : ℝ) / (N : ℝ))) * Pos.ep (p * ((i : ℝ) / (N : ℝ))) =
      if p - ((j : ℤ) - (l : ℤ)) = 0 then (N : ℂ) * Pos.ep (p * x) else 0 := by
  have h1 : ∀ i ∈ Finset.range N, Pos.ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * (x - (i : ℝ) / (N : ℝ))) * Pos.ep (p * ((i : ℝ) / (N : ℝ))) =
      Pos.ep ((((j : ℤ) - (l : ℤ) : ℤ) : ℝ) * x) * Pos.ep (((p - ((j : ℤ) - (l : ℤ)) : ℤ) : ℝ) * ((i : ℝ) / (N : ℝ))) := fun i _ => by
    rw [← Pos.ep_add, ← Pos.ep_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_ep hN _ (by omega)]
  split_ifs with h
  · rw [show ((j : ℤ) - (l : ℤ)) = p by omega, mul_comm]
  · rw [mul_zero]
theorem ker_sum {s : List ℤ} {N : ℕ} (hN : 0 < N) (h00 : 0 < num s 0) (p : ℤ) (hp : s.length + p.natAbs ≤ N) (x : ℝ) :
    ∑ i ∈ Finset.range N, (ker s N x i : ℂ) * Pos.ep (p * ((i : ℝ) / (N : ℝ))) = (kb s p.natAbs : ℂ) * Pos.ep (p * x) := by
  have h0 : ((num s 0 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h00.ne'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : ∑ i ∈ Finset.range N, ((Complex.normSq (amp s (x - (i : ℝ) / (N : ℝ))) : ℝ) : ℂ) * Pos.ep (p * ((i : ℝ) / (N : ℝ))) =
      (N : ℂ) * ((num s p.natAbs : ℤ) : ℂ) * Pos.ep (p * x) := by
    simp only [normSq_amp, Finset.sum_mul]
    rw [Finset.sum_comm, ← num_pairs s p, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, pair_sum hN p hp x (Finset.mem_range.1 hj) (Finset.mem_range.1 hl)]
    split_ifs
    · ring
    · simp
  have h2 : ∀ i ∈ Finset.range N, (ker s N x i : ℂ) * Pos.ep (p * ((i : ℝ) / (N : ℝ))) =
      ((Complex.normSq (amp s (x - (i : ℝ) / (N : ℝ))) : ℝ) : ℂ) * Pos.ep (p * ((i : ℝ) / (N : ℝ))) *
        (1 / ((N : ℂ) * ((num s 0 : ℤ) : ℂ))) := fun i _ => by
    rw [ker]
    push_cast
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, h1, kb_num]
  push_cast
  field_simp
theorem ker_total {s : List ℤ} {N : ℕ} (hN : 0 < N) (h00 : 0 < num s 0) (hs : s.length ≤ N) (x : ℝ) : ∑ i ∈ Finset.range N, ker s N x i = 1 := by
  have h0 : (num s 0 : ℝ) ≠ 0 := by exact_mod_cast h00.ne'
  have h := ker_sum hN h00 0 (by simpa using hs) x
  simp only [Int.cast_zero, zero_mul, Pos.ep_zero, mul_one, Int.natAbs_zero] at h
  rw [kb_num, div_self h0] at h
  exact_mod_cast h
theorem k_chg (s : List ℤ) (w : WaveCoef) : (chg s w).k = w.k := rfl
theorem E_chg (s : List ℤ) (w : WaveCoef) (z : R2d) : (chg s w).E z = w.E z := rfl
theorem trigU_chg (s : List ℤ) (w : WaveCoef) (u : R2d) :
    (chg s w).trigU u = w.trigU u / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) := by
  rw [WaveCoef.trigU, WaveCoef.trigU, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [chg]
  ring
theorem W_chg (s : List ℤ) (w : WaveCoef) (u : R2d) : (chg s w).W u = w.W u / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) := by
  rw [WaveCoef.W, WaveCoef.W, trigU_chg, k_chg]
  simp only [chg]
  ring
theorem chord_chg (s : List ℤ) (w : WaveCoef) (α A ψ : ℝ) :
    (chg s w).chord α A ψ = w.chord α A ψ / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) := by
  rw [WaveCoef.chord, WaveCoef.chord, WaveCoef.shape, WaveCoef.shape, W_chg, W_chg, E_chg, k_chg]
  ring
theorem wave_mean {s : List ℤ} {N : ℕ} (hN : 0 < N) (h00 : 0 < num s 0) (w : WaveCoef) (hp : s.length + w.p.natAbs ≤ N)
    (hq : s.length + w.q.natAbs ≤ N) (hb1 : 0 < kb s w.p.natAbs) (hb2 : 0 < kb s w.q.natAbs) (X : ℂ) (x y : ℝ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ker s N x i * ker s N y j *
      (X / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) * w.E (gridN N i j)).re = (X * w.E (x • e 0 + y • e (π / 3))).re := by
  have hc1 : (kb s w.p.natAbs : ℂ) ≠ 0 := by exact_mod_cast hb1.ne'
  have hc2 : (kb s w.q.natAbs : ℂ) ≠ 0 := by exact_mod_cast hb2.ne'
  have h1 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ((ker s N x i * ker s N y j : ℝ) : ℂ) *
      (X / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) * w.E (gridN N i j)) = X * w.E (x • e 0 + y • e (π / 3)) := by
    have h2 : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, ((ker s N x i * ker s N y j : ℝ) : ℂ) *
        (X / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) * w.E (gridN N i j)) =
        X / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) *
          (((ker s N x i : ℂ) * Pos.ep (w.p * ((i : ℝ) / (N : ℝ)))) * ((ker s N y j : ℂ) * Pos.ep (w.q * ((j : ℝ) / (N : ℝ))))) :=
      fun i _ j _ => by
        rw [gridN, Pos.E_ep]
        push_cast
        ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (h2 i hi)]
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul, ker_sum hN h00 _ hp, ker_sum hN h00 _ hq, Pos.E_ep]
    push_cast
    field_simp
  rw [← h1, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => (Complex.re_ofReal_mul _ _).symm
theorem table_mean {s : List ℤ} {N D : ℕ} (hN : 0 < N) (h00 : 0 < num s 0) (hsN : s.length + D ≤ N) (hb : ∀ i ≤ D, 0 < kb s i)
    (ws : List WaveCoef) (hws : ∀ w ∈ ws, w.p.natAbs ≤ D ∧ w.q.natAbs ≤ D) (α A₁ A₂ ω x y : ℝ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ker s N x i * ker s N y j *
      circSum (tablePhi (ws.map (chg s))) (gridN N i j) ω α A₁ (π - A₁ - A₂) =
      circSum (tablePhi ws) (x • e 0 + y • e (π / 3)) ω α A₁ (π - A₁ - A₂) := by
  have hs : A₁ + A₂ + (π - A₁ - A₂) = π := by ring
  simp only [circSum_eq _ _ ω α A₁ A₂ (π - A₁ - A₂) hs]
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have h1 := ih fun v hv => hws v (List.mem_cons_of_mem _ hv)
    obtain ⟨hp, hq⟩ := hws w List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    rw [h1, ← wave_mean hN h00 w (by omega) (by omega) (hb _ hp) (hb _ hq) _ x y]
    refine congrArg (· + _) ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [chord_chg, chord_chg, chord_chg, E_chg, ← add_div, ← add_div]
end Pos_
theorem posStmt : PosStmt := by
  intro s N D hsN hb ws hws α A₁ A₂ ω c h O
  have h00 : 0 < Pos_.num s 0 := Pos_.num_zero_pos (hb 0 (Nat.zero_le D))
  have hs : 0 < s.length := by
    rcases Nat.eq_zero_or_pos s.length with h1 | h1
    · rw [Pos_.num_eq, h1] at h00
      simp at h00
    · exact h1
  have hN : 0 < N := by omega
  obtain ⟨x, y, rfl⟩ := Pos.exists_cell O
  rw [← Pos_.table_mean hN h00 hsN hb ws hws]
  calc _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, Pos_.ker s N x i * Pos_.ker s N y j * c :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (h i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj))
            (mul_nonneg (Pos_.ker_nonneg h00 N x i) (Pos_.ker_nonneg h00 N y j))
    _ = c := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, Pos_.ker_total hN h00 (show s.length ≤ N by omega), one_mul, mul_one]
theorem kb_eq (s : List ℤ) (n : ℕ) (a b : ℤ) (ha : ((List.range s.length).map fun j : ℕ => s.getD j 0 * s.getD (j + n) 0).sum = a)
    (hb : ((List.range s.length).map fun j : ℕ => s.getD j 0 * s.getD j 0).sum = b) : kb s n = (a : ℝ) / (b : ℝ) := by
  rw [kb, ha, hb]
def scaleC (κ : ℝ) (C : StepConst) : StepConst where
  a20 := C.a20
  a10 := C.a10
  a11 := C.a11
  a02 := C.a02
  a01 := C.a01
  c40 := κ * C.c40
  c31 := κ * C.c31
  c22 := κ * C.c22
  c21 := κ * C.c21
  c13 := κ * C.c13
  c12 := κ * C.c12
  c11 := κ * C.c11
  c04 := κ * C.c04
  c03 := κ * C.c03
  c02 := κ * C.c02
  c01 := κ * C.c01
theorem FourBounds.mono {ws : List WaveCoef} {C C' : StepConst} (h : FourBounds ws C) (h40 : C.c40 ≤ C'.c40) (h31 : C.c31 ≤ C'.c31)
    (h22 : C.c22 ≤ C'.c22) (h21 : C.c21 ≤ C'.c21) (h13 : C.c13 ≤ C'.c13) (h12 : C.c12 ≤ C'.c12) (h11 : C.c11 ≤ C'.c11) (h04 : C.c04 ≤ C'.c04)
    (h03 : C.c03 ≤ C'.c03) (h02 : C.c02 ≤ C'.c02) (h01 : C.c01 ≤ C'.c01) : FourBounds ws C' :=
  ⟨fun t => (h.k40 t).trans h40, fun t => (h.k31 t).trans h31, fun t => (h.k22 t).trans h22, fun t => (h.k21 t).trans h21,
    fun t => (h.k13 t).trans h13, fun t => (h.k12 t).trans h12, fun t => (h.k11 t).trans h11, fun t => (h.k04 t).trans h04,
    fun t => (h.k03 t).trans h03, fun t => (h.k02 t).trans h02, fun t => (h.k01 t).trans h01⟩
namespace Pos_
theorem wt_chg (s : List ℤ) (w : WaveCoef) (t : ℝ) : wt (chg s w) t = wt w t / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) := by
  rw [wt, wt, W_chg]
theorem iteratedDeriv_wt_chg (s : List ℤ) (w : WaveCoef) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (wt (chg s w)) t = iteratedDeriv j (wt w) t / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) := by
  induction j generalizing t with
  | zero => simp only [iteratedDeriv_zero, wt_chg]
  | succ j ih =>
    have h := (hasDerivAt_wt w j t).div_const ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ)
    rw [iteratedDeriv_succ, show iteratedDeriv j (wt (chg s w)) = fun x : ℝ => iteratedDeriv j (wt w) x /
      ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ) from funext ih]
    exact h.deriv
def Rat (s : List ℤ) (κ : ℝ) (w : WaveCoef) : Prop :=
  0 < kb s w.p.natAbs * kb s w.q.natAbs ∧ 0 < kerB w.p.natAbs * kerB w.q.natAbs ∧
    kerB w.p.natAbs * kerB w.q.natAbs ≤ κ * (kb s w.p.natAbs * kb s w.q.natAbs)
theorem derivSum_chg_le {ws : List WaveCoef} (s : List ℤ) (κ : ℝ) (h : ∀ w ∈ ws, Rat s κ w) (j i : ℕ) (t : ℝ) :
    derivSum (ws.map (chg s)) j i t ≤ κ * derivSum (ws.map changed) j i t := by
  rw [derivSum_eq, derivSum_eq, List.map_map, List.map_map, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun w hw => ?_
  obtain ⟨h1, h2, h3⟩ := h w hw
  simp only [Function.comp_apply, k_changed, k_chg, iteratedDeriv_wt_changed, iteratedDeriv_wt_chg]
  rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1, abs_of_pos h2, mul_left_comm]
  have hpi := Real.pi_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_div_assoc, div_le_div_iff₀ h1 h2]
  calc _ ≤ ‖iteratedDeriv j (wt w) t‖ * (κ * (kb s w.p.natAbs * kb s w.q.natAbs)) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = _ := by ring
end Pos_
theorem fourBounds_chg {ws : List WaveCoef} {C : StepConst} (s : List ℤ) (κ : ℝ) (hκ : 0 ≤ κ)
    (h : ∀ w ∈ ws, 0 < kb s w.p.natAbs * kb s w.q.natAbs ∧ 0 < kerB w.p.natAbs * kerB w.q.natAbs ∧
      kerB w.p.natAbs * kerB w.q.natAbs ≤ κ * (kb s w.p.natAbs * kb s w.q.natAbs))
    (hF : FourBounds (ws.map changed) C) : FourBounds (ws.map (chg s)) (scaleC κ C) := by
  have k := Pos_.derivSum_chg_le s κ h
  have m : ∀ {x y : ℝ}, x ≤ y → κ * x ≤ κ * y := fun hxy => mul_le_mul_of_nonneg_left hxy hκ
  exact ⟨fun t => (k _ _ t).trans (m (hF.k40 t)), fun t => (k _ _ t).trans (m (hF.k31 t)), fun t => (k _ _ t).trans (m (hF.k22 t)),
    fun t => (k _ _ t).trans (m (hF.k21 t)), fun t => (k _ _ t).trans (m (hF.k13 t)), fun t => (k _ _ t).trans (m (hF.k12 t)),
    fun t => (k _ _ t).trans (m (hF.k11 t)), fun t => (k _ _ t).trans (m (hF.k04 t)), fun t => (k _ _ t).trans (m (hF.k03 t)),
    fun t => (k _ _ t).trans (m (hF.k02 t)), fun t => (k _ _ t).trans (m (hF.k01 t))⟩
def s24 : List ℤ := [142, 282, 415, 541, 655, 756, 841, 910, 959, 990, 1000, 990, 959, 910, 841, 756, 655, 541, 415, 282, 142]
def s32 : List ℤ := [105, 208, 309, 407, 500, 588, 669, 743, 809, 866, 914, 951, 978, 995, 1000, 995, 978, 951, 914, 866, 809, 743, 669, 588, 500, 407,
  309, 208, 105]
theorem s24_length : s24.length + 3 = 24 := rfl
theorem s32_length : s32.length + 3 = 32 := rfl
namespace Pos_
theorem kerB_0 : kerB 0 = ((22501250 : ℤ) : ℝ) / ((22501250 : ℤ) : ℝ) := kerB_eq _ _ _ (by decide +kernel) (by decide +kernel)
theorem kerB_1 : kerB 1 = ((22446435 : ℤ) : ℝ) / ((22501250 : ℤ) : ℝ) := kerB_eq _ _ _ (by decide +kernel) (by decide +kernel)
theorem kerB_2 : kerB 2 = ((22287166 : ℤ) : ℝ) / ((22501250 : ℤ) : ℝ) := kerB_eq _ _ _ (by decide +kernel) (by decide +kernel)
theorem kerB_3 : kerB 3 = ((22029001 : ℤ) : ℝ) / ((22501250 : ℤ) : ℝ) := kerB_eq _ _ _ (by decide +kernel) (by decide +kernel)
theorem num24_0 : num s24 0 = 11000634 := by decide +kernel
theorem num24_1 : num s24 1 = 10888660 := by decide +kernel
theorem num24_2 : num s24 2 = 10575194 := by decide +kernel
theorem num24_3 : num s24 3 = 10086614 := by decide +kernel
theorem kb24_0 : kb s24 0 = ((11000634 : ℤ) : ℝ) / ((11000634 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kb24_1 : kb s24 1 = ((10888660 : ℤ) : ℝ) / ((11000634 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kb24_2 : kb s24 2 = ((10575194 : ℤ) : ℝ) / ((11000634 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kb24_3 : kb s24 3 = ((10086614 : ℤ) : ℝ) / ((11000634 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem num32_0 : num s32 0 = 15003032 := by decide +kernel
theorem num32_1 : num s32 1 = 14920842 := by decide +kernel
theorem num32_2 : num s32 2 = 14686203 := by decide +kernel
theorem num32_3 : num s32 3 = 14312410 := by decide +kernel
theorem kb32_0 : kb s32 0 = ((15003032 : ℤ) : ℝ) / ((15003032 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kb32_1 : kb s32 1 = ((14920842 : ℤ) : ℝ) / ((15003032 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kb32_2 : kb s32 2 = ((14686203 : ℤ) : ℝ) / ((15003032 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem kb32_3 : kb s32 3 = ((14312410 : ℤ) : ℝ) / ((15003032 : ℤ) : ℝ) := kb_eq _ _ _ _ (by decide +kernel) (by decide +kernel)
end Pos_
theorem kb_s24_pos : ∀ i ≤ 3, 0 < kb s24 i := by
  intro i hi
  interval_cases i <;> simp only [Pos_.kb24_0, Pos_.kb24_1, Pos_.kb24_2, Pos_.kb24_3] <;> norm_num
theorem ratio_s24 : ∀ i ≤ 3, ∀ j ≤ 3, kerB i * kerB j ≤ 1141 / 1000 * (kb s24 i * kb s24 j) := by
  intro i hi j hj
  interval_cases i <;> interval_cases j <;> simp only [Pos_.kerB_0, Pos_.kerB_1, Pos_.kerB_2, Pos_.kerB_3, Pos_.kb24_0, Pos_.kb24_1, Pos_.kb24_2, Pos_.kb24_3] <;> norm_num
theorem ratio_s24' : ∀ i ≤ 3, ∀ j ≤ 3, i + j ≤ 5 → kerB i * kerB j ≤ 1101 / 1000 * (kb s24 i * kb s24 j) := by
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;> first
    | (exfalso; omega)
    | (simp only [Pos_.kerB_0, Pos_.kerB_1, Pos_.kerB_2, Pos_.kerB_3, Pos_.kb24_0, Pos_.kb24_1, Pos_.kb24_2, Pos_.kb24_3]; norm_num)
theorem fourBounds_s24 {ws : List WaveCoef} {C : StepConst} (hws : ∀ w ∈ ws, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3)
    (hF : FourBounds (ws.map changed) C) : FourBounds (ws.map (chg s24)) (scaleC (1141 / 1000) C) :=
  fourBounds_chg s24 _ (by norm_num) (fun w hw => ⟨mul_pos (kb_s24_pos _ (hws w hw).1) (kb_s24_pos _ (hws w hw).2),
    mul_pos (kerB_mem ((hws w hw).1.trans (by norm_num))).1 (kerB_mem ((hws w hw).2.trans (by norm_num))).1,
    ratio_s24 _ (hws w hw).1 _ (hws w hw).2⟩) hF
theorem fourBounds_s24' {ws : List WaveCoef} {C : StepConst}
    (hws : ∀ w ∈ ws, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 ∧ w.p.natAbs + w.q.natAbs ≤ 5)
    (hF : FourBounds (ws.map changed) C) : FourBounds (ws.map (chg s24)) (scaleC (1101 / 1000) C) :=
  fourBounds_chg s24 _ (by norm_num) (fun w hw => ⟨mul_pos (kb_s24_pos _ (hws w hw).1) (kb_s24_pos _ (hws w hw).2.1),
    mul_pos (kerB_mem ((hws w hw).1.trans (by norm_num))).1 (kerB_mem ((hws w hw).2.1.trans (by norm_num))).1,
    ratio_s24' _ (hws w hw).1 _ (hws w hw).2.1 (hws w hw).2.2⟩) hF
theorem kb_s32_pos : ∀ i ≤ 3, 0 < kb s32 i := by
  intro i hi
  interval_cases i <;> simp only [Pos_.kb32_0, Pos_.kb32_1, Pos_.kb32_2, Pos_.kb32_3] <;> norm_num
theorem ratio_s32 : ∀ i ≤ 3, ∀ j ≤ 3, kerB i * kerB j ≤ 1054 / 1000 * (kb s32 i * kb s32 j) := by
  intro i hi j hj
  interval_cases i <;> interval_cases j <;> simp only [Pos_.kerB_0, Pos_.kerB_1, Pos_.kerB_2, Pos_.kerB_3, Pos_.kb32_0, Pos_.kb32_1, Pos_.kb32_2, Pos_.kb32_3] <;> norm_num
theorem ratio_s32' : ∀ i ≤ 3, ∀ j ≤ 3, i + j ≤ 5 → kerB i * kerB j ≤ 1039 / 1000 * (kb s32 i * kb s32 j) := by
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;> first
    | (exfalso; omega)
    | (simp only [Pos_.kerB_0, Pos_.kerB_1, Pos_.kerB_2, Pos_.kerB_3, Pos_.kb32_0, Pos_.kb32_1, Pos_.kb32_2, Pos_.kb32_3]; norm_num)
theorem fourBounds_s32 {ws : List WaveCoef} {C : StepConst} (hws : ∀ w ∈ ws, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3)
    (hF : FourBounds (ws.map changed) C) : FourBounds (ws.map (chg s32)) (scaleC (1054 / 1000) C) :=
  fourBounds_chg s32 _ (by norm_num) (fun w hw => ⟨mul_pos (kb_s32_pos _ (hws w hw).1) (kb_s32_pos _ (hws w hw).2),
    mul_pos (kerB_mem ((hws w hw).1.trans (by norm_num))).1 (kerB_mem ((hws w hw).2.trans (by norm_num))).1,
    ratio_s32 _ (hws w hw).1 _ (hws w hw).2⟩) hF
theorem fourBounds_s32' {ws : List WaveCoef} {C : StepConst}
    (hws : ∀ w ∈ ws, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3 ∧ w.p.natAbs + w.q.natAbs ≤ 5)
    (hF : FourBounds (ws.map changed) C) : FourBounds (ws.map (chg s32)) (scaleC (1039 / 1000) C) :=
  fourBounds_chg s32 _ (by norm_num) (fun w hw => ⟨mul_pos (kb_s32_pos _ (hws w hw).1) (kb_s32_pos _ (hws w hw).2.1),
    mul_pos (kerB_mem ((hws w hw).1.trans (by norm_num))).1 (kerB_mem ((hws w hw).2.1.trans (by norm_num))).1,
    ratio_s32' _ (hws w hw).1 _ (hws w hw).2.1 (hws w hw).2.2⟩) hF
namespace Pos_
theorem fac (a b c : ℝ) (x : ℂ) : x / ((a / b * (c / b) : ℝ) : ℂ) = ((b ^ 2 / (a * c) : ℝ) : ℂ) * x := by
  rw [div_mul_div_comm, div_eq_mul_inv, ← Complex.ofReal_inv, inv_div, ← pow_two, mul_comm]
end Pos_
theorem chg_factor (s : List ℤ) (r : IntWave) :
    (chg s r.toCoef).p = r.p ∧ (chg s r.toCoef).q = r.q ∧ (chg s r.toCoef).deg = r.α.length ∧
    (chg s r.toCoef).c =
      (((Pos_.num s 0 : ℝ) ^ 2 / ((Pos_.num s r.p.natAbs : ℝ) * (Pos_.num s r.q.natAbs : ℝ)) : ℝ) : ℂ) * coef20 r.c ∧
    (∀ j : ℕ, (chg s r.toCoef).α j =
      (((Pos_.num s 0 : ℝ) ^ 2 / ((Pos_.num s r.p.natAbs : ℝ) * (Pos_.num s r.q.natAbs : ℝ)) : ℝ) : ℂ) * coef20 (r.α.getD j (0, 0))) ∧
    ∀ j : ℕ, (chg s r.toCoef).β j =
      (((Pos_.num s 0 : ℝ) ^ 2 / ((Pos_.num s r.p.natAbs : ℝ) * (Pos_.num s r.q.natAbs : ℝ)) : ℝ) : ℂ) * coef20 (r.β.getD j (0, 0)) :=
  ⟨rfl, rfl, rfl, Pos_.fac _ _ _ _, fun _ => Pos_.fac _ _ _ _, fun _ => Pos_.fac _ _ _ _⟩
end
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S18.CellLe
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.S18
noncomputable section
theorem lf_const (c p q : ℝ) : LocalFour (fun _ : ℝ => c) p q 0 :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    ⟨fun s => hasDerivAt_const s c, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0⟩,
    fun _ _ _ => abs_zero.le⟩
theorem lf_add {f g : ℝ → ℝ} {p q M N : ℝ} (hf : LocalFour f p q M) (hg : LocalFour g p q N) :
    LocalFour (fun s : ℝ => f s + g s) p q (M + N) := by
  obtain ⟨F1, F2, F3, F4, hF, bF⟩ := hf
  obtain ⟨G1, G2, G3, G4, hG, bG⟩ := hg
  exact ⟨fun s => F1 s + G1 s, fun s => F2 s + G2 s, fun s => F3 s + G3 s, fun s => F4 s + G4 s, hF.add hG,
    fun s h0 h1 => (abs_add_le (F4 s) (G4 s)).trans (add_le_add (bF s h0 h1) (bG s h0 h1))⟩
theorem lf_smul {f : ℝ → ℝ} {p q M : ℝ} (hf : LocalFour f p q M) (c : ℝ) : LocalFour (fun s : ℝ => c * f s) p q (|c| * M) := by
  obtain ⟨F1, F2, F3, F4, hF, bF⟩ := hf
  refine ⟨fun s => c * F1 s, fun s => c * F2 s, fun s => c * F3 s, fun s => c * F4 s, hF.const_mul c, fun s h0 h1 => ?_⟩
  show |c * F4 s| ≤ |c| * M
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bF s h0 h1) (abs_nonneg c)
theorem lf_mono {f : ℝ → ℝ} {p q M N : ℝ} (hf : LocalFour f p q M) (h : M ≤ N) : LocalFour f p q N := by
  obtain ⟨F1, F2, F3, F4, hF, bF⟩ := hf
  exact ⟨F1, F2, F3, F4, hF, fun s h0 h1 => (bF s h0 h1).trans h⟩
theorem lf_congr {f g : ℝ → ℝ} {p q M : ℝ} (hf : LocalFour f p q M) (h : ∀ s : ℝ, g s = f s) : LocalFour g p q M := by
  rw [show g = f from funext h]
  exact hf
theorem lf_lin {f : ℝ → ℝ} {p q M : ℝ} (hf : LocalFour f p q M) (c₀ c₁ : ℝ) {p' q' : ℝ}
    (h : ∀ s : ℝ, p' ≤ s → s ≤ q' → p ≤ c₀ + c₁ * s ∧ c₀ + c₁ * s ≤ q) : LocalFour (fun s : ℝ => f (c₀ + c₁ * s)) p' q' (c₁ ^ 4 * M) := by
  obtain ⟨F1, F2, F3, F4, hF, bF⟩ := hf
  refine ⟨fun s => c₁ * F1 (c₀ + c₁ * s), fun s => c₁ ^ 2 * F2 (c₀ + c₁ * s), fun s => c₁ ^ 3 * F3 (c₀ + c₁ * s),
    fun s => c₁ ^ 4 * F4 (c₀ + c₁ * s), hF.comp_lin c₀ c₁, fun s h0 h1 => ?_⟩
  have h4 : 0 ≤ c₁ ^ 4 := by positivity
  show |c₁ ^ 4 * F4 (c₀ + c₁ * s)| ≤ c₁ ^ 4 * M
  rw [abs_mul, abs_of_nonneg h4]
  exact mul_le_mul_of_nonneg_left (bF _ (h s h0 h1).1 (h s h0 h1).2) h4
theorem lf_sum (f : ℤ → ℝ → ℝ) {p q M : ℝ} (l : List (ℤ × ℤ)) (h : ∀ z ∈ l, LocalFour (f z.1) p q M) :
    LocalFour (fun s : ℝ => (l.map fun z : ℤ × ℤ => (z.2 : ℝ) * f z.1 s).sum) p q ((l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum * M) := by
  induction l with
  | nil => exact lf_mono (lf_congr (lf_const 0 p q) fun s => by simp) (by simp)
  | cons a l ih =>
    have h1 := lf_smul (h a (by simp)) (a.2 : ℝ)
    have h2 := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine lf_mono (lf_congr (lf_add h1 h2) fun s => ?_) (le_of_eq ?_)
    · simp only [List.map_cons, List.sum_cons]
    · simp only [List.map_cons, List.sum_cons]
      ring
theorem row_lf (r : Row) (hD : 0 < r.D) (f : ℤ → ℝ → ℝ) {p q M ν : ℝ} (hM : 0 ≤ M)
    (hν : (r.l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum ≤ ν * (r.D : ℝ)) (h : ∀ z ∈ r.l, LocalFour (f z.1) p q M) :
    LocalFour (fun s : ℝ => r.app fun i : ℤ => f i s) p q (ν * M) := by
  have hD' : (0 : ℝ) < (r.D : ℝ) := by exact_mod_cast hD
  refine lf_mono (lf_congr (lf_smul (lf_sum f r.l h) (1 / (r.D : ℝ))) fun s => ?_) ?_
  · show (r.l.map fun z : ℤ × ℤ => (z.2 : ℝ) * f z.1 s).sum / (r.D : ℝ) = 1 / (r.D : ℝ) * (r.l.map fun z : ℤ × ℤ => (z.2 : ℝ) * f z.1 s).sum
    ring
  · rw [abs_of_pos (one_div_pos.2 hD')]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ((div_le_iff₀ hD').2 hν) hM)
    ring
theorem sum_lin (l : List (ℤ × ℤ)) (c : ℝ) (a b : ℤ → ℝ) : (l.map fun z : ℤ × ℤ => (z.2 : ℝ) * (c * a z.1 + b z.1)).sum =
    c * (l.map fun z : ℤ × ℤ => (z.2 : ℝ) * a z.1).sum + (l.map fun z : ℤ × ℤ => (z.2 : ℝ) * b z.1).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring
theorem app_lin (r : Row) (c : ℝ) (a b : ℤ → ℝ) : (r.app fun i : ℤ => c * a i + b i) = c * r.app a + r.app b := by
  simp only [Row.app, sum_lin]
  ring
theorem app_zero (r : Row) : (r.app fun _ : ℤ => (0 : ℝ)) = 0 := by simp [Row.app]
theorem app_div (r : Row) (c : ℝ) (a : ℤ → ℝ) : (r.app fun i : ℤ => a i / c) = r.app a / c := by
  have h := app_lin r (1 / c) a fun _ : ℤ => (0 : ℝ)
  rw [app_zero] at h
  rw [show (fun i : ℤ => a i / c) = fun i : ℤ => 1 / c * a i + 0 from funext fun i => by ring, h]
  ring
theorem sum_app (l : List (ℤ × ℤ)) (s : Row) (f : ℤ → ℤ → ℝ) : (l.map fun z : ℤ × ℤ => (z.2 : ℝ) * s.app fun j : ℤ => f z.1 j).sum =
    s.app fun j : ℤ => (l.map fun z : ℤ × ℤ => (z.2 : ℝ) * f z.1 j).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (app_zero s).symm
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (app_lin s (x.2 : ℝ) (fun j : ℤ => f x.1 j) fun j : ℤ => (l.map fun z : ℤ × ℤ => (z.2 : ℝ) * f z.1 j).sum).symm
theorem app_comm (r s : Row) (f : ℤ → ℤ → ℝ) : (r.app fun i : ℤ => s.app fun j : ℤ => f i j) = s.app fun j : ℤ => r.app fun i : ℤ => f i j := by
  have h1 : (r.app fun i : ℤ => s.app fun j : ℤ => f i j) = (s.app fun j : ℤ => (r.l.map fun z : ℤ × ℤ => (z.2 : ℝ) * f z.1 j).sum) / (r.D : ℝ) :=
    congrArg (fun v : ℝ => v / (r.D : ℝ)) (sum_app r.l s f)
  exact h1.trans (app_div s (r.D : ℝ) fun j : ℤ => (r.l.map fun z : ℤ × ℤ => (z.2 : ℝ) * f z.1 j).sum).symm
theorem app_three (c ρ σ : Row) (f : ℤ → ℤ → ℤ → ℝ) : (σ.app fun k : ℤ => ρ.app fun j : ℤ => c.app fun i : ℤ => f i j k) =
    c.app fun i : ℤ => ρ.app fun j : ℤ => σ.app fun k : ℤ => f i j k :=
  calc (σ.app fun k : ℤ => ρ.app fun j : ℤ => c.app fun i : ℤ => f i j k)
      = ρ.app fun j : ℤ => σ.app fun k : ℤ => c.app fun i : ℤ => f i j k := app_comm σ ρ fun k j : ℤ => c.app fun i : ℤ => f i j k
    _ = ρ.app fun j : ℤ => c.app fun i : ℤ => σ.app fun k : ℤ => f i j k :=
        congrArg (Row.app ρ) (funext fun j : ℤ => app_comm σ c fun k i : ℤ => f i j k)
    _ = c.app fun i : ℤ => ρ.app fun j : ℤ => σ.app fun k : ℤ => f i j k := app_comm ρ c fun j i : ℤ => σ.app fun k : ℤ => f i j k
theorem cellCtl_pos (i : ℤ) : 0 < (Row.ctl i).D := by
  show 0 < 6
  norm_num
theorem cellCtl_norm (i : ℤ) : ((Row.ctl i).l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum ≤ 5 / 3 * ((Row.ctl i).D : ℝ) := by
  simp only [Row.ctl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem cellCtl_app (i : ℤ) (f : ℤ → ℝ) : (Row.ctl i).app f = E99Hoop.Slim.S01.ctl (f (i - 1)) (f i) (f (i + 1)) := by
  simp only [Row.app, Row.ctl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, E99Hoop.Slim.S01.ctl]
  push_cast
  ring
theorem fL_lf_x {ws : List WaveCoef} {O : R2d} {α d M₁ M₃ lx hx ly hy : ℝ} (hd : 0 ≤ d)
    (h1 : SideFour ws O (circR α) (2 * α + d * min lx ly) (2 * α + d * max hx hy) M₁)
    (h3 : SideFour ws O (circR α) (2 * π - 4 * α - d * (hx + hy)) (2 * π - 4 * α - d * (lx + ly)) M₃) (T : ℝ) {y : ℝ} (y0 : ly ≤ y) (y1 : y ≤ hy) :
    LocalFour (fun x : ℝ => fL ws O α T (d * x) (d * y)) lx hx (d ^ 4 * (M₁ + M₃)) := by
  obtain ⟨-, h1v⟩ := h1
  obtain ⟨h3u, -⟩ := h3
  have m0 := mul_le_mul_of_nonneg_left y0 hd
  have m1 := mul_le_mul_of_nonneg_left y1 hd
  have a : LocalFour (fun s : ℝ => Gs ws O (circR α) (T - 2 * α + -d * s) T) lx hx ((-d) ^ 4 * M₁) := by
    refine lf_lin (h1v T) (T - 2 * α) (-d) fun s s0 s1 => ?_
    have k0 := mul_le_mul_of_nonneg_left ((min_le_left lx ly).trans s0) hd
    have k1 := mul_le_mul_of_nonneg_left (s1.trans (le_max_left hx hy)) hd
    constructor <;> linarith only [k0, k1]
  have b : LocalFour (fun s : ℝ => Gs ws O (circR α) (T + 2 * α + d * y) (T - 2 * α + 2 * π + -d * s)) lx hx ((-d) ^ 4 * M₃) := by
    refine lf_lin (h3u (T + 2 * α + d * y)) (T - 2 * α + 2 * π) (-d) fun s s0 s1 => ?_
    have k0 := mul_le_mul_of_nonneg_left s0 hd
    have k1 := mul_le_mul_of_nonneg_left s1 hd
    constructor <;> linarith only [k0, k1, m0, m1]
  have c := lf_add (lf_add (lf_const (Gs ws O (circR α) T (T + 2 * α + d * y)) lx hx) b) a
  have e : ∀ s : ℝ, fL ws O α T (d * s) (d * y) = Gs ws O (circR α) T (T + 2 * α + d * y) +
      Gs ws O (circR α) (T + 2 * α + d * y) (T - 2 * α + 2 * π + -d * s) + Gs ws O (circR α) (T - 2 * α + -d * s) T := by
    intro s
    rw [fL, show T - 2 * α - d * s + 2 * π = T - 2 * α + 2 * π + -d * s by ring, show T - 2 * α - d * s = T - 2 * α + -d * s by ring]
  exact lf_mono (lf_congr c e) (le_of_eq (by ring))
theorem fL_lf_y {ws : List WaveCoef} {O : R2d} {α d M₁ M₃ lx hx ly hy : ℝ} (hd : 0 ≤ d)
    (h1 : SideFour ws O (circR α) (2 * α + d * min lx ly) (2 * α + d * max hx hy) M₁)
    (h3 : SideFour ws O (circR α) (2 * π - 4 * α - d * (hx + hy)) (2 * π - 4 * α - d * (lx + ly)) M₃) (T : ℝ) {x : ℝ} (x0 : lx ≤ x) (x1 : x ≤ hx) :
    LocalFour (fun y : ℝ => fL ws O α T (d * x) (d * y)) ly hy (d ^ 4 * (M₁ + M₃)) := by
  obtain ⟨h1u, -⟩ := h1
  obtain ⟨-, h3v⟩ := h3
  have m0 := mul_le_mul_of_nonneg_left x0 hd
  have m1 := mul_le_mul_of_nonneg_left x1 hd
  have a : LocalFour (fun s : ℝ => Gs ws O (circR α) T (T + 2 * α + d * s)) ly hy (d ^ 4 * M₁) := by
    refine lf_lin (h1u T) (T + 2 * α) d fun s s0 s1 => ?_
    have k0 := mul_le_mul_of_nonneg_left ((min_le_right lx ly).trans s0) hd
    have k1 := mul_le_mul_of_nonneg_left (s1.trans (le_max_right hx hy)) hd
    constructor <;> linarith only [k0, k1]
  have b : LocalFour (fun s : ℝ => Gs ws O (circR α) (T + 2 * α + d * s) (T - 2 * α - d * x + 2 * π)) ly hy (d ^ 4 * M₃) := by
    refine lf_lin (h3v (T - 2 * α - d * x + 2 * π)) (T + 2 * α) d fun s s0 s1 => ?_
    have k0 := mul_le_mul_of_nonneg_left s0 hd
    have k1 := mul_le_mul_of_nonneg_left s1 hd
    constructor <;> linarith only [k0, k1, m0, m1]
  have c := lf_add (lf_add a b) (lf_const (Gs ws O (circR α) (T - 2 * α - d * x) T) ly hy)
  exact lf_mono (lf_congr c fun s => rfl) (le_of_eq (by ring))
theorem cell_core {ws : List WaveCoef} {O : R2d} {α ω₀ η d m M₁ M₃ : ℝ} {rx ry : List Row} {p q Kx νx p' q' Ky νy : ℝ} {lx hx ly hy : ℤ}
    (Rx : Rule rx p q Kx νx lx hx) (Ry : Rule ry p' q' Ky νy ly hy) (hν : 0 ≤ νx) (hM₁ : 0 ≤ M₁) (hM₃ : 0 ≤ M₃) (hd : 0 ≤ d)
    (h1 : SideFour ws O (circR α) (2 * α + d * min (lx : ℝ) (ly : ℝ)) (2 * α + d * max (hx : ℝ) (hy : ℝ)) M₁)
    (h3 : SideFour ws O (circR α) (2 * π - 4 * α - d * ((hx : ℝ) + (hy : ℝ))) (2 * π - 4 * α - d * ((lx : ℝ) + (ly : ℝ))) M₃)
    (ht : ∀ ρ ∈ rx, ∀ σ ∈ ry, ∀ t : ℤ, ((Row.ctl t).app fun i : ℤ => ρ.app fun j : ℤ => σ.app fun k : ℤ =>
      fL ws O α (ω₀ + η * (i : ℝ)) (d * (j : ℝ)) (d * (k : ℝ))) ≤ -m)
    {x y : ℝ} (x0 : p ≤ x) (x1 : x ≤ q) (y0 : p' ≤ y) (y1 : y ≤ q') (t : ℤ) :
    ((Row.ctl t).app fun i : ℤ => fL ws O α (ω₀ + η * (i : ℝ)) (d * x) (d * y)) ≤ -m + 5 / 3 * (Kx + νx * Ky) * d ^ 4 * (M₁ + M₃) := by
  have hM : 0 ≤ d ^ 4 * (M₁ + M₃) := by positivity
  have hM' : 0 ≤ 5 / 3 * (d ^ 4 * (M₁ + M₃)) := by positivity
  have hM'' : 0 ≤ νx * (5 / 3 * (d ^ 4 * (M₁ + M₃))) := mul_nonneg hν hM'
  have y0' : (ly : ℝ) ≤ y := Ry.inside.1.trans y0
  have y1' : y ≤ (hy : ℝ) := y1.trans Ry.inside.2
  have hY : ∀ ρ ∈ rx, (ρ.app fun j : ℤ => (Row.ctl t).app fun i : ℤ => fL ws O α (ω₀ + η * (i : ℝ)) (d * (j : ℝ)) (d * y)) ≤
      -m + Ky * (νx * (5 / 3 * (d ^ 4 * (M₁ + M₃)))) := by
    intro ρ hρ
    have hl : LocalFour (fun y' : ℝ => ρ.app fun j : ℤ => (Row.ctl t).app fun i : ℤ => fL ws O α (ω₀ + η * (i : ℝ)) (d * (j : ℝ)) (d * y'))
        (ly : ℝ) (hy : ℝ) (νx * (5 / 3 * (d ^ 4 * (M₁ + M₃)))) := by
      refine row_lf ρ (Rx.pos ρ hρ) (fun (j : ℤ) (y' : ℝ) => (Row.ctl t).app fun i : ℤ => fL ws O α (ω₀ + η * (i : ℝ)) (d * (j : ℝ)) (d * y'))
        hM' (Rx.norm ρ hρ) fun z hz => ?_
      have z0 : (lx : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast (Rx.nodes ρ hρ z hz).1
      have z1 : (z.1 : ℝ) ≤ (hx : ℝ) := by exact_mod_cast (Rx.nodes ρ hρ z hz).2
      exact row_lf (Row.ctl t) (cellCtl_pos t) (fun (i : ℤ) (y' : ℝ) => fL ws O α (ω₀ + η * (i : ℝ)) (d * (z.1 : ℝ)) (d * y')) hM (cellCtl_norm t)
        fun w _ => fL_lf_y hd h1 h3 (ω₀ + η * (w.1 : ℝ)) z0 z1
    obtain ⟨F1, F2, F3, F4, hF, bF⟩ := hl
    refine Ry.le _ F1 F2 F3 F4 _ (-m) hF hM'' bF (fun σ hσ => ?_) y y0 y1
    exact (app_three (Row.ctl t) ρ σ fun i j k : ℤ => fL ws O α (ω₀ + η * (i : ℝ)) (d * (j : ℝ)) (d * (k : ℝ))).trans_le (ht ρ hρ σ hσ t)
  have hl : LocalFour (fun x' : ℝ => (Row.ctl t).app fun i : ℤ => fL ws O α (ω₀ + η * (i : ℝ)) (d * x') (d * y)) (lx : ℝ) (hx : ℝ)
      (5 / 3 * (d ^ 4 * (M₁ + M₃))) :=
    row_lf (Row.ctl t) (cellCtl_pos t) (fun (i : ℤ) (x' : ℝ) => fL ws O α (ω₀ + η * (i : ℝ)) (d * x') (d * y)) hM (cellCtl_norm t)
      fun w _ => fL_lf_x hd h1 h3 (ω₀ + η * (w.1 : ℝ)) y0' y1'
  obtain ⟨F1, F2, F3, F4, hF, bF⟩ := hl
  refine (Rx.le _ F1 F2 F3 F4 _ _ hF hM' bF hY x x0 x1).trans (le_of_eq ?_)
  ring
theorem cellLe (hFL : FLStmt) : CellLe := by
  intro ws C hF α O ω₀ m M₁ M₃ n g rx ry p q Kx νx p' q' Ky νy lx hx ly hy hn Rx Ry _ hν _ hM₁ hM₃ d h1 h3 ht t x y x0 x1 y0 y1 hs
  have hpi := Real.pi_pos
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hη : 0 < 2 * π / (n : ℝ) := by positivity
  have hd : 0 ≤ d := by
    show 0 ≤ 2 * ang g
    rw [ang]
    positivity
  have core : ∀ i : ℤ, ((Row.ctl i).app fun i' : ℤ => fL ws O α (ω₀ + 2 * π / (n : ℝ) * (i' : ℝ)) (d * x) (d * y)) ≤
      -m + 5 / 3 * (Kx + νx * Ky) * d ^ 4 * (M₁ + M₃) := fun i => cell_core Rx Ry hν hM₁ hM₃ hd h1 h3 ht x0 x1 y0 y1 i
  clear_value d
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := TurnH.circSum_turn hF O hs
  have e : ∀ ω : ℝ, fL ws O α ω (d * x) (d * y) = circSum (tablePhi ws) O (2 * α + d * y + 1 * ω) α (α + d * x / 2)
      (π - (α + d * x / 2) - (α + d * y / 2)) + -excess α (α + d * x / 2) (α + d * y / 2) := by
    intro ω
    have h := hFL ws O α (d * x / 2) (d * y / 2) ω hs
    rw [show 2 * (d * x / 2) = d * x by ring, show 2 * (d * y / 2) = d * y by ring] at h
    rw [h, show ω + 2 * α + d * y = 2 * α + d * y + 1 * ω by ring, sub_eq_add_neg]
  have h0 : TurnH.Chain4 (fun _ : ℝ => -excess α (α + d * x / 2) (α + d * y / 2)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => (0 : ℝ)) :=
    ⟨fun s => hasDerivAt_const s _, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0⟩
  have hc2 := ((hc.comp_lin (2 * α + d * y) 1).add h0).congr e
  have hb2 : ∀ s : ℝ, |1 ^ 4 * F4 (2 * α + d * y + 1 * s) + 0| ≤ C.d4tot (circR α) := by
    intro s
    rw [show (1 : ℝ) ^ 4 * F4 (2 * α + d * y + 1 * s) + 0 = F4 (2 * α + d * y + 1 * s) by ring]
    exact hb _
  have hsp : E99Hoop.Slim.S01.SplineLE (fun j : ℤ => fL ws O α (ω₀ + 2 * π / (n : ℝ) * (j : ℝ)) (d * x) (d * y))
      (-m + 5 / 3 * (Kx + νx * Ky) * d ^ 4 * (M₁ + M₃)) := by
    intro j
    have k := core j
    rw [cellCtl_app] at k
    exact k
  refine (E99Hoop.Slim.S01.le_of_splineLE hc2 hb2 ω₀ _ hη hsp t).trans (le_of_eq ?_)
  rw [errL]
  ring
end
end E99Hoop.Slim.S18
end

section -- E99Hoop.Slim.S18.DStmt
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.S18
noncomputable section
def QuartStmt : Prop :=
  ∀ (ws : List WaveCoef) (C : StepConst), FourBounds ws C → (∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) →
    ∀ (β β1 β2 β3 β4 : ℝ → ℝ) (y y1 y2 y3 y4 : ℝ → R2d), TurnH.Chain4 β β1 β2 β3 β4 → TurnH.Chain4 y y1 y2 y3 y4 →
      ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => stepU ws (β s) (y s)) F1 F2 F3 F4 ∧
        ∀ s T1 T2 T3 T4 Z1 Z2 Z3 Z4 : ℝ, |β1 s| ≤ T1 → |β2 s| ≤ T2 → |β3 s| ≤ T3 → |β4 s| ≤ T4 → 2 * ‖y1 s‖ ≤ Z1 → 2 * ‖y2 s‖ ≤ Z2 →
          2 * ‖y3 s‖ ≤ Z3 → 2 * ‖y4 s‖ ≤ Z4 → |F4 s| ≤ quart C T1 T2 T3 T4 Z1 Z2 Z3 Z4
def EPathStmt : Prop :=
  ∀ β β1 β2 β3 β4 : ℝ → ℝ, TurnH.Chain4 β β1 β2 β3 β4 → ∃ E1 E2 E3 E4 : ℝ → R2d, TurnH.Chain4 (fun s : ℝ => e (β s)) E1 E2 E3 E4 ∧
    ∀ s v b2 b3 b4 : ℝ, |β1 s| ≤ v → |β2 s| ≤ b2 → |β3 s| ≤ b3 → |β4 s| ≤ b4 →
      ‖E1 s‖ ≤ ej1 v ∧ ‖E2 s‖ ≤ ej2 v b2 ∧ ‖E3 s‖ ≤ ej3 v b2 b3 ∧ ‖E4 s‖ ≤ ej4 v b2 b3 b4
def aco (R A : ℝ) : ℝ := R * Real.sin A
def asi (R A : ℝ) : ℝ := √(1 - aco R A ^ 2)
def arh (R A : ℝ) : ℝ := R * Real.cos A / asi R A
def arc1 (R A : ℝ) : ℝ := -arh R A
def arc2 (R A : ℝ) : ℝ := (1 - R ^ 2) * aco R A / asi R A ^ 3
def arc3 (R A : ℝ) : ℝ := (1 - R ^ 2) * arh R A * (1 + 2 * aco R A ^ 2) / asi R A ^ 4
def arc4 (R A : ℝ) : ℝ := (1 - R ^ 2) * (4 * aco R A * arh R A ^ 2 * (2 + aco R A ^ 2) / asi R A ^ 5 -
  (1 - R ^ 2) * aco R A * (1 + 2 * aco R A ^ 2) / asi R A ^ 7)
def ArcStmt : Prop := ∀ R : ℝ, 0 < R → R < 1 → TurnH.Chain4 (fun A : ℝ => Real.arccos (R * Real.sin A)) (arc1 R) (arc2 R) (arc3 R) (arc4 R)
end
end E99Hoop.Slim.S18
end

section -- E99Hoop.Slim.S18.FL
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.S18
noncomputable section
theorem Bs_spec {R A : ℝ} (hR : R ≤ 1) (h : 1 / 2 ≤ R * Real.sin A ∧ R * Real.sin A ≤ 1) (h0 : 0 < A) (h1 : A < π) :
    |Bs R A| < π / 2 ∧ Real.cos (Bs R A) = R * Real.sin A := by
  rcases hR.lt_or_eq with hR | rfl
  · rw [Bs, if_pos hR]
    exact (arccos_side h.1 h.2).2.2
  · rw [Bs, if_neg (lt_irrefl _), one_mul, Real.cos_pi_div_two_sub]
    exact ⟨abs_lt.2 ⟨by linarith only [h1], by linarith only [h0]⟩, rfl⟩
theorem side_per (ws : List WaveCoef) (O : R2d) (R ψ A : ℝ) {B : ℝ} (hB : |B| < π / 2) (hc : Real.cos B = R * Real.sin A) :
    sideVal ws (O + (R * Real.cos A) • e (ψ + 2 * π)) (ψ + 2 * π + π / 2) B = sideVal ws (O + (R * Real.cos A) • e ψ) (ψ + π / 2) B := by
  rw [← chord_eq_sideVal ws O R (ψ + 2 * π) A hB hc, ← chord_eq_sideVal ws O R ψ A hB hc, show ψ + 2 * π - A = ψ - A + 2 * π by ring,
    show ψ + 2 * π + A = ψ + A + 2 * π by ring, e_add_two_pi, e_add_two_pi]
theorem Gs_eq (ws : List WaveCoef) (O : R2d) (R : ℝ) {u v A ψ : ℝ} (hA : (v - u) / 2 = A) (hψ : (u + v) / 2 = ψ) :
    Gs ws O R u v = sideVal ws (O + (R * Real.cos A) • e ψ) (ψ + π / 2) (Bs R A) - R ^ 2 / 2 * Real.sin (2 * A) + √3 / 12 := by
  rw [Gs, hA, hψ, show v - u = 2 * A by linarith only [hA]]
theorem sin_two_sum (A₁ A₂ : ℝ) : Real.sin (2 * A₁) + Real.sin (2 * A₂) + Real.sin (2 * (π - A₁ - A₂)) =
    4 * (Real.sin A₁ * Real.sin A₂ * Real.sin (π - A₁ - A₂)) := by
  rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, show π - A₁ - A₂ = π - (A₁ + A₂) by ring, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_add,
    Real.cos_add]
  linear_combination (-2 * Real.sin A₁ * Real.cos A₁) * Real.sin_sq_add_cos_sq A₂ + (-2 * Real.sin A₂ * Real.cos A₂) * Real.sin_sq_add_cos_sq A₁
theorem flStmt : FLStmt := by
  intro ws O α b₁ b₂ t hs
  obtain ⟨-, -, -, hR1, -⟩ := hs.basic
  obtain ⟨s1, s2, s3⟩ := hs.side
  obtain ⟨g0, g1, g2, g3, -⟩ := id hs
  have hpi := Real.pi_pos
  obtain ⟨B1, C1⟩ := Bs_spec hR1 s1 (by linarith only [g0, g1, hpi]) (by linarith only [g0, g2, g3, hpi])
  obtain ⟨B2, C2⟩ := Bs_spec hR1 s2 (by linarith only [g0, g2, hpi]) (by linarith only [g0, g1, g3, hpi])
  obtain ⟨B3, C3⟩ := Bs_spec hR1 s3 (by linarith only [g0, g3, hpi]) (by linarith only [g0, g1, g2, hpi])
  have m1 : t + 2 * α + 2 * b₂ + 2 * (π - (α + b₁) - (α + b₂)) + (α + b₁) = t - (α + b₁) + 2 * π := by ring
  have m2 : t + 2 * α + 2 * b₂ + 2 * (π - (α + b₁) - (α + b₂)) + 2 * (α + b₁) + (α + b₂) = t + (α + b₂) + 2 * π := by ring
  have G2 := Gs_eq ws O (circR α) (u := t) (v := t + 2 * α + 2 * b₂) (A := α + b₂) (ψ := t + (α + b₂)) (by ring) (by ring)
  have G3 := Gs_eq ws O (circR α) (u := t + 2 * α + 2 * b₂) (v := t - 2 * α - 2 * b₁ + 2 * π) (A := π - (α + b₁) - (α + b₂))
    (ψ := t + 2 * α + 2 * b₂ + (π - (α + b₁) - (α + b₂))) (by ring) (by ring)
  have G1 := Gs_eq ws O (circR α) (u := t - 2 * α - 2 * b₁) (v := t) (A := α + b₁) (ψ := t - (α + b₁)) (by ring) (by ring)
  rw [circSum_sides ws O _ α hs.2.2.2.2 B1 B2 B3 C1 C2 C3, m1, m2, side_per ws O (circR α) _ _ B1 C1, side_per ws O (circR α) _ _ B2 C2, fL, G2, G3, G1,
    excess]
  linear_combination (-(circR α ^ 2 / 2)) * sin_two_sum (α + b₁) (α + b₂)
end
end E99Hoop.Slim.S18
end

section -- E99Hoop.Slim.S18.Rules
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.S18
noncomputable section
theorem zero_in {F F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 F F1 F2 F3 F4) {a b c d f : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hdf : d < f) (ha : F a = 0) (hb : F b = 0) (hc : F c = 0) (hd : F d = 0) (hf : F f = 0) : ∃ x : ℝ, a < x ∧ x < f ∧ F4 x = 0 := by
  obtain ⟨p1, i1, u1, z1⟩ := TurnH.rolle h.d1 hab ha hb
  obtain ⟨p2, l2, u2, z2⟩ := TurnH.rolle h.d1 hbc hb hc
  obtain ⟨p3, l3, u3, z3⟩ := TurnH.rolle h.d1 hcd hc hd
  obtain ⟨p4, l4, j4, z4⟩ := TurnH.rolle h.d1 hdf hd hf
  obtain ⟨q1, i2, v1, y1⟩ := TurnH.rolle h.d2 (u1.trans l2) z1 z2
  obtain ⟨q2, m2, v2, y2⟩ := TurnH.rolle h.d2 (u2.trans l3) z2 z3
  obtain ⟨q3, m3, j3, y3⟩ := TurnH.rolle h.d2 (u3.trans l4) z3 z4
  obtain ⟨r1, i3, w1, x1⟩ := TurnH.rolle h.d3 (v1.trans m2) y1 y2
  obtain ⟨r2, n2, j2, x2⟩ := TurnH.rolle h.d3 (v2.trans m3) y2 y3
  obtain ⟨x, i4, j1, hx⟩ := TurnH.rolle h.d4 (w1.trans n2) x1 x2
  exact ⟨x, i1.trans (i2.trans (i3.trans i4)), j1.trans (j2.trans (j3.trans j4)), hx⟩
def lagr (a b c d s : ℝ) : ℝ :=
  a + (-11 * a / 6 + 3 * b - 3 * c / 2 + d / 3) * s + (a - 5 * b / 2 + 2 * c - d / 2) * s ^ 2 + (-a + 3 * b - 3 * c + d) / 6 * s ^ 3
theorem lagr_err {g G1 G2 G3 G4 : ℝ → ℝ} (h : TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ s : ℝ, 0 ≤ s → s ≤ 3 → |G4 s| ≤ M) {s : ℝ}
    (h0 : 0 ≤ s) (h2 : s ≤ 2) : g s ≤ lagr (g 0) (g 1) (g 2) (g 3) s + |s * (s - 1) * (s - 2) * (s - 3)| / 24 * M := by
  have hn : 0 ≤ |s * (s - 1) * (s - 2) * (s - 3)| / 24 * M := mul_nonneg (div_nonneg (abs_nonneg _) (by norm_num)) hM0
  rcases h0.eq_or_lt with rfl | h0
  · have k : lagr (g 0) (g 1) (g 2) (g 3) 0 = g 0 := by rw [lagr]; ring
    linarith only [k, hn]
  rcases eq_or_ne s 1 with rfl | h1
  · have k : lagr (g 0) (g 1) (g 2) (g 3) 1 = g 1 := by rw [lagr]; ring
    linarith only [k, hn]
  rcases h2.eq_or_lt with rfl | h2
  · have k : lagr (g 0) (g 1) (g 2) (g 3) 2 = g 2 := by rw [lagr]; ring
    linarith only [k, hn]
  have hw : s * (s - 1) * (s - 2) * (s - 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h0.ne' (sub_ne_zero.2 h1)) (sub_ne_zero.2 h2.ne)) (sub_ne_zero.2 (by linarith : s < 3).ne)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, g s - lagr (g 0) (g 1) (g 2) (g 3) s = K * (s * (s - 1) * (s - 2) * (s - 3)) :=
    ⟨(g s - lagr (g 0) (g 1) (g 2) (g 3) s) / (s * (s - 1) * (s - 2) * (s - 3)), (div_mul_cancel₀ _ hw).symm⟩
  generalize ha : g 0 = a at *
  generalize hb : g 1 = b at *
  generalize hc : g 2 = c at *
  generalize hd : g 3 = d at *
  have hq := h.add (TurnH.chain4_poly (-a) (-(-11 * a / 6 + 3 * b - 3 * c / 2 + d / 3) + 6 * K) (-(a - 5 * b / 2 + 2 * c - d / 2) - 11 * K)
    (-((-a + 3 * b - 3 * c + d) / 6) + 6 * K) (-K))
  obtain ⟨x, x0, x3, hx⟩ : ∃ x : ℝ, 0 < x ∧ x < 3 ∧ G4 x + 24 * -K = 0 := by
    rcases lt_or_gt_of_ne h1 with h1 | h1
    · exact zero_in hq (a := 0) (b := s) (c := 1) (d := 2) (f := 3) h0 h1 (by norm_num) (by norm_num) (by rw [ha]; ring)
        (by rw [lagr] at hK; linear_combination hK) (by rw [hb]; ring) (by rw [hc]; ring) (by rw [hd]; ring)
    · exact zero_in hq (a := 0) (b := 1) (c := s) (d := 2) (f := 3) (by norm_num) h1 h2 (by norm_num) (by rw [ha]; ring) (by rw [hb]; ring)
        (by rw [lagr] at hK; linear_combination hK) (by rw [hc]; ring) (by rw [hd]; ring)
  have h4 := hM x x0.le x3.le
  have h5 : |K| ≤ M / 24 := by
    rw [abs_le] at h4 ⊢
    constructor
    · linarith only [h4.1, hx]
    · linarith only [h4.2, hx]
  have h6 : K * (s * (s - 1) * (s - 2) * (s - 3)) ≤ |K| * |s * (s - 1) * (s - 2) * (s - 3)| := (le_abs_self _).trans_eq (abs_mul _ _)
  have h7 := mul_le_mul_of_nonneg_right h5 (abs_nonneg (s * (s - 1) * (s - 2) * (s - 3)))
  linarith only [hK, h6, h7]
theorem diff_err {g G1 G2 G3 G4 : ℝ → ℝ} (h : TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM : ∀ s : ℝ, 0 ≤ s → s ≤ 4 → |G4 s| ≤ M) :
    g 0 - 4 * g 1 + 6 * g 2 - 4 * g 3 + g 4 ≤ M := by
  generalize ha : g 0 = a
  generalize hb : g 1 = b
  generalize hc : g 2 = c
  generalize hd : g 3 = d
  generalize hf : g 4 = f
  obtain ⟨K, hK⟩ : ∃ K : ℝ, f = 24 * K - (a - 4 * b + 6 * c - 4 * d) := ⟨(a - 4 * b + 6 * c - 4 * d + f) / 24, by ring⟩
  have hq := h.add (TurnH.chain4_poly (-a) (-(-11 * a / 6 + 3 * b - 3 * c / 2 + d / 3) + 6 * K) (-(a - 5 * b / 2 + 2 * c - d / 2) - 11 * K)
    (-((-a + 3 * b - 3 * c + d) / 6) + 6 * K) (-K))
  obtain ⟨x, x0, x4, hx⟩ : ∃ x : ℝ, 0 < x ∧ x < 4 ∧ G4 x + 24 * -K = 0 :=
    zero_in hq (a := 0) (b := 1) (c := 2) (d := 3) (f := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [ha]; ring)
      (by rw [hb]; ring) (by rw [hc]; ring) (by rw [hd]; ring) (by rw [hf, hK]; ring)
  have h4 := (le_abs_self _).trans (hM x x0.le x4.le)
  linarith only [h4, hx, hK]
theorem lagr_at {f F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 f F1 F2 F3 F4) {M : ℝ} (hM0 : 0 ≤ M) {x₀ x₁ x₂ x₃ z : ℝ} (e1 : x₁ = x₀ + 1)
    (e2 : x₂ = x₀ + 2) (e3 : x₃ = x₀ + 3) (hM : ∀ y : ℝ, x₀ ≤ y → y ≤ x₃ → |F4 y| ≤ M) (h0 : x₀ ≤ z) (h2 : z ≤ x₂) :
    f z ≤ lagr (f x₀) (f x₁) (f x₂) (f x₃) (z - x₀) + |(z - x₀) * (z - x₀ - 1) * (z - x₀ - 2) * (z - x₀ - 3)| / 24 * M := by
  subst e1 e2 e3
  have k := lagr_err (h.comp_lin x₀ 1) hM0 (fun t t0 t3 => by
    simpa only [one_pow, one_mul] using hM (x₀ + t) (by linarith only [t0]) (by linarith only [t3])) (s := z - x₀) (by linarith only [h0])
    (by linarith only [h2])
  have ez : x₀ + (z - x₀) = z := by ring
  simp only [one_mul, add_zero, ez] at k
  exact k
theorem diff_at {f F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 f F1 F2 F3 F4) {M : ℝ} {x₀ x₁ x₂ x₃ x₄ : ℝ} (e1 : x₁ = x₀ + 1) (e2 : x₂ = x₀ + 2)
    (e3 : x₃ = x₀ + 3) (e4 : x₄ = x₀ + 4) (hM : ∀ y : ℝ, x₀ ≤ y → y ≤ x₄ → |F4 y| ≤ M) :
    f x₀ - 4 * f x₁ + 6 * f x₂ - 4 * f x₃ + f x₄ ≤ M := by
  subst e1 e2 e3 e4
  have k := diff_err (h.comp_lin x₀ 1) (M := M) (fun t t0 t4 => by
    simpa only [one_pow, one_mul] using hM (x₀ + t) (by linarith only [t0]) (by linarith only [t4]))
  simp only [one_mul, add_zero] at k
  exact k
theorem cell_two {f F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 f F1 F2 F3 F4) {M : ℝ} (hM0 : 0 ≤ M) {x₀ x₁ x₂ x₃ x₄ x₅ z t : ℝ} (e1 : x₁ = x₀ + 1)
    (e2 : x₂ = x₀ + 2) (e3 : x₃ = x₀ + 3) (e4 : x₄ = x₀ + 4) (e5 : x₅ = x₀ + 5) (hM : ∀ y : ℝ, x₀ ≤ y → y ≤ x₅ → |F4 y| ≤ M) (h0 : x₂ ≤ z)
    (h1 : z ≤ x₃) (c0 : f x₁ - (f x₂ - 2 * f x₁ + f x₀) / 6 ≤ t) (c1 : f x₂ - (f x₃ - 2 * f x₂ + f x₁) / 6 ≤ t)
    (c2 : f x₃ - (f x₄ - 2 * f x₃ + f x₂) / 6 ≤ t) (c3 : f x₄ - (f x₅ - 2 * f x₄ + f x₃) / 6 ≤ t) : f z ≤ t + 35 / 1152 * M := by
  have k := lagr_at h hM0 (x₀ := x₁) (x₁ := x₂) (x₂ := x₃) (x₃ := x₄) (z := z) (by linarith only [e1, e2]) (by linarith only [e1, e3])
    (by linarith only [e1, e4]) (fun y a b => hM y (by linarith only [e1, a]) (by linarith only [e4, e5, b])) (by linarith only [e1, e2, h0]) h1
  have d0 := diff_at h e1 e2 e3 e4 (fun y a b => hM y a (by linarith only [e4, e5, b]))
  have d1 := diff_at h (x₀ := x₁) (x₁ := x₂) (x₂ := x₃) (x₃ := x₄) (x₄ := x₅) (by linarith only [e1, e2]) (by linarith only [e1, e3])
    (by linarith only [e1, e4]) (by linarith only [e1, e5]) (fun y a b => hM y (by linarith only [e1, a]) b)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = z - x₂ := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith only [hu, h0]
  have u1 : 0 ≤ 1 - u := by linarith only [hu, h1, e2, e3]
  rw [show z - x₁ = 1 + u by linarith only [hu, e1, e2]] at k
  have ew : |(1 + u) * (1 + u - 1) * (1 + u - 2) * (1 + u - 3)| = (u + 1) * u * (1 - u) * (2 - u) := by
    rw [show (1 + u) * (1 + u - 1) * (1 + u - 2) * (1 + u - 3) = (u + 1) * u * (1 - u) * (2 - u) by ring]
    exact abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [u0]) u0) u1) (by linarith only [u1]))
  rw [ew] at k
  generalize f x₀ = v₀ at *
  generalize f x₁ = v₁ at *
  generalize f x₂ = v₂ at *
  generalize f x₃ = v₃ at *
  generalize f x₄ = v₄ at *
  generalize f x₅ = v₅ at *
  have a0 := mul_le_mul_of_nonneg_left c0 (S01.bw0_nonneg (by linarith only [u1] : u ≤ 1))
  have a1 := mul_le_mul_of_nonneg_left c1 (S01.bw1_nonneg u0 (by linarith only [u1] : u ≤ 1))
  have a2 := mul_le_mul_of_nonneg_left c2 (S01.bw2_nonneg u0 (by linarith only [u1] : u ≤ 1))
  have a3 := mul_le_mul_of_nonneg_left c3 (S01.bw3_nonneg u0)
  have b0 := mul_le_mul_of_nonneg_left d0 (pow_nonneg u1 3)
  have b1 := mul_le_mul_of_nonneg_left d1 (pow_nonneg u0 3)
  have es : S01.bw0 u * t + S01.bw1 u * t + S01.bw2 u * t + S01.bw3 u * t = t := by linear_combination t * S01.bw_sum u
  have e : S01.bw0 u * (v₁ - (v₂ - 2 * v₁ + v₀) / 6) + S01.bw1 u * (v₂ - (v₃ - 2 * v₂ + v₁) / 6) + S01.bw2 u * (v₃ - (v₄ - 2 * v₃ + v₂) / 6) +
      S01.bw3 u * (v₄ - (v₅ - 2 * v₄ + v₃) / 6) = lagr v₁ v₂ v₃ v₄ (1 + u) -
        ((1 - u) ^ 3 * (v₀ - 4 * v₁ + 6 * v₂ - 4 * v₃ + v₄) + u ^ 3 * (v₁ - 4 * v₂ + 6 * v₃ - 4 * v₄ + v₅)) / 36 := by
    simp only [S01.bw0, S01.bw1, S01.bw2, S01.bw3, lagr]
    ring
  have hq : ((1 - u) ^ 3 + u ^ 3) / 36 + (u + 1) * u * (1 - u) * (2 - u) / 24 ≤ 35 / 1152 := by
    have q1 : 35 / 1152 - (((1 - u) ^ 3 + u ^ 3) / 36 + (u + 1) * u * (1 - u) * (2 - u) / 24) = (u - 1 / 2) ^ 2 * (1 / 4 + u * (1 - u)) / 24 := by ring
    have q2 : 0 ≤ (u - 1 / 2) ^ 2 * (1 / 4 + u * (1 - u)) / 24 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg (by norm_num) (mul_nonneg u0 u1))) (by norm_num)
    linarith only [q1, q2]
  have hr := mul_le_mul_of_nonneg_right hq hM0
  linarith only [k, a0, a1, a2, a3, b0, b1, es, e, hr]
theorem cell_one {f F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 f F1 F2 F3 F4) {M : ℝ} (hM0 : 0 ≤ M) {z t : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → y ≤ 4 → |F4 y| ≤ M) (h0 : 1 ≤ z) (h1 : z ≤ 2) (c0 : (7 * f 0 + 18 * f 1 - 9 * f 2 + 2 * f 3) / 18 ≤ t)
    (c1 : f 1 - (f 2 - 2 * f 1 + f 0) / 6 ≤ t) (c2 : f 2 - (f 3 - 2 * f 2 + f 1) / 6 ≤ t) (c3 : f 3 - (f 4 - 2 * f 3 + f 2) / 6 ≤ t) :
    f z ≤ t + 35 / 1152 * M := by
  have k := lagr_err h hM0 (fun y a b => hM y a (by linarith only [b])) (by linarith only [h0]) h1
  have d0 := diff_err h hM
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = z - 1 := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith only [hu, h0]
  have u1 : 0 ≤ 1 - u := by linarith only [hu, h1]
  have ew : |z * (z - 1) * (z - 2) * (z - 3)| = (u + 1) * u * (1 - u) * (2 - u) := by
    rw [show z * (z - 1) * (z - 2) * (z - 3) = (u + 1) * u * (1 - u) * (2 - u) by rw [hu]; ring]
    exact abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [u0]) u0) u1) (by linarith only [u1]))
  have el : lagr (f 0) (f 1) (f 2) (f 3) z = lagr (f 0) (f 1) (f 2) (f 3) (1 + u) := by rw [show 1 + u = z by linarith only [hu]]
  rw [ew, el] at k
  generalize f 0 = v₀ at *
  generalize f 1 = v₁ at *
  generalize f 2 = v₂ at *
  generalize f 3 = v₃ at *
  generalize f 4 = v₄ at *
  have w1 : 0 ≤ (7 * u ^ 3 - 15 * u ^ 2 + 3 * u + 7) / 12 := by
    have q : (7 * u ^ 3 - 15 * u ^ 2 + 3 * u + 7) / 12 = (2 + (1 - u) * (5 + u + 7 * (u * (1 - u)))) / 12 := by ring
    rw [q]
    positivity
  have a0 := mul_le_mul_of_nonneg_left c0 (div_nonneg (pow_nonneg u1 3) (by norm_num : (0 : ℝ) ≤ 4))
  have a1 := mul_le_mul_of_nonneg_left c1 w1
  have a2 := mul_le_mul_of_nonneg_left c2 (S01.bw2_nonneg u0 (by linarith only [u1] : u ≤ 1))
  have a3 := mul_le_mul_of_nonneg_left c3 (S01.bw3_nonneg u0)
  have b0 := mul_le_mul_of_nonneg_left d0 (pow_nonneg u0 3)
  have es : (1 - u) ^ 3 / 4 * t + (7 * u ^ 3 - 15 * u ^ 2 + 3 * u + 7) / 12 * t + S01.bw2 u * t + S01.bw3 u * t = t := by
    simp only [S01.bw2, S01.bw3]
    ring
  have e : (1 - u) ^ 3 / 4 * ((7 * v₀ + 18 * v₁ - 9 * v₂ + 2 * v₃) / 18) + (7 * u ^ 3 - 15 * u ^ 2 + 3 * u + 7) / 12 * (v₁ - (v₂ - 2 * v₁ + v₀) / 6) +
      S01.bw2 u * (v₂ - (v₃ - 2 * v₂ + v₁) / 6) + S01.bw3 u * (v₃ - (v₄ - 2 * v₃ + v₂) / 6) = lagr v₀ v₁ v₂ v₃ (1 + u) -
        u ^ 3 * (v₀ - 4 * v₁ + 6 * v₂ - 4 * v₃ + v₄) / 36 := by
    simp only [S01.bw2, S01.bw3, lagr]
    ring
  have hq : u ^ 3 / 36 + (u + 1) * u * (1 - u) * (2 - u) / 24 ≤ 35 / 1152 := by
    have q1 : 35 / 1152 - (u ^ 3 / 36 + (u + 1) * u * (1 - u) * (2 - u) / 24) =
        (5 * ((3 / 5 - u) ^ 2 * (1 / 5 + (1 - u))) + 11 / 400 + 3 * ((1 - u) ^ 3 * u)) / 72 := by ring
    have q2 : 0 ≤ (5 * ((3 / 5 - u) ^ 2 * (1 / 5 + (1 - u))) + 11 / 400 + 3 * ((1 - u) ^ 3 * u)) / 72 := by positivity
    linarith only [q1, q2]
  have hr := mul_le_mul_of_nonneg_right hq hM0
  linarith only [k, a0, a1, a2, a3, b0, es, e, hr]
theorem cell_zero {f F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 f F1 F2 F3 F4) {M : ℝ} (hM0 : 0 ≤ M) {z t : ℝ}
    (hM : ∀ y : ℝ, 0 ≤ y → y ≤ 3 → |F4 y| ≤ M) (h0 : 0 ≤ z) (h1 : z ≤ 1) (c0 : f 0 ≤ t) (c1 : (7 * f 0 + 18 * f 1 - 9 * f 2 + 2 * f 3) / 18 ≤ t)
    (c2 : f 1 - (f 2 - 2 * f 1 + f 0) / 6 ≤ t) (c3 : f 2 - (f 3 - 2 * f 2 + f 1) / 6 ≤ t) : f z ≤ t + 1 / 24 * M := by
  have k := lagr_err h hM0 hM h0 (by linarith only [h1])
  have z1 : 0 ≤ 1 - z := by linarith only [h1]
  have ew : |z * (z - 1) * (z - 2) * (z - 3)| ≤ 1 := by
    rw [show z * (z - 1) * (z - 2) * (z - 3) = -(1 - (z * (3 - z) - 1) ^ 2) by ring, abs_neg, abs_of_nonneg]
    · linarith only [sq_nonneg (z * (3 - z) - 1)]
    · rw [show 1 - (z * (3 - z) - 1) ^ 2 = z * (1 - z) * (1 + (1 - z)) * (2 + (1 - z)) by ring]
      positivity
  have hr := mul_le_mul_of_nonneg_right ew hM0
  generalize f 0 = v₀ at *
  generalize f 1 = v₁ at *
  generalize f 2 = v₂ at *
  generalize f 3 = v₃ at *
  have w1 : 0 ≤ z * (7 * z ^ 2 - 18 * z + 12) / 4 := by
    rw [show z * (7 * z ^ 2 - 18 * z + 12) / 4 = z * (1 + (1 - z) * (4 + 7 * (1 - z))) / 4 by ring]
    positivity
  have w2 : 0 ≤ z ^ 2 * (18 - 11 * z) / 12 := by
    rw [show z ^ 2 * (18 - 11 * z) / 12 = z ^ 2 * (7 + 11 * (1 - z)) / 12 by ring]
    positivity
  have a0 := mul_le_mul_of_nonneg_left c0 (pow_nonneg z1 3)
  have a1 := mul_le_mul_of_nonneg_left c1 w1
  have a2 := mul_le_mul_of_nonneg_left c2 w2
  have a3 := mul_le_mul_of_nonneg_left c3 (div_nonneg (pow_nonneg h0 3) (by norm_num : (0 : ℝ) ≤ 6))
  have es : (1 - z) ^ 3 * t + z * (7 * z ^ 2 - 18 * z + 12) / 4 * t + z ^ 2 * (18 - 11 * z) / 12 * t + z ^ 3 / 6 * t = t := by ring
  have e : (1 - z) ^ 3 * v₀ + z * (7 * z ^ 2 - 18 * z + 12) / 4 * ((7 * v₀ + 18 * v₁ - 9 * v₂ + 2 * v₃) / 18) +
      z ^ 2 * (18 - 11 * z) / 12 * (v₁ - (v₂ - 2 * v₁ + v₀) / 6) + z ^ 3 / 6 * (v₂ - (v₃ - 2 * v₂ + v₁) / 6) = lagr v₀ v₁ v₂ v₃ z := by
    rw [lagr]
    ring
  linarith only [k, a0, a1, a2, a3, es, e, hr]
theorem ctl_app (i : ℤ) (f : ℤ → ℝ) : (Row.ctl i).app f = f i - (f (i + 1) - 2 * f i + f (i - 1)) / 6 := by
  simp only [Row.app, Row.ctl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring
theorem clamp_app (f : ℤ → ℝ) : Row.clamp.app f = (7 * f 0 + 18 * f 1 - 9 * f 2 + 2 * f 3) / 18 := by
  simp only [Row.app, Row.clamp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring
theorem raw_app (i : ℤ) (f : ℤ → ℝ) : (Row.raw i).app f = f i := by
  simp only [Row.app, Row.raw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring
theorem ctl_le {f : ℝ → ℝ} {t : ℝ} {i : ℤ} (h : ((Row.ctl i).app fun k : ℤ => f (k : ℝ)) ≤ t) {a b c : ℝ} (ha : a = (i : ℝ) - 1) (hb : b = (i : ℝ))
    (hc : c = (i : ℝ) + 1) : f b - (f c - 2 * f b + f a) / 6 ≤ t := by
  rw [ctl_app] at h
  simp only [Int.cast_add, Int.cast_sub, Int.cast_one] at h
  rw [ha, hb, hc]
  exact h
theorem clamp_le {f : ℝ → ℝ} {t : ℝ} (h : (Row.clamp.app fun k : ℤ => f (k : ℝ)) ≤ t) : (7 * f 0 + 18 * f 1 - 9 * f 2 + 2 * f 3) / 18 ≤ t := by
  rw [clamp_app] at h
  simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat] at h
  exact h
theorem raw_le {f : ℝ → ℝ} {t : ℝ} (h : ((Row.raw 0).app fun k : ℤ => f (k : ℝ)) ≤ t) : f 0 ≤ t := by
  rw [raw_app] at h
  simp only [Int.cast_zero] at h
  exact h
theorem ctl_nodes {i lo hi : ℤ} (h0 : lo ≤ i - 1) (h1 : i + 1 ≤ hi) : ∀ z ∈ (Row.ctl i).l, lo ≤ z.1 ∧ z.1 ≤ hi := by
  intro z hz
  simp only [Row.ctl, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨h0, by show i - 1 ≤ hi; omega⟩
  · exact ⟨by show lo ≤ i; omega, by show i ≤ hi; omega⟩
  · exact ⟨by show lo ≤ i + 1; omega, h1⟩
theorem clamp_nodes {hi : ℤ} (h1 : 3 ≤ hi) : ∀ z ∈ Row.clamp.l, 0 ≤ z.1 ∧ z.1 ≤ hi := by
  intro z hz
  simp only [Row.clamp, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨le_refl 0, by show (0 : ℤ) ≤ hi; omega⟩
  · exact ⟨by show (0 : ℤ) ≤ 1; omega, by show (1 : ℤ) ≤ hi; omega⟩
  · exact ⟨by show (0 : ℤ) ≤ 2; omega, by show (2 : ℤ) ≤ hi; omega⟩
  · exact ⟨by show (0 : ℤ) ≤ 3; omega, h1⟩
theorem raw_nodes {i lo hi : ℤ} (h0 : lo ≤ i) (h1 : i ≤ hi) : ∀ z ∈ (Row.raw i).l, lo ≤ z.1 ∧ z.1 ≤ hi := by
  intro z hz
  simp only [Row.raw, List.mem_cons, List.not_mem_nil, or_false] at hz
  subst hz
  exact ⟨h0, h1⟩
theorem ctl_norm (i : ℤ) {ν : ℝ} (h : 5 / 3 ≤ ν) : ((Row.ctl i).l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum ≤ ν * ((Row.ctl i).D : ℝ) := by
  have e1 : ((Row.ctl i).l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum = 10 := by norm_num [Row.ctl]
  have e2 : ((Row.ctl i).D : ℝ) = 6 := by norm_num [Row.ctl]
  rw [e1, e2]
  linarith only [h]
theorem clamp_norm {ν : ℝ} (h : 2 ≤ ν) : (Row.clamp.l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum ≤ ν * (Row.clamp.D : ℝ) := by
  have e1 : (Row.clamp.l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum = 36 := by norm_num [Row.clamp]
  have e2 : (Row.clamp.D : ℝ) = 18 := by norm_num [Row.clamp]
  rw [e1, e2]
  linarith only [h]
theorem raw_norm (i : ℤ) {ν : ℝ} (h : 1 ≤ ν) : ((Row.raw i).l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum ≤ ν * ((Row.raw i).D : ℝ) := by
  have e1 : ((Row.raw i).l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum = 1 := by norm_num [Row.raw]
  have e2 : ((Row.raw i).D : ℝ) = 1 := by norm_num [Row.raw]
  rw [e1, e2]
  linarith only [h]
theorem ctl_pos (i : ℤ) : 0 < (Row.ctl i).D := by norm_num [Row.ctl]
theorem clamp_pos : 0 < Row.clamp.D := by norm_num [Row.clamp]
theorem raw_pos (i : ℤ) : 0 < (Row.raw i).D := by norm_num [Row.raw]
theorem all_four {P : Row → Prop} {a b c d : Row} (ha : P a) (hb : P b) (hc : P c) (hd : P d) : ∀ r ∈ [a, b, c, d], P r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> assumption
theorem rule_two (j : ℕ) (hj : 2 ≤ j) : Rule (rowsOf j) (j : ℝ) ((j : ℝ) + 1) (35 / 1152) (5 / 3) ((j : ℤ) - 2) ((j : ℤ) + 3) := by
  have er : rowsOf j = [Row.ctl ((j : ℤ) - 1), Row.ctl (j : ℤ), Row.ctl ((j : ℤ) + 1), Row.ctl ((j : ℤ) + 2)] := by
    rw [rowsOf, if_neg (by omega), if_neg (by omega)]
  rw [er]
  refine ⟨all_four (ctl_pos _) (ctl_pos _) (ctl_pos _) (ctl_pos _),
    all_four (ctl_nodes (by omega) (by omega)) (ctl_nodes (by omega) (by omega)) (ctl_nodes (by omega) (by omega)) (ctl_nodes (by omega) (by omega)), ?_,
    all_four (ctl_norm _ le_rfl) (ctl_norm _ le_rfl) (ctl_norm _ le_rfl) (ctl_norm _ le_rfl), ?_⟩
  · constructor <;> push_cast <;> linarith
  · intro f F1 F2 F3 F4 M t h hM0 hM hr z h0 h1
    exact cell_two h hM0 (x₀ := (j : ℝ) - 2) (x₁ := (j : ℝ) - 1) (x₂ := (j : ℝ)) (x₃ := (j : ℝ) + 1) (x₄ := (j : ℝ) + 2) (x₅ := (j : ℝ) + 3)
      (by ring) (by ring) (by ring) (by ring) (by ring) (fun y a b => hM y (by push_cast; exact a) (by push_cast; exact b)) h0 h1
      (ctl_le (hr (Row.ctl ((j : ℤ) - 1)) (by simp)) (by push_cast <;> ring) (by push_cast <;> ring) (by push_cast <;> ring))
      (ctl_le (hr (Row.ctl (j : ℤ)) (by simp)) (by push_cast <;> ring) (by push_cast <;> ring) (by push_cast <;> ring))
      (ctl_le (hr (Row.ctl ((j : ℤ) + 1)) (by simp)) (by push_cast <;> ring) (by push_cast <;> ring) (by push_cast <;> ring))
      (ctl_le (hr (Row.ctl ((j : ℤ) + 2)) (by simp)) (by push_cast <;> ring) (by push_cast <;> ring) (by push_cast <;> ring))
theorem rule_one : Rule (rowsOf 1) 1 2 (35 / 1152) 2 0 4 := by
  have er : rowsOf 1 = [Row.clamp, Row.ctl 1, Row.ctl 2, Row.ctl 3] := by rw [rowsOf, if_neg (by norm_num), if_pos rfl]
  rw [er]
  refine ⟨all_four clamp_pos (ctl_pos _) (ctl_pos _) (ctl_pos _),
    all_four (clamp_nodes (by norm_num)) (ctl_nodes (by norm_num) (by norm_num)) (ctl_nodes (by norm_num) (by norm_num))
      (ctl_nodes (by norm_num) (by norm_num)), by norm_num,
    all_four (clamp_norm le_rfl) (ctl_norm _ (by norm_num)) (ctl_norm _ (by norm_num)) (ctl_norm _ (by norm_num)), ?_⟩
  intro f F1 F2 F3 F4 M t h hM0 hM hr z h0 h1
  exact cell_one h hM0 (fun y a b => hM y (by push_cast; exact a) (by push_cast; exact b)) h0 h1 (clamp_le (hr Row.clamp (by simp)))
    (ctl_le (hr (Row.ctl 1) (by simp)) (by norm_num) (by norm_num) (by norm_num))
    (ctl_le (hr (Row.ctl 2) (by simp)) (by norm_num) (by norm_num) (by norm_num))
    (ctl_le (hr (Row.ctl 3) (by simp)) (by norm_num) (by norm_num) (by norm_num))
theorem rule_zero : Rule (rowsOf 0) 0 1 (1 / 24) 2 0 3 := by
  have er : rowsOf 0 = [Row.raw 0, Row.clamp, Row.ctl 1, Row.ctl 2] := by rw [rowsOf, if_pos rfl]
  rw [er]
  refine ⟨all_four (raw_pos _) clamp_pos (ctl_pos _) (ctl_pos _),
    all_four (raw_nodes (by norm_num) (by norm_num)) (clamp_nodes (by norm_num)) (ctl_nodes (by norm_num) (by norm_num))
      (ctl_nodes (by norm_num) (by norm_num)), by norm_num,
    all_four (raw_norm _ (by norm_num)) (clamp_norm le_rfl) (ctl_norm _ (by norm_num)) (ctl_norm _ (by norm_num)), ?_⟩
  intro f F1 F2 F3 F4 M t h hM0 hM hr z h0 h1
  exact cell_zero h hM0 (fun y a b => hM y (by push_cast; exact a) (by push_cast; exact b)) h0 h1 (raw_le (hr (Row.raw 0) (by simp)))
    (clamp_le (hr Row.clamp (by simp))) (ctl_le (hr (Row.ctl 1) (by simp)) (by norm_num) (by norm_num) (by norm_num))
    (ctl_le (hr (Row.ctl 2) (by simp)) (by norm_num) (by norm_num) (by norm_num))
end
end E99Hoop.Slim.S18
end

section -- E99Hoop.Interfaces.HoopLimit
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop
noncomputable section
structure HoopSeq (A : ℕ → Finset R2d) : Prop where
  opt : ∀ n, Erdos99Lean.IsMinimalOptimum (A n).card (A n)
  bare : ∀ n, Erdos99Lean.IsBareHoop (A n)
  diam : Tendsto (fun n => Metric.diam (A n : Set R2d)) atTop atTop
def radius (A : Finset R2d) : ℝ := Metric.diam (A : Set R2d) / 2
def centroid (T : Finset R2d) : R2d := (1 / 3 : ℝ) • ∑ t ∈ T, t
def HasTrace (E : Set R2d) (α : ℝ) : Prop :=
  Tendsto (fun r : ℝ => volume.real ((Metric.ball 0 1 ∩ Metric.ball (e α) r) \ E) / r ^ 2) (𝓝[>] 0) (𝓝 0)
structure HoopLimit (A : ℕ → Finset R2d) where
  o : ℕ → R2d
  tri : ℕ → Finset (Finset R2d)
  del : ∀ n, IsDelaunay (A n) (tri n)
  round : ∀ ε > 0, ∀ᶠ n in atTop, Metric.closedBall (o n) ((1 - ε) * radius (A n)) ⊆ convexHull ℝ (A n : Set R2d) ∧
    convexHull ℝ (A n : Set R2d) ⊆ Metric.closedBall (o n) ((1 + ε) * radius (A n))
  μ : Measure R2d
  fin : IsFiniteMeasure μ
  weak : ∀ f : R2d → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => (radius (A n))⁻¹ * ∑ T ∈ tri n, exF T * f ((radius (A n))⁻¹ • (centroid T - o n))) atTop (𝓝 (∫ x, f x ∂μ))
  ι : Type
  countable : Countable ι
  E : ι → Set R2d
  meas : ∀ i, MeasurableSet (E i)
  disj : Pairwise (Function.onFun Disjoint E)
  sub : ∀ i, E i ⊆ Metric.ball 0 1
  cover : volume (Metric.ball (0 : R2d) 1 \ ⋃ i, E i) = 0
  dir : ι → ℕ → ℝ
  θ : ι → ℝ
  dir_lim : ∀ i, Tendsto (fun n => tiltDist (dir i n) (θ i)) atTop (𝓝 0)
  far : ∀ i j, i ≠ j → Tendsto (fun n => radius (A n) * tiltDist (dir i n) (dir j n)) atTop atTop
  fits : ∀ i, ∀ᵐ x, x ∈ E i → ∀ σ > 0, ∀ ε > 0, ∃ s₀ > 0, ∀ (y : R2d) (s : ℝ), 0 < s → s ≤ s₀ → dist x y ≤ s / 4 →
    ∃ C : ℝ, ∀ᶠ n in atTop, ∃ (θL : ℝ) (oL : R2d),
      Fits (unitLattice θL oL) (A n : Set R2d) (Metric.closedBall (o n + radius (A n) • y) (radius (A n) * s)) σ (ε * (radius (A n) * s) ^ 2) ∧
      radius (A n) * tiltDist θL (dir i n) ≤ C
  a : ℝ → ℝ
  a_lim : ∀ᵐ α, Tendsto (fun r : ℝ => μ.real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 (a α))
instance {A : ℕ → Finset R2d} (L : HoopLimit A) : IsFiniteMeasure L.μ := L.fin
instance {A : ℕ → Finset R2d} (L : HoopLimit A) : Countable L.ι := L.countable
namespace HoopLimit
variable {A : ℕ → Finset R2d} (L : HoopLimit A)
def K (i : L.ι) : Set ℝ := {α | HasTrace (L.E i) α}
def tilt (i : L.ι) (α : ℝ) : ℝ := α + π / 2 - L.θ i
def mass : ℝ := L.μ.real (Metric.closedBall 0 1)
def inner : ℝ := L.μ.real (Metric.ball 0 1)
end HoopLimit
abbrev turn : Set ℝ := Set.Ioc 0 (2 * π)
def LimitExists : Prop :=
  ∀ A : ℕ → Finset R2d, HoopSeq A → ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (HoopLimit (A ∘ φ))
def TraceParts : Prop :=
  ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ L : HoopLimit A, (∀ i, MeasurableSet (L.K i)) ∧ ∀ᵐ α, ∃ i, α ∈ L.K i
def OneClassOfNoMass : Prop :=
  ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ L : HoopLimit A, L.inner = 0 → ∃ i, ∀ᵐ α, α ∈ L.K i
def RimMass : Prop :=
  ∀ (A : ℕ → Finset R2d) (L : HoopLimit A), IntegrableOn L.a turn ∧ (∫ α in turn, L.a α) + L.inner ≤ L.mass
def RimFloor (b : ℝ) : Prop :=
  ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ L : HoopLimit A, ∀ᵐ α, b ≤ L.a α
def FluxBound (b : ℝ) : Prop :=
  ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ (L : HoopLimit A) (ψ : L.ι → R2d → ℝ) (Λ κ : NNReal), (∀ i, LipschitzWith Λ (ψ i)) →
    (∀ i j, LipschitzWith κ (fun z => ψ i z - ψ j z)) →
    ∑' i, ∫ α in L.K i ∩ turn, deriv (fun t => ψ i (e t)) α ≤ κ * (L.inner / b)
def Exchange : Prop :=
  ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι) (S : Set ℝ), MeasurableSet S → S ⊆ L.K i →
    L.mass ≤ (∫ α in turn ∩ S, L.a α) + ∫ α in turn \ S, w (L.tilt i α)
def ExchangeFree : Prop :=
  ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ 𝒯 : ℕ → Finset (Finset R2d), (∀ n, IsDelaunay (A n) (𝒯 n)) →
    ∀ ε > 0, ∀ᶠ n in atTop, Ex (𝒯 n) ≤ ((∫ α in turn, w α) + ε) * radius (A n)
def RimPrice (b : ℝ) : Prop :=
  ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι), ∀ᵐ α, α ∈ L.K i → min (w (L.tilt i α)) (√3 * b) ≤ L.a α
def RimPrice30 : Prop :=
  ∀ (A : ℕ → Finset R2d), HoopSeq A → ∀ (L : HoopLimit A), ∀ ε > 0, ∃ x₀ > 0, ∀ i, ∀ᵐ α, α ∈ L.K i →
    tiltDist (L.tilt i α) (π / 6) ≤ x₀ → cStar - ε ≤ L.a α
end
end E99Hoop
end

section -- E99Hoop.Interfaces.SectionOne
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
def Section1 : Prop := ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ A : Finset R2d, Erdos99Lean.IsLexMinimalOptimum n A → Erdos99Lean.IsBareHoop A
def LargeCell (κ : ℝ) (A : Finset R2d) (o : R2d) (P : Finset ℂ) : Prop :=
  interior (convexHull ℝ (P : Set ℂ)) ∈ Erdos99Lean.primeFaces A ∧
    (∀ s ∈ P, s ∈ Set.extremePoints ℝ (convexHull ℝ (P : Set ℂ))) ∧
    Metric.closedBall (Erdos99.toC o) ((1 - κ) * (Metric.diam (A : Set R2d) / 2)) ⊆ convexHull ℝ (P : Set ℂ) ∧
    (A : Set R2d) ⊆ Metric.closedBall o ((1 + κ) * (Metric.diam (A : Set R2d) / 2)) ∧
    ((Erdos99Lean.edgesT A).card : ℝ) - P.card ≤ κ * Metric.diam (A : Set R2d)
theorem LargeCell.mono {κ κ' : ℝ} {A : Finset R2d} {o : R2d} {P : Finset ℂ} (h : LargeCell κ A o P) (hκ : κ ≤ κ') : LargeCell κ' A o P := by
  have hd : 0 ≤ Metric.diam (A : Set R2d) := Metric.diam_nonneg
  refine ⟨h.1, h.2.1, (Metric.closedBall_subset_closedBall ?_).trans h.2.2.1, h.2.2.2.1.trans (Metric.closedBall_subset_closedBall ?_), h.2.2.2.2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right hκ hd
def OneLargeCell : Prop :=
  ∀ κ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset R2d, Erdos99Lean.IsLexMinimalOptimum n A → ∃ (o : R2d) (P : Finset ℂ), LargeCell κ A o P
def CommonCorner : Prop :=
  ∃ κ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset R2d, Erdos99Lean.IsLexMinimalOptimum n A → ∀ (o : R2d) (P : Finset ℂ), LargeCell κ A o P →
    ∃ z ∈ Erdos99Lean.diamPoints A, Erdos99.toC z ∈ P
def HoopOfCommonCorner : Prop :=
  ∃ κ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset R2d, Erdos99Lean.IsLexMinimalOptimum n A → ∀ (o : R2d) (P : Finset ℂ), LargeCell κ A o P →
    (∃ z ∈ Erdos99Lean.diamPoints A, Erdos99.toC z ∈ P) → Erdos99Lean.IsBareHoop A
theorem section1_of_parts (h1 : OneLargeCell) (h2 : CommonCorner) (h3 : HoopOfCommonCorner) : Section1 := by
  obtain ⟨κ₂, hκ₂, N₂, h2⟩ := h2
  obtain ⟨κ₃, hκ₃, N₃, h3⟩ := h3
  obtain ⟨N₁, h1⟩ := h1 (min κ₂ κ₃) (lt_min hκ₂ hκ₃)
  refine ⟨max N₁ (max N₂ N₃), fun n hn A hA => ?_⟩
  obtain ⟨o, P, hP⟩ := h1 n ((le_max_left _ _).trans hn) A hA
  refine h3 n (((le_max_right _ _).trans (le_max_right _ _)).trans hn) A hA o P (hP.mono (min_le_right _ _)) ?_
  exact h2 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn) A hA o P (hP.mono (min_le_left _ _))
end
end E99Hoop
end

section -- Erdos99Lean.WalkCount
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem IsLexMinimalOptimum.walk_count {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    ((∑ p ∈ edgesT A, pocketB A p.1 p.2 : ℕ) : ℤ) + excessB (core A) ≤
      2 * ((diamEdges A).card : ℤ) := by
  have h1 := hA.sum_pocketB_le_ellOut
  have h2 := hA.ellOut_add_excessB_le
  have h3 : ((∑ p ∈ edgesT A, pocketB A p.1 p.2 : ℕ) : ℤ) ≤ (ellOut (core A) : ℤ) := by
    exact_mod_cast h1
  linarith
theorem IsLexMinimalOptimum.diam_excess_count {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    2 * Metric.diam (A : Set R2d) + (excessB (core A) : ℝ) ≤ 2 * ((diamEdges A).card : ℝ) := by
  have h1 := hA.two_mul_diam_le_ellOut
  have h2 := hA.ellOut_add_excessB_le
  have h3 : ((ellOut (core A) : ℕ) : ℝ) + ((excessB (core A) : ℤ) : ℝ) ≤
      2 * (((diamEdges A).card : ℕ) : ℝ) := by exact_mod_cast h2
  linarith
theorem IsLexMinimalOptimum.dist_le_pocketB {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    {v w : R2d} (hs : IsEdgeT A v w) : dist v w ≤ (pocketB A v w : ℝ) :=
  hA.isNormalForm.dist_le_pocketB (diamPoints_subset_core n A hA) hA.1.1.2.1.1
    (fun p hp q hq => core_unit_chain hA p q hp hq) hs
theorem IsLexMinimalOptimum.one_le_pocketB {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    {v w : R2d} (hs : IsEdgeT A v w) : 1 ≤ pocketB A v w := by
  have h1 := one_le_dist_of_edgeT hA.1.1.2.1.1 hs
  have h2 := hA.dist_le_pocketB hs
  have h3 : (1 : ℝ) ≤ (pocketB A v w : ℝ) := le_trans h1 h2
  exact_mod_cast h3
theorem IsLexMinimalOptimum.pocketB_eq_one_iff {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    {v w : R2d} (hs : IsEdgeT A v w) : pocketB A v w = 1 ↔ dist v w = 1 := by
  constructor
  · intro h
    by_contra hne
    have hlong : 1 < dist v w := lt_of_le_of_ne (one_le_dist_of_edgeT hA.1.1.2.1.1 hs) (Ne.symm hne)
    have h2 := hA.dist_le_pocketB hs
    rw [h, Nat.cast_one] at h2
    linarith
  · intro h
    unfold pocketB
    rw [if_pos h]
theorem IsLexMinimalOptimum.pocketB_le_ellOut {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    {p : R2d × R2d} (hp : p ∈ edgesT A) : pocketB A p.1 p.2 ≤ ellOut (core A) :=
  le_trans (Finset.single_le_sum (f := fun q : R2d × R2d => pocketB A q.1 q.2) (fun _ _ => Nat.zero_le _) hp)
    hA.sum_pocketB_le_ellOut
theorem IsLexMinimalOptimum.card_edgesT_le_ellOut {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    (edgesT A).card ≤ ellOut (core A) := by
  have h1 : (edgesT A).card ≤ ∑ p ∈ edgesT A, pocketB A p.1 p.2 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun p hp => hA.one_le_pocketB (mem_edgesT.1 hp))
  exact le_trans h1 hA.sum_pocketB_le_ellOut
theorem IsLexMinimalOptimum.card_edgesT_add_excessB_le {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    ((edgesT A).card : ℤ) + excessB (core A) ≤ 2 * ((diamEdges A).card : ℤ) := by
  have h1 : (edgesT A).card ≤ ∑ p ∈ edgesT A, pocketB A p.1 p.2 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun p hp => hA.one_le_pocketB (mem_edgesT.1 hp))
  have h2 : ((edgesT A).card : ℤ) ≤ ((∑ p ∈ edgesT A, pocketB A p.1 p.2 : ℕ) : ℤ) := by exact_mod_cast h1
  have h3 := hA.walk_count
  linarith
noncomputable def walkNum (A : Finset R2d) (c : ℕ) : ℕ :=
  ((edgesT A).filter (fun p => pocketB A p.1 p.2 = c)).card
theorem walk_form_of_sum {ι : Type*} (E : Finset ι) (c : ι → ℕ) (X Δ : ℤ) (hc : ∀ i ∈ E, 1 ≤ c i)
    (h : ((∑ i ∈ E, c i : ℕ) : ℤ) + X ≤ 2 * Δ) :
    X + ∑ i ∈ E.filter (fun i => 3 ≤ c i), ((c i : ℤ) - 2) + 2 * ((E.card : ℤ) - Δ) ≤
      ((E.filter (fun i => c i = 1)).card : ℤ) := by
  have key : ∀ i ∈ E, (2 : ℤ) - (c i : ℤ) =
      (if c i = 1 then (1 : ℤ) else 0) - (if 3 ≤ c i then ((c i : ℤ) - 2) else 0) := by
    intro i hi
    have h1 := hc i hi
    rcases (by omega : c i = 1 ∨ c i = 2 ∨ 3 ≤ c i) with h2 | h2 | h2
    · rw [if_pos h2, if_neg (by omega), h2]
      norm_num
    · rw [if_neg (by omega), if_neg (by omega), h2]
      norm_num
    · rw [if_neg (by omega), if_pos h2]
      ring
  have hsum : ∑ i ∈ E, ((2 : ℤ) - (c i : ℤ)) = ((E.filter (fun i => c i = 1)).card : ℤ) -
      ∑ i ∈ E.filter (fun i => 3 ≤ c i), ((c i : ℤ) - 2) := by
    rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_filter]
  have hl : ∑ i ∈ E, ((2 : ℤ) - (c i : ℤ)) = 2 * (E.card : ℤ) - ((∑ i ∈ E, c i : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
    ring
  linarith
theorem sum_Icc_mul_card_filter {ι : Type*} (E : Finset ι) (c : ι → ℕ) (M : ℕ) (hM : ∀ i ∈ E, c i ≤ M) :
    ∑ k ∈ Finset.Icc 3 M, ((k : ℤ) - 2) * ((E.filter (fun i => c i = k)).card : ℤ) =
      ∑ i ∈ E.filter (fun i => 3 ≤ c i), ((c i : ℤ) - 2) := by
  have h1 : ∀ k ∈ Finset.Icc 3 M, ((k : ℤ) - 2) * ((E.filter (fun i => c i = k)).card : ℤ) =
      ∑ i ∈ E.filter (fun i => c i = k), ((k : ℤ) - 2) := by
    intro k _
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_fiberwise_eq_sum_filter']
  apply Finset.sum_congr
  · ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hi, h3, -⟩
      exact ⟨hi, h3⟩
    · rintro ⟨hi, h3⟩
      exact ⟨hi, h3, hM i hi⟩
  · intro i _
    rfl
theorem IsLexMinimalOptimum.walk_form_sum {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    excessB (core A) + ∑ p ∈ (edgesT A).filter (fun p => 3 ≤ pocketB A p.1 p.2), ((pocketB A p.1 p.2 : ℤ) - 2) +
        2 * (((edgesT A).card : ℤ) - ((diamEdges A).card : ℤ)) ≤ (walkNum A 1 : ℤ) :=
  walk_form_of_sum (edgesT A) (fun p => pocketB A p.1 p.2) (excessB (core A)) ((diamEdges A).card : ℤ)
    (fun _ hp => hA.one_le_pocketB (mem_edgesT.1 hp)) hA.walk_count
theorem IsLexMinimalOptimum.walk_form {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    excessB (core A) + ∑ k ∈ Finset.Icc 3 (ellOut (core A)), ((k : ℤ) - 2) * (walkNum A k : ℤ) +
        2 * (((edgesT A).card : ℤ) - ((diamEdges A).card : ℤ)) ≤ (walkNum A 1 : ℤ) := by
  have h := hA.walk_form_sum
  have he := sum_Icc_mul_card_filter (edgesT A) (fun p => pocketB A p.1 p.2) (ellOut (core A))
    (fun p hp => hA.pocketB_le_ellOut hp)
  unfold walkNum
  rw [he]
  exact h
end Erdos99Lean
end

section -- Erdos99Lean.Centre
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
noncomputable def encRadius (K : Set R2d) : ℝ :=
  sInf {r : ℝ | ∃ c : R2d, K ⊆ Metric.closedBall c r}
noncomputable def encCentre (K : Set R2d) : R2d :=
  if h : ∃ c : R2d, K ⊆ Metric.closedBall c (encRadius K) then Classical.choose h else 0
theorem encRadius_le {K : Set R2d} (hne : K.Nonempty) {c : R2d} {r : ℝ} (h : K ⊆ Metric.closedBall c r) :
    encRadius K ≤ r := by
  refine csInf_le ⟨0, ?_⟩ ⟨c, h⟩
  rintro r' ⟨c', hc'⟩
  obtain ⟨k, hk⟩ := hne
  exact dist_nonneg.trans (Metric.mem_closedBall.1 (hc' hk))
theorem exists_encDisc {K : Set R2d} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ c : R2d, K ⊆ Metric.closedBall c (encRadius K) := by
  obtain ⟨k₀, hk₀⟩ := hne
  have hSne : {r : ℝ | ∃ c : R2d, K ⊆ Metric.closedBall c r}.Nonempty := by
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : R2d)).1 hK.isBounded
    exact ⟨r, 0, hr⟩
  have hstep : ∀ m : ℕ, ∃ c : R2d, K ⊆ Metric.closedBall c (encRadius K + 1 / ((m : ℝ) + 1)) := by
    intro m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨r, ⟨c, hc⟩, hr⟩ := exists_lt_of_csInf_lt hSne
      (show encRadius K < encRadius K + 1 / ((m : ℝ) + 1) by linarith)
    exact ⟨c, hc.trans (Metric.closedBall_subset_closedBall hr.le)⟩
  choose c hc using hstep
  have hcb : ∀ m, c m ∈ Metric.closedBall k₀ (encRadius K + 1) := by
    intro m
    have h1 := Metric.mem_closedBall.1 (hc m hk₀)
    have h2 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      linarith
    rw [Metric.mem_closedBall, dist_comm]
    linarith
  obtain ⟨c₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall k₀ (encRadius K + 1)).tendsto_subseq hcb
  refine ⟨c₀, fun x hx => ?_⟩
  rw [Metric.mem_closedBall]
  have hd : Filter.Tendsto (fun m => dist x (c (φ m))) Filter.atTop (nhds (dist x c₀)) :=
    tendsto_const_nhds.dist hlim
  have h0 : Filter.Tendsto (fun m => 1 / (((φ m : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hr : Filter.Tendsto (fun m => encRadius K + 1 / (((φ m : ℕ) : ℝ) + 1)) Filter.atTop
      (nhds (encRadius K)) := by
    have := (tendsto_const_nhds (x := encRadius K)).add h0
    rw [add_zero] at this
    exact this
  exact le_of_tendsto_of_tendsto' hd hr (fun m => Metric.mem_closedBall.1 (hc (φ m) hx))
theorem encCentre_spec {K : Set R2d} (hK : IsCompact K) (hne : K.Nonempty) :
    K ⊆ Metric.closedBall (encCentre K) (encRadius K) := by
  have h := exists_encDisc hK hne
  unfold encCentre
  rw [dif_pos h]
  exact Classical.choose_spec h
noncomputable def palBody (hPal : PalCompletion) (A : Finset R2d) : Set R2d :=
  if h : A.Nonempty then Classical.choose (hPal A h) else ∅
noncomputable def palCentre (hPal : PalCompletion) (A : Finset R2d) : R2d :=
  encCentre (palBody hPal A)
noncomputable def palRadius (hPal : PalCompletion) (A : Finset R2d) : ℝ :=
  encRadius (palBody hPal A)
noncomputable def palRho (hPal : PalCompletion) (A : Finset R2d) : ℝ :=
  Real.sqrt ((palRadius hPal A - Metric.diam (A : Set R2d) / 2) *
    (palRadius hPal A + Metric.diam (A : Set R2d) / 2))
noncomputable def psiStar (ψ : ℝ) : ℝ := min ψ (Real.pi - ψ)
theorem palBody_spec (hPal : PalCompletion) {A : Finset R2d} (hA : A.Nonempty) :
    (A : Set R2d) ⊆ palBody hPal A ∧ Convex ℝ (palBody hPal A) ∧ IsCompact (palBody hPal A) ∧
      ∀ u : R2d, ‖u‖ = 1 → dirWidth (palBody hPal A) u = Metric.diam (A : Set R2d) := by
  unfold palBody
  rw [dif_pos hA]
  exact Classical.choose_spec (hPal A hA)
theorem subset_palBall (hPal : PalCompletion) {A : Finset R2d} (hA : A.Nonempty) :
    (A : Set R2d) ⊆ palBody hPal A ∧
      palBody hPal A ⊆ Metric.closedBall (palCentre hPal A) (palRadius hPal A) := by
  obtain ⟨hAK, -, hK, -⟩ := palBody_spec hPal hA
  have hKne : (palBody hPal A).Nonempty := (Finset.coe_nonempty.2 hA).mono hAK
  exact ⟨hAK, encCentre_spec hK hKne⟩
theorem palRadius_le (hPal : PalCompletion) {A : Finset R2d} (hA : A.Nonempty) {c : R2d} {r : ℝ}
    (h : palBody hPal A ⊆ Metric.closedBall c r) : palRadius hPal A ≤ r := by
  obtain ⟨hAK, -⟩ := subset_palBall hPal hA
  exact encRadius_le ((Finset.coe_nonempty.2 hA).mono hAK) h
theorem midpoint_apply (t w : R2d) (i : Fin 2) : midpoint ℝ t w i = (t i + w i) / 2 := by
  rw [midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, invOf_eq_inv]
  ring
theorem midpoint_dist_sq_le {A : Finset R2d} {o : R2d} {R : ℝ} (hA : (A : Set R2d) ⊆ Metric.closedBall o R)
    {t w : R2d} (ht : t ∈ A) (hw : w ∈ A) (htw : dist t w = Metric.diam (A : Set R2d)) :
    dist (midpoint ℝ t w) o ^ 2 ≤ (R - Metric.diam (A : Set R2d) / 2) * (R + Metric.diam (A : Set R2d) / 2) := by
  have h1 := Metric.mem_closedBall.1 (hA (Finset.mem_coe.2 ht))
  have h2 := Metric.mem_closedBall.1 (hA (Finset.mem_coe.2 hw))
  have h1' : dist t o ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
  have h2' : dist w o ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
  have h3 := Erdos99.dist_sq_coord t w
  rw [Erdos99.dist_sq_coord] at h1' h2'
  rw [← htw, Erdos99.dist_sq_coord, midpoint_apply, midpoint_apply]
  nlinarith [h1', h2', h3]
theorem palRadius_ge (hPal : PalCompletion) {A : Finset R2d} (hA : A.Nonempty) :
    Metric.diam (A : Set R2d) / 2 ≤ palRadius hPal A := by
  obtain ⟨hAK, hKB⟩ := subset_palBall hPal hA
  obtain ⟨t, ht, w, hw, htw⟩ := exists_dist_eq_diam A hA
  have h1 := Metric.mem_closedBall.1 (hKB (hAK (Finset.mem_coe.2 ht)))
  have h2 := Metric.mem_closedBall.1 (hKB (hAK (Finset.mem_coe.2 hw)))
  have h3 := dist_triangle_right t w (palCentre hPal A)
  linarith
theorem s0b (hPal : PalCompletion) {A : Finset R2d} {t w : R2d} (ht : t ∈ A) (hw : w ∈ A)
    (htw : dist t w = Metric.diam (A : Set R2d)) :
    dist (midpoint ℝ t w) (palCentre hPal A) ≤ palRho hPal A ∧
      Metric.infDist (palCentre hPal A) (affineSpan ℝ {t, w} : Set R2d) ≤ palRho hPal A := by
  have hA : A.Nonempty := ⟨t, ht⟩
  obtain ⟨hAK, hKB⟩ := subset_palBall hPal hA
  have h := midpoint_dist_sq_le (hAK.trans hKB) ht hw htw
  have h1 : dist (midpoint ℝ t w) (palCentre hPal A) ≤ palRho hPal A := by
    unfold palRho
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt h
  refine ⟨h1, ?_⟩
  have hmem : midpoint ℝ t w ∈ (affineSpan ℝ {t, w} : Set R2d) :=
    AffineMap.lineMap_mem_affineSpan_pair _ _ _
  calc Metric.infDist (palCentre hPal A) (affineSpan ℝ {t, w} : Set R2d)
      ≤ dist (palCentre hPal A) (midpoint ℝ t w) := Metric.infDist_le_dist_of_mem hmem
    _ = dist (midpoint ℝ t w) (palCentre hPal A) := dist_comm _ _
    _ ≤ palRho hPal A := h1
theorem IsOptimal.s0b (hPal : PalCompletion) {n : ℕ} {A : Finset R2d} (_hA : IsOptimal n A) {t w : R2d}
    (ht : t ∈ A) (hw : w ∈ A) (htw : dist t w = Metric.diam (A : Set R2d)) :
    dist (midpoint ℝ t w) (palCentre hPal A) ≤ palRho hPal A ∧
      Metric.infDist (palCentre hPal A) (affineSpan ℝ {t, w} : Set R2d) ≤ palRho hPal A :=
  Erdos99Lean.s0b hPal ht hw htw
theorem abs_det2_le (a y : R2d) : |Erdos99.det2 a y| ≤ ‖a‖ * ‖y‖ := by
  have hN : ∀ x : R2d, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, E99.Skeleton.inner_eq_coord]
    ring
  have h : Erdos99.det2 a y ^ 2 ≤ (‖a‖ * ‖y‖) ^ 2 := by
    rw [mul_pow, hN, hN, det2_eq]
    nlinarith [sq_nonneg (a 0 * y 0 + a 1 * y 1)]
  rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖a‖ * ‖y‖), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h
theorem norm_le_of_two_lines {a b x : R2d} {D ρ ψ : ℝ} (hD : 0 < D) (ha : ‖a‖ = D) (hb : ‖b‖ = D)
    (hab : inner ℝ a b = D ^ 2 * Real.cos ψ) (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi)
    (hxa : |Erdos99.det2 a x| ≤ D * ρ) (hxb : |Erdos99.det2 b x| ≤ D * ρ) :
    ‖x‖ ≤ ρ / Real.sin (psiStar ψ / 2) := by
  have hN : ∀ y : R2d, ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    intro y
    rw [← real_inner_self_eq_norm_sq, E99.Skeleton.inner_eq_coord]
    ring
  have hI : inner ℝ a b = a 0 * b 0 + a 1 * b 1 := E99.Skeleton.inner_eq_coord a b
  obtain ⟨α, hα⟩ : ∃ α, α = Erdos99.det2 a x := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = Erdos99.det2 x b := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Erdos99.det2 a b := ⟨_, rfl⟩
  have hαb : |α| ≤ D * ρ := by rw [hα]; exact hxa
  have hβb : |β| ≤ D * ρ := by
    have e : β = -Erdos99.det2 b x := by
      rw [hβ, det2_eq, det2_eq]
      ring
    rw [e, abs_neg]
    exact hxb
  have hρ : 0 ≤ ρ := by
    have h0 : 0 ≤ D * ρ := (abs_nonneg α).trans hαb
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hD hneg
    linarith
  have key1 : d ^ 2 * ‖x‖ ^ 2 = ‖b‖ ^ 2 * α ^ 2 + ‖a‖ ^ 2 * β ^ 2 + 2 * α * β * inner ℝ a b := by
    rw [hN x, hN a, hN b, hI, hα, hβ, hd]
    simp only [det2_eq]
    ring
  have key2 : d ^ 2 + inner ℝ a b ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    rw [hN a, hN b, hI, hd]
    simp only [det2_eq]
    ring
  rw [ha, hb, hab] at key1 key2
  obtain ⟨c, hc⟩ : ∃ c, c = Real.cos ψ := ⟨_, rfl⟩
  rw [← hc] at key1 key2
  have hα2 : α ^ 2 ≤ (D * ρ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hαb 2
  have hβ2 : β ^ 2 ≤ (D * ρ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hβb 2
  have hαβ : α * β * c ≤ (D * ρ) ^ 2 * |c| := by
    calc α * β * c ≤ |α * β * c| := le_abs_self _
      _ = |α| * |β| * |c| := by rw [abs_mul, abs_mul]
      _ ≤ (D * ρ) * (D * ρ) * |c| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg c)
        exact mul_le_mul hαb hβb (abs_nonneg β) (by positivity)
      _ = (D * ρ) ^ 2 * |c| := by ring
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have k1 := mul_le_mul_of_nonneg_left hα2 hD2
  have k2 := mul_le_mul_of_nonneg_left hβ2 hD2
  have k3 := mul_le_mul_of_nonneg_left hαβ hD2
  have hmain : D ^ 4 * ((1 - c ^ 2) * ‖x‖ ^ 2) ≤ D ^ 4 * (2 * ρ ^ 2 * (1 + |c|)) := by
    have hd2 : d ^ 2 = D ^ 4 * (1 - c ^ 2) := by linear_combination key2
    have e : D ^ 4 * ((1 - c ^ 2) * ‖x‖ ^ 2) = d ^ 2 * ‖x‖ ^ 2 := by rw [hd2]; ring
    rw [e, key1]
    linarith [k1, k2, k3]
  have hD4 : 0 < D ^ 4 := by positivity
  have h5 : (1 - c ^ 2) * ‖x‖ ^ 2 ≤ 2 * ρ ^ 2 * (1 + |c|) := le_of_mul_le_mul_left hmain hD4
  have hc1 : 0 < 1 + |c| := by
    have := abs_nonneg c
    linarith
  have h6 : (1 + |c|) * ((1 - |c|) * ‖x‖ ^ 2) ≤ (1 + |c|) * (2 * ρ ^ 2) := by
    have e : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
    rw [e] at h5
    linarith [h5]
  have h7 : (1 - |c|) * ‖x‖ ^ 2 ≤ 2 * ρ ^ 2 := le_of_mul_le_mul_left h6 hc1
  have hps0 : 0 < psiStar ψ := lt_min hψ0 (by linarith)
  have hps1 : psiStar ψ ≤ Real.pi / 2 := by
    unfold psiStar
    rcases le_total ψ (Real.pi - ψ) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  have habs : |c| = Real.cos (psiStar ψ) := by
    rw [hc]
    unfold psiStar
    rcases le_total ψ (Real.pi - ψ) with h | h
    · rw [min_eq_left h, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
    · rw [min_eq_right h, Real.cos_pi_sub,
        abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))]
  have hhalf : 1 - Real.cos (psiStar ψ) = 2 * Real.sin (psiStar ψ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (psiStar ψ / 2)
    have h2 := Real.sin_sq_add_cos_sq (psiStar ψ / 2)
    rw [show 2 * (psiStar ψ / 2) = psiStar ψ by ring] at h1
    linarith
  have hs : 0 < Real.sin (psiStar ψ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  rw [habs, hhalf] at h7
  have hsx : Real.sin (psiStar ψ / 2) * ‖x‖ ≤ ρ := by
    by_contra hlt
    push Not at hlt
    have h8 := mul_self_lt_mul_self hρ hlt
    have e1 : Real.sin (psiStar ψ / 2) * ‖x‖ * (Real.sin (psiStar ψ / 2) * ‖x‖) =
        Real.sin (psiStar ψ / 2) ^ 2 * ‖x‖ ^ 2 := by ring
    have e2 : 2 * Real.sin (psiStar ψ / 2) ^ 2 * ‖x‖ ^ 2 = 2 * (Real.sin (psiStar ψ / 2) ^ 2 * ‖x‖ ^ 2) := by ring
    rw [e1] at h8
    rw [e2] at h7
    have e3 : ρ * ρ = ρ ^ 2 := by ring
    rw [e3] at h8
    linarith
  rw [le_div_iff₀ hs]
  linarith
theorem IsLexMinimalOptimum.inner_partners {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {v w : R2d}
    (hs : IsEdgeT A v w) {θm θp : ℝ} {wm wp : R2d} (hwm : wm ∈ A)
    (hvwm : dist v wm = Metric.diam (A : Set R2d)) (hθwm : ∠ w v wm = θm) (hwp : wp ∈ A)
    (hwwp : dist w wp = Metric.diam (A : Set R2d)) (hθwp : ∠ v w wp = θp) :
    inner ℝ (wm - v) (wp - w) = Metric.diam (A : Set R2d) ^ 2 * Real.cos (Real.pi - θm - θp) := by
  have hvA : v ∈ A := diamPoints_subset A hs.1
  have hwA : w ∈ A := diamPoints_subset A hs.2.1
  have hang : ∀ a b x : R2d, ∠ b a x = InnerProductGeometry.angle (b - a) (x - a) := by
    intro a b x
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub]
  have hsC := (h.isCcwHullSide_core_iff_edgeT v w).2 hs
  have hwmC : wm ∈ core A :=
    diamPoints_subset_core n A h ((mem_diamPoints A wm).2 ⟨hwm, v, hvA, by rw [dist_comm]; exact hvwm⟩)
  have hwpC : wp ∈ core A :=
    diamPoints_subset_core n A h ((mem_diamPoints A wp).2 ⟨hwp, w, hwA, by rw [dist_comm]; exact hwwp⟩)
  have hwm_side : 0 ≤ 1 * Erdos99.det2 (w - v) (wm - v) := by
    rw [one_mul]
    exact hsC.2.2.2 wm hwmC
  have hwp_side : 0 ≤ -1 * Erdos99.det2 (v - w) (wp - w) := by
    have e : -1 * Erdos99.det2 (v - w) (wp - w) = Erdos99.det2 (w - v) (wp - v) := by
      simp only [det2_eq, PiLp.sub_apply]
      ring
    rw [e]
    exact hsC.2.2.2 wp hwpC
  obtain ⟨hcm, hsm⟩ := cos_sin_of_det2 (Or.inl rfl) hwm_side
  obtain ⟨hcp, hsp⟩ := cos_sin_of_det2 (Or.inr rfl) hwp_side
  rw [← hang, hθwm] at hcm
  rw [← hang, hθwm] at hsm
  rw [← hang, hθwp] at hcp
  rw [← hang, hθwp] at hsp
  have hnm : ‖wm - v‖ = Metric.diam (A : Set R2d) := by rw [← dist_eq_norm, dist_comm]; exact hvwm
  have hnp : ‖wp - w‖ = Metric.diam (A : Set R2d) := by rw [← dist_eq_norm, dist_comm]; exact hwwp
  have hne : ‖v - w‖ = ‖w - v‖ := norm_sub_rev v w
  rw [hnm] at hcm hsm
  rw [hnp, hne] at hcp hsp
  have hvw : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hs.2.2.1))
  have hid : ‖w - v‖ ^ 2 * inner ℝ (wm - v) (wp - w) =
      inner ℝ (wm - v) (w - v) * (-inner ℝ (wp - w) (v - w)) +
      (1 * Erdos99.det2 (w - v) (wm - v)) * (-1 * Erdos99.det2 (v - w) (wp - w)) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [E99.Skeleton.inner_eq_coord, det2_eq, PiLp.sub_apply]
    ring
  rw [hcm, hsm, hcp, hsp] at hid
  have hcos : Real.cos (Real.pi - θm - θp) = Real.sin θm * Real.sin θp - Real.cos θm * Real.cos θp := by
    rw [show Real.pi - θm - θp = Real.pi - (θm + θp) by ring, Real.cos_pi_sub, Real.cos_add]
    ring
  rw [hcos]
  have hz : ‖w - v‖ ^ 2 * (inner ℝ (wm - v) (wp - w) - Metric.diam (A : Set R2d) ^ 2 *
      (Real.sin θm * Real.sin θp - Real.cos θm * Real.cos θp)) = 0 := by
    linear_combination hid
  rcases mul_eq_zero.1 hz with h0 | h0
  · exfalso
    have := pow_pos hvw 2
    linarith
  · linarith
theorem IsLexMinimalOptimum.b3b_lines (hPal : PalCompletion) {n : ℕ} {A : Finset R2d}
    (_h : IsLexMinimalOptimum n A) {v w : R2d} (hs : IsEdgeT A v w) {wm wp : R2d} (hwm : wm ∈ A)
    (hvwm : dist v wm = Metric.diam (A : Set R2d)) (hwp : wp ∈ A)
    (hwwp : dist w wp = Metric.diam (A : Set R2d)) :
    Metric.infDist (palCentre hPal A) (affineSpan ℝ {v, wm} : Set R2d) ≤ palRho hPal A ∧
      Metric.infDist (palCentre hPal A) (affineSpan ℝ {w, wp} : Set R2d) ≤ palRho hPal A :=
  ⟨(s0b hPal (diamPoints_subset A hs.1) hwm hvwm).2, (s0b hPal (diamPoints_subset A hs.2.1) hwp hwwp).2⟩
theorem IsLexMinimalOptimum.b3d_typeB (hPal : PalCompletion) {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {v w : R2d} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {θm θp : ℝ} (hθm : IsLargestPartnerAngle A v w θm)
    (hθp : IsLargestPartnerAngle A w v θp) {wm wp : R2d} (hwm : wm ∈ A)
    (hvwm : dist v wm = Metric.diam (A : Set R2d)) (hθwm : ∠ w v wm = θm) (hwp : wp ∈ A)
    (hwwp : dist w wp = Metric.diam (A : Set R2d)) (hθwp : ∠ v w wp = θp) (hmp : wm ≠ wp) :
    ∃ z, z ∈ openSegment ℝ v wm ∧ z ∈ openSegment ℝ w wp ∧
      0 < Real.pi - θm - θp ∧ Real.pi - θm - θp < Real.pi ∧
      dist z (palCentre hPal A) ≤ palRho hPal A / Real.sin (psiStar (Real.pi - θm - θp) / 2) := by
  obtain ⟨⟨hθm0, hθm1⟩, ⟨hθp0, hθp1⟩, -, -, -, -⟩ :=
    h.b3a hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  obtain ⟨z, hz1, hz2, -, -, -, hB⟩ := h.b3d hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  obtain ⟨hzo1, hzo2⟩ := hB hmp
  have hψ0 : 0 < Real.pi - θm - θp := by linarith
  have hψ1 : Real.pi - θm - θp < Real.pi := by linarith
  refine ⟨z, hzo1, hzo2, hψ0, hψ1, ?_⟩
  have hmin : IsMinimalOptimum n A := h.1
  have hD : 0 < Metric.diam (A : Set R2d) := lt_of_lt_of_le zero_lt_one (one_le_diam A hmin.1.2.1)
  have hvA : v ∈ A := diamPoints_subset A hs.1
  have hwA : w ∈ A := diamPoints_subset A hs.2.1
  obtain ⟨o, ho⟩ : ∃ o, o = palCentre hPal A := ⟨_, rfl⟩
  rw [← ho]
  have hline : ∀ p q : R2d, p ∈ A → q ∈ A → dist p q = Metric.diam (A : Set R2d) →
      Erdos99.det2 (q - p) (z - p) = 0 →
      |Erdos99.det2 (q - p) (o - z)| ≤ Metric.diam (A : Set R2d) * palRho hPal A := by
    intro p q hp hq hpq hzl
    have hm := (s0b hPal hp hq hpq).1
    rw [← ho] at hm
    have e : Erdos99.det2 (q - p) (o - z) =
        Erdos99.det2 (q - p) (o - midpoint ℝ p q) - Erdos99.det2 (q - p) (z - p) := by
      simp only [det2_eq, PiLp.sub_apply, midpoint_apply]
      ring
    rw [e, hzl, sub_zero]
    have hn : ‖q - p‖ = Metric.diam (A : Set R2d) := by rw [← dist_eq_norm, dist_comm]; exact hpq
    calc |Erdos99.det2 (q - p) (o - midpoint ℝ p q)| ≤ ‖q - p‖ * ‖o - midpoint ℝ p q‖ := abs_det2_le _ _
      _ = Metric.diam (A : Set R2d) * dist (midpoint ℝ p q) o := by rw [hn, ← dist_eq_norm, dist_comm]
      _ ≤ Metric.diam (A : Set R2d) * palRho hPal A := mul_le_mul_of_nonneg_left hm hD.le
  have hxa := hline v wm hvA hwm hvwm (det2_eq_zero_of_mem_segment hz1)
  have hxb := hline w wp hwA hwp hwwp (det2_eq_zero_of_mem_segment hz2)
  have hnm : ‖wm - v‖ = Metric.diam (A : Set R2d) := by rw [← dist_eq_norm, dist_comm]; exact hvwm
  have hnp : ‖wp - w‖ = Metric.diam (A : Set R2d) := by rw [← dist_eq_norm, dist_comm]; exact hwwp
  have hab := h.inner_partners hs hwm hvwm hθwm hwp hwwp hθwp
  have := norm_le_of_two_lines hD hnm hnp hab hψ0 hψ1 hxa hxb
  rw [dist_comm, dist_eq_norm]
  exact this
end Erdos99Lean
end
