import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part020
import Conjectures.Erdos.P99.Part033
import Conjectures.Erdos.P99.Part034
import Conjectures.Erdos.P99.Part038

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

section -- E99Hoop.Cert.CircNode
open Real
namespace E99Hoop.PairCert.CT
noncomputable section
set_option maxRecDepth 100000 in
def ex (x : ℝ) : ℂ := Complex.exp ((x : ℝ) * Complex.I)
set_option maxRecDepth 100000 in
theorem norm_ex (x : ℝ) : ‖ex x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
set_option maxRecDepth 100000 in
theorem norm_ex_le (x : ℝ) : ‖ex x‖ ≤ 1 := (norm_ex x).le
set_option maxRecDepth 100000 in
theorem ex_mul (x y : ℝ) : ex x * ex y = ex (x + y) := by
  unfold ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
set_option maxRecDepth 100000 in
theorem ex_zero : ex 0 = 1 := by simp [ex]
set_option maxRecDepth 100000 in
theorem ex_parts (x : ℝ) : ex x = ((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I := by
  rw [ex, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
set_option maxRecDepth 100000 in
theorem Ax.mex {x y e f n m : ℕ} {a b c : ℝ} (h : Ax x e (ex a) n) (k : Ax y f (ex b) m) (hn : n ≤ 2 ^ 50) (hm : m ≤ 2 ^ 50) (hc : a + b = c) :
    Ax (PairCert.mm x y) (e + f) (ex c) (n + m + 1) := (h.mm k (norm_ex_le a) (norm_ex_le b) hn hm).congr (by rw [ex_mul, hc])
structure NodeOK (nd : Nd) (β : ℝ) : Prop where
  A : ∀ p ≤ 4, Ax (nthL 0 nd.A p) 360 (ex (2 * π * Real.cos β * p)) 130000
  B : ∀ h ≤ 12, Ax (nthL 0 nd.B h) 540 (ex (2 * π / √3 * Real.sin β * ((h : ℝ) - 6))) 130000
  u0 : Ax nd.u0 630 (ex (3 * β * (-7))) 20000
  u1 : Ax nd.u1 630 (ex (3 * β * (-5))) 20000
  u2 : Ax nd.u2 630 (ex (3 * β * (-3))) 20000
  u3 : Ax nd.u3 630 (ex (3 * β * (-1))) 20000
  u4 : Ax nd.u4 630 (ex (3 * β * 1)) 20000
  u5 : Ax nd.u5 630 (ex (3 * β * 3)) 20000
  u6 : Ax nd.u6 630 (ex (3 * β * 5)) 20000
  u7 : Ax nd.u7 630 (ex (3 * β * 7)) 20000
  W : Ax nd.W 1551 ((4 * Real.sin (3 * β) : ℝ) : ℂ) 9000
  T : abs ((nd.T : ℝ) / 2 ^ 1551 - 3 * |Real.sin (3 * β)|) ≤ 4000 * u100
  ok : nd.ok = true → 1 / 2 ^ 14 ≤ |Real.sin (3 * β)|
set_option maxRecDepth 100000 in
theorem all5 {P : ℕ → ℕ → Prop} {x0 x1 x2 x3 x4 : ℕ} (h0 : P 0 x0) (h1 : P 1 x1) (h2 : P 2 x2) (h3 : P 3 x3) (h4 : P 4 x4) :
    ∀ p ≤ 4, P p (nthL 0 [x0, x1, x2, x3, x4] p) := by
  intro p hp
  interval_cases p
  exacts [h0, h1, h2, h3, h4]
set_option maxRecDepth 100000 in
theorem all13 {P : ℕ → ℕ → Prop} {x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 m : ℕ} (h0 : P 0 x0) (h1 : P 1 x1) (h2 : P 2 x2) (h3 : P 3 x3) (h4 : P 4 x4) (h5 : P 5 x5)
    (h6 : P 6 m) (h7 : P 7 y5) (h8 : P 8 y4) (h9 : P 9 y3) (h10 : P 10 y2) (h11 : P 11 y1) (h12 : P 12 y0) :
    ∀ p ≤ 12, P p (nthL 0 (appL [x0, x1, x2, x3, x4, x5] (List.cons m (revL [y0, y1, y2, y3, y4, y5]))) p) := by
  intro p hp
  interval_cases p
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
set_option maxRecDepth 100000 in
theorem powA_eq (a : ℕ) : powA a = [Nat.pow 2 360, Nat.shiftLeft a 270, Nat.shiftLeft (mm a a) 180, Nat.shiftLeft (mm (mm a a) a) 90, mm (mm a a) (mm a a)] := rfl
set_option maxRecDepth 100000 in
def pw (b : ℕ) (k : ℕ) : ℕ := match k with
  | 0 => mm (mm (mm b b) b) (mm (mm b b) b)
  | 1 => Nat.shiftLeft (mm (mm (mm b b) (mm b b)) b) 90
  | 2 => Nat.shiftLeft (mm (mm b b) (mm b b)) 180
  | 3 => Nat.shiftLeft (mm (mm b b) b) 270
  | 4 => Nat.shiftLeft (mm b b) 360
  | _ => Nat.shiftLeft b 450
set_option maxRecDepth 100000 in
theorem powB_eq (b : ℕ) : powB b = [pw b 0, pw b 1, pw b 2, pw b 3, pw b 4, pw b 5] := rfl
set_option maxRecDepth 100000 in
theorem powA_ap {a : ℕ} {x : ℝ} (h : Ax a 90 (ex x) 21000) : ∀ p ≤ 4, Ax (nthL 0 (powA a) p) 360 (ex (x * p)) 130000 := by
  have h2 := h.mex h (by norm_num) (by norm_num) (show x + x = x * 2 by ring)
  have h3 := h2.mex h (by norm_num) (by norm_num) (show x * 2 + x = x * 3 by ring)
  have h4 := h2.mex h2 (by norm_num) (by norm_num) (show x * 2 + x * 2 = x * 4 by ring)
  rw [powA_eq]
  refine all5 (P := fun p y => Ax y 360 (ex (x * (p : ℕ))) 130000) ?_ ?_ ?_ ?_ ?_
  · exact ((Ax.one 360).congr (by simp [ex_zero])).mono (by norm_num)
  · exact ((h.shl 270).congr (by simp)).mono (by norm_num)
  · exact ((h2.shl 180).congr (by norm_num)).mono (by norm_num)
  · exact ((h3.shl 90).congr (by norm_num)).mono (by norm_num)
  · exact (h4.congr (by norm_num)).mono (by norm_num)
set_option maxRecDepth 100000 in
theorem powB_ap {b : ℕ} {x : ℝ} (h : Ax b 90 (ex x) 21000) : ∀ k < 6, Ax (pw b k) 540 (ex (x * (6 - k))) 130000 := by
  have h2 := h.mex h (by norm_num) (by norm_num) (show x + x = x * 2 by ring)
  have h3 := h2.mex h (by norm_num) (by norm_num) (show x * 2 + x = x * 3 by ring)
  have h4 := h2.mex h2 (by norm_num) (by norm_num) (show x * 2 + x * 2 = x * 4 by ring)
  have h5 := h4.mex h (by norm_num) (by norm_num) (show x * 4 + x = x * 5 by ring)
  have h6 := h3.mex h3 (by norm_num) (by norm_num) (show x * 3 + x * 3 = x * 6 by ring)
  intro k hk
  interval_cases k
  · exact (h6.congr (by norm_num)).mono (by norm_num)
  · exact ((h5.shl 90).congr (by norm_num)).mono (by norm_num)
  · exact ((h4.shl 180).congr (by norm_num)).mono (by norm_num)
  · exact ((h3.shl 270).congr (by norm_num)).mono (by norm_num)
  · exact ((h2.shl 360).congr (by norm_num)).mono (by norm_num)
  · exact ((h.shl 450).congr (by norm_num)).mono (by norm_num)
set_option maxRecDepth 100000 in
theorem listB_ap {b b' : ℕ} {x : ℝ} (h : Ax b 90 (ex x) 21000) (h' : Ax b' 90 (ex (-x)) 21000) :
    ∀ k ≤ 12, Ax (nthL 0 (appL (powB b') (List.cons (Nat.pow 2 540) (revL (powB b)))) k) 540 (ex (x * ((k : ℝ) - 6))) 130000 := by
  have p := powB_ap h
  have n := powB_ap h'
  rw [powB_eq, powB_eq]
  refine all13 (P := fun k y => Ax y 540 (ex (x * (((k : ℕ) : ℝ) - 6))) 130000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (n 0 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (n 1 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (n 2 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (n 3 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (n 4 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (n 5 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact ((Ax.one 540).congr (by rw [← ex_zero]; congr 1; push_cast; ring)).mono (by norm_num)
  · exact (p 5 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (p 4 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (p 3 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (p 2 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (p 1 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (p 0 (by norm_num)).congr (by congr 1; push_cast; ring)
set_option maxRecDepth 100000 in
def Near (m : ℕ) (x : ℝ) : Prop := |(m : ℝ) / 2 ^ 90 - x| ≤ 1025 * u100
set_option maxRecDepth 100000 in
theorem trig_quad (φ : ℝ) (q : ℕ) (hq : q < 4) :
    (q = 0 ∧ Real.cos (φ + q * (π / 2)) = Real.cos φ ∧ Real.sin (φ + q * (π / 2)) = Real.sin φ) ∨
    (q = 1 ∧ Real.cos (φ + q * (π / 2)) = -Real.sin φ ∧ Real.sin (φ + q * (π / 2)) = Real.cos φ) ∨
    (q = 2 ∧ Real.cos (φ + q * (π / 2)) = -Real.cos φ ∧ Real.sin (φ + q * (π / 2)) = -Real.sin φ) ∨
    (q = 3 ∧ Real.cos (φ + q * (π / 2)) = Real.sin φ ∧ Real.sin (φ + q * (π / 2)) = -Real.cos φ) := by
  interval_cases q
  · left; simp
  · right; left
    rw [show φ + ((1 : ℕ) : ℝ) * (π / 2) = φ + π / 2 by push_cast; ring, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    exact ⟨rfl, rfl, rfl⟩
  · right; right; left
    rw [show φ + ((2 : ℕ) : ℝ) * (π / 2) = φ + π by push_cast; ring, Real.cos_add_pi, Real.sin_add_pi]
    exact ⟨rfl, rfl, rfl⟩
  · right; right; right
    rw [show φ + ((3 : ℕ) : ℝ) * (π / 2) = φ + π / 2 + π by push_cast; ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, neg_neg]
    exact ⟨rfl, rfl, rfl⟩
set_option maxRecDepth 100000 in
theorem sel_ap {K m : ℕ} {κ X x : ℝ} (hK : |(K : ℝ) * u100 - κ| ≤ 500 * u100) (h0 : 0 ≤ κ) (h1 : κ ≤ 2 * π) (hm : Near m X) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    {b : Bool} (hb : x = if b then -X else X) :
    Ax (sel b (toP (expCS (Nat.shiftRight (Nat.mul K m) 90))) (toN (expCS (Nat.shiftRight (Nat.mul K m) 90)))) 90 (ex (κ * x)) 21000 ∧
      Ax (sel b (toN (expCS (Nat.shiftRight (Nat.mul K m) 90))) (toP (expCS (Nat.shiftRight (Nat.mul K m) 90)))) 90 (ex (-(κ * x))) 21000 := by
  obtain ⟨p, n⟩ := expP_ap hK h0 h1 hX0 hX1 hm
  cases b
  · have : x = X := by simpa using hb
    subst this
    exact ⟨p, n⟩
  · have : x = -X := by simpa using hb
    subst this
    exact ⟨n.congr (by rw [ex, mul_neg]), p.congr (by rw [ex, mul_neg, neg_neg])⟩
set_option maxRecDepth 100000 in
theorem near_cx {c s : ℕ} {φ : ℝ} (hc : Near c (Real.cos φ)) (hs : Near s (Real.sin φ)) :
    ‖((c : ℂ) + (s : ℂ) * Complex.I) / 2 ^ 90 - ex φ‖ ≤ (2050 : ℕ) * u100 := by
  have e : ((c : ℂ) + (s : ℂ) * Complex.I) / 2 ^ 90 - ex φ = (((c : ℝ) / 2 ^ 90 - Real.cos φ : ℝ) : ℂ) + (((s : ℝ) / 2 ^ 90 - Real.sin φ : ℝ) : ℂ) * Complex.I := by
    rw [ex_parts]
    push_cast
    ring
  rw [e]
  refine (norm_le_two hc hs).trans (le_of_eq ?_)
  push_cast
  ring
set_option maxRecDepth 100000 in
theorem ex_quad (φ : ℝ) (q : ℕ) : ex (φ + q * (π / 2)) = ex φ * Complex.I ^ q := by
  rw [← ex_mul]
  congr 1
  rw [ex, show ((((q : ℝ) * (π / 2) : ℝ)) : ℂ) * Complex.I = (q : ℂ) * ((π / 2 : ℂ) * Complex.I) by push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
set_option maxRecDepth 100000 in
theorem vw_ap {c s q : ℕ} {φ θ : ℝ} (hc : Near c (Real.cos φ)) (hs : Near s (Real.sin φ)) (hθ : ex θ = ex (φ + q * (π / 2))) :
    Ax (mm (Nat.add c (Nat.mul s rX)) (Nat.pow rX q)) 90 (ex θ) 2050 ∧ Ax (mm (Nat.add c (Nat.mul s rY)) (Nat.pow rY q)) 90 (ex (-θ)) 2050 := by
  have h := near_cx hc hs
  have hI : ‖Complex.I ^ q‖ = 1 := by rw [norm_pow, Complex.norm_I, one_pow]
  have h1 : ‖((c : ℂ) + (s : ℂ) * Complex.I) * Complex.I ^ q / 2 ^ 90 - ex θ‖ ≤ (2050 : ℕ) * u100 := by
    rw [hθ, ex_quad, show ((c : ℂ) + (s : ℂ) * Complex.I) * Complex.I ^ q / 2 ^ 90 - ex φ * Complex.I ^ q =
      (((c : ℂ) + (s : ℂ) * Complex.I) / 2 ^ 90 - ex φ) * Complex.I ^ q by ring, norm_mul, hI, mul_one]
    exact h
  have hcj : ex (-θ) = (starRingEnd ℂ) (ex θ) := by
    unfold ex
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  refine ⟨⟨_, ((Cx.nat c).add ((Cx.nat s).mul Cx.X)).mm (Cx.X.pow q), h1⟩, ⟨_, ((Cx.nat c).add ((Cx.nat s).mul Cx.Y)).mm (Cx.Y.pow q), ?_⟩⟩
  have e : ((c : ℂ) + (s : ℂ) * (-Complex.I)) * (-Complex.I) ^ q / 2 ^ 90 - ex (-θ) =
      (starRingEnd ℂ) (((c : ℂ) + (s : ℂ) * Complex.I) * Complex.I ^ q / 2 ^ 90 - ex θ) := by
    rw [hcj]
    simp only [map_sub, map_div₀, map_mul, map_add, map_pow, Complex.conj_I, Complex.conj_ofNat, Complex.conj_natCast]
  rw [e, Complex.norm_conj]
  exact h1
set_option maxRecDepth 100000 in
theorem mm_le (x y : ℕ) : mm x y ≤ rM := (mm_lt x y).le
set_option maxRecDepth 100000 in
theorem two_X_le : Nat.mul 2 rX ≤ rM := by
  have h := rX_pos
  have h2 : 2 ≤ rX := by
    rw [rX_eq]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 1800 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  rw [rM_eq]
  exact (Nat.mul_le_mul_right _ h2).trans (Nat.le_succ _)
set_option maxRecDepth 100000 in
theorem W_ap {v w : ℕ} {θ : ℝ} (hv : Ax v 90 (ex θ) 2050) (hw : Ax w 90 (ex (-θ)) 2050) (hwM : w ≤ rM) :
    Ax (Nat.shiftLeft (mm (Nat.add v (Nat.sub rM w)) (Nat.sub rM (Nat.mul 2 rX))) 1461) 1551 ((4 * Real.sin θ : ℝ) : ℂ) 9000 := by
  obtain ⟨a, a1, a2⟩ := hv
  obtain ⟨b, b1, b2⟩ := hw
  have h1 : Ax (mm (Nat.add v (Nat.sub rM w)) (Nat.sub rM (Nat.mul 2 rX))) 90 ((4 * Real.sin θ : ℝ) : ℂ) 9000 := by
    refine ⟨_, (a1.add (b1.neg hwM)).mm (((Cx.nat 2).mul Cx.X).neg two_X_le), ?_⟩
    have e : (a + -b) * -(((2 : ℕ) : ℂ) * Complex.I) / 2 ^ 90 - ((4 * Real.sin θ : ℝ) : ℂ) = ((a / 2 ^ 90 - ex θ) - (b / 2 ^ 90 - ex (-θ))) * (-(2 * Complex.I)) := by
      rw [ex_parts, ex_parts, Real.cos_neg, Real.sin_neg]
      push_cast
      have := Complex.I_mul_I
      linear_combination (-4 * Complex.sin θ) * this
    have hn : ‖-(2 * Complex.I)‖ = 2 := by rw [norm_neg, norm_mul, Complex.norm_I, mul_one]; norm_num
    rw [e, norm_mul, hn]
    have := norm_sub_le (a / 2 ^ 90 - ex θ) (b / 2 ^ 90 - ex (-θ))
    have hu := u100_pos
    push_cast at a2 b2 ⊢
    linarith
  exact h1.shl 1461
set_option maxRecDepth 100000 in
theorem T_ap {m : ℕ} {S : ℝ} (hm : Near m |S|) : abs (((Nat.shiftLeft (Nat.mul 3 m) 1461 : ℕ) : ℝ) / 2 ^ 1551 - 3 * |S|) ≤ 4000 * u100 := by
  have e : (Nat.shiftLeft (Nat.mul 3 m) 1461 : ℕ) = 3 * m * 2 ^ 1461 := Nat.shiftLeft_eq _ _
  have e2 : (2 : ℝ) ^ 1551 = 2 ^ 90 * 2 ^ 1461 := by rw [← pow_add]
  have h0 : (2 : ℝ) ^ 1461 ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [e, e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_mul_right _ _ h0]
  push_cast
  have h1 : 3 * (m : ℝ) / 2 ^ 90 - 3 * |S| = 3 * ((m : ℝ) / 2 ^ 90 - |S|) := by ring
  rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  unfold Near at hm
  have hu := u100_pos
  linarith
set_option maxRecDepth 100000 in
theorem ok_ap {m : ℕ} {S : ℝ} (hm : Near m |S|) (h : Nat.ble (Nat.pow 2 77) m = true) : 1 / 2 ^ 14 ≤ |S| := by
  have h1 : 2 ^ 77 ≤ m := Nat.le_of_ble_eq_true h
  have h2 : (2 : ℝ) ^ 77 ≤ m := by exact_mod_cast h1
  have h3 : (2 : ℝ) ^ 77 / 2 ^ 90 ≤ (m : ℝ) / 2 ^ 90 := by gcongr
  have h4 := (abs_le.1 hm).2
  have h5 : (2 : ℝ) ^ 77 / 2 ^ 90 - 1025 * u100 ≥ 1 / 2 ^ 14 := by unfold u100; norm_num
  linarith
set_option maxRecDepth 100000 in
theorem nodeQ_ok {c s q c3 s3 q3 : ℕ} {φ φ3 β : ℝ} (hc : Near c (Real.cos φ)) (hs : Near s (Real.sin φ)) (hq : q < 4) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ π / 2)
    (hβ : β = φ + q * (π / 2)) (hc3 : Near c3 (Real.cos φ3)) (hs3 : Near s3 (Real.sin φ3)) (hq3 : q3 < 4) (h30 : 0 ≤ φ3) (h31 : φ3 ≤ π / 2) (m : ℕ)
    (hβ3 : 3 * β = φ3 + q3 * (π / 2) + m * (2 * π)) : NodeOK (nodeQ c s q c3 s3 q3) β := by
  have hp := Real.pi_pos
  have c0 : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hφ1⟩
  have s0 : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith)
  have c1 := Real.cos_le_one φ
  have s1 := Real.sin_le_one φ
  have c30 : 0 ≤ Real.cos φ3 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h31⟩
  have s30 : 0 ≤ Real.sin φ3 := Real.sin_nonneg_of_nonneg_of_le_pi h30 (by linarith)
  have hκ0 : 0 ≤ 2 * π / √3 := by positivity
  have hA : Ax (sel (Nat.beq (Nat.div (Nat.succ q) 2) 1) (toP (expCS (Nat.shiftRight (Nat.mul ckA2 (sel (Nat.beq (Nat.mod q 2) 1) c s)) 90)))
      (toN (expCS (Nat.shiftRight (Nat.mul ckA2 (sel (Nat.beq (Nat.mod q 2) 1) c s)) 90)))) 90 (ex (2 * π * Real.cos β)) 21000 := by
    rw [hβ]
    rcases trig_quad φ q hq with ⟨rfl, e, -⟩ | ⟨rfl, e, -⟩ | ⟨rfl, e, -⟩ | ⟨rfl, e, -⟩
    · exact (sel_ap (b := false) pi_near (by linarith) le_rfl hc c0 c1 (by rw [e]; rfl)).1
    · exact (sel_ap (b := true) pi_near (by linarith) le_rfl hs s0 s1 (by rw [e]; rfl)).1
    · exact (sel_ap (b := true) pi_near (by linarith) le_rfl hc c0 c1 (by rw [e]; rfl)).1
    · exact (sel_ap (b := false) pi_near (by linarith) le_rfl hs s0 s1 (by rw [e]; rfl)).1
  have hB : Ax (sel (Nat.ble 2 q) (toP (expCS (Nat.shiftRight (Nat.mul ckB2 (sel (Nat.beq (Nat.mod q 2) 1) s c)) 90)))
      (toN (expCS (Nat.shiftRight (Nat.mul ckB2 (sel (Nat.beq (Nat.mod q 2) 1) s c)) 90)))) 90 (ex (2 * π / √3 * Real.sin β)) 21000 ∧
      Ax (sel (Nat.ble 2 q) (toN (expCS (Nat.shiftRight (Nat.mul ckB2 (sel (Nat.beq (Nat.mod q 2) 1) s c)) 90)))
      (toP (expCS (Nat.shiftRight (Nat.mul ckB2 (sel (Nat.beq (Nat.mod q 2) 1) s c)) 90)))) 90 (ex (-(2 * π / √3 * Real.sin β))) 21000 := by
    rw [hβ]
    rcases trig_quad φ q hq with ⟨rfl, -, e⟩ | ⟨rfl, -, e⟩ | ⟨rfl, -, e⟩ | ⟨rfl, -, e⟩
    · exact sel_ap (b := false) kB_near hκ0 kappa_le hs s0 s1 (by rw [e]; rfl)
    · exact sel_ap (b := false) kB_near hκ0 kappa_le hc c0 c1 (by rw [e]; rfl)
    · exact sel_ap (b := true) kB_near hκ0 kappa_le hs s0 s1 (by rw [e]; rfl)
    · exact sel_ap (b := true) kB_near hκ0 kappa_le hc c0 c1 (by rw [e]; rfl)
  have hper : ex (3 * β) = ex (φ3 + q3 * (π / 2)) := by
    rw [hβ3, ← ex_mul]
    have : ex ((m : ℝ) * (2 * π)) = 1 := by
      rw [ex, show (((m : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * π * Complex.I) by push_cast; ring]
      exact Complex.exp_nat_mul_two_pi_mul_I m
    rw [this, mul_one]
  have hsin : Real.sin (3 * β) = Real.sin (φ3 + q3 * (π / 2)) := by rw [hβ3, Real.sin_add_nat_mul_two_pi]
  obtain ⟨hv, hw⟩ := vw_ap hc3 hs3 hper
  have hwM := mm_le (Nat.add c3 (Nat.mul s3 rY)) (Nat.pow rY q3)
  have hm : Near (sel (Nat.beq (Nat.mod q3 2) 1) s3 c3) |Real.sin (3 * β)| := by
    rw [hsin]
    rcases trig_quad φ3 q3 hq3 with ⟨rfl, -, e⟩ | ⟨rfl, -, e⟩ | ⟨rfl, -, e⟩ | ⟨rfl, -, e⟩
    · rw [e, abs_of_nonneg s30]; exact hs3
    · rw [e, abs_of_nonneg c30]; exact hc3
    · rw [e, abs_neg, abs_of_nonneg s30]; exact hs3
    · rw [e, abs_neg, abs_of_nonneg c30]; exact hc3
  have v2 := hv.mex hv (by norm_num) (by norm_num) (show 3 * β + 3 * β = 3 * β * 2 by ring)
  have v4 := v2.mex v2 (by norm_num) (by norm_num) (show 3 * β * 2 + 3 * β * 2 = 3 * β * 4 by ring)
  have w2 := hw.mex hw (by norm_num) (by norm_num) (show -(3 * β) + -(3 * β) = 3 * β * (-2) by ring)
  have w4 := w2.mex w2 (by norm_num) (by norm_num) (show 3 * β * (-2) + 3 * β * (-2) = 3 * β * (-4) by ring)
  exact {
    A := powA_ap hA
    B := listB_ap hB.1 hB.2
    u0 := ((w4.mex w2 (by norm_num) (by norm_num) rfl).mex hw (by norm_num) (by norm_num) (by ring)).mono (by norm_num)
    u1 := ((w4.mex hw (by norm_num) (by norm_num) (by ring)).shl 180).mono (by norm_num)
    u2 := ((w2.mex hw (by norm_num) (by norm_num) (by ring)).shl 360).mono (by norm_num)
    u3 := ((hw.shl 540).congr (by congr 1; ring)).mono (by norm_num)
    u4 := ((hv.shl 540).congr (by congr 1; ring)).mono (by norm_num)
    u5 := ((v2.mex hv (by norm_num) (by norm_num) (by ring)).shl 360).mono (by norm_num)
    u6 := ((v4.mex hv (by norm_num) (by norm_num) (by ring)).shl 180).mono (by norm_num)
    u7 := ((v4.mex v2 (by norm_num) (by norm_num) rfl).mex hv (by norm_num) (by norm_num) (by ring)).mono (by norm_num)
    W := W_ap hv hw hwM
    T := T_ap hm
    ok := fun h => ok_ap hm h }
set_option maxRecDepth 100000 in
theorem near_of {m : ℕ} {x : ℝ} (h : |(m : ℝ) * uu - x| ≤ 512 * uu) : Near (Nat.shiftRight m 70) x := by
  have e : (Nat.shiftRight m 70 : ℕ) = m / 2 ^ 70 := Nat.shiftRight_eq_div_pow _ _
  unfold Near
  rw [e]
  have k1 := Nat.div_mul_le_self m (2 ^ 70)
  have k2 := Nat.lt_div_mul_add (a := m) (b := 2 ^ 70) (by positivity)
  have c1 : ((m / 2 ^ 70 : ℕ) : ℝ) * 2 ^ 70 ≤ (m : ℝ) := by exact_mod_cast k1
  have c2 : (m : ℝ) < ((m / 2 ^ 70 : ℕ) : ℝ) * 2 ^ 70 + 2 ^ 70 := by exact_mod_cast k2
  generalize ((m / 2 ^ 70 : ℕ) : ℝ) = N at *
  have h1 := abs_le.1 h
  unfold uu at h1
  unfold u100
  have e2 : (m : ℝ) * (1 / 2 ^ 160) = m / 2 ^ 70 / 2 ^ 90 := by rw [div_div, ← pow_add]; ring
  rw [e2] at h1
  have d1 : N ≤ m / 2 ^ 70 := by rw [le_div_iff₀ (by positivity)]; exact c1
  have d2 : (m : ℝ) / 2 ^ 70 ≤ N + 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have d3 : N / 2 ^ 90 ≤ m / 2 ^ 70 / 2 ^ 90 := by gcongr
  have d4 : (m : ℝ) / 2 ^ 70 / 2 ^ 90 ≤ (N + 1) / 2 ^ 90 := by gcongr
  rw [add_div] at d4
  have g1 : (1 : ℝ) / 2 ^ 90 + 512 * (1 / 2 ^ 160) ≤ 1025 * (1 / 2 ^ 100) := by norm_num
  have g0 : (0 : ℝ) < 1 / 2 ^ 90 := by positivity
  generalize (512 : ℝ) * (1 / 2 ^ 160) = E1 at *
  generalize (1025 : ℝ) * (1 / 2 ^ 100) = E2 at *
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]
set_option maxRecDepth 100000 in
theorem nodeX_ok {L x : ℕ} (hL : L ≤ 62) (hx : x < 12 * 2 ^ L) : NodeOK (nodeX L x) (2 * π * x / (12 * 2 ^ L : ℕ)) := by
  have hQ : 0 < 3 * 2 ^ L := by positivity
  have hp := Real.pi_pos
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  have red : ∀ z : ℕ, z < 12 * 2 ^ L → Near (Nat.shiftRight (csGo (tabAt L) (z % (3 * 2 ^ L))).c 70) (Real.cos (π / 6 * ((z % (3 * 2 ^ L) : ℕ) / 2 ^ L))) ∧
      Near (Nat.shiftRight (csGo (tabAt L) (z % (3 * 2 ^ L))).s 70) (Real.sin (π / 6 * ((z % (3 * 2 ^ L) : ℕ) / 2 ^ L))) ∧ z / (3 * 2 ^ L) < 4 ∧
      0 ≤ π / 6 * ((z % (3 * 2 ^ L) : ℕ) / 2 ^ L : ℝ) ∧ π / 6 * ((z % (3 * 2 ^ L) : ℕ) / 2 ^ L : ℝ) ≤ π / 2 ∧
      π / 6 * ((z : ℝ) / 2 ^ L) = π / 6 * ((z % (3 * 2 ^ L) : ℕ) / 2 ^ L) + ((z / (3 * 2 ^ L) : ℕ) : ℝ) * (π / 2) := by
    intro z hz
    have hlt := (Nat.mod_lt z hQ).le
    have h3 := parts_of_norm (csAt_err hL hlt)
    refine ⟨near_of h3.1, near_of h3.2, ?_, by positivity, ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hQ]; omega
    · have h4 : ((z % (3 * 2 ^ L) : ℕ) : ℝ) / 2 ^ L ≤ 3 := by
        rw [div_le_iff₀ h2]
        exact_mod_cast hlt
      nlinarith
    · have h5 : (z : ℝ) = ((z % (3 * 2 ^ L) : ℕ) : ℝ) + 3 * 2 ^ L * ((z / (3 * 2 ^ L) : ℕ) : ℝ) := by exact_mod_cast (Nat.mod_add_div z (3 * 2 ^ L)).symm
      generalize ((z % (3 * 2 ^ L) : ℕ) : ℝ) = a at *
      generalize ((z / (3 * 2 ^ L) : ℕ) : ℝ) = b at *
      rw [h5]
      field_simp
      ring
  have hN : 0 < 12 * 2 ^ L := by positivity
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := red x hx
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := red (3 * x % (12 * 2 ^ L)) (Nat.mod_lt _ hN)
  have eβ : 2 * π * (x : ℝ) / ((12 * 2 ^ L : ℕ) : ℝ) = π / 6 * ((x : ℝ) / 2 ^ L) := by
    push_cast
    field_simp
    ring
  rw [eβ]
  refine nodeQ_ok a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 (3 * x / (12 * 2 ^ L)) ?_
  show 3 * (π / 6 * ((x : ℝ) / 2 ^ L)) = π / 6 * (((3 * x % (12 * 2 ^ L) % (3 * 2 ^ L) : ℕ) : ℝ) / 2 ^ L) +
    ((3 * x % (12 * 2 ^ L) / (3 * 2 ^ L) : ℕ) : ℝ) * (π / 2) + ((3 * x / (12 * 2 ^ L) : ℕ) : ℝ) * (2 * π)
  rw [← b6]
  have h5 : 3 * (x : ℝ) = ((3 * x % (12 * 2 ^ L) : ℕ) : ℝ) + 12 * 2 ^ L * ((3 * x / (12 * 2 ^ L) : ℕ) : ℝ) := by exact_mod_cast (Nat.mod_add_div (3 * x) (12 * 2 ^ L)).symm
  generalize ((3 * x % (12 * 2 ^ L) : ℕ) : ℝ) = a at *
  generalize ((3 * x / (12 * 2 ^ L) : ℕ) : ℝ) = b at *
  have h6 : (x : ℝ) = (a + 12 * 2 ^ L * b) / 3 := by linarith
  rw [h6]
  field_simp
  ring
end
end E99Hoop.PairCert.CT
end

section -- E99Hoop.Cert.Reals
open Real
namespace E99Hoop.PairCert
noncomputable section
set_option maxRecDepth 100000 in
theorem div_succ_le (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h : a < (a / b + 1) * b := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb
  exact_mod_cast h.le
set_option maxRecDepth 100000 in
def d4P (C : StepConst) (p : ℝ) : ℝ :=
  C.c40 + p * (4 * C.c31 + 6 * C.c21 + 4 * C.c11 + C.c01) + p ^ 2 * (6 * C.c22 + 12 * C.c12 + 7 * C.c02) + p ^ 3 * (4 * C.c13 + 6 * C.c03) + p ^ 4 * C.c04
set_option maxRecDepth 100000 in
theorem d4_eq (C : StepConst) (r : ℝ) : C.d4 r = d4P C (2 * r) := by unfold StepConst.d4 d4P; ring
set_option maxRecDepth 100000 in
theorem d4P_mono {C : StepConst} {cn : KConst} (h : cn.Is C) {p q : ℝ} (h0 : 0 ≤ p) (hpq : p ≤ q) : d4P C p ≤ d4P C q := by
  have a31 : 0 ≤ C.c31 := by rw [h.h31]; positivity
  have a22 : 0 ≤ C.c22 := by rw [h.h22]; positivity
  have a21 : 0 ≤ C.c21 := by rw [h.h21]; positivity
  have a13 : 0 ≤ C.c13 := by rw [h.h13]; positivity
  have a12 : 0 ≤ C.c12 := by rw [h.h12]; positivity
  have a11 : 0 ≤ C.c11 := by rw [h.h11]; positivity
  have a04 : 0 ≤ C.c04 := by rw [h.h04]; positivity
  have a03 : 0 ≤ C.c03 := by rw [h.h03]; positivity
  have a02 : 0 ≤ C.c02 := by rw [h.h02]; positivity
  have a01 : 0 ≤ C.c01 := by rw [h.h01]; positivity
  unfold d4P
  gcongr
set_option maxRecDepth 100000 in
theorem d4N_cast {C : StepConst} {cn : KConst} (h : cn.Is C) (r : ℕ) : ((d4N cn r : ℕ) : ℝ) = 1000 * 2 ^ 80 * d4P C ((r : ℝ) / 2 ^ 20) := by
  have e : d4N cn r = cn.k40 * 2 ^ 80 + ((4 * cn.k31 + 6 * cn.k21 + (4 * cn.k11 + cn.k01)) * (r * 2 ^ 60) +
      ((6 * cn.k22 + 12 * cn.k12 + 7 * cn.k02) * (r ^ 2 * 2 ^ 40) + ((4 * cn.k13 + 6 * cn.k03) * (r ^ 3 * 2 ^ 20) + cn.k04 * r ^ 4))) := rfl
  rw [e]
  unfold d4P
  rw [h.h40, h.h31, h.h22, h.h21, h.h13, h.h12, h.h11, h.h04, h.h03, h.h02, h.h01]
  push_cast
  ring
set_option maxRecDepth 100000 in
theorem rho_real {s t p : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (h1 : 1 / s ^ 2 ≤ t) (h2 : t ≤ p ^ 2) (h3 : 3 * (t - 1) ≤ (p ^ 2 - t) ^ 2) (hp : 0 ≤ p) :
    2 * √((1 / (2 * s)) ^ 2 + √3 / 2 * √((1 / (2 * s)) ^ 2 - 1 / 4)) ≤ p := by
  set τ : ℝ := 1 / s ^ 2 with hτ
  have hτ1 : 1 ≤ τ := by
    rw [hτ, le_div_iff₀ (by positivity)]
    nlinarith
  have e1 : (1 / (2 * s)) ^ 2 = τ / 4 := by rw [hτ]; field_simp; norm_num
  have e2 : √(τ / 4 - 1 / 4) = √(τ - 1) / 2 := by
    rw [show τ / 4 - 1 / 4 = (τ - 1) / 2 ^ 2 by ring, Real.sqrt_div (by linarith), Real.sqrt_sq (by norm_num)]
  have e3 : √3 * √(τ - 1) ≤ p ^ 2 - t := by
    rw [← Real.sqrt_mul (by norm_num)]
    calc √(3 * (τ - 1)) ≤ √((p ^ 2 - t) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = p ^ 2 - t := Real.sqrt_sq (by linarith)
  rw [e1, e2]
  have h5 : √(τ / 4 + √3 / 2 * (√(τ - 1) / 2)) ≤ p / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith
set_option maxRecDepth 100000 in
theorem rhoOK_sound {sa rho : ℕ} {α : ℝ} (hα : 1 / 2 ≤ Real.sin α) (ha : |(sa : ℝ) * uu - Real.sin α| ≤ 512 * uu) (h : rhoOK sa rho = true) :
    2 * √(circR α ^ 2 + √3 / 2 * √(circR α ^ 2 - 1 / 4)) ≤ (rho : ℝ) / 2 ^ 20 := by
  have hu := uu_pos
  have a2 := lower ha (by linarith)
  clear ha
  unfold rhoOK at h
  rw [andB_iff, andB_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h1' : 1025 ≤ sa := ble_iff.1 h1
  have hx1 : 1 ≤ sa - 1024 := by omega
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = sa - 1024 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2 ^ 480 / (sa - 1024) ^ 2 + 1 := ⟨2 ^ 480 / (sa - 1024) ^ 2 + 1, Eq.refl _⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = rho ^ 2 * 2 ^ 120 := ⟨_, rfl⟩
  have h2' : T ≤ Q := by rw [hT, hQ]; exact ble_iff.1 h2
  have h3' : 3 * (T - 2 ^ 160) * 2 ^ 160 ≤ (Q - T) ^ 2 := by rw [hT, hQ]; exact ble_iff.1 h3
  clear h1 h2 h3 h1'
  rw [← hx] at hT hx1 a2
  clear hx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hq : (Q : ℝ) * uu = ((rho : ℝ) / 2 ^ 20) ^ 2 := by
    rw [hQ]
    unfold uu
    push_cast
    ring
  have ht : 1 / ((x : ℝ) * uu) ^ 2 ≤ (T : ℝ) * uu := by
    have h4 := div_succ_le (2 ^ 480) (x ^ 2) (by positivity)
    rw [← hT] at h4
    have e : 1 / ((x : ℝ) * uu) ^ 2 = ((2 ^ 480 : ℕ) : ℝ) / ((x ^ 2 : ℕ) : ℝ) * uu := by
      have h5 := uu_mul
      rw [show (480 : ℕ) = 160 * 3 by norm_num, pow_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
      have h6 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h6]
      generalize (2 : ℝ) ^ 160 = q at h5 ⊢
      have h7 : q = 1 / uu := by field_simp; linarith
      rw [h7]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h4 hu.le
  clear hT hQ
  have g1 : (T : ℝ) * uu ≤ Q * uu := mul_le_mul_of_nonneg_right (by exact_mod_cast h2') hu.le
  have g2 : 3 * ((T : ℝ) * uu - 1) ≤ (Q * uu - T * uu) ^ 2 := by
    have h4 : 3 * ((T - 2 ^ 160 : ℕ) : ℝ) * 2 ^ 160 ≤ ((Q - T : ℕ) : ℝ) ^ 2 := by exact_mod_cast h3'
    clear h3'
    rw [Nat.cast_sub h2'] at h4
    have h5 : (T : ℝ) - 2 ^ 160 ≤ ((T - 2 ^ 160 : ℕ) : ℝ) := by
      rw [sub_cast, Nat.cast_pow]
      exact le_max_left _ _
    have h6 := uu_mul
    generalize ((T - 2 ^ 160 : ℕ) : ℝ) = z at h4 h5
    generalize (2 : ℝ) ^ 160 = q at h4 h5 h6
    have hq0 : 0 < q := by
      by_contra hn
      nlinarith
    have h7 : 3 * ((T : ℝ) - q) * q ≤ (Q - T) ^ 2 := le_trans (by nlinarith) h4
    calc 3 * ((T : ℝ) * uu - 1) = 3 * (T * uu * (uu * q) - (uu * q) * (uu * q)) := by rw [h6]; ring
      _ = 3 * ((T : ℝ) - q) * q * (uu * uu) := by ring
      _ ≤ (Q - T) ^ 2 * (uu * uu) := mul_le_mul_of_nonneg_right h7 (mul_pos hu hu).le
      _ = _ := by ring
  clear h3' h2'
  rw [hq] at g1 g2
  have hxu : 0 < (x : ℝ) * uu := mul_pos hx0 hu
  have hs0 : 0 < Real.sin α := by linarith
  have g3 : 1 / Real.sin α ^ 2 ≤ (T : ℝ) * uu :=
    (one_div_le_one_div_of_le (pow_pos hxu 2) (pow_le_pow_left₀ hxu.le a2 2)).trans ht
  exact rho_real hs0 (Real.sin_le_one α) g3 g1 g2 (div_nonneg (Nat.cast_nonneg _) (by norm_num))
set_option maxRecDepth 100000 in
theorem pi4 : (2 * π) ^ 4 ≤ 155854546 / 100000 := by
  have h : 2 * π ≤ 2 * 3.14159265358979323847 := by linarith [Real.pi_lt_d20]
  exact (pow_le_pow_left₀ (by positivity) h 4).trans (by norm_num)
set_option maxRecDepth 100000 in
theorem turnN_sound {C : StepConst} {cn : KConst} (hc : cn.Is C) {n rho : ℕ} {R : ℝ} (hn : 0 < n)
    (hr : 2 * √(R ^ 2 + √3 / 2 * √(R ^ 2 - 1 / 4)) ≤ (rho : ℝ) / 2 ^ 20) : turnErr C R n ≤ (turnN cn n rho : ℝ) * uu := by
  have hu := uu_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have k1 : C.d4 (1 / 2) = d4P C (((1048576 : ℕ) : ℝ) / 2 ^ 20) := by rw [d4_eq]; congr 1; norm_num
  have k2 : C.d4 (√(R ^ 2 + √3 / 2 * √(R ^ 2 - 1 / 4))) ≤ d4P C ((rho : ℝ) / 2 ^ 20) := by
    rw [d4_eq]
    exact d4P_mono hc (by positivity) hr
  have k3 : 0 ≤ d4P C (((1048576 : ℕ) : ℝ) / 2 ^ 20) := by
    have h := d4N_cast hc 1048576
    have h1 : (0 : ℝ) ≤ ((d4N cn 1048576 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [h] at h1
    exact nonneg_of_mul_nonneg_right h1 (by norm_num)
  have k4 : 0 ≤ d4P C ((rho : ℝ) / 2 ^ 20) := by
    have h := d4N_cast hc rho
    have h1 : (0 : ℝ) ≤ ((d4N cn rho : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [h] at h1
    exact nonneg_of_mul_nonneg_right h1 (by norm_num)
  have e : turnN cn n rho = 1402690914 * 2 ^ 80 * (d4N cn 1048576 + d4N cn rho) / (12800000000 * n ^ 4) + 1 := rfl
  have h1 := div_succ_le (1402690914 * 2 ^ 80 * (d4N cn 1048576 + d4N cn rho)) (12800000000 * n ^ 4) (by positivity)
  rw [← e] at h1
  clear e
  rw [Nat.cast_mul, Nat.cast_add, d4N_cast hc, d4N_cast hc] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hu.le)
  clear h1
  unfold turnErr StepConst.d4tot
  rw [k1]
  generalize d4P C (((1048576 : ℕ) : ℝ) / 2 ^ 20) = a at *
  generalize d4P C ((rho : ℝ) / 2 ^ 20) = b at *
  generalize C.d4 (√(R ^ 2 + √3 / 2 * √(R ^ 2 - 1 / 4))) = b' at *
  have e2 : ((1402690914 * 2 ^ 80 : ℕ) : ℝ) * (1000 * 2 ^ 80 * a + 1000 * 2 ^ 80 * b) / ((12800000000 * n ^ 4 : ℕ) : ℝ) * uu =
      3 / 128 * (155854546 / 100000 / (n : ℝ) ^ 4) * (3 * (a + b)) := by
    unfold uu
    push_cast
    field_simp
    ring
  rw [e2, div_pow]
  have h2 : (2 * π) ^ 4 / (n : ℝ) ^ 4 ≤ 155854546 / 100000 / (n : ℝ) ^ 4 := div_le_div_of_nonneg_right pi4 (by positivity)
  have h3 : 0 ≤ (2 * π) ^ 4 / (n : ℝ) ^ 4 := by positivity
  calc 3 / 128 * ((2 * π) ^ 4 / (n : ℝ) ^ 4) * (3 * (a + b')) ≤ 3 / 128 * ((2 * π) ^ 4 / (n : ℝ) ^ 4) * (3 * (a + b)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
set_option maxRecDepth 100000 in
theorem sqrt3_quarter : √3 / 4 ≤ 632848772800556705361020698487109424874094202164 * uu := by
  have h : √3 ≤ 4 * (632848772800556705361020698487109424874094202164 / 2 ^ 160) := by
    rw [Real.sqrt_le_left (by positivity)]
    norm_num
  unfold uu
  linarith
set_option maxRecDepth 100000 in
theorem units60 (m : ℕ) : ((m * 2 ^ 100 : ℕ) : ℝ) * uu = (m : ℝ) / 2 ^ 60 := by
  unfold uu
  push_cast
  ring
set_option maxRecDepth 100000 in
theorem prod_low {x₁ x₂ x₃ y : ℕ} {s₁ s₂ s₃ a : ℝ} (h1 : (x₁ : ℝ) * uu ≤ s₁) (h2 : (x₂ : ℝ) * uu ≤ s₂) (h3 : (x₃ : ℝ) * uu ≤ s₃) (ha : 0 < a) (hy : a ≤ (y : ℝ) * uu) :
    ((x₁ * x₂ * x₃ / (2 * y ^ 2) : ℕ) : ℝ) * uu ≤ s₁ * s₂ * s₃ / (2 * a ^ 2) := by
  have hu := uu_pos
  have p1 : 0 ≤ (x₁ : ℝ) * uu := by positivity
  have p2 : 0 ≤ (x₂ : ℝ) * uu := by positivity
  have p3 : 0 ≤ (x₃ : ℝ) * uu := by positivity
  have hy0 : 0 < (y : ℝ) := by
    by_contra hn
    nlinarith
  have k1 : ((x₁ * x₂ * x₃ / (2 * y ^ 2) : ℕ) : ℝ) ≤ (x₁ : ℝ) * x₂ * x₃ / (2 * y ^ 2) := by
    have := @Nat.cast_div_le ℝ _ _ _ (x₁ * x₂ * x₃) (2 * y ^ 2)
    push_cast at this
    exact this
  calc _ ≤ (x₁ : ℝ) * x₂ * x₃ / (2 * y ^ 2) * uu := mul_le_mul_of_nonneg_right k1 hu.le
    _ = (x₁ * uu) * (x₂ * uu) * (x₃ * uu) / (2 * (y * uu) ^ 2) := by field_simp
    _ ≤ s₁ * s₂ * s₃ / (2 * a ^ 2) := by
        apply div_le_div₀
        · exact mul_nonneg (mul_nonneg (p1.trans h1) (p2.trans h2)) (p3.trans h3)
        · exact mul_le_mul (mul_le_mul h1 h2 p2 (p1.trans h1)) h3 p3 (mul_nonneg (p1.trans h1) (p2.trans h2))
        · positivity
        · have := pow_le_pow_left₀ ha.le hy 2
          linarith
set_option maxRecDepth 100000 in
theorem margin_real {t S e m L : ℕ} {E p : ℝ} (hS : 0 < S) (h : t * 2 ^ 160 / S + 1 + e + m * 2 ^ 100 ≤ 16 * 2 ^ 160 + L) (hE : E ≤ (e : ℝ) * uu) (hL : (L : ℝ) * uu ≤ p) :
    (t : ℝ) / S + E + (m : ℝ) / 2 ^ 60 ≤ 16 + p := by
  have hu := uu_pos
  have h1 := div_succ_le (t * 2 ^ 160) S hS
  have h2 : ((t * 2 ^ 160 / S + 1 : ℕ) : ℝ) + e + ((m * 2 ^ 100 : ℕ) : ℝ) ≤ 16 * 2 ^ 160 + L := by exact_mod_cast h
  clear h
  have h3 := mul_le_mul_of_nonneg_right h1 hu.le
  have h4 := mul_le_mul_of_nonneg_right h2 hu.le
  have h5 : ((t * 2 ^ 160 : ℕ) : ℝ) / S * uu = t / S := by
    rw [Nat.cast_mul, Nat.cast_pow]
    calc (t : ℝ) * ((2 : ℕ) : ℝ) ^ 160 / S * uu = t / S * (uu * 2 ^ 160) := by push_cast; ring
      _ = _ := by rw [uu_mul, mul_one]
  have h6 := units60 m
  have h7 : (16 * 2 ^ 160 + (L : ℝ)) * uu = 16 * (uu * 2 ^ 160) + L * uu := by ring
  rw [h7, uu_mul, add_mul, add_mul, h6] at h4
  rw [h5] at h3
  linarith
set_option maxRecDepth 100000 in
theorem ang_unit : π / 6 = ang 1048576 := by unfold ang; norm_num
set_option maxRecDepth 100000 in
theorem ang_add (a b : ℕ) : ang (a + b) = ang a + ang b := by unfold ang; push_cast; ring
set_option maxRecDepth 100000 in
theorem fine_eq (P : Par) (x : ℕ) : fine P x = π / 6 * ((x : ℝ) / 2 ^ (20 + P.ff)) := rfl
set_option maxRecDepth 100000 in
theorem shapeR_sound {P : Par} {C : StepConst} {cn : KConst} {rest rho a sa m : ℕ} {offs : List Off} {s : Shape} (hP : P.Good) (hC : cn.Is C) (hff : P.ff ≤ 42) (haN : a ≤ 1048576)
    (hoff : 0 < offs.length) (hα : 1 / 2 ≤ Real.sin (π / 6 + ang a)) (hsa : |(sa : ℝ) * uu - Real.sin (π / 6 + ang a)| ≤ 512 * uu) (hrho : rhoOK sa rho = true)
    (h : shapeR (tabAt (20 + P.ff)) (20 + P.ff) (2 ^ P.sx * P.tt ^ 2) (2 ^ (P.sx + 5) * P.tt ^ 2) a sa
      (turnN cn (P.c * P.nc) rho + rest * 2 ^ 100 + 632848772800556705361020698487109424874094202164) offs.length s m = true) : RealGood P C rest a offs s m := by
  have hpi := Real.pi_pos
  unfold shapeR at h
  rw [andB_iff, andB_iff, andB_iff, andB_iff, andB_iff, andB_iff, andB_iff] at h
  obtain ⟨⟨h1, ⟨h2, h3⟩, h4⟩, ⟨h5, h6, h7⟩, h8⟩ := h
  have h1' : 3 * a + s.b1 + s.b2 ≤ 3145728 := ble_iff.1 h1
  have h2' : s.e2 + 1 ≤ offs.length := ble_iff.1 h2
  have h3' : s.e3 + 1 ≤ offs.length := ble_iff.1 h3
  have h4' : s.t ≤ 2 ^ (P.sx + 5) * P.tt ^ 2 := ble_iff.1 h4
  clear h1 h2 h3 h4
  have e1 : π / 6 + ang a + ang s.b1 = ang (1048576 + a + s.b1) := by rw [ang_add, ang_add, ← ang_unit]
  have e2 : π / 6 + ang a + ang s.b2 = ang (1048576 + a + s.b2) := by rw [ang_add, ang_add, ← ang_unit]
  have e3 : π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2) = ang (4194304 - (2 * a + s.b1 + s.b2)) := by
    unfold ang
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hang0 : ∀ x : ℕ, 0 ≤ ang x := fun x => by unfold ang; positivity
  have hangle : AngleShape (π / 6 + ang a) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2) (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) := by
    refine ⟨by linarith [hang0 a], by linarith [hang0 s.b1], by linarith [hang0 s.b2], ?_, by ring⟩
    have e : π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2) - (π / 6 + ang a) = π / 6 * ((3145728 - (3 * a + s.b1 + s.b2 : ℝ)) / 2 ^ 20) := by
      unfold ang
      ring
    have : (3 * a + s.b1 + s.b2 : ℝ) ≤ 3145728 := by exact_mod_cast h1'
    have h9 : 0 ≤ π / 6 * ((3145728 - (3 * a + s.b1 + s.b2 : ℝ)) / 2 ^ 20) := mul_nonneg (by linarith) (div_nonneg (by linarith) (by norm_num))
    linarith
  obtain ⟨-, -, -, -, -, b1, b2, b3⟩ := hangle.basic
  have c1 : |(sinU (1048576 + a + s.b1) : ℝ) * uu - Real.sin (π / 6 + ang a + ang s.b1)| ≤ 512 * uu := by rw [e1]; exact sinU_err (by omega)
  have c2 : |(sinU (1048576 + a + s.b2) : ℝ) * uu - Real.sin (π / 6 + ang a + ang s.b2)| ≤ 512 * uu := by rw [e2]; exact sinU_err (by omega)
  have c3 : |(sinU (4194304 - (2 * a + s.b1 + s.b2)) : ℝ) * uu - Real.sin (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2))| ≤ 512 * uu := by
    rw [e3]; exact sinU_err (by omega)
  clear e1 e2 e3
  have hJ : 20 + P.ff ≤ 62 := by omega
  obtain ⟨d1, a1⟩ := arcOK_sound hJ hα hsa (by linarith) c1 h5
  obtain ⟨d2, a2⟩ := arcOK_sound hJ hα hsa (by linarith) c2 h6
  obtain ⟨d3, a3⟩ := arcOK_sound hJ hα hsa (by linarith) c3 h7
  clear h5 h6 h7
  have hn : 0 < P.c * P.nc := Nat.mul_pos (by have := hP.c_lo; omega) hP.nc_pos
  have htt : 0 < P.tt := by have := hP.tt_lo; omega
  have hSpos : 0 < 2 ^ P.sx * P.tt ^ 2 := by positivity
  have l1 := lower c1 (by linarith)
  have l2 := lower c2 (by linarith)
  have l3 := lower c3 (by linarith)
  have la := upper hsa
  have pl := prod_low l1 l2 l3 (by linarith) la
  have tr := turnN_sound hC hn (rhoOK_sound hα hsa hrho)
  have hE : turnErr C (circR (π / 6 + ang a)) (P.c * P.nc) + (rest : ℝ) / 2 ^ 60 + √3 / 4 ≤
      ((turnN cn (P.c * P.nc) rho + rest * 2 ^ 100 + 632848772800556705361020698487109424874094202164 : ℕ) : ℝ) * uu := by
    rw [Nat.cast_add, Nat.cast_add, add_mul, add_mul, units60]
    exact add_le_add (add_le_add tr le_rfl) (by exact_mod_cast sqrt3_quarter)
  have mr := margin_real hSpos (ble_iff.1 h8) hE pl
  clear h8 hE pl tr l1 l2 l3 la
  refine ⟨⟨h1', by omega, by omega, by omega, by omega, by omega, hoff⟩, ?_, hangle, a1, a2, a3, ?_⟩
  · refine h4'.trans (le_of_eq ?_)
    unfold Par.k0
    ring
  · have hS' : (0 : ℝ) < 2 ^ P.sx * (P.tt : ℝ) ^ 2 := by exact_mod_cast hSpos
    have f1 : ((s.t : ℝ) - P.k0) / (2 ^ P.sx * (P.tt : ℝ) ^ 2) = (s.t : ℝ) / ((2 ^ P.sx * P.tt ^ 2 : ℕ) : ℝ) - 16 := by
      unfold Par.k0
      push_cast
      rw [sub_div]
      congr 1
      rw [div_eq_iff hS'.ne']
      ring
    have f2 : excess (π / 6 + ang a) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2) =
        Real.sin (π / 6 + ang a + ang s.b1) * Real.sin (π / 6 + ang a + ang s.b2) * Real.sin (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) /
          (2 * Real.sin (π / 6 + ang a) ^ 2) - √3 / 4 := by
      unfold excess circR
      have : Real.sin (π / 6 + ang a) ≠ 0 := by linarith
      field_simp
    rw [f1, f2, show P.n = P.c * P.nc from rfl]
    linarith
set_option maxRecDepth 100000 in
theorem shapesR_sound {f : Shape → ℕ → Bool} {Q : Shape → ℕ → Prop} (hQ : ∀ s m, f s m = true → Q s m) :
    ∀ (l : List Shape) (ms : List ℕ), shapesR f l ms = true → List.Forall₂ Q l ms
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => absurd (show false = true from h) Bool.false_ne_true
  | _ :: _, [], h => absurd (show false = true from h) Bool.false_ne_true
  | s :: l, m :: ms, h => by
    have h' : andB (f s m) (shapesR f l ms) = true := h
    rw [andB_iff] at h'
    exact List.Forall₂.cons (hQ s m h'.1) (shapesR_sound hQ l ms h'.2)
set_option maxRecDepth 100000 in
theorem realsSound : RealsSound := by
  intro P C cn rest rho g ms hP hC h
  have hpi := Real.pi_pos
  unfold realOK at h
  rw [andB_iff, andB_iff, andB_iff, andB_iff, andB_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := h
  have h1' : P.ff ≤ 42 := ble_iff.1 h1
  have h2' : g.a ≤ 1048576 := ble_iff.1 h2
  have h3' : 1 ≤ lenL g.offs := ble_iff.1 h3
  rw [lenL_eq] at h3' h6
  clear h1 h2 h3
  have e1 : π / 6 + ang g.a = ang (1048576 + g.a) := by rw [ang_add, ← ang_unit]
  have hsa : |((csU (1048576 + g.a)).s : ℝ) * uu - Real.sin (π / 6 + ang g.a)| ≤ 512 * uu := by
    rw [e1]
    exact (parts_of_norm (csU_err (by omega))).2
  have hα : 1 / 2 ≤ Real.sin (π / 6 + ang g.a) := by
    have h7 : 0 ≤ ang g.a := by unfold ang; positivity
    have h8 : ang g.a ≤ π / 6 := by
      have : (g.a : ℝ) / 2 ^ 20 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h9 : (g.a : ℝ) ≤ 1048576 := by exact_mod_cast h2'
        norm_num
        linarith
      unfold ang
      nlinarith
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  refine ⟨h3', fun o ho => ?_, ?_⟩
  · exact offOK_sound hα hsa (allL_mem _ _ h5 o ho)
  · exact shapesR_sound (fun s m hs => shapeR_sound hP hC h1' h2' h3' hα hsa h4 hs) _ _ h6
end
end E99Hoop.PairCert
end

section -- E99Hoop.Cert.TreeLoss
open Real
namespace E99Hoop.PairCert
noncomputable section
set_option maxRecDepth 100000 in
def dd : ℝ := 2 ^ 100
set_option maxRecDepth 100000 in
theorem dd_pos : 0 < dd := by unfold dd; positivity
set_option maxRecDepth 100000 in
theorem DD_cast : ((DD : ℕ) : ℝ) = dd := by
  have h : DD = 2 ^ 100 := rfl
  rw [h, Nat.cast_pow]
  rfl
set_option maxRecDepth 100000 in
def Up (x : ℕ) (r : ℝ) : Prop := 0 ≤ r ∧ r * dd ≤ x
set_option maxRecDepth 100000 in
def Lw (x : ℕ) (r : ℝ) : Prop := (x : ℝ) ≤ r * dd
set_option maxRecDepth 100000 in
theorem Up.le {x : ℕ} {a b : ℝ} (h : Up x a) (h0 : 0 ≤ b) (hb : b ≤ a) : Up x b := ⟨h0, (mul_le_mul_of_nonneg_right hb dd_pos.le).trans h.2⟩
set_option maxRecDepth 100000 in
theorem Lw.pos {x : ℕ} {a : ℝ} (h : Lw x a) (hx : 1 ≤ x) : 0 < a := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  by_contra hn
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) dd_pos.le
  unfold Lw at h
  linarith
set_option maxRecDepth 100000 in
theorem up_one : Up DD 1 := ⟨zero_le_one, by rw [DD_cast, one_mul]⟩
set_option maxRecDepth 100000 in
theorem Up.add {x y : ℕ} {a b : ℝ} (hx : Up x a) (hy : Up y b) : Up (Nat.add x y) (a + b) := by
  refine ⟨add_nonneg hx.1 hy.1, ?_⟩
  have h : ((Nat.add x y : ℕ) : ℝ) = x + y := Nat.cast_add x y
  rw [h, add_mul]
  exact add_le_add hx.2 hy.2
set_option maxRecDepth 100000 in
theorem Up.nat {x : ℕ} {a : ℝ} (k : ℕ) (hx : Up x a) : Up (Nat.mul k x) (k * a) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg k) hx.1, ?_⟩
  have h : ((Nat.mul k x : ℕ) : ℝ) = k * x := Nat.cast_mul k x
  rw [h, mul_assoc]
  exact mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg k)
set_option maxRecDepth 100000 in
theorem shift_lt (X k : ℕ) : (X : ℝ) / 2 ^ k ≤ ((Nat.succ (Nat.shiftRight X k) : ℕ) : ℝ) := by
  have e : Nat.succ (Nat.shiftRight X k) = X / 2 ^ k + 1 := by
    have : Nat.shiftRight X k = X / 2 ^ k := Nat.shiftRight_eq_div_pow X k
    rw [this]
  rw [e]
  have h := div_succ_le' X (2 ^ k) (by positivity)
  rwa [Nat.cast_pow] at h
where
  div_succ_le' (a b : ℕ) (hb : 0 < b) : (a : ℝ) / ((b : ℕ) : ℝ) ≤ ((a / b + 1 : ℕ) : ℝ) := by
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [div_le_iff₀ hb']
    have h : a < (a / b + 1) * b := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb
    exact_mod_cast h.le
set_option maxRecDepth 100000 in
theorem succ_div (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((Nat.succ (Nat.div a b) : ℕ) : ℝ) := shift_lt.div_succ_le' a b hb
set_option maxRecDepth 100000 in
theorem Up.mul {x y : ℕ} {a b : ℝ} (hx : Up x a) (hy : Up y b) : Up (mulN x y) (a * b) := by
  have hd := dd_pos
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  have h : ((Nat.mul x y : ℕ) : ℝ) / dd ≤ ((mulN x y : ℕ) : ℝ) := shift_lt (Nat.mul x y) 100
  refine le_trans ?_ h
  have e : ((Nat.mul x y : ℕ) : ℝ) = x * y := Nat.cast_mul x y
  rw [e, le_div_iff₀ hd]
  calc a * b * dd * dd = a * dd * (b * dd) := by ring
    _ ≤ x * y := mul_le_mul hx.2 hy.2 (mul_nonneg hy.1 hd.le) (Nat.cast_nonneg x)
set_option maxRecDepth 100000 in
theorem Up.cm {x c d : ℕ} {a q : ℝ} (hx : Up x a) (hd : 0 < d) (hq : q = (c : ℝ) / d) : Up (cmN c d x) (q * a) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  refine ⟨mul_nonneg hq0 hx.1, ?_⟩
  refine le_trans ?_ (succ_div (Nat.mul c x) d hd)
  have e : ((Nat.mul c x : ℕ) : ℝ) = c * x := Nat.cast_mul c x
  rw [e, hq]
  calc (c : ℝ) / d * a * dd = c / d * (a * dd) := by ring
    _ ≤ c / d * x := mul_le_mul_of_nonneg_left hx.2 (by positivity)
    _ = _ := by ring
set_option maxRecDepth 100000 in
theorem shl_cast (x : ℕ) : ((Nat.shiftLeft x 100 : ℕ) : ℝ) = x * dd := by
  have e : Nat.shiftLeft x 100 = x * 2 ^ 100 := Nat.shiftLeft_eq x 100
  rw [e, Nat.cast_mul, Nat.cast_pow]
  rfl
set_option maxRecDepth 100000 in
theorem Up.div {x y : ℕ} {a b : ℝ} (hx : Up x a) (hy : Lw y b) (hy1 : 1 ≤ y) : Up (divN x y) (a / b) := by
  have hd := dd_pos
  have hb := hy.pos hy1
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy1
  refine ⟨div_nonneg hx.1 hb.le, ?_⟩
  refine le_trans ?_ (succ_div (Nat.shiftLeft x 100) y hy1)
  rw [shl_cast, div_mul_eq_mul_div, div_le_div_iff₀ hb hy']
  calc a * dd * y ≤ x * (b * dd) := mul_le_mul hx.2 hy hy'.le (Nat.cast_nonneg x)
    _ = _ := by ring
set_option maxRecDepth 100000 in
theorem Up.sub {x y : ℕ} {a b : ℝ} (hx : Up x a) (hy : Lw y b) : Up (Nat.sub x y) (max 0 (a - b)) := by
  refine ⟨le_max_left _ _, ?_⟩
  have e : ((Nat.sub x y : ℕ) : ℝ) = max ((x : ℝ) - y) 0 := sub_cast x y
  rw [e, max_mul_of_nonneg _ _ dd_pos.le, zero_mul]
  apply max_le (le_max_right _ _)
  refine le_trans ?_ (le_max_left _ _)
  unfold Lw at hy
  linarith [hx.2, sub_mul a b dd]
set_option maxRecDepth 100000 in
theorem ifN_true {x y : ℕ} {b : Bool} (h : b = true) : ifN b x y = x := by rw [h]; rfl
set_option maxRecDepth 100000 in
theorem ifN_false {x y : ℕ} {b : Bool} (h : ¬b = true) : ifN b x y = y := by rw [Bool.not_eq_true] at h; rw [h]; rfl
set_option maxRecDepth 100000 in
theorem maxN_eq (x y : ℕ) : maxN x y = max x y := by
  unfold maxN
  by_cases h : Nat.ble x y = true
  · rw [ifN_true h, max_eq_right (ble_iff.1 h)]
  · rw [ifN_false h, max_eq_left (le_of_not_ge fun h' => h (ble_iff.2 h'))]
set_option maxRecDepth 100000 in
theorem minN_eq (x y : ℕ) : minN x y = min x y := by
  unfold minN
  by_cases h : Nat.ble x y = true
  · rw [ifN_true h, min_eq_left (ble_iff.1 h)]
  · rw [ifN_false h, min_eq_right (le_of_not_ge fun h' => h (ble_iff.2 h'))]
set_option maxRecDepth 100000 in
theorem Up.max {x y : ℕ} {a b : ℝ} (hx : Up x a) (hy : Up y b) : Up (maxN x y) (max a b) := by
  rw [maxN_eq]
  refine ⟨le_max_of_le_left hx.1, ?_⟩
  rw [max_mul_of_nonneg _ _ dd_pos.le, Nat.cast_max]
  exact max_le_max hx.2 hy.2
set_option maxRecDepth 100000 in
theorem Up.min {x y : ℕ} {a b : ℝ} (hx : Up x a) (hy : Up y b) : Up (minN x y) (min a b) := by
  rw [minN_eq]
  refine ⟨le_min hx.1 hy.1, ?_⟩
  rw [min_mul_of_nonneg _ _ dd_pos.le, Nat.cast_min]
  exact min_le_min hx.2 hy.2
set_option maxRecDepth 100000 in
theorem heron_ge {Z y : ℕ} (hy : 1 ≤ y) : √(Z : ℝ) ≤ ((heron Z y : ℕ) : ℝ) := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have h1 := succ_div (Nat.add y (Nat.div Z y)) 2 (by norm_num)
  have h1' : ((Nat.add y (Nat.div Z y) : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ≤ ((heron Z y : ℕ) : ℝ) := h1
  have k : 2 * (Nat.div (Nat.add y (Nat.div Z y)) 2) + 1 ≥ Nat.add y (Nat.div Z y) := by
    have : Nat.div (Nat.add y (Nat.div Z y)) 2 = (Nat.add y (Nat.div Z y)) / 2 := rfl
    omega
  have k2 : (Z : ℝ) / y ≤ ((Nat.succ (Nat.div Z y) : ℕ) : ℝ) := succ_div Z y hy
  have k3 : (y : ℝ) + ((Nat.div Z y : ℕ) : ℝ) ≤ 2 * ((Nat.div (Nat.add y (Nat.div Z y)) 2 : ℕ) : ℝ) + 1 := by exact_mod_cast k
  have k4 : ((heron Z y : ℕ) : ℝ) = ((Nat.div (Nat.add y (Nat.div Z y)) 2 : ℕ) : ℝ) + 1 := Nat.cast_succ _
  have k5 : ((Nat.succ (Nat.div Z y) : ℕ) : ℝ) = ((Nat.div Z y : ℕ) : ℝ) + 1 := Nat.cast_succ _
  have h2 : (y : ℝ) + Z / y ≤ 2 * ((heron Z y : ℕ) : ℝ) := by rw [k4]; rw [k5] at k2; linarith
  refine le_trans ?_ (by linarith : ((y : ℝ) + Z / y) / 2 ≤ _)
  have hz : 0 ≤ (Z : ℝ) / y := by positivity
  apply Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  have e : (Z : ℝ) = y * (Z / y) := by field_simp
  nlinarith [sq_nonneg ((y : ℝ) - Z / y)]
set_option maxRecDepth 100000 in
theorem letN_eq {β : Type} (x : ℕ) (f : ℕ → β) : letN x f = f x := by cases x <;> rfl
set_option maxRecDepth 100000 in
theorem rtN_ge (X : ℕ) : √((X : ℝ) * dd) ≤ ((rtN X : ℕ) : ℝ) := by
  rw [← shl_cast]
  unfold rtN
  simp only [letN_eq]
  exact heron_ge (Nat.succ_le_succ (Nat.zero_le _))
set_option maxRecDepth 100000 in
theorem Up.rt {x : ℕ} {a : ℝ} (hx : Up x a) : Up (rtN x) √a := by
  have hd := dd_pos
  refine ⟨Real.sqrt_nonneg a, le_trans ?_ (rtN_ge x)⟩
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hx.1]
  calc a * dd ^ 2 = a * dd * dd := by ring
    _ ≤ x * dd := mul_le_mul_of_nonneg_right hx.2 hd.le
set_option maxRecDepth 100000 in
theorem Lw.isq {x : ℕ} {b : ℝ} (hx : Lw x b) (h1 : 1 ≤ x) : Up (isqN x) (1 / √b) := by
  have hd := dd_pos
  have hb := hx.pos h1
  have hx' : (0 : ℝ) < x := by exact_mod_cast h1
  refine ⟨by positivity, le_trans ?_ (succ_div (Nat.shiftLeft (rtN x) 100) x h1)⟩
  rw [shl_cast]
  have h2 := rtN_ge x
  have h3 : dd / √b ≤ √((x : ℝ) * dd) * dd / x := by
    have hs : √((x : ℝ) * dd) * √((x : ℝ) * dd) = x * dd := Real.mul_self_sqrt (by positivity)
    have hs0 : 0 < √((x : ℝ) * dd) := Real.sqrt_pos.2 (by positivity)
    have h4 : √((x : ℝ) * dd) ≤ √b * dd := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hb.le]
      calc (x : ℝ) * dd ≤ b * dd * dd := mul_le_mul_of_nonneg_right hx hd.le
        _ = _ := by ring
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hb) hx']
    calc dd * x = √((x : ℝ) * dd) * √((x : ℝ) * dd) := by rw [hs]; ring
      _ ≤ √((x : ℝ) * dd) * (√b * dd) := mul_le_mul_of_nonneg_left h4 hs0.le
      _ = _ := by ring
  rw [one_div_mul_eq_div]
  exact h3.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hd.le) hx'.le)
set_option maxRecDepth 100000 in
theorem Up.cq {c : ℕ} {a : ℝ} (hc : Up c a) (h1 : 1 ≤ cosq c) : Lw (cosq c) (1 - a ^ 2) := by
  have h2 := hc.mul hc
  have h3 : mulN c c ≤ DD := by
    by_contra hn
    have : cosq c = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hn)
    omega
  have e : ((cosq c : ℕ) : ℝ) = (DD : ℝ) - (mulN c c : ℝ) := Nat.cast_sub h3
  unfold Lw
  rw [e, DD_cast]
  have := h2.2
  nlinarith
set_option maxRecDepth 100000 in
theorem uu_dd (v : ℝ) : v * uu * dd = v / 2 ^ 60 := by
  unfold uu dd
  rw [show (160 : ℕ) = 60 + 100 by norm_num, pow_add]
  field_simp
set_option maxRecDepth 100000 in
theorem up_upN {v : ℕ} {c : ℝ} (h : |(v : ℝ) * uu - c| ≤ 512 * uu) (h0 : 0 ≤ c) : Up (upN v) c := by
  have h1 := upper h
  refine ⟨h0, le_trans (mul_le_mul_of_nonneg_right h1 dd_pos.le) ?_⟩
  rw [uu_dd]
  exact shift_lt (Nat.add v 1024) 60
set_option maxRecDepth 100000 in
theorem lw_loN {v : ℕ} {c : ℝ} (h : |(v : ℝ) * uu - c| ≤ 512 * uu) (h0 : 0 ≤ c) : Lw (loN v) c := by
  have h1 := lower h h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 dd_pos.le)
  rw [uu_dd]
  have e : loN v = (v - 1024) / 2 ^ 60 := Nat.shiftRight_eq_div_pow (v - 1024) 60
  rw [e]
  have := @Nat.cast_div_le ℝ _ _ _ (v - 1024) (2 ^ 60)
  rwa [Nat.cast_pow] at this
set_option maxRecDepth 100000 in
theorem ang_nonneg (x : ℕ) : 0 ≤ ang x := by unfold ang; positivity
set_option maxRecDepth 100000 in
theorem ang_le (x y : ℕ) (h : x ≤ y) : ang x ≤ ang y := by
  have h' : (x : ℝ) ≤ y := by exact_mod_cast h
  unfold ang
  gcongr
set_option maxRecDepth 100000 in
theorem ang_90 : ang 3145728 = π / 2 := by unfold ang; norm_num; ring
set_option maxRecDepth 100000 in
theorem ang_180 : ang 6291456 = π := by unfold ang; norm_num
set_option maxRecDepth 100000 in
theorem ang_plus (a b : ℕ) : ang (a + b) = ang a + ang b := by unfold ang; push_cast; ring
set_option maxRecDepth 100000 in
theorem ang_30 : ang 1048576 = π / 6 := by unfold ang; norm_num
set_option maxRecDepth 100000 in
theorem ang_two (a : ℕ) : ang (2 * a) = 2 * ang a := by unfold ang; push_cast; ring
set_option maxRecDepth 100000 in
theorem sU_up {x : ℕ} (hx : x ≤ 6291456) : Up (sU x) (Real.sin (ang x)) :=
  up_upN (sinU_err hx) (Real.sin_nonneg_of_nonneg_of_le_pi (ang_nonneg x) (by rw [← ang_180]; exact ang_le _ _ hx))
set_option maxRecDepth 100000 in
theorem cos_nn {x : ℕ} (hx : x ≤ 3145728) : 0 ≤ Real.cos (ang x) :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ang_nonneg x, Real.pi_pos]) (by rw [← ang_90]; exact ang_le _ _ hx)
set_option maxRecDepth 100000 in
theorem cos_np {x : ℕ} (h1 : 3145728 ≤ x) (h2 : x ≤ 6291456) : Real.cos (ang x) ≤ 0 :=
  Real.cos_nonpos_of_pi_div_two_le_of_le (by rw [← ang_90]; exact ang_le _ _ h1) (by have := ang_le _ _ h2; rw [ang_180] at this; linarith [Real.pi_pos])
set_option maxRecDepth 100000 in
theorem csU_c {x : ℕ} (hx : x ≤ 3145728) : |((csU x).c : ℝ) * uu - Real.cos (ang x)| ≤ 512 * uu := (parts_of_norm (csU_err hx)).1
set_option maxRecDepth 100000 in
theorem up_zero : Up 0 0 := ⟨le_rfl, by simp⟩
set_option maxRecDepth 100000 in
theorem cU_up {x : ℕ} (hx : x ≤ 6291456) : Up (cU x) (max 0 (Real.cos (ang x))) := by
  unfold cU
  by_cases h : Nat.ble x 3145728 = true
  · rw [ifN_true h, max_eq_right (cos_nn (ble_iff.1 h))]
    exact up_upN (csU_c (ble_iff.1 h)) (cos_nn (ble_iff.1 h))
  · rw [ifN_false h, max_eq_left (cos_np (le_of_not_ge fun h' => h (ble_iff.2 h')) hx)]
    exact up_zero
set_option maxRecDepth 100000 in
theorem cM_up {x : ℕ} (hx : x ≤ 6291456) : Up (cM x) (max 0 (-Real.cos (ang x))) := by
  unfold cM
  by_cases h : Nat.ble x 3145728 = true
  · rw [ifN_true h, max_eq_left (by linarith [cos_nn (ble_iff.1 h)])]
    exact up_zero
  · have h1 : 3145728 ≤ x := le_of_not_ge fun h' => h (ble_iff.2 h')
    rw [ifN_false h, max_eq_right (by linarith [cos_np h1 hx])]
    have e : -Real.cos (ang x) = Real.cos (ang (6291456 - x)) := by
      rw [← Real.cos_pi_sub]
      congr 1
      have : ang (6291456 - x) + ang x = π := by rw [← ang_plus, Nat.sub_add_cancel hx, ang_180]
      linarith
    rw [e]
    have h2 : 6291456 - x ≤ 3145728 := by omega
    exact up_upN (csU_c h2) (cos_nn h2)
set_option maxRecDepth 100000 in
theorem sin_half {a : ℕ} (ha : a ≤ 2097152) : 1 / 2 ≤ Real.sin (π / 6 + ang a) := by
  have h1 := ang_nonneg a
  have h2 : ang a ≤ π / 3 := by
    have := ang_le _ _ ha
    have e : ang 2097152 = π / 3 := by unfold ang; norm_num; ring
    linarith
  rw [← Real.sin_pi_div_six]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
set_option maxRecDepth 100000 in
theorem saN_ok {a : ℕ} (ha : a ≤ 2097152) : Lw (saN a) (Real.sin (π / 6 + ang a)) ∧ 1 ≤ saN a := by
  have h := sin_half ha
  have e : π / 6 + ang a = ang (1048576 + a) := by rw [ang_plus, ang_30]
  have h1 : |((csU (1048576 + a)).s : ℝ) * uu - Real.sin (π / 6 + ang a)| ≤ 512 * uu := by rw [e]; exact (parts_of_norm (csU_err (by omega))).2
  refine ⟨lw_loN h1 (by linarith), ?_⟩
  have hu := uu_pos
  have h2 := (abs_le.1 h1).1
  have h3 : (2 : ℝ) ^ 61 + 1024 ≤ ((csU (1048576 + a)).s : ℝ) := by
    by_contra hn
    have h4 := mul_lt_mul_of_pos_right (not_le.1 hn) hu
    have h5 : ((2 : ℝ) ^ 61 + 1024) * uu ≤ 1 / 4 := by unfold uu; norm_num
    have h6 : 512 * uu ≤ 1 / 8 := by unfold uu; norm_num
    linarith
  have h7 : 2 ^ 61 + 1024 ≤ (csU (1048576 + a)).s := by exact_mod_cast h3
  have e2 : saN a = ((csU (1048576 + a)).s - 1024) / 2 ^ 60 := Nat.shiftRight_eq_div_pow _ 60
  rw [e2, Nat.le_div_iff_mul_le (by positivity)]
  omega
set_option maxRecDepth 100000 in
theorem ovN_up {sL x : ℕ} {s b : ℝ} (hx : Up x b) (hs : Lw sL s) (h1 : 1 ≤ sL) : Up (ovN sL x) (b / (2 * s)) := by
  have hd := dd_pos
  have hs0 := hs.pos h1
  have hL : (0 : ℝ) < sL := by exact_mod_cast h1
  refine ⟨div_nonneg hx.1 (by linarith), le_trans ?_ (succ_div (Nat.shiftLeft x 99) sL h1)⟩
  have e : ((Nat.shiftLeft x 99 : ℕ) : ℝ) = x * (dd / 2) := by
    have e1 : Nat.shiftLeft x 99 = x * 2 ^ 99 := Nat.shiftLeft_eq x 99
    rw [e1, Nat.cast_mul, Nat.cast_pow]
    unfold dd
    norm_num
  rw [e, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hL]
  calc b * dd * sL ≤ x * (s * dd) := mul_le_mul hx.2 hs hL.le (Nat.cast_nonneg x)
    _ = _ := by ring
set_option maxRecDepth 100000 in
theorem RN_up {a : ℕ} (ha : a ≤ 2097152) : Up (RN a) (circR (π / 6 + ang a)) := by
  obtain ⟨h1, h2⟩ := saN_ok ha
  have := ovN_up up_one h1 h2
  unfold circR
  exact this
structure LConst.Is (K : LConst) (C : StepConst) : Prop where
  s0 : C.s0 = (K.s0 : ℝ) / 1000
  l0 : C.l0 = (K.l0 : ℝ) / 1000
  g2 : C.g2 = (K.g2 : ℝ) / 1000
  g4 : C.g4 = (K.g4 : ℝ) / 1000
  d0 : 2 * C.s0 - 4 * C.a11 = (K.d0 : ℝ) / 1000
  a11 : C.a11 = (K.a11 : ℝ) / 1000
  a02 : C.a02 = (K.a02 : ℝ) / 1000
  a01 : C.a01 = (K.a01 : ℝ) / 1000
  tip : boundTip C = (K.tip : ℝ) / 1000000
set_option maxRecDepth 100000 in
theorem lR_is : lR.Is constR := by
  constructor <;> norm_num [lR, constR, StepConst.s0, StepConst.l0, StepConst.g2, StepConst.g4, StepConst.d4, boundTip]
set_option maxRecDepth 100000 in
theorem lA_is : lA.Is constA := by
  constructor <;> norm_num [lA, constA, StepConst.s0, StepConst.l0, StepConst.g2, StepConst.g4, StepConst.d4, boundTip]
set_option maxRecDepth 100000 in
theorem mul_q {k c : ℕ} {x : ℝ} {d : ℕ} (h : x = (c : ℝ) / d) : (k : ℝ) * x = ((Nat.mul k c : ℕ) : ℝ) / d := by
  have e : ((Nat.mul k c : ℕ) : ℝ) = k * c := Nat.cast_mul k c
  rw [e, h]
  ring
set_option maxRecDepth 100000 in
theorem q3 {c : ℕ} {x : ℝ} (h : x = (c : ℝ) / 1000) : x = (c : ℝ) / ((1000 : ℕ) : ℝ) := by rw [h]; norm_num
variable {K : LConst} {C : StepConst}
set_option maxRecDepth 100000 in
theorem bB_up (hK : K.Is C) {a : ℕ} (ha : a ≤ 1048576) (hg : a = 0 ∨ 1 ≤ cosq (RN a)) : Up (bB K a) (boundB C (circR (π / 6 + ang a))) := by
  have hR := RN_up (a := a) (by omega)
  have hR2 := hR.mul hR
  set R : ℝ := circR (π / 6 + ang a) with hRdef
  have t1 : Up (cmN (Nat.mul 8 K.s0) 1000 DD) (8 * C.s0) := by
    have := up_one.cm (c := Nat.mul 8 K.s0) (d := 1000) (q := 8 * C.s0) (by norm_num) (by exact_mod_cast mul_q (k := 8) (q3 hK.s0))
    rwa [mul_one] at this
  have t3 : Up (cmN (Nat.mul 8 K.a02) 1000 (mulN (RN a) (RN a))) (8 * C.a02 * (R * R)) :=
    hR2.cm (by norm_num) (by exact_mod_cast mul_q (k := 8) (q3 hK.a02))
  have t4 : Up (cmN (Nat.mul 8 K.a01) 1000 (RN a)) (8 * C.a01 * R) := hR.cm (by norm_num) (by exact_mod_cast mul_q (k := 8) (q3 hK.a01))
  have t2 : Up (Nat.mul 2 (ifN (Nat.beq a 0) 0 (Nat.sub (cmN K.l0 1000 (isqN (cosq (RN a)))) (Nat.div (Nat.mul K.d0 DD) 1000))))
      (if R < 1 then 2 * max 0 (C.l0 / √(1 - R ^ 2) - (2 * C.s0 - 4 * C.a11)) else 0) := by
    by_cases h0 : a = 0
    · have hR1 : R = 1 := by
        rw [hRdef, h0]
        unfold circR ang
        simp
      have e : Nat.beq a 0 = true := by rw [h0]; rfl
      rw [if_neg (by rw [hR1]; exact lt_irrefl 1), ifN_true e]
      exact up_zero
    · have e : ¬Nat.beq a 0 = true := fun h => h0 (Nat.eq_of_beq_eq_true h)
      have hX := hg.resolve_left h0
      rw [ifN_false e]
      have h1 := hR.cq hX
      have h2 : Up (cmN K.l0 1000 (isqN (cosq (RN a)))) (C.l0 * (1 / √(1 - R ^ 2))) := (h1.isq hX).cm (by norm_num) (q3 hK.l0)
      have h3 : Lw (Nat.div (Nat.mul K.d0 DD) 1000) (2 * C.s0 - 4 * C.a11) := by
        unfold Lw
        refine (@Nat.cast_div_le ℝ _ _ _ (Nat.mul K.d0 DD) 1000).trans ?_
        have e2 : ((Nat.mul K.d0 DD : ℕ) : ℝ) = K.d0 * dd := by rw [← DD_cast]; exact Nat.cast_mul _ _
        rw [e2, hK.d0]
        push_cast
        exact le_of_eq (by ring)
      have h4 := (h2.sub h3).nat 2
      rw [show C.l0 * (1 / √(1 - R ^ 2)) = C.l0 / √(1 - R ^ 2) by ring] at h4
      have h5 : 0 < 1 - R ^ 2 := h1.pos hX
      rw [if_pos (by nlinarith [hR.1])]
      exact_mod_cast h4
  have key := ((t1.add t2).add t3).add t4
  have e : boundB C R = 8 * C.s0 + (if R < 1 then 2 * max 0 (C.l0 / √(1 - R ^ 2) - (2 * C.s0 - 4 * C.a11)) else 0) + 8 * C.a02 * (R * R) + 8 * C.a01 * R := by
    unfold boundB
    ring
  rw [e]
  unfold bB
  simp only [letN_eq]
  exact key
set_option maxRecDepth 100000 in
theorem sC_up (hK : K.Is C) {c H k c' H' k' : ℕ} {rc rH rk rc' rH' rk' : ℝ} (h1 : Up c rc) (h2 : Up H rH) (h3 : Up k rk) (h4 : Up c' rc') (h5 : Up H' rH') (h6 : Up k' rk')
    (hg : 1 ≤ cosq c) : Up (sC K c H k c' H' k') (sideCost C rc rH rk rc' rH' rk') := by
  have hX := h1.cq hg
  have he := (h2.mul h2).div hX hg
  have hh2 := h5.mul h5
  have hsc : ∀ v d : ℕ, ((Nat.succ (Nat.add v d) : ℕ) : ℝ) = v + ((Nat.succ d : ℕ) : ℝ) := fun v d => by
    rw [Nat.cast_succ, Nat.cast_succ]
    have : ((Nat.add v d : ℕ) : ℝ) = v + d := Nat.cast_add v d
    rw [this, add_assoc]
  have hV := (h4.mul h4).add hh2
  have hM := h4.max h6
  have hP := (up_one.add he).nat 2
  set ε : ℝ := rH * rH / (1 - rc ^ 2)
  set P : ℝ := ((2 : ℕ) : ℝ) * (1 + ε)
  set V : ℝ := rc' * rc' + rH' * rH'
  have hin : Up (Nat.succ (Nat.add (Nat.mul 2 (Nat.add (mulN c' c') (mulN H' H'))) (Nat.div (Nat.mul 2 (Nat.add DD (divN (mulN H H) (cosq c)))) 4))) (2 * V + P / 4) := by
    have a1 := hV.nat 2
    have a2 := succ_div (Nat.mul 2 (Nat.add DD (divN (mulN H H) (cosq c)))) 4 (by norm_num)
    refine ⟨by linarith [hV.1, hP.1], ?_⟩
    set p : ℕ := Nat.mul 2 (Nat.add DD (divN (mulN H H) (cosq c)))
    set v : ℕ := Nat.mul 2 (Nat.add (mulN c' c') (mulN H' H'))
    rw [hsc]
    have b1 := a1.2
    have b2 := hP.2
    push_cast at b1 a2
    push_cast
    linarith
  have t1 : Up _ (C.s0 * P) := hP.cm (c := K.s0) (d := 1000) (by norm_num) (q3 hK.s0)
  have t2 : Up _ (8 * C.a02 * V) := hV.cm (c := Nat.mul 8 K.a02) (d := 1000) (by norm_num) (by exact_mod_cast mul_q (k := 8) (q3 hK.a02))
  have t3 : Up _ (4 * C.a11 * √(P * (2 * V + P / 4))) := (hP.mul hin).rt.cm (c := Nat.mul 4 K.a11) (d := 1000) (by norm_num) (by exact_mod_cast mul_q (k := 4) (q3 hK.a11))
  have t4 : Up _ (C.l0 * ((rk + rc * ε) * (1 / √(1 - rc ^ 2)))) := ((h3.add (h1.mul he)).mul (hX.isq hg)).cm (c := K.l0) (d := 1000) (by norm_num) (q3 hK.l0)
  have t5 : Up _ (4 * C.a01 * √(max rc' rk' * max rc' rk' + ((4 : ℕ) : ℝ) * (rH' * rH'))) :=
    ((hM.mul hM).add (hh2.nat 4)).rt.cm (c := Nat.mul 4 K.a01) (d := 1000) (by norm_num) (by exact_mod_cast mul_q (k := 4) (q3 hK.a01))
  have key := (((t1.add t2).add t3).add t4).add t5
  have e : sideCost C rc rH rk rc' rH' rk' = C.s0 * P + 8 * C.a02 * V + 4 * C.a11 * √(P * (2 * V + P / 4)) + C.l0 * ((rk + rc * ε) * (1 / √(1 - rc ^ 2))) +
      4 * C.a01 * √(max rc' rk' * max rc' rk' + ((4 : ℕ) : ℝ) * (rH' * rH')) := by
    have e1 : ε = rH ^ 2 / (1 - rc ^ 2) := by rw [sq rH]
    have e2 : P = 2 * (1 + rH ^ 2 / (1 - rc ^ 2)) := by rw [← e1]; norm_num [P]
    have e3 : V = rc' ^ 2 + rH' ^ 2 := by rw [sq rc', sq rH']
    rw [e2, e3, e1]
    unfold sideCost
    rw [mul_one_div, ← sq, ← sq]
    norm_num
  rw [e]
  unfold sC
  simp only [letN_eq]
  exact key
set_option maxRecDepth 100000 in
theorem lC_up (hK : K.Is C) {c P Q : ℕ} {rc rP rQ : ℝ} (h1 : Up c rc) (h2 : Up P rP) (h3 : Up Q rQ) : Up (lC K c P Q) (longCost C rc rP rQ) := by
  have hp2 := h2.mul h2
  have hn : Up (Nat.add (cmN (Nat.mul 36 (Nat.add K.g4 K.g2)) 100000 (mulN P P)) (cmN (Nat.mul 103 K.g2) 100000 Q)) (0.36 * (C.g4 + C.g2) * rP ^ 2 + 1.03 * C.g2 * rQ) := by
    have a1 : Up _ (0.36 * (C.g4 + C.g2) * (rP * rP)) := hp2.cm (c := Nat.mul 36 (Nat.add K.g4 K.g2)) (d := 100000) (by norm_num) (by
      have e : ((Nat.mul 36 (Nat.add K.g4 K.g2) : ℕ) : ℝ) = 36 * (K.g4 + K.g2) := by
        have : Nat.mul 36 (Nat.add K.g4 K.g2) = 36 * (K.g4 + K.g2) := rfl
        rw [this]; push_cast; ring
      rw [e, hK.g4, hK.g2]; push_cast; ring)
    have a2 : Up _ (1.03 * C.g2 * rQ) := h3.cm (c := Nat.mul 103 K.g2) (d := 100000) (by norm_num) (by
      have e : ((Nat.mul 103 K.g2 : ℕ) : ℝ) = 103 * K.g2 := by
        have : Nat.mul 103 K.g2 = 103 * K.g2 := rfl
        rw [this]; push_cast; ring
      rw [e, hK.g2]; push_cast; ring)
    rw [sq rP]
    exact a1.add a2
  unfold longCost
  set near : ℝ := 0.36 * (C.g4 + C.g2) * rP ^ 2 + 1.03 * C.g2 * rQ
  by_cases hg : Nat.ble 1 (cosq c) = true
  · have hg' : 1 ≤ cosq c := ble_iff.1 hg
    have hX := h1.cq hg'
    have hpos : 0 < 1 - rc ^ 2 := hX.pos hg'
    have he := hp2.div hX hg'
    have a1 : Up _ (C.g2 * (rP * rP / (1 - rc ^ 2))) := he.cm (c := K.g2) (d := 1000) (by norm_num) (q3 hK.g2)
    have a2 : Up _ (C.l0 * ((rQ + rc * (rP * rP / (1 - rc ^ 2))) * (1 / √(1 - rc ^ 2)))) := ((h3.add (h1.mul he)).mul (hX.isq hg')).cm (c := K.l0) (d := 1000) (by norm_num) (q3 hK.l0)
    have key := hn.min (a1.add a2)
    have e1 : lC K c P Q = minN (Nat.add (cmN (Nat.mul 36 (Nat.add K.g4 K.g2)) 100000 (mulN P P)) (cmN (Nat.mul 103 K.g2) 100000 Q))
        (Nat.add (cmN K.g2 1000 (divN (mulN P P) (cosq c))) (cmN K.l0 1000 (mulN (Nat.add Q (mulN c (divN (mulN P P) (cosq c)))) (isqN (cosq c))))) := by
      unfold lC
      simp only [letN_eq]
      rw [hg]
    rw [e1]
    simp only
    rw [if_pos (by nlinarith [h1.1])]
    have e2 : C.g2 * rP ^ 2 / (1 - rc ^ 2) + C.l0 * ((rQ + rc * rP ^ 2 / (1 - rc ^ 2)) / √(1 - rc ^ 2)) =
        C.g2 * (rP * rP / (1 - rc ^ 2)) + C.l0 * ((rQ + rc * (rP * rP / (1 - rc ^ 2))) * (1 / √(1 - rc ^ 2))) := by ring
    rw [e2]
    exact key
  · have e1 : lC K c P Q = Nat.add (cmN (Nat.mul 36 (Nat.add K.g4 K.g2)) 100000 (mulN P P)) (cmN (Nat.mul 103 K.g2) 100000 Q) := by
      unfold lC
      simp only [letN_eq]
      rw [Bool.not_eq_true] at hg
      rw [hg]
    rw [e1]
    simp only
    split_ifs with h
    · refine hn.le ?_ (min_le_left _ _)
      have hpos : 0 < 1 - rc ^ 2 := by nlinarith [h1.1]
      have g2 : 0 ≤ C.g2 := by rw [hK.g2]; positivity
      have l0 : 0 ≤ C.l0 := by rw [hK.l0]; positivity
      have r1 := h1.1
      have r3 := h3.1
      exact le_min hn.1 (by positivity)
    · exact hn
end
end E99Hoop.PairCert
end

section -- E99Hoop.Cert.RoundStage
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert
noncomputable section
namespace Round
def a1 (a : ℕ) (s : Shape) : ℕ := 1048576 + a + s.b1
def a2 (a : ℕ) (s : Shape) : ℕ := 1048576 + a + s.b2
def a3 (a : ℕ) (s : Shape) : ℕ := 6291456 - (a1 a s + a2 a s)
def pos2 (a : ℕ) (s : Shape) : ℕ := 2 * a3 a s % 12582912
def pos3 (a : ℕ) (s : Shape) : ℕ := 2 * (a3 a s + a1 a s) % 12582912
theorem corners_eq (P : Par) (a : ℕ) (s : Shape) : corners P.con a s =
    [cornerOf P.con 0 (a3 a s) s.B3 (a2 a s) s.B2 0, cornerOf P.con (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 s.e2,
      cornerOf P.con (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 s.e3] := rfl
theorem rec_and : ∀ X Y Z : Bool, @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false X Y) Z = true → Z = true ∧ Y = true ∧ X = true := by
  decide
theorem nthL_getD {α : Type} (d : α) (l : List α) (i : ℕ) : nthL d l i = l.getD i d := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i
theorem getD_def {α : Type} (l : List α) (d d' : α) {i : ℕ} (h : i < l.length) : l.getD i d = l.getD i d' := by
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
theorem offs_eq {P : Par} (h : P.Good) {a : ℕ} {offs : List Off} {s : Shape} (hs : ShapeFits P a offs s) (ho : offsOK P.con a offs s = true) :
    (offs.getD 0 ⟨0, 0, 0⟩).f = 0 % P.st ∧ (offs.getD s.e2 ⟨0, 0, 0⟩).f = pos2 a s % P.st ∧ (offs.getD s.e3 ⟨0, 0, 0⟩).f = pos3 a s % P.st := by
  obtain ⟨hab, -, -, -, he2, he3, he0⟩ := hs
  obtain ⟨h0, h2, h3⟩ := rec_and _ _ _ ho
  replace h0 := Nat.eq_of_beq_eq_true h0
  replace h2 := Nat.eq_of_beq_eq_true h2
  replace h3 := Nat.eq_of_beq_eq_true h3
  simp only [nthL_getD] at h0 h2 h3
  rw [getD_def offs _ ⟨0, 0, 0⟩ he0] at h0
  rw [getD_def offs _ ⟨0, 0, 0⟩ he2] at h2
  rw [getD_def offs _ ⟨0, 0, 0⟩ he3] at h3
  have hst : P.st ∣ 12582912 := ⟨P.n, by rw [h.rd_st_eq]; norm_num⟩
  refine ⟨by rw [h0, Nat.zero_mod], ?_, ?_⟩
  · rw [h2, pos2, Nat.mod_mod_of_dvd _ hst]
    rfl
  · rw [h3, pos3, Nat.mod_mod_of_dvd _ hst]
    have e1 : 2 * (a3 a s + a1 a s) = 12582912 - 2 * (1048576 + a + s.b2) := by
      unfold a3 a1 a2
      omega
    rw [e1]
    rfl
def allQ (P : Par) (a : ℕ) (s : Shape) (j : ℕ) (g : ℝ → ℂ) : ℝ :=
  cornQ P 0 (a3 a s) s.B3 (a2 a s) s.B2 j g + cornQ P (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 j g + cornQ P (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 j g
def allB (P : Par) (a : ℕ) (s : Shape) (j : ℕ) (g : ℝ → ℂ) : ℝ :=
  cornB P 0 (a3 a s) s.B3 (a2 a s) s.B2 j g + cornB P (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 j g + cornB P (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 j g
theorem corner_one {P : Par} (h : P.Good) {g : ℝ → ℂ} (hg : Per g) (td : Dig) (p i : ℕ)
    (hz : ∀ r < P.mm, ∀ j < P.n, ‖cz (td r p i j) - ((2 ^ P.sm : ℝ) : ℂ) * nv P g (r + P.mm * j)‖ ≤ √2) (pos Al Bl Ac Bc en j : ℕ) (k : ℤ)
    (hBl : Bl ≤ 3 * 2 ^ (20 + P.ff)) (hBc : Bc ≤ 3 * 2 ^ (20 + P.ff)) (hAc : Ac ≤ 6291456) {θ : ℝ} (hθ : θ = 2 * π * j / P.n + ang pos + k * (2 * π)) :
    ‖cz (Gint P td (cornerOf P.con pos Al Bl Ac Bc en) p i j) / ((2 ^ P.sm : ℝ) : ℂ) - cornerG' (lag4 P.nn g) θ (ang Al) (fine P Bl) (ang Ac) (fine P Bc)‖ ≤
      √2 * 5.6 * (1 / 2 ^ P.sm) + 1 / 2 ^ P.sw * cornQ P pos Al Bl Ac Bc j g := by
  have hS : (0 : ℝ) < 2 ^ P.sm := by positivity
  have hSc : ((2 ^ P.sm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have h1 := cornerErr h hg td p i hz pos Al Bl Ac Bc en j k hBl hBc hAc hθ
  set G : ℂ := cornerG' (lag4 P.nn g) θ (ang Al) (fine P Bl) (ang Ac) (fine P Bc)
  set Z : ℂ := cz (Gint P td (cornerOf P.con pos Al Bl Ac Bc en) p i j)
  have e1 : Z / ((2 ^ P.sm : ℝ) : ℂ) - G = (Z - ((2 ^ P.sm : ℝ) : ℂ) * G) / ((2 ^ P.sm : ℝ) : ℂ) := by
    field_simp
  rw [e1, norm_div, Complex.norm_real, Real.norm_of_nonneg hS.le]
  refine (div_le_div_of_nonneg_right h1 hS.le).trans (le_of_eq ?_)
  field_simp
theorem ed_one {P : Par} (h : P.Good) (w : WaveCoef) (p : ℕ) (hp : w.p = (p : ℤ)) (R : ℝ) (d : ℕ → ℤ × ℤ) (t : ℝ) (pos f : ℕ) (hf : f = pos % P.st)
    (hd : ∀ j < P.n, |((d j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang f) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ 1 + 2 ^ P.se * t ∧
      |((d j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang f) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ 1 + 2 ^ P.se * t) (j : ℕ) (k : ℤ) {θ : ℝ}
    (hθ : θ = 2 * π * j / P.n + ang pos + k * (2 * π)) :
    ‖cz (d ((j + pos / P.st) % P.n)) / ((2 ^ P.se : ℝ) : ℂ) - w.E (R • e θ)‖ ≤ √2 * (1 / 2 ^ P.se + t) := by
  have hS : (0 : ℝ) < 2 ^ P.se := by positivity
  have hSc : ((2 ^ P.se : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have h1 := edErr h w p hp R d _ pos f hf hd j k hθ
  have e1 : cz (d ((j + pos / P.st) % P.n)) / ((2 ^ P.se : ℝ) : ℂ) - w.E (R • e θ) =
      (cz (d ((j + pos / P.st) % P.n)) - ((2 ^ P.se : ℝ) : ℂ) * w.E (R • e θ)) / ((2 ^ P.se : ℝ) : ℂ) := by
    field_simp
  rw [e1, norm_div, Complex.norm_real, Real.norm_of_nonneg hS.le]
  refine (div_le_div_of_nonneg_right h1 hS.le).trans (le_of_eq ?_)
  field_simp
theorem norm_E (w : WaveCoef) (z : R2d) : ‖w.E z‖ = 1 := by
  rw [WaveCoef.E]
  exact Complex.norm_exp_ofReal_mul_I _
theorem pos_one {P : Par} (h : P.Good) {ct sn : ℕ → ℤ} {eT : ℝ} (hT : TrigOK P ct sn eT) (w : WaveCoef) (p : ℕ) (hp : w.p = (p : ℤ)) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (x y : ℕ) :
    ‖cz (ct (w.q.natAbs * y), (Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩) * sn (w.q.natAbs * y)) / ((P.tt : ℝ) : ℂ) * (cz (ct (p * x), σ * sn (p * x)) / ((P.tt : ℝ) : ℂ)) -
        w.E ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3))‖ ≤ √2 * (eT / P.tt) * (2 + √2 * (eT / P.tt)) := by
  have hs : Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ = 1 ∨ Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ = -1 := by
    unfold Wave.sg
    by_cases h0 : 0 ≤ w.q
    · left
      simp [h0]
    · right
      simp [h0]
  have hq : ((Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : ℤ) : ℝ) * ((w.q.natAbs : ℕ) : ℝ) = (w.q : ℝ) := by
    have h1 : Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ * ((w.q.natAbs : ℕ) : ℤ) = w.q := by
      unfold Wave.sg
      by_cases h0 : 0 ≤ w.q
      · simp only [h0, decide_true, if_true]
        omega
      · simp only [h0, decide_false, Bool.false_eq_true, if_false]
        omega
    have h2 := congrArg (Int.cast : ℤ → ℝ) h1
    rwa [Int.cast_mul, Int.cast_natCast] at h2
  have h1 := trigErr h hT _ hs (w.q.natAbs * y)
  have h2 := trigErr h hT σ hσ (p * x)
  have hpr : (w.p : ℝ) = (p : ℝ) := by
    rw [hp]
    simp
  have hE : w.E ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)) =
      Complex.exp ((2 * π * ((Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : ℤ) * ((w.q.natAbs * y : ℕ) : ℝ)) / 48 : ℝ) * Complex.I) *
        Complex.exp ((2 * π * (σ * ((p * x : ℕ) : ℝ)) / 48 : ℝ) * Complex.I) := by
    rw [w.E_cell, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hpr, Nat.cast_mul, Nat.cast_mul, ← mul_assoc ((Wave.sg _ : ℤ) : ℝ), hq]
    congr 3
    ring
  rw [hE]
  rw [mul_div_assoc (√2)] at h1 h2
  set η : ℝ := √2 * (eT / P.tt)
  set u : ℂ := Complex.exp ((2 * π * ((Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : ℤ) * ((w.q.natAbs * y : ℕ) : ℝ)) / 48 : ℝ) * Complex.I) with hu
  set v : ℂ := Complex.exp ((2 * π * (σ * ((p * x : ℕ) : ℝ)) / 48 : ℝ) * Complex.I) with hv
  have nu : ‖u‖ ≤ 1 := by
    rw [hu, Complex.norm_exp_ofReal_mul_I]
  have nv' : ‖v‖ ≤ 1 := by
    rw [hv, Complex.norm_exp_ofReal_mul_I]
  refine (prod_err h1 nu nv' h2).trans (le_of_eq ?_)
  ring
theorem oneWave {P : Par} (h : P.Good) (w : WaveCoef) (p i : ℕ) (hp : w.p = (p : ℤ)) (td ed : Dig) (ct sn : ℕ → ℤ) {t eT : ℝ} {a : ℕ} {offs : List Off} {s : Shape}
    (hz : ∀ r < P.mm, ∀ j < P.n, ‖cz (td r p i j) - ((2 ^ P.sm : ℝ) : ℂ) * nv P (gw w) (r + P.mm * j)‖ ≤ √2) (hT : TrigOK P ct sn eT) (hs : ShapeFits P a offs s)
    (ho : offsOK P.con a offs s = true) (R : ℝ)
    (hd : ∀ en < offs.length, ∀ j < P.n,
      |((ed en p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ 1 + 2 ^ P.se * t ∧
      |((ed en p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ 1 + 2 ^ P.se * t)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (x y j : ℕ) {ε τ : ℝ} (hε : ε = √2 * (1 / 2 ^ P.se + t)) (hτ : τ = √2 * (eT / P.tt) * (2 + √2 * (eT / P.tt))) :
    ‖cz (ct (w.q.natAbs * y), (Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩) * sn (w.q.natAbs * y)) / ((P.tt : ℝ) : ℂ) * (cz (ct (p * x), σ * sn (p * x)) / ((P.tt : ℝ) : ℂ)) *
        (cz (Xint P td ed (corners P.con a s) p i j) / ((2 ^ P.sx : ℝ) : ℂ)) -
      w.E ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)) *
        cornerX' w (lag4 P.nn (gw w)) (2 * π * j / P.n) R (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2)
          (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) (fine P s.B1) (fine P s.B2) (fine P s.B3)‖ ≤
      (1 + τ) * (√2 * (1 / 2) * (1 / 2 ^ P.sx) + (1 + ε) * (3 * (√2 * 5.6 * (1 / 2 ^ P.sm))) / 2) + (1 + τ) * (1 + ε) / 2 * (1 / 2 ^ P.sw) * allQ P a s j (gw w) +
        ((1 + τ) * ε + τ) / 2 * allB P a s j (gw w) := by
  obtain ⟨o1, o2, o3⟩ := offs_eq h hs ho
  obtain ⟨hab, hB1, hB2, hB3, he2, he3, he0⟩ := hs
  have hle : a1 a s + a2 a s ≤ 6291456 := by
    unfold a1 a2
    omega
  have hA1 : π / 6 + ang a + ang s.b1 = ang (a1 a s) := by
    rw [a1, ang_add, ang_add, ang_unit]
  have hA2 : π / 6 + ang a + ang s.b2 = ang (a2 a s) := by
    rw [a2, ang_add, ang_add, ang_unit]
  have hA3 : π - ang (a1 a s) - ang (a2 a s) = ang (a3 a s) := by
    rw [a3, ang_sub hle, ang_add, ang_half]
    ring
  rw [hA1, hA2, hA3]
  have k1 : a1 a s ≤ 6291456 := by omega
  have k2 : a2 a s ≤ 6291456 := by omega
  have k3 : a3 a s ≤ 6291456 := by
    unfold a3
    omega
  have t1 : 2 * π * (j : ℝ) / P.n = 2 * π * j / P.n + ang 0 + ((0 : ℤ) : ℝ) * (2 * π) := by
    unfold ang
    simp
  obtain ⟨l2, t2⟩ : ∃ l : ℤ, 2 * π * (j : ℝ) / P.n + 2 * ang (a3 a s) = 2 * π * j / P.n + ang (pos2 a s) + (l : ℝ) * (2 * π) := by
    refine ⟨((2 * a3 a s / 12582912 : ℕ) : ℤ), ?_⟩
    rw [pos2, ang_mod, two_mul (a3 a s), ang_add]
    push_cast
    ring
  obtain ⟨l3, t3⟩ : ∃ l : ℤ, 2 * π * (j : ℝ) / P.n + 2 * ang (a3 a s) + 2 * ang (a1 a s) = 2 * π * j / P.n + ang (pos3 a s) + (l : ℝ) * (2 * π) := by
    refine ⟨((2 * (a3 a s + a1 a s) / 12582912 : ℕ) : ℤ), ?_⟩
    rw [pos3, ang_mod, two_mul (a3 a s + a1 a s), ang_add, ang_add]
    push_cast
    ring
  have hg := gw_per w
  have G1 := corner_one h hg td p i hz 0 (a3 a s) s.B3 (a2 a s) s.B2 0 j 0 hB3 hB2 k2 t1
  have G2 := corner_one h hg td p i hz (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 s.e2 j l2 hB1 hB3 k3 t2
  have G3 := corner_one h hg td p i hz (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 s.e3 j l3 hB2 hB1 k1 t3
  have N1 := norm_cornerG'_le h hg 0 (a3 a s) s.B3 (a2 a s) s.B2 j 0 hB3 hB2 k2 t1
  have N2 := norm_cornerG'_le h hg (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 j l2 hB1 hB3 k3 t2
  have N3 := norm_cornerG'_le h hg (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 j l3 hB2 hB1 k1 t3
  have E1 := ed_one h w p hp R (ed 0 p i) t 0 _ o1 (hd 0 he0) j 0 t1
  have E2 := ed_one h w p hp R (ed s.e2 p i) t (pos2 a s) _ o2 (hd s.e2 he2) j l2 t2
  have E3 := ed_one h w p hp R (ed s.e3 p i) t (pos3 a s) _ o3 (hd s.e3 he3) j l3 t3
  rw [← hε] at E1 E2 E3
  have hX := Xint_cut h td ed (cornerOf P.con 0 (a3 a s) s.B3 (a2 a s) s.B2 0) (cornerOf P.con (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 s.e2)
    (cornerOf P.con (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 s.e3) p i j
  rw [← corners_eq] at hX
  have hP := pos_one h hT w p hp σ hσ x y
  rw [← hτ] at hP
  have key := waveErr (norm_E w _).le hP G1 G2 G3 N1 N2 N3 (norm_E w _).le (norm_E w _).le (norm_E w _).le E1 E2 E3 hX
  refine key.trans (le_of_eq ?_)
  unfold allQ allB
  ring
end Round
open Round
theorem roundStage : RoundStage := by
  intro P Ws td ed ct sn EE eT gs a offs s h hW hC _ hT hEE hEE2 heT heT2 hgs _ hnode hs ho hd σ x y j hσ _
  obtain ⟨hlen, hwp⟩ := hW
  have htt : (1024 : ℝ) ≤ P.tt := by exact_mod_cast h.tt_lo
  have htt0 : (0 : ℝ) < P.tt := by linarith
  have hsx : (0 : ℝ) < 2 ^ P.sx := by positivity
  have hsu : (0 : ℝ) < 2 ^ P.su := by positivity
  set ε : ℝ := √2 * (1 / 2 ^ P.se + EE / 2 ^ P.su) with hε
  set τ : ℝ := √2 * (eT / P.tt) * (2 + √2 * (eT / P.tt)) with hτ
  have hν : ∀ ν : ℕ, ∑ z ∈ pairs Ws, ‖nv P (gw (waveAt Ws z.1 z.2)) ν‖ ≤ gs := by
    intro ν
    have h1 := hnode ν
    rw [flat_sum hlen] at h1
    exact h1
  have hcard : ((pairs Ws).card : ℝ) = (Ws.flatten.length : ℝ) := by
    have h1 := flat_sum hlen (fun _ : WaveCoef => (1 : ℝ))
    rw [List.map_const', List.sum_replicate, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h1
    exact h1.symm
  have hV : (Vint (wavesOf Ws) ct sn (Xint P td ed (corners P.con a s)) σ x y j : ℝ) / (2 ^ P.sx * (P.tt : ℝ) ^ 2) =
      ∑ z ∈ pairs Ws, (cz (ct ((waveAt Ws z.1 z.2).q.natAbs * y), (Wave.sg ⟨(waveAt Ws z.1 z.2).q.natAbs, decide (0 ≤ (waveAt Ws z.1 z.2).q)⟩) *
          sn ((waveAt Ws z.1 z.2).q.natAbs * y)) / ((P.tt : ℝ) : ℂ) * (cz (ct (z.1 * x), σ * sn (z.1 * x)) / ((P.tt : ℝ) : ℂ)) *
            (cz (Xint P td ed (corners P.con a s) z.1 z.2 j) / ((2 ^ P.sx : ℝ) : ℂ))).re := by
    rw [Vint_re, pairs, Finset.sum_sigma, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [wavesOf_num, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wavesOf_at]
    rw [← Complex.div_ofReal_re]
    congr 1
    push_cast
    field_simp
  have hR : Vreal P Ws a s σ x y j = ∑ z ∈ pairs Ws, ((waveAt Ws z.1 z.2).E ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)) *
      cornerX' (waveAt Ws z.1 z.2) (lag4 P.nn (gw (waveAt Ws z.1 z.2))) (2 * π * j / P.n) (circR (π / 6 + ang a)) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2)
        (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) (fine P s.B1) (fine P s.B2) (fine P s.B3)).re := by
    rw [pairs, Finset.sum_sigma]
    rfl
  rw [hV, hR, ← Finset.sum_sub_distrib]
  have hone : ∀ z ∈ pairs Ws, |(cz (ct ((waveAt Ws z.1 z.2).q.natAbs * y), (Wave.sg ⟨(waveAt Ws z.1 z.2).q.natAbs, decide (0 ≤ (waveAt Ws z.1 z.2).q)⟩) *
          sn ((waveAt Ws z.1 z.2).q.natAbs * y)) / ((P.tt : ℝ) : ℂ) * (cz (ct (z.1 * x), σ * sn (z.1 * x)) / ((P.tt : ℝ) : ℂ)) *
            (cz (Xint P td ed (corners P.con a s) z.1 z.2 j) / ((2 ^ P.sx : ℝ) : ℂ))).re -
        ((waveAt Ws z.1 z.2).E ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)) *
      cornerX' (waveAt Ws z.1 z.2) (lag4 P.nn (gw (waveAt Ws z.1 z.2))) (2 * π * j / P.n) (circR (π / 6 + ang a)) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2)
        (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) (fine P s.B1) (fine P s.B2) (fine P s.B3)).re| ≤
      (1 + τ) * (√2 * (1 / 2) * (1 / 2 ^ P.sx) + (1 + ε) * (3 * (√2 * 5.6 * (1 / 2 ^ P.sm))) / 2) +
        (1 + τ) * (1 + ε) / 2 * (1 / 2 ^ P.sw) * allQ P a s j (gw (waveAt Ws z.1 z.2)) + ((1 + τ) * ε + τ) / 2 * allB P a s j (gw (waveAt Ws z.1 z.2)) := by
    intro z hzm
    obtain ⟨p, i⟩ := z
    rw [pairs, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hzm
    obtain ⟨hp5, hi⟩ := hzm
    simp only at hp5 hi ⊢
    have hw := (hwp p hp5).2 _ (waveAt_mem hi)
    have hzz : ∀ r < P.mm, ∀ j < P.n, ‖cz (td r p i j) - ((2 ^ P.sm : ℝ) : ℂ) * nv P (gw (waveAt Ws p i)) (r + P.mm * j)‖ ≤ √2 := by
      intro r hr j' hj'
      obtain ⟨c1, c2⟩ := hC r hr p hp5 i hi j' hj'
      have h1 := cz_err (d := td r p i j') (c := nv P (gw (waveAt Ws p i)) (r + P.mm * j')) c1 c2
      rwa [mul_one] at h1
    have hdd : ∀ en < offs.length, ∀ j < P.n,
        |((ed en p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase (circR (π / 6 + ang a)) (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p
          ⟨(waveAt Ws p i).q.natAbs, decide (0 ≤ (waveAt Ws p i).q)⟩)| ≤ 1 + 2 ^ P.se * (EE / 2 ^ P.su) ∧
        |((ed en p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase (circR (π / 6 + ang a)) (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p
          ⟨(waveAt Ws p i).q.natAbs, decide (0 ≤ (waveAt Ws p i).q)⟩)| ≤ 1 + 2 ^ P.se * (EE / 2 ^ P.su) := by
      intro en hen j' hj'
      have h1 := hd en hen p hp5 i (by rw [wavesOf_num]; exact hi) j' hj'
      rwa [wavesOf_at] at h1
    have h1 := oneWave h (waveAt Ws p i) p i hw.1 td ed ct sn hzz hT hs ho (circR (π / 6 + ang a)) hdd σ hσ x y j hε hτ
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h1
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hone).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hcard]
  have hQ : ∑ z ∈ pairs Ws, allQ P a s j (gw (waveAt Ws z.1 z.2)) ≤ 72 * gs := by
    simp only [allQ, Finset.sum_add_distrib]
    have q1 := cornQ_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hν 0 (a3 a s) s.B3 (a2 a s) s.B2 j
    have q2 := cornQ_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hν (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 j
    have q3 := cornQ_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hν (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 j
    linarith
  have hB : ∑ z ∈ pairs Ws, allB P a s j (gw (waveAt Ws z.1 z.2)) ≤ 15 * gs := by
    simp only [allB, Finset.sum_add_distrib]
    have q1 := cornB_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hgs hν 0 (a3 a s) s.B3 (a2 a s) s.B2 j
    have q2 := cornB_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hgs hν (pos2 a s) (a1 a s) s.B1 (a3 a s) s.B3 j
    have q3 := cornB_sum (pairs Ws) P (fun z => gw (waveAt Ws z.1 z.2)) hgs hν (pos3 a s) (a2 a s) s.B2 (a1 a s) s.B1 j
    linarith
  have u0 : 0 ≤ eT / P.tt := by positivity
  have u1 : eT / P.tt ≤ 1 / 1000 := by
    rw [div_le_iff₀ htt0]
    linarith
  have v0 : 0 ≤ EE / 2 ^ P.su := by positivity
  have v1 : EE / 2 ^ P.su ≤ 1 / 1000 := by
    rw [div_le_iff₀ hsu]
    linarith
  have hse : (256 : ℝ) ≤ 2 ^ P.se := by
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ P.se := pow_le_pow_right₀ (by norm_num) h.se_lo
  have w1 : (1 : ℝ) / 2 ^ P.se ≤ 1 / 256 := one_div_le_one_div_of_le (by norm_num) hse
  have w0 : (0 : ℝ) ≤ 1 / 2 ^ P.se := by positivity
  have hE0 : 0 ≤ 1 / 2 ^ P.se + EE / 2 ^ P.su := by linarith
  have hE1 : 1 / 2 ^ P.se + EE / 2 ^ P.su ≤ 5 / 1000 := by linarith
  have num := errNum (K := (Ws.flatten.length : ℝ)) (S := 1 / 2 ^ P.sm) (W := 1 / 2 ^ P.sw) (V := 1 / 2 ^ P.sx) (Nat.cast_nonneg _) hgs (by positivity)
    (by positivity) (by positivity) hE0 hE1 u0 u1 hε hτ
  have ε0 : 0 ≤ ε := by
    rw [hε]
    positivity
  have τ0 : 0 ≤ τ := by
    rw [hτ]
    positivity
  have m1 := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ (1 + τ) * (1 + ε) / 2 * (1 / 2 ^ P.sw))
  have m2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ ((1 + τ) * ε + τ) / 2)
  refine (add_le_add (add_le_add le_rfl m1) m2).trans (num.trans (le_of_eq ?_))
  unfold ErrBound
  ring
end
end E99Hoop.PairCert
end

section -- E99Hoop.Sound.BoundsNode
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound.Bounds
noncomputable section
set_option maxRecDepth 100000 in
def CS (a : ℝ) (u : CI) (r : ℕ) : Prop := Ap (Real.cos a) u.re r 1 ∧ Ap (Real.sin a) u.im r 1
set_option maxRecDepth 100000 in
theorem abs_cos_one (a : ℝ) : |Real.cos a| ≤ ((1 : ℕ) : ℝ) := by simpa using Real.abs_cos_le_one a
set_option maxRecDepth 100000 in
theorem abs_sin_one (a : ℝ) : |Real.sin a| ≤ ((1 : ℕ) : ℝ) := by simpa using Real.abs_sin_le_one a
set_option maxRecDepth 100000 in
theorem CS.weaken {a : ℝ} {u : CI} {r : ℕ} (h : CS a u r) (r' : ℕ) (hr : r ≤ r') : CS a u r' :=
  ⟨h.1.weaken' r' 1 hr le_rfl, h.2.weaken' r' 1 hr le_rfl⟩
set_option maxRecDepth 100000 in
theorem CS.congr {a b : ℝ} {u : CI} {r : ℕ} (h : CS a u r) (hab : a = b) : CS b u r := hab ▸ h
set_option maxRecDepth 100000 in
theorem CS.mul {a b : ℝ} {u v : CI} {r s : ℕ} (h : CS a u r) (k : CS b v s) (hr : r ≤ 2 ^ 40) (hs : s ≤ 2 ^ 40) :
    CS (a + b) (CI.mul u v) (2 * (r + s) + 6) := by
  have h0 : r * s / 2 ^ 80 ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
    calc r * s ≤ 2 ^ 40 * 2 ^ 40 := Nat.mul_le_mul hr hs
      _ ≤ _ := by norm_num
  constructor
  · refine Ap.weaken (r := (1 * s + 1 * r + r * s / 2 ^ 80 + 2) + (1 * s + 1 * r + r * s / 2 ^ 80 + 2)) (A := 1 * 1 + 1 * 1) ?_ _ (by omega)
      (abs_cos_one _)
    rw [Real.cos_add]
    exact (h.1.mul k.1).sub (h.2.mul k.2)
  · refine Ap.weaken (r := (1 * s + 1 * r + r * s / 2 ^ 80 + 2) + (1 * s + 1 * r + r * s / 2 ^ 80 + 2)) (A := 1 * 1 + 1 * 1) ?_ _ (by omega)
      (abs_sin_one _)
    rw [Real.sin_add, add_comm]
    exact (h.1.mul k.2).add (h.2.mul k.1)
set_option maxRecDepth 100000 in
theorem CS.one : CS 0 CI.one 0 := by
  constructor
  · rw [Real.cos_zero]
    exact Ap.exact _ _ _ (by norm_num [CI.one]) (by simp)
  · rw [Real.sin_zero]
    exact Ap.exact _ _ _ (by norm_num [CI.one]) (by simp)
set_option maxRecDepth 100000 in
theorem CS.conj {a : ℝ} {u : CI} {r : ℕ} (h : CS a u r) : CS (-a) u.conj r := by
  constructor
  · rw [Real.cos_neg]; exact h.1
  · rw [Real.sin_neg]; exact h.2.neg
set_option maxRecDepth 100000 in
theorem powL_ap {a : ℝ} {u : CI} (h : CS a u 13580) (n : ℕ) (hn : n ≤ 4) : CS ((n : ℝ) * a) ((powL u).getD n CI.one) 217310 := by
  have h2 := (h.mul h (by norm_num) (by norm_num)).weaken 54326 (by norm_num)
  have h3 := (h.mul h2 (by norm_num) (by norm_num)).weaken 135818 (by norm_num)
  have h4 := (h2.mul h2 (by norm_num) (by norm_num)).weaken 217310 (by norm_num)
  interval_cases n
  · exact (CS.one.weaken 217310 (by norm_num)).congr (by simp)
  · exact (h.weaken 217310 (by norm_num)).congr (by simp)
  · exact (h2.weaken 217310 (by norm_num)).congr (by push_cast; ring)
  · exact (h3.weaken 217310 (by norm_num)).congr (by push_cast; ring)
  · exact h4.congr (by push_cast; ring)
set_option maxRecDepth 100000 in
theorem pick_ap {a : ℝ} {u : CI} (h : CS a u 13580) (p : ℤ) (hp : p.natAbs ≤ 4) : CS ((p : ℝ) * a) (pick (powL u) p) 217310 := by
  rcases p with n | n
  · exact (powL_ap h n (by simpa using hp)).congr (by simp)
  · exact (powL_ap h (n + 1) (by simpa using hp)).conj.congr (by push_cast; ring)
set_option maxRecDepth 100000 in
theorem PI_ap : Ap π PI 6050 4 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor
  · rw [abs_le, PI]
    push_cast
    constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  · rw [abs_of_pos Real.pi_pos]
    push_cast
    linarith [Real.pi_le_four]
set_option maxRecDepth 100000 in
theorem IS_ap : Ap (1 / √3) IS 1 1 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : (1 / √3 * 2 ^ 80) ^ 2 * 3 = 2 ^ 160 := by
    rw [mul_pow, div_pow, hs]
    norm_num
  have hp : 0 < 1 / √3 * 2 ^ 80 := by positivity
  constructor
  · generalize 1 / √3 * 2 ^ 80 = x at *
    rw [abs_le, IS]
    push_cast
    constructor
    · by_contra hc
      push Not at hc
      have h5 : x ≤ 697973647384795113131131 := by linarith
      have h6 : x ^ 2 ≤ 697973647384795113131131 ^ 2 := pow_le_pow_left₀ hp.le h5 2
      norm_num at h6 e
      linarith
    · by_contra hc
      push Not at hc
      have h5 : 697973647384795113131133 ≤ x := by linarith
      have h6 : (697973647384795113131133 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) h5 2
      norm_num at h6 e
      linarith
  · rw [abs_of_pos (by positivity), div_le_iff₀ h3]
    push_cast
    nlinarith
set_option maxRecDepth 100000 in
theorem pi_div_sqrt : π * (1 / √3) ≤ 1819 / 1000 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h1 : 17320 / 10000 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 := Real.pi_lt_d4
  rw [mul_one_div, div_le_iff₀ h3]
  nlinarith
set_option maxRecDepth 100000 in
def aU (t : ℝ) : ℝ := π * Real.cos t - π * (1 / √3) * Real.sin t
set_option maxRecDepth 100000 in
def aV (t : ℝ) : ℝ := 2 * (π * (1 / √3) * Real.sin t)
set_option maxRecDepth 100000 in
theorem abs_aU (t : ℝ) : |aU t| ≤ 39 / 10 := by
  have hs : (1 / √3) ^ 2 = 1 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h1 := Real.sin_sq_add_cos_sq t
  have h2 : (Real.cos t - 1 / √3 * Real.sin t) ^ 2 ≤ 4 / 3 := by
    have h3 : (1 / √3 * Real.sin t) ^ 2 * 3 = Real.sin t ^ 2 := by rw [mul_pow, hs]; ring
    nlinarith [sq_nonneg (Real.cos t + 3 * (1 / √3 * Real.sin t))]
  have h4 : |Real.cos t - 1 / √3 * Real.sin t| ≤ 12 / 10 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  rw [aU, show π * Real.cos t - π * (1 / √3) * Real.sin t = π * (Real.cos t - 1 / √3 * Real.sin t) by ring, abs_mul, abs_of_pos Real.pi_pos]
  have h5 := Real.pi_lt_d2
  have h6 := Real.pi_pos
  calc π * |Real.cos t - 1 / √3 * Real.sin t| ≤ 3.15 * (12 / 10) := mul_le_mul h5.le h4 (abs_nonneg _) (by norm_num)
    _ ≤ 39 / 10 := by norm_num
set_option maxRecDepth 100000 in
theorem abs_aV (t : ℝ) : |aV t| ≤ 39 / 10 := by
  have h0 : 0 ≤ π * (1 / √3) := by positivity
  rw [aV, abs_mul, abs_mul, abs_of_nonneg h0, abs_two]
  have h1 := Real.abs_sin_le_one t
  have h2 := pi_div_sqrt
  have h3 := abs_nonneg (Real.sin t)
  nlinarith
structure NodeAp (N : Node) (t : ℝ) : Prop where
  A : Ap (π * Real.cos t) N.A 6892 4
  B : Ap (π * (1 / √3) * Real.sin t) N.B 6478 2
  A' : Ap (π * Real.sin t) N.A' 6892 4
  B' : Ap (π * (1 / √3) * Real.cos t) N.B' 6478 2
  U : ∀ p : ℤ, p.natAbs ≤ 4 → CS ((p : ℝ) * aU t) (pick N.U p) 217310
  V : ∀ p : ℤ, p.natAbs ≤ 4 → CS ((p : ℝ) * aV t) (pick N.V p) 217310
  z3 : CS (3 * t) N.z3 2118
  z6 : CS (6 * t) N.z6 8478
  z12 : CS (12 * t) N.z12 33918
  z18 : CS (18 * t) N.z18 84798
set_option maxRecDepth 100000 in
theorem mkNode_ap (T : ℤ) (hT : |(T : ℝ) / 2 ^ 20| ≤ 39 / 10) : NodeAp (mkNode T) ((T : ℝ) / 2 ^ 20) := by
  set t : ℝ := (T : ℝ) / 2 ^ 20 with ht
  have h0 : Ap t (T * 1152921504606846976) 0 4 := Ap.exact _ _ _ (by rw [ht]; push_cast; ring) (hT.trans (by norm_num))
  have z1 : CS t (expI (T * 1152921504606846976)) 210 := expI_ap h0 hT (by norm_num)
  have z2 := (z1.mul z1 (by norm_num) (by norm_num)).weaken 846 (by norm_num)
  have z3 := ((z1.mul z2 (by norm_num) (by norm_num)).weaken 2118 (by norm_num)).congr (show _ = 3 * t by ring)
  have z6 := ((z3.mul z3 (by norm_num) (by norm_num)).weaken 8478 (by norm_num)).congr (show _ = 6 * t by ring)
  have z12 := ((z6.mul z6 (by norm_num) (by norm_num)).weaken 33918 (by norm_num)).congr (show _ = 12 * t by ring)
  have z18 := ((z6.mul z12 (by norm_num) (by norm_num)).weaken 84798 (by norm_num)).congr (show _ = 18 * t by ring)
  have PS : Ap (π * (1 / √3)) (mu PI IS) 6056 2 := (PI_ap.mul IS_ap).weaken 6056 (by norm_num) (by
    rw [abs_of_nonneg (by positivity)]
    push_cast
    linarith [pi_div_sqrt])
  have A := (PI_ap.mul z1.1).weaken' 6892 4 (by norm_num) (by norm_num)
  have B := (PS.mul z1.2).weaken' 6478 2 (by norm_num) (by norm_num)
  have A' := (PI_ap.mul z1.2).weaken' 6892 4 (by norm_num) (by norm_num)
  have B' := (PS.mul z1.1).weaken' 6478 2 (by norm_num) (by norm_num)
  have U : CS (aU t) (expI (mu PI (expI (T * 1152921504606846976)).re - mu (mu PI IS) (expI (T * 1152921504606846976)).im)) 13580 :=
    expI_ap (A.sub B) (abs_aU t) (by norm_num)
  have V : CS (aV t) (expI (2 * mu (mu PI IS) (expI (T * 1152921504606846976)).im)) 13580 := by
    have h := (B.imul 2 2 (by norm_num)).congr (show _ = aV t by rw [aV]; push_cast; ring)
    exact CS.weaken (expI_ap h (abs_aV t) (by norm_num)) 13580 (by norm_num)
  exact ⟨A, B, A', B', fun p hp => pick_ap U p hp, fun p hp => pick_ap V p hp, z3, z6, z12, z18⟩
end
end E99Hoop.Sound.Bounds
end

section -- E99Hoop.Cert.Groups
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert
noncomputable section
theorem changed_conjNeg (w : WaveCoef) : changed w.conjNeg = (changed w).conjNeg := by
  refine IntWave.waveCoef_ext rfl rfl ?_ rfl (fun j => ?_) fun j => ?_ <;>
  · simp only [changed, WaveCoef.conjNeg, Int.natAbs_neg, map_div₀, Complex.conj_ofReal]
    ring
theorem changed_cn (r : IntWave) : changed r.cn.toCoef = (changed r.toCoef).conjNeg := by rw [IntWave.toCoef_cn, changed_conjNeg]
theorem phi_changed_cn (r : IntWave) (p q : R2d) : (changed r.cn.toCoef).phi p q = (changed r.toCoef).phi p q := by
  rw [changed_cn, WaveCoef.phi_conjNeg]
theorem iter_conjNeg (w : WaveCoef) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (Sound.wt w.conjNeg) t = (starRingEnd ℂ) (iteratedDeriv j (Sound.wt w) t) := by
  induction j generalizing t with
  | zero =>
    rw [iteratedDeriv_zero, iteratedDeriv_zero]
    exact w.W_conjNeg (e t)
  | succ j ih =>
    have h : HasDerivAt (fun x : ℝ => (starRingEnd ℂ) (iteratedDeriv j (Sound.wt w) x)) ((starRingEnd ℂ) (iteratedDeriv (j + 1) (Sound.wt w) t)) t :=
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (Sound.hasDerivAt_wt w j t))
    rw [iteratedDeriv_succ, show iteratedDeriv j (Sound.wt w.conjNeg) = fun x : ℝ => (starRingEnd ℂ) (iteratedDeriv j (Sound.wt w) x) from funext ih]
    exact h.deriv
def dTerm (j i : ℕ) (t : ℝ) (w : WaveCoef) : ℝ := (π * ‖w.k‖) ^ i * ‖iteratedDeriv j (Sound.wt w) t‖
theorem derivSum_dTerm (ws : List WaveCoef) (j i : ℕ) (t : ℝ) : derivSum ws j i t = (ws.map (dTerm j i t)).sum := rfl
theorem dTerm_conjNeg (j i : ℕ) (t : ℝ) (w : WaveCoef) : dTerm j i t w.conjNeg = dTerm j i t w := by
  rw [dTerm, dTerm, WaveCoef.k_conjNeg, norm_neg, iter_conjNeg, RCLike.norm_conj]
def GroupPerm (T : List IntWave) : Prop := (groupsI T).flatten.Perm (T.map normI)
theorem groupsW_flatten (T : List IntWave) : (groupsW T).flatten = (groupsI T).flatten.map fun r : IntWave => changed r.toCoef := by
  rw [groupsW, List.map_flatten]
theorem sum_groupsW {T : List IntWave} (hT : GroupPerm T) (F : WaveCoef → ℝ) (hF : ∀ w : WaveCoef, F w.conjNeg = F w) :
    ((groupsW T).flatten.map F).sum = (((T.map IntWave.toCoef).map changed).map F).sum := by
  rw [groupsW_flatten, List.map_map, (hT.map _).sum_eq, List.map_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, normI]
  split
  · rw [changed_cn, hF]
  · rfl
theorem groupPhi_of_perm {T : List IntWave} (hT : GroupPerm T) : GroupPhi T := by
  funext p q
  exact sum_groupsW hT (fun w : WaveCoef => w.phi p q) fun w => w.phi_conjNeg p q
theorem derivSum_groupsW {T : List IntWave} (hT : GroupPerm T) (j i : ℕ) (t : ℝ) :
    derivSum (groupsW T).flatten j i t = derivSum ((T.map IntWave.toCoef).map changed) j i t := by
  rw [derivSum_dTerm, derivSum_dTerm]
  exact sum_groupsW hT (dTerm j i t) (dTerm_conjNeg j i t)
theorem kerB_ge {n : ℕ} (hn : n ≤ 4) : 96 / 100 ≤ kerB n := by
  have h : ∀ n ≤ 4, 96 * ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum ≤
      100 * ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum := by decide +kernel
  have h0 : 0 < ((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum := by decide +kernel
  have h1 : (96 : ℝ) * ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum : ℤ) : ℝ) ≤
      100 * ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum : ℤ) : ℝ) := by exact_mod_cast h n hn
  have h2 : (0 : ℝ) < ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum : ℤ) : ℝ) := by exact_mod_cast h0
  rw [kerB, le_div_iff₀ h2]
  linarith
theorem derivSum_changed_le (ws : List WaveCoef) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (j i : ℕ) (t : ℝ) :
    derivSum (ws.map changed) j i t ≤ 1.1 * derivSum ws j i t := by
  rw [Sound.derivSum_eq, Sound.derivSum_eq, List.map_map, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun w hw => ?_
  have hp := kerB_ge (hws w hw).1
  have hq := kerB_ge (hws w hw).2
  have hpq : 1 / 1.1 ≤ kerB w.p.natAbs * kerB w.q.natAbs :=
    le_trans (by norm_num) (mul_le_mul hp hq (by norm_num) (by linarith) : (96 / 100 : ℝ) * (96 / 100) ≤ _)
  have h0 : 0 < kerB w.p.natAbs * kerB w.q.natAbs := lt_of_lt_of_le (by norm_num) hpq
  simp only [Function.comp_apply, Sound.k_changed, Sound.iteratedDeriv_wt_changed]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, mul_left_comm]
  have hpi := Real.pi_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ h0]
  have h1 := mul_le_mul_of_nonneg_left hpq (by positivity : 0 ≤ 1.1 * ‖iteratedDeriv j (Sound.wt w) t‖)
  have h2 : 1.1 * ‖iteratedDeriv j (Sound.wt w) t‖ * (1 / 1.1) = ‖iteratedDeriv j (Sound.wt w) t‖ := by ring
  linarith
theorem chBounds_of_perm {T : List IntWave} (hT : GroupPerm T) (hs : ∀ w ∈ T.map IntWave.toCoef, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) {C : StepConst}
    (h : StepBounds (T.map IntWave.toCoef) C) : ChBounds (groupsW T).flatten C (1.1 * C.a10 + C.c01) := by
  have k := derivSum_groupsW hT
  constructor
  · exact fun t => (k 4 0 t).le.trans (h.k40 t)
  · exact fun t => (k 3 1 t).le.trans (h.k31 t)
  · exact fun t => (k 2 2 t).le.trans (h.k22 t)
  · exact fun t => (k 2 1 t).le.trans (h.k21 t)
  · exact fun t => (k 1 3 t).le.trans (h.k13 t)
  · exact fun t => (k 1 2 t).le.trans (h.k12 t)
  · exact fun t => (k 1 1 t).le.trans (h.k11 t)
  · exact fun t => (k 0 4 t).le.trans (h.k04 t)
  · exact fun t => (k 0 3 t).le.trans (h.k03 t)
  · exact fun t => (k 0 2 t).le.trans (h.k02 t)
  · exact fun t => (k 0 1 t).le.trans (h.k01 t)
  · intro t
    rw [k, k]
    refine add_le_add ((derivSum_changed_le _ hs 1 0 t).trans ?_) (h.k01 t)
    exact mul_le_mul_of_nonneg_left (h.h10 t) (by norm_num)
theorem groups_perm_R : GroupPerm tableR := by
  unfold GroupPerm
  decide +kernel
theorem groups_perm_A : GroupPerm tableA := by
  unfold GroupPerm
  decide +kernel
theorem groupPhi_R : GroupPhi tableR := groupPhi_of_perm groups_perm_R
theorem groupPhi_A : GroupPhi tableA := groupPhi_of_perm groups_perm_A
theorem chBounds_R {C : StepConst} (h : StepBounds (tableR.map IntWave.toCoef) C) : ChBounds (groupsW tableR).flatten C (1.1 * C.a10 + C.c01) :=
  chBounds_of_perm groups_perm_R small_R h
theorem chBounds_A {C : StepConst} (h : StepBounds (tableA.map IntWave.toCoef) C) : ChBounds (groupsW tableA).flatten C (1.1 * C.a10 + C.c01) :=
  chBounds_of_perm groups_perm_A small_A h
theorem groupsW_getD (T : List IntWave) (p : ℕ) : (groupsW T).getD p [] = ((groupsI T).getD p []).map fun r : IntWave => changed r.toCoef := by
  rw [groupsW]
  exact List.getD_map (groupsI T) [] (fun g : List IntWave => g.map fun r : IntWave => changed r.toCoef)
theorem wavesOK_of {T : List IntWave} (h : ∀ p < 5, ((groupsI T).getD p []).length ≤ 9 ∧ ∀ r ∈ (groupsI T).getD p [], r.p = (p : ℤ) ∧ r.q.natAbs ≤ 4) :
    WavesOK (groupsW T) := by
  refine ⟨by simp [groupsW, groupsI], fun p hp => ?_⟩
  rw [groupsW_getD, List.length_map]
  refine ⟨(h p hp).1, fun w hw => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact (h p hp).2 r hr
theorem wavesOK_R : WavesOK (groupsW tableR) := wavesOK_of (by decide +kernel)
theorem wavesOK_A : WavesOK (groupsW tableA) := wavesOK_of (by decide +kernel)
theorem wavesOf_groupsW (T : List IntWave) : wavesOf (groupsW T) =
    ((groupsI T).map fun g : List IntWave => g.map fun r : IntWave => (r.q.natAbs, decide (0 ≤ r.q))).map fun g : List (ℕ × Bool) =>
      g.map fun x : ℕ × Bool => (⟨x.1, x.2⟩ : Wave) := by
  simp only [wavesOf, groupsW, List.map_map]
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply, List.map_map]
  rfl
theorem wavesOf_R : wavesOf (groupsW tableR) =
    [[⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩], [⟨0, true⟩, ⟨1, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨2, false⟩, ⟨3, true⟩], [⟨1, true⟩, ⟨0, true⟩, ⟨2, true⟩, ⟨1, false⟩, ⟨3, true⟩, ⟨2, false⟩, ⟨4, true⟩], [⟨1, true⟩, ⟨2, true⟩, ⟨0, true⟩, ⟨3, true⟩], [⟨2, true⟩]] := by
  have h : ((groupsI tableR).map fun g : List IntWave => g.map fun r : IntWave => (r.q.natAbs, decide (0 ≤ r.q))) =
      [[(1, true), (2, true), (3, true)], [(0, true), (1, true), (1, false), (2, true), (2, false), (3, true)], [(1, true), (0, true), (2, true), (1, false), (3, true), (2, false), (4, true)], [(1, true), (2, true), (0, true), (3, true)], [(2, true)]] := by decide +kernel
  rw [wavesOf_groupsW, h]
  rfl
theorem wavesOf_A : wavesOf (groupsW tableA) =
    [[⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩], [⟨1, true⟩, ⟨0, true⟩, ⟨2, true⟩, ⟨1, false⟩, ⟨3, true⟩, ⟨2, false⟩], [⟨1, true⟩, ⟨2, true⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨1, false⟩, ⟨4, true⟩, ⟨2, false⟩], [⟨2, true⟩, ⟨1, true⟩, ⟨3, true⟩, ⟨0, true⟩], [⟨2, true⟩]] := by
  have h : ((groupsI tableA).map fun g : List IntWave => g.map fun r : IntWave => (r.q.natAbs, decide (0 ≤ r.q))) =
      [[(1, true), (2, true), (3, true)], [(1, true), (0, true), (2, true), (1, false), (3, true), (2, false)], [(1, true), (2, true), (0, true), (3, true), (1, false), (4, true), (2, false)], [(2, true), (1, true), (3, true), (0, true)], [(2, true)]] := by decide +kernel
  rw [wavesOf_groupsW, h]
  rfl
end
end E99Hoop.PairCert
end

section -- E99Hoop.Sound.Arc
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound
noncomputable section
theorem continuous_e' : Continuous e := (contDiff_e (n := 0)).continuous
theorem continuous_stepU (ws : List WaveCoef) : Continuous fun x : ℝ × R2d => stepU ws x.1 x.2 := by
  induction ws with
  | nil => simpa [stepU] using continuous_const
  | cons w ws ih =>
    have h1 : Continuous fun x : ℝ × R2d => (wt w x.1 * w.E x.2).re := by
      refine Complex.continuous_re.comp (((contDiff_wt w (n := 0)).continuous.comp continuous_fst).mul ?_)
      refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
      exact continuous_const.mul ((continuous_const : Continuous fun _ : ℝ × R2d => w.k).inner (𝕜 := ℝ) continuous_snd)
    have h2 : Continuous fun x : ℝ × R2d => (wt w x.1 * w.E x.2).re + stepU ws x.1 x.2 := h1.add ih
    simpa only [stepU, List.map_cons, List.sum_cons, wt] using h2
theorem continuous_sideVal (ws : List WaveCoef) : Continuous fun x : R2d × ℝ × ℝ => sideVal ws x.1 x.2.1 x.2.2 := by
  have hs := continuous_stepU ws
  have hm : Continuous fun x : R2d × ℝ × ℝ => x.1 := continuous_fst
  have ht : Continuous fun x : R2d × ℝ × ℝ => x.2.1 := continuous_fst.comp continuous_snd
  have hB : Continuous fun x : R2d × ℝ × ℝ => x.2.2 := continuous_snd.comp continuous_snd
  have hp : Continuous fun x : R2d × ℝ × ℝ => (1 / 2 : ℝ) • e (x.2.1 + x.2.2) := (continuous_e'.comp (ht.add hB)).const_smul (1 / 2 : ℝ)
  have hn : Continuous fun x : R2d × ℝ × ℝ => (1 / 2 : ℝ) • e (x.2.1 - x.2.2) := (continuous_e'.comp (ht.sub hB)).const_smul (1 / 2 : ℝ)
  exact ((((hs.comp ((ht.add hB).prodMk (hm.sub hn))).add (hs.comp ((ht.add hB).prodMk (hm.add hn)))).add
    (hs.comp ((ht.sub hB).prodMk (hm.sub hp)))).add (hs.comp ((ht.sub hB).prodMk (hm.add hp)))).div_const 2
theorem arccos_path {I : Set ℝ} {c c1 c2 : ℝ → ℝ} (hc : Path2 I c c1 c2) (h : ∀ s ∈ I, |c s| < 1) :
    Path2 I (fun s : ℝ => Real.arccos (c s)) (fun s : ℝ => -(c1 s / √(1 - c s ^ 2)))
      (fun s : ℝ => -((c2 s + c s * (c1 s ^ 2 / (1 - c s ^ 2))) / √(1 - c s ^ 2))) := by
  have hpos : ∀ s ∈ I, 0 < 1 - c s ^ 2 := fun s hs => by
    have := (sq_lt_one_iff_abs_lt_one (c s)).2 (h s hs)
    linarith
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have h1 := abs_lt.1 (h s hs)
    have h2 := (Real.hasDerivAt_arccos (by linarith : c s ≠ -1) (by linarith : c s ≠ 1)).comp s (hc.d1 s hs)
    refine h2.congr_deriv ?_
    ring
  · have h0 := hpos s hs
    have hr : 0 < √(1 - c s ^ 2) := Real.sqrt_pos.2 h0
    have h1 : HasDerivAt (fun x : ℝ => 1 - c x ^ 2) (-(2 * c s * c1 s)) s := by
      refine (((hc.d1 s hs).pow 2).const_sub 1).congr_deriv ?_
      simp
    have h2 := ((hc.d2 s hs).div (h1.sqrt h0.ne') hr.ne').neg
    refine h2.congr_deriv ?_
    have h3 : √(1 - c s ^ 2) ^ 2 = 1 - c s ^ 2 := Real.sq_sqrt h0.le
    generalize √(1 - c s ^ 2) = r at *
    rw [← h3]
    field_simp
    ring
end
end E99Hoop.Sound
end

section -- E99Hoop.Sound.CoverBase
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound.Tree_
noncomputable section
theorem ang_add (m n : ℕ) : ang (m + n) = ang m + ang n := by
  simp only [ang]
  push_cast
  ring
theorem ang_mul (k n : ℕ) : ang (k * n) = k * ang n := by
  simp only [ang]
  push_cast
  ring
theorem ang_zero : ang 0 = 0 := by simp [ang]
theorem ang_nonneg (n : ℕ) : 0 ≤ ang n := by
  have := Real.pi_pos
  rw [ang]
  positivity
theorem ang_mono {m n : ℕ} (h : m ≤ n) : ang m ≤ ang n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ang_add]
  linarith [ang_nonneg k]
theorem ang_pos {n : ℕ} (h : 0 < n) : 0 < ang n := by
  have := Real.pi_pos
  have h1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h
  rw [ang]
  positivity
theorem ang_lt {m n : ℕ} (h : m < n) : ang m < ang n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [add_assoc, ang_add]
  linarith [ang_pos (Nat.succ_pos k)]
theorem ang_sub {m n : ℕ} (h : m ≤ n) : ang (n - m) = ang n - ang m := by
  have h1 := ang_add (n - m) m
  rw [Nat.sub_add_cancel h] at h1
  linarith
theorem ang_full : ang (2 ^ 20) = π / 6 := by
  rw [ang]
  norm_num
theorem circR_nonneg {α : ℝ} (h0 : π / 6 ≤ α) (h1 : α ≤ π / 3) : 0 ≤ circR α ∧ circR α ≤ 1 := by
  have hpi := Real.pi_pos
  have h2 : 1 / 2 ≤ Real.sin α := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h0
  rw [circR]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by linarith)]
  linarith
theorem s0_nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) : 0 ≤ C.s0 ∧ 0 ≤ C.l0 ∧ 0 ≤ C.g2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := StepBounds.nonneg hC
  have h6 : 0 ≤ C.s0 := by
    rw [StepConst.s0]
    positivity
  refine ⟨h6, ?_, ?_⟩
  · rw [StepConst.l0]
    positivity
  · rw [StepConst.g2]
    positivity
theorem boundB_nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ boundB C R := by
  obtain ⟨-, -, -, h4, h5⟩ := StepBounds.nonneg hC
  obtain ⟨h6, -, -⟩ := s0_nonneg hC
  have h7 : (0 : ℝ) ≤ if R < 1 then 2 * max 0 (C.l0 / √(1 - R ^ 2) - (2 * C.s0 - 4 * C.a11)) else 0 := by
    split_ifs
    · exact mul_nonneg (by norm_num) (le_max_left _ _)
    · exact le_rfl
  rw [boundB]
  have h8 : 0 ≤ 8 * C.s0 := by positivity
  have h9 : 0 ≤ 8 * C.a02 * R ^ 2 := by positivity
  have h10 : 0 ≤ 8 * C.a01 * R := by positivity
  linarith
theorem boundTip_nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) : 0 ≤ boundTip C := by
  obtain ⟨-, -, h3, h4, h5⟩ := StepBounds.nonneg hC
  obtain ⟨h6, h7, h8⟩ := s0_nonneg hC
  rw [boundTip]
  positivity
theorem sideCost_nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) {c H K c' H' K' : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hK : 0 ≤ K) : 0 ≤ sideCost C c H K c' H' K' := by
  obtain ⟨-, -, h3, h4, h5⟩ := StepBounds.nonneg hC
  obtain ⟨h6, h7, -⟩ := s0_nonneg hC
  have h8 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have h9 : 0 ≤ H ^ 2 / (1 - c ^ 2) := by positivity
  simp only [sideCost]
  positivity
theorem longCost_nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hF : FourBounds ws C) {c P Q : ℝ} (hc : 0 ≤ c)
    (hQ : 0 ≤ Q) : 0 ≤ longCost C c P Q := by
  obtain ⟨-, h7, h8⟩ := s0_nonneg hC
  have h9 : 0 ≤ C.g4 := by
    rw [StepConst.g4]
    exact mul_nonneg (by norm_num) (d4_nonneg hF (by norm_num))
  have near : 0 ≤ 0.36 * (C.g4 + C.g2) * P ^ 2 + 1.03 * C.g2 * Q := by positivity
  simp only [longCost]
  split_ifs with h
  · have h10 : 0 ≤ 1 - c ^ 2 := by nlinarith
    exact le_min near (by positivity)
  · exact near
theorem boundA_nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hF : FourBounds ws C) {α₀ α₁ u v s₀ s₁ : ℝ}
    (h0 : π / 6 ≤ α₀) (h1 : α₀ < α₁) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s₀) (hss : s₀ ≤ s₁) (hau : α₀ + u < π / 2) (hav : α₀ + v < π / 2)
    (h3 : 3 * α₁ + s₁ ≤ π) : 0 ≤ boundA C α₀ α₁ u v s₀ s₁ := by
  have hpi := Real.pi_pos
  obtain ⟨hR, hR1⟩ := circR_nonneg h0 (by linarith)
  have cα : 0 ≤ Real.cos α₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have su : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu (by linarith)
  have sv : 0 ≤ Real.sin v := Real.sin_nonneg_of_nonneg_of_le_pi hv (by linarith)
  have sau : 0 ≤ Real.sin (α₀ + u) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sav : 0 ≤ Real.sin (α₀ + v) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sm : 0 ≤ Real.sin (min s₁ (π / 2)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (le_min (by linarith) (by linarith)) ((min_le_right _ _).trans (by linarith))
  have s2 : 0 ≤ Real.sin (2 * α₀ + s₀) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have c1 : 0 ≤ circR α₀ * Real.sin (α₀ + u) := mul_nonneg hR sau
  have c2 : 0 ≤ circR α₀ * Real.sin (α₀ + v) := mul_nonneg hR sav
  have c11 : circR α₀ * Real.sin (α₀ + u) ≤ 1 := mul_le_one₀ hR1 sau (Real.sin_le_one _)
  have c21 : circR α₀ * Real.sin (α₀ + v) ≤ 1 := mul_le_one₀ hR1 sav (Real.sin_le_one _)
  have K1 : 0 ≤ 8 * circR α₀ ^ 3 * Real.cos α₀ * Real.sin u := by positivity
  have K2 : 0 ≤ 8 * circR α₀ ^ 3 * Real.cos α₀ * Real.sin v := by positivity
  have H1 : 0 ≤ 2 * circR α₀ ^ 2 * Real.sin u := by positivity
  have H2 : 0 ≤ 2 * circR α₀ ^ 2 * Real.sin v := by positivity
  have c3 : 0 ≤ circR α₀ * (if 2 * α₀ + s₀ ≤ π / 2 ∧ π / 2 ≤ 2 * α₀ + s₁ then 1 else
      max (Real.sin (2 * α₀ + s₀)) (Real.sin (2 * α₀ + s₁))) := by
    refine mul_nonneg hR ?_
    split_ifs
    · exact zero_le_one
    · exact s2.trans (le_max_left _ _)
  have hQ : 0 ≤ max (Real.cos (α₀ + s₀)) (4 * circR α₀ ^ 3 * (1 + Real.cos α₀ ^ 2) * Real.sin (min s₁ (π / 2)) - Real.cos (α₁ + s₁)) := by
    rcases le_total (α₀ + s₀) (π / 2) with h | h
    · exact (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h⟩).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have h4 : Real.cos (α₁ + s₁) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      have h5 : 0 ≤ 4 * circR α₀ ^ 3 * (1 + Real.cos α₀ ^ 2) * Real.sin (min s₁ (π / 2)) := by positivity
      linarith
  have hm : 0 ≤ max 0 (-Real.cos (2 * α₁ + s₁)) := le_max_left _ _
  simp only [boundA]
  refine add_nonneg (add_nonneg (add_nonneg (longCost_nonneg hC hF c3 hQ) (sideCost_nonneg hC c1 c11 K1)) (sideCost_nonneg hC c2 c21 K2)) ?_
  refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (mul_nonneg (by norm_num) ?_) hm)
  · exact add_nonneg (add_nonneg (mul_nonneg K1 c2) (mul_nonneg (mul_nonneg (by norm_num) H1) H2)) (mul_nonneg c1 K2)
  · exact add_nonneg (mul_nonneg H1 c2) (mul_nonneg c1 H2)
def Ends (m m₀ m₁ L : ℝ) : Prop := (m + L ≤ m₀ ∧ m + L ≤ m₁) ∨ (m ≤ m₀ ∧ m + 4 * L ≤ m₁)
theorem Ends.le {m m₀ m₁ L M p q x : ℝ} (h : Ends m m₀ m₁ L) (hpq : p < q) (h0 : p ≤ x) (h1 : x ≤ q) (hM : 0 ≤ M)
    (hL : (q - p) ^ 2 / 8 * M ≤ L) : m ≤ ((q - x) * m₀ + (x - p) * m₁) / (q - p) - M * ((x - p) * (q - x)) / 2 := by
  have hw : 0 < q - p := by linarith
  have a0 : 0 ≤ x - p := by linarith
  have a1 : 0 ≤ q - x := by linarith
  rw [le_sub_iff_add_le, le_div_iff₀ hw]
  rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · have e1 := mul_le_mul_of_nonneg_left h2 a1
    have e2 := mul_le_mul_of_nonneg_left h3 a0
    have e3 : M * ((x - p) * (q - x)) / 2 ≤ L := by
      refine le_trans ?_ hL
      nlinarith [mul_nonneg hM (sq_nonneg ((x - p) - (q - x)))]
    have e4 := mul_le_mul_of_nonneg_right e3 hw.le
    nlinarith
  · have e1 := mul_le_mul_of_nonneg_left h2 a1
    have e2 := mul_le_mul_of_nonneg_left h3 a0
    have e3 := mul_le_mul_of_nonneg_left hL (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) a0)
    have e4 : M * ((x - p) * (q - x)) / 2 * (q - p) ≤ 4 * (x - p) * ((q - p) ^ 2 / 8 * M) := by
      have e5 : 0 ≤ M * (x - p) * (q - p) * (x - p) := by positivity
      nlinarith
    nlinarith
def RClaim (Φ : R2d → R2d → ℝ) (x y z m : ℝ) : Prop := Claim Φ (π / 6 + x) (π / 6 + x + y) (π / 6 + x + z) m
theorem RClaim.mono {Φ : R2d → R2d → ℝ} {x y z m m' : ℝ} (h : RClaim Φ x y z m) (hm : m' ≤ m) : RClaim Φ x y z m' :=
  E99Hoop.PairCert.Claim.mono h hm
theorem lineU {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hB : LineBLemma ws C) {x y₀ y₁ y z m m₀ m₁ L : ℝ} (hx : 0 ≤ x)
    (hy₀ : 0 ≤ y₀) (hyy : y₀ < y₁) (hz : 0 ≤ z) (hsum : 3 * x + y₁ + z ≤ π / 2) (hL : (y₁ - y₀) ^ 2 / 8 * boundB C (circR (π / 6 + x)) ≤ L)
    (he : Ends m m₀ m₁ L) (c0 : RClaim (tablePhi ws) x y₀ z m₀) (c1 : RClaim (tablePhi ws) x y₁ z m₁) (h0 : y₀ ≤ y) (h1 : y ≤ y₁) :
    RClaim (tablePhi ws) x y z m := by
  have hpi := Real.pi_pos
  have h := hB (π / 6 + x) (π / 6 + x + z) (π / 6 + x + y₀) (π / 6 + x + y₁) m₀ m₁ (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) c0 c1 (π / 6 + x + y) (by linarith) (by linarith)
  refine E99Hoop.PairCert.Claim.mono h ?_
  refine he.le (by linarith) (by linarith) (by linarith) (boundB_nonneg hC (circR_nonneg (by linarith) (by linarith)).1) ?_
  rw [show π / 6 + x + y₁ - (π / 6 + x + y₀) = y₁ - y₀ by ring]
  exact hL
theorem lineV {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hB : LineBLemma ws C) {x y z₀ z₁ z m m₀ m₁ L : ℝ} (hx : 0 ≤ x)
    (hz₀ : 0 ≤ z₀) (hzz : z₀ < z₁) (hy : 0 ≤ y) (hsum : 3 * x + y + z₁ ≤ π / 2) (hL : (z₁ - z₀) ^ 2 / 8 * boundB C (circR (π / 6 + x)) ≤ L)
    (he : Ends m m₀ m₁ L) (c0 : RClaim (tablePhi ws) x y z₀ m₀) (c1 : RClaim (tablePhi ws) x y z₁ m₁) (h0 : z₀ ≤ z) (h1 : z ≤ z₁) :
    RClaim (tablePhi ws) x y z m := by
  have hpi := Real.pi_pos
  have turn : ∀ ζ μ : ℝ, RClaim (tablePhi ws) x y ζ μ →
      Claim (tablePhi ws) (π / 6 + x) (π - (π / 6 + x + y) - (π / 6 + x + ζ)) (π / 6 + x + y) μ := by
    intro ζ μ hc
    have h2 := (E99Hoop.PairCert.Claim.rot (E99Hoop.PairCert.Claim.rot hc))
    rwa [show π - (π / 6 + x + ζ) - (π - (π / 6 + x + y) - (π / 6 + x + ζ)) = π / 6 + x + y by ring] at h2
  have h := hB (π / 6 + x) (π / 6 + x + y) (π - (π / 6 + x + y) - (π / 6 + x + z₁)) (π - (π / 6 + x + y) - (π / 6 + x + z₀)) m₁ m₀ (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (turn _ _ c1) (turn _ _ c0) (π - (π / 6 + x + y) - (π / 6 + x + z)) (by linarith)
    (by linarith)
  have h2 := E99Hoop.PairCert.Claim.rot h
  rw [show π - (π - (π / 6 + x + y) - (π / 6 + x + z)) - (π / 6 + x + y) = π / 6 + x + z by ring] at h2
  refine E99Hoop.PairCert.Claim.mono h2 ?_
  have h3 := he.le hzz h0 h1 (boundB_nonneg hC (circR_nonneg (by linarith : π / 6 ≤ π / 6 + x) (by linarith)).1) hL
  refine h3.trans (le_of_eq ?_)
  rw [show π - (π / 6 + x + y) - (π / 6 + x + z₀) - (π - (π / 6 + x + y) - (π / 6 + x + z₁)) = z₁ - z₀ by ring]
  ring
theorem face {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hB : LineBLemma ws C) {x y₀ y₁ y z₀ z₁ z : ℝ}
    {m n₀ n₁ m₀₀ m₁₀ m₀₁ m₁₁ LU LV : ℝ} (hx : 0 ≤ x) (hy₀ : 0 ≤ y₀) (hyy : y₀ < y₁) (hz₀ : 0 ≤ z₀) (hzz : z₀ < z₁)
    (hsum : 3 * x + y₁ + z₁ ≤ π / 2) (hLU : (y₁ - y₀) ^ 2 / 8 * boundB C (circR (π / 6 + x)) ≤ LU)
    (hLV : (z₁ - z₀) ^ 2 / 8 * boundB C (circR (π / 6 + x)) ≤ LV) (e0 : Ends n₀ m₀₀ m₁₀ LU) (e1 : Ends n₁ m₀₁ m₁₁ LU) (e : Ends m n₀ n₁ LV)
    (c00 : RClaim (tablePhi ws) x y₀ z₀ m₀₀) (c10 : RClaim (tablePhi ws) x y₁ z₀ m₁₀) (c01 : RClaim (tablePhi ws) x y₀ z₁ m₀₁)
    (c11 : RClaim (tablePhi ws) x y₁ z₁ m₁₁) (hy0 : y₀ ≤ y) (hy1 : y ≤ y₁) (hz0 : z₀ ≤ z) (hz1 : z ≤ z₁) : RClaim (tablePhi ws) x y z m :=
  lineV hC hB hx hz₀ hzz (hy₀.trans hy0) (by linarith) hLV e
    (lineU hC hB hx hy₀ hyy hz₀ (by linarith) hLU e0 c00 c10 hy0 hy1)
    (lineU hC hB hx hy₀ hyy (hz₀.trans hzz.le) hsum hLU e1 c01 c11 hy0 hy1) hz0 hz1
end
end E99Hoop.Sound.Tree_
end
