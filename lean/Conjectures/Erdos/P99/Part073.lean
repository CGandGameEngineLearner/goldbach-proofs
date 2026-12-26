import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part004
import Conjectures.Erdos.P99.Part034
import Conjectures.Erdos.P99.Part059
import Conjectures.Erdos.P99.Part068
import Conjectures.Erdos.P99.Part069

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

section -- E99Hoop.Slim.W3.ZeroCov
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.W3
noncomputable section
inductive ZT where
  | o : ZT
  | t : ZT
  | r (k : ℕ) : ZT
  | q (k w : ℕ) : ZT
  | u (x : ℕ) (a b : ZT) : ZT
  | v (x : ℕ) (a b : ZT) : ZT
def fromX (t : Tiny) (W u₀ u₁ v₀ v₁ : ℕ) : ℚ :=
  let c : ℚ := (t.xa : ℚ) / ((W : ℚ) * (t.xv : ℚ))
  inX t ((u₀ : ℚ) * c) ((u₁ : ℚ) * c) ((v₀ : ℚ) * c) ((v₁ : ℚ) * c)
def fromZ (t : Tiny) (V x₀ x₁ y₀ y₁ : ℕ) : ℚ :=
  let c : ℚ := (t.xv : ℚ) / ((V : ℚ) * (t.xa : ℚ))
  inZ t ((y₀ : ℚ) / (V : ℚ)) ((y₁ : ℚ) / (V : ℚ)) ((x₀ : ℚ) * c) ((x₁ : ℚ) * c)
def meetX (t : Tiny) (W u₁ v₁ : ℕ) : Bool := decide (t.xa < W) && decide (u₁ * t.xa ≤ W * t.xv) && decide (v₁ * t.xa ≤ W * t.xv)
def coneT (K : K3 ℚ) (S : Cov_.RT) (t : Tiny) (W₀ W : ℕ) : ZT → ℕ → ℕ → ℕ → ℕ → Bool
  | .o, u₀, _, _, v₁ => decide (v₁ < u₀)
  | .t, u₀, u₁, v₀, v₁ => halfZ W W u₀ u₁ v₀ v₁ && meetX t W u₁ v₁ && decide (t.xa ≤ W₀) &&
      decide (4 * lossZ K ((t.xa : ℚ) / (W : ℚ)) W W u₀ u₁ v₀ v₁ * ((t.xa : ℚ) / (W : ℚ)) ≤ fromX t W u₀ u₁ v₀ v₁)
  | .r k, u₀, u₁, v₀, v₁ => halfZ W W u₀ u₁ v₀ v₁ && meetX t W u₁ v₁ && decide (t.xa ≤ W₀) &&
      decide (((k : ℚ) / 64) ^ 2 * lossZ K ((t.xa : ℚ) / (W : ℚ)) W W u₀ u₁ v₀ v₁ * ((t.xa : ℚ) / (W : ℚ)) ≤ fromX t W u₀ u₁ v₀ v₁) &&
      Cov_.hasT S W u₀ u₁ v₀ v₁ (upN ((2 - (k : ℚ) / 64) ^ 2 * lossZ K ((t.xa : ℚ) / (W : ℚ)) W W u₀ u₁ v₀ v₁ * 2 ^ 60))
  | .q k w, u₀, u₁, v₀, v₁ => halfZ W W u₀ u₁ v₀ v₁ && decide (0 < w) && decide (w < W) && decide (w ≤ W₀) &&
      Cov_.hasT S w (u₀ * w / W) (cdN (u₁ * w) W) (v₀ * w / W) (cdN (v₁ * w) W)
        (upN (((k : ℚ) / 64) ^ 2 * lossZ K ((w : ℚ) / (W : ℚ)) W W u₀ u₁ v₀ v₁ * ((w : ℚ) / (W : ℚ)) * 2 ^ 60)) &&
      Cov_.hasT S W u₀ u₁ v₀ v₁ (upN ((2 - (k : ℚ) / 64) ^ 2 * lossZ K ((w : ℚ) / (W : ℚ)) W W u₀ u₁ v₀ v₁ * 2 ^ 60))
  | .u x a b, u₀, u₁, v₀, v₁ => coneT K S t W₀ W a u₀ x v₀ v₁ && coneT K S t W₀ W b x u₁ v₀ v₁
  | .v x a b, u₀, u₁, v₀, v₁ => coneT K S t W₀ W a u₀ u₁ v₀ x && coneT K S t W₀ W b u₀ u₁ x v₁
def wallT (K : K3 ℚ) (t : Tiny) (V : ℕ) : ZT → ℕ → ℕ → ℕ → ℕ → Bool
  | .o, _, _, _, _ => false
  | .t, x₀, x₁, y₀, y₁ => halfZ x₀ x₁ y₀ y₁ V V && decide (t.xv < V) && decide (y₁ ≤ V) && decide (x₁ * t.xv ≤ V * t.xa) &&
      decide (4 * lossZ K ((t.xv : ℚ) / (V : ℚ)) x₀ x₁ y₀ y₁ V V * ((t.xv : ℚ) / (V : ℚ)) ≤ fromZ t V x₀ x₁ y₀ y₁)
  | .r _, _, _, _, _ => false
  | .q _ _, _, _, _, _ => false
  | .u x a b, x₀, x₁, y₀, y₁ => wallT K t V a x₀ x y₀ y₁ && wallT K t V b x x₁ y₀ y₁
  | .v x a b, x₀, x₁, y₀, y₁ => wallT K t V a x₀ x₁ y₀ x && wallT K t V b x₀ x₁ x y₁
def RaysX (Φ : R2d → R2d → ℝ) (s₀ : ℝ) (W VV u₀ u₁ v₀ v₁ : ℕ) : Prop := ∀ Y Z : ℝ, ang u₀ ≤ Y → Y ≤ ang u₁ → ang v₀ ≤ Z → Z ≤ ang v₁ → 0 ≤ Y → Y ≤ Z →
  Z ≤ ang VV → ∀ s : ℝ, s₀ ≤ s → s ≤ 1 → Tree_.RClaim Φ (ang W * s) (Y * s) (Z * s) 0
def RaysZ (Φ : R2d → R2d → ℝ) (s₀ : ℝ) (V x₀ x₁ y₀ y₁ : ℕ) : Prop := ∀ X Y : ℝ, ang x₀ ≤ X → X ≤ ang x₁ → ang y₀ ≤ Y → Y ≤ ang y₁ → 0 ≤ X → 0 ≤ Y → X * s₀ ≤ X →
  (∀ m : ℝ, m = 0 → Tree_.RClaim Φ X Y (ang V) m) → ∀ s : ℝ, s₀ ≤ s → s ≤ 1 → Tree_.RClaim Φ (X * s) (Y * s) (ang V * s) 0
section
variable {ws : List WaveCoef} {C : StepConst} {K : K3 ℚ} {S : Cov_.RT} {t : Tiny}
theorem ratio {a b : ℕ} (ha : 0 < a) (hab : a < b) : (0 : ℚ) < (a : ℚ) / (b : ℚ) ∧ (a : ℚ) / (b : ℚ) < 1 ∧ (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) ∧
    ang b * ((a : ℝ) / (b : ℝ)) = ang a ∧ (0 : ℝ) < (a : ℝ) / (b : ℝ) := by
  have h1 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have h2 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast ha.trans hab
  have h3 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast ha.trans hab
  have h4 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  refine ⟨div_pos h1 h2, (div_lt_one h2).2 (by exact_mod_cast hab), by push_cast; rfl, ?_, div_pos h4 h3⟩
  rw [ang_eq b, ang_eq a]
  field_simp
theorem fromX_ok (hC : StepBounds ws C) (ht : t.Ok ws C) {W u₀ u₁ v₀ v₁ : ℕ} (hm : meetX t W u₁ v₁ = true) {Y Z : ℝ} (y0 : ang u₀ ≤ Y) (y1 : Y ≤ ang u₁)
    (z0 : ang v₀ ≤ Z) (z1 : Z ≤ ang v₁) : Tree_.RClaim (tablePhi ws) (ang W * ((t.xa : ℝ) / (W : ℝ))) (Y * ((t.xa : ℝ) / (W : ℝ))) (Z * ((t.xa : ℝ) / (W : ℝ)))
      ((fromX t W u₀ u₁ v₀ v₁ : ℚ) : ℝ) := by
  simp only [meetX, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨h1, h2⟩, h3⟩ := hm
  obtain ⟨-, -, -, e, l0⟩ := ratio ht.xa h1
  have hW : (0 : ℝ) < (W : ℝ) := by exact_mod_cast ht.xa.trans h1
  have hv : (0 : ℝ) < (t.xv : ℝ) := by exact_mod_cast ht.xv
  have h2' : (u₁ : ℝ) * (t.xa : ℝ) ≤ (W : ℝ) * (t.xv : ℝ) := by exact_mod_cast h2
  have h3' : (v₁ : ℝ) * (t.xa : ℝ) ≤ (W : ℝ) * (t.xv : ℝ) := by exact_mod_cast h3
  have key : ∀ n : ℕ, (((n : ℚ) * ((t.xa : ℚ) / ((W : ℚ) * (t.xv : ℚ))) : ℚ) : ℝ) * ang t.xv = ang n * ((t.xa : ℝ) / (W : ℝ)) := fun n => by
    rw [ang_eq t.xv, ang_eq n]
    push_cast
    field_simp
  have top : ∀ n : ℕ, (n : ℝ) * (t.xa : ℝ) ≤ (W : ℝ) * (t.xv : ℝ) → ang n * ((t.xa : ℝ) / (W : ℝ)) ≤ ang t.xv := fun n hn => by
    rw [ang_eq t.xv, ang_eq n, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ang1_pos.le
    rw [← mul_div_assoc, div_le_iff₀ hW]
    linarith
  rw [e, fromX]
  exact inX_ok hC ht (mul_nonneg ((Tree_.ang_nonneg _).trans y0) l0.le) ((mul_le_mul_of_nonneg_right y1 l0.le).trans (top _ h2'))
    (mul_nonneg ((Tree_.ang_nonneg _).trans z0) l0.le) ((mul_le_mul_of_nonneg_right z1 l0.le).trans (top _ h3'))
    (by rw [key]; exact mul_le_mul_of_nonneg_right y0 l0.le) (by rw [key]; exact mul_le_mul_of_nonneg_right y1 l0.le)
    (by rw [key]; exact mul_le_mul_of_nonneg_right z0 l0.le) (by rw [key]; exact mul_le_mul_of_nonneg_right z1 l0.le)
theorem fromZ_ok (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (ht : t.Ok ws C) {V x₀ x₁ y₀ y₁ : ℕ} (h1 : t.xv < V)
    (h2 : y₁ ≤ V) (h3 : x₁ * t.xv ≤ V * t.xa) {X Y : ℝ} (x0 : ang x₀ ≤ X) (x1 : X ≤ ang x₁) (y0 : ang y₀ ≤ Y) (y1 : Y ≤ ang y₁) :
    Tree_.RClaim (tablePhi ws) (X * ((t.xv : ℝ) / (V : ℝ))) (Y * ((t.xv : ℝ) / (V : ℝ))) (ang V * ((t.xv : ℝ) / (V : ℝ)))
      ((fromZ t V x₀ x₁ y₀ y₁ : ℚ) : ℝ) := by
  obtain ⟨-, -, -, e, l0⟩ := ratio ht.xv h1
  have hV : (0 : ℝ) < (V : ℝ) := by exact_mod_cast ht.xv.trans h1
  have ha : (0 : ℝ) < (t.xa : ℝ) := by exact_mod_cast ht.xa
  have h2' : (y₁ : ℝ) ≤ (V : ℝ) := by exact_mod_cast h2
  have h3' : (x₁ : ℝ) * (t.xv : ℝ) ≤ (V : ℝ) * (t.xa : ℝ) := by exact_mod_cast h3
  have k1 : ∀ n : ℕ, (((n : ℚ) / (V : ℚ) : ℚ) : ℝ) * ang t.xv = ang n * ((t.xv : ℝ) / (V : ℝ)) := fun n => by
    rw [ang_eq t.xv, ang_eq n]
    push_cast
    field_simp
  have k2 : ∀ n : ℕ, (((n : ℚ) * ((t.xv : ℚ) / ((V : ℚ) * (t.xa : ℚ))) : ℚ) : ℝ) * ang t.xa = ang n * ((t.xv : ℝ) / (V : ℝ)) := fun n => by
    rw [ang_eq t.xa, ang_eq n]
    push_cast
    field_simp
  have m1 : ang y₁ * ((t.xv : ℝ) / (V : ℝ)) ≤ ang t.xv := by
    rw [ang_eq t.xv, ang_eq y₁, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ang1_pos.le
    rw [← mul_div_assoc, div_le_iff₀ hV]
    nlinarith [Nat.cast_nonneg (α := ℝ) t.xv]
  have m2 : ang x₁ * ((t.xv : ℝ) / (V : ℝ)) ≤ ang t.xa := by
    rw [ang_eq t.xa, ang_eq x₁, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ang1_pos.le
    rw [← mul_div_assoc, div_le_iff₀ hV]
    linarith
  rw [e, fromZ]
  exact inZ_ok hC hG hws ht (mul_nonneg ((Tree_.ang_nonneg _).trans y0) l0.le) ((mul_le_mul_of_nonneg_right y1 l0.le).trans m1)
    (mul_nonneg ((Tree_.ang_nonneg _).trans x0) l0.le) ((mul_le_mul_of_nonneg_right x1 l0.le).trans m2)
    (by rw [k1]; exact mul_le_mul_of_nonneg_right y0 l0.le) (by rw [k1]; exact mul_le_mul_of_nonneg_right y1 l0.le)
    (by rw [k2]; exact mul_le_mul_of_nonneg_right x0 l0.le) (by rw [k2]; exact mul_le_mul_of_nonneg_right x1 l0.le)
theorem ang_room {W V : ℕ} (h : 3 * W + 2 * V ≤ 3 * 2 ^ 20) : 3 * ang W + 2 * ang V ≤ π / 2 := by
  have h1 : 3 * (W : ℝ) + 2 * (V : ℝ) ≤ 3 * 2 ^ 20 := by exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_left h1 ang1_pos.le
  have h3 : ang 1 * (3 * 2 ^ 20) = π / 2 := by
    rw [ang]
    push_cast
    ring
  rw [ang_eq W, ang_eq V]
  linarith
theorem up60 (q : ℚ) : ((q : ℚ) : ℝ) ≤ ((upN (q * 2 ^ 60) : ℕ) : ℝ) / 2 ^ 60 := by
  have h1 := upN_ge (q * 2 ^ 60)
  push_cast at h1
  rwa [le_div_iff₀ (by positivity)]
theorem coneT_ok (hK : Three ws K.cast) (hC : StepBounds ws C) (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) (ht : t.Ok ws C) {W₀ W VV : ℕ}
    (hsum : 3 * W + 2 * VV ≤ 3 * 2 ^ 20) (hg : ∀ Y Z : ℝ, 0 ≤ Y → Y ≤ Z → Z ≤ ang VV → Tree_.RClaim (tablePhi ws) (ang W) Y Z 0) :
    ∀ (T : ZT) (u₀ u₁ v₀ v₁ : ℕ), coneT K S t W₀ W T u₀ u₁ v₀ v₁ = true → RaysX (tablePhi ws) ((W₀ : ℝ) / (W : ℝ)) W VV u₀ u₁ v₀ v₁
  | .o, u₀, u₁, v₀, v₁, h => by
    intro Y Z y0 y1 z0 z1 _ hyz
    simp only [coneT, decide_eq_true_eq] at h
    have := Tree_.ang_lt h
    linarith
  | .t, u₀, u₁, v₀, v₁, h => by
    intro Y Z y0 y1 z0 z1 hy hyz hz s s0 s1
    simp only [coneT, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have h2' := h2
    simp only [meetX, Bool.and_eq_true, decide_eq_true_eq] at h2'
    obtain ⟨l0, l1, el, -, -⟩ := ratio ht.xa h2'.1.1
    have hW : (0 : ℝ) < (W : ℝ) := by exact_mod_cast ht.xa.trans h2'.1.1
    have h3' : (t.xa : ℝ) ≤ (W₀ : ℝ) := by exact_mod_cast h3
    refine zero_num hK (κ := 2) h1 le_rfl le_rfl y0 y1 z0 z1 l0 l1 (m₀ := ((fromX t W u₀ u₁ v₀ v₁ : ℚ) : ℝ)) (m₁ := 0) ?_ ?_ ?_ (hg Y Z hy hyz hz) ?_ s1
    · exact q_le (le_trans (le_of_eq (by ring)) h4)
    · push_cast
      exact le_of_eq (by ring)
    · rw [el]
      exact fromX_ok hC ht h2 y0 y1 z0 z1
    · rw [el]
      exact le_trans (by gcongr) s0
  | .r k, u₀, u₁, v₀, v₁, h => by
    intro Y Z y0 y1 z0 z1 hy hyz hz s s0 s1
    simp only [coneT, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have h2' := h2
    simp only [meetX, Bool.and_eq_true, decide_eq_true_eq] at h2'
    obtain ⟨l0, l1, el, -, -⟩ := ratio ht.xa h2'.1.1
    have hW : (0 : ℝ) < (W : ℝ) := by exact_mod_cast ht.xa.trans h2'.1.1
    have h3' : (t.xa : ℝ) ≤ (W₀ : ℝ) := by exact_mod_cast h3
    have hs := ang_room hsum
    refine zero_num hK (κ := (k : ℚ) / 64) h1 le_rfl le_rfl y0 y1 z0 z1 l0 l1 (m₀ := ((fromX t W u₀ u₁ v₀ v₁ : ℚ) : ℝ)) (q_le h4) (up60 _) ?_
      (Cov_.hasT_ok hS h5 Y Z y0 y1 z0 z1 (by show 3 * ang W + Y + Z ≤ π / 2; linarith)) ?_ s1
    · rw [el]
      exact fromX_ok hC ht h2 y0 y1 z0 z1
    · rw [el]
      exact le_trans (by gcongr) s0
  | .q k w, u₀, u₁, v₀, v₁, h => by
    intro Y Z y0 y1 z0 z1 hy hyz hz s s0 s1
    simp only [coneT, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    obtain ⟨l0, l1, el, ew, l0'⟩ := ratio h2 h3
    have hW : (0 : ℝ) < (W : ℝ) := by exact_mod_cast h2.trans h3
    have h4' : (w : ℝ) ≤ (W₀ : ℝ) := by exact_mod_cast h4
    have hs := ang_room hsum
    have l1' : (w : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hW).2 (by exact_mod_cast h3.le)
    obtain ⟨j1, -⟩ := ang_scale (n := u₀) (w₀ := w) (h2.trans h3)
    obtain ⟨-, j2⟩ := ang_scale (n := u₁) (w₀ := w) (h2.trans h3)
    obtain ⟨j3, -⟩ := ang_scale (n := v₀) (w₀ := w) (h2.trans h3)
    obtain ⟨-, j4⟩ := ang_scale (n := v₁) (w₀ := w) (h2.trans h3)
    refine zero_num hK (κ := (k : ℚ) / 64) h1 le_rfl le_rfl y0 y1 z0 z1 l0 l1 (up60 _) (up60 _) ?_
      (Cov_.hasT_ok hS h6 Y Z y0 y1 z0 z1 (by show 3 * ang W + Y + Z ≤ π / 2; linarith)) ?_ s1
    · rw [el, ew]
      refine Cov_.hasT_ok hS h5 _ _ (j1.trans (mul_le_mul_of_nonneg_right y0 l0'.le)) ((mul_le_mul_of_nonneg_right y1 l0'.le).trans j2)
        (j3.trans (mul_le_mul_of_nonneg_right z0 l0'.le)) ((mul_le_mul_of_nonneg_right z1 l0'.le).trans j4) ?_
      show 3 * ang w + _ + _ ≤ π / 2
      have q1 : Y * ((w : ℝ) / (W : ℝ)) ≤ Y := mul_le_of_le_one_right hy l1'
      have q2 : Z * ((w : ℝ) / (W : ℝ)) ≤ Z := mul_le_of_le_one_right (hy.trans hyz) l1'
      have q3 := Tree_.ang_mono h3.le
      linarith
    · rw [el]
      exact le_trans (by gcongr) s0
  | .u x a b, u₀, u₁, v₀, v₁, h => by
    simp only [coneT, Bool.and_eq_true] at h
    intro Y Z y0 y1 z0 z1 hy hyz hz
    rcases le_total Y (ang x) with hx | hx
    · exact coneT_ok hK hC hS ht hsum hg a _ _ _ _ h.1 Y Z y0 hx z0 z1 hy hyz hz
    · exact coneT_ok hK hC hS ht hsum hg b _ _ _ _ h.2 Y Z hx y1 z0 z1 hy hyz hz
  | .v x a b, u₀, u₁, v₀, v₁, h => by
    simp only [coneT, Bool.and_eq_true] at h
    intro Y Z y0 y1 z0 z1 hy hyz hz
    rcases le_total Z (ang x) with hx | hx
    · exact coneT_ok hK hC hS ht hsum hg a _ _ _ _ h.1 Y Z y0 y1 z0 hx hy hyz hz
    · exact coneT_ok hK hC hS ht hsum hg b _ _ _ _ h.2 Y Z y0 y1 hx z1 hy hyz hz
theorem wallT_ok (hK : Three ws K.cast) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (ht : t.Ok ws C) {V : ℕ} :
    ∀ (T : ZT) (x₀ x₁ y₀ y₁ : ℕ), wallT K t V T x₀ x₁ y₀ y₁ = true → ∀ X Y : ℝ, ang x₀ ≤ X → X ≤ ang x₁ → ang y₀ ≤ Y → Y ≤ ang y₁ →
      Tree_.RClaim (tablePhi ws) X Y (ang V) 0 → ∀ s : ℝ, (t.xv : ℝ) / (V : ℝ) ≤ s → s ≤ 1 → Tree_.RClaim (tablePhi ws) (X * s) (Y * s) (ang V * s) 0
  | .o, _, _, _, _, h => by simp [wallT] at h
  | .r _, _, _, _, _, h => by simp [wallT] at h
  | .q _ _, _, _, _, _, h => by simp [wallT] at h
  | .t, x₀, x₁, y₀, y₁, h => by
    intro X Y i0 i1 j0 j1 hg s s0 s1
    simp only [wallT, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨l0, l1, el, -, -⟩ := ratio ht.xv h2
    refine zero_num hK (κ := 2) h1 i0 i1 j0 j1 le_rfl le_rfl l0 l1 (m₀ := ((fromZ t V x₀ x₁ y₀ y₁ : ℚ) : ℝ)) (m₁ := 0) ?_ ?_ ?_ hg ?_ s1
    · exact q_le (le_trans (le_of_eq (by ring)) h5)
    · push_cast
      exact le_of_eq (by ring)
    · rw [el]
      exact fromZ_ok hC hG hws ht h2 h3 h4 i0 i1 j0 j1
    · rwa [el]
  | .u x a b, x₀, x₁, y₀, y₁, h => by
    simp only [wallT, Bool.and_eq_true] at h
    intro X Y i0 i1 j0 j1 hg
    rcases le_total X (ang x) with hx | hx
    · exact wallT_ok hK hC hG hws ht a _ _ _ _ h.1 X Y i0 hx j0 j1 hg
    · exact wallT_ok hK hC hG hws ht b _ _ _ _ h.2 X Y hx i1 j0 j1 hg
  | .v x a b, x₀, x₁, y₀, y₁, h => by
    simp only [wallT, Bool.and_eq_true] at h
    intro X Y i0 i1 j0 j1 hg
    rcases le_total Y (ang x) with hx | hx
    · exact wallT_ok hK hC hG hws ht a _ _ _ _ h.1 X Y i0 i1 j0 hx hg
    · exact wallT_ok hK hC hG hws ht b _ _ _ _ h.2 X Y i0 i1 hx j1 hg
def coneB (K : K3 ℚ) (S : Cov_.RT) (t : Tiny) (W₀ W V' VV : ℕ) (T : ZT) : Bool :=
  decide (0 < W₀) && decide (3 * W + 2 * VV ≤ 3 * 2 ^ 20) && decide (V' * W ≤ VV * W₀) && coneT K S t W₀ W T 0 VV 0 VV
theorem cov_of_cone (hK : Three ws K.cast) (hC : StepBounds ws C) (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) (ht : t.Ok ws C) {W₀ W V' VV : ℕ} {T : ZT}
    (h : coneB K S t W₀ W V' VV T = true) (hg : ∀ Y Z : ℝ, 0 ≤ Y → Y ≤ Z → Z ≤ ang VV → Tree_.RClaim (tablePhi ws) (ang W) Y Z 0) :
    Cov (tablePhi ws) W₀ W 0 V' 0 V' := by
  simp only [coneB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have hr := coneT_ok hK hC hS ht h1 hg T _ _ _ _ h3
  intro x y z hm hx hy hyz _
  have x0 : ang W₀ ≤ x := Tree_.lower hx hm.x0
  have x1 : x ≤ ang W := hm.x1
  have z1 : z ≤ ang V' := hm.z1
  have a0 : ang 0 = 0 := by simp [ang]
  have w0 : 0 < ang W₀ := ang_eq W₀ ▸ mul_pos ang1_pos (by exact_mod_cast h0)
  have xp : 0 < x := w0.trans_le x0
  have hW : 0 < ang W := xp.trans_le x1
  have hWn : (0 : ℝ) < (W : ℝ) := by
    rw [ang_eq] at hW
    exact (mul_pos_iff_of_pos_left ang1_pos).1 hW
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = x / ang W := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; exact div_pos xp hW
  have s1 : s ≤ 1 := by rw [hs, div_le_one hW]; exact x1
  have ex : ang W * s = x := by rw [hs]; field_simp
  have ey : y / s * s = y := by field_simp
  have ez : z / s * s = z := by field_simp
  have sl : (W₀ : ℝ) / (W : ℝ) ≤ s := by
    rw [hs, div_le_div_iff₀ hWn hW, ang_eq W]
    have := mul_le_mul_of_nonneg_right x0 hWn.le
    rw [ang_eq W₀] at this
    linarith
  have zz : z / s ≤ ang VV := by
    rw [div_le_iff₀ s0]
    have h2' : (V' : ℝ) * (W : ℝ) ≤ (VV : ℝ) * (W₀ : ℝ) := by exact_mod_cast h2
    have k1 : ang V' * (W : ℝ) ≤ ang VV * (W₀ : ℝ) := by
      rw [ang_eq V', ang_eq VV, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2' ang1_pos.le
    have k2 : ang VV * ((W₀ : ℝ) / (W : ℝ)) ≤ ang VV * s := mul_le_mul_of_nonneg_left sl (Tree_.ang_nonneg _)
    refine z1.trans (le_trans ?_ k2)
    rw [← mul_div_assoc, le_div_iff₀ hWn]
    exact k1
  have hy' : 0 ≤ y / s := by positivity
  have hyz' : y / s ≤ z / s := by gcongr
  have := hr (y / s) (z / s) (by rw [a0]; exact hy') (hyz'.trans zz) (by rw [a0]; exact hy'.trans hyz') zz hy' hyz' zz s sl s1
  rwa [ex, ey, ez] at this
def cornerB (K : K3 ℚ) (S : Cov_.RT) (t : Tiny) (W V : ℕ) (T₁ T₂ : ZT) : Bool :=
  decide (t.xa < W) && decide (t.xv < V) && decide (W * t.xv = V * t.xa) && decide (W + V ≤ 2 ^ 20) && coneT K S t t.xa W T₁ 0 V 0 V && wallT K t V T₂ 0 W 0 V
theorem cov_of_corner (hK : Three ws K.cast) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4)
    (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) (ht : t.Ok ws C) {W V : ℕ} {T₁ T₂ : ZT} (h : cornerB K S t W V T₁ T₂ = true)
    (g1 : ∀ Y Z : ℝ, 0 ≤ Y → Y ≤ Z → Z ≤ ang V → Tree_.RClaim (tablePhi ws) (ang W) Y Z 0)
    (g2 : ∀ X Y : ℝ, 0 ≤ X → X ≤ ang W → 0 ≤ Y → Y ≤ ang V → Tree_.RClaim (tablePhi ws) X Y (ang V) 0) : Cov (tablePhi ws) 0 W 0 V 0 V := by
  simp only [cornerB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have a0 : ang 0 = 0 := by simp [ang]
  replace h4 : 3 * W + 2 * V ≤ 3 * 2 ^ 20 := by omega
  have hs := ang_room h4
  have hWn : (0 : ℝ) < (W : ℝ) := by exact_mod_cast ht.xa.trans h1
  have hVn : (0 : ℝ) < (V : ℝ) := by exact_mod_cast ht.xv.trans h2
  have h3' : (W : ℝ) * (t.xv : ℝ) = (V : ℝ) * (t.xa : ℝ) := by exact_mod_cast h3
  have pW : 0 < ang W := ang_eq W ▸ mul_pos ang1_pos hWn
  have pV : 0 < ang V := ang_eq V ▸ mul_pos ang1_pos hVn
  have r1 := coneT_ok hK hC hS ht h4 g1 T₁ _ _ _ _ h5
  have r2 := wallT_ok hK hC hG hws ht T₂ _ _ _ _ h6
  intro x y z hm hx hy hyz hzb
  have x1 : x ≤ ang W := hm.x1
  have z1 : z ≤ ang V := hm.z1
  have hz : 0 ≤ z := hy.trans hyz
  by_cases hin : x ≤ ang t.xa ∧ z ≤ ang t.xv
  · exact ht.cov x y z ⟨hin.1, hyz.trans hin.2, hin.2, .inl rfl, .inl rfl, .inl rfl⟩ hx hy hyz hzb
  have pr : ang t.xa * ang V = ang W * ang t.xv := by
    rw [ang_eq t.xa, ang_eq V, ang_eq W, ang_eq t.xv]
    linear_combination (-(ang 1) ^ 2) * h3'
  rcases le_total (z * ang W) (x * ang V) with hc | hc
  ·
    have xa : ang t.xa < x := by
      by_contra hn
      push_neg at hn
      refine hin ⟨hn, ?_⟩
      have k1 : z * ang W ≤ ang t.xv * ang W := by
        refine hc.trans (le_trans (mul_le_mul_of_nonneg_right hn pV.le) (le_of_eq ?_))
        rw [pr]
        ring
      exact le_of_mul_le_mul_right k1 pW
    have xp : 0 < x := (Tree_.ang_nonneg _).trans_lt xa
    obtain ⟨s, hs'⟩ : ∃ s : ℝ, s = x / ang W := ⟨_, rfl⟩
    have s0 : 0 < s := by rw [hs']; exact div_pos xp pW
    have s1 : s ≤ 1 := by rw [hs', div_le_one pW]; exact x1
    have ex : ang W * s = x := by rw [hs']; field_simp
    have ey : y / s * s = y := by field_simp
    have ez : z / s * s = z := by field_simp
    have sl : (t.xa : ℝ) / (W : ℝ) ≤ s := by
      rw [hs', div_le_div_iff₀ hWn pW, ang_eq W]
      have := mul_le_mul_of_nonneg_right xa.le hWn.le
      rw [ang_eq t.xa] at this
      linarith
    have zz : z / s ≤ ang V := by
      rw [div_le_iff₀ s0, hs', ← mul_div_assoc, le_div_iff₀ pW]
      linarith
    have hy' : 0 ≤ y / s := by positivity
    have hyz' : y / s ≤ z / s := by gcongr
    have := r1 (y / s) (z / s) (by rw [a0]; exact hy') (hyz'.trans zz) (by rw [a0]; exact hy'.trans hyz') zz hy' hyz' zz s sl s1
    rwa [ex, ey, ez] at this
  ·
    have za : ang t.xv < z := by
      by_contra hn
      push_neg at hn
      refine hin ⟨?_, hn⟩
      have k1 : x * ang V ≤ ang t.xa * ang V := by
        refine hc.trans (le_trans (mul_le_mul_of_nonneg_right hn pW.le) (le_of_eq ?_))
        rw [pr]
        ring
      exact le_of_mul_le_mul_right k1 pV
    have zp : 0 < z := (Tree_.ang_nonneg _).trans_lt za
    obtain ⟨s, hs'⟩ : ∃ s : ℝ, s = z / ang V := ⟨_, rfl⟩
    have s0 : 0 < s := by rw [hs']; exact div_pos zp pV
    have s1 : s ≤ 1 := by rw [hs', div_le_one pV]; exact z1
    have ez : ang V * s = z := by rw [hs']; field_simp
    have ey : y / s * s = y := by field_simp
    have ex : x / s * s = x := by field_simp
    have sl : (t.xv : ℝ) / (V : ℝ) ≤ s := by
      rw [hs', div_le_div_iff₀ hVn pV, ang_eq V]
      have := mul_le_mul_of_nonneg_right za.le hVn.le
      rw [ang_eq t.xv] at this
      linarith
    have xx : x / s ≤ ang W := by
      rw [div_le_iff₀ s0, hs', ← mul_div_assoc, le_div_iff₀ pV]
      linarith
    have yy : y / s ≤ ang V := by
      rw [div_le_iff₀ s0, ez]
      exact hyz
    have hy' : 0 ≤ y / s := by positivity
    have hx' : 0 ≤ x / s := by positivity
    have := r2 (x / s) (y / s) (by rw [a0]; exact hx') xx (by rw [a0]; exact hy') yy (g2 _ _ hx' xx hy' yy) s sl s1
    rwa [ex, ey, ez] at this
structure Strip where
  a₀ : ℕ
  a₁ : ℕ
  u₁ : ℕ
  v₀ : ℕ
  v₁ : ℕ
  k : ℕ
def Strip.B (KL : LConst) (S : Cov_.RT) (s : Strip) : Bool := Cov_.stripQ KL S s.k s.a₀ s.a₁ 0 s.u₁ s.v₀ s.v₁
def faceA (KL : LConst) (S : Cov_.RT) (W V : ℕ) : ℕ → List Strip → Bool
  | v, [] => decide (V ≤ v)
  | v, s :: l => s.B KL S && decide (s.a₀ < W) && decide (W ≤ s.a₁) && decide (s.v₀ ≤ v) && decide (min s.v₁ V ≤ s.u₁) && faceA KL S W V s.v₁ l
def faceV (KL : LConst) (S : Cov_.RT) (W V : ℕ) : ℕ → List Strip → Bool
  | x, [] => decide (W ≤ x)
  | x, s :: l => s.B KL S && decide (s.v₀ < V) && decide (V ≤ s.v₁) && decide (s.a₀ ≤ x) && decide (V ≤ s.u₁) && faceV KL S W V s.a₁ l
section faces
variable {KL : LConst} (hKL : KL.Is C) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4)
  (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S)
include hKL hC hG hws hS
theorem Strip.ok {s : Strip} (h : s.B KL S = true) : Cov (tablePhi ws) s.a₀ s.a₁ 0 s.u₁ s.v₀ s.v₁ :=
  Cov_.stripQ_ok hKL hC (StepBounds.four_self hC hws) (lineALemma hC hws hG) hS h
theorem faceA_ok {W V : ℕ} (hV : 0 < V) (hr : 3 * ang W + 3 * ang V ≤ π / 2) : ∀ (l : List Strip) (v : ℕ), faceA KL S W V v l = true → ∀ Y Z : ℝ, 0 ≤ Y → Y ≤ Z →
    Z ≤ ang V → (v = 0 ∨ ang v < Z) → Tree_.RClaim (tablePhi ws) (ang W) Y Z 0
  | [], v, h => by
    intro Y Z y0 yz zV hv
    simp only [faceA, decide_eq_true_eq] at h
    have hVv := Tree_.ang_mono h
    rcases hv with rfl | hv
    · omega
    · linarith
  | s :: l, v, h => by
    intro Y Z y0 yz zV hv
    simp only [faceA, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    rcases le_or_gt Z (ang s.v₁) with hz | hz
    · have hc := Strip.ok hKL hC hG hws hS h1
      refine hc (ang W) Y Z ⟨Tree_.ang_mono h3, yz.trans ?_, hz, .inr (Tree_.ang_lt h2), .inl rfl, ?_⟩ (Tree_.ang_nonneg _) y0 yz (by linarith)
      · rcases le_total s.v₁ V with hv1 | hv1
        · exact hz.trans (Tree_.ang_mono (by rwa [min_eq_left hv1] at h5))
        · exact zV.trans (Tree_.ang_mono (by rwa [min_eq_right hv1] at h5))
      · rcases hv with rfl | hv
        · exact .inl (Nat.le_zero.1 h4)
        · exact .inr ((Tree_.ang_mono h4).trans_lt hv)
    · exact faceA_ok hV hr l s.v₁ h6 Y Z y0 yz zV (.inr hz)
theorem faceV_ok {W V : ℕ} (hW : 0 < W) (hr : 3 * ang W + 3 * ang V ≤ π / 2) : ∀ (l : List Strip) (x : ℕ), faceV KL S W V x l = true → ∀ X Y : ℝ, 0 ≤ X → X ≤ ang W →
    0 ≤ Y → Y ≤ ang V → (x = 0 ∨ ang x < X) → Tree_.RClaim (tablePhi ws) X Y (ang V) 0
  | [], x, h => by
    intro X Y x0 xW y0 yV hx
    simp only [faceV, decide_eq_true_eq] at h
    have hWx := Tree_.ang_mono h
    rcases hx with rfl | hx
    · omega
    · linarith
  | s :: l, x, h => by
    intro X Y x0 xW y0 yV hx
    simp only [faceV, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    rcases le_or_gt X (ang s.a₁) with hz | hz
    · have hc := Strip.ok hKL hC hG hws hS h1
      refine hc X Y (ang V) ⟨hz, yV.trans (Tree_.ang_mono h5), Tree_.ang_mono h3, ?_, .inl rfl, .inr (Tree_.ang_lt h2)⟩ x0 y0 yV (by linarith)
      rcases hx with rfl | hx
      · exact .inl (Nat.le_zero.1 h4)
      · exact .inr ((Tree_.ang_mono h4).trans_lt hx)
    · exact faceV_ok hW hr l s.a₁ h6 X Y x0 xW y0 yV (.inr hz)
end faces
def zeroB (KL : LConst) (K : K3 ℚ) (S : Cov_.RT) (t : Tiny) (W V : ℕ) (T₁ T₂ : ZT) (l₁ l₂ : List Strip) : Bool :=
  t.B KL S && cornerB K S t W V T₁ T₂ && faceA KL S W V 0 l₁ && faceV KL S W V 0 l₂
theorem cov_of_zeroB (hK : Three ws K.cast) {KL : LConst} (hKL : KL.Is C) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4)
    {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {W V : ℕ} {T₁ T₂ : ZT} {l₁ l₂ : List Strip} (h : zeroB KL K (Cov_.insRecs R) t W V T₁ T₂ l₁ l₂ = true) :
    Cov (tablePhi ws) 0 W 0 V 0 V := by
  simp only [zeroB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hS := Cov_.insRecs_all R hR
  have ht := Tiny.ok hKL hC hG hws hS h1
  have h2' := h2
  simp only [cornerB, Bool.and_eq_true, decide_eq_true_eq] at h2'
  obtain ⟨⟨⟨⟨⟨i1, i2⟩, -⟩, i4⟩, -⟩, -⟩ := h2'
  have hr : 3 * ang W + 3 * ang V ≤ π / 2 := by
    have h5 := Tree_.ang_mono i4
    rw [Tree_.ang_add, show (2 : ℕ) ^ 20 = 1048576 by norm_num, ang_30] at h5
    linarith
  exact cov_of_corner hK hC hG hws hS ht h2 (fun Y Z y0 yz zV => faceA_ok hKL hC hG hws hS (ht.xv.trans i2) hr l₁ 0 h3 Y Z y0 yz zV (.inl rfl))
    (fun X Y x0 xW y0 yV => faceV_ok hKL hC hG hws hS (ht.xa.trans i1) hr l₂ 0 h4 X Y x0 xW y0 yV (.inl rfl))
end
end
end E99Hoop.Slim.W3
end

section -- E99Hoop.Poly.Round
open scoped EuclideanGeometry
open Real Set
namespace E99Hoop
def SmallDisk (A : Finset R2d) : Prop :=
  Erdos99Lean.hullRadius A - Metric.diam (A : Set R2d) / 2 ≤ √(2 * Metric.diam (A : Set R2d) / √3)
structure RoundAt (A : Finset R2d) (o : R2d) : Prop where
  outer : ∀ x ∈ convexHull ℝ (A : Set R2d), dist x o ≤ Metric.diam (A : Set R2d) / 2 + 11 / 10 * √(Metric.diam (A : Set R2d))
  inside : Metric.closedBall o (Metric.diam (A : Set R2d) / 2 - 11 / 10 * √(Metric.diam (A : Set R2d))) ⊆ convexHull ℝ (A : Set R2d)
theorem hullCentre_mem {A : Finset R2d} (hA : A.Nonempty) (hR : 0 < Erdos99Lean.hullRadius A) :
    Erdos99Lean.hullCentre A ∈ convexHull ℝ (A : Set R2d) := by
  obtain ⟨-, -, hne, -, -, hball⟩ := Erdos99Lean.hull_facts hA
  set o := Erdos99Lean.hullCentre A
  set r := Erdos99Lean.hullRadius A with hr
  obtain ⟨q, hq, -, hvar⟩ := Erdos99Lean.exists_nearest hA o
  by_contra ho
  have hd : 0 < ‖o - q‖ := norm_pos_iff.2 (sub_ne_zero.2 (by rintro h; rw [h] at ho; exact ho hq))
  have hsub : convexHull ℝ (A : Set R2d) ⊆ Metric.closedBall q √(r ^ 2 - ‖o - q‖ ^ 2) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    apply Real.le_sqrt_of_sq_le
    have h1 := Metric.mem_closedBall.1 (hball hz)
    rw [dist_eq_norm] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [show z - o = (z - q) - (o - q) by abel, norm_sub_sq_real] at h2
    have h3 := hvar z hz
    rw [real_inner_comm] at h3
    linarith
  have h1 : r ≤ √(r ^ 2 - ‖o - q‖ ^ 2) := Erdos99Lean.encRadius_le hne hsub
  have h2 : √(r ^ 2 - ‖o - q‖ ^ 2) < r := by
    rw [Real.sqrt_lt' hR]
    have : 0 < ‖o - q‖ ^ 2 := by positivity
    linarith
  linarith
theorem closedBall_subset_of_frontier {K : Set R2d} (hK : IsClosed K) {o : R2d} (ho : o ∈ K) {r : ℝ}
    (h : ∀ z ∈ frontier K, r ≤ dist z o) : Metric.closedBall o r ⊆ K := by
  intro p hp
  by_contra hpK
  have hcon : IsPreconnected (segment ℝ o p) := (convex_segment o p).isPreconnected
  obtain ⟨z, hz, hzf⟩ : ∃ z ∈ segment ℝ o p, z ∈ frontier K := by
    by_contra hno
    push Not at hno
    have hint : ∀ z ∈ segment ℝ o p, z ∈ K → z ∈ interior K := fun z hz hzK => by
      by_contra hzi
      exact hno z hz ⟨subset_closure hzK, hzi⟩
    obtain ⟨z, -, hz1, hz2⟩ := hcon (interior K) Kᶜ isOpen_interior hK.isOpen_compl
      (fun z hz => (em (z ∈ K)).imp (hint z hz) id) ⟨o, left_mem_segment ℝ o p, hint o (left_mem_segment ℝ o p) ho⟩
      ⟨p, right_mem_segment ℝ o p, hpK⟩
    exact hz2 (interior_subset hz1)
  have h1 := h z hzf
  have h2 : z ≠ p := fun h0 => hpK (h0 ▸ hK.frontier_subset hzf)
  have h3 := dist_add_dist_of_mem_segment hz
  have h4 := dist_pos.2 h2
  rw [Metric.mem_closedBall, dist_comm] at hp
  rw [dist_comm] at h1
  linarith
theorem sqrt_facts {D : ℝ} (hD : 400 ≤ D) : 20 ≤ √D ∧ √D ^ 2 = D := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    linarith
  · exact Real.sq_sqrt (by linarith)
theorem bonnesen_number {D : ℝ} (hD : 400 ≤ D) : √(2 * D / √3) + 1 / 2 ≤ 11 / 10 * √D := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  have h3 : (1.7307 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h4 : √(2 * D / √3) ≤ 1.075 * √D := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, h2, div_le_iff₀ (by linarith)]
    nlinarith
  linarith
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {α : ℤ → ℝ}
theorem Hoop.exists_roundAt (h : Hoop A k v) (hA : SmallDisk A) (hD : 400 ≤ Metric.diam (A : Set R2d)) :
    ∃ o, RoundAt A o := by
  have hne : A.Nonempty := ⟨v 0, h.mem 0⟩
  obtain ⟨hK, -, -, -, hsub, hball⟩ := Erdos99Lean.hull_facts hne
  have h1 : Erdos99Lean.hullRadius A - Metric.diam (A : Set R2d) / 2 ≤ √(2 * Metric.diam (A : Set R2d) / √3) := hA
  have h2 := bonnesen_number hD
  have h3 := Erdos99Lean.hullRadius_ge hne
  have ho := hullCentre_mem hne (by linarith)
  set o := Erdos99Lean.hullCentre A
  set D := Metric.diam (A : Set R2d)
  have hout : ∀ x ∈ convexHull ℝ (A : Set R2d), dist x o ≤ Erdos99Lean.hullRadius A := fun x hx => Metric.mem_closedBall.1 (hball hx)
  have hcor : ∀ i, D - Erdos99Lean.hullRadius A ≤ dist (v i) o := by
    intro i
    obtain ⟨p, hp, hd⟩ := h.partner i
    have h4 := dist_triangle_right (v i) p o
    have h5 := hout p (hsub (Finset.mem_coe.2 hp))
    linarith
  refine ⟨o, fun x hx => (hout x hx).trans (by linarith), ?_⟩
  apply closedBall_subset_of_frontier hK.isClosed ho
  intro z hz
  obtain ⟨i, hi⟩ := h.frontier_hull hz
  have h4 := dist_add_dist_of_mem_segment hi
  rw [h.side i] at h4
  have h5 := hcor i
  have h6 := hcor (i + 1)
  have h7 := dist_triangle (v i) z o
  have h8 := dist_triangle_left (v (i + 1)) o z
  rcases le_total (dist (v i) z) (1 / 2) with h9 | h9 <;> linarith
namespace RoundAt
variable {o : R2d}
theorem le_inner_normal (h : RoundAt A o) (hD : 400 ≤ Metric.diam (A : Set R2d)) {x ν : R2d} (hν : ‖ν‖ = 1)
    (hx : ∀ y ∈ convexHull ℝ (A : Set R2d), inner ℝ (y - x) ν ≤ 0) :
    Metric.diam (A : Set R2d) / 2 - 11 / 10 * √(Metric.diam (A : Set R2d)) ≤ inner ℝ (x - o) ν := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  set D := Metric.diam (A : Set R2d)
  set r := D / 2 - 11 / 10 * √D with hr
  have hr0 : 0 ≤ r := by nlinarith
  have h3 := hx (o + r • ν) (h.inside (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_nonneg hr0]))
  rw [show o + r • ν - x = r • ν - (x - o) by abel, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν] at h3
  linarith
theorem angle_small {D ξ : ℝ} (hD : 400 ≤ D) (hξ : |ξ| ≤ π)
    (hc : D / 2 - 11 / 10 * √D ≤ (D / 2 + 11 / 10 * √D) * Real.cos ξ) : |ξ| ≤ 33 / 10 / √√D := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  set s := √D
  have hs : 0 < s := by linarith
  have h3 : s - 11 / 5 ≤ (s + 11 / 5) * Real.cos ξ := by
    rw [← h2] at hc
    have : s * (s - 11 / 5) ≤ s * ((s + 11 / 5) * Real.cos ξ) := by linarith
    exact le_of_mul_le_mul_left this hs
  have hpi := Real.pi_pos
  have hpi2 : π ^ 2 ≤ 9.87 := by nlinarith [Real.pi_lt_d4]
  have h5 : Real.cos ξ ≤ 1 - 2 / π ^ 2 * ξ ^ 2 := Real.cos_le_one_sub_mul_cos_sq hξ
  have h6 : ξ ^ 2 ≤ 1 := by
    have h7 : 2 / 9.87 * ξ ^ 2 ≤ 2 / π ^ 2 * ξ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg ξ)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpi2
    have h8 : Real.cos ξ ≤ 1 - 2 / 9.87 * ξ ^ 2 := by linarith
    have h9 : (s + 11 / 5) * (2 / 9.87 * ξ ^ 2) ≤ 22 / 5 := by nlinarith
    have h10 : (22.2 : ℝ) * (2 / 9.87 * ξ ^ 2) ≤ (s + 11 / 5) * (2 / 9.87 * ξ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have h7 : |ξ| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    exact h6
  have h8 := (abs_le.1 (Real.cos_bound h7)).2
  rw [show |ξ| ^ 4 = ξ ^ 2 * ξ ^ 2 by rw [← sq_abs ξ]; ring] at h8
  have h9 : ξ ^ 2 * (43 / 96) ≤ 22 / 5 / s := by
    have h10 : Real.cos ξ ≤ 1 - ξ ^ 2 * (43 / 96) := by nlinarith [sq_nonneg ξ]
    rw [le_div_iff₀ hs]
    nlinarith [sq_nonneg ξ]
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
  rw [sq_abs, div_pow, Real.sq_sqrt hs.le]
  have h10 : (33 / 10 : ℝ) ^ 2 / s = 22 / 5 / s * (99 / 40) := by ring
  rw [h10]
  have : 0 ≤ 22 / 5 / s := by positivity
  linarith
theorem normal_near (h : RoundAt A o) (hD : 400 ≤ Metric.diam (A : Set R2d)) {x : R2d} (hxK : x ∈ convexHull ℝ (A : Set R2d)) {a : ℝ}
    (hx : ∀ y ∈ convexHull ℝ (A : Set R2d), inner ℝ (y - x) (e a) ≤ 0) :
    ∃ φ, |φ - a| ≤ 33 / 10 / √√(Metric.diam (A : Set R2d)) ∧ x - o = ‖x - o‖ • e φ := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  have h3 := h.le_inner_normal hD (norm_e a) hx
  have h4 := h.outer x hxK
  rw [dist_eq_norm] at h4
  have h5 : 0 < ‖x - o‖ := by
    have h6 := real_inner_le_norm (x - o) (e a)
    rw [norm_e, mul_one] at h6
    nlinarith
  have hu : ‖‖x - o‖⁻¹ • (x - o)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h5.ne']
  obtain ⟨φ, h6, h7, h8⟩ := exists_e_eq_Ico hu (a - π)
  have h9 : x - o = ‖x - o‖ • e φ := by rw [← h8, smul_smul, mul_inv_cancel₀ h5.ne', one_smul]
  refine ⟨φ, ?_, h9⟩
  apply angle_small hD (by rw [abs_le]; constructor <;> linarith)
  rw [h9, real_inner_smul_left, inner_e_e] at h3
  have hcos : 0 < Real.cos (φ - a) := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos h5.le (not_lt.1 hneg)
    nlinarith
  exact h3.trans (mul_le_mul_of_nonneg_right h4 hcos.le)
theorem angle_normal_le (h : RoundAt A o) (hD : 400 ≤ Metric.diam (A : Set R2d)) {x ν : R2d} (hxK : x ∈ convexHull ℝ (A : Set R2d))
    (hν : ‖ν‖ = 1) (hx : ∀ y ∈ convexHull ℝ (A : Set R2d), inner ℝ (y - x) ν ≤ 0) :
    InnerProductGeometry.angle (x - o) ν ≤ 33 / 10 / √√(Metric.diam (A : Set R2d)) := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  have h3 := h.le_inner_normal hD hν hx
  have h4 := h.outer x hxK
  rw [dist_eq_norm] at h4
  have h5 := InnerProductGeometry.angle_nonneg (x - o) ν
  have h6 := InnerProductGeometry.angle_le_pi (x - o) ν
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, hν, mul_one] at h3
  have hcos : 0 < Real.cos (InnerProductGeometry.angle (x - o) ν) := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (norm_nonneg (x - o))
    nlinarith
  have h7 := angle_small hD (by rwa [abs_of_nonneg h5]) (h3.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h4 hcos.le))
  rwa [abs_of_nonneg h5] at h7
theorem ratio_normal (h : RoundAt A o) (hD : 400 ≤ Metric.diam (A : Set R2d)) {x ν : R2d} (hxK : x ∈ convexHull ℝ (A : Set R2d))
    (hν : ‖ν‖ = 1) (hx : ∀ y ∈ convexHull ℝ (A : Set R2d), inner ℝ (y - x) ν ≤ 0) :
    (1 - 22 / 5 / √(Metric.diam (A : Set R2d))) * ‖x - o‖ ≤ inner ℝ ν (x - o) := by
  obtain ⟨h1, h2⟩ := sqrt_facts hD
  have h3 := h.le_inner_normal hD hν hx
  have h4 := h.outer x hxK
  rw [dist_eq_norm] at h4
  rw [real_inner_comm]
  refine le_trans ?_ h3
  set s := √(Metric.diam (A : Set R2d))
  have hs : 0 < s := by linarith
  have h5 : 0 ≤ 1 - 22 / 5 / s := by
    rw [sub_nonneg, div_le_one hs]
    linarith
  refine (mul_le_mul_of_nonneg_left h4 h5).trans ?_
  rw [← h2]
  have h6 : (1 - 22 / 5 / s) * (s ^ 2 / 2 + 11 / 10 * s) = s ^ 2 / 2 - 11 / 10 * s - 121 / 25 := by
    field_simp
    ring
  rw [h6]
  linarith
theorem le_dist_frontier (h : RoundAt A o) {x : R2d} (hx : x ∈ frontier (convexHull ℝ (A : Set R2d))) :
    Metric.diam (A : Set R2d) / 2 - 11 / 10 * √(Metric.diam (A : Set R2d)) ≤ dist x o := by
  by_contra hlt
  exact hx.2 (interior_maximal (Metric.ball_subset_closedBall.trans h.inside) Metric.isOpen_ball (Metric.mem_ball.2 (not_le.1 hlt)))
end RoundAt
theorem Hoop.normal_side (h : Hoop A k v) {i : ZMod k} {x : R2d} (hx : x ∈ segment ℝ (v i) (v (i + 1))) :
    ∀ y ∈ convexHull ℝ (A : Set R2d), inner ℝ (y - x) (-J (v (i + 1) - v i)) ≤ 0 := by
  intro y hy
  have h1 := h.hull_left i hy
  have h2 : cross (v (i + 1) - v i) (x - v i) = 0 := by
    obtain ⟨s, t, _, _, hst, rfl⟩ := hx
    have h3 := ori_comb2 (v i) (v (i + 1)) (v i) (v (i + 1)) hst
    rw [ori_left, ori_right, mul_zero, mul_zero, add_zero] at h3
    exact h3
  rw [inner_neg_right, real_inner_comm, inner_J_left, show y - x = (y - v i) + (-1 : ℝ) • (x - v i) by module, cross_add_right,
    cross_smul_right, h2]
  linarith
theorem neg_J_e (a : ℝ) : -J (e a) = e (a - π / 2) := by
  apply ext2 <;> simp [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
theorem Hoop.round_hoop (h : Hoop A k v) (hA : SmallDisk A) (hD : 400 ≤ Metric.diam (A : Set R2d)) :
    ∃ o, RoundAt A o ∧
      (∀ i, |dist (v i) o - Metric.diam (A : Set R2d) / 2| ≤ 11 / 10 * √(Metric.diam (A : Set R2d))) ∧
      ∀ i, (1 - 22 / 5 / √(Metric.diam (A : Set R2d))) * ‖midpoint ℝ (v i) (v (i + 1)) - o‖ ≤
        inner ℝ (-J (v (i + 1) - v i)) (midpoint ℝ (v i) (v (i + 1)) - o) := by
  obtain ⟨o, ho⟩ := h.exists_roundAt hA hD
  refine ⟨o, ho, fun i => ?_, fun i => ?_⟩
  · have h1 := ho.outer (v i) (subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem i)))
    have h2 := ho.le_dist_frontier (h.segment_subset_frontier i (left_mem_segment ℝ _ _))
    rw [abs_le]
    constructor <;> linarith
  · have hm := midpoint_mem_segment (𝕜 := ℝ) (v i) (v (i + 1))
    refine ho.ratio_normal hD ?_ (by rw [norm_neg, norm_J, h.norm_dir]) (h.normal_side hm)
    exact (convex_convexHull ℝ (A : Set R2d)).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem i)))
      (subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem (i + 1)))) hm
theorem Hoop.sharp_sides_le (h : Hoop A k v) (hα : IsAngles k v α) {K : ℝ} (hK : 0 < K) {a b : ℤ} (hab : a ≤ b) :
    ((sharpSides α (K / (Metric.diam (A : Set R2d) / 2)) a b).card : ℝ) ≤
      3 * (Metric.diam (A : Set R2d) / 2 / K) * (α b - α a) := by
  have hR : 0 < Metric.diam (A : Set R2d) / 2 := by linarith [h.one_le_diam]
  set R := Metric.diam (A : Set R2d) / 2
  have h1 := card_sharp_le hα.strictMono.monotone (div_pos hK hR).le hab
  have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hR hK).le
  rw [← mul_assoc, div_mul_div_cancel₀ hK.ne', div_self hR.ne', one_mul] at h2
  linarith
end E99Hoop
end

section -- Erdos99Lean.CapsCount
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem card_mul_le_cap {A Y X : Finset R2d} (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (hYA : Y ⊆ A)
    (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (hY : ∀ y ∈ Y, y ∈ convexHull ℝ (X : Set R2d)) :
    (Y.card : ℝ) * (Real.sqrt 3 / 2) ≤ planeArea (convexHull ℝ (X : Set R2d)) +
      (Real.sqrt 3)⁻¹ * cornerPerimeter X + Real.pi / 3 := by
  set ρ : ℝ := (Real.sqrt 3)⁻¹ with hρdef
  have hρ : 0 ≤ ρ := by positivity
  have hρ2 : ρ * ρ = 1 / 3 := by
    rw [hρdef, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hcell : ∀ y ∈ Y, E99.DensityBound.voronoiCell A y ⊆ minkBall (convexHull ℝ (X : Set R2d)) ρ := by
    intro y hy z hz
    refine ⟨y, hY y hy, ?_⟩
    have h1 : dist z y ^ 2 < 1 / 3 := hz.1
    by_contra hc
    push Not at hc
    have h2 := mul_self_lt_mul_self hρ hc
    nlinarith
  have hV := card_mul_le_volume hsep hYA hcell
  have hM := volume_minkBall_le hX h3 hρ
  have hfin : MeasureTheory.volume (convexHull ℝ (X : Set R2d)) ≠ ⊤ :=
    ((X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top).ne
  have hper0 : 0 ≤ cornerPerimeter X := Finset.sum_nonneg fun a _ => norm_nonneg _
  have hs : 0 ≤ ρ * cornerPerimeter X + Real.pi * ρ ^ 2 := by positivity
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hs] at hM
  have hle := hV.trans hM
  rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hs)] at hle
  have harea : (MeasureTheory.volume (convexHull ℝ (X : Set R2d))).toReal =
      planeArea (convexHull ℝ (X : Set R2d)) := rfl
  have hpi : Real.pi * ρ ^ 2 = Real.pi / 3 := by
    rw [sq, hρ2]
    ring
  rw [harea, hpi] at hle
  linarith
theorem card_le_cap {A Y X : Finset R2d} (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (hYA : Y ⊆ A)
    (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (hY : ∀ y ∈ Y, y ∈ convexHull ℝ (X : Set R2d)) :
    (Y.card : ℝ) ≤ 2 / Real.sqrt 3 *
      (planeArea (convexHull ℝ (X : Set R2d)) + cornerPerimeter X / Real.sqrt 3 + Real.pi / 3) := by
  have h := card_mul_le_cap hsep hYA hX h3 hY
  have hinv : (Real.sqrt 3)⁻¹ * cornerPerimeter X = cornerPerimeter X / Real.sqrt 3 := by
    rw [div_eq_inv_mul]
  rw [hinv] at h
  have key : (Y.card : ℝ) = (Y.card : ℝ) * (Real.sqrt 3 / 2) * (2 / Real.sqrt 3) := by
    rw [mul_assoc, div_mul_div_comm, mul_comm (Real.sqrt 3) 2,
      div_self (show (2 : ℝ) * Real.sqrt 3 ≠ 0 by positivity), mul_one]
  rw [key, mul_comm (2 / Real.sqrt 3)]
  exact mul_le_mul_of_nonneg_right h (by positivity)
theorem c5a_sum {ι : Type*} (I : Finset ι) (r area per ℓ : ι → ℝ) {D L τ : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hτ : 0 ≤ τ)
    (hr : ∀ i ∈ I, r i ≤ 2 / Real.sqrt 3 * (area i + per i / Real.sqrt 3 + Real.pi / 3))
    (harea : ∀ i ∈ I, area i ≤ ℓ i ^ 2 / 4 * τ) (hℓ : ∀ i ∈ I, 0 ≤ ℓ i ∧ ℓ i ≤ L)
    (hper : ∑ i ∈ I, per i ≤ 2 * Real.pi * D) (hℓsum : ∑ i ∈ I, ℓ i ≤ Real.pi * D)
    (hcard : (I.card : ℝ) ≤ Real.pi * D) :
    ∑ i ∈ I, r i ≤ 2 / Real.sqrt 3 * (Real.pi * D * L / 4 * τ) + 8 * D := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hw : 0 < (Real.sqrt 3)⁻¹ := inv_pos.2 hs
  have hw2 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, hs2]
    norm_num
  have hws : (Real.sqrt 3)⁻¹ * Real.sqrt 3 = 1 := inv_mul_cancel₀ hs.ne'
  have hslo : 1.732 < Real.sqrt 3 := by nlinarith
  have hwlt : (Real.sqrt 3)⁻¹ < 0.5774 := by nlinarith
  have hr' : ∀ i ∈ I, r i ≤ 2 * (Real.sqrt 3)⁻¹ * area i + 2 / 3 * per i +
      2 * Real.pi / 3 * (Real.sqrt 3)⁻¹ := by
    intro i hi
    have h := hr i hi
    have e : 2 / Real.sqrt 3 * (area i + per i / Real.sqrt 3 + Real.pi / 3) =
        2 * (Real.sqrt 3)⁻¹ * area i + 2 / 3 * per i + 2 * Real.pi / 3 * (Real.sqrt 3)⁻¹ := by
      rw [div_eq_mul_inv 2 (Real.sqrt 3), div_eq_mul_inv (per i) (Real.sqrt 3)]
      linear_combination (2 * per i) * hw2
    linarith
  have h1 : ∑ i ∈ I, r i ≤ ∑ i ∈ I, (2 * (Real.sqrt 3)⁻¹ * area i + 2 / 3 * per i +
      2 * Real.pi / 3 * (Real.sqrt 3)⁻¹) := Finset.sum_le_sum hr'
  have hsum : ∑ i ∈ I, (2 * (Real.sqrt 3)⁻¹ * area i + 2 / 3 * per i + 2 * Real.pi / 3 * (Real.sqrt 3)⁻¹) =
      2 * (Real.sqrt 3)⁻¹ * ∑ i ∈ I, area i + 2 / 3 * ∑ i ∈ I, per i +
        (I.card : ℝ) * (2 * Real.pi / 3 * (Real.sqrt 3)⁻¹) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
  rw [hsum] at h1
  have h2 : ∑ i ∈ I, area i ≤ L * τ / 4 * ∑ i ∈ I, ℓ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h0, hL'⟩ := hℓ i hi
    have ha := harea i hi
    have hsq : ℓ i ^ 2 ≤ L * ℓ i := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq hτ]
  have hLτ : 0 ≤ L * τ / 4 := div_nonneg (mul_nonneg hL hτ) (by norm_num)
  have h3 : L * τ / 4 * ∑ i ∈ I, ℓ i ≤ L * τ / 4 * (Real.pi * D) := mul_le_mul_of_nonneg_left hℓsum hLτ
  have hA : 2 * (Real.sqrt 3)⁻¹ * ∑ i ∈ I, area i ≤ 2 * (Real.sqrt 3)⁻¹ * (L * τ / 4 * (Real.pi * D)) :=
    mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
  have hC : (I.card : ℝ) * (2 * Real.pi / 3 * (Real.sqrt 3)⁻¹) ≤
      Real.pi * D * (2 * Real.pi / 3 * (Real.sqrt 3)⁻¹) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have hπ := Real.pi_lt_d4
  have hpp : Real.pi * Real.pi < 3.1416 * 3.1416 := mul_self_lt_mul_self Real.pi_pos.le hπ
  have hppw : Real.pi * Real.pi * (Real.sqrt 3)⁻¹ ≤ 3.1416 * 3.1416 * 0.5774 :=
    mul_le_mul hpp.le hwlt.le hw.le (by norm_num)
  have hconst : 4 * Real.pi / 3 + 2 * (Real.pi * Real.pi * (Real.sqrt 3)⁻¹) / 3 ≤ 8 := by linarith
  have hK : (4 * Real.pi / 3 + 2 * (Real.pi * Real.pi * (Real.sqrt 3)⁻¹) / 3) * D ≤ 8 * D :=
    mul_le_mul_of_nonneg_right hconst hD
  have e : 2 / Real.sqrt 3 * (Real.pi * D * L / 4 * τ) =
      2 * (Real.sqrt 3)⁻¹ * (L * τ / 4 * (Real.pi * D)) := by ring
  rw [e]
  linarith
theorem c5a_caps {ι : Type*} (I : Finset ι) {A : Finset R2d} (X Y : ι → Finset R2d) (ℓ : ι → ℝ) {D L τ : ℝ}
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (hYA : ∀ i ∈ I, Y i ⊆ A)
    (hX : ∀ i ∈ I, InConvexPosition (X i)) (h3 : ∀ i ∈ I, 3 ≤ (X i).card)
    (hY : ∀ i ∈ I, ∀ y ∈ Y i, y ∈ convexHull ℝ (X i : Set R2d)) (hD : 0 ≤ D) (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (harea : ∀ i ∈ I, planeArea (convexHull ℝ (X i : Set R2d)) ≤ ℓ i ^ 2 / 4 * τ)
    (hℓ : ∀ i ∈ I, 0 ≤ ℓ i ∧ ℓ i ≤ L) (hper : ∑ i ∈ I, cornerPerimeter (X i) ≤ 2 * Real.pi * D)
    (hℓsum : ∑ i ∈ I, ℓ i ≤ Real.pi * D) (hcard : (I.card : ℝ) ≤ Real.pi * D) :
    ∑ i ∈ I, ((Y i).card : ℝ) ≤ 2 / Real.sqrt 3 * (Real.pi * D * L / 4 * τ) + 8 * D :=
  c5a_sum I (fun i => ((Y i).card : ℝ)) (fun i => planeArea (convexHull ℝ (X i : Set R2d)))
    (fun i => cornerPerimeter (X i)) ℓ hD hL hτ
    (fun i hi => card_le_cap hsep (hYA i hi) (hX i hi) (h3 i hi) (hY i hi)) harea hℓ hper hℓsum hcard
theorem c5a_frac {ι : Type*} (I : Finset ι) (r area per ℓ : ι → ℝ) {D ε τ θ n : ℝ} (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hτ : 0 ≤ τ)
    (hr : ∀ i ∈ I, r i ≤ 2 / Real.sqrt 3 * (area i + per i / Real.sqrt 3 + Real.pi / 3))
    (harea : ∀ i ∈ I, area i ≤ ℓ i ^ 2 / 4 * τ) (hℓ : ∀ i ∈ I, 0 ≤ ℓ i ∧ ℓ i ≤ ε * D)
    (hper : ∑ i ∈ I, per i ≤ 2 * Real.pi * D) (hℓsum : ∑ i ∈ I, ℓ i ≤ Real.pi * D)
    (hcard : (I.card : ℝ) ≤ Real.pi * D) (hn : Real.pi / (2 * Real.sqrt 3) * D ^ 2 ≤ (1 + θ) * n) :
    ∑ i ∈ I, r i ≤ ε * τ * (1 + θ) * n + 8 * D := by
  have h := c5a_sum I r area per ℓ hD (mul_nonneg hε hD) hτ hr harea hℓ hper hℓsum hcard
  have e : 2 / Real.sqrt 3 * (Real.pi * D * (ε * D) / 4 * τ) =
      ε * τ * (Real.pi / (2 * Real.sqrt 3) * D ^ 2) := by ring
  have hm : ε * τ * (Real.pi / (2 * Real.sqrt 3) * D ^ 2) ≤ ε * τ * ((1 + θ) * n) :=
    mul_le_mul_of_nonneg_left hn (mul_nonneg hε hτ)
  rw [e] at h
  have e2 : ε * τ * ((1 + θ) * n) = ε * τ * (1 + θ) * n := by ring
  linarith
theorem tan_half_le_tan_half {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < Real.pi) :
    Real.tan (a / 2) ≤ Real.tan (b / 2) :=
  Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
    ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
theorem sigmaBar_mono {κ m ℓ ℓ' : ℝ} (hm : 0 < m) (h : ℓ ≤ ℓ') :
    2 * κ + 2 * Real.arcsin (min 1 (ℓ / (2 * m))) ≤ 2 * κ + 2 * Real.arcsin (min 1 (ℓ' / (2 * m))) := by
  have h1 : ℓ / (2 * m) ≤ ℓ' / (2 * m) := div_le_div_of_nonneg_right h (by linarith)
  have h2 : min 1 (ℓ / (2 * m)) ≤ min 1 (ℓ' / (2 * m)) :=
    le_min (min_le_left _ _) ((min_le_right _ _).trans h1)
  have h3 := Real.arcsin_le_arcsin h2
  linarith
theorem cap_area_le {area ℓ a b s : ℝ} (hA : area ≤ ℓ ^ 2 / 4 * Real.tan ((a + b) / 2)) (hab : 0 ≤ a + b)
    (hs : a + b ≤ s) (hsπ : s < Real.pi) :
    area ≤ ℓ ^ 2 / 4 * Real.tan (s / 2) := by
  have ht := tan_half_le_tan_half hab hs hsπ
  have hℓ : 0 ≤ ℓ ^ 2 / 4 := by positivity
  have := mul_le_mul_of_nonneg_left ht hℓ
  linarith
end Erdos99Lean
end

section -- Erdos99Lean.LC7KThm
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem IsPocketWalk.card_le_faceLenIn {A : Finset R2d} {v w : R2d} {S : Finset ℂ} {c : ℕ → R2d} {m : ℕ}
    (hW : IsPocketWalk A v w S c m) (I : Finset R2d) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j + 1 < m ∧ c j ∈ I ∧ c (j + 1) ∈ I) :
    J.card ≤ faceLenIn A I (outerFace (core A)) := by
  obtain ⟨-, -, -, -, -, -, hinj, -, -, -, -, -, hout⟩ := hW
  have hne : ∀ a b : ℕ, a < b → b < m → Erdos99.toC (c a) ≠ Erdos99.toC (c b) :=
    fun a b hab hb e => hinj a b hab hb (Erdos99.toC.injective e)
  unfold faceLenIn
  refine Finset.card_le_card_of_injOn (fun j => s(Erdos99.toC (c j), Erdos99.toC (c (j + 1))))
    (fun j hj => ?_) ?_
  · obtain ⟨hjm, h1, h2⟩ := hJ j (Finset.mem_coe.1 hj)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hout j hjm, fun z hz => ?_⟩)
    have hz' : z ∈ s(Erdos99.toC (c j), Erdos99.toC (c (j + 1))) := hz
    rcases Sym2.mem_iff.1 hz' with rfl | rfl
    · rw [LinearIsometryEquiv.symm_apply_apply]
      exact h1
    · rw [LinearIsometryEquiv.symm_apply_apply]
      exact h2
  · intro j hj k hk hjk
    obtain ⟨hjm, -, -⟩ := hJ j (Finset.mem_coe.1 hj)
    obtain ⟨hkm, -, -⟩ := hJ k (Finset.mem_coe.1 hk)
    have hjk' : s(Erdos99.toC (c j), Erdos99.toC (c (j + 1))) =
        s(Erdos99.toC (c k), Erdos99.toC (c (k + 1))) := hjk
    by_contra hcon
    rcases Sym2.eq_iff.1 hjk' with ⟨h1, -⟩ | ⟨h1, h2⟩
    · rcases lt_or_gt_of_ne hcon with hlt | hlt
      · exact hne j k hlt (by omega) h1
      · exact hne k j hlt (by omega) h1.symm
    · rcases lt_or_gt_of_ne hcon with hlt | hlt
      · exact hne j (k + 1) (by omega) hkm h1
      · exact hne k (j + 1) (by omega) hjm h2.symm
theorem IsLexMinimalOptimum.theoremK_of_disc {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {v w : R2d} (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) {o : R2d} {R ρ : ℝ}
    (hAo : (A : Set R2d) ⊆ Metric.closedBall o R)
    (hρ : ∀ t ∈ A, ∀ u ∈ A, dist t u = Metric.diam (A : Set R2d) → dist (midpoint ℝ t u) o ≤ ρ) :
    (dist v w / 4 + 1) * (3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) -
      (R - Metric.diam (A : Set R2d) / 2) - ρ) ≤ ((unitEdges A).card : ℝ) := by
  obtain ⟨d, hd⟩ : ∃ d, d = 3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) -
      (R - Metric.diam (A : Set R2d) / 2) - ρ := ⟨_, rfl⟩
  obtain ⟨S, c, m, j₁, j₂, k₁, k₂, hW, -, hj2m, -, hk2m, hjq, hkq, -, -, hdisj, hfar⟩ :=
    h.k3_of_disc hs hℓ hAo hρ
  rw [← hd] at hfar ⊢
  rcases le_or_gt d 0 with hd0 | hd0
  · have h1 : (dist v w / 4 + 1) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hd0
    have h2 : (0 : ℝ) ≤ ((unitEdges A).card : ℝ) := Nat.cast_nonneg _
    linarith
  · have hj3 : j₁ + 2 < j₂ := by
      have h1 : (j₁ : ℝ) + 2 < (j₂ : ℝ) := by linarith
      exact_mod_cast h1
    have hk3 : k₁ + 2 < k₂ := by
      have h1 : (k₁ : ℝ) + 2 < (k₂ : ℝ) := by linarith
      exact_mod_cast h1
    obtain ⟨-, -, -, -, -, -, -, -, hcC, -, -, -, -⟩ := id hW
    obtain ⟨I, hI⟩ : ∃ I : Finset R2d, I = (Finset.Ioo j₁ j₂ ∪ Finset.Ioo k₁ k₂).image c := ⟨_, rfl⟩
    have hmemI : ∀ j, (j₁ < j ∧ j < j₂) ∨ (k₁ < j ∧ j < k₂) → c j ∈ I := by
      intro j hj
      rw [hI]
      refine Finset.mem_image.2 ⟨j, Finset.mem_union.2 ?_, rfl⟩
      rcases hj with hj | hj
      · exact Or.inl (Finset.mem_Ioo.2 hj)
      · exact Or.inr (Finset.mem_Ioo.2 hj)
    have hIne : I.Nonempty := ⟨c (j₁ + 1), hmemI (j₁ + 1) (Or.inl ⟨by omega, by omega⟩)⟩
    have hIC : I ⊆ core A := by
      intro x hx
      rw [hI] at hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact hcC j
    have hDI : ∀ p ∈ diamPoints A, d ≤ Metric.infDist p (I : Set R2d) := by
      intro p hp
      rw [Metric.le_infDist (Finset.coe_nonempty.2 hIne)]
      intro y hy
      rw [Finset.mem_coe, hI] at hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      have hj' : (j₁ < j ∧ j < j₂) ∨ (k₁ < j ∧ j < k₂) := by
        rcases Finset.mem_union.1 hj with h1 | h1
        · exact Or.inl (Finset.mem_Ioo.1 h1)
        · exact Or.inr (Finset.mem_Ioo.1 h1)
      rw [dist_comm]
      exact (hfar j hj').2 p hp
    have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset h.1.1.2.1.1 (core_subset A)
    have hF : outerFace (core A) ∈ coreFaces A := (outerFace_spec (core A) hsC).1
    have hK := h.kcount_dist I hIne hIC d hd0.le hDI (outerFace (core A)) hF
    have hT := card_touchedEdges_le A (fun v => Metric.infDist v (I : Set R2d)) 0 d
    obtain ⟨qj, hqj⟩ : ∃ q : ℕ, j₂ = j₁ + 2 + q := ⟨j₂ - j₁ - 2, by omega⟩
    obtain ⟨qk, hqk⟩ : ∃ q : ℕ, k₂ = k₁ + 2 + q := ⟨k₂ - k₁ - 2, by omega⟩
    have hdisjJ : Disjoint (Finset.Ioo j₁ (j₂ - 1)) (Finset.Ioo k₁ (k₂ - 1)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      rw [Finset.mem_Ioo] at h1 h2
      exact hdisj j ⟨⟨h1.1, by omega⟩, ⟨h2.1, by omega⟩⟩
    have hJcard : (Finset.Ioo j₁ (j₂ - 1) ∪ Finset.Ioo k₁ (k₂ - 1)).card = qj + qk := by
      rw [Finset.card_union_of_disjoint hdisjJ, Nat.card_Ioo, Nat.card_Ioo]
      omega
    have hJle := hW.card_le_faceLenIn I (Finset.Ioo j₁ (j₂ - 1) ∪ Finset.Ioo k₁ (k₂ - 1)) (by
      intro j hj
      rcases Finset.mem_union.1 hj with h1 | h1
      · rw [Finset.mem_Ioo] at h1
        exact ⟨by omega, hmemI j (Or.inl ⟨h1.1, by omega⟩), hmemI (j + 1) (Or.inl ⟨by omega, by omega⟩)⟩
      · rw [Finset.mem_Ioo] at h1
        exact ⟨by omega, hmemI j (Or.inr ⟨h1.1, by omega⟩), hmemI (j + 1) (Or.inr ⟨by omega, by omega⟩)⟩)
    rw [hJcard] at hJle
    have hqjR : (j₂ : ℝ) = (j₁ : ℝ) + 2 + (qj : ℝ) := by exact_mod_cast hqj
    have hqkR : (k₂ : ℝ) = (k₁ : ℝ) + 2 + (qk : ℝ) := by exact_mod_cast hqk
    have ha : ((qj + qk : ℕ) : ℝ) ≤ (faceLenIn A I (outerFace (core A)) : ℝ) := by exact_mod_cast hJle
    push_cast at ha
    have hTR : ((touchedEdges A (fun v => Metric.infDist v (I : Set R2d)) 0 d).card : ℝ) ≤
        ((unitEdges A).card : ℝ) := by exact_mod_cast hT
    have h6 : dist v w / 2 + 2 ≤ 6 + (faceLenIn A I (outerFace (core A)) : ℝ) := by linarith
    have h7 := mul_le_mul_of_nonneg_right h6 hd0.le
    nlinarith [h7, hK, hTR]
theorem IsLexMinimalOptimum.theoremK (hPal : PalCompletion) {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) {v w : R2d} (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) :
    (dist v w / 4 + 1) * (3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) -
      (palRadius hPal A - Metric.diam (A : Set R2d) / 2) - palRho hPal A) ≤ ((unitEdges A).card : ℝ) := by
  have hne : A.Nonempty := ⟨v, diamPoints_subset A hs.1⟩
  obtain ⟨hAK, hKB⟩ := subset_palBall hPal hne
  exact h.theoremK_of_disc hs hℓ (hAK.trans hKB) (fun t ht u hu htu => (Erdos99Lean.s0b hPal ht hu htu).1)
theorem IsLexMinimalOptimum.theoremK_row (hPal : PalCompletion) (hBon : Bonnesen) {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) {v w : R2d} (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) :
    (dist v w / 4 + 1) * (3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) -
      (palRadius hPal A - Metric.diam (A : Set R2d) / 2) - palRho hPal A) ≤ ((unitEdges A).card : ℝ) ∧
    palRadius hPal A - Metric.diam (A : Set R2d) / 2 ≤
      10746 / 10000 * Real.sqrt (Metric.diam (A : Set R2d)) ∧
    palRho hPal A ≤ 10367 / 10000 * Metric.diam (A : Set R2d) ^ ((3 : ℝ) / 4) +
      5571 / 10000 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) := by
  have hD2 : 2 ≤ Metric.diam (A : Set R2d) := by
    have h1 := dist_le_diam A v w (diamPoints_subset A hs.1) (diamPoints_subset A hs.2.1)
    linarith
  exact ⟨h.theoremK hPal hs hℓ, h.1.1.s0a_decimal hPal hBon l4Area hD2,
    h.1.1.rho_le_rpow hPal hBon l4Area hD2⟩
theorem IsLexMinimalOptimum.theoremK_hull {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {v w : R2d} (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) :
    (dist v w / 4 + 1) * (3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) -
      (hullRadius A - Metric.diam (A : Set R2d) / 2) - hullRho A) ≤ ((unitEdges A).card : ℝ) := by
  have hne : A.Nonempty := ⟨v, diamPoints_subset A hs.1⟩
  obtain ⟨-, -, -, -, hsub, hball⟩ := hull_facts hne
  exact h.theoremK_of_disc hs hℓ (hsub.trans hball) (fun t ht u hu htu => (s0b_hull ht hu htu).1)
theorem kthm_arith {y ε M ρ : ℝ} (hy : 0 < y) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : M ≤ 10746 / 10000 * y ^ 2) (hρ : ρ ≤ 10367 / 10000 * y ^ 3 + 5571 / 10000 * y) :
    (232 / 10 ≤ ε ^ 2 * y → 0 < 3 * ε ^ 2 * y ^ 4 / 64 - M - ρ) ∧
    (453 / 10 ≤ ε ^ 2 * y → 3 * ε ^ 2 * y ^ 4 / 128 ≤ 3 * ε ^ 2 * y ^ 4 / 64 - M - ρ) := by
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hxy : ε ^ 2 * y ≤ y := by nlinarith [mul_nonneg (sub_nonneg.2 hε2) hy.le]
  have hy3 : 0 ≤ y ^ 3 := by positivity
  constructor
  · intro hx
    have hyy : 232 / 10 ≤ y := le_trans hx hxy
    have h1 : 232 / 10 * y ^ 3 ≤ ε ^ 2 * y * y ^ 3 := mul_le_mul_of_nonneg_right hx hy3
    have hin : (0 : ℝ) < (3 * (232 / 10) / 64 - 10367 / 10000) * y ^ 2 - 10746 / 10000 * y - 5571 / 10000 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hyy) hy.le]
    have h3 := mul_pos hy hin
    have e : 3 * ε ^ 2 * y ^ 4 / 64 = 3 * (ε ^ 2 * y * y ^ 3) / 64 := by ring
    rw [e]
    nlinarith [h3, h1, hM, hρ]
  · intro hx
    have hyy : 453 / 10 ≤ y := le_trans hx hxy
    have h1 : 453 / 10 * y ^ 3 ≤ ε ^ 2 * y * y ^ 3 := mul_le_mul_of_nonneg_right hx hy3
    have hin : (0 : ℝ) ≤ (3 * (453 / 10) / 128 - 10367 / 10000) * y ^ 2 - 10746 / 10000 * y - 5571 / 10000 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hyy) hy.le]
    have h3 := mul_nonneg hy.le hin
    have e : 3 * ε ^ 2 * y ^ 4 / 64 = 3 * (ε ^ 2 * y * y ^ 3) / 64 := by ring
    have e' : 3 * ε ^ 2 * y ^ 4 / 128 = 3 * (ε ^ 2 * y * y ^ 3) / 128 := by ring
    rw [e, e']
    nlinarith [h3, h1, hM, hρ]
theorem kthm_arith_frac {y ε M ρ τ : ℝ} (hy1 : 1 ≤ y)
    (hM : M ≤ 10746 / 10000 * y ^ 2) (hρ : ρ ≤ 10367 / 10000 * y ^ 3 + 5571 / 10000 * y)
    (hτx : 64 ≤ τ * (ε ^ 2 * y)) :
    (1 - τ) * (3 * ε ^ 2 * y ^ 4 / 64) ≤ 3 * ε ^ 2 * y ^ 4 / 64 - M - ρ := by
  have hy0 : 0 ≤ y := by linarith
  have h2 : y ^ 2 ≤ y ^ 3 := by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 hy1)]
  have h1 : y ≤ y ^ 3 := by nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy1), h2]
  have h4 : (0 : ℝ) ≤ 3 * y ^ 3 / 64 := by positivity
  have h3 : 64 * (3 * y ^ 3 / 64) ≤ τ * (ε ^ 2 * y) * (3 * y ^ 3 / 64) := mul_le_mul_of_nonneg_right hτx h4
  nlinarith [h3, h2, h1, hM, hρ]
theorem kthm_eight_lt {ε D y ℓ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hy : 0 < y) (hy4 : y ^ 4 = D)
    (hεℓ : ε * D ≤ ℓ) (hx : 9 ≤ ε ^ 2 * y) : 8 < ℓ := by
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε21 : ε ^ 2 ≤ 1 := by linarith
  have hxy : ε ^ 2 * y ≤ y := by nlinarith [mul_nonneg (sub_nonneg.2 hε21) hy.le]
  have hy1 : 1 ≤ y := by linarith
  have hy3 : 1 ≤ y ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hy1) (by positivity : (0 : ℝ) ≤ y ^ 2 + y + 1)]
  have hD0 : 0 ≤ D := by
    rw [← hy4]
    positivity
  have h1 : ε ^ 2 * D ≤ ε * D := mul_le_mul_of_nonneg_right hε2 hD0
  have h2 : 9 * 1 ≤ ε ^ 2 * y * y ^ 3 := mul_le_mul hx hy3 (by norm_num) (by positivity)
  have e : ε ^ 2 * y * y ^ 3 = ε ^ 2 * D := by
    rw [← hy4]
    ring
  linarith
theorem kthm_frac_le_of_pi {Q D : ℝ} (hQ : 2 * Real.sqrt 3 * Q ≤ Real.pi * D ^ 2) :
    Q ≤ 907 / 1000 * D ^ 2 := by
  have h3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  rcases le_or_gt Q 0 with h0 | h0
  · nlinarith
  · nlinarith [mul_pos (sub_pos.2 h3) h0, mul_nonneg (sub_nonneg.2 hpi.le) hD2]
theorem IsOptimal.hull_bounds_quarter (hBon : Bonnesen) {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A)
    (hD : 0 < Metric.diam (A : Set R2d)) :
    0 < Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) ∧
    (Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4)) ^ 4 = Metric.diam (A : Set R2d) ∧
    hullRadius A - Metric.diam (A : Set R2d) / 2 ≤
      10746 / 10000 * (Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4)) ^ 2 ∧
    hullRho A ≤ 10367 / 10000 * (Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4)) ^ 3 +
      5571 / 10000 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) := by
  have hM := hA.s0a_hull_pos_bon hBon hD
  have hρ := hA.rho_hull_le_rpow_pos hBon l4Area hD
  obtain ⟨D, hDd⟩ : ∃ D, D = Metric.diam (A : Set R2d) := ⟨_, rfl⟩
  rw [← hDd] at hD hM hρ ⊢
  have e1 : Real.sqrt (Real.sqrt D) = D ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hD.le]
    norm_num
  have e2 : (D ^ ((1 : ℝ) / 4)) ^ 3 = D ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]
    norm_num
  have hs : Real.sqrt D = (D ^ ((1 : ℝ) / 4)) ^ 2 := by
    rw [← e1, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have h4 : (D ^ ((1 : ℝ) / 4)) ^ 4 = D := by
    have h0 := Real.sq_sqrt hD.le
    rw [hs] at h0
    linear_combination h0
  refine ⟨Real.rpow_pos_of_pos hD _, h4, ?_, ?_⟩
  · have e : Real.sqrt (2 * D / Real.sqrt 3) = Real.sqrt (2 / Real.sqrt 3) * Real.sqrt D := by
      rw [show 2 * D / Real.sqrt 3 = 2 / Real.sqrt 3 * D by ring, Real.sqrt_mul (by positivity)]
    rw [e, hs] at hM
    have hc := s0a_consts.1
    have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg (D ^ ((1 : ℝ) / 4)))
    linarith
  · rw [e2]
    exact hρ
theorem IsOptimal.kthm_n_frac_le {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A) :
    2 * Real.sqrt 3 * ((n : ℝ) * (1 - 4 / Real.sqrt (2 * Real.sqrt 3 * n / Real.pi))) ≤
      Real.pi * Metric.diam (A : Set R2d) ^ 2 := by
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hpi := Real.pi_pos
  have hlow := hA.sqrt_sub_two_le_diam
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn2 : 2 ≤ n := hA.1 ▸ two_le_card A hA.2.1
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnn : 0 ≤ 2 * Real.sqrt 3 * n / Real.pi := by positivity
  have hs2 := Real.sq_sqrt hnn
  have hR : 0 ≤ Real.pi * Metric.diam (A : Set R2d) ^ 2 := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := ⟨_, rfl⟩
  rw [← hs] at hlow hs2 ⊢
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg _
  have h1 : s ^ 2 * Real.pi = 2 * Real.sqrt 3 * n := by
    rw [hs2, div_mul_cancel₀ _ hpi.ne']
  have hs_pos : 0 < s := by
    rcases hs0.eq_or_lt with h0 | h0
    · exfalso
      rw [← h0] at h1
      nlinarith [mul_le_mul_of_nonneg_left hn2R h3.le]
    · exact h0
  rcases le_or_gt s 4 with h4 | h4
  · have ht : 1 - 4 / s ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hs_pos]
      linarith
    have hL : 2 * Real.sqrt 3 * ((n : ℝ) * (1 - 4 / s)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hn0 ht)
    linarith
  · obtain ⟨t, ht⟩ : ∃ t, t = 1 - 4 / s := ⟨_, rfl⟩
    rw [← ht]
    have hts : t * s = s - 4 := by
      rw [ht, sub_mul, one_mul, div_mul_cancel₀ _ hs_pos.ne']
    have hDs : s ^ 2 * t ≤ Metric.diam (A : Set R2d) ^ 2 := by
      have e : s ^ 2 * t = s * (t * s) := by ring
      rw [e, hts]
      nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ s - 2) hlow]
    have e : 2 * Real.sqrt 3 * ((n : ℝ) * t) = Real.pi * (s ^ 2 * t) := by
      linear_combination (-t) * h1
    rw [e]
    exact mul_le_mul_of_nonneg_left hDs hpi.le
theorem IsLexMinimalOptimum.kthm_counts {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {v w : R2d}
    (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) {ε c : ℝ}
    (hεℓ : ε * Metric.diam (A : Set R2d) ≤ dist v w) (hc0 : 0 ≤ c)
    (hc : c ≤ 3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) -
      (hullRadius A - Metric.diam (A : Set R2d) / 2) - hullRho A) :
    ε * Metric.diam (A : Set R2d) / 4 * c ≤ ((unitEdges A).card : ℝ) ∧
    ε * Metric.diam (A : Set R2d) / 8 * c ≤ ((core A).card : ℝ) := by
  have hK := h.theoremK_hull hs hℓ
  have h1 : ε * Metric.diam (A : Set R2d) / 4 * c ≤
      (dist v w / 4 + 1) * (3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) -
        (hullRadius A - Metric.diam (A : Set R2d) / 2) - hullRho A) :=
    mul_le_mul (by linarith) hc hc0 (by linarith)
  have hU : ε * Metric.diam (A : Set R2d) / 4 * c ≤ ((unitEdges A).card : ℝ) := h1.trans hK
  have hCne : (core A).Nonempty := core_nonempty A h.1.1.2.1
  have h2 := card_unitEdges_add_two_le A h.1.1.2.1.1 h.1.triangleFree hCne
  have h2R : ((unitEdges A).card : ℝ) + 2 ≤ 2 * ((core A).card : ℝ) := by exact_mod_cast h2
  exact ⟨hU, by linarith⟩
theorem IsLexMinimalOptimum.theoremK_bracket (hBon : Bonnesen) {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) {v w : R2d} (hs : IsEdgeT A v w) {ε : ℝ} (hε : 0 < ε)
    (hεℓ : ε * Metric.diam (A : Set R2d) ≤ dist v w) :
    (232 / 10 ≤ ε ^ 2 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) →
      0 < 3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) -
        (hullRadius A - Metric.diam (A : Set R2d) / 2) - hullRho A) ∧
    (453 / 10 ≤ ε ^ 2 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) →
      3 * ε ^ 2 * Metric.diam (A : Set R2d) / 128 ≤
        3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) -
          (hullRadius A - Metric.diam (A : Set R2d) / 2) - hullRho A) := by
  have hℓ0 : 0 < dist v w := dist_pos.2 hs.2.2.1
  have hℓD : dist v w ≤ Metric.diam (A : Set R2d) :=
    dist_le_diam A v w (diamPoints_subset A hs.1) (diamPoints_subset A hs.2.1)
  have hD : 0 < Metric.diam (A : Set R2d) := lt_of_lt_of_le hℓ0 hℓD
  obtain ⟨hy, hy4, hM, hρ⟩ := h.1.1.hull_bounds_quarter hBon hD
  obtain ⟨y, hyd⟩ : ∃ y, y = Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  rw [← hyd] at hy hy4 hM hρ ⊢
  obtain ⟨M, hMd⟩ : ∃ M, M = hullRadius A - Metric.diam (A : Set R2d) / 2 := ⟨_, rfl⟩
  rw [← hMd] at hM ⊢
  obtain ⟨D, hDd⟩ : ∃ D, D = Metric.diam (A : Set R2d) := ⟨_, rfl⟩
  rw [← hDd] at hεℓ hℓD hD hy4 ⊢
  have hε1 : ε ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hD]
  have hmain : 3 * ε ^ 2 * D / 64 ≤ 3 * dist v w ^ 2 / (64 * D) := by
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 64) hD)]
    nlinarith [mul_le_mul hεℓ hεℓ (mul_nonneg hε.le hD.le) hℓ0.le]
  obtain ⟨hA1, hA2⟩ := kthm_arith hy hε hε1 hM hρ
  rw [hy4] at hA1 hA2
  constructor
  · intro hx
    linarith [hA1 hx]
  · intro hx
    linarith [hA2 hx]
theorem IsLexMinimalOptimum.theoremK_half (hBon : Bonnesen) {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) {v w : R2d} (hs : IsEdgeT A v w) {ε : ℝ} (hε : 0 < ε)
    (hεℓ : ε * Metric.diam (A : Set R2d) ≤ dist v w)
    (hth : 453 / 10 ≤ ε ^ 2 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4)) :
    3 / 512 * ε ^ 3 * Metric.diam (A : Set R2d) ^ 2 ≤ ((unitEdges A).card : ℝ) ∧
    3 / 1024 * ε ^ 3 * Metric.diam (A : Set R2d) ^ 2 ≤ ((core A).card : ℝ) ∧
    ε ^ 3 / 310 * n * (1 - 4 / Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)) ≤ ((core A).card : ℝ) := by
  have hℓ0 : 0 < dist v w := dist_pos.2 hs.2.2.1
  have hℓD : dist v w ≤ Metric.diam (A : Set R2d) :=
    dist_le_diam A v w (diamPoints_subset A hs.1) (diamPoints_subset A hs.2.1)
  have hD : 0 < Metric.diam (A : Set R2d) := lt_of_lt_of_le hℓ0 hℓD
  have hε1 : ε ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hD]
  obtain ⟨hy, hy4, -, -⟩ := h.1.1.hull_bounds_quarter hBon hD
  have hℓ8 : 8 < dist v w := kthm_eight_lt hε hε1 hy hy4 hεℓ (by linarith)
  have hbr := (h.theoremK_bracket hBon hs hε hεℓ).2 hth
  have hc0 : 0 ≤ 3 * ε ^ 2 * Metric.diam (A : Set R2d) / 128 := by positivity
  obtain ⟨hU, hC⟩ := h.kthm_counts hs hℓ8 hεℓ hc0 hbr
  have hn := h.1.1.kthm_n_frac_le
  have hQ := kthm_frac_le_of_pi hn
  obtain ⟨D, hDd⟩ : ∃ D, D = Metric.diam (A : Set R2d) := ⟨_, rfl⟩
  rw [← hDd] at hU hC hQ ⊢
  have eU : ε * D / 4 * (3 * ε ^ 2 * D / 128) = 3 / 512 * ε ^ 3 * D ^ 2 := by ring
  have eC : ε * D / 8 * (3 * ε ^ 2 * D / 128) = 3 / 1024 * ε ^ 3 * D ^ 2 := by ring
  rw [eU] at hU
  rw [eC] at hC
  refine ⟨hU, hC, ?_⟩
  have hε3 : 0 ≤ ε ^ 3 := by positivity
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = (n : ℝ) * (1 - 4 / Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)) := ⟨_, rfl⟩
  rw [← hQd] at hQ
  have e : ε ^ 3 / 310 * n * (1 - 4 / Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)) = ε ^ 3 / 310 * Q := by
    rw [hQd]
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hQ hε3, hC, mul_nonneg hε3 (sq_nonneg D)]
theorem kthm_le_of_pow_four {y Y : ℝ} (hy : 0 ≤ y) (h : Y ^ 4 ≤ y ^ 4) : Y ≤ y := by
  by_contra hcon
  rw [not_le] at hcon
  have h2 := mul_self_lt_mul_self hy hcon
  have h4 := mul_self_lt_mul_self (mul_self_nonneg y) h2
  nlinarith [h4]
theorem IsLexMinimalOptimum.theoremK_frac (hBon : Bonnesen) {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) {v w : R2d} (hs : IsEdgeT A v w) {ε τ : ℝ} (hε : 0 < ε)
    (hεℓ : ε * Metric.diam (A : Set R2d) ≤ dist v w) (hτ1 : τ ≤ 1)
    (hth : 64 ≤ τ * (ε ^ 2 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4))) :
    3 / 256 * (1 - τ) * ε ^ 3 * Metric.diam (A : Set R2d) ^ 2 ≤ ((unitEdges A).card : ℝ) ∧
    3 / 512 * (1 - τ) * ε ^ 3 * Metric.diam (A : Set R2d) ^ 2 ≤ ((core A).card : ℝ) := by
  have hℓ0 : 0 < dist v w := dist_pos.2 hs.2.2.1
  have hℓD : dist v w ≤ Metric.diam (A : Set R2d) :=
    dist_le_diam A v w (diamPoints_subset A hs.1) (diamPoints_subset A hs.2.1)
  have hD : 0 < Metric.diam (A : Set R2d) := lt_of_lt_of_le hℓ0 hℓD
  have hε1 : ε ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    linarith [mul_lt_mul_of_pos_right hcon hD]
  obtain ⟨hy, hy4, hM, hρ⟩ := h.1.1.hull_bounds_quarter hBon hD
  have hx0 : 0 ≤ ε ^ 2 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) := mul_nonneg (sq_nonneg ε) hy.le
  have hx64 : 64 ≤ ε ^ 2 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) := by
    linarith [mul_nonneg (sub_nonneg.2 hτ1) hx0]
  have hℓ8 : 8 < dist v w := kthm_eight_lt hε hε1 hy hy4 hεℓ (by linarith)
  have hε21 : ε ^ 2 ≤ 1 := by
    have h5 := mul_le_mul hε1 hε1 hε.le (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hy1 : 1 ≤ Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) := by
    linarith [mul_nonneg (sub_nonneg.2 hε21) hy.le]
  have hfr := kthm_arith_frac hy1 hM hρ hth
  rw [hy4] at hfr
  have hmain : 3 * ε ^ 2 * Metric.diam (A : Set R2d) / 64 ≤
      3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) := by
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 64) hD)]
    linarith [mul_le_mul hεℓ hεℓ (mul_nonneg hε.le hD.le) hℓ0.le]
  have hc0 : 0 ≤ (1 - τ) * (3 * ε ^ 2 * Metric.diam (A : Set R2d) / 64) :=
    mul_nonneg (by linarith) (by positivity)
  obtain ⟨hU, hC⟩ := h.kthm_counts hs hℓ8 hεℓ hc0 (by linarith)
  obtain ⟨D, hDd⟩ : ∃ D, D = Metric.diam (A : Set R2d) := ⟨_, rfl⟩
  rw [← hDd] at hU hC ⊢
  have eU : ε * D / 4 * ((1 - τ) * (3 * ε ^ 2 * D / 64)) = 3 / 256 * (1 - τ) * ε ^ 3 * D ^ 2 := by ring
  have eC : ε * D / 8 * ((1 - τ) * (3 * ε ^ 2 * D / 64)) = 3 / 512 * (1 - τ) * ε ^ 3 * D ^ 2 := by ring
  rw [eU] at hU
  rw [eC] at hC
  exact ⟨hU, hC⟩
theorem kthm_exists_N {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 8 / η ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) ∧
      (128 / (ε ^ 2 * η)) ^ 4 + 2 ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = 128 / (ε ^ 2 * η) := ⟨_, rfl⟩
  rw [← hYd]
  have hY0 : 0 < Y := by
    rw [hYd]
    positivity
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = max (8 / η) (Y ^ 4 + 2) := ⟨_, rfl⟩
  have hK1 : 8 / η ≤ K := by
    rw [hKd]
    exact le_max_left _ _
  have hK2 : Y ^ 4 + 2 ≤ K := by
    rw [hKd]
    exact le_max_right _ _
  have hK0 : 0 < K := by linarith [pow_pos hY0 4]
  refine ⟨Nat.ceil (K ^ 2), fun n hn => ?_⟩
  have hnK : K ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsK : K ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by
    rw [Real.le_sqrt' hK0, le_div_iff₀ hpi0]
    linarith [mul_le_mul_of_nonneg_right hnK hpi0.le,
      mul_nonneg hn0 (by linarith : (0 : ℝ) ≤ 2 * Real.sqrt 3 - Real.pi)]
  exact ⟨hK1.trans hsK, hK2.trans hsK⟩
theorem IsLexMinimalOptimum.theoremK_frac_of_large (hBon : Bonnesen) {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) {v w : R2d} (hs : IsEdgeT A v w) {ε η : ℝ} (hε : 0 < ε)
    (hεℓ : ε * Metric.diam (A : Set R2d) ≤ dist v w) (hη : 0 < η) (hη1 : η ≤ 1)
    (hsY : (128 / (ε ^ 2 * η)) ^ 4 + 2 ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)) :
    3 / 512 * (1 - η / 2) * ε ^ 3 * Metric.diam (A : Set R2d) ^ 2 ≤ ((core A).card : ℝ) := by
  have hℓ0 : 0 < dist v w := dist_pos.2 hs.2.2.1
  have hℓD : dist v w ≤ Metric.diam (A : Set R2d) :=
    dist_le_diam A v w (diamPoints_subset A hs.1) (diamPoints_subset A hs.2.1)
  have hD : 0 < Metric.diam (A : Set R2d) := lt_of_lt_of_le hℓ0 hℓD
  obtain ⟨hy, hy4, -, -⟩ := h.1.1.hull_bounds_quarter hBon hD
  have hlow := h.1.1.sqrt_sub_two_le_diam
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = 128 / (ε ^ 2 * η) := ⟨_, rfl⟩
  rw [← hYd] at hsY
  have hne : ε ^ 2 * η ≠ 0 := by positivity
  have hYη : η * (ε ^ 2 * Y) = 128 := by
    rw [hYd, show η * (ε ^ 2 * (128 / (ε ^ 2 * η))) = 128 / (ε ^ 2 * η) * (ε ^ 2 * η) by ring,
      div_mul_cancel₀ _ hne]
  have hyY : Y ≤ Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) :=
    kthm_le_of_pow_four hy.le (by rw [hy4]; linarith)
  have hηε : 0 ≤ η * ε ^ 2 := mul_nonneg hη.le (sq_nonneg ε)
  have hth : 64 ≤ η / 2 * (ε ^ 2 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4)) := by
    linarith [mul_le_mul_of_nonneg_left hyY hηε]
  exact (h.theoremK_frac hBon hs hε hεℓ (by linarith) hth).2
theorem kthm_frac_ge {η s : ℝ} (hη : 0 < η) (hs8 : 8 / η ≤ s) : 1 - η / 2 ≤ 1 - 4 / s := by
  have hs_pos : 0 < s := lt_of_lt_of_le (div_pos (by norm_num) hη) hs8
  have h8 := (div_le_iff₀ hη).1 hs8
  have h10 : 4 / s ≤ η / 2 := by
    rw [div_le_iff₀ hs_pos]
    linarith
  linarith
theorem kthm_asym_arith {ε η nR t D C : ℝ} (hε : 0 < ε) (hη1 : η < 1) (hn0 : 0 ≤ nR)
    (hat : 1 - η / 2 ≤ t) (hQ : nR * t ≤ 907 / 1000 * D ^ 2)
    (hC : 3 / 512 * (1 - η / 2) * ε ^ 3 * D ^ 2 ≤ C) :
    ε ^ 3 / 155 * nR * (1 - η) ≤ C := by
  obtain ⟨a, had⟩ : ∃ a : ℝ, a = 1 - η / 2 := ⟨_, rfl⟩
  rw [← had] at hat hC
  have ha0 : 0 ≤ a := by
    rw [had]
    linarith
  have s1 : 1 - η ≤ a * a := by
    rw [had]
    linarith [sq_nonneg η]
  have s2 : a * a ≤ a * t := mul_le_mul_of_nonneg_left hat ha0
  have s3 : nR * (1 - η) ≤ nR * (a * t) := mul_le_mul_of_nonneg_left (s1.trans s2) hn0
  have s4 : a * (nR * t) ≤ a * (907 / 1000 * D ^ 2) := mul_le_mul_of_nonneg_left hQ ha0
  have hε3 : 0 ≤ ε ^ 3 := pow_nonneg hε.le 3
  have s5 : nR * (1 - η) ≤ 907 / 1000 * a * D ^ 2 := by linarith
  have s6 := mul_le_mul_of_nonneg_left s5 hε3
  have s7 : 0 ≤ a * ε ^ 3 * D ^ 2 := mul_nonneg (mul_nonneg ha0 hε3) (sq_nonneg D)
  linarith
theorem theoremK_asymptotic (hBon : Bonnesen) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset R2d, IsLexMinimalOptimum n A → ∀ v w : R2d, IsEdgeT A v w →
      ε * Metric.diam (A : Set R2d) ≤ dist v w → ε ^ 3 / 155 * n * (1 - η) ≤ ((core A).card : ℝ) := by
  rcases le_or_gt 1 η with hη1 | hη1
  · refine ⟨0, fun n _ A _ v w _ _ => ?_⟩
    have h1 : ε ^ 3 / 155 * (n : ℝ) * (1 - η) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h2 : (0 : ℝ) ≤ ((core A).card : ℝ) := Nat.cast_nonneg _
    linarith
  · obtain ⟨N, hN⟩ := kthm_exists_N hε hη
    refine ⟨N, fun n hn A h v w hs hεℓ => ?_⟩
    obtain ⟨hs8, hsY⟩ := hN n hn
    have hC := h.theoremK_frac_of_large hBon hs hε hεℓ hη hη1.le hsY
    have hQ := kthm_frac_le_of_pi h.1.1.kthm_n_frac_le
    exact kthm_asym_arith hε hη1 (Nat.cast_nonneg n) (kthm_frac_ge hη hs8) hQ hC
theorem xcap_of_core_lt (hBon : Bonnesen) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset R2d, IsLexMinimalOptimum n A →
      ((core A).card : ℝ) < ε ^ 3 / 310 * n → ∀ v w : R2d, IsEdgeT A v w →
        dist v w < ε * Metric.diam (A : Set R2d) := by
  obtain ⟨N, hN⟩ := theoremK_asymptotic hBon hε (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨N, fun n hn A h hC v w hs => ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have h1 := hN n hn A h v w hs hcon
  have e : ε ^ 3 / 155 * (n : ℝ) * (1 - 1 / 2) = ε ^ 3 / 310 * n := by ring
  rw [e] at h1
  linarith
end Erdos99Lean
end

section -- Erdos99Lean.Z5Rim
open scoped EuclideanGeometry
open scoped Classical
open scoped Pointwise
namespace Erdos99Lean
theorem ball_subset_hull {A : Finset R2d} {p : R2d} (hp : p ∈ A) :
    Metric.ball p (Metric.infDist p (frontier (convexHull ℝ (A : Set R2d)))) ⊆ convexHull ℝ (A : Set R2d) :=
  ball_subset_of_le_infDist_frontier (subset_convexHull ℝ _ (Finset.mem_coe.2 hp)) le_rfl
theorem two_mul_infDist_le_diam {A : Finset R2d} {p : R2d} (hp : p ∈ A) :
    2 * Metric.infDist p (frontier (convexHull ℝ (A : Set R2d))) ≤ Metric.diam (A : Set R2d) := by
  by_contra hlt
  push Not at hlt
  have hball := ball_subset_hull hp
  have hbdd := (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded
  have hd0 : 0 ≤ Metric.infDist p (frontier (convexHull ℝ (A : Set R2d))) := Metric.infDist_nonneg
  generalize Metric.infDist p (frontier (convexHull ℝ (A : Set R2d))) = d at hball hlt hd0
  have hD0 : 0 ≤ Metric.diam (A : Set R2d) := Metric.diam_nonneg
  obtain ⟨e, he⟩ := exists_norm_eq R2d (zero_le_one (α := ℝ))
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (Metric.diam (A : Set R2d) / 2 + d) / 2 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have htd : t < d := by rw [ht]; linarith
  have h2t : (0 : ℝ) ≤ 2 * t := by linarith
  have h1 : p + t • e ∈ convexHull ℝ (A : Set R2d) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, show p + t • e - p = t • e by abel, norm_smul, Real.norm_eq_abs, he, mul_one,
      abs_of_nonneg ht0]
    exact htd
  have h2 : p - t • e ∈ convexHull ℝ (A : Set R2d) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, show p - t • e - p = -(t • e) by abel, norm_neg, norm_smul, Real.norm_eq_abs, he,
      mul_one, abs_of_nonneg ht0]
    exact htd
  have h3 := Metric.dist_le_diam_of_mem hbdd h1 h2
  rw [convexHull_diam, dist_eq_norm, show p + t • e - (p - t • e) = (2 * t) • e by module, norm_smul, Real.norm_eq_abs,
    he, mul_one, abs_of_nonneg h2t] at h3
  rw [ht] at h3
  linarith
noncomputable def omegaRattlers (A : Finset R2d) : Finset R2d :=
  rattlers A \ (rattlers A).filter (fun x => x ∉ omegaStar A)
theorem omegaRattlers_subset_omegaStar (A : Finset R2d) :
    ((omegaRattlers A : Finset R2d) : Set R2d) ⊆ omegaStar A := by
  intro y hy
  rw [Finset.mem_coe] at hy
  unfold omegaRattlers at hy
  rw [Finset.mem_sdiff, Finset.mem_filter] at hy
  by_contra hyo
  exact hy.2 ⟨hy.1, hyo⟩
theorem omegaRattlers_subset (A : Finset R2d) : omegaRattlers A ⊆ A := by
  intro y hy
  unfold omegaRattlers at hy
  exact ((mem_rattlers A y).1 (Finset.mem_sdiff.1 hy).1).1
theorem exists_unit_sep {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) (hΩ : (omegaStar A).Nonempty)
    {Y : Finset R2d} (hY : (Y : Set R2d) ⊆ omegaStar A) {p : R2d} (hp : p ∈ core A) :
    ∃ u : R2d, ‖u‖ = 1 ∧ ∀ y ∈ Y, inner ℝ u (y - p) ≤ 0 := by
  have hpY : p ∉ convexHull ℝ (Y : Set R2d) := by
    intro hpc
    have hmf := mainFace_spec h hΩ
    have hpf : Erdos99.toC p ∈ mainFace A := hmf.2 p (convexHull_mono hY hpc)
    have hf := hmf.1
    unfold coreFaces unitFaces at hf
    have hdr := (mem_coreDrawingR A p).2 (Or.inl hp)
    unfold coreDrawingR at hdr
    exact face_subset_compl' hf hpf hdr
  obtain ⟨f, c0, hfY, hfp⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (Y : Set R2d))
    (Y.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hpY
  have hwf : ∀ x : R2d, inner ℝ ((InnerProductSpace.toDual ℝ R2d).symm f) x = f x :=
    fun x => InnerProductSpace.toDual_symm_apply
  have hneg : ∀ y ∈ Y, inner ℝ ((InnerProductSpace.toDual ℝ R2d).symm f) (y - p) < 0 := by
    intro y hy
    rw [inner_sub_right, hwf, hwf]
    have := hfY y (subset_convexHull ℝ _ (Finset.mem_coe.2 hy))
    linarith
  generalize (InnerProductSpace.toDual ℝ R2d).symm f = w at hneg
  by_cases hw0 : w = 0
  · obtain ⟨e, he⟩ := exists_norm_eq R2d (zero_le_one (α := ℝ))
    refine ⟨e, he, fun y hy => ?_⟩
    have := hneg y hy
    rw [hw0, inner_zero_left] at this
    exact absurd this (lt_irrefl 0)
  · refine ⟨‖w‖⁻¹ • w, ?_, fun y hy => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    · rw [real_inner_smul_left]
      have h1 := inv_nonneg.2 (norm_nonneg w)
      have h2 := (hneg y hy).le
      nlinarith
theorem volume_ball_le_halfDisc (p u : R2d) (hu : ‖u‖ = 1) {d w : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w) :
    MeasureTheory.volume (Metric.ball p d) ≤
      MeasureTheory.volume (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) +
      MeasureTheory.volume (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) +
      ENNReal.ofReal (4 * d * w + Real.pi * w ^ 2) := by
  have hKm : MeasurableSet (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) :=
    Metric.isOpen_ball.measurableSet.inter
      (isClosed_le continuous_const (continuous_const.inner (continuous_id.sub continuous_const))).measurableSet
  have hvn : ‖Erdos99.rot u‖ = 1 := by rw [norm_rot, hu]
  have hK'vol : MeasureTheory.volume ((LinearIsometryEquiv.neg ℝ (E := R2d)) ⁻¹'
      ((fun z => (2 : ℝ) • p + z) ⁻¹' (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}))) =
      MeasureTheory.volume (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) := by
    rw [(LinearIsometryEquiv.neg ℝ (E := R2d)).measurePreserving.measure_preimage
      (hKm.preimage (measurable_const_add _)).nullMeasurableSet, MeasureTheory.measure_preimage_add]
  have hlen : walkLength (twoWalk (p - d • Erdos99.rot u) (p + d • Erdos99.rot u)) 1 = 2 * d := by
    unfold walkLength
    rw [Finset.sum_range_one, twoWalk_zero, zero_add, twoWalk_one, dist_eq_norm,
      show p - d • Erdos99.rot u - (p + d • Erdos99.rot u) = (-(2 * d)) • Erdos99.rot u by module, norm_smul,
      Real.norm_eq_abs, hvn, mul_one, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * d)]
  have hSvol : MeasureTheory.volume (walkTube (twoWalk (p - d • Erdos99.rot u) (p + d • Erdos99.rot u)) 1 w) ≤
      ENNReal.ofReal (4 * d * w + Real.pi * w ^ 2) := by
    have := volume_walkTube_le (twoWalk (p - d • Erdos99.rot u) (p + d • Erdos99.rot u)) hw 1
    rw [hlen] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    ring
  have hcover : Metric.ball p d ⊆ (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) ∪
      ((LinearIsometryEquiv.neg ℝ (E := R2d)) ⁻¹'
        ((fun z => (2 : ℝ) • p + z) ⁻¹' (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}))) ∪
      walkTube (twoWalk (p - d • Erdos99.rot u) (p + d • Erdos99.rot u)) 1 w := by
    intro z hz
    have hz' : dist z p < d := hz
    by_cases h1 : w ≤ inner ℝ u (z - p)
    · exact Or.inl (Or.inl ⟨hz, h1⟩)
    by_cases h2 : inner ℝ u (z - p) ≤ -w
    · refine Or.inl (Or.inr ?_)
      show (2 : ℝ) • p + -z ∈ Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}
      have e : (2 : ℝ) • p + -z - p = -(z - p) := by module
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, e, norm_neg, ← dist_eq_norm]
        exact hz'
      · show w ≤ inner ℝ u ((2 : ℝ) • p + -z - p)
        rw [e, inner_neg_right]
        linarith
    · refine Or.inr ?_
      push Not at h1 h2
      have hsq := norm_sq_eq_frame hu (z - p)
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = inner ℝ (Erdos99.rot u) (z - p) := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : ℝ, b = inner ℝ u (z - p) := ⟨_, rfl⟩
      rw [← ha, ← hb] at hsq
      rw [← hb] at h1 h2
      have hnorm : ‖z - p‖ < d := by rw [← dist_eq_norm]; exact hz'
      have hmul := mul_self_lt_mul_self (norm_nonneg (z - p)) hnorm
      have ha2 : a ^ 2 < d ^ 2 := by nlinarith [sq_nonneg b]
      have habs : |a| < d := abs_lt_of_sq_lt_sq ha2 hd
      have hd0 : 0 < d := lt_of_le_of_lt (abs_nonneg a) habs
      obtain ⟨ha1, ha3⟩ := abs_lt.1 habs
      have h2d : (2 : ℝ) * d ≠ 0 := (mul_pos two_pos hd0).ne'
      have e1 : (d - a) / (2 * d) + (d + a) / (2 * d) = 1 := by
        rw [← add_div, div_eq_one_iff_eq h2d]
        ring
      have e2 : ((d + a) / (2 * d) - (d - a) / (2 * d)) * d = a := by
        rw [← sub_div, div_mul_eq_mul_div, div_eq_iff h2d]
        ring
      have hseg : p + a • Erdos99.rot u ∈ segment ℝ (p - d • Erdos99.rot u) (p + d • Erdos99.rot u) := by
        refine ⟨(d - a) / (2 * d), (d + a) / (2 * d), div_nonneg (by linarith) (by linarith),
          div_nonneg (by linarith) (by linarith), e1, ?_⟩
        calc ((d - a) / (2 * d)) • (p - d • Erdos99.rot u) + ((d + a) / (2 * d)) • (p + d • Erdos99.rot u)
            = ((d - a) / (2 * d) + (d + a) / (2 * d)) • p +
              (((d + a) / (2 * d) - (d - a) / (2 * d)) * d) • Erdos99.rot u := by module
          _ = p + a • Erdos99.rot u := by rw [e1, e2, one_smul]
      have hn2 : ‖(z - p) - a • Erdos99.rot u‖ ^ 2 = b ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (Erdos99.rot u) (z - p), ← ha, norm_smul,
          Real.norm_eq_abs, hvn, mul_one, sq_abs, hsq]
        ring
      have hb2 : b ^ 2 ≤ w ^ 2 := by nlinarith
      have hdist : dist z (p + a • Erdos99.rot u) ≤ w := by
        rw [dist_eq_norm, show z - (p + a • Erdos99.rot u) = (z - p) - a • Erdos99.rot u by abel]
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hw two_ne_zero).1 (hn2 ▸ hb2)
      refine ⟨0, Nat.zero_lt_one, p + a • Erdos99.rot u, ?_, hdist⟩
      rw [twoWalk_zero, zero_add, twoWalk_one]
      exact hseg
  calc MeasureTheory.volume (Metric.ball p d)
      ≤ MeasureTheory.volume ((Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) ∪
          ((LinearIsometryEquiv.neg ℝ (E := R2d)) ⁻¹'
            ((fun z => (2 : ℝ) • p + z) ⁻¹' (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}))) ∪
          walkTube (twoWalk (p - d • Erdos99.rot u) (p + d • Erdos99.rot u)) 1 w) :=
        MeasureTheory.measure_mono hcover
    _ ≤ MeasureTheory.volume ((Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) ∪
          ((LinearIsometryEquiv.neg ℝ (E := R2d)) ⁻¹'
            ((fun z => (2 : ℝ) • p + z) ⁻¹' (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)})))) +
        MeasureTheory.volume (walkTube (twoWalk (p - d • Erdos99.rot u) (p + d • Erdos99.rot u)) 1 w) :=
        MeasureTheory.measure_union_le _ _
    _ ≤ MeasureTheory.volume (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}) +
          MeasureTheory.volume ((LinearIsometryEquiv.neg ℝ (E := R2d)) ⁻¹'
            ((fun z => (2 : ℝ) • p + z) ⁻¹' (Metric.ball p d ∩ {z | w ≤ inner ℝ u (z - p)}))) +
        MeasureTheory.volume (walkTube (twoWalk (p - d • Erdos99.rot u) (p + d • Erdos99.rot u)) 1 w) := add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
    _ ≤ _ := by
        rw [hK'vol]
        exact add_le_add le_rfl hSvol
theorem card_add_volume_halfDisc_le {A Y : Finset R2d} (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    (hYA : Y ⊆ A) {p u : R2d} (hp : p ∈ A) (hu : ‖u‖ = 1) (hY : ∀ y ∈ Y, inner ℝ u (y - p) ≤ 0) :
    ENNReal.ofReal ((Y.card : ℝ) * (Real.sqrt 3 / 2)) +
      MeasureTheory.volume (Metric.ball p (Metric.infDist p (frontier (convexHull ℝ (A : Set R2d)))) ∩
        {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)}) ≤
    ENNReal.ofReal (Real.pi * (Metric.diam (A : Set R2d) + 2 * (Real.sqrt 3 / 3)) ^ 2 / 4) := by
  have hr0 : (0 : ℝ) ≤ Real.sqrt 3 / 3 := by positivity
  have hHm : MeasurableSet {z : R2d | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)} :=
    (isClosed_le continuous_const (continuous_const.inner (continuous_id.sub continuous_const))).measurableSet
  have hcK := A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hTc : IsCompact (convexHull ℝ (A : Set R2d) + Metric.closedBall (0 : R2d) (Real.sqrt 3 / 3)) :=
    hcK.add (isCompact_closedBall 0 _)
  have hTne : (convexHull ℝ (A : Set R2d) + Metric.closedBall (0 : R2d) (Real.sqrt 3 / 3)).Nonempty :=
    ⟨p + 0, Set.add_mem_add (subset_convexHull ℝ _ (Finset.mem_coe.2 hp)) (Metric.mem_closedBall_self hr0)⟩
  have hTd : ∀ x ∈ convexHull ℝ (A : Set R2d) + Metric.closedBall (0 : R2d) (Real.sqrt 3 / 3),
      ∀ y ∈ convexHull ℝ (A : Set R2d) + Metric.closedBall (0 : R2d) (Real.sqrt 3 / 3),
      dist x y ≤ Metric.diam (A : Set R2d) + 2 * (Real.sqrt 3 / 3) := by
    intro x hx y hy
    obtain ⟨x1, hx1, b1, hb1, rfl⟩ := Set.mem_add.1 hx
    obtain ⟨x2, hx2, b2, hb2, rfl⟩ := Set.mem_add.1 hy
    have h1 := Metric.dist_le_diam_of_mem hcK.isBounded hx1 hx2
    rw [convexHull_diam] at h1
    have hb1' := Metric.mem_closedBall.1 hb1
    have hb2' := Metric.mem_closedBall.1 hb2
    rw [dist_comm] at hb2'
    have h2 : dist b1 b2 ≤ Real.sqrt 3 / 3 + Real.sqrt 3 / 3 :=
      (dist_triangle b1 0 b2).trans (add_le_add hb1' hb2')
    calc dist (x1 + b1) (x2 + b2) ≤ dist x1 x2 + dist b1 b2 := dist_add_add_le _ _ _ _
      _ ≤ _ := by linarith
  have hD0 : (0 : ℝ) ≤ Metric.diam (A : Set R2d) + 2 * (Real.sqrt 3 / 3) := add_nonneg Metric.diam_nonneg (by positivity)
  have hvolT := E99.DensityBound.volume_le_of_isCompact hTc hTne hD0 hTd
  have hcells : ∀ y ∈ Y, E99.DensityBound.voronoiCell A y ⊆
      (convexHull ℝ (A : Set R2d) + Metric.closedBall (0 : R2d) (Real.sqrt 3 / 3)) \
        {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)} := by
    intro y hy z hz
    have hzy := dist_lt_of_mem_voronoiCell hz
    refine ⟨Set.mem_add.2 ⟨y, subset_convexHull ℝ _ (Finset.mem_coe.2 (hYA hy)), z - y, ?_, by abel⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact hzy.le
    · intro hzH
      have hzH' : Real.sqrt 3 / 3 ≤ inner ℝ u (z - p) := hzH
      rw [show z - p = (z - y) + (y - p) by abel, inner_add_right] at hzH'
      have h1 : inner ℝ u (z - y) ≤ ‖u‖ * ‖z - y‖ := real_inner_le_norm _ _
      rw [hu, one_mul, ← dist_eq_norm] at h1
      linarith [hY y hy]
  have hcount := card_mul_le_volume hsep hYA hcells
  have hsub : Metric.ball p (Metric.infDist p (frontier (convexHull ℝ (A : Set R2d)))) ∩
      {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)} ⊆
      (convexHull ℝ (A : Set R2d) + Metric.closedBall (0 : R2d) (Real.sqrt 3 / 3)) ∩
        {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)} :=
    fun z hz => ⟨Set.mem_add.2 ⟨z, ball_subset_hull hp hz.1, 0, Metric.mem_closedBall_self hr0, add_zero z⟩, hz.2⟩
  calc _ ≤ MeasureTheory.volume ((convexHull ℝ (A : Set R2d) + Metric.closedBall (0 : R2d) (Real.sqrt 3 / 3)) \
          {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)}) +
        MeasureTheory.volume ((convexHull ℝ (A : Set R2d) + Metric.closedBall (0 : R2d) (Real.sqrt 3 / 3)) ∩
          {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)}) := add_le_add hcount (MeasureTheory.measure_mono hsub)
    _ = MeasureTheory.volume (convexHull ℝ (A : Set R2d) + Metric.closedBall (0 : R2d) (Real.sqrt 3 / 3)) :=
        MeasureTheory.measure_sdiff_add_inter _ hHm
    _ ≤ _ := hvolT
theorem z5_arith {d D c t N m : ℝ} (hd : 0 ≤ d) (hdD : 2 * d ≤ D) (hc : 0 ≤ c) (hN : 0 ≤ N) (ht0 : 0 ≤ t)
    (h1 : Real.pi * d ^ 2 ≤ m + m + (4 * d * (Real.sqrt 3 / 3) + Real.pi * (Real.sqrt 3 / 3) ^ 2))
    (h2 : N * (Real.sqrt 3 / 2) + m ≤ Real.pi * (D + 2 * (Real.sqrt 3 / 3)) ^ 2 / 4)
    (hD : D ≤ Real.sqrt (2 * Real.sqrt 3 * (N + t + c) / Real.pi) + 2 / Real.sqrt 3)
    (ht : t < 150 * D * Real.sqrt c + 30 * c + 44 * D + 17 * Real.sqrt c + 3) :
    d ^ 2 < 83 * D * Real.sqrt c + 18 * c + 27 * D + 10 * Real.sqrt c + 2 := by
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hslt : Real.sqrt 3 < 1.7321 := by nlinarith
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  have hD0 : 0 ≤ D := by linarith
  have hDc : 0 ≤ D * Real.sqrt c := mul_nonneg hD0 hsc
  have h13 : Real.sqrt 3 / 3 * (Real.sqrt 3 / 3) = 1 / 3 := by
    rw [div_mul_div_comm, hs]
    norm_num
  by_cases hcase : D < 2 * (Real.sqrt 3 / 3)
  · have hdlt : d < Real.sqrt 3 / 3 := by linarith
    have hdd := mul_self_lt_mul_self hd hdlt
    nlinarith
  · push Not at hcase
    have h2s : 2 / Real.sqrt 3 = 2 * (Real.sqrt 3 / 3) := by
      rw [div_eq_iff hs0.ne']
      nlinarith
    rw [h2s] at hD
    have hnn : 0 ≤ 2 * Real.sqrt 3 * (N + t + c) / Real.pi :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs0.le) (by linarith)) Real.pi_pos.le
    have hSsq := Real.mul_self_sqrt hnn
    have hS0 := Real.sqrt_nonneg (2 * Real.sqrt 3 * (N + t + c) / Real.pi)
    have hDS : D - 2 * (Real.sqrt 3 / 3) ≤ Real.sqrt (2 * Real.sqrt 3 * (N + t + c) / Real.pi) := by linarith
    have hsq := mul_self_le_mul_self (by linarith) hDS
    have hSsq' : Real.pi * (2 * Real.sqrt 3 * (N + t + c) / Real.pi) = 2 * Real.sqrt 3 * (N + t + c) := by
      field_simp
    have hF1 : Real.pi * ((D - 2 * (Real.sqrt 3 / 3)) * (D - 2 * (Real.sqrt 3 / 3))) ≤
        2 * Real.sqrt 3 * (N + t + c) := by
      calc Real.pi * ((D - 2 * (Real.sqrt 3 / 3)) * (D - 2 * (Real.sqrt 3 / 3)))
          ≤ Real.pi * (Real.sqrt (2 * Real.sqrt 3 * (N + t + c) / Real.pi) *
              Real.sqrt (2 * Real.sqrt 3 * (N + t + c) / Real.pi)) :=
            mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
        _ = _ := by rw [hSsq, hSsq']
    have hps : Real.pi * Real.sqrt 3 ≤ 3.1416 * 1.7321 := mul_le_mul hpi2.le hslt.le hs0.le (by norm_num)
    have hpss : Real.pi * (Real.sqrt 3 * Real.sqrt 3) = Real.pi * 3 := by rw [hs]
    have F3 : Real.sqrt 3 * t < Real.sqrt 3 * (150 * D * Real.sqrt c + 30 * c + 44 * D + 17 * Real.sqrt c + 3) :=
      mul_lt_mul_of_pos_left ht hs0
    have F4 : d * Real.sqrt 3 ≤ (D / 2) * Real.sqrt 3 := mul_le_mul_of_nonneg_right (by linarith) hs0.le
    have P1 : 0 ≤ (83 * Real.pi - 150 * Real.sqrt 3) * (D * Real.sqrt c) := mul_nonneg (by linarith) hDc
    have P2 : 0 ≤ (18 * Real.pi - 31 * Real.sqrt 3) * c := mul_nonneg (by linarith) hc
    have P3 : 0 ≤ (27 * Real.pi - 44 * Real.sqrt 3 - 4 / 3 * (Real.pi * Real.sqrt 3) - 2 / 3 * Real.sqrt 3) * D :=
      mul_nonneg (by linarith) hD0
    have P4 : 0 ≤ (10 * Real.pi - 17 * Real.sqrt 3) * Real.sqrt c := mul_nonneg (by linarith) hsc
    have P5 : 0 ≤ 2 * Real.pi - 3 * Real.sqrt 3 - Real.pi / 3 := by linarith
    have key : Real.pi * d ^ 2 <
        Real.pi * (83 * D * Real.sqrt c + 18 * c + 27 * D + 10 * Real.sqrt c + 2) := by
      nlinarith [h1, h2, hF1, hpss, F3, F4, P1, P2, P3, P4, P5]
    exact lt_of_mul_lt_mul_left key Real.pi_pos.le
theorem infDist_sq_lt_z5Bound (hR7 : RattlerFaceSeven) {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    (hΩ : (omegaStar A).Nonempty) {p : R2d} (hp : p ∈ core A) :
    Metric.infDist p (frontier (convexHull ℝ (A : Set R2d))) ^ 2 < z5Bound A := by
  have hpA : p ∈ A := core_subset A hp
  obtain ⟨u, hu, hsepY⟩ := exists_unit_sep h hΩ (omegaRattlers_subset_omegaStar A) hp
  have hd0 : 0 ≤ Metric.infDist p (frontier (convexHull ℝ (A : Set R2d))) := Metric.infDist_nonneg
  have hr0 : (0 : ℝ) ≤ Real.sqrt 3 / 3 := by positivity
  have h4 := volume_ball_le_halfDisc p u hu hd0 hr0
  have h5 := card_add_volume_halfDisc_le h.1.1.sep (omegaRattlers_subset A) hpA hu hsepY
  have h2d := two_mul_infDist_le_diam hpA
  have hZ4 : (((rattlers A).filter (fun x => x ∉ omegaStar A)).card : ℝ) < nThinBound A :=
    z4aAt_of_rattlerFaceSeven hR7 h
  unfold nThinBound at hZ4
  have hDU : Metric.diam (A : Set R2d) ≤
      Real.sqrt (2 * Real.sqrt 3 * (A.card : ℝ) / Real.pi) + 2 / Real.sqrt 3 := diamUpper n A h.1.1
  have hc1 : (omegaRattlers A).card + ((rattlers A).filter (fun x => x ∉ omegaStar A)).card =
      (rattlers A).card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hc2 := card_rattlers_add_core h.1.1
  have hc3 : A.card = n := h.1.1.1
  have hcardN : A.card = (omegaRattlers A).card + ((rattlers A).filter (fun x => x ∉ omegaStar A)).card +
      (core A).card := by omega
  have hcardR : ((A.card : ℕ) : ℝ) = ((omegaRattlers A).card : ℝ) +
      (((rattlers A).filter (fun x => x ∉ omegaStar A)).card : ℝ) + ((core A).card : ℝ) := by
    rw [hcardN]
    push_cast
    ring
  rw [hcardR] at hDU
  generalize Metric.infDist p (frontier (convexHull ℝ (A : Set R2d))) = d at h4 h5 h2d hd0 ⊢
  have hmfin : MeasureTheory.volume (Metric.ball p d ∩ {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)}) ≠ ⊤ :=
    ((MeasureTheory.measure_mono Set.inter_subset_left).trans_lt MeasureTheory.measure_ball_lt_top).ne
  generalize MeasureTheory.volume (Metric.ball p d ∩ {z | Real.sqrt 3 / 3 ≤ inner ℝ u (z - p)}) = M at h4 h5 hmfin
  have hX : (0 : ℝ) ≤ 4 * d * (Real.sqrt 3 / 3) + Real.pi * (Real.sqrt 3 / 3) ^ 2 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0) hr0) (mul_nonneg Real.pi_pos.le (sq_nonneg _))
  have hMM : M + M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hmfin, hmfin⟩
  have h4r := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hMM, ENNReal.ofReal_ne_top⟩) h4
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_add hMM ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hmfin hmfin, ENNReal.toReal_ofReal hX, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hd0, ENNReal.toReal_ofReal Real.pi_pos.le] at h4r
  have hY0 : (0 : ℝ) ≤ ((omegaRattlers A).card : ℝ) * (Real.sqrt 3 / 2) := by positivity
  have hB0 : (0 : ℝ) ≤ Real.pi * (Metric.diam (A : Set R2d) + 2 * (Real.sqrt 3 / 3)) ^ 2 / 4 := by positivity
  have h5r := ENNReal.toReal_mono ENNReal.ofReal_ne_top h5
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hmfin, ENNReal.toReal_ofReal hY0, ENNReal.toReal_ofReal hB0] at h5r
  unfold z5Bound
  exact z5_arith hd0 h2d (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) h5r hDU hZ4
theorem z5At_of_rattlerFaceSeven (hR7 : RattlerFaceSeven) {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) :
    Z5At A := by
  intro hΩ
  by_cases hne : (core A).Nonempty
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (core A)
      (fun v => Metric.infDist v (frontier (convexHull ℝ (A : Set R2d)))) hne
    exact ⟨_, infDist_sq_lt_z5Bound hR7 h hΩ hp, hmax⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, ?_, ?_⟩
    · have hD0 : 0 ≤ Metric.diam (A : Set R2d) := Metric.diam_nonneg
      have hsc : 0 ≤ Real.sqrt ((core A).card : ℝ) := Real.sqrt_nonneg _
      have hc0 : (0 : ℝ) ≤ ((core A).card : ℝ) := Nat.cast_nonneg _
      have hDc := mul_nonneg hD0 hsc
      unfold z5Bound
      nlinarith
    · intro v hv
      rw [hne] at hv
      exact absurd hv (Finset.notMem_empty v)
theorem z5Rim_of_rattlerFaceSeven (hR7 : RattlerFaceSeven) : Z5Rim :=
  fun _ _ h => z5At_of_rattlerFaceSeven hR7 h
theorem isCaseH_of_lexMin_seq_LC12 (hR7 : RattlerFaceSeven) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric)
    {ν : ℕ → ℕ} {A : ℕ → Finset R2d} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq_LC10 hR7 (z5Rim_of_rattlerFaceSeven hR7) hK5 hRF hIso hν hA hδ
theorem caseH_of_not_G3oLex_LC12 (hR7 : RattlerFaceSeven) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LC10 hR7 (z5Rim_of_rattlerFaceSeven hR7) hK5 hRF hIso hG
end Erdos99Lean
end
