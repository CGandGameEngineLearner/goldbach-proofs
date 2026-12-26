import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part050
import Conjectures.Erdos.P99.Part053
import Conjectures.Erdos.P99.Part061
import Conjectures.Erdos.P99.Part066
import Conjectures.Erdos.P99.Part067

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

section -- E99Hoop.Slim.W3.ZeroQ
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Tree_ E99Hoop.Slim.S04
namespace E99Hoop.Slim.W3
noncomputable section
theorem shortZ_cast (S D b : ℚ) : (shortZ S D b).cast = shortZ (S : ℝ) (D : ℝ) (b : ℝ) := by
  rw [shortZ, mkSB_cast, shortZ]
  push_cast
  rfl
theorem farZ_cast (S D t l : ℚ) : (farZ S D t l).cast = farZ (S : ℝ) (D : ℝ) (t : ℝ) (l : ℝ) := by
  rw [farZ, mkSB_cast, farZ]
  push_cast
  rfl
theorem shortZ_U (S D b : ℚ) : (((shortZ S D b).U : ℚ) : ℝ) = (shortZ (S : ℝ) (D : ℝ) (b : ℝ)).U := congrArg SB.U (shortZ_cast S D b)
theorem farZ_U (S D t l : ℚ) : (((farZ S D t l).U : ℚ) : ℝ) = (farZ (S : ℝ) (D : ℝ) (t : ℝ) (l : ℝ)).U := congrArg SB.U (farZ_cast S D t l)
theorem sZ_cast (D b : ℚ) : (sZ D b).cast = sZ (D : ℝ) (b : ℝ) := by
  have h := shortZ_U 1 D b
  rw [Rat.cast_one] at h
  rw [sZ, shortZ_cast, slow_cast, h, sZ]
  push_cast
  rfl
theorem fZ_cast (D t l : ℚ) : (fZ D t l).cast = fZ (D : ℝ) (t : ℝ) (l : ℝ) := by
  have h := farZ_U 1 D t l
  rw [Rat.cast_one] at h
  rw [fZ, farZ_cast, slow_cast, h, fZ]
  push_cast
  rfl
theorem rnZ_cast (θ x₀ x₁ y₀ y₁ z₀ z₁ : ℚ) :
    (rnZ θ x₀ x₁ y₀ y₁ z₀ z₁).cast = rnZ (θ : ℝ) (x₀ : ℝ) (x₁ : ℝ) (y₀ : ℝ) (y₁ : ℝ) (z₀ : ℝ) (z₁ : ℝ) := by
  simp only [rnZ, RN.cast, sZ_cast, fZ_cast]
  push_cast
  rfl
theorem seg_cast (m₀ m₁ L t₀ t₁ : ℚ) : ((seg m₀ m₁ L t₀ t₁ : ℚ) : ℝ) = seg (m₀ : ℝ) (m₁ : ℝ) (L : ℝ) (t₀ : ℝ) (t₁ : ℝ) := by
  simp only [seg]
  push_cast
  rfl
def lossZ (K : K3 ℚ) (l : ℚ) (x₀ x₁ y₀ y₁ z₀ z₁ : ℕ) : ℚ :=
  (1 - l) ^ 2 / 24 * rayP K (rnZ θq (x₀ : ℚ) (x₁ : ℚ) (y₀ : ℚ) (y₁ : ℚ) (z₀ : ℚ) (z₁ : ℚ))
def halfZ (x₀ x₁ y₀ y₁ z₀ z₁ : ℕ) : Bool :=
  decide (θq * (x₁ : ℚ) ≤ 1 / 20) && decide (θq * (y₁ : ℚ) ≤ 1 / 20) && decide (θq * (z₁ : ℚ) ≤ 1 / 20) &&
    decide ((shortZ 1 (θq * (x₁ : ℚ)) (θq * (y₁ : ℚ))).U < 1) && decide ((shortZ 1 (θq * (x₁ : ℚ)) (θq * (z₁ : ℚ))).U < 1) &&
    decide ((farZ 1 (θq * (x₁ : ℚ)) (θq * ((y₁ : ℚ) + (z₁ : ℚ)))
      (θq * max |(y₀ : ℚ) + (z₀ : ℚ) - (x₁ : ℚ)| |(y₁ : ℚ) + (z₁ : ℚ) - (x₀ : ℚ)|)).U < 1)
theorem q_le {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
theorem q_lt {a b : ℚ} (h : a < b) : (a : ℝ) < (b : ℝ) := by exact_mod_cast h
section
variable {ws : List WaveCoef} {K : K3 ℚ} {S : Cov_.RT}
theorem zero_num (hK : Three ws K.cast) {x₀ x₁ y₀ y₁ z₀ z₁ : ℕ} (h : halfZ x₀ x₁ y₀ y₁ z₀ z₁ = true) {l κ : ℚ} {m₀ m₁ X Y Z : ℝ} (i0 : ang x₀ ≤ X)
    (i1 : X ≤ ang x₁) (j0 : ang y₀ ≤ Y) (j1 : Y ≤ ang y₁) (k0 : ang z₀ ≤ Z) (k1 : Z ≤ ang z₁) (l0 : 0 < l) (l1 : l < 1)
    (e0 : ((κ ^ 2 * lossZ K l x₀ x₁ y₀ y₁ z₀ z₁ * l : ℚ) : ℝ) ≤ m₀) (e1 : (((2 - κ) ^ 2 * lossZ K l x₀ x₁ y₀ y₁ z₀ z₁ : ℚ) : ℝ) ≤ m₁)
    (c0 : RClaim (tablePhi ws) (X * (l : ℝ)) (Y * (l : ℝ)) (Z * (l : ℝ)) m₀) (c1 : RClaim (tablePhi ws) X Y Z m₁) {s : ℝ} (s0 : (l : ℝ) ≤ s) (s1 : s ≤ 1) :
    RClaim (tablePhi ws) (X * s) (Y * s) (Z * s) 0 := by
  simp only [halfZ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := h
  have f1 := q_le g1
  have f2 := q_le g2
  have f3 := q_le g3
  have f4 := q_lt g4
  have f5 := q_lt g5
  have f6 := q_lt g6
  rw [shortZ_U] at f4 f5
  rw [farZ_U] at f6
  push_cast at f1 f2 f3 f4 f5 f6
  have eL : ((lossZ K l x₀ x₁ y₀ y₁ z₀ z₁ : ℚ) : ℝ) =
      (1 - (l : ℝ)) ^ 2 / 24 * rayP K.cast (rnZ ((θq : ℚ) : ℝ) (x₀ : ℝ) (x₁ : ℝ) (y₀ : ℝ) (y₁ : ℝ) (z₀ : ℝ) (z₁ : ℝ)) := by
    rw [lossZ]
    push_cast [rayP_cast, rnZ_cast]
    rfl
  push_cast at e0 e1
  exact zero_box hK (κ := (κ : ℝ)) ang1_pos ang1_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by rwa [← ang_eq]) (by rwa [← ang_eq])
    (by rwa [← ang_eq]) (by rwa [← ang_eq]) (by rwa [← ang_eq]) (by rwa [← ang_eq]) f1 f2 f3 f4 f5 f6 (by exact_mod_cast l0) (by exact_mod_cast l1) eL.symm.le e0 e1
    c0 c1 s0 s1
structure Tiny where
  xa : ℕ
  xv : ℕ
  m001 : ℕ
  m010 : ℕ
  m011 : ℕ
  m100 : ℕ
  m101 : ℕ
  m110 : ℕ
  m111 : ℕ
  A : ℕ
  U : ℕ
  V : ℕ
def Tiny.B (KL : LConst) (S : Cov_.RT) (t : Tiny) : Bool :=
  decide (0 < t.xa) && decide (0 < t.xv) && Cov_.zeroR KL S 0 t.xa 0 t.xv 0 t.xv &&
    withLoss KL 0 t.xa 0 t.xv 0 t.xv (fun A U V : ℕ => decide (A ≤ t.A) && decide (U ≤ t.U) && decide (V ≤ t.V)) &&
    Cov_.hasT S 0 0 0 t.xv t.xv t.m001 && Cov_.hasT S 0 t.xv t.xv 0 0 t.m010 && Cov_.hasT S 0 t.xv t.xv t.xv t.xv t.m011 &&
    Cov_.hasT S t.xa 0 0 0 0 t.m100 && Cov_.hasT S t.xa 0 0 t.xv t.xv t.m101 && Cov_.hasT S t.xa t.xv t.xv 0 0 t.m110 && Cov_.hasT S t.xa t.xv t.xv t.xv t.xv t.m111
structure Tiny.Ok (ws : List WaveCoef) (C : StepConst) (t : Tiny) : Prop where
  xa : 0 < t.xa
  xv : 0 < t.xv
  cov : Cov (tablePhi ws) 0 t.xa 0 t.xv 0 t.xv
  sum : 3 * ang t.xa + (ang t.xv + ang t.xv) ≤ π / 2
  v3 : ang t.xv < π / 3
  A : ang t.xa ^ 2 / 8 * boundA C (π / 6) (π / 6 + ang t.xa) (ang t.xv) (ang t.xv) 0 (ang t.xv + ang t.xv) ≤ (t.A : ℝ) / 2 ^ 60
  U0 : ang t.xv ^ 2 / 8 * boundB C (circR (π / 6 + 0)) ≤ (t.U : ℝ) / 2 ^ 60
  U1 : ang t.xv ^ 2 / 8 * boundB C (circR (π / 6 + ang t.xa)) ≤ (t.U : ℝ) / 2 ^ 60
  V1 : ang t.xv ^ 2 / 8 * boundB C (circR (π / 6 + ang t.xa)) ≤ (t.V : ℝ) / 2 ^ 60
  c001 : RClaim (tablePhi ws) 0 0 (ang t.xv) ((t.m001 : ℝ) / 2 ^ 60)
  c011 : RClaim (tablePhi ws) 0 (ang t.xv) (ang t.xv) ((t.m011 : ℝ) / 2 ^ 60)
  c100 : RClaim (tablePhi ws) (ang t.xa) 0 0 ((t.m100 : ℝ) / 2 ^ 60)
  c101 : RClaim (tablePhi ws) (ang t.xa) 0 (ang t.xv) ((t.m101 : ℝ) / 2 ^ 60)
  c110 : RClaim (tablePhi ws) (ang t.xa) (ang t.xv) 0 ((t.m110 : ℝ) / 2 ^ 60)
  c111 : RClaim (tablePhi ws) (ang t.xa) (ang t.xv) (ang t.xv) ((t.m111 : ℝ) / 2 ^ 60)
theorem Tiny.ok {C : StepConst} {KL : LConst} (hKL : KL.Is C) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4)
    (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) {t : Tiny} (h : t.B KL S = true) : t.Ok ws C := by
  simp only [Tiny.B, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, c001⟩, -⟩, c011⟩, c100⟩, c101⟩, c110⟩, c111⟩ := h
  obtain ⟨hin, A, U, V, hf, hA, hU, hV⟩ := withLoss_ok hKL h4
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨fA, fU⟩, fV⟩ := hf
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := inside_real hin
  have a0 : ang 0 = 0 := by simp [ang]
  simp only [a0] at w1 w2 w3 w4 w5 w6
  have up : ∀ {m n : ℕ} {x : ℝ}, x ≤ (m : ℝ) / 2 ^ 60 → m ≤ n → x ≤ (n : ℝ) / 2 ^ 60 := fun {m n x} i1 i2 => by
    have i3 : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast i2
    exact i1.trans (by gcongr)
  have pt : ∀ {a u v m : ℕ}, Cov_.hasT S a u u v v m = true → 3 * ang a + ang u + ang v ≤ π / 2 → RClaim (tablePhi ws) (ang a) (ang u) (ang v) ((m : ℝ) / 2 ^ 60) :=
    fun {a u v m} i1 i2 => Cov_.hasT_ok hS i1 (ang u) (ang v) le_rfl le_rfl le_rfl le_rfl i2
  have f0 : boundB C (circR (π / 6 + ang 0)) ≤ Box.faceB C ⟨0, t.xa, 0, t.xv, 0, t.xv⟩ := le_max_left _ _
  have f1 : boundB C (circR (π / 6 + ang t.xa)) ≤ Box.faceB C ⟨0, t.xa, 0, t.xv, 0, t.xv⟩ := le_max_right _ _
  have hU' := up hU fU
  have hV' := up hV fV
  have hA' := up hA fA
  rw [Box.lossU] at hU'
  rw [Box.lossV] at hV'
  rw [Box.lossA] at hA'
  simp only [Nat.sub_zero, a0, add_zero] at hU' hV' hA' f0
  have g : ∀ {b F x : ℝ}, b ≤ F → ang t.xv ^ 2 / 8 * F ≤ x → ang t.xv ^ 2 / 8 * b ≤ x := fun {b F x} i1 i2 =>
    (mul_le_mul_of_nonneg_left i1 (by positivity)).trans i2
  refine ⟨h1, h2, Cov_.zeroR_ok hKL hC (StepBounds.four_self hC hws) (lineBLemma hC) (lineALemma hC hws hG) hS h3, by linarith, by linarith, hA', ?_, g f1 hU', g f1 hV', ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [add_zero]
    exact g f0 hU'
  · simpa only [a0] using pt c001 (by rw [a0]; linarith)
  · simpa only [a0] using pt c011 (by rw [a0]; linarith)
  · simpa only [a0] using pt c100 (by rw [a0]; linarith)
  · simpa only [a0] using pt c101 (by rw [a0]; linarith)
  · simpa only [a0] using pt c110 (by rw [a0]; linarith)
  · exact pt c111 (by linarith)
def inX (t : Tiny) (t₀ t₁ r₀ r₁ : ℚ) : ℚ :=
  seg (seg ((t.m100 : ℚ) / 2 ^ 60) ((t.m110 : ℚ) / 2 ^ 60) ((t.U : ℚ) / 2 ^ 60) t₀ t₁) (seg ((t.m101 : ℚ) / 2 ^ 60) ((t.m111 : ℚ) / 2 ^ 60) ((t.U : ℚ) / 2 ^ 60) t₀ t₁)
    ((t.V : ℚ) / 2 ^ 60) r₀ r₁
def inZ (t : Tiny) (t₀ t₁ r₀ r₁ : ℚ) : ℚ :=
  seg (seg ((t.m001 : ℚ) / 2 ^ 60) ((t.m011 : ℚ) / 2 ^ 60) ((t.U : ℚ) / 2 ^ 60) t₀ t₁) (seg ((t.m101 : ℚ) / 2 ^ 60) ((t.m111 : ℚ) / 2 ^ 60) ((t.U : ℚ) / 2 ^ 60) t₀ t₁)
    ((t.A : ℚ) / 2 ^ 60) r₀ r₁
theorem inX_ok {C : StepConst} (hC : StepBounds ws C) {t : Tiny} (ht : t.Ok ws C) {t₀ t₁ r₀ r₁ : ℚ} {y z : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ ang t.xv) (z0 : 0 ≤ z)
    (z1 : z ≤ ang t.xv) (a0 : (t₀ : ℝ) * ang t.xv ≤ y) (a1 : y ≤ (t₁ : ℝ) * ang t.xv) (b0 : (r₀ : ℝ) * ang t.xv ≤ z) (b1 : z ≤ (r₁ : ℝ) * ang t.xv) :
    RClaim (tablePhi ws) (ang t.xa) y z ((inX t t₀ t₁ r₀ r₁ : ℚ) : ℝ) := by
  have p1 := Tree_.ang_nonneg t.xa
  have p2 : 0 < ang t.xv := ang_eq t.xv ▸ mul_pos ang1_pos (by exact_mod_cast ht.xv)
  have s := ht.sum
  rw [inX, seg_cast, seg_cast, seg_cast]
  push_cast
  exact segV hC (lineBLemma hC) p1 p2 y0 (by linarith) ht.V1 (segU hC (lineBLemma hC) p1 p2 le_rfl (by linarith) ht.U1 ht.c100 ht.c110 a0 a1 y0 y1)
    (segU hC (lineBLemma hC) p1 p2 p2.le (by linarith) ht.U1 ht.c101 ht.c111 a0 a1 y0 y1) b0 b1 z0 z1
theorem inZ_ok {C : StepConst} (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) {t : Tiny} (ht : t.Ok ws C) {t₀ t₁ r₀ r₁ : ℚ}
    {x y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ ang t.xv) (x0 : 0 ≤ x) (x1 : x ≤ ang t.xa) (a0 : (t₀ : ℝ) * ang t.xv ≤ y) (a1 : y ≤ (t₁ : ℝ) * ang t.xv)
    (b0 : (r₀ : ℝ) * ang t.xa ≤ x) (b1 : x ≤ (r₁ : ℝ) * ang t.xa) : RClaim (tablePhi ws) x y (ang t.xv) ((inZ t t₀ t₁ r₀ r₁ : ℚ) : ℝ) := by
  have p1 : 0 < ang t.xa := ang_eq t.xa ▸ mul_pos ang1_pos (by exact_mod_cast ht.xa)
  have p2 : 0 < ang t.xv := ang_eq t.xv ▸ mul_pos ang1_pos (by exact_mod_cast ht.xv)
  have s := ht.sum
  rw [inZ, seg_cast, seg_cast, seg_cast]
  push_cast
  exact segA hC (StepBounds.four_self hC hws) (lineALemma hC hws hG) p1 y0 y1 p2.le le_rfl s ht.v3 ht.A
    (segU hC (lineBLemma hC) le_rfl p2 p2.le (by linarith) ht.U0 ht.c001 ht.c011 a0 a1 y0 y1)
    (segU hC (lineBLemma hC) p1.le p2 p2.le (by linarith) ht.U1 ht.c101 ht.c111 a0 a1 y0 y1) b0 b1 x0 x1
end
end
end E99Hoop.Slim.W3
end

section -- E99Hoop.Poly.Angles
open scoped EuclideanGeometry
open Real Set
namespace E99Hoop
theorem dist_e_le (a b : ℝ) : ‖e a - e b‖ ≤ |a - b| := by
  apply abs_le_of_sq_le_sq' _ (abs_nonneg _) |>.2
  rw [norm_sub_sq_real, norm_e, norm_e, inner_e_e, sq_abs]
  have := Real.one_sub_sq_div_two_le_cos (x := a - b)
  linarith
theorem exists_e_eq_Ico {u : R2d} (hu : ‖u‖ = 1) (a : ℝ) : ∃ b, a ≤ b ∧ b < a + 2 * π ∧ u = e b := by
  obtain ⟨γ, -, rfl⟩ := exists_e_eq hu
  have h1 := toIcoMod_mem_Ico two_pi_pos a γ
  refine ⟨toIcoMod two_pi_pos a γ, h1.1, h1.2, ?_⟩
  have h2 := toIcoMod_add_toIcoDiv_zsmul two_pi_pos a γ
  conv_lhs => rw [← h2]
  rw [zsmul_eq_mul, e_add_int_two_pi]
theorem exists_next {u : R2d} (hu : ‖u‖ = 1) {a : ℝ} (h : 0 < cross (e a) u) : ∃ b, a < b ∧ b < a + π ∧ u = e b := by
  obtain ⟨b, h1, h2, rfl⟩ := exists_e_eq_Ico hu a
  rw [cross_e_e] at h
  refine ⟨b, lt_of_le_of_ne h1 ?_, ?_, rfl⟩
  · rintro rfl
    simp at h
  · by_contra h3
    have h4 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := b - a - 2 * π) (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at h4
    linarith
theorem inner_e_sub_half_pi (a b : ℝ) : inner ℝ (e a) (e (b - π / 2)) = Real.sin (b - a) := by
  rw [inner_e_e, show a - (b - π / 2) = π / 2 - (b - a) by ring, Real.cos_pi_div_two_sub]
theorem exists_between {a b : ℝ} (hab : a < b) (_hb : b < a + π) {u : R2d} (hu : ‖u‖ = 1) (h1 : 0 ≤ inner ℝ (e a) u)
    (h2 : inner ℝ (e b) u ≤ 0) : ∃ β, a ≤ β ∧ β ≤ b ∧ u = e (β - π / 2) := by
  obtain ⟨γ, h3, h4, rfl⟩ := exists_e_eq_Ico hu (a - π / 2)
  have e1 : γ = γ + π / 2 - π / 2 := by ring
  rw [e1, inner_e_sub_half_pi] at h1 h2
  refine ⟨γ + π / 2, by linarith, ?_, by rw [← e1]⟩
  have h5 : γ + π / 2 ≤ a + π := by
    by_contra h6
    have h7 := Real.sin_neg_of_neg_of_neg_pi_lt (x := γ + π / 2 - a - 2 * π) (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at h7
    linarith
  by_contra h6
  have := Real.sin_pos_of_pos_of_lt_pi (x := γ + π / 2 - b) (by linarith) (by linarith)
  linarith
theorem exists_between_lt {a b : ℝ} (hab : a < b) (hb : b < a + π) {u : R2d} (hu : ‖u‖ = 1) (h1 : 0 < inner ℝ (e a) u)
    (h2 : inner ℝ (e b) u < 0) : ∃ β, a < β ∧ β < b ∧ u = e (β - π / 2) := by
  obtain ⟨β, h3, h4, rfl⟩ := exists_between hab hb hu h1.le h2.le
  rw [inner_e_sub_half_pi] at h1 h2
  refine ⟨β, lt_of_le_of_ne h3 ?_, lt_of_le_of_ne h4 ?_, rfl⟩
  · rintro rfl
    simp at h1
  · rintro rfl
    simp at h2
theorem sin_smul_e (a b t : ℝ) : Real.sin (b - a) • e t = Real.sin (b - t) • e a + Real.sin (t - a) • e b := by
  apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord, Real.sin_sub] <;> ring
structure IsAngles (k : ℕ) (v : ZMod k → R2d) (α : ℤ → ℝ) : Prop where
  dir : ∀ i : ℤ, v ((i + 1 : ℤ) : ZMod k) - v (i : ZMod k) = e (α i)
  lo : ∀ i, α i < α (i + 1)
  hi : ∀ i, α (i + 1) < α i + π
  period : ∀ i, α (i + k) = α i + 2 * π
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {α : ℤ → ℝ}
theorem IsAngles.strictMono (hα : IsAngles k v α) : StrictMono α := strictMono_int_of_lt_succ hα.lo
theorem Hoop.angle_lt (h : Hoop A k v) {β : ℕ → ℝ} (hd : ∀ n : ℕ, v ((n : ZMod k) + 1) - v n = e (β n))
    (h2 : ∀ n, β (n + 1) < β n + π) : ∀ j < k, β j < β 0 + 2 * π := by
  intro j
  induction j with
  | zero => intro _; linarith [pi_pos]
  | succ j ih =>
    intro hj
    by_contra hcon
    have hj' := ih (by omega)
    set q := v ((j : ZMod k) + 1) with hq
    have hqA : q ∈ A := h.mem _
    have hleft : ∀ p ∈ A, 0 ≤ cross (e (β 0)) (p - q) := by
      intro p hp
      have e1 : 0 ≤ cross (e (β j)) (p - q) := by
        have h3 := h.left_nonneg j hp
        rw [show p - v j = (p - q) + (v ((j : ZMod k) + 1) - v j) by rw [hq]; abel, cross_add_right, cross_self, add_zero, hd] at h3
        exact h3
      have e2 : 0 ≤ cross (e (β (j + 1))) (p - q) := by
        have h3 := h.left_nonneg ((j + 1 : ℕ) : ZMod k) hp
        rw [hd, Nat.cast_add, Nat.cast_one] at h3
        exact h3
      have e3 := congrArg (fun x => cross x (p - q)) (sin_smul_e (β j) (β (j + 1)) (β 0 + 2 * π))
      simp only [cross_add_left, cross_smul_left, e_add_two_pi] at e3
      have s1 : 0 < Real.sin (β (j + 1) - β j) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h2 j])
      have s2 : 0 ≤ Real.sin (β (j + 1) - (β 0 + 2 * π)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [h2 j])
      have s3 : 0 ≤ Real.sin (β 0 + 2 * π - β j) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [h2 j])
      have s4 : 0 ≤ Real.sin (β (j + 1) - β j) * cross (e (β 0)) (p - q) := by rw [e3]; positivity
      exact nonneg_of_mul_nonneg_right s4 s1
    have h0 := hd 0
    rw [Nat.cast_zero, zero_add] at h0
    have h3 := hleft (v 0) (h.mem 0)
    have hq0 : q = v 0 ∨ q = v (0 + 1) := by
      by_contra hne
      rw [not_or] at hne
      have h4 := h.left 0 q hqA hne.1 hne.2
      rw [zero_add, h0, show q - v 0 = -(v 0 - q) by abel, ← neg_one_smul ℝ, cross_smul_right] at h4
      linarith
    rcases hq0 with h4 | h4
    · have h5 := h.inj h4
      have h6 : ((j + 1 : ℕ) : ZMod k) = 0 := by rw [Nat.cast_add, Nat.cast_one]; exact h5
      rw [ZMod.natCast_eq_zero_iff] at h6
      have := Nat.le_of_dvd (by omega) h6
      omega
    · have h5 := h.inj h4
      have h6 : (j : ZMod k) = 0 := add_right_cancel h5
      rw [ZMod.natCast_eq_zero_iff] at h6
      rcases Nat.eq_zero_or_pos j with h7 | h7
      · subst h7
        have := h2 0
        linarith [pi_pos]
      · have := Nat.le_of_dvd h7 h6
        omega
theorem Hoop.exists_angles (h : Hoop A k v) : ∃ α, IsAngles k v α := by
  have hk := h.three
  have hstep : ∀ (n : ℕ) (a : {a : ℝ // v ((n : ZMod k) + 1) - v n = e a}),
      ∃ b : {b : ℝ // v (((n + 1 : ℕ) : ZMod k) + 1) - v ((n + 1 : ℕ) : ZMod k) = e b}, a.1 < b.1 ∧ b.1 < a.1 + π := by
    rintro n ⟨a, ha⟩
    have h1 := h.turn_pos (n : ZMod k)
    rw [ha] at h1
    obtain ⟨b, h2, h3, h4⟩ := exists_next (h.norm_dir _) h1
    exact ⟨⟨b, by rw [Nat.cast_add, Nat.cast_one]; exact h4⟩, h2, h3⟩
  choose f hf1 hf2 using hstep
  obtain ⟨a0, -, ha0⟩ := exists_e_eq (h.norm_dir ((0 : ℕ) : ZMod k))
  let g : ∀ n : ℕ, {a : ℝ // v ((n : ZMod k) + 1) - v n = e a} := fun n => Nat.rec ⟨a0, ha0⟩ (fun n a => f n a) n
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℝ, ∀ n, β n = (g n).1 := ⟨_, fun _ => rfl⟩
  have hd : ∀ n : ℕ, v ((n : ZMod k) + 1) - v n = e (β n) := fun n => by rw [hβ]; exact (g n).2
  have h1 : ∀ n, β n < β (n + 1) := fun n => by rw [hβ, hβ]; exact hf1 n (g n)
  have h2 : ∀ n, β (n + 1) < β n + π := fun n => by rw [hβ, hβ]; exact hf2 n (g n)
  have hmono : StrictMono β := strictMono_nat_of_lt_succ h1
  have hround : β k = β 0 + 2 * π := by
    have h3 : e (β k) = e (β 0) := by rw [← hd, ← hd]; simp
    obtain ⟨n, hn⟩ : ∃ n : ℤ, β k - β 0 = n * (2 * π) := by
      have h4 : Real.cos (β k - β 0) = 1 := by rw [← inner_e_e, h3, real_inner_self_eq_norm_sq, norm_e, one_pow]
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h4
      exact ⟨n, hn.symm⟩
    have h5 : β 0 < β k := hmono (by omega)
    have h6 : β k < β 0 + 3 * π := by
      have h7 := h.angle_lt hd h2 (k - 1) (by omega)
      have h8 := h2 (k - 1)
      rw [show k - 1 + 1 = k by omega] at h8
      linarith
    have hpi := pi_pos
    have h9 : (0 : ℝ) < n := by
      by_contra h10
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h10) (by positivity : 0 ≤ 2 * π)
      linarith
    have h10 : (n : ℝ) < 2 := by
      by_contra h11
      have := mul_le_mul_of_nonneg_right (not_lt.1 h11) (by positivity : 0 ≤ 2 * π)
      linarith
    have h11 : n = 1 := by
      have a1 : 0 < n := by exact_mod_cast h9
      have a2 : n < 2 := by exact_mod_cast h10
      omega
    rw [h11, Int.cast_one, one_mul] at hn
    linarith
  have hk0 : (k : ℤ) ≠ 0 := by omega
  obtain ⟨α, hα⟩ : ∃ α : ℤ → ℝ, ∀ i, α i = β (i % k).toNat + 2 * π * ((i / k : ℤ) : ℝ) := ⟨_, fun _ => rfl⟩
  have hα1 : ∀ (q : ℤ) (r : ℕ), r < k → α (r + k * q) = β r + 2 * π * q := by
    intro q r hr
    rw [hα, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ hk0, Int.emod_eq_of_lt (by omega) (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.toNat_natCast, zero_add]
  have hα2 : ∀ (q : ℤ) (r : ℕ), r ≤ k → α (r + k * q) = β r + 2 * π * q := by
    intro q r hr
    rcases hr.lt_or_eq with hr | rfl
    · exact hα1 q r hr
    · have h3 := hα1 (q + 1) 0 (by omega)
      rw [show ((0 : ℕ) : ℤ) + (r : ℤ) * (q + 1) = r + r * q by push_cast; ring] at h3
      rw [h3, hround]
      push_cast
      ring
  have hrep : ∀ i : ℤ, ∃ (q : ℤ) (r : ℕ), r < k ∧ i = r + k * q := by
    intro i
    have h3 := Int.emod_nonneg i hk0
    have h4 := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < k)
    refine ⟨i / k, (i % k).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg h3]
    exact (Int.emod_add_mul_ediv i k).symm
  have hsucc : ∀ (q : ℤ) (r : ℕ), r < k → α (r + k * q + 1) = β (r + 1) + 2 * π * q := by
    intro q r hr
    rw [← hα2 q (r + 1) hr]
    congr 1
    push_cast
    ring
  refine ⟨α, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨q, r, hr, rfl⟩ := hrep i
    have h3 : ((r + k * q : ℤ) : ZMod k) = r := by push_cast; simp
    rw [Int.cast_add, Int.cast_one, h3, hd, hα1 q r hr, show 2 * π * (q : ℝ) = q * (2 * π) by ring, e_add_int_two_pi]
  · intro i
    obtain ⟨q, r, hr, rfl⟩ := hrep i
    rw [hsucc q r hr, hα1 q r hr]
    linarith [h1 r]
  · intro i
    obtain ⟨q, r, hr, rfl⟩ := hrep i
    rw [hsucc q r hr, hα1 q r hr]
    linarith [h2 r]
  · intro i
    obtain ⟨q, r, hr, rfl⟩ := hrep i
    rw [show (r + k * q + k : ℤ) = r + k * (q + 1) by ring, hα1 _ r hr, hα1 _ r hr]
    push_cast
    ring
theorem IsAngles.exists_normal (hα : IsAngles k v α) (i : ℤ) {u : R2d} (hu : ‖u‖ = 1)
    (h1 : inner ℝ (v (i : ZMod k) - v ((i + 1 : ℤ) : ZMod k)) u ≤ 0)
    (h2 : inner ℝ (v ((i + 1 + 1 : ℤ) : ZMod k) - v ((i + 1 : ℤ) : ZMod k)) u ≤ 0) :
    ∃ β, α i ≤ β ∧ β ≤ α (i + 1) ∧ u = e (β - π / 2) := by
  refine exists_between (hα.lo i) (hα.hi i) hu ?_ (by rw [← hα.dir]; exact h2)
  rw [← hα.dir, ← neg_sub, inner_neg_left]
  linarith
theorem IsAngles.exists_normal_lt (hα : IsAngles k v α) (i : ℤ) {u : R2d} (hu : ‖u‖ = 1)
    (h1 : inner ℝ (v (i : ZMod k) - v ((i + 1 : ℤ) : ZMod k)) u < 0)
    (h2 : inner ℝ (v ((i + 1 + 1 : ℤ) : ZMod k) - v ((i + 1 : ℤ) : ZMod k)) u < 0) :
    ∃ β, α i < β ∧ β < α (i + 1) ∧ u = e (β - π / 2) := by
  refine exists_between_lt (hα.lo i) (hα.hi i) hu ?_ (by rw [← hα.dir]; exact h2)
  rw [← hα.dir, ← neg_sub, inner_neg_left]
  linarith
theorem Hoop.ne_succ_int (h : Hoop A k v) (i : ℤ) : v (i : ZMod k) ≠ v ((i + 1 : ℤ) : ZMod k) := by
  rw [Int.cast_add, Int.cast_one]
  exact h.ne_succ _
theorem Hoop.exists_partner (h : Hoop A k v) (hα : IsAngles k v α) (i : ℤ) :
    ∃ p ∈ A, ∃ β, α i < β ∧ β < α (i + 1) ∧
      v ((i + 1 : ℤ) : ZMod k) - p = Metric.diam (A : Set R2d) • e (β - π / 2) := by
  obtain ⟨p, hp, hd⟩ := h.partner ((i + 1 : ℤ) : ZMod k)
  have hD : 0 < Metric.diam (A : Set R2d) := by linarith [h.one_le_diam]
  set c := v ((i + 1 : ℤ) : ZMod k) with hc
  have hu : ‖(Metric.diam (A : Set R2d))⁻¹ • (c - p)‖ = 1 := by
    rw [norm_smul, ← dist_eq_norm, hd, norm_inv, Real.norm_eq_abs, abs_of_pos hD, inv_mul_cancel₀ hD.ne']
  have hin : ∀ x ∈ A, x ≠ c → inner ℝ (x - c) ((Metric.diam (A : Set R2d))⁻¹ • (c - p)) < 0 := by
    intro x hx hne
    rw [real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hD) (h.partner_inner_neg hp hd (subset_convexHull ℝ _ (Finset.mem_coe.2 hx)) hne)
  obtain ⟨β, h1, h2, h3⟩ := hα.exists_normal_lt i hu (hin _ (h.mem _) (h.ne_succ_int i))
    (hin _ (h.mem _) (h.ne_succ_int (i + 1)).symm)
  refine ⟨p, hp, β, h1, h2, ?_⟩
  rw [← h3, smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
theorem IsAngles.le_inner_chord (hα : IsAngles k v α) (u : R2d) (m : ℝ) (c : ℤ) (n : ℕ)
    (h : ∀ i, c ≤ i → i < c + n → m ≤ inner ℝ (e (α i)) u) :
    n * m ≤ inner ℝ (v ((c + n : ℤ) : ZMod k) - v (c : ZMod k)) u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun i h2 h3 => h i h2 (by push_cast; omega)
    have h2 := h (c + n) (by omega) (by push_cast; omega)
    rw [← hα.dir, inner_sub_left] at h2
    rw [inner_sub_left] at h1 ⊢
    rw [show (c + (n + 1 : ℕ) : ℤ) = c + n + 1 by push_cast; ring]
    push_cast at h1 h2 ⊢
    linarith
theorem Hoop.chord_le (h : Hoop A k v) (hα : IsAngles k v α) {a b : ℤ} (hab : a < b) :
    ‖v (b : ZMod k) - v ((a + 1 : ℤ) : ZMod k)‖ ≤ Metric.diam (A : Set R2d) * (α b - α a) := by
  set D := Metric.diam (A : Set R2d) with hD
  have hD1 : 1 ≤ D := h.one_le_diam
  obtain ⟨p, hp, β, h1, h2, h3⟩ := h.exists_partner hα a
  obtain ⟨p', hp', β', h1', h2', h3'⟩ := h.exists_partner hα (b - 1)
  rw [sub_add_cancel] at h2' h3'
  set c := v ((a + 1 : ℤ) : ZMod k)
  set c' := v (b : ZMod k)
  have hdist : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ^ 2 ≤ D ^ 2 := by
    intro x hx y hy
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy) 2
  have hn : ∀ γ : ℝ, ‖D • e γ‖ ^ 2 = D ^ 2 := by
    intro γ
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, sq_abs]
  have k1 := hdist c' (h.mem _) p hp
  rw [show c' - p = (c' - c) + (c - p) by abel, norm_add_sq_real, h3, hn] at k1
  have k2 := hdist c (h.mem _) p' hp'
  rw [show c - p' = -(c' - c) + (c' - p') by abel, norm_add_sq_real, h3', hn, norm_neg, inner_neg_left] at k2
  have k3 : ‖c' - c‖ ^ 2 ≤ inner ℝ (c' - c) (D • (e (β' - π / 2) - e (β - π / 2))) := by
    rw [smul_sub, inner_sub_right]
    linarith
  have k4 := k3.trans (real_inner_le_norm _ _)
  have k5 : ‖D • (e (β' - π / 2) - e (β - π / 2))‖ ≤ D * (α b - α a) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    refine mul_le_mul_of_nonneg_left ((dist_e_le _ _).trans ?_) (by linarith)
    have m1 : α (a + 1) ≤ α b := hα.strictMono.monotone (by omega)
    have m2 : α a ≤ α (b - 1) := hα.strictMono.monotone (by omega)
    rw [abs_le]
    constructor <;> linarith
  rcases (norm_nonneg (c' - c)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact (norm_nonneg _).trans k5
  · rw [sq] at k4
    exact (le_of_mul_le_mul_left k4 h0).trans k5
theorem Hoop.flat_run (h : Hoop A k v) (hα : IsAngles k v α) {a b : ℤ} (hab : a ≤ b) {Δ : ℝ} (hΔ : Δ ≤ 1)
    (hr : α b - α a ≤ Δ) : (b : ℝ) - a + 1 ≤ 2 + Metric.diam (A : Set R2d) * Δ / Real.cos Δ := by
  have hΔ0 : 0 ≤ Δ := by linarith [hα.strictMono.monotone hab]
  have hpi := Real.pi_gt_three
  have hcos : 0 < Real.cos Δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hD : 1 ≤ Metric.diam (A : Set R2d) := h.one_le_diam
  rcases hab.eq_or_lt with rfl | hlt
  · have : 0 ≤ Metric.diam (A : Set R2d) * Δ / Real.cos Δ := by positivity
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + 1 + n := ⟨(b - (a + 1)).toNat, by omega⟩
  have h1 := h.chord_le hα hlt
  have h2 := hα.le_inner_chord (e (α a)) (Real.cos Δ) (a + 1) n fun i h3 h4 => by
    rw [inner_e_e]
    have m1 : α a ≤ α i := hα.strictMono.monotone (by omega)
    have m2 : α i ≤ α b := hα.strictMono.monotone (by omega)
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [← hn] at h2
  have h3 := real_inner_le_norm (v (b : ZMod k) - v ((a + 1 : ℤ) : ZMod k)) (e (α a))
  rw [norm_e, mul_one] at h3
  have h4 : (n : ℝ) * Real.cos Δ ≤ Metric.diam (A : Set R2d) * Δ :=
    h2.trans (h3.trans (h1.trans (mul_le_mul_of_nonneg_left hr (by linarith))))
  have h5 : (n : ℝ) ≤ Metric.diam (A : Set R2d) * Δ / Real.cos Δ := (le_div_iff₀ hcos).2 h4
  have h6 : (b : ℝ) = a + 1 + n := by exact_mod_cast hn
  linarith
end E99Hoop
end

section -- Erdos99Lean.Caps
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem IsMinimalOptimum.c1 {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) {t : R2d} (ht : t ∈ core A)
    {r : R2d} (hr : r ∈ convexHull ℝ (A : Set R2d)) (hrt : r ≠ t) :
    ∃ a ∈ A, dist t a = 1 ∧ 0 < inner ℝ (r - t) (a - t) := by
  by_contra hcon
  push Not at hcon
  have htA : t ∈ A := core_subset A ht
  have hvpos : 0 < ‖r - t‖ := norm_pos_iff.2 (sub_ne_zero.2 hrt)
  have hev : ∀ᶠ ε in nhds (0 : ℝ), ε < 1 ∧
      ∀ a ∈ A.filter (fun a => 1 < dist t a), ε * ‖r - t‖ < dist t a - 1 := by
    refine (gt_mem_nhds one_pos).and ((Filter.eventually_all_finset _).2 (fun a ha => ?_))
    have h1 : 0 < dist t a - 1 := by
      have := (Finset.mem_filter.1 ha).2
      linarith
    have htend : Filter.Tendsto (fun ε : ℝ => ε * ‖r - t‖) (nhds 0) (nhds 0) := by
      have hc : Continuous (fun ε : ℝ => ε * ‖r - t‖) := continuous_id.mul continuous_const
      have := hc.tendsto 0
      rwa [zero_mul] at this
    exact htend.eventually (gt_mem_nhds h1)
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hev
  have hε0 : (0 : ℝ) < δ / 2 := by linarith
  have hdist : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    linarith
  obtain ⟨hε1, hεF⟩ := hδP hdist
  have hx : t + (δ / 2) • (r - t) ∈ convexHull ℝ (A : Set R2d) := by
    have htc : t ∈ convexHull ℝ (A : Set R2d) := subset_convexHull ℝ _ (Finset.mem_coe.2 htA)
    have hmem := convex_convexHull ℝ (A : Set R2d) htc hr (by linarith : (0 : ℝ) ≤ 1 - δ / 2) hε0.le
      (by ring)
    have e : (1 - δ / 2) • t + (δ / 2) • r = t + (δ / 2) • (r - t) := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [e] at hmem
    exact hmem
  obtain ⟨y, hyA, hyt, hxy⟩ := h.l5a ht (convexHull_subset_omegaD A hx)
  have hsep : 1 ≤ dist t y := h.1.2.1.1 t htA y hyA (Ne.symm hyt)
  rcases hsep.lt_or_eq with hlt | heq
  · have hyF : y ∈ A.filter (fun a => 1 < dist t a) := Finset.mem_filter.2 ⟨hyA, hlt⟩
    have h1 := hεF y hyF
    have h2 : dist t (t + (δ / 2) • (r - t)) = δ / 2 * ‖r - t‖ := by
      have e : t - (t + (δ / 2) • (r - t)) = -((δ / 2) • (r - t)) := by abel
      rw [dist_eq_norm, e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
    have h3 := dist_triangle t (t + (δ / 2) • (r - t)) y
    linarith
  · have hneg := hcon y hyA heq.symm
    have hc : inner ℝ (t - y) (r - t) = -inner ℝ (r - t) (y - t) := by
      have e1 : t - y = -(y - t) := by abel
      rw [e1, inner_neg_left, real_inner_comm]
    have hd : dist (t + (δ / 2) • (r - t)) y ^ 2 =
        dist t y ^ 2 - 2 * (δ / 2) * inner ℝ (r - t) (y - t) + (δ / 2) ^ 2 * ‖r - t‖ ^ 2 := by
      have e : t + (δ / 2) • (r - t) - y = (t - y) + (δ / 2) • (r - t) := by abel
      rw [dist_eq_norm, dist_eq_norm, e, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, hc]
      ring
    have hgt : 1 < dist (t + (δ / 2) • (r - t)) y ^ 2 := by
      rw [hd, ← heq]
      nlinarith [pow_pos hvpos 2, pow_pos hε0 2]
    nlinarith [hxy, dist_nonneg (x := t + (δ / 2) • (r - t)) (y := y)]
theorem IsMinimalOptimum.c1_angle {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) {t : R2d}
    (ht : t ∈ core A) {r : R2d} (hr : r ∈ convexHull ℝ (A : Set R2d)) (hrt : r ≠ t) :
    ∃ a ∈ A, dist t a = 1 ∧ InnerProductGeometry.angle (r - t) (a - t) < Real.pi / 2 := by
  obtain ⟨a, haA, hta, hpos⟩ := h.c1 ht hr hrt
  refine ⟨a, haA, hta, ?_⟩
  by_contra hge
  push Not at hge
  have hc : Real.cos (InnerProductGeometry.angle (r - t) (a - t)) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hge
      (by linarith [InnerProductGeometry.angle_le_pi (r - t) (a - t), Real.pi_pos])
  have hcm := InnerProductGeometry.cos_angle_mul_norm_mul_norm (r - t) (a - t)
  nlinarith [mul_nonneg (norm_nonneg (r - t)) (norm_nonneg (a - t))]
theorem mul_cos_le_of_le_mul_tan {a x y : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hya : y ≤ x * Real.tan a) :
    y * Real.cos a ≤ x * Real.sin a := by
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha⟩
  rw [Real.tan_eq_sin_div_cos] at hya
  have := mul_le_mul_of_nonneg_right hya hc.le
  rwa [mul_assoc, div_mul_cancel₀ _ hc.ne'] at this
theorem c2_base {a x y : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hy : 0 < y) (hya : y ≤ x * Real.tan a)
    (h1 : 1 < x ^ 2 + y ^ 2) : Real.cos a < x := by
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha⟩
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
  have hyc := mul_cos_le_of_le_mul_tan ha0 ha hya
  have hyc0 : 0 ≤ y * Real.cos a := (mul_pos hy hc).le
  have hx : 0 < x := by
    by_contra hx
    push Not at hx
    nlinarith [mul_pos hy hc, mul_nonpos_iff.2 (Or.inr ⟨hx, hs.le⟩)]
  have e : x ^ 2 = x ^ 2 * Real.sin a ^ 2 + x ^ 2 * Real.cos a ^ 2 := by
    have := Real.sin_sq_add_cos_sq a
    calc x ^ 2 = x ^ 2 * (Real.sin a ^ 2 + Real.cos a ^ 2) := by rw [this, mul_one]
      _ = _ := by ring
  have key : Real.cos a ^ 2 < x ^ 2 := by
    nlinarith [mul_le_mul hyc hyc hyc0 (le_trans hyc0 hyc), mul_lt_mul_of_pos_left h1 (pow_pos hc 2)]
  exact lt_of_pow_lt_pow_left₀ 2 hx.le key
theorem c2a {a b ℓ x y : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hb0 : 0 < b) (hb : b < Real.pi / 2)
    (hy : 0 < y) (hya : y ≤ x * Real.tan a) (hyb : y ≤ (ℓ - x) * Real.tan b)
    (h1 : 1 < x ^ 2 + y ^ 2) (h2 : 1 < (ℓ - x) ^ 2 + y ^ 2) :
    Real.cos a < x ∧ x < ℓ - Real.cos b ∧ Real.cos a + Real.cos b < ℓ := by
  have hA := c2_base ha0 ha hy hya h1
  have hB := c2_base hb0 hb hy hyb h2
  exact ⟨hA, by linarith, by linarith⟩
theorem one_add_cos_le_cos_add_cos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ Real.pi) :
    1 + Real.cos (a + b) ≤ Real.cos a + Real.cos b := by
  have key : ∀ s d : ℝ, Real.cos (s + d) + Real.cos (s - d) = 2 * Real.cos s * Real.cos d := by
    intro s d
    rw [Real.cos_add, Real.cos_sub]
    ring
  have e1 := key ((a + b) / 2) ((a - b) / 2)
  rw [show (a + b) / 2 + (a - b) / 2 = a by ring, show (a + b) / 2 - (a - b) / 2 = b by ring] at e1
  have e2 : 1 + Real.cos (a + b) = 2 * Real.cos ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have hs0 : 0 ≤ Real.cos ((a + b) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hd : Real.cos ((a + b) / 2) ≤ Real.cos ((a - b) / 2) := by
    rw [← Real.cos_abs ((a - b) / 2)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left hd hs0]
theorem two_cot_half_le {a b : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hb0 : 0 < b) (hb : b < Real.pi / 2) :
    2 * (Real.cos ((a + b) / 2) / Real.sin ((a + b) / 2)) ≤ Real.cot a + Real.cot b := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith [Real.pi_pos])
  have hS : 0 < Real.sin ((a + b) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hC : 0 < Real.cos ((a + b) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hprod : Real.sin a * Real.sin b ≤ Real.sin ((a + b) / 2) ^ 2 := by
    have e1 := Real.cos_sub a b
    have e2 := Real.cos_add a b
    have e3 := Real.cos_two_mul ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at e3
    have e4 := Real.sin_sq_add_cos_sq ((a + b) / 2)
    have e5 := Real.cos_le_one (a - b)
    linarith
  have hsum : Real.cot a + Real.cot b = Real.sin (a + b) / (Real.sin a * Real.sin b) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_add]
    field_simp
    ring
  have hsig : Real.sin (a + b) = 2 * Real.sin ((a + b) / 2) * Real.cos ((a + b) / 2) := by
    rw [← Real.sin_two_mul, show 2 * ((a + b) / 2) = a + b by ring]
  rw [hsum, hsig, show 2 * (Real.cos ((a + b) / 2) / Real.sin ((a + b) / 2)) =
    2 * Real.cos ((a + b) / 2) / Real.sin ((a + b) / 2) by ring, div_le_div_iff₀ hS (mul_pos hsa hsb)]
  nlinarith [mul_le_mul_of_nonneg_left hprod (mul_pos two_pos hC).le]
theorem c2_core {a b ℓ x y : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hb0 : 0 < b) (hb : b < Real.pi / 2)
    (hy : 0 ≤ y) (hya : y ≤ x * Real.tan a) (hyb : y ≤ (ℓ - x) * Real.tan b) :
    y * (Real.cot a + Real.cot b) ≤ ℓ ∧ 0 < Real.cot a + Real.cot b ∧ 0 ≤ ℓ := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith [Real.pi_pos])
  have hS : 0 < Real.sin ((a + b) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hC : 0 < Real.cos ((a + b) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have h1 : y * Real.cot a ≤ x := by
    rw [Real.cot_eq_cos_div_sin, mul_div_assoc', div_le_iff₀ hsa]
    exact mul_cos_le_of_le_mul_tan ha0 ha hya
  have h2 : y * Real.cot b ≤ ℓ - x := by
    rw [Real.cot_eq_cos_div_sin, mul_div_assoc', div_le_iff₀ hsb]
    exact mul_cos_le_of_le_mul_tan hb0 hb hyb
  have hpos : 0 < Real.cot a + Real.cot b :=
    lt_of_lt_of_le (mul_pos two_pos (div_pos hC hS)) (two_cot_half_le ha0 ha hb0 hb)
  have hcore : y * (Real.cot a + Real.cot b) ≤ ℓ := by
    rw [mul_add]
    linarith
  exact ⟨hcore, hpos, le_trans (mul_nonneg hy hpos.le) hcore⟩
theorem c2b {a b ℓ x y : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hb0 : 0 < b) (hb : b < Real.pi / 2)
    (hy : 0 ≤ y) (hya : y ≤ x * Real.tan a) (hyb : y ≤ (ℓ - x) * Real.tan b) :
    y ≤ ℓ / (Real.cot a + Real.cot b) ∧
      ℓ / (Real.cot a + Real.cot b) ≤ ℓ / 2 * Real.tan ((a + b) / 2) ∧
      ℓ * (ℓ / (Real.cot a + Real.cot b)) / 2 ≤ ℓ ^ 2 / 4 * Real.tan ((a + b) / 2) := by
  obtain ⟨hcore, hpos, hℓ⟩ := c2_core ha0 ha hb0 hb hy hya hyb
  have hS : 0 < Real.sin ((a + b) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hC : 0 < Real.cos ((a + b) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hH : ℓ / (Real.cot a + Real.cot b) ≤ ℓ / 2 * Real.tan ((a + b) / 2) := by
    have h1 := div_le_div_of_nonneg_left hℓ (mul_pos two_pos (div_pos hC hS)) (two_cot_half_le ha0 ha hb0 hb)
    have e : ℓ / (2 * (Real.cos ((a + b) / 2) / Real.sin ((a + b) / 2))) = ℓ / 2 * Real.tan ((a + b) / 2) := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp
    linarith
  refine ⟨(le_div_iff₀ hpos).2 hcore, hH, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hH hℓ]
theorem side_sum_le {a b ℓ : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hb0 : 0 < b) (hb : b < Real.pi / 2)
    (hℓ : 0 ≤ ℓ) :
    ℓ * (Real.sin a + Real.sin b) / Real.sin (a + b) ≤ ℓ / Real.cos ((a + b) / 2) := by
  have hS : 0 < Real.sin ((a + b) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hC : 0 < Real.cos ((a + b) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsig : Real.sin (a + b) = 2 * Real.sin ((a + b) / 2) * Real.cos ((a + b) / 2) := by
    rw [← Real.sin_two_mul, show 2 * ((a + b) / 2) = a + b by ring]
  have key : ∀ s d : ℝ, Real.sin (s + d) + Real.sin (s - d) = 2 * Real.sin s * Real.cos d := by
    intro s d
    rw [Real.sin_add, Real.sin_sub]
    ring
  have e1 := key ((a + b) / 2) ((a - b) / 2)
  rw [show (a + b) / 2 + (a - b) / 2 = a by ring, show (a + b) / 2 - (a - b) / 2 = b by ring] at e1
  have hd := Real.cos_le_one ((a - b) / 2)
  have hsp : 0 < Real.sin (a + b) := by
    rw [hsig]
    positivity
  rw [div_le_div_iff₀ hsp hC, e1, hsig]
  have h0 : 0 ≤ ℓ * (2 * Real.sin ((a + b) / 2)) * Real.cos ((a + b) / 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hd h0]
theorem IsMinimalOptimum.palBody_cover (hPal : PalCompletion) {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) :
    ∀ z ∈ palBody hPal A, ∃ a ∈ A, dist z a ≤ 1 := by
  have hne : A.Nonempty := (core_nonempty A h.1.2.1).mono (core_subset A)
  obtain ⟨hAK, -, hKc, hKw⟩ := palBody_spec hPal hne
  have hKb : Bornology.IsBounded (palBody hPal A) := hKc.isBounded
  obtain ⟨-, hcover⟩ := h.l5a_cover
  intro z hz
  have hzΩ : z ∈ omegaD A := by
    rw [mem_omegaD]
    intro y hy
    exact dist_le_of_dirWidth_le hKb Metric.diam_nonneg (fun v hv => (hKw v hv).le) hz
      (hAK (Finset.mem_coe.2 hy))
  obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.1 (hcover hzΩ)
  exact ⟨a, ha, Metric.mem_closedBall.1 hza⟩
theorem IsMinimalOptimum.c3a (hPal : PalCompletion) {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) :
    Metric.closedBall (palCentre hPal A) (Metric.diam (A : Set R2d) - palRadius hPal A - 1) ⊆
      convexHull ℝ (A : Set R2d) := by
  have hne : A.Nonempty := (core_nonempty A h.1.2.1).mono (core_subset A)
  have hin := (palBody_incircle hPal hne).1
  have hcov := h.palBody_cover hPal
  intro z hz
  by_contra hzc
  obtain ⟨f, c0, hfY, hfz⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (A : Set R2d))
    (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hzc
  have hwf : ∀ x : R2d, inner ℝ ((InnerProductSpace.toDual ℝ R2d).symm f) x = f x :=
    fun x => InnerProductSpace.toDual_symm_apply
  generalize (InnerProductSpace.toDual ℝ R2d).symm f = w at hwf
  have hlt : ∀ a ∈ A, inner ℝ w a < inner ℝ w z := by
    intro a ha
    rw [hwf, hwf]
    have := hfY a (subset_convexHull ℝ _ (Finset.mem_coe.2 ha))
    linarith
  have hw0 : w ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha⟩ := hne
    have := hlt a ha
    rw [inner_zero_left, inner_zero_left] at this
    exact lt_irrefl 0 this
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hun : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
  generalize hu : ‖w‖⁻¹ • w = u at hun
  have hltu : ∀ a ∈ A, inner ℝ u a < inner ℝ u z := by
    intro a ha
    rw [← hu, real_inner_smul_left, real_inner_smul_left]
    exact mul_lt_mul_of_pos_left (hlt a ha) (inv_pos.2 hwn)
  set o := palCentre hPal A
  set c := Metric.diam (A : Set R2d) - palRadius hPal A
  have hr1 : 0 ≤ c - 1 := le_trans dist_nonneg (Metric.mem_closedBall.1 hz)
  have hpK : o + c • u ∈ palBody hPal A := by
    apply hin
    have e : o + c • u - o = c • u := by abel
    rw [Metric.mem_closedBall, dist_eq_norm, e, norm_smul, hun, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  obtain ⟨a, ha, hpa⟩ := hcov _ hpK
  have h1 : inner ℝ u (o + c • u) = inner ℝ u o + c := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hun]
    ring
  have h2 : inner ℝ u (o + c • u) - inner ℝ u a ≤ 1 := by
    rw [← inner_sub_right]
    calc inner ℝ u (o + c • u - a) ≤ ‖u‖ * ‖o + c • u - a‖ := real_inner_le_norm _ _
      _ = dist (o + c • u) a := by rw [hun, one_mul, dist_eq_norm]
      _ ≤ 1 := hpa
  have h3 : inner ℝ u z - inner ℝ u o ≤ c - 1 := by
    rw [← inner_sub_right]
    calc inner ℝ u (z - o) ≤ ‖u‖ * ‖z - o‖ := real_inner_le_norm _ _
      _ = dist z o := by rw [hun, one_mul, dist_eq_norm]
      _ ≤ c - 1 := Metric.mem_closedBall.1 hz
  have h4 := hltu a ha
  linarith
theorem convexHull_subset_palBall (hPal : PalCompletion) {A : Finset R2d} (hA : A.Nonempty) :
    convexHull ℝ (A : Set R2d) ⊆ Metric.closedBall (palCentre hPal A) (palRadius hPal A) := by
  obtain ⟨hAK, hconv, -, -⟩ := palBody_spec hPal hA
  exact (convexHull_min hAK hconv).trans (subset_palBall hPal hA).2
theorem IsMinimalOptimum.c3b (hPal : PalCompletion) {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    {x nrm : R2d} (hx : x ∈ convexHull ℝ (A : Set R2d)) (hn : ‖nrm‖ = 1)
    (hnor : ∀ y ∈ convexHull ℝ (A : Set R2d), inner ℝ (y - x) nrm ≤ 0)
    (hr : 0 ≤ Metric.diam (A : Set R2d) - palRadius hPal A - 1) :
    Metric.diam (A : Set R2d) - palRadius hPal A - 1 ≤ inner ℝ (x - palCentre hPal A) nrm ∧
      Metric.diam (A : Set R2d) - palRadius hPal A - 1 ≤ dist x (palCentre hPal A) ∧
      dist x (palCentre hPal A) ≤ palRadius hPal A := by
  have hne : A.Nonempty := (core_nonempty A h.1.2.1).mono (core_subset A)
  set o := palCentre hPal A
  set c := Metric.diam (A : Set R2d) - palRadius hPal A - 1
  have hy : o + c • nrm ∈ convexHull ℝ (A : Set R2d) := by
    apply h.c3a hPal
    have e : o + c • nrm - o = c • nrm := by abel
    rw [Metric.mem_closedBall, dist_eq_norm, e, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
  have h1 := hnor _ hy
  have e2 : inner ℝ (o + c • nrm - x) nrm = c - inner ℝ (x - o) nrm := by
    have e : o + c • nrm - x = c • nrm - (x - o) := by abel
    rw [e, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    ring
  have hin : c ≤ inner ℝ (x - o) nrm := by linarith
  have hcs : inner ℝ (x - o) nrm ≤ dist x o := by
    calc inner ℝ (x - o) nrm ≤ ‖x - o‖ * ‖nrm‖ := real_inner_le_norm _ _
      _ = dist x o := by rw [hn, mul_one, dist_eq_norm]
  exact ⟨hin, le_trans hin hcs, Metric.mem_closedBall.1 (convexHull_subset_palBall hPal hne hx)⟩
theorem IsMinimalOptimum.c3b_frontier (hPal : PalCompletion) {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    {x : R2d} (hx : x ∈ frontier (convexHull ℝ (A : Set R2d))) :
    Metric.diam (A : Set R2d) - palRadius hPal A - 1 ≤ dist x (palCentre hPal A) ∧
      dist x (palCentre hPal A) ≤ palRadius hPal A := by
  have hne : A.Nonempty := (core_nonempty A h.1.2.1).mono (core_subset A)
  have hcl : IsClosed (convexHull ℝ (A : Set R2d)) := (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hxc : x ∈ convexHull ℝ (A : Set R2d) := by
    have := frontier_subset_closure hx
    rwa [hcl.closure_eq] at this
  refine ⟨?_, Metric.mem_closedBall.1 (convexHull_subset_palBall hPal hne hxc)⟩
  by_contra hlt
  push Not at hlt
  have hint : x ∈ interior (convexHull ℝ (A : Set R2d)) := by
    have hball : Metric.ball (palCentre hPal A) (Metric.diam (A : Set R2d) - palRadius hPal A - 1) ⊆
        interior (convexHull ℝ (A : Set R2d)) := by
      rw [← Metric.isOpen_ball.interior_eq]
      exact interior_mono (Metric.ball_subset_closedBall.trans (h.c3a hPal))
    exact hball (Metric.mem_ball.2 hlt)
  exact hx.2 hint
theorem IsMinimalOptimum.c3b_angle (hPal : PalCompletion) {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    {x nrm : R2d} (hx : x ∈ convexHull ℝ (A : Set R2d)) (hn : ‖nrm‖ = 1)
    (hnor : ∀ y ∈ convexHull ℝ (A : Set R2d), inner ℝ (y - x) nrm ≤ 0)
    (hr : 0 < Metric.diam (A : Set R2d) - palRadius hPal A - 1) :
    InnerProductGeometry.angle nrm (x - palCentre hPal A) ≤
      Real.arccos ((Metric.diam (A : Set R2d) - palRadius hPal A - 1) / palRadius hPal A) := by
  obtain ⟨h1, h2, h3⟩ := h.c3b hPal hx hn hnor hr.le
  set o := palCentre hPal A
  set c := Metric.diam (A : Set R2d) - palRadius hPal A - 1
  have hd : 0 < ‖x - o‖ := by
    rw [← dist_eq_norm]
    linarith
  have h3' : ‖x - o‖ ≤ palRadius hPal A := by
    rw [← dist_eq_norm]
    exact h3
  unfold InnerProductGeometry.angle
  apply Real.arccos_le_arccos
  rw [hn, one_mul, real_inner_comm]
  calc c / palRadius hPal A ≤ c / ‖x - o‖ := div_le_div_of_nonneg_left hr.le hd h3'
    _ ≤ inner ℝ (x - o) nrm / ‖x - o‖ := div_le_div_of_nonneg_right h1 hd.le
theorem kappa_le (hPal : PalCompletion) (hBon : Bonnesen) {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A)
    (hD : 2 ≤ Metric.diam (A : Set R2d))
    (hM : 0 < Metric.diam (A : Set R2d) / 2 - Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) - 1) :
    Metric.diam (A : Set R2d) / 2 - Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) - 1 ≤
        Metric.diam (A : Set R2d) - palRadius hPal A - 1 ∧
      palRadius hPal A ≤ Metric.diam (A : Set R2d) / 2 + Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) ∧
      Real.arccos ((Metric.diam (A : Set R2d) - palRadius hPal A - 1) / palRadius hPal A) ≤
        Real.arccos ((Metric.diam (A : Set R2d) / 2 - Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) - 1) /
          (Metric.diam (A : Set R2d) / 2 + Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3))) := by
  have hne : A.Nonempty := nonempty_of_diam_pos (by linarith)
  have hs0a := IsOptimal.s0a hPal hBon l4Area hA hD
  have hge := palRadius_ge hPal hne
  set D := Metric.diam (A : Set R2d)
  set M := Real.sqrt (2 * D / Real.sqrt 3)
  set R := palRadius hPal A
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have h1 : D / 2 - M - 1 ≤ D - R - 1 := by linarith
  have h2 : R ≤ D / 2 + M := by linarith
  refine ⟨h1, h2, Real.arccos_le_arccos ?_⟩
  have hR : 0 < R := by linarith
  have hE : 0 < D / 2 + M := by linarith
  rw [div_le_div_iff₀ hE hR]
  nlinarith [mul_le_mul_of_nonneg_left h2 hM.le, mul_le_mul_of_nonneg_right h1 hE.le]
theorem IsMinimalOptimum.c3b_kappa (hPal : PalCompletion) (hBon : Bonnesen) {n : ℕ} {A : Finset R2d}
    (h : IsMinimalOptimum n A) (hD : 2 ≤ Metric.diam (A : Set R2d))
    (hM : 0 < Metric.diam (A : Set R2d) / 2 - Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) - 1)
    {x nrm : R2d} (hx : x ∈ convexHull ℝ (A : Set R2d)) (hn : ‖nrm‖ = 1)
    (hnor : ∀ y ∈ convexHull ℝ (A : Set R2d), inner ℝ (y - x) nrm ≤ 0) :
    InnerProductGeometry.angle nrm (x - palCentre hPal A) ≤
      Real.arccos ((Metric.diam (A : Set R2d) / 2 - Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) - 1) /
        (Metric.diam (A : Set R2d) / 2 + Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3))) := by
  obtain ⟨h1, -, h3⟩ := kappa_le hPal hBon h.1 hD hM
  exact (h.c3b_angle hPal hx hn hnor (by linarith)).trans h3
theorem IsMinimalOptimum.c3c (hPal : PalCompletion) {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    (hr : 0 ≤ Metric.diam (A : Set R2d) - palRadius hPal A - 1) {p q : R2d}
    (hseg : segment ℝ p q ⊆ frontier (convexHull ℝ (A : Set R2d))) :
    dist p q ≤ 2 * Real.sqrt (palRadius hPal A ^ 2 - (Metric.diam (A : Set R2d) - palRadius hPal A - 1) ^ 2) := by
  have hp := (h.c3b_frontier hPal (hseg (left_mem_segment ℝ p q))).2
  have hq := (h.c3b_frontier hPal (hseg (right_mem_segment ℝ p q))).2
  have hm := (h.c3b_frontier hPal (hseg (midpoint_mem_segment p q))).1
  set o := palCentre hPal A
  set R := palRadius hPal A
  set c := Metric.diam (A : Set R2d) - palRadius hPal A - 1
  have h1' : dist p o ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hp 2
  have h2' : dist q o ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hq 2
  have h3' : c ^ 2 ≤ dist (midpoint ℝ p q) o ^ 2 := pow_le_pow_left₀ hr hm 2
  have h3 := Erdos99.dist_sq_coord p q
  rw [Erdos99.dist_sq_coord] at h1' h2' h3'
  rw [midpoint_apply, midpoint_apply] at h3'
  have key : (dist p q / 2) ^ 2 ≤ R ^ 2 - c ^ 2 := by
    rw [div_pow, h3]
    nlinarith [h1', h2', h3']
  have := le_trans (le_abs_self _) (Real.abs_le_sqrt key)
  linarith
theorem IsMinimalOptimum.c3c_LD (hPal : PalCompletion) (hBon : Bonnesen) {n : ℕ} {A : Finset R2d}
    (h : IsMinimalOptimum n A) (hD : 2 ≤ Metric.diam (A : Set R2d))
    (hM : 0 ≤ Metric.diam (A : Set R2d) / 2 - Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) - 1)
    {p q : R2d} (hseg : segment ℝ p q ⊆ frontier (convexHull ℝ (A : Set R2d))) :
    dist p q ≤ 2 * Real.sqrt ((Metric.diam (A : Set R2d) / 2 + Real.sqrt (2 * Metric.diam (A : Set R2d) /
      Real.sqrt 3)) ^ 2 - (Metric.diam (A : Set R2d) / 2 - Real.sqrt (2 * Metric.diam (A : Set R2d) /
      Real.sqrt 3) - 1) ^ 2) := by
  have hne : A.Nonempty := nonempty_of_diam_pos (by linarith)
  have hs0a := IsOptimal.s0a hPal hBon l4Area h.1 hD
  have hge := palRadius_ge hPal hne
  have hM0 : 0 ≤ Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) := Real.sqrt_nonneg _
  have hr : 0 ≤ Metric.diam (A : Set R2d) - palRadius hPal A - 1 := by linarith
  have hc := h.c3c hPal hr hseg
  set D := Metric.diam (A : Set R2d)
  set M := Real.sqrt (2 * D / Real.sqrt 3)
  set R := palRadius hPal A
  have hR0 : 0 ≤ R := by linarith
  have h1 : R ^ 2 ≤ (D / 2 + M) ^ 2 := pow_le_pow_left₀ hR0 (by linarith) 2
  have h2 : (D / 2 - M - 1) ^ 2 ≤ (D - R - 1) ^ 2 := pow_le_pow_left₀ hM (by linarith) 2
  have hs := Real.sqrt_le_sqrt (show R ^ 2 - (D - R - 1) ^ 2 ≤ (D / 2 + M) ^ 2 - (D / 2 - M - 1) ^ 2 by linarith)
  linarith
theorem c4_normals {e f : R2d} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ Real.pi) :
    ‖(-Real.sin a) • e + Real.cos a • f‖ = 1 ∧ ‖Real.sin b • e + Real.cos b • f‖ = 1 ∧
      InnerProductGeometry.angle ((-Real.sin a) • e + Real.cos a • f) (Real.sin b • e + Real.cos b • f) = a + b := by
  have hfe : inner ℝ f e = 0 := by
    rw [real_inner_comm]
    exact hef
  have hee : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, he]
    norm_num
  have hff : inner ℝ f f = 1 := by
    rw [real_inner_self_eq_norm_sq, hf]
    norm_num
  have key : ∀ p q r s : ℝ, inner ℝ (p • e + q • f) (r • e + s • f) = p * r + q * s := by
    intro p q r s
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hee, hff, hef, hfe]
    ring
  have hn : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 → ‖p • e + q • f‖ = 1 := by
    intro p q hpq
    have h1 := key p q p q
    rw [real_inner_self_eq_norm_sq] at h1
    have h2 : ‖p • e + q • f‖ ^ 2 = 1 := by
      rw [h1]
      nlinarith [hpq]
    have h3 := norm_nonneg (p • e + q • f)
    nlinarith [h2, h3]
  have hna : ‖(-Real.sin a) • e + Real.cos a • f‖ = 1 :=
    hn _ _ (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq a)
  have hnb : ‖Real.sin b • e + Real.cos b • f‖ = 1 := hn _ _ (Real.sin_sq_add_cos_sq b)
  refine ⟨hna, hnb, ?_⟩
  unfold InnerProductGeometry.angle
  rw [key, hna, hnb, mul_one, div_one,
    show -Real.sin a * Real.sin b + Real.cos a * Real.cos b = Real.cos (a + b) by rw [Real.cos_add]; ring]
  exact Real.arccos_cos (by linarith) hab
theorem angle_le_two_arcsin {x y : R2d} {c : ℝ} (hc : 0 < c) (hx : c ≤ ‖x‖) (hy : c ≤ ‖y‖) :
    InnerProductGeometry.angle x y ≤ 2 * Real.arcsin (min 1 (‖x - y‖ / (2 * c))) := by
  have hθ0 := InnerProductGeometry.angle_nonneg x y
  have hθπ := InnerProductGeometry.angle_le_pi x y
  have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm x y
  have hsub := norm_sub_sq_real x y
  generalize InnerProductGeometry.angle x y = θ at hθ0 hθπ hcos ⊢
  have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have e1 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at e1
    have e2 := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hin : inner ℝ x y = (1 - 2 * Real.sin (θ / 2) ^ 2) * (‖x‖ * ‖y‖) := by
    rw [← hcos, hhalf]
  have hs0 : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs1 : Real.sin (θ / 2) ≤ 1 := Real.sin_le_one _
  have hxy : c * c ≤ ‖x‖ * ‖y‖ := mul_le_mul hx hy hc.le (by linarith)
  have key : (2 * c * Real.sin (θ / 2)) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hsub, hin]
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_le_mul_of_nonneg_right hxy (sq_nonneg (Real.sin (θ / 2)))]
  have key2 : 2 * c * Real.sin (θ / 2) ≤ ‖x - y‖ :=
    (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 key
  have hsle : Real.sin (θ / 2) ≤ min 1 (‖x - y‖ / (2 * c)) := by
    refine le_min hs1 ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hmin0 : 0 ≤ min 1 (‖x - y‖ / (2 * c)) := le_min zero_le_one (by positivity)
  have harc : θ / 2 ≤ Real.arcsin (min 1 (‖x - y‖ / (2 * c))) :=
    (Real.le_arcsin_iff_sin_le ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith, min_le_left _ _⟩).2 hsle
  linarith
theorem IsMinimalOptimum.c4 (hPal : PalCompletion) {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A)
    (hr : 0 < Metric.diam (A : Set R2d) - palRadius hPal A - 1) {t t' nrm nrm' : R2d}
    (ht : t ∈ convexHull ℝ (A : Set R2d)) (ht' : t' ∈ convexHull ℝ (A : Set R2d)) (hn : ‖nrm‖ = 1)
    (hn' : ‖nrm'‖ = 1) (hnor : ∀ y ∈ convexHull ℝ (A : Set R2d), inner ℝ (y - t) nrm ≤ 0)
    (hnor' : ∀ y ∈ convexHull ℝ (A : Set R2d), inner ℝ (y - t') nrm' ≤ 0) :
    InnerProductGeometry.angle nrm nrm' ≤
      2 * Real.arccos ((Metric.diam (A : Set R2d) - palRadius hPal A - 1) / palRadius hPal A) +
        2 * Real.arcsin (min 1 (dist t t' / (2 * (Metric.diam (A : Set R2d) - palRadius hPal A - 1)))) := by
  have hA1 := h.c3b_angle hPal ht hn hnor hr
  have hA2 := h.c3b_angle hPal ht' hn' hnor' hr
  have hb1 := (h.c3b hPal ht hn hnor hr.le).2.1
  have hb2 := (h.c3b hPal ht' hn' hnor' hr.le).2.1
  rw [dist_eq_norm] at hb1 hb2
  have hT := InnerProductGeometry.angle_le_angle_add_angle nrm (t - palCentre hPal A) nrm'
  have hT2 := InnerProductGeometry.angle_le_angle_add_angle (t - palCentre hPal A) (t' - palCentre hPal A) nrm'
  have hθ := angle_le_two_arcsin hr hb1 hb2
  rw [show t - palCentre hPal A - (t' - palCentre hPal A) = t - t' by abel, ← dist_eq_norm] at hθ
  rw [InnerProductGeometry.angle_comm (t' - palCentre hPal A) nrm'] at hT2
  linarith
theorem IsMinimalOptimum.c4_cap (hPal : PalCompletion) (hBon : Bonnesen) {n : ℕ} {A : Finset R2d}
    (h : IsMinimalOptimum n A) (hD : 2 ≤ Metric.diam (A : Set R2d))
    (hM : 0 < Metric.diam (A : Set R2d) / 2 - Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) - 1)
    {t t' e f : R2d} (ht : t ∈ convexHull ℝ (A : Set R2d)) (ht' : t' ∈ convexHull ℝ (A : Set R2d))
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ Real.pi)
    (hnor : ∀ y ∈ convexHull ℝ (A : Set R2d), inner ℝ (y - t) ((-Real.sin a) • e + Real.cos a • f) ≤ 0)
    (hnor' : ∀ y ∈ convexHull ℝ (A : Set R2d), inner ℝ (y - t') (Real.sin b • e + Real.cos b • f) ≤ 0) :
    a + b ≤ 2 * Real.arccos ((Metric.diam (A : Set R2d) / 2 -
        Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) - 1) /
        (Metric.diam (A : Set R2d) / 2 + Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3))) +
      2 * Real.arcsin (min 1 (dist t t' / (2 * (Metric.diam (A : Set R2d) / 2 -
        Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) - 1)))) := by
  obtain ⟨hna, hnb, hang⟩ := c4_normals he hf hef ha hb hab
  obtain ⟨h1, -, h3⟩ := kappa_le hPal hBon h.1 hD hM
  have hr : 0 < Metric.diam (A : Set R2d) - palRadius hPal A - 1 := by linarith
  have hc4 := h.c4 hPal hr ht ht' hna hnb hnor hnor'
  rw [hang] at hc4
  have hdiv : dist t t' / (2 * (Metric.diam (A : Set R2d) - palRadius hPal A - 1)) ≤
      dist t t' / (2 * (Metric.diam (A : Set R2d) / 2 -
        Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) - 1)) :=
    div_le_div_of_nonneg_left dist_nonneg (by linarith) (by linarith)
  have hasin := Real.arcsin_le_arcsin (min_le_min_left 1 hdiv)
  linarith
theorem c4_height {a b ℓ x y s : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hb0 : 0 < b) (hb : b < Real.pi / 2)
    (hy : 0 ≤ y) (hya : y ≤ x * Real.tan a) (hyb : y ≤ (ℓ - x) * Real.tan b) (hs : a + b ≤ s)
    (hsπ : s < Real.pi) :
    y ≤ ℓ / 2 * Real.tan (s / 2) := by
  obtain ⟨-, -, hℓ⟩ := c2_core ha0 ha hb0 hb hy hya hyb
  obtain ⟨h1, h2, -⟩ := c2b ha0 ha hb0 hb hy hya hyb
  have htan : Real.tan ((a + b) / 2) ≤ Real.tan (s / 2) :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
  have := mul_le_mul_of_nonneg_left htan (by linarith : (0 : ℝ) ≤ ℓ / 2)
  linarith
end Erdos99Lean
end

section -- Erdos99Lean.LBonCore
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
def BonnesenRAt (K : Set R2d) : Prop :=
  planeArea K ≤ convexPerimeter K * encRadius K - Real.pi * encRadius K ^ 2
def BonnesenRHull : Prop :=
  ∀ A : Finset R2d, A.Nonempty → BonnesenRAt (convexHull ℝ (A : Set R2d))
theorem four_pi_mul_le_sq_of_bonnesenR {a L R : ℝ} (h : a ≤ L * R - Real.pi * R ^ 2) :
    4 * Real.pi * a ≤ L ^ 2 := by
  have hpi := Real.pi_pos
  have h4 : 4 * Real.pi * a ≤ 4 * Real.pi * (L * R - Real.pi * R ^ 2) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  nlinarith [sq_nonneg (L - 2 * Real.pi * R)]
theorem s0a_arith_R {R L a D : ℝ} (hBR : a ≤ L * R - Real.pi * R ^ 2) (hL : L ≤ Real.pi * D)
    (ha : Real.pi * D ^ 2 / 4 - 2 * Real.pi / Real.sqrt 3 * D ≤ a) (hR : D / 2 ≤ R) (hD : 0 ≤ D) :
    R - D / 2 ≤ Real.sqrt (2 * D / Real.sqrt 3) := by
  have hpi := Real.pi_pos
  have hR0 : 0 ≤ R := by linarith
  have h1 : L * R ≤ Real.pi * D * R := mul_le_mul_of_nonneg_right hL hR0
  have hkey : Real.pi * (R - D / 2) ^ 2 ≤ Real.pi * (2 * D / Real.sqrt 3) := by
    have e1 : Real.pi * (R - D / 2) ^ 2 = Real.pi * R ^ 2 - Real.pi * D * R + Real.pi * D ^ 2 / 4 := by ring
    have e2 : Real.pi * (2 * D / Real.sqrt 3) = 2 * Real.pi / Real.sqrt 3 * D := by ring
    rw [e1, e2]
    linarith
  have hsq : (R - D / 2) ^ 2 ≤ 2 * D / Real.sqrt 3 := le_of_mul_le_mul_left hkey hpi
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
theorem s0a_hull_of_area_R {A : Finset R2d} (hA : A.Nonempty) (hBR : BonnesenRAt (convexHull ℝ (A : Set R2d)))
    (hL4 : L4AreaAt A) :
    hullRadius A - Metric.diam (A : Set R2d) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) := by
  obtain ⟨hK, -, hne, -, -, -⟩ := hull_facts hA
  obtain ⟨-, hper⟩ := convexPerimeter_le_pi_mul_diam hne hK.isBounded
  rw [convexHull_diam] at hper
  unfold L4AreaAt at hL4
  unfold BonnesenRAt at hBR
  exact s0a_arith_R hBR hper hL4 (hullRadius_ge hA) Metric.diam_nonneg
theorem IsOptimal.s0a_hull_R (hBR : BonnesenRHull) (hL4 : L4Area) {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A)
    (hD : 2 ≤ Metric.diam (A : Set R2d)) :
    hullRadius A - Metric.diam (A : Set R2d) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) := by
  have hne := nonempty_of_diam_pos (by linarith : 0 < Metric.diam (A : Set R2d))
  exact s0a_hull_of_area_R hne (hBR A hne) (hL4 n A hA hD)
theorem IsOptimal.s0a_hull_pos_R (hBR : BonnesenRHull) (hL4 : L4Area) {n : ℕ} {A : Finset R2d}
    (hA : IsOptimal n A) (hD : 0 < Metric.diam (A : Set R2d)) :
    hullRadius A - Metric.diam (A : Set R2d) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) := by
  rcases lt_or_ge (Metric.diam (A : Set R2d)) 2 with h2 | h2
  · have hne := nonempty_of_diam_pos hD
    obtain ⟨-, -, -, hdist, hsub, -⟩ := hull_facts hne
    obtain ⟨t, ht, w, hw, htw⟩ := exists_dist_eq_diam A hne
    have h9 : hullRadius A ≤ 9 / 10 * Metric.diam (A : Set R2d) :=
      encRadius_le_of_pair Metric.diam_nonneg hdist (hsub (Finset.mem_coe.2 ht)) (hsub (Finset.mem_coe.2 hw)) htw
    exact s0a_small hD.le (by linarith) h9
  · exact hA.s0a_hull_R hBR hL4 h2
theorem IsOptimal.rho_hull_le_rpow_pos_R (hBR : BonnesenRHull) (hL4 : L4Area) {n : ℕ} {A : Finset R2d}
    (hA : IsOptimal n A) (hD : 0 < Metric.diam (A : Set R2d)) :
    hullRho A ≤ 10367 / 10000 * Metric.diam (A : Set R2d) ^ ((3 : ℝ) / 4) +
      5571 / 10000 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) :=
  rho_bound_rpow hD.le (hullRadius_ge (nonempty_of_diam_pos hD)) (hA.s0a_hull_pos_R hBR hL4 hD)
theorem IsOptimal.s0a_hull_bon_R (hBR : BonnesenRHull) {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A)
    (hD : 2 ≤ Metric.diam (A : Set R2d)) :
    hullRadius A - Metric.diam (A : Set R2d) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) :=
  hA.s0a_hull_R hBR l4Area hD
theorem IsOptimal.s0a_hull_pos_bon_R (hBR : BonnesenRHull) {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A)
    (hD : 0 < Metric.diam (A : Set R2d)) :
    hullRadius A - Metric.diam (A : Set R2d) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) :=
  hA.s0a_hull_pos_R hBR l4Area hD
theorem bonnesenRAt_hull_sing : BonnesenRAt (convexHull ℝ (LC4Ex.sing : Set R2d)) := by
  unfold BonnesenRAt
  rw [LC4Ex.hull_sing, LC4Ex.encRadius_zero, LC4Ex.convexPerimeter_zero, LC4Ex.planeArea_zero]
  norm_num
theorem s0a_arith_R_instance : (1 : ℝ) - 2 / 2 ≤ Real.sqrt (2 * 2 / Real.sqrt 3) := by
  have hpi := Real.pi_pos
  have hs : (0 : ℝ) < Real.sqrt 3 := by positivity
  refine s0a_arith_R (L := 2 * Real.pi) (a := Real.pi) (by nlinarith) (by nlinarith) ?_ (by norm_num) (by norm_num)
  have h : 0 ≤ 2 * Real.pi / Real.sqrt 3 * 2 := by positivity
  nlinarith
end Erdos99Lean
end

section -- Erdos99Lean.LC7K3
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem k3_inner_arith {e1 e2 p1 p2 x1 x2 ℓ r : ℝ} (hℓ : 0 < ℓ) (hℓ2 : ℓ ^ 2 = e1 ^ 2 + e2 ^ 2)
    (hr : 0 ≤ r) (hr2 : r ^ 2 = x1 ^ 2 + x2 ^ 2) (hδ : 0 < e1 * p2 - e2 * p1)
    (hβ : 0 ≤ e1 * x2 - e2 * x1) (hα : 0 ≤ x1 * p2 - x2 * p1) (hg : ℓ ^ 2 / 2 ≤ e1 * p1 + e2 * p2) :
    r * ℓ / 2 ≤ x1 * p1 + x2 * p2 := by
  have hp2 : 0 ≤ p1 ^ 2 + p2 ^ 2 := by positivity
  have hℓsq : 0 < ℓ ^ 2 := pow_pos hℓ 2
  have hg0 : 0 < e1 * p1 + e2 * p2 := by linarith
  have h1 : (e1 * p2 - e2 * p1) * (x1 * p1 + x2 * p2) =
      (x1 * p2 - x2 * p1) * (e1 * p1 + e2 * p2) + (e1 * x2 - e2 * x1) * (p1 ^ 2 + p2 ^ 2) := by ring
  have hs0 : 0 ≤ x1 * p1 + x2 * p2 := by
    have h0 : (e1 * p2 - e2 * p1) * 0 ≤ (e1 * p2 - e2 * p1) * (x1 * p1 + x2 * p2) := by
      rw [h1, mul_zero]
      exact add_nonneg (mul_nonneg hα hg0.le) (mul_nonneg hβ hp2)
    exact le_of_mul_le_mul_left h0 hδ
  have h2 : (x1 * p1 + x2 * p2) ^ 2 * ℓ ^ 2 - r ^ 2 * (e1 * p1 + e2 * p2) ^ 2 =
      2 * ((x1 * p2 - x2 * p1) * (e1 * x2 - e2 * x1) * (e1 * p1 + e2 * p2)) +
        (e1 * x2 - e2 * x1) ^ 2 * (p1 ^ 2 + p2 ^ 2) := by
    rw [hℓ2, hr2]
    ring
  have h2a : 0 ≤ (x1 * p2 - x2 * p1) * (e1 * x2 - e2 * x1) * (e1 * p1 + e2 * p2) :=
    mul_nonneg (mul_nonneg hα hβ) hg0.le
  have h2b : 0 ≤ (e1 * x2 - e2 * x1) ^ 2 * (p1 ^ 2 + p2 ^ 2) := mul_nonneg (sq_nonneg _) hp2
  have h3 : r * (e1 * p1 + e2 * p2) ≤ (x1 * p1 + x2 * p2) * ℓ := by
    by_contra hcon
    rw [not_le] at hcon
    have h5 : 0 ≤ (x1 * p1 + x2 * p2) * ℓ := mul_nonneg hs0 hℓ.le
    have h6 : 0 < (r * (e1 * p1 + e2 * p2) - (x1 * p1 + x2 * p2) * ℓ) *
        (r * (e1 * p1 + e2 * p2) + (x1 * p1 + x2 * p2) * ℓ) := mul_pos (by linarith) (by linarith)
    nlinarith [h6, h2, h2a, h2b]
  have h7 : r * ℓ / 2 * ℓ ≤ (x1 * p1 + x2 * p2) * ℓ := by
    have h8 := mul_le_mul_of_nonneg_left hg hr
    nlinarith [h8, h3]
  exact le_of_mul_le_mul_right h7 hℓ
theorem k3_inner_arith_sign {e1 e2 p1 p2 x1 x2 ℓ r σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hℓ : 0 < ℓ)
    (hℓ2 : ℓ ^ 2 = e1 ^ 2 + e2 ^ 2) (hr : 0 ≤ r) (hr2 : r ^ 2 = x1 ^ 2 + x2 ^ 2)
    (hδ : 0 < σ * (e1 * p2 - e2 * p1)) (hβ : 0 ≤ σ * (e1 * x2 - e2 * x1))
    (hα : 0 ≤ σ * (x1 * p2 - x2 * p1)) (hg : ℓ ^ 2 / 2 ≤ e1 * p1 + e2 * p2) :
    r * ℓ / 2 ≤ x1 * p1 + x2 * p2 := by
  rcases hσ with rfl | rfl
  · exact k3_inner_arith hℓ hℓ2 hr hr2 (by linarith) (by linarith) (by linarith) hg
  · have h := k3_inner_arith (e1 := e1) (e2 := -e2) (p1 := p1) (p2 := -p2) (x1 := x1) (x2 := -x2)
      (ℓ := ℓ) (r := r) hℓ (by rw [hℓ2]; ring) hr (by rw [hr2]; ring) (by linarith) (by linarith)
      (by linarith) (by linarith)
    linarith
theorem dist_sq_midpoint_le {a b p x : R2d} {D σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hab : a ≠ b)
    (hap : dist a p = D) (hbp : dist b p ≤ D) (hdet : 0 < σ * Erdos99.det2 (b - a) (p - a))
    (hx1 : 0 ≤ σ * Erdos99.det2 (b - a) (x - a)) (hx2 : 0 ≤ σ * Erdos99.det2 (x - a) (p - a)) :
    dist x (midpoint ℝ a p) ^ 2 ≤ D ^ 2 / 4 - dist x a * (dist a b / 2 - dist x a) := by
  have hℓ : 0 < dist a b := dist_pos.2 hab
  have hℓ2 := Erdos99.dist_sq_coord a b
  have hr2 := Erdos99.dist_sq_coord x a
  have hD2 := Erdos99.dist_sq_coord a p
  rw [hap] at hD2
  have hbp2 : dist b p ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hbp 2
  rw [Erdos99.dist_sq_coord] at hbp2
  rw [det2_eq] at hdet hx1 hx2
  simp only [PiLp.sub_apply] at hdet hx1 hx2
  have key := k3_inner_arith_sign (e1 := b 0 - a 0) (e2 := b 1 - a 1) (p1 := p 0 - a 0) (p2 := p 1 - a 1)
    (x1 := x 0 - a 0) (x2 := x 1 - a 1) (ℓ := dist a b) (r := dist x a) hσ hℓ (by rw [hℓ2]; ring)
    dist_nonneg hr2 hdet hx1 hx2 (by nlinarith [hbp2, hD2, hℓ2])
  rw [Erdos99.dist_sq_coord, midpoint_apply, midpoint_apply]
  nlinarith [key, hr2, hD2]
theorem k3_dist_of_halfplanes {A : Finset R2d} {a b p x o : R2d} {R ρ σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (haA : a ∈ A) (hbA : b ∈ A) (hpA : p ∈ A) (hab : a ≠ b)
    (hap : dist a p = Metric.diam (A : Set R2d)) (hdet : 0 < σ * Erdos99.det2 (b - a) (p - a))
    (hx1 : 0 ≤ σ * Erdos99.det2 (b - a) (x - a)) (hx2 : 0 ≤ σ * Erdos99.det2 (x - a) (p - a))
    (hr1 : dist a b / 8 ≤ dist x a) (hr2 : dist x a ≤ 3 * dist a b / 8)
    (hAo : (A : Set R2d) ⊆ Metric.closedBall o R) (hρ : dist (midpoint ℝ a p) o ≤ ρ)
    {t : R2d} (ht : t ∈ diamPoints A) :
    3 * dist a b ^ 2 / (64 * Metric.diam (A : Set R2d)) - (R - Metric.diam (A : Set R2d) / 2) - ρ ≤
      dist x t := by
  obtain ⟨D, hD⟩ : ∃ D, D = Metric.diam (A : Set R2d) := ⟨_, rfl⟩
  rw [← hD] at hap ⊢
  have hℓ : 0 < dist a b := dist_pos.2 hab
  have hℓD : dist a b ≤ D := by
    rw [hD]
    exact dist_le_diam A a b haA hbA
  have hD0 : 0 < D := lt_of_lt_of_le hℓ hℓD
  have hbp : dist b p ≤ D := by
    rw [hD]
    exact dist_le_diam A b p hbA hpA
  have h1 := dist_sq_midpoint_le hσ hab hap hbp hdet hx1 hx2
  have h2 : 3 * dist a b ^ 2 / 64 ≤ dist x a * (dist a b / 2 - dist x a) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hr2)]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 3 * dist a b ^ 2 / (64 * D) := ⟨_, rfl⟩
  have hτD : τ * D = 3 * dist a b ^ 2 / 64 := by
    rw [hτ, ← div_div, div_mul_cancel₀ _ hD0.ne']
  have hτle : τ ≤ D / 2 := by
    have h4 : τ * D ≤ D / 2 * D := by
      rw [hτD]
      nlinarith [mul_nonneg (sub_nonneg.2 hℓD) hℓ.le, mul_nonneg (sub_nonneg.2 hℓD) hD0.le]
    exact le_of_mul_le_mul_right h4 hD0
  rw [← hτ]
  have h3 : dist x (midpoint ℝ a p) ≤ D / 2 - τ := by
    by_contra hcon
    rw [not_le] at hcon
    have h5 : 0 < (dist x (midpoint ℝ a p) - (D / 2 - τ)) * (dist x (midpoint ℝ a p) + (D / 2 - τ)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [h1, h2, hτD, sq_nonneg τ, h5]
  obtain ⟨-, q, hqA, htq⟩ := (mem_diamPoints A t).1 ht
  rw [← hD] at htq
  have hq := Metric.mem_closedBall.1 (hAo (Finset.mem_coe.2 hqA))
  have h7 := dist_triangle t o q
  rw [dist_comm o q, htq] at h7
  have h8 := dist_triangle x (midpoint ℝ a p) o
  have h9 := dist_triangle t x o
  rw [dist_comm t x] at h9
  linarith
theorem continuous_det2_toC (u p : R2d) :
    Continuous (fun z : ℂ => Erdos99.det2 u (Erdos99.toC.symm z - p)) := by
  have h : (fun z : ℂ => Erdos99.det2 u (Erdos99.toC.symm z - p)) =
      fun z : ℂ => inner ℝ (Erdos99.toC.symm z - p) (rot90 u) := by
    funext z
    rw [inner_rot90_eq_det2]
  rw [h]
  exact (Erdos99.toC.symm.continuous.sub continuous_const).inner continuous_const
theorem IsLexMinimalOptimum.b3a_closure {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {v w : R2d}
    (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {θm θp : ℝ} (hθm : IsLargestPartnerAngle A v w θm)
    (hθp : IsLargestPartnerAngle A w v θp) {wm wp : R2d} (hwm : wm ∈ A)
    (hvwm : dist v wm = Metric.diam (A : Set R2d)) (hθwm : ∠ w v wm = θm) (hwp : wp ∈ A)
    (hwwp : dist w wp = Metric.diam (A : Set R2d)) (hθwp : ∠ v w wp = θp) :
    ∀ z ∈ closure (pocket A v w),
      0 ≤ Erdos99.det2 (w - v) (Erdos99.toC.symm z - v) ∧
      Erdos99.det2 (wm - v) (Erdos99.toC.symm z - v) ≤ 0 ∧
      0 ≤ Erdos99.det2 (wp - w) (Erdos99.toC.symm z - w) := by
  obtain ⟨-, -, -, -, -, hQ⟩ := h.b3a hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  intro z hz
  have c1 : IsClosed {z : ℂ | (0 : ℝ) ≤ Erdos99.det2 (w - v) (Erdos99.toC.symm z - v)} :=
    isClosed_le continuous_const (continuous_det2_toC (w - v) v)
  have c2 : IsClosed {z : ℂ | Erdos99.det2 (wm - v) (Erdos99.toC.symm z - v) ≤ (0 : ℝ)} :=
    isClosed_le (continuous_det2_toC (wm - v) v) continuous_const
  have c3 : IsClosed {z : ℂ | (0 : ℝ) ≤ Erdos99.det2 (wp - w) (Erdos99.toC.symm z - w)} :=
    isClosed_le continuous_const (continuous_det2_toC (wp - w) w)
  have hsub : pocket A v w ⊆
      {z : ℂ | (0 : ℝ) ≤ Erdos99.det2 (w - v) (Erdos99.toC.symm z - v)} ∩
        ({z : ℂ | Erdos99.det2 (wm - v) (Erdos99.toC.symm z - v) ≤ (0 : ℝ)} ∩
          {z : ℂ | (0 : ℝ) ≤ Erdos99.det2 (wp - w) (Erdos99.toC.symm z - w)}) :=
    fun y hy => ⟨(hQ y hy).1, (hQ y hy).2.1, (hQ y hy).2.2⟩
  obtain ⟨h1, h2, h3⟩ := closure_minimal hsub (c1.inter (c2.inter c3)) hz
  exact ⟨h1, h2, h3⟩
theorem IsLexMinimalOptimum.k3_dist_of_disc {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {v w : R2d} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {o : R2d} {R ρ : ℝ}
    (hAo : (A : Set R2d) ⊆ Metric.closedBall o R)
    (hρ : ∀ t ∈ A, ∀ u ∈ A, dist t u = Metric.diam (A : Set R2d) → dist (midpoint ℝ t u) o ≤ ρ)
    {x : R2d} (hx : Erdos99.toC x ∈ closure (pocket A v w))
    (hr : (dist v w / 8 ≤ dist x v ∧ dist x v ≤ 3 * dist v w / 8) ∨
      (dist v w / 8 ≤ dist x w ∧ dist x w ≤ 3 * dist v w / 8))
    {t : R2d} (ht : t ∈ diamPoints A) :
    3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) - (R - Metric.diam (A : Set R2d) / 2) - ρ ≤
      dist x t := by
  obtain ⟨⟨θm, hθm⟩, -, ⟨θp, hθp⟩, -⟩ := h.exists_angles hs
  obtain ⟨wm, hwm, hvwm, hθwm⟩ := hθm.1
  obtain ⟨wp, hwp, hwwp, hθwp⟩ := hθp.1
  obtain ⟨-, -, -, hHm, hHp, -⟩ := h.b3a hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  have hcl := h.b3a_closure hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp _ hx
  rw [LinearIsometryEquiv.symm_apply_apply] at hcl
  obtain ⟨hc1, hc2, hc3⟩ := hcl
  have hvA : v ∈ A := diamPoints_subset A hs.1
  have hwA : w ∈ A := diamPoints_subset A hs.2.1
  have hvw : v ≠ w := hs.2.2.1
  rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
  · refine k3_dist_of_halfplanes (σ := 1) (Or.inl rfl) hvA hwA hwm hvw hvwm ?_ ?_ ?_ hr1 hr2 hAo
      (hρ v hvA wm hwm hvwm) ht
    · simp only [det2_eq, PiLp.sub_apply] at hHm ⊢
      linarith
    · simp only [det2_eq, PiLp.sub_apply] at hc1 ⊢
      linarith
    · simp only [det2_eq, PiLp.sub_apply] at hc2 ⊢
      linarith
  · have key := k3_dist_of_halfplanes (σ := -1) (x := x) (Or.inr rfl) hwA hvA hwp (Ne.symm hvw) hwwp
      (by
        simp only [det2_eq, PiLp.sub_apply] at hHp ⊢
        linarith)
      (by
        simp only [det2_eq, PiLp.sub_apply] at hc1 ⊢
        linarith)
      (by
        simp only [det2_eq, PiLp.sub_apply] at hc3 ⊢
        linarith)
      (by rw [dist_comm w v]; exact hr1) (by rw [dist_comm w v]; exact hr2) hAo
      (hρ w hwA wp hwp hwwp) ht
    rw [dist_comm w v] at key
    exact key
theorem IsLexMinimalOptimum.k3_dist (hPal : PalCompletion) {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) {v w : R2d} (hs : IsEdgeT A v w) (hlong : 1 < dist v w)
    {x : R2d} (hx : Erdos99.toC x ∈ closure (pocket A v w))
    (hr : (dist v w / 8 ≤ dist x v ∧ dist x v ≤ 3 * dist v w / 8) ∨
      (dist v w / 8 ≤ dist x w ∧ dist x w ≤ 3 * dist v w / 8))
    {t : R2d} (ht : t ∈ diamPoints A) :
    3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) -
        (palRadius hPal A - Metric.diam (A : Set R2d) / 2) - palRho hPal A ≤ dist x t := by
  have hne : A.Nonempty := ⟨v, diamPoints_subset A hs.1⟩
  obtain ⟨hAK, hKB⟩ := subset_palBall hPal hne
  exact h.k3_dist_of_disc hs hlong (hAK.trans hKB)
    (fun t ht u hu htu => (Erdos99Lean.s0b hPal ht hu htu).1) hx hr ht
theorem IsLexMinimalOptimum.k3_dist_hull {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {v w : R2d}
    (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {x : R2d} (hx : Erdos99.toC x ∈ closure (pocket A v w))
    (hr : (dist v w / 8 ≤ dist x v ∧ dist x v ≤ 3 * dist v w / 8) ∨
      (dist v w / 8 ≤ dist x w ∧ dist x w ≤ 3 * dist v w / 8))
    {t : R2d} (ht : t ∈ diamPoints A) :
    3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) -
        (hullRadius A - Metric.diam (A : Set R2d) / 2) - hullRho A ≤ dist x t := by
  have hne : A.Nonempty := ⟨v, diamPoints_subset A hs.1⟩
  obtain ⟨-, -, -, -, hsub, hball⟩ := hull_facts hne
  exact h.k3_dist_of_disc hs hlong (hsub.trans hball)
    (fun t ht u hu htu => (s0b_hull ht hu htu).1) hx hr ht
theorem exists_run (f : ℕ → ℝ) (M : ℕ) {lo hi : ℝ} (hstep : ∀ i, i < M → |f (i + 1) - f i| ≤ 1)
    (h0 : f 0 < lo) (hM : hi < f M) (hlh : lo ≤ hi) :
    ∃ j₁ j₂ : ℕ, j₁ < j₂ ∧ j₂ ≤ M ∧ hi - lo < (j₂ : ℝ) - j₁ ∧
      ∀ j, j₁ < j → j < j₂ → lo ≤ f j ∧ f j ≤ hi := by
  have hex2 : ∃ j, hi < f j := ⟨M, hM⟩
  obtain ⟨j₂, hj₂spec, hj₂min⟩ : ∃ j₂, hi < f j₂ ∧ ∀ j, j < j₂ → f j ≤ hi :=
    ⟨Nat.find hex2, Nat.find_spec hex2, fun j hj => not_lt.1 (Nat.find_min hex2 hj)⟩
  have hj₂M : j₂ ≤ M := by
    by_contra hc
    rw [not_le] at hc
    linarith [hj₂min M hc]
  have hj₂pos : 0 < j₂ := by
    rcases Nat.eq_zero_or_pos j₂ with h | h
    · rw [h] at hj₂spec
      linarith
    · exact h
  obtain ⟨j₁, hj₁le, hj₁spec, hj₁max⟩ : ∃ j₁, j₁ ≤ j₂ - 1 ∧ f j₁ < lo ∧
      ∀ j, j₁ < j → j ≤ j₂ - 1 → ¬ f j < lo :=
    ⟨Nat.findGreatest (fun j => f j < lo) (j₂ - 1), Nat.findGreatest_le _,
      Nat.findGreatest_spec (P := fun j => f j < lo) (Nat.zero_le _) h0,
      fun j hj hjle => Nat.findGreatest_is_greatest hj hjle⟩
  have hlip : ∀ k : ℕ, j₁ + k ≤ j₂ → f (j₁ + k) - f j₁ ≤ (k : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep (j₁ + k) (by omega)
      have h3 := (abs_le.1 h2).2
      have e : j₁ + (k + 1) = j₁ + k + 1 := by omega
      rw [e]
      push_cast
      linarith
  have h4 := hlip (j₂ - j₁) (by omega)
  have e : j₁ + (j₂ - j₁) = j₂ := by omega
  rw [e] at h4
  have e2 : ((j₂ - j₁ : ℕ) : ℝ) = (j₂ : ℝ) - j₁ := Nat.cast_sub (by omega)
  rw [e2] at h4
  refine ⟨j₁, j₂, by omega, hj₂M, by linarith, fun j hj1 hj2 => ?_⟩
  exact ⟨not_lt.1 (hj₁max j hj1 (by omega)), hj₂min j hj2⟩
theorem polygon_walk {S : Finset ℂ}
    (hext : ∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ)))
    (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) {a b : ℂ} (hab : Erdos99.IsCSide S a b) :
    3 ≤ S.card ∧ polyOrbit S b (S.card - 1) = a ∧ (∀ i, polyOrbit S b i ∈ S) ∧
    (∀ i j, i < j → j < S.card → polyOrbit S b i ≠ polyOrbit S b j) ∧
    (∀ i, Erdos99.IsCSide S (polyOrbit S b i) (polyOrbit S b (i + 1))) ∧
    (∀ i, i + 1 < S.card → s(polyOrbit S b i, polyOrbit S b (i + 1)) ≠ s(a, b)) := by
  obtain ⟨c, hc⟩ := hint
  have hint' : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := ⟨c, hc⟩
  have ha : a ∈ S := hab.1
  have hb : b ∈ S := hab.2.1
  have hfS : ∀ i, polyOrbit S b i ∈ S := fun i => Erdos99.PolyCycle.iterate_nxt_mem hext hint' hb i
  have hex : ∃ m, 0 < m ∧ polyOrbit S b m = b := Erdos99.PolyCycle.exists_return hext hint' hb
  obtain ⟨hm0, hmb⟩ := Nat.find_spec hex
  have hmin : ∀ k, 0 < k → k < Nat.find hex → polyOrbit S b k ≠ b :=
    fun k hk hkm hfk => Nat.find_min hex hkm ⟨hk, hfk⟩
  set m := Nat.find hex with hmdef
  have hdist : ∀ i j, i < j → j < m → polyOrbit S b i ≠ polyOrbit S b j := by
    intro i j hij hjm he
    have e : polyOrbit S b j = (Erdos99.PolyCycle.nxt S)^[i] (polyOrbit S b (j - i)) := by
      rw [← polyOrbit_add, Nat.add_sub_of_le hij.le]
    rw [e] at he
    have h := Erdos99.PolyCycle.iterate_nxt_cancel hext hint' hb (hfS (j - i)) i he
    exact hmin (j - i) (by omega) (by omega) h.symm
  have hnxt : Erdos99.PolyCycle.nxt S a = b :=
    Erdos99.PolyCycle.side_succ_unique hext hc (Erdos99.PolyCycle.nxt_side hext hint' ha) hab
  have hlast : polyOrbit S b (m - 1) = a := by
    apply Erdos99.PolyCycle.nxt_injOn hext hint' (hfS _) ha
    have e1 : m - 1 + 1 = m := by omega
    rw [hnxt, ← polyOrbit_succ, e1]
    exact hmb
  have hcardS : S.card ≤ m := by
    have hsub : S ⊆ (Finset.range m).image (polyOrbit S b) := by
      intro x hx
      obtain ⟨i, hi, hix⟩ := Erdos99.PolyCycle.orbit_covers hext hint' hb hm0 hmb hx
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, hix⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range m).le)
  have hcardm : m ≤ S.card := by
    have hinj : Set.InjOn (polyOrbit S b) (Finset.range m : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hdist i j h hj hij
      · exact hdist j i h hi hij.symm
    have hci := Finset.card_image_of_injOn hinj
    rw [Finset.card_range] at hci
    rw [← hci]
    refine Finset.card_le_card (fun x hx => ?_)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hfS i
  have hcard : S.card = m := le_antisymm hcardS hcardm
  have hm3 : 3 ≤ m := (Erdos99.three_le_card_of_interior hint').trans hcardS
  rw [hcard]
  refine ⟨hm3, hlast, hfS, hdist, fun i => ?_, fun i hi he => ?_⟩
  · rw [polyOrbit_succ]
    exact Erdos99.PolyCycle.nxt_side hext hint' (hfS i)
  · rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hdist 0 (i + 1) (by omega) hi ((polyOrbit_zero S b).trans h2.symm)
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact hdist 1 (m - 1) (by omega) (by omega) (h2.trans hlast.symm)
      · exact hdist 0 i hi0 (by omega) ((polyOrbit_zero S b).trans h1.symm)
def IsPocketWalk (A : Finset R2d) (v w : R2d) (S : Finset ℂ) (c : ℕ → R2d) (m : ℕ) : Prop :=
  pocket A v w = interior (convexHull ℝ (S : Set ℂ)) ∧
  EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S ∧
  S.card = m ∧ 3 ≤ m ∧ c 0 = w ∧ c (m - 1) = v ∧
  (∀ i j, i < j → j < m → c i ≠ c j) ∧
  (∀ i, Erdos99.toC (c i) ∈ S) ∧
  (∀ i, c i ∈ core A) ∧
  (∀ i, Erdos99.toC (c i) ∈ closure (pocket A v w)) ∧
  (∀ i, Erdos99.IsCSide S (Erdos99.toC (c i)) (Erdos99.toC (c (i + 1)))) ∧
  (∀ i, i + 1 < m → dist (c i) (c (i + 1)) = 1) ∧
  (∀ i, i + 1 < m → s(Erdos99.toC (c i), Erdos99.toC (c (i + 1))) ∈
    EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) (outerFace (core A)))
theorem IsNormalForm.pocket_side_outer {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : R2d} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {x y : ℂ}
    (hb : s(x, y) ∈ EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w))
    (hne : s(x, y) ≠ s(Erdos99.toC v, Erdos99.toC w)) :
    s(x, y) ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) (outerFace (core A)) := by
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  have hP := hA.primeEdges_isPlaneGraph hsep
  have hcc := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  have hPf : pocket A v w ∈ EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (primeEdges A) :=
    hA.pocket_mem_primeFaces hsep hcc
  have hE' : s(x, y) ∈ primeEdges A := bdryEdges_subset (primeEdges A) (pocket A v w) hb
  have h1 : ¬ dist v w = 1 := ne_of_gt hlong
  have hsub := hA.edgeDarts_subset hTC hsep hSt hs
  unfold edgeDarts at hsub
  rw [if_neg h1] at hsub
  have hO : outerFace (core A) ∈
      EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) :=
    (outerFace_spec (core A) hsC).1
  have key : ∀ a b : ℂ, s(a, b) ∈ primeEdges A → s(a, b) ≠ s(Erdos99.toC v, Erdos99.toC w) →
      leftFace (Erdos99.cVerts (core A)) (primeEdges A) a b = pocket A v w →
      s(a, b) ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) (outerFace (core A)) := by
    intro a b hE hn hL
    have hd : (a, b) ∈ pocketDarts A v w := by
      unfold pocketDarts
      refine Finset.mem_erase.2 ⟨fun e => hn ?_, Finset.mem_filter.2 ⟨(mem_darts hP).2 hE, hL⟩⟩
      rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
    obtain ⟨hdD, hdL⟩ := Finset.mem_filter.1 (hsub hd)
    have hdE : s(a, b) ∈ Erdos99.cUnitEdges (core A) := (mem_darts hPC).1 hdD
    exact (mem_bdryEdges_iff hPC hdE hO).2 (Or.inl hdL)
  rcases (mem_bdryEdges_iff hP hE' hPf).1 hb with hL | hL
  · exact key x y hE' hne hL
  · have h2 := key y x (swap_mem_edges hE') (by rw [Sym2.eq_swap]; exact hne) hL
    rwa [Sym2.eq_swap] at h2
theorem IsLexMinimalOptimum.pocket_side_outer {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {v w : R2d} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {x y : ℂ}
    (hb : s(x, y) ∈ EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w))
    (hne : s(x, y) ≠ s(Erdos99.toC v, Erdos99.toC w)) :
    s(x, y) ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) (outerFace (core A)) :=
  h.isNormalForm.pocket_side_outer (diamPoints_subset_core n A h) h.1.1.2.1.1
    (fun p hp q hq => core_unit_chain h p q hp hq) hs hlong hb hne
theorem IsNormalForm.pocket_walk {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : R2d} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) :
    ∃ (S : Finset ℂ) (c : ℕ → R2d) (m : ℕ), IsPocketWalk A v w S c m ∧ dist v w + 1 < (m : ℝ) := by
  obtain ⟨hPf, -, -, -, -, -, S, hSC, hext, hFS, hbd, hside, -⟩ := hA.pocket_spec_T hTC hsep hs hlong
  have hPSU := hA.pocketSidesUnit hTC hsep hSt hs hlong
  rw [pocketSidesUnit_iff hbd] at hPSU
  have hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := by
    obtain ⟨x, hx, hxP⟩ := EstablishedExternalResults.mem_faces_iff.1 hPf
    refine ⟨x, ?_⟩
    rw [← hFS, hxP]
    exact mem_connectedComponentIn hx
  have hsC := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  have hleft : ∀ x ∈ core A, 0 ≤ Erdos99.det2 (w - v) (x - v) := hsC.2.2.2
  obtain ⟨hvS, hwS⟩ := mem_of_mem_cSides hside
  have hvw : v ≠ w := hs.2.2.1
  have hab : Erdos99.IsCSide S (Erdos99.toC v) (Erdos99.toC w) := by
    refine ⟨hvS, hwS, fun e => hvw (Erdos99.toC.injective e), fun z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hSC hz)
    rw [Erdos99.im_wc_toC]
    exact div_nonneg (hleft y hy) (Complex.normSq_nonneg _)
  obtain ⟨hm3, hlast, hfS, hdist, hsides, hne⟩ := polygon_walk hext hint hab
  obtain ⟨c, hc⟩ : ∃ c : ℕ → R2d, ∀ i, c i = Erdos99.toC.symm (polyOrbit S (Erdos99.toC w) i) :=
    ⟨_, fun _ => rfl⟩
  have hcz : ∀ i, Erdos99.toC (c i) = polyOrbit S (Erdos99.toC w) i := fun i => by
    rw [hc, LinearIsometryEquiv.apply_symm_apply]
  have hmemS : ∀ x y : ℂ, Erdos99.IsCSide S x y → s(x, y) ∈ Erdos99.cSides S := fun x y hxy =>
    Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hxy.1, hxy.2.1⟩, hxy⟩, rfl⟩
  have hstepS : ∀ i, i + 1 < S.card →
      s(Erdos99.toC (c i), Erdos99.toC (c (i + 1))) ∈ Erdos99.cSides S ∧
      s(Erdos99.toC (c i), Erdos99.toC (c (i + 1))) ≠ s(Erdos99.toC v, Erdos99.toC w) := by
    intro i hi
    rw [hcz, hcz]
    exact ⟨hmemS _ _ (hsides i), hne i hi⟩
  have hunit : ∀ i, i + 1 < S.card → dist (c i) (c (i + 1)) = 1 := by
    intro i hi
    obtain ⟨hmem, hn⟩ := hstepS i hi
    obtain ⟨p, -, q, -, hpq, heq⟩ := hPSU _ hmem hn
    rw [← Erdos99.toC.dist_map]
    rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, Erdos99.toC.dist_map, hpq]
    · rw [h1, h2, Erdos99.toC.dist_map, dist_comm, hpq]
  have hcl : ∀ i, Erdos99.toC (c i) ∈ closure (pocket A v w) := by
    intro i
    rw [hcz, hFS, (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure (subset_convexHull ℝ _ (Finset.mem_coe.2 (hfS i)))
  have hc0 : c 0 = w := by
    rw [hc, polyOrbit_zero, LinearIsometryEquiv.symm_apply_apply]
  have hcm : c (S.card - 1) = v := by
    rw [hc, hlast, LinearIsometryEquiv.symm_apply_apply]
  have hinjc : ∀ i j, i < j → j < S.card → c i ≠ c j := by
    intro i j hij hj e
    exact hdist i j hij hj (by rw [← hcz, ← hcz, e])
  have hcS : ∀ i, Erdos99.toC (c i) ∈ S := by
    intro i
    rw [hcz]
    exact hfS i
  have hcC : ∀ i, c i ∈ core A := by
    intro i
    obtain ⟨y, hy, hyz⟩ := Finset.mem_image.1 (hSC (hfS i))
    rw [hc, ← hyz, LinearIsometryEquiv.symm_apply_apply]
    exact hy
  have hsidec : ∀ i, Erdos99.IsCSide S (Erdos99.toC (c i)) (Erdos99.toC (c (i + 1))) := by
    intro i
    rw [hcz, hcz]
    exact hsides i
  have houter : ∀ i, i + 1 < S.card → s(Erdos99.toC (c i), Erdos99.toC (c (i + 1))) ∈
      EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) (outerFace (core A)) := by
    intro i hi
    obtain ⟨hmem, hn⟩ := hstepS i hi
    rw [← hbd] at hmem
    exact hA.pocket_side_outer hTC hsep hSt hs hlong hmem hn
  have hW : IsPocketWalk A v w S c S.card := by
    unfold IsPocketWalk
    exact ⟨hFS, hbd, rfl, hm3, hc0, hcm, hinjc, hcS, hcC, hcl, hsidec, hunit, houter⟩
  refine ⟨S, c, S.card, hW, ?_⟩
  have hm : 3 ≤ S.card := hm3
  by_contra hge0
  have hge := not_lt.1 hge0
  have h01 : dist (c 0) (c 1) = 1 := hunit 0 (by omega)
  have hpath2 : dist (c 1) (c (S.card - 2 + 1)) ≤
      ∑ i ∈ Finset.range (S.card - 2), dist (c (i + 1)) (c (i + 1 + 1)) :=
    dist_le_range_sum_dist (fun i => c (i + 1)) (S.card - 2)
  have hsum2 : ∀ i ∈ Finset.range (S.card - 2), dist (c (i + 1)) (c (i + 1 + 1)) = 1 :=
    fun i hi => hunit (i + 1) (by rw [Finset.mem_range] at hi; omega)
  have e2 : S.card - 2 + 1 = S.card - 1 := by omega
  rw [Finset.sum_congr rfl hsum2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, e2, hcm,
    Nat.cast_sub (by omega : 2 ≤ S.card)] at hpath2
  push_cast at hpath2
  have htri := dist_triangle w (c 1) v
  rw [hc0] at h01
  have hcomm := dist_comm w v
  have heq : dist w (c 1) + dist (c 1) v = dist w v := by linarith
  have hseg : c 1 ∈ segment ℝ w v := mem_segment_iff_wbtw.2 (dist_add_dist_eq_iff.1 heq)
  have hne_w : w ≠ c 1 := by
    intro e
    rw [← e, dist_self] at h01
    norm_num at h01
  have hne_v : v ≠ c 1 := by
    intro e
    exact hinjc 1 (S.card - 1) (by omega) (by omega) (by rw [hcm]; exact e.symm)
  have hopen := mem_openSegment_of_ne_left_right hne_w hne_v hseg
  exact hA.edgeT_not_mem_openSegment hTC hs (hcC 1) (by rw [openSegment_symm]; exact hopen)
theorem IsLexMinimalOptimum.pocket_walk {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {v w : R2d}
    (hs : IsEdgeT A v w) (hlong : 1 < dist v w) :
    ∃ (S : Finset ℂ) (c : ℕ → R2d) (m : ℕ), IsPocketWalk A v w S c m ∧ dist v w + 1 < (m : ℝ) :=
  h.isNormalForm.pocket_walk (diamPoints_subset_core n A h) h.1.1.2.1.1
    (fun p hp q hq => core_unit_chain h p q hp hq) hs hlong
theorem IsPocketWalk.exists_index {A : Finset R2d} {v w : R2d} {S : Finset ℂ} {c : ℕ → R2d} {m : ℕ}
    (hW : IsPocketWalk A v w S c m) {y : ℂ} (hy : y ∈ S) : ∃ i, i < m ∧ Erdos99.toC (c i) = y := by
  obtain ⟨-, -, hcard, -, -, -, hinj, hcS, -⟩ := hW
  have hinj' : Set.InjOn (fun i => Erdos99.toC (c i)) (Finset.range m : Set ℕ) := by
    intro i hi k hk hik
    rw [Finset.coe_range, Set.mem_Iio] at hi hk
    have hik' : c i = c k := Erdos99.toC.injective hik
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hinj i k hlt hk hik'
    · exact hinj k i hlt hi hik'.symm
  have hsub : (Finset.range m).image (fun i => Erdos99.toC (c i)) ⊆ S := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hcS i
  have hcardI : ((Finset.range m).image (fun i => Erdos99.toC (c i))).card = m := by
    rw [Finset.card_image_of_injOn hinj', Finset.card_range]
  have heq : (Finset.range m).image (fun i => Erdos99.toC (c i)) = S :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hcardI, hcard]))
  rw [← heq] at hy
  obtain ⟨i, hi, hiy⟩ := Finset.mem_image.1 hy
  exact ⟨i, Finset.mem_range.1 hi, hiy⟩
theorem IsLexMinimalOptimum.pocket_corner_not_diam {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {v w : R2d} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {S : Finset ℂ} {c : ℕ → R2d} {m : ℕ}
    (hW : IsPocketWalk A v w S c m) {j : ℕ} (hj0 : 0 < j) (hjm : j < m - 1) : c j ∉ diamPoints A := by
  intro hT
  obtain ⟨-, hbd, -, -, hc0, hcm, hinj, hcS, -, hcl, -, -, -⟩ := id hW
  obtain ⟨⟨θm, hθm⟩, -, ⟨θp, hθp⟩, -⟩ := h.exists_angles hs
  obtain ⟨wm, hwm, hvwm, hθwm⟩ := hθm.1
  obtain ⟨wp, hwp, hwwp, hθwp⟩ := hθp.1
  obtain ⟨z, hz1, -, hT3, -, -, -, -⟩ := h.b3a_triangle hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  have hclo := h.b3a_closure hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  have hvA : v ∈ A := diamPoints_subset A hs.1
  have hwA : w ∈ A := diamPoints_subset A hs.2.1
  have hpv : c j ≠ v := by
    intro e
    exact hinj j (m - 1) hjm (by omega) (by rw [hcm]; exact e)
  have hpw : c j ≠ w := by
    intro e
    exact hinj 0 j hj0 (by omega) (by rw [hc0]; exact e.symm)
  have hpΔ : c j ∈ convexHull ℝ ({v, w, z} : Set R2d) := by
    rw [← hT3]
    have h1 := hclo _ (hcl j)
    rw [LinearIsometryEquiv.symm_apply_apply] at h1
    exact h1
  obtain ⟨hpA, q, hqA, hpq⟩ := (mem_diamPoints A (c j)).1 hT
  have hD1 : 1 < Metric.diam (A : Set R2d) := lt_of_lt_of_le hlong (dist_le_diam A v w hvA hwA)
  have hpq_ne : c j ≠ q := by
    intro e
    rw [← e, dist_self] at hpq
    linarith
  have hext := E99.Skeleton.mem_extremePoints_of_dist_eq_diam hpA hqA hpq hpq_ne
  have hvK : v ∈ convexHull ℝ (A : Set R2d) := subset_convexHull ℝ _ (Finset.mem_coe.2 hvA)
  have hwK : w ∈ convexHull ℝ (A : Set R2d) := subset_convexHull ℝ _ (Finset.mem_coe.2 hwA)
  have hwmK : wm ∈ convexHull ℝ (A : Set R2d) := subset_convexHull ℝ _ (Finset.mem_coe.2 hwm)
  have hzK : z ∈ convexHull ℝ (A : Set R2d) := (convex_convexHull ℝ _).segment_subset hvK hwmK hz1
  have hsubΔ : convexHull ℝ ({v, w, z} : Set R2d) ⊆ convexHull ℝ (A : Set R2d) := by
    refine convexHull_min (fun y hy => ?_) (convex_convexHull ℝ _)
    rcases hy with rfl | rfl | rfl
    · exact hvK
    · exact hwK
    · exact hzK
  have hpext : c j ∈ Set.extremePoints ℝ (convexHull ℝ ({v, w, z} : Set R2d)) :=
    inter_extremePoints_subset_extremePoints_of_subset hsubΔ ⟨hpΔ, hext⟩
  have hp3 : c j ∈ ({v, w, z} : Set R2d) := extremePoints_convexHull_subset hpext
  have hpz : c j = z := by
    rcases hp3 with e | e | e
    · exact absurd e hpv
    · exact absurd e hpw
    · exact e
  have hzwm : c j = wm := by
    by_contra hne
    have hopen : c j ∈ openSegment ℝ v wm :=
      mem_openSegment_of_ne_left_right (Ne.symm hpv) (Ne.symm hne) (by rw [hpz]; exact hz1)
    have h2 := (mem_extremePoints.1 hext).2 v hvK wm hwmK hopen
    exact hpv h2.1.symm
  have hsideP : Erdos99.IsCSide S (Erdos99.toC (c j)) (Erdos99.toC v) := by
    refine ⟨hcS j, ?_, fun e => hpv (Erdos99.toC.injective e), fun y hy => ?_⟩
    · rw [← hcm]
      exact hcS (m - 1)
    · obtain ⟨i, -, rfl⟩ := hW.exists_index hy
      rw [Erdos99.im_wc_toC]
      refine div_nonneg ?_ (Complex.normSq_nonneg _)
      have h1 := (hclo _ (hcl i)).2.1
      rw [LinearIsometryEquiv.symm_apply_apply] at h1
      rw [hzwm]
      simp only [det2_eq, PiLp.sub_apply] at h1 ⊢
      linarith
  have hmemS : s(Erdos99.toC (c j), Erdos99.toC v) ∈ Erdos99.cSides S :=
    Finset.mem_image.2 ⟨(Erdos99.toC (c j), Erdos99.toC v),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hsideP.1, hsideP.2.1⟩, hsideP⟩, rfl⟩
  have hPSU := h.pocketSidesUnit hs hlong
  rw [pocketSidesUnit_iff hbd] at hPSU
  have hne' : s(Erdos99.toC (c j), Erdos99.toC v) ≠ s(Erdos99.toC v, Erdos99.toC w) := by
    intro e
    rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hpv (Erdos99.toC.injective h1)
    · exact hpw (Erdos99.toC.injective h1)
  obtain ⟨a, -, b, -, hab1, heq⟩ := hPSU _ hmemS hne'
  have hd1 : dist (c j) v = 1 := by
    rw [← Erdos99.toC.dist_map (c j) v]
    rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, Erdos99.toC.dist_map, hab1]
    · rw [h1, h2, Erdos99.toC.dist_map, dist_comm, hab1]
  rw [hzwm, dist_comm, hvwm] at hd1
  linarith
theorem IsLexMinimalOptimum.k3_of_disc {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {v w : R2d}
    (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) {o : R2d} {R ρ : ℝ}
    (hAo : (A : Set R2d) ⊆ Metric.closedBall o R)
    (hρ : ∀ t ∈ A, ∀ u ∈ A, dist t u = Metric.diam (A : Set R2d) → dist (midpoint ℝ t u) o ≤ ρ) :
    ∃ (S : Finset ℂ) (c : ℕ → R2d) (m j₁ j₂ k₁ k₂ : ℕ), IsPocketWalk A v w S c m ∧
      j₁ < j₂ ∧ j₂ ≤ m - 1 ∧ k₁ < k₂ ∧ k₂ ≤ m - 1 ∧
      dist v w / 4 - 1 < (j₂ : ℝ) - j₁ - 1 ∧ dist v w / 4 - 1 < (k₂ : ℝ) - k₁ - 1 ∧
      (∀ j, j₁ < j → j < j₂ → dist v w / 8 ≤ dist (c j) v ∧ dist (c j) v ≤ 3 * dist v w / 8) ∧
      (∀ j, k₁ < j → j < k₂ → dist v w / 8 ≤ dist (c j) w ∧ dist (c j) w ≤ 3 * dist v w / 8) ∧
      (∀ j, ¬ ((j₁ < j ∧ j < j₂) ∧ (k₁ < j ∧ j < k₂))) ∧
      (∀ j, (j₁ < j ∧ j < j₂) ∨ (k₁ < j ∧ j < k₂) → c j ∉ diamPoints A ∧
        ∀ t ∈ diamPoints A,
          3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) - (R - Metric.diam (A : Set R2d) / 2) - ρ ≤
            dist (c j) t) := by
  have hlong : 1 < dist v w := by linarith
  obtain ⟨S, c, m, hW, -⟩ := h.pocket_walk hs hlong
  obtain ⟨-, -, -, hm3, hc0, hcm, -, -, -, hcl, -, hunit, -⟩ := id hW
  have hstep : ∀ p : R2d, ∀ i, i < m - 1 → |dist (c (i + 1)) p - dist (c i) p| ≤ 1 := by
    intro p i hi
    have h1 := hunit i (by omega)
    have h2 := abs_dist_sub_le (c (i + 1)) (c i) p
    rw [dist_comm (c (i + 1)) (c i), h1] at h2
    exact h2
  obtain ⟨k₁, k₂, hk12, hk2m, hkq, hkrun⟩ := exists_run (fun i => dist (c i) w) (m - 1)
    (lo := dist v w / 8) (hi := 3 * dist v w / 8) (hstep w)
    (by
      show dist (c 0) w < dist v w / 8
      rw [hc0, dist_self]
      linarith)
    (by
      show 3 * dist v w / 8 < dist (c (m - 1)) w
      rw [hcm]
      linarith)
    (by linarith)
  obtain ⟨i₁, i₂, hi12, hi2m, hiq, hirun⟩ := exists_run (fun i => dist (c (m - 1 - i)) v) (m - 1)
    (lo := dist v w / 8) (hi := 3 * dist v w / 8)
    (by
      intro i hi
      show |dist (c (m - 1 - (i + 1))) v - dist (c (m - 1 - i)) v| ≤ 1
      have e : m - 1 - i = m - 1 - (i + 1) + 1 := by omega
      rw [e, abs_sub_comm]
      exact hstep v (m - 1 - (i + 1)) (by omega))
    (by
      show dist (c (m - 1 - 0)) v < dist v w / 8
      rw [Nat.sub_zero, hcm, dist_self]
      linarith)
    (by
      show 3 * dist v w / 8 < dist (c (m - 1 - (m - 1))) v
      rw [Nat.sub_self, hc0, dist_comm w v]
      linarith)
    (by linarith)
  have hjrun : ∀ j, m - 1 - i₂ < j → j < m - 1 - i₁ →
      dist v w / 8 ≤ dist (c j) v ∧ dist (c j) v ≤ 3 * dist v w / 8 := by
    intro j hj1 hj2
    have hr : dist v w / 8 ≤ dist (c (m - 1 - (m - 1 - j))) v ∧
        dist (c (m - 1 - (m - 1 - j))) v ≤ 3 * dist v w / 8 := hirun (m - 1 - j) (by omega) (by omega)
    have e : m - 1 - (m - 1 - j) = j := by omega
    rw [e] at hr
    exact hr
  have hkrun' : ∀ j, k₁ < j → j < k₂ →
      dist v w / 8 ≤ dist (c j) w ∧ dist (c j) w ≤ 3 * dist v w / 8 := fun j a b => hkrun j a b
  refine ⟨S, c, m, m - 1 - i₂, m - 1 - i₁, k₁, k₂, hW, by omega, by omega, hk12, hk2m, ?_, by linarith,
    hjrun, hkrun', ?_, ?_⟩
  · have e1 : ((m - 1 - i₁ : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) - (i₁ : ℝ) := Nat.cast_sub (by omega)
    have e2 : ((m - 1 - i₂ : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) - (i₂ : ℝ) := Nat.cast_sub (by omega)
    rw [e1, e2]
    linarith
  · rintro j ⟨⟨hj1, hj2⟩, ⟨hk1, hk2⟩⟩
    have ha := (hjrun j hj1 hj2).2
    have hb := (hkrun' j hk1 hk2).2
    have htri := dist_triangle v (c j) w
    rw [dist_comm v (c j)] at htri
    linarith
  · intro j hj
    have h0m : 0 < j ∧ j < m - 1 := by
      rcases hj with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
    refine ⟨h.pocket_corner_not_diam hs hlong hW h0m.1 h0m.2, fun t ht => ?_⟩
    rcases hj with ⟨a, b⟩ | ⟨a, b⟩
    · exact h.k3_dist_of_disc hs hlong hAo hρ (hcl j) (Or.inl (hjrun j a b)) ht
    · exact h.k3_dist_of_disc hs hlong hAo hρ (hcl j) (Or.inr (hkrun' j a b)) ht
theorem IsLexMinimalOptimum.k3 (hPal : PalCompletion) {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {v w : R2d} (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) :
    ∃ (S : Finset ℂ) (c : ℕ → R2d) (m j₁ j₂ k₁ k₂ : ℕ), IsPocketWalk A v w S c m ∧
      j₁ < j₂ ∧ j₂ ≤ m - 1 ∧ k₁ < k₂ ∧ k₂ ≤ m - 1 ∧
      dist v w / 4 - 1 < (j₂ : ℝ) - j₁ - 1 ∧ dist v w / 4 - 1 < (k₂ : ℝ) - k₁ - 1 ∧
      (∀ j, j₁ < j → j < j₂ → dist v w / 8 ≤ dist (c j) v ∧ dist (c j) v ≤ 3 * dist v w / 8) ∧
      (∀ j, k₁ < j → j < k₂ → dist v w / 8 ≤ dist (c j) w ∧ dist (c j) w ≤ 3 * dist v w / 8) ∧
      (∀ j, ¬ ((j₁ < j ∧ j < j₂) ∧ (k₁ < j ∧ j < k₂))) ∧
      (∀ j, (j₁ < j ∧ j < j₂) ∨ (k₁ < j ∧ j < k₂) → c j ∉ diamPoints A ∧
        ∀ t ∈ diamPoints A,
          3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) -
            (palRadius hPal A - Metric.diam (A : Set R2d) / 2) - palRho hPal A ≤ dist (c j) t) := by
  have hne : A.Nonempty := ⟨v, diamPoints_subset A hs.1⟩
  obtain ⟨hAK, hKB⟩ := subset_palBall hPal hne
  exact h.k3_of_disc hs hℓ (hAK.trans hKB) (fun t ht u hu htu => (Erdos99Lean.s0b hPal ht hu htu).1)
theorem IsLexMinimalOptimum.k3_hull {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {v w : R2d} (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) :
    ∃ (S : Finset ℂ) (c : ℕ → R2d) (m j₁ j₂ k₁ k₂ : ℕ), IsPocketWalk A v w S c m ∧
      j₁ < j₂ ∧ j₂ ≤ m - 1 ∧ k₁ < k₂ ∧ k₂ ≤ m - 1 ∧
      dist v w / 4 - 1 < (j₂ : ℝ) - j₁ - 1 ∧ dist v w / 4 - 1 < (k₂ : ℝ) - k₁ - 1 ∧
      (∀ j, j₁ < j → j < j₂ → dist v w / 8 ≤ dist (c j) v ∧ dist (c j) v ≤ 3 * dist v w / 8) ∧
      (∀ j, k₁ < j → j < k₂ → dist v w / 8 ≤ dist (c j) w ∧ dist (c j) w ≤ 3 * dist v w / 8) ∧
      (∀ j, ¬ ((j₁ < j ∧ j < j₂) ∧ (k₁ < j ∧ j < k₂))) ∧
      (∀ j, (j₁ < j ∧ j < j₂) ∨ (k₁ < j ∧ j < k₂) → c j ∉ diamPoints A ∧
        ∀ t ∈ diamPoints A,
          3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) -
            (hullRadius A - Metric.diam (A : Set R2d) / 2) - hullRho A ≤ dist (c j) t) := by
  have hne : A.Nonempty := ⟨v, diamPoints_subset A hs.1⟩
  obtain ⟨-, -, -, -, hsub, hball⟩ := hull_facts hne
  exact h.k3_of_disc hs hℓ (hsub.trans hball) (fun t ht u hu htu => (s0b_hull ht hu htu).1)
end Erdos99Lean
end
