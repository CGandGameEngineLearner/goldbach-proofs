import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M04PlacePart2
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.Group.Units

/-!
Mechanically bundled verbatim port of:
  - OAI.NumberTheory.RankCircuits.SPD.Basic
  - OAI.NumberTheory.RankCircuits.SPD.Chord
  - OAI.NumberTheory.RankCircuits.SPD.Block
  - OAI.NumberTheory.RankCircuits.SPD.Metric
  - OAI.NumberTheory.RankCircuits.SPD.Topology

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! ## Source: OAI.NumberTheory.RankCircuits.SPD.Basic -/

namespace Conjectures.Bsd.ShaAvBridgeV1.RC
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Matrix

structure SPD (n : Type*) where
  mat : Matrix n n ℝ
  posDef : mat.PosDef

namespace SPD

theorem ext {n : Type*} {p q : SPD n} (h : p.mat = q.mat) : p = q := by
  cases p; cases q; congr

variable {n : Type*}

section
variable (p : SPD n)

theorem transpose : p.matᵀ = p.mat := by
  simpa using p.posDef.isHermitian.eq

theorem symm (i j : n) : p.mat i j = p.mat j i := by
  exact congr($p.transpose j i)

end

section
variable [Fintype n] (p : SPD n)

def eval (x : n → ℝ) : ℝ := x ⬝ᵥ p.mat *ᵥ x

theorem eval_pos {x : n → ℝ} (h : x ≠ 0) : 0 < p.eval x := by
  simpa [eval] using p.posDef.dotProduct_mulVec_pos h

theorem eval_nonneg (x : n → ℝ) : 0 ≤ p.eval x := by
  simpa [eval] using p.posDef.posSemidef.dotProduct_mulVec_nonneg x

theorem eval_zero : p.eval 0 = 0 := by simp [eval]

theorem eval_neg (x : n → ℝ) : p.eval (-x) = p.eval x := by simp [eval, mulVec_neg]

theorem eval_smul (a : ℝ) (x : n → ℝ) : p.eval (a • x) = a ^ 2 * p.eval x := by
  simp [eval, mulVec_smul, dotProduct_smul, smul_dotProduct, sq, mul_assoc]

theorem dot_swap (x y : n → ℝ) : x ⬝ᵥ p.mat *ᵥ y = y ⬝ᵥ p.mat *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose, dotProduct_comm]

theorem eval_add (x y : n → ℝ) :
    p.eval (x + y) = p.eval x + p.eval y + 2 * (x ⬝ᵥ p.mat *ᵥ y) := by
  simp only [eval, add_dotProduct, dotProduct_add, mulVec_add, dot_swap p y x]
  ring

theorem eval_single [DecidableEq n] (i : n) :
    p.eval (Pi.single i 1) = p.mat i i := by simp [eval]

theorem ext_eval {p q : SPD n} (h : ∀ x, p.eval x = q.eval x) : p = q := by
  classical
  apply SPD.ext; ext i j
  have e := h (Pi.single i 1 + Pi.single j 1)
  rw [eval_add, eval_add, h, h] at e
  simpa using e
end

section
variable [DecidableEq n]

instance : One (SPD n) := ⟨1, PosDef.one⟩

instance : Inhabited (SPD n) := ⟨1⟩

theorem mat_one : (1 : SPD n).mat = 1 := rfl

theorem eval_one [Fintype n] (x : n → ℝ) : (1 : SPD n).eval x = x ⬝ᵥ x := by
  simp [eval, mat_one]

def diagE (a : n → ℝ) : SPD n :=
  ⟨diagonal (fun i => Real.exp (a i)), PosDef.diagonal fun _ => Real.exp_pos _⟩

theorem mat_diagE (a : n → ℝ) :
    (diagE a).mat = diagonal (fun i => Real.exp (a i)) := rfl

theorem diagE_zero : diagE (0 : n → ℝ) = 1 := by
  apply SPD.ext; ext i j
  simp [mat_diagE, mat_one, diagonal_apply, Matrix.one_apply]

theorem eval_diagE [Fintype n] (a x : n → ℝ) :
    (diagE a).eval x = ∑ i, Real.exp (a i) * x i ^ 2 := by
  simp only [eval, mat_diagE, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring
end

variable [Fintype n] [DecidableEq n] (p : SPD n)

def gl : GL n ℝ := p.posDef.isUnit.unit

theorem val_gl : p.gl.val = p.mat := rfl

theorem gl_injective : Function.Injective (gl (n := n)) := by
  intro p q h
  change p.gl = q.gl at h
  exact SPD.ext (congr(($h).val))

theorem star_gl : star p.gl = p.gl :=
  Units.ext p.posDef.isHermitian.eq

theorem gl_one : (1 : SPD n).gl = 1 := Units.ext rfl

theorem val_star (g : GL n ℝ) : (star g).val = g.valᵀ :=
  conjTranspose_eq_transpose_of_trivial _

def pull (g : GL n ℝ) : SPD n :=
  ⟨g.valᵀ * p.mat * g.val, by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff g.isUnit).mpr p.posDef⟩

theorem mat_pull (g : GL n ℝ) : (p.pull g).mat = g.valᵀ * p.mat * g.val := rfl

theorem gl_pull (g : GL n ℝ) : (p.pull g).gl = star g * p.gl * g := by
  apply Units.ext
  rw [val_gl, mat_pull, Units.val_mul, Units.val_mul, val_star, val_gl]

theorem eval_pull (g : GL n ℝ) (x : n → ℝ) :
    (p.pull g).eval x = p.eval (g.val *ᵥ x) := by
  rw [eval, eval, mat_pull, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

theorem pull_one : p.pull 1 = p := by
  apply gl_injective
  simp [gl_pull]

theorem pull_pull (g h : GL n ℝ) : (p.pull g).pull h = p.pull (g * h) := by
  apply gl_injective
  simp [gl_pull, mul_assoc]

theorem pull_inv_cancel (g : GL n ℝ) : (p.pull g).pull g⁻¹ = p := by simp [pull_pull, pull_one]
theorem inv_pull_cancel (g : GL n ℝ) : (p.pull g⁻¹).pull g = p := by simp [pull_pull, pull_one]

instance : Inv (SPD n) := ⟨fun p => ⟨_, p.posDef.inv⟩⟩

theorem mat_inv : p⁻¹.mat = p.mat⁻¹ := rfl

theorem gl_inv : p⁻¹.gl = p.gl⁻¹ :=
  Units.ext (GeneralLinearGroup.coe_inv p.gl).symm

instance : InvolutiveInv (SPD n) where
  inv_inv _ := gl_injective (by simp [gl_inv])

theorem inv_pull (g : GL n ℝ) : (p.pull g)⁻¹ = p⁻¹.pull (star g⁻¹) :=
  gl_injective (by simp [gl_inv, gl_pull, star_inv, mul_assoc])

theorem gl_diagE_add (a b : n → ℝ) :
    (diagE (a + b)).gl = (diagE a).gl * (diagE b).gl := by
  apply Units.ext
  change (diagE (a + b)).mat = (diagE a).mat * (diagE b).mat
  simp [mat_diagE, Real.exp_add, diagonal_mul_diagonal]

theorem inv_diagE (a : n → ℝ) : (diagE a)⁻¹ = diagE (-a) :=
  gl_injective (by rw [gl_inv, inv_eq_iff_mul_eq_one, ← gl_diagE_add]; simp [diagE_zero, gl_one])

def flat (g : GL n ℝ) (a : n → ℝ) : SPD n := (diagE a).pull g

theorem flat_one (a : n → ℝ) : flat 1 a = diagE a := pull_one _

theorem flat_zero (g : GL n ℝ) : flat g 0 = (1 : SPD n).pull g := by simp [flat, diagE_zero]

theorem pull_flat (g h : GL n ℝ) (a : n → ℝ) :
    (flat g a).pull h = flat (g * h) a := pull_pull ..

theorem eval_flat (g : GL n ℝ) (a x : n → ℝ) :
    (flat g a).eval x = ∑ i, Real.exp (a i) * (g.val *ᵥ x) i ^ 2 := by
  rw [flat, eval_pull, eval_diagE]

theorem inv_flat (g : GL n ℝ) (a : n → ℝ) :
    (flat g a)⁻¹ = flat (star g⁻¹) (-a) := by rw [flat, flat, inv_pull, inv_diagE]

/-- Change of frame within a flat, translating log coordinates. -/
theorem flat_shift (g : GL n ℝ) (a b : n → ℝ) :
    flat ((diagE ((1/2 : ℝ) • a)).gl * g) b = flat g (a + b) := by
  rw [← pull_flat, flat, flat]
  congr 1
  apply gl_injective
  rw [gl_pull, star_gl, ← gl_diagE_add, ← gl_diagE_add, add_right_comm _ b, ← add_smul]
  norm_num

section Scale
-- no finite assumptions needed on definition

omit [Fintype n] [DecidableEq n]

/-- Scale by an exponential, i.e. translate log coordinates by a constant. -/
def scale (r : ℝ) : SPD n :=
  ⟨Real.exp r • p.mat, p.posDef.smul (Real.exp_pos r)⟩

theorem mat_scale (r : ℝ) : (p.scale r).mat = Real.exp r • p.mat := rfl

theorem scale_zero : p.scale 0 = p := SPD.ext (by simp [mat_scale])

theorem scale_add (r s : ℝ) : p.scale (r+s) = (p.scale s).scale r :=
  SPD.ext (by simp [mat_scale, Real.exp_add, mul_smul])

end Scale

omit [DecidableEq n] in
theorem eval_scale (r : ℝ) (x : n → ℝ) :
    (p.scale r).eval x = Real.exp r * p.eval x := by
  simp [eval, mat_scale, smul_mulVec, dotProduct_smul]

theorem pull_scale (r : ℝ) (g : GL n ℝ) :
    (p.scale r).pull g = (p.pull g).scale r :=
  SPD.ext (by simp [mat_scale, mat_pull])

omit [Fintype n] in
theorem scale_diagE (a : n → ℝ) (r : ℝ) :
    (diagE a).scale r = diagE (fun i => r + a i) := by
  apply SPD.ext
  rw [mat_scale, mat_diagE, mat_diagE, ← diagonal_smul]
  simp only [Real.exp_add]; rfl

theorem scale_flat (a : n → ℝ) (g : GL n ℝ) (r : ℝ) :
    (flat g a).scale r = flat g (fun i => r + a i) := by
  rw [flat, flat, ← pull_scale, scale_diagE]

end Conjectures.Bsd.ShaAvBridgeV1.RC.SPD


/-! ## Source: OAI.NumberTheory.RankCircuits.SPD.Chord -/

/-!
# Lines and squared distance formula on SPD

We construct simultaneous log coordinates `flat g a`, `flat g b` for a pair by two
applications of the spectral theorem. Linear interpolation in these coordinates and the
squared Euclidean distance formula are independent of the choice, via intertwining. We
call the latter `dsq` and don't at this point require metric properties (triangle).
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.RC.SPD
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem det_pos (p : SPD n) : 0 < p.mat.det := p.posDef.det_pos

theorem spectral (p : SPD n) :
    ∃ (g : GL n ℝ) (a : n → ℝ), (1 : SPD n) = flat g 0 ∧ p = flat g a := by
  let h := p.posDef.isHermitian
  let U : GL n ℝ := Unitary.toUnits h.eigenvectorUnitary
  let a := fun i => Real.log (h.eigenvalues i)
  refine ⟨star U, a, gl_injective ?_, gl_injective ?_⟩
  · rw [flat_zero, gl_pull, star_star, gl_one, mul_one]
    change 1 = U * U⁻¹
    rw [mul_inv_cancel]
  · have e : (fun i => Real.exp (a i)) = h.eigenvalues :=
      funext fun i => Real.exp_log (p.posDef.eigenvalues_pos i)
    rw [flat, gl_pull, star_star]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, val_gl, val_gl, mat_diagE, e]
    have hh := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hh
    exact hh

theorem exists_pull_one (p : SPD n) : ∃ g, p = (1 : SPD n).pull g := by
  obtain ⟨g,a,-,e⟩ := spectral p
  refine ⟨(diagE ((1/2 : ℝ) • a)).gl * g, ?_⟩
  rw [← flat_zero, flat_shift, add_zero, e]

theorem exists_flat_zero (p q : SPD n) :
    ∃ (g : GL n ℝ) (b : n → ℝ), p = flat g 0 ∧ q = flat g b := by
  obtain ⟨k, rfl⟩ := exists_pull_one p
  obtain ⟨g,b,e,h⟩ := spectral (q.pull k⁻¹)
  exact ⟨g*k, b, by rw [e, pull_flat], by rw [← pull_flat, ← h, inv_pull_cancel]⟩

theorem exists_flat (p q : SPD n) :
    ∃ (g : GL n ℝ) (a b : n → ℝ), p = flat g a ∧ q = flat g b := by
  obtain ⟨g,b,h⟩ := exists_flat_zero p q
  exact ⟨g,0,b,h⟩

/-! ## Relative endomorphisms in simultaneous coordinates -/

def flatOp (g : GL n ℝ) (v : n → ℝ) : Matrix n n ℝ :=
  g⁻¹.val * diagonal v * g.val

theorem trace_flatOp (g : GL n ℝ) (v : n → ℝ) :
    (flatOp g v).trace = ∑ i, v i := by
  rw [flatOp, trace_mul_cycle, Units.mul_inv, one_mul, trace_diagonal]

theorem mul_flatOp (g : GL n ℝ) (v w : n → ℝ) :
    flatOp g v * flatOp g w = flatOp g (fun i => v i * w i) := by
  simp only [flatOp, Matrix.mul_assoc]
  rw [Units.mul_inv_cancel_left, ← Matrix.mul_assoc (diagonal v), diagonal_mul_diagonal]

def ratio (p q : SPD n) := p.mat⁻¹ * q.mat

theorem ratio_eq (p q : SPD n) : ratio p q = (p.gl⁻¹ * q.gl).val := by
  rw [ratio, Units.val_mul, GeneralLinearGroup.coe_inv, val_gl, val_gl]

theorem ratio_inj (p : SPD n) : Function.Injective (ratio p) := by
  intro x y h
  rw [ratio_eq, ratio_eq] at h
  exact gl_injective (mul_left_cancel (Units.ext h))

theorem ratio_flat (g : GL n ℝ) (a b : n → ℝ) :
    ratio (flat g a) (flat g b) = flatOp g (fun i => Real.exp (b i - a i)) := by
  rw [ratio_eq]
  have e :
      (flat g a).gl⁻¹ * (flat g b).gl = g⁻¹ * (diagE (b - a)).gl * g := by
    rw [show b-a = -a+b from by rw [sub_eq_add_neg, add_comm],
      gl_diagE_add, ← inv_diagE, gl_inv]
    simp [flat, gl_pull, mul_assoc]
  rw [e, Units.val_mul, Units.val_mul, val_gl, mat_diagE]; rfl

private theorem changeBasis_iff (g h : GL n ℝ) (v w : n → ℝ) :
    flatOp g v = flatOp h w ↔ ∀ i j, (g.val * h⁻¹.val) i j ≠ 0 → v i = w j := by
  let M := g.val * h⁻¹.val
  have e : flatOp g v = flatOp h w ↔ diagonal v * M = M * diagonal w := by
    unfold M flatOp
    constructor
    · intro e
      have e' := congr(g.val * $e * h⁻¹.val)
      simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using e'
    · intro e
      have e' := congr(g⁻¹.val * $e * h.val)
      simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using e'
  rw [e, ← Matrix.ext_iff]
  simp only [diagonal_mul, mul_diagonal]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  change v i * M i j = M i j * w j ↔ (M i j ≠ 0 → _)
  by_cases z : M i j = 0
  · simp [z]
  · rw [mul_comm, mul_right_inj' z]
    simp [z]

private theorem flatOp_consistent {g h : GL n ℝ} {a b c d : n → ℝ}
    (hp : flat g a = flat h c) (hq : flat g b = flat h d) (f : ℝ → ℝ) :
    flatOp g (fun i => f (b i - a i)) = flatOp h (fun i => f (d i - c i)) := by
  have e := congr(ratio $hp $hq)
  rw [ratio_flat, ratio_flat, changeBasis_iff] at e
  rw [changeBasis_iff]
  exact fun i j z => congrArg f (Real.exp_injective (e i j z))

private theorem exists_relative (p q : SPD n) (f : ℝ → ℝ) :
    ∃ A : Matrix n n ℝ, ∀ g a b, p = flat g a → q = flat g b →
      A = flatOp g (fun i => f (b i - a i)) := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  exact ⟨_, fun _ _ _ hp hq => flatOp_consistent hp hq f⟩

/-- Spectral multiplier by a function of log of the relative eigenvalue. -/
def relative (p q : SPD n) (f : ℝ → ℝ) : Matrix n n ℝ :=
  (exists_relative p q f).choose

theorem relative_flat (g : GL n ℝ) (a b : n → ℝ) (f : ℝ → ℝ) :
    (flat g a).relative (flat g b) f = flatOp g (fun i => f (b i - a i)) :=
  (exists_relative _ _ f).choose_spec g a b rfl rfl

/-- Sum of squares of relative log coordinates. -/
def dsq (p q : SPD n) : ℝ := (p.relative q (· ^ 2)).trace

theorem dsq_flat (g : GL n ℝ) (a b : n → ℝ) :
    (flat g a).dsq (flat g b) = ∑ i, (b i - a i) ^ 2 := by
  rw [dsq, relative_flat, trace_flatOp]

private theorem chord_aux (g : GL n ℝ) (a b : n → ℝ) (t : ℝ) :
    (flat g a).ratio (flat g ((1-t) • a + t • b)) =
      (flat g a).relative (flat g b) (fun z => Real.exp (t*z)) := by
  rw [ratio_flat, relative_flat]
  congr 1
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring_nf

private theorem exists_chord (p q : SPD n) (t : ℝ) :
    ∃ r : SPD n, p.ratio r = p.relative q (fun z => Real.exp (t * z)) := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  exact ⟨_, chord_aux ..⟩

/-- Full line at parameter `t`; `p` at 0, `q` at 1. -/
def chord (p q : SPD n) (t : ℝ) : SPD n := (exists_chord p q t).choose

theorem ratio_chord (p q : SPD n) (t : ℝ) :
    p.ratio (p.chord q t) = p.relative q (fun z => Real.exp (t * z)) :=
  (exists_chord p q t).choose_spec

theorem chord_flat (g : GL n ℝ) (a b : n → ℝ) (t : ℝ) :
    (flat g a).chord (flat g b) t = flat g ((1-t) • a + t • b) :=
  ratio_inj _ ((ratio_chord ..).trans (chord_aux ..).symm)

/-! ## Formulas -/

theorem chord_diagE (a b : n → ℝ) (t : ℝ) :
    (diagE a).chord (diagE b) t = diagE ((1-t) • a + t • b) := by
  simpa [flat_one] using chord_flat 1 a b t

theorem dsq_diagE (a b : n → ℝ) :
    (diagE a).dsq (diagE b) = ∑ i, (b i - a i) ^ 2 := by
  simpa [flat_one] using dsq_flat 1 a b

variable (p q : SPD n)

theorem chord_zero : p.chord q 0 = p := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp [chord_flat]

theorem chord_one : p.chord q 1 = q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp [chord_flat]

theorem chord_self (t : ℝ) : p.chord p t = p := by
  obtain ⟨g,rfl⟩ := exists_pull_one p
  rw [← flat_zero]
  simp [chord_flat]

theorem chord_comm (t : ℝ) : p.chord q t = q.chord p (1-t) := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp [chord_flat, add_comm]

theorem chord_chord (s t u : ℝ) :
    (p.chord q s).chord (p.chord q t) u = p.chord q ((1-u)*s+u*t) := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [chord_flat]
  congr 1; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem pull_chord (t : ℝ) (h : GL n ℝ) :
    (p.chord q t).pull h = (p.pull h).chord (q.pull h) t := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [pull_flat, chord_flat]

theorem inv_chord (t : ℝ) : (p.chord q t)⁻¹ = p⁻¹.chord q⁻¹ t := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [inv_flat, chord_flat]
  congr 1; ext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem chord_scale (r s t : ℝ) :
    (p.scale r).chord (q.scale s) t = (p.chord q t).scale ((1-t)*r+t*s) := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [chord_flat, scale_flat]
  congr 1
  ext
  simp
  ring

theorem dsq_self : p.dsq p = 0 := by
  obtain ⟨g,rfl⟩ := exists_pull_one p
  rw [← flat_zero]
  simp [dsq_flat]

theorem dsq_nonneg : 0 ≤ p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [dsq_flat]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dsq_comm : p.dsq q = q.dsq p := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [dsq_flat, dsq_flat]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dsq_eq_zero : p.dsq q = 0 ↔ p = q := by
  constructor
  · obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
    rw [dsq_flat, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp
    intro h
    have : b = a := funext fun i => sub_eq_zero.mp (h i)
    rw [this]
  · rintro rfl; simp [dsq_self]

theorem dsq_chord (s t : ℝ) :
    (p.chord q s).dsq (p.chord q t) = (t-s)^2 * p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [chord_flat, chord_flat, dsq_flat, dsq_flat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_pow]
  congr 1
  ring

theorem dsq_chord_right (t : ℝ) : p.dsq (p.chord q t) = t^2 * p.dsq q := by
  simpa [chord_zero] using p.dsq_chord q 0 t

theorem dsq_pull (h : GL n ℝ) : (p.pull h).dsq (q.pull h) = p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [pull_flat, dsq_flat]

theorem dsq_inv : p⁻¹.dsq q⁻¹ = p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp [inv_flat, dsq_flat]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-! ## Log determinant -/

def logdet : ℝ := Real.log p.mat.det

theorem exp_logdet : Real.exp p.logdet = p.mat.det := Real.exp_log p.det_pos

theorem logdet_one : (1 : SPD n).logdet = 0 := by simp [logdet, mat_one]

theorem logdet_inv : p⁻¹.logdet = -p.logdet := by
  simp [logdet, mat_inv, Real.log_inv]

theorem logdet_pull (g : GL n ℝ) :
    (p.pull g).logdet = 2 * Real.log g.val.det + p.logdet := by
  rw [logdet, logdet, mat_pull, det_mul, det_mul, det_transpose]
  have d := GeneralLinearGroup.det_ne_zero g
  rw [Real.log_mul (mul_ne_zero d p.det_pos.ne') d, Real.log_mul d p.det_pos.ne']
  ring

theorem logdet_diagE (a : n → ℝ) : (diagE a).logdet = ∑ i, a i := by
  rw [logdet, mat_diagE, det_diagonal, ← Real.exp_sum, Real.log_exp]

theorem logdet_flat (g : GL n ℝ) (a : n → ℝ) :
    (flat g a).logdet = 2 * Real.log g.val.det + ∑ i, a i := by
  rw [flat, logdet_pull, logdet_diagE]

theorem logdet_scale (r : ℝ) :
    (p.scale r).logdet = Fintype.card n * r + p.logdet := by
  obtain ⟨g,rfl⟩ := exists_pull_one p
  rw [← flat_zero]
  simp [scale_flat, logdet_flat, add_comm]

theorem logdet_chord (t : ℝ) :
    (p.chord q t).logdet = (1-t)*p.logdet+t*q.logdet := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [chord_flat, logdet_flat, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem dsq_scale (r s : ℝ) :
    (p.scale r).dsq (q.scale s) = p.dsq q + 2 * (s-r) * (q.logdet - p.logdet)
      + Fintype.card n * (s-r)^2 := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [scale_flat, scale_flat, dsq_flat, dsq_flat, logdet_flat, logdet_flat, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [show Fintype.card n * (s-r)^2 = ∑ _i : n, (s-r)^2 by simp,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Conjectures.Bsd.ShaAvBridgeV1.RC.SPD


/-! ## Source: OAI.NumberTheory.RankCircuits.SPD.Block -/

/-!
# Reindexing and blocks

Matrix and GL operations and SPD block formulas.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.RC.SPD
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {m : Type*} [Fintype m] [DecidableEq m]

section
variable {R : Type*} [Ring R]

def glBlock (g : GL n R) (h : GL m R) : GL (n ⊕ m) R where
  val := fromBlocks g.val 0 0 h.val
  inv := fromBlocks g⁻¹.val 0 0 h⁻¹.val
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

theorem val_glBlock (g : GL n R) (h : GL m R) :
    (glBlock g h).val = fromBlocks g.val 0 0 h.val := rfl

theorem inv_glBlock (g : GL n R) (h : GL m R) :
    (glBlock g h)⁻¹ = glBlock g⁻¹ h⁻¹ := Units.ext rfl

def upperGL (X : Matrix n m R) : GL (n ⊕ m) R where
  val := fromBlocks 1 X 0 1
  inv := fromBlocks 1 (-X) 0 1
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

theorem val_upperGL (X : Matrix n m R) :
    (upperGL X).val = fromBlocks 1 X 0 1 := rfl

theorem upperGL_add (X Y : Matrix n m R) :
    upperGL (X + Y) = upperGL X * upperGL Y :=
  Units.ext (by simp [val_upperGL, fromBlocks_multiply, add_comm])

theorem upperGL_zero : upperGL (0 : Matrix n m R) = 1 :=
  Units.ext (by simp [val_upperGL])

theorem inv_upperGL (X : Matrix n m R) : (upperGL X)⁻¹ = upperGL (-X) := Units.ext rfl

theorem upperGL_glBlock (X : Matrix n m R) (g : GL n R) (h : GL m R) :
    upperGL X * glBlock g h = glBlock g h * upperGL (g⁻¹.val * X * h.val) := by
  apply Units.ext
  simp [val_upperGL, val_glBlock, fromBlocks_multiply, ← Matrix.mul_assoc]

def lowerGL (X : Matrix m n R) : GL (n ⊕ m) R where
  val := fromBlocks 1 0 X 1
  inv := fromBlocks 1 0 (-X) 1
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

theorem val_lowerGL (X : Matrix m n R) :
    (lowerGL X).val = fromBlocks 1 0 X 1 := rfl

def glReindex (e : n ≃ m) : GL n R ≃* GL m R :=
  Units.mapEquiv (reindexRingEquiv R e).toMulEquiv

theorem val_glReindex (e : n ≃ m) (g : GL n R) :
    (glReindex e g).val = g.val.submatrix e.symm e.symm := rfl
end

/-! ## Principal submatrices; equivalences -/
section

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

def restrict (p : SPD n) (e : m ↪ n) : SPD m :=
  ⟨p.mat.submatrix e e, p.posDef.submatrix e.injective⟩

theorem mat_restrict (p : SPD n) (e : m ↪ n) :
    (p.restrict e).mat = p.mat.submatrix e e := rfl

def relabel (p : SPD n) (e : n ≃ m) : SPD m := p.restrict e.symm.toEmbedding

theorem mat_relabel (p : SPD n) (e : n ≃ m) :
    (p.relabel e).mat = p.mat.submatrix e.symm e.symm := rfl

theorem relabel_symm (p : SPD n) (e : n ≃ m) : (p.relabel e).relabel e.symm = p := by
  apply SPD.ext; ext i j; simp [mat_relabel]
end

section
variable (p q : SPD n) (e : n ≃ m)

omit [DecidableEq n] [DecidableEq m] in
theorem eval_relabel (x : m → ℝ) : (p.relabel e).eval x = p.eval (x ∘ e) := by
  rw [eval, eval, mat_relabel, submatrix_mulVec_equiv, e.symm_symm]
  unfold dotProduct
  rw [← e.sum_comp]
  simp

theorem relabel_pull (g : GL n ℝ) :
    (p.pull g).relabel e = (p.relabel e).pull (glReindex e g) := by
  apply ext_eval
  intro x
  rw [eval_relabel, eval_pull, eval_pull, eval_relabel, val_glReindex, submatrix_mulVec_equiv]
  simp [Function.comp_def]

theorem gl_relabel : (p.relabel e).gl = glReindex e p.gl := Units.ext rfl

theorem inv_relabel : (p.relabel e)⁻¹ = p⁻¹.relabel e :=
  gl_injective (by simp [gl_inv, gl_relabel])

omit [Fintype n] [Fintype m] in
theorem relabel_diagE (a : n → ℝ) : (diagE a).relabel e = diagE (a ∘ e.symm) := by
  apply SPD.ext; ext i j; simp [mat_relabel, mat_diagE, diagonal_apply]

theorem relabel_flat (g : GL n ℝ) (a : n → ℝ) :
    (flat g a).relabel e = flat (glReindex e g) (a ∘ e.symm) := by
  rw [flat, flat, relabel_pull, relabel_diagE]

theorem logdet_relabel : (p.relabel e).logdet = p.logdet := by
  simp [logdet, mat_relabel]

theorem chord_relabel (t : ℝ) :
    (p.relabel e).chord (q.relabel e) t = (p.chord q t).relabel e := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [relabel_flat, chord_flat]
  rfl

theorem dsq_relabel :
    (p.relabel e).dsq (q.relabel e) = p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [relabel_flat, relabel_flat, dsq_flat, dsq_flat, ← e.sum_comp]
  simp
end

/-! ## Orthogonal blocks -/
variable (p : SPD n) (q : SPD m)

def block : SPD (n ⊕ m) := by
  refine ⟨fromBlocks p.mat 0 0 q.mat, ?_⟩
  obtain ⟨g,rfl⟩ := exists_pull_one p
  obtain ⟨h,rfl⟩ := exists_pull_one q
  simpa [mat_pull, mat_one, val_glBlock, fromBlocks_transpose, fromBlocks_multiply] using
    ((1 : SPD (n ⊕ m)).pull (glBlock g h)).posDef

theorem mat_block : (p.block q).mat = fromBlocks p.mat 0 0 q.mat := rfl

theorem gl_block : (p.block q).gl = glBlock p.gl q.gl := Units.ext rfl

theorem inv_block : (p.block q)⁻¹ = p⁻¹.block q⁻¹ :=
  gl_injective (by simp [gl_inv, gl_block, inv_glBlock])

theorem block_one : (1 : SPD n).block (1 : SPD m) = 1 :=
  SPD.ext (by simp [mat_block, mat_one])

theorem eval_block (x : n → ℝ) (y : m → ℝ) :
    (p.block q).eval (Sum.elim x y) = p.eval x + q.eval y := by
  simp [eval, mat_block, fromBlocks_mulVec, dotProduct, Function.comp_def]

theorem pull_block (g : GL n ℝ) (h : GL m ℝ) :
    (p.block q).pull (glBlock g h) = (p.pull g).block (q.pull h) :=
  SPD.ext (by simp [mat_block, mat_pull, val_glBlock, fromBlocks_transpose, fromBlocks_multiply])

theorem block_diagE (a : n → ℝ) (b : m → ℝ) :
    (diagE a).block (diagE b) = diagE (Sum.elim a b) := by
  apply SPD.ext
  simp only [mat_block, mat_diagE, fromBlocks_diagonal]
  congr 1; ext (_|_) <;> rfl

theorem block_flat (g : GL n ℝ) (h : GL m ℝ) (a : n → ℝ) (b : m → ℝ) :
    (flat g a).block (flat h b) = flat (glBlock g h) (Sum.elim a b) := by
  unfold flat; rw [← pull_block, block_diagE]

theorem chord_block (p' : SPD n) (q' : SPD m) (t : ℝ) :
    (p.block q).chord (p'.block q') t = (p.chord p' t).block (q.chord q' t) := by
  obtain ⟨g,a,a',rfl,rfl⟩ := exists_flat p p'
  obtain ⟨h,b,b',rfl,rfl⟩ := exists_flat q q'
  simp only [block_flat, chord_flat]
  congr 1
  ext (_|_) <;> rfl

theorem dsq_block (p' : SPD n) (q' : SPD m) :
    (p.block q).dsq (p'.block q') = p.dsq p' + q.dsq q' := by
  obtain ⟨g,a,a',rfl,rfl⟩ := exists_flat p p'
  obtain ⟨h,b,b',rfl,rfl⟩ := exists_flat q q'
  simp [block_flat, dsq_flat]

theorem logdet_block : (p.block q).logdet = p.logdet + q.logdet := by
  unfold logdet
  rw [mat_block, det_fromBlocks_zero₂₁, Real.log_mul p.det_pos.ne' q.det_pos.ne']

/-! ## Upper block coordinates -/
variable (E : SPD (n ⊕ m))

section
omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

def first : SPD n := E.restrict .inl
def second : SPD m := E.restrict .inr

theorem mat_first : E.first.mat = E.mat.toBlocks₁₁ := rfl
theorem mat_second : E.second.mat = E.mat.toBlocks₂₂ := rfl

theorem mat_blocks :
    fromBlocks E.first.mat E.mat.toBlocks₁₂ E.mat.toBlocks₁₂ᵀ E.second.mat = E.mat := by
  have e : E.mat.toBlocks₁₂ᵀ = E.mat.toBlocks₂₁ :=
    Matrix.ext fun _ _ => E.symm ..
  rw [e]
  exact E.mat.fromBlocks_toBlocks
end

omit [DecidableEq n] [DecidableEq m] in
theorem eval_first (x : n → ℝ) : E.first.eval x = E.eval (Sum.elim x 0) := by
  simp [eval, dotProduct, mulVec, first, mat_restrict]

omit [DecidableEq n] [DecidableEq m] in
theorem eval_second (y : m → ℝ) : E.second.eval y = E.eval (Sum.elim 0 y) := by
  simp [eval, dotProduct, mulVec, second, mat_restrict]

variable (C : Matrix n m ℝ)

def upper : SPD (n ⊕ m) := (p.block q).pull (upperGL C)

theorem eval_upper (x : n → ℝ) (y : m → ℝ) :
    (p.upper q C).eval (Sum.elim x y) = p.eval (x + C *ᵥ y) + q.eval y := by
  simp [upper, eval_pull, val_upperGL, fromBlocks_mulVec, eval_block, Function.comp_def]

theorem eval_upper_inv (x : n → ℝ) (y : m → ℝ) :
    (p.upper q C)⁻¹.eval (Sum.elim x y) = p⁻¹.eval x + q⁻¹.eval (y - Cᵀ *ᵥ x) := by
  rw [upper, inv_pull, inv_block, eval_pull, val_star, inv_upperGL, val_upperGL]
  simp [fromBlocks_transpose, fromBlocks_mulVec, Function.comp_def, eval_block,
    neg_mulVec, sub_eq_add_neg, add_comm]

theorem first_upper : (p.upper q C).first = p :=
  ext_eval fun x => by simp [eval_first, eval_upper, eval_zero]

theorem second_upper_inv : (p.upper q C)⁻¹.second = q⁻¹ :=
  ext_eval fun y => by simp [eval_second, eval_upper_inv, eval_zero]

theorem pull_upper_upper (D : Matrix n m ℝ) :
    (p.upper q C).pull (upperGL D) = p.upper q (C+D) := by
  rw [upper, upper, pull_pull, upperGL_add]

theorem pull_upper_block (g : GL n ℝ) (h : GL m ℝ) :
    (p.upper q C).pull (glBlock g h) =
      (p.pull g).upper (q.pull h) (g⁻¹.val * C * h.val) := by
  rw [upper, upper, pull_pull, upperGL_glBlock, ← pull_pull, pull_block]

theorem mat_upper :
    (p.upper q C).mat = fromBlocks p.mat (p.mat * C) (Cᵀ * p.mat) (Cᵀ * p.mat * C + q.mat) := by
  simp [upper, mat_pull, mat_block, val_upperGL, fromBlocks_transpose, fromBlocks_multiply]

theorem exists_upper : ∃ p q C, E = upper p q C := by
  let C := E.first.gl⁻¹.val * E.mat.toBlocks₁₂
  have e : E.first.mat * C = E.mat.toBlocks₁₂ := by
    unfold C
    rw [← val_gl, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  let F := E.pull (upperGL C)⁻¹
  have off : F.mat.toBlocks₁₂ = 0 := by
    unfold F
    rw [mat_pull, inv_upperGL, val_upperGL]
    conv_lhs => arg 1; lhs; rhs; rw [← E.mat_blocks]
    simp [fromBlocks_transpose, fromBlocks_multiply, e]
  have block_eq : F.first.block F.second = F := by
    apply SPD.ext
    simpa [off, mat_block] using F.mat_blocks
  exact ⟨F.first, F.second, C, by rw [upper, block_eq, inv_pull_cancel]⟩

end Conjectures.Bsd.ShaAvBridgeV1.RC.SPD


/-! ## Source: OAI.NumberTheory.RankCircuits.SPD.Metric -/

/-!
# The SPD distance is a metric

Proof via contraction of the matrix log. First bound the squared Frobenius norm of a
difference of logs by `defect`, the trace of the product of the difference of matrices
and the reversed difference of inverses. Use mixed eigen-coordinates to write both as
sums on pairs of indices, reducing to a scalar inequality. This estimate is sharp
infinitesimally; conclude by chord bisection.

Includes the strong convexity (CAT) inequality.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.RC.SPD
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Matrix Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius
open Real (exp)
variable (p q : SPD n)

instance : Dist (SPD n) := ⟨fun p q => √(p.dsq q)⟩

theorem dist_eq : dist p q = √(p.dsq q) := rfl

theorem dist_sq : dist p q ^ 2 = p.dsq q := Real.sq_sqrt (p.dsq_nonneg _)

theorem dist_pull (g : GL n ℝ) : dist (p.pull g) (q.pull g) = dist p q := by
  simp [dist_eq, dsq_pull]

theorem dist_inv : dist p⁻¹ q⁻¹ = dist p q := by simp [dist_eq, dsq_inv]

theorem dist_chord (s t : ℝ) :
    dist (p.chord q s) (p.chord q t) = |t-s| * dist p q := by
  rw [dist_eq, dist_eq, dsq_chord, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem dist_chord_right (t : ℝ) : dist p (p.chord q t) = |t| * dist p q := by
  simpa [chord_zero] using p.dist_chord q 0 t

theorem coord_le_dist (g : GL n ℝ) (a b : n → ℝ) (i : n) :
    |b i - a i| ≤ dist (flat g a) (flat g b) := by
  rw [dist_eq, dsq_flat, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun j => (b j - a j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-! ## Defect -/

def defect : ℝ := ((q.mat⁻¹ - p.mat⁻¹) * (p.mat - q.mat)).trace

theorem inv_mul_mat : p.mat⁻¹ * p.mat = 1 := by
  rw [← val_gl, ← GeneralLinearGroup.coe_inv, Units.inv_mul]

theorem mat_mul_inv : p.mat * p.mat⁻¹ = 1 := by
  rw [← val_gl, ← GeneralLinearGroup.coe_inv, Units.mul_inv]

theorem defect_trace :
    p.defect q = (p.ratio q).trace + (q.ratio p).trace - 2 * Fintype.card n := by
  simp [defect, sub_mul, mul_sub, inv_mul_mat, ratio]; ring

theorem defect_quadratic :
    p.defect q = (p.mat⁻¹ * (p.mat - q.mat) * q.mat⁻¹ * (p.mat - q.mat)).trace := by
  have e : p.mat⁻¹ * (p.mat - q.mat) * q.mat⁻¹ = q.mat⁻¹ - p.mat⁻¹ := by
    rw [mul_sub, inv_mul_mat, sub_mul, mul_assoc, mat_mul_inv, mul_one, one_mul]
  rw [e]; rfl

theorem defect_flat (g : GL n ℝ) (a b : n → ℝ) :
    (flat g a).defect (flat g b) =
      ∑ i, (exp (b i - a i) + exp (-(b i - a i)) - 2) := by
  simp [defect_trace, ratio_flat, trace_flatOp, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_comm]

private theorem exp_bounds (x : ℝ) :
    x^2 ≤ exp x + exp (-x) - 2 ∧ exp x + exp (-x) - 2 ≤ exp |x| * x^2 := by
  wlog hx : 0 ≤ x
  · simpa [add_comm] using this (-x) (by linarith)
  constructor
  · have h := Real.self_le_sinh_iff.mpr (show 0 ≤ x/2 by positivity)
    rw [Real.sinh_eq] at h
    calc x^2
      _ ≤ (exp (x/2) - exp (-(x/2)))^2 := pow_le_pow_left₀ hx (by linarith) 2
      _ = _ := by rw [sub_sq, mul_assoc]; simp only [sq, ← Real.exp_add]; ring_nf; simp; ring
  · rw [abs_of_nonneg hx]
    calc
      _ = exp x * (1 - exp (-x))^2 := by
        rw [sub_sq, sq, sq]
        simp only [mul_add, mul_sub, mul_one]
        have e : exp x * exp (-x) = 1 := by rw [← Real.exp_add]; simp
        linear_combination (2 - exp (-x)) * e
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply pow_le_pow_left₀
        · simp [hx]
        · linarith [Real.add_one_le_exp (-x)]

theorem dsq_le_defect : p.dsq q ≤ p.defect q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [dsq_flat, defect_flat]
  exact Finset.sum_le_sum fun _ _ => (exp_bounds _).1

theorem defect_le : p.defect q ≤ exp (dist p q) * p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [defect_flat, dsq_flat, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (exp_bounds _).2.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (coord_le_dist g a b i)) (sq_nonneg _))

theorem defect_pull (h : GL n ℝ) : (p.pull h).defect (q.pull h) = p.defect q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [pull_flat, defect_flat]

/-! ## Spectral functions at the identity -/

def specFn (f : ℝ → ℝ) : Matrix n n ℝ := (1 : SPD n).relative p f

theorem specFn_flat {g : GL n ℝ} (hg : 1 = flat g 0) (a : n → ℝ) (f : ℝ → ℝ) :
    (flat g a).specFn f = flatOp g (fun i => f (a i)) := by
  simp [specFn, hg, relative_flat]

theorem orth_of_flat {g : GL n ℝ} (hg : 1 = flat g 0) : g.valᵀ = g⁻¹.val := by
  have e := congr(gl $hg)
  rw [flat_zero, gl_pull, gl_one, mul_one] at e
  rw [← val_star, show star g = g⁻¹ from by rw [eq_inv_iff_mul_eq_one]; exact e.symm]

theorem transpose_specFn (f : ℝ → ℝ) : (p.specFn f)ᵀ = p.specFn f := by
  obtain ⟨g,a,h,rfl⟩ := spectral p
  simp [specFn_flat h, flatOp, ← orth_of_flat h, mul_assoc]

theorem specFn_exp : p.specFn exp = p.mat := by
  obtain ⟨g,a,h,rfl⟩ := spectral p
  rw [specFn_flat h, flatOp, flat, mat_pull, orth_of_flat h, mat_diagE]

theorem specFn_negExp :
    p.specFn (fun x => -exp (-x)) = -p.mat⁻¹ := by
  obtain ⟨g,a,h,rfl⟩ := spectral p
  have e := ratio_flat g a 0
  rw [← h, ratio, mat_one, mul_one] at e
  rw [specFn_flat h, e]
  simp only [Pi.zero_apply, zero_sub, flatOp]
  rw [← diagonal_neg, mul_neg, neg_mul]

private theorem trace_cross (A B : Matrix n n ℝ) (g h : GL n ℝ) :
    (A * B).trace =
      ((g.val * A * h⁻¹.val) * (h.val * B * g⁻¹.val)).trace := by
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc A, ← mul_assoc, trace_mul_cycle _ _ g⁻¹.val, Units.inv_mul, one_mul]

private theorem cross_coord (g h : GL n ℝ) (v w : n → ℝ) (i j : n) :
    (g.val * (flatOp g v - flatOp h w) * h⁻¹.val) i j =
      (v i - w j) * (g.val * h⁻¹.val) i j := by
  simp only [flatOp, mul_sub, sub_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  rw [← mul_assoc _ _ (diagonal w), Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

theorem overlap {g h : GL n ℝ} (hg : 1 = flat g 0) (hh : 1 = flat h 0)
    (a b : n → ℝ) (f k : ℝ → ℝ) :
    (((flat g a).specFn f - (flat h b).specFn f) *
      ((flat g a).specFn k - (flat h b).specFn k)).trace =
    ∑ i, ∑ j, ((f (a i)-f (b j)) * (k (a i)-k (b j))) * (g.val * h⁻¹.val) i j ^ 2 := by
  let A := (flat g a).specFn k - (flat h b).specFn k
  have sym : Aᵀ = A := by simp [A, transpose_specFn]
  have e : h.val * A * g⁻¹.val = (g.val * A * h⁻¹.val)ᵀ := by
    rw [transpose_mul, transpose_mul, sym, ← orth_of_flat hh, transpose_transpose,
      orth_of_flat hg, mul_assoc]
  unfold A at e
  rw [trace_cross _ _ g h, e]
  simp only [specFn_flat hg, specFn_flat hh]
  unfold trace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transpose_apply, cross_coord, cross_coord]
  ring

omit [DecidableEq n] in
theorem frob_sq {m : Type*} [Fintype m] (A : Matrix n m ℝ) :
    ‖A‖^2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [frobenius_norm_def]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp

omit [DecidableEq n] in
theorem frob_sq_trace {m : Type*} [Fintype m] (A : Matrix n m ℝ) :
    ‖A‖^2 = (A * Aᵀ).trace := by
  rw [frob_sq]
  simp [trace, Matrix.mul_apply, sq]

def logm : Matrix n n ℝ := p.specFn id

theorem norm_logm : ‖p.logm‖ = dist 1 p := by
  rw [dist_eq, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [logm, frob_sq_trace, transpose_specFn]
  obtain ⟨g,a,h,rfl⟩ := spectral p
  rw [specFn_flat h, mul_flatOp, trace_flatOp, h, dsq_flat]
  simp [sq]

private theorem scalar_step (x y : ℝ) :
    (x-y)*(x-y) ≤ (-exp (-x) - -exp (-y)) * (exp x - exp y) := by
  rw [← sq]
  apply (exp_bounds (x-y)).1.trans
  apply le_of_eq
  rw [mul_sub, sub_mul, sub_mul]
  simp only [neg_mul, ← Real.exp_add]; ring_nf; simp; ring

theorem logm_le_defect : ‖p.logm - q.logm‖^2 ≤ p.defect q := by
  have e : q.mat⁻¹ - p.mat⁻¹ = p.specFn (fun x => -exp (-x)) - q.specFn (fun x => -exp (-x)) := by
    rw [specFn_negExp, specFn_negExp]; abel
  rw [frob_sq_trace, transpose_sub, logm, logm, transpose_specFn, transpose_specFn,
    defect, e, ← specFn_exp, ← specFn_exp]
  obtain ⟨g,a,hg,rfl⟩ := spectral p
  obtain ⟨h,b,hh,rfl⟩ := spectral q
  rw [overlap hg hh, overlap hg hh]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (scalar_step ..) (sq_nonneg _)

/-- Improve an exponential-loss bound along geodesics by repeated bisection. -/
theorem sharpen_dist_bound {F : SPD n → SPD n → ℝ}
    (triangle : ∀ x y z, F x z ≤ F x y + F y z) (c : ℝ)
    (bound : ∀ x y, F x y ≤ exp (dist x y * c) * dist x y) :
    F p q ≤ dist p q := by
  have step : ∀ (n : ℕ) x y, F x y ≤ exp (dist x y * c / 2^n) * dist x y := by
    intro n
    induction n with
    | zero => simpa using bound
    | succ n ih =>
      intro x y
      let z := x.chord y (1/2)
      apply (triangle x z y).trans
      apply (add_le_add (ih x z) (ih z y)).trans
      have hx : dist x z = dist x y / 2 := by
        dsimp [z]
        rw [dist_chord_right, abs_of_pos (by norm_num)]; ring
      have hy : dist z y = dist x y / 2 := by
        have e := dist_chord x y (1/2) 1
        rw [chord_one, abs_of_pos (by norm_num)] at e
        exact e.trans (by ring)
      rw [hx, hy, pow_succ, show dist x y / 2 * c / 2^n = dist x y * c / (2^n*2) by ring]
      exact le_of_eq (by ring)
  have lim : Tendsto (fun k : ℕ => exp (dist p q * c / 2^k) * dist p q) atTop (𝓝 (dist p q)) := by
    have l : Tendsto (fun k : ℕ => dist p q * c / 2^k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    simpa using (Real.continuous_exp.tendsto 0 |>.comp l).mul_const (dist p q)
  exact ge_of_tendsto' lim (fun k => step k p q)

theorem norm_logm_sub_le : ‖p.logm - q.logm‖ ≤ dist p q := by
  refine sharpen_dist_bound p q (F := fun x y => ‖x.logm - y.logm‖)
    (fun _ _ _ => norm_sub_le_norm_sub_add_norm_sub ..) (1/2) ?_
  intro x y
  have d : 0 ≤ dist x y := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le d)
  rw [mul_pow, dist_sq, sq (exp _), ← Real.exp_add, show dist x y * (1/2) + _ = dist x y by ring]
  exact (x.logm_le_defect y).trans (x.defect_le y)

theorem triangle (r : SPD n) :
    dist p r ≤ dist p q + dist q r := by
  obtain ⟨g,rfl⟩ := exists_pull_one p
  rw [← dist_pull _ _ g⁻¹, ← dist_pull _ q g⁻¹, ← dist_pull q r g⁻¹, pull_inv_cancel,
    ← norm_logm, ← norm_logm]
  generalize q.pull g⁻¹ = x
  generalize r.pull g⁻¹ = y
  calc
    _ ≤ ‖x.logm‖ + ‖x.logm - y.logm‖ := by
      simpa using norm_sub_le x.logm (x.logm - y.logm)
    _ ≤ _ := by gcongr; exact norm_logm_sub_le ..

instance : MetricSpace (SPD n) where
  dist_self p := by simp [dist_eq, dsq_self]
  dist_comm p q := by rw [dist_eq, dist_eq, dsq_comm]
  dist_triangle := triangle
  eq_of_dist_eq_zero {p q} h := by rwa [dist_eq, Real.sqrt_eq_zero (dsq_nonneg ..), dsq_eq_zero] at h

theorem lipschitz_logm : LipschitzWith 1 (logm (n := n)) :=
  LipschitzWith.of_dist_le_mul fun p q => by
    simpa [dist_eq_norm] using norm_logm_sub_le p q

/-! ## Diagonal support and CAT -/

theorem logm_diagE (a : n → ℝ) : (diagE a).logm = diagonal a := by
  rw [logm, ← flat_one, specFn_flat (by simp [flat_zero, pull_one])]
  simp [flatOp]

theorem transpose_logm : p.logmᵀ = p.logm := transpose_specFn ..

theorem diagonal_support (a : n → ℝ) :
    (1 : SPD n).dsq p + a ⬝ᵥ a - 2 * (a ⬝ᵥ p.logm.diag) ≤ (diagE a).dsq p := by
  calc
    _ = ‖(diagE a).logm - p.logm‖^2 := by
      rw [logm_diagE, frob_sq_trace, transpose_sub, transpose_logm,
        ← dist_sq, ← norm_logm, frob_sq_trace, transpose_logm,
        diagonal_transpose, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub]
      simp [trace, dotProduct, mul_comm]
      ring
    _ ≤ _ := by rw [← dist_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_logm_sub_le ..) _

theorem exists_flat_at (t : ℝ) :
    ∃ g v, p = flat g ((-t) • v) ∧ q = flat g ((1-t) • v) := by
  obtain ⟨g,b,rfl,rfl⟩ := exists_flat_zero p q
  refine ⟨(diagE ((1/2 : ℝ) • (t • b))).gl * g, b, ?_, ?_⟩
  · rw [flat_shift, neg_smul, add_neg_cancel]
  · rw [flat_shift, ← add_smul, add_sub_cancel, one_smul]

theorem dsq_cat (r : SPD n) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (p.chord q t).dsq r ≤ (1-t)*p.dsq r + t*q.dsq r - t*(1-t)*p.dsq q := by
  obtain ⟨g,v,rfl,rfl⟩ := exists_flat_at p q t
  obtain ⟨x,rfl⟩ : ∃ x : SPD n, r = x.pull g := ⟨_, (inv_pull_cancel r g).symm⟩
  have d : (flat g ((-t) • v)).dsq (flat g ((1-t) • v)) = v ⬝ᵥ v := by
    rw [dsq_flat, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [d, chord_flat, smul_smul, smul_smul, ← add_smul,
    show (1-t)* -t + t*(1-t) = 0 by ring, zero_smul, flat_zero]
  simp only [flat, dsq_pull]
  have a := mul_le_mul_of_nonneg_left (x.diagonal_support ((-t) • v)) (sub_nonneg.mpr ht.2)
  have b := mul_le_mul_of_nonneg_left (x.diagonal_support ((1-t) • v)) ht.1
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at a b
  linear_combination a+b

end Conjectures.Bsd.ShaAvBridgeV1.RC.SPD


/-! ## Source: OAI.NumberTheory.RankCircuits.SPD.Topology -/

/-!
# SPD topology

Convergence iff entrywise convergence. Continuity and properness.
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.RC.SPD
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Matrix Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

open Real (exp)
variable (p q : SPD n)

theorem eval_le : ∀ x, q.eval x ≤ exp (dist p q) * p.eval x := by
  intro x
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [eval_flat, eval_flat, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr <|
    sub_le_iff_le_add.mp ((le_abs_self _).trans (coord_le_dist g a b i))) (sq_nonneg _)

theorem eval_ge (x : n → ℝ) : exp (-dist p q) * p.eval x ≤ q.eval x := by
  rw [dist_comm, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact eval_le ..

theorem continuous_eval_const (x : n → ℝ) : Continuous fun p : SPD n => p.eval x := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
    (fun q => p.eval_ge q x) (fun q => p.eval_le q x)
  · simpa using (show Continuous fun q => exp (-dist p q) * p.eval x by fun_prop).tendsto p
  · simpa using (show Continuous fun q => exp (dist p q) * p.eval x by fun_prop).tendsto p

theorem entry_eq_eval (i j : n) :
    p.mat i j = (p.eval (Pi.single i 1 + Pi.single j 1)
      - p.eval (Pi.single i 1) - p.eval (Pi.single j 1)) / 2 := by
  simp [eval_add]; ring


theorem continuous_mat : Continuous (mat (n := n)) :=
  continuous_matrix fun i j => by
    simp_rw [entry_eq_eval]
    exact (((continuous_eval_const _).sub (continuous_eval_const _)).sub
      (continuous_eval_const _)).div_const _

variable {p q}

theorem tendsto_of_dsq {α : Type*} {l : Filter α} {f : α → SPD n}
    (h : Tendsto (fun i => (f i).dsq p) l (𝓝 0)) : Tendsto f l (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_eq] using h.sqrt

theorem tendsto_mat_iff {α : Type*} {l : Filter α} {f : α → SPD n} :
    Tendsto (fun i => (f i).mat) l (𝓝 p.mat) ↔ Tendsto f l (𝓝 p) := by
  refine ⟨fun h => ?_, fun h => (continuous_mat.tendsto p).comp h⟩
  apply tendsto_of_dsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun i => (f i).dsq_nonneg p) (fun i => (f i).dsq_le_defect p)
  have hi : ContinuousAt (fun A : Matrix n n ℝ => A⁻¹) p.mat := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ p.det_pos.ne'
  have H : ContinuousAt
      (fun A => ((p.mat⁻¹ - A⁻¹) * (A - p.mat)).trace) p.mat := by fun_prop
  simpa [defect, Function.comp_def] using H.tendsto.comp h

variable {α : Type*} [TopologicalSpace α]

theorem continuous_mat_iff {f : α → SPD n} :
    Continuous (fun i => (f i).mat) ↔ Continuous f := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_mat_iff]

instance : ContinuousInv (SPD n) where
  continuous_inv :=
    (show LipschitzWith 1 (fun p : SPD n => p⁻¹) from
      LipschitzWith.of_dist_le_mul fun p q => by simp [dist_inv]).continuous


theorem continuous_eval {f : α → SPD n} {x : α → n → ℝ} (hf : Continuous f) (hx : Continuous x) :
    Continuous fun i => (f i).eval (x i) := by
  have hmf : Continuous fun i => (f i).mat := continuous_mat.comp hf
  unfold eval; fun_prop


theorem continuous_pull {f : α → SPD n} {g : α → GL n ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun i => (f i).pull (g i) := by
  have hmf : Continuous fun i => (f i).mat := continuous_mat.comp hf
  rw [← continuous_mat_iff]; simp only [mat_pull]; fun_prop


theorem continuous_gl : Continuous (gl (n := n)) := by
  rw [Units.continuous_iff]
  exact ⟨continuous_mat, by simp_rw [← gl_inv, val_gl]; exact continuous_mat.comp continuous_inv⟩


theorem continuous_scale {f : α → SPD n} {r : α → ℝ} (hf : Continuous f) (hr : Continuous r) :
    Continuous fun i => (f i).scale (r i) := by
  have hmf : Continuous fun i => (f i).mat := continuous_mat.comp hf
  rw [← continuous_mat_iff]; simp only [mat_scale]; fun_prop


theorem continuous_diagE : Continuous (diagE (n := n)) := by
  rw [← continuous_mat_iff]; simp only [mat_diagE]; fun_prop


theorem continuous_flat {g : α → GL n ℝ} {a : α → n → ℝ}
    (hg : Continuous g) (ha : Continuous a) :
    Continuous fun i => flat (g i) (a i) := continuous_pull (continuous_diagE.comp ha) hg


theorem continuous_logdet : Continuous (logdet (n := n)) := by
  have hm : Continuous fun p : SPD n => p.mat := continuous_mat
  unfold logdet
  exact Continuous.log (by fun_prop) (fun p => p.det_pos.ne')


theorem continuous_dsq {f g : α → SPD n} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun i => (f i).dsq (g i) := by
  simp only [← dist_sq]; fun_prop
/-! ## Lines -/

theorem chord_two (p q : SPD n) :
    p.chord q 2 = p⁻¹.pull q.gl := by
  obtain ⟨g,b,rfl,rfl⟩ := exists_flat_zero p q
  rw [chord_flat, smul_zero, zero_add]
  apply gl_injective
  rw [gl_pull, star_gl, gl_inv]
  simp only [flat, gl_pull, diagE_zero, gl_one, two_smul ℝ b, gl_diagE_add]
  simp [mul_assoc]

private theorem continuous_chord_seg {f g : α → SPD n} (hf : Continuous f) (hg : Continuous g)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Continuous fun i => (f i).chord (g i) t := by
  apply continuous_iff_continuousAt.mpr
  intro i
  apply tendsto_of_dsq
  let x := (f i).chord (g i) t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun j => dsq_nonneg ..) (fun j => dsq_cat (f j) (g j) x ht)
  have e : (1-t)*(f i).dsq x + t*(g i).dsq x - t*(1-t)*(f i).dsq (g i) = 0 := by
    unfold x
    rw [dsq_chord_right, chord_comm, dsq_chord_right, dsq_comm (g i)]
    ring
  rw [← e]
  have hd1 := continuous_dsq hf (continuous_const (y := x))
  have hd2 := continuous_dsq hg (continuous_const (y := x))
  have hd3 := continuous_dsq hf hg
  exact Continuous.tendsto (((continuous_const.mul hd1).add (continuous_const.mul hd2)).sub
    (continuous_const.mul hd3)) i

private theorem continuous_chord_const {f g : α → SPD n} (hf : Continuous f) (hg : Continuous g)
    (t : ℝ) : Continuous fun i => (f i).chord (g i) t := by
  wlog ht : 0 ≤ t generalizing t f g
  · simp_rw [fun i => chord_comm (f i) (g i) t]
    exact this hg hf _ (by linarith)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ) < 2)
  induction k generalizing t with
  | zero => exact continuous_chord_seg hf hg ⟨ht, by simpa using hk.le⟩
  | succ k ih =>
    have e (i) : (f i).chord (g i) t = (f i)⁻¹.pull ((f i).chord (g i) (t/2)).gl := by
      have h := chord_chord (f i) (g i) 0 (t/2) 2
      rw [chord_zero, chord_two, show (1-(2:ℝ))*0 + 2*(t/2) = t by ring] at h
      exact h.symm
    rw [pow_succ] at hk
    simp_rw [e]
    exact continuous_pull hf.inv (continuous_gl.comp (ih (t/2) (by positivity) (by linarith)))


theorem continuous_chord {f g : α → SPD n} {t : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (ht : Continuous t) :
    Continuous fun i => (f i).chord (g i) (t i) := by
  apply continuous_iff_continuousAt.mpr
  intro i
  refine ((continuous_chord_const hf hg (t i)).tendsto i).congr_dist ?_
  simp only [dist_chord]
  simpa using (show Continuous fun j => |t j - t i| * dist (f j) (g j) by fun_prop).tendsto i

/-! ## Properness -/
open scoped Matrix.Norms.Frobenius

theorem compact_frame_box (R : ℝ) :
    IsCompact {g : GL n ℝ | ‖g.val‖ ≤ R ∧ ‖g⁻¹.val‖ ≤ R} := by
  let S := {A : Matrix n n ℝ | ‖A‖ ≤ R}
  have h : IsCompact S := by
    simpa [Metric.closedBall, S] using! isCompact_closedBall (0 : Matrix n n ℝ) R
  have h' : IsCompact (MulOpposite.unop ⁻¹' S) :=
    MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr h
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage (h.prod h')

theorem norm_of_orth {g : GL n ℝ} (h : g.valᵀ = g⁻¹.val) :
    ‖g.val‖ = √(Fintype.card n) := by
  rw [← Real.sqrt_sq (norm_nonneg _), frob_sq_trace, h, Units.mul_inv, trace_one]

theorem compact_closedBall_one (R : ℝ) :
    IsCompact (Metric.closedBall (1 : SPD n) R) := by
  have H := ((compact_frame_box (n := n) (√(Fintype.card n))).prod
    (isCompact_Icc (a := fun _ : n => -R) (b := fun _ => R))).image
    (continuous_flat continuous_fst continuous_snd)
  refine H.of_isClosed_subset Metric.isClosed_closedBall ?_
  intro p hp
  rw [Metric.mem_closedBall, dist_comm] at hp
  obtain ⟨g,a,hg,rfl⟩ := spectral p
  refine ⟨(g,a), ⟨?_, ?_⟩, rfl⟩
  · have e := orth_of_flat hg
    exact ⟨(norm_of_orth e).le, by rw [← e, frobenius_norm_transpose]; exact (norm_of_orth e).le⟩
  · have h (i) : |a i| ≤ R := by
      apply le_trans _ hp
      simpa [← hg] using coord_le_dist g 0 a i
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩

instance : ProperSpace (SPD n) :=
  ProperSpace.of_seq_closedBall tendsto_id (Eventually.of_forall compact_closedBall_one)


theorem continuous_logm : Continuous (logm (n := n)) := lipschitz_logm.continuous

end Conjectures.Bsd.ShaAvBridgeV1.RC.SPD

