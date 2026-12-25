import Mathlib

/-!
Port of OAI RankCircuits SPD and Frames modules (positive definite forms, reduced integral bases).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo

-- === BEGIN OAI.NumberTheory.RankCircuits.SPD.Basic ===
section
namespace OAI.NumberTheory.RankCircuits
open Matrix

structure SPD (n : Type*) where
  mat : Matrix n n ℝ
  posDef : mat.PosDef

namespace SPD

variable {n : Type*}

theorem ext {p q : SPD n} (h : p.mat = q.mat) : p = q := by
  cases p
  cases q
  cases h
  rfl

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

@[simp] theorem eval_zero : p.eval 0 = 0 := by simp [eval]

@[simp] theorem eval_neg (x : n → ℝ) : p.eval (-x) = p.eval x := by simp [eval, mulVec_neg]

theorem eval_smul (a : ℝ) (x : n → ℝ) : p.eval (a • x) = a ^ 2 * p.eval x := by
  simp [eval, mulVec_smul, dotProduct_smul, smul_dotProduct, sq, mul_assoc]

theorem dot_swap (x y : n → ℝ) : x ⬝ᵥ p.mat *ᵥ y = y ⬝ᵥ p.mat *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose, dotProduct_comm]

theorem eval_add (x y : n → ℝ) :
    p.eval (x + y) = p.eval x + p.eval y + 2 * (x ⬝ᵥ p.mat *ᵥ y) := by
  simp only [eval, add_dotProduct, dotProduct_add, mulVec_add, dot_swap p y x]
  ring

@[simp] theorem eval_single [DecidableEq n] (i : n) :
    p.eval (Pi.single i 1) = p.mat i i := by simp [eval]

theorem ext_eval {p q : SPD n} (h : ∀ x, p.eval x = q.eval x) : p = q := by
  classical
  apply SPD.ext
  ext i j
  have e := h (Pi.single i 1 + Pi.single j 1)
  rw [eval_add, eval_add, h, h] at e
  simpa using e
end

section
variable [DecidableEq n]

instance : One (SPD n) := ⟨1, PosDef.one⟩

instance : Inhabited (SPD n) := ⟨1⟩

@[simp] theorem mat_one : (1 : SPD n).mat = 1 := rfl

@[simp] theorem eval_one [Fintype n] (x : n → ℝ) : (1 : SPD n).eval x = x ⬝ᵥ x := by
  simp [eval]

def diagE (a : n → ℝ) : SPD n :=
  ⟨diagonal (fun i => Real.exp (a i)), PosDef.diagonal fun _ => Real.exp_pos _⟩

theorem mat_diagE (a : n → ℝ) :
    (diagE a).mat = diagonal (fun i => Real.exp (a i)) := rfl

@[simp] theorem diagE_zero : diagE (0 : n → ℝ) = 1 := by
  apply SPD.ext
  ext
  simp [mat_diagE, diagonal_apply, Matrix.one_apply]

theorem eval_diagE [Fintype n] (a x : n → ℝ) :
    (diagE a).eval x = ∑ i, Real.exp (a i) * x i ^ 2 := by
  simp only [eval, mat_diagE, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring
end

variable [Fintype n] [DecidableEq n] (p : SPD n)

def gl : GL n ℝ := p.posDef.isUnit.unit

@[simp] theorem val_gl : p.gl.val = p.mat := rfl

theorem gl_injective : Function.Injective (gl (n := n)) := by
  intro p q h
  change p.gl = q.gl at h
  exact SPD.ext (congr(($h).val))

@[simp] theorem star_gl : star p.gl = p.gl :=
  Units.ext p.posDef.isHermitian.eq

@[simp] theorem gl_one : (1 : SPD n).gl = 1 := Units.ext rfl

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

@[simp] theorem pull_one : p.pull 1 = p := by
  apply gl_injective
  simp [gl_pull]

theorem pull_pull (g h : GL n ℝ) : (p.pull g).pull h = p.pull (g * h) := by
  apply gl_injective
  simp [gl_pull, mul_assoc]

@[simp] theorem pull_inv_cancel (g : GL n ℝ) : (p.pull g).pull g⁻¹ = p := by simp [pull_pull]
@[simp] theorem inv_pull_cancel (g : GL n ℝ) : (p.pull g⁻¹).pull g = p := by simp [pull_pull]

instance : Inv (SPD n) := ⟨fun p => ⟨_, p.posDef.inv⟩⟩

theorem mat_inv : p⁻¹.mat = p.mat⁻¹ := rfl

@[simp] theorem gl_inv : p⁻¹.gl = p.gl⁻¹ :=
  Units.ext (GeneralLinearGroup.coe_inv p.gl).symm

instance : InvolutiveInv (SPD n) where
  inv_inv _ := gl_injective (by simp)

theorem inv_pull (g : GL n ℝ) : (p.pull g)⁻¹ = p⁻¹.pull (star g⁻¹) :=
  gl_injective (by simp [gl_pull, star_inv, mul_assoc])

theorem gl_diagE_add (a b : n → ℝ) :
    (diagE (a + b)).gl = (diagE a).gl * (diagE b).gl := by
  apply Units.ext
  simp [mat_diagE, Real.exp_add, diagonal_mul_diagonal]

theorem inv_diagE (a : n → ℝ) : (diagE a)⁻¹ = diagE (-a) :=
  gl_injective (by rw [gl_inv, inv_eq_iff_mul_eq_one, ← gl_diagE_add]; simp)

def flat (g : GL n ℝ) (a : n → ℝ) : SPD n := (diagE a).pull g

@[simp] theorem flat_one (a : n → ℝ) : flat 1 a = diagE a := pull_one _

theorem flat_zero (g : GL n ℝ) : flat g 0 = (1 : SPD n).pull g := by simp [flat]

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
  rw [gl_pull, star_gl, ← gl_diagE_add, ← gl_diagE_add, add_right_comm _ b,
    ← add_smul]
  norm_num

section Scale
-- no finite assumptions needed on definition

omit [Fintype n] [DecidableEq n]

/-- Scale by an exponential, i.e. translate log coordinates by a constant. -/
def scale (r : ℝ) : SPD n :=
  ⟨Real.exp r • p.mat, p.posDef.smul (Real.exp_pos r)⟩

theorem mat_scale (r : ℝ) : (p.scale r).mat = Real.exp r • p.mat := rfl

@[simp] theorem scale_zero : p.scale 0 = p := SPD.ext (by simp [mat_scale])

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

end OAI.NumberTheory.RankCircuits.SPD
end
-- === END OAI.NumberTheory.RankCircuits.SPD.Basic ===

-- === BEGIN OAI.NumberTheory.RankCircuits.SPD.Chord ===
section
/-!
# Lines and squared distance formula on SPD

We construct simultaneous log coordinates `flat g a`, `flat g b` for a pair by two
applications of the spectral theorem. Linear interpolation in these coordinates and the
squared Euclidean distance formula are independent of the choice, via intertwining. We
call the latter `dsq` and don't at this point require metric properties (triangle).
-/


namespace OAI.NumberTheory.RankCircuits.SPD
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
  simpa using chord_flat 1 a b t

theorem dsq_diagE (a b : n → ℝ) :
    (diagE a).dsq (diagE b) = ∑ i, (b i - a i) ^ 2 := by
  simpa using dsq_flat 1 a b

variable (p q : SPD n)

@[simp] theorem chord_zero : p.chord q 0 = p := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp [chord_flat]

@[simp] theorem chord_one : p.chord q 1 = q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp [chord_flat]

@[simp] theorem chord_self (t : ℝ) : p.chord p t = p := by
  obtain ⟨g,rfl⟩ := exists_pull_one p
  rw [← flat_zero]
  simp [chord_flat]

theorem chord_comm (t : ℝ) : p.chord q t = q.chord p (1-t) := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp [chord_flat, add_comm]

theorem chord_scale (r s t : ℝ) :
    (p.scale r).chord (q.scale s) t = (p.chord q t).scale ((1-t)*r+t*s) := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [chord_flat, scale_flat]
  congr 1
  ext
  simp
  ring

@[simp] theorem dsq_self : p.dsq p = 0 := by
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

@[simp] theorem dsq_eq_zero : p.dsq q = 0 ↔ p = q := by
  constructor
  · obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
    rw [dsq_flat, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp
    intro h
    have : b = a := funext fun i => sub_eq_zero.mp (h i)
    rw [this]
  · rintro rfl; simp

theorem dsq_chord (s t : ℝ) :
    (p.chord q s).dsq (p.chord q t) = (t-s)^2 * p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [chord_flat, chord_flat, dsq_flat, dsq_flat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_pow]
  congr 1
  ring

theorem dsq_chord_right (t : ℝ) : p.dsq (p.chord q t) = t^2 * p.dsq q := by
  simpa using p.dsq_chord q 0 t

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

@[simp] theorem logdet_one : (1 : SPD n).logdet = 0 := by simp [logdet]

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
  rw [scale_flat, scale_flat, dsq_flat, dsq_flat, logdet_flat, logdet_flat, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [show Fintype.card n * (s-r)^2 = ∑ _i : n, (s-r)^2 by simp,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end OAI.NumberTheory.RankCircuits.SPD
end
-- === END OAI.NumberTheory.RankCircuits.SPD.Chord ===

-- === BEGIN OAI.NumberTheory.RankCircuits.SPD.Block ===
section
/-!
# Reindexing and blocks

Matrix and GL operations and SPD block formulas.
-/


namespace OAI.NumberTheory.RankCircuits.SPD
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

@[simp] theorem upperGL_zero : upperGL (0 : Matrix n m R) = 1 :=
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

def reIdx (p : SPD n) (e : n ≃ m) : SPD m := p.restrict e.symm.toEmbedding

theorem mat_reIdx (p : SPD n) (e : n ≃ m) :
    (p.reIdx e).mat = p.mat.submatrix e.symm e.symm := rfl

@[simp] theorem reIdx_symm (p : SPD n) (e : n ≃ m) : (p.reIdx e).reIdx e.symm = p := by
  apply SPD.ext; ext; simp [mat_reIdx]
end

section
variable (p q : SPD n) (e : n ≃ m)

omit [DecidableEq n] [DecidableEq m] in
theorem eval_reIdx (x : m → ℝ) : (p.reIdx e).eval x = p.eval (x ∘ e) := by
  rw [eval, eval, mat_reIdx, submatrix_mulVec_equiv, e.symm_symm]
  unfold dotProduct
  rw [← e.sum_comp]
  simp

theorem reIdx_pull (g : GL n ℝ) :
    (p.pull g).reIdx e = (p.reIdx e).pull (glReindex e g) := by
  apply ext_eval
  intro x
  rw [eval_reIdx, eval_pull, eval_pull, eval_reIdx, val_glReindex, submatrix_mulVec_equiv]
  simp [Function.comp_def]

theorem gl_reIdx : (p.reIdx e).gl = glReindex e p.gl := Units.ext rfl

theorem inv_reIdx : (p.reIdx e)⁻¹ = p⁻¹.reIdx e :=
  gl_injective (by simp [gl_reIdx])

omit [Fintype n] [Fintype m] in
theorem reIdx_diagE (a : n → ℝ) : (diagE a).reIdx e = diagE (a ∘ e.symm) := by
  apply SPD.ext; ext; simp [mat_reIdx, mat_diagE, diagonal_apply]

theorem reIdx_flat (g : GL n ℝ) (a : n → ℝ) :
    (flat g a).reIdx e = flat (glReindex e g) (a ∘ e.symm) := by
  rw [flat, flat, reIdx_pull, reIdx_diagE]

theorem logdet_reIdx : (p.reIdx e).logdet = p.logdet := by
  simp [logdet, mat_reIdx]

theorem chord_reIdx (t : ℝ) :
    (p.reIdx e).chord (q.reIdx e) t = (p.chord q t).reIdx e := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [reIdx_flat, chord_flat]
  rfl

theorem dsq_reIdx :
    (p.reIdx e).dsq (q.reIdx e) = p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [reIdx_flat, reIdx_flat, dsq_flat, dsq_flat, ← e.sum_comp]
  simp
end

/-! ## Orthogonal blocks -/
variable (p : SPD n) (q : SPD m)

def block : SPD (n ⊕ m) := by
  refine ⟨fromBlocks p.mat 0 0 q.mat, ?_⟩
  obtain ⟨g,rfl⟩ := exists_pull_one p
  obtain ⟨h,rfl⟩ := exists_pull_one q
  simpa [mat_pull, val_glBlock, fromBlocks_transpose, fromBlocks_multiply] using
    ((1 : SPD (n ⊕ m)).pull (glBlock g h)).posDef

theorem mat_block : (p.block q).mat = fromBlocks p.mat 0 0 q.mat := rfl

theorem gl_block : (p.block q).gl = glBlock p.gl q.gl := Units.ext rfl

theorem inv_block : (p.block q)⁻¹ = p⁻¹.block q⁻¹ :=
  gl_injective (by simp [gl_block, inv_glBlock])

@[simp] theorem block_one : (1 : SPD n).block (1 : SPD m) = 1 :=
  SPD.ext (by simp [mat_block])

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

@[simp] theorem first_upper : (p.upper q C).first = p :=
  ext_eval fun x => by simp [eval_first, eval_upper]

@[simp] theorem second_upper_inv : (p.upper q C)⁻¹.second = q⁻¹ :=
  ext_eval fun y => by simp [eval_second, eval_upper_inv]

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

end OAI.NumberTheory.RankCircuits.SPD
end
-- === END OAI.NumberTheory.RankCircuits.SPD.Block ===

-- === BEGIN OAI.NumberTheory.RankCircuits.SPD.Metric ===
section
/-!
Only the parts of the upstream module used downstream are ported here: the distance
function, the coordinate bound, inverse identities and Frobenius norm formulas.
-/

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius
open Real (exp)
variable (p q : SPD n)

instance : Dist (SPD n) := ⟨fun p q => √(p.dsq q)⟩

theorem dist_eq : dist p q = √(p.dsq q) := rfl

theorem dist_sq : dist p q ^ 2 = p.dsq q := Real.sq_sqrt (p.dsq_nonneg _)

theorem coord_le_dist (g : GL n ℝ) (a b : n → ℝ) (i : n) :
    |b i - a i| ≤ dist (flat g a) (flat g b) := by
  rw [dist_eq, dsq_flat, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun j => (b j - a j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

@[simp] theorem inv_mul_mat : p.mat⁻¹ * p.mat = 1 := by
  rw [← val_gl, ← GeneralLinearGroup.coe_inv, Units.inv_mul]

@[simp] theorem mat_mul_inv : p.mat * p.mat⁻¹ = 1 := by
  rw [← val_gl, ← GeneralLinearGroup.coe_inv, Units.mul_inv]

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

end OAI.NumberTheory.RankCircuits.SPD
end
-- === END OAI.NumberTheory.RankCircuits.SPD.Metric ===

-- === BEGIN OAI.NumberTheory.RankCircuits.SPD.Topology ===
section
/-!
Only the comparison estimate `eval_le` of the upstream module is needed downstream.
-/

namespace OAI.NumberTheory.RankCircuits.SPD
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

theorem entry_eq_eval (i j : n) :
    p.mat i j = (p.eval (Pi.single i 1 + Pi.single j 1)
      - p.eval (Pi.single i 1) - p.eval (Pi.single j 1)) / 2 := by
  simp [eval_add]; ring

end OAI.NumberTheory.RankCircuits.SPD
end
-- === END OAI.NumberTheory.RankCircuits.SPD.Topology ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Frames.Cast ===
section
/-!
# Integer lifts for real frames
-/


namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix

variable {m n : Type*}

def zv (x : n → ℤ) : n → ℝ := fun i => (x i : ℝ)

@[simp] theorem zv_apply (x : n → ℤ) (i : n) : zv x i = (x i : ℝ) := rfl

@[simp] theorem zv_zero : zv (0 : n → ℤ) = 0 := by ext; simp

@[simp] theorem zv_add (x y : n → ℤ) : zv (x+y) = zv x + zv y := by ext; simp
@[simp] theorem zv_sub (x y : n → ℤ) : zv (x-y) = zv x - zv y := by ext; simp
@[simp] theorem zv_neg (x : n → ℤ) : zv (-x) = -zv x := by ext; simp

@[simp] theorem zv_zsmul (a : ℤ) (x : n → ℤ) :
    zv (a • x) = (a : ℝ) • zv x := by ext; simp

@[simp] theorem zv_nsmul (a : ℕ) (x : n → ℤ) :
    zv (a • x) = (a : ℝ) • zv x := by ext; simp

theorem zv_injective : Function.Injective (zv (n := n)) := by
  intro x y h
  ext i
  simpa using congrFun h i

@[simp] theorem zv_eq_zero (x : n → ℤ) : zv x = 0 ↔ x = 0 :=
  by rw [← zv_zero, zv_injective.eq_iff]

theorem dot_zv [Fintype n] (x y : n → ℤ) : zv x ⬝ᵥ zv y = ((x ⬝ᵥ y : ℤ) : ℝ) := by
  simp [dotProduct]

@[simp] theorem zv_elim (x : n → ℤ) (y : m → ℤ) :
    zv (Sum.elim x y) = Sum.elim (zv x) (zv y) := by ext (_|_) <;> rfl

def zm (A : Matrix n m ℤ) : Matrix n m ℝ := A.map (Int.castRingHom ℝ)

@[simp] theorem zm_apply (A : Matrix n m ℤ) (i : n) (j : m) :
    zm A i j = (A i j : ℝ) := rfl

theorem zm_injective : Function.Injective (zm (n := n) (m := m)) := by
  intro X Y h
  ext i j
  have : (X i j : ℝ) = _ := congr($h i j)
  simpa using this

theorem zm_vecMulVec (x : n → ℤ) (y : m → ℤ) :
    zm (vecMulVec x y) = vecMulVec (zv x) (zv y) := by
  ext; simp [vecMulVec]

theorem zv_mulVec [Fintype m] (A : Matrix n m ℤ) (x : m → ℤ) :
    zv (A *ᵥ x) = zm A *ᵥ zv x := by
  ext; simp [mulVec, dotProduct]

variable [Fintype n] [DecidableEq n]

def zg : GL n ℤ →* GL n ℝ :=
  GeneralLinearGroup.map (Int.castRingHom ℝ)

theorem val_zg (g : GL n ℤ) : (zg g).val = zm g.val := rfl

theorem zg_injective : Function.Injective (zg (n := n)) := by
  intro g h e
  exact Units.ext (zm_injective congr(($e).val))

theorem zg_star (g : GL n ℤ) : zg (star g) = star (zg g) := by
  apply Units.ext
  rw [val_star, val_zg, val_zg, Units.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]
  rfl

theorem det_zg (g : GL n ℤ) : |(zg g).val.det| = 1 := by
  have hx : (zg g).val.det = (g.val.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) g.val).symm
  rw [hx]
  exact abs_unit_intCast (GeneralLinearGroup.det g)

variable [Fintype m] [DecidableEq m]

theorem zg_glReindex (e : n ≃ m) (g : GL n ℤ) :
    zg (glReindex e g) = glReindex e (zg g) := Units.ext rfl

theorem zg_glBlock (g : GL n ℤ) (h : GL m ℤ) :
    zg (glBlock g h) = glBlock (zg g) (zg h) := by
  apply Units.ext
  simp [val_zg, val_glBlock, zm, fromBlocks_map]

theorem zg_upperGL (C : Matrix n m ℤ) : zg (upperGL C) = upperGL (zm C) := by
  apply Units.ext
  simp [val_zg, val_upperGL, zm, fromBlocks_map]

theorem zg_lowerGL (C : Matrix m n ℤ) : zg (lowerGL C) = lowerGL (zm C) := by
  apply Units.ext
  simp [val_zg, val_lowerGL, zm, fromBlocks_map]

open Topology

omit [Fintype n] [DecidableEq n] in
theorem closedEmbedding_zv : IsClosedEmbedding (zv (n := n)) :=
  IsClosedEmbedding.piMap (fun _ => Int.isClosedEmbedding_coe_real)

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem closedEmbedding_zm : IsClosedEmbedding (zm (n := n) (m := m)) :=
  IsClosedEmbedding.piMap (fun _ => closedEmbedding_zv)

theorem closedEmbedding_zg : IsClosedEmbedding (zg (n := n)) :=
  IsClosedEmbedding.units_map (α := Matrix n n ℤ) (β := Matrix n n ℝ)
    (f := (Int.castRingHom ℝ).mapMatrix.toMonoidHom)
    closedEmbedding_zm

end OAI.NumberTheory.RankCircuits.Frames
end
-- === END OAI.NumberTheory.RankCircuits.Frames.Cast ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Frames.Minimum ===
section
/-!
# Integral minimum of a real form; primitive vectors
-/


namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix

variable {n : Type*} [Fintype n]

/-- Coordinate ideal is the unit ideal, in Bézout form. -/
def Prim (x : n → ℤ) : Prop := ∃ u : n → ℤ, x ⬝ᵥ u = 1

theorem Prim.ne_zero {x : n → ℤ} (h : Prim x) : x ≠ 0 := by
  rintro rfl
  obtain ⟨u,h⟩ := h; simp at h

theorem prim_smul_unique {x y : n → ℤ} (hx : Prim x) (hy : Prim y)
    {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (e : a • x = b • y) :
    a = b ∧ x = y := by
  have dvd (x y : n → ℤ) (h : Prim x) (a b : ℤ) (e : a • x = b • y) : b ∣ a := by
    obtain ⟨u,hu⟩ := h
    have h' := congr($e ⬝ᵥ u)
    rw [smul_dotProduct, smul_dotProduct, hu, smul_eq_mul, smul_eq_mul, mul_one] at h'
    exact ⟨_,h'⟩
  have ab := le_antisymm (Int.le_of_dvd hb (dvd y x hy b a e.symm))
    (Int.le_of_dvd ha (dvd x y hx a b e))
  subst b
  exact ⟨rfl, smul_right_injective _ ha.ne' e⟩

theorem exists_prim {x : n → ℤ} (hx : x ≠ 0) :
    ∃ (y : n → ℤ) (d : ℤ), Prim y ∧ 0 < d ∧ x = d • y := by
  classical
  have pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))
  obtain ⟨d,⟨hd,u,hu⟩,least⟩ := Int.exists_least_of_bdd
    (P := fun d => 0 < d ∧ ∃ u, x ⬝ᵥ u = d)
    ⟨0,fun _ h => h.1.le⟩
    ⟨_,pos,x,rfl⟩
  let y := fun i => x i / d
  have e : x = d • y := by
    ext i
    have mod : x i % d ≤ 0 := by
      by_contra! h
      apply (Int.emod_lt_of_pos _ hd).not_ge
      refine least _ ⟨h, Pi.single i 1 - (y i) • u, ?_⟩
      rw [dotProduct_sub, dotProduct_smul, hu, dotProduct_single, Int.emod_def,
        smul_eq_mul, mul_comm _ d, mul_one]
    have r := le_antisymm mod (Int.emod_nonneg _ hd.ne')
    exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero r)).symm
  refine ⟨y,d,⟨u,?_⟩,hd,e⟩
  rw [e, smul_dotProduct, smul_eq_mul] at hu
  exact mul_left_cancel₀ hd.ne' (hu.trans (mul_one d).symm)

theorem sup_le_sqrt_dot (x : n → ℝ) : ‖x‖ ≤ √(x ⬝ᵥ x) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, sq]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => x i * x i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))

theorem sup_sq_le_dot (x : n → ℝ) : ‖x‖^2 ≤ x ⬝ᵥ x := by
  have h : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [← Real.sq_sqrt h]
  exact pow_le_pow_left₀ (norm_nonneg _) (sup_le_sqrt_dot x) _

theorem dot_le_sup_sq (x : n → ℝ) : x ⬝ᵥ x ≤ Fintype.card n * ‖x‖^2 := by
  rw [show Fintype.card n * ‖x‖^2 = ∑ _ : n, ‖x‖^2 by simp]
  apply Finset.sum_le_sum; intro i _
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) _

theorem finite_z_sublevel (p : SPD n) (B : ℝ) :
    {x : n → ℤ | p.eval (zv x) ≤ B}.Finite := by
  classical
  have k := isCompact_closedBall (0 : n → ℝ) (√(Real.exp (dist p 1) * B))
  apply (closedEmbedding_zv.isCompact_preimage k).finite_of_discrete.subset
  intro x hx
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  apply (sup_le_sqrt_dot _).trans
  rw [← eval_one]
  exact Real.sqrt_le_sqrt ((p.eval_le 1 _).trans
    (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le))

/-- Squared first minimum of the marked lattice. -/
def minSq (p : SPD n) : ℝ := ⨅ x : {x : n → ℤ // x ≠ 0}, p.eval (zv x.1)

theorem minSq_le (p : SPD n) {x : n → ℤ} (hx : x ≠ 0) : minSq p ≤ p.eval (zv x) :=
  ciInf_le (f := fun x : {x : n → ℤ // x ≠ 0} => p.eval (zv x.1))
    ⟨0, Set.forall_mem_range.mpr (fun _ => p.eval_nonneg _)⟩ ⟨x,hx⟩

variable [Nonempty n]

theorem le_minSq (p : SPD n) {b : ℝ} (h : ∀ x, x ≠ 0 → b ≤ p.eval (zv x)) :
    b ≤ minSq p := by
  have : Nonempty {x : n → ℤ // x ≠ 0} := ⟨⟨1,one_ne_zero⟩⟩
  exact le_ciInf fun x => h x x.property

theorem exists_prim_min (p : SPD n) : ∃ x, Prim x ∧ p.eval (zv x) = minSq p := by
  let s := {x | p.eval (zv x) ≤ p.eval (zv 1)} ∩ {x | x ≠ 0}
  obtain ⟨v,⟨hv,hv0⟩,h⟩ := Set.exists_min_image s (fun x => p.eval (zv x))
    ((finite_z_sublevel p _).inter_of_left _) ⟨1, by simp, by simp⟩
  have b : p.eval (zv v) ≤ minSq p := by
    apply le_minSq
    intro x hx
    rcases le_total (p.eval (zv x)) (p.eval (zv 1)) with le|le
    · exact h x ⟨le,hx⟩
    · exact le_trans hv le
  obtain ⟨x,d,hx,hd,rfl⟩ := exists_prim hv0
  refine ⟨x,hx, le_antisymm (le_trans ?_ b) (minSq_le p hx.ne_zero)⟩
  rw [zv_zsmul, eval_smul]
  exact le_mul_of_one_le_left (p.eval_nonneg _) (one_le_pow₀ (by exact_mod_cast hd))

theorem minSq_pos (p : SPD n) : 0 < minSq p := by
  obtain ⟨x,hx,e⟩ := exists_prim_min p
  exact e ▸ p.eval_pos ((zv_eq_zero _).not.mpr hx.ne_zero)

variable [DecidableEq n]

private theorem minSq_le_pull (p : SPD n) (g : GL n ℤ) :
    minSq p ≤ minSq (p.pull (zg g)) := by
  apply le_minSq
  intro x hx
  rw [eval_pull, val_zg, ← zv_mulVec]
  apply minSq_le
  intro e
  apply hx
  have h := congr(g⁻¹.val *ᵥ $e)
  rwa [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at h

@[simp] theorem minSq_pull_zg (p : SPD n) (g : GL n ℤ) :
    minSq (p.pull (zg g)) = minSq p := by
  refine le_antisymm ?_ (minSq_le_pull p g)
  simpa using minSq_le_pull (p.pull (zg g)) g⁻¹

@[simp] theorem minSq_inv_pull_zg (p : SPD n) (g : GL n ℤ) :
    minSq ((p.pull (zg g))⁻¹) = minSq (p⁻¹) := by
  rw [inv_pull, ← map_inv, ← zg_star, minSq_pull_zg]

section
omit [DecidableEq n]

variable {m : Type*} [Fintype m] [Nonempty m]

omit [Nonempty n] in
private theorem minSq_le_reIdx (p : SPD n) (e : n ≃ m) :
    minSq p ≤ minSq (p.reIdx e) := by
  apply le_minSq
  intro x hx
  rw [eval_reIdx]
  refine minSq_le p (x := x ∘ e) ?_
  exact fun h => hx (funext fun j => by simpa using congrFun h (e.symm j))

theorem minSq_reIdx (p : SPD n) (e : n ≃ m) :
    minSq (p.reIdx e) = minSq p := by
  refine le_antisymm ?_ (minSq_le_reIdx p e)
  simpa using minSq_le_reIdx (p.reIdx e) e.symm

omit [Nonempty m] in
theorem minSq_le_first (E : SPD (n ⊕ m)) : minSq E ≤ minSq E.first := by
  apply le_minSq
  intro x hx
  have e : Sum.elim (zv x) (0 : m → ℝ) = zv (Sum.elim x 0) := by simp
  rw [eval_first, e]
  exact minSq_le E (fun h => hx (funext fun i => congrFun h (.inl i)))

omit [Nonempty n] in
theorem minSq_le_second (E : SPD (n ⊕ m)) : minSq E ≤ minSq E.second := by
  apply le_minSq
  intro x hx
  have e : Sum.elim (0 : n → ℝ) (zv x) = zv (Sum.elim 0 x) := by simp
  rw [eval_second, e]
  exact minSq_le E (fun h => hx (funext fun i => congrFun h (.inr i)))

end

end OAI.NumberTheory.RankCircuits.Frames
end
-- === END OAI.NumberTheory.RankCircuits.Frames.Minimum ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Frames.Packing ===
section
/-!
# Box packing and Minkowski for real frames
-/


namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix MeasureTheory

variable {n : Type*} [Fintype n] [DecidableEq n]


omit [DecidableEq n] in
def cube (a b : ℝ) : Set (n → ℝ) := Set.univ.pi fun _ => Set.Ico a b

section
omit [DecidableEq n]

omit [Fintype n] in
theorem mem_cube {a b : ℝ} {x : n → ℝ} :
    x ∈ cube a b ↔ ∀ i, a ≤ x i ∧ x i < b := by simp [cube, Set.mem_pi]

theorem measurable_cube (a b : ℝ) : MeasurableSet (cube (n := n) a b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_cube (a b : ℝ) :
    volume (cube (n := n) a b) = ENNReal.ofReal (b-a) ^ Fintype.card n := by
  simpa [cube] using (Real.volume_pi_Ico (a := fun _ : n => a) (b := fun _ => b))

omit [Fintype n] in
theorem mem_unit (x : n → ℝ) (z : n → ℤ) :
    x - zv z ∈ cube 0 1 ↔ (fun i => ⌊x i⌋) = z := by
  simp [mem_cube, funext_iff, Int.floor_eq_iff, sub_lt_iff_lt_add', sub_nonneg]

omit [Fintype n] in
theorem pack_unit_cover (x : n → ℝ) : ∃ z, x - zv z ∈ cube 0 1 :=
  ⟨_, (mem_unit ..).mpr rfl⟩

theorem volume_le_of_pack {S : Set (n → ℝ)} (hS : MeasurableSet S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z, x - y = zv z → z = 0) :
    volume S ≤ 1 := by
  let f (z : n → ℤ) := {x | x ∈ S ∧ x - zv z ∈ cube 0 1}
  let g z := (· + zv z) ⁻¹' f z
  have cover : S ⊆ ⋃ z, f z := by
    intro x hx
    obtain ⟨z,hz⟩ := pack_unit_cover x
    exact Set.mem_iUnion.mpr ⟨z, hx,hz⟩
  have disj : Pairwise (Function.onFun Disjoint g) := by
    intro z w ne
    apply Set.disjoint_left.mpr
    intro x hz hw
    have e := h (x + zv z) hz.1 (x + zv w) hw.1 (z-w) (by simp)
    exact ne (sub_eq_zero.mp e)
  have meas (z) : MeasurableSet (g z) :=
    (hS.inter ((measurable_cube ..).preimage (measurable_id.sub_const _))).preimage
      (measurable_id.add_const _)
  calc
    _ ≤ ∑' z, volume (f z) := (measure_mono cover).trans (measure_iUnion_le _)
    _ = ∑' z, volume (g z) := tsum_congr fun z => (measure_preimage_add_right ..).symm
    _ = volume (⋃ z, g z) := (measure_iUnion disj meas).symm
    _ ≤ volume (cube (n := n) 0 1) := measure_mono (Set.iUnion_subset fun z x hx => by
      have h' : (x + zv z) - zv z ∈ cube 0 1 := hx.2
      simpa using h')
    _ = 1 := by simp [volume_cube]
end

def box (g : GL n ℝ) (a b : ℝ) := (g.val *ᵥ ·) ⁻¹' cube a b

theorem measurable_box (g : GL n ℝ) (a b : ℝ) : MeasurableSet (box g a b) :=
  (measurable_cube ..).preimage (by fun_prop)

theorem volume_box (g : GL n ℝ) {a b : ℝ} (h : a ≤ b) :
    volume (box g a b) = ENNReal.ofReal ((b-a)^Fintype.card n / |g.val.det|) := by
  change volume ((toLin' g.val) ⁻¹' cube a b) = _
  rw [← Measure.map_apply _ (measurable_cube ..),
    Real.map_matrix_volume_pi_eq_smul_volume_pi (GeneralLinearGroup.det_ne_zero g),
    Measure.smul_apply, volume_cube, smul_eq_mul, div_eq_mul_inv,
    ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr h) _), ENNReal.ofReal_pow (sub_nonneg.mpr h),
    abs_inv, mul_comm]
  fun_prop

/-- Form represented by a frame. -/
def gram (g : GL n ℝ) : SPD n := (1 : SPD n).pull g

theorem eval_gram (g : GL n ℝ) (x : n → ℝ) :
    (gram g).eval x = (g.val *ᵥ x) ⬝ᵥ (g.val *ᵥ x) := by simp [gram, eval_pull]

theorem mat_gram (g : GL n ℝ) : (gram g).mat = g.valᵀ * g.val := by simp [gram, mat_pull]

theorem det_gram (g : GL n ℝ) : (gram g).mat.det = g.val.det^2 := by
  simp [mat_gram, det_mul, sq]

theorem pull_gram (g k : GL n ℝ) : (gram g).pull k = gram (g*k) := pull_pull ..

theorem inv_gram (g : GL n ℝ) : (gram g)⁻¹ = gram (star g⁻¹) := by
  rw [gram, inv_pull, gram, show (1 : SPD n)⁻¹ = 1 from gl_injective (by simp)]

theorem minkowski [Nonempty n] (p : SPD n) :
    (minSq p / Fintype.card n) ^ Fintype.card n ≤ p.mat.det := by
  obtain ⟨g,(rfl : p = gram g)⟩ := exists_pull_one p
  let c : ℝ := Fintype.card n
  have cp : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  let t := √(minSq (gram g) / c)
  have tp : 0 < t := Real.sqrt_pos.2 (div_pos (minSq_pos _) cp)
  have e : t^2 = minSq (gram g) / c := Real.sq_sqrt (div_pos (minSq_pos _) cp).le
  have v : volume (box g 0 t) ≤ 1 := by
    apply volume_le_of_pack (measurable_box ..)
    intro x hx y hy z h
    by_contra ne
    have lower := minSq_le (gram g) ne
    rw [← h, eval_gram, mulVec_sub] at lower
    apply lower.not_gt
    calc
      _ < ∑ _ : n, t^2 := by
        unfold dotProduct
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro i _
        have X := mem_cube.mp hx i
        have Y := mem_cube.mp hy i
        rw [Pi.sub_apply, ← sq, sq_lt_sq, abs_of_pos tp, abs_lt]
        constructor <;> linarith
      _ = _ := by
        simp [e]; exact mul_div_cancel₀ _ cp.ne'
  rw [volume_box g tp.le, sub_zero, ENNReal.ofReal_le_one,
    div_le_one (abs_pos.mpr (GeneralLinearGroup.det_ne_zero _))] at v
  change (minSq (gram g) / c)^_ ≤ _
  rw [← e, pow_right_comm, det_gram, ← sq_abs g.val.det]
  exact pow_le_pow_left₀ (pow_nonneg tp.le _) v _

theorem minSq_mul_dual [Nonempty n] (p : SPD n) :
    minSq p * minSq p⁻¹ ≤ (Fintype.card n : ℝ)^2 := by
  have c : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := mul_le_mul (minkowski p) (minkowski p⁻¹)
    (pow_nonneg (div_nonneg (minSq_pos _).le c.le) _) p.det_pos.le
  rw [← mul_pow, div_mul_div_comm, ← sq, mat_inv, det_nonsing_inv,
    Ring.inverse_eq_inv, mul_inv_cancel₀ p.det_pos.ne'] at h
  rw [← div_le_one (by positivity)]
  by_contra! gt
  exact (one_lt_pow₀ gt (Fintype.card_pos (α := n)).ne').not_ge h

def ballPts (g : GL n ℝ) (R : ℝ) : Set (n → ℤ) :=
  {z | ‖g.val *ᵥ zv z‖ ≤ R}

theorem finite_ballPts (g : GL n ℝ) (R : ℝ) : (ballPts g R).Finite := by
  refine (finite_z_sublevel (gram g) (Fintype.card n * R^2)).subset ?_
  intro z hz
  change (_ : ℝ) ≤ _
  rw [eval_gram]
  exact (dot_le_sup_sq _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hz _) (Nat.cast_nonneg _))

open Filter in
theorem card_ballPts (g : GL n ℝ) : ∀ᶠ R in atTop,
    (Nat.card (ballPts g R) : ℝ) ≤ (4*R)^Fintype.card n / |g.val.det| := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : n → ℝ) 1).bddAbove_image
    (show ContinuousOn (fun x => ‖g.val *ᵥ x‖) _ by fun_prop)
  filter_upwards [eventually_gt_atTop K, eventually_ge_atTop 0] with R hR hR0
  let := (finite_ballPts g R).fintype
  let f (z : ballPts g R) := (· - zv z.val) ⁻¹' cube 0 1
  have m z : MeasurableSet (f z) := (measurable_cube ..).preimage (by fun_prop)
  have v z : volume (f z) = 1 := by
    unfold f
    simp [sub_eq_add_neg, measure_preimage_add_right, volume_cube]
  have d : Pairwise (Function.onFun Disjoint f) := by
    intro z w ne
    apply Set.disjoint_left.mpr
    intro x hz hw
    exact ne (Subtype.ext (((mem_unit x z.val).mp hz).symm.trans ((mem_unit x w.val).mp hw)))
  have sub : (⋃ z, f z) ⊆ box g (-(2*R)) (2*R) := by
    apply Set.iUnion_subset
    intro z x hx
    have b : ‖g.val *ᵥ (x - zv z.val)‖ ≤ K := by
      apply hK
      refine ⟨_, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have h := mem_cube.mp hx i
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2.le
    have t : ‖g.val *ᵥ x‖ < 2*R := by
      rw [← sub_add_cancel x (zv z.val), mulVec_add, two_mul]
      exact (norm_add_le ..).trans_lt (add_lt_add_of_lt_of_le (b.trans_lt hR) z.property)
    apply mem_cube.mpr
    intro i
    have h := (norm_le_pi_norm _ i).trans_lt t
    rw [Real.norm_eq_abs, abs_lt] at h
    exact ⟨h.1.le, h.2⟩
  have bound := measure_mono (μ := volume) sub
  rw [measure_iUnion d m, tsum_fintype, volume_box g (by linarith),
    show 2*R - -(2*R) = 4*R by ring] at bound
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  simpa [v, Nat.card_eq_fintype_card] using bound

end OAI.NumberTheory.RankCircuits.Frames
end
-- === END OAI.NumberTheory.RankCircuits.Frames.Packing ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Frames.Split ===
section
/-!
# A balanced-rank splitting lemma (toward quasi-polynomial frames)

Choose an integral basis nearly minimizing the determinant of the leading principal block
(Gram determinant of the first sublattice basis). Write the form in upper block coordinates
`(p,q,C)`. A rank-one exchange manipulation bounds
`minSq p⁻¹ * minSq q` away from zero. Via Minkowski, passing to either subproblem `p` or `q`
degrades a minimum bound (primal or dual) by at most a polynomial factor.
-/


namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]


private theorem rank_det (p s : SPD n) (v t : n → ℝ) (k : ℝ)
    (h : ∀ x, s.eval x = p.eval (x + (v ⬝ᵥ x) • t) + (v ⬝ᵥ x)^2 * k) :
    s.mat.det = p.mat.det * ((1 + v ⬝ᵥ t)^2 + p⁻¹.eval v * k) := by
  let a := p.mat *ᵥ t
  let b := p.mat⁻¹ *ᵥ v
  let c := a + (p.eval t + k) • v
  let X : Matrix n (Fin 2) ℝ := Matrix.of fun i => ![t i, b i]
  let Y : Matrix (Fin 2) n ℝ := Matrix.of ![v,c]
  have h0 (i) : (p.mat * X) i 0 = a i := rfl
  have h1 (i) : (p.mat * X) i 1 = v i := by
    change (p.mat *ᵥ p.mat⁻¹ *ᵥ v) i = _
    rw [mulVec_mulVec, mat_mul_inv, one_mulVec]
  have e : s.mat = p.mat * (1 + X * Y) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc]
    ext i j
    rw [entry_eq_eval, h, h, h, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, h0, h1]
    change _ = p.mat i j + (a i * v j + v i * c j)
    simp [eval_add, eval_smul, c, a, dotProduct_add, add_dotProduct, mulVec_smul]
    ring
  rw [e, det_mul, det_one_add_mul_comm]
  congr 1
  rw [det_fin_two]
  simp only [Matrix.add_apply]
  change (1 + v ⬝ᵥ t)*(1 + c ⬝ᵥ b) - (0 + v ⬝ᵥ b)*(0 + c ⬝ᵥ t)
    = (1 + v ⬝ᵥ t)^2 + (v ⬝ᵥ b)*k
  have ab : a ⬝ᵥ b = v ⬝ᵥ t := by
    unfold a b
    rw [dotProduct_comm, dot_swap p, mulVec_mulVec, mat_mul_inv, one_mulVec, dotProduct_comm]
  have at' : a ⬝ᵥ t = p.eval t := dotProduct_comm ..
  simp only [c, add_dotProduct, smul_dotProduct, smul_eq_mul, ab, at']
  ring

omit [DecidableEq n] in
private theorem rank_mulVec {m : Type*} (u : m → ℝ) (v x : n → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  rw [vecMulVec_mulVec]
  ext
  exact mul_comm ..

variable {m : Type*} [Fintype m] [DecidableEq m]

private theorem exchange_det (p : SPD n) (q : SPD m) (C U : Matrix n m ℝ)
    (v : n → ℝ) (y : m → ℝ) :
    ((p.upper q C).pull (upperGL U * lowerGL (vecMulVec y v))).first.mat.det =
      p.mat.det * ((1 + v ⬝ᵥ ((C+U) *ᵥ y))^2 + p⁻¹.eval v * q.eval y) := by
  apply rank_det
  intro x
  rw [eval_first, ← pull_pull, pull_upper_upper, eval_pull]
  simp [val_lowerGL, fromBlocks_mulVec, Function.comp_def, rank_mulVec, eval_upper,
    show (fun _ : m => (0:ℝ)) = 0 from rfl, mulVec_smul, eval_smul]

def SmallFirst (E : SPD (n ⊕ m)) : Prop :=
  ∀ g : GL (n ⊕ m) ℤ, E.first.mat.det ≤ 2 * (E.pull (zg g)).first.mat.det

variable [Nonempty n]

theorem exists_smallFirst (E : SPD (n ⊕ m)) :
    ∃ g : GL (n ⊕ m) ℤ, SmallFirst (E.pull (zg g)) := by
  let f := fun g : GL (n ⊕ m) ℤ => (E.pull (zg g)).first.mat.det
  let b := (minSq E / Fintype.card n) ^ Fintype.card n
  have cp : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have pos := div_pos (minSq_pos E) cp
  have bound (g) : b ≤ f g := by
    apply le_trans _ (minkowski _)
    refine pow_le_pow_left₀ pos.le (div_le_div_of_nonneg_right ?_ cp.le) _
    exact le_trans (minSq_pull_zg E g).symm.le (minSq_le_first _)
  have infpos : 0 < ⨅ g, f g := (pow_pos pos _).trans_le (le_ciInf bound)
  obtain ⟨g,h⟩ := exists_lt_of_ciInf_lt (show (⨅ g, f g) < 2 * ⨅ g, f g by linarith)
  refine ⟨g, fun k => h.le.trans ?_⟩
  rw [pull_pull, ← map_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact ciInf_le (f := f) ⟨b, Set.forall_mem_range.mpr bound⟩ _

variable [Nonempty m]

theorem exchange (p : SPD n) (q : SPD m) (C : Matrix n m ℝ)
    (h : SmallFirst (p.upper q C)) : 1 ≤ 4 * (minSq p⁻¹ * minSq q) := by
  obtain ⟨v,⟨u,hu⟩,hv⟩ := exists_prim_min p⁻¹
  obtain ⟨y,⟨w,hw⟩,hy⟩ := exists_prim_min q
  let x := 1 + zv v ⬝ᵥ (C *ᵥ zv y)
  let U := vecMulVec ((-round x) • u) w
  have k := h (upperGL U * lowerGL (vecMulVec y v))
  rw [first_upper, map_mul, zg_upperGL, zg_lowerGL, zm_vecMulVec y v,
    exchange_det, hv, hy] at k
  have e : 1 + zv v ⬝ᵥ ((C + zm U) *ᵥ zv y) = x - round x := by
    unfold U
    rw [add_mulVec, dotProduct_add, zm_vecMulVec, rank_mulVec, dot_zv,
      dotProduct_comm w y, hw, Int.cast_one, one_smul, zv_zsmul, dotProduct_smul,
      dot_zv, hu, Int.cast_one, smul_eq_mul, mul_one, Int.cast_neg]
    simp [x, sub_eq_add_neg, add_assoc]
  rw [e, mul_left_comm] at k
  have k' := (le_of_mul_le_mul_left (le_trans (mul_one _).le k) p.det_pos)
  have sq : (x - round x)^2 ≤ (1/2 : ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round x) _
  linarith

theorem minSq_upper_bounds (p : SPD n) (q : SPD m) (C : Matrix n m ℝ)
    (h : SmallFirst (p.upper q C)) :
    minSq (p.upper q C) ≤ minSq p ∧
    minSq ((p.upper q C)⁻¹) ≤ minSq q⁻¹ ∧
    minSq (p.upper q C) ≤ 4 * (Fintype.card n : ℝ)^2 * minSq q ∧
    minSq ((p.upper q C)⁻¹) ≤ 4 * (Fintype.card m : ℝ)^2 * minSq p⁻¹ := by
  have e := minSq_le_first (p.upper q C)
  have f := minSq_le_second ((p.upper q C)⁻¹)
  rw [first_upper] at e
  rw [second_upper_inv] at f
  refine ⟨e, f, e.trans ?_, f.trans ?_⟩
  · have a := mul_le_mul_of_nonneg_left (exchange p q C h) (minSq_pos p).le
    have b := mul_le_mul_of_nonneg_right (minSq_mul_dual p) (minSq_pos q).le
    linear_combination a + 4*b
  · have a := mul_le_mul_of_nonneg_left (exchange p q C h) (minSq_pos q⁻¹).le
    have b := mul_le_mul_of_nonneg_right (minSq_mul_dual q) (minSq_pos p⁻¹).le
    linear_combination a + 4*b

end OAI.NumberTheory.RankCircuits.Frames
end
-- === END OAI.NumberTheory.RankCircuits.Frames.Split ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Frames.Basis ===
section
namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius

theorem trace_gram (g : GL n ℝ) : (gram g).mat.trace = ‖g.val‖^2 := by
  rw [mat_gram, trace_mul_comm, frob_sq_trace]

theorem trace_inv_gram (g : GL n ℝ) : (gram g)⁻¹.mat.trace = ‖g⁻¹.val‖^2 := by
  rw [inv_gram, trace_gram, val_star, frobenius_norm_transpose]

theorem trace_pull_le (p : SPD n) (h : GL n ℝ) :
    (p.pull h).mat.trace ≤ p.mat.trace * ‖h.val‖^2 := by
  obtain ⟨g,(rfl : p = gram g)⟩ := exists_pull_one p
  rw [pull_gram, trace_gram, trace_gram, Units.val_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul ..) _

omit [DecidableEq n] in
theorem trace_nonneg (p : SPD n) : 0 ≤ p.mat.trace :=
  p.posDef.posSemidef.trace_nonneg

private def Good (n : Type*) [Fintype n] [DecidableEq n] (B : ℝ) : Prop :=
  ∀ E : SPD n, ∃ k, minSq E⁻¹ * (E.pull (zg k)).mat.trace ≤ B ∧
    minSq E * (E.pull (zg k))⁻¹.mat.trace ≤ B

theorem frob_sq_le_of_entry (A : Matrix n n ℝ) (h : ∀ i j, |A i j| ≤ 1) :
    ‖A‖^2 ≤ (Fintype.card n : ℝ)^2 := by
  rw [frob_sq]
  calc
    _ ≤ ∑ _ : n, ∑ _ : n, (1:ℝ)^2 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
    _ = _ := by simp [sq]

variable {m : Type*} [Fintype m] [DecidableEq m]

private theorem upper_bounds {D : ℝ} (hD : (Fintype.card (n ⊕ m) : ℝ) ≤ D)
    (p : SPD n) (q : SPD m) (C : Matrix n m ℝ) (hC : ∀ i j, |C i j| ≤ 1) :
    (p.upper q C).mat.trace ≤ (p.mat.trace + q.mat.trace) * D^2 ∧
    (p.upper q C)⁻¹.mat.trace ≤ (p⁻¹.mat.trace + q⁻¹.mat.trace) * D^2 := by
  have f (C : Matrix n m ℝ) (h : ∀ i j, |C i j| ≤ 1) : ‖(upperGL C).val‖^2 ≤ D^2 := by
    apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) hD _)
    rw [val_upperGL]
    apply frob_sq_le_of_entry
    rintro (i|i) (j|j) <;> simp [h, Matrix.one_apply] <;> split <;> simp
  have t (p : SPD n) (q : SPD m) : p.mat.trace + q.mat.trace = (p.block q).mat.trace := by
    simp [mat_block, trace]
  rw [upper, inv_pull, inv_block, inv_upperGL, t, t]
  constructor
  · exact (trace_pull_le ..).trans (mul_le_mul_of_nonneg_left (f C hC) (trace_nonneg _))
  · apply (trace_pull_le ..).trans
    apply mul_le_mul_of_nonneg_left _ (trace_nonneg _)
    rw [val_star, frobenius_norm_transpose]
    exact f _ (by simpa)

private theorem combine {D B x r s u v t : ℝ} (hx : 0 ≤ x)
    (ha : x ≤ 4 * D^2 * r) (hb : x ≤ 4 * D^2 * s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : r*u ≤ B) (k : s*v ≤ B)
    (ht : t ≤ (u+v)*D^2) :
    x*t ≤ (8 * D^4)*B := by
  have a := mul_le_mul_of_nonneg_right ha hu
  have b := mul_le_mul_of_nonneg_right hb hv
  have c := add_le_add h k
  calc
    _ ≤ x*((u+v)*D^2) := mul_le_mul_of_nonneg_left ht hx
    _ ≤ _ := by
      have d := mul_le_mul_of_nonneg_right (add_le_add a b) (sq_nonneg D)
      have e := mul_le_mul_of_nonneg_right c (show 0 ≤ D^4 by positivity)
      linear_combination d + 4*e

variable [Nonempty n] [Nonempty m]

private theorem good_sum {D B : ℝ} (h1 : 1 ≤ D) (hD : (Fintype.card (n ⊕ m) : ℝ) ≤ D)
    (hn : Good n B) (hm : Good m B) :
    Good (n ⊕ m) ((8 * D^4)*B) := by
  intro E
  obtain ⟨l,hl⟩ := exists_smallFirst E
  obtain ⟨p,q,C,he⟩ := exists_upper (E.pull (zg l))
  rw [he] at hl
  obtain ⟨hpa,hqa,hqb,hpb⟩ := minSq_upper_bounds p q C hl
  obtain ⟨a,ap,ap'⟩ := hn p
  obtain ⟨b,bq,bq'⟩ := hm q
  let F := (zg a)⁻¹.val * C * (zg b).val
  let Z := Matrix.of fun i j => -round (F i j)
  have small (i) (j) : |(F+zm Z) i j| ≤ 1 := by
    simp [Z, ← sub_eq_add_neg]
    exact (abs_sub_round _).trans (by norm_num)
  obtain ⟨t,u⟩ := upper_bounds hD (p.pull (zg a)) (q.pull (zg b)) _ small
  refine ⟨l * glBlock a b * upperGL Z, ?_⟩
  rw [← minSq_inv_pull_zg E l, ← minSq_pull_zg E l, map_mul, map_mul, ← pull_pull, ← pull_pull,
    he, zg_glBlock, zg_upperGL, pull_upper_block, pull_upper_upper]
  rw [Fintype.card_sum, Nat.cast_add] at hD
  have dn := le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hD
  have dm := le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hD
  have one : 1 ≤ 4 * D^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h1)
  constructor
  · refine combine (minSq_pos _).le (hpb.trans ?_) (hqa.trans ?_)
      (trace_nonneg _) (trace_nonneg _) ap bq t
    · apply mul_le_mul_of_nonneg_right _ (minSq_pos _).le
      gcongr
    · exact le_mul_of_one_le_left (minSq_pos _).le one
  · refine combine (minSq_pos _).le (hpa.trans ?_) (hqb.trans ?_)
      (trace_nonneg _) (trace_nonneg _) ap' bq' u
    · exact le_mul_of_one_le_left (minSq_pos _).le one
    · apply mul_le_mul_of_nonneg_right _ (minSq_pos _).le
      gcongr

omit [Nonempty n] [Nonempty m] [DecidableEq n] [DecidableEq m] in
theorem trace_reIdx (p : SPD n) (e : n ≃ m) :
    (p.reIdx e).mat.trace = p.mat.trace := by
  simp only [trace, diag_apply, mat_reIdx, submatrix_apply]
  rw [← e.sum_comp]; simp

private theorem good_equiv (e : n ≃ m) {B : ℝ} (h : Good m B) : Good n B := by
  intro p
  obtain ⟨k,hk⟩ := h (p.reIdx e)
  obtain ⟨j,rfl⟩ := (glReindex e).surjective k
  use j
  simpa only [zg_glReindex, ← reIdx_pull, inv_reIdx, minSq_reIdx, trace_reIdx] using hk

omit [Nonempty n] in
private theorem good_unique [Unique n] {B : ℝ} (hb : 1 ≤ B) : Good n B := by
  have bound (p : SPD n) : minSq p⁻¹ * p.mat.trace ≤ B := by
    have k := minSq_le p⁻¹ (x := 1) one_ne_zero
    have e : p⁻¹.mat default default * p.mat default default = 1 := by
      have h : p⁻¹.mat * p.mat = 1 := p.inv_mul_mat
      simpa [Matrix.mul_apply] using congr($h default default)
    calc
      _ ≤ p⁻¹.eval (zv 1) * p.mat.trace := mul_le_mul_of_nonneg_right k (trace_nonneg _)
      _ = 1 := by simpa [trace, eval, dotProduct, mulVec] using e
      _ ≤ _ := hb
  intro p
  use 1
  rw [map_one, pull_one]
  exact ⟨bound p, by simpa using bound p⁻¹⟩

private theorem good_fin (D : ℝ) (hd : 1 ≤ D) (k N : ℕ) (hN : 0 < N)
    (hk : N ≤ 2^k) (hD : (N : ℝ) ≤ D) :
    Good (Fin N) ((8 * D^4)^k) := by
  induction k generalizing N with
  | zero =>
    have e : N = 1 := by rw [pow_zero] at hk; omega
    subst N
    exact good_unique (by simp)
  | succ k ih =>
    by_cases e : N = 1
    · subst N
      exact good_unique (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd)))
    let a := N / 2
    let b := (N+1) / 2
    have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    have : Nonempty (Fin a) := ⟨⟨0,by omega⟩⟩
    have : Nonempty (Fin b) := ⟨⟨0,by omega⟩⟩
    have size : Fintype.card (Fin a ⊕ Fin b) = N := by simp; omega
    rw [pow_succ] at hk
    apply good_equiv (Fintype.equivFinOfCardEq size).symm
    rw [pow_succ']
    exact good_sum hd (by rw [size]; exact hD)
      (ih a (by omega) (by omega) (le_trans (Nat.cast_le.mpr (by omega)) hD))
      (ih b (by omega) (by omega) (le_trans (Nat.cast_le.mpr (by omega)) hD))

def basisFactor (d : ℕ) : ℝ := (8 * (d:ℝ)^4)^Nat.clog 2 d

theorem one_le_basisFactor {d : ℕ} (hd : 0 < d) : 1 ≤ basisFactor d :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by exact_mod_cast hd)))

theorem basis_spd (p : SPD n) :
    ∃ k, minSq p⁻¹ * (p.pull (zg k)).mat.trace ≤ basisFactor (Fintype.card n) ∧
         minSq p * (p.pull (zg k))⁻¹.mat.trace ≤ basisFactor (Fintype.card n) := by
  have c : 0 < Fintype.card n := Fintype.card_pos
  exact good_equiv (Fintype.equivFin n)
    (good_fin _ (by exact_mod_cast c) _ _ c (Nat.le_pow_clog (by decide) _) le_rfl) p

/-- A unimodular basis change making the sum of squared lengths of the basis vectors
times the squared dual minimum at most `basisFactor n`, and likewise with roles reversed. -/
theorem basis (g : GL n ℝ) :
    ∃ k : GL n ℤ,
      minSq (gram (star g⁻¹)) * ‖(g * zg k).val‖^2 ≤ basisFactor (Fintype.card n) ∧
      minSq (gram g) * ‖(g * zg k)⁻¹.val‖^2 ≤ basisFactor (Fintype.card n) := by
  obtain ⟨k,h,h'⟩ := basis_spd (gram g)
  rw [pull_gram, inv_gram, trace_gram] at h
  rw [pull_gram, trace_inv_gram] at h'
  exact ⟨k,h,h'⟩

end OAI.NumberTheory.RankCircuits.Frames
end
-- === END OAI.NumberTheory.RankCircuits.Frames.Basis ===

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo
