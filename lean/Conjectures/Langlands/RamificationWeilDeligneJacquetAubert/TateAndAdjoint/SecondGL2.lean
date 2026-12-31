
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Principal congruence subgroups and the two root groups of GL₂

The integral factorization uses both pivots. Passing through a ring map to the
fraction field, the torus contracts each root group in the appropriate direction.
-/

noncomputable section
namespace LanglandsAutomorphic.TateAndAdjoint.RankTwo
open Matrix

abbrev GL₂ (R : Type*) [CommRing R] := GL (Fin 2) R

variable {R K : Type*} [CommRing R] [Field K]

def up (x : R) : GL₂ R :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

def down (x : R) : GL₂ R :=
  ⟨!![1, 0; x, 1], !![1, 0; -x, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

def diag (u v : Rˣ) : GL₂ R :=
  ⟨!![(u : R), 0; 0, v], !![(u⁻¹ : Rˣ).val, 0; 0, (v⁻¹ : Rˣ).val],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

def level (π : R) (n : ℕ) : Subgroup (GL₂ R) :=
  (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk (Ideal.span {π^n}))).ker

theorem mem_level {π : R} {n : ℕ} {g : GL₂ R} :
    g ∈ level π n ↔ π^n ∣ g.val 0 0 - 1 ∧ π^n ∣ g.val 0 1 ∧
      π^n ∣ g.val 1 0 ∧ π^n ∣ g.val 1 1 - 1 := by
  let f := Ideal.Quotient.mk (Ideal.span {π^n})
  have e : g ∈ level π n ↔ (∀ i j, f (g.val i j) = if i = j then 1 else 0) := by
    rw [level, MonoidHom.mem_ker]
    constructor
    · intro h i j
      rw [← Matrix.one_apply]
      exact congrArg (fun a : GL₂ (R ⧸ Ideal.span {π^n}) => a.val i j) h
    · exact fun h => GeneralLinearGroup.ext (fun i j => h i j)
  have ef : ∀ x, f x = 1 ↔ π^n ∣ x - 1 := fun x => by
    rw [← map_one f, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have ez : ∀ x, f x = 0 ↔ π^n ∣ x := fun x =>
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  rw [e]
  constructor
  · intro h
    exact ⟨(ef _).mp (h 0 0), (ez _).mp (h 0 1), (ez _).mp (h 1 0), (ef _).mp (h 1 1)⟩
  · rintro ⟨a,b,c,d⟩ i j
    fin_cases i <;> fin_cases j
    exacts [(ef _).mpr a, (ez _).mpr b, (ez _).mpr c, (ef _).mpr d]

theorem up_mem {π x : R} {n : ℕ} (h : π^n ∣ x) : up x ∈ level π n := by
  simp [mem_level, up, h]

theorem down_mem {π x : R} {n : ℕ} (h : π^n ∣ x) : down x ∈ level π n := by
  simp [mem_level, down, h]

def Diagonal (g : GL₂ R) : Prop := g.val 0 1 = 0 ∧ g.val 1 0 = 0

theorem pivot [IsLocalRing R] {π x : R} (hp : ¬ IsUnit π) {n : ℕ} (hn : 0 < n)
    (h : π^n ∣ x - 1) : IsUnit x := by
  refine (IsLocalRing.isUnit_or_isUnit_of_add_one (show x + (1-x) = 1 by ring)).resolve_right ?_
  exact fun he => hp (isUnit_of_dvd_unit ((dvd_pow_self π hn.ne').trans (dvd_sub_comm.mp h)) he)

theorem iwahori [IsLocalRing R] {π : R} (hp : ¬ IsUnit π) {n : ℕ} (hn : 0 < n)
    {g : GL₂ R} (h : g ∈ level π n) :
    ∃ x y : R, π^n ∣ x ∧ π^n ∣ y ∧ ∃ d ∈ level π n, Diagonal d ∧ g = down x * d * up y := by
  obtain ⟨ha,hb,hc,_⟩ := mem_level.mp h
  let u := (pivot hp hn ha).unit
  have hu : g.val 0 0 * (u⁻¹ : Rˣ).val = 1 := u.mul_inv
  let x := g.val 1 0 * (u⁻¹ : Rˣ).val
  let y := (u⁻¹ : Rˣ).val * g.val 0 1
  have hx : π^n ∣ x := dvd_mul_of_dvd_left hc _
  have hy : π^n ∣ y := dvd_mul_of_dvd_right hb _
  let d := (down x)⁻¹ * g * (up y)⁻¹
  have hd := (level π n).mul_mem ((level π n).mul_mem ((level π n).inv_mem (down_mem hx)) h)
    ((level π n).inv_mem (up_mem hy))
  refine ⟨x,y,hx,hy,d,hd,?_,by simp [d, mul_assoc]⟩
  constructor
  · simp [d, up, down, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, y, ← mul_assoc, hu]
  · have e : x * g.val 0 0 = g.val 1 0 := by
      rw [show x = _ from rfl, mul_assoc, mul_comm _ (g.val 0 0), hu, mul_one]
    simp [d, up, down, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, e]

theorem iwahoriOpposite [IsLocalRing R] {π : R} (hp : ¬ IsUnit π) {n : ℕ} (hn : 0 < n)
    {g : GL₂ R} (h : g ∈ level π n) :
    ∃ x y : R, π^n ∣ x ∧ π^n ∣ y ∧ ∃ d ∈ level π n, Diagonal d ∧ g = up x * d * down y := by
  obtain ⟨_,hb,hc,hd⟩ := mem_level.mp h
  let u := (pivot hp hn hd).unit
  have hu : g.val 1 1 * (u⁻¹ : Rˣ).val = 1 := u.mul_inv
  let x := g.val 0 1 * (u⁻¹ : Rˣ).val
  let y := (u⁻¹ : Rˣ).val * g.val 1 0
  have hx : π^n ∣ x := dvd_mul_of_dvd_left hb _
  have hy : π^n ∣ y := dvd_mul_of_dvd_right hc _
  let d := (up x)⁻¹ * g * (down y)⁻¹
  have hk := (level π n).mul_mem ((level π n).mul_mem ((level π n).inv_mem (up_mem hx)) h)
    ((level π n).inv_mem (down_mem hy))
  refine ⟨x,y,hx,hy,d,hk,?_,by simp [d, mul_assoc]⟩
  constructor
  · have e : x * g.val 1 1 = g.val 0 1 := by
      dsimp only [x]
      rw [mul_assoc, mul_comm _ (g.val 1 1), hu, mul_one]
    simp [d, up, down, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, e]
  · simp [d, up, down, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, y, ← mul_assoc, hu]

theorem up_diag (u v : Rˣ) (x : R) :
    diag u v * up x = up (u.val * x * (v⁻¹ : Rˣ).val) * diag u v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, up, mul_assoc]

theorem down_diag (u v : Rˣ) (x : R) :
    diag u v * down x = down (v.val * x * (u⁻¹ : Rˣ).val) * diag u v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, down, mul_assoc]

def a (z : Kˣ) := diag z 1

theorem a_up (z : Kˣ) (x : K) : a z * up x = up (z.val * x) * a z := by
  simpa only [a, inv_one, Units.val_one, mul_one] using up_diag z 1 x

theorem down_a (z : Kˣ) (x : K) : down x * a z = a z * down (z.val * x) := by
  rw [a, down_diag, Units.val_one, one_mul, mul_comm z.val, mul_assoc, Units.mul_inv, mul_one]

theorem pow_up (z : Kˣ) (x : K) (k : ℕ) : a z ^ k * up x = up (z.val^k * x) * a z ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', mul_assoc, ih, ← mul_assoc, a_up, mul_assoc,
      mul_assoc]

theorem down_pow (z : Kˣ) (x : K) (k : ℕ) :
    down x * a z ^ k = a z ^ k * down (z.val^k * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ', ← mul_assoc, ih, mul_assoc, down_a, ← mul_assoc, mul_assoc z.val]

theorem inv_down (z : Kˣ) (x : K) (k : ℕ) :
    (a z)⁻¹ ^ k * down x = down (z.val^k * x) * (a z)⁻¹ ^ k := by
  rw [inv_pow, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← down_pow, mul_inv_cancel_right]

theorem up_inv (z : Kˣ) (x : K) (k : ℕ) :
    up x * (a z)⁻¹ ^ k = (a z)⁻¹ ^ k * up (z.val^k * x) := by
  rw [inv_pow, mul_inv_eq_iff_eq_mul, mul_assoc, ← pow_up, inv_mul_cancel_left]

theorem map_up (f : R →+* K) (x : R) :
    GeneralLinearGroup.map f (up x) = up (f x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map_apply, up]

theorem map_down (f : R →+* K) (x : R) :
    GeneralLinearGroup.map f (down x) = down (f x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map_apply, down]

theorem diag_comm (f : R →+* K) (z : Kˣ) {d : GL₂ R} (h : Diagonal d) :
    Commute (GeneralLinearGroup.map f d) (a z) := by
  change GeneralLinearGroup.map f d * a z = a z * GeneralLinearGroup.map f d
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, diag, Matrix.mul_apply,
    Fin.sum_univ_two, h.1, h.2, mul_comm]

/-- Denominator clearing with the chosen uniformizer. -/
structure Chart (R K : Type*) [CommRing R] [Field K] where
  f : R →+* K
  π : R
  nonunit : ¬ IsUnit π
  nz : f π ≠ 0
  clear : ∀ x : K, ∃ m : ℕ, ∃ r : R, f π ^ m * x = f r

namespace Chart
variable (C : Chart R K)

def z := Units.mk0 _ C.nz

def group (n : ℕ) : Subgroup (GL₂ K) := (level C.π n).map (GeneralLinearGroup.map C.f)

theorem up_group {n : ℕ} {x : R} (h : C.π^n ∣ x) : up (C.f x) ∈ C.group n :=
  ⟨up x, up_mem h, map_up C.f x⟩

theorem down_group {n : ℕ} {x : R} (h : C.π^n ∣ x) : down (C.f x) ∈ C.group n :=
  ⟨down x, down_mem h, map_down C.f x⟩

theorem clear_level (x : K) (n : ℕ) :
    ∃ d : ℕ, ∀ k ≥ d, ∃ y : R, C.π^n ∣ y ∧ C.z.val^k * x = C.f y := by
  obtain ⟨m, r, hr⟩ := C.clear x
  refine ⟨m+n, fun k hk => ⟨C.π^(k-m) * r, dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _, ?_⟩⟩
  change C.f C.π ^ k * x = _
  rw [map_mul, map_pow, ← hr, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

/-- Both strict contraction statements, with the full principal congruence group as target. -/
theorem contraction (x : K) (n : ℕ) :
    ∃ d : ℕ, ∀ k ≥ d,
      a C.z ^ k * up x * (a C.z ^ k)⁻¹ ∈ C.group n ∧
      (a C.z)⁻¹ ^ k * down x * ((a C.z)⁻¹ ^ k)⁻¹ ∈ C.group n := by
  obtain ⟨d, hd⟩ := C.clear_level x n
  refine ⟨d, fun k hk => ?_⟩
  obtain ⟨y, hy, he⟩ := hd k hk
  rw [pow_up, inv_down, mul_inv_cancel_right, mul_inv_cancel_right, he]
  exact ⟨C.up_group hy, C.down_group hy⟩

theorem factor [IsLocalRing R] {n : ℕ} (hn : 0 < n) (k : ℕ) {g : GL₂ K} (h : g ∈ C.group n) :
    ∃ x : R, C.π^n ∣ x ∧ ∃ b ∈ C.group n, g * a C.z ^ k = up (C.f x) * a C.z ^ k * b := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨x,y,hx,hy,d,hd,e,rfl⟩ := iwahoriOpposite C.nonunit hn hg
  have em : GeneralLinearGroup.map C.f d ∈ C.group n := ⟨d,hd,rfl⟩
  refine ⟨x, hx, _, (C.group n).mul_mem em (C.down_group (dvd_mul_of_dvd_right hy (C.π^k))), ?_⟩
  rw [map_mul, map_mul, map_up, map_down, mul_assoc, down_pow, ← mul_assoc,
    mul_assoc (up _), (diag_comm C.f C.z e).pow_right k |>.eq,
    ← mul_assoc (up _), mul_assoc, map_mul, map_pow]
  rfl

theorem factorOpposite [IsLocalRing R] {n : ℕ} (hn : 0 < n) (k : ℕ)
    {g : GL₂ K} (h : g ∈ C.group n) :
    ∃ x : R, C.π^n ∣ x ∧ ∃ b ∈ C.group n,
      g * (a C.z)⁻¹ ^ k = down (C.f x) * (a C.z)⁻¹ ^ k * b := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨x,y,hx,hy,d,hd,e,rfl⟩ := iwahori C.nonunit hn hg
  have em : GeneralLinearGroup.map C.f d ∈ C.group n := ⟨d,hd,rfl⟩
  refine ⟨x, hx, _, (C.group n).mul_mem em (C.up_group (dvd_mul_of_dvd_right hy (C.π^k))), ?_⟩
  rw [map_mul, map_mul, map_down, map_up, mul_assoc, up_inv, ← mul_assoc,
    mul_assoc (down _), (diag_comm C.f C.z e).inv_right.pow_right k |>.eq,
    ← mul_assoc (down _), mul_assoc, map_mul, map_pow]
  rfl

end Chart
end LanglandsAutomorphic.TateAndAdjoint.RankTwo
