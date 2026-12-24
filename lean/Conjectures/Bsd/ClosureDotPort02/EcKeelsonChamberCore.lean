import Conjectures.Bsd.ClosureDotPort02.SPDBinary

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   SPD/Chamber 88738cfda213c2315dcdf60d29aa54ac79edaa9a and the ordinary theta definition in SPD/HChamber
   b475b1779eeaccf5dbac2f222aca421036e6d4b2.
   This is the actual chamber and panel carrier, with its squared forms,
   chords, coordinate maps and standalone price. -/

noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Real (exp)

structure Chamber (n : Type*) where
  row : SPD (Fin 2)
  c : SPD n

structure Panel (n : Type*) where
  a : ℝ
  b : ℝ
  c : SPD n

namespace Chamber

variable {n : Type*}
theorem eq_of_parts {p q : Chamber n} (hr : p.row = q.row) (hc : p.c = q.c) : p = q := by
  cases p with
  | mk r c =>
    cases q with
    | mk s d =>
      change r = s at hr
      change c = d at hc
      cases hr
      cases hc
      rfl

variable [Fintype n] [DecidableEq n]
variable (p q : Chamber n)

instance : Zero (Chamber n) := ⟨1, 1⟩
omit [Fintype n] in
@[simp] theorem row_zero : (0 : Chamber n).row = 1 := rfl
omit [Fintype n] in
@[simp] theorem c_zero : (0 : Chamber n).c = 1 := rfl

def dsq : ℝ := p.row.dsq q.row + p.c.dsq q.c / 2

def chord (t : ℝ) : Chamber n := ⟨p.row.chord q.row t, p.c.chord q.c t⟩

@[simp] theorem dsq_self : p.dsq p = 0 := by simp [dsq]

theorem dsq_nonneg : 0 ≤ p.dsq q := add_nonneg (SPD.dsq_nonneg ..)
  (div_nonneg (SPD.dsq_nonneg ..) (by norm_num))

theorem row_chord (t : ℝ) : (p.chord q t).row = p.row.chord q.row t := rfl
theorem c_chord (t : ℝ) : (p.chord q t).c = p.c.chord q.c t := rfl

@[simp] theorem chord_zero : p.chord q 0 = p := by simp [chord]
@[simp] theorem chord_one : p.chord q 1 = q := by simp [chord]
@[simp] theorem chord_self (t : ℝ) : p.chord p t = p := by simp [chord]

theorem chord_chord (s t u : ℝ) :
    (p.chord q s).chord (p.chord q t) u = p.chord q ((1-u)*s+u*t) := by
  simp [chord, SPD.chord_chord]

theorem chord_comm (t : ℝ) : p.chord q t = q.chord p (1-t) :=
  Chamber.eq_of_parts (SPD.chord_comm ..) (SPD.chord_comm ..)

theorem dsq_chord (s t : ℝ) :
    (p.chord q s).dsq (p.chord q t) = (t-s)^2 * p.dsq q := by
  simp only [dsq, chord, SPD.dsq_chord]; ring

@[simp] theorem dsq_eq_zero : p.dsq q = 0 ↔ p = q := by
  constructor
  · intro h
    rw [dsq] at h
    have hr : p.row.dsq q.row = 0 := by
      linarith [SPD.dsq_nonneg p.row q.row,SPD.dsq_nonneg p.c q.c]
    have hc : p.c.dsq q.c = 0 := by
      linarith [SPD.dsq_nonneg p.row q.row,SPD.dsq_nonneg p.c q.c]
    exact eq_of_parts ((SPD.dsq_eq_zero p.row q.row).mp hr) ((SPD.dsq_eq_zero p.c q.c).mp hc)
  · rintro rfl
    exact p.dsq_self

theorem dsq_comm : p.dsq q = q.dsq p := by
  simp only [dsq,SPD.dsq_comm p.row q.row,SPD.dsq_comm p.c q.c]

theorem dsq_chord_right (t : ℝ) : p.dsq (p.chord q t) = t^2 * p.dsq q := by
  simpa using p.dsq_chord q 0 t

def panel : Panel n := ⟨p.row.logH, p.row.logV, p.c⟩

omit [Fintype n] [DecidableEq n] in
def theta : ℝ := p.row.theta

end Chamber

namespace Panel

variable {n : Type*} [Fintype n] [DecidableEq n]
variable (p q : Panel n)

section
omit [Fintype n]
instance : Zero (Panel n) := ⟨0,0,1⟩
@[simp] theorem a_zero : (0 : Panel n).a = 0 := rfl
@[simp] theorem b_zero : (0 : Panel n).b = 0 := rfl
@[simp] theorem c_zero : (0 : Panel n).c = 1 := rfl
end

def dsq : ℝ := (q.a-p.a)^2 + (q.b-p.b)^2 + p.c.dsq q.c / 2
def chord (t : ℝ) : Panel n :=
  ⟨(1-t)*p.a+t*q.a, (1-t)*p.b+t*q.b, p.c.chord q.c t⟩

section
omit [Fintype n] [DecidableEq n]

def chamber (θ : ℝ) : Chamber n := ⟨SPD.hv p.a p.b θ, p.c⟩

@[simp] theorem panel_chamber (θ : ℝ) : (p.chamber θ).panel = p := by
  simp [chamber, Chamber.panel]

theorem chamber_panel (x : Chamber n) : x.panel.chamber x.row.theta = x := by
  simp [chamber, Chamber.panel, SPD.hv_coords]

@[simp] theorem theta_chamber (θ : ℝ) : (p.chamber θ).row.theta = θ := SPD.theta_hv ..

theorem chamber_injective (θ : ℝ) : Function.Injective fun p : Panel n => p.chamber θ :=
  (Function.LeftInverse.injective (g := Chamber.panel) (fun _ => panel_chamber ..))
end

omit [Fintype n] in
@[simp] theorem chamber_origin : (0 : Panel n).chamber 0 = 0 :=
  Chamber.eq_of_parts SPD.hv_origin rfl

theorem dsq_chamber (θ : ℝ) : (p.chamber θ).dsq (q.chamber θ) = p.dsq q := by
  simp [dsq, Chamber.dsq, chamber, SPD.dsq_hv]

theorem chamber_chord (t θ : ℝ) :
    (p.chord q t).chamber θ = (p.chamber θ).chord (q.chamber θ) t := by
  simp [chord, chamber, Chamber.chord, SPD.chord_hv]

theorem dsq_panel (x y : Chamber n) : x.panel.dsq y.panel ≤ x.dsq y := by
  exact add_le_add (SPD.coord_le_dsq ..) le_rfl

@[simp] theorem dsq_self : p.dsq p = 0 := by simp [dsq]

theorem dsq_nonneg : 0 ≤ p.dsq q := by
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (div_nonneg (SPD.dsq_nonneg p.c q.c) (by norm_num))

theorem dsq_chord (s t : ℝ) :
    (p.chord q s).dsq (p.chord q t) = (t-s)^2 * p.dsq q := by
  rw [← dsq_chamber _ _ 0, chamber_chord, chamber_chord, Chamber.dsq_chord, dsq_chamber]

@[simp] theorem chord_zero : p.chord q 0 = p := by simp [chord]
@[simp] theorem chord_one : p.chord q 1 = q := by simp [chord]
@[simp] theorem chord_self (t : ℝ) : p.chord p t = p := by
  apply chamber_injective 0; simp [chamber_chord]

theorem chord_chord (s t u : ℝ) :
    (p.chord q s).chord (p.chord q t) u = p.chord q ((1-u)*s+u*t) := by
  apply chamber_injective 0; simp [chamber_chord, Chamber.chord_chord]

theorem chord_comm (t : ℝ) : p.chord q t = q.chord p (1-t) := by
  apply chamber_injective 0
  dsimp only
  rw [chamber_chord, chamber_chord, Chamber.chord_comm]

@[simp] theorem dsq_eq_zero : p.dsq q = 0 ↔ p = q := by
  rw [← dsq_chamber p q 0, Chamber.dsq_eq_zero]
  exact (chamber_injective (n := n) 0).eq_iff

theorem dsq_comm : p.dsq q = q.dsq p := by
  rw [← dsq_chamber p q 0,Chamber.dsq_comm,dsq_chamber]

theorem dsq_chord_right (t : ℝ) : p.dsq (p.chord q t) = t^2 * p.dsq q := by
  simpa using p.dsq_chord q 0 t

/-- Interchange clocks. -/
def swap : Panel n := ⟨p.b, p.a, p.c⟩

omit [Fintype n] [DecidableEq n] in
@[simp] theorem swap_swap : p.swap.swap = p := rfl

omit [Fintype n] in
@[simp] theorem swap_zero : (0 : Panel n).swap = 0 := rfl

theorem swap_chord (t : ℝ) : (p.chord q t).swap = p.swap.chord q.swap t := rfl

theorem dsq_swap : p.swap.dsq q.swap = p.dsq q := by simp [swap, dsq, add_comm]

def price (x : n → ℝ) : ℝ := exp p.b * p.c.eval x

section
omit [DecidableEq n]

theorem price_nonneg (x : n → ℝ) : 0 ≤ p.price x :=
  mul_nonneg (Real.exp_pos _).le (p.c.eval_nonneg _)

theorem price_pos {x : n → ℝ} (hx : x ≠ 0) : 0 < p.price x :=
  mul_pos (Real.exp_pos _) (p.c.eval_pos hx)

@[simp] theorem price_zero : p.price 0 = 0 := by simp [price]

theorem price_smul (x : n → ℝ) (t : ℝ) :
    p.price (t • x) = t^2 * p.price x := by simp [price, SPD.eval_smul, mul_left_comm]

end

end Panel
end OAI.NumberTheory.RankCircuits
