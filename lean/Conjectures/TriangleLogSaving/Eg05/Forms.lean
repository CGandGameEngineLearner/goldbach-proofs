import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace EG05

structure Oct (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  g : R
  h : R
  deriving DecidableEq

namespace Oct

variable {R S : Type}

def map (x : Oct R) (u : R → S) : Oct S :=
  ⟨u x.a,u x.b,u x.c,u x.d,u x.e,u x.f,u x.g,u x.h⟩

def row (x : Oct R) : Oct R := ⟨x.e,x.f,x.g,x.h,x.a,x.b,x.c,x.d⟩
def col (x : Oct R) : Oct R := ⟨x.c,x.d,x.a,x.b,x.g,x.h,x.e,x.f⟩
def tr (x : Oct R) : Oct R := ⟨x.b,x.a,x.f,x.e,x.d,x.c,x.h,x.g⟩

@[simp] lemma row_row (x : Oct R) : x.row.row = x := rfl
@[simp] lemma col_col (x : Oct R) : x.col.col = x := rfl
@[simp] lemma tr_tr (x : Oct R) : x.tr.tr = x := rfl
lemma row_col (x : Oct R) : x.row.col = x.col.row := rfl
lemma tr_col (x : Oct R) : x.tr.col = x.row.tr := rfl
lemma tr_row (x : Oct R) : x.tr.row = x.col.tr := rfl

def rotate (x : Oct R) : Fin 4 → Oct R
  | 0 => x
  | 1 => x.col
  | 2 => x.row
  | 3 => x.row.col

variable [CommRing R] (x : Oct R)

def X := x.d*x.g
def Y := x.e*x.h
def J := x.X+x.Y-x.e*x.d

def det := x.a*x.f*x.X - x.b*x.c*x.Y
def P := x.f*x.X - x.b*x.J
def Q := x.a*x.J - x.c*x.Y
def Rr := x.f*(x.d-x.h)*x.a + (x.f-x.b)*x.h*x.c
def Sg := x.c*(x.g-x.e)*x.b + (x.a-x.c)*x.g*x.f

theorem first : x.a*x.P+x.b*x.Q = x.det := by unfold P Q det; ring
theorem second : x.c*x.P+x.d*x.Sg = x.det := by unfold P Sg det J X Y; ring
theorem third : x.e*x.Rr+x.f*x.Q = x.det := by unfold Rr Q det J X Y; ring
theorem fourth : x.g*x.Rr+x.h*x.Sg = x.det := by unfold Rr Sg det X Y; ring

lemma cubic : x.P = x.b*(x.d-x.h)*x.e + (x.f-x.b)*x.d*x.g := by
  unfold P X J Y X
  ring

lemma row_det : x.row.det = -x.det := by unfold det X Y row; simp only; ring
lemma row_P : x.row.P = -x.Rr := by unfold P Rr J X Y row; simp only; ring
lemma row_Q : x.row.Q = -x.Q := by unfold Q J X Y row; simp only; ring
lemma row_Rr : x.row.Rr = -x.P := by unfold P Rr J X Y row; simp only; ring
lemma row_Sg : x.row.Sg = -x.Sg := by unfold Sg row; simp only; ring

lemma col_det : x.col.det = -x.det := by unfold det X Y col; simp only; ring
lemma col_P : x.col.P = -x.P := by unfold P J X Y col; simp only; ring
lemma col_Q : x.col.Q = -x.Sg := by unfold Q Sg J X Y col; simp only; ring
lemma col_Rr : x.col.Rr = -x.Rr := by unfold Rr col; simp only; ring
lemma col_Sg : x.col.Sg = -x.Q := by unfold Q Sg J X Y col; simp only; ring

lemma tr_det : x.tr.det = -x.det := by unfold det X Y tr; simp only; ring
lemma tr_P : x.tr.P = -x.Q := by unfold P Q J X Y tr; simp only; ring
lemma tr_Q : x.tr.Q = -x.P := by unfold P Q J X Y tr; simp only; ring
lemma tr_Rr : x.tr.Rr = -x.Sg := by unfold Rr Sg tr; simp only; ring
lemma tr_Sg : x.tr.Sg = -x.Rr := by unfold Rr Sg tr; simp only; ring

lemma collision (y : Oct R) (α β : R) (ha : x.a = y.a) (hb : x.b = y.b) :
    α*x.P = β*y.P ∧ α*x.Q = β*y.Q ↔
    α*x.X*x.f - β*y.X*y.f = x.b*(α*x.J-β*y.J) ∧
    α*x.Y*x.c - β*y.Y*y.c = x.a*(α*x.J-β*y.J) := by
  unfold P Q
  rw [← ha, ← hb]
  constructor
  · rintro ⟨h,g⟩
    constructor
    · linear_combination h
    · linear_combination -g
  · rintro ⟨h,g⟩
    constructor
    · linear_combination h
    · linear_combination -g

lemma incidence (y : Oct R) (α β : R) :
    α*x.J-β*y.J = (α*x.X-β*y.X)+(α*x.Y-β*y.Y)-α*x.d*x.e+β*y.d*y.e := by
  unfold J
  ring

lemma other_zero (hd : x.d ≠ 0) (he : x.e ≠ 0) [IsDomain R]
    (hp : x.P = 0) (hq : x.Q = 0) : x.Rr = 0 ∧ x.Sg = 0 := by
  have hn : x.det = 0 := by rw [← x.first,hp,hq,mul_zero,mul_zero,add_zero]
  constructor
  · have h := x.third
    rw [hn,hq,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left he
  · have h := x.second
    rw [hn,hp,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left hd

variable [CommRing S] (u : R →+* S)

lemma map_P : (x.map u).P = u x.P := by simp [map,P,X,J,Y]
lemma map_Q : (x.map u).Q = u x.Q := by simp [map,Q,X,J,Y]
lemma map_Rr : (x.map u).Rr = u x.Rr := by simp [map,Rr]
lemma map_Sg : (x.map u).Sg = u x.Sg := by simp [map,Sg]
lemma map_det : (x.map u).det = u x.det := by simp [map,det,X,Y]

end Oct

abbrev Seed := Oct ℕ

def lift (x : Oct ℕ) : Oct ℤ := x.map Nat.cast

end EG05
