import Conjectures.Bsd.ClosureDotPort02.EcKeelsonChamberCore
import Conjectures.Bsd.ClosureDotPort02.NSASequencesPure
import Conjectures.Bsd.ClosureDotPort02.NSASupportedField

/- SPDX-License-Identifier: Apache-2.0
   Actual ordinary diagonals and supported chamber/panel operations adapted from
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   SPD/HChamber b475b1779eeaccf5dbac2f222aca421036e6d4b2,
   lines 29–83, 134–199, 205–239, 484–493, 510–519, 531–549,
   553–557 and 566–580. The bounded-history lifts use the represented
   ordinary operations; the log matrix, flow and analytic proximity are separate. -/

noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Filter ShelfModel Transfer

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace Panel

def Diagonal (p : Panel n) : Prop := ∃ w : n → ℝ, p.c = SPD.diagE w

def diag (a b : ℝ) (w : n → ℝ) : Panel n := ⟨a,b,SPD.diagE w⟩

omit [Fintype n] in
@[simp] theorem a_diag (a b : ℝ) (w : n → ℝ) : (diag a b w).a = a := rfl
omit [Fintype n] in
@[simp] theorem b_diag (a b : ℝ) (w : n → ℝ) : (diag a b w).b = b := rfl
omit [Fintype n] in
@[simp] theorem c_diag (a b : ℝ) (w : n → ℝ) : (diag a b w).c = SPD.diagE w := rfl

omit [Fintype n] in
@[simp] theorem diag_origin : diag 0 0 0 = (0 : Panel n) :=
  congrArg (fun c : SPD n => Panel.mk 0 0 c) SPD.diagE_zero
omit [Fintype n] in
@[simp] theorem diagonal_diag (a b : ℝ) (w : n → ℝ) : (diag a b w).Diagonal := ⟨w,rfl⟩
omit [Fintype n] in
@[simp] theorem diagonal_zero : (0 : Panel n).Diagonal := by
  rw [← diag_origin]; exact diagonal_diag ..

theorem chord_diag (a b : ℝ) (w : n → ℝ) (c d : ℝ) (v : n → ℝ) (t : ℝ) :
    (diag a b w).chord (diag c d v) t =
      diag ((1-t)*a+t*c) ((1-t)*b+t*d) ((1-t) • w + t • v) :=
  congrArg (fun x : SPD n => Panel.mk ((1-t)*a+t*c) ((1-t)*b+t*d) x)
    (SPD.chord_diagE ..)

theorem Diagonal.chord {p q : Panel n} (hp : p.Diagonal) (hq : q.Diagonal) (t : ℝ) :
    (p.chord q t).Diagonal := by
  obtain ⟨w,hw⟩ := hp
  obtain ⟨v,hv⟩ := hq
  refine ⟨(1-t) • w + t • v, ?_⟩
  change p.c.chord q.c t = _
  rw [hw,hv,SPD.chord_diagE]

omit [Fintype n] in
theorem Diagonal.swap {p : Panel n} (hp : p.Diagonal) : p.swap.Diagonal := hp

end Panel

namespace NSA

universe u v w z

def chamberMap₃ {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    (f : A → B → C → D) (x : Hy A) (y : Hy B) (z : Hy C) : Hy D :=
  Lift.map₂ (fun (xy : A × B) c => f xy.1 xy.2 c) (Lift.map₂ Prod.mk x y) z

theorem chamberMap₃_rep {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    {j : Stage} (f : A → B → C → D) {x : Hy A} {y : Hy B} {z : Hy C}
    {a : Sample → A} {b : Sample → B} {c : Sample → C}
    (ha : Rep j x a) (hb : Rep j y b) (hc : Rep j z c) :
    Rep j (chamberMap₃ f x y z) (fun i => f (a i) (b i) (c i)) :=
  Lift.rep_map₂ _ (Lift.rep_map₂ Prod.mk ha hb) hc

theorem chamberTripleRep {A : Type u} {B : Type v} {C : Type w}
    (x : Hy A) (y : Hy B) (z : Hy C) :
    ∃ j, ∃ a : Sample → A, ∃ b : Sample → B, ∃ c : Sample → C,
      Rep j x a ∧ Rep j y b ∧ Rep j z c := by
  have hx : Lift.map Prod.fst (Lift.map₂ Prod.mk x y) = x := by
    obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy x y
    exact Rep.unique (Lift.rep_map Prod.fst (Lift.rep_map₂ Prod.mk ha hb)) ha
  have hy : Lift.map Prod.snd (Lift.map₂ Prod.mk x y) = y := by
    obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy x y
    exact Rep.unique (Lift.rep_map Prod.snd (Lift.rep_map₂ Prod.mk ha hb)) hb
  obtain ⟨j,ab,c,hab,hc⟩ := pair_rep_hy (Lift.map₂ Prod.mk x y) z
  refine ⟨j,fun i => (ab i).1,fun i => (ab i).2,c,?_,?_,hc⟩
  · rw [← hx]; exact Lift.rep_map Prod.fst hab
  · rw [← hy]; exact Lift.rep_map Prod.snd hab

end NSA

abbrev HChamber (n : Type*) := Hy (Chamber n)
abbrev HPanel (n : Type*) := Hy (Panel n)

def Panel.h (p : Panel n) : HPanel n := std p
def Chamber.h (p : Chamber n) : HChamber n := std p

namespace HPanel

def a (p : HPanel n) : Hy ℝ := Lift.map Panel.a p
def b (p : HPanel n) : Hy ℝ := Lift.map Panel.b p
def c (p : HPanel n) : Hy (SPD n) := Lift.map Panel.c p
def mk (t s : Hy ℝ) (d : Hy (SPD n)) : HPanel n := chamberMap₃ Panel.mk t s d
def dsq (p q : HPanel n) : Hy ℝ := Lift.map₂ Panel.dsq p q
def chord (p q : HPanel n) (t : Hy ℝ) : HPanel n := chamberMap₃ Panel.chord p q t
def chamber (p : HPanel n) (t : Hy ℝ) : HChamber n := Lift.map₂ Panel.chamber p t
def price (p : HPanel n) (x : Hy (n → ℝ)) : Hy ℝ := Lift.map₂ Panel.price p x
def swap (p : HPanel n) : HPanel n := Lift.map Panel.swap p
def Diagonal (p : HPanel n) : Prop := Truth (Lift.map Panel.Diagonal p)
def diag (t s : Hy ℝ) (x : Hy (n → ℝ)) : HPanel n := chamberMap₃ Panel.diag t s x

@[simp] theorem a_std (p : Panel n) : a (std p) = std (Panel.a p) :=
  Rep.unique (Lift.rep_map Panel.a (rep_std .first p)) (rep_std .first _)
@[simp] theorem b_std (p : Panel n) : b (std p) = std (Panel.b p) :=
  Rep.unique (Lift.rep_map Panel.b (rep_std .first p)) (rep_std .first _)
@[simp] theorem c_std (p : Panel n) : c (std p) = std (Panel.c p) :=
  Rep.unique (Lift.rep_map Panel.c (rep_std .first p)) (rep_std .first _)

@[simp] theorem mk_std (t s : ℝ) (d : SPD n) :
    mk (std t) (std s) (std d) = std (Panel.mk t s d) :=
  Rep.unique (chamberMap₃_rep Panel.mk (rep_std .first t) (rep_std .first s)
    (rep_std .first d)) (rep_std .first _)
@[simp] theorem dsq_std (p q : Panel n) : dsq (std p) (std q) = std (p.dsq q) :=
  Rep.unique (Lift.rep_map₂ Panel.dsq (rep_std .first p) (rep_std .first q)) (rep_std .first _)
@[simp] theorem chord_std (p q : Panel n) (t : ℝ) :
    chord (std p) (std q) (std t) = std (p.chord q t) :=
  Rep.unique (chamberMap₃_rep Panel.chord (rep_std .first p) (rep_std .first q)
    (rep_std .first t)) (rep_std .first _)
@[simp] theorem chamber_std (p : Panel n) (t : ℝ) :
    chamber (std p) (std t) = std (p.chamber t) :=
  Rep.unique (Lift.rep_map₂ Panel.chamber (rep_std .first p) (rep_std .first t)) (rep_std .first _)
@[simp] theorem price_std (p : Panel n) (x : n → ℝ) :
    price (std p) (std x) = std (p.price x) :=
  Rep.unique (Lift.rep_map₂ Panel.price (rep_std .first p) (rep_std .first x)) (rep_std .first _)
@[simp] theorem swap_std (p : Panel n) : swap (std p) = std p.swap :=
  Rep.unique (Lift.rep_map Panel.swap (rep_std .first p)) (rep_std .first _)
@[simp] theorem Diagonal_std (p : Panel n) : Diagonal (std p) ↔ p.Diagonal := by
  unfold Diagonal
  exact (truth_rep (Lift.rep_map Panel.Diagonal (rep_std .first p))).trans eventually_const
@[simp] theorem diag_std (t s : ℝ) (x : n → ℝ) :
    diag (std t) (std s) (std x) = std (Panel.diag t s x) :=
  Rep.unique (chamberMap₃_rep Panel.diag (rep_std .first t) (rep_std .first s)
    (rep_std .first x)) (rep_std .first _)

theorem dsq_nonneg (p q : HPanel n) : 0 ≤ p.dsq q := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy p q
  have hzero : Rep j (0 : Hy ℝ) (fun _ => (0 : ℝ)) := by
    rw [← (supportedStdHom ℝ).map_zero]
    exact rep_std j 0
  exact (hzero.field_le (Lift.rep_map₂ Panel.dsq ha hb)).mpr
    (Filter.Eventually.of_forall (fun i => Panel.dsq_nonneg (a i) (b i)))

theorem dsq_comm (p q : HPanel n) : p.dsq q = q.dsq p := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy p q
  exact ((Lift.rep_map₂ Panel.dsq ha hb).eq_iff (Lift.rep_map₂ Panel.dsq hb ha)).mpr
    (Filter.Eventually.of_forall (fun i => Panel.dsq_comm (a i) (b i)))


@[simp] theorem dsq_self (p : HPanel n) : p.dsq p = 0 := by
  obtain ⟨j,a,ha⟩ := exists_rep_hy p
  have hzero : Rep j (0 : Hy ℝ) (fun _ => (0 : ℝ)) := by
    rw [← (supportedStdHom ℝ).map_zero]
    exact rep_std j 0
  exact ((Lift.rep_map₂ Panel.dsq ha ha).eq_iff hzero).mpr
    (Filter.Eventually.of_forall (fun i => Panel.dsq_self (a i)))

@[simp] theorem chord_zero (p q : HPanel n) : p.chord q 0 = p := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy p q
  have hzero : Rep j (0 : Hy ℝ) (fun _ => (0 : ℝ)) := by
    rw [← (supportedStdHom ℝ).map_zero]
    exact rep_std j 0
  exact ((chamberMap₃_rep Panel.chord ha hb hzero).eq_iff ha).mpr
    (Filter.Eventually.of_forall (fun i => Panel.chord_zero (a i) (b i)))

@[simp] theorem chord_one (p q : HPanel n) : p.chord q 1 = q := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy p q
  have hone : Rep j (1 : Hy ℝ) (fun _ => (1 : ℝ)) := by
    rw [← (supportedStdHom ℝ).map_one]
    exact rep_std j 1
  exact ((chamberMap₃_rep Panel.chord ha hb hone).eq_iff hb).mpr
    (Filter.Eventually.of_forall (fun i => Panel.chord_one (a i) (b i)))

theorem Diagonal.chord {p q : HPanel n} (hp : p.Diagonal) (hq : q.Diagonal)
    (t : Hy ℝ) : (p.chord q t).Diagonal := by
  obtain ⟨j,a,b,c,ha,hb,hc⟩ := chamberTripleRep p q t
  have hp' := (truth_rep (Lift.rep_map Panel.Diagonal ha)).mp hp
  have hq' := (truth_rep (Lift.rep_map Panel.Diagonal hb)).mp hq
  exact (truth_rep (Lift.rep_map Panel.Diagonal
    (chamberMap₃_rep Panel.chord ha hb hc))).mpr
    ((hp'.and hq').mono (fun i h => Panel.Diagonal.chord h.1 h.2 (c i)))

theorem Diagonal.swap {p : HPanel n} (hp : p.Diagonal) : p.swap.Diagonal := by
  obtain ⟨j,a,ha⟩ := exists_rep_hy p
  have hp' := (truth_rep (Lift.rep_map Panel.Diagonal ha)).mp hp
  exact (truth_rep (Lift.rep_map Panel.Diagonal
    (Lift.rep_map Panel.swap ha))).mpr (hp'.mono (fun i h => Panel.Diagonal.swap h))

theorem diagonal_diag (t s : Hy ℝ) (x : Hy (n → ℝ)) :
    (diag t s x).Diagonal := by
  obtain ⟨j,a,b,c,ha,hb,hc⟩ := chamberTripleRep t s x
  exact (truth_rep (Lift.rep_map Panel.Diagonal
    (chamberMap₃_rep Panel.diag ha hb hc))).mpr
    (Filter.Eventually.of_forall (fun i => Panel.diagonal_diag (a i) (b i) (c i)))

@[simp] theorem a_diag (t s : Hy ℝ) (x : Hy (n → ℝ)) : (diag t s x).a = t := by
  obtain ⟨j,a,b,c,ha,hb,hc⟩ := chamberTripleRep t s x
  exact ((Lift.rep_map Panel.a (chamberMap₃_rep Panel.diag ha hb hc)).eq_iff ha).mpr
    (Filter.Eventually.of_forall (fun i => Panel.a_diag (a i) (b i) (c i)))

@[simp] theorem b_diag (t s : Hy ℝ) (x : Hy (n → ℝ)) : (diag t s x).b = s := by
  obtain ⟨j,a,b,c,ha,hb,hc⟩ := chamberTripleRep t s x
  exact ((Lift.rep_map Panel.b (chamberMap₃_rep Panel.diag ha hb hc)).eq_iff hb).mpr
    (Filter.Eventually.of_forall (fun i => Panel.b_diag (a i) (b i) (c i)))

theorem price_nonneg (p : HPanel n) (x : Hy (n → ℝ)) : 0 ≤ p.price x := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy p x
  have hzero : Rep j (0 : Hy ℝ) (fun _ => (0 : ℝ)) := by
    rw [← (supportedStdHom ℝ).map_zero]
    exact rep_std j 0
  exact (hzero.field_le (Lift.rep_map₂ Panel.price ha hb)).mpr
    (Filter.Eventually.of_forall (fun i => Panel.price_nonneg (a i) (b i)))

end HPanel

namespace HChamber

def row (p : HChamber n) : Hy (SPD (Fin 2)) := Lift.map Chamber.row p
def c (p : HChamber n) : Hy (SPD n) := Lift.map Chamber.c p
def mk (r : Hy (SPD (Fin 2))) (d : Hy (SPD n)) : HChamber n := Lift.map₂ Chamber.mk r d
def dsq (p q : HChamber n) : Hy ℝ := Lift.map₂ Chamber.dsq p q
def chord (p q : HChamber n) (t : Hy ℝ) : HChamber n := chamberMap₃ Chamber.chord p q t
def panel (p : HChamber n) : HPanel n := Lift.map Chamber.panel p
def theta (p : HChamber n) : Hy ℝ := Lift.map Chamber.theta p

@[simp] theorem row_std (p : Chamber n) : row (std p) = std p.row :=
  Rep.unique (Lift.rep_map Chamber.row (rep_std .first p)) (rep_std .first _)
@[simp] theorem c_std (p : Chamber n) : c (std p) = std p.c :=
  Rep.unique (Lift.rep_map Chamber.c (rep_std .first p)) (rep_std .first _)
@[simp] theorem mk_std (r : SPD (Fin 2)) (d : SPD n) :
    mk (std r) (std d) = std (Chamber.mk r d) :=
  Rep.unique (Lift.rep_map₂ Chamber.mk (rep_std .first r) (rep_std .first d)) (rep_std .first _)
@[simp] theorem dsq_std (p q : Chamber n) : dsq (std p) (std q) = std (p.dsq q) :=
  Rep.unique (Lift.rep_map₂ Chamber.dsq (rep_std .first p) (rep_std .first q)) (rep_std .first _)
@[simp] theorem chord_std (p q : Chamber n) (t : ℝ) :
    chord (std p) (std q) (std t) = std (p.chord q t) :=
  Rep.unique (chamberMap₃_rep Chamber.chord (rep_std .first p) (rep_std .first q)
    (rep_std .first t)) (rep_std .first _)
@[simp] theorem panel_std (p : Chamber n) : panel (std p) = std p.panel :=
  Rep.unique (Lift.rep_map Chamber.panel (rep_std .first p)) (rep_std .first _)
@[simp] theorem theta_std (p : Chamber n) : theta (std p) = std p.theta :=
  Rep.unique (Lift.rep_map Chamber.theta (rep_std .first p)) (rep_std .first _)

theorem dsq_nonneg (p q : HChamber n) : 0 ≤ p.dsq q := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy p q
  have hzero : Rep j (0 : Hy ℝ) (fun _ => (0 : ℝ)) := by
    rw [← (supportedStdHom ℝ).map_zero]
    exact rep_std j 0
  exact (hzero.field_le (Lift.rep_map₂ Chamber.dsq ha hb)).mpr
    (Filter.Eventually.of_forall (fun i => Chamber.dsq_nonneg (a i) (b i)))

theorem dsq_comm (p q : HChamber n) : p.dsq q = q.dsq p := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy p q
  exact ((Lift.rep_map₂ Chamber.dsq ha hb).eq_iff
    (Lift.rep_map₂ Chamber.dsq hb ha)).mpr
    (Filter.Eventually.of_forall (fun i => Chamber.dsq_comm (a i) (b i)))


@[simp] theorem dsq_self (p : HChamber n) : p.dsq p = 0 := by
  obtain ⟨j,a,ha⟩ := exists_rep_hy p
  have hzero : Rep j (0 : Hy ℝ) (fun _ => (0 : ℝ)) := by
    rw [← (supportedStdHom ℝ).map_zero]
    exact rep_std j 0
  exact ((Lift.rep_map₂ Chamber.dsq ha ha).eq_iff hzero).mpr
    (Filter.Eventually.of_forall (fun i => Chamber.dsq_self (a i)))

@[simp] theorem chord_zero (p q : HChamber n) : p.chord q 0 = p := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy p q
  have hzero : Rep j (0 : Hy ℝ) (fun _ => (0 : ℝ)) := by
    rw [← (supportedStdHom ℝ).map_zero]
    exact rep_std j 0
  exact ((chamberMap₃_rep Chamber.chord ha hb hzero).eq_iff ha).mpr
    (Filter.Eventually.of_forall (fun i => Chamber.chord_zero (a i) (b i)))

@[simp] theorem chord_one (p q : HChamber n) : p.chord q 1 = q := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy p q
  have hone : Rep j (1 : Hy ℝ) (fun _ => (1 : ℝ)) := by
    rw [← (supportedStdHom ℝ).map_one]
    exact rep_std j 1
  exact ((chamberMap₃_rep Chamber.chord ha hb hone).eq_iff hb).mpr
    (Filter.Eventually.of_forall (fun i => Chamber.chord_one (a i) (b i)))

@[simp] theorem chamber_panel (p : HChamber n) : p.panel.chamber p.theta = p := by
  obtain ⟨j,a,ha⟩ := exists_rep_hy p
  exact ((Lift.rep_map₂ Panel.chamber
    (Lift.rep_map Chamber.panel ha) (Lift.rep_map Chamber.theta ha)).eq_iff ha).mpr
    (Filter.Eventually.of_forall (fun i => Panel.chamber_panel (a i)))

theorem dsq_panel (p q : HChamber n) : p.panel.dsq q.panel ≤ p.dsq q := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy p q
  exact ((Lift.rep_map₂ Panel.dsq (Lift.rep_map Chamber.panel ha)
    (Lift.rep_map Chamber.panel hb)).field_le (Lift.rep_map₂ Chamber.dsq ha hb)).mpr
    (Filter.Eventually.of_forall (fun i => Panel.dsq_panel (a i) (b i)))

end HChamber

namespace HPanel

@[simp] theorem panel_chamber (p : HPanel n) (θ : Hy ℝ) : (p.chamber θ).panel = p := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy p θ
  exact ((Lift.rep_map Chamber.panel (Lift.rep_map₂ Panel.chamber ha hb)).eq_iff ha).mpr
    (Filter.Eventually.of_forall (fun i => Panel.panel_chamber (a i) (b i)))

@[simp] theorem theta_chamber (p : HPanel n) (θ : Hy ℝ) : (p.chamber θ).theta = θ := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy p θ
  exact ((Lift.rep_map Chamber.theta (Lift.rep_map₂ Panel.chamber ha hb)).eq_iff hb).mpr
    (Filter.Eventually.of_forall (fun i => Panel.theta_chamber (a i) (b i)))

theorem dsq_chamber (p q : HPanel n) (θ : Hy ℝ) :
    (p.chamber θ).dsq (q.chamber θ) = p.dsq q := by
  obtain ⟨j,a,b,c,ha,hb,hc⟩ := chamberTripleRep p q θ
  exact ((Lift.rep_map₂ Chamber.dsq (Lift.rep_map₂ Panel.chamber ha hc)
    (Lift.rep_map₂ Panel.chamber hb hc)).eq_iff (Lift.rep_map₂ Panel.dsq ha hb)).mpr
    (Filter.Eventually.of_forall (fun i => Panel.dsq_chamber (a i) (b i) (c i)))

end HPanel
end OAI.NumberTheory.RankCircuits
