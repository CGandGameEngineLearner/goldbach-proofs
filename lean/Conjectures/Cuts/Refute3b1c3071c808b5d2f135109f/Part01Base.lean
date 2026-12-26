import Conjectures.ReluMaxWidth.SecondLayerSaturation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Base -/
section
noncomputable section
open Finset Filter
open scoped Topology

namespace MaxFive

abbrev X := Fin 5 → ℝ
abbrev Form (E : Type) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] ℝ

def rel (r : ℝ) := max 0 r
def peak5 (x : X) := Finset.univ.sup' Finset.univ_nonempty x
def unit5 : X := fun _ => 1

lemma rel_of_nonneg {r : ℝ} (h : 0 ≤ r) : rel r = r := max_eq_right h
lemma rel_of_nonpos {r : ℝ} (h : r ≤ 0) : rel r = 0 := max_eq_left h
lemma rel_nonneg (r : ℝ) : 0 ≤ rel r := le_max_left _ _
lemma le_rel (r : ℝ) : r ≤ rel r := le_max_right _ _
lemma rel_sub_neg (r : ℝ) : rel r - rel (-r) = r := by
  rcases le_total r 0 with h | h
  · rw [rel_of_nonpos h, rel_of_nonneg (neg_nonneg.mpr h)]
    ring
  · rw [rel_of_nonneg h, rel_of_nonpos (neg_nonpos.mpr h)]
    ring

lemma rel_abs (r : ℝ) : rel r = (r + |r|) / 2 := by
  cases le_total r 0 with
  | inl h => rw [rel_of_nonpos h, abs_of_nonpos h]; ring
  | inr h => rw [rel_of_nonneg h, abs_of_nonneg h]; ring

lemma peak5_ge (x : X) (i : Fin 5) : x i ≤ peak5 x := le_sup' x (mem_univ _)
lemma peak5_eq {x : X} {i : Fin 5} (h : ∀ j, x j ≤ x i) : peak5 x = x i :=
  le_antisymm (sup'_le _ _ fun j _ => h j) (peak5_ge x i)

section Linear
variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Finite sums of linear and absolute-linear terms, without sign restrictions. -/
inductive Shallow : (E → ℝ) → Prop where
  | lin (l : Form E) : Shallow (fun x => l x)
  | ridge (l : Form E) : Shallow (fun x => |l x|)
  | add {f g : E → ℝ} : Shallow f → Shallow g → Shallow (fun x => f x + g x)
  | mul {f : E → ℝ} (a : ℝ) : Shallow f → Shallow (fun x => a * f x)

namespace Shallow
variable {f g : E → ℝ}

theorem zero : Shallow (fun _ : E => (0 : ℝ)) := by
  simpa using (lin (0 : Form E))

theorem neg (hf : Shallow f) : Shallow (fun x => - f x) := by
  simpa using hf.mul (-1)

theorem sub (hf : Shallow f) (hg : Shallow g) : Shallow (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem hinge (l : Form E) : Shallow (fun x => rel (l x)) := by
  convert ((lin l).add (ridge l)).mul (1/2) using 1
  funext x
  rw [rel_abs]
  ring

theorem sum {ι : Type} (S : Finset ι) (G : ι → E → ℝ)
    (h : ∀ i ∈ S, Shallow (G i)) : Shallow (fun x => ∑ i ∈ S, G i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (E := E))
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem comp {F : Type} [AddCommGroup F] [Module ℝ F] (hf : Shallow f) (L : F →ₗ[ℝ] E) :
    Shallow (fun y => f (L y)) := by
  induction hf with
  | lin p => exact lin (p.comp L)
  | ridge p => exact ridge (p.comp L)
  | add _ _ ih ig => exact ih.add ig
  | mul a _ ih => exact ih.mul a

theorem odd (hf : Shallow f) : ∃ l : Form E, ∀ x, f x - f (-x) = l x := by
  induction hf with
  | lin p => exact ⟨(2 : ℝ) • p, fun x => by simp; ring⟩
  | ridge p => exact ⟨0, fun x => by simp⟩
  | add _ _ ih ig =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨m,hm⟩ := ig
    exact ⟨l+m, fun x => by rw [LinearMap.add_apply, ← hl, ← hm]; ring⟩
  | mul a _ ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨a • l, fun x => by rw [LinearMap.smul_apply, smul_eq_mul, ← hl]; ring⟩

theorem hom (hf : Shallow f) {t : ℝ} (ht : 0 ≤ t) (x : E) : f (t • x) = t * f x := by
  induction hf with
  | lin p => simp
  | ridge p => simp [abs_mul, abs_of_nonneg ht]
  | add _ _ ih ig => simp only [ih, ig, mul_add]
  | mul a _ ih => simp only [ih, mul_left_comm]

theorem at_zero (hf : Shallow f) : f 0 = 0 := by
  simpa using hf.hom (le_refl (0 : ℝ)) 0

end Shallow

def Jet (f : E → ℝ) (z : E) (D : E → ℝ) : Prop :=
  ∀ u : E, ∀ᶠ t : ℝ in 𝓝[>] 0, f (z + t • u) = f z + t * D u

end Linear

theorem Shallow.cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : Shallow f) : Continuous f := by
  induction hf with
  | lin p => exact p.continuous_of_finiteDimensional
  | ridge p => exact p.continuous_of_finiteDimensional.abs
  | add _ _ ih ig => exact ih.add ig
  | mul a _ ih => exact continuous_const.mul ih

end MaxFive
end
end

/- Model -/
section
noncomputable section
open Finset

namespace MaxFive

lemma peak5_at (x : X) : ∃ i, peak5 x = x i :=
  let ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' univ_nonempty x
  ⟨i,h⟩

theorem peak5_shift (x : X) (t : ℝ) : peak5 (x+t • unit5) = peak5 x + t := by
  obtain ⟨i,hi⟩ := peak5_at x
  rw [hi]
  simpa only [Pi.add_apply, Pi.smul_apply, unit5, smul_eq_mul, mul_one] using
    (peak5_eq (x := x+t • unit5) (i := i) fun j => add_le_add ((peak5_ge x j).trans_eq hi) (le_refl (t*(1:ℝ))))

def Invariant (f : X → ℝ) := ∀ x : X, ∀ t : ℝ, f (x + t • unit5) = f x

structure Gate where
  s : ℝ
  sign : s = 1 ∨ s = -1
  g : X → ℝ
  sh : Shallow g
  shift : Invariant g

def Gate.val (a : Gate) (x : X) := a.s * rel (a.g x)

theorem Gate.inv (a : Gate) : Invariant a.val := by
  intro x t
  rw [Gate.val, Gate.val, a.shift]

structure Single where
  R : X → ℝ
  sh : Shallow R
  u : Gate
  v : Gate
  eq : ∀ x : X, peak5 x = R x + u.val x + v.val x

lemma Single.shift (m : Single) (x : X) (t : ℝ) :
    m.R (x + t • unit5) = m.R x + t := by
  have h := m.eq (x + t • unit5)
  rw [peak5_shift, m.eq x, m.u.inv, m.v.inv] at h
  linarith

structure PairGate extends Gate where
  delta : Form X
  kill : delta unit5 = 0

def PairGate.minus (a : PairGate) : Gate where
  s := a.s
  sign := a.sign
  g x := a.g x - a.delta x
  sh := a.sh.sub (.lin a.delta)
  shift x t := by simp only [a.shift x t, map_add, map_smul, a.kill, smul_zero, add_zero]

/-- Two ends of the same network. The nonnegative corrections are
    rel (-T) at the positive end and rel (-N) at the negative end. -/
structure Dual where
  N : X → ℝ
  T : X → ℝ
  shN : Shallow N
  shT : Shallow T
  invN : Invariant N
  invT : Invariant T
  α : Form X
  β : Form X
  slopeN : α unit5 = 1
  slopeT : β unit5 = -1
  u : PairGate
  v : PairGate
  plus : ∀ x : X, peak5 x = N x + α x - rel (T x) + u.val x + v.val x
  minus : ∀ x : X, peak5 x = rel (N x) - (T x + β x) + u.minus.val x + v.minus.val x

namespace Dual
variable (d : Dual)

def p (x : X) := rel (-d.T x)
def q (x : X) := rel (-d.N x)
def D := d.α + d.β

lemma plus' (x : X) : peak5 x = d.N x - d.T x + d.α x +
    d.u.val x + d.v.val x - d.p x := by
  rw [d.plus, p]
  linarith [rel_sub_neg (d.T x)]

lemma minus' (x : X) : peak5 x = d.N x - d.T x - d.β x +
    d.u.minus.val x + d.v.minus.val x + d.q x := by
  rw [d.minus, q]
  linarith [rel_sub_neg (d.N x)]

lemma balance (x : X) : d.p x + d.q x = d.D x +
    (d.u.val x - d.u.minus.val x) + (d.v.val x - d.v.minus.val x) := by
  rw [D, LinearMap.add_apply]
  linarith [d.plus' x, d.minus' x]

def singleP (h : Shallow d.p) : Single where
  R x := d.N x - d.T x + d.α x - d.p x
  sh := ((d.shN.sub d.shT).add (.lin d.α)).sub h
  u := d.u.toGate
  v := d.v.toGate
  eq x := by rw [d.plus']; ring

def singleQ (h : Shallow d.q) : Single where
  R x := d.N x - d.T x - d.β x + d.q x
  sh := ((d.shN.sub d.shT).sub (.lin d.β)).add h
  u := d.u.minus
  v := d.v.minus
  eq x := by rw [d.minus']; ring

end Dual
end MaxFive
end
end

/- Odd -/
section
noncomputable section

namespace MaxFive

structure OddData where
  L : Form X
  u : Form X
  v : Form X
  L_unit : L unit5 = 2
  u_unit : u unit5 = 0
  v_unit : v unit5 = 0
  lower : ∀ x, min 0 (u x) + min 0 (v x) ≤ peak5 x - peak5 (-x) - L x
  upper : ∀ x, peak5 x - peak5 (-x) - L x ≤ rel (u x) + rel (v x)

lemma min_zero_rel (r : ℝ) : min 0 r = -rel (-r) := by
  rcases le_total r 0 with h | h
  · rw [min_eq_right h, rel_of_nonneg (neg_nonneg.mpr h), neg_neg]
  · rw [min_eq_left h, rel_of_nonpos (neg_nonpos.mpr h), neg_zero]

def OddData.ofUpper (L u v : Form X) (hL : L unit5 = 2)
    (hu : u unit5 = 0) (hv : v unit5 = 0)
    (h : ∀ x, peak5 x - peak5 (-x) - L x ≤ rel (u x) + rel (v x)) : OddData where
  L := L
  u := u
  v := v
  L_unit := hL
  u_unit := hu
  v_unit := hv
  upper := h
  lower x := by
    have e := h (-x)
    rw [neg_neg, map_neg, map_neg, map_neg] at e
    rw [min_zero_rel, min_zero_rel]
    linarith only [e]

theorem OddData.kernel_eq (o : OddData) (x : X) (hu : o.u x = 0) (hv : o.v x = 0) :
    peak5 x - peak5 (-x) = o.L x := by
  have h := o.lower x
  have k := o.upper x
  rw [hu, hv, min_self, add_zero] at h
  rw [hu, hv, rel, max_self, add_zero] at k
  exact sub_eq_zero.mp (le_antisymm k h)

lemma rel_sub_le_rel_sub (a b : ℝ) : rel a - rel b ≤ rel (a - b) := by
  apply sub_le_iff_le_add.mpr
  apply max_le
  · exact add_nonneg (rel_nonneg _) (rel_nonneg _)
  · linarith only [le_rel (a-b), le_rel b]

lemma signed_rel_bound {s : ℝ} (hs : s = 1 ∨ s = -1) (a b : ℝ) :
    s * rel a - s * rel b ≤ rel (s * (a - b)) := by
  rcases hs with rfl | rfl
  · simpa only [one_mul] using rel_sub_le_rel_sub a b
  · rw [neg_one_mul, neg_one_mul, neg_one_mul, neg_sub, neg_sub_neg]
    exact rel_sub_le_rel_sub b a

def Shallow.oddForm {f : X → ℝ} (hf : Shallow f) : Form X := hf.odd.choose

theorem Shallow.oddForm_apply {f : X → ℝ} (hf : Shallow f) (x : X) :
    hf.oddForm x = f x - f (-x) := (hf.odd.choose_spec x).symm

theorem Shallow.oddForm_unit {f : X → ℝ} (hf : Shallow f) (h : Invariant f) :
    hf.oddForm unit5 = 0 := by
  have a : f unit5 = f 0 := by simpa using h 0 1
  have b : f (-unit5) = f 0 := by simpa using h 0 (-1)
  rw [hf.oddForm_apply, a, b, sub_self]

namespace Gate
variable (a : Gate)

def b : Form X := a.sh.oddForm
def signedB : Form X := a.s • a.b

theorem b_apply (x : X) : a.b x = a.g x - a.g (-x) := a.sh.oddForm_apply x

theorem b_unit : a.b unit5 = 0 := a.sh.oddForm_unit a.shift

theorem signedB_apply (x : X) : a.signedB x = a.s * a.b x := rfl

theorem signedB_unit : a.signedB unit5 = 0 := by rw [a.signedB_apply, a.b_unit, mul_zero]

theorem odd_bound (x : X) : a.val x - a.val (-x) ≤ rel (a.signedB x) := by
  rw [a.signedB_apply, a.b_apply]
  exact signed_rel_bound a.sign _ _

end Gate

namespace PairGate
variable (a : PairGate)

def b : Form X := a.toGate.b - a.delta
def signedB : Form X := a.s • a.b

theorem b_apply (x : X) : a.b x = a.g x - a.minus.g (-x) := by
  rw [b, LinearMap.sub_apply, a.toGate.b_apply]
  change a.g x - a.g (-x) - a.delta x = a.g x - (a.g (-x) - a.delta (-x))
  rw [map_neg]
  ring

theorem b_unit : a.b unit5 = 0 := by
  rw [b, LinearMap.sub_apply, a.toGate.b_unit, a.kill, sub_zero]

theorem signedB_apply (x : X) : a.signedB x = a.s * a.b x := rfl

theorem signedB_unit : a.signedB unit5 = 0 := by rw [a.signedB_apply, a.b_unit, mul_zero]

theorem odd_bound (x : X) : a.val x - a.minus.val (-x) ≤ rel (a.signedB x) := by
  rw [a.signedB_apply, a.b_apply]
  exact signed_rel_bound a.sign _ _

theorem b_eq_zero_of_signedB (x : X) (h : a.signedB x = 0) : a.b x = 0 := by
  rw [a.signedB_apply] at h
  rcases a.sign with ha | ha <;> rw [ha] at h <;> simpa using h

theorem cross_eq (x : X) (h : a.signedB x = 0) : a.g x = a.minus.g (-x) :=
  sub_eq_zero.mp ((a.b_apply x).symm.trans (a.b_eq_zero_of_signedB x h))

end PairGate

namespace Single
variable (m : Single)

def oddL : Form X := m.sh.oddForm

lemma oddL_unit : m.oddL unit5 = 2 := by
  have a : m.R unit5 = m.R 0 + 1 := by simpa using m.shift 0 1
  have b : m.R (-unit5) = m.R 0 + -1 := by simpa using m.shift 0 (-1)
  rw [oddL, m.sh.oddForm_apply, a, b]
  ring

def oddData : OddData :=
  OddData.ofUpper m.oddL m.u.signedB m.v.signedB
    m.oddL_unit m.u.signedB_unit m.v.signedB_unit fun x => by
      rw [m.eq x, m.eq (-x), oddL, m.sh.oddForm_apply]
      linarith only [m.u.odd_bound x, m.v.odd_bound x]

end Single

namespace Dual
variable (d : Dual)

def oddL : Form X := d.shN.oddForm - d.shT.oddForm + d.α - d.β

lemma oddL_unit : d.oddL unit5 = 2 := by
  simp only [oddL, LinearMap.sub_apply, LinearMap.add_apply, d.shN.oddForm_unit d.invN,
    d.shT.oddForm_unit d.invT, d.slopeN, d.slopeT]
  norm_num

lemma cross (x : X) :
    peak5 x - peak5 (-x) - d.oddL x + d.p x + d.q (-x) =
      (d.u.val x - d.u.minus.val (-x)) + (d.v.val x - d.v.minus.val (-x)) := by
  rw [d.plus' x, d.minus' (-x)]
  simp only [oddL, LinearMap.sub_apply, LinearMap.add_apply, Shallow.oddForm_apply, map_neg]
  ring

lemma cross_bound (x : X) :
    peak5 x - peak5 (-x) - d.oddL x + d.p x + d.q (-x) ≤
      rel (d.u.signedB x) + rel (d.v.signedB x) := by
  rw [d.cross x]
  exact add_le_add (d.u.odd_bound x) (d.v.odd_bound x)

lemma p_nonneg (x : X) : 0 ≤ d.p x := rel_nonneg _
lemma q_nonneg (x : X) : 0 ≤ d.q x := rel_nonneg _

def oddData : OddData :=
  OddData.ofUpper d.oddL d.u.signedB d.v.signedB
    d.oddL_unit d.u.signedB_unit d.v.signedB_unit fun x => by
      linarith only [d.cross_bound x, d.p_nonneg x, d.q_nonneg (-x)]

lemma kernel_cross (x : X) (hu : d.oddData.u x = 0) (hv : d.oddData.v x = 0) :
    d.p x = 0 ∧ d.q (-x) = 0 := by
  have h := d.cross_bound x
  change peak5 x - peak5 (-x) - d.oddData.L x + d.p x + d.q (-x) ≤
    rel (d.oddData.u x) + rel (d.oddData.v x) at h
  rw [d.oddData.kernel_eq x hu hv, hu, hv, rel, max_self] at h
  constructor <;> linarith only [h, d.p_nonneg x, d.q_nonneg (-x)]

theorem kernel_zero (x : X) (hu : d.oddData.u x = 0) (hv : d.oddData.v x = 0) :
    d.p x = 0 ∧ d.q x = 0 := by
  have h := (d.kernel_cross (-x) (by rw [map_neg, hu, neg_zero])
    (by rw [map_neg, hv, neg_zero])).2
  rw [neg_neg] at h
  exact ⟨(d.kernel_cross x hu hv).1, h⟩

theorem kernel_nonneg (x : X) (hu : d.oddData.u x = 0) (hv : d.oddData.v x = 0) :
    0 ≤ d.T x ∧ 0 ≤ d.N x := by
  obtain ⟨hp,hq⟩ := d.kernel_zero x hu hv
  rw [p] at hp
  rw [q] at hq
  constructor <;> linarith only [hp, hq, le_rel (-d.T x), le_rel (-d.N x)]

end Dual
end MaxFive
end
end

/- Clip -/
section
noncomputable section

namespace MaxFive

def psi (E b : ℝ) : ℝ := (|E+b| - |E-b|) / 2

lemma psi_comm (E b : ℝ) : psi E b = psi b E := by
  rw [psi,psi,add_comm E b,abs_sub_comm E b]

lemma psi_neg_left (E b : ℝ) : psi (-E) b = -psi E b := by
  rw [psi,psi,show -E+b = -(E-b) by ring,show -E-b = -(E+b) by ring,abs_neg,abs_neg]
  ring

lemma psi_neg_right (E b : ℝ) : psi E (-b) = -psi E b := by
  rw [psi_comm,psi_neg_left,psi_comm b E]

lemma psi_neg_neg (E b : ℝ) : psi (-E) (-b) = psi E b := by
  rw [psi_neg_left,psi_neg_right,neg_neg]

@[simp] lemma psi_zero_right (E : ℝ) : psi E 0 = 0 := by simp [psi]

@[simp] lemma psi_zero_left (b : ℝ) : psi 0 b = 0 := by rw [psi_comm,psi_zero_right]

lemma psi_mul (t E b : ℝ) : psi (t*E) (t*b) = |t| * psi E b := by
  rw [psi,psi,← mul_add,← mul_sub,abs_mul,abs_mul]
  ring

lemma psi_mul_of_nonneg {t : ℝ} (ht : 0 ≤ t) (E b : ℝ) :
    psi (t*E) (t*b) = t * psi E b := by rw [psi_mul,abs_of_nonneg ht]

lemma psi_of_abs_le {E b : ℝ} (h : |E| ≤ b) : psi E b = E := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [psi,abs_of_nonneg (show 0 ≤ E+b by linarith only [h₁]),
    abs_of_nonpos (sub_nonpos.mpr h₂)]
  ring

lemma psi_of_ge {E b : ℝ} (hb : 0 ≤ b) (h : b ≤ E) : psi E b = b := by
  rw [psi_comm]
  exact psi_of_abs_le (by rw [abs_of_nonneg hb]; exact h)

lemma psi_of_le {E b : ℝ} (hb : 0 ≤ b) (h : E ≤ -b) : psi E b = -b := by
  have e := psi_of_ge hb (show b ≤ -E by linarith only [h])
  rw [psi_neg_left] at e
  linarith only [e]

lemma psi_pos_clip {E b : ℝ} (hb : 0 ≤ b) : psi E b = max (-b) (min E b) := by
  rcases le_total b E with h|h
  · rw [psi_of_ge hb h,min_eq_right h,max_eq_right (by linarith only [hb])]
  rw [min_eq_left h]
  rcases le_total E (-b) with k|k
  · rw [psi_of_le hb k,max_eq_left k]
  · rw [psi_of_abs_le (abs_le.mpr ⟨k,h⟩),max_eq_right k]

lemma psi_abs (E b : ℝ) : |psi E b| = min |E| |b| := by
  have f : |psi E b| = |psi (|E|) (|b|)| := by
    rcases le_total 0 E with he|he
    · rw [abs_of_nonneg he]
      rcases le_total 0 b with hb|hb
      · rw [abs_of_nonneg hb]
      · rw [abs_of_nonpos hb,psi_neg_right,abs_neg]
    · rw [abs_of_nonpos he,psi_neg_left,abs_neg]
      rcases le_total 0 b with hb|hb
      · rw [abs_of_nonneg hb]
      · rw [abs_of_nonpos hb,psi_neg_right,abs_neg]
  have h : 0 ≤ min |E| |b| := le_min (abs_nonneg _) (abs_nonneg _)
  rw [f,psi_pos_clip (abs_nonneg b),
    max_eq_right ((neg_nonpos.mpr (abs_nonneg b)).trans h),abs_of_nonneg h]

lemma psi_abs_le (E b : ℝ) : |psi E b| ≤ |b| := by rw [psi_abs]; exact min_le_right _ _

lemma psi_le (E b : ℝ) : psi E b ≤ |b| := (abs_le.mp (psi_abs_le E b)).2

lemma neg_le_psi (E b : ℝ) : -|b| ≤ psi E b := (abs_le.mp (psi_abs_le E b)).1

lemma psi_inner {E b : ℝ} (h : |psi E b| < b) : psi E b = E := by
  rw [psi_abs] at h
  apply psi_of_abs_le
  rcases min_lt_iff.mp h with e|e
  · exact e.le
  · exact False.elim ((not_lt_of_ge (le_abs_self b)) e)

lemma psi_inner_neg {E b : ℝ} (h : |psi E b| < -b) : psi E b = -E := by
  have e := psi_inner (E := E) (b := -b) (by rw [psi_neg_right,abs_neg]; exact h)
  rw [psi_neg_right] at e
  linarith only [e]

lemma psi_eq_top_iff {E b : ℝ} (hb : 0 < b) : psi E b = b ↔ b ≤ E := by
  refine ⟨fun h => ?_,psi_of_ge hb.le⟩
  rw [psi_pos_clip hb.le] at h
  by_contra! bad
  exact (max_lt (by linarith only [hb]) (lt_of_le_of_lt (min_le_left E b) bad)).ne h

lemma psi_eq_bot_iff {E b : ℝ} (hb : 0 < b) : psi E b = -b ↔ E ≤ -b := by
  refine ⟨fun h => ?_,psi_of_le hb.le⟩
  have e := (psi_eq_top_iff (E := -E) hb).mp (by rw [psi_neg_left,h,neg_neg])
  linarith only [e]

lemma half_abs_add_sub (E b : ℝ) : (|E+b| + |E-b|) / 2 = max |E| |b| := by
  have aux (x y : ℝ) (h : |x| ≤ |y|) : (|x+y| + |x-y|) / 2 = |y| := by
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy] at h ⊢
      obtain ⟨h₁,h₂⟩ := abs_le.mp h
      rw [abs_of_nonneg (show 0 ≤ x+y by linarith only [h₁]),
        abs_of_nonpos (sub_nonpos.mpr h₂)]
      ring
    · rw [abs_of_nonpos hy] at h ⊢
      obtain ⟨h₁,h₂⟩ := abs_le.mp h
      rw [abs_of_nonpos (show x+y ≤ 0 by linarith only [h₂]),
        abs_of_nonneg (show 0 ≤ x-y by linarith only [h₁])]
      ring
  rcases le_total |E| |b| with h|h
  · rw [max_eq_right h]
    exact aux E b h
  · rw [max_eq_left h,add_comm E b,abs_sub_comm E b]
    exact aux b E h

end MaxFive
end
end

/- ClipModel -/
section
noncomputable section
namespace MaxFive

lemma Shallow.neg_input {f : X → ℝ} (hf : Shallow f) : Shallow (fun x => f (-x)) := by
  simpa using hf.comp (-LinearMap.id : X →ₗ[ℝ] X)

lemma rel_odd (E b : ℝ) : rel (E+b) - rel (E-b) = b + psi E b := by
  rw [rel_abs,rel_abs,psi]
  ring

lemma rel_even (E b : ℝ) : rel (E+b) + rel (E-b) = E + max |E| |b| := by
  rw [rel_abs,rel_abs,← half_abs_add_sub]
  ring

namespace Gate
variable (a : Gate)

def E (x : X) : ℝ := (a.g x + a.g (-x)) / 2
def half : Form X := (1/2 : ℝ) • a.signedB

lemma E_shallow : Shallow a.E := by
  convert (a.sh.add a.sh.neg_input).mul (1/2) using 1
  funext x
  rw [E]
  ring

lemma E_even (x : X) : a.E (-x) = a.E x := by
  rw [E,E,neg_neg,add_comm]

lemma E_inv : Invariant a.E := by
  intro x t
  rw [E,E,a.shift,neg_add,← neg_smul,a.shift]

lemma half_apply (x : X) : a.half x = (1/2 : ℝ) * a.signedB x := rfl

lemma half_eq (x : X) : a.half x = a.s * (a.g x - a.g (-x)) / 2 := by
  rw [a.half_apply,a.signedB_apply,a.b_apply]
  ring

lemma half_unit : a.half unit5 = 0 := by rw [a.half_apply,a.signedB_unit,mul_zero]

lemma half_zero_iff (x : X) : a.half x = 0 ↔ a.signedB x = 0 := by
  rw [a.half_apply,mul_eq_zero]
  norm_num

lemma g_eq (x : X) : a.g x = a.E x + a.s * a.half x := by
  rw [E,a.half_eq]
  rcases a.sign with hs|hs <;> rw [hs] <;> ring

lemma g_neg_eq (x : X) : a.g (-x) = a.E x - a.s * a.half x := by
  rw [a.g_eq (-x),a.E_even,map_neg,mul_neg,sub_eq_add_neg]

lemma val_odd (x : X) :
    a.val x - a.val (-x) = a.half x + psi (a.E x) (a.half x) := by
  rw [val,val,a.g_eq x,a.g_neg_eq x]
  rcases a.sign with hs|hs
  · simp only [hs,one_mul]
    exact rel_odd _ _
  · simp only [hs,neg_one_mul,sub_neg_eq_add,← sub_eq_add_neg]
    rw [add_comm (-(rel _)),← sub_eq_add_neg]
    exact rel_odd _ _

lemma val_even (x : X) : a.val x + a.val (-x) =
    a.s * a.E x + a.s * max |a.E x| |a.half x| := by
  rw [val,val,a.g_eq x,a.g_neg_eq x,← mul_add,← mul_add]
  rcases a.sign with hs|hs
  · rw [hs,one_mul,one_mul,one_mul,rel_even]
  · rw [hs,neg_one_mul (a.half x),sub_neg_eq_add,← sub_eq_add_neg,add_comm (rel _),rel_even]

end Gate

namespace Single
variable (m : Single)

def center : Form X := m.oddL + m.u.half + m.v.half

def He (x : X) := m.R x + m.R (-x) + m.u.s * m.u.E x + m.v.s * m.v.E x

lemma center_unit : m.center unit5 = 2 := by
  simp only [center,LinearMap.add_apply,m.oddL_unit,Gate.half_unit,add_zero]

lemma He_shallow : Shallow m.He :=
  ((m.sh.add m.sh.neg_input).add (m.u.E_shallow.mul m.u.s)).add (m.v.E_shallow.mul m.v.s)

lemma He_even (x : X) : m.He (-x) = m.He x := by
  rw [He,He,neg_neg,m.u.E_even,m.v.E_even,add_comm (m.R (-x))]

theorem odd_eq (x : X) : peak5 x - peak5 (-x) =
    m.center x + psi (m.u.E x) (m.u.half x) + psi (m.v.E x) (m.v.half x) := by
  rw [m.eq x,m.eq (-x),center,LinearMap.add_apply,LinearMap.add_apply,
    oddL,m.sh.oddForm_apply]
  linarith only [m.u.val_odd x,m.v.val_odd x]

theorem even_eq (x : X) : peak5 x + peak5 (-x) =
    m.He x + m.u.s * max |m.u.E x| |m.u.half x| + m.v.s * max |m.v.E x| |m.v.half x| := by
  rw [m.eq x,m.eq (-x),He]
  linarith only [m.u.val_even x,m.v.val_even x]

theorem odd_u (x : X) (hv : m.v.half x = 0) :
    peak5 x - peak5 (-x) = m.center x + psi (m.u.E x) (m.u.half x) := by
  rw [m.odd_eq,hv,psi_zero_right,add_zero]

theorem odd_v (x : X) (hu : m.u.half x = 0) :
    peak5 x - peak5 (-x) = m.center x + psi (m.v.E x) (m.v.half x) := by
  rw [m.odd_eq,hu,psi_zero_right,add_zero]

end Single
end MaxFive
end
end

/- CoordinatesFour -/
section
noncomputable section
open Finset Module
namespace MaxFive

namespace OddCoords

open MaxSaturation (Vec peak)

variable {n : ℕ} [NeZero n]

lemma balanced (V : Submodule ℝ (Vec n)) (L : Form (Vec n))
    (h : ∀ x ∈ V, peak x - peak (-x) = L x) :
    ∀ x ∈ V ⊓ LinearMap.ker L, peak x = peak (-x) := by
  intro x hx
  exact sub_eq_zero.mp ((h x hx.1).trans hx.2)

omit [NeZero n] in
lemma detect_rank (V : Submodule ℝ (Vec n)) (L : Form (Vec n))
    (C : MaxSaturation.Coords (V ⊓ LinearMap.ker L)) :
    finrank ℝ V ≤ 1 + C.T.card := by
  let ev : Vec n →ₗ[ℝ] (↥C.T → ℝ) := LinearMap.pi fun i => LinearMap.proj i.val
  let H := (L.prod ev).comp V.subtype
  have ker (x : V) (hx : H x = 0) : x = 0 := by
    refine Subtype.ext (C.det.2 x ⟨x.property, ?_⟩ fun i hi => ?_)
    · exact congrArg Prod.fst hx
    · exact congrArg (fun z => z.2 ⟨i,hi⟩) hx
  have inj : Function.Injective H := fun x y hxy =>
    sub_eq_zero.mp (ker (x-y) (by rw [map_sub, hxy, sub_self]))
  simpa only [finrank_prod, finrank_pi, finrank_self, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective inj

lemma bound (V : Submodule ℝ (Vec n)) (L : Form (Vec n))
    (h : ∀ x ∈ V, peak x - peak (-x) = L x) :
    2 * finrank ℝ V ≤ n + 2 := by
  obtain ⟨C⟩ := MaxSaturation.coordinates _ (balanced V L h)
  have rank := detect_rank V L C
  have lim := C.limit
  omega

omit [NeZero n] in
lemma get_pair (V : Submodule ℝ (Vec n)) (L : Form (Vec n))
    (C : MaxSaturation.Coords (V ⊓ LinearMap.ker L))
    (hn : n ≤ 5) (hd : finrank ℝ V = 3) :
    C.T.card = 2 ∧ ∃ i j : C.T, i ≠ j ∧ ∀ k : C.T, k = i ∨ k = j := by
  have rank := detect_rank V L C
  have lim := C.limit
  have card : C.T.card = 2 := by omega
  obtain ⟨i,j,ne,all⟩ := Nat.card_eq_two_iff.mp
    (show Nat.card ↥C.T = 2 by simpa [Nat.card_eq_fintype_card] using card)
  exact ⟨card,i,j,ne,fun k => by
    have hk : k ∈ ({i,j} : Set ↥C.T) := all.symm ▸ Set.mem_univ k
    simpa using hk⟩

lemma diag_eval (V : Submodule ℝ (Vec n)) (L : Form (Vec n))
    (hu : (fun _ => (1 : ℝ)) ∈ V) (h : ∀ x ∈ V, peak x - peak (-x) = L x) :
    L (fun _ => 1) = 2 := by
  rw [← h _ hu, MaxSaturation.peak_eq (i := 0) (fun _ => le_rfl),
    MaxSaturation.peak_eq (i := 0) (fun _ => le_rfl)]
  norm_num

def lift (u v : Vec n) (c s t : ℝ) : Vec n :=
  c • (fun _ => (1 : ℝ)) + s • u + t • v

omit [NeZero n] in
lemma axes (V : Submodule ℝ (Vec n)) (L : Form (Vec n))
    (hu : (fun _ => (1 : ℝ)) ∈ V) (hL : L (fun _ => 1) = 2)
    (C : MaxSaturation.Coords (V ⊓ LinearMap.ker L))
    (i j : C.T) (ne : i ≠ j) (cov : ∀ k : C.T, k = i ∨ k = j) (x : Vec n) :
    x ∈ V ↔ ∃ c s t : ℝ, x = lift (C.dual i) (C.dual j) c s t := by
  constructor
  · intro hx
    let c := L x / 2
    let y := x - c • (fun _ => (1 : ℝ))
    have hy : y ∈ V ⊓ LinearMap.ker L := by
      refine ⟨V.sub_mem hx (V.smul_mem _ hu), LinearMap.mem_ker.mpr ?_⟩
      simp only [y, c, map_sub, map_smul, hL, smul_eq_mul]
      ring
    let W := V ⊓ LinearMap.ker L
    have decomp : y = y i.val • C.dual i + y j.val • C.dual j := by
      apply sub_eq_zero.mp
      refine C.det.2 _ (W.sub_mem hy (W.add_mem (W.smul_mem _ (C.mem i))
        (W.smul_mem _ (C.mem j)))) ?_
      intro k hk
      rcases cov ⟨k,hk⟩ with hki | hkj
      · rw [show k = i.val from congrArg Subtype.val hki]
        simp [C.eval, ne.symm]
      · rw [show k = j.val from congrArg Subtype.val hkj]
        simp [C.eval, ne]
    refine ⟨c,y i.val,y j.val,?_⟩
    rw [lift, add_assoc, ← decomp]
    exact (add_sub_cancel _ _).symm
  · rintro ⟨c,s,t,rfl⟩
    exact V.add_mem (V.add_mem (V.smul_mem _ hu) (V.smul_mem _ (C.mem i).1))
      (V.smul_mem _ (C.mem j).1)

omit [NeZero n] in
lemma eval_axes {W : Submodule ℝ (Vec n)} (C : MaxSaturation.Coords W)
    (i j : C.T) (ne : i ≠ j) (c s t : ℝ) :
    let x := lift (C.dual i) (C.dual j) c s t
    x i.val = c + s ∧ x (C.other i) = c - s ∧
      x j.val = c + t ∧ x (C.other j) = c - t := by
  simp [lift, C.eval, C.minus, ne, ne.symm, sub_eq_add_neg]

lemma perm4 {W : Submodule ℝ (Vec 4)} (C : MaxSaturation.Coords W)
    (card : C.T.card = 2) (i j : C.T) (cov : ∀ k : C.T, k = i ∨ k = j) :
    ∃ π : Equiv.Perm (Fin 4), π 0 = i.val ∧ π 1 = C.other i ∧
      π 2 = j.val ∧ π 3 = C.other j := by
  let f : Fin 4 → Fin 4 := ![i.val, C.other i, j.val, C.other j]
  have full : C.paired = univ := eq_univ_of_card _ (by rw [C.count,card]; simp)
  have surj : Function.Surjective f := by
    intro k
    obtain ⟨l,_,rfl⟩ := mem_image.mp (show k ∈ C.paired by rw [full]; simp)
    rcases l with l|l
    · rcases cov l with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨2,rfl⟩
    · rcases cov l with rfl|rfl
      · exact ⟨1,rfl⟩
      · exact ⟨3,rfl⟩
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨surj,rfl⟩),rfl,rfl,rfl,rfl⟩

end OddCoords

theorem oddPeak4_finrank_le (V : Submodule ℝ (Fin 4 → ℝ)) (L : Form (Fin 4 → ℝ))
    (h : ∀ x ∈ V, MaxSaturation.peak x - MaxSaturation.peak (-x) = L x) :
    finrank ℝ V ≤ 3 := by
  have rank : 2 * finrank ℝ V ≤ 4 + 2 := OddCoords.bound V L h
  omega

theorem oddPeak4_coordinates (V : Submodule ℝ (Fin 4 → ℝ)) (L : Form (Fin 4 → ℝ))
    (hu : (fun _ => (1 : ℝ)) ∈ V)
    (h : ∀ x ∈ V, MaxSaturation.peak x - MaxSaturation.peak (-x) = L x)
    (hd : finrank ℝ V = 3) :
    ∃ π : Equiv.Perm (Fin 4), ∀ x : Fin 4 → ℝ, x ∈ V ↔ ∃ c s t : ℝ,
      x (π 0) = c + s ∧ x (π 1) = c - s ∧ x (π 2) = c + t ∧ x (π 3) = c - t := by
  obtain ⟨C⟩ := MaxSaturation.coordinates _ (OddCoords.balanced V L h)
  obtain ⟨card,i,j,ne,cov⟩ := OddCoords.get_pair V L C (by norm_num) hd
  obtain ⟨π,h0,h1,h2,h3⟩ := OddCoords.perm4 C card i j cov
  refine ⟨π,fun x => ?_⟩
  rw [OddCoords.axes V L hu (OddCoords.diag_eval V L hu h) C i j ne cov]
  constructor
  · rintro ⟨c,s,t,rfl⟩
    rw [h0,h1,h2,h3]
    exact ⟨c,s,t,OddCoords.eval_axes C i j ne c s t⟩
  · rintro ⟨c,s,t,x0,x1,x2,x3⟩
    obtain ⟨a,b,d,e⟩ := OddCoords.eval_axes C i j ne c s t
    refine ⟨c,s,t,?_⟩
    ext k
    obtain ⟨l,rfl⟩ := π.surjective k
    fin_cases l
    · exact x0.trans ((congrArg _ h0).trans a).symm
    · exact x1.trans ((congrArg _ h1).trans b).symm
    · exact x2.trans ((congrArg _ h2).trans d).symm
    · exact x3.trans ((congrArg _ h3).trans e).symm

namespace OddCoords

open MaxSaturation (peak Vec)

variable {n : ℕ} [NeZero n]

lemma peak_shift (x : Vec n) (t : ℝ) :
    peak (x + t • (fun _ => (1 : ℝ))) = peak x + t := by
  obtain ⟨i,hi⟩ := MaxSaturation.peak_at x
  let y : Vec n := x + t • (fun _ => (1 : ℝ))
  have hw : ∀ j, y j ≤ y i :=
    fun j => add_le_add ((MaxSaturation.peak_ge x j).trans_eq hi) le_rfl
  change peak y = _
  rw [MaxSaturation.peak_eq hw, hi]
  simp [y]

lemma odd_shift (x : Vec n) (t : ℝ) :
    peak (x + t • (fun _ => (1 : ℝ))) - peak (-(x + t • (fun _ => (1 : ℝ)))) =
      peak x - peak (-x) + 2 * t := by
  rw [peak_shift, neg_add, ← neg_smul, peak_shift]
  ring

/-- A linearity hyperplane in four variables must contain the diagonal.
Otherwise its translates extend the linear formula to the whole space. -/
lemma diag_mem (D L : Form (Fin 4 → ℝ))
    (h : ∀ x ∈ LinearMap.ker D, peak x - peak (-x) = L x) :
    (fun _ => (1 : ℝ)) ∈ LinearMap.ker D := by
  let u : Fin 4 → ℝ := fun _ => 1
  change D u = 0
  by_contra ne
  let F : Form (Fin 4 → ℝ) := L + ((2 - L u) / D u) • D
  have whole (x : Fin 4 → ℝ) (_ : x ∈ (⊤ : Submodule ℝ (Fin 4 → ℝ))) :
      peak x - peak (-x) = F x := by
    let t := -(D x / D u)
    have mem : x + t • u ∈ LinearMap.ker D := by
      rw [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul]
      simp only [t, neg_mul, div_mul_cancel₀ _ ne, add_neg_cancel]
    have eq := h _ mem
    rw [odd_shift, map_add, map_smul, smul_eq_mul] at eq
    change peak x - peak (-x) + 2 * t = L x + t * L u at eq
    rw [show F x = L x + (2 - L u) / D u * D x from rfl]
    dsimp only [t] at eq
    simp only [div_eq_mul_inv] at eq ⊢
    linarith only [eq]
  have rank := oddPeak4_finrank_le ⊤ F whole
  norm_num [finrank_pi] at rank

lemma odd_of_pairs (x : Vec n) (c : ℝ) (h : ∀ i, ∃ j, x i + x j = c) :
    peak x - peak (-x) = c := by
  obtain ⟨i,hi⟩ := MaxSaturation.peak_at x
  obtain ⟨j,hj⟩ := MaxSaturation.peak_at (-x)
  obtain ⟨i',hi'⟩ := h i
  obtain ⟨j',hj'⟩ := h j
  have lo := MaxSaturation.peak_ge (-x) i'
  have up := MaxSaturation.peak_ge x j'
  simp only [Pi.neg_apply] at lo hj
  linarith

lemma pair_formula (D L : Form (Fin 4 → ℝ))
    (h : ∀ x ∈ LinearMap.ker D, peak x - peak (-x) = L x) :
    ∃ π : Equiv.Perm (Fin 4), ∀ x, D x = 0 →
      x (π 0) + x (π 1) = L x ∧ x (π 2) + x (π 3) = L x := by
  have hd : finrank ℝ (LinearMap.ker D) = 3 := by
    have low : finrank ℝ (LinearMap.range D) ≤ 1 := by
      simpa using (LinearMap.range D).finrank_le
    have eq := D.finrank_range_add_finrank_ker
    simp only [finrank_pi, Fintype.card_fin] at eq
    have hi := oddPeak4_finrank_le _ L h
    omega
  obtain ⟨π,hπ⟩ := oddPeak4_coordinates _ L (diag_mem D L h) h hd
  refine ⟨π,fun x hx => ?_⟩
  obtain ⟨c,s,t,h0,h1,h2,h3⟩ := (hπ x).mp hx
  have f : ∀ i, ∃ j, x i + x j = 2 * c := by
    intro i
    obtain ⟨k,rfl⟩ := π.surjective i
    fin_cases k
    · exact ⟨π 1,by change x (π 0) + x (π 1) = _; linarith⟩
    · exact ⟨π 0,by change x (π 1) + x (π 0) = _; linarith⟩
    · exact ⟨π 3,by change x (π 2) + x (π 3) = _; linarith⟩
    · exact ⟨π 2,by change x (π 3) + x (π 2) = _; linarith⟩
  rw [← h x hx, odd_of_pairs x _ f]
  constructor <;> linarith

lemma multiple {E : Type} [AddCommGroup E] [Module ℝ E] (D T F : Form E)
    (h : ∀ x, D x = 0 → T x = 0 ∧ F x = 0) (u : E) (hu : T u = 1) (x : E) :
    F x = F u * T x := by
  have ne : D u ≠ 0 := by
    intro hz
    exact one_ne_zero (hu.symm.trans (h u hz).1)
  obtain ⟨eqT,eqF⟩ := h (D u • x - D x • u) (by
    simp only [map_sub,map_smul,smul_eq_mul]; ring)
  simp only [map_sub, map_smul, smul_eq_mul, hu, mul_one, sub_eq_zero] at eqT eqF
  apply mul_left_cancel₀ ne
  rw [eqF, mul_left_comm, eqT, mul_comm]

lemma probes (π : Equiv.Perm (Fin 4)) :
    ∃ u v : Fin 4 → ℝ,
      u (π 0) + u (π 1) = 1 ∧ u (π 2) + u (π 3) = 0 ∧ peak u - peak (-u) = 1 ∧
      v (π 0) + v (π 1) = 1 ∧ v (π 2) + v (π 3) = 0 ∧ peak v - peak (-v) = 0 := by
  let u : Fin 4 → ℝ := fun i => ![(2 : ℝ),-1,0,0] (π.symm i)
  let v : Fin 4 → ℝ := fun i => ![(1 : ℝ),0,1,-1] (π.symm i)
  have a : peak u = u (π 0) := by
    apply MaxSaturation.peak_eq
    intro i
    obtain ⟨k,rfl⟩ := π.surjective i
    fin_cases k <;> norm_num [u]
  have b : peak (-u) = (-u) (π 1) := by
    apply MaxSaturation.peak_eq
    intro i
    obtain ⟨k,rfl⟩ := π.surjective i
    fin_cases k <;> norm_num [u]
  have c : peak v = v (π 0) := by
    apply MaxSaturation.peak_eq
    intro i
    obtain ⟨k,rfl⟩ := π.surjective i
    fin_cases k <;> norm_num [v]
  have d : peak (-v) = (-v) (π 3) := by
    apply MaxSaturation.peak_eq
    intro i
    obtain ⟨k,rfl⟩ := π.surjective i
    fin_cases k <;> norm_num [v]
  refine ⟨u,v,?_⟩
  rw [a,b,c,d]
  norm_num [u,v]

lemma pencil (P Q : Form (Fin 4 → ℝ)) (π : Equiv.Perm (Fin 4))
    (pair : ∀ x, (P-Q) x = 0 →
      x (π 0) + x (π 1) = P x ∧ x (π 2) + x (π 3) = P x)
    (h : ∀ x, min (P x) (Q x) ≤ peak x - peak (-x) ∧
      peak x - peak (-x) ≤ max (P x) (Q x)) :
    ∃ p q : ℝ, 1 ≤ max p q ∧ min p q ≤ 0 ∧
      (∀ x, P x = (x (π 2) + x (π 3)) + p * ((x (π 0) + x (π 1)) - (x (π 2) + x (π 3)))) ∧
      (∀ x, Q x = (x (π 2) + x (π 3)) + q * ((x (π 0) + x (π 1)) - (x (π 2) + x (π 3)))) := by
  let atIdx (i : Fin 4) : Form (Fin 4 → ℝ) := LinearMap.proj (π i)
  let A := atIdx 0 + atIdx 1
  let B := atIdx 2 + atIdx 3
  have dep (x) (hx : (P-Q) x = 0) :
      (A-B) x = 0 ∧ (P-B) x = 0 ∧ (Q-B) x = 0 := by
    obtain ⟨ha,hb⟩ := pair x hx
    change A x = P x at ha
    change B x = P x at hb
    simp only [LinearMap.sub_apply, sub_eq_zero] at hx ⊢
    exact ⟨ha.trans hb.symm, hb.symm, hx.symm.trans hb.symm⟩
  obtain ⟨u,v,au,bu,hu,av,bv,hv⟩ := probes π
  change A u = 1 at au
  change B u = 0 at bu
  change A v = 1 at av
  change B v = 0 at bv
  have tu : (A-B) u = 1 := by rw [LinearMap.sub_apply, au, bu, sub_zero]
  have fit (F : Form (Fin 4 → ℝ)) (hf : ∀ x, (P-Q) x = 0 → (F-B) x = 0) (x) :
      F x = B x + F u * (A x - B x) := by
    have eq := multiple (P-Q) (A-B) (F-B) (fun y hy => ⟨(dep y hy).1,hf y hy⟩) u tu x
    simp only [LinearMap.sub_apply,bu,sub_zero] at eq
    linarith only [eq]
  have hp := fit P fun x hx => (dep x hx).2.1
  have hq := fit Q fun x hx => (dep x hx).2.2
  have hi := (h u).2
  have lo := (h v).1
  rw [hu] at hi
  rw [hv,hp v,hq v,av,bv,sub_zero,mul_one,mul_one,zero_add,zero_add] at lo
  exact ⟨P u,Q u,hi,lo,hp,hq⟩

end OddCoords

/-- The two forms must bracket both endpoint pair sums in the same pencil. -/
theorem oddPeak4_sandwich (P Q : Form (Fin 4 → ℝ))
    (h : ∀ x, min (P x) (Q x) ≤ MaxSaturation.peak x - MaxSaturation.peak (-x) ∧
      MaxSaturation.peak x - MaxSaturation.peak (-x) ≤ max (P x) (Q x)) :
    ∃ (π : Equiv.Perm (Fin 4)) (p q : ℝ), 1 ≤ p ∧ q ≤ 0 ∧
      (∀ x, P x = (x (π 2) + x (π 3)) + p * ((x (π 0) + x (π 1)) - (x (π 2) + x (π 3)))) ∧
      (∀ x, Q x = (x (π 2) + x (π 3)) + q * ((x (π 0) + x (π 1)) - (x (π 2) + x (π 3)))) := by
  have eq (x) (hx : x ∈ LinearMap.ker (P-Q)) :
      MaxSaturation.peak x - MaxSaturation.peak (-x) = P x := by
    have e : Q x = P x := (sub_eq_zero.mp (show P x - Q x = 0 from hx)).symm
    have hh := h x
    rw [e,min_self,max_self] at hh
    exact le_antisymm hh.2 hh.1
  obtain ⟨π,pair⟩ := OddCoords.pair_formula (P-Q) P eq
  obtain ⟨p,q,hi,lo,hp,hq⟩ := OddCoords.pencil P Q π pair h
  rcases le_total q p with hqp|hpq
  · rw [max_eq_left hqp] at hi
    rw [min_eq_right hqp] at lo
    exact ⟨π,p,q,hi,lo,hp,hq⟩
  rw [max_eq_right hpq] at hi
  rw [min_eq_left hpq] at lo
  let τ : Equiv.Perm (Fin 4) := (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)
  refine ⟨τ.trans π,1-p,1-q,by linarith,by linarith,?_,?_⟩
  · intro x
    change P x = (x (π 0) + x (π 1)) + (1-p) *
      ((x (π 2) + x (π 3)) - (x (π 0) + x (π 1)))
    rw [hp]
    ring
  · intro x
    change Q x = (x (π 0) + x (π 1)) + (1-q) *
      ((x (π 2) + x (π 3)) - (x (π 0) + x (π 1)))
    rw [hq]
    ring

end MaxFive
end
end

/- Coordinates -/
section
noncomputable section
open Finset Module
namespace MaxFive

namespace OddCoords

lemma perm5 {W : Submodule ℝ X} (C : MaxSaturation.Coords W)
    (card : C.T.card = 2) (i j : C.T) (cov : ∀ k : C.T, k = i ∨ k = j) :
    ∃ π : Equiv.Perm (Fin 5), π 0 = i.val ∧ π 1 = C.other i ∧
      π 2 = j.val ∧ π 3 = C.other j := by
  obtain ⟨e,cover⟩ := C.spare (by rw [card])
  let f : Fin 5 → Fin 5 := ![i.val, C.other i, j.val, C.other j, e]
  have surj : Function.Surjective f := by
    intro k
    rcases cover k with rfl | ⟨l,hl⟩
    · exact ⟨4,rfl⟩
    rcases cov l with rfl | rfl
    · rcases hl with rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rcases hl with rfl | rfl
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨surj,rfl⟩),rfl,rfl,rfl,rfl⟩

lemma signed (a : ℝ) : ∃ s : ℝ, -1 ≤ s ∧ s ≤ 1 ∧ a * s = |a| := by
  rcases le_total 0 a with ha|ha
  · exact ⟨1,by norm_num,le_rfl,by rw [abs_of_nonneg ha,mul_one]⟩
  · exact ⟨-1,le_rfl,by norm_num,by rw [abs_of_nonpos ha,mul_neg_one]⟩

/-- Evaluate the spare coordinate at a signed corner of the square. All
opposite coordinates are at most one there, including the spare itself. -/
lemma diamond (π : Equiv.Perm (Fin 5)) (α β : ℝ)
    (h : ∀ s t : ℝ, ∃ x : X, peak5 x = peak5 (-x) ∧
      x (π 0) = s ∧ x (π 1) = -s ∧ x (π 2) = t ∧ x (π 3) = -t ∧
      x (π 4) = α * s + β * t) :
    |α| + |β| ≤ 1 := by
  obtain ⟨s,ls,us,hs⟩ := signed α
  obtain ⟨t,lt,ut,ht⟩ := signed β
  obtain ⟨x,bal,h0,h1,h2,h3,h4⟩ := h s t
  rw [hs,ht] at h4
  have upper : peak5 (-x) ≤ 1 := by
    apply sup'_le
    intro i _
    obtain ⟨k,rfl⟩ := π.surjective i
    rw [Pi.neg_apply]
    fin_cases k
    · change -x (π 0) ≤ 1
      rw [h0]
      linarith only [ls]
    · change -x (π 1) ≤ 1
      rw [h1,neg_neg]
      exact us
    · change -x (π 2) ≤ 1
      rw [h2]
      linarith only [lt]
    · change -x (π 3) ≤ 1
      rw [h3,neg_neg]
      exact ut
    · change -x (π 4) ≤ 1
      rw [h4]
      linarith only [abs_nonneg α,abs_nonneg β]
  rw [← h4]
  exact ((peak5_ge x _).trans_eq bal).trans upper

lemma eval_spare (u v : X) (c s t : ℝ) (e : Fin 5) :
    lift u v c s t e = c + u e * s + v e * t := by
  simp only [lift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end OddCoords

theorem oddPeak5_finrank_le (V : Submodule ℝ X) (L : Form X)
    (h : ∀ x ∈ V, peak5 x - peak5 (-x) = L x) :
    finrank ℝ V ≤ 3 := by
  have rank : 2 * finrank ℝ V ≤ 5 + 2 := OddCoords.bound V L h
  omega

/-- Every three-dimensional equality space containing the diagonal is
a pair of opposite axes with a fifth coordinate in their closed diamond. -/
theorem oddPeak5_coordinates (V : Submodule ℝ X) (L : Form X) (hu : unit5 ∈ V)
    (h : ∀ x ∈ V, peak5 x - peak5 (-x) = L x) (hd : finrank ℝ V = 3) :
    ∃ (π : Equiv.Perm (Fin 5)) (α β : ℝ), |α| + |β| ≤ 1 ∧
      ∀ x : X, x ∈ V ↔ ∃ c s t : ℝ,
        x (π 0) = c + s ∧ x (π 1) = c - s ∧
        x (π 2) = c + t ∧ x (π 3) = c - t ∧ x (π 4) = c + α * s + β * t := by
  let W := V ⊓ LinearMap.ker L
  have bal : ∀ x ∈ W, peak5 x = peak5 (-x) := OddCoords.balanced V L h
  obtain ⟨C⟩ := MaxSaturation.coordinates W bal
  obtain ⟨card,i,j,ne,cov⟩ := OddCoords.get_pair V L C (le_refl _) hd
  obtain ⟨π,h0,h1,h2,h3⟩ := OddCoords.perm5 C card i j cov
  let α := C.dual i (π 4)
  let β := C.dual j (π 4)
  have eval (c s t : ℝ) :
      let x := OddCoords.lift (C.dual i) (C.dual j) c s t
      x (π 0) = c + s ∧ x (π 1) = c - s ∧ x (π 2) = c + t ∧
        x (π 3) = c - t ∧ x (π 4) = c + α * s + β * t := by
    rw [h0,h1,h2,h3]
    obtain ⟨a,b,d,e⟩ := OddCoords.eval_axes C i j ne c s t
    exact ⟨a,b,d,e,OddCoords.eval_spare _ _ _ _ _ _⟩
  refine ⟨π,α,β,OddCoords.diamond π α β ?_,fun x => ?_⟩
  · intro s t
    let z := OddCoords.lift (C.dual i) (C.dual j) 0 s t
    have hz : z ∈ W := by
      simp only [z,OddCoords.lift,zero_smul,zero_add]
      exact W.add_mem (W.smul_mem _ (C.mem i)) (W.smul_mem _ (C.mem j))
    exact ⟨z,bal z hz,by simpa only [zero_add,zero_sub] using eval 0 s t⟩
  rw [OddCoords.axes V L hu (OddCoords.diag_eval V L hu h) C i j ne cov]
  constructor
  · rintro ⟨c,s,t,rfl⟩
    exact ⟨c,s,t,eval c s t⟩
  · rintro ⟨c,s,t,x0,x1,x2,x3,x4⟩
    obtain ⟨a,b,d,e,f⟩ := eval c s t
    refine ⟨c,s,t,?_⟩
    ext k
    obtain ⟨l,rfl⟩ := π.surjective k
    fin_cases l
    · exact x0.trans a.symm
    · exact x1.trans b.symm
    · exact x2.trans d.symm
    · exact x3.trans e.symm
    · exact x4.trans f.symm

end MaxFive
end
end

/- OddCoordinates -/
section
noncomputable section
open Module

namespace MaxFive.OddData
variable (o : OddData)

def V : Submodule ℝ X := LinearMap.ker (o.u.prod o.v)

theorem mem_V (x : X) : x ∈ o.V ↔ o.u x = 0 ∧ o.v x = 0 := by
  rw [V, LinearMap.mem_ker]
  exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
    fun h => Prod.ext h.1 h.2⟩

theorem unit_mem : unit5 ∈ o.V := (o.mem_V _).mpr ⟨o.u_unit,o.v_unit⟩

theorem odd_on_V (x : X) (hx : x ∈ o.V) : peak5 x - peak5 (-x) = o.L x := by
  obtain ⟨hu,hv⟩ := (o.mem_V x).mp hx
  exact o.kernel_eq x hu hv

theorem finrank_V : finrank ℝ o.V = 3 := by
  have hi := oddPeak5_finrank_le o.V o.L o.odd_on_V
  have lo := (LinearMap.range (o.u.prod o.v)).finrank_le
  have eq := (o.u.prod o.v).finrank_range_add_finrank_ker
  rw [← V] at eq
  simp only [finrank_pi, Fintype.card_fin, finrank_prod, finrank_self] at eq lo
  omega

theorem surjective : Function.Surjective (o.u.prod o.v) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have eq := (o.u.prod o.v).finrank_range_add_finrank_ker
  rw [← V, o.finrank_V] at eq
  simp only [finrank_pi, Fintype.card_fin, finrank_prod, finrank_self] at eq ⊢
  omega

theorem exists_values (a b : ℝ) : ∃ x, o.u x = a ∧ o.v x = b := by
  obtain ⟨x,hx⟩ := o.surjective (a,b)
  exact ⟨x,congrArg Prod.fst hx,congrArg Prod.snd hx⟩

theorem exists_axes : ∃ x y, o.u x = 1 ∧ o.v x = 0 ∧ o.u y = 0 ∧ o.v y = 1 := by
  obtain ⟨x,hx,kx⟩ := o.exists_values 1 0
  obtain ⟨y,hy,ky⟩ := o.exists_values 0 1
  exact ⟨x,y,hx,kx,hy,ky⟩

theorem independent : LinearIndependent ℝ ![o.u,o.v] := by
  obtain ⟨x,y,hx,kx,hy,ky⟩ := o.exists_axes
  rw [linearIndependent_fin2]
  change o.v ≠ 0 ∧ ∀ a : ℝ, a • o.v ≠ o.u
  constructor
  · intro h
    rw [h,LinearMap.zero_apply] at ky
    exact zero_ne_one ky
  · intro a h
    have e := LinearMap.congr_fun h x
    rw [LinearMap.smul_apply,smul_eq_mul,kx,mul_zero,hx] at e
    exact zero_ne_one e

theorem decompose (f : Form X) (hf : ∀ x ∈ o.V, f x = 0)
    {a b : X} (ha : o.u a = 1) (ka : o.v a = 0) (hb : o.u b = 0) (kb : o.v b = 1)
    (x : X) : f x = f a * o.u x + f b * o.v x := by
  have hz : x - o.u x • a - o.v x • b ∈ o.V := by
    rw [o.mem_V]
    simp only [map_sub, map_smul, smul_eq_mul, ha, ka, hb, kb]
    constructor <;> ring
  have h := hf _ hz
  simp only [map_sub,map_smul,smul_eq_mul] at h
  linarith only [h]

theorem coordinates :
    ∃ (π : Equiv.Perm (Fin 5)) (α β : ℝ), |α| + |β| ≤ 1 ∧
      ∀ x : X, x ∈ o.V ↔ ∃ c s t : ℝ,
        x (π 0) = c + s ∧ x (π 1) = c - s ∧
        x (π 2) = c + t ∧ x (π 3) = c - t ∧ x (π 4) = c + α * s + β * t :=
  oddPeak5_coordinates o.V o.L o.unit_mem o.odd_on_V o.finrank_V

theorem spare_le {α β : ℝ} (h : |α| + |β| ≤ 1) (s t : ℝ) :
    |α * s + β * t| ≤ max |s| |t| := by
  let r := max |s| |t|
  have hs : |s| ≤ r := le_max_left _ _
  have ht : |t| ≤ r := le_max_right _ _
  calc
    _ ≤ |α * s| + |β * t| := abs_add_le _ _
    _ = |α| * |s| + |β| * |t| := by rw [abs_mul,abs_mul]
    _ ≤ |α| * r + |β| * r := add_le_add
      (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
    _ = (|α| + |β|) * r := (add_mul _ _ _).symm
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right h ((abs_nonneg _).trans hs)
    _ = r := one_mul _

theorem peak_of_coordinates (π : Equiv.Perm (Fin 5)) {x : X} {c s t : ℝ}
    (e₀ : x (π 0) = c + s) (e₁ : x (π 1) = c - s)
    (e₂ : x (π 2) = c + t) (e₃ : x (π 3) = c - t)
    (e₄ : x (π 4) ≤ c + max |s| |t|) : peak5 x = c + max |s| |t| := by
  have hs := abs_le.mp (le_max_left |s| |t|)
  have ht := abs_le.mp (le_max_right |s| |t|)
  apply le_antisymm
  · obtain ⟨i,hi⟩ := peak5_at x
    obtain ⟨j,rfl⟩ := π.surjective i
    rw [hi]
    fin_cases j
    · exact e₀.trans_le (add_le_add_right hs.2 _)
    · exact e₁.trans_le (by linarith only [hs.1])
    · exact e₂.trans_le (add_le_add_right ht.2 _)
    · exact e₃.trans_le (by linarith only [ht.1])
    · exact e₄
  · apply le_sub_iff_add_le'.mp
    apply max_le
    · rw [abs_le]
      constructor <;> linarith only [peak5_ge x (π 0),peak5_ge x (π 1),e₀,e₁]
    · rw [abs_le]
      constructor <;> linarith only [peak5_ge x (π 2),peak5_ge x (π 3),e₂,e₃]

theorem values (π : Equiv.Perm (Fin 5)) {α β : ℝ} (h : |α| + |β| ≤ 1)
    {x : X} (hx : x ∈ o.V) {c s t : ℝ}
    (e₀ : x (π 0) = c + s) (e₁ : x (π 1) = c - s)
    (e₂ : x (π 2) = c + t) (e₃ : x (π 3) = c - t)
    (e₄ : x (π 4) = c + α * s + β * t) :
    peak5 x = c + max |s| |t| ∧ peak5 (-x) = -c + max |s| |t| ∧ o.L x = 2*c := by
  obtain ⟨lo,hi⟩ := abs_le.mp (spare_le h s t)
  have hp := peak_of_coordinates π e₀ e₁ e₂ e₃ (by linarith only [e₄,hi])
  have hn : peak5 (-x) = -c + max |s| |t| := by
    have eq := peak_of_coordinates π (x := -x) (c := -c) (s := -s) (t := -t)
      (by rw [Pi.neg_apply,e₀]; ring) (by rw [Pi.neg_apply,e₁]; ring)
      (by rw [Pi.neg_apply,e₂]; ring) (by rw [Pi.neg_apply,e₃]; ring)
      (by rw [Pi.neg_apply,abs_neg,abs_neg]; linarith only [e₄,lo])
    simpa only [abs_neg] using eq
  exact ⟨hp,hn,by linarith only [hp,hn,o.odd_on_V x hx]⟩

theorem coordinates_values :
    ∃ (π : Equiv.Perm (Fin 5)) (α β : ℝ), |α| + |β| ≤ 1 ∧
      ∀ x : X, x ∈ o.V ↔ ∃ c s t : ℝ,
        x (π 0) = c + s ∧ x (π 1) = c - s ∧
        x (π 2) = c + t ∧ x (π 3) = c - t ∧ x (π 4) = c + α * s + β * t ∧
        peak5 x = c + max |s| |t| ∧ peak5 (-x) = -c + max |s| |t| ∧ o.L x = 2*c := by
  obtain ⟨π,α,β,h,coord⟩ := o.coordinates
  refine ⟨π,α,β,h,fun x => ⟨fun hx => ?_,?_⟩⟩
  · obtain ⟨c,s,t,a,b,d,e,f⟩ := (coord x).mp hx
    exact ⟨c,s,t,a,b,d,e,f,o.values π h hx a b d e f⟩
  · rintro ⟨c,s,t,a,b,d,e,f,_⟩
    exact (coord x).mpr ⟨c,s,t,a,b,d,e,f⟩

end MaxFive.OddData
end
end

/- Chart -/
section
noncomputable section
open Finset
namespace MaxFive

abbrev ChartSpec (o : OddData) (π : Equiv.Perm (Fin 5)) (α β : ℝ) : Prop :=
  ∀ x : X, x ∈ o.V ↔ ∃ c s t : ℝ,
    x (π 0) = c + s ∧ x (π 1) = c - s ∧
    x (π 2) = c + t ∧ x (π 3) = c - t ∧ x (π 4) = c + α * s + β * t

namespace ChartSpec

variable {o : OddData} {π : Equiv.Perm (Fin 5)} {α β : ℝ}

theorem flip (h : ChartSpec o π α β) : ∃ ρ, ChartSpec o ρ (-α) β := by
  refine ⟨(Equiv.swap (0 : Fin 5) 1).trans π,fun x => ?_⟩
  change x ∈ o.V ↔ ∃ c s t : ℝ, x (π 1) = c + s ∧ x (π 0) = c - s ∧
    x (π 2) = c + t ∧ x (π 3) = c - t ∧ x (π 4) = c + -α * s + β * t
  rw [h x]
  constructor <;> rintro ⟨c,s,t,a,b,d,e,f⟩
  · exact ⟨c,-s,t,by rw [b]; ring,by rw [a]; ring,d,e,by rw [f]; ring⟩
  · exact ⟨c,-s,t,by rw [b]; ring,by rw [a]; ring,d,e,by rw [f]; ring⟩

theorem exchange (h : ChartSpec o π α β) : ∃ ρ, ChartSpec o ρ β α := by
  let τ : Equiv.Perm (Fin 5) := (Equiv.swap (0 : Fin 5) 2).trans (Equiv.swap 1 3)
  refine ⟨τ.trans π,fun x => ?_⟩
  change x ∈ o.V ↔ ∃ c s t : ℝ, x (π 2) = c + s ∧ x (π 3) = c - s ∧
    x (π 0) = c + t ∧ x (π 1) = c - t ∧ x (π 4) = c + β * s + α * t
  rw [h x]
  constructor <;> rintro ⟨c,s,t,a,b,d,e,f⟩ <;>
    exact ⟨c,t,s,d,e,a,b,by rw [f]; ring⟩

theorem orient (h : ChartSpec o π α β) : ∃ ρ, ChartSpec o ρ |α| β := by
  rcases le_total 0 α with pos|neg
  · rw [abs_of_nonneg pos]
    exact ⟨π,h⟩
  rw [abs_of_nonpos neg]
  exact h.flip

end ChartSpec

theorem OddData.normalized (o : OddData) :
    ∃ (π : Equiv.Perm (Fin 5)) (α β : ℝ), 0 ≤ β ∧ β ≤ α ∧ α + β ≤ 1 ∧
      ChartSpec o π α β := by
  obtain ⟨π,α,β,bound,h⟩ := o.coordinates
  obtain ⟨ρ,hρ⟩ := ChartSpec.orient h
  obtain ⟨τ,hτ⟩ := hρ.exchange
  obtain ⟨σ,hσ⟩ := hτ.orient
  rcases le_total |α| |β| with ab|ba
  · exact ⟨σ,|β|,|α|,abs_nonneg _,ab,by rw [add_comm]; exact bound,hσ⟩
  obtain ⟨η,hη⟩ := hσ.exchange
  exact ⟨η,|α|,|β|,abs_nonneg _,ba,bound,hη⟩

structure Chart (o : OddData) where
  π : Equiv.Perm (Fin 5)
  α : ℝ
  β : ℝ
  beta_nonneg : 0 ≤ β
  beta_le_alpha : β ≤ α
  sum_le : α + β ≤ 1
  mem : ChartSpec o π α β

theorem OddData.exists_chart (o : OddData) : Nonempty (Chart o) := by
  obtain ⟨π,α,β,hb,hba,hs,h⟩ := o.normalized
  exact ⟨π,α,β,hb,hba,hs,h⟩

namespace Chart

variable {o : OddData} (C : Chart o)

theorem alpha_nonneg : 0 ≤ C.α := C.beta_nonneg.trans C.beta_le_alpha
theorem alpha_le_one : C.α ≤ 1 := by linarith only [C.beta_nonneg,C.sum_le]
theorem beta_le_half : C.β ≤ 1/2 := by linarith only [C.beta_le_alpha,C.sum_le]
theorem beta_zero (ha : C.α = 1) : C.β = 0 := by
  linarith only [C.beta_nonneg,C.sum_le,ha]

theorem diamond : |C.α| + |C.β| ≤ 1 := by
  rw [abs_of_nonneg C.alpha_nonneg,abs_of_nonneg C.beta_nonneg]
  exact C.sum_le

def raw (a b d e f : ℝ) : X := fun i => ![a,b,d,e,f] (C.π.symm i)

theorem ext {x y : X} (h0 : x (C.π 0) = y (C.π 0)) (h1 : x (C.π 1) = y (C.π 1))
    (h2 : x (C.π 2) = y (C.π 2)) (h3 : x (C.π 3) = y (C.π 3))
    (h4 : x (C.π 4) = y (C.π 4)) : x = y := by
  funext i
  obtain ⟨k,rfl⟩ := C.π.surjective i
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem peak_raw (a b d e f : ℝ) :
    peak5 (C.raw a b d e f) = max (max (max a b) (max d e)) f := by
  let x := C.raw a b d e f
  apply le_antisymm
  · apply sup'_le
    intro i _
    obtain ⟨k,rfl⟩ := C.π.surjective i
    fin_cases k <;> simp [raw]
  · have h (k : Fin 5) := peak5_ge x (C.π k)
    refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) ?_
    · simpa [x,raw] using h 0
    · simpa [x,raw] using h 1
    · simpa [x,raw] using h 2
    · simpa [x,raw] using h 3
    · simpa [x,raw] using h 4

def x (c δ s t z : ℝ) : X :=
  C.raw (c + (δ + s)) (c + (δ - s)) (c + (-δ + t)) (c + (-δ - t))
    (c + (z + C.α * s + C.β * t))

theorem x0 (c δ s t z : ℝ) : C.x c δ s t z (C.π 0) = c + (δ + s) := by simp [x,raw]
theorem x1 (c δ s t z : ℝ) : C.x c δ s t z (C.π 1) = c + (δ - s) := by simp [x,raw]
theorem x2 (c δ s t z : ℝ) : C.x c δ s t z (C.π 2) = c + (-δ + t) := by simp [x,raw]
theorem x3 (c δ s t z : ℝ) : C.x c δ s t z (C.π 3) = c + (-δ - t) := by simp [x,raw]
theorem x4 (c δ s t z : ℝ) :
    C.x c δ s t z (C.π 4) = c + (z + C.α * s + C.β * t) := by simp [x,raw]

theorem x_add (c δ s t z c' δ' s' t' z' : ℝ) :
    C.x (c+c') (δ+δ') (s+s') (t+t') (z+z') = C.x c δ s t z + C.x c' δ' s' t' z' := by
  apply C.ext <;> simp [x,raw] <;> ring

theorem x_smul (r c δ s t z : ℝ) :
    C.x (r*c) (r*δ) (r*s) (r*t) (r*z) = r • C.x c δ s t z := by
  apply C.ext <;> simp [x,raw] <;> ring

theorem x_neg (c δ s t z : ℝ) :
    -C.x c δ s t z = C.x (-c) (-δ) (-s) (-t) (-z) := by
  simpa using (C.x_smul (-1) c δ s t z).symm

theorem x_zero : C.x 0 0 0 0 0 = 0 := by
  apply C.ext <;> simp [x,raw]

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def xLin (c δ s t z : Form E) : E →ₗ[ℝ] X where
  toFun w := C.x (c w) (δ w) (s w) (t w) (z w)
  map_add' u v := by simp only [map_add,C.x_add]
  map_smul' r u := by simp only [map_smul,smul_eq_mul,RingHom.id_apply,C.x_smul]

theorem xLin_apply (c δ s t z : Form E) (w : E) :
    C.xLin c δ s t z w = C.x (c w) (δ w) (s w) (t w) (z w) := rfl

theorem peak_x (c δ s t z : ℝ) :
    peak5 (C.x c δ s t z) =
      c + max (max (δ + |s|) (-δ + |t|)) (z + C.α*s + C.β*t) := by
  rw [x,C.peak_raw]
  simp only [sub_eq_add_neg, max_add_add_left, abs_eq_max_neg]

theorem peak_neg_x (c δ s t z : ℝ) :
    peak5 (-C.x c δ s t z) =
      -c + max (max (-δ + |s|) (δ + |t|)) (-z - C.α*s - C.β*t) := by
  rw [C.x_neg,C.peak_x,neg_neg,abs_neg,abs_neg,mul_neg,mul_neg,sub_eq_add_neg,sub_eq_add_neg]

def D : X := C.x 0 1 0 0 0
def Z : X := C.x 0 0 0 0 1
def S : X := C.x 0 0 1 0 0
def T : X := C.x 0 0 0 1 0

theorem x_decomp (c δ s t z : ℝ) :
    C.x c δ s t z = C.x c 0 s t 0 + δ • C.D + z • C.Z := by
  rw [D,Z,← C.x_smul,← C.x_smul,← C.x_add,← C.x_add]
  simp

theorem x_expand (c δ s t z : ℝ) :
    C.x c δ s t z = c • unit5 + s • C.S + t • C.T + δ • C.D + z • C.Z := by
  have diag : C.x c 0 0 0 0 = c • unit5 := by
    apply C.ext <;> simp [x,raw,unit5]
  rw [C.x_decomp,← diag,S,T,← C.x_smul,← C.x_smul,← C.x_add,← C.x_add]
  simp

theorem x_surjective (w : X) : ∃ c δ s t z : ℝ, C.x c δ s t z = w := by
  let a := (w (C.π 0) + w (C.π 1)) / 2
  let b := (w (C.π 2) + w (C.π 3)) / 2
  let s := (w (C.π 0) - w (C.π 1)) / 2
  let t := (w (C.π 2) - w (C.π 3)) / 2
  refine ⟨(a+b)/2,(a-b)/2,s,t,w (C.π 4) - (a+b)/2 - C.α*s - C.β*t,?_⟩
  apply C.ext <;> simp [x,raw,a,b,s,t] <;> ring

theorem x_kernel (c s t : ℝ) : C.x c 0 s t 0 ∈ o.V := by
  apply (C.mem _).mpr
  exact ⟨c,s,t,by simp [x,raw,sub_eq_add_neg,add_assoc]⟩

theorem x_mem (c δ s t z : ℝ) : C.x c δ s t z ∈ o.V ↔ δ = 0 ∧ z = 0 := by
  constructor
  · intro hx
    obtain ⟨d,u,v,e0,e1,e2,e3,e4⟩ := (C.mem _).mp hx
    rw [C.x0] at e0
    rw [C.x1] at e1
    rw [C.x2] at e2
    rw [C.x3] at e3
    have ec : d = c := by linarith only [e0,e1,e2,e3]
    have eu : u = s := by linarith only [e0,e1]
    have ev : v = t := by linarith only [e2,e3]
    rw [C.x4,ec,eu,ev] at e4
    exact ⟨by linarith only [e0,e1,ec],by linarith only [e4]⟩
  · rintro ⟨rfl,rfl⟩
    exact C.x_kernel c s t

theorem L_kernel (c s t : ℝ) : o.L (C.x c 0 s t 0) = 2*c := by
  refine (o.values C.π C.diamond (C.x_kernel c s t) (c := c) (s := s) (t := t)
    ?_ ?_ ?_ ?_ ?_).2.2 <;> simp [x,raw,sub_eq_add_neg,add_assoc]

theorem u_x (c δ s t z : ℝ) : o.u (C.x c δ s t z) = δ * o.u C.D + z * o.u C.Z := by
  have h := ((o.mem_V _).mp (C.x_kernel c s t)).1
  rw [C.x_decomp,map_add,map_add,h,zero_add,map_smul,map_smul]
  rfl

theorem v_x (c δ s t z : ℝ) : o.v (C.x c δ s t z) = δ * o.v C.D + z * o.v C.Z := by
  have h := ((o.mem_V _).mp (C.x_kernel c s t)).2
  rw [C.x_decomp,map_add,map_add,h,zero_add,map_smul,map_smul]
  rfl

theorem L_x (c δ s t z : ℝ) : o.L (C.x c δ s t z) = 2*c + δ * o.L C.D + z * o.L C.Z := by
  rw [C.x_decomp,map_add,map_add,C.L_kernel,map_smul,map_smul]
  rfl

theorem DZ_values (p q : ℝ) : ∃ δ z : ℝ,
    δ * o.u C.D + z * o.u C.Z = p ∧ δ * o.v C.D + z * o.v C.Z = q := by
  obtain ⟨w,hw,kw⟩ := o.exists_values p q
  obtain ⟨c,δ,s,t,z,rfl⟩ := C.x_surjective w
  exact ⟨δ,z,(C.u_x c δ s t z).symm.trans hw,(C.v_x c δ s t z).symm.trans kw⟩

private theorem det_of_values (a b c d : ℝ)
    (h : ∀ p q : ℝ, ∃ r s : ℝ, r*a + s*b = p ∧ r*c + s*d = q) :
    a*d - b*c ≠ 0 := by
  intro hz
  obtain ⟨r,s,h1,h2⟩ := h 1 0
  obtain ⟨v,w,_,h4⟩ := h 0 1
  have hc : c = 0 := by linear_combination -c*h1 + a*h2 - s*hz
  have hd : d = 0 := by linear_combination -d*h1 + b*h2 + r*hz
  rw [hc,hd,mul_zero,mul_zero,zero_add] at h4
  exact zero_ne_one h4

theorem det_DZ : o.u C.D * o.v C.Z - o.u C.Z * o.v C.D ≠ 0 :=
  det_of_values _ _ _ _ C.DZ_values

theorem u_D_ne_zero (h : o.u C.Z = 0) : o.u C.D ≠ 0 := by
  intro e
  exact C.det_DZ (by rw [h,e,zero_mul,zero_mul,sub_zero])

theorem u_Z_ne_zero (h : o.u C.D = 0) : o.u C.Z ≠ 0 := by
  intro e
  exact C.u_D_ne_zero e h

theorem v_D_ne_zero (h : o.v C.Z = 0) : o.v C.D ≠ 0 := by
  intro e
  exact C.det_DZ (by rw [h,e,mul_zero,mul_zero,sub_zero])

theorem v_Z_ne_zero (h : o.v C.D = 0) : o.v C.Z ≠ 0 := by
  intro e
  exact C.v_D_ne_zero e h

/-- The endpoint chart separates the two copies of the first coordinate.
It is defined for all parameters, with the kernel formulas using α = 1. -/
def y (s t a b : ℝ) : X := C.raw (s + 2*a) (-s) t (-t) (s + 2*b)

theorem y0 (s t a b : ℝ) : C.y s t a b (C.π 0) = s + 2*a := by simp [y,raw]
theorem y1 (s t a b : ℝ) : C.y s t a b (C.π 1) = -s := by simp [y,raw]
theorem y2 (s t a b : ℝ) : C.y s t a b (C.π 2) = t := by simp [y,raw]
theorem y3 (s t a b : ℝ) : C.y s t a b (C.π 3) = -t := by simp [y,raw]
theorem y4 (s t a b : ℝ) : C.y s t a b (C.π 4) = s + 2*b := by simp [y,raw]

theorem y_add (s t a b s' t' a' b' : ℝ) :
    C.y (s+s') (t+t') (a+a') (b+b') = C.y s t a b + C.y s' t' a' b' := by
  apply C.ext <;> simp [y,raw] <;> ring

theorem y_smul (r s t a b : ℝ) : C.y (r*s) (r*t) (r*a) (r*b) = r • C.y s t a b := by
  apply C.ext <;> simp [y,raw] <;> ring

theorem y_neg (s t a b : ℝ) : -C.y s t a b = C.y (-s) (-t) (-a) (-b) := by
  simpa using (C.y_smul (-1) s t a b).symm

theorem y_zero : C.y 0 0 0 0 = 0 := by apply C.ext <;> simp [y,raw]

def yLin (s t a b : Form E) : E →ₗ[ℝ] X where
  toFun w := C.y (s w) (t w) (a w) (b w)
  map_add' u v := by simp only [map_add,C.y_add]
  map_smul' r u := by simp only [map_smul,smul_eq_mul,RingHom.id_apply,C.y_smul]

theorem yLin_apply (s t a b : Form E) (w : E) :
    C.yLin s t a b w = C.y (s w) (t w) (a w) (b w) := rfl

theorem peak_y (s t a b : ℝ) :
    peak5 (C.y s t a b) = max (max (s + 2 * max a b) (-s)) |t| := by
  have h : s + 2 * max a b = max (s + 2*a) (s + 2*b) := by
    rcases le_total a b with e|e
    · rw [max_eq_right e,max_eq_right (by linarith)]
    · rw [max_eq_left e,max_eq_left (by linarith)]
  rw [y,C.peak_raw,← abs_eq_max_neg,h]
  ac_rfl

theorem peak_neg_y (s t a b : ℝ) :
    peak5 (-C.y s t a b) = max (max (-s - 2 * min a b) s) |t| := by
  rw [C.y_neg,C.peak_y,neg_neg,abs_neg,max_neg_neg,mul_neg,sub_eq_add_neg]

def A : X := C.y 0 0 1 0
def B : X := C.y 0 0 0 1

theorem y_decomp (s t a b : ℝ) :
    C.y s t a b = C.y s t 0 0 + a • C.A + b • C.B := by
  rw [A,B,← C.y_smul,← C.y_smul,← C.y_add,← C.y_add]
  simp

theorem y_eq_x (ha : C.α = 1) (s t a b : ℝ) :
    C.y s t a b = C.x (a/2) (a/2) (s+a) t (2*b-3*a/2) := by
  apply C.ext <;> simp [y,x,raw,ha,C.beta_zero ha] <;> ring

theorem y_center (ha : C.α = 1) (s t : ℝ) : C.y s t 0 0 = C.x 0 0 s t 0 := by
  simpa using C.y_eq_x ha s t 0 0

theorem y_expand (ha : C.α = 1) (s t a b : ℝ) :
    C.y s t a b = s • C.S + t • C.T + a • C.A + b • C.B := by
  rw [C.y_decomp,C.y_center ha,C.x_expand]
  simp

theorem y_surjective (w : X) :
    ∃ c s t a b : ℝ, c • unit5 + C.y s t a b = w := by
  let c := (w (C.π 2) + w (C.π 3)) / 2
  let s := c - w (C.π 1)
  let t := (w (C.π 2) - w (C.π 3)) / 2
  refine ⟨c,s,t,(w (C.π 0)-c-s)/2,(w (C.π 4)-c-s)/2,?_⟩
  apply C.ext <;> simp [y,raw,unit5,c,s,t] <;> ring

theorem y_mem (ha : C.α = 1) (s t a b : ℝ) :
    C.y s t a b ∈ o.V ↔ a = 0 ∧ b = 0 := by
  rw [C.y_eq_x ha,C.x_mem]
  constructor
  · rintro ⟨e,f⟩
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem u_y (ha : C.α = 1) (s t a b : ℝ) :
    o.u (C.y s t a b) = a * o.u C.A + b * o.u C.B := by
  rw [C.y_decomp,C.y_center ha,map_add,map_add,C.u_x]
  simp

theorem v_y (ha : C.α = 1) (s t a b : ℝ) :
    o.v (C.y s t a b) = a * o.v C.A + b * o.v C.B := by
  rw [C.y_decomp,C.y_center ha,map_add,map_add,C.v_x]
  simp

theorem L_y (ha : C.α = 1) (s t a b : ℝ) :
    o.L (C.y s t a b) = a * o.L C.A + b * o.L C.B := by
  rw [C.y_decomp,C.y_center ha,map_add,map_add,C.L_x]
  simp

theorem B_eq : C.B = (2 : ℝ) • C.Z := by
  apply C.ext <;> simp [B,Z,y,x,raw]

theorem AB_values (ha : C.α = 1) (p q : ℝ) : ∃ a b : ℝ,
    a * o.u C.A + b * o.u C.B = p ∧ a * o.v C.A + b * o.v C.B = q := by
  obtain ⟨w,hw,kw⟩ := o.exists_values p q
  obtain ⟨c,s,t,a,b,rfl⟩ := C.y_surjective w
  rw [map_add,map_smul,o.u_unit,smul_zero,zero_add,C.u_y ha] at hw
  rw [map_add,map_smul,o.v_unit,smul_zero,zero_add,C.v_y ha] at kw
  exact ⟨a,b,hw,kw⟩

theorem det_AB (ha : C.α = 1) : o.u C.A * o.v C.B - o.u C.B * o.v C.A ≠ 0 :=
  det_of_values _ _ _ _ (C.AB_values ha)

theorem u_A_ne_zero (ha : C.α = 1) (h : o.u C.B = 0) : o.u C.A ≠ 0 := by
  intro e
  exact C.det_AB ha (by rw [h,e,zero_mul,zero_mul,sub_zero])

theorem u_B_ne_zero (ha : C.α = 1) (h : o.u C.A = 0) : o.u C.B ≠ 0 := by
  intro e
  exact C.u_A_ne_zero ha e h

theorem v_A_ne_zero (ha : C.α = 1) (h : o.v C.B = 0) : o.v C.A ≠ 0 := by
  intro e
  exact C.det_AB ha (by rw [h,e,mul_zero,mul_zero,sub_zero])

theorem v_B_ne_zero (ha : C.α = 1) (h : o.v C.A = 0) : o.v C.B ≠ 0 := by
  intro e
  exact C.v_A_ne_zero ha e h

end Chart
end MaxFive
end
end

/- ClipChart -/
section
noncomputable section
namespace MaxFive

structure OneHorizontal (m : Single) where
  C : Chart m.oddData
  reg : C.α < 1
  r : ℝ
  k : ℝ
  hk : 0 < k
  hu : ∀ c δ s t z, m.u.half (C.x c δ s t z) = 2*δ
  hv : ∀ c δ s t z, m.v.half (C.x c δ s t z) = k*(z-r*δ)
  hc : ∀ c δ s t z, m.center (C.x c δ s t z) = 2*c + m.center C.Z*(z-r*δ)

namespace Chart
variable {m : Single} (C : Chart m.oddData)

theorem halfU (c δ s t z : ℝ) : m.u.half (C.x c δ s t z) =
    δ * m.u.half C.D + z * m.u.half C.Z := by
  have e := C.u_x c δ s t z
  change m.u.signedB (C.x c δ s t z) = δ * m.u.signedB C.D + z * m.u.signedB C.Z at e
  rw [m.u.half_apply,e,m.u.half_apply,m.u.half_apply]
  ring

theorem halfV (c δ s t z : ℝ) : m.v.half (C.x c δ s t z) =
    δ * m.v.half C.D + z * m.v.half C.Z := by
  have e := C.v_x c δ s t z
  change m.v.signedB (C.x c δ s t z) = δ * m.v.signedB C.D + z * m.v.signedB C.Z at e
  rw [m.v.half_apply,e,m.v.half_apply,m.v.half_apply]
  ring

theorem center_x (c δ s t z : ℝ) : m.center (C.x c δ s t z) =
    2*c + δ * m.center C.D + z * m.center C.Z := by
  have e := C.L_x c δ s t z
  change m.oddL (C.x c δ s t z) = 2*c + δ * m.oddL C.D + z * m.oddL C.Z at e
  simp only [Single.center,LinearMap.add_apply,C.halfU,C.halfV,e]
  ring

theorem half_det : m.u.half C.D * m.v.half C.Z - m.u.half C.Z * m.v.half C.D ≠ 0 := by
  intro h
  apply C.det_DZ
  change m.u.signedB C.D * m.v.signedB C.Z - m.u.signedB C.Z * m.v.signedB C.D = 0
  simp only [Gate.half_apply] at h
  linarith only [h]

def transfer {n : Single} (h : ∀ x, x ∈ n.oddData.V ↔ x ∈ m.oddData.V) :
    Chart n.oddData where
  π := C.π
  α := C.α
  β := C.β
  beta_nonneg := C.beta_nonneg
  beta_le_alpha := C.beta_le_alpha
  sum_le := C.sum_le
  mem x := (h x).trans (C.mem x)

end Chart

namespace ClipChart

def dir (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1

lemma dir_sign (r : ℝ) : dir r = 1 ∨ dir r = -1 := by
  unfold dir
  split <;> simp

lemma dir_pos {r : ℝ} (h : r ≠ 0) : 0 < dir r * r := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [dir,ite_eq_right (not_le_of_gt h),neg_one_mul]
    exact neg_pos.mpr h
  · rw [dir,ite_eq_left h.le,one_mul]
    exact h

def turnGate (g : Gate) (r : ℝ) : Gate where
  s := g.s
  sign := g.sign
  g x := dir r * g.g x
  sh := g.sh.mul (dir r)
  shift x t := congrArg (fun z => dir r * z) (g.shift x t)

theorem turn_half (g : Gate) (r : ℝ) (x : X) :
    (turnGate g r).half x = dir r * g.half x := by
  rw [Gate.half_eq,g.half_eq]
  change g.s * (dir r * g.g x - dir r * g.g (-x)) / 2 = _
  ring

theorem turn_val (g : Gate) (r : ℝ) (x : X) :
    g.val x = ((1-dir r)/2*g.s) * g.g x + (turnGate g r).val x := by
  change g.s * rel (g.g x) = _ + g.s * rel (dir r * g.g x)
  rcases dir_sign r with h|h
  · rw [h,one_mul]
    ring
  · rw [h,neg_one_mul]
    linear_combination g.s * rel_sub_neg (g.g x)

def turn (m : Single) (r t : ℝ) : Single where
  R x := m.R x + ((1-dir r)/2*m.u.s)*m.u.g x + ((1-dir t)/2*m.v.s)*m.v.g x
  sh := (m.sh.add (m.u.sh.mul _)).add (m.v.sh.mul _)
  u := turnGate m.u r
  v := turnGate m.v t
  eq x := by rw [m.eq x,turn_val m.u r x,turn_val m.v t x]; ring

def swap (m : Single) : Single where
  R := m.R
  sh := m.sh
  u := m.v
  v := m.u
  eq x := by rw [m.eq x]; ring

theorem kernel (m : Single) (x : X) :
    x ∈ m.oddData.V ↔ m.u.half x = 0 ∧ m.v.half x = 0 := by
  rw [m.oddData.mem_V,m.u.half_zero_iff,m.v.half_zero_iff]
  rfl

theorem turn_kernel (m : Single) (r t : ℝ) (x : X) :
    x ∈ (turn m r t).oddData.V ↔ x ∈ m.oddData.V := by
  rw [kernel,kernel]
  change ((turnGate m.u r).half x = 0 ∧ (turnGate m.v t).half x = 0) ↔ _
  rw [turn_half,turn_half]
  rcases dir_sign r with h|h <;> rcases dir_sign t with k|k <;> simp [h,k]

theorem swap_kernel (m : Single) (x : X) :
    x ∈ (swap m).oddData.V ↔ x ∈ m.oddData.V := by
  rw [kernel,kernel]
  exact and_comm

end ClipChart
end MaxFive
end
end

/- ClipChartAxes -/
section
noncomputable section
namespace MaxFive.ClipChart

variable {o : OddData}

def atSlope (C : Chart o) (g : Gate) (r : ℝ) := g.half C.D + r * g.half C.Z

structure Axis (C : Chart o) (g f : Gate) where
  r : ℝ
  cross : atSlope C f r = 0
  pos : 0 < atSlope C g r
  nz : f.half C.Z ≠ 0

structure OneInput (m : Single) where
  C : Chart m.oddData
  reg : C.α < 1
  U : Axis C m.u m.v
  flat : m.u.half C.Z = 0
  pos : 0 < m.v.half C.Z

structure BothInput (m : Single) where
  C : Chart m.oddData
  reg : C.α < 1
  U : Axis C m.u m.v
  V : Axis C m.v m.u

lemma exists_slope (C : Chart o) (g : Gate) (h : g.half C.Z ≠ 0) :
    ∃ r, atSlope C g r = 0 := by
  refine ⟨-g.half C.D / g.half C.Z,?_⟩
  rw [atSlope,div_mul_cancel₀ _ h,add_neg_cancel]

lemma turn_slope (C : Chart o) (g : Gate) (a r : ℝ) :
    atSlope C (turnGate g a) r = dir a * atSlope C g r := by
  rw [atSlope,atSlope,turn_half,turn_half]
  ring

lemma dir_ne (a : ℝ) : dir a ≠ 0 := (dir_sign a).elim
  (fun e => e.symm ▸ one_ne_zero) (fun e => e.symm ▸ neg_ne_zero.mpr one_ne_zero)

lemma orient_first {m : Single} (C : Chart m.oddData) (reg : C.α < 1)
    (hv : m.v.half C.Z ≠ 0) :
    (∃ n : Single, Nonempty (OneInput n)) ∨ (∃ n : Single, Nonempty (BothInput n)) := by
  obtain ⟨r,hr⟩ := exists_slope C m.v hv
  have ur : atSlope C m.u r ≠ 0 := by
    intro e
    apply C.half_det
    unfold atSlope at e hr
    linear_combination m.v.half C.Z * e - m.u.half C.Z * hr
  let a := atSlope C m.u r
  have hu (b : ℝ) : Nonempty
      (Axis (C.transfer (turn_kernel m a b)) (turn m a b).u (turn m a b).v) := by
    refine ⟨r,?_,?_,?_⟩
    · change atSlope C (turnGate m.v b) r = 0
      rw [turn_slope,hr,mul_zero]
    · change 0 < atSlope C (turnGate m.u a) r
      rw [turn_slope]
      exact dir_pos ur
    · change (turnGate m.v b).half C.Z ≠ 0
      rw [turn_half]
      exact mul_ne_zero (dir_ne _) hv
  by_cases h : m.u.half C.Z = 0
  · let b := m.v.half C.Z
    obtain ⟨U⟩ := hu b
    left
    refine ⟨turn m a b,⟨C.transfer (turn_kernel m a b),reg,U,?_,?_⟩⟩
    · change (turnGate m.u a).half C.Z = 0
      rw [turn_half,h,mul_zero]
    · change 0 < (turnGate m.v b).half C.Z
      rw [turn_half]
      exact dir_pos hv
  obtain ⟨s,hs⟩ := exists_slope C m.u h
  have vs : atSlope C m.v s ≠ 0 := by
    intro e
    apply C.half_det
    unfold atSlope at e hs
    linear_combination m.v.half C.Z * hs - m.u.half C.Z * e
  let b := atSlope C m.v s
  obtain ⟨U⟩ := hu b
  right
  refine ⟨turn m a b,⟨C.transfer (turn_kernel m a b),reg,U,s,?_,?_,?_⟩⟩
  · change atSlope C (turnGate m.u a) s = 0
    rw [turn_slope,hs,mul_zero]
  · change 0 < atSlope C (turnGate m.v b) s
    rw [turn_slope]
    exact dir_pos vs
  · change (turnGate m.u a).half C.Z ≠ 0
    rw [turn_half]
    exact mul_ne_zero (dir_ne _) h

theorem orient {m : Single} (C : Chart m.oddData) (reg : C.α < 1) :
    (∃ n : Single, Nonempty (OneInput n)) ∨ (∃ n : Single, Nonempty (BothInput n)) := by
  by_cases h : m.v.half C.Z = 0
  · have hu : m.u.half C.Z ≠ 0 := by
      intro e
      exact C.half_det (by rw [e,h,mul_zero,zero_mul,sub_zero])
    exact orient_first (C.transfer (swap_kernel m)) reg hu
  · exact orient_first C reg h

end MaxFive.ClipChart
end
end

