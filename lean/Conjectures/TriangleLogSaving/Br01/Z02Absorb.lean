import Conjectures.TriangleLogSaving.Br01.Z01Base
import Mathlib

section PartAbsorb
noncomputable section
namespace Osc

structure Rich (b : Base) : Prop where
  cash : 10^80 ≤ b.w 1
  fact : (Nat.factorial 100:ℝ)*3 ≤ b.w 1

structure Absorb (s : Scale) (V : ℝ) (i : ℤ) : Prop where
  nn : 0 ≤ V
  bound : s.y ≤ s.b.w i * (1+V)

variable {s : Scale} {V W M : ℝ} {i j k : ℤ} {n : ℕ}

lemma Absorb.basic (hv : Absorb s V i) (hb : Rich s.b) (hn : n ≤ 100) :
    s.y^n * Real.exp (-V) ≤ s.b.w (i*n+1) := by
  have h := Real.pow_div_factorial_le_exp (1+V) (by linarith [hv.nn]) n
  rw [div_le_iff₀ (by positivity),Real.exp_add] at h
  have he := Nat.factorial_le hn
  have hc : (n.factorial:ℝ) ≤ Nat.factorial 100 := by exact_mod_cast he
  have hx := pow_le_pow_left₀ s.y_pos.le hv.bound n
  rw [mul_pow,s.b.pow] at hx
  apply (mul_le_mul_of_nonneg_right (hx.trans (mul_le_mul_of_nonneg_left h (s.b.nn _)))
    (Real.exp_pos _).le).trans
  rw [← s.b.prod,Real.exp_neg]
  have hh : Real.exp 1 * (n.factorial:ℝ) ≤ s.b.w 1 :=
    (mul_le_mul Real.exp_one_lt_three.le hc (by positivity) (by norm_num)).trans
      ((mul_comm _ _).trans_le hb.fact)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (s.b.nn _))
  have hp := Real.exp_pos V
  exact le_of_eq (by field_simp)

lemma Absorb.scale (hv : Absorb s V i) (hb : Rich s.b) (j : ℤ)
    (hn : n ≤ 100) : s.w j n * Real.exp (-V) ≤ s.b.w (j+(i*n+1)) := by
  rw [Scale.w,mul_assoc,← s.b.prod]
  exact mul_le_mul_of_nonneg_left (hv.basic hb hn) (s.b.nn _)

lemma Absorb.cost (hv : Absorb s V i) (hb : Rich s.b) (h : W ≤ s.w j n)
    (hn : n ≤ 100) (he : j+(i*n+1) ≤ k) : W * Real.exp (-V) ≤ s.b.w k :=
  (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
    ((hv.scale hb _ hn).trans (s.b.le he))

lemma Absorb.save (hv : Absorb s V i) (hb : Rich s.b) (h : W ≤ s.w j n)
    {m : ℕ} {a : ℤ} (hg : 1 ≤ M * s.w a m) (hW : 0 ≤ W)
    (hn : n+m ≤ 100) (he : j+a+(i*(n+m:ℕ)+1) ≤ k) :
    W * Real.exp (-V) ≤ s.b.w k * M := by
  have hm : 0 ≤ M := by
    by_contra! hh; nlinarith [mul_neg_of_neg_of_pos hh (s.pos a m)]
  have ht := hv.cost hb (s.times h (le_refl (s.w a m)) (s.nn _ _)) hn he
  apply (le_mul_of_one_le_right (mul_nonneg hW (Real.exp_pos _).le) hg).trans
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right ht hm)

lemma Absorb.mono (hv : Absorb s V i) (hw : V ≤ W) (hi : i ≤ j) : Absorb s W j :=
  ⟨hv.nn.trans hw,hv.bound.trans
    (mul_le_mul (s.b.le hi) (by linarith) (by linarith [hv.nn]) (s.b.nn _))⟩
end Osc
end
end PartAbsorb

section PartJet
noncomputable section
namespace Osc

structure Jet where
  p : ℂ
  l : ℂ
  r : ℂ
  m : ℂ

namespace Jet

def dot (a b : Jet) : Jet :=
  ⟨a.p*b.p, a.l*b.p+a.p*b.l, a.r*b.p+a.p*b.r,
    a.m*b.p+a.p*b.m+a.l*b.r+a.r*b.l⟩
def diff (a b : Jet) : Jet := ⟨a.p-b.p,a.l-b.l,a.r-b.r,a.m-b.m⟩
def plus (a b : Jet) : Jet := ⟨a.p+b.p,a.l+b.l,a.r+b.r,a.m+b.m⟩
def id : Jet := ⟨1,0,0,0⟩

lemma ext {a b : Jet} (hp : a.p = b.p) (hl : a.l = b.l) (hr : a.r = b.r)
    (hm : a.m = b.m) : a = b := by
  cases a;cases b;congr

lemma dot_comm (a b : Jet) : dot a b = dot b a := by
  apply ext <;> simp only [dot] <;> ring
lemma dot_diff (a b c d : Jet) :
    diff (dot a c) (dot b d) = plus (dot (diff a b) c) (dot b (diff c d)) := by
  apply ext <;> simp only [dot,diff,plus] <;> ring

structure Cap (a : Jet) (p l m : ℝ) : Prop where
  pt : ‖a.p‖ ≤ p
  lt : ‖a.l‖ ≤ l
  rt : ‖a.r‖ ≤ l
  mt : ‖a.m‖ ≤ m

variable {a b c d : Jet} {p l m q k n : ℝ}

lemma Cap.relax (h : Cap a p l m) (hp : p ≤ q) (hl : l ≤ k) (hm : m ≤ n) :
    Cap a q k n :=
  ⟨h.pt.trans hp,h.lt.trans hl,h.rt.trans hl,h.mt.trans hm⟩

lemma bound_add {x y : ℂ} (hx : ‖x‖ ≤ p) (hy : ‖y‖ ≤ q) :
    ‖x+y‖ ≤ p+q := (norm_add_le _ _).trans (add_le_add hx hy)
lemma bound_mul {x y : ℂ} (hx : ‖x‖ ≤ p) (hy : ‖y‖ ≤ q) :
    ‖x*y‖ ≤ p*q := (norm_mul _ _).trans_le
    (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

lemma Cap.sum (ha : Cap a p l m) (hb : Cap b q k n) :
    Cap (plus a b) (p+q) (l+k) (m+n) :=
  ⟨bound_add ha.pt hb.pt,bound_add ha.lt hb.lt,bound_add ha.rt hb.rt,bound_add ha.mt hb.mt⟩

lemma Cap.product (ha : Cap a p l m) (hb : Cap b q k n) :
    Cap (dot a b) (p*q) (l*q+p*k) (m*q+p*n+l*k+l*k) :=
  ⟨bound_mul ha.pt hb.pt,
    bound_add (bound_mul ha.lt hb.pt) (bound_mul ha.pt hb.lt),
    bound_add (bound_mul ha.rt hb.pt) (bound_mul ha.pt hb.rt),
    bound_add (bound_add (bound_add (bound_mul ha.mt hb.pt) (bound_mul ha.pt hb.mt))
      (bound_mul ha.lt hb.rt)) (bound_mul ha.rt hb.lt)⟩

abbrev Bdd (a : Jet) (s : ℝ) := Cap a 1 s (s+s^2)
abbrev Err (a b : Jet) (s e : ℝ) :=
  Cap (diff a b) e ((1+s)*e) ((1+3*s+s^2)*e)
structure Match (a b : Jet) (s e : ℝ) : Prop where
  left : Bdd a s
  right : Bdd b s
  error : Err a b s e

lemma Match.start : Match id id 0 0 := by
  constructor <;> constructor <;> norm_num [id,diff]

lemma Match.step {s e t f : ℝ} (h : Match a b s e) (g : Match c d t f) :
    Match (dot a c) (dot b d) (s+t) (e+f) := by
  constructor
  · apply (h.left.product g.left).relax <;> exact le_of_eq (by ring)
  · apply (h.right.product g.right).relax <;> exact le_of_eq (by ring)
  unfold Err
  rw [dot_diff]
  apply ((h.error.product g.left).sum (h.right.product g.error)).relax <;>
    exact le_of_eq (by ring)

lemma Match.mk_simple {s e : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (ha : Bdd a s) (hb : Bdd b s)
    (hc : Cap (diff a b) e e e) : Match a b s e :=
  ⟨ha,hb,hc.relax le_rfl (le_mul_of_one_le_left he (by linarith))
    (le_mul_of_one_le_left he (by nlinarith))⟩
end Jet
end Osc
end
end PartJet

section PartGauss
noncomputable section
namespace Osc
open MeasureTheory ProbabilityTheory Complex

def cis (t : ℝ) := Complex.exp ((t:ℂ)*I)

lemma cis_norm (t : ℝ) : ‖cis t‖ = 1 := by simp [cis,norm_exp]
lemma cis_zero : cis 0 = 1 := by simp [cis]
lemma cis_add (s t : ℝ) : cis (s+t) = cis s * cis t := by simp [cis,add_mul,Complex.exp_add]
lemma cis_neg (t : ℝ) : cis (-t) = starRingEnd ℂ (cis t) := by simp [cis,← exp_conj]
lemma cis_cont : Continuous cis := by unfold cis;fun_prop
lemma cis_der (t : ℝ) : HasDerivAt cis (cis t * I) t := by
  simpa [cis] using! (((hasDerivAt_id' t).ofReal_comp.mul_const I).cexp)

def gau := gaussianReal 0 2
instance gau_prob : IsProbabilityMeasure gau := by unfold gau;infer_instance

lemma gau_mom (p : ℕ) : Integrable (fun t => ‖t‖^p) gau := by
  by_cases hp : p = 0
  · simp [hp]
  have ht : MemLp id p gau := memLp_id_gaussianReal' _ (by simp)
  exact ht.integrable_norm_pow hp

lemma gau_char (t : ℝ) : charFun gau t = (Real.exp (-(t^2)):ℂ) := by
  rw [gau,charFun_gaussianReal,ofReal_exp]
  congr 1
  push_cast
  ring

lemma gau_exp (t : ℝ) : (∫ x, cis (t*x) ∂gau) = (Real.exp (-(t^2)):ℂ) := by
  simpa only [charFun_apply_real,cis,ofReal_mul] using gau_char t

lemma gau_first (t : ℝ) :
    (∫ x, (x:ℂ)*cis (t*x) ∂gau) = 2*t*I*(Real.exp (-(t^2)):ℂ) := by
  have ht : MemLp id (↑(1:ℕ)) gau := memLp_id_gaussianReal' _ (by simp)
  have he := iteratedDeriv_charFun (t := t) (n := 1) ht
  have hd := (((hasDerivAt_id' t).pow 2).neg.exp.ofReal_comp)
  simp only [Pi.neg_apply,Pi.pow_apply] at hd
  have hf : charFun gau = fun s => (Real.exp (-(s^2)):ℂ) := funext gau_char
  rw [iteratedDeriv_one,hf,hd.deriv] at he
  simp only [cis,ofReal_mul]
  apply mul_left_cancel₀ I_ne_zero
  simp only [pow_one] at he
  rw [← he]
  push_cast
  ring_nf
  simp
end Osc
end
end PartGauss

section PartCis
noncomputable section
namespace Osc
open Complex

lemma first_bound {f g : ℝ → ℂ} (h : ∀ t, HasDerivAt f (g t) t) (x : ℝ)
    {M : ℝ} (hb : ∀ t, |t| ≤ |x| → ‖g t‖ ≤ M) :
    ‖f x - f 0‖ ≤ M * |x| := by
  let S := Set.Icc (-|x|) |x|
  have hh := (convex_Icc (-|x|) |x| (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (h t).differentiableAt)
    (fun t ht => by rw [(h t).deriv]; exact hb t (abs_le.mpr ht))
    (show 0 ∈ S from ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩)
    (show x ∈ S from abs_le.mp le_rfl)
  simpa using hh

lemma cis_lip (x y : ℝ) : ‖cis x - cis y‖ ≤ |x-y| := by
  have hb := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (cis_der t).differentiableAt)
    (C := 1) (fun t ht => by rw [(cis_der t).deriv,norm_mul,cis_norm,norm_I,one_mul])
    (Set.mem_univ y) (Set.mem_univ x)
  simpa using hb

lemma cis_one (x : ℝ) : ‖cis x - 1‖ ≤ |x| := by simpa [cis_zero] using cis_lip x 0

lemma cis_two (x : ℝ) : ‖cis x - 1 - x*I‖ ≤ |x|^2 := by
  let f (y : ℝ) := cis y - 1 - y*I
  have hd (y) : HasDerivAt f ((cis y - 1)*I) y := by
    simpa only [f,sub_mul,ofReal_one] using!
      (((cis_der y).sub_const 1).sub ((hasDerivAt_id' y).ofReal_comp.mul_const I))
  simpa [f,cis_zero,pow_two] using first_bound hd x (M := |x|)
    (fun t ht => by rw [norm_mul,norm_I,mul_one]; exact (cis_one _).trans ht)

lemma cis_three (x : ℝ) : ‖cis x - 1 - x*I + (x:ℂ)^2/2‖ ≤ |x|^3 := by
  let f (y : ℝ) := cis y - 1 - y*I + (y:ℂ)^2/2
  have hd (y) : HasDerivAt f ((cis y - 1 - y*I)*I) y := by
    have he := (((cis_der y).sub_const 1).sub ((hasDerivAt_id' y).ofReal_comp.mul_const I)).add
      (((hasDerivAt_id' y).ofReal_comp.pow 2).div_const 2)
    convert he using 1
    push_cast
    ring_nf
    simp
  have hh := first_bound hd x (M := |x|^2) (fun t ht => by
    rw [norm_mul,norm_I,mul_one];exact (cis_two _).trans (pow_le_pow_left₀ (abs_nonneg _) ht _))
  simpa [f,cis_zero,pow_succ] using hh

lemma heat_small {q : ℝ} (hq : 0 ≤ q) :
    |Real.exp (-q) - 1| ≤ q ∧ |Real.exp (-q) - 1 + q| ≤ q^2 := by
  have hl := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq)
  have hb := Real.add_one_le_exp (-q)
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  rcases le_total q 1 with h|h
  · simpa using Real.abs_exp_sub_one_sub_id_le (x := -q) (by simpa [abs_of_nonneg hq])
  rw [abs_of_nonneg (by linarith)]
  nlinarith
end Osc
end
end PartCis
