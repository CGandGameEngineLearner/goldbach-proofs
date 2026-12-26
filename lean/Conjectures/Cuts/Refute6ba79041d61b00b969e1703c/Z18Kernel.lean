import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z17Atomic

section PartKernel
noncomputable section
namespace Shape
open Quarter Complex MeasureTheory Set
open scoped Classical
variable {R a : ℝ}

def box (a : ℝ) : Wave := fun t => ∫ u in Ioc (0:ℝ) 1, atom (a*u) t

lemma atom_norm (x t : ℝ) : ‖atom x t‖ = 1 := osc_norm ..
lemma atom_cont (x : ℝ) : Continuous (atom x) := by
  unfold atom osc; fun_prop
lemma atom_add (x y : ℝ) : atom (x+y) = atom x * atom y := by
  ext t : 1
  simp [atom,osc,mul_add,add_mul,Complex.exp_add]
lemma atom_zero : atom 0 = 1 := by ext t : 1; simp [atom,osc]
lemma atom_cc (x t : ℝ) : atom x (-t) = star (atom x t) := by
  simp [atom,osc, ←Complex.exp_conj]
lemma box_bound (a t : ℝ) : ‖box a t‖ ≤ 1 := by
  apply (norm_integral_le_integral_norm ..).trans
  simp [atom_norm]
lemma box_cont (a : ℝ) : Continuous (box a) := by
  refine continuous_of_dominated (bound:=fun _ => (1:ℝ))
    (fun t => (by unfold atom osc;fun_prop : Continuous (fun u : ℝ => atom (a*u) t)).aestronglyMeasurable)
    (fun t => Filter.Eventually.of_forall fun u => (atom_norm ..).le)
    (by simp) (Filter.Eventually.of_forall fun u => atom_cont (a*u))

set_option maxHeartbeats 650000 in
lemma box_diff (a t : ℝ) :
    box a t * ((↑(a*t):ℂ)*I) = atom a t - 1 := by
  have hd (u : ℝ) : HasDerivAt (fun v : ℝ => atom (a*v) t)
      (atom (a*u) t * ((↑(a*t):ℂ)*I)) u := by
    have he : (fun v : ℝ => atom (a*v) t) =
        fun v : ℝ => Complex.exp ((↑(a*t):ℂ)*I*v) := by
      ext v : 1;unfold atom osc;congr 1;push_cast;ring
    rw [he]
    have he' := congrFun he u
    rw [he']
    simpa using (ofRealCLM.hasDerivAt (x:=u) |>.const_mul ((↑(a*t):ℂ)*I)).cexp
  have hc : Continuous fun u => atom (a*u) t := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (f:=fun u : ℝ => atom (a*u) t) (f':=fun u : ℝ => atom (a*u) t * ((↑(a*t):ℂ)*I))
    (fun u _ => hd u)
    ((hc.mul continuous_const).intervalIntegrable ..)
  rw [intervalIntegral.integral_of_le (by norm_num),integral_mul_const,mul_one,mul_zero,atom_zero,
    Pi.one_apply] at he
  exact he

lemma box_decay (a t : ℝ) (ha : 0 ≤ a) : ‖box a t‖ * (a*|t|) ≤ 2 := by
  have hh := norm_sub_le (atom a t) 1
  rw [←box_diff,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg ha,
    norm_I,mul_one,atom_norm,norm_one] at hh
  exact hh.trans_eq (by norm_num)

def step (R : ℝ) (j : ℕ) := 1 / (4*R^j)
def kernel (R : ℝ) (j : ℕ) : Wave := (box (step R j))^4
lemma kernel_bound (R : ℝ) (j : ℕ) (t : ℝ) : ‖kernel R j t‖ ≤ 1 := by
  rw [kernel,Pi.pow_apply,norm_pow];exact pow_le_one₀ (norm_nonneg _) (box_bound ..)
lemma kernel_cont (R : ℝ) (j : ℕ) : Continuous (kernel R j) := (box_cont _).pow _
lemma kernel_decay (hR : 1 ≤ R) (j : ℕ) (t : ℝ) :
    (1+|t|)^4 * ‖kernel R j t‖ ≤ 6561 * (R^4)^j := by
  have hp : 0 < R := by linarith
  have hs := box_decay (step R j) t (by unfold step;positivity)
  have hh : ‖box (step R j) t‖ * |t| ≤ 8 * R^j := by
    unfold step at hs ⊢
    field_simp at hs
    linarith
  have hu : (1+|t|) * ‖box (step R j) t‖ ≤ 9 * R^j := by
    linarith [box_bound (step R j) t,one_le_pow₀ hR (n:=j)]
  rw [kernel,Pi.pow_apply,norm_pow,←mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hu _).trans_eq (by ring)
end Shape
end
end PartKernel

section PartEncl
/- A compactly supported multiplier, specified by its action on integrable tests. -/
noncomputable section
namespace Shape
open MeasureTheory
open scoped Classical

def act (f ψ : Wave) := ∫ t, f t * ψ t

structure Encl (l h M : ℝ) (g : Wave) : Prop where
  nn : 0 ≤ M
  cont : Continuous g
  herm : ∀ t, g (-t) = star (g t)
  bound : ∀ t, ‖g t‖ ≤ M
  test : ∀ ψ : Wave, Integrable ψ → ∀ D : ℝ, 0 ≤ D →
    (∀ u, l ≤ u → u ≤ h → ‖act (atom u) ψ‖ ≤ D) → ‖act g ψ‖ ≤ M * D

variable {l h M u v L H N : ℝ} {f g ψ : Wave}

def val (a : ℝ) : Wave := fun _ => a
lemma encl_zero (l h : ℝ) : Encl l h 0 0 := by
  constructor
  · exact le_rfl
  · exact continuous_const
  all_goals simp [act]
lemma encl_atom (u : ℝ) : Encl u u 1 (atom u) where
  nn := zero_le_one
  cont := atom_cont u
  herm := atom_cc u
  bound := fun _ => (atom_norm ..).le
  test := fun _ _ _ _ h => by simpa using h u le_rfl le_rfl
lemma encl_one : Encl 0 0 1 1 := by simpa [atom_zero] using encl_atom 0
lemma encl_val (a : ℝ) : Encl 0 0 |a| (val a) where
  nn := abs_nonneg _
  cont := continuous_const
  herm := by simp [val]
  bound := by simp [val]
  test := by
    intro ψ _ D _ hd
    have he := hd 0 le_rfl le_rfl
    simp only [atom_zero,act,Pi.one_apply,one_mul] at he
    unfold act val
    rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

lemma act_assoc (f g ψ : Wave) : act (f*g) ψ = act f (g*ψ) := by
  simp [act,mul_assoc]
lemma act_atom (u v : ℝ) (ψ : Wave) : act (atom u) (atom v * ψ) = act (atom (u+v)) ψ := by
  rw [←act_assoc,atom_add]
lemma act_val (a : ℝ) (f ψ : Wave) : act (val a * f) ψ = (a:ℂ) * act f ψ := by
  rw [act_assoc];unfold act val;rw [integral_const_mul];rfl

namespace Encl
lemma integrable (hf : Encl l h M f) (hψ : Integrable ψ) : Integrable (f*ψ) :=
  hψ.bdd_mul hf.cont.aestronglyMeasurable (Filter.Eventually.of_forall hf.bound)

lemma mono (hf : Encl l h M f) (hl : L ≤ l) (hh : h ≤ H) (hm : M ≤ N) : Encl L H N f :=
  ⟨hf.nn.trans hm,hf.cont,hf.herm,fun _ => (hf.bound _).trans hm,
    fun ψ hp D hd ht => (hf.test ψ hp D hd fun x hx hy => ht x (hl.trans hx)
      (hy.trans hh)).trans (mul_le_mul_of_nonneg_right hm hd)⟩

lemma neg (hf : Encl l h M f) : Encl l h M (-f) where
  nn := hf.nn
  cont := hf.cont.neg
  herm := by simp [hf.herm]
  bound := by simpa using hf.bound
  test := by
    intro ψ hp D hd ht
    simpa [act,integral_neg] using hf.test ψ hp D hd ht

lemma add (hf : Encl l h M f) (hg : Encl l h N g) : Encl l h (M+N) (f+g) where
  nn := add_nonneg hf.nn hg.nn
  cont := hf.cont.add hg.cont
  herm := by simp [hf.herm,hg.herm]
  bound := fun t => (norm_add_le _ _).trans (add_le_add (hf.bound t) (hg.bound t))
  test := by
    intro ψ hp D hd ht
    have he : act (f+g) ψ = act f ψ + act g ψ := by
      simp only [act,Pi.add_apply,add_mul]
      exact integral_add (hf.integrable hp) (hg.integrable hp)
    rw [he,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf.test ψ hp D hd ht) (hg.test ψ hp D hd ht))

lemma sub (hf : Encl l h M f) (hg : Encl l h N g) : Encl l h (M+N) (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma mul (hf : Encl l h M f) (hg : Encl L H N g) : Encl (l+L) (h+H) (M*N) (f*g) where
  nn := mul_nonneg hf.nn hg.nn
  cont := hf.cont.mul hg.cont
  herm := by simp [hf.herm,hg.herm]
  bound := by
    intro t
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hf.bound t) (hg.bound t) (norm_nonneg _) hf.nn
  test := by
    intro ψ hp D hd ht
    rw [act_assoc,mul_assoc]
    apply hf.test _ (hg.integrable hp) _ (mul_nonneg hg.nn hd)
    intro x hx hy
    rw [←act_assoc,mul_comm,act_assoc]
    apply hg.test _ ((encl_atom _).integrable hp) _ hd
    intro y hu hv
    rw [act_atom,add_comm]
    exact ht _ (add_le_add hx hu) (add_le_add hy hv)

lemma pow (hf : Encl l h M f) (n : ℕ) : Encl (n*l) (n*h) (M^n) (f^n) := by
  induction n with
  | zero => simpa using encl_one
  | succ n ih => simpa only [Nat.cast_succ,add_mul,one_mul,pow_succ] using ih.mul hf

lemma smul (hf : Encl l h M f) (a : ℝ) : Encl l h (|a| * M) (val a * f) := by
  simpa using (encl_val a).mul hf

lemma sum {ι : Type} (s : Finset ι) (w : ι → Wave) (A : ι → ℝ)
    (hw : ∀ i ∈ s, Encl l h (A i) (w i)) : Encl l h (∑ i ∈ s, A i) (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simpa using encl_zero l h
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (hw i (by simp)).add (ih fun j hj => hw j (by simp [hj]))

end Encl
end Shape
end
end PartEncl
