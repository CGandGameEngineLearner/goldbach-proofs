import Conjectures.TriangleLogSaving.Br01.Z03Cube
import Conjectures.TriangleLogSaving.Br01.Z26Fit

section PartArmor
noncomputable section
namespace Osc
variable {K : ℕ} {s : Scale} {i a m : ℤ} {q P B : ℝ} {F : ℝ → Vec} {f : ℝ → ℂ}
    {g : Grid K} {j : ℝ} {η : ℕ → ℂ} {u : ℕ → Vec}

lemma shield_of (hr : Rich s.b) (hi : 0 ≤ i) (hy : s.y ≤ 1+q)
    (hf : Tame 1 B F) (he : (fun v => (F v).1) = f)
    (hs : Band.Cost f P q) (hp : P ≤ s.b.w i) : Shield s (ideal F).1 (i+1) := by
  have hn := ideal_nn hf
  have ht := (ideal_low hf he hs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 8)) hn)
  refine ⟨hn,by omega,?_⟩
  rw [← s.b.prod]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hr.num (show (16:ℝ) ≤ 10^80 by norm_num)) (s.b.nn i)) (by linarith : 0 ≤ 1+(ideal F).1))
  linarith only [ht,s.b.ge hi,sq_nonneg (q-1),pow_le_pow_left₀ s.y_pos.le hy 2]

lemma shield_two {p : ℝ} {x y : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (h : Shield ⟨s.b,1+q,by linarith⟩ x i)
    (g : Shield ⟨s.b,1+p,by linarith⟩ y i) (he : s.y ≤ 1+q+p) :
    Shield s (x+y) (i+2) :=
  Shield.merge (x:=1+q) (y:=1+p) (by linarith) (by linarith) h g (by linarith)

structure Buffer (s : Scale) (V W : Cov) (i j k : ℤ) : Prop where
  left : Shield s V.1 i
  right : Shield s W.1 i
  norm : ‖V‖ ≤ s.w j 2
  norm' : ‖W‖ ≤ s.w j 2
  error : ‖W-V‖ ≤ s.w k 2

lemma Proxy.buffer (hp : Proxy g η j u F (s.w i 1) (s.w (drift i a) 1)) (hr : Ready g s.b)
    (ha : 0 ≤ a) (hu : a ≤ 1300000) (hi : i ≤ 5000)
    (hm : m ≤ 5002) (hs : Shield s (ideal F).1 m) :
    Buffer s (ideal F) (actualCov g u) (m+1) (i+i+3) (loss i a) := by
  have he := hp.price hr ha
  exact ⟨hs.weaken le_rfl (by omega),hs.transfer (actual_nn _ _) he (by unfold loss;omega),
    (scale_ideal hp.tune).trans (s.le (by omega) le_rfl),scale_actual hp hr ha hu,he⟩

lemma Buffer.pad {V W : Cov} {i j k i' j' k' : ℤ}
    (h : Buffer s V W i j k) (hi : i ≤ i') (hj : j ≤ j') (hk : k ≤ k') :
    Buffer s V W i' j' k' := ⟨h.left.weaken le_rfl hi,h.right.weaken le_rfl hi,
      h.norm.trans (s.le hj le_rfl),h.norm'.trans (s.le hj le_rfl),h.error.trans (s.le hk le_rfl)⟩
end Osc
end
end PartArmor

section PartHeatDiff
noncomputable section
namespace Osc
open Complex
variable {u v w q e : ℝ}

def boil (v : ℝ) : ℂ := Real.exp (-v)
lemma boil_norm (h : q ≤ v) : ‖boil v‖ ≤ Real.exp (-q) := by
  rw [boil,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (neg_le_neg h)

lemma boil_step (h : u ≤ v) :
    boil v - boil u = boil u * (boil (v-u) - 1) := by
  rw [mul_sub,mul_one,boil,boil,boil,← ofReal_mul,← Real.exp_add,show -u+ -(v-u) = -v by ring]

lemma cold (h : u ≤ v) : ‖boil (v-u)-1‖ ≤ |v-u| := by
  rw [boil,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs]
  exact (heat_small (sub_nonneg.mpr h)).1.trans (le_abs_self _)

lemma boil_lip (hu : q ≤ u) (hv : q ≤ v) :
    ‖boil v-boil u‖ ≤ Real.exp (-q)*|v-u| := by
  rcases le_total u v with h|h
  · rw [boil_step h];exact Jet.bound_mul (boil_norm hu) (cold h)
  rw [norm_sub_rev,abs_sub_comm,boil_step h]
  exact Jet.bound_mul (boil_norm hv) (cold h)

lemma boil_sq (h : u ≤ v) (he : w-v = v-u) :
    boil w-boil v + (boil u-boil v) = boil u*(boil (v-u)-1)^2 := by
  have hh := boil_step (show v ≤ w by linarith)
  rw [he] at hh
  rw [hh,show boil v = boil u * (boil (v-u)-1)+boil u from sub_eq_iff_eq_add.mp (boil_step h)]
  ring

lemma boil_two (hu : q ≤ u) (hw : q ≤ w) (he : w-v = v-u) :
    ‖boil w-boil v + (boil u-boil v)‖ ≤ Real.exp (-q)*|w-v|^2 := by
  rcases le_total u v with h|h
  · rw [boil_sq h he,norm_mul,norm_pow,he]
    exact mul_le_mul (boil_norm hu) (pow_le_pow_left₀ (norm_nonneg _) (cold h) 2)
      (sq_nonneg _) (Real.exp_pos _).le
  have hh : w ≤ v := by linarith
  rw [add_comm,boil_sq hh (by linarith),norm_mul,norm_pow,abs_sub_comm w v]
  exact mul_le_mul (boil_norm hw) (pow_le_pow_left₀ (norm_nonneg _) (cold hh) 2)
    (sq_nonneg _) (Real.exp_pos _).le
end Osc
end
end PartHeatDiff

section PartBox
noncomputable section
namespace Osc.Jet
open Complex

def tint (a : Jet) (z : ℂ) : Jet := ⟨a.p*z,a.l*z,a.r*z,a.m*z⟩
def second (a b c : Jet) := (diff a b).plus (diff c b)
abbrev Box (a : Jet) (B : ℝ) := Cap a B B B
variable {a b c : Jet} {x y z : ℂ} {A B : ℝ}

lemma Box.weak (ha : Box a A) (hb : A ≤ B) : Box a B := ha.relax hb hb hb
lemma Box.scale (ha : Box a A) (hb : ‖x‖ ≤ B) : Box (a.tint x) (A*B) :=
  ⟨bound_mul ha.pt hb,bound_mul ha.lt hb,bound_mul ha.rt hb,bound_mul ha.mt hb⟩
lemma Box.add (ha : Box a A) (hb : Box b B) : Box (a.plus b) (A+B) := ha.sum hb
lemma Box.dot (ha : Box a A) (hb : Box b B) : Box (a.dot b) (4*(A*B)) := by
  have hn := mul_nonneg ((norm_nonneg _).trans ha.pt) ((norm_nonneg _).trans hb.pt)
  apply (ha.product hb).relax <;> linarith only [hn]

lemma tint_diff (a b : Jet) (x y : ℂ) :
    (a.tint x).diff (b.tint y) = ((a.diff b).tint x).plus (b.tint (x-y)) := by
  apply ext <;> simp only [tint,diff,plus] <;> ring

lemma tint_second (a b c : Jet) (x y z : ℂ) :
    second (a.tint x) (b.tint y) (c.tint z) =
      (((second a b c).tint y).plus (b.tint (x-y+(z-y)))).plus
        (((a.diff b).tint (x-y)).plus ((c.diff b).tint (z-y))) := by
  apply ext <;> simp only [second,tint,diff,plus] <;> ring

lemma dot_sub (a b c : Jet) : (a.dot b).diff (a.dot c) = a.dot (b.diff c) := by
  apply ext <;> simp only [diff,dot] <;> ring
lemma sub_dot (a b c : Jet) : (a.dot c).diff (b.dot c) = (a.diff b).dot c := by
  apply ext <;> simp only [diff,dot] <;> ring
lemma dot_add (a b c : Jet) : (a.dot b).plus (a.dot c) = a.dot (b.plus c) := by
  apply ext <;> simp only [plus,dot] <;> ring
end Osc.Jet
end
end PartBox

section PartPolynomial
noncomputable section
namespace Osc
open Complex Jet
variable {v w e : Cov} {B D : ℝ}

def seed (v : Cov) : Jet :=
  ⟨1,I*v.2.1,I*v.2.2.1,v.2.2.2-v.2.1*v.2.2.1⟩

lemma normal_seed (v : Cov) : normal v = (seed v).tint (boil v.1) := by
  simp [normal,seed,tint,boil]

lemma cov_le (h : ‖v‖ ≤ B) :
    |v.1| ≤ B ∧ ‖v.2.1‖ ≤ B ∧ ‖v.2.2.1‖ ≤ B ∧ ‖v.2.2.2‖ ≤ B := by
  simpa only [Prod.norm_def,max_le_iff,Real.norm_eq_abs] using h
lemma cov_diff (h : ‖w-v‖ ≤ D) :
    |w.1-v.1| ≤ D ∧ ‖w.2.1-v.2.1‖ ≤ D ∧ ‖w.2.2.1-v.2.2.1‖ ≤ D ∧ ‖w.2.2.2-v.2.2.2‖ ≤ D :=
  cov_le h

lemma seed_box (hb : 1 ≤ B) (hv : ‖v‖ ≤ B) : Box (seed v) (2*B^2) := by
  obtain ⟨_,hl,hr,hm⟩ := cov_le hv
  have ht : B ≤ 2*B^2 := by nlinarith
  constructor
  · exact norm_one.trans_le (hb.trans ht)
  · simpa only [seed,norm_mul,norm_I,one_mul] using hl.trans ht
  · simpa only [seed,norm_mul,norm_I,one_mul] using hr.trans ht
  exact (norm_sub_le _ _).trans ((add_le_add hm (bound_mul hl hr)).trans (by nlinarith))

lemma seed_diff (hb : 1 ≤ B) (hv : ‖v‖ ≤ B) (hw : ‖w‖ ≤ B) (hd : ‖w-v‖ ≤ D) :
    Box ((seed w).diff (seed v)) (3*B*D) := by
  obtain ⟨_,hl,hr,hm⟩ := cov_diff hd
  have hn := (norm_nonneg _).trans hd
  have ht : D ≤ 3*B*D := by nlinarith
  constructor
  · simpa [diff,seed] using hn.trans ht
  · simp only [diff,seed,← mul_sub,norm_mul,norm_I,one_mul];exact hl.trans ht
  · simp only [diff,seed,← mul_sub,norm_mul,norm_I,one_mul];exact hr.trans ht
  simp only [diff,seed,sub_sub_sub_comm w.2.2.2]
  apply (norm_sub_le _ _).trans
  have ha := (cov_le hv).2.1
  have hq := (cov_le hw).2.2.1
  rw [show w.2.1*w.2.2.1-v.2.1*v.2.2.1 =
    (w.2.1-v.2.1)*w.2.2.1 + v.2.1*(w.2.2.1-v.2.2.1) by ring]
  exact (add_le_add hm (bound_add (bound_mul hl hq) (bound_mul ha hr))).trans (by nlinarith)

lemma seed_twice (v : Cov) (hd : ‖e‖ ≤ D) :
    Box (second (seed (v+e)) (seed v) (seed (v-e))) (2*D^2) := by
  have he : second (seed (v+e)) (seed v) (seed (v-e)) =
      ⟨0,0,0,-2*e.2.1*e.2.2.1⟩ := by
    apply Jet.ext <;> simp only [second,plus,diff,seed,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> ring
  rw [he]
  obtain ⟨_,hl,hr,_⟩ := cov_le hd
  constructor <;> simp only [norm_zero] <;> try positivity
  exact (bound_mul (bound_mul (by norm_num : ‖(-2:ℂ)‖ ≤ 2) hl) hr).trans_eq (by ring)
end Osc
end
end PartPolynomial

section PartNormalDiff
noncomputable section
namespace Osc
open Complex Jet
variable {v w e : Cov} {B D t : ℝ}

lemma normal_box (hb : 1 ≤ B) (hv : ‖v‖ ≤ B) (ht : t ≤ v.1) :
    Box (normal v) (2*B^2*Real.exp (-t)) := by
  rw [normal_seed];exact (seed_box hb hv).scale (boil_norm ht)

lemma normal_diff (hb : 1 ≤ B) (hv : ‖v‖ ≤ B) (hw : ‖w‖ ≤ B)
    (hl : t ≤ v.1) (hr : t ≤ w.1) (hd : ‖w-v‖ ≤ D) :
    Box ((normal w).diff (normal v)) (5*B^2*D*Real.exp (-t)) := by
  have he := (boil_lip hl hr).trans (mul_le_mul_of_nonneg_left (cov_diff hd).1 (Real.exp_pos _).le)
  rw [normal_seed,normal_seed,tint_diff]
  apply (((seed_diff hb hv hw hd).scale (boil_norm hr)).add ((seed_box hb hv).scale he)).weak
  have hn := (norm_nonneg _).trans hd
  linarith only [mul_le_mul_of_nonneg_right (show B ≤ B^2 by nlinarith)
    (mul_nonneg hn (Real.exp_pos (-t)).le)]

lemma normal_second (hb : 1 ≤ B) (hv : ‖v‖ ≤ B) (hu : ‖v-e‖ ≤ B) (hw : ‖v+e‖ ≤ B)
    (hl : t ≤ (v-e).1) (hm : t ≤ v.1) (hr : t ≤ (v+e).1) (hd : ‖e‖ ≤ D) :
    Box (second (normal (v+e)) (normal v) (normal (v-e))) (10*B^2*D^2*Real.exp (-t)) := by
  have ha : ‖v+e-v‖ ≤ D := by simpa using hd
  have hc : ‖v-e-v‖ ≤ D := by simpa [sub_right_comm] using hd
  have h₁ := (boil_lip hm hr).trans (mul_le_mul_of_nonneg_left (cov_diff ha).1 (Real.exp_pos _).le)
  have h₂ := (boil_lip hm hl).trans (mul_le_mul_of_nonneg_left (cov_diff hc).1 (Real.exp_pos _).le)
  have h₃ := (boil_two (v := v.1) hl hr (by simp)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (cov_diff ha).1 2) (Real.exp_pos _).le)
  rw [normal_seed,normal_seed,normal_seed,tint_second]
  apply ((((seed_twice v hd).scale (boil_norm hm)).add ((seed_box hb hv).scale h₃)).add
    (((seed_diff hb hv hw ha).scale h₁).add ((seed_diff hb hv hu hc).scale h₂))).weak
  have hn := mul_nonneg (sq_nonneg D) (Real.exp_pos (-t)).le
  linarith only [mul_le_mul_of_nonneg_right (show B ≤ B^2 by nlinarith) hn,
    mul_le_mul_of_nonneg_right (show 1 ≤ B^2 by nlinarith) hn]
end Osc
end
end PartNormalDiff
