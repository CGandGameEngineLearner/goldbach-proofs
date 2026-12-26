import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part01Base
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part02HorizontalLocal
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part17CaseFrameModel
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part18EqualMixedStep
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part19EqualGermLine
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part20EqualDegData
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part21EqualDegMixKink

/- EqualDegPosSide -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData} {i j : PairGate} {d : ℝ}


lemma pos_ray (x v : X) : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := v)))

lemma pos_base_le {x : X} (h : x (C.π 2) ≤ x (C.π 0) ∨ x (C.π 3) ≤ x (C.π 0)) :
    base C x ≤ peak5 x := by
  have a := peak5_ge x (C.π 0)
  have b := peak5_ge x (C.π 2)
  have c := peak5_ge x (C.π 3)
  unfold base
  rcases h with e|e
  · rw [rel_of_nonpos (sub_nonpos.mpr e),add_zero,rel]
    rcases le_total (x (C.π 3) - x (C.π 0)) 0 with d|d
    · rw [max_eq_left d,add_zero];exact a
    rw [max_eq_right d];linarith only [c]
  · rw [rel_of_nonpos (sub_nonpos.mpr e),add_zero,rel]
    rcases le_total (x (C.π 2) - x (C.π 0)) 0 with d|d
    · rw [max_eq_left d,add_zero];exact a
    rw [max_eq_right d];linarith only [b]

namespace PosCtx
variable (p : PosCtx m C i j d)
include p

lemma low {x : X} (h : tau C x = 0) (a : x (C.π 0) ≤ x (C.π 2))
    (b : x (C.π 0) ≤ x (C.π 3)) : 0 ≤ i.g x := by
  by_contra! bad
  let v := C.raw 0 1 0 0 0
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hi⟩ := (ht.and ((pos_ray x v).eventually
    (i.sh.cont.continuousAt.eventually (eventually_lt_nhds bad)))).exists
  let y := x + t • v
  have z : tau C y = t := by
    rw [show y = x + t • v from rfl,map_add,h,map_smul,smul_eq_mul]
    simp [v,tau_apply,Chart.raw]
  have aa : y (C.π 0) ≤ y (C.π 2) := by simpa [y,v,Chart.raw] using a
  have bb : y (C.π 0) ≤ y (C.π 3) := by simpa [y,v,Chart.raw] using b
  have u := (p.bound y).1
  rw [base,rel_of_nonneg (sub_nonneg.mpr aa),rel_of_nonneg (sub_nonneg.mpr bb)] at u
  have f : peak5 y = m.Ap y := p.nonneg_gate (x := y) hi (by rwa [z])
  rw [tau_apply] at z
  linarith only [z,u,f,ht,peak5_ge y (C.π 1)]

lemma high {x : X} (h : tau C x = 0)
    (a : x (C.π 2) ≤ x (C.π 0) ∨ x (C.π 3) ≤ x (C.π 0)) : 0 ≤ j.g x := by
  by_contra! bad
  let v := C.raw 0 (-1) 0 0 0
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hj⟩ := (ht.and ((pos_ray x v).eventually
    (j.sh.cont.continuousAt.eventually (eventually_lt_nhds bad)))).exists
  let y := x + t • v
  have z : tau C y = -t := by
    rw [show y = x + t • v from rfl,map_add,h,map_smul,smul_eq_mul]
    simp [v,tau_apply,Chart.raw]
  have aa : y (C.π 2) ≤ y (C.π 0) ∨ y (C.π 3) ≤ y (C.π 0) := by
    simpa [y,v,Chart.raw] using a
  have f : peak5 y = m.Ap y := p.nonpos_gate (x := y) hj (by rw [z]; exact neg_neg_of_pos ht)
  linarith only [z,(p.bound y).2,ht,f,pos_base_le aa]

lemma high_zero {x : X} (h : tau C x = 0)
    (a : x (C.π 2) ≤ x (C.π 0) ∨ x (C.π 3) ≤ x (C.π 0)) (e : peak5 x = base C x) :
    j.g x = 0 := by
  have k := p.minus x
  rw [h,mul_zero,add_zero,sub_zero,p.flat _ h] at k
  exact le_antisymm (by linarith only [e,k,m.q_nonneg x,le_rel (j.g x),rel_nonneg (i.g x)])
    (p.high h a)

lemma second_zero : j.b C.Z = 0 := by
  let x := C.raw 0 0 1 (-1) 1
  have e : -x = C.raw 0 0 (-1) 1 (-1) := by
    apply C.ext <;> simp [x,Chart.raw]
  have h : tau C x = 0 := by norm_num [x,tau_apply,Chart.raw]
  have g : j.g x = 0 := p.high_zero h (.inr (by norm_num [x,Chart.raw]))
    (by unfold x;rw [C.peak_raw];norm_num [base,Chart.raw,rel])
  have f : j.g (-x) = 0 := by
    apply p.high_zero (by rw [map_neg,h,neg_zero]) (.inl (by rw [e];norm_num [Chart.raw]))
    rw [e,C.peak_raw]
    norm_num [base,Chart.raw,rel]
  have u := p.diff x h
  rw [g,f] at u
  simpa [x,offset_apply,Chart.raw] using u.symm

lemma second {x : X} (h : tau C x = 0) : 0 ≤ j.g x := by
  rcases le_total (x (C.π 2)) (x (C.π 0)) with a|a
  · exact p.high h (.inl a)
  have e := p.diff x h
  rw [p.second_zero,mul_zero,sub_eq_zero] at e
  rw [e]
  exact p.high (by rw [map_neg,h,neg_zero]) (.inl (neg_le_neg a))

lemma on_low (q : Block m k l C) {x : X} (h : tau C x = 0)
    (a : x (C.π 0) ≤ x (C.π 2)) (b : x (C.π 0) ≤ x (C.π 3)) :
    m.S x = peak5 x := by
  have e := p.plus x
  rw [rel_of_nonneg (p.low h a b),rel_of_nonneg (p.second h),
    (q.h.pq (q.w_zero h)).1,sub_zero] at e
  exact (p.top x).trans e.symm

end PosCtx

end MaxFive.Twin.Deg
end
end

/- EqualDegPosTop -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData} {i j : PairGate} {d : ℝ}


def pos_plane {o : OddData} (C : Chart o) : X →ₗ[ℝ] X where
  toFun x := C.raw (x 0) (-x 0) (x 1) (-x 1) (x 2)
  map_add' x y := by
    apply C.ext <;> simp [Chart.raw] <;> ring
  map_smul' a x := by
    apply C.ext <;> simp [Chart.raw]

def pos_open : Set X := {x | |x 1| < |x 0| ∨ max |x 0| |x 1| < x 2}

lemma pos_open_isOpen : IsOpen pos_open :=
  (isOpen_lt (continuous_apply (1 : Fin 5)).abs (continuous_apply (0 : Fin 5)).abs).union
    (isOpen_lt ((continuous_apply (0 : Fin 5)).abs.max (continuous_apply (1 : Fin 5)).abs)
      (continuous_apply (2 : Fin 5)))

lemma pos_open_meet (l : Form X) : ∃ x ∈ pos_open, l x = 0 := by
  let a : X := ![1,0,0,0,0]
  let b : X := ![0,0,1,0,0]
  by_cases h : l b = 0
  · exact ⟨b,.inr (by norm_num [b]),h⟩
  refine ⟨l b • a - l a • b,.inl ?_,?_⟩
  · simpa [a,b] using abs_pos.mpr h
  · simp only [map_sub,map_smul,smul_eq_mul]
    ring

lemma pos_top_sh : Shallow (fun x : X => max (-x 0) (x 2)) := by
  let f : Form X := -LinearMap.proj 0
  let g : Form X := LinearMap.proj 2
  change Shallow (fun x => max (f x) (g x))
  convert (Shallow.lin f).add (Shallow.hinge (g - f)) using 1
  funext x
  rw [LinearMap.sub_apply,rel,← max_add_add_left,add_zero,add_sub_cancel]

namespace PosCtx
variable (p : PosCtx m C i j d)
include p

lemma top_low (q : Block m k l C) (a b c : ℝ) (h : a ≤ -|b|) :
    m.S (C.raw a (-a) b (-b) c) = max (-a) c := by
  have u : a ≤ b := by linarith only [h,neg_le_abs b]
  have v : a ≤ -b := by linarith only [h,le_abs_self b]
  have e : a ≤ -a := by linarith only [h,abs_nonneg b]
  rw [p.on_low q (x := C.raw a (-a) b (-b) c) (by simp [tau_apply,Chart.raw])
    (by simpa [Chart.raw] using u)
    (by simpa [Chart.raw] using v),C.peak_raw,← (abs_eq_max_neg : |b| = max b (-b)),
    max_eq_right e,max_eq_left (by linarith only [h] : |b| ≤ -a)]

lemma top_high (q : Block m k l C) (a b c : ℝ) (h : |b| ≤ a) :
    m.S (C.raw a (-a) b (-b) c) = max (-a) c := by
  let x := C.raw a (-a) b (-b) c
  have e : -x = C.raw (-a) (- -a) (-b) (- -b) (-c) := by
    apply C.ext <;> simp [x,Chart.raw]
  have k := q.h.oddS x
  rw [e,p.top_low q (-a) (-b) (-c) (by rw [abs_neg];exact neg_le_neg h),neg_neg,
    q.ls x (by simp [x,tau_apply,Chart.raw])] at k
  have l : x (C.π 2) + x (C.π 3) + offset C x = c-a := by
    simp [x,offset_apply,Chart.raw]
  rw [l] at k
  change m.S x = _
  rcases le_total (-a) c with s|s
  · rw [max_eq_right s]
    rw [max_eq_left (by linarith only [s] : -c ≤ a)] at k
    linarith only [k]
  rw [max_eq_left s]
  rw [max_eq_right (by linarith only [s] : a ≤ -c)] at k
  linarith only [k]

lemma top_plane (q : Block m k l C) (x : X) :
    m.S (pos_plane C x) = max (-x 0) (x 2) := by
  suffices h : (fun y => m.S (pos_plane C y)) = (fun y : X => max (-y 0) (y 2)) from
    congrFun h x
  refine (m.shS.comp (pos_plane C)).eq_of_open pos_top_sh pos_open_isOpen ?_
    (fun l _ => pos_open_meet l)
  intro y hy
  change m.S (C.raw (y 0) (-y 0) (y 1) (-y 1) (y 2)) = _
  rcases hy with a|a
  · rcases lt_abs.mp a with e|e
    · exact p.top_high q _ _ _ e.le
    exact p.top_low q _ _ _ (by linarith only [e])
  obtain ⟨u,v⟩ := max_lt_iff.mp a
  obtain ⟨f,g⟩ := abs_lt.mp u
  obtain ⟨h,k⟩ := abs_lt.mp v
  let z := C.raw (y 0) (-y 0) (y 1) (-y 1) (y 2)
  have t : tau C z = 0 := by simp [z,tau_apply,Chart.raw]
  have n : ∀ l, l ≠ C.π 4 → z l < z (C.π 4) := by
    intro l hl
    obtain ⟨r,rfl⟩ := C.π.surjective l
    fin_cases r <;> simp [z,Chart.raw] at hl ⊢ <;> linarith only [f,g,h,k]
  obtain ⟨r,s,hs⟩ := q.nearS z t n
  change m.S z = max (-y 0) (y 2)
  rw [hs.self_of_nhds,t,abs_zero,mul_zero,mul_zero,add_zero,add_zero,
    max_eq_right (by linarith only [f])]
  simp [z,Chart.raw]

lemma at_T (q : Block m k l C) : i.g C.T < 0 := by
  let y : X := ![0,1,0,0,0]
  have e : pos_plane C y = C.T := by
    apply C.ext <;> simp [pos_plane,y,Chart.T,Chart.x,Chart.raw,C.beta_zero q.ha]
  have z := p.top_plane q y
  rw [e] at z
  have a : m.S C.T = 0 := by simpa [y] using z
  have t : tau C C.T = 0 := by rw [Chart.T,tau_x,mul_zero]
  have b : m.Ap C.T = 1 := by
    rw [p.flat _ t]
    norm_num [base,Chart.T,Chart.x,Chart.raw,rel]
  linarith only [a,b,p.top C.T,p.second t]

end PosCtx

end MaxFive.Twin.Deg
end
end

/- EqualDegPosAxis -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData} {i j : PairGate} {d : ℝ}


def pos_path {o : OddData} (C : Chart o) (r : ℝ) := C.raw 0 (-1) 0 0 (-r)

lemma pos_path_tau {o : OddData} (C : Chart o) (r : ℝ) : tau C (pos_path C r) = -1 := by
  simp [pos_path,tau_apply,Chart.raw]

lemma pos_path_base {o : OddData} (C : Chart o) (r : ℝ) : base C (pos_path C r) = 0 := by
  simp [pos_path,base,Chart.raw,rel]

lemma pos_path_peak {o : OddData} (C : Chart o) {r : ℝ} (h : 0 ≤ r) :
    peak5 (pos_path C r) = 0 := by
  rw [pos_path,C.peak_raw]
  norm_num [max_eq_left (neg_nonpos.mpr h)]

lemma pos_path_zero {o : OddData} (C : Chart o) : pos_path C 0 = -e5 (C.π 1) := by
  apply C.ext <;> simp [pos_path,Chart.raw,e5]

lemma pos_path_cont {o : OddData} (C : Chart o) : Continuous (pos_path C) := by
  apply continuous_pi
  intro i
  obtain ⟨k,rfl⟩ := C.π.surjective i
  fin_cases k <;> simp [pos_path,Chart.raw] <;> first | exact continuous_const | exact continuous_neg

namespace PosCtx
variable (p : PosCtx m C i j d)
include p

lemma forward (q : Block m k l C) (x : X) (hx : 0 < tau C x) : m.Ap x = base C x := by
  have a : ∀ᶠ y in 𝓝 C.T, peak5 y = y (C.π 2) := by
    apply peak_single
    intro s hs
    obtain ⟨n,rfl⟩ := C.π.surjective s
    fin_cases n <;> simp [Chart.T,Chart.x,Chart.raw,C.beta_zero q.ha] at hs ⊢
  have b : ∀ᶠ y in 𝓝 C.T, y (C.π 0) < y (C.π 2) :=
    (continuous_apply _).continuousAt.eventually_lt (continuous_apply _).continuousAt
      (by norm_num [Chart.T,Chart.x,Chart.raw])
  have c : ∀ᶠ y in 𝓝 C.T, y (C.π 3) < y (C.π 0) :=
    (continuous_apply _).continuousAt.eventually_lt (continuous_apply _).continuousAt
      (by norm_num [Chart.T,Chart.x,Chart.raw])
  have e : ∀ᶠ y in 𝓝 C.T, i.g y < 0 := i.sh.cont.continuousAt.eventually_lt_const (p.at_T q)
  obtain ⟨t,ht,u,v,w,f⟩ := (tiny_pos.and ((pos_ray C.T x).eventually
    (a.and (b.and (c.and e))))).exists
  let y := C.T + t • x
  have yt : tau C y = tau C (t • x) := by
    unfold y
    rw [map_add,Chart.T,tau_x,mul_zero,zero_add]
  have yo : offset C y = offset C (t • x) := by
    unfold y
    rw [map_add,Chart.T,offset_x C q.ha,sub_zero,zero_add]
  have h : m.Ap y = base C y := by
    rw [← p.nonneg_gate (x:=y) f (by rw [yt,map_smul,smul_eq_mul];exact mul_pos ht hx),
      u,base,rel_of_nonneg (sub_nonneg.mpr v.le),rel_of_nonpos (sub_nonpos.mpr w.le)]
    ring
  have g := p.same y (t • x) yt yo
  rw [h,sub_self,m.shAp.hom ht.le,(base_sh C).hom ht.le] at g
  exact mul_left_cancel₀ ht.ne' (sub_eq_zero.mp g.symm)

lemma backwards (q : Block m k l C) {x : X} (hx : tau C x = -1) :
    m.Ap x = base C x + m.Ap (pos_path C 0) := by
  let y := pos_path C 0
  have hy : tau C y = -1 := pos_path_tau C _
  obtain ⟨L,h⟩ := (m.shAp.sub (base_sh C)).odd
  have ux := h x
  have uy := h y
  have hz := h (x-y)
  have t : tau C (x-y) = 0 := by rw [map_sub,hx,hy,sub_self]
  rw [p.flat _ t,p.flat _ (by rw [map_neg,t,neg_zero] : tau C (-(x-y)) = 0),map_sub] at hz
  rw [p.forward q (-x) (by rw [map_neg,hx];norm_num)] at ux
  rw [p.forward q (-y) (by rw [map_neg,hy];norm_num),
    show base C y = 0 from pos_path_base C 0] at uy
  change m.Ap x = base C x + m.Ap y
  linarith only [ux,uy,hz]

lemma path_start (su : m.u.s = 1) (sv : m.v.s = 1) :
    m.S (pos_path C 0) = 0 ∧ m.Ap (pos_path C 0) ≤ -d := by
  let z := pos_path C 0
  have b := (p.bound z).2
  have t : tau C z = -1 := pos_path_tau C _
  have v : peak5 z = 0 := pos_path_peak C le_rfl
  rw [show base C z = 0 from pos_path_base C 0,t] at b
  have a := m.plus z
  rw [Gate.val,Gate.val,su,sv,one_mul,one_mul] at a
  have h : m.S z = m.p z := by
    rw [Twin.S,su,sv,one_mul,one_mul]
    have zero : m.u.g z = 0 ∨ m.v.g z = 0 := by
      unfold z
      rw [pos_path_zero]
      exact m.axis_some_zero _
    rcases zero with e|e
    · rw [e,rel_of_nonpos le_rfl] at a
      rcases le_total (m.v.g z) 0 with o|o
      · rw [rel_of_nonpos o] at a
        linarith only [a,b,v,m.p_nonneg z]
      rw [rel_of_nonneg o] at a
      linarith only [a,e,v]
    · rw [e,rel_of_nonpos le_rfl] at a
      rcases le_total (m.u.g z) 0 with o|o
      · rw [rel_of_nonpos o] at a
        linarith only [a,b,v,m.p_nonneg z]
      rw [rel_of_nonneg o] at a
      linarith only [a,e,v]
  have s : m.S z = 0 := by linarith only [h,v,m.p_nonneg z,p.leS z]
  have f := p.minus z
  rw [t] at f
  have gi : 0 ≤ i.g z := by
    linarith only [p.plus z,p.top z,s,h,v,rel_nonneg (i.g z),le_rel (j.g z)]
  exact ⟨s,by linarith only [gi,v,f,le_rel (i.g z-d*(-1)),rel_nonneg (j.g z+d*(-1)),m.q_nonneg z]⟩

lemma far (q : Block m k l C) : ∃ r, 0 < r ∧ m.S (pos_path C r) < 0 := by
  obtain ⟨a,b,h⟩ := q.near_negZ
  let v := C.raw (-3) 0 (-1) (-1) 0
  obtain ⟨t,ht,k⟩ := (tiny_pos.and ((pos_ray (-C.Z) v).eventually h)).exists
  have e : -C.Z + t • v = C.raw (-3*t) 0 (-t) (-t) (-1) := by
    apply C.ext <;> simp [v,Chart.Z,Chart.x,Chart.raw] <;> ring
  have g := p.leS (-C.Z + t • v)
  rw [k,e,C.peak_raw] at g
  have f : tau C (C.raw (-3*t) 0 (-t) (-t) (-1)) = -t := by
    simp [tau_apply,Chart.raw]
    ring
  rw [f,abs_neg,abs_of_pos ht,max_eq_right (by linarith only [ht] : -3*t ≤ 0),
    max_self,max_eq_left (neg_nonpos.mpr ht.le),max_eq_left (by norm_num : (-1:ℝ) ≤ 0)] at g
  have be : b ≤ a := by
    rw [show C.raw (-3*t) 0 (-t) (-t) (-1) (C.π 1) = 0 by simp [Chart.raw]] at g
    apply le_of_mul_le_mul_right _ ht
    linarith only [g]
  obtain ⟨s,hs,w⟩ := (tiny_pos.and ((pos_ray (-C.Z) (pos_path C 0)).eventually h)).exists
  have l : -C.Z + s • pos_path C 0 = s • pos_path C (1/s) := by
    apply C.ext <;> simp [pos_path,Chart.Z,Chart.x,Chart.raw,hs.ne']
  rw [l,m.shS.hom hs.le,map_smul,smul_eq_mul,pos_path_tau,mul_neg_one,abs_neg,abs_of_pos hs] at w
  have u : (s • pos_path C (1/s)) (C.π 1) = -s := by simp [pos_path,Chart.raw]
  rw [u] at w
  refine ⟨1/s,by positivity,?_⟩
  by_contra! bad
  linarith only [hs,w,mul_le_mul_of_nonneg_right be hs.le,mul_nonneg hs.le bad]

lemma path_hits (q : Block m k l C) (su : m.u.s = 1) (sv : m.v.s = 1) :
    ∃ r, 0 < r ∧ -d < m.S (pos_path C r) ∧ m.S (pos_path C r) < 0 := by
  let F (r : ℝ) := m.S (pos_path C r)
  have hc : Continuous F := m.shS.cont.comp (pos_path_cont C)
  obtain ⟨r,h,f⟩ := p.far q
  have z : F 0 = 0 := (p.path_start su sv).1
  let y := max (-d) (F r) / 2
  have u : max (-d) (F r) < 0 := max_lt (neg_neg_of_pos p.pos) f
  have a : -d < y := by unfold y;linarith only [u,le_max_left (-d) (F r)]
  have b : F r < y := by unfold y;linarith only [u,le_max_right (-d) (F r)]
  have c : y < 0 := by unfold y;linarith only [u]
  obtain ⟨t,⟨t₀,_⟩,e⟩ := intermediate_value_Icc' h.le hc.continuousOn
    (show y ∈ Set.Icc (F r) (F 0) from ⟨b.le,c.le.trans_eq z.symm⟩)
  refine ⟨t,?_,a.trans_eq e.symm,e.trans_lt c⟩
  rcases t₀.eq_or_lt with et|et
  · rw [← et,z] at e
    exact (c.ne e.symm).elim
  exact et

end PosCtx

end MaxFive.Twin.Deg
end
end

/- EqualDegPosJet -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData} {i j : PairGate} {d : ℝ}


def pos_dir {o : OddData} (C : Chart o) (a b : ℝ) := C.raw 0 (a+b) a b 0

def PosContact {o : OddData} (C : Chart o) (F : X → ℝ) (y : X) : Prop :=
  F y ≤ peak5 y - base C y ∧ (peak5 y = base C y → F y = 0)

lemma pos_contact_jet {o : OddData} {A : Chart o} {F K : X → ℝ} {r : ℝ}
    (hr : 0 < r) (h : ∀ᶠ y in 𝓝 (pos_path A r), tau A y = -1 → PosContact A F y)
    (hk : Jet F (pos_path A r) K) (a b : ℝ) :
    K (pos_dir A a b) ≤ max 0 (max a b) - (rel a + rel b) ∧
      (max 0 (max a b) = rel a + rel b → K (pos_dir A a b) = 0) := by
  let x := pos_path A r
  let v := pos_dir A a b
  have z : F x = 0 := (h.self_of_nhds (pos_path_tau A r)).2
    ((pos_path_peak A hr.le).trans (pos_path_base A r).symm)
  have small : ∀ᶠ y in 𝓝 x, y (A.π 1) < 0 :=
    (continuous_apply _).continuousAt.eventually_lt_const (by norm_num [x,pos_path,Chart.raw])
  obtain ⟨t,ht,⟨u,g⟩,k⟩ := (tiny_pos.and (((pos_ray x v).eventually (h.and small)).and
    (hk v))).exists
  let y := x + t • v
  have e : y = A.raw 0 (-1+t*(a+b)) (t*a) (t*b) (-r) := by
    apply A.ext <;> simp [y,x,v,pos_path,pos_dir,Chart.raw]
  have hy : tau A y = -1 := by
    rw [e,tau_apply]
    simp [Chart.raw]
    ring
  have l : -1+t*(a+b) ≤ 0 := by
    change y (A.π 1) < 0 at g
    rw [e] at g
    simpa [Chart.raw] using g.le
  have m : peak5 y = t*max 0 (max a b) := by
    rw [e,A.peak_raw,max_eq_left l,
      max_eq_left ((neg_nonpos.mpr hr.le).trans (le_max_left _ _)),
      mul_max_of_nonneg _ _ ht.le,mul_zero,mul_max_of_nonneg _ _ ht.le]
  have n : base A y = t*(rel a+rel b) := by
    rw [e,base]
    simp [Chart.raw,rel,mul_add,mul_max_of_nonneg _ _ ht.le]
  have f : F y = t*K v := by
    change F y = F x + t*K v at k
    rwa [z,zero_add] at k
  obtain ⟨le,eq⟩ := u hy
  change F y ≤ peak5 y - base A y at le
  rw [f,m,n,← mul_sub] at le
  refine ⟨le_of_mul_le_mul_left le ht,fun he => ?_⟩
  have e0 : F y = 0 := eq (m.trans ((congrArg (fun a : ℝ => t*a) he).trans n.symm))
  exact (mul_eq_zero.mp (f.symm.trans e0)).resolve_left ht.ne'

lemma pos_no_contact {o : OddData} {A : Chart o} {F : X → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : Shallow F)
    (h : ∀ᶠ y in 𝓝 (pos_path A r), tau A y = -1 → PosContact A F y) : False := by
  obtain ⟨K,hk,sk⟩ := hf.jet (pos_path A r)
  obtain ⟨L,odd⟩ := sk.odd
  have e := pos_contact_jet hr h hk
  have zero (a b : ℝ) (u : max 0 (max a b) = rel a + rel b)
      (w : max 0 (max (-a) (-b)) = rel (-a) + rel (-b)) : L (pos_dir A a b) = 0 := by
    have v : -pos_dir A a b = pos_dir A (-a) (-b) := by
      apply A.ext <;> simp [pos_dir,Chart.raw] <;> ring
    rw [← odd,v,(e _ _).2 u,(e _ _).2 w,sub_zero]
  have a := zero 1 0 (by norm_num [rel]) (by norm_num [rel])
  have b := zero 0 1 (by norm_num [rel]) (by norm_num [rel])
  have c : L (pos_dir A 1 1) = 0 := by
    have i : pos_dir A 1 1 = pos_dir A 1 0 + pos_dir A 0 1 := by
      apply A.ext <;> norm_num [pos_dir,Chart.raw]
    rw [i,map_add,a,b,add_zero]
  have n : -pos_dir A 1 1 = pos_dir A (-1) (-1) := by
    apply A.ext <;> norm_num [pos_dir,Chart.raw]
  rw [← odd,n,(e (-1) (-1)).2 (by norm_num [rel]),sub_zero] at c
  have d := (e 1 1).1
  rw [c] at d
  norm_num [rel] at d

namespace PosCtx
variable (p : PosCtx m C i j d)
include p

lemma inactive_p {r : ℝ} (hr : 0 < r) (hi : i.g (pos_path C r) < 0)
    (hj : 0 < j.g (pos_path C r)) : m.p (pos_path C r) = 0 := by
  let x := pos_path C r
  by_contra bad
  have ht : 0 < -m.T x := lt_of_not_ge fun e => bad (rel_of_nonpos e)
  obtain ⟨A,ha,sa⟩ := m.shAp.jet x
  obtain ⟨_,hu,_⟩ := i.sh.jet x
  obtain ⟨V,hv,sv⟩ := j.sh.jet x
  obtain ⟨T,hw,sw⟩ := m.shT.neg.jet x
  have jet : Jet peak5 x (fun y => A y + 0 + V y - T y) := by
    rw [funext p.plus]
    exact ((ha.add (hu.rel_of_neg hi)).add (hv.rel_of_pos hj)).sub (hw.rel_of_pos ht)
  have hx : fullPeak x = 0 := pos_path_peak C hr.le
  have g (a : Fin 5) (z : x (C.π a) = 0) : x (C.π a) = fullPeak x := z.trans hx.symm
  apply peakJet_not_shallow (g 0 (by simp [x,pos_path,Chart.raw]))
    (g 2 (by simp [x,pos_path,Chart.raw])) (g 3 (by simp [x,pos_path,Chart.raw]))
    (by simp) (by simp) (by simp)
  rw [(Jet.peak5 x).unique jet]
  exact ((sa.add Shallow.zero).add sv).sub sw

end PosCtx

end MaxFive.Twin.Deg
end
end

/- EqualDegPos -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData} {i j : PairGate} {d : ℝ}

namespace PosCtx
variable (p : PosCtx m C i j d)
include p


lemma center {r : ℝ} (hr : 0 < r) (a : m.Ap (pos_path C r) ≤ -d)
    (lo : -d < m.S (pos_path C r)) (hi : m.S (pos_path C r) < 0) :
    let x := pos_path C r
    i.g x < 0 ∧ 0 < j.g x ∧ 0 < i.g x + d ∧ m.N x < 0 := by
  let x := pos_path C r
  have h : peak5 x = 0 := pos_path_peak C hr.le
  have t : tau C x = -1 := pos_path_tau C _
  have e := p.plus x
  have f := p.minus x
  rw [t,mul_neg_one,sub_neg_eq_add,← sub_eq_add_neg] at f
  have u : 0 < j.g x := by
    by_contra! bad
    rw [rel_of_nonpos bad] at e
    rcases le_total (i.g x) 0 with g|g
    · rw [rel_of_nonpos g] at e
      linarith only [e,h,a,p.pos,m.p_nonneg x]
    rw [rel_of_nonneg g] at e
    linarith only [e,f,m.p_nonneg x,m.q_nonneg x,le_rel (i.g x+d),rel_nonneg (j.g x-d),p.pos]
  rw [rel_of_nonneg u.le] at e
  have v : i.g x < 0 := by
    by_contra! bad
    rw [rel_of_nonneg bad] at e
    linarith only [e,h,m.p_nonneg x,p.top x,hi]
  rw [rel_of_nonpos v.le,p.inactive_p hr v u] at e
  have w : 0 < i.g x + d := by linarith only [lo,p.top x,e,h]
  have jn : 0 ≤ j.g x - d := by linarith only [a,e,h]
  rw [rel_of_nonneg w.le,rel_of_nonneg jn] at f
  have qj : 0 < m.q x := by linarith only [hi,p.top x,f,h]
  refine ⟨v,u,w,?_⟩
  exact neg_pos.mp ((lt_max_iff.mp qj).resolve_left (lt_irrefl _))

lemma contact (q : Block m k l C) (a : m.Ap (pos_path C 0) ≤ -d)
    (y : X) (ht : tau C y = -1) (hi : i.g y < 0) (hj : 0 < j.g y)
    (hi' : 0 < i.g y + d) (hn : m.N y < 0) :
    PosContact C (fun z => m.S z - m.N z - base C z) y := by
  have f := p.minus y
  rw [ht,mul_neg_one,sub_neg_eq_add,← sub_eq_add_neg,rel_of_nonneg hi'.le,
    Twin.q,rel_of_nonneg (neg_nonneg.mpr hn.le)] at f
  constructor
  · linarith only [f,p.top y,le_rel (j.g y - d)]
  intro z
  have e := p.plus y
  rw [rel_of_nonpos hi.le,rel_of_nonneg hj.le,p.backwards q ht] at e
  have b : 0 ≤ j.g y - d := by linarith only [e,a,z,m.p_nonneg y]
  rw [rel_of_nonneg b] at f
  linarith only [f,z,p.top y]

theorem impossible (q : Block m k l C) (su : m.u.s = 1) (sv : m.v.s = 1) : False := by
  obtain ⟨r,hr,lo,hi⟩ := p.path_hits q su sv
  have a := (p.path_start su sv).2
  have b : m.Ap (pos_path C r) ≤ -d := by
    rw [p.backwards q (pos_path_tau C r),pos_path_base,zero_add]
    exact a
  obtain ⟨u,v,w,n⟩ := p.center hr b lo hi
  apply pos_no_contact (A := C) hr ((m.shS.sub m.shN).sub (base_sh C))
  have hc : Continuous (fun y => i.g y + d) := i.sh.cont.add continuous_const
  filter_upwards [i.sh.cont.continuousAt.eventually_lt_const u,
    j.sh.cont.continuousAt.eventually_const_lt v,hc.continuousAt.eventually_const_lt w,
    m.shN.cont.continuousAt.eventually_lt_const n] with y hy hz hw hn
  exact fun ht => p.contact q a y ht hy hz hw hn

end PosCtx

theorem Block.no_positive (q : Block m k l C) (su : m.u.s = 1) (sv : m.v.s = 1) : False := by
  obtain ⟨i,j,d,p⟩ := q.orient_pos su sv
  exact p.impossible q su sv

end MaxFive.Twin.Deg
end
end

/- EqualDeg -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData}

theorem Deg.Directed.impossible (q : Deg.Directed m k l C) : False := by
  rcases m.u.sign with su|su <;> rcases m.v.sign with sv|sv
  · exact q.block.no_positive su sv
  · exact q.block.no_mixed su sv
  · exact q.swap.block.no_mixed sv su
  · have g := q.mass
    rw [su,sv] at g
    linarith only [g,q.bu,q.bv]

theorem EqPair.no_degenerate (h : m.EqPair k l) (C : Chart m.oddData)
    (hz : m.u.w C.Z = 0) : False := by
  rcases Deg.sign_pair (C := C) h hz with ⟨u,v⟩|⟨u,v⟩
  · exact (show Deg.Directed m k l C from ⟨h,hz,u,v⟩).impossible
  let F : Chart m.flipBoth.oddData :=
    ⟨C.π,C.α,C.β,C.beta_nonneg,C.beta_le_alpha,C.sum_le,fun x => by
      rw [m.flipBoth_V]
      exact C.mem x⟩
  have q : Deg.Directed m.flipBoth k l F := by
    refine ⟨h.flip,?_,?_,?_⟩
    · rw [m.flipBoth_w,LinearMap.neg_apply]
      exact neg_eq_zero.mpr hz
    · rw [m.flipBoth_b,LinearMap.neg_apply]
      exact neg_nonneg.mpr u
    · rw [m.flipBoth_b',LinearMap.neg_apply]
      exact neg_nonneg.mpr v
  exact q.impossible

end MaxFive.Twin
end
end

/- EqualRepeatBase -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

/-- A sample of the common zero plane with both odd coordinates oriented
nonnegatively. Positions zero and four coincide on the common kernel. -/
structure CopyRow (m : Twin) where
  π : Equiv.Perm (Fin 5)
  spec : ChartSpec m.oddData π 1 0
  z : X
  zero : m.u.w z = 0
  u : 0 ≤ m.u.b z
  v : 0 ≤ m.v.b z
  pos : 0 < m.u.b z + m.v.b z
  first : m.u.w (e5 (π 0)) ≠ 0
  last : m.u.w (e5 (π 4)) ≠ 0

namespace CopyRow
variable {m : Twin} {k l : ℝ} (D : CopyRow m)

def chart : Chart m.oddData := ⟨D.π,1,0,le_rfl,zero_le_one,by norm_num,D.spec⟩

def C (i : Fin 5) : Form X := LinearMap.proj (D.π i)
def Q : Form X := D.C 2 + D.C 3
def P : Form X := D.C 0 + D.C 1 - D.Q
def R : Form X := D.C 4 + D.C 1 - D.Q
def p : ℝ := D.P D.z
def r : ℝ := D.R D.z
def lo : ℝ := m.L D.z - D.Q D.z
def hi : ℝ := m.LS D.z - D.Q D.z

def e (i : Fin 5) := e5 (D.π i)

lemma C_apply (i : Fin 5) (x : X) : D.C i x = x (D.π i) := rfl
lemma Q_apply (x : X) : D.Q x = x (D.π 2) + x (D.π 3) := rfl
lemma P_apply (x : X) : D.P x = x (D.π 0) + x (D.π 1) - D.Q x := rfl
lemma R_apply (x : X) : D.R x = x (D.π 4) + x (D.π 1) - D.Q x := rfl

lemma e_apply (i j : Fin 5) : D.e i (D.π j) = if j = i then 1 else 0 := by
  simp [e,e5,Pi.single_apply]

lemma kernel (x : X) : x ∈ m.oddData.V ↔ D.P x = 0 ∧ D.R x = 0 := by
  rw [D.spec,D.P_apply,D.R_apply,D.Q_apply]
  constructor
  · rintro ⟨c,s,t,h₁,h₂,h₃,h₄,h₅⟩
    rw [h₁,h₂,h₃,h₄,h₅]
    constructor <;> ring
  · rintro ⟨h₁,h₂⟩
    let c := (x (D.π 2)+x (D.π 3))/2
    refine ⟨c,x (D.π 0)-c,x (D.π 2)-c,?_⟩
    unfold c
    exact ⟨by ring,by linarith only [h₁],by ring,by ring,by linarith only [h₁,h₂]⟩

lemma kernel_L {x : X} (hx : x ∈ m.oddData.V) : m.L x = D.Q x := by
  obtain ⟨c,s,t,h₀,h₁,h₂,h₃,h₄⟩ := (D.spec x).mp hx
  have eq : D.chart.x c 0 s t 0 = x := by
    apply D.chart.ext <;> simp [chart,Chart.x,Chart.raw,h₀,h₁,h₂,h₃,h₄,sub_eq_add_neg]
  have hh := D.chart.L_kernel c s t
  rw [eq] at hh
  change m.L x = 2*c at hh
  rw [D.Q_apply,h₂,h₃,hh]
  ring

lemma kernel_b {x : X} (hp : D.P x = 0) (hr : D.R x = 0) :
    m.u.b x = 0 ∧ m.v.b x = 0 := (m.V_iff_b _).mp ((D.kernel x).mpr ⟨hp,hr⟩)

lemma same {x : X} (hp : D.P x = D.p) (hr : D.R x = D.r) :
    m.u.b x = m.u.b D.z ∧ m.v.b x = m.v.b D.z ∧
    m.L x = D.Q x+D.lo ∧ m.LS x = D.Q x+D.hi := by
  have hv : x-D.z ∈ m.oddData.V := (D.kernel _).mpr
    ⟨by rw [map_sub,hp,p,sub_self],by rw [map_sub,hr,r,sub_self]⟩
  obtain ⟨h₁,h₂⟩ := (m.V_iff_b _).mp hv
  have h₃ := D.kernel_L hv
  rw [map_sub] at h₁ h₂
  rw [map_sub,map_sub] at h₃
  refine ⟨sub_eq_zero.mp h₁,sub_eq_zero.mp h₂,?_,?_⟩
  · unfold lo
    linarith only [h₃]
  · rw [hi,m.LS_apply,m.LS_apply,sub_eq_zero.mp h₁,sub_eq_zero.mp h₂]
    linarith only [h₃]

lemma w_form (h : m.EqPair k l) (x : X) :
    m.u.w x = D.P x * m.u.w (D.e 0) + D.R x * m.u.w (D.e 4) := by
  have hz : x - D.P x • D.e 0 - D.R x • D.e 4 ∈ m.oddData.V := by
    rw [D.kernel]
    simp only [map_sub,map_smul,smul_eq_mul]
    norm_num [D.P_apply,D.R_apply,D.Q_apply,D.e_apply]
  have he := LinearMap.mem_ker.mp (h.V_le hz)
  rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  linarith only [he]

lemma w_rel (h : m.EqPair k l) :
    D.p * m.u.w (D.e 0) + D.r * m.u.w (D.e 4) = 0 :=
  (D.w_form h D.z).symm.trans D.zero

lemma nz (h : m.EqPair k l) : D.p ≠ 0 ∧ D.r ≠ 0 := by
  have he := D.w_rel h
  have hn : ¬(D.p = 0 ∧ D.r = 0) := by
    rintro ⟨hp,hr⟩
    obtain ⟨hu,hv⟩ := D.kernel_b (x := D.z) hp hr
    linarith only [hu,hv,D.pos]
  constructor
  · intro hp
    rw [hp,zero_mul,zero_add] at he
    exact hn ⟨hp,(mul_eq_zero.mp he).resolve_right D.last⟩
  · intro hr
    rw [hr,zero_mul,add_zero] at he
    exact hn ⟨(mul_eq_zero.mp he).resolve_right D.first,hr⟩

lemma w_one (h : m.EqPair k l) :
    m.u.w (D.e 1) = m.u.w (D.e 0) + m.u.w (D.e 4) := by
  rw [D.w_form h (D.e 1)]
  norm_num [D.P_apply,D.R_apply,D.Q_apply,D.e_apply]

lemma w_two (h : m.EqPair k l) :
    m.u.w (D.e 2) = -(m.u.w (D.e 0) + m.u.w (D.e 4)) := by
  rw [D.w_form h (D.e 2)]
  norm_num [D.P_apply,D.R_apply,D.Q_apply,D.e_apply,neg_add,add_comm]

lemma width : D.hi - D.lo = m.u.s*m.u.b D.z + m.v.s*m.v.b D.z := by
  rw [hi,lo,m.LS_apply]
  ring

end CopyRow

end MaxFive.Twin
end
end

/- EqualRepeatSigns -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

namespace CopyRow
variable {m : Twin} {k l : ℝ} (D : CopyRow m)

def Sample (m : Twin) (x : X) (d : ℝ) : Prop :=
  ∃ (y : X) (r : ℝ), m.Ap y = m.Ap x + r ∧ m.S y = m.S x + r ∧
    m.u.w y = m.u.w x ∧ peak5 y = r+d

lemma no_both_pos (h : m.EqPair k l) (hu : m.u.s = 1) (hv : m.v.s = 1)
    (i : Fin 5) (he : Sample m (-e5 i) (-1)) : False := by
  obtain ⟨y,r,a,b,_,e⟩ := he
  have hz := m.minus y
  rw [← h.equalA,Gate.val,Gate.val] at hz
  have hs := h.S_minus y
  change peak5 y = m.Ap y + m.u.s * rel (m.u.minus.g y) + m.v.s * rel (m.v.minus.g y) + m.q y at hz
  rw [hu,hv,one_mul,one_mul] at hz hs
  have ha : m.Ap (-e5 i) < 0 := by
    linarith only [hz,a,e,rel_nonneg (m.u.minus.g y),rel_nonneg (m.v.minus.g y),m.q_nonneg y]
  have hb : m.S (-e5 i) < 0 := by
    linarith only [hz,hs,b,e,le_rel (m.u.minus.g y),le_rel (m.v.minus.g y),m.q_nonneg y]
  have hp := m.plus (-e5 i)
  rw [peak5_neg_e,Gate.val,Gate.val,hu,hv,one_mul,one_mul] at hp
  rw [S,hu,hv,one_mul,one_mul] at hb
  have h₀ := m.p_nonneg (-e5 i)
  rcases h.some_zero i with g|g
  · rw [g,rel_of_nonpos le_rfl] at hp
    rw [g] at hb
    rcases le_total (m.v.g (-e5 i)) 0 with t|t
    · rw [rel_of_nonpos t] at hp
      linarith only [ha,hp,h₀]
    rw [rel_of_nonneg t] at hp
    linarith only [hb,hp,h₀]
  rw [g,rel_of_nonpos le_rfl] at hp
  rw [g] at hb
  rcases le_total (m.u.g (-e5 i)) 0 with t|t
  · rw [rel_of_nonpos t] at hp
    linarith only [ha,hp,h₀]
  rw [rel_of_nonneg t] at hp
  linarith only [hb,hp,h₀]

lemma Sample.bounds (h : m.EqPair k l) (hu : m.u.s = 1) (hv : m.v.s = -1)
    {x : X} {d : ℝ} (a : Sample m x d) :
    (d ≤ m.Ap x ∨ d ≤ m.S x) ∧ (m.Ap x ≤ d ∨ m.S x ≤ d) := by
  obtain ⟨y,r,ha,hb,_,he⟩ := a
  obtain ⟨hp,hq⟩ := h.mixed_bounds hu hv y
  rw [ha,hb,he,le_max_iff] at hq
  rw [ha,hb,he,min_le_iff] at hp
  constructor
  · exact hq.imp (fun e => by linarith only [e]) (fun e => by linarith only [e])
  exact hp.imp (fun e => by linarith only [e]) (fun e => by linarith only [e])

lemma Sample.extreme (h : m.EqPair k l) (hu : m.u.s = 1) (hv : m.v.s = -1)
    {x : X} {d : ℝ} (a : Sample m x d) (hw : m.u.w x * (m.S x-m.Ap x) < 0) :
    d = m.Ap x ∨ d = m.S x := by
  obtain ⟨y,r,ha,hb,hc,he⟩ := a
  have hy : m.u.w y * (m.S y - m.Ap y) < 0 := by
    rw [hc,ha,hb,add_sub_add_right_eq_sub]
    exact hw
  have ht := h.mixed_extreme hu hv y hy
  rw [he,ha,hb] at ht
  exact ht.imp (fun e => by linarith only [e]) (fun e => by linarith only [e])

lemma mixed_upper (h : m.EqPair k l) (hu : m.u.s = 1) (hv : m.v.s = -1)
    (i : Fin 5) (hw : 0 < m.u.w (-e5 i))
    (a : Sample m (-e5 i) 1) (b : Sample m (-e5 i) (1/2)) : 0 < m.S (-e5 i) := by
  by_contra! hn
  have h₁ := (a.bounds h hu hv).1.resolve_right (by linarith only [hn])
  have hz := h.mixed_axis hu hv i
  rw [peak5_neg_e] at hz
  have h₂ := hz.resolve_left (by linarith only [h₁])
  rcases b.extreme h hu hv (mul_neg_of_pos_of_neg hw
      (by linarith only [hn,h₁])) with he|he
  · linarith only [he,h₁]
  linarith only [he,h₂]

lemma mixed_lower (h : m.EqPair k l) (hu : m.u.s = 1) (hv : m.v.s = -1)
    (i : Fin 5) (hw : m.u.w (-e5 i) < 0)
    (a : Sample m (-e5 i) (-1)) (b : Sample m (-e5 i) (-1/2)) :
    m.Ap (-e5 i) = 0 ∧ m.u.g (-e5 i) < 0 := by
  have hs : m.S (-e5 i) < 0 := by
    by_contra! hn
    have h₁ := (a.bounds h hu hv).2.resolve_right (by linarith only [hn])
    have hz := h.mixed_axis hu hv i
    rw [peak5_neg_e] at hz
    have h₂ := hz.resolve_left (by linarith only [h₁])
    rcases b.extreme h hu hv (mul_neg_of_neg_of_pos hw
        (by linarith only [hn,h₁])) with he|he
    · linarith only [he,h₁]
    linarith only [he,h₂]
  have hz := h.mixed_axis hu hv i
  rw [peak5_neg_e] at hz
  have ha := (hz.resolve_right hs.ne').symm
  refine ⟨ha,?_⟩
  rw [EqPair.mixed_S hu hv,ha,zero_add] at hs
  rcases h.some_zero i with g|g
  · have hp := EqPair.mixed_plus hu hv (-e5 i)
    rw [peak5_neg_e,ha,g,rel_of_nonpos le_rfl,rel_of_nonneg
      (by linarith only [g,hs] : 0 ≤ m.v.g (-e5 i))] at hp
    linarith only [g,hs,hp,m.p_nonneg (-e5 i)]
  linarith only [g,hs]

end CopyRow

end MaxFive.Twin
end
end

/- EqualRepeatPeak -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

namespace CopyRow
variable {m : Twin} {k l : ℝ} (D : CopyRow m)

def pair (x : X) := max (x (D.π 2)) (x (D.π 3))

def edge (i : Fin 5) (x : X) :=
  x (D.π i) + rel (x (D.π 2)-x (D.π i)) + rel (x (D.π 3)-x (D.π i))

lemma sh_pair : Shallow D.pair := by
  have he : D.pair = fun x => D.C 2 x + rel ((D.C 3-D.C 2) x) := by
    funext x
    rw [pair,rel,← max_add_add_left,add_zero,LinearMap.sub_apply,add_sub_cancel]
    rfl
  rw [he]
  exact (Shallow.lin (D.C 2)).add (.hinge (D.C 3-D.C 2))

lemma sh_edge (i : Fin 5) : Shallow (D.edge i) :=
  ((Shallow.lin (D.C i)).add (.hinge (D.C 2-D.C i))).add (.hinge (D.C 3-D.C i))

lemma peak (x : X) :
    peak5 x = max (max (max (x (D.π 0)) (x (D.π 1))) (D.pair x)) (x (D.π 4)) := by
  have he : D.chart.raw (x (D.π 0)) (x (D.π 1)) (x (D.π 2)) (x (D.π 3)) (x (D.π 4)) = x := by
    apply D.chart.ext <;> simp [chart,Chart.raw]
  exact (congrArg peak5 he.symm).trans (D.chart.peak_raw _ _ _ _ _)

lemma edge_eq (i : Fin 5) (x : X) :
    D.edge i x = max (max (x (D.π i)) (D.pair x)) (D.Q x - x (D.π i)) := by
  have h (u v : ℝ) : u+rel (v-u) = max u v := by
    rw [rel,← max_add_add_left,add_zero,add_sub_cancel]
  rw [edge,pair,D.Q_apply,h,rel,
    ← max_add_add_left,add_zero,← max_add_add_right,add_sub_cancel]
  rw [show x (D.π 2)+(x (D.π 3)-x (D.π i)) = x (D.π 2)+x (D.π 3)-x (D.π i) by ring]
  simp only [max_assoc]

lemma near_pair {x : X} (h₀ : x (D.π 0) < D.pair x) (h₁ : x (D.π 1) < D.pair x)
    (h₄ : x (D.π 4) < D.pair x) :
    ∀ᶠ y in 𝓝 x, peak5 y = D.pair y := by
  have g (i : Fin 5) (hi : x (D.π i) < D.pair x) : ∀ᶠ y in 𝓝 x, y (D.π i) < D.pair y :=
    (continuous_apply (D.π i)).continuousAt.eventually_lt D.sh_pair.cont.continuousAt hi
  filter_upwards [g 0 h₀,g 1 h₁,g 4 h₄] with y a b c
  rw [D.peak,max_eq_right (max_le a.le b.le),max_eq_left c.le]

lemma near_edge {x : X} (h₀ : x (D.π 0) < x (D.π 4))
    (h₁ : x (D.π 1) < max (x (D.π 4)) (D.pair x))
    (h₂ : D.Q x - x (D.π 4) < D.pair x) :
    ∀ᶠ y in 𝓝 x, peak5 y = D.edge 4 y := by
  have c (i : Fin 5) : Continuous (fun y : X => y (D.π i)) := continuous_apply _
  have d := D.sh_pair.cont
  filter_upwards [(c 0).continuousAt.eventually_lt (c 4).continuousAt h₀,
    ((c 1).continuousAt.eventually_lt ((c 4).max d).continuousAt h₁),
    (D.Q.continuous_of_finiteDimensional.sub (c 4)).continuousAt.eventually_lt d.continuousAt h₂]
      with y a b e
  change D.Q y - y (D.π 4) < D.pair y at e
  rw [D.peak,D.edge_eq,max_eq_left (le_max_of_le_right (le_of_lt e))]
  refine le_antisymm (max_le (max_le (max_le (le_max_of_le_left (le_of_lt a))
    (le_of_lt b)) (le_max_right _ _)) (le_max_left _ _)) ?_
  exact max_le (le_max_right _ _) (le_max_of_le_left (le_max_right _ _))

end CopyRow

end MaxFive.Twin
end
end

/- EqualRepeatSample -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

namespace CopyRow
variable {m : Twin} {k l : ℝ} (D : CopyRow m)

def Moves : Prop :=
  (∀ x v : X, v ∈ m.oddData.V → m.Ap (x+v)-D.edge 0 (x+v) = m.Ap x-D.edge 0 x) ∧
  (∀ x v : X, v ∈ m.oddData.V → m.S (x+v)-D.edge 4 (x+v) = m.S x-D.edge 4 x)

lemma probe (h : m.EqPair k l) (g : D.Moves) {x : X} {c : ℝ} (hp : D.P x = c)
    (hr : D.R x = c) (ha : D.edge 0 x = 0) (hs : D.edge 4 x = 0) (t : ℝ) :
    Sample m x (max (max t (c-t)) 0 - |t|) := by
  let y := D.chart.raw t (c-t) 0 0 t
  have h₀ : y (D.π 0) = t := by simp [y,chart,Chart.raw]
  have h₁ : y (D.π 1) = c-t := by simp [y,chart,Chart.raw]
  have h₂ : y (D.π 2) = 0 := by simp [y,chart,Chart.raw]
  have h₃ : y (D.π 3) = 0 := by simp [y,chart,Chart.raw]
  have h₄ : y (D.π 4) = t := by simp [y,chart,Chart.raw]
  have hQ : D.Q y = 0 := by rw [D.Q_apply,h₂,h₃,add_zero]
  have hP : D.P y = c := by rw [D.P_apply,h₀,h₁,hQ,sub_zero,add_sub_cancel]
  have hR : D.R y = c := by rw [D.R_apply,h₄,h₁,hQ,sub_zero,add_sub_cancel]
  have he : y-x ∈ m.oddData.V :=
    (D.kernel _).mpr ⟨by rw [map_sub,hP,hp,sub_self],by rw [map_sub,hR,hr,sub_self]⟩
  have e₁ : D.edge 0 y = |t| := by
    rw [edge,h₀,h₂,h₃,zero_sub,rel_abs,abs_neg]
    ring
  have e₂ : D.edge 4 y = |t| := by
    rw [edge,h₄,h₂,h₃,zero_sub,rel_abs,abs_neg]
    ring
  have a := g.1 x _ he
  have b := g.2 x _ he
  rw [add_sub_cancel,ha,e₁,sub_zero] at a
  rw [add_sub_cancel,hs,e₂,sub_zero] at b
  refine ⟨y,|t|,by linarith only [a],by linarith only [b],?_,?_⟩
  · rw [D.w_form h y,D.w_form h x,hP,hR,hp,hr]
  rw [D.peak,pair,h₀,h₁,h₂,h₃,h₄,max_self,max_eq_left
    (le_max_of_le_left (le_max_left t (c-t)) : t ≤ max (max t (c-t)) 0),add_sub_cancel]

lemma sample_up (h : m.EqPair k l) (g : D.Moves) :
    Sample m (-D.e 2) 1 ∧ Sample m (-D.e 2) (1/2) := by
  have a : D.P (-D.e 2) = 1 := by norm_num [D.P_apply,D.Q_apply,D.e_apply]
  have b : D.R (-D.e 2) = 1 := by norm_num [D.R_apply,D.Q_apply,D.e_apply]
  have c : D.edge 0 (-D.e 2) = 0 := by norm_num [edge,D.e_apply,rel]
  have d : D.edge 4 (-D.e 2) = 0 := by norm_num [edge,D.e_apply,rel]
  have p := D.probe h g a b c d 0
  have q := D.probe h g a b c d (1/4)
  norm_num at p q
  exact ⟨p,q⟩

lemma sample_low (h : m.EqPair k l) (g : D.Moves) :
    Sample m (-D.e 1) (-1) ∧ Sample m (-D.e 1) (-1/2) := by
  have a : D.P (-D.e 1) = -1 := by norm_num [D.P_apply,D.Q_apply,D.e_apply]
  have b : D.R (-D.e 1) = -1 := by norm_num [D.R_apply,D.Q_apply,D.e_apply]
  have c : D.edge 0 (-D.e 1) = 0 := by norm_num [edge,D.e_apply,rel]
  have d : D.edge 4 (-D.e 1) = 0 := by norm_num [edge,D.e_apply,rel]
  have p := D.probe h g a b c d (-1)
  have q := D.probe h g a b c d (-1/2)
  norm_num at p q
  rw [neg_div]
  exact ⟨p,q⟩

lemma wide_w (h : m.EqPair k l) (hp : D.p < 0) (hr : 0 < D.r) :
    m.u.w (-D.e 2) ≠ 0 := by
  rw [map_neg,D.w_two h,neg_neg]
  intro bad
  have he := D.w_rel h
  rw [show m.u.w (D.e 4) = -m.u.w (D.e 0) by linarith only [bad],
    mul_neg,← sub_eq_add_neg,← sub_mul] at he
  exact D.first ((mul_eq_zero.mp he).resolve_left (by linarith only [hp,hr]))

end CopyRow

end MaxFive.Twin
end
end

/- EqualMixedOrbit -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.EqPair

variable {m : Twin} {k l : ℝ} (C : Chart m.oddData)

def orbitR (x : X) := x (C.π 0) + rel (x (C.π 2) - x (C.π 0)) +
  rel (x (C.π 3) - x (C.π 0))

private theorem orbitR_shift (x : X) (t : ℝ) : orbitR C (x + t • e5 (C.π 4)) = orbitR C x := by
  simp [orbitR,e5,C.π.injective.eq_iff]

private theorem orbitR_jet :
    Jet (orbitR C) (-e5 (C.π 2)) (fun x => x (C.π 0) + rel (x (C.π 3) - x (C.π 0))) := by
  let a : Form X := LinearMap.proj (C.π 0)
  let b : Form X := LinearMap.proj (C.π 2)
  let c : Form X := LinearMap.proj (C.π 3)
  have hb : (-e5 (C.π 2)) (C.π 2) - (-e5 (C.π 2)) (C.π 0) < 0 := by
    norm_num [e5,C.π.injective.eq_iff]
  have hc : (-e5 (C.π 2)) (C.π 3) - (-e5 (C.π 2)) (C.π 0) = 0 := by
    simp [e5,C.π.injective.eq_iff]
  have h := ((Jet.lin (z := -e5 (C.π 2)) a).add (((Jet.lin (z := -e5 (C.π 2)) b).sub (Jet.lin a)).rel_of_neg hb)).add
    (((Jet.lin (z := -e5 (C.π 2)) c).sub (Jet.lin a)).rel_of_zero hc)
  simp only [add_zero] at h
  exact h

private theorem orbit_pair_off {i j : Fin 5} (ha : C.α = 1)
    (hj : Jet m.Ap (-e5 (C.π 2)) (fun x => max (x i) (x j)))
    (hi : ∀ x v : X, v ∈ m.oddData.V → m.Ap (x+v) - orbitR C (x+v) = m.Ap x - orbitR C x) :
    i ≠ C.π 4 ∧ j ≠ C.π 4 := by
  let v : X := (-2 : ℝ) • C.T
  let u := e5 (C.π 4)
  have hv : v ∈ m.oddData.V := m.oddData.V.smul_mem _ (C.x_kernel 0 0 1)
  have jU := hj.sub (orbitR_jet C)
  have hs (x : X) : max ((x+v) i) ((x+v) j) - ((x+v) (C.π 0) +
      rel ((x+v) (C.π 3) - (x+v) (C.π 0))) =
      max (x i) (x j) - (x (C.π 0) + rel (x (C.π 3) - x (C.π 0))) := by
    simpa only [one_smul,mul_zero,add_zero] using jU.shift_dir (w := v) (c := 0)
      (fun y t => by rw [hi y _ (m.oddData.V.smul_mem t hv),mul_zero,add_zero]) x 1
  have v0 : v (C.π 0) = 0 := by simp [v,Chart.T,Chart.x0]
  have v3 : v (C.π 3) = 2 := by norm_num [v,Chart.T,Chart.x3]
  have v4 : v (C.π 4) = 0 := by simp [v,Chart.T,Chart.x4,C.beta_zero ha]
  have u0 : u (C.π 0) = 0 := e5_other (by simp)
  have u3 : u (C.π 3) = 0 := e5_other (by simp)
  have u4 : u (C.π 4) = 1 := e5_same _
  have hm : max (v i) (v j) = 2 := by
    have e := hs 0
    norm_num [v0,v3,rel] at e
    linarith only [e]
  have hb (a : Fin 5) (h : v a ≤ 2) : (u+v) a ≤ 2 := by
    rw [Pi.add_apply]
    by_cases he : a = C.π 4
    · rw [he,u4,v4]; norm_num
    rw [show u a = 0 from e5_other he,zero_add]
    exact h
  have hu := max_le (hb i ((le_max_left _ _).trans_eq hm)) (hb j ((le_max_right _ _).trans_eq hm))
  have hu' := hs u
  have e0 : (u+v) (C.π 0) = 0 := by rw [Pi.add_apply,u0,v0,add_zero]
  have e3 : (u+v) (C.π 3) = 2 := by rw [Pi.add_apply,u3,v3,zero_add]
  rw [e0,e3,u0,u3] at hu'
  norm_num [rel] at hu'
  simp only [Pi.add_apply] at hu
  have e : max (u i) (u j) ≤ 0 := by linarith only [hu,hu']
  constructor
  · intro he
    have f := (le_max_left _ _).trans e
    rw [he,u4] at f
    norm_num at f
  · intro he
    have f := (le_max_right _ _).trans e
    rw [he,u4] at f
    norm_num at f

private theorem orbit_diff (ha : C.α = 1) :
    -e5 (C.π 1) - e5 (C.π 2) ∈ m.oddData.V := by
  apply (C.mem _).mpr
  refine ⟨-1/2,1/2,-1/2,?_⟩
  norm_num [e5,C.π.injective.eq_iff,C.beta_zero ha,ha]

theorem mixed_orbit (h : m.EqPair k l) (hu : m.u.s = 1) (hv : m.v.s = -1)
    (C : Chart m.oddData) (ha : C.α = 1)
    (hs : peak5 (-e5 (C.π 2)) < m.S (-e5 (C.π 2)))
    (hw : 0 < m.u.w (-e5 (C.π 2)))
    (hinv : ∀ x v : X, v ∈ m.oddData.V →
      m.Ap (x+v) - orbitR C (x+v) = m.Ap x - orbitR C x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, m.Ap (-e5 (C.π 1) + t • e5 (C.π 4)) +
      m.Ap (-e5 (C.π 1) + (-t) • e5 (C.π 4)) = 2*m.Ap (-e5 (C.π 1)) := by
  obtain ⟨i,j,_,_,_,hj⟩ := h.mixed_jet hu hv _ hs hw
  obtain ⟨hi,hj'⟩ := orbit_pair_off C ha hj hinv
  let u := e5 (C.π 4)
  let x := -e5 (C.π 1)
  let y := e5 (C.π 2)
  have tr (t : ℝ) : m.Ap (x + t • u) - orbitR C x = m.Ap (y + t • u) - orbitR C y := by
    have e := hinv (y + t • u) (x - y) (orbit_diff C ha)
    rw [show y+t • u+(x-y) = x+t • u by abel] at e
    rw [orbitR_shift,orbitR_shift] at e
    exact e
  have step (t : ℝ) : m.Ap (x + t • u) - orbitR C x =
      m.Ap (-y + (-t) • u) + (m.L y + t * m.L u) - orbitR C y := by
    have e := h.oddA (y + t • u)
    rw [map_add,map_smul,smul_eq_mul,neg_add,← neg_smul] at e
    linarith only [e,tr t]
  have he := step 0
  simp only [zero_smul,add_zero,neg_zero,zero_mul] at he
  filter_upwards [hj u,hj (-u)] with t hp hn
  change m.Ap (x + t • u) + m.Ap (x + (-t) • u) = 2 * m.Ap x
  rw [show u i = 0 from e5_other hi,show u j = 0 from e5_other hj',max_self,mul_zero,add_zero] at hp
  rw [Pi.neg_apply,Pi.neg_apply,show u i = 0 from e5_other hi,show u j = 0 from e5_other hj',
    neg_zero,max_self,mul_zero,add_zero,smul_neg,← neg_smul] at hn
  have hm := step (-t)
  rw [neg_neg] at hm
  change m.Ap (-y+t • u) = m.Ap (-y) at hp
  change m.Ap (-y+(-t) • u) = m.Ap (-y) at hn
  linarith only [step t,hm,hp,hn,he]

end MaxFive.Twin.EqPair
end
end

/- EqualRepeatEnd -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

namespace CopyRow
variable {m : Twin} {k l : ℝ} (D : CopyRow m)

private lemma low_side (hu : m.u.s = 1) (hv : m.v.s = -1)
    {x : X} (hg : m.u.g x < 0) : ∀ᶠ y in 𝓝 x, peak5 y ≤ m.Ap y := by
  filter_upwards [m.u.sh.cont.continuousAt.eventually_lt_const hg] with y hy
  rw [EqPair.mixed_plus hu hv,rel_of_nonpos hy.le,add_zero]
  exact (sub_le_self _ (m.p_nonneg y)).trans (sub_le_self _ (rel_nonneg _))

private lemma ray {x v : X} :
    Tendsto (fun t : ℝ => x+t•v) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := v)))

lemma mixed_end (h : m.EqPair k l) (hu : m.u.s = 1) (hv : m.v.s = -1)
    (hs : 0 < m.S (-D.e 2)) (hw : 0 < m.u.w (-D.e 2))
    (ha : m.Ap (-D.e 1) = 0) (hg : m.u.g (-D.e 1) < 0)
    (hinv : ∀ x v : X, v ∈ m.oddData.V →
      m.Ap (x+v)-EqPair.orbitR D.chart (x+v) = m.Ap x-EqPair.orbitR D.chart x) : False := by
  have he := h.mixed_orbit hu hv D.chart rfl
    (by rw [peak5_neg_e]; exact hs) hw hinv
  have h₁ := (ray (v := D.e 4)).eventually (low_side hu hv hg)
  have h₂ := (ray (v := -D.e 4)).eventually (low_side hu hv hg)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,h₁,h₂,he⟩ := (ht.and (h₁.and (h₂.and he))).exists
  change m.Ap (-D.e 1 + t • D.e 4) + m.Ap (-D.e 1 + (-t) • D.e 4) = 2 * m.Ap (-D.e 1) at he
  rw [neg_smul,ha,mul_zero] at he
  have h₃ := (peak5_ge _ (D.π 4)).trans h₁
  have h₄ := (peak5_ge _ (D.π 0)).trans h₂
  norm_num [D.e_apply] at h₃ h₄
  linarith only [h₃,h₄,he,ht]

end CopyRow

end MaxFive.Twin
end
end

/- EqualRepeatOrient -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

namespace CopyRow
variable {m : Twin} {k l : ℝ} (D : CopyRow m)

def reflect : CopyRow m where
  π := (Equiv.swap (0 : Fin 5) 4).trans D.π
  spec := by
    intro x
    change x ∈ m.oddData.V ↔ ∃ c s t : ℝ, x (D.π 4) = c+s ∧ x (D.π 1) = c-s ∧
      x (D.π 2) = c+t ∧ x (D.π 3) = c-t ∧ x (D.π 0) = c+1*s+0*t
    rw [D.spec]
    simp only [one_mul,zero_mul,add_zero]
    constructor <;> rintro ⟨c,s,t,a,b,u,v,d⟩ <;> exact ⟨c,s,t,d,b,u,v,a⟩
  z := D.z
  zero := D.zero
  u := D.u
  v := D.v
  pos := D.pos
  first := D.last
  last := D.first

def flip : CopyRow m.flipBoth where
  π := D.π
  spec := by intro x; rw [m.flipBoth_V]; exact D.spec x
  z := -D.z
  zero := by rw [m.flipBoth_w,LinearMap.neg_apply,map_neg,neg_neg,D.zero]
  u := by rw [m.flipBoth_b,LinearMap.neg_apply,map_neg,neg_neg]; exact D.u
  v := by rw [m.flipBoth_b',LinearMap.neg_apply,map_neg,neg_neg]; exact D.v
  pos := by
    rw [m.flipBoth_b,m.flipBoth_b',LinearMap.neg_apply,LinearMap.neg_apply,
      map_neg,map_neg,neg_neg,neg_neg]
    exact D.pos
  first := by rw [m.flipBoth_w,LinearMap.neg_apply,neg_ne_zero]; exact D.first
  last := by rw [m.flipBoth_w,LinearMap.neg_apply,neg_ne_zero]; exact D.last

def exchange (h : m.EqPair k l) : CopyRow m.swap where
  π := D.π
  spec := by
    intro x
    rw [← D.spec,m.swap.V_iff_b,m.V_iff_b]
    exact and_comm
  z := D.z
  zero := h.vzero D.zero
  u := D.v
  v := D.u
  pos := by rw [add_comm]; exact D.pos
  first := by
    change m.v.w (e5 (D.π 0)) ≠ 0
    rw [h.vw,neg_ne_zero]
    exact D.first
  last := by
    change m.v.w (e5 (D.π 4)) ≠ 0
    rw [h.vw,neg_ne_zero]
    exact D.last

lemma reflect_p : D.reflect.p = D.r := rfl
lemma reflect_r : D.reflect.r = D.p := rfl
lemma reflect_lo : D.reflect.lo = D.lo := rfl
lemma reflect_hi : D.reflect.hi = D.hi := rfl
lemma flip_p : D.flip.p = -D.p := map_neg D.P _
lemma flip_r : D.flip.r = -D.r := map_neg D.R _
lemma flip_lo (h : m.EqPair k l) : D.flip.lo = -D.hi := by
  change m.flipBoth.L (-D.z) - D.Q (-D.z) = -(m.LS D.z - D.Q D.z)
  rw [map_neg,map_neg,← h.flip.oddA,m.flipBoth_Ap,m.flipBoth_Ap,h.oddS]
  ring
lemma flip_hi (h : m.EqPair k l) : D.flip.hi = -D.lo := by
  change m.flipBoth.LS (-D.z) - D.Q (-D.z) = -(m.L D.z - D.Q D.z)
  rw [map_neg,map_neg,← h.flip.oddS,m.flipBoth_S,m.flipBoth_S,h.oddA]
  ring
lemma exchange_p (h : m.EqPair k l) : (D.exchange h).p = D.p := rfl
lemma exchange_r (h : m.EqPair k l) : (D.exchange h).r = D.r := rfl
lemma exchange_lo (h : m.EqPair k l) : (D.exchange h).lo = D.lo := by
  change m.swap.L D.z - D.Q D.z = m.L D.z - D.Q D.z
  rw [← h.swap.oddA,← h.oddA]
  simp only [Ap,swap]
  ring
lemma exchange_hi (h : m.EqPair k l) : (D.exchange h).hi = D.hi := by
  change m.swap.LS D.z - D.Q D.z = m.LS D.z - D.Q D.z
  rw [← h.swap.oddS,m.swap_S,m.swap_S,h.oddS]

lemma of_chart (h : m.EqPair k l) (C : Chart m.oddData) (ha : C.α = 1)
    (ha' : m.u.w C.A ≠ 0) (hb' : m.u.w C.B ≠ 0) : Nonempty (CopyRow m) := by
  obtain ⟨z,hu,hv⟩ := m.b_values l k
  have he : C.A = (2:ℝ) • e5 (C.π 0) := by
    apply C.ext <;> simp [Chart.A,Chart.y,Chart.raw,e5]
  have hf : C.B = (2:ℝ) • e5 (C.π 4) := by
    apply C.ext <;> simp [Chart.B,Chart.y,Chart.raw,e5]
  rw [he,map_smul,smul_eq_mul] at ha'
  rw [hf,map_smul,smul_eq_mul] at hb'
  exact ⟨C.π,by simpa only [ha,C.beta_zero ha] using C.mem,z,
    by rw [h.dec,hu,hv,mul_comm,sub_self],hu.symm ▸ h.kv,hv.symm ▸ h.ku,
    by rw [hu,hv,add_comm]; exact h.pos,right_ne_zero_of_mul ha',right_ne_zero_of_mul hb'⟩

end CopyRow

end MaxFive.Twin
end
end

/- EqualRepeatDrop -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

namespace CopyDrop

variable {w : Form X} {x : X} {F : X → ℝ}

def Side (w : Form X) (F : X → ℝ) (x : X) : Prop :=
  (∀ᶠ y in 𝓝 x, 0 < w y → peak5 y = F y) ∨
  (∀ᶠ y in 𝓝 x, w y < 0 → peak5 y = F y)

private lemma contradiction (hf : Shallow F) (hw : w x = 0)
    (near : ∀ᶠ y in 𝓝 x, 0 < w y → peak5 y = F y)
    (i j : Fin 5) (hn : ∀ k, x k ≤ 0) (he : ∀ k, k ≠ i → k ≠ j → x k = 0)
    {a : ℝ} (hpos : 0 < a*w (e5 i)) (ha : a ≤ 0 ∨ x i < 0) : False := by
  let d := a • e5 i
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto (fun t : ℝ => x+t•d) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := d)))
  have ht' : ∀ᶠ t : ℝ in 𝓝[>] 0, (x+t•d) i ≤ 0 := by
    rcases ha with h|h
    · filter_upwards [hp] with t hp
      simpa [d,e5_same] using add_nonpos (hn i) (mul_nonpos_of_nonneg_of_nonpos hp.le h)
    · exact (hr.eventually ((continuous_apply i).continuousAt.eventually
        (eventually_lt_nhds h))).mono fun _ h => h.le
  obtain ⟨t,ht,h₀,h₁⟩ := (hp.and (ht'.and (hr.eventually near.eventually_nhds))).exists
  have hw' : 0 < w (x+t•d) := by
    rw [map_add,hw,zero_add,map_smul,smul_eq_mul]
    apply mul_pos ht
    simpa [d] using hpos
  refine Nonalign.no_two_drops hf i j (z := x+t•d) ?_ ?_ ?_
  · intro k
    by_cases hk : k = i
    · exact hk.symm ▸ h₀
    simpa [d,e5_other hk] using hn k
  · intro k hk hl
    simp [d,e5_other hk,he k hk hl]
  · filter_upwards [h₁,w.continuous_of_finiteDimensional.continuousAt.eventually
      (eventually_gt_nhds hw')] with y hy hw
    exact hy hw

theorem strict (hf : Shallow F) (hw : w x = 0) (near : Side w F x)
    (i j : Fin 5) (hn : ∀ k, x k ≤ 0) (he : ∀ k, k ≠ i → k ≠ j → x k = 0)
    (hi : x i < 0) (hw' : w (e5 i) ≠ 0) : False := by
  rcases near with h|h
  · exact contradiction hf hw h i j hn he (mul_self_pos.mpr hw') (.inr hi)
  have near' : ∀ᶠ y in 𝓝 x, 0 < (-w) y → peak5 y = F y := by
    simpa only [LinearMap.neg_apply,neg_pos] using h
  have hw'' : (-w) (e5 i) ≠ 0 := by simpa using hw'
  exact contradiction hf (by simp [hw] : (-w) x = 0) near' i j hn he
    (mul_self_pos.mpr hw'') (.inr hi)

theorem lone (hf : Shallow F) (hw : w x = 0) (near : Side w F x)
    (j : Fin 5) (hn : ∀ k, x k ≤ 0) (he : ∀ k, k ≠ j → x k = 0)
    (hw' : w ≠ 0) (hu : w unit5 = 0) : False := by
  have fail (v : Form X) (h : v ≠ 0) (hz : v unit5 = 0) (hx : v x = 0)
      (hh : ∀ᶠ y in 𝓝 x, 0 < v y → peak5 y = F y) : False := by
    obtain ⟨i,hi⟩ := EndPoint.pos_exists (w := -v) (neg_ne_zero.mpr h) (by simp [hz])
    apply contradiction hf hx hh i j hn (fun k _ hk => he k hk) (a := -1)
    · simpa using hi
    exact .inl (by norm_num)
  rcases near with h|h
  · exact fail w hw' hu hw h
  exact fail (-w) (neg_ne_zero.mpr hw') (by simp [hu]) (by simp [hw])
    (by simpa only [LinearMap.neg_apply,neg_pos] using h)

end CopyDrop

end MaxFive.Twin
end
end

/- EqualRepeatOdd -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

namespace CopyRow
variable {m : Twin} {k l : ℝ} (D : CopyRow m)

def corner (i j : Fin 5) (u v : ℝ) := u • D.e i + v • D.e j

lemma corner_eval (i j k : Fin 5) (u v : ℝ) :
    D.corner i j u v (D.π k) =
      u * (if k = i then 1 else 0) + v * (if k = j then 1 else 0) := by
  simp only [corner,Pi.add_apply,Pi.smul_apply,smul_eq_mul,D.e_apply]

lemma based (h : m.EqPair k l) {x : X} (hp : D.P x = D.p) (hr : D.R x = D.r) :
    m.u.w x = 0 ∧ 0 ≤ m.u.b x ∧ 0 ≤ m.v.b x := by
  obtain ⟨hu,hv,_⟩ := D.same hp hr
  exact ⟨by rw [D.w_form h,hp,hr,D.w_rel h],D.u.trans_eq hu.symm,D.v.trans_eq hv.symm⟩

private lemma peak_pair (i j : Fin 5) (hne : i ≠ j) {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    peak5 (D.corner i j u v) = max u v ∧ peak5 (-(D.corner i j u v)) = 0 ∧
    ∀ k, 0 ≤ D.corner i j u v k := by
  have g (k : Fin 5) : D.corner i j u v (D.π k) = u ∨
      D.corner i j u v (D.π k) = v ∨ D.corner i j u v (D.π k) = 0 := by
    by_cases hki : k = i
    · subst k
      exact Or.inl (by simp [D.corner_eval,hne])
    by_cases hkj : k = j
    · subst k
      exact Or.inr (.inl (by simp [D.corner_eval,hki]))
    exact Or.inr (.inr (by simp [D.corner_eval,hki,hkj]))
  have hnn (a : Fin 5) : 0 ≤ D.corner i j u v a := by
    obtain ⟨k,rfl⟩ := D.π.surjective a
    rcases g k with h|h|h <;> rw [h]
    · exact hu.le
    · exact hv
  refine ⟨le_antisymm ?_ ?_,?_,hnn⟩
  · obtain ⟨a,ha⟩ := peak5_at (D.corner i j u v)
    obtain ⟨k,rfl⟩ := D.π.surjective a
    rw [ha]
    rcases g k with h|h|h <;> rw [h]
    · exact le_max_left _ _
    · exact le_max_right _ _
    · exact le_max_of_le_left hu.le
  · have h₁ := peak5_ge (D.corner i j u v) (D.π i)
    have h₂ := peak5_ge (D.corner i j u v) (D.π j)
    simp [D.corner_eval,hne,hne.symm] at h₁ h₂
    exact max_le h₁ h₂
  · have e : ∀ i j : Fin 5, ∃ k : Fin 5, k ≠ i ∧ k ≠ j := by decide
    obtain ⟨k,h₁,h₂⟩ := e i j
    have hk : (-(D.corner i j u v)) (D.π k) = 0 := by simp [D.corner_eval,h₁,h₂]
    exact (peak5_eq (i := D.π k) (fun a => (neg_nonpos.mpr (hnn a)).trans_eq hk.symm)).trans hk

lemma high_pair (h : m.EqPair k l) (i j : Fin 5) (hne : i ≠ j) (hi : m.u.w (D.e i) ≠ 0)
    {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hp : D.P (D.corner i j u v) = D.p) (hr : D.R (D.corner i j u v) = D.r) :
    D.hi = max u v - D.Q (D.corner i j u v) := by
  obtain ⟨hw,bu,bv⟩ := D.based h hp hr
  obtain ⟨hm,hn,hz⟩ := D.peak_pair i j hne hu hv
  by_contra bad
  have hf : peak5 (D.corner i j u v) - peak5 (-(D.corner i j u v)) ≠
      m.LS (D.corner i j u v) := by
    rw [hm,hn,(D.same hp hr).2.2.2]
    exact fun e => bad (by linarith only [e])
  have hw' : m.u.w (-(D.corner i j u v)) = 0 := by rw [map_neg,hw,neg_zero]
  have side := h.neg_side hw' (h.force_neg hw bu bv hf)
  refine CopyDrop.strict m.shAp hw' side (D.π i) (D.π j) (fun a => neg_nonpos.mpr (hz a)) ?_ ?_ hi
  · intro a h₁ h₂
    simp [corner,e,e5_other h₁,e5_other h₂]
  · simpa [D.corner_eval,hne] using hu

theorem positive_case (h : m.EqPair k l) (hp : 0 < D.p) (hpr : D.p ≤ D.r) :
    D.p = D.r ∧ D.hi = D.r ∧ D.lo = 0 := by
  have hb := D.high_pair h 0 4 (by decide) D.first hp (hp.le.trans hpr)
    (by norm_num [D.P_apply,D.Q_apply,D.corner_eval])
    (by norm_num [D.R_apply,D.Q_apply,D.corner_eval])
  rw [max_eq_right hpr] at hb
  norm_num [D.Q_apply,D.corner_eval] at hb
  have eq : D.p = D.r := by
    by_contra hn
    have ht := lt_of_le_of_ne hpr hn
    have he := D.high_pair h 4 1 (by decide) D.last (sub_pos.mpr ht) hp.le
      (by norm_num [D.P_apply,D.Q_apply,D.corner_eval])
      (by norm_num [D.R_apply,D.Q_apply,D.corner_eval])
    norm_num [D.Q_apply,D.corner_eval] at he
    exact (max_lt (sub_lt_self D.r hp) ht).ne (he.symm.trans hb)
  refine ⟨eq,hb,?_⟩
  let x := (-D.p) • D.e 2
  have eval (a : Fin 5) : x (D.π a) = -D.p * (if a = 2 then 1 else 0) := by
    simp only [x,Pi.smul_apply,smul_eq_mul,D.e_apply]
  have ep : D.P x = D.p := by norm_num [D.P_apply,D.Q_apply,eval]
  have er : D.R x = D.r := by norm_num [D.R_apply,D.Q_apply,eval,eq]
  have cq : D.Q x = -D.p := by norm_num [D.Q_apply,eval]
  have hneg (a : Fin 5) : x a ≤ 0 := by
    obtain ⟨i,rfl⟩ := D.π.surjective a
    rw [eval]
    split <;> simp [hp.le]
  have h₀ : peak5 x = 0 := by
    have he : x (D.π 0) = 0 := by norm_num [eval]
    exact (peak5_eq (i := D.π 0) fun i => (hneg i).trans_eq he.symm).trans he
  have h₁ : peak5 (-x) = D.p := by
    have he : (-x) (D.π 2) = D.p := by norm_num [eval]
    refine (peak5_eq (i := D.π 2) ?_).trans he
    intro a
    obtain ⟨i,rfl⟩ := D.π.surjective a
    rw [he,Pi.neg_apply,eval]
    split <;> simp [hp.le]
  obtain ⟨hw,bu,bv⟩ := D.based h ep er
  by_contra hn
  have hf : peak5 x - peak5 (-x) ≠ m.L x := by
    rw [h₀,h₁,(D.same ep er).2.2.1,cq]
    exact fun he => hn (by linarith only [he])
  have side := h.pos_side hw (h.force_pos hw bu bv hf)
  exact CopyDrop.lone m.shS hw side (D.π 2) hneg
    (fun a ha => by simp [x,e,e5_other ha]) h.ne m.u.w_unit

lemma opposite_hi (h : m.EqPair k l) (hp : D.p < 0) (hr : 0 < D.r) :
    D.hi = D.r := by
  have he := D.high_pair h 4 2 (by decide) D.last
    (show 0 < D.r-D.p by linarith only [hr,hp]) (neg_nonneg.mpr hp.le)
    (by norm_num [D.P_apply,D.Q_apply,D.corner_eval])
    (by norm_num [D.R_apply,D.Q_apply,D.corner_eval])
  rw [max_eq_left (by linarith only [hr] : -D.p ≤ D.r-D.p)] at he
  norm_num [D.Q_apply,D.corner_eval] at he
  exact he

lemma opposite_lo (h : m.EqPair k l) (hp : D.p < 0) (hr : 0 < D.r) :
    D.lo = D.p := by
  have he := D.flip.reflect.opposite_hi h.flip
    (by rw [reflect_p,flip_r]; exact neg_neg_of_pos hr)
    (by rw [reflect_r,flip_p]; exact neg_pos.mpr hp)
  rw [reflect_hi,D.flip_hi h,reflect_r,flip_p,neg_inj] at he
  exact he

end CopyRow

end MaxFive.Twin
end
end

/- EqualRepeatCover -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

namespace CopyRow
variable {m : Twin} {k l : ℝ} (D : CopyRow m)

def pt (c a b : ℝ) : X :=
  D.chart.raw (c+a+D.p) (c-a) (c+b) (c-b) (c+a+D.r)

lemma pt0 (c a b : ℝ) : D.pt c a b (D.π 0) = c+a+D.p := by simp [pt,chart,Chart.raw]
lemma pt1 (c a b : ℝ) : D.pt c a b (D.π 1) = c-a := by simp [pt,chart,Chart.raw]
lemma pt2 (c a b : ℝ) : D.pt c a b (D.π 2) = c+b := by simp [pt,chart,Chart.raw]
lemma pt3 (c a b : ℝ) : D.pt c a b (D.π 3) = c-b := by simp [pt,chart,Chart.raw]
lemma pt4 (c a b : ℝ) : D.pt c a b (D.π 4) = c+a+D.r := by simp [pt,chart,Chart.raw]
lemma ptQ (c a b : ℝ) : D.Q (D.pt c a b) = 2*c := by rw [D.Q_apply,D.pt2,D.pt3]; ring
lemma ptP (c a b : ℝ) : D.P (D.pt c a b) = D.p := by rw [D.P_apply,D.pt0,D.pt1,D.ptQ]; ring
lemma ptR (c a b : ℝ) : D.R (D.pt c a b) = D.r := by rw [D.R_apply,D.pt4,D.pt1,D.ptQ]; ring

lemma pt_form (L : Form X) (c a b : ℝ) :
    L (D.pt c a b) = c * L unit5 + a * L D.chart.S + b * L D.chart.T + L (D.pt 0 0 0) := by
  have he : D.pt c a b = c • unit5 + a • D.chart.S + b • D.chart.T + D.pt 0 0 0 := by
    apply D.chart.ext <;>
      simp [pt,chart,Chart.raw,Chart.S,Chart.T,Chart.x,unit5] <;> ring
  rw [he,map_add,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

def Good (a b : ℝ) : Prop :=
  a < |b| ∧ -a-D.r < |b| ∧ -a < max (a+D.r) |b|

lemma cover (hr : 0 < D.r) (L : Form X) {v : X} (hv : v ∈ m.oddData.V) (hn : L v ≠ 0) :
    ∃ c a b : ℝ, D.Good a b ∧ L (D.pt c a b) = 0 := by
  have ok (b : ℝ) : D.Good (-D.r/4) b := by
    refine ⟨?_,?_,lt_max_of_lt_left ?_⟩ <;> linarith only [hr,abs_nonneg b]
  by_cases hu : L unit5 = 0
  · by_cases ht : L D.chart.T = 0
    · have hs : L D.chart.S ≠ 0 := by
        intro hs
        obtain ⟨c,a,b,h₀,h₁,h₂,h₃,h₄⟩ := (D.spec v).mp hv
        have eq : D.chart.x c 0 a b 0 = v := by
          apply D.chart.ext <;> simp [chart,Chart.x,Chart.raw,h₀,h₁,h₂,h₃,h₄,sub_eq_add_neg]
        apply hn
        rw [← eq,D.chart.x_expand]
        simp [hu,hs,ht]
      let a := -L (D.pt 0 0 0) / L D.chart.S
      refine ⟨0,a,|a|+1,?_,?_⟩
      · refine ⟨?_,?_,lt_max_of_lt_right ?_⟩ <;>
          linarith only [hr,le_abs_self a,neg_le_abs a,le_abs_self (|a|+1)]
      · rw [D.pt_form]
        simp [a,ht,div_mul_cancel₀ _ hs]
    refine ⟨0,-D.r/4,-((-D.r/4)*L D.chart.S + L (D.pt 0 0 0)) / L D.chart.T,ok _,?_⟩
    rw [D.pt_form,div_mul_cancel₀ _ ht]
    ring
  refine ⟨-((-D.r/4)*L D.chart.S + L (D.pt 0 0 0)) / L unit5,-D.r/4,0,ok _,?_⟩
  rw [D.pt_form,div_mul_cancel₀ _ hu]
  ring

end CopyRow

end MaxFive.Twin
end
end

/- EqualRepeatFibre -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

namespace CopyFiber

def Touch (w : Form X) (F : X → ℝ) (x : X) : Prop :=
  (∀ᶠ y in 𝓝 x, 0 < w y → F y = 0) ∨
  (∀ᶠ y in 𝓝 x, w y < 0 → F y = 0)

private theorem near_ray {x d : X} :
    Tendsto (fun t : ℝ => x + t • d) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := d)))

private theorem penetrate {w L : Form X} {F : X → ℝ} {x : X}
    (hf : Touch w F x) (hw : w x = 0) (hl : L x = 0)
    {d : X} (hd : 0 < w d) (hd' : L d = 0) :
    ∃ y : X, L y = 0 ∧ ∀ᶠ z in 𝓝 y, F z = 0 := by
  have go (g : Form X) (e : X) (he : 0 < g e) (he' : L e = 0)
      (hg : g x = 0) (h : ∀ᶠ z in 𝓝 x, 0 < g z → F z = 0) :
      ∃ y : X, L y = 0 ∧ ∀ᶠ z in 𝓝 y, F z = 0 := by
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
    obtain ⟨t,ht,hn⟩ := (hp.and ((near_ray (d := e)).eventually h.eventually_nhds)).exists
    have hpos : 0 < g (x+t•e) := by
      rw [map_add,hg,zero_add,map_smul,smul_eq_mul]
      exact mul_pos ht he
    refine ⟨x+t•e,by simp [hl,he'],?_⟩
    filter_upwards [hn,g.continuous_of_finiteDimensional.continuousAt.eventually
      (eventually_gt_nhds hpos)] with z hz hz'
    exact hz hz'
  rcases hf with h|h
  · exact go w d hd hd' hw h
  exact go (-w) (-d) (by simpa using hd) (by simp [hd']) (by simp [hw])
    (by simpa only [LinearMap.neg_apply,neg_pos] using h)

/-- A shallow residual is constant along the common kernel once every
hyperplane cutting that kernel transversely sees a zero half-neighborhood. -/
theorem invariant {V : Submodule ℝ X} {w : Form X} {F : X → ℝ}
    (hs : Shallow F) (hw : w ≠ 0) (hV : V ≤ LinearMap.ker w)
    (cover : ∀ L : Form X, ∀ v ∈ V, L v ≠ 0 →
      ∃ x : X, w x = 0 ∧ L x = 0 ∧ Touch w F x) :
    ∀ x v : X, v ∈ V → F (x+v) = F x := by
  obtain ⟨S,p,a,eq,_,_,_,real⟩ := hs.intrinsic_ridges
  have go (L : Form X) (v : X) (hv : v ∈ V) (h : L v ≠ 0) :
      ∃ y : X, L y = 0 ∧ ∀ᶠ z in 𝓝 y, F z = 0 := by
    obtain ⟨x,hx,hL,ht⟩ := cover L v hv h
    have hne : ∃ d, w d ≠ 0 := by
      by_contra! hn
      exact hw (LinearMap.ext hn)
    obtain ⟨v₀,hv₀⟩ := hne
    let d := (w v₀)⁻¹ • v₀
    have hd : w d = 1 := by simp [d,hv₀]
    have he := LinearMap.mem_ker.mp (hV hv)
    refine penetrate ht hx hL (d := d-(L d/L v)•v) ?_ ?_
    · simp [he,hd]
    · simp [div_mul_cancel₀ _ h]
  have kill (L : Form X) (hL : L ∈ S) (v : X) (hv : v ∈ V) : L v = 0 := by
    by_contra hn
    obtain ⟨y,hy,hnear⟩ := go L v hv hn
    exact real L hL y hy 0 0 (by simpa using hnear)
  have step (x v : X) (hv : v ∈ V) : F (x+v) = F x + p v := by
    rw [eq,eq,map_add]
    have he (L : Form X) (hL : L ∈ S) :
        a L * |L (x+v)| = a L * |L x| := by rw [map_add,kill L hL v hv,add_zero]
    rw [sum_congr rfl he,add_right_comm]
  intro x v hv
  have hp : p v = 0 := by
    by_contra hn
    obtain ⟨y,_,hnear⟩ := go p v hv hn
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
    obtain ⟨t,ht,he⟩ := (ht.and ((near_ray (d := v)).eventually hnear)).exists
    rw [step y _ (V.smul_mem t hv),hnear.self_of_nhds,zero_add,map_smul,smul_eq_mul] at he
    exact mul_ne_zero ht.ne' hn he
  rw [step x v hv,hp,add_zero]

end CopyFiber

end MaxFive.Twin
end
end

/- EqualRepeatInv -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

namespace CopyRow
variable {m : Twin} {k l : ℝ} (D : CopyRow m)

private lemma mk_touch {w : Form X} {F G : X → ℝ} {x : X}
    (h : (∀ᶠ y in 𝓝 x, 0 < w y → peak5 y = F y) ∨ (∀ᶠ y in 𝓝 x, w y < 0 → peak5 y = F y))
    (g : ∀ᶠ y in 𝓝 x, peak5 y = G y) : CopyFiber.Touch w (fun y => F y-G y) x := by
  rcases h with ha|ha
  · left
    filter_upwards [ha,g] with y h₁ h₂
    exact fun hy => sub_eq_zero.mpr ((h₁ hy).symm.trans h₂)
  right
  filter_upwards [ha,g] with y h₁ h₂
  exact fun hy => sub_eq_zero.mpr ((h₁ hy).symm.trans h₂)

lemma pt_pair (c a b : ℝ) : D.pair (D.pt c a b) = c+|b| := by
  rw [pair,D.pt2,D.pt3,sub_eq_add_neg,max_add_add_left,abs_eq_max_neg]

lemma pt_neg_pair (c a b : ℝ) : D.pair (-D.pt c a b) = -c+|b| := by
  rw [pair,Pi.neg_apply,Pi.neg_apply,D.pt2,D.pt3,neg_add,sub_eq_add_neg,neg_add,
    neg_neg,max_add_add_left,max_comm,abs_eq_max_neg]

theorem flat_A (h : m.EqPair k l) (he : D.p = D.r) (ht : D.hi = D.r)
    (hr : 0 < D.r) (v : X) (hv : v ∈ m.oddData.V) : m.Ap v = D.pair v := by
  have hi : ∀ x y : X, y ∈ m.oddData.V →
      m.Ap (x+y)-D.pair (x+y) = m.Ap x-D.pair x := by
    apply CopyFiber.invariant (m.shAp.sub D.sh_pair) h.ne h.V_le
    intro L y hy hn
    obtain ⟨c,a,b,⟨ha,hb,_⟩,hl⟩ := D.cover hr L hy hn
    have p := D.ptP c a b
    have r := D.ptR c a b
    obtain ⟨hw,hu,hv'⟩ := D.based h p r
    have nz : m.u.w (-D.pt c a b) = 0 := by rw [map_neg,hw,neg_zero]
    refine ⟨-D.pt c a b,nz,by rw [map_neg,hl,neg_zero],?_⟩
    have g : ∀ᶠ x in 𝓝 (-D.pt c a b), peak5 x = D.pair x := by
      apply D.near_pair <;> rw [Pi.neg_apply,D.pt_neg_pair]
      · rw [D.pt0,he]
        linarith only [hb]
      · rw [D.pt1]
        linarith only [ha]
      rw [D.pt4]
      linarith only [hb]
    have less : peak5 (D.pt c a b) - peak5 (-D.pt c a b) < m.LS (D.pt c a b) := by
      rw [g.self_of_nhds,D.pt_neg_pair,(D.same p r).2.2.2,D.ptQ,ht,sub_lt_iff_lt_add,
        D.peak,D.pt_pair,D.pt0,D.pt1,D.pt4,he]
      simp only [max_lt_iff]
      exact ⟨⟨⟨by linarith only [ha],by linarith only [hb]⟩,by linarith only [hr]⟩,
        by linarith only [ha]⟩
    exact mk_touch (h.neg_side nz (h.force_neg hw hu hv' less.ne)) g
  have e := hi 0 v hv
  rw [zero_add,m.shAp.at_zero,D.sh_pair.at_zero,sub_zero] at e
  exact sub_eq_zero.mp e

theorem wide_S (h : m.EqPair k l) (hp : D.p < 0) (hr : 0 < D.r) :
    ∀ x v : X, v ∈ m.oddData.V → m.S (x+v)-D.edge 4 (x+v) = m.S x-D.edge 4 x := by
  apply CopyFiber.invariant (m.shS.sub (D.sh_edge 4)) h.ne h.V_le
  intro L y hy hn
  obtain ⟨c,a,b,⟨ha,hb,hg⟩,hl⟩ := D.cover hr L hy hn
  have p := D.ptP c a b
  have r := D.ptR c a b
  obtain ⟨hw,hu,hv'⟩ := D.based h p r
  refine ⟨D.pt c a b,hw,hl,?_⟩
  have gt : D.pt c a b (D.π 1) < max (D.pt c a b (D.π 4)) (D.pair (D.pt c a b)) := by
    rw [D.pt1,D.pt4,D.pt_pair,add_assoc c a D.r,sub_eq_add_neg,max_add_add_left]
    linarith only [hg]
  have g := D.near_edge (x := D.pt c a b)
    (by rw [D.pt0,D.pt4]; linarith only [hp,hr]) gt
    (by rw [D.ptQ,D.pt4,D.pt_pair]; linarith only [hb])
  have e₁ : c-a < peak5 (D.pt c a b) := by
    rw [D.pt1] at gt
    exact gt.trans_le (max_le (peak5_ge _ _)
      (max_le (peak5_ge _ _) (peak5_ge _ _)))
  have e₂ : c+|b| ≤ peak5 (D.pt c a b) := by
    rw [← D.pt_pair c a b]
    exact max_le (peak5_ge _ _) (peak5_ge _ _)
  have less : m.L (D.pt c a b) < peak5 (D.pt c a b) - peak5 (-D.pt c a b) := by
    rw [(D.same p r).2.2.1,D.ptQ,D.opposite_lo h hp hr,lt_sub_iff_add_lt',
      ← lt_sub_iff_add_lt,D.peak (-D.pt c a b),D.pt_neg_pair]
    simp only [max_lt_iff,Pi.neg_apply,D.pt0,D.pt1,D.pt4]
    exact ⟨⟨⟨by linarith only [e₁],by linarith only [ha,e₂,hp]⟩,
      by linarith only [e₂,hp]⟩,by linarith only [e₁,hp,hr]⟩
  exact mk_touch (h.pos_side hw (h.force_pos hw hu hv' less.ne')) g

theorem wide_A (h : m.EqPair k l) (hp : D.p < 0) (hr : 0 < D.r) :
    ∀ x v : X, v ∈ m.oddData.V → m.Ap (x+v)-D.edge 0 (x+v) = m.Ap x-D.edge 0 x := by
  intro x v hv
  have g := D.flip.reflect.wide_S h.flip
    (by rw [reflect_p,flip_r]; exact neg_neg_of_pos hr)
    (by rw [reflect_r,flip_p]; exact neg_pos.mpr hp) x v (by rw [m.flipBoth_V]; exact hv)
  rw [m.flipBoth_S,m.flipBoth_S] at g
  exact g

end CopyRow

end MaxFive.Twin
end
end

/- EqualRepeatWide -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

namespace CopyRow
variable {m : Twin} {k l : ℝ} (D : CopyRow m)

lemma wide_mixed_up (h : m.EqPair k l) (hp : D.p < 0) (hr : 0 < D.r)
    (hu : m.u.s = 1) (hv : m.v.s = -1) (hw : 0 < m.u.w (-D.e 2)) : False := by
  have g : D.Moves := ⟨D.wide_A h hp hr,D.wide_S h hp hr⟩
  obtain ⟨a,b⟩ := D.sample_up h g
  obtain ⟨c,d⟩ := D.sample_low h g
  have hn : m.u.w (-D.e 1) < 0 := by
    rw [map_neg,D.w_two h,neg_neg] at hw
    rw [map_neg,D.w_one h]
    exact neg_neg_of_pos hw
  have hs := mixed_upper h hu hv (D.π 2) hw a b
  obtain ⟨ha,hg⟩ := mixed_lower h hu hv (D.π 1) hn c d
  exact D.mixed_end h hu hv hs hw ha hg g.1

lemma wide_mixed (h : m.EqPair k l) (hp : D.p < 0) (hr : 0 < D.r)
    (hu : m.u.s = 1) (hv : m.v.s = -1) : False := by
  rcases lt_or_gt_of_ne (D.wide_w h hp hr) with hn|hw
  · refine D.flip.reflect.wide_mixed_up h.flip
      (by rw [reflect_p,flip_r]; exact neg_neg_of_pos hr)
      (by rw [reflect_r,flip_p]; exact neg_pos.mpr hp) hu hv ?_
    change 0 < m.flipBoth.u.w (-D.e 2)
    rw [m.flipBoth_w,LinearMap.neg_apply]
    exact neg_pos.mpr hn
  exact D.wide_mixed_up h hp hr hu hv hw

theorem wide (h : m.EqPair k l) (hp : D.p < 0) (hr : 0 < D.r) : False := by
  rcases m.u.sign with hu|hu <;> rcases m.v.sign with hv|hv
  · have g : D.Moves := ⟨D.wide_A h hp hr,D.wide_S h hp hr⟩
    exact no_both_pos h hu hv (D.π 1) (D.sample_low h g).1
  · exact D.wide_mixed h hp hr hu hv
  · exact (D.exchange h).wide_mixed h.swap hp hr hv hu
  have he := D.width
  rw [D.opposite_lo h hp hr,D.opposite_hi h hp hr,hu,hv] at he
  linarith only [he,hp,hr,D.pos]

end CopyRow

end MaxFive.Twin
end
end

/- EqualRepeatFlat -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

namespace CopyRow
variable {m : Twin} {k l : ℝ} (D : CopyRow m)

lemma flat_w (h : m.EqPair k l) (he : D.p = D.r) (x : X) :
    m.u.w x = (D.P x-D.R x) * m.u.w (D.e 0) := by
  have hr : m.u.w (D.e 0) + m.u.w (D.e 4) = 0 := by
    apply (mul_eq_zero.mp (show D.p * (m.u.w (D.e 0) + m.u.w (D.e 4)) = 0 from
      by rw [mul_add,he]; simpa only [he] using D.w_rel h)).resolve_left (D.nz h).1
  rw [D.w_form h,show m.u.w (D.e 4) = -m.u.w (D.e 0) by linarith only [hr],mul_neg,
    sub_mul,sub_eq_add_neg]

lemma flat_forms (h : m.EqPair k l) (he : D.p = D.r) (ht : D.hi = D.r) (hb : D.lo = 0)
    (x : X) (hw : m.u.w x = 0) :
    m.L x = D.Q x ∧ m.LS x = x (D.π 4) + x (D.π 1) ∧ m.LS x = x (D.π 0) + x (D.π 1) := by
  rw [D.flat_w h he] at hw
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_right D.first)
  let c := D.P x / D.p
  have ec : c * D.p = D.P x := div_mul_cancel₀ _ (D.nz h).1
  have hm : x-c•D.z ∈ m.oddData.V := by
    rw [D.kernel,map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change D.P x - c * D.p = 0 ∧ D.R x - c * D.r = 0
    rw [← he,ec,eq,sub_self]
    exact ⟨rfl,rfl⟩
  have h₁ := D.kernel_L hm
  have h₂ : m.LS (x-c•D.z) = D.Q (x-c•D.z) := by
    obtain ⟨ha,hv⟩ := (m.V_iff_b _).mp hm
    rw [m.LS_apply,h₁,ha,hv,mul_zero,mul_zero,add_zero,add_zero]
  simp only [map_sub,map_smul,smul_eq_mul] at h₁ h₂
  have e₁ : m.L D.z = D.Q D.z := sub_eq_zero.mp hb
  have e₂ : m.LS D.z = D.Q D.z + D.p := by
    unfold hi at ht
    linarith only [ht,he]
  rw [e₁] at h₁
  rw [e₂,mul_add,ec] at h₂
  rw [D.P_apply,D.R_apply] at eq
  rw [D.P_apply] at h₂
  exact ⟨by linarith only [h₁],by linarith only [h₂,eq],by linarith only [h₂]⟩

lemma flat_zero (h : m.EqPair 0 l) (he : D.p = D.r) (ht : D.hi = D.r)
    (hb : D.lo = 0) (hp : 0 < D.p) :
    m.u.s = 1 ∧ ∃ γ : ℝ, γ ≠ 0 ∧ ∀ x : X, x (D.π 4)-x (D.π 0) = γ * m.v.b x := by
  have hl : 0 < l := by simpa using h.pos
  have hv : m.v.b D.z = 0 := by
    have hx := D.zero
    rw [h.dec,zero_mul,zero_sub,neg_eq_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_left hl.ne'
  have hp' := D.width
  rw [ht,← he,hb,hv,mul_zero] at hp'
  constructor
  · rcases m.u.sign with u|u
    · exact u
    rw [u] at hp'
    linarith only [hp',hp,D.u]
  refine ⟨l / m.u.w (D.e 0),div_ne_zero hl.ne' D.first,fun x => ?_⟩
  have ex := D.flat_w h he x
  rw [h.dec,zero_mul,D.P_apply,D.R_apply] at ex
  rw [div_mul_eq_mul_div,eq_div_iff (show m.u.w (D.e 0) ≠ 0 from D.first)]
  linarith only [ex]

end CopyRow

end MaxFive.Twin
end
end

/- EqualRepeatFlatEnd -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Twin

namespace CopyRow
variable {m : Twin} {k l : ℝ} (D : CopyRow m)

lemma flat_both (h : m.EqPair k l) (hk : 0 < k) (hl : 0 < l)
    (he : D.p = D.r) (ht : D.hi = D.r) (hb : D.lo = 0)
    (hpair : ∀ v ∈ m.oddData.V, m.Ap v = max (v (D.π 2)) (v (D.π 3))) : False := by
  let z := D.chart.S
  have hz : z ∈ m.oddData.V := D.chart.x_kernel 0 1 0
  have hw := LinearMap.mem_ker.mp (h.V_le hz)
  have ha : m.Ap z = 0 := by
    rw [hpair z hz]
    norm_num [z,chart,Chart.S,Chart.x,Chart.raw]
  have hg : 0 < m.u.g z ∨ 0 < m.v.g z := by
    by_contra! hn
    have g := peak5_ge z (D.π 0)
    rw [h.peak_nonpos hw hn.1 hn.2,ha] at g
    norm_num [z,chart,Chart.S,Chart.x,Chart.raw] at g
  have hj (i : Fin 5) (hi : i ≠ D.π 1) : z (D.π 1) < z i := by
    obtain ⟨u,rfl⟩ := D.π.surjective i
    have hne : u ≠ 1 := fun he => hi (congrArg D.π he)
    fin_cases u <;> norm_num [z,chart,Chart.S,Chart.x,Chart.raw]
    exact hne rfl
  have a := h.extend_LS hk hl hz hg hj (i := D.π 4)
    (fun x hx => (D.flat_forms h he ht hb x hx).2.1) (D.e 4)
  have b := h.extend_LS hk hl hz hg hj (i := D.π 0)
    (fun x hx => (D.flat_forms h he ht hb x hx).2.2) (D.e 4)
  norm_num [D.e_apply] at a b
  exact one_ne_zero (a.symm.trans b)

end CopyRow

end MaxFive.Twin
end
end

