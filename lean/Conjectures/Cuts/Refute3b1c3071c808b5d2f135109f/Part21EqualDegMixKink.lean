import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part17CaseFrameModel
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part18EqualMixedStep
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part20EqualDegData

/- EqualDegMixKink -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg.Mix

open Four (kink)

private lemma exchange {f g h : X → ℝ} {x y : X}
    (hf : Shallow f) (gx : Jet f x g) (hy : Jet f y h) (d : X) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      kink g (c • y) d t = kink h (c • x) d t := by
  filter_upwards [Seam.transfer_kink hf gx y d,Seam.transfer_kink hf hy x d,
    Four.kink_exchange hf x y d] with c a b e
  filter_upwards [a,b,e] with t p q r
  exact p.symm.trans (r.symm.trans q)

private lemma nonneg (a b : Fin 5) (x d : X) (t : ℝ) :
    0 ≤ kink (duo a b) x d t := by
  obtain ⟨i,e,h⟩ : ∃ i, duo a b x = x i ∧ ∀ z, z i ≤ duo a b z := by
    rcases max_choice (x a) (x b) with l|l
    · exact ⟨a,l,fun _ => le_max_left _ _⟩
    · exact ⟨b,l,fun _ => le_max_right _ _⟩
  have u := h (x+t • d)
  have v := h (x+(-t) • d)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at u v
  rw [kink,e]
  linarith only [u,v]

private lemma miss {a b i : Fin 5} (h : a ≠ i ∧ b ≠ i) (x : X) (t : ℝ) :
    kink (duo a b) x (e5 i) t = 0 := by
  simp only [kink,duo,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e5_other h.1,e5_other h.2,
    mul_zero,add_zero]
  ring

private lemma hit {a b i : Fin 5} (h : a = i ∨ b = i) (ne : a ≠ b) {x : X}
    (ea : x a = 0) (eb : x b = 0) {t : ℝ} (ht : 0 < t) :
    kink (duo a b) x (e5 i) t = t := by
  rcases h with rfl|rfl <;>
    simp only [kink,duo,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ea,eb,e5_same,
      e5_other ne,e5_other ne.symm,mul_one,mul_zero,zero_add,max_self,
      max_eq_left ht.le,max_eq_right ht.le,max_eq_right (neg_nonpos.mpr ht.le),
      max_eq_left (neg_nonpos.mpr ht.le)] <;> ring

private lemma apart {ρ : Labels} {i : Fin 5} (h : ρ 0=i ∨ ρ 1=i) :
    ρ 2 ≠ i ∧ ρ 3 ≠ i := by rcases h with rfl|rfl <;> simp

private lemma apart' {ρ : Labels} {i : Fin 5} (h : ρ 2=i ∨ ρ 3=i) :
    ρ 0 ≠ i ∧ ρ 1 ≠ i := by rcases h with rfl|rfl <;> simp

private lemma pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin

/-- A negative fold of the same carrier at one axis is inconsistent with
a positive or absent fold at the other. Only one transverse test is needed. -/
lemma incompatible {ρ π : Labels} {u v i : Fin 5} {N : X → ℝ} (hn : Shallow N)
    (p : Jet N (-e5 u) (fun y => duo (ρ 0) (ρ 1) y - duo (ρ 2) (ρ 3) y))
    (q : Jet N (-e5 v) (fun y => duo (π 0) (π 1) y - duo (π 2) (π 3) y))
    (a : ρ 0=v ∨ ρ 1=v) (b : ρ 2=i ∨ ρ 3=i) (d : π 0=i ∨ π 1=i) : False := by
  obtain ⟨c,e⟩ := (exchange hn p q (e5 i)).exists
  obtain ⟨t,ht,g⟩ := (pos.and e).exists
  have z : kink (duo (ρ 2) (ρ 3)) (c • -e5 v) (e5 i) t = t :=
    hit b (by simp) (by simp [e5_other (apart a).1]) (by simp [e5_other (apart a).2]) ht
  have l := miss (apart' b) (c • -e5 v) t
  have r := miss (apart d) (c • -e5 u) t
  have k := nonneg (π 0) (π 1) (c • -e5 u) (e5 i) t
  unfold kink at g z l r k
  linarith only [g,z,l,r,k,ht]

private lemma flat {o : OddData} {C : Chart o} {x : X} (h : tau C x < 0)
    (a b : ℝ) (d : X) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      kink (fun y => y (C.π 4) + a*tau C y + b*|tau C y|) x d t = 0 := by
  have g := ((Jet.lin (z := x) (atC C 4)).add ((Jet.lin (tau C)).mul a)).add
    (((Jet.lin (tau C)).abs_of_neg h).mul b)
  filter_upwards [g d,g (-d)] with t f r
  change kink (fun y => atC C 4 y + a*tau C y + b*|tau C y|) x d t = 0
  rw [kink,neg_smul,← smul_neg,f,r]
  simp only [map_neg]
  ring

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData}

/-- Every pair describing S at the first negative axis contains the last
coordinate, since S has only the possible tau fold at the last positive axis. -/
lemma contains (q : Block m k l C) {i j : Fin 5} (ne : i ≠ j)
    (hj : Jet m.S (-e5 (C.π 0)) (duo i j)) : i = C.π 4 ∨ j = C.π 4 := by
  by_contra! bad
  have tz : tau C (e5 (C.π 4)) = 0 := by norm_num [tau_apply,e5,Pi.single_apply]
  have hi (r : Fin 5) (hr : r ≠ C.π 4) : e5 (C.π 4) r < e5 (C.π 4) (C.π 4) := by
    rw [e5_other hr,e5_same]
    exact zero_lt_one
  obtain ⟨a,b,e⟩ := q.nearS _ tz hi
  have js : Jet m.S (e5 (C.π 4))
      (fun y => y (C.π 4) + a*tau C y + b*|tau C y|) :=
    (((Jet.lin (atC C 4)).add ((Jet.lin (tau C)).mul a)).add
      (((Jet.lin (tau C)).abs_of_zero tz).mul b)).congr (EventuallyEq.symm e)
  obtain ⟨c,hc,h⟩ := (pos.and (exchange m.shS hj js (e5 i))).exists
  have tc : tau C (c • -e5 (C.π 0)) < 0 := by
    rw [map_smul,map_neg,smul_eq_mul]
    simpa [tau_apply,e5,Pi.single_apply] using hc
  obtain ⟨t,ht,r,u⟩ := (pos.and (h.and (flat tc a b (e5 i)))).exists
  have g : kink (duo i j) (c • e5 (C.π 4)) (e5 i) t = t :=
    hit (.inl rfl) ne (by simp [e5_other bad.1]) (by simp [e5_other bad.2]) ht
  exact ht.ne' (g.symm.trans (r.trans u))

end MaxFive.Twin.Deg.Mix
end
end

/- EqualDegMixLabels -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg.Mix

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData}

private lemma base_three (C : Chart m.oddData) : Jet (base C) (-e5 (C.π 2))
    (fun y => y (C.π 0) + rel (y (C.π 3) - y (C.π 0))) := by
  let z := -e5 (C.π 2)
  have j (i : Fin 5) : Jet (fun x : X => x i) z (fun y => y i) :=
    Jet.lin (LinearMap.proj i : Form X)
  have i := j (C.π 0)
  have h := (i.add (((j (C.π 2)).sub i).rel_of_neg (by norm_num [z,e5,Pi.single_apply]))).add
    (((j (C.π 3)).sub i).rel_of_zero (by norm_num [z,e5,Pi.single_apply]))
  simp only [add_zero] at h
  exact h

private lemma same_jet (q : Block m k l C) {F B : X → ℝ} {z : X}
    (h : Jet m.Ap z F) (hb : Jet (base C) z B) (x y : X)
    (ht : tau C x = tau C y) (ho : offset C x = offset C y) :
    F x - B x = F y - B y := by
  obtain ⟨t,ht₀,j₁,j₂⟩ := (tiny_pos.and (((h.sub hb) x).and ((h.sub hb) y))).exists
  have e := q.same (z+t • x) (z+t • y)
    (by rw [map_add,map_add,map_smul,map_smul,ht])
    (by rw [map_add,map_add,map_smul,map_smul,ho])
  exact mul_left_cancel₀ ht₀.ne' (add_left_cancel (j₁.symm.trans (e.trans j₂)))

/-- The pair at the third negative axis contains the first coordinate and
excludes the fifth. Two directions suffice to determine these memberships. -/
lemma labels (q : Block m k l C) {ρ : Labels} (hi : ρ 4 = C.π 2)
    (h : Jet m.Ap (-e5 (C.π 2)) (duo (ρ 0) (ρ 1))) :
    (ρ 0 = C.π 0 ∨ ρ 1 = C.π 0) ∧ (ρ 2 = C.π 4 ∨ ρ 3 = C.π 4) := by
  let d := C.raw 0 0 (-1) 1 1
  let e := e5 (C.π 4)
  have s := same_jet q h (base_three C) d e
    (by norm_num [d,e,tau_apply,Chart.raw,e5,Pi.single_apply])
    (by norm_num [d,e,offset_apply,Chart.raw,e5,Pi.single_apply])
  have l : duo (ρ 0) (ρ 1) d ≤ 1 :=
    (max_le (peak5_ge d (ρ 0)) (peak5_ge d (ρ 1))).trans_eq
      (by norm_num [d,Chart.peak_raw])
  have a : duo (ρ 0) (ρ 1) e ≤ 0 := by
    rw [show d (C.π 0) = 0 by simp [d,Chart.raw],show d (C.π 3) = 1 by simp [d,Chart.raw],
      show e (C.π 0) = 0 by simp [e,e5],
      show e (C.π 3) = 0 by simp [e,e5]] at s
    norm_num [rel] at s
    linarith only [l,s]
  have excl (j : Fin 5) (hj : e j ≤ 0) : j ≠ C.π 4 := by
    intro he
    rw [he,show e (C.π 4) = 1 from e5_same _] at hj
    exact one_pos.not_ge hj
  have f := excl (ρ 0) (max_le_iff.mp a).1
  have g := excl (ρ 1) (max_le_iff.mp a).2
  constructor
  · let p := C.raw 1 (-1) 0 0 1
    have t := same_jet q h (base_three C) p 0
      (by norm_num [p,tau_apply,Chart.raw]) (by norm_num [p,offset_apply,Chart.raw])
    have r : duo (ρ 0) (ρ 1) p = 1 := by
      rw [show duo (ρ 0) (ρ 1) 0 = 0 by simp [duo],
        show p (C.π 0) = 1 by simp [p,Chart.raw],
        show p (C.π 3) = 0 by simp [p,Chart.raw]] at t
      norm_num [rel] at t
      linarith only [t]
    have first (j : Fin 5) (hj : j ≠ C.π 4) (hp : p j = 1) : j = C.π 0 := by
      obtain ⟨i,rfl⟩ := C.π.surjective j
      fin_cases i <;> simp at hj <;> norm_num [p,Chart.raw] at hp
      rfl
    rcases max_choice (p (ρ 0)) (p (ρ 1)) with h₀|h₁
    · exact .inl (first _ f (h₀.symm.trans r))
    exact .inr (first _ g (h₁.symm.trans r))
  rcases EndPoint.Join.labels ρ (C.π 4) with e₀|e₁|e₂|e₃|e₄
  · exact (f e₀.symm).elim
  · exact (g e₁.symm).elim
  · exact .inl e₂.symm
  · exact .inr e₃.symm
  exact (show C.π 4 ≠ C.π 2 by simp) (e₄.trans hi) |>.elim

end MaxFive.Twin.Deg.Mix
end
end

/- EqualDegReflect -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData}

namespace Block
variable (q : Block m k l C)
include q

lemma ls_all : ∃ c : ℝ, ∀ y : X, m.LS y = y (C.π 1) + y (C.π 4) + c*tau C y := by
  refine ⟨(m.LS C.D - C.D (C.π 1) - C.D (C.π 4))/4,fun y => ?_⟩
  have h : tau C (y - (tau C y/4) • C.D) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,Chart.D,tau_x]
    ring
  have e := q.ls _ h
  rw [tau_apply] at h
  rw [map_sub,map_smul,smul_eq_mul,offset_apply] at e
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h e
  linarith only [e,h]

lemma near_negS (x : X) (ht : tau C x=0)
    (hi : ∀ i : Fin 5, i ≠ C.π 4 → x (C.π 4) < x i) :
    ∃ a b : ℝ, ∀ᶠ y in 𝓝 x, m.S y = y (C.π 1) + a*tau C y+b*|tau C y| := by
  obtain ⟨c,g⟩ := q.ls_all
  obtain ⟨a,b,e⟩ := q.nearS (-x) (by rw [map_neg,ht,neg_zero])
    (fun i h => neg_lt_neg (hi i h))
  refine ⟨c-a,b,?_⟩
  filter_upwards [(continuous_neg.continuousAt (x:=x)).tendsto.eventually e] with y h
  have k := q.h.oddS y
  rw [g] at k
  rw [Pi.neg_apply,map_neg,abs_neg] at h
  linarith only [k,h]

lemma near_negZ :
    ∃ a b : ℝ, ∀ᶠ y in 𝓝 (-C.Z), m.S y = y (C.π 1) + a*tau C y+b*|tau C y| := by
  apply q.near_negS
  · rw [map_neg,Chart.Z,tau_x,mul_zero,neg_zero]
  intro i hi
  obtain ⟨j,rfl⟩ := C.π.surjective i
  fin_cases j <;> simp [Chart.Z,Chart.x,Chart.raw] at hi ⊢

end Block

end MaxFive.Twin.Deg
end
end

/- EqualDegMixOrder -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg.Mix

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData}

private lemma impossible {a b : ℝ}
    (h : ∀ r : ℝ, 0 < r → ∃ t : ℝ, 0 < t ∧
      1+t*r ≤ max (1+t*(r+rel (1-r)+a)) (1+t*b) ∧
      (1+t*r < 1+t*(r+rel (1-r)+a) → 1+t*r = 1+t*b)) : False := by
  let r := max 1 b + 1
  have hr : 1 < r := by unfold r; linarith only [le_max_left (1:ℝ) b]
  have br : b < r := by unfold r; linarith only [le_max_right (1:ℝ) b]
  obtain ⟨t,ht,ht₁,_⟩ := h r (zero_lt_one.trans hr)
  have a0 : 0 ≤ a := by
    rw [rel_of_nonpos (sub_nonpos.mpr hr.le),add_zero] at ht₁
    have hle := (le_max_iff.mp ht₁).resolve_right (by
      linarith only [mul_lt_mul_of_pos_left br ht])
    have he := (mul_le_mul_iff_right₀ ht).mp (le_of_add_le_add_left hle)
    linarith only [he]
  have e (x : ℝ) (l : 0 < x) (u : x < 1) : x = b := by
    obtain ⟨s,hs,_,g⟩ := h x l
    apply mul_left_cancel₀ hs.ne'
    refine add_left_cancel (g ?_)
    rw [rel_of_nonneg (sub_nonneg.mpr u.le)]
    have lt : x < x+(1-x)+a := by linarith only [a0,u]
    linarith only [mul_lt_mul_of_pos_left lt hs]
  linarith only [e (1/2) (by norm_num) (by norm_num),e (1/4) (by norm_num) (by norm_num)]

lemma ray (x y : X) : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := x)).add (ht.smul_const y)

lemma coord (z : X) (i : Fin 5) : Jet (fun x : X => x i) z (fun y => y i) :=
  Jet.lin (LinearMap.proj i : Form X)

/-- A tie seen from the side where the fifth coordinate is smallest
fixes the orientation of the common displacement. -/
theorem positive (q : Block m k l C) (su : m.u.s = 1) (sv : m.v.s = -1) :
    0 < m.u.w C.D := by
  by_contra! bad
  have n := bad.lt_of_ne q.ne
  let z := C.raw (-1) 1 1 (-1) (-2)
  have tz : tau C z = 0 := by norm_num [z,tau_apply,Chart.raw]
  have oz : offset C z < 0 := by norm_num [z,offset_apply,Chart.raw]
  have iz : ∀ i, i ≠ C.π 4 → z (C.π 4) < z i := by
    intro i hi
    obtain ⟨j,rfl⟩ := C.π.surjective i
    fin_cases j <;> simp at hi <;> norm_num [z,Chart.raw]
  obtain ⟨a,b,ha⟩ := q.nearA z tz oz
  obtain ⟨c,d,hs⟩ := q.near_negS z tz iz
  have jm : Jet peak5 z (fun y => max (y (C.π 1)) (y (C.π 2))) := by
    apply Jet.peak5_two (z := z) (i := C.π 1) (j := C.π 2) (by simp [z,Chart.raw])
    intro i hi hj
    obtain ⟨j,rfl⟩ := C.π.surjective i
    fin_cases j <;> simp at hi <;> simp at hj <;> norm_num [z,Chart.raw]
  have i := coord z (C.π 0)
  have jb : Jet (base C) z (fun y => y (C.π 0) + (y (C.π 2) - y (C.π 0)) +
      rel (y (C.π 3) - y (C.π 0))) :=
    (i.add (((coord z (C.π 2)).sub i).rel_of_pos (by norm_num [z,Chart.raw]))).add
      (((coord z (C.π 3)).sub i).rel_of_zero (by norm_num [z,Chart.raw]))
  apply impossible (a := b-a) (b := d-c)
  intro r hr
  let v := C.raw (r-1) 0 r 0 0
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,ap,sp,mp,bp⟩ := (hp.and ((ray z v |>.eventually ha).and
    ((ray z v |>.eventually hs).and ((jm v).and (jb v))))).exists
  have tauv : tau C (z + t • v) = -t := by
    rw [map_add,tz,map_smul,smul_eq_mul,tau_apply]
    simp [v,Chart.raw]
  have wy : 0 < m.u.w (z + t • v) := by
    rw [q.w,tauv]
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos n (by norm_num)) (neg_lt_zero.mpr ht)
  have pm : peak5 (z + t • v) = 1 + t*r := by
    rw [mp,show peak5 z = 1 by norm_num [z,Chart.peak_raw]]
    simp [v,Chart.raw,max_eq_right hr.le]
  have pa : m.Ap (z + t • v) = 1 + t*(r+rel (1-r)+(b-a)) := by
    rw [ap,tauv,abs_neg,abs_of_pos ht,bp,show base C z = 1 by norm_num [base,z,Chart.raw,rel]]
    simp [v,Chart.raw]
    ring_nf
  have ps : m.S (z + t • v) = 1 + t*(d-c) := by
    rw [sp,tauv,abs_neg,abs_of_pos ht]
    simp [v,z,Chart.raw]
    ring
  refine ⟨t,ht,?_,?_⟩
  · rw [← pm,← pa,← ps]
    exact q.h.mixed_le su sv _
  rw [← pm,← pa,← ps]
  intro g
  have l := (min_le_iff.mp (q.h.mixed_bounds su sv (z + t • v)).1).resolve_left g.not_ge
  exact (q.h.mixed_pos_extreme su sv _ wy (l.trans_lt g)).resolve_left g.ne

end MaxFive.Twin.Deg.Mix
end
end

/- EqualDegMixGate -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg.Mix

variable {m : Twin} {k l : ℝ}

def High (A S : X → ℝ) (w : Form X) (z : X) : Prop :=
  A z < peak5 z ∧ S z = peak5 z ∧
    ∃ F, Shallow F ∧ ∀ᶠ y in 𝓝 z,
      w y = w z → peak5 z + (A y - A z) ≤ peak5 y → peak5 y = F y

private lemma high (h : m.EqPair k l) (su : m.u.s = 1) (sv : m.v.s = -1) {z : X}
    (hw : 0 < m.u.w z) (hu : m.u.w z ≤ m.u.g z)
    (hv : m.v.g z = 0) (hp : m.p z = 0) : High m.Ap m.S m.u.w z := by
  have plus : peak5 z = m.Ap z + m.u.g z := by
    rw [EqPair.mixed_plus su sv,rel_of_nonneg (hw.le.trans hu),hv,hp,
      rel_of_nonpos le_rfl,sub_zero,sub_zero]
  have s : m.S z = peak5 z := by rw [plus,EqPair.mixed_S su sv,hv,sub_zero]
  have a : m.v.g z < m.u.w z := hv.trans_lt hw
  have nn : m.N z < 0 := by
    have n := h.mixed_minus su sv z
    rw [rel_of_nonneg (sub_nonneg.mpr hu),rel_of_nonpos (sub_nonpos.mpr a.le)] at n
    by_contra! b
    rw [Twin.q,rel_of_nonpos (neg_nonpos.mpr b)] at n
    linarith only [hw,plus,n]
  refine ⟨by linarith only [plus,hw,hu],s,_,((m.shAp.add m.u.sh).sub (.lin m.u.w)).sub m.shN,?_⟩
  filter_upwards [m.v.sh.cont.continuousAt.eventually_lt
    m.u.w.continuous_of_finiteDimensional.continuousAt a,
    m.shN.cont.continuousAt.eventually_lt_const nn] with y hy hn
  intro e j
  have r : m.u.w y ≤ rel (m.u.g y) := by
    linarith only [plus,hu,e,j,EqPair.mixed_plus su sv y,m.p_nonneg y,rel_nonneg (m.v.g y)]
  have t := (le_max_iff.mp r).resolve_left (hw.trans_eq e.symm).not_ge
  rw [h.mixed_minus su sv,rel_of_nonneg (sub_nonneg.mpr t),
    rel_of_nonpos (sub_nonpos.mpr hy.le),Twin.q,rel_of_nonneg (neg_nonneg.mpr hn.le)]
  ring

/-- At a negative coordinate axis with positive displacement, either the
carrier gives an exact pair splitting or the upper boundary is attained. -/
theorem split (h : m.EqPair k l) (su : m.u.s = 1) (sv : m.v.s = -1) (i : Fin 5)
    (hw : 0 < m.u.w (-e5 i)) :
    Paired m.Ap m.N i ∨ High m.Ap m.S m.u.w (-e5 i) := by
  let z := -e5 i
  have hv : m.v.g z < m.u.w z := by
    by_cases e : m.u.g z = 0
    · by_contra! bad
      have a := EqPair.mixed_plus su sv z
      have b := h.mixed_minus su sv z
      rw [e,rel_of_nonpos le_rfl,rel_of_nonneg (hw.le.trans bad)] at a
      rw [e,rel_of_nonpos (sub_nonpos.mpr hw.le),rel_of_nonneg (sub_nonneg.mpr bad)] at b
      linarith only [a,b,hw,m.p_nonneg z,m.q_nonneg z]
    exact (m.axis_negative_off i sv e).1.trans_lt hw
  rcases lt_or_ge (m.u.g z) (m.u.w z) with hu|hu
  · left
    apply paired_of_local m.shAp m.shN
    have cw := m.u.w.continuous_of_finiteDimensional.continuousAt (x := z)
    filter_upwards [m.u.sh.cont.continuousAt.eventually_lt cw hu,
      m.v.sh.cont.continuousAt.eventually_lt cw hv] with y a b
    rw [h.mixed_minus su sv,rel_of_nonpos (sub_nonpos.mpr a.le),
      rel_of_nonpos (sub_nonpos.mpr b.le),add_zero,sub_zero]
    rfl
  obtain ⟨v,p⟩ := m.axis_negative_off i sv (hw.trans_le hu).ne'
  exact .inr (high h su sv hw hu v p)

end MaxFive.Twin.Deg.Mix
end
end

/- EqualDegMixSites -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg.Mix

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData}

private lemma peak_three (C : Chart m.oddData) (d : X) :
    peakJet (-e5 (C.π 2)) d =
      max (max (d (C.π 0)) (d (C.π 1))) (max (d (C.π 3)) (d (C.π 4))) := by
  have z : fullPeak (-e5 (C.π 2)) = 0 := peak5_neg_e _
  apply le_antisymm
  · apply peakJet_le
    intro i hi
    rw [z] at hi
    obtain ⟨a,rfl⟩ := C.π.surjective i
    fin_cases a <;> simp [e5] at hi <;> simp [le_max_iff]
  apply max_le <;> apply max_le <;> apply peakJet_ge <;> rw [z] <;> simp [e5]

private lemma obstruction (C : Chart m.oddData) (G : X → ℝ) (sg : Shallow G)
    (hit : ∀ d : X, tau C d = 0 → offset C d = 0 → peakJet (-e5 (C.π 2)) d = G d) :
    False := by
  obtain ⟨L,hL⟩ := sg.odd
  have diff (d : X) (t : tau C d = 0) (o : offset C d = 0) :
      peakJet (-e5 (C.π 2)) d - peakJet (-e5 (C.π 2)) (-d) = L d := by
    rw [hit d t o,hit (-d) (by simp [t]) (by simp [o]),hL]
  let p := C.raw 1 (-1) 0 0 1
  let v := C.raw 0 0 (-1) 1 0
  have t : tau C p = 0 := by norm_num [p,tau_apply,Chart.raw]
  have s : tau C v = 0 := by norm_num [v,tau_apply,Chart.raw]
  have a : offset C p = 0 := by norm_num [p,offset_apply,Chart.raw]
  have b : offset C v = 0 := by norm_num [v,offset_apply,Chart.raw]
  have u := diff p t a
  have w := diff v s b
  have r := diff (p+v) (by simp [t,s]) (by simp [a,b])
  rw [map_add] at r
  norm_num [peak_three,p,v,Chart.raw] at u w r
  linarith only [u,w,r]

private lemma near_base (C : Chart m.oddData) :
    ∀ᶠ y in 𝓝 (-e5 (C.π 2)), base C y ≤ peak5 y := by
  have a : (-e5 (C.π 2)) (C.π 2) < (-e5 (C.π 2)) (C.π 0) := by
    norm_num [e5,Pi.single_apply]
  filter_upwards [((continuous_apply (C.π 2)).continuousAt (x := -e5 (C.π 2))).eventually_lt
    (continuous_apply (C.π 0)).continuousAt a] with y hy
  rw [base,rel_of_nonpos (sub_nonpos.mpr hy.le),add_zero]
  rcases le_total (y (C.π 3)) (y (C.π 0)) with e|e
  · rw [rel_of_nonpos (sub_nonpos.mpr e),add_zero]
    exact peak5_ge _ _
  rw [rel_of_nonneg (sub_nonneg.mpr e)]
  linarith only [peak5_ge y (C.π 3)]

/-- On the common kernel the upper alternative would realize a three-way
maximum by a shallow jet. Its odd part fails additivity. -/
lemma no_high_three (q : Block m k l C) (h : High m.Ap m.S m.u.w (-e5 (C.π 2))) : False := by
  let z := -e5 (C.π 2)
  obtain ⟨_,_,F,sF,near⟩ := h
  obtain ⟨G,hg,sg⟩ := sF.jet z
  have h₀ : peak5 z = F z := near.self_of_nhds rfl (by simp)
  have h₁ : peak5 z = base C z := by
    rw [show peak5 z = 0 from peak5_neg_e _]
    norm_num [base,z,e5,Pi.single_apply,rel]
  apply obstruction C G sg
  intro d td od
  obtain ⟨t,ht,⟨e,b⟩,p,g⟩ := (tiny_pos.and (((near_ray z d).eventually
    (near.and (near_base C))).and ((Jet.peak5 z d).and (hg d)))).exists
  have t₀ : tau C (z+t • d) = tau C z := by simp [td]
  have o₀ : offset C (z+t • d) = offset C z := by simp [od]
  have r := q.same (z+t • d) z t₀ o₀
  have y : peak5 (z+t • d) = F (z+t • d) :=
    e (by rw [q.w (z+t • d),t₀]; exact (q.w z).symm) (by linarith only [b,r,h₁])
  rw [p,g,h₀] at y
  exact mul_left_cancel₀ ht.ne' (add_left_cancel y)

/-- At the first negative axis the first branch cannot stay strictly
below zero, as an antisymmetric displacement keeps the other at zero. -/
lemma no_high_one (q : Block m k l C) (su : m.u.s = 1) (sv : m.v.s = -1)
    {w : Form X} (h : High m.S m.Ap w (-e5 (C.π 0))) : False := by
  let z := -e5 (C.π 0)
  let d := C.raw 0 0 1 (-1) 0
  have ts : m.S z < 0 := h.1.trans_eq (peak5_neg_e _)
  have ta : m.Ap z = 0 := h.2.1.trans (peak5_neg_e _)
  have td : tau C d = 0 := by norm_num [d,tau_apply,Chart.raw]
  have od : offset C d = 0 := by norm_num [d,offset_apply,Chart.raw]
  have sm : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,h₁,hs⟩ := (tiny_pos.and (sm.and ((near_ray z d).eventually
    (m.shS.cont.continuousAt.eventually_lt_const ts)))).exists
  have b : base C (z+t • d) = base C z := by
    have a : (z+t • d) (C.π 0) = -1 := by simp [z,d,e5,Chart.raw]
    have u : (z+t • d) (C.π 2) = t := by simp [z,d,e5,Chart.raw]
    have v : (z+t • d) (C.π 3) = -t := by simp [z,d,e5,Chart.raw]
    rw [base,a,u,v,rel_of_nonneg (by linarith only [ht]),
      rel_of_nonneg (by linarith only [h₁]),show base C z = 1 by
        norm_num [base,z,e5,Pi.single_apply,rel]]
    ring
  have r := q.same (z+t • d) z (by simp [td]) (by simp [od])
  rw [b] at r
  have le := q.h.mixed_le su sv (z+t • d)
  rw [show m.Ap (z+t • d) = 0 by linarith only [r,ta],max_eq_left hs.le] at le
  have a := (peak5_ge (z+t • d) (C.π 2)).trans le
  simp [z,d,e5,Chart.raw] at a
  exact ht.not_ge a

end MaxFive.Twin.Deg.Mix
end
end

/- EqualDegMix -/
section
noncomputable section
namespace MaxFive.Twin.Deg

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData}

/-- Mixed signs are impossible in a duplicate chart. The third and first
negative axes would give opposite folds of the same shallow carrier. -/
theorem Block.no_mixed (q : Block m k l C) (su : m.u.s = 1) (sv : m.v.s = -1) : False := by
  have pos := Mix.positive q su sv
  have hw : 0 < m.u.w (-e5 (C.π 2)) := by
    rw [q.w,show tau C (-e5 (C.π 2)) = 1 by norm_num [tau_apply,e5,Pi.single_apply],mul_one]
    exact div_pos pos (by norm_num)
  have hw' : 0 < m.flipBoth.u.w (-e5 (C.π 0)) := by
    rw [m.flipBoth_w,LinearMap.neg_apply,q.w,
      show tau C (-e5 (C.π 0)) = -1 by norm_num [tau_apply,e5,Pi.single_apply],mul_neg_one,neg_neg]
    exact div_pos pos (by norm_num)
  have a := Mix.split q.h su sv _ hw
  have b := Mix.split q.h.flip su sv _ hw'
  rw [funext m.flipBoth_Ap,funext m.flipBoth_S] at b
  obtain ⟨ρ,hi,ha,hn⟩ := a.resolve_right (Mix.no_high_three q)
  obtain ⟨π,_,hs,hn'⟩ := b.resolve_right (Mix.no_high_one q su sv)
  obtain ⟨r,s⟩ := Mix.labels q (ρ := ρ) hi ha
  have p := Mix.contains q (show π 0 ≠ π 1 by simp) hs
  exact Mix.incompatible (ρ := ρ) (π := π) m.shN hn hn' r s p

end MaxFive.Twin.Deg
end
end

/- EqualDegPosData -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Deg

variable {m : Twin} {k l : ℝ} {C : Chart m.oddData} {i j : PairGate} {d : ℝ}


structure PosCtx (m : Twin) (C : Chart m.oddData) (i j : PairGate) (d : ℝ) : Prop where
  pos : 0 < d
  plus : ∀ x, peak5 x = m.Ap x + rel (i.g x) + rel (j.g x) - m.p x
  minus : ∀ x, peak5 x = m.Ap x + rel (i.g x - d*tau C x) +
    rel (j.g x + d*tau C x) + m.q x
  top : ∀ x, m.S x = m.Ap x + i.g x + j.g x
  diff : ∀ x, tau C x = 0 → j.g x - j.g (-x) = offset C x * j.b C.Z
  same : ∀ x y, tau C x = tau C y → offset C x = offset C y →
    m.Ap x - base C x = m.Ap y - base C y
  flat : ∀ x, tau C x = 0 → m.Ap x = base C x

lemma Block.orient_pos (q : Block m k l C) (su : m.u.s = 1) (sv : m.v.s = 1) :
    ∃ i j d, PosCtx m C i j d := by
  let c := m.u.w C.D/4
  have hu (x : X) : m.u.delta x = c*tau C x := by
    have e := q.w x
    rw [PairGate.w_apply,su,one_mul] at e
    exact e
  have hv (x : X) : m.v.delta x = -(c*tau C x) := by
    have e := (q.h.vw x).trans (congrArg Neg.neg (q.w x))
    rw [PairGate.w_apply,sv,one_mul] at e
    exact e
  have a (x : X) : peak5 x = m.Ap x + rel (m.u.g x) + rel (m.v.g x) - m.p x := by
    rw [m.plus,Gate.val,Gate.val,su,sv,one_mul,one_mul]
  have b (x : X) : peak5 x = m.Ap x + rel (m.u.g x - c*tau C x) +
      rel (m.v.g x + c*tau C x) + m.q x := by
    rw [m.minus,← q.h.equalA]
    simp only [Gate.val,PairGate.minus,su,sv,hu,hv,one_mul,sub_neg_eq_add]
  have g (x : X) : m.S x = m.Ap x + m.u.g x + m.v.g x := by
    rw [Twin.S,su,sv,one_mul,one_mul]
  have cn : c ≠ 0 := div_ne_zero q.ne (by norm_num)
  rcases cn.lt_or_gt with h|h
  · refine ⟨m.v,m.u,-c,neg_pos.mpr h,fun x => ?_,fun x => ?_,fun x => ?_,
      fun x hx => (q.h.b_on (q.w_zero hx)).symm.trans (q.ub x hx),q.same,q.flat⟩
    · rw [a,add_right_comm (m.Ap x)]
    · rw [b,neg_mul,sub_neg_eq_add,← sub_eq_add_neg,add_right_comm (m.Ap x)]
    · rw [g,add_right_comm]
  · exact ⟨m.u,m.v,c,h,a,b,g,
      fun x hx => (q.h.b_on' (q.w_zero hx)).symm.trans (q.vb x hx),q.same,q.flat⟩

namespace PosCtx
variable (p : PosCtx m C i j d)
include p

lemma leA (x : X) : m.Ap x ≤ peak5 x := by
  linarith only [p.minus x,rel_nonneg (i.g x-d*tau C x),rel_nonneg (j.g x+d*tau C x),
    m.q_nonneg x]

lemma leS (x : X) : m.S x ≤ peak5 x := by
  linarith only [p.top x,p.minus x,le_rel (i.g x-d*tau C x),le_rel (j.g x+d*tau C x),
    m.q_nonneg x]

lemma nonneg_gate {x : X} (h : i.g x < 0) (a : 0 < tau C x) :
    peak5 x = m.Ap x := by
  have e := p.plus x
  rw [rel_of_nonpos h.le] at e
  have k := p.minus x
  rcases le_total (j.g x) 0 with t|t
  · rw [rel_of_nonpos t] at e
    linarith only [e,m.p_nonneg x,p.leA x]
  rw [rel_of_nonneg t] at e
  linarith only [e,k,m.p_nonneg x,m.q_nonneg x,rel_nonneg (i.g x-d*tau C x),
    le_rel (j.g x+d*tau C x),mul_pos p.pos a]

lemma nonpos_gate {x : X} (h : j.g x < 0) (a : tau C x < 0) :
    peak5 x = m.Ap x := by
  have e := p.plus x
  rw [rel_of_nonpos h.le] at e
  have k := p.minus x
  rcases le_total (i.g x) 0 with t|t
  · rw [rel_of_nonpos t] at e
    linarith only [e,m.p_nonneg x,p.leA x]
  rw [rel_of_nonneg t] at e
  linarith only [e,k,m.p_nonneg x,m.q_nonneg x,le_rel (i.g x-d*tau C x),
    rel_nonneg (j.g x+d*tau C x),mul_neg_of_pos_of_neg p.pos a]

lemma bound (x : X) : m.Ap x ≤ base C x ∧ m.Ap x ≤ base C x + tau C x := by
  let a := tau C x
  let b := offset C x
  let R := |a|+|b|+1
  have h : 0 ≤ R := by unfold R; positivity
  have ha : a ≤ R := by unfold R;linarith only [le_abs_self a,abs_nonneg b]
  have hb : b ≤ R := by unfold R;linarith only [le_abs_self b,abs_nonneg a]
  have hc : 0 ≤ a+R := by unfold R;linarith only [neg_le_abs a,abs_nonneg b]
  constructor
  · let y := C.raw 0 a R (-R) b
    have e := p.same x y (by simp [y,tau_apply,Chart.raw,a]) (by simp [y,offset_apply,Chart.raw,b])
    have f : base C y = R := by
      simp [y,base,Chart.raw,rel_of_nonneg h,rel_of_nonpos (neg_nonpos.mpr h)]
    have g : peak5 y ≤ R := by
      unfold y
      rw [C.peak_raw]
      exact max_le (max_le (max_le h ha) (max_le le_rfl ((neg_nonpos.mpr h).trans h))) hb
    linarith only [e,f,g,p.leA y]
  · let y := C.raw (-R) (a+R) 0 0 (b-R)
    have e := p.same x y (by simp [y,tau_apply,Chart.raw,a])
      (by simp [y,offset_apply,Chart.raw,b])
    have f : base C y = R := by
      simp [y,base,Chart.raw,rel_of_nonneg h]
    have g : peak5 y ≤ a+R := by
      unfold y
      rw [C.peak_raw]
      exact max_le (max_le (max_le ((neg_nonpos.mpr h).trans hc) le_rfl)
        (max_le hc hc)) ((sub_nonpos.mpr hb).trans hc)
    change m.Ap x ≤ base C x + a
    linarith only [e,f,g,p.leA y]

end PosCtx

end MaxFive.Twin.Deg
end
end

