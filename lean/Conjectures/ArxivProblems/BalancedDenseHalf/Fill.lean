import Conjectures.ArxivProblems.BalancedDenseHalf.Big

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Small
variable {z : State}

def rankScore (G : SimpleGraph (Fin n)) (W : Profile n) (i : Fin n) :=
  around G W i + (1/5)*deg G W i

def spare (G : SimpleGraph (Fin n)) (X Y : Profile n) :=
  hole G X Y-2*cost G Y

def deficit (G : SimpleGraph (Fin n)) (W X : Profile n) (i : Fin n) :=
  mass X-deg G W i

structure Pivot (G : SimpleGraph (Fin n)) (W X Y : Profile n) : Prop where
  bad : Bad G W
  hx : 0 ≤ X
  hy : 0 ≤ Y
  total : X+Y = W
  tri : Tri G X
  attained : ∃ i, X = nb G W i
  max : ∀ i, rankScore G W i ≤ cross G X W + (1/5)*mass X

theorem pivot (h : Bad G W) : ∃ X Y : Profile n, Pivot G W X Y := by
  have hn := h.exists_vertex
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (rankScore G W) Finset.univ_nonempty
  exact ⟨nb G W i,rest G W i,h,nb_nn G h.nn i,rest_nn G h.nn i,nb_rest G W i,
    triangle h.free W i,⟨i,rfl⟩,fun j => hi _ (Finset.mem_univ _)⟩

namespace Pivot
variable (r : Pivot G W X Y)
include r

theorem total_mass : mass X+mass Y = 1 := by rw [← mass_add,r.total,r.bad.unit]

theorem leX : X ≤ W := (piece r.hx r.hy r.total).1
theorem leY : Y ≤ W := (piece r.hx r.hy r.total).2

theorem e_total : cost G W = mass X*mass Y+cost G X-cost G Y-spare G X Y := by
  unfold spare hole
  rw [← r.total,cost_add]
  ring

theorem exist_max : ∃ i, mass X ≤ deg G W i ∧ ∀ j, deg G W j ≤ deg G W i := by
  have hn := r.bad.exists_vertex
  obtain ⟨j,_,hm⟩ := Finset.univ.exists_max_image (deg G W) Finset.univ_nonempty
  obtain ⟨i,he⟩ := r.attained
  exact ⟨j,by rw [he,mass_nb]; exact hm i (Finset.mem_univ _),fun i => hm i (Finset.mem_univ _)⟩

theorem split_degree : cross G X W + cross G Y W = 2*cost G W := by
  rw [← cross_add,r.total,cross_self]

theorem exterior : cross G Y W = mass X*mass Y-spare G X Y := by
  unfold spare hole
  rw [← r.total,cross_add_right,cross_self,cross_symm G Y X]
  ring

theorem first (i : Fin n) (hm : ∀ j, deg G W j ≤ deg G W i) :
    2*cost G W ≤ deg G W i*(1-deg G W i)+cross G X W+
      (1/5)*(mass X-deg G W i) := by
  have hh := wt_upper (f := deg G W) (rest_nn G r.bad.nn i) (fun j _ => hm j)
  rw [wt_deg,rest,cross_sub,cross_self,mass_sub,mass_nb,r.bad.unit] at hh
  have hu := r.max i
  unfold rankScore around at hu
  linarith only [hh,hu]

theorem half : 1/2 < mass X := by
  obtain ⟨i,_,hm⟩ := r.exist_max
  have hh := r.first i hm
  have hu := wt_upper (f := deg G W) r.hx (fun j _ => hm j)
  rw [wt_deg] at hu
  have hd := r.bad.dense
  unfold target at hd
  by_contra! hk
  have hl := mul_le_mul_of_nonneg_left hk (deg_nn G r.bad.nn i)
  linarith only [hh,hu,hd,hl,hk,sq_nonneg (deg G W i-13/20)]

theorem den_pos : 0 < 2*mass X-4/5 := by linarith [r.half]

theorem peak {i : Fin n} (hm : ∀ j, deg G W j ≤ deg G W i) :
    (deg G W i-mass X)*(2*mass X-4/5) ≤ spare G X Y := by
  have he : mass Y = 1-mass X := by linarith [r.total_mass]
  have ha := r.exterior
  rw [he] at ha
  linarith only [r.first i hm,ha,r.split_degree,sq_nonneg (deg G W i-mass X)]

theorem spare_nn : 0 ≤ spare G X Y := by
  obtain ⟨i,h,hm⟩ := r.exist_max
  exact (mul_nonneg (sub_nonneg.mpr h) r.den_pos.le).trans (r.peak hm)

theorem degree (i : Fin n) :
    deg G W i ≤ mass X+spare G X Y/(2*mass X-4/5) := by
  obtain ⟨j,_,hm⟩ := r.exist_max
  have hh := (le_div_iff₀ r.den_pos).mpr (r.peak hm)
  linarith only [hh,hm i]

theorem avg_deficit (P : Profile n) :
    wt P (deficit G W X) = mass X*mass P-cross G P W := by
  unfold deficit
  rw [wt_diff,wt_const,wt_deg]

theorem excess : wt Y (deficit G W X) = spare G X Y := by
  rw [r.avg_deficit,r.exterior]
  ring

theorem missing (i : Fin n) : wt (rest G W i) (deficit G W X) ≤
    spare G X Y+(mass X+1/5)*deficit G W X i := by
  rw [r.avg_deficit,rest,mass_sub,mass_nb,r.bad.unit,cross_sub,cross_self]
  have hh := r.max i
  unfold rankScore around at hh
  have ht := congrArg (fun x => x*mass X) r.total_mass
  unfold deficit
  linarith only [hh,ht,r.split_degree,r.exterior]

theorem local_deficit (i : Fin n) :
    deficit G W X i = (2*mass X-1)-deg G X i+vacant G Y i := by
  unfold deficit vacant
  rw [← r.total,deg_add]
  linarith only [r.total_mass]

end Pivot
end Small
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Small
variable {z : State}

def shortfall (G : SimpleGraph (Fin n)) (X : Profile n) (s : ℝ) (i : Fin n) :=
  max (s-deg G X i) 0

def secondScore (G : SimpleGraph (Fin n)) (X : Profile n) (i : Fin n) :=
  around G X i + beta*deg G X i

structure View (G : SimpleGraph (Fin n)) (W X Y P R : Profile n) (z : State) : Prop where
  pivot : Pivot G W X Y
  hp : 0 ≤ P
  hr : 0 ≤ R
  total : P+R = X
  indep : Indep G P
  d : mass X = z.d
  p : mass P = z.p
  e : cost G X = z.e
  H : cost G Y = z.H
  xi : spare G X Y = z.xi
  S : cross G P X = z.S
  m : hole G P Y = z.m
  J : wt X (shortfall G X z.s) = z.J
  optimal : ∀ i, 0 < X i → secondScore G X i ≤ z.F

theorem view (h : Bad G W) : ∃ X Y P R : Profile n, ∃ z : State, View G W X Y P R z := by
  obtain ⟨X,Y,b⟩ := pivot h
  obtain ⟨i,hi,hm⟩ := best (show 0 < mass X by linarith [b.half]) (secondScore G X)
  let P := nb G X i
  let R := rest G X i
  let s := mass X-1/2
  let z : State := ⟨s,mass P,0,0,cost G X,cost G Y,spare G X Y,
    cross G P X,hole G P Y,wt X (shortfall G X s)⟩
  refine ⟨X,Y,P,R,z,b,nb_nn G b.hx _,rest_nn G b.hx _,nb_rest G X i,
    b.tri.neighbor hi,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hm⟩
  simp only [z,State.d,s]
  ring

namespace View
variable (v : View G W X Y P R z)
include v

theorem updated (f t : ℝ) : View G W X Y P R {z with f := f,t := t} :=
  ⟨v.pivot,v.hp,v.hr,v.total,v.indep,v.d,v.p,v.e,v.H,v.xi,v.S,v.m,v.J,v.optimal⟩

theorem all : X+Y = W := v.pivot.total
theorem hx : 0 ≤ X := v.pivot.hx
theorem hy : 0 ≤ Y := v.pivot.hy
theorem bad : Bad G W := v.pivot.bad
theorem tri : Tri G X := v.pivot.tri
theorem psub : P ≤ X := (piece v.hp v.hr v.total).1
theorem rsub : R ≤ X := (piece v.hp v.hr v.total).2
theorem psubW : P ≤ W := v.psub.trans v.pivot.leX

theorem c : mass Y = z.c := by
  have h := v.pivot.total_mass
  rw [v.d] at h
  unfold State.d at h
  unfold State.c
  linarith

theorem r : mass R = z.r := by
  unfold State.r
  rw [← v.d,← v.p,← v.total,mass_add]
  ring

theorem M : hole G X Y = z.M := by
  unfold State.M
  rw [← v.H,← v.xi,spare]
  ring

theorem N : hole G R Y = z.N := by
  unfold State.N
  rw [← v.M,← v.m,← v.total,hole_add]
  ring

theorem S' : cross G P R = z.S := by
  rw [← v.S,← v.total,cross_add_right,cross_self,v.indep.zero]
  ring

theorem B : cross G R X = z.B := by
  unfold State.B
  rw [← v.e,← v.S,← cross_self,← v.total,cross_add]
  ring

theorem Xcost : cost G R = z.X := by
  unfold State.X
  rw [← v.e,← v.total,cost_add,v.indep.zero,v.S']
  ring

theorem E : cost G W = z.E := by
  rw [v.pivot.e_total,v.d,v.c,v.e,v.H,v.xi,State.E]

theorem s0 : 0 < z.s := by
  have hh := v.pivot.half
  rw [v.d,State.d] at hh
  linarith

theorem d0 : 0 < z.d := by unfold State.d; linarith [v.s0]
theorem c0 : 0 ≤ z.c := v.c ▸ mass_nn v.hy
theorem s1 : z.s ≤ 1/2 := sub_nonneg.mp (show 0 ≤ 1/2-z.s from v.c0)
theorem p0 : 0 ≤ z.p := v.p ▸ mass_nn v.hp
theorem xi0 : 0 ≤ z.xi := v.xi ▸ v.pivot.spare_nn
theorem D0 : 0 < z.D := by unfold State.D State.U; linarith [v.s0]
theorem E4 : 4*target < z.E := v.E ▸ v.bad.dense
theorem h0 : 0 ≤ z.H := v.H ▸ cost_nn G v.hy
theorem e0 : 0 ≤ z.e := v.e ▸ cost_nn G v.hx
theorem pcap : z.p < cap := v.p ▸ (v.bad.independent_caps v.hp v.psubW v.indep).1

theorem r0 : 0 < z.r := by
  have hh := v.pcap
  unfold cap at hh
  unfold State.r State.d
  linarith [v.s0]

theorem largeDegree (i : Fin n) : deg G W i ≤ z.d+z.xi/z.D := by
  have h := v.pivot.degree i
  rw [v.d,v.xi,show 2*z.d-4/5 = z.D by unfold State.d State.D State.U; ring] at h
  exact h

theorem dcap (i : Fin n) (hi : 0 < X i) : deg G X i ≤ cap :=
  (v.bad.independent_caps (nb_nn G v.hx i)
    ((nb_le G v.hx i).trans v.pivot.leX) (v.tri.neighbor hi)).1.le

theorem double : wt X (deg G X) = 2*z.e := by rw [wt_deg,cross_self,v.e]
theorem edgeCap : 2*z.e ≤ cap*z.d := by
  rw [← v.d,← v.double]
  exact wt_upper v.hx v.dcap

theorem mantelX : z.e ≤ z.d^2/4 := by rw [← v.e,← v.d]; exact v.tri.bound v.hx
theorem turanY : z.H ≤ z.c^2/3 := by rw [← v.H,← v.c]; exact turan G v.hy v.bad.free

theorem M0 : 0 ≤ z.M := by rw [← v.M]; exact hole_nn G v.hx v.hy

end View
end Small
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Small
variable {z : State}

namespace View
variable (v : View G W X Y P R z)
include v

theorem defect_lower (i : Fin n) : -(z.xi/z.D) ≤ deficit G W X i := by
  rw [deficit,v.d]
  linarith only [v.largeDegree i]

theorem costXY : cross G X Y = z.d*z.c-z.M := by
  rw [← v.d,← v.c,← v.M,hole]
  ring

theorem revenue (A : Profile n) :
    cross G A W = cross G A X+mass A*z.c-hole G A Y := by
  rw [← v.all,cross_add_right,hole,v.c]
  ring

theorem total_deficit (A : Profile n) :
    wt A (deficit G W X) = z.U*mass A-cross G A X+hole G A Y := by
  rw [v.pivot.avg_deficit,v.d,v.revenue]
  unfold State.d State.c State.U
  ring

theorem deficit_bound {A : Profile n} (ha : 0 ≤ A) :
    0 ≤ (z.U*mass A-cross G A X+hole G A Y)*z.D+mass A*z.xi := by
  have hs := wt_lower (f := deficit G W X) ha (fun i _ => v.defect_lower i)
  rw [v.total_deficit,neg_mul,div_mul_eq_mul_div,← neg_div] at hs
  have hh := (div_le_iff₀ v.D0).mp hs
  linarith only [hh]

theorem global_bound : 0 ≤ (z.d-2*z.E)*z.D+z.xi := by
  have hh := wt_upper (f := deg G W) v.bad.nn (fun i _ => v.largeDegree i)
  rw [wt_deg,cross_self,v.bad.unit,v.E,mul_one] at hh
  have hu := (le_div_iff₀ v.D0).mp (show 2*z.E-z.d ≤ z.xi/z.D by linarith)
  linarith

theorem budget : z.xi ≤ z.c*z.D := by
  have hh := v.E4
  have hm := v.mantelX
  have hs := v.s0
  have h1 := v.s1
  unfold State.E State.d State.c target at hh
  unfold State.d at hm
  unfold State.D State.U State.c
  nlinarith [v.h0]

theorem budget_raw :
    wt X (fun i => vacant G Y i*deficit G W X i) ≤
      6/5*z.xi+z.c^2*(z.xi/z.D) := by
  let F := deficit G W X
  have hh := wt_le (f := fun i => wt (rest G W i) F)
    (g := fun i => spare G X Y+(mass X+1/5)*F i) v.hy (fun i _ => v.pivot.missing i)
  rw [wt_exchange_rest,wt_sum,wt_const,wt_factor,v.xi,v.d,v.c] at hh
  have hq : wt Y F = z.xi := v.pivot.excess.trans v.xi
  rw [hq] at hh
  have hu : -(z.c*(z.xi/z.D))*mass Y ≤ wt Y (fun i => vacant G Y i*F i) := by
    refine wt_lower v.hy fun i _ => ?_
    have hl := v.defect_lower i
    have ht : vacant G Y i ≤ z.c := by
      rw [vacant,v.c]
      exact sub_le_self _ (deg_nn G v.hy _)
    have hv := mul_le_mul_of_nonneg_right ht (div_nonneg v.xi0 v.D0.le)
    unfold F
    linarith only [hv,mul_le_mul_of_nonneg_left hl (vacant_nn G v.hy i)]
  rw [v.c] at hu
  have he : wt W (fun i => vacant G Y i*F i) =
      wt X (fun i => vacant G Y i*F i) + wt Y (fun i => vacant G Y i*F i) := by
    rw [← wt_add,v.all]
  rw [he] at hh
  change wt X (fun i => vacant G Y i*F i) ≤ _
  have hv : z.d*z.xi+z.c*z.xi = z.xi := by unfold State.d State.c; ring
  linarith only [hh,hu,hv]

theorem budget_Z :
    z.D*wt X (fun i => vacant G Y i*deficit G W X i) ≤ z.Z := by
  have hh := mul_le_mul_of_nonneg_left v.budget_raw v.D0.le
  have he := div_mul_cancel₀ z.xi v.D0.ne'
  unfold State.Z
  linarith only [hh,congrArg (fun y => z.c^2*y) he]

theorem deficit_local (i : Fin n) :
    deficit G W X i = z.U-deg G X i+vacant G Y i := by
  rw [v.pivot.local_deficit,v.d]
  unfold State.U State.d
  ring

theorem degree_marks {A : Profile n} {b : ℝ} (ha : 0 ≤ A)
    (hd : ∀ i, 0 < A i → deg G W i ≤ b) :
    cross G A X-hole G A Y ≤ (b-z.c)*mass A := by
  have hh := wt_upper ha hd
  rw [wt_deg,v.revenue] at hh
  linarith


end View
end Small
end

end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W X Y P R : Profile n}

namespace Small
variable {z : State}

namespace View
variable (v : View G W X Y P R z)
include v

theorem fill {A : Profile n} (ha : 0 ≤ A) (hle : A ≤ X) (hm : mass A = z.s) :
    0 < z.K+cost G A-hole G A Y := by
  have hr := sub_nonneg.mpr hle
  have ht := v.tri.sub hr (sub_le_self _ ha)
  have hs : X-A+(A+Y) = W := by rw [← v.all]; abel
  have hn : mass (X-A) = 1/2 := by
    rw [mass_sub,v.d,hm,State.d]
    ring
  have hh := v.bad.tri hr (add_nonneg ha v.hy) hs hn ht
  rw [cost_add,v.H] at hh
  rw [State.K,hole,hm,v.c]
  linarith only [hh]

theorem fill_uniform {A : Profile n} (ha : 0 ≤ A) (hle : A ≤ X) (hm : z.s ≤ mass A) :
    0 < z.K*mass A^2+z.s^2*cost G A-z.s*mass A*hole G A Y := by
  obtain ⟨t,ht,ht',he⟩ := trim ha v.s0.le hm
  have hh := v.fill (smul_nonneg ht ha) ((down ha ht').trans hle) ((mass_scale _ _).trans he)
  rw [cost_scale,hole_scale] at hh
  have hp := mul_pos hh (sq_pos_of_pos (v.s0.trans_le hm))
  rw [← he]
  linarith only [hp]

theorem Kminimum : 0 ≤ z.K+z.s^2/4 := by
  have hh : z.s ≤ mass X := by rw [v.d,State.d]; linarith
  obtain ⟨t,ht,ht',he⟩ := trim v.hx v.s0.le hh
  have ha := smul_nonneg ht v.hx
  have hb := down v.hx ht'
  have hm := (mass_scale _ _).trans he
  have hf := v.fill ha hb hm
  have hc := (v.tri.sub ha hb).bound ha
  rw [hm] at hc
  linarith [hole_nn G ha v.hy]

theorem Kneg (hk : z.K < 0) (i : Fin n) (hi : 0 < X i) : deg G X i ≤ z.s := by
  by_contra! hn
  have hh := v.fill_uniform (nb_nn G v.hx i) (nb_le G v.hx i) hn.le
  rw [(v.tri.neighbor hi).zero] at hh
  have hs : 0 < mass (nb G X i) := v.s0.trans hn
  have ht := mul_nonneg (mul_pos v.s0 hs).le (hole_nn G (nb_nn G v.hx i) v.hy)
  linarith only [hh,ht,mul_neg_of_neg_of_pos hk (sq_pos_of_pos hs)]

theorem p_lt_neg (hk : z.K < 0) : z.p < z.s := by
  by_contra! hn
  have hh := v.fill_uniform v.hp v.psub (v.p.symm ▸ hn)
  rw [v.indep.zero,v.p] at hh
  have ht := mul_nonneg (mul_pos v.s0 (v.s0.trans_le hn)).le (hole_nn G v.hp v.hy)
  linarith only [hh,ht,mul_neg_of_neg_of_pos hk (sq_pos_of_pos (v.s0.trans_le hn))]

theorem eligible {A : Profile n} (ha : 0 ≤ A) (hle : A ≤ X)
    (hi : Indep G A) (hs : z.s ≤ mass A) :
    z.s*hole G A Y ≤ z.K*mass A := by
  have hh := v.fill_uniform ha hle hs
  rw [hi.zero] at hh
  apply le_of_mul_le_mul_right _ (v.s0.trans_le hs)
  linarith only [hh]

theorem fill_R : 0 ≤ z.K*z.r^2+z.s^2*z.X-z.s*z.r*z.N := by
  have hs : z.s ≤ mass R := by
    have h := v.pcap
    unfold cap at h
    rw [v.r,State.r,State.d]
    linarith
  have hh := v.fill_uniform v.hr v.rsub hs
  rw [v.r,v.Xcost,v.N] at hh
  exact hh.le

theorem interval_low : 1/50 ≤ z.s := by
  have hh := v.Kminimum
  have hu := v.E4
  have hd := v.mantelX
  have hx := v.xi0
  unfold State.K State.c target at hh
  unfold State.E State.d State.c target at hu
  unfold State.d at hd
  by_contra! hs
  nlinarith

theorem interval_high : z.s ≤ 41/100 := by
  have hh := v.edgeCap
  have hu := v.E4
  unfold State.d cap at hh
  unfold State.E State.d State.c target at hu
  by_contra! hs
  nlinarith [v.h0,v.xi0]

theorem cpos : 0 < z.c := by unfold State.c; linarith [v.interval_high]

theorem hsmall (hs : 1/8 ≤ z.s) : z.H ≤ z.s*z.c := by
  have hh := v.turanY
  have hc := v.c0
  unfold State.c at *
  nlinarith


end View
end Small
end

end BDH
