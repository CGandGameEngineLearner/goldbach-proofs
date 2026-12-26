import Conjectures.Oeis.A256544Problem.Walk
import Conjectures.Oeis.A256544Problem.Align

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Grid
variable {M : ℤ} {E F : Vec}


set_option maxHeartbeats 1600000 in
private theorem forbid32 (h : Permitted M E origin32) (k : Permitted M F target320)
    (e : Lay M E F origin32 target320) (hm : 0<M) : False := by
  have hj : joint origin32 target320 = ⟨0,0,0,0,0,0⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.second 3 (by decide)
  have h1 := h.second 10 (by decide)
  have h2 := k.first 3 (by decide)
  have h3 := k.first 10 (by decide)
  have h4 := k.first 12 (by decide)
  have h5 := k.second 8 (by decide)
  have h6 := k.second 10 (by decide)
  norm_num [origin32,target320,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
private theorem forbid33 (h : Permitted M E origin33) (k : Permitted M F target330)
    (e : Lay M E F origin33 target330) (hm : 0<M) : False := by
  have hj : joint origin33 target330 = ⟨0,-126,126,228,-1125,-375⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.root 8 (by decide)
  have h1 := h.first 3 (by decide)
  have h2 := h.first 11 (by decide)
  have h3 := h.second 11 (by decide)
  have h4 := k.root 7 (by decide)
  have h5 := k.root 12 (by decide)
  have h6 := k.first 13 (by decide)
  norm_num [origin33,target330,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
private theorem forbid34 (h : Permitted M E origin34) (k : Permitted M F target340)
    (e : Lay M E F origin34 target340) (hm : 0<M) : False := by
  have hj : joint origin34 target340 = ⟨0,-18,18,-696,375,-1125⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.first 11 (by decide)
  have h1 := k.root 7 (by decide)
  have h2 := k.root 9 (by decide)
  have h3 := k.root 10 (by decide)
  have h4 := k.root 16 (by decide)
  have h5 := k.first 8 (by decide)
  have h6 := k.second 6 (by decide)
  norm_num [origin34,target340,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
private theorem forbid35 (h : Permitted M E origin35) (k : Permitted M F target350)
    (e : Lay M E F origin35 target350) (hm : 0<M) : False := by
  have hj : joint origin35 target350 = ⟨0,-90,90,195,-375,-750⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.second 3 (by decide)
  have h1 := h.second 12 (by decide)
  have h2 := k.root 16 (by decide)
  have h3 := k.first 3 (by decide)
  have h4 := k.first 14 (by decide)
  have h5 := k.second 0 (by decide)
  have h6 := k.second 13 (by decide)
  norm_num [origin35,target350,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
private theorem forbid36 (h : Permitted M E origin36) (k : Permitted M F target360)
    (e : Lay M E F origin36 target360) (hm : 0<M) : False := by
  have hj : joint origin36 target360 = ⟨0,-54,54,387,1125,375⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.first 14 (by decide)
  have h1 := h.second 6 (by decide)
  have h2 := h.second 14 (by decide)
  have h3 := k.root 16 (by decide)
  have h4 := k.first 10 (by decide)
  have h5 := k.first 11 (by decide)
  have h6 := k.second 12 (by decide)
  norm_num [origin36,target360,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
private theorem forbid37 (h : Permitted M E origin37) (k : Permitted M F target370)
    (e : Lay M E F origin37 target370) (hm : 0<M) : False := by
  have hj : joint origin37 target370 = ⟨0,72,-72,-141,-375,-750⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.first 8 (by decide)
  have h1 := k.root 2 (by decide)
  have h2 := k.root 12 (by decide)
  have h3 := k.root 16 (by decide)
  have h4 := k.first 2 (by decide)
  have h5 := k.second 3 (by decide)
  have h6 := k.second 11 (by decide)
  norm_num [origin37,target370,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
private theorem forbid38 (h : Permitted M E origin38) (k : Permitted M F target380)
    (e : Lay M E F origin38 target380) (hm : 0<M) : False := by
  have hj : joint origin38 target380 = ⟨0,-72,72,366,1125,375⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.root 7 (by decide)
  have h1 := h.second 6 (by decide)
  have h2 := h.second 14 (by decide)
  have h3 := k.root 16 (by decide)
  have h4 := k.first 6 (by decide)
  have h5 := k.second 5 (by decide)
  have h6 := k.second 9 (by decide)
  norm_num [origin38,target380,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
private theorem forbid39 (h : Permitted M E origin39) (k : Permitted M F target390)
    (e : Lay M E F origin39 target390) (hm : 0<M) : False := by
  have hj : joint origin39 target390 = ⟨0,-108,108,24,0,0⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.second 4 (by decide)
  have h1 := h.second 11 (by decide)
  have h2 := k.root 16 (by decide)
  have h3 := k.first 0 (by decide)
  have h4 := k.first 7 (by decide)
  have h5 := k.first 11 (by decide)
  have h6 := k.second 13 (by decide)
  norm_num [origin39,target390,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
private theorem forbid40 (h : Permitted M E origin40) (k : Permitted M F target400)
    (e : Lay M E F origin40 target400) (hm : 0<M) : False := by
  have hj : joint origin40 target400 = ⟨0,72,-72,-66,1125,375⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.second 11 (by decide)
  have h1 := k.root 6 (by decide)
  have h2 := k.root 16 (by decide)
  have h3 := k.first 0 (by decide)
  have h4 := k.first 7 (by decide)
  have h5 := k.second 0 (by decide)
  have h6 := k.second 8 (by decide)
  norm_num [origin40,target400,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
private theorem forbid41 (h : Permitted M E origin41) (k : Permitted M F target410)
    (e : Lay M E F origin41 target410) (hm : 0<M) : False := by
  have hj : joint origin41 target410 = ⟨0,-90,90,270,0,0⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.second 12 (by decide)
  have h1 := k.root 0 (by decide)
  have h2 := k.root 11 (by decide)
  have h3 := k.root 15 (by decide)
  have h4 := k.first 8 (by decide)
  have h5 := k.first 11 (by decide)
  have h6 := k.second 0 (by decide)
  norm_num [origin41,target410,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
private theorem forbid42 (h : Permitted M E origin42) (k : Permitted M F target420)
    (e : Lay M E F origin42 target420) (hm : 0<M) : False := by
  have hj : joint origin42 target420 = ⟨0,-18,18,54,0,0⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.second 12 (by decide)
  have h1 := k.root 0 (by decide)
  have h2 := k.root 11 (by decide)
  have h3 := k.root 15 (by decide)
  have h4 := k.first 8 (by decide)
  have h5 := k.first 11 (by decide)
  have h6 := k.second 0 (by decide)
  norm_num [origin42,target420,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
private theorem forbid43 (h : Permitted M E origin43) (k : Permitted M F target430)
    (e : Lay M E F origin43 target430) (hm : 0<M) : False := by
  have hj : joint origin43 target430 = ⟨0,-54,54,12,1125,375⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.root 7 (by decide)
  have h1 := h.first 12 (by decide)
  have h2 := h.second 3 (by decide)
  have h3 := h.second 12 (by decide)
  have h4 := k.root 8 (by decide)
  have h5 := k.root 11 (by decide)
  have h6 := k.second 14 (by decide)
  norm_num [origin43,target430,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
private theorem forbid44 (h : Permitted M E origin44) (k : Permitted M F target440)
    (e : Lay M E F origin44 target440) (hm : 0<M) : False := by
  have hj : joint origin44 target440 = ⟨0,-90,90,195,-375,-750⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.first 3 (by decide)
  have h1 := h.first 12 (by decide)
  have h2 := k.root 5 (by decide)
  have h3 := k.root 14 (by decide)
  have h4 := k.root 16 (by decide)
  have h5 := k.first 13 (by decide)
  have h6 := k.second 13 (by decide)
  norm_num [origin44,target440,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
private theorem forbid45 (h : Permitted M E origin45) (k : Permitted M F target450)
    (e : Lay M E F origin45 target450) (hm : 0<M) : False := by
  have hj : joint origin45 target450 = ⟨0,0,0,-300,-750,-1500⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.first 13 (by decide)
  have h1 := k.root 5 (by decide)
  have h2 := k.root 16 (by decide)
  have h3 := k.first 5 (by decide)
  have h4 := k.first 14 (by decide)
  have h5 := k.second 9 (by decide)
  have h6 := k.second 10 (by decide)
  norm_num [origin45,target450,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
private theorem forbid46 (h : Permitted M E origin46) (k : Permitted M F target460)
    (e : Lay M E F origin46 target460) (hm : 0<M) : False := by
  have hj : joint origin46 target460 = ⟨0,-126,126,228,1125,375⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.first 6 (by decide)
  have h1 := k.root 7 (by decide)
  have h2 := k.root 11 (by decide)
  have h3 := k.root 16 (by decide)
  have h4 := k.first 5 (by decide)
  have h5 := k.first 10 (by decide)
  have h6 := k.second 13 (by decide)
  norm_num [origin46,target460,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
private theorem forbid47 (h : Permitted M E origin47) (k : Permitted M F target470)
    (e : Lay M E F origin47 target470) (hm : 0<M) : False := by
  have hj : joint origin47 target470 = ⟨0,72,-72,-291,750,-375⟩ := by decide +kernel
  unfold Lay at e
  rw [hj] at e
  simp only [Vec.sc,Vec.five,Vec.add,Vec.mk.injEq] at e
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := e
  have h0 := h.first 6 (by decide)
  have h1 := h.first 9 (by decide)
  have h2 := k.root 10 (by decide)
  have h3 := k.root 11 (by decide)
  have h4 := k.root 16 (by decide)
  have h5 := k.first 10 (by decide)
  have h6 := k.second 2 (by decide)
  norm_num [origin47,target470,advance,obs,coeff,payCost,Trio.nth,Vec.dot,
    Vec.rotate,Vec.mirror,Vec.act,Vec.sc,Vec.add] at h0 h1 h2 h3 h4 h5 h6
  linarith only [hm,e0,e1,e2,e3,e4,e5,h0,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
theorem forbid_joint {X Y : Tile} {j : ℕ} (hm : 0<M) (h : Permitted M E X)
    (k : Permitted M F Y) (e : Lay M E F X Y) (hx : leaves X j=true) (hy : arrives Y j=true) :
    False := by
  unfold leaves at hx
  split at hx
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid32 h k e hm
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid33 h k e hm
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid34 h k e hm
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid35 h k e hm
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid36 h k e hm
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid37 h k e hm
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid38 h k e hm
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid39 h k e hm
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid40 h k e hm
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid41 h k e hm
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid42 h k e hm
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid43 h k e hm
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid44 h k e hm
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid45 h k e hm
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid46 h k e hm
  · simp only [decide_eq_true_eq] at hx
    simp only [arrives,decide_eq_true_eq] at hy
    subst X;subst Y
    exact forbid47 h k e hm
  contradiction

end Triad.Grid

namespace Triad.Grid

variable {M : ℤ} {x y h k : Trio} {X Y Z W : Tile} {r b i j m n p g : ℕ}

structure Evidence (r : ℕ) (h : Trio) (X : Tile) : Prop where
  level : r≤24
  one : r ≤ third (key3 h X.u)
  two : r ≤ third (key3 h X.v)
  five : 9≤r → stagePost r X=true
  result : r=24 → awarded h X=true

theorem Evidence.swap (h : Evidence r x X) (hd : Distinct X) :
    Evidence r x X.swap := by
  refine ⟨h.level,h.two,h.one,?_,fun e => swap_awarded (h.result e)⟩
  intro hr
  simpa only [stagePost,hd.order_swap] using h.five hr

theorem Evidence.congr (h : Evidence r x X) (he : x.md=y.md)
    (ht : X.u.t<4) (hu : X.v.t<4) : Evidence r y X := by
  refine ⟨h.level,?_,?_,h.five,fun e => stage_awarded ht hu he (h.result e)⟩
  · rw [key3,←X.u.triple_eq he ht]
    exact h.one
  rw [key3,←X.v.triple_eq he hu]
  exact h.two

theorem from_rule (he : rule r b x X=true) (hp : p<6) (hg : g<4)
    (ht : X.u.t<4) (hu : X.v.t<4) :
    Evidence r (x.stage p g) (X.stage p g) := by
  simp only [rule,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq] at he
  obtain ⟨⟨⟨⟨⟨_,hs⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := he
  refine ⟨hs,?_,?_,?_,?_⟩
  · change r ≤ third (key3 _ (X.u.stage p g))
    rwa [stage_key3 x X.u hp hg ht]
  · change r ≤ third (key3 _ (X.v.stage p g))
    rwa [stage_key3 x X.v hp hg hu]
  · intro hr
    have hh := all_at (h₃.resolve_left (by omega)) hp
    exact all_at hh hg
  intro hr
  rw [ite_eq_left hr] at h₄
  have hh := all_at h₄ hp
  exact all_at hh hg

def Lower (R : Trio → Tile → Prop) (n : ℕ) :=
  ∀ x X, R x X → ∃ r, n ≤ r ∧ Evidence r x X

def towards (X : Tile) (i : ℕ) := (X.stage (firstP i) (firstG i)).order false

structure Flight (M : ℤ) (X Y : Tile) : Prop where
  agree : X.key false=(Y.order true).key true
  compatible : ∃ E F, Permitted M E X ∧ Permitted M F (Y.order true) ∧ Lay M E F X (Y.order true)

structure Network (M : ℤ) (R : Trio → Tile → Prop) : Prop where
  pos : 0<M
  bounds : ∀ x X, R x X → X.u.t<4 ∧ X.v.t<4 ∧ Distinct X
  present : ∀ x X, R x X → ∃ y Y, R y Y ∧ Governed y Y ∧
    ∃ p<6, ∃ g<4, (y.stage p g).md=x.md ∧
      (X=Y.stage p g ∨ X=(Y.stage p g).swap)
  back : ∀ x X, R x X → ∀ e, (e=X.u ∨ e=X.v) →
    ∃ y Y, R y Y ∧ reverse3 x e=key3 y Y.u
  flight : ∀ x X, R x X → ∀ a : ℕ, ∃ i<6, i≠a ∧
    ∃ y Y, R y Y ∧ Flight M (towards X i) Y

theorem Flight.less (h : Flight M (X.order false) Y) (hm : 0<M)
    (hs : stagePre r X=true) (he : stagePost n Y=true) : n < r := by
  simp only [stagePre,force_eq,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,nadd] at hs
  simp only [stagePost,force_eq,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at he
  rw [h.agree] at hs
  by_contra! hn
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hs.resolve_left (by omega)
  have h₄ := he.2.resolve_left (by omega)
  obtain ⟨E,F,ha,hb,hc⟩ := h.compatible
  exact forbid_joint hm ha hb hc h₃ h₄

variable {R : Trio → Tile → Prop}

theorem Network.next (f : Network M R) (hv : R x X)
    (he : rule r b x X=true) (hn : n < 24) (hl : Lower R n) : n < r := by
  simp only [rule,Bool.and_eq_true,Nat.beq_eq] at he
  by_contra! hle
  have hd := he.2
  rw [ite_eq_right (show r≠24 by omega)] at hd
  have hb (e : Arrow) (he : e=X.u ∨ e=X.v) : n ≤ third (reverse3 x e) := by
    obtain ⟨y,Y,hy,hh⟩ := f.back x X hv e he
    obtain ⟨a,ha,hh'⟩ := hl y Y hy
    rw [hh]
    exact ha.trans hh'.one
  simp only [stepDown,Nat.beq_eq] at hd
  split_ifs at hd <;> simp only [Nat.ble_eq,Bool.and_eq_true,nadd] at hd
  · have := hb _ (Or.inl rfl);omega
  · have := hb _ (Or.inr rfl);omega
  obtain ⟨a,ha,hb',y,Y,hy,hf⟩ := f.flight x X hv (Nat.sub b 2)
  have hp := all_at hd.2 ha
  simp only [Bool.or_eq_true,Nat.beq_eq] at hp
  obtain ⟨q,hq,hw⟩ := hl y Y hy
  have := hf.less f.pos (hp.resolve_left hb') (hw.five (by omega))
  omega

theorem Network.lower (f : Network M R) (hn : n ≤ 24) : Lower R n := by
  induction n with
  | zero =>
    intro x X hx
    obtain ⟨y,Y,hy,⟨r,b,he⟩,p,hp,g,hg,hk,hx'⟩ := f.present x X hx
    have ⟨ht,hu,_⟩ := f.bounds y Y hy
    have ⟨ha,hb,hc⟩ := f.bounds x X hx
    refine ⟨r,Nat.zero_le _,Evidence.congr ?_ hk ha hb⟩
    have hf := from_rule he hp hg ht hu
    rcases hx' with rfl|rfl
    · exact hf
    exact hf.swap (Ne.symm hc)
  | succ n ih =>
    intro x X hx
    obtain ⟨y,Y,hy,⟨r,b,he⟩,p,hp,g,hg,hk,hx'⟩ := f.present x X hx
    have ⟨ht,hu,_⟩ := f.bounds y Y hy
    have ⟨ha,hb,hc⟩ := f.bounds x X hx
    refine ⟨r,f.next hy he (by omega) (ih (by omega)),Evidence.congr ?_ hk ha hb⟩
    have hf := from_rule he hp hg ht hu
    rcases hx' with rfl|rfl
    · exact hf
    exact hf.swap (Ne.symm hc)

theorem Network.award (f : Network M R) (h : R x X) :
    valid (score x X.u) X.c ∧ score x X.u=score x X.v ∧
    follows (score x X.u) (rival x X.u) X.u ∧ follows (score x X.u) (rival x X.v) X.v := by
  obtain ⟨r,hr,hh⟩ := f.lower (n:=24) (by decide) x X h
  exact of_decide_eq_true (hh.result (le_antisymm hh.level hr))

end Triad.Grid

end A256544ProblemProof
