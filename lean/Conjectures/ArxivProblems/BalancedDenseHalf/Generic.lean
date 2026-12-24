import Conjectures.ArxivProblems.BalancedDenseHalf.Moments
import Conjectures.ArxivProblems.BalancedDenseHalf.Range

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

open State

theorem mixed (k d w c : ℝ) (hk : d^2 = k) (hc : 0 ≤ c)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a+w*b)^2 ≤ (a+k*b)*(a+b)+c*b^2) :
    wt P (fun i => (d*deg G X i)^2)+wt R (fun i => (deg G P i+w*deg G R i)^2) ≤
    (z.p+k*z.r)*z.F-beta*(z.S+k*z.B)+c*z.r*z.X := by
  have ht := v.aggregate k (by rw [← hk]; positivity)
  let F := fun i => (deg G P i+k*deg G R i)*deg G X i
  have he : wt X F = wt P F+wt R F := by rw [← wt_add,v.total]
  change wt X F ≤ _ at ht
  rw [he] at ht
  have hp : wt P F = wt P (fun i => (d*deg G X i)^2) := by
    unfold F
    rw [v.onP]
    simp only [mul_pow,hk]
  have hr : wt R (fun i => (deg G P i+w*deg G R i)^2) ≤
      wt R (fun i => F i+c*deg G R i^2) := by
    refine wt_le v.hr fun i _ => ?_
    unfold F
    rw [← v.parts]
    exact h _ _ (deg_nn G v.hp i) (deg_nn G v.hr i)
  rw [wt_sum,wt_factor] at hr
  rw [hp] at ht
  linarith only [ht,hr,mul_le_mul_of_nonneg_left v.second_bound hc]

theorem scores (d a b : ℝ) : 0 ≤ z.score d a b := by
  have hm := v.mixed (d^2) d d 0 rfl le_rfl (by
    intro x y hx hy
    linarith only [mul_nonneg (sq_nonneg (d-1)) (mul_nonneg hx hy)])
  obtain ⟨hp,hr⟩ := v.split_tangents d a b
  unfold State.score
  linarith only [hp,hr,hm]

theorem more_score (a b : ℝ) : 0 ≤ (z.p+4*z.r)*z.F-beta*(z.S+4*z.B)+9/4*z.r*z.X+
    tangent (2*z.S) z.p a + tangent (z.S+5*z.X) z.r b := by
  have hm := v.mixed 4 2 (5/2) (9/4) (by norm_num) (by norm_num)
    (fun x y _ _ => le_of_eq (by ring))
  have hp := (v.split_tangents 2 a b).1
  have hr := (v.split_tangents (5/2) a b).2
  rw [show 2*(5/2:ℝ) = 5 by norm_num] at hr
  linarith only [hm,hp,hr]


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

open State

theorem mark_identity : wt X (fun i => vacant G Y i*deficit G W X i) =
    z.U*z.M - marks G X Y+wt X (fun i => vacant G Y i^2) := by
  have hh (i : Fin n) : vacant G Y i*deficit G W X i =
      z.U*vacant G Y i-deg G X i*vacant G Y i+vacant G Y i^2 := by
    rw [v.deficit_local]
    ring
  simp_rw [hh]
  rw [wt_sum,wt_diff,wt_factor,wt_vacant,v.M,marks]

theorem mark_tail (a b : ℝ) :
    z.D*(z.U*z.M-marks G X Y-z.tailTerm a b) ≤ z.Z := by
  have hh := v.budget_Z
  rw [v.mark_identity] at hh
  have ht := v.tangent2 (vacant G Y) a b
  rw [wt_vacant,wt_vacant,v.m,v.N] at ht
  unfold State.tailTerm
  linarith only [hh,mul_nonneg v.D0.le ht]

theorem mark_limit {k q : ℝ} (hk : ∀ i, 0 < P i → deg G X i ≤ k) (hq : Ceiling G X q) :
    marks G X Y ≤ k*z.m+q*z.N := by
  let f := fun i => deg G X i*vacant G Y i
  have hh : marks G X Y = wt P f+wt R f := by rw [← wt_add,v.total]; rfl
  have hp := wt_le (f := f) (g := fun i => k*vacant G Y i) v.hp
    (fun i hi => mul_le_mul_of_nonneg_right (hk i hi) (vacant_nn G v.hy i))
  have hr := wt_le (f := f) (g := fun i => q*vacant G Y i) v.hr
    (fun i hi => mul_le_mul_of_nonneg_right (hq i (hi.trans_le (v.rsub i))) (vacant_nn G v.hy i))
  rw [wt_factor,wt_vacant,v.m] at hp
  rw [wt_factor,wt_vacant,v.N] at hr
  rw [hh]
  exact add_le_add hp hr

theorem capP (i : Fin n) (hi : 0 < P i) : deg G X i ≤ z.r := by
  rw [← v.inside_parts i hi,← v.r]
  exact deg_le G v.hr _

theorem moments {k q : ℝ} (hk : ∀ i, 0 < P i → deg G X i ≤ k) (hq : Ceiling G X q)
    (a b : ℝ) : 0 ≤ z.moment k q a b := by
  have hm : z.M = z.m+z.N := by unfold State.N; ring
  have hh := v.mark_tail a b
  rw [hm] at hh
  unfold State.moment
  linarith only [hh,mul_le_mul_of_nonneg_left (v.mark_limit hk hq) v.D0.le]

theorem same_cap {q : ℝ} (hq : Ceiling G X q)
    (a b : ℝ) : 0 ≤ z.moment q q a b :=
  v.moments (fun i hi => hq i (hi.trans_le (v.psub i))) hq a b

theorem lambda {q : ℝ} (hq : Ceiling G X q) (hn : 0 ≤ q)
    (a b : ℝ) : 0 ≤ z.lambda q a b := by
  unfold State.lambda
  linarith only [mul_le_mul_of_nonneg_left (v.ordinary hq hn) v.D0.le,
    mul_le_mul_of_nonneg_left (v.mark_tail a b) v.s0.le]

theorem short (he : z.s*cap ≤ z.e) (a b : ℝ) : 0 ≤ z.shortLambda a b := by
  have hh := v.sharpen he
  have hh' := mul_le_mul_of_nonneg_left hh v.c0
  have hz := div_mul_cancel₀ z.H v.cpos.ne'
  have hl : z.s*z.c*marks G X Y ≤ z.c*z.K*(2*z.e+z.J)+z.s*(z.s*z.c-z.H)*z.J/2 := by
    linarith only [hh', congrArg (fun v => v*z.s*z.J) hz]
  unfold State.shortLambda
  linarith only [mul_le_mul_of_nonneg_left hl v.D0.le,
    mul_le_mul_of_nonneg_left (v.mark_tail a b) (mul_nonneg v.s0.le v.c0)]

theorem spread (a b : ℝ) :
    0 ≤ z.Z+z.D*(-z.U*z.M+z.W/4+tangent (z.m-z.S/2) z.p a+
      tangent (z.N-z.B/2) z.r b) := by
  let f := fun i => vacant G Y i-(1/2)*deg G X i
  have he (i : Fin n) : f i^2 = vacant G Y i^2-deg G X i*vacant G Y i+
      (1/4)*deg G X i^2 := by unfold f; ring
  have ht {A : Profile n} : wt A f = hole G A Y-cross G A X/2 := by
    unfold f
    rw [wt_diff,wt_vacant,wt_factor,wt_deg]
    ring
  have hh := v.tangent2 f a b
  simp_rw [he] at hh
  rw [wt_sum,wt_diff,wt_factor,ht,ht,v.m,v.S,v.N,v.B] at hh
  have hu := v.budget_Z
  rw [v.mark_identity] at hu
  unfold marks at hu
  linarith only [hu,mul_nonneg v.D0.le hh,mul_le_mul_of_nonneg_left v.moment2 v.D0.le]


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

open State

theorem X0 : 0 ≤ z.X := v.Xcost ▸ cost_nn G v.hr
theorem N0 : 0 ≤ z.N := v.N ▸ hole_nn G v.hr v.hy
theorem m0 : 0 ≤ z.m := v.m ▸ hole_nn G v.hp v.hy
theorem S0 : 0 ≤ z.S := v.S ▸ (cross_bound G v.hp v.hx).1
theorem XF : z.X ≤ z.r^2/4 := by
  rw [← v.Xcost,← v.r]
  exact (v.tri.sub v.hr v.rsub).bound v.hr

theorem mmax : z.m ≤ z.c*z.p := by
  rw [← v.m,← v.c,← v.p,hole,mul_comm (mass Y)]
  exact sub_le_self _ (cross_bound G v.hp v.hy).1

theorem Nmax : z.N ≤ z.c*z.r := by
  rw [← v.N,← v.c,← v.r,hole,mul_comm (mass Y)]
  exact sub_le_self _ (cross_bound G v.hr v.hy).1

theorem ranks {q : ℝ} (h : Ceiling G X q) :
    2*z.e ≤ z.d*q ∧ z.S ≤ q*z.p ∧ z.B ≤ q*z.r := by
  have hh := wt_upper v.hx (show ∀ i, 0 < X i → deg G X i ≤ q from h)
  rw [v.double,v.d,mul_comm q] at hh
  have hp := v.slice.bound h
  have hr := v.slice.rem h
  rw [v.S,v.p] at hp
  rw [v.B,v.r] at hr
  exact ⟨hh,hp,hr⟩

theorem ranges (hf : 0 ≤ z.f) (hf' : z.f ≤ 1) (ht : 0 ≤ z.t) (ht' : z.t ≤ 1) :
    z.Ranges := by
  have h1 := v.interval_high
  have h2 := v.s0
  have hp := v.pcap
  have he := v.edgeCap
  have hm := v.mmax
  have hj := v.Jupper
  have hs := v.X0
  unfold State.X at hs
  unfold State.c at hm
  unfold State.d at he hj
  unfold cap at hp he
  have hb : z.e ≤ 1/5 := by linarith
  refine ⟨v.s0.le,v.s1,hf,hf',ht,ht',v.e0,hb,v.mantelX,by linarith [v.edgeCap],
    v.h0,v.turanY,v.xi0,v.E4.le,v.S0,by linarith,v.m0,?_,v.J0,?_⟩
  · nlinarith [v.p0]
  · nlinarith

theorem within : z.InSlice 20 410 := by
  unfold State.InSlice
  push_cast
  constructor <;> linarith [v.interval_low,v.interval_high]

theorem zone : z.InZone 0 385 := by
  have hh := v.pcap
  unfold cap at hh
  unfold State.InZone
  push_cast
  constructor <;> linarith [v.p0]

theorem common : z.Meets 2620065820543 := by
  refine commonRows (sub_nonneg.mpr v.E4.le) (sub_nonneg.mpr v.mantelX)
    (sub_nonneg.mpr v.turanY) ?_ (sub_nonneg.mpr v.budget) ?_ v.global_bound
    v.Kminimum v.X0 v.N0 (sub_nonneg.mpr v.XF) ?_ ?_ ?_
    (sub_nonneg.mpr v.mmax) (sub_nonneg.mpr v.Nmax) v.fill_R
    (sub_nonneg.mpr v.Jlower) (v.scores 1) v.more_score v.whole v.spread
  · rw [← v.costXY]; exact (cross_bound G v.hx v.hy).1
  · have h := v.deficit_bound v.hx
    rw [v.d,cross_self,v.e,v.M] at h
    linarith only [h]
  · have h := (cross_bound G v.hp v.hr).2
    rw [v.S',v.p,v.r] at h
    linarith only [h]
  · have h := v.deficit_bound v.hp
    rw [v.p,v.S,v.m] at h
    linarith only [h]
  · have h := v.deficit_bound v.hr
    rw [v.r,v.B,v.N] at h
    linarith only [h]

theorem negative (h : z.K < 0) : z.Meets 6048388239488 := by
  obtain ⟨h1,h2,h3⟩ := v.ranks (v.Kneg h)
  exact negKRows (sub_nonneg.mpr h1) (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)
    (neg_nonneg.mpr h.le) (by linarith only [v.Jeq h])
    (v.same_cap (v.Kneg h)) (v.moments v.capP (v.Kneg h)) (v.lambda (v.Kneg h) v.s0.le)

theorem nonnegative (h : 0 ≤ z.K) : z.Meets 34331151065677824 := by
  obtain ⟨h1,h2,h3⟩ := v.ranks v.dcap
  exact nonnegKRows (sub_nonneg.mpr h1) (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)
    h (sub_nonneg.mpr v.Jupper) (v.Jcap h)
    (v.same_cap v.dcap) (v.moments v.capP v.dcap) v.defect
    (v.lambda v.dcap (by norm_num [cap]))

theorem small (h : z.p ≤ z.s) : z.Meets 120265375744 :=
  smallPRows (sub_nonneg.mpr h) (v.smallP h) (v.scores (1/2)) (v.scores (3/2)) (v.scores 2)

theorem big (h : z.s ≤ z.p) : z.Meets 216172782113783808 := by
  have hh := v.eligible v.hp v.psub v.indep (by rwa [v.p])
  rw [v.m,v.p] at hh
  exact largePRows (sub_nonneg.mpr h) (sub_nonneg.mpr hh)

theorem zones44 (h : 370 ≤ 1000*z.p) : z.Meets 576460752303423488 := by
  have he := (v.bad.independent_caps v.hp v.psubW v.indep).2.1 (by rw [v.p]; linarith)
  have hh := v.degree_marks v.hp (fun i hi => (he i hi).le)
  rw [v.S,v.m,v.p] at hh
  exact degree44Rows (by linarith only [hh])

theorem zones43 (h : 380 ≤ 1000*z.p) : z.Meets 1152921504606846976 := by
  have he := (v.bad.independent_caps v.hp v.psubW v.indep).2.2 (by rw [v.p]; linarith)
  have hh := v.degree_marks v.hp (fun i hi => (he i hi).le)
  rw [v.S,v.m,v.p] at hh
  exact degree43Rows (by linarith only [hh])


end View
end Small
end

end BDH
