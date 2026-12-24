import Conjectures.ArxivProblems.BalancedDenseHalf.Fill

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

variable {A B C : Profile n} {q : ℝ}

structure Slice (G : SimpleGraph (Fin n)) (X A B : Profile n) : Prop where
  ha : 0 ≤ A
  hb : 0 ≤ B
  total : A+B = X
  indep : Indep G A

def Ceiling (G : SimpleGraph (Fin n)) (X : Profile n) (q : ℝ) :=
  ∀ i, 0 < X i → deg G X i ≤ q

namespace Slice
variable (l : Slice G X A B)
include l

theorem left : A ≤ X := (piece l.ha l.hb l.total).1
theorem right : B ≤ X := (piece l.ha l.hb l.total).2
theorem size : mass A+mass B = mass X := by rw [← mass_add,l.total]
theorem sub (h : C ≤ B) : A+C ≤ X := by rw [← l.total]; exact add_le_add_right h _

theorem edge : cross G A B = cross G A X := by
  rw [← l.total,cross_add_right,cross_self,l.indep.zero]; ring

theorem inside : cost G B = cost G X-cross G A X := by
  rw [← l.total,cost_add,cross_add_right,cross_self,l.indep.zero]; ring

theorem bound (h : Ceiling G X q) : cross G A X ≤ q*mass A :=
  wt_upper (f := deg G X) l.ha fun i hi => h i (hi.trans_le (l.left i))

theorem rem (h : Ceiling G X q) : cross G B X ≤ q*mass B :=
  wt_upper (f := deg G X) l.hb fun i hi => h i (hi.trans_le (l.right i))

theorem residual (h : Ceiling G X q) : cost G B ≤ q*mass B := by
  have hh := l.rem h
  rw [← l.total,cross_add_right,cross_self] at hh
  linarith only [hh,(cross_bound G l.hb l.ha).1,cost_nn G l.hb]

theorem pcap (v : View G W X Y P R z) : mass A < cap :=
  (v.bad.independent_caps l.ha (l.left.trans v.pivot.leX) l.indep).1

theorem rlarge (v : View G W X Y P R z) (hs : mass A ≤ z.s) : 1/2 ≤ mass B := by
  have ht := l.size
  rw [v.d,State.d] at ht
  linarith

theorem fill (v : View G W X Y P R z) (hc : 0 ≤ C) (hle : C ≤ B)
    (hm : mass C = z.s-mass A) :
    hole G A Y ≤ z.K+cost G C+cross G C A-hole G C Y := by
  have h := v.fill (add_nonneg l.ha hc) (l.sub hle) (by rw [mass_add,hm]; ring)
  rw [cost_add,l.indep.zero,hole_add,cross_symm G A C] at h
  linarith only [h]

theorem uniform (v : View G W X Y P R z) (hs : mass A ≤ z.s) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t*mass B = z.s-mass A ∧
      hole G A Y ≤ z.K+t^2*cost G B+t*(cross G A X-hole G B Y) := by
  have h1 : z.s-mass A ≤ mass B := by
    linarith [mass_nn l.ha,l.rlarge v hs,v.s1]
  obtain ⟨t,ht,ht',he⟩ := trim l.hb (sub_nonneg.mpr hs) h1
  have hu := l.fill v (smul_nonneg ht l.hb) (down l.hb ht') ((mass_scale _ _).trans he)
  rw [cost_scale,cross_scale,cross_symm,l.edge,hole_scale] at hu
  exact ⟨t,ht,ht',he,by linarith only [hu]⟩

theorem small_bound (v : View G W X Y P R z) (hs : mass A ≤ z.s) (hq : Ceiling G X q)
    (hq' : 0 ≤ q) : hole G A Y ≤ z.K+2*z.s*q*(z.s-mass A) := by
  obtain ⟨t,ht,_,he,hu⟩ := l.uniform v hs
  have hh : t ≤ 2*(z.s-mass A) := by
    linarith only [he,mul_le_mul_of_nonneg_left (l.rlarge v hs) ht]
  have hb := mul_le_mul_of_nonneg_left (l.residual hq) (sq_nonneg t)
  have hc := mul_le_mul_of_nonneg_left (l.bound hq) ht
  have hd := mul_nonneg ht (hole_nn G l.hb v.hy)
  have hf := mul_le_mul_of_nonneg_right hh (mul_nonneg v.s0.le hq')
  linarith only [hb,hc,hd,hu,hf,congrArg (fun k => t*q*k) he]

end Slice

namespace View
variable (v : View G W X Y P R z)
include v

theorem slice : Slice G X P R := ⟨v.hp,v.hr,v.total,v.indep⟩

theorem neighbor {i : Fin n} (hi : 0 < X i) : Slice G X (nb G X i) (rest G X i) :=
  ⟨nb_nn G v.hx _,rest_nn G v.hx _,nb_rest G X i,v.tri.neighbor hi⟩

theorem smallP (hs : z.p ≤ z.s) :
    0 ≤ (z.K-z.m)*z.r^2+(z.s-z.p)*z.r*(z.S-z.N)+(z.s-z.p)^2*z.X := by
  obtain ⟨t,ht,_,he,hu⟩ := v.slice.uniform v (by rwa [v.p])
  rw [v.r,v.p] at he
  rw [v.m,v.Xcost,v.S,v.N] at hu
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg z.r)]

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

variable {A B C : Profile n} {q : ℝ}

theorem pair_mass (G : SimpleGraph (Fin n)) (hx : 0 ≤ X) (i j : Fin n) :
    mass X-(vacant G X i+vacant G X j) ≤ mass (nb G (nb G X i) j) := by
  have hh := deg_le G (rest_nn G hx i) j
  rw [mass_rest] at hh
  have he := deg_add G (nb G X i) (rest G X i) j
  rw [nb_rest] at he
  rw [mass_nb,vacant,vacant]
  unfold vacant at hh
  linarith

theorem pair_degrees (h : Tri G X) (hx : 0 ≤ X) (ha : 0 ≤ A) (hle : A ≤ X)
    {i j : Fin n} (hi : 0 < X i) (hj : 0 < X j) (he : G.Adj i j) :
    deg G A i+deg G A j ≤ mass A := by
  rw [← mass_nb,← mass_nb,← mass_add]
  apply mass_mono
  intro k
  have hh := h.disjoint hx hi hj he k
  have hl := hle k
  have hm : 0 ≤ A k := ha k
  simp only [Pi.add_apply,nb] at hh ⊢
  split_ifs at hh ⊢ <;> linarith

def ends (G : SimpleGraph (Fin n)) (A : Profile n) := A * deg G A

theorem ends_size (G : SimpleGraph (Fin n)) (A : Profile n) :
    mass (ends G A) = 2*cost G A := cross_self G A

theorem ends_wt (G : SimpleGraph (Fin n)) (A f : Profile n) :
    wt (ends G A) f = links G A (fun i _ => f i) := by
  rw [links_left]
  unfold wt ends
  simp only [Pi.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ends_bound (G : SimpleGraph (Fin n)) (ha : 0 ≤ A) (f : Profile n)
    (h : ∀ i j, 0 < A i → 0 < A j → G.Adj i j → f i+f j ≤ q) :
    wt (ends G A) f ≤ q*cost G A := by
  have hh := links_upper G (F := fun i j => f i+f j) ha h
  rw [links_sum,links_flip G A (fun _ j => f j)] at hh
  rw [ends_wt]
  linarith only [hh]

namespace View
variable (v : View G W X Y P R z)
include v

theorem pair_vacant {i j : Fin n} (he : G.Adj i j) :
    z.H/z.c ≤ vacant G Y i+vacant G Y j := by
  have hu := common v.bad.free Y he
  have hb := hu.estimate (nb_nn G (nb_nn G v.hy i) j)
    ((nb_le G (nb_nn G v.hy i) j).trans (nb_le G v.hy i))
  rw [v.H,v.c] at hb
  have hh := pair_mass G v.hy i j
  rw [v.c] at hh
  apply (div_le_iff₀ v.cpos).mpr
  linarith only [hb,mul_le_mul_of_nonneg_left hh v.c0]

theorem ends_le (hb : 0 ≤ B) (hle : B ≤ X) : ends G B ≤ cap • B := by
  intro i
  change B i*deg G B i ≤ cap*B i
  rcases (show 0 ≤ B i from hb i).eq_or_lt with h|h
  · simp [← h]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((deg_mono G hle i).trans
    (v.dcap i (h.trans_le (hle i)))) h.le

theorem ends_cost (l : Slice G X A B) :
    cross G (ends G B) A-hole G (ends G B) Y ≤ (mass A-z.H/z.c)*cost G B := by
  rw [← wt_deg,← wt_vacant,← wt_diff]
  apply ends_bound G l.hb
  intro i j hi hj he
  have h1 := pair_degrees v.tri v.hx l.ha l.left
    (hi.trans_le (l.right i)) (hj.trans_le (l.right j)) he
  linarith only [h1,v.pair_vacant he]

theorem scaled_ends (l : Slice G X A B) {h : ℝ} (hh : 0 ≤ h)
    (hc : h*cap ≤ 2*cost G B) :
    ∃ C : Profile n, 0 ≤ C ∧ C ≤ B ∧ mass C = h ∧
      cross G C A-hole G C Y ≤ h*(mass A-z.H/z.c)/2 := by
  have he : 0 ≤ ends G B := by
    intro i
    exact mul_nonneg (l.hb i) (deg_nn G l.hb i)
  obtain ⟨a,ha,ha',heq⟩ : ∃ a : ℝ, 0 ≤ a ∧ a*cap ≤ 1 ∧ a*(2*cost G B) = h := by
    rcases hh.eq_or_lt with h0|h0
    · exact ⟨0,le_rfl,by norm_num,by linarith⟩
    have hu := (mul_pos h0 (show 0 < cap by norm_num [cap])).trans_le hc
    refine ⟨h/(2*cost G B),div_nonneg hh hu.le,?_,div_mul_cancel₀ _ hu.ne'⟩
    rw [div_mul_eq_mul_div,div_le_one hu]
    exact hc
  refine ⟨a • ends G B,smul_nonneg ha he,?_,?_,?_⟩
  · refine le_trans (smul_le_smul_of_nonneg_left (v.ends_le l.hb l.right) ha) ?_
    rw [smul_smul]
    exact down l.hb ha'
  · rw [mass_scale,ends_size,heq]
  · rw [cross_scale,hole_scale,← heq]
    linarith only [mul_le_mul_of_nonneg_left (v.ends_cost l) ha]

theorem sharp (l : Slice G X A B) (hs : mass A ≤ z.s)
    (hc : (z.s-mass A)*cap ≤ 2*cost G B) :
    hole G A Y ≤ z.K+(z.s-mass A)*(mass A+z.s)/4-(z.s-mass A)*(z.H/z.c)/2 := by
  obtain ⟨C,hc0,hb,hm,hh⟩ := v.scaled_ends l (sub_nonneg.mpr hs) hc
  have hv := l.fill v hc0 hb hm
  have he := (v.tri.sub hc0 (hb.trans l.right)).bound hc0
  rw [hm] at he
  linarith only [hh,hv,he]

theorem sharpP (hs : z.p ≤ z.s) (hc : (z.s-z.p)*cap ≤ 2*z.X) :
    0 ≤ (z.K-z.m+(z.s-z.p)*(z.p+z.s)/4)*z.c-(z.s-z.p)*z.H/2 := by
  have hh := v.sharp v.slice (by rwa [v.p]) (by rwa [v.p,v.Xcost])
  rw [v.m,v.p] at hh
  have hp := v.cpos
  field_simp at hh
  linarith only [hh]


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

variable {A B C : Profile n} {q : ℝ}

def marks (G : SimpleGraph (Fin n)) (X Y : Profile n) :=
  wt X (fun i => deg G X i*vacant G Y i)

theorem marks_eq (G : SimpleGraph (Fin n)) (X Y : Profile n) :
    wt X (fun i => hole G (nb G X i) Y) = marks G X Y := by
  simp only [← wt_vacant,wt_exchange,marks]

namespace View
variable (v : View G W X Y P R z)
include v

theorem effective_cap (hk : 0 ≤ z.K) : z.s ≤ cap := by
  have hh := v.turanY
  unfold State.K State.c target at hk
  unfold cap
  unfold State.c at hh
  by_contra! hn
  nlinarith

theorem J0 : 0 ≤ z.J := by
  rw [← v.J]
  exact wt_nonneg v.hx fun _ _ => le_max_right _ _

theorem Jupper : z.J ≤ z.d*z.s := by
  rw [← v.J,← v.d,mul_comm]
  refine wt_upper v.hx fun i _ => max_le ?_ v.s0.le
  exact sub_le_self _ (deg_nn G v.hx i)

theorem Jlower : z.d*z.s ≤ z.J+2*z.e := by
  have hh := wt_le (f := fun i => z.s-deg G X i) (g := shortfall G X z.s)
    v.hx (fun i _ => le_max_left _ _)
  rw [wt_diff,wt_const,v.double,v.d,v.J] at hh
  linarith

theorem Jeq (hk : z.K < 0) : z.J+2*z.e = z.d*z.s := by
  have hh := wt_eq (f := shortfall G X z.s) (g := fun i => z.s-deg G X i)
    v.hx (fun i hi => max_eq_left (sub_nonneg.mpr (v.Kneg hk i hi)))
  rw [v.J,wt_diff,wt_const,v.double,v.d] at hh
  linarith

theorem Jcap (hk : 0 ≤ z.K) : 0 ≤ cap*(z.d*z.s-z.J)-2*z.s*z.e := by
  have hh : wt X (fun i => cap*shortfall G X z.s i) ≤
      wt X (fun i => cap*z.s-z.s*deg G X i) := by
    refine wt_le v.hx fun i hi => ?_
    unfold shortfall
    rcases le_total (deg G X i) z.s with h|h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      linarith [mul_nonneg (sub_nonneg.mpr (v.effective_cap hk)) (deg_nn G v.hx i)]
    · rw [max_eq_right (sub_nonpos.mpr h)]
      linarith [mul_nonneg v.s0.le (sub_nonneg.mpr (v.dcap i hi))]
  rw [wt_factor,v.J,wt_diff,wt_const,wt_factor,v.d,v.double] at hh
  linarith

theorem marks_upper {b : ℝ}
    (h : ∀ i, 0 < X i → z.s*hole G (nb G X i) Y ≤
      z.K*(deg G X i+shortfall G X z.s i)+b*shortfall G X z.s i) :
    z.s*marks G X Y ≤ z.K*(2*z.e+z.J)+b*z.J := by
  have hh := wt_le v.hx h
  rw [wt_factor,marks_eq,wt_sum,wt_factor,wt_sum,v.double,v.J,wt_factor,v.J] at hh
  exact hh

theorem ordinary (hq : Ceiling G X q) (hn : 0 ≤ q) :
    z.s*marks G X Y ≤ z.K*(2*z.e+z.J)+2*z.s^2*q*z.J := by
  refine v.marks_upper fun i hi => ?_
  unfold shortfall
  have h := v.neighbor hi
  rcases le_total z.s (deg G X i) with hs|hs
  · rw [max_eq_right (sub_nonpos.mpr hs),add_zero,mul_zero,add_zero]
    exact v.eligible h.ha h.left h.indep hs
  · rw [max_eq_left (sub_nonneg.mpr hs)]
    have hh := h.small_bound v hs hq hn
    rw [mass_nb] at hh
    linarith only [mul_le_mul_of_nonneg_left hh v.s0.le]

theorem sharpen (he : z.s*cap ≤ z.e) :
    z.s*marks G X Y ≤ z.K*(2*z.e+z.J)+(z.s*(z.s-z.H/z.c)/2)*z.J := by
  refine v.marks_upper fun i hi => ?_
  unfold shortfall
  have l := v.neighbor hi
  rcases le_total z.s (deg G X i) with hs|hs
  · rw [max_eq_right (sub_nonpos.mpr hs),add_zero,mul_zero,add_zero]
    exact v.eligible l.ha l.left l.indep hs
  rw [max_eq_left (sub_nonneg.mpr hs)]
  have hh : (z.s-mass (nb G X i))*cap ≤ 2*cost G (rest G X i) := by
    rw [l.inside,v.e]
    have hb := l.bound v.dcap
    rw [mass_nb] at hb ⊢
    linarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ cap by norm_num [cap])]
  have hv := v.sharp l hs hh
  rw [mass_nb] at hv
  linarith only [mul_le_mul_of_nonneg_left hv v.s0.le,
    mul_nonneg v.s0.le (sq_nonneg (z.s-deg G X i))]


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

variable {A B C : Profile n} {q : ℝ}

open State

theorem around_eq (G : SimpleGraph (Fin n)) (A X : Profile n) :
    wt A (around G X) = wt X (fun i => deg G A i*deg G X i) :=
  wt_exchange G A X (deg G X)

theorem tangent_bound (ha : 0 ≤ A) (f : Profile n) (u : ℝ) :
    0 ≤ wt A (fun i => f i^2) + tangent (wt A f) (mass A) u := by
  unfold tangent
  linarith only [sq_tangent ha f u]

namespace View
variable (v : View G W X Y P R z)
include v

theorem piece_score {A : Profile n} (ha : 0 ≤ A) (hle : A ≤ X) :
    wt A (around G X)+beta*cross G A X ≤ z.F*mass A := by
  have hh := wt_upper (f := secondScore G X) ha (fun i hi => v.optimal i (hi.trans_le (hle i)))
  unfold secondScore at hh
  rw [wt_sum,wt_factor,wt_deg] at hh
  exact hh

theorem moment2 : wt X (fun i => deg G X i^2) ≤ z.W := by
  have h := v.piece_score v.hx le_rfl
  rw [around_eq,cross_self,v.e,v.d] at h
  simp only [sq] at *
  unfold State.W
  linarith

theorem tangent2 (f : Profile n) (a b : ℝ) :
    0 ≤ wt X (fun i => f i^2) + tangent (wt P f) z.p a + tangent (wt R f) z.r b := by
  rw [← v.p,← v.r,← v.total,wt_add]
  linarith only [tangent_bound v.hp f a,tangent_bound v.hr f b]

theorem whole (a : ℝ) : 0 ≤ z.W+tangent (2*z.e) z.d a := by
  have hh := tangent_bound v.hx (deg G X) a
  rw [v.double,v.d] at hh
  linarith only [hh,v.moment2]

theorem defect (a : ℝ) :
    0 ≤ z.W + z.d*z.s^2 - 4*z.s*z.e + tangent (2*z.e+2*z.J-z.d*z.s) z.d a := by
  let f := fun i => deg G X i+2*shortfall G X z.s i-z.s
  have hf (i : Fin n) :
      f i^2 = deg G X i^2+z.s^2-(2*z.s)*deg G X i := by
    unfold f shortfall
    rcases le_total (deg G X i) z.s with h|h
    · rw [max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h)]; ring
  have hmean : wt X f = 2*z.e+2*z.J-z.d*z.s := by
    unfold f
    rw [wt_diff,wt_sum,wt_factor,wt_const,v.J,v.d,v.double]
    ring
  have hh := tangent_bound v.hx f a
  simp_rw [hf] at hh
  rw [hmean,v.d,wt_diff,wt_sum,wt_const,wt_factor,v.d,v.double] at hh
  linarith only [hh,v.moment2]

theorem second_bound :
    wt R (fun i => deg G R i ^ 2) ≤ z.r*z.X := by
  have ht := v.tri.sub v.hr v.rsub
  have hh := ends_bound G v.hr (deg G R) (q := mass R)
    (fun i j hi hj he => pair_degrees ht v.hr v.hr le_rfl hi hj he)
  rw [ends_wt,links_left,v.r,v.Xcost] at hh
  simpa only [sq] using hh

theorem aggregate (k : ℝ) (hk : 0 ≤ k) :
    wt X (fun i => (deg G P i+k*deg G R i)*deg G X i) ≤
      (z.p+k*z.r)*z.F-beta*(z.S+k*z.B) := by
  have hp := v.piece_score v.hp v.psub
  have hr := v.piece_score v.hr v.rsub
  rw [around_eq,v.S,v.p] at hp
  rw [around_eq,v.B,v.r] at hr
  simp only [add_mul,mul_assoc,wt_sum,wt_factor]
  linarith only [hp,mul_le_mul_of_nonneg_left hr hk]

theorem parts (i : Fin n) : deg G P i+deg G R i = deg G X i := by
  rw [← deg_add,v.total]

theorem inside_parts (i : Fin n) (hi : 0 < P i) : deg G R i = deg G X i := by
  have ht := v.parts i
  rw [v.indep.deg_zero hi,zero_add] at ht
  exact ht

theorem onP (k : ℝ) :
    wt P (fun i => (deg G P i+k*deg G R i)*deg G X i) =
      wt P (fun i => k*deg G X i^2) := by
  refine wt_eq v.hp fun i hi => ?_
  rw [v.indep.deg_zero hi,v.inside_parts i hi]
  ring

theorem split_tangents (d a b : ℝ) :
    0 ≤ wt P (fun i => (d*deg G X i)^2) + tangent (d*z.S) z.p a ∧
    0 ≤ wt R (fun i => (deg G P i+d*deg G R i)^2) + tangent (z.S+2*d*z.X) z.r b := by
  have h1 := tangent_bound v.hp (fun i => d*deg G X i) a
  rw [wt_factor,wt_deg,v.S,v.p] at h1
  have h2 := tangent_bound v.hr (fun i => deg G P i+d*deg G R i) b
  rw [wt_sum,wt_factor,wt_deg,wt_deg,cross_symm G R P,v.S',cross_self,v.Xcost,v.r] at h2
  have hm : d*(2*z.X) = 2*d*z.X := by ring
  rw [hm] at h2
  exact ⟨h1,h2⟩


end View
end Small
end

end BDH
