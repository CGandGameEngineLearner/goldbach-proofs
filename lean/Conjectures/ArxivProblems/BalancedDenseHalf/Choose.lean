import Conjectures.ArxivProblems.BalancedDenseHalf.Generic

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

def take (A Y : Profile n) (f t : ℝ) := f • A+t • Y

theorem take_mass (A Y : Profile n) (f t : ℝ) :
    mass (take A Y f t) = f*mass A+t*mass Y := by rw [take,mass_add,mass_scale,mass_scale]

theorem take_cost (G : SimpleGraph (Fin n)) (A Y : Profile n) (f t : ℝ) :
    cost G (take A Y f t) = f^2*cost G A+t^2*cost G Y+f*t*(mass A*mass Y-hole G A Y) := by
  rw [take,cost_add,cost_scale,cost_scale,cross_scale,cross_scale_right,hole]
  ring

theorem difference (G : SimpleGraph (Fin n)) (W U : Profile n) :
    cost G (W-U)-cost G U = cost G W-cross G U W := by
  rw [cost_sub,cross_symm]; ring

def bal (z : State) (l w f t : ℝ) :=
  z.e-z.H+z.s*(z.c-2*(z.c*t))-z.xi*(1-t)-f*(l-w)

structure Portion (z : State) (b f t : ℝ) : Prop where
  f0 : 0 ≤ f
  f1 : f ≤ 1
  t0 : 0 ≤ t
  t1 : t ≤ 1
  size : f*b+t*z.c = 1/2

structure Balanced (z : State) (b w x l : ℝ) : Prop where
  part : Portion z b z.f z.t
  room : 0 ≤ b-z.a
  slope : 0 ≤ (z.U*b-l+w)*z.c-z.xi*b
  left : 0 ≤ z.onLeft x w
  right : 0 ≤ z.onRight x w l
  xeq : z.f*b = z.a
  zero : z.balance l w = 0

namespace View
variable (v : View G W X Y P R z)
include v

theorem take_split {f t : ℝ} (ha : 0 ≤ A) (hle : A ≤ X) (h : Portion z (mass A) f t) :
    0 ≤ take A Y f t ∧ take A Y f t ≤ W ∧ mass (take A Y f t) = 1/2 := by
  refine ⟨mix_nn ha v.hy h.f0 h.t0,?_,?_⟩
  · rw [← v.all]
    exact add_le_add ((down ha h.f1).trans hle) (down v.hy h.t1)
  · rw [take_mass,v.c,h.size]

theorem take_gap {f t : ℝ} (A : Profile n) (h : f*mass A+t*z.c = 1/2) :
    cost G (W-take A Y f t)-cost G (take A Y f t) =
    bal z (cross G A X) (hole G A Y) f t := by
  have he := v.pivot.exterior
  rw [v.d,v.c,v.xi] at he
  rw [difference,take,cross_add,cross_scale,cross_scale,he,v.revenue,v.E]
  unfold bal State.E
  rw [State.d]
  have hc : z.s+z.c = 1/2 := by unfold State.c; ring
  linarith only [congrArg (fun m => m*z.c) h,
    congrArg (fun m => m*t*z.c) hc]

theorem full_Y (ha : 0 ≤ A) (hle : A ≤ X) (hs : z.s ≤ mass A) :
    ∃ u : ℝ, Portion z (mass A) u 1 ∧
      bal z (cross G A X) (hole G A Y) u 1 < 0 := by
  obtain ⟨u,hu,hu',he⟩ := trim ha v.s0.le hs
  have hh : Portion z (mass A) u 1 :=
    ⟨hu,hu',zero_le_one,le_rfl,by rw [he,State.c]; ring⟩
  refine ⟨u,hh,?_⟩
  rw [← v.take_gap A hh.size]
  obtain ⟨hl,hr,hm⟩ := v.take_split ha hle hh
  have heq : W-take A Y u 1 = X-u • A := by rw [← v.all,take,one_smul]; abel
  have hn : 0 ≤ W-take A Y u 1 := sub_nonneg.mpr hr
  have ht := v.tri.sub hn (show W-take A Y u 1 ≤ X by rw [heq]; exact sub_le_self _ (smul_nonneg hu ha))
  have hsize : mass (W-take A Y u 1) = 1/2 := by rw [mass_sub,v.bad.unit,hm]; ring
  have hc := v.bad.tri hn hl (sub_add_cancel _ _) hsize ht
  have hd := ht.bound hn
  rw [hsize] at hd
  unfold target at hc
  linarith

theorem start_X (ha : 0 ≤ A) (hle : A ≤ X) (hs : 1/2 ≤ mass A) :
    ∃ u : ℝ, Portion z (mass A) u 0 ∧
      0 ≤ bal z (cross G A X) (hole G A Y) u 0 := by
  obtain ⟨u,hu,hu',he⟩ := trim ha (by norm_num : (0:ℝ) ≤ 1/2) hs
  have hh : Portion z (mass A) u 0 := ⟨hu,hu',le_rfl,zero_le_one,by rw [he]; ring⟩
  refine ⟨u,hh,?_⟩
  rw [← v.take_gap A hh.size]
  obtain ⟨hl,hr,hm⟩ := v.take_split ha hle hh
  have ht := v.tri.sub hl (show take A Y u 0 ≤ X by
    rw [take,zero_smul,add_zero]; exact (down ha hu').trans hle)
  have hc := v.bad.tri hl (sub_nonneg.mpr hr) (add_sub_cancel _ _) hm ht
  have hd := ht.bound hl
  rw [hm] at hd
  unfold target at hc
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

variable {A B C : Profile n} {q : ℝ}

theorem mix_number {u a b : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 ≤ (1-u)*a+u*b ∧ (1-u)*a+u*b ≤ 1 := by
  have hl := Large.mix_lt hu hu' ha hb
  have hr := Large.mix_lt hu hu' ha' hb'
  constructor <;> linarith

theorem zero_exists {b l w f t r : ℝ} (h : Portion z b f t) (hh : 0 ≤ bal z l w f t)
    (hr : Portion z b r 1) (hd : bal z l w r 1 < 0) :
    ∃ y s : ℝ, Portion z b y s ∧ bal z l w y s = 0 := by
  obtain ⟨u,hu,hu',he⟩ := Large.meet_zero hh hd.le
  obtain ⟨h1,h2⟩ := mix_number hu hu' h.f0 h.f1 hr.f0 hr.f1
  obtain ⟨h3,h4⟩ := mix_number hu hu' h.t0 h.t1 hr.t0 hr.t1
  refine ⟨_,_,⟨h1,h2,h3,h4,?_⟩,?_⟩
  · linear_combination (1-u)*h.size+u*hr.size
  · unfold bal at he ⊢
    linear_combination he

theorem downwards {b l w f t r : ℝ} (h : Portion z b f t) (hh : bal z l w f t = 0)
    (hr : Portion z b r 1) (hd : bal z l w r 1 < 0) (hb : 0 < b) :
    0 ≤ (z.U*b-l+w)*z.c-z.xi*b := by
  have hk : 0 < (1-t)*((z.U*b-l+w)*z.c-z.xi*b) := by
    have he : (1-t)*((z.U*b-l+w)*z.c-z.xi*b) =
        b*(bal z l w f t-bal z l w r 1) := by
      unfold bal State.U
      linear_combination (l-w)*h.size-(l-w)*hr.size
    rw [he,hh]
    exact mul_pos hb (sub_pos.mpr hd)
  exact (pos_of_mul_pos_right hk (sub_nonneg.mpr h.t1)).le

namespace View
variable (v : View G W X Y P R z)
include v

theorem equal_side (ha : 0 ≤ A) (hle : A ≤ X)
    (h : Portion z (mass A) z.f z.t)
    (he : bal z (cross G A X) (hole G A Y) z.f z.t = 0)
    (hs : z.s ≤ mass A) :
    Balanced z (mass A) (hole G A Y) (cost G A) (cross G A X) := by
  obtain ⟨r,hr,hd⟩ := v.full_Y ha hle hs
  have hb := downwards h he hr hd (v.s0.trans_le hs)
  have eq : z.f * mass A = z.a := by
    unfold State.a State.y
    linarith [h.size]
  have hx : 0 ≤ mass A-z.a := sub_nonneg.mpr (eq ▸ mul_le_of_le_one_left (mass_nn ha) h.f1)
  have hv := (v.take_gap A h.size).trans he
  obtain ⟨hl,hr',hm⟩ := v.take_split ha hle h
  have hh : target < cost G (take A Y z.f z.t) := by
    by_contra! ht
    have hu := v.bad.fail _ _ hl (sub_nonneg.mpr hr') (add_sub_cancel _ _) hm ht
    linarith only [hu,ht,hv]
  have hc : 0 ≤ z.onLeft (cost G A) (hole G A Y) := by
    rw [take_cost,v.c,v.H] at hh
    rw [State.onLeft,← eq,State.y]
    linarith only [hh]
  refine ⟨h,hx,hb,hc,?_,eq,he⟩
  have ht : z.onRight (cost G A) (hole G A Y) (cross G A X) =
      z.onLeft (cost G A) (hole G A Y)+bal z (cross G A X) (hole G A Y) z.f z.t := by
    unfold State.onRight State.onLeft State.gap State.a State.y bal State.c
    ring
  rwa [ht,he,add_zero]

theorem choose_cut {f t : ℝ} (ha : 0 ≤ A) (hle : A ≤ X) (hs : z.s ≤ mass A)
    (h : Portion z (mass A) f t)
    (hh : 0 ≤ bal z (cross G A X) (hole G A Y) f t) :
    ∃ y s : ℝ, Balanced {z with f := y,t := s} (mass A) (hole G A Y)
      (cost G A) (cross G A X) := by
  obtain ⟨r,hr,hd⟩ := v.full_Y ha hle hs
  obtain ⟨y,s,h1,h2⟩ := zero_exists h hh hr hd
  exact ⟨y,s,(v.updated y s).equal_side ha hle
    ⟨h1.f0,h1.f1,h1.t0,h1.t1,h1.size⟩ h2 hs⟩

theorem outside {t : ℝ} (hs : mass A+t*z.c = 1/2)
    (hh : target ≤ cost G (A+t • Y)) :
    0 ≤ z.outside (mass A) (hole G A Y) (cost G A) := by
  rw [cost_add,cost_scale,cross_scale_right,v.H] at hh
  rw [State.outside,hole,v.c,show 1/2-mass A = t*z.c by linarith]
  have ht : 1/2 = mass A + t*z.c := hs.symm
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg z.c),
    congrArg (fun u => u*mass A*z.c^2) ht]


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

open State

def Orientation (z : State) :=
  (z.p ≤ z.s ∧ z.Meets 7373586432) ∨
    (z.s < z.p ∧ ((z.Meets 7373586432 ∧ z.Meets 288230376151711744) ∨
      z.Meets 1178285777708197609472))

namespace View
variable (v : View G W X Y P R z)
include v

theorem feasible {A : Profile n}
    (b : Balanced z (mass A) (hole G A Y) (cost G A) (cross G A X)) :
    z.Ranges :=
  v.ranges b.part.f0 b.part.f1 b.part.t0 b.part.t1

theorem optionR (b : Balanced z (mass R) (hole G R Y) (cost G R) (cross G R X)) :
    z.Meets 7373586432 := by
  rw [v.r,v.N,v.Xcost,v.B] at b
  exact secondRows b.room b.slope b.left b.right (by rw [b.xeq]; linarith)
    b.zero.ge (by rw [b.xeq]; linarith) (by rw [b.zero]; linarith)

theorem optionP (b : Balanced z (mass P) (hole G P Y) (cost G P) (cross G P X))
    (h : 0 ≤ z.outside (mass R) (hole G R Y) (cost G R)) :
    z.Meets 1178285777708197609472 := by
  rw [v.p,v.m,v.indep.zero,v.S] at b
  rw [v.r,v.N,v.Xcost] at h
  exact firstRows h b.room b.slope b.left b.right (by rw [b.xeq]; linarith)
    b.zero.ge (by rw [b.xeq]; linarith) (by rw [b.zero]; linarith)

theorem range_R : z.s ≤ mass R := by
  have hp := v.pcap
  unfold cap at hp
  rw [v.r,State.r,State.d]
  linarith

theorem small_cut (hs : z.p ≤ z.s) :
    ∃ z' : State, View G W X Y P R z' ∧ z'.Ranges ∧ Orientation z' := by
  have hr := v.slice.rlarge v (show mass P ≤ z.s by rw [v.p]; exact hs)
  obtain ⟨u,hu,hp⟩ := v.start_X v.hr v.rsub hr
  obtain ⟨f,t,hf⟩ := v.choose_cut v.hr v.rsub v.range_R hu hp
  have b := v.updated f t
  exact ⟨_,b,b.feasible hf,Or.inl ⟨hs,b.optionR hf⟩⟩

theorem choose : ∃ z' : State, View G W X Y P R z' ∧ z'.Ranges ∧ Orientation z' := by
  rcases le_or_gt z.p z.s with h|h
  · exact v.small_cut h
  have hp : mass P ≤ 1/2 := by rw [v.p]; exact v.pcap.le.trans (by norm_num [cap])
  have hs : z.s ≤ mass P := by rw [v.p]; exact h.le
  obtain ⟨t,ht,ht',he⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t*z.c = 1/2-mass P := by
    rw [← v.c]
    apply trim v.hy (sub_nonneg.mpr hp)
    rw [v.c,State.c]
    linarith
  have hh : Portion z (mass P) 1 t := ⟨zero_le_one,le_rfl,ht,ht',by linarith⟩
  have hr : Portion z (mass R) 1 (1-t) := by
    refine ⟨zero_le_one,le_rfl,sub_nonneg.mpr ht',by linarith,?_⟩
    have ha := v.slice.size
    rw [v.d,State.d] at ha
    unfold State.c at he ⊢
    linarith
  have hs' : P+t • Y+(R+(1-t) • Y) = W := by
    rw [← v.all,← v.total,sub_smul,one_smul]
    abel
  have hg := v.take_gap P hh.size
  rw [take,one_smul,sub_eq_of_eq_add' hs'.symm] at hg
  have hg' := v.take_gap R hr.size
  rw [take,one_smul,sub_eq_of_eq_add hs'.symm] at hg'
  have hl := add_nonneg v.hp (smul_nonneg ht v.hy)
  have hu := add_nonneg v.hr (smul_nonneg (sub_nonneg.mpr ht') v.hy)
  have hm : mass (P+t • Y) = 1/2 := by rw [mass_add,mass_scale,v.c,he]; ring
  rcases le_total (cost G (P+t • Y)) (cost G (R+(1-t) • Y)) with hc|hc
  · have hb : target ≤ cost G (R+(1-t) • Y) := by
      by_contra! hh'
      exact (v.bad.fail _ _ hl hu hs' hm (hc.trans hh'.le)).not_ge hh'.le
    have ho := v.outside (show mass R+(1-t)*z.c = 1/2 by linarith [hr.size]) hb
    obtain ⟨f,y,hf⟩ := v.choose_cut v.hp v.psub hs hh (hg ▸ sub_nonneg.mpr hc)
    have b := v.updated f y
    exact ⟨_,b,b.feasible hf,Or.inr ⟨h,Or.inr (b.optionP hf ho)⟩⟩
  · have hb : target ≤ cost G (P+t • Y) := by
      by_contra! hh'
      exact (v.bad.fail _ _ hl hu hs' hm hh'.le).not_ge (hc.trans hh'.le)
    have ho := v.outside (show mass P+t*z.c = 1/2 by linarith [hh.size]) hb
    rw [v.p,v.m,v.indep.zero] at ho
    obtain ⟨f,y,hf⟩ := v.choose_cut v.hr v.rsub v.range_R hr (hg' ▸ sub_nonneg.mpr hc)
    have b := v.updated f y
    exact ⟨_,b,b.feasible hf,Or.inr ⟨h,Or.inl ⟨b.optionR hf,outsidePRows ho⟩⟩⟩

end View
end Small
end

end BDH
