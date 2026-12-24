import Conjectures.ArxivProblems.BalancedDenseHalf.Gap
import Conjectures.ArxivProblems.BalancedDenseHalf.Frame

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

namespace Large
variable {D : Profile n} {u g : ℝ}

structure Params (G : SimpleGraph (Fin n)) (P D : Profile n) (u g : ℝ) : Prop where
  ulo : 0 ≤ u
  uhi : u ≤ 1
  glo : 0 ≤ g
  ghi : g ≤ 1/3
  cut : 2*g+u ≤ 3/2
  hu : cross G P D = u*mass P*mass D
  hg : cost G D = g*mass D^2

namespace Frame

variable (f : Frame G W P X D)
include f

theorem cut_line (hu : cross G P D = u*mass P*mass D)
    (hg : cost G D = g*mass D^2) : 2*g+u ≤ 3/2 := by
  obtain ⟨i,_,hm⟩ := best f.ppos (deg G D)
  have hh := wt_upper (f := deg G D) f.hp hm
  rw [wt_deg,hu] at hh
  have hx : u*mass D ≤ deg G D i := le_of_mul_le_mul_right (by linarith only [hh]) f.ppos
  let Y := nb G D i
  let Z := rest G D i
  have hy : 0 ≤ Y := nb_nn G f.hd i
  have hz : 0 ≤ Z := rest_nn G f.hd i
  have hsum : Y+Z = D := nb_rest G D i
  have hs : mass D = mass Y + mass Z := by rw [← mass_add,hsum]
  have he : cost G D = cost G Y + cost G Z + cross G Y Z := by rw [← cost_add,hsum]
  have hb : cost G Y ≤ mass Y^2/4 := (triangle f.bad.free D i).bound hy
  have hc := (cross_bound G hz hz).2
  rw [cross_self] at hc
  have hd := (cross_bound G hy hz).2
  have hl : cost G D ≤ mass D^2/2-mass Y^2/4 := by
    rw [hs]
    linarith
  change u*mass D ≤ mass Y at hx
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos f.dpos)
  linarith only [hg,hl,sq_nonneg (mass D-mass Y),mul_le_mul_of_nonneg_right hx f.dpos.le]

theorem params : ∃ u g : ℝ, Params G P D u g := by
  have ht := mul_pos f.ppos f.dpos
  have hs := sq_pos_of_pos f.dpos
  have hc := cross_bound G f.hp f.hd
  let u := cross G P D/(mass P*mass D)
  let g := cost G D/(mass D^2)
  have hu : cross G P D = u*mass P*mass D := by
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ ht.ne').symm
  have hg : cost G D = g*mass D^2 := (div_mul_cancel₀ _ hs.ne').symm
  refine ⟨u,g,div_nonneg hc.1 ht.le,(div_le_one ht).mpr hc.2,
    div_nonneg (cost_nn G f.hd) hs.le,?_,f.cut_line hu hg,hu,hg⟩
  apply (div_le_iff₀ hs).mpr
  linarith [turan G f.hd f.bad.free]

set_option maxHeartbeats 650000 in
theorem trial (pr : Params G P D u g) :
    Trial (mass P) (mass X) (mass D) (cost G X) u g := by
  intro z hz hz' hc
  obtain ⟨a,ha,ha',he⟩ := trim f.hp (a := 1/2-z) (by linarith [f.dsmall]) (by linarith)
  obtain ⟨b,hb,hb',hbz⟩ := trim f.hd (a := z) (by linarith [f.high]) hz'
  have hn := mix_nn f.hp f.hd ha hb
  have ha0 := sub_nonneg.mpr ha'
  have hb0 := sub_nonneg.mpr hb'
  have hr := add_nonneg f.hx (mix_nn f.hp f.hd ha0 hb0)
  have hsum : (a • P+b • D)+(X+((1-a) • P+(1-b) • D)) = W := by
    rw [← f.total,sub_smul,sub_smul,one_smul,one_smul]
    abel
  have hm : mass (a • P+b • D) = 1/2 := by rw [mass_add,mass_scale,mass_scale,he,hbz]; ring
  have hcost : cost G (a • P+b • D) ≤ target := by
    rw [cost_add,cost_scale,cost_scale,cross_scale,cross_scale_right,f.indep.zero,pr.hu,pr.hg]
    apply le_trans _ hc
    rw [← he,← hbz]
    exact le_of_eq (by ring)
  have hbad := f.bad.fail _ _ hn hr hsum hm hcost
  rw [cost_add,cost_add,cost_scale,cost_scale, f.indep.zero,cross_scale,
    cross_scale_right,cross_add_right,cross_scale_right,cross_scale_right,
    cross_symm G X P,cross_symm G X D,pr.hu,pr.hg] at hbad
  have hp := f.missP
  have hd := f.missD
  unfold hole at hp hd
  rw [pr.hu] at hp
  rw [pr.hg] at hd
  have hp' := mul_le_mul_of_nonneg_left hp ha0
  have hd' := mul_le_mul_of_nonneg_left hd hb0
  have hal : (1-a)*mass P = z-(1/2-mass P) := by linarith
  have hbl : (1-b)*mass D = mass D-z := by linarith
  have ho : target < cost G X + ((1-a)*mass P + (1-b)*mass D)*mass X
      - (1-a)*mass P*(b*mass D)*u -
        (mass D^2-(b*mass D)^2)*g := by
    linarith only [hbad,hp',hd']
  rw [hal,hbl,hbz] at ho
  have heq : z-(1/2-mass P)+(mass D-z) = 1/2-mass X := by linarith [f.sum]
  rw [heq] at ho
  linarith only [ho]

end Frame
end Large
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

namespace Large
variable {A B D : Profile n} {a : ℝ}

structure Tiles (G : SimpleGraph (Fin n)) (X A B : Profile n) : Prop where
  ha : 0 ≤ A
  hb : 0 ≤ B
  sub : A+B ≤ X
  ia : Indep G A
  ib : Indep G B
  gain : Gains (mass X) (cost G X) (cross G A B)

theorem Tiles.left (t : Tiles G X A B) : A ≤ X :=
  le_trans (le_add_of_nonneg_right t.hb) t.sub

theorem Tiles.right (t : Tiles G X A B) : B ≤ X :=
  le_trans (le_add_of_nonneg_left t.ha) t.sub

namespace Frame
variable (f : Frame G W P X D)
include f

theorem cheapBase : target < cost G X + mass X*(1/2-mass X) := by
  obtain ⟨u,g,h⟩ := f.params
  have ha : 0 ≤ 1/2-mass P := by linarith [f.high]
  have hb : 1/2-mass P ≤ mass D := by linarith [f.upperX,f.sum]
  have he : (1/2-(1/2-mass P))*(1/2-mass P)*u+(1/2-mass P)^2*g ≤ target := by
    have hp := f.ppos
    have h1 := mul_le_mul_of_nonneg_left h.uhi (mul_nonneg hp.le ha)
    have h2 := mul_le_mul_of_nonneg_left h.ghi (sq_nonneg (1/2-mass P))
    unfold target
    nlinarith [f.low]
  have hh := f.trial h _ le_rfl hb he
  have hq := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hb 2)) h.glo
  linarith only [hh,hq]

theorem positive : 0 < cost G X := by
  have hh := f.cheapBase
  unfold target at hh
  linarith [sq_nonneg (mass X-1/4)]

theorem fits_side (hi : Indep G A) (ha : 0 ≤ A) (hle : A ≤ X) (hc : a ≤ 13/20) :
    mass A+a*mass D ≤ 1/2 := by
  have hx := f.xpos
  have hd := f.dpos
  have hm : mass X+mass D ≤ 63/100 := by linarith [f.sum,f.low]
  have ht : 13/20*mass D*mass X ≤ target := by
    unfold target
    nlinarith [sq_nonneg (mass X-mass D)]
  have hu := hi.estimate ha hle
  have hl := f.cheapBase
  apply le_of_mul_le_mul_right _ hx
  linarith only [hl,hu,ht,mul_le_mul_of_nonneg_right hc (mul_pos hd hx).le]

theorem select (t : Tiles G X A B) (he : Eligible (mass P) (mass X)) :
    ∃ u g a : ℝ, Params G P D u g ∧ 0 ≤ a ∧ a ≤ 13/20 ∧
      Curve (margin (mass X) (cost G X) (cross G A B)) (mass D) (cost G D) u a := by
  obtain ⟨u,g,r⟩ := f.params
  rw [r.hg]
  obtain ⟨a,ha,hb,hc⟩ := parameter he f.upperX.le
    (show mass D = 1 - mass P - mass X by linarith [f.sum])
    r.ulo r.uhi r.glo r.ghi r.cut (f.tri.bound f.hx) (f.trial r) t.gain
  exact ⟨u,g,a,r,ha,hb,hc⟩

end Frame

structure Pos where
  k : ℝ
  w : ℝ
  s : ℝ

namespace Pos
variable (q : Pos)

def tile (A B : Profile n) : Profile n := (q.k+1) • A + (q.k-1) • B

def shift (A B P D : Profile n) (a : ℝ) : Profile n :=
  q.tile A B + (q.s • P + (a*q.w) • D)

def lin (G : SimpleGraph (Fin n)) (W A B P D : Profile n) (a : ℝ) :=
  cross G (q.shift A B P D a) W - 2*q.k*cost G W

structure On (G : SimpleGraph (Fin n)) (P X D A B : Profile n) (a : ℝ) : Prop where
  k0 : -1 ≤ q.k
  k1 : q.k ≤ 1
  w0 : q.k-1 ≤ q.w
  w1 : q.w ≤ q.k+1
  mark : hole G (q.tile A B) P = q.w * hole G X P
  total : mass (q.shift A B P D a) = q.k

def Valid : Prop := q.k-1 ≤ q.s ∧ q.s ≤ q.k+1

def mix (r : Pos) (t : ℝ) : Pos :=
  ⟨(1-t)*q.k+t*r.k,(1-t)*q.w+t*r.w,(1-t)*q.s+t*r.s⟩

end Pos
end Large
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

namespace Large
variable {A B D : Profile n} {a : ℝ} {q r : Pos} {t : ℝ}

theorem meet_zero {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*x+t*y = 0 := by
  rcases hx.eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  have hp : 0 < x-y := by linarith
  exact ⟨x/(x-y),div_nonneg hx hp.le,(div_le_one hp).mpr (by linarith),
    by field_simp; ring⟩

theorem mix_lt {x y a b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hl : x ≤ a) (hr : y ≤ b) :
    (1-t)*x+t*y ≤ (1-t)*a+t*b :=
  (add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hr ht))

namespace Pos

theorem mix_shift (q r : Pos) (A B P D : Profile n) (a t : ℝ) :
    (q.mix r t).shift A B P D a =
      (1-t) • q.shift A B P D a + t • r.shift A B P D a := by
  funext i
  simp only [mix,shift,tile,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem mix_lin (q r : Pos) (G : SimpleGraph (Fin n)) (W A B P D : Profile n) (a t : ℝ) :
    (q.mix r t).lin G W A B P D a =
      (1-t)*q.lin G W A B P D a + t*r.lin G W A B P D a := by
  unfold lin
  rw [mix_shift,cross_add,cross_scale,cross_scale]
  simp only [mix]
  ring

theorem On.mix (hq : q.On G P X D A B a) (hr : r.On G P X D A B a) (ht : 0 ≤ t)
    (ht' : t ≤ 1) : (q.mix r t).On G P X D A B a := by
  constructor
  · simp only [Pos.mix]; linarith only [mix_lt ht ht' hq.k0 hr.k0]
  · simp only [Pos.mix]; linarith only [mix_lt ht ht' hq.k1 hr.k1]
  · simp only [Pos.mix]; linarith only [mix_lt ht ht' hq.w0 hr.w0]
  · simp only [Pos.mix]; linarith only [mix_lt ht ht' hq.w1 hr.w1]
  · have h := hq.mark
    have k := hr.mark
    simp only [tile,Pos.mix,hole_add,hole_scale] at h k ⊢
    linear_combination (1-t)*h+t*k
  · rw [mix_shift,mass_add,mass_scale,mass_scale,hq.total,hr.total]
    rfl

theorem Valid.mix (hq : q.Valid) (hr : r.Valid) (ht : 0 ≤ t)
    (ht' : t ≤ 1) : (q.mix r t).Valid := by
  simp only [Valid,Pos.mix]
  constructor
  · linarith only [mix_lt ht ht' hq.1 hr.1]
  · linarith only [mix_lt ht ht' hq.2 hr.2]

theorem On.ends (hq : q.On G P X D A B a) (hr : r.On G P X D A B a)
    (hk : q.k = 1) (hk' : r.k = -1) (hs : 0 ≤ q.s) (hs' : r.s ≤ 0) :
    (∃ b : Pos, b.On G P X D A B a ∧ b.Valid ∧ (b.k = 1 ∨ b.s = b.k+1)) ∧
    (∃ b : Pos, b.On G P X D A B a ∧ b.Valid ∧ (b.k = -1 ∨ b.s = b.k-1)) := by
  constructor
  · rcases le_total q.s (q.k+1) with h|h
    · exact ⟨q,hq,⟨by linarith,h⟩,Or.inl hk⟩
    obtain ⟨t,ht,ht',he⟩ := meet_zero (x := q.s-q.k-1) (y := r.s-r.k-1)
      (by linarith) (by linarith)
    refine ⟨q.mix r t,hq.mix hr ht ht',?_,Or.inr ?_⟩
    · simp only [Valid,Pos.mix]; constructor <;> linarith only [he]
    · simp only [Pos.mix]; linarith only [he]
  · rcases le_total (r.k-1) r.s with h|h
    · exact ⟨r,hr,⟨h,by linarith⟩,Or.inl hk'⟩
    obtain ⟨t,ht,ht',he⟩ := meet_zero (x := q.s-q.k+1) (y := r.s-r.k+1)
      (by linarith) (by linarith)
    refine ⟨q.mix r t,hq.mix hr ht ht',?_,Or.inr ?_⟩
    · simp only [Valid,Pos.mix]; constructor <;> linarith only [he]
    · simp only [Pos.mix]; linarith only [he]

end Pos
end Large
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

namespace Large
variable {A B D : Profile n} {a : ℝ} {q r : Pos} {t : ℝ}

theorem hole_mono (G : SimpleGraph (Fin n)) (hle : A ≤ X) (hy : 0 ≤ Y) :
    hole G A Y ≤ hole G X Y := by
  have h := hole_nn G (sub_nonneg.mpr hle) hy
  have hh := hole_add G A (X-A) Y
  rw [add_sub_cancel] at hh
  linarith

theorem Tiles.marked (b : Tiles G X A B) (hy : 0 ≤ Y) {k : ℝ}
    (hk : -1 ≤ k) (hk' : k ≤ 1) :
    ∃ w : ℝ, k-1 ≤ w ∧ w ≤ k+1 ∧
      (k+1)*hole G A Y + (k-1)*hole G B Y = w*hole G X Y := by
  have ha := hole_nn G b.ha hy
  have hb := hole_nn G b.hb hy
  have h1 := hole_mono G b.left hy
  have h2 := hole_mono G b.right hy
  have hp : 0 ≤ k+1 := by linarith
  have hn : k-1 ≤ 0 := by linarith
  have he := ha.trans h1
  rcases he.eq_or_lt with h|h
  · refine ⟨0,hn,hp,?_⟩
    rw [show hole G A Y = 0 by linarith,show hole G B Y = 0 by linarith]
    ring
  refine ⟨((k+1)*hole G A Y+(k-1)*hole G B Y)/hole G X Y,
    (le_div_iff₀ h).mpr ?_,(div_le_iff₀ h).mpr ?_,(div_mul_cancel₀ _ h.ne').symm⟩
  · exact (mul_le_mul_of_nonpos_left h2 hn).trans (le_add_of_nonneg_left (mul_nonneg hp ha))
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hn hb)).trans
      (mul_le_mul_of_nonneg_left h1 hp)

namespace Frame
variable (f : Frame G W P X D) (b : Tiles G X A B)
include f b

theorem start {k : ℝ} (hk : -1 ≤ k) (hk' : k ≤ 1) (a : ℝ) :
    ∃ q : Pos, q.On G P X D A B a ∧ q.k = k := by
  obtain ⟨w,hl,hu,he⟩ := b.marked f.hp hk hk'
  let s := (k-((k+1)*mass A+(k-1)*mass B)-a*w*mass D)/mass P
  refine ⟨⟨k,w,s⟩,⟨hk,hk',hl,hu,?_,?_⟩,rfl⟩
  · simpa only [Pos.tile,hole_add,hole_scale] using he
  · simp only [Pos.shift,Pos.tile,mass_add,mass_scale,s,div_mul_cancel₀ _ f.ppos.ne']
    ring

theorem endpoints (hc : 0 ≤ a) (hc' : a ≤ 13/20) :
    (∃ q : Pos, q.On G P X D A B a ∧ q.Valid ∧ (q.k = 1 ∨ q.s = q.k+1)) ∧
    (∃ q : Pos, q.On G P X D A B a ∧ q.Valid ∧ (q.k = -1 ∨ q.s = q.k-1)) := by
  obtain ⟨q,hq,hk⟩ := f.start b (by norm_num : (-1:ℝ) ≤ 1) le_rfl a
  obtain ⟨r,hr,hk'⟩ := f.start b le_rfl (by norm_num : (-1:ℝ) ≤ 1) a
  have h0 := hq.total
  have h1 := hr.total
  simp only [Pos.shift,Pos.tile,mass_add,mass_scale,hk,hk'] at h0 h1
  apply hq.ends hr hk hk'
  · apply nonneg_of_mul_nonneg_left _ f.ppos
    have hv := mul_le_mul_of_nonneg_right (show q.w ≤ 2 by linarith [hq.w1]) (mul_nonneg hc f.dpos.le)
    linarith only [hv,h0,f.fits_side b.ia b.ha b.left hc']
  · apply nonpos_of_mul_nonpos_left _ f.ppos
    have hv := mul_le_mul_of_nonneg_right (show -2 ≤ r.w by linarith [hr.w0]) (mul_nonneg hc f.dpos.le)
    linarith only [hv,h1,f.fits_side b.ib b.hb b.right hc']

end Frame
end Large
end

end BDH
