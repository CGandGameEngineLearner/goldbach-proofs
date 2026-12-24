import Conjectures.ArxivProblems.BalancedDenseHalf.Endcuts
import Conjectures.ArxivProblems.BalancedDenseHalf.Four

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

theorem product_ok {k s w : ℝ} (hk : -1 ≤ k) (hk' : k ≤ 1)
    (hs : k-1 ≤ s) (hs' : s ≤ k+1) (hw : k-1 ≤ w) (hw' : w ≤ k+1) :
    0 ≤ 1-k^2+s*w := by
  rcases le_total 0 s with h|h
  · linarith only [mul_le_mul_of_nonneg_left hw h,
      mul_le_mul_of_nonpos_right hs' (sub_nonpos.mpr hk')]
  · linarith only [mul_le_mul_of_nonpos_left hw' h,
      mul_le_mul_of_nonneg_right hs (show 0 ≤ k+1 by linarith)]

theorem debit_ok {k w : ℝ} (hk : -1 ≤ k) (hk' : k ≤ 1)
    (hw : k-1 ≤ w) (hw' : w ≤ k+1) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    0 ≤ 1-k^2+a*debit k w := by
  have ht : 0 ≤ 1-k^2+debit k w := by
    unfold debit
    rcases le_total ((k-1)*w) ((k+1)*w) with h|h
    · rw [min_eq_left h]
      exact product_ok hk hk' le_rfl (by linarith) hw hw'
    · rw [min_eq_right h]
      exact product_ok hk hk' (by linarith) le_rfl hw hw'
  have h0 : 0 ≤ 1-k^2 := by nlinarith
  linarith only [mul_nonneg ha ht,mul_nonneg (sub_nonneg.mpr ha') h0]

theorem debit_le {k w z : ℝ} (hz : k-1 ≤ z) (hz' : z ≤ k+1) :
    debit k w ≤ z*w := by
  rcases le_total 0 w with h|h
  · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hz h)
  · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hz' h)

namespace Pos

theorem tile_cost (q : Pos) (b : Tiles G X A B) :
    cost G (q.tile A B) = -(1-q.k^2)*cross G A B := by
  rw [tile,cost_add,cost_scale,cost_scale,b.ia.zero,b.ib.zero,cross_scale,cross_scale_right]
  ring

namespace On
variable (h : q.On G P X D A B a)
include h

theorem Dloss (f : Frame G W P X D) (b : Tiles G X A B)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    2*cost G D*(1-q.k^2+a*debit q.k q.w) ≤
      (1-q.k^2)*hole G X D+a*q.w*hole G (q.tile A B) D := by
  have hc := debit_ok h.k0 h.k1 h.w0 h.w1 ha ha'
  have hd := f.missD
  rw [hole_symm] at hd
  obtain ⟨y,hy,hy',he⟩ := b.marked f.hd h.k0 h.k1
  have h0 := mul_le_mul_of_nonneg_right hd hc
  have h1 := mul_le_mul_of_nonneg_right (debit_le (w := q.w) hy hy')
    (mul_nonneg ha (hole_nn G f.hx f.hd))
  rw [tile,hole_add,hole_scale,hole_scale,he]
  linarith only [h0,h1]

theorem Ploss (f : Frame G W P X D) (v : q.Valid) :
    (1-q.k^2+q.s*q.w)*cross G P D ≤
      (1-q.k^2)*hole G X P+q.s*hole G (q.tile A B) P := by
  have hp := f.missP
  rw [hole_symm] at hp
  rw [h.mark]
  have hu := product_ok h.k0 h.k1 v.1 v.2 h.w0 h.w1
  linarith only [mul_le_mul_of_nonneg_left hp hu]

theorem charge {u g : ℝ} (f : Frame G W P X D) (b : Tiles G X A B)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hu : Params G P D u g) (v : q.Valid) :
    (1-q.k^2)*cost G W+cost G (q.shift A B P D a) ≤
    raw (mass X) (cost G X) (cross G A B) (mass P) (mass D) (cost G D)
      u a q.k q.w q.s (mass P*q.s+mass D*a*q.w) := by
  have hd := h.Dloss f b ha ha'
  have hp := h.Ploss f v
  have hz := h.total
  rw [shift,mass_add,mass_add,mass_scale,mass_scale] at hz
  have hm : mass P+mass D = 1-mass X := by linarith [f.sum]
  unfold hole at hd hp
  unfold raw shift
  rw [← f.total,cost_add,cost_add,f.indep.zero,cross_add_right,cross_symm G P X,
    cost_add,q.tile_cost b,cost_add,cost_scale,cost_scale,f.indep.zero,
    cross_scale,cross_scale_right,cross_add_right,cross_scale_right,cross_scale_right]
  rw [hu.hu] at hp ⊢
  rw [← hm]
  have ht : mass (q.tile A B) = q.k-(mass P*q.s+mass D*a*q.w) := by linarith
  rw [ht] at hd hp
  linarith only [hd,hp]

theorem weighted {u g : ℝ} (f : Frame G W P X D) (b : Tiles G X A B)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hu : Params G P D u g)
    (hc : Curve (margin (mass X) (cost G X) (cross G A B)) (mass D) (cost G D) u a)
    (v : q.Valid) :
    (1-q.k^2)*cost G W+cost G (q.shift A B P D a) ≤ 4*target :=
  (h.charge f b ha ha' hu v).trans (hc.bound f.dpos.le (cost_nn G f.hd) hu.ulo ha ha'
    h.k0 h.k1 h.w0 (by rw [add_comm]; exact h.w1) rfl)

end On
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

def first (W Z : Profile n) (k : ℝ) : Profile n := (1/2:ℝ) • (Z+(1-k) • W)
def last (W Z : Profile n) (k : ℝ) : Profile n := (1/2:ℝ) • ((k+1) • W-Z)

theorem sides_sum (W Z : Profile n) (k : ℝ) : first W Z k + last W Z k = W := by
  funext i
  simp only [first,last,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem first_mass {Z : Profile n} {k : ℝ} (hw : mass W = 1)
    (hz : mass Z = k) : mass (first W Z k) = 1/2 := by
  rw [first,mass_scale,mass_add,mass_scale,hw,hz]
  ring

theorem last_mass {Z : Profile n} {k : ℝ} (hw : mass W = 1)
    (hz : mass Z = k) : mass (last W Z k) = 1/2 := by
  rw [last,mass_scale,mass_sub,mass_scale,hw,hz]
  ring

theorem sides_eval (G : SimpleGraph (Fin n)) (W Z : Profile n) (k : ℝ) :
    2*(cost G (first W Z k)-cost G (last W Z k)) = cross G Z W-2*k*cost G W ∧
    2*(1+k)*cost G (first W Z k)+2*(1-k)*cost G (last W Z k) =
      (1-k^2)*cost G W+cost G Z := by
  rw [first,last,cost_scale,cost_scale,cost_add,cost_sub,cost_scale,cost_scale,
    cross_scale_right,cross_scale,cross_symm G W Z]
  constructor <;> ring

namespace Pos.On

variable (h : q.On G P X D A B a)
include h

theorem range (ha : 0 ≤ a) (ha' : a ≤ 1) :
    q.k-1 ≤ a*q.w ∧ a*q.w ≤ q.k+1 := by
  have hk := h.k0
  have hk' := h.k1
  constructor
  · linarith [mul_le_mul_of_nonneg_left h.w0 ha,mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hk')]
  · linarith [mul_le_mul_of_nonneg_left h.w1 ha,
      mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ q.k+1 by linarith)]

theorem first_le (f : Frame G W P X D) (b : Tiles G X A B) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ((1-q.k+q.s)/2) • P ≤ first W (q.shift A B P D a) q.k := by
  have ht : first W (q.shift A B P D a) q.k =
      ((1-q.k+q.s)/2) • P +
      (A + ((1-q.k)/2) • (X-(A+B)) + ((1-q.k+a*q.w)/2) • D) := by
    rw [← f.total]
    funext i
    simp only [first,Pos.shift,Pos.tile,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [ht]
  have hk := h.k1
  have hr := (h.range ha ha').1
  exact le_add_of_nonneg_right (add_nonneg
    (add_nonneg b.ha (smul_nonneg (by linarith) (sub_nonneg.mpr b.sub)))
    (smul_nonneg (by linarith) f.hd))

theorem last_le (f : Frame G W P X D) (b : Tiles G X A B) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ((q.k+1-q.s)/2) • P ≤ last W (q.shift A B P D a) q.k := by
  have ht : last W (q.shift A B P D a) q.k =
      ((q.k+1-q.s)/2) • P +
      (B + ((q.k+1)/2) • (X-(A+B)) + ((q.k+1-a*q.w)/2) • D) := by
    rw [← f.total]
    funext i
    simp only [last,Pos.shift,Pos.tile,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [ht]
  have hk := h.k0
  have hr := (h.range ha ha').2
  exact le_add_of_nonneg_right (add_nonneg
    (add_nonneg b.hb (smul_nonneg (by linarith) (sub_nonneg.mpr b.sub)))
    (smul_nonneg (by linarith) f.hd))

theorem legal (f : Frame G W P X D) (b : Tiles G X A B)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (v : q.Valid) :
    0 ≤ first W (q.shift A B P D a) q.k ∧ 0 ≤ last W (q.shift A B P D a) q.k :=
  ⟨le_trans (smul_nonneg (by linarith [v.1]) f.hp) (h.first_le f b ha ha'),
   le_trans (smul_nonneg (by linarith [v.2]) f.hp) (h.last_le f b ha ha')⟩

end Pos.On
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

def Effective (G : SimpleGraph (Fin n)) (W A B P D : Profile n) (a : ℝ) (q : Pos) :=
  (1-q.k^2)*cost G W+cost G (q.shift A B P D a) ≤ 4*target

namespace Pos.On
variable (h : q.On G P X D A B a) (f : Frame G W P X D) (b : Tiles G X A B)
  (ha : 0 ≤ a) (ha' : a ≤ 1) (v : q.Valid) (hw : Effective G W A B P D a q)
include h f b ha ha' v hw

theorem left_sign (he : q.k = 1 ∨ q.s = q.k+1) :
    q.lin G W A B P D a < 0 := by
  let Z := q.shift A B P D a
  obtain ⟨hl,hr⟩ := h.legal f b ha ha' v
  have hm := first_mass f.bad.unit h.total
  obtain ⟨hd,hq⟩ := sides_eval G W Z q.k
  change (1-q.k^2)*cost G W+cost G Z ≤ 4*target at hw
  have hc : cost G (first W Z q.k) ≤ target := by
    rcases he with he|he
    · have ht := hq.trans_le hw
      rw [he] at ht ⊢
      linarith
    have hp := h.first_le f b ha ha'
    rw [he,show (1-q.k+(q.k+1))/2 = 1 by ring,one_smul] at hp
    have hn := f.indep.estimate f.hp hp
    rw [hm] at hn
    unfold target
    linarith [f.low]
  have ht := f.bad.fail _ _ hl hr (sides_sum W Z q.k) hm hc
  change cross G Z W-2*q.k*cost G W < 0
  rw [← hd]
  exact mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (hc.trans_lt ht))

theorem right_sign (he : q.k = -1 ∨ q.s = q.k-1) :
    0 < q.lin G W A B P D a := by
  let Z := q.shift A B P D a
  obtain ⟨hl,hr⟩ := h.legal f b ha ha' v
  have hm := last_mass f.bad.unit h.total
  obtain ⟨hd,hq⟩ := sides_eval G W Z q.k
  change (1-q.k^2)*cost G W+cost G Z ≤ 4*target at hw
  have hc : cost G (last W Z q.k) ≤ target := by
    rcases he with he|he
    · have ht := hq.trans_le hw
      rw [he] at ht ⊢
      linarith
    have hp := h.last_le f b ha ha'
    rw [he,show (q.k+1-(q.k-1))/2 = 1 by ring,one_smul] at hp
    have hn := f.indep.estimate f.hp hp
    rw [hm] at hn
    unfold target
    linarith [f.low]
  have ht := f.bad.fail _ _ hr hl ((add_comm _ _).trans (sides_sum W Z q.k)) hm hc
  change 0 < cross G Z W-2*q.k*cost G W
  rw [← hd]
  exact mul_pos (by norm_num) (sub_pos.mpr (hc.trans_lt ht))

theorem unequal : q.lin G W A B P D a ≠ 0 := by
  let Z := q.shift A B P D a
  obtain ⟨hl,hr⟩ := h.legal f b ha ha' v
  obtain ⟨hd,hq⟩ := sides_eval G W Z q.k
  intro he
  change cross G Z W-2*q.k*cost G W = 0 at he
  change (1-q.k^2)*cost G W+cost G Z ≤ 4*target at hw
  have hc : cost G (first W Z q.k) = cost G (last W Z q.k) := by linarith only [hd,he]
  rw [hc] at hq
  have hh : cost G (last W Z q.k) ≤ target := by linarith only [hq,hw]
  exact (f.bad.fail _ _ hl hr (sides_sum W Z q.k) (first_mass f.bad.unit h.total)
    (hc.trans_le hh)).not_ge hh

end Pos.On

theorem Frame.refute (f : Frame G W P X D) (b : Tiles G X A B)
    (he : Eligible (mass P) (mass X)) : False := by
  obtain ⟨u,g,a,hp,ha,hb,hc⟩ := f.select b he
  have hu : a ≤ 1 := by linarith
  obtain ⟨⟨q,hq,vq,eq⟩,⟨r,hr,vr,er⟩⟩ := f.endpoints b ha hb
  have hj := hq.left_sign f b ha hu vq (hq.weighted f b ha hu hp hc vq) eq
  have hk := hr.right_sign f b ha hu vr (hr.weighted f b ha hu hp hc vr) er
  obtain ⟨t,ht,ht',h0⟩ := meet_zero hk.le hj.le
  have hh := hr.mix hq ht ht'
  have vv := vr.mix vq ht ht'
  exact hh.unequal f b ha hu vv (hh.weighted f b ha hu hp hc vv)
    ((Pos.mix_lin _ _ _ _ _ _ _ _ _ _).trans h0)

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

theorem best_link (hx : 0 ≤ X) (he : 0 < cost G X) :
    ∃ i j, 0 < X i ∧ 0 < X j ∧ G.Adj i j ∧
    ∀ a b, 0 < X a → 0 < X b → G.Adj a b → rect G X a b ≤ rect G X i j := by
  let S := Finset.univ.filter fun p : Fin n × Fin n =>
    0 < X p.1 ∧ 0 < X p.2 ∧ G.Adj p.1 p.2
  have hn : S.Nonempty := by
    by_contra he'
    have hh : links G X (fun _ _ => 1) ≤ 0*(2*cost G X) :=
      links_upper G hx fun i j hi hj hij =>
        (he' ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj,hij⟩⟩).elim
    rw [links_const] at hh
    linarith
  obtain ⟨⟨i,j⟩,hm,hh⟩ := S.exists_max_image (fun p => rect G X p.1 p.2) hn
  obtain ⟨hi,hj,hij⟩ := (Finset.mem_filter.mp hm).2
  exact ⟨i,j,hi,hj,hij,fun a b ha hb hab =>
    hh (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hb,hab⟩)⟩

theorem cover_link (hx : 0 ≤ X) (ht : Tri G X) {i j : Fin n}
    (hi : 0 < X i) (hj : 0 < X j) (hij : G.Adj i j) :
    around G X i+around G X j ≤ cost G X + rect G X i j := by
  have hh := cost_nn G (sub_nonneg.mpr (ht.disjoint hx hi hj hij))
  rw [cost_sub,cost_add,(ht.neighbor hi).zero,(ht.neighbor hj).zero,
    cross_symm G X,cross_add] at hh
  unfold around rect
  linarith

theorem tiles_exist (hx : 0 ≤ X) (ht : Tri G X)
    (hp : 0 < mass X) (he : 0 < cost G X) :
    ∃ A B : Profile n, Large.Tiles G X A B := by
  obtain ⟨i,j,hi,hj,hij,h⟩ := best_link hx he
  refine ⟨nb G X i,nb G X j,nb_nn G hx _,nb_nn G hx _,ht.disjoint hx hi hj hij,
    ht.neighbor hi,ht.neighbor hj,?_,?_⟩
  · have hh := links_upper G (F := rect G X) hx h
    exact le_of_mul_le_mul_right ((Flag.rectangle_avg hx ht hp).trans hh) (by positivity)
  · have hh : links G X (fun a b => around G X a + around G X b) ≤
        (cost G X+rect G X i j)*(2*cost G X) := by
      refine links_upper G hx fun a b ha hb hab => ?_
      exact (cover_link hx ht ha hb hab).trans (add_le_add_right (h a b ha hb hab) _)
    rw [links_sum,links_around,links_flip,links_around] at hh
    change 8*(cost G X)^2 ≤ (rect G X i j+cost G X)*(mass X)^2
    apply le_of_mul_le_mul_right _ he
    linarith only [walk_lower G hx hp,mul_le_mul_of_nonneg_right hh (sq_nonneg (mass X))]

namespace Bad

variable (h : Bad G W)
include h

theorem independent_caps (hp : 0 ≤ P) (hle : P ≤ W) (hi : Indep G P) :
    mass P < cap ∧
    (37/100 ≤ mass P → ∀ i, 0 < P i → deg G W i < 11/25) ∧
    (19/50 ≤ mass P → ∀ i, 0 < P i → deg G W i < 43/100) := by
  have excl (p : ℝ) (hl : 37/100 ≤ p) (hu : p ≤ 77/200) (hc : p ≤ mass P)
      (hf : ∀ x : ℝ, 7/20 ≤ x → (∀ i, 0 < P i → deg G W i ≤ x) → Large.Eligible p x) :
      False := by
    obtain ⟨t,ht,ht',he⟩ := trim hp (by linarith : 0 ≤ p) hc
    have hp' : mass (t • P) = p := by rw [mass_scale,he]
    obtain ⟨A,D,f⟩ := Large.makeFrame h (smul_nonneg ht hp) ((down hp ht').trans hle)
      (hi.scale t) (by rwa [hp']) (by rwa [hp'])
    obtain ⟨B,C,b⟩ := tiles_exist f.hx f.tri f.xpos f.positive
    refine f.refute b ?_
    rw [hp']
    refine hf _ f.lowerX fun i hpi => f.hits ?_
    have ht0 : 0 < t := lt_of_le_of_ne ht (by intro hz; rw [← hz,zero_mul] at he; linarith)
    exact mul_pos ht0 hpi
  refine ⟨lt_of_not_ge (fun hc => excl cap (by norm_num [cap]) le_rfl hc
    (fun x hx _ => Or.inl ⟨rfl,hx⟩)),?_,?_⟩
  · intro hm i hpi
    exact lt_of_not_ge fun hh => excl _ le_rfl (by norm_num) hm
      (fun x _ hf => Or.inr (Or.inr ⟨rfl,hh.trans (hf i hpi)⟩))
  · intro hm i hpi
    exact lt_of_not_ge fun hh => excl _ (by norm_num) (by norm_num) hm
      (fun x _ hf => Or.inr (Or.inl ⟨rfl,hh.trans (hf i hpi)⟩))

end Bad
end

end BDH
