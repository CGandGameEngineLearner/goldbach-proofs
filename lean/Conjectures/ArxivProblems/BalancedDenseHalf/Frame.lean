import Conjectures.ArxivProblems.BalancedDenseHalf.Clique
import Conjectures.ArxivProblems.BalancedDenseHalf.State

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

theorem target_pos : 0 < target := by norm_num [target]

structure Bad (G : SimpleGraph (Fin n)) (W : Profile n) : Prop where
  nn : 0 ≤ W
  unit : mass W = 1
  free : G.CliqueFree 4
  fail : ∀ L R : Profile n, 0 ≤ L → 0 ≤ R → L+R = W → mass L = 1/2 →
    cost G L ≤ target → target < cost G R

theorem Bad.opposite (h : Bad G W) {L R : Profile n} (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hs : L+R = W) (hm : mass L = 1/2) (hc : cost G R ≤ target) :
    target < cost G L := by
  have hv := h.unit
  rw [← hs,mass_add,hm] at hv
  exact h.fail _ _ hr hl ((add_comm R L).trans hs) (by linarith) hc

theorem Bad.dense (h : Bad G W) : 4*target < cost G W := by
  by_contra! ht
  have hn : 0 ≤ (1/2:ℝ) • W := smul_nonneg (by norm_num) h.nn
  have hs : (1/2:ℝ) • W + (1/2:ℝ) • W = W := by rw [← add_smul]; norm_num
  have he : cost G ((1/2:ℝ) • W) ≤ target := by rw [cost_scale]; linarith
  exact (h.fail _ _ hn hn hs (by rw [mass_scale,h.unit,mul_one]) he).not_ge he

theorem Bad.exists_vertex (h : Bad G W) : Nonempty (Fin n) := by
  obtain ⟨i,_⟩ := pick (show 0 < mass W by rw [h.unit]; norm_num)
  exact ⟨i⟩

theorem Bad.tri (h : Bad G W) {L R : Profile n} (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hs : L+R = W) (hm : mass L = 1/2) (hf : Tri G L) :
    target < cost G R := by
  have hd := hf.bound hl
  rw [hm] at hd
  exact h.fail _ _ hl hr hs hm (hd.trans (by norm_num [target]))

theorem Bad.independent (h : Bad G W) {L R : Profile n}
    (hl : 0 ≤ L) (hr : 0 ≤ R) (hi : Indep G P) (hp : 0 ≤ P)
    (hs : L+(P+R) = W) (hm : mass L = 1/2) (hp' : 37/100 ≤ mass P) :
    target < cost G L := by
  have ht := hi.estimate hp (show P ≤ P+R from le_add_of_nonneg_right hr)
  have hf := h.unit
  rw [← hs,mass_add,hm] at hf
  rw [show mass (P+R) = 1/2 by linarith] at ht
  apply h.opposite hl (add_nonneg hp hr) hs hm
  unfold target
  linarith

def Fractional (G : SimpleGraph (Fin n)) (W : Profile n) : Prop :=
  ∃ L R : Profile n, 0 ≤ L ∧ 0 ≤ R ∧ L+R = W ∧ mass L = 1/2 ∧
    cost G L ≤ target ∧ cost G R ≤ target

theorem fractional_of_good (hW : 0 ≤ W) (hw : mass W = 1) (hg : G.CliqueFree 4)
    (hn : ¬Bad G W) : Fractional G W := by
  by_contra hf
  apply hn
  refine ⟨hW,hw,hg,?_⟩
  intro L R hl hr hs hm hc
  exact lt_of_not_ge fun hh => hf ⟨L,R,hl,hr,hs,hm,hc,hh⟩

def uniform (n : ℕ) : Profile n := fun _ => (n:ℝ)⁻¹

theorem uniform_nn : 0 ≤ uniform n := fun i => by
  change 0 ≤ (n:ℝ)⁻¹
  positivity

theorem uniform_unit (hn : 0 < n) : mass (uniform n) = 1 := by
  simp [mass,uniform,mul_inv_cancel₀,hn.ne']

theorem round_half (hf : Fractional G (uniform n)) :
    ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
      (innerEdges G A : ℝ) ≤ target*n^2+(n:ℝ) ∧
      (innerEdges G Aᶜ : ℝ) ≤ target*n^2+(n:ℝ) := by
  obtain ⟨L,R,hL,hR,hs,hm,hl,hr⟩ := hf
  have hw : mass (uniform n) = 1 := by
    by_cases hn : 0 < n
    · exact uniform_unit hn
    have he : mass L = 0 := by
      have : n = 0 := by omega
      subst n
      simp [mass]
    linarith
  have hn : 0 < n := by
    by_contra! hk
    have : n = 0 := by omega
    subst n
    simp [mass] at hw
  have hs' : ∀ i, ((n:ℝ) • L) i+((n:ℝ) • R) i = 1 := by
    intro i
    rw [← Pi.add_apply,← smul_add,hs]
    simp [uniform,mul_inv_cancel₀,hn.ne']
  have hbox : ∀ i, 0 ≤ ((n:ℝ) • L) i ∧ ((n:ℝ) • L) i ≤ 1 := by
    intro i
    refine ⟨mul_nonneg (by positivity) (hL i),?_⟩
    rw [← hs' i]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hR i))
  have hbal : 2*mass ((n:ℝ) • L) = (n:ℝ) := by rw [mass_scale,hm]; ring
  obtain ⟨A,hA,ha,hb⟩ := Round.fractional_bisection_round n G _ hbox hbal
  have hc : (fun i => 1 - ((n:ℝ) • L) i) = (n:ℝ) • R := by
    funext i
    linarith [hs' i]
  rw [cost_scale] at ha
  rw [hc,cost_scale] at hb
  have ht : ((((n-1)/2:ℕ)):ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  refine ⟨A,hA,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (n:ℝ))]
  · linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg (n:ℝ))]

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
variable {T D : Profile n}

theorem largest (G : SimpleGraph (Fin n)) (ht : 0 ≤ T) :
    ∃ X : Profile n, 0 ≤ X ∧ X ≤ T ∧ Tri G X ∧
      ∀ Y : Profile n, 0 ≤ Y → Y ≤ T → Tri G Y → mass Y ≤ mass X := by
  let f : Finset (Fin n) → Profile n := fun S i => if i ∈ S then T i else 0
  let U := Finset.univ.filter fun S => Tri G (f S)
  have he : (∅ : Finset (Fin n)) ∈ U := by
    simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
    have hf : f ∅ = 0 := by funext i; simp [f]
    rw [hf]
    simpa [Tri] using (SimpleGraph.cliqueFreeOn_empty (G := G) (n := 3)).mpr (by decide)
  obtain ⟨S,hs,hm⟩ := U.exists_max_image (fun A => mass (f A)) ⟨_,he⟩
  refine ⟨f S,?_,?_,(Finset.mem_filter.mp hs).2,?_⟩
  · intro i
    change 0 ≤ if i ∈ S then T i else 0
    split
    · exact ht i
    · exact le_rfl
  · intro i
    unfold f
    split
    · exact le_rfl
    · exact ht i
  intro Y _ hy ht'
  let A := Finset.univ.filter fun i => Y i ≠ 0
  have ha : A ∈ U := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,SimpleGraph.CliqueFreeOn.subset G ?_ ht'⟩
    intro i hi
    change (if i ∈ A then T i else 0) ≠ 0 at hi
    split at hi
    · rename_i hi'
      exact (Finset.mem_filter.mp hi').2
    · contradiction
  refine le_trans (mass_mono ?_) (hm A ha)
  intro i
  by_cases h : Y i = 0
  · simp [A,f,h]
  · simpa [A,f,h] using hy i

structure Frame (G : SimpleGraph (Fin n)) (W P X D : Profile n) : Prop where
  bad : Bad G W
  hp : 0 ≤ P
  hx : 0 ≤ X
  hd : 0 ≤ D
  total : P+(X+D) = W
  indep : Indep G P
  tri : Tri G X
  bound : ∀ i, deg G (X+D) i ≤ mass X
  low : 37/100 ≤ mass P
  high : mass P ≤ 77/200

theorem makeFrame (bad : Bad G W) (hp : 0 ≤ P) (hle : P ≤ W)
    (hi : Indep G P) (hl : 37/100 ≤ mass P) (hu : mass P ≤ 77/200) :
    ∃ X D : Profile n, Frame G W P X D := by
  have ht := sub_nonneg.mpr hle
  obtain ⟨X,hx,hx',htx,hm⟩ := largest G ht
  refine ⟨X,W-P-X,bad,hp,hx,sub_nonneg.mpr hx',?_,hi,htx,?_,hl,hu⟩
  · rw [add_sub_cancel,add_sub_cancel]
  intro i
  rw [add_sub_cancel]
  exact hm (nb G (W-P) i) (nb_nn G ht i) (nb_le G ht i) (triangle bad.free _ i)

namespace Frame
variable (f : Frame G W P X D)
include f

theorem sum : mass P+(mass X+mass D) = 1 := by
  rw [← mass_add,← mass_add,f.total,f.bad.unit]

theorem ppos : 0 < mass P := lt_of_lt_of_le (by norm_num) f.low

theorem hits {i : Fin n} (hi : 0 < P i) : deg G W i ≤ mass X := by
  rw [← f.total,deg_add,f.indep.deg_zero hi,zero_add]
  exact f.bound i

theorem missP : cross G P D ≤ hole G P X := by
  have hh := wt_upper (f := deg G (X+D)) f.hp (fun i _ => f.bound i)
  rw [wt_deg,cross_add_right] at hh
  unfold hole
  linarith

theorem missD : 2*cost G D ≤ hole G D X := by
  have hh := wt_upper (f := deg G (X+D)) f.hd (fun i _ => f.bound i)
  rw [wt_deg,cross_add_right,cross_self] at hh
  unfold hole
  linarith

theorem upper : cost G W ≤ mass X-3*(mass X)^2/4 := by
  have hp := f.missP
  have hd := f.missD
  unfold hole at hp hd
  rw [cross_symm G D] at hd
  have hh := congrArg (fun s => s * mass X) f.sum
  rw [← f.total,cost_add,cost_add,cross_add_right,f.indep.zero]
  linarith only [f.tri.bound f.hx, cost_nn G f.hd,hp,hd,hh]

theorem lowerX : 7/20 ≤ mass X := by
  have hc := lt_of_lt_of_le f.bad.dense f.upper
  unfold target at hc
  by_contra! hh
  nlinarith

theorem upperX : mass X < 1/2 := by
  by_contra! hu
  obtain ⟨a,ha,hb,hc⟩ := trim f.hx (by norm_num : (0:ℝ) ≤ 1/2) hu
  have hl := smul_nonneg ha f.hx
  have hr := add_nonneg (sub_nonneg.mpr (down f.hx hb)) f.hd
  have hs : a • X+(P+(X-a • X+D)) = W := by rw [← f.total]; abel
  have hm : mass (a • X) = 1/2 := by rw [mass_scale,hc]
  have ht := f.bad.independent hl hr f.indep f.hp hs hm f.low
  have he := (f.tri.sub hl (down f.hx hb)).bound hl
  rw [hm] at he
  unfold target at ht
  linarith

theorem xpos : 0 < mass X := lt_of_lt_of_le (by norm_num) f.lowerX
theorem dpos : 0 < mass D := by linarith [f.sum,f.upperX,f.high]
theorem dsmall : mass D ≤ 7/25 := by linarith [f.sum,f.lowerX,f.low]

end Frame
end Large
end

end BDH
