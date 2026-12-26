import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part02HorizontalLocal
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part04SeamCoefficients
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part05HorizonPosAxis
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part08DupJumpAxis
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part17CaseFrameModel

/- EqualMixedStep -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.EqPair

variable {m : Twin} {k l : ℝ}

private theorem mixed_strict_gap {a b w : ℝ} (hab : a < b) (hw : 0 < w)
    (hb : 0 < b) (ha : a < w) :
    rel a - rel b < rel (a-w) - rel (b-w) := by
  rw [rel_of_nonneg hb.le, rel_of_nonpos (sub_nonpos.mpr ha.le)]
  rcases le_total a 0 with f | f <;> rcases le_total b w with g | g
  · rw [rel_of_nonpos f,rel_of_nonpos (sub_nonpos.mpr g)]
    linarith only [hb]
  · rw [rel_of_nonpos f,rel_of_nonneg (sub_nonneg.mpr g)]
    linarith only [hw]
  · rw [rel_of_nonneg f,rel_of_nonpos (sub_nonpos.mpr g)]
    linarith only [hab]
  · rw [rel_of_nonneg f,rel_of_nonneg (sub_nonneg.mpr g)]
    linarith only [ha]

variable (h : m.EqPair k l)
include h

theorem mixed_pos_extreme (hu : m.u.s = 1) (hv : m.v.s = -1) (x : X)
    (hw : 0 < m.u.w x) (hs : m.S x < m.Ap x) :
    peak5 x = m.Ap x ∨ peak5 x = m.S x := by
  have hp := mixed_plus hu hv x
  have hm := h.mixed_minus hu hv x
  have he := mixed_S hu hv x
  have hab : m.u.g x < m.v.g x := by linarith only [hs,he]
  by_cases hv0 : m.v.g x ≤ 0
  · left
    rw [rel_of_nonpos hv0,rel_of_nonpos (hab.le.trans hv0)] at hp
    rw [rel_of_nonpos (sub_nonpos.mpr (hv0.trans hw.le)),
        rel_of_nonpos (sub_nonpos.mpr (hab.le.trans (hv0.trans hw.le)))] at hm
    linarith only [hp,hm,m.p_nonneg x,m.q_nonneg x]
  by_cases hu1 : m.u.w x ≤ m.u.g x
  · right
    rw [rel_of_nonneg (hw.le.trans hu1),rel_of_nonneg (le_of_not_ge hv0)] at hp
    rw [rel_of_nonneg (sub_nonneg.mpr hu1),
        rel_of_nonneg (sub_nonneg.mpr (hu1.trans hab.le))] at hm
    linarith only [hp,hm,he,m.p_nonneg x,m.q_nonneg x]
  have hgap := mixed_strict_gap hab hw (lt_of_not_ge hv0) (lt_of_not_ge hu1)
  linarith only [hgap,hp,hm,m.p_nonneg x,m.q_nonneg x]

theorem mixed_extreme (hu : m.u.s = 1) (hv : m.v.s = -1) (x : X)
    (hx : m.u.w x * (m.S x - m.Ap x) < 0) :
    peak5 x = m.Ap x ∨ peak5 x = m.S x := by
  rcases mul_neg_iff.mp hx with ⟨a,b⟩ | ⟨a,b⟩
  · exact h.mixed_pos_extreme hu hv x a (sub_neg.mp b)
  have hf := h.flip.mixed_pos_extreme hu hv x
    (by rw [flipBoth_w, LinearMap.neg_apply]; exact neg_pos.mpr a)
    (by rw [flipBoth_S,flipBoth_Ap]; exact sub_pos.mp b)
  rw [flipBoth_S,flipBoth_Ap] at hf
  exact hf.symm

theorem mixed_low (hu : m.u.s = 1) (hv : m.v.s = -1) (i : Fin 5)
    (hs : peak5 (-e5 i) < m.S (-e5 i)) :
    peak5 (-e5 i) = m.Ap (-e5 i) ∧ m.u.g (-e5 i) = 0 ∧
    m.v.g (-e5 i) < 0 ∧ 0 ≤ m.u.w (-e5 i) := by
  have ha := (h.mixed_axis hu hv i).resolve_right hs.ne
  have hz := h.mixed_zero hu hv i hs
  have hvn : m.v.g (-e5 i) < 0 := by linarith only [mixed_S hu hv (-e5 i),ha,hz,hs]
  refine ⟨ha,hz,hvn,?_⟩
  by_contra! hw
  have hm := h.mixed_minus hu hv (-e5 i)
  rw [hz,zero_sub,rel_of_nonneg (neg_nonneg.mpr hw.le)] at hm
  rcases le_total (m.v.g (-e5 i) - m.u.w (-e5 i)) 0 with e | e
  · rw [rel_of_nonpos e] at hm
    linarith only [ha,hw,hm,m.q_nonneg (-e5 i)]
  · rw [rel_of_nonneg e] at hm
    linarith only [ha,hvn,hm,m.q_nonneg (-e5 i)]

theorem mixed_jet (hu : m.u.s = 1) (hv : m.v.s = -1) (i : Fin 5)
    (hs : peak5 (-e5 i) < m.S (-e5 i)) (hw : 0 < m.u.w (-e5 i)) :
    ∃ j k : Fin 5, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      Jet m.Ap (-e5 i) (fun x => max (x j) (x k)) := by
  obtain ⟨_,hz,hvn,_⟩ := h.mixed_low hu hv i hs
  have hn : peak5 =ᶠ[𝓝 (-e5 i)] (fun x => m.Ap x + rel (-m.N x)) := by
    have wc := m.u.w.continuous_of_finiteDimensional
    have pu : m.u.g (-e5 i) < m.u.w (-e5 i) := hz.trans_lt hw
    filter_upwards [m.u.sh.cont.continuousAt.eventually_lt wc.continuousAt pu,
      m.v.sh.cont.continuousAt.eventually_lt wc.continuousAt (hvn.trans hw)] with x a b
    rw [h.mixed_minus hu hv,rel_of_nonpos (sub_nonpos.mpr a.le),
        rel_of_nonpos (sub_nonpos.mpr b.le),add_zero,sub_zero]
    rfl
  obtain ⟨A,ja,sa⟩ := m.shAp.jet (-e5 i)
  obtain ⟨N,jn,sn⟩ := m.shN.neg.jet (-e5 i)
  have hj := (Jet.peak5_neg_e i).congr hn
  have he : -m.N (-e5 i) = 0 := by
    by_contra hne
    have sh := sa.add (sn.relJet_of_ne hne)
    have eq := hj.unique (ja.add jn.rectify)
    exact peak4_not_min_slice (drop5 i) (mixed_drop_full i) sh sh
      (fun u => (congrFun eq u).trans (min_self _).symm)
  have hq := hj.unique (ja.add (jn.rel_of_zero he))
  have fa (u : X) : fullPeak (drop5 i u) = max (A u) (A u + N u) := by
    have e : fullPeak (drop5 i u) = A u + rel (N u) := congrFun hq u
    rw [e,rel,← max_add_add_left,add_zero]
  obtain ⟨π,hA,_⟩ := peak4_max_pairs_slice (drop5 i) (mixed_drop_full i) sa (sa.add sn) fa
  refine ⟨i.succAbove (π 0),i.succAbove (π 1),i.succAbove_ne _,i.succAbove_ne _,
    by simp,?_⟩
  rw [funext hA] at ja
  exact ja

end MaxFive.Twin.EqPair
end
end

/- EqualMixedLine -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.MixedLine

def curvature (f : X → ℝ) (z v : X) (t : ℝ) :=
  f (z + t • v) + f (z + t • (-v)) - 2 * f z

theorem avoid (a : Form X) (z q : X) (hq : a q ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a (z + t • q) ≠ 0 := by
  by_cases hz : a z = 0
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [map_add, hz, zero_add, map_smul, smul_eq_mul]
    exact mul_ne_zero (show 0 < t from ht).ne' hq
  exact ((Jet.lin a).tendsto q).eventually_ne hz

private theorem curve_linear {f : X → ℝ} {z : X} {a : Form X}
    (h : Jet f z (fun x => a x)) (v : X) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, curvature f z v t = 0 := by
  filter_upwards [h v,h (-v)] with t hp hn
  rw [curvature,hp,hn,map_neg]
  ring

private theorem curve_ridge {a : Form X} {z : X} (hz : a z ≠ 0) (v : X) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, curvature (fun x => |a x|) z v t = 0 := by
  rcases hz.lt_or_gt with h | h
  · exact curve_linear (a := -a) ((Jet.lin a).abs_of_neg h) v
  · exact curve_linear (a := a) ((Jet.lin a).abs_of_pos h) v

/-- Near a line in direction q, the second difference at a general point
is exactly the second difference of the directional derivative at q. -/
private theorem curve_jet {f D : X → ℝ} {q : X} (hf : Shallow f) (hd : Jet f q D)
    (z v : X) : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
    curvature f (z + t • q) v r = curvature D z v r := by
  induction hf generalizing D with
  | lin a =>
    rw [hd.unique (Jet.lin a)]
    exact Eventually.of_forall fun t => by
      filter_upwards [curve_linear (z := z + t • q) (Jet.lin a) v,
        curve_linear (z := z) (Jet.lin a) v] with r h k
      exact h.trans k.symm
  | ridge a =>
    by_cases ha : a q = 0
    · rw [hd.unique ((Jet.lin a).abs_of_zero ha)]
      exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
        simp only [curvature,map_add,map_smul,ha,smul_zero,add_zero]
    have hz : ∀ᶠ r : ℝ in 𝓝[>] 0, curvature D z v r = 0 := by
      rcases lt_or_gt_of_ne ha with h | h
      · rw [hd.unique ((Jet.lin a).abs_of_neg h)]
        exact curve_linear (a := -a) (Jet.lin (-a)) v
      · rw [hd.unique ((Jet.lin a).abs_of_pos h)]
        exact curve_linear (Jet.lin a) v
    filter_upwards [avoid a z q ha] with t ht
    filter_upwards [curve_ridge ht v,hz] with r h k
    exact h.trans k.symm
  | add ha hb ih ik =>
    obtain ⟨A,ja,_⟩ := ha.jet q
    obtain ⟨B,jb,_⟩ := hb.jet q
    rw [hd.unique (ja.add jb)]
    filter_upwards [ih ja,ik jb] with t h k
    filter_upwards [h,k] with r h k
    simp only [curvature] at h k ⊢
    linarith only [h,k]
  | mul c ha ih =>
    obtain ⟨A,ja,_⟩ := ha.jet q
    rw [hd.unique (ja.mul c)]
    filter_upwards [ih ja] with t h
    filter_upwards [h] with r h
    simp only [curvature] at h ⊢
    linear_combination c*h

theorem linear_on_line {f : X → ℝ} {q z : X} {i j : Fin 5} (hf : Shallow f)
    (hd : Jet f q (fun x => max (x i) (x j))) (hz : z i ≠ z j) (v : X) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      f (z + t • q + r • v) + f (z + t • q + r • (-v)) = 2 * f (z + t • q) := by
  let a : Form X := LinearMap.proj i
  let b : Form X := LinearMap.proj j
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, curvature (fun x => max (x i) (x j)) z v r = 0 := by
    rcases hz.lt_or_gt with p | p
    · exact curve_linear (a := b) ((Jet.lin a).max_right (Jet.lin b) p) v
    · exact curve_linear (a := a) ((Jet.lin a).max_left (Jet.lin b) p) v
  filter_upwards [curve_jet hf hd z v] with t ht
  filter_upwards [ht,h] with r p q
  exact sub_eq_zero.mp (p.trans q)

end MaxFive.Twin.MixedLine
end
end

/- EqualMixedFrame -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.MixedLine

def ends (a b : ℝ) := (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1)

namespace ends
variable {a b : ℝ}

theorem neg (h : ends a b) : ends (-a) (-b) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [ends]

theorem peak (h : ends a b) : max a b = 1 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num

theorem sum (h : ends a b) : a + b = 0 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring

theorem outside (h : ends a b) {r : ℝ} (hl : -1 < r) (hr : r < 1) :
    r + rel (a - r) + rel (b - r) = 1 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rw [rel_of_nonneg (sub_nonneg.mpr hr.le),rel_of_nonpos (sub_nonpos.mpr hl.le)] <;> ring

end ends

structure Seam (π : Equiv.Perm (Fin 5)) (x : X) : Prop where
  p : ends (x (π 0)) (x (π 1))
  q : ends (x (π 2)) (x (π 3))
  low : -1 < x (π 4)
  high : x (π 4) < 1

def drift (π : Equiv.Perm (Fin 5)) : X := fun i => ![0,0,1,1,0] (π.symm i)

private def corner (π : Equiv.Perm (Fin 5)) (b : ℝ) : X :=
  fun i => ![1,-1,b,-b,0] (π.symm i)

variable {π : Equiv.Perm (Fin 5)} {x : X}

theorem Seam.neg (h : Seam π x) : Seam π (-x) :=
  ⟨h.p.neg,h.q.neg,by simpa using neg_lt_neg h.high,by simpa using neg_lt_neg h.low⟩

theorem Seam.shift (h : Seam π x) (s : ℝ) :
    peak5 (x + s • drift π) = max 1 (1+s) ∧
    (x + s • drift π) (π 2) + (x + s • drift π) (π 3) = 2*s := by
  rw [SliceCore.peak_perm π]
  have d0 : drift π (π 0) = 0 := by simp [drift]
  have d1 : drift π (π 1) = 0 := by simp [drift]
  have d2 : drift π (π 2) = 1 := by simp [drift]
  have d3 : drift π (π 3) = 1 := by simp [drift]
  have d4 : drift π (π 4) = 0 := by simp [drift]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,d0,d1,d2,d3,d4,mul_zero,mul_one,add_zero,
    h.p.peak,max_add_add_right,h.q.peak]
  exact ⟨max_eq_left (h.high.le.trans (le_max_left _ _)),by linarith only [h.q.sum]⟩

theorem Seam.outer (h : Seam π x) {f : X → ℝ}
    (hf : ∀ y, f y = y (π 4) + rel (y (π 0)-y (π 4)) + rel (y (π 1)-y (π 4)))
    (s : ℝ) : f (x + s • drift π) = 1 := by
  rw [hf]
  simpa [drift] using h.p.outside h.low h.high

theorem Seam.near_vertical (h : Seam π x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Seam π (x + t • (-e5 (π 4))) := by
  let a : Form X := LinearMap.proj (π 4)
  have hc := (Jet.lin (z := x) a).tendsto (-e5 (π 4))
  filter_upwards [hc.eventually_const_lt h.low,hc.eventually_lt_const h.high] with t l u
  refine ⟨?_,?_,l,u⟩
  · simpa [e5,π.injective.eq_iff] using h.p
  · simpa [e5,π.injective.eq_iff] using h.q

private theorem corner_separates (π : Equiv.Perm (Fin 5)) {i j : Fin 5} (h : i ≠ j) :
    corner π 1 i ≠ corner π 1 j ∨ corner π (-1) i ≠ corner π (-1) j := by
  obtain ⟨a,rfl⟩ := π.surjective i
  obtain ⟨b,rfl⟩ := π.surjective j
  simp only [corner,Equiv.symm_apply_apply,Ne,π.injective.eq_iff] at h ⊢
  revert h
  fin_cases a <;> fin_cases b <;> norm_num

theorem choose_seam (π : Equiv.Perm (Fin 5)) {i j : Fin 5} (h : i ≠ j) (w : Form X) :
    ∃ z : X, Seam π z ∧ z i ≠ z j ∧ 0 ≤ w z := by
  have hex : ∃ z : X, Seam π z ∧ z i ≠ z j := by
    rcases corner_separates π h with p | p
    · exact ⟨corner π 1,by constructor <;> norm_num [ends,corner],p⟩
    · exact ⟨corner π (-1),by constructor <;> norm_num [ends,corner],p⟩
  obtain ⟨z,hz,ne⟩ := hex
  rcases le_total 0 (w z) with p | p
  · exact ⟨z,hz,ne,p⟩
  · exact ⟨-z,hz.neg,by simpa using ne,by simpa using p⟩

end MaxFive.Twin.MixedLine
end
end

/- EqualMixedPeak -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.EqPair
open MixedLine

variable {m : Twin} {k l : ℝ}

theorem mixed_v_nonneg (hu : m.u.s = 1) (hv : m.v.s = -1) (x : X)
    (hs : peak5 x = m.S x) (ha : m.Ap x < peak5 x) : 0 ≤ m.v.g x := by
  by_contra! hx
  have hp := mixed_plus hu hv x
  rw [rel_of_nonpos hx.le] at hp
  rcases le_total (m.u.g x) 0 with a | a
  · rw [rel_of_nonpos a] at hp
    linarith only [hp,m.p_nonneg x,ha]
  · rw [rel_of_nonneg a] at hp
    linarith only [hp,m.p_nonneg x,hs,hx,mixed_S hu hv x]

theorem mixed_v_nonpos (hu : m.u.s = 1) (hv : m.v.s = -1) (x : X)
    (ha : peak5 x = m.Ap x) (hs : m.S x < peak5 x) : m.v.g x ≤ 0 := by
  by_contra! hx
  have hp := mixed_plus hu hv x
  rw [rel_of_nonneg hx.le] at hp
  rcases le_total (m.u.g x) 0 with a | a
  · rw [rel_of_nonpos a] at hp
    linarith only [hp,m.p_nonneg x,ha,hx]
  · rw [rel_of_nonneg a] at hp
    linarith only [hp,m.p_nonneg x,hs,mixed_S hu hv x]

variable (h : m.EqPair k l)
include h

theorem mixed_above (hu : m.u.s = 1) (hv : m.v.s = -1) (x : X)
    (hw : 0 < m.u.w x) (hs : m.S x < peak5 x) : peak5 x = m.Ap x := by
  have ha : m.S x < m.Ap x :=
    (lt_max_iff.mp (hs.trans_le (h.mixed_le hu hv x))).resolve_right (lt_irrefl _)
  exact (h.mixed_pos_extreme hu hv x hw ha).resolve_right hs.ne'

variable {π : Equiv.Perm (Fin 5)} {x : X}
variable (hu : m.u.s = 1) (hv : m.v.s = -1)
variable (hS : ∀ y, m.S y = y (π 4) + rel (y (π 0)-y (π 4)) + rel (y (π 1)-y (π 4)))
include hu hv hS

private theorem mixed_rise (hx : MixedLine.Seam π x) (hw : 0 < m.u.w x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, m.Ap (x + r • drift π) = 1 + r := by
  filter_upwards [eventually_mem_nhdsWithin,
    ((Jet.lin (z := x) m.u.w).tendsto (drift π)).eventually_const_lt hw] with r hr e
  have hp : 1 < 1+r := lt_add_of_pos_right _ (show 0 < r from hr)
  have hp' := (hx.shift r).1.trans (max_eq_right hp.le)
  exact (h.mixed_above hu hv _ e ((hx.outer hS r).trans_lt (hp.trans_eq hp'.symm))).symm.trans hp'

omit h in
private theorem mixed_v_zero (hx : MixedLine.Seam π x)
    (ha : ∀ᶠ r : ℝ in 𝓝[>] 0, m.Ap (x + r • drift π) = 1 + r ∧
      m.Ap (x + (-r) • drift π) = 1-r) : m.v.g x = 0 := by
  obtain ⟨D,hj,_⟩ := m.v.sh.jet x
  apply le_antisymm
  · apply le_of_tendsto ((hj.tendsto (drift π)))
    filter_upwards [ha,eventually_mem_nhdsWithin] with r h hr
    have hp : 1 < 1+r := lt_add_of_pos_right _ (show 0 < r from hr)
    have hq := (hx.shift r).1.trans (max_eq_right hp.le)
    exact mixed_v_nonpos hu hv _ (hq.trans h.1.symm) ((hx.outer hS r).trans_lt (hp.trans_eq hq.symm))
  · apply ge_of_tendsto (hj.tendsto (-(drift π)))
    filter_upwards [ha,eventually_mem_nhdsWithin] with r h hr
    rw [smul_neg,← neg_smul]
    have hp : 1 + -r < 1 := by linarith only [show 0 < r from hr]
    have hq := (hx.shift (-r)).1.trans (max_eq_left hp.le)
    exact mixed_v_nonneg hu hv _ (hq.trans (hx.outer hS _).symm)
      (h.2.trans_lt (by rw [hq]; exact sub_lt_self _ (show 0 < r from hr)))

theorem mixed_collision (hL : ∀ y, m.L y = y (π 2) + y (π 3))
    (hx : MixedLine.Seam π x) (hw : 0 < m.u.w x)
    (he : ∀ᶠ r : ℝ in 𝓝[>] 0, m.Ap (x + r • drift π) + m.Ap (x + r • (-drift π)) =
      2*m.Ap x) : m.v.toGate.b x = 0 := by
  have hr := h.mixed_rise hu hv hS hx hw
  obtain ⟨_,hj,_⟩ := m.shAp.jet x
  have hx₁ : m.Ap x = 1 := by
    have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hs : Tendsto (fun r : ℝ => 1+r) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add ht
    exact tendsto_nhds_unique (hj.tendsto (drift π)) (hs.congr' (hr.mono fun _ e => e.symm))
  have ha : ∀ᶠ r : ℝ in 𝓝[>] 0, m.Ap (x + r • drift π) = 1+r ∧
      m.Ap (x + (-r) • drift π) = 1-r := by
    filter_upwards [hr,he] with r h e
    rw [smul_neg,← neg_smul] at e
    exact ⟨h, by linarith only [h,e,hx₁]⟩
  have hb : ∀ᶠ r : ℝ in 𝓝[>] 0, m.Ap (-x + r • drift π) = 1+r ∧
      m.Ap (-x + (-r) • drift π) = 1-r := by
    have hodd (r : ℝ) : m.Ap (x + r • drift π) - m.Ap (-x + (-r) • drift π) = 2*r := by
      rw [neg_smul,← neg_add, h.oddA, hL, (hx.shift r).2]
    filter_upwards [ha] with r e
    have d := hodd (-r)
    rw [neg_neg] at d
    constructor <;> linarith only [d,hodd r,e.1,e.2]
  rw [m.v.toGate.b_apply, mixed_v_zero hu hv hS hx ha, mixed_v_zero hu hv hS hx.neg hb, sub_zero]

end MaxFive.Twin.EqPair
end
end

/- EqualMixed -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.EqPair
open MixedLine

variable {m : Twin} {k l : ℝ}

/-- An exposed outer pair is impossible for two opposite output signs. -/
theorem no_mixed (h : m.EqPair k l) (π : Equiv.Perm (Fin 5))
    (hu : m.u.s = 1) (hv : m.v.s = -1) (hz : m.u.w (e5 (π 4)) ≠ 0)
    (hL : ∀ x, m.L x = x (π 2) + x (π 3))
    (hS : ∀ x, m.S x = x (π 4) + rel (x (π 0)-x (π 4)) + rel (x (π 1)-x (π 4))) :
    False := by
  have hlow : peak5 (-e5 (π 4)) < m.S (-e5 (π 4)) := by
    rw [peak5_neg_e,hS]
    norm_num [e5,π.injective.eq_iff,rel]
  obtain ⟨ha,_,hn,hw⟩ := h.mixed_low hu hv _ hlow
  have hp : 0 < m.u.w (-e5 (π 4)) := lt_of_le_of_ne hw (by intro a; apply hz; simpa using a.symm)
  have he : m.Ap (e5 (π 4)) = 0 := by
    have e := h.oddA (e5 (π 4))
    rw [hL,← ha,peak5_neg_e] at e
    simpa [e5,π.injective.eq_iff] using e
  have hb : m.v.toGate.b (-e5 (π 4)) ≠ 0 := by
    have hs : peak5 (e5 (π 4)) = m.S (e5 (π 4)) := by
      rw [peak5_e,hS]
      norm_num [e5,π.injective.eq_iff,rel]
    have d := mixed_v_nonneg hu hv _ hs (by rw [he,peak5_e]; exact zero_lt_one)
    rw [m.v.toGate.b_apply,neg_neg]
    exact (sub_neg.mpr (hn.trans_le d)).ne
  obtain ⟨i,j,_,_,hij,hjet⟩ := h.mixed_jet hu hv _ hlow hp
  obtain ⟨z,hz,hij,hw⟩ := choose_seam π hij m.u.w
  have hs := linear_on_line m.shAp hjet hij (drift π)
  have he := avoid m.v.toGate.b z _ hb
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,hx,hd,hb⟩ := (ht.and (hz.near_vertical.and (hs.and he))).exists
  refine hb (h.mixed_collision hu hv hS hL hx ?_ hd)
  rw [map_add,map_smul,smul_eq_mul]
  exact add_pos_of_nonneg_of_pos hw (mul_pos ht hp)

end MaxFive.Twin.EqPair
end
end

/- EqualAxisFrame -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Axis

/-- A strict double tie. The two sums are allowed independent transverse errors. -/
structure Frame (m : Twin) (r : ℝ) where
  eq : m.EqPair 0 r
  sign : m.u.s = 1
  i : Fin 5
  j : Fin 5
  k : Fin 5
  l : Fin 5
  z : X
  A : ℝ
  B : ℝ
  w : m.v.b z = 0
  u : m.u.b z = 0
  top : peak5 z = 1
  bot : peak5 (-z) = 1
  pos : ∀ d, peakJet z d = max (d i) (d k)
  neg : ∀ d, peakJet (-z) d = max (d j) (d l)
  oddA : ∀ d, m.L d = d k + d l - m.v.s * B * m.v.b d
  oddS : ∀ d, m.LS d = d i + d j + m.v.s * A * m.v.b d
  onto : ∀ a b c d e : ℝ, ∃ v : X, v i = a ∧ v j = b ∧ v k = c ∧ v l = d ∧ m.v.b v = e

namespace Frame
variable {m : Twin} {r : ℝ} (F : Frame m r)

def rev : Frame m r where
  eq := F.eq
  sign := F.sign
  i := F.j
  j := F.i
  k := F.l
  l := F.k
  z := -F.z
  A := F.A
  B := F.B
  w := by rw [map_neg,F.w,neg_zero]
  u := by rw [map_neg,F.u,neg_zero]
  top := F.bot
  bot := by rw [neg_neg,F.top]
  pos := F.neg
  neg := by rw [neg_neg]; exact F.pos
  oddA d := by rw [F.oddA,add_comm (d F.k)]
  oddS d := by rw [F.oddS,add_comm (d F.i)]
  onto a b c d e := by
    obtain ⟨v,hj,hi,hl,hk,hv⟩ := F.onto b a d c e
    exact ⟨v,hi,hj,hk,hl,hv⟩

def flip : Frame m.flipBoth r where
  eq := F.eq.flip
  sign := F.sign
  i := F.k
  j := F.l
  k := F.i
  l := F.j
  z := F.z
  A := F.B
  B := F.A
  w := by rw [m.flipBoth_b',LinearMap.neg_apply,F.w,neg_zero]
  u := by rw [m.flipBoth_b,LinearMap.neg_apply,F.u,neg_zero]
  top := F.top
  bot := F.bot
  pos d := by rw [F.pos,max_comm]
  neg d := by rw [F.neg,max_comm]
  oddA d := by
    rw [← F.eq.flip.oddA,m.flipBoth_Ap,m.flipBoth_Ap,F.eq.oddS,F.oddS,
      m.flipBoth_b',LinearMap.neg_apply,mul_neg,sub_neg_eq_add]
    rfl
  oddS d := by
    rw [← F.eq.flip.oddS,m.flipBoth_S,m.flipBoth_S,F.eq.oddA,F.oddA,
      m.flipBoth_b',LinearMap.neg_apply,mul_neg,← sub_eq_add_neg]
    rfl
  onto a b c d e := by
    obtain ⟨v,hk,hl,hi,hj,hv⟩ := F.onto c d a b (-e)
    exact ⟨v,hi,hj,hk,hl,by rw [m.flipBoth_b',LinearMap.neg_apply,hv,neg_neg]⟩

def x : Form X := (LinearMap.proj F.i : Form X) - (LinearMap.proj F.k : Form X)
def y : Form X := (LinearMap.proj F.l : Form X) - (LinearMap.proj F.j : Form X)

lemma x_apply (d : X) : F.x d = d F.i - d F.k := rfl
lemma y_apply (d : X) : F.y d = d F.l - d F.j := rfl

lemma free (a b c : ℝ) : ∃ d, F.x d = a ∧ F.y d = b ∧ m.v.b d = c := by
  obtain ⟨d,i,j,k,l,e⟩ := F.onto a (-b) 0 0 c
  exact ⟨d,by rw [F.x_apply,i,k,sub_zero],by rw [F.y_apply,j,l,zero_sub,neg_neg],e⟩

lemma rev_x (d : X) : F.rev.x (-d) = F.y d := by
  change -d F.j - -d F.l = d F.l - d F.j
  ring

lemma rev_y (d : X) : F.rev.y (-d) = F.x d := by
  change -d F.k - -d F.i = d F.i - d F.k
  ring

lemma flip_x (d : X) : F.flip.x d = -F.x d := by
  change d F.k - d F.i = -(d F.i - d F.k)
  ring

lemma flip_y (d : X) : F.flip.y d = -F.y d := by
  change d F.j - d F.l = -(d F.l - d F.j)
  ring

lemma pos_eq (d : X) : peakJet F.z d = d F.k + rel (F.x d) := by
  rw [F.pos,F.x_apply,rel,← max_add_add_left,add_zero,
    show d F.k + (d F.i - d F.k) = d F.i by ring,max_comm]

lemma neg_eq (d : X) : peakJet (-F.z) (-d) = -d F.l + rel (F.y d) := by
  rw [← F.rev_x]
  exact F.rev.pos_eq (-d)

include F

lemma rpos : 0 < r := by simpa using F.eq.pos

lemma uw (d : X) : m.u.w d = -(r * m.v.b d) := by rw [F.eq.dec,zero_mul,zero_sub]

lemma on {v : X} (hv : m.v.b v = 0) : m.u.w v = 0 := by rw [F.uw,hv,mul_zero,neg_zero]

lemma b_on {v : X} (hv : m.v.b v = 0) : m.u.b v = F.x v - F.y v := by
  have a := m.LS_apply v
  rw [F.oddS,F.oddA,F.sign,one_mul,hv,mul_zero,mul_zero,mul_zero] at a
  rw [F.x_apply,F.y_apply]
  linarith only [a]

lemma lin_on {v : X} (hv : m.v.b v = 0) : m.L v = v F.k + v F.l := by
  rw [F.oddA,hv,mul_zero,sub_zero]

lemma lin_zero : m.L F.z = 0 := by
  have e := m.oddData.odd_on_V F.z ((m.V_iff_b F.z).mpr ⟨F.u,F.w⟩)
  change peak5 F.z - peak5 (-F.z) = m.L F.z at e
  rw [F.top,F.bot,sub_self] at e
  exact e.symm

lemma negjet {D : X → ℝ} (j : Jet m.Ap F.z D) :
    Jet m.Ap (-F.z) (fun v => D (-v) + m.L v) := by
  have j' : Jet (fun x => m.Ap (-x)) (-F.z) (fun v => D (-v)) :=
    Jet.comp_neg (by rw [neg_neg]; exact j)
  have a : (fun x => m.Ap (-x) + m.L x) = m.Ap := by
    funext v
    rw [← F.eq.oddA]
    ring
  have jk := j'.add (Jet.lin m.L)
  rw [a] at jk
  exact jk

end Frame
end MaxFive.Twin.Axis
end
end

/- EqualOddPlane -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.EqPlane
open Horizontal (Plane axis coord)
open Four (kink kink_exchange)

def top (α β r : ℝ) (x : Plane) :=
  max (max (x 0 + |x 1|) (-x 0 + |x 2|)) (r*x 0 + α*x 1 + β*x 2)

def extra (α β r : ℝ) : Form Plane := r • coord 0 + α • coord 1 + β • coord 2

theorem extra_apply (α β r : ℝ) (x : Plane) :
    extra α β r x = r*x 0 + α*x 1 + β*x 2 := rfl

def Forced (α β r h : ℝ) (f : Plane → ℝ) : Prop :=
  ∀ x : Plane, 0 < x 0 → top α β r x - top α β r (-x) ≠ h*x 0 → f x = top α β r x

def base : Plane := ![1,-1,-1]
def skew : Plane := ![0,1,0]

variable {α β r h : ℝ} {f : Plane → ℝ}

theorem top_cont (α β r : ℝ) : Continuous (top α β r) :=
  (( (continuous_apply 0).add (continuous_apply 1).abs).max
    ((continuous_apply 0).neg.add (continuous_apply 2).abs)).max
      (extra α β r).continuous_of_finiteDimensional

theorem Forced.near (H : Forced α β r h f) {x : Plane} (hx : 0 < x 0)
    (he : top α β r x - top α β r (-x) ≠ h*x 0) :
    top α β r =ᶠ[𝓝 x] f := by
  have hc := top_cont α β r
  have hn : ∀ᶠ y in 𝓝 x, top α β r y - top α β r (-y) ≠ h*y 0 := by
    have hp := (hc.sub (hc.comp continuous_neg)).continuousAt (x := x)
    have hq : ContinuousAt (fun y : Plane => h*y 0) x := (continuous_const.mul (continuous_apply 0)).continuousAt (x := x)
    rcases lt_or_gt_of_ne he with a|a
    · exact (hp.eventually_lt hq a).mono fun _ b => b.ne
    · exact (hq.eventually_lt hp a).mono fun _ b => b.ne'
  filter_upwards [hn,(continuous_apply 0).continuousAt.eventually_const_lt hx] with y hy e
  exact (H y e hy).symm

private lemma flat_jump {x : Plane} {L : Form Plane} (hj : Jet f x (fun y => L y)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, kink f x skew t = 0 := by
  filter_upwards [hj skew,hj (-skew)] with t ht hn
  rw [kink,neg_smul,← smul_neg,ht,hn,map_neg]
  ring

private lemma center_jump (H : Forced α β r h f) {x : Plane} (hx : 0 < x 0)
    (he : top α β r x - top α β r (-x) ≠ h*x 0)
    (hs : x 1 < 0) (ht : x 2 < 0) (hp : -x 0 - x 2 < x 0 - x 1)
    (hg : extra α β r x ≠ x 0 - x 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, kink f x skew t = 0 := by
  have a := Jet.lin (z := x) (coord 0)
  have b := (Jet.lin (z := x) (coord 1)).abs_of_neg hs
  have c := (Jet.lin (z := x) (coord 2)).abs_of_neg ht
  have d := Jet.lin (z := x) (extra α β r)
  have g : -x 0 + |x 2| < x 0 + |x 1| := by
    rw [abs_of_neg hs,abs_of_neg ht]
    linarith only [hp]
  have e := (a.add b).max_left (a.neg.add c) g
  have hn := H.near hx he
  have ne : extra α β r x ≠ max (x 0 + |x 1|) (-x 0 + |x 2|) := by
    rw [max_eq_left g.le,abs_of_neg hs,← sub_eq_add_neg]
    exact hg
  rcases lt_or_gt_of_ne ne with l|l
  · exact flat_jump (L := coord 0 - coord 1) ((e.max_left d l).congr hn)
  · exact flat_jump (L := extra α β r) ((e.max_right d l).congr hn)

private lemma tie_jump (H : Forced α β r h f) {x : Plane} (hx : 0 < x 0)
    (he : top α β r x - top α β r (-x) ≠ h*x 0)
    (hs : 0 < x 1) (ht : x 2 < 0) (hp : x 0 + x 1 = -x 0 - x 2)
    (hg : extra α β r x < x 0 + x 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, kink f x skew t = t := by
  have a := Jet.lin (z := x) (coord 0)
  have b := (Jet.lin (z := x) (coord 1)).abs_of_pos hs
  have c := (Jet.lin (z := x) (coord 2)).abs_of_neg ht
  have d := Jet.lin (z := x) (extra α β r)
  have g : x 0 + |x 1| = -x 0 + |x 2| := by
    rw [abs_of_pos hs,abs_of_neg ht,← sub_eq_add_neg (-x 0)]
    exact hp
  have e := (a.add b).max_eq (a.neg.add c) g
  have l : extra α β r x < max (x 0 + |x 1|) (-x 0 + |x 2|) :=
    lt_of_lt_of_le (by rw [abs_of_pos hs]; exact hg) (le_max_left _ _)
  have j := (e.max_left d l).congr (H.near hx he)
  filter_upwards [j skew,j (-skew)] with t ht hn
  rw [kink,neg_smul,← smul_neg,ht,hn]
  norm_num [coord,skew]
  ring

private lemma avoid_form (p q : Form Plane) (e : p axis ≠ q axis) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, p (base+c • axis) ≠ q (base+c • axis) := by
  by_cases a : p base = q base
  · filter_upwards [eventually_mem_nhdsWithin] with c hc
    rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,a]
    exact fun k => e (mul_left_cancel₀ (show 0 < c from hc).ne' (add_left_cancel k))
  have t : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have v : Tendsto (fun c : ℝ => base+c • axis) (𝓝[>] 0) (𝓝 base) := by
    simpa using (tendsto_const_nhds (x := base)).add (t.smul (tendsto_const_nhds (x := axis)))
  rcases lt_or_gt_of_ne a with b|b
  · exact (v.eventually (p.continuous_of_finiteDimensional.continuousAt.eventually_lt
      q.continuous_of_finiteDimensional.continuousAt b)).mono fun _ k => k.ne
  · exact (v.eventually (q.continuous_of_finiteDimensional.continuousAt.eventually_lt
      p.continuous_of_finiteDimensional.continuousAt b)).mono fun _ k => k.ne'

private lemma center_ne {x : Plane}
    (hx : 0 < x 0) (hs : x 1 < 0) (ht : x 2 < 0)
    (hp : -x 0 - x 2 < x 0 - x 1) (hq : -x 0 - x 1 < x 0 - x 2)
    (a : (x 0 - x 1) - (x 0 - x 2) ≠ h*x 0)
    (b : x 0 - x 1 + extra α β r x ≠ h*x 0)
    (c : extra α β r x - (x 0 - x 2) ≠ h*x 0) :
    top α β r x - top α β r (-x) ≠ h*x 0 := by
  rw [top,top,← extra_apply,← extra_apply,map_neg]
  simp only [Pi.neg_apply,abs_neg,neg_neg,abs_of_neg hs,abs_of_neg ht,← sub_eq_add_neg]
  rw [max_eq_left hp.le,max_eq_right hq.le]
  rcases le_total (extra α β r x) (x 0 - x 1) with h₁|h₁
  · rw [max_eq_left h₁]
    rcases le_total (-extra α β r x) (x 0 - x 2) with h₂|h₂
    · rw [max_eq_left h₂]; exact a
    · rw [max_eq_right h₂,sub_neg_eq_add]; exact b
  rw [max_eq_right h₁,max_eq_left (by linarith only [h₁,hx,hs,ht] :
    -extra α β r x ≤ x 0 - x 2)]
  exact c

private lemma center (ha : -1 < α-β) (hb : α-β < 1) (H : Forced α β r h f) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0, kink f (base+c • axis) skew t = 0 := by
  let P := coord 0 - coord 1
  let Q := coord 0 - coord 2
  let G := extra α β r
  let L := h • coord 0
  have hp : P axis = -1 := by norm_num [P,coord,axis]
  have hq : Q axis = 1 := by norm_num [Q,coord,axis]
  have hg : G axis = α-β := by simp [G,extra_apply,axis,sub_eq_add_neg]
  have hl : L axis = 0 := by simp [L,coord,axis]
  have e : ∀ᶠ c : ℝ in 𝓝[>] 0, c < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [e,eventually_mem_nhdsWithin,
    avoid_form G P (by rw [hg,hp]; exact ha.ne'),
    avoid_form (P-Q) L (by rw [LinearMap.sub_apply,hp,hq,hl]; norm_num),
    avoid_form (P+G) L (by rw [LinearMap.add_apply,hp,hg,hl]; linarith only [hb]),
    avoid_form (G-Q) L (by rw [LinearMap.sub_apply,hg,hq,hl]; linarith only [hb])]
    with c hc hc₀ ne a b d
  let x := base+c • axis
  have p : x 0 = 1 := by simp [x,base,axis]
  have q : x 1 = -1+c := by simp [x,base,axis]
  have s : x 2 = -1-c := by simp [x,base,axis,sub_eq_add_neg]
  have u : 0 < c := hc₀
  have hx : 0 < x 0 := by rw [p]; norm_num
  have hs : x 1 < 0 := by linarith only [q,hc]
  have ht : x 2 < 0 := by linarith only [s,u]
  have v : -x 0 - x 2 < x 0 - x 1 := by linarith only [p,q,s,hc]
  have w : -x 0 - x 1 < x 0 - x 2 := by linarith only [p,q,s,u]
  exact center_jump H hx (center_ne hx hs ht v w a b d) hs ht v ne

private lemma tied (ha : -1 < α-β) (hb : α-β < 1) (H : Forced α β r h f)
    (hh : h ≠ -2) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0, kink f (axis+c • base) skew t = t := by
  have t : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have v : Tendsto (fun c : ℝ => axis+c • base) (𝓝[>] 0) (𝓝 axis) := by
    simpa using (tendsto_const_nhds (x := axis)).add (t.smul (tendsto_const_nhds (x := base)))
  have g : Tendsto (fun c : ℝ => extra α β r (axis+c • base)) (𝓝[>] 0) (𝓝 (α-β)) := by
    have l := (extra α β r).continuous_of_finiteDimensional.continuousAt.tendsto.comp v
    simpa [Function.comp_def,extra_apply,axis,sub_eq_add_neg] using l
  filter_upwards [eventually_mem_nhdsWithin,t.eventually_lt_const zero_lt_one,
    g.eventually_lt_const hb,g.eventually_const_lt ha] with c hc₀ hc hi lo
  let x := axis+c • base
  have p : x 0 = c := by simp [x,base,axis]
  have q : x 1 = 1-c := by simp [x,base,axis,sub_eq_add_neg]
  have s : x 2 = -1-c := by simp [x,base,axis,sub_eq_add_neg]
  have u : 0 < c := hc₀
  have hx : 0 < x 0 := by rw [p]; exact u
  have hs : 0 < x 1 := by linarith only [q,hc]
  have ht : x 2 < 0 := by linarith only [s,u]
  have e : x 0 + x 1 = -x 0 - x 2 := by linarith only [p,q,s]
  have l : extra α β r x < x 0 + x 1 := by linarith only [p,q,hi]
  apply tie_jump H hx _ hs ht e l
  rw [top,top,← extra_apply,← extra_apply,map_neg]
  simp only [Pi.neg_apply,abs_neg,neg_neg,abs_of_pos hs,abs_of_neg ht]
  rw [max_eq_left (by linarith only [e] : -x 0 + -x 2 ≤ x 0 + x 1),max_eq_left l.le,
    max_eq_right (by linarith only [p,q,s,u] : -x 0 + x 1 ≤ x 0 + -x 2),
    max_eq_left (by linarith only [p,s,u,lo] : -extra α β r x ≤ x 0 + -x 2)]
  exact fun z => hh (mul_right_cancel₀ hx.ne' (by linarith only [z,p,q,s]))

theorem Forced.slope (H : Forced α β r h f) (ha : -1 < α-β) (hb : α-β < 1)
    (hf : Shallow f) : h = -2 := by
  by_contra hh
  obtain ⟨c,k,u,v⟩ := ((kink_exchange hf axis base skew).and
    ((tied ha hb H hh).and (center ha hb H))).exists
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,a,b,d⟩ := (pos.and (k.and (u.and v))).exists
  exact ht.ne' (b.symm.trans (a.trans d))

end MaxFive.EqPlane
end
end

/- EqualOddLocal -/
section
noncomputable section
namespace MaxFive.Twin.EqReg
open Horizontal (turn)
open EqPlane (Forced top)
variable {m : Twin} {k l : ℝ} (R : m.EqReg)

def front : Horizontal.Plane →ₗ[ℝ] X := ClipChart.plane R.C R.r
def back : Horizontal.Plane →ₗ[ℝ] X := -(R.front.comp turn)

lemma front_apply (y : Horizontal.Plane) :
    R.front y = R.C.x 0 (y 0) (y 1) (y 2) (R.r*y 0) := rfl

lemma back_apply (y : Horizontal.Plane) :
    R.back y = R.C.x 0 (-y 0) (y 2) (y 1) (R.r*(-y 0)) := by
  change -R.C.x 0 (y 0) (-y 2) (-y 1) (R.r*y 0) = _
  rw [R.C.x_neg,neg_zero,neg_neg,neg_neg,mul_neg]

lemma front_peak (y : Horizontal.Plane) :
    peak5 (R.front y) = top R.C.α R.C.β R.r y := by
  rw [R.front_apply,R.C.peak_x,zero_add,top]

lemma back_peak (y : Horizontal.Plane) :
    peak5 (R.back y) = top R.C.β R.C.α (-R.r) y := by
  rw [R.back_apply,R.C.peak_x,zero_add,neg_neg,top,max_comm (-y 0 + |y 2|)]
  congr 1
  ring

lemma front_mem (y : Horizontal.Plane) : m.u.w (R.front y) = 0 :=
  (R.hw 0 (y 0) (y 1) (y 2) _).mpr rfl

lemma back_mem (y : Horizontal.Plane) : m.u.w (R.back y) = 0 := by
  rw [R.back_apply]
  exact (R.hw 0 (-y 0) (y 2) (y 1) _).mpr rfl

def low := m.L R.C.D + R.r * m.L R.C.Z
def high := R.low + m.u.s*R.u + m.v.s*R.v

lemma L_apply (c d a b : ℝ) :
    m.L (R.C.x c d a b (R.r*d)) = 2*c + R.low*d := by
  have e := R.C.L_x c d a b (R.r*d)
  change m.L (R.C.x c d a b (R.r*d)) = 2*c + d*m.L R.C.D + (R.r*d)*m.L R.C.Z at e
  rw [e,low]
  ring

lemma LS_apply (c d a b : ℝ) :
    m.LS (R.C.x c d a b (R.r*d)) = 2*c + R.high*d := by
  rw [Twin.LS_apply,R.L_apply,R.ub,R.vb,high]
  ring

lemma force_front (h : m.EqPair k l) :
    Forced R.C.α R.C.β R.r R.low (fun y => m.S (R.front y)) := by
  intro y hy hf
  have w := R.front_mem y
  have u : 0 ≤ m.u.b (R.front y) := by rw [R.front_apply,R.ub]; exact mul_nonneg R.hu hy.le
  have v : 0 ≤ m.v.b (R.front y) := by rw [R.front_apply,R.vb]; exact mul_nonneg R.hv hy.le
  rw [← R.front_peak,← R.front_peak,map_neg] at hf
  rw [← R.front_peak]
  exact (h.peak_pos w (h.force_pos w u v (by
    rw [R.front_apply,R.L_apply,mul_zero,zero_add]
    exact hf))).symm

lemma force_back (h : m.EqPair k l) :
    Forced R.C.β R.C.α (-R.r) (-R.high) (fun y => m.Ap (R.back y)) := by
  intro y hy hf
  have w : m.u.w (-R.back y) = 0 := by rw [map_neg,R.back_mem,neg_zero]
  have u : 0 ≤ m.u.b (-R.back y) := by
    rw [map_neg,R.back_apply,R.ub,mul_neg,neg_neg]
    exact mul_nonneg R.hu hy.le
  have v : 0 ≤ m.v.b (-R.back y) := by
    rw [map_neg,R.back_apply,R.vb,mul_neg,neg_neg]
    exact mul_nonneg R.hv hy.le
  rw [← R.back_peak,← R.back_peak,map_neg] at hf
  have ne : peak5 (-R.back y) - peak5 (- -R.back y) ≠ m.LS (-R.back y) := by
    rw [neg_neg,map_neg]
    have e : m.LS (R.back y) = -R.high*y 0 := by
      rw [R.back_apply,R.LS_apply,mul_zero,zero_add,mul_neg,neg_mul]
    rw [e,← neg_sub]
    exact fun k => hf (neg_injective k)
  have hn := h.force_neg w u v ne
  rw [neg_neg] at hn
  rw [← R.back_peak]
  exact (h.peak_neg (R.back_mem y) hn).symm

lemma slopes (h : m.EqPair k l) : R.low = -2 ∧ R.high = 2 := by
  have a : -1 < R.C.α - R.C.β := by linarith only [R.C.beta_le_alpha]
  have b : R.C.α - R.C.β < 1 := by linarith only [R.C.beta_nonneg,R.reg]
  have e := (R.force_back h).slope (by linarith only [b]) (by linarith only [a])
    (m.shAp.comp R.back)
  exact ⟨(R.force_front h).slope a b (m.shS.comp R.front),neg_injective e⟩

theorem local_odd (h : m.EqPair k l) :
    (∀ c d a b, m.L (R.C.x c d a b (R.r*d)) = 2*c - 2*d) ∧
    (∀ c d a b, m.LS (R.C.x c d a b (R.r*d)) = 2*c + 2*d) := by
  obtain ⟨lo,hi⟩ := R.slopes h
  constructor
  · intro c d a b
    rw [R.L_apply,lo,neg_mul,sub_eq_add_neg]
  · intro c d a b
    rw [R.LS_apply,hi]

end MaxFive.Twin.EqReg
end
end

/- EqualAxisRidge -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Axis

variable {x y h : Form X} {f : X → ℝ}

/-- Vanishing on the two strict lower sectors extends over the entire plane.
The odd form is determined on that plane by one pair of opposite open sectors. -/
lemma plane_zero (hf : Shallow f)
    (w : X) (hw : h w = 0) (hx : x w = 1) (hy : y w = -1)
    (hz : ∀ v, h v = 0 → x v < y v → x v < 0 → f v = 0)
    (hz' : ∀ v, h v = 0 → y v < x v → y v < 0 → f v = 0) :
    ∀ v, h v = 0 → f v = 0 := by
  obtain ⟨p,hp⟩ := hf.odd
  have pmix (v : X) (hv : h v = 0) (a : 0 < x v) (b : y v < 0) : p v = 0 := by
    have he := hz (-v) (by simp [hv]) (by simp only [map_neg]; linarith only [a,b])
      (by rw [map_neg]; exact neg_lt_zero.mpr a)
    rw [← hp,he,hz' v hv (b.trans a) b,sub_self]
  have ev (v : X) (hv : h v = 0) : f v = f (-v) := by
    have near : ∀ᶠ z in 𝓝 w, 0 < x z ∧ y z < 0 :=
      (x.continuous_of_finiteDimensional.continuousAt.eventually_const_lt (by linarith only [hx])).and
        (y.continuous_of_finiteDimensional.continuousAt.eventually_lt_const (by linarith only [hy]))
    obtain ⟨t,ht,a,b⟩ := small_step near v
    have e := pmix _ (by simp [hw,hv]) a b
    rw [map_add,map_smul,smul_eq_mul,pmix w hw (by linarith only [hx]) (by linarith only [hy]),
      zero_add] at e
    exact sub_eq_zero.mp ((hp v).trans ((mul_eq_zero.mp e).resolve_left ht.ne'))
  have neq (v : X) (hv : h v = 0) (he : x v ≠ y v) : f v = 0 := by
    rcases lt_or_gt_of_ne he with a|a
    · rcases lt_or_ge (x v) 0 with b|b
      · exact hz v hv a b
      rw [ev v hv]
      exact hz' _ (by simp [hv]) (by rw [map_neg,map_neg]; exact neg_lt_neg a)
        (by rw [map_neg]; exact neg_lt_zero.mpr (b.trans_lt a))
    rcases lt_or_ge (y v) 0 with b|b
    · exact hz' v hv a b
    rw [ev v hv]
    exact hz _ (by simp [hv]) (by rw [map_neg,map_neg]; exact neg_lt_neg a)
      (by rw [map_neg]; exact neg_lt_zero.mpr (b.trans_lt a))
  intro v hv
  by_cases he : x v = y v
  · by_contra hn
    obtain ⟨t,ht,ha⟩ := small_step
      (hf.cont.continuousAt.eventually (eventually_ne_nhds hn)) w
    apply ha
    apply neq _ (by simp [hv,hw])
    rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hx,hy]
    linarith only [he,ht]
  exact neq v hv he

/-- An open side on which a shallow function is linear. -/
def Patch (f : X → ℝ) (h : Form X) (d : X) : Prop :=
  ∃ p : Form X, ∀ᶠ z in 𝓝 d, h z < 0 → f z = p z

lemma Patch.point {d e : X} (hd : h d = 0) (he : h e < 0) (ha : Patch f h d) :
    ∃ t : ℝ, 0 < t ∧ ∃ p : Form X, ∀ᶠ z in 𝓝 (d + t • e), f z = p z := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨t,ht,htp⟩ := small_step hp.eventually_nhds e
  have a : h (d + t • e) < 0 := by
    rw [map_add,map_smul,smul_eq_mul,hd,zero_add]
    exact mul_neg_of_pos_of_neg ht he
  refine ⟨t,ht,p,?_⟩
  filter_upwards [htp,h.continuous_of_finiteDimensional.continuousAt.eventually_lt_const a]
    with z hz ha
  exact hz ha

lemma flat_point {d e : X} (hd : h d = 0) (he : h e < 0)
    (hz : ∀ᶠ z in 𝓝 d, h z < 0 → f z = 0) :
    ∃ z, h z < 0 ∧ ∀ᶠ u in 𝓝 z, f u = 0 := by
  obtain ⟨t,ht,htp⟩ := small_step hz.eventually_nhds e
  have a : h (d + t • e) < 0 := by
    rw [map_add,map_smul,smul_eq_mul,hd,zero_add]
    exact mul_neg_of_pos_of_neg ht he
  refine ⟨_,a,?_⟩
  filter_upwards [htp,h.continuous_of_finiteDimensional.continuousAt.eventually_lt_const a]
    with z hz ha
  exact hz ha

lemma transverse (free : ∀ a b c : ℝ, ∃ d, x d = a ∧ y d = b ∧ h d = c)
    (l : Form X) : ∃ d, l d = 0 ∧ h d = 0 ∧ (x d < 0 ∨ y d < 0) := by
  obtain ⟨u,xu,yu,hu⟩ := free (-1) 0 0
  obtain ⟨v,xv,yv,hv⟩ := free 0 (-1) 0
  by_cases e : l v = 0
  · exact ⟨v,e,hv,.inr (by linarith only [yv])⟩
  refine ⟨u - (l u / l v) • v,?_,by simp [hu,hv],.inl ?_⟩
  · rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ e,sub_self]
  simp [xu,xv]

/-- The two tests may use different open sides at different points. -/
lemma hinge (hf : Shallow f)
    (free : ∀ a b c : ℝ, ∃ d, x d = a ∧ y d = b ∧ h d = c)
    (test : ∀ d, h d = 0 → x d < 0 ∨ y d < 0 → Patch f h d ∨ Patch f (-h) d)
    {w : X} (hw : h w = 0) (flat : ∀ᶠ z in 𝓝 w, h z < 0 → f z = 0) :
    ∃ a : ℝ, ∀ z, f z = a * rel (h z) := by
  obtain ⟨v,_,_,hv⟩ := free 0 0 (-1)
  have hn : h ≠ 0 := fun e => by rw [e,LinearMap.zero_apply] at hv; norm_num at hv
  obtain ⟨z,hz,hf₀⟩ := flat_point hw (show h v < 0 by linarith only [hv]) flat
  refine hf.hinge_of_local h ?_ hz hf₀
  intro l hl hne
  obtain ⟨d,ld,hd,k⟩ := transverse free l
  obtain ⟨e,le,he⟩ := Shallow.exists_ker_witness hl hn hne
  have t : ∃ u, l u = 0 ∧ h u < 0 := by
    rcases lt_or_gt_of_ne he with a|a
    · exact ⟨e,le,a⟩
    exact ⟨-e,by simp [le],by simp [a]⟩
  obtain ⟨u,lu,hu⟩ := t
  rcases test d hd k with a|a
  · obtain ⟨r,_,p,hp⟩ := Patch.point hd hu a
    exact ⟨_,by simp [ld,lu],p,hp⟩
  obtain ⟨r,_,p,hp⟩ := Patch.point (show (-h) d = 0 by simp [hd])
    (show (-h) (-u) < 0 by simpa using hu) a
  exact ⟨_,by simp [ld,lu],p,hp⟩

end MaxFive.Twin.Axis
end
end

/- EqualAxisPlane -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Axis.Frame

variable {m : Twin} {r : ℝ} (F : Frame m r) {d : X} {D : X → ℝ}

include F

lemma hzero (hd : m.v.b d = 0) (t : ℝ) : m.v.b (F.z + t • d) = 0 := by
  simp [F.w,hd]

lemma cross_zero {v : X} (hv : m.v.b v = 0) :
    rel (m.u.g v) - rel (m.u.g (-v)) = peak5 v - peak5 (-v) - m.L v := by
  have hw := F.on hv
  have hw' : m.u.w (-v) = 0 := by rw [map_neg,hw,neg_zero]
  have he := F.eq.b_on' hw
  rw [hv,eq_comm,sub_eq_zero] at he
  rw [F.eq.peak_on hw,F.eq.peak_on hw',F.sign,one_mul,one_mul,he,← F.eq.oddA]
  ring

lemma lower (hd : m.v.b d = 0) (hx : F.x d < 0) (hxy : F.x d < F.y d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, m.u.g (F.z + t • d) < 0 := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have strict : F.x d - F.y d < rel (F.x d) - rel (F.y d) := by
    rw [rel_of_nonpos hx.le]
    rcases le_total 0 (F.y d) with a|a
    · rw [rel_of_nonneg a]
      linarith only [hx]
    rw [rel_of_nonpos a]
    linarith only [hxy]
  filter_upwards [hp,Jet.peak5 F.z d,(Jet.peak5 (-F.z)).comp_neg d] with t ht p q
  have e := F.cross_zero (F.hzero hd t)
  rw [p,q,F.top,F.bot,F.pos_eq,F.neg_eq,map_add,map_smul,smul_eq_mul,F.lin_zero,F.lin_on hd] at e
  have b := F.eq.b_on (F.on (F.hzero hd t))
  rw [map_add,map_smul,smul_eq_mul,F.u,F.b_on hd,zero_add] at b
  have hlt := mul_lt_mul_of_pos_left strict ht
  by_contra! hn
  rw [rel_of_nonneg hn] at e
  linarith only [e,b,hlt,le_rel (m.u.g (-(F.z+t • d)))]

lemma weak : m.u.g F.z ≤ 0 ∧ m.v.g F.z ≤ 0 := by
  obtain ⟨d,hx,hy,hd⟩ := F.free (-1) 1 0
  have a := F.lower hd (by linarith only [hx]) (by linarith only [hx,hy])
  obtain ⟨_,ju,_⟩ := m.u.sh.jet F.z
  obtain ⟨_,jv,_⟩ := m.v.sh.jet F.z
  exact ⟨le_of_tendsto (ju.tendsto d) (a.mono fun _ hn => hn.le),
    le_of_tendsto (jv.tendsto d) (a.mono fun t hn => (F.eq.same_sign (F.on (F.hzero hd t))).2 hn)⟩

lemma zero : m.u.g F.z = 0 ∧ m.v.g F.z = 0 := by
  have a : -m.u.g F.z ≤ 0 ∧ -m.v.g F.z ≤ 0 := F.flip.weak
  exact ⟨le_antisymm F.weak.1 (neg_nonpos.mp a.1),le_antisymm F.weak.2 (neg_nonpos.mp a.2)⟩

lemma Ap : m.Ap F.z = 1 :=
  (F.eq.peak_nonpos (F.on F.w) F.weak.1 F.weak.2).symm.trans F.top

lemma S : m.S F.z = 1 :=
  (F.eq.peak_nonneg (F.on F.w) F.zero.1.ge F.zero.2.ge).symm.trans F.top

lemma lower_value (j : Jet m.Ap F.z D) (hd : m.v.b d = 0)
    (hx : F.x d < 0) (hxy : F.x d < F.y d) : D d = d F.k := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,hu,hj,hp⟩ := (hp.and ((F.lower hd hx hxy).and ((j d).and (Jet.peak5 F.z d)))).exists
  have e := F.eq.peak_neg (F.on (F.hzero hd t)) (.inl hu)
  rw [hj,hp,F.Ap,F.top,F.pos_eq,rel_of_nonpos hx.le,add_zero] at e
  exact mul_left_cancel₀ ht.ne' (add_left_cancel e.symm)

lemma planeA (j : Jet m.Ap F.z D) (hd : m.v.b d = 0) : D d = d F.k := by
  obtain ⟨w,hx,hy,hw⟩ := F.free 1 (-1) 0
  have sh := (m.shAp.of_jet j).sub (Shallow.lin (LinearMap.proj F.k : Form X))
  change Shallow (fun v => D v - v F.k) at sh
  apply sub_eq_zero.mp
  refine plane_zero sh w hw hx hy ?_ ?_ d hd
  · exact fun v hv hxy hx => sub_eq_zero.mpr (F.lower_value j hv hx hxy)
  intro v hv hyx hy
  have e := F.rev.lower_value (F.negjet j) (d := -v) (by simp [hv])
    (by rw [F.rev_x]; exact hy) (by rw [F.rev_x,F.rev_y]; exact hyx)
  change D (- -v) + m.L (-v) = -v F.l at e
  rw [neg_neg,map_neg,F.lin_on hv] at e
  linarith only [e]

lemma planeS (j : Jet m.S F.z D) (hd : m.v.b d = 0) : D d = d F.i := by
  have a : Jet m.flipBoth.Ap F.z D := by rw [funext m.flipBoth_Ap]; exact j
  exact F.flip.planeA a (by rw [m.flipBoth_b',LinearMap.neg_apply,hd,neg_zero])

lemma neg_witness (hd : m.v.b d = 0) (hx : F.x d < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, m.u.g (F.z+t • d) < 0 ∨ m.v.g (F.z+t • d) < 0 := by
  obtain ⟨G,j,_⟩ := m.shS.jet F.z
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  filter_upwards [hp,j d,Jet.peak5 F.z d] with t ht hs a
  by_contra! h
  have e := F.eq.peak_nonneg (F.on (F.hzero hd t)) h.1 h.2
  rw [hs,a,F.S,F.top,F.pos_eq,rel_of_nonpos hx.le,add_zero,F.planeS j hd] at e
  have eq := mul_left_cancel₀ ht.ne' (add_left_cancel e)
  rw [F.x_apply,eq,sub_self] at hx
  exact lt_irrefl _ hx

lemma pos_witness (hd : m.v.b d = 0) (hx : 0 < F.x d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < m.u.g (F.z+t • d) ∨ 0 < m.v.g (F.z+t • d) := by
  have a := F.flip.neg_witness (d := d) (by rw [m.flipBoth_b',LinearMap.neg_apply,hd,neg_zero])
    (by rw [F.flip_x]; exact neg_lt_zero.mpr hx)
  filter_upwards [a] with t ht
  change -m.u.g (F.z+t • d) < 0 ∨ -m.v.g (F.z+t • d) < 0 at ht
  simpa using ht

end MaxFive.Twin.Axis.Frame
end
end

/- EqualAxisHinge -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Axis.Frame

variable {m : Twin} {r : ℝ} (F : Frame m r) {d : X} {D : X → ℝ}

def Flat (f : X → ℝ) (h : Form X) (v : X) : Prop :=
  ∀ᶠ y in 𝓝 v, h y < 0 → f y = 0

lemma transfer (j : Jet m.Ap F.z D) (hx : F.x d < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ y in 𝓝 d,
      peak5 (F.z + t • y) = m.Ap (F.z + t • y) → D y - y F.k = 0 := by
  have znear : ∀ᶠ z in 𝓝 F.z, peak5 z = peak5 F.z + peakJet F.z (z - F.z) ∧
      m.Ap z = m.Ap F.z + D (z - F.z) :=
    (fullPeak_local F.z).and (m.shAp.jet_local j)
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun t : ℝ => F.z + t • d) (𝓝[>] 0) (𝓝 F.z) := by
    simpa using (tendsto_const_nhds (x := F.z)).add (h0.smul_const d)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  filter_upwards [hp,ht.eventually znear.eventually_nhds] with t ht a
  have hc : Continuous (fun v : X => F.z + t • v) := by
    have a₀ : Continuous (fun _ : X => F.z) := continuous_const
    have a₁ : Continuous (fun _ : X => t) := continuous_const
    have a₂ : Continuous (fun x : X => x) := continuous_id
    exact a₀.add (a₁.smul a₂)
  filter_upwards [hc.continuousAt.eventually a,
    F.x.continuous_of_finiteDimensional.continuousAt.eventually_lt_const hx] with y e hy
  intro he
  rw [e.1,e.2,F.top,F.Ap,add_sub_cancel_left,peakJet_hom _ _ ht.le,
    (m.shAp.of_jet j).hom ht.le,F.pos_eq,rel_of_nonpos hy.le,add_zero] at he
  exact sub_eq_zero.mpr (mul_left_cancel₀ ht.ne' (add_left_cancel he.symm))

lemma off_side (j : Jet m.Ap F.z D) (hd : m.v.b d = 0) (hx : F.x d < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (m.u.g (F.z+t • d) < 0 → Flat (fun y => D y - y F.k) m.v.b d) ∧
      (m.v.g (F.z+t • d) < 0 → Flat (fun y => D y - y F.k) (-m.v.b) d) := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  filter_upwards [hp,F.transfer j hx] with t ht a
  have hc : Continuous (fun v : X => F.z + t • v) := by
    have a₀ : Continuous (fun _ : X => F.z) := continuous_const
    have a₁ : Continuous (fun _ : X => t) := continuous_const
    have a₂ : Continuous (fun x : X => x) := continuous_id
    exact a₀.add (a₁.smul a₂)
  have hw := F.on (F.hzero hd t)
  constructor
  · intro hu
    have near := hc.continuousAt (x := d) |>.eventually (F.eq.u_neg_side hw hu)
    filter_upwards [a,near] with y hy hnear
    intro hneg
    apply hy
    apply hnear
    rw [F.uw,map_add,map_smul,smul_eq_mul,F.w,zero_add,neg_pos]
    exact mul_neg_of_pos_of_neg F.rpos (mul_neg_of_pos_of_neg ht hneg)
  intro hv
  have near := hc.continuousAt (x := d) |>.eventually (F.eq.v_neg_side hw hv)
  filter_upwards [a,near] with y hy hnear
  intro hneg
  apply hy
  apply hnear
  rw [F.uw,map_add,map_smul,smul_eq_mul,F.w,zero_add,neg_lt_zero]
  exact mul_pos F.rpos (mul_pos ht (neg_lt_zero.mp hneg))

lemma lower_test (j : Jet m.Ap F.z D) (hd : m.v.b d = 0) (hx : F.x d < 0) :
    Flat (fun y => D y - y F.k) m.v.b d ∨ Flat (fun y => D y - y F.k) (-m.v.b) d := by
  obtain ⟨_,h,k⟩ := ((F.off_side j hd hx).and (F.neg_witness hd hx)).exists
  exact k.imp h.1 h.2

lemma mirror {h : Form X}
    (a : Flat (fun y => D (-y) + m.L y - y F.l) h (-d)) :
    Patch (fun y => D y - y F.k) (-h) d := by
  refine ⟨(-m.v.s*F.B) • m.v.b,?_⟩
  have hn : Tendsto (fun y : X => -y) (𝓝 d) (𝓝 (-d)) := continuous_neg.continuousAt
  filter_upwards [hn.eventually a] with y hy
  intro hneg
  have e := hy (by rw [map_neg]; exact hneg)
  rw [neg_neg,map_neg,F.oddA,Pi.neg_apply] at e
  rw [LinearMap.smul_apply,smul_eq_mul]
  linarith only [e]

lemma ridge_test (j : Jet m.Ap F.z D) (v : X) (hv : m.v.b v = 0)
    (a : F.x v < 0 ∨ F.y v < 0) :
    Patch (fun y => D y - y F.k) m.v.b v ∨ Patch (fun y => D y - y F.k) (-m.v.b) v := by
  rcases a with hx|hy
  · exact (F.lower_test j hv hx).imp (fun e => ⟨0,e⟩) (fun e => ⟨0,e⟩)
  have hw : m.v.b (-v) = 0 := by simp [hv]
  rcases F.rev.lower_test (F.negjet j) hw (by rw [F.rev_x]; exact hy) with b|b
  · exact .inr (F.mirror b)
  left
  have e := F.mirror (D := D) (h := -m.v.b) (d := v) b
  rw [neg_neg] at e
  exact e

lemma band (j : Jet m.Ap F.z D) (hd : m.v.b d ≤ 0) : D d = d F.k := by
  obtain ⟨w,hx,hy,hw⟩ := F.free (-1) 1 0
  have a := F.lower hw (by linarith only [hx]) (by linarith only [hx,hy])
  obtain ⟨_,ha,b⟩ := (a.and (F.off_side j hw (by linarith only [hx]))).exists
  have sh := (m.shAp.of_jet j).sub (Shallow.lin (LinearMap.proj F.k : Form X))
  change Shallow (fun v => D v - v F.k) at sh
  obtain ⟨c,hc⟩ := hinge sh F.free (F.ridge_test j) hw (b.1 ha)
  exact sub_eq_zero.mp (by rw [hc,rel_of_nonpos hd,mul_zero])

theorem fullA (j : Jet m.Ap F.z D) (v : X) :
    D v = v F.k - m.v.s * F.B * rel (m.v.b v) := by
  rcases le_total (m.v.b v) 0 with h|h
  · rw [F.band j h,rel_of_nonpos h,mul_zero,sub_zero]
  have e := F.rev.band (F.negjet j) (d := -v) (by rw [map_neg]; exact neg_nonpos.mpr h)
  change D (- -v) + m.L (-v) = -v F.l at e
  rw [neg_neg,map_neg,F.oddA] at e
  rw [rel_of_nonneg h]
  linarith only [e]

theorem fullS (j : Jet m.S F.z D) (v : X) :
    D v = v F.i - m.v.s * F.A * rel (-m.v.b v) := by
  have a : Jet m.flipBoth.Ap F.z D := by rw [funext m.flipBoth_Ap]; exact j
  have e := F.flip.fullA a v
  rw [m.flipBoth_b',LinearMap.neg_apply] at e
  exact e

end MaxFive.Twin.Axis.Frame
end
end

/- EqualGermBase -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

/-- The two corners only need to be compared on one transverse plane. -/
structure EqGerm (m : Twin) (x : X) (L : (Fin 3 → ℝ) →ₗ[ℝ] X) (B : ℝ) : Prop where
  n : 0 < m.N x
  u : m.u.g x = 0
  v : m.v.g x = 0
  b : m.v.b x = 0
  u' : m.u.g (-x) = 0
  dir : ∀ d, m.v.b (L d) = d 2
  top : ∀ d, d 2 = 1 → peakJet x (L d) = rel (d 0) ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, m.S (x+t • L d) = m.S x + t*(d 0) ∧
      m.Ap (x+t • L d) = m.Ap x + t*(-m.v.s*B))
  bot : ∃ c e : ℝ, ∀ d, d 2 = 1 → ∀ᶠ t : ℝ in 𝓝[>] 0,
    m.S (-x+t • -(L d)) = m.S (-x)+t*(d 1+c) ∧
    m.Ap (-x+t • -(L d)) = m.Ap (-x)+t*e

end MaxFive.Twin
end
end

/- EqualGermScalar -/
section
noncomputable section
namespace MaxFive.Twin.EqGerm

private lemma active {x : ℝ} (e : 0 < rel x) : rel x = x :=
  rel_of_nonneg ((lt_max_iff.mp e).resolve_left (lt_irrefl _)).le

private lemma cut {k b : ℝ} (hk : 0 < k) (hb : 0 < b) : rel (b-k) < b :=
  max_lt hb (sub_lt_self _ hk)

/-- Fix r below the negative displacement. The second possible root in
the positive-sign case would make the compensation strictly negative. -/
theorem scalar {s b k r p u v : ℝ} (hs : s = 1 ∨ s = -1) (hb : b ≠ 0)
    (hk : 0 < k) (hr : r < -k) (hp : 0 ≤ p)
    (w : r = -s*b + u + s*v)
    (a : 0 = -s*b + rel u + s*rel v)
    (d : p = -s*b + rel (u-k) + s*rel (v+s*k)) :
    u = r ∧ v = b ∧ 0 < p := by
  rcases hs with s₁|s₁
  · simp only [s₁,one_mul,neg_one_mul] at w a d
    have h : 0 < b := lt_of_le_of_ne (by
      linarith only [a,rel_nonneg u,rel_nonneg v]) hb.symm
    rcases le_total u 0 with l|l
    · rw [rel_of_nonpos l] at a
      rw [active (show 0 < rel v by linarith only [h,a])] at a
      rw [rel_of_nonpos (by linarith only [l,hk] : u-k ≤ 0),
        rel_of_nonneg (by linarith only [h,a,hk] : 0 ≤ v+k)] at d
      exact ⟨by linarith only [w,a],by linarith only [a],by linarith only [a,d,hk]⟩
    rw [rel_of_nonneg l] at a
    have v₀ : v ≤ 0 := le_of_not_gt fun g => by
      rw [rel_of_nonneg g.le] at a
      linarith only [a,w,hr,hk]
    rw [rel_of_nonpos v₀] at a
    rw [show u = b by linarith only [a],rel_of_nonpos (by linarith only [w,a,hr] : v+k ≤ 0)] at d
    exact False.elim (by linarith only [cut hk h,d,hp])
  simp only [s₁,neg_neg,one_mul,neg_one_mul] at w a d
  have v₀ : 0 < v := lt_of_not_ge fun g => by
    rw [rel_of_nonpos g] at a
    have p₀ := active (show 0 < rel u from
      lt_of_le_of_ne (rel_nonneg _) (fun l => hb (by linarith only [a,l])))
    linarith only [a,p₀,w,hr,hk,g]
  rw [rel_of_nonneg v₀.le] at a
  have u₀ : u ≤ 0 := le_of_not_gt fun g => by
    rw [rel_of_nonneg g.le] at a
    linarith only [a,w,hr,hk]
  rw [rel_of_nonpos u₀] at a
  have vb : v = b := by linarith only [a]
  rw [rel_of_nonpos (by linarith only [u₀,hk] : u-k ≤ 0),vb,← sub_eq_add_neg b k] at d
  exact ⟨by linarith only [w,vb],vb,by linarith only [d,cut hk (v₀.trans_eq vb)]⟩

end MaxFive.Twin.EqGerm
end
end

/- EqualGermSample -/
section
noncomputable section
namespace MaxFive.Twin.EqGerm

structure Sample (m : Twin) (x : X) (M R K B : ℝ) : Prop where
  pk : peak5 x = M
  a : m.Ap x = M - m.v.s*B
  u : m.u.g x = R-K
  v : m.v.g x = B + m.v.s*K
  p : 0 < m.p x

variable {m : Twin} {x y : X} {M R K B l : ℝ}

lemma deltas (h : m.EqPair 0 l) (hs : m.u.s = 1) (w : m.u.w x = -K) :
    m.u.delta x = -K ∧ m.v.delta x = m.v.s*K := by
  have f : m.v.s*m.v.delta x = K := by rw [← m.v.w_apply,h.vw,w,neg_neg]
  rw [m.u.w_apply,hs,one_mul] at w
  refine ⟨w,?_⟩
  rcases m.v.sign with e|e <;> rw [e] at f ⊢ <;> linarith only [f]

theorem sample_of (h : m.EqPair 0 l) (hs : m.u.s = 1) (w : m.u.w x = -K)
    (hk : 0 < K) (hr : R < -K) (hb : B ≠ 0) (hn : 0 < m.N x)
    (p : peak5 x = M) (a : m.Ap x = M - m.v.s*B) (s : m.S x = M+R) :
    Sample m x M R K B := by
  obtain ⟨u,v⟩ := deltas h hs w
  have q : m.q x = 0 := rel_of_nonpos (neg_nonpos.mpr hn.le)
  have k := m.minus x
  rw [← h.equalA,p,a,q,Gate.val,Gate.val] at k
  change M = _ + m.u.s * rel (m.u.minus.g x) + m.v.s * rel (m.v.minus.g x) + 0 at k
  rw [hs] at k
  have j := h.S_minus x
  rw [s,a,hs] at j
  have f : m.u.g x = m.u.minus.g x - K := by
    change m.u.g x = m.u.g x - m.u.delta x - K
    rw [u];ring
  have g : m.v.g x = m.v.minus.g x + m.v.s*K := by
    change m.v.g x = m.v.g x - m.v.delta x + m.v.s*K
    rw [v];ring
  have z := m.plus x
  rw [p,a,Gate.val,Gate.val,hs,f,g] at z
  obtain ⟨l₁,l₂,l₃⟩ := scalar (u := m.u.minus.g x) (v := m.v.minus.g x)
    m.v.sign hb hk hr (m.p_nonneg x) (by linarith only [j]) (by linarith only [k])
      (by linarith only [z])
  exact ⟨p,a,by rw [f,l₁],by rw [g,l₂],l₃⟩

private lemma negative {r : ℝ} (h : 0 < rel (-r)) : rel (-r) = -r :=
  rel_of_nonneg ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le

/-- The carrier values on the chosen line agree up to a fixed form. -/
theorem Sample.same (f : Sample m x M R K B) (g : Sample m y M R K B) :
    m.T x = m.T y ∧ m.N x + m.α x = m.N y + m.α y := by
  have ap := f.a.trans g.a.symm
  have p := m.plus x
  have q := m.plus y
  rw [Gate.val,Gate.val,f.pk,f.a,f.u,f.v,show m.p x = -m.T x from negative f.p] at p
  rw [Gate.val,Gate.val,g.pk,g.a,g.u,g.v,show m.p y = -m.T y from negative g.p] at q
  have t : m.T x = m.T y := by linarith only [p,q]
  rw [Ap,Ap,t,f.u,g.u,f.v,g.v] at ap
  exact ⟨t,by linarith only [ap]⟩

end MaxFive.Twin.EqGerm
end
end

