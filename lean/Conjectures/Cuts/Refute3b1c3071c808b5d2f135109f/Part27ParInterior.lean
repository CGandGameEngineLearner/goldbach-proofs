import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part04SeamCoefficients
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part09SliceForms
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part10RectNegativeSamples
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part17CaseFrameModel
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part23EqualSingleDupRidge
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part26ParDupCases

/- ParInterior -/
section
noncomputable section
namespace MaxFive.Twin

variable {m : Twin} {l t r a : ℝ}

namespace ParInterior

lemma UnitCase.impossible (u : UnitCase) : False := by
  obtain ⟨M,L,T,R,v,f,h,hk,inc,high⟩ := u
  have g : f.EndData L T R := ⟨h.toParBase,h.lo,h.hi,h.zero,hk,inc,high⟩
  rcases M.he with e|e
  · exact g.zero_impossible e
  exact g.one_impossible h.toParRange e

lemma vert_impossible (h : m.ParInterior l t r) (v : m.Vert) : False :=
  (h.vert_case v).impossible

theorem impossible (h : m.ParInterior l t r) : False := h.reduction.impossible

end ParInterior

theorem Interior.positive_impossible (h : m.Interior a t) (ha : 0 < a) : False := by
  obtain ⟨_,k⟩ := h.normalized ha
  exact k.impossible

end MaxFive.Twin
end
end

/- ParZeroBase -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin

variable (m : Twin)

def strongV (x : X) := if m.v.s = 1 then m.v.g x else m.v.minus.g x
def weakV (x : X) := if m.v.s = 1 then m.v.minus.g x else m.v.g x
def strongZ (x : X) := if m.v.s = 1 then -m.T x else -m.N x
def weakZ (x : X) := if m.v.s = 1 then -m.N x else -m.T x
def strongA (x : X) := if m.v.s = 1 then m.Ap x else -m.Am x
def weakA (x : X) := if m.v.s = 1 then m.Am x else -m.Ap x

theorem shStrongV : Shallow m.strongV := by
  unfold strongV
  by_cases h : m.v.s = 1
  · simpa [h] using m.v.sh
  · simpa [h] using m.v.minus.sh

theorem shWeakV : Shallow m.weakV := by
  unfold weakV
  by_cases h : m.v.s = 1
  · simpa [h] using m.v.minus.sh
  · simpa [h] using m.v.sh

theorem shStrongZ : Shallow m.strongZ := by
  unfold strongZ
  by_cases h : m.v.s = 1
  · simpa [h] using m.shT.neg
  · simpa [h] using m.shN.neg

theorem shWeakZ : Shallow m.weakZ := by
  unfold weakZ
  by_cases h : m.v.s = 1
  · simpa [h] using m.shN.neg
  · simpa [h] using m.shT.neg

theorem shStrongA : Shallow m.strongA := by
  unfold strongA
  by_cases h : m.v.s = 1
  · simpa [h] using m.shAp
  · simpa [h] using m.shAm.neg

theorem shWeakA : Shallow m.weakA := by
  unfold weakA
  by_cases h : m.v.s = 1
  · simpa [h] using m.shAm
  · simpa [h] using m.shAp.neg

lemma strong_weak_sum (x : X) :
    rel (m.strongZ x) + rel (m.weakZ x) = m.p x + m.q x := by
  by_cases h : m.v.s = 1 <;> simp [strongZ,weakZ,p,q,h,add_comm]

lemma flipV_b (x : X) : m.flipV.v.b x = -m.v.b x := by
  change m.v.flip.b x = _
  rw [PairGate.b_apply,PairGate.b_apply,PairGate.flip_minus]
  change -m.v.g x - -m.v.minus.g (-x) = _
  ring

lemma flip_b (x : X) : m.flip.u.b x = -m.u.b x := m.swap.flipV_b x

namespace ParRange

variable {m} {t r : ℝ} (h : m.ParRange 0 t r) {x : X}
include h

lemma u_static : m.u.w = 0 := by rw [h.u,zero_smul]
lemma u_same (x : X) : m.u.minus.g x = m.u.g x := m.u.minus_eq x (by rw [h.u_static]; rfl)
lemma u_odd (x : X) : m.u.g x - m.u.g (-x) = m.u.b x := by
  rw [PairGate.b_apply,h.u_same]

lemma weakV_eq (x : X) : m.weakV x = m.strongV x - r*m.v.b x := by
  have e : m.v.minus.g x = m.v.g x - m.v.s*(r*m.v.b x) := by
    rw [← h.delta_v]; rfl
  rcases m.v.sign with hs | hs <;> norm_num [strongV,weakV,e,hs]

lemma strongV_odd (x : X) :
    m.strongV x - m.strongV (-x) = (1+r)*m.v.b x := by
  have eq := m.v.b_apply x
  have en := m.v.b_apply (-x)
  rw [map_neg,neg_neg] at en
  have d : m.v.minus.g x = m.v.g x - m.v.s*(r*m.v.b x) := by rw [← h.delta_v]; rfl
  have d' : m.v.minus.g (-x) = m.v.g (-x) + m.v.s*(r*m.v.b x) := by
    change m.v.g (-x) - m.v.delta (-x) = _
    rw [map_neg,h.delta_v]; ring
  rcases m.v.sign with hs | hs
  · simp only [strongV,hs,ite_true]
    rw [hs] at d'
    linarith only [eq,d']
  · simp only [strongV,hs,show (-1 : ℝ) ≠ 1 by norm_num,ite_false]
    rw [hs] at d'
    linarith only [en,d']

lemma weakV_odd (x : X) :
    m.weakV x - m.weakV (-x) = (1-r)*m.v.b x := by
  rw [h.weakV_eq,h.weakV_eq,map_neg]
  linarith only [h.strongV_odd x]

lemma strong_eq (x : X) :
    m.v.s * (peak5 x - rel (m.u.g x)) = m.strongA x + rel (m.strongV x) - rel (m.strongZ x) := by
  have ep := m.plus x
  have en := m.minus x
  change peak5 x = m.Am x + m.u.s * rel (m.u.minus.g x) +
    m.v.s * rel (m.v.minus.g x) + m.q x at en
  simp only [Gate.val,h.sign,h.u_same,Twin.p,Twin.q] at ep en
  rcases m.v.sign with hs | hs
  · rw [hs] at ep
    simp only [strongA,strongV,strongZ,hs,ite_true]
    linarith only [ep]
  · rw [hs] at en
    simp only [strongA,strongV,strongZ,hs,show (-1 : ℝ) ≠ 1 by norm_num,ite_false]
    linarith only [en]

lemma weak_eq (x : X) :
    m.v.s * (peak5 x - rel (m.u.g x)) = m.weakA x + rel (m.weakV x) + rel (m.weakZ x) := by
  have ep := m.plus x
  have en := m.minus x
  change peak5 x = m.Am x + m.u.s * rel (m.u.minus.g x) +
    m.v.s * rel (m.v.minus.g x) + m.q x at en
  simp only [Gate.val,h.sign,h.u_same,Twin.p,Twin.q] at ep en
  rcases m.v.sign with hs | hs
  · rw [hs] at en
    simp only [weakA,weakV,weakZ,hs,ite_true]
    linarith only [en]
  · rw [hs] at ep
    simp only [weakA,weakV,weakZ,hs,show (-1 : ℝ) ≠ 1 by norm_num,ite_false]
    linarith only [ep]

lemma strongA_eq (x : X) : m.strongA x - m.weakA x = -(t*m.v.b x) := by
  have e := (m.sub_eq x).trans (h.D x)
  by_cases hs : m.v.s = 1 <;> simp only [strongA,weakA,hs,ite_true,ite_false] <;> linarith only [e]

lemma static_balance (x : X) :
    m.p x + m.q x = rel (m.strongV x) - rel (m.weakV x) - t*m.v.b x := by
  linarith only [h.strong_eq x,h.weak_eq x,h.strongA_eq x,m.strong_weak_sum x]

lemma strongV_lo (hx : 0 < m.v.b x) : t*m.v.b x ≤ m.strongV x := by
  have hi : t*m.v.b x ≤ rel (m.strongV x) := by
    linarith only [h.static_balance x,m.p_nonneg x,m.q_nonneg x,rel_nonneg (m.weakV x)]
  rcases le_max_iff.mp hi with h₁ | h₁
  · exact (not_lt_of_ge h₁ (mul_pos h.lo hx)).elim
  · exact h₁

lemma strongV_pos (hx : 0 < m.v.b x) : 0 < m.strongV x :=
  (mul_pos h.lo hx).trans_le (h.strongV_lo hx)

lemma strongV_top (hx : m.v.b x < 0) : m.strongV x ≤ (r-t)*m.v.b x := by
  have hb := h.static_balance x
  rw [h.weakV_eq] at hb
  by_contra! hn
  have hw : 0 < m.strongV x - r*m.v.b x := by linarith only [hn,mul_neg_of_pos_of_neg h.lo hx]
  rw [rel_of_nonneg hw.le] at hb
  rcases le_total 0 (m.strongV x) with hp|hp
  · rw [rel_of_nonneg hp] at hb
    linarith only [hb,m.p_nonneg x,m.q_nonneg x,mul_neg_of_pos_of_neg (sub_pos.mpr h.hi) hx]
  · rw [rel_of_nonpos hp] at hb
    linarith only [hb,m.p_nonneg x,m.q_nonneg x,hn]

lemma strongV_neg (hx : m.v.b x < 0) : m.strongV x < 0 :=
  (h.strongV_top hx).trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr h.hi) hx)

lemma strongV_hi (hx : 0 < m.v.b x) : m.strongV x ≤ (1+t)*m.v.b x := by
  have hh := h.strongV_top (x:=-x) (by rw [map_neg]; exact neg_lt_zero.mpr hx)
  rw [map_neg] at hh
  linarith only [h.strongV_odd x,hh]

lemma strongV_zero (hx : x ∈ m.W) : m.strongV x = 0 := by
  simp [strongV,m.v.minus_eq _ (h.vw_zero hx),h.zero x hx]

lemma weakV_zero (hx : x ∈ m.W) : m.weakV x = 0 := by
  rw [h.weakV_eq,h.strongV_zero hx,LinearMap.mem_ker.mp hx,mul_zero,sub_zero]

lemma pair_total_pos {y : X} (hy : m.v.b y ≠ 0) :
    0 < m.p y + m.q y + (m.p (-y) + m.q (-y)) := by
  suffices aux : ∀ x, 0 < m.v.b x → 0 < m.p x + m.q x + (m.p (-x) + m.q (-x)) by
    rcases hy.lt_or_gt with hn|hp
    · simpa [add_comm] using aux (-y) (by simpa using hn)
    · exact aux y hp
  intro z hz
  have hn : m.v.b (-z) < 0 := by simpa using hz
  rw [h.static_balance,h.static_balance,rel_of_nonneg (h.strongV_pos hz).le,
      rel_of_nonpos (h.strongV_neg hn).le,map_neg,h.weakV_eq,h.weakV_eq,map_neg]
  have hh : m.strongV (-z)-r*(-m.v.b z) = m.strongV z - m.v.b z := by
    linarith only [h.strongV_odd z]
  rw [hh]
  have h₁ := h.strongV_lo hz
  have h₂ := h.strongV_hi hz
  have h₃ := mul_pos h.lo hz
  have h₄ := mul_pos (sub_pos.mpr h.hi) hz
  rcases le_total 0 (m.strongV z - r*m.v.b z) with hp|hp
  <;> rcases le_total 0 (m.strongV z - m.v.b z) with hq|hq
  <;> first | rw [rel_of_nonneg hp] | rw [rel_of_nonpos hp]
  all_goals first | rw [rel_of_nonneg hq] | rw [rel_of_nonpos hq]
  all_goals linarith only [h₁,h₂,h₃,h₄,hz]

lemma static_flip : m.flip.ParRange 0 t r := by simpa using h.flip
lemma static_flipV : m.flipV.ParRange 0 (r-t) r := by simpa using h.flipV

end ParRange
end MaxFive.Twin
end
end

/- ParZeroFour -/
section
noncomputable section
namespace MaxFive.Rect
open Four

def four : Y →ₗ[ℝ] Space := LinearMap.pi fun i =>
  ![height+(axisX+axisV), height-(axisX+axisV),
    -height+(axisX-axisV), -height-(axisX-axisV)] i

lemma four_surj (y : Space) : ∃ (x : Y) (b : ℝ), ∀ i, four x i = y i + b := by
  let u := (y 0-y 1+y 2-y 3)/4
  let v := (y 0-y 1-y 2+y 3)/4
  let t := (y 0+y 1-y 2-y 3)/4
  let b := -(y 0+y 1+y 2+y 3)/4
  refine ⟨(u,v,t),b,fun i => ?_⟩
  fin_cases i
  · change t+(u+v) = y 0+b
    unfold t u v b
    ring
  · change t-(u+v) = y 1+b
    unfold t u v b
    ring
  · change -t+(u-v) = y 2+b
    unfold t u v b
    ring
  · change -t-(u-v) = y 3+b
    unfold t u v b
    ring

lemma four_gap (x : Y) : gap (four x) = 4*x.2.2 := by
  change x.2.2+(x.1+x.2.1)+(x.2.2-(x.1+x.2.1)) -
    (-x.2.2+(x.1-x.2.1)+(-x.2.2-(x.1-x.2.1))) = _
  ring

lemma peak_pairs (π : Equiv.Perm (Fin 4)) (x : Space) :
    MaxSaturation.peak x = max (max (x (π 0)) (x (π 1))) (max (x (π 2)) (x (π 3))) := by
  have h := peak_reindex π (fun i => x (π i))
  rw [reindex_back] at h
  exact h

lemma four_peak (x : Y) : MaxSaturation.peak (four x) = D 1 x := by
  rw [peak_pairs (Equiv.refl (Fin 4))]
  change max (max (x.2.2+(x.1+x.2.1)) (x.2.2-(x.1+x.2.1)))
    (max (-x.2.2+(x.1-x.2.1)) (-x.2.2-(x.1-x.2.1))) = _
  have max_abs (p q : ℝ) : max (p+q) (p-q) = |q|+p := by
    rw [sub_eq_add_neg,max_add_add_left,← abs_eq_max_neg,add_comm]
  rw [max_abs,max_abs]
  simp [D,sub_eq_add_neg]

lemma no_min {f g : Y → ℝ} (hf : Shallow f) (hg : Shallow g)
    (he : ∀ x, D 1 x = min (f x) (g x)) : False :=
  peak4_not_min_slice four four_surj hf hg fun x => (four_peak x).trans (he x)

private def tag (i j : Fin 4) : Space := fun l =>
  (if i=l then 1 else 0) + (if j=l then 1 else 0)

private lemma tag_gap (i j : Fin 4) : 1-gap (tag i j) ≠ 0 := by
  rw [gap_eq]
  fin_cases i <;> fin_cases j <;> norm_num [fstSum,sndSum,tag]

private def lift (π : Equiv.Perm (Fin 4)) : Y →ₗ[ℝ] Space :=
  four - (gap.comp four).smulRight (tag (π 0) (π 1))

private lemma lift_at (π : Equiv.Perm (Fin 4)) (x : Y) (i : Fin 4) :
    lift π x i = four x i - gap (four x) * tag (π 0) (π 1) i := rfl

private theorem lift_surj (π : Equiv.Perm (Fin 4)) (y : Space) :
    ∃ (x : Y) (b : ℝ), ∀ i, lift π x i = y i + b := by
  let z := tag (π 0) (π 1)
  let t := gap y / (1-gap z)
  obtain ⟨x,b,h⟩ := four_surj (y+t • z)
  have hh (i : Fin 4) : four x i = y i + t*z i + b := h i
  have ht : t*(1-gap z) = gap y := div_mul_cancel₀ _ (tag_gap _ _)
  have hg : gap (four x) = t := by
    simp only [gap_eq,fstSum,sndSum,hh] at ht ⊢
    linarith only [ht]
  refine ⟨x,b,fun i => ?_⟩
  rw [lift_at,hg,hh]
  change y i + t*z i + b - t*z i = y i + b
  ring

private lemma lift_pair (π : Equiv.Perm (Fin 4)) (x : Y) :
    max (lift π x (π 0)) (lift π x (π 1)) =
      max (four x (π 0)) (four x (π 1)) - 4*x.2.2 ∧
    max (lift π x (π 2)) (lift π x (π 3)) = max (four x (π 2)) (four x (π 3)) := by
  simp [lift_at,tag,four_gap,sub_eq_add_neg,max_add_add_right]

private lemma add_relu (u v : ℝ) : v + rel (u-v) = max u v := by
  rcases le_total u v with h | h
  · rw [rel_of_nonpos (sub_nonpos.mpr h),add_zero,max_eq_right h]
  · rw [rel_of_nonneg (sub_nonneg.mpr h),max_eq_left h]
    ring

lemma shifted_no_min {R K f g : Y → ℝ}
    (hr : Shallow R) (hk : Shallow K)
    (hm : ∀ x, D 1 x = R x + rel (K x))
    (hf : Shallow f) (hg : Shallow g)
    (he : ∀ x, rel (K x - 4*x.2.2) = min (f x) (g x)) : False := by
  obtain ⟨π,hp,hn⟩ := peak4_max_pairs_slice four four_surj (hr.add hk) hr
    (fun x => by
      rw [four_peak,hm,← add_relu (R x+K x) (R x),add_sub_cancel_left])
  apply peak4_not_min_slice (lift π) (lift_surj π) (hr.add hf) (hr.add hg)
  intro x
  rw [peak_pairs π,(lift_pair π x).1,(lift_pair π x).2,← hp,← hn]
  change max (R x + K x - 4*x.2.2) (R x) = min (R x + f x) (R x + g x)
  rw [min_add_add_left,← he,← add_relu]
  congr 2
  ring

end MaxFive.Rect
end
end

/- ParZeroProbe -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive
namespace Twin.Static
open Rect

abbrev Map := Y →ₗ[ℝ] X
abbrev Ray (z : X) (L : Map) (f : X → ℝ) (d : Y → ℝ) :=
  Jet (fun x => f (z + L x)) 0 d

structure View (z : X) (L : Map) (f : X → ℝ) where
  d : Y → ℝ
  sh : Shallow d
  jet : Ray z L f d

namespace View
variable {f : X → ℝ} {z : X} {L : Map} (v : View z L f)

def out (y : Y) := relJet (f z) (v.d y)

theorem rectify : Ray z L (fun x => rel (f x)) v.out := by
  unfold out
  simpa only [map_zero,add_zero,Ray] using v.jet.rectify

theorem closed (hz : f z < 0) (y : Y) : v.out y = 0 := relJet_neg hz _
theorem active (hz : 0 < f z) (y : Y) : v.out y = v.d y := relJet_pos hz _
theorem fresh (hz : f z = 0) (y : Y) : v.out y = rel (v.d y) := by
  rw [out,hz,relJet_zero]

theorem shOut (hz : f z ≠ 0) : Shallow v.out := by
  rcases hz.lt_or_gt with h|h
  · rw [funext (v.closed h)]
    exact Shallow.zero
  · rw [funext (v.active h)]
    exact v.sh

theorem along (x : Y) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, f (z + a • L x) = f z + a*v.d x := by
  simpa only [map_zero,add_zero,zero_add,map_smul] using v.jet x

theorem exists_view (hf : Shallow f) (z : X) (L : Map) : Nonempty (View z L f) := by
  obtain ⟨D,hj,hd⟩ := hf.jet z
  exact ⟨fun y => D (L y),hd.comp L,hj.germ_comp L⟩

theorem diff (v' : View (-z) (-L) f) {b : Form X}
    (h : ∀ x, f x - f (-x) = b x) (x : Y) :
    v.d x - v'.d x = b (L x) := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,h₁,h₂⟩ := (hp.and ((v.along x).and (v'.along x))).exists
  rw [LinearMap.neg_apply,smul_neg,← neg_add] at h₂
  have eq := h (z+t • L x)
  rw [h₁,h₂,map_add,map_smul,smul_eq_mul] at eq
  apply mul_left_cancel₀ ht.ne'
  linarith only [eq,h z]

theorem cmp (v' : View (-z) (-L) f) (hf : Shallow f) :
    ∃ b : Form Y, ∀ x, v.d x - v'.d x = b x := by
  obtain ⟨b,hb⟩ := hf.odd
  exact ⟨b.comp L,v.diff v' hb⟩

theorem sign_at {x : Y} (h : f z = 0)
    (hs : ∀ᶠ a : ℝ in 𝓝[>] 0, f (z + a • L x) ≤ 0) : v.d x ≤ 0 := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,h₁,h₂⟩ := (hp.and ((v.along x).and hs)).exists
  rw [h₁,h,zero_add] at h₂
  exact nonpos_of_mul_nonpos_right h₂ ht

theorem sign_at' {x : Y} (h : f z = 0)
    (hs : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 ≤ f (z + a • L x)) : 0 ≤ v.d x := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,h₁,h₂⟩ := (hp.and ((v.along x).and hs)).exists
  rw [h₁,h,zero_add] at h₂
  exact nonneg_of_mul_nonneg_right h₂ ht

end View

structure Data (m : Twin) (z : X) (L : Map) where
  k : View z L m.u.g
  h : View z L m.strongV
  j : View z L m.weakV
  p : View z L m.strongZ
  q : View z L m.weakZ
  A : View z L m.strongA
  B : View z L m.weakA

namespace Data
variable {m : Twin} {z : X} {L : Map} {M : Y → ℝ} {t r : ℝ}

theorem get (m : Twin) (z : X) (L : Map) : Nonempty (Data m z L) := by
  obtain ⟨k⟩ := View.exists_view m.u.sh z L
  obtain ⟨h⟩ := View.exists_view m.shStrongV z L
  obtain ⟨j⟩ := View.exists_view m.shWeakV z L
  obtain ⟨p⟩ := View.exists_view m.shStrongZ z L
  obtain ⟨q⟩ := View.exists_view m.shWeakZ z L
  obtain ⟨A⟩ := View.exists_view m.shStrongA z L
  obtain ⟨B⟩ := View.exists_view m.shWeakA z L
  exact ⟨k,h,j,p,q,A,B⟩

variable (d : Data m z L) (h : m.ParRange 0 t r)
include h

theorem strong (hm : Ray z L peak5 M) (x : Y) :
    m.v.s * (M x - d.k.out x) = d.A.d x + d.h.out x - d.p.out x := by
  have eq := ((hm.sub d.k.rectify).mul m.v.s)
  have hs := (d.A.jet.add d.h.rectify).sub d.p.rectify
  have e : (fun y => m.v.s * (peak5 (z+L y) - rel (m.u.g (z+L y)))) =
      (fun y => m.strongA (z+L y) + rel (m.strongV (z+L y)) - rel (m.strongZ (z+L y))) :=
    funext fun y => h.strong_eq _
  rw [e] at eq
  exact congrFun (eq.unique hs) x

theorem weak (hm : Ray z L peak5 M) (x : Y) :
    m.v.s * (M x - d.k.out x) = d.B.d x + d.j.out x + d.q.out x := by
  have eq := ((hm.sub d.k.rectify).mul m.v.s)
  have hs := (d.B.jet.add d.j.rectify).add d.q.rectify
  have e : (fun y => m.v.s * (peak5 (z+L y) - rel (m.u.g (z+L y)))) =
      (fun y => m.weakA (z+L y) + rel (m.weakV (z+L y)) + rel (m.weakZ (z+L y))) :=
    funext fun y => h.weak_eq _
  rw [e] at eq
  exact congrFun (eq.unique hs) x

theorem AB (x : Y) : d.A.d x - d.B.d x = -(t*m.v.b (L x)) := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨a,ha,h₁,h₂⟩ := (hp.and ((d.A.along x).and (d.B.along x))).exists
  have eq := h.strongA_eq (z+a • L x)
  rw [h₁,h₂,map_add,map_smul,smul_eq_mul] at eq
  apply mul_left_cancel₀ ha.ne'
  linarith only [eq,h.strongA_eq z]

theorem hj (x : Y) : d.h.d x - d.j.d x = r*m.v.b (L x) := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨a,ha,h₁,h₂⟩ := (hp.and ((d.h.along x).and (d.j.along x))).exists
  have eq := h.weakV_eq (z+a • L x)
  rw [h₁,h₂,map_add,map_smul,smul_eq_mul] at eq
  apply mul_left_cancel₀ ha.ne'
  linarith only [eq,h.weakV_eq z]

end Data
end Twin.Static
namespace Chart
open Twin.Static Rect
variable {o : OddData} (C : Chart o)

def tri : Map := C.xLin 0 height (axisX+axisV) (axisX-axisV)
  (-(C.α • (axisX+axisV) + C.β • (axisX-axisV)))

theorem tri_eq (y : Y) : C.tri y = C.x 0 y.2.2 (y.1+y.2.1) (y.1-y.2.1)
    (-(C.α*(y.1+y.2.1) + C.β*(y.1-y.2.1))) := rfl

theorem tri_pos : Ray C.Z (-C.tri) peak5 (fun _ => 0) := by
  have hz : C.Z = e5 (C.π 4) := by
    apply C.ext <;> simp [Chart.Z,Chart.x,Chart.raw,e5]
  rw [Ray,hz]
  convert (Jet.peak5_e (C.π 4)).germ_comp (-C.tri) using 1
  funext y
  rw [LinearMap.neg_apply,Pi.neg_apply,C.tri_eq,C.x4]
  ring

theorem tri_neg : Ray (-C.Z) C.tri peak5 (Rect.D 1) := by
  let p (i : Fin 5) : Form X := LinearMap.proj (C.π i)
  have hit (i : Fin 5) (x : X) : p i x = x (C.π i) := rfl
  have h0 : p 0 (-C.Z) = 0 := by simp [hit,Z,C.x0]
  have h1 : p 1 (-C.Z) = 0 := by simp [hit,Z,C.x1]
  have h2 : p 2 (-C.Z) = 0 := by simp [hit,Z,C.x2]
  have h3 : p 3 (-C.Z) = 0 := by simp [hit,Z,C.x3]
  have h4 : p 4 (-C.Z) = -1 := by simp [hit,Z,C.x4]
  have ha := (Jet.lin (z := -C.Z) (p 0)).max_eq (Jet.lin (p 1)) (h0.trans h1.symm)
  have hb := (Jet.lin (z := -C.Z) (p 2)).max_eq (Jet.lin (p 3)) (h2.trans h3.symm)
  have hc := ha.max_eq hb (by rw [h0,h1,h2,h3])
  have hd := hc.max_left (Jet.lin (p 4)) (by rw [h4,h0,h1,h2,h3]; norm_num)
  intro y
  have hdir : max (max (p 0 (C.tri y)) (p 1 (C.tri y)))
      (max (p 2 (C.tri y)) (p 3 (C.tri y))) = Rect.D 1 y := by
    rw [C.tri_eq,hit,hit,hit,hit,C.x0,C.x1,C.x2,C.x3,Rect.D]
    simp only [zero_add,sub_eq_add_neg,max_add_add_left,← abs_eq_max_neg,one_mul]
    rw [add_comm y.2.2,add_comm (-y.2.2)]
  simp only [zero_add,map_zero,add_zero,map_smul]
  rw [← hdir,SliceCore.peak_perm C.π (-C.Z)]
  filter_upwards [hd (C.tri y)] with r hr
  rw [SliceCore.peak_perm C.π (-C.Z + r • C.tri y)]
  exact hr

end Chart
end MaxFive
end
end

/- ParZeroResidual -/
section
noncomputable section
namespace MaxFive.Twin.Static
open Rect

def HasMin (M : Y → ℝ) : Prop :=
  ∃ f g : Y → ℝ, Shallow f ∧ Shallow g ∧ ∀ y, M y = min (f y) (g y)

namespace HasMin
variable {M f g : Y → ℝ}

theorem self (hf : Shallow f) : HasMin f := ⟨_,_,hf,hf,fun y => (min_self _).symm⟩

theorem branch (hf : Shallow f) (hg : Shallow g)
    (he : ∀ x, M x = f x - rel (g x)) : HasMin M := by
  refine ⟨_,_,hf,hf.sub hg,fun y => ?_⟩
  rw [he]
  rcases le_total (g y) 0 with h|h
  · rw [rel_of_nonpos h,sub_zero,min_eq_left (by linarith only [h])]
  · rw [rel_of_nonneg h,min_eq_right (by linarith only [h])]

theorem congr (h : HasMin f) (he : ∀ x, M x = f x) : HasMin M := by
  rw [funext he]
  exact h

theorem no_D (h : HasMin f) (hg : Shallow g) (he : ∀ x, Rect.D 1 x = f x + g x) : False := by
  obtain ⟨u,v,hu,hv,he'⟩ := h
  exact no_min (hu.add hg) (hv.add hg) fun y => by rw [he,he',min_add_add_right]

end HasMin

namespace Data
variable {m : Twin} {z : X} {L : Map} {t r : ℝ} {M : Y → ℝ}
variable (d : Data m z L)

def body (M : Y → ℝ) (x : Y) := m.v.s * (M x - d.k.out x)

theorem flat_iff : Shallow (d.body M) ↔ Shallow (fun x => M x - d.k.out x) := by
  refine ⟨fun e => ?_,fun e => e.mul _⟩
  convert e.mul m.v.s using 1
  funext x
  rcases m.v.sign with h|h <;> simp [body,h]

variable (h : m.ParRange 0 t r) (hm : Ray z L peak5 M)
include h hm

theorem flat_weak (hj : Shallow d.j.out) (hq : Shallow d.q.out) : Shallow (d.body M) := by
  rw [show d.body M = _ from funext (d.weak h hm)]
  exact (d.B.sh.add hj).add hq

theorem flat_strong (hz : m.v.b z ≠ 0) (hp : Shallow d.p.out) : Shallow (d.body M) := by
  rw [show d.body M = _ from funext (d.strong h hm)]
  have hn : m.strongV z ≠ 0 := hz.lt_or_gt.elim (fun e => (h.strongV_neg e).ne)
    (fun e => (h.strongV_pos e).ne')
  exact (d.A.sh.add (d.h.shOut hn)).sub hp

theorem p0 (hz : m.v.b z ≠ 0) (hn : ¬ Shallow (d.body M)) : m.strongZ z = 0 := by
  by_contra e
  exact hn (d.flat_strong h hm hz (d.p.shOut e))

theorem jq0 (hn : ¬ Shallow (d.body M)) : m.weakV z = 0 ∨ m.weakZ z = 0 := by
  by_contra! e
  exact hn (d.flat_weak h hm (d.j.shOut e.1) (d.q.shOut e.2))

theorem secondary (hz : m.v.b z ≠ 0) (hn : ¬ Shallow (d.body M)) :
    rel (m.weakV z) + rel (m.weakZ z) = rel (m.strongV z) - t*m.v.b z := by
  have he := m.strong_weak_sum z
  rw [d.p0 h hm hz hn,rel_of_nonpos le_rfl] at he
  linarith only [he,h.static_balance z]

theorem q_active (hz : m.v.b z ≠ 0) (hn : ¬ Shallow (d.body M))
    (hj : m.weakV z = 0) : 0 < m.weakZ z := by
  have he := d.secondary h hm hz hn
  rw [hj,rel_of_nonpos le_rfl] at he
  by_contra! hq
  rw [rel_of_nonpos hq] at he
  rcases hz.lt_or_gt with hv|hv
  · linarith only [he,rel_nonneg (m.strongV z),mul_neg_of_pos_of_neg h.lo hv]
  · linarith only [he,h.weakV_eq z,hj,le_rel (m.strongV z),mul_pos (sub_pos.mpr h.hi) hv]

theorem min_body (hz : m.v.b z ≠ 0) : HasMin (d.body M) := by
  by_cases hn : Shallow (d.body M)
  · exact HasMin.self hn
  have hv : m.strongV z ≠ 0 := hz.lt_or_gt.elim (fun e => (h.strongV_neg e).ne)
    (fun e => (h.strongV_pos e).ne')
  exact HasMin.branch (d.A.sh.add (d.h.shOut hv)) d.p.sh fun y => by
    rw [body,d.strong h hm,d.p.fresh (d.p0 h hm hz hn)]

theorem min_neg_body (hz : m.v.b z ≠ 0) : HasMin (fun x => -d.body M x) := by
  by_cases hn : Shallow (d.body M)
  · exact HasMin.self hn.neg
  by_cases hj : m.weakV z = 0
  · have hq := d.q.shOut (d.q_active h hm hz hn hj).ne'
    exact HasMin.branch (d.B.sh.add hq).neg d.j.sh fun y => by
      rw [body,d.weak h hm,d.j.fresh hj]
      ring
  · have hq := (d.jq0 h hm hn).resolve_left hj
    exact HasMin.branch (d.B.sh.add (d.j.shOut hj)).neg d.q.sh fun y => by
      rw [body,d.weak h hm,d.q.fresh hq]
      ring

theorem min_minus (hz : m.v.b z ≠ 0) : HasMin (fun x => M x - d.k.out x) := by
  rcases m.v.sign with hs|hs
  · exact (d.min_body h hm hz).congr fun x => by simp [body,hs]
  · exact (d.min_neg_body h hm hz).congr fun x => by simp [body,hs]

theorem minus_min (hz : m.v.b z ≠ 0) : HasMin (fun x => d.k.out x - M x) := by
  rcases m.v.sign with hs|hs
  · exact (d.min_neg_body h hm hz).congr fun x => by simp [body,hs]
  · exact (d.min_body h hm hz).congr fun x => by simp [body,hs]

omit hm in
include d in
theorem vanishes (hp : Ray z L peak5 (Rect.D 1)) (hz : m.v.b z ≠ 0) :
    m.u.g z = 0 := by
  by_contra hn
  exact (d.min_minus h hp hz).no_D (d.k.shOut hn) fun y => (sub_add_cancel _ _).symm

end Data
end MaxFive.Twin.Static
end
end

/- ParZeroPoles -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Static
open Rect

structure Poles (m : Twin) (z : X) (L : Map) (t r : ℝ) where
  h : m.ParRange 0 t r
  low : Ray z L peak5 (Rect.D 1)
  high : Ray (-z) (-L) peak5 (fun _ => 0)
  neg : m.v.b z < 0
  onAxis : m.u.b z = 0
  step : ∀ x, m.u.b (L x) = 4*x.2.2
  n : Data m z L
  p : Data m (-z) (-L)

theorem kernel_D (l : Form Y) : ∃ x ∈ Rect.W, 0 < Rect.D 1 x ∧ l x = 0 := by
  let u : Y := (1,0,0)
  let v : Y := (0,1,0)
  have e : ∃ z ∈ Rect.W, (z.1 ≠ 0 ∨ z.2.1 ≠ 0) ∧ l z = 0 := by
    by_cases hu : l u = 0
    · exact ⟨u,rfl,Or.inl one_ne_zero,hu⟩
    · refine ⟨l u • v - l v • u, ?_, Or.inr ?_, ?_⟩
      · simp [memW,u,v]
      · simpa [u,v] using hu
      · simp [mul_comm]
  obtain ⟨z,hz,hn,hl⟩ := e
  exact ⟨z,hz,D_base_pos 1 hz hn,hl⟩

namespace Poles
variable {m : Twin} {z : X} {L : Map} {t r : ℝ} (P : Poles m z L t r)

include P
theorem gn : m.u.g z = 0 := P.n.vanishes P.h P.low P.neg.ne
theorem gp : m.u.g (-z) = 0 := by
  linarith only [P.h.u_odd z,P.onAxis,P.gn]
theorem pos : 0 < m.v.b (-z) := by rw [map_neg]; exact neg_pos.mpr P.neg

theorem kdiff (x : Y) : P.p.k.d x = P.n.k.d x - 4*x.2.2 := by
  linarith only [P.n.k.diff P.p.k P.h.u_odd x,P.step x]

theorem kout (x : Y) (hx : x ∈ Rect.W) : P.p.k.out x = P.n.k.out x := by
  rw [P.p.k.fresh P.gp,P.n.k.fresh P.gn,P.kdiff,memW.mp hx,mul_zero,sub_zero]

theorem nonflat : ¬ Shallow (P.n.body (Rect.D 1)) := by
  intro h
  obtain ⟨f,g,hf,hg,he⟩ := P.p.minus_min P.h P.high P.pos.ne'
  apply shifted_no_min (P.n.flat_iff.mp h) P.n.k.sh _ hf hg
  · intro x
    simpa only [P.p.k.fresh P.gp,P.kdiff,sub_zero] using he x
  · intro x
    rw [P.n.k.fresh P.gn,sub_add_cancel]

theorem p0 : m.strongZ z = 0 := P.n.p0 P.h P.low P.neg.ne P.nonflat
theorem hneg : m.strongV z < 0 := P.h.strongV_neg P.neg
theorem hpos : 0 < m.strongV (-z) := P.h.strongV_pos P.pos

theorem split :
    (0 < m.weakV z ∧ m.weakZ z = 0) ∨ (0 < m.weakZ z ∧ m.weakV z = 0) := by
  rcases P.n.jq0 P.h P.low P.nonflat with hv|hq
  · exact .inr ⟨P.n.q_active P.h P.low P.neg.ne P.nonflat hv,hv⟩
  · left
    refine ⟨?_,hq⟩
    by_contra! he
    have e := P.n.secondary P.h P.low P.neg.ne P.nonflat
    rw [hq,rel_of_nonpos le_rfl,rel_of_nonpos he,rel_of_nonpos P.hneg.le] at e
    linarith only [e,mul_neg_of_pos_of_neg P.h.lo P.neg]

theorem opposite (x : X) : m.strongV (-x) = m.weakV x - m.v.b x := by
  linarith only [P.h.strongV_odd x,P.h.weakV_eq x]

theorem jzero (hj : m.weakV z = 0) : t < 1 := by
  have lo := P.h.strongV_lo P.pos
  rw [P.opposite,hj,map_neg] at lo
  by_contra! he
  have ht : t = 1 := by
    rcases he.eq_or_lt with e|e
    · exact e.symm
    · linarith only [lo,mul_neg_of_pos_of_neg (sub_pos.mpr e) P.neg]
  apply P.nonflat
  apply P.n.flat_weak P.h P.low _ (P.n.q.shOut (P.n.q_active P.h P.low P.neg.ne P.nonflat hj).ne')
  suffices e : P.n.j.out = P.n.j.d by rw [e]; exact P.n.j.sh
  funext x
  rw [P.n.j.fresh hj]
  apply rel_of_nonneg
  apply P.n.j.sign_at' hj
  have hc : Continuous (fun a : ℝ => m.v.b z + a*m.v.b (L x)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have ha := hc.continuousAt.eventually_lt_const (by simpa using P.neg :
    m.v.b z + (0:ℝ)*m.v.b (L x) < 0)
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds] with a ha
  have hb : 0 < m.v.b (-(z + a • L x)) := by
    rw [map_neg,map_add,map_smul,smul_eq_mul]
    exact neg_pos.mpr ha
  have hh := P.h.strongV_lo hb
  rw [P.opposite,ht,one_mul,map_neg] at hh
  linarith only [hh]

theorem weak_plane :
    ∃ l : Form Y, ∀ x ∈ Rect.W, m.v.s*Rect.D 1 x =
      P.n.j.out x + P.n.q.out x - P.p.j.out x - P.p.q.out x + l x := by
  obtain ⟨l,hl⟩ := P.n.B.cmp P.p.B m.shWeakA
  refine ⟨l,fun x hx => ?_⟩
  have e := P.p.weak P.h P.high x
  rw [P.kout x hx] at e
  linarith only [P.n.weak P.h P.low x,e,hl x]

theorem strong_plane :
    ∃ l : Form Y, ∀ x ∈ Rect.W, m.v.s*Rect.D 1 x =
      -P.n.j.d x - rel (P.n.p.d x) + P.p.p.out x + l x := by
  obtain ⟨l,hl⟩ := P.n.A.cmp P.p.A m.shStrongA
  obtain ⟨b,hb⟩ := P.n.j.cmp P.p.j m.shWeakV
  let c : Form Y := r • (m.v.b.comp L)
  refine ⟨l+b+c,fun x hx => ?_⟩
  have e := P.p.strong P.h P.high x
  have a := P.n.strong P.h P.low x
  have j := P.p.hj P.h x
  rw [LinearMap.neg_apply,map_neg] at j
  rw [P.kout x hx,P.p.h.active P.hpos] at e
  rw [P.n.h.closed P.hneg,P.n.p.fresh P.p0] at a
  change _ = _ + (l x + b x + r*m.v.b (L x))
  linarith only [a,e,hl x,hb x,j]

theorem negative_sum (x : Y) :
    P.n.j.out x + P.n.q.out x + rel (P.n.p.d x) = -(t*m.v.b (L x)) := by
  have a := P.n.strong P.h P.low x
  rw [P.n.h.closed P.hneg,P.n.p.fresh P.p0] at a
  linarith only [a,P.n.weak P.h P.low x,P.n.AB P.h x]

theorem weak_plane' :
    ∃ l : Form Y, ∀ x ∈ Rect.W, m.v.s*Rect.D 1 x =
      -rel (P.n.p.d x) - P.p.j.out x - P.p.q.out x + l x := by
  obtain ⟨l,hl⟩ := P.weak_plane
  refine ⟨l - t • m.v.b.comp L,fun x hx => ?_⟩
  change _ = _ + (l x - t*m.v.b (L x))
  linarith only [P.negative_sum x,hl x hx]

end Poles
end MaxFive.Twin.Static
end
end

/- ParZeroShift -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Twin.Static
open Rect

theorem same_switch {u v : Y → ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (l k : Form Y) (hl : ∀ x, u x - v x = l x)
    (he : ∀ x ∈ Rect.W, s*Rect.D 1 x = rel (u x) - rel (v x) + k x) : False := by
  obtain ⟨x,hx,hp,hz⟩ := kernel_D l
  have hu := sub_eq_zero.mp ((hl x).trans hz)
  have hv := hl (-x)
  rw [map_neg,hz,neg_zero] at hv
  have hp' := he x hx
  have hn := he (-x) (Rect.W.neg_mem hx)
  rw [hu,sub_self,zero_add] at hp'
  rw [sub_eq_zero.mp hv,sub_self,zero_add,map_neg,← D_zero 1 hx] at hn
  rcases hs with e|e <;> rw [e] at hp' hn <;> linarith only [hp',hn,hp]

namespace Poles
variable {m : Twin} {z : X} {L : Map} {t r : ℝ} (P : Poles m z L t r)
include P

theorem disjoint (hj : m.weakV z = 0) (hj' : m.weakV (-z) = 0)
    (hq' : 0 < m.weakZ (-z)) : False := by
  have hq := P.n.q_active P.h P.low P.neg.ne P.nonflat hj
  obtain ⟨k,hk⟩ := P.weak_plane
  obtain ⟨l,hl⟩ := P.n.j.cmp P.p.j m.shWeakV
  obtain ⟨a,ha⟩ := P.n.q.cmp P.p.q m.shWeakZ
  apply same_switch m.v.sign l (a+k) hl
  intro x hx
  have e := hk x hx
  rw [P.n.j.fresh hj,P.n.q.active hq,P.p.j.fresh hj',P.p.q.active hq'] at e
  rw [LinearMap.add_apply]
  linarith only [e,ha x]

private theorem positive_closure (hj : 0 < m.weakV z) (hq : m.weakZ z = 0)
    (hj' : m.weakV (-z) = 0) : Shallow P.p.j.out := by
  have e := P.n.secondary P.h P.low P.neg.ne P.nonflat
  rw [hq,rel_of_nonpos le_rfl,rel_of_nonneg hj.le,rel_of_nonpos P.hneg.le] at e
  have hr : r = 1+t := by
    apply mul_right_cancel₀ P.neg.ne
    have a := P.h.weakV_eq (-z)
    rw [P.opposite,hj',map_neg] at a
    linarith only [a,e]
  suffices hv : P.p.j.out = fun _ => 0 by rw [hv]; exact Shallow.zero
  funext x
  rw [P.p.j.fresh hj']
  apply rel_of_nonpos
  apply P.p.j.sign_at hj'
  have hc : Continuous (fun a : ℝ => m.v.b (-z) + a*m.v.b ((-L) x)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have ha := hc.continuousAt.eventually_const_lt (by simpa using P.pos :
    0 < m.v.b (-z) + (0:ℝ)*m.v.b ((-L) x))
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds] with a ha
  have hb : 0 < m.v.b (-z + a • (-L) x) := by
    rw [map_add,map_smul,smul_eq_mul]
    exact ha
  rw [P.h.weakV_eq,hr]
  exact sub_nonpos.mpr (P.h.strongV_hi hb)

theorem positive_flat : Shallow (P.p.body fun _ => 0) := by
  by_contra hn
  have hp := P.p.p0 P.h P.high P.pos.ne' hn
  by_cases hj' : m.weakV (-z) = 0
  · have hq' := P.p.q_active P.h P.high P.pos.ne' hn hj'
    rcases P.split with ⟨hj,hq⟩|⟨_,hj⟩
    · exact hn (P.p.flat_weak P.h P.high (P.positive_closure hj hq hj') (P.p.q.shOut hq'.ne'))
    · exact P.disjoint hj hj' hq'
  have hq' := (P.p.jq0 P.h P.high hn).resolve_left hj'
  have cp := m.strong_weak_sum (-z)
  rw [hp,hq',rel_of_nonpos le_rfl] at cp
  have ct := P.h.pair_total_pos P.neg.ne
  have hj : m.weakV z = 0 := by
    rcases P.split with ⟨_,hq⟩|⟨_,hj⟩
    · have cn := m.strong_weak_sum z
      rw [P.p0,hq,rel_of_nonpos le_rfl] at cn
      linarith only [ct,cp,cn]
    · exact hj
  have he := P.h.static_balance (-z)
  rw [rel_of_nonneg P.hpos.le,P.opposite,hj,map_neg] at he
  rcases le_total (m.weakV (-z)) 0 with h|h
  · rw [rel_of_nonpos h] at he
    linarith only [he,cp,mul_neg_of_pos_of_neg (sub_pos.mpr (P.jzero hj)) P.neg]
  · have eq := P.h.weakV_eq (-z)
    rw [P.opposite,hj,map_neg] at eq
    rw [rel_of_nonneg h] at he
    linarith only [he,eq,cp,mul_neg_of_pos_of_neg (sub_pos.mpr P.h.hi) P.neg]

theorem shifted : Shallow (fun x => rel (P.n.k.d x - 4*x.2.2)) := by
  have e := P.p.flat_iff.mp P.positive_flat
  convert e.neg using 1
  funext x
  simp only [zero_sub,neg_neg,P.p.k.fresh P.gp,P.kdiff]

end Poles
end MaxFive.Twin.Static
end
end

/- ZeroLocalLower -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.Rect.ZeroLocal
open HorizonPos

variable {U C K Z : Y → ℝ} {x w : Y} {p q c b d m s : ℝ}

theorem positive_small : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin

private theorem along_le (hu : Along U x w p) (hc : Along C x w q)
    (he : U x = C x) (hl : ∀ y, U y ≤ C y) : p ≤ q := by
  obtain ⟨t,ht,h₁,h₂⟩ := (positive_small.and (Filter.Eventually.and hu hc)).exists
  have h := hl (x + t • w)
  rw [h₁,h₂,he] at h
  exact le_of_mul_le_mul_left (le_of_add_le_add_left h) ht

private theorem spike_local (h : ∀ᶠ y in 𝓝 x, U y = C y) (hc : Spike C x p q) :
    Spike U x p q := by
  constructor
  · filter_upwards [hc.pos,(ray x e).eventually h] with t ht he
    rw [he,h.self_of_nhds,ht]
  · filter_upwards [hc.neg,(ray x (-e)).eventually h] with t ht he
    rw [he,h.self_of_nhds,ht]

theorem spike_height (h : ∀ᶠ y in 𝓝 x, C y = p * height y) :
    Spike C x p (-p) := by
  apply spike_local h
  constructor <;> apply Eventually.of_forall <;> intro t <;>
    simp only [map_add,map_smul,map_neg,smul_eq_mul,show height e = 1 from rfl] <;> ring

/-- On opposite generic directions the vertical slopes of a correction
have a fixed sum. -/
def Shift (C : Y → ℝ) (s : ℝ) : Prop :=
  ∃ S : Finset (Form Y), ∀ z, GeneralPoint W S z →
    ∃ r, Spike C z r (-r) ∧ Spike C (-z) (s-r) (-(s-r))

theorem shift_zero : Shift (fun _ => 0) 0 := by
  refine ⟨∅,fun z _ => ⟨0,?_,?_⟩⟩ <;> constructor <;> simp [Along]

private theorem contact_zero
    (h : ∀ᶠ y in 𝓝 x, U y + p * height y = D 1 y)
    (hu : Spike U x (c+b+d) (c-b-d)) (hd : Spike (D 1) x m (-m)) : c = 0 := by
  have hh : Spike (fun y => p * height y) x p (-p) := spike_height (Eventually.of_forall fun _ => rfl)
  obtain ⟨hp,hn⟩ := (hu.add hh).unique (spike_local h hd)
  linarith only [hp,hn]

private theorem paired_bound {S : Finset (Form Y)}
    (hu : ∀ x, GeneralPoint W S x → ∃ d, TwinSpike U x c b d)
    (hc : Shift C s) (hb : ∀ x, x ∈ W → U x + C x = D 1 x)
    (hl : ∀ y, U y + C y ≤ D 1 y) (hm : m = 1 ∨ m = -1) :
    2*c+2*b+s ≤ 2*m ∧ 2*c-2*b-s ≤ -2*m := by
  classical
  obtain ⟨T,hT⟩ := hc
  obtain ⟨z,hz,hp,hn⟩ := regularSpot 1 (S ∪ T) m hm
  obtain ⟨r,h₁,h₂⟩ := hT z (hz.mono subset_union_right)
  obtain ⟨u,hr⟩ := hu z (hz.mono subset_union_left)
  have hh := hb z hz.mem
  have hg := hb (-z) hz.neg.mem
  have a₁ := along_le (hr.pos.pos.add h₁.pos) hp.pos hh hl
  have a₂ := along_le (hr.pos.neg.add h₁.neg) hp.neg hh hl
  have a₃ := along_le (hr.neg.pos.add h₂.pos) hn.pos hg hl
  have a₄ := along_le (hr.neg.neg.add h₂.neg) hn.neg hg hl
  exact ⟨by linarith only [a₁,a₃],by linarith only [a₂,a₄]⟩

/-- A shallow lower bound, corrected by a fixed mean slope, cannot agree
with the peak on a neighborhood of a boundary point. -/
theorem no_contact (hu : Shallow U) (hc : Shift C s)
    (hb : ∀ x, x ∈ W → U x + C x = D 1 x) (hl : ∀ y, U y + C y ≤ D 1 y)
    (hx : x ∈ W) (h : ∀ᶠ y in 𝓝 x, U y + p * height y = D 1 y) : False := by
  obtain ⟨F⟩ := frame_exists hu Shallow.zero Shallow.zero
  have hs : ∀ z, GeneralPoint W F.S z → ∃ d, TwinSpike U z F.c F.b d := by
    intro z hz
    obtain ⟨d,_,_,hd,_,_⟩ := F.get z hz
    exact ⟨d,hd⟩
  have ha := (paired_bound hs hc hb hl (m:=1) (Or.inl rfl)).2
  have hn := (paired_bound hs hc hb hl (m:=-1) (Or.inr rfl)).1
  obtain ⟨V,hV,ho,hx'⟩ := mem_nhds_iff.mp h
  obtain ⟨m,_,B,hB⟩ := F.inside 1 hx ho hx'
  have h' : ∀ᶠ y in 𝓝 B.z, U y + p * height y = D 1 y :=
    (show ∀ᶠ y in 𝓝 B.z, y ∈ V from ho.mem_nhds hB).mono fun _ hy => hV hy
  linarith only [ha,hn,contact_zero h' B.rr.pos B.dp]

end MaxFive.Rect.ZeroLocal
end
end

/- ZeroLocalBoundary -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.Rect.ZeroLocal
open HorizonPos

variable {U K Z : Y → ℝ} {x : Y}

structure Dark (Z : Y → ℝ) : Prop where
  each : ∀ x, x ∈ W → x ≠ 0 → Z x < 0 ∨ Z (-x) < 0
  both : ∃ x, x ∈ W ∧ Z x < 0 ∧ Z (-x) < 0

theorem vanish (L : Form Y) (hx : x ∈ W) (h : ∀ᶠ y in 𝓝 x, y ∈ W → L y = 0) :
    ∀ y, y ∈ W → L y = 0 := by
  intro y hy
  obtain ⟨t,ht,he⟩ := (positive_small.and ((ray x y).eventually h)).exists
  have h₁ := he (W.add_mem hx (W.smul_mem t hy))
  rw [map_add,h.self_of_nhds hx,zero_add,map_smul,smul_eq_mul] at h₁
  exact (mul_eq_zero.mp h₁).resolve_left ht.ne'

theorem even_of_patch (hk : Shallow K) (hx : x ∈ W)
    (h : ∀ᶠ y in 𝓝 x, y ∈ W → K y = K (-y)) : ∀ y, y ∈ W → K y = K (-y) := by
  obtain ⟨L,hl⟩ := hk.odd
  have hv := vanish L hx (h.mono fun y hy hw => by rw [← hl,hy hw,sub_self])
  exact fun y hy => sub_eq_zero.mp ((hl y).trans (hv y hy))

theorem Dark.even (h : Dark Z) (hz : Shallow Z) (hk : Shallow K)
    (he : ∀ x, x ∈ W → Z x < 0 → K x = 0) : ∀ y, y ∈ W → K y = K (-y) := by
  obtain ⟨x,hx,hp,hn⟩ := h.both
  apply even_of_patch hk hx
  filter_upwards [hz.cont.continuousAt.eventually (eventually_lt_nhds hp),
    (hz.cont.comp continuous_neg).continuousAt.eventually (eventually_lt_nhds hn)] with y hy hy'
  intro hw
  rw [he y hw hy,he (-y) (W.neg_mem hw) hy']

theorem Dark.force (h : Dark Z) (hz : Shallow Z) (hk : Shallow K)
    (he : ∀ x, x ∈ W → Z x < 0 → K x = 0) : ∀ y, y ∈ W → K y = 0 := by
  intro y hy
  by_cases h0 : y = 0
  · rw [h0,hk.at_zero]
  rcases h.each y hy h0 with hp | hn
  · exact he y hy hp
  · exact (h.even hz hk he y hy).trans (he (-y) (W.neg_mem hy) hn)

theorem Dark.clear (h : Dark Z) (hz : Shallow Z) (hu : Shallow U)
    (he : ∀ x, x ∈ W → D 1 x = U x + rel (Z x)) : ∀ y, y ∈ W → Z y ≤ 0 := by
  obtain ⟨L,hl⟩ := hu.odd
  have hd (y : Y) (hy : y ∈ W) : rel (Z y) - rel (Z (-y)) = -L y := by
    linarith only [he y hy,he (-y) (W.neg_mem hy),D_zero 1 hy,hl y]
  obtain ⟨x,hx,hp,hn⟩ := h.both
  have hv : ∀ y, y ∈ W → L y = 0 := by
    apply vanish L hx
    filter_upwards [hz.cont.continuousAt.eventually (eventually_lt_nhds hp),
      (hz.cont.comp continuous_neg).continuousAt.eventually (eventually_lt_nhds hn)] with y hy hy'
    intro hw
    have hs := hd y hw
    change Z (-y) < 0 at hy'
    rw [rel_of_nonpos hy.le,rel_of_nonpos hy'.le] at hs
    linarith only [hs]
  intro y hy
  by_cases h0 : y = 0
  · rw [h0,hz.at_zero]
  rcases h.each y hy h0 with hp | hn
  · exact hp.le
  · have hh := hd y hy
    rw [rel_of_nonpos hn.le,hv y hy] at hh
    linarith only [hh,le_rel (Z y)]

private theorem ker_point (L : Form Y) : ∃ x, x ∈ W ∧ x ≠ 0 ∧ L x = 0 := by
  let u : Y := (1,0,0)
  let v : Y := (0,1,0)
  by_cases hu : L u = 0
  · exact ⟨u,rfl,by simp [u],hu⟩
  refine ⟨L u • v - L v • u,?_,?_,?_⟩
  · simp [memW,u,v]
  · intro he
    have hh := congrArg (fun x : Y => x.2.1) he
    exact hu (by simpa [u,v] using hh)
  · simp [mul_comm]

private theorem peak_pos (hx : x ∈ W) (hn : x ≠ 0) : 0 < D 1 x := by
  apply D_base_pos 1 hx
  by_contra! he
  apply hn
  ext <;> simp [he.1,he.2,memW.mp hx]

theorem dark_bound (hz : Shallow Z) (hb : ∀ x ∈ W, Z x + Z (-x) ≤ -2 * D 1 x) :
    Dark Z := by
  constructor
  · intro x hx hn
    by_contra! he
    linarith only [hb x hx,peak_pos hx hn,he.1,he.2]
  · obtain ⟨L,hl⟩ := hz.odd
    obtain ⟨x,hx,hn,he⟩ := ker_point L
    refine ⟨x,hx,?_,?_⟩ <;> linarith only [hb x hx,peak_pos hx hn,he,hl x]

theorem dark_flip (L : Form Y) (he : ∀ x ∈ W, rel (Z x) = D 1 x + L x) :
    Dark (fun x => -Z x) := by
  constructor
  · intro x hx hn
    by_contra! h
    have hp := he x hx
    have hm := he (-x) (W.neg_mem hx)
    rw [map_neg,D_zero 1 (W.neg_mem hx),neg_neg] at hm
    rw [rel_of_nonpos (show Z x ≤ 0 by linarith only [h.1])] at hp
    rw [rel_of_nonpos (show Z (-x) ≤ 0 by linarith only [h.2])] at hm
    linarith only [hp,hm,peak_pos hx hn]
  · obtain ⟨x,hx,hn,h₀⟩ := ker_point L
    have hp := he x hx
    have hm := he (-x) (W.neg_mem hx)
    rw [map_neg,D_zero 1 (W.neg_mem hx),neg_neg] at hm
    refine ⟨x,hx,?_,?_⟩
    · by_contra! h
      rw [rel_of_nonpos (show Z x ≤ 0 by linarith only [h])] at hp
      linarith only [hp,h₀,peak_pos hx hn]
    · by_contra! h
      rw [rel_of_nonpos (show Z (-x) ≤ 0 by linarith only [h])] at hm
      linarith only [hm,h₀,peak_pos hx hn]

end MaxFive.Rect.ZeroLocal
end
end

