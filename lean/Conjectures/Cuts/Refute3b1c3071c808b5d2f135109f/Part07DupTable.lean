import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part03Jet
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part04SeamCoefficients
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part05HorizonPosAxis
import Conjectures.Cuts.Refute3b1c3071c808b5d2f135109f.Part06DupMixGap

/- DupTable -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.DupMix.Table

variable {α σ c d e p q r a b i j z : ℝ} {U V H : ℝ → ℝ → ℝ}

private theorem small_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin

private theorem axis_vanish {F : ℝ → ℝ} (hc : Continuous F) (ha : |α| < 1)
    (he : ∀ x, α*x + psi (F x) x ≤ 0) : F 0 = 0 := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hn : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝 0) := by simpa using ht.neg
  rcases lt_trichotomy (F 0) 0 with h | h | h
  · have hf : Tendsto (fun x : ℝ => F (-x)) (𝓝[>] 0) (𝓝 (F 0)) :=
      hc.continuousAt.tendsto.comp hn
    obtain ⟨x, hx, hv⟩ := (small_pos.and (hf.eventually_lt hn h)).exists
    have e := he (-x)
    rw [psi_neg_right, psi_of_le hx.le hv.le] at e
    linarith only [e, mul_lt_mul_of_pos_right (abs_lt.mp ha).2 hx]
  · exact h
  · have hf : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hc.continuousAt.tendsto.comp ht
    obtain ⟨x, hx, hv⟩ := (small_pos.and (ht.eventually_lt hf h)).exists
    have e := he x
    rw [psi_of_ge hx.le hv.le] at e
    linarith only [e, mul_lt_mul_of_pos_right (abs_lt.mp ha).1 hx]

variable (h : Table α σ c d e p q r a b i j z U V H)
include h

private theorem unit_le (x : ℝ) :
    α*x + psi (U x 1 + p) x ≤ 0 ∧ α*x + psi (U x 1 - p) x ≤ 0 := by
  have hp := h.Todd x 1
  have hn := h.Todd (-x) (-1)
  rw [mul_one] at hp
  rw [h.coreU.even, h.coreV.even, show U x 1 + p*(-1) = U x 1 - p by ring, psi_neg_right] at hn
  by_cases hz : z = 0
  · rw [ite_eq_left hz] at hp hn
    have low := neg_le_psi (V x 1 + (q*x+r*1)) 1
    have up := psi_le (V x 1 + (q*(-x)+r*(-1))) (-1)
    rw [abs_one] at low
    rw [abs_neg, abs_one] at up
    exact ⟨by linarith only [hp, low], by linarith only [hn, up]⟩
  · rw [ite_eq_right hz] at hp hn
    exact ⟨by linarith only [hp], by linarith only [hn]⟩

theorem axis_U : U 0 1 = 0 ∧ p = 0 := by
  have hp := axis_vanish (F := fun x => U x 1 + p) (h.coreU.c₂.add continuous_const)
    h.ab (fun x => (h.unit_le x).1)
  have hn := axis_vanish (F := fun x => U x 1 - p) (h.coreU.c₂.sub continuous_const)
    h.ab (fun x => (h.unit_le x).2)
  constructor <;> linarith only [hp, hn]

private theorem inactive_bound (hz : z = 0) : V 0 1 + r ≤ -1 ∧ V 0 1 - r ≤ -1 := by
  have hp := h.Todd 0 1
  have hn := h.Todd 0 (-1)
  have ev : V 0 (-1) = V 0 1 := by simpa using h.coreV.even 0 1
  rw [ite_eq_left hz, psi_zero_right] at hp
  rw [ite_eq_left hz, psi_zero_right, ev, psi_neg_right] at hn
  simp only [mul_zero, mul_one, zero_add, add_zero, mul_neg_one] at hp hn
  rw [← sub_eq_add_neg (V 0 1)] at hn
  exact ⟨(psi_eq_bot_iff zero_lt_one).mp (by linarith only [hp]),
    (psi_eq_bot_iff zero_lt_one).mp (by linarith only [hn])⟩

theorem axis_H : H 0 1 = 0 ∧ j = 0 := by
  have hv (y : ℝ) (hy : y = 1 ∨ y = -1) :
      (if z = 0 then rel (V 0 y + (q*0+r*y+y)) else 0) = 0 := by
    by_cases hz : z = 0
    · rw [ite_eq_left hz]
      apply rel_of_nonpos
      rcases hy with rfl | rfl
      · linarith only [(h.inactive_bound hz).1]
      · rw [show V 0 (-1) = V 0 1 by simpa using h.coreV.even 0 1]
        linarith only [(h.inactive_bound hz).2]
    · rw [ite_eq_right hz]
  have hp := h.Tfull 0 1
  have hn := h.Tfull 0 (-1)
  rw [hv _ (Or.inl rfl)] at hp
  rw [hv _ (Or.inr rfl), show H 0 (-1) = H 0 1 by simpa using h.coreH.even 0 1,
    show U 0 (-1) = U 0 1 by simpa using h.coreU.even 0 1] at hn
  simp [h.axis_U.1, h.axis_U.2, rel] at hp hn
  constructor <;> linarith only [hp, hn]

theorem axis_coeff : c = 0 ∧ b = 0 := by
  have hp := h.Sfull 0 1
  have hn := h.Sfull 0 (-1)
  rw [show H 0 (-1) = H 0 1 by simpa using h.coreH.even 0 1,
    show U 0 (-1) = U 0 1 by simpa using h.coreU.even 0 1] at hn
  simp only [mul_zero, zero_add, add_zero, h.Splate, h.axis_U.1, h.axis_H.1] at hp hn
  norm_num [rel] at hp hn
  rcases h.sign with hs | hs <;> rw [hs] at hp hn <;> constructor <;>
    linarith only [hp, hn, le_max_left 0 c, le_max_left 0 (-c),
      le_max_right 0 c, le_max_right 0 (-c)]

private theorem near_V {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    V (-x) 1 = x*(2-d)+(e-1) := by
  have hu := (h.unit_le (-x)).1
  rw [h.axis_U.2, add_zero, psi_neg_right] at hu
  have hu' : -x < U (-x) 1 := by
    by_contra! bad
    rw [psi_of_le hx.le bad] at hu
    linarith only [hu, mul_lt_mul_of_pos_right (abs_lt.mp h.ab).2 hx]
  have hs := h.Sodd x (-1)
  rw [show U x (-1) = U (-x) 1 by simpa using h.coreU.even (-x) 1,
    show V x (-1) = V (-x) 1 by simpa using h.coreV.even (-x) 1,
    h.axis_coeff.1, zero_mul, add_zero,
    psi_of_ge hx.le (by linarith only [hu']), psi_neg_right,
    abs_of_nonpos (by linarith only [hx'])] at hs
  have hclip : |psi (V (-x) 1 + (d*x+e*(-1))) 1| < 1 := by
    rw [abs_lt]
    constructor <;> linarith only [hx, hx', hs]
  rw [psi_inner hclip] at hs
  linarith only [hs]

/-- One-sided continuity at the vertical axis and the plateau equation
determine both the even value and its odd correction. -/
theorem axis_V : V 0 1 = 0 ∧ e = 1 := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hn : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝 0) := by simpa using ht.neg
  have hl : Tendsto (fun x : ℝ => V (-x) 1) (𝓝[>] 0) (𝓝 (V 0 1)) :=
    h.coreV.c₂.continuousAt.tendsto.comp hn
  have hr : Tendsto (fun x : ℝ => x*(2-d)+(e-1)) (𝓝[>] 0) (𝓝 (e-1)) := by
    simpa using (ht.mul (tendsto_const_nhds (x := 2-d))).add (tendsto_const_nhds (x := e-1))
  have he : V 0 1 = e-1 := by
    apply tendsto_nhds_unique (f := fun x : ℝ => x*(2-d)+(e-1)) _ hr
    exact hl.congr' ((small_pos.and (ht.eventually_lt_const zero_lt_one)).mono
      (fun _ hh => h.near_V hh.1 hh.2))
  have hp := h.Splate 1
  rw [mul_one, mul_one, rel_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at hp
  rcases le_total 0 (V 0 1 + (e+1)) with hh | hh
  · rw [rel_of_nonneg hh] at hp
    constructor <;> linarith only [hp, he]
  · rw [rel_of_nonpos hh] at hp
    norm_num at hp

theorem negative : z < 0 := by
  apply lt_of_le_of_ne h.base
  intro hz
  obtain ⟨h₁, h₂⟩ := h.inactive_bound hz
  linarith only [h₁, h₂, h.axis_V.1]

theorem U_one (y : ℝ) : U 1 y = -α := by
  have he := h.Todd 1 y
  rw [ite_eq_right h.negative.ne, h.axis_U.2, zero_mul, add_zero] at he
  have hp : psi (U 1 y) 1 = -α := by linarith only [he]
  rw [psi_inner (show |psi (U 1 y) 1| < 1 by rw [hp, abs_neg]; exact h.ab)] at hp
  exact hp

private theorem offset : V 1 (-2) + (d*1+e*(-2)) = 0 := by
  have he := h.Sodd 1 (-2)
  rw [h.U_one, h.axis_coeff.1, zero_mul, add_zero,
    psi_of_ge zero_le_one (by linarith only [(abs_lt.mp h.ab).2]),
    show |(1:ℝ)+(-2)|=1 by norm_num] at he
  have hz : psi (V 1 (-2) + (d*1+e*(-2))) (-2) = 0 := by linarith only [he]
  have hi : |psi (V 1 (-2) + (d*1+e*(-2))) (-2)| < -(-2:ℝ) := by
    rw [hz]
    norm_num
  rw [psi_inner_neg hi] at hz
  exact neg_eq_zero.mp hz

theorem axis_value : V 1 0 + d = 2 := by
  have hh : H 1 (-2) = H 1 0 := by
    have hp := h.Tfull 1 0
    have hn := h.Tfull 1 (-2)
    simp only [ite_eq_right h.negative.ne, h.axis_H.2, h.axis_U.2, h.U_one, zero_mul] at hp hn
    linarith only [hp, hn]
  have hp := h.Sfull 1 0
  have hn := h.Sfull 1 (-2)
  rw [show V 1 (-2) + (d*1+e*(-2)+(-2)) = -2 by linarith only [h.offset],
    rel_of_nonpos (show (-2:ℝ) ≤ 0 by norm_num)] at hn
  norm_num [h.U_one, h.axis_coeff.1, h.axis_coeff.2] at hp hn
  have hrel : rel (V 1 0 + d) = 2 := by linarith only [hp, hn, hh]
  rcases le_total 0 (V 1 0+d) with hpos | hneg
  · rwa [rel_of_nonneg hpos] at hrel
  · rw [rel_of_nonpos hneg] at hrel
    norm_num at hrel

theorem coeff_sign : σ = -1 := by
  rcases h.sign with hs | hs
  · have hp := h.Sfull 1 0
    have hn := h.Sfull (-1) 0
    have tp := h.Tfull 1 0
    have tn := h.Tfull (-1) 0
    have hu : U (-1) 0 = U 1 0 := by simpa using h.coreU.even 1 0
    simp only [ite_eq_right h.negative.ne, hs, hu, h.start, mul_zero, add_zero, zero_add,
      mul_one, one_mul, mul_neg_one, abs_neg, abs_one] at hp hn tp tn
    rw [rel_of_nonneg (by linarith only [(abs_lt.mp h.ab).2]), h.axis_value,
      rel_of_nonneg (by norm_num)] at hp
    rw [rel_of_nonpos (by linarith only [(abs_lt.mp h.ab).1])] at hn
    rw [rel_of_nonneg (by linarith only [(abs_lt.mp h.ab).2])] at tp
    rw [rel_of_nonpos (by linarith only [(abs_lt.mp h.ab).1])] at tn
    exfalso
    linarith only [hp, hn, tp, tn, rel_nonneg (V (-1) 0 + -d)]
  · exact hs

theorem rigid : z < 0 ∧ σ = -1 ∧ V 1 0 + d = 2 :=
  ⟨h.negative, h.coeff_sign, h.axis_value⟩

end MaxFive.DupMix.Table
end
end

/- DupMixBase -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupAxis.Frame


variable {m : Single} (f : Frame m)

def mixW (z : Fin 3 → ℝ) := m.v.E (f.mapU z)
def mixD (z : Fin 3 → ℝ) := rel (|m.u.E (f.mapU z)| - |z 0|)
def mixJ (z : Fin 3 → ℝ) := rel (f.mixW z) - f.mixD z

lemma mixW_apply (s t u : ℝ) : f.mixW ![u,s,t] = m.v.E (f.x s t u 0) := rfl

lemma mixD_apply (s t u : ℝ) :
    f.mixD ![u,s,t] = rel (|m.u.E (f.x s t u 0)| - |u|) := rfl

lemma mixW_shallow : Shallow f.mixW := m.v.E_shallow.comp f.mapU

lemma mixJ_even (z : Fin 3 → ℝ) : f.mixJ (-z) = f.mixJ z := by
  simp only [mixJ,mixW,mixD,map_neg,m.u.E_even,m.v.E_even,Pi.neg_apply,abs_neg]

end MaxFive.DupAxis.Frame
end
end

/- DupMixShift -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupMix

abbrev Plane := Fin 3 → ℝ
def ray (a b : ℝ) : Plane := ![0,(a+b)/2,(a-b)/2]
def up : Plane := ![1,0,0]
def off (q : ℝ) : Plane := ![1,q/2,-q/2]

lemma off_zero : off 0 = up := by simp [off,up]

lemma ray_add (a b c d t : ℝ) :
    ray a b + t • ray c d = ray (a+t*c) (b+t*d) := by
  funext i
  fin_cases i <;> simp [ray] <;> ring

lemma ray_neg (a b : ℝ) : -ray a b = ray (-a) (-b) := by
  funext i
  fin_cases i <;> simp [ray] <;> ring

lemma ray_off (a b q t : ℝ) :
    ray a b + t • off q = ![t,(a+b+t*q)/2,(a-b-t*q)/2] := by
  funext i
  fin_cases i <;> simp [ray,off] <;> ring

lemma up_ray (a b t : ℝ) :
    ray a b + t • up = ![t,(a+b)/2,(a-b)/2] := by
  rw [← off_zero,ray_off,mul_zero,add_zero,sub_zero]

lemma small_at (x : Plane) : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using ht.smul (tendsto_const_nhds (x := x))

variable {J : Plane → ℝ}

/-- For a shallow function vanishing on the base plane, transverse odd
increments are unchanged under opposite small shifts within that plane. -/
theorem odd_shift (hj : Shallow J) (hz : ∀ x : Plane, x 0 = 0 → J x = 0)
    {w v : Plane} (hw : w 0 = 0) (hv : v 0 = 0) (q : ℝ) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      J (w+t•off q) - J (w+(-t)•off q) =
        J (w+c•v+t•up) - J (w+(-c)•v+(-t)•up) := by
  obtain ⟨D,hD,hs⟩ := hj.jet w
  obtain ⟨L,hL⟩ := hs.odd
  have diff : ∀ᶠ x : Plane in 𝓝 0, J (w+x)-J (w+(-x)) = L x := by
    have hn : Tendsto (fun x : Plane => -x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : Plane))
    have he := hj.jet_local_zero hD
    filter_upwards [he,hn.eventually he] with x hx hn
    rw [hx,hn,← hL]
    ring
  have ker (x : Plane) (h : x 0 = 0) : L x = 0 := by
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
    obtain ⟨t,ht,he⟩ := (hp.and ((small_at x).eventually diff)).exists
    rw [hz _ (by simp [h,hw]),hz _ (by simp [h,hw]),sub_self,map_smul,smul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left ht.ne'
  have hq := ker (off q-up) (by simp [off,up])
  rw [map_sub,sub_eq_zero] at hq
  have he := (small_at v).eventually diff.eventually_nhds
  filter_upwards [he] with c hc
  have ht : Tendsto (fun t : ℝ => c • v + t • up) (𝓝[>] 0) (𝓝 (c • v)) := by
    simpa using (tendsto_const_nhds (x := c • v)).add (small_at up)
  filter_upwards [ht.eventually hc,(small_at (off q)).eventually diff] with t hm hp
  rw [neg_smul,neg_smul,neg_smul,hp,add_assoc w,add_assoc w (-(c•v)),← neg_add,hm,
    map_add,map_smul,map_smul,map_smul,ker v hv,hq,smul_zero,zero_add]

end MaxFive.DupMix
end
end

/- DupMixGeneral -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupMix
open DupStrict

theorem general_line (D : Finset (Form Space)) (s t a b : ℝ) (hd : s*b-t*a ≠ 0) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, GeneralPoint W D (center (s+c*a) (t+c*b)) := by
  have all : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ l ∈ D, l (center (s+c*a) (t+c*b)) = 0 →
      ∀ w ∈ W, l w = 0 := by
    refine (eventually_all_finset D).mpr fun l _ => ?_
    have e (c : ℝ) : l (center (s+c*a) (t+c*b)) = l (center s t) + l (center a b)*c := by
      rw [show center (s+c*a) (t+c*b) = center s t + c • center a b by
        funext i; fin_cases i <;> simp [center],map_add,map_smul,smul_eq_mul,mul_comm c]
    by_cases hz : l (center s t) = 0
    · have hp : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := eventually_mem_nhdsWithin
      filter_upwards [hp] with c hc
      intro he w hw
      rw [e,hz,zero_add] at he
      have h₁ := (mul_eq_zero.mp he).resolve_right hc.ne'
      have hw₀ : w 0 = 0 := hw.1
      have hw₁ : w 1 = 0 := hw.2
      have h : (s*b-t*a) • w = (w 2*b-w 3*a) • center s t + (s*w 3-t*w 2) • center a b := by
        funext i
        fin_cases i <;> simp [center,hw₀,hw₁] <;> ring
      have h' := congrArg l h
      simp only [map_add,map_smul,smul_eq_mul,hz,h₁,mul_zero,add_zero] at h'
      exact (mul_eq_zero.mp h').resolve_left hd
    · have h := (close_scalar (l (center s t)) (l (center a b))).eventually (eventually_ne_nhds hz)
      filter_upwards [h] with c hc
      exact fun he => (hc ((e c).symm.trans he)).elim
  exact all.mono fun _ h => ⟨inW _ _,h⟩

end MaxFive.DupMix

namespace MaxFive.DupAxis.Frame
open DupMix DupStrict
variable {m : Single} (f : Frame m)

theorem mix_raw (hu : f.U.Strict) (hv : f.V.Coord) :
    m.u.s = -1 ∧ ∃ D : Finset (Form Space),
      (∀ s t, GeneralPoint W D (center s t) → |t| < s →
        ∀ᶠ v : ℝ in 𝓝[>] 0, m.v.E (f.x s t v 0) = v * 2) ∧
      (∀ s t, GeneralPoint W D (center s t) → |s| < t →
        m.v.E (f.x s t 0 0) < 0) := by
  obtain ⟨D,hD⟩ := f.mix_tables hu hv
  obtain ⟨s,t,gs,hs⟩ := choose_S D
  obtain ⟨l,n,gt,ht⟩ := choose_T D
  have all (s t l n : ℝ) (gs : GeneralPoint W D (center s t)) (hs : |t| < s)
      (gt : GeneralPoint W D (center l n)) (ht : |l| < n) :
      m.u.s = -1 ∧ m.v.E (f.x l n 0 0) < 0 ∧
      ∀ᶠ v : ℝ in 𝓝[>] 0, m.v.E (f.x s t v 0) = v * 2 := by
    obtain ⟨_,d,_,_,_,_,_,_,_,_,_,V,_,h,r⟩ := hD s t l n gs hs gt ht
    obtain ⟨hz,hσ,he⟩ := h.rigid
    rw [he] at r
    exact ⟨hσ,hz,r⟩
  exact ⟨(all s t l n gs hs gt ht).1,D,
    fun _ _ g h => (all _ _ l n g h gt ht).2.2,fun _ _ g h => (all s t _ _ gs hs g h).2.1⟩

lemma mix_top_value (hu : f.U.Strict)
    {s t : ℝ} (hs : |t| < s)
    (he : ∀ᶠ v : ℝ in 𝓝[>] 0, m.v.E (f.x s t v 0) = v * 2) :
    ∀ᶠ v : ℝ in 𝓝[>] 0, f.mixJ ![v,s,t] = 2 * f.U.q * v := by
  obtain ⟨hd,hα,h⟩ := f.strict_formulaU hu
  have g : Regime s t 1 := Or.inl ⟨hs,rfl⟩
  have hg := reg_E g f.U.p f.U.q f.α 1 hd
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  filter_upwards [hr,he,hg] with v hp hv he
  simp only [mul_one,abs_one] at he
  have hb := (abs_lt.mp (f.strict_boundsU hu).1).2
  have hpos : 0 < v*(2-f.α) := mul_pos hp (by linarith only [hb])
  have hpos' : 0 < v*(2-f.α)-v := by
    have hm := mul_lt_mul_of_pos_left hb hp
    linarith only [hm]
  rw [mixJ,f.mixW_apply,hv,f.mixD_apply,h,he,abs_of_pos hpos,abs_of_pos hp,
    rel_of_nonneg hpos'.le,rel_of_nonneg (by positivity)]
  linear_combination v*hα - v*hd

end MaxFive.DupAxis.Frame
end
end

/- DupTablePlane -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.DupAxis.Frame

private lemma mix_max_gap (s T p q : ℝ) (hp : p ≤ 0) (hq : 0 ≤ q) :
    max (max (s+q) (-s)) T =
      max |s+q| T + rel (max |s+p| T + p - max |s+q| T) := by
  let M := max (max (s+q) (-s)) T
  let F := max |s+q| T
  let G := max |s+p| T
  have h₁ : s+q ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : -s ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : T ≤ M := le_max_right _ _
  have hf : F ≤ M :=
    max_le (abs_le.mpr ⟨by linarith only [h₂,hq], h₁⟩) h₃
  have hg : G ≤ M-p := by
    apply max_le
    · rw [abs_le]
      constructor <;> linarith only [h₁,h₂,hp,hq]
    · linarith only [h₃,hp]
  have h₄ : s+q ≤ F := (le_abs_self _).trans (le_max_left _ _)
  have h₅ : -(s+p) ≤ G := (neg_le_abs _).trans (le_max_left _ _)
  have he : M = max F (G+p) := by
    refine le_antisymm (max_le (max_le ?_ ?_) ?_) (max_le hf (by linarith only [hg]))
    · exact h₄.trans (le_max_left _ _)
    · exact le_trans (by linarith only [h₅] : -s ≤ G+p) (le_max_right _ _)
    · exact (le_max_right _ _ : T ≤ F).trans (le_max_left _ _)
  change M = F + rel (G+p-F)
  rw [he,rel,add_max,add_zero,add_sub_cancel]

private lemma mix_excess (E u : ℝ) (hu : 0 ≤ u) :
    rel (|E|-u) = rel (E-u) + rel (-E-u) := by
  rcases le_total 0 E with he | he
  · rw [abs_of_nonneg he, rel_of_nonpos (show -E-u ≤ 0 by linarith only [he,hu]), add_zero]
  · rw [abs_of_nonpos he, rel_of_nonpos (show E-u ≤ 0 by linarith only [he,hu]), zero_add]

variable {m : Single} (f : Frame m)

private theorem mix_peak_excess (hu : f.U.Strict) (s t u : ℝ) (hp : 0 ≤ u) :
    peak5 (f.x s t u 0) =
      max |s+2*f.U.q*u| |t| + rel (-m.u.E (f.x s t u 0)-u) := by
  obtain ⟨hd,ha,he⟩ := f.strict_formulaU hu
  have hl := mul_nonpos_of_nonpos_of_nonneg hu.1.le hp
  have hr := mul_nonneg hu.2.le hp
  have hl' : 2*f.U.p*u ≤ 0 := by linarith only [hl]
  have hr' : 0 ≤ 2*f.U.q*u := by linarith only [hr]
  have hα : f.α*u - u = 2*f.U.p*u := by linear_combination u*ha + u*hd
  rw [f.peak, mul_zero, mul_zero, add_zero, add_zero, max_eq_right (hl.trans hr),
    ← mul_assoc, mix_max_gap _ _ _ _ hl' hr',he,abs_of_nonneg hp]
  congr 2
  linarith only [hα]

theorem mix_positive (hu : f.U.Strict) (hv : f.V.Coord) (hs : m.u.s = -1)
    (s t u : ℝ) (hp : 0 ≤ u) :
    f.mixJ ![u,s,t] = max |s+2*f.U.q*u| |t| - m.R (f.x s t u 0) := by
  obtain ⟨_,hv',_⟩ := f.coord_rigid hv (f.strict_boundsU hu).2.1.le
  have h := m.eq (f.x s t u 0)
  rw [f.mix_peak_excess hu s t u hp, Gate.val, Gate.val, m.u.g_eq, m.v.g_eq, f.hu, f.hv,
    hs, hv', one_mul, mul_zero, add_zero, neg_one_mul, neg_one_mul, ← sub_eq_add_neg (m.u.E (f.x s t u 0))] at h
  rw [mixJ, f.mixW_apply, f.mixD_apply, abs_of_nonneg hp, mix_excess _ _ hp]
  linarith only [h]

/-- The correction on the negative half-plane restores evenness across the axis. -/
theorem mix_global (hu : f.U.Strict) (hv : f.V.Coord) (hs : m.u.s = -1)
    (z : Fin 3 → ℝ) :
    f.mixJ z = max |z 1 + 2*f.U.q*z 0| |z 2| - m.R (f.mapU z) +
      (1-f.α) * rel (-(z 0)) := by
  have pos (w : Fin 3 → ℝ) (hw : 0 ≤ w 0) :
      f.mixJ w = max |w 1 + 2*f.U.q*w 0| |w 2| - m.R (f.mapU w) :=
    f.mix_positive hu hv hs (w 1) (w 2) (w 0) hw
  rcases le_total 0 (z 0) with hz | hz
  · rw [pos z hz, rel_of_nonpos (neg_nonpos.mpr hz), mul_zero, add_zero]
  · have h := f.hc (z 1) (z 2) (z 0) 0
    rw [Single.center,LinearMap.add_apply,LinearMap.add_apply,Single.oddL,
      m.sh.oddForm_apply,f.hu,f.hv,add_zero,mul_zero,add_zero] at h
    change m.R (f.mapU z) - m.R (-f.mapU z) + z 0 = f.α*z 0 at h
    rw [← f.mixJ_even z, pos (-z) (neg_nonneg.mpr hz), map_neg,
      rel_of_nonneg (neg_nonneg.mpr hz)]
    simp only [Pi.neg_apply,mul_neg,← neg_add,abs_neg]
    linarith only [h]

theorem mix_shallow (hu : f.U.Strict) (hv : f.V.Coord) (hs : m.u.s = -1) :
    Shallow f.mixJ := by
  let p : Fin 3 → Form (Fin 3 → ℝ) := fun i => LinearMap.proj i
  have h := ((DupStrict.max_abs_shallow (p 1 + (2*f.U.q) • p 0) (p 2)).sub
    (m.sh.comp f.mapU)).add ((Shallow.hinge (-p 0)).mul (1-f.α))
  exact (funext (f.mix_global hu hv hs)).symm ▸ h

private theorem mix_left (hu : f.U.Strict) (hv : f.V.Coord) {u s t v : ℝ}
    (hp : 0 < u) (ht : |t| < -s) (hr : 0 ≤ v) (hl : s+f.U.q*u+v ≤ 0) :
    peak5 (f.x s t u v) = -s ∧
    psi (m.u.E (f.x s t u v)) u + v + psi (m.v.E (f.x s t u v)) v = -u := by
  obtain ⟨hd,ha,_⟩ := f.strict_formulaU hu
  obtain ⟨hq,_,hb⟩ := f.coord_rigid hv (f.strict_boundsU hu).2.1.le
  have hl' := mul_neg_of_neg_of_pos hu.1 hp
  have hr' := mul_pos hu.2 hp
  have hle : f.U.p*u ≤ f.U.q*u+v := by linarith only [hl',hr',hr]
  have h₁ : peak5 (f.x s t u v) = -s := by
    rw [f.peak, hv.1, hq,zero_mul,one_mul,add_zero,max_eq_right hle,
      max_eq_right (show s+2*(f.U.q*u+v) ≤ -s by linarith only [hl]),max_eq_left ht.le]
  have h₂ : peak5 (-(f.x s t u v)) = -s-2*(f.U.p*u) := by
    rw [f.peak_neg,hv.1,hq,zero_mul,one_mul,add_zero,min_eq_left hle,
      max_eq_left (show s ≤ -s-2*(f.U.p*u) by linarith only [ht,abs_nonneg t,hl']),
      max_eq_left (by linarith only [ht,hl'])]
  have hα : f.α*u - u = 2*f.U.p*u := by linear_combination u*ha + u*hd
  have h := m.odd_eq (f.x s t u v)
  rw [h₁,h₂,f.hu,f.hv,f.hc,hb] at h
  exact ⟨h₁,by linarith only [h,hα]⟩

theorem mix_left_nonpos (hu : f.U.Strict) (hv : f.V.Coord) {u s t : ℝ}
    (hp : 0 < u) (hn : s < -f.U.q*u) (ht : |t| < -s) :
    m.v.E (f.x s t u 0) ≤ 0 := by
  by_contra! bad
  have hc : Continuous (fun v : ℝ => f.x s t u v) := by
    have he : (fun v : ℝ => f.x s t u v) =
        (fun v : ℝ => f.x s t u 0 + v • f.x 0 0 0 1) := by
      funext v
      rw [← f.x_smul,← f.x_add]
      simp
    rw [he]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hz : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he : Tendsto (fun v : ℝ => m.v.E (f.x s t u v)) (𝓝[>] 0)
      (𝓝 (m.v.E (f.x s t u 0))) :=
    (m.v.E_shallow.cont.comp hc).continuousAt.tendsto.comp hz
  have pos : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v := self_mem_nhdsWithin
  have hlim : 0 < -(s+f.U.q*u) := by linarith only [hn]
  obtain ⟨v,hv',hl,hm⟩ := (pos.and ((hz.eventually_lt_const hlim).and
    (hz.eventually_lt he bad))).exists
  have h := (f.mix_left hu hv hp ht hv'.le (by linarith only [hl])).2
  rw [psi_of_ge hv'.le hm.le] at h
  have hlo := neg_le_psi (m.u.E (f.x s t u v)) u
  rw [abs_of_pos hp] at hlo
  linarith only [h,hlo,hv']

theorem mix_omega (hu : f.U.Strict) (hv : f.V.Coord) (hs : m.u.s = -1)
    {u s t : ℝ} (hp : 0 < u) (hn : s < -f.U.q*u) (ht : |t| < -s) :
    f.mixJ ![u,s,t] = s + max |s+2*f.U.q*u| |t| := by
  obtain ⟨_,hv',_⟩ := f.coord_rigid hv (f.strict_boundsU hu).2.1.le
  obtain ⟨hf,he⟩ := f.mix_left hu hv hp ht (le_refl 0) (by linarith only [hn])
  rw [psi_zero_right,add_zero,add_zero] at he
  have hx : m.u.E (f.x s t u 0) - u ≤ 0 := by
    linarith only [(psi_eq_bot_iff hp).mp he,hp]
  have h := m.eq (f.x s t u 0)
  rw [hf,Gate.val,Gate.val,m.u.g_eq,m.v.g_eq,f.hu,f.hv,
    hs,hv',one_mul,mul_zero,add_zero,neg_one_mul,neg_one_mul,
    ← sub_eq_add_neg (m.u.E (f.x s t u 0)),rel_of_nonpos hx,
    rel_of_nonpos (f.mix_left_nonpos hu hv hp hn ht)] at h
  rw [f.mix_positive hu hv hs s t u hp.le]
  linarith only [h]

end MaxFive.DupAxis.Frame
end
end

/- DupMixBands -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupAxis.Frame
open DupMix DupStrict

variable {m : Single} (f : Frame m)

lemma mix_band (hu : f.U.Strict) (u s t c : ℝ) (hc : 0 ≤ c) (ht : |s| ≤ |t|+c) :
    f.mixD ![u,s,t] ≤ c := by
  obtain ⟨hd,ha,he⟩ := f.strict_formulaU hu
  have bound (d : ℝ) : max |s+2*d*u| |t| ≤ |t| + c + 2 * |d| * |u| := by
    refine max_le ?_ (by linarith only [hc,show 0 ≤ 2 * |d| * |u| by positivity])
    have hh := abs_add_le s (2*d*u)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    exact hh.trans (add_le_add_left ht _)
  have h₁ := bound f.U.p
  have h₂ := bound f.U.q
  rw [abs_of_neg hu.1] at h₁
  rw [abs_of_pos hu.2] at h₂
  have h₃ := congrArg (fun r : ℝ => r*|u|) hd
  have h₄ := congrArg (fun r : ℝ => r*|u|) ha
  rw [f.mixD_apply,he,rel]
  refine max_le hc (sub_le_iff_le_add.mpr (abs_le.mpr ⟨?_,?_⟩))
  · linarith only [h₁,h₃,h₄,le_max_right |s+2*f.U.q*u| |t|]
  · linarith only [h₂,h₃,h₄,le_max_right |s+2*f.U.p*u| |t|]

lemma mix_bound (hu : f.U.Strict) (u s t c : ℝ) (hc : 0 ≤ c) (ht : |s| ≤ |t|+c) :
    -c ≤ f.mixJ ![u,s,t] := by
  rw [mixJ]
  linarith only [f.mix_band hu u s t c hc ht,rel_nonneg (f.mixW ![u,s,t])]

lemma mix_nonneg (hu : f.U.Strict) (a b q r : ℝ)
    (ha : a ≤ 0) (hb : 0 ≤ b+r*q) : 0 ≤ f.mixJ (ray a b+r•off q) := by
  rw [ray_off,← neg_zero]
  apply f.mix_bound hu _ _ _ 0 le_rfl
  rw [add_zero,abs_le]
  have ht := neg_le_abs ((a-b-r*q)/2)
  constructor <;> linarith only [ha,hb,ht]

lemma mix_axis1 (hu : f.U.Strict) (q : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t*min q 0 ≤ f.mixJ (ray (-1) 0+t•off q) := by
  have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  filter_upwards [hr] with r h
  rw [ray_off,← neg_neg (r*min q 0)]
  refine f.mix_bound hu _ _ _ _ (neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos h.le (min_le_right q 0))) ?_
  have ht := neg_le_abs ((-1-0-r*q)/2)
  have hq := mul_le_mul_of_nonneg_left (min_le_left q 0) h.le
  have hc := mul_nonpos_of_nonneg_of_nonpos h.le (min_le_right q 0)
  rw [abs_le]
  constructor <;> linarith only [ht,hq,hc]

lemma mix_axis2 (hu : f.U.Strict) (q : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ f.mixJ (ray 0 (-1)+t•off q) := by
  refine Eventually.of_forall fun r => ?_
  rw [ray_off,← neg_zero]
  apply f.mix_bound hu _ _ _ 0 le_rfl
  rw [neg_zero,show ((0:ℝ)+ -1+r*q)/2 = -((0- -1-r*q)/2) by ring,abs_neg,add_zero]

lemma mix_cross (hu : f.U.Strict) (a b q : ℝ) (ha : a < 0) (hb : 0 < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ f.mixJ (ray a b+t•off q) ∧
      0 ≤ f.mixJ (ray a b+(-t)•off q) := by
  filter_upwards [(close_scalar b q).eventually_const_lt hb,
    (close_scalar b (-q)).eventually_const_lt hb] with r hp hn
  exact ⟨f.mix_nonneg hu _ _ _ _ ha.le (by linarith only [hp]),
    f.mix_nonneg hu _ _ _ _ ha.le (by linarith only [hn])⟩

lemma mix_negative (hu : f.U.Strict) (hv : f.V.Coord) (hs : m.u.s = -1)
    (a b q : ℝ) (ha : a < 0) (hb : b < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, f.mixJ (ray a b+t•off q) = -2*f.U.q*t := by
  have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  filter_upwards [hr,(close_scalar a (2*f.U.q)).eventually_lt_const ha,
    (close_scalar b (q+2*f.U.q)).eventually_lt_const hb] with r hp hx hy
  rw [ray_off]
  let s := (a+b+r*q)/2
  let y := (a-b-r*q)/2
  have hw : |y| < -(s+2*f.U.q*r) := by
    unfold s y
    rw [abs_lt]
    constructor <;> linarith only [hx,hy]
  have hneg := (abs_nonneg y).trans_lt hw
  have hq := mul_pos hu.2 hp
  have hs' : s < -f.U.q*r := by linarith only [hneg,hq]
  have ht' : |y| < -s := by linarith only [hw,hq]
  rw [f.mix_omega hu hv hs hp hs' ht',abs_of_neg (neg_pos.mp hneg),max_eq_left hw.le]
  unfold s
  ring

end MaxFive.DupAxis.Frame
end
end

/- DupMixDecomp -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupMix
open Four

open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem abs_at (l : Form E) (w x : E) (h : l w ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, kink (fun y => |l y|) w x t = 0 := by
  have hl := Jet.lin (z := w) l
  rcases lt_or_gt_of_ne h with h|h
  · have ha := hl.abs_of_neg h
    filter_upwards [ha x,ha (-x)] with t hp hn
    rw [kink,neg_smul,← smul_neg,hp,hn,map_neg]
    ring
  · have ha := hl.abs_of_pos h
    filter_upwards [ha x,ha (-x)] with t hp hn
    rw [kink,neg_smul,← smul_neg,hp,hn,map_neg]
    ring

private theorem abs_on (l : Form E) (w x : E) (t : ℝ) (h : l w = 0) :
    kink (fun y => |l y|) w x t = kink (fun y => |l y|) 0 x t := by
  simp only [kink,map_add,map_zero,h]

private theorem abs_line (l : Form E) (z e x : E) (a : ℝ) (h : l e = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    kink (fun y => |l y|) (z+a•e) x t = kink (fun y => |l y|) z x t := by
  exact Eventually.of_forall fun t => by
    simp only [kink,map_add,map_smul,h,smul_zero,add_zero]

/-- Evaluate the total symmetric difference at zero by summing one sample
from each exceptional ray, with a common generic baseline removed. -/
theorem kink_decomp {f : E → ℝ} (hf : Shallow f) (z e x : E) :
    ∃ T : Finset ℝ, ∀ S : Finset ℝ, T ⊆ S → ∀ q : ℝ, q ∉ S →
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        kink f 0 x t = kink f e x t +
          ∑ a ∈ S, (kink f (z+a•e) x t - kink f (z+q•e) x t) := by
  classical
  induction hf with
  | lin l =>
    refine ⟨∅, fun S _ q _ => Eventually.of_forall fun t => ?_⟩
    have h (w : E) : kink (fun y => l y) w x t = 0 := by
      simp only [kink,map_add,map_smul,smul_eq_mul]
      ring
    simp only [h,sub_self,sum_const_zero,add_zero]
  | ridge l =>
    by_cases h : l e = 0
    · refine ⟨∅, fun S _ q _ => ?_⟩
      have all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ S,
          kink (fun y => |l y|) (z+a•e) x t = kink (fun y => |l y|) z x t :=
        (eventually_all_finset S).mpr fun a _ => abs_line l z e x a h
      filter_upwards [all,abs_line l z e x q h] with t ht hq
      rw [abs_on l e x t h,hq,sum_eq_zero (fun a ha => sub_eq_zero.mpr (ht a ha)),add_zero]
    let k := -l z / l e
    have hk (a : ℝ) : l (z+a•e) = 0 ↔ a = k := by
      rw [map_add,map_smul,smul_eq_mul,show k = -l z / l e from rfl,eq_div_iff h]
      constructor <;> intro he <;> linarith only [he]
    refine ⟨{k}, fun S hs q hq => ?_⟩
    have hks : k ∈ S := hs (mem_singleton_self k)
    have all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ S, a ≠ k →
        kink (fun y => |l y|) (z+a•e) x t = 0 := by
      refine (eventually_all_finset S).mpr fun a _ => ?_
      by_cases ha : a = k
      · exact Eventually.of_forall fun _ hn => (hn ha).elim
      exact (abs_at l _ x ((hk a).not.mpr ha)).mono fun _ ht _ => ht
    have hn : q ≠ k := fun he => hq (he.symm ▸ hks)
    filter_upwards [abs_at l e x h,abs_at l _ x ((hk q).not.mpr hn),all] with t he hg ht
    rw [he,hg,zero_add,sum_eq_single_of_mem k hks,sub_zero,abs_on l _ x t ((hk k).mpr rfl)]
    intro a ha hne
    rw [ht a ha hne,sub_zero]
  | @add f g _ _ ih ig =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨R,hR⟩ := ig
    refine ⟨T ∪ R, fun S hs q hq => ?_⟩
    filter_upwards [hT S (subset_union_left.trans hs) q hq,
      hR S (subset_union_right.trans hs) q hq] with t ht hr
    have k (w : E) : kink (fun y => f y + g y) w x t = kink f w x t + kink g w x t := by
      simp only [kink]
      ring
    have d (a : ℝ) :
        kink (fun y => f y + g y) (z+a•e) x t - kink (fun y => f y + g y) (z+q•e) x t =
        (kink f (z+a•e) x t - kink f (z+q•e) x t) +
        (kink g (z+a•e) x t - kink g (z+q•e) x t) := by rw [k,k]; ring
    simp_rw [d,sum_add_distrib,k,ht,hr]
    ring
  | @mul f c _ ih =>
    obtain ⟨T,hT⟩ := ih
    refine ⟨T,fun S hs q hq => ?_⟩
    filter_upwards [hT S hs q hq] with t ht
    have k (w : E) : kink (fun y => c*f y) w x t = c*kink f w x t := by
      simp only [kink]
      ring
    simp_rw [k,← mul_sub,← mul_sum,ht,mul_add]

end MaxFive.DupMix
end
end

/- DupMixRays -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupMix
open Four

structure PlaneLaws (J : Plane → ℝ) (B : ℝ) : Prop where
  sh : Shallow J
  ev : ∀ z, J (-z) = J z
  ker : ∀ z : Plane, z 0 = 0 → J z = 0
  pos : 0 < B
  neg : ∀ a b q : ℝ, a < 0 → b < 0 → ∀ᶠ t : ℝ in 𝓝[>] 0,
    J (ray a b + t • off q) = -2 * B * t
  cross : ∀ a b q : ℝ, a < 0 → 0 < b → ∀ᶠ t : ℝ in 𝓝[>] 0,
    0 ≤ J (ray a b + t • off q) ∧ 0 ≤ J (ray a b + (-t) • off q)
  left : ∀ q : ℝ, -2 * B < q → ∀ᶠ t : ℝ in 𝓝[>] 0,
    t * min q 0 ≤ J (ray (-1) 0 + t • off q)
  right : ∀ q : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ J (ray 0 (-1) + t • off q)
  top : ∀ a : ℝ, 0 < a → ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
    J (ray (1+c) a + t • up) = 2 * B * t
  edge1 : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
    J (ray (1-c) (-c) + t • up) = 0
  edge2 : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
    J (ray (-c) (1-c) + t • up) = 0

namespace PlaneLaws
variable {J : Plane → ℝ} {B : ℝ} (h : PlaneLaws J B)

private lemma tiny : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c ∧ c < 1 :=
  (show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from eventually_mem_nhdsWithin).and
    ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).eventually_lt_const
      (by norm_num : (0:ℝ) < 1))

include h

private lemma shift (a b d e q : ℝ) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      kink J (ray a b) (off q) t = 2 * J (ray a b+t•off q) -
        J (ray (a+c*d) (b+c*e)+t•up) + J (ray (-a+c*d) (-b+c*e)+t•up) := by
  have hd := odd_shift h.sh h.ker (w := ray a b) (v := ray d e) rfl rfl q
  filter_upwards [hd] with c hc
  filter_upwards [hc] with t ht
  rw [← h.ev (ray a b+(-c)•ray d e+(-t)•up),neg_add,neg_add,
    neg_smul c (ray d e),neg_smul t up,neg_neg,neg_neg,ray_neg,ray_add,ray_add] at ht
  rw [kink,h.ker (ray a b) rfl]
  linarith only [ht]

lemma vanish (a q : ℝ) (ha : 0 < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, kink J (ray (-1) (-a)) (off q) t = 0 := by
  obtain ⟨c,⟨_,hc⟩,hr,hp⟩ := (tiny.and ((h.shift (-1) (-a) 1 0 q).and (h.top a ha))).exists
  have h₁ := h.neg (-1) (-a) q (by norm_num) (neg_neg_of_pos ha)
  have h₂ := h.neg (-1+c) (-a) 0 (by linarith only [hc]) (neg_neg_of_pos ha)
  simp only [mul_one,mul_zero,add_zero,neg_neg] at hr
  simp only [off_zero] at h₂
  filter_upwards [hr,h₁,h₂,hp] with t ht hn hl hg
  rw [ht,hn,hl,hg]
  ring

lemma axis1 (q : ℝ) (hq : -2*B < q) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 2*t*(B+min q 0) ≤ kink J (ray (-1) 0) (off q) t := by
  obtain ⟨c,⟨hc,_⟩,hr,hp⟩ := (tiny.and ((h.shift (-1) 0 (-1) (-1) q).and h.edge1)).exists
  have h₁ := h.neg (-1-c) (-c) 0 (by linarith only [hc]) (neg_neg_of_pos hc)
  simp only [neg_zero,neg_neg,mul_neg_one,zero_sub,← sub_eq_add_neg] at hr
  simp only [off_zero] at h₁
  filter_upwards [hr,h₁,hp,h.left q hq] with t ht hn hg hl
  rw [ht,hn,hg]
  linarith only [hl]

lemma axis2 (q : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 2*t*B ≤ kink J (ray 0 (-1)) (off q) t := by
  obtain ⟨c,⟨hc,_⟩,hr,hp⟩ := (tiny.and ((h.shift 0 (-1) (-1) (-1) q).and h.edge2)).exists
  have h₁ := h.neg (-c) (-1-c) 0 (neg_neg_of_pos hc) (by linarith only [hc])
  simp only [neg_zero,neg_neg,mul_neg_one,zero_sub,← sub_eq_add_neg] at hr
  simp only [off_zero] at h₁
  filter_upwards [hr,h₁,hp,h.right q] with t ht hn hg hl
  rw [ht,hn,hg]
  linarith only [hl]

lemma nonneg (a q : ℝ) (ha : a ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ kink J (ray (-1) (-a)) (off q) t := by
  rcases lt_or_gt_of_ne ha with hn|hp
  · have hp := h.cross (-1) (-a) q (by norm_num) (neg_pos.mpr hn)
    filter_upwards [hp] with t htp
    rw [kink,h.ker (ray (-1) (-a)) rfl,mul_zero,sub_zero]
    exact add_nonneg htp.1 htp.2
  · exact (h.vanish a q hp).mono fun _ ht => ht.ge

end PlaneLaws

end MaxFive.DupMix
end
end

/- DupMixSum -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupMix
open Four

open Finset

theorem PlaneLaws.positive {J : Plane → ℝ} {B : ℝ} (h : PlaneLaws J B)
    {q : ℝ} (hq : -2*B < q) : 0 < J (off q) := by
  classical
  let z := ray (-1) 0
  let e := ray 0 (-1)
  have he (a : ℝ) : z + a • e = ray (-1) (-a) := by
    simp only [z,e,ray_add,mul_zero,add_zero,mul_neg_one,zero_add]
  obtain ⟨T,hT⟩ := kink_decomp h.sh z e (off q)
  let S := insert (0:ℝ) T
  have hs : (0:ℝ) ∈ S := mem_insert_self _ _
  have hn : S.Nonempty := ⟨0,hs⟩
  let p := S.max' hn + 1
  have hp : 0 < p := by
    unfold p
    linarith only [le_max' S 0 hs]
  have hnp : p ∉ S := by
    intro hm
    have hh := le_max' S p hm
    unfold p at hh
    linarith only [hh]
  have hd := hT S (subset_insert _ _) p hnp
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ S.erase 0,
      0 ≤ kink J (z+a•e) (off q) t :=
    (eventually_all_finset _).mpr fun a ha => by
      rw [he]
      exact h.nonneg a q (mem_erase.mp ha).1
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,hd,hg,ha,hb,hall⟩ := (ht.and (hd.and ((h.vanish p q hp).and
    ((h.axis1 q hq).and ((h.axis2 q).and hall))))).exists
  have hsum := sum_nonneg hall
  simp only [he p,hg,sub_zero] at hd
  rw [← sum_erase_add _ _ hs,zero_smul,add_zero] at hd
  have hzero : kink J 0 (off q) t = 2*t*J (off q) := by
    rw [kink,zero_add,zero_add,neg_smul,h.ev,h.sh.hom ht.le,h.ker 0 rfl]
    ring
  rw [hzero] at hd
  change 2*t*J (off q) = kink J (ray 0 (-1)) (off q) t +
    ((∑ a ∈ S.erase 0, kink J (z+a•e) (off q) t) + kink J (ray (-1) 0) (off q) t) at hd
  have hq' : 0 < 2*B + min q 0 := by
    have m : -2*B < min q 0 := lt_min hq (by linarith only [h.pos])
    linarith only [m]
  apply pos_of_mul_pos_right _ (show 0 ≤ 2*t by positivity)
  linarith only [hd,ha,hb,hsum,mul_pos ht hq']

end MaxFive.DupMix
end
end

/- DupMixLaws -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupAxis.Frame
open DupMix

variable {m : Single} (f : Frame m)

lemma mix_edge_value (hu : f.U.Strict) {s t : ℝ} (ht : |s| < |t|)
    (h : m.v.E (f.x s t 0 0) < 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, f.mixJ ![r,s,t] = 0 := by
  have he : f.mixW ![0,s,t] < 0 := h
  have near := f.mixW_shallow.cont.continuousAt.eventually (eventually_lt_nhds he)
  have along : Tendsto (fun r : ℝ => (![r,s,t] : Plane)) (𝓝[>] 0) (𝓝 ![0,s,t]) := by
    have ht₀ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact ht₀
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  filter_upwards [along.eventually near] with r hr
  have hd := f.mix_band hu r s t 0 le_rfl (by simpa only [add_zero] using ht.le)
  rw [mixJ,rel_of_nonpos hr.le,le_antisymm hd (rel_nonneg _),sub_zero]

lemma mix_vanish (hu : f.U.Strict) (hv : f.V.Coord) (z : Plane) (hz : z 0 = 0) :
    f.mixJ z = 0 := by
  have he : z = ![0,z 1,z 2] := by
    funext i
    fin_cases i
    · exact hz
    · rfl
    · rfl
  rw [he,mixJ,f.mixD_apply,f.mixW_apply,f.zeroU hu,
    rel_of_nonpos (f.mix_plateau hu hv _ _).1]
  simp [rel]

theorem mix_laws (hu : f.U.Strict) (hv : f.V.Coord) : PlaneLaws f.mixJ f.U.q := by
  obtain ⟨hs,D,hS,hT⟩ := f.mix_raw hu hv
  have small : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c ∧ c < 1 :=
    (show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from eventually_mem_nhdsWithin).and
      ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).eventually_lt_const
        (by norm_num : (0:ℝ) < 1))
  refine ⟨f.mix_shallow hu hv hs,f.mixJ_even,f.mix_vanish hu hv,hu.2,
    f.mix_negative hu hv hs,f.mix_cross hu,fun q _ => f.mix_axis1 hu q,f.mix_axis2 hu,?_,?_,?_⟩
  · intro a ha
    have hd : ((1+a)/2)*(1/2)-((1-a)/2)*(1/2) ≠ 0 := by linarith only [ha]
    filter_upwards [small,general_line D _ _ _ _ hd] with c hc hg
    have h : |(1-a)/2+c*(1/2)| < (1+a)/2+c*(1/2) := by
      rw [abs_lt]
      constructor <;> linarith only [ha,hc.1]
    have k := f.mix_top_value hu h (hS _ _ hg h)
    filter_upwards [k] with r hr
    rw [up_ray,show (1+c+a)/2 = (1+a)/2+c*(1/2) by ring,
      show (1+c-a)/2 = (1-a)/2+c*(1/2) by ring,hr]
  · have hd : ((1:ℝ)/2)*0-(1/2)*(-1) ≠ 0 := by norm_num
    filter_upwards [small,general_line D _ _ _ _ hd] with c hc hg
    have h : |1/2+c*(-1)| < 1/2+c*0 := by
      rw [abs_lt]
      constructor <;> linarith only [hc.1,hc.2]
    have k := f.mix_edge_value hu (h.trans_le (le_abs_self _)) (hT _ _ hg h)
    filter_upwards [k] with r hr
    rw [up_ray,show (1-c+ -c)/2 = 1/2+c*(-1) by ring,
      show (1-c- -c)/2 = 1/2+c*0 by ring,hr]
  · have hd : ((-1:ℝ)/2)*0-(1/2)*1 ≠ 0 := by norm_num
    filter_upwards [small,general_line D _ _ _ _ hd] with c hc hg
    have h : |-1/2+c*1| < 1/2+c*0 := by
      rw [abs_lt]
      constructor <;> linarith only [hc.1,hc.2]
    have hn := hT _ _ hg h
    have h' : |1/2-c| < |(-1:ℝ)/2| := by
      rw [abs_of_neg (by norm_num : (-1:ℝ)/2 < 0),abs_lt]
      constructor <;> linarith only [hc.1,hc.2]
    have ho : m.v.E (f.x (1/2-c) (-1/2) 0 0) < 0 := by
      rw [← m.v.E_even,f.x_neg,neg_zero,show -(1/2-c) = -1/2+c*1 by ring,
        show -((-1:ℝ)/2) = 1/2+c*0 by ring]
      exact hn
    filter_upwards [f.mix_edge_value hu h' ho] with r hr
    rw [up_ray,show (-c+(1-c))/2 = 1/2-c by ring,show (-c-(1-c))/2 = -1/2 by ring,hr]

end MaxFive.DupAxis.Frame
end
end

/- DupMixConflict -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupMix
open Four

private lemma reach (w d : Plane) :
    Tendsto (fun r : ℝ => w + r • d) (𝓝[>] 0) (𝓝 w) := by
  simpa using (tendsto_const_nhds (x := w)).add (small_at d)

private theorem local_kink {f g : Plane → ℝ} {w : Plane}
    (h : ∀ᶠ z in 𝓝 w, f z = g z) (v d : Plane) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      kink f (w+c•v) d t = kink g (w+c•v) d t := by
  filter_upwards [(reach w v).eventually h.eventually_nhds] with c hc
  filter_upwards [(reach _ d).eventually hc,(reach _ (-d)).eventually hc] with t hp hn
  rw [kink,kink,hp,neg_smul,← smul_neg,hn,hc.self_of_nhds]

theorem conflict {f : Plane → ℝ} (hf : Shallow f)
    (h₀ : ∀ᶠ z in 𝓝 up, f z = 0)
    (h₁ : ∀ᶠ z in 𝓝 (off 4), f z = rel (z 1 + z 2)) : False := by
  let d := ray 1 0
  have a := local_kink (g := fun _ => 0) h₀ (off 4) d
  have b := local_kink (g := fun z => rel (z 1 + z 2)) h₁ up d
  obtain ⟨c,ha,hb,hc⟩ := (a.and (b.and (kink_exchange hf up (off 4) d))).exists
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,ha,hb,he⟩ := (ht.and (ha.and (hb.and hc))).exists
  rw [ha,hb] at he
  have h (u : ℝ) :
      (off 4 + c • up + u • d) 1 + (off 4 + c • up + u • d) 2 = u := by
    simp [off,up,d,ray]
    ring
  have hz : (off 4 + c • up) 1 + (off 4 + c • up) 2 = 0 := by
    simpa using h 0
  simp only [kink,h,hz,rel_of_nonneg ht.le,rel_of_nonpos (neg_nonpos.mpr ht.le),
    rel_of_nonpos (le_refl (0:ℝ))] at he
  linarith only [he,ht]

end MaxFive.DupMix
end
end

/- DupMixCoord -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupAxis.Frame
open DupMix

variable {m : Single} (f : Frame m)

private theorem mix_near_up (hu : f.U.Strict) :
    ∀ᶠ z in 𝓝 up, f.mixD z = 0 := by
  have he : m.u.E (f.mapU up) = f.α := by
    change m.u.E (f.x 0 0 1 0) = f.α
    obtain ⟨_,ha,h⟩ := f.strict_formulaU hu
    rw [h,abs_zero,zero_add,zero_add,mul_one,mul_one,abs_one,mul_one,
      max_eq_left (abs_nonneg _),max_eq_left (abs_nonneg _),
      abs_of_pos (by linarith only [hu.2] : 0 < 2*f.U.q),
      abs_of_neg (by linarith only [hu.1] : 2*f.U.p < 0)]
    linarith only [ha]
  have h₀ : |m.u.E (f.mapU up)| < |up 0| := by
    rw [he,show up 0 = 1 from rfl,abs_one]
    exact (f.strict_boundsU hu).1
  have hc : Continuous (fun z => |m.u.E (f.mapU z)|) :=
    (m.u.E_shallow.comp f.mapU).cont.abs
  have ht : Continuous (fun z : Plane => |z 0|) := (continuous_apply _).abs
  filter_upwards [hc.continuousAt.eventually_lt ht.continuousAt h₀] with z hz
  exact rel_of_nonpos (sub_nonpos.mpr hz.le)

private theorem mix_near_four (hu : f.U.Strict) :
    ∀ᶠ z in 𝓝 (off 4), f.mixD z = rel (z 1 + z 2) := by
  let P := fun z : Plane => z 1 + 2*f.U.p*z 0
  let Q := fun z : Plane => z 1 + 2*f.U.q*z 0
  let L := fun z : Plane => z 1 + z 2 + z 0
  have hP : Continuous P := by unfold P; fun_prop
  have hQ : Continuous Q := by unfold Q; fun_prop
  have hL : Continuous L := by unfold L; fun_prop
  have hT : Continuous (fun z : Plane => z 2) := continuous_apply _
  have hU : Continuous (fun z : Plane => z 0) := continuous_apply _
  have hp : |P (off 4)| < |off 4 2| := by
    norm_num [P,off]
    rw [abs_lt]
    constructor <;> linarith only [hu.1,(abs_lt.mp (f.strict_boundsU hu).2.1).1]
  have hq : |off 4 2| < Q (off 4) := by
    norm_num [Q,off]
    linarith only [hu.2]
  have hl : 0 < L (off 4) := by norm_num [L,off]
  have ht : off 4 2 < 0 := by norm_num [off]
  have h₀ : 0 < off 4 0 := by norm_num [off]
  filter_upwards [hP.abs.continuousAt.eventually_lt hT.abs.continuousAt hp,
    hT.abs.continuousAt.eventually_lt hQ.continuousAt hq,
    hL.continuousAt.eventually (eventually_gt_nhds hl),
    hT.continuousAt.eventually (eventually_lt_nhds ht),
    hU.continuousAt.eventually (eventually_gt_nhds h₀)] with z h₁ h₂ h₃ h₄ h₅
  obtain ⟨hd,ha,he⟩ := f.strict_formulaU hu
  have h : m.u.E (f.mapU z) = L z := by
    change m.u.E (f.x (z 1) (z 2) (z 0) 0) = _
    have hpos := (abs_nonneg _).trans_lt h₂
    unfold P at h₁
    unfold Q at h₂ hpos
    rw [he,abs_of_pos hpos,max_eq_left h₂.le,max_eq_right h₁.le,abs_of_neg h₄,abs_of_pos h₅]
    unfold L
    linear_combination (z 0)*hd - (z 0)*ha
  rw [mixD,h,abs_of_pos h₃,abs_of_pos h₅]
  exact congrArg rel (add_sub_cancel_right _ _)

private theorem mix_near_positive {x : Plane} (laws : PlaneLaws f.mixJ f.U.q)
    (hp : 0 < f.mixJ x) :
    ∀ᶠ z in 𝓝 x, f.mixW z - f.mixJ z = f.mixD z := by
  filter_upwards [laws.sh.cont.continuousAt.eventually (eventually_gt_nhds hp)] with z hz
  have h : 0 ≤ f.mixW z := by
    by_contra! hn
    rw [mixJ,rel_of_nonpos hn.le] at hz
    have hD : 0 ≤ f.mixD z := rel_nonneg _
    linarith only [hz,hD]
  rw [mixJ,rel_of_nonneg h]
  ring

/-- The same shallow residual would be flat near the first sample and
a full hinge near the second sample on the very same plane. -/
theorem strict_coord (hu : f.U.Strict) (hv : f.V.Coord) : False := by
  have h := f.mix_laws hu hv
  have h₀ : 0 < f.mixJ up := by
    rw [← off_zero]
    exact h.positive (by linarith only [hu.2])
  have h₁ : 0 < f.mixJ (off 4) := h.positive (by linarith only [hu.2])
  apply conflict (f.mixW_shallow.sub h.sh)
  · filter_upwards [f.mix_near_positive h h₀,f.mix_near_up hu] with z hz he
    exact hz.trans he
  · filter_upwards [f.mix_near_positive h h₁,f.mix_near_four hu] with z hz he
    exact hz.trans he

theorem coord_strict (hu : f.U.Coord) (hv : f.V.Strict) : False :=
  f.swap.strict_coord hv hu

end MaxFive.DupAxis.Frame
end
end

/- DupEqualRectangle -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupEqual

theorem trip (x : DupEqual.Slice) : ![x 0,x 1,x 2] = x := by
  funext i
  fin_cases i <;> rfl

theorem triple (l : Form DupEqual.Slice) (u a b : ℝ) :
    l ![u,a,b] = u * l ![1,0,0] + a * l ![0,1,0] + b * l ![0,0,1] := by
  have he : (![u,a,b] : DupEqual.Slice) =
      u • (![1,0,0] : DupEqual.Slice) + a • (![0,1,0] : DupEqual.Slice) + b • (![0,0,1] : DupEqual.Slice) := by
    funext i
    fin_cases i <;> simp
  rw [he,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

private theorem outside {l : Form DupEqual.Slice}
    (ha : l ![0,1,0] ≠ 0) (hb : l ![0,0,1] ≠ 0) :
    ∃ x, l x = 0 ∧ 0 < x 0 ∧ x 0 < x 1 ∧ x 0 < |x 2| := by
  let f := fun r : ℝ => -(r * l ![1,0,0] + l ![0,1,0]) / l ![0,0,1]
  have hc : Continuous f :=
    ((continuous_id.mul continuous_const).add continuous_const).neg.div_const _
  have hf : 0 < |f 0| := abs_pos.mpr (by simp [f,ha,hb])
  have h₀ : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  have h₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, r < |f r| :=
    (show Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).eventually_lt
      (hc.abs.continuousAt.continuousWithinAt (s := Set.Ioi 0)) hf
  obtain ⟨r,hr,hg,hh⟩ := (h₀.and (h₁.and h₂)).exists
  refine ⟨![r,1,f r],?_,hr,hg,hh⟩
  rw [triple,one_mul,show f r = _ from rfl,div_mul_cancel₀ _ hb,add_neg_cancel]

/-- On each fixed first coordinate, a shallow function vanishing in the
    indicated open region is a sum of functions of the two separate axes. -/
theorem rectangle {F : DupEqual.Slice → ℝ} (hF : Shallow F)
    (hz : ∀ u a b : ℝ, 0 < u → u < a → u < |b| → F ![u,a,b] = 0)
    (u a b c d : ℝ) :
    F ![u,a,b] + F ![u,c,d] = F ![u,a,d] + F ![u,c,b] := by
  obtain ⟨S,L,g,h,_,_,_,hbad⟩ := hF.intrinsic_ridges
  have halign (l : Form DupEqual.Slice) (hl : l ∈ S) : l ![0,1,0] = 0 ∨ l ![0,0,1] = 0 := by
    by_contra! he
    obtain ⟨x,hx,hu,ha,hb⟩ := outside he.1 he.2
    apply hbad l hl x hx 0 0
    have hc (i : Fin 3) : ContinuousAt (fun z : DupEqual.Slice => z i) x :=
      (continuous_apply i).continuousAt
    filter_upwards [(hc 0).eventually (eventually_gt_nhds hu),
        (hc 0).eventually_lt (hc 1) ha,(hc 0).eventually_lt (hc 2).abs hb] with y hy h₁ h₂
    simpa only [trip,LinearMap.zero_apply,add_zero] using hz (y 0) (y 1) (y 2) hy h₁ h₂
  have term (l : Form DupEqual.Slice) (hl : l ∈ S) :
      g l * |l ![u,a,b]| + g l * |l ![u,c,d]| =
      g l * |l ![u,a,d]| + g l * |l ![u,c,b]| := by
    rw [triple,triple l u c d,triple l u a d,triple l u c b]
    rcases halign l hl with he|he <;> simp [he,add_comm]
  have hsum := Finset.sum_congr rfl term
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
  rw [h,h,h,h,triple L u a b,triple L u c d,triple L u a d,triple L u c b]
  linarith only [hsum]

theorem fill {F : DupEqual.Slice → ℝ} (hF : Shallow F)
    (hz : ∀ u a b : ℝ, 0 < u → u < |a| → u < |b| → (u < a ∨ u < b) → F ![u,a,b] = 0)
    (u a b : ℝ) (hu : 0 < u) (ha : u < |a|) (hb : u < |b|) : F ![u,a,b] = 0 := by
  have he := rectangle hF (fun u a b h₀ h₁ h₂ =>
    hz u a b h₀ (h₁.trans_le (le_abs_self _)) h₂ (.inl h₁)) u a b (2*u) (2*u)
  have h₁ : u < 2*u := by linarith
  have h₂ := h₁.trans_le (le_abs_self _)
  rw [hz _ _ _ hu h₂ h₂ (.inl h₁),hz _ _ _ hu ha h₂ (.inr h₁),
    hz _ _ _ hu h₂ hb (.inl h₁),add_zero,add_zero] at he
  exact he

end MaxFive.DupEqual
end
end

/- DupEqualCore -/
section
noncomputable section
open Filter
open scoped Topology

namespace MaxFive.DupEqual

abbrev Domain := Fin 4 → ℝ

def axisLin : DupEqual.Slice →ₗ[ℝ] Domain where
  toFun x := ![x 0,0,x 1,x 2]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' r x := by funext i; fin_cases i <;> simp

def exchange : Domain →ₗ[ℝ] Domain where
  toFun x := ![x 1,x 0,x 2,x 3]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' r x := by funext i; fin_cases i <;> simp

def diag : DupEqual.Slice →ₗ[ℝ] DupEqual.Slice where
  toFun x := ![x 0,x 1+x 2,x 1-x 2]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by funext i; fin_cases i <;> simp <;> ring

def pt (a s t : ℝ) : ℝ → Domain := fun b => ![a,b,s,t]

theorem cont_pt (a s t : ℝ) : Continuous (pt a s t) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [pt] <;> first | exact continuous_id | exact continuous_const

structure Core where
  U : Domain → ℝ
  V : Domain → ℝ
  H : Domain → ℝ
  shU : Shallow U
  shV : Shallow V
  shH : Shallow H
  evU : ∀ z, U (-z) = U z
  evV : ∀ z, V (-z) = V z
  eq : ∀ a b s t : ℝ, max (max (s + 2 * max a b) (-s)) |t| =
    H ![a,b,s,t] + rel (U ![a,b,s,t] + a) + rel (V ![a,b,s,t] + b)
  odd : ∀ a b s t : ℝ,
    max (max (s + 2 * max a b) (-s)) |t| - max (max (-s - 2 * min a b) s) |t| =
    a + b + psi (U ![a,b,s,t]) a + psi (V ![a,b,s,t]) b

namespace Core
variable (A : Core)

def swap : Core where
  U x := A.V (exchange x)
  V x := A.U (exchange x)
  H x := A.H (exchange x)
  shU := A.shV.comp exchange
  shV := A.shU.comp exchange
  shH := A.shH.comp exchange
  evU x := by rw [map_neg,A.evV]
  evV x := by rw [map_neg,A.evU]
  eq a b s t := by
    rw [max_comm a b,A.eq]
    change _ = A.H ![b,a,s,t] + rel (A.V ![b,a,s,t] + a) + rel (A.U ![b,a,s,t] + b)
    ring
  odd a b s t := by
    rw [max_comm a b,min_comm a b,A.odd]
    change _ = a + b + psi (A.V ![b,a,s,t]) a + psi (A.U ![b,a,s,t]) b
    ring

theorem axisU (a s t : ℝ) :
    rel (A.U ![a,0,s,t] + a) = rel (s + 2*a - max |s| |t|) := by
  have he : ∀ z, A.U (axisLin (-z)) = A.U (axisLin z) := fun _ => by rw [map_neg,A.evU]
  refine (dup_coord_plateau (A.shU.comp axisLin) he ?_).2 s t a
  intro i j r
  rw [show axisLin ![r,i,j] = ![r,0,i,j] from rfl]
  simpa only [max_comm r 0,min_comm r 0,add_zero,psi_zero_right] using A.odd r 0 i j

theorem base (a s t : ℝ) :
    max |s| |t| = A.H ![a,0,s,t] + rel (A.V ![a,0,s,t]) := by
  have he := A.eq a 0 s t
  rw [max_comm a 0,coord_value,A.axisU,add_zero] at he
  linarith only [he]

theorem base_even (a s t : ℝ) :
    A.H ![-a,0,-s,-t] = A.H ![a,0,s,t] := by
  have he := A.base (-a) (-s) (-t)
  have hneg : (![-a,0,-s,-t] : Domain) = -![a,0,s,t] := by funext i; fin_cases i <;> simp
  rw [abs_neg,abs_neg,hneg,A.evV] at he
  rw [hneg]
  linarith only [he,A.base a s t]

private theorem positive_near {a s t : ℝ} (h : 0 < A.V ![a,0,s,t]) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ r ≤ A.V ![a,r,s,t] ∧ r ≤ A.V ![a,-r,s,t] := by
  have hc : Continuous (fun r => A.V (pt a s t r)) := A.shV.cont.comp (cont_pt a s t)
  have hd : Continuous (fun r => A.V (pt a s t (-r))) := hc.comp continuous_neg
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := ht.eventually_lt (hc.continuousAt.continuousWithinAt (s := Set.Ioi 0)) h
  have h' : 0 < A.V (pt a s t (-0)) := by rw [neg_zero]; exact h
  have hv := ht.eventually_lt (hd.continuousAt.continuousWithinAt (s := Set.Ioi 0)) h'
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  obtain ⟨r,h₀,h₁,h₂,h₃⟩ := (hr.and ((ht.eventually_lt_const hε).and (hu.and hv))).exists
  exact ⟨r,h₀,h₁,h₂.le,h₃.le⟩

theorem positive_side {a s t : ℝ} (ha : 0 < a) (hs : |t| < s) :
    A.H ![a,0,s,t] = max |s| |t| := by
  have hv : A.V ![a,0,s,t] ≤ 0 := by
    by_contra! hpos
    have hs' := (abs_nonneg t).trans_lt hs
    obtain ⟨r,hr,hr',_,hv⟩ := A.positive_near hpos hs'
    have h := A.odd a (-r) s t
    rw [max_eq_left (show -r ≤ a by linarith),min_eq_right (show -r ≤ a by linarith),
      max_eq_left (show -s ≤ s+2*a by linarith),max_eq_left (show |t| ≤ s+2*a by linarith),
      max_eq_right (show -s-2*(-r) ≤ s by linarith),max_eq_left hs.le,
      psi_neg_right,psi_of_ge hr.le hv] at h
    have hub := psi_le (A.U ![a,-r,s,t]) a
    rw [abs_of_pos ha] at hub
    linarith only [h,hub,hr]
  simpa only [rel_of_nonpos hv,add_zero] using (A.base a s t).symm

theorem mixed_side {a s t : ℝ} (ha : 0 < a) (hs : s+2*a < |t|) (hs' : -s < |t|) :
    A.H ![a,0,s,t] = max |s| |t| := by
  have hv : A.V ![a,0,s,t] ≤ 0 := by
    by_contra! hpos
    obtain ⟨r,hr,hr',hv,_⟩ := A.positive_near hpos ha
    have h := A.odd a r s t
    rw [max_eq_left hr'.le,min_eq_right hr'.le,max_eq_right (max_le hs.le hs'.le),
      max_eq_right (max_le (show -s-2*r ≤ |t| by linarith)
        (show s ≤ |t| by linarith)),psi_of_ge hr.le hv] at h
    have hlb := neg_le_psi (A.U ![a,r,s,t]) a
    rw [abs_of_pos ha] at hlb
    linarith only [h,hlb,hr]
  simpa only [rel_of_nonpos hv,add_zero] using (A.base a s t).symm

end Core
end MaxFive.DupEqual
end
end

/- DupEqualGrid -/
section
noncomputable section
namespace MaxFive
namespace DupEqual.Core

variable (A : Core)

theorem off_pos (u s t : ℝ) (hu : 0 < u)
    (hs : 2*u < |s+t|) (ht : 2*u < |s-t|) :
    A.H ![u,0,s,t] = max |s| |t| := by
  let D := fun x : DupEqual.Slice => max |x 1| |x 2|
  let F := fun x : DupEqual.Slice => D (diag x) - A.H (axisLin (diag x))
  have hD : Shallow D := shMaxAbs (LinearMap.proj 1 : Form DupEqual.Slice) (LinearMap.proj 2)
  have hf : Shallow F := (hD.comp diag).sub ((A.shH.comp axisLin).comp diag)
  have hz (r a b : ℝ) (hr : 0 < r) (ha : r < |a|) (hb : r < |b|)
      (hp : r < a ∨ r < b) : F ![r,a,b] = 0 := by
    change max |a+b| |a-b| - A.H ![r,0,a+b,a-b] = 0
    apply sub_eq_zero.mpr
    symm
    rcases lt_or_ge r a with ha'|ha'
    · rcases lt_or_ge r b with hb'|hb'
      · exact A.positive_side hr (abs_lt.mpr ⟨by linarith, by linarith⟩)
      · have hbn : b < -r := by
          rcases lt_abs.mp hb with h|h <;> linarith
        exact A.mixed_side hr
          (lt_of_lt_of_le (by linarith only [hbn]) (le_abs_self (a-b)))
          (lt_of_lt_of_le (by linarith only [ha',hr]) (le_abs_self (a-b)))
    · have hb' := hp.resolve_left (not_lt.mpr ha')
      have han : a < -r := by
        rcases lt_abs.mp ha with h|h <;> linarith
      exact A.mixed_side hr
        (lt_of_lt_of_le (by linarith only [han]) (neg_le_abs (a-b)))
        (lt_of_lt_of_le (by linarith only [hb',hr]) (neg_le_abs (a-b)))
  have h₁ : u < |(s+t)/2| := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have h₂ : u < |(s-t)/2| := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have he := fill hf hz u ((s+t)/2) ((s-t)/2) hu h₁ h₂
  rw [show F ![u,(s+t)/2,(s-t)/2] = max |s| |t| - A.H ![u,0,s,t] by
    unfold F
    rw [show diag ![u,(s+t)/2,(s-t)/2] = ![u,s,t] by funext i; fin_cases i <;> simp [diag] <;> ring]
    rfl] at he
  exact (sub_eq_zero.mp he).symm

theorem off (u s t : ℝ) (hs : 2*|u| < |s+t|) (ht : 2*|u| < |s-t|) :
    A.H ![u,0,s,t] = max |s| |t| := by
  rcases lt_trichotomy u 0 with hu|rfl|hu
  · rw [← A.base_even]
    rw [abs_of_neg hu] at hs ht
    rw [A.off_pos (-u) (-s) (-t) (neg_pos.mpr hu)
      (by rw [← neg_add,abs_neg]; exact hs)
      (by rw [show -s - -t = -(s-t) by ring,abs_neg]; exact ht),
      abs_neg,abs_neg]
  · have hv : rel (A.V ![0,0,s,t] + 0) = rel (s + 2*0 - max |s| |t|) := A.swap.axisU 0 s t
    have hs' := (le_abs_self s).trans (le_max_left |s| |t|)
    rw [add_zero, mul_zero,add_zero,rel_of_nonpos (sub_nonpos.mpr hs')] at hv
    simpa only [hv,add_zero] using (A.base 0 s t).symm
  · rw [abs_of_pos hu] at hs ht
    exact A.off_pos u s t hu hs ht

def grid : DupGrid where
  U := A.U
  V := A.V
  H := A.H
  shU := A.shU
  shV := A.shV
  shH := A.shH
  evU := A.evU
  evV := A.evV
  eq := A.eq
  odd := A.odd
  axisU := A.axisU
  axisV := A.swap.axisU
  offU := A.off
  offV := A.swap.off

end DupEqual.Core

namespace DupAxis.Frame
variable {m : Single} (f : Frame m)

theorem equal_formula (h : f.U.Equal) :
    f.U.p = 1 ∧ f.α = 1 ∧ ∀ s t u : ℝ, m.u.E (f.x s t u 0) = |s+u|-|t| := by
  refine dup_equal_axis h.1 (m.u.E_shallow.comp f.mapU)
    (fun x => by rw [map_neg,m.u.E_even]) ?_
  intro s t u
  rw [f.mapU_apply]
  simpa only [← h.2,max_self,min_self] using f.oddU s t u

def gridOf (hu : f.U.Coord) (hv : f.V.CoordRev)
    (h₁ : f.U.q = 1 ∧ m.u.s = 1 ∧ f.α = 1)
    (h₂ : f.V.p = 1 ∧ m.v.s = 1 ∧ f.β = 1) : DupGrid := by
  have hp (s t u v : ℝ) :
      peak5 (f.x s t u v) = max (max (s + 2*max u v) (-s)) |t| := by
    rw [f.peak,hu.1,hv.2,h₁.1,h₂.1]
    simp only [zero_mul,one_mul,zero_add,add_zero,max_comm v u]
  have hq (s t u v : ℝ) :
      peak5 (-f.x s t u v) = max (max (-s - 2*min u v) s) |t| := by
    rw [f.peak_neg,hu.1,hv.2,h₁.1,h₂.1]
    simp only [zero_mul,one_mul,zero_add,add_zero,min_comm v u]
  apply DupEqual.Core.grid
  refine ⟨fun z => m.u.E (f.xLin z), fun z => m.v.E (f.xLin z), fun z => m.R (f.xLin z),
    m.u.E_shallow.comp f.xLin, m.v.E_shallow.comp f.xLin, m.sh.comp f.xLin,
    fun z => by rw [map_neg,m.u.E_even], fun z => by rw [map_neg,m.v.E_even], ?_, ?_⟩
  · intro u v s t
    rw [f.xLin_apply,← hp,m.eq,Gate.val,Gate.val,m.u.g_eq,m.v.g_eq,f.hu,f.hv,
      h₁.2.1,h₂.2.1]
    simp only [one_mul]
  · intro u v s t
    rw [f.xLin_apply,← hp,← hq,m.odd_eq,f.hc,h₁.2.2,h₂.2.2,f.hu,f.hv,one_mul,one_mul]

end DupAxis.Frame
end MaxFive
end
end

/- DupJumpChoice -/
section
noncomputable section
open Filter
open scoped Topology
namespace MaxFive.DupJump

def ray (a b : ℝ) : X4 := ![a,b,0,0]

/-- Equations at the two opposite points in a positive transverse direction. -/
structure Match (a b u v l n c : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  first : rel (u-l) + rel (v-n) = c
  second : rel (u+l) + rel (v+n) = c
  top : rel (u-l+2*a) + rel (v-n+2*b) = c + 2*max a b

namespace Match
variable {a b u v l n c : ℝ}

lemma swap (h : Match a b u v l n c) : Match b a v u n l c where
  ha := h.hb
  hb := h.ha
  hc := h.hc
  first := by rw [add_comm,h.first]
  second := by rw [add_comm,h.second]
  top := by rw [add_comm,h.top,max_comm]

lemma opposite (h : Match a b u v l n c) : (0 < u-l ∧ v-n < 0) ∨ (u-l < 0 ∧ 0 < v-n) := by
  have e := h.first
  rcases lt_or_ge (u-l) 0 with hu|hu
  · rw [rel_of_nonpos hu.le,zero_add] at e
    refine Or.inr ⟨hu,?_⟩
    by_contra! hn
    rw [rel_of_nonpos hn] at e
    exact h.hc.ne e
  rcases lt_or_ge (v-n) 0 with hv|hv
  · rw [rel_of_nonpos hv.le,add_zero,rel_of_nonneg hu] at e
    exact Or.inl ⟨by rw [e]; exact h.hc,hv⟩
  rw [rel_of_nonneg hu,rel_of_nonneg hv] at e
  have ht := h.top
  rw [rel_of_nonneg (show 0 ≤ u-l+2*a by linarith only [hu,h.ha]),
    rel_of_nonneg (show 0 ≤ v-n+2*b by linarith only [hv,h.hb])] at ht
  rcases le_total a b with k|k
  · rw [max_eq_right k] at ht
    linarith only [e,ht,h.ha]
  · rw [max_eq_left k] at ht
    linarith only [e,ht,h.hb]

lemma less (h : Match a b u v l n c) (hu : u-l < 0) : u < c := by
  linarith only [hu,h.hc,h.second,le_rel (u+l),rel_nonneg (v+n)]

lemma smaller (h : Match a b u v l n c) (hl : l < 0) : u < c := by
  linarith only [hl,h.first,le_rel (u-l),rel_nonneg (v-n)]

lemma force (h : Match a b u v l n c) (hl : l < 0) (hn : n ≠ 0) :
    0 < u-l ∧ v-n < 0 := by
  have e := h.first
  rcases h.opposite with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact ⟨hu,hv⟩
  · rw [rel_of_nonpos hu.le,rel_of_nonneg hv.le] at e
    have t := h.second
    rw [rel_of_nonpos (show u+l ≤ 0 by linarith only [hu,hl]),zero_add] at t
    have hv' : 0 < v+n := by
      by_contra! hn
      rw [rel_of_nonpos hn] at t
      exact h.hc.ne t
    rw [rel_of_nonneg hv'.le] at t
    exact (hn (by linarith only [e,t])).elim

end Match

lemma near (l : Form X4) (x y : X4) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, l x < 0 → l (x + t • y) < 0 ∧ l (y + t • x) ≠ 0 := by
  by_cases hx : l x < 0
  · have hp := ((Jet.lin (z := x) l).tendsto y).eventually_lt_const hx
    by_cases hy : l y = 0
    · filter_upwards [hp,eventually_mem_nhdsWithin] with t ht ht'
      refine fun _ => ⟨ht,?_⟩
      rw [map_add,hy,zero_add,map_smul,smul_eq_mul]
      exact mul_ne_zero (show 0 < t from ht').ne' hx.ne
    filter_upwards [hp,((Jet.lin (z := y) l).tendsto x).eventually_ne hy] with t ht hn
    exact fun _ => ⟨ht,hn⟩
  exact Eventually.of_forall fun _ h => (hx h).elim

lemma ray_affine (a b c d t : ℝ) :
    ray a b + t • ray c d = ray (a+t*c) (b+t*d) := by
  ext i
  fin_cases i <;> simp [ray]

lemma must_cross (f : X4 → ℝ) (hf : Continuous f) {r : ℝ} (hr : 0 < r)
    (h₁ : 0 < f (ray 1 r)) (h₂ : f (ray r 1) < 0)
    (h : ∀ a b, 0 < a → 0 < b → f (ray a b) ≠ 0) : False := by
  let g := fun t : ℝ => f (ray 1 r + t • (ray r 1 - ray 1 r))
  have hc : Continuous g := hf.comp (by fun_prop)
  have h0 : g 0 = f (ray 1 r) := by simp [g]
  have h1 : g 1 = f (ray r 1) := by simp [g]
  rw [← h0] at h₁
  rw [← h1] at h₂
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨h₂.le,h₁.le⟩)
  have hxy : ray r 1 - ray 1 r = ray (r-1) (1-r) := by
    ext i
    fin_cases i <;> simp [ray]
  unfold g at he
  rw [hxy,ray_affine] at he
  refine h _ _ ?_ ?_ he
  · rcases lt_or_eq_of_le ht with ht|ht
    · linarith only [ht',mul_pos ht hr]
    · rw [← ht]; norm_num
  · rcases lt_or_eq_of_le ht' with ht'|ht'
    · linarith only [ht,mul_pos (sub_pos.mpr ht') hr]
    · rw [ht']; ring_nf; norm_num

theorem conflict (U V C : X4 → ℝ) (L N : Form X4) (hc : Continuous U)
    (hm : ∀ a b, 0 < a → 0 < b →
      Match a b (U (ray a b)) (V (ray a b)) (L (ray a b)) (N (ray a b)) (C (ray a b)))
    (hu : 0 ≤ L (ray 1 0) → ∀ a b, 0 < a → 0 < b → V (ray a b) = C (ray a b))
    (hv : 0 ≤ N (ray 0 1) → ∀ a b, 0 < a → 0 < b → U (ray a b) = C (ray a b)) :
    False := by
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := eventually_mem_nhdsWithin
  obtain ⟨r,hr,hl,hn⟩ := (hp.and ((near L (ray 1 0) (ray 0 1)).and
    (near N (ray 0 1) (ray 1 0)))).exists
  simp only [ray_affine,mul_zero,mul_one,add_zero,zero_add] at hl hn
  have h₁ := hm 1 r zero_lt_one hr
  have h₂ := hm r 1 hr zero_lt_one
  have l : L (ray 1 0) < 0 := by
    by_contra! h
    have n : 0 ≤ N (ray 0 1) := by
      by_contra! k
      exact (h₂.swap.smaller (hn k).1).ne (hu h _ _ hr zero_lt_one)
    rcases h₁.opposite with e|e
    · exact (h₁.swap.less e.2).ne (hu h _ _ zero_lt_one hr)
    · exact (h₁.less e.1).ne (hv n _ _ zero_lt_one hr)
  have n : N (ray 0 1) < 0 := by
    by_contra! k
    exact (h₁.smaller (hl l).1).ne (hv k _ _ zero_lt_one hr)
  refine must_cross (fun y => U y - L y) (hc.sub L.continuous_of_finiteDimensional)
    hr (h₁.force (hl l).1 (hn n).2).1 (h₂.swap.force (hn n).1 (hl l).2).2 ?_
  intro a b ha hb
  exact (hm a b ha hb).opposite.elim (fun e => e.1.ne') (fun e => e.1.ne)

end MaxFive.DupJump
end
end

/- DupJumpPack -/
section
noncomputable section
open Filter Finset
open scoped Topology
namespace MaxFive.DupJump

def coord (i : Fin 4) : Form X4 := LinearMap.proj i
def W : Submodule ℝ X4 := LinearMap.ker (coord 0) ⊓ LinearMap.ker (coord 1)
def base (s t : ℝ) : X4 := ![0,0,s,t]

lemma base_mem (s t : ℝ) : base s t ∈ W := ⟨rfl,rfl⟩

lemma base_neg (s t : ℝ) : -base s t = base (-s) (-t) := by
  ext i
  fin_cases i <;> simp [base]

lemma ray_neg (a b : ℝ) : -ray a b = ray (-a) (-b) := by
  ext i
  fin_cases i <;> simp [ray]

lemma ray_expand (a b : ℝ) : ray a b = a • ray 1 0 + b • ray 0 1 := by
  ext i
  fin_cases i <;> simp [ray]

lemma base_ray (s t a b r : ℝ) : base s t + r • ray a b = ![r*a,r*b,s,t] := by
  ext i
  fin_cases i <;> simp [base,ray]

lemma recover (x : X4) (hx : x ∈ W) : base (x 2) (x 3) = x := by
  change x 0 = 0 ∧ x 1 = 0 at hx
  ext i
  fin_cases i
  · exact hx.1.symm
  · exact hx.2.symm
  · rfl
  · rfl

lemma generic (S : Finset (Form X4)) :
    ∃ s t u v, |t| < s ∧ |u| < v ∧
      GeneralPoint W S (base s t) ∧ GeneralPoint W S (base u v) := by
  have h : {x : X4 | |x 3| < x 2} ∈ 𝓝[↑W] (base 1 0) := by
    apply mem_nhdsWithin_of_mem_nhds
    exact (isOpen_lt (continuous_apply 3).abs (continuous_apply 2)).mem_nhds
      (by norm_num [base])
  have k : {x : X4 | |x 2| < x 3} ∈ 𝓝[↑W] (base 0 1) := by
    apply mem_nhdsWithin_of_mem_nhds
    exact (isOpen_lt (continuous_apply 2).abs (continuous_apply 3)).mem_nhds
      (by norm_num [base])
  obtain ⟨x,hx,ex⟩ := GeneralPoint.exists_in S (base_mem 1 0) h
  obtain ⟨y,hy,ey⟩ := GeneralPoint.exists_in S (base_mem 0 1) k
  exact ⟨x 2,x 3,y 2,y 3,hx,hy,by rw [recover x ex.mem]; exact ex,
    by rw [recover y ey.mem]; exact ey⟩

structure Pack (f : X4 → ℝ) (s t u v : ℝ) where
  K : X4 → ℝ
  P : Form X4
  Q : Form X4
  R : Form X4
  core : JetCore f W K P
  front : PairJet f (base s t) K P Q
  side : PairJet f (base u v) K P R

structure Group (A : DupGrid) where
  s : ℝ
  t : ℝ
  u : ℝ
  v : ℝ
  hs : |t| < s
  hv : |u| < v
  H : Pack A.H s t u v
  U : Pack A.U s t u v
  V : Pack A.V s t u v

lemma collect (A : DupGrid) : Nonempty (Group A) := by
  classical
  obtain ⟨H,P,S,h,h'⟩ := A.shH.generic_pair W
  obtain ⟨U,L,T,l,l'⟩ := A.shU.generic_pair W
  obtain ⟨V,N,J,n,n'⟩ := A.shV.generic_pair W
  obtain ⟨s,t,u,v,hs,hv,x,y⟩ := generic (S ∪ (T ∪ J))
  obtain ⟨Q,hQ⟩ := h' _ (x.mono subset_union_left)
  obtain ⟨R,hR⟩ := h' _ (y.mono subset_union_left)
  obtain ⟨L₁,hL₁⟩ := l' _ ((x.mono subset_union_right).mono subset_union_left)
  obtain ⟨L₂,hL₂⟩ := l' _ ((y.mono subset_union_right).mono subset_union_left)
  obtain ⟨N₁,hN₁⟩ := n' _ ((x.mono subset_union_right).mono subset_union_right)
  obtain ⟨N₂,hN₂⟩ := n' _ ((y.mono subset_union_right).mono subset_union_right)
  exact ⟨⟨s,t,u,v,hs,hv,⟨H,P,Q,R,h,hQ.toPairJet,hR.toPairJet⟩,
    ⟨U,L,L₁,L₂,l,hL₁.toPairJet,hL₂.toPairJet⟩,⟨V,N,N₁,N₂,n,hN₁.toPairJet,hN₂.toPairJet⟩⟩⟩

end MaxFive.DupJump
end
end

