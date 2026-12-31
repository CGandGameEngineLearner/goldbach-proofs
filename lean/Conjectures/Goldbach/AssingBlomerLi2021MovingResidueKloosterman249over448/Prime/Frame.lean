import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part017
-- SPDX-License-Identifier: Apache-2.0

/-! ### RowPlane -/

/-! The action on two real row vectors, with Lebesgue measure. -/

noncomputable section
namespace MovingPlane
open MeasureTheory

abbrev Row := ℝ × ℝ
abbrev Chart := Row × Row

def wedge (x y : Row) : ℝ := x.1*y.2-x.2*y.1
def disc (g : Chart) : ℝ := wedge g.1 g.2

theorem continuous_disc : Continuous disc := by unfold disc wedge; fun_prop

structure Motion where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  det : a*d-b*c=1

namespace Motion

theorem ext {x y : Motion} (a : x.a = y.a) (b : x.b = y.b) (c : x.c = y.c)
    (d : x.d = y.d) : x = y := by
  cases x; cases y
  simp_all

instance : One Motion := ⟨⟨1,0,0,1,by norm_num⟩⟩
instance : Inv Motion := ⟨fun p => ⟨p.d,-p.b,-p.c,p.a,by linarith only [p.det]⟩⟩
instance : Mul Motion := ⟨fun p q =>
  ⟨p.a*q.a+p.b*q.c,p.a*q.b+p.b*q.d,p.c*q.a+p.d*q.c,p.c*q.b+p.d*q.d,by
    linear_combination (q.a*q.d-q.b*q.c)*p.det+q.det⟩⟩

lemma mul_a (p q : Motion) : (p*q).a = p.a*q.a+p.b*q.c := rfl
lemma mul_b (p q : Motion) : (p*q).b = p.a*q.b+p.b*q.d := rfl
lemma mul_c (p q : Motion) : (p*q).c = p.c*q.a+p.d*q.c := rfl
lemma mul_d (p q : Motion) : (p*q).d = p.c*q.b+p.d*q.d := rfl
lemma inv_a (p : Motion) : p⁻¹.a = p.d := rfl
lemma inv_b (p : Motion) : p⁻¹.b = -p.b := rfl
lemma inv_c (p : Motion) : p⁻¹.c = -p.c := rfl
lemma inv_d (p : Motion) : p⁻¹.d = p.a := rfl
lemma one_a : (1:Motion).a = 1 := rfl
lemma one_b : (1:Motion).b = 0 := rfl
lemma one_c : (1:Motion).c = 0 := rfl
lemma one_d : (1:Motion).d = 1 := rfl

instance : Group Motion := Group.ofLeftAxioms
  (fun p q r => by apply Motion.ext <;> simp only [mul_a,mul_b,mul_c,mul_d] <;> ring)
  (fun p => by apply Motion.ext <;> simp [mul_a,mul_b,mul_c,mul_d,one_a,one_b,one_c,one_d])
  (fun p => by
    apply Motion.ext <;> simp only [mul_a,mul_b,mul_c,mul_d,inv_a,inv_b,inv_c,inv_d,one_a,one_b,one_c,one_d]
    all_goals linarith only [p.det])

def move (p : Motion) (g : Chart) : Chart :=
  (p.a • g.1 + p.b • g.2, p.c • g.1 + p.d • g.2)

@[simp] theorem move_one (g : Chart) : move 1 g = g := by simp [move,one_a,one_b,one_c,one_d]

theorem move_mul (p q : Motion) (g : Chart) : (p*q).move g = p.move (q.move g) := by
  ext <;> simp [move,mul_a,mul_b,mul_c,mul_d] <;> ring

@[simp] theorem inv_move (p : Motion) (g : Chart) : p⁻¹.move (p.move g) = g := by
  rw [←move_mul,inv_mul_cancel,move_one]

@[simp] theorem move_inv (p : Motion) (g : Chart) : p.move (p⁻¹.move g) = g := by
  rw [←move_mul,mul_inv_cancel,move_one]

theorem continuous_move (p : Motion) : Continuous p.move := by unfold move; fun_prop

lemma disc_move (p : Motion) (g : Chart) : disc (p.move g) = disc g := by
  simp only [move,disc,wedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination (g.1.1*g.2.2-g.1.2*g.2.1)*p.det

lemma first_coord (p : Motion) (g : Chart) :
    (p.move g).1.1 = p.a*g.1.1+p.b*g.2.1 := rfl
lemma second_coord (p : Motion) (g : Chart) :
    (p.move g).1.2 = p.a*g.1.2+p.b*g.2.2 := rfl
lemma third_coord (p : Motion) (g : Chart) :
    (p.move g).2.1 = p.c*g.1.1+p.d*g.2.1 := rfl
lemma fourth_coord (p : Motion) (g : Chart) :
    (p.move g).2.2 = p.c*g.1.2+p.d*g.2.2 := rfl

lemma a_times_disc (p : Motion) (g : Chart) :
    p.a*disc g = wedge (p.move g).1 g.2 := by
  rw [disc,wedge,wedge,first_coord,second_coord]; ring
lemma b_times_disc (p : Motion) (g : Chart) :
    p.b*disc g = wedge g.1 (p.move g).1 := by
  rw [disc,wedge,wedge,first_coord,second_coord]; ring
lemma c_times_disc (p : Motion) (g : Chart) :
    p.c*disc g = wedge (p.move g).2 g.2 := by
  rw [disc,wedge,wedge,third_coord,fourth_coord]; ring
lemma d_times_disc (p : Motion) (g : Chart) :
    p.d*disc g = wedge g.1 (p.move g).2 := by
  rw [disc,wedge,wedge,third_coord,fourth_coord]; ring

def equiv (p : Motion) : Chart ≃ᵐ Chart where
  toFun := p.move
  invFun := p⁻¹.move
  left_inv := inv_move p
  right_inv := move_inv p
  measurable_toFun := p.continuous_move.measurable
  measurable_invFun := (continuous_move _).measurable

end Motion
end MovingPlane
end

/-! ### RowAction -/

/-! Elementary shear decomposition and invariance of the four-dimensional integral. -/

noncomputable section
namespace MovingPlane.Motion
open MeasureTheory

def up (t : ℝ) : Motion := ⟨1,t,0,1,by ring⟩
def low (t : ℝ) : Motion := ⟨1,0,t,1,by ring⟩

theorem upper (t : ℝ) (g : Chart) :
    (up t).move g = (t • g.2 + g.1,g.2) := by simp [move,up,add_comm]

theorem lower (t : ℝ) (g : Chart) :
    (low t).move g = (g.1,t • g.1 + g.2) := by simp [move,low]

lemma shears {p : Motion} (hc : p.c ≠ 0) :
    p = up ((p.a-1)/p.c) * low p.c * up ((p.d-1)/p.c) := by
  apply Motion.ext <;> simp only [mul_a,mul_b,mul_c,mul_d,up,low] <;> field_simp <;> nlinarith only [p.det]

lemma m_up (t : ℝ) : MeasurePreserving (up t).move := by
  have hm := (up t).continuous_move.measurable
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  change (volume.prod volume) _ = (volume.prod volume) s
  rw [Measure.prod_apply_symm (hm hs),Measure.prod_apply_symm hs]
  refine lintegral_congr fun y => ?_
  have he : (fun x => (x,y)) ⁻¹' ((up t).move ⁻¹' s) =
      (fun x : Row => t • y + x) ⁻¹' ((fun x => (x,y)) ⁻¹' s) := by
    ext x; simp [upper]
  rw [he,measure_preimage_add]

lemma m_low (t : ℝ) : MeasurePreserving (low t).move := by
  have hm := (low t).continuous_move.measurable
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  change (volume.prod volume) _ = (volume.prod volume) s
  rw [Measure.prod_apply (hm hs),Measure.prod_apply hs]
  refine lintegral_congr fun x => ?_
  have he : Prod.mk x ⁻¹' ((low t).move ⁻¹' s) =
      (fun y : Row => t • x + y) ⁻¹' (Prod.mk x ⁻¹' s) := by
    ext y; simp [lower]
  rw [he,measure_preimage_add]

lemma m_mul {p q : Motion} (hp : MeasurePreserving p.move)
    (hq : MeasurePreserving q.move) : MeasurePreserving (p*q).move := by
  rw [show (p*q).move = p.move ∘ q.move from funext (move_mul _ _)]
  exact hp.comp hq

lemma m_nonzero {p : Motion} (hc : p.c ≠ 0) : MeasurePreserving p.move := by
  rw [shears hc]
  exact m_mul (m_mul (m_up _) (m_low _)) (m_up _)

theorem preserving (p : Motion) : MeasurePreserving p.move := by
  by_cases hc : p.c = 0
  · have ha : p.a ≠ 0 := fun he => by have h := p.det; simp [hc,he] at h
    have hh : (low 1*p).c ≠ 0 := by simp [mul_c,low,hc,ha]
    have he : low (-1) * (low 1 * p) = p := by
      have h : low (-1) = (low 1)⁻¹ := by apply Motion.ext <;> simp [low,inv_a,inv_b,inv_c,inv_d]
      rw [h,inv_mul_cancel_left]
    exact he ▸ m_mul (m_low _) (m_nonzero hh)
  exact m_nonzero hc

theorem invariant (p : Motion) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Chart → E) : (∫ g, f (p.move g)) = ∫ g, f g :=
  p.preserving.integral_comp p.equiv.measurableEmbedding f

end MovingPlane.Motion
end

/-! ### RowRoom -/

/-! Local finiteness and bounded measurable functions on the two charts. -/

noncomputable section
namespace MovingPlane
open MeasureTheory Set Finset
open scoped Classical ComplexConjugate

structure ChartGroup where
  link : Bool → Bool → Set Motion
  id : ∀ i, 1 ∈ link i i
  inv : ∀ {i j} {p : Motion}, p ∈ link i j → p⁻¹ ∈ link j i
  comp : ∀ {i j k} {p q : Motion}, p ∈ link j k → q ∈ link i j → p*q ∈ link i k

structure Room (G : ChartGroup) where
  box : Set Chart
  meas : MeasurableSet box
  finite : volume box ≠ ⊤
  hits : ∀ i j, {p : Motion | p ∈ G.link i j ∧ ∃ g ∈ box, p.move g ∈ box}.Finite

/-- A uniform bound with measurable dependence on the frame. -/
structure Regular (f : Chart → ℂ) : Prop where
  meas : Measurable f
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖f g‖ ≤ C

variable {G : ChartGroup} {E : Room G} {i j k : Bool} {p : Motion} {f h : Chart → ℂ}

namespace Regular

theorem comp (hf : Regular f) (p : Motion) : Regular (fun g => f (p.move g)) := by
  obtain ⟨C,hC,h⟩ := hf.bound
  exact ⟨hf.meas.comp p.continuous_move.measurable,C,hC,fun _ => h _⟩

theorem star (hf : Regular f) : Regular (fun g => conj (f g)) := by
  obtain ⟨C,hC,h⟩ := hf.bound
  exact ⟨by have := hf.meas; fun_prop,C,hC,fun g => by rw [Complex.norm_conj]; exact h _⟩

theorem mul (hf : Regular f) (hh : Regular h) : Regular (fun g => f g * h g) := by
  obtain ⟨C,hC,hf'⟩ := hf.bound
  obtain ⟨D,hD,hh'⟩ := hh.bound
  refine ⟨hf.meas.mul hh.meas,C*D,by positivity,fun g => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hf' _) (hh' _) (norm_nonneg _) hC

theorem sum {ι : Type*} (s : Finset ι) (a : ι → Chart → ℂ)
    (ha : ∀ i ∈ s, Regular (a i)) : Regular (fun g => ∑ i ∈ s, a i g) := by
  refine ⟨Finset.measurable_sum _ (fun i hi => (ha i hi).meas),?_⟩
  choose! C hc h using fun i hi => (ha i hi).bound
  exact ⟨∑ i ∈ s, C i,sum_nonneg hc,fun g =>
    (norm_sum_le ..).trans (sum_le_sum fun i hi => h i hi _)⟩

end Regular

structure Packet (E : Room G) (f : Chart → ℂ) : Prop extends Regular f where
  outside : ∀ g ∉ E.box, f g = 0

namespace Packet

theorem mul (hf : Packet E f) (hh : Regular h) : Packet E (fun g => f g * h g) :=
  ⟨hf.toRegular.mul hh,fun g hg => by rw [hf.outside g hg,zero_mul]⟩

theorem star (hf : Packet E f) : Packet E (fun g => conj (f g)) :=
  ⟨hf.toRegular.star,fun g hg => by rw [hf.outside g hg,map_zero]⟩

theorem int (hf : Packet E f) : Integrable f := by
  obtain ⟨C,hC,h⟩ := hf.bound
  have hs : Integrable (E.box.indicator (fun _ => C)) (volume : Measure Chart) :=
    (integrableOn_const E.finite).integrable_indicator E.meas
  refine hs.mono' hf.meas.aestronglyMeasurable (.of_forall fun g => ?_)
  by_cases hg : g ∈ E.box
  · rw [indicator_of_mem hg]; exact h g
  rw [hf.outside g hg,indicator_of_notMem hg,norm_zero]

end Packet

namespace Room
variable (E : Room G)

def active (i j : Bool) := (E.hits i j).toFinset
lemma mem_active {i j : Bool} {p : Motion} :
    p ∈ E.active i j ↔ p ∈ G.link i j ∧ ∃ g ∈ E.box, p.move g ∈ E.box := by
  simp [active]

def orbit (i j : Bool) (f : Chart → ℂ) (g : Chart) :=
  ∑ p ∈ E.active i j, f (p.move g)

lemma regular_orbit (i j : Bool) (hf : Regular f) : Regular (E.orbit i j f) :=
  Regular.sum _ (fun p : Motion => fun g => f (p.move g)) (fun p _ => hf.comp p)

variable {E}
lemma orbit_equiv (hf : Packet E f) {g : Chart} (hg : g ∈ E.box)
    (hp : p ∈ G.link i j) (hh : p.move g ∈ E.box) (k : Bool) :
    E.orbit j k f (p.move g) = E.orbit i k f g := by
  have hcut (i k : Bool) (y : Chart) :
      E.orbit i k f y = ∑ u ∈ (E.active i k).filter (fun u => u.move y ∈ E.box), f (u.move y) :=
    (sum_filter_of_ne (fun u _ h => by_contra fun ht => h (hf.outside _ ht))).symm
  rw [hcut,hcut]
  apply sum_nbij' (fun u => u*p) (fun u => u*p⁻¹)
  · intro u hu
    obtain ⟨hu,hy⟩ := mem_filter.mp hu
    rw [←Motion.move_mul] at hy
    exact mem_filter.mpr ⟨(E.mem_active).mpr ⟨G.comp ((E.mem_active.mp hu).1) hp,
      g,hg,hy⟩,hy⟩
  · intro u hu
    obtain ⟨hu,hy⟩ := mem_filter.mp hu
    have hy' : (u*p⁻¹).move (p.move g) ∈ E.box := by rw [Motion.move_mul,Motion.inv_move]; exact hy
    exact mem_filter.mpr ⟨E.mem_active.mpr ⟨G.comp ((E.mem_active.mp hu).1) (G.inv hp),
      p.move g,hh,hy'⟩,hy'⟩
  · intro u _; simp
  · intro u _; simp
  · intro u _; rw [Motion.move_mul]

end Room
end MovingPlane
end

/-! ### RowShare -/

/-! A partition of unity on every orbit that meets the window. -/

noncomputable section
namespace MovingPlane.Room
open MeasureTheory Set Finset
open scoped Classical ComplexConjugate

variable {G : ChartGroup} (E : Room G)

def mark : Chart → ℂ := E.box.indicator (fun _ => 1)
lemma packet_mark : Packet E E.mark := by
  refine ⟨⟨Measurable.indicator measurable_const E.meas,1,zero_le_one,fun g => ?_⟩,
    fun _ h => indicator_of_notMem h _⟩
  by_cases h : g ∈ E.box <;> simp [mark,h]
lemma mark_eq (g : Chart) : E.mark g = (if g ∈ E.box then 1 else 0) := by
  simp only [mark,Set.indicator_apply]

def count (i : Bool) (g : Chart) : ℝ :=
  (∑ j : Bool, E.orbit i j E.mark g).re

lemma count_meas (i : Bool) : Measurable (E.count i) :=
  Complex.measurable_re.comp (Finset.measurable_sum _ fun j _ =>
    (E.regular_orbit i j E.packet_mark.toRegular).meas)

lemma count_coe (i : Bool) (g : Chart) :
    (E.count i g : ℂ) = ∑ j : Bool, E.orbit i j E.mark g := by
  simp only [count,Complex.re_sum,orbit,mark_eq,apply_ite Complex.re,Complex.one_re,Complex.zero_re,
    Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]

lemma count_lower (i : Bool) {g : Chart} (hg : g ∈ E.box) : 1 ≤ E.count i g := by
  simp only [count,Complex.re_sum,orbit,mark_eq,apply_ite Complex.re,Complex.one_re,Complex.zero_re]
  have hn (j : Bool) (p : Motion) (_ : p ∈ E.active i j) :
      (0:ℝ) ≤ if p.move g ∈ E.box then 1 else 0 := by split <;> simp
  have ho : (1:Motion) ∈ E.active i i :=
    E.mem_active.mpr ⟨G.id i,g,hg,by simpa⟩
  refine le_trans ?_ (single_le_sum (fun j _ => sum_nonneg (hn j)) (mem_univ i))
  exact (by simp [hg] : (1:ℝ) ≤ if (1:Motion).move g ∈ E.box then 1 else 0).trans
    (single_le_sum (hn i) ho)

lemma count_move {i j : Bool} {p : Motion} {g : Chart} (hp : p ∈ G.link i j)
    (hg : g ∈ E.box) (hh : p.move g ∈ E.box) : E.count j (p.move g) = E.count i g := by
  unfold count
  exact congrArg Complex.re (sum_congr rfl fun k _ => orbit_equiv E.packet_mark hg hp hh k)

def weight (i : Bool) : Chart → ℝ := E.box.indicator (fun g => (E.count i g)⁻¹)
def share (i : Bool) (g : Chart) : ℂ := E.weight i g

lemma weight_meas (i : Bool) : Measurable (E.weight i) :=
  (E.count_meas i).inv.indicator E.meas

lemma weight_nn (i : Bool) (g : Chart) : 0 ≤ E.weight i g := by
  by_cases hg : g ∈ E.box
  · rw [weight,indicator_of_mem hg]
    exact inv_nonneg.mpr (zero_le_one.trans (E.count_lower i hg))
  rw [weight,indicator_of_notMem hg]

lemma packet_share (i : Bool) : Packet E (E.share i) := by
  refine ⟨⟨Complex.measurable_ofReal.comp (E.weight_meas i),1,zero_le_one,fun g => ?_⟩,
    fun g hg => by simp [share,weight,hg]⟩
  rw [share,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (E.weight_nn i g)]
  by_cases hg : g ∈ E.box
  · rw [weight,indicator_of_mem hg]
    exact inv_le_one_of_one_le₀ (E.count_lower i hg)
  simp [weight,hg]

lemma share_total (i : Bool) {g : Chart} (hg : g ∈ E.box) :
    ∑ j : Bool, E.orbit i j (E.share j) g = 1 := by
  have hc : (E.count i g:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_pos.trans_le (E.count_lower i hg)).ne'
  calc
    _ = (∑ j : Bool, E.orbit i j E.mark g) * (E.count i g:ℂ)⁻¹ := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [orbit,orbit,sum_mul]
      refine sum_congr rfl fun p hp => ?_
      by_cases hy : p.move g ∈ E.box
      · simp [share,weight,mark,hy,E.count_move (E.mem_active.mp hp).1 hg hy]
      simp [share,weight,mark,hy]
    _ = 1 := by rw [←E.count_coe,mul_inv_cancel₀ hc]

end MovingPlane.Room
end

/-! ### RowCorr -/

/-! Unfolding and refolding the two frame integrals. -/

noncomputable section
namespace MovingPlane.Room
open MeasureTheory Set Finset
open scoped Classical ComplexConjugate

variable {G : ChartGroup} {E : Room G} {i j k : Bool} {p : Motion} {f h : Chart → ℂ}

lemma inv_active (hp : p ∈ E.active i j) : p⁻¹ ∈ E.active j i := by
  obtain ⟨hp,g,hg,hh⟩ := E.mem_active.mp hp
  exact E.mem_active.mpr ⟨G.inv hp,p.move g,hh,by simpa⟩

lemma distribute (hf : Packet E f) (hh : Regular h) (i j : Bool) :
    (∫ g, f g * E.orbit i j h g) = ∑ p ∈ E.active i j, ∫ g, f g * h (p.move g) := by
  simp only [orbit,mul_sum]
  exact integral_finsetSum _ fun p _ => (hf.mul (hh.comp p)).int

lemma reverse (hf : Packet E f) (hh : Packet E h) (i j : Bool) :
    (∫ g, f g * E.orbit i j h g) = ∫ g, h g * E.orbit j i f g := by
  rw [distribute hf hh.toRegular,distribute hh hf.toRegular]
  refine sum_nbij' (fun p => p⁻¹) (fun p => p⁻¹) (fun _ hp => inv_active hp)
    (fun _ hp => inv_active hp) (fun _ _ => inv_inv _) (fun _ _ => inv_inv _) ?_
  intro p _
  conv_rhs => rw [←p.invariant]
  simp only [Motion.inv_move,mul_comm]

variable (E) in
def corr (i j : Bool) (f h : Chart → ℂ) : ℂ :=
  ∫ g, f g * conj (E.orbit i j h g)

lemma corr_eq (hf : Packet E f) (hh : Regular h) (i j : Bool) :
    E.corr i j f h = ∑ p ∈ E.active i j, ∫ g, f g * conj (h (p.move g)) := by
  simpa only [corr,orbit,map_sum] using distribute hf hh.star i j

lemma distribute_orbit (hf : Packet E f) (hh : Packet E h) (k i j : Bool) :
    (∫ g, (f g * conj (E.orbit i j h g)) * E.orbit i k (E.share k) g) =
    ∫ g, E.share k g * (E.orbit k i f g * conj (E.orbit k j h g)) := by
  have ht := hf.mul (E.regular_orbit i j hh.toRegular).star
  rw [reverse ht (E.packet_share k) i k]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  by_cases hg : g ∈ E.box
  · apply congrArg ((E.share k g) * ·)
    conv_lhs => rw [orbit]
    conv_rhs => lhs; rw [orbit]
    rw [sum_mul]
    refine sum_congr rfl fun p hp => ?_
    by_cases hy : p.move g ∈ E.box
    · rw [orbit_equiv hh hg (E.mem_active.mp hp).1 hy j]
    rw [hf.outside _ hy,zero_mul,zero_mul]
  rw [(E.packet_share k).outside _ hg,zero_mul,zero_mul]

theorem gram (hf : Packet E f) (hh : Packet E h) (i j : Bool) :
    E.corr i j f h =
    ∑ k : Bool, ∫ g, E.share k g * (E.orbit k i f g * conj (E.orbit k j h g)) := by
  simp_rw [←distribute_orbit hf hh _ i j]
  have ht := hf.mul (E.regular_orbit i j hh.toRegular).star
  rw [←integral_finsetSum _ (fun k _ =>
    (ht.mul (E.regular_orbit i k (E.packet_share k).toRegular)).int)]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  rw [←mul_sum]
  by_cases hg : g ∈ E.box
  · rw [E.share_total i hg,mul_one]
  rw [hf.outside g hg,zero_mul,zero_mul]

end MovingPlane.Room
end

/-! ### RowCauchy -/

/-! A two-sided Cauchy inequality free of spectral assumptions. -/

noncomputable section
namespace MovingPlane.Room
open MeasureTheory Set Finset
open scoped Classical ComplexConjugate

variable {G : ChartGroup} {E : Room G} {f h : Chart → ℂ}

variable (E) in
def pair (k i j : Bool) (f h : Chart → ℂ) (g : Chart) : ℂ :=
  E.share k g * (E.orbit k i f g * conj (E.orbit k j h g))

lemma int_pair (hf : Packet E f) (hh : Packet E h) (k i j : Bool) :
    Integrable (E.pair k i j f h) :=
  ((E.packet_share k).mul ((E.regular_orbit k i hf.toRegular).mul
    (E.regular_orbit k j hh.toRegular).star)).int

variable (E) in
def energy (k i : Bool) (f : Chart → ℂ) (g : Chart) : ℝ := ‖E.pair k i i f f g‖

variable (E) in
lemma pair_norm (k i j : Bool) (f h : Chart → ℂ) (g : Chart) :
    ‖E.pair k i j f h g‖ = E.weight k g * (‖E.orbit k i f g‖ * ‖E.orbit k j h g‖) := by
  rw [pair,share,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (E.weight_nn ..)]

lemma energy_int (hf : Packet E f) (k i : Bool) :
    Integrable (E.energy k i f) := (int_pair hf hf k i i).norm

lemma diagonal (hf : Packet E f) (i : Bool) :
    ‖E.corr i i f f‖ = ∑ k : Bool, ∫ g, E.energy k i f g := by
  have he (k : Bool) : E.pair k i i f f = fun g => (E.energy k i f g:ℂ) := by
    funext g
    rw [energy,E.pair_norm,pair,share,Complex.mul_conj',Complex.ofReal_mul,
      Complex.ofReal_mul,sq]
  have hn : 0 ≤ ∑ k : Bool, ∫ g, E.energy k i f g :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
  rw [gram hf hf]
  change ‖∑ k : Bool, ∫ g, E.pair k i i f f g‖ = _
  simp_rw [he,integral_complex_ofReal]
  rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]

lemma am_gm (hf : Packet E f) (hh : Packet E h) (i j : Bool) {t : ℝ} (ht : 0 ≤ t) :
    2*t*‖E.corr i j f h‖ ≤ t^2*‖E.corr i i f f‖ + ‖E.corr j j h h‖ := by
  rw [gram hf hh,diagonal hf,diagonal hh,mul_sum,←sum_add_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)) ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have ha := energy_int hf k i
  have hb := energy_int hh k j
  have hc := int_pair hf hh k i j
  change 2*t*‖∫ g, E.pair k i j f h g‖ ≤ _
  refine le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)) ?_
  rw [←integral_const_mul,←integral_const_mul,←integral_add (ha.const_mul _) hb]
  refine integral_mono (hc.norm.const_mul _) ((ha.const_mul _).add hb) fun g => ?_
  dsimp only
  rw [energy,energy,E.pair_norm,E.pair_norm,E.pair_norm]
  linarith only [mul_nonneg (E.weight_nn k g)
    (sq_nonneg (t*‖E.orbit k i f g‖-‖E.orbit k j h g‖))]

theorem cauchy_sq (hf : Packet E f) (hh : Packet E h) (i j : Bool) :
    ‖E.corr i j f h‖^2 ≤ ‖E.corr i i f f‖ * ‖E.corr j j h h‖ := by
  have hq (t : ℝ) : 0 ≤ ‖E.corr i i f f‖*(t*t) + (-2*‖E.corr i j f h‖)*t + ‖E.corr j j h h‖ := by
    rcases le_total t 0 with ht|ht
    · exact add_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) (mul_self_nonneg t))
        (mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (norm_nonneg _)) ht)) (norm_nonneg _)
    linarith only [am_gm hf hh i j ht]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith only [hd]

theorem cauchy (hf : Packet E f) (hh : Packet E h) (i j : Bool) :
    ‖E.corr i j f h‖ ≤ Real.sqrt ‖E.corr i i f f‖ * Real.sqrt ‖E.corr j j h h‖ := by
  rw [←Real.sqrt_mul (norm_nonneg _),Real.le_sqrt (norm_nonneg _) (by positivity)]
  exact cauchy_sq hf hh i j

end MovingPlane.Room
end

/-! ### RowLattice -/

/-! Mixed integral matrices with a prescribed residue for the lower left entry.
The diagonal subgroup is Γ₀(rs) ∩ Γ₁(k). -/

noncomputable section
namespace MovingPlane
open Motion

structure Level where
  k : ℕ
  r : ℕ
  s : ℕ
  kp : 0 < k
  rp : 0 < r
  sp : 0 < s
  div : k ∣ r

namespace Level
variable (L : Level)

def q := L.r*L.s
def root := Real.sqrt L.r

theorem qp : 0 < L.q := Nat.mul_pos L.rp L.sp
theorem root_pos : 0 < L.root := Real.sqrt_pos.mpr (by exact_mod_cast L.rp)
theorem root_sq : L.root^2 = L.r := Real.sq_sqrt (by positivity)

def coord (T : ℝ) (p : Motion) (a b c d : ℤ) : Prop :=
  p.a=a*T ∧ p.b=b/T ∧ p.c=c*T ∧ p.d=d*T

def straight : Set Motion := {p | ∃ a b c d : ℤ,
  coord 1 p a b c d ∧ (L.q : ℤ) ∣ c ∧ (a:ZMod L.k)=1 ∧ (d:ZMod L.k)=1}

def turn (t : ZMod L.k) : Set Motion := {p | ∃ a b c d : ℤ,
  coord L.root p a b c d ∧ (L.s:ℤ) ∣ c ∧ (c:ZMod L.k)=t}

lemma straight_coord (p : Motion) (a b c d : ℤ) :
    coord 1 p a b c d ↔ p.a=(a:ℝ) ∧ p.b=(b:ℝ) ∧ p.c=(c:ℝ) ∧ p.d=(d:ℝ) := by
  simp [coord]

lemma kz : (L.r:ZMod L.k) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr L.div

lemma zero_res {n : ℤ} (hd : (L.q:ℤ) ∣ n) : (n:ZMod L.k) = 0 := by
  obtain ⟨m,rfl⟩ := hd
  simp [q,L.kz]

lemma turn_det {p : Motion} {a b c d : ℤ} (hp : coord L.root p a b c d) :
    (L.r:ℤ)*a*d-b*c=1 := by
  have h := p.det
  obtain ⟨ha,hb,hc,hd⟩ := hp
  rw [ha,hb,hc,hd,show (b:ℝ)/L.root*(c*L.root) = b*c by
    have := L.root_pos
    field_simp] at h
  have hr : (L.r:ℝ)*a*d-b*c=1 := by linear_combination h - (a:ℝ)*d*L.root_sq
  exact_mod_cast hr

lemma turn_res {p : Motion} {a b c d : ℤ} (hp : coord L.root p a b c d) :
    (b:ZMod L.k)*c = -1 := by
  have h := congrArg (fun z : ℤ => (z:ZMod L.k)) (L.turn_det hp)
  simp only [Int.cast_one,Int.cast_sub,Int.cast_mul,Int.cast_natCast,L.kz,zero_mul,zero_sub] at h
  simpa only [neg_neg] using congrArg Neg.neg h

lemma straight_one : (1 : Motion) ∈ L.straight :=
  ⟨1,0,0,1,by simp [coord,one_a,one_b,one_c,one_d],dvd_zero _,by simp,by simp⟩

variable {L : Level} {p p' : Motion} {t : ZMod L.k}

lemma straight_inv (hp : p ∈ L.straight) : p⁻¹ ∈ L.straight := by
  obtain ⟨a,b,c,d,⟨ha,hb,hc,hd⟩,hz,hu,hv⟩ := hp
  exact ⟨d,-b,-c,a,by simp [coord,inv_a,inv_b,inv_c,inv_d,ha,hb,hc,hd,neg_div],dvd_neg.mpr hz,hv,hu⟩

lemma turn_inv (hp : p ∈ L.turn t) : p⁻¹ ∈ L.turn (-t) := by
  obtain ⟨a,b,c,d,⟨ha,hb,hc,hd⟩,hz,hu⟩ := hp
  exact ⟨d,-b,-c,a,by simp [coord,inv_a,inv_b,inv_c,inv_d,ha,hb,hc,hd,neg_div],dvd_neg.mpr hz,
    by rw [Int.cast_neg,hu]⟩

lemma straight_mul (hp : p ∈ L.straight) (hp' : p' ∈ L.straight) : p*p' ∈ L.straight := by
  obtain ⟨a,b,c,d,⟨ha,hb,hc,hd⟩,hz,hu,hv⟩ := hp
  obtain ⟨e,f,g,h,⟨he,hf,hg,hh⟩,hz',hu',hv'⟩ := hp'
  exact ⟨a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h,
    by simp [coord,mul_a,mul_b,mul_c,mul_d,ha,hb,hc,hd,he,hf,hg,hh],
    dvd_add (dvd_mul_of_dvd_left hz _) (dvd_mul_of_dvd_right hz' _),
    by simp [hu,hu',L.zero_res hz'],by simp [hv,hv',L.zero_res hz]⟩

end Level
end MovingPlane
end

/-! ### RowLink -/

/-! The residue constraint survives composition in either orientation. -/

noncomputable section
namespace MovingPlane.Level
open Motion
variable {L : Level} {p p' : Motion} {t : ZMod L.k}

lemma straight_turn (hp : p ∈ L.straight) (hp' : p' ∈ L.turn t) : p*p' ∈ L.turn t := by
  obtain ⟨a,b,c,d,hp,hz,hu,hv⟩ := hp
  obtain ⟨e,f,g,h,⟨he,hf,hg,hh⟩,hz',hu'⟩ := hp'
  obtain ⟨ha,hb,hc,hd⟩ := (straight_coord ..).mp hp
  obtain ⟨m,hem⟩ := (show (L.q:ℤ) ∣ c from hz)
  have hs : (L.s:ℤ) ∣ c := dvd_trans (by rw [q,Nat.cast_mul]; exact dvd_mul_left _ _) hz
  refine ⟨a*e+b*g,a*f+L.r*b*h,c*e+d*g,L.s*m*f+d*h,?_,
    dvd_add (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_right hz' _),
    by simp [L.zero_res hz,hv,hu']⟩
  have := L.root_pos
  simp only [coord,mul_a,mul_b,mul_c,mul_d,ha,hb,hc,hd,he,hf,hg,hh,hem,q]
  push_cast
  rw [←L.root_sq]
  constructor
  · ring
  constructor
  · field_simp
  constructor
  · ring
  field_simp

lemma turn_straight (hp : p ∈ L.turn t) (hp' : p' ∈ L.straight) : p*p' ∈ L.turn t := by
  simpa using turn_inv (straight_turn (straight_inv hp') (turn_inv hp))

lemma turn_turn {t' : ZMod L.k} (hp : p ∈ L.turn t) (hp' : p' ∈ L.turn t')
    (ht : t' = -t) : p*p' ∈ L.straight := by
  obtain ⟨a,b,c,d,hp,hz,hu⟩ := hp
  obtain ⟨e,f,g,h,hp',hz',hu'⟩ := hp'
  have ha₀ : (b:ZMod L.k)*g = 1 := by rw [hu',ht,←hu,mul_neg,L.turn_res hp,neg_neg]
  have hd₀ : (c:ZMod L.k)*f = 1 := by
    have hg := L.turn_res hp'
    rw [hu',ht,←hu,mul_neg] at hg
    rw [mul_comm]
    exact neg_injective hg
  obtain ⟨ha,hb,hc,hd⟩ := hp
  obtain ⟨he,hf,hg,hh⟩ := hp'
  refine ⟨L.r*a*e+b*g,a*f+b*h,L.r*(c*e+d*g),c*f+L.r*d*h,?_,?_,
    by simp [L.kz,ha₀],by simp [L.kz,hd₀]⟩
  · have := L.root_pos
    rw [straight_coord,mul_a,mul_b,mul_c,mul_d,ha,hb,hc,hd,he,hf,hg,hh]
    push_cast
    rw [←L.root_sq]
    refine ⟨?_,?_,?_,?_⟩ <;> field_simp
  rw [q,Nat.cast_mul]
  exact mul_dvd_mul_left _ (dvd_add (dvd_mul_of_dvd_left hz _) (dvd_mul_of_dvd_right hz' _))

def links (L : Level) (t : ZMod L.k) : Bool → Bool → Set Motion
  | false,false | true,true => L.straight
  | false,true => L.turn t
  | true,false => L.turn (-t)

def relation (L : Level) (t : ZMod L.k) : ChartGroup where
  link := L.links t
  id i := by cases i <;> exact L.straight_one
  inv := by
    intro i j p hp
    cases i <;> cases j
    · exact straight_inv hp
    · exact turn_inv hp
    · simpa only [links,neg_neg] using turn_inv (t := -t) hp
    · exact straight_inv hp
  comp := by
    intro i j l p p' hp hp'
    cases i <;> cases j <;> cases l
    · exact straight_mul hp hp'
    · exact turn_straight hp hp'
    · exact turn_turn hp hp' (neg_neg t).symm
    · exact straight_turn hp hp'
    · exact straight_turn hp hp'
    · exact turn_turn hp hp' rfl
    · exact turn_straight hp hp'
    · exact straight_mul hp hp'

end MovingPlane.Level
end

/-! ### RowFinite -/

/-! Local finiteness for the two arithmetic actions. -/

noncomputable section
namespace MovingPlane
open Set MeasureTheory Motion
open scoped Classical

def slab (B : ℝ) := {g : Chart | ‖g‖ ≤ B ∧ 1 ≤ disc g}

lemma slab_meas (B : ℝ) : MeasurableSet (slab B) :=
  (measurableSet_le measurable_norm measurable_const).inter
    (measurableSet_le measurable_const continuous_disc.measurable)

lemma slab_finite (B : ℝ) : volume (slab B) ≠ ⊤ :=
  ne_of_lt ((measure_mono (show slab B ⊆ Metric.closedBall 0 B from
    fun g hg => by simpa using hg.1)).trans_lt (isCompact_closedBall _ _).measure_lt_top)

lemma wedge_le {x y : Row} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    |wedge x y| ≤ 2*B^2 := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hx hy
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul,sq]
  have hb := (abs_nonneg _).trans hx.1
  exact add_le_add (mul_le_mul hx.1 hy.2 (abs_nonneg _) hb) (mul_le_mul hx.2 hy.1 (abs_nonneg _) hb)

lemma small_motion {p : Motion} {g : Chart} {B : ℝ} (hg : g ∈ slab B)
    (hh : p.move g ∈ slab B) :
    |p.a| ≤ 2*B^2 ∧ |p.b| ≤ 2*B^2 ∧ |p.c| ≤ 2*B^2 ∧ |p.d| ≤ 2*B^2 := by
  have hg' := max_le_iff.mp (show max ‖g.1‖ ‖g.2‖ ≤ B from hg.1)
  have hh' := max_le_iff.mp (show max ‖(p.move g).1‖ ‖(p.move g).2‖ ≤ B from hh.1)
  have h (u : ℝ) : |u| ≤ |u*disc g| := by
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans hg.2)]
    exact le_mul_of_one_le_right (abs_nonneg _) hg.2
  refine ⟨(h _).trans ?_,(h _).trans ?_,(h _).trans ?_,(h _).trans ?_⟩
  · rw [a_times_disc]; exact wedge_le hh'.1 hg'.2
  · rw [b_times_disc]; exact wedge_le hg'.1 hh'.1
  · rw [c_times_disc]; exact wedge_le hh'.2 hg'.2
  · rw [d_times_disc]; exact wedge_le hg'.1 hh'.2

lemma finite_grid {T : ℝ} (hT : 0 < T) (B : ℝ) :
    {x : ℝ | (∃ a : ℤ, x=(a:ℝ)*T) ∧ |x| ≤ B}.Finite := by
  let N := ⌈B/T⌉
  apply ((finite_Icc (-N) N).image (fun a : ℤ => (a:ℝ)*T)).subset
  rintro x ⟨⟨a,rfl⟩,ha⟩
  rw [abs_mul,abs_of_pos hT] at ha
  have hu : |(a:ℝ)| ≤ (N:ℝ) := ((le_div_iff₀ hT).mpr ha).trans (Int.le_ceil _)
  have hv : |a| ≤ N := by exact_mod_cast hu
  exact ⟨a,abs_le.mp hv,rfl⟩

lemma finite_coords {T : ℝ} (ht : 0 < T) (B : ℝ) :
    {p : Motion | (∃ a b c d : ℤ, Level.coord T p a b c d) ∧
        ∃ g ∈ slab B, p.move g ∈ slab B}.Finite := by
  let f (p : Motion) := (p.a,p.b,p.c,p.d)
  have hf : Function.Injective f := by
    intro u v h
    simp only [f,Prod.mk.injEq] at h
    exact Motion.ext h.1 h.2.1 h.2.2.1 h.2.2.2
  have h := finite_grid ht (2*B^2)
  have h' := finite_grid (inv_pos.mpr ht) (2*B^2)
  apply ((h.prod (h'.prod (h.prod h))).preimage hf.injOn).subset
  rintro p ⟨⟨a,b,c,d,ha,hb,hc,hd⟩,g,hg,hy⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := small_motion hg hy
  exact ⟨⟨⟨a,ha⟩,h₁⟩,⟨⟨b,hb.trans (div_eq_mul_inv ..)⟩,h₂⟩,⟨⟨c,hc⟩,h₃⟩,⟨d,hd⟩,h₄⟩

namespace Level
variable (L : Level)
lemma finite_straight (B : ℝ) :
    {p : Motion | p ∈ L.straight ∧ ∃ g ∈ slab B, p.move g ∈ slab B}.Finite :=
  (finite_coords one_pos B).subset fun _ h =>
    let ⟨a,b,c,d,hc,_⟩ := h.1
    ⟨⟨a,b,c,d,hc⟩,h.2⟩

lemma finite_turn (t : ZMod L.k) (B : ℝ) :
    {p : Motion | p ∈ L.turn t ∧ ∃ g ∈ slab B, p.move g ∈ slab B}.Finite :=
  (finite_coords L.root_pos B).subset fun _ h =>
    let ⟨a,b,c,d,hc,_⟩ := h.1
    ⟨⟨a,b,c,d,hc⟩,h.2⟩

def window (t : ZMod L.k) (B : ℝ) : Room (L.relation t) where
  box := slab B
  meas := slab_meas B
  finite := slab_finite B
  hits := by
    intro i j
    cases i <;> cases j
    · exact L.finite_straight B
    · exact L.finite_turn t B
    · exact L.finite_turn (-t) B
    · exact L.finite_straight B

end Level
end MovingPlane
end

/-! ### RowChange -/

/-! Changing variables to the two lower rows produces the factor c⁻². -/

noncomputable section
namespace MovingPlane.Motion
open MeasureTheory Set
open scoped ENNReal

variable {p : Motion}

def both (p : Motion) (g : Chart) : Chart := ((p.move g).2,g.2)
def restore (p : Motion) (y : Chart) : Chart := (p.c⁻¹ • (y.1 - p.d • y.2),y.2)

lemma restore_both (hp : p.c ≠ 0) (g : Chart) : p.restore (p.both g) = g := by
  simp only [both,move,restore,add_sub_cancel_right,inv_smul_smul₀ hp]
lemma both_restore (hp : p.c ≠ 0) (y : Chart) : p.both (p.restore y) = y := by
  simp only [both,move,restore,smul_inv_smul₀ hp,sub_add_cancel]

def exchange (hp : p.c ≠ 0) : Chart ≃ᵐ Chart where
  toFun := p.both
  invFun := p.restore
  left_inv := restore_both hp
  right_inv := both_restore hp
  measurable_toFun := by change Measurable p.both; unfold both move; fun_prop
  measurable_invFun := by change Measurable p.restore; unfold restore; fun_prop

lemma restore_disc (hp : p.c ≠ 0) (y : Chart) :
    disc (p.restore y) = wedge y.1 y.2 / p.c := by
  rw [eq_div_iff hp,mul_comm,c_times_disc,show (p.move (p.restore y)).2 = y.1 from
    congrArg Prod.fst (both_restore hp y)]
  rfl

lemma map_scale {a : ℝ} (ha : a ≠ 0) :
    Measure.map (Prod.map (fun x : Row => a • x) (id : Row → Row)) volume =
    ENNReal.ofReal ((a^2)⁻¹) • (volume : Measure Chart) := by
  have he : Module.finrank ℝ Row = 2 := by simp [Row,Module.finrank_prod]
  change Measure.map _ (volume.prod volume) = _ • volume.prod volume
  rw [←Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    Measure.map_addHaar_smul volume ha,Measure.map_id,he,abs_of_nonneg (by positivity),
    Measure.prod_smul_left]

lemma map_both (hp : p.c ≠ 0) :
    Measure.map p.both volume = ENNReal.ofReal ((p.c^2)⁻¹) • (volume : Measure Chart) := by
  have he : p.both = (up p.d).move ∘ Prod.map (fun x : Row => p.c • x) (id : Row → Row) := by
    ext x <;> simp [both,move,up,add_comm]
  rw [he,←Measure.map_map (continuous_move _).measurable (by fun_prop),
    map_scale hp,Measure.map_smul _ (continuous_move _).measurable.aemeasurable,(m_up _).map_eq]

lemma restore_int {f : Chart → ℂ} (hp : p.c ≠ 0) (hf : Integrable f) :
    Integrable (fun y => f (p.restore y)) := by
  have hm : MeasurableEmbedding p.both := (exchange hp).measurableEmbedding
  have hc : ENNReal.ofReal ((p.c^2)⁻¹) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  rw [←integrable_smul_measure hc ENNReal.ofReal_ne_top,←map_both hp,hm.integrable_map_iff]
  simpa only [Function.comp_def,restore_both hp] using hf

theorem substitute (hp : p.c ≠ 0) (f : Chart → ℂ) :
    (∫ g, f g) = (((p.c^2)⁻¹:ℝ):ℂ) * ∫ y, f (p.restore y) := by
  have hm : MeasurableEmbedding p.both := (exchange hp).measurableEmbedding
  have h := hm.integral_map (μ := volume) (fun y => f (p.restore y))
  rw [map_both hp,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    Complex.real_smul] at h
  simpa only [restore_both hp] using h.symm

end MovingPlane.Motion
end

/-! ### RowPoint -/

/-! The two slope coordinates and their offsets under a change of frame. -/

noncomputable section
namespace MovingPlane
open Motion MeasureTheory

def lead (i : Bool) (x : Row) := if i then x.1 else x.2
def side (i : Bool) (x : Row) := lead (!i) x

lemma continuous_lead (i : Bool) : Continuous (lead i) := by cases i; exact continuous_snd; exact continuous_fst
lemma continuous_side (i : Bool) : Continuous (side i) := continuous_lead ..

lemma lead_norm (i : Bool) (x : Row) : ‖x‖ = max |lead i x| |side i x| := by
  cases i <;> simp [lead,side,Prod.norm_def,max_comm]

lemma lead_linear (i : Bool) (a b : ℝ) (x y : Row) :
    lead i (a • x+b • y) = a*lead i x+b*lead i y := by
  cases i <;> simp [lead]

def slope (i : Bool) (g : Chart) := lead i g.1 / lead i g.2

lemma slope_meas (i : Bool) : Measurable (slope i) := by unfold slope; have := (continuous_lead i).measurable; fun_prop

def delta (i : Bool) (w : ℝ) (y : Chart) := lead i y.1 / (w * lead i y.2)
def offset (j : Bool) (w : ℝ) (y : Chart) := lead j y.2 / (w * lead j y.1)

variable {p : Motion} {i j : Bool} {y : Chart}

lemma input_slope (hp : p.c ≠ 0) (hy : lead i y.2 ≠ 0) :
    slope i (p.restore y) = delta i p.c y - p.d/p.c := by
  have hu : lead i y.1 = p.c * lead i (p.restore y).1 + p.d * lead i y.2 := by
    have h := congrArg (fun z : Chart => lead i z.1) (both_restore hp y)
    simp only [both,move,lead_linear] at h
    exact h.symm
  rw [slope,delta,hu,show (p.restore y).2 = y.2 from rfl]
  field_simp
  ring

lemma output_slope (hp : p.c ≠ 0) (hy : lead j y.1 ≠ 0) :
    slope j (p.move (p.restore y)) = p.a/p.c - offset j p.c y := by
  have hu : (p.move (p.restore y)).2 = y.1 := congrArg Prod.fst (both_restore hp y)
  have hv := congrArg (fun z : Chart => lead j z.2) (inv_move p (p.restore y))
  change lead j ((p⁻¹).c • (p.move (p.restore y)).1+(p⁻¹).d • (p.move (p.restore y)).2) =
    lead j y.2 at hv
  rw [lead_linear,hu,inv_c,inv_d] at hv
  rw [slope,hu,offset,←hv]
  field_simp
  ring

lemma lift_left {n : ℕ} (hn : 0 < n) (x : ZMod n) (v : ℝ) :
    ∃ a : ℤ, (a:ZMod n)=x ∧ (a:ℝ)/n - v ∈ Set.Ico 0 1 := by
  have hn' := Nat.cast_pos (α:=ℝ) |>.mpr hn
  letI : NeZero n := ⟨hn.ne'⟩
  let u := (x.val:ℝ)/n - v
  refine ⟨(x.val:ℤ) - n*⌊u⌋,?_,?_⟩
  · simp
  have h : (↑((x.val:ℤ) - n*⌊u⌋):ℝ)/n-v = Int.fract u := by
    rw [Int.fract]
    push_cast
    unfold u
    field_simp
    ring
  exact h ▸ (show Int.fract u ∈ Set.Ico (0:ℝ) 1 from ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)

lemma lift_right {n : ℕ} (hn : 0 < n) (x : ZMod n) (v : ℝ) :
    ∃ d : ℤ, (d:ZMod n)=x ∧ v - (d:ℝ)/n ∈ Set.Ico 0 1 := by
  obtain ⟨a,ha,h⟩ := lift_left hn (-x) (-v)
  exact ⟨-a,by simp [ha],by rw [Int.cast_neg,neg_div,sub_neg_eq_add,add_comm]; simpa using h⟩

lemma lift_only {n : ℕ} (hn : 0 < n) {a b : ℤ} {x y : ℝ}
    (h : (a:ZMod n)=(b:ZMod n)) (hx : x ∈ Set.Ico 0 1) (hy : y ∈ Set.Ico 0 1)
    (he : x-y = (a:ℝ)/n - (b:ℝ)/n) : a=b := by
  have hd : (n:ℤ) ∣ a-b := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by rw [Int.cast_sub,h,sub_self])
  obtain ⟨k,hk⟩ := hd
  have hn' := Nat.cast_pos (α:=ℝ) |>.mpr hn
  have hh : x-y=(k:ℝ) := by
    rw [he,←sub_div,←Int.cast_sub,hk,Int.cast_mul,Int.cast_natCast]
    field_simp
  have h₁ : (-1:ℤ) < k := by exact_mod_cast (by linarith only [hx.1,hy.2,hh] : (-1:ℝ)<k)
  have h₂ : k < (1:ℤ) := by exact_mod_cast (by linarith only [hx.2,hy.1,hh] : (k:ℝ)<1)
  rw [show k=0 by omega,mul_zero] at hk
  exact sub_eq_zero.mp hk

end MovingPlane
end

/-! ### RowColumn -/

/-! Coordinates of one integral column, including the two lifts of the same residue. -/

noncomputable section
namespace MovingPlane
open Motion Set Finset
open scoped Classical

structure Column where
  R : ℕ
  n : ℕ
  k : ℕ
  hr : 0 < R
  hn : 0 < n
  hrn : R.Coprime n
  hd : k ∣ n

namespace Column
variable (J : Column)
instance nz : NeZero J.n := ⟨J.hn.ne'⟩

def T := Real.sqrt J.R
lemma tp : 0 < J.T := Real.sqrt_pos.mpr (by exact_mod_cast J.hr)
lemma ts : J.T^2 = J.R := Real.sq_sqrt (by positivity)
def c := (J.n:ℝ) * J.T
lemma cp : 0 < J.c := mul_pos (by exact_mod_cast J.hn) J.tp

def proj := ZMod.castHom J.hd (ZMod J.k)
def residues := Finset.univ.filter (fun x : (ZMod J.n)ˣ => J.proj x=1)
def top (x : (ZMod J.n)ˣ) : ZMod J.n := (J.R:ZMod J.n)⁻¹ * (↑x⁻¹ : ZMod J.n)

lemma R_unit : IsUnit (J.R:ZMod J.n) :=
  ⟨ZMod.unitOfCoprime J.R J.hrn,ZMod.coe_unitOfCoprime ..⟩

lemma mul_top (x : (ZMod J.n)ˣ) : (J.R:ZMod J.n) * J.top x * x = 1 := by
  rw [top,←mul_assoc,ZMod.mul_inv_of_unit _ J.R_unit,one_mul,x.inv_mul]

lemma top_unique (x : (ZMod J.n)ˣ) (a : ZMod J.n) (h : (J.R:ZMod J.n)*a*x = 1) :
    a = J.top x := by
  apply (J.R_unit.mul x.isUnit).mul_left_inj.mp
  rw [←mul_assoc,←mul_assoc,mul_comm a,mul_comm (J.top x),h,mul_top]

def point (p : Motion) : Prop := ∃ a b d : ℤ, Level.coord J.T p a b J.n d ∧ (d:ZMod J.k) = 1

def rep (x : (ZMod J.n)ˣ) (p : Motion) : Prop :=
  ∃ a b d : ℤ, Level.coord J.T p a b J.n d ∧ (a:ZMod J.n)=J.top x ∧ (d:ZMod J.n)=x

variable {J} {x : (ZMod J.n)ˣ} {p : Motion} {a b d : ℤ}

lemma coord_det (h : Level.coord J.T p a b J.n d) :
    (J.R:ℤ)*a*d - b*J.n = 1 := by
  have h' := p.det
  obtain ⟨ha,hb,hc,hd⟩ := h
  rw [ha,hb,hc,hd,show (b:ℝ)/J.T*((J.n:ℤ)*J.T) = b*(J.n:ℤ) by
    have := J.tp
    field_simp] at h'
  have hr : (J.R:ℝ)*a*d-b*(J.n:ℤ)=1 := by linear_combination h' - (a:ℝ)*d*J.ts
  exact_mod_cast hr

lemma point.pc (h : J.point p) : p.c = J.c := by
  obtain ⟨a,b,d,⟨_,_,hc,_⟩,_⟩ := h
  simpa [c] using hc

lemma rep.point (h : J.rep x p) (hx : x ∈ J.residues) : J.point p := by
  obtain ⟨a,b,d,h,h₁,h₂⟩ := h
  refine ⟨a,b,d,h,?_⟩
  have h := (mem_filter.mp hx).2
  rwa [←h₂,map_intCast] at h

lemma point.residue (h : J.point p) : ∃ x ∈ J.residues, J.rep x p := by
  obtain ⟨a,b,d,h,hd⟩ := h
  have he : (J.R:ZMod J.n)*a*d = 1 := by
    have hh := congrArg (fun z : ℤ => (z:ZMod J.n)) (coord_det h)
    simpa using hh
  let x : (ZMod J.n)ˣ := ⟨d,J.R*(a:ZMod J.n),by rw [mul_comm]; exact he,he⟩
  refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,a,b,d,h,J.top_unique x _ he,rfl⟩
  change J.proj (d:ZMod J.n)=1
  rw [map_intCast,hd]

lemma rep.unique {z : (ZMod J.n)ˣ} (h : J.rep x p) (h' : J.rep z p) : x=z := by
  obtain ⟨a,b,d,⟨_,_,_,hd⟩,_,hx⟩ := h
  obtain ⟨a',b',d',⟨_,_,_,hd'⟩,_,hz⟩ := h'
  have he := mul_right_cancel₀ J.tp.ne' (hd.symm.trans hd')
  have hd'' : d=d' := by exact_mod_cast he
  exact Units.ext (hx.symm.trans (hd'' ▸ hz))

lemma rep.exists_of_cast (ha : (a:ZMod J.n) = J.top x) (hd : (d:ZMod J.n) = x) :
    ∃ p : Motion, J.rep x p ∧ p.a=(a:ℝ)*J.T ∧ p.d=(d:ℝ)*J.T := by
  have hv : (J.n:ℤ) ∣ (J.R:ℤ)*a*d - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast,ha,hd,J.mul_top,Int.cast_one,sub_self]
  obtain ⟨b,hb⟩ := hv
  have hh : (J.R:ℝ)*a*d - 1 = (J.n:ℝ)*b := by exact_mod_cast hb
  have hdet : (a:ℝ)*J.T*(d*J.T) - b/J.T*(J.n*J.T)=1 := by
    rw [show (b:ℝ)/J.T*(J.n*J.T) = J.n*b by have := J.tp; field_simp]
    linear_combination hh + (a:ℝ)*d*J.ts
  exact ⟨⟨_,_,_,_,hdet⟩,⟨a,b,d,⟨rfl,rfl,by simp,rfl⟩,ha,hd⟩,rfl,rfl⟩

end Column
end MovingPlane
end

/-! ### RowLift -/

/-! There is exactly one pair of integral lifts in the two fundamental strips. -/

noncomputable section
namespace MovingPlane
open Motion Set Finset
open scoped Classical
namespace Column

variable {J : Column} {p q : Motion} {i j : Bool} {y : Chart} {x : (ZMod J.n)ˣ}

def visible (i j : Bool) (y : Chart) (p : Motion) :=
  slope i (p.restore y) ∈ Set.Ico 0 1 ∧ slope j (p.move (p.restore y)) ∈ Set.Ico 0 1

lemma rep.pc (h : J.rep x p) : p.c=J.c := by
  obtain ⟨a,b,d,⟨_,_,hc,_⟩,_⟩ := h
  simpa [c] using hc

lemma ratio {a : ℤ} {u : ℝ} (h : u=(a:ℝ)*J.T) : u/J.c=(a:ℝ)/J.n := by
  have := J.tp
  have := J.hn
  rw [h,c]
  field_simp

lemma rep.slopes (h : J.rep x p) (hi : lead i y.2 ≠ 0) (hj : lead j y.1 ≠ 0) :
    ∃ a d : ℤ, (a:ZMod J.n)=J.top x ∧ (d:ZMod J.n)=x ∧
      p.a=(a:ℝ)*J.T ∧ p.d=(d:ℝ)*J.T ∧
      slope i (p.restore y) = delta i J.c y - (d:ℝ)/J.n ∧
      slope j (p.move (p.restore y)) = (a:ℝ)/J.n - offset j J.c y := by
  have hp := h.pc
  have hc : p.c ≠ 0 := hp.symm ▸ J.cp.ne'
  obtain ⟨a,b,d,⟨ha,_,_,hd⟩,ha',hd'⟩ := h
  exact ⟨a,d,ha',hd',ha,hd,by rw [input_slope hc hi,hp,ratio hd],
    by rw [output_slope hc hj,hp,ratio ha]⟩

lemma lift (J : Column) (x : (ZMod J.n)ˣ)
    (hi : lead i y.2 ≠ 0) (hj : lead j y.1 ≠ 0) :
    ∃ p, J.rep x p ∧ visible i j y p := by
  obtain ⟨a,ha,h₁⟩ := lift_left J.hn (J.top x) (offset j J.c y)
  obtain ⟨d,hd,h₂⟩ := lift_right J.hn (x:ZMod J.n) (delta i J.c y)
  obtain ⟨p,hp,ha',hd'⟩ := rep.exists_of_cast ha hd
  have hc : p.c ≠ 0 := hp.pc.symm ▸ J.cp.ne'
  exact ⟨p,hp,by rwa [visible,input_slope hc hi,output_slope hc hj,hp.pc,ratio ha',ratio hd',
    and_iff_left h₁]⟩

lemma lift_unique (hp : J.rep x p) (hq : J.rep x q)
    (hi : lead i y.2 ≠ 0) (hj : lead j y.1 ≠ 0)
    (hv : visible i j y p) (hw : visible i j y q) : p = q := by
  obtain ⟨a,d,h₁,h₂,ha,hd,hi₁,hj₁⟩ := hp.slopes hi hj
  obtain ⟨a',d',h₃,h₄,ha',hd',hi₂,hj₂⟩ := hq.slopes hi hj
  have h₅ := lift_only J.hn (h₁.trans h₃.symm) hv.2 hw.2 (by rw [hj₁,hj₂]; ring)
  have h₆ := lift_only J.hn (h₂.trans h₄.symm) hw.1 hv.1 (by rw [hi₁,hi₂]; ring)
  have he : p.a=q.a := by rw [ha,ha',h₅]
  have hf : p.d=q.d := by rw [hd,hd',h₆]
  have hc : p.c=q.c := hp.pc.trans hq.pc.symm
  refine Motion.ext he ?_ hc hf
  apply mul_right_cancel₀ (show q.c ≠ 0 by rw [hq.pc]; exact J.cp.ne')
  have h := p.det
  rw [he,hf,hc] at h
  linarith only [h,q.det]

end Column
end MovingPlane
end

/-! ### RowPhase -/

/-! Factoring the two oscillations into their arithmetic and smooth parts. -/

noncomputable section
namespace MovingPlane
open Motion Set Finset
open scoped Classical ComplexConjugate

def osc (x : ℝ) : ℂ := Complex.exp (2*Real.pi*Complex.I*x)

lemma osc_add (x y : ℝ) : osc (x+y) = osc x * osc y := by
  rw [osc,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

lemma osc_zero : osc 0 = 1 := by simp [osc]

@[simp] lemma osc_norm (x : ℝ) : ‖osc x‖ = 1 := by
  rw [osc,Complex.norm_exp]
  simp

lemma osc_conj (x : ℝ) : conj (osc x) = osc (-x) := by
  rw [osc,←Complex.exp_conj,osc]
  push_cast
  congr 1
  rw [show (2:ℂ)=1+1 by norm_num]
  simp

lemma osc_mod {q : ℕ} [NeZero q] (a : ℤ) :
    osc ((a:ℝ)/q) = ZMod.stdAddChar (a:ZMod q) := by
  rw [ZMod.stdAddChar_coe,osc]
  push_cast
  rw [mul_div_assoc']

lemma osc_smooth : ContDiff ℝ ⊤ osc := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
lemma osc_cont : Continuous osc := osc_smooth.continuous

abbrev Amplitude := Row → ℝ → ℂ

def mode (i : Bool) (m : ℤ) (F : Amplitude) (g : Chart) : ℂ :=
  if slope i g ∈ Set.Ico 0 1 then F g.2 (disc g) * osc (-(m:ℝ)*slope i g) else 0

def OnAxis (i : Bool) (F : Amplitude) := ∀ t x, F t x ≠ 0 → lead i t ≠ 0

lemma mode_active {i : Bool} {F : Amplitude} {m : ℤ} {g : Chart} (h : mode i m F g ≠ 0) :
    slope i g ∈ Set.Ico 0 1 ∧ F g.2 (disc g) ≠ 0 := by
  unfold mode at h
  split at h
  · exact ⟨by assumption,left_ne_zero_of_mul h⟩
  contradiction

namespace Column
variable (J : Column)

def arithmetic (m n : ℤ) (x : (ZMod J.n)ˣ) :=
  ZMod.stdAddChar ((m:ZMod J.n)*(x:ZMod J.n)+(n:ZMod J.n)*J.top x)
def kloosterman (m n : ℤ) := ∑ x ∈ J.residues, J.arithmetic m n x

def index (y : Chart) := wedge y.1 y.2 / J.c

def smooth (i j : Bool) (m n : ℤ) (F H : Amplitude) (y : Chart) : ℂ :=
  F y.2 (J.index y) * conj (H y.1 (J.index y)) *
    osc (-(m:ℝ)*delta i J.c y - n * offset j J.c y)

def value (i j : Bool) (m n : ℤ) (F H : Amplitude) (y : Chart) (p : Motion) : ℂ :=
  mode i m F (p.restore y) * conj (mode j n H (p.move (p.restore y)))

variable {J} {p : Motion} {i j : Bool} {y : Chart} {x : (ZMod J.n)ˣ} {F H : Amplitude}

lemma rep.phase (h : J.rep x p) (hi : lead i y.2 ≠ 0) (hj : lead j y.1 ≠ 0)
    (hv : visible i j y p) (m n : ℤ) (F H : Amplitude) :
    value i j m n F H y p = J.arithmetic m n x * J.smooth i j m n F H y := by
  have hc : p.c ≠ 0 := h.pc.symm ▸ J.cp.ne'
  have ht : (p.move (p.restore y)).2 = y.1 := congrArg Prod.fst (both_restore hc y)
  have hx : disc (p.restore y) = J.index y := by rw [restore_disc hc,h.pc,index]
  obtain ⟨a,d,ha,hd,_,_,h₁,h₂⟩ := h.slopes hi hj
  have he : J.arithmetic m n x = osc ((↑(m*d+n*a:ℤ):ℝ)/J.n) := by
    rw [arithmetic,osc_mod,Int.cast_add,Int.cast_mul,Int.cast_mul,ha,hd]
  rw [value,mode,mode,ite_eq_left hv.1,ite_eq_left hv.2,disc_move,ht,hx,he,h₁,h₂,map_mul,osc_conj,
    smooth,show (p.restore y).2=y.2 from rfl]
  have hh : -(m:ℝ)*(delta i J.c y - (d:ℝ)/J.n) +
      -(-(n:ℝ)*((a:ℝ)/J.n - offset j J.c y)) =
      (↑(m*d+n*a:ℤ):ℝ)/J.n + (-(m:ℝ)*delta i J.c y - n*offset j J.c y) := by
    push_cast
    ring
  have hosc := 
    (show osc (-(m:ℝ)*(delta i J.c y - (d:ℝ)/J.n)) *
      osc (-(-(n:ℝ)*((a:ℝ)/J.n - offset j J.c y))) =
      osc ((↑(m*d+n*a:ℤ):ℝ)/J.n) *
        osc (-(m:ℝ)*delta i J.c y - n*offset j J.c y) by rw [←osc_add,←osc_add,hh])
  linear_combination (F y.2 (J.index y) * conj (H y.1 (J.index y))) * hosc

lemma value_active {m n : ℤ} (hF : OnAxis i F) (hH : OnAxis j H) (hp : p.c ≠ 0)
    (h : value i j m n F H y p ≠ 0) :
    lead i y.2 ≠ 0 ∧ lead j y.1 ≠ 0 ∧ visible i j y p := by
  have h₁ := mode_active (left_ne_zero_of_mul h)
  have h₂ := mode_active (show mode j n H (p.move (p.restore y)) ≠ 0 by
    intro hh
    apply right_ne_zero_of_mul h
    rw [hh,map_zero])
  have h₃ := hH _ _ h₂.2
  rw [show (p.move (p.restore y)).2 = y.1 from congrArg Prod.fst (both_restore hp y)] at h₃
  exact ⟨hF _ _ h₁.2,h₃,h₁.1,h₂.1⟩

end Column
end MovingPlane
end

/-! ### RowFiber -/

/-! Exact evaluation of the contribution from one nonzero denominator. -/

noncomputable section
namespace MovingPlane
open Motion Set Finset MeasureTheory
open scoped Classical ComplexConjugate
variable {G : ChartGroup} {E : Room G} {J : Column} {i j : Bool}
  {F H : Amplitude} {m n : ℤ}

namespace Room
variable (E) in
def fibre (i j : Bool) (w : ℝ) := (E.active i j).filter (fun p => p.c=w)

variable (E) in
def slice (i j : Bool) (w : ℝ) (f h : Chart → ℂ) :=
  ∑ p ∈ E.fibre i j w, ∫ g, f g * conj (h (p.move g))

lemma slice_integral {w : ℝ} (hw : w ≠ 0) {f h : Chart → ℂ} (hf : Packet E f) (hh : Regular h)
    (i j : Bool) :
    E.slice i j w f h = (((w^2)⁻¹:ℝ):ℂ) * ∫ y, ∑ p ∈ E.fibre i j w,
      f (p.restore y) * conj (h (p.move (p.restore y))) := by
  have hp {p : Motion} (h : p ∈ E.fibre i j w) : p.c ≠ 0 := (mem_filter.mp h).2.symm ▸ hw
  have hi (p : Motion) (ha : p ∈ E.fibre i j w) :
      Integrable (fun y => f (p.restore y) * conj (h (p.move (p.restore y)))) :=
    restore_int (hp ha) (hf.mul (hh.star.comp p)).int
  rw [integral_finsetSum _ hi,mul_sum]
  refine sum_congr rfl fun p h => ?_
  rw [substitute (hp h),(mem_filter.mp h).2]

end Room

namespace Column

def Identifies (J : Column) (G : ChartGroup) (i j : Bool) :=
  ∀ p : Motion, p ∈ G.link i j ∧ p.c = J.c ↔ J.point p

lemma smooth_active {y : Chart} (hF : OnAxis i F) (hH : OnAxis j H)
    (h : J.smooth i j m n F H y ≠ 0) : lead i y.2 ≠ 0 ∧ lead j y.1 ≠ 0 := by
  have hh := left_ne_zero_of_mul h
  exact ⟨hF _ _ (left_ne_zero_of_mul hh),hH _ _ (fun hz => right_ne_zero_of_mul hh
    (by rw [hz,map_zero]))⟩

lemma fibre_active (hs : J.Identifies G i j) (hf : Packet E (mode i m F)) (hh : Packet E (mode j n H))
    {p : Motion} (hp : J.point p) {y : Chart} (hy : value i j m n F H y p ≠ 0) :
    p ∈ E.fibre i j J.c := by
  have hv : p.restore y ∈ E.box := by
    by_contra h
    exact left_ne_zero_of_mul hy (hf.outside _ h)
  have hw : p.move (p.restore y) ∈ E.box := by
    by_contra h
    exact right_ne_zero_of_mul hy (by rw [hh.outside _ h,map_zero])
  exact mem_filter.mpr ⟨E.mem_active.mpr ⟨((hs p).mpr hp).1,p.restore y,hv,hw⟩,hp.pc⟩

set_option maxHeartbeats 700000 in
theorem lift_sum (hs : J.Identifies G i j) (hF : OnAxis i F) (hH : OnAxis j H)
    (hf : Packet E (mode i m F)) (hh : Packet E (mode j n H)) (y : Chart) :
    (∑ p ∈ E.fibre i j J.c, value i j m n F H y p) =
      J.kloosterman m n * J.smooth i j m n F H y := by
  have hv (p : Motion) (h : p ∈ E.fibre i j J.c) : J.point p := by
    obtain ⟨hl,hc⟩ := mem_filter.mp h
    exact (hs p).mp ⟨(E.mem_active.mp hl).1,hc⟩
  choose! x hx hr using fun p hp => (hv p hp).residue
  have hu (p : Motion) (hp : p ∈ E.fibre i j J.c) (ha : value i j m n F H y p ≠ 0) :=
    value_active hF hH (show p.c ≠ 0 by rw [(hv p hp).pc]; exact J.cp.ne') ha
  rw [kloosterman,sum_mul]
  refine sum_bij_ne_zero (fun p _ _ => x p) (fun p hp _ => hx p hp) ?_ ?_ ?_
  · intro p hp ha q hq hb he
    have hp' := hr p hp
    rw [he] at hp'
    obtain ⟨h₁,h₂,h₃⟩ := hu p hp ha
    exact lift_unique hp' (hr q hq) h₁ h₂ h₃ (hu q hq hb).2.2
  · intro u h₀ h
    obtain ⟨hi,hj⟩ := smooth_active hF hH (right_ne_zero_of_mul h)
    obtain ⟨p,hp,hy⟩ := J.lift u hi hj
    have h' : value i j m n F H y p ≠ 0 := (hp.phase hi hj hy m n F H).symm ▸ h
    have hl := fibre_active hs hf hh (hp.point h₀) h'
    exact ⟨p,hl,h',(hr p hl).unique hp⟩
  intro p hp h
  obtain ⟨hi,hj,hv⟩ := hu p hp h
  exact (hr p hp).phase hi hj hv m n F H

theorem slice_eq (hs : J.Identifies G i j) (hF : OnAxis i F) (hH : OnAxis j H)
    (hf : Packet E (mode i m F)) (hh : Packet E (mode j n H)) :
    E.slice i j J.c (mode i m F) (mode j n H) =
      (((J.c^2)⁻¹:ℝ):ℂ) * (J.kloosterman m n * ∫ y, J.smooth i j m n F H y) := by
  rw [Room.slice_integral J.cp.ne' hf hh.toRegular]
  congr 1
  rw [←integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => lift_sum hs hF hH hf hh y)

end Column
end MovingPlane
end

/-! ### RowIdentify -/

/-! Specialization to the ordinary and mixed columns. -/

noncomputable section
namespace MovingPlane.Level
open Motion

variable (L : Level)

def diagonal {n : ℕ} (hn : 0 < n) (hd : L.q ∣ n) : Column :=
  ⟨1,n,L.k,one_pos,hn,Nat.coprime_one_left _,dvd_trans L.div
    (dvd_trans (dvd_mul_right ..) hd)⟩

def mixed {n : ℕ} (hn : 0 < n) (hr : L.r.Coprime n) : Column :=
  ⟨L.r,n,1,L.rp,hn,hr,one_dvd _⟩

variable {L} {n : ℕ} {p : Motion}

lemma diagonal_c (hn : 0 < n) (hd : L.q ∣ n) : (L.diagonal hn hd).c = n := by
  simp [Column.c,Column.T,diagonal]

lemma straight_det {a b c d : ℤ} (h : coord 1 p a b c d) : a*d - b*c = 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := (straight_coord ..).mp h
  have h' := p.det
  rw [ha,hb,hc,hd] at h'
  exact_mod_cast h'

lemma straight_at (t : ZMod L.k) (i : Bool) : (L.relation t).link i i = L.straight := by
  cases i <;> rfl

lemma diagonal_id (t : ZMod L.k) (i : Bool) (hn : 0 < n) (hd : L.q ∣ n) :
    (L.diagonal hn hd).Identifies (L.relation t) i i := by
  intro p
  have ht : (L.diagonal hn hd).T = 1 := by simp [Column.T,diagonal]
  rw [straight_at,diagonal_c,Column.point,ht]
  change (_ ↔ ∃ a b d : ℤ, coord 1 p a b n d ∧ (d:ZMod L.k)=1)
  constructor
  · rintro ⟨⟨a,b,c,d,h,_,_,hv⟩,he⟩
    have eq : c = n := by exact_mod_cast (((straight_coord ..).mp h).2.2.1.symm.trans he)
    subst c
    exact ⟨a,b,d,h,hv⟩
  rintro ⟨a,b,d,h,hv⟩
  have hz : (L.q:ℤ) ∣ n := by exact_mod_cast hd
  have h₀ := congrArg (fun z : ℤ => (z:ZMod L.k)) (straight_det h)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_one,hv,L.zero_res hz,mul_one,mul_zero,sub_zero] at h₀
  exact ⟨⟨a,b,n,d,h,hz,h₀,hv⟩,by simpa using ((straight_coord ..).mp h).2.2.1⟩

lemma mixed_id (hn : 0 < n) (hr : L.r.Coprime n) (hd : L.s ∣ n) :
    (L.mixed hn hr).Identifies (L.relation (n:ZMod L.k)) false true := by
  intro p
  change (p ∈ L.turn n ∧ p.c=(n:ℝ)*L.root ↔
    ∃ a b d : ℤ, coord L.root p a b n d ∧ (d:ZMod 1)=1)
  constructor
  · rintro ⟨⟨a,b,c,d,h,_,_⟩,he⟩
    have eq : c = n := by exact_mod_cast mul_right_cancel₀ L.root_pos.ne' (h.2.2.1.symm.trans he)
    subst c
    exact ⟨a,b,d,h,Subsingleton.elim ..⟩
  rintro ⟨a,b,d,h,_⟩
  exact ⟨⟨a,b,n,d,h,by exact_mod_cast hd,Int.cast_natCast _⟩,by simpa using h.2.2.1⟩

lemma mixed_kl (hn : 0 < n) (hr : L.r.Coprime n) (m j : ℤ) [NeZero n] :
    (L.mixed hn hr).kloosterman m j =
      ∑ x : (ZMod n)ˣ, ZMod.stdAddChar ((m:ZMod n)*(x:ZMod n)+
        ((j:ZMod n)*(L.r:ZMod n)⁻¹)*(↑x⁻¹:ZMod n)) := by
  have he : (L.mixed hn hr).residues = Finset.univ := by
    apply Finset.filter_true_of_mem
    exact fun _ _ => (show (_ : ZMod 1) = 1 from Subsingleton.elim ..)
  rw [Column.kloosterman,he]
  change (∑ x : (ZMod n)ˣ, ZMod.stdAddChar ((m:ZMod n)*(x:ZMod n)+(j:ZMod n)*
    ((L.r:ZMod n)⁻¹*(↑x⁻¹:ZMod n)))) = _
  simp only [mul_assoc]

lemma window_diag (L : Level) (t : ZMod L.k) (B : ℝ) (i : Bool)
    {F H : Amplitude} {m j : ℤ}
    (hf : Packet (L.window t B) (mode i m F)) (hh : Packet (L.window t B) (mode i j H))
    (hF : OnAxis i F) (hH : OnAxis i H) (hn : 0 < n) (hd : L.q ∣ n) :
    (L.window t B).slice i i n (mode i m F) (mode i j H) =
      (((n:ℝ)^2)⁻¹:ℝ) * ((L.diagonal hn hd).kloosterman m j *
        ∫ y, (L.diagonal hn hd).smooth i i m j F H y) := by
  simpa only [diagonal_c] using Column.slice_eq (diagonal_id t i hn hd) hF hH hf hh

end MovingPlane.Level
end

/-! ### RowFilter -/

/-! Fourier expansion of the congruence on the bottom right entry. -/

noncomputable section
namespace MovingPlane
open Finset
open scoped Classical

variable {k n : ℕ} [NeZero k] [NeZero n]

lemma char_lift (hd : k ∣ n) (z : ZMod k) (x : ZMod n) :
    ZMod.stdAddChar (z * (ZMod.castHom hd (ZMod k)) x) =
    ZMod.stdAddChar ((↑(n/k:ℕ):ZMod n) * (z.val:ZMod n) * x) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hm : (↑(n/k:ℕ):ℝ) * k = n := by exact_mod_cast Nat.div_mul_cancel hd
  have he : (↑((z.val:ℤ)*x.val):ℝ)/k = ↑((↑(n/k:ℕ):ℤ)*z.val*x.val)/ (n:ℝ) := by
    rw [div_eq_div_iff hk hn]
    simp only [Int.cast_mul,Int.cast_natCast]
    linear_combination -(z.val:ℝ)*x.val*hm
  have hw := congrArg osc he
  have hx : (x.val:ZMod k) = ZMod.castHom hd (ZMod k) x := by
    rw [← map_natCast (ZMod.castHom hd (ZMod k)) x.val,ZMod.natCast_zmod_val]
  rw [osc_mod,osc_mod] at hw
  simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,hx] at hw
  exact hw

lemma char_norm (x : ZMod k) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma char_filter (hd : k ∣ n) (x : ZMod n) :
    (∑ z : ZMod k, ZMod.stdAddChar (-z) *
      ZMod.stdAddChar ((↑(n/k:ℕ):ZMod n) * (z.val:ZMod n) * x)) =
      if ZMod.castHom hd (ZMod k) x = 1 then (k:ℂ) else 0 := by
  simp_rw [←char_lift hd,←AddChar.map_add_eq_mul]
  have he (z : ZMod k) : -z + z * ZMod.castHom hd (ZMod k) x =
      z * (ZMod.castHom hd (ZMod k) x - 1) := by ring
  simp_rw [he]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar k),ZMod.card]
  simp only [sub_eq_zero,Nat.cast_ite,Nat.cast_zero]

end MovingPlane
end

/-! ### RowWeil -/

/-! Weil's estimate after Fourier expanding the congruence. The gcd with
the second frequency is independent of the Fourier-shifted first one. -/

noncomputable section
namespace MovingPlane.Column
open Finset MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
variable {J : Column}

def translate (J : Column) [NeZero J.k] (m : ℤ) (z : ZMod J.k) :=
  (m:ZMod J.n) + (↑(J.n/J.k:ℕ):ZMod J.n)*(z.val:ZMod J.n)

lemma filtered [NeZero J.k] (hr : J.R=1) (m d : ℤ) :
    (J.k:ℂ) * J.kloosterman m d =
    ∑ z : ZMod J.k, ZMod.stdAddChar (-z) * completeKloosterman J.n (J.translate m z) d := by
  rw [kloosterman,residues,sum_filter,mul_sum]
  simp_rw [completeKloosterman_eq_sum_units,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have he (z : ZMod J.k) :
      J.translate m z * (x:ZMod J.n) + (d:ZMod J.n)*(↑x⁻¹:ZMod J.n) =
      ((↑(J.n/J.k:ℕ):ZMod J.n)*(z.val:ZMod J.n)*(x:ZMod J.n)) +
      ((m:ZMod J.n)*(x:ZMod J.n)+(d:ZMod J.n)*J.top x) := by
    simp only [translate,top,hr,Nat.cast_one,ZMod.inv_one,one_mul]
    ring
  simp_rw [he,AddChar.map_add_eq_mul,←mul_assoc,←sum_mul]
  rw [char_filter J.hd,proj]
  split <;> simp [arithmetic,AddChar.map_add_eq_mul,mul_assoc]

theorem weil (hr : J.R=1) (m d : ℤ) :
    ‖J.kloosterman m d‖ ≤ (J.n.divisors.card:ℝ) *
      Real.sqrt (J.n.gcd d.natAbs)*Real.sqrt J.n := by
  have hk := Nat.pos_of_dvd_of_pos J.hd J.hn
  let : NeZero J.k := ⟨hk.ne'⟩
  have h₁ (z : ZMod J.k) : J.n.gcd ((J.translate m z).val.gcd d.natAbs) ≤ J.n.gcd d.natAbs :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ J.hn)
      (Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.gcd_dvd_right _ _))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < J.k by exact_mod_cast hk)
  rw [←Complex.norm_natCast J.k,←norm_mul,filtered hr,Complex.norm_natCast]
  refine (norm_sum_le ..).trans ?_
  refine le_trans (b:=∑ _ : ZMod J.k, (J.n.divisors.card:ℝ) *
      Real.sqrt (J.n.gcd d.natAbs)*Real.sqrt J.n) ?_ (by simp [ZMod.card])
  refine sum_le_sum fun z _ => ?_
  rw [norm_mul,char_norm,one_mul]
  refine (completeKloosterman_weil_zmod J.n (J.translate m z) d).trans ?_
  gcongr
  exact h₁ z

end MovingPlane.Column
end
