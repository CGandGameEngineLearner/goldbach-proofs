import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Spectral.Averages
-- SPDX-License-Identifier: Apache-2.0

/-! ### StageTopology -/

/-! Motion as a topological group acting continuously on the ambient chart. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

def coords (g : Motion) : Chart := ((g.a,g.b),(g.c,g.d))

lemma coords_injective : Function.Injective coords := by
  intro g h e
  simp only [coords,Prod.mk.injEq] at e
  exact Motion.ext e.1.1 e.1.2 e.2.1 e.2.2

instance instMetric : MetricSpace Motion := MetricSpace.induced coords coords_injective inferInstance

lemma dist_eq (g h : Motion) : dist g h = ‖coords g - coords h‖ := dist_eq_norm (coords g) (coords h)

lemma coords_cont : Continuous coords := continuous_induced_dom
lemma a_cont : Continuous Motion.a := coords_cont.fst.fst
lemma b_cont : Continuous Motion.b := coords_cont.fst.snd
lemma c_cont : Continuous Motion.c := coords_cont.snd.fst
lemma d_cont : Continuous Motion.d := coords_cont.snd.snd

lemma coords_iff {X : Type*} [TopologicalSpace X] {f : X → Motion} :
    Continuous f ↔ Continuous fun x => coords (f x) :=
  continuous_induced_rng

lemma continuous_of_entries {X : Type*} [TopologicalSpace X] {f : X → Motion}
    (ha : Continuous fun x => (f x).a) (hb : Continuous fun x => (f x).b)
    (hc : Continuous fun x => (f x).c) (hd : Continuous fun x => (f x).d) :
    Continuous f := coords_iff.mpr ((ha.prodMk hb).prodMk (hc.prodMk hd))

instance instTopGroup : IsTopologicalGroup Motion where
  continuous_mul := by
    have ha := a_cont; have hb := b_cont; have hc := c_cont; have hd := d_cont
    apply continuous_of_entries <;> simp only [mul_a,mul_b,mul_c,mul_d] <;> fun_prop
  continuous_inv := by
    have ha := a_cont; have hb := b_cont; have hc := c_cont; have hd := d_cont
    apply continuous_of_entries <;> simp only [inv_a,inv_b,inv_c,inv_d] <;> fun_prop

lemma cont_size : Continuous size := by unfold size; have ha := a_cont; have hb := b_cont; have hc := c_cont; have hd := d_cont; fun_prop
lemma cont_up : Continuous up := by apply continuous_of_entries <;> simp [up] <;> fun_prop

lemma cont_action : Continuous (fun x : Motion × Chart => x.1.move x.2) := by
  have ha := a_cont; have hb := b_cont; have hc := c_cont; have hd := d_cont
  unfold move; fun_prop

def action (g : Motion) : C(Chart,Chart) := ⟨g.move,g.continuous_move⟩

lemma action_cont : Continuous action := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact cont_action

lemma coords_mul (g h : Motion) : coords (g*h) = g.move (coords h) := rfl
lemma coords_disc (g : Motion) : disc (coords g) = 1 := g.det

lemma coords_bound (g : Motion) : ‖coords g‖ ≤ size g := by
  obtain ⟨a,b,c,d⟩ := inside_size g
  simp only [coords,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  exact ⟨⟨a,b⟩,c,d⟩

lemma size_bound (g : Motion) : size g ≤ 1 + 4*‖coords g‖ := by
  have h : ‖coords g‖ ≤ ‖coords g‖ := le_rfl
  conv_lhs at h => simp only [coords,Prod.norm_def,Real.norm_eq_abs]
  simp only [max_le_iff] at h
  unfold size; linarith [h.1.1,h.1.2,h.2.1,h.2.2]

lemma coord_dist {g h : Motion} (r : ℝ) (hr : dist g h ≤ r) :
    |g.a-h.a| ≤ r ∧ |g.b-h.b| ≤ r ∧ |g.c-h.c| ≤ r ∧ |g.d-h.d| ≤ r := by
  rw [dist_eq] at hr
  simp only [coords,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff] at hr
  exact ⟨hr.1.1,hr.1.2,hr.2.1,hr.2.2⟩

end MovingPlane.Hecke.Stage
end

/-! ### StageFrame -/

/-! Reduction of a positive determinant frame to a motion. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

def reduceFrame (x : Chart) : Motion :=
  if h : 0 < disc x then
    ⟨x.1.1 / √(disc x),x.1.2 / √(disc x),x.2.1 / √(disc x),x.2.2 / √(disc x),by
      have hp := Real.sqrt_pos.mpr h
      rw [div_mul_div_comm,div_mul_div_comm,←sub_div,←sq,Real.sq_sqrt h.le]
      exact div_self h.ne'⟩
  else 1

lemma frame_coord {x : Chart} (hx : 0 < disc x) :
    coords (reduceFrame x) = (√(disc x))⁻¹ • x := by
  rw [reduceFrame,dif_pos hx]
  ext <;> simp [coords,div_eq_inv_mul]

@[simp] lemma frame_id (g : Motion) : reduceFrame (coords g) = g := by
  apply coords_injective
  rw [frame_coord (by rw [coords_disc]; exact one_pos),coords_disc,Real.sqrt_one,
    inv_one,one_smul]

lemma move_smul (g : Motion) (r : ℝ) (x : Chart) :
    g.move (r • x) = r • g.move x := by
  ext <;> simp [move] <;> ring

lemma frame_equiv (g : Motion) {x : Chart} (hx : 0 < disc x) :
    reduceFrame (g.move x) = g * reduceFrame x := by
  apply coords_injective
  rw [frame_coord (by rw [disc_move]; exact hx),disc_move,coords_mul,frame_coord hx,move_smul]

lemma disc_smul (x : Chart) (r : ℝ) : disc (r • x) = r^2 * disc x := by
  simp [disc,wedge]; ring

lemma frame_scale {x : Chart} (hx : 0 < disc x) {r : ℝ} (hr : 0 < r) :
    reduceFrame (r • x) = reduceFrame x := by
  apply coords_injective
  have h : 0 < disc (r • x) := by rw [disc_smul]; positivity
  rw [frame_coord h,frame_coord hx,disc_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le,
    smul_smul,mul_inv_rev,inv_mul_cancel_right₀ hr.ne']

lemma coords_inducing : Topology.IsInducing coords := ⟨rfl⟩

lemma frame_cont {x : Chart} (hx : 0 < disc x) : ContinuousAt reduceFrame x := by
  apply coords_inducing.continuousAt_iff.mpr
  have h : ContinuousAt (fun y : Chart => (√(disc y))⁻¹ • y) x :=
    (continuous_disc.continuousAt.sqrt.inv₀ (Real.sqrt_pos.mpr hx).ne').smul continuousAt_id
  refine h.congr ?_
  filter_upwards [continuous_disc.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact (frame_coord hy).symm

def unitFrame : Chart := coords 1

@[simp] lemma unit_disc : disc unitFrame = 1 := coords_disc _
@[simp] lemma unit_reduce : reduceFrame unitFrame = 1 := frame_id _
@[simp] lemma size_one : size (1:Motion) = 3 := by
  norm_num [size,one_a,one_b,one_c,one_d]

lemma size_local (g : Motion) {c : ℝ} (hc : size g < c) :
    ∀ᶠ h in 𝓝 g, size h ≤ c :=
  (cont_size.continuousAt.eventually (gt_mem_nhds hc)).mono fun _ h => h.le

lemma size_near : ∀ᶠ g : Motion in 𝓝 1, size g ≤ 4 :=
  size_local _ (by rw [size_one]; norm_num)

end MovingPlane.Hecke.Stage
end

/-! ### StageLone -/

/-! Strong L¹ continuity and local finiteness give continuous twisted matrix coefficients. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

def l1 (f : Test) := (integ f).toL1 f.val
lemma l1_sub (f h : Test) : l1 (f-h) = l1 f - l1 h := rfl

lemma l1_norm (f : Test) : ‖l1 f‖ = ∫ x, ‖f.val x‖ := by
  rw [l1,Integrable.norm_toL1_eq_lintegral_eNorm,
    integral_norm_eq_lintegral_eNorm (integ f).aestronglyMeasurable]

lemma l1_cont (f : Test) : Continuous fun g : Motion => l1 (shift g f) := by
  exact (continuous_const (y:=l1 f)).compMeasurePreservingLp
    (action_cont.comp continuous_inv) (fun g => (g⁻¹).preserving) (by simp)

lemma link_cont (f h : Test) : Continuous (link f h) := by
  obtain ⟨C,_,hc⟩ := (reg h).bound
  refine continuous_iff_continuousAt.mpr fun g => ?_
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun x => ‖l1 (shift x f) - l1 (shift g f)‖ * C) (𝓝 g) (𝓝 0) := by
    simpa using (((l1_cont f).tendsto g).sub
      (tendsto_const_nhds (x:=l1 (shift g f)))).norm.mul_const C
  refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) ht
  have he := link_norm (f:=shift x f - shift g f) (h:=h) hc 1
  rw [←l1_norm,l1_sub,sub_eq_add_neg,link_add,←neg_one_smul ℂ,link_smul,link_shift,link_shift,
    one_mul,one_mul,neg_one_mul,←sub_eq_add_neg] at he
  rw [dist_eq_norm]
  exact he

variable [NeZero N]
lemma self_cont (χ : DirichletCharacter ℂ N) (f : Test) :
    Continuous fun u : Motion × Motion =>
      (gramForm χ).val (shift u.1 f) (shift u.2 f) := by
  obtain ⟨B,hb,hf⟩ := window f
  refine continuous_iff_continuousAt.mpr fun u => ?_
  let K := max (size u.1) (size u.2) + 1
  let t := (finite_coords one_pos (K*B)).preimage (turn_inj (N:=N)).injOn
  have hs (v : Motion × Motion) (h : size v.1 < K) (k : size v.2 < K) :
      (gramForm χ).val (shift v.1 f) (shift v.2 f) =
      ∑ γ ∈ t.toFinset, ink χ γ * link f f (v.2⁻¹ * (turn γ * v.1)) := by
    rw [unfold_shifts]
    refine finsum_eq_sum_of_support_subset _ (s:=t.toFinset) ?_
    intro γ hγ
    have he : portion χ f v.1 v.2 γ ≠ 0 := hγ
    rw [portion_eq] at he
    obtain ⟨x,hx,hy⟩ := link_hit (mul_ne_zero_iff.mp he).2
    have hb' := zero_le_one.trans hb
    exact t.mem_toFinset.mpr ⟨deck_integral _,x,
      (shifted_fits v.1 hf).mono (mul_le_mul_of_nonneg_right h.le hb') _ hx,
      (shifted_fits v.2 hf).mono (mul_le_mul_of_nonneg_right k.le hb') _ hy⟩
  have hh : ∀ᶠ v : Motion × Motion in 𝓝 u, size v.1 < K :=
    ((cont_size.comp continuous_fst).continuousAt.eventually (gt_mem_nhds
      ((le_max_left ..).trans_lt (lt_add_one _))))
  have hk : ∀ᶠ v : Motion × Motion in 𝓝 u, size v.2 < K :=
    ((cont_size.comp continuous_snd).continuousAt.eventually (gt_mem_nhds
      ((le_max_right ..).trans_lt (lt_add_one _))))
  have H : Continuous fun v : Motion × Motion =>
      ∑ γ ∈ t.toFinset, ink χ γ * link f f (v.2⁻¹ * (turn γ * v.1)) :=
    continuous_finsetSum _ fun γ _ => continuous_const.mul
      ((link_cont f f).comp (by fun_prop))
  exact H.continuousAt.congr (by filter_upwards [hh,hk] with v hv hv' using (hs v hv hv').symm)

end MovingPlane.Hecke.Stage
end

/-! ### StageContinuous -/

/-! Continuity and the level character persist for every dominated state. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

variable [NeZero N] {χ : DirichletCharacter ℂ N}

lemma mass_continuous (χ : DirichletCharacter ℂ N) (f : Test) :
    Continuous (fun g => (gramForm χ).mass (shift g f)) := by
  have h := Complex.continuous_re.comp ((self_cont χ f).comp
    (show Continuous (fun x : Motion => (x,x)) by fun_prop))
  simp only [Function.comp_def] at h
  exact h

lemma shift_limit (χ : DirichletCharacter ℂ N) (f : Test) (g : Motion) :
    Tendsto (fun x => (gramForm χ).mass (shift x f - shift g f)) (𝓝 g) (𝓝 0) := by
  have hc : Continuous fun x => (gramForm χ).mass (shift x f - shift g f) := by
    have h := Complex.continuous_re.comp ((self_cont χ f).comp
      (show Continuous (fun x : Motion => (x,g)) by fun_prop))
    simp only [Function.comp_def] at h
    simp_rw [(gramForm χ).parallelogram]
    exact ((mass_continuous χ f).add continuous_const).sub (continuous_const.mul h)
  have h := hc.tendsto g
  rw [sub_self,Form.mass,(gramForm χ).zero,Complex.zero_re] at h
  exact h

namespace State

variable (D : State (system χ))

lemma mass_limit (f : Test) (g : Motion) :
    Tendsto (fun x => D.form.mass (shift x f - shift g f)) (𝓝 g) (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := D.dom
  refine squeeze_zero (fun _ => D.form.nonneg _) (fun x => hc _) ?_
  simpa only [mul_zero,system] using (shift_limit χ f g).const_mul C

lemma cont (f w : Test) : Continuous fun g => D.form.val (shift g f) w := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have h := ((D.mass_limit f g).mul_const (D.form.mass w)).sqrt
  rw [zero_mul,Real.sqrt_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) h
  rw [dist_eq_norm,←D.form.sub]
  exact Real.le_sqrt_of_sq_le (D.form.cauchy ..)

lemma cont_mass (f : Test) : Continuous fun g => D.form.mass (shift g f) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have h := ((D.mass_limit f g).add ((Complex.continuous_re.comp (D.cont f (shift g f))).tendsto g |>.const_mul 2)).sub
    (tendsto_const_nhds (x:=D.form.mass (shift g f)))
  have he (x : Motion) : D.form.mass (shift x f - shift g f) +
      2*(D.form.val (shift x f) (shift g f)).re - D.form.mass (shift g f) =
      D.form.mass (shift x f) := by rw [D.form.parallelogram]; ring
  have ht : 0 + 2*(D.form.val (shift g f) (shift g f)).re - D.form.mass (shift g f) =
      D.form.mass (shift g f) := by unfold Form.mass; ring
  simp only [Function.comp_apply,he,ht] at h
  exact h

lemma respect {f h : Test} (e : ∀ w, (gramForm χ).val f w = (gramForm χ).val h w) (w : Test) :
    D.form.val f w = D.form.val h w := by
  rw [←sub_eq_zero,←D.form.sub]
  apply (D.form.null_iff _).mp
  obtain ⟨C,_,hc⟩ := D.dom
  refine le_antisymm ((hc _).trans ?_) (D.form.nonneg _)
  change C * (gramForm χ).mass (f-h) ≤ 0
  rw [((gramForm χ).null_iff _).mpr (fun z => by rw [(gramForm χ).sub,e,sub_self]),mul_zero]

lemma character (δ : Gamma0 N) (f w : Test) :
    D.form.val (shift (turn δ) f) w = hue χ δ * D.form.val f w := by
  rw [←D.form.smul]
  refine D.respect (fun z => ?_) _
  rw [(gramForm χ).smul]
  exact tone_shift ..

end State

end MovingPlane.Hecke.Stage
end

/-! ### StageObserve -/

/-! The display operators on the full product topology and the unsmoothed observations. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

variable [NeZero N]
variable (χ : DirichletCharacter ℂ N) (i : Good N)

def sumOp : (Motion → ℂ) →L[ℝ] (Motion → ℂ) :=
  ContinuousLinearMap.pi fun g => ∑ x : Option (ZMod i.val),
    coefficient χ x • (ContinuousLinearMap.proj (arm x * g) : (Motion → ℂ) →L[ℝ] ℂ)

def normalized : (Motion → ℂ) →L[ℝ] (Motion → ℂ) := (scale χ i.val)⁻¹ • sumOp χ i

lemma sumOp_val (F : Motion → ℂ) (g : Motion) : sumOp χ i F g =
    ∑ x : Option (ZMod i.val), coefficient χ x * F (arm x * g) := by
  simp [sumOp,ContinuousLinearMap.sum_apply]

lemma normalized_val (F : Motion → ℂ) (g : Motion) : normalized χ i F g =
    (↑(scale χ i.val)⁻¹ : ℂ) * ∑ x : Option (ZMod i.val), coefficient χ x * F (arm x * g) := by
  simp only [normalized,ContinuousLinearMap.smul_apply,Pi.smul_apply,Complex.real_smul,sumOp_val]

lemma scaled_op : scale χ i.val • normalized χ i = sumOp χ i := by
  rw [normalized,smul_smul,mul_inv_cancel₀ (scale_pos χ _).ne',one_smul]

def orbit (f : Test) (g : Motion) := shift g f

lemma follows (f : Test) : Tracks (gramForm χ) (orbit f) (hecke χ i.val) (sumOp χ i) := by
  intro w
  ext1 g
  simp only [sumOp_val,record,orbit,←symmetric_prime χ i.property.2 _ w,component,shift_mul]

variable {χ}
def witness (D : State (system χ)) (f w : Test) (g : Motion) :=
  D.form.val (shift g f) w

lemma witness_cont (D : State (system χ)) (f w : Test) :
    Continuous (witness D f w) := D.cont ..

lemma witness_char (D : State (system χ)) (f w : Test) (δ : Gamma0 N) (g : Motion) :
    witness D f w (turn δ * g) = hue χ δ * witness D f w g := by
  rw [witness,shift_mul,D.character]; rfl

lemma witness_add (D : State (system χ)) (f w : Test) (g : Motion) :
    witness (D.split i true) f w g + witness (D.split i false) f w g = witness D f w g := by
  simp only [witness,State.split_val,dir_true,dir_false,Complex.ofReal_one,Complex.ofReal_neg]; ring

lemma witness_sub (D : State (system χ)) (f w : Test) (g : Motion) :
    witness (D.split i true) f w g - witness (D.split i false) f w g =
    normalized χ i (witness D f w) g := by
  have e : D.form.val ((system χ).act i (shift g f)) w =
      normalized χ i (witness D f w) g := by
    change D.form.val (op χ i.val (shift g f)) w = _
    rw [op,LinearMap.smul_apply,D.form.smul,hecke_apply,D.form.sum,normalized_val]
    simp_rw [D.form.smul]
    simp only [witness,shift_mul]
  simp only [witness,State.split_val,dir_true,dir_false,Complex.ofReal_one,Complex.ofReal_neg]
  rw [←e]
  ring

end MovingPlane.Hecke.Stage
end

/-! ### StageBump -/

/-! Positive unit-integral kernels shrinking towards a scalar representative of the identity. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

lemma slab_compact (R : ℝ) : IsCompact (slab R) := by
  have h : slab R = Metric.closedBall (0:Chart) R ∩ {x | 1 ≤ disc x} := by
    ext x; simp [slab]
  rw [h]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_disc)

lemma in_frame {x : Chart} {R : ℝ} (hx : x ∈ slab R) : 0 < disc x := one_pos.trans_le hx.2

lemma reduced_size {x : Chart} {R : ℝ} (hx : x ∈ slab R) :
    size (reduceFrame x) ≤ 1+4*R := by
  have h : 1 ≤ √(disc x) := Real.one_le_sqrt.mpr hx.2
  refine (size_bound _).trans ?_
  rw [frame_coord (in_frame hx),norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (√(disc x))⁻¹)]
  have he := (mul_le_of_le_one_left (norm_nonneg x) (inv_le_one_of_one_le₀ h)).trans hx.1
  linarith

def center : Chart := (2:ℝ) • unitFrame

lemma center_reduced : reduceFrame center = 1 := by
  rw [center,frame_scale (by rw [unit_disc]; norm_num) (by norm_num),unit_reduce]

lemma center_slab : slab 4 ∈ 𝓝 center := by
  have hd : 1 < disc center := by norm_num [center,disc_smul]
  have hn : ‖center‖ < 4 := by
    norm_num [center,unitFrame,norm_smul,coords,Prod.norm_def,one_a,one_b,one_c,one_d]
  filter_upwards [continuous_disc.continuousAt.eventually (lt_mem_nhds hd),
    continuous_norm.continuousAt.eventually (gt_mem_nhds hn)] with x hx hy using ⟨hy.le,hx.le⟩

structure Kernel where
  val : Chart → ℝ
  cont : Continuous val
  nonneg : ∀ x, 0 ≤ val x
  supp : ∀ x, val x ≠ 0 → x ∈ slab 4
  unit : ∫ x, val x = 1
  M : ℝ
  pos : 0 < M
  bound : ∀ x, val x ≤ M
  lip : ∀ x y, |val x - val y| ≤ M * dist x y

lemma tend_kernel {r : ℝ} (hr : 0 < r) :
    ∃ φ : Kernel, ∀ x, φ.val x ≠ 0 → dist x center < r := by
  obtain ⟨t,ht,hs⟩ := Metric.mem_nhds_iff.mp center_slab
  let s := min (min r t) 1
  have hp : 0 < s := by unfold s; positivity
  have h₁ : s ≤ r := (min_le_left ..).trans (min_le_left ..)
  have h₂ : s ≤ t := (min_le_left ..).trans (min_le_right ..)
  have h₃ : s ≤ 1 := min_le_right ..
  let f (x : Chart) := max (s-dist x center) 0
  have hc : Continuous f := by unfold f; fun_prop
  have hn : ∀ x, 0 ≤ f x := fun x => le_max_right ..
  have hl (x : Chart) (h : f x ≠ 0) : dist x center < s :=
    by
      by_contra! hh
      exact h (max_eq_right (sub_nonpos.mpr hh))
  have hsup : Function.support f ⊆ slab 4 := fun x hx => hs ((hl x hx).trans_le h₂)
  have hi : Integrable f := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (slab_compact 4) hsup)
  let I := ∫ x, f x
  have hI : 0 < I := integral_pos_of_integrable_nonneg_ne_zero (x:=center) hc hi hn
    (by simp [f,hp.ne',max_eq_left hp.le])
  have hsup' (x) (hx : f x / I ≠ 0) : f x ≠ 0 := fun he => hx (by rw [he,zero_div])
  refine ⟨⟨fun x => f x / I,hc.div_const _,fun x => div_nonneg (hn x) hI.le,
    fun x hx => hsup (hsup' x hx),?_,I⁻¹,inv_pos.mpr hI,?_,?_⟩,
    fun x hx => (hl x (hsup' x hx)).trans_le h₁⟩
  · rw [integral_div]
    exact div_self hI.ne'
  · intro x
    rw [←one_div]
    exact div_le_div_of_nonneg_right (max_le (by linarith [dist_nonneg (x:=x) (y:=center)])
      zero_le_one) hI.le
  · intro x y
    rw [←sub_div,abs_div,abs_of_pos hI,inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ hI.le
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left]
    exact abs_dist_sub_le y x center |>.trans_eq (dist_comm ..)

end MovingPlane.Hecke.Stage
end

/-! ### StageKernel -/

/-! Real and complex right averages and the limit of shrinking kernels. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

lemma compact_frames {E : Type*} [NormedAddCommGroup E]
    {F : Motion → E} (hc : Continuous F) (R : ℝ) :
    ContinuousOn (fun x => F (reduceFrame x)) (slab R) :=
  fun x hx => (hc.continuousAt.comp (frame_cont (in_frame hx))).continuousWithinAt

namespace Kernel

variable (φ : Kernel)
def avg (F : Motion → ℂ) := ∫ x, (φ.val x:ℂ) * F (reduceFrame x)
def pick (F : Motion → ℝ) := ∫ x, φ.val x * F (reduceFrame x)

lemma int : Integrable φ.val :=
  (integrableOn_iff_integrable_of_support_subset (s:=slab 4) φ.supp).mp
    (φ.cont.continuousOn.integrableOn_compact (slab_compact 4))

lemma avg_int {F : Motion → ℂ} (hc : Continuous F) :
    Integrable (fun x => (φ.val x : ℂ) * F (reduceFrame x)) := by
  refine (integrableOn_iff_integrable_of_support_subset (s:=slab 4) ?_).mp
    (((Complex.continuous_ofReal.comp φ.cont).continuousOn.mul (compact_frames hc 4)).integrableOn_compact
      (slab_compact 4))
  exact fun x hx => φ.supp x fun h => hx (by simp [h])

lemma pick_int {F : Motion → ℝ} (hc : Continuous F) :
    Integrable (fun x => φ.val x * F (reduceFrame x)) := by
  refine (integrableOn_iff_integrable_of_support_subset (s:=slab 4) ?_).mp
    ((φ.cont.continuousOn.mul (compact_frames hc 4)).integrableOn_compact (slab_compact 4))
  exact fun x hx => φ.supp x fun h => hx (by simp [h])

lemma pick_nonneg {F : Motion → ℝ} (h : ∀ g, 0 ≤ F g) : 0 ≤ φ.pick F :=
  integral_nonneg fun x => mul_nonneg (φ.nonneg x) (h _)

lemma pick_add {F G : Motion → ℝ} (hf : Continuous F) (hg : Continuous G) :
    φ.pick (fun x => F x + G x) = φ.pick F + φ.pick G := by
  simp only [pick,mul_add]
  exact integral_add (φ.pick_int hf) (φ.pick_int hg)

lemma pick_le {F : Motion → ℝ} (hf : Continuous F) {C : ℝ}
    (h : ∀ x ∈ slab 4, F (reduceFrame x) ≤ C) : φ.pick F ≤ C := by
  refine (integral_mono (φ.pick_int hf) (φ.int.mul_const C) ?_).trans_eq ?_
  · intro x
    by_cases hx : φ.val x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (h _ (φ.supp _ hx)) (φ.nonneg _)
  rw [integral_mul_const,φ.unit,one_mul]

lemma avg_add {F G : Motion → ℂ} (hf : Continuous F) (hg : Continuous G) :
    φ.avg (fun x => F x + G x) = φ.avg F + φ.avg G := by
  simp only [avg,mul_add]
  exact integral_add (φ.avg_int hf) (φ.avg_int hg)

lemma avg_sub {F G : Motion → ℂ} (hf : Continuous F) (hg : Continuous G) :
    φ.avg (fun x => F x - G x) = φ.avg F - φ.avg G := by
  simp only [avg,mul_sub]
  exact integral_sub (φ.avg_int hf) (φ.avg_int hg)

lemma avg_mul (z : ℂ) (F : Motion → ℂ) : φ.avg (fun x => z * F x) = z * φ.avg F := by
  unfold avg
  rw [←integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => mul_left_comm ..)

lemma avg_sum {ι : Type} (s : Finset ι) (F : ι → Motion → ℂ) (h : ∀ i, Continuous (F i)) :
    φ.avg (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, φ.avg (F i) := by
  simp only [avg,mul_sum]
  exact integral_finsetSum _ (fun i _ => φ.avg_int (h i))

lemma avg_const (c : ℂ) : φ.avg (fun _ => c) = c := by
  rw [avg,integral_mul_const,integral_complex_ofReal,φ.unit,Complex.ofReal_one,one_mul]

lemma norm_avg {F : Motion → ℂ} {G : Motion → ℝ} (hg : Continuous G)
    (he : ∀ x, φ.val x ≠ 0 → ‖F (reduceFrame x)‖ ≤ G (reduceFrame x)) :
    ‖φ.avg F‖ ≤ φ.pick G := by
  apply norm_integral_le_of_norm_le (φ.pick_int hg)
  refine .of_forall fun x => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg x)]
  by_cases hx : φ.val x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (he _ hx) (φ.nonneg _)

lemma tendsto_avg {φ : ℕ → Kernel}
    (hφ : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x, (φ n).val x ≠ 0 → dist x center < δ)
    {F : Motion → ℂ} (hf : Continuous F) :
    Tendsto (fun n => (φ n).avg F) atTop (𝓝 (F 1)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hc := hf.continuousAt.comp (frame_cont (in_frame (mem_of_mem_nhds center_slab)))
  obtain ⟨δ,hd,H⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
  filter_upwards [hφ δ hd] with n hn
  rw [dist_eq_norm,←(φ n).avg_const (F 1),←(φ n).avg_sub hf continuous_const]
  refine lt_of_le_of_lt ((φ n).norm_avg (G:=fun _ => ε/2) continuous_const ?_)
    (((φ n).pick_le continuous_const (C:=ε/2) (fun _ _ => le_rfl)).trans_lt (half_lt_self he))
  intro x hx
  simpa only [Function.comp_apply,center_reduced,dist_eq_norm] using (H (hn x hx)).le

end Kernel

end MovingPlane.Hecke.Stage
end

/-! ### StageMean -/

/-! Right smoothing is compatible with every prime operator on the left. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

variable [NeZero N] {χ : DirichletCharacter ℂ N}
variable (φ : Kernel) (f w : Test) (D : State (system χ)) (g : Motion)

def average (g : Motion) := φ.avg fun a => witness D f w (g*a)

def expense (g : Motion) := φ.pick fun a => D.form.mass (shift (g*a) f)

lemma int_witness (g : Motion) :
    Continuous fun a => witness D f w (g*a) :=
  (witness_cont ..).comp (continuous_const.mul continuous_id)

lemma int_mass (g : Motion) :
    Continuous fun a => D.form.mass (shift (g*a) f) :=
  (D.cont_mass f).comp (continuous_const.mul continuous_id)

lemma average_char (δ : Gamma0 N) :
    average φ f w D (turn δ * g) = hue χ δ * average φ f w D g := by
  simp only [average,mul_assoc,witness_char,Kernel.avg_mul]

lemma average_add (i : Good N) :
    average φ f w (D.split i true) g + average φ f w (D.split i false) g =
      average φ f w D g := by
  rw [average,average,←φ.avg_add (int_witness ..) (int_witness ..)]
  simp only [witness_add,average]

lemma average_sub (i : Good N) :
    average φ f w (D.split i true) g - average φ f w (D.split i false) g =
      normalized χ i (average φ f w D) g := by
  rw [average,average,←φ.avg_sub (int_witness ..) (int_witness ..)]
  simp only [witness_sub,normalized_val,Kernel.avg_mul]
  have hc (x : Option (ZMod i.val)) :
      Continuous fun a => coefficient χ x * witness D f w (arm x * (g*a)) := by
    exact continuous_const.mul ((witness_cont ..).comp (by fun_prop))
  rw [φ.avg_sum univ _ hc]
  simp only [Kernel.avg_mul,average,mul_assoc]

lemma expense_nonneg : 0 ≤ expense φ f D g :=
  φ.pick_nonneg fun _ => D.form.nonneg _

lemma expense_split (i : Good N) :
    expense φ f (D.split i true) g + expense φ f (D.split i false) g =
      expense φ f D g := by
  rw [expense,expense,←φ.pick_add (int_mass ..) (int_mass ..)]
  simp only [State.split_mass,expense]

lemma average_estimate :
    2 * ‖average φ f w D g‖ ≤ expense φ f D g + D.form.mass w := by
  have he (x : Motion) :
      ‖witness D f w (g*x)‖ ≤ D.form.mass (shift (g*x) f) / 2 + D.form.mass w / 2 := by
    unfold witness
    linarith only [D.form.cross (shift (g*x) f) w]
  have hh := φ.norm_avg (F:=fun x => witness D f w (g*x))
    (G:=fun x => D.form.mass (shift (g*x) f)/2 + D.form.mass w/2)
    (((int_mass f D g).div_const 2).add continuous_const) (fun x _ => he _)
  rw [φ.pick_add ((int_mass f D g).div_const 2) continuous_const] at hh
  have h₁ : φ.pick (fun a => D.form.mass (shift (g*a) f)/2) = expense φ f D g / 2 := by
    simp only [expense,Kernel.pick,←mul_div_assoc,integral_div]
  have h₂ : φ.pick (fun _ => D.form.mass w/2) = D.form.mass w / 2 := by
    rw [Kernel.pick,integral_mul_const,φ.unit,one_mul]
  rw [h₁,h₂] at hh
  unfold average
  linarith only [hh]

lemma expense_initial (χ : DirichletCharacter ℂ N) (f : Test) (g : Motion) :
    ∃ C, ∀ φ : Kernel, expense φ f (system χ).initial g ≤ C := by
  let D := (system χ).initial
  obtain ⟨C,hC⟩ := (slab_compact 4).bddAbove_image (compact_frames (int_mass f D g) 4)
  exact ⟨C,fun φ => φ.pick_le (int_mass f D g) (fun x hx => hC ⟨x,hx,rfl⟩)⟩

lemma average_lim {ψ : ℕ → Kernel}
    (hψ : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x, (ψ n).val x ≠ 0 → dist x center < δ) :
    Tendsto (fun n => average (ψ n) f w D) atTop (𝓝 (witness D f w)) := by
  refine tendsto_pi_nhds.mpr fun g => ?_
  have h := Kernel.tendsto_avg hψ (int_witness f w D g)
  rw [mul_one] at h
  exact h

end MovingPlane.Hecke.Stage
end

/-! ### StageArea -/

/-! Weighted Cauchy on bounded subsets of the frame space. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

variable [NeZero N] {χ : DirichletCharacter ℂ N}
variable (f w : Test) (D : State (system χ)) (R : ℝ) (g : Motion)

def area := ∫ x in slab R, D.form.mass (shift (g * reduceFrame x) f)
def weight := ∫ x in slab R, ‖witness D f w (g * reduceFrame x)‖
def vol (R : ℝ) := volume.real (slab R)

lemma area_int : IntegrableOn (fun x => D.form.mass (shift (g * reduceFrame x) f)) (slab R) :=
  (compact_frames (int_mass f D g) R).integrableOn_compact (slab_compact _)

lemma weight_int : IntegrableOn (fun x => ‖witness D f w (g * reduceFrame x)‖) (slab R) :=
  (compact_frames (int_witness f w D g) R).norm.integrableOn_compact (slab_compact _)

lemma area_nonneg : 0 ≤ area f D R g := integral_nonneg fun _ => D.form.nonneg _

lemma weight_nonneg : 0 ≤ weight f w D R g := integral_nonneg fun _ => norm_nonneg _

lemma area_split (i : Good N) :
    area f (D.split i true) R g + area f (D.split i false) R g = area f D R g := by
  rw [area,area,←integral_add (area_int ..) (area_int ..)]
  simp only [State.split_mass,area]

lemma area_dom {C : ℝ} (hc : ∀ v, D.form.mass v ≤ C * (gramForm χ).mass v) :
    area f D R g ≤ C * area f (system χ).initial R g := by
  unfold area
  rw [←integral_const_mul]
  exact integral_mono (area_int ..) ((area_int ..).const_mul C) fun x => hc _

lemma mixed_le {t : ℝ} (ht : 0 < t) (v : Test) :
    t * ‖D.form.val v w‖ ≤ D.form.mass v + t^2 * D.form.mass w := by
  have h := D.form.cross v ((t:ℂ) • w)
  have he : D.form.mass ((t:ℂ) • w) = t^2 * D.form.mass w := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_pow,D.form.self,D.form.self,D.form.smul,D.form.rsmul,
      Complex.conj_ofReal,sq,mul_assoc]
  rw [he,D.form.rsmul,Complex.conj_ofReal,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at h
  linarith only [h,mul_nonneg ht.le (norm_nonneg (D.form.val v w))]

lemma weight_area {t : ℝ} (ht : 0 < t) :
    t * weight f w D R g ≤ area f D R g + vol R * (t^2 * D.form.mass w) := by
  have h := integral_mono ((weight_int f w D R g).const_mul t)
    ((area_int f D R g).add (integrableOn_const (slab_finite R)
      (C:=t^2 * D.form.mass w))) (fun x => mixed_le w D ht _)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (area_int ..) (integrableOn_const (slab_finite R)),
    setIntegral_const,smul_eq_mul] at h
  exact h

lemma weight_limit {t T J : ℝ} (ht : 0 < t) (hw : D.form.mass w ≤ T)
    (ha : area f D R g ≤ T * J * t^2) :
    weight f w D R g ≤ T * (J + vol R) * t := by
  apply le_of_mul_le_mul_left _ ht
  refine (weight_area f w D R g ht).trans ?_
  have hv : 0 ≤ vol R := measureReal_nonneg
  linarith only [ha,mul_le_mul_of_nonneg_left hw (mul_nonneg hv (sq_nonneg t))]

end MovingPlane.Hecke.Stage
end

/-! ### StageTower -/

/-! At height four to the power j the initial mass grows at most by the height. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

def level (j : ℕ) : ℝ := 2^j
lemma level_one (j : ℕ) : 1 ≤ level j := one_le_pow₀ (by norm_num)
lemma level_pos (j : ℕ) : 0 < level j := one_pos.trans_le (level_one _)
lemma level_sq (j : ℕ) : 1 ≤ level j ^ 2 := one_le_pow₀ (level_one _)

def floorMap (j : ℕ) := stretch (level j)⁻¹ (inv_pos.mpr (level_pos j))
def post (γ : SL(2,ℤ)) (j : ℕ) := deck γ * floorMap j

lemma floor_shape (j : ℕ) (g : Motion) {K : ℝ} (hk : 0 ≤ K)
    (h : size ((floorMap j)⁻¹ * (g * floorMap j)) ≤ K) :
    inside g K (K * level j ^ 2) K K := by
  obtain ⟨ha,hb,hc,hd⟩ := inside_of_size h
  have hp := level_pos j
  have h₁ : ((floorMap j)⁻¹ * (g * floorMap j)).a = g.a := by
    simp [floorMap,stretch,mul_a,mul_c,inv_a,inv_b]; field_simp
  have h₂ : ((floorMap j)⁻¹ * (g * floorMap j)).b = g.b / level j ^ 2 := by
    simp [floorMap,stretch,mul_b,mul_d,inv_a,inv_b]; field_simp
  have h₃ : ((floorMap j)⁻¹ * (g * floorMap j)).c = g.c * level j ^ 2 := by
    simp [floorMap,stretch,mul_a,mul_c,inv_c,inv_d]; ring
  have h₄ : ((floorMap j)⁻¹ * (g * floorMap j)).d = g.d := by
    simp [floorMap,stretch,mul_b,mul_d,inv_c,inv_d]; field_simp
  rw [h₁] at ha
  rw [h₂,abs_div,abs_of_pos (by positivity : 0 < level j^2)] at hb
  rw [h₃,abs_mul,abs_of_pos (by positivity : 0 < level j^2)] at hc
  rw [h₄] at hd
  exact ⟨ha,(div_le_iff₀ (by positivity)).mp hb,
    (le_mul_of_one_le_right (abs_nonneg _) (level_sq j)).trans hc,hd⟩

def liftBox (R L : ℝ) := ((1+4*R)*L)*(1+4*R)

lemma remove_end {L R : ℝ} (hl : 0 ≤ L) (hr : 0 ≤ R) {x : Chart} (hx : x ∈ slab R)
    (g a : Motion)
    (h : size ((g*reduceFrame x)⁻¹ * (a*(g*reduceFrame x))) ≤ L) :
    size (g⁻¹ * (a*g)) ≤ liftBox R L := by
  let b := (g*reduceFrame x)⁻¹ * (a*(g*reduceFrame x))
  have he : g⁻¹ * (a*g) = reduceFrame x * b * (reduceFrame x)⁻¹ := by
    unfold b; group
  have hs := reduced_size hx
  rw [he]
  refine (size_submul ..).trans (mul_le_mul ?_ (by rw [size_inv]; exact hs)
    (size_nonneg _) (by positivity))
  exact (size_submul ..).trans (mul_le_mul hs h (size_nonneg _) (by positivity))

lemma post_shape {L R : ℝ} (hl : 0 ≤ L) (hr : 0 ≤ R) {x : Chart} (hx : x ∈ slab R)
    (γ δ : SL(2,ℤ)) (j : ℕ)
    (h : size ((post γ j * reduceFrame x)⁻¹ * (deck δ * (post γ j * reduceFrame x))) ≤ L) :
    inside (deck (γ⁻¹ * δ * γ)) (liftBox R L) (liftBox R L * level j ^ 2)
      (liftBox R L) (liftBox R L) := by
  apply floor_shape _ _ (by unfold liftBox; positivity)
  simpa only [post,map_mul,map_inv,mul_inv_rev,mul_assoc] using
    remove_end hl hr hx (post γ j) (deck δ) h

lemma box_light (j : ℕ) {K : ℝ} (hk : 0 ≤ K) :
    box K (K*level j^2) K K ≤ (1+2*K)^4 * level j^2 := by
  rw [box]
  have h : 1+2*(K*level j^2) ≤ (1+2*K)*level j^2 := by linarith [level_sq j]
  refine le_trans (b:=(1+2*K)*(((1+2*K)*level j^2)*((1+2*K)*(1+2*K)))) ?_ (by exact le_of_eq (by ring))
  gcongr

variable [NeZero N]
lemma area_post (χ : DirichletCharacter ℂ N) (f : Test) {R : ℝ} (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ j,
      area f (system χ).initial R (post γ j) ≤ C * level j^2 := by
  obtain ⟨L,K,hL,hK,H⟩ := mass_box χ f
  have hl := zero_le_one.trans hL
  have hv : 0 ≤ vol R := measureReal_nonneg
  have hU : 0 ≤ liftBox R L := by unfold liftBox; positivity
  refine ⟨vol R * ((1+2*liftBox R L)^4*K),by positivity,fun γ j => ?_⟩
  have he : Function.Injective (fun δ : Gamma0 N => γ⁻¹ * δ.val * γ) :=
    fun _ _ e => Subtype.ext (mul_left_cancel (mul_right_cancel e))
  let C := (1+2*liftBox R L)^4*K*level j^2
  have hb (x : Chart) (hx : x ∈ slab R) :
      (system χ).initial.form.mass (shift (post γ j * reduceFrame x) f) ≤ C := by
    apply (Complex.re_le_norm _).trans
    refine (H _ _ _ he hU (mul_nonneg hU (sq_nonneg _)) hU hU
      (fun δ e => post_shape hl hr hx γ δ.val j e)).trans ?_
    exact (mul_le_mul_of_nonneg_right (box_light j hU) hK).trans_eq (mul_right_comm ..)
  refine (integral_mono_ae (area_int ..) (integrableOn_const (slab_finite R) (C:=C))
    ((ae_restrict_mem (slab_meas R)).mono hb)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,vol,mul_assoc]

end MovingPlane.Hecke.Stage
end

/-! ### StageBudget -/

/-! Summable high-cusp bounds for a countable exhaustion of the group. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

def growth (j : ℕ) := ((j:ℝ)+1) * level j

lemma growth_pos (j : ℕ) : 0 < growth j := by
  have := level_pos j
  unfold growth; positivity

variable [NeZero N]
variable (χ : DirichletCharacter ℂ N) (f : Test)

def floorCost (R : ℝ) (γ : SL(2,ℤ)) (j : ℕ) : Charge (system χ) where
  val D := area f D R (post γ j)
  nn D := area_nonneg ..
  add D i := area_split ..
  dom D C _ h := area_dom f D R _ h

def paid (R : ℝ) (γ : SL(2,ℤ)) (j : ℕ) :=
  (floorCost χ f R γ j).times ((growth j ^ 2)⁻¹) (by positivity)

lemma paid_sums {R : ℝ} (hr : 0 ≤ R) (γ : SL(2,ℤ)) :
    Summable (fun j => (paid χ f R γ j).val (system χ).initial) := by
  obtain ⟨C,hC,h⟩ := area_post χ f hr
  have hs : Summable (fun j : ℕ => 1/((j:ℝ)+1)^2) := by
    have h := (summable_nat_add_iff (f:=fun j : ℕ => 1/(j:ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))
    simpa only [Nat.cast_add,Nat.cast_one] using h
  refine Summable.of_nonneg_of_le (fun _ => (paid ..).nn _) (fun j => ?_) (hs.mul_left C)
  change (growth j ^ 2)⁻¹ * area f _ R _ ≤ _
  refine (mul_le_mul_of_nonneg_left (h γ j) (by positivity : 0 ≤ (growth j ^ 2)⁻¹)).trans_eq ?_
  have hp := level_pos j
  unfold growth; field_simp

def accumulated (R : ℝ) (hr : 0 ≤ R) (γ : SL(2,ℤ)) :=
  Charge.series (paid χ f R γ) (paid_sums χ f hr γ)

lemma budget_for (R : ℝ) (hr : 0 ≤ R) (γ : SL(2,ℤ)) (D : State (system χ)) (j : ℕ) :
    area f D R (post γ j) ≤ (accumulated χ f R hr γ).val D * growth j ^ 2 := by
  rw [mul_comm,← inv_mul_le_iff₀ (pow_pos (growth_pos _) 2)]
  exact Charge.le_series (paid χ f R γ) (paid_sums χ f hr γ) j D

def Covers (T : Charge (system χ)) :=
  ∀ (γ : SL(2,ℤ)) (r : ℕ), ∃ J : ℝ, 0 < J ∧ ∀ (D : State (system χ)) (j : ℕ),
    area f D (36*(r:ℝ)) (post γ j) ≤ T.val D * J * growth j ^ 2

theorem cover_exists : ∃ T, Covers χ f T := by
  letI : Countable (SL(2,ℤ)) := tag_inj.countable
  let c (x : SL(2,ℤ) × ℕ) :=
    accumulated χ f (36*x.2) (by positivity) x.1
  obtain ⟨T,hT⟩ := Charge.majorant c
  refine ⟨T,fun γ r => ?_⟩
  obtain ⟨J,hJ,h⟩ := hT (γ,r)
  exact ⟨J,hJ,fun D j => (budget_for χ f _ (by positivity) γ D j).trans
    (mul_le_mul_of_nonneg_right (h D) (sq_nonneg _))⟩

end MovingPlane.Hecke.Stage
end

/-! ### StageRadius -/

/-! Right increments are controlled by translating the kernel on the ambient chart. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

lemma move_difference (a b : Motion) (x : Chart) :
    dist (a.move x) (b.move x) ≤ 2 * dist a b * ‖x‖ := by
  obtain ⟨ha,hb,hc,hd⟩ := coord_dist _ (le_refl (dist a b))
  have h {r s t u : ℝ} (h₁ : |r-t| ≤ dist a b) (h₂ : |s-u| ≤ dist a b) :
      ‖r • x.1+s • x.2-(t • x.1+u • x.2)‖ ≤ 2 * dist a b * ‖x‖ := by
    rw [add_sub_add_comm,←sub_smul,←sub_smul,two_mul,add_mul]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul h₁ (norm_fst_le x) (norm_nonneg _) dist_nonneg)
      (mul_le_mul h₂ (norm_snd_le x) (norm_nonneg _) dist_nonneg)
  rw [dist_eq_norm,Prod.norm_def,max_le_iff]
  exact ⟨h ha hb,h hc hd⟩

lemma dist_inv (a : Motion) : dist a⁻¹ 1 = dist a 1 := by
  simp only [dist_eq,coords,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,
    inv_a,inv_b,inv_c,inv_d,one_a,one_b,one_c,one_d,sub_zero,abs_neg]
  simp only [max_comm,max_left_comm,max_assoc]

lemma size_at_one {a : Motion} (h : dist a 1 ≤ 1) : size a ≤ 9 := by
  have h₁ : ‖coords 1‖ = 1 := by
    norm_num [coords,Prod.norm_def,one_a,one_b,one_c,one_d]
  rw [dist_eq] at h
  have he := norm_le_norm_sub_add (coords a) (coords 1)
  linarith only [h₁,h,he,size_bound a]

lemma shifted_slab {x : Chart} {s : ℝ} (hx : x ∈ slab 4) {g : Motion}
    (h : size g * 4 ≤ s) : g.move x ∈ slab s :=
  ⟨(slab_move g hx).1.trans h,(slab_move g hx).2⟩

namespace Kernel
variable (φ : Kernel)
def trans (g : Motion) (x : Chart) := φ.val (g⁻¹.move x)

lemma trans_cont (g : Motion) : Continuous (φ.trans g) := φ.cont.comp g⁻¹.continuous_move

lemma trans_bound (g : Motion) (x : Chart) : |φ.trans g x| ≤ φ.M := by
  rw [trans,abs_of_nonneg (φ.nonneg _)]
  exact φ.bound _

lemma trans_support {R : ℝ} {g : Motion} (h : size g * 4 ≤ R) {x : Chart}
    (hx : φ.trans g x ≠ 0) : x ∈ slab R := by
  simpa using shifted_slab (φ.supp _ hx) (g:=g) h

lemma trans_lip {R : ℝ} {x : Chart} (hx : x ∈ slab R) (g a : Motion) :
    |φ.trans (g*a) x - φ.trans g x| ≤ (φ.M * (2 * (size g * R))) * dist a 1 := by
  rw [trans,trans,mul_inv_rev,move_mul]
  apply (φ.lip ..).trans
  have h := move_difference a⁻¹ 1 (g⁻¹.move x)
  rw [move_one,dist_inv] at h
  have e : ‖g⁻¹.move x‖ ≤ size g * R := by
    rw [←size_inv g] 
    simpa only [inv_inv] using (slab_move g⁻¹ hx).1
  have z := h.trans (mul_le_mul_of_nonneg_left e (mul_nonneg zero_le_two dist_nonneg))
  exact (mul_le_mul_of_nonneg_left z φ.pos.le).trans_eq (by ring)

lemma translated (g : Motion) (F : Motion → ℂ) :
    φ.avg (fun a => F (g*a)) = ∫ x, (φ.trans g x:ℂ)*F (reduceFrame x) := by
  rw [←g.invariant (fun x => (φ.trans g x:ℂ)*F (reduceFrame x)),avg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [trans]
  rw [inv_move]
  by_cases h : φ.val x = 0
  · simp [h]
  rw [frame_equiv g (in_frame (φ.supp _ h))]

end Kernel

end MovingPlane.Hecke.Stage
end

/-! ### StageLocal -/

/-! Uniform local sup and right Lipschitz bounds for all the smoothed observations. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}

variable [NeZero N] {χ : DirichletCharacter ℂ N}
variable (φ : Kernel) (f w : Test) (D : State (system χ)) (R : ℝ) (g : Motion)

def localFn (k : Chart → ℝ) (x : Chart) :=
  (k x : ℂ) * witness D f w (g * reduceFrame x)

lemma local_int {k : Chart → ℝ} (hk : Continuous k) :
    IntegrableOn (localFn f w D g k) (slab R) :=
  (((Complex.continuous_ofReal.comp hk).continuousOn).mul
    (compact_frames (int_witness f w D g) R)).integrableOn_compact (slab_compact R)

lemma local_bound {k : Chart → ℝ} {M : ℝ} (hm : ∀ x ∈ slab R, |k x| ≤ M) :
    ‖∫ x in slab R, localFn f w D g k x‖ ≤ M * weight f w D R g := by
  rw [weight,←integral_const_mul]
  apply norm_integral_le_of_norm_le ((weight_int ..).const_mul M)
  refine (ae_restrict_mem (slab_meas R)).mono fun x hx => ?_
  rw [localFn,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hm x hx) (norm_nonneg _)

lemma local_value {u : Motion} (hu : size u * 4 ≤ R) :
    average φ f w D (g*u) = ∫ x in slab R, localFn f w D g (φ.trans u) x := by
  rw [average]
  simp only [mul_assoc]
  rw [φ.translated u (fun v => witness D f w (g*v))]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have he : φ.trans u x = 0 := by_contra fun h => hx (φ.trans_support hu h)
  simp [localFn,he]

lemma local_size {u : Motion} (hu : size u * 4 ≤ R) :
    ‖average φ f w D (g*u)‖ ≤ φ.M * weight f w D R g := by
  rw [local_value φ f w D R g hu]
  exact local_bound f w D R g (fun x _ => φ.trans_bound u x)

lemma local_diff {u a : Motion} (hu : size u * 36 ≤ R) (ha : dist a 1 ≤ 1) :
    ‖average φ f w D (g*u*a) - average φ f w D (g*u)‖ ≤
      (φ.M * (2 * (size u * R))) * dist a 1 * weight f w D R g := by
  have hs := size_ge u
  have h : size (u*a) * 4 ≤ R := by
    have h₁ := (size_submul u a).trans
      (mul_le_mul_of_nonneg_left (size_at_one ha) (size_nonneg u))
    linarith
  rw [mul_assoc,local_value φ f w D R g h,local_value φ f w D R g (u:=u) (by linarith),
    ←integral_sub (local_int _ _ _ _ _ (φ.trans_cont _)) (local_int _ _ _ _ _ (φ.trans_cont _))]
  have z := local_bound f w D R g (k:=fun x => φ.trans (u*a) x - φ.trans u x)
    (fun _ hx => φ.trans_lip hx u a)
  simpa only [localFn,Complex.ofReal_sub,sub_mul] using z

def allowance (φ : Kernel) (r : ℝ) := φ.M * (1 + 2*r*(36*r))

lemma allowance_pos (φ : Kernel) {r : ℝ} (h : 0 < r) : 0 < allowance φ r := by
  have := φ.pos
  unfold allowance; positivity

lemma local_control {u : Motion} {r : ℝ} (hu : size u ≤ r) :
    ‖average φ f w D (g*u)‖ ≤ allowance φ r * weight f w D (36*r) g ∧
    ∀ a, dist a 1 ≤ 1 → ‖average φ f w D (g*u*a) - average φ f w D (g*u)‖ ≤
      allowance φ r * weight f w D (36*r) g * dist a 1 := by
  have hr := (size_ge u).trans hu
  have hr' := zero_le_one.trans hr
  have hm := φ.pos.le
  have he : φ.M ≤ allowance φ r := le_mul_of_one_le_right hm (le_add_of_nonneg_right (by positivity))
  refine ⟨(local_size φ f w D (36*r) g (u:=u) (by linarith)).trans
    (mul_le_mul_of_nonneg_right he (weight_nonneg ..)),fun a ha => ?_⟩
  refine (local_diff φ f w D (36*r) g (u:=u) (by linarith) ha).trans ?_
  rw [mul_right_comm (allowance φ r)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ dist_nonneg) (weight_nonneg ..)
  refine mul_le_mul_of_nonneg_left ?_ hm
  rw [←mul_assoc]
  exact le_add_of_nonneg_of_le zero_le_one
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu zero_le_two) (by positivity))

end MovingPlane.Hecke.Stage
end

/-! ### StagePanel -/

/-! A compact simultaneous display with common control under bisection. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N}
variable {f w : Test} {T : Charge (system χ)}

def halfPoint := up (1/2)

def fee (φ : Kernel) (f w : Test) (T : Charge (system χ)) (D : State (system χ)) :=
  (T.val D + D.form.mass w) + (expense φ f D 1 + expense φ f D halfPoint)

variable (φ : Kernel)

lemma fee_basic (f w : Test) (T : Charge (system χ)) (D : State (system χ)) :
    T.val D + D.form.mass w ≤ fee φ f w T D :=
  le_add_of_nonneg_right (add_nonneg (expense_nonneg ..) (expense_nonneg ..))

lemma fee_nn (f w : Test) (T : Charge (system χ)) (D : State (system χ)) :
    0 ≤ fee φ f w T D :=
  (add_nonneg (T.nn D) (D.form.nonneg w)).trans (fee_basic ..)

lemma fee_split (f w : Test) (T : Charge (system χ)) (D : State (system χ)) (i : Good N) :
    fee φ f w T (D.split i true) + fee φ f w T (D.split i false) = fee φ f w T D := by
  simp only [fee]
  rw [add_add_add_comm,add_add_add_comm (T.val _),T.add,D.split_mass, add_add_add_comm (expense φ f _ 1),expense_split,expense_split]

lemma fee_gap (f w : Test) (T : Charge (system χ)) (D : State (system χ)) :
    gap 1 halfPoint (average φ f w D) ≤ fee φ f w T D := by
  rw [gap_apply]
  refine (Complex.re_le_norm _).trans ((norm_sub_le ..).trans ?_)
  unfold fee
  linarith only [average_estimate φ f w D 1,average_estimate φ f w D halfPoint,T.nn D,
    expense_nonneg φ f D 1,expense_nonneg φ f D halfPoint]

lemma fee_initial (f w : Test) (T : Charge (system χ)) :
    ∃ C : ℝ, ∀ ψ, fee ψ f w T (system χ).initial ≤ C := by
  obtain ⟨A,hA⟩ := expense_initial χ f 1
  obtain ⟨B,hB⟩ := expense_initial χ f halfPoint
  exact ⟨_ + (A+B),fun ψ => add_le_add le_rfl (add_le_add (hA ψ) (hB ψ))⟩

def Controlled (g : Motion) (r C : ℝ) (F : Motion → ℂ) :=
  ∀ u : Motion, size u ≤ r → ‖F (g*u)‖ ≤ C ∧
    ∀ a : Motion, dist a 1 ≤ 1 → ‖F (g*u*a) - F (g*u)‖ ≤ C * dist a 1

lemma envelope (w : Test) (ht : Covers χ f T) (γ : SL(2,ℤ)) (r : ℕ) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D j, Controlled (post γ j) r
      (fee φ f w T D * (C * growth j)) (average φ f w D) := by
  obtain ⟨J,hJ,H⟩ := ht γ r
  have hv : 0 ≤ vol (36*r) := measureReal_nonneg
  have hφ := allowance_pos φ (show (0:ℝ)<r by exact_mod_cast hr)
  refine ⟨allowance φ r * (J+vol (36*r)),by positivity,fun D j u hu => ?_⟩
  have h₁ := (le_add_of_nonneg_right (D.form.nonneg w)).trans (fee_basic φ f w T D)
  have h₂ := (le_add_of_nonneg_left (T.nn D)).trans (fee_basic φ f w T D)
  have hb := weight_limit f w D (36*r) (post γ j) (growth_pos j) h₂
    ((H D j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hJ.le)
      (sq_nonneg _)))
  have h : allowance φ r * weight f w D (36*r) (post γ j) ≤
      fee φ f w T D * (allowance φ r * (J+vol (36*r)) * growth j) :=
    (mul_le_mul_of_nonneg_left hb hφ.le).trans_eq (by ring)
  obtain ⟨ha,hd⟩ := local_control φ f w D (post γ j) hu
  exact ⟨ha.trans h,fun a he => (hd a he).trans (mul_le_mul_of_nonneg_right h dist_nonneg)⟩

lemma post_id : post 1 0 = 1 := by
  rw [post,map_one,one_mul]
  apply Motion.ext <;> norm_num [floorMap,level,stretch,one_a,one_b,one_c,one_d]

def panel (w : Test) (ht : Covers χ f T) : Display (system χ) Motion where
  val := average φ f w
  cost := fee φ f w T
  op := normalized χ
  nonneg := fee_nn φ f w T
  bound g := by
    obtain ⟨r,hr⟩ := exists_nat_gt (size g)
    have h : 0 < r := Nat.cast_pos.mp ((size_nonneg g).trans_lt hr)
    obtain ⟨C,_,hc⟩ := envelope φ w ht 1 r h
    refine ⟨C * growth 0,fun D => ?_⟩
    simpa only [post_id,one_mul] using (hc D 0 g hr.le).1
  charge := fee_split φ f w T
  joint D i := funext fun g => average_add φ f w D g i
  move D i := funext fun g => average_sub φ f w D g i

end MovingPlane.Hecke.Stage
end

/-! ### StageBody -/

/-! Pointwise closure preserves the level character and the controlled cusp bounds. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N}
variable {f w : Test} {T : Charge (system χ)}

variable {φ : Kernel} {F : Motion → ℂ}

def Automorphic (χ : DirichletCharacter ℂ N) (F : Motion → ℂ) :=
  ∀ δ : Gamma0 N, ∀ g, F (turn δ * g) = hue χ δ * F g

def Tame (F : Motion → ℂ) :=
  ∀ (γ : SL(2,ℤ)) (r : ℕ), 0 < r → ∃ C : ℝ, 0 ≤ C ∧
    ∀ j : ℕ, Controlled (post γ j) r (C * growth j) F

lemma Controlled.limit {s : Set (Motion → ℂ)} {g : Motion} {r C : ℝ}
    (hc : ∀ f ∈ s, Controlled g r C f) (hf : F ∈ closure s) : Controlled g r C F := by
  intro u hu
  constructor
  · refine closure_minimal (t:={f : Motion → ℂ | ‖f (g*u)‖ ≤ C}) ?_
      (isClosed_le (continuous_apply _).norm continuous_const) hf
    exact fun _ h => (hc _ h u hu).1
  intro a ha
  refine closure_minimal (t:={f : Motion → ℂ | ‖f (g*u*a) - f (g*u)‖ ≤ C * dist a 1}) ?_
    (isClosed_le (show Continuous (fun f : Motion → ℂ => ‖f (g*u*a) - f (g*u)‖) by fun_prop) continuous_const) hf
  exact fun _ h => (hc _ h u hu).2 a ha

lemma Controlled.shrink {g : Motion} {r C t M : ℝ} (h : Controlled g r (M*C) F)
    (ht : 0 ≤ t) (hm : t*M ≤ 1) (hc : 0 ≤ C) : Controlled g r C (t • F) := by
  intro u hu
  obtain ⟨h₀,h₁⟩ := h u hu
  have he := mul_le_of_le_one_left hc hm
  rw [mul_assoc] at he
  constructor
  · rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left h₀ ht).trans he
  intro a ha
  rw [Pi.smul_apply,Pi.smul_apply,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  apply (mul_le_mul_of_nonneg_left (h₁ a ha) ht).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right he dist_nonneg

theorem panel_tame {ht : Covers χ f T} (h : F ∈ (panel φ w ht).body) : Tame F := by
  intro γ r hr
  obtain ⟨C,hC,H⟩ := envelope φ w ht γ r hr
  refine ⟨C,hC,fun j => Controlled.limit ?_ h⟩
  rintro _ ⟨D,t,ht',hc,rfl⟩
  exact (H D j).shrink ht' hc (mul_nonneg hC (growth_pos _).le)

theorem panel_auto {ht : Covers χ f T} (h : F ∈ (panel φ w ht).body) :
    Automorphic χ F := by
  intro δ g
  refine closure_minimal (t:={a : Motion → ℂ | a (turn δ * g) = hue χ δ * a g})
    (s:=(panel φ w ht).range) ?_
    (isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))) h
  rintro _ ⟨D,t,_,_,rfl⟩
  change t • average φ f w D (turn δ * g) = hue χ δ * (t • average φ f w D g)
  rw [average_char,Complex.real_smul,Complex.real_smul,mul_left_comm]

lemma Tame.continuous (h : Tame F) : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  obtain ⟨r,hr⟩ := exists_nat_gt (size g)
  obtain ⟨C,_,hc⟩ := h 1 r (Nat.cast_pos.mp ((size_nonneg g).trans_lt hr))
  have hl := (hc 0 g hr.le).2
  rw [post_id,one_mul] at hl
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun x => dist (g⁻¹ * x) 1) (𝓝 g) (𝓝 0) := by
    simpa using ((continuous_const.mul continuous_id).dist continuous_const
      (f:=fun x : Motion => g⁻¹ * x) (g:=fun _ => 1)).tendsto g
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (by simpa only [mul_zero] using ht.const_mul (C * growth 0))
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with x hx
  simpa [dist_eq_norm] using hl (g⁻¹*x) hx.le

end MovingPlane.Hecke.Stage
end

/-! ### StageLabels -/

/-! Congruence labels and the cancellation of the lower-row multiplier. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}

def align (s t : ZMod N) (γ δ : SL(2,ℤ)) :=
  ∀ j, s * γ 1 j = t * δ 1 j

lemma align_left {s t : ZMod N} {γ δ : SL(2,ℤ)} (h : align s t γ δ) (ε : SL(2,ℤ)) :
    align s t (γ*ε) (δ*ε) := by
  intro j
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
    Int.cast_add,Int.cast_mul,mul_add,←mul_assoc,h 0,h 1]

lemma Automorphic.align_value (hm : Automorphic χ F)
    {s t : ZMod N} {γ δ : SL(2,ℤ)} (hs : IsUnit s) (h : align s t γ δ) (g : Motion) :
    χ s * F (deck γ * g) = χ t * F (deck δ * g) := by
  have e := align_left h δ⁻¹
  rw [mul_inv_cancel] at e
  have e₀ := e 0
  have e₁ := e 1
  simp only [Matrix.SpecialLinearGroup.coe_one,Matrix.one_apply,Fin.isValue,one_ne_zero,
    ↓reduceIte,Int.cast_zero,Int.cast_one,mul_zero,mul_one] at e₀ e₁
  let ε : Gamma0 N := ⟨γ*δ⁻¹,Gamma0_mem.mpr (hs.mul_right_inj.mp (e₀.trans (mul_zero _).symm))⟩
  have he : turn ε * (deck δ * g) = deck γ * g := by
    simp only [turn,ε,map_mul,map_inv,mul_assoc,inv_mul_cancel_left]
  rw [←he,hm,hue_eq,←mul_assoc,←map_mul]
  exact congrArg (fun x => χ x * F (deck δ * g)) e₁

lemma Automorphic.same_row (hm : Automorphic χ F) {γ δ : SL(2,ℤ)}
    (he : ∀ j, (γ 1 j : ZMod N) = δ 1 j) (g : Motion) :
    F (deck γ * g) = F (deck δ * g) := by
  have h : align (1:ZMod N) 1 γ δ := fun j => by rw [he]
  simpa only [map_one,one_mul] using hm.align_value isUnit_one h g

def rowLabel (N : ℕ) (γ : SL(2,ℤ)) : Fin 2 → ZMod N := fun j => γ 1 j

abbrev Labels (N : ℕ) := ↥(Set.range (rowLabel N))

def label (N : ℕ) (γ : SL(2,ℤ)) : Labels N := ⟨_,γ,rfl⟩
def rep (c : Labels N) := c.property.choose
lemma rep_label (N : ℕ) [NeZero N] (γ : SL(2,ℤ)) :
    rowLabel N (rep (label N γ)) = rowLabel N γ := (label N γ).property.choose_spec

instance labels_ne : Nonempty (Labels N) := ⟨label N 1⟩

lemma Automorphic.rep_value (hm : Automorphic χ F) (γ : SL(2,ℤ)) (g : Motion) :
    F (deck (rep (label N γ)) * g) = F (deck γ * g) :=
  hm.same_row (congrFun (rep_label N γ)) g

def slide (m : ℤ) : SL(2,ℤ) := ⟨!![1,m;0,1],by simp⟩

lemma deck_slide (m : ℤ) : deck (slide m) = up m := by
  apply Motion.ext <;> simp [slide,deck,unpack,up]

lemma Automorphic.period (hm : Automorphic χ F) (γ : SL(2,ℤ)) (g : Motion) :
    Function.Periodic (fun x => F (deck γ * (up x * g))) (N:ℝ) := by
  intro x
  have he (j) : ((γ*slide N) 1 j : ZMod N) = γ 1 j := by
    change ((γ * slide N).val 1 j : ZMod N) = _
    rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases j <;> simp [slide]
  have h := hm.same_row he (up x * g)
  rw [map_mul,deck_slide,Int.cast_natCast,mul_assoc,←mul_assoc (up _),up_mul,add_comm] at h
  exact h

end MovingPlane.Hecke.Stage
end

/-! ### StageWide -/

/-! Reindex the branches at any cusp using representatives with upper-right entry divisible by the width. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}

def wideRep (N : ℕ) (y : Option (ZMod p)) : IMat :=
  y.elim !![p,0;0,1] fun b => !![1, (N:ℤ)*b.val;0,p]

lemma wide_det (N : ℕ) (y : Option (ZMod p)) : (wideRep N y).det = p := by
  cases y <;> simp [wideRep]

lemma wide_class (N : ℕ) (y : Option (ZMod p)) :
    ∃ ε : SL(2,ℤ), wideRep N y = ε.val * coset (y.map ((N:ZMod p) * ·)) := by
  cases y with
  | none => exact ⟨1,by simp [coset,wideRep]⟩
  | some b =>
    obtain ⟨k,hk⟩ : (p:ℤ) ∣ (N:ℤ)*b.val - ((N:ZMod p)*b).val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
    refine ⟨slide k,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [slide,wideRep,coset,Matrix.mul_apply,Fin.sum_univ_two]
    simp at hk
    linarith

lemma wide_unique (hp : ¬p ∣ N) {y z : Option (ZMod p)} {γ δ : SL(2,ℤ)}
    (e : γ.val * wideRep N y = δ.val * wideRep N z) : y = z := by
  obtain ⟨u,hu⟩ := wide_class N y
  obtain ⟨v,hv⟩ := wide_class N z
  rw [hu,hv,←mul_assoc,←mul_assoc,←Matrix.SpecialLinearGroup.coe_mul,
    ←Matrix.SpecialLinearGroup.coe_mul] at e
  have ht := (unique_pair e).1
  have hn : (N:ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr hp
  cases y <;> cases z <;> simp [hn] at ht ⊢
  exact ht

lemma wide_branch (N : ℕ) (γ : SL(2,ℤ)) (y : Option (ZMod p)) :
    ∃ (x : Option (ZMod p)) (δ : SL(2,ℤ)), coset x * γ.val = δ.val * wideRep N y := by
  obtain ⟨x,δ,h⟩ := factor_prime (p:=p) (wideRep N y * γ⁻¹.val)
    (by rw [Matrix.det_mul,γ⁻¹.property,mul_one,wide_det])
  refine ⟨x,δ⁻¹,?_⟩
  have e := congrArg (· * γ.val) h
  rw [mul_assoc,←Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one,mul_one,mul_assoc] at e
  rw [e,←mul_assoc,←Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one,one_mul]

lemma branch_perm (hp : ¬p ∣ N) (γ : SL(2,ℤ)) :
    ∃ (σ : Equiv.Perm (Option (ZMod p))) (δ : Option (ZMod p) → SL(2,ℤ)), ∀ y,
      coset (σ y) * γ.val = (δ y).val * wideRep N y := by
  choose x δ h using wide_branch (p:=p) N γ
  have hi : Function.Injective x := by
    intro y z e
    apply wide_unique hp (γ:=δ y) (δ:=δ z)
    rw [←h,←h,e]
  exact ⟨Equiv.ofBijective x ((Finite.injective_iff_bijective).mp hi),δ,h⟩

end MovingPlane.Hecke.Stage
end

/-! ### StageRewrite -/

/-! Weighted left translates under a change of cusp and their real normalization. -/

noncomputable section
namespace MovingPlane.Hecke.Stage
open Finset Filter
open scoped Classical ComplexConjugate Topology

open MeasureTheory Motion
open scoped MatrixGroups
open CongruenceSubgroup
variable {N : ℕ}
variable [NeZero N] {χ : DirichletCharacter ℂ N} {F : Motion → ℂ}
variable {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ}

variable {γ δ : SL(2,ℤ)} {x y : Option (ZMod p)}
lemma line_eq (e : coset x * γ.val = δ.val * wideRep N y) (j : Fin 2) :
    (coset x 0 0 : ZMod N) * δ 1 j * wideRep N y j j = (p:ZMod N) * γ 1 j := by
  have he : ((coset x * γ.val) 1 j : ZMod N) = ((δ.val * wideRep N y) 1 j : ZMod N) :=
    congrArg (fun B : IMat => (B 1 j : ZMod N)) e
  have h₁ : coset x 1 0 = 0 := by cases x <;> simp [coset]
  have h₂ : (coset x 0 0 : ZMod N) * coset x 1 1 = p := by cases x <;> simp [coset]
  have h₃ : ((δ.val * wideRep N y) 1 j : ZMod N) =
      (δ 1 j : ZMod N) * wideRep N y j j := by
    fin_cases j <;> cases y <;> simp [Matrix.mul_apply,Fin.sum_univ_two,wideRep]
  rw [h₃,Matrix.mul_apply,Fin.sum_univ_two,h₁,zero_mul,zero_add,Int.cast_mul] at he
  rw [mul_assoc,←he,←mul_assoc,h₂]

lemma same_small (hp : ¬p ∣ N) {b c : ZMod p} {z : Option (ZMod p)} {ε : SL(2,ℤ)}
    (e : coset x * γ.val = δ.val * wideRep N (some b))
    (h : coset z * γ.val = ε.val * wideRep N (some c)) :
    align (coset x 0 0 : ZMod N) (coset z 0 0) δ ε := by
  intro j
  have he := (line_eq e j).trans (line_eq h j).symm
  have hu : IsUnit (p:ZMod N) :=
    (ZMod.isUnit_iff_coprime p N).mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)
  fin_cases j
  · simpa [wideRep] using he
  exact hu.mul_left_inj.mp (by simpa [wideRep] using he)

lemma same_good (hp : (p:ZMod N) = 1) (e : coset x * γ.val = δ.val * wideRep N y) :
    align (coset x 0 0 : ZMod N) 1 δ γ := by
  intro j
  have he : (wideRep N y j j : ZMod N) = 1 := by
    fin_cases j <;> cases y <;> simp [wideRep,hp]
  simpa only [he,hp,mul_one] using line_eq e j

def unitMatrix (M : IMat) (h : M.det = p) : Motion :=
  ⟨(M 0 0:ℝ)/rad p,(M 0 1:ℝ)/rad p,(M 1 0:ℝ)/rad p,(M 1 1:ℝ)/rad p,by
    rw [div_mul_div_comm,div_mul_div_comm,←sub_div,div_eq_iff (mul_pos (rad_pos p) (rad_pos p)).ne',
      one_mul,←sq,rad_sq]
    exact_mod_cast (Matrix.det_fin_two M).symm.trans h⟩

lemma factor_motion (e : coset x * γ.val = δ.val * wideRep N y) :
    arm x * deck γ = deck δ * unitMatrix (wideRep N y) (wide_det N y) := by
  have h (a b : Fin 2) : (((coset x * γ.val) a b : ℤ) : ℝ) / rad p =
      (((δ.val * wideRep N y) a b : ℤ) : ℝ) / rad p := by rw [e]
  apply Motion.ext
  · simpa [deck,unpack,arm,unitMatrix,mul_a,Matrix.mul_apply,Fin.sum_univ_two, add_div,mul_div_assoc,div_mul_eq_mul_div] using h 0 0
  · simpa [deck,unpack,arm,unitMatrix,mul_b,Matrix.mul_apply,Fin.sum_univ_two, add_div,mul_div_assoc,div_mul_eq_mul_div] using h 0 1
  · simpa [deck,unpack,arm,unitMatrix,mul_c,Matrix.mul_apply,Fin.sum_univ_two, add_div,mul_div_assoc,div_mul_eq_mul_div] using h 1 0
  · simpa [deck,unpack,arm,unitMatrix,mul_d,Matrix.mul_apply,Fin.sum_univ_two, add_div,mul_div_assoc,div_mul_eq_mul_div] using h 1 1

lemma wide_high (N p : ℕ) [Fact p.Prime] :
    unitMatrix (wideRep N (none : Option (ZMod p))) (wide_det ..) =
      (stretch (rad p) (rad_pos p))⁻¹ := arm_none p

lemma wide_low (N : ℕ) (b : ZMod p) :
    unitMatrix (wideRep N (some b)) (wide_det ..) =
      stretch (rad p) (rad_pos p) * up ((N:ℝ)*b.val) := by
  have hr := rad_pos p
  apply Motion.ext <;> simp [wideRep,unitMatrix,up,stretch,mul_a,mul_b,mul_c,mul_d]
  · ring
  exact (div_eq_iff hr.ne').mpr (by rw [←sq,rad_sq])

end MovingPlane.Hecke.Stage
end
