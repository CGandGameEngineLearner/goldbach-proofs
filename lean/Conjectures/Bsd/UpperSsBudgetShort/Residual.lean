import Mathlib
import Conjectures.Bsd.ClosureDotPort02.AssemblyPicture

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
SPDX-License-Identifier: Apache-2.0
Assembly/Integrate and Assembly/Residual, with ordinary tactics.
-/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology
open Conjectures.Bsd.SeedTests.Window MeasureTheory

namespace Cell

variable (C : Cell) (S : Scene) (t : ℝ)

theorem stitch (F : ℝ → ℝ) (f : Strip → ℝ → ℝ)
    (hc : ∀ q, Continuous (f q))
    (h : ∀ u, Set.EqOn (f (C.strip S t u)) F (C.strip S t u).band) :
    ∑ u, (∫ x in (C.strip S t u).band, f (C.strip S t u) x) =
      ∫ z in band, F (t+C.x+z) := by
  have hb : C.box t = ⋃ u, (C.strip S t u).band :=
    Set.ext fun _ => by
      rw [Set.mem_iUnion]
      exact ⟨C.strip_cover S t,fun ⟨_,h⟩ => C.strip_sub S t _ h⟩
  have he : ∫ z in band, F (t+C.x+z) = ∫ x in C.box t, F x := by
    rw [band,← intervalIntegral.integral_of_le width_pos.le,
      intervalIntegral.integral_comp_add_left,add_zero,
      intervalIntegral.integral_of_le (by linarith [width_pos])]
    rfl
  rw [he,hb,integral_iUnion_fintype (s := fun u => (C.strip S t u).band) (fun _ => measurableSet_Ioc)]
  · exact Finset.sum_congr rfl fun u _ => setIntegral_congr_fun measurableSet_Ioc (h u)
  · exact fun u v hv => Set.disjoint_left.mpr fun _ hu h => hv (C.strip_sep _ _ _ _ hu h)
  · exact fun u => (hc _).integrableOn_Ioc.congr_fun (h u) measurableSet_Ioc

theorem mass_mean (P : Palette) (a : Style) :
    ∫ x in band, P.f (P.atStyle x a).1 = width := by
  let f (x : ℝ) := P.f (P.atStyle x a).1
  have hm : Measurable f := P.meas_f.comp (P.measurable_wrap.comp (measurable_id.add_const a.1))
  have hi (b c) : IntervalIntegrable f volume b c := by
    rw [intervalIntegrable_iff, Set.uIoc]
    exact intable_c hm.aestronglyMeasurable 2 (fun x => by
      show |P.f (P.atStyle x a).1| ≤ 2
      rw [abs_of_pos (P.f_pos _)]; exact P.f_le _)
  have h : Function.Periodic f P.period := by
    intro x
    show P.f (P.wrap (x + P.period + a.1)) = P.f (P.wrap (x + a.1))
    unfold Palette.wrap
    rw [add_right_comm,toIocMod_add_right]
  have h₁ : ∫ x, f x ∂P.unif = 1 := by
    have r := P.int_rotate a.1 P.f
    rw [P.int_f] at r
    rw [← r]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show P.f (P.wrap (x + a.1)) = P.f (P.wrap (a.1 + x))
    rw [add_comm]
  rw [P.int_unif] at h₁
  have h₂ : ∫ x in (0:ℝ)..P.period, f x = P.period := by
    have hp := P.period_pos
    rw [inv_mul_eq_iff_eq_mul₀ hp.ne', mul_one] at h₁
    exact h₁
  have h₃ := h.intervalIntegral_add_zsmul_eq (P.n : ℤ) 0 hi
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at h₃
  rw [h₂, Tile.nper, intervalIntegral.integral_of_le width_pos.le] at h₃
  exact h₃

theorem mass :
    ∑ u, (C.strip S t u).mass = C.m * width := by
  unfold Strip.mass
  rw [stitch _ _ _ (fun x => C.m * S.P.f (S.P.atStyle (x-(t+C.x)) C.a).1) Strip.f]
  · simp [integral_const_mul,mass_mean]
  · intro; unfold Strip.f; fun_prop
  · exact fun _ _ hx => (C.profiles _ _ _ hx).1

/-- Unit cell moment profile (no weight or position exponential). -/
def factor (h : ℝ) := S.P.moment S.X C.a (fun z => exp (h*z))

def moment (h : ℝ) := C.m * exp (h*C.x) * C.factor S h

theorem moment_total (h : ℝ) :
    ∑ u, (C.strip S t u).moment h = exp (h*t) * C.moment S h := by
  unfold Strip.moment
  rw [C.stitch S t
    (fun x => C.m * S.P.fb S.X (S.P.atStyle (x-(t+C.x)) C.a) * exp (h*x))
    (fun q x => q.f x * q.bankAt x * exp (h*x))]
  · rw [moment,factor, Palette.moment,← integral_const_mul,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z _
    dsimp
    rw [add_sub_cancel_left,mul_add,mul_add,exp_add,exp_add]
    ring
  · intro; unfold Strip.f Strip.bankAt; fun_prop
  · intro u x hx
    obtain ⟨hf,hb,_⟩ := C.profiles S t u hx
    dsimp
    rw [hf,hb,Palette.fb]
    ring

theorem factor_nonneg (h : ℝ) : 0 ≤ C.factor S h :=
  integral_nonneg fun _ =>
    mul_nonneg (mul_nonneg (Palette.f_pos _ _).le (Palette.b_nonneg ..)) (exp_pos _).le

theorem factor_le {h : ℝ} (hh : h ≤ 1) : C.factor S h ≤ bank S.X := by
  have hp := bank_nonneg S.X
  rw [factor,Palette.moment,band]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_setIntegral_le_of_norm_le_const
    (C:=8 * bank S.X) measure_Ioc_lt_top ?_)
  · rw [Real.volume_real_Ioc_of_le width_pos.le]
    unfold width
    linarith
  · rintro z ⟨hz,hz'⟩
    generalize S.P.atStyle z C.a = a
    have hz2 : h*z ≤ width := by
      have := mul_le_mul_of_nonneg_right hh hz.le
      linarith
    have he : exp (h*z) ≤ 2 := exp_two hz2
    have hf1 := S.P.f_le a.1
    have hf0 := S.P.f_pos a.1
    have hb1 := S.P.abs_b S.X a
    have hb0 := S.P.b_nonneg S.X a
    have he0 := exp_pos (h*z)
    rw [abs_of_nonneg hb0] at hb1
    rw [Real.norm_eq_abs, Palette.fb,
      abs_of_nonneg (mul_nonneg (mul_nonneg hf0.le hb0) he0.le)]
    have k := mul_le_mul (mul_le_mul hf1 hb1 hb0 (by norm_num)) he he0.le
      (by linarith : (0:ℝ) ≤ 2 * (bank S.X * 2))
    linarith

theorem echo_left (e : Return) :
    (C.echo e).moment S (-1/2) = C.moment S (-1/2) := by
  simp only [moment,factor,echo]
  rw [mul_assoc C.m, ← exp_add,
      show -e.gap/2 + -1/2*(C.x-e.gap) = -1/2*C.x by ring]

theorem echo_right (e : Return) :
    (C.echo e).moment S (1/2) = exp (-e.gap) * C.moment S (1/2) := by
  simp only [moment,factor,echo]
  rw [mul_assoc C.m,← exp_add,
      show -e.gap/2 + 1/2*(C.x-e.gap) = -e.gap + 1/2*C.x by ring, exp_add]
  ring

theorem charge (D : Cell) :
    C.m * D.m * S.P.charge S.X (D.x-C.x) (C.a,D.a) =
      C.moment S (-1/2) * D.moment S (1/2) + D.moment S (-1/2) * C.moment S (1/2) := by
  simp only [Palette.charge,moment,factor]
  rw [show (D.x-C.x)/2 = -1/2*C.x+1/2*D.x by ring,
      show -(D.x-C.x)/2 = -1/2*D.x+1/2*C.x by ring, exp_add,exp_add,
      show (fun z : ℝ => exp (-z/2)) = (fun z => exp (-1/2*z)) by ext; congr 1; ring,
      show (fun z : ℝ => exp (z/2)) = (fun z => exp (1/2*z)) by ext; congr 1; ring]
  ring

variable (D : Cell)

theorem mem_stripe (q : PPIdx) (x : ℝ) :
    x ∈ stripe C.x D.x q t ↔ x ∈ C.box t ∧ x+shift q ∈ D.box t := by
  simp only [stripe,box,Set.mem_Ioc]
  have a1 := le_max_left C.x (D.x - shift q)
  have a2 := le_max_right C.x (D.x - shift q)
  have b1 := min_le_left C.x (D.x - shift q)
  have b2 := min_le_right C.x (D.x - shift q)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨?_, ?_⟩
    · have : max C.x (D.x - shift q) < x - t := max_lt (by linarith) (by linarith)
      linarith
    · have : x - t - width ≤ min C.x (D.x - shift q) := le_min (by linarith) (by linarith)
      linarith

variable (d : Recipe) (hd : d.η = jitter S.X)
  {A : Set Nat.Primes} {θ : Nat.Primes → ℝ} (R : Tracks A θ) (χ : Color)
include hd

theorem reward (q : PPIdx) (hq : q.1 ∈ A) :
    ∑ uv : C.Tiles S × D.Tiles S,
      (C.strip S t uv.1).reward (D.strip S t uv.2) d R χ q =
    C.m * D.m *
      (weight q * S.P.reward S.X R χ q C.x D.x (C.σ*D.σ) t (C.a,D.a)) := by
  let h := C.σ * D.σ * hue χ q
  let F (z : RailPoint) :=
    S.P.payoff S.X h
      (S.P.atStyle (z.1-(t+C.x)) C.a, S.P.atStyle (z.1+shift q-(t+D.x)) D.a)
      z.2.1 (rot (ppAngle θ q) z.2).1
  let b := stripe C.x D.x q t
  let M (uv : C.Tiles S × D.Tiles S) : Set RailPoint :=
    Prod.fst ⁻¹' (C.strip S t uv.1).meet (D.strip S t uv.2) q
  have hb (uv) : M uv ⊆ Prod.fst ⁻¹' b :=
    fun _ ⟨hl,hr⟩ => (mem_stripe ..).mpr ⟨C.strip_sub _ _ _ hl,D.strip_sub _ _ _ hr⟩
  have cover : Prod.fst ⁻¹' b = ⋃ uv, M uv := Set.ext fun z => by
    rw [Set.mem_iUnion]
    refine ⟨fun hz => ?_,fun ⟨_,h⟩ => hb _ h⟩
    obtain ⟨hl,hr⟩ := (mem_stripe ..).mp hz
    obtain ⟨u,hu⟩ := C.strip_cover S t hl
    obtain ⟨v,hv⟩ := D.strip_cover S t hr
    exact ⟨(u,v),hu,hv⟩
  have hm (uv) : MeasurableSet (M uv) :=
    (measurableSet_Ioc.inter
      (measurableSet_Ioc.preimage (measurable_id.add_const _))).preimage measurable_fst
  have sep : Pairwise (Function.onFun Disjoint M) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨hi,hi'⟩ ⟨hj,hj'⟩
    exact hij (Prod.ext (C.strip_sep _ _ _ _ hi hj) (D.strip_sep _ _ _ _ hi' hj'))
  have hint : IntegrableOn F (Prod.fst ⁻¹' b) (R.rail q.1 hq).μ := by
    obtain ⟨B,hB⟩ := S.P.payoff_bdd S.X h
    change Integrable F ((R.rail q.1 hq).strip b)
    have : IsFiniteMeasure ((R.rail q.1 hq).strip b) := by
      unfold b stripe
      exact Rail.strip_finite _ measurableSet_Ioc measure_Ioc_lt_top.ne
    have hmF : Measurable F := by
      unfold F Palette.atStyle
      have := S.P.meas_payoff S.X h
      have := @measurable_rot
      have := S.P.measurable_wrap
      fun_prop
    exact intable_c hmF.aestronglyMeasurable B (fun _ => hB ..)
  unfold Strip.reward
  rw [← Finset.mul_sum, mul_left_comm (C.m * D.m), Palette.reward, Tracks.strip, dif_pos hq]
  apply congrArg (weight q * ·)
  change _ = _ * ∫ z in Prod.fst ⁻¹' b, F z ∂(R.rail q.1 hq).μ
  rw [cover,integral_iUnion_fintype hm sep (fun i => hint.mono_set (hb i)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro uv _
  rw [Tracks.strip,dif_pos hq,Rail.strip,← integral_const_mul]
  apply setIntegral_congr_fun (hm uv)
  rintro z ⟨hl,hr⟩
  obtain ⟨lf,lb,lc⟩ := C.profiles S t _ hl
  obtain ⟨rf,rb,rc⟩ := D.profiles S t _ hr
  simp only [F, Strip.pay,Palette.payoff,Palette.ff,lf,lb,lc,rf,rb,rc,hd,jitWeight]
  rw [show (C.strip S t uv.1).σ * (D.strip S t uv.2).σ * hue χ q = h from rfl,
      ← mul_assoc (C.m * D.m)]
  congr 1
  ring

end Cell

namespace Picture

variable {I : Type} [Fintype I] {A : Set Nat.Primes} (P : Picture I A)

def M := ∑ i, (P.C i).m
def Q := ∑ i, (P.C i).m ^ 2
def z := exp (-P.e.gap)
def L (i : I) := (P.C i).moment P.S (-1/2)
def H (i : I) := (P.C i).moment P.S (1/2)

def area := (∑ i, P.L i) * (∑ i, P.H i)
def stake := ∑ i, P.L i * P.H i

theorem sum_slot (f : Strip → ℝ) :
    ∑ j, f (P.plan.slot j) =
    ∑ i, ((∑ u, f ((P.C i).strip P.S P.t u)) +
           ∑ u, f (((P.C i).echo P.e).strip P.S P.t u)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Fintype.sum_bool,add_comm]
  rfl

theorem mass : P.plan.mass = (1 + exp (-P.e.gap/2)) * P.M * width := by
  rw [Layout.mass,P.sum_slot Strip.mass,M,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Cell.mass,Cell.mass]
  simp only [Cell.echo]
  ring

theorem cover : P.plan.cover = 2 * (1+P.z) * P.area := by
  have left : P.plan.moment (-1/2) = exp (-1/2*P.t) * (2 * ∑ i, P.L i) := by
    rw [Layout.moment,P.sum_slot (fun q => q.moment (-1/2)),Finset.mul_sum  _ _ (2:ℝ),
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Cell.moment_total,Cell.moment_total,Cell.echo_left,L]
    ring
  have right : P.plan.moment (1/2) = exp (1/2*P.t) * ((1+P.z) * ∑ i, P.H i) := by
    rw [Layout.moment,P.sum_slot (fun q => q.moment (1/2)),Finset.mul_sum _ _ (1+P.z),Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Cell.moment_total,Cell.moment_total,Cell.echo_right,H,z]
    ring
  rw [Layout.cover,left,right,mul_mul_mul_comm (exp _) _ (exp _),← exp_add,
      show -1/2*P.t+1/2*P.t=0 by ring,exp_zero,area]
  ring

open Classical

variable {θ : Nat.Primes → ℝ} (R : Tracks A θ) (χ : Color)

def cellFee (F G : Cell) :=
  F.m * G.m *
    P.S.P.cellScore P.S.X R χ F.x G.x (F.σ*G.σ) P.t (F.a,G.a) +
    (F.moment P.S (-1/2)*G.moment P.S (1/2) + G.moment P.S (-1/2)*F.moment P.S (1/2))

def bill (i j : I) :=
  ∑ h : Bool, if P.On i j h then P.cellFee R χ (P.layer i h) (P.C j) else 0

theorem reward :
    P.plan.reward R χ = ∑ i, ∑ j, P.bill R χ i j := by
  rw [Layout.reward,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sigma,bill]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type]
  let F := P.layer i h
  let G := P.C j
  let arcPay (p : PPIdx) :=
    F.m * G.m *
      (weight p * P.S.P.reward P.S.X R χ p F.x G.x (F.σ * G.σ) P.t (F.a,G.a))
  refine Eq.trans (b := ∑ p ∈ P.arc i j h, arcPay p) ?_ ?_
  · rw [← Finset.sum_attach _ arcPay]
    refine Finset.sum_congr (by ext; simp) fun p _ => ?_
    exact Cell.reward F P.S P.t G P.d P.jitter_ok R χ p (P.arc_data p.property).2.1
  · unfold arc
    split
    · unfold arcPay F G
      rw [← Finset.mul_sum, cellFee, Palette.cellScore, ← Cell.charge]
      ring
    · simp

def pair (i j : I) :=
  (P.C i).m * (P.C j).m *
    P.S.P.sortedScore P.S.X R χ P.e.ζ P.e.gap
      (P.C i).x (P.C j).x ((P.C i).σ*(P.C j).σ) P.t ((P.C i).a,(P.C j).a)

omit [Fintype I] in
theorem pair_lt {i j} (h : (P.C i).x < (P.C j).x) :
    P.pair R χ i j =
      P.bill R χ i j + P.bill R χ j i - (2+P.z)*(P.L i*P.H j + P.L j*P.H i) := by
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ h
  rw [pair, Palette.sortedScore, if_pos h, Palette.echoScore, bill, bill]
  simp [-one_div, On, ne, ne.symm, h, not_lt_of_ge h.le, false_layer, true_layer,
    cellFee, Cell.echo_left, Cell.echo_right]
  simp only [Cell.echo, L,H,z]
  rw [show P.e.ζ * (P.C i).σ * (P.C j).σ = P.e.ζ * ((P.C i).σ * (P.C j).σ) by ring,
      show P.e.ζ * (P.C j).σ * (P.C i).σ = P.e.ζ * ((P.C i).σ * (P.C j).σ) by ring]
  ring

omit [Fintype I] in
theorem pair_eq (i j : I) :
    (if i=j then 0 else P.pair R χ i j) =
      P.bill R χ i j + P.bill R χ j i - (2+P.z)*(P.L i*P.H j + P.L j*P.H i)
        + (if i=j then 2*(2+P.z)*(P.L i*P.H i) else 0) := by
  by_cases hij : i = j
  · subst hij
    have hb : P.bill R χ i i = 0 := by
      unfold bill On
      simp
    rw [if_pos rfl, if_pos rfl, hb]
    ring
  · rw [if_neg hij, if_neg hij]
    have hne : (P.C i).x ≠ (P.C j).x := by
      intro he
      have := P.apart i j hij
      rw [he, sub_self, abs_zero] at this
      linarith
    rcases lt_or_gt_of_ne hne with h | h
    · rw [P.pair_lt _ _ h, add_zero]
    have e : P.pair R χ i j = P.pair R χ j i := by
      rw [pair,pair,Palette.sortedScore,Palette.sortedScore, if_neg (not_lt_of_gt h), if_pos h,
          mul_comm (P.C i).m, mul_comm (P.C i).σ]
      rfl
    rw [e, P.pair_lt _ _ h]
    ring

theorem residual :
    (∑ i, ∑ j, if i=j then 0 else P.pair R χ i j) / 2 =
      P.plan.reward R χ - P.plan.cover + P.z * P.area + (2+P.z) * P.stake := by
  have a1 : ∑ i, ∑ j, P.L i * P.H j = P.area := by rw [area, Finset.sum_mul_sum]
  have a2 : ∑ i, ∑ j, P.L j * P.H i = P.area := by rw [Finset.sum_comm, a1]
  have h1 : ∑ i, ∑ j, (2+P.z)*(P.L i*P.H j + P.L j*P.H i) = (2+P.z)*(2*P.area) := by
    calc _ = ∑ i, ∑ j, ((2+P.z)*(P.L i*P.H j) + (2+P.z)*(P.L j*P.H i)) := by simp only [mul_add]
      _ = (2+P.z) * (∑ i, ∑ j, P.L i*P.H j) + (2+P.z) * (∑ i, ∑ j, P.L j*P.H i) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by rw [a1, a2]; ring
  have h2 : ∑ i, ∑ j, (if i=j then 2*(2+P.z)*(P.L i*P.H i) else 0) = 2*(2+P.z)*P.stake := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, stake, Finset.mul_sum]
  have h : (∑ i, ∑ j, P.bill R χ j i) = ∑ i, ∑ j, P.bill R χ i j := Finset.sum_comm
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => P.pair_eq R χ i j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h, P.reward R χ, P.cover]
  ring

theorem M_nonneg : 0 ≤ P.M := Finset.sum_nonneg fun i _ => (P.C i).pos.le

theorem Q_nonneg : 0 ≤ P.Q := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype I] in
theorem z_bound : 0 ≤ P.z ∧ P.z ≤ 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith [P.e.large,logp_pos P.e.p])⟩

omit [Fintype I] in
theorem L_nonneg (i : I) : 0 ≤ P.L i :=
  mul_nonneg (mul_nonneg (P.C i).pos.le (exp_pos _).le) ((P.C i).factor_nonneg _ _)

omit [Fintype I] in
theorem H_nonneg (i : I) : 0 ≤ P.H i :=
  mul_nonneg (mul_nonneg (P.C i).pos.le (exp_pos _).le) ((P.C i).factor_nonneg _ _)

theorem stake_nonneg : 0 ≤ P.stake :=
  Finset.sum_nonneg fun i _ => mul_nonneg (P.L_nonneg i) (P.H_nonneg i)

theorem area_nonneg : 0 ≤ P.area :=
  mul_nonneg (Finset.sum_nonneg fun i _ => P.L_nonneg i) (Finset.sum_nonneg fun i _ => P.H_nonneg i)

omit [Fintype I] in
theorem cross (i j : I) :
    P.L i * P.H j ≤ bank P.S.X ^ 2 * exp (((P.C j).x-(P.C i).x)/2) *
      ((P.C i).m * (P.C j).m) := by
  unfold L H Cell.moment
  rw [show ((P.C j).x-(P.C i).x)/2 = -1/2*(P.C i).x + 1/2*(P.C j).x by ring,exp_add]
  refine le_trans (b := (P.C i).m * exp (-1/2*(P.C i).x) * bank P.S.X *
    ((P.C j).m * exp (1/2*(P.C j).x) * bank P.S.X)) ?_ (le_of_eq (by ring))
  have pi := (P.C i).pos
  have pj := (P.C j).pos
  have pb := bank_nonneg P.S.X
  have pf := (P.C j).factor_nonneg P.S (1/2)
  have pf' := (P.C i).factor_nonneg P.S (-1/2)
  have ei := exp_pos (-1/2*(P.C i).x)
  have ej := exp_pos (1/2*(P.C j).x)
  have f1 := (P.C i).factor_le P.S (show (-1/2:ℝ) ≤ 1 by norm_num)
  have f2 := (P.C j).factor_le P.S (show (1/2:ℝ) ≤ 1 by norm_num)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left f1 (by positivity)
  · exact mul_le_mul_of_nonneg_left f2 (by positivity)
  · positivity
  · positivity

theorem stake_le : P.stake ≤ bank P.S.X ^2 * P.Q := by
  rw [Q,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [sub_self,zero_div,exp_zero,mul_one,sq] using P.cross i i

theorem area_le : P.area ≤ bank P.S.X ^2 * exp (P.U/2) * P.M^2 := by
  rw [area,sq P.M,M, Finset.sum_mul_sum,Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (P.cross i j).trans ?_
  have pi := (P.C i).pos
  have pj := (P.C j).pos
  have hb := bank_nonneg P.S.X
  have hx : ((P.C j).x-(P.C i).x)/2 ≤ P.U/2 := by
    linarith [(P.inside i).1, (P.inside j).2]
  have := exp_le_exp.mpr hx
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem count : (Fintype.card I : ℝ) ≤ max P.U 0 + 1 := by
  let n := ⌊P.U⌋₊+1
  let f (i : I) : Fin n := ⟨⌊(P.C i).x⌋₊,Nat.lt_succ_of_le (Nat.floor_le_floor (P.inside i).2)⟩
  have hf : Function.Injective f := by
    intro i j he
    have h : ⌊(P.C i).x⌋₊ = ⌊(P.C j).x⌋₊ := congrArg Fin.val he
    by_contra hn
    have a1 := Nat.floor_le (P.inside i).1
    have a2 := Nat.lt_floor_add_one (P.C i).x
    have b1 := Nat.floor_le (P.inside j).1
    have b2 := Nat.lt_floor_add_one (P.C j).x
    rw [h] at a1 a2
    have := P.apart i j hn
    rcases lt_abs.mp this with h' | h' <;> linarith
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at h
  have h1 : (⌊P.U⌋₊ : ℝ) ≤ max P.U 0 :=
    le_trans (by exact_mod_cast Nat.floor_le_floor (le_max_left P.U 0)) (Nat.floor_le (le_max_right P.U 0))
  have h2 : (Fintype.card I : ℝ) ≤ ⌊P.U⌋₊ + 1 := by exact_mod_cast h
  linarith

end Picture
end OAI.NumberTheory.RankCircuits.Assembly
