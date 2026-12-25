import Conjectures.Bsd.ClosureShaAvBgKitsV1.D03
import Conjectures.Bsd.ClosureShaAvBgKitsV1.NnV1

/-!
Adelic analytic disc theorem and unconditional DiscKit (part 4/4).
-/
noncomputable section
namespace Conjectures.Bsd.ShaAvDiscV1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvSmoothV1
open Conjectures.Bsd.ShaAvNnV1
open MvPowerSeries

/-! ### OAI.NumberTheory.ShaAV.AV.Group -/

section
private lemma reg_add_left (X : AV) (x : X.pts) : X.toPV.Reg X.toPV (fun y => x + y) :=
  PVX.reg_add (PVX.reg_const X.toPV X.toPV x) (PVX.reg_id X.toPV)
private lemma reg_add_right (X : AV) (x : X.pts) : X.toPV.Reg X.toPV (fun y => y + x) :=
  PVX.reg_add (PVX.reg_id X.toPV) (PVX.reg_const X.toPV X.toPV x)
end

/-! ### OAI.NumberTheory.ShaAV.Disc.Reversion -/

/-!
# Effective reversion of multivariate series

Suppose the linear part is the identity. Bounds on the inverse are
propagated through the coefficient-stabilizing iteration defining the
formal inverse. In the nonarchimedean, unit-radius case there is no loss
of radius.
-/

section

namespace AW

open MvPowerSeries Filter

variable {ι : Type*} [Finite ι] (w : World)
  {f : ι → MvPowerSeries ι ℂ}

lemma gauss_revert (hf : Unipotent f) {r B s : ℝ}
    (hr : 0 < r) (hrB : r ≤ B)
    (hg : ∀ i, AW.Gauss w (fun _ => r) (f i) B)
    (hs : 0 < s) (hsmall : s ≤ r ^ 2 / (w.loss 8 * B)) (i : ι) :
    AW.Gauss w (fun _ => s) (revert f i) (w.loss 2 * s) := by
  have hs' : 0 < w.loss 2 * s := mul_pos (W.loss_pos w (by norm_num)) hs
  have hcut (j : ι) (d : ι →₀ ℕ) (hd : d.degree < 2) :
      coeff d (f j - X j) = 0 := by
    rw [map_sub]
    rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with h|h
    · rw [(Finsupp.degree_eq_zero_iff d).mp h, coeff_zero_eq_constantCoeff, hf.cc]
      simp
    · obtain ⟨k, rfl⟩ : d ∈ Set.range (fun a => Finsupp.single a 1) := by
        rw [Finsupp.range_single_one]
        exact h
      rw [hf.lin, sub_self]
  have hg' (j) : AW.Gauss w (fun _ => w.loss 2 * s) (f j - X j) s := by
    have ha : 0 < w.loss 2 * s / r := div_pos hs' hr
    have ha' : w.loss 2 * s / r ≤ 1 := by
      have hl2 : 0 < w.loss 2 := W.loss_pos w (by norm_num)
      have hl8 : 0 < w.loss 8 := W.loss_pos w (by norm_num)
      have h28 : w.loss 2 ≤ w.loss 8 := by cases w <;> simp [W.loss_inf, W.loss_fin]; norm_num
      have hB : 0 < B := lt_of_lt_of_le hr hrB
      rw [div_le_one hr]
      calc w.loss 2 * s ≤ w.loss 2 * (r ^ 2 / (w.loss 8 * B)) := mul_le_mul_of_nonneg_left hsmall hl2.le
        _ ≤ w.loss 8 * (r ^ 2 / (w.loss 8 * B)) := mul_le_mul_of_nonneg_right h28 (by positivity)
        _ = r * (r / B) := by field_simp
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left ((div_le_one hB).mpr hrB) hr.le
        _ = r := mul_one r
    have h := ((hg j).sub (AW.gauss_X w _ j)).shrink_pow 2 (hcut j) ha ha'
    simp only [div_mul_cancel₀ _ hr.ne'] at h
    have hl2 : 0 < w.loss 2 := W.loss_pos w (by norm_num)
    have hl8 : 0 < w.loss 8 := W.loss_pos w (by norm_num)
    have hB : 0 < B := lt_of_lt_of_le hr hrB
    have h28 : w.loss 2 ^ 3 ≤ w.loss 8 := by cases w <;> simp [W.loss_inf, W.loss_fin]; norm_num
    have hmax : max B r = B := max_eq_left hrB
    refine h.mono ?_
    rw [hmax]
    calc (w.loss 2 * s / r) ^ 2 * (w.loss 2 * B)
        = (w.loss 2 ^ 3 * s) * (s * B / r ^ 2) := by ring
      _ ≤ (w.loss 2 ^ 3 * s) * (r ^ 2 / (w.loss 8 * B) * B / r ^ 2) := by
          exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
      _ = (w.loss 2 ^ 3 / w.loss 8) * s := by field_simp
      _ ≤ 1 * s := mul_le_mul_of_nonneg_right ((div_le_one hl8).mpr h28) hs.le
      _ = s := one_mul s
  have hit (n : ℕ) : ∀ j, AW.Gauss w (fun _ => s) (revertIter f n j) (w.loss 2 * s) := by
    induction n with
    | zero =>
      intro j
      rw [revertIter]
      exact (AW.gauss_zero w _).mono hs'.le
    | succ n ih =>
      intro j
      rw [revertIter]
      have h := (hg' j).subst ih (fun _ => hs') (hf.cc_revertIter n)
      simpa only [max_self] using (AW.gauss_X w (fun _ => s) j).sub h
  apply AW.gauss_limit w (l := (atTop : Filter ℕ)) (Eventually.of_forall fun n => hit n i)
  intro d
  filter_upwards [eventually_ge_atTop d.degree] with n hn
  exact hf.coeff_revertIter hn i

end AW
end

/-! ### OAI.NumberTheory.ShaAV.Disc.Formal -/

/-!
# Formal expression for an arc

In the square system for the parameters, at an arc the equations take
the form
`Q(Δ(T)) = L(T)`,
where Δ is displacement in affine coordinates, and L is linear.
Thus Δ has an explicit expression in terms of the formal inverse of Q.
-/

section

open MvPowerSeries

namespace ParamsD

variable {X : AV}

section

variable (p : Params X) (x : X)

/-- Displacement series. -/
def disp (j : X.ι) : MvPowerSeries (Fin X.g) ℂ :=
  (p.arc x).aff X.den j - C (PVX.aff X.toPV x X.den j)

lemma arc_aff_eq (j : X.ι) :
    (p.arc x).aff X.den j = ParamsD.disp p x j + C (PVX.aff X.toPV x X.den j) := by
  rw [disp, sub_add_cancel]

lemma arc_aff_cc (j : X.ι) :
    constantCoeff ((p.arc x).aff X.den j) = PVX.aff X.toPV x X.den j := by
  rw [← Aug.res_series, Inf.aff, map_mul, Aug.res_inverse,
    Inf.reduce, Inf.reduce, p.arc_base, PVX.aff, div_eq_mul_inv]

lemma disp_cc (j : X.ι) : constantCoeff (ParamsD.disp p x j) = 0 := by
  simp [disp, arc_aff_cc]

end

namespace ParamSys

variable {p : Params X} {x : X} (s : Params.ParamSys p x)

def Q (j : X.ι) : MvPowerSeries X.ι ℂ := ↑(s.q j)

def L (j : X.ι) : MvPowerSeries (Fin X.g) ℂ :=
  ∑ a, C (s.A j a) * MvPowerSeries.X a

lemma unipotent_Q : Unipotent (ParamsD.ParamSys.Q s) where
  cc i := by
    have h := s.eval_zero i
    rw [MvPolynomial.eval_zero] at h
    exact h
  lin i j := by
    rw [Q, MvPolynomial.coeff_coe, s.coeff_linear, coeff_index_single_X]
    simp [eq_comm]

lemma L_cc (j : X.ι) : constantCoeff ((ParamsD.ParamSys.L s) j) = 0 := by simp [L]

lemma disp_eq [SmoothKit] (hx : p.Reg x) (j : X.ι) :
    ParamsD.disp p x j = subst (ParamsD.ParamSys.L s) (revert (ParamsD.ParamSys.Q s) j) := by
  have h (i : X.ι) : subst (ParamsD.disp p x) ((ParamsD.ParamSys.Q s) i) = (ParamsD.ParamSys.L s) i := by
    have he := s.eqn_inf i (p.arc x) (by rw [p.arc_base]; exact hx.1)
    rw [Q, subst_coe]
    unfold disp
    simpa [L, p.evalInf_arc hx, MvPowerSeries.algebraMap_apply] using he
  have hs := hasSubst_of_constantCoeff_zero (ParamsD.disp_cc p x)
  have z := subst_comp_subst_apply (ParamsD.ParamSys.unipotent_Q s).hasSubst hs (revert (ParamsD.ParamSys.Q s) j)
  rwa [(ParamsD.ParamSys.unipotent_Q s).subst_revert_right, subst_X hs, funext h] at z

end ParamSys
end ParamsD
end

/-! ### OAI.NumberTheory.ShaAV.Disc.Defs -/

/-!
# Coordinate discs

The implicit formal chart in every absolute value; also after translation.
This file gives the interface; the implementation yields an instance
of `DiscKit`.
-/

section




variable {X : AV}

namespace ParamsD

variable (p : Params X)

/-- Evaluation of the formal chart where it gives a point.
Only used within an open disc of validity. -/
def disc (w : World) (t : Fin X.g → ℂ) : X :=
  Classical.epsilon fun x =>
    X.coord x X.den ≠ 0 ∧
    ∀ j, PVX.aff X.toPV x X.den j = AW.sum w ((p.arc 0).coord j) t

/--
A radius of validity of the chart. On the polydisc of radius `r`, `disc`
is bi-Lipschitz, with inverse `p.eval`; and its image contains the open
`r ^ 2` chord-ball. The affine coordinates are analytic on the disc, with
series at each point given by the formal `arc` there.

The translated fields give uniform versions after translation by
an arbitrary point, under standardness and algebraicity assumptions.
-/
structure Disc (w : World) (r : ℝ) : Prop where
  pos : 0 < r
  le : r ≤ 1
  mat (a : Fin X.g) (j : X.ι) : w.v (p.mat a j) ≤ r⁻¹
  zero : ParamsD.disc p w 0 = 0
  reg {t : Fin X.g → ℂ} (ht : w.sup t < r) : p.Reg (ParamsD.disc p w t)
  eval {t : Fin X.g → ℂ} (ht : w.sup t < r) : p.eval (ParamsD.disc p w t) = t
  lip {s t : Fin X.g → ℂ} (hs : w.sup s < r) (ht : w.sup t < r) :
    X.chord w (ParamsD.disc p w s) (ParamsD.disc p w t) ≤ w.sup (s - t) / r
  antilip {s t : Fin X.g → ℂ} (hs : w.sup s < r) (ht : w.sup t < r) :
    w.sup (s - t) ≤ X.chord w (ParamsD.disc p w s) (ParamsD.disc p w t) / r
  surj {x} (hx : X.chord w x 0 < r ^ 2) : ∃ t, w.sup t < r ∧ ParamsD.disc p w t = x
  analytic (j) :
    AW.Analytic w (fun _ => r) (fun t => PVX.aff X.toPV (ParamsD.disc p w t) X.den j)
  aff_bound {t : Fin X.g → ℂ} (ht : w.sup t < r) (j) : w.v (PVX.aff X.toPV (ParamsD.disc p w t) X.den j) ≤ r⁻¹
  seriesAt {t : Fin X.g → ℂ} (ht : w.sup t < r) (j) :
    AW.seriesAt w (fun t' => PVX.aff X.toPV (ParamsD.disc p w t') X.den j) t =
      (p.arc (ParamsD.disc p w t)).aff X.den j
  gauss (j) :
    AW.Gauss w (fun _ => r) ((p.arc 0).coord j) r⁻¹
  act {w' : World} {g : AutC} (hg : X.Stable g)
      (hp : ∀ a j, g (p.mat a j) = p.mat a j)
      (hw : ∀ z, w'.v (g z) = w.v z) {t : Fin X.g → ℂ} (ht : w.sup t < r) :
    X.act g (ParamsD.disc p w t) = ParamsD.disc p w' (g ∘ t)
  tr_lip [X.Standard] [X.Algebraic] (x : X) {s t : Fin X.g → ℂ}
      (hs : w.sup s < r) (ht : w.sup t < r) :
    X.chord w (x + ParamsD.disc p w s) (x + ParamsD.disc p w t) ≤ w.sup (s - t) / r
  tr_antilip [X.Standard] [X.Algebraic] (x : X) {s t : Fin X.g → ℂ}
      (hs : w.sup s < r) (ht : w.sup t < r) :
    w.sup (s - t) ≤ X.chord w (x + ParamsD.disc p w s) (x + ParamsD.disc p w t) / r
  tr_surj [X.Standard] [X.Algebraic] {x y} (hy : X.chord w y x < r ^ 2) :
    ∃ t, w.sup t < r ∧ x + ParamsD.disc p w t = y
  tr_ne [X.Standard] [X.Algebraic] {x i} (hi : X.Peak w x i)
      {t : Fin X.g → ℂ} (ht : w.sup t < r) :
    X.coord (x + ParamsD.disc p w t) i ≠ 0
  tr_peak [X.Standard] [X.Algebraic] [Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v]
      {x i} (hi : X.Peak w x i) {t : Fin X.g → ℂ} (ht : w.sup t < r) :
    X.Peak w (x + ParamsD.disc p w t) i
  tr_analytic [X.Standard] [X.Algebraic] {x i} (hi : X.Peak w x i) (j) :
    AW.Analytic w (fun _ => r) (fun t => PVX.aff X.toPV (x + ParamsD.disc p w t) i j)
  tr_seriesAt_eval [X.Standard] [X.Algebraic] {x i} (hi : X.Peak w x i)
      {t : Fin X.g → ℂ} (ht : w.sup t < r) (j) :
    AW.seriesAt w (fun t' => PVX.aff X.toPV (x + ParamsD.disc p w t') i j) t =
      (p.arc (ParamsD.disc p w t)).eval (fun y => PVX.aff X.toPV (x + y) i j)
  tr_gauss_eval [X.Standard] [X.Algebraic] {x i} (hi : X.Peak w x i) (j) :
    AW.Gauss w (fun _ => r) ((p.arc 0).eval (fun y => PVX.aff X.toPV (x + y) i j)) (w.loss 2)
  tr_form_analytic [X.Standard] [X.Algebraic] {x i} (hi : X.Peak w x i)
      {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d) :
    AW.Analytic w (fun _ => r)
      (fun t => f (x + ParamsD.disc p w t) / X.coord (x + ParamsD.disc p w t) i ^ d)
  tr_form_seriesAt_eval [X.Standard] [X.Algebraic] {x i} (hi : X.Peak w x i)
      {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d) {t : Fin X.g → ℂ} (ht : w.sup t < r) :
    AW.seriesAt w (fun t' => f (x + ParamsD.disc p w t') / X.coord (x + ParamsD.disc p w t') i ^ d) t =
      (p.arc (ParamsD.disc p w t)).eval (fun y => f (x + y) / X.coord (x + y) i ^ d)

/-- An inverse radius; used when the data are algebraic. -/
def discSlack (p : Params X) : Slack :=
  letI : Nonempty Slack := ⟨Sl.one⟩
  Classical.epsilon fun C => ∀ w, ParamsD.Disc p w (C.toFun w)⁻¹

end ParamsD

class DiscKit : Prop where
  local_disc {X : AV} (p : Params X) (w : World) : ∃ r, ParamsD.Disc p w r
  global_disc {X : AV} [X.Algebraic] {p : Params X} (hp : p.Defined alg)
    (w : World) : ParamsD.Disc p w ((ParamsD.discSlack p).toFun w)⁻¹
  arc_gauss {X : AV} [X.Algebraic] {p : Params X} (hp : p.Defined alg)
    {x : X} (hx : X.Rat alg x) (h : p.Reg x) :
    ∃ C : Slack, ∀ (w : World) j, AW.Gauss w (fun _ => (C.toFun w)⁻¹) ((p.arc x).coord j) (C.toFun w)

end

/-! ### OAI.NumberTheory.ShaAV.Disc.Budget -/

/-!
# Disc constants

A budget at one world collects bounds on finitely many coefficients and
archimedean losses. Budgets always exist. If the data is algebraic they
can moreover be taken to form an adelic slack.
-/

section


open Filter

namespace ParamsD

variable {X : AV} {p : Params X} {x : X}

/-- Budget at one world. -/
structure Budget (s : Params.ParamSys p x) (w : World) (C : ℝ) : Prop where
  reg : p.Reg x
  one : 1 ≤ C
  eight : w.loss 8 ≤ C
  g : w.loss (Fintype.card (Fin X.g)) ≤ C
  card : w.loss (Fintype.card X.ι) ≤ C
  mat : ∀ a j, w.v (p.mat a j) ≤ C
  aff : ∀ j, w.v (PVX.aff X.toPV x X.den j) ≤ C
  den : w.v (X.coord x X.den) ≤ C
  A : ∀ j a, w.v (s.A j a) ≤ C
  q : ∀ j d, w.v ((s.q j).coeff d) ≤ C
  qcard : ∀ j, w.loss (s.q j).support.card ≤ C
  slack : X.slack.toFun w ≤ C
  card_add : ∀ i j, w.loss (X.addPoly i j).support.card ≤ C

private theorem eventually_budget
    {s : Params.ParamSys p x} (hr : p.Reg x) {F : Amb} (hp : p.Defined F) (hx : X.Rat F x)
    (hA : ∀ j a, s.A j a ∈ F) (hq : ∀ j d, (s.q j).coeff d ∈ F)
    {I J : Type*} (W : I → World) (C : J → I → ℝ) (l : Filter J)
    (hs : ∀ c : Slack, ∀ᶠ k in l, ∀ i, c.toFun (W i) ≤ C k i)
    (hv : ∀ z ∈ F, ∀ᶠ k in l, ∀ i, (W i).v z ≤ C k i) :
    ∀ᶠ k in l, ∀ i, Budget s (W i) (C k i) := by
  have hl (r : ℝ) : ∀ᶠ k in l, ∀ i, (W i).loss r ≤ C k i :=
    (hs (Sl.arch r)).mono fun k h i => (Sl.loss_le_arch _ _).trans (h i)
  have hqcard := eventually_all.mpr fun j => hl (s.q j).support.card
  have hadd := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    hl (X.addPoly i j).support.card
  have hmat := eventually_all.mpr fun a => eventually_all.mpr fun j => hv _ (hp a j)
  have ha := eventually_all.mpr fun j => hv (PVX.aff X.toPV x X.den j) (F.div_mem (hx j) (hx _))
  have hA' := eventually_all.mpr fun j => eventually_all.mpr fun a => hv _ (hA j a)
  have hq' := eventually_all.mpr fun j =>
    eventually_all.mpr fun d : (s.q j).support => hv _ (hq j d)
  filter_upwards [hl 8, hl (Fintype.card (Fin X.g)), hl (Fintype.card X.ι),
      hmat, ha, hv _ (hx X.den), hA', hq', hqcard, hs X.slack, hadd] with
    k h8 hg hc hm ha hd hA hq hqc hsl had i
  have hone := (Sl.one_le X.slack _).trans (hsl i)
  refine ⟨hr, hone, h8 i, hg i, hc i, fun a j => hm a j i, fun j => ha j i, hd i,
    fun j a => hA j a i, ?_, fun j => hqc j i, hsl i, fun j j' => had j j' i⟩
  intro j d
  by_cases h : (s.q j).coeff d = 0
  · rw [h, map_zero]
    exact zero_le_one.trans hone
  exact hq j ⟨d, MvPolynomial.mem_support_iff.mpr h⟩ i

theorem exists_budget (s : Params.ParamSys p x) (hr : p.Reg x) (w : World) :
    ∃ C, Budget s w C := by
  obtain ⟨C, hC⟩ := (eventually_budget (s := s) hr (F := ⊤) (fun _ _ => trivial)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ : Unit => w) (fun k _ => k) atTop
    (fun c => (eventually_ge_atTop (c.toFun w)).mono fun _ h _ => h)
    (fun z _ => (eventually_ge_atTop (w.v z)).mono fun _ h _ => h)).exists
  exact ⟨C, hC ()⟩

theorem exists_adelic_budget
    {s : Params.ParamSys p x} (hr : p.Reg x) (hp : p.Defined alg) (hx : X.Rat alg x)
    (hA : ∀ j a, s.A j a ∈ alg) (hq : ∀ j d, (s.q j).coeff d ∈ alg) :
    ∃ C : Slack, ∀ w, Budget s w (C.toFun w) := by
  letI : Preorder Slack := Preorder.lift (fun c : Slack => c.toFun)
  letI : IsDirected Slack (· ≤ ·) := ⟨fun a b => ⟨Sl.sup a b, fun w => Sl.le_sup_left a b w, fun w => Sl.le_sup_right a b w⟩⟩
  letI : Nonempty Slack := ⟨Sl.one⟩
  refine (eventually_budget hr hp hx hA hq id Slack.toFun atTop
    (fun c => (eventually_ge_atTop c).mono fun k h w => h w) ?_).exists
  intro z hz
  obtain ⟨c, hc⟩ := Sl.exists_majorant_v hz
  exact (eventually_ge_atTop c).mono fun _ h w => (hc w).trans (h w)

/-- Radius at which we solve the polynomial system. -/
def solveRadius (C : ℝ) : ℝ := (C ^ 5)⁻¹

/-- Final radius. -/
def discRadius (C : ℝ) : ℝ := (C ^ 20)⁻¹

lemma solveRadius_eq (C : ℝ) : solveRadius C = (C ^ 5)⁻¹ := rfl
lemma discRadius_eq (C : ℝ) : discRadius C = (C ^ 20)⁻¹ := rfl

namespace Budget

variable {s : Params.ParamSys p x} {w : World} {C : ℝ} (h : Budget s w C)
include h

lemma two : w.loss 2 ≤ C := (by cases w <;> simp [W.loss_inf, W.loss_fin]; norm_num : w.loss 2 ≤ w.loss 8).trans h.eight

lemma pos : 0 < C := zero_lt_one.trans_le h.one

lemma solve_pos : 0 < solveRadius C := by unfold solveRadius; have := h.pos; positivity

lemma disc_pos : 0 < discRadius C := by unfold discRadius; have := h.pos; positivity

lemma disc_le_solve : discRadius C ≤ solveRadius C := by unfold discRadius solveRadius; exact inv_anti₀ (by have := h.pos; positivity) (pow_le_pow_right₀ h.one (by decide))

lemma relax {u : ℝ} (hu : u < discRadius C) : u < solveRadius C :=
  hu.trans_le h.disc_le_solve

end Budget

end ParamsD
end

/-! ### OAI.NumberTheory.ShaAV.Disc.Eval -/

/-!
# Elementary polynomial bound
-/

section

namespace AW

open MvPolynomial

variable (w : World) {σ : Type*}

lemma v_eval_le_of_support (P : MvPolynomial σ ℂ) {B C D : ℝ}
    (hD : 0 ≤ D) (hd : ∀ d ∈ P.support, B ^ d.degree ≤ D)
    (hc : ∀ d, w.v (P.coeff d) ≤ C) {x : σ → ℂ} (hx : ∀ i, w.v (x i) ≤ B) :
    w.v (eval x P) ≤ w.loss P.support.card * C * D := by
  have hC := (w.v.nonneg _).trans (hc 0)
  rw [mul_assoc, eval_eq]
  refine W.v_sum w _ _ (mul_nonneg hC hD) fun d hd' => ?_
  rw [map_mul]
  refine mul_le_mul (hc d) (le_trans ?_ (hd d hd')) (w.v.nonneg _) hC
  rw [map_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => w.v.nonneg _)
  intro i _
  rw [map_pow]
  exact pow_le_pow_left₀ (w.v.nonneg _) (hx i) _

lemma v_eval_le (P : MvPolynomial σ ℂ) {B C : ℝ}
    (hB : 1 ≤ B)
    (hc : ∀ d, w.v (P.coeff d) ≤ C) {x : σ → ℂ} (hx : ∀ i, w.v (x i) ≤ B) :
    w.v (eval x P) ≤ w.loss P.support.card * C * B ^ P.totalDegree :=
  AW.v_eval_le_of_support w P (pow_nonneg (by positivity) _)
    (fun _ hd => pow_le_pow_right₀ hB (le_totalDegree hd)) hc hx

lemma v_eval_le_of_isHomogeneous {P : MvPolynomial σ ℂ} {n : ℕ}
    (hP : P.IsHomogeneous n) {B C : ℝ} (hB : 0 ≤ B)
    (hc : ∀ d, w.v (P.coeff d) ≤ C) {x : σ → ℂ} (hx : ∀ i, w.v (x i) ≤ B) :
    w.v (eval x P) ≤ w.loss P.support.card * C * B ^ n := by
  refine AW.v_eval_le_of_support w P (pow_nonneg hB _) ?_ hc hx
  intro d hd
  rw [Finsupp.degree_apply, ← hP.degree_eq_sum_deg_support hd]

end AW
end

/-! ### OAI.NumberTheory.ShaAV.Disc.Solve -/

/-!
# Solving at a budget

The formal expression for the displacement in terms of reversion gives
a radius of convergence and bound immediately. Evaluating the reversion
identity shows that the arc recovers all nearby points.
-/

section

open MvPowerSeries


namespace ParamsD.Budget

variable {X : AV} {p : Params X} {x : X} {s : Params.ParamSys p x} {w : World}
  {C : ℝ} (h : Budget s w C)
include h

lemma gauss_Q_one (j) : AW.Gauss w (fun _ => 1) ((ParamsD.ParamSys.Q s) j) (C ^ 2) := by
  refine (AW.hasSeries_poly w _ _).gauss fun z hz => ?_
  refine (AW.v_eval_le w _ le_rfl (h.q j) (fun k => (hz k).le)).trans ?_
  rw [one_pow, mul_assoc]
  calc w.loss (s.q j).support.card * (C * 1) ≤ C * (C * 1) := mul_le_mul_of_nonneg_right (h.qcard j) (by have := h.pos; positivity)
    _ = C ^ 2 := by ring

lemma gauss_rev (j) :
    AW.Gauss w (fun _ => (C ^ 3)⁻¹) (revert (ParamsD.ParamSys.Q s) j) 1 := by
  refine (AW.gauss_revert w (ParamsD.ParamSys.unipotent_Q s) zero_lt_one (one_le_pow₀ h.one) h.gauss_Q_one
    (by have := h.pos; positivity) ?_ j).mono ?_
  · have hp := h.pos; have h8 := h.eight
    rw [show (1 : ℝ) ^ 2 / (w.loss 8 * C ^ 2) = (w.loss 8 * C ^ 2)⁻¹ by ring]
    exact inv_anti₀ (mul_pos (W.loss_pos w (by norm_num)) (by positivity))
      (by calc w.loss 8 * C ^ 2 ≤ C * C ^ 2 := mul_le_mul_of_nonneg_right h8 (by positivity)
            _ = C ^ 3 := by ring)
  · have h2 := h.two; have hp := h.pos
    calc w.loss 2 * (C ^ 3)⁻¹ ≤ C * (C ^ 3)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (C ^ 2)⁻¹ := by field_simp
      _ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.one)

lemma gauss_Q (j) : AW.Gauss w (fun _ => solveRadius C) ((ParamsD.ParamSys.Q s) j) (C ^ 3)⁻¹ := by
  have h' := (h.gauss_Q_one j).shrink ((ParamsD.ParamSys.unipotent_Q s).cc j)
    h.solve_pos (by unfold solveRadius; exact inv_le_one_of_one_le₀ (one_le_pow₀ h.one))
  simp only [mul_one] at h'
  exact h'.mono (by unfold solveRadius; have hp := h.pos; rw [show (C ^ 5)⁻¹ * C ^ 2 = (C ^ 3)⁻¹ by field_simp])

omit h in
lemma hasSeries_L (s : Params.ParamSys p x) (w : World) (r : Fin X.g → ℝ) (j) :
    AW.HasSeries w r (fun t => ∑ a, s.A j a * t a) ((ParamsD.ParamSys.L s) j) :=
  AW.hasSeries_sum w _ fun a _ => (AW.hasSeries_C w _ _).mul (AW.hasSeries_X w r a)

lemma gauss_L (j) : AW.Gauss w (fun _ => solveRadius C) ((ParamsD.ParamSys.L s) j) (C ^ 3)⁻¹ := by
  refine (hasSeries_L s w _ j).gauss fun t ht => ?_
  refine (W.v_sum w _ _ (mul_nonneg h.pos.le h.solve_pos.le) ?_).trans ?_
  · exact fun a _ => by rw [map_mul]; exact mul_le_mul (h.A j a) (ht a).le (w.v.nonneg _) h.pos.le
  · rw [Finset.card_univ]
    calc w.loss (Fintype.card (Fin X.g)) * (C * solveRadius C)
        ≤ C * (C * solveRadius C) := mul_le_mul_of_nonneg_right h.g (mul_nonneg h.pos.le h.solve_pos.le)
      _ = (C ^ 3)⁻¹ := by unfold solveRadius; have hp := h.pos; field_simp

variable [SmoothKit]

lemma gauss_disp (j) : AW.Gauss w (fun _ => solveRadius C) (ParamsD.disp p x j) 1 := by
  rw [(ParamsD.ParamSys.disp_eq s) h.reg]
  exact (h.gauss_rev j).subst h.gauss_L (fun _ => by have := h.pos; positivity) (ParamsD.ParamSys.L_cc s)

lemma gauss_aff (j) : AW.Gauss w (fun _ => solveRadius C) ((p.arc x).aff X.den j) (C ^ 2) := by
  rw [arc_aff_eq]
  refine ((h.gauss_disp j).add (AW.gauss_C w ..)).mono ?_
  have h1 := h.one; have h2 := h.two; have ha := h.aff j
  calc w.loss 2 * max 1 (w.v (PVX.aff X.toPV x X.den j))
      ≤ C * max C C := mul_le_mul h2 (max_le_max h1 ha) (by positivity) h.pos.le
    _ = C ^ 2 := by rw [max_self]; ring

lemma sum_aff {y : X} (hy : X.coord y X.den ≠ 0)
    (hz : PVX.aff X.toPV y X.den - PVX.aff X.toPV x X.den ∈ AW.disc w (fun _ => solveRadius C))
    (ht : p.eval y - p.eval x ∈ AW.disc w (fun _ => solveRadius C))
    (j) :
    AW.sum w ((p.arc x).aff X.den j) (p.eval y - p.eval x) = PVX.aff X.toPV y X.den j := by
  let z := PVX.aff X.toPV y X.den - PVX.aff X.toPV x X.den
  let t := p.eval y - p.eval x
  have he : (fun i => AW.sum w ((ParamsD.ParamSys.Q s) i) z) = (fun i => AW.sum w ((ParamsD.ParamSys.L s) i) t) := by
    funext i
    unfold ParamSys.Q
    rw [AW.sum_poly w, (hasSeries_L s w _ _).sum_eq ht]
    exact s.eqn i y hy
  have hr : ∀ _ : X.ι, 0 < (C ^ 3)⁻¹ := fun _ => by have := h.pos; positivity
  rw [arc_aff_eq, (h.gauss_disp j).converges.sum_add (AW.converges_C w _ _) ht, AW.sum_C w,
    (ParamsD.ParamSys.disp_eq s) h.reg, (h.gauss_rev j).sum_subst h.gauss_L hr (ParamsD.ParamSys.L_cc s) ht,
    ← he, ← (h.gauss_rev j).sum_subst h.gauss_Q hr (ParamsD.ParamSys.unipotent_Q s).cc hz,
    (ParamsD.ParamSys.unipotent_Q s).subst_revert_right, AW.sum_X w, Pi.sub_apply, sub_add_cancel]

lemma gauss_coord (j) :
    AW.Gauss w (fun _ => discRadius C) ((p.arc x).coord j) (discRadius C)⁻¹ := by
  have hn : X.coord (p.arc x).base X.den ≠ 0 := by rw [p.arc_base]; exact h.reg.1
  let F := (p.arc x).aff X.den (X.lead x)
  have hc : constantCoeff F = (X.coord x X.den)⁻¹ := by
    rw [arc_aff_cc, PVX.aff, PVX.coord_lead X.toPV, one_div]
  have hid : (p.arc x).coord X.den = F⁻¹ := by
    refine left_inv_eq_right_inv ?_ (MvPowerSeries.mul_inv_cancel F
      (hc.symm ▸ inv_ne_zero h.reg.1))
    rw [mul_comm, (p.arc x).aff_mul_coord hn]
    simpa only [AV.den, p.arc_base] using (p.arc x).norm
  have hd : AW.Gauss w (fun _ => discRadius C) (F - MvPowerSeries.C (constantCoeff F))
      (C ^ 2)⁻¹ := by
    rw [arc_aff_cc]
    have hd := (h.gauss_disp (X.lead x)).shrink (ParamsD.disp_cc p x _)
      (div_pos h.disc_pos h.solve_pos) ((div_le_one h.solve_pos).mpr h.disc_le_solve)
    simp only [div_mul_cancel₀ _ h.solve_pos.ne'] at hd
    have hp := h.pos
    have hrad : discRadius C / solveRadius C = (C ^ 15)⁻¹ := by
      unfold discRadius solveRadius; field_simp
    rw [hrad] at hd
    exact hd.mono (by
      calc (C ^ 15)⁻¹ * 1 = (C ^ 15)⁻¹ := mul_one _
        _ ≤ (C ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ h.one (by decide)))
  have hc_ge : C⁻¹ ≤ w.v (constantCoeff F) := by
    rw [hc, map_inv₀]
    exact inv_anti₀ (w.v.pos h.reg.1) h.den
  have hlt : w.loss 2 * (C ^ 2)⁻¹ ≤ w.v (constantCoeff F) := by
    have h1 := h.one; have h2 := h.two; have hp := h.pos
    calc w.loss 2 * (C ^ 2)⁻¹ ≤ C * (C ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C⁻¹ := by field_simp
      _ ≤ w.v (constantCoeff F) := hc_ge
  have hi := hd.inv_loss (by have := h.pos; positivity) hlt
  rw [← (p.arc x).aff_mul_coord hn j, hid]
  refine (((h.gauss_aff j).restrict (fun _ => h.disc_le_solve)).mul hi).mono ?_
  have hp := h.pos; have h1 := h.one
  calc C ^ 2 * (C ^ 2)⁻¹⁻¹ = C ^ 4 := by field_simp
    _ ≤ C ^ 20 := pow_le_pow_right₀ h1 (by decide)
    _ = (discRadius C)⁻¹ := by unfold discRadius; rw [inv_inv]

end ParamsD.Budget
end

/-! ### OAI.NumberTheory.ShaAV.Disc.Isometry -/

/-!
# Transport of series summation by an isometry
-/

section

namespace AW

open MvPowerSeries

variable {w w' : World} {ι : Type*}

/-- If a power series sums to a given value, the same holds after applying
an isometry of worlds to all coefficients, the inputs and the value. -/
lemma Sums.map {F : MvPowerSeries ι ℂ} {x : ι → ℂ} {y : ℂ}
    (h : AW.Sums w F x y)
    (g : ℂ →+* ℂ) (hg : ∀ z, w'.v (g z) = w.v z) :
    AW.Sums w' (MvPowerSeries.map g F) (g ∘ x) (g y) := by
  intro ε hε
  obtain ⟨s, hs⟩ := h ε hε
  refine ⟨s, fun t ht => ?_⟩
  have := hs t ht
  rw [← hg] at this
  simpa only [map_sub, map_sum, map_mul, Finsupp.prod, map_prod, map_pow,
    Function.comp_apply, coeff_map] using this

end AW
end

/-! ### OAI.NumberTheory.ShaAV.Disc.Realize -/

/-!
# Realizing points from a converging arc
-/

section



namespace ParamsD

variable {X : AV} {p : Params X} {w : World} {t : Fin X.g → ℂ}

lemma disc_eq {x : X} (hx : X.coord x X.den ≠ 0)
    (h : ∀ j, PVX.aff X.toPV x X.den j = AW.sum w ((p.arc 0).coord j) t) :
    ParamsD.disc p w t = x := by
  have he : X.coord (ParamsD.disc p w t) X.den ≠ 0 ∧
      ∀ j, PVX.aff X.toPV (ParamsD.disc p w t) X.den j = AW.sum w ((p.arc 0).coord j) t :=
    Classical.epsilon_spec (show ∃ y, X.coord y X.den ≠ 0 ∧
      ∀ j, PVX.aff X.toPV y X.den j = AW.sum w ((p.arc 0).coord j) t from ⟨x, hx, h⟩)
  have hj (j) := (he.2 j).trans (h j).symm
  refine PVX.ext X.toPV fun i j => ?_
  have hd := mul_ne_zero he.1 hx
  apply (div_left_inj' hd).mp
  rw [← div_mul_div_comm, ← div_mul_div_comm]
  change PVX.aff X.toPV _ _ i * PVX.aff X.toPV _ _ j = PVX.aff X.toPV _ _ j * PVX.aff X.toPV _ _ i
  rw [hj i, hj j, mul_comm]

lemma disc_at_zero (p : Params X) (w : World) : ParamsD.disc p w 0 = 0 :=
  ParamsD.disc_eq p.reg_zero.1 fun j => by
    have h0 : (p.arc 0).aff X.den j = (p.arc 0).coord j := by
      simpa only [AV.den, p.arc_base] using (p.arc 0).aff_lead j
    rw [← h0, (AW.sums_zero_arg w _).eq, ParamsD.arc_aff_cc]

lemma arc_zero_aff (p : Params X) (j) :
    (p.arc 0).aff X.den j = (p.arc 0).coord j := by
  simpa only [AV.den, p.arc_base] using (p.arc 0).aff_lead j

/-- A convergence radius for the coordinate series of the arc at zero. -/
def Converges (p : Params X) (w : World) (r : Fin X.g → ℝ) : Prop :=
  ∀ j, AW.Converges w r ((p.arc 0).coord j)

namespace Converges

variable {r : Fin X.g → ℝ} (h : ParamsD.Converges p w r)
include h

lemma point (ht : t ∈ AW.disc w r) :
    X.coord (ParamsD.disc p w t) X.den ≠ 0 ∧
      ∀ j, PVX.aff X.toPV (ParamsD.disc p w t) X.den j = AW.sum w ((p.arc 0).coord j) t := by
  let z j := AW.sum w ((p.arc 0).coord j) t
  have hz : z X.den = 1 := by
    have e : (p.arc 0).coord X.den = 1 := by
      have hn := (p.arc 0).norm
      simpa only [p.arc_base, AV.den] using hn
    simp [z, e, AW.sum_one]
  have hne : z ≠ 0 := fun e => zero_ne_one (by simpa only [e, Pi.zero_apply] using hz)
  have hcut (d) (P : MvPolynomial X.ι ℂ) (hp : P.IsHomogeneous d)
      (hv : ∀ x, P.eval (X.coord x) = 0) : P.eval z = 0 := by
    have e := (AW.hasSeries_aeval w P (fun j => (h j).hasSeries)).sum_eq ht
    rw [(p.arc 0).vanish hp hv, AW.sum_zero w] at e
    exact e.symm
  obtain ⟨x, c, he⟩ := PVX.cut_smul X.toPV hne hcut
  rw [he, Pi.smul_apply, smul_eq_mul] at hz
  have hx : X.coord x X.den ≠ 0 := right_ne_zero_of_mul_eq_one hz
  have ha (j) : PVX.aff X.toPV x X.den j = z j := by
    rw [PVX.aff, he, Pi.smul_apply, smul_eq_mul, div_eq_iff hx]
    linear_combination -X.coord x j * hz
  rw [disc_eq hx ha]
  exact ⟨hx, ha⟩

lemma hasSeries (j) :
    AW.HasSeries w r (fun t => PVX.aff X.toPV (ParamsD.disc p w t) X.den j) ((p.arc 0).coord j) :=
  (h j).hasSeries.congr (fun _ ht => ((h.point ht).2 j).symm)

lemma eval [SmoothKit] (ht : t ∈ AW.disc w r) :
    p.eval (ParamsD.disc p w t) = t := by
  funext a
  have hsum : AW.HasSeries w r (fun u => p.eval (ParamsD.disc p w u) a) (p.evalInf (p.arc 0) a) := by
    unfold Params.eval Params.evalInf
    apply AW.hasSeries_sum w
    intro j _
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, arc_zero_aff]
    exact (AW.hasSeries_C w _ _).mul (h.hasSeries j)
  rw [p.evalInf_arc_zero] at hsum
  exact (hsum.sum_eq ht).symm.trans (AW.sum_X w ..)

lemma act_of_map {w' : World} {g : AutC} (hg : X.Stable g)
    (hm : ∀ j, MvPowerSeries.map g.toRingHom ((p.arc 0).coord j) = (p.arc 0).coord j)
    (hw : ∀ z, w'.v (g z) = w.v z) (ht : t ∈ AW.disc w r) :
    X.act g (ParamsD.disc p w t) = ParamsD.disc p w' (g ∘ t) := by
  symm
  apply disc_eq
  · rw [hg.coord_act]
    exact (map_ne_zero_iff _ g.injective).mpr (h.point ht).1
  intro j
  rw [PVX.aff, hg.coord_act, hg.coord_act, ← map_div₀]
  have hs := (h.hasSeries j t ht).map g.toRingHom hw
  rw [hm] at hs
  exact hs.eq.symm

end Converges
end ParamsD
end

/-! ### OAI.NumberTheory.ShaAV.Disc.Estimates -/

/-!
# Metric estimates in a coordinate disc

Here we deduce the chordal estimates, including both the direct comparison
of distances and a lower bound on the image, from affine estimates.
-/

section



namespace ParamsD

variable {X : AV} {p : Params X}

/-- The affine estimates. -/
structure Ready (s : Params.ParamSys p 0) (w : World) (C : ℝ) : Prop extends Budget s w C where
  zero : ParamsD.disc p w 0 = 0
  ne {t : Fin X.g → ℂ} (ht : w.sup t < solveRadius C) :
    X.coord (ParamsD.disc p w t) X.den ≠ 0
  eval {t : Fin X.g → ℂ} (ht : w.sup t < solveRadius C) :
    p.eval (ParamsD.disc p w t) = t
  bound {t : Fin X.g → ℂ} (ht : w.sup t < solveRadius C) :
    w.sup (PVX.aff X.toPV (ParamsD.disc p w t) X.den) ≤ C ^ 2
  lip {t t' : Fin X.g → ℂ} (ht : w.sup t < discRadius C)
      (ht' : w.sup t' < discRadius C) :
    w.sup (PVX.aff X.toPV (ParamsD.disc p w t) X.den - PVX.aff X.toPV (ParamsD.disc p w t') X.den) ≤ C ^ 9 * w.sup (t - t')
  inverse {y : X} (hy : X.coord y X.den ≠ 0)
      (ha : w.sup (PVX.aff X.toPV y X.den - PVX.aff X.toPV 0 X.den) < solveRadius C)
      (ht : w.sup (p.eval y) < solveRadius C) :
    ParamsD.disc p w (p.eval y) = y
  analytic (j) :
    AW.Analytic w (fun _ => solveRadius C) (fun t => PVX.aff X.toPV (ParamsD.disc p w t) X.den j)

variable {s : Params.ParamSys p 0} {w : World} {C : ℝ}

lemma Budget.eval_sub_le (h : Budget s w C) (x y : X) :
    w.sup (p.eval x - p.eval y) ≤ C ^ 2 * w.sup (PVX.aff X.toPV x X.den - PVX.aff X.toPV y X.den) := by
  let d := PVX.aff X.toPV x X.den - PVX.aff X.toPV y X.den
  refine W.sup_le w (mul_nonneg (sq_nonneg C) (W.sup_nonneg w _)) fun a => ?_
  rw [Pi.sub_apply, Params.eval_eq, Params.eval_eq, ← Finset.sum_sub_distrib]
  have h0 : 0 ≤ C * w.sup d := mul_nonneg h.pos.le (W.sup_nonneg w _)
  refine (W.v_sum w _ _ h0 ?_).trans ?_
  · intro j _
    rw [← mul_sub, map_mul]
    exact mul_le_mul (h.mat a j) (W.le_sup w d j) (w.v.nonneg _) h.pos.le
  · rw [Finset.card_univ]
    change _ ≤ _ * w.sup d
    calc w.loss (Fintype.card X.ι) * (C * w.sup d) ≤ C * (C * w.sup d) := mul_le_mul_of_nonneg_right h.card h0
      _ = C ^ 2 * w.sup d := by ring

namespace Ready

variable (h : Ready s w C) {t t' : Fin X.g → ℂ}

include h

lemma chord_le (ht : w.sup t < discRadius C) (ht' : w.sup t' < discRadius C) :
    X.chord w (ParamsD.disc p w t) (ParamsD.disc p w t') ≤ C ^ 10 * w.sup (t - t') :=
  (PVX.chord_le_aff X.toPV w (h.ne (h.relax ht)) _).trans (by
    calc w.loss 2 * w.sup (PVX.aff X.toPV (ParamsD.disc p w t) X.den - PVX.aff X.toPV (ParamsD.disc p w t') X.den)
        ≤ C * (C ^ 9 * w.sup (t - t')) := mul_le_mul h.two (h.lip ht ht') (W.sup_nonneg w _) h.pos.le
      _ = C ^ 10 * w.sup (t - t') := by ring)

lemma le_chord (ht : w.sup t < discRadius C) (ht' : w.sup t' < discRadius C) :
    w.sup (t - t') ≤ C ^ 6 * X.chord w (ParamsD.disc p w t) (ParamsD.disc p w t') := by
  have u := h.eval_sub_le (ParamsD.disc p w t) (ParamsD.disc p w t')
  replace ht := h.relax ht
  replace ht' := h.relax ht'
  rw [h.eval ht, h.eval ht'] at u
  have v := AffExt.aff_sub_le_of_bounds (h.ne ht) (h.ne ht') (h.bound ht) (h.bound ht')
  calc w.sup (t - t')
      ≤ C ^ 2 * w.sup (PVX.aff X.toPV (ParamsD.disc p w t) X.den - PVX.aff X.toPV (ParamsD.disc p w t') X.den) := u
    _ ≤ C ^ 2 * ((C ^ 2) ^ 2 * X.chord w (ParamsD.disc p w t) (ParamsD.disc p w t')) :=
        mul_le_mul_of_nonneg_left v (sq_nonneg C)
    _ = C ^ 6 * X.chord w (ParamsD.disc p w t) (ParamsD.disc p w t') := by ring

lemma surj {y} (hy : X.chord w y 0 < (C ^ 30)⁻¹) :
    ∃ t, w.sup t < discRadius C ∧ ParamsD.disc p w t = y := by
  have hp := h.pos; have h1 := h.one; have h2 := h.two
  have ha0 := W.sup_le w hp.le h.aff
  have hn0 := h.reg.1
  obtain ⟨hn, ha⟩ := AffExt.aff_bound_of_chord hn0 ha0 (y := y) (by
    rw [PVX.chord_comm X.toPV]
    refine hy.trans_le (inv_anti₀ (mul_pos (W.loss_pos w (by norm_num)) hp) ?_)
    calc w.loss 2 * C ≤ C * C := mul_le_mul_of_nonneg_right h2 hp.le
      _ = C ^ 2 := by ring
      _ ≤ C ^ 30 := pow_le_pow_right₀ h1 (by decide))
  have hd : w.sup (PVX.aff X.toPV y X.den - PVX.aff X.toPV 0 X.den) < (C ^ 27)⁻¹ := by
    have hs := PVX.aff_sub_le X.toPV w hn hn0
    have ha_le : w.sup (PVX.aff X.toPV y X.den) ≤ C ^ 2 := by
      calc w.sup (PVX.aff X.toPV y X.den) ≤ w.loss 2 * C := ha
        _ ≤ C * C := mul_le_mul_of_nonneg_right h2 hp.le
        _ = C ^ 2 := by ring
    calc w.sup (PVX.aff X.toPV y X.den - PVX.aff X.toPV 0 X.den)
        ≤ w.sup (PVX.aff X.toPV y X.den) * w.sup (PVX.aff X.toPV 0 X.den) * X.chord w y 0 := hs.trans_eq (by ring)
      _ ≤ C ^ 2 * C * X.chord w y 0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul ha_le ha0 (W.sup_nonneg w _) (by positivity)) (PVX.chord_nonneg X.toPV ..)
      _ = C ^ 3 * X.chord w y 0 := by ring
      _ < C ^ 3 * (C ^ 30)⁻¹ := mul_lt_mul_of_pos_left hy (by positivity)
      _ = (C ^ 27)⁻¹ := by field_simp
  have ht : w.sup (p.eval y) < discRadius C := by
    have u := h.eval_sub_le y 0
    rw [p.eval_zero, sub_zero] at u
    calc w.sup (p.eval y) ≤ C ^ 2 * w.sup (PVX.aff X.toPV y X.den - PVX.aff X.toPV 0 X.den) := u
      _ < C ^ 2 * (C ^ 27)⁻¹ := mul_lt_mul_of_pos_left hd (by positivity)
      _ = (C ^ 25)⁻¹ := by field_simp
      _ ≤ (C ^ 20)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by decide))
      _ = discRadius C := rfl
  have hd_s : w.sup (PVX.aff X.toPV y X.den - PVX.aff X.toPV 0 X.den) < solveRadius C :=
    hd.trans_le (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by decide)))
  exact ⟨_, ht, h.inverse hn hd_s (h.relax ht)⟩

variable [MetricKit] [X.Standard] [X.Algebraic]

lemma add_chord_le (x : X) (ht : w.sup t < discRadius C) (ht' : w.sup t' < discRadius C) :
    X.chord w (x + ParamsD.disc p w t) (x + ParamsD.disc p w t') ≤ C ^ 11 * w.sup (t - t') :=
  (GroupExt.chord_add_left_le X ..).trans (by
    calc X.slack.toFun w * X.chord w (ParamsD.disc p w t) (ParamsD.disc p w t')
        ≤ C * (C ^ 10 * w.sup (t - t')) := mul_le_mul h.slack (h.chord_le ht ht') (PVX.chord_nonneg X.toPV ..) h.pos.le
      _ = C ^ 11 * w.sup (t - t') := by ring)

lemma le_add_chord (x : X) (ht : w.sup t < discRadius C) (ht' : w.sup t' < discRadius C) :
    w.sup (t - t') ≤ C ^ 7 * X.chord w (x + ParamsD.disc p w t) (x + ParamsD.disc p w t') := by
  have u := GroupExt.chord_add_left_le X w (-x) (x + ParamsD.disc p w t) (x + ParamsD.disc p w t')
  simp only [neg_add_cancel_left] at u
  calc w.sup (t - t') ≤ C ^ 6 * X.chord w (ParamsD.disc p w t) (ParamsD.disc p w t') := h.le_chord ht ht'
      _ ≤ C ^ 6 * (X.slack.toFun w * X.chord w (x + ParamsD.disc p w t) (x + ParamsD.disc p w t')) :=
          mul_le_mul_of_nonneg_left u (by have := h.pos; positivity)
      _ ≤ C ^ 6 * (C * X.chord w (x + ParamsD.disc p w t) (x + ParamsD.disc p w t')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.slack (PVX.chord_nonneg X.toPV ..)) (by have := h.pos; positivity)
      _ = C ^ 7 * X.chord w (x + ParamsD.disc p w t) (x + ParamsD.disc p w t') := by ring

lemma tr_surj {x y} (hy : X.chord w y x < discRadius C ^ 2) :
    ∃ t, w.sup t < discRadius C ∧ x + ParamsD.disc p w t = y := by
  have hy' : X.chord w (y - x) 0 < (C ^ 30)⁻¹ := by
    refine (GroupExt.chord_sub_zero_le X w y x).trans_lt ?_
    have hc1 := h.slack; have hp := h.pos; have h1 := h.one
    calc X.slack.toFun w * X.chord w y x
        ≤ C * X.chord w y x := mul_le_mul_of_nonneg_right hc1 (PVX.chord_nonneg X.toPV ..)
      _ < C * discRadius C ^ 2 := mul_lt_mul_of_pos_left hy hp
      _ = (C ^ 39)⁻¹ := by unfold discRadius; field_simp
      _ ≤ (C ^ 30)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by decide))
  obtain ⟨t, ht, e⟩ := h.surj (y := y - x) hy'
  exact ⟨t, ht, by rw [e, add_sub_cancel]⟩

lemma add_small (x : X) (ht : w.sup t < discRadius C) :
    X.chord w x (x + ParamsD.disc p w t) < (w.loss 2)⁻¹ := by
  have u := h.add_chord_le (t' := 0) x ht (by simpa using h.disc_pos)
  rw [h.zero, add_zero, sub_zero] at u
  have h2 := h.two; have hp := h.pos
  rw [PVX.chord_comm X.toPV]
  calc X.chord w (x + ParamsD.disc p w t) x ≤ C ^ 11 * w.sup t := u
    _ < C ^ 11 * discRadius C := mul_lt_mul_of_pos_left ht (by positivity)
    _ = (C ^ 9)⁻¹ := by unfold discRadius; field_simp
    _ ≤ (w.loss 2)⁻¹ := inv_anti₀ (W.loss_pos w (by norm_num)) (h2.trans (by simpa using pow_le_pow_right₀ h.one (show 1 ≤ 9 by decide)))

lemma tr_ne {x i} (hi : X.Peak w x i) (ht : w.sup t < discRadius C) :
    X.coord (x + ParamsD.disc p w t) i ≠ 0 :=
  (AffExt.peak_aff_bound_of_chord hi (h.add_small x ht)).1

lemma add_bound {x i} (hi : X.Peak w x i) (ht : w.sup t < discRadius C) (j) :
    w.v (PVX.aff X.toPV (x + ParamsD.disc p w t) i j) ≤ w.loss 2 :=
  (W.le_sup w _ j).trans (AffExt.peak_aff_bound_of_chord hi (h.add_small x ht)).2

lemma tr_peak [Conjectures.Bsd.ShaAvCoarseV1.Ultra w.v] {x i} (hi : X.Peak w x i)
    (ht : w.sup t < discRadius C) :
    X.Peak w (x + ParamsD.disc p w t) i :=
  PVX.peak_of_chord_lt_one hi ((h.add_small x ht).trans_le (inv_le_one_of_one_le₀ (WExt.one_le_loss w (by norm_num))))

end Ready

end ParamsD
end

/-! ### OAI.NumberTheory.ShaAV.Disc.Ready -/

/-!
# Affine estimates from the solution
-/

section



namespace ParamsD

lemma disc_mem {ι : Type*} [Finite ι] {w : World} {x : ι → ℂ} {r : ℝ}
    (hx : w.sup x < r) : x ∈ AW.disc w (fun _ => r) :=
  fun i => (W.le_sup w x i).trans_lt hx

namespace Budget

variable {X : AV} {p : Params X} {s : Params.ParamSys p 0} {w : World} {C : ℝ}
  [SmoothKit] (h : Budget s w C)
include h

lemma origin_gauss (j) : AW.Gauss w (fun _ => solveRadius C) ((p.arc 0).coord j) (C ^ 2) :=
  arc_zero_aff p j ▸ h.gauss_aff j

lemma converges : ParamsD.Converges p w (fun _ => solveRadius C) :=
  fun j => (h.origin_gauss j).converges

lemma ready : Ready s w C where
  toBudget := h
  zero := disc_at_zero ..
  ne ht := (h.converges.point (disc_mem ht)).1
  eval ht := h.converges.eval (disc_mem ht)
  analytic j := (h.converges.hasSeries j).analytic
  bound ht := W.sup_le w (sq_nonneg _) fun j => by
    rw [(h.converges.point (disc_mem ht)).2 j]
    exact (h.origin_gauss j).bound _ (disc_mem ht)
  inverse {y} hy ha ht := by
    refine disc_eq hy fun j => ?_
    simpa only [ParamsD.arc_zero_aff, p.eval_zero, sub_zero] using
      (h.sum_aff hy (disc_mem ha) (by rw [p.eval_zero, sub_zero]; exact disc_mem ht) j).symm
  lip {u t} hu ht := by
    have hu' := disc_mem (h.relax hu)
    refine W.sup_le w (by have := h.pos; have := W.sup_nonneg w (u - t); positivity) fun j => ?_
    rw [Pi.sub_apply, (h.converges.point hu').2 j,
      (h.converges.point (disc_mem (h.relax ht))).2 j]
    have ht' : w.sup t < solveRadius C / w.loss 2 := ht.trans_le (by
      unfold discRadius solveRadius
      have hp := h.pos; have hl := W.loss_pos w (r := 2) (by norm_num)
      rw [div_eq_mul_inv, ← mul_inv]
      exact inv_anti₀ (by positivity) (by
        calc C ^ 5 * w.loss 2 ≤ C ^ 5 * C := mul_le_mul_of_nonneg_left h.two (by positivity)
          _ = C ^ 6 := by ring
          _ ≤ C ^ 20 := pow_le_pow_right₀ h.one (by decide)))
    have hl : 0 ≤ w.sup (u - t) / solveRadius C := div_nonneg (W.sup_nonneg w _) h.solve_pos.le
    refine ((h.origin_gauss j).lipschitz hu' (disc_mem ht') hl ?_).trans ?_
    · intro i
      rw [div_mul_cancel₀ _ h.solve_pos.ne']
      exact W.le_sup w (u - t) i
    · have hp := h.pos; have h1 := h.one
      have h4 : w.loss 4 ≤ C := (by cases w <;> simp [W.loss_inf, W.loss_fin]; norm_num : w.loss 4 ≤ w.loss 8).trans h.eight
      calc w.loss 4 * C ^ 2 * (w.sup (u - t) / solveRadius C)
          ≤ C * C ^ 2 * (w.sup (u - t) / solveRadius C) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (sq_nonneg C)) hl
        _ = C ^ 8 * w.sup (u - t) := by unfold solveRadius; field_simp
        _ ≤ C ^ 9 * w.sup (u - t) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by decide)) (W.sup_nonneg w _)

end Budget

end ParamsD
end

/-! ### OAI.NumberTheory.ShaAV.Disc.Taylor -/

/-!
# Analytic maps and arcs

For a projective-variety-valued map locally analytic in affine coordinates,
the Taylor series in those coordinates determine an arc. For any regular
function at the center, its pullback has series given by evaluation along
the arc.
-/

section



variable {σ : Type*} [Finite σ] {w : World} {t : σ → ℂ}

namespace AW

lemma HasSeriesAt.cancel_left {f g : (σ → ℂ) → ℂ} {F G : MvPowerSeries σ ℂ}
    (hf : AW.HasSeriesAt w f t F) (hg : AW.HasSeriesAt w (fun u => f u * g u) t (F * G))
    (hne : f t ≠ 0) : AW.HasSeriesAt w g t G := by
  have hc : MvPowerSeries.constantCoeff F ≠ 0 := by rwa [hf.constantCoeff]
  have h := hg.div hf hne
  rw [mul_right_comm, MvPowerSeries.mul_inv_cancel _ hc, one_mul] at h
  obtain ⟨a, ha, hb⟩ := hf.analyticAt.continuous_add (w.v.pos hne)
  exact h.congr ha fun u hu => mul_div_cancel_left₀ _ (ne_zero_of_v_sub_lt (hb u hu))

end AW

namespace PVDisc

variable (X : PV)

/-- The Taylor arc of `f` at `t`, characterized by pullback of regular functions. -/
structure HasArcAt (w : World) (f : (σ → ℂ) → X) (t : σ → ℂ) (γ : Arc X σ) : Prop where
  base : γ.base = f t
  eval {g : X → ℂ} (hg : X.RegAt (f t) g) :
    AW.HasSeriesAt w (fun u => g (f u)) t (γ.eval g)

lemma eval_aff_eq_div {P : MvPolynomial X.ι ℂ} {d : ℕ} (hp : P.IsHomogeneous d)
    (x : X) (i : X.ι) :
    P.eval (PVX.aff X x i) = X.ev P x / X.coord x i ^ d := by
  have ha : PVX.aff X x i = (X.coord x i)⁻¹ • X.coord x :=
    funext fun _ => div_eq_inv_mul _ _
  rw [ha, hp.eval_smul, PVX.ev_apply X, inv_pow, div_eq_inv_mul]

variable {f : (σ → ℂ) → X} {γ : Arc X σ} {i : X.ι}

lemma analytic_div_coord {r : σ → ℝ}
    (ha : ∀ j, AW.Analytic w r (fun t => PVX.aff X (f t) i j))
    {d : ℕ} {g : X → ℂ} (hg : g ∈ X.forms d) :
    AW.Analytic w r (fun t => g (f t) / X.coord (f t) i ^ d) := by
  obtain ⟨P, hp, rfl⟩ := (PVX.mem_forms X).mp hg
  simpa only [PVDisc.eval_aff_eq_div X hp] using AW.analytic_eval w P ha

variable {X}

omit [Finite σ] in
lemma HasArcAt.aff (h : HasArcAt X w f t γ) (hi : X.coord (f t) i ≠ 0) (j) :
    AW.HasSeriesAt w (fun u => PVX.aff X (f u) i j) t (γ.aff i j) := by
  rw [← γ.eval_aff (h.base.symm ▸ hi)]
  exact h.eval (PVX.regAt_div X (PVX.var_mem X j) (PVX.var_mem X i) hi)

lemma HasArcAt.unique (h : HasArcAt X w f t γ) {γ' : Arc X σ}
    (h' : HasArcAt X w f t γ') : γ = γ' := by
  have hi : X.coord (f t) (X.lead (f t)) ≠ 0 := by simp
  refine γ.ext_aff (i := X.lead (f t)) (h.base.trans h'.base.symm)
    (by rwa [h.base]) (funext fun j => ?_)
  exact (h.aff hi j).unique (h'.aff hi j)

lemma HasArcAt.of_aff (hb : γ.base = f t) (hi : X.coord (f t) i ≠ 0)
    (ha : ∀ j, AW.HasSeriesAt w (fun u => PVX.aff X (f u) i j) t (γ.aff i j)) :
    HasArcAt X w f t γ := by
  have hi' : X.coord γ.base i ≠ 0 := by rwa [hb]
  refine ⟨hb, fun {g} hg => ?_⟩
  obtain ⟨d, a, hmem, hne, hmem'⟩ := hg
  let D (b : X → ℂ) (x : X) := b x / X.coord x i ^ d
  have hD {b} (hb : b ∈ X.forms d) :
      AW.HasSeriesAt w (fun u => D b (f u)) t (γ.eval (D b)) := by
    obtain ⟨P, hp, rfl⟩ := (PVX.mem_forms X).mp hb
    have hid : D (X.ev P) = (fun x => P.eval (PVX.aff X x i)) :=
      funext fun x => (PVDisc.eval_aff_eq_div X hp x i).symm
    rw [hid, γ.eval_poly_aff hi']
    exact AW.hasSeriesAt_aeval w P ha
  refine (hD hmem).cancel_left ?_ (div_ne_zero hne (pow_ne_zero _ hi))
  have hreg : X.RegAt γ.base g := by rw [hb]; exact ⟨d, a, hmem, hne, hmem'⟩
  have hm : D a * g = D (a*g) := funext fun _ => div_mul_eq_mul_div ..
  change AW.HasSeriesAt w (fun u => (D a * g) (f u)) _ _
  rw [← γ.eval_mul (f := D a) (Inf.regAt_form_div hmem hi') hreg, hm]
  exact hD hmem'

theorem exists_arcAt (X : PV) {f : (σ → ℂ) → X} {i : X.ι} (hi : X.coord (f t) i ≠ 0)
    (ha : ∀ j, AW.AnalyticAt w (fun u => PVX.aff X (f u) i j) t) :
    ∃ γ : Arc X σ, HasArcAt X w f t γ := by
  let z j := AW.seriesAt w (fun u => PVX.aff X (f u) i j) t
  have hz j : AW.HasSeriesAt w (fun u => PVX.aff X (f u) i j) t (z j) :=
    (ha j).hasSeriesAt
  have hi1 : z i = 1 := by
    have haff : PVX.aff X (f t) i i ≠ 0 := div_ne_zero hi hi
    obtain ⟨a, hp, hb⟩ := (ha i).continuous_add (w.v.pos haff)
    refine (hz i).unique ((AW.hasSeriesAt_one w t).congr hp fun u hu => ?_)
    have hn := AW.ne_zero_of_v_sub_lt (hb u hu)
    exact (div_self ((div_ne_zero_iff.mp hn).1)).symm
  obtain ⟨γ, hbase, he⟩ := exists_inf_aff X (f t) hi z hi1
    (fun j => (hz j).constantCoeff) (fun {d P} hp hv => by
      have h0 : (fun u => P.eval (PVX.aff X (f u) i)) = (fun _ => 0) :=
        funext fun u => by rw [PVDisc.eval_aff_eq_div X hp, PVX.ev_apply X, hv, zero_div]
      exact (AW.hasSeriesAt_aeval w P hz).unique (h0.symm ▸ AW.hasSeriesAt_zero w t))
  refine ⟨γ, PVDisc.HasArcAt.of_aff hbase hi fun j => ?_⟩
  rw [he]
  exact hz j

end PVDisc
end

/-! ### OAI.NumberTheory.ShaAV.Disc.Recenter -/

/-!
# Properties of the disc within its radius of convergence

Here we prove equivariance for isometric conjugations and identify
the Taylor arc at every point in the parameter disc.
-/

section



namespace ParamsD.Converges

variable {X : AV} {p : Params X} {w : World} {r : Fin X.g → ℝ}
  [SmoothKit] (h : ParamsD.Converges p w r) {t : Fin X.g → ℂ}
include h

lemma act {w' : World} {g : AutC} (hg : X.Stable g) (hp : Params.Stable p g)
    (hw : ∀ z, w'.v (g z) = w.v z) (ht : t ∈ AW.disc w r) :
    X.act g (ParamsD.disc p w t) = ParamsD.disc p w' (g ∘ t) := by
  refine h.act_of_map hg ?_ hw ht
  intro j
  have he := Inf.act_coord (p.arc 0) hg.toStable j
  have ha := hp.act_arc hg p.reg_zero
  have hz0 : X.act g 0 = 0 := by
    have e := hg.act_add 0 0
    rw [add_zero] at e
    have h0 : X.act g 0 + X.act g 0 = X.act g 0 + 0 := by rw [add_zero]; exact e.symm
    exact add_left_cancel h0
  rw [hz0] at ha
  rw [ha] at he
  exact he.symm

lemma recenter (ht : t ∈ AW.disc w r) :
    p.Reg (ParamsD.disc p w t) ∧ PVDisc.HasArcAt X.toPV w (ParamsD.disc p w) t (p.arc (ParamsD.disc p w t)) := by
  have hi := (h.point ht).1
  obtain ⟨γ, hγ⟩ := PVDisc.exists_arcAt X.toPV hi (fun j => (h.hasSeries j).analytic.analyticAt ht)
  have ha : p.IsArc (ParamsD.disc p w t) γ := by
    refine ⟨hγ.base, fun a => ?_⟩
    rw [← p.eval_eval γ (by rwa [hγ.base]), h.eval ht, add_comm]
    obtain ⟨b, hb, hop⟩ := AW.disc_open w ht
    exact (hγ.eval (p.regAt_eval hi a)).unique ((AW.hasSeriesAt_apply w t a).congr hb
      fun u hu => congrFun (h.eval (hop u hu)).symm a)
  have hr := Params.IsArc.reg ha hi
  exact ⟨hr, ha.eq_arc hr ▸ hγ⟩

end ParamsD.Converges
end

/-! ### OAI.NumberTheory.ShaAV.Disc.Translate -/

/-!
# Translation

We use the standard addition polynomials to prove analyticity in a translated
disc. For a peak coordinate on the translating point, we use the same
coordinate on its sum and difference with the varying point. The corresponding
entry of the addition polynomial matrix starts at 1, allowing us to invert.
-/

section



namespace ParamsD

variable {X : AV}

private noncomputable def entry (p : Params X) (w : World)
    (x : X) (i j : X.ι) (t : Fin X.g → ℂ) : ℂ :=
  (X.addPoly j i).eval (fun k =>
    PVX.aff X.toPV x i (ofLex k).1 * PVX.aff X.toPV (ParamsD.disc p w t) X.den (ofLex k).2)

variable [X.Standard] {p : Params X} {w : World}
  {x : X} {i : X.ι} {t : Fin X.g → ℂ}

private lemma entry_eq (j) :
    let y := ParamsD.disc p w t
    entry p w x i j t =
      ((X.coord x i * X.coord y X.den)⁻¹)^2 *
        (X.para x y * X.coord (x+y) j * X.coord (x-y) i) := by
  intro y
  rw [← AVX.addPoly_eval X, ← (AVX.addPoly_homogeneous X j i).eval_smul, entry]
  congr 2
  funext k
  change _ = (X.coord x i * X.coord y X.den)⁻¹ * (X.coord x (ofLex k).1 * X.coord y (ofLex k).2)
  rw [PVX.aff, PVX.aff, div_mul_div_comm, div_eq_inv_mul]

private lemma aff_mul_entry (he : X.coord (x + ParamsD.disc p w t) i ≠ 0) (j) :
    PVX.aff X.toPV (x + ParamsD.disc p w t) i j * entry p w x i i t = entry p w x i j t := by
  rw [PVX.aff, div_mul_eq_mul_div, div_eq_iff he, entry_eq, entry_eq]
  ring

namespace Ready

variable {s : Params.ParamSys p 0} {C : ℝ} (h : Ready s w C)
include h

private lemma entry_zero (hi : X.Peak w x i) :
    entry p w x i i 0 = 1 := by
  rw [entry_eq, h.zero, AVX.para_zero_right X, add_zero, sub_zero, coord_zero_den]
  field_simp [PVX.peak_ne hi]

private lemma entry_bound [MetricKit] [X.Algebraic] (hi : X.Peak w x i)
    (ht : w.sup t < solveRadius C) (j) :
    w.v (entry p w x i j t) ≤ C ^ 6 := by
  refine (AW.v_eval_le_of_isHomogeneous w (AVX.addPoly_homogeneous X j i)
    (sq_nonneg C) ((fun d => (Classical.epsilon_spec (Classical.epsilon_spec (MetricKit.exists_laws X) w)).addPoly j i d)) ?_).trans ?_
  · intro k
    rw [map_mul]
    have h1 := PVX.peak_aff_le hi (ofLex k).1
    have h2 := (W.le_sup w _ (ofLex k).2).trans (h.bound ht)
    exact (mul_le_mul h1 h2 (w.v.nonneg _) zero_le_one).trans (by rw [one_mul])
  · calc w.loss (X.addPoly j i).support.card * X.slack.toFun w * (C ^ 2) ^ 2
        ≤ C * C * (C ^ 2) ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul (h.card_add j i) h.slack (by have := Sl.one_le X.slack w; linarith) h.pos.le) (by positivity)
      _ = C ^ 6 := by ring

omit [X.Standard] in
private lemma analytic_entry (x : X) (i j) :
    AW.Analytic w (fun _ => solveRadius C) (entry p w x i j) :=
  AW.analytic_eval w _ (fun k => (AW.analytic_const w _ _).mul (h.analytic (ofLex k).2))

variable [MetricKit] [X.Algebraic]

private lemma entry_close (hi : X.Peak w x i) (t) (ht : t ∈ AW.disc w (fun _ => discRadius C)) :
    w.v (entry p w x i i t - 1) < w.v 1 := by
  rw [map_one, ← h.entry_zero hi]
  have ht' := W.sup_lt w h.disc_pos ht
  have hl : 0 ≤ w.sup t / solveRadius C := div_nonneg (W.sup_nonneg w _) h.solve_pos.le
  have hlip := (h.analytic_entry x i i).lipschitz
    (fun u hu => h.entry_bound hi (W.sup_lt w h.solve_pos hu) i)
    (x := t) (fun k => h.relax (ht k))
    (AW.zero_mem_disc w (fun _ => div_pos h.solve_pos (W.loss_pos w (by norm_num)))) hl (fun k => by
      rw [div_mul_cancel₀ _ h.solve_pos.ne', Pi.zero_apply, sub_zero]
      exact W.le_sup w t k)
  have hp := h.pos; have h1 := h.one
  have h4 : w.loss 4 ≤ C := (by cases w <;> simp [W.loss_inf, W.loss_fin]; norm_num : w.loss 4 ≤ w.loss 8).trans h.eight
  calc w.v (entry p w x i i t - entry p w x i i 0)
      ≤ w.loss 4 * C ^ 6 * (w.sup t / solveRadius C) := by simpa only [Pi.zero_apply, sub_zero] using hlip
    _ ≤ C * C ^ 6 * (w.sup t / solveRadius C) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (by positivity)) hl
    _ = C ^ 12 * w.sup t := by unfold solveRadius; field_simp
    _ < C ^ 12 * discRadius C := mul_lt_mul_of_pos_left ht' (by positivity)
    _ = (C ^ 8)⁻¹ := by unfold discRadius; field_simp
    _ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)

lemma tr_analytic (hi : X.Peak w x i) (j) :
    AW.Analytic w (fun _ => discRadius C) (fun t => PVX.aff X.toPV (x + ParamsD.disc p w t) i j) := by
  have he (k) : AW.Analytic w (fun _ => discRadius C) (entry p w x i k) :=
    (h.analytic_entry x i k).restrict (fun _ => h.disc_le_solve)
  refine ((he j).mul ((he i).inv_near (h.entry_close hi))).congr fun u hu => ?_
  have hn := AW.ne_zero_of_v_sub_lt (h.entry_close hi u hu)
  dsimp only
  rw [← div_eq_mul_inv, div_eq_iff hn]
  exact (aff_mul_entry (h.tr_ne hi (W.sup_lt w h.disc_pos hu)) j).symm

end Ready

end ParamsD
end

/-! ### OAI.NumberTheory.ShaAV.Disc.Proof -/

/-!
# Disc kit

The local and adelic disc theorems by applying the estimates at a budget.
-/

section




namespace ParamsD

variable {X : AV} {p : Params X}

namespace Budget

variable {s : Params.ParamSys p 0} {w : World} {C : ℝ} [SmoothKit] (h : Budget s w C)
  {t : Fin X.g → ℂ}
include h

lemma arcAt (ht : w.sup t < discRadius C) :
    PVDisc.HasArcAt X.toPV w (ParamsD.disc p w) t (p.arc (ParamsD.disc p w t)) :=
  (ParamsD.Converges.recenter h.converges (disc_mem (h.relax ht))).2

variable [MetricKit]

lemma add_series [X.Standard] [X.Algebraic] {x i} (hi : X.Peak w x i)
    (ht : w.sup t < discRadius C) (j) :
    AW.seriesAt w (fun t' => PVX.aff X.toPV (x + ParamsD.disc p w t') i j) t =
      (p.arc (ParamsD.disc p w t)).eval (fun y => PVX.aff X.toPV (x + y) i j) :=
  ((ParamsD.Budget.arcAt h ht).eval
    (PVX.regAt_comp (PVX.regAt_div X.toPV (PVX.var_mem X.toPV j) (PVX.var_mem X.toPV i) (h.ready.tr_ne hi ht)) (reg_add_left X x))).seriesAt_eq

theorem isDisc : ParamsD.Disc p w (discRadius C) := by
  have h1 := h.one
  have hp := h.pos
  have hpow (k : ℕ) (hk : k ≤ 20) : C ^ k ≤ (discRadius C)⁻¹ := by
    unfold discRadius; rw [inv_inv]; exact pow_le_pow_right₀ h1 hk
  have hpow' (k : ℕ) (hk : k ≤ 20) : C ^ k ≤ (discRadius C)⁻¹ := hpow k hk
  refine {
    pos := h.disc_pos
    le := by unfold discRadius; exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
    mat := fun a j => (h.mat a j).trans (by simpa only [pow_one] using hpow 1 (by decide))
    zero := h.ready.zero
    reg := fun ht => (ParamsD.Converges.recenter h.converges (disc_mem (h.relax ht))).1
    eval := fun ht => h.ready.eval (h.relax ht)
    lip := fun hu ht => (h.ready.chord_le hu ht).trans ((mul_le_mul_of_nonneg_right (hpow 10 (by decide)) (W.sup_nonneg w _)).trans_eq (by rw [div_eq_inv_mul]))
    antilip := fun hu ht => (h.ready.le_chord hu ht).trans ((mul_le_mul_of_nonneg_right (hpow 6 (by decide)) (PVX.chord_nonneg X.toPV ..)).trans_eq (by rw [div_eq_inv_mul]))
    surj := fun hx => h.ready.surj (hx.trans_le (by
      show discRadius C ^ 2 ≤ (C ^ 30)⁻¹
      unfold discRadius
      rw [inv_pow, ← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by decide))))
    analytic := fun j => (h.ready.analytic j).restrict (fun _ => h.disc_le_solve)
    aff_bound := fun ht j => ((W.le_sup w _ j).trans (h.ready.bound (h.relax ht))).trans (hpow 2 (by decide))
    seriesAt := fun ht j => ((ParamsD.Budget.arcAt h ht).aff (h.ready.ne (h.relax ht)) j).seriesAt_eq
    gauss := h.gauss_coord
    act := fun hg hp hw _ ht => h.converges.act hg hp hw (disc_mem (h.relax ht))
    tr_lip := fun x _ _ hu ht => (h.ready.add_chord_le x hu ht).trans ((mul_le_mul_of_nonneg_right (hpow 11 (by decide)) (W.sup_nonneg w _)).trans_eq (by rw [div_eq_inv_mul]))
    tr_antilip := fun x _ _ hu ht => (h.ready.le_add_chord x hu ht).trans ((mul_le_mul_of_nonneg_right (hpow 7 (by decide)) (PVX.chord_nonneg X.toPV ..)).trans_eq (by rw [div_eq_inv_mul]))
    tr_surj := fun hy => h.ready.tr_surj hy
    tr_ne := fun hi _ ht => h.ready.tr_ne hi ht
    tr_peak := fun hi _ ht => h.ready.tr_peak hi ht
    tr_analytic := fun hi => h.ready.tr_analytic hi
    tr_seriesAt_eval := fun hi _ ht => h.add_series hi ht
    tr_gauss_eval := fun hi j => by
      have ht : w.sup (0 : Fin X.g → ℂ) < discRadius C := by simpa using h.disc_pos
      have he := h.add_series hi ht j
      rw [h.ready.zero, AW.seriesAt_zero_arg] at he
      rw [← he]
      exact (h.ready.tr_analytic hi j).hasSeries.gauss
        (fun _ hu => h.ready.add_bound hi (W.sup_lt w h.disc_pos hu) j)
    tr_form_analytic := fun hi _ _ hf => PVDisc.analytic_div_coord (X := X.toPV) (h.ready.tr_analytic hi) hf
    tr_form_seriesAt_eval := fun hi _ _ hf _ ht =>
      ((ParamsD.Budget.arcAt h ht).eval
        (PVX.regAt_comp (Inf.regAt_form_div hf (h.ready.tr_ne hi ht)) (reg_add_left X _))).seriesAt_eq
  }

end Budget

lemma adelic_budget [X.Algebraic] (hp : p.Defined alg) {x : X}
    (hx : X.Rat alg x) (hr : p.Reg x) :
    ∃ C : Slack, ∀ w, Budget (Params.system p hr) w (C.toFun w) := by
  have hs := Params.system_defined p hr (Gal.av_defined_alg X) hp hx
  exact exists_adelic_budget hr hp hx hs.mat hs.coeff

end ParamsD

theorem discKit_of [SmoothKit] [MetricKit] : DiscKit where
  local_disc p w := by
    obtain ⟨_, h⟩ := ParamsD.exists_budget (Params.system p p.reg_zero) p.reg_zero w
    exact ⟨_, h.isDisc⟩
  global_disc {X} _ {p} hp := by
    obtain ⟨C, h⟩ := ParamsD.adelic_budget hp (AVH.defined_rat_zero (Gal.av_defined_alg X)) p.reg_zero
    exact Classical.epsilon_spec (show ∃ D : Slack, ∀ w, ParamsD.Disc p w (D.toFun w)⁻¹ from
      ⟨Sl.pow C 20, fun w => by rw [Sl.pow_apply]; exact (h w).isDisc⟩)
  arc_gauss hp _ hx hr := by
    obtain ⟨C, h⟩ := ParamsD.adelic_budget hp hx hr
    refine ⟨Sl.pow C 20, fun w j => ?_⟩
    simpa only [Sl.pow_apply, ParamsD.discRadius, inv_inv] using (h w).gauss_coord j

end


theorem discKit_uncond : DiscKit :=
  @discKit_of Conjectures.Bsd.ShaAvSmoothV1.smoothKit_uncond
    Conjectures.Bsd.ShaAvCoarseShiftLaw.MetricBuild.metricKit_uncond

end Conjectures.Bsd.ShaAvDiscV1
