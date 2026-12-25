import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureC08OptimizerTheory.M22_Wave

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/BSD/RADCOM/{Pressure/TensorRect,C08/Diagonal/
   {Estimates,CapAt,NetDefs,Net,Comparison,Star}}.lean. The proof is ported
   to the C07/C08 interface and uses the kernel and optimization results in
   hengbote's verified ClosureC08OptimizerTheory collection (ea16e57a6).
   The window estimate is first proved on compactly smaller profiles. A
   mass-preserving focus and finite approximation give the limiting law. -/

noncomputable section
namespace Conjectures.Bsd
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR SeedC04 SeedC07 SeedC08
open RadcomC08Spine
open scoped Quaternion

namespace SeedC03.Coh
open Sheet SeedC03.HeckeWeil.AR MeasureTheory

variable {W : Coh} {A B : W.C.Ob} {x y : W.G.Cut}
  {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}

lemma Host.P_le_swap [W.Strict] (hx : W.Host A x) (hy : W.Host B y)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob B).full) (t : ℝ) :
    ((W.D (B * A)).restrict (· ≤ y * x)).P (p.map (· * (W.η.ob A).full)) t =
      ((W.D (A * B)).restrict (· ≤ x * y)).P (p.map ((W.η.ob A).full * ·)) t := by
  rw [← (W.isom_swap hx.bundle hy.bundle).capMono.P_le,
    Ob.map_swap_mul hx.le hy.le,p.map_map]
  congr 1
  exact Pens.ext rfl (funext fun i => (Ob.map_swap_mul le_rfl (hle i)).symm)

lemma Host.cap_swap [W.Strict] (hx : W.Host A x) (hy : W.Host B y) (t : ℝ) :
    W.cap (B * A) (y * x) t = W.cap (A * B) (x * y) t := by
  rw [← (W.isom_swap hx.bundle hy.bundle).cap, Ob.map_swap_mul hx.le hy.le]

namespace Reg

variable [W.Strict] (hx : W.Reg A x) (hy : W.Host B y)
include hx hy

lemma P_le_mul_pre (hle : ∀ i, p.tgt i ≤ (W.η.ob B).full) (t : ℝ) :
    ((W.D (A * B)).restrict (· ≤ x * y)).P (p.map ((W.η.ob A).full * ·)) t =
      ((W.D (W.pre A x * B)).restrict (· ≤ (W.η.ob (W.pre A x)).full * y)).P
        (p.map ((W.η.ob (W.pre A x)).full * ·)) t := by
  let j := ((W.η.ob A).incl x) * (W.η.ob B).id
  have h : W.CapMono (W.pre A x * B) (A * B) j := by
    have eq : j = W.η.arr (W.inc A x * B.id) := by
      rw [W.η.arr_mulT,hx.eta_inc,W.η.arr_idT]
    rw [eq]
    apply (hx.bundle.mul hy.bundle).capMono ((W.inc_on A x).mul ⟨Ob.src_id _, Ob.tgt_id _⟩) (hy.bundle.flat.mono_mul_id (W.mono_inc _ _))
    rw [Arr.im_mul,Ob.im_id]
    exact hx.saturated_inc.mul_full hy.bundle
  rw [hx.eta_pre]
  have e : j.map (((W.η.ob A).sub x).full * y) = x * y := by
    rw [Arr.map_mul_id (by simp) hy.le, Arr.map_full (by simp), Ob.im_incl hx.le]
  rw [← e, h.P_le_comap,p.map_map]
  congr 1
  refine Pens.ext rfl (funext fun i => ?_)
  change j.comap ((W.η.ob A).full * p.tgt i) = _ * p.tgt i
  rw [Arr.comap_mul_mul (by simp) (by rw [Ob.tgt_id]; exact hle i), h.mono.ker, bot_sup_eq,
    Arr.comap_full (by simp), Ob.src_incl, Ob.comap_id, inf_eq_left.mpr (hle i)]

variable [W.Metric] [W.TiltCompat] [TensorPressureTheory]

section
variable (hp : p.Nonneg) (hle : ∀ i, p.tgt i ≤ (W.η.ob B).full)
include hp hle

lemma P_le_mul_left (t : ℝ) :
    ((W.D (A * B)).restrict (· ≤ x * y)).P (p.map ((W.η.ob A).full * ·)) t =
      ∫ z, ((W.D B).restrict (· ≤ y)).P p (t + z) ∂(W.slope (W.pre A x)).μ := by
  rw [hx.P_le_mul_pre hy hle]
  exact (hx.bundle_pre.P_full_mul hy.bundle hp hle).hard hy.le t

lemma P_le_mul_le_left (t u : ℝ) :
    ((W.D (A * B)).restrict (· ≤ x * y)).P (p.map ((W.η.ob A).full * ·)) (t + u) ≤
      len x * ((W.D B).restrict (· ≤ y)).P p u + len y * W.cap A x t := by
  rw [hx.P_le_mul_left hy hp hle, ← hx.r_pre, ← hx.bundle_pre.slope_mass,
    hx.cap_eq, ← hx.bundle_pre.slope_call]
  exact (hy.bundle.good.restrict_le y).feasible.integral_P_le (fun _ h => h.2) _ _ _ _

end

lemma cap_mul_le_left (t u : ℝ) :
    W.cap (A * B) (x * y) (t + u) ≤ len y * W.cap A x t + len x * W.cap B y u := by
  rw [add_comm (_*_)]
  simpa only [cap,Deg.cap_eq_P,Pens.map_empty] using
    hx.P_le_mul_le_left hy Pens.empty_nonneg (by simp) t u

lemma cap_mul_le_right (t u : ℝ) :
    W.cap (B * A) (y * x) (t + u) ≤ len x * W.cap B y t + len y * W.cap A x u := by
  rw [hx.toHost.cap_swap hy, add_comm t, add_comm (_*_)]
  exact hx.cap_mul_le_left hy u t

end Reg
end SeedC03.Coh

namespace SeedC03.Coh
open Sheet Ob Arr Cut SeedC03.HeckeWeil.AR

class StarEst (W : Coh) : Prop where
  loss {A B f X U V} : W.Integral A B f → U ≤ V → X ≤ f.comap V → ∀ t,
    W.cap A X t - W.cap A (X ⊓ f.comap U) t ≤ W.cap B V t - W.cap B U t
  left {A B X Y} : W.Reg A X → W.Host B Y → ∀ s t,
    W.cap (A*B) (X*Y) (s+t) ≤ len Y * W.cap A X s + len X * W.cap B Y t
  right {A B X Y} : W.Host A X → W.Reg B Y → ∀ s t,
    W.cap (A*B) (X*Y) (s+t) ≤ len Y * W.cap A X s + len X * W.cap B Y t

/-- Total absolute slope of a regular cut. -/
def kFee (W : Coh) (A : W.C.Ob) (X : W.G.Cut) :=
  2 * W.cap A X 0 - W.deg A X

variable {W : Coh} {A B : W.C.Ob} {X Y : W.G.Cut}
variable [W.Core]

lemma Reg.cap_le_kFee (h : W.Reg A X) : W.cap A X 0 ≤ W.kFee A X := by
  have := h.le_cap le_rfl 0
  unfold kFee
  linarith

lemma Reg.kFee_nonneg (h : W.Reg A X) : 0 ≤ W.kFee A X :=
  (h.bundle.cap_nonneg ..).trans h.cap_le_kFee

lemma Reg.neg_le_kFee (h : W.Reg A X) : -W.deg A X ≤ W.kFee A X := by
  unfold kFee
  linarith only [h.bundle.cap_nonneg X 0]

lemma Neutral.kFee (h : W.Neutral A) (X) : W.kFee A X = -W.deg A X := by
  simp [Coh.kFee, h.cap_zero]

lemma Neutral.kFee_full (h : W.Neutral A) : W.kFee A (W.η.ob A).full = 0 := by
  rw [h.kFee, deg_full, h.eq, neg_zero]

lemma Integral.deg_loss {f} (hf : W.Integral A B f) (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.deg A X - W.deg A (X ⊓ f.comap Y) ≤ W.cap B (W.η.ob B).full 0 - W.deg B Y := by
  have h := hy.sup (hf.reg_map hx)
  linarith only [hf.map_supermod hx hy, h.le_cap h.le 0]

variable {ι : Type*} [Fintype ι] {b : ι → W.C.Ob}

lemma Reg.deg_meets_loss (hx : W.Reg A X) {f : ι → W.G.Arr} {U : ι → W.G.Cut}
    (hf : ∀ i, W.Integral A (b i) (f i)) (hu : ∀ i, W.Reg (b i) (U i)) :
    W.Reg A (meets X fun i => (f i).comap (U i)) ∧
    W.deg A X - W.deg A (meets X fun i => (f i).comap (U i)) ≤
      ∑ i, (W.cap (b i) (W.η.ob (b i)).full 0 - W.deg (b i) (U i)) := by
  classical
  rw [← meetsFin_univ]
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp [hx]
  | @insert i s hi ih =>
    rw [meetsFin_insert, Finset.sum_insert hi, add_comm]
    exact ⟨ih.1.inf ((hf i).reg_comap (hu i)), by
      linear_combination ih.2 + (hf i).deg_loss ih.1 (hu i)⟩

variable [W.StarEst]

lemma cap_meets_loss {f : ι → W.G.Arr} {U V : ι → W.G.Cut}
    (hf : ∀ i, W.Integral A (b i) (f i)) (hu : ∀ i, U i ≤ V i)
    (hv : ∀ i, X ≤ (f i).comap (V i)) (t : ℝ) :
    W.cap A X t - W.cap A (meets X (fun i => (f i).comap (U i))) t ≤
      ∑ i, (W.cap (b i) (V i) t - W.cap (b i) (U i) t) := by
  classical
  rw [← meetsFin_univ]
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [meetsFin_insert, Finset.sum_insert hi]
    have l : meetsFin X (fun i => (f i).comap (U i)) s ≤ X := meetsFin_le_self ..
    linear_combination ih + StarEst.loss (hf i) (hu i) (l.trans (hv i)) t

lemma Host.cap_mul_loss (hv : W.Host A X) {U} (hu : U ≤ X) (hy : W.Reg B Y) (t) :
    W.cap (A*B) (X*Y) t - W.cap (A*B) (U*Y) t ≤
      len Y * (W.cap A X t - W.cap A U t) + W.r A * W.kFee B Y := by
  have ub := StarEst.right hv hy t 0
  rw [add_zero] at ub
  obtain ⟨Z, hz, lz, e⟩ := hv.bundle.exists_cap U t
  have lb := (hz.mul hy).le_cap (mul_le_mul_left lz _) t
  rw [hz.deg_mul hy, Cut.len_mul hz.le hy.le] at lb
  rw [← e]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (show len X ≤ W.r A from len_mono hv.le) hy.kFee_nonneg))
  have k : 0 ≤ W.cap B Y 0 - W.deg B Y := by
    linarith only [hy.le_cap le_rfl 0]
  unfold kFee
  linear_combination ub + lb +
    mul_le_mul_of_nonneg_right (len_mono (lz.trans hu)) k +
    mul_nonneg Z.len_nonneg (hy.bundle.cap_nonneg Y 0)

lemma Clear.loss_mul (hx : W.Clear A X) (hb : W.Bundle B) :
    W.cap (A*B) (W.η.ob (A*B)).full 0 - W.deg (A*B) (X*(W.η.ob B).full) ≤
      W.r A * W.kFee B (W.η.ob B).full := by
  rw [hx.reg.deg_mul hb.reg_full, hx.eq, W.η.ob_mulT, full_mul]
  have ub := StarEst.left hx.bundle.reg_full hb.reg_full.toHost 0 0
  rw [hx.neutral.cap_zero, add_zero, mul_zero, zero_add] at ub
  have k : 0 ≤ W.cap B (W.η.ob B).full 0 - W.deg B (W.η.ob B).full := by
    linarith only [hb.reg_full.le_cap le_rfl 0]
  unfold kFee
  rw [show W.r A = len (W.η.ob A).full from rfl]
  linear_combination ub +
    mul_le_mul_of_nonneg_right (len_mono hx.le) k +
    mul_nonneg X.len_nonneg (hb.cap_nonneg (W.η.ob B).full 0)

/-! ## Two-step rectangular sum -/

namespace Reg
variable {K L M : W.G.Cut}

/-- Project modulo `K` on the first factor. -/
lemma cap_flag_proj (hk : W.Reg A K) (hl : W.Reg A L) (h : K ≤ L)
    (hm : W.Reg B M) (hy : Y ≤ M) (t : ℝ) :
    W.cap (A*B) (K*M ⊔ L*Y) t ≤ W.cap (A*B) (K*M) t +
      W.cap (W.post A K * B) (((W.η.ob A).proj K).map L * Y) t := by
  let f := (W.η.ob A).proj K * (W.η.ob B).id
  have hf : W.Integral _ _ f := hk.integral_proj.mul (W.integral_id hm.bundle)
  have l : K*M ⊔ L*Y ≤ L*M := sup_le (mul_le_mul_left h _) (mul_le_mul_right hy _)
  have m1 : K*M ≤ f.ker := by
    rw [ker_mul_id, Ob.ker_proj hk.le]
    exact mul_le_mul_right hm.le _
  have m2 := (map_mono f m1).trans_eq (map_ker _)
  have m : K*M ⊔ L*Y ≤ f.comap (((W.η.ob A).proj K).map L * Y) := by
    rw [← map_le_iff_le_comap, Arr.map_sup, le_bot_iff.mp m2, bot_sup_eq]
    · rw [map_mul_id (by simpa only [Ob.src_proj] using hl.le) (hy.trans hm.le)]
    · rw [hf.on.src]
      exact l.trans (hl.mul hm).le
  have d : (K*M ⊔ L*Y) ⊓ f.comap ⊥ ≤ K*M := by
    refine (inf_le_inf_right f.ker l).trans ?_
    rw [ker_mul_id, Ob.ker_proj hk.le, mul_inf_mul_cut hl.le hk.le hm.le le_rfl,
      inf_eq_right.mpr h, inf_eq_left.mpr hm.le]
  have p := StarEst.loss hf bot_le m t
  rw [hf.right.cap_bot, sub_zero, sub_le_iff_le_add'] at p
  exact p.trans (add_le_add (hf.left.cap_mono d t) le_rfl)

omit [W.StarEst] in
lemma cap_flag_test (hk : W.Reg A K) (hl : W.Reg A L) (h : K ≤ L)
    (hm : W.Reg B M) (hy : W.Reg B Y) (ly : Y ≤ M) (t : ℝ) :
    len M * (W.deg A K + t * len K) + len K * W.deg B M +
      (len L - len K) * (W.deg B Y + t * len Y) +
      len Y * (W.deg A L - W.deg A K) ≤
        W.cap (A*B) (K*M ⊔ L*Y) t := by
  refine le_trans ?_ (((hk.mul hm).sup (hl.mul hy)).le_cap le_rfl t)
  have d := W.supermod (hk.mul hm) (hl.mul hy)
  have l := len_val (K*M) (L*Y)
  rw [mul_inf_mul_cut hk.le hl.le hm.le hy.le, inf_eq_left.mpr h, inf_eq_right.mpr ly] at d l
  rw [hk.deg_mul hm, hl.deg_mul hy, hk.deg_mul hy] at d
  rw [Cut.len_mul hk.le hy.le, Cut.len_mul hk.le hm.le, Cut.len_mul hl.le hy.le] at l
  linear_combination d - t * l

lemma proj_bound (hk : W.Reg A K) (hl : W.Reg A L) (h : K ≤ L)
    (hy : W.Host B Y) {s t : ℝ} (ht : 0 ≤ t) :
    W.cap (W.post A K * B) (((W.η.ob A).proj K).map L * Y) t ≤
      len Y * ((W.slope (W.cell A K L)).dev s + t * (len L - len K)) +
        (len L - len K) * W.cap B Y s := by
  have hr := hk.integral_proj.reg_map hl
  have m : len (((W.η.ob A).proj K).map L) = len L - len K := by
    rw [len_map, Ob.ker_proj hk.le, gap_of_ge h]
    rw [Ob.src_proj]; exact hl.le
  have ub := StarEst.left hr hy (t-s) s
  rw [sub_add_cancel, m] at ub
  refine ub.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ Y.len_nonneg) le_rfl)
  have lip := (abs_le.mp (hr.bundle.abs_sub_cap (((W.η.ob A).proj K).map L) (t-s) (-s))).2
  have d := hk.cap_post_proj hl h (-s)
  rw [hk.eta_proj, neg_neg, ← (hk.cell hl h).slope_call] at d
  rw [m, sub_neg_eq_add, sub_add_cancel, abs_of_nonneg ht, sub_le_iff_le_add', d] at lip
  exact lip.trans (add_le_add (SLaw.call_le_dev ..) le_rfl)

omit [W.StarEst] in
lemma cap_flag_lower (hk : W.Reg A K) (hl : W.Reg A L) (h : K ≤ L)
    (hm : W.Reg B M) (hy : Y ≤ M)
    {t s e : ℝ} (ht : 0 ≤ t)
    (hobj : -e ≤ W.deg A K + t * len K)
    (hdev : (W.slope (W.cell A K L)).dev s ≤ e) :
    (len L - len K) * W.cap B Y s ≤
      W.cap (A*B) (K*M ⊔ L*Y) t + (2*e * len M + len K * W.kFee B M) := by
  have d := (abs_le.mp ((SLaw.le_dev ..).trans hdev)).1
  have b := hk.cell hl h
  rw [b.slope_moment, b.slope_mass, hk.d_cell hl h, hk.r_cell hl h] at d
  obtain ⟨Z, hz, lz, eq⟩ := hm.bundle.exists_cap Y s
  rw [← eq]
  have lb := (hk.cap_flag_test hl h hm hz (lz.trans hy) t).trans
    ((hk.mul hm).bundle.cap_mono (sup_le_sup_left (mul_le_mul_right lz _) _) t)
  have he := (SLaw.dev_nonneg ..).trans hdev
  linear_combination lb +
    mul_le_mul_of_nonneg_left d Z.len_nonneg +
    mul_le_mul_of_nonneg_left (len_mono (lz.trans hy)) he +
    mul_le_mul_of_nonneg_left hobj M.len_nonneg +
    mul_le_mul_of_nonneg_left hm.neg_le_kFee K.len_nonneg +
    mul_nonneg (mul_nonneg ht Z.len_nonneg) (sub_nonneg.mpr (len_mono h))

/-- Capacity estimate for two-step rectangular sum. -/
lemma cap_flag (hk : W.Reg A K) (hl : W.Reg A L) (h : K ≤ L)
    (hm : W.Reg B M) (hy : Y ≤ M)
    {m t s e : ℝ} (hm' : len L - len K = m) (ht : 0 ≤ t)
    (hc : W.cap A K t = 0)
    (hobj : -e ≤ W.deg A K + t * len K)
    (hdev : (W.slope (W.cell A K L)).dev s ≤ e) (he : t*m ≤ e) :
    |W.cap (A*B) (K*M ⊔ L*Y) t - m * W.cap B Y s| ≤
      2*e * len M + W.r A * W.kFee B M := by
  subst m
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (show len K ≤ W.r A from len_mono hk.le) hm.kFee_nonneg))
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨?_, hk.cap_flag_lower hl h hm hy ht hobj hdev⟩
  have ub := StarEst.left hk hm.toHost t 0
  rw [add_zero, hc, mul_zero, zero_add] at ub
  refine (hk.cap_flag_proj hl h hm hy t).trans ?_
  rw [add_comm (2*e * _), add_left_comm]
  refine add_le_add (ub.trans (mul_le_mul_of_nonneg_left hm.cap_le_kFee K.len_nonneg))
    ((hk.proj_bound (s := s) hl h ⟨hm.bundle, hy.trans hm.le⟩ ht).trans ?_)
  rw [add_comm, mul_comm (2*e), two_mul]
  have ne := (SLaw.dev_nonneg ..).trans hdev
  exact add_le_add le_rfl (mul_le_mul_of_nonneg (len_mono hy) (add_le_add hdev he)
    Y.len_nonneg (add_nonneg ne ne))

end Reg
end SeedC03.Coh

namespace SeedC03.Coh

variable (W : Coh)

/-- Capacity for `deg / q`, when `q` positive. -/
def capAt (q : ℝ) (A : W.C.Ob) (X : W.G.Cut) (w : ℝ) : ℝ :=
  W.cap A X (q*w) / q

@[simp] theorem capAt_one (A X w) :
    W.capAt 1 A X w = W.cap A X w := by simp [capAt]

theorem mul_capAt {q : ℝ} (hq : q ≠ 0) (A X w) :
    q * W.capAt q A X w = W.cap A X (q*w) :=
  mul_div_cancel₀ _ hq

end SeedC03.Coh

namespace RadcomMegaC07C08.KNet
variable {W : Coh} {G : QGroup} {ι : Type*} (N : KNet W G ι)
variable [W.Metric]

theorem le_kernel_iff {P z Y} :
    Y ≤ N.kernel P z ↔ Y ≤ N.mask ∧ ∀ i, Y ≤
      (N.arrow i).comap ((N.tape i).ker ((P i).rt z) * (W.η.ob (N.side i)).full) :=
  le_meets_iff

theorem kernel_le (P z) : N.kernel P z ≤ N.mask :=
  meets_le_self ..

theorem le_diag_iff {T L P X} :
    X ≤ N.diag T L P ↔ X ≤ L * N.mask ∧ ∀ i, X ≤
      ((W.η.ob T.obj).id * N.arrow i).comap
        (KernelExt.diag T (N.tape i) (P i) * (W.η.ob (N.side i)).full) :=
  le_meets_iff

theorem diag_le (T L P) : N.diag T L P ≤ L * N.mask :=
  meets_le_self ..

end RadcomMegaC07C08.KNet

namespace RadcomMegaC07C08.KNet
open Sheet Cut Ob Arr

variable {W : Coh} {G : QGroup} {ι : Type*}
variable (N : KNet W G ι) (T : Kernel W G)

/-- Lifted arrow in diagonal and window constraints. -/
def ar (i : ι) : W.G.Arr := (W.η.ob T.obj).id * N.arrow i

/-- Window: using rectangles instead of diagonals. -/
def win (L : W.G.Cut) (F : Profile G) (P : ι → Profile G) (z : Z G) : W.G.Cut :=
  meets (L * N.mask) fun i =>
    (N.ar T i).comap (KernelExt.rect T (N.tape i) F ((P i).rt z) * (W.η.ob (N.side i)).full)

variable (L : W.G.Cut) (F : Profile G) (P : ι → Profile G) (z : Z G)

theorem diag_eq :
    N.diag T L P = SeedC03.meets (L * N.mask) fun i =>
      (N.ar T i).comap (KernelExt.diag T (N.tape i) (P i) * (W.η.ob (N.side i)).full) := rfl

variable [W.Metric]

theorem win_le : N.win T L F P z ≤ L * N.mask := meets_le_self ..

theorem diag_le_win {Q : ι → Profile G}
    (h : ∀ i, KernelExt.diag T (N.tape i) (P i) ≤ KernelExt.rect T (N.tape i) F ((Q i).rt z)) :
    N.diag T L P ≤ N.win T L F Q z :=
  meets_mono le_rfl fun i => comap_mono _ (mul_le_mul_left (h i) _)

open Filter Topology in
theorem tendsto_diag {α : Type*} [Finite ι] {l : Filter α} {p : α → ι → Profile G}
    (h : ∀ i, Tendsto (fun t => KernelExt.diag T (N.tape i) (p t i)) l (𝓝 (KernelExt.diag T (N.tape i) (P i)))) :
    Tendsto (fun t => N.diag T L (p t)) l (𝓝 (N.diag T L P)) :=
by
  unfold diag
  refine SeedC03._tendsto_meets tendsto_const_nhds (fun i => ?_)
  exact
    ((continuous_comap _).tendsto _).comp ((h i).mul tendsto_const_nhds)

namespace Basic

variable {N T} (h : N.Basic)
include h

theorem kernel_full : N.kernel P z ≤ (W.η.ob N.obj).full :=
  (N.kernel_le ..).trans h.mask.le

variable [W.Strict]

omit [W.Metric] in
theorem ar (hb : W.Bundle T.obj) (i : ι) :
    W.Integral (T.obj * N.obj) (T.obj * (N.tape i).obj * N.side i) (N.ar T i) := by
  rw [mul_assoc]
  exact (W.integral_id hb).mul (h.arrow i)

omit [W.Metric] in
theorem pull_rect (ht : T.Basic) (i : ι) (Q : Profile G) :
    (N.ar T i).comap (KernelExt.rect T (N.tape i) F Q * (W.η.ob (N.side i)).full) =
      (W.η.ob T.obj).cross (W.η.ob N.obj) (T.ker F)
        ((N.arrow i).comap ((N.tape i).ker Q * (W.η.ob (N.side i)).full)) := by
  have tgt : (N.arrow i).tgt = W.η.ob (N.tape i).obj * W.η.ob (N.side i) := by
    rw [(h.arrow i).on.tgt, W.η.ob_mulT]
  rw [KNet.ar, show KernelExt.rect T (N.tape i) F Q =
      (W.η.ob T.obj).cross (W.η.ob (N.tape i).obj) (T.ker F) ((N.tape i).ker Q) from rfl,
    ← cross_bot_right (_ * _) _ (Ob.cross ..),
    cross_assoc, cross_bot_right, ← tgt,
    comap_id_mul_cross (ht.ker_le F) _, (h.arrow i).on.src]
  rw [tgt]
  exact mul_le_full ((h.tape i).ker_le Q) le_rfl

/-- Window is a two-step rectangular sum. -/
theorem win_eq (ht : T.Basic) (hl : L ≤ (W.η.ob T.obj).full) :
    N.win T L F P z =
      (L ⊓ T.ker F) * N.mask ⊔ L * N.kernel P z := by
  suffices N.win T L F P z =
      L * N.mask ⊓ (W.η.ob T.obj).cross (W.η.ob N.obj) (T.ker F) (N.kernel P z) by
    rw [this, mul_inf_cross hl (ht.ker_le F) h.mask.le (h.kernel_full P z),
      inf_eq_right.mpr (N.kernel_le P z)]
  rw [kernel, show RadcomMegaC07C08.meets N.mask _ = SeedC03.meets N.mask _ from rfl, cross_meets_right (ht.ker_le F) h.mask.le,
      ← meets_inf_left, inf_eq_left.mpr]
  · simp only [win, h.pull_rect F ht]
    rfl
  · exact (mul_le_mul_left hl _).trans le_sup_right
  · intro i
    rw [← (h.arrow i).on.src]
    exact comap_le_full ..

end Basic
end RadcomMegaC07C08.KNet

local instance optimizerCore : SeedC03.C08.CoreTheory :=
  SeedC03.C08.CoreTasks.coreTheory
    RadcomC08Spine.Rotor.atlas_task
    RadcomC08Spine.Rotor.passage_provider
    SeedC03.Rotor.audit_task
    SeedC03.actionTask
    RadcomC08Spine.Rotor.FusionProof.provide
    RadcomC08Spine.Rotor.KernelProof.provide
    RadcomC08Spine.Rotor.GainProof.provide
    SeedC03.C08.CoreTasks.focus

local instance optimizerSections : SeedC03.C08.SectionTheory :=
  @SeedC03.C08.sectionTheory optimizerCore SeedC03.tensorPressureTheory


local instance starTensor : SeedC03.TensorPressureTheory := SeedC03.tensorPressureTheory

open RadcomMegaC07C08
open Filter Profile Topology Sheet.Cut

local instance optimizerService : SeedC03.C09.SoftHard.Service.{0} :=
  SeedC03.C09.SoftHard.service

private lemma capAt_bridge (W : Coh) (q : ℝ) (A : W.C.Ob) (X : W.G.Cut) (t : ℝ) :
    cohCapAt W q A X t = W.capAt q A X t := rfl

private lemma reduce_diag {W : Coh} [W.Metric] {G : QGroup} (T S : Kernel W G)
    {P F H : Profile G} (h : P.Rect F H) :
    KernelExt.diag T S P ≤ KernelExt.rect T S F H := by
  unfold KernelExt.diag
  exact ciInf_le (f := fun b : KernelExt.ProfileBox P => KernelExt.rect T S b.left b.right)
    ⟨⊥, by rintro _ ⟨b, rfl⟩; exact bot_le⟩ ⟨F, H, h⟩

section
variable {W : Coh} {G : QGroup} {ι : Type*} [Fintype ι]

section
namespace RadcomMegaC07C08.KNet

def sideFee (N : KNet W G ι) : ℝ :=
  ∑ i, W.r (N.tape i).obj * W.kFee (N.side i) (W.η.ob (N.side i)).full

def kFee (N : KNet W G ι) : ℝ :=
  W.kFee N.obj N.mask + N.sideFee

variable [W.Core] {N : KNet W G ι}

theorem kFee_of_neutral (h : W.Neutral N.obj) (hs : ∀ i, W.Neutral (N.side i)) :
    N.kFee = - W.deg N.obj N.mask := by
  simp [kFee, sideFee, h.kFee, (hs _).kFee_full]

theorem Basic.sideFee_nonneg (h : N.Basic) : 0 ≤ N.sideFee :=
  Finset.sum_nonneg fun i _ => mul_nonneg (W.r_nonneg _) (h.side i).reg_full.kFee_nonneg

theorem Basic.sideFee_le (h : N.Basic) : N.sideFee ≤ N.kFee :=
  le_add_of_nonneg_left h.mask.kFee_nonneg

theorem Basic.maskFee_le (h : N.Basic) : W.kFee N.obj N.mask ≤ N.kFee :=
  le_add_of_nonneg_right h.sideFee_nonneg

theorem Basic.kFee_nonneg (h : N.Basic) : 0 ≤ N.kFee :=
  h.sideFee_nonneg.trans h.sideFee_le

end RadcomMegaC07C08.KNet

/-- Availability of a focus of fixed mass while varying z. -/
def RadcomC08Spine.Kernel.Focuses (T : Kernel W G) (L : W.G.Cut) (l : Filter (Z G)) : Prop :=
  0 < len L → ∀ ε : ℝ, 0 < ε →
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ z in l, ∃ F, T.GoodFocus F z L ε ∧ F.mass = m

end

variable  [RectangleTheory] [W.Core] [W.Scaled] [W.StarEst]
variable {T : Kernel W G} {R : Rotor W G} [R.Law] [HasTapes R] (ht : T.Normal R)
variable {L : W.G.Cut} {P Q : ι → Profile G}

/-- The two-way rectangle comparisons at an admissible thin test. -/
structure Ready (R : Rotor W G) (T : Kernel W G) (p q : Profile G) (δ : ℝ) : Prop where
  le {F z} (hh : Profile.ThinAt F z δ) (S) :
    KernelExt.diag T S p ≤ KernelExt.rect T S F (q.rt z)
  cut {F z} (hh : Profile.ThinAt F z δ) (hl : F.Lsc) {S : Kernel W G} (hs : S.Input R) :
    let U := KernelExt.rect T S F (p.rt z)
    W.cap (T.obj*S.obj) (U ⊓ KernelExt.diag T S q) F.comass =
      W.cap (T.obj*S.obj) U F.comass

include ht

lemma eventually_ready {p q : Profile G} (hp : p.Lsc) (hq : q.Lsc) (h : q.CompactlyBelow p) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Ready R T p q δ := by
  obtain ⟨a, ha, ha'⟩ := h.thin_rect hp
  obtain ⟨b, hb, hb'⟩ := (RectangleTheory.spec R).cutter hp hq h
  filter_upwards [Ioc_mem_nhdsGT ha, Ioc_mem_nhdsGT hb] with δ hd hd'
  refine ⟨fun hh S => reduce_diag T S (ha' (hh.mono hd.2)), ?_⟩
  intro F z hh hl S hs
  have hh' : (F.rt z⁻¹).ThinAt 1 b := by simpa using (hh.mono hd'.2).rt z⁻¹
  have k := congrArg (z.R * ·) (hb' ⟨ht.toInput, ht.unit⟩ hs (hl.rt _) hh' z)
  dsimp only at k ⊢
  simp only [capAt_bridge] at k
  rw [W.mul_capAt z.R_pos.ne', W.mul_capAt z.R_pos.ne', ← comass_rt, rt_rt,
      inv_mul_cancel, rt_one] at k
  exact k

namespace RadcomMegaC07C08.KNet.Input
variable {N : KNet W G ι} (h : N.Input R)
variable {z : Z G} {δ : ℝ} {F : Profile G} (hf : T.GoodFocus F z L δ)

include h

include hf in
lemma cap_win (P : ι → Profile G) :
    |W.cap (T.obj*N.obj) (N.win T L F P z) F.comass -
      F.mass * W.cap N.obj (N.kernel P z) (z.R * len L)| ≤
      2 * (δ * z.R * F.mass) * len N.mask + W.r T.obj * N.kFee := by
  rw [h.win_eq _ _ _ _ ht.toBasic hf.mask.le]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.maskFee_le (W.r_nonneg _)))
  refine (hf.mask.inf hf.reg).cap_flag hf.mask inf_le_left h.mask (N.kernel_le ..)
    (by rw [hf.rank, sub_sub_cancel]) hf.comass_pos.le ?_ hf.objective hf.dev
    (mul_le_mul_of_nonneg_right hf.comass_le hf.mass_pos.le)
  exact le_antisymm (hf.mask.bundle.cap_le_iff.mpr fun _ hy l =>
    ht.nonpos hf.lsc hy (l.trans inf_le_right)) (hf.mask.bundle.cap_nonneg ..)

lemma cap_diag_raw (P : ι → Profile G) (hl : W.Reg T.obj L)
    {e t : ℝ} (he : 0 ≤ e) (hc : - W.deg T.obj L ≤ e) (ht' : 0 ≤ t) :
    |W.cap (T.obj*N.obj) (N.diag T L P) t - t * len (N.diag T L P)| ≤
      e * len N.mask + W.r T.obj * N.kFee := by
  have l : len L ≤ W.r T.obj := len_mono hl.le
  have b := (hl.mul h.mask).bundle
  rw [abs_sub_le_iff]
  constructor
  · have ub := Coh.StarEst.left hl h.mask.toHost 0 0
    rw [add_zero, ht.neutral.cap_zero, mul_zero, zero_add] at ub
    have k := b.antitone_sub_cap (N.diag T L P) ht'
    simp only [zero_mul, sub_zero] at k
    refine k.trans ((b.cap_mono (N.diag_le ..) _).trans (ub.trans ?_))
    refine le_add_of_nonneg_of_le (mul_nonneg he N.mask.len_nonneg) ?_
    exact mul_le_mul_of_nonneg l (h.mask.cap_le_kFee.trans h.maskFee_le)
      L.len_nonneg h.kFee_nonneg
  · have cl (i : ι) := (RectangleTheory.spec R).clear_diag ht.toInput (h.input i) (P i)
    obtain ⟨reg, d⟩ := (hl.mul h.mask).deg_meets_loss (h.ar hl.bundle)
      (fun i => (cl i).reg.mul (h.side i).reg_full)
    rw [← N.diag_eq] at reg d
    replace d : _ ≤ W.r T.obj * N.sideFee := d.trans (by
      rw [sideFee, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc, ← W.r_mul]
      exact (cl i).loss_mul (h.side i))
    rw [hl.deg_mul h.mask] at d
    rw [kFee]
    linear_combination d + reg.le_cap le_rfl t + mul_le_mul_of_nonneg_right hc N.mask.len_nonneg +
      mul_le_mul_of_nonneg l h.mask.neg_le_kFee L.len_nonneg h.mask.kFee_nonneg

include hf

lemma cap_diag (P : ι → Profile G) :
    |W.cap (T.obj*N.obj) (N.diag T L P) F.comass -
      z.R * F.mass * len (N.diag T L P)| ≤
      (1+W.r T.obj) * (δ * z.R * F.mass) * len N.mask + W.r T.obj * N.kFee := by
  have he := mul_nonneg (mul_nonneg hf.thin.nonneg z.R_pos.le) hf.mass_pos.le
  have l := len_mono (N.diag_le T L P)
  rw [Cut.len_mul hf.mask.le h.mask.le] at l
  replace l : _ ≤ W.r T.obj * len N.mask :=
    l.trans (mul_le_mul_of_nonneg_right (len_mono hf.mask.le) N.mask.len_nonneg)
  refine (abs_sub_le _ (F.comass * len (N.diag T L P)) _).trans ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (N.diag T L P).len_nonneg]
  refine (add_le_add (h.cap_diag_raw ht P hf.mask he hf.cost hf.comass_pos.le)
    (mul_le_mul hf.comass_close l (N.diag T L P).len_nonneg he)).trans ?_
  exact le_of_eq (by ring)

lemma win_le_diag (hr : ∀ i, Ready R T (P i) (Q i) δ) :
    W.cap (T.obj*N.obj) (N.win T L F P z) F.comass -
      W.cap (T.obj*N.obj) (N.diag T L Q) F.comass ≤ W.r T.obj * N.kFee := by
  let U i := KernelExt.rect T (N.tape i) F ((P i).rt z)
  let D i := KernelExt.diag T (N.tape i) (Q i)
  let s i := (W.η.ob (N.side i)).full
  let C i := (N.ar T i).comap ((U i ⊓ D i) * s i)
  have hv (i) : N.win T L F P z ≤ (N.ar T i).comap (U i * s i) := meets_le _ _ i
  have hu (i) : (U i ⊓ D i) * s i ≤ U i * s i := mul_le_mul_left inf_le_left _
  have le : SeedC03.meets (N.win T L F P z) C ≤ N.diag T L Q := by
    refine meets_mono (N.win_le ..) fun i => ?_
    exact Sheet.Arr.comap_mono _ (mul_le_mul_left inf_le_right _)
  have b := hf.mask.bundle
  refine (sub_le_sub_left ((b.mul h.mask.bundle).cap_mono le _) _).trans
    ((Coh.cap_meets_loss (h.ar b) hu hv _).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.sideFee_le (W.r_nonneg _))
  rw [sideFee, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have host : W.Host (T.obj*(N.tape i).obj) (U i) := by
    refine ⟨b.mul (h.tape i).neutral.bundle, ?_⟩
    rw [W.η.ob_mulT]
    exact sup_le (mul_le_full hf.reg.le le_rfl) (mul_le_full le_rfl ((h.tape i).ker_le _))
  refine (host.cap_mul_loss inf_le_left (h.side i).reg_full _).trans ?_
  have e : W.cap _ (U i ⊓ D i) _ = W.cap _ (U i) _ :=
    (hr i).cut hf.thin hf.lsc (h.input i)
  rw [e, sub_self, mul_zero, zero_add, W.r_mul, mul_assoc]

lemma compare (hr : ∀ i, Ready R T (P i) (Q i) δ) {ε : ℝ}
    (he : (3 + W.r T.obj) * δ ≤ ε) :
    let E := ε * len N.mask + (3 * W.r T.obj / F.mass) * (N.kFee / z.R)
    W.capAt z.R N.obj (N.kernel P z) (len L) ≤ len (N.diag T L Q) + E ∧
    len (N.diag T L P) ≤ W.capAt z.R N.obj (N.kernel Q z) (len L) + E := by
  have pos := mul_pos hf.mass_pos z.R_pos
  have err := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he N.mask.len_nonneg) pos.le
  have eq : (F.mass * z.R) * ((3 * W.r T.obj / F.mass) * (N.kFee / z.R)) =
      3 * W.r T.obj * N.kFee := by
    rw [div_mul_div_comm, mul_div_cancel₀ _ pos.ne']
  dsimp only
  constructor
  · apply le_of_mul_le_mul_left _ pos
    rw [mul_add, mul_add, eq, mul_assoc F.mass, W.mul_capAt z.R_pos.ne']
    linear_combination (abs_sub_le_iff.mp (h.cap_win ht hf P)).2 +
      h.win_le_diag ht hf hr + (abs_sub_le_iff.mp (h.cap_diag ht hf Q)).1 + err
  · apply le_of_mul_le_mul_left _ pos
    rw [mul_add, mul_add, eq, mul_assoc F.mass _ (W.capAt ..), W.mul_capAt z.R_pos.ne']
    have l := N.diag_le_win T L F P z fun i => (hr i).le hf.thin _
    linear_combination (abs_sub_le_iff.mp (h.cap_diag ht hf P)).2 +
      (hf.mask.bundle.mul h.mask.bundle).cap_mono l F.comass +
      (abs_sub_le_iff.mp (h.cap_win ht hf Q)).1 + err +
      mul_nonneg (W.r_nonneg T.obj) h.kFee_nonneg

end RadcomMegaC07C08.KNet.Input

theorem RadcomC08Spine.Kernel.Normal.compare {l : Filter (Z G)}
    (hf : T.Focuses L l)
    (hP : ∀ i, (P i).Lsc) (hQ : ∀ i, (Q i).Lsc) (hpq : ∀ i, (Q i).CompactlyBelow (P i))
    {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ z in l, ∀ {N : KNet W G ι}, N.Input R →
      let E := ε * len N.mask + A * (N.kFee / z.R)
      W.capAt z.R N.obj (N.kernel P z) (len L) ≤ len (N.diag T L Q) + E ∧
      len (N.diag T L P) ≤ W.capAt z.R N.obj (N.kernel Q z) (len L) + E := by
  rcases L.len_nonneg.eq_or_lt with e | e
  · refine ⟨1, zero_le_one, Eventually.of_forall fun z N h => ?_⟩
    have eq (P) : len (N.diag T L P) = 0 := by
      rw [Cut.len_eq_zero, ← le_bot_iff]
      refine (N.diag_le ..).trans ?_
      rw [Cut.len_eq_zero.mp e.symm, bot_mul_cut]
    simp only [eq, zero_add, one_mul, ← e, Coh.capAt, mul_zero]
    have b := h.mask.bundle
    have nn := mul_nonneg he.le N.mask.len_nonneg
    exact ⟨le_add_of_nonneg_of_le nn (div_le_div_of_nonneg_right
        ((b.cap_mono (N.kernel_le ..) _).trans (h.mask.cap_le_kFee.trans h.maskFee_le))
        z.R_pos.le),
      le_add_of_nonneg_of_le (div_nonneg (b.cap_nonneg ..) z.R_pos.le)
        (add_nonneg nn (div_nonneg h.kFee_nonneg z.R_pos.le))⟩
  · have hr : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, Ready R T (P i) (Q i) δ :=
      eventually_all.mpr fun i => eventually_ready ht (hP i) (hQ i) (hpq i)
    have nw := W.r_nonneg T.obj
    have nw' : 0 < 3 + W.r T.obj := by positivity
    obtain ⟨δ, hr, hd, he'⟩ := (hr.and (Ioc_mem_nhdsGT (div_pos he nw'))).exists
    obtain ⟨m, hm, h⟩ := hf e δ hd
    refine ⟨3 * W.r T.obj / m, by positivity, ?_⟩
    filter_upwards [h] with z hz N hN
    obtain ⟨F, hF, rfl⟩ := hz
    exact hN.compare ht hF hr ((le_div_iff₀' nw').mp he')

end

universe u

section

variable  {W : Coh} [W.Core]

local instance : W.StarEst where
  left x y := x.cap_mul_le_left y
  right x y := y.cap_mul_le_right x
  loss f l h :=
    f.cap_loss ((Arr.map_le_iff_le_comap (h.trans (Arr.comap_le_full ..))).mpr h) l

variable [AlgebraTheory]   [RectangleTheory] [W.Scaled]
variable {G : QGroup} {R : Rotor W G} [R.Law] [HasTapes R] {T : Kernel W G}
variable (ht : T.Normal R)

/-! ## Restoring profiles -/

namespace RadcomMegaC07C08.KNet
variable {ι : Type u} [Fintype ι] {P Q : ι → Profile G} {N : KNet W G ι}

def energy (N : KNet W G ι) (P : ι → Profile G) (t : ℝ) :=
  ∑ i, W.r (N.side i) * W.cap (N.tape i).obj ((N.tape i).ker (P i)) t

namespace Input
variable (h : N.Input R)
include h

lemma loss (hpq : ∀ i, Q i ≤ P i) (z : Z G) (t : ℝ) :
    W.capAt z.R N.obj (N.kernel Q z) t - W.capAt z.R N.obj (N.kernel P z) t ≤
      N.energy Q t - N.energy P t + N.kFee / z.R := by
  apply le_of_mul_le_mul_left _ z.R_pos
  rw [mul_sub, W.mul_capAt z.R_pos.ne', W.mul_capAt z.R_pos.ne',
      mul_add, mul_div_cancel₀ _ z.R_pos.ne']
  let U i := (N.tape i).ker ((P i).rt z) * (W.η.ob (N.side i)).full
  have l i := (h.tape i).ker_anti (rt_mono (hpq i) z)
  have ub := Coh.cap_meets_loss (U := U) h.arrow
    (fun i => mul_le_mul_left (l i) _) (N.le_kernel_iff.mp le_rfl).2 (z.R * t)
  have le : SeedC03.meets (N.kernel Q z) (fun i => (N.arrow i).comap (U i)) ≤ N.kernel P z :=
    meets_mono (N.kernel_le ..) fun _ => le_rfl
  refine (sub_le_sub_left (h.mask.bundle.cap_mono le _) _).trans (ub.trans ?_)
  refine le_trans ?_ (add_le_add le_rfl h.sideFee_le)
  unfold energy sideFee
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine ((h.input i).core _).visible.toHost.cap_mul_loss
    (l i) (h.side i).reg_full (z.R*t) |>.trans ?_
  rw [← (h.input i).tr_ker, ← (h.input i).tr_ker,
      ((h.input i).core _).cap_tr, ((h.input i).core _).cap_tr,
      ← mul_sub, ← mul_sub, mul_left_comm]
  exact le_rfl

include ht

lemma approx (hp : ∀ i, (P i).Lsc) (L : W.G.Cut) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : ι → Profile G, (∀ i, (Q i).Lsc) ∧ (∀ i, (Q i).CompactlyBelow (P i)) ∧
      len (N.diag T L Q) < len (N.diag T L P) + ε ∧
      N.energy Q (len L) < N.energy P (len L) + ε := by
  choose q hq using fun i => (hp i).exhaust
  let Q n i := q i n
  have a := N.tendsto_diag (p := Q) T L P fun i =>
    (AlgebraTheory.diag_algebra ht.toBasic (h.tape i)).tendsto (hq i).lsc (hq i).mono (hq i).pointwise
  have b : Tendsto (fun n => N.energy (Q n) (len L)) atTop (𝓝 (N.energy P (len L))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_
    exact (h.tape i).neutral.bundle.tendsto_cap
      (((h.tape i).continuous_ker.tendsto _).comp (hq i).tendsto)
      (Eventually.of_forall fun n => (h.tape i).ker_anti ((hq i).below n).le)
      tendsto_const_nhds
  obtain ⟨n, ha, hb⟩ :=
    ((((ContinuousLen.continuous_len.tendsto _).comp a).eventually (gt_mem_nhds (lt_add_of_pos_right _ he))).and
      (b.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)))).exists
  exact ⟨Q n, fun i => (hq i).lsc n, fun i => (hq i).below n, ha, hb⟩

lemma restore {l : Filter (Z G)} {L : W.G.Cut}
    (hf : T.Focuses L l) (hp : ∀ i, (P i).Lsc)
    (htend : Tendsto (fun z => N.kFee / z.R) l (𝓝 0)) :
    Tendsto (fun z => W.capAt z.R N.obj (N.kernel P z) (len L)) l
      (𝓝 (len (N.diag T L P))) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε/4 := by positivity
  obtain ⟨Q, hq, hpq, hr, hc⟩ := h.approx ht hp L he'
  have nn := N.mask.len_nonneg
  obtain ⟨δ, hd, b⟩ : ∃ δ, 0 < δ ∧ δ * len N.mask ≤ ε/4 :=
    ⟨_, div_pos he' (show 0 < len N.mask + 1 by positivity),
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (by positivity)).trans (div_mul_cancel₀ _ (by positivity)).le⟩
  obtain ⟨A, -, ha⟩ := ht.compare hf hp hq hpq hd
  have k := htend.const_mul A
  rw [mul_zero] at k
  filter_upwards [ha, k.eventually (gt_mem_nhds he'), htend.eventually (gt_mem_nhds he')]
    with z hz hu hv
  obtain ⟨h1, h2⟩ := hz h
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · linarith only [h1, hr, b, hu, he]
  · linarith only [h.loss (fun i => (hpq i).le) z (len L), h2, hc, b, hu, hv]

end Input
end RadcomMegaC07C08.KNet

namespace RadcomC08Spine.Kernel.Normal
include ht

variable [OptimizerTheory]

lemma unmasked (l : Filter (Z G)) : T.Focuses (W.η.ob T.obj).full l := by
  letI := SeedC08.CoreAction.mesh_scaling R
  intro hp ε he
  obtain ⟨F, hF⟩ := ht.exists_focus (hp.trans_eq ht.rank_eq) 1 ε he
  refine ⟨F.mass, hF.mass_pos, Eventually.of_forall fun z => ⟨F.rt z, hF.tr_one ht.toInput z, mass_rt ..⟩⟩

lemma masked {P : Profile G} (hp : P.Lsc) (hr : W.Reg T.obj (T.ker P)) :
    T.Focuses (T.ker P) (Filter.map Z.tau atTop) := by
  letI := SeedC08.CoreAction.mesh_scaling R
  intro h ε he
  rw [ht.len_eq, lt_max_iff, or_iff_left (lt_irrefl _), sub_pos] at h
  obtain ⟨F, hF, late⟩ := ht.exists_focus_mask h hp hr 1 ε he
  refine ⟨F.mass, hF.mass_pos, eventually_map.mpr ?_⟩
  filter_upwards [late] with n hn
  refine ⟨F.rt (Z.tau n), ?_, mass_rt ..⟩
  simpa [ht.tr_ker, Z.tau_neg, rt_rt] using hn.tr ht.toInput (ht.core _) (Z.tau n)

lemma spec : StarSpec.{u} T R where
  late {L} hl hr ι _ N hN P hP := by
    let := Fintype.ofFinite ι
    have t := hN.restore ht (ht.masked hl hr) hP
    rw [tendsto_map'_iff, tendsto_map'_iff] at t
    exact t (tendsto_const_nhds.div_atTop Real.tendsto_exp_atTop)
  clear {ι} _ N hN hc P hp z := by
    let := Fintype.ofFinite ι
    have c : N.kFee = 0 := by
      rw [KNet.kFee_of_neutral hc.mask.neutral hc.side, hc.mask.eq, neg_zero]
    have t := hN.restore ht (ht.unmasked (pure z)) hp (by simp only [c, zero_div]; exact tendsto_const_nhds)
    rw [show len (W.η.ob T.obj).full = T.width from ht.rank_eq] at t
    exact tendsto_nhds_unique (tendsto_pure_nhds ..) t
  uniform {ι} _ P Q hp hq hpq ε he := by
    let := Fintype.ofFinite ι
    obtain ⟨A, ha, h⟩ := ht.compare (ht.unmasked ⊤) hp hq hpq he
    rw [show len (W.η.ob T.obj).full = T.width from ht.rank_eq, eventually_top] at h
    refine ⟨A, ha, fun {N} hn hne hs z => ?_⟩
    simpa only [capAt_bridge, KNet.kFee_of_neutral hne hs, neg_div, mul_neg, sub_eq_add_neg] using h z hn

end RadcomC08Spine.Kernel.Normal
end

end Conjectures.Bsd
end

theorem Conjectures.Bsd.ClosureC08StarTheory : (∀ [Conjectures.Bsd.RadcomMegaC07C08.TensorPressureTheory] [Conjectures.Bsd.RadcomMegaC07C08.AlgebraTheory] [Conjectures.Bsd.RadcomMegaC07C08.CoreTheory] [Conjectures.Bsd.RadcomMegaC07C08.SectionTheory] [Conjectures.Bsd.RadcomMegaC07C08.RectangleTheory] [Conjectures.Bsd.RadcomC08Spine.OptimizerTheory], Conjectures.Bsd.RadcomMegaC07C08.StarTheory.{0}) := by
  intro tensor algebra core sections rectangles optimizer
  constructor
  intro W _ _ G R _ _ T h
  have hT : Conjectures.Bsd.RadcomC08Spine.Kernel.Normal T R := ⟨h.toInput, h.unit⟩
  exact hT.spec
