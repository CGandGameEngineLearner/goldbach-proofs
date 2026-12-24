import Mathlib
import Conjectures.Bsd.ClosureExportShaPackA
import Conjectures.Bsd.ClosureShaTensorization
import Conjectures.Bsd.ClosureShaThermalPacking.Localization

/-!
Adapted from OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Upstream files under lean/OAI/NumberTheory/ShaFiniteness.
SPDX-License-Identifier: Apache-2.0. See repository LICENSE.
This port uses the approved Pack A data and the verified block algebra.
The geometric level model replaces the fixed numerical powers.
The scale estimates are proved directly. Each source module is marked below.
-/

noncomputable section

open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
open Conjectures.Bsd.ShaPackA

/- Tangent/Gate -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}

namespace Bin
variable (b : Bin D) (n : ℕ) {U : L}

def gate (U : L) := b.I.res (D.copy (b.j n) U)

lemma gate_mem (U : L) : b.gate n U ∈ b.I := b.I.res_mem _

@[simp] lemma gate_bot : b.gate n ⊥ = b.I.fst := by simp [gate]
@[simp] lemma gate_top : b.gate n ⊤ = b.I.snd := by simp [gate]

lemma gate_mono : Monotone (b.gate n) :=
  b.I.res_mono.comp (D.copy _).toOrderIso.monotone

lemma gate_box (hu : U ∈ D.base) {k} (h : n < k) : b.gate n U ∈ D.box (b.j k) :=
  (D.box _).sup_mem (b.left _) ((D.box _).inf_mem
    (D.single_box (b.inc h) (D.copy_on_base hu _)) (b.right _))

lemma disjoint : Disjoint (Set.Iio (b.j n)) {b.j n} := by simp

lemma factor (l) {I : Seg L} (hl : I.fst ∈ D.box (b.j n)) (hr : I.snd ∈ D.box (b.j n))
    (hu : U ∈ D.base) :
    b.X.μ l (I.res (D.copy (b.j n) U)) - b.X.μ l I.fst = I.d (b.X.μ l) * len U := by
  rw [← (D.copy (b.j n)).len_eq U]
  exact mass_res D.S (b.disjoint n) (b.supp n l) hl hr
    (D.copy_on_base hu _) (b.X.cap l) (α_ne p l)

lemma m_gate (hu : U ∈ D.base) (l) :
    b.m l (b.gate n U) = b.m l b.I.snd * len U :=
  b.factor n l (b.left n) (b.right n) hu

lemma charge_gate (hu : U ∈ D.base) :
    b.charge (b.gate n U) = b.charge b.I.snd * len U := by
  simp only [charge, g_eq, b.m_gate n hu, ← Finset.expect_mul, ← sub_mul]
  rw [mul_div_right_comm]

end Bin

namespace Frame
variable (r : Frame D) (n : ℕ) {U V : L}

lemma lim_gate (hu : U ∈ D.base) :
    Tendsto (fun b => b.charge (b.gate n U)) r.u (𝓝 0) := by
  simp_rw [Bin.charge_gate _ n hu]
  simpa using r.lim_right.mul_const (len U)

end Frame

namespace Model
variable (D)

omit [Fintype ι]

def hull (U : L) := sInf {V | V ∈ D.base ∧ U ≤ V}

lemma hull_mem (U) : D.hull U ∈ D.base :=
  D.base.sInfClosed' (fun _ h => h.1)

lemma hull_eq {U} (hu : U ∈ D.base) : D.hull U = U :=
  le_antisymm (sInf_le (show _ ∈ {V | V ∈ D.base ∧ U ≤ V} from ⟨hu,le_rfl⟩))
    (le_sInf fun _ h => h.2)

lemma hull_mono : Monotone D.hull := fun _ _ h =>
  sInf_le_sInf fun _ hv => ⟨hv.1, h.trans hv.2⟩

end Model

namespace Frame
variable (r : Frame D) (n : ℕ) {U V : L}

def gate (U : L) : r.Tan where
  val b := b.gate n (D.hull U)
  mem b := b.gate_mem ..
  depth := (eventually_gt_atTop n).mono fun _ h b => b.gate_box n (D.hull_mem U) h
  finite := ⟨_, r.lim_gate n (D.hull_mem U)⟩

lemma val_gate (hu : U ∈ D.base) (b) : (r.gate n U).val b = b.gate n U :=
  congrArg (b.gate n) (D.hull_eq hu)

lemma gate_mono : Monotone (r.gate n) :=
  fun _ _ h b => b.gate_mono n (D.hull_mono h)

@[simp] lemma gate_bot : r.gate n ⊥ = ⊥ := by
  apply Tan.ext; funext b; rw [r.val_gate n D.base.bot_mem, Bin.gate_bot, Tan.val_bot]

@[simp] lemma gate_top : r.gate n ⊤ = ⊤ := by
  apply Tan.ext; funext b; rw [r.val_gate n D.base.top_mem, Bin.gate_top, Tan.val_top]

@[simp] lemma h_gate (U) : r.h (r.gate n U) = 0 :=
  (r.lim_gate n (D.hull_mem U)).limUnder_eq

lemma ν_gate (l) (hu : U ∈ D.base) :
    r.ν l (r.gate n U) = r.ν l ⊤ * len U := by
  refine ultr_eq (r.lim_ν _ _) ((r.lim_ν _ _).mul_const _) fun b => ?_
  rw [r.val_gate n hu, b.m_gate n hu, Tan.val_top]

def Early (I : Seg r.Tan) := ∀ b,
  (r.raw I b).fst ∈ D.box (b.j n) ∧ (r.raw I b).snd ∈ D.box (b.j n)

lemma eventually_early (I : Seg r.Tan) : ∀ᶠ n in atTop, r.Early n I :=
  (I.fst.depth.and I.snd.depth).mono fun _ h b => ⟨h.1 b, h.2 b⟩

lemma val_res_gate (I : Seg r.Tan) (hu : U ∈ D.base) (b) :
    (I.res (r.gate n U)).val b = (r.raw I b).res (D.copy (b.j n) U) := by
  change (r.raw I b).res ((r.gate n U).val b) = _
  rw [r.val_gate n hu, Bin.gate, Seg.res_res (r.raw_le I b)]

variable {r n} {I : Seg r.Tan}

lemma Early.ν_res (e : r.Early n I) (l) (hu : U ∈ D.base) :
    r.ν l (I.res (r.gate n U)) - r.ν l I.fst = I.d (r.ν l) * len U := by
  refine ultr_eq ((r.lim_ν _ _).sub (r.lim_ν _ _)) ((r.lim_inc _ _).mul_const _) fun b => ?_
  rw [r.val_res_gate n I hu, Bin.m, Bin.m, sub_sub_sub_cancel_right]
  exact b.factor n l (e b).1 (e b).2 hu

lemma Early.sup (e : r.Early n I) (hu : U ∈ D.base) (hv : V ∈ D.base) :
    I.res (r.gate n (U ⊔ V)) = I.res (r.gate n U) ⊔ I.res (r.gate n V) := by
  apply Tan.ext
  funext b
  rw [r.val_res_gate n I (D.base.sup_mem hu hv), Tan.val_sup,
    r.val_res_gate n I hu, r.val_res_gate n I hv, OrderIso.map_sup]
  exact res_probe_sup D.S (b.disjoint n) (e b).2 (D.copy_on_base hu _) (D.copy_on_base hv _)

lemma Early.gap (e : r.Early n I) (l) (hu : U ∈ D.base) (hv : V ∈ D.base) :
    (r.ν l).gap (I.res (r.gate n U)) (I.res (r.gate n V)) = I.d (r.ν l) * gap U V := by
  rw [Val.gap_eq_sup, ← e.sup hu hv, gap_eq_sup, mul_sub, ← e.ν_res l (D.base.sup_mem hu hv),
    ← e.ν_res l hv, sub_sub_sub_cancel_right]

lemma Early.d1 (e : r.Early n I) (l) (hu : U ∈ D.base) (hv : V ∈ D.base) :
    (r.ν l).d1 (I.res (r.gate n U)) (I.res (r.gate n V)) = I.d (r.ν l) * d1 U V := by
  rw [Val.d1_eq, e.gap l hu hv, e.gap l hv hu, d1_eq, mul_add]

end Frame
end Conjectures.Bsd.ShaPackA.Thermal

/- Response/Raw -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}

section Exp
omit [FlagTheory.{u}]

def pulse (a s x : ℝ) := x * dslope exp 0 (a * (s * x))

lemma pulse_limit {B : Type*} {u : Filter B} {s x : B → ℝ} {v}
    (a : ℝ) (hs : Tendsto s u (𝓝 0)) (hx : Tendsto x u (𝓝 v)) :
    Tendsto (fun b => pulse a (s b) (x b)) u (𝓝 v) := by
  have h := (hs.mul hx).const_mul a
  rw [zero_mul, mul_zero] at h
  simpa [pulse] using! hx.mul ((continuousAt_dslope_same.mpr differentiableAt_exp).tendsto.comp h)

lemma pulse_eq (a s x) : a * s * pulse a s x = exp (a * (s * x)) - 1 := by
  simpa [pulse, mul_assoc] using sub_smul_dslope exp 0 (a * (s * x))

lemma pulse_div {a s} (ha : a ≠ 0) (hs : s ≠ 0) (x) :
    pulse a s x = (exp (a * (s * x)) - 1) / (a*s) :=
  (eq_div_iff (mul_ne_zero ha hs)).mpr ((mul_comm ..).trans (pulse_eq ..))

end Exp

namespace Bin
variable (b : Bin D) (n : ℕ) (l : Option ι) (s : ℝ)

def after (T : F L) := cadd (b.X.x l) (dil s (D.send (b.j n) T))

def post (T : F L) := mass (α p l) (b.after n l s T)

def postM (T : F L) (x : L) :=
  b.post n l s T x - b.post n l s T b.I.fst

def reply (T : F L) (x : L) :=
  (b.postM n l s T x - b.m l x) / (α p l * s)

@[simp] lemma reply_zero (x) : b.reply n l s 0 x = 0 := by
  simp [reply, postM, post, after, Model.send_zero, m, Lab.μ]

@[simp] lemma reply_left (T) : b.reply n l s T b.I.fst = 0 := by simp [reply, postM]

variable {s} {T T' : F L}

lemma after_cap (h : Capped T) : Capped (b.after n l s T) :=
  (b.X.cap _).cadd ((D.send_cap _ h).dil _)

lemma post_shift (hs : 0 < s) (c : Capped T) (z : ℝ) (x) :
    b.postM n l s (shift T z) x =
      exp (α p l * (s * z)) * b.postM n l s T x := by
  have e (y) :
      b.post n l s (shift T z) y = exp (α p l * (s*z)) * b.post n l s T y := by
    rw [post, show b.after n l s (shift T z) = shift (b.after n l s T) (s*z) by
        simp [after, Model.send_shift, dil_shift hs.le, cadd_shift_right],
      post, mass, mass, pot_shift _ (b.after_cap n l c), mul_left_comm]
  rw [postM, e, e, ← mul_sub, postM]

lemma reply_shift (hs : 0 < s) (c : Capped T) (z : ℝ) (x) :
    b.reply n l s (shift T z) x =
      exp (α p l * (s * z)) * b.reply n l s T x + pulse (α p l) s z * b.m l x := by
  rw [reply, b.post_shift n l hs c, reply, pulse_div (α_ne p l) hs.ne']
  ring

lemma reply_anchor (hs : 0 < s) (z : ℝ) (x) :
    b.reply n l s (anchor z) x = pulse (α p l) s z * b.m l x := by
  rw [anchor, b.reply_shift n l hs capped_zero, reply_zero, mul_zero, zero_add]

lemma d_reply (s T) (I : Seg L) :
    I.d (b.reply n l s T) =
      (I.d (pot (α p l) (b.after n l s T)) - I.d (pot (α p l) (b.X.x l))) / s := by
  simp only [Seg.d, reply, ← sub_div, postM, m, sub_sub_sub_comm _ (_ - _),
    sub_sub_sub_cancel_right, post, Lab.μ, mass, ← mul_sub]
  rw [mul_div_mul_left _ _ (α_ne p l)]

lemma d_reply_mono (hs : 0 < s) (c : Capped T) (c' : Capped T') (h : T ≤ T') (I : Seg L) :
    I.d (b.reply n l s T) ≤ I.d (b.reply n l s T') := by
  rw [d_reply, d_reply]
  exact div_le_div_of_nonneg_right (sub_le_sub_right
    (pot_mono _ (b.after_cap n l c) (b.after_cap n l c') (cadd_mono le_rfl
      (dil_mono _ (D.send_mono _ h))) I) _) hs.le

lemma reply_mono (hs : 0 < s) (c : Capped T) (c' : Capped T') (h : T ≤ T') {x} (hx : x ∈ b.I) :
    b.reply n l s T x ≤ b.reply n l s T' x := by
  simpa [Seg.d] using b.d_reply_mono n l hs c c' h (b.I.left hx)

lemma reply_dil (hs : 0 < s) {d : ℝ} (hd : 0 < d) (T x) :
    b.reply n l s (dil d T) x = d * b.reply n l (s*d) T x := by
  have e : b.post n l s (dil d T) = b.post n l (s*d) T := by
    simp [post, after, Model.send_dil, dil_mul hs.le hd.le]
  rw [reply, postM, e, reply, postM, ← mul_assoc, ← div_div _ _ d, mul_div_cancel₀ _ hd.ne']

variable {U : L}

lemma post_gate (s) (c : Capped T) (ht : Lives D.base T) (hu : U ∈ D.base) :
    b.postM n l s T (b.gate n U) = b.m l b.I.snd * mass (α p l) (dil s T) U := by
  rw [postM, post, after, ← D.send_dil, ← D.mass_send (b.j n) (α p l) (c.dil s)]
  exact mass_factor D.S (b.disjoint n) (b.supp n l) (D.send_on _ (ht.dil s))
    (b.left n) (b.right n) (D.copy_on_base hu _) (b.X.cap _) (D.send_cap _ (c.dil s))
    (α_ne p l)

lemma reply_gate (hs : 0 < s) (c : Capped T) (ht : Lives D.base T) (hu : U ∈ D.base)
    {f g} (rf : D.Reads l T f) (rg : D.Reads l (indic U) g) :
    b.reply n l s T (b.gate n U) =
      b.m l b.I.snd * D.law l (fun x => g x * pulse (α p l) s (f x)) := by
  have e : D.law l g = len U := rg.law.trans (len_ind _)
  rw [reply, b.post_gate n l s c ht hu, rf.mass rg (α_ne p l) hs.le c,
    b.m_gate n hu, ← mul_sub, mul_div_assoc, ← e, ← Read.sub, ← Read.div]
  congr 1
  refine Read.congr _ fun x => ?_
  rw [pulse_div (α_ne p l) hs.ne']
  ring

lemma postM_eq (hs : 0 < s) (T x) :
    b.postM n l s T x = b.m l x + (α p l * s) * b.reply n l s T x := by
  rw [reply, mul_div_cancel₀ _ (mul_ne_zero (α_ne p l) hs.ne'), add_sub_cancel]

def shock (c : ℝ) (R : F L) (X : ι → F L) (x : L) :=
  (b.postM n none (b.t*c) R x - 𝔼 i, b.postM n (some i) (b.t*c) (X i) x) / (K p * (b.t*c))

lemma shock_eq {c : ℝ} (hc : 0 < c) (R X x) :
    b.shock n c R X x = b.charge x / c - θ p * b.reply n none (b.t*c) R x -
      ρ p * (𝔼 i, b.reply n (some i) (b.t*c) (X i) x) := by
  have hs := mul_pos b.pos hc
  simp only [shock, b.postM_eq n _ hs, α, Finset.expect_add_distrib, ← Finset.mul_expect,
    ← K_ρ, ← K_θ, charge, g_eq]
  field_simp [(K_pos p).ne', b.pos.ne']
  ring

lemma shock_sub {c : ℝ} (hc : 0 < c) (R X) :
    Submod (b.shock n c R X) := by
  have h (l) (T) (x y) :
      b.postM n l (b.t*c) T x + b.postM n l (b.t*c) T y =
      α p l * (pot (α p l) (b.after n l (b.t*c) T) x + pot (α p l) (b.after n l (b.t*c) T) y) -
        2 * b.post n l (b.t*c) T b.I.fst := by
    rw [postM, postM, sub_add_sub_comm, ← two_mul, post, mass, mass, ← mul_add]
  intro x y
  unfold shock
  rw [← add_div, ← add_div, sub_add_sub_comm, sub_add_sub_comm _ _ _ (𝔼 i, _)]
  refine div_le_div_of_nonneg_right (sub_le_sub ?_ ?_)
    (mul_pos (K_pos p) (mul_pos b.pos hc)).le
  · rw [h,h]
    exact sub_le_sub_right (mul_le_mul_of_nonpos_left (pot_supermod ..) (α_neg p).le) _
  · rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    refine avg_le fun i => ?_
    rw [h,h]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (pot_supermod ..) (α_pos p i).le) _

end Bin
end Conjectures.Bsd.ShaPackA.Thermal

/- Response/Limit -/
namespace Conjectures.Bsd.ShaPackA.Thermal.Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}
  (r : Frame D) (n : ℕ) (l : Option ι) {c : ℝ} {T T' : F L}

lemma lim_scale (c : ℝ) : Tendsto (fun b => b.t*c) r.u (𝓝 0) := by simpa using r.lim.mul_const c

def response (c : ℝ) (T : F L) (x : Bin D → L) :=
  limUnder r.u (fun b => b.reply n l (b.t*c) T (x b))

lemma lim_anchor (hc : 0 < c) (z) {x} (hx : ∀ b, x b ∈ b.I) :
    Tendsto (fun b => b.reply n l (b.t*c) (anchor z) (x b)) r.u (𝓝 (z * r.weight l x)) :=
  ((pulse_limit (α p l) (r.lim_scale c) tendsto_const_nhds).mul (r.lim_weight l hx)).congr
    fun b => (b.reply_anchor n l (mul_pos b.pos hc) ..).symm

lemma lim_response (hc : 0 < c) (ht : Capped T) {x} (hx : ∀ b, x b ∈ b.I) :
    Tendsto (fun b => b.reply n l (b.t*c) T (x b)) r.u (𝓝 (r.response n l c T x)) := by
  obtain ⟨a,d,ha,hd⟩ := (show Capped T from ht)
  exact tendsto_nhds_limUnder (converges_between
    (r.lim_anchor n l hc a hx) (r.lim_anchor n l hc d hx) fun b =>
      ⟨b.reply_mono n l (mul_pos b.pos hc) (capped_anchor _) ht ha (hx b),
       b.reply_mono n l (mul_pos b.pos hc) ht (capped_anchor _) hd (hx b)⟩)

lemma lim_shift (hc : 0 < c) (ht : Capped T) {z : Bin D → ℝ} {v}
    (hz : Tendsto z r.u (𝓝 v)) {x} (hx : ∀ b, x b ∈ b.I) :
    Tendsto (fun b => b.reply n l (b.t*c) (shift T (z b)) (x b)) r.u
      (𝓝 (r.response n l c T x + v * r.weight l x)) := by
  have h := (((r.lim_scale c).mul hz).const_mul (α p l)).rexp.mul
    (r.lim_response n l hc ht hx)
  rw [zero_mul, mul_zero, exp_zero, one_mul] at h
  exact (h.add ((pulse_limit (α p l) (r.lim_scale _) hz).mul (r.lim_weight l hx))).congr
    fun b => (b.reply_shift n l (mul_pos b.pos hc) ht _ _).symm

def resp (c : ℝ) (T : F L) (x : r.Tan) := r.response n l c T x.val

lemma lim_resp (hc : 0 < c) (ht : Capped T) (x : r.Tan) :
    Tendsto (fun b => b.reply n l (b.t*c) T (x.val b)) r.u (𝓝 (r.resp n l c T x)) :=
  r.lim_response n l hc ht x.mem

@[simp] lemma resp_bot (c T) : r.resp n l c T ⊥ = 0 := by
  unfold resp response
  exact (tendsto_const_nhds.congr fun b => (b.reply_left n l _ _).symm).limUnder_eq

@[simp] lemma resp_zero (c x) : r.resp n l c 0 x = 0 := by
  unfold resp response
  exact (tendsto_const_nhds.congr fun b => (b.reply_zero n l _ _).symm).limUnder_eq

lemma resp_anchor (hc : 0 < c) (z x) : r.resp n l c (anchor z) x = z * r.ν l x :=
  (r.lim_anchor n l hc z x.mem).limUnder_eq

lemma resp_shift (hc : 0 < c) (ht : Capped T) (z x) :
    r.resp n l c (shift T z) x = r.resp n l c T x + z * r.ν l x :=
  (r.lim_shift n l hc ht tendsto_const_nhds x.mem).limUnder_eq

lemma resp_mono (hc : 0 < c) (ht : Capped T) (ht' : Capped T') (h : T ≤ T') (I : Seg r.Tan) :
    I.d (r.resp n l c T) ≤ I.d (r.resp n l c T') :=
  le_of_tendsto_of_tendsto'
    ((r.lim_resp n l hc ht _).sub (r.lim_resp n l hc ht _))
    ((r.lim_resp n l hc ht' _).sub (r.lim_resp n l hc ht' _))
    fun b => b.d_reply_mono n l (mul_pos b.pos hc) ht ht' h (r.raw I b)

lemma resp_dil (hc : 0 < c) {a : ℝ} (ha : 0 < a) (ht : Capped T) (x) :
    r.resp n l c (dil a T) x = a * r.resp n l (a*c) T x := by
  refine ultr_eq (r.lim_resp n l hc (ht.dil _) x)
    ((r.lim_resp n l (mul_pos ha hc) ht x).const_mul _) fun b => ?_
  rw [b.reply_dil n l (mul_pos b.pos hc) ha, mul_assoc, mul_comm c a]

lemma resp_gate (hc : 0 < c) (ht : Capped T) (s : Lives D.base T) {U} (hu : U ∈ D.base)
    {f g} (rf : D.Reads l T f) (rg : D.Reads l (indic U) g) :
    r.resp n l c T (r.gate n U) = r.ν l ⊤ * D.law l (fun x => g x * f x) := by
  refine ultr_eq (r.lim_resp n l hc ht _) ((r.lim_ν l ⊤).mul
    ((D.law l).limit (u := r.u) (a := fun x => g x * f x)
      (f := fun b x => g x * pulse (α p l) (b.t*c) (f x))
      (fun x => (pulse_limit (v := f x) (α p l) (r.lim_scale c)
        tendsto_const_nhds).const_mul (g x))))
    fun b => ?_
  rw [r.val_gate n hu]
  exact b.reply_gate n l (mul_pos b.pos hc) ht s hu rf rg

lemma shock_sub (hc : 0 < c) {R : F L} {X : ι → F L} (hr : Capped R)
    (hx : ∀ i, Capped (X i)) :
    Submod (fun x => r.h x / c - θ p * r.resp n none c R x -
      ρ p * (𝔼 i, r.resp n (some i) c (X i) x)) := by
  have h (x) : Tendsto (fun b => b.shock n c R X (x.val b)) r.u
      (𝓝 (r.h x / c - θ p * r.resp n none c R x -
        ρ p * (𝔼 i, r.resp n (some i) c (X i) x))) := by
    simp_rw [Bin.shock_eq _ n hc]
    exact (((r.lim_h x).div_const _).sub ((r.lim_resp n _ hc hr x).const_mul _)).sub
      ((tendsto_avg (fun i => r.lim_resp n _ hc (hx i) x)).const_mul _)
  intro x y
  exact le_of_tendsto_of_tendsto' ((h _).add (h _)) ((h _).add (h _))
    fun b => b.shock_sub n hc R X (x.val b) (y.val b)

def P (c : ℝ) := r.resp n l c (D.probe l)

@[simp] lemma P_bot (c) : r.P n l c ⊥ = 0 := r.resp_bot ..

lemma P_gate (hc : 0 < c) {U} (hu : U ∈ D.base) {g} (rg : D.Reads l (indic U) g) :
    r.P n l c (r.gate n U) = r.ν l ⊤ * D.law l (fun x => g x * D.X x) :=
  r.resp_gate n l hc (D.probe_cap l) (D.probe_lives l) hu (D.reads_X l) rg

lemma P_top (hc : 0 < c) : r.P n l c ⊤ = 0 := by
  simpa [D.X_mean] using r.P_gate n l hc D.base.top_mem (D.reads_top l)

lemma one_sub [Nonempty ι] (i : ι) :
    Submod (fun x => (N ι / ρ p) * r.h x - r.P n (some i) 1 x) := by
  classical
  let X j := if j = i then D.probe (some i) else 0
  have hx (j) : Capped (X j) := by
    unfold X
    split
    · exact D.probe_cap _
    · exact capped_zero
  have e (x) : N ι * (𝔼 j, r.resp n (some j) 1 (X j) x) = r.P n (some i) 1 x := by
    rw [N_mul_avg, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [X, P]
    · intro j _ h
      simp [X, h]
  intro x y
  have h := r.shock_sub n one_pos capped_zero hx x y
  simp only [div_one, resp_zero, mul_zero, sub_zero] at h
  simp only [← e]
  have t := ρ_pos p
  have := N_pos ι
  field_simp
  linear_combination h

lemma P_inc (hc : 0 < c) (I : Seg r.Tan) :
    |I.d (r.P n l c)| ≤ M p * I.d (r.ν l) := by
  have e (z) : I.d (r.resp n l c (anchor z)) = z * I.d (r.ν l) := by
    simp [Seg.d, r.resp_anchor n l hc, mul_sub]
  rw [abs_le, ← neg_mul, ← e, ← e]
  have m := D.probe_bound l
  exact ⟨r.resp_mono n l hc (capped_anchor _) m.capped m.1 I,
    r.resp_mono n l hc m.capped (capped_anchor _) m.2 I⟩

lemma P_lip (hc : 0 < c) (x y) :
    |r.P n l c x - r.P n l c y| ≤ M p * (r.ν l).d1 x y := by
  rw [Val.d1_eq, Val.gap_eq, Val.gap_eq, inf_comm y, mul_add]
  refine (abs_sub_le _ (r.P n l c (x ⊓ y)) _).trans ?_
  rw [abs_sub_comm _ (r.P n l c y)]
  exact add_le_add (r.P_inc n l hc (Seg.mk inf_le_left)) (r.P_inc n l hc (Seg.mk inf_le_right))

lemma P_bound (hc : 0 < c) (x) : |r.P n l c x| ≤ M p * r.ν l x := by
  simpa [Seg.d] using r.P_inc n l hc (Seg.mk (show ⊥ ≤ x from bot_le))

end Conjectures.Bsd.ShaPackA.Thermal.Frame

/- Response/Tail -/
namespace Conjectures.Bsd.ShaPackA.Thermal.Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}
  (r : Frame D) (n : ℕ) (l : Option ι) {c : ℝ}

def tail (c z : ℝ) := r.resp n l c (shift (D.probe l) (-z) ⊔ 0)

def premium (z : ℝ) := r.ν l ⊤ * D.law l (fun x => max (D.X x - z) 0)

def strike (z : ℝ) := r.gate n (cut (D.probe l) z)

@[simp] lemma h_strike (z) : r.h (r.strike n l z) = 0 := r.h_gate ..

@[simp] lemma tail_bot (c z) : r.tail n l c z ⊥ = 0 := r.resp_bot ..

lemma tail_mono (hc : 0 < c) (z) : Monotone (r.tail n l c z) := by
  intro x y h
  have t := r.resp_mono n l hc capped_zero (((D.probe_cap l).shift (-z)).sup capped_zero)
    le_sup_right (Seg.mk h)
  simpa [Seg.d] using! t

lemma tail_anti (hc : 0 < c) {s t : ℝ} (h : s ≤ t) (I : Seg r.Tan) :
    I.d (r.tail n l c t) ≤ I.d (r.tail n l c s) :=
  r.resp_mono n l hc (((D.probe_cap l).shift _).sup capped_zero)
    (((D.probe_cap l).shift _).sup capped_zero)
    (sup_le_sup (monotone_shift _ (neg_le_neg h)) le_rfl) I

lemma tail_dominates (hc : 0 < c) (z) (I : Seg r.Tan) :
    I.d (r.P n l c) - z * I.d (r.ν l) ≤ I.d (r.tail n l c z) := by
  have cp := (D.probe_cap l).shift (-z)
  refine le_trans ?_ (r.resp_mono n l hc cp (cp.sup capped_zero) le_sup_left I)
  simp only [Seg.d, P, r.resp_shift n l hc (D.probe_cap l)]
  exact le_of_eq (by ring)

lemma tail_double (hc : 0 < c) (z) (I : Seg r.Tan) :
    I.d (r.tail n l c z) ≤ 2 * I.d (r.tail n l (2*c) z) := by
  have cp := ((D.probe_cap l).shift (-z)).sup capped_zero
  have h {y : F L} (hy : 0 ≤ y) : y ≤ dil 2 y := by
    rw [← cadd_self]
    simpa using! cadd_mono (le_refl y) hy

  refine (r.resp_mono n l hc cp (cp.dil _) (h le_sup_right) I).trans_eq ?_
  simp only [Seg.d, r.resp_dil n l hc (show (0:ℝ) < 2 by norm_num) cp, tail, mul_sub]

lemma tail_gate (hc : 0 < c) (z) {U} (hu : U ∈ D.base) {g} (rg : D.Reads l (indic U) g) :
    r.tail n l c z (r.gate n U) =
      r.ν l ⊤ * D.law l (fun x => g x * max (D.X x - z) 0) := by
  have rz := D.reads_anchor l 0
  rw [anchor_zero] at rz
  simp only [sub_eq_add_neg]
  exact r.resp_gate n l hc (((D.probe_cap l).shift _).sup capped_zero)
    (((D.probe_lives l).shift _).sup (lives_zero _))
    hu (((D.reads_X l).shift _).sup rz) rg

lemma tail_top (hc : 0 < c) (z) : r.tail n l c z ⊤ = r.premium l z := by
  simpa using! r.tail_gate n l hc z D.base.top_mem (D.reads_top l)

lemma tail_le (hc : 0 < c) (z x) :
    r.tail n l c z x ≤ r.premium l z :=
  (r.tail_mono n l hc z le_top).trans_eq (r.tail_top n l hc z)

lemma signed_le (hc : 0 < c) (z x) :
    r.P n l c x - z * r.ν l x ≤ r.tail n l c z x := by
  simpa [Seg.d] using r.tail_dominates n l hc z (Seg.mk (show ⊥ ≤ x from bot_le))

lemma exercise (hc : 0 < c) (z) :
    r.P n l c (r.strike n l z) - z * r.ν l (r.strike n l z) = r.premium l z := by
  have t := (D.reads_X l).ind_cut z
  have s := D.probe_lives l z
  have e := t.law.trans (len_ind _)
  rw [strike, r.P_gate n l hc s t, r.ν_gate n l s, ← e, mul_left_comm z,
    ← mul_sub, ← Read.mul, ← Read.sub, premium]
  congr 1
  refine Read.congr _ fun x => ?_
  split
  · rename_i h
    rw [one_mul, mul_one, max_eq_left (sub_nonneg.mpr h)]
  · rename_i h
    rw [zero_mul, mul_zero, sub_zero, max_eq_right (sub_nonpos.mpr (not_le.mp h).le)]

lemma signed_eq (hc : 0 < c) (z) {x} (hx : x ≤ r.strike n l z) :
    r.P n l c x - z * r.ν l x = r.tail n l c z x := by
  refine le_antisymm (r.signed_le n l hc z x) ?_
  have t := r.tail_dominates n l hc z (Seg.mk hx)
  simp only [Seg.d, Seg.mk_fst, Seg.mk_snd] at t
  linarith [r.tail_le n l hc z (r.strike n l z), r.exercise n l hc z]

lemma double_on (hc : 0 < c) (z) (I : Seg r.Tan) (h : I.snd ≤ r.strike n l z) :
    I.d (r.P n l c) + z * I.d (r.ν l) ≤ 2 * I.d (r.P n l (2*c)) := by
  have t := (r.tail_dominates n l hc z I).trans (r.tail_double n l hc z I)
  simp only [Seg.d] at t ⊢
  have hp : 0 < 2*c := by positivity
  rw [← r.signed_eq n l hp z h, ← r.signed_eq n l hp z (I.fst_le_snd.trans h)] at t
  linarith

lemma premium_continuous : Continuous (r.premium l) :=
  continuous_const.mul ((D.law l).continuous fun _ => (continuous_const.sub continuous_id).max
    continuous_const)

end Conjectures.Bsd.ShaPackA.Thermal.Frame

/- Response/Radial -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology

lemma ultra_uniform {B X : Type*} [TopologicalSpace X] {u : Ultrafilter B}
    {s : Set X} (hs : IsCompact s) {P : B → X → Prop}
    (h : ∀ x ∈ s, ∀ f : B → X, (∀ b, f b ∈ s) → Tendsto f u (𝓝 x) →
      ∀ᶠ b in (u : Filter B), P b (f b)) :
    ∀ᶠ b in (u : Filter B), ∀ x ∈ s, P b x := by
  rcases s.eq_empty_or_nonempty with h'|⟨x₀,h₀⟩
  · simp [h']
  have pick (b) : ∃ x ∈ s, P b x → ∀ y ∈ s, P b y := by
    by_cases g : ∀ y ∈ s, P b y
    · exact ⟨_, h₀, fun _ => g⟩
    · push Not at g
      obtain ⟨y,hy,hn⟩ := g
      exact ⟨y,hy, fun h => False.elim (hn h)⟩
  choose f hf e using pick
  obtain ⟨x,hx,ht⟩ := hs.ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr (show ∀ᶠ b in (u : Filter B), f b ∈ s from .of_forall hf))
  exact (h x hx f hf ht).mono e

private def Mid (a s ε x : ℝ) :=
  1 + exp (a * ((s*2)*x)) ≤ 2 * exp (a * (s*x + s*ε))

private lemma mid_event {B : Type*} {u : Ultrafilter B} {s : B → ℝ}
    (hs : Tendsto s u (𝓝 0)) (hp : ∀ b, 0 < s b)
    {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) (M : ℝ) :
    ∀ᶠ b in (u : Filter B), ∀ x ∈ Set.Icc (-M) M, Mid a (s b) ε x := by
  refine ultra_uniform isCompact_Icc fun v _ f _ hf => ?_
  filter_upwards [Tendsto.eventually_lt
    (pulse_limit a hs (hf.const_mul 2))
    ((pulse_limit a hs (hf.add_const ε)).const_mul 2) (by linarith)] with b hb
  have g := mul_le_mul_of_nonneg_left hb.le (mul_pos ha (hp b)).le
  rw [pulse_eq, mul_left_comm (a * s b), pulse_eq, ← mul_assoc (s b), mul_add (s b)] at g
  unfold Mid
  linarith

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}

omit [Fintype ι] in
private lemma mid_pair {x y z : F L} {S} (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S)
    (I : Seg L) (hi : indic I.fst ∈ S) (h : cadd x y ≤ dil 2 z) :
    (pair (indic I.snd) x - pair (indic I.fst) x) +
      (pair (indic I.snd) y - pair (indic I.fst) y) ≤
      2 * (pair (indic I.snd) z - pair (indic I.fst) z) := by
  have g := pair_mono_diff (ind_mono (X := F L) I.fst_le_snd) h
  change pair (indic I.snd) _ - pair (indic I.fst) _ ≤
    pair (indic I.snd) _ - pair (indic I.fst) _ at g
  rw [pair_dil_right (by norm_num), pair_dil_right (by norm_num),
    pair_comm, pair_comm _ (cadd x y), hs.flat.linear hx hy hi] at g
  rw [pair_comm _ x, pair_comm _ x, pair_comm _ y, pair_comm _ y]
  linear_combination g + pair_cadd x y (indic I.snd)

omit [Fintype ι] in
private lemma mid_pot {a s ε M : ℝ} (ha : 0 < a) (hp : 0 < s)
    (h : ∀ v ∈ Set.Icc (-M) M, Mid a s ε v)
    {S} (hs : MaxFlat S) {x y : F L} (hx : x ∈ S) (hy : y ∈ S)
    (cx : Capped x) (cy : InCap (-M) M y) (I : Seg L) (hi : indic I.fst ∈ S) :
    I.d (pot a x) + I.d (pot a (cadd x (dil (s*2) y))) ≤
      2 * I.d (pot a (cadd x (dil s (shift y ε)))) := by
  obtain ⟨μ,m⟩ := hs.scores
  have y₁ := hs.flat.dil_mem hy (s*2)
  have y₂ := hs.flat.dil_mem (hs.shift_mem hy ε) s
  have x₁ := hs.flat.cadd_mem hx y₁
  have x₂ := hs.flat.cadd_mem hx y₂
  have c₁ := cx.cadd (cy.capped.dil (s*2))
  have c₂ := cx.cadd ((cy.capped.shift ε).dil s)
  have f := heat_mem a hs hx cx
  have g := heat_mem a hs x₁ c₁
  have k := heat_mem a hs x₂ c₂
  refine mid_pair hs f g I hi (m.le_of_ae hs (hs.flat.cadd_mem f g) (hs.flat.dil_mem k _) ?_)
  filter_upwards [m.ae_cadd f g, m.ae_dil k (by norm_num : (0:ℝ) ≤ 2),
    ae_heat a hs m hx cx, ae_heat a hs m x₁ c₁, ae_heat a hs m x₂ c₂,
    m.ae_cadd hx y₁, m.ae_cadd hx y₂, m.ae_dil hy (show 0 ≤ s*2 by positivity),
    m.ae_dil (hs.shift_mem hy ε) hp.le, m.ae_shift hy ε, m.ae_cap hs hy cy]
    with ω e d u v w b c l r t m
  rw [e,d,u,v,w,b,c,l,r,t, mul_add a, exp_add, mul_add a, exp_add, mul_add s]
  have hm := h _ m
  unfold Mid at hm
  linear_combination (exp (a * ω x) / a) * hm

private lemma Bin.mid_reply (b : Bin D) (n) (i : ι) {s ε : ℝ} (hp : 0 < s)
    (h : ∀ v ∈ Set.Icc (-M p) (M p), Mid (α p (some i)) s ε v)
    {x} (hx : x ∈ b.I) :
    b.reply n (some i) (s*2) (D.probe (some i)) x ≤
      b.reply n (some i) s (shift (D.probe (some i)) ε) x := by
  have hy := D.send_on (b.j n) (D.probe_lives (some i))
  obtain ⟨_,hs,mx,my,mi,-⟩ := D.S.flat_rect (b.disjoint n) (b.supp n (some i)) hy
    (D.S.on_indic.mpr (b.left n)) hy
  have d (s T) : b.reply n (some i) s T x =
      (b.I.left hx).d (b.reply n (some i) s T) := by simp [Seg.d]
  rw [d, d s, d_reply, d_reply, after, after, D.send_shift]
  have e := mid_pot (α_pos p i) hp h hs mx my (b.X.cap _)
    (D.send_bound _ (D.probe_bound _)) (b.I.left hx) mi
  linear_combination (1 / (s*2)) * e

lemma Frame.P_double (r : Frame D) (n) (i : ι) {c : ℝ} (hc : 0 < c) (x) :
    r.P n (some i) (2*c) x ≤ r.P n (some i) c x := by
  have h (ε : ℝ) (he : 0 < ε) :
      r.P n (some i) (2*c) x ≤ r.P n (some i) c x + ε * r.ν (some i) x := by
    rw [P, P, ← r.resp_shift n _ hc (D.probe_cap _)]
    refine le_of_tendsto_of_tendsto (r.lim_resp n _ (by positivity) (D.probe_cap _) x)
      (r.lim_resp n _ hc ((D.probe_cap _).shift _) x) ?_
    filter_upwards [mid_event (r.lim_scale c) (fun b => mul_pos b.pos hc)
      (α_pos p i) he (M p)] with b hb
    rw [mul_comm 2, ← mul_assoc]
    exact b.mid_reply n i (mul_pos b.pos hc) hb (x.mem b)
  have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
    ((tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const (r.ν (some i) x)
      |>.const_add (r.P n (some i) c x))
  rw [zero_mul, add_zero] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono h)

end Conjectures.Bsd.ShaPackA.Thermal

/- Regret/Basic -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}

namespace Model
variable (D)

def switch (a : ℝ) (w : D.Ω) := ρ p * D.X w + a * θ p * D.R w

lemma switch_bound (w) : D.switch 1 w ∈ Set.Icc (-M p) (M p) := by
  rw [switch, one_mul]
  have := ρ_pos p
  have := θ_pos p
  constructor
  · linear_combination ρ p * (D.X_bound w).1 + θ p * (D.R_bound w).1 +
      M p * ρ_add_θ p
  · linear_combination ρ p * (D.X_bound w).2 + θ p * (D.R_bound w).2 +
      M p * ρ_add_θ p

end Model

namespace Frame
variable (r : Frame D)

def E := Read.mixture (fun i => D.law (some i)) (fun i => r.ν_nn (some i) ⊤)

lemma E_run (f) : r.E f = 𝔼 i, r.ν (some i) ⊤ * D.law (some i) f :=
  Read.mixture_run ..

lemma E_const (c) : r.E (fun _ => c) = c := by
  simp only [E_run, D.law_const, ← Finset.expect_mul, ν_avg, ν_total, one_mul]

lemma E_X : r.E D.X = 0 := by simp [E_run, D.X_mean]
lemma E_R : r.E D.R = 0 := by simp [E_run, D.R_mean]

lemma E_switch (a) : r.E (D.switch a) = 0 := by
  unfold Model.switch
  rw [Read.add, Read.mul, Read.mul, E_X, E_R]
  ring

def call (a z : ℝ) := r.E fun w => max (D.switch a w - z) 0

lemma call_nn (a z) : 0 ≤ r.call a z := r.E.nn fun _ => le_max_right ..

lemma call_cont (a) : Continuous (r.call a) :=
  r.E.continuous fun _ => (continuous_const.sub continuous_id).max continuous_const

lemma call_lip (a z t) : r.call a z ≤ r.call a t + |z - t| := by
  rw [call, call, ← r.E_const |z - t|, ← Read.add]
  refine r.E.mono fun w => max_le ?_ (add_nonneg (le_max_right ..) (abs_nonneg _))
  linear_combination le_max_left (D.switch a w - t) 0 + neg_le_abs (z - t)

variable (n : ℕ) {c a : ℝ}

def voices (c : ℝ) (x : r.Tan) := 𝔼 i, r.P n (some i) c x

lemma voices_double (hc : 0 < c) (x) : r.voices n (2*c) x ≤ r.voices n c x :=
  avg_le fun i => r.P_double n i hc x

@[simp] lemma voices_bot (c) : r.voices n c ⊥ = 0 := by simp [voices]

def H (c a : ℝ) (x : r.Tan) :=
  r.h x / c - a * θ p * r.P n none (a*c) x - ρ p * r.voices n c x

def Q (c a z : ℝ) (x : r.Tan) :=
  r.H n c a x + z * r.ν none x + r.call a z

lemma H_one (c x) :
    r.H n c 1 x =
      r.h x / c - θ p * r.P n none c x - ρ p * (𝔼 i, r.P n (some i) c x) := by
  rw [H, one_mul, one_mul, voices]

lemma H_sub (hc : 0 < c) (ha : 0 < a) : Submod (r.H n c a) := by
  have h := r.shock_sub n hc ((D.probe_cap none).dil a) (fun i => D.probe_cap (some i))
  simp only [r.resp_dil n none hc ha (D.probe_cap _), ← mul_assoc, mul_comm (θ p) a] at h
  exact h

lemma Q_sub (hc : 0 < c) (ha : 0 < a) (z) : Submod (r.Q n c a z) := by
  intro x y
  unfold Q
  linear_combination r.H_sub n hc ha x y + z * (r.ν none).add x y

lemma Q_bot (c a z) : r.Q n c a z ⊥ = r.call a z := by simp [Q, H]

lemma Q_top (hc : 0 < c) (ha : 0 < a) (z) :
    r.Q n c a z ⊤ = z + r.call a z := by
  simp [Q, H, P_top _ _ _ (mul_pos ha hc), voices, P_top _ _ _ hc]

lemma Q_high (c) {z} (hz : M p ≤ z) : r.Q n c 1 z ⊥ = 0 := by
  rw [Q_bot, call]
  exact (r.E.congr (g := fun _ => 0) fun w =>
    max_eq_right (sub_nonpos.mpr ((D.switch_bound w).2.trans hz))).trans r.E.zero

lemma Q_low (hc : 0 < c) {z} (hz : z ≤ -M p) : r.Q n c 1 z ⊤ = 0 := by
  have e : r.call 1 z = r.E (fun w => D.switch 1 w - z) :=
    r.E.congr fun w => max_eq_left (sub_nonneg.mpr (hz.trans (D.switch_bound w).1))
  rw [r.Q_top n hc one_pos, e, Read.sub, E_switch, E_const]
  ring

lemma Q_cont (c a x) : Continuous fun z => r.Q n c a z x :=
  (continuous_const.add (continuous_id.mul continuous_const)).add (r.call_cont _)

lemma ν_root_le (x) : r.ν none x ≤ 1 := ((r.ν none).mono le_top).trans_eq r.ν_total

lemma Q_lip (c a z t x) :
    r.Q n c a z x ≤ r.Q n c a t x + 2 * |z - t| := by
  unfold Q
  have h := mul_le_mul (le_abs_self (z - t)) (r.ν_root_le x) (r.ν_nn none x) (abs_nonneg _)
  linear_combination h + r.call_lip a z t

end Frame
end Conjectures.Bsd.ShaPackA.Thermal

/- Path/Basic -/
namespace Conjectures.Bsd.ShaPackA.Thermal

open MeasureTheory Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR

structure Track (L : Type*) [Lattice L] [BoundedOrder L] where
  atZ : ℝ → L
  anti : Antitone atZ
  finite : (Set.range atZ).Finite
  low : ∀ᶠ z in atBot, atZ z = ⊤
  high : ∀ᶠ z in atTop, atZ z = ⊥

namespace Track

variable {L : Type*} [Lattice L] [BoundedOrder L]

instance : CoeFun (Track L) (fun _ => ℝ → L) := ⟨atZ⟩

variable (X : Track L)

def pair (Y : Track L) : Track (L × L) where
  atZ z := (X z, Y z)
  anti _ _ h := ⟨X.anti h, Y.anti h⟩
  finite := (X.finite.prod Y.finite).subset (by rintro _ ⟨z, rfl⟩; exact ⟨⟨z, rfl⟩, ⟨z, rfl⟩⟩)
  low := X.low.mp <| Y.low.mono <| fun _ h₂ h₁ => Prod.ext h₁ h₂
  high := X.high.mp <| Y.high.mono <| fun _ h₂ h₁ => Prod.ext h₁ h₂

lemma fiber (x) : MeasurableSet {z | X z = x} := by
  apply Set.OrdConnected.measurableSet
  exact ⟨fun _ h₁ _ h₂ _ hz => ((X.anti hz.1).trans_eq h₁).antisymm ((X.anti hz.2).trans' (ge_of_eq h₂))⟩

lemma locally {F : ℝ → L → ℝ} (cont : ∀ x, Continuous (fun z => F z x)) :
    LocallyIntegrable (fun z => F z (X z)) := by
  classical
  have eq : (fun z => F z (X z)) =
      (fun z => ∑ x ∈ X.finite.toFinset, {w | X w = x}.indicator (fun w => F w x) z) := by
    ext z; simp [Set.indicator]
  rw [eq]
  exact locallyIntegrable_finsetSum _ fun x _ =>
    (cont x).locallyIntegrable.indicator (X.fiber x)

lemma integrable {F : ℝ → L → ℝ} (cont : ∀ x, Continuous (fun z => F z x))
    (low : ∀ᶠ z in atBot, F z ⊤ = 0) (high : ∀ᶠ z in atTop, F z ⊥ = 0) :
    Integrable (fun z => F z (X z)) := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp (X.low.and low)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (X.high.and high)
  refine ((X.locally cont).integrableOn_isCompact (isCompact_Icc (a := a) (b := b)))
    |>.integrable_of_forall_notMem_eq_zero ?_
  intro z hz
  cases not_and_or.mp hz with
  | inl h =>
    obtain ⟨e, v⟩ := ha z (le_of_not_ge h)
    rw [e, v]
  | inr h =>
    obtain ⟨e, v⟩ := hb z (le_of_not_ge h)
    rw [e, v]

lemma cross (Y : Track L) (f : L → L → ℝ) (low : f ⊤ ⊤ = 0) (high : f ⊥ ⊥ = 0) :
    Integrable (fun z => f (X z) (Y z)) :=
  (X.pair Y).integrable (F := fun _ xy => f xy.1 xy.2) (fun _ => continuous_const)
    (Eventually.of_forall fun _ => low) (Eventually.of_forall fun _ => high)

def later (t : ℝ) : Track L where
  atZ z := X (z+t)
  anti _ _ h := X.anti (add_le_add_left h t)
  finite := X.finite.subset (by rintro _ ⟨z,rfl⟩; exact ⟨z+t,rfl⟩)
  low := (tendsto_atBot_add_const_right _ _ tendsto_id).eventually X.low
  high := (tendsto_atTop_add_const_right _ _ tendsto_id).eventually X.high

@[simp] lemma later_atZ (t z : ℝ) : X.later t z = X (z+t) := rfl

private def origin (L : Type*) [Lattice L] [BoundedOrder L] : Track L where
  atZ z := if z ≤ 0 then ⊤ else ⊥
  anti _ _ h := by dsimp; split_ifs <;> simp_all; order
  finite := (Set.toFinite {⊥,⊤}).subset (by rintro _ ⟨z,rfl⟩; dsimp; split <;> simp)
  low := (eventually_le_atBot 0).mono fun _ h => ite_eq_left h
  high := (eventually_gt_atTop 0).mono fun _ h => ite_eq_right (not_le.mpr h)

private lemma origin_atZ (z : ℝ) : origin L z = if z ≤ 0 then ⊤ else ⊥ := rfl

private lemma origin_shift (v : Val L) {t : ℝ} (t0 : 0 ≤ t) :
    (∫ z, v (origin L z) - v (origin L (z+t))) = t * (v ⊤ - v ⊥) := by
  have eq : (fun z => v (origin L z) - v (origin L (z+t))) =
      (Set.Ioc (-t) 0).indicator fun _ => v ⊤ - v ⊥ := by
    ext z
    simp only [origin_atZ, Set.indicator, Set.mem_Ioc]
    split_ifs <;> grind
  rw [eq, integral_indicator measurableSet_Ioc, setIntegral_const]
  simp [Real.volume_real_Ioc_of_le (neg_nonpos.mpr t0)]

lemma shift (v : Val L) {t : ℝ} (t0 : 0 ≤ t) :
    (∫ z, v.gap (X z) (X.later t z)) = t * (v ⊤ - v ⊥) := by
  let f := fun z => v (X z) - v (origin L z)
  have hi : Integrable f := X.cross _ (fun x y => v x - v y) (sub_self _) (sub_self _)
  have ho : Integrable fun z => v (origin L z) - v (origin L (z+t)) :=
    (origin L).cross ((origin L).later t) (fun x y => v x - v y) (sub_self _) (sub_self _)
  have eq : (fun z => v.gap (X z) (X.later t z)) =
      (fun z => (v (origin L z) - v (origin L (z+t))) + (f z - f (z+t))) := by
    ext z
    rw [later_atZ, v.gap_of_ge (X.anti (le_add_of_nonneg_right t0))]
    unfold f; ring
  rw [eq, integral_add ho (hi.sub' (hi.comp_add_right _)), origin_shift v t0,
    integral_sub hi (hi.comp_add_right _), integral_add_right_eq_self, sub_self, add_zero]

end Track
end Conjectures.Bsd.ShaPackA.Thermal

/- Path/Sort -/
namespace Conjectures.Bsd.ShaPackA.Thermal

open MeasureTheory Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {L : Type*} [Lattice L] [BoundedOrder L]
  (v : Val L) (X Y : Track L)

def error := ∫ z, v.d1 (X z) (Y z)

private def slip := ∫ z, v.gap (X z) (Y z)

lemma int_error : Integrable (fun z => v.d1 (X z) (Y z)) := X.cross Y _ (by simp) (by simp)

private lemma int_slip : Integrable (fun z => v.gap (X z) (Y z)) :=
  X.cross Y _ (by simp) (by simp)

lemma error_nn : 0 ≤ error v X Y := integral_nonneg fun _ => v.d1_nonneg ..

lemma error_symm : error v X Y = error v Y X :=
  integral_congr_ae (Eventually.of_forall fun _ => v.d1_comm ..)

@[simp] lemma error_self : error v X X = 0 := by simp [error]

lemma error_triangle (Z) : error v X Z ≤ error v X Y + error v Y Z := by
  unfold error
  rw [← integral_add (int_error ..) (int_error ..)]
  exact integral_mono (int_error ..) ((int_error ..).add (int_error ..))
    (fun _ => v.d1_triangle ..)

private lemma error_eq : error v X Y = slip v X Y + slip v Y X :=
  integral_add (int_slip ..) (int_slip ..)

private lemma slip_later {t : ℝ} (t0 : 0 ≤ t) :
    slip v X Y ≤ t * (v ⊤ - v ⊥) + slip v (X.later t) Y := by
  rw [← X.shift v t0, slip, slip, ← integral_add (int_slip ..) (int_slip ..)]
  exact integral_mono (int_slip ..) ((int_slip ..).add (int_slip ..))
    (fun _ => v.gap_triangle ..)

private lemma slip_le {t : ℝ} (t0 : 0 ≤ t) (h : ∀ z, X (z+t) ≤ Y z) :
    slip v X Y ≤ t * (v ⊤ - v ⊥) := by
  refine (slip_later v X Y t0).trans (add_le_of_nonpos_right ?_)
  exact integral_nonpos fun z => (v.gap_of_le (h z)).le

lemma error_interleave {t : ℝ} (t0 : 0 ≤ t)
    (h : ∀ z, X (z+t) ≤ Y z) (g : ∀ z, Y (z+t) ≤ X z) :
    error v X Y ≤ 2*t * (v ⊤ - v ⊥) := by
  rw [error_eq]
  linear_combination slip_le v X Y t0 h + slip_le v Y X t0 g

structure Sorts (F : ℝ → L → ℝ) : Prop where
  nn z x : 0 ≤ F z x
  cont x : Continuous (fun z => F z x)
  sub z : Submod (F z)
  slope z t x y : F (z+t) x - F (z+t) y = (F z x - F z y) + t * (v x - v y)
  low : ∀ᶠ z in atBot, F z ⊤ = 0
  high : ∀ᶠ z in atTop, F z ⊥ = 0

namespace Sorts
variable {v} {F : ℝ → L → ℝ}

lemma integrable (s : Sorts v F) : Integrable (fun z => F z (X z)) :=
  X.integrable s.cont s.low s.high

lemma sort (s : Sorts v F) (z t x y) :
    t * v.gap x y ≤ F (z+t) x + F z y := by
  rw [v.gap_eq]
  linear_combination s.sub z x y - s.slope z t x (x ⊓ y) +
    s.nn (z+t) (x ⊓ y) + s.nn z (x ⊔ y)

private lemma part (s : Sorts v F) {t} (ht : 0 < t) :
    slip v X Y ≤ t * (v ⊤ - v ⊥) + ((∫ z, F z (X z)) + (∫ z, F z (Y z)))/t := by
  refine (slip_later v X Y ht.le).trans (add_le_add_right ((le_div_iff₀' ht).mpr ?_) _)
  rw [slip, ← integral_const_mul, ← integral_add_right_eq_self (fun z => F z (X z)) t,
    ← integral_add ((s.integrable X).comp_add_right _) (s.integrable Y)]
  exact integral_mono ((int_slip ..).const_mul _)
    (((s.integrable X).comp_add_right _).add (s.integrable Y)) (fun _ => s.sort ..)

lemma bound (s : Sorts v F) {t} (ht : 0 < t) :
    error v X Y ≤ 2*t * (v ⊤ - v ⊥) +
      (2/t) * ((∫ z, F z (X z)) + (∫ z, F z (Y z))) := by
  rw [error_eq]
  linear_combination s.part X Y ht + s.part Y X ht

end Sorts

end Conjectures.Bsd.ShaPackA.Thermal

/- Path/Box -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open MeasureTheory Filter

abbrev strip (p : Level) := Set.Icc (-(2*M p)) (2*M p)

lemma outside {p : Level} {z} (h : z ∉ strip p) :
    z < -(2*M p) ∨ 2*M p < z := by
  simpa only [strip, Set.mem_Icc, not_and_or, not_le] using h

lemma strip_const (p : Level) (c : ℝ) :
    (∫ _ in strip p, c) = 4 * M p * c := by
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith [M_pos p]), smul_eq_mul]
  ring

variable {L : Type*} [Lattice L] [BoundedOrder L]

structure Boxed (p : Level) (X : Track L) : Prop where
  lo {z} : z < -(2*M p) → X z = ⊤
  hi {z} : 2*M p < z → X z = ⊥

lemma Boxed.agree {p : Level} {X Y : Track L} (x : Boxed p X) (y : Boxed p Y)
    {z} (h : z ∉ strip p) : X z = Y z := by
  rcases outside h with l|u
  · rw [x.lo l, y.lo l]
  · rw [x.hi u, y.hi u]

variable (p : Level)

def snap (z : ℝ) := ⌊z / δ p⌋

lemma snap_mono : Monotone (snap p) :=
  fun _ _ h => Int.floor_mono (div_le_div_of_nonneg_right h (δ_pos p).le)

lemma snap_err (z) : |z - snap p z * δ p| ≤ δ p := by
  unfold snap
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ (δ_pos p)).mp (Int.floor_le _)))]
  linear_combination ((div_lt_iff₀ (δ_pos p)).mp (Int.lt_floor_add_one (z / δ p))).le

variable {f : ℝ → L}

def train (hf : Antitone f) : Track L where
  atZ z := if z < -(2*M p) then ⊤ else if 2*M p < z then ⊥ else f (snap p z * δ p)
  anti _ _ h := by
    dsimp
    split_ifs <;> try order
    exact hf (mul_le_mul_of_nonneg_right (Int.cast_le.mpr (snap_mono p h)) (δ_pos p).le)
  finite := by
    let g := fun i : ℤ => f (i * δ p)
    let s := Set.finite_Icc (snap p (-(2*M p))) (snap p (2*M p))
    apply (((s.image g).insert ⊥).insert ⊤).subset
    rintro _ ⟨z,rfl⟩
    dsimp
    split_ifs with lo hi
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨_,⟨snap_mono p (not_lt.mp lo),snap_mono p (not_lt.mp hi)⟩,rfl⟩)
  low := (eventually_lt_atBot _).mono fun _ h => ite_eq_left h
  high := by
    filter_upwards [eventually_gt_atTop (2*M p)] with z hz
    rw [ite_eq_right (by linarith [M_pos p]), ite_eq_left hz]

lemma train_box (hf : Antitone f) : Boxed p (train p hf) where
  lo h := ite_eq_left h
  hi h := (ite_eq_right (by linarith [M_pos p])).trans (ite_eq_left h)

lemma train_in (hf : Antitone f) {z} (hz : z ∈ strip p) :
    train p hf z = f (snap p z * δ p) :=
  (ite_eq_right (not_lt.mpr hz.1)).trans (ite_eq_right (not_lt.mpr hz.2))

end Conjectures.Bsd.ShaPackA.Thermal

/- Prediction/Signal -/
namespace Conjectures.Bsd.ShaPackA.Thermal.Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}
  (r : Frame D) (n : ℕ)

section
variable (l : Option ι)

lemma strike_low {z} (hz : z < -(2*M p)) : r.strike n l z = ⊤ := by
  rw [strike, (D.probe_bound l).cut_top (by linarith [M_pos p])]
  exact r.gate_top n

lemma strike_high {z} (hz : 2*M p < z) : r.strike n l z = ⊥ := by
  rw [strike, (D.probe_bound l).cut_bot (by linarith [M_pos p])]
  exact r.gate_bot n

end

variable (i : ι)

def signal : Track r.Tan where
  atZ := r.strike n (some i)
  anti _ _ h := r.gate_mono n (antitone_cut _ h)
  finite := ((D.step (some i)).image (r.gate n)).subset
    (by rintro _ ⟨z,rfl⟩; exact ⟨_,⟨z,rfl⟩,rfl⟩)
  low := (eventually_lt_atBot _).mono fun _ => r.strike_low n _
  high := (eventually_gt_atTop _).mono fun _ => r.strike_high n _

lemma signal_box : Boxed p (r.signal n i) where
  lo := r.strike_low n _
  hi := r.strike_high n _

def miss (z : ℝ) (x : r.Tan) :=
  (N ι / ρ p) * r.h x - r.P n (some i) 1 x + z * r.ν (some i) x + r.premium (some i) z

lemma miss_signal (z) : r.miss n i z (r.signal n i z) = 0 := by
  change r.miss n i z (r.strike ..) = 0
  rw [miss, h_strike]
  linear_combination -r.exercise n (some i) one_pos z

variable [Nonempty ι]

lemma miss_sorts : Sorts (r.ν (some i)) (r.miss n i) where
  nn z x := by
    have t := (r.signed_le n (some i) one_pos z x).trans (r.tail_le n _ one_pos z x)
    have h := mul_nonneg (div_pos (N_pos ι) (ρ_pos p)).le (r.h_nn x)
    unfold miss
    linarith
  cont x := (continuous_const.add (continuous_id.mul continuous_const)).add
    (r.premium_continuous _)
  sub z x y := by
    unfold miss
    linear_combination r.one_sub n i x y + z * (r.ν (some i)).add x y
  slope := by intros; unfold miss; ring
  low := (r.signal n i).low.mono fun z h => h ▸ r.miss_signal n i z
  high := (r.signal n i).high.mono fun z h => h ▸ r.miss_signal n i z

def penalty (z : ℝ) (x : r.Tan) := 𝔼 j, r.miss n j z x

lemma error_signal (X) {t} (ht : 0 < t) :
    error (r.ν (some i)) X (r.signal n i) ≤
      2*t * (r.ν (some i)) ⊤ + (2/t) * (∫ z, r.miss n i z (X z)) := by
  simpa [miss_signal] using (r.miss_sorts n i).bound X (r.signal n i) ht

omit [Nonempty ι] in
lemma penalty_out {X} (bx : Boxed p X) {z} (hz : z ∉ strip p) :
    r.penalty n z (X z) = 0 := by
  have h (j) : r.miss n j z (X z) = 0 := by
    rw [bx.agree (r.signal_box n j) hz, miss_signal]
  simp [penalty, h]

lemma penalty_eq (z x) :
    r.penalty n z x = (N ι / ρ p) * r.h x - r.voices n 1 x +
      z * r.ν none x + (𝔼 i, r.premium (some i) z) := by
  simp [penalty, miss, voices, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect, ν_avg]

lemma int_penalty (X : Track r.Tan) : Integrable fun z => r.penalty n z (X z) := by
  simp only [penalty, Finset.expect, NNRat.smul_def]
  exact (integrable_finsetSum _ fun i _ => (r.miss_sorts n i).integrable X).const_mul _

lemma error_mean (X) {t} (ht : 0 < t) :
    (𝔼 i, error (r.ν (some i)) X (r.signal n i)) ≤
      2*t + (2/t) * (∫ z, r.penalty n z (X z)) := by
  apply (avg_le fun i => r.error_signal n i X ht).trans_eq
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect, ν_avg, ν_total, mul_one]
  simp only [penalty, Finset.expect, NNRat.smul_def]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (r.miss_sorts n i).integrable X)]

end Conjectures.Bsd.ShaPackA.Thermal.Frame

/- Regret/Slice -/
namespace Conjectures.Bsd.ShaPackA.Thermal

namespace Seg
variable {L : Type*} [Lattice L] (I : Seg L)

lemma d_mono {f : L → ℝ} (hf : Monotone f) {J : Seg L} (h : J ≤ I) :
    J.d f ≤ I.d f := sub_le_sub (hf h.2) (hf h.1)

def slice (x : L) := mk (inf_le_inf_left x I.fst_le_snd)

def graded (x : L) := I.left (I.res_mem x)

lemma graded_le (x) : I.graded x ≤ I := I.left_le _

lemma graded_d (x) {f} (h : Submod f) :
    (I.graded x).d f ≤ (I.slice x).d f := by
  have g := h I.fst (x ⊓ I.snd)
  rw [inf_left_comm, inf_eq_left.mpr I.fst_le_snd] at g
  change f (I.fst ⊔ _) - f I.fst ≤ f (x ⊓ I.snd) - f (x ⊓ I.fst)
  linarith

end Seg

namespace Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L} (r : Frame D) (n : ℕ)

def wall (j : D.Edge) := r.gate n (D.wall j)

lemma wall_mono : Monotone (r.wall n) := (r.gate_mono n).comp D.wall_mono

@[simp] lemma wall_zero : r.wall n 0 = ⊥ := by simp [wall]
@[simp] lemma wall_last : r.wall n (Fin.last _) = ⊤ := by simp [wall]

@[simp] lemma h_wall (j) : r.h (r.wall n j) = 0 := r.h_gate ..

def pane (j : D.Slot) : Seg r.Tan := Seg.mk (r.wall_mono n (show j.castSucc < j.succ from Fin.castSucc_lt_succ).le)

lemma pane_snd (j : D.Slot) :
    (r.pane n j).snd = r.strike n none (D.score j) := by
  change r.gate n (D.wall j.succ) = _
  rw [D.wall_succ, strike]

lemma sum_slice (x) (f) :
    ∑ j, ((r.pane n j).slice x).d f = f x - f ⊥ := by
  simpa only [wall_zero, wall_last, inf_top_eq, inf_bot_eq] using! sum_rises (fun j => f (x ⊓ r.wall n j))

variable {c : ℝ}

def tails (c z : ℝ) (x : r.Tan) := 𝔼 i, r.tail n (some i) c z x

lemma d_tails (I : Seg r.Tan) (c z) :
    I.d (r.tails n c z) = 𝔼 i, I.d (r.tail n (some i) c z) := (Finset.expect_sub_distrib ..).symm

lemma d_voices (I : Seg r.Tan) (c) :
    I.d (r.voices n c) = 𝔼 i, I.d (r.P n (some i) c) := (Finset.expect_sub_distrib ..).symm

lemma tails_mono (hc : 0 < c) (z) : Monotone (r.tails n c z) :=
  fun _ _ h => avg_le fun _ => r.tail_mono n _ hc z h

lemma tails_anti (hc : 0 < c) {s t : ℝ} (h : s ≤ t) (I : Seg r.Tan) :
    I.d (r.tails n c t) ≤ I.d (r.tails n c s) := by
  rw [d_tails, d_tails]
  exact avg_le fun _ => r.tail_anti n _ hc h I

lemma tails_dominates (hc : 0 < c) (z) (I : Seg r.Tan) :
    I.d (r.voices n c) - z * I.d (r.ν none) ≤ I.d (r.tails n c z) := by
  rw [d_tails, d_voices, ← d_avg, Finset.mul_expect, ← Finset.expect_sub_distrib]
  exact avg_le fun _ => r.tail_dominates n _ hc z I

def ribbon (j : D.Slot) (s : ℝ) :=
  r.E (fun w => if w.1 = j then max (D.X w - s) 0 else 0)

lemma ribbon_cont (j) : Continuous (r.ribbon j) := by
  refine r.E.continuous fun w => ?_
  split
  · exact (continuous_const.sub continuous_id).max continuous_const
  · exact continuous_const

lemma pane_tail (hc : 0 < c) (l) (j : D.Slot) (s) :
    (r.pane n j).d (r.tail n l c s) =
      r.ν l ⊤ * D.law l (fun w => if w.1 = j then max (D.X w - s) 0 else 0) := by
  change r.tail n l c s (r.gate n (D.wall j.succ)) -
    r.tail n l c s (r.gate n (D.wall j.castSucc)) = _
  rw [r.tail_gate n l hc s (D.wall_mem _) (D.reads_wall l _),
    r.tail_gate n l hc s (D.wall_mem _) (D.reads_wall l _),
    ← mul_sub, ← Read.sub]
  congr 1
  refine Read.congr _ fun w => ?_
  rw [← sub_mul, D.stripe_diff, ite_mul, one_mul, zero_mul]

lemma pane_tails (hc : 0 < c) (j : D.Slot) (s) :
    (r.pane n j).d (r.tails n c s) = r.ribbon j s := by
  rw [d_tails, ribbon, E_run]
  exact avg_congr fun _ => r.pane_tail n hc ..

lemma pane_root_tail (hc : 0 < c) (j : D.Slot) :
    (r.pane n j).d (r.tail n none c (D.score j)) = 0 := by
  rw [r.pane_tail n hc, ν_total, one_mul]
  refine (D.law_diag ?_).trans (D.law none).zero
  simp [Model.X]

end Frame
end Conjectures.Bsd.ShaPackA.Thermal

/- Regret/Cell -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}

namespace Model
variable (D)

def localZ (a z : ℝ) (j : D.Slot) := (z - a * θ p * D.score j) / ρ p

lemma localZ_eq (a z) (j) :
    ρ p * D.localZ a z j = z - a * θ p * D.score j :=
  mul_div_cancel₀ _ (ρ_pos p).ne'

lemma localZ_mono (z) : Monotone (D.localZ 1 z) :=
  fun _ _ h => div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (D.score_anti.antitone h)
      (mul_pos one_pos (θ_pos p)).le) _) (ρ_pos p).le

lemma localZ_shift (z j) :
    D.localZ 2 (z + θ p * D.score j) j = D.localZ 1 z j := by
  unfold localZ
  ring

end Model

namespace Frame
variable (r : Frame D)

lemma sum_ribbon (a z) :
    ∑ j, ρ p * r.ribbon j (D.localZ a z j) = r.call a z := by
  unfold ribbon call
  rw [← Finset.mul_sum, ← Read.sum, ← Read.mul]
  refine r.E.congr fun w => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), mul_max_of_nonneg _ _ (ρ_pos p).le,
    mul_sub, D.localZ_eq, mul_zero, Model.switch, Model.R]
  ring_nf

variable (n : ℕ)

def cell (c a : ℝ) (j : D.Slot) (z : ℝ) (x : r.Tan) :=
  ((r.pane n j).slice x).d (r.Q n c a z) + ρ p * r.ribbon j (D.localZ a z j)

lemma sum_cell (c a z x) : ∑ j, r.cell n c a j z x = r.Q n c a z x := by
  unfold cell
  rw [Finset.sum_add_distrib, sum_slice, Q_bot, sum_ribbon, sub_add_cancel]

lemma cell_cont (c a j x) : Continuous (fun z => r.cell n c a j z x) :=
  ((r.Q_cont n c a _).sub (r.Q_cont n c a _)).add
    (continuous_const.mul ((r.ribbon_cont j).comp
      ((continuous_id.sub continuous_const).div_const _)))

lemma d_Q (c a z) (I : Seg r.Tan) :
    I.d (r.Q n c a z) =
      I.d r.h / c - a * θ p * I.d (r.P n none (a*c)) -
      ρ p * I.d (r.voices n c) + z * I.d (r.ν none) := by
  unfold Seg.d Q H
  ring

variable {c a : ℝ}

lemma cell_nn (hc : 0 < c) (ha : 0 < a) (j z x) :
    0 ≤ r.cell n c a j z x := by
  let I := (r.pane n j).graded x
  unfold cell
  refine le_trans ?_ (add_le_add_left ((r.pane n j).graded_d x (r.Q_sub n hc ha z)) _)
  have cp := mul_pos ha hc
  have root : I.d (r.P n none (a*c)) - D.score j * I.d (r.ν none) ≤ 0 :=
    (r.tail_dominates n none cp (D.score j) I).trans
      (((r.pane n j).d_mono (r.tail_mono n none cp _) ((r.pane n j).graded_le x)).trans_eq
        (r.pane_root_tail n cp j))
  have ends : I.d (r.voices n c) - D.localZ a z j * I.d (r.ν none) ≤
      r.ribbon j (D.localZ a z j) :=
    (r.tails_dominates n hc _ I).trans
      (((r.pane n j).d_mono (r.tails_mono n hc _) ((r.pane n j).graded_le x)).trans_eq
        (r.pane_tails n hc j _))
  have nn : 0 ≤ I.d r.h / c :=
    div_nonneg (sub_nonneg.mpr ((r.h_wall n j.castSucc).trans_le (r.h_nn _))) hc.le
  rw [d_Q]
  change 0 ≤ I.d r.h / c - _ - _ + _ + _
  have := ρ_pos p
  have := θ_pos p
  linear_combination nn + (a * θ p) * root + ρ p * ends +
    I.d (r.ν none) * D.localZ_eq a z j

lemma Q_nn (hc : 0 < c) (ha : 0 < a) (z x) : 0 ≤ r.Q n c a z x :=
  (Finset.sum_nonneg (fun j _ => r.cell_nn n hc ha j z x)).trans_eq (r.sum_cell n c a z x)

end Frame
end Conjectures.Bsd.ShaPackA.Thermal

/- Budget/Free -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}

omit [FlagTheory.{u}] in
lemma exp_second {B : Type*} {u : Filter B} {s : B → ℝ}
    (hs : Tendsto s u (𝓝 0)) (hp : ∀ b, 0 < s b) (x : ℝ) :
    Tendsto (fun b => (exp (s b*x) - 1 - s b*x) / s b^2) u (𝓝 (x^2/2)) := by
  have h := (hs.mul_const x).abs
  rw [zero_mul, abs_zero] at h
  have g := hs.mul_const (|x|^3*(4/(6*3)))
  rw [zero_mul] at g
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ g)
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with b hb
  have a := hp b
  have e := exp_bound hb (by decide : 0 < 3)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_mul, abs_of_pos a] at e
  rw [Real.dist_eq, div_sub' (by positivity), abs_div,
    abs_of_pos (sq_pos_of_pos a), div_le_iff₀ (by positivity)]
  ring_nf at e ⊢
  exact e

namespace Bin
variable (b : Bin D)

def E := Read.mixture (fun i => D.law (some i)) (fun i => b.m_nn (some i) b.I.snd_mem)

lemma E_run (f) : b.E f = 𝔼 i, b.m (some i) b.I.snd * D.law (some i) f :=
  Read.mixture_run ..

lemma E_const (c) : b.E (fun _ => c) = b.I.d b.X.game.b * c := by
  rw [E_run, Lab.d_b, Finset.expect_mul]
  exact avg_congr fun i => by rw [D.law_const]; rfl

lemma E_center : b.E (fun w => D.X w - D.R w) = 0 := by
  simp [E_run, Read.sub, D.X_mean, D.R_mean]

def free (s : ℝ) := b.E (fun w => exp (s * (D.X w - D.R w)))

end Bin

namespace Frame
variable (r : Frame D)

lemma lim_E {f : Bin D → D.Ω → ℝ} {g} (h : ∀ w, Tendsto (fun b => f b w) r.u (𝓝 (g w))) :
    Tendsto (fun b => b.E (f b)) r.u (𝓝 (r.E g)) := by
  simp_rw [Bin.E_run, E_run]
  exact tendsto_avg fun i => (r.lim_ν (some i) ⊤).mul ((D.law _).limit h)

def baseline := r.E (fun w => (D.X w - D.R w)^2 / 2)

lemma baseline_ge : (1 - δ p) / 2 ≤ r.baseline := by
  rw [baseline, ← r.E_const ((1 - δ p) / 2), E_run, E_run]
  refine avg_le fun i => mul_le_mul_of_nonneg_left ?_ (r.ν_nn ..)
  rw [D.law_const, Read.div]
  exact div_le_div_of_nonneg_right (D.variance i) (by norm_num)

lemma lim_free {c : ℝ} (hc : 0 < c) :
    Tendsto (fun b => (b.free (b.t*c) - 1) / (b.t*c)^2) r.u (𝓝 r.baseline) := by
  have err : Tendsto (fun b => (1 - b.I.d b.X.game.b) / (b.t*c)^2) r.u (𝓝 0) := by
    have t := ((r.lim.pow 2).const_mul (K p)).div_const (c^2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div] at t
    refine squeeze_zero (fun b => div_nonneg (sub_nonneg.mpr b.btotal_le) (sq_nonneg _))
      (fun b => ?_) t
    have := b.pos
    field_simp
    linear_combination b.btotal_ge
  have main : Tendsto (fun b => b.E (fun w =>
      (exp (b.t*c*(D.X w - D.R w)) - 1 - b.t*c*(D.X w - D.R w)) / (b.t*c)^2))
      r.u (𝓝 r.baseline) :=
    r.lim_E (fun w => exp_second (r.lim_scale c) (fun b => mul_pos b.pos hc) _)
  rw [← sub_zero r.baseline]
  refine (main.sub err).congr fun b => ?_
  rw [Read.div, Read.sub, Read.sub, Read.mul, Bin.E_center, Bin.E_const, Bin.free]
  ring

end Frame
end Conjectures.Bsd.ShaPackA.Thermal

/- Budget/Raw -/
namespace Conjectures.Bsd.ShaPackA.Thermal.Bin
open MeasureTheory
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L} (b : Bin D)

def leftPrice (p : Level) (s z r : ℝ) := exp ((z - s*r)/ρ p)
def rightPrice (p : Level) (s z x : ℝ) := exp ((s*x - z)/θ p)

def classical (s z : ℝ) :=
  b.E fun w => min (leftPrice p s z (D.R w)) (rightPrice p s z (D.X w))

lemma classical_int (s) : Integrable (b.classical s) :=
  b.E.integrable fun _ => integrable_tent ..

lemma classical_integral (s) : (∫ z, b.classical s z) = b.free s := by
  change (∫ z, b.E (fun w => tent p (s * D.R w) (s * D.X w) z)) = _
  rw [b.E.integral (f := fun z w => tent p (s * D.R w) (s * D.X w) z)
    (fun w => integrable_tent ..)]
  exact b.E.congr fun w => by rw [integral_tent, mul_sub]

variable (n : ℕ)

def test (s : ℝ) := (b.X.kick s (D.reg (b.j n))).game

variable {s c : ℝ}

lemma post_total (hs : 0 < s) (l) {k f} (h : D.Reads k (D.probe l) f) (z : ℝ) :
    exp (-α p l * z) * b.postM n l s (D.probe l) b.I.snd =
      b.m l b.I.snd * D.law k (fun w => exp (α p l * (s*f w - z))) := by
  have g := b.post_gate n l s (D.probe_cap l) (D.probe_lives l) D.base.top_mem
  rw [gate_top, h.mass (D.reads_top k) (α_ne p l) hs.le (D.probe_cap _)] at g
  rw [g, mul_left_comm, ← Read.mul]
  congr 1
  refine Read.congr _ fun w => ?_
  rw [one_mul, ← exp_add]
  ring_nf

lemma root_total (hs : 0 < s) (i : ι) (z) :
    D.law (some i) (fun w => leftPrice p s z (D.R w)) =
      (b.test n s).cost b.I z b.I.snd := by
  have g := b.post_total n hs none (D.reads_R (some i)) z
  rw [m_root, one_mul, α, neg_neg, one_div_mul_eq_div] at g
  rw [Game.cost_snd]
  refine (D.law _).congr ?_ |>.trans g.symm
  intro w
  unfold leftPrice
  ring_nf

lemma end_total (hs : 0 < s) (z) :
    b.E (fun w => rightPrice p s z (D.X w)) =
      (b.test n s).cost b.I z b.I.fst := by
  rw [E_run, Game.cost_fst, test, Lab.d_b, Finset.mul_expect]
  refine avg_congr fun i => ?_
  have g := b.post_total n hs (some i) (D.reads_X (some i)) z
  simp only [α, neg_mul, one_div_mul_eq_div] at g
  rw [neg_div]
  exact g.symm

lemma classical_snd (hs : 0 < s) (z) :
    b.classical s z ≤ (b.test n s).cost b.I z b.I.snd := by
  have g : b.classical s z ≤ b.E (fun w => leftPrice p s z (D.R w)) :=
    b.E.mono fun _ => min_le_left ..
  refine g.trans ?_
  simp_rw [E_run, b.root_total n hs, ← Finset.expect_mul]
  exact mul_le_of_le_one_left ((b.test n s).cost_nn _ _ b.I.snd_mem)
    (by simpa [Lab.d_b] using! b.btotal_le)

lemma classical_fst (hs : 0 < s) (z) :
    b.classical s z ≤ (b.test n s).cost b.I z b.I.fst := by
  rw [← b.end_total n hs]
  exact b.E.mono fun _ => min_le_right ..

def play (c z : ℝ) := b.shock n c (shift (D.probe none) (-z))
  (fun i => shift (D.probe (some i)) (-z))

lemma play_eq (hc : 0 < c) (z x) :
    b.play n c z x =
      ((b.test n (b.t*c)).cost b.I (b.t*c*z) x -
       (b.test n (b.t*c)).cost b.I (b.t*c*z) b.I.fst) / (K p * (b.t*c)) := by
  have u :=
    (show (𝔼 i, b.postM n (some i) (b.t*c) (D.probe (some i)) x) =
      (b.test n (b.t*c)).b x - (b.test n (b.t*c)).b b.I.fst from Finset.expect_sub_distrib ..)
  simp only [play, shock, b.post_shift n _ (mul_pos b.pos hc) (D.probe_cap _), α, neg_mul,
    one_div_mul_eq_div, mul_neg, neg_neg, ← Finset.mul_expect, u]
  rw [Game.cost, Game.cost, neg_div,
    show b.postM n none (b.t*c) (D.probe none) x =
      (b.test n (b.t*c)).a x - (b.test n (b.t*c)).a b.I.fst from rfl]
  ring

def cash (s z : ℝ) :=
  b.E fun w => max ((rightPrice p s (s*z) (D.X w) - leftPrice p s (s*z) (D.R w)) /
    (K p * s)) 0

def excess (s z : ℝ) :=
  ((b.test n s).risk b.I (s*z) - b.classical s (s*z)) / (K p * s)

lemma cash_eq (hs : 0 < s) (z) :
    b.cash s z =
      ((b.test n s).cost b.I (s*z) b.I.fst - b.classical s (s*z)) / (K p * s) := by
  rw [← b.end_total n hs, classical, ← Read.sub, ← Read.div]
  refine b.E.congr fun w => ?_
  rw [← zero_div (K p*s), max_div_div_right (mul_pos (K_pos p) hs).le]
  rw [sub_inf, sub_self]

lemma excess_eq (hc : 0 < c) {z x}
    (h : (b.test n (b.t*c)).Opt b.I (b.t*c*z) x) :
    b.excess n (b.t*c) z = b.play n c z x + b.cash (b.t*c) z := by
  rw [excess, h.risk, b.play_eq n hc, b.cash_eq n (mul_pos b.pos hc), ← add_div,
    sub_add_sub_cancel]

lemma band_probe (hs : 0 < s) :
    (b.test n s).Band b.I (-(b.t^4)-s*M p) (s*M p) := by
  simpa using! b.band.perturb (b.X.near_kick hs.le (D.reg_bound (b.j n)))

lemma excess_tail (hs : 0 < s) (ht : b.t^4 ≤ s*M p) {z}
    (hz : z ∉ Set.Icc (-(2*M p)) (2*M p)) :
    0 ≤ b.excess n s z := by
  refine div_nonneg (sub_nonneg.mpr ?_) (mul_pos (K_pos p) hs).le
  rcases (show z < -(2*M p) ∨ 2*M p < z from
    (not_and_or.mp hz).imp not_le.mp not_le.mp) with h|h
  · have l : s*z ≤ -(b.t^4)-s*M p := by
      linear_combination s * h.le + ht
    exact (b.classical_snd n hs _).trans_eq ((b.band_probe n hs).low.lower l).risk.symm
  · have l : s*M p ≤ s*z := mul_le_mul_of_nonneg_left (by linarith [M_pos p]) hs.le
    exact (b.classical_fst n hs _).trans_eq ((b.band_probe n hs).high.higher l).risk.symm

lemma excess_int (hs : 0 < s) : Integrable (b.excess n s) :=
  ((((b.test n s).risk_int b.I).sub (b.classical_int s)).comp_mul_left' hs.ne').div_const _

lemma excess_integral (hs : 0 < s) :
    K p * (∫ z, b.excess n s z) =
      ((b.test n s).value b.I - b.free s) / s^2 := by
  unfold excess
  rw [integral_div, Measure.integral_comp_mul_left
        (fun z => (b.test n s).risk b.I z - b.classical s z) s,
    integral_sub ((b.test n s).risk_int _) (b.classical_int s),
    abs_of_pos (inv_pos.mpr hs), classical_integral, smul_eq_mul, Game.value]
  have := K_pos p
  field_simp

def gain (s : ℝ) :=
  (b.free s - 1) / s^2 + K p * ∫ z in Set.Icc (-(2*M p)) (2*M p), b.excess n s z

lemma gain_le (hs : 0 < s) (ht : b.t^4 ≤ s*M p) :
    b.gain n s ≤ ((b.test n s).value b.I - b.X.game.value b.I) / s^2 := by
  have h : (∫ z in Set.Icc (-(2*M p)) (2*M p), b.excess n s z) ≤ ∫ z, b.excess n s z :=
    LE.le.trans_eq (le_add_of_nonneg_right
      (setIntegral_nonneg measurableSet_Icc.compl fun _ hz => b.excess_tail n hs ht hz))
      (integral_add_compl measurableSet_Icc (b.excess_int n hs))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (K_pos p).le)).trans ?_
  rw [b.excess_integral n hs, ← add_div, add_comm, sub_add_sub_cancel]
  exact div_le_div_of_nonneg_right (sub_le_sub_left b.value_le _) (sq_nonneg _)

end Conjectures.Bsd.ShaPackA.Thermal.Bin

/- Budget/Minimum -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}

omit [FlagTheory.{u}] in
private lemma limit_spread (p : Level) {B : Type*} {u : Filter B} {s z : B → ℝ} {t}
    (hs : Tendsto s u (𝓝 0)) (hp : ∀ b, 0 < s b) (hz : Tendsto z u (𝓝 t)) (x y : ℝ) :
    Tendsto (fun b =>
      (Bin.rightPrice p (s b) (s b*z b) x - Bin.leftPrice p (s b) (s b*z b) y) /
        (K p * s b)) u (𝓝 (ρ p*x + θ p*y - t)) := by
  rw [show ρ p*x + θ p*y - t = (ρ p * (x-t)) - (θ p * (t-y)) by
    linear_combination t * ρ_add_θ p]
  refine ((pulse_limit (K p) hs ((hz.const_sub x).const_mul (ρ p))).sub
    (pulse_limit (K p) hs ((hz.sub_const y).const_mul (θ p)))).congr fun b => ?_
  rw [pulse_div (K_pos p).ne' (hp b).ne', pulse_div (K_pos p).ne' (hp b).ne',
    ← sub_div, sub_sub_sub_cancel_right, mul_left_comm (s b) (ρ p), mul_left_comm (s b) (θ p),
    ← mul_assoc, K_ρ, ← mul_assoc (K p), K_θ]
  rw [one_div_mul_eq_div, one_div_mul_eq_div, mul_sub, mul_sub, Bin.leftPrice, Bin.rightPrice]

namespace Bin
variable (b : Bin D) (n : ℕ)

lemma exists_best (s z : ℝ) :
    ∃ x ∈ D.box (b.j (n+1)), (b.test n s).Opt b.I (s*z) x :=
  Lab.optimal _ ((b.supp (n+1)).kick (D.reg_supported (b.inc (Nat.lt_succ_self n))) s)
    (b.left _) (b.right _) _

def best (s z : ℝ) := (b.exists_best n s z).choose

lemma best_mem (s z) {k} (h : n < k) : b.best n s z ∈ D.box (b.j k) :=
  D.box_mono (b.inc.monotone h) (b.exists_best n s z).choose_spec.1

lemma best_opt (s z) : (b.test n s).Opt b.I (s*z) (b.best n s z) :=
  (b.exists_best n s z).choose_spec.2

lemma best_anti {s} (hs : 0 < s) : Antitone (b.best n s) := by
  intro z z' h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (b.best_opt n s z).antitone (b.best_opt n s z') (Lab.strict _ _)
    (mul_lt_mul_of_pos_left h hs)

lemma best_play {c} (hc : 0 < c) (z) {x} (hx : x ∈ b.I) :
    b.play n c z (b.best n (b.t*c) z) ≤ b.play n c z x := by
  rw [b.play_eq n hc, b.play_eq n hc, ← (b.best_opt ..).risk]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (Game.risk_le_cost _ _ _ hx) _)
    (mul_pos (K_pos p) (mul_pos b.pos hc)).le

lemma best_nonpos {c} (hc : 0 < c) (z) : b.play n c z (b.best n (b.t*c) z) ≤ 0 :=
  (b.best_play n hc z b.I.fst_mem).trans_eq (by rw [b.play_eq n hc, sub_self, zero_div])

def feePart (n : ℕ) (c z : ℝ) (x : L) (l : Option ι) :=
  b.reply n l (b.t*c) (shift (D.probe l) (-z)) x

lemma play_split {c} (hc : 0 < c) (z x) :
    b.play n c z x = b.charge x / c - θ p * b.feePart n c z x none -
      ρ p * (𝔼 i, b.feePart n c z x (some i)) :=
  b.shock_eq n hc ..

end Bin

namespace Frame
variable (r : Frame D) (n : ℕ) {c : ℝ}
  {z : Bin D → ℝ} {t : ℝ}

lemma lim_cash (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) :
    Tendsto (fun b => b.cash (b.t*c) (z b)) r.u (𝓝 (r.call 1 t)) := by
  refine r.lim_E fun w => ?_
  rw [Model.switch, one_mul]
  exact (limit_spread p (r.lim_scale c) (fun b => mul_pos b.pos hc) hz ..).max tendsto_const_nhds

lemma best_finite (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) :
    ∃ v, Tendsto (fun b => b.charge (b.best n (b.t*c) (z b))) r.u (𝓝 v) := by
  let x (b : Bin D) := b.best n (b.t*c) (z b)
  have hx (b) : x b ∈ b.I := (b.best_opt ..).mem
  have tf (l) : ∃ v, Tendsto (fun b => b.feePart n c (z b) (x b) l) r.u (𝓝 v) :=
    ⟨_, r.lim_shift n l hc (D.probe_cap _) hz.neg hx⟩
  choose v hv using tf
  refine converges_between (tendsto_const_nhds (x := 0))
    ((((hv none).const_mul (θ p)).add
      ((tendsto_avg fun i => hv (some i)).const_mul (ρ p))).mul_const c)
    fun b => ⟨b.charge_nn (hx b), (div_le_iff₀ hc).mp ?_⟩
  have g := b.best_nonpos n hc (z b)
  rwa [b.play_split n hc, sub_sub, sub_nonpos] at g

lemma lim_test (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) (x : r.Tan) :
    Tendsto (fun b => b.play n c (z b) (x.val b) + b.cash (b.t*c) (z b))
      r.u (𝓝 (r.Q n c 1 t x)) := by
  have h (l) : Tendsto (fun b => b.feePart n c (z b) (x.val b) l) r.u
      (𝓝 (r.P n l c x + (-t) * r.ν l x)) :=
    r.lim_shift n l hc (D.probe_cap _) hz.neg x.mem
  simp_rw [Bin.play_split _ _ hc]
  rw [Q, H_one]
  refine Tendsto.add ?_ (r.lim_cash hc hz)
  have g := (((r.lim_h x).div_const c).sub ((h none).const_mul (θ p))).sub
    ((tendsto_avg fun i => h (some i)).const_mul (ρ p))
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ν_avg] at g
  convert g using 2
  linear_combination -(t * r.ν none x) * ρ_add_θ p

def picked (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) : r.Tan where
  val b := b.best n (b.t*c) (z b)
  mem b := (b.best_opt ..).mem
  depth := (eventually_gt_atTop n).mono fun _ h b => b.best_mem n _ _ h
  finite := r.best_finite n hc hz

lemma picked_opt (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) (x : r.Tan) :
    r.Q n c 1 t (r.picked n hc hz) ≤ r.Q n c 1 t x :=
  le_of_tendsto_of_tendsto' (r.lim_test n hc hz _) (r.lim_test n hc hz x)
    fun b => add_le_add_left (b.best_play n hc _ (x.mem b)) _

def route (hc : 0 < c) (z : ℝ) :=
  r.picked n hc (tendsto_const_nhds (x := z))

lemma route_anti (hc : 0 < c) : Antitone (r.route n hc) :=
  fun _ _ h b => b.best_anti n (mul_pos b.pos hc) h

def q (c z : ℝ) := ⨅ x, r.Q n c 1 z x

lemma q_picked (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) :
    r.q n c t = r.Q n c 1 t (r.picked n hc hz) :=
  IsLeast.csInf_eq ⟨Set.mem_range_self _, by rintro _ ⟨x,rfl⟩; exact r.picked_opt n hc hz x⟩

lemma q_route (hc : 0 < c) (t) :
    r.q n c t = r.Q n c 1 t (r.route n hc t) :=
  r.q_picked n hc tendsto_const_nhds

lemma q_le (hc : 0 < c) (t x) : r.q n c t ≤ r.Q n c 1 t x := by
  rw [r.q_route n hc]
  exact r.picked_opt n hc _ _

lemma q_nn (hc : 0 < c) (t) : 0 ≤ r.q n c t := by
  rw [r.q_route n hc]
  exact r.Q_nn n hc one_pos ..

lemma q_lip (hc : 0 < c) (s t) :
    r.q n c s ≤ r.q n c t + 2 * |s - t| := by
  rw [r.q_route n hc t]
  exact (r.q_le n hc s _).trans (r.Q_lip ..)

lemma q_cont (hc : 0 < c) : Continuous (r.q n c) := by
  refine LipschitzWith.continuous (K := 2) (LipschitzWith.of_dist_le_mul fun s t => ?_)
  have h := r.q_lip n hc t s
  rw [abs_sub_comm] at h
  simp only [Real.dist_eq, abs_le, NNReal.coe_ofNat]
  constructor <;> linarith [r.q_lip n hc s t]

lemma lim_excess (hc : 0 < c) (hz : Tendsto z r.u (𝓝 t)) :
    Tendsto (fun b => b.excess n (b.t*c) (z b)) r.u (𝓝 (r.q n c t)) := by
  rw [r.q_picked n hc hz]
  refine (r.lim_test n hc hz (r.picked n hc hz)).congr fun b => ?_
  exact (b.excess_eq n hc (b.best_opt n _ _)).symm

end Frame
end Conjectures.Bsd.ShaPackA.Thermal

/- Budget/Limit -/
namespace Conjectures.Bsd.ShaPackA.Thermal.Frame
open MeasureTheory
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L} (r : Frame D) (n : ℕ)

def bill (c : ℝ) := ∫ z in Set.Icc (-(2*M p)) (2*M p), r.q n c z

lemma bill_nn {c} (hc : 0 < c) : 0 ≤ r.bill n c :=
  integral_nonneg (r.q_nn n hc)

lemma lim_gain {c} (hc : 0 < c) :
    Tendsto (fun b => b.gain n (b.t*c)) r.u (𝓝 (r.baseline + K p * r.bill n c)) := by
  refine (r.lim_free hc).add (Tendsto.const_mul _ ?_)
  let s := Set.Icc (-(2*M p)) (2*M p)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let d := ε / (volume.real s + 1)
  have dp : 0 < d := by unfold d; positivity
  have h : ∀ᶠ b in r.u, ∀ z ∈ s, dist (b.excess n (b.t*c) z) (r.q n c z) < d := by
    refine ultra_uniform isCompact_Icc fun _ _ z _ hz => ?_
    have e := (r.lim_excess n hc hz).dist (((r.q_cont n hc).tendsto _).comp hz)
    rw [dist_self] at e
    exact e.eventually (gt_mem_nhds dp)
  filter_upwards [h] with b hb
  rw [bill, dist_eq_norm, ← integral_sub
    (b.excess_int n (mul_pos b.pos hc)).integrableOn
    ((r.q_cont n hc).continuousOn.integrableOn_compact isCompact_Icc)]
  refine (norm_setIntegral_le_of_norm_le_const (C := d)
    (s := s) isCompact_Icc.measure_lt_top (fun z hz => ?_)).trans_lt ?_
  · rw [← dist_eq_norm]
    exact (hb z hz).le
  · refine (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) dp).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)

theorem bill_budget :
    ∀ᶠ b in r.u,
      K p * (𝔼 k : Scales p, r.bill n (scale k)) + b.aux b.I ≤ 5 * δ p := by
  have step (c) (hc : 0 < c) :
      ∀ᶠ b in r.u, (1/2 - 2*δ p) + K p * r.bill n c ≤
        ((b.test n (b.t*c)).value b.I - b.X.game.value b.I) / (b.t*c)^2 := by
    have h : Tendsto (fun b => b.t^3) r.u (𝓝 0) := by simpa using r.lim.pow 3
    filter_upwards [
      (r.lim_gain n hc).eventually (le_mem_nhds (add_lt_add_left
        (show 1/2 - 2*δ p < r.baseline by linarith [r.baseline_ge, δ_pos p]) _)),
      h.eventually (ge_mem_nhds (mul_pos hc (M_pos p)))]
      with b hb ht
    refine hb.trans (b.gain_le n (mul_pos b.pos hc) ?_)
    rw [mul_assoc, show b.t^4 = b.t * b.t^3 by ring]
    exact mul_le_mul_of_nonneg_left ht b.pos.le
  filter_upwards [eventually_all.mpr (fun k : Scales p => step _ (scale_pos k))]
    with b hb
  have e := (add_le_add_left (avg_le hb) (b.aux b.I)).trans_lt (b.pays n)
  have := δ_pos p
  replace e := e.trans_le (mul_le_of_le_one_right (by positivity) b.value_le)
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at e
  linarith

lemma aux_small : ∀ᶠ b in r.u, b.aux b.I ≤ 5 * δ p :=
  (r.bill_budget 0).mono fun _ hb => le_of_add_le_of_nonneg_right hb
    (mul_nonneg (K_pos p).le (avg_nn fun k => r.bill_nn _ (scale_pos k)))

omit [FlagTheory] in
lemma steps_bound (p : Level) : (steps p : ℝ) + 1 ≤ 2 * p.val 110 := by
  have h := Nat.ceil_lt_add_one (p.pos 110).le
  unfold steps
  linarith only [h, p.big (n := 110) (by decide)]

omit [FlagTheory] in
lemma K_ge_one (p : Level) : 1 ≤ K p := by
  have h : 1 ≤ 1 / ρ p := (le_div_iff₀ (ρ_pos p)).mpr
    (by simpa only [one_mul] using (ρ_lt_one p).le)
  exact h.trans (le_add_of_nonneg_right (one_div_pos.mpr (θ_pos p)).le)

lemma bill_small (k : Scales p) : r.bill n (scale k) ≤ 1 / (p.val 850) := by
  obtain ⟨b,hb⟩ := (r.bill_budget n).exists
  have h := (le_div_iff₀' (K_pos p)).mpr
    (le_of_add_le_of_nonneg_left hb (b.budget.nn _))
  refine (single_le_avg (fun i : Scales p => r.bill_nn n (scale_pos i)) k).trans
    ((mul_le_mul_of_nonneg_left h (N_pos _).le).trans ?_)
  simp only [N, Scales, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have hd := δ_pos p
  have hu : 5 * δ p / K p ≤ 5 * δ p :=
    div_le_self (by positivity) (K_ge_one p)
  refine (mul_le_mul (steps_bound p) hu
    (div_nonneg (by positivity) (K_pos p).le) (by have := p.pos 110; positivity)).trans ?_
  rw [δ]
  have h := p.gap (i := 110 + 850) (j := 1000) (a := 10) (by decide) (by norm_num)
  rw [p.add] at h
  field_simp [p.pos 1000, p.pos 850]
  linarith only [h]

end Conjectures.Bsd.ShaPackA.Thermal.Frame

/- Regret/Tilt -/
namespace Conjectures.Bsd.ShaPackA.Thermal.Frame

private lemma walk {k : ℕ} (g : Fin k → Fin (k+1) → ℝ)
    (anti : ∀ j, Antitone (fun i => g i j)) (lo : ∀ i, g i 0 ≤ 0)
    (hi : ∀ i, 0 ≤ g i (Fin.last _)) :
    0 ≤ ∑ i, (g i i.succ - g i i.castSucc) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.sum_sub_distrib, sub_nonneg, Fin.sum_univ_succ, Fin.sum_univ_castSucc
      (fun i : Fin (k+1) => g i i.succ), add_comm _ (∑ _, _)]
    exact add_le_add
      (Finset.sum_le_sum (fun i _ => anti _ Fin.castSucc_lt_succ.le))
      ((lo _).trans (hi _))

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L} (r : Frame D) (n : ℕ) {c : ℝ}

def tilted (c z : ℝ) (x : r.Tan) :=
  ∑ j : D.Slot, r.cell n c 2 j (z + θ p * D.score j) x

lemma tilted_lower_scale (hc : 0 < c) (z x) :
    r.tilted n c z x ≤ r.Q n c 1 z x := by
  rw [tilted, ← sum_cell]
  refine Finset.sum_le_sum fun j _ => ?_
  have sub : ((r.pane n j).slice x).snd ≤ r.strike n none (D.score j) :=
    (r.pane_snd n j) ▸ inf_le_right
  rw [cell, cell, D.localZ_shift, d_Q, d_Q, one_mul c]
  have := θ_pos p
  linear_combination θ p * r.double_on n none hc (D.score j) ((r.pane n j).slice x) sub

private def gapFn (c s : ℝ) (x y : r.Tan) :=
  (r.tails n (2*c) s y - r.tails n (2*c) s (x ⊓ y)) +
    (r.voices n c (x ⊓ y) - r.voices n (2*c) (x ⊓ y))

private lemma gapFn_inc (c s x) (I : Seg r.Tan) :
    I.d (r.gapFn n c s x) = (I.d (r.tails n (2*c) s) - (I.slice x).d (r.tails n (2*c) s)) +
      ((I.slice x).d (r.voices n c) - (I.slice x).d (r.voices n (2*c))) := by
  simp only [Seg.d, gapFn, Seg.slice, Seg.mk_snd, Seg.mk_fst]
  ring

private lemma gapFn_sum (hc : 0 < c) (z x) :
    0 ≤ ∑ j, (r.pane n j).d (r.gapFn n c (D.localZ 1 z j) x) := by
  have hp : 0 < 2*c := by positivity
  refine walk (fun j k => r.gapFn n c (D.localZ 1 z j) x (r.wall n k)) ?_ ?_ ?_
  · intro k i j h
    exact add_le_add_left (r.tails_anti n hp (D.localZ_mono z h)
      (Seg.mk (show x ⊓ r.wall n k ≤ _ from inf_le_right))) _
  · intro j
    simp [gapFn]
  · intro j
    exact add_nonneg
      (sub_nonneg.mpr (r.tails_mono n hp _ inf_le_right))
      (sub_nonneg.mpr (r.voices_double n hc _))

lemma tilted_upper_scale (hc : 0 < c) (z x) :
    r.tilted n c z x ≤ 2 * r.Q n (2*c) 1 z x := by
  have hp : 0 < 2*c := by positivity
  have := ρ_pos p
  rw [tilted, ← sum_cell, Finset.mul_sum, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine (mul_nonneg this.le (r.gapFn_sum n hc z x)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [gapFn_inc, r.pane_tails n hp, cell, cell, d_Q, d_Q, one_mul (2*c), D.localZ_shift]
  linear_combination ρ p * r.tails_dominates n hp (D.localZ 1 z j) ((r.pane n j).slice x) +
    ((r.pane n j).slice x).d (r.ν none) * D.localZ_eq 1 z j

end Conjectures.Bsd.ShaPackA.Thermal.Frame

/- Shear/Weave -/
namespace Conjectures.Bsd.ShaPackA.Thermal

open Filter

variable {L : Type*} [Lattice L] [BoundedOrder L] {k : ℕ}

structure Loom (L : Type*) [Lattice L] [BoundedOrder L] (k : ℕ) where
  wall : Fin (k+1) → L
  mono : Monotone wall
  zero : wall 0 = ⊥
  last : wall (Fin.last _) = ⊤
  shift : Fin k → ℝ
  anti : Antitone shift

namespace Loom
variable (w : Loom L k) (x : Fin k → L)

def row : Fin (k+1) → L := Fin.induction ⊥ (fun j a => a ⊔ (x j ⊓ w.wall j.succ))

lemma row_zero : w.row x 0 = ⊥ := by simp [row]
lemma row_succ (j : Fin k) :
    w.row x j.succ = w.row x j.castSucc ⊔ (x j ⊓ w.wall j.succ) := by simp [row]

lemma row_le (j) : w.row x j ≤ w.wall j := by
  induction j using Fin.induction with
  | zero => rw [row_zero]; exact bot_le
  | succ j ih =>
    rw [row_succ]
    exact sup_le (ih.trans (w.mono Fin.castSucc_lt_succ.le)) inf_le_right

lemma row_ge (j) {a} (h : ∀ i, i.succ ≤ j → a ≤ x i) : a ⊓ w.wall j ≤ w.row x j := by
  cases j using Fin.cases with
  | zero => simp [row_zero, w.zero]
  | succ j =>
    rw [row_succ]
    exact le_sup_of_le_right (inf_le_inf_right _ (h j le_rfl))

def weave := w.row x (Fin.last _)

lemma weave_mono : Monotone w.weave := by
  intro x y h
  suffices ∀ j, w.row x j ≤ w.row y j from this _
  intro j
  induction j using Fin.induction with
  | zero => simp [row_zero]
  | succ j ih =>
    rw [row_succ, row_succ]
    exact sup_le_sup ih (inf_le_inf_right _ (h j))

lemma weave_const (a) : w.weave (fun _ => a) = a := by
  apply le_antisymm
  · suffices ∀ j, w.row (fun _ => a) j ≤ a from this _
    intro j
    induction j using Fin.induction with
    | zero => simp [row_zero]
    | succ j ih => rw [row_succ]; exact sup_le ih inf_le_left
  · simpa [weave, w.last] using w.row_ge (fun _ => a) (Fin.last _) (fun _ _ => le_refl a)

lemma inf_row (hx : Antitone x) (j : Fin k) :
    w.row x j.castSucc ⊓ (x j ⊓ w.wall j.succ) = x j ⊓ w.wall j.castSucc :=
  le_antisymm (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans (w.row_le _ _)))
    (le_inf (w.row_ge x _ fun _ h => hx (le_of_lt h))
      (inf_le_inf_left _ (w.mono Fin.castSucc_lt_succ.le)))

lemma charge (hx : Antitone x) {f} (hf : Submod f) :
    f (w.weave x) - f ⊥ ≤
      ∑ j, (f (x j ⊓ w.wall j.succ) - f (x j ⊓ w.wall j.castSucc)) := by
  have tel := sum_rises (fun j => f (w.row x j))
  rw [row_zero] at tel
  rw [weave, ← tel]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [row_succ, ← w.inf_row x hx j]
  linear_combination hf (w.row x j.castSucc) (x j ⊓ w.wall j.succ)

variable (X : Track L)

def thread (z : ℝ) (j) := X (z + -w.shift j)

lemma thread_anti (z) : Antitone (w.thread X z) :=
  fun _ _ h => X.anti (add_le_add_right (neg_le_neg (w.anti h)) z)

def shear : Track L where
  atZ z := w.weave (w.thread X z)
  anti _ _ h := w.weave_mono (fun _ => X.anti (add_le_add_left h _))
  finite := ((Set.Finite.pi' fun _ => X.finite).image w.weave).subset (by
    rintro _ ⟨z,rfl⟩; exact ⟨_, fun _ => ⟨_,rfl⟩, rfl⟩)
  low := by
    have h : ∀ᶠ z in atBot, ∀ j, w.thread X z j = ⊤ :=
      eventually_all.mpr fun j => (X.later _).low
    exact h.mono fun _ e => (congrArg _ (funext e)).trans (w.weave_const _)
  high := by
    have h : ∀ᶠ z in atTop, ∀ j, w.thread X z j = ⊥ :=
      eventually_all.mpr fun j => (X.later _).high
    exact h.mono fun _ e => (congrArg _ (funext e)).trans (w.weave_const _)

lemma shear_atZ (z : ℝ) : w.shear X z = w.weave (w.thread X z) := rfl

lemma shear_error (v : Conjectures.Bsd.SeedC03.HeckeWeil.AR.Val L) {t} (t0 : 0 ≤ t) (h : ∀ j, |w.shift j| ≤ t) :
    error v X (w.shear X) ≤ 2*t * (v ⊤ - v ⊥) := by
  apply error_interleave _ _ _ t0
  · intro z
    rw [shear_atZ, ← w.weave_const (X _)]
    apply w.weave_mono
    exact fun j => X.anti (add_le_add_right ((neg_le_abs _).trans (h j)) z)
  · intro z
    rw [shear_atZ, ← w.weave_const (X _)]
    apply w.weave_mono
    intro j
    exact X.anti (by linarith only [(le_abs_self _).trans (h j)])

end Loom
end Conjectures.Bsd.ShaPackA.Thermal

/- Shear/Compare -/
namespace Conjectures.Bsd.ShaPackA.Thermal.Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}
  (r : Frame D) (n : ℕ) {c a : ℝ}

lemma Q_sorts (hc : 0 < c) (ha : 0 < a) : Sorts (r.ν none) (r.Q n c a) where
  nn := r.Q_nn n hc ha
  cont := r.Q_cont n c a
  sub := r.Q_sub n hc ha
  slope := by intros; unfold Q; ring
  low := by
    filter_upwards [eventually_all.mpr fun w => eventually_le_atBot (D.switch a w)] with z hz
    have e : r.call a z = r.E (fun w => D.switch a w - z) :=
      r.E.congr fun w => max_eq_left (sub_nonneg.mpr (hz w))
    rw [r.Q_top n hc ha, e, Read.sub, E_switch, E_const]
    ring
  high := by
    filter_upwards [eventually_all.mpr fun w => eventually_ge_atTop (D.switch a w)] with z hz
    rw [Q_bot]
    exact (r.E.congr fun w => max_eq_right (sub_nonpos.mpr (hz w))).trans r.E.zero

variable (X : Track r.Tan)

lemma cell_zero (hc : 0 < c) (ha : 0 < a) (j z x) (h : r.Q n c a z x = 0) :
    r.cell n c a j z x = 0 := by
  rw [← sum_cell, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => r.cell_nn n hc ha _ z x)] at h
  exact h _ (Finset.mem_univ _)

lemma int_cell (hc : 0 < c) (ha : 0 < a) (j) :
    Integrable fun z => r.cell n c a j z (X z) :=
  X.integrable (r.cell_cont n c a j)
    ((r.Q_sorts n hc ha).low.mono fun _ => r.cell_zero n hc ha _ _ _)
    ((r.Q_sorts n hc ha).high.mono fun _ => r.cell_zero n hc ha _ _ _)

def loom : Loom r.Tan D.count where
  wall := r.wall n
  mono := r.wall_mono n
  zero := r.wall_zero n
  last := r.wall_last n
  shift j := θ p * D.score j
  anti _ _ h := mul_le_mul_of_nonneg_left (D.score_anti.antitone h) (θ_pos p).le

abbrev shear := (r.loom n).shear X

lemma shear_error : error (r.ν none) X (r.shear n X) ≤ 2 * (θ p * M p) := by
  have h : ∀ j, |(r.loom n).shift j| ≤ θ p * M p := by
    intro j
    change |θ p * D.score j| ≤ _
    rw [abs_mul, abs_of_pos (θ_pos p)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (D.R_bound (j,j))) (θ_pos p).le
  simpa using (r.loom n).shear_error X (r.ν none) (mul_pos (θ_pos p) (M_pos p)).le h

private def tile (c : ℝ) (j : D.Slot) (z) :=
  r.cell n c 2 j (z+(r.loom n).shift j) (X z)

private lemma int_tile (hc : 0 < c) (j) : Integrable (r.tile n X c j) := by
  let b := (r.loom n).shift j
  simpa using! (r.int_cell n (X.later (-b)) hc two_pos j).comp_add_right b

lemma int_tilted (hc : 0 < c) : Integrable (fun z => r.tilted n c z (X z)) :=
  integrable_finsetSum _ fun _ _ => r.int_tile n X hc _

private lemma charge (hc : 0 < c) (z) :
    r.Q n c 2 z (r.shear n X z) ≤
      ∑ j, r.tile n X c j (z + -(r.loom n).shift j) := by
  unfold tile
  simp only [neg_add_cancel_right, cell, Finset.sum_add_distrib, sum_ribbon]
  rw [← Q_bot (n := n) (c := c), ← sub_le_iff_le_add]
  exact (r.loom n).charge _ ((r.loom n).thread_anti X z) (r.Q_sub n hc two_pos z)

def loss (c a : ℝ) := ∫ z, r.Q n c a z (X z)

lemma shear_cost (hc : 0 < c) :
    r.loss n (r.shear n X) c 2 ≤ ∫ z, r.tilted n c z (X z) := by
  change _ ≤ ∫ z, ∑ j, r.tile n X c j z
  apply (integral_mono ((r.Q_sorts n hc two_pos).integrable _)
    (integrable_finsetSum _ fun j _ =>
      (r.int_tile n X hc j).comp_add_right _) (r.charge n X hc)).trans_eq
  rw [integral_finsetSum _ (fun j _ => (r.int_tile n X hc j).comp_add_right _),
      integral_finsetSum _ (fun j _ => r.int_tile n X hc j)]
  simp only [integral_add_right_eq_self]

lemma shear_small (hc : 0 < c) :
    r.loss n (r.shear n X) c 2 ≤ r.loss n X c 1 :=
  (r.shear_cost n X hc).trans (integral_mono (r.int_tilted n X hc)
    ((r.Q_sorts n hc one_pos).integrable X) fun _ => r.tilted_lower_scale n hc ..)

lemma shear_large (hc : 0 < c) :
    r.loss n (r.shear n X) c 2 ≤ 2 * r.loss n X (2*c) 1 := by
  rw [loss, loss, ← integral_const_mul]
  exact (r.shear_cost n X hc).trans (integral_mono (r.int_tilted n X hc)
    (((r.Q_sorts n (mul_pos two_pos hc) one_pos).integrable X).const_mul 2)
    fun _ => r.tilted_upper_scale n hc ..)

lemma adjacent (Y) (hc : 0 < c) {t} (ht : 0 < t) :
    error (r.ν none) (r.shear n X) (r.shear n Y) ≤
      2*t + (2/t) * (2 * r.loss n X (2*c) 1 + r.loss n Y c 1) := by
  apply ((r.Q_sorts n hc two_pos).bound _ _ ht).trans
  rw [ν_total, ν_bot, sub_zero, mul_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (r.shear_large n X hc) (r.shear_small n Y hc)) (by positivity)) _

end Conjectures.Bsd.ShaPackA.Thermal.Frame

namespace Conjectures.Bsd.ShaPackA.Thermal.Level

variable (p : Level)

lemma compare (a b c : ℕ) (h : a+c < b) :
    1000 * p.val a * (1 / p.val b) ≤ 1 / p.val c := by
  have t := p.gap h (a := 1000) (by norm_num)
  rw [p.add] at t
  field_simp [p.pos b, p.pos c]
  linarith only [t]

lemma compare_inv (b c : ℕ) (h : c < b) : 1000 * (1 / p.val b) ≤ 1 / p.val c := by
  simpa [p.unit] using p.compare 0 b c (by simpa using h)

lemma inv_pos (n : ℕ) : 0 < 1 / p.val n := one_div_pos.mpr (p.pos n)

end Conjectures.Bsd.ShaPackA.Thermal.Level

/- Prediction/Cohere -/
namespace Conjectures.Bsd.ShaPackA.Thermal.Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}
  (r : Frame D) (n : ℕ)

lemma Q_out {X} (bx : Boxed p X) {c} (hc : 0 < c) {z} (hz : z ∉ strip p) :
    r.Q n c 1 z (X z) = 0 := by
  rcases outside hz with h|h
  · rw [bx.lo h, r.Q_low n hc (by linarith [M_pos p])]
  · rw [bx.hi h, r.Q_high n _ (by linarith [M_pos p])]

def model (k : ℕ) := train p (r.route_anti n (scale_pos k))

lemma model_box (k) : Boxed p (r.model n k) := train_box ..

lemma model_in (k) {z} (hz : z ∈ strip p) :
    r.Q n (scale k) 1 z (r.model n k z) ≤ r.q n (scale k) z + 4 * δ p := by
  rw [model, train_in _ _ hz]
  apply (r.Q_lip n _ _ _ (snap p z * δ p) _).trans
  rw [← q_route]
  have h := r.q_lip n (scale_pos k) (snap p z * δ p) z
  rw [abs_sub_comm] at h
  linarith [snap_err p z]

lemma model_loss {k} (hk : k ≤ steps p) :
    r.loss n (r.model n k) (scale k) 1 ≤ 1/(p.val 800) := by
  have hc := scale_pos k
  have iq : IntegrableOn (r.q n (scale k)) (strip p) :=
    (r.q_cont n hc).continuousOn.integrableOn_compact isCompact_Icc
  have ic : IntegrableOn (fun _ => 4 * δ p) (strip p) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  rw [loss, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ => r.Q_out n (r.model_box n k) hc)]
  apply (setIntegral_mono_on
    ((r.Q_sorts n hc one_pos).integrable _).integrableOn
    (iq.add ic) measurableSet_Icc (fun _ hz => r.model_in n k hz)).trans
  rw [integral_add' iq ic, strip_const]
  change r.bill n _ + _ ≤ _
  refine (add_le_add_left (r.bill_small n ⟨k,Nat.lt_succ_of_le hk⟩) _).trans ?_
  unfold δ M
  linarith only [p.compare_inv 850 800 (by decide), p.compare 2 1000 800 (by decide),
    p.inv_pos 800]

def sheared (k) := r.shear n (r.model n k)

lemma link {k} (hk : k+1 ≤ steps p) :
    error (r.ν none) (r.sheared n k) (r.sheared n (k+1)) ≤ 1/(p.val 390) := by
  have ht : 0 < 1/(p.val 400) := one_div_pos.mpr (p.pos _)
  refine (r.adjacent n _ _ (scale_pos (k+1)) ht).trans ?_
  rw [scale_succ]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (r.model_loss n (Nat.le_of_succ_le hk)) zero_le_two)
    (r.model_loss n hk)) (by positivity)) _).trans
  rw [show 2 / (1 / p.val 400) = 2 * p.val 400 by simp [div_eq_mul_inv]]
  linarith only [p.compare_inv 400 390 (by decide), p.compare 400 800 390 (by decide),
    p.inv_pos 390]

lemma walk_links {k} (hk : k ≤ steps p) :
    error (r.ν none) (r.sheared n 0) (r.sheared n k) ≤ k * (1/(p.val 390)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_one_mul]
    exact (error_triangle ..).trans (add_le_add (ih (Nat.le_of_succ_le hk)) (r.link n hk))

abbrev predictor := r.model n (steps p)

lemma cohere :
    error (r.ν none) (r.model n 0) (r.predictor n) ≤ 1/(p.val 76) := by
  have tri := (error_triangle ..).trans (add_le_add (r.shear_error n (r.model n 0))
    ((error_triangle ..).trans (add_le_add (r.walk_links n le_rfl)
      ((error_symm ..).trans_le (r.shear_error n (r.predictor n))))))
  apply tri.trans
  unfold θ M
  have h := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (steps_bound p)) (p.inv_pos 390).le
  linarith only [h, p.compare 2 80 76 (by decide), p.compare 110 390 76 (by decide),
    p.inv_pos 76]

end Conjectures.Bsd.ShaPackA.Thermal.Frame

/- Prediction/Transfer -/
namespace Conjectures.Bsd.ShaPackA.Thermal.Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}
  (r : Frame D) (n : ℕ) {c z : ℝ}

lemma premium_le (z) :
    (𝔼 i, r.premium (some i) z) ≤ r.call 1 z + 2 * θ p * M p := by
  unfold premium
  rw [← E_run, call, ← r.E_const (2 * θ p * M p), ← Read.add]
  refine r.E.mono fun w => max_le ?_ (add_nonneg (le_max_right ..)
    (mul_pos (mul_pos two_pos (θ_pos p)) (M_pos p)).le)
  refine le_trans ?_ (add_le_add_left (le_max_left (D.switch 1 w - z) 0) _)
  rw [Model.switch]
  have := θ_pos p
  linear_combination θ p * (D.X_bound w).2 + θ p * (D.R_bound w).1 -
    D.X w * ρ_add_θ p

lemma voices_lip (hc : 0 < c) (x y) :
    |r.voices n c x - r.voices n c y| ≤ M p * (r.ν none).d1 x y := by
  rw [voices, voices, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  refine (avg_le fun i => r.P_lip n (some i) hc x y).trans_eq ?_
  simp only [← Finset.mul_expect, Val.d1_eq_sub, Finset.expect_sub_distrib, ν_avg]

lemma voices_cap (hc : 0 < c) (x) : |r.voices n c x| ≤ M p := by
  have h := r.voices_lip n hc x ⊥
  rw [voices_bot, sub_zero, Val.d1_of_ge _ bot_le, ν_bot, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (M_pos p).le (r.ν_root_le x))

lemma root_cap (hc : 0 < c) (x) : |r.P n none c x| ≤ M p :=
  (r.P_bound n none hc x).trans (mul_le_of_le_one_right (M_pos p).le (r.ν_root_le x))

lemma charge_le (hc : 0 < c) (hz : z ∈ strip p) (x) :
    r.h x ≤ c * (r.Q n c 1 z x + 3 * M p) := by
  rw [← div_le_iff₀' hc, Q, H, one_mul, one_mul]
  have h := (mul_le_mul_of_nonneg_right hz.1 (r.ν_nn none x)).trans'
    (mul_le_mul_of_nonpos_left (r.ν_root_le x) (neg_nonpos.mpr (mul_pos two_pos (M_pos p)).le))
  have := ρ_pos p
  have := θ_pos p
  linear_combination ρ p * (abs_le.mp (r.voices_cap n hc x)).2 +
    θ p * (abs_le.mp (r.root_cap n hc x)).2 + h + r.call_nn 1 z + M p * ρ_add_θ p

variable [Nonempty ι]

lemma transfer (hc : 0 < c) (hz : z ∈ strip p) (x y) :
    r.penalty n z y ≤
      r.Q n 1 1 z x + 4 * θ p * M p + 3 * M p * (r.ν none).d1 x y +
      (N ι / ρ p * c) * (r.Q n c 1 z y + 3 * M p) := by
  have err : z * (r.ν none y - r.ν none x) ≤ 2 * M p * (r.ν none).d1 x y := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul (abs_le.mpr hz) ((r.ν none).abs_sub_le_d1 x y) (abs_nonneg _)
      (mul_pos two_pos (M_pos p)).le
  rw [penalty_eq, Q, H, div_one, one_mul, one_mul]
  have := N_pos ι
  have := ρ_pos p
  have := θ_pos p
  linear_combination err + r.h_nn x +
    (N ι / ρ p) * r.charge_le n hc hz y + r.premium_le z +
    (abs_le.mp (r.voices_lip n one_pos x y)).2 +
    θ p * (abs_le.mp (r.voices_cap n one_pos x)).1 +
    θ p * (abs_le.mp (r.root_cap n one_pos x)).2 +
    r.voices n 1 x * ρ_add_θ p

private def pad (p : Level) (c : ℝ) := (strip p).indicator (fun _ => c)

omit [FlagTheory] in
private lemma int_pad (p : Level) (c) : Integrable (pad p c) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)

omit [FlagTheory] in
private lemma pad_eq (p : Level) (c) : (∫ z, pad p c z) = 4 * M p * c := by
  rw [pad, integral_indicator measurableSet_Icc, strip_const]

lemma transfer_track (hc : 0 < c) (X) {Y} (b : Boxed p Y) :
    (∫ z, r.penalty n z (Y z)) ≤
      r.loss n X 1 1 + 4*M p * (4 * θ p * M p) + 3 * M p * error (r.ν none) X Y +
      (N ι / ρ p * c) * (r.loss n Y c 1 + 4*M p * (3 * M p)) := by
  have x := (r.Q_sorts n one_pos one_pos).integrable X
  have y := (r.Q_sorts n hc one_pos).integrable Y
  have d := (int_error (r.ν none) X Y).const_mul (3*M p)
  unfold loss error
  rw [← pad_eq, ← pad_eq, ← integral_add x (int_pad ..), ← integral_add y (int_pad ..),
    ← integral_const_mul, ← integral_add (x.fun_add (int_pad ..)) d, ← integral_const_mul,
    ← integral_add ((x.fun_add (int_pad ..)).fun_add d) ((y.fun_add (int_pad ..)).const_mul _)]
  refine integral_mono (r.int_penalty n Y) (((x.fun_add (int_pad ..)).fun_add d).fun_add
    ((y.fun_add (int_pad ..)).const_mul _)) ?_
  intro z
  by_cases hz : z ∈ strip p
  · simpa [pad, hz] using r.transfer n hc hz (X z) (Y z)
  · simp only [penalty_out _ _ b hz, Q_out _ _ b hc hz, pad,
      Set.indicator_of_notMem hz, add_zero, mul_zero]
    exact add_nonneg (r.Q_nn n one_pos one_pos ..)
      (mul_nonneg (by have := M_pos p; positivity) ((r.ν none).d1_nonneg ..))

include r in
lemma tiny_scale : N ι * scale (steps p) ≤ 1 / (p.val 100) := by
  have := p.pos 100
  rw [← log_le_log_iff (mul_pos (N_pos ι) (scale_pos _)) (by positivity),
    log_mul (N_pos ι).ne' (scale_pos _).ne', one_div, log_inv, p.log_eq 100,
    scale, log_pow, one_div, log_inv, mul_neg, ← sub_eq_add_neg, sub_le_comm, sub_neg_eq_add]
  refine (add_le_add_left r.logN _).trans ?_
  have hh := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
  rw [log_inv] at hh
  have hl : (1:ℝ)/2 ≤ log 2 := by linarith only [hh]
  have hb : p.val 110 ≤ (steps p : ℝ) := Nat.le_ceil _
  have hr := mul_le_mul hb hl (by norm_num) (by positivity)
  have he := log_le_sub_one_of_pos (p.pos 1)
  norm_num
  linarith only [he, p.gap (i := 1) (j := 105) (a := 100) (by decide) (by norm_num),
    p.gap (i := 105) (j := 110) (a := 4) (by decide) (by norm_num), hr]

lemma penalty_small :
    (∫ z, r.penalty n z (r.predictor n z)) ≤ 1/(p.val 70) := by
  have h := r.model_loss n (Nat.zero_le _)
  rw [scale_zero] at h
  have := ρ_pos p
  have := N_pos ι
  have := M_pos p
  have := scale_pos (steps p)
  have := p.pos 100
  have := p.pos 800
  apply (r.transfer_track n (scale_pos (steps p)) (r.model n 0) (r.model_box n _)).trans
  rw [div_mul_eq_mul_div]
  apply (add_le_add (add_le_add (add_le_add_left h _)
    (mul_le_mul_of_nonneg_left (r.cohere n) (by positivity)))
    ((mul_le_mul_of_nonneg_left (add_le_add_left (r.model_loss n le_rfl) _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right r.tiny_scale (ρ_pos p).le) (by positivity)))).trans
  have hir : 1 / p.val 100 / ρ p ≤ 2 * (1 / p.val 100) := by
    rw [div_le_iff₀ (ρ_pos p)]
    nlinarith only [mul_le_mul_of_nonneg_left (ρ_half p).le (p.inv_pos 100).le]
  have hx : 1 / p.val 800 ≤ 1 := by
    rw [div_le_iff₀ (p.pos 800), one_mul]
    exact le_trans (by norm_num) (p.big (by decide)).le
  unfold M θ
  have hy : 1 / p.val 800 + 4 * p.val 2 * (3 * p.val 2) ≤ 13 * p.val 4 := by
    have he : p.val 4 = p.val 2 * p.val 2 := p.add 2 2
    linarith only [hx, he, p.big (n := 4) (by decide)]
  have ht := mul_le_mul hir hy (by have := p.pos 2; positivity) (by positivity)
  have he : p.val 4 = p.val 2 * p.val 2 := p.add 2 2
  have hc := p.compare 4 80 70 (by decide)
  rw [he] at hc
  linarith only [ht, hc, p.compare 2 76 70 (by decide), p.compare 4 100 70 (by decide),
    p.compare_inv 800 70 (by decide), p.inv_pos 70]

theorem prediction :
    (𝔼 i, error (r.ν (some i)) (r.predictor n) (r.signal n i)) ≤ 1/(p.val 30) := by
  have ht : 0 < 1/(p.val 34) := one_div_pos.mpr (p.pos _)
  refine (r.error_mean n _ ht).trans
    ((add_le_add_right (mul_le_mul_of_nonneg_left (r.penalty_small n) (by positivity)) _).trans ?_)
  rw [show 2 / (1 / p.val 34) = 2 * p.val 34 by simp [div_eq_mul_inv]]
  linarith only [p.compare_inv 34 30 (by decide), p.compare 34 70 30 (by decide),
    p.inv_pos 30]

end Conjectures.Bsd.ShaPackA.Thermal.Frame

/- Purity/Draw -/
namespace Conjectures.Bsd.ShaPackA.Thermal

structure Draw (L : Type*) (ι : Type*) [Lattice L] where
  color : ι → Seg L → ℝ
  nn (i I) : 0 ≤ color i I
  split (i) (I : Seg L) {x} (h : x ∈ I) : color i (I.left h) + color i (I.right h) = color i I

namespace Draw

variable {L : Type*} {ι : Type*} [Fintype ι] [Lattice L] (d : Draw L ι) (I : Seg L)

def mass := ∑ i, d.color i I

lemma mass_nn : 0 ≤ d.mass I := Finset.sum_nonneg fun _ _ => d.nn ..

lemma mass_split {x} (h : x ∈ I) :
    d.mass (I.left h) + d.mass (I.right h) = d.mass I := by
  simp only [mass, ← Finset.sum_add_distrib, d.split]

lemma budget : Budget d.mass := ⟨d.mass_nn, fun I _ h => (d.mass_split I h).le⟩

lemma color_le (i) : d.color i I ≤ d.mass I :=
  Finset.single_le_sum (fun i _ => d.nn i I) (Finset.mem_univ i)

def post (i) := d.color i I / d.mass I

lemma post_nn (i) : 0 ≤ d.post I i := div_nonneg (d.nn ..) (d.mass_nn I)

lemma post_mul (i) : d.post I i * d.mass I = d.color i I := by
  rcases (d.mass_nn I).eq_or_lt with h|h
  · rw [← h, mul_zero]; exact le_antisymm (d.nn ..) ((d.color_le I i).trans_eq h.symm)
  · exact div_mul_cancel₀ _ h.ne'

lemma post_sum (h : 0 < d.mass I) : ∑ i, d.post I i = 1 := by
  apply mul_right_cancel₀ h.ne'
  simp only [Finset.sum_mul, post_mul, one_mul]
  rfl

def score (b : ι → ℝ) :=
  ∑ i, (2 * b i * d.color i I - b i^2 * d.mass I)

lemma score_split {x} (h : x ∈ I) (b) :
    d.score (I.left h) b + d.score (I.right h) b = d.score I b := by
  unfold score
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← d.mass_split I h, ← d.split i I h]
  ring

lemma score_le_mass (b) : d.score I b ≤ d.mass I := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_nonneg (sq_nonneg (1 - b i)) (d.nn i I)
  linear_combination h + b i^2 * d.color_le I i

def perfect := d.score I (d.post I)

lemma gap (b) :
    d.perfect I - d.score I b = ∑ i, (b i - d.post I i)^2 * d.mass I := by
  rw [perfect, score, score, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← d.post_mul I i]
  ring

lemma perfect_ge (b) : d.score I b ≤ d.perfect I := by
  rw [← sub_nonneg, d.gap]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (d.mass_nn I)

lemma perfect_nn : 0 ≤ d.perfect I := by simpa [score] using d.perfect_ge I 0

lemma perfect_le : d.perfect I ≤ d.mass I := d.score_le_mass ..

lemma gap_test (b) (i) (e) :
    2 * e * (b i * d.mass I - d.color i I) - e^2 * d.mass I ≤ d.perfect I - d.score I b := by
  rw [d.gap, ← d.post_mul I i]
  apply le_trans _ (Finset.single_le_sum (fun i _ => mul_nonneg (sq_nonneg (b i - d.post I i))
    (d.mass_nn I)) (Finset.mem_univ i))
  linear_combination mul_nonneg (sq_nonneg (b i - d.post I i - e)) (d.mass_nn I)

theorem isolate [BoundedOrder L] {cost} (h : Budget cost)
    (cheap : cost ⊤ ≤ 1) (total : d.mass ⊤ = 1)
    {e : ℝ} (pos : 0 < e) (small : e ≤ 1) :
    ∃ I, 0 < d.mass I ∧ cost I ≤ 3 * d.mass I ∧
      ∀ J ≤ I, ∀ i, d.post I i * d.mass J ≤ d.color i J + e * d.mass I := by
  let rat J := (cost J - d.perfect J) / d.mass J
  let s := rat '' {J | 0 < d.mass J}
  let c := sInf s
  have bd : BddBelow s := by
    use -1
    rintro _ ⟨J,hj,rfl⟩
    exact (le_div_iff₀ hj).mpr (by linarith [d.perfect_le J, h.nn J])
  have low J : c * d.mass J ≤ cost J - d.perfect J := by
    rcases (d.mass_nn J).eq_or_lt with g|g
    · rw [← g, mul_zero]; linarith [d.perfect_le J, h.nn J]
    · exact (le_div_iff₀ g).mp (csInf_le bd ⟨J,g,rfl⟩)
  have hi : c ≤ 1 := by
    have a := low ⊤
    rw [total, mul_one] at a
    linarith [d.perfect_nn ⊤]
  have ne : s.Nonempty := ⟨_,⊤,one_pos.trans_eq total.symm,rfl⟩
  obtain ⟨_,⟨I,hI,rfl⟩,near⟩ := exists_lt_of_csInf_lt ne
    (show c < c + e^2 by simpa using pow_pos pos 2)
  change 0 < d.mass I at hI
  have m := ((div_lt_iff₀ hI).mp near).le
  refine ⟨I,hI,?_,?_⟩
  · have sq : e^2 ≤ 1 := pow_le_one₀ pos.le small
    linear_combination m + d.mass I * hi + d.mass I * sq + d.perfect_le I
  let slack J := cost J - d.score J (d.post I) - c * d.mass J
  have b : Budget slack := by
    constructor
    · intro J
      unfold slack
      linarith [low J, d.perfect_ge J (d.post I)]
    · intro J x hx
      unfold slack
      linear_combination h.split J hx - c * d.mass_split J hx - d.score_split J hx (d.post I)
  have t : slack I ≤ e^2 * d.mass I := by
    unfold slack
    change cost I - d.perfect I - _ ≤ _
    linear_combination m
  intro J sub i
  have v := (b.mono sub).trans t
  unfold slack at v
  apply le_of_mul_le_mul_left _ (mul_pos two_pos pos)
  linear_combination d.gap_test J (d.post I) i e + low J + v + e^2 * d.budget.mono sub

end Draw
end Conjectures.Bsd.ShaPackA.Thermal

/- Purity/Local -/
namespace Conjectures.Bsd.ShaPackA.Thermal

open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Filter

namespace Seg
variable {L : Type*} [Lattice L] (I : Seg L) {x : L}

lemma left_res [IsModularLattice L] (h : x ∈ I) (a) :
    (I.left h).res a = I.res a ⊓ x := by
  rw [res, res, sup_inf_assoc_of_le _ h.1, inf_assoc, inf_eq_right.mpr h.2]
  rfl

lemma right_res (h : x ∈ I) (a) : (I.right h).res a = I.res a ⊔ x := by
  rw [res, res, sup_comm _ x, ← sup_assoc, sup_eq_left.mpr h.1]
  rfl

end Seg

variable {L : Type*} [Lattice L] [BoundedOrder L]
  (v : Val L) (X Y : Track L) (I : Seg L)

def localErr := ∫ z, v.d1 (I.res (X z)) (I.res (Y z))

lemma int_localErr : Integrable fun z => v.d1 (I.res (X z)) (I.res (Y z)) :=
  X.cross Y (fun x y => v.d1 (I.res x) (I.res y)) (by simp) (by simp)

lemma localErr_nn : 0 ≤ localErr v X Y I := integral_nonneg fun _ => v.d1_nonneg ..

@[simp] lemma localErr_top : localErr v X Y ⊤ = error v X Y := by
  simp [localErr, error, Seg.res, Seg.top_fst, Seg.top_snd]

lemma localErr_comm : localErr v X Y I = localErr v Y X I :=
  integral_congr_ae (Eventually.of_forall fun _ => v.d1_comm ..)

lemma localErr_triangle (Z) :
    localErr v X Z I ≤ localErr v X Y I + localErr v Y Z I := by
  unfold localErr
  rw [← integral_add (int_localErr ..) (int_localErr ..)]
  exact integral_mono (int_localErr ..) ((int_localErr ..).add (int_localErr ..))
    fun _ => v.d1_triangle ..

lemma localErr_budget [IsModularLattice L] : Budget (localErr v X Y) where
  nn := localErr_nn v X Y
  split I x h := by
    unfold localErr
    rw [← integral_add (int_localErr ..) (int_localErr ..)]
    refine integral_mono ((int_localErr ..).fun_add (int_localErr ..)) (int_localErr ..) ?_
    intro z
    simp only [I.left_res h, I.right_res h]
    simpa using v.d1_sort (I.res (X z)) x (I.res (Y z)) x

lemma localErr_change {p : Level} {X Y : Track L} (bx : Boxed p X) (by' : Boxed p Y)
    (w : Val L) {b c e : ℝ} (h : ∀ J ≤ I, b * J.d v ≤ J.d w / c + e) :
    b * localErr v X Y I ≤ localErr w X Y I / c + 4 * M p * e := by
  have hi : Integrable ((strip p).indicator fun _ => e) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  rw [localErr, localErr, ← strip_const, ← integral_indicator measurableSet_Icc,
    ← integral_const_mul, ← integral_div, ← integral_add ((int_localErr ..).div_const _) hi]
  refine integral_mono ((int_localErr ..).const_mul _)
    (((int_localErr ..).div_const _).fun_add hi) ?_
  intro z
  dsimp only
  by_cases hz : z ∈ strip p
  · rw [Set.indicator_of_mem hz, Val.d1_eq_sub, Val.d1_eq_sub]
    exact h (Seg.mk (show I.res (X z) ⊓ I.res (Y z) ≤ I.res (X z) ⊔ I.res (Y z)
      from inf_le_left.trans le_sup_left))
      ⟨le_inf (I.res_mem _).1 (I.res_mem _).1, sup_le (I.res_mem _).2 (I.res_mem _).2⟩
  · simp [hz, bx.agree by' hz]

end Conjectures.Bsd.ShaPackA.Thermal

/- Purity/Window -/
namespace Conjectures.Bsd.ShaPackA.Thermal

open Filter
open scoped Topology

lemma Draw.isolate_fresh {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} [Fintype ι]
    (d : Draw L ι) (total : d.mass ⊤ = 1)
    (cost : ℕ → Seg L → ℝ) (b : ∀ n, Budget (cost n)) (cheap : ∀ n, cost n ⊤ ≤ 1)
    {fresh : ℕ → Seg L → Prop} (f : ∀ I, ∀ᶠ n in atTop, fresh n I)
    {e : ℝ} (pos : 0 < e) (small : e ≤ 1) :
    ∃ I n, 0 < d.mass I ∧ fresh n I ∧ cost n I ≤ 4 * d.mass I ∧
      ∀ J ≤ I, ∀ i, d.post I i * d.mass J ≤ d.color i J + e * d.mass I := by
  have lim I : ∃ c, Tendsto (fun n => cost n I) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 c) :=
    converges_bounded (.of_forall fun n =>
      ⟨(b n).nn _, ((b n).mono le_top).trans (cheap n)⟩)
  choose c tend using lim
  have bc : Budget c := by
    constructor
    · exact fun I => ge_of_tendsto' (tend I) (fun n => (b n).nn _)
    · intro I x h
      exact le_of_tendsto_of_tendsto' ((tend _).add (tend _)) (tend I) fun n => (b n).split I h
  obtain ⟨I,m,h,t⟩ := d.isolate bc (le_of_tendsto' (tend _) cheap) total pos small
  have h' : c I < 4 * d.mass I := by linarith
  obtain ⟨n,hc,hf⟩ := (((tend I).eventually (ge_mem_nhds h')).and
    ((f I).filter_mono (Ultrafilter.of_le atTop))).exists
  exact ⟨I,n,m,hf,hc,t⟩

namespace Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}
  (r : Frame D) (n : ℕ)

def mistakes (I) :=
  𝔼 i, localErr (r.ν (some i)) (r.predictor n) (r.signal n i) I

lemma mistakes_budget : Budget (r.mistakes n) where
  nn _ := avg_nn fun _ => localErr_nn ..
  split I _ h := by
    rw [mistakes, mistakes, mistakes, ← Finset.expect_add_distrib]
    exact avg_le fun _ => (localErr_budget ..).split I h

variable [Nonempty ι]

lemma mistakes_top : r.mistakes n ⊤ ≤ 1/(p.val 30) := by
  simp only [mistakes, localErr_top]
  exact r.prediction n

def cost (g : Seg r.Tan → ℝ) (I) := 10 * g I + (p.val 20) * r.mistakes n I

omit [Nonempty ι] in
lemma cost_budget {g} (h : Budget g) : Budget (r.cost n g) := by
  have := p.pos 20
  constructor
  · exact fun I => add_nonneg (mul_nonneg (by norm_num) (h.nn _))
      (mul_nonneg (by positivity) ((r.mistakes_budget n).nn _))
  · intro I x hx
    unfold cost
    linear_combination 10 * h.split I hx + (p.val 20) * (r.mistakes_budget n).split I hx

lemma cost_top {g} (cheap : g ⊤ ≤ 5 * δ p) : r.cost n g ⊤ ≤ 1 := by
  refine (add_le_add (mul_le_mul_of_nonneg_left cheap (by norm_num))
    (mul_le_mul_of_nonneg_left (r.mistakes_top n) (p.pos _).le)).trans ?_
  unfold δ
  have h := p.compare_inv 1000 0 (by decide)
  have h' := p.compare 20 30 0 (by decide)
  rw [p.unit, div_one] at h h'
  linarith only [h, h']

def draw : Draw r.Tan ι where
  color i I := I.d (r.ν (some i)) / N ι
  nn i I := div_nonneg (I.d_nonneg (r.ν _).mono) (N_pos ι).le
  split i I _ h := by rw [← add_div, I.d_split]

lemma mass (I) : r.draw.mass I = I.d (r.ν none) := by
  change (∑ i, I.d (r.ν (some i)) / N ι) = _
  rw [← Finset.sum_div, ← N_mul_avg, d_avg, mul_div_cancel_left₀ _ (N_pos ι).ne']

lemma draw_total : r.draw.mass ⊤ = 1 := by
  simp [mass, Seg.d, Seg.top_fst, Seg.top_snd]

def err (I) (i) :=
  localErr (r.ν none) (r.predictor n) (r.signal n i) I

lemma transfer_error {I} {t}
    (h : ∀ J ≤ I, ∀ i, r.draw.post I i * r.draw.mass J ≤ r.draw.color i J + t) :
    (∑ i, r.draw.post I i * r.err n I i) ≤ r.mistakes n I + N ι * (4*M p * t) := by
  simp only [r.mass] at h
  refine (Finset.sum_le_sum fun i _ => localErr_change (r.ν none) I
    (r.model_box n (steps p)) (r.signal_box n i) (r.ν (some i)) (fun J s => h J s i)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← N_mul_avg,
    mul_div_cancel_left₀ _ (N_pos ι).ne', ← N_mul_avg, Fintype.expect_const]
  rfl

theorem window : ∃ I n, 0 < r.draw.mass I ∧ r.Early n I ∧
    (∀ i, r.draw.post I i ≤ 1/2) ∧
    (∑ i, r.draw.post I i * r.err n I i) ≤ 1/(p.val 19) * r.draw.mass I := by
  have hp := p.pos 20
  have hn : 1 ≤ N ι := by unfold N; exact_mod_cast Fintype.card_pos
  have := N_pos ι
  have eplus : 0 < δ p / N ι := div_pos (δ_pos p) this
  obtain ⟨g,b,q,guess⟩ := r.guess r.aux_small
  obtain ⟨I,n,m,f,c,t⟩ := r.draw.isolate_fresh r.draw_total _
    (fun n => r.cost_budget n b) (fun n => r.cost_top n q)
    r.eventually_early eplus (by
      rw [div_le_iff₀ (N_pos _), one_mul]
      exact (small_delta p).le.trans (le_trans (by norm_num) hn))
  unfold cost at c
  refine ⟨I,n,m,f,?_,?_⟩
  · intro i
    rw [Draw.post, div_le_iff₀ m]
    refine (guess I i).trans ?_
    linarith [mul_nonneg (hp).le ((r.mistakes_budget n).nn I)]
  · apply (r.transfer_error n t).trans
    have e : r.mistakes n I ≤ 4/(p.val 20) * r.draw.mass I := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hp]
      linarith [b.nn I]
    apply (add_le_add_left e _).trans
    rw [← mul_assoc (4 * M p), ← mul_assoc (N ι), ← add_mul, mul_left_comm (N ι),
      mul_div_cancel₀ _ (N_pos ι).ne']
    exact mul_le_mul_of_nonneg_right (by
      unfold M δ
      rw [show 4 / p.val 20 = 4 * (1 / p.val 20) by ring]
      linarith only [p.compare_inv 20 19 (by decide), p.compare 2 1000 19 (by decide),
        p.inv_pos 19]) m.le

end Frame
end Conjectures.Bsd.ShaPackA.Thermal

/- Purity/Collision -/
namespace Conjectures.Bsd.ShaPackA.Thermal

private lemma two {ι : Type*} [Fintype ι] [Nonempty ι]
    (b x : ι → ℝ) (nn : ∀ i, 0 ≤ b i) (total : ∑ i, b i = 1) (small : ∀ i, b i ≤ 1/2)
    (pos : ∀ i, 0 ≤ x i) {e} (he : 0 < e) (h : ∑ i, b i * x i ≤ e) :
    ∃ i j, i ≠ j ∧ x i ≤ 3*e ∧ x j ≤ 3*e := by
  classical
  have get j : ∃ i, i ≠ j ∧ x i ≤ 3*e := by
    by_contra! ht
    have g : ∀ i, b i * (3*e) - (if i = j then b j * (3*e) else 0) ≤ b i * x i := by
      intro i
      split
      · subst i; rw [sub_self]; exact mul_nonneg (nn _) (pos _)
      · rename_i ne
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (ht i ne).le (nn i)
    have k := (Finset.sum_le_sum fun i _ => g i).trans h
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, total, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _)] at k
    linarith [mul_le_mul_of_nonneg_right (small j) he.le]
  obtain ⟨j,_,hj⟩ := get (Classical.ofNonempty)
  obtain ⟨i,ne,hi⟩ := get j
  exact ⟨i,j,ne,hi,hj⟩

namespace Frame
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Level} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Model p ι L}
  (r : Frame D) (n : ℕ)

lemma signal_fresh {I} (f : r.Early n I) (i j) :
    localErr (r.ν none) (r.signal n i) (r.signal n j) I =
      I.d (r.ν none) * d1 (D.probe (some i)) (D.probe (some j)) := by
  rw [← integral_dist_cut, ← integral_const_mul, localErr]
  simp_rw [dist_eq_d1]
  exact integral_congr_ae (Eventually.of_forall fun z => f.d1 none
    (D.probe_lives (some i) z) (D.probe_lives (some j) z))

include r in
theorem collision [Nonempty ι] :
    ∃ i j, i ≠ j ∧ dist (D.probe (some i)) (D.probe (some j)) ≤ 1 / (p.val 6) := by
  obtain ⟨I,k,m,f,small,h⟩ := r.window
  have := p.pos 6
  have := p.pos 19
  obtain ⟨i,j,ne,hi,hj⟩ := two _ (r.err k I) (r.draw.post_nn I) (r.draw.post_sum I m)
    small (fun i => localErr_nn ..) (by positivity) h
  have e : d1 (D.probe (some i)) (D.probe (some j)) ≤ 6 * (1 / (p.val 19)) := by
    apply le_of_mul_le_mul_left _ m
    rw [mass, ← r.signal_fresh k f, ← r.mass I]
    apply (localErr_triangle _ _ (r.predictor k) _ _).trans
    rw [localErr_comm _ (r.signal k i)]
    exact (add_le_add hi hj).trans_eq (by ring)
  refine ⟨i,j,ne,(sq_le_sq₀ dist_nonneg (by positivity)).mp ?_⟩
  apply (dist_sq_cap (D.probe_bound _) (D.probe_bound _)).trans
  rw [sub_neg_eq_add]
  apply (mul_le_mul_of_nonneg_left e (add_nonneg (M_pos p).le (M_pos p).le)).trans
  rw [sq, one_div_mul_one_div, p.mul 6 6]
  unfold M
  linarith only [p.compare 2 19 (6+6) (by decide), p.inv_pos (6+6)]

end Frame
end Conjectures.Bsd.ShaPackA.Thermal

/- Packing -/
namespace Conjectures.Bsd.ShaPackA.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

universe u

def Level.geometric (x : ℝ) (h : (1e100 : ℝ) < x) : Level where
  val n := x ^ n
  unit := pow_zero _
  add i j := pow_add _ i j
  large := by rw [pow_one]; exact h

def levels (p : Param) : Level := by
  with_reducible exact Level.geometric p.P p.P_large

def fromInput {p : Param} {ι : Type} {L : Type u} [FlagTheory.{u}] [RankLat L]
    (D : Input p ι L) : Model (levels p) ι L where
  S := D.S
  probe := D.probe
  centered := D.centered
  bounded := D.bounded
  step := D.step
  radius := D.radius
  copy := D.copy
  copy_on := D.copy_on
  adm := D.adm
  eta := D.eta
  eta_pos := D.eta_pos
  empty := D.empty
  extend := D.extend
  data := D.data

theorem packing : Packing.{u} where
  collision D h := ((fromInput D).frame h).some.collision

end Conjectures.Bsd.ShaPackA.Thermal

end
