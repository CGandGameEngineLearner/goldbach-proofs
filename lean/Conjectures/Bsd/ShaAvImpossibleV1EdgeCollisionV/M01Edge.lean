import Mathlib

/-!
ShaAV EdgeCollisionV port part 1/20 (8 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.LatticeDefs ===
section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

/-- Length/longitude, in the current units. -/
class Len (L : Type*) where
  len : L → ℝ
export Len (len)

/-- A lattice with non-decreasing length. -/
class ValLat (L : Type*) extends Lattice L, Len L where
  len_mono : Monotone (len : L → ℝ)
  len_val (x y : L) : len (x ⊓ y) + len (x ⊔ y) = len x + len y
export ValLat (len_mono len_val)

/-- Extra hypothesis making length detect equality along monotone paths. -/
class Strict (L : Type*) [ValLat L] : Prop where
  strictMono_len : StrictMono (len : L → ℝ)
export Strict (strictMono_len)

/-- An additional weak valuation (for multiple simultaneous evaluations). -/
structure Val (L : Type*) [Lattice L] where
  eval : L → ℝ
  mono : Monotone eval
  add (x y : L) : eval (x ⊓ y) + eval (x ⊔ y) = eval x + eval y

instance (L : Type*) [Lattice L] : CoeFun (Val L) (fun _ => L → ℝ) := ⟨Val.eval⟩

def lenVal (L : Type*) [ValLat L] : Val L := ⟨len, len_mono, len_val⟩

def gap {L : Type*} [ValLat L] (x y : L) : ℝ := len x - len (x ⊓ y)
def d1 {L : Type*} [ValLat L] (x y : L) : ℝ := gap x y + gap y x
def Val.gap {L : Type*} [Lattice L] (v : Val L) (x y : L) : ℝ := v x - v (x ⊓ y)

/-- Complete lattice of finite total rank; metric always d1. -/
class RankLat (L : Type*) extends CompleteLattice L, ValLat L, MetricSpace L where
  len_bot : len (⊥ : L) = 0
  dist_eq_d1 (x y : L) : dist x y = d1 x y
  strict : Strict L
  complete : CompleteSpace L
instance instRankLatStrict {L : Type*} [RankLat L] : Strict L := RankLat.strict
instance instRankLatComplete {L : Type*} [RankLat L] : CompleteSpace L := RankLat.complete
export RankLat (len_bot dist_eq_d1)

def total (L : Type*) [RankLat L] : ℝ := len (⊤ : L)

/-- Scalar translations and their rate (square speed). -/
class Shift (X : Type*) where
  shift : X → ℝ → X
  rate : ℝ
export Shift (shift rate)

/-- Real translations, and a length increasing at a specified rate under them. -/
class Axis (X : Type*) extends Len X, Zero X, Shift X where
  rate_nonneg : 0 ≤ rate
  shift_zero (x) : shift x 0 = x
  shift_shift (x) (s t : ℝ) : shift (shift x s) t = shift x (s + t)
  len_zero : len (0 : X) = 0
  len_shift (x) (s : ℝ) : len (shift x s) = len x + rate * s
namespace Axis
export Shift (shift rate)
end Axis
export Axis (rate_nonneg shift_zero shift_shift len_zero len_shift)

/-- Anchor/constant at scalar coordinate t. -/
def anchor {X : Type*} [Axis X] (t : ℝ) : X := shift 0 t

/-- Valuation compatibility: also translations are monotone in both arguments. -/
class ShiftLat (X : Type*) extends ValLat X, Axis X where
  shift_mono (s : ℝ) : Monotone (fun x : X => shift x s)
  monotone_shift (x : X) : Monotone (shift x)
export ShiftLat (shift_mono monotone_shift)

section
variable {X : Type*} [ShiftLat X]

/-- Bounded between anchors. -/
def Capped (x : X) : Prop := ∃ a b, anchor a ≤ x ∧ x ≤ anchor b

/-- Clipping to scalar bounds. -/
def clip (x : X) (a b : ℝ) : X := x ⊓ anchor b ⊔ anchor a

def InCap (a b : ℝ) (x : X) : Prop := anchor a ≤ x ∧ x ≤ anchor b

def call (x y : X) (s : ℝ) : ℝ := gap y (shift x s)

end

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.LatticeDefs ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.WithTop ===
/-!
# Tools on `WithTop ℝ`

Use `WithTop.continuous_coe` etc., `WithTop.add_le_add_iff_left`, etc.
We provide multiplication by finite scalars, translation,
strict bound inference and a continuous addition instance.

Scalars are cast then multiply; note `c * ⊤ = ⊤` even for negative (nonzero)
scalars, so that `mul_add` still works while `add_mul` needs sign conditions.
In applications (costs), we aim to use nonnegative scalars when multiplying a
potentially infinite cost.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR.WT

open WithTop Filter
open scoped Topology

variable {x y : WithTop ℝ} {r a b : ℝ}

lemma exists_lower (x : WithTop ℝ) : ∃ a : ℝ, (a : WithTop ℝ) < x := by
  obtain ⟨c, hc⟩ := exists_lt x
  lift c to ℝ using hc.ne_top
  exact ⟨_, hc⟩

lemma between (h : x < y) : ∃ a : ℝ, x < a ∧ (a : WithTop ℝ) < y := by
  obtain ⟨c, hc, hy⟩ := exists_between h
  lift c to ℝ using hy.ne_top
  exact ⟨_, hc, hy⟩

lemma lower (h : ∀ a : ℝ, (a : WithTop ℝ) < x → (a : WithTop ℝ) ≤ y) : x ≤ y := by
  by_contra! bad
  obtain ⟨a, hy, hx⟩ := between bad
  exact hy.not_ge (h a hx)

lemma upper (h : ∀ a : ℝ, y < (a : WithTop ℝ) → x ≤ a) : x ≤ y := by
  by_contra! bad
  obtain ⟨a, hy, hx⟩ := between bad
  exact hx.not_ge (h a hy)

/-- Translation by a finite real. -/
lemma add_cancel (x : WithTop ℝ) (a : ℝ) : x + a + ↑(-a : ℝ) = x := by
  rw [add_assoc, ← coe_add, add_neg_cancel, coe_zero, add_zero]

lemma add_cancel' (x : WithTop ℝ) (a : ℝ) : x + ↑(-a : ℝ) + a = x := by
  rw [add_assoc, ← coe_add, neg_add_cancel, coe_zero, add_zero]

def translate (a : ℝ) : WithTop ℝ ≃o WithTop ℝ where
  toFun x := x + a
  invFun x := x + ↑(-a : ℝ)
  left_inv x := add_cancel x a
  right_inv x := add_cancel' x a
  map_rel_iff' := WithTop.add_le_add_iff_right coe_ne_top

lemma slide_le : x + a ≤ y ↔ x ≤ y + ↑(-a : ℝ) :=
  (translate a).le_symm_apply.symm

lemma le_slide : x ≤ y + a ↔ x + ↑(-a : ℝ) ≤ y :=
  (translate a).symm_apply_le.symm

lemma slide_lt : x + a < y ↔ x < y + ↑(-a : ℝ) :=
  (translate a).lt_symm_apply.symm

lemma lt_slide : x < y + a ↔ x + ↑(-a : ℝ) < y :=
  (translate a).symm_apply_lt.symm

lemma lower_add {z : WithTop ℝ} (h : ∀ a b : ℝ, (a : WithTop ℝ) < x →
    (b : WithTop ℝ) < y → ↑(a + b : ℝ) ≤ z) : x + y ≤ z := by
  have h' (a : ℝ) (ha : (a : WithTop ℝ) < x) : y + a ≤ z := slide_le.mpr (lower fun b hb =>
    slide_le.mp (by rw [add_comm, ← coe_add]; exact h a b ha hb))
  cases y with
  | top =>
    obtain ⟨a, ha⟩ := exists_lower x
    simpa using h' a ha
  | coe y =>
    exact slide_le.mpr (lower fun a ha => slide_le.mp (by rw [add_comm]; exact h' a ha))

lemma split {z : WithTop ℝ} (h : z < x + y) :
    ∃ a b : ℝ, (a : WithTop ℝ) < x ∧ (b : WithTop ℝ) < y ∧ z < ↑(a + b : ℝ) := by
  by_contra! bad
  exact h.not_ge (lower_add bad)

section
variable {α : Type*} {l : Filter α} {f g : α → WithTop ℝ}

lemma ar_tendsto_wt {f : α → ℝ} (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => (f i : WithTop ℝ)) l (𝓝 a) :=
  (WithTop.continuous_coe.tendsto a).comp hf

lemma lift_tendsto (hf : Tendsto f l (𝓝 a)) :
    ∃ F : α → ℝ, Tendsto F l (𝓝 a) ∧ (fun i => (F i : WithTop ℝ)) =ᶠ[l] f :=
  ⟨_, (tendsto_untopD 0 coe_ne_top).comp hf, by
    filter_upwards [hf.eventually_lt_const (coe_lt_top _)] with i hi
    change ↑(untopD 0 (f i)) = f i
    generalize f i = z at *
    lift z to ℝ using hi.ne
    rfl⟩

lemma tendsto_add (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => f i + g i) l (𝓝 (x + y)) := by
  rcases eq_or_ne (x + y) ⊤ with h | h
  · rw [h, tendsto_nhds_top_iff]
    intro r
    obtain ⟨a, b, ha, hb, hr⟩ := split (show (r : WithTop ℝ) < x + y by rw [h]; exact coe_lt_top _)
    filter_upwards [hf.eventually_const_lt ha, hg.eventually_const_lt hb] with i hi hj
    exact hr.trans_le (add_le_add hi.le hj.le)
  lift x to ℝ using (WithTop.add_ne_top.mp h).1
  lift y to ℝ using (WithTop.add_ne_top.mp h).2
  obtain ⟨F, hF, eF⟩ := lift_tendsto hf
  obtain ⟨G, hG, eG⟩ := lift_tendsto hg
  exact (ar_tendsto_wt (hF.add hG)).congr' (eF.add eG)
end

instance : ContinuousAdd (WithTop ℝ) where
  continuous_add := continuous_iff_continuousAt.mpr fun _ =>
    WT.tendsto_add continuousAt_fst continuousAt_snd

/-! ## Multiplication by scalars -/

lemma mul_add (c : ℝ) (x y : WithTop ℝ) :
    ↑c * (x + y) = ↑c * x + ↑c * y := by
  rcases eq_or_ne (c : WithTop ℝ) 0 with h | h
  · simp [h]
  cases x <;> cases y
  · simp [WithTop.mul_top h]
  · simp [WithTop.mul_top h]
  · simp [WithTop.mul_top h]
  · rw [← coe_add, ← coe_mul, ← coe_mul, ← coe_mul, ← coe_add, coe_eq_coe]; ring

def scaleHom (c : ℝ) : WithTop ℝ →+ WithTop ℝ where
  toFun x := ↑c * x
  map_zero' := mul_zero _
  map_add' := mul_add c

lemma mul_sum {ι : Type*} (c : ℝ) (s : Finset ι) (f : ι → WithTop ℝ) :
    ↑c * ∑ i ∈ s, f i = ∑ i ∈ s, ↑c * f i :=
  map_sum (scaleHom c) f s

lemma mul_strict (h : 0 < r) : StrictMono (fun x : WithTop ℝ => ↑r * x) :=
  WithTop.mul_right_strictMono (coe_pos.mpr h) coe_ne_top

lemma mul_le (h : 0 ≤ r) (hxy : x ≤ y) : ↑r * x ≤ ↑r * y := by
  rcases h.eq_or_lt with h | h
  · simp [← h]
  · exact (mul_strict h).monotone hxy

lemma mul_nonneg (h : 0 ≤ r) (hx : 0 ≤ x) : 0 ≤ ↑r * x :=
  (mul_zero (r : WithTop ℝ)).symm.le.trans (mul_le h hx)

lemma mul_le_iff (h : 0 < r) : ↑r * x ≤ ↑r * y ↔ x ≤ y := (mul_strict h).le_iff_le

lemma inv_mul_cancel (h : r ≠ 0) (x : WithTop ℝ) : ↑(r⁻¹ : ℝ) * (↑r * x) = x := by
  rw [← mul_assoc, ← coe_mul, inv_mul_cancel₀ h, coe_one, one_mul]

lemma mul_inv_cancel (h : r ≠ 0) (x : WithTop ℝ) : ↑r * (↑(r⁻¹ : ℝ) * x) = x := by
  rw [← mul_assoc, ← coe_mul, mul_inv_cancel₀ h, coe_one, one_mul]

def scale (r : ℝ) (h : 0 < r) : WithTop ℝ ≃o WithTop ℝ where
  toFun x := ↑r * x
  invFun y := ((r⁻¹ : ℝ) : WithTop ℝ) * y
  left_inv := inv_mul_cancel h.ne'
  right_inv := mul_inv_cancel h.ne'
  map_rel_iff' := mul_le_iff h

lemma continuous_scale (h : 0 ≤ r) : Continuous (fun x : WithTop ℝ => ↑r * x) := by
  rcases h.eq_or_lt with h | h
  · simpa [← h] using (continuous_const (y := (0 : WithTop ℝ)))
  · exact (scale _ h).continuous

lemma ar_lsc_wtMul {X : Type*} [TopologicalSpace X]
    {f : X → WithTop ℝ} (hf : LowerSemicontinuous f) (h : 0 ≤ r) :
    LowerSemicontinuous (fun x => ↑r * f x) :=
  (continuous_scale h).comp_lowerSemicontinuous hf (fun _ _ => mul_le h)

lemma ar_tendsto_wtMul {X : Type*} {l : Filter X}
    {f : X → WithTop ℝ} (hf : Tendsto f l (𝓝 x)) (h : 0 ≤ r) :
    Tendsto (fun i => ↑r * f i) l (𝓝 (↑r * x)) :=
  ((continuous_scale h).tendsto _).comp hf

/-- Right scalar monotonicity on nonnegative reals. -/
lemma mul_le_right (hx : 0 ≤ x) (ha : 0 ≤ a) (h : a ≤ b) : ↑a * x ≤ ↑b * x := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  cases x with
  | top => rw [WithTop.mul_top (coe_pos.mpr (ha.trans_lt h)).ne']; exact le_top
  | coe x =>
    rw [← coe_mul, ← coe_mul, coe_le_coe]
    exact mul_le_mul_of_nonneg_right h.le (coe_nonneg.mp hx)

lemma add_mul (ha : 0 ≤ a) (hb : 0 ≤ b) (x : WithTop ℝ) :
    ↑(a + b : ℝ) * x = ↑a * x + ↑b * x := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  cases x with
  | top =>
    rw [WithTop.mul_top (coe_pos.mpr (add_pos_of_pos_of_nonneg h hb)).ne',
      WithTop.mul_top (coe_pos.mpr h).ne', WithTop.top_add]
  | coe x => rw [← coe_mul, ← coe_mul, ← coe_mul, ← coe_add, coe_eq_coe]; ring

lemma cast_nat_mul (n : ℕ) (x : WithTop ℝ) : ↑(n : ℝ) * x = n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, WT.add_mul (by positivity) zero_le_one, ih,
      coe_one, one_mul, succ_nsmul]

end OAI.NumberTheory.HeckeWeil.AR.WT
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.WithTop ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Base ===
section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Filter

/-- We let `t` get arbitrarily large; the explicit lower bound is
just to make routine absorptions of constants automatic. -/
structure Param where
  t : ℕ
  t_big : Real.exp 1e100 ≤ t


def large : Filter Param := comap Param.t atTop

namespace Param

def a : ℕ := 200
def A : ℕ := 2000
def C : ℕ := 20000000
def B : ℕ := 200000000

/-- To keep huge natural number powers sealed. -/
def pow2Aux (n : ℕ) : { x : ℕ // x = 2 ^ n } := ⟨2 ^ n, rfl⟩

def r (u : Param) : ℕ := pow2Aux u.t

theorem r_eq (u : Param) : u.r = 2 ^ u.t := (pow2Aux _).2

def X (u : Param) : ℝ := u.r

def P (u : Param) : ℝ := (u.X ^ 10) ^ 10

def h (u : Param) : ℝ := Real.log u.X

def L (u : Param) : ℝ := u.h * 100

variable (u : Param)

theorem t_pos : 0 < u.t := by
  have h : (0 : ℝ) < u.t := lt_of_lt_of_le (Real.exp_pos _) u.t_big
  exact_mod_cast h

theorem r_pos : 0 < u.r := by rw [r_eq]; exact Nat.two_pow_pos _

instance : NeZero u.r := ⟨u.r_pos.ne'⟩

def D (u : Param) : ℕ := pow2Aux ((100 * B) * u.t)

theorem D_dyadic : u.D = 2 ^ ((100 * B) * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `D_dyadic` or `D_real`
to avoid unification hazards. -/
theorem D_eq : u.D = u.r ^ (100 * B) := by
  rw [r_eq, ← pow_mul, D_dyadic]
  exact congrArg _ (Nat.mul_comm ..)

theorem D_real : (u.D : ℝ) = u.X ^ ((100 * B) : ℕ) := by
  rw [D_eq, Nat.cast_pow]
  rfl

theorem D_pos : 0 < u.D := by rw [D_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.D := ⟨u.D_pos.ne'⟩

def d (u : Param) : ℕ := pow2Aux (10000 * u.t)

theorem d_dyadic : u.d = 2 ^ (10000 * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `d_dyadic` or `d_real`
to avoid unification hazards. -/
theorem d_eq : u.d = u.r ^ 10000 := by
  rw [r_eq, ← pow_mul, d_dyadic]
  exact congrArg _ (Nat.mul_comm ..)

theorem d_real : (u.d : ℝ) = u.X ^ (10000 : ℕ) := by
  rw [d_eq, Nat.cast_pow]
  rfl

theorem d_pos : 0 < u.d := by rw [d_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.d := ⟨u.d_pos.ne'⟩

def W (u : Param) : ℕ := pow2Aux (6000100 * u.t)

theorem W_dyadic : u.W = 2 ^ (6000100 * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `W_dyadic` or `W_real`
to avoid unification hazards. -/
theorem W_eq : u.W = u.r ^ 6000100 := by
  rw [r_eq, ← pow_mul, W_dyadic]
  exact congrArg _ (Nat.mul_comm ..)

theorem W_real : (u.W : ℝ) = u.X ^ (6000100 : ℕ) := by
  rw [W_eq, Nat.cast_pow]
  rfl

theorem W_pos : 0 < u.W := by rw [W_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.W := ⟨u.W_pos.ne'⟩

abbrev Γ (u : Param) := ZMod u.D × ZMod u.D

abbrev Box (u : Param) := Fin u.d → Fin u.W

theorem card_Γ : Nat.card u.Γ = u.D ^ 2 := by
  rw [Γ, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, pow_two]

def g (u : Param) : ℝ := Real.log (Nat.card u.Γ)

theorem g_eq : u.g = (200 * (B : ℝ)) * u.h := by
  rw [g, card_Γ, Nat.cast_pow, D_real, Real.log_pow, Real.log_pow, h]
  push_cast
  ring

theorem X_pos : 0 < u.X := by unfold X; exact_mod_cast u.r_pos

theorem P_pos : 0 < u.P := by
  have hx : 0 < u.X := u.X_pos
  dsimp [P]; positivity

theorem h_pos : 0 < u.h := by
  rw [h, X, r_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact mul_pos (by exact_mod_cast u.t_pos) (Real.log_pos (by norm_num))

theorem L_pos : 0 < u.L := mul_pos u.h_pos (by norm_num)

theorem g_pos : 0 < u.g := by
  rw [g_eq]; exact mul_pos (by unfold B; norm_num) u.h_pos

theorem tendsto_t : Tendsto t large atTop := tendsto_comap

theorem tendsto_r : Tendsto r large atTop := by
  rw [show r = (fun n : ℕ => 2 ^ n) ∘ t from funext r_eq]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp tendsto_t

theorem tendsto_X : Tendsto X large atTop := tendsto_natCast_atTop_atTop.comp tendsto_r

theorem tendsto_h : Tendsto h large atTop := Real.tendsto_log_atTop.comp tendsto_X

theorem tendsto_P : Tendsto P large atTop := by
  have h10 : Tendsto (fun u : Param => u.X ^ 10) large atTop :=
    (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_X
  exact (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp h10

theorem tendsto_L : Tendsto L large atTop :=
  tendsto_h.atTop_mul_const' (by norm_num)

end Param

variable {u : Param}

def IsEdge (e : Fin u.d → ℤ) : Prop := (∀ i, |e i| ≤ 1) ∧ e ≠ 0

def tag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (x : u.Box) (z : u.Γ) (b : Fin u.r) : u.Γ :=
  (∑ i, ((x i : ℤ) + b * e i) • q i) + z

def horiz (q : Fin u.d → u.Γ) (x : u.Box) : u.Γ := ∑ i, (x i : ℤ) • q i

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Base ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Edge.Moment ===
/-!
# Exponential moment bounds
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open MeasureTheory ProbabilityTheory Real

/-- Integral upper bound, bundled with integrability. -/
structure Bill (μ : Measure ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop where
  int : Integrable f μ
  bound : ∫ x, f x ∂μ ≤ a

/-- Bound on moment-generating function at slope `t`. -/
def Moment (μ : Measure ℝ) (t c : ℝ) : Prop :=
  Bill μ (fun x => exp (t*x)) (exp c)

variable {μ ν : Measure ℝ} {a b : ℝ}

namespace Bill
variable {f g : ℝ → ℝ}

lemma weaken (h : Bill μ f a) (h' : a ≤ b) : Bill μ f b :=
  ⟨h.int, h.bound.trans h'⟩

lemma add (h : Bill μ f a) (k : Bill μ g b) : Bill μ (fun x => f x + g x) (a+b) :=
  ⟨h.int.add k.int, (integral_add h.int k.int).trans_le (add_le_add h.bound k.bound)⟩

lemma scale (h : Bill μ f a) (hb : 0 ≤ b) : Bill μ (fun x => b * f x) (b*a) :=
  ⟨h.int.const_mul _, (integral_const_mul ..).trans_le (mul_le_mul_of_nonneg_left h.bound hb)⟩

lemma scale_iff (hb : 0 < b) : Bill μ (fun x => b * f x) (b*a) ↔ Bill μ f a := by
  refine ⟨fun h => ?_, (·.scale hb.le)⟩
  simpa only [inv_mul_cancel_left₀ hb.ne'] using h.scale (inv_nonneg.mpr hb.le)

lemma mono (h : Bill μ f a) (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) (hle : ∀ x, g x ≤ f x) :
    Bill μ g a where
  int := h.int.mono' hg.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact hle x)
  bound := (integral_mono_of_nonneg (.of_forall h0) h.int (.of_forall hle)).trans h.bound

lemma sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {a : ι → ℝ} (h : ∀ i, Bill μ (f i) (a i)) :
    Bill μ (fun x => ∑ i, f i x) (∑ i, a i) where
  int := integrable_finsetSum _ (fun i _ => (h i).int)
  bound := (integral_finsetSum _ (fun i _ => (h i).int)).trans_le
    (Finset.sum_le_sum fun i _ => (h i).bound)

lemma swap [SFinite μ] [SFinite ν] (f : ℝ → ℝ → ℝ)
    (hc : Continuous (Function.uncurry f)) (hn : ∀ x y, 0 ≤ f x y)
    (hint : ∀ x, Integrable (f x) ν) (h : Bill μ (fun x => ∫ y, f x y ∂ν) a) :
    Bill ν (fun y => ∫ x, f x y ∂μ) a := by
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨.of_forall hint, ?_⟩
    simpa only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hn ..)] using h.int
  exact ⟨hi.integral_prod_right, (integral_integral_swap hi).symm.trans_le h.bound⟩

lemma swap_iff [SFinite μ] [SFinite ν] (f : ℝ → ℝ → ℝ)
    (hc : Continuous (Function.uncurry f)) (hn : ∀ x y, 0 ≤ f x y)
    (hint : ∀ x, Integrable (f x) ν) (hint' : ∀ y, Integrable (fun x => f x y) μ) :
    Bill μ (fun x => ∫ y, f x y ∂ν) a ↔ Bill ν (fun y => ∫ x, f x y ∂μ) a :=
  ⟨swap f hc hn hint, swap (fun y x => f x y) (hc.comp continuous_swap) (fun _ _ => hn ..) hint'⟩

end Bill

namespace Moment

lemma weaken {t} (h : Moment μ t a) (h' : a ≤ b) : Moment μ t b :=
  Bill.weaken h (exp_le_exp.mpr h')

lemma conv [SFinite μ] [SFinite ν] {t} (h : Moment μ t a) (k : Moment ν t b) :
    Moment (μ.conv ν) t (a+b) := by
  rw [Moment, Measure.conv, exp_add]
  constructor
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, mul_add, exp_add]
    exact h.int.mul_prod k.int
  · rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [mul_add, exp_add]
    rw [integral_prod_mul (fun x => exp (t*x)) (fun x => exp (t*x))]
    exact mul_le_mul h.bound k.bound (integral_nonneg fun _ => (exp_pos _).le) (exp_pos _).le

lemma gaussian (v : NNReal) (t : ℝ) : Moment (gaussianReal 0 v) t (v * t^2/2) := by
  refine ⟨integrable_exp_mul_gaussianReal t, le_of_eq ?_⟩
  rw [← show (0*t+v*t^2/2) = (v*t^2/2) by ring]
  exact congrFun mgf_fun_id_gaussianReal t

lemma spread {t s} (h : Moment μ (t*s) a) : Moment (μ.map (s * ·)) t a where
  int := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, ← mul_assoc]
    exact h.int
  bound := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [← mul_assoc]
    exact h.bound

end Moment
end OAI.NumberTheory.ShaFiniteness.Edge
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Edge.Moment ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Gate ===
/-!
# Bits, readings, gates

Addresses are always ℕ. Gate multiplication is composition.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

abbrev TapeBits := ℕ → Bool

/-- Agreement on addresses. -/
def Agree (I : Set ℕ) (x y : TapeBits) : Prop := ∀ i ∈ I, x i = y i

/-- A map based on I and doing nothing outside. -/
structure Based (f : TapeBits → TapeBits) (I : Set ℕ) : Prop where
  out (w) {i} : i ∉ I → f w i = w i
  agree ⦃x y⦄ : Agree I x y → Agree I (f x) (f y)

variable {I J : Set ℕ}

lemma Based.mono {f : TapeBits → TapeBits} (h : Based f I) (hij : I ⊆ J) : Based f J where
  out w _ hi := h.out w (fun hi' => hi (hij hi'))
  agree _ _ e i hi := by
    by_cases hm : i ∈ I
    · exact h.agree (fun _ hj => e _ (hij hj)) _ hm
    · rw [h.out _ hm, h.out _ hm]; exact e i hi

lemma Based.id (I : Set ℕ) : Based id I where
  out _ _ _ := rfl
  agree _ _ h := h

lemma Based.comp {f g : TapeBits → TapeBits} (h : Based f I) (k : Based g I) :
    Based (f ∘ g) I where
  out w _ hi := (h.out _ hi).trans (k.out w hi)
  agree _ _ e := h.agree (k.agree e)

lemma Based.symm {f : Equiv.Perm TapeBits} (h : Based f I) : Based f.symm I where
  out w i hi := by simpa using (h.out (f.symm w) hi).symm
  agree x y e := by
    classical
    let z : TapeBits := fun i => if i ∈ I then f.symm x i else y i
    have zx : Agree I z (f.symm x) := fun _ hi => ite_eq_left hi
    have fy : f z = y := by
      funext i
      by_cases hi : i ∈ I
      · rw [h.agree zx i hi, f.apply_symm_apply, e i hi]
      · rw [h.out z hi]
        exact ite_eq_right hi
    rw [← fy, f.symm_apply_apply]
    exact fun _ hi => (zx _ hi).symm

/-- Permutation local to some finite set. -/
structure Gate where
  perm : Equiv.Perm TapeBits
  finite : ∃ I : Finset ℕ, Based perm I

namespace Gate

instance : CoeFun Gate (fun _ => TapeBits → TapeBits) := ⟨fun g => g.perm⟩

abbrev On (g : Gate) (I : Set ℕ) : Prop := Based g I

variable {g h : Gate}

theorem ext (e : ∀ w, g w = h w) : g = h := by
  cases g; cases h; congr; exact Equiv.ext e

instance : One Gate := ⟨⟨1, ∅, Based.id _⟩⟩

instance : Mul Gate where
  mul g h := ⟨g.perm * h.perm, by
    obtain ⟨A,ha⟩ := g.finite
    obtain ⟨B,hb⟩ := h.finite
    refine ⟨A ∪ B, ?_⟩
    rw [Finset.coe_union]
    exact (ha.mono Set.subset_union_left).comp (hb.mono Set.subset_union_right)⟩

instance : Inv Gate where
  inv g := ⟨g.perm⁻¹, by obtain ⟨I,h⟩ := g.finite; exact ⟨I,h.symm⟩⟩

instance : Group Gate where
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  mul_assoc _ _ _ := ext fun _ => rfl
  inv_mul_cancel g := ext fun w => g.perm.symm_apply_apply w

@[simp] theorem one_apply (w : TapeBits) : (1 : Gate) w = w := rfl

@[simp] theorem mul_apply (g h : Gate) (w : TapeBits) : (g * h) w = g (h w) := rfl

@[simp] theorem inv_apply_apply (g : Gate) (w : TapeBits) : g⁻¹ (g w) = w :=
  g.perm.symm_apply_apply w

@[simp] theorem apply_inv_apply (g : Gate) (w : TapeBits) : g (g⁻¹ w) = w :=
  g.perm.apply_symm_apply w

@[simp] lemma on_one (I : Set ℕ) : (1 : Gate).On I := Based.id I

lemma On.mul (hg : g.On I) (hh : h.On I) : (g * h).On I := hg.comp hh

lemma On.inv (hg : g.On I) : g⁻¹.On I := hg.symm

end Gate
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Gate ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Scale ===
/-!
# Positive scales
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

/-- Scale grid. -/
def scale (q : ℚ) : ℝ := Real.exp q

theorem scale_pos (q : ℚ) : 0 < scale q := Real.exp_pos _

theorem scale_add (p q : ℚ) : scale (p + q) = scale p * scale q := by
  rw [scale, Rat.cast_add, Real.exp_add]
  rfl

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Scale ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Tensor.Fee ===
section

namespace OAI.NumberTheory.ShaFiniteness

variable {B : Type*}

structure IsFee (f : (B → ℝ) → ℝ) : Prop where
  cont : Continuous f
  mono : Monotone f
  concave : ConcaveOn ℝ Set.univ f
  at_zero : 0 ≤ f 0

namespace IsFee
variable {f g : (B → ℝ) → ℝ}

lemma nonneg (hf : IsFee f) {x} (hx : 0 ≤ x) : 0 ≤ f x :=
  hf.at_zero.trans (hf.mono hx)

lemma proj (b : B) : IsFee (fun x => x b) where
  cont := continuous_apply b
  mono _ _ h := h b
  concave := ⟨convex_univ, by intros; rfl⟩
  at_zero := le_rfl

lemma const {k : ℝ} (hk : 0 ≤ k) : IsFee (fun _ : B → ℝ => k) where
  cont := continuous_const
  mono := monotone_const
  concave := concaveOn_const _ convex_univ
  at_zero := hk

lemma add (hf : IsFee f) (hg : IsFee g) : IsFee (fun x => f x + g x) where
  cont := hf.cont.add hg.cont
  mono := hf.mono.add hg.mono
  concave := hf.concave.add hg.concave
  at_zero := add_nonneg hf.at_zero hg.at_zero

lemma const_mul (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => k * f x) where
  cont := continuous_const.mul hf.cont
  mono _ _ h := mul_le_mul_of_nonneg_left (hf.mono h) hk
  concave := hf.concave.smul hk
  at_zero := mul_nonneg hk hf.at_zero

lemma mul_const (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => f x * k) := by
  simpa only [mul_comm k] using hf.const_mul hk

lemma div_const (hf : IsFee f) {k : ℝ} (hk : 0 ≤ k) : IsFee (fun x => f x / k) := by
  simpa only [div_eq_mul_inv] using hf.mul_const (inv_nonneg.mpr hk)

lemma sum {ι : Type*} {h : ι → (B → ℝ) → ℝ} {s : Finset ι}
    (hh : ∀ i ∈ s, IsFee (h i)) : IsFee (fun x => ∑ i ∈ s, h i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const le_rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hh i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hh _ (Finset.mem_insert_of_mem hj)))

end IsFee
end OAI.NumberTheory.ShaFiniteness
end

-- === END OAI.NumberTheory.ShaFiniteness.Tensor.Fee ===

-- === BEGIN OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic ===
/-!
# Nonpositive curvature: paths

Basic CAT(0) API for thermal geometry. No completeness or properness in
`Space`. Uses squared-distance comparison with no chosen parametrization
data in the typeclass. The path `chord` is uniquely determined. Also polarization and
projection onto complete geodesically convex subsets.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

/-- CAT(0) comparison: squared distance is strongly convex on chords. -/
class Space (X : Type*) [MetricSpace X] : Prop where
  segment (a b : X) (t : I) : ∃ c : X, ∀ z : X,
    dist z c ^ 2 ≤ (1 - (t : ℝ)) * dist z a ^ 2 + t * dist z b ^ 2 -
      (1 - (t : ℝ)) * t * dist a b ^ 2

variable {X Y : Type*} [MetricSpace X] [Space X] [MetricSpace Y] [Space Y]

/-- Constant speed geodesic parametrization. -/
def chord (a b : X) (t : I) : X :=
  (Space.segment a b t).choose

theorem cn (a b : X) (t : I) (z : X) :
    dist z (chord a b t) ^ 2 ≤
      (1 - (t : ℝ)) * dist z a ^ 2 + t * dist z b ^ 2 -
      (1 - (t : ℝ)) * t * dist a b ^ 2 :=
  (Space.segment a b t).choose_spec z

variable {a b z : X} {t : I}

/-- Two upper bounds on distances force incidence. -/
theorem eq_chord (ha : dist z a ≤ t * dist a b)
    (hb : dist z b ≤ (1 - (t : ℝ)) * dist a b) : z = chord a b t := by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) le_rfl
  have ha' := pow_le_pow_left₀ dist_nonneg ha 2
  have hb' := pow_le_pow_left₀ dist_nonneg hb 2
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  linear_combination (1 - (t : ℝ)) * ha' + (t : ℝ) * hb'

@[simp] theorem chord_zero (a b : X) : chord a b 0 = a := by
  symm
  exact eq_chord (by simp) (by simp)

@[simp] theorem chord_one (a b : X) : chord a b 1 = b := by
  symm
  exact eq_chord (by simp [dist_comm]) (by simp)

@[simp] theorem chord_same (a : X) (t : I) : chord a a t = a := by
  symm
  exact eq_chord (by simp) (by simp)

private theorem chord_endpoints (a b : X) (t : I) :
    dist (chord a b t) a = t * dist a b ∧
    dist (chord a b t) b = (1 - (t : ℝ)) * dist a b := by
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have ha : dist (chord a b t) a ≤ t * dist a b := by
    rw [dist_comm]
    refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_self]
    exact le_of_eq (by ring)
  have hb : dist (chord a b t) b ≤ (1 - (t : ℝ)) * dist a b := by
    rw [dist_comm]
    refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_self, dist_comm b a]
    exact le_of_eq (by ring)
  constructor
  · linarith [dist_triangle_left a b (chord a b t)]
  · linarith [dist_triangle_left a b (chord a b t)]

@[simp] theorem dist_chord_left (a b : X) (t : I) :
    dist (chord a b t) a = t * dist a b := (chord_endpoints a b t).1

@[simp] theorem dist_chord_right (a b : X) (t : I) :
    dist (chord a b t) b = (1 - (t : ℝ)) * dist a b := (chord_endpoints a b t).2

@[simp] theorem chord_symm (a b : X) (t : I) :
    chord a b (σ t) = chord b a t := by
  apply eq_chord
  · rw [dist_chord_right, unitInterval.coe_symm_eq, sub_sub_cancel, dist_comm a b]
  · rw [dist_chord_left, unitInterval.coe_symm_eq, dist_comm a b]

theorem map_chord {f : X → Y} (hf : Isometry f) (a b : X) (t : I) :
    f (chord a b t) = chord (f a) (f b) t := by
  apply eq_chord <;> simp [hf.dist_eq]

@[simp] theorem dist_chord_time (a b : X) (s t : I) :
    dist (chord a b s) (chord a b t) = dist s t * dist a b := by
  rw [Subtype.dist_eq, Real.dist_eq]
  apply le_antisymm
  · refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_chord_left, dist_chord_right, mul_pow |(s : ℝ) - t|, sq_abs]
    exact le_of_eq (by ring)
  · have h := abs_dist_sub_le (chord a b s) (chord a b t) a
    rwa [dist_chord_left, dist_chord_left, ← sub_mul, abs_mul,
      abs_of_nonneg (dist_nonneg (x := a) (y := b))] at h

theorem dist_chord_tip (a b c : X) (t : I) :
    dist (chord a b t) (chord a c t) ≤ t * dist b c := by
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
  rw [dist_chord_left, dist_comm _ c]
  have h := cn a b t c
  rw [dist_comm c a, dist_comm c b] at h
  linear_combination (t : ℝ) * h

theorem dist_chord_le (a b c d : X) (t : I) :
    dist (chord a b t) (chord c d t) ≤ (1 - (t : ℝ)) * dist a c + t * dist b d := by
  refine (dist_triangle _ (chord c b t) _).trans (add_le_add ?_ (dist_chord_tip c b d t))
  simpa only [chord_symm, unitInterval.coe_symm_eq] using dist_chord_tip b a c (σ t)

theorem chord_convexComb (a b : X) (r s t : I) :
    chord a b (Set.Icc.convexComb r s t) =
    chord (chord a b r) (chord a b s) t := by
  symm
  apply eq_chord
  · have h := dist_chord_le (chord a b r) (chord a b s) a a t
    rw [chord_same, dist_chord_left, dist_chord_left] at h
    rw [Set.Icc.coe_convexComb]
    linear_combination h
  · have h := dist_chord_le (chord a b r) (chord a b s) b b t
    rw [chord_same, dist_chord_right, dist_chord_right] at h
    rw [Set.Icc.coe_convexComb]
    linear_combination h

theorem chord_chord_tip (a b : X) (s t : I) :
    chord a (chord a b s) t = chord a b (s * t) := by
  have h := (chord_convexComb a b 0 s t).symm
  rw [chord_zero] at h
  rw [h]
  congr 1
  ext
  simp [mul_comm]

theorem tendsto_chord {α : Type*} {l : Filter α}
    {f g : α → X} {r : α → I}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hr : Tendsto r l (𝓝 t)) :
    Tendsto (fun i => chord (f i) (g i) (r i)) l (𝓝 (chord a b t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h :
      Tendsto (fun i => ((1 - (r i : ℝ)) * dist (f i) a + r i * dist (g i) b) +
        dist (r i) t * dist a b) l (𝓝 0) := by
    have hr' := (continuous_subtype_val.tendsto t).comp hr
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hr').mul
      (tendsto_iff_dist_tendsto_zero.mp hf) |>.add
      (hr'.mul (tendsto_iff_dist_tendsto_zero.mp hg))).add
      ((tendsto_iff_dist_tendsto_zero.mp hr).mul_const (dist a b))
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro i
  exact (dist_triangle _ (chord a b (r i)) _).trans
    (add_le_add (dist_chord_le _ _ _ _ _) (dist_chord_time a b (r i) t).le)

theorem continuous_chord {α : Type*} [TopologicalSpace α]
    {f g : α → X} {r : α → I}
    (hf : Continuous f) (hg : Continuous g) (hr : Continuous r) :
    Continuous (fun i => chord (f i) (g i) (r i)) :=
  continuous_iff_continuousAt.mpr fun x => tendsto_chord (hf.tendsto x) (hg.tendsto x) (hr.tendsto x)

def halfTime : I := ⟨1 / 2, by constructor <;> norm_num⟩

@[simp] theorem coe_halfTime : (halfTime : ℝ) = 1 / 2 := rfl
@[simp] theorem symm_halfTime : σ halfTime = halfTime := by ext; simp; norm_num

theorem chord_halfTime_symm (a b : X) : chord a b halfTime = chord b a halfTime := by
  simpa only [symm_halfTime] using chord_symm a b halfTime

/-- Closed under geodesic segments. -/
def Geoconvex (s : Set X) : Prop :=
  ∀ ⦃a : X⦄, a ∈ s → ∀ ⦃b : X⦄, b ∈ s → ∀ t, chord a b t ∈ s

namespace Geoconvex

variable {s u : Set X}

theorem univ : Geoconvex (Set.univ : Set X) :=
  fun _ _ _ _ _ => Set.mem_univ _

theorem inter (hs : Geoconvex s) (hu : Geoconvex u) : Geoconvex (s ∩ u) :=
  fun _ ha _ hb t => ⟨hs ha.1 hb.1 t, hu ha.2 hb.2 t⟩

theorem iInter {ι : Sort*} {S : ι → Set X} (h : ∀ i, Geoconvex (S i)) :
    Geoconvex (⋂ i, S i) := by
  intro a ha b hb t
  simp only [Set.mem_iInter] at *
  exact fun i => h i (ha i) (hb i) t

theorem closure (hs : Geoconvex s) : Geoconvex (closure s) := by
  intro a ha b hb t
  refine map_mem_closure₂ (f := fun x y => chord x y t) ?_ ha hb (fun _ hx _ hy => hs hx hy t)
  exact continuous_chord continuous_fst continuous_snd continuous_const

/-- Any isometric copy whose image is geoconvex inherits CAT comparison. -/
theorem of_range {Z : Type*} [MetricSpace Z] {f : Z → X}
    (h : Geoconvex (Set.range f)) (hf : Isometry f) : Space Z where
  segment a b t := by
    obtain ⟨c, hc⟩ := h (Set.mem_range_self a) (Set.mem_range_self b) t
    refine ⟨c, fun z => ?_⟩
    simpa only [← hc, hf.dist_eq] using cn (f a) (f b) t (f z)

theorem space (hs : Geoconvex s) : Space s :=
  of_range (by simpa) isometry_subtype_coe

theorem range_iso {f : Y → X} (hf : Isometry f) :
    Geoconvex (Set.range f) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t
  exact ⟨_, map_chord hf a b t⟩

theorem closedBall (x : X) (r : ℝ) : Geoconvex (Metric.closedBall x r) := by
  intro a ha b hb t
  rw [Metric.mem_closedBall] at *
  have h := dist_chord_le a b x x t
  rw [chord_same] at h
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_minus_nonneg t
  linear_combination h + (1 - (t : ℝ)) * ha + (t : ℝ) * hb

theorem equalizer {f g : X → Y} (hf : Isometry f) (hg : LipschitzWith 1 g) :
    Geoconvex {x | f x = g x} := by
  intro a ha b hb t
  simp only [Set.mem_ofPred_eq] at *
  rw [map_chord hf]
  symm
  apply eq_chord
  · rw [hf.dist_eq, ha]
    simpa using hg.dist_le_mul (chord a b t) a
  · rw [hf.dist_eq, hb]
    simpa using hg.dist_le_mul (chord a b t) b

theorem fixed {f : X → X} (hf : LipschitzWith 1 f) :
    Geoconvex {x | f x = x} := by
  simpa [eq_comm] using equalizer isometry_id hf

end Geoconvex

theorem val_chord {s : Set X} [Space s] (a b : s) (t : I) :
    ((chord a b t : s) : X) = chord (a : X) b t :=
  map_chord isometry_subtype_coe a b t

/-- Polarization on two directed chords. -/
def cross (a b c d : X) : ℝ :=
  (dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2) / 2

omit [Space X] in
theorem cross_symm (a b c d : X) : cross a b c d = cross c d a b := by
  simp only [cross]
  rw [dist_comm a d, dist_comm b c, dist_comm a c, dist_comm b d]
  ring

omit [Space X] in
theorem cross_neg (a b c d : X) : cross a b d c = -cross a b c d := by
  simp only [cross]; ring

omit [Space X] in
@[simp] theorem cross_self (a b : X) : cross a b a b = dist a b ^ 2 := by
  simp only [cross, dist_self, dist_comm b a]
  ring

omit [Space X] in
theorem cross_add (a b c d m : X) :
    cross a b c d = cross a b c m + cross a b m d := by
  simp only [cross]; ring

theorem cn_joint (a b c d : X) (t : I) :
    dist (chord a c t) (chord b d t) ^ 2 ≤
    (1 - (t : ℝ)) ^ 2 * dist a b ^ 2 + (t : ℝ) ^ 2 * dist c d ^ 2 +
      2 * (1 - (t : ℝ)) * t * cross a b c d := by
  refine (cn _ _ _ _).trans ?_
  rw [dist_comm _ b, dist_comm _ d]
  have hb := cn a c t b
  have hd := cn a c t d
  rw [dist_comm b a] at hb
  rw [dist_comm d a, dist_comm d c] at hd
  unfold cross
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_minus_nonneg t
  linear_combination (1 - (t : ℝ)) * hb + (t : ℝ) * hd

private theorem polar {A B c : ℝ} (a : 0 < A) (b : 0 < B)
    (h : ∀ t : I, 0 ≤ (1 - (t : ℝ)) ^ 2 * A ^ 2 + (t : ℝ) ^ 2 * B ^ 2 +
      2 * (1 - (t : ℝ)) * t * -c) : c ≤ A * B := by
  let t : I := ⟨A / (A+B), unitInterval.div_mem a.le (by positivity) (by linarith)⟩
  specialize h t
  dsimp [t] at h
  field_simp at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*A*B by positivity)
  linear_combination h

theorem cross_le (a b c d : X) : cross a b c d ≤ dist a b * dist c d := by
  by_cases hab : a = b
  · subst b; simp only [cross, dist_self]; exact le_of_eq (by ring)
  by_cases hcd : c = d
  · subst d; simp only [cross, dist_self]; exact le_of_eq (by ring)
  refine polar (dist_pos.mpr hab) (dist_pos.mpr hcd) ?_
  intro t
  rw [dist_comm c d, ← cross_neg]
  exact (sq_nonneg _).trans (cn_joint _ _ _ _ _)

theorem abs_cross_le (a b c d : X) : |cross a b c d| ≤ dist a b * dist c d := by
  refine abs_le.mpr ⟨neg_le.mp ?_, cross_le _ _ _ _⟩
  rw [← cross_neg, dist_comm c d]
  exact cross_le _ _ _ _

/-- Same chord inequality as squared distance. -/
def Quad (s : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ∀ t : I,
    f (chord a b t) ≤ (1 - (t : ℝ)) * f a + t * f b -
      (1 - (t : ℝ)) * t * dist a b ^ 2

variable {s : Set X} {f : X → ℝ}

theorem quad_dist (s : Set X) (z : X) : Quad s (fun a => dist z a ^ 2) :=
  fun a _ b _ t => cn a b t z

theorem Quad.variance (hf : Quad s f) (hs : Geoconvex s)
    (ha : a ∈ s) (h : IsMinOn f s a) (hb : b ∈ s) :
    f a + dist a b ^ 2 ≤ f b := by
  suffices f a + (1 - 0) * dist a b ^ 2 ≤ f b by simpa using this
  refine le_of_tendsto (show Tendsto (fun t : ℝ => f a + (1 - t) * dist a b ^ 2)
    (𝓝[>] 0) (𝓝 (f a + (1 - 0) * dist a b ^ 2)) from
    (Continuous.continuousWithinAt (by fun_prop))) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with t ht ht'
  let t' : I := ⟨t, (show 0 < t from ht).le, ht'⟩
  have hh := (h (hs ha hb t')).trans (hf ha hb t')
  apply le_of_mul_le_mul_left _ (show 0 < t from ht)
  dsimp [t'] at hh
  linear_combination hh

theorem Quad.exists_min (hf : Quad s f) (hs : Geoconvex s)
    (hc : IsComplete s) (hne : s.Nonempty)
    (hb : BddBelow (f '' s)) (hclosed : ∀ r, IsClosed {x ∈ s | f x ≤ r}) :
    ∃ a ∈ s, IsMinOn f s a := by
  let l := sInf (f '' s)
  have hl {x} (hx : x ∈ s) : l ≤ f x := csInf_le hb ⟨x, hx, rfl⟩
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_tendsto_sInf (hne.image f) hb
  choose x hx heq using hr'
  have hx' : Tendsto (fun n => f (x n)) atTop (𝓝 l) := by simpa only [heq]
  have hcau : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx'.eventually
      (gt_mem_nhds (show l < l + ε^2/4 from lt_add_of_pos_right _ (by positivity))))
    change ∀ n ≥ N, f (x n) < _ at hN
    refine ⟨N, fun m hm n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h := (hl (hs (hx m) (hx n) halfTime)).trans (hf (hx m) (hx n) halfTime)
    rw [coe_halfTime] at h
    linarith only [h, hN m hm, hN n hn]
  obtain ⟨a, ha, hxa⟩ := hc _ hcau (le_principal_iff.mpr (show ∀ᶠ n in atTop, x n ∈ s
    from Eventually.of_forall hx))
  have ha' : f a ≤ l := by
    refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    refine ((hclosed b).mem_of_tendsto (show Tendsto x atTop (𝓝 a) from hxa) ?_).2
    filter_upwards [hx'.eventually (ge_mem_nhds hb)] with n hn
    exact ⟨hx n, hn⟩
  exact ⟨a, ha, isMinOn_iff.mpr fun y hy => ha'.trans (hl hy)⟩

theorem Quad.unique (hf : Quad s f) (hs : Geoconvex s)
    (ha : a ∈ s) (h : IsMinOn f s a) (hb : b ∈ s) (hle : f b ≤ f a) : b = a := by
  symm
  apply dist_le_zero.mp
  nlinarith [hf.variance hs ha h hb]

/-- Pythagorean projection. -/
structure Projects (s : Set X) (x p : X) : Prop where
  mem : p ∈ s
  sq_le : ∀ ⦃y⦄, y ∈ s → dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2

omit [Space X] in
theorem Projects.dist_le {x p y : X} (h : Projects s x p) (hy : y ∈ s) :
    dist x p ≤ dist x y :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (h.sq_le hy)) dist_nonneg

omit [Space X] in
theorem Projects.unique {x p y : X} (h : Projects s x p) (hy : y ∈ s)
    (hle : dist x y ≤ dist x p) : y = p := by
  symm
  apply dist_le_zero.mp
  nlinarith [h.sq_le hy, dist_nonneg (x:=x) (y:=y)]

theorem Projects.contract {x p y q : X} (h : Projects s x p) (h' : Projects s y q) :
    dist p q ≤ dist x y := by
  have ha := h.sq_le h'.mem
  have hb := h'.sq_le h.mem
  rw [dist_comm q p] at hb
  have hc := cross_le x y p q
  unfold cross at hc
  nlinarith [dist_nonneg (x:=x) (y:=y)]

/-- Defaults to the input if no strong projection exists. -/
def project (s : Set X) (x : X) : X := by
  classical
  exact if h : ∃ p, Projects s x p then h.choose else x

theorem Geoconvex.projects (hs : Geoconvex s)
    (hc : IsComplete s) (hne : s.Nonempty) (x : X) : Projects s x (project s x) := by
  have hex : ∃ p, Projects s x p := by
    have hb : BddBelow ((fun y => dist x y ^ 2) '' s) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, -, rfl⟩
      exact sq_nonneg _
    obtain ⟨p, hp, h⟩ := (quad_dist s x).exists_min hs hc hne hb (fun r =>
      hc.isClosed.inter (isClosed_le (show Continuous (fun y => dist x y ^ 2) by fun_prop)
        (continuous_const (y := r))))
    exact ⟨p, hp, fun _ hy => (quad_dist s x).variance hs hp h hy⟩
  rw [project, dite_eq_left hex]
  exact hex.choose_spec

omit [Space X] in
theorem project_self {x : X} (h : x ∈ s) : project s x = x := by
  unfold project
  split
  · rename_i hp
    exact (hp.choose_spec.unique h (by simp)).symm
  · rfl

theorem Geoconvex.lipschitz_project (hs : Geoconvex s)
    (hc : IsComplete s) (hne : s.Nonempty) : LipschitzWith 1 (project s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using (hs.projects hc hne x).contract (hs.projects hc hne y)

end OAI.NumberTheory.Transcendence.Schanuel.CAT

namespace Isometry

export OAI.NumberTheory.Transcendence.Schanuel.CAT (map_chord)

end Isometry
end
end

-- === END OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
