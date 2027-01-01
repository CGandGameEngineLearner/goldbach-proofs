import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rank-one exchange from endpoint geometry. The argument has no characteristic
restriction, and does not postulate a Gaussian rewrite or a root-group
commutator formula. -/

namespace PinTurns
variable {k H X : Type} [Field k] [Group H] [MulAction H X]
variable {U V : k → H} {b : kˣ →* H} {lo hi : X}

/-- Additive root parameter. -/
structure AdditiveParam (U : k → H) : Prop where
  zero : U 0 = 1
  add : ∀ x y, U x * U y = U (x+y)

theorem AdditiveParam.neg (h : AdditiveParam U) (x : k) : (U x)⁻¹ = U (-x) := by
  apply mul_left_cancel (a := U x)
  rw [mul_inv_cancel,h.add,add_neg_cancel,h.zero]

theorem AdditiveParam.rescale (h : AdditiveParam V) (c : k) :
    AdditiveParam (fun t => V (c*t)) := by
  exact ⟨by simp [h.zero],fun x y => by rw [h.add,mul_add]⟩

def turn (U V : k → H) (q : kˣ) := U q.val * V (-q.val⁻¹) * U q.val

/-- The usual exchange law follows purely algebraically from the equality
of one-parameter turns. No division by 2 or root-group classification. -/
theorem exchange (hu : AdditiveParam U) (hv : AdditiveParam V)
    (hs : ∀ (z : kˣ) (x : k), b z * U x = U (z.val^2*x) * b z)
    (hr : ∀ (q r : kˣ), turn U V q = b (q/r) * turn U V r)
    (s t : k) (z : kˣ) (hz : z.val = 1 + s*t) :
    U s * V t = V (t/z.val) * b z * U (s/z.val) := by
  by_cases ht : t = 0
  · have he : z = 1 := Units.ext (by simpa [ht] using hz)
    simp [ht,he,hv.zero]
  let r : kˣ := (Units.mk0 t ht)⁻¹
  let q : kˣ := z*r
  have ha : r.val = t⁻¹ := by simp [r]
  have hr' : r.val⁻¹ = t := by rw [ha,inv_inv]
  have hq : q.val = z.val*t⁻¹ := by rw [show q = z*r from rfl,Units.val_mul,ha]
  have hq' : q.val⁻¹ = t/z.val := by rw [hq,mul_inv_rev,inv_inv,div_eq_mul_inv]
  have hsub : q.val - r.val = s := by rw [hq,ha,hz]; field_simp; ring
  have hp : z.val^2 * (r.val - s/z.val) = q.val := by
    rw [hq,ha]
    have hn := z.ne_zero
    field_simp
    rw [hz]
    ring
  have hrz : q/r = z := mul_div_cancel_right z r
  have hr0 := hr q r
  rw [hrz,turn,turn,hq',hr'] at hr0
  have huq : U q.val = U s * U r.val := by rw [hu.add,← hsub,sub_add_cancel]
  have hb : b z * U r.val = U q.val * b z * U (s/z.val) := by
    rw [← hp, ← hs, mul_assoc,hu.add,sub_add_cancel]
  have hm : V (-(t/z.val)) * U s = b z * U (s/z.val) * V (-t) := by
    apply mul_right_cancel (b := U r.val)
    apply mul_left_cancel (a := U q.val)
    calc
      _ = U q.val * V (-(t/z.val)) * U q.val := by simp only [mul_assoc,← huq]
      _ = _ := by
        rw [hr0,← mul_assoc,← mul_assoc,hb]
        simp only [mul_assoc]
  apply mul_left_cancel (a := V (-(t/z.val)))
  rw [← mul_assoc,hm,mul_assoc _ (V (-t)),hv.add,neg_add_cancel,hv.zero,mul_one,
      ← mul_assoc,← mul_assoc,hv.add,neg_add_cancel,hv.zero,one_mul]

theorem read_positive (hu : AdditiveParam U) (hf : Function.Injective (fun s => U s • lo))
    (hv : ∀ s, V s • lo = lo) (hb : ∀ z, b z • lo = lo)
    (s t u v : k) (z z' : kˣ)
    (h : V s * b z * U t = V u * b z' * U v) : t = v := by
  have he := congrArg (fun a : H => a⁻¹ • lo) h
  have fixed {a : H} (ha : a • lo = lo) : a⁻¹ • lo = lo := by
    rw [← ha,inv_smul_smul,ha]
  simp only [mul_inv_rev,mul_smul,fixed (hv _),fixed (hb _),hu.neg] at he
  exact neg_injective (hf he)

/-- The two root parameters are rescaled using a single meeting point of
the two affine orbits. The torus acts with reciprocal weights. -/
structure Axis (U V : k → H) (b : kˣ →* H) (lo hi : X) : Prop where
  pos : AdditiveParam U
  neg : AdditiveParam V
  fixes_hi : ∀ s, U s • hi = hi
  fixes_lo : ∀ s, V s • lo = lo
  free_lo : Function.Injective (fun s => U s • lo)
  cofix : ∀ z, b z • lo = lo
  square : ∀ (z : kˣ) (x : k), b z * U x = U (z.val^2*x) * b z
  meeting : ∃ a c : k, a ≠ 0 ∧ c ≠ 0 ∧ U a • lo = V c • hi
  scaling : ∀ z : kˣ, ∃ h : H,
    h • lo = lo ∧ h • hi = hi ∧
    (∀ x : k, h * U x = U (z.val*x) * h) ∧
    (∀ y : k, h * V y = V (y/z.val) * h) ∧
    ∀ x y : k, let g := U x * V y * U x
               g • lo = hi → g • hi = lo → h * g = b z * g * h

theorem Axis.normalize (h : Axis U V b lo hi) : ∃ c : k, c ≠ 0 ∧
    ∀ x : k, x ≠ 0 → U x • lo = V (c/x) • hi := by
  obtain ⟨a,d,ha,hd,he⟩ := h.meeting
  refine ⟨a*d,mul_ne_zero ha hd,?_⟩
  intro x hx
  let q := Units.mk0 (x/a) (div_ne_zero hx ha)
  obtain ⟨t,hlo,hhi,hp,hn,_⟩ := h.scaling q
  have ht := congrArg (t • ·) he
  change t • (U a • lo) = t • (V d • hi) at ht
  rw [← mul_smul,← mul_smul,hp,hn,mul_smul,mul_smul,hlo,hhi] at ht
  have h1 : q.val * a = x := div_mul_cancel₀ x ha
  have h2 : d/q.val = a*d/x := by change d/(x/a) = _; field_simp
  rwa [h1,h2] at ht

theorem Axis.turn_ratio (h : Axis U V b lo hi) (c : k)
    (he : ∀ x : k, x ≠ 0 → U x • lo = V (c/x) • hi) :
    ∀ q r : kˣ, turn U (fun y => V (c*y)) q = b (q/r) * turn U (fun y => V (c*y)) r := by
  have sw (r : kˣ) : turn U (fun y => V (c*y)) r • lo = hi ∧
      turn U (fun y => V (c*y)) r • hi = lo := by
    have hn : c*(-r.val⁻¹) = -(c/r.val) := by rw [mul_neg,div_eq_mul_inv]
    have hn' : c*(-r.val⁻¹) = c/(-r.val) := by rw [hn,div_neg]
    constructor
    · unfold turn
      rw [mul_smul,mul_smul,he _ r.ne_zero,← mul_smul _ _ hi,h.neg.add,hn,
        neg_add_cancel,h.neg.zero,one_smul,h.fixes_hi]
    · simp only [turn]
      rw [mul_smul,h.fixes_hi,mul_smul,hn',← he _ (neg_ne_zero.mpr r.ne_zero),
        ← mul_smul,h.pos.add,add_neg_cancel,h.pos.zero,one_smul]
  intro q r
  obtain ⟨t,_,_,hp,hn,hf⟩ := h.scaling (q/r)
  have hx : (q/r).val*r.val = q.val := by simp
  have hy : c*(-r.val⁻¹)/(q/r).val = c*(-q.val⁻¹) := by
    rw [show (q/r).val = q.val/r.val by simp]
    have hu := q.ne_zero
    have hv := r.ne_zero
    field_simp
  have h0 := hf r.val (c*(-r.val⁻¹)) (sw r).1 (sw r).2
  unfold turn
  rw [← mul_assoc,← mul_assoc,hp,mul_assoc _ t (V _),hn,
    mul_assoc _ (V _ * t) (U _),mul_assoc _ t (U _),hp,hx,hy] at h0
  apply mul_right_cancel (b := t)
  simpa only [mul_assoc] using h0

theorem Axis.exchange_and_read (h : Axis U V b lo hi) :
    ∃ c : k, c ≠ 0 ∧
      let W := fun t => V (c*t)
      (∀ (s t : k) (z : kˣ), z.val = 1 + s*t →
        U s * W t = W (t/z.val) * b z * U (s/z.val)) ∧
      (∀ (s t u v : k) (z z' : kˣ), W s * b z * U t = W u * b z' * U v → t = v) := by
  obtain ⟨c,hc,he⟩ := h.normalize
  exact ⟨c,hc,exchange h.pos (h.neg.rescale c) h.square (h.turn_ratio c he),
    read_positive h.pos h.free_lo (V := fun t => V (c*t)) (fun t => h.fixes_lo _) h.cofix⟩

end PinTurns
