module

public import EHP.Certificates.QuinticShapeBox

@[expose] public section
open Metric

namespace EHP.Certificates

inductive QuinticShapeReason where
  | order | lens (i : QuinticPair) | det (i j : QuinticPair)
  | fCap | gCap | fAll | gAll
  deriving Inhabited

namespace QuinticShapeReason

def fTest (lower upper : ℤ) : Bool :=
  decide (17^20*upper^2 < 7^20*48^4*lower^5)
def gTest (lower upper : ℤ) : Bool :=
  decide (17^30*upper^3 < 2^40*5^30*48^6*lower^5)

def check (s : ℕ) (B : QuinticShapeBox) : QuinticShapeReason → Bool
  | .order => decide (B.v.re.hi<B.u.re.lo ∨ (s:ℤ)<B.u.re.lo+B.v.re.lo)
  | .lens i => decide ((s:ℤ)^2 < (B.rootDiff s i).normSq.lo)
  | .det i j =>
    let I := (B.chordRect s i).det (B.chordRect s j)
    decide (0<I.lo ∨ I.hi<0)
  | .fCap => fTest (B.fRect s).normSq.lo (QuinticShapeBox.cap s)
  | .gCap => gTest (B.gRect s).normSq.lo (QuinticShapeBox.cap s)
  | .fAll => fTest (B.fRect s).normSq.lo (B.upper s)
  | .gAll => gTest (B.gRect s).normSq.lo (B.upper s)

private theorem lower_nonneg (I : IntRectangle) : 0≤I.normSq.lo := by
  change 0≤I.re.absLo^2+I.im.absLo^2
  positivity

private theorem fTest_sound {B : QuinticShapeBox} {s : ℕ} {u v : ℂ}
    (h : B.Contains s u v) (M : ℤ)
    (hM : (24*(s:ℝ)^5*diam (quinticShapeValues u v))^2 ≤ (M:ℝ))
    (hc : fTest (B.fRect s).normSq.lo M=true) : QuinticShapeBoundAt u v := by
  have hl := (IntRectangle.normSq_mem (QuinticShapeBox.fRect_mem h)).1
  have he : ‖(16:ℂ)*(s:ℂ)^2*quinticShapeF u v‖=16*(s:ℝ)^2*‖quinticShapeF u v‖ := by
    norm_num [norm_mul,norm_pow]
  rw [he] at hl
  have hF : (0:ℝ)≤((B.fRect s).normSq.lo:ℝ) := by exact_mod_cast lower_nonneg _
  have hi : (17:ℤ)^20*M^2<7^20*48^4*(B.fRect s).normSq.lo^5 := of_decide_eq_true hc
  have hr : (17:ℝ)^20*(M:ℝ)^2<7^20*48^4*((B.fRect s).normSq.lo:ℝ)^5 := by exact_mod_cast hi
  apply quintic_shape_bound_of_power_test _ _ _ (s:ℝ) (norm_nonneg _) (norm_nonneg _)
    diam_nonneg (Nat.cast_nonneg _) (Or.inl ?_)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hM 2) (by positivity)).trans_lt
    (hr.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF hl 5) (by positivity)))

private theorem gTest_sound {B : QuinticShapeBox} {s : ℕ} {u v : ℂ}
    (h : B.Contains s u v) (M : ℤ)
    (hM : (24*(s:ℝ)^5*diam (quinticShapeValues u v))^2 ≤ (M:ℝ))
    (hc : gTest (B.gRect s).normSq.lo M=true) : QuinticShapeBoundAt u v := by
  have hl := (IntRectangle.normSq_mem (QuinticShapeBox.gRect_mem h)).1
  have he : ‖(32:ℂ)*(s:ℂ)^3*quinticShapeG u v‖=32*(s:ℝ)^3*‖quinticShapeG u v‖ := by
    norm_num [norm_mul,norm_pow]
  rw [he] at hl
  have hG : (0:ℝ)≤((B.gRect s).normSq.lo:ℝ) := by exact_mod_cast lower_nonneg _
  have hi : (17:ℤ)^30*M^3<2^40*5^30*48^6*(B.gRect s).normSq.lo^5 := of_decide_eq_true hc
  have hr : (17:ℝ)^30*(M:ℝ)^3<2^40*5^30*48^6*((B.gRect s).normSq.lo:ℝ)^5 := by exact_mod_cast hi
  apply quintic_shape_bound_of_power_test _ _ _ (s:ℝ) (norm_nonneg _) (norm_nonneg _)
    diam_nonneg (Nat.cast_nonneg _) (Or.inr ?_)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hM 3) (by positivity)).trans_lt
    (hr.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG hl 5) (by positivity)))

theorem sound (s : ℕ) (B : QuinticShapeBox) (r : QuinticShapeReason) (hr : check s B r=true)
    (u v : ℂ) (h : B.Contains s u v) (H : QuinticShapeData u v)
    (ho : u.re≤v.re) (hs : u.re+v.re≤1) : QuinticShapeBoundAt u v := by
  cases r with
  | order =>
    have hu := h.1.1
    have hv := h.2.1
    simp only [IntSpan.Contains,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
      sub_zero] at hu hv
    have h₁ := mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg s : (0:ℝ)≤s)
    have h₂ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg s : (0:ℝ)≤s)
    rcases (of_decide_eq_true hr : B.v.re.hi<B.u.re.lo ∨ (s:ℤ)<B.u.re.lo+B.v.re.lo) with o|o
    · have : (B.v.re.hi:ℝ)<B.u.re.lo := by exact_mod_cast o
      linarith only [this,hu.1,hv.2,h₁]
    · have : (s:ℝ)<(B.u.re.lo:ℝ)+B.v.re.lo := by exact_mod_cast o
      linarith only [this,hu.1,hv.1,h₂]
  | lens i =>
    exact ((not_lt_of_ge (QuinticShapeBox.rootDiff_lower h H i)) (of_decide_eq_true hr)).elim
  | det i j =>
    let I := (B.chordRect s i).det (B.chordRect s j)
    have hh := IntRectangle.det_mem (QuinticShapeBox.chordRect_mem h i)
      (QuinticShapeBox.chordRect_mem h j)
    rw [quintic_shape_parallel_chords H (24*(s:ℂ)^5) i j] at hh
    change (I.lo:ℝ)≤0 ∧ 0≤(I.hi:ℝ) at hh
    rcases (of_decide_eq_true hr : 0<I.lo ∨ I.hi<0) with o|o
    · exact ((not_lt_of_ge hh.1) (by exact_mod_cast o)).elim
    · exact ((not_lt_of_ge hh.2) (by exact_mod_cast o)).elim
  | fCap => exact fTest_sound h _ (QuinticShapeBox.diameter_le_cap H) hr
  | gCap => exact gTest_sound h _ (QuinticShapeBox.diameter_le_cap H) hr
  | fAll => exact fTest_sound h _ (QuinticShapeBox.diameter_le_upper h H) hr
  | gAll => exact gTest_sound h _ (QuinticShapeBox.diameter_le_upper h H) hr

end QuinticShapeReason

inductive QuinticShapeAxis where
  | ur | ui | vr | vi
  deriving Inhabited

namespace QuinticShapeBox

def half (I : IntSpan) (right : Bool) : IntSpan :=
  let mid := (I.lo+I.hi)/2
  if right then ⟨mid,I.hi⟩ else ⟨I.lo,mid⟩

def child (B : QuinticShapeBox) (axis : QuinticShapeAxis) (right : Bool) : QuinticShapeBox :=
  match axis with
  | .ur => { B with u.re := half B.u.re right }
  | .ui => { B with u.im := half B.u.im right }
  | .vr => { B with v.re := half B.v.re right }
  | .vi => { B with v.im := half B.v.im right }

private theorem mem_half {I : IntSpan} {x : ℝ} (h : I.Contains x) :
    (half I false).Contains x ∨ (half I true).Contains x := by
  by_cases hx : x ≤ (((I.lo+I.hi)/2:ℤ):ℝ)
  · exact Or.inl ⟨h.1,hx⟩
  · exact Or.inr ⟨le_of_not_ge hx,h.2⟩

theorem mem_child {B : QuinticShapeBox} (axis : QuinticShapeAxis) {s : ℕ} {u v : ℂ}
    (h : B.Contains s u v) : (B.child axis false).Contains s u v ∨ (B.child axis true).Contains s u v := by
  cases axis with
  | ur =>
    rcases mem_half h.1.1 with a|a
    · exact Or.inl ⟨⟨a,h.1.2⟩,h.2⟩
    · exact Or.inr ⟨⟨a,h.1.2⟩,h.2⟩
  | ui =>
    rcases mem_half h.1.2 with a|a
    · exact Or.inl ⟨⟨h.1.1,a⟩,h.2⟩
    · exact Or.inr ⟨⟨h.1.1,a⟩,h.2⟩
  | vr =>
    rcases mem_half h.2.1 with a|a
    · exact Or.inl ⟨h.1,⟨a,h.2.2⟩⟩
    · exact Or.inr ⟨h.1,⟨a,h.2.2⟩⟩
  | vi =>
    rcases mem_half h.2.2 with a|a
    · exact Or.inl ⟨h.1,⟨h.2.1,a⟩⟩
    · exact Or.inr ⟨h.1,⟨h.2.1,a⟩⟩

def Valid (s : ℕ) (B : QuinticShapeBox) : Prop :=
  ∀ u v : ℂ, B.Contains s u v → QuinticShapeData u v → u.re≤v.re → u.re+v.re≤1 →
    QuinticShapeBoundAt u v

theorem split_valid (s : ℕ) (B : QuinticShapeBox) (i : QuinticShapeAxis)
    (hl : (B.child i false).Valid s) (hr : (B.child i true).Valid s) : B.Valid s := by
  intro u v h H ho hs
  exact (B.mem_child i h).elim (fun hh => hl u v hh H ho hs) (fun hh => hr u v hh H ho hs)

end QuinticShapeBox

inductive QuinticShapeTree where
  | leaf (reason : QuinticShapeReason)
  | cut (axis : QuinticShapeAxis) (left right : QuinticShapeTree)
  deriving Inhabited

namespace QuinticShapeTree

def check (s : ℕ) (B : QuinticShapeBox) : QuinticShapeTree → Bool
  | .leaf r => r.check s B
  | .cut i l r => check s (B.child i false) l && check s (B.child i true) r

theorem sound (s : ℕ) (B : QuinticShapeBox) (t : QuinticShapeTree)
    (h : t.check s B = true) : B.Valid s := by
  induction t generalizing B with
  | leaf r => exact QuinticShapeReason.sound s B r h
  | cut i l r il ir =>
    rcases Bool.and_eq_true_iff.mp h with ⟨hl,hr⟩
    exact B.split_valid s i (il _ hl) (ir _ hr)

end QuinticShapeTree

end EHP.Certificates
