import Conjectures.TriangleLogSaving.Dc06.Base

-- Adapted from our earlier DB12 port estimates.

open Real Finset
noncomputable section
namespace Spill

open Lanes Wdg
variable {m b K Z N D : ℕ} {X V d δ u : ℝ}

private theorem dims (g : Env m K Z N D X V d δ u) :
    0 < w m δ ∧ (m:ℝ)*w m δ = δ ∧ δ ≤ 1/100 ∧
    δ ≤ u ∧ ((m:ℝ)+2)*δ ≤ 1 ∧ 4 ≤ w m δ*(log Z)^3 ∧
    1000 ≤ V ∧ 2 ≤ d*w m δ := by
  have hm : (100:ℝ) ≤ m := by exact_mod_cast (show 100 ≤ m by have := g.mp; omega)
  have hs : 10^6*(m:ℝ) ≤ K := by
    have hi : 10^12*(m:ℝ)^2 ≤ K := by exact_mod_cast g.scale
    nlinarith
  have hl := hs.trans g.l
  have hp : 0 < δ := lt_of_le_of_ne g.pos (by rintro rfl; norm_num at *; linarith [g.lower])
  have hr : ((m:ℝ)+2)*δ ≤ 1 :=
    by nlinarith [g.tinyD, g.tiny]
  have he : (m:ℝ)*w m δ = δ := mul_div_cancel₀ _ (by positivity)
  have hw : 0 < w m δ := by unfold w; positivity
  have hc : 4 ≤ w m δ*(log Z)^3 := by
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
    rw [← mul_assoc,he]
    nlinarith only [mul_le_mul_of_nonneg_left g.lower (show 0 ≤ log Z by linarith),
      show 48*((m:ℝ)+4) ≤ log Z by linarith]
  have hl3 : (log Z)^3 ≤ V :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ log Z) (show 3 ≤ 8 by decide)).trans g.room
  have hv : 1000 ≤ V := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) (show 10 ≤ log Z by linarith) 3
    linarith
  refine ⟨hw,he,?_,?_,hr,hc,hv,?_⟩
  · nlinarith
  · apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by linarith)
    linarith [g.inv]
  · nlinarith only [hc,mul_le_mul_of_nonneg_left (show (log Z)^3 ≤ d by
      linarith [g.gap]) hw.le]

private theorem qend (g : Env m K Z N D X V d δ u) {t : ℕ × ℕ} {i : ℕ} (ht : valid b m i t)
    {z : ℝ} (hz : z = 0 ∨ z = 1/2) :
    (1+B m δ)*Q m t d δ z ≤ d*(1+((t.2:ℝ)+1+z+1/2)*w m δ) := by
  obtain ⟨hw,he,_,_,_,_,hv,_⟩ := dims g
  have hd : 0 < d := by linarith [g.gap]
  have hj' : (t.2:ℝ)+4 ≤ m := by exact_mod_cast (show t.2+4 ≤ m by have := ht.2.1; have := ht.2.2.1; omega)
  have hu : ((t.2:ℝ)+1+z)*w m δ ≤ δ := by
    apply le_trans _ he.le
    exact mul_le_mul_of_nonneg_right (by rcases hz with rfl | rfl <;> linarith) hw.le
  unfold Q B A
  rw [← mul_assoc, mul_comm (1+_) d, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd.le
  have hb : 0 ≤ (1-2*δ)*w m δ/2 := by nlinarith [g.tiny]
  nlinarith only [mul_le_mul_of_nonneg_left hu hb,
    mul_nonneg (show 0 ≤ δ by exact g.pos) hw.le, mul_nonneg (sq_nonneg δ) hw.le]

private theorem cubeP (g : Env m K Z N D X V d δ u) {t : ℕ × ℕ} {i : ℕ} (ht : valid b m i t) : (N:ℝ) < (P m t V δ)^3 := by
  obtain ⟨hw,he,_,_,hr,_⟩ := dims g
  have hn : (t.1:ℝ)+4 ≤ m := by exact_mod_cast ht.2.1
  have hh : exp (-δ) < 1-((t.1:ℝ)+2)*w m δ := by
    rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    have hle : ((t.1:ℝ)+2)*w m δ + 2*w m δ ≤ δ := by nlinarith
    have hn' : 0 ≤ 1-((t.1:ℝ)+2)*w m δ := by linarith [g.tiny]
    nlinarith only [mul_le_mul_of_nonneg_right (add_one_le_exp δ) hn',
      mul_le_mul_of_nonneg_right hr hw.le,hw,hle,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show (t.1:ℝ)+2 ≤ (m:ℝ)+2 by linarith) g.pos) hw.le]
  rw [← g.cube]
  exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hh g.vp) (by have := g.vp; positivity)
    (by decide)

private theorem portSize (g : Env m K Z N D X V d δ u) {c U : ℝ}
    (hc : w m δ/4 ≤ c) (ht : c ≤ δ) (hl : V/2 ≤ U) (hu : (1+c)*U ≤ 2*d) :
    sizeOK Z c U := by
  obtain ⟨_,_,hs,_,_,hw,hv,_⟩ := dims g
  have hn : 8*(N:ℝ) ≤ 9*Z := by exact_mod_cast g.zn
  rw [g.half, ← g.prod] at hn
  have hd : 0 < d := by linarith [g.gap]
  refine ⟨⟨by linarith,g.big.trans (pow_le_pow_left₀ (by linarith) hl _),
    hu.trans (by nlinarith)⟩,?_,ht.trans hs⟩
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (log Z)^3 by
    have := g.l
    have : 0 ≤ log Z := by linarith
    positivity)]

theorem ports (g : Env m K Z N D X V d δ u) {t : ℕ × ℕ} {i : ℕ} (ht : valid b m i t)
    (z : ℝ) (hz : z = 0 ∨ z = 1/2) :
    let a := A m δ
    let b := B m δ
    let p := P m t V δ
    let q := Q m t d δ z
    sizeOK Z a p ∧ sizeOK Z b q ∧ (N:ℝ) < p^3 ∧
    (93/100)*V ≤ p ∧ (1+a)*p ≤ V ∧ (D:ℝ) < q ∧ (1+b)*q ≤ (1+δ)*d ∧
    (1-u)*X ≤ p*q ∧ ((1+a)*p)*((1+b)*q) ≤ X := by
  dsimp only
  obtain ⟨hw,he,hs,hu,_,_,hv,hdw⟩ := dims g
  have hd : 0 < d := by linarith [g.gap]
  have hn : (t.1:ℝ)+4 ≤ m := by exact_mod_cast ht.2.1
  have hj' : (t.2:ℝ)+1 ≤ t.1 := by exact_mod_cast ht.2.2.1
  have hz' : 0 ≤ z ∧ z ≤ 1/2 := by rcases hz with rfl | rfl <;> norm_num
  have ha : w m δ/4 ≤ A m δ ∧ A m δ ≤ δ := by
    unfold A
    constructor <;> nlinarith [g.pos]
  have hb : w m δ/4 ≤ B m δ ∧ B m δ ≤ δ := by
    unfold B A
    constructor <;> nlinarith [g.pos]
  have hp : (1-δ)*V ≤ P m t V δ := by
    unfold P
    nlinarith only [mul_le_mul_of_nonneg_left
      (show ((t.1:ℝ)+2)*w m δ ≤ δ by nlinarith) g.vp.le]
  have hp' : (93/100)*V ≤ P m t V δ := by nlinarith
  have hq : (D:ℝ) < Q m t d δ z := by
    unfold Q
    nlinarith only [g.high,hdw,mul_le_mul_of_nonneg_left
      (show w m δ ≤ ((t.2:ℝ)+1+z)*w m δ by nlinarith [hz'.1]) hd.le]
  let y := ((t.2:ℝ)+2)*w m δ
  have hy : 0 ≤ y := by unfold y; positivity
  have hyt : y ≤ δ := by unfold y; nlinarith
  have hr : (1+B m δ)*Q m t d δ z ≤ d*(1+y) := by
    refine (qend g ht hz).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
    unfold y
    nlinarith [hz'.2]
  have hl : (1+A m δ)*P m t V δ ≤ V*(1-y) := by
    have ha' : A m δ + y ≤ ((t.1:ℝ)+2)*w m δ := by
      unfold A y
      nlinarith [g.pos]
    unfold P
    rw [← mul_assoc,mul_comm (1+_) V,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ g.vp.le
    nlinarith only [ha',mul_nonneg (show 0 ≤ A m δ by linarith [ha.1])
      (show 0 ≤ ((t.1:ℝ)+2)*w m δ by positivity)]
  have hl' : (1+A m δ)*P m t V δ ≤ V := hl.trans (by nlinarith)
  have hr' : (1+B m δ)*Q m t d δ z ≤ (1+δ)*d := hr.trans (by nlinarith)
  refine ⟨portSize g ha.1 ha.2 (by linarith) (by linarith [g.gap]),
    portSize g hb.1 hb.2 (by linarith [g.low,g.gap]) (by nlinarith),
    cubeP g ht,hp',hl',hq,hr',?_,?_⟩
  · rw [← g.prod,← mul_assoc]
    exact mul_le_mul (le_trans (by nlinarith : (1-u)*V ≤ (1-δ)*V) hp)
      (g.low.trans hq.le) hd.le (by linarith)
  · have hp0 : 0 ≤ (1+A m δ)*P m t V δ :=
      mul_nonneg (by linarith [ha.1]) (by linarith)
    have hq0 : 0 ≤ (1+B m δ)*Q m t d δ z :=
      mul_nonneg (by linarith [hb.1]) (by linarith [g.low])
    refine (mul_le_mul hl hr hq0 (hp0.trans hl)).trans ?_
    rw [← g.prod]
    nlinarith only [mul_nonneg (mul_nonneg g.vp.le hd.le) (sq_nonneg y)]

private theorem pointP (g : Env m K Z N D X V d δ u) {t : ℕ × ℕ} {i : ℕ}
    (_ht : valid b m i t) {p : ℕ} (hp : p ∈ band Z (A m δ) (P m t V δ)) :
    V*(1-((t.1:ℝ)+2)*w m δ) ≤ p ∧ (p:ℝ) < V*(1-((t.1:ℝ)+1)*w m δ) := by
  obtain ⟨hw,_,hs,_⟩ := dims g
  refine ⟨(mem_filter.mp hp).2.2.1, (mem_filter.mp hp).2.2.2.trans_le ?_⟩
  unfold P
  rw [← mul_assoc,mul_comm (1+_) V,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ g.vp.le
  have ha : 0 ≤ A m δ ∧ A m δ ≤ w m δ := by
    unfold A
    constructor <;> nlinarith [g.pos]
  nlinarith only [ha.2,mul_nonneg ha.1 (show 0 ≤ ((t.1:ℝ)+2)*w m δ by positivity)]

theorem bin_ok (g : Env m K Z N D X V d δ u) {t : ℕ × ℕ} {i : ℕ} (ht : valid b m i t)
    {p : ℕ} (hp : p ∈ band Z (A m δ) (P m t V δ)) : bin b V δ p = i := by
  obtain ⟨hw,he,hs,_⟩ := dims g
  obtain ⟨hl,hr⟩ := pointP g ht hp
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by have := g.mp; omega)
  have hd : 0 < δ := he ▸ mul_pos hm hw
  have hv := g.vp
  have hn : (t.1:ℝ)+4 ≤ m := by exact_mod_cast ht.2.1
  have hn2 : ((t.1:ℝ)+2)*w m δ ≤ δ := by nlinarith
  have hn3 : ((t.1:ℝ)+3)*w m δ ≤ δ := by nlinarith
  have hpp : 0 < (p:ℝ) := by nlinarith [mul_pos hv (show 0 < 1-((t.1:ℝ)+2)*w m δ by linarith)]
  have hlow : (t.1:ℝ)*w m δ ≤ log (V/p) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hpp hv)
    rw [Real.log_div hpp.ne' hv.ne'] at h
    rw [Real.log_div hv.ne' hpp.ne']
    linarith [(div_lt_iff₀ hv).mpr (show (p:ℝ) < (1-((t.1:ℝ)+1)*w m δ)*V by
      rw [mul_comm]; exact hr)]
  have hhigh : log (V/p) ≤ ((t.1:ℝ)+3)*w m δ := by
    apply (Real.log_le_sub_one_of_pos (div_pos hv hpp)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hpp]
    have hmul : ((t.1:ℝ)+2)*w m δ * (((t.1:ℝ)+3)*w m δ) ≤ w m δ := by
      apply (mul_le_mul hn2 hn3 (by positivity) hd.le).trans
      nlinarith only [he, mul_le_mul_of_nonneg_right g.tinyD hw.le,
        congrArg (fun x => x * δ) he, hw]
    nlinarith only [mul_le_mul_of_nonneg_left hmul hv.le,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ ((t.1:ℝ)+3)*w m δ + 1 by positivity)]
  have h₁ : (t.1:ℝ)/m ≤ log (V/p)/δ := by
    rw [div_le_div_iff₀ hm hd]
    nlinarith only [mul_le_mul_of_nonneg_right hlow hm.le,congrArg (fun x => (t.1:ℝ)*x) he]
  have h₂ : log (V/p)/δ ≤ ((t.1:ℝ)+3)/m := by
    rw [div_le_div_iff₀ hd hm]
    nlinarith only [mul_le_mul_of_nonneg_right hhigh hm.le,congrArg (fun x => ((t.1:ℝ)+3)*x) he]
  apply Nat.floor_eq_iff (by positivity : 0 ≤ (b:ℝ)*(log (V/p)/δ)^2) |>.mpr
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2)
      (Nat.cast_nonneg b))
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast ht.2.2.2.1
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (le_trans (by positivity) h₁) h₂ 2) (Nat.cast_nonneg b)) ?_
    rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    exact_mod_cast ht.2.2.2.2

theorem sepP (g : Env m K Z N D X V d δ u) {t : ℕ × ℕ} {i : ℕ} (ht : valid b m i t) {s : ℕ × ℕ} {k : ℕ}
    (hs : valid b m k s) {p : ℕ} (hp : p ∈ band Z (A m δ) (P m t V δ))
    (hq : p ∈ band Z (A m δ) (P m s V δ)) : t.1 = s.1 := by
  obtain ⟨htl,htr⟩ := pointP g ht hp
  obtain ⟨hsl,hsr⟩ := pointP g hs hq
  have h₁ : (s.1:ℝ)+1 < (t.1:ℝ)+2 := by
    apply lt_of_mul_lt_mul_right _ (dims g).1.le
    linarith only [lt_of_mul_lt_mul_left (htl.trans_lt hsr) g.vp.le]
  have h₂ : (t.1:ℝ)+1 < (s.1:ℝ)+2 := by
    apply lt_of_mul_lt_mul_right _ (dims g).1.le
    linarith only [lt_of_mul_lt_mul_left (hsl.trans_lt htr) g.vp.le]
  have : s.1 < t.1+1 := by exact_mod_cast (show (s.1:ℝ) < t.1+1 by linarith)
  have : t.1 < s.1+1 := by exact_mod_cast (show (t.1:ℝ) < s.1+1 by linarith)
  omega

private theorem qsep (g : Env m K Z N D X V d δ u) {t : ℕ × ℕ} {i : ℕ} (ht : valid b m i t) {s : ℕ × ℕ}
    {z v : ℝ} (hz : z = 0 ∨ z = 1/2) (hv : v = 0 ∨ v = 1/2)
    {p : ℕ} (hp : p ∈ band Z (B m δ) (Q m t d δ z))
    (hq : p ∈ band Z (B m δ) (Q m s d δ v)) : s.2 ≤ t.2 ∧ (t.2 = s.2 → v ≤ z) := by
  have hh := lt_of_le_of_lt (mem_filter.mp hq).2.2.1
    ((mem_filter.mp hp).2.2.2.trans_le (qend g ht hz))
  unfold Q at hh
  have hd : 0 < d := by linarith [g.gap,g.vp]
  have hi := lt_of_mul_lt_mul_right (lt_of_add_lt_add_left
    (lt_of_mul_lt_mul_left hh hd.le)) (dims g).1.le
  constructor
  · by_contra! hn
    have hle : (t.2:ℝ)+1 ≤ s.2 := by exact_mod_cast hn
    rcases hz with rfl | rfl <;> rcases hv with rfl | rfl <;> linarith
  · intro eq
    rw [eq] at hi
    rcases hz with rfl | rfl <;> rcases hv with rfl | rfl <;> linarith

theorem sepQ (g : Env m K Z N D X V d δ u) {t : ℕ × ℕ} {i : ℕ} (ht : valid b m i t) {s : ℕ × ℕ} {k : ℕ}
    (hs : valid b m k s)
    {z v : ℝ} (hz : z = 0 ∨ z = 1/2) (hv : v = 0 ∨ v = 1/2)
    {p : ℕ} (hp : p ∈ band Z (B m δ) (Q m t d δ z))
    (hq : p ∈ band Z (B m δ) (Q m s d δ v)) : t.2 = s.2 ∧ z = v := by
  obtain ⟨h₁,h₂⟩ := qsep g ht hz hv hp hq
  obtain ⟨h₃,h₄⟩ := qsep g hs hv hz hq hp
  have e := le_antisymm h₃ h₁
  exact ⟨e,le_antisymm (h₄ e.symm) (h₂ e)⟩

end Spill
