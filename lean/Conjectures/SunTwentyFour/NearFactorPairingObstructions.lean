import Mathlib
import Conjectures.Goldbach.DivisorCountSubpower
import Conjectures.SunTwentyFour.DefiniteBinaryDivisorBound

/-!
Counting nearby factorizations by a gcd coordinate and by traces.
-/
noncomputable section
namespace SunFactors
open Finset Real

section Counting
variable {α β : Type} {T : Finset α} {I : Finset β} {R : ℝ}

/-- Decompose a count without requiring an explicit description of each fibre. -/
lemma split_count [DecidableEq β] (f : α → β) (b : β → ℝ)
    (hm : ∀ x ∈ T, f x ∈ I)
    (hf : ∀ j ∈ I, ((T.filter (fun x => f x = j)).card : ℝ) ≤ b j) :
    (T.card : ℝ) ≤ ∑ j ∈ I, b j := by
  have e := card_eq_sum_card_fiberwise (s := T) (t := I) (f := f) hm
  rw [e, Nat.cast_sum]
  exact sum_le_sum hf

lemma linear_count (f : α → ℕ) (hR : 0 ≤ R)
    (hb : ∀ x ∈ T, 0 < f x ∧ (f x : ℝ) ≤ R)
    (hi : Set.InjOn f T) : (T.card : ℝ) ≤ R := by
  have h : T.card ≤ (Icc 1 ⌊R⌋₊).card :=
    card_le_card_of_injOn f (fun x hx => mem_Icc.mpr ⟨(hb x hx).1,
      Nat.le_floor (hb x hx).2⟩) hi
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hR)

lemma log_half : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]

lemma reciprocal (N : ℕ) : ∑ j ∈ Icc 1 N, (j:ℝ)⁻¹ = (harmonic N : ℝ) := by
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

lemma harmonic_bound {N Y : ℕ} (hn : 1 ≤ N) (hy : N ≤ Y) :
    ∑ j ∈ Icc 1 N, (j:ℝ)⁻¹ ≤ 2*log (2*(Y:ℝ)) := by
  rw [reciprocal]
  apply (harmonic_le_one_add_log N).trans
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hY : (N:ℝ) ≤ Y := by exact_mod_cast hy
  rw [Real.log_mul (by norm_num) (by linarith)]
  linarith [Real.log_nonneg hN,Real.log_le_log (by linarith : (0:ℝ)<N) hY, log_half]

lemma sum_within {T : Finset α} (f : α → ℕ) (b : ℝ) (hR : 0 ≤ R)
    (hb : 0 ≤ b) (hm : ∀ x ∈ T, 0 < f x ∧ (f x : ℝ) ≤ R)
    (hf : ∀ j : ℕ, 0 < j → ((T.filter (fun x => f x = j)).card : ℝ) ≤ b) :
    (T.card : ℝ) ≤ R * b := by
  have h := split_count (T := T) (I := Icc 1 ⌊R⌋₊) f (fun _ => b)
    (fun x hx => mem_Icc.mpr ⟨(hm x hx).1,Nat.le_floor (hm x hx).2⟩)
    (fun j hj => hf j (mem_Icc.mp hj).1)
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.floor_le hR) hb)
end Counting


abbrev Triple := ℕ × ℕ × ℕ

section Short
variable {C Y H g : ℕ}

def Short (C Y H : ℕ) (x : Triple) : Prop :=
  0 < x.1 ∧ x.1 ≤ C*Y^2 ∧ Y ≤ x.2.1 ∧ x.2.1 ≤ 2*Y ∧ x.2.1 < x.2.2 ∧
  x.2.2 - x.2.1 ≤ H ∧ x.2.1 ∣ x.1 ∧ x.2.2 ∣ x.1

def common (x : Triple) := x.2.1.gcd x.2.2

def encode (g : ℕ) (x : Triple) : Triple :=
  (x.2.1/g,(x.2.2-x.2.1)/g,x.1/(x.2.1.lcm x.2.2))

def decode (g : ℕ) (x : Triple) : Triple :=
  let d := g*x.1
  let e := d+g*x.2.1
  (d.lcm e*x.2.2,d,e)

lemma recover_short {x : Triple} (h : Short C Y H x) (he : common x = g) :
    decode g (encode g x) = x := by
  rcases x with ⟨m,d,e⟩
  change d.gcd e = g at he
  subst g
  obtain ⟨_,_,_,_,hd,_,hm,hn⟩ := h
  have hd' : d < e := hd
  have hm' : d.lcm e ∣ m := Nat.lcm_dvd hm hn
  have hu := Nat.dvd_sub (Nat.gcd_dvd_right d e) (Nat.gcd_dvd_left d e)
  simp only [decode,encode,Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),Nat.mul_div_cancel' hu,
    Nat.add_sub_of_le hd'.le,Nat.mul_div_cancel' hm']

lemma short_box {m d e : ℕ} (hY : 0 < Y) (h : Short C Y H (m,d,e))
    (he : common (m,d,e) = g) :
    encode g (m,d,e) ∈ Icc 1 (2*Y/g) ×ˢ (Icc 1 (H/g) ×ˢ Icc 1 (C*g)) := by
  change d.gcd e = g at he
  rcases h with ⟨hm,hM,hd,hd',he',hh,hdm,hem⟩
  have hd0 : 0 < d := hY.trans_le hd
  have hd1 : d < e := he'
  have hg : 0 < g := he ▸ Nat.gcd_pos_of_pos_left e hd0
  have hg₁ : g ∣ d := he ▸ Nat.gcd_dvd_left d e
  have hg₂ : g ∣ e-d := he ▸ Nat.dvd_sub (Nat.gcd_dvd_right d e) (Nat.gcd_dvd_left d e)
  have hdv : d.lcm e ∣ m := Nat.lcm_dvd hdm hem
  have hl := Nat.lcm_pos hd0 (hd0.trans hd1)
  have hL : g * d.lcm e = d*e := he ▸ Nat.gcd_mul_lcm d e
  refine mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd0 hg₁) hg,
    Nat.div_le_div_right hd'⟩,mem_product.mpr ⟨mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hd1) hg₂) hg,Nat.div_le_div_right hh⟩,
    mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm hdv) hl,?_⟩⟩⟩
  change m / d.lcm e ≤ C*g
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hg hl)
  calc
    _ = g*m := by rw [mul_assoc, Nat.mul_div_cancel' hdv]
    _ ≤ g*(C*Y^2) := Nat.mul_le_mul_left _ hM
    _ = Y*Y*(C*g) := by ring
    _ ≤ (g * d.lcm e)*(C*g) := by
      rw [hL]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hd (le_trans hd hd1.le))

lemma short_fibre {T : Finset Triple} (hg : 0 < g) (hy : 0 < Y)
    (h : ∀ x ∈ T, Short C Y H x ∧ common x = g) :
    (T.card:ℝ) ≤ 2*(C:ℝ)*Y*H*(g:ℝ)⁻¹ := by
  have hcard : T.card ≤ (Icc 1 (2*Y/g) ×ˢ (Icc 1 (H/g) ×ˢ Icc 1 (C*g))).card := by
    apply card_le_card_of_injOn (encode g)
    · intro x hx
      exact short_box hy (h x hx).1 (h x hx).2
    · intro x hx z hz he
      exact (recover_short (h x hx).1 (h x hx).2).symm.trans
        ((congrArg (decode g) he).trans (recover_short (h z hz).1 (h z hz).2))
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel] at hcard
  apply le_trans (Nat.cast_le.mpr hcard)
  rw [Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ ((↑(2*Y:ℕ) : ℝ)/g)*(H/(g:ℝ)*(↑(C*g):ℝ)) :=
      mul_le_mul Nat.cast_div_le (mul_le_mul_of_nonneg_right Nat.cast_div_le
        (by positivity)) (by positivity) (by positivity)
    _ = _ := by push_cast; field_simp

lemma short_count {T : Finset Triple} (hy : 0 < Y) (hh : 1 ≤ H) (hH : H ≤ Y)
    (h : ∀ x ∈ T, Short C Y H x) :
    (T.card:ℝ) ≤ 4*(C:ℝ)*Y*H*log (2*(Y:ℝ)) := by
  have hm (x) (hx : x ∈ T) : common x ∈ Icc 1 H := by
    obtain ⟨_,_,hd,_,he,hgap,_⟩ := h x hx
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (hy.trans_le hd),
      (Nat.le_of_dvd (Nat.sub_pos_of_lt he)
        (Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..))).trans hgap⟩
  have ha := split_count common (fun g => 2*(C:ℝ)*Y*H*(g:ℝ)⁻¹) hm
    (fun _ hg => short_fibre (mem_Icc.mp hg).1 hy fun x hx =>
      ⟨h x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  rw [← Finset.mul_sum] at ha
  exact ha.trans ((mul_le_mul_of_nonneg_left (harmonic_bound hh hH)
    (by positivity)).trans (by apply le_of_eq; ring))
end Short


/-- The two factorizations of m. Keep signs in the trace coordinates. -/
structure Frame (U V : ℕ) where
  m : ℕ
  d : ℕ
  q : ℕ
  e : ℕ
  r : ℕ

namespace Frame
variable {U V : ℕ}
def s (f : Frame U V) : ℤ := V * (f.d:ℤ) + U * (f.q:ℤ)
def t (f : Frame U V) : ℤ := V * (f.e:ℤ) + U * (f.r:ℤ)
def D (f : Frame U V) : ℤ := V * (f.d:ℤ) - U * (f.q:ℤ)
def E (f : Frame U V) : ℤ := V * (f.e:ℤ) - U * (f.r:ℤ)
def k (f : Frame U V) : ℤ := (f.t-f.s)/2
def l (f : Frame U V) : ℤ := (f.E-f.D)/2
def b (f : Frame U V) : ℤ := (f.E+f.D)/2

structure Good (f : Frame U V) : Prop where
  hu : 0 < U
  hv : 0 < V
  odd : Odd f.m
  dq : f.m = f.d * f.q
  er : f.m = f.e * f.r
  raising : f.s < f.t

variable {f g : Frame U V}

lemma Good.half (h : f.Good) :
    2*f.k = f.t-f.s ∧ 2*f.l = f.E-f.D ∧ 2*f.b = f.E+f.D := by
  have h₁ := Nat.odd_mul.mp (h.dq ▸ h.odd : Odd (f.d*f.q))
  have h₂ := Nat.odd_mul.mp (h.er ▸ h.odd : Odd (f.e*f.r))
  obtain ⟨⟨d,hd⟩,⟨q,hq⟩⟩ := h₁
  obtain ⟨⟨e,he⟩,⟨r,hr⟩⟩ := h₂
  unfold k l b t s E D
  rw [hd,hq,he,hr]
  push_cast
  refine ⟨Int.two_mul_ediv_two_of_even ⟨V*((e:ℤ)-d)+U*((r:ℤ)-q),?_⟩,
    Int.two_mul_ediv_two_of_even ⟨V*((e:ℤ)-d)-U*((r:ℤ)-q),?_⟩,
    Int.two_mul_ediv_two_of_even ⟨V*((e:ℤ)+d+1)-U*((r:ℤ)+q+1),?_⟩⟩ <;> ring

lemma Good.pos (h : f.Good) : 0 < f.k := by
  have := h.half.1
  have := h.raising
  omega

lemma Good.form (h : f.Good) :
    f.s^2-f.D^2 = 4*(U:ℤ)*V*f.m ∧ f.t^2-f.E^2 = 4*(U:ℤ)*V*f.m := by
  constructor
  · rw [h.dq]; unfold s D; push_cast; ring
  · rw [h.er]; unfold t E; push_cast; ring

lemma Good.diff (h : f.Good) : f.b - f.l = f.D ∧ f.b + f.l = f.E := by
  obtain ⟨_,hl,hb⟩ := h.half
  omega

lemma Good.product (h : f.Good) : f.l*f.b = f.k*(f.s+f.k) := by
  have e := h.form.2.trans h.form.1.symm
  rw [show f.t=f.s+2*f.k by linarith [h.half.1],← h.diff.1,← h.diff.2] at e
  linarith only [e]

lemma Good.det (h : f.Good) :
    4*(U:ℤ)*V*f.k^2*f.m = (f.l^2-f.k^2)*(f.b^2-f.k^2) := by
  calc
    _ = f.k^2*(f.s^2-f.D^2) := by rw [h.form.1];ring
    _ = (f.l*f.b-f.k^2)^2 - f.k^2*(f.b-f.l)^2 := by rw [h.diff.1,h.product];ring
    _ = _ := by ring

lemma Good.spacing (h : f.Good) : f.k < |f.l| ∧ f.k < |f.b| := by
  have hm := h.odd.pos
  have hu := h.hu
  have hv := h.hv
  have hk := h.pos
  have hdet := h.det ▸ (by positivity : 0 < 4*(U:ℤ)*V*f.k^2*f.m)
  rcases mul_pos_iff.mp hdet with ⟨a,b⟩|⟨a,b⟩
  · simpa only [abs_of_pos hk] using
      And.intro (sq_lt_sq.mp (sub_pos.mp a)) (sq_lt_sq.mp (sub_pos.mp b))
  · have hs : 0 ≤ f.s := by unfold s; positivity
    nlinarith only [a,b,h.product,mul_nonneg hk.le hs,sq_nonneg (f.b-f.l)]


lemma Good.left_step (h : f.Good) : (V:ℤ)*(f.e-(f.d:ℤ)) = f.k+f.l := by
  obtain ⟨h₁,h₂,_⟩ := h.half
  unfold t s at h₁
  unfold E D at h₂
  linarith only [h₁,h₂]

lemma Good.recover (h : f.Good) (hg : g.Good)
    (hk : f.k = g.k) (hl : f.l = g.l) (hb : f.b = g.b) :
    f.m = g.m ∧ f.d = g.d ∧ f.e = g.e := by
  have hse : f.s = g.s := by
    have e := h.product
    rw [hk,hl,hb,hg.product] at e
    exact add_right_cancel (mul_left_cancel₀ hg.pos.ne' e.symm)
  have hte : f.t = g.t := by linarith only [h.half.1,hg.half.1,hse,hk]
  have hde : f.D = g.D := by rw [← h.diff.1,← hg.diff.1,hb,hl]
  have hee : f.E = g.E := by rw [← h.diff.2,← hg.diff.2,hb,hl]
  unfold s at hse
  unfold t at hte
  unfold D at hde
  unfold E at hee
  have hv : (V:ℤ) ≠ 0 := by exact_mod_cast h.hv.ne'
  have hu : (U:ℤ) ≠ 0 := by exact_mod_cast h.hu.ne'
  have dd : f.d = g.d := Int.ofNat_inj.mp (mul_left_cancel₀ hv (by linarith only [hse,hde]))
  have qq : f.q = g.q := Int.ofNat_inj.mp (mul_left_cancel₀ hu (by linarith only [hse,hde]))
  have ee : f.e = g.e := Int.ofNat_inj.mp (mul_left_cancel₀ hv (by linarith only [hte,hee]))
  exact ⟨by rw [h.dq,hg.dq,dd,qq],dd,ee⟩

lemma Good.norm (h : f.Good) {N a y j : ℕ} (he : 2^j*f.m+a^4+y^2=N)
    (hU : U=2) (hV : V=1) :
    0 < 8*f.k^2*(2^j:ℤ)*(f.l^2-f.k^2) ∧
    (8*f.k^2*(y:ℤ))^2 + (8*f.k^2*(2^j:ℤ)*(f.l^2-f.k^2))*f.b^2 =
      8*f.k^2*(8*f.k^2*((N:ℤ)-(a:ℤ)^4)+(2^j:ℤ)*(f.l^2-f.k^2)*f.k^2) := by
  have hk := h.pos
  have ha : 0 < f.l^2-f.k^2 := sub_pos.mpr (sq_lt_sq.mpr (by
    rw [abs_of_pos hk]
    exact h.spacing.1))
  refine ⟨by positivity,?_⟩
  subst U V
  have det := h.det
  norm_num at det
  rw [← he]
  push_cast
  linear_combination -8 * f.k^2 * (2:ℤ)^j * det

end Frame


section Wedge
variable {α : Type} {T : Finset α} {M R W : ℝ}

/-- The harmonic tail starts at a real threshold. The lower and upper
roundings cost at most one in total. -/
lemma tail_bound (hR : 1 ≤ R) (hW : 1 ≤ W) :
    ∑ j ∈ Ioc ⌊R⌋₊ ⌊W*R⌋₊, (j:ℝ)⁻¹ ≤ 1+log W := by
  have hr : 0 < R := by linarith
  have hw : 0 < W := by linarith
  have h := le_mul_of_one_le_left hr.le hW
  have hl := Nat.floor_mono h
  have u : Icc 1 ⌊R⌋₊ ∪ Ioc ⌊R⌋₊ ⌊W*R⌋₊ = Icc 1 ⌊W*R⌋₊ := by
    ext
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have dis : Disjoint (Icc 1 ⌊R⌋₊) (Ioc ⌊R⌋₊ ⌊W*R⌋₊) := by
    simp only [Finset.disjoint_left,mem_Icc,mem_Ioc]
    omega
  have total := reciprocal ⌊W*R⌋₊
  rw [← u,sum_union dis,reciprocal] at total
  have hi := harmonic_floor_le_one_add_log (W*R) (hR.trans h)
  rw [log_mul hw.ne' hr.ne'] at hi
  linarith [log_le_harmonic_floor R hr.le]

lemma wedge_sum (hR : 1 ≤ R) (hW : 1 ≤ W) :
    ∑ j ∈ Icc 1 ⌊W*R⌋₊, min (j:ℝ) R * (j:ℝ)⁻¹ ≤ R*(2+log W) := by
  have hr : 0 ≤ R := by linarith
  have hl := Nat.floor_mono (le_mul_of_one_le_left hr hW)
  have u : Icc 1 ⌊R⌋₊ ∪ Ioc ⌊R⌋₊ ⌊W*R⌋₊ = Icc 1 ⌊W*R⌋₊ := by
    ext
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have dis : Disjoint (Icc 1 ⌊R⌋₊) (Ioc ⌊R⌋₊ ⌊W*R⌋₊) := by
    simp only [Finset.disjoint_left,mem_Icc,mem_Ioc]
    omega
  rw [← u,sum_union dis,show R*(2+log W)=R+R*(1+log W) by ring]
  apply add_le_add
  · refine le_trans (b := ∑ _ ∈ Icc 1 ⌊R⌋₊, (1:ℝ)) (sum_le_sum ?_) ?_
    · intro j hj
      have hj' : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
      rw [← div_eq_mul_inv,div_le_one hj']
      exact min_le_left .. 
    · simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
        using Nat.floor_le hr
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_bound hR hW) hr)
    rw [Finset.mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)

structure Wedge where
  a : ℕ
  r : ℕ
  t : ℕ
  sign : Bool

structure Wedge.Fits (R W M : ℝ) (x : Wedge) : Prop where
  ha : 0 < x.a
  ht : 0 < x.t
  har : x.a ≤ x.r
  haR : (x.a:ℝ) ≤ R
  hrW : (x.r:ℝ) ≤ W * R
  htM : (x.r:ℝ)*x.t ≤ M

lemma wedge_fibre {j : ℕ} (hj : 0 < j) (f : α → Wedge)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hf : Set.InjOn f T)
    (hb : ∀ x ∈ T, (f x).Fits R W M ∧ (f x).r = j) :
    (T.card : ℝ) ≤ 2*M*(min (j:ℝ) R * (j:ℝ)⁻¹) := by
  let enc := fun x => ((f x).a,(f x).t,(f x).sign)
  have h : T.card ≤ ((Icc 1 ⌊min (j:ℝ) R⌋₊) ×ˢ
      ((Icc 1 ⌊M/j⌋₊) ×ˢ (univ : Finset Bool))).card := by
    apply card_le_card_of_injOn enc
    · intro x hx
      obtain ⟨g,e⟩ := hb x hx
      refine mem_product.mpr ⟨mem_Icc.mpr ⟨g.ha,Nat.le_floor (le_min ?_ g.haR)⟩,
        mem_product.mpr ⟨mem_Icc.mpr ⟨g.ht,Nat.le_floor ?_⟩,mem_univ _⟩⟩
      · rw [← e]; exact_mod_cast g.har
      · rw [le_div_iff₀ (by positivity : (0:ℝ)<j),mul_comm,← e]; exact g.htM
    · intro x hx y hy he
      apply hf hx hy
      have ee := (hb x hx).2.trans (hb y hy).2.symm
      simp only [enc,Prod.mk.injEq] at he
      exact Wedge.mk.injEq .. |>.mpr ⟨he.1,ee,he.2.1,he.2.2⟩
  simp only [card_product,card_univ,Fintype.card_bool,Nat.card_Icc,Nat.add_sub_cancel] at h
  have hh : (T.card:ℝ) ≤ ⌊min (j:ℝ) R⌋₊ * ((⌊M/j⌋₊:ℝ)*2) := by exact_mod_cast h
  refine hh.trans ((mul_le_mul (Nat.floor_le (le_min (Nat.cast_nonneg j) hR))
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ M/j)) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by positivity)).trans ?_)
  apply le_of_eq; ring

lemma wedge_count (f : α → Wedge) (hM : 0 ≤ M) (hR : 1 ≤ R) (hW : 1 ≤ W)
    (hf : Set.InjOn f T) (hb : ∀ x ∈ T, (f x).Fits R W M) :
    (T.card:ℝ) ≤ 2*M*(R*(2+log W)) := by
  have h := split_count (T := T) (I := Icc 1 ⌊W*R⌋₊) (fun x => (f x).r)
    (fun j => 2*M*(min (j:ℝ) R * (j:ℝ)⁻¹))
    (fun x hx => mem_Icc.mpr ⟨(hb x hx).ha.trans_le (hb x hx).har,
      Nat.le_floor (hb x hx).hrW⟩)
    (fun _ hj => wedge_fibre (mem_Icc.mp hj).1 f hM (by linarith)
      (hf.mono (filter_subset ..)) fun x hx =>
        ⟨hb x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  rw [← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (wedge_sum hR hW) (by positivity))
end Wedge


namespace Frame
variable {U V : ℕ}
def stride (f : Frame U V) := f.k.natAbs
def left (f : Frame U V) := f.l.natAbs
def right (f : Frame U V) := f.b.natAbs
def mass (f : Frame U V) := (f.s+f.k).natAbs
def divisor (f : Frame U V) := Nat.gcd f.stride f.left

/-- Divide out the common factor of k and |l|. The remaining numerator
and denominator are coprime, so the denominator divides |b|. -/
def encode (f : Frame U V) : Wedge :=
  ⟨f.stride / f.divisor, f.left / f.divisor,
    f.right / (f.stride / f.divisor),decide (0 < f.l)⟩

variable {f g : Frame U V}

lemma Good.casts (h : f.Good) :
    (f.stride:ℤ) = f.k ∧ (f.mass:ℤ) = f.s + f.k := by
  have hs : 0 ≤ f.s := by unfold s;positivity
  exact ⟨Int.natAbs_of_nonneg h.pos.le,Int.natAbs_of_nonneg (add_nonneg hs h.pos.le)⟩

lemma Good.near (h : f.Good) :
    0 < f.stride ∧ f.stride < f.left ∧ f.stride < f.right := by
  have hs : (0:ℤ) < f.stride ∧ (f.stride:ℤ) < f.left ∧ (f.stride:ℤ) < f.right := by
    rw [h.casts.1,left,right,Int.natCast_natAbs,Int.natCast_natAbs]
    exact ⟨h.pos,h.spacing⟩
  exact_mod_cast hs

lemma Good.absprod (h : f.Good) : f.left*f.right = f.stride*f.mass := by
  simpa only [left,right,stride,mass,Int.natAbs_mul] using congrArg Int.natAbs h.product

lemma Good.gpos (h : f.Good) : 0 < f.divisor := Nat.gcd_pos_of_pos_left _ h.near.1
lemma Good.gle (h : f.Good) : f.divisor ≤ f.stride :=
  Nat.le_of_dvd h.near.1 (Nat.gcd_dvd_left ..)
lemma Good.apos (h : f.Good) : 0 < f.encode.a := Nat.div_pos h.gle h.gpos
lemma scale₁ (f : Frame U V) : f.divisor*f.encode.a = f.stride :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
lemma scale₂ (f : Frame U V) : f.divisor*f.encode.r = f.left :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)

lemma Good.ar (h : f.Good) : f.encode.a < f.encode.r := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le f.divisor)
  rw [scale₁,scale₂]
  exact h.near.2.1

lemma Good.reduced (h : f.Good) : f.encode.r*f.right = f.encode.a*f.mass := by
  apply Nat.eq_of_mul_eq_mul_left h.gpos
  rw [← mul_assoc,← mul_assoc,scale₁,scale₂,h.absprod]

lemma Good.scale₃ (h : f.Good) : f.encode.a*f.encode.t = f.right := by
  have cp : Nat.Coprime f.encode.a f.encode.r := Nat.coprime_div_gcd_div_gcd h.gpos
  exact Nat.mul_div_cancel' (cp.dvd_of_dvd_mul_left (h.reduced.symm ▸ dvd_mul_right _ f.mass))

lemma Good.small (h : f.Good) : f.encode.r*f.encode.t = f.mass := by
  apply Nat.eq_of_mul_eq_mul_left h.apos
  rw [mul_left_comm,h.scale₃,h.reduced]

lemma Good.tpos (h : f.Good) : 0 < f.encode.t :=
  Nat.pos_of_mul_pos_left (h.scale₃.symm ▸ h.near.1.trans h.near.2.2)

lemma Good.signed (h : f.Good) (hg : g.Good)
    (hk : f.stride = g.stride) (hl : f.left = g.left) (hb : f.right = g.right)
    (hs : decide (0 < f.l) = decide (0 < g.l)) :
    f.m = g.m ∧ f.d = g.d ∧ f.e = g.e := by
  have hke : f.k = g.k := by rw [← h.casts.1,← hg.casts.1,hk]
  have hle : f.l = g.l := by
    have hh : 0 < f.l ↔ 0 < g.l := by simpa using congrArg (· = true) hs
    rcases Int.natAbs_eq_natAbs_iff.mp hl with hh'|hh'
    · exact hh'
    · omega
  refine h.recover hg hke hle ?_
  have hp (z : Frame U V) (hz : z.Good) : 0 < z.l*z.b := by
    have hs' : 0 ≤ z.s := by unfold s;positivity
    rw [hz.product]
    exact mul_pos hz.pos (by linarith [hz.pos])
  rcases Int.natAbs_eq_natAbs_iff.mp hb with hh|hh
  · exact hh
  · have p := hp f h
    rw [hle,hh,mul_neg] at p
    linarith [hp g hg]

lemma Good.decode (h : f.Good) (hg : g.Good)
    (he : f.divisor = g.divisor) (hc : f.encode = g.encode) :
    f.m = g.m ∧ f.d = g.d ∧ f.e = g.e := by
  exact h.signed hg (by rw [← scale₁,← scale₁ g,hc,he])
    (by rw [← scale₂,← scale₂ g,hc,he]) (by rw [← h.scale₃,← hg.scale₃,hc])
    (congrArg Wedge.sign hc)
end Frame


namespace Frame
variable {U V P K C : ℕ} {f : Frame U V}

structure Cap (C P K : ℕ) (f : Frame U V) extends f.Good where
  ke : f.k ≤ (K:ℤ)
  same : |f.E-f.D| ≤ |f.E+f.D|
  eB : f.e ≤ C*P^2
  rB : f.r ≤ C*P^2

def height (U V C : ℕ) : ℝ := ((V:ℝ)+U)*C

lemma Cap.mass_le (h : f.Cap C P K) :
    (f.mass:ℝ) ≤ height U V C * (P:ℝ)^2 := by
  have ht : (f.mass:ℤ) ≤ f.t := by
    rw [h.casts.2]
    linarith only [h.pos,h.half.1]
  have h₁ := Nat.mul_le_mul_left V h.eB
  have h₂ := Nat.mul_le_mul_left U h.rB
  have h₃ : f.mass ≤ V*f.e+U*f.r := by
    unfold t at ht
    exact_mod_cast ht
  have h₄ := h₃.trans (add_le_add h₁ h₂)
  have h₅ : (f.mass:ℝ) ≤ (V:ℝ)*(C*P^2)+U*(C*P^2) := by exact_mod_cast h₄
  unfold height
  linarith only [h₅]

lemma Cap.ord (h : f.Cap C P K) : f.left ≤ f.right := by
  have e := h.same
  rw [← h.half.2.1,← h.half.2.2,abs_mul,abs_mul] at e
  have h' : |f.l| ≤ |f.b| := le_of_mul_le_mul_left e (by norm_num)
  exact Int.ofNat_le.mp (by rw [left,right,Int.natCast_natAbs,Int.natCast_natAbs];exact h')

lemma Cap.kle (h : f.Cap C P K) : f.stride ≤ K :=
  Int.ofNat_le.mp (h.casts.1.le.trans h.ke)

lemma height_one (hV : 1 ≤ V) (hC : 1 ≤ C) : 1 ≤ height U V C := by
  unfold height
  have : (1:ℝ) ≤ V := by exact_mod_cast hV
  exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) U])
    (by exact_mod_cast hC)

lemma Cap.left_sq (h : f.Cap C P K) :
    (f.left:ℝ)^2 ≤ (K:ℝ)*(height U V C * (P:ℝ)^2) := by
  have le : f.left^2 ≤ K*f.mass := calc
    _ ≤ f.left*f.right := by rw [sq];exact Nat.mul_le_mul_left _ h.ord
    _ = _ := h.absprod
    _ ≤ _ := Nat.mul_le_mul_right _ h.kle
  exact le_trans (by exact_mod_cast le : (f.left:ℝ)^2 ≤ (K:ℝ)*f.mass)
    (mul_le_mul_of_nonneg_left h.mass_le (by positivity))

def width (C P K : ℕ) : ℝ := 2+(C:ℝ)*P/√(K:ℝ)

lemma width_one : 1 ≤ width C P K := by
  unfold width
  exact one_le_two.trans (le_add_of_nonneg_right (by positivity))

lemma Cap.left_le (h : f.Cap C P K) (hC : 1 ≤ C) (hK : 1 ≤ K) :
    (f.left:ℝ) ≤ height U V C * width C P K * K := by
  have ho : 1 ≤ height U V C := height_one h.hv hC
  have hz : 0 ≤ height U V C := by linarith
  have hl : (f.left:ℝ) ≤ height U V C * P * √(K:ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    refine h.left_sq.trans ?_
    rw [mul_comm (K:ℝ)]
    gcongr
    exact le_self_pow₀ ho (by norm_num)
  have hw : (P:ℝ)/√(K:ℝ) ≤ width C P K := by
    unfold width
    have hc : (1:ℝ) ≤ C := by exact_mod_cast hC
    exact le_trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) hc) (by positivity))
      (le_add_of_nonneg_left (by norm_num))
  refine hl.trans ?_
  calc
    _ = height U V C * ((P:ℝ)/√(K:ℝ)) * K := by
      have hks : 0 < √(K:ℝ) := by positivity
      field_simp
      rw [Real.sq_sqrt (by positivity)]
    _ ≤ _ := by gcongr

lemma Cap.fits (h : f.Cap C P K) (hC : 1 ≤ C) (hK : 1 ≤ K) :
    f.encode.Fits ((K:ℝ)/f.divisor) (height U V C * width C P K)
      (height U V C * (P:ℝ)^2) := by
  have hp : (0:ℝ) < f.divisor := by exact_mod_cast h.gpos
  refine ⟨h.apos,h.tpos,h.ar.le,?_,?_,?_⟩
  · rw [le_div_iff₀ hp,mul_comm]
    exact_mod_cast f.scale₁.le.trans h.kle
  · rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm (f.encode.r:ℝ),← Nat.cast_mul,scale₂]
    exact h.left_le hC hK
  · rw [← Nat.cast_mul,h.small]
    exact h.mass_le
end Frame


section Average
open SunFactors.Frame
variable {U V P K C : ℕ}

def frame (U V : ℕ) (x : Triple) : Frame U V :=
  ⟨x.1,x.2.1,x.1/x.2.1,x.2.2,x.1/x.2.2⟩

/-- Count the admissible triples after summing over the removed gcd.
Keeping the small numerator range separate saves one whole logarithm. -/
lemma avg_count {T : Finset Triple} (hV : 1 ≤ V) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ x ∈ T, (frame U V x).Cap C P K) :
    (T.card:ℝ) ≤ 4*height U V C*(2+log (height U V C))*(P:ℝ)^2 *
      ((K:ℝ)*log (2*(K:ℝ))*(1+log (width C P K))) := by
  let Z := height U V C
  let W := width C P K
  have hz : 1 ≤ Z := height_one hV hC
  have hw : 1 ≤ W := width_one
  have hz' : 0 < Z := by linarith
  have hw' : 0 < W := by linarith
  have hp := Real.log_nonneg hz
  have hq := Real.log_nonneg hw
  let b := 2 * (Z*(P:ℝ)^2) * ((K:ℝ)*(2+log (Z*W)))
  let g := fun x => (frame U V x).divisor
  have gm : ∀ x ∈ T, g x ∈ Icc 1 K := fun x hx => mem_Icc.mpr
    ⟨(h x hx).gpos,(h x hx).gle.trans (h x hx).kle⟩
  have hf (j : ℕ) (hj : j ∈ Icc 1 K) :
      ((T.filter (fun x => g x = j)).card : ℝ) ≤ b*(j:ℝ)⁻¹ := by
    have hpj : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
    have hr : 1 ≤ (K:ℝ)/j := (one_le_div hpj).mpr (by exact_mod_cast (mem_Icc.mp hj).2)
    refine le_trans (wedge_count (fun x => (frame U V x).encode)
      (by positivity : 0 ≤ Z*(P:ℝ)^2) hr (one_le_mul_of_one_le_of_one_le hz hw) ?_ ?_) ?_
    · intro x hx y hy he
      obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
      obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
      obtain ⟨hm,hd,he'⟩ := (h x hx₁).decode (h y hy₁).toGood (hx₂.trans hy₂.symm) he
      exact Prod.ext hm (Prod.ext hd he')
    · intro x hx
      obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
      rw [← hx₂]
      exact (h x hx₁).fits hC hK
    · unfold b;apply le_of_eq;ring
  have hc := split_count g (fun j => b*(j:ℝ)⁻¹) gm hf
  rw [← Finset.mul_sum] at hc
  have hl : 0 ≤ log (2*(K:ℝ)) := log_nonneg (by
    have : (1:ℝ) ≤ K := by exact_mod_cast hK
    linarith)
  have hbw := log_nonneg (one_le_mul_of_one_le_of_one_le hz hw)
  have hb : 0 ≤ b := by unfold b;positivity
  refine hc.trans ((mul_le_mul_of_nonneg_left (harmonic_bound hK le_rfl) hb).trans ?_)
  change b * _ ≤ 4*Z*(2+log Z)*(P:ℝ)^2 * ((K:ℝ)*log (2*(K:ℝ))*(1+log W))
  have hlog : 2+log (Z*W) ≤ (2+log Z)*(1+log W) := by
    rw [log_mul hz'.ne' hw'.ne']
    nlinarith only [hq,mul_nonneg hp hq]
  unfold b
  calc
    _ = 4*Z*(P:ℝ)^2*(K:ℝ)*log (2*(K:ℝ))*(2+log (Z*W)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hlog (by positivity)).trans (by apply le_of_eq;ring)
end Average

section Norm
open SunFactors.Frame

/-- The positive definite equation attached to an individual far pair. -/
def coeff (j k L : ℕ) := 8*k^2*2^j*(L^2-k^2)
def target (N a j k L : ℕ) := 8*k^4*(8*(N-a^4)+2^j*(L^2-k^2))

variable {C P K N a y j k L : ℕ} {f : Frame 2 1}
lemma coeff_pos (hk : 0 < k) (hL : k < L) : 0 < coeff j k L := by
  have hl : 0 < L^2-k^2 := Nat.sub_pos_of_lt (by gcongr)
  unfold coeff;positivity

lemma target_pos (ha : a^4 < N) (hk : 0 < k) : 0 < target N a j k L := by
  have hp := Nat.sub_pos_of_lt ha
  unfold target;positivity

lemma as_norm (h : f.Good) (ha : a^4 < N) (he : 2^j*f.m+a^4+y^2=N) :
    (8*f.k^2*(y:ℤ))^2 + (coeff j f.stride f.left:ℤ)*f.b^2 =
      (target N a j f.stride f.left:ℤ) := by
  have hl : f.stride^2 ≤ f.left^2 := Nat.pow_le_pow_left h.near.2.1.le _
  have heq : (f.left:ℤ)^2 = f.l^2 := by rw [left,Int.natCast_natAbs,sq_abs]
  unfold target coeff
  push_cast [Nat.cast_sub ha.le,Nat.cast_sub hl]
  rw [h.casts.1,heq,(h.norm he rfl rfl).2]
  ring

def majorant (C : ℕ) : ℝ := 8*(C:ℝ)^4*(16+4*C*height 2 1 C)

lemma target_bound (h : f.Cap C P K) (hs : K ≤ C*P^2)
    (hj : j ≤ 2) (hn : N ≤ 2*P^4) :
    (target N a j f.stride f.left:ℝ) ≤ majorant C * (P:ℝ)^12 := by
  have hk : (f.stride:ℝ) ≤ (C:ℝ)*P^2 := by exact_mod_cast h.kle.trans hs
  have ht : (K:ℝ) ≤ (C:ℝ)*P^2 := by exact_mod_cast hs
  have hZ : 0 ≤ height 2 1 C := by unfold height;positivity
  have lh : (↑(f.left^2-f.stride^2):ℝ) ≤ (C:ℝ)*P^2*(height 2 1 C * P^2) := by
    refine le_trans (b := (f.left:ℝ)^2) ?_ (h.left_sq.trans ?_)
    · exact_mod_cast Nat.sub_le _ _
    · gcongr
  have nh : (↑(N-a^4):ℝ) ≤ 2*(P:ℝ)^4 := by exact_mod_cast (Nat.sub_le _ _).trans hn
  have jh : (2:ℝ)^j ≤ 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hj
  unfold target
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add]
  calc
    _ ≤ 8*((C:ℝ)*P^2)^4*(8*(2*(P:ℝ)^4)+4*((C:ℝ)*P^2*(height 2 1 C * P^2))) := by
      gcongr
    _ = _ := by unfold majorant;ring

end Norm


/-- A polynomially bounded positive target costs P^ε, uniformly in
the form. There is no bound at all on the varying coefficients. -/
lemma polynomial_conic {A ε : ℝ} {d : ℕ} (hA : 0 < A) (hd : 0 < d) (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (P n : ℕ), 0 < n → (n:ℝ) ≤ A*(P:ℝ)^d →
      ∀ (a b c : ℤ), 0 < 4*a*c-b^2 →
        let R := {z : ℤ × ℤ | a*z.1^2+b*z.1*z.2+c*z.2^2 = (n:ℤ)}
        R.Finite ∧ (R.ncard:ℝ) ≤ M*(P:ℝ)^ε := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  obtain ⟨B,hB,hτ⟩ := Conjectures.Goldbach.DivisorCountSubpower (ε/d) (by positivity)
  refine ⟨6*B*A^(ε/d),by positivity,?_⟩
  intro P n hn hb a b c h R
  obtain ⟨hf,hc⟩ := Conjectures.SunTwentyFour.DefiniteBinaryDivisorBound a b c h n hn
  refine ⟨hf,?_⟩
  calc
    _ ≤ 6*(n.divisors.card:ℝ) := by exact_mod_cast hc
    _ ≤ 6*(B*((n:ℝ)^(ε/d))) := by gcongr;exact hτ n hn
    _ ≤ 6*(B*((A*(P:ℝ)^d)^(ε/d))) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow hA.le (by positivity),← Real.rpow_natCast_mul (by positivity),
        mul_div_cancel₀ _ hd'.ne']
      ring

section Far
open SunFactors.Frame
variable {C P K : ℕ} {c : ℝ} {f g : Frame 2 1}

def spread (C : ℕ) (c : ℝ) := 2 * height 2 1 C / c

lemma spread_pos (hC : 1 ≤ C) (hc : 0 < c) : 0 < spread C c := by
  unfold spread
  have hz : 0 < height 2 1 C := lt_of_lt_of_le zero_lt_one (height_one le_rfl hC)
  positivity

lemma far_left (h : f.Cap C P K) (hp : 1 ≤ P) (hc : 0 < c)
    (hfar : c*(P:ℝ)^2 ≤ max |(f.D:ℝ)| |(f.E:ℝ)|) :
    (f.left:ℝ) ≤ spread C c * K := by
  have bound : c*(P:ℝ)^2 ≤ 2*(f.right:ℝ) := by
    have q : |(f.b:ℝ)| + |(f.l:ℝ)| ≤ 2*(f.right:ℝ) := by
      have q' : (f.left:ℝ) ≤ f.right := by exact_mod_cast h.ord
      have u : (f.left:ℝ) = |(f.l:ℝ)| := by rw [left,Nat.cast_natAbs,Int.cast_abs]
      have v : (f.right:ℝ) = |(f.b:ℝ)| := by rw [right,Nat.cast_natAbs,Int.cast_abs]
      linarith
    refine hfar.trans ?_
    rw [← h.diff.1,← h.diff.2,Int.cast_sub,Int.cast_add]
    exact max_le ((abs_sub ..).trans q) ((abs_add_le ..).trans q)
  have hs : (f.stride:ℝ) ≤ K := by exact_mod_cast h.kle
  have hZ : 0 ≤ height 2 1 C := by unfold height;positivity
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < c*P^2)
  calc
    _ ≤ (f.left:ℝ)*(2*(f.right:ℝ)) := by gcongr
    _ = 2*((f.stride:ℝ)*f.mass) := by
      rw [mul_left_comm,← Nat.cast_mul,h.absprod,Nat.cast_mul]
    _ ≤ 2*((K:ℝ)*(height 2 1 C * P^2)) := by gcongr;exact h.mass_le
    _ = _ := by unfold spread;field_simp

lemma recover_l (h : f.Good) (hg : g.Good)
    (hl : f.left=g.left) (hb : f.b=g.b) : f.l = g.l := by
  have pos (q : Frame 2 1) (h' : q.Good) : 0 < q.l*q.b := by
    have hs : 0 ≤ q.s := by unfold s;positivity
    rw [h'.product]
    exact mul_pos h'.pos (by linarith [h'.pos])
  rcases Int.natAbs_eq_natAbs_iff.mp hl with hh|hh
  · exact hh
  · have p := pos f h
    rw [hh,hb,neg_mul] at p
    linarith [pos g hg]
end Far


abbrev Sample := ((ℕ × ℕ) × ℕ) × ℕ × ℕ
namespace Sample
open SunFactors.Frame
def a (x : Sample) : ℕ := x.1.1.1
def y (x : Sample) : ℕ := x.1.1.2
def j (x : Sample) : ℕ := x.1.2
def residual (N : ℕ) (x : Sample) := (N-x.a^4-x.y^2)/2^x.j
def data (N : ℕ) (x : Sample) := frame 2 1 (residual N x,x.2)
def label (N : ℕ) (x : Sample) :=
  (x.a,x.j,(data N x).stride,(data N x).left)
def pt (N : ℕ) (x : Sample) := (8*(data N x).k^2*(x.y:ℤ),(data N x).b)

structure Far (N C P K : ℕ) (c : ℝ) (x : Sample) : Prop where
  ap : x.a ≤ P
  j2 : x.j ≤ 2
  an : x.a^4 < N
  eq : 2^x.j*(data N x).m+x.a^4+x.y^2=N
  cap : (data N x).Cap C P K
  away : c*(P:ℝ)^2 ≤ max |((data N x).D:ℝ)| |((data N x).E:ℝ)|

variable {N C P K : ℕ} {c : ℝ} {x z : Sample}

lemma Far.unique (h : Far N C P K c x) (hz : Far N C P K c z)
    (hl : label N x = label N z) (he : pt N x = pt N z) : x = z := by
  simp only [label,Prod.mk.injEq] at hl
  simp only [pt,Prod.mk.injEq] at he
  obtain ⟨ha,hj,hk,hL⟩ := hl
  obtain ⟨hy,hb⟩ := he
  have hk' : (data N x).k = (data N z).k := by
    rw [← h.cap.casts.1,← hz.cap.casts.1,hk]
  have hl' := recover_l h.cap.toGood hz.cap.toGood hL hb
  obtain ⟨_,hd,he'⟩ := h.cap.recover hz.cap.toGood hk' hl' hb
  rw [hk'] at hy
  have hp := hz.cap.pos
  have hy' : x.y = z.y :=
    Int.ofNat_inj.mp (mul_left_cancel₀ (by positivity : 8*(data N z).k^2 ≠ 0) hy)
  exact Prod.ext (Prod.ext (Prod.ext ha hy') hj) (Prod.ext hd he')

def budget (P : ℕ) (A B : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → (n:ℝ) ≤ A*(P:ℝ)^12 → ∀ D : ℕ, 0 < D →
    let R := {z : ℤ × ℤ | z.1^2 + D*z.2^2 = (n:ℤ)}
    R.Finite ∧ (R.ncard:ℝ) ≤ B

lemma fibre {T : Finset Sample} {B : ℝ} {i : ℕ × ℕ × ℕ × ℕ}
    (hs : K ≤ C*P^2) (hn : N ≤ 2*P^4) (hB : 0 ≤ B) (hbd : budget P (majorant C) B)
    (h : ∀ x ∈ T, Far N C P K c x ∧ label N x = i) :
    (T.card:ℝ) ≤ B := by
  rcases T.eq_empty_or_nonempty with hT|⟨z,hz⟩
  · simpa only [hT,card_empty,Nat.cast_zero] using hB
  obtain ⟨hz',he⟩ := h z hz
  have h₁ := hz'.cap.near
  obtain ⟨hf,hc⟩ := hbd _ (target_pos hz'.an h₁.1)
    (target_bound hz'.cap hs hz'.j2 hn) _ (coeff_pos (j:=z.j) h₁.1 h₁.2.1)
  rw [← Set.ncard_coe_finset]
  refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn (pt N) ?_ ?_ hf)) hc
  · intro x hx
    obtain ⟨hx',hl⟩ := h x hx
    have e := hl.trans he.symm
    simp only [label,Prod.mk.injEq] at e
    obtain ⟨ha,hj,hk,hL⟩ := e
    have ht := as_norm hx'.cap.toGood hx'.an hx'.eq
    rw [ha,hj,hk,hL] at ht
    exact ht
  · intro x hx y hy
    exact (h x hx).1.unique (h y hy).1 ((h x hx).2.trans (h y hy).2.symm)

lemma labels {T : Finset Sample} {B : ℝ} (hC : 1 ≤ C)
    (hp : 1 ≤ P) (hc : 0 < c) (hs : K ≤ C*P^2) (hn : N ≤ 2*P^4)
    (hB : 0 ≤ B) (hbd : budget P (majorant C) B)
    (h : ∀ x ∈ T, Far N C P K c x) :
    (T.card:ℝ) ≤ (2*(P:ℝ)*(3*(K*(spread C c * K))))*B := by
  let I := Icc 0 P ×ˢ (Icc 0 2 ×ˢ (Icc 1 K ×ˢ Icc 1 ⌊spread C c * K⌋₊))
  have hm : ∀ x ∈ T, label N x ∈ I := by
    intro x hx
    have hh := h x hx
    have hn' := hh.cap.near
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hh.ap⟩,mem_product.mpr
      ⟨mem_Icc.mpr ⟨Nat.zero_le _,hh.j2⟩,mem_product.mpr ⟨mem_Icc.mpr ⟨hn'.1,hh.cap.kle⟩,
        mem_Icc.mpr ⟨hn'.1.trans hn'.2.1,Nat.le_floor (far_left hh.cap hp hc hh.away)⟩⟩⟩⟩
  have ht := split_count (label N) (fun _ => B) hm
    (fun _ _ => fibre hs hn hB hbd (fun x hx =>
      ⟨h x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩))
  rw [sum_const,nsmul_eq_mul] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ hB)
  simp only [I,card_product,Nat.card_Icc,Nat.sub_zero,Nat.add_sub_cancel,Nat.cast_mul]
  have hsp := spread_pos hC hc
  norm_num
  gcongr
  · exact_mod_cast (by omega : P+1 ≤ 2*P)
  · exact Nat.floor_le (by positivity)
end Sample

lemma far_count {C : ℕ} (hC : 1 ≤ C) {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (P N K : ℕ), 1 ≤ P → N ≤ 2*P^4 → K ≤ C*P^2 →
      ∀ T : Finset Sample, (∀ x ∈ T, Sample.Far N C P K c x) →
        (T.card:ℝ) ≤ M*(P:ℝ)^(1+ε)*(K:ℝ)^2 := by
  have hsp := spread_pos hC hc
  have hA : 0 < majorant C := by unfold majorant Frame.height; positivity
  obtain ⟨B,hB,hb⟩ := polynomial_conic hA (d:=12) (by decide) he
  refine ⟨6*spread C c*B,by positivity,?_⟩
  intro P N K hp hn hk T h
  have hbd : Sample.budget P (majorant C) (B*(P:ℝ)^ε) := by
    intro n hn hb' D hD
    have hpos : 0 < 4*(1:ℤ)*D-0^2 := by omega
    simpa only [one_mul,zero_mul,add_zero] using hb P n hn hb' 1 0 D hpos
  refine (Sample.labels hC hp hc hk hn (by positivity) hbd h).trans ?_
  rw [Real.rpow_add (by positivity : (0:ℝ)<P),Real.rpow_one]
  apply le_of_eq;ring

end SunFactors

open SunFactors Finset Real

theorem Conjectures.SunTwentyFour.NearFactorPairingObstructions : (by
  classical
  exact
    (∃ C0 : ℝ, 0 < C0 ∧
      ∀ (C Y H : ℕ), 1 ≤ C → 2 ≤ Y → 1 ≤ H → H ≤ Y →
        (((Finset.Icc 1 (C * Y ^ 2) ×ˢ (Finset.Icc Y (2 * Y) ×ˢ Finset.Icc Y (2 * Y))).filter
          (fun x => x.2.1 < x.2.2 ∧ x.2.2 - x.2.1 ≤ H ∧ x.2.1 ∣ x.1 ∧ x.2.2 ∣ x.1)).card : ℝ) ≤
          C0 * (C : ℝ) * (Y : ℝ) * (H : ℝ) * Real.log (2 * (Y : ℝ))) ∧
    (∀ (U V m d q d' q' : ℕ),
      1 ≤ U → 1 ≤ V → Nat.Coprime U V → Odd (U + V) →
      Odd m → m = d * q → m = d' * q' →
      let S : ℤ := (V : ℤ) * (d : ℤ) + (U : ℤ) * (q : ℤ)
      let S' : ℤ := (V : ℤ) * (d' : ℤ) + (U : ℤ) * (q' : ℤ)
      let Ds : ℤ := (V : ℤ) * (d : ℤ) - (U : ℤ) * (q : ℤ)
      let Ds' : ℤ := (V : ℤ) * (d' : ℤ) - (U : ℤ) * (q' : ℤ)
      S < S' →
      let k : ℤ := (S' - S) / 2
      let l : ℤ := (Ds' - Ds) / 2
      let b : ℤ := (Ds' + Ds) / 2
      2 * k = S' - S ∧ 2 * l = Ds' - Ds ∧ 2 * b = Ds' + Ds ∧ 0 < k ∧ k < |l| ∧ k < |b| ∧
      l * b = k * (S + k) ∧
      4 * (U : ℤ) * (V : ℤ) * k ^ 2 * (m : ℤ) = (l ^ 2 - k ^ 2) * (b ^ 2 - k ^ 2) ∧
      (V : ℤ) * ((d' : ℤ) - (d : ℤ)) = k + l) ∧
    (∀ (U V C : ℕ), 1 ≤ U → 1 ≤ V → Nat.Coprime U V → Odd (U + V) → 1 ≤ C →
      ∃ C1 : ℝ, 0 < C1 ∧
        ∀ (P K : ℕ), 1 ≤ P → 1 ≤ K → K ≤ C * P ^ 2 →
          (((Finset.Icc 1 (C * P ^ 4) ×ˢ
              (Finset.Icc (P ^ 2 / C) (C * P ^ 2) ×ˢ Finset.Icc (P ^ 2 / C) (C * P ^ 2))).filter
            (fun x =>
              Odd x.1 ∧ x.2.1 ∣ x.1 ∧ x.2.2 ∣ x.1 ∧
              let q := x.1 / x.2.1
              let q' := x.1 / x.2.2
              P ^ 2 / C ≤ q ∧ q ≤ C * P ^ 2 ∧ P ^ 2 / C ≤ q' ∧ q' ≤ C * P ^ 2 ∧
              let S : ℤ := (V : ℤ) * (x.2.1 : ℤ) + (U : ℤ) * (q : ℤ)
              let S' : ℤ := (V : ℤ) * (x.2.2 : ℤ) + (U : ℤ) * (q' : ℤ)
              let Ds : ℤ := (V : ℤ) * (x.2.1 : ℤ) - (U : ℤ) * (q : ℤ)
              let Ds' : ℤ := (V : ℤ) * (x.2.2 : ℤ) - (U : ℤ) * (q' : ℤ)
              S < S' ∧ (S' - S) / 2 ≤ (K : ℤ) ∧ |Ds' - Ds| ≤ |Ds' + Ds|)).card : ℝ) ≤
            C1 * (P : ℝ) ^ 2 *
              ((K : ℝ) * Real.log (2 * (K : ℝ)) *
                (1 + Real.log (2 + (C : ℝ) * (P : ℝ) / Real.sqrt (K : ℝ))) +
              (K : ℝ) ^ ((3 : ℝ) / 2) / (P : ℝ))) ∧
    (∀ (D B : ℕ), 1 ≤ D → 1 ≤ B →
      ((Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
        (fun xy => xy.1 ^ 2 + (D : ℤ) * xy.2 ^ 2 = (B : ℤ))).card ≤ 6 * B.divisors.card) ∧
    (∀ (N a y m j d q d' q' : ℕ),
      Odd m → m = d * q → m = d' * q' → 2 ^ j * m + a ^ 4 + y ^ 2 = N →
      let S : ℤ := (d : ℤ) + 2 * (q : ℤ)
      let S' : ℤ := (d' : ℤ) + 2 * (q' : ℤ)
      let Ds : ℤ := (d : ℤ) - 2 * (q : ℤ)
      let Ds' : ℤ := (d' : ℤ) - 2 * (q' : ℤ)
      S < S' →
      let k : ℤ := (S' - S) / 2
      let l : ℤ := (Ds' - Ds) / 2
      let b : ℤ := (Ds' + Ds) / 2
      0 < 8 * k ^ 2 * (2 ^ j : ℤ) * (l ^ 2 - k ^ 2) ∧
      (8 * k ^ 2 * (y : ℤ)) ^ 2 + (8 * k ^ 2 * (2 ^ j : ℤ) * (l ^ 2 - k ^ 2)) * b ^ 2 =
        8 * k ^ 2 * (8 * k ^ 2 * ((N : ℤ) - (a : ℤ) ^ 4) + (2 ^ j : ℤ) * (l ^ 2 - k ^ 2) * k ^ 2)) ∧
    (∀ (C : ℕ), 1 ≤ C → ∀ (c ε : ℝ), 0 < c → 0 < ε →
      ∃ M : ℝ, 0 < M ∧
        ∀ (P N K : ℕ), 1 ≤ P → P ^ 4 ≤ N → N ≤ 2 * P ^ 4 → 1 ≤ K → K ≤ C * P ^ 2 →
          (((((Finset.Icc 0 P ×ˢ Finset.Icc 0 (2 * P ^ 2)) ×ˢ Finset.Icc 0 2) ×ˢ
              (Finset.Icc (P ^ 2 / C) (C * P ^ 2) ×ˢ Finset.Icc (P ^ 2 / C) (C * P ^ 2))).filter
            (fun x =>
              let a : ℕ := x.1.1.1
              let y : ℕ := x.1.1.2
              let j : ℕ := x.1.2
              let d : ℕ := x.2.1
              let d' : ℕ := x.2.2
              a ^ 4 + y ^ 2 < N ∧ 2 ^ j ∣ (N - a ^ 4 - y ^ 2) ∧
              let m : ℕ := (N - a ^ 4 - y ^ 2) / 2 ^ j
              Odd m ∧ d ∣ m ∧ d' ∣ m ∧
              let q : ℕ := m / d
              let q' : ℕ := m / d'
              P ^ 2 / C ≤ q ∧ q ≤ C * P ^ 2 ∧ P ^ 2 / C ≤ q' ∧ q' ≤ C * P ^ 2 ∧
              let S : ℤ := (d : ℤ) + 2 * (q : ℤ)
              let S' : ℤ := (d' : ℤ) + 2 * (q' : ℤ)
              let Ds : ℤ := (d : ℤ) - 2 * (q : ℤ)
              let Ds' : ℤ := (d' : ℤ) - 2 * (q' : ℤ)
              S < S' ∧ (S' - S) / 2 ≤ (K : ℤ) ∧ |Ds' - Ds| ≤ |Ds' + Ds| ∧
              c * (P : ℝ) ^ 2 ≤ max |(Ds : ℝ)| |(Ds' : ℝ)|)).card : ℝ) ≤
            M * (P : ℝ) ^ (1 + ε) * (K : ℝ) ^ 2)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · refine ⟨4,by norm_num,?_⟩
    intro C Y H _ hy hh hH
    apply short_count (by omega) hh hH
    intro x hx
    simp only [mem_filter,mem_product,mem_Icc] at hx
    exact ⟨hx.1.1.1,hx.1.1.2,hx.1.2.1.1,hx.1.2.1.2,hx.2⟩
  · intro U V m d q e r hu hv _ _ hm hd he S T D E hs
    let f : Frame U V := ⟨m,d,q,e,r⟩
    have h : f.Good := ⟨hu,hv,hm,hd,he,hs⟩
    exact ⟨h.half.1,h.half.2.1,h.half.2.2,h.pos,h.spacing.1,h.spacing.2,
      h.product,h.det,h.left_step⟩
  · intro U V C hu hv _ _ hc
    have hz : 1 ≤ Frame.height U V C := Frame.height_one hv hc
    have hp : 0 < Frame.height U V C := by linarith
    have hl := Real.log_nonneg hz
    refine ⟨4*Frame.height U V C*(2+log (Frame.height U V C)),by positivity,?_⟩
    intro P K _ hk _
    refine le_trans (avg_count (U:=U) (P:=P) hv hc hk ?_) ?_
    · intro x hx
      simp only [mem_filter,mem_product,mem_Icc] at hx
      obtain ⟨hbox,ho,hd,he,_,_,_,hq,hs,hk',hm⟩ := hx
      exact ⟨⟨hu,hv,ho,(Nat.mul_div_cancel' hd).symm,(Nat.mul_div_cancel' he).symm,hs⟩,
        hk',hm,hbox.2.2.2,hq⟩
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · intro D B hD hB
    have hd : 0 < 4 * (1:ℤ) * (D:ℤ) - 0^2 := by omega
    obtain ⟨hfinite,hbound⟩ :=
      Conjectures.SunTwentyFour.DefiniteBinaryDivisorBound 1 0 D hd B hB
    rw [← Set.ncard_coe_finset]
    apply le_trans _ hbound
    apply Set.ncard_le_ncard _ hfinite
    intro x hx
    simpa only [Set.mem_ofPred_eq,one_mul,zero_mul,add_zero] using (Finset.mem_filter.mp hx).2
  · intro N a y m j d q e r hm hd he hn S T D E hs
    let f : Frame 2 1 := ⟨m,d,q,e,r⟩
    have h : f.Good := ⟨by decide,by decide,hm,hd,he,by simpa [f,Frame.s,Frame.t,S,T] using hs⟩
    simpa [f,S,T,D,E,Frame.k,Frame.l,Frame.b,Frame.s,Frame.t,Frame.D,Frame.E]
      using h.norm hn rfl rfl
  · intro C hC c ε hc he
    obtain ⟨M,hM,hm⟩ := far_count hC hc he
    refine ⟨M,hM,?_⟩
    intro P N K hp _ hn _ hk
    apply hm P N K hp hn hk
    rintro ⟨⟨⟨a,y⟩,j⟩,d,e⟩ hx
    simp only [mem_filter,mem_product,mem_Icc] at hx
    let m := (N-a^4-y^2)/2^j
    let f : Frame 2 1 := ⟨m,d,m/d,e,m/e⟩
    obtain ⟨hbox,ha,hdv,ho,hd,he',_,_,_,hr,hs,hk',hl,hfar⟩ := hx
    have hac : a^4 < N := by omega
    have hm' : 2^j*m + a^4 + y^2 = N := by
      unfold m
      rw [Nat.mul_div_cancel' hdv]
      omega
    refine ⟨hbox.1.1.1.2,hbox.1.2.2,hac,hm',?_,?_⟩
    · change f.Cap C P K
      refine ⟨⟨by decide,by decide,ho,(Nat.mul_div_cancel' hd).symm,
        (Nat.mul_div_cancel' he').symm,?_⟩,?_,?_,hbox.2.2.2,hr⟩
      · simpa [Frame.s,Frame.t,f,m] using hs
      · simpa [Frame.k,Frame.s,Frame.t,f,m] using hk'
      · simpa [Frame.D,Frame.E,f,m] using hl
    · change c*(P:ℝ)^2 ≤ max |(f.D:ℝ)| |(f.E:ℝ)|
      simpa [Frame.D,Frame.E,f,m] using hfar
