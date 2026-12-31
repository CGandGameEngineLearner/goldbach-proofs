import Conjectures.TriangleLogSaving.Dc04.Scale

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DR

open scoped Topology

private theorem collide {T P B : ℕ} {a : ℝ} {S : Finset ℕ}
    (ht : 1024 ≤ T) (hS : B < S.card*T^90)
    (hm : ∀ d ∈ S, d ∈ Icc 1 B ∧ ∃ z : ℤ, |a*d-z| * P ≤ (T:ℝ)^100)
    (w : ℕ) (hw : T^92*w ≤ B) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ T^92 ∧ ∃ z : ℤ, |a*(d*w:ℕ)-z| * P ≤ 2*(T:ℝ)^100 := by
  let F : ℕ × ℕ → ℕ := fun v => v.1+v.2*w
  let A := S ×ˢ range (T^92)
  have hF : Set.MapsTo F A (Icc 1 (2*B)) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    have h3 := mem_Icc.mp (hm x h1).1
    have h4 := (Nat.mul_le_mul_right w (mem_range.mp h2).le).trans hw
    change i*w ≤ B at h4
    change x+i*w ∈ Icc 1 (2*B)
    rw [mem_Icc]
    omega
  have hcard : (Icc 1 (2*B)).card < A.card := by
    have h1 : 2 ≤ T^2 := le_trans (by omega) (Nat.le_self_pow (by decide) T)
    simp only [A, Nat.card_Icc, card_product, card_range, Nat.add_sub_cancel]
    rw [show (92:ℕ) = 90+2 by rfl, pow_add, ← mul_assoc, mul_comm 2 B]
    exact (Nat.mul_lt_mul_of_pos_right hS (by decide : 0 < 2)).trans_le (Nat.mul_le_mul_left _ h1)
  have hh : ¬Set.InjOn F A := fun hi => hcard.not_ge (card_le_card_of_injOn F hF hi)
  unfold Set.InjOn at hh
  push Not at hh
  obtain ⟨⟨x,i⟩,hx,⟨y,j⟩,hy,he,hn⟩ := hh
  obtain ⟨h1,h2⟩ := mem_product.mp hx
  obtain ⟨h3,h4⟩ := mem_product.mp hy
  change x+i*w = y+j*w at he
  have hij : i ≠ j := by
    rintro rfl
    exact hn (Prod.ext (Nat.add_right_cancel he) rfl )
  have go (x i y j : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hi : i < T^92)
      (hij : j < i) (he : x+i*w=y+j*w) :
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ T^92 ∧ ∃ z : ℤ, |a*(d*w:ℕ)-z| * P ≤ 2*(T:ℝ)^100 := by
    obtain ⟨u,hu⟩ := (hm x hx).2
    obtain ⟨v,hv⟩ := (hm y hy).2
    refine ⟨i-j, by omega, by omega,v-u,?_⟩
    have hw' : x+(i-j)*w=y := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right w hij.le
      omega
    have hxy : (x:ℝ)+↑((i-j)*w:ℕ)=y := by exact_mod_cast hw'
    rw [Int.cast_sub, show a*↑((i-j)*w:ℕ)-((v:ℝ)-u) = (a*y-v)-(a*x-u) by rw [← hxy];ring]
    apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (Nat.cast_nonneg P)).trans
    rw [add_mul]
    linarith
  rcases lt_or_gt_of_ne hij with h|h
  · exact go y j x i h3 h1 (mem_range.mp h4) h he.symm
  · exact go x i y j h1 h3 (mem_range.mp h2) h he
private theorem jumpCore {D B : ℕ} {X y : ℝ}
    (hy : 0 < y) (he' : y ≤ 2*X) (h : 4*X*((D:ℝ)*D) ≤ y*B) :
    ∃ r : ℕ, D*(D*r) ≤ B ∧ (¬ (r:ℝ)*y ≤ 2*X) ∧ (r:ℝ)*y ≤ 4*X := by
  have hX : 0 ≤ X := by linarith
  let r := ⌊2*X/y⌋₊+1
  have h1 : 2*X < (r:ℝ)*y := by
    apply (div_lt_iff₀ hy).mp
    simpa only [r,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (2*X/y)
  have h2 : (r:ℝ)*y ≤ 4*X := by
    have ht := (le_div_iff₀ hy).mp (Nat.floor_le (show 0 ≤ 2*X/y by positivity))
    simp only [r,Nat.cast_add,Nat.cast_one]
    linarith only [ht,he']
  refine ⟨r, ?_, h1.not_ge,h2⟩
  have ht := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (D:ℝ)*D by positivity)
  have hh : (D:ℝ)*(D*r) ≤ B := by
    apply le_of_mul_le_mul_left _ hy
    linarith only [ht,h]
  exact_mod_cast hh

private theorem jumpNum {T M P B : ℕ} (h : Okay T M P B)
    {u : ℝ} (hn : 0 ≤ u) (he : u*M ≥ (T:ℝ)^400) :
    4*(T:ℝ)^100 * ((↑(T^92:ℕ):ℝ)*↑(T^92:ℕ)) ≤ (u*P)*B := by
  have hm : (M:ℝ) ≤ 1000*((P:ℝ)*B) := by exact_mod_cast h.2.2.2.1
  have h₀ := h.1.huge
  have hc : (4000:ℝ) ≤ (T:ℝ)^116 := by
    refine le_trans (b := (T:ℝ)^2) (by nlinarith only [h₀]) (pow_le_pow_right₀ h.1.one (by decide))
  push_cast
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<1000)
  calc
    _ = 4000*(T:ℝ)^284 := by ring
    _ ≤ (T:ℝ)^116*(T:ℝ)^284 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (T:ℝ)^400 := by ring
    _ ≤ u*M := he
    _ ≤ u*(1000*((P:ℝ)*B)) := mul_le_mul_of_nonneg_left hm hn
    _ = _ := by ring

private theorem smallGap {x : ℝ} {y : ℤ} {P : ℕ} {u v : ℝ}
    (hbig : 3*u+4*v ≤ P) (hou : 1 ≤ u)
    (hl : ¬ |x| * P ≤ 2*u) (hu : |x| * P ≤ 4*v) (hz : |x-y| * P ≤ 2*u) : False := by
  by_cases hy : y = 0
  · simp [hy,hl] at hz
  have hu' : 1 ≤ |(y:ℝ)| := by exact_mod_cast (show 1 ≤ |y| from Int.add_one_le_of_lt (abs_pos.mpr hy))
  have hd := mul_le_mul_of_nonneg_right (abs_sub_le (0:ℝ) x (y:ℝ)) (Nat.cast_nonneg P)
  rw [zero_sub,zero_sub,abs_neg,abs_neg,add_mul] at hd
  have hm := mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg P)
  linarith

private theorem smallNum {T P : ℕ} (h : Scale T P) :
    3*(T:ℝ)^100+4*(T:ℝ)^192 ≤ P := by
  calc
    _ ≤ 3*(T:ℝ)^192+4*(T:ℝ)^192 := add_le_add_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide)) (by norm_num)) _
    _ = 7*(T:ℝ)^192 := by ring
    _ ≤ (T:ℝ)*(T:ℝ)^192 :=
      mul_le_mul_of_nonneg_right (show (7:ℝ) ≤ T by linarith [h.huge]) (by positivity)
    _ = (T:ℝ)^193 := by ring
    _ ≤ _ := h.more (by decide)


private theorem pushPow {T d : ℕ} (ht : 0 < T) {i j : ℕ} (hi : d ≤ T^i)
    (hij : i ≤ j) : d ≤ T^j := Nat.le_trans hi (Nat.pow_le_pow_right ht hij)

theorem crowd {T M P B : ℕ} (h : Okay T M P B) {a : ℝ} (ha : ¬near M a (T^400)) :
    (((Icc 1 B).filter fun (d : ℕ) => ∃ z : ℤ, |a*d-z| * P ≤ (T:ℝ)^100).card:ℝ) * (T:ℝ)^90 ≤ B := by
  let S := (Icc 1 B).filter fun (d : ℕ) => ∃ z : ℤ, |a*d-z| * P ≤ (T:ℝ)^100
  rw [← Nat.cast_pow T 90, ← Nat.cast_mul, Nat.cast_le]
  by_contra! hf
  have hm : ∀ d ∈ S, d ∈ Icc 1 B ∧ ∃ z : ℤ, |a*d-z| * P ≤ (T:ℝ)^100 :=
    fun _ hd => mem_filter.mp hd
  have ht := h.1.big
  have hb : T^92 ≤ B := by exact_mod_cast h.2.2.1.more (show 92 ≤ 10000 by decide)
  obtain ⟨d,hd,hd',z,hz⟩ := collide ht hf hm 1 (by simpa using hb)
  rw [mul_one] at hz
  have hc : ¬ |a*d-z| * M ≤ (T:ℝ)^400 := by
    intro h1
    apply ha
    have hpow := pushPow h.1.pos hd' (show 92 ≤ 400 by decide)
    exact ⟨d,hd,hpow, z, by rw [Nat.cast_pow]; exact h1⟩
  have he : |a*d-z| ≠ 0 := by
    intro he
    apply hc
    rw [he,zero_mul]
    positivity
  have hx := jumpNum h (abs_nonneg _) (le_of_not_ge hc)
  have hpos := h.2.1.xpos
  obtain ⟨r,hr,hlo,hhi⟩ := jumpCore (mul_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm he))
    (show (0:ℝ)<P by positivity)) hz hx
  have hw : T^92*(d*r) ≤ B :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right r hd')).trans hr
  obtain ⟨j,hj,hj',v,hv⟩ := collide ht hf hm (d*r) hw
  let x := (j:ℝ)*r*(a*d-z)
  have ex : |x| * P = (j:ℝ) * (r*(|a*d-z| * P)) := by
    unfold x
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (j:ℝ)*r by positivity)]
    ring
  refine smallGap (x := x) (y := v-(j:ℤ)*r*z) (smallNum h.2.1) (one_le_pow₀ h.1.one)
    ?_ ?_ ?_
  · rw [ex]
    exact fun hs => hlo ((le_mul_of_one_le_left (by positivity)
      (show (1:ℝ) ≤ j by exact_mod_cast hj)).trans hs)
  · rw [ex]
    refine le_trans (mul_le_mul (show (j:ℝ) ≤ (T:ℝ)^92 by exact_mod_cast hj') hhi
      (by positivity) (by positivity)) ?_
    exact le_of_eq (by ring)
  · have hq : x-((v-(j:ℤ)*r*z:ℤ):ℝ) = a*↑(j*(d*r):ℕ)-v := by
      unfold x
      push_cast
      ring
    rw [hq]
    exact hv

end DR
