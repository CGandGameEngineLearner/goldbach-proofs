import Mathlib

noncomputable section
namespace Prow
open Real
theorem first {f g : ℝ → ℝ} {x c : ℝ} (_hc : 0 ≤ c) (h0 : f 0 = 0)
    (hd : ∀ z : ℝ, |z| ≤ |x| → HasDerivAt f (g z) z)
    (hb : ∀ z : ℝ, |z| ≤ |x| → |g z| ≤ c) : |f x| ≤ c * |x| := by
  have a : ∀ z ∈ Set.Icc (-|x|) |x|, HasDerivWithinAt f (g z) (Set.Icc (-|x|) |x|) z :=
    fun z hz => (hd z (abs_le.mpr hz)).hasDerivWithinAt
  have h := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le a
    (fun z hz => by rw [Real.norm_eq_abs]; exact hb z (abs_le.mpr hz))
    (show (0:ℝ) ∈ Set.Icc (-|x|) |x| by simp)
    (show x ∈ Set.Icc (-|x|) |x| from abs_le.mp le_rfl)
  simpa only [h0, sub_zero, Real.norm_eq_abs] using h

theorem cubic (p : ℝ) (hp : p < 0) : ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, |x| ≤ 1/2 → |(1+x)^p - (1+p*x+p*(p-1)/2*x^2)| ≤ C*|x|^3 := by
  let C := |p*(p-1)*(p-2)| * ((1:ℝ)/2)^(p-3) + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro x hx
  let f := fun z : ℝ => (1+z)^p - (1+p*z+p*(p-1)/2*z^2)
  let g := fun z : ℝ => p*(1+z)^(p-1) - (p+p*(p-1)*z)
  let h := fun z : ℝ => p*(p-1)*(1+z)^(p-2) - p*(p-1)
  let k := fun z : ℝ => p*(p-1)*(p-2)*(1+z)^(p-3)
  have der (z r : ℝ) (hz : |z| ≤ |x|) :
      HasDerivAt (fun u : ℝ => (1+u)^r) (r*(1+z)^(r-1)) z := by
    have hz' := (abs_le.mp (hz.trans hx)).1
    simpa using (((hasDerivAt_id' z).const_add 1).rpow_const
      (.inl (show 1+z ≠ 0 by linarith)) (p:=r))
  have df (z : ℝ) (hz : |z| ≤ |x|) : HasDerivAt f (g z) z := by
    convert (der z p hz).sub ((((hasDerivAt_id' z).const_mul p).const_add 1).add
      (((hasDerivAt_id' z).pow 2).const_mul (p*(p-1)/2))) using 1
    unfold g; ring
  have dg (z : ℝ) (hz : |z| ≤ |x|) : HasDerivAt g (h z) z := by
    convert ((der z (p-1) hz).const_mul p).sub
      (((hasDerivAt_id' z).const_mul (p*(p-1))).const_add p) using 1
    unfold h; ring
  have dh (z : ℝ) (hz : |z| ≤ |x|) : HasDerivAt h (k z) z := by
    convert ((der z (p-2) hz).const_mul (p*(p-1))).sub_const (p*(p-1)) using 1
    unfold k; ring
  have bk (z : ℝ) (hz : |z| ≤ |x|) : |k z| ≤ C := by
    have hz' := (abs_le.mp (hz.trans hx)).1
    unfold k C
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 1+z) (p-3))]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num)
      (by linarith : 1/2 ≤ 1+z) (by linarith : p-3 ≤ 0)) (abs_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)
  have bh (z : ℝ) (hz : |z| ≤ |x|) : |h z| ≤ C*|x| :=
    (first hc.le (by simp [h]) (fun u hu => dh u (hu.trans hz))
      (fun u hu => bk u (hu.trans hz))).trans (mul_le_mul_of_nonneg_left hz hc.le)
  have bg (z : ℝ) (hz : |z| ≤ |x|) : |g z| ≤ C*|x| *|x| :=
    (first (c:=C*|x|) (by positivity) (by simp [g]) (fun u hu => dg u (hu.trans hz))
      (fun u hu => bh u (hu.trans hz))).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  exact (first (c:=C*|x| *|x|) (by positivity) (by simp [f]) df bg).trans_eq (by ring)

def A (x y z w u v : ℝ) := 2*(u*(x*u+y*v)+v*(z*u+w*v))
def D (x y z w u v : ℝ) := (x*u+y*v)^2+(z*u+w*v)^2
def P (p x y z w u v : ℝ) := 1+p*(A x y z w u v+D x y z w u v)+p*(p-1)/2*(A x y z w u v)^2
theorem small (p : ℝ) (hp : p < 0) : ∃ C : ℝ, 0 < C ∧
    ∀ x y z w u v r : ℝ, u^2+v^2=1 → x^2+y^2+z^2+w^2=r^2 → 0 ≤ r → r ≤ 1/10 →
    let a := 1+(A x y z w u v + D x y z w u v)
    (2:ℝ)^p ≤ a^p ∧ a^p ≤ ((1:ℝ)/2)^p ∧ |a^p - P p x y z w u v| ≤ C*r^3 := by
  obtain ⟨K,hK,h⟩ := cubic p hp
  refine ⟨K*27+|p*(p-1)/2| *5, by positivity, ?_⟩
  intro x y z w u v r hu hr hr0 hr1 a
  let b := A x y z w u v
  let t := D x y z w u v
  have ht : t ≤ r^2 := by
    unfold t D
    nlinarith only [hr, congrArg (fun s => (x^2+y^2+z^2+w^2)*s) hu, sq_nonneg (x*v-y*u), sq_nonneg (z*v-w*u)]
  have ht0 : 0 ≤ t := by unfold t D; positivity
  have hb : |b| ≤ 2*r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    have hdt : b^2 ≤ 4*t := by
      have hh := congrArg (fun a => 4*t*a) hu
      unfold b A t D at *
      nlinarith only [hh, sq_nonneg (u*(z*u+w*v)-v*(x*u+y*v))]
    nlinarith
  have ht' : t ≤ r := by nlinarith
  have hbt : |b+t| ≤ 3*r := by
    have he := abs_le.mp hb
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ha : 1/2 ≤ a ∧ a ≤ 2 := by
    change 1/2 ≤ 1+(b+t) ∧ 1+(b+t) ≤ 2
    have h1 := abs_le.mp hbt
    constructor <;> linarith
  refine ⟨Real.rpow_le_rpow_of_nonpos (by linarith) ha.2 hp.le,
    Real.rpow_le_rpow_of_nonpos (by norm_num) ha.1 hp.le, ?_⟩
  have hk := (h (b+t) (by linarith)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hbt 3) hK.le)
  have h1 : |2*b+t| ≤ 5*r := by
    have he := abs_le.mp hb
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hd := mul_le_mul_of_nonneg_left (mul_le_mul h1 ht ht0 (by positivity)) (abs_nonneg (p*(p-1)/2))
  change |(1+(b+t))^p - (1+p*(b+t)+p*(p-1)/2*b^2)| ≤ _
  rw [show (1+(b+t))^p - (1+p*(b+t)+p*(p-1)/2*b^2) =
    ((1+(b+t))^p - (1+p*(b+t)+p*(p-1)/2*(b+t)^2)) + p*(p-1)/2*((2*b+t)*t) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul (2*b+t), abs_of_nonneg ht0]
  linarith only [hd,hk]

def M (s x y z w : ℝ) := 1 - s/2*((1+x)*(1+w)-y*z-1) +
  (s*(s+1)+3*(-s))/16*((x-w)^2+(y+z)^2)+(s*(s+1)+s)/8*(x+w)^2
set_option maxHeartbeats 3000000 in
theorem triple (s x y z w u v b : ℝ) (hb : b^2=3/4) (hu : u^2+v^2=1) :
    P (-s/2) x y z w u v + P (-s/2) x y z w (u/2-b*v) (v/2+b*u) +
      P (-s/2) x y z w (u/2+b*v) (v/2-b*u) = 3*M s x y z w := by
  have hs : A x y z w u v + A x y z w (u/2-b*v) (v/2+b*u) + A x y z w (u/2+b*v) (v/2-b*u) =
      3*(x+w)*(u^2+v^2) := by
    unfold A; ring_nf; rw [hb]; ring
  have hd : D x y z w u v + D x y z w (u/2-b*v) (v/2+b*u) + D x y z w (u/2+b*v) (v/2-b*u) =
      3/2*(x^2+y^2+z^2+w^2)*(u^2+v^2) := by
    unfold D; ring_nf; rw [hb]; ring
  have ht : A x y z w u v ^ 2 + A x y z w (u/2-b*v) (v/2+b*u) ^ 2 + A x y z w (u/2+b*v) (v/2-b*u) ^ 2 =
      (3*(x+w)^2 + 3/2*((x-w)^2+(y+z)^2))*(u^2+v^2)^2 := by
    have hb4 : b^4 = 9/16 := by rw [show 4=2*2 by rfl,pow_mul,hb];norm_num
    unfold A; ring_nf; rw [hb4,hb]; ring
  rw [hu] at hs hd ht
  unfold P M
  linear_combination (-s/2)*hs + (-s/2)*hd + ((-s/2)*(-s/2-1)/2)*ht
def rot : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (-p.2, p.1+p.2)
  invFun p := (p.1+p.2,-p.1)
  left_inv := by intro p; ext <;> simp
  right_inv := by intro p; ext <;> simp

theorem gather (f g : ℤ × ℤ → ℝ) (a b k m : ℝ) (ha : 0 < a)
    (h : ∀ p, 0 ≤ f p ∧ a*f p ≤ g p ∧ g p ≤ b*f p ∧
      |g p+g (rot p)+g (rot.symm p)-3*m*f p| ≤ 3*k*f p) :
    |(∑' p, g p) - m * (∑' p, f p)| ≤ k*(∑' p, f p) := by
  by_cases hf : Summable f
  · have hg : Summable g := Summable.of_nonneg_of_le
      (fun p => (mul_nonneg ha.le (h p).1).trans (h p).2.1) (fun p => (h p).2.2.1) (hf.mul_left b)
    have h1 := rot.summable_iff.mpr hg
    have h2 := rot.symm.summable_iff.mpr hg
    have h3 := ((hg.add h1).add h2).sub (hf.mul_left (3*m))
    have hh := (norm_tsum_le_tsum_norm h3.norm).trans
      (h3.norm.tsum_le_tsum (fun p => by simpa [Real.norm_eq_abs] using (h p).2.2.2) (hf.mul_left (3*k)))
    rw [Real.norm_eq_abs, ((hg.add h1).add h2).tsum_sub (hf.mul_left (3*m)), (hg.add h1).tsum_add h2,
      hg.tsum_add h1, tsum_mul_left, tsum_mul_left] at hh
    simp only [Function.comp_apply] at hh
    rw [rot.tsum_eq g, rot.symm.tsum_eq g] at hh
    rw [abs_le] at hh ⊢
    constructor <;> linarith
  · have hg : ¬Summable g := by
      intro hg
      have ha' := Summable.of_nonneg_of_le (fun p => mul_nonneg ha.le (h p).1) (fun p => (h p).2.1) hg
      apply hf
      simpa [← mul_assoc,ha.ne'] using ha'.mul_left a⁻¹
    rw [tsum_eq_zero_of_not_summable hf,tsum_eq_zero_of_not_summable hg]
    simp

end Prow
end

open Prow in
set_option maxHeartbeats 3000000 in
theorem Conjectures.EdgePublic.GeoPressurizedRowResponse : (by
  classical
  exact (let b := Real.sqrt 3/2
let L := fun p : ℤ × ℤ => (p.1:ℂ)+(p.2:ℂ)*((1:ℂ)/2+Complex.I*(b:ℂ))
∀ s : ℝ, 3 < s →
 let Z := fun B : ℂ → ℂ => ∑' p : ℤ × ℤ, if p = (0,0) then 0 else ‖B (L p)‖^(-s)
 let a := -s*Z id
 let c := s*(s+1)*Z id
 ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ x y z w : ℝ,
 let r := Real.sqrt (x^2+y^2+z^2+w^2)
 let B := fun v : ℂ => v+((x*v.re+y*v.im:ℝ):ℂ)+Complex.I*((z*v.re+w*v.im:ℝ):ℂ)
 let W := Z B-Z id-a/2*((1+x)*(1+w)-y*z-1)
 r ≤ δ → |W-(c+3*a)/16*((x-w)^2+(y+z)^2)-(c-a)/8*(x+w)^2| ≤ C*r^3)) := by
  intro b L s hs Z a c
  have hb : b^2 = 3/4 := by unfold b; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨K,hK,hk⟩ := small (-s/2) (by linarith)
  have hz : 0 ≤ Z id := by
    unfold Z
    apply tsum_nonneg
    intro p
    split <;> positivity
  refine ⟨K * Z id + 1,1/10, by positivity,by norm_num,?_⟩
  intro x y z w r B W hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : x^2+y^2+z^2+w^2=r^2 := (Real.sq_sqrt (by positivity)).symm
  let f := fun p : ℤ × ℤ => if p = (0,0) then (0:ℝ) else ‖L p‖^(-s)
  let g := fun p : ℤ × ℤ => if p = (0,0) then (0:ℝ) else ‖B (L p)‖^(-s)
  have result : |Z B - M s x y z w * Z id| ≤ (K*r^3)*Z id := by
    apply gather f g ((2:ℝ)^(-s/2)) (((1:ℝ)/2)^(-s/2)) _ _ (by positivity)
    intro p
    by_cases h0 : p = (0,0)
    · subst p
      simp [f,g,rot]
    let t := ‖L p‖
    have ht : 0 < t := by
      apply norm_pos_iff.mpr
      intro e
      have he := congrArg Complex.im e
      have he' := congrArg Complex.re e
      simp [L] at he he'
      have hb0 : b ≠ 0 := by intro h; rw [h] at hb; norm_num at hb
      have hy0 : p.2 = 0 := by simpa [hb0] using he
      apply h0
      exact Prod.ext (by simpa [hy0] using he') hy0
    let u := (L p).re/t
    let v := (L p).im/t
    have hu : (L p).re = t*u := by unfold u; field_simp
    have hv : (L p).im = t*v := by unfold v; field_simp
    have huv : u^2+v^2=1 := by
      have h : (L p).re*(L p).re+(L p).im*(L p).im = t^2 :=
        (Complex.normSq_eq_norm_sq (L p)).trans rfl
      rw [hu,hv] at h
      apply mul_left_cancel₀ (show t^2 ≠ 0 by positivity)
      linarith
    have single (q : ℤ × ℤ) (hq : q ≠ (0,0)) (i j : ℝ)
        (hi : (L q).re = t*i) (hj : (L q).im = t*j) (hij : i^2+j^2=1) :
        (2:ℝ)^(-s/2)*f p ≤ g q ∧ g q ≤ ((1:ℝ)/2)^(-s/2)*f p ∧
        |g q - P (-s/2) x y z w i j * f p| ≤ K*r^3*f p := by
      let d := 1+(A x y z w i j+D x y z w i j)
      have hd : ‖B (L q)‖^2 = t^2*d := by
        rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
        simp only [B,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
          Complex.I_re, Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,hi,hj]
        unfold d A D
        linear_combination t^2 * hij
      have hd0 : 0 ≤ d := by
        by_contra! hn
        exact (not_lt.mpr (sq_nonneg ‖B (L q)‖)) (hd.symm ▸ mul_neg_of_pos_of_neg (by positivity) hn)
      have hg : g q = d^(-s/2)*f p := by
        have he (l : ℝ) (hl : 0 ≤ l) : (l^2)^(-s/2) = l^(-s) := by
          rw [← Real.rpow_natCast_mul hl]
          norm_num
          ring_nf
        simp only [g,f,if_neg hq,if_neg h0]
        rw [← he _ (norm_nonneg _), hd,Real.mul_rpow (sq_nonneg _) hd0, he t ht.le,mul_comm]
      rw [hg,← sub_mul,abs_mul]
      have hf : 0 ≤ f p := by simp [f,h0]; positivity
      rw [abs_of_nonneg hf]
      obtain ⟨h1,h2,h3⟩ := hk x y z w i j r hij hr2 hr0 hr
      exact ⟨mul_le_mul_of_nonneg_right h1 hf, mul_le_mul_of_nonneg_right h2 hf,
        mul_le_mul_of_nonneg_right h3 hf⟩
    obtain ⟨h1,h2,h3⟩ := single p h0 u v hu hv huv
    have h4 := single (rot p) (fun h => h0 (rot.injective (by simpa [rot] using h))) (u/2-b*v) (v/2+b*u)
      (by rw [mul_sub,mul_div_assoc',←hu, mul_left_comm, ←hv]; simp [L,rot]; ring_nf; rw [hb]; ring)
      (by rw [mul_add,mul_div_assoc',←hv,mul_left_comm,←hu];simp [L,rot];ring)
      (by linear_combination (u^2+v^2)*hb + huv)
    have h5 := single (rot.symm p) (fun h => h0 (rot.symm.injective (by simpa [rot] using h))) (u/2+b*v) (v/2-b*u)
      (by rw [mul_add,mul_div_assoc',←hu, mul_left_comm, ←hv]; simp [L,rot]; ring_nf; rw [hb]; ring)
      (by rw [mul_sub,mul_div_assoc',←hv,mul_left_comm,←hu];simp [L,rot];ring)
      (by linear_combination (u^2+v^2)*hb + huv)
    refine ⟨by unfold f;split <;> positivity,h1,h2,?_⟩
    have eq := congrArg (fun a => a*f p) (triple s x y z w u v b hb huv)
    simp only [abs_le] at h3 h4 h5 ⊢
    constructor <;> linarith only [eq,h3,h4.2.2,h5.2.2]
  rw [show W-(c+3*a)/16*((x-w)^2+(y+z)^2)-(c-a)/8*(x+w)^2 =
      Z B-M s x y z w * Z id by unfold W M a c;ring]
  exact result.trans (by nlinarith only [show 0 ≤ r^3 by positivity])

