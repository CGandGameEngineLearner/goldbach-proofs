import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.LocalCore

namespace X13.Start

def hom (a b : ℤ) :=
  a^6+2*a^5*b+a^4*b^2+2*a^3*b^3+6*a^2*b^4+4*a*b^5+b^6

lemma standard {x y : ℚ} (h : y^2 = x^6 + 2*x^5 + x^4 + 2*x^3 + 6*x^2 + 4*x + 1)
    (hx : x ≠ 0) (hn : x ≠ -1) :
    ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ a+b ≠ 0 ∧ IsCoprime a b ∧ hom a b = c^2 := by
  have hb : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hxm : (x.num:ℚ) = x*x.den := (div_eq_iff hb).mp x.num_div_den
  have ha : x.num ≠ 0 := by
    intro h0
    exact hx (by rw [← x.num_div_den,h0];simp)
  have hs : x.num+(x.den:ℤ) ≠ 0 := by
    intro h0
    apply hn
    apply (mul_left_cancel₀ hb)
    have he := congrArg (fun z : ℤ => (z:ℚ)) h0
    push_cast at he
    rw [hxm] at he
    linarith
  have hc : IsCoprime x.num (x.den:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact x.reduced
  have he : IsSquare ((hom x.num x.den:ℤ):ℚ) := by
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨y*x.den^3,?_⟩
    unfold hom
    push_cast
    rw [hxm]
    linear_combination -(x.den:ℚ)^6*h
  obtain ⟨c,hc'⟩ := (isSquare_iff_exists_sq _).mp (Rat.isSquare_intCast_iff.mp he)
  exact ⟨_,_,c,ha,by exact_mod_cast x.den_ne_zero,hs,hc,hc'⟩

/-- One of the three cyclic transforms has even numerator and odd denominator. -/
lemma rotate (a b c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hs : a+b ≠ 0)
    (hc : IsCoprime a b) (he : hom a b = c^2) :
    ∃ A B : ℤ, A ≠ 0 ∧ B ≠ 0 ∧ Even A ∧ Odd B ∧ IsCoprime A B ∧ hom A B = c^2 := by
  rcases Int.even_or_odd a with ea|oa
  · have ob : Odd b := by
      by_contra h
      have ed := Int.not_even_iff_odd.not.mpr h
      have hunit := hc.isRelPrime (even_iff_two_dvd.mp ea) (even_iff_two_dvd.mp (not_not.mp ed))
      norm_num [Int.isUnit_iff] at hunit
    exact ⟨a,b,ha,hb,ea,ob,hc,he⟩
  rcases Int.even_or_odd b with eb|ob
  · refine ⟨-b,a+b,neg_ne_zero.mpr hb,hs,eb.neg,oa.add_even eb,?_,?_⟩
    · simpa only [mul_one] using (hc.symm.add_mul_left_right 1).neg_left
    · unfold hom at he ⊢
      linear_combination he
  refine ⟨-(a+b),a,neg_ne_zero.mpr hs,ha,(oa.add_odd ob).neg,oa,?_,?_⟩
  · simpa only [mul_one,add_comm b a] using (hc.symm.add_mul_left_left 1).neg_left
  · unfold hom at he ⊢
    linear_combination he

lemma sign (a b c : ℤ) (ha : Even a) (hb : Odd b) (he : hom a b = c^2) :
    ∃ t e : ℤ, hom a b = t^2 ∧ t+b^3 = 2*e ∧ Odd e := by
  have ho : Odd (c^2) := by
    rw [← he,← ZMod.intCast_eq_one_iff_odd]
    unfold hom
    push_cast
    rw [ZMod.intCast_eq_zero_iff_even.mpr ha,ZMod.intCast_eq_one_iff_odd.mpr hb]
    simp
  have hco : Odd c := by
    by_contra h
    have hd : Even c := by rw [Int.even_iff];rw [Int.odd_iff] at h;omega
    exact Int.not_even_iff_odd.mpr ho (by rw [sq];exact hd.mul_right _)
  have hb3 : Odd (b^3) := hb.pow
  rw [Int.odd_iff] at hco hb3
  by_cases ht : (c+b^3) % 4 = 2
  · refine ⟨c,(c+b^3)/2,he,by omega,?_⟩
    rw [Int.odd_iff];omega
  · refine ⟨-c,(-c+b^3)/2,by rwa [neg_sq],by omega,?_⟩
    rw [Int.odd_iff];omega

lemma valuation (a : ℤ) (h0 : a ≠ 0) (ha : Even a) :
    ∃ s : ℕ, ∃ r : ℤ, Odd r ∧ a=2^(s+1)*r := by
  obtain ⟨n,m,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr h0)
  have he' : |a| = (2:ℤ)^n * (m:ℤ) := by
    rw [← Int.natCast_natAbs,he];push_cast;rfl
  have hm : Odd (m:ℤ) := by exact_mod_cast ho
  obtain ⟨r,hr,e⟩ : ∃ r : ℤ, Odd r ∧ a=2^n*r := by
    rcases le_total 0 a with hp|hp
    · exact ⟨m,hm,by rwa [abs_of_nonneg hp] at he'⟩
    · rw [abs_of_nonpos hp] at he'
      exact ⟨-m,hm.neg,by rw [mul_neg,← he',neg_neg]⟩
  cases n with
  | zero =>
    rw [pow_zero,one_mul] at e
    exact (Int.not_even_iff_odd.mpr hr (e ▸ ha)).elim
  | succ s => exact ⟨s,r,hr,e⟩

end X13.Start

namespace X13.Start

open Polynomial

noncomputable def quad (a b : ℤ) : ℤ[X] := X * (C b * X - C a)
noncomputable def slope (a b t : ℤ) : ℚ := ((t:ℚ)+b^3)/((a:ℚ)*b^2)
noncomputable def line (a b t : ℤ) : ℚ[X] := C (slope a b t) * X - 1

lemma quadForm {a b : ℤ} (hc : IsCoprime a b) : Form (quad a b) := by
  constructor
  · apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h1 := hr (0+1)
    have h2 := hr (1+1)
    rw [quad,coeff_X_mul] at h1 h2
    simp only [coeff_sub,coeff_C_mul_X,coeff_C] at h1 h2
    simp at h1 h2
    exact hc.isRelPrime h1 h2
  · unfold quad
    compute_degree!

lemma ratQuad {a b : ℤ} (hb : (b:ℚ) ≠ 0) :
    rat (quad a b) = C (b:ℚ) * (X * (X - C ((a:ℚ)/b))) := by
  have hc : C ((a:ℚ)/b) * C (b:ℚ) = C (a:ℚ) := by
    rw [← map_mul,div_mul_cancel₀ _ hb]
  simp only [rat,quad,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom]
  linear_combination X*hc

lemma root {a b t : ℤ} (ha : (a:ℚ) ≠ 0) (hb : (b:ℚ) ≠ 0) (he : hom a b = t^2) :
    (F - line a b t^2).IsRoot ((a:ℚ)/b) := by
  have hl : slope a b t * ((a:ℚ)/b) - 1 = (t:ℚ)/(b:ℚ)^3 := by
    unfold slope
    field_simp
    ring
  have ht := congrArg (fun z : ℤ => (z:ℚ)) he
  unfold hom at ht
  push_cast at ht
  simp [F,line,IsRoot,hl]
  field_simp
  linear_combination ht

lemma pair {a b t : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : IsCoprime a b) (he : hom a b = t^2) :
    Pair (quad a b) (line a b t) := by
  have haq : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  have hbq : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have hz : (a:ℚ)/b ≠ 0 := div_ne_zero haq hbq
  have hco : IsCoprime X (X - C ((a:ℚ)/b)) := by
    simpa using (isCoprime_X_sub_C_of_isUnit_sub (a:=0) (b:=(a:ℚ)/b)
      (isUnit_iff_ne_zero.mpr (by simp [hz])))
  have h0 : X ∣ F - line a b t^2 := by
    have hv : X - C 0 ∣ F - line a b t^2 := by
      rw [dvd_iff_isRoot]
      norm_num [F,line,IsRoot]
    simpa using hv
  obtain ⟨w,hw⟩ := hco.mul_dvd h0 (dvd_iff_isRoot.mpr (root haq hbq he))
  have heq : F - line a b t^2 = rat (quad a b) * (C ((b:ℚ)⁻¹)*w) := by
    have hh : C (b:ℚ) * C ((b:ℚ)⁻¹) = 1 := by
      rw [← map_mul,mul_inv_cancel₀ hbq,map_one]
    rw [ratQuad hbq,hw]
    linear_combination -X*(X-C ((a:ℚ)/b))*w*hh
  refine ⟨quadForm hc,by unfold line; compute_degree!,_,?_,heq⟩
  have hd : (rat (quad a b)).natDegree = 2 := by
    rw [ratQuad hbq,natDegree_C_mul hbq,natDegree_mul X_ne_zero (X_sub_C_ne_zero _),
      natDegree_X,natDegree_X_sub_C]
  by_cases hq : C ((b:ℚ)⁻¹) * w = 0
  · simp [hq]
  have h₁ : rat (quad a b) ≠ 0 := by intro h; simp [h] at hd
  have h₂ : (F - line a b t^2).natDegree ≤ 6 := by
    unfold F line
    compute_degree!
  rw [heq,natDegree_mul h₁ hq,hd] at h₂
  omega

end X13.Start

namespace X13

open Polynomial

namespace Start

noncomputable def aux (e k : ℤ) (s : ℕ) : ℤ[X] :=
  C e * X - C (k*2^s) * (X^3+X^2+C 2)

/-- The coefficient of degree one survives modulo two. -/
lemma distinct {a b e k : ℤ} {s : ℕ} (ha : Even a) (hb : Odd b) (he : Odd e) :
    ¬ ∃ l : (ZMod 2)[X], l.natDegree ≤ 1 ∧ red2 (aux e k s) = red2 (quad a b)*l := by
  rintro ⟨l,_,hl⟩
  have hq : red2 (quad a b) = X^2 := by
    simp only [red2,quad,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,
      Polynomial.map_C,Int.coe_castRingHom,ZMod.intCast_eq_zero_iff_even.mpr ha,
      ZMod.intCast_eq_one_iff_odd.mpr hb]
    simp [sq]
  rw [hq] at hl
  have hd : X^2 ∣ red2 (aux e k s) := ⟨l,hl⟩
  have hx := X_pow_dvd_iff.mp hd 1 (by decide)
  have hm : (aux e k s).coeff 1 = e := by
    simp only [aux,coeff_sub,coeff_C_mul,coeff_add,coeff_X_pow,coeff_C]
    simp
  rw [red2,coeff_map,hm] at hx
  change (e : ZMod 2) = 0 at hx
  rw [ZMod.intCast_eq_one_iff_odd.mpr he] at hx
  exact one_ne_zero hx

lemma disk {a b t e r : ℤ} {s : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ea : Even a) (ob : Odd b) (he : t+b^3 = 2*e) (oe : Odd e) (hr : Odd r)
    (hs : a=2^(s+1)*r) : Disk (quad a b) (line a b t) s := by
  let k := r*b^2
  have hk : Odd k := hr.mul ob.pow
  have hd : (aux e k s).natDegree ≤ 3 := by unfold aux; compute_degree!
  refine ⟨k,aux e k s,0,hk,hd,by simp,?_,distinct ea ob oe⟩
  have haq : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  have hbq : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have hcb : (k:ℚ)*2^s*slope a b t = e := by
    have hh : k * 2^s * (t + b^3) = e * (a * b^2) := by
      unfold k
      rw [he,hs,pow_succ]
      ring
    unfold slope
    rw [← mul_div_assoc,div_eq_iff (mul_ne_zero haq (pow_ne_zero _ hbq))]
    exact_mod_cast hh
  have hm : C ((k:ℚ)*2^s) * C (slope a b t) = C (e:ℚ) := by
    rw [← map_mul,hcb]
  simp only [rat,aux,line,g,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Polynomial.map_pow,Polynomial.map_add,Int.coe_castRingHom,mul_zero,add_zero]
  push_cast
  rw [show C (2:ℚ) = 2 by
    rw [← one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]
  linear_combination -X*hm

end Start

theorem initial {x y : ℚ} (h : y^2 = x^6 + 2*x^5 + x^4 + 2*x^3 + 6*x^2 + 4*x + 1)
    (hx : x ≠ 0) (hn : x ≠ -1) :
    ∃ (u : ℤ[X]) (v : ℚ[X]) (s : ℕ), Pair u v ∧ Disk u v s := by
  obtain ⟨m,n,c,hm,hn',hs,hc,he⟩ := Start.standard h hx hn
  obtain ⟨a,b,ha,hb,ea,ob,hab,hc'⟩ := Start.rotate m n c hm hn' hs hc he
  obtain ⟨t,e,ht,he',oe⟩ := Start.sign a b c ea ob hc'
  obtain ⟨s,r,hr,hv⟩ := Start.valuation a ha ea
  exact ⟨_,_,s,Start.pair ha hb hab ht,Start.disk ha hb ea ob he' oe hr hv⟩

end X13
