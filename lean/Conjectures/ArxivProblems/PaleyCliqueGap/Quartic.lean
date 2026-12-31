import Mathlib

/-!
A height argument for a monic quartic over a finite field. The entire
recursion is carried out with primitive pairs of univariate polynomials.
-/

noncomputable section
namespace PaleyQuartic

open Polynomial

section Identities

variable {R : Type*} [CommRing R]

/-- Translate a simple root of the quartic to the origin. -/
def form (a b c t : R) : R := t^4 + c*t^3 + b*t^2 + a*t

def D (a x u v : R) : R := (a*v-u*x)^2

def E (a b c x u v : R) : R :=
  a*u*(a*v+u*x+2*b*x*v) + a*c*(a*v+u*x)*x*v + 2*a^2*x^2*v^2

def G (a b c x u v : R) : R :=
  (a*u-a*c*x*v)^2 - 4*a^2*(a*v+u*x+b*x*v)*x*v

/-- The homogenized relation, symmetric in its last two pairs. -/
def Rel (a b c x u v r s : R) : Prop :=
  D a x u v*r^2 - 2*E a b c x u v*r*s + G a b c x u v*s^2 = 0

theorem Rel.transpose {a b c x u v r s : R} (h : Rel a b c x u v r s) :
    Rel a b c x r s u v := by
  unfold Rel D E G at *
  linear_combination h

lemma discriminant (a b c x y : R) :
    E a b c x a y ^ 2 - D a x a y * G a b c x a y =
      4*a^4*form a b c x*form a b c y := by
  unfold D E G form
  ring

lemma diagonal (a b c x : R) : E a b c x a x = 2*a^2*form a b c x := by
  unfold E form
  ring

end Identities

section Primitive

variable {R : Type*} [CommRing R]

/-- A squared Bezout identity factors at either coordinate axis too. -/
lemma other_factor {d e g r s : R} (hz : IsCoprime r s)
    (h : d*r^2 - e*r*s + g*s^2 = 0) :
    ∃ u v : R, d = s*v ∧ e = r*v + s*u ∧ g = r*u := by
  obtain ⟨x,y,he⟩ := hz
  have h1 : (x*r+y*s)^2 = 1 := by rw [he,one_pow]
  refine ⟨g*(2*x*y*s+x^2*r)+y^2*(e*s-d*r), d*(2*x*y*r+y^2*s)+x^2*(e*r-g*s), ?_, ?_, ?_⟩
  · linear_combination x^2*h - d*h1
  · linear_combination -2*x*y*h - e*h1
  · linear_combination y^2*h - g*h1

variable {u v r s : R}

lemma factor_rel {d e g : R}
    (hD : d = s*v) (hE : e = r*v + s*u) (hG : g = r*u) :
    d*u^2 - e*u*v + g*v^2 = 0 := by
  rw [hD,hE,hG]
  ring

lemma primitive_nonzero (h : IsCoprime u v) [Nontrivial R] : u ≠ 0 ∨ v ≠ 0 := by
  by_contra! h'
  obtain ⟨x,y,he⟩ := h
  simp [h'.1,h'.2] at he

end Primitive

variable {K : Type*} [Field K] {a b c x u v r s : K[X]}

def ht (u v : K[X]) : ℕ := max u.natDegree v.natDegree

lemma primitive_pair (h : u ≠ 0 ∨ v ≠ 0) :
    ∃ f U V : K[X], f ≠ 0 ∧ u = f*U ∧ v = f*V ∧ IsCoprime U V := by
  classical
  let f := EuclideanDomain.gcd u v
  have hf : f ≠ 0 := fun hz =>
    (not_and_or.mpr h) (EuclideanDomain.gcd_eq_zero_iff.mp hz)
  obtain ⟨U,hU⟩ := EuclideanDomain.gcd_dvd_left u v
  obtain ⟨V,hV⟩ := EuclideanDomain.gcd_dvd_right u v
  refine ⟨f,U,V,hf,hU,hV,EuclideanDomain.gcdA u v,EuclideanDomain.gcdB u v,?_⟩
  apply mul_left_cancel₀ hf
  rw [mul_one]
  calc
    _ = EuclideanDomain.gcdA u v * (f*U) + EuclideanDomain.gcdB u v * (f*V) := by ring
    _ = f := by
      change u = f*U at hU
      change v = f*V at hV
      rw [← hU,← hV,mul_comm _ u,mul_comm _ v]
      exact (EuclideanDomain.gcd_eq_gcd_ab u v).symm

lemma reduce_rel {f : K[X]} (hf : f ≠ 0)
    (hr : Rel a b c x u v (f*r) (f*s)) : Rel a b c x u v r s := by
  unfold Rel at *
  apply (mul_eq_zero.mp (show f^2 * _ = 0 from ?_)).resolve_left (pow_ne_zero 2 hf)
  linear_combination hr


private lemma cross_height {n : ℕ} (hr : r ≠ 0) (hv : v ≠ 0)
    (h₀ : (s*v).natDegree ≤ n) (h₁ : (r*v+s*u).natDegree ≤ n)
    (h₂ : (r*u).natDegree ≤ n) : r.natDegree + v.natDegree ≤ n := by
  by_cases h : (s*u).natDegree < (r*v).natDegree
  · rwa [natDegree_add_eq_left_of_natDegree_lt h, natDegree_mul hr hv] at h₁
  rw [natDegree_mul hr hv] at h
  by_cases hn : s*u = 0
  · rw [hn,natDegree_zero] at h
    omega
  have hs := left_ne_zero_of_mul hn
  have hu := right_ne_zero_of_mul hn
  rw [natDegree_mul hs hu] at h
  rw [natDegree_mul hs hv] at h₀
  rw [natDegree_mul hr hu] at h₂
  omega

private lemma attains (h : r ≠ 0 ∨ s ≠ 0) :
    r ≠ 0 ∧ ht r s = r.natDegree ∨ s ≠ 0 ∧ ht r s = s.natDegree := by
  unfold ht
  rcases eq_or_ne r 0 with he|hr
  · right
    exact ⟨h.resolve_left (not_not.mpr he),by simp [he]⟩
  rcases eq_or_ne s 0 with he|hs
  · left
    exact ⟨hr,by simp [he]⟩
  rcases le_total r.natDegree s.natDegree with hl|hl
  · exact Or.inr ⟨hs,max_eq_right hl⟩
  · exact Or.inl ⟨hr,max_eq_left hl⟩

lemma factor_height {n : ℕ} (hz : r ≠ 0 ∨ s ≠ 0) (hy : u ≠ 0 ∨ v ≠ 0)
    (h₀ : (s*v).natDegree ≤ n) (h₁ : (r*v+s*u).natDegree ≤ n)
    (h₂ : (r*u).natDegree ≤ n) : ht r s + ht u v ≤ n := by
  rcases attains hz with ⟨hr,h⟩|⟨hs,h⟩ <;> rw [h]
  · rcases attains hy with ⟨hu,k⟩|⟨hv,k⟩ <;> rw [k]
    · rwa [natDegree_mul hr hu] at h₂
    · exact cross_height hr hv h₀ h₁ h₂
  · rcases attains hy with ⟨hu,k⟩|⟨hv,k⟩ <;> rw [k]
    · exact cross_height hs hu h₂ (by rwa [add_comm]) h₀
    · rwa [natDegree_mul hs hv] at h₀

lemma ht_scale {f : K[X]} (hf : f ≠ 0) (h : IsCoprime u v) :
    ht (f*u) (f*v) = f.natDegree + ht u v := by
  apply le_antisymm
  · unfold ht
    exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
  · unfold ht
    rcases attains (primitive_nonzero h) with ⟨hu,he⟩|⟨hv,he⟩
    · change max _ _ = _ at he
      rw [he,← natDegree_mul hf hu]; exact le_max_left _ _
    · change max _ _ = _ at he
      rw [he,← natDegree_mul hf hv]; exact le_max_right _ _


lemma coefficient_height (ha : a.natDegree = 0) (hb : b.natDegree = 0)
    (hc : c.natDegree = 0) (hx : x.natDegree ≤ 1) (u v : K[X]) :
    (D a x u v).natDegree ≤ 2 + 2 * ht u v ∧
    (2 * E a b c x u v).natDegree ≤ 2 + 2 * ht u v ∧
    (G a b c x u v).natDegree ≤ 2 + 2 * ht u v := by
  unfold D E G ht
  refine ⟨?_,?_,?_⟩ <;> compute_degree! <;> omega

lemma nonsingular (ha : a ≠ 0) (h2 : (2 : K[X]) ≠ 0)
    (hf : form a b c x ≠ 0) (h : IsCoprime u v) (hD : D a x u v = 0) :
    2 * E a b c x u v ≠ 0 := by
  have he : a*v = u*x := sub_eq_zero.mp (sq_eq_zero_iff.mp hD)
  have hu : u ≠ 0 := by
    intro hu
    rw [hu, zero_mul] at he
    exact (primitive_nonzero h).elim (fun e => e hu)
      (fun e => mul_ne_zero ha e he)
  have he' : E a b c x u v = 2*u^2*form a b c x := by
    calc
      _ = a*u*(a*v+u*x) + 2*b*x*u*(a*v) + c*(a*v+u*x)*x*(a*v) + 2*x^2*(a*v)^2 := by
        unfold E
        ring
      _ = _ := by rw [he]; unfold form; ring
  rw [he']
  exact mul_ne_zero h2 (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ hu)) hf)


theorem advance (ha : a.natDegree = 0) (hb : b.natDegree = 0)
    (hc : c.natDegree = 0) (hx : x.natDegree ≤ 1)
    (ha' : a ≠ 0) (h2 : (2 : K[X]) ≠ 0) (hf : form a b c x ≠ 0)
    (hu : IsCoprime u v) (hr : IsCoprime r s) (he : Rel a b c x u v r s) :
    ∃ U V : K[X], IsCoprime U V ∧ Rel a b c x U V u v ∧
      ht r s + ht U V ≤ 2 + 2*ht u v := by
  obtain ⟨r',s',hD,hE,hG⟩ := other_factor hr he
  have hn : r' ≠ 0 ∨ s' ≠ 0 := by
    by_contra! hz
    rw [hz.2,mul_zero] at hD
    exact nonsingular ha' h2 hf hu hD (by rw [hE,hz.1,hz.2]; simp)
  obtain ⟨hd,hh,hg⟩ := coefficient_height ha hb hc hx u v
  rw [hD] at hd
  rw [hE] at hh
  rw [hG] at hg
  have hhr := factor_height (primitive_nonzero hr) hn hd hh hg
  have he' : Rel a b c x u v r' s' := factor_rel hD hE hG
  obtain ⟨f,U,V,hf',rfl,rfl,hUV⟩ := primitive_pair hn
  rw [ht_scale hf' hUV] at hhr
  exact ⟨U,V,hUV,(reduce_rel hf' he').transpose,by omega⟩

/-- An n-step height estimate. Induction needs no choice of an infinite orbit. -/
theorem height (ha : a.natDegree = 0) (hb : b.natDegree = 0)
    (hc : c.natDegree = 0) (hx : x.natDegree ≤ 1)
    (ha' : a ≠ 0) (h2 : (2 : K[X]) ≠ 0) (hf : form a b c x ≠ 0)
    (hu : IsCoprime u v) (hr : IsCoprime r s) (he : Rel a b c x u v r s) (n : ℕ) :
    n*ht r s ≤ (n+1)*ht u v + n*(n+1) := by
  induction n generalizing u v r s with
  | zero => simp
  | succ n ih =>
    obtain ⟨U,V,hUV,hR,hH⟩ := advance ha hb hc hx ha' h2 hf hu hr he
    have hi := ih hUV hu hR
    have := Nat.mul_le_mul_left (n+1) hH
    linarith

end PaleyQuartic
end

/-!
# Character-sum bound in the absence of rational roots
The initial denominator retains two copies of each positive point, while
the numerator has two extra degrees at infinity.
-/

noncomputable section
namespace PaleyQuartic
open Polynomial Finset
variable {K : Type*} [Field K] {a b c r : K} {q h : ℕ}

lemma degree_form (a b c r : K) :
    (form (C a) (C b) (C c) (X-C r)).natDegree = 4 ∧
    (form (C a) (C b) (C c) (X-C r)).Monic := by
  let z := X - C r
  have hz : z.natDegree = 1 := natDegree_X_sub_C r
  have hd : (z^4).natDegree = 4 := by rw [natDegree_pow,hz,mul_one]
  have hl : (C c*z^3+(C b*z^2+C a*z)).natDegree < (z^4).natDegree := by
    rw [hd]
    compute_degree!; omega
  rw [form, add_assoc, add_assoc]
  exact ⟨(natDegree_add_eq_left_of_natDegree_lt hl).trans hd,
    ((monic_X_sub_C r).pow 4).add_of_left (degree_lt_degree hl)⟩

def initial (a b c t x y : K[X]) (h : ℕ) :=
  E a b c x a y + 2*a^2*t^(h+1)

lemma base_rel {a b c x y : K[X]} (hh : 2*h+1 = q)
    (hF : form a b c y = form a b c x ^ q) :
    Rel a b c x a y (initial a b c (form a b c x) x y h) (D a x a y) := by
  have he : (2*a^2*(form a b c x)^(h+1))^2 =
      E a b c x a y^2 - D a x a y * G a b c x a y := by
    rw [discriminant, hF, mul_pow, ← pow_mul, show (h+1)*2 = q+1 by omega, pow_succ]
    ring
  unfold Rel initial
  linear_combination D a x a y * he

lemma degree_initial (h2 : (2:K) ≠ 0) (ha : a ≠ 0)
    (hh : 2*h+1=q) (hq : 1 < q) (b c r : K) :
    2*q+2 ≤ (initial (C a) (C b) (C c) (form (C a) (C b) (C c) (X-C r))
        (X-C r) (X^q-C r) h).natDegree := by
  let x := X-C r
  let y := X^q-C r
  let f := form (C a) (C b) (C c) x
  let n := 2*q+2
  have hx : x.natDegree = 1 := natDegree_X_sub_C r
  have hy : y.natDegree = q := natDegree_X_pow_sub_C r
  have ht : (x^2*y^2).natDegree = n := by
    rw [natDegree_mul (by exact ((monic_X_sub_C r).pow 2).ne_zero)
      (by exact ((monic_X_pow_sub_C r (by omega : q ≠ 0)).pow 2).ne_zero),
      natDegree_pow,natDegree_pow,hx,hy]
    unfold n; omega
  have ht' : (x^2*y^2).Monic :=
    ((monic_X_sub_C r).pow 2).mul ((monic_X_pow_sub_C r (by omega : q ≠ 0)).pow 2)
  have hf : f.Monic := (degree_form a b c r).2
  have hf' : (f^(h+1)).natDegree = n := by
    have he : f.natDegree = 4 := (degree_form a b c r).1
    rw [natDegree_pow,he]; unfold n; omega
  let tail := C a*C a*(C a*y+C a*x+2*C b*x*y)+C a*C c*(C a*y+C a*x)*x*y
  have hl : tail.natDegree < n := by
    unfold tail n
    compute_degree!; omega
  by_contra! hlt
  have eq : initial (C a) (C b) (C c) f x y h =
      tail + C (2*a^2)*(x^2*y^2) + C (2*a^2)*f^(h+1) := by
    unfold initial E tail
    rw [map_mul,map_ofNat,map_pow]
    ring
  change (initial (C a) (C b) (C c) f x y h).natDegree < n at hlt
  have hz := coeff_eq_zero_of_natDegree_lt hlt
  have ht₂ := ht'.coeff_natDegree
  have hf₂ := (hf.pow (h+1)).coeff_natDegree
  rw [ht] at ht₂
  rw [hf'] at hf₂
  rw [eq,coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt hl,zero_add,
    coeff_C_mul,coeff_C_mul,ht₂,hf₂,mul_one,← two_mul] at hz
  exact mul_ne_zero h2 (mul_ne_zero h2 (pow_ne_zero 2 ha)) hz


lemma denominator_height {f U V : K[X]} {T : Finset K}
    (hq : 1 < q) (ha : a ≠ 0)
    (hV : D (C a) (X-C r) (C a) (X^q-C r) = f*V)
    (hU : 2*q+2 ≤ (f*U).natDegree)
    (hT : ∀ t ∈ T, t^q = t ∧ (f*U).eval t ≠ 0) :
    2*T.card+2 ≤ ht U V := by
  classical
  have hD : D (C a) (X-C r) (C a) (X^q-C r) = (C a * (X^q-X))^2 := by
    unfold D
    ring
  rw [hD] at hV
  have hv : f*V ≠ 0 := by
    rw [← hV]
    exact pow_ne_zero 2 (mul_ne_zero (C_ne_zero.mpr ha) (X_pow_sub_X_ne_zero hq))
  have hd := congrArg natDegree hV
  have v0 := right_ne_zero_of_mul hv
  rw [natDegree_pow, natDegree_C_mul ha, natDegree_X_pow_sub_X hq,
    natDegree_mul (left_ne_zero_of_mul hv) v0] at hd
  have hp : ∏ t ∈ T, (X-C t)^2 ∣ V := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact (pairwise_coprime_X_sub_C (s := id) Function.injective_id hij).pow
    intro t ht
    obtain ⟨hx,hn⟩ := hT t ht
    have hcop : IsCoprime (X-C t) f := by
      apply (irreducible_X_sub_C t).coprime_iff_not_dvd.mpr
      intro h
      have hz : f.eval t = 0 := dvd_iff_isRoot.mp h
      exact hn (by rw [eval_mul,hz,zero_mul])
    apply hcop.pow_left.dvd_of_dvd_mul_left
    rw [← hV]
    apply pow_dvd_pow_of_dvd
    apply dvd_mul_of_dvd_right
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X]
    exact sub_eq_zero.mpr hx
  have hle := natDegree_le_of_dvd hp v0
  rw [natDegree_prod T _ (fun i _ => pow_ne_zero 2 (X_sub_C_ne_zero i))] at hle
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one,sum_const,smul_eq_mul] at hle
  have hm : 2*q+2 ≤ f.natDegree + U.natDegree := hU.trans natDegree_mul_le
  unfold ht
  omega


/-- A Stepanov-free estimate for a quartic norm on rational arguments.
Only the quartic itself has to descend, not its chosen simple root. -/
theorem count {T : Finset K} (h2 : (2:K) ≠ 0) (ha : a ≠ 0)
    (hq : 1 < q) (hh : 2*h+1 = q)
    (hF : form (C a) (C b) (C c) (X^q-C r) = form (C a) (C b) (C c) (X-C r)^q)
    (hT : ∀ t ∈ T, t^q = t ∧ form a b c (t-r)^h = 1) (n : ℕ) :
    n*(2*T.card+1) ≤ q+n*q+n^2 := by
  let x := X-C r
  let y := X^q-C r
  let f := form (C a) (C b) (C c) x
  let R := initial (C a) (C b) (C c) f x y h
  have hr : 2*q+2 ≤ R.natDegree := degree_initial h2 ha hh hq b c r
  have hr0 : R ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < R.natDegree)
  have he : Rel (C a) (C b) (C c) x (C a) y R (D (C a) x (C a) y) := base_rel hh hF
  obtain ⟨k,U,V,hk,hU,hV,hUV⟩ := primitive_pair
    (Or.inl hr0 : R ≠ 0 ∨ D (C a) x (C a) y ≠ 0)
  have hD : 2*T.card+2 ≤ ht U V := by
    apply denominator_height (T := T) hq ha hV (hU ▸ hr)
    intro t ht
    obtain ⟨hx,hf⟩ := hT t ht
    refine ⟨hx,?_⟩
    rw [← hU]
    have he' : (E (C a) (C b) (C c) x (C a) y).eval t = 2*a^2*form a b c (t-r) := by
      rw [← diagonal]
      simp [E,x,y,hx]
    have hft : f.eval t = form a b c (t-r) := by simp [f,x,form]
    have hne : form a b c (t-r) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hf
      exact zero_ne_one hf
    unfold R initial
    simp only [eval_add,he',eval_mul,eval_pow,eval_C,hft,eval_ofNat]
    rw [pow_succ _ h,hf,one_mul,← two_mul]
    exact mul_ne_zero h2 (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ ha)) hne)
  rw [hU,hV] at he
  have hc : IsCoprime (C a) y :=
    ⟨C a⁻¹,0,by rw [zero_mul,add_zero,← map_mul,inv_mul_cancel₀ ha,map_one]⟩
  have h2' : (2:K[X]) ≠ 0 := by
    have hn : C (2:K) ≠ 0 := C_ne_zero.mpr h2
    rwa [map_ofNat] at hn
  have hbound := height (natDegree_C a) (natDegree_C b) (natDegree_C c)
    (natDegree_X_sub_C r).le (C_ne_zero.mpr ha) h2'
    (degree_form a b c r).2.ne_zero hc hUV (reduce_rel hk he) n
  have hq' : ht (C a) y = q := by
    rw [PaleyQuartic.ht,natDegree_C,natDegree_X_pow_sub_C,zero_max]
  rw [hq'] at hbound
  linarith [Nat.mul_le_mul_left n hD]


/-- Rounding the test parameter upward costs nothing for an even trace. -/
lemma root_bound {M : ℕ} (hh : 2*h+1=q)
    (hall : ∀ n : ℕ, n*(2*M+1) ≤ q+n*q+n^2) :
    2*M+1 ≤ q+2*Nat.sqrt q := by
  let n := Nat.sqrt q + 1
  have hq : q < n^2 := by
    simpa only [n,pow_two] using Nat.lt_succ_sqrt q
  by_contra! hn
  have ht : q+2*n ≤ 2*M+1 := by unfold n; omega
  linarith [Nat.mul_le_mul_left n ht, hall n]


lemma factored {R : Type*} [CommRing R] (r s u v z : R) :
    form ((r-s)*(r-u)*(r-v))
      ((r-s)*(r-u)+(r-s)*(r-v)+(r-u)*(r-v))
      (r-s+(r-u)+(r-v)) (z-r) = ((z-r)*(z-s))*((z-u)*(z-v)) := by
  unfold form
  ring

/-- The sharp upper trace bound with both points at infinity accounted for.
Only one of the four roots must be simple. -/
theorem hasse {T : Finset K} {v w : K} (h2 : (2:K) ≠ 0)
    (hq : 1 < q) (hh : 2*h+1 = q)
    (hpow : ∀ t : K, (X-C t)^q = X^q-C (t^q))
    (hv : (v^q)^q = v) (hw : (w^q)^q = w)
    (hv₁ : v ≠ v^q) (hv₂ : v ≠ w) (hv₃ : v ≠ w^q)
    (hT : ∀ t ∈ T, t^q = t ∧ (((t-v)*(t-v^q))*((t-w)*(t-w^q)))^h = 1) :
    2*T.card+1 ≤ q+2*Nat.sqrt q := by
  let a := (v-v^q)*(v-w)*(v-w^q)
  let b := (v-v^q)*(v-w)+(v-v^q)*(v-w^q)+(v-w)*(v-w^q)
  let c := v-v^q+(v-w)+(v-w^q)
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hv₁)
    (sub_ne_zero.mpr hv₂)) (sub_ne_zero.mpr hv₃)
  have fac (z : K[X]) : form (C a) (C b) (C c) (z-C v) =
      ((z-C v)*(z-C (v^q)))*((z-C w)*(z-C (w^q))) := by
    unfold a b c
    simp only [map_mul,map_add,map_sub]
    exact factored _ _ _ _ _
  apply root_bound hh
  refine count (r := v) (b := b) (c := c) h2 ha hq hh ?_ ?_
  · rw [fac,fac,mul_pow,mul_pow,mul_pow,hpow,hpow,hpow,hpow,hv,hw]
    ring
  · intro t ht
    obtain ⟨h₁,h₂⟩ := hT t ht
    refine ⟨h₁,?_⟩
    unfold a b c
    rwa [factored]

theorem shifted_pow {p e : ℕ} [Fact p.Prime] [CharP K p] (t : K) :
    (X-C t)^(p^e) = X^(p^e)-C (t^(p^e)) := by
  rw [map_pow]
  simpa only [iterateFrobenius_def] using map_sub (iterateFrobenius K[X] p e) X (C t)

end PaleyQuartic
end

/-!
# Characters on a rational line
Positive neighbors of an exterior point inject into the nonidentity
(h+1)-st roots of unity by a fractional linear map. No choice of generator
or matrix model of the quadratic extension is needed.
-/

noncomputable section
namespace PaleyNeighbors
open Finset Polynomial

variable {K : Type*} [Field K] {q h : ℕ} {v w t : K} {T : Finset K}

def positive (q h : ℕ) (v t : K) : Prop :=
  (t - v)^(h+1) = (t-v^q)^(h+1)

def sign (q h : ℕ) (v t : K) : ℤ := by
  classical
  exact if positive q h v t then 1 else -1

lemma sign_one (hp : positive q h v t) : sign q h v t = 1 := by
  simp [sign,hp]

lemma sign_cases (q h : ℕ) (v t : K) :
    sign q h v t = 1 ∨ sign q h v t = -1 := by
  unfold sign
  split <;> simp

structure Base (T : Finset K) (q h : ℕ) : Prop where
  half : 2*h+1 = q
  size : T.card = q
  fix : ∀ x, x ∈ T ↔ x^q = x
  sub : ∀ x y : K, (x-y)^q = x^q - y^q

lemma distinct (B : Base T q h) (ht : t ∈ T) (hv : v ≠ v^q) : t ≠ v := by
  rintro rfl
  exact hv ((B.fix t).mp ht).symm

/-- The missing value one in the circle parametrization saves one root. -/
lemma few_positive (B : Base T q h) (hv : v ≠ v^q) :
    ∀ S ⊆ T, (∀ t ∈ S, positive q h v t) → S.card ≤ h := by
  classical
  intro S hs hp
  let f (t : K) := (t-v^q)/(t-v)
  have hn (t : K) (ht : t ∈ S) := sub_ne_zero.mpr (distinct B (hs ht) hv)
  have hf : Set.InjOn f ↑S := by
    intro t ht u hu he
    have hm : (t-v^q)*(u-v) = (u-v^q)*(t-v) :=
      (div_eq_div_iff (hn _ ht) (hn _ hu)).mp he
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (t-u)*(v-v^q) = 0 from ?_)).resolve_right (sub_ne_zero.mpr hv)
    linear_combination -hm
  have ho : 1 ∉ S.image f := by
    intro hmem
    obtain ⟨t,ht,he⟩ := mem_image.mp hmem
    have := (div_eq_one_iff_eq (hn t ht)).mp he
    apply hv
    linear_combination this
  let P : K[X] := X^(h+1)-C 1
  have he (z : K) (hz : z ∈ insert 1 (S.image f)) : P.eval z = 0 := by
    rcases mem_insert.mp hz with rfl|hz
    · simp [P]
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    rw [show P = X^(h+1)-C 1 from rfl, eval_sub,eval_C,eval_pow,eval_X,sub_eq_zero]
    unfold f
    rw [div_pow, ← hp t ht, div_self (pow_ne_zero _ (hn t ht))]
  by_contra! hgt
  have hP : P ≠ 0 := (monic_X_pow_sub_C 1 (by omega : h+1 ≠ 0)).ne_zero
  apply hP
  have hi : Function.Injective ((↑) : ↥(insert (1:K) (S.image f)) → K) := Subtype.val_injective
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi (fun t => he _ t.2) ?_
  simpa only [Fintype.card_coe,card_insert_of_notMem ho,card_image_of_injOn hf,
      P,natDegree_X_pow_sub_C] using Nat.succ_lt_succ hgt

lemma sign_sum (B : Base T q h) (hv : v ≠ v^q) :
    ∑ t ∈ T, sign q h v t ≤ -1 := by
  classical
  let S := T.filter (positive q h v)
  have hc : S.card ≤ h := few_positive B hv S (filter_subset _ _)
    (fun _ hi => (mem_filter.mp hi).2)
  have eq (t : K) : sign q h v t = (if positive q h v t then (2:ℤ) else 0) - 1 := by
    unfold sign
    split <;> norm_num
  simp only [eq,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change (S.card:ℤ)*2 - T.card ≤ -1
  have := B.half
  have := B.size
  omega


lemma split_norm {x y : K} (hh : 2*h+1=q) (hn : x ≠ 0) (hx : x^q = y) (hy : y^q = x) :
    (x*y)^h * (x*y)^h = 1 ∧ ((x*y)^h = 1 ↔ x^(h+1) = y^(h+1)) := by
  have e1 : (x*y)^h * x^(h+1) = y^(h+1) := by
    rw [mul_pow,mul_right_comm,← pow_add,show h+(h+1) = q by omega,hx,pow_succ']
  have e2 : (x*y)^h * y^(h+1) = x^(h+1) := by
    rw [mul_pow,mul_assoc,← pow_add,show h+(h+1) = q by omega,hy,pow_succ]
  have hd := pow_ne_zero (h+1) hn
  refine ⟨mul_right_cancel₀ hd ?_,?_⟩
  · rw [mul_assoc,e1,e2,one_mul]
  · constructor
    · intro he; rwa [he,one_mul] at e1
    · intro he; apply mul_right_cancel₀ hd; rw [e1,one_mul,he]

lemma norm_sign (B : Base T q h) (ht : t ∈ T)
    (hv : v ≠ v^q) (hv' : (v^q)^q = v) :
    ((t-v)*(t-v^q))^h = (sign q h v t : K) := by
  have he := (B.fix t).mp ht
  obtain ⟨h1,h2⟩ := split_norm (y := t-v^q) B.half (sub_ne_zero.mpr (distinct B ht hv))
    (by rw [B.sub,he]) (by rw [B.sub,he,hv'])
  change _ ↔ positive q h v t at h2
  by_cases hp : positive q h v t
  · rw [h2.mpr hp,sign_one hp,Int.cast_one]
  simp only [sign,ite_eq_right hp,Int.cast_neg,Int.cast_one]
  rw [← sq] at h1
  exact (sq_eq_one_iff.mp h1).resolve_left (mt h2.mp hp)

lemma correlation (B : Base T q h) (h2 : (2:K) ≠ 0) (hq : 1 < q)
    (hpow : ∀ t : K, (X-C t)^q = X^q-C (t^q))
    (hv : v ≠ v^q) (hv' : (v^q)^q = v) (hw : w ≠ w^q) (hw' : (w^q)^q = w)
    (hne : v ≠ w) (hne' : v ≠ w^q) :
    ∑ t ∈ T, sign q h v t * sign q h w t ≤ 2*(Nat.sqrt q:ℤ) - 1 := by
  classical
  let P (t : K) := sign q h v t * sign q h w t
  let S := T.filter (fun t => P t = 1)
  have hS : 2*S.card+1 ≤ q + 2*Nat.sqrt q := by
    apply PaleyQuartic.hasse (v := v) (w := w) h2 hq B.half hpow hv' hw' hv hne hne'
    intro t ht
    obtain ⟨hT,he⟩ := mem_filter.mp ht
    refine ⟨(B.fix t).mp hT,?_⟩
    rw [mul_pow,norm_sign B hT hv hv',norm_sign B hT hw hw',← Int.cast_mul]
    change P t = 1 at he
    rw [show sign q h v t * sign q h w t = 1 from he,Int.cast_one]
  have he (t : K) : sign q h v t * sign q h w t =
      (if P t = 1 then (2:ℤ) else 0) - 1 := by
    unfold P
    rcases sign_cases q h v t with h₁|h₁ <;>
      rcases sign_cases q h w t with h₂|h₂ <;> norm_num [h₁,h₂]
  simp only [he,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change (S.card:ℤ)*2 - T.card ≤ _
  have := B.size
  omega


variable {A : Finset K}

/-- Two nonconjugate exterior neighbors give the first, uniform cutoff. -/
theorem two_neighbors (B : Base T q h) (h2 : (2:K) ≠ 0) (hq : 1 < q)
    (hpow : ∀ t : K, (X-C t)^q = X^q-C (t^q))
    (hv : v ≠ v^q) (hv' : (v^q)^q = v) (hw : w ≠ w^q) (hw' : (w^q)^q = w)
    (hne : v ≠ w) (hne' : v ≠ w^q)
    (hA : A ⊆ T) (hN : ∀ t ∈ A, positive q h v t ∧ positive q h w t) :
    4*A.card + 3 ≤ q+2*Nat.sqrt q := by
  let f (t : K) := (1+sign q h v t)*(1+sign q h w t)
  have hlo : (A.card:ℤ)*4 ≤ ∑ t ∈ T, f t := by
    have he : ∑ t ∈ A, f t = (A.card:ℤ)*4 := by
      rw [sum_congr (g := fun _ => (4:ℤ)) rfl]
      · simp
      intro t ht
      unfold f
      rw [sign_one (hN t ht).1,sign_one (hN t ht).2]
      norm_num
    rw [← he]
    apply sum_le_sum_of_subset_of_nonneg hA
    intro t _ _
    unfold f
    rcases sign_cases q h v t with h₁|h₁ <;>
      rcases sign_cases q h w t with h₂|h₂ <;> norm_num [h₁,h₂]
  have hf (t : K) : f t = 1 + sign q h v t + sign q h w t +
      sign q h v t * sign q h w t := by unfold f; ring
  simp only [hf,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hlo
  have hc := correlation B h2 hq hpow hv hv' hw hw' hne hne'
  have h₁ := sign_sum B hv
  have h₂ := sign_sum B hw
  have hs := B.size
  omega

end PaleyNeighbors
end

/-!
# A shifted second-moment bound
This form keeps the mean contribution and allows exceptional partners
in the form of a short set for each row.
-/

namespace PaleyMoment

open Finset

variable {ι κ : Type*} {T A : Finset ι} {V : Finset κ} {g : κ → ι → ℤ} {H : ℤ}

/-- Row sums from ordinary and exceptional bounds. -/
theorem row {f : κ → ℤ} {q : ℤ} {U : Finset κ} {a : ℕ} (ha : U.card ≤ a)
    (hH : H ≤ q) (hall : ∀ w ∈ V, f w ≤ q) (hgood : ∀ w ∈ V, w ∉ U → f w ≤ H) :
    ∑ w ∈ V, f w ≤ (V.card:ℤ)*H + a*(q-H) := by
  classical
  have hs : (V.filter (· ∈ U)).card ≤ a :=
    (card_le_card (show V.filter (· ∈ U) ⊆ U from fun _ hw => (mem_filter.mp hw).2)).trans ha
  calc
    _ ≤ ∑ w ∈ V, (H + if w ∈ U then (q-H) else 0) := by
      apply sum_le_sum
      intro w hw
      split
      · exact (hall w hw).trans (by omega)
      · simpa using hgood w hw (by assumption)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      gcongr

lemma energy (g : κ → ι → ℤ) (V : Finset κ) (T : Finset ι) :
    (∑ t ∈ T, (∑ v ∈ V, g v t)^2) = ∑ v ∈ V, ∑ w ∈ V, ∑ t ∈ T, g v t*g w t := by
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma shifted (g : κ → ι → ℤ) (T : Finset ι) (V : Finset κ) (c b : ℤ) :
    (∑ t ∈ T, (c*(∑ v ∈ V, g v t) + b*V.card)^2) =
    c^2 * (∑ v ∈ V, ∑ w ∈ V, ∑ t ∈ T, g v t*g w t) +
    (2*c*b*V.card)*(∑ v ∈ V, ∑ t ∈ T, g v t) + T.card*(b*V.card)^2 := by
  have he (t : ι) : (c*(∑ v ∈ V, g v t) + b*V.card)^2 =
      c^2*(∑ v ∈ V, g v t)^2 + (2*c*b*V.card)*(∑ v ∈ V, g v t) + (b*V.card)^2 := by
    ring
  simp only [he,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rw [energy,sum_comm (s := T) (t := V)]

theorem estimate (hV : V.Nonempty) (hA : A ⊆ T)
    (hall : ∀ v ∈ V, ∀ t ∈ A, g v t = 1)
    (hs : ∀ v ∈ V, ∑ t ∈ T, g v t ≤ -1)
    (he : ∀ v ∈ V, ∑ w ∈ V, ∑ t ∈ T, g v t*g w t ≤ H)
    (c b : ℤ) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    A.card*(c+b)^2*V.card ≤ c^2*H + (b^2*T.card - 2*c*b)*V.card := by
  have hl : (A.card:ℤ)*((c+b)*V.card)^2 ≤
      ∑ t ∈ T, (c*(∑ v ∈ V, g v t)+b*V.card)^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => sq_nonneg _))
    apply sum_le_sum
    intro t ht
    rw [sum_congr rfl (fun v hv => hall v hv t ht),sum_const,nsmul_eq_mul,mul_one, add_mul]
  rw [shifted] at hl
  have hh := sum_le_sum he
  have hu := sum_le_sum hs
  rw [sum_const,nsmul_eq_mul] at hh hu
  have hn : (0:ℤ) < V.card := by exact_mod_cast card_pos.mpr hV
  apply le_of_mul_le_mul_right _ hn
  linarith only [hl, mul_le_mul_of_nonneg_left hh (sq_nonneg c),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*c*b*V.card by positivity)]

end PaleyMoment
