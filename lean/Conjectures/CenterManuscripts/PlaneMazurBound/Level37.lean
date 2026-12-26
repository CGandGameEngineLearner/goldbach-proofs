import Conjectures.CenterManuscripts.PlaneMazurBound.Level19
import Conjectures.CenterManuscripts.PlaneMazurBound.Models

namespace Level37
open Level19 (v2 vconst v3s v4 v27 integral_square normalize threePrime three_co
  cop arith ratCube U B usq un b3 vadd vmin)
variable {x y : ℚ} {p : ℕ} [Fact p.Prime]

lemma co_ne (hx : 0 < x) (he : 4*x^3=(-30*x+1)^2+27*y^2) : -30*x+1 ≠ 0 := by
  intro hh
  rw [hh, show x=1/30 by linarith] at he
  have hy : y ≠ 0 := by intro h; rw [h] at he; norm_num at he
  have hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2 : padicValRat 5 2 = 0 := by simpa using vconst 5 2 (by decide)
  have h3 : padicValRat 5 3 = 0 := by simpa using vconst 5 3 (by decide)
  have h5 : padicValRat 5 5 = 1 := by simpa using padicValRat.self (p := 5) (by decide)
  have h30 : padicValRat 5 30 = 1 := by
    rw [show (30:ℚ) = 2*3*5 by norm_num, padicValRat.mul (by norm_num) (by norm_num),
      padicValRat.mul (by norm_num) (by norm_num),h2,h3,h5]
    norm_num
  rw [zero_pow (by decide : 2 ≠ 0),zero_add] at he
  have hh' := congrArg (padicValRat 5) he
  rw [padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by positivity),
    padicValRat.pow,padicValRat.pow,padicValRat.div (by norm_num) (by norm_num), v4,v27,h2,
    h3,h30,padicValRat.one] at hh'
  omega

lemma v30 : padicValRat p 2 + padicValRat p 3 ≤ padicValRat p (-30) := by
  rw [padicValRat.neg, show (30:ℚ) = 2*3*5 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num),padicValRat.mul (by norm_num) (by norm_num)]
  exact le_add_of_nonneg_right (by simpa using zero_le_padicValRat_of_nat (p := p) 5)

lemma vden (hx : 0 < x) (he : 4*x^3=(-30*x+1)^2+27*y^2)
    (hv : padicValRat p x < 0) :
    2*padicValRat p 2+3*padicValRat p x = 3*padicValRat p 3 + 2*padicValRat p y := by
  have hp := v2 p
  have h30 := v30 (p := p)
  have hco := co_ne hx he
  have hp3 : 0 ≤ padicValRat p 3 := by simpa using zero_le_padicValRat_of_nat (p := p) 3
  have hl := padicValRat.min_le_padicValRat_add (p := p) (q := -30*x) (r := 1) hco
  rw [padicValRat.mul (by norm_num) hx.ne',padicValRat.one] at hl
  have ht : padicValRat p (4*x^3) < padicValRat p ((-30*x+1)^2) := by
    rw [padicValRat.mul (by norm_num) (by positivity), v4, padicValRat.pow,padicValRat.pow]
    omega
  have hn : 4*x^3 + -((-30*x+1)^2) ≠ 0 := by
    intro hh
    have hq : 4*x^3 = (-30*x+1)^2 := by linarith
    rw [hq] at ht
    omega
  have hy : y ≠ 0 := by intro hh; rw [hh] at he; apply hn; linarith
  have hi := padicValRat.add_eq_of_lt (p := p) hn (by positivity)
    (neg_ne_zero.mpr (by positivity)) (by rw [padicValRat.neg]; exact ht)
  rw [show 4*x^3 + -((-30*x+1)^2) = 27*y^2 by linarith,
    padicValRat.mul (by norm_num) (by positivity), padicValRat.mul (by norm_num) (by positivity),
    v27,v4,padicValRat.pow,padicValRat.pow] at hi
  omega

lemma vbound (hx : 0 < x) (he : 4*x^3=(-30*x+1)^2+27*y^2) :
    padicValRat 3 x ≤ 0 := by
  by_contra! hg
  have hco := co_ne hx he
  have h30 := v30 (p := 3)
  rw [v3s] at h30
  have h2 : padicValRat 3 2 = 0 := by simpa using vconst 3 2 (by decide)
  have h1 : padicValRat 3 (-30*x+1) = 0 := by
    rw [add_comm,padicValRat.add_eq_of_lt (p := 3) (by rwa [add_comm]) (by norm_num) (by positivity)
      (by rw [padicValRat.mul (by norm_num) hx.ne',padicValRat.one]; omega),
      padicValRat.one]
  have hm : padicValRat 3 (4*x^3) = 3*padicValRat 3 x := by
    rw [padicValRat.mul (by norm_num) (by positivity), v4,h2,padicValRat.pow]
    norm_num
  have hs : padicValRat 3 ((-30*x+1)^2) = 0 := by rw [padicValRat.pow,h1,mul_zero]
  have hy : y ≠ 0 := by
    intro hh
    have ht : 4*x^3 = (-30*x+1)^2 := by rw [he,hh]; ring
    rw [ht] at hm
    omega
  have hg' : 0 < y^2 := sq_pos_of_ne_zero hy
  have hw : padicValRat 3 (27*y^2) = 3+2*padicValRat 3 y := by
    rw [padicValRat.mul (by norm_num) (by positivity), v27,v3s,padicValRat.pow]
    norm_num
  have hi := padicValRat.add_eq_min (p := 3) (q := (-30*x+1)^2) (r := 27*y^2)
    (by positivity) (by positivity) (by positivity) (by omega)
  rw [← he] at hi
  omega

lemma coeff {a c d : ℤ} (h : 4*a^3 = (-30*a*c+c^3)^2+3*d^2) : (3:ℤ) ∣ d := by
  have hv : (3:ℤ) ∣ a-c^2 := by
    apply threePrime.dvd_of_dvd_pow (n := 3)
    exact ⟨-a^3+299*a^2*c^2-19*a*c^4+d^2,by linear_combination h⟩
  obtain ⟨k,hk⟩ := hv
  rw [show a = c^2+3*k by linarith] at h
  apply threePrime.dvd_of_dvd_pow (n := 2)
  refine ⟨-93*c^6-576*k*c^4-888*k^2*c^2+12*k^3,?_⟩
  apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by norm_num)
  linear_combination -h

lemma norm_pos (he : 4*x^3=(-30*x+1)^2+27*y^2)
    {a c : ℤ} (ha : 0 < a) (hc : 0 < c) (hcop : IsCoprime a c)
    (hn : ¬(3:ℤ) ∣ a) (hx : x*(c:ℚ)^2=a) :
    ∃ u v : ℚ, 4*x=u^2+3*v^2 ∧ -30*x+1 = u^3-3*x*u := by
  let m := -30*a*c+c^3
  have hh : (9*y*(c:ℚ)^3)^2 = ((3*(4*a^3-m^2):ℤ) : ℚ) := by
    unfold m
    push_cast
    rw [← hx]
    linear_combination -3*(c:ℚ)^6*he
  obtain ⟨w,hw⟩ := integral_square ⟨_,hh⟩
  rw [hw] at hh
  have hi : w^2 = 3*(4*a^3-m^2) := by exact_mod_cast hh
  have hd := threePrime.dvd_of_dvd_pow (n := 2) (a := w) (by rw [hi]; exact dvd_mul_right _ _)
  obtain ⟨d,hd⟩ := hd
  have he' : 4*a^3=m^2+3*d^2 := by rw [hd] at hi; linarith
  obtain ⟨u,v,h1,h2,_⟩ := arith ha hn (cop hcop (-30)) (coeff he') he'
  push_cast at h2
  rw [← hx] at h1 h2
  refine ⟨u/c,v/c,?_,?_⟩
  · field_simp
    linear_combination h1
  · field_simp
    linear_combination h2

lemma norm_neg (he : 4*x^3=(-30*x+1)^2+27*y^2)
    {a c : ℤ} (ha : 0 < a) (hc : 0 < c) (hcop : IsCoprime a c)
    (hn : ¬(3:ℤ) ∣ a) (hx : 3*x*(c:ℚ)^2=a) :
    ∃ u v : ℚ, 4*x=u^2+3*v^2 ∧ -30*x+1 = u^3-3*x*u := by
  let d := 3*(-(-10*a*c+c^3))
  have hh : (27*y*(c:ℚ)^3)^2 = ((4*a^3-3*d^2:ℤ) : ℚ) := by
    unfold d
    push_cast
    rw [← hx]
    linear_combination -27*(c:ℚ)^6*he
  obtain ⟨m,hm⟩ := integral_square ⟨_,hh⟩
  rw [hm] at hh
  have hi : m^2 = 4*a^3-3*d^2 := by exact_mod_cast hh
  have he' : 4*a^3=m^2+3*d^2 := by linarith
  have hcd : IsCoprime a (3*d^2) := by
    have h1 := three_co hn
    have h2 : IsCoprime a d := h1.mul_right (cop hcop (-10)).neg_right
    exact h1.mul_right h2.pow_right
  obtain ⟨r,s,hrs⟩ := hcd
  have hcm : IsCoprime a m := by
    exact ⟨r+4*s*a^2,-s*m,by linear_combination hrs+s*he'⟩
  obtain ⟨u,v,h1,_,h2⟩ := arith ha hn hcm (dvd_mul_right _ _) he'
  push_cast at h2
  rw [← hx] at h1 h2
  refine ⟨v/c,u/(3*c),?_,?_⟩
  · field_simp
    linear_combination h1
  · field_simp
    linear_combination (-h2+v*h1)/3

lemma rep (hx : 0 < x) (he : 4*x^3=(-30*x+1)^2+27*y^2) :
    ∃ u v : ℚ, 4*x=u^2+3*v^2 ∧ -30*x+1 = u^3-3*x*u := by
  have hv := vbound hx he
  by_cases hh : padicValRat 3 x = 0
  · have he' (p : ℕ) (hp : p.Prime) (hl : padicValRat p x < 0) : Even (padicValRat p x) := by
      have hf := Fact.mk hp
      have hn : p ≠ 3 := by intro h; rw [h] at hl; omega
      have ht : padicValRat p 3 = 0 := by simpa using vconst p 3 hn
      have hw := vden hx he hl
      rw [Int.even_iff]
      omega
    obtain ⟨a,c,ha,hc,hcop,hn,hx⟩ := normalize hx hv he'
    exact norm_pos he ha hc hcop hn hx
  have h3 : padicValRat 3 (3*x) ≤ 0 := by
    rw [padicValRat.mul (by norm_num) hx.ne',v3s]
    omega
  have he' (p : ℕ) (hp : p.Prime) (hl : padicValRat p (3*x) < 0) :
      Even (padicValRat p (3*x)) := by
    have hf := Fact.mk hp
    rw [padicValRat.mul (by norm_num) hx.ne'] at hl ⊢
    have ht : 0 ≤ padicValRat p 3 := by simpa using zero_le_padicValRat_of_nat (p := p) 3
    have hw := vden (p := p) hx he (by omega)
    rw [Int.even_iff]
    omega
  obtain ⟨a,c,ha,hc,hcop,hn,hx⟩ := normalize (by positivity) h3 he'
  exact norm_neg he ha hc hcop hn hx

def Q (x : ℚ) := 4*x^3+(10*x+37)^2
def C (x : ℚ) := 3*x+100+1110/x+4107/x^2
def d (X : ℚ) := (X-300+30/X-1/X^2)/27
def F (x : ℚ) := d (C x)

structure Pt (x : ℚ) : Prop where
  nz : x ≠ 0
  sq : ∃ y : ℚ, y^2 = Q x

lemma e_to_q (h : y*(y+ -10*x+ -37) = x^3) : (2*y+ -10*x+ -37)^2=Q x := by
  unfold Q
  linear_combination 4*h

lemma vother (hp : p ≠ 37) (hx : x ≠ 0) (he : y*(y+ -10*x+ -37)=x^3) :
    (3:ℤ) ∣ padicValRat p y := by
  let z := y+ -10*x+ -37
  have hn : y*z ≠ 0 := by rw [show y*z=x^3 from he]; positivity
  have hy : y ≠ 0 := left_ne_zero_of_mul hn
  have hz : z ≠ 0 := right_ne_zero_of_mul hn
  have hv := congrArg (padicValRat p) (show y*z=x^3 from he)
  rw [padicValRat.mul hy hz,padicValRat.pow] at hv
  by_cases heq : padicValRat p y = padicValRat p z
  · omega
  have hq : -10*x+ -37 ≠ 0 := by
    intro hh
    have ht : y=z := by unfold z; linarith
    exact heq (congrArg (padicValRat p) ht)
  have hd : z + -y = -10*x+ -37 := by unfold z; ring
  have hd' : z + -y ≠ 0 := by rwa [hd]
  have ht := padicValRat.add_eq_min (p := p) hd' hz (neg_ne_zero.mpr hy)
    (by rw [padicValRat.neg]; omega)
  rw [hd,padicValRat.neg] at ht
  have h37 : Fact (Nat.Prime 37) := ⟨by decide⟩
  have h37' : padicValRat p (-37) = 0 := by simpa [padicValRat.neg] using vconst p 37 hp
  have h10 : 0 ≤ padicValRat p (-10) := by simpa [padicValRat.neg] using zero_le_padicValRat_of_nat (p := p) 10
  have h10' := padicValRat.mul (p := p) (q := -10) (by norm_num) hx
  have hl := padicValRat.min_le_padicValRat_add (p := p) hq
  by_cases hg : 0 < padicValRat p x
  · have hw := padicValRat.add_eq_min (p := p) hq (by positivity) (by norm_num) (by omega)
    omega
  omega

lemma translate (hx : x ≠ 0) (he : y*(y+ -10*x+ -37)=x^3) :
    ∃ u v : ℚ, u ≠ 0 ∧ v*(v+ -10*u+ -37)=u^3 ∧ C u=C x ∧
      padicValRat 37 v = 2 + padicValRat 37 y - 3 * padicValRat 37 x := by
  have hy : y ≠ 0 := by intro hh; rw [hh] at he; simp at he; exact pow_ne_zero 3 hx he.symm
  have h37 : Fact (Nat.Prime 37) := ⟨by decide⟩
  refine ⟨37*y/x^2,-1369*y/x^3,by positivity,?_,?_,?_⟩
  · field_simp
    ring_nf
    linear_combination (-50653)*he
  · unfold C
    field_simp
    ring_nf
    linear_combination 1369*(-3*x^3+111*y)*he
  · have h1369 : padicValRat 37 (-1369) = 2 := by
      have hh : padicValRat 37 37 = 1 := by simpa using padicValRat.self (p := 37) (by decide)
      rw [padicValRat.neg,show (1369:ℚ)=37^2 by norm_num,padicValRat.pow,hh]
      norm_num
    rw [padicValRat.div (by positivity) (by positivity),
      padicValRat.mul (by norm_num) hy,h1369,padicValRat.pow]
    norm_num

lemma Pt.choose_cube (h : Pt x) : ∃ u r : ℚ,
    u ≠ 0 ∧ r^3*(r^3+ -10*u+ -37)=u^3 ∧ C u=C x := by
  obtain ⟨b,hb⟩ := h.sq
  let y := (b+10*x+37)/2
  have he : y*(y+ -10*x+ -37)=x^3 := by
    unfold Q at hb
    unfold y
    linear_combination hb/4
  have pick (u v : ℚ) (hu : u ≠ 0) (hv : v*(v+ -10*u+ -37)=u^3)
      (hc : C u=C x) (hw : (3:ℤ) ∣ padicValRat 37 v) :
      ∃ a r : ℚ, a ≠ 0 ∧ r^3*(r^3+ -10*a+ -37)=a^3 ∧ C a=C x := by
    have hn : v ≠ 0 := by intro hh; rw [hh] at hv; simp at hv; exact pow_ne_zero 3 hu hv.symm
    obtain ⟨r,hr⟩ := ratCube hn (by
      intro p hp
      have hf := Fact.mk hp
      by_cases hn' : p=37
      · rwa [hn']
      exact vother hn' hu hv)
    exact ⟨u,r,hu,by rw [← hr]; exact hv,hc⟩
  by_cases hh : (3:ℤ) ∣ padicValRat 37 y
  · exact pick x y h.nz he rfl hh
  obtain ⟨u,v,hu,hv,hc,hw⟩ := translate h.nz he
  by_cases hh' : (3:ℤ) ∣ padicValRat 37 v
  · exact pick u v hu hv hc hh'
  obtain ⟨a,b,ha,hb,hc',hw'⟩ := translate hu hv
  exact pick a b ha hb (hc'.trans hc) (by omega)

lemma inv_pt {X Y : ℚ} (hp : 0 < X) (he : 4*X^3=(-30*X+1)^2+27*Y^2) :
    ∃ w : ℚ, Pt w ∧ C w = X := by
  obtain ⟨u,v,h1,h2⟩ := rep hp he
  have hu : u-10 ≠ 0 := by
    intro hh
    rw [show u = 10 by linarith] at h2
    linarith
  refine ⟨111/(u-10),⟨by positivity,111*v/(u-10),?_⟩,?_⟩
  · unfold Q
    field_simp
    linear_combination 1369*(-3*(u-10)*h1+4*h2)
  have hi : C (111/(u-10)) = (u^3-1)/(3*(u-10)) := by unfold C; field_simp; ring
  rw [hi]
  apply (div_eq_iff (by positivity)).mpr
  linear_combination -h2

lemma pre_aux {r : ℚ} (hx : x ≠ 0) (hr : r^3*(r^3+ -10*x+ -37)=x^3) :
    ∃ w : ℚ, Pt w ∧ F w = x := by
  have hr0 : r ≠ 0 := by intro hh; rw [hh] at hr; simp at hr; exact pow_ne_zero 3 hx hr.symm
  let s := x/r
  have hxs : x=r*s := by unfold s; field_simp
  have he : s^3-r^3-(-10)*r*s= -37 := by
    rw [hxs,mul_pow] at hr
    have hi := mul_left_cancel₀ (pow_ne_zero 3 hr0) hr
    linarith
  let t := 3*(s-r)+10
  have ht : t*((t+ -30)^2+27*(s+r)^2)=4 := by
    unfold t
    linear_combination 108*he
  have ht0 : 0 < t := by
    exact pos_of_mul_pos_left (show 0 < t*((t+ -30)^2+27*(s+r)^2) by rw [ht]; norm_num)
      (by positivity)
  have hh : 4*(1/t)^3=(-30*(1/t)+1)^2+27*((s+r)/t)^2 := by
    field_simp
    linear_combination -ht
  obtain ⟨w,hw,hw'⟩ := inv_pt (by positivity) hh
  refine ⟨w,hw,?_⟩
  unfold F d
  rw [hw',hxs]
  field_simp
  unfold t
  linear_combination -27*he

lemma Pt.lift (h : Pt x) : ∃ w : ℚ, Pt w ∧ F (F w) = F x := by
  obtain ⟨u,r,hu,hr,hc⟩ := h.choose_cube
  obtain ⟨w,hw,he⟩ := pre_aux hu hr
  exact ⟨w,hw,by rw [he]; exact congrArg d hc⟩

lemma Pt.nounit (h : Pt x) : padicValRat 3 x ≠ 0 := by
  intro hv
  obtain ⟨y,hy⟩ := h.sq
  have h1 := (usq h.nz hv).mul
    (((show U 4 from un 4).mul (show U x from hv.ge)).add (show U 100 from un 100))
  have h2 := b3.mul
    (((show U 248 from un 248).mul (show U x from hv.ge)).add (show U 489 from un 489))
  have h3 : B (y^2-2) := by
    rw [hy]
    unfold Q
    convert h1.add h2 using 1
    ring
  have h4 : B (-(y^2)-1) := by
    convert h3.neg.add b3.neg using 1
    ring
  have hy0 : y ≠ 0 := by intro hy0; apply h4.nz; rw [hy0]; norm_num
  have vy := h4.one
  rw [padicValRat.neg,padicValRat.pow] at vy
  have h5 := (usq hy0 (by omega)).add h3.neg
  rw [show y^2-1 + -(y^2-2) = 1 by ring] at h5
  rcases h5 with hh|hh
  · norm_num at hh
  rw [padicValRat.one] at hh
  omega

lemma Pt.vxn (h : Pt x) (hv : padicValRat 3 x < 0) : padicValRat 3 x ≤ -2 := by
  have hx := h.nz
  have h4 : padicValRat 3 4 = 0 := by
    have h2 : padicValRat 3 2 = 0 := by simpa using vconst 3 2 (by decide)
    rw [v4,h2,mul_zero]
  have hh : padicValRat 3 (4*x^3) = 3 * padicValRat 3 x := by
    rw [padicValRat.mul (by norm_num) (by positivity),padicValRat.pow,h4]; norm_num
  have hl := vadd (10*x) 37
  rw [padicValRat.mul (by norm_num) hx] at hl
  have h8 : 0 ≤ padicValRat 3 10 := un 10
  have h19 : 0 ≤ padicValRat 3 37 := un 37
  have hq : padicValRat 3 (Q x)=padicValRat 3 (4*x^3) :=
    vmin (by omega) (by rw [padicValRat.pow]; omega)
  obtain ⟨y,hy⟩ := h.sq
  rw [← hy,padicValRat.pow] at hq
  omega

lemma vc_const : padicValRat 3 1110 = 1 ∧ padicValRat 3 4107 = 1 := by
  have h1 := padicValRat.of_int (p := 3) (z := 370)
  have h2 := padicValRat.of_int (p := 3) (z := 1369)
  rw [padicValInt.eq_zero_of_not_dvd (by norm_num)] at h1 h2
  have he1 : padicValRat 3 370 = 0 := by simpa using h1
  have he2 : padicValRat 3 1369 = 0 := by simpa using h2
  rw [show (1110:ℚ)=3*370 by norm_num,show (4107:ℚ)=3*1369 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num),v3s,he1,he2]
  norm_num

lemma vc (hx : x ≠ 0) (hv : padicValRat 3 x ≤ -2 ∨ 0 < padicValRat 3 x) :
    padicValRat 3 (C x) = min (1+padicValRat 3 x) (1-2*padicValRat 3 x) := by
  have h1 := padicValRat.mul (p := 3) (q := 3) (by norm_num) hx
  have h2 := padicValRat.div (p := 3) (q := 1110) (by norm_num) hx
  have h3 := padicValRat.div (p := 3) (q := 4107) (r := x^2) (by norm_num) (by positivity)
  rw [v3s] at h1
  rw [vc_const.1] at h2
  rw [vc_const.2,padicValRat.pow] at h3
  have h64 : 0 ≤ padicValRat 3 100 := un 100
  rcases hv with hv | hv
  · have hl := vadd 100 (1110/x)
    have hm := vadd (100+1110/x) (4107/x^2)
    rw [show C x = 3*x+(100+1110/x+4107/x^2) by unfold C; ring,
      vmin (by omega) (by omega)]
    omega
  have hl := vadd (3*x) 100
  have hm := vadd (3*x+100) (1110/x)
  unfold C
  rw [add_comm,vmin (by omega) (by omega)]
  omega

lemma vd (hv : padicValRat 3 x < 0) : padicValRat 3 (d x) = padicValRat 3 x-3 := by
  have hx : x ≠ 0 := by intro hh; rw [hh,padicValRat.zero] at hv; omega
  have h1 := padicValRat.div (p := 3) (q := 30) (by norm_num) hx
  have h2 := padicValRat.div (p := 3) (q := 1) (r := x^2) (by norm_num) (by positivity)
  rw [padicValRat.one,padicValRat.pow] at h2
  have h24 : 0 ≤ padicValRat 3 30 := un 30
  have h192 : 0 ≤ padicValRat 3 300 := un 300
  have hh : U (-(300+ -30/x+1/x^2)) :=
    ((U.add h192 (show U (-30/x) by unfold U; rw [neg_div]; exact (show U (30/x) by unfold U; omega).neg)).add
      (show U (1/x^2) by unfold U; omega)).neg
  have hr := vmin hv (lt_of_lt_of_le hv hh)
  rw [show x + -(300+ -30/x+1/x^2) = x-300+30/x-1/x^2 by ring] at hr
  have hz : x-300+30/x-1/x^2 ≠ 0 := by intro he; rw [he,padicValRat.zero] at hr; omega
  unfold d
  rw [padicValRat.div hz (by norm_num),hr,v27,v3s]
  norm_num

lemma Pt.good (h : Pt x) : padicValRat 3 (F x) ≤ -2 := by
  have hv : padicValRat 3 x ≤ -2 ∨ 0 < padicValRat 3 x := by
    rcases lt_or_gt_of_ne h.nounit with hl|hl
    · exact .inl (h.vxn hl)
    exact .inr hl
  have hc := vc h.nz hv
  unfold F
  rw [vd (by omega)]
  omega

noncomputable def height (x : ℚ) := (-padicValRat 3 x).toNat

lemma higher (hv : padicValRat 3 x ≤ -2) : height x < height (F x) := by
  have hx : x ≠ 0 := by intro he; rw [he,padicValRat.zero] at hv; omega
  have hc := vc hx (.inl hv)
  unfold height F
  rw [vd (by omega)]
  omega

theorem classify (x y : ℚ) (h : y^2+10*x*y+37*y=x^3) : x=0 := by
  classical
  by_contra hx
  have he : -y*(-y+ -10*x+ -37)=x^3 := by linear_combination h
  have hp : Pt x := ⟨hx,_,e_to_q he⟩
  let P (n : ℕ) := ∃ a : ℚ, Pt a ∧ height (F a) = n
  have hP : ∃ n, P n := ⟨_,x,hp,rfl⟩
  obtain ⟨a,ha,heq⟩ := Nat.find_spec hP
  obtain ⟨w,hw,hw'⟩ := ha.lift
  have hm := Nat.find_min' hP (m := height (F w)) ⟨w,hw,rfl⟩
  have hi := higher hw.good
  rw [hw'] at hi
  omega

end Level37

namespace PlaneReduction
theorem no_thirtyseven (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point) :
    addOrderOf P ≠ 37 := by
  intro he
  obtain ⟨x,y,hx,hy⟩ := Plane37.reduction E P he
  exact hx (Level37.classify x y hy)
end PlaneReduction
