import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.E0Height

namespace M25.E0

lemma halve {u : ℚ} (h : pt u) (hs : IsSquare u) (hl : 5 < 2*u) :
    ∃ t : ℚ, pt t ∧ dbl t = u := by
  obtain ⟨hu,v,hv⟩ := h
  obtain ⟨s,hss⟩ := hs
  rw [← sq] at hss
  have sn : s ≠ 0 := by intro h; rw [hss,h] at hu; norm_num at hu
  let w := v/s
  have hw : w^2=u^2-5*u+5 := by
    unfold w
    rw [div_pow,←hss,hv,mul_div_cancel_left₀ _ hu.ne']
  let x := 2*u-5+2*w
  have ex : x^2+10*x+5 = 4*u*x := by
    unfold x
    linear_combination 4*hw
  have xp : 0 < x := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.le) hn,sq_nonneg x]
  have hdual : (2*s*x)^2=x*(x^2+((10:ℤ):ℚ)*x+5) := by
    push_cast
    rw [ex,hss]
    ring
  have hm : ∃ r : ℚ, 0 < r ∧ IsSquare r ∧ r^2+10*r+5 = 4*u*r := by
    rcases normalize xp hdual with hr|hr
    · exact ⟨x,xp,hr,ex⟩
    · exact ⟨5/x,by positivity,hr,by field_simp;linear_combination ex⟩
  obtain ⟨r,hr,⟨f,hf⟩,er⟩ := hm
  rw [←sq] at hf
  let t := (r+5+2*s*f)/2
  have et : t^2+5=(r+5)*t := by
    unfold t
    rw [hf,hss] at er
    rw [hf]
    linear_combination -er/4
  have ht : 0<t := by
    apply pos_of_mul_pos_right (a:=r+5) _ (by positivity)
    rw [←et]
    positivity
  have ht' : t^2-5*t+5=r*t := by linear_combination et
  refine ⟨t,⟨ht,f*t,by rw [ht',hf];ring⟩,?_⟩
  unfold dbl
  rw [ht']
  field_simp
  linear_combination (t^2+5+(r+5)*t)*et + t^2*er

lemma invPt {u : ℚ} (h : pt u) : pt (5/u) := by
  obtain ⟨hu,v,hv⟩ := h
  refine ⟨by positivity,5*v/u^2,?_⟩
  field_simp
  linear_combination hv

def move (u v : ℚ) : ℚ := (u^2-4*u+5+2*v)/(u-1)^2

def Link (u z : ℚ) : Prop := u=z ∨ ∃ w : ℚ, w^2=z*(z^2-5*z+5) ∧ u=move z w

lemma moved {u v : ℚ} (hu : 0<u) (he : u≠1) (hv : v^2=u*(u^2-5*u+5))
    (hl : 2*u < 3) (hs : IsSquare u) :
    let z := move u v
    pt z ∧ IsSquare z ∧ 5 < 2*z ∧ Link u z := by
  intro z
  let l := (v+1)/(u-1)
  have hn : u-1 ≠ 0 := sub_ne_zero.mpr he
  have ez : z=l^2+4-u := by
    unfold z move l
    field_simp
    linear_combination -hv
  have hlv : v=l*(u-1)-1 := by unfold l; field_simp;ring
  have hp : 5 < 2*z := by rw [ez];nlinarith [sq_nonneg l]
  have hz : 0 < z := by linarith
  have hne : z ≠ 1 := by linarith
  have ezp : z*u=(l+1)^2 := by
    apply mul_left_cancel₀ hn
    rw [hlv] at hv
    rw [ez]
    linear_combination hv
  let w := l*(z-1)-1
  have ew : w^2=z*(z^2-5*z+5) := by
    unfold w
    linear_combination (z-1)*ezp - z*(z-1)*ez
  refine ⟨⟨hz,w,ew⟩,?_,hp,.inr ⟨w,ew,?_⟩⟩
  · rw [←mul_div_cancel_right₀ z hu.ne', ezp]
    exact (show IsSquare ((l+1)^2) from ⟨l+1,sq _⟩).div hs
  · unfold move
    have hs' := sub_ne_zero.mpr hne
    field_simp
    unfold w at ew ⊢
    linear_combination (z-1)^2*ez + ew

lemma boundMove {u : ℚ} (h : pt u) (he : u ≠ 1) (hl : 2*u<3) (hs : IsSquare u) :
    ∃ z : ℚ, pt z ∧ IsSquare z ∧ 5 < 2*z ∧ Link u z ∧ ht z ≤ 5*(u.den:ℤ)^2 := by
  let m := u.num
  let n := (u.den:ℤ)
  have hn : 0 < n := denp u
  have hm : 0 < m := nump h.1
  have eu : u=(m:ℚ)/n := fraction u
  obtain ⟨r,hr⟩ := baseSquare h
  change m*n*(m^2-5*m*n+5*n^2) = r*r at hr
  let v := -(|r|:ℤ)/(n:ℚ)^2
  have ev : v^2=u*(u^2-5*u+5) := by
    unfold v
    rw [neg_div,neg_sq,div_pow,←Int.cast_pow, sq_abs,eu]
    field_simp
    rw [sq r,←hr]
    push_cast
    ring
  obtain ⟨hp,hz,hg,hL⟩ := moved h.1 he ev hl hs
  let a := m^2-4*m*n+5*n^2-2*|r|
  have hnm : m ≠ n := by
    intro et
    apply he
    rw [eu,et,div_self (by positivity)]
  have hn' : 0 < (m-n)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hnm)
  have ex : move u v = (a:ℚ) / (((m-n)^2:ℤ):ℚ) := by
    unfold move v a
    rw [eu]
    push_cast
    field_simp
    ring
  have ha : 0 < a := by
    have hh := hp.1
    rw [ex] at hh
    have hp' : (0:ℚ) < a := (div_pos_iff_of_pos_right (by positivity : (0:ℚ) < (((m-n)^2:ℤ):ℚ))).mp hh
    exact_mod_cast hp'
  refine ⟨move u v,hp,hz,hg,hL,(htUpper ha hn' ex).trans ?_⟩
  have hh : 2*m < 3*n := by
    rw [eu,←mul_div_assoc,div_lt_iff₀ (by positivity)] at hl
    exact_mod_cast hl
  change max a ((m-n)^2) ≤ 5*n^2
  unfold a
  rw [max_le_iff]
  constructor <;> nlinarith [abs_nonneg r, mul_nonneg hm.le (show 0 ≤ 4*n-m by omega),
    pow_le_pow_left₀ (show 0 ≤ 2*m by omega) hh.le 2]

end M25.E0
