import Mathlib

/- An elementary bounded form of the descent on V² = U³ − 5U² + 5U
   in C. Liu, Perfect Powers in Homogeneous Prime Cyclotomic Forms,
   2612.06079v1, sections 7 and 10. All heights used here are integral. -/

namespace M25.E0

def pt (u : ℚ) : Prop := 0 < u ∧ ∃ v : ℚ, v^2 = u*(u^2-5*u+5)

def ht (u : ℚ) : ℤ := max u.num (u.den:ℤ)

def dbl (t : ℚ) : ℚ := (t^2-5)^2 / (4*t*(t^2-5*t+5))

def normed (u : ℚ) : ℚ := min u (5/u)

lemma denp (u : ℚ) : (0:ℤ) < u.den := by exact_mod_cast u.den_pos

lemma nump {u : ℚ} (h : 0 < u) : 0 < u.num := by
  rwa [Rat.num_pos]

lemma denNZ (u : ℚ) : ((u.den:ℤ):ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero

lemma fraction (u : ℚ) : u = (u.num : ℚ) / ((u.den:ℤ):ℚ) := by
  simpa using u.num_div_den.symm

lemma numDen (u : ℚ) : IsCoprime u.num (u.den : ℤ) := Rat.isCoprime_num_den u

lemma htPos (u : ℚ) : 0 < ht u := (denp u).trans_le (le_max_right _ _)

lemma htInv {u : ℚ} (h : 0 < u) : ht (5/u) ≤ 5*ht u := by
  have hn := nump h
  have hd := denp u
  have e : (5/u).num * u.num = ((5/u).den : ℤ) * (5*(u.den:ℤ)) := by
    have er : ((5/u).num:ℚ) * (u.num:ℚ) = ((5/u).den:ℚ) * (5 * (u.den:ℚ)) := by
      rw [← (5/u).den_mul_eq_num,← u.den_mul_eq_num]
      field_simp
    exact_mod_cast er
  have ed : ((5/u).den:ℤ) ≤ u.num :=
    Int.le_of_dvd hn ((numDen (5/u)).symm.dvd_of_dvd_mul_left ⟨_,e⟩)
  have el : (5/u).num ≤ 5*(u.den:ℤ) :=
    Int.le_of_dvd (by positivity) ((numDen (5/u)).dvd_of_dvd_mul_left ⟨_,e.symm⟩)
  unfold ht
  omega

lemma htUpper {u : ℚ} {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (e : u = (a:ℚ)/b) : ht u ≤ max a b := by
  have h : u.num * b = (u.den:ℤ)*a := by
    have hq := (fraction u).symm.trans e
    rw [div_eq_div_iff (denNZ _) (by positivity), mul_comm (a:ℚ)] at hq
    exact_mod_cast hq
  have hl : u.num ≤ a := Int.le_of_dvd ha ((numDen u).dvd_of_dvd_mul_left ⟨_,h.symm⟩)
  have hr : (u.den:ℤ) ≤ b := Int.le_of_dvd hb ((numDen u).symm.dvd_of_dvd_mul_left ⟨_,h⟩)
  exact max_le_max hl hr

lemma scaled {u v : ℚ} {c : ℤ} (e : v^2=u*(u^2+c*u+5)) :
    IsSquare (u.num*(u.den:ℤ)*(u.num^2+c*u.num*(u.den:ℤ)+5*(u.den:ℤ)^2)) := by
  let m := u.num
  let n := (u.den:ℤ)
  have hn : (n:ℚ) ≠ 0 := denNZ u
  have eu : u = (m:ℚ)/n := fraction u
  rw [eu] at e
  field_simp at e
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨v*(n:ℚ)^2,?_⟩
  change (((m*n*(m^2+c*m*n+5*n^2)):ℤ):ℚ) = _
  push_cast
  linear_combination -(n:ℚ)*e

lemma baseSquare {u : ℚ} (h : pt u) :
    IsSquare (u.num*(u.den:ℤ)*(u.num^2-5*u.num*(u.den:ℤ)+5*(u.den:ℤ)^2)) := by
  obtain ⟨_,v,e⟩ := h
  simpa only [neg_mul,← sub_eq_add_neg] using
    scaled (c:=-5) (u:=u) (v:=v) (by push_cast; linear_combination e)

lemma coprimeAdd {m k r : ℤ} (hk : IsCoprime m k) : IsCoprime m (k+m*r) := by
  obtain ⟨a,b,e⟩ := hk
  exact ⟨a-b*r,b,by linear_combination e⟩

lemma sqFactor {x y : ℤ} (hx : 0 < x) (hg : IsCoprime x y)
    (hs : IsSquare (x*y)) : ∃ k : ℕ, x = (k:ℤ)^2 := by
  obtain ⟨t,ht⟩ := hs
  obtain ⟨r,h|h⟩ := Int.sq_of_isCoprime hg (c:=t) (by rw [ht,sq])
  · exact ⟨r.natAbs,by rw [Int.natCast_natAbs,sq_abs,h]⟩
  · nlinarith [sq_nonneg r]

lemma unsquare {x y z : ℤ} (hz : z ≠ 0) (h : IsSquare (x*(z^2*y))) :
    IsSquare (x*y) := by
  obtain ⟨r,hr⟩ := h
  have hd : z ∣ r :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (R:=ℤ) (n:=2) (by decide)).mp
      ⟨x*y,by rw [sq r,←hr];ring⟩
  obtain ⟨w,rfl⟩ := hd
  refine ⟨w,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  linear_combination hr

lemma intRoots {m n c : ℤ} (hm : 0 < m) (hn : 0 < n) (hc : IsCoprime m n)
    (hs : IsSquare (m*n*(m^2+c*m*n+5*n^2))) :
    ∃ j k : ℕ, n=(j:ℤ)^2 ∧ (m=(k:ℤ)^2 ∨ m=5*(k:ℤ)^2) := by
  let K := m^2+c*m*n+5*n^2
  have hnk : IsCoprime n K := by
    rw [show K = m^2+n*(c*m+5*n) by unfold K;ring]
    exact coprimeAdd hc.symm.pow_right
  obtain ⟨j,hj⟩ := sqFactor hn (hc.symm.mul_right hnk)
    (by unfold K;rw [←mul_assoc,mul_comm n m];exact hs)
  have hjn : (j:ℤ) ≠ 0 := by rw [hj] at hn; exact ne_of_apply_ne (fun x:ℤ => x^2) (by simpa using hn.ne')
  have hmk : IsSquare (m*K) := by
    apply unsquare hjn
    rw [←hj,←mul_assoc]
    exact hs
  by_cases h5 : (5:ℤ) ∣ m
  · obtain ⟨r,hr⟩ := h5
    have rp : 0 < r := by omega
    have hrc : IsCoprime r n := hc.of_isCoprime_of_dvd_left ⟨5,by rw [hr,mul_comm]⟩
    have hs' : IsSquare (r*(n^2+r*(5*r+c*n))) := by
      apply unsquare (show (5:ℤ) ≠ 0 by decide)
      rw [show r*(5^2*(n^2+r*(5*r+c*n))) = m*K by unfold K;rw [hr];ring]
      exact hmk
    obtain ⟨k,hk⟩ := sqFactor rp (coprimeAdd hrc.pow_right) hs'
    exact ⟨j,k,hj,.inr (by rw [hr,hk])⟩
  · have h5p : Prime (5:ℤ) := by norm_num
    have hm5 := (h5p.irreducible.coprime_iff_not_dvd.mpr h5).symm
    have hmk' : IsCoprime m K := by
      rw [show K = 5*n^2+m*(m+c*n) by unfold K;ring]
      exact coprimeAdd (hm5.mul_right hc.pow_right)
    obtain ⟨k,hk⟩ := sqFactor hm hmk' hmk
    exact ⟨j,k,hj,.inl hk⟩

lemma normalize {u v : ℚ} {c : ℤ} (hu : 0 < u) (h : v^2=u*(u^2+c*u+5)) :
    IsSquare u ∨ IsSquare (5/u) := by
  obtain ⟨j,k,hj,hk⟩ := intRoots (nump hu) (denp u) (numDen u) (scaled h)
  have hj' : (((u.den:ℤ):ℚ)) = (j:ℚ)^2 := by exact_mod_cast hj
  rw [fraction u,hj']
  rcases hk with hk|hk
  · have e : (u.num:ℚ) = (k:ℚ)^2 := by exact_mod_cast hk
    exact .inl ⟨(k:ℚ)/j,by rw [e,div_mul_div_comm,sq,sq]⟩
  · have e : (u.num:ℚ) = 5*(k:ℚ)^2 := by exact_mod_cast hk
    right
    refine ⟨(j:ℚ)/k,?_⟩
    rw [e,div_div_eq_mul_div,div_mul_div_comm,← sq,← sq]
    field_simp

end M25.E0
