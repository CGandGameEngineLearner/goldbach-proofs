import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.DyadicBasics

/- Binary forms are written in one affine coordinate. Bounds on the degree
   of every cofactor retain the divisibility conditions at infinity. -/
namespace X13.Dyadic

open Polynomial

lemma degG2 : (red2 G).natDegree = 3 := by
  rw [dg]
  compute_degree!

lemma irrG2 : Irreducible (red2 G) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [degG2]
  · rw [dg]
    intro x
    simp [Polynomial.IsRoot]
    revert x
    decide

lemma coprimeG {q : (ZMod 2)[X]} (hq : q ≠ 0) (dq : q.natDegree ≤ 2) :
    IsCoprime q (red2 G) := by
  apply IsCoprime.symm
  apply irrG2.coprime_iff_not_dvd.mpr
  intro h
  have := natDegree_le_of_dvd h hq
  rw [degG2] at this
  omega

lemma noDivF {q a w : (ZMod 2)[X]} (hq : q ≠ 0) (dq : q.natDegree ≤ 2)
    (ha : a ≠ 0) (dw : w.natDegree ≤ 5) (e : q*w = a*red2 f) : False := by
  rw [df] at e
  have hd : q ∣ a := (coprimeG hq dq).pow_right.dvd_of_dvd_mul_right ⟨w,e.symm⟩
  have dl := natDegree_le_of_dvd hd ha
  have hdg := congrArg natDegree e
  rw [natDegree_mul ha (pow_ne_zero 2 irrG2.ne_zero),natDegree_pow,degG2] at hdg
  have := natDegree_mul_le (p:=q) (q:=w)
  omega

lemma unitConst {p : (ZMod 2)[X]} (h : p ≠ 0) (d : p.natDegree = 0) : IsUnit p := by
  rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree h,d]
  rfl

lemma primeLin {p : (ZMod 2)[X]} (h : p ≠ 0) (d : p.natDegree = 1) : Prime p := by
  apply Irreducible.prime
  apply irreducible_of_degree_eq_one
  rw [degree_eq_natDegree h,d]
  rfl

lemma dividesFromSquare {l b : (ZMod 2)[X]} (hl : l ≠ 0) (dl : l.natDegree ≤ 1)
    (h : l ∣ b^2) : l ∣ b := by
  by_cases h0 : l.natDegree = 0
  · exact (unitConst hl h0).dvd
  exact (primeLin hl (by omega)).dvd_of_dvd_pow h

lemma dividesFromCube {q b : (ZMod 2)[X]} (hq : q ≠ 0) (dq : q.natDegree ≤ 2)
    (h : q^2 ∣ b^3) : q ∣ b := by
  by_cases h0 : q.natDegree = 0
  · exact (unitConst hq h0).dvd
  obtain ⟨l,hl,r,hr⟩ := Polynomial.exists_irreducible_of_natDegree_pos (Nat.pos_of_ne_zero h0)
  have hrn : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hq : l*r ≠ 0)
  rw [hr,natDegree_mul hl.ne_zero hrn] at dq
  rw [hr,mul_pow] at h
  have hlb : l ∣ b := hl.prime.dvd_of_dvd_pow (dvd_trans
    (dvd_mul_of_dvd_left (dvd_pow_self l (by decide : 2 ≠ 0)) (r^2)) h)
  obtain ⟨b,rfl⟩ := hlb
  rw [hr]
  apply mul_dvd_mul_left
  by_cases dr : r.natDegree = 0
  · exact (unitConst hrn dr).dvd
  have d₁ := hl.natDegree_pos
  have rp := primeLin hrn (by omega)
  rw [mul_pow,show l^3*b^3 = l^2*(l*b^3) by ring,mul_dvd_mul_iff_left (pow_ne_zero 2 hl.ne_zero)] at h
  by_contra hbad
  have hbc : IsCoprime r b := (rp.irreducible.coprime_iff_not_dvd).mpr hbad
  have hr2 : r^2 ∣ l := hbc.pow_left.pow_right.dvd_of_dvd_mul_right h
  have := natDegree_le_of_dvd hr2 hl.ne_zero
  rw [natDegree_pow] at this
  omega

lemma linearFactor {l b z : (ZMod 2)[X]} (hl : l ≠ 0) (dl : l.natDegree ≤ 1)
    (dz : z.natDegree ≤ 5) (hz : b^2 = l*z) :
    ∃ r : (ZMod 2)[X], r.natDegree ≤ 2 ∧ b = l*r := by
  obtain ⟨r,hr⟩ := dividesFromSquare hl dl (b:=b) ⟨z,hz⟩
  refine ⟨r,?_,hr⟩
  by_cases hn : r = 0
  · simp [hn]
  have dsq := congrArg natDegree hz
  rw [natDegree_pow,hr,natDegree_mul hl hn] at dsq
  have := natDegree_mul_le (p:=l) (q:=z)
  omega

lemma quadraticFactor {q b z : (ZMod 2)[X]} (hq : q ≠ 0) (dq : q.natDegree ≤ 2)
    (dz : z.natDegree ≤ 2) (hz : b^2 = q^2*z) :
    ∃ r : (ZMod 2)[X], r.natDegree ≤ 1 ∧ b = q*r := by
  have hd : q^2 ∣ b^3 := ⟨z*b,by linear_combination b*hz⟩
  obtain ⟨r,hr⟩ := dividesFromCube hq dq hd
  refine ⟨r,?_,hr⟩
  by_cases hn : r = 0
  · simp [hn]
  have dsq := congrArg natDegree hz
  rw [natDegree_pow,hr,natDegree_mul hq hn] at dsq
  have := natDegree_mul_le (p:=q^2) (q:=z)
  rw [natDegree_pow] at this
  omega

lemma cubeFactor {q b z : (ZMod 2)[X]} (hq : q ≠ 0) (dq : q.natDegree ≤ 2)
    (dz : z.natDegree ≤ 5) (hz : b^3 = q^2*z) :
    ∃ r : (ZMod 2)[X], r.natDegree ≤ 1 ∧ b = q*r := by
  obtain ⟨r,hr⟩ := dividesFromCube hq dq (b:=b) ⟨z,hz⟩
  refine ⟨r,?_,hr⟩
  by_cases hn : r = 0
  · simp [hn]
  have dc := congrArg natDegree hz
  rw [natDegree_pow,hr,natDegree_mul hq hn] at dc
  have := natDegree_mul_le (p:=q^2) (q:=z)
  rw [natDegree_pow] at this
  omega

lemma noCommon {q b w a r t : (ZMod 2)[X]} (hq : q ≠ 0) (dq : q.natDegree ≤ 2)
    (hb : ¬ ∃ l : (ZMod 2)[X], l.natDegree ≤ 1 ∧ b = q*l)
    (hw : b^2 = q*w) (dw : w.natDegree ≤ 4)
    (da' : a.natDegree ≤ 1) (dr : r.natDegree ≤ 1) (dt' : t.natDegree ≤ 3)
    (eq : q = a*r) (ew : w = a*t) : False := by
  have rn : r ≠ 0 := right_ne_zero_of_mul (eq ▸ hq : a*r ≠ 0)
  obtain ⟨y,dy,ey⟩ := linearFactor rn dr (degProd da' dw)
    (b:=b) (by rw [hw,eq];ring)
  apply hb
  apply cubeFactor hq dq (degProd dt' dy)
  linear_combination b*hw + q*b*ew + q*a*t*ey - q*t*y*eq

end X13.Dyadic
