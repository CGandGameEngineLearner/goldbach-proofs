import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Positivity
import Conjectures.Goldbach.FctCube8.P03

/- Quadratic reciprocity for divisors of Q and 3Q + 2P. -/
namespace RdsDeep
local instance prime41 : Fact (Nat.Prime 41) := ⟨by decide⟩

private theorem residueNat (d : ℕ)
    (ok : ∀ p : ℕ, Nat.Prime p → p ∣ d → IsSquare (41 : ZMod p)) :
    IsSquare (d : ZMod 41) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h : d ≤ 1
    · interval_cases d <;> simp
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    obtain ⟨k,eq⟩ := hpd
    have kd : k < d := by
      have kp : 0 < k := by
        by_contra! e
        have ek : k = 0 := by omega
        simp [ek] at eq
        omega
      have := Nat.mul_le_mul_right k hp.two_le
      omega
    have hk := ih k kd (fun l hl dv => ok l hl (eq.symm ▸ dvd_mul_of_dvd_right dv p))
    have a := ok p hp ⟨k,eq⟩
    have b : IsSquare (p : ZMod 41) := by
      by_cases e : p = 2
      · subst p
        exact ⟨17, by decide⟩
      let : Fact (Nat.Prime p) := ⟨hp⟩
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=41) (by decide) e).mpr
      simpa using a
    rw [eq,Nat.cast_mul]
    exact b.mul hk

private theorem residue (D : ℤ)
    (ok : ∀ p : ℕ, Nat.Prime p → (p:ℤ) ∣ D → IsSquare (41 : ZMod p)) :
    IsSquare (D : ZMod 41) := by
  have sq := residueNat D.natAbs fun p hp dv => ok p hp (Int.natCast_dvd.mpr dv)
  rw [← Int.cast_natCast,Int.natCast_natAbs] at sq
  rcases le_total 0 D with h|h
  · rwa [abs_of_nonneg h] at sq
  rw [abs_of_nonpos h, Int.cast_neg] at sq
  have m : IsSquare (-1 : ZMod 41) := ⟨9,by decide⟩
  simpa using m.mul sq

private theorem cancelSq {p : ℕ} [Fact (Nat.Prime p)] {y a : ZMod p}
    (ha : a ≠ 0) (e : y^2 = 41*a^2) : IsSquare (41 : ZMod p) := by
  refine ⟨y/a,?_⟩
  rw [← sq, div_pow, e, mul_div_cancel_right₀ _ (pow_ne_zero _ ha)]

private theorem two3 : (2 : ZMod 3) ≠ 0 := by decide

private theorem fromFirst {P Q Y : ℤ} (cop : IsCoprime P Q) (p3 : ¬ 3 ∣ P)
    (hy : (5*Q^2-4*P*Q-5*P^2)^2+(Q^2-4*P^2)^2=Y^2) :
    IsSquare (Q : ZMod 41) ∧ IsSquare ((3*Q+2*P : ℤ) : ZMod 41) := by
  have key (p : ℕ) (pr : Nat.Prime p) (e : (P : ZMod p) = 0) : (Q : ZMod p) ≠ 0 := by
    obtain ⟨a,b,h⟩ := cop
    intro f
    have u := congrArg (fun x : ℤ => (x : ZMod p)) h
    push_cast at u
    rw [e,f,mul_zero,mul_zero,zero_add] at u
    let : Fact (Nat.Prime p) := ⟨pr⟩
    exact zero_ne_one u
  constructor
  · apply residue
    intro p pr dv
    let : Fact (Nat.Prime p) := ⟨pr⟩
    have q := (ZMod.intCast_zmod_eq_zero_iff_dvd Q p).mpr dv
    have a : (P : ZMod p) ≠ 0 := fun e => key p pr e q
    have eq := congrArg (fun x : ℤ => (x : ZMod p)) hy
    push_cast at eq
    rw [q] at eq
    apply cancelSq (y:=(Y:ZMod p)) (pow_ne_zero 2 a)
    linear_combination -eq
  · apply residue
    intro p pr dv
    let : Fact (Nat.Prime p) := ⟨pr⟩
    by_cases five : p = 5
    · subst p; exact ⟨1, by rfl⟩
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr dv
    push_cast at d
    have ne3 : (3:ZMod p) ≠ 0 := by
      intro e
      have h : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using e)
      have pe := (Nat.prime_three.eq_one_or_self_of_dvd p h).resolve_left pr.ne_one
      subst p
      rw [e,zero_mul,zero_add] at d
      exact p3 ((ZMod.intCast_zmod_eq_zero_iff_dvd P 3).mp
        ((mul_eq_zero.mp d).resolve_left two3))
    have ne5 : (5:ZMod p) ≠ 0 := by
      intro e
      have h : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using e)
      exact five (((show Nat.Prime 5 by decide).eq_one_or_self_of_dvd p h).resolve_left pr.ne_one)
    have np : (P:ZMod p) ≠ 0 := by
      intro e
      rw [e,mul_zero,add_zero] at d
      exact key p pr e ((mul_eq_zero.mp d).resolve_left ne3)
    have eq := congrArg (fun x : ℤ => (x : ZMod p)) hy
    push_cast at eq
    apply cancelSq (y:=9*(Y:ZMod p)) (mul_ne_zero ne5 (pow_ne_zero 2 np))
    have v : 3*(Q:ZMod p) = -2*P := by linear_combination d
    calc
      _ = (5*(3*(Q:ZMod p))^2 - 12*P*(3*Q)-45*P^2)^2 +
          ((3*Q)^2-36*P^2)^2 := by linear_combination -81*eq
      _ = _ := by rw [v];ring
end RdsDeep

/- Primitive triples and the finite square tests at 5 and 41. -/
namespace RdsDeep

private theorem params {t x : ℤ} (xo : x % 2 = 1) (hs : IsSquare (t^2+x^2)) :
    ∃ m n : ℤ, x = (Int.gcd t x : ℤ)*(m^2-n^2) ∧ t = (Int.gcd t x : ℤ)*(2*m*n) := by
  obtain ⟨z,h⟩ := hs
  have tr : PythagoreanTriple t x z := by unfold PythagoreanTriple; simpa only [sq] using h
  have pos : 0 < Int.gcd t x := by
    by_contra! he
    have := (Int.gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero he)).2
    omega
  have a := (Int.mul_ediv_cancel' (Int.gcd_dvd_left t x)).symm
  have b := (Int.mul_ediv_cancel' (Int.gcd_dvd_right t x)).symm
  obtain ⟨m,n,⟨ht,hx⟩|⟨ht,hx⟩,_⟩ :=
    tr.normalize.isPrimitiveClassified_of_coprime (Int.gcd_div_gcd_div_gcd pos)
  · rw [hx] at b
    have : x = 2*((Int.gcd t x:ℤ)*m*n) := by linear_combination b
    omega
  rw [ht] at a
  rw [hx] at b
  exact ⟨m,n,b,a⟩

private theorem pairQR {p : ℕ} {i : ZMod p} (hi : i^2 = -1) {x t d m n : ℤ}
    (h : x = d*(m^2-n^2)) (k : t = d*(2*m*n)) :
    IsSquare ((d:ZMod p)*(x+i*t)) ∧ IsSquare ((d:ZMod p)*(x-i*t)) := by
  rw [h,k]
  push_cast
  constructor
  · refine ⟨d*((m:ZMod p)+i*n),?_⟩
    linear_combination - ((d:ZMod p)*n)^2 * hi
  · refine ⟨d*((m:ZMod p)-i*n),?_⟩
    linear_combination - ((d:ZMod p)*n)^2 * hi

private def good (a : ZMod 41) : Prop := a^21 = a
local instance goodDec : DecidablePred good := fun a => inferInstanceAs (Decidable (a^21 = a))
private theorem goodOfSq {x : ZMod 41} (h : IsSquare x) : good x := by
  obtain ⟨a,rfl⟩ := h
  exact (show ∀ u : ZMod 41, good (u*u) by decide) a

private def pairGood (x y d : ZMod 41) : Prop := good (d*(x+9*y)) ∧ good (d*(x-9*y))
local instance pairGoodDec (x y d : ZMod 41) : Decidable (pairGood x y d) := by unfold pairGood; infer_instance

private theorem slopes : ∀ q : ZMod 41, good q → good (3*q+2) → good (2*q-3) →
    q = 1 ∨ q = 2 ∨ q = 20 ∨ q = 32 ∨ q = 40 := by decide

private theorem goodPairSame (q : ZMod 41) (hq : good q) (hl : good (3*q+2)) (hr : good (2*q-3))
    (g k : ℕ) (hg : g = 1 ∨ g = 161) (hk : k = 1 ∨ k = 161)
    (hb : pairGood (q^2-4) (5*q^2-4*q-5) g)
    (hc : pairGood (4*q^2-1) (5*q^2-4*q-5) k) : g = k := by
  rcases hg with rfl|rfl <;> rcases hk with rfl|rfl <;> try rfl
  all_goals
    rcases slopes q hq hl hr with rfl|rfl|rfl|rfl|rfl <;> revert hb hc <;> decide

private theorem fiveTest (d : ℕ) (hd : d ∣ 161) (s : IsSquare (d : ZMod 5)) :
    d = 1 ∨ d = 161 := by
  have cases : ∀ n : Fin 162, n.val ∣ 161 →
      n.val = 1 ∨ n.val = 7 ∨ n.val = 23 ∨ n.val = 161 := by decide +kernel
  have dl := Nat.le_of_dvd (by decide : 0 < 161) hd
  have l : d = 1 ∨ d = 7 ∨ d = 23 ∨ d = 161 := cases ⟨d,by omega⟩ hd
  obtain ⟨a,ha⟩ := s
  rcases l with h|h|h|h
  · exact .inl h
  · subst d
    exact False.elim ((show ∀ z : ZMod 5, ((7:ℕ):ZMod 5) ≠ z*z by decide) a ha)
  · subst d
    exact False.elim ((show ∀ z : ZMod 5, ((23:ℕ):ZMod 5) ≠ z*z by decide) a ha)
  · exact .inr h

private theorem fiveScale {P Q b c t : ℤ}
    (hb : b = Q^2-4*P^2) (hc : c = 4*Q^2-P^2) (ht : t = b+c-4*P*Q)
    (nb : ¬ 5 ∣ b)
    {g k : ℕ} {m n u v : ℤ}
    (a : b = g*(m^2-n^2)) (e : t = g*(2*m*n))
    (f : c = k*(u^2-v^2)) (j : t = k*(2*u*v)) :
    IsSquare (g : ZMod 5) ∧ IsSquare (k : ZMod 5) := by
  have A := pairQR (p:=5) (i:=2) (by decide) a e
  have B := pairQR (p:=5) (i:=2) (by decide) f j
  have nz : (b : ZMod 5) ≠ 0 := fun h => nb ((ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp h)
  rw [ht,hc,hb] at A B
  rw [hb] at nz
  push_cast at A B nz
  have aux (x y : ZMod 5) (hn : x^2-4*y^2 ≠ 0) :
      (x^2-4*y^2+2*(x^2-4*y^2+(4*x^2-y^2)-4*y*x) = 1 ∨
       x^2-4*y^2-2*(x^2-4*y^2+(4*x^2-y^2)-4*y*x) = 1 ∨
       x^2-4*y^2+2*(x^2-4*y^2+(4*x^2-y^2)-4*y*x) = -1 ∨
       x^2-4*y^2-2*(x^2-4*y^2+(4*x^2-y^2)-4*y*x) = -1) ∧
      (4*x^2-y^2+2*(x^2-4*y^2+(4*x^2-y^2)-4*y*x) = 1 ∨
       4*x^2-y^2-2*(x^2-4*y^2+(4*x^2-y^2)-4*y*x) = 1 ∨
       4*x^2-y^2+2*(x^2-4*y^2+(4*x^2-y^2)-4*y*x) = -1 ∨
       4*x^2-y^2-2*(x^2-4*y^2+(4*x^2-y^2)-4*y*x) = -1) := by
    revert hn x y
    decide
  have get {x y d : ZMod 5} (h : IsSquare (d*x) ∧ IsSquare (d*y))
      (l : x = 1 ∨ y = 1 ∨ x = -1 ∨ y = -1) : IsSquare d := by
    have sn : IsSquare (-1 : ZMod 5) := ⟨2,by decide⟩
    rcases l with rfl|rfl|rfl|rfl
    · simpa using h.1
    · simpa using h.2
    · simpa using h.1.mul sn
    · simpa using h.2.mul sn
  exact ⟨get A (aux Q P nz).1, get B (aux Q P nz).2⟩
end RdsDeep

/- The two primitive triples must have the same scale. -/
namespace RdsDeep
local instance primal : Fact (Nat.Prime 41) := ⟨by decide⟩

private theorem normPair {P x t : ℤ} {d : ℕ} {X T : ZMod 41} (hp : (P:ZMod 41) ≠ 0)
    (hx : (x:ZMod 41) = X*P^2) (ht : (t:ZMod 41) = T*P^2)
    {m n : ℤ} (a : x = d*(m^2-n^2)) (e : t = d*(2*m*n)) : pairGood X T d := by
  have h := pairQR (p:=41) (i:=9) (by decide) a e
  rw [hx,ht] at h
  push_cast at h
  have hp2 : IsSquare ((P:ZMod 41)^2) := ⟨_,sq _⟩
  constructor
  · apply goodOfSq
    convert h.1.div hp2 using 1
    field_simp
  · apply goodOfSq
    convert h.2.div hp2 using 1
    field_simp

private theorem equalScale {P Q b c t : ℤ}
    (cop : IsCoprime P Q)
    (hb : b = Q^2-4*P^2) (hc : c = 4*Q^2-P^2) (ht : t = b+c-4*P*Q)
    (nb : ¬ 5 ∣ b)
    (pr : ∀ p : ℕ, Nat.Prime p → (p:ℤ) ∣ P*Q → IsSquare (26 : ZMod p) ∧ IsSquare (41 : ZMod p))
    {g k : ℕ} (dg : g ∣ 161) (dk : k ∣ 161) {m n u v : ℤ}
    (a : b = g*(m^2-n^2)) (e : t = g*(2*m*n))
    (f : c = k*(u^2-v^2)) (j : t = k*(2*u*v))
    (s1 : IsSquare (t^2+b^2)) (s2 : IsSquare (t^2+c^2)) : g = k := by
  have sd := fiveScale hb hc ht nb a e f j
  have hp : (P : ZMod 41) ≠ 0 := by
    intro e0
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd P 41).mp e0
    exact (show ¬good 26 by unfold good; decide) (goodOfSq (pr 41 (by decide) (dvd_mul_of_dvd_left h Q)).1)
  have nd : ¬ (3:ℤ) ∣ P*Q := by
    intro h
    obtain ⟨z,hz⟩ := (pr 3 (by decide) h).1
    exact (show ∀ z : ZMod 3, 26 ≠ z*z by decide) z hz
  obtain ⟨y,hy⟩ := s1
  obtain ⟨z,hz⟩ := s2
  rw [ht,hb,hc] at hy hz
  obtain ⟨sqQ,sqL⟩ := fromFirst (Y:=y) cop (fun h => nd (dvd_mul_of_dvd_left h Q))
    (by linear_combination hy)
  obtain ⟨sqP',sqR⟩ := fromFirst (Y:=z) cop.symm.neg_right
    (fun h => nd (dvd_mul_of_dvd_right h P)) (by linear_combination hz)
  push_cast at sqP' sqL sqR
  have minus : IsSquare (-1 : ZMod 41) := ⟨9,by decide⟩
  have sqP : IsSquare (P:ZMod 41) := by simpa using minus.mul sqP'
  let q := (Q:ZMod 41)/P
  have hl : IsSquare (3*q+2) := by
    convert sqL.div sqP using 1
    dsimp [q]
    field_simp
  have hr : IsSquare (2*q-3) := by
    convert sqR.div sqP using 1
    dsimp [q]
    field_simp
    ring
  have hq : (Q:ZMod 41) = q*P := (div_mul_cancel₀ _ hp).symm
  have t0 : (t:ZMod 41) = (5*q^2-4*q-5)*P^2 := by
    rw [ht,hb,hc]
    push_cast
    rw [hq]
    ring
  apply goodPairSame q (goodOfSq (sqQ.div sqP)) (goodOfSq hl) (goodOfSq hr) g k
    (fiveTest g dg sd.1) (fiveTest k dk sd.2)
  · apply normPair hp _ t0 a e
    rw [hb]
    push_cast
    rw [hq]
    ring
  · apply normPair hp _ t0 f j
    rw [hc]
    push_cast
    rw [hq]
    ring
end RdsDeep

/- Conjugate chords and the nonexistence of a rational right triangle of area one. -/
namespace RdsDeep
private theorem cubicBound {x y : ℚ} (e : x^3-x = y^2) : x ≤ 1 := by
  by_contra! h
  have pos : 0 < x := by linarith
  have xp : 0 < x^2-1 := by nlinarith
  have yp : 0 < |y| := abs_pos.mpr (by
    intro he
    rw [he] at e
    nlinarith [mul_pos pos xp])
  apply FermatTriangle.not_congruent_one
  refine ⟨(x^2-1)/|y|, 2*x/|y|, (x^2+1)/|y|, div_pos xp yp, by positivity, ?_, ?_⟩
  · field_simp
    ring
  · rw [div_mul_div_comm, ← sq, sq_abs]
    apply (div_eq_iff (by rw [←sq_abs]; positivity : y^2 ≠ 0)).mpr
    linear_combination 2*e

private theorem chord (a b c d : ℚ) (hb : b ≠ 0)
    (h : c^2-d^2 = a^3-3*a*b^2-a) (k : 2*c*d = 3*a^2*b-b^3-b) :
    d^2 ≤ (1+2*a)*b^2 := by
  let u := d/b
  have hu : u*b = d := div_mul_cancel₀ _ hb
  rw [← hu] at h k
  have w : 2*c*u = 3*a^2-b^2-1 := by
    apply mul_right_cancel₀ hb
    linear_combination k
  have eq : (u^2-2*a)^3-(u^2-2*a) = (c+u*((u^2-2*a)-a))^2 := by
    linear_combination -h - (u^2-3*a)*w
  have r := cubicBound eq
  rw [← hu,mul_pow]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg b)

private theorem obstruction (a b c d : ℚ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : c^2-d^2 = a^3-3*a*b^2-a) (k : 2*c*d = 3*a^2*b-b^3-b) : False := by
  have i := chord a b c d hb h k
  have j := chord (-a) b d c hb (by linear_combination -h) (by linear_combination k)
  have ub : c^2+d^2 ≤ 2*b^2 := by linarith
  have ub2 := pow_le_pow_left₀ (show 0 ≤ c^2+d^2 by positivity) ub 2
  have e : (c^2+d^2)^2 = (a^2+b^2)*((a^2+b^2-1)^2+4*b^2) := by
    linear_combination (c^2-d^2+(a^3-3*a*b^2-a))*h + (2*c*d+(3*a^2*b-b^3-b))*k
  rw [e] at ub2
  have p := mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb)
  have q := mul_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)) (sq_nonneg (a^2+b^2-1))
  linarith
end RdsDeep

/- A Gaussian rational point on the cubic, with both coordinates of its abscissa nonzero. -/
namespace RdsDeep
open Complex

private def Gauss (z : ℂ) : Prop := ∃ a b : ℚ, z.re = (a:ℝ) ∧ z.im = (b:ℝ)

private theorem Gauss.mul {z w : ℂ} (hz : Gauss z) (hw : Gauss w) : Gauss (z*w) := by
  obtain ⟨a,b,ha,hb⟩ := hz
  obtain ⟨c,d,hc,hd⟩ := hw
  exact ⟨a*c-b*d,a*d+b*c,by simp [mul_re,ha,hb,hc,hd],by simp [mul_im,ha,hb,hc,hd]⟩

private theorem Gauss.div {z w : ℂ} (hz : Gauss z) (hw : Gauss w) : Gauss (z/w) := by
  obtain ⟨a,b,ha,hb⟩ := hz
  obtain ⟨c,d,hc,hd⟩ := hw
  exact ⟨a*c/(c*c+d*d)+b*d/(c*c+d*d),b*c/(c*c+d*d)-a*d/(c*c+d*d),
    by simp [div_re,normSq_apply,ha,hb,hc,hd],by simp [div_im,normSq_apply,ha,hb,hc,hd]⟩

private theorem offAxes {z w : ℂ} (hz : Gauss z) (hw : Gauss w) (ha : z.re ≠ 0) (hb : z.im ≠ 0)
    (eq : z^3-z = w^2) : False := by
  obtain ⟨a,b,ha',hb'⟩ := hz
  obtain ⟨c,d,hc,hd⟩ := hw
  have f := congrArg Complex.re eq
  have g := congrArg Complex.im eq
  simp only [show z^3 = z*z*z by ring,sq,sub_re,sub_im,mul_re,mul_im,ha',hb',hc,hd] at f g
  apply obstruction a b c d
  · intro e; simp [e] at ha'; exact ha ha'
  · intro e; simp [e] at hb'; exact hb hb'
  · have e : (c:ℝ)^2-d^2 = (a:ℝ)^3-3*a*b^2-a := by linear_combination -f
    exact_mod_cast e
  · have e : 2*(c:ℝ)*d = 3*(a:ℝ)^2*b-b^3-b := by linear_combination -g
    exact_mod_cast e

private theorem factorCubic {X W A B J M V : ℂ}
    (nw : W ≠ 0) (nv : V ≠ 0)
    (prod : X*(X+W)*(X-W) = 2*I*A^2*B^2*J)
    (ratio : J*V^2 = -W*M^2) :
    (X/W)^3-X/W = ((1-I)*A*B*M/(W*V))^2 := by
  have hi : (1-I)^2 = -2*I := by linear_combination I_sq
  calc
    _ = X*(X+W)*(X-W)/W^3 := by field_simp; ring
    _ = _ := by
      rw [prod,div_pow,mul_pow,mul_pow,mul_pow,hi]
      apply (div_eq_div_iff (pow_ne_zero 3 nw) (pow_ne_zero 2 (mul_ne_zero nw nv))).mpr
      linear_combination 2*I*A^2*B^2*W^2*ratio

private theorem numerator {P Q h b c t : ℂ} (eh : h = 4*P*Q) (eb : b = Q^2-4*P^2)
    (ec : c = 4*Q^2-P^2) (et : t = b+c-h) :
    (b+I*h)*((b+I*h)+(t-I*c))*((b+I*h)-(t-I*c)) =
      2*I*(Q+I*(2*P))^2*(2*Q-I*P)^2*(t+I*b) := by
  have f : b+I*h = (Q+I*(2*P))^2 := by
    rw [eb,eh]
    linear_combination -4*P^2*I_sq
  have g : (b+I*h)+(t-I*c) = (1-I)*(t+I*b) := by
    rw [et]
    linear_combination b*I_sq
  have k : (b+I*h)-(t-I*c) = (1+I)*(h+I*c) := by
    rw [et]
    linear_combination -c*I_sq
  have j : h+I*c = I*(2*Q-I*P)^2 := by
    rw [eh,ec]
    linear_combination (4*Q*P-I*P^2)*I_sq
  rw [g,k,j,f]
  have l : (1-I)*(1+I) = 2 := by linear_combination -I_sq
  linear_combination I*(Q+I*(2*P))^2*(2*Q-I*P)^2*(t+I*b)*l

private theorem denominators {g b c t m n u v : ℂ}
    (eb : b = g*(m^2-n^2)) (et : t = g*(2*m*n))
    (ec : c = g*(u^2-v^2)) (et' : t = g*(2*u*v)) (nw : t-I*c ≠ 0) :
    u+I*v ≠ 0 ∧ (t+I*b)*(u+I*v)^2 = -(t-I*c)*(m-I*n)^2 := by
  have f : t+I*b = I*g*(m-I*n)^2 := by
    rw [et,eb]
    linear_combination g*(2*m*n-I*n^2)*I_sq
  have k : t-I*c = -I*g*(u+I*v)^2 := by
    rw [et',ec]
    linear_combination g*(2*u*v+I*v^2)*I_sq
  constructor
  · intro he
    apply nw
    rw [k,he]
    ring
  · rw [f,k]
    ring

private theorem nonzeroParts {b c t h : ℤ} (nb : b < 0) (pc : 0 < c) (nt : t < 0)
    (ph : 0 < h) (pn : 0 < b+c) (et : t = b+c-h) :
    (t-I*(c:ℂ)) ≠ 0 ∧ (((b:ℂ)+I*h)/(t-I*c)).re ≠ 0 ∧ (((b:ℂ)+I*h)/(t-I*c)).im ≠ 0 := by
  have nw : (t-I*(c:ℂ)) ≠ 0 := by
    intro e
    have h0 := congrArg Complex.re e
    simp [mul_re] at h0
    omega
  have re : b*t-h*c < 0 := by
    rw [et]
    have hn := mul_neg_of_neg_of_pos (show b-h < 0 by omega) pn
    linarith
  have im : h*t+b*c < 0 := add_neg (mul_neg_of_pos_of_neg ph nt) (mul_neg_of_neg_of_pos nb pc)
  have d := (Complex.normSq_pos.mpr nw).ne'
  refine ⟨nw,?_,?_⟩
  · rw [div_re,← add_div]
    apply div_ne_zero _ d
    simp only [intCast_re,intCast_im,add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im]
    have rr : (b:ℝ)*t-h*c < 0 := by exact_mod_cast re
    linarith
  · rw [div_im,← sub_div]
    apply div_ne_zero _ d
    simp only [intCast_re,intCast_im,add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im]
    have ri : (h:ℝ)*t+b*c < 0 := by exact_mod_cast im
    linarith

private theorem finish {P Q b c h t g m n u v : ℤ}
    (hp : 0 < P) (lt : P < Q)
    (eh : h = 4*P*Q) (eb : b = Q^2-4*P^2) (ec : c = 4*Q^2-P^2) (et : t = b+c-h)
    (ch : c < h)
    (a : b = g*(m^2-n^2)) (e : t = g*(2*m*n))
    (f : c = g*(u^2-v^2)) (j : t = g*(2*u*v)) : False := by
  have hq : 0 < Q := hp.trans lt
  have ph : 0 < h := by rw [eh]; positivity
  have lt2 : P^2 < Q^2 := by nlinarith
  have pc : 0 < c := by nlinarith
  have pn : 0 < b+c := by linarith
  have nb : b < 0 := by nlinarith [sq_nonneg (P-Q)]
  have nt : t < 0 := by linarith
  obtain ⟨nw,nr,ni⟩ := nonzeroParts nb pc nt ph pn et
  have num := numerator (P:=(P:ℂ)) (Q:=(Q:ℂ)) (b:=(b:ℂ)) (c:=(c:ℂ)) (t:=(t:ℂ)) (h:=(h:ℂ))
    (by exact_mod_cast eh) (by exact_mod_cast eb) (by exact_mod_cast ec) (by exact_mod_cast et)
  obtain ⟨nv,rat⟩ := denominators (g:=(g:ℂ)) (m:=(m:ℂ)) (n:=(n:ℂ)) (u:=(u:ℂ)) (v:=(v:ℂ))
    (b:=(b:ℂ)) (by exact_mod_cast a) (by exact_mod_cast e) (by exact_mod_cast f)
    (by exact_mod_cast j) nw
  apply offAxes _ _ nr ni (factorCubic nw nv num rat)
  · apply Gauss.div
    · exact ⟨b,h,by simp [mul_re],by simp [mul_im]⟩
    · exact ⟨t,-(c:ℚ),by simp [mul_re],by simp [mul_im]⟩
  · apply Gauss.div
    · apply Gauss.mul
      · apply Gauss.mul
        · apply Gauss.mul
          · exact ⟨1,-1,by simp,by simp⟩
          · exact ⟨Q,2*(P:ℚ),by simp [mul_re],by simp [mul_im]⟩
        · exact ⟨2*(Q:ℚ),-(P:ℚ),by simp [mul_re],by simp [mul_im]⟩
      · exact ⟨m,-(n:ℚ),by simp [mul_re],by simp [mul_im]⟩
    · apply Gauss.mul
      · exact ⟨t,-(c:ℚ),by simp [mul_re],by simp [mul_im]⟩
      · exact ⟨u,v,by simp [mul_re],by simp [mul_im]⟩
end RdsDeep

theorem Conjectures.RationalDistanceSquare.Case3p33tb : (by
  classical
  exact (
    ∀ P Q : ℤ, 0 < P → P < Q → Odd P → Odd Q → Int.gcd P Q = 1 →
      let h := 4*P*Q
      let b := Q^2-4*P^2
      let c := 4*Q^2-P^2
      let t := b+c-h
      c < h → h.natAbs.primeFactors.card = 3 →
      Int.gcd h b = 1 → Int.gcd h c = 1 → Nat.gcd (Int.gcd t b) (b+c).natAbs = 1 →
      (125 ∣ (b+c) ∧ ¬ 5 ∣ t ∧ ¬ 5 ∣ b ∧ 25 ∣ t^2+b^2) → 25080 ∣ b+c → Int.gcd t b ∣ 161 → Int.gcd t c ∣ 161 →
      (∀ p : ℕ, Nat.Prime p → (p:ℤ) ∣ P*Q →
              IsSquare (26 : ZMod p) ∧ IsSquare (41 : ZMod p)) →
      IsSquare (t^2+b^2) → ¬ IsSquare (t^2+c^2))) := by
  intro P Q hp lt op oq cop h b c t ch _ _ _ _ h5 _ gb gc pr s1 s2
  have ob : b % 2 = 1 := by
    obtain ⟨z,hz⟩ := oq
    have e : b = 2*(2*z^2+2*z-2*P^2)+1 := by dsimp [b]; rw [hz]; ring
    exact Int.odd_iff.mp ⟨_,e⟩
  have oc : c % 2 = 1 := by
    obtain ⟨z,hz⟩ := op
    have e : c = 2*(2*Q^2-2*z^2-2*z-1)+1 := by dsimp [c]; rw [hz]; ring
    exact Int.odd_iff.mp ⟨_,e⟩
  obtain ⟨m,n,a,e⟩ := RdsDeep.params ob s1
  obtain ⟨u,v,f,j⟩ := RdsDeep.params oc s2
  have eq := RdsDeep.equalScale (Int.isCoprime_iff_gcd_eq_one.mpr cop)
    (b:=b) (c:=c) (t:=t) rfl rfl rfl h5.2.2.1 pr gb gc a e f j s1 s2
  rw [← eq] at f j
  exact RdsDeep.finish hp lt (h:=h) rfl rfl rfl rfl ch a e f j
