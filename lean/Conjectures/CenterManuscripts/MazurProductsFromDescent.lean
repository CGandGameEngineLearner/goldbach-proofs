import Mathlib
import Conjectures.CenterManuscripts.MazurElevenModel

namespace FullTwo
open WeierstrassCurve Affine Affine.Point OrbitStep

variable {E : Affine ℚ} {a b c : ℚ}

/-- The three distinct finite abscissas of nonzero two-torsion points. -/
structure Roots (E : Affine ℚ) (a b c : ℚ) : Prop where
  ha : den a E = 0
  hb : den b E = 0
  hc : den c E = 0
  ab : a ≠ b
  bc : b ≠ c
  ac : a ≠ c

lemma Roots.coefficients (S : Roots E a b c) :
    E.b₂ = -4*(a+b+c) ∧ E.b₄ = 2*(a*b+a*c+b*c) ∧ E.b₆ = -4*a*b*c := by
  have ha := S.ha
  have hb := S.hb
  have hc := S.hc
  unfold den at ha hb hc
  have line (u v : ℚ) (p : 4*u^3+E.b₂*u^2+2*E.b₄*u+E.b₆=0)
      (q : 4*v^3+E.b₂*v^2+2*E.b₄*v+E.b₆=0) (ne : u ≠ v) :
      4*(u^2+u*v+v^2)+E.b₂*(u+v)+2*E.b₄ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination p - q
  have l := line a b ha hb S.ab
  have m := line a c ha hc S.ac
  have h2 : E.b₂ = -4*(a+b+c) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr S.bc)
    linear_combination l - m
  rw [h2] at l ha
  have h4 : E.b₄ = 2*(a*b+a*c+b*c) := by linear_combination l/2
  rw [h4] at ha
  exact ⟨h2,h4,by linear_combination ha⟩

/-- The equation relating the abscissa and its double, translated to the
    three roots. The nonvanishing clause controls the exceptional fibers. -/
def Tangent (A B C d : ℚ) : Prop :=
  A*B*C ≠ 0 ∧ (A*B+A*C+B*C)^2 = 4*A*B*C*(A+B+C+d)

lemma Roots.tangent (S : Roots E a b c) (P : E.Point) (hp : P + P ≠ 0) :
    Tangent (x P-a) (x P-b) (x P-c) (x (P+P) - x P) := by
  obtain ⟨w,nz,eq⟩ := sym2x_add_sub_eq_addSubMap_sym2x P P
  rw [sub_self] at eq
  have du : den (x P) E ≠ 0 ∧ x (P+P) * den (x P) E = num (x P) E := by
    cases P with
    | zero => exact (hp rfl).elim
    | some X Y H =>
      rw [addSubMap_sym2x_some_self H] at eq
      have h0 := congrFun eq 0
      have h1 := congrFun eq 1
      simp [sym2x,affine _ hp] at h0 h1
      simp only [x,den,num,xRep_some,Matrix.cons_val_zero]
      rw [← h1,mul_comm]
      exact ⟨nz,h0⟩
  obtain ⟨h2,h4,h6⟩ := S.coefficients
  have h8 := E.b_relation
  obtain ⟨nz',du⟩ := du
  unfold den at nz'
  unfold num den at du
  rw [h2,h4,h6] at du nz' h8
  constructor
  · intro bad
    apply nz'
    linear_combination 4 * bad
  linear_combination -du + h8 / 4


lemma take_square {m n : ℤ} (cop : IsCoprime m n) (pos : 0 ≤ m)
    (sq : IsSquare (m*n)) : ∃ x : ℤ, m = x^2 := by
  obtain ⟨r,h⟩ := sq
  rw [← pow_two] at h
  have e := congrArg Int.natAbs h
  rw [Int.natAbs_mul,Int.natAbs_pow] at e
  have hcop := Int.isCoprime_iff_nat_coprime.mp cop
  have unit : IsUnit (GCDMonoid.gcd m.natAbs n.natAbs) := by
    change IsUnit (Nat.gcd _ _)
    rw [hcop.gcd_eq_one]
    exact isUnit_one
  obtain ⟨x,hx⟩ := exists_eq_pow_of_mul_eq_pow unit e
  refine ⟨x,?_⟩
  rw [← Nat.cast_pow,← hx,Int.natCast_natAbs,abs_of_nonneg pos]

def Quartic := ∀ X Y e : ℤ, IsCoprime X Y → X ≠ 0 → Y ≠ 0 →
  e^2 ≠ X^4 - 11*X^2*Y^2 - Y^4

/-- Primitive square extraction for the discriminant parameter. -/
lemma Quartic.exclude (H : Quartic) {t w : ℚ} (p : 0 < t)
    (eq : t*w^2 = t^2 - 11*t - 1) : False := by
  let m := t.num
  let n : ℤ := t.den
  let Q := m^2 - 11*m*n - n^2
  have hm : 0 < m := Rat.num_pos.mpr p
  have hn : 0 < n := by unfold n; exact_mod_cast t.den_pos
  have h : IsCoprime m n := t.isCoprime_num_den
  have cm : IsCoprime m Q := by
    have e : Q = -(n^2) + (m-11*n)*m := by unfold Q;ring
    rw [e]
    exact (h.pow_right.neg_right).add_mul_right_right _
  have cn : IsCoprime n Q := by
    have e : Q = m^2 + (-11*m-n)*n := by unfold Q;ring
    rw [e]
    exact h.symm.pow_right.add_mul_right_right _
  have nt : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have em : (m:ℚ)/n = t := by simpa [m,n] using t.num_div_den
  rw [← em] at eq
  field_simp at eq
  have e : (Q:ℚ) = m*n*w^2 := by
    unfold Q
    push_cast
    linear_combination -eq
  have sq : IsSquare (m*n*Q) := by
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨m*n*w,?_⟩
    push_cast
    rw [e]
    ring
  obtain ⟨X,hx⟩ := take_square (h.mul_right cm) hm.le (by rwa [← mul_assoc])
  obtain ⟨Y,hy⟩ := take_square (h.symm.mul_right cn) hn.le (by rwa [← mul_assoc,mul_comm n m])
  have sqQ : IsSquare Q := by
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨X*Y*w,?_⟩
    rw [e,hx,hy]
    push_cast
    ring
  obtain ⟨k,hk⟩ := sqQ
  rw [hx,hy,pow_two,pow_two] at h
  apply H X Y k h.of_mul_left_left.of_mul_right_left
    (fun he => hm.ne' (by rw [hx,he];norm_num))
    (fun he => hn.ne' (by rw [hy,he];norm_num))
  rw [pow_two,← hk]
  unfold Q
  rw [hx,hy]
  ring


lemma Tangent.scale {A B C d : ℚ} (h : Tangent A B C d) {k : ℚ} (nz : k ≠ 0) :
    Tangent (A/k) (B/k) (C/k) (d/k) := by
  constructor
  · rw [div_mul_div_comm,div_mul_div_comm]
    exact div_ne_zero h.1 (by positivity)
  field_simp
  linear_combination h.2

/-- On a five-cycle the roots in the normalized chart give two relations
    for their elementary symmetric functions. Their Vandermonde determinant
    supplies a square root of the cubic discriminant. -/
lemma Quartic.five (H : Quartic) {A B C : ℚ} (f : Tangent A B C 1)
    (g : Tangent (A+1) (B+1) (C+1) (-1)) : False := by
  let k := A+B+C
  let j := A*B+A*C+B*C
  let l := A*B*C
  let d := (A-B)*(A-C)*(B-C)
  have nz : l ≠ 0 := f.1
  have one : j^2 = 4*l*(k+1) := by
    unfold j l k
    linear_combination f.2
  have two : 2*j+4*l-1 = 0 := by
    unfold j l
    linear_combination f.2 - g.2
  have disc : d^2 = k^2*j^2 - 4*j^3 - 4*k^3*l - 27*l^2 + 18*k*j*l := by
    unfold d k j l
    ring
  let t := -4*l
  have ht : t ≠ 0 := mul_ne_zero (by norm_num) nz
  have e : t*(4*d)^2 = t^2 - 11*t - 1 := by
    unfold t
    rw [mul_pow,disc]
    linear_combination
      16*(j^2+18*j*l-4*k^2*l+4*k*l-4*l) * one -
      (8*j^3+4*j^2-72*j*l+2*j-432*l^2-40*l+1) * two
  rcases lt_or_gt_of_ne ht with neg|pos
  · apply H.exclude (t := -1/t) (w := 4*d) (div_pos_of_neg_of_neg (by norm_num) neg)
    field_simp
    linear_combination -e
  exact H.exclude pos e

theorem Roots.no_five (S : Roots E a b c) (H : Quartic) (P Q : E.Point)
    (q : P+P = Q) (p : Q+Q = -P) (hp : P ≠ 0) (hq : Q ≠ 0) (ne : x Q ≠ x P) :
    False := by
  have f := S.tangent P (by rwa [q])
  have g := S.tangent Q (by rwa [p,neg_ne_zero])
  rw [q] at f
  rw [p,show x (-P) = x P by unfold x;rw [xRep_neg]] at g
  have dz := sub_ne_zero.mpr ne
  have l := f.scale dz
  rw [div_self dz] at l
  apply H.five l
  have step (t : ℚ) : (x Q-t)/(x Q-x P) = (x P-t)/(x Q-x P)+1 := by
    field_simp
    ring
  have rev : (x P-x Q)/(x Q-x P) = -1 := by
    rw [← neg_sub, neg_div,div_self dz]
  have m := g.scale dz
  rw [step a,step b,step c,rev] at m
  exact m


def Cubic := ∀ X Y : ℚ, Y^2 = (X-10)*(X-6)*(X+6) →
  X = -6 ∨ X = 2 ∨ X = 6 ∨ X = 10 ∨ X = 18

/-- A flex and a half of the first root give a point on a fixed cubic. -/
lemma Cubic.exclude (H : Cubic) {A B C r : ℚ} (f : Tangent A B C 0)
    (root : r^2 = (B-A)*(C-A)) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) :
    False := by
  obtain ⟨m,nc⟩ := mul_ne_zero_iff.mp f.1
  obtain ⟨na,nb⟩ := mul_ne_zero_iff.mp m
  let v := (A*C+B*C-A*B)/(2*A*C)
  have h1 : v^2*A = B := by
    unfold v
    field_simp
    linear_combination f.2
  have h2 : (v-1)^2*C = B := by
    unfold v
    field_simp
    linear_combination f.2
  clear_value v
  have curve : (16*(v-1)*r/A)^2 = (8*v+2-10)*(8*v+2-6)*(8*v+2+6) := by
    field_simp
    rw [root]
    linear_combination 256*((B-A) * h2 - ((B-A)+(2*v-1)*A) * h1)
  rcases H _ _ curve with e|e|e|e|e
  · rw [show v = -1 by linarith] at h1
    exact ab (by linarith)
  · rw [show v = 0 by linarith] at h1
    exact nb (by linarith)
  · rw [show v = 1/2 by linarith] at h1 h2
    exact ac (by linarith)
  · rw [show v = 1 by linarith] at h1
    exact ab (by linarith)
  rw [show v = 2 by linarith] at h2
  exact bc (by linarith)

theorem Roots.no_twelve (S : Roots E a b c) (H : Cubic) (P R : E.Point)
    (p : P+P ≠ 0) (xp : x (P+P) = a) (r : R+R = -R) (hr : R ≠ 0) : False := by
  have f := S.tangent R (by rwa [r,neg_ne_zero])
  rw [r,show x (-R) = x R by unfold x;rw [xRep_neg],sub_self] at f
  have g := (S.tangent P p).2
  rw [xp] at g
  have eq : ((x P-a)^2 - (a-b)*(a-c))^2 = 0 := by linear_combination g
  have root := sub_eq_zero.mp (sq_eq_zero_iff.mp eq)
  exact H.exclude (r:=x P-a) f (by linear_combination root)
    (fun e => S.ab (by linarith)) (fun e => S.ac (by linarith)) (fun e => S.bc (by linarith))


section
variable {G : Type} [AddCommGroup G] {f : G →+ E.Point}

lemma nonzero (inj : Function.Injective f) {s : G} (h : s ≠ 0) :
    f s ≠ 0 := fun e => h (inj (e.trans f.map_zero.symm))

lemma sep (inj : Function.Injective f) (s t : G)
    (h : s ≠ 0 ∧ t ≠ 0 ∧ s ≠ t ∧ s ≠ -t) : x (f s) ≠ x (f t) := by
  obtain ⟨hs,ht,n,m⟩ := h
  intro same
  have e : (f s).xRep = (f t).xRep := by
    ext i
    fin_cases i
    · exact same
    exact (affine _ (nonzero inj hs)).trans (affine _ (nonzero inj ht)).symm
  rcases xRep_eq_xRep_iff.mp e with a|a
  · exact n (inj a)
  exact m (inj (a.trans (map_neg f t).symm))

lemma root (inj : Function.Injective f) (s : G) (h : s ≠ 0 ∧ s+s=0) :
    den (x (f s)) E = 0 := by
  have h1 := nonzero inj h.1
  have h2 : f s + f s = 0 := by rw [← map_add,h.2,f.map_zero]
  generalize f s = P at h1 h2 ⊢
  cases P with
  | zero => exact (h1 rfl).elim
  | some X Y H =>
    have p := isRoot_twoTorsionPolynomial_of_add_self H h2
    rw [Polynomial.IsRoot.def,eval_toPoly_twoTorsionPolynomial] at p
    exact p

lemma roots (inj : Function.Injective f) (s t u : G)
    (h : (s ≠ 0 ∧ s+s=0) ∧ (t ≠ 0 ∧ t+t=0) ∧ (u ≠ 0 ∧ u+u=0) ∧
      s ≠ t ∧ t ≠ u ∧ s ≠ u) : Roots E (x (f s)) (x (f t)) (x (f u)) := by
  obtain ⟨a,b,c,ab,bc,ac⟩ := h
  have nt : -t = t := (eq_neg_of_add_eq_zero_left b.2).symm
  have nu : -u = u := (eq_neg_of_add_eq_zero_left c.2).symm
  exact ⟨root inj s a,root inj t b,root inj u c,
    sep inj s t ⟨a.1,b.1,ab,by rwa [nt]⟩,
    sep inj t u ⟨b.1,c.1,bc,by rwa [nu]⟩,sep inj s u ⟨a.1,c.1,ac,by rwa [nu]⟩⟩

end

theorem ten (H : Quartic) (f : (ZMod 2 × ZMod 10) →+ E.Point) (inj : Function.Injective f) :
    False := by
  have S := roots inj (0,5) (1,0) (1,5) (by decide)
  apply S.no_five H (f (0,2)) (f (0,4))
  · rw [← map_add,show ((0,2) : ZMod 2 × ZMod 10) + (0,2) = (0,4) by decide]
  · rw [← map_add,← map_neg,show ((0,4) : ZMod 2 × ZMod 10) + (0,4) = -(0,2) by decide]
  · exact nonzero inj (by decide)
  · exact nonzero inj (by decide)
  exact sep inj _ _ (by decide)

theorem twelve (H : Cubic) (f : (ZMod 2 × ZMod 12) →+ E.Point) (inj : Function.Injective f) :
    False := by
  have S := roots inj (0,6) (1,0) (1,6) (by decide)
  apply S.no_twelve H (f (0,3)) (f (0,4))
  · rw [← map_add]
    exact nonzero inj (by decide)
  · rw [← map_add,show ((0,3) : ZMod 2 × ZMod 12) + (0,3) = (0,6) by decide]
  · rw [← map_add,← map_neg,show ((0,4) : ZMod 2 × ZMod 12) + (0,4) = -(0,4) by decide]
  exact nonzero inj (by decide)

end FullTwo


theorem Conjectures.CenterManuscripts.MazurProductsFromDescent : (by
  classical
  exact (∀ X Y e : ℤ, IsCoprime X Y → X ≠ 0 → Y ≠ 0 → e^2 ≠ X^4 - 11*X^2*Y^2 - Y^4) → (∀ X Y : ℚ, Y^2 = (X-10)*(X-6)*(X+6) → X = -6 ∨ X = 2 ∨ X = 6 ∨ X = 10 ∨ X = 18) → (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], let G := E.toAffine.Point; ∀ n ∈ ([10,12] : List ℕ), (∀ f : (ZMod 2 × ZMod n) →+ G, ¬ Function.Injective f))) := by
  intro quartic cubic E _ G n hn f inj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl
  · exact FullTwo.ten quartic f inj
  exact FullTwo.twelve cubic f inj
