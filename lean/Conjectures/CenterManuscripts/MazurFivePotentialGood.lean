import Mathlib
import Conjectures.CenterManuscripts.MazurCompositeExclusions.VariableChange

/- A direct obstruction to large prime torsion at five. Normalize the x-coordinates
by the largest one on the cyclic group. Chords and tangents then control the
scaled cubic. Its reduction is either nonsingular or cuspidal, and a short
cycle of the doubling map in the residue field rules out both alternatives.
Only the change to short form uses the point equivalence from the public
MazurCompositeExclusions.VariableChange module. -/
namespace FiveOrbit
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section

def cubic {K : Type} [CommRing K] (a b u : K) := u ^ 3 + a * u + b

section Curve
variable {K : Type} [Field K] [DecidableEq K] {W : WeierstrassCurve K}

def X : W.toAffine.Point → K
  | .zero => 0
  | .some x _ _ => x
def Y : W.toAffine.Point → K
  | .zero => 0
  | .some _ y _ => y

omit [DecidableEq K] in
lemma apart {P Q : W.toAffine.Point} (p : P ≠ 0) (q : Q ≠ 0) (h : P ≠ Q) (k : P ≠ -Q) :
    X P ≠ X Q := by
  cases P with
  | zero => exact (p rfl).elim
  | some x y e =>
    cases Q with
    | zero => exact (q rfl).elim
    | some u v f =>
      intro a
      change x = u at a
      subst u
      rcases Y_eq_of_X_eq e.1 f.1 rfl with g | g
      · subst y
        exact h rfl
      · subst y
        exact k rfl

variable [W.IsShortNF]

omit [DecidableEq K] in
lemma curve {P : W.toAffine.Point} (h : P ≠ 0) : Y P ^ 2 = cubic W.a₄ W.a₆ (X P) := by
  cases P with
  | zero => exact (h rfl).elim
  | some x y e =>
    have eqn := (equation_iff _ _).mp e.1
    simpa [X,Y,cubic,toAffine,a₁_of_isShortNF,a₂_of_isShortNF,a₃_of_isShortNF] using eqn

lemma chord {P Q : W.toAffine.Point} (p : P ≠ 0) (q : Q ≠ 0) (h : X P ≠ X Q) :
    (Y P - Y Q)^2 = (X P - X Q)^2 * (X (P + Q) + X P + X Q) := by
  cases P with
  | zero => exact (p rfl).elim
  | some x y e =>
    cases Q with
    | zero => exact (q rfl).elim
    | some u v f =>
      change x ≠ u at h
      rw [Point.add_some (fun z => h z.1)]
      simp only [X,Y,addX,slope_of_X_ne h,toAffine,a₁_of_isShortNF,a₂_of_isShortNF]
      have h' := sub_ne_zero.mpr h
      field_simp
      ring

lemma tangent {P : W.toAffine.Point} (p : P ≠ 0) (q : 2 • P ≠ 0) :
    (3 * X P ^ 2 + W.a₄)^2 = 4 * cubic W.a₄ W.a₆ (X P) * (X (2 • P) + 2 * X P) := by
  rw [← curve p,two_smul]
  rw [two_smul] at q
  cases P with
  | zero => exact (p rfl).elim
  | some x y e =>
    have h : y ≠ W.toAffine.negY x y := fun a => q (Point.add_of_Y_eq rfl a)
    rw [Point.add_some (fun z => h z.2)]
    simp only [X,Y,addX,slope_of_Y_ne rfl h,negY,toAffine,a₁_of_isShortNF,
      a₂_of_isShortNF,a₃_of_isShortNF,zero_mul,sub_zero,add_zero]
    simp only [negY,toAffine,a₁_of_isShortNF,a₃_of_isShortNF,zero_mul,sub_zero] at h
    have h' := sub_ne_zero.mpr h
    rw [show (4 : K) * y ^ 2 = (y - -y)^2 by ring]
    generalize y - -y = d at h' ⊢
    field_simp
    ring


lemma both {P Q : W.toAffine.Point} (p : P ≠ 0) (q : Q ≠ 0) (h : X P ≠ X Q) :
    (Y P + Y Q)^2 = (X P - X Q)^2 * (X (P - Q) + X P + X Q) := by
  have hn : X (-Q) = X Q ∧ Y (-Q) = -Y Q := by
    cases Q with
    | zero => exact (q rfl).elim
    | some x y e =>
      simp [Point.neg_some,X,Y,negY,toAffine]
  simpa only [hn.1,hn.2,neg_neg,sub_eq_add_neg] using
    chord p (neg_ne_zero.mpr q) (by rwa [hn.1])

lemma pairSum {P Q : W.toAffine.Point} (p : P ≠ 0) (q : Q ≠ 0) (h : X P ≠ X Q) :
    2 * (cubic W.a₄ W.a₆ (X P) + cubic W.a₄ W.a₆ (X Q)) =
    (X P - X Q)^2 * ((X (P + Q) + X P + X Q) + (X (P - Q) + X P + X Q)) := by
  rw [mul_add ((X P - X Q)^2),← chord p q h,← both p q h,← curve p,← curve q]
  ring

end Curve

section Group
variable {G : Type} [AddCommGroup G] {H : AddSubgroup G}
def Long (H : AddSubgroup G) : Prop := ∀ P ∈ H, P ≠ 0 → 11 ≤ addOrderOf P

lemma size {P : G} (hp : (addOrderOf P).Prime) (hl : 11 ≤ addOrderOf P) :
    Long (AddSubgroup.zmultiples P) := by
  let : Fact (addOrderOf P).Prime := ⟨hp⟩
  rintro Q h ne
  apply le_trans hl
  apply le_of_eq
  symm
  refine addOrderOf_eq_prime ?_ ne
  obtain ⟨a,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  rw [smul_comm,addOrderOf_nsmul_eq_zero,smul_zero]

lemma alive {P : G} (hp : 11 ≤ addOrderOf P) {i : ℕ} (hi : 1 ≤ i) (h : i ≤ 10) :
    i • P ≠ 0 := by
  intro e
  have := Nat.le_of_dvd hi (addOrderOf_dvd_iff_nsmul_eq_zero.mpr e)
  omega

lemma separate {P : G} (hp : 11 ≤ addOrderOf P) {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 5)
    (hj : 1 ≤ j) (hj' : j ≤ 5) (e : i ≠ j) :
    i • P ≠ j • P ∧ i • P ≠ -(j • P) := by
  constructor
  · intro q
    exact e (nsmul_injOn_Iio_addOrderOf (x := P) (show i < addOrderOf P by omega)
      (show j < addOrderOf P by omega) q)
  · intro q
    apply alive hp (i := i+j) (by omega) (by omega)
    rw [add_smul,q,neg_add_cancel]

end Group


local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

section Dynamics

def dbl (a b u : (ZMod 5)) := (3 * u ^ 2 + a)^2 * (4 * cubic a b u)^3 - 2 * u

lemma inversePower (x : (ZMod 5)) (hx : x ≠ 0) : x * x ^ 3 = 1 := by
  have h : ∀ v : (ZMod 5), v ≠ 0 → v * v ^ 3 = 1 := by decide +kernel
  exact h x hx

lemma shortCycle : ∀ a b : (ZMod 5),
    ∃ u : (ZMod 5), cubic a b u = 0 ∨ dbl a b (dbl a b u) = u := by
  decide +kernel

lemma singular : ∀ a b u : (ZMod 5), cubic a b u = 0 → (3 * u ^ 2 + a)^2 = 0 →
    4 * a ^ 3 + 27 * b ^ 2 = 0 := by
  decide +kernel

lemma cusp : ∀ a b j : (ZMod 5), 4 * a ^ 3 + 27 * b ^ 2 = 0 →
    j * (-16 * (4 * a ^ 3 + 27 * b ^ 2)) = (-48 * a)^3 → a = 0 ∧ b = 0 := by
  decide +kernel

lemma dynamics {G : Type} [AddCommGroup G] (H : AddSubgroup G) (hl : Long H)
    (P : G) (hp : P ∈ H) (hne : P ≠ 0) (a b j : (ZMod 5)) (u : G → (ZMod 5))
    (h₁ : u P = 1)
    (hj : j * (-16 * (4 * a ^ 3 + 27 * b ^ 2)) = (-48 * a)^3)
    (hd : ∀ Q ∈ H, Q ≠ 0 → (3 * u Q ^ 2 + a)^2 =
      4 * cubic a b (u Q) * (u (2 • Q) + 2 * u Q))
    (hs : ∀ Q ∈ H, ∀ R ∈ H, Q ≠ 0 → R ≠ 0 → Q ≠ R → Q ≠ -R →
      u Q = u R → cubic a b (u Q) = 0) : False := by
  have two {Q : G} (hq : Q ∈ H) (nq : Q ≠ 0) (h : cubic a b (u Q) ≠ 0) :
      u (2 • Q) = dbl a b (u Q) := by
    have h₄ : (4 : (ZMod 5)) ≠ 0 := by decide +kernel
    unfold dbl
    rw [hd Q hq nq,mul_comm (4 * _),mul_assoc,inversePower _ (mul_ne_zero h₄ h),mul_one]
    ring
  have four {Q : G} (hq : Q ∈ H) (nq : Q ≠ 0) (h : cubic a b (u Q) ≠ 0)
      (h' : cubic a b (dbl a b (u Q)) ≠ 0) : dbl a b (dbl a b (u Q)) ≠ u Q := by
    have q := hl Q hq nq
    have e := two hq nq h
    rw [← e] at h' ⊢
    rw [← two (H.nsmul_mem hq 2) (alive q (by decide) (by decide)) h',← mul_smul]
    obtain ⟨r,s⟩ := separate q (i := 1) (j := 2*2) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [one_smul] at r s
    intro bad
    exact h (hs Q hq _ (H.nsmul_mem hq _) nq (alive q (by decide) (by decide)) r s bad.symm)
  have smooth : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    intro e
    obtain ⟨rfl,rfl⟩ := cusp a b j e hj
    have hh := @four P hp hne
    rw [h₁] at hh
    exact hh (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have nz (Q : G) (hq : Q ∈ H) (nq : Q ≠ 0) : cubic a b (u Q) ≠ 0 := by
    intro h
    apply smooth (singular a b (u Q) h _)
    rw [hd Q hq nq,h,mul_zero,zero_mul]
  let seq (i : Fin 5) := (i.val+1) • P
  have mem (i : Fin 5) : seq i ∈ H := H.nsmul_mem hp _
  have ord := hl P hp hne
  have ne (i : Fin 5) : seq i ≠ 0 := alive ord (by omega) (by omega)
  have inj : Function.Injective (u ∘ seq) := by
    intro i l he
    by_contra e
    obtain ⟨r,s⟩ := separate ord (i := i.val+1) (j := l.val+1) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact nz _ (mem i) (ne i) (hs _ (mem i) _ (mem l) (ne i) (ne l) r s he)
  have sur := (Fintype.bijective_iff_injective_and_card (u ∘ seq)).2
    ⟨inj,by simp [ZMod.card]⟩ |>.2
  obtain ⟨z,hz⟩ := shortCycle a b
  obtain ⟨i,rfl⟩ := sur z
  have n := nz _ (mem i) (ne i)
  have d := nz _ (H.nsmul_mem (mem i) 2) (alive (hl _ (mem i) (ne i)) (by decide) (by decide))
  rw [two (mem i) (ne i) n] at d
  exact four (mem i) (ne i) n d (hz.resolve_left n)

end Dynamics


section Bounds
lemma plus {x y : (Padic 5)} {b : ℝ} (h : ‖x‖ ≤ b) (g : ‖y‖ ≤ b) : ‖x+y‖ ≤ b :=
  (Padic.nonarchimedean _ _).trans (max_le h g)

lemma minus {x y : (Padic 5)} {b : ℝ} (h : ‖x‖ ≤ b) (g : ‖y‖ ≤ b) : ‖x-y‖ ≤ b := by
  rw [sub_eq_add_neg]
  exact plus h (by rwa [norm_neg])

lemma unitTwo : ‖(2 : (Padic 5))‖ = 1 := by
  exact_mod_cast (Padic.norm_natCast_eq_one_iff (p := 5) (n := 2)).mpr (by decide)

lemma boundY {x y : (Padic 5)} {r : ℝ} (h : ‖(x-y)^2‖ ≤ r) (g : ‖(x+y)^2‖ ≤ r) :
    ‖x ^ 2‖ ≤ r := by
  rw [norm_pow] at h g ⊢
  have hx : ‖x‖ ≤ max ‖x-y‖ ‖x+y‖ := by
    have t := Padic.nonarchimedean (x-y) (x+y)
    rwa [show x-y+(x+y) = 2*x by ring,norm_mul,unitTwo,one_mul] at t
  refine (pow_le_pow_left₀ (norm_nonneg x) hx 2).trans ?_
  rcases le_total ‖x-y‖ ‖x+y‖ with t | t
  · rwa [max_eq_right t]
  · rwa [max_eq_left t]

lemma scaledBounds {a b x y z u v t : (Padic 5)} (h : t ≠ 0)
    (hx : ‖x‖ ≤ ‖t‖) (hz : ‖z‖ ≤ ‖t‖) (hu : ‖u‖ ≤ ‖t‖) (hv : ‖v‖ ≤ ‖t‖)
    (e : y^2 = cubic a b x) (d : (3*x^2+a)^2 = 4 * cubic a b x * (z+2*x))
    (other : (Padic 5)) (m : (y-other)^2 = (x-z)^2 * (u+x+z))
    (p : (y+other)^2 = (x-z)^2 * (v+x+z)) :
    ‖a / t^2‖ ≤ 1 ∧ ‖b / t^3‖ ≤ 1 := by
  have chords (w : (Padic 5)) (hw : ‖w‖ ≤ ‖t‖) :
      ‖(x-z)^2*(w+x+z)‖ ≤ ‖t‖^3 := by
    rw [norm_mul,norm_pow,pow_succ ‖t‖]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (minus hx hz) _)
      (plus (plus hw hx) hz) (norm_nonneg _) (sq_nonneg _)
  have hy : ‖y^2‖ ≤ ‖t‖^3 := boundY (by rw [m]; exact chords _ hu) (by rw [p]; exact chords _ hv)
  rw [← e] at d
  have ht : ‖3*x^2+a‖^2 ≤ (‖t‖^2)^2 := by
    rw [← norm_pow,d,norm_mul,norm_mul,show (4 : (Padic 5)) = 2 ^ 2 by norm_num,norm_pow,
      unitTwo,one_pow,one_mul,show (‖t‖^2)^2 = ‖t‖^3 * ‖t‖ by ring]
    exact mul_le_mul hy (plus hz (by rwa [norm_mul,unitTwo,one_mul])) (norm_nonneg _)
      (by positivity)
  have ha : ‖a‖ ≤ ‖t‖^2 := by
    have hl : ‖3*x^2+a‖ ≤ ‖t‖^2 := le_of_sq_le_sq ht (sq_nonneg _)
    have h₃ : ‖(3 : (Padic 5))‖ = 1 := by
      exact_mod_cast (Padic.norm_natCast_eq_one_iff (p := 5) (n := 3)).mpr (by decide)
    have hh : ‖3*x^2‖ ≤ ‖t‖^2 := by
      rw [norm_mul,h₃,one_mul,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    simpa using minus hl hh
  have hb : ‖b‖ ≤ ‖t‖^3 := by
    have hax : ‖a*x‖ ≤ ‖t‖^3 := by
      rw [norm_mul,pow_succ ‖t‖]
      exact mul_le_mul ha hx (norm_nonneg _) (sq_nonneg _)
    have hx3 : ‖x^3‖ ≤ ‖t‖^3 := by rw [norm_pow]; gcongr
    rw [e] at hy
    simpa [cubic] using minus hy (plus hx3 hax)
  constructor
  · rwa [norm_div,norm_pow,div_le_one (by positivity)]
  · rwa [norm_div,norm_pow,div_le_one (by positivity)]

end Bounds


section Reduction

lemma liftInj : Function.Injective (PadicInt.Coe.ringHom : (PadicInt 5) →+* (Padic 5)) :=
  fun _ _ e => PadicInt.ext e

lemma liftApply (x : (PadicInt 5)) : PadicInt.Coe.ringHom x = (x : (Padic 5)) := rfl

lemma scaleJ {A B J : (PadicInt 5)} {a b t : (Padic 5)} (ht : t ≠ 0)
    (ha : (A : (Padic 5)) = a / t^2) (hb : (B : (Padic 5)) = b / t^3)
    (hj : (J : (Padic 5)) * (-16 * (4*a^3 + 27*b^2)) = (-48*a)^3) :
    J * (-16 * (4*A^3 + 27*B^2)) = (-48*A)^3 := by
  apply liftInj
  simp only [map_pow,map_mul,map_ofNat,map_add,map_neg]
  simp only [liftApply]
  rw [ha,hb]
  field_simp
  linear_combination hj

lemma scaleD {A B U V : (PadicInt 5)} {a b x z t : (Padic 5)} (ht : t ≠ 0)
    (ha : (A : (Padic 5)) = a / t^2) (hb : (B : (Padic 5)) = b / t^3)
    (hu : (U : (Padic 5)) = x / t) (hv : (V : (Padic 5)) = z / t)
    (h : (3*x^2+a)^2 = 4 * cubic a b x * (z+2*x)) :
    (3*U^2+A)^2 = 4 * cubic A B U * (V+2*U) := by
  apply liftInj
  unfold cubic at h ⊢
  simp only [map_pow,map_mul,map_ofNat,map_add]
  simp only [liftApply]
  rw [ha,hb,hu,hv]
  field_simp
  linear_combination h

lemma scalePair {A B U V M N : (PadicInt 5)} {a b x y m n t : (Padic 5)} (ht : t ≠ 0)
    (ha : (A : (Padic 5)) = a / t^2) (hb : (B : (Padic 5)) = b / t^3)
    (hu : (U : (Padic 5)) = x / t) (hv : (V : (Padic 5)) = y / t)
    (hm : (M : (Padic 5)) = m / t) (hn : (N : (Padic 5)) = n / t)
    (h : 2 * (cubic a b x + cubic a b y) = (x-y)^2 * ((m+x+y)+(n+x+y))) :
    2 * (cubic A B U + cubic A B V) = (U-V)^2 * ((M+U+V)+(N+U+V)) := by
  apply liftInj
  unfold cubic at h ⊢
  simp only [map_pow,map_mul,map_ofNat,map_add,map_sub]
  simp only [liftApply]
  rw [ha,hb,hu,hv,hm,hn]
  field_simp
  linear_combination h

variable {W : WeierstrassCurve (Padic 5)} [W.IsShortNF]

omit [W.IsShortNF] in
lemma dupApart {P : W.toAffine.Point} (hp : 11 ≤ addOrderOf P) (n : P ≠ 0) :
    X P ≠ X (2 • P) := by
  have h := separate hp (i := 1) (j := 2) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [one_smul] at h
  exact apart n (alive hp (by decide) (by decide)) h.1 h.2

lemma normalize {H : AddSubgroup W.toAffine.Point} (hl : Long H) {P : W.toAffine.Point} (hp : P ∈ H) (n : P ≠ 0)
    (ht : X P ≠ 0) (bound : ∀ Q ∈ H, ‖X Q‖ ≤ ‖X P‖) :
    ∃ (A B : (PadicInt 5)) (U : W.toAffine.Point → (PadicInt 5)), (A : (Padic 5)) = W.a₄ / X P ^ 2 ∧ (B : (Padic 5)) = W.a₆ / X P ^ 3 ∧
    ∀ Q ∈ H, (U Q : (Padic 5)) = X Q / X P := by
  have q := hl P hp n
  have h₂ := H.nsmul_mem hp 2
  have ne : 2 • P ≠ 0 := alive q (by decide) (by decide)
  have h := dupApart q n
  obtain ⟨a,b⟩ := scaledBounds ht (bound P hp) (bound _ h₂) (bound _ (H.add_mem hp h₂))
    (bound _ (H.sub_mem hp h₂)) (curve n) (tangent n ne) _ (chord n ne h) (both n ne h)
  have ex : ∀ Q : W.toAffine.Point, ∃ u : (PadicInt 5), Q ∈ H → (u : (Padic 5)) = X Q / X P := by
    intro Q
    by_cases hq : Q ∈ H
    · have hq' : ‖X Q / X P‖ ≤ 1 := by
        rw [norm_div,div_le_one (by positivity)]
        exact bound _ hq
      exact ⟨⟨_,hq'⟩,fun _ => rfl⟩
    · exact ⟨0,fun e => (hq e).elim⟩
  choose U hU using ex
  exact ⟨⟨_,a⟩,⟨_,b⟩,U,rfl,rfl,hU⟩


lemma exclude [W.IsElliptic] (hj : ‖W.j‖ ≤ 1)
    (R : W.toAffine.Point) (pr : (addOrderOf R).Prime) (lo : 11 ≤ addOrderOf R) : False := by
  let H := AddSubgroup.zmultiples R
  have hin : R ∈ H := AddSubgroup.mem_zmultiples _
  have hl : Long H := size pr lo
  have hf : IsOfFinAddOrder R := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨_,pr.pos,addOrderOf_nsmul_eq_zero R⟩
  have : Finite H := hf.finite_zmultiples
  obtain ⟨⟨P,hp⟩,top⟩ := Finite.exists_max (fun Q : H => ‖X (Q : W.toAffine.Point)‖)
  have bound : ∀ Q ∈ H, ‖X Q‖ ≤ ‖X P‖ := fun Q hq => top ⟨Q,hq⟩
  have ht : X P ≠ 0 := by
    intro e
    have hx (Q : W.toAffine.Point) (hq : Q ∈ H) : X Q = 0 := by
      have m := bound Q hq
      rw [e,norm_zero] at m
      exact norm_le_zero_iff.mp m
    have r : R ≠ 0 := by simpa using (alive lo (i := 1) (by decide) (by decide))
    exact dupApart lo r ((hx R hin).trans (hx _ (H.nsmul_mem hin 2)).symm)
  have hn : P ≠ 0 := fun e => ht (by rw [e]; rfl)
  obtain ⟨A,B,U,ha,hb,hu⟩ := normalize hl hp hn ht bound
  let J : (PadicInt 5) := ⟨_,hj⟩
  let π : (PadicInt 5) →+* (ZMod 5) := PadicInt.toZMod
  refine dynamics H hl P hp hn (π A) (π B) (π J) (fun Q => π (U Q)) ?_ ?_ ?_ ?_
  · have e : U P = 1 := PadicInt.ext (by rw [hu P hp,div_self ht]; rfl)
    rw [e,map_one]
  · have eq : (J : (Padic 5)) * (-16 * (4*W.a₄^3 + 27*W.a₆^2)) = (-48*W.a₄)^3 := by
      change W.j * _ = _
      rw [← Δ_of_isShortNF,← c₄_of_isShortNF,j_eq,mul_comm,mul_inv_cancel_left₀]
      rw [← W.coe_Δ']
      exact W.Δ'.ne_zero
    simpa only [map_mul,map_add,map_pow,map_neg,map_ofNat] using
      congrArg π (scaleJ ht ha hb eq)
  · intro Q hq nq
    have ne : 2 • Q ≠ 0 := alive (hl Q hq nq) (by decide) (by decide)
    simpa only [cubic,map_mul,map_add,map_pow,map_ofNat] using
      congrArg π (scaleD ht ha hb (hu _ hq) (hu _ (H.nsmul_mem hq 2)) (tangent nq ne))
  · intro Q hq S hs nq ns e f v
    have h := congrArg π (scalePair ht ha hb (hu _ hq) (hu _ hs)
      (hu _ (H.add_mem hq hs)) (hu _ (H.sub_mem hq hs)) (pairSum nq ns (apart nq ns e f)))
    change π (U Q) = π (U S) at v
    simp only [cubic,map_mul,map_add,map_pow,map_sub,map_ofNat,← v,sub_self,
      zero_pow (by decide : 2 ≠ 0),zero_mul,← two_mul] at h
    have two : (2 : (ZMod 5)) ≠ 0 := by decide +kernel
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two)).resolve_left two

end Reduction

theorem noLarge (W : WeierstrassCurve (Padic 5)) [W.IsElliptic] (hj : ‖W.j‖ ≤ 1)
    (R : W.toAffine.Point) (pr : (addOrderOf R).Prime) (lo : 11 ≤ addOrderOf R) : False := by
  let : Invertible (2 : (Padic 5)) := invertibleOfNonzero (by norm_num)
  let : Invertible (3 : (Padic 5)) := invertibleOfNonzero (by norm_num)
  obtain ⟨C,hC⟩ := W.exists_variableChange_isShortNF
  let e := (Point.equivVariableChange W C).symm
  rw [← variableChange_j W C] at hj
  apply exclude hj (e R)
  · rwa [e.addOrderOf_eq]
  · rwa [e.addOrderOf_eq]

end
end FiveOrbit

theorem Conjectures.CenterManuscripts.MazurFivePotentialGood : (by
  classical
  exact letI : Fact (Nat.Prime 5) := ⟨by decide⟩; ∀ (W : WeierstrassCurve (Padic 5)) [W.IsElliptic], W.IsMinimal (PadicInt 5) → ‖W.j‖ ≤ 1 → ∀ R : W.toAffine.Point, (addOrderOf R).Prime → 11 ≤ addOrderOf R → W.HasGoodReduction (PadicInt 5)) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro W hW _ hj R pr lo
  exact (FiveOrbit.noLarge W hj R pr lo).elim
