import Conjectures.CenterManuscripts.PlaneMazurBound.Check29
import Conjectures.CenterManuscripts.PlaneMazurBound.Field29

/- The units come from the factors at the roots of unity 1, -1 and
the primitive cube roots. Norms are calculated before division by
generators of the two primes over two. -/
noncomputable section
namespace X29
open Polynomial NumberField
open scoped nonZeroDivisors

def η₁ : 𝓞 K := 3*α + (-3+θ-2*θ^2+ω*(2-θ+θ^2))
def η₂ : 𝓞 K := 9*α + (-5-4*θ^2+ω*(4-2*θ+θ^2))
def η₃ : 𝓞 K := θ-1-α

theorem first_eq : η₁*(1+θ) = α-1 := by
  apply mul_left_cancel₀ (show (29:𝓞 K) ≠ 0 by norm_num)
  unfold η₁
  linear_combination (3*(1+θ)-1)*expr + (14*ω-7)*cubic

theorem second_eq : η₂*(1+θ)^2 = α+1 := by
  apply mul_left_cancel₀ (show (29:𝓞 K) ≠ 0 by norm_num)
  unfold η₂
  linear_combination (9*(1+θ)^2-1)*expr + ((-16*ω+37)*θ+(-2*ω+1))*cubic

theorem third_eq : η₃*θ^3 = α^2+α+1 := by
  apply mul_left_cancel₀ (show (29:𝓞 K) ≠ 0 by norm_num)
  unfold η₃
  linear_combination (-θ^3-1)*expr - expr_sq +
    ((5*ω-17)*θ^2+(-13*ω+50)*θ+(28*ω-101))*cubic

private theorem norm_by_res (p : ℚ[X]) (x : 𝓞 K)
    (h : aeval z p = (x:K)) (d : ℤ) (hd : resultant F p 6 p.natDegree = d) :
    Algebra.norm ℤ x = d := by
  apply RingHom.injective_int (algebraMap ℤ ℚ)
  rw [← Algebra.norm_localization (Sₘ := K) ℤ (nonZeroDivisors ℤ)]
  rw [eval_mk] at h
  rw [show algebraMap (𝓞 K) K x = AdjoinRoot.mk F p from h.symm]
  apply (AdjoinRoot.norm_mk_eq_resultant monic_F p).trans
  rw [deg_F,hd]
  simp

theorem norm_m : Algebra.norm ℤ (α-1) = -4 := by
  apply norm_by_res (X-C 1)
  · simp [show (α:K) = z from rfl]
  rw [natDegree_X_sub_C,resultant_X_sub_C_right _ _ _ deg_F.le]
  norm_num [F]

theorem norm_p : Algebra.norm ℤ (α+1) = -16 := by
  apply norm_by_res (X+C 1)
  · simp [show (α:K) = z from rfl]
  rw [natDegree_X_add_C,resultant_X_add_C_right _ _ _ deg_F.le]
  norm_num [F]

theorem norm_q : Algebra.norm ℤ (α^2+α+1) = 64 := by
  apply norm_by_res (X^2+X+1)
  · simp [show (α:K) = z from rfl]
  let g : ℚ[X] := X^2+X+1
  let q : ℚ[X] := X^4-5*X^3-8*X^2+15*X+1
  have hg : g.natDegree = 2 := by unfold g; compute_degree!
  have hq : q.natDegree = 4 := by unfold q; compute_degree!
  have hgmon : g.Monic := by unfold g; monicity!
  have hc : g.coeff 2 = 1 := by
    rw [← hg]
    exact hgmon
  have hf : F = C (-8)*(X+C 1)+g*q := by
    unfold F g q
    simp only [map_neg,map_one,map_ofNat]
    ring
  change resultant F g 6 g.natDegree = _
  rw [hg,hf,resultant_add_mul_left _ _ _ _ _ (by rw [hq]) hg.le,resultant_C_mul_left]
  rw [show 6 = 1+5 by decide,resultant_add_left_deg _ _ 1 2 5 (natDegree_X_add_C 1).le]
  rw [hc,resultant_X_add_C_left _ _ _ hg.le]
  norm_num [g]

theorem first_norm (hp : Algebra.norm ℤ (1+θ) = 4) :
    Algebra.norm ℤ η₁ = -1 := by
  have h := norm_m
  rw [← first_eq,map_mul,hp] at h
  omega

theorem second_norm (hp : Algebra.norm ℤ (1+θ) = 4) :
    Algebra.norm ℤ η₂ = -1 := by
  have h := norm_p
  rw [← second_eq,map_mul,map_pow,hp] at h
  omega

theorem third_norm (hp : Algebra.norm ℤ θ = 4) :
    Algebra.norm ℤ η₃ = 1 := by
  have h := norm_q
  rw [← third_eq,map_mul,map_pow,hp] at h
  omega

theorem unit_of_norm {x : 𝓞 K} (h : Algebra.norm ℤ x = 1 ∨ Algebra.norm ℤ x = -1) :
    IsUnit x := by
  rw [NumberField.isUnit_iff_norm,NumberField.RingOfIntegers.coe_norm]
  change |Algebra.norm ℚ (algebraMap (𝓞 K) K x)| = _
  rw [Algebra.norm_localization (Sₘ := K) ℤ (nonZeroDivisors ℤ)]
  rcases h with h|h <;> simp [h]

end X29
end

namespace X29
open NumberField Ar
noncomputable section

private def cv (x : Tri ℤ) : 𝓞 K :=
  x.1 + (x.2.1:𝓞 K)*θ + (x.2.2:𝓞 K)*θ^2

private theorem cv_prod (x y : Tri ℤ) : cv x * cv y = cv (Ar.times x y) := by
  unfold cv Ar.times
  push_cast
  linear_combination ((x.2.1:𝓞 K)*y.2.2 + (x.2.2:𝓞 K)*y.2.1 +
    (x.2.2:𝓞 K)*y.2.2*(θ-1))*cubic

private theorem cv_add (x y : Tri ℤ) : cv (x+y) = cv x + cv y := by
  simp [cv]
  ring

private theorem cv_scale (n : ℤ) (x : Tri ℤ) : cv (scale3 n x) = n * cv x := by
  simp [cv,scale3]
  ring

theorem poly_mul (x y : Vec ℤ) : poly x * poly y = poly (Ar.prod x y) := by
  change (cv x.1 + ω * cv x.2) * (cv y.1 + ω * cv y.2) =
    cv (Ar.prod x y).1 + ω * cv (Ar.prod x y).2
  simp only [Ar.prod,cv_add,cv_scale,← cv_prod]
  norm_num
  linear_combination cv x.2 * cv y.2 * quad

theorem poly_scale (n : ℤ) (x : Vec ℤ) : poly (scale n x) = n * poly x := by
  simp [poly,scale,scale3]
  ring

theorem poly_plus (x y : Vec ℤ) : poly (x+y) = poly x + poly y := by
  simp [poly]
  ring

def to8 (x : Vec ℤ) : R8 :=
  (((x.1.1:Z),x.1.2.1,x.1.2.2),x.2.1,x.2.2.1,x.2.2.2)

theorem to8_mul (x y : Vec ℤ) : to8 (Ar.prod x y) = Ar.prod (to8 x) (to8 y) := by
  simp [to8,Ar.prod,Ar.times,scale3]

theorem to8_plus (x y : Vec ℤ) : to8 (x+y) = to8 x + to8 y := by
  ext <;> simp [to8]

theorem to8_scale (n : ℤ) (x : Vec ℤ) : to8 (scale n x) = scale (n:Z) (to8 x) := by
  simp [to8,scale,scale3]

private theorem revscale (k : Z) (x y : R8) :
    scale k (Ar.prod x y) = Ar.prod (scale k x) y := by
  ext <;> simp [scale,Ar.prod,Ar.times,scale3] <;> ring

private theorem addscale (k : Z) (x y : R8) :
    scale k (x+y) = scale k x + scale k y := by
  ext <;> simp [scale,scale3,mul_add]

def Has (x : 𝓞 K) (v : R8) : Prop :=
  ∃ n : ℤ, Odd n ∧ ∃ y : Vec ℤ, (n:𝓞 K)*x = poly y ∧ to8 y = scale (n:Z) v

namespace Has
variable {x y : 𝓞 K} {u v : R8}

theorem mul (h : Has x u) (k : Has y v) : Has (x*y) (Ar.prod u v) := by
  obtain ⟨n,hn,a,ha,fa⟩ := h
  obtain ⟨m,hm,b,hb,fb⟩ := k
  refine ⟨n*m,hn.mul hm,Ar.prod a b,?_,?_⟩
  · rw [Int.cast_mul,← poly_mul,← ha,← hb]
    ring
  rw [to8_mul,fa,fb,Int.cast_mul,← revscale,← scale_prod,scale_scale]

theorem add (h : Has x u) (k : Has y v) : Has (x+y) (u+v) := by
  obtain ⟨n,hn,a,ha,fa⟩ := h
  obtain ⟨m,hm,b,hb,fb⟩ := k
  refine ⟨n*m,hn.mul hm,scale m a + scale n b,?_,?_⟩
  · rw [Int.cast_mul,poly_plus,poly_scale,poly_scale,← ha,← hb]
    ring
  rw [to8_plus,to8_scale,to8_scale,fa,fb,scale_scale,scale_scale,Int.cast_mul,
    mul_comm (m:Z) (n:Z),addscale]

theorem int (n : ℤ) : Has (n:𝓞 K) (scale (n:Z) id6) := by
  refine ⟨1,by decide,((n,0,0),0,0,0),?_,?_⟩
  · simp [poly]
  simp [to8,scale,scale3,id6]

theorem scalar (n : ℤ) (h : Has x u) : Has ((n:𝓞 K)*x) (scale (n:Z) u) := by
  obtain ⟨m,hm,b,hb,fb⟩ := h
  refine ⟨m,hm,scale n b,?_,?_⟩
  · rw [poly_scale,← hb,mul_left_comm]
  rw [to8_scale,fb,scale_scale,scale_scale,mul_comm]

theorem one : Has 1 id6 := by
  simpa [scale_one] using int 1
theorem negOne : Has (-1) (-id6) := by
  have h := int (-1)
  norm_num only [Int.cast_neg,Int.cast_one] at h
  rw [show scale (-1:Z) id6 = -id6 by decide +kernel] at h
  exact h
theorem theta : Has θ t6 := by
  refine ⟨1,by decide,((0,1,0),0,0,0),?_,by decide +kernel⟩
  simp [poly]
theorem succ : Has (1+θ) r6 := by
  exact (one.add theta)
theorem alpha : Has α a6 := by
  refine ⟨29,by decide,((22,-4,17),-15,8,-5),?_,by decide +kernel⟩
  norm_num [poly]
  linear_combination expr
theorem eta1 : Has η₁ g1 := by
  refine ⟨29,by decide,((-21,17,-7),13,-5,14),?_,by decide +kernel⟩
  norm_num [poly,η₁]
  linear_combination 3*expr
theorem eta2 : Has η₂ g2 := by
  refine ⟨29,by decide,((53,-36,37),-19,14,-16),?_,by decide +kernel⟩
  norm_num [poly,η₂]
  linear_combination 9*expr
theorem eta3 : Has η₃ g3 := by
  refine ⟨29,by decide,((-51,33,-17),15,-8,5),?_,by decide +kernel⟩
  norm_num [poly,η₃]
  linear_combination -expr

theorem choose (b : Bool) (h : Has x u) :
    Has (if b then x else 1) (if b then u else id6) := by
  cases b
  · exact one
  · exact h

theorem eval (a b c : ℤ) :
    Has ((a:𝓞 K)+b*α+c*α^2) (vals a b c) := by
  rw [pow_two]
  exact ((int a).add (scalar b alpha)).add (scalar c (alpha.mul alpha))
end Has
end
end X29

namespace X29
open NumberField Ar
open scoped nonZeroDivisors
noncomputable section

variable (hi : Function.Injective poly)
variable (hr : ∀ x : 𝓞 K, ∃ n : ℤ, Odd n ∧ ∃ y : Vec ℤ, (n:𝓞 K)*x = poly y)
variable (ht : Algebra.norm ℤ θ = 4) (hs : Algebra.norm ℤ (1+θ) = 4)
variable (hc : Nat.card (Units.modPow (𝓞 K) 2) = 16)

private theorem odd_square (n : ℤ) (h : Odd n) : (n:Z)*n = 1 := by
  obtain ⟨k,rfl⟩ := h
  push_cast
  exact (by decide +kernel : ∀ v : Z, (2*v+1)*(2*v+1) = 1) k

include hr in
private theorem has_any (x : 𝓞 K) : ∃ v, Has x v := by
  obtain ⟨n,hn,a,h⟩ := hr x
  refine ⟨scale n (to8 a),n,hn,a,h,?_⟩
  rw [scale_scale,odd_square n hn,scale_one]

include hi in
private theorem equal8 {x y : 𝓞 K} {u v : R8}
    (h : Has x u) (k : Has y v) (e : x = y) : u = v := by
  obtain ⟨n,hn,a,ha,fa⟩ := h
  obtain ⟨m,hm,b,hb,fb⟩ := k
  have t := congrArg to8 (hi (show poly (scale m a) = poly (scale n b) by
    rw [poly_scale,poly_scale,←ha,←hb,e,mul_left_comm]))
  rw [to8_scale,to8_scale,fa,fb,scale_scale,scale_scale,mul_comm (m:Z)] at t
  have hv := congrArg (scale ((n:Z)*m)) t
  have hf : ((n:Z)*m)*((n:Z)*m)=1 := by
    simpa only [Int.cast_mul] using odd_square (n*m) (hn.mul hm)
  rwa [scale_scale,scale_scale,hf,scale_one,scale_one] at hv

private def lv (p : Tag) : 𝓞 K :=
  ((if p.1 then -1 else 1) * (if p.2.1 then η₁ else 1)) *
  ((if p.2.2.1 then η₂ else 1) * (if p.2.2.2 then η₃ else 1))

private theorem has_lv (p : Tag) : Has (lv p) (signs p) :=
  ((Has.choose p.1 Has.negOne).mul (Has.choose p.2.1 Has.eta1)).mul
    ((Has.choose p.2.2.1 Has.eta2).mul (Has.choose p.2.2.2 Has.eta3))

private theorem norm_sign : Algebra.norm ℤ (-1:𝓞 K) = 1 := by
  apply RingHom.injective_int (algebraMap ℤ ℚ)
  rw [← Algebra.norm_localization (Sₘ := K) ℤ (nonZeroDivisors ℤ),map_neg,map_one,map_one]
  rw [← show algebraMap ℚ K (-1) = -1 by simp,Algebra.norm_algebraMap,degree]
  norm_num

include ht hs in
set_option maxHeartbeats 1200000 in
private theorem norm_lv (p : Tag) :
    Algebra.norm ℤ (lv p) = if p.2.1 = p.2.2.1 then 1 else -1 := by
  have h1 := first_norm hs
  have h2 := second_norm hs
  have h3 := third_norm ht
  rcases p with ⟨s,i,j,k⟩
  cases s <;> cases i <;> cases j <;> cases k <;>
    simp only [lv,Bool.false_eq_true,ite_false,ite_true,map_mul,map_one,norm_sign,h1,h2,h3] <;>
    decide

include ht hs in
private theorem lv_unit (p : Tag) : IsUnit (lv p) := by
  apply unit_of_norm
  rw [norm_lv ht hs]
  split <;> simp

private def lab (ht : Algebra.norm ℤ θ = 4) (hs : Algebra.norm ℤ (1+θ) = 4) (p : Tag) :
    (𝓞 K)ˣ := (lv_unit ht hs p).unit

include hi hr ht hs in
private theorem lab_inj :
    Function.Injective (fun p => (lab ht hs p : Units.modPow (𝓞 K) 2)) := by
  intro p q he
  obtain ⟨w,hw⟩ := QuotientGroup.eq.mp he
  change w^2 = (lab ht hs p)⁻¹ * lab ht hs q at hw
  have h : lab ht hs q = lab ht hs p * w^2 := by rw [hw,mul_inv_cancel_left]
  have h2 : lab ht hs p * lab ht hs q = (lab ht hs p*w)^2 := by
    rw [h,mul_pow,pow_two (lab ht hs p),← mul_assoc]
  have e : lv p * lv q = ((lab ht hs p*w : (𝓞 K)ˣ):𝓞 K)^2 := by
    rw [← Units.val_pow_eq_pow_val,←h2,Units.val_mul]
    rfl
  obtain ⟨r,hr'⟩ := has_any hr ((lab ht hs p*w : (𝓞 K)ˣ):𝓞 K)
  rw [pow_two] at e
  exact distinguish_all p q r (equal8 hi ((has_lv p).mul (has_lv q)) (hr'.mul hr') e)

include hi hr ht hs hc in
private theorem exhaust (ε : (𝓞 K)ˣ) : ∃ p : Tag, ∃ v : 𝓞 K, (ε:𝓞 K) = lv p * v^2 := by
  classical
  haveI : Finite (Units.modPow (𝓞 K) 2) := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  letI : Fintype (Units.modPow (𝓞 K) 2) := Fintype.ofFinite _
  let f (p : Tag) := (lab ht hs p : Units.modPow (𝓞 K) 2)
  have hbij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨lab_inj hi hr ht hs, ?_⟩
    rw [← Nat.card_eq_fintype_card (α := Units.modPow (𝓞 K) 2),hc]
    simp [Tag]
  obtain ⟨p,hp⟩ := hbij.2 (ε : Units.modPow (𝓞 K) 2)
  obtain ⟨w,hw⟩ := QuotientGroup.eq.mp hp
  change w^2 = (lab ht hs p)⁻¹ * ε at hw
  have he : ε = lab ht hs p * w^2 := by rw [hw,mul_inv_cancel_left]
  refine ⟨p,w,?_⟩
  rw [he,Units.val_mul,Units.val_pow_eq_pow_val]
  rfl

private def leaf (p : Tag) : 𝓞 K :=
  ((if p.1 then η₁*η₂ else 1) * (if p.2.1 then η₃ else 1)) *
  ((if p.2.2.1 then θ else 1)*(if p.2.2.2 then 1+θ else 1))

private theorem has_leaf (p : Tag) : Has (leaf p) (label p) :=
  ((Has.choose p.1 (Has.eta1.mul Has.eta2)).mul (Has.choose p.2.1 Has.eta3)).mul
    ((Has.choose p.2.2.1 Has.theta).mul (Has.choose p.2.2.2 Has.succ))

set_option maxHeartbeats 1000000 in
private theorem reorganize (s i k e f : Bool) (v w : 𝓞 K) :
    lv (s,i,i,k)*v^2*(if e then θ else 1)*(if f then 1+θ else 1)*w^2 =
      if s then -(leaf (i,k,e,f)*(v*w)^2) else leaf (i,k,e,f)*(v*w)^2 := by
  cases s <;> cases i <;> simp only [lv,leaf,Bool.false_eq_true,ite_false,ite_true] <;> ring

include ht hs in
private theorem pos_eps (ε : (𝓞 K)ˣ) (e f : Bool) (w : 𝓞 K)
    (h : 0 < Algebra.norm ℤ ((ε:𝓞 K)*(if e then θ else 1)*(if f then 1+θ else 1)*w^2)) :
    0 < Algebra.norm ℤ (ε:𝓞 K) := by
  rw [map_mul,map_mul,map_mul,map_pow] at h
  have h₀ : 0 ≤ Algebra.norm ℤ (if e then θ else 1) := by
    cases e <;> simp [ht]
  have h₁ : 0 ≤ Algebra.norm ℤ (if f then 1+θ else 1) := by
    cases f <;> simp [hs]
  exact pos_of_mul_pos_left (pos_of_mul_pos_left
    (pos_of_mul_pos_left h (sq_nonneg _)) h₁) h₀

include hi hr in
private theorem filterAux (a b c : ℤ) (hprim : ¬(2∣a ∧ 2∣b ∧ 2∣c))
    (p : Tag) (v : 𝓞 K) (s : Bool)
    (he : (a:𝓞 K)+b*α+c*α^2 = if s then -(leaf p*v^2) else leaf p*v^2) :
    ((∃ t : 𝓞 K, (a:𝓞 K)+b*α+c*α^2=t^2 ∨ (a:𝓞 K)+b*α+c*α^2= -(t^2)) ∧
      good a b c) ∨ bad a b c := by
  obtain ⟨z,hz⟩ := has_any hr v
  have h := (has_leaf p).mul (hz.mul hz)
  have hp : ¬(evenZ a ∧ evenZ b ∧ evenZ c) := by
    simpa only [evZ] using hprim
  have ans : answer p a b c := by
    cases s
    · apply classify p z _ _ _ hp
      exact equal8 hi (Has.eval a b c) h (by simpa [pow_two] using he)
    · apply classify_neg p z _ _ _ hp
      rw [← Int.cast_neg,← Int.cast_neg,← Int.cast_neg]
      apply equal8 hi (Has.eval (-a) (-b) (-c)) h
      change (a:𝓞 K)+b*α+c*α^2 = -(leaf p*v^2) at he
      push_cast
      linear_combination -he
  rcases ans with ⟨h0,hg⟩|hb
  · refine .inl ⟨⟨v,?_⟩,convert_good a b c hg⟩
    subst p
    cases s
    · left; simpa [leaf] using he
    · right; simpa [leaf] using he
  · exact .inr (convert_bad a b c hb)

include hi hr ht hs hc in
theorem filter29_given (a b c : ℤ) (hprim : ¬(2∣a ∧ 2∣b ∧ 2∣c))
    (ε : (𝓞 K)ˣ) (e f : Bool) (w : 𝓞 K)
    (he : (a:𝓞 K)+b*α+c*α^2=(ε:𝓞 K)*(if e then θ else 1)*(if f then 1+θ else 1)*w^2)
    (hn : 0 < Algebra.norm ℤ ((a:𝓞 K)+b*α+c*α^2)) :
    ((∃ t : 𝓞 K, (a:𝓞 K)+b*α+c*α^2=t^2 ∨ (a:𝓞 K)+b*α+c*α^2= -(t^2)) ∧
      good a b c) ∨ bad a b c := by
  rw [he] at hn
  have h := pos_eps ht hs ε e f w hn
  obtain ⟨⟨s,i,j,k⟩,v,hv⟩ := exhaust hi hr ht hs hc ε
  rw [hv,map_mul,map_pow,norm_lv ht hs] at h
  have hij : i = j := by
    by_contra heq
    simp only [heq,ite_false] at h
    nlinarith [sq_nonneg (Algebra.norm ℤ v)]
  subst j
  rw [hv,reorganize] at he
  exact filterAux hi hr a b c hprim (i,k,e,f) (v*w) s he

end
end X29

namespace X29
open NumberField

theorem filter29 (a b c : ℤ) (hprim : ¬(2∣a ∧ 2∣b ∧ 2∣c))
    (ε : (𝓞 K)ˣ) (e f : Bool) (w : 𝓞 K)
    (he : (a:𝓞 K)+b*α+c*α^2=(ε:𝓞 K)*(if e then θ else 1)*(if f then 1+θ else 1)*w^2)
    (hn : 0 < Algebra.norm ℤ ((a:𝓞 K)+b*α+c*α^2)) :
    ((∃ t : 𝓞 K, (a:𝓞 K)+b*α+c*α^2=t^2 ∨ (a:𝓞 K)+b*α+c*α^2= -(t^2)) ∧
      good a b c) ∨ bad a b c :=
  filter29_given poly_inj repr norm_theta norm_succ sqIndex a b c hprim ε e f w he hn

end X29
