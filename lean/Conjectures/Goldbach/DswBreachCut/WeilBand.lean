import Conjectures.Goldbach.DswBreachCut.MainEstimate

/- OscFourier -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}

namespace Quad
variable (Q : Quad F)

open FruitG1.CompositeWeil
variable {ψ : AddChar F ℂ} {M₀ α β : F[X]}


def twist (ψ : AddChar F ℂ) (G P α β : F[X]) :=
  ∑ x : V F P.natDegree, ∑ y : V F P.natDegree,
    residueChar F ψ P (α*x.val+β*y.val) * (Q.hit (G*P) x.val y.val:ℂ)

lemma complete_one (hp : P.Monic) (hψ : ψ ≠ 1) (hn : i+k = P.natDegree)
    (f : F[X] → ℂ) (hf : ∀ x y, P ∣ x-y → f x = f y) :
    (Fintype.card F:ℂ)^k * (∑ u : V F i, f u.val) =
      ∑ α : V F k, ∑ x : V F P.natDegree, residueChar F ψ P (α.val*x.val) * f x.val := by
  simpa only [zero_add,sub_zero,mul_comm] using complete_box hp hψ hn 0 f hf

lemma complete_two (hp : P.Monic) (hψ : ψ ≠ 1) (hc : Q.step G)
    (hi : i+k = P.natDegree) (hj : j+l = P.natDegree) :
    (Fintype.card F:ℂ)^(k+l) *
      ((∑ x : V F i, ∑ y : V F j, Q.hit (G*P) x.val y.val : ℝ):ℂ) =
      ∑ α : V F k, ∑ β : V F l, Q.twist ψ G P α.val β.val := by
  have h₁ (x x' : F[X]) (hx : P ∣ x-x') :
      (∑ y : V F j, (Q.hit (G*P) x y.val:ℂ)) =
        ∑ y : V F j, (Q.hit (G*P) x' y.val:ℂ) :=
    sum_congr rfl fun y _ => congrArg Complex.ofReal (Q.step_period hc P x y.val x' y.val hx (by simp))
  simp only [Complex.ofReal_sum]
  rw [pow_add,mul_comm ((Fintype.card F:ℂ)^k),mul_assoc,complete_one hp hψ hi _ h₁,mul_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [mul_sum]
  have h₂ (x : V F P.natDegree) := complete_one hp hψ hj
    (fun y => (Q.hit (G*P) x.val y:ℂ)) (fun y t hy => congrArg Complex.ofReal
      (Q.step_period hc P x.val y x.val t (by simp) hy))
  simp_rw [mul_left_comm ((Fintype.card F:ℂ)^l) (residueChar F ψ P _),h₂,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  simp only [twist,residueChar_add,mul_assoc]

lemma zero_twist (ψ : AddChar F ℂ) (G P : F[X]) :
    Q.twist ψ G P 0 0 =
      ((∑ x : V F P.natDegree, ∑ y : V F P.natDegree, Q.hit (G*P) x.val y.val:ℝ):ℂ) := by
  simp [twist,residueChar_zero]

def frequencies (F : Type) [Field F] [Fintype F] (i j : ℕ) :=
  (univ : Finset (V F i × V F j)).erase (0,0)

def errorSum (ψ : AddChar F ℂ) (G P : F[X]) (i j : ℕ) :=
  ∑ w ∈ frequencies F i j, Q.twist ψ G P w.1.val w.2.val

lemma errorSum_eq (hp : P.Monic) (hψ : ψ ≠ 1) (hc : Q.step G)
    (hi : i+k = P.natDegree) (hj : j+l = P.natDegree) :
    Q.errorSum ψ G P k l =
      (Fintype.card F:ℂ)^(k+l) * ((∑ x : V F i, ∑ y : V F j,
        Q.hit (G*P) x.val y.val:ℝ):ℂ) -
        ((∑ x : V F P.natDegree, ∑ y : V F P.natDegree, Q.hit (G*P) x.val y.val:ℝ):ℂ) := by
  rw [Q.complete_two hp hψ hc hi hj,← Q.zero_twist ψ G P,errorSum,frequencies,
    sum_erase_eq_sub (mem_univ _),Fintype.sum_prod_type]
  rfl


lemma box_swap (G : F[X]) (n i j : ℕ) :
    Q.boxSum G n i j = ∑ P : M F n, ∑ x : V F i, ∑ y : V F j, Q.hit (G*P.val) x.val y.val := by
  simp only [boxSum,raw,indicators,hit]
  simp_rw [sum_comm (s := univ) (t := (univ : Finset (M F n)))]

lemma full_box (hg : G.Monic) (hc : Q.step G) (n : ℕ) :
    Q.boxSum G n n n = (Fintype.card F:ℝ)^(n+n)*Q.bias G n :=
  sub_eq_zero.mp (Q.periodic_fluct hg hc le_rfl le_rfl)

lemma fluct_fourier (hg : G.Monic) (hψ : ψ ≠ 1) (hc : Q.step G)
    (hi : i+k = n) (hj : j+l = n) :
    (Fintype.card F:ℂ)^(k+l)*(Q.fluct G n i j:ℂ) =
      ∑ P : M F n, Q.errorSum ψ G P.val k l := by
  have h (P : M F n) : Q.errorSum ψ G P.val k l =
      (Fintype.card F:ℂ)^(k+l) * ((∑ x : V F i, ∑ y : V F j,
        Q.hit (G*P.val) x.val y.val:ℝ):ℂ) -
        ((∑ x : V F n, ∑ y : V F n, Q.hit (G*P.val) x.val y.val:ℝ):ℂ) := by
    rw [Q.errorSum_eq P.property.1 hψ hc (hi.trans P.property.2.symm)
      (hj.trans P.property.2.symm),P.property.2]
  simp_rw [h]
  rw [sum_sub_distrib,← mul_sum,← Complex.ofReal_sum,← Complex.ofReal_sum,
    ← Q.box_swap,← Q.box_swap,Q.full_box hg hc,fluct]
  rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_natCast,mul_sub,← mul_assoc _ _ (Q.bias G n:ℂ),
    ← pow_add,show k+l+(i+j) = n+n by omega]

end Quad
end DswBreach.Switch
end
end

/- GoodModulus -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}

namespace Quad
variable (Q : Quad F)

open FruitG1.CompositeWeil
variable {ψ : AddChar F ℂ} {M₀ α β : F[X]}


open OddTwin.Char3Prop26Closure

lemma permute (hp : P.Monic) (hc : IsCoprime S P)
    (A : F[X]) (f : F[X] → ℂ) (hf : ∀ x y, P ∣ x-y → f x=f y) :
    (∑ t : V F P.natDegree, f (S*t.val+A)) = ∑ t : V F P.natDegree, f t.val := by
  let g (t : V F P.natDegree) := reduce hp (S*t.val+A)
  have hg : Function.Injective g := by
    intro x y e
    have hd := dvd_sub (reduce_spec hp (S*y.val+A)) (reduce_spec hp (S*x.val+A))
    change P ∣ ((g y).val-_) - ((g x).val-_) at hd
    rw [e,sub_sub_sub_cancel_left,add_sub_add_right_eq_sub,← mul_sub] at hd
    exact small_eq (hc.symm.dvd_of_dvd_mul_left hd)
  exact Eq.trans (sum_congr rfl fun t _ => (hf _ _ (reduce_spec hp _)).symm)
    (Equiv.sum_comp (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)) (fun x => f x.val))

def sumOn (ψ : AddChar F ℂ) (P α β : F[X]) (x y : F[X]) :=
  if P ∣ x*y-Q.det then residueChar F ψ P (α*x+β*y) else 0

omit [Fintype F] in
lemma on_period (hp : P.Monic) (ψ : AddChar F ℂ) (α β x y s t : F[X])
    (hx : P ∣ x-s) (hy : P ∣ y-t) :
    Q.sumOn ψ P α β x y = Q.sumOn ψ P α β s t := by
  have e : P ∣ (x*y-Q.det)-(s*t-Q.det) := by
    rw [show x*y-Q.det-(s*t-Q.det)=(x-s)*y+s*(y-t) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _)
  have he : P ∣ x*y-Q.det ↔ P ∣ s*t-Q.det :=
    ⟨fun h => by simpa using dvd_sub h e,fun h => by simpa using dvd_add e h⟩
  have hr : P ∣ (α*x+β*y)-(α*s+β*t) := by
    rw [show α*x+β*y-(α*s+β*t)=α*(x-s)+β*(y-t) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)
  simp only [sumOn,he,Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ hp hr]

omit [Fintype F] in
lemma coprime_xy (hd : IsCoprime Q.det P) (h : P ∣ x*y-Q.det) : IsCoprime x P := by
  obtain ⟨u,v,he⟩ := hd
  obtain ⟨q,hq⟩ := h
  exact ⟨u*y,v-u*q,by linear_combination he+u*hq⟩

omit [Fintype F] in
lemma inv_iff (hc : IsCoprime x P) :
    P ∣ x*y-Q.det ↔ P ∣ y-Q.det*polyModInv P x := by
  have hd : P ∣ x*(Q.det*polyModInv P x)-Q.det := by
    rw [show x*(Q.det*polyModInv P x)-Q.det=Q.det*(x*polyModInv P x-1) by ring]
    exact dvd_mul_of_dvd_right (dvd_mul_polyModInv_sub_one hc) _
  rw [← show P ∣ x*(y-Q.det*polyModInv P x) ↔ P ∣ y-Q.det*polyModInv P x from
    ⟨hc.symm.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩]
  rw [mul_sub,show x*y-x*(Q.det*polyModInv P x)=(x*y-Q.det)-(x*(Q.det*polyModInv P x)-Q.det) by ring]
  exact (dvd_sub_left hd).symm

lemma on_sum (hp : P.Monic) (hd : IsCoprime Q.det P) (ψ : AddChar F ℂ) (α β : F[X]) :
    (∑ x : V F P.natDegree, ∑ y : V F P.natDegree, Q.sumOn ψ P α β x.val y.val) =
      polyKloostermanSum ψ P α (β*Q.det) := by
  rw [polyKloostermanSum,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : IsCoprime x.val P
  · rw [ite_eq_left hx]
    let z := Q.det*polyModInv P x.val
    rw [sum_eq_single (reduce hp z)]
    · rw [Q.on_period hp ψ α β _ _ x.val z (by simp) (reduce_spec hp z),
        sumOn,ite_eq_left ((Q.inv_iff hx).mpr (by unfold z;simp)),mul_assoc]
    · intro u _ hu
      refine ite_eq_right fun h => hu (small_eq ?_)
      simpa [z] using dvd_sub ((Q.inv_iff hx).mp h) (reduce_spec hp z)
    exact fun h => False.elim (h (mem_univ _))
  rw [ite_eq_right hx]
  exact sum_eq_zero fun y _ => ite_eq_right fun h => hx (Q.coprime_xy hd h)


omit [Fintype F] in
lemma transform_iff (hs : IsCoprime Q.S P) (x y : F[X]) :
    P ∣ (Q.S*x+Q.U)*(Q.S*y+Q.V')-Q.det ↔ P ∣ Q.eval x y := by
  rw [show (Q.S*x+Q.U)*(Q.S*y+Q.V')-Q.det=Q.S*Q.eval x y by unfold det eval;ring]
  exact ⟨hs.symm.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

omit [Fintype F] in
lemma unit_point (hp : P.Monic) (hs : IsCoprime Q.S P) (hu : P ∣ Q.S*I-1)
    (ψ : AddChar F ℂ) (α β x y : F[X]) :
    residueChar F ψ P (α*x+β*y)*(Q.hit P x y:ℂ) =
      residueChar F ψ P (-(I*(α*Q.U+β*Q.V')))*
      Q.sumOn ψ P (I*α) (I*β) (Q.S*x+Q.U) (Q.S*y+Q.V') := by
  by_cases h : P ∣ Q.eval x y
  · rw [sumOn,ite_eq_left ((Q.transform_iff hs x y).mpr h),hit,ite_eq_left h,
      Complex.ofReal_one,mul_one,← residueChar_add]
    apply Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ hp
    obtain ⟨t,ht⟩ := hu
    exact ⟨-t*(α*x+β*y),by linear_combination -(α*x+β*y)*ht⟩
  simp only [hit,sumOn,Q.transform_iff hs,h,ite_false,mul_zero,Complex.ofReal_zero]

lemma good_eval (hp : P.Monic) (hs : IsCoprime Q.S P) (hd : IsCoprime Q.det P)
    (hu : P ∣ Q.S*I-1) (ψ : AddChar F ℂ) (α β : F[X]) :
    Q.twist ψ 1 P α β =
    residueChar F ψ P (-(I*(α*Q.U+β*Q.V'))) *
      polyKloostermanSum ψ P (I*α) (I*β*Q.det) := by
  simp only [twist,one_mul,Q.unit_point hp hs hu,← mul_sum]
  rw [← Q.on_sum hp hd ψ (I*α) (I*β)]
  apply congrArg (_ * ·)
  have hv (x : F[X]) := permute hp hs Q.V' (Q.sumOn ψ P (I*α) (I*β) x)
    (fun y t h => Q.on_period hp ψ _ _ x y x t (by simp) h)
  simp_rw [hv]
  exact permute hp hs Q.U (fun x => ∑ y : V F P.natDegree,
    Q.sumOn ψ P (I*α) (I*β) x y.val)
    (fun x s h => sum_congr rfl fun y _ => Q.on_period hp ψ _ _ x _ s _ h (by simp))

lemma char_norm (ψ : AddChar F ℂ) (P x : F[X]) : ‖residueChar F ψ P x‖ = 1 :=
  Char3Prop26Final.addChar_norm_eq_one ψ _

omit [Fintype F] in
lemma gcd_small (hp : P.Monic) (hu : IsCoprime I P) (hd : IsCoprime D P)
    (α β : F[X]) :
    (EuclideanDomain.gcd P (EuclideanDomain.gcd (I*α) (I*β*D))).natDegree ≤
      (DualRows.common P α β).natDegree := by
  let W := EuclideanDomain.gcd P (EuclideanDomain.gcd (I*α) (I*β*D))
  have hw : W ∣ P := EuclideanDomain.gcd_dvd_left _ _
  have h1 : W ∣ EuclideanDomain.gcd (I*α) (I*β*D) := EuclideanDomain.gcd_dvd_right _ _
  have ha := hu.symm.of_isCoprime_of_dvd_left hw
  have hb := hd.symm.of_isCoprime_of_dvd_left hw
  have hn := (mem_divisors3 hp.ne_zero).mp (common_mem hp α β)
  refine natDegree_le_of_dvd (dvd_common.mpr ⟨hw,?_,?_⟩) hn.1.ne_zero
  · exact ha.dvd_of_dvd_mul_left (h1.trans (EuclideanDomain.gcd_dvd_left _ _))
  exact ha.dvd_of_dvd_mul_left (hb.dvd_of_dvd_mul_right
    (h1.trans (EuclideanDomain.gcd_dvd_right _ _)))

lemma good_bound (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) (hp : P.Monic)
    (hs : IsCoprime Q.S P) (hd : IsCoprime Q.det P) (α β : F[X]) :
    ‖Q.twist ψ 1 P α β‖ ≤ (2:ℝ)^(AsymmetricRough.factorSet P).card *
      Real.sqrt ((Fintype.card F:ℝ)^P.natDegree) *
      Real.sqrt ((Fintype.card F:ℝ)^(DualRows.common P α β).natDegree) := by
  obtain ⟨u,v,h⟩ := hs
  have hu : P ∣ Q.S*u-1 := ⟨-v,by linear_combination h⟩
  have hu' : IsCoprime u P := ⟨Q.S,v,by linear_combination h⟩
  rw [Q.good_eval hp ⟨u,v,h⟩ hd hu,norm_mul,char_norm,one_mul]
  exact (FruitG1.CompositeWeil.bound ho hp hψ _ _).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pow_le_pow_right₀
      (Nat.one_le_cast.mpr Fintype.card_pos) (gcd_small hp hu' hd α β))) (by positivity))

end Quad
end DswBreach.Switch
end
end

/- RoughModulus -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}

namespace Quad
variable (Q : Quad F)

open FruitG1.CompositeWeil
variable {ψ : AddChar F ℂ} {M₀ α β : F[X]}


omit [Fintype F] in
lemma basic_hit (P x y : F[X]) : 0 ≤ Q.hit P x y := by unfold hit; split <;> simp

lemma one_linear (hp : P.Monic) (x : F[X]) :
    (∑ y : V F P.natDegree, Q.hit P x y.val) ≤
      ∑ D ∈ monicDivisors P,
        (Fintype.card F:ℝ)^D.natDegree * testRow D D Q.S Q.U Q.V' Q.T x := by
  rw [Q.line_eq]
  have hw := common_mem hp (Q.U+Q.S*x) (-(Q.T+Q.V'*x))
  obtain ⟨hm,ha,hb⟩ := mem_filter.mp hw
  rw [dvd_neg] at hb
  have he (D : F[X]) : 0 ≤ testRow D D Q.S Q.U Q.V' Q.T x := by
    unfold testRow
    split <;> simp
  apply le_trans _ (single_le_sum (fun D _ => mul_nonneg (by positivity) (he D)) hm)
  rw [testRow,ite_eq_left ⟨ha,hb⟩,mul_one]
  exact lin_bound hp _ _

lemma summed_linear (hp : P.Monic) (hd : D ∈ monicDivisors P) :
    (∑ x : V F P.natDegree, (Fintype.card F:ℝ)^D.natDegree *
      testRow D D Q.S Q.U Q.V' Q.T x.val) ≤
      (Fintype.card F:ℝ)^P.natDegree * (Fintype.card F:ℝ)^(DualRows.common P Q.S Q.U).natDegree := by
  obtain ⟨hm,hdiv⟩ := (mem_monicDivisors_iff hp.ne_zero).mp hd
  have hh := testBound hm D Q.S Q.U Q.V' Q.T
  rw [← periodic_mean hm (natDegree_le_of_dvd hdiv hp.ne_zero)
    (periodic_test (dvd_refl D) Q.S Q.U Q.V' Q.T)] at hh
  have ha := (le_abs_self _).trans hh
  obtain ⟨hd',hs,hu⟩ := dvd_common.mp (dvd_refl (DualRows.common D Q.S Q.U))
  have h' : DualRows.common D Q.S Q.U ∣ DualRows.common P Q.S Q.U :=
    dvd_common.mpr ⟨hd'.trans hdiv,hs,hu⟩
  have he := natDegree_le_of_dvd h' ((mem_divisors3 hp.ne_zero).mp (common_mem hp Q.S Q.U)).1.ne_zero
  rw [← mul_sum]
  rw [mean,div_le_div_iff₀ (by positivity) (by positivity)] at ha
  rw [mul_comm]
  apply ha.trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos) he) (by positivity)

lemma count_mod (hp : P.Monic) :
    (∑ x : V F P.natDegree, ∑ y : V F P.natDegree, Q.hit P x.val y.val) ≤
      ((monicDivisors P).card:ℝ) * ((Fintype.card F:ℝ)^P.natDegree *
      (Fintype.card F:ℝ)^(DualRows.common P Q.S Q.U).natDegree) := by
  apply le_trans (sum_le_sum fun x _ => Q.one_linear hp x.val)
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hd => Q.summed_linear hp hd

def rescale (A B T : F[X]) : Quad F where
  S := T^2*Q.S
  U := T*(Q.U+Q.S*A)
  V' := T*(Q.V'+Q.S*B)
  T := Q.eval A B

omit [Fintype F] in
lemma rescale_eval (A B T x y : F[X]) : (Q.rescale A B T).eval x y = Q.eval (A+T*x) (B+T*y) := by
  simp only [eval,rescale]
  ring

omit [Fintype F] in
lemma rescale_det (A B T : F[X]) : (Q.rescale A B T).det = T^2*Q.det := by
  simp only [det,eval,rescale]
  ring

omit [Fintype F] in
lemma split_hit (hs : Q.step G) (hc : IsCoprime (G*B) P) (x y r t : F[X]) :
    Q.hit (G*(B*P)) (x+B*r) (y+B*t) =
      Q.hit (G*B) x y * (Q.rescale x y B).hit P r t := by
  have he : G*B*P ∣ Q.eval (x+B*r) (y+B*t) ↔
      G*B ∣ Q.eval (x+B*r) (y+B*t) ∧ P ∣ Q.eval (x+B*r) (y+B*t) :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
      fun h => hc.mul_dvd h.1 h.2⟩
  rw [← Q.step_period hs B (x+B*r) (y+B*t) x y (by simp) (by simp)]
  simp only [hit,← mul_assoc G B P,he,rescale_eval]
  split_ifs <;> norm_num <;> tauto


omit [Fintype F] in
lemma split_point (hs : Q.step G) (hc : IsCoprime (G*B) P) (hb : B.Monic) (hp : P.Monic)
    (ψ : AddChar F ℂ) (α β x y r t : F[X]) :
    residueChar F ψ (B*P) (α*(x+B*r)+β*(y+B*t)) *
        (Q.hit (G*(B*P)) (x+B*r) (y+B*t):ℂ) =
      (residueChar F ψ (B*P) (α*x+β*y)*(Q.hit (G*B) x y:ℂ)) *
      (residueChar F ψ P (α*r+β*t)*((Q.rescale x y B).hit P r t:ℂ)) := by
  rw [Q.split_hit hs hc,show α*(x+B*r)+β*(y+B*t) = (α*x+β*y)+B*(α*r+β*t) by ring,
    residueChar_add,cancel_char ψ hb hp,Complex.ofReal_mul]
  ring

lemma split_twist (hs : Q.step G) (hc : IsCoprime (G*B) P) (hb : B.Monic) (hp : P.Monic)
    (ψ : AddChar F ℂ) (α β : F[X]) :
    Q.twist ψ G (B*P) α β =
      ∑ x : V F B.natDegree, ∑ y : V F B.natDegree,
        (residueChar F ψ (B*P) (α*x.val+β*y.val)*(Q.hit (G*B) x.val y.val:ℂ)) *
        (Q.rescale x.val y.val B).twist ψ 1 P α β := by
  unfold twist
  rw [sum_digits hb hp (fun x => ∑ y : V F (B*P).natDegree,
    residueChar F ψ (B*P) (α*x+β*y.val)*(Q.hit (G*(B*P)) x y.val:ℂ))]
  refine sum_congr rfl fun x _ => ?_
  have h (x : F[X]) := sum_digits hb hp (fun y =>
    residueChar F ψ (B*P) (α*x+β*y)*(Q.hit (G*(B*P)) x y:ℂ))
  simp_rw [h]
  rw [sum_comm]
  simp only [mul_sum,one_mul,Q.split_point hs hc hb hp]

omit [Fintype F] in
lemma hit_le (B G x y : F[X]) : Q.hit (G*B) x y ≤ Q.hit B x y := by
  unfold hit
  split
  · rename_i h
    rw [ite_eq_left ((dvd_mul_left _ _).trans h)]
  split <;> simp

lemma twist_bound (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (hs : Q.step G) (hc : IsCoprime (G*B) P) (hb : B.Monic) (hp : P.Monic)
    (hu : IsCoprime Q.S P) (hv : IsCoprime Q.det P) (α β : F[X]) :
    ‖Q.twist ψ G (B*P) α β‖ ≤
      ((monicDivisors B).card:ℝ) * ((Fintype.card F:ℝ)^B.natDegree *
      (Fintype.card F:ℝ)^(DualRows.common B Q.S Q.U).natDegree) *
      ((2:ℝ)^(AsymmetricRough.factorSet P).card * Real.sqrt ((Fintype.card F:ℝ)^P.natDegree) *
        Real.sqrt ((Fintype.card F:ℝ)^(DualRows.common P α β).natDegree)) := by
  have hbp := hc.of_isCoprime_of_dvd_left (dvd_mul_left B G)
  rw [Q.split_twist hs hc hb hp]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Q.count_mod hb) (by positivity))
  simp only [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_))
  rw [norm_mul,norm_mul,char_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Q.basic_hit _ _ _)]
  refine mul_le_mul (Q.hit_le _ _ _ _) ((Q.rescale _ _ _).good_bound ho hψ hp ?_ ?_ α β)
    (norm_nonneg _) (Q.basic_hit ..)
  · exact hbp.pow_left.mul_left hu
  rw [rescale_det]
  exact hbp.pow_left.mul_left hv

end Quad
end DswBreach.Switch
end
end

/- SquarePeel -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}

namespace Quad
variable (Q : Quad F)

open FruitG1.CompositeWeil
variable {ψ : AddChar F ℂ} {M₀ α β : F[X]}


open OddTwin.Char3Prop26Final
variable {W C : F[X]}

omit [Fintype F] in
lemma put_in (hp : P.Monic) (hir : Irreducible P) (he : E.Monic) (hb : B.Monic)
    (hP : P ∣ W) (hE : E ∣ W) :
    ∃ E' B' : F[X], E'.Monic ∧ B'.Monic ∧ E' ∣ W ∧ P*(E*B^2)=E'*B'^2 := by
  by_cases h : P ∣ E
  · obtain ⟨t,ht⟩ := h
    have hm := hp.of_mul_monic_left (show (P*t).Monic by rw [← ht];exact he)
    exact ⟨t,P*B,hm,hp.mul hb,(dvd_mul_left t P).trans (ht ▸ hE : P*t ∣ W),by rw [ht];ring⟩
  obtain ⟨L,hL⟩ := hE
  have hd := (hir.prime.dvd_or_dvd (show P ∣ E*L from hL ▸ hP)).resolve_left h
  exact ⟨P*E,B,hp.mul he,hb,by rw [hL,mul_comm P];exact mul_dvd_mul (dvd_refl _) hd,
    (mul_assoc ..).symm⟩

omit [Fintype F] in
lemma square_decomp {J : F[X]} (hJ : J.Monic) (W : F[X]) :
    ∃ E B P : F[X], E.Monic ∧ B.Monic ∧ P.Monic ∧ E ∣ W ∧
      J=E*B^2*P ∧ IsCoprime P W ∧ IsCoprime (E*B^2) P := by
  by_cases h : IsCoprime J W
  · exact ⟨1,1,J,monic_one,monic_one,hJ,one_dvd _,by simp,h,by simp only [one_pow,one_mul];exact isCoprime_one_left⟩
  obtain ⟨q,hq,hqJ,hqW⟩ := exists_irred_dvd_of_not_coprime h hJ.ne_zero
  let p := normalize q
  have hp : p.Monic := monic_normalize hq.ne_zero
  have hi : Irreducible p := (normalize_associated q).irreducible_iff.mpr hq
  have hpJ : p ∣ J := (normalize_associated _).dvd_iff_dvd_left.mpr hqJ
  have hpW : p ∣ W := (normalize_associated _).dvd_iff_dvd_left.mpr hqW
  obtain ⟨hr,he,_⟩ := div_monic_of_mem_monicDivisors hJ
    ((mem_monicDivisors_iff hJ.ne_zero).mpr ⟨hp,hpJ⟩)
  have lt : (J/p).natDegree < J.natDegree := by
    have ha := congrArg natDegree he
    rw [hp.natDegree_mul hr] at ha
    have hpos := hi.natDegree_pos
    omega
  obtain ⟨E,B,P,hE,hB,hP,hw,hj,hc,hc'⟩ := square_decomp hr W
  obtain ⟨E',B',hm,hn,hh,ha⟩ := put_in hp hi hE hB hpW hw
  refine ⟨E',B',P,hm,hn,hP,hh,?_,hc,?_⟩
  · exact he.symm.trans (by rw [hj,← mul_assoc,ha])
  rw [← ha]
  exact (hc.symm.of_isCoprime_of_dvd_left hpW).mul_left hc'
termination_by J.natDegree
decreasing_by exact lt

end Quad
end DswBreach.Switch
end
end

/- WeilCost -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}

namespace Quad
variable (Q : Quad F)

open FruitG1.CompositeWeil
variable {ψ : AddChar F ℂ} {M₀ α β : F[X]}


open OddTwin.Char3Prop26Closure FruitG1.Collapse
variable {W C : F[X]}

lemma root_cost {q : ℝ} (hq : 1 ≤ q) (h : k = i+j+2*l) (h' : n = k+m)
    (hr : i ≤ r) (ha : d ≤ i) :
    q^k*q^d*(Real.sqrt (q^m)*Real.sqrt (q^z)) ≤
      q^(i+j+l+z)*Real.sqrt (q^(n+r)) := by
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ q^m),
    Real.sq_sqrt (by positivity : 0 ≤ q^z),Real.sq_sqrt (by positivity : 0 ≤ q^(n+r)),
    ← pow_mul,← pow_add]
  exact pow_le_pow_right₀ hq (by omega)

def support (G : F[X]) := G*Q.S*Q.det

omit [Fintype F] in
lemma decomp (hj : J.Monic) (G : F[X]) :
    let C := DualRows.common J Q.S Q.U
    ∃ E B P : F[X], E.Monic ∧ B.Monic ∧ P.Monic ∧ E ∣ Q.support G ∧
      J=C*(E*B^2)*P ∧ IsCoprime (G*(C*(E*B^2))) P ∧
      IsCoprime Q.S P ∧ IsCoprime Q.det P := by
  intro C
  have hh := common_mem hj Q.S Q.U
  obtain ⟨_,_,hcs,_⟩ := (mem_divisors3 hj.ne_zero).mp hh
  obtain ⟨hm,he,_⟩ := div_monic_of_mem_monicDivisors hj (mem_filter.mp hh).1
  obtain ⟨E,B,P,hE,hB,hP,hW,hJ,hc,hb⟩ := square_decomp hm (Q.support G)
  have hs := hc.symm.of_isCoprime_of_dvd_left (show Q.S ∣ Q.support G from
    (dvd_mul_left _ _).trans (dvd_mul_right _ _))
  have hg := hc.symm.of_isCoprime_of_dvd_left (show G ∣ Q.support G from
    (dvd_mul_right _ _).trans (dvd_mul_right _ _))
  exact ⟨E,B,P,hE,hB,hP,hW,he.symm.trans (by rw [hJ,← mul_assoc]),
    hg.mul_left ((hs.of_isCoprime_of_dvd_left hcs).mul_left hb),hs,
    hc.symm.of_isCoprime_of_dvd_left (dvd_mul_left _ _)⟩

def priceBound (K q : ℝ) (n r : ℕ) :=
  K^2*Real.sqrt (q^(n+r))

lemma pay (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) (hs : Q.step G)
    (ht : ∀ A : F[X], A ∣ J → (monicDivisors A).card ≤ K)
    (hj : J ∈ M F n) (hm : B.Monic) (hp : P.Monic) (he : J = B*P)
    (hc : IsCoprime (G*B) P) (hu : IsCoprime Q.S P) (hv : IsCoprime Q.det P)
    (hk : B.natDegree = i+j+2*l) (hr : i ≤ r)
    (hd : (DualRows.common B Q.S Q.U).natDegree ≤ i) (α β : F[X]) :
    ‖Q.twist ψ G J α β‖ ≤
      priceBound K (Fintype.card F) n r *
        (Fintype.card F:ℝ)^(i+j+l+(DualRows.common P α β).natDegree) := by
  have hB : ((monicDivisors B).card:ℝ) ≤ K := by exact_mod_cast ht B ⟨P,he⟩
  have hP : (2:ℝ)^(AsymmetricRough.factorSet P).card ≤ K := by
    exact_mod_cast (two_pow_card_factorSet_le_card_monicDivisors hp.ne_zero).trans
      (ht P ⟨B,he.trans (mul_comm ..)⟩)
  have hlen : n = B.natDegree+P.natDegree := hj.2.symm.trans
    ((congrArg natDegree he).trans (hm.natDegree_mul hp))
  rw [he]
  apply le_trans (Q.twist_bound ho hψ hs hc hm hp hu hv α β)
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hB (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (by positivity))
      (by positivity)) (by positivity) (by positivity))
  unfold priceBound
  have he' := mul_le_mul_of_nonneg_left
    (root_cost (z := (DualRows.common P α β).natDegree)
      (show 1 ≤ (Fintype.card F:ℝ) from Nat.one_le_cast.mpr Fintype.card_pos) hk hlen hr hd)
    (sq_nonneg (K:ℝ))
  convert he' using 1 <;> ring


def price (C E B A : F[X]) :=
  (Fintype.card F:ℝ)^(C.natDegree+E.natDegree+B.natDegree+A.natDegree)

lemma charge (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) (hs : Q.step G)
    (ht : ∀ A : F[X], A ∣ J → (monicDivisors A).card ≤ K)
    (hj : J ∈ M F n) (hr : R ≠ 0) (hw : Q.support G ≠ 0)
    (hf : ∀ A, A ∣ Q.S → A ∣ Q.U → A ∣ R)
    (hα : Z ≠ 0) (hz : Z=α ∨ Z=β) :
    ∃ C ∈ monicDivisors R, ∃ E ∈ monicDivisors (Q.support G),
      ∃ A ∈ monicDivisors Z, ∃ B : F[X], B.Monic ∧ B.natDegree ≤ n ∧
        C*(E*B^2)*A ∣ J ∧ ‖Q.twist ψ G J α β‖ ≤
          priceBound K (Fintype.card F) n R.natDegree * price C E B A := by
  let C := DualRows.common J Q.S Q.U
  obtain ⟨hm,hJ,hc,hu⟩ := (mem_divisors3 hj.1.ne_zero).mp (common_mem hj.1 Q.S Q.U)
  have hd : C ∣ R := hf _ hc hu
  obtain ⟨E,B,P,hE,hB,hP,hW,he,hcp,hs',hδ⟩ := Q.decomp hj.1 G
  let A := DualRows.common P α β
  obtain ⟨ha,hpa,ha',hb'⟩ := (mem_divisors3 hP.ne_zero).mp (common_mem hP α β)
  have hv : A ∣ Z := hz.elim (fun e => e.symm ▸ ha') (fun e => e.symm ▸ hb')
  let M := C*(E*B^2)
  have hm' : M.Monic := hm.mul (hE.mul (hB.pow 2))
  have hMJ : M ∣ J := ⟨P,he⟩
  have hk : M.natDegree = C.natDegree+E.natDegree+2*B.natDegree := by
    rw [show M=C*(E*B^2) from rfl,hm.natDegree_mul (hE.mul (hB.pow 2)),
      hE.natDegree_mul (hB.pow 2),natDegree_pow]
    unfold C
    omega
  have hL : B.natDegree ≤ n := by
    have e := natDegree_le_of_dvd hMJ hj.1.ne_zero
    rw [hj.2,hk] at e
    omega
  have hh : DualRows.common M Q.S Q.U ∣ C := by
    have h := dvd_common.mp (dvd_refl (DualRows.common M Q.S Q.U))
    exact dvd_common.mpr ⟨h.1.trans hMJ,h.2⟩
  refine ⟨C,(mem_monicDivisors_iff hr).mpr ⟨hm,hd⟩,E,(mem_monicDivisors_iff hw).mpr ⟨hE,hW⟩,
    A,(mem_monicDivisors_iff hα).mpr ⟨ha,hv⟩,B,hB,hL,?_,?_⟩
  · exact (mul_dvd_mul (dvd_refl M) hpa).trans (dvd_of_eq he.symm)
  exact Q.pay ho hψ hs ht hj hm' hP he hcp hs' hδ hk (natDegree_le_of_dvd hd hr)
    (natDegree_le_of_dvd hh hm.ne_zero) α β

end Quad
end DswBreach.Switch
end
end

/- ChargeSum -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}

namespace Quad
variable (Q : Quad F)

open FruitG1.CompositeWeil
variable {ψ : AddChar F ℂ} {M₀ α β : F[X]}


variable {W C : F[X]}

def payIf (C E B A J : F[X]) : ℝ :=
  if C*(E*B^2)*A ∣ J then price C E B A else 0

lemma pay_pos (C E B A J : F[X]) : 0 ≤ payIf C E B A J := by
  unfold payIf price
  split <;> positivity

lemma charge_single (hc : C.Monic) (he : E.Monic) (hb : B.Monic) (ha : A.Monic) (n : ℕ) :
    (∑ J : M F n, payIf C E B A J.val) ≤
      (Fintype.card F:ℝ)^n * (1/(Fintype.card F:ℝ)^B.natDegree) := by
  let M := C*(E*B^2)*A
  have hm : M.Monic := (hc.mul (he.mul (hb.pow 2))).mul ha
  have ht : M.natDegree = C.natDegree+E.natDegree+B.natDegree+A.natDegree+B.natDegree := by
    rw [show M=C*(E*B^2)*A from rfl,(hc.mul (he.mul (hb.pow 2))).natDegree_mul ha,
      hc.natDegree_mul (he.mul (hb.pow 2)),he.natDegree_mul (hb.pow 2),natDegree_pow]
    omega
  have h := prob_at (P := M) (G := 1) hm (by simp) n
  have h' : prob M 1 n ≤ 1/(Fintype.card F:ℝ)^M.natDegree := by
    rw [h]
    split <;> first | exact le_rfl | positivity
  simp only [prob,one_mul] at h'
  have h1 := (div_le_iff₀ (by positivity)).mp h'
  have e (J : OddTwin.M F n) : payIf C E B A J.val =
      (if M ∣ J.val then (1:ℝ) else 0) * price C E B A := by
    simp [M,payIf,ite_mul]
  simp_rw [e,← sum_mul]
  apply le_trans (mul_le_mul_of_nonneg_right h1 (by unfold price;positivity))
  rw [ht,pow_add,price]
  exact le_of_eq (by field_simp)

def groupPrice (C E A J : F[X]) (n : ℕ) :=
  ∑ B ∈ through F n, payIf C E B A J

lemma charge_group (hc : C.Monic) (he : E.Monic) (ha : A.Monic) (n : ℕ) :
    (∑ J : M F n, groupPrice C E A J.val n) ≤
      (Fintype.card F:ℝ)^n * ((n:ℝ)+1) := by
  rw [← through_mass F n,mul_sum]
  unfold groupPrice
  rw [sum_comm]
  exact sum_le_sum fun B h => charge_single hc he (mem_through.mp h).1 ha n

def totalPrice (R W Z J : F[X]) (n : ℕ) :=
  ∑ C ∈ monicDivisors R, ∑ E ∈ monicDivisors W, ∑ A ∈ monicDivisors Z,
    groupPrice C E A J n

lemma covers (hC : C ∈ monicDivisors R) (hE : E ∈ monicDivisors W)
    (hA : A ∈ monicDivisors Z) (hB : B.Monic) (hb : B.natDegree ≤ n)
    (hd : C*(E*B^2)*A ∣ J) : price C E B A ≤ totalPrice R W Z J n := by
  rw [totalPrice]
  have h (C E A : F[X]) : 0 ≤ groupPrice C E A J n :=
    sum_nonneg fun _ _ => pay_pos ..
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => h ..) hC)
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => h ..) hE)
  refine le_trans ?_ (single_le_sum (fun _ _ => h ..) hA)
  unfold groupPrice
  refine le_trans ?_ (single_le_sum (fun _ _ => pay_pos ..) (mem_through.mpr ⟨hB,hb⟩))
  rw [payIf,ite_eq_left hd]

lemma charge_total (hr : R ≠ 0) (hw : W ≠ 0) (hz : Z ≠ 0) (n : ℕ) :
    (∑ J : M F n, totalPrice R W Z J.val n) ≤
      ((monicDivisors R).card:ℝ)*(((monicDivisors W).card:ℝ)*
        (((monicDivisors Z).card:ℝ)*((Fintype.card F:ℝ)^n * ((n:ℝ)+1)))) := by
  unfold totalPrice
  simp_rw [sum_comm (s := (univ : Finset (M F n))) (t := monicDivisors R)]
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun C hC => ?_
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun E hE => ?_
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun A hA => charge_group ((mem_monicDivisors_iff hr).mp hC).1
    ((mem_monicDivisors_iff hw).mp hE).1 ((mem_monicDivisors_iff hz).mp hA).1 n

end Quad
end DswBreach.Switch
end
end

/- WeilBox -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}

namespace Quad
variable (Q : Quad F)

open FruitG1.CompositeWeil
variable {ψ : AddChar F ℂ} {M₀ α β : F[X]}


open FruitG1.Collapse
variable {N : ℕ}

structure Regular (G R : F[X]) (N : ℕ) : Prop where
  monic : G.Monic
  step : Q.step G
  full : Q.support G ≠ 0
  thin : (Q.support G).natDegree ≤ N
  common : ∀ A, A ∣ Q.S → A ∣ Q.U → A ∣ R
  ne : R ≠ 0
  small : R.natDegree ≤ N

def weilBox (K q : ℝ) (n r : ℕ) :=
  K^5*((n:ℝ)+1)*q^n * Real.sqrt (q^(n+r))

lemma twist_sum (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) (ht : lossAt F N K)
    (he : Q.Regular G R N) (hn : n ≤ N) (hZ : Z ≠ 0) (hz : Z.natDegree ≤ N)
    (h : Z=α ∨ Z=β) :
    (∑ J : M F n, ‖Q.twist ψ G J.val α β‖) ≤
      weilBox K (Fintype.card F) n R.natDegree := by
  let q : ℝ := Fintype.card F
  let p := priceBound K q n R.natDegree
  have hp : 0 ≤ p := by unfold p priceBound;positivity
  have hr : ((monicDivisors R).card:ℝ) ≤ K := by exact_mod_cast ht R he.ne he.small
  have hw : ((monicDivisors (Q.support G)).card:ℝ) ≤ K := by
    exact_mod_cast ht _ he.full he.thin
  have hv : ((monicDivisors Z).card:ℝ) ≤ K := by exact_mod_cast ht Z hZ hz
  apply le_trans (b := p*(∑ J : M F n, totalPrice R (Q.support G) Z J.val n))
  · rw [mul_sum]
    refine sum_le_sum fun J _ => ?_
    have hτ (B : F[X]) (hb : B ∣ J.val) :=
      ht B (fun h => J.property.1.ne_zero (zero_dvd_iff.mp (h ▸ hb)))
        ((natDegree_le_of_dvd hb J.property.1.ne_zero).trans (J.property.2.le.trans hn))
    obtain ⟨C,hC,E,hE,A,hA,B,hB,hb,hd,hs⟩ := Q.charge ho hψ he.step hτ J.property he.ne
      he.full he.common hZ h
    exact hs.trans (mul_le_mul_of_nonneg_left (covers hC hE hA hB hb hd) hp)
  apply le_trans (mul_le_mul_of_nonneg_left (charge_total he.ne he.full hZ n) hp)
  have hb : (0:ℝ) ≤ q^n*((n:ℝ)+1) := by unfold q;positivity
  have h1 := mul_le_mul_of_nonneg_right hv hb
  have h2 := mul_le_mul hw h1 (by unfold q;positivity) (by positivity)
  have h3 := mul_le_mul hr h2 (by unfold q;positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left h3 hp).trans_eq (by unfold p priceBound q weilBox;ring)

lemma err_freq (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) (ht : lossAt F N K)
    (he : Q.Regular G R N) (hn : n ≤ N) (hk : k ≤ n) (hl : l ≤ n)
    (w : V F k × V F l) (hw : w ∈ frequencies F k l) :
    (∑ J : M F n, ‖Q.twist ψ G J.val w.1.val w.2.val‖) ≤
      weilBox K (Fintype.card F) n R.natDegree := by
  by_cases h₁ : w.1.val = 0
  · have h₂ : w.2.val ≠ 0 :=
      fun h => (mem_erase.mp hw).1 (Prod.ext (Subtype.ext h₁) (Subtype.ext h))
    exact Q.twist_sum ho hψ ht he hn h₂
      (le_trans ((mem_lt_iff h₂).mp w.2.property).le (hl.trans hn)) (Or.inr rfl)
  exact Q.twist_sum ho hψ ht he hn h₁
    (le_trans ((mem_lt_iff h₁).mp w.1.property).le (hk.trans hn)) (Or.inl rfl)

lemma error_total (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) (ht : lossAt F N K)
    (he : Q.Regular G R N) (hn : n ≤ N) (hk : k ≤ n) (hl : l ≤ n) :
    ‖∑ J : M F n, Q.errorSum ψ G J.val k l‖ ≤ (Fintype.card F:ℝ)^(k+l) *
      weilBox K (Fintype.card F) n R.natDegree := by
  unfold errorSum
  rw [sum_comm]
  apply le_trans (norm_sum_le ..)
  refine le_trans (sum_le_card_nsmul _ _ _ (fun w hw =>
    (norm_sum_le _ _).trans (Q.err_freq ho hψ ht he hn hk hl w hw))) ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold weilBox;positivity)
  have h := card_le_univ (frequencies F k l)
  rw [Fintype.card_prod,card_V,card_V,← pow_add] at h
  exact_mod_cast h

theorem fluct_bound (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) (ht : lossAt F N K)
    (he : Q.Regular G R N) (hn : n ≤ N) (hi : i ≤ n) (hj : j ≤ n) :
    |Q.fluct G n i j| ≤ weilBox K (Fintype.card F) n R.natDegree := by
  have hx := Q.error_total ho hψ ht he hn (Nat.sub_le n i) (Nat.sub_le n j)
  rw [← Q.fluct_fourier he.monic hψ he.step (Nat.add_sub_of_le hi) (Nat.add_sub_of_le hj),
    norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at hx
  exact le_of_mul_le_mul_left hx (by positivity)

end Quad
end DswBreach.Switch
end
end

/- WeilBand -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Switch
open DswBreach.Cells DswBreach.Flags DswBreach.DualRows
open OddTwin OddTwin.Char3ReflectionEngine
variable {F : Type} [Field F] {P S E B I C D J a b x y : F[X]} {L : Form F[X]}
variable {i j k d z H r n : ℕ}

open FruitG1.LeftGram FruitG1.Cusp FruitG1.Selberg FruitG1.Dispersion
variable {s : Fin k → F} {μ ν G A R Y : F[X]} {l m : ℕ}

variable [Fintype F] {T : Finset F[X]} {g : Mat F[X]} {K : ℕ}

variable {w : Cut F} {h : Split L a b w} {U Z f : F[X]}

namespace Quad
variable (Q : Quad F)

open FruitG1.CompositeWeil
variable {ψ : AddChar F ℂ} {M₀ α β : F[X]}


open FruitG1.Collapse
variable {N a₀ b₀ t u v η : ℕ}

omit [Fintype F] in
lemma shift_det (A B : F[X]) : (Q.shift A B).det = Q.det := by
  simp only [det,shift,eval]
  ring

omit [Fintype F] in
lemma shift_regular (he : Q.Regular G R N) (A B : F[X]) : (Q.shift A B).Regular G R N := by
  have hw : (Q.shift A B).support G = Q.support G := by rw [support,Q.shift_det];rfl
  refine ⟨he.monic,Q.step_shift he.step A B,hw ▸ he.full,hw ▸ he.thin,?_,he.ne,he.small⟩
  intro C hs hu
  exact he.common C hs (by
    change C ∣ Q.U+Q.S*A at hu
    exact (dvd_add_left (dvd_mul_of_dvd_left hs A)).mp hu)

lemma partial_bound (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) (ht : lossAt F N K)
    (he : Q.Regular G R N) (hn : t ≤ N)
    (hi : a₀ ≤ i) (hj : b₀ ≤ j) (ha : a₀ ≤ t) (hb : b₀ ≤ t)
    (h : Q.Stable i j a₀ b₀ (d+t)) :
    (Fintype.card F:ℝ)^(a₀+b₀)*|Q.osc G i j d t| ≤
      ((Q.band i j (d+t)).card:ℝ) * weilBox K (Fintype.card F) t R.natDegree := by
  rw [← abs_of_nonneg (by positivity : 0 ≤ (Fintype.card F:ℝ)^(a₀+b₀)),← abs_mul,
    Q.osc_change he.monic hi hj h,← nsmul_eq_mul,← sum_const]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e _ =>
    (Q.shift _ _).fluct_bound ho hψ ht (Q.shift_regular he _ _) hn ha hb)

structure Deficit (i j d u v : ℕ) : Prop where
  hu : Q.U ∈ V F (d+v+1)
  hv : Q.V' ∈ V F (d+u+1)
  si : Q.S.natDegree+i ≤ d+v+1
  sj : Q.S.natDegree+j ≤ d+u+1

omit [Fintype F] in
lemma short_product {Y : F[X]} (hy : Y ∈ V F (d+u+1)) (x : V F (t-u)) :
    Y*x.val ∈ V F (d+t) := by
  by_cases hu : u ≤ t
  · exact LT_mono (by omega) (mul_mem_LT _ _ _ _ hy x.property)
  have h : x.val=0 := (mem_V_zero_iff F).mp
    (LT_mono (show t-u ≤ 0 by omega) x.property)
  rw [h,mul_zero]
  exact (V F _).zero_mem

omit [Fintype F] in
lemma deficit_stable (h : Q.Deficit i j d u v) (hi : t-u ≤ i) :
    Q.Stable i j (t-u) (t-v) (d+t) := by
  intro x y a b
  have hs : Q.S ∈ V F (Q.S.natDegree+1) := by
    by_cases he : Q.S = 0
    · rw [he];exact (V F _).zero_mem
    exact (mem_lt_iff he).mpr (by omega)
  have hm : Q.V'+Q.S*y.val ∈ V F (d+u+1) :=
    (V F _).add_mem h.hv (LT_mono h.sj (mul_mem_LT _ _ _ _ hs y.property))
  have hn : Q.U+Q.S*(x.val+a.val) ∈ V F (d+v+1) :=
    (V F _).add_mem h.hu (LT_mono h.si (mul_mem_LT _ _ _ _ hs
      ((V F i).add_mem x.property (LT_mono hi a.property))))
  rw [show Q.eval (x.val+a.val) (y.val+b.val) - Q.eval x.val y.val =
      (Q.V'+Q.S*y.val)*a.val + (Q.U+Q.S*(x.val+a.val))*b.val by unfold eval;ring]
  exact (V F _).add_mem (short_product hm a) (short_product hn b)

def bandExp (s i j d t : ℕ) := min (i+j) (max i (max j (d+t+2-s)))

lemma band_exp (hs : Q.S ≠ 0) (i j d t : ℕ) :
    ((Q.band i j (d+t)).card:ℝ) ≤
      ((i:ℝ)+1)*(Fintype.card F:ℝ)^bandExp Q.S.natDegree i j d t := by
  have h := (card_le_card (Q.band_sub i j (d+t))).trans (Q.low_degree hs i j (d+t+1))
  have h' : (Q.band i j (d+t)).card ≤ Fintype.card F^(i+j) := by
    simpa [Point,card_V,pow_add] using card_le_univ (Q.band i j (d+t))
  unfold bandExp
  rcases min_choice (i+j) (max i (max j (d+t+2-Q.S.natDegree))) with e|e <;> rw [e]
  · exact_mod_cast h'.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < i+1))
  exact_mod_cast h


lemma band_power {q : ℝ} (hq : 1 ≤ q)
    (h : 2*m+3*t+η ≤ 2*(a₀+b₀)+2*(i+j+u+v)) (r : ℕ) :
    q^m*(q^t*Real.sqrt (q^(t+r)))*Real.sqrt (q^η) ≤
      q^(a₀+b₀)*(q^(i+j+u+v)*Real.sqrt (q^r)) := by
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ q^(t+r)),
    Real.sq_sqrt (by positivity : 0 ≤ q^r),Real.sq_sqrt (by positivity : 0 ≤ q^η),
    ← pow_mul,← pow_add]
  exact pow_le_pow_right₀ hq (by omega)

lemma band_arith {s : ℕ} (hi : η ≤ 2*i) (hj : η ≤ 2*j)
    (hd : d+2+η ≤ s+i+j) (u v t : ℕ) :
    2*bandExp s i j d t+3*t+η ≤ 2*((t-u)+(t-v))+2*(i+j+u+v) := by
  unfold bandExp
  omega

def bandCost (K q : ℝ) (i j n u v r : ℕ) :=
  (((i:ℕ):ℝ)+1)*K^5*((n:ℝ)+1) * (q^(i+j+u+v)*Real.sqrt (q^r))

lemma cost_le {q K : ℝ} (hq : 1 ≤ q) (hk : 0 ≤ K) (ht : t ≤ n)
    (h : 2*m+3*t+η ≤ 2*(a₀+b₀)+2*(i+j+u+v)) (r : ℕ) :
    ((i:ℝ)+1)*q^m*weilBox K q t r*Real.sqrt (q^η) ≤
      q^(a₀+b₀)*bandCost K q i j n u v r := by
  have h1 := band_power hq h r
  have h2 : ((i:ℝ)+1)*K^5*((t:ℝ)+1) ≤ ((i:ℝ)+1)*K^5*((n:ℝ)+1) :=
    mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr ht) 1) (by positivity)
  unfold weilBox bandCost
  convert mul_le_mul h2 h1 (by positivity) (by positivity) using 1 <;> ring

lemma osc_bound (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) (ht : lossAt F N K)
    (he : Q.Regular G R N) (hn : n ≤ N) (hb : Q.Deficit i j d u v)
    (ha : n ≤ i+u) (hb' : n ≤ j+v)
    (hi : η ≤ 2*i) (hj : η ≤ 2*j) (hd : d+2+η ≤ Q.S.natDegree+i+j)
    (ht' : t ≤ n) :
    |Q.osc G i j d t| * Real.sqrt ((Fintype.card F:ℝ)^η) ≤
      bandCost K (Fintype.card F) i j n u v R.natDegree := by
  have hs : Q.S ≠ 0 := fun h => he.full (by simp [support,h])
  have hq : 1 ≤ (Fintype.card F:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hp := Q.partial_bound ho hψ ht he (ht'.trans hn)
    (by omega : t-u ≤ i) (by omega : t-v ≤ j)
    (Nat.sub_le ..) (Nat.sub_le ..) (Q.deficit_stable hb (by omega))
  have h1 := hp.trans (mul_le_mul_of_nonneg_right (Q.band_exp hs i j d t)
    (by unfold weilBox;positivity))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card F:ℝ)^((t-u)+(t-v)))
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans
    (cost_le hq (by positivity) ht' (band_arith hi hj hd u v t) _)

lemma high_bound (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) (ht : lossAt F N K)
    (he : Q.Regular G R N) (hn : n ≤ N) (hb : Q.Deficit i j d u v)
    (ha : n ≤ i+u) (hb' : n ≤ j+v)
    (hi : η ≤ 2*i) (hj : η ≤ 2*j) (hd : d+2+η ≤ Q.S.natDegree+i+j) :
    |Q.high G i j d n| * Real.sqrt ((Fintype.card F:ℝ)^η) ≤
      ((n:ℝ)+1)*bandCost K (Fintype.card F) i j n u v R.natDegree := by
  rw [high]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (Real.sqrt_nonneg _))
  rw [sum_mul]
  exact (sum_le_card_nsmul _ _ _ fun t h =>
    Q.osc_bound ho hψ ht he hn hb ha hb' hi hj hd (Nat.le_of_lt_succ (mem_range.mp h))).trans_eq
    (by simp)

end Quad
end DswBreach.Switch
end
end
