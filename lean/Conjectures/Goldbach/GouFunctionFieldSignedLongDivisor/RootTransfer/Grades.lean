import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.Displacements

/-!
# Parameter estimates uniform over displacement coefficients

The height cost is paid only on the parameters. The bound at weight
zero specialises to an ordinary integral estimate on every closed unit
polydisc.
-/

noncomputable section
open scoped Classical BigOperators Topology
open Dwork TgfqtShortProof Finset MvPolynomial LongDivisor

namespace LongDivisor.EnvelopeTheta

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] {θ u v : ℝ}
    {F H : (J → ℂ_[p]) → ℂ_[p]}

theorem weaken (h : EnvelopeTheta θ F u) (hu : v ≤ u) : EnvelopeTheta θ F v := by
  obtain ⟨B,hB,hb⟩ := h
  exact ⟨B,hB,fun i hi => (hb i hi).mono (add_le_add_left hu _)⟩

theorem add (h : EnvelopeTheta θ F u) (g : EnvelopeTheta θ H u) :
    EnvelopeTheta θ (fun z => F z + H z) u := by
  let f := fun b : Bool => if b then F else H
  have hh (b) (_ : b ∈ univ) : EnvelopeTheta θ (f b) u := by
    cases b <;> first | exact g | exact h
  exact (sum univ f hh).congr (by intro z; simp [f])

theorem variable_cost {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (s : Option J) (hθ : 0 ≤ θ) :
    EnvelopeTheta θ (fun z => c * parEval s z) (-(θ / ((p:ℝ)-1))) := by
  have h := orderBound.at_zero hc
  cases s with
  | none =>
    simp only [parEval,mul_one]
    exact const (h.mono (neg_nonpos.mpr (div_nonneg hθ (sub_nonneg.mpr (prime_real_lower p).le))))
  | some j =>
    let w : TgfqtShortProof.Lattice J := fun i => if j = i then 1 else 0
    have he : -(θ / ((p:ℝ)-1)) + costTheta θ p w = 0 := by
      have hw : height w = 1 := by simp [w,height]
      rw [costTheta,hw,Nat.cast_one,mul_one,neg_add_cancel]
    have ha := h.mono he.le
    refine (single (θ:=θ) (w:=w) ha).congr fun z => ?_
    simp [w,monValue,parEval,mul_comm]

theorem specialize_zero (h : EnvelopeTheta 0 F u) {z : J → ℂ_[p]} (hz : ∀ j, ‖z j‖ ≤ 1) :
    orderBound (F z) u := by
  obtain ⟨B,hB,hb⟩ := h
  rw [hB,Batch.value]
  refine orderBound.sum fun i hi => ?_
  have hi' := hb i hi
  simp only [costTheta,zero_mul,zero_div,add_zero] at hi'
  have hm : orderBound (monValue (B.v i) z) 0 := by
    rw [RootTransfer.at_zero_iff,monValue,norm_prod]
    apply Finset.prod_le_one₀ (fun j _ => norm_nonneg _)
    intro j _
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz j)
  exact (hm.mul hi').mono (by simp)

end LongDivisor.EnvelopeTheta

namespace RootTransfer

variable {p n : ℕ} [Fact p.Prime] {J I : Type} [Fintype J] {θ u v : ℝ}

def gradeBound (θ : ℝ) (P : Sheet J p n) (u : ℝ) :=
  ∀ d : Idx (Fin n), EnvelopeTheta θ (fun z => (P z).coeff d) u

namespace gradeBound

variable {P Q : Sheet J p n}

theorem weaken (h : gradeBound θ P u) (hu : v ≤ u) : gradeBound θ P v :=
  fun d => (h d).weaken hu

theorem specialize (h : gradeBound 0 P u) {z : J → ℂ_[p]} (hz : ∀ j, ‖z j‖ ≤ 1) :
    level (P z) u := fun d => (h d).specialize_zero hz

theorem fixed {A : Pol (Fin n) p} (h : level A u) : gradeBound θ (fun _ : J → ℂ_[p] => A) u :=
  fun d => EnvelopeTheta.const (h d)

theorem scalar {a : ℂ_[p]} (h : orderBound a u) : gradeBound θ (ground J n a) u :=
  fixed (level.const h)

theorem zero (θ u : ℝ) : gradeBound θ (0:Sheet J p n) u := fixed (level.zero u)

theorem one (θ : ℝ) : gradeBound θ (1:Sheet J p n) 0 := fixed level.one

theorem param {F : (J → ℂ_[p]) → ℂ_[p]} (h : EnvelopeTheta θ F u) :
    gradeBound θ (fun z => (C (F z) : Pol (Fin n) p)) u := by
  intro d
  simp only [coeff_C]
  by_cases hd : 0 = d
  · simpa only [ite_eq_left hd] using h
  · simp only [ite_eq_right hd]
    exact EnvelopeTheta.zero _ _

theorem add (h : gradeBound θ P u) (g : gradeBound θ Q u) : gradeBound θ (P+Q) u :=
  fun d => (h d).add (g d)

theorem mul (h : gradeBound θ P u) (g : gradeBound θ Q v) : gradeBound θ (P*Q) (u+v) := by
  intro d
  let f := fun (x : Idx (Fin n) × Idx (Fin n)) (z : J → ℂ_[p]) =>
    (P z).coeff x.1 * (Q z).coeff x.2
  have he (x) (_ : x ∈ HasAntidiagonal.antidiagonal d) : EnvelopeTheta θ (f x) (u+v) :=
    (h x.1).mul (g x.2)
  refine (EnvelopeTheta.sum _ f he).congr fun z => ?_
  rw [Pi.mul_apply,coeff_mul]

theorem pow (h : gradeBound θ P u) (k : ℕ) : gradeBound θ (P^k) (k*u) := by
  induction k with
  | zero => simpa using (one (p:=p) (n:=n) (J:=J) θ)
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem prod {f : I → Sheet J p n} {w : I → ℝ} {s : Finset I}
    (h : ∀ i ∈ s, gradeBound θ (f i) (w i)) :
    gradeBound θ (∏ i ∈ s, f i) (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (p:=p) (n:=n) (J:=J) θ)
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem sum {f : I → Sheet J p n} {s : Finset I}
    (h : ∀ i ∈ s, gradeBound θ (f i) u) : gradeBound θ (∑ i ∈ s, f i) u := by
  intro d
  simp only [Finset.sum_apply,coeff_sum]
  exact EnvelopeTheta.sum _ (fun i z => (f i z).coeff d) (fun i hi => h i hi _)

theorem same_prod {f : I → Sheet J p n} {s : Finset I}
    (h : ∀ i ∈ s, gradeBound θ (f i) u) : gradeBound θ (∏ i ∈ s, f i) (s.card*u) := by
  simpa only [sum_const,nsmul_eq_mul] using (prod (w:=fun _ => u) h)

theorem mon {H : Fin n → Sheet J p n} (h : ∀ i, gradeBound θ (H i) u) (d : Idx (Fin n)) :
    gradeBound θ (mono H d) (d.degree * u) := by
  rw [mono,Finsupp.degree_apply,Nat.cast_sum,Finset.sum_mul]
  exact prod fun i _ => (h i).pow _

theorem isCoeff {F : Fin n → Sheet J p n} (hf : ∀ i, gradeBound θ (F i) u) (hu : u ≤ 0)
    (i : ℕ) : gradeBound θ (fullCoeff F i) u := by
  unfold fullCoeff
  split
  · exact hf _
  · split
    · exact (one θ).weaken hu
    · exact zero _ _

theorem prime : gradeBound θ (p:Sheet J p n) 1 := by
  rw [← map_natCast (ground J n) p]
  exact scalar prime_order

end gradeBound

variable {d k : ℕ} (D : Data p) (A : Family p d J n)

def toll (p : ℕ) (θ : ℝ) := -(θ / ((p:ℝ)-1))

theorem toll_nonpos (p : ℕ) [Fact p.Prime] (hθ : 0 ≤ θ) : toll p θ ≤ 0 :=
  neg_nonpos.mpr (div_nonneg hθ (sub_nonneg.mpr (prime_real_lower p).le))

def inputTerm (D : Data p) (A : Family p d J n) (b : ZMod d) (i : Fin n) :
    Option ↥(group A i) → Sheet J p n
  | none => fun _ => C D.π * X i
  | some k => fun z => C (constant A b k.val * parEval (A.par k.val) z)

omit [Fintype J] in
theorem input_as_sum (b : ZMod d) (i : Fin n) :
    input D A b i = ∑ k, inputTerm D A b i k := by
  rw [Fintype.sum_option]
  funext z
  rw [input,Pi.add_apply,Finset.sum_apply,inputTerm,affine,map_sum,add_comm]
  rw [← sum_coe_sort]
  rfl

theorem inputTerm_grade (hθ : 0 ≤ θ) (b : ZMod d) (i : Fin n) (k : Option ↥(group A i)) :
    gradeBound θ (inputTerm D A b i k) (toll p θ) := by
  cases k with
  | none =>
    rw [inputTerm]
    exact gradeBound.fixed (((level.const D.scale).mul (level.var i)).weaken
      ((toll_nonpos p hθ).trans (by norm_num)))
  | some k =>
    rw [inputTerm]
    exact gradeBound.param (EnvelopeTheta.variable_cost (constant_small A b k.val) _ hθ)

theorem input_grade (hθ : 0 ≤ θ) (b : ZMod d) (i : Fin n) :
    gradeBound θ (input D A b i) (toll p θ) := by
  rw [input_as_sum]
  exact gradeBound.sum fun k _ => inputTerm_grade D A hθ b i k

omit [Fintype J] in
theorem next_as_sum [NeZero d] (b : ZMod d) (i : Fin n) :
    ∑ k, (inputTerm D A b i k)^p =
      (inputTerm D A b i none)^p + baseNext A b i := by
  rw [Fintype.sum_option]
  congr 1
  funext z
  rw [Finset.sum_apply,baseNext,affine,map_sum]
  conv_rhs => rw [← sum_coe_sort]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.pow_apply,inputTerm,constant_next,← map_pow,mul_pow]
  cases A.par j.val <;> simp [parEval]

end RootTransfer
