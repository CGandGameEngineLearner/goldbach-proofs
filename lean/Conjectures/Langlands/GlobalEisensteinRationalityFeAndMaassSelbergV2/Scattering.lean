import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Majorant
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Div
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Int.LeastGreatest

/- The algebra of Laurent series and the Iwasawa argument are adapted
from the local p1Y round 92. The final reduction now discharges the
summability hypothesis by the rational matrix estimate. -/

namespace GlobalEis
open Finset
open scoped Classical
noncomputable section

/-- Coefficients of the series grouped by the integer height of the coset. -/
def shell {I : Type} (height : I → ℤ) (a : I → ℂ) (n : ℤ) : ℂ :=
  ∑' i : height ⁻¹' {n}, a i.val

lemma by_height {I : Type} {height : I → ℤ} {a : I → ℂ} {t z : ℂ}
    (hs : HasSum (fun i => a i * t ^ height i) z) :
    HasSum (fun n : ℤ => shell height a n * t ^ n) z := by
  have h := hs.tsum_fiberwise height
  apply h.congr_fun
  intro n
  dsimp only [shell]
  rw [← tsum_mul_right]
  exact tsum_congr fun i => congrArg (fun d : ℤ => a i.val * t ^ d)
    (show height i.val = n from i.property).symm

/-- Coefficients after multiplication by the proposed common denominator. -/
def convolve (Q : Polynomial ℂ) (b : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ j ∈ Q.support, Q.coeff j * b (n - (j : ℤ))

lemma times_denominator (Q : Polynomial ℂ) {b : ℤ → ℂ} {t z : ℂ} (ht : t ≠ 0)
    (hs : HasSum (fun n : ℤ => b n * t ^ n) z) :
    HasSum (fun n : ℤ => convolve Q b n * t ^ n) (Q.eval t * z) := by
  have shift (j : ℕ) :
      HasSum (fun n : ℤ => Q.coeff j * b (n - j) * t ^ n) (Q.coeff j * t ^ j * z) := by
    have h := ((Equiv.subRight (j : ℤ)).hasSum_iff.mpr hs).mul_left (Q.coeff j * t ^ j)
    apply h.congr_fun
    intro n
    simp only [Function.comp_apply, Equiv.subRight_apply]
    rw [zpow_sub₀ ht,zpow_natCast]
    have hne := pow_ne_zero j ht
    field_simp
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  simp only [convolve, Finset.sum_mul]
  exact hasSum_sum (fun j _ => shift j)

/-- An integer shift clears every negative degree in a finite support.
No restriction on the sign of the smallest height is needed. -/
lemma laurent_of_finite (c : ℤ → ℂ) (hfin : (Function.support c).Finite) :
    ∃ (k : ℤ) (P : Polynomial ℂ), ∀ t : ℂ, t ≠ 0 →
      (∑' n : ℤ, c n * t ^ n) = t ^ k * P.eval t := by
  let S := hfin.toFinset
  obtain ⟨k,hk⟩ := S.bddBelow
  let P : Polynomial ℂ := ∑ n ∈ S, Polynomial.monomial (n-k).toNat (c n)
  refine ⟨k,P,?_⟩
  intro t ht
  have off (n : ℤ) (hn : n ∉ S) : c n * t ^ n = 0 := by
    have e : c n = 0 := by
      by_contra h
      exact hn (hfin.mem_toFinset.mpr h)
    rw [e,zero_mul]
  rw [tsum_eq_sum off]
  unfold P
  rw [Polynomial.eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Polynomial.eval_monomial,← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (hk hn)),
    zpow_sub₀ ht]
  have hne := zpow_ne_zero k ht
  field_simp

/-- A finite recurrence defect gives a single Laurent numerator on the
entire convergence domain. The denominator can be shared across sections. -/
theorem rational_of_recurrence {I : Type} (height : I → ℤ) (a : I → ℂ)
    (Q : Polynomial ℂ) (finite : (Function.support (convolve Q (shell height a))).Finite) :
    ∃ (k : ℤ) (P : Polynomial ℂ), ∀ t : ℂ, t ≠ 0 → Q.eval t ≠ 0 →
      Summable (fun i => a i * t ^ height i) →
      (∑' i, a i * t ^ height i) = t ^ k * (P.eval t / Q.eval t) := by
  obtain ⟨k,P,h⟩ := laurent_of_finite _ finite
  refine ⟨k,P,?_⟩
  intro t ht hq hs
  have e := (times_denominator Q ht (by_height hs.hasSum)).tsum_eq
  rw [h t ht] at e
  rw [← mul_div_assoc,eq_div_iff hq,mul_comm]
  exact e.symm

end
end GlobalEis

namespace GlobalEis
open Polynomial Finset
open scoped Classical
noncomputable section

/-- Laurent numerators over one fixed denominator. Values at its roots are arbitrary. -/
def Rep (T : ℂ → ℂ) (Q : Polynomial ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ (k : ℤ) (P : Polynomial ℂ), ∀ s, Q.eval (T s) ≠ 0 →
    f s = T s ^ k * (P.eval (T s) / Q.eval (T s))

variable {T : ℂ → ℂ} {Q : Polynomial ℂ} {u v : ℂ → ℂ}

lemma Rep.const (c : ℂ) : Rep T Q (fun _ => c) := by
  refine ⟨0, C c * Q, ?_⟩
  intro s hs
  rw [zpow_zero, one_mul, eval_mul, eval_C, mul_div_cancel_right₀ _ hs]

lemma Rep.scale (hu : Rep T Q u) (c : ℂ) : Rep T Q (fun s => c * u s) := by
  obtain ⟨k,P,h⟩ := hu
  refine ⟨k, C c * P, ?_⟩
  intro s hs
  dsimp only
  rw [h s hs,eval_mul,eval_C,mul_div_assoc,mul_left_comm]

lemma Rep.shift (hu : Rep T Q u) (ht : ∀ s, T s ≠ 0) (e : ℤ) :
    Rep T Q (fun s => T s ^ e * u s) := by
  obtain ⟨k,P,h⟩ := hu
  exact ⟨e+k,P,fun s hs => by dsimp only; rw [h s hs,zpow_add₀ (ht s),mul_assoc]⟩

lemma Rep.add (hu : Rep T Q u) (hv : Rep T Q v) (ht : ∀ s, T s ≠ 0) :
    Rep T Q (fun s => u s + v s) := by
  obtain ⟨i,P,h⟩ := hu
  obtain ⟨j,R,h'⟩ := hv
  let k := min i j
  have clear (n : ℤ) (hn : k ≤ n) (s : ℂ) :
      T s ^ k * T s ^ (n-k).toNat = T s ^ n := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hn),
      ← zpow_add₀ (ht s),add_sub_cancel]
  refine ⟨k, X ^ (i-k).toNat * P + X ^ (j-k).toNat * R,?_⟩
  intro s hs
  dsimp only
  rw [h s hs,h' s hs,eval_add,eval_mul,eval_mul,eval_pow,eval_pow,eval_X, add_div,
    mul_add,mul_div_assoc,mul_div_assoc,← mul_assoc,clear i (min_le_left _ _),
    ← mul_assoc (T s ^ k),clear j (min_le_right _ _)]

lemma Rep.sub (hu : Rep T Q u) (hv : Rep T Q v) (ht : ∀ s, T s ≠ 0) :
    Rep T Q (fun s => u s - v s) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hu.add (hv.scale (-1)) ht

lemma Rep.sum {J : Type} (S : Finset J) {F : J → ℂ → ℂ} (h : ∀ j, Rep T Q (F j))
    (ht : ∀ s, T s ≠ 0) : Rep T Q (fun s => ∑ j ∈ S, F j s) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Rep.const (T := T) (Q := Q) 0)
  | @insert j S hj ih =>
    simp only [sum_insert hj]
    exact (h j).add ih ht

def mean {J : Type} (v : J → ℂ) : ℂ := (Nat.card J : ℂ)⁻¹ * ∑' j, v j

lemma mean_eq {J : Type} (v : J → ℂ) (S : Finset J) (h : ∀ j, j ∈ S) :
    mean v = (S.card : ℂ)⁻¹ * ∑ j ∈ S, v j := by
  let : Fintype J := ⟨S,h⟩
  rw [mean,Nat.card_eq_fintype_card,tsum_fintype]
  rfl

lemma Rep.mean {J : Type} {F : J → ℂ → ℂ} (h : ∀ j, Rep T Q (F j))
    (ht : ∀ s, T s ≠ 0) : Rep T Q (fun s => GlobalEis.mean (fun j => F j s)) := by
  cases finite_or_infinite J with
  | inl hfin =>
    let := Fintype.ofFinite J
    simp only [GlobalEis.mean,tsum_fintype]
    exact (Rep.sum univ h ht).scale _
  | inr hinf =>
    simp only [GlobalEis.mean,Nat.card_eq_zero_of_infinite,Nat.cast_zero,inv_zero,zero_mul]
    exact Rep.const 0

end
end GlobalEis

namespace GlobalEis
open scoped Classical
noncomputable section

variable {I G : Type}
abbrev Family (G : Type) := (G → ℂ) → ℂ → G → ℂ
variable (T : ℂ → ℂ) (Q : Polynomial ℂ) (h : G → ℤ) (lift : I → G → G)
  (tw : Family G)

/-- The height recurrence is stated in terms of the original untwisted coefficients. -/
def defect (f : G → ℂ) (g : G) : ℤ → ℂ :=
  convolve Q (shell (fun i => h (lift i g)) (fun i => tw f 0 (lift i g)))

/-- Use the actual series at exceptional parameters, including removable poles. -/
def continued : Family G := fun f s g =>
  if Q.eval (T s) = 0 then ∑' i, tw f s (lift i g)
  else (∑' n : ℤ, defect Q h lift tw f g n * T s ^ n) / Q.eval (T s)

theorem continued_on_domain (ht : ∀ s, T s ≠ 0)
    (htw : ∀ f s g, tw f s g = tw f 0 g * T s ^ h g)
    (f : G → ℂ) (s : ℂ) (g : G) (hs : Summable (fun i => tw f s (lift i g))) :
    continued T Q h lift tw f s g = ∑' i, tw f s (lift i g) := by
  unfold continued
  split
  · rfl
  next hq =>
    have H : HasSum (fun i => tw f 0 (lift i g) * T s ^ h (lift i g))
        (∑' i, tw f s (lift i g)) := hs.hasSum.congr_fun fun i => (htw f s (lift i g)).symm
    have B := by_height (height := fun i => h (lift i g))
      (a := fun i => tw f 0 (lift i g)) (t := T s) H
    unfold defect
    rw [(times_denominator Q (ht s) B).tsum_eq, mul_div_cancel_left₀ _ hq]

theorem continued_rep (ht : ∀ s, T s ≠ 0) (f : G → ℂ) (g : G)
    (hf : (Function.support (defect Q h lift tw f g)).Finite) :
    Rep T Q (fun s => continued T Q h lift tw f s g) := by
  obtain ⟨k,P,hP⟩ := laurent_of_finite _ hf
  refine ⟨k,P,?_⟩
  intro s hs
  dsimp only
  rw [continued,if_neg hs,hP _ (ht s),mul_div_assoc]

variable {J : G → Type} (move : ∀ g, J g → G)
  (w : G → ℂ) (E : Family G)

/-- Recover the intertwining operator from the constant term of E. -/
def recover : Family G := fun f s g =>
  (w g)⁻¹ * (T s ^ h g * (mean (fun j => E f s (move g j)) - T s ^ h g * (w g * f g)))

lemma recover_rep (ht : ∀ s, T s ≠ 0) (f : G → ℂ)
    (hE : ∀ g, Rep T Q (fun s => E f s g)) (g : G) :
    Rep T Q (fun s => recover T h move w E f s g) := by
  have A := Rep.mean (F := fun j s => E f s (move g j)) (fun j => hE _) ht
  have B := (Rep.const (Q := Q) (w g * f g)).shift ht (h g)
  exact ((A.sub B ht).shift ht (h g)).scale _

lemma recovered_term (ht : ∀ s, T s ≠ 0) (hi : ∀ s, T (-s) = (T s)⁻¹)
    (hw : ∀ g, w g ≠ 0) (hfactor : ∀ f s g, tw f s g = T s ^ h g * (w g * f g))
    (f : G → ℂ) (s : ℂ) (g : G) :
    mean (fun j => E f s (move g j)) = tw f s g + tw (recover T h move w E f s) (-s) g := by
  rw [hfactor,hfactor,hi,inv_zpow,recover, mul_inv_cancel_left₀ (hw g),
    inv_mul_cancel_left₀ (zpow_ne_zero (h g) (ht s)),add_sub_cancel]

/-- Only the functional equation for E is needed. Comparing its two constant
terms cancels the reflected twist and gives the involution for M. -/
theorem recovered_involution (ht : ∀ s, T s ≠ 0) (hi : ∀ s, T (-s) = (T s)⁻¹)
    (hw : ∀ g, w g ≠ 0) (hfactor : ∀ f s g, tw f s g = T s ^ h g * (w g * f g))
    (f : G → ℂ) (s : ℂ)
    (he : ∀ g, E (recover T h move w E f s) (-s) g = E f s g) (g : G) :
    recover T h move w E (recover T h move w E f s) (-s) g = f g := by
  have C := recovered_term T h tw move w E ht hi hw hfactor
  have c := C (recover T h move w E f s) (-s) g
  simp only [neg_neg,he] at c
  rw [C f s g,add_comm] at c
  have e := (add_left_cancel c).symm
  rw [hfactor,hfactor] at e
  exact mul_left_cancel₀ (hw g) (mul_left_cancel₀ (zpow_ne_zero _ (ht s)) e)

end
end GlobalEis

namespace GlobalEis

lemma power_split (q : ℕ) (hq : 0 < q) (n : ℤ) (s z : ℂ) :
    (((q : ℝ) ^ n : ℝ) : ℂ) ^ (s + z) =
      (((q : ℝ) ^ n : ℝ) : ℂ) ^ z * ((q : ℂ) ^ (-s)) ^ (-n) := by
  have hn : (((q : ℝ) ^ n : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_zpow,Complex.ofReal_natCast]
    exact zpow_ne_zero _ (by exact_mod_cast hq.ne')
  have e := Complex.cpow_mul_ofReal_nonneg (x := (q : ℝ)) (by positivity) (n : ℝ) s
  rw [Real.rpow_intCast,Complex.ofReal_intCast,Complex.ofReal_natCast,Complex.cpow_int_mul] at e
  rw [Complex.cpow_add s z hn, ← e, Complex.cpow_neg, zpow_neg, inv_zpow, inv_inv, mul_comm]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 8000 in
theorem height : (∀ (k : Type) [Field k] [Fintype k] (F : Type) [Field F]
  [Algebra (Polynomial k) F] [Algebra (RatFunc k) F] [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
  (Ainf : Subring F) [IsDedekindDomain Ainf] [IsFractionRing Ainf F],
  let _ : DecidableEq (RatFunc k) := Classical.decEq _
  (∀ x : F, x ∈ Ainf ↔ IsIntegral (RatFunc.inftyValuation k).valuationSubring x) →
∀ (m : ℕ), 1 ≤ m →
let q : ℕ := Fintype.card k
let Afin := FunctionField.ringOfIntegers k F
let FinP := IsDedekindDomain.HeightOneSpectrum Afin
let InfP := IsDedekindDomain.HeightOneSpectrum Ainf
let A := IsDedekindDomain.FiniteAdeleRing Afin F × (∀ w : InfP, w.adicCompletion F)
let O_A : Subring A :=
  { carrier := { a : A | (∀ v : FinP, a.1 v ∈ v.adicCompletionIntegers F) ∧ (∀ w : InfP, a.2 w ∈ w.adicCompletionIntegers F) }
    mul_mem' := fun ha hb => ⟨fun v => Subring.mul_mem _ (ha.1 v) (hb.1 v), fun w => Subring.mul_mem _ (ha.2 w) (hb.2 w)⟩
    one_mem' := ⟨fun v => Subring.one_mem _, fun w => Subring.one_mem _⟩, add_mem' := fun ha hb => ⟨fun v => Subring.add_mem _ (ha.1 v) (hb.1 v), fun w => Subring.add_mem _ (ha.2 w) (hb.2 w)⟩
    zero_mem' := ⟨fun v => Subring.zero_mem _, fun w => Subring.zero_mem _⟩
    neg_mem' := fun ha => ⟨fun v => Subring.neg_mem _ (ha.1 v), fun w => Subring.neg_mem _ (ha.2 w)⟩ }
let G := Matrix.GeneralLinearGroup (Fin (m + m)) A
let K0 : Subgroup G := (Matrix.GeneralLinearGroup.map O_A.subtype).range
let diagEmb : F →+* A := RingHom.prod (IsDedekindDomain.FiniteAdeleRing.algebraMap Afin F) (RingHom.pi (fun w : InfP => (algebraMap F (w.adicCompletion F))))
let G_F : Subgroup G := (Matrix.GeneralLinearGroup.map diagEmb).range
let P : Subgroup G := Subgroup.closure { g : G | ∀ i j : Fin (m + m), m ≤ i.1 → j.1 < m → g.val i j = 0 }
let N : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin (m + m), u.val i i = 1) ∧ (∀ i j : Fin (m + m), i ≠ j → ¬ (i.1 < m ∧ m ≤ j.1) → u.val i j = 0) }
let M : Subgroup G := Subgroup.closure { g : G | (∀ i j : Fin (m + m), (i.1 < m ∧ m ≤ j.1) ∨ (m ≤ i.1 ∧ j.1 < m) → g.val i j = 0) }
let P_F : Subgroup G := P ⊓ G_F
let M_F : Subgroup G := M ⊓ G_F
let N_F : Subgroup N := G_F.comap N.subtype
let resDegFin : FinP → ℕ := fun v => Nat.log q (Nat.card (Afin ⧸ v.asIdeal))
let resDegInf : InfP → ℕ := fun w => Nat.log q (Nat.card (Ainf ⧸ w.asIdeal))
let evalFin : ∀ v : FinP, A →+* v.adicCompletion F := fun v =>
  { toFun := fun a => a.1 v
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
let evalInf : ∀ w : InfP, A →+* w.adicCompletion F := fun w =>
  { toFun := fun a => a.2 w
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
let adelicNorm : Aˣ → ℝ := fun a =>
  let eFin : FinP → ℤ := fun v =>
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr (Units.map (evalFin v).toMonoidHom a).ne_zero))
  let eInf : InfP → ℤ := fun w =>
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr (Units.map (evalInf w).toMonoidHom a).ne_zero))
  (q : ℝ) ^ ((∑' v : FinP, (resDegFin v : ℤ) * eFin v) + (∑' w : InfP, (resDegInf w : ℤ) * eInf w))
let blkNorm : M → ℝ := fun x =>
  let d1 : A := Matrix.det (Matrix.of fun i j : Fin m => x.1.val ⟨i.1, Nat.lt_add_right m i.2⟩ ⟨j.1, Nat.lt_add_right m j.2⟩)
  let d2 : A := Matrix.det (Matrix.of fun i j : Fin m => x.1.val ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩ ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩)
  @dite ℝ (IsUnit d1 ∧ IsUnit d2) (Classical.propDecidable _) (fun h => adelicNorm h.1.unit / adelicNorm h.2.unit) (fun _ => (1 : ℝ))
let blkDiag : Aˣ → Aˣ → G := fun z₁ z₂ =>
  Units.mk
    (Matrix.diagonal (fun i : Fin (m + m) => if i.1 < m then (z₁ : A) else (z₂ : A)))
    (Matrix.diagonal (fun i : Fin (m + m) => if i.1 < m then z₁.inv else z₂.inv))
    (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases h : i.1 < m
      · simp only [h, ite_true, z₁.val_inv]
      · simp only [h, ite_false, z₂.val_inv])
    (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases h : i.1 < m
      · simp only [h, ite_true, z₁.inv_val]
      · simp only [h, ite_false, z₂.inv_val])
∀ (K : Subgroup G), K ≤ K0 → (K.subgroupOf K0).FiniteIndex →
∀ (ω₁ ω₂ : Aˣ →* ℂˣ), (∀ a : Aˣ, ‖(ω₁ a : ℂ)‖ = 1) → (∀ a : Aˣ, ‖(ω₂ a : ℂ)‖ = 1) →
let isCuspSec : (Aˣ →* ℂˣ) → (Aˣ →* ℂˣ) → (G → ℂ) → Prop := fun ψ₁ ψ₂ f =>
  (∀ γ ∈ M_F, ∀ g : G, f (γ * g) = f g) ∧
  (∀ u ∈ N, ∀ g : G, f (u * g) = f g) ∧
  (∀ h ∈ K, ∀ g : G, f (g * h) = f g) ∧
  (∀ z₁ z₂ : Aˣ, ∀ g : G, f (blkDiag z₁ z₂ * g) = (ψ₁ z₁ : ℂ) * (ψ₂ z₂ : ℂ) * f g) ∧
  (∀ (r : ℕ) (side : Bool), 1 ≤ r → r < m →
    let shift : ℕ := if side then m else 0
    let Nr : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin (m + m), u.val i i = 1) ∧
      (∀ i j : Fin (m + m), i ≠ j → ¬ (shift ≤ i.1 ∧ i.1 < shift + r ∧ shift + r ≤ j.1 ∧ j.1 < shift + m) → u.val i j = 0) }
    let NrF : Subgroup Nr := G_F.comap Nr.subtype
    ∀ g : G,
      let Hg : Subgroup Nr := NrF ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap Nr.subtype)
      ∀ S : Finset (Nr ⧸ Hg), (∀ x : Nr ⧸ Hg, x ∈ S) → Finset.sum S (fun x => f ((Quotient.out x).1 * g)) = 0)
let twist : (G → ℂ) → ℂ → G → ℂ := fun f s g =>
  @dite ℂ (∃ (x : M) (u : N) (k₁ : K0), g = x.1 * u.1 * k₁.1) (Classical.propDecidable _)
    (fun h => ((blkNorm (Classical.choose h) : ℂ) ^ (s + ((m : ℂ) / 2))) * f g)
    (fun _ => 0)
∃ h : G → ℤ, ∀ (f : G → ℂ) (s : ℂ) (g : G),
    twist f s g = twist f 0 g * ((q : ℂ) ^ (-s)) ^ (h g)) := by
  classical
  intro k _ _ F _ _ _ _ _ _ Ainf _ _ dec hs m hm q Afin FinP InfP A O G K0
    diagEmb G_F P N M P_F M_F N_F resDegFin resDegInf evalFin evalInf adelicNorm
    blkNorm blkDiag K hk hidx ω₁ ω₂ hω₁ hω₂ isCuspSec twist
  have hq : 0 < q := Fintype.card_pos
  have hp : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have norm_power (a : Aˣ) : ∃ n : ℤ, adelicNorm a = (q : ℝ) ^ n := by
    exact ⟨_,rfl⟩
  have block_power (x : M) : ∃ n : ℤ, blkNorm x = (q : ℝ) ^ n := by
    dsimp only [blkNorm]
    split
    next h =>
      obtain ⟨i,hi⟩ := norm_power h.1.unit
      obtain ⟨j,hj⟩ := norm_power h.2.unit
      exact ⟨i-j,by rw [hi,hj,zpow_sub₀ hp]⟩
    next => exact ⟨0,(zpow_zero _).symm⟩
  have exists_height (g : G) : ∃ r : ℤ, ∀ (f : G → ℂ) (s : ℂ),
      twist f s g = twist f 0 g * ((q : ℂ) ^ (-s)) ^ r := by
    by_cases hg : ∃ (x : M) (u : N) (k₁ : K0), g = x.1 * u.1 * k₁.1
    · obtain ⟨n,hn⟩ := block_power (Classical.choose hg)
      refine ⟨-n,?_⟩
      intro f s
      dsimp only [twist]
      rw [dite_eq_left hg,dite_eq_left hg,hn,zero_add,power_split q hq]
      exact mul_right_comm _ _ _
    · refine ⟨0,?_⟩
      intro f s
      dsimp only [twist]
      rw [dite_eq_right hg,dite_eq_right hg,zero_mul]
  choose h H using exists_height
  exact ⟨h,fun f s g => H g f s⟩

end GlobalEis

namespace GlobalEis.LocalFlag
noncomputable section
open Finset
open Matrix
open scoped Matrix
open IsDedekindDomain HeightOneSpectrum WithZero

/- The lattice elimination below is excerpted from the verified Goldbach
Conjectures.Langlands.GlnSatakeMacdonaldCasselmanShalika.Foundation,
Iwasawa decomposition by lattice elimination. Only the triangular
matrix is needed, so we stop before introducing the torus. -/
variable {F : Type*} [Field F] {n : ℕ} {O : Subring F} {π : F}
abbrev Mat (n : ℕ) (F : Type*) := Matrix (Fin n) (Fin n) F
abbrev GroupOf (n : ℕ) (F : Type*) [Field F] := GeneralLinearGroup (Fin n) F

theorem zpow_mem {π : F} {O : Subring F} (hO : π ∈ O) {k : ℤ} (hk : 0 ≤ k) :
    π ^ k ∈ O := by
  rw [← Int.toNat_of_nonneg hk, zpow_natCast]
  exact O.pow_mem hO _

def lattice (O : Subring F) (g : GroupOf n F) (x : Fin n → F) : Prop :=
  ∀ i, (g.inv *ᵥ x) i ∈ O

theorem lattice_mul (g : GroupOf n F) (x : Fin n → F) :
    lattice O g (g.val *ᵥ x) ↔ ∀ i, x i ∈ O := by
  simp [lattice, mulVec_mulVec]

theorem lattice_sub {g : GroupOf n F} {x y : Fin n → F}
    (hx : lattice O g x) (hy : lattice O g y) : lattice O g (x - y) := by
  intro i
  rw [mulVec_sub, Pi.sub_apply]
  exact O.sub_mem (hx i) (hy i)

theorem lattice_smul {g : GroupOf n F} {x : Fin n → F}
    {a : F} (ha : a ∈ O) (hx : lattice O g x) : lattice O g (a • x) := by
  intro i
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact O.mul_mem ha (hx i)

theorem lattice_column (g : GroupOf n F) (i : Fin n) :
    lattice O g (g.val.col i) := by
  rw [← mulVec_single_one, lattice_mul]
  intro k
  rw [Pi.single_apply]
  split <;> simp

def discrete (O : Subring F) (π : F) : Prop :=
  ∀ x : F, x ≠ 0 → ∃ (k : ℤ) (a : F), x = a * π ^ k ∧ a ∈ O ∧ a⁻¹ ∈ O

theorem clear_denominators {ι : Type*} [Finite ι] (hπ : π ≠ 0) (hO : π ∈ O)
    (hd : discrete O π) (f : ι → F) : ∃ d : ℤ, ∀ i, π ^ d * f i ∈ O := by
  have aux (i : ι) : ∃ k : ℤ, π ^ k * f i ∈ O := by
    by_cases hi : f i = 0
    · exact ⟨0, by simp [hi]⟩
    obtain ⟨k,a,he,ha,_⟩ := hd _ hi
    exact ⟨-k, by rw [he, mul_left_comm, ← zpow_add₀ hπ, neg_add_cancel, zpow_zero, mul_one]; exact ha⟩
  choose k hk using aux
  obtain ⟨d, hd⟩ := Finite.bddAbove_range k
  refine ⟨d, fun i => ?_⟩
  have he := O.mul_mem (zpow_mem hO (sub_nonneg.mpr (hd (Set.mem_range_self i)))) (hk i)
  rwa [← mul_assoc, ← zpow_add₀ hπ, sub_add_cancel] at he

theorem nonnegative_power (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    {k : ℤ} (h : π ^ k ∈ O) : 0 ≤ k := by
  by_contra hneg
  have hc := O.mul_mem (zpow_mem hO (show 0 ≤ -1 - k by omega)) h
  rw [← zpow_add₀ hπ, sub_add_cancel, zpow_neg_one] at hc
  exact hn hc

def flag (O : Subring F) (g : GroupOf n F) (j : Fin n) (x : Fin n → F) : Prop :=
  lattice O g x ∧ ∀ i, j < i → x i = 0

theorem least_column (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    (hd : discrete O π) (g : GroupOf n F) (j : Fin n) :
    ∃ (m : ℤ) (x : Fin n → F), flag O g j x ∧ x j = π ^ m ∧
      ∀ y, flag O g j y → (π ^ m)⁻¹ * y j ∈ O := by
  let P (k : ℤ) := ∃ x, flag O g j x ∧ x j = π ^ k
  have hne : ∃ k, P k := by
    obtain ⟨d, h⟩ := clear_denominators hπ hO hd (fun i => g.inv i j)
    refine ⟨d, Pi.single j (π ^ d), ⟨?_, ?_⟩, by simp⟩
    · intro i
      change (∑ k, g.inv i k * (Pi.single j (π ^ d) : Fin n → F) k) ∈ O
      rw [sum_eq_single_of_mem j (mem_univ j)]
      · rw [Pi.single_eq_same, mul_comm]
        exact h i
      · intro k _ hk
        simp [hk]
    · intro i hi
      simp [hi.ne']
  have hb : ∃ b, ∀ k, P k → b ≤ k := by
    obtain ⟨d,h⟩ := clear_denominators hπ hO hd (fun i => g.val j i)
    refine ⟨-d, ?_⟩
    rintro k ⟨x, hx, he⟩
    have H : π ^ d * (g.val *ᵥ g.inv *ᵥ x) j ∈ O := by
      change π ^ d * (∑ i, g.val j i * (g.inv *ᵥ x) i) ∈ O
      rw [Finset.mul_sum]
      exact O.sum_mem fun i _ => by rw [← mul_assoc]; exact O.mul_mem (h i) (hx.1 i)
    rw [mulVec_mulVec, Units.val_inv, one_mulVec, he, ← zpow_add₀ hπ] at H
    have := nonnegative_power hπ hO hn H
    omega
  obtain ⟨m, ⟨x,hx,he⟩, hm⟩ := Int.exists_least_of_bdd hb hne
  refine ⟨m,x,hx,he,?_⟩
  intro y hy
  by_cases hz : y j = 0
  · simp [hz]
  obtain ⟨k,a,ha,hi,hu⟩ := hd _ hz
  have hane : a ≠ 0 := by intro h; exact hz (by simp [ha, h])
  have hmk : m ≤ k := by
    refine hm k ⟨a⁻¹ • y, ⟨lattice_smul hu hy.1, ?_⟩, ?_⟩
    · intro i hij
      simp [hy.2 i hij]
    · simp [ha, inv_mul_cancel_left₀ hane]
  rw [ha, mul_left_comm, ← zpow_neg, ← zpow_add₀ hπ]
  exact O.mul_mem hi (zpow_mem hO (by omega))

/-- A triangular collection of minimal columns spans integrally. -/
theorem span_columns (hπ : π ≠ 0) (g : GroupOf n F)
    (m : Fin n → ℤ) (A : Mat n F)
    (hA : ∀ j, flag O g j (A.col j)) (he : ∀ j, A j j = π ^ m j)
    (hmin : ∀ j y, flag O g j y → (π ^ m j)⁻¹ * y j ∈ O)
    (y : Fin n → F) (hy : lattice O g y) :
    ∃ x : Fin n → F, (∀ i, x i ∈ O) ∧ A *ᵥ x = y := by
  have aux (d : ℕ) (hd : d ≤ n) (v : Fin n → F) (hv : lattice O g v)
      (hvan : ∀ i : Fin n, d ≤ i.val → v i = 0) :
      ∃ x : Fin n → F, (∀ i, x i ∈ O) ∧ A *ᵥ x = v := by
    induction d generalizing v with
    | zero =>
      refine ⟨0, by simp, ?_⟩
      rw [mulVec_zero]
      exact funext fun i => (hvan i (Nat.zero_le _)).symm
    | succ d ih =>
      let j : Fin n := ⟨d, hd⟩
      let a := (π ^ m j)⁻¹ * v j
      have ha : a ∈ O := hmin j v ⟨hv, fun i hi => hvan i hi⟩
      have hz : ∀ i : Fin n, d ≤ i.val → (v - a • A.col j) i = 0 := by
        intro i hi
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, col_apply]
        by_cases h : i = j
        · subst i
          rw [he, show a = (π ^ m j)⁻¹ * v j from rfl, mul_right_comm, inv_mul_cancel₀ (zpow_ne_zero _ hπ),
            one_mul, sub_self]
        · have hij : j < i := by have : j.val = d := rfl; omega
          rw [hvan i hij, show A i j = 0 from (hA j).2 i hij, mul_zero, sub_self]
      obtain ⟨x,hx,heq⟩ := ih (by omega) (v - a • A.col j)
        (lattice_sub hv (lattice_smul ha (hA j).1)) hz
      refine ⟨x + a • Pi.single j 1, ?_, ?_⟩
      · intro i
        apply O.add_mem (hx i)
        by_cases h : i = j <;> simp [h, ha]
      · rw [mulVec_add, mulVec_smul, mulVec_single_one, heq, sub_add_cancel]
  exact aux n le_rfl y hy fun i hi => by omega

theorem triangular (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    (hd : discrete O π) (g : GroupOf n F) :
    ∃ k : GroupOf n F, (∀ i j, k.val i j ∈ O) ∧ (∀ i j, k.inv i j ∈ O) ∧
        (g * k⁻¹).val.IsUpperTriangular := by
  choose m x hx he hmin using least_column hπ hO hn hd g
  let A : Mat n F := Matrix.of fun i j => x j i
  have hspan := span_columns hπ g m A hx he hmin
  choose b hb hAb using fun j => hspan (g.val.col j) (lattice_column g j)
  let B : Mat n F := Matrix.of fun i j => b j i
  have hAB : A * B = g.val := Matrix.ext fun i j => congrFun (hAb j) i
  have hinv : (g.inv * A) * B = 1 := by
    rw [Matrix.mul_assoc, hAB, Units.inv_val]
  let k : GroupOf n F := ⟨B, g.inv * A, mul_eq_one_comm.mp hinv, hinv⟩
  have hgk : (g * k⁻¹).val = A := by
    change g.val * (g.inv * A) = A
    rw [← Matrix.mul_assoc, Units.val_inv, Matrix.one_mul]
  refine ⟨k,fun i j => hb j i,fun i j => (hx j).1 i,?_⟩
  rw [hgk]
  exact fun i j hij => (hx j).2 i hij

/- Specialize the valuation argument at every finite or infinite place. -/
theorem at_place {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] (p : HeightOneSpectrum R) (g : GroupOf n (p.adicCompletion F)) :
    ∃ k : GroupOf n (p.adicCompletion F), (∀ i j, k.val i j ∈ p.adicCompletionIntegers F) ∧
      (∀ i j, k.inv i j ∈ p.adicCompletionIntegers F) ∧ (g * k⁻¹).val.IsUpperTriangular := by
  obtain ⟨π,hπ⟩ := valuedAdicCompletion_surjective F p (exp (-1))
  have hn : π ≠ 0 := Valued.v.ne_zero_iff.mp (by rw [hπ]; exact exp_ne_zero)
  apply triangular (O := (p.adicCompletionIntegers F).toSubring) hn
  · change Valued.v π ≤ 1
    rw [hπ,exp_le_one_iff]
    decide
  · change ¬ Valued.v (π⁻¹) ≤ 1
    rw [map_inv₀,hπ,← exp_neg,exp_le_one_iff]
    decide
  · intro x hx
    let r := -(Valued.v x).log
    have hv : Valued.v (π ^ r) = Valued.v x := by
      rw [map_zpow₀,hπ,← exp_zsmul,smul_eq_mul,mul_neg_one,show -r = (Valued.v x).log from neg_neg _]
      exact exp_log (Valued.v.ne_zero_iff.mpr hx)
    have hh : Valued.v (x / π ^ r) = 1 := by
      rw [map_div₀,hv,div_self (Valued.v.ne_zero_iff.mpr hx)]
    refine ⟨r,x / π ^ r,(div_mul_cancel₀ _ (zpow_ne_zero _ hn)).symm,hh.le,?_⟩
    change Valued.v ((x / π ^ r)⁻¹) ≤ 1
    rw [map_inv₀,hh,inv_one]

end
end GlobalEis.LocalFlag

namespace GlobalEis
open Matrix
open scoped Matrix
noncomputable section

variable {R : Type} [CommRing R] {n : ℕ}
abbrev Sq (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def cut (b : Fin n → ℕ) (X : Sq n R) : Sq n R :=
  Matrix.of fun i j => if b i = b j then X i j else 0

lemma cut_tri (b : Fin n → ℕ) (X : Sq n R) : (cut b X).BlockTriangular b := by
  intro i j hij
  exact ite_eq_right hij.ne'

lemma cut_one (b : Fin n → ℕ) : cut b (1 : Sq n R) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [cut]
  · simp [cut,Matrix.one_apply,h]

lemma cut_mul {b : Fin n → ℕ} {X Y : Sq n R} (hx : X.BlockTriangular b)
    (hy : Y.BlockTriangular b) : cut b (X * Y) = cut b X * cut b Y := by
  ext i j
  by_cases h : b i = b j
  · simp only [cut, Matrix.of_apply, ite_eq_left h, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_trichotomy (b i) (b k) with l|e|l
    · have e : b j < b k := h ▸ l
      simp [hy e,l.ne]
    · simp [e,e.symm.trans h]
    · simp [hx l,l.ne']
  · simp only [cut, Matrix.of_apply, ite_eq_right h, Matrix.mul_apply]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases e : b i = b k
    · simp [show b k ≠ b j from fun v => h (e.trans v)]
    · simp [e]

lemma cut_idem (b : Fin n → ℕ) (X : Sq n R) : cut b (cut b X) = cut b X := by
  ext i j
  by_cases h : b i = b j <;> simp [cut,h]

/-- The diagonal blocks of an invertible block upper triangular matrix form a
unit. Its quotient on the left is the required unipotent. -/
theorem parabolic_factors {b : Fin n → ℕ} (p : GL (Fin n) R)
    (hp : p.val.BlockTriangular b) :
    ∃ x u : GL (Fin n) R, p = x * u ∧
      (∀ i j, b i ≠ b j → x.val i j = 0) ∧
      (∀ i, u.val i i = 1) ∧ (∀ i j, i ≠ j → b j ≤ b i → u.val i j = 0) := by
  have hi : p.inv.BlockTriangular b := by
    let := p.invertible
    change ((↑(p⁻¹) : Sq n R)).BlockTriangular b
    rw [GeneralLinearGroup.coe_inv]
    exact blockTriangular_inv_of_blockTriangular hp
  let x : GL (Fin n) R := ⟨cut b p.val,cut b p.inv,
    by rw [← cut_mul hp hi,p.val_inv,cut_one],
    by rw [← cut_mul hi hp,p.inv_val,cut_one]⟩
  let u := x⁻¹ * p
  have hu : cut b u.val = 1 := by
    change cut b (cut b p.inv * p.val) = 1
    rw [cut_mul (cut_tri _ _) hp,cut_idem,← cut_mul hi hp,p.inv_val,cut_one]
  have eq (i j) (h : b i = b j) : u.val i j = (1 : Sq n R) i j := by
    have e := congrArg (fun a : Sq n R => a i j) hu
    simpa only [cut,Matrix.of_apply,ite_eq_left h] using e
  refine ⟨x,u,(mul_inv_cancel_left x p).symm,?_,?_,?_⟩
  · intro i j h
    exact ite_eq_right h
  · intro i
    rw [eq i i rfl,Matrix.one_apply_eq]
  · intro i j h l
    rcases l.eq_or_lt with e|lt
    · rw [eq i j e.symm,Matrix.one_apply_ne h]
    · exact ((cut_tri b p.inv).mul hp) lt

end
end GlobalEis

namespace GlobalEis
open IsDedekindDomain HeightOneSpectrum Matrix
open scoped Matrix
noncomputable section

variable (R S F : Type) [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]

abbrev Ad := FiniteAdeleRing R F × (∀ w : HeightOneSpectrum S, w.adicCompletion F)

def fin (p : HeightOneSpectrum R) : Ad R S F →+* p.adicCompletion F :=
  { toFun := fun a => a.1 p
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

def inf (p : HeightOneSpectrum S) : Ad R S F →+* p.adicCompletion F :=
  { toFun := fun a => a.2 p
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

theorem ad_ext (a b : Ad R S F)
    (hf : ∀ p, fin R S F p a = fin R S F p b)
    (hi : ∀ p, inf R S F p a = inf R S F p b) : a = b :=
  Prod.ext (DFunLike.ext _ _ hf) (funext hi)

variable (O : Subring (Ad R S F)) (hO : ∀ a : Ad R S F,
    (∀ p : HeightOneSpectrum R, a.1 p ∈ p.adicCompletionIntegers F) →
    (∀ w : HeightOneSpectrum S, a.2 w ∈ w.adicCompletionIntegers F) → a ∈ O)

set_option maxHeartbeats 1400000 in
include hO in
theorem global_upper {n : ℕ} (g : GL (Fin n) (Ad R S F)) :
    ∃ k : GL (Fin n) O, (g * (GeneralLinearGroup.map O.subtype k)⁻¹).val.IsUpperTriangular := by
  classical
  choose a ha ha' he using fun p : HeightOneSpectrum R =>
    LocalFlag.at_place (F := F) p (GeneralLinearGroup.map (fin R S F p) g)
  choose b hb hb' he' using fun p : HeightOneSpectrum S =>
    LocalFlag.at_place (F := F) p (GeneralLinearGroup.map (inf R S F p) g)
  let U : Sq n O := Matrix.of fun i j =>
    ⟨(⟨fun p => (a p).val i j,Filter.Eventually.of_forall fun p => ha p i j⟩,
       fun p => (b p).val i j),hO _ (fun p => ha p i j) (fun p => hb p i j)⟩
  let V : Sq n O := Matrix.of fun i j =>
    ⟨(⟨fun p => (a p).inv i j,Filter.Eventually.of_forall fun p => ha' p i j⟩,
       fun p => (b p).inv i j),hO _ (fun p => ha' p i j) (fun p => hb' p i j)⟩
  have uv : U * V = 1 := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    apply ad_ext R S F
    · intro p
      let e := ((fin R S F p).comp O.subtype).mapMatrix (m := Fin n)
      have h1 : e U = (a p).val := rfl
      have h2 : e V = (a p).inv := rfl
      have h : e (U * V) = e 1 := by rw [map_mul,h1,h2,Units.val_inv,map_one]
      exact congrArg (fun X : Sq n (p.adicCompletion F) => X i j) h
    · intro p
      let e := ((inf R S F p).comp O.subtype).mapMatrix (m := Fin n)
      have h1 : e U = (b p).val := rfl
      have h2 : e V = (b p).inv := rfl
      have h : e (U * V) = e 1 := by rw [map_mul,h1,h2,Units.val_inv,map_one]
      exact congrArg (fun X : Sq n (p.adicCompletion F) => X i j) h
  let k : GL (Fin n) O := ⟨U,V,uv,mul_eq_one_comm.mp uv⟩
  let d := GeneralLinearGroup.map O.subtype k
  refine ⟨k,?_⟩
  intro i j hij
  apply ad_ext R S F
  · intro p
    let e := GeneralLinearGroup.map (fin R S F p) (n := Fin n)
    have hp : e d = a p := Units.ext rfl
    have h : (e (g * d⁻¹)).val.IsUpperTriangular := by
      rw [map_mul,map_inv,hp]
      exact he p
    rw [map_zero]
    exact h hij
  · intro p
    let e := GeneralLinearGroup.map (inf R S F p) (n := Fin n)
    have hp : e d = b p := Units.ext rfl
    have h : (e (g * d⁻¹)).val.IsUpperTriangular := by
      rw [map_mul,map_inv,hp]
      exact he' p
    rw [map_zero]
    exact h hij

end
end GlobalEis

namespace GlobalEis

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 8000 in
theorem remaining_implies_target : (∀ (k : Type) [Field k] [Fintype k] (F : Type) [Field F]
  [Algebra (Polynomial k) F] [Algebra (RatFunc k) F] [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
  (Ainf : Subring F) [IsDedekindDomain Ainf] [IsFractionRing Ainf F],
  let _ : DecidableEq (RatFunc k) := Classical.decEq _
  (∀ x : F, x ∈ Ainf ↔ IsIntegral (RatFunc.inftyValuation k).valuationSubring x) →
∀ (m : ℕ), 1 ≤ m →
let q : ℕ := Fintype.card k
let Afin := FunctionField.ringOfIntegers k F
let FinP := IsDedekindDomain.HeightOneSpectrum Afin
let InfP := IsDedekindDomain.HeightOneSpectrum Ainf
let A := IsDedekindDomain.FiniteAdeleRing Afin F × (∀ w : InfP, w.adicCompletion F)
let O_A : Subring A :=
  { carrier := { a : A | (∀ v : FinP, a.1 v ∈ v.adicCompletionIntegers F) ∧ (∀ w : InfP, a.2 w ∈ w.adicCompletionIntegers F) }
    mul_mem' := fun ha hb => ⟨fun v => Subring.mul_mem _ (ha.1 v) (hb.1 v), fun w => Subring.mul_mem _ (ha.2 w) (hb.2 w)⟩
    one_mem' := ⟨fun v => Subring.one_mem _, fun w => Subring.one_mem _⟩, add_mem' := fun ha hb => ⟨fun v => Subring.add_mem _ (ha.1 v) (hb.1 v), fun w => Subring.add_mem _ (ha.2 w) (hb.2 w)⟩
    zero_mem' := ⟨fun v => Subring.zero_mem _, fun w => Subring.zero_mem _⟩
    neg_mem' := fun ha => ⟨fun v => Subring.neg_mem _ (ha.1 v), fun w => Subring.neg_mem _ (ha.2 w)⟩ }
let G := Matrix.GeneralLinearGroup (Fin (m + m)) A
let K0 : Subgroup G := (Matrix.GeneralLinearGroup.map O_A.subtype).range
let diagEmb : F →+* A := RingHom.prod (IsDedekindDomain.FiniteAdeleRing.algebraMap Afin F) (RingHom.pi (fun w : InfP => (algebraMap F (w.adicCompletion F))))
let G_F : Subgroup G := (Matrix.GeneralLinearGroup.map diagEmb).range
let P : Subgroup G := Subgroup.closure { g : G | ∀ i j : Fin (m + m), m ≤ i.1 → j.1 < m → g.val i j = 0 }
let N : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin (m + m), u.val i i = 1) ∧ (∀ i j : Fin (m + m), i ≠ j → ¬ (i.1 < m ∧ m ≤ j.1) → u.val i j = 0) }
let M : Subgroup G := Subgroup.closure { g : G | (∀ i j : Fin (m + m), (i.1 < m ∧ m ≤ j.1) ∨ (m ≤ i.1 ∧ j.1 < m) → g.val i j = 0) }
let P_F : Subgroup G := P ⊓ G_F
let M_F : Subgroup G := M ⊓ G_F
let N_F : Subgroup N := G_F.comap N.subtype
let resDegFin : FinP → ℕ := fun v => Nat.log q (Nat.card (Afin ⧸ v.asIdeal))
let resDegInf : InfP → ℕ := fun w => Nat.log q (Nat.card (Ainf ⧸ w.asIdeal))
let evalFin : ∀ v : FinP, A →+* v.adicCompletion F := fun v =>
  { toFun := fun a => a.1 v
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
let evalInf : ∀ w : InfP, A →+* w.adicCompletion F := fun w =>
  { toFun := fun a => a.2 w
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
let adelicNorm : Aˣ → ℝ := fun a =>
  let eFin : FinP → ℤ := fun v =>
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr (Units.map (evalFin v).toMonoidHom a).ne_zero))
  let eInf : InfP → ℤ := fun w =>
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr (Units.map (evalInf w).toMonoidHom a).ne_zero))
  (q : ℝ) ^ ((∑' v : FinP, (resDegFin v : ℤ) * eFin v) + (∑' w : InfP, (resDegInf w : ℤ) * eInf w))
let blkNorm : M → ℝ := fun x =>
  let d1 : A := Matrix.det (Matrix.of fun i j : Fin m => x.1.val ⟨i.1, Nat.lt_add_right m i.2⟩ ⟨j.1, Nat.lt_add_right m j.2⟩)
  let d2 : A := Matrix.det (Matrix.of fun i j : Fin m => x.1.val ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩ ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩)
  @dite ℝ (IsUnit d1 ∧ IsUnit d2) (Classical.propDecidable _) (fun h => adelicNorm h.1.unit / adelicNorm h.2.unit) (fun _ => (1 : ℝ))
let blkDiag : Aˣ → Aˣ → G := fun z₁ z₂ =>
  Units.mk
    (Matrix.diagonal (fun i : Fin (m + m) => if i.1 < m then (z₁ : A) else (z₂ : A)))
    (Matrix.diagonal (fun i : Fin (m + m) => if i.1 < m then z₁.inv else z₂.inv))
    (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases h : i.1 < m
      · simp only [h, ite_true, z₁.val_inv]
      · simp only [h, ite_false, z₂.val_inv])
    (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases h : i.1 < m
      · simp only [h, ite_true, z₁.inv_val]
      · simp only [h, ite_false, z₂.inv_val])
∀ (K : Subgroup G), K ≤ K0 → (K.subgroupOf K0).FiniteIndex →
∀ (ω₁ ω₂ : Aˣ →* ℂˣ), (∀ a : Aˣ, ‖(ω₁ a : ℂ)‖ = 1) → (∀ a : Aˣ, ‖(ω₂ a : ℂ)‖ = 1) →
let isCuspSec : (Aˣ →* ℂˣ) → (Aˣ →* ℂˣ) → (G → ℂ) → Prop := fun ψ₁ ψ₂ f =>
  (∀ γ ∈ M_F, ∀ g : G, f (γ * g) = f g) ∧
  (∀ u ∈ N, ∀ g : G, f (u * g) = f g) ∧
  (∀ h ∈ K, ∀ g : G, f (g * h) = f g) ∧
  (∀ z₁ z₂ : Aˣ, ∀ g : G, f (blkDiag z₁ z₂ * g) = (ψ₁ z₁ : ℂ) * (ψ₂ z₂ : ℂ) * f g) ∧
  (∀ (r : ℕ) (side : Bool), 1 ≤ r → r < m →
    let shift : ℕ := if side then m else 0
    let Nr : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin (m + m), u.val i i = 1) ∧
      (∀ i j : Fin (m + m), i ≠ j → ¬ (shift ≤ i.1 ∧ i.1 < shift + r ∧ shift + r ≤ j.1 ∧ j.1 < shift + m) → u.val i j = 0) }
    let NrF : Subgroup Nr := G_F.comap Nr.subtype
    ∀ g : G,
      let Hg : Subgroup Nr := NrF ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap Nr.subtype)
      ∀ S : Finset (Nr ⧸ Hg), (∀ x : Nr ⧸ Hg, x ∈ S) → Finset.sum S (fun x => f ((Quotient.out x).1 * g)) = 0)
let twist : (G → ℂ) → ℂ → G → ℂ := fun f s g =>
  @dite ℂ (∃ (x : M) (u : N) (k₁ : K0), g = x.1 * u.1 * k₁.1) (Classical.propDecidable _)
    (fun h => ((blkNorm (Classical.choose h) : ℂ) ^ (s + ((m : ℂ) / 2))) * f g)
    (fun _ => 0)
let T : ℂ → ℂ := fun s => (q : ℂ) ^ (-s)
let w : G → ℂ := twist (fun _ => 1) 0
let lift : (G_F ⧸ (P_F.subgroupOf G_F)) → G → G :=
  fun γ g => ((Quotient.out γ).1)⁻¹ * g
let J : G → Type := fun g =>
  N ⧸ (N_F ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap N.subtype))
let move : ∀ g, J g → G := fun g j => (Quotient.out j).1 * g
(∀ h : G → ℤ, (∀ f s g, twist f s g = twist f 0 g * T s ^ h g) →
  ∃ Q : Polynomial ℂ, (∀ s : ℂ, s.re = 0 → Q.eval (T s) ≠ 0) ∧
    let E := continued T Q h lift twist
    let B := recover T h move w E
    ∀ f : G → ℂ, (isCuspSec ω₁ ω₂ f ∨ isCuspSec ω₂ ω₁ f) →
      (∀ g, (Function.support (defect Q h lift twist f g)).Finite) ∧
      (∀ s : ℂ, Q.eval (T s) ≠ 0 → Q.eval (T (-s)) ≠ 0 →
        (isCuspSec ω₁ ω₂ f → isCuspSec ω₂ ω₁ (B f s)) ∧
        (isCuspSec ω₂ ω₁ f → isCuspSec ω₁ ω₂ (B f s)) ∧
        (∀ g, E (B f s) (-s) g = E f s g))) →
∃ (Q : Polynomial ℂ) (E : (G → ℂ) → ℂ → G → ℂ) (Mop : (G → ℂ) → ℂ → G → ℂ),
  Q ≠ 0 ∧
  (∀ f : G → ℂ, (isCuspSec ω₁ ω₂ f ∨ isCuspSec ω₂ ω₁ f) →
    (∀ s : ℂ, ((m : ℝ) / 2) < s.re → ∀ g : G,
      Summable (fun γ : G_F ⧸ (P_F.subgroupOf G_F) => twist f s (((Quotient.out γ).1)⁻¹ * g)) ∧
      E f s g = ∑' γ : G_F ⧸ (P_F.subgroupOf G_F), twist f s (((Quotient.out γ).1)⁻¹ * g) ∧
      let Hg : Subgroup N := N_F ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap N.subtype)
      ∀ S : Finset (N ⧸ Hg), (∀ x : N ⧸ Hg, x ∈ S) →
        ((S.card : ℂ)⁻¹) * Finset.sum S (fun x => E f s ((Quotient.out x).1 * g)) =
          twist f s g + twist (Mop f s) (-s) g) ∧
    (∀ g : G, ∃ (k_E k_M : ℤ) (P_E P_M : Polynomial ℂ),
      (∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
        E f s g = ((q : ℂ) ^ (-s)) ^ k_E * (Polynomial.eval ((q : ℂ) ^ (-s)) P_E / Polynomial.eval ((q : ℂ) ^ (-s)) Q) ∧
        Mop f s g = ((q : ℂ) ^ (-s)) ^ k_M * (Polynomial.eval ((q : ℂ) ^ (-s)) P_M / Polynomial.eval ((q : ℂ) ^ (-s)) Q)) ∧
      (∀ s₀ : ℂ, s₀.re = 0 →
        Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Q ≤ Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) P_E ∧
        Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Q ≤ Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) P_M)) ∧
    (∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 → Polynomial.eval ((q : ℂ) ^ s) Q ≠ 0 →
      (isCuspSec ω₁ ω₂ f → isCuspSec ω₂ ω₁ (Mop f s)) ∧
      (isCuspSec ω₂ ω₁ f → isCuspSec ω₁ ω₂ (Mop f s)) ∧
      (∀ g : G, E (Mop f s) (-s) g = E f s g) ∧
      (∀ g : G, Mop (Mop f s) (-s) g = f g)))) := by
  classical
  intro k _ _ F _ _ _ _ _ _ Ainf _ _ dec hs m hm q Afin FinP InfP A O G K0
    diagEmb G_F P N M P_F M_F N_F resDegFin resDegInf evalFin evalInf adelicNorm
    blkNorm blkDiag K hk hidx ω₁ ω₂ hω₁ hω₂ isCuspSec twist T w lift J move inputs
  have iwa (g : G) : ∃ (x : M) (u : N) (k₁ : K0), g = x.1 * u.1 * k₁.1 := by
    obtain ⟨d,hd⟩ := global_upper (↥Afin) (↥Ainf) F O (fun _ hf hi => ⟨hf,hi⟩) g
    let k₀ : G := Matrix.GeneralLinearGroup.map O.subtype d
    let b : Fin (m+m) → ℕ := fun i => if i.val < m then 0 else 1
    have hp : (g * k₀⁻¹).val.BlockTriangular b := by
      intro i j h
      apply hd
      change j.val < i.val
      dsimp only [b] at h
      split_ifs at h <;> omega
    obtain ⟨x,u,e,hx,hu,hu'⟩ := parabolic_factors (g * k₀⁻¹) hp
    have xm : x ∈ M := by
      apply Subgroup.subset_closure
      intro i j h
      apply hx
      dsimp only [b]
      split_ifs <;> omega
    have un : u ∈ N := by
      apply Subgroup.subset_closure
      refine ⟨hu,?_⟩
      intro i j h l
      apply hu' i j h
      dsimp only [b]
      split_ifs <;> omega
    exact ⟨⟨x,xm⟩,⟨u,un⟩,⟨k₀,d,rfl⟩,(mul_inv_eq_iff_eq_mul.mp e)⟩
  have hq : 0 < q := Fintype.card_pos
  have ht (s : ℂ) : T s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hq.ne'))
  have hi (s : ℂ) : T (-s) = (T s)⁻¹ := by
    unfold T
    rw [neg_neg,Complex.cpow_neg,inv_inv]
  have hb (x : M) : blkNorm x ≠ 0 := by
    have ha (a : Aˣ) : adelicNorm a ≠ 0 :=
      zpow_ne_zero _ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0)
    dsimp only [blkNorm]
    split
    · exact div_ne_zero (ha _) (ha _)
    · exact one_ne_zero
  have hw (g : G) : w g ≠ 0 := by
    dsimp only [w,twist]
    rw [dite_eq_left (iwa g),mul_one]
    exact Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr (hb _)))
  obtain ⟨h,htw⟩ := height k F Ainf hs m hm K hk hidx ω₁ ω₂ hω₁ hω₂
  change ∀ (f : G → ℂ) (s : ℂ) (g : G), twist f s g = twist f 0 g * T s ^ h g at htw
  have hfactor (f : G → ℂ) (s : ℂ) (g : G) :
      twist f s g = T s ^ h g * (w g * f g) := by
    have hz : twist f 0 g = w g * f g := by
      dsimp only [w,twist]
      rw [dite_eq_left (iwa g),dite_eq_left (iwa g),mul_one]
    rw [htw f s g,hz,mul_comm]
  obtain ⟨Q,haxis,hdata⟩ := inputs h htw
  let E := continued T Q h lift twist
  let B := recover T h move w E
  have hQ : Q ≠ 0 := by
    intro hzero
    exact haxis 0 rfl (by rw [hzero,Polynomial.eval_zero])
  refine ⟨Q,E,B,hQ,?_⟩
  intro f hf
  obtain ⟨finite,fe⟩ := hdata f hf
  refine ⟨?_,?_,?_⟩
  · intro s hright g
    have summ := GlobalSeries.absolute_convergence k F Ainf hs m hm K hk hidx ω₁ ω₂ hω₁ hω₂ f hf s hright g
    refine ⟨summ,continued_on_domain T Q h lift twist ht htw f s g summ,?_⟩
    intro Hg S hS
    have eq := recovered_term T h twist move w E ht hi hw hfactor f s g
    rw [mean_eq _ S hS] at eq
    exact eq
  · intro g
    have er (y : G) : Rep T Q (fun s => E f s y) :=
      continued_rep T Q h lift twist ht f y (finite y)
    obtain ⟨i,U,hu⟩ := er g
    obtain ⟨j,V,hv⟩ := recover_rep T Q h move w E ht f er g
    refine ⟨i,j,U,V,fun s hq' => ⟨hu s hq',hv s hq'⟩,?_⟩
    intro s hs'
    have z : Q.rootMultiplicity (T s) = 0 := Polynomial.rootMultiplicity_eq_zero (haxis s hs')
    exact ⟨z.le.trans (Nat.zero_le _),z.le.trans (Nat.zero_le _)⟩
  · intro s hn hp
    have hn' : Q.eval (T (-s)) ≠ 0 := by
      unfold T
      rw [neg_neg]
      exact hp
    obtain ⟨a,b,e⟩ := fe s hn hn'
    exact ⟨a,b,e,recovered_involution T h twist move w E ht hi hw hfactor f s e⟩

end GlobalEis
