module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.AevalEqRange
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.Rational

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SumFiberwiseProdNeZeroIffTheory
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem sumEqSingleMemUniv (hS : S.Nonempty) (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    IsRationalTensorRestriction T (rationalInProof S q c T) := by
  obtain ⟨u₀, minimalPeriodInProof⟩ := hS
  let G : M → (∀ v, X v) → ℚ := fun m x => if ∀ u ∈ S, c u (x u) = m then T x else 0
  have h : T = fun x => ∑ m, 1 * G m x := by
    funext x
    rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => ?_) fun h => (h (mem_univ _)).elim, one_mul]
    · by_cases hx : T x = 0
      · simp only [G, hx, ite_self]
      · exact (ite_eq_left fun u hu => hc _ hx u hu u₀ minimalPeriodInProof).symm
    · rw [one_mul]
      exact ite_eq_right fun h => hm (h u₀ minimalPeriodInProof).symm
  have h' : IsRationalTensorRestriction T (comapIdentity_2 q G) := h ▸ IsRationalTensorRestriction.sumGt_2 q (fun _ _ => 1) G
  exact h'

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem prodIteZeroFunextIffGt (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : tensorPower n (rationalInProof S q c T) z =
    rationalInProof S q (fun v a i => c v (a i)) (tensorPower n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [rationalInProof, tensorPower, Fintype.prod_ite_zero, funext_iff]
  exact ite_congr (propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩) (fun _ => rfl) fun _ => rfl

omit [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V] [Fintype M] [DecidableEq M] in
theorem prodNeZeroIffMemUnivMem (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {n : ℕ} {x : ∀ v, Fin n → X v}
    (hx : tensorPower n T x ≠ 0) : ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
  fun u hu v hvImpl => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v hvImpl

variable (F : TensorValuation P)

theorem sSupBound_6 (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (polynomialGNonneg F y).sSupInProof_2 (rationalInProof S q c T) (fun v a => wt v a.1) ≤ (polynomialGNonneg F y).sSupInProof_2 T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  refine GNonnegMonoGNonnegData.sSupLeB _ ((sumEqSingleMemUniv hS hc q).lamNeZero h0) _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a : X v × M, wt v a.1 * τ v a
  have hres : IsRationalTensorRestriction (zMemRange (fun _ a => a) (rationalInProof S q c T) n τ)
      (rationalInProof S q (fun v a i => c v (a i)) (aevalEqRange T wt n b)) := by
    refine prodBooleOneMul (fun v a => IteNeRightIffCondition a (τ v)) (fun _ a => (fun i => (a i).1, fun i => (a i).2))
      (fun z hz => ?_) fun z hz => (valueNeZero_40 hz).1
    have hz' : ∀ v, ∑ i, wt v (z v i).1 = b v := fun v => (hz v).supportEqHeight fun a => wt v a.1
    rw [unfoldGt, ite_eq_left hz, prodIteZeroFunextIffGt]
    simp only [rationalInProof, aevalEqRange, hz', implies_true, ite_true]
  have hCutEqMin : aevalEqRange T wt n b ≠ 0 := fun h1 => hres.lamNeZero hτ (by
    funext z
    simp only [h1, rationalInProof, Pi.zero_apply, ite_self])
  have h1 := (polynomialGNonneg F y).sumLeSSup h0 wt hCutEqMin
  have h2 := (F.finrankBound hres y).trans (F.polynomialBound (aevalEqRange T wt n b) y S hS (fun v a i => c v (a i))
    (fun x hx => prodNeZeroIffMemUnivMem hc (ite_ne_right_iff.1 hx).2) q)
  have h3 : gNonneg (fun v (a : X v × M) => wt v a.1) τ = ∑ v, b v := rfl
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  simp only [polynomialGNonnegEqPolynomial] at h1 ⊢
  linarith

end ArithmeticProofFramework.FlatRealization.SumFiberwiseProdNeZeroIffTheory
