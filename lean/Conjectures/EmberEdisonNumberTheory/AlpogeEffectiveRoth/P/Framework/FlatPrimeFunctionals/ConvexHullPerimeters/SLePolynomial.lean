module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.NodeConvexHull

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsCompactConvexHullConvexHullMinTheory
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : FamImpl B Z W V X} {y : V → EuclideanPlane}
  (h0 : T ≠ 0) (hy : 0 < Flat.Vleft y) {D : NodePosSigmaData B} {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀)
include h0 hy hD

theorem nodeGt (hR : ∀ b, D.valuationIdentity_11 b ⊆ zModGtAdd y) (N n : ℕ) :
    NodePolynomialCondition F.toTensorValuation ((T.finrankEqSubmodule N).kroneckerMapEqTrace (T.finrankEqSubmodule n)) y D.node D.pos
      ((N + n) * polynomialInProof_2 F T y fun b => convexHull ℝ (D.valuationIdentity_11 b)) fun b => sinInProof (D.valuationIdentity_11 b) := by
  have hP : IsCompactConvexCondition (zModGtAdd y) fun b => convexHull ℝ (D.valuationIdentity_11 b) := fun b =>
    ⟨(isLeftIdentity hD b).convexHull, (toFiniteImage D b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, hvalImpl⟩ := existsMatrixIsUnit F h0 hy hP
  have hmem : ∀ a, D.pos a ∈ D.valuationIdentity_11 (D.node a) := fun a => ⟨a, rfl, rfl⟩
  have h := hψ.subtypeGt F hy (valueNeZero_9 (valueNeZero_8 h0 N) (valueNeZero_8 h0 n)) (subsetConvexHull y) D.node
    (fun a => ⟨D.pos a, hR _ (hmem a)⟩) fun a => subset_convexHull ℝ _ (hmem a)
  rw [ψ.mul _ (valueNeZero_8 h0 N) (valueNeZero_8 h0 n), ψ.pow, ψ.pow, hvalImpl, ← add_mul] at h
  simpa only [convexHullIdentity (toFiniteImage D _).isBounded] using! h

theorem polynomialBound_49 (hγ : 0 < γ₀) {K : B → Set EuclideanPlane} (hK : IsCompactConvexCondition (zModGtAdd y) K) (algebraMapInProof_152 : ∀ b, D.valuationIdentity_11 b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (sinInProof_6 : κ * ∑ b, sinInProof (K b) ≤ θ)
    (hθ : ∀ K' : B → Set EuclideanPlane, IsCompactConvexCondition (zModGtAdd y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (sinInProof (K b) - sinInProof (K' b)) →
      polynomialInProof_2 F T y K + θ ≤ polynomialInProof_2 F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    polynomialInProof_2 F T y K - κ * δ + κ * ∑ b, (sinInProof (D.valuationIdentity_11 b) - sinInProof (D.posNode t b)) ≤
      polynomialInProof_2 F T y fun b => convexHull ℝ (D.posNode t b) := by
  obtain ⟨hX, uniformPoints_20⟩ := convexHullInclusion hK (posNode_3 D t) (posNode_4 hD hγ t) fun b =>
    (posNodeSubsetConvexHull hD ht b).trans (convexHull_min (algebraMapInProof_152 b) (hK b).2.2.1)
  have hdefImpl : ∑ b, (sinInProof (D.valuationIdentity_11 b) - sinInProof (D.posNode t b)) ≤ ∑ b, (sinInProof (K b) - sinInProof (convexHull ℝ (D.posNode t b))) :=
    sum_le_sum fun b _ => by
      rw [convexHullIdentity (posNode_3 D t b).isBounded]
      linarith [eqEmptyOrNonemptyValueNonnegLe (algebraMapInProof_152 b) (hK b).2.1.isBounded]
  rcases le_total δ (∑ b, (sinInProof (K b) - sinInProof (convexHull ℝ (D.posNode t b)))) with hle | hle
  · have hallImpl : ∑ b, (sinInProof (K b) - sinInProof (convexHull ℝ (D.posNode t b))) ≤ ∑ b, sinInProof (K b) :=
      sum_le_sum fun b _ => sub_le_self _ (valueNonneg_37 (hX b).2.1.isBounded)
    linarith [hθ _ hX uniformPoints_20 hle, mul_le_mul_of_nonneg_left (hdefImpl.trans hallImpl) hκ, mul_nonneg hκ hδ]
  · linarith [polynomialBound_12 F h0 hy hX hK uniformPoints_20, mul_le_mul_of_nonneg_left (hdefImpl.trans hle) hκ]

theorem addLePolynomial [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.valuationIdentity_11 b ⊆ zModGtAdd y) {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (flatVleft_3 : Flat.Vleft y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, sinInProof (D.valuationIdentity_11 b)) * Real.log (Fintype.card W) ≤
      F.val (labelledTensor (T.inrNode D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (sinInProof (D.valuationIdentity_11 b) - sinInProof (D.posNode t b)) ≤ polynomialInProof_2 F T y fun b => convexHull ℝ (D.posNode t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (polynomialInProof_2 F T y fun b => convexHull ℝ (D.valuationIdentity_11 b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨r, hr⟩ := exists_nat_gt (max 0 (Fintype.card D.C * (Flat.Vleft y * Real.log 2) / η))
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, hUnpairPairIdentity, hvalImpl⟩ := polynomialDistinct_6 F h0 hy hD hγ hR hκ he hε' (q * r)
    (mul_pos hq (by exact_mod_cast (le_max_left _ _).trans_lt hr))
  obtain ⟨n, hn⟩ : ∃ n, n = r * m := ⟨_, rfl⟩
  have hNBound_4 : ((q * r * m : ℕ) : ℝ) = q * n := by rw [hn, mul_assoc, Nat.cast_mul]
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hn ▸ Nat.le_mul_of_pos_right r (Nat.pos_of_mul_pos_left hN)
  have hn0Impl : (0 : ℝ) < n := ((le_max_left _ _).trans_lt hr).trans_le hrn
  have differentiableOnEqExp : ∀ (L : Type) [Fintype L], Real.log (Fintype.card (Fin n → L)) = n * Real.log (Fintype.card L) :=
    fun L _ => by rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have hDistEqHcover := polynomialLeLog F hD (T.finrankEqSubmodule (q * r * m)) (T.finrankEqSubmodule n) (valueNeZero_8 h0 n) y (flatBound_2 hD hR) t hact
    (nodeGt F h0 hy hD hR _ n) fun i => le_trans (by
      rw [differentiableOnEqExp, hNBound_4]
      have h1 := mul_le_mul_of_nonneg_left flatVleft_3 hn0Impl.le
      have h2 := mul_le_mul_of_nonneg_left (hD.hLe_35 i) (by positivity : 0 ≤ κ * (q * n))
      linarith) (hUnpairPairIdentity i)
  have hElimIdentity_3 := (mul_le_mul_of_nonneg_left hs hn0Impl.le).trans (polynomialBound_22 F T D.node n _)
  have existsSmall : Fintype.card D.C * (Flat.Vleft y * Real.log 2) ≤ n * η :=
    (div_le_iff₀ hη).1 (((le_max_right _ _).trans hr.le).trans hrn)
  rw [differentiableOnEqExp, differentiableOnEqExp, hNBound_4] at hDistEqHcover
  rw [hNBound_4] at hvalImpl
  refine le_of_mul_le_mul_left ?_ hn0Impl
  linarith

omit hD in
theorem sLePolynomial [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → EuclideanPlane), Function.Surjective node →
      s + (∑ b, sinInProof (reduceOrder node pos b)) * Real.log (Fintype.card W) ≤
        F.val (labelledTensor (T.inrNode node) (Sum.elim y pos))) : s ≤ polynomialInProof_2 F T y fun _ => zModGtAdd y := by
  obtain ⟨K, hK, hE, hθ⟩ := polynomialBound_18 F h0 hy
  have hZImpl := Real.log_natCast_nonneg (Fintype.card Z)
  suffices main : ∀ ε > 0, s ≤ polynomialInProof_2 F T y K + ε * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) by
    refine hE ▸ le_of_forall_pos_le_add fun η hη => ?_
    have hc : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
    exact div_mul_cancel₀ η hc.ne' ▸ main _ (div_pos hη hc)
  intro ε hε
  obtain ⟨γ₀, hγ, hConvexHull⟩ := valuationConditionSubsetValuation K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) hε
  obtain ⟨c, hc, hSBound_12⟩ : ∃ c > 0, c * γ₀ = Flat.Vleft y * (1 + Real.log (Fintype.card Z)) :=
    ⟨_, by positivity, div_mul_cancel₀ _ hγ.ne'⟩
  obtain ⟨θ, hValuePos_26, hθ⟩ := hθ (ε / c) (div_pos hε hc)
  obtain ⟨q, hq⟩ := exists_nat_gt (max 0 (c * (∑ b, sinInProof (K b)) / θ))
  have hq0Impl : (0 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have sinInProof_6 : c / q * ∑ b, sinInProof (K b) ≤ θ := by
    rw [div_mul_eq_mul_div, div_le_iff₀' hq0Impl]
    exact (div_le_iff₀ hValuePos_26).1 ((le_max_right _ _).trans hq.le)
  have hε' : 0 < ε / (2 * q + 1) := by positivity
  obtain ⟨S, hS, hCoeffIdentity_17⟩ := polynomialBound_21 F h0 hy hK hε'
  obtain ⟨D, hD, numInProof_5⟩ := hConvexHull S fun b => (hS b).2
  have hΦ := (polynomialBound_12 F h0 hy
    (convexHullInclusion hK (fun b => (S b).finite_toSet) (fun b => (hS b).1) fun b => (hS b).2).1
    (convexHullInclusion hK (toFiniteImage D) (isLeftIdentity hD) fun b => (numInProof_5 b).2).1
    fun b => convexHull_mono (numInProof_5 b).1).trans hCoeffIdentity_17
  have hDistEqHcover := addLePolynomial F h0 hy hD hγ (fun b => (numInProof_5 b).2.trans (hK b).2.2.2) (Nat.cast_pos.1 hq0Impl)
    (div_pos hc hq0Impl).le (by rw [div_mul_cancel₀ c hq0Impl.ne', hSBound_12]; linarith) (h D.A D.node D.pos hD.gEqInl)
    (polynomialBound_49 F h0 hy hD hγ hK (fun b => (numInProof_5 b).2) (div_pos hε hc).le (div_pos hc hq0Impl).le sinInProof_6 hθ) hε'
  have h1 : q * (c / q * (ε / c)) = ε := by field_simp
  have h2 := mul_div_cancel₀ ε (by positivity : (2 * q + 1 : ℝ) ≠ 0)
  linarith [mul_le_mul_of_nonneg_left hΦ (by positivity : (0 : ℝ) ≤ q + 1)]

end ArithmeticProofFramework.FlatRealization.IsCompactConvexHullConvexHullMinTheory
