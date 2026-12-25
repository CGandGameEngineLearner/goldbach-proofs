module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ReduceOrder
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.Restrict
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.PosBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.HequivCondition

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def zModGtAdd (y : V → EuclideanPlane) : Set EuclideanPlane := convexHull ℝ (Set.range y)

def subsetConvexHull (y : V → EuclideanPlane) (v : V) : zModGtAdd y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def IsCompactConvexCondition (R : Set EuclideanPlane) (K : B → Set EuclideanPlane) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def IntegralIdentityLogCondition (F : Flat) {R : Set EuclideanPlane} {G : ℝ} (K : B → Set EuclideanPlane) (ψ : FamNodeData R B G) : Prop :=
  ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : EuclideanPlane) ∈ K b) → ψ.I b pos ≤ sinInProof (K b)

def polynomialInProof_2 (F : Flat) (T : FamImpl B Z W V X) (y : V → EuclideanPlane) (K : B → Set EuclideanPlane) : ℝ :=
  sInf {r | ∃ ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y), IntegralIdentityLogCondition F K ψ ∧ r = ψ.val T (subsetConvexHull y)}

variable (F : Flat) {T : FamImpl B Z W V X} {y : V → EuclideanPlane}

omit [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] in
private theorem rangeEqReduceOrder {R : Set EuclideanPlane} (node : A → B) (pos : A → R) (b : B) :
    Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) = reduceOrder node (Subtype.val ∘ pos) b :=
  (Set.image_eq_range (Subtype.val ∘ pos) {a | node a = b}).symm

theorem convexHullGt {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) {ψ : FamNodeData R B G} (h : ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ sinInProof (reduceOrder node (Subtype.val ∘ pos) b)) :
    IntegralIdentityLogCondition F (fun b => convexHull ℝ (reduceOrder node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, fun b A' _ _ pos' hp => ?_⟩
  have hNeInProof : Nonempty {a // node a = b} := ⟨⟨_, (hn b).choose_spec⟩⟩
  have hfin : (reduceOrder node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have hHKIdentity := PosIsBoundedTheory.posBound_6 hG h b (isBounded_convexHull.2 hfin.isBounded) pos' hp
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a, a.2, rfl⟩
  rw [rangeEqReduceOrder] at hHKIdentity
  linarith [hI b]

theorem IntegralIdentityLogCondition.subtypeGt {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) {K : B → Set EuclideanPlane} {ψ : FamNodeData R B G} (h : IntegralIdentityLogCondition F K ψ)
    (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R) (hp : ∀ a, (pos a : EuclideanPlane) ∈ K (node a)) :
    NodePolynomialCondition F.toTensorValuation T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y) fun b => sinInProof (K b) := by
  intro M _ ArithmeticActionDenCondition u θ hNeInProof
  rw [← Sum.comp_elim, ← h.1]
  refine (ψ.famBound _ _ u θ).trans ?_
  rw [Function.id_comp, ψ.nodeIdentity hG h0 y node pos ArithmeticActionDenCondition (PosIsBoundedTheory.piFinsetEqEmptyNotNonemptyIffEq hNeInProof)]
  refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
  exact mul_le_mul_of_nonneg_right (h.2 b _ _ fun ⟨a, ha⟩ => ha ▸ hp a) (Real.log_natCast_nonneg _)

private theorem IntegralIdentityLogCondition.mono {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) {K K' : B → Set EuclideanPlane} {ψ : FamNodeData R B G} (h : IntegralIdentityLogCondition F K ψ)
    (hK : IsCompactConvexCondition R K) (hK' : IsCompactConvexCondition R K') (hKInclusion : ∀ b, K b ⊆ K' b) : IntegralIdentityLogCondition F K' ψ := by
  classical
  refine ⟨h.1, fun b A _ _ pos hp => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨S, hS, hSK, hV⟩ := subBound_15 (hK b).2.1.isBounded (hK b).1 hε
  have hNeInProof : Nonempty S := hS.coe_sort
  let pos' : S → R := fun p => ⟨p, (hK b).2.2.2 (hSK p.2)⟩
  have hHKIdentity := PosIsBoundedTheory.posBound_6 hG h.1 b (hK' b).2.1.isBounded pos hp pos' fun p => hKInclusion b (hSK p.2)
  rw [show Set.range (Subtype.val ∘ pos') = S from Subtype.range_val] at hHKIdentity
  linarith [h.2 b S pos' fun p => hSK p.2]

private theorem sBound_18 {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ) (Ψ : ℕ → FamNodeData R B G)
    (hΨ : ∀ i, (Ψ i).StrictDerivationCondition F.toTensorValuation Subtype.val id) {K : B → Set EuclideanPlane}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : EuclideanPlane) ∈ K b) →
      ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ sinInProof (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : FamNodeData R B G, IntegralIdentityLogCondition F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hψ⟩ := FamNodeData.existsLimSig hG 𝒰 Ψ
  refine ⟨ψ, ⟨fun S y' => ?_, fun b A _ _ pos hp => ?_⟩, ?_⟩
  · exact tendsto_nhds_unique (hψ _ _) (tendsto_const_nhds.congr fun i => (hΨ i S y').symm)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto ((hψ _ _).div_const _) (hI b A pos hp ε hε)
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hψ _ _) (hs ε hε)

private theorem addBound_258 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds hε)).filter_mono
    (Nat.hyperfilter_le_atTop)

theorem polynomialBound_20 {K : B → Set EuclideanPlane} {ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y)} (h : IntegralIdentityLogCondition F K ψ) :
    polynomialInProof_2 F T y K ≤ ψ.val T (subsetConvexHull y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.valueNonneg_3 _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem rangeNonemptyMonoGt [Nonempty V] : IsCompactConvexCondition (zModGtAdd y) fun _ : B => zModGtAdd y := fun _ =>
  ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _), (Set.finite_range y).isCompact_convexHull ℝ,
    convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem notNonemptyIffSubsingleton (hy : 0 < Flat.Vleft y) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  rw [Subsingleton.elim y fun _ => 0, vleftEqZero] at hy
  exact lt_irrefl _ hy

omit [DecidableEq V] in
private theorem subtypeLeFlat (pos : A → zModGtAdd y) : F.g (Subtype.val ∘ pos) ≤ Flat.Vleft y := by
  rw [PosIsBoundedTheory.rangeIdentity_20, ← vleftEqRange]
  exact vleftBound _ _ fun a => (pos a).2

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.Vleft y)
include h0 hy

private theorem subtypeLeNode (node : A → B) (pos : A → zModGtAdd y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, NodePolynomialCondition F.toTensorValuation (T.finrankEqSubmodule n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y), ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id ∧ ψ.val T (subsetConvexHull y) ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  have := notNonemptyIffSubsingleton hy
  nodeBound F.toTensorValuation Subtype.val hy (fun _ _ _ => subtypeLeFlat F) h0 (subsetConvexHull y) node pos s r h

private theorem existsFlatVleft {K : B → Set EuclideanPlane} (hK : IsCompactConvexCondition (zModGtAdd y) K) :
    ∃ ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y), IntegralIdentityLogCondition F K ψ := by
  choose c hc using fun b => (hK b).1
  let pos : B → zModGtAdd y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := PosIsBoundedTheory.existsNode F.toTensorValuation T y c
  obtain ⟨ψ, hψ, -, hI⟩ := subtypeLeNode F h0 hy id pos (hC B id)
  refine ⟨ψ, hψ, fun b A _ _ pos' hp => ?_⟩
  have hNeInProof : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have hHKIdentity := PosIsBoundedTheory.posBound_6 hy hψ b (hK b).2.1.isBounded pos' hp (fun a : {a // id a = b} => pos a)
    fun ⟨a, ha⟩ => ha ▸ hc a
  have hV := valueNonneg_37 (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => pos a)).isBounded
  have hI0 : ψ.I b (fun a : {a // id a = b} => pos a) ≤ 0 := hI b
  linarith

theorem existsMatrixIsUnit {K : B → Set EuclideanPlane} (hK : IsCompactConvexCondition (zModGtAdd y) K) :
    ∃ ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y), IntegralIdentityLogCondition F K ψ ∧ ψ.val T (subsetConvexHull y) = polynomialInProof_2 F T y K := by
  obtain ⟨matrixInProof_953, hEvalEqZero_2⟩ := existsFlatVleft F h0 hy hK
  have hseq : ∀ i : ℕ, ∃ ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y), IntegralIdentityLogCondition F K ψ ∧
      ψ.val T (subsetConvexHull y) < polynomialInProof_2 F T y K + 1 / ((i : ℝ) + 1) := fun i => by
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (s := {r | ∃ ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y),
      IntegralIdentityLogCondition F K ψ ∧ r = ψ.val T (subsetConvexHull y)}) ⟨_, matrixInProof_953, hEvalEqZero_2, rfl⟩ (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
    exact ⟨ψ, hψ, hlt⟩
  choose Ψ hΨ hvalImpl using hseq
  obtain ⟨ψ, hψ, hle⟩ := sBound_18 F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
    (fun b A _ _ pos hp ε hε => Eventually.of_forall fun i => by linarith [(hΨ i).2 b A pos hp]) (subsetConvexHull y)
    (s := polynomialInProof_2 F T y K) fun ε hε => (addBound_258 hε).mono fun i hi => by linarith [hvalImpl i]
  exact ⟨ψ, hψ, hle.antisymm (polynomialBound_20 F hψ)⟩

theorem polynomialBound_12 {K K' : B → Set EuclideanPlane} (hK : IsCompactConvexCondition (zModGtAdd y) K) (hK' : IsCompactConvexCondition (zModGtAdd y) K')
    (h : ∀ b, K b ⊆ K' b) : polynomialInProof_2 F T y K' ≤ polynomialInProof_2 F T y K := by
  obtain ⟨ψ, hψ, hvalImpl⟩ := existsMatrixIsUnit F h0 hy hK
  exact hvalImpl ▸ polynomialBound_20 F (hψ.mono F hy hK hK' h)

theorem polynomialDistinct_2 {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.finrankEqSubmodule ν).fderivEqMul u θ ≠ 0 ∧
    ν * (polynomialInProof_2 F T y (fun _ => zModGtAdd y) - ε) ≤ F.val (labelledTensor ((T.finrankEqSubmodule ν).fderivEqMul u θ) y) := by
  by_contra hcon
  push Not at hcon
  have hV := notNonemptyIffSubsingleton hy
  have hallImpl := PosIsBoundedTheory.polynomialLeMul F.toTensorValuation y fun ν hν u θ hθ hNeInProof => (hcon ν hν u θ hθ hNeInProof).le
  let pos : B × V → zModGtAdd y := fun a => subsetConvexHull y a.2
  obtain ⟨ψ, hψ, hvalImpl, hI⟩ := subtypeLeNode F h0 hy Prod.fst pos fun n =>
    PosIsBoundedTheory.nodeGtG F.toTensorValuation y Prod.fst (Subtype.val ∘ pos)
      (Sum.comp_elim Subtype.val (subsetConvexHull y) pos ▸ subtypeLeFlat F (Sum.elim (subsetConvexHull y) pos)) (hallImpl n)
  have hReduceOrderEqRange : ∀ b, reduceOrder Prod.fst (Subtype.val ∘ pos) b = Set.range y := fun b =>
    Set.ext fun p => ⟨fun ⟨a, _, h⟩ => ⟨a.2, h⟩, fun ⟨v, h⟩ => ⟨(b, v), rfl, h⟩⟩
  have hadm := convexHullGt F hy hψ Prod.fst_surjective pos fun b => by
    rw [hReduceOrderEqRange, ← vleftEqRange]
    exact hI b
  simp only [hReduceOrderEqRange] at hadm
  have hle : polynomialInProof_2 F T y (fun _ => zModGtAdd y) ≤ ψ.val T (subsetConvexHull y) := polynomialBound_20 F hadm
  linarith

private theorem polynomialLeSum_3 {L : B → Set EuclideanPlane} (hL : IsCompactConvexCondition (zModGtAdd y) L) (subringInProof_43 : ℕ → B → Set EuclideanPlane)
    (hKs : ∀ i, IsCompactConvexCondition (zModGtAdd y) (subringInProof_43 i)) (hsub : ∀ i b, subringInProof_43 i b ⊆ L b) {s m : ℝ}
    (hs : ∀ i : ℕ, polynomialInProof_2 F T y (subringInProof_43 i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, sinInProof (subringInProof_43 i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, IsCompactConvexCondition (zModGtAdd y) K ∧ (∀ b, K b ⊆ L b) ∧ polynomialInProof_2 F T y K ≤ s ∧ ∑ b, sinInProof (K b) ≤ m := by
  choose K hK valuationAlgebraMap_5 using fun b => PosIsBoundedTheory.isCompactGtFilter (hyperfilter ℕ) (hL b).2.1 (fun i => subringInProof_43 i b) fun i =>
    ⟨(hKs i b).1, (hKs i b).2.1, (hKs i b).2.2.1, hsub i b⟩
  refine ⟨K, fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1, (hK b).2.2.2.trans (hL b).2.2.2⟩,
    fun b => (hK b).2.2.2, ?_, ?_⟩
  · choose Ψ hΨ hvalImpl using fun i => existsMatrixIsUnit F h0 hy (hKs i)
    refine (sBound_18 F (T := T) (K := K) hy (hyperfilter ℕ) Ψ (fun i => (hΨ i).1)
      (fun b A _ _ pos hp ε hε => ?_) (subsetConvexHull y) (s := s) fun ε hε => (addBound_258 hε).mono fun i hi => by
        linarith [hvalImpl i, hs i]).elim fun ψ hψ => (polynomialBound_20 F hψ.1).trans hψ.2
    have hc : 0 < Real.pi + Fintype.card A := by positivity
    filter_upwards [valuationAlgebraMap_5 b _ (div_pos hε hc)] with i hi
    choose q hq hd using fun a => hi.1 _ (hp a)
    have h1 := PosIsBoundedTheory.posBound_7 hy (hΨ i).1 b pos (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hd
    have h2 := (hΨ i).2 b A (fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩) hq
    have h3 := addBound_43 (hK b).2.1.isBounded (div_pos hε hc).le hi.2
    have h4 := mul_div_cancel₀ ε hc.ne'
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc : 0 < 1 + Fintype.card B * Real.pi := by positivity
    have hδ := div_pos hε hc
    obtain ⟨i, hi, hDistIdentity_7⟩ := ((addBound_258 hδ).and (eventually_all.2 fun b => valuationAlgebraMap_5 b _ hδ)).exists
    have h1 := sum_le_sum fun b (_ : b ∈ univ) => addBound_43 (hKs i b).2.1.isBounded hδ.le (hDistIdentity_7 b).1
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 := mul_div_cancel₀ ε hc.ne'
    linarith [hm i]

private theorem sumBound_104 : ∃ K : B → Set EuclideanPlane, IsCompactConvexCondition (zModGtAdd y) K ∧
    polynomialInProof_2 F T y K ≤ polynomialInProof_2 F T y (fun _ => zModGtAdd y) ∧ ∀ K' : B → Set EuclideanPlane, IsCompactConvexCondition (zModGtAdd y) K' →
      polynomialInProof_2 F T y K' ≤ polynomialInProof_2 F T y (fun _ => zModGtAdd y) → ∑ b, sinInProof (K b) ≤ ∑ b, sinInProof (K' b) := by
  have hV := notNonemptyIffSubsingleton hy
  let D : Set ℝ := {r | ∃ K : B → Set EuclideanPlane, IsCompactConvexCondition (zModGtAdd y) K ∧
    polynomialInProof_2 F T y K ≤ polynomialInProof_2 F T y (fun _ => zModGtAdd y) ∧ r = ∑ b, sinInProof (K b)}
  have hNeInProof : D.Nonempty := ⟨_, _, rangeNonemptyMonoGt, le_rfl, rfl⟩
  have hbdd : BddBelow D := ⟨0, by
    rintro _ ⟨K, hK, -, rfl⟩
    exact sum_nonneg fun b _ => valueNonneg_37 (hK b).2.1.isBounded⟩
  choose r hr hlt using fun i : ℕ => exists_lt_of_csInf_lt hNeInProof
    (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose subringInProof_43 hKs hΦ hsum using hr
  obtain ⟨K, hK, -, hAdjoinBoundIdentity, hKV⟩ := polynomialLeSum_3 F h0 hy rangeNonemptyMonoGt subringInProof_43 hKs (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le)) fun i => hsum i ▸ (hlt i).le
  exact ⟨K, hK, hAdjoinBoundIdentity, fun K' hK' h => hKV.trans (csInf_le hbdd ⟨K', hK', h, rfl⟩)⟩

theorem polynomialBound_18 : ∃ K : B → Set EuclideanPlane, IsCompactConvexCondition (zModGtAdd y) K ∧
    polynomialInProof_2 F T y K = polynomialInProof_2 F T y (fun _ => zModGtAdd y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set EuclideanPlane,
      IsCompactConvexCondition (zModGtAdd y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (sinInProof (K b) - sinInProof (K' b)) →
      polynomialInProof_2 F T y K + θ ≤ polynomialInProof_2 F T y K' := by
  have hV := notNonemptyIffSubsingleton hy
  obtain ⟨K, hK, hΦ, hIsLeastSubsetS⟩ := sumBound_104 F h0 hy
  refine ⟨K, hK, hΦ.antisymm (polynomialBound_12 F h0 hy hK rangeNonemptyMonoGt fun b => (hK b).2.2.2), fun δ hδ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose subringInProof_43 hKs hsub hdefImpl hlt using fun i : ℕ => hcon _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K', hK', -, latticeInProof_18, hV'⟩ := polynomialLeSum_3 F h0 hy hK subringInProof_43 hKs hsub (fun i => (hlt i).le)
    (m := ∑ b, sinInProof (K b) - δ) fun i => by
      have h := hdefImpl i
      rw [sum_sub_distrib] at h
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [hIsLeastSubsetS K' hK' (latticeInProof_18.trans hΦ)]

private theorem posLeAdd {K P : B → Set EuclideanPlane} (hK : IsCompactConvexCondition (zModGtAdd y) K) {c : B → EuclideanPlane} (hc : ∀ b, c b ∈ K b)
    {C τ η : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      NodePolynomialCondition F.toTensorValuation (T.finrankEqSubmodule n) y node (c ∘ node) (n * C) 0) (inlInProof_57 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hη : 0 < η)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, PosIsBoundedTheory.restrictImpl_2 (c b) τ '' K b ⊆ P b) :
    ∃ ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y), ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id ∧
      ψ.val T (subsetConvexHull y) ≤ (1 - τ) * polynomialInProof_2 F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → zModGtAdd y), (∀ a, (pos a : EuclideanPlane) ∈ P b) →
        ψ.I b pos ≤ sinInProof (P b) + η := by
  classical
  obtain ⟨matrixInProof_953, hEvalEqZero_2, hvalImpl⟩ := existsMatrixIsUnit F h0 hy hK
  choose S hS hSK hV using fun b => subBound_15 (hK b).2.1.isBounded (hK b).1 hη
  have hmem : ∀ a : Σ b, S b, (a.2 : EuclideanPlane) ∈ K a.1 := fun a => hSK a.1 a.2.2
  let elimPos_10 : (Σ b, S b) → zModGtAdd y := fun a => ⟨a.2, (hK a.1).2.2.2 (hmem a)⟩
  let pos₁ : (Σ b, S b) → zModGtAdd y := fun a => ⟨PosIsBoundedTheory.restrictImpl_2 (c a.1) τ a.2,
    (hK a.1).2.2.2 ((hK a.1).2.2.1 (hmem a) (hc a.1) (sub_nonneg.2 hτ1) inlInProof_57 (sub_add_cancel 1 τ))⟩
  obtain ⟨ψ, hψ, hle, hI⟩ := subtypeLeNode F h0 hy Sigma.fst pos₁ (s := (1 - τ) * polynomialInProof_2 F T y K + τ * C)
    (r := fun b => (1 - τ) * sinInProof (K b)) fun n => by
      have h := PosIsBoundedTheory.nodeGtAdd (hEvalEqZero_2.subtypeGt F hy (PosIsBoundedTheory.valueNeZero_8 h0 n) (subsetConvexHull y) Sigma.fst elimPos_10 hmem)
        (hC _ Sigma.fst n) inlInProof_57 hτ1
      rw [matrixInProof_953.pow, hvalImpl, mul_left_comm, mul_left_comm τ, ← mul_add] at h
      simpa only [Pi.zero_apply, mul_zero, add_zero] using! h
  refine ⟨ψ, hψ, hle, fun b A _ _ pos hp => ?_⟩
  have hNeInProof : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, _, (hS b).choose_spec⟩, rfl⟩⟩
  have hrange : Set.range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => pos₁ a) =
      PosIsBoundedTheory.restrictImpl_2 (c b) τ '' S b := Set.ext fun p =>
    ⟨fun ⟨⟨⟨_, q⟩, rfl⟩, h⟩ => ⟨q, q.2, h⟩, fun ⟨q, hq, h⟩ => ⟨⟨⟨b, q, hq⟩, rfl⟩, h⟩⟩
  have hHKIdentity := PosIsBoundedTheory.posBound_6 hy hψ b (hP b) pos hp (fun a : {a : Σ b, S b // a.1 = b} => pos₁ a)
    fun a => hKP b (Set.image_mono (hSK b) (hrange.le ⟨a, rfl⟩))
  rw [hrange, PosIsBoundedTheory.restrictEqMul (S b).finite_toSet.isBounded (hS b) _ hτ1] at hHKIdentity
  nlinarith [hI b, hV b, mul_nonneg inlInProof_57 hη.le]

private theorem polynomialBound_24 {K P : B → Set EuclideanPlane} (hK : IsCompactConvexCondition (zModGtAdd y) K) {c : B → EuclideanPlane} (hc : ∀ b, c b ∈ K b)
    {C τ : ℝ} (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      NodePolynomialCondition F.toTensorValuation (T.finrankEqSubmodule n) y node (c ∘ node) (n * C) 0) (inlInProof_57 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, PosIsBoundedTheory.restrictImpl_2 (c b) τ '' K b ⊆ P b) :
    polynomialInProof_2 F T y P ≤ (1 - τ) * polynomialInProof_2 F T y K + τ * C := by
  choose Ψ hΨ hvalImpl hI using fun i : ℕ =>
    posLeAdd F h0 hy hK hc hC inlInProof_57 hτ1 (Nat.one_div_pos_of_nat (n := i)) hP hKP
  obtain ⟨ψ, hψ, hle⟩ := sBound_18 F (T := T) (K := P) hy (hyperfilter ℕ) Ψ hΨ
    (fun b A _ _ pos hp ε hε => (addBound_258 hε).mono fun i hi => by linarith [hI i b A pos hp])
    (subsetConvexHull y) fun ε hε => Eventually.of_forall fun i => (hvalImpl i).trans (le_add_of_nonneg_right hε.le)
  exact (polynomialBound_20 F hψ).trans hle

theorem polynomialBound_21 {K : B → Set EuclideanPlane} (hK : IsCompactConvexCondition (zModGtAdd y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset EuclideanPlane, (∀ b, (S b).Nonempty ∧ (S b : Set EuclideanPlane) ⊆ K b) ∧
      polynomialInProof_2 F T y (fun b => convexHull ℝ (S b : Set EuclideanPlane)) ≤ polynomialInProof_2 F T y K + ε := by
  choose c hc aevalEqEvalEval using fun b => PosIsBoundedTheory.restrictInclusion (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, hC0Impl, hC⟩ := PosIsBoundedTheory.existsNode F.toTensorValuation T y c
  have hValueNonneg_48 : 0 < C + ε := by positivity
  have inlInProof_57 : 0 < ε / (C + ε) := div_pos hε hValueNonneg_48
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one hValueNonneg_48).2 (le_add_of_nonneg_left hC0Impl)
  choose S hS hSK derivationInProof_134 using fun b => aevalEqEvalEval b _ inlInProof_57 hτ1
  refine ⟨S, fun b => ⟨hS b, hSK b⟩, (polynomialBound_24 F h0 hy hK hc hC inlInProof_57.le hτ1
    (fun b => isBounded_convexHull.2 (S b).finite_toSet.isBounded) derivationInProof_134).trans ?_⟩
  obtain ⟨ψ, -, hvalImpl⟩ := existsMatrixIsUnit F h0 hy hK
  have hΦ : 0 ≤ polynomialInProof_2 F T y K := hvalImpl ▸ ψ.valueNonneg_3 _ _
  have mvPowerSeries_49 := div_mul_cancel₀ ε hValueNonneg_48.ne'
  nlinarith [mul_nonneg inlInProof_57.le hΦ, mul_pos inlInProof_57 hε]
end

end ArithmeticProofFramework.FlatRealization
