module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory

open Classical in
def adjoinEqTop (p : Prop) : ℚ := if p then 1 else 0

section ind
variable {p q : Prop}

theorem oneIdentity_2 (h : p) : adjoinEqTop p = 1 := ite_eq_left h
theorem valueEqZero_9 (h : ¬p) : adjoinEqTop p = 0 := ite_eq_right h
@[simp] theorem oneIdentity_4 : adjoinEqTop True = 1 := oneIdentity_2 trivial
@[simp] theorem valueEqZero_75 : adjoinEqTop False = 0 := valueEqZero_9 id
theorem propextExactsEq (h : p ↔ q) : adjoinEqTop p = adjoinEqTop q := by rw [propext h]
theorem exactsOneIdentityEq [Decidable p] : adjoinEqTop p = if p then 1 else 0 := by
  split_ifs with h
  exacts [oneIdentity_2 h, valueEqZero_9 h]
theorem equivalenceInProof (h : adjoinEqTop p ≠ 0) : p := by_contra fun hp => h (valueEqZero_9 hp)

theorem submoduleEqMul : adjoinEqTop (p ∧ q) = adjoinEqTop p * adjoinEqTop q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem prodIdentity {ι : Type} [Fintype ι] (r : ι → Prop) : ∏ i, adjoinEqTop (r i) = adjoinEqTop (∀ i, r i) := by
  by_cases h : ∀ i, r i
  · rw [oneIdentity_2 h, prod_eq_one fun i _ => oneIdentity_2 (h i)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [valueEqZero_9 h, prod_eq_zero (mem_univ i) (valueEqZero_9 hi)]

theorem sumIdentity_95 {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, adjoinEqTop (i = a) * g i = g a := by
  rw [Fintype.sum_eq_single a fun i hi => by rw [valueEqZero_9 hi, zero_mul], oneIdentity_2 rfl, one_mul]

theorem sumIdentity_97 {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, adjoinEqTop (a = i) * g i = g a := by
  simp only [eq_comm (a := a), sumIdentity_95]

end ind

variable {P H H' Y Y' Y'' : Type} {X X' : P → Type} [Fintype P] [DecidableEq P] [Fintype H] [Fintype H']

def mvPowerSeriesDvdDiagonal (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (x : ∀ p, X p) : ℚ := ∑ h, c h * ∏ p, f p h (x p)

omit [Fintype H] in
def Loc [Fintype Y] (S : H → Prop) (f' : H → Y' → ℚ) (f : H → Y → ℚ) : Prop :=
  ∃ L : Y' → Y → ℚ, ∀ h, S h → ∀ y', f' h y' = ∑ y, L y' y * f h y

section loc
omit [Fintype H]
variable [Fintype Y] {S : H → Prop} {f' : H → Y' → ℚ} {f : H → Y → ℚ}

theorem Loc.mprInProof {τ : Type} [Fintype τ] (a : Y' → τ → ℚ) (r : Y' → τ → Y)
    (h : ∀ h, S h → ∀ y', f' h y' = ∑ i, a y' i * f h (r y' i)) : Loc S f' f := by
  refine ⟨fun y' y => ∑ i, adjoinEqTop (y = r y' i) * a y' i, fun k hk y' => ?_⟩
  simp only [h k hk, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (sumIdentity_95 (r y' i) fun y => a y' i * f k y).symm

theorem Loc.subst (a : Y' → ℚ) (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = a y' * f h (r y')) : Loc S f' f :=
  Loc.mprInProof (τ := Unit) (fun y' _ => a y') (fun y' _ => r y') fun k hk y' => by simp [h k hk]

theorem Loc.locInProof_11 (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = f h (r y')) : Loc S f' f :=
  Loc.subst (fun _ => 1) r fun k hk y' => by rw [h k hk, one_mul]

theorem Loc.locInProof_2 {Φ : Type} [Fintype Φ] (φ : H → Φ) (σ : Φ → Y) (G : Y' → Φ → ℚ)
    (hf : ∀ h, S h → ∀ k, f h (σ k) = adjoinEqTop (k = φ h)) (hf' : ∀ h, S h → ∀ y', f' h y' = G y' (φ h)) : Loc S f' f :=
  Loc.mprInProof G (fun _ => σ) fun h hh y' => by
    simp only [hf h hh, hf' h hh, mul_comm (G y' _), sumIdentity_95]

theorem Loc.locInProof_19 {R : Y → Y → Prop} (hR : Equivalence R) (φ : H → Y) (G : Y → Y' → ℚ)
    (hG : ∀ a b, R a b → G a = G b) (hf : ∀ h, S h → ∀ y, f h y = adjoinEqTop (R y (φ h)))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G (φ h) y') : Loc S f' f := by
  let rep : Y → Y := fun y => (Quotient.mk ⟨R, hR⟩ y).out
  have hrep : ∀ y, R (rep y) y := fun y => Quotient.mk_out (s := ⟨R, hR⟩) y
  have hcongrImpl : ∀ a b, R a b → rep a = rep b := fun a b h => congrArg Quotient.out (Quotient.sound (s := ⟨R, hR⟩) h)
  refine ⟨fun y' y => G y y' * adjoinEqTop (y = rep y), fun h hh y' => ?_⟩
  rw [hf' h hh, ← hG _ _ (hrep (φ h)), ← sumIdentity_95 (rep (φ h)) fun y => G y y']
  refine sum_congr rfl fun y _ => ?_
  rw [hf h hh, mul_assoc, ← submoduleEqMul, mul_comm]
  congr 1
  refine propextExactsEq ⟨fun e => ?_, fun ⟨e, r⟩ => e.trans (hcongrImpl _ _ r)⟩
  rw [e]
  exact ⟨(hcongrImpl _ _ (hrep _)).symm, hrep _⟩

end loc

theorem mulSumSumComm [∀ p, Fintype (X p)] {c' : H' → ℚ} {f' : ∀ p, H' → X' p → ℚ} {c : H → ℚ} {f : ∀ p, H → X p → ℚ}
    (e : H' ≃ H) (hc : ∀ h, c' h = c (e h)) (hf : ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    IsRationalTensorRestriction (mvPowerSeriesDvdDiagonal c' f') (mvPowerSeriesDvdDiagonal c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [applyTensorMaps, mvPowerSeriesDvdDiagonal, mul_sum]
  rw [sum_comm, ← e.sum_comp]
  refine sum_congr rfl fun h _ => ?_
  rw [← hc]
  by_cases h0 : c' h = 0
  · simp [h0]
  simp only [hL _ h h0]
  rw [prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  exact sum_congr rfl fun y _ => by rw [prod_mul_distrib]; ring

omit [DecidableEq P] in
theorem mulIdentity_84 (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (c' : H' → ℚ) (f' : ∀ p, H' → X' p → ℚ) :
    tensorKroneckerProduct (mvPowerSeriesDvdDiagonal c f) (mvPowerSeriesDvdDiagonal c' f') =
      mvPowerSeriesDvdDiagonal (fun h : H × H' => c h.1 * c' h.2) fun p h x => f p h.1 x.1 * f' p h.2 x.2 := by
  funext x
  simp only [tensorKroneckerProduct, mvPowerSeriesDvdDiagonal, Fintype.sum_prod_type, sum_mul_sum, prod_mul_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
theorem integralEqProd {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Fintype (H i)] {X : ι → P → Type}
    (f : ∀ i p, H i → X i p → ℚ) :
    integralInProof (fun i => mvPowerSeriesDvdDiagonal (fun _ => 1) (f i)) =
      mvPowerSeriesDvdDiagonal (fun _ : ∀ i, H i => 1) fun p h (x : ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext x
  simp only [integralInProof, mvPowerSeriesDvdDiagonal, one_mul]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm

omit [Fintype P] in
theorem rangeIdentity_20 (F : Flat) (y : P → EuclideanPlane) (S : Finset P) : F.g (fun v : S => y v) = sinInProof (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h0 : sinInProof ∅ = 0 := le_antisymm (valueEqZero_55 0 ▸ eqEmptyOrNonemptyValueNonnegLe (Set.empty_subset _) Bornology.isBounded_singleton)
      (valueNonneg_37 Bornology.isBounded_empty)
    rw [TensorValuation.g, F.const _ _ fun u => absurd u.2 (notMem_empty _)]
    simp [h0]
  · have := hS.to_subtype
    rw [F.vleftIdentity, vleftEqRange, Set.image_eq_range]
    rfl

def famBox_2 (A : Type) [Fintype A] (S : Finset P) : (P → A) → ℚ :=
  mvPowerSeriesDvdDiagonal (fun _ : A => 1) fun p l x => adjoinEqTop (p ∈ S → x = l)

omit [DecidableEq P] in
theorem matrixEqFamBox {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (S : Finset P) :
    ∃ c : ℚ, c ≠ 0 ∧ famBox_2 A S = c • equalityTensor S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact ⟨Fintype.card A, by simp, funext fun x => by simp [famBox_2, mvPowerSeriesDvdDiagonal, equalityTensor]⟩
  refine ⟨1, one_ne_zero, funext fun x => ?_⟩
  simp only [famBox_2, mvPowerSeriesDvdDiagonal, one_mul, prodIdentity, one_smul, equalityTensor, ← exactsOneIdentityEq]
  rw [Fintype.sum_eq_single (x u) fun l hl => valueEqZero_9 fun h => hl (h u hu).symm]
  exact propextExactsEq ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm, fun h p hp => h p hp u hu⟩

theorem famBoxNeZero {A : Type} [Fintype A] [Nonempty A] (S : Finset P) : famBox_2 A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := matrixEqFamBox (A := A) S
  rw [h]
  exact smul_ne_zero hc (neIffArbitrary S)

theorem polynomialEqLog_3 (F : Flat) {A : Type} [Fintype A] [Nonempty A] (S : Finset P) (y : P → EuclideanPlane) :
    F.val (labelledTensor (famBox_2 A S) y) = sinInProof (y '' S) * Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := matrixEqFamBox (A := A) S
  rw [h, F.smul hc, F.logCard_2, rangeIdentity_20]

omit [Fintype P] [DecidableEq P] in
def DistCondition_5 {N : Type} {L : N → Type} (S : N → Finset P) (p : P) (x l : ∀ n, L n) : Prop := ∀ n, p ∈ S n → x n = l n

omit [Fintype P] [DecidableEq P] in
theorem equivalenceDistCondition {N : Type} {L : N → Type} (S : N → Finset P) (p : P) :
    Equivalence (DistCondition_5 (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n m => (h n m).symm, fun h k n m => (h n m).trans (k n m)⟩

theorem equivalenceGt {R : Y → Y → Prop} {R' : Y' → Y' → Prop} (h : Equivalence R) (h' : Equivalence R') :
    Equivalence fun a b : Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun k => ⟨h.symm k.1, h'.symm k.2⟩,
    fun k l => ⟨h.trans k.1 l.1, h'.trans k.2 l.2⟩⟩

section inlGt
variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Type) [∀ n, Fintype (L n)] (S : N → Finset P)

def inlGt : (P → ∀ n, L n) → ℚ := mvPowerSeriesDvdDiagonal (fun _ : ∀ n, L n => 1) fun p l x => adjoinEqTop (DistCondition_5 S p x l)

omit [DecidableEq P] in
theorem inlGtEqIntegral : inlGt L S = integralInProof (X := fun n (_ : P) => L n) fun n => famBox_2 (L n) (S n) := by
  simp only [famBox_2, integralEqProd, prodIdentity, inlGt, DistCondition_5]

variable [∀ n, Nonempty (L n)]

theorem inlGtNeZero : inlGt L S ≠ 0 := inlGtEqIntegral L S ▸ integralNeZero fun n => famBoxNeZero (S n)

theorem polynomialEqLog (F : Flat) (y : P → EuclideanPlane) :
    F.val (labelledTensor (inlGt L S) y) = ∑ n, sinInProof (y '' S n) * Real.log (Fintype.card (L n)) := by
  rw [inlGtEqIntegral, F.integralInProof _ fun n => famBoxNeZero (S n)]
  simp only [polynomialEqLog_3]

end inlGt

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
