module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.SumEqSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.ExpBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.RangeLeMul

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
open Flat (Vleft)

def mvPolynomialPolynomial (δ : ℝ) : EuclideanPlane := !₂[-δ, 0]

def expNonneg_7 (δ : ℝ) : Fin 2 → EuclideanPlane := ![mvPolynomialPolynomial δ, mvPolynomialPolynomial δ + !₂[0, 1]]

def rangeMemNonunits : Fin 2 → EuclideanPlane := ![0, 0 + !₂[0, 1]]

private theorem zeroAddEq : rangeMemNonunits = ![0, !₂[0, 1]] := by rw [rangeMemNonunits, zero_add]

private theorem finCasesEq_8 (δ : ℝ) : expNonneg_7 δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  simp only [expNonneg_7, mvPolynomialPolynomial]
  congr 2
  ext i
  fin_cases i <;> simp

private theorem vleftIdentity_11 {δ : ℝ} (hδ : 0 ≤ δ) : Vleft (Sum.elim rangeMemNonunits (expNonneg_7 δ)) - Vleft rangeMemNonunits = δ := by
  have h0 : (0 : EuclideanPlane) = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp
  have hr : Set.range (Sum.elim rangeMemNonunits (expNonneg_7 δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0, 1]] := by
    rw [Set.Sum.elim_range, zeroAddEq, finCasesEq_8, h0]
    ext p
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    tauto
  rw [vleftIdentity_2 _ _ hr, vleftEqPow (by linarith) (by linarith) zero_le_one, zeroAddEq, vleftEqDist,
    dist_zero_left, SinCosTheory.normEqPow]
  simp
  ring

private theorem vleftBound_7 {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → EuclideanPlane) {u v : V} (hu : y u = 0)
    (hvImpl : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ Vleft (Sum.elim y (expNonneg_7 δ)) - Vleft y := by
  have : Nonempty V := ⟨u⟩
  rw [zero_add] at hvImpl
  conv_lhs => rw [← vleftIdentity_11 hδ]
  simp only [vleftEqRange]
  refine SinCosTheory.subBound_13 (SinCosTheory.isBoundedRange _) (SinCosTheory.isBoundedRange _) (SinCosTheory.isBoundedRange _)
    (SinCosTheory.isBoundedRange _) fun θ => ?_
  have hmono : valueEqZero_7 (Set.range y) θ ≤ valueEqZero_7 (Set.range (Sum.elim y (expNonneg_7 δ))) θ :=
    SinCosTheory.rangeLeC fun w => SinCosTheory.cosSinLeRange (Sum.elim y (expNonneg_7 δ)) (.inl w) θ
  have edgeInProof_7 : valueEqZero_7 (Set.range rangeMemNonunits) θ = max (cosSin θ 0) (cosSin θ !₂[0, 1]) := by rw [zeroAddEq, SinCosTheory.rangeEqMax]
  rcases le_total 0 (Real.cos θ) with hc | hc
  · have : valueEqZero_7 (Set.range (Sum.elim rangeMemNonunits (expNonneg_7 δ))) θ ≤ valueEqZero_7 (Set.range rangeMemNonunits) θ := by
      refine SinCosTheory.rangeLeC ?_
      rintro (i | i)
      · exact SinCosTheory.cosSinLeRange rangeMemNonunits i θ
      · rw [edgeInProof_7, finCasesEq_8]
        have hneg := mul_nonneg hδ hc
        fin_cases i <;> exact SinCosTheory.cosSinLeMax (by simpa using hneg) (by simp) (by simp)
    linarith
  · have h1 : valueEqZero_7 (Set.range y) θ ≤ valueEqZero_7 (Set.range rangeMemNonunits) θ := edgeInProof_7 ▸ SinCosTheory.rangeLeC fun w =>
      SinCosTheory.cosSinLeMax (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2
    have h2 : valueEqZero_7 (Set.range (Sum.elim rangeMemNonunits (expNonneg_7 δ))) θ ≤ valueEqZero_7 (Set.range (Sum.elim y (expNonneg_7 δ))) θ := by
      refine SinCosTheory.rangeLeC ?_
      rintro (i | i)
      · rw [zeroAddEq]
        fin_cases i
        exacts [hu ▸ SinCosTheory.cosSinLeRange (Sum.elim y (expNonneg_7 δ)) (.inl u) θ,
          hvImpl ▸ SinCosTheory.cosSinLeRange (Sum.elim y (expNonneg_7 δ)) (.inl v) θ]
      · exact SinCosTheory.cosSinLeRange (Sum.elim y (expNonneg_7 δ)) (.inr i) θ
    linarith

private theorem vleftIdentity_9 {δ : ℝ} (hδ : 0 ≤ δ) (t : EuclideanPlane) :
    Vleft (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => mvPolynomialPolynomial δ + t) - Vleft (fun _ : Unit => 0 + t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => mvPolynomialPolynomial δ + t) = Set.range ![0 + t, mvPolynomialPolynomial δ + t] := by
    rw [Set.Sum.elim_range, Set.range_const, Set.range_const, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty]
  rw [vleftIdentity_2 _ _ hr, vleftEqDist, vleftEqZero, dist_add_right, dist_zero_left, SinCosTheory.normEqPow]
  simp [mvPolynomialPolynomial, Real.sqrt_sq hδ]

private theorem segmentMembership_2 {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : EuclideanPlane) ∈ segment ℝ (mvPolynomialPolynomial δ) !₂[x, 0] := by
  have hpos : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i
  fin_cases i
  · simp [mvPolynomialPolynomial]; ring
  · simp [mvPolynomialPolynomial]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def axImpl (x : Fin q → ℝ) (r : Fin q) : EuclideanPlane := !₂[x r, 0]

abbrev adjoinIdentity_12 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : kroneckerMapTraceEnd :=
  adjoinIdentity 1 (fun k => recElim n p₀ (axImpl (z k)) (d k)) (fun i => recElim n p₀ (axImpl (x i)) (c i)) m

abbrev adjoinIdentity_14 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × CMFieldPropertiesLogCastSuccFinSum n → ∀ v, (adjoinIdentity_12 n m p₀ z d x c).X v :=
  adjoinIdentity_6 1 m (fun k => recElim_3 p₀ (axImpl (z k)) (d k)) fun i => recElim_3 p₀ (axImpl (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem adjoinIdentityGt_3 (p₀ : EuclideanPlane) : HaveIPropDecidableCondition (adjoinIdentity_12 n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (adjoinIdentity_14 n m p₀ z d x c) :=
  adjoinIdentityGt 1 m (fun _ => recElim_2 _ _ _) fun _ => recElim_2 _ _ _

theorem adjoinIdentityEqLog (p₀ : EuclideanPlane) (σ) : (adjoinIdentity_12 n m p₀ z d x c).supportLeUniv (adjoinIdentity_14 n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)) := by
  rw [adjoinIdentityEqInl, recElimEqC, recElimEqC]

private theorem recIdentity_4 {A : Type} {a : ι → mvPolynomialMatrix A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : recInProof_7 a ψ (i, ω) l = recInProof_7 a ψ (i', ω') l := by rw [hi, hω]

abbrev adjoinIdentity_23 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : kroneckerMapTraceEnd :=
  ext (adjoinIdentity_12 n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (adjoinIdentity_14 n m 0 z d x c) Prod.snd (expNonneg_7 δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (CMFieldPropertiesLogCastSuccFinSum n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem adjoinIdentityBound_10 {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ} (hG : 0 < G) :
    (adjoinIdentity_12 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)) / G) ≤
      (adjoinIdentity_23 n m δ z d x c).ex F G := by
  have hC := HaveIPropDecidableCondition.expBound_61 F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (μ := fun σ : κ × ι => m σ.1 σ.2)
    (adjoinIdentityGt_3 (n := n) m z d x c 0) ?_ ?_ (.inr none)
    ((labConditionGtLab 1 m (lab := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2)
    (expNonneg_7 δ) hG
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (kroneckerMapTraceEnd.valueNonneg_16 F G _)) hC
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)) hG.le
    refine vleftBound_7 hδ _ (u := .inr none) (v := .inl none) rfl rfl ?_
    have top : ∀ p : EuclideanPlane, 0 ≤ p 0 → p 1 = 0 → let p' : EuclideanPlane := p + !₂[0, 1]; 0 ≤ p' 0 ∧ 0 ≤ p' 1 ∧ p' 1 ≤ 1 :=
      fun p h0 h1 => by simp [h0, h1]
    have low : ∀ p : EuclideanPlane, 0 ≤ p 0 → p 1 = 0 → 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := fun p h0 h1 => by simp [h0, h1]
    rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩)
    exacts [top 0 le_rfl rfl, top 0 le_rfl rfl, top _ (hz k r) rfl, low 0 le_rfl rfl, low 0 le_rfl rfl,
      low _ (hx i r) rfl]
  · have hg : ∀ (g : ∀ r, Equiv.Perm (Fin (n r))) (p : Fin q → EuclideanPlane) (c : ℝ) l (ω ω' : CMFieldPropertiesLogCastSuccFinSum n),
        recElim_3 0 p c ω l = recElim_3 0 p c ω' l → recElim_3 0 p c (g • ω) l = recElim_3 0 p c (g • ω') l := by
      rintro g p c (_ | r) ω ω' h
      exacts [congrArg (g • · : CMFieldPropertiesLogCastSuccFinSum n → CMFieldPropertiesLogCastSuccFinSum n) h, congrArg (g r) h]
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ σ' h
    · exact h
    · exact recIdentity (ψ := fun k ω => recElim_3 (n := n) 0 (axImpl (z k)) (d k) (g • ω))
        (ψ' := fun k => recElim_3 (n := n) 0 (axImpl (z k)) (d k)) (j := k) (s := (σ.1.1, σ.2)) (s' := (σ'.1.1, σ'.2))
        (hg g _ _ l) h
    · exact h
    · exact recIdentity (ψ := fun i ω => recElim_3 (n := n) 0 (axImpl (x i)) (c i) (g • ω))
        (ψ' := fun i => recElim_3 (n := n) 0 (axImpl (x i)) (c i)) (j := i) (s := (σ.1.2, σ.2)) (s' := (σ'.1.2, σ'.2))
        (hg g _ _ l) h
  · have hzeroImpl : ∀ {X : Type} (o o' : Option X), o.elim (0 : ℝ) (fun _ => 0) = o'.elim 0 fun _ => 0 := by
      rintro X (_ | _) (_ | _) <;> rfl
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ
    exacts [rfl, hzeroImpl _ _, rfl, hzeroImpl _ _]

theorem adjoinIdentityBound_11 [Nonempty (CMFieldPropertiesLogCastSuccFinSum n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (adjoinIdentity_23 n m δ z d x c).ex F G ≤
      (adjoinIdentity_12 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)) / G) := by
  have h := (adjoinIdentityGt_3 (n := n) m z d x c 0).labLeExp F Prod.snd rangeMemNonunits ?_ (expNonneg_7 δ) hG
  · rwa [vleftIdentity_11 hδ] at h
  · intro u
    fin_cases u
    · exact (labConditionGtLab 1 m (lab := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2
    · exact (labConditionGtLab_2 1 m (lab := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev recElim_5 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : mvPolynomialMatrix (CMFieldPropertiesLogCastSuccFinSum n) :=
  (recElim n (mvPolynomialPolynomial δ) (axImpl x) c).labGtRec (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev recElim_4 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : CMFieldPropertiesLogCastSuccFinSum n → ∀ l, (recElim_5 n δ x c).X l :=
  lab_8 (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (recElim_3 (mvPolynomialPolynomial δ) (axImpl x) c)

theorem zXConditionRefl [Nonempty (CMFieldPropertiesLogCastSuccFinSum n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r) (c : ℝ) :
    (recElim_5 n δ x c).LabConvexHullCondition (recElim n (mvPolynomialPolynomial δ) (axImpl x) c) := by
  obtain ⟨dimInProof_29⟩ := ‹Nonempty (CMFieldPropertiesLogCastSuccFinSum n)›
  refine ⟨Fin q, inferInstance, _, inferInstance, _, _, mvPolynomialMatrix.ZXCondition.reflImpl _, fun r => ⟨{none, some r},
    Option.rec (fun ω => ω r) fun r' v => Function.update dimInProof_29 r' v r, ?_, fun ω y hy => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (segmentMembership_2 hδ (hx r))
    exacts [⟨none, .inl rfl, rfl⟩, ⟨some r, .inr rfl, rfl⟩]
  · obtain rfl := (recElim_2 _ _ _).eq hy
    rintro _ (rfl | rfl)
    exacts [rfl, Function.update_self r _ dimInProof_29]

theorem adjoinIdentityLeExp_2 [Nonempty (CMFieldPropertiesLogCastSuccFinSum n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (adjoinIdentity_23 n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (adjoinIdentity_12 n m (mvPolynomialPolynomial δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let χ := fun k => recElim_4 n δ (z k) (d k - e)
  let ψ := fun i => recElim_4 n δ (x i) (c i - e)
  let χ₀ := fun k => recElim_3 (n := n) 0 (axImpl (z k)) (d k)
  let matrixInProof_953 := fun i => recElim_3 (n := n) 0 (axImpl (x i)) (c i)
  have hM := adjoinIdentityGt 1 m (χ := χ) (ψ := ψ) (fun _ => (recElim_2 _ _ _).labGtRec _ _ _)
    fun _ => (recElim_2 _ _ _).labGtRec _ _ _
  refine ((lab_4 _ _).sumLeCard hM ?_ (fun σ => ?_) F hG).trans (mul_le_mul_of_nonneg_left
    (expIdentityMulLeMulOfNonnegLeftLe F hG (fun k => zXConditionRefl hδ (hz k) _) (fun i => zXConditionRefl hδ (hx i) _) m)
    (Real.exp_nonneg _))
  · rintro (((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) | u)
    · exact fun _ _ h => h (.inl none) rfl
    · intro σ σ' h
      have hk : σ.1.1 = σ'.1.1 := h (.inl none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (iIdentity_4 (ψ := χ) (h (.inl (some ⟨σ.1.1, .inr r⟩)) rfl)).2
      exact recIdentity_4 χ₀ hk hω (some ⟨k, none⟩)
    · exact fun _ _ h => recIdentity (ψ := χ₀) (ψ' := χ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inl (some ⟨k, .inl (some r)⟩)) rfl)
    · exact fun _ _ h => h (.inr none) rfl
    · intro σ σ' h
      have hi : σ.1.2 = σ'.1.2 := h (.inr none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (iIdentity_4 (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inr r⟩)) rfl)).2
      exact recIdentity_4 matrixInProof_953 hi hω (some ⟨i, none⟩)
    · exact fun _ _ h => recIdentity (ψ := matrixInProof_953) (ψ' := ψ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inr (some ⟨i, .inl (some r)⟩)) rfl)
    · fin_cases u
      · exact fun σ _ h => (iIdentity_4 (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inl none⟩)) rfl)).2
      · exact fun σ _ h => (iIdentity_4 (ψ := χ) (h (.inl (some ⟨σ.1.1, .inl none⟩)) rfl)).2
  · rw [labIdentity_6, adjoinIdentityEqLog, adjoinIdentityEqInl, labEqInl_2, labEqInl_2, recElimEqC, recElimEqC]
    linarith

theorem adjoinIdentityLeExp_3 {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (adjoinIdentity_12 n m (mvPolynomialPolynomial δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((adjoinIdentity_23 n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let χ₀ := fun k => recElim_3 (n := n) 0 (axImpl (z k)) (d k)
  let matrixInProof_953 := fun i => recElim_3 (n := n) 0 (axImpl (x i)) (c i)
  let χ := fun k => recElim_3 (n := n) (mvPolynomialPolynomial δ) (axImpl (z k)) (d k - e)
  let ψ := fun i => recElim_3 (n := n) (mvPolynomialPolynomial δ) (axImpl (x i)) (c i - e)
  have h₁ := lab_4 (μ := fun σ => m σ.1.1 σ.1.2) (φ := adjoinIdentity_14 n m 0 z d x c) Prod.snd (expNonneg_7 δ)
  have h₂ := lab_4 (μ := fun σ => m σ.1.1 σ.1.2)
    (φ := lab_6 _ (fun σ => m σ.1.1 σ.1.2) (adjoinIdentity_14 n m 0 z d x c) Prod.snd (expNonneg_7 δ))
    (fun σ => some σ.1.2) fun _ : Unit => mvPolynomialPolynomial δ + 0
  have t₂ := h₁.labLeExp F (fun σ => some σ.1.2) (fun _ : Unit => 0 + 0)
    (fun _ _ _ h => congrArg some (h (.inl (.inr none)) (add_zero 0).symm)) (fun _ : Unit => mvPolynomialPolynomial δ + 0) hG
  have t₃ := h₂.labLeExp F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
    (fun _ _ _ h => congrArg some (h (.inl (.inl (.inl none))) rfl)) (fun _ : Unit => mvPolynomialPolynomial δ + !₂[0, 1]) hG
  rw [vleftIdentity_9 hδ] at t₂ t₃
  refine ((adjoinIdentityGt_3 m z _ x _ _).sumLeCard (lab_4 _ _) ?_ (fun σ => ?_) F hG).trans
    (mul_le_mul_of_nonneg_left (t₃.trans (mul_le_mul_of_nonneg_right t₂ (Real.exp_nonneg _))) (Real.exp_nonneg _))
  · rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) σ σ' h
    · exact h (.inl (.inl (.inl (.inl none)))) rfl
    · have hk : σ.1.1 = σ'.1.1 := Option.some.inj (h (.inr ()) rfl)
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 1))) rfl
      exact recIdentity_4 χ hk hω (some ⟨k, none⟩)
    · exact recIdentity (ψ := χ) (ψ' := χ₀) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inl (some ⟨k, some r⟩))))) rfl)
    · exact h (.inl (.inl (.inl (.inr none)))) rfl
    · have hi : σ.1.2 = σ'.1.2 := Option.some.inj (h (.inl (.inr ())) (add_zero _))
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 0))) rfl
      exact recIdentity_4 ψ hi hω (some ⟨i, none⟩)
    · exact recIdentity (ψ := ψ) (ψ' := matrixInProof_953) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inr (some ⟨i, some r⟩))))) rfl)
  · rw [labIdentity_6, labIdentity_6, labIdentity_6, adjoinIdentityEqLog, adjoinIdentityEqLog]
    linarith

theorem logCard_12 [Nonempty (CMFieldPropertiesLogCastSuccFinSum n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n))
    let L := (adjoinIdentity_12 n m (mvPolynomialPolynomial δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (adjoinIdentity_12 n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card (Option κ))))) ≤ H := by
  intro e L H
  have he : δ * Real.log (Fintype.card (CMFieldPropertiesLogCastSuccFinSum n)) / 1 = 2 * e / 1 := by simp only [e]; ring
  have h1 := (adjoinIdentityBound_10 F (n := n) m z d x c hδ.le hz hx one_pos).trans
    (adjoinIdentityLeExp_2 F m z d x c hδ hz hx e one_pos)
  have h2 := adjoinIdentityLeExp_3 F (n := n) m z d x c hδ.le e one_pos
  have h3 := adjoinIdentityBound_11 F (n := n) m z d x c hδ.le one_pos
  rw [he] at h1 h3
  refine ⟨le_of_mul_le_mul_right (h1.trans_eq (mul_comm _ _)) (Real.exp_pos _), ?_⟩
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
    (Real.exp_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans_eq ?_)
  rw [mul_assoc, mul_assoc, mul_left_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
