module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.InlInr
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.InsertUnionCondition

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : NodePosSigmaData B} (t : SignTypeValCondition D Z W) (T : FamImpl B Z W V X) (T₀ : FamImpl B Z₀ W₀ V X₀) (s : B → Finset Z₀)

variable (Z₀ W₀) in
abbrev Lst : Type := W₀ × (Z₀ → t.FrameCondition) × Option Z₀

def isLeftInProof_3 (D : NodePosSigmaData B) (b : B) (ι : Z₀) : Option Z₀ := if D.pt b = true then some ι else none

variable (Z₀ W₀) in
def sumLePow_3 (b : B) : Finset (Lst Z₀ W₀ t) := univ ×ˢ univ ×ˢ if D.pt b = true then univ else {none}

def polynomialMvPolynomial_10 : (∀ p, setoidMembership (fun v => X v × X₀ v) (fun _ : D.A => Lst Z₀ W₀ t) p) → ℚ :=
  ((T.kroneckerMapEqTrace T₀).famSetoidMembership D.node (sumLePow_3 Z₀ W₀ t)).fderivEqMul (fun b z => (t.u b (z.2.2.1 z.1.2) z.1.1, z.2.1))
    fun b z => t.θ b (z.2.2.1 z.1.2) z.1.1 * adjoinEqTop (z.1.2 ∈ s b) * adjoinEqTop (z.2.2.2 = isLeftInProof_3 D b z.1.2)

variable (X X₀ Z₀ W₀) in
abbrev IsLeftCarrier : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (B → Z₀ → t.FrameCondition)

def sizeZMod (h : IsLeftCarrier Z₀ W₀ X X₀ t) (b : B) : Lst Z₀ W₀ t := (h.1.2.2 b, h.2 b, isLeftInProof_3 D b (h.1.2.1 b))

def isLeftInProof_4 (h : IsLeftCarrier Z₀ W₀ X X₀ t) : ℚ :=
  adjoinEqTop (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    postInProof t T (fun b => h.2 b (h.1.2.1 b)) fun v => (h.1.1 v).1)

def lst_3 : ∀ p, IsLeftCarrier Z₀ W₀ X X₀ t → setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => Lst Z₀ W₀ t) p → ℚ
  | .inl v, h, x => adjoinEqTop (x = h.1.1 v)
  | .inr q, h, x => adjoinEqTop (q.isLeft → x = sizeZMod t h (mulEqZero D q))

def inlInProof_41 {Y : V → Type} {M : Type} : ∀ p : V ⊕ D.A,
    setoidMembership Y (fun _ : Q D => M) (Sum.map id Sum.inl p) → setoidMembership Y (fun _ : D.A => M) p
  | .inl _, x => x
  | .inr _, x => x

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem nodeEqInr {A M : Type} (node : A → B) (ArithmeticActionDenCondition : B → Finset M) (z : B → Z × M) (w : B → W)
    (x : ∀ p, setoidMembership X (fun _ : A => M) p) : T.famSetoidMembership node ArithmeticActionDenCondition z w x =
      adjoinEqTop ((∀ b, (z b).2 ∈ ArithmeticActionDenCondition b) ∧ ∀ a, x (.inr a) = (z (node a)).2) * T (fun b => (z b).1) w fun v => x (.inl v) := by
  rw [FamImpl.famSetoidMembership, adjoinEqTop, ite_mul, one_mul, zero_mul]
  congr

theorem lstEqInl (x : ∀ p, setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => Lst Z₀ W₀ t) p) :
    mvPowerSeriesDvdDiagonal (isLeftInProof_4 t T T₀ s) (lst_3 t) x = polynomialMvPolynomial_10 t T T₀ s fun p => inlInProof_41 p (x (Sum.map id Sum.inl p)) := by
  let e : ((B → Z₀) × (B → W₀)) × (B → Z₀ → t.FrameCondition) × (B → Z) → B → (Z × Z₀) × Lst Z₀ W₀ t :=
    fun k b => ((k.2.2 b, k.1.1 b), k.1.2 b, k.2.1 b, isLeftInProof_3 D b (k.1.1 b))
  have he : Function.Injective e := fun k k' h => by
    simp only [e, funext_iff, Prod.ext_iff] at h ⊢
    exact ⟨⟨fun b => (h b).1.2, fun b => (h b).2.1⟩, fun b => (h b).2.2.1, fun b => (h b).1.1⟩
  rw [polynomialMvPolynomial_10, FamImpl.fderivEqMul, ← Fintype.sum_of_injective e he _ _ (fun z hz => ?_) fun _ => rfl]
  · rw [mvPowerSeriesDvdDiagonal, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := _ × _),
      Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_]
    · refine sum_congr rfl fun inrEqPow _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun l _ => ?_
      have hmem : ∀ b, (inrEqPow.2 b, l b, isLeftInProof_3 D b (inrEqPow.1 b)) ∈ sumLePow_3 Z₀ W₀ t b := fun b => by
        by_cases hb : D.pt b = true <;> simp [sumLePow_3, isLeftInProof_3, hb]
      simp only [isLeftInProof_4, postInProof, FamImpl.fderivEqMul, Fintype.prod_sum_type, lst_3, prodIdentity, e, nodeEqInr, FamImpl.kroneckerMapEqTrace, tensorKroneckerProduct,
        inlInProof_41, mul_sum, sum_mul, prod_mul_distrib, Sum.map_inl, Sum.map_inr, id]
      refine sum_congr rfl fun z _ => ?_
      have key : (∀ q : Q D, q.isLeft → x (.inr q) = sizeZMod t ((fun v => x (.inl v), inrEqPow), l) (mulEqZero D q)) ↔ _ :=
        ⟨fun k => And.intro hmem fun a => k (.inl a) rfl,
          fun k => Sum.forall.2 ⟨fun a _ => k.2 a, fun _ h => nomatch h⟩⟩
      rw [propextExactsEq key]
      simp only [sizeZMod, mulEqZero, Sum.elim_inl, implies_true, oneIdentity_4]
      ring
    · obtain ⟨v, hvImpl⟩ := Function.ne_iff.1 hξ
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (valueEqZero_9 hvImpl.symm))
  · have : ∃ b, (z b).2.2.2 ≠ isLeftInProof_3 D b (z b).1.2 := by
      by_contra! k
      exact hz ⟨((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1, fun b => (z b).1.1),
        funext fun b => by simp only [e, ← k b]⟩
    obtain ⟨b, hb⟩ := this
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (by rw [valueEqZero_9 hb, mul_zero])) _

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem logBound_401 {b : B} (hb : ¬D.pt b = true) : Real.log (sumLePow_3 Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.FrameCondition) := by
  have hl : 0 ≤ Fintype.card Z₀ * Real.log (Fintype.card t.FrameCondition) := by
    have := Real.log_natCast_nonneg (Fintype.card t.FrameCondition)
    positivity
  simp only [sumLePow_3, hb, card_product, card_univ, Fintype.card_fun, Bool.false_eq_true, ite_false, card_singleton,
    mul_one, Nat.cast_mul, Nat.cast_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card W₀) with h | h
  · simpa [h] using hl
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

def inlInr_78 {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, setoidMembership Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def lstInlInr (p : V ⊕ Q D) (h : IsLeftCarrier Z₀ W₀ X X₀ t)
    (x : setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => Lst Z₀ W₀ t) p) : ℚ :=
  lst_3 t p h x * adjoinEqTop (∀ b, p ∈ inrInProof_4 V (fun q => mulEqZero D q = b) → inlInr_78 p x = some (sizeZMod t h b))

def mvPolynomialLeCard (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] : (V ⊕ Q D → D.J → Z₀ → t.TrdegOverCondition) → ℚ :=
  inlGt (fun _ : D.J => Z₀ → t.TrdegOverCondition) fun j => inrInProof_4 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def valuationConditionGt : PostCarrier_2 Z₀ W₀ X X₀ t ≃ IsLeftCarrier Z₀ W₀ X X₀ t × (D.J → Z₀ → t.TrdegOverCondition) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem inlGtMulOne : IsRationalTensorRestriction (submoduleInProof_149 t T T₀ s ∅) (tensorKroneckerProduct (mvPowerSeriesDvdDiagonal (isLeftInProof_4 t T T₀ s) (lstInlInr t)) (mvPolynomialLeCard t Z₀ V)) := by
  rw [submoduleInProof_149, mvPolynomialLeCard, inlGt, mulIdentity_84]
  refine mulSumSumComm (valuationConditionGt t) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.locInProof_11 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [submoduleInProof_167, lstInlInr, lst_3, DistCondition_5, valuationConditionGt]
  refine Loc.locInProof_19 (equivalenceGt eq_equivalence (equivalenceDistCondition
      (fun j => inrInProof_4 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (sizeZMod t (valuationConditionGt t h).1 (mulEqZero D q), (valuationConditionGt t h).2))
    (fun (y : Lst Z₀ W₀ t × (D.J → Z₀ → t.TrdegOverCondition)) (x : submoduleInProof Z₀ W₀ t) => adjoinEqTop (q.isLeft → x.1.2 = y.1.1) *
      adjoinEqTop (ValuationConditionConjCondition ∅ q → some x.1.1 = y.1.2.2) *
        adjoinEqTop (x.2.1 = fun ι => locInProof_2 t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_ (fun h _ y => ?_)
    fun h _ x => ?_
  · rintro ⟨μ, m⟩ ⟨μ', m'⟩ ⟨rfl, hm⟩
    rcases q with a | j | j
    · rfl
    · simp only [locInProof_2, show m j = m' j from hm j (by simp)]
    · simp only [locInProof_2, show m j = m' j from hm j (by simp)]
  · rw [submoduleEqMul, lstInlInr, lst_3, ← submoduleEqMul]
    congr 1
    refine propextExactsEq ⟨fun k => Option.some.inj (k.2 _ (inrIff.2 rfl)), fun k => ⟨fun _ => k, fun b hb => ?_⟩⟩
    exact inrIff.1 hb ▸ congrArg some k
  · simp only [submoduleInProof_167, gen, exactsEq t (notElimCondition q)]
    congr 2
    · refine propextExactsEq (forall_congr' fun hq => ?_)
      have hptImpl : D.pt (mulEqZero D q) = true := (hq.resolve_left (notElimCondition q)).2
      simp [sizeZMod, isLeftInProof_3, valuationConditionGt, hptImpl]
    · rcases q with a | j | j <;> rfl

variable {ε γ₀ Φ : ℝ} (hD : D.ValuationCondition ε γ₀) (F : Flat) (y : V → EuclideanPlane)
include hD

omit [Fintype B] [DecidableEq V] in
theorem isLeftIdentity (b : B) : (inrInProof_4 V fun q : Q D => q.isLeft ∧ mulEqZero D q = b).Nonempty :=
  let ⟨a, ha⟩ := hD.gEqInl b
  ⟨.inr (.inl a), inrIff.2 ⟨rfl, ha⟩⟩

theorem emptyLeLog [Fintype W] (hΦ : NodePolynomialCondition F.toTensorValuation (T.kroneckerMapEqTrace T₀) y D.node D.pos Φ fun b => sinInProof (D.valuationIdentity_11 b))
    (h0 : submoduleInProof_149 t T T₀ s ∅ ≠ 0) : F.val (labelledTensor (submoduleInProof_149 t T T₀ s ∅) (D.elimPos_2 y)) ≤
      Φ + (∑ b, sinInProof (D.valuationIdentity_11 b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.sumSmallGt b := by
  have hsub : ∀ b, (inrInProof_4 V fun q : Q D => q.isLeft ∧ mulEqZero D q = b) ⊆ inrInProof_4 V fun q => mulEqZero D q = b :=
    fun b => inrInclusion fun _ h => h.2
  have flagInProof : ∀ b, ∀ u ∈ inrInProof_4 V fun q : Q D => q.isLeft ∧ mulEqZero D q = b, ∀ (h : IsLeftCarrier Z₀ W₀ X X₀ t) x,
      lst_3 t u h x ≠ 0 → inlInr_78 u x = some (sizeZMod t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inlNotMemInr v)
    · obtain ⟨hq, rfl⟩ := inrIff.1 hu
      exact congrArg some (equivalenceInProof hx hq)
  have hres := inlGtMulOne t T T₀ s
  have h1 : mvPowerSeriesDvdDiagonal (isLeftInProof_4 t T T₀ s) (lstInlInr t) ≠ 0 := fun h =>
    hres.lamNeZero h0 (by rw [h]; exact funext fun _ => zero_mul _)
  have h2 : polynomialMvPolynomial_10 t T T₀ s ≠ 0 := fun h => valueNeZero_84 (isLeftIdentity hD) hsub flagInProof h1
    (funext fun x => by rw [lstEqInl, h]; rfl)
  have v1 : F.val (labelledTensor (polynomialMvPolynomial_10 t T T₀ s) (Sum.elim y D.pos)) ≤ _ := hΦ _ _ _ _ h2
  have v2 := F.valueNonnegNeIffLe (Sum.map id Sum.inl) (mvPowerSeriesDvdDiagonal (isLeftInProof_4 t T T₀ s) (lst_3 t)) (polynomialMvPolynomial_10 t T T₀ s) (fun _ _ => 1)
    inlInProof_41 (fun x => by rw [lstEqInl, prod_const_one, one_mul]) (D.elimPos_2 y)
  rw [show D.elimPos_2 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl] at v2
  have v3 : ∑ b, sinInProof (D.valuationIdentity_11 b) * Real.log (sumLePow_3 Z₀ W₀ t b).card ≤ ∑ b, sinInProof (D.valuationIdentity_11 b) *
      (Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.FrameCondition)) := sum_le_sum fun b _ => by
    by_cases hb : D.pt b = true
    · rw [hD.onePointIdentity_7 b hb, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (logBound_401 t hb) (valueNonneg_37 (bornologyIsBounded_2 b))
  have gLePow := polynomialIdentity_21 F (D.elimPos_2 y) (isLeftInProof_4 t T T₀ s) (fun _ => inlInr_78) (fun b h => some (sizeZMod t h b))
    (isLeftIdentity hD) hsub flagInProof
  simp only [inrEqXIdentity, xIdentityIdentity] at gLePow
  have isDedekindDomainHeightOneSpectrum := mul_nonpos_of_nonpos_of_nonneg
    (sum_nonpos (s := univ) fun b _ => sub_nonpos.2 (xIdentityBound (r := fun q => mulEqZero D q = b) hD fun _ h => h))
    (Real.log_natCast_nonneg (Fintype.card (Option (Lst Z₀ W₀ t))))
  have v6 : F.val (labelledTensor (mvPolynomialLeCard t Z₀ V) (D.elimPos_2 y)) =
      Fintype.card Z₀ * ∑ j, D.lengthInProof j * Real.log (Fintype.card t.TrdegOverCondition) := by
    simp only [mvPolynomialLeCard, polynomialEqLog, inrEqXIdentity, xIdentityIdentity_2, Fintype.card_fun, Nat.cast_pow, Real.log_pow, mul_sum,
      mul_left_comm]
  have hCardEqCardFin : F.val (labelledTensor (submoduleInProof_149 t T T₀ s ∅) (D.elimPos_2 y)) ≤ _ := (F.finrankBound hres _).trans (F.mulLeMax ..)
  change F.val (labelledTensor (mvPowerSeriesDvdDiagonal (isLeftInProof_4 t T T₀ s) (lstInlInr t)) _) ≤ _ at gLePow
  simp only [← sum_mul] at v3
  simp only [sumEqLog_3, ← sum_mul] at v6 ⊢
  linarith

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
