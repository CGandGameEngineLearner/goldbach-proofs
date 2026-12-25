module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.PolynomialLeCard
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.VleftIdentityLeRfl2

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.OrdOrientedTheory
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section ordInProof_11
variable {Z X' Y' : V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem protectedCondition_3 (h : ProtectedCondition S T) : ProtectedCondition T S := ⟨h.2, h.1⟩

theorem protectedCondition {U : (∀ v, Z v) → ℚ} (h : ProtectedCondition S T) (h' : ProtectedCondition T U) : ProtectedCondition S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem protectedCondition_2 {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : ProtectedCondition S T) (h' : ProtectedCondition S' T') :
    ProtectedCondition (tensorKroneckerProduct S S') (tensorKroneckerProduct T T') := ⟨h.1.kroneckerMapEqTrace h'.1, h.2.kroneckerMapEqTrace h'.2⟩

theorem sNeZero (h : ProtectedCondition S T) (hT : T ≠ 0) : S ≠ 0 := h.2.finrankBound.lamNeZero hT

theorem injectiveSurjective (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat} {y : V → EuclideanPlane} {c : ℝ}
    (hT : PolynomialVleftCondition G T y c) : PolynomialVleftCondition G S y c :=
  (PolynomialVleftCondition.castSuccEqLast (fun v => e v) (fun v => (e v).injective) (fun x => (h x).symm)
    fun x _ v => (e v).surjective (x v)).1 hT

end ordInProof_11

def logCard_7 (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, Real.log (Fintype.card (Wo v))

def OrdLogCardCondition (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlane) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (EvalElimCondition Wo : V → Type) (_ : ∀ v, Fintype (EvalElimCondition v)) (_ : ∀ v, Fintype (Wo v)) (O : (∀ v, EvalElimCondition v × Wo v) → ℚ),
    ProtectedCondition O T ∧ OrdUpdateCondition O ord h ∧ ∀ G ∈ 𝒢, PolynomialVleftCondition G O y (logCard_7 Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {ord : V → ℕ} {h h' j j' : ℝ} {𝒢 : Set Flat}

theorem OrdLogCardCondition.congr (hS : OrdLogCardCondition S y ord h j 𝒢) (e : ProtectedCondition S T) : OrdLogCardCondition T y ord h j 𝒢 :=
  let ⟨EvalElimCondition, Wo, i₁, i₂, O, hO, hc⟩ := hS
  ⟨EvalElimCondition, Wo, i₁, i₂, O, protectedCondition hO e, hc⟩

omit [DecidableEq V] in
private theorem logCardIdentity {Wo ordInProof_10 : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (ordInProof_10 v)]
    (w : ∀ v, Wo v) (w' : ∀ v, ordInProof_10 v) : logCard_7 (fun v => Wo v × ordInProof_10 v) = logCard_7 Wo + logCard_7 ordInProof_10 := by
  rw [logCard_7, logCard_7, logCard_7, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul]
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne'
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne'

theorem OrdLogCardCondition.kroneckerMapEqTrace (hS : OrdLogCardCondition S y ord h j 𝒢) (hT : OrdLogCardCondition T y ord h' j' 𝒢) (hS0 : S ≠ 0) (hT0Impl : T ≠ 0) :
    OrdLogCardCondition (tensorKroneckerProduct S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨EvalElimCondition, Wo, _, _, O, hO, hc, intermediateFieldAdjoin_53⟩ := hS
  obtain ⟨ordInProof_9, ordInProof_10, _, _, O', hO', hc', hPolynomialIdentity_8⟩ := hT
  have h0 := sNeZero hO hS0
  have h0Impl := sNeZero hO' hT0Impl
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 h0Impl
  have he : ∀ z, ordInProof_3 O O' z = ArithmeticProofFramework.tensorKroneckerProduct O O' fun v => Equiv.prodProdProdComm _ _ _ _ (z v) := fun _ => rfl
  refine ⟨_, _, inferInstance, inferInstance, ordInProof_3 O O', protectedCondition (ProtectedCondition.of_isomorphic _ he) (protectedCondition_2 hO hO'),
    hc.ordInProof_3 hc', fun G hG => injectiveSurjective _ he ?_⟩
  rw [logCardIdentity (fun v => (x v).2) fun v => (x' v).2, add_sub_add_comm]
  exact (intermediateFieldAdjoin_53 G hG).kroneckerMapEqTrace h0 h0Impl (hPolynomialIdentity_8 G hG)

def topBound_3 (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h : p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp

theorem topBoundIdentity {p : Prop} [Decidable p] {M : Type} (h : ¬p) (x : (¬p → M) × (p → M)) :
    topBound_3 p M x = x.1 h := dite_eq_right h

instance instFintypeInProof_2 (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem cardIdentity_190 {p : Prop} (h : p) (M : Type) [Fintype M] : Fintype.card (p → M) = Fintype.card M :=
  Fintype.card_congr ⟨fun f => f h, fun a _ => a, fun _ => rfl, fun _ => rfl⟩

theorem subsingletonInProof {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun h' => absurd h' h⟩

theorem oneIdentity_149 {p : Prop} (h : ¬p) (M : Type) [Fintype M] : Fintype.card (p → M) = 1 :=
  have := subsingletonInProof h M
  Fintype.card_eq_one_iff.2 ⟨fun h' => absurd h' h, fun _ => Subsingleton.elim ..⟩

omit [DecidableEq V] in
theorem outIdentity_3 (out : V → Prop) [DecidablePred out] :
    logCard_7 (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [logCard_7, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with hvImpl
  · rw [cardIdentity_190 hvImpl]
  · simp [oneIdentity_149 hvImpl]

section unit
variable {M : Type} [Fintype M] [DecidableEq M]

private theorem topBoundGt {U : Finset V} {s : V} (hs : s ∈ U) (hordImpl : ∀ v ∈ U, v ≠ s → ord s < ord v) :
    OrdUpdateCondition (fun x : ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) => equalityTensor U fun v => topBound_3 _ M (x v))
      ord 0 := by
  refine ⟨fun v x => if v = s ∨ v ∉ U then 1 else if topBound_3 _ M (x v) = topBound_3 _ M (x s) then 1 else 0,
    fun v x => by positivity, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases hvImpl : v = s ∨ v ∉ U
    · simp only [hvImpl, ite_true]
    · obtain ⟨hvs, hvU⟩ := not_or.1 hvImpl
      simp only [topBoundIdentity hvImpl, h1, h2 s (hordImpl v (not_not.1 hvU) hvs)]
  · by_cases hvImpl : v = s ∨ v ∉ U
    · simp only [ite_eq_left hvImpl, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [oneIdentity_149 (not_not.2 hvImpl), Nat.cast_one]
    · simp only [ite_eq_right hvImpl, Function.update_self, Function.update_of_ne (Ne.symm (not_or.1 hvImpl).1),
        topBoundIdentity hvImpl, sum_boole, Nat.cast_le_one, card_le_one, mem_filter, mem_univ, true_and]
      exact fun a ha b hb => funext fun _ => ha.trans hb.symm
  · simp only [Real.exp_zero, one_mul, equalityTensor]
    split_ifs with hx
    · rw [Rat.cast_one, abs_one]
      refine (prod_eq_one fun v _ => ?_).ge
      by_cases hvImpl : v = s ∨ v ∉ U
      · exact ite_eq_left hvImpl
      · rw [ite_eq_right hvImpl, ite_eq_left (hx v (not_not.1 (not_or.1 hvImpl).2) s hs)]
    · rw [Rat.cast_zero, abs_zero]
      positivity

theorem ordWlog [Nonempty V] [Nonempty M] (hordImpl : Function.Injective ord) (U : Finset V) :
    OrdLogCardCondition (equalityTensor (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty
  · obtain ⟨t⟩ := ‹Nonempty V›
    have he : equalityTensor (A := M) U = equalityTensor {t} := funext fun z => by simp [equalityTensor, not_nonempty_iff_eq_empty.1 hU]
    exact he ▸ this hordImpl {t} (singleton_nonempty t)
  obtain ⟨s, hs, hminImpl⟩ := exists_min_image U ord hU
  refine ⟨_, _, inferInstance, inferInstance, _, ProtectedCondition.of_isomorphic (fun v => topBound_3 _ M) fun _ => rfl,
    topBoundGt hs fun v hvImpl hvs => (hminImpl v hvImpl).lt_of_ne fun h => hvs (hordImpl h).symm,
    fun G _ => injectiveSurjective (fun v => topBound_3 _ M) (fun _ => rfl) ?_⟩
  have hout : (univ.filter fun v => v = s ∨ v ∉ U) = insert s Uᶜ := by ext; simp
  rw [sub_zero, outIdentity_3 (X := fun _ => M), hout, sum_const, card_insert_of_notMem (by simpa), nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, add_comm]
  exact logCard_6 G hU y

end unit

private theorem integralOrd [Nonempty V] (hordImpl : Function.Injective ord) {m : ℕ} {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, OrdLogCardCondition (T i) y ord 0 0 𝒢) : OrdLogCardCondition (integralInProof T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine (ordWlog (M := Unit) hordImpl ∅).congr (ProtectedCondition.of_isomorphic (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    simp [equalityTensor, integralInProof]
  | succ m ih =>
    have h := (hT 0).kroneckerMapEqTrace (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0) (integralNeZero fun i => h0 i.succ)
    rw [add_zero] at h
    refine h.congr (protectedCondition_3 (ProtectedCondition.of_isomorphic (fun v => (Fin.consEquiv fun i => X i v).symm) fun _ => ?_))
    exact Fin.prod_univ_succ _

theorem ordInProof_6 [Nonempty V] (hordImpl : Function.Injective ord) (z : SInfData V) : OrdLogCardCondition z.evalEqSum y ord 0 0 𝒢 :=
  integralOrd hordImpl (fun _ => neIffArbitrary _) fun _ => ordWlog hordImpl _

theorem injectiveNeOrd (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else Fintype.equivFin V v + 1, fun u v h => ?_, fun v hvImpl => by simp [hvImpl]⟩
  by_cases hu : u = t <;> by_cases hvImpl : v = t <;> simp_all [Fin.ext_iff.symm]

theorem ordInProof_4 (hordImpl : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v) (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (intermediateFieldAdjoin_53 : ∀ G ∈ 𝒢, PolynomialVleftCondition G S y (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ Real.exp h) : OrdLogCardCondition S y ord h j 𝒢 := by
  classical
  let B : ∀ v, Finset (X v) := Function.update (fun _ => univ) t A
  let e : ∀ v, (¬v = t → B v) × (v = t → B v) → X v := fun v a => (topBound_3 (v = t) (B v) a).1
  have he : ∀ v, Function.Injective (e v) := fun v => Subtype.val_injective.comp (topBound_3 _ _).injective
  have hrange : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v) := fun x hx v => by
    have hB : x v ∈ B v := by
      by_cases hvImpl : v = t
      · subst hvImpl
        simpa [B] using hA x hx
      · simp [B, hvImpl]
    exact ⟨(topBound_3 _ _).symm ⟨x v, hB⟩, by simp [e]⟩
  have _ := subsingletonInProof (not_not.2 (rfl : t = t)) (B t)
  refine ⟨_, _, inferInstance, inferInstance, fun z => S fun v => e v (z v),
    ⟨MaxCondition.sub' e fun _ => rfl, MaxCondition.castSuccEqLast e he (fun _ => rfl) hrange⟩,
    ordInProof_2 hordImpl t ht (fun v hvImpl => subsingletonInProof hvImpl _) fun a => le_trans ?_ (hh (e t a)),
    fun G hG => (PolynomialVleftCondition.castSuccEqLast e he (fun _ => rfl) hrange).1 ?_⟩
  · have hinj : Function.Injective fun (z : ∀ v, (¬v = t → B v) × (v = t → B v)) v => e v (z v) :=
      fun z z' h => funext fun v => he v (congrFun h v)
    rw [← sum_image (f := fun x => |(S x : ℝ)|) hinj.injOn]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => abs_nonneg _
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [hz]
  · rw [outIdentity_3 (X := fun v => B v), filter_eq', ite_eq_left (mem_univ t), sum_singleton, Fintype.card_coe]
    simpa only [B, Function.update_self] using intermediateFieldAdjoin_53 G hG

end ArithmeticProofFramework.FlatRealization.OrdOrientedTheory
