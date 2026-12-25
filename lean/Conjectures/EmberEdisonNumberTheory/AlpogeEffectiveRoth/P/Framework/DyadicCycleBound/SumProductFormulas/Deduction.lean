module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.LowOrbitRangeActionData

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

lemma DepSubmoduleSubgroupEquivDepData.isomorphicImpl_2 {p : FrameFrameNormData} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R] {f : X → submoduleInProof_3}
    {lab : R → Option (ℕ × Bool)} {V : (R → F) → X → submoduleInProof_3} (H : DepSubmoduleSubgroupEquivDepData p k f lab V) (e : X' ≃ X) :
    DepSubmoduleSubgroupEquivDepData p k (fun x => f (e x)) lab fun κ x => V κ (e x) := by
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  let E : (Q → X') ≃ (Q → X) := Equiv.piCongrRight fun _ => e
  have key := H.2 Q hQ (fun x => L (E.symm x)) (fun x => hL _) (by rwa [E.symm.sum_comp fun x => idealEqLog p.frameInProof.D (L x)])
  rw [← E.sum_comp, ← E.sum_comp] at key
  simp only [Equiv.symm_apply_apply] at key
  exact key

namespace GetRightGetLeftTheory
variable {submoduleInProof_23 submoduleInProof_49 S inrInl subgroupInProof : Type} {l : ℕ}

abbrev ExplicitConstantsFormCarrier (S submoduleInProof_23 : Type) (l : ℕ) := Bool × S × zMod l ⊕ submoduleInProof_23 × zMod l

def name (nm : S → Option (submoduleInProof_23 ⊕ submoduleInProof_49)) : ExplicitConstantsFormCarrier S submoduleInProof_23 l → Option (submoduleInProof_23 ⊕ submoduleInProof_49) × zMod l :=
  Sum.elim (fun a => (cond a.1 (nm a.2.1) none, a.2.2)) fun a => (some (.inl a.1), a.2)

def pairIndicatorIdentity (v : S → submoduleInProof_6 l) (x : submoduleInProof_23 → submoduleInProof_6 l) : ExplicitConstantsFormCarrier S submoduleInProof_23 l → F :=
  Sum.elim (fun a => cond a.1 (v a.2.1 a.2.2) 0) fun a => x a.1 a.2

def DeductionImpl (nm : S → Option (submoduleInProof_23 ⊕ submoduleInProof_49)) (v : S → submoduleInProof_6 l) (x : submoduleInProof_23 → submoduleInProof_6 l) : Prop :=
  ∀ a b : ExplicitConstantsFormCarrier S submoduleInProof_23 l, name nm a = name nm b → pairIndicatorIdentity v x a = pairIndicatorIdentity v x b

lemma deductionGtElim (nm : S → Option (submoduleInProof_23 ⊕ submoduleInProof_49)) (x : submoduleInProof_23 → submoduleInProof_6 l) (y : submoduleInProof_49 → submoduleInProof_6 l) :
    DeductionImpl nm (fun s => (nm s).elim 0 (Sum.elim x y)) x := by
  have key : ∀ a : ExplicitConstantsFormCarrier S submoduleInProof_23 l, pairIndicatorIdentity (fun s => (nm s).elim 0 (Sum.elim x y)) x a =
      (name nm a).1.elim 0 (Sum.elim x y) (name nm a).2 := by
    rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) <;> rfl
  intro a b h
  rw [key, key, h]

lemma DeductionImpl.inlMemCone {nm : S → Option (submoduleInProof_23 ⊕ submoduleInProof_49)} {v : S → submoduleInProof_6 l} {x : submoduleInProof_23 → submoduleInProof_6 l} (h : DeductionImpl nm v x) :
    ∃ y : submoduleInProof_49 → submoduleInProof_6 l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧ ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if ht : ∃ s, nm s = some (.inr t) then v ht.choose else 0,
    fun t ht => dite_eq_right (not_exists.2 ht), fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (Prod.ext hs rfl)
  · exact h (.inl (true, s, p)) (.inr (o, p)) (Prod.ext hs rfl)
  · have ht : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dite_eq_left ht]
    exact h (.inl (true, s, p)) (.inl (true, ht.choose, p)) (Prod.ext (hs.trans ht.choose_spec.symm) rfl)

def encodeBound_2 (algebraMapInProof : Option submoduleInProof_23 → inrInl → F) (padicIntDistinct : Option submoduleInProof_49 → subgroupInProof → F) (n : Option (submoduleInProof_23 ⊕ submoduleInProof_49) × zMod l) :
    (inrInl ⊕ subgroupInProof) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (algebraMapInProof (n.1.bind Sum.getLeft?)) (padicIntDistinct (n.1.bind Sum.getRight?))) n.2

lemma injectiveEncodeBound (algebraMapInProof : Option submoduleInProof_23 ↪ (inrInl → F)) (padicIntDistinct : Option submoduleInProof_49 ↪ (subgroupInProof → F)) :
    (encodeBound_2 (l := l) algebraMapInProof padicIntDistinct).Injective := by
  rintro ⟨n, p⟩ ⟨n', p'⟩ h
  have h1 := algebraMapInProof.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := padicIntDistinct.injective (funext fun k => congrFun h (.inl (.inr k)))
  refine Prod.ext ?_ (funext fun k => congrFun h (.inr k))
  rcases n with _ | _ | _ <;> rcases n' with _ | _ | _ <;> simp_all

variable {matrixSubmodule_2 Ls submoduleInProof_25 : Type}

def submoduleInProof_425 (tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) (s : matrixSubmodule_2 × submoduleInProof_25) : Option (submoduleInProof_23 ⊕ submoduleInProof_49) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma submoduleIffInr {tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)} {t : submoduleInProof_49} :
    (∀ s, submoduleInProof_425 tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [submoduleInProof_425, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hs : tg j s with _ | o | ⟨t', b⟩ <;> simp [submoduleInProof_425, hs] at e
  exact h b j s (e ▸ hs)

lemma submoduleEqElim_5 (tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) (x : submoduleInProof_23 → submoduleInProof_6 l) (y : submoduleInProof_49 → submoduleInProof_6 l) (j : matrixSubmodule_2) (s : submoduleInProof_25) :
    (submoduleInProof_425 tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  unfold submoduleInProof_425
  rcases tg j s with _ | _ | _ <;> rfl

def cardLeN (w : matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × zMod l) → F) (s : matrixSubmodule_2 × submoduleInProof_25) : submoduleInProof_6 l := fun p => w (s.1, .inr (s.2, p))

def combBoxCondition (leCiSupBddAboveRangeLe : matrixSubmodule_2 → Ls → F) (tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) (x : submoduleInProof_23 → submoduleInProof_6 l)
    (w : matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × zMod l) → F) : Prop :=
  (∀ k : matrixSubmodule_2 × Ls, w (k.1, .inl k.2) = leCiSupBddAboveRangeLe k.1 k.2) ∧ DeductionImpl (submoduleInProof_425 tg) (cardLeN w) x

lemma sumIdentity_167 [Fintype submoduleInProof_49] [Fintype matrixSubmodule_2] [Fintype Ls] [Fintype submoduleInProof_25] {E : (Ls ⊕ submoduleInProof_25 × zMod l → F) → submoduleInProof_3}
    {leCiSupBddAboveRangeLe : matrixSubmodule_2 → Ls → F} {tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)} {v : (submoduleInProof_23 → submoduleInProof_6 l) → submoduleInProof_3} (h : MatrixSubmoduleSubmoduleCondition E leCiSupBddAboveRangeLe tg v)
    (x : submoduleInProof_23 → submoduleInProof_6 l) : v x = ∑ w, adjoinEqTop (combBoxCondition leCiSupBddAboveRangeLe tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2]
  simp only [← submoduleIffInr, ← submoduleEqElim_5]
  refine sumIdentity_68 (fun y k => Sum.elim (leCiSupBddAboveRangeLe k.1) (fun p => (submoduleInProof_425 tg (k.1, p.1)).elim 0 (Sum.elim x y) p.2) k.2)
    (fun y _ => ⟨⟨fun _ => rfl, deductionGtElim _ x y⟩, rfl⟩) (fun y y' hy hy' e => funext fun t => ?_) fun w hw => ?_
  · by_cases ht : ∀ s, submoduleInProof_425 tg s ≠ some (.inr t)
    · rw [hy t ht, hy' t ht]
    · push Not at ht
      obtain ⟨⟨j, s⟩, ht⟩ := ht
      funext p
      simpa [ht] using congrFun e (j, .inr (s, p))
  · obtain ⟨y, hy, hvImpl⟩ := hw.2.inlMemCone
    refine ⟨y, hy, funext ?_⟩
    rintro ⟨j, i | ⟨s, p⟩⟩
    exacts [(hw.1 (j, i)).symm, (congrFun (hvImpl (j, s)) p).symm]

abbrev ElimCondInlCondition (matrixSubmodule_2 Ls submoduleInProof_25 inrInl subgroupInProof : Type) := matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × (inrInl ⊕ subgroupInProof ⊕ Unit))

def subInProof_69 (algebraMapInProof : Option submoduleInProof_23 → inrInl → F) (c : ElimCondInlCondition matrixSubmodule_2 Ls submoduleInProof_25 inrInl subgroupInProof → F) : ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l → (inrInl ⊕ subgroupInProof) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0) a.2.2)
    fun a => Sum.elim (Sum.elim (algebraMapInProof (some a.1)) 0) a.2

lemma algebraMapEqEncodeBound {algebraMapInProof : Option submoduleInProof_23 → inrInl → F} {padicIntDistinct : Option submoduleInProof_49 → subgroupInProof → F} (h0 : algebraMapInProof none = 0) (h0Impl : padicIntDistinct none = 0)
    (leCiSupBddAboveRangeLe : matrixSubmodule_2 → Ls → F) (tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) (a : ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l) :
    subInProof_69 algebraMapInProof (elimAlgebraMap_3 algebraMapInProof padicIntDistinct leCiSupBddAboveRangeLe tg) a = encodeBound_2 algebraMapInProof padicIntDistinct (name (submoduleInProof_425 tg) a) := by
  funext k
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;>
    simp [subInProof_69, encodeBound_2, name, submoduleInProof_425, elimAlgebraMap_3, h0, h0Impl]
  all_goals rcases tg j s with _ | _ | _ <;> rfl

def MatrixSubmoduleInlCondition (algebraMapInProof : Option submoduleInProof_23 → inrInl → F) (c : ElimCondInlCondition matrixSubmodule_2 Ls submoduleInProof_25 inrInl subgroupInProof → F) (x : submoduleInProof_23 → submoduleInProof_6 l)
    (w : matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × zMod l) → F) : Prop :=
  (∀ k : matrixSubmodule_2 × Ls, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l, subInProof_69 algebraMapInProof c a = subInProof_69 algebraMapInProof c b → pairIndicatorIdentity (cardLeN w) x a = pairIndicatorIdentity (cardLeN w) x b

lemma algebraMapIff_25 {algebraMapInProof : Option submoduleInProof_23 ↪ (inrInl → F)} {padicIntDistinct : Option submoduleInProof_49 ↪ (subgroupInProof → F)} (h0 : algebraMapInProof none = 0) (h0Impl : padicIntDistinct none = 0)
    (leCiSupBddAboveRangeLe : matrixSubmodule_2 → Ls → F) (tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) (x : submoduleInProof_23 → submoduleInProof_6 l)
    (w : matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × zMod l) → F) : MatrixSubmoduleInlCondition algebraMapInProof (elimAlgebraMap_3 algebraMapInProof padicIntDistinct leCiSupBddAboveRangeLe tg) x w ↔ combBoxCondition leCiSupBddAboveRangeLe tg x w := by
  simp only [MatrixSubmoduleInlCondition, algebraMapEqEncodeBound h0 h0Impl, (injectiveEncodeBound algebraMapInProof padicIntDistinct).eq_iff]
  rfl

lemma algebraMapGt_20 [Fintype submoduleInProof_23] [Fintype matrixSubmodule_2] [Fintype Ls] [Fintype submoduleInProof_25] [Fintype inrInl] [Fintype subgroupInProof] {ι : Type} {σ : ℕ}
    (algebraMapInProof : Option submoduleInProof_23 → inrInl → F) (rc : ElimCondInlCondition matrixSubmodule_2 Ls submoduleInProof_25 inrInl subgroupInProof → ι) (submatrixInProof : submoduleInProof_23 × zMod l → ι)
    (rw : matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × zMod l) → ι) (hσ : card (ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l) ≤ 2 ^ σ) :
    SubmoduleValCondition (card (matrixSubmodule_2 × Ls) + 1000 * card (ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l) * (card inrInl + card subgroupInProof + l + 2) * (σ + 1) ^ 2)
      fun z : ι → F => adjoinEqTop (MatrixSubmoduleInlCondition algebraMapInProof (fun k => z (rc k)) (fun o p => z (submatrixInProof (o, p))) fun k => z (rw k)) := by
  let := Val.aevalEqZero_2
  have cons := consMvPolynomial ι (ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l) ((inrInl ⊕ subgroupInProof) ⊕ Fin l) Unit σ (fun z => subInProof_69 algebraMapInProof fun k => z (rc k))
    (fun z a _ => pairIndicatorIdentity (cardLeN fun k => z (rw k)) (fun o p => z (submatrixInProof (o, p))) a) hσ ?_ ?_
  · refine submoduleInProof_40 (submoduleInProof_27 (submoduleGt_3 (submoduleGt fun k : matrixSubmodule_2 × Ls => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (rw (k.1, .inl k.2)))
      (CompCondition.existsArithmeticAbelianHeights (rc (k.1, .inl k.2))) (CompCondition.existsArithmeticAbelianHeights (rc (k.1, .inl k.2))) fun a b _ => a = b) cons) (by simp))
      fun z => propextExactsEq ?_
    simp only [MatrixSubmoduleInlCondition, funext_iff (α := Unit), forall_const]
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) k
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _ <;> rcases k with k | k
      exacts [CompCondition.const _, CompCondition.const _, CompCondition.existsArithmeticAbelianHeights _, CompCondition.const _]
    · have : Nonempty ι := ⟨submatrixInProof (o, p)⟩
      exact CompCondition.const _
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) _
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _
      exacts [CompCondition.const _, CompCondition.existsArithmeticAbelianHeights _]
    · exact CompCondition.existsArithmeticAbelianHeights _

lemma cardBound_71 [Fintype submoduleInProof_23] [Fintype matrixSubmodule_2] [Fintype Ls] [Fintype submoduleInProof_25] :
    card (ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l) ≤ 2 * (card matrixSubmodule_2 * card (Ls ⊕ submoduleInProof_25 × zMod l) + card (submoduleInProof_23 × zMod l)) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, mul_add, mul_assoc]
  omega

lemma cardBound_217 [Fintype matrixSubmodule_2] [Fintype Ls] [Fintype submoduleInProof_25] (Λ : ℕ) :
    card (ElimCondInlCondition matrixSubmodule_2 Ls submoduleInProof_25 (Fin Λ) (Fin Λ)) ≤ card matrixSubmodule_2 * card (Ls ⊕ submoduleInProof_25 × zMod l) * (2 * Λ + 1) := by
  have hS : card submoduleInProof_25 ≤ card submoduleInProof_25 * card (zMod l) := Nat.le_mul_of_pos_right _ Fintype.card_pos
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  rw [mul_assoc, add_mul]
  exact Nat.mul_le_mul_left _ (add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul hS (by omega)))

lemma cardLePow [Fintype submoduleInProof_23] [Fintype matrixSubmodule_2] [Fintype Ls] [Fintype submoduleInProof_25] (Λ : ℕ) :
    card (ElimCondInlCondition matrixSubmodule_2 Ls submoduleInProof_25 (Fin Λ) (Fin Λ)) + (card (matrixSubmodule_2 × Ls) +
      1000 * card (ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card matrixSubmodule_2 * card (Ls ⊕ submoduleInProof_25 × zMod l) + card (submoduleInProof_23 × zMod l) + 1) * (Λ + l + 1) ^ 3 := by
  obtain ⟨n, hn⟩ : ∃ n, n = card matrixSubmodule_2 * card (Ls ⊕ submoduleInProof_25 × zMod l) + card (submoduleInProof_23 × zMod l) + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Λ + l + 1 := ⟨_, rfl⟩
  have hMBound : m ≤ m ^ 3 := Nat.le_self_pow (by omega) _
  have h1 : card (ElimCondInlCondition matrixSubmodule_2 Ls submoduleInProof_25 (Fin Λ) (Fin Λ)) ≤ n * (2 * m ^ 3) :=
    (cardBound_217 (l := l) Λ).trans (Nat.mul_le_mul (by omega) (by omega))
  have h2 : card (matrixSubmodule_2 × Ls) ≤ n * m ^ 3 := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
    rw [hn, Fintype.card_prod, Fintype.card_sum, mul_add]
    omega
  have h3 : 1000 * card (ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤ 1000 * (2 * n) * (2 * m) * m ^ 2 := by
    have := cardBound_71 (submoduleInProof_23 := submoduleInProof_23) (matrixSubmodule_2 := matrixSubmodule_2) (Ls := Ls) (submoduleInProof_25 := submoduleInProof_25) (l := l)
    gcongr <;> omega
  rw [← hn, ← hm]
  calc _ ≤ n * (2 * m ^ 3) + (n * m ^ 3 + 1000 * (2 * n) * (2 * m) * m ^ 2) := add_le_add h1 (add_le_add h2 h3)
    _ = 4003 * (n * m ^ 3) := by ring
    _ ≤ 10 ^ 6 * (n * m ^ 3) := Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring

lemma inlGt [Fintype submoduleInProof_23] [Fintype submoduleInProof_49] [Fintype matrixSubmodule_2] [Fintype Ls] [Fintype submoduleInProof_25] {R X : Type} {Λ s : ℕ}
    (e : X ≃ submoduleInProof_23 × zMod l) {algebraMapInProof : Option submoduleInProof_23 ↪ (Fin Λ → F)} {padicIntDistinct : Option submoduleInProof_49 ↪ (Fin Λ → F)} (h0 : algebraMapInProof none = 0)
    (h0Impl : padicIntDistinct none = 0) {leCiSupBddAboveRangeLe : (R → F) → matrixSubmodule_2 → Ls → F} {tg : (R → F) → matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)}
    (hF : submoduleInProof_4 s fun κ => elimAlgebraMap_3 algebraMapInProof padicIntDistinct (leCiSupBddAboveRangeLe κ) (tg κ)) (hΛ : card (ExplicitConstantsFormCarrier (matrixSubmodule_2 × submoduleInProof_25) submoduleInProof_23 l) ≤ 2 ^ Λ) :
    SubmoduleValCondition (s + 10 ^ 6 * (card matrixSubmodule_2 * card (Ls ⊕ submoduleInProof_25 × zMod l) + card (submoduleInProof_23 × zMod l) + 1) * (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × zMod l) → F => adjoinEqTop (combBoxCondition (leCiSupBddAboveRangeLe fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p))))) fun k => z (.inr k)) := by
  let := Val.aevalEqZero_2
  have key := submoduleInProof_4.use (hF.supportEqAlgebraMap (R := (R ⊕ X) ⊕ matrixSubmodule_2 × (Ls ⊕ submoduleInProof_25 × zMod l)) fun r => .inl (.inl r))
    (algebraMapGt_20 algebraMapInProof .inr (fun o => .inl (.inl (.inr (e.symm o)))) (fun k => .inl (.inr k)) hΛ)
  refine submoduleInProof_40 (submoduleInProof_27 key ?_) fun z => propextExactsEq (algebraMapIff_25 h0 h0Impl ..).symm
  have := cardLePow (submoduleInProof_23 := submoduleInProof_23) (matrixSubmodule_2 := matrixSubmodule_2) (Ls := Ls) (submoduleInProof_25 := submoduleInProof_25) (l := l) Λ
  simp only [Fintype.card_fin]
  rw [add_left_comm]
  exact Nat.add_le_add_left this _

end GetRightGetLeftTheory
end
end ArithmeticProofFramework.DyadicCycleBound
