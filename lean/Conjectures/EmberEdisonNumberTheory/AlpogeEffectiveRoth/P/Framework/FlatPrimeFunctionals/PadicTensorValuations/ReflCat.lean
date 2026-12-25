module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.CatIteEqLeft
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.Local

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {ρ κ Ω Ω' M : Type} {E : Finset ℝ}

abbrev SetoidCarrier_2 (κ : Type) (E : Finset ℝ) (Ω : Type) : Type := Option (κ × E) → Setoid Ω

def inlInr_44 : Option (κ × E) → MoveCarrier E
  | none => .inl true
  | some q => .inr q.2

def subfieldInProof_21 (R : SetoidCarrier_2 κ E Ω) (i : κ) : MoveCarrier E → Setoid Ω
  | .inl false => ⊥
  | .inl true => R none
  | .inr e => R (some (i, e))

def comapDistinct (r : ρ) (i : κ) : MoveCarrier E → κ ⊕ ρ
  | .inl true => .inr r
  | _ => .inl i

def setoidCarrier (R : SetoidCarrier_2 κ E Ω) (S : Finset (MoveCarrier E)) (M : Type) : SetoidCarrier_2 κ E (Ω × M) := fun q =>
  ⟨fun a b => R q a.1 b.1 ∧ (inlInr_44 q ∈ S → a.2 = b.2), fun _ => ⟨(R q).refl' _, fun _ => rfl⟩,
    fun h => ⟨(R q).symm' h.1, fun hq => (h.2 hq).symm⟩,
    fun h h' => ⟨(R q).trans' h.1 h'.1, fun hq => (h.2 hq).trans (h'.2 hq)⟩⟩

theorem iffSetoidCarrierInlInr {R : SetoidCarrier_2 κ E Ω} {S : Finset (MoveCarrier E)} {q} {a b : Ω × M} :
    setoidCarrier R S M q a b ↔ R q a.1 b.1 ∧ (inlInr_44 q ∈ S → a.2 = b.2) := Iff.rfl

theorem iffSubfieldSetoidCarrier {R : SetoidCarrier_2 κ E Ω} {S : Finset (MoveCarrier E)} (ho : .inl false ∈ S) (i : κ) (p : MoveCarrier E)
    (a b : Ω × M) : subfieldInProof_21 (setoidCarrier R S M) i p a b ↔ subfieldInProof_21 R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | _
  · exact Prod.ext_iff.trans (and_congr_right fun _ => ⟨fun h _ => h, fun h => h ho⟩)
  · rfl
  · rfl

structure RealDepData (ρ κ : Type) (E : Finset ℝ) : Type 1 where
  φ : GNonnegMonoGNonnegData (MoveCarrier E)
  v : Matrix ρ κ ℤ
  P : InjInjectiveCatData (MoveCarrier E)
  mvPolynomialInProof_57 : P.X → ℝ
  ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0

namespace RealDepData
variable (C : RealDepData ρ κ E)

def encodeBound (R : SetoidCarrier_2 κ E Ω) : (ρ × κ × Ω) ⊕ C.P.U → MoveCarrier E → ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  | .inl (r, i, ω), p => .inl (comapDistinct r i p, {ω' | subfieldInProof_21 R i p ω ω'})
  | .inr u, p => .inr (C.P.l u p)

theorem encodeBoundIffComapDistinct (R : SetoidCarrier_2 κ E Ω) (r r' : ρ) (i i' : κ) (ω ω' : Ω) (p : MoveCarrier E) :
    C.encodeBound R (.inl (r, i, ω)) p = C.encodeBound R (.inl (r', i', ω')) p ↔
      comapDistinct r i p = comapDistinct r' i' p ∧ subfieldInProof_21 R i p ω ω' := by
  have hAevalIdentity_7 (Y : Setoid Ω) : {a | Y ω a} = {a | Y ω' a} ↔ Y ω ω' :=
    ⟨fun h => (Set.ext_iff.1 h ω').2 (Y.refl' _),
      fun h => Set.ext fun _ => ⟨fun h' => Y.trans' (Y.symm' h) h', fun h' => Y.trans' h h'⟩⟩
  simp only [encodeBound, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun h => ?_
  have hs : subfieldInProof_21 R i' p = subfieldInProof_21 R i p := by
    rcases p with (_ | _) | _
    · rfl
    · rfl
    · rw [show i = i' from Sum.inl.inj h]
  rw [hs, hAevalIdentity_7]

theorem injectiveEncodeBound_2 (R : SetoidCarrier_2 κ E Ω) : Function.Injective (C.encodeBound R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨h1, h2⟩ := (C.encodeBoundIffComapDistinct R ..).1 (congrFun h (.inl false))
    obtain ⟨h3, -⟩ := (C.encodeBoundIffComapDistinct R ..).1 (congrFun h (.inl true))
    rw [show i = i' from Sum.inl.inj h1, show ω = ω' from h2, show r = r' from Sum.inr.inj h3]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · rw [C.P.inj (funext fun p => Sum.inr.inj (congrFun h p))]

variable [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω']

def inlGt (R : SetoidCarrier_2 κ E Ω) : InjInjectiveCatData (MoveCarrier E) where
  U := (ρ × κ × Ω) ⊕ C.P.U
  X := ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  c := Sum.elim (fun u => C.v u.1 u.2.1) C.P.c
  l := C.encodeBound R
  inj := C.injectiveEncodeBound_2 R

def wt (R : SetoidCarrier_2 κ E Ω) (β : κ → ℝ) : (C.inlGt R).X → ℝ := Sum.elim (fun a => Sum.elim β 0 a.1) C.mvPolynomialInProof_57

def matrixDep_2 (R : SetoidCarrier_2 κ E Ω) (β : κ → ℝ) : ℝ := (C.inlGt R).val C.φ (.inl false) (C.wt R β)

theorem inlGtNeZero_2 [Nonempty Ω] (R : SetoidCarrier_2 κ E Ω) : ∃ u, (C.inlGt R).c u ≠ 0 := by
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  · exact ⟨.inl (r, i, Classical.arbitrary Ω), Int.cast_ne_zero.2 h⟩
  · exact ⟨.inr u, h⟩

theorem matrixDepBound_3 [Nonempty Ω] (R : SetoidCarrier_2 κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, β i ≤ β' i + c) :
    C.matrixDep_2 R β ≤ C.matrixDep_2 R β' + c := by
  refine InjInjectiveCatData.addBound_90 _ _ (C.inlGtNeZero_2 R) ?_
  rintro (⟨r, i, ω⟩ | u)
  · exact h i
  · exact le_add_of_nonneg_right hc

theorem matrixDepBound_2 [Nonempty Ω'] {R' : SetoidCarrier_2 κ E Ω'} {R : SetoidCarrier_2 κ E Ω} (e : Ω' → Ω) (he : Function.Injective e)
    (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) : C.matrixDep_2 R' β ≤ C.matrixDep_2 R β := by
  refine InjInjectiveCatData.valuationLeMul_2 (N := C.inlGt R) (N' := C.inlGt R') _ _ (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id)
    ?_ ?_ ?_ (C.inlGtNeZero_2 R') ?_
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') p hp
    · obtain ⟨h1, h2⟩ := (C.encodeBoundIffComapDistinct R ..).1 hp
      refine (C.encodeBoundIffComapDistinct R' ..).2 ⟨h1, ?_⟩
      rcases p with (_ | _) | _
      exacts [he h2, h _ _ _ h2, h _ _ _ h2]
    · cases hp
    · cases hp
    · exact congrArg Sum.inr (Sum.inr.inj hp)
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', ω'⟩ | u', h'⟩ := hu (.inl false)
      · obtain rfl : e ω' = ω := ((C.encodeBoundIffComapDistinct R ..).1 h').2
        exact ⟨.inl (r, i, ω'), rfl⟩
      · cases h'
    · exact ⟨.inr u, rfl⟩
  · rintro (_ | _) <;> exact le_rfl

theorem matrixDepIdentity [Nonempty Ω'] {R' : SetoidCarrier_2 κ E Ω'} {R : SetoidCarrier_2 κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.matrixDep_2 R' β = C.matrixDep_2 R β :=
  have : Nonempty Ω := ⟨e (Classical.arbitrary Ω')⟩
  le_antisymm (C.matrixDepBound_2 e e.injective (fun q a b => (h q a b).1) β)
    (C.matrixDepBound_2 e.symm e.symm.injective (fun q a b h' => by simpa using (h q _ _).2 h') β)

theorem matrixDepIdentity_3 [Nonempty Ω] [Fintype M] [Nonempty M] (R : SetoidCarrier_2 κ E Ω) {S : Finset (MoveCarrier E)} (ho : .inl false ∈ S)
    (β : κ → ℝ) : C.matrixDep_2 (setoidCarrier R S M) β = C.matrixDep_2 R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 := InjInjectiveCatData.catEqLog (N := C.inlGt R) (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl) (C.inlGtNeZero_2 R)
    (C.wt R β)
  refine Eq.trans ?_ (h1.trans (le_antisymm ?_ ?_))
  · refine InjInjectiveCatData.aevalEqC (N := (C.inlGt R).cat Sum.isLeft ho m₀) (N' := C.inlGt (setoidCarrier R S M)) _ _
      (Sum.elim (fun u => ⟨(.inl (u.1, u.2.1, u.2.2.1), u.2.2.2), .inl rfl⟩) fun u => ⟨(.inr u, m₀), .inr rfl⟩)
      ?_ ?_ ?_ (C.inlGtNeZero_2 _) ?_
    · rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, h⟩
      · exact ⟨.inl (r, i, ω, m), rfl⟩
      · obtain rfl : m = m₀ := h.resolve_left Bool.false_ne_true
        exact ⟨.inr u, rfl⟩
    · rintro (_ | _) <;> rfl
    · rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') p
      · refine Prod.ext_iff.trans (((C.encodeBoundIffComapDistinct R ..).and Iff.rfl).trans
          (Iff.trans ?_ (C.encodeBoundIffComapDistinct (setoidCarrier R S M) ..).symm))
        rw [iffSubfieldSetoidCarrier ho, and_assoc]
        by_cases hp : p ∈ S <;> simp [InjInjectiveCatData.cat, hp]
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => congrArg Sum.inr (Sum.inr.inj (congrArg Prod.fst h)),
          fun h => Prod.ext (congrArg Sum.inr (Sum.inr.inj h)) rfl⟩
    · rintro (_ | _) <;> rfl
  all_goals
    refine (InjInjectiveCatData.addBound_90 _ _ (C.inlGtNeZero_2 R) (c := 0) ?_).trans_eq (add_zero _)
    rintro (_ | _) <;> simp [inlGt, wt, encodeBound, comapDistinct]

theorem matrixDepIdentity_2 [Nonempty Ω] (R : SetoidCarrier_2 κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (MoveCarrier E)) (ho : ∀ k, .inl false ∈ S k) {R' : SetoidCarrier_2 κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, inlInr_44 p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.matrixDep_2 R' β = C.matrixDep_2 R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω β with
  | zero =>
    simp only [univ_eq_empty, sum_empty, add_zero]
    exact C.matrixDepIdentity (Equiv.prodUnique _ _) (fun p a b => by simp [h]) β
  | succ q ih =>
    have h0 : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    have hq : Nonempty (∀ k : Fin q, Fin (n k.succ)) := ⟨fun k => ⟨0, hn _⟩⟩
    let e : (Ω × Fin (n 0)) × (∀ k : Fin q, Fin (n k.succ)) ≃ Ω × ∀ k, Fin (n k) :=
      (Equiv.prodAssoc ..).trans ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.matrixDepIdentity (R' := fun p => (R' p).comap e) e (fun _ _ _ => Iff.rfl),
      ih (setoidCarrier R (S 0) (Fin (n 0))) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        fun p a b => (h p _ _).trans (by simp [e, iffSetoidCarrierInlInr, Fin.forall_fin_succ, and_assoc]),
      C.matrixDepIdentity_3 R (ho 0)]
    congr 1
    funext i
    rw [Fin.sum_univ_succ, Fintype.card_fin]
    ring

end RealDepData
end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
