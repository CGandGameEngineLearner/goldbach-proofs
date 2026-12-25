module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ImpIntermediateField
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.GateOneLeTwo

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable {V K : Type} [CommRing K]

def rowCoordinates (row : Bool) (a b : Bool → V) : Fin 4 → V := ![a true, cond row b a false, b true, cond row a b false]

lemma prod_four_eq_prod_bool_pairs (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (condSide row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, condSide] <;> ring

def cutAndInteriorCoordinates (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma cutAndInteriorCoordinates_apply (row sd b c : Bool) (cut int : Bool → V) :
    cutAndInteriorCoordinates row cut int (condInProof_2 (condSide row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma sum_over_cut_and_interior_coordinates [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (cutAndInteriorCoordinates row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun q : (Bool → V) × (Bool → V) => cutAndInteriorCoordinates row q.1 q.2) ?_ _ _ fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2 ⟨fun u => (fun t => u (condInProof_2 (condSide row false !t) !row),
    fun sd => u (condInProof_2 (condSide row sd true) row)), fun q => ?_, fun u => ?_⟩
  · ext t <;> simp [cutAndInteriorCoordinates_apply]
  · ext e; cases row <;> fin_cases e <;> rfl

lemma sum_over_option_assignments {A B : Type} [Fintype V] [Fintype A] [Fintype B] (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q o => o.elim q.1 fun p => q.2 p.1 p.2, fun z => (z none, fun a b => z (some (a, b))),
    fun _ => rfl, fun z => by ext (_ | _) <;> rfl⟩ _ _ fun _ => rfl

lemma exists_encoding_supported_assignments {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (TwoNegPosLieSubalgebraData : O → Prop)
    (h : card {o // TwoNegPosLieSubalgebraData o} = card M) : ∃ fractionRingAlgebraMap : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ TwoNegPosLieSubalgebraData o → z o = 0) → ∑ z, f z = ∑ θ : M → V, f fun o => (fractionRingAlgebraMap o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  refine ⟨fun o => if c : TwoNegPosLieSubalgebraData o then some (e ⟨o, c⟩) else none, fun f hf => ?_⟩
  refine (Fintype.sum_of_injective (fun (θ : M → V) o => (if c : TwoNegPosLieSubalgebraData o then some (e ⟨o, c⟩) else none).elim 0 θ)
    (fun θ θ' k => funext fun m => ?_) _ _ (fun z hz => ?_) fun _ => rfl).symm
  · simpa [(e.symm m).2] using congrFun k (e.symm m).1
  · by_contra hNeInProof
    refine hz ⟨fun m => z (e.symm m).1, funext fun o => ?_⟩
    by_cases c : TwoNegPosLieSubalgebraData o
    · simp [c]
    · simp [c, hf z hNeInProof o c]

lemma prod_sum_eq_sum_prod_of_unique_support {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') : ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases e : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c, v, hc⟩ := e
    have matrixLePow_4 : ∀ c' v', c' ≠ c → Φ c' v' = 0 := fun c' v' n => by_contra fun k => n (h _ _ _ _ k hc)
    rw [Fintype.sum_eq_single c fun c' n => prod_eq_zero (mem_univ v₀) (matrixLePow_4 c' v₀ n)]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c fun c' n => matrixLePow_4 c' v n
  · push Not at e
    rw [prod_eq_zero (mem_univ v₀) (by simp [e]), sum_eq_zero fun c _ => prod_eq_zero (mem_univ v₀) (e c v₀)]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool} {ψ : (Fin 4 → Fin 4 → submoduleInProof_6 l) → submoduleInProof_3}

def ElimRowCondition (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 → submoduleInProof_6 l) → submoduleInProof_3) : Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → submoduleInProof_6 l) → submoduleInProof_3, (∀ sd, GateCondition D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (condSide row sd p.1) p.2) θ)

lemma ElimRowCondition.mono {s' : ℕ} (h : ElimRowCondition D j s row M ψ) (hs : s ≤ s') : ElimRowCondition D j s' row M ψ :=
  let ⟨B, h1, h2⟩ := h; ⟨B, fun sd => (h1 sd).mono hs, h2⟩

lemma ElimRowCondition.inlGt (h : ElimRowCondition D j s row M ψ) :
    GateCondition D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → submoduleInProof_6 l => ψ fun v t => a (v, t) := by
  obtain ⟨B, h1, h2⟩ := h
  have side := fun sd => (h1 sd).comp (κ := Fin 4 × Fin 4 ⊕ M)
    (t := fun y => Sum.elim (fun p => y (.inl (condSide row sd p.1, p.2))) fun m => y (.inr m))
    (by rintro (p | m) <;> exact ElimCondition_6.existsArithmeticAbelianHeights _)
  exact ((GateCondition.inlMemInr side).mprInProof.mono (by simp)).congr fun a => h2 _

lemma ElimRowCondition.rowInProof_3 (h : GateCondition D j s fun a : Fin 4 × Fin 4 → submoduleInProof_6 l => ψ fun v t => a (v, t)) (hM : card M = 8) :
    ElimRowCondition D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  let z : Fin 4 → Fin 4 → Bool × Fin 4 ⊕ M := fun v t =>
    rowCoordinates row (fun b => Sum.inl (b, t)) (fun b => Sum.inr (q (b, t))) v
  refine ⟨fun sd w => cond sd (adjoinEqTop (∀ m, w (.inr m) = w (.inl (q.symm m)))) (ψ fun v t => w (z v t)), ?_, fun x => ?_⟩
  · rintro (_ | _)
    · exact (h.comp (t := fun w p => w (z p.1 p.2)) fun _ => ElimCondition_6.existsArithmeticAbelianHeights _).mono (by omega)
    · exact (GateCondition.eq Sum.inr fun m => Sum.inl (q.symm m)).mono (by rw [hM]; omega)
  · simp only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr, ← funext_iff, sumIdentity_4]
    congr 1; funext v t
    cases row <;> fin_cases v <;> simp [z, rowCoordinates, condSide]

abbrev elimInProof_6 := Option (Fin 4 ⊕ Bool × Fin 5)
def idealSpan {W : Type} (θ : W) (x : Fin 4 → W) (u : Bool → Fin 5 → W) : elimInProof_6 → W :=
  fun o => o.elim θ (Sum.elim x fun p => u p.1 p.2)
def isPullbackSpec_2 (B : Fin 4 → (elimInProof_6 → submoduleInProof_6 l) → submoduleInProof_3) (x : Fin 4 → Fin 4 → submoduleInProof_6 l) : submoduleInProof_3 :=
  ∑ θ, ∑ u : Fin 4 → Fin 5 → submoduleInProof_6 l, ∏ v, B v (idealSpan θ (x v) fun c => u (condInProof_2 v c))

def rowIdealSpan (B : Fin 4 → (elimInProof_6 → submoduleInProof_6 l) → submoduleInProof_3) (row sd : Bool) (x : Bool × Fin 4 → submoduleInProof_6 l)
    (z : Option (Bool × Fin 5) → submoduleInProof_6 l) : submoduleInProof_3 :=
  ∑ i : Fin 5 → submoduleInProof_6 l, ∏ b, B (condSide row sd b)
    (idealSpan (z none) (fun t => x (b, t)) fun c => if c = row then i else fun q => z (some (b == sd, q)))

variable {B : Fin 4 → (elimInProof_6 → submoduleInProof_6 l) → submoduleInProof_3}

omit [Val] in
lemma rowIdentity_12 (row : Bool) (x : Fin 4 → Fin 4 → submoduleInProof_6 l) :
    isPullbackSpec_2 B x = ∑ z, ∏ sd, rowIdealSpan B row sd (fun p => x (condSide row sd p.1) p.2) z := by
  simp only [isPullbackSpec_2, sum_over_cut_and_interior_coordinates row, prod_four_eq_prod_bool_pairs row, cutAndInteriorCoordinates_apply]
  exact (sum_over_option_assignments _).trans (sum_congr rfl fun z _ => sumIdentity_8 fun sd (i : Fin 5 → submoduleInProof_6 l) =>
    ∏ b, B (condSide row sd b) (idealSpan (z none) (x (condSide row sd b)) fun c =>
      if c = row then i else fun q => z (some (b == sd, q))))

lemma rowGt_3 (hB : ∀ v, GateCondition D j s (B v)) (fractionRingAlgebraMap : Option (Bool × Fin 5) → Option M) (row sd : Bool) :
    GateCondition D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → submoduleInProof_6 l =>
      rowIdealSpan B row sd (fun p => a (.inl p)) fun o => (fractionRingAlgebraMap o).elim 0 fun m => a (.inr m) := by
  have filterLocal := fun b => (hB (condSide row sd b)).comp (κ := (Bool × Fin 4 ⊕ M) ⊕ Fin 5)
    (t := fun y => idealSpan ((fractionRingAlgebraMap none).elim 0 fun m => y (.inl (.inr m))) (fun t => y (.inl (.inl (b, t))))
      fun c => if c = row then fun q => y (.inr q)
        else fun q => (fractionRingAlgebraMap (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m))) (by
      rintro (_ | t | ⟨c, q⟩)
      · exact ElimCondition_6.opt _ _
      · exact ElimCondition_6.existsArithmeticAbelianHeights _
      · by_cases e : c = row <;> simp only [idealSpan, e, Option.elim_some, Sum.elim_inr, ite_true, ite_false]
        exacts [ElimCondition_6.existsArithmeticAbelianHeights _, ElimCondition_6.opt _ _])
  exact ((GateCondition.inlMemInr filterLocal).mprInProof.mono (by simp)).congr fun a => rfl

omit [Val] in
lemma valueEqZero_653 {aevalIff_3 : Fin 5 → Prop} (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ aevalIff_3 q → y (some (.inr (!row, q))) = 0)
    {x z} (h : rowIdealSpan B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ aevalIff_3 q) : z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (prod_ne_zero_iff.1 hi (!t) (mem_univ _)) q hq
  simpa [idealSpan] using this

lemma ElimRowCondition.aevalEqRange (hB : ∀ v, GateCondition D j s (B v)) (aevalIff_3 : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ aevalIff_3 q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, aevalIff_3 p.2} = card M) :
    ElimRowCondition D j (5 * 2 ^ l + 2 * s) row M (isPullbackSpec_2 B) := by
  obtain ⟨fractionRingAlgebraMap, hrd⟩ := exists_encoding_supported_assignments (V := submoduleInProof_6 l) (K := submoduleInProof_3) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, aevalIff_3 p.2) (by convert hM)
  refine ⟨_, rowGt_3 hB fractionRingAlgebraMap row, fun x => ?_⟩
  rw [rowIdentity_12 row x, hrd]
  · rfl
  rintro z hz (_ | ⟨t, q⟩) ho
  · simp at ho
  · exact valueEqZero_653 h0 (prod_ne_zero_iff.1 hz false (mem_univ _)) t (by simpa using ho)

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
