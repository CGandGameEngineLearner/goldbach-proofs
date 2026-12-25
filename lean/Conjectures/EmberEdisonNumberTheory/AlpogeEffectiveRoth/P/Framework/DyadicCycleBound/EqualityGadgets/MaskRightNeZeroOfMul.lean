module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.MaskedFourVertexModel

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace mvPowerSeries_6

def zMod_7 : Fin 4 → Fin 4 := ![0, 2, 0, 1]
def normLeC : Fin 4 → Bool := ![false, false, true, true]
lemma condEqS : ∀ s, condInProof_2 (zMod_7 s) (normLeC s) = s := by decide
lemma condEqB : ∀ v b, normLeC (condInProof_2 v b) = b := by decide

section maskInProof_2
variable {J O : Type} [Fintype J] [Fintype O] {N N' : ℕ}
def ArithmeticAbelianHeightsCondition_4 (ε : Bool → O ≃ Fin N) (m : Option Bool → J → F) (d : J → F) (L : Fin N' → F) (u : Bool → O → F) : Prop :=
  (∀ k, L k = submoduleGtAct (m none · = 1) d k) ∧ ∀ b j, u b j = submoduleGtAct (m (some b) · = 1) d (ε b j)

lemma condIdentity_6 (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (d : Fin 4 → J → F) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, (adjoinEqTop (∀ v, ArithmeticAbelianHeightsCondition_4 ε m (d v) L fun b => u (condInProof_2 v b)) : submoduleInProof_3) =
      adjoinEqTop (MaskCondition m d) := by
  rw [← Fintype.sum_prod_type']
  refine sumIdentity_19 (fun a h ch e hm v v' hl => ?_) fun h => ⟨(fun k => submoduleGtAct (m none · = 1) (d 0) k,
    fun s j => submoduleGtAct (m (some (normLeC s)) · = 1) (d (zMod_7 s)) (ε (normLeC s) j)), fun v => ⟨fun k => ?_, fun b j => ?_⟩,
    fun a ha => Prod.ext (funext (ha 0).1) (funext₂ fun s j => ?_)⟩
  · rcases ch with _ | b
    · exact (iffValTransLe (Equiv.refl (Fin N')) h0 _ _).1 (fun k => ((h v).1 k).symm.trans ((h v').1 k)) e hm
    · refine (iffValTransLe (ε b) (h1 b) _ _).1 (fun k => ((h v).2 b k).symm.trans ?_) e hm
      exact (congrArg (a.2 · k) (hl : condInProof_2 v b = condInProof_2 v' b)).trans ((h v').2 b k)
  · exact (iffValTransLe (Equiv.refl (Fin N')) h0 _ _).2 (fun e he => h none e he 0 v trivial) k
  · simp only [condEqB]
    refine (iffValTransLe (ε b) (h1 b) _ _).2 (fun e he => h (some b) e he _ v ?_) j
    have := condEqS (condInProof_2 v b)
    rwa [condEqB] at this
  · have := (ha (zMod_7 s)).2 (normLeC s) j
    simpa only [condEqS] using this

lemma condInProof_6 (ε : Bool → O ≃ Fin N) {m : Option Bool → J → F} (h0 : wt (m none) ≤ N')
    (h1 : ∀ b, wt (m (some b)) ≤ N) (T : Fin 4 → (J → F) → submoduleInProof_3) :
    ∑ L : Fin N' → F, ∑ u : Fin 4 → O → F, ∏ v, ∑ d, adjoinEqTop (ArithmeticAbelianHeightsCondition_4 ε m d L fun b => u (condInProof_2 v b)) * T v d =
      ∑ d : Fin 4 → J → F, adjoinEqTop (MaskCondition m d) * ∏ v, T v (d v) := by
  simp only [← sumIdentity_8, prod_mul_distrib, prodIdentity, ← condIdentity_6 ε h0 h1, sum_mul]
  rw [sum_comm (γ := Fin 4 → J → F)]
  exact sum_congr rfl fun L _ => sum_comm
end maskInProof_2

def surjectiveIffValuation (x w : ℕ) (b : Bool) : addSubgroupInProof x w ≃ Fin (x * w) :=
  ((cond b Fin.revPerm (Equiv.refl _)).prodCongr (Equiv.refl _)).trans finProdFinEquiv
lemma addIdentity_389 {x w : ℕ} (j : addSubgroupInProof x w) : (surjectiveIffValuation x w false j : ℕ) = j.2 + w * j.1 := rfl
lemma addIdentity_456 {x w : ℕ} (j : addSubgroupInProof x w) : (surjectiveIffValuation x w true j : ℕ) = j.2 + w * (x - (j.1 + 1)) := rfl

def MvPolynomialSubringCondition (w c P : ℕ) : Prop := P ≤ c * w ∧ c * w < P + w
lemma MvPolynomialSubringCondition.toPIdentity {w c c' P : ℕ} (h : MvPolynomialSubringCondition w c P) (h' : MvPolynomialSubringCondition w c' P) : c = c' := by
  have k : ∀ {a b}, MvPolynomialSubringCondition w a P → MvPolynomialSubringCondition w b P → a ≤ b := fun {a b} h h' =>
    Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := w) (by have := h.2; have := h'.1; rw [Nat.succ_mul]; omega))
  exact (k h h').antisymm (k h' h)
lemma submoduleEqOne_5 {w x P : ℕ} (hw : 0 < w) (h : P ≤ x * w) : ∑ c : Fin (x + 1), (adjoinEqTop (MvPolynomialSubringCondition w c P) : submoduleInProof_3) = 1 := by
  have h1 := Nat.div_mul_le_self (P + w - 1) w
  have h2 := Nat.lt_div_mul_add (a := P + w - 1) hw
  refine (sumIdentity_19 (p := True) (fun _ _ => trivial) fun _ => ?_).trans oneIdentity_4
  have hc : MvPolynomialSubringCondition w ((P + w - 1) / w) P := ⟨by omega, by omega⟩
  exact ⟨⟨_, Nat.div_lt_of_lt_mul (by rw [mul_add, mul_comm]; omega)⟩, hc, fun c h => Fin.ext (h.toPIdentity hc)⟩

namespace MaskedFourVertexModel
variable {E intermediateFieldInProof_6 Y Bl subalgebraInProof_5 : Type} [Fintype E] [Fintype Bl] [Fintype intermediateFieldInProof_6] [Fintype subalgebraInProof_5] (S : MaskedFourVertexModel (subalgebraInProof_5 → F) E intermediateFieldInProof_6 Y)
  {x w N : ℕ} (i : ℕ) (Q : intermediateFieldInProof_6 → ℕ → Prop) (q : Bl × subalgebraInProof_5 ⊕ Fin N ↪ Fin w)

def filterLocal (c : ℕ) (v : Fin 4) (cd : Bl → subalgebraInProof_5 → F) (L : Fin N → F) (y : Bl → Y → F) (u : Bool → addSubgroupInProof (x + 1) w → F) :
    submoduleInProof_3 := adjoinEqTop (S.IsAlgebraicSubringCondition Q cd ∧ MvPolynomialSubringCondition w c (wt (S.maskSubmodule cd (some false)))) *
  ∑ d : Bl × E → F, adjoinEqTop (ArithmeticAbelianHeightsCondition_4 (surjectiveIffValuation (x + 1) w) (S.maskSubmodule cd) d L u) * S.trdegEqCardinal i v cd y d

def ring (e : Bl × Y → addSubgroupInProof x w) (c : Fin (x + 1)) (v : Fin 4)
    (y : Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w → F) : submoduleInProof_3 :=
  adjoinEqTop (∀ k, (¬ ∃ a, q a = k) → y (.inl k) = 0) * S.filterLocal i Q c v (fun b k => y (.inl (q (.inl (b, k)))))
    (fun k => y (.inl (q (.inr k)))) (fun b r => y (.inr (.inl (e (b, r))))) fun b j => y (.inr (.inr (b, j)))

variable {S i Q q} {e : Bl × Y → addSubgroupInProof x w}
lemma cIdentity_7 {c c' v v' y y'} (h : S.ring i Q q e c v y ≠ 0) (h' : S.ring i Q q e c' v' y' ≠ 0)
    (hy : ∀ k, y (.inl k) = y' (.inl k)) : c = c' := by
  have k := (prodIdentityIndep (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  have k' := (prodIdentityIndep (left_ne_zero_of_mul (right_ne_zero_of_mul h'))).2
  simp only [hy] at k
  exact Fin.ext (k.toPIdentity k')

lemma inrEqZero_2 (hm : ∀ cd : Bl → subalgebraInProof_5 → F, wt (S.maskSubmodule cd (some false)) + wt (S.maskSubmodule cd (some true)) ≤ x * w) {c v y}
    (h : S.ring i Q q e c v y ≠ 0) (b j) (hj : j.1.1 < c.1 ↔ b = true) : y (.inr (.inr (b, j))) = 0 := by
  have k := (prodIdentityIndep (left_ne_zero_of_mul (right_ne_zero_of_mul h))).2
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  refine ((prodIdentityIndep (left_ne_zero_of_mul hd)).2 b j).trans (valueEqZero_265 ?_ _)
  have := hm fun b k => y (.inl (q (.inl (b, k))))
  cases b
  · have := Nat.mul_le_mul_left w (not_lt.1 (by simpa using hj) : c.1 ≤ j.1.1)
    refine k.1.trans ?_
    rw [addIdentity_389, mul_comm]; omega
  · have h1 : j.1.1 + 1 ≤ c := hj.2 rfl
    have h2 := c.2
    have h3 := Nat.mul_le_mul_left w (show x + 1 ≤ (x + 1 - (j.1.1 + 1)) + c by omega)
    have h4 := k.2
    rw [addIdentity_456]
    rw [mul_add, mul_add, mul_comm w x, mul_comm w c] at h3
    omega

lemma elimIdentity_36 (hw : 0 < w)
    (hm : ∀ cd : Bl → subalgebraInProof_5 → F, wt (S.maskSubmodule cd (some false)) + wt (S.maskSubmodule cd (some true)) ≤ x * w)
    (hN : ∀ cd : Bl → subalgebraInProof_5 → F, S.IsAlgebraicSubringCondition Q cd → wt (S.maskSubmodule cd none) ≤ N) (X : Fin 4 × addSubgroupInProof x w → F) :
    ∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → addSubgroupInProof (x + 1) w → F, ∏ v, S.ring i Q q e c v
      (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (condInProof_2 v p.1) p.2)) =
    S.matrixNeNatAbs i Q fun b v r => X (v, e (b, r)) := by
  have h4 : ∀ p : Prop, ∏ _v : Fin 4, (adjoinEqTop p : submoduleInProof_3) = adjoinEqTop p := fun p => by rw [prodIdentity]; simp
  simp only [ring, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum]
  rw [sum_congr rfl fun (c : Fin (x + 1)) _ => rangeIdentity_6 0 q q.injective fun a => ∑ u : Fin 4 → addSubgroupInProof (x + 1) w → F, ∏ v,
    S.filterLocal i Q c v (fun b k => a (.inl (b, k))) (fun k => a (.inr k)) (fun b r => X (v, e (b, r)))
      fun b j => u (condInProof_2 v b) j, sum_comm, inlEqSum, matrixNeNatAbs, ← sumIdentity_10]
  refine sum_congr rfl fun cd _ => ?_
  simp only [filterLocal, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, h4, ← mul_sum, ← sum_mul, ← mulIdentity_11]
  by_cases hA : S.IsAlgebraicSubringCondition Q fun b k => cd (b, k)
  swap
  · simp only [valueEqZero_9 hA, zero_mul]
  have := hm fun b k => cd (b, k)
  rw [submoduleEqOne_5 hw (by omega), mul_one, termMaskSubmodule, condInProof_6 _ (hN _ hA)]
  rintro (_ | _) <;> rw [add_mul] <;> omega

lemma submoduleCard_12 [V : Val] (hS : S.IntermediateFieldValMaskMaskData V i) (hw : 0 < w) {σ Z : ℕ} (h1 : card Bl + 1 ≤ Z) (h2 : w ≤ Z)
    (h3 : card (Bl × E) + (x + 1) * w ≤ Z) (h4 : card (Bl × E) + N ≤ Z) (hσ : Z ≤ 2 ^ σ) (c v) :
    submoduleInProof_14 (10 ^ 6 * (card intermediateFieldInProof_6 + 1) * Z * (σ + 2) ^ 3) (S.ring i Q q e c v) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  let ι := Fin w ⊕ addSubgroupInProof x w ⊕ Bool × addSubgroupInProof (x + 1) w
  let cd : (ι → F) → Bl → subalgebraInProof_5 → F := fun y b k => y (.inl (q (.inl (b, k))))
  have lc : ∀ b k, CompCondition (cd · b k) := fun _ _ => CompCondition.existsArithmeticAbelianHeights _
  have hInlIdentity_10 : ∀ b k, CompCondition fun y : ι ⊕ Bl × E → F => cd (fun j => y (.inl j)) b k := fun b k => (lc b k).supportEqAlgebraMap Sum.inl
  have p1 := submoduleGt fun k : Fin w => submoduleGt_2 (ι := ι) (CompCondition.existsArithmeticAbelianHeights (.inl k)) (CompCondition.existsArithmeticAbelianHeights (.inl k)) (CompCondition.existsArithmeticAbelianHeights (.inl k))
    fun z _ _ => (¬ ∃ a, q a = k) → z = 0
  have p2 := submoduleGt_3 (submoduleGt_22 hS lc Q) (submoduleGtElim (hS.mask (some false)) lc
    (submoduleGt_17 (a := fun y p => y (.inr p)) (fun _ => CompCondition.existsArithmeticAbelianHeights _) (MvPolynomialSubringCondition w c)))
  have p3Impl := submoduleGtElim (hS.mask none) hInlIdentity_10 (submoduleGtOut (Equiv.refl (Fin N)) (act := fun y p => y (.inr p))
    (val := fun y p => y (.inl (.inr p))) (out := fun y k => y (.inl (.inl (.inl (q (.inr k)))))) (h4.trans hσ)
    (fun _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.existsArithmeticAbelianHeights _)
  have primrecGtPair := submoduleGt fun b : Bool => submoduleGtElim (hS.mask (some b)) hInlIdentity_10 (submoduleGtOut (surjectiveIffValuation (x + 1) w b)
    (act := fun y p => y (.inr p)) (val := fun y p => y (.inl (.inr p)))
    (out := fun y j => y (.inl (.inl (.inr (.inr (b, j)))))) (h3.trans hσ)
    (fun _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.existsArithmeticAbelianHeights _)
  have primrecGt := submoduleGt_34 hS hInlIdentity_10 v (y := fun y b r => y (.inl (.inr (.inl (e (b, r)))))) (d := fun y p => y (.inr p))
    (fun _ _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.existsArithmeticAbelianHeights _
  refine submoduleInProof_27 (p1.mul (p2.mul (submoduleCard ((submoduleGt_3 p3Impl primrecGtPair).mul primrecGt)))) ?_
  simp only [Fintype.card_fin, Fintype.card_bool]
  have a1 : Z * 1 ≤ Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
  have a2 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h3
  have a3 := Nat.mul_le_mul_right ((σ + 2) ^ 3) h4
  have a4Impl : (card intermediateFieldInProof_6 + 1) * (card Bl + 1) ≤ (card intermediateFieldInProof_6 + 1) * (Z * (σ + 2) ^ 3) := Nat.mul_le_mul_left _ (by omega)
  simp only [mul_assoc] at a2 a3 a4Impl ⊢
  generalize Z * (σ + 2) ^ 3 = U at *
  rw [add_mul (card intermediateFieldInProof_6) 1 U] at *
  omega
end MaskedFourVertexModel
end mvPowerSeries_6
end
end ArithmeticProofFramework.DyadicCycleBound
