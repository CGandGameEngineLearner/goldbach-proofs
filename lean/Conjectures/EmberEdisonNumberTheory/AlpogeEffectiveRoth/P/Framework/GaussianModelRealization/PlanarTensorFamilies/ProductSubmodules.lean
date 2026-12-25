module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.CardBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
open kroneckerMapTraceEnd
open Flat (Vleft)
variable (F : Flat) {a b : kroneckerMapTraceEnd}

theorem vleftIdentity {V : Type} [Fintype V] [DecidableEq V] (y : V → EuclideanPlane) : F.g y = Vleft y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [TensorValuation.g, F.const _ _ fun u => hV.elim u, zero_div, ← vleftEqZero (V := V) 0]
    exact congrArg Vleft (Subsingleton.elim ..)
  · exact F.vleftIdentity y

theorem subsingletonElimEq (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.zMod_7 F = a.finsuppStrictBound := by
  rw [zMod_7, show a.wt = 0 from Subsingleton.elim .., GNonnegMonoGNonnegData.sSupIdentity_2 _ ha, polynomialGNonnegEqPolynomial,
    F.const _ _ fun u => hV.elim u, zero_add]

theorem valueNeZero_20 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec x x', _root_.mul_ne_zero hx hx'⟩

theorem submatrixIdentity_7 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).zMod_7 F = a.zMod_7 F + b.zMod_7 F := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 ha
  obtain ⟨x₁, -⟩ := Function.ne_iff.1 hb
  let y : a.V ⊕ b.V → EuclideanPlane := Sum.elim a.y b.y
  have h1 := sSupIdentity_11 F.toTensorValuation y (pushNeZero ha Sum.inl) (pushNeZero hb Sum.inr)
    (fun o α => ∑ v with Sum.inl v = o, a.wt v (α v)) fun o β => ∑ v with Sum.inr v = o, b.wt v (β v)
  rw [sSupIdentity_4 _ _ ha, sSupIdentity_4 _ _ hb] at h1
  let : ∀ v : a.V ⊕ b.V, Fintype ((a.mul b).X v) := (a.mul b).hFinitePlaceIdentity
  have h2 : (polynomialGNonneg F.toTensorValuation y).sSupInProof_2 (X := (a.mul b).X) (a.mul b).T (a.mul b).wt =
      (polynomialGNonneg F.toTensorValuation a.y).sSupInProof_2 a.T a.wt + (polynomialGNonneg F.toTensorValuation b.y).sSupInProof_2 b.T b.wt := by
    refine Eq.trans (le_antisymm ?_ ?_) h1
    · refine (polynomialGNonneg F.toTensorValuation y).sSupBound_2 (X := (a.mul b).X) (Y := fun _ => (∀ v, a.X v) × ∀ v, b.X v)
        (Sum.rec (fun v x => (Function.update x₀ v x, x₁)) fun v x => (x₀, Function.update x₁ v x))
        (fun z => congrArg₂ (· * ·) (congrArg a.T (funext fun _ => (Function.update_self ..).symm))
          (congrArg b.T (funext fun _ => (Function.update_self ..).symm))) (valueNeZero_20 ha hb) ?_
      rintro (v | v) x
      · simp only [Sum.inl.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, add_zero]
        exact (congrArg (a.wt v) (Function.update_self ..)).ge
      · simp only [Sum.inr.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, zero_add]
        exact (congrArg (b.wt v) (Function.update_self ..)).ge
    · refine (polynomialGNonneg F.toTensorValuation y).sSupBound_2 (X := fun _ => (∀ v, a.X v) × ∀ v, b.X v) (Y := (a.mul b).X)
        (Sum.rec (fun v x => x.1 v) fun v x => x.2 v) (fun z => by rfl)
        (valueNeZero_9 (pushNeZero ha _) (pushNeZero hb _)) ?_
      rintro (v | v) x <;> simp [mul, filter_eq']
  change (polynomialGNonneg F.toTensorValuation y).sSupInProof_2 (X := (a.mul b).X) (a.mul b).T (a.mul b).wt + (a.finsuppStrictBound + b.finsuppStrictBound) = _
  rw [h2, zMod_7, zMod_7]
  ring

open Classical in
@[reducible] def productSubmodules {M : Type} [Fintype M] (Y : M → kroneckerMapTraceEnd) : kroneckerMapTraceEnd where
  V := Σ m, (Y m).V
  X p := (Y p.1).X p.2
  T z := ∏ m, (Y m).T fun l => z ⟨m, l⟩
  y p := (Y p.1).y p.2
  wt p := (Y p.1).wt p.2
  finsuppStrictBound := ∑ m, (Y m).finsuppStrictBound

theorem productSubmodulesEqSum {M : Type} [Fintype M] (Y : M → kroneckerMapTraceEnd) (z : ∀ p, (productSubmodules Y).X p) :
    (productSubmodules Y).supportLeUniv z = ∑ m, (Y m).supportLeUniv fun l => z ⟨m, l⟩ := by
  have : (productSubmodules Y).supportLeUniv z = ∑ p : Σ m, (Y m).V, (Y p.1).wt p.2 (z p) + ∑ m, (Y m).finsuppStrictBound := rfl
  rw [this, Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem productSubmodulesNeZero {M : Type} [Fintype M] {Y : M → kroneckerMapTraceEnd} (h : ∀ m, (Y m).T ≠ 0) : (productSubmodules Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem productSubmodulesGt_4 {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → kroneckerMapTraceEnd) :
    (productSubmodules Y).MatrixTranslateIsSymmPhaseCases (productSubmodules fun m => Y (e m)) :=
  MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove (a := productSubmodules Y) (b := productSubmodules fun m => Y (e m)) (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => by
      rw [productSubmodulesEqSum, productSubmodulesEqSum]
      exact (e.sum_comp fun m => (Y m).supportLeUniv fun l => z ⟨m, l⟩).ge

theorem productSubmodulesEqSum_3 {M : Type} [Fintype M] [IsEmpty M] (Y : M → kroneckerMapTraceEnd) (h : ∀ m, (Y m).T ≠ 0) :
    (productSubmodules Y).zMod_7 F = ∑ m, (Y m).zMod_7 F := by
  rw [subsingletonElimEq F (a := productSubmodules Y) ⟨fun p => isEmptyElim p.1⟩ (productSubmodulesNeZero h)]
  simp

theorem productSubmodulesIdentity_4 {M : Type} [Fintype M] (Y : Option M → kroneckerMapTraceEnd) (h : ∀ m, (Y m).T ≠ 0) :
    (productSubmodules Y).zMod_7 F = ((Y none).mul (productSubmodules fun m => Y (some m))).zMod_7 F := by
  refine le_antisymm (MatrixTranslateIsSymmPhaseCases.zModBound F ?_ (productSubmodulesNeZero h)) (MatrixTranslateIsSymmPhaseCases.zModBound F ?_ (valueNeZero_20 (h _) (productSubmodulesNeZero fun _ => h _)))
  · refine MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove (a := productSubmodules Y) (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (fun _ _ => True) (Sum.rec (fun _ x => x) fun _ x => x)
      (fun z _ => by exact Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((productSubmodulesEqSum Y z).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (inlIdentity_4 ..).trans (congrArg _ (productSubmodulesEqSum ..))).le
  · refine MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove (b := productSubmodules Y)
      (fun p => match p with | ⟨none, l⟩ => .inl l | ⟨some m, l⟩ => .inr ⟨m, l⟩)
      (fun p => match p with | ⟨none, _⟩ => rfl | ⟨some _, _⟩ => rfl) (fun _ _ => True)
      (fun p => match p with | ⟨none, _⟩ => fun x => x | ⟨some _, _⟩ => fun x => x)
      (fun z _ => Eq.symm (Fintype.prod_option _)) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((productSubmodulesEqSum ..).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (inlIdentity_4 ..).trans (congrArg _ (productSubmodulesEqSum ..))).ge

theorem productSubmodulesEqSum_2 {M : Type} [Fintype M] (Y : M → kroneckerMapTraceEnd) (h : ∀ m, (Y m).T ≠ 0) : (productSubmodules Y).zMod_7 F = ∑ m, (Y m).zMod_7 F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → kroneckerMapTraceEnd, (∀ m, (Y m).T ≠ 0) → (productSubmodules Y).zMod_7 F = ∑ m, (Y m).zMod_7 F)
    (fun M' M _ e ih Y h => ?_) (fun Y h => ?_) (fun M _ ih Y h => ?_) M
  · let : Fintype M' := .ofEquiv M e.symm
    rw [← e.sum_comp, ← ih (fun m => Y (e m)) fun m => h _]
    refine le_antisymm (MatrixTranslateIsSymmPhaseCases.zModBound F (productSubmodulesGt_4 e Y) (productSubmodulesNeZero h)) ?_
    have := MatrixTranslateIsSymmPhaseCases.zModBound F (productSubmodulesGt_4 e.symm fun m => Y (e m)) (productSubmodulesNeZero fun m => h _)
    simpa only [e.apply_symm_apply] using this
  · exact productSubmodulesEqSum_3 F Y h
  · rw [productSubmodulesIdentity_4 F Y h, submatrixIdentity_7 F (h _) (productSubmodulesNeZero fun _ => h _), ih _ fun _ => h _, Fintype.sum_option]

@[reducible] def pow (a : kroneckerMapTraceEnd) (n : ℕ) : kroneckerMapTraceEnd where
  V := a.V
  X v := Fin n → a.X v
  T := tensorPower n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  finsuppStrictBound := n * a.finsuppStrictBound

theorem mulIdentity_327 (ha : a.T ≠ 0) (n : ℕ) : (pow a n).zMod_7 F = n * a.zMod_7 F := by
  rw [zMod_7, zMod_7, mul_add, ← GNonnegMonoGNonnegData.sSupIdentity_3 _ ha]

theorem sumIdentity_138 (a : kroneckerMapTraceEnd) (n : ℕ) (z : ∀ v, (pow a n).X v) : (pow a n).supportLeUniv z = ∑ i, a.supportLeUniv fun v => z v i := by
  have : (pow a n).supportLeUniv z = ∑ v : a.V, ∑ i, a.wt v (z v i) + n * a.finsuppStrictBound := rfl
  rw [this, sum_comm]
  simp [supportLeUniv, sum_add_distrib]

open Classical in
@[reducible] def lab (a : kroneckerMapTraceEnd) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) : kroneckerMapTraceEnd :=
  { pow a n with T := fun z => if logLeFinrank c (z u) = k then tensorPower n a.T z else 0 }

theorem sBound_14 (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (lab a u c n k).T ≠ 0 → (lab a u c n k).zMod_7 F ≤ n * s) : a.zMod_7 F ≤ s := by
  classical
  rw [zMod_7, ← le_sub_iff_add_le]
  refine GNonnegMonoGNonnegData.sBound_5 _ ha fun n τ hp => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hp
  have hT (z : ∀ v, Fin n → a.X v) (hz : ∀ v, logLeFinrank (fun a => a) (z v) = τ v) :
      zMemRange (fun _ a => a) a.T n τ z = (lab a u c n (logLeFinrank c (z₀ u))).T z :=
    (iteEqLeftEq _ _ hz).trans
      (ite_eq_left (keySumIdentityEq c ((hz u).trans (finProdFinEquivEq hz₀ u).symm))).symm
  have h0 : (lab a u c n (logLeFinrank c (z₀ u))).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, hT z₀ (finProdFinEquivEq hz₀) ▸ hz₀⟩
  have h1 := (polynomialGNonneg F.toTensorValuation a.y).addLeMul_3 (n := 1) (T := (lab a u c n (logLeFinrank c (z₀ u))).T)
    (wt := (pow a n).wt) (w := gNonneg a.wt τ) (fun _ x _ => x) (fun v x => logLeFinrank (fun a => a) x = τ v)
    (fun z hz => by simp [tensorPower, hT z hz]) (fun _ => valueEqZero_70 _ _)
    (fun z hz => by simp [sumIdentity_38 a.wt hz]) hp
  have h2 : (polynomialGNonneg F.toTensorValuation a.y).sSupInProof_2 (lab a u c n (logLeFinrank c (z₀ u))).T (pow a n).wt + n * a.finsuppStrictBound ≤ n * s := h n _ h0
  rw [Nat.cast_one, one_mul] at h1
  linarith

end ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
