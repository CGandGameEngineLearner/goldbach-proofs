module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules3
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.PolynomialBound2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.Pattern
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ExpBound

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (Vleft)

def ExpMulCondition (F F' : Flat) : Prop := ∀ x : LabelledTensor EuclideanPlane, F'.val x = F.val { x with y := fun v => recInProof_2 (x.y v) }

def kroneckerMapTraceEnd.ExpMulCondition_2 (a : kroneckerMapTraceEnd) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace kroneckerMapTraceEnd
variable (F : Flat) {G : ℝ} {a b c : kroneckerMapTraceEnd}

theorem valueNonneg_16 (G : ℝ) (a : kroneckerMapTraceEnd) : 0 ≤ a.ex F G := by
  unfold ex
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem expIdentity_20 (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.zMod_7 F / G) := ite_eq_right h
theorem valueEqZero_147 (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

theorem expBound_157 (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.zMod_7 F ≤ b.zMod_7 F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases h0 : a.T = 0
  · exact (valueEqZero_147 F G h0).trans_le (mul_nonneg (valueNonneg_16 F G b) (Real.exp_pos _).le)
  · rw [expIdentity_20 F G h0, expIdentity_20 F G (h h0).1, ← Real.exp_add, ← add_div]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h h0).2 hG.le)

theorem expBoundLe (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.zMod_7 F ≤ b.zMod_7 F) : a.ex F G ≤ b.ex F G := by
  simpa using expBound_157 F hG (s := 0) (by simpa using h)

theorem valuePos_29 (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := (Real.exp_pos _).trans_eq (expIdentity_20 F G h).symm
theorem powIdentity_34 (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : kroneckerMapTraceEnd) : a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases h0 : a.T = 0
  · rw [valueEqZero_147 F G h0, valueEqZero_147 F G' h0, Real.zero_rpow (div_pos hG hG').ne']
  · rw [expIdentity_20 F G h0, expIdentity_20 F G' h0, ← Real.exp_mul, div_mul_div_cancel₀ hG.ne']

theorem zModIdentity_21 (a : kroneckerMapTraceEnd) (c : ℝ) : (a.up c).zMod_7 F = a.zMod_7 F + c := (add_assoc ..).symm
theorem expIdentity_8 (a : kroneckerMapTraceEnd) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [valueEqZero_147 F G h0, valueEqZero_147 F G (a := a.up c) h0, mul_zero]
  · rw [expIdentity_20 F G h0, expIdentity_20 F G (a := a.up c) h0, zModIdentity_21, add_div, Real.exp_add, mul_comm]

theorem ZXCondition.reflImpl (a : kroneckerMapTraceEnd) : a.ZXCondition a := Relation.ReflTransGen.refl
theorem ZXCondition.trans (h : a.ZXCondition b) (h' : b.ZXCondition c) : a.ZXCondition c := Relation.ReflTransGen.trans h h'
theorem MatrixTranslateIsSymmPhaseCases.evalDistinct (h : a.MatrixTranslateIsSymmPhaseCases b) : a.ZXCondition b := Relation.ReflTransGen.single h

theorem ZXCondition.locComapSubmodule (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.supportLeUniv z ≤ b.supportLeUniv fun v => r v (z (h v))) : a.ZXCondition b :=
  MatrixTranslateIsSymmPhaseCases.evalDistinct (IteNeRightIffFlatTheory.MatrixTranslateIsSymmPhaseCases.locComapSubmodule h hy f r hT hw)
theorem ZXCondition.zModBound (h : a.ZXCondition b) (h0 : a.T ≠ 0) : a.zMod_7 F ≤ b.zMod_7 F := IteNeRightIffFlatTheory.ZXCondition.zModBound F h h0
theorem ZXCondition.sumLeCard (h : a.ZXCondition b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  expBoundLe F hG fun h0 => ⟨IteNeRightIffFlatTheory.ZXCondition.lamNeZero h h0, IteNeRightIffFlatTheory.ZXCondition.zModBound F h h0⟩
theorem TotalDegreeTopCondition.sumLeCard (h : a.TotalDegreeTopCondition b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  expBoundLe F hG fun h0 => ⟨IteNeRightIffFlatTheory.TotalDegreeTopCondition.lamNeZero h h0, IteNeRightIffFlatTheory.TotalDegreeTopCondition.zModBound F h h0⟩

theorem submatrixIdentity_7 (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).zMod_7 F = a.zMod_7 F + b.zMod_7 F := IteNeRightIffFlatTheory.submatrixIdentity_7 F ha hb
theorem mulIdentity_46 (a b : kroneckerMapTraceEnd) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [valueEqZero_147 F G ha, zero_mul]
    exact valueEqZero_147 F G (funext fun _ => mul_eq_zero_of_left (congrFun ha _) _)
  by_cases hb : b.T = 0
  · rw [valueEqZero_147 F G hb, mul_zero]
    exact valueEqZero_147 F G (funext fun _ => mul_eq_zero_of_right _ (congrFun hb _))
  rw [expIdentity_20 F G ha, expIdentity_20 F G hb, expIdentity_20 F G (IteNeRightIffFlatTheory.valueNeZero_20 ha hb), submatrixIdentity_7 F ha hb, add_div,
    Real.exp_add]

theorem zModEqVleft {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → EuclideanPlane) :
    (mvPolynomialIdentity M y).zMod_7 F = Vleft y * Real.log (Fintype.card M) := by
  classical
  have hT : (mvPolynomialIdentity M y).T = equalityTensor (A := M) univ := funext fun z : V → M => by
    by_cases h : ∀ u v, z u = z v
    · exact (ite_eq_left h).trans (ite_eq_left fun u _ v _ => h u v).symm
    · exact (ite_eq_right h).trans (ite_eq_right fun h' => h fun u v => h' u (mem_univ u) v (mem_univ v)).symm
  rw [← IteNeRightIffFlatTheory.vleftIdentity F, ← F.mvPolynomialIdentity, ← polynomialGNonnegEqPolynomial, ← GNonnegMonoGNonnegData.sSupIdentity_2 _ (neIffArbitrary _)]
  exact (add_zero _).trans (congrArg (fun T => (polynomialGNonneg F.toTensorValuation y).sSupInProof_2 (X := fun _ => M) T 0) hT)

theorem hasSumGtFactorial {ι : Type} [Fintype ι] (a : kroneckerMapTraceEnd) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G) (h : Vleft a.y ≤ G) :
    (a.evalIffShift (∑ i, T i)).ex F G ≤ ∑ i, (a.evalIffShift (T i)).ex F G := by
  classical
  by_cases h0 : ∑ i, T i = 0
  · exact (valueEqZero_147 F G (a := a.evalIffShift _) h0).trans_le (sum_nonneg fun _ _ => valueNonneg_16 ..)
  have h1 := mul_le_mul_of_nonneg_right
    ((polynomialGNonneg F.toTensorValuation a.y).expDistinct T a.wt ((IteNeRightIffFlatTheory.vleftIdentity F a.y).trans_le h) hG h0) (Real.exp_pos (a.finsuppStrictBound / G)).le
  rw [← Real.exp_add, ← add_div, sum_mul, sum_filter] at h1
  refine (expIdentity_20 F G (a := a.evalIffShift _) h0).trans_le (h1.trans_eq (sum_congr rfl fun i _ => ?_))
  split_ifs with hi
  · rw [← Real.exp_add, ← add_div]
    exact (expIdentity_20 F G (a := a.evalIffShift _) hi).symm
  · exact (valueEqZero_147 F G (a := a.evalIffShift _) (not_not.1 hi)).symm

open Classical in
theorem sumBound_33 {M : Type} [Fintype M] (a : kroneckerMapTraceEnd) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.ExpMulCondition_2 S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ Vleft fun v : S => a.y v) :
    ∑ m, (a.evalIffShift fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  set T : M → (∀ v, a.X v) → ℚ := fun m x => if c v₀ (x v₀) = m then a.T x else 0 with hT
  by_cases h0 : a.T = 0
  · refine (sum_eq_zero fun m _ => valueEqZero_147 F G (funext fun x => ?_)).trans_le (valueNonneg_16 ..)
    exact (ite_congr rfl (fun _ => congrFun h0 x) fun _ => rfl).trans (ite_self _)
  rw [expIdentity_20 F G h0, ← Fintype.sum_subtype_add_sum_subtype (T · ≠ 0),
    sum_eq_zero (s := (univ : Finset {m // ¬T m ≠ 0})) fun m _ => valueEqZero_147 F G (not_not.1 m.2), add_zero]
  exact (sum_congr rfl fun m _ => expIdentity_20 F G m.2).trans_le
    (IteNeRightIffFlatTheory.expBound_52 F a S c hc h₀ hG h (fun m : {m // T m ≠ 0} => m.1) (fun m => m.2) Subtype.val_injective)

theorem expBound_16 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : kroneckerMapTraceEnd) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.ExpMulCondition_2 S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → EuclideanPlane) (hG : 0 < G) :
    (a.recGt v₀ (c v₀) q).ex F G ≤ a.ex F G *
      Real.exp ((Vleft (Sum.elim (fun v : S => a.y v) q) - Vleft fun v : S => a.y v) * Real.log (Fintype.card M) / G) :=
  expBound_157 F hG fun h => by
    classical
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    have h0 : a.T ≠ 0 := Function.ne_iff.2 ⟨_, (ite_ne_right_iff.1 hz).2⟩
    exact ⟨h0, IteNeRightIffFlatTheory.vleftBound_5 F a v₀ q c h0 S hc h₀⟩

theorem evalDistinct_6 {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : kroneckerMapTraceEnd) (v₀ : a.V) (c : a.X v₀ → M)
    (q : Q → EuclideanPlane) : a.ZXCondition (a.recGt v₀ c q) := MatrixTranslateIsSymmPhaseCases.evalDistinct (IteNeRightIffFlatTheory.inrInlUniv a v₀ c q)

theorem expBound_64 {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M] [MulAction.IsPretransitive Γ M] [Fintype Q]
    [DecidableEq Q] (a : kroneckerMapTraceEnd) (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M) (hc : ∀ g x, c (ρ v₀ g x) = g • c x)
    (q : Q → EuclideanPlane) (hG : 0 < G) :
    a.ex F G * Real.exp ((Vleft (Sum.elim a.y q) - Vleft a.y) * Real.log (Fintype.card M) / G) ≤
      (a.recGt v₀ c q).ex F G := by
  rw [mul_comm, ← expIdentity_8]
  refine expBoundLe F hG fun h0 => ⟨IteNeRightIffFlatTheory.MatrixTranslateIsSymmPhaseCases.lamNeZero (IteNeRightIffFlatTheory.inrInlUniv ..) h0, ?_⟩
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨c', rfl⟩ : ∃ c' : ∀ v, a.X v → M, c' v₀ = c :=
    ⟨Function.update (fun _ _ => c (x v₀)) v₀ c, Function.update_self ..⟩
  exact (zModIdentity_21 ..).trans_le (IteNeRightIffFlatTheory.vleftBound_6 F a v₀ q c' ρ h0 hT hw hc)

theorem zModBound_16 {M : Type} [Fintype M] (a : kroneckerMapTraceEnd) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → kroneckerMapTraceEnd)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.recInProof_3 v₀ fun x => (Y (c x)).zMod_7 F).ex F G ≤ (a.recInl_2 v₀ c Y).ex F G :=
  expBoundLe F hG fun h0 => ⟨IteNeRightIffFlatTheory.valueNeZero_149 v₀ c h0 hY, IteNeRightIffFlatTheory.zModBound_14 F v₀ c h0 hY⟩

open Classical in
theorem zModBound_8 {M : Type} [Fintype M] (a : kroneckerMapTraceEnd) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.ExpMulCondition_2 S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → kroneckerMapTraceEnd) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.recInl_2 v₀ (c v₀) Y).ex F G ≤ (a.recInProof_3 v₀ fun x => (Y (c v₀ x)).zMod_7 F).ex F G *
      Real.exp ((Vleft (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) - Vleft fun v : S => a.y v) *
        Real.log (Fintype.card M) / G) := by
  refine le_trans ?_ (expBound_16 F (a.recInProof_3 v₀ fun x => (Y (c v₀ x)).zMod_7 F) S c hc h₀ _ hG)
  refine le_trans (expBoundLe F hG fun h => ?_) ((IteNeRightIffFlatTheory.recGtInl v₀ (c v₀) _ _).evalDistinct.sumLeCard F hG)
  have h0 : a.T ≠ 0 := fun h0 => h (funext fun _ => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := IteNeRightIffFlatTheory.MatrixTranslateIsSymmPhaseCases.lamNeZero (IteNeRightIffFlatTheory.inrInlUniv a v₀ (c v₀) fun p : Σ m, (Y m).V => (Y p.1).y p.2) h0
  exact ⟨h1, IteNeRightIffFlatTheory.zModLeRecGt F v₀ (c v₀) h0 hY⟩

theorem addLePow_11 (a : kroneckerMapTraceEnd) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hG : 0 < G) :
    (a.leftInvSourceEq ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.leftInvSourceEq y w c).ex F G ^ (1 - θ) * (a.leftInvSourceEq y' w' c').ex F G ^ θ := by
  by_cases h0 : a.T = 0
  · exact (ite_eq_left h0).trans_le
      (mul_nonneg (Real.rpow_nonneg (valueNonneg_16 ..) _) (Real.rpow_nonneg (valueNonneg_16 ..) _))
  have h := (sSupGt F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) (sub_nonneg.2 hθ.2) hθ.1
    (sub_add_cancel ..)
  have hex (y w c) : (a.leftInvSourceEq y w c).ex F G = Real.exp (((polynomialGNonneg F.toTensorValuation y).sSupInProof_2 a.T w + c) / G) := ite_eq_right h0
  rw [hex, hex, hex, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ((add_le_add_left h _).trans_eq ?_) hG.le)
  simp only [smul_eq_mul]
  ring

theorem evalIffEqZMod_2 (hF : F.IsPositivelyHomogeneous) (a : kroneckerMapTraceEnd) {t : ℝ} (ht : 0 ≤ t) : (a.evalIff t).zMod_7 F = t * a.zMod_7 F :=
  (congrArg (· + t * a.finsuppStrictBound) (sSupIdentity_10 F hF a.y a.wt ht)).trans (mul_add ..).symm
theorem evalIffIdentity_4 (hF : F.IsPositivelyHomogeneous) (a : kroneckerMapTraceEnd) {t : ℝ} (ht : 0 < t) : (a.evalIff t).ex F (t * G) = a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [valueEqZero_147 F G h0, valueEqZero_147 F _ (a := a.evalIff t) h0]
  · rw [expIdentity_20 F G h0, expIdentity_20 F _ (a := a.evalIff t) h0, evalIffEqZMod_2 F hF a ht.le, mul_div_mul_left _ _ ht.ne']

theorem shiftEqZMod (a : kroneckerMapTraceEnd) (h : a.T ≠ 0) (c : EuclideanPlane) : (a.shift c).zMod_7 F = a.zMod_7 F :=
  have _ := h
  congrArg (· + a.finsuppStrictBound) (sSupIdentity_9 F a.y a.wt c)

theorem zModIdentity_65 {F F' : Flat} (h : ExpMulCondition F F') (a : kroneckerMapTraceEnd) : a.zMod_7 F' = a.matrixGeneralLinearGroup.zMod_7 F := by
  have h1 (n : ℕ) (R : (∀ v, Fin n → a.X v) → ℚ) : F'.val (labelledTensor R a.y) = F.val (labelledTensor R fun v => recInProof_2 (a.y v)) := h _
  change _ = (polynomialGNonneg F.toTensorValuation fun v => recInProof_2 (a.y v)).sSupInProof_2 a.T a.wt + a.finsuppStrictBound
  simp only [zMod_7, GNonnegMonoGNonnegData.sSupInProof_2, polynomialGNonnegEqPolynomial, h1]
end kroneckerMapTraceEnd

theorem existsFlat (F : Flat) (h : F.IsPositivelyHomogeneous) : ∃ F' : Flat, F'.IsPositivelyHomogeneous ∧ ExpMulCondition F F' := existsFlat_3 F h
theorem ExpMulCondition.symm {F F' : Flat} (h : ExpMulCondition F F') : ExpMulCondition F' F := fun x => by
  have h2 (p : EuclideanPlane) : recInProof_2 (recInProof_2 p) = p := by
    ext i
    fin_cases i <;> simp [recInProof_2]
  simp only [h _, h2]

end ArithmeticProofFramework.FlatRealization
