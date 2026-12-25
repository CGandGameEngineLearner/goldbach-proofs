module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.RecLoc

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (Vleft)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem kroneckerMapTraceEnd.sumIdentity_646 (a : kroneckerMapTraceEnd) (g : ∀ v, a.X v → ℕ) (e : ℕ) (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.evalIffShift fun x => if ∑ v, g v (x v) = e then a.T x else 0).TotalDegreeTopCondition a := by
  classical
  let A (v : a.V) (x x' : ∀ v, a.X v) : Polynomial ℚ := if x v = x' v then Polynomial.X ^ g v (x v) else 0
  have hA (x x') : ∏ v, A v x x' = if x = x' then Polynomial.X ^ ∑ v, g v (x v) else 0 := by
    simp only [A, prod_ite_zero, prod_pow_eq_pow_sum, mem_univ, forall_true_left, funext_iff]
  refine ⟨{ Z := a.V, place := a.y, p := id, p' := id, hp := fun _ => rfl, hp' := fun _ => rfl, A := A
            loc := fun v _ _ _ _ h h' => by simp only [A, h v rfl, h' v rfl] }, e, fun x i hi => ?_,
    fun x x' _ hx => ?_⟩
  · change ∀ v, a.X v at x
    change (∑ x', (∏ v, A v x x') * Polynomial.C (a.T x')).coeff i =
      if i = e then if ∑ v, g v (x v) = e then a.T x else 0 else 0
    simp only [hA, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      one_mul]
    by_cases h0 : a.T x = 0
    · simp [h0]
    · have := h x h0
      split_ifs <;> first | rfl | omega
  · obtain rfl : x = x' := funext fun v => not_not.1 fun hvImpl => hx v (ite_eq_right hvImpl)
    exact le_rfl

theorem vleftLeAdd_3 (hs : 0 ≤ s) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l, ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : Vleft (integralIdentityIdentity_2 s t u k).y ≤ s + 4 * R := by
  have h₀ (p q : EuclideanPlane) : dist (p + q) q = ‖p‖ := by simp
  have h₁ := vleftBound_2 (integralIdentityIdentity_2 s t u k).y (Sum.elim (fun _ => !₂[0, s]) fun _ => 0) hR (by
    rintro (l | l)
    · exact (h₀ (t.d l) _).trans_le (ht l)
    · exact (dist_zero_right _).trans_le (hu l))
  have h₂ := vleftBound (Sum.elim (fun _ : t.L => (!₂[0, s] : EuclideanPlane)) fun _ : u.L => 0) ![!₂[0, s], 0] (by
    rintro (l | l)
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩])
  have h₃ : dist (!₂[0, s] : EuclideanPlane) 0 = s := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [vleftEqDist, h₃] at h₂
  exact h₁.trans (add_le_add h₂ (mul_le_mul_of_nonneg_right Real.pi_le_four hR))

omit [Fintype A] in
theorem mvPolynomialMatrix.normLeR_3 {a : ι → mvPolynomialMatrix A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(detEqFromCols a).d o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  exacts [norm_zero.trans_le hR, h i l]

variable (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A)

theorem adjoinIdentityEqInl_2 (s : ℝ) (m : Matrix κ ι ℚ) (z) : (adjoinIdentity s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (adjoinIdentity s b a fun _ _ => 1).T z := by
  refine Eq.symm ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans (sum_congr rfl fun α _ => ?_)))
  by_cases hβ : z (.inl none) = β.1
  · by_cases hα : z (.inr none) = α.1
    · rw [hβ, hα, ← mul_assoc, ← mul_assoc, mul_ite, mul_one, mul_zero]
    · have h := mvPolynomialMatrix.valueEqZero_88 (a := a) (z := fun l => z (.inr l)) hα
      exact (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ h)).trans (mul_eq_zero_of_right _ h).symm
  · have h (c : ℚ) : c * _ * (mvPolynomialMatrix.detEqFromCols a).T α (fun l => z (.inr l)) = 0 := mul_eq_zero_of_left
      (mul_eq_zero_of_right _ (mvPolynomialMatrix.valueEqZero_88 (a := b) (z := fun l => z (.inl l)) hβ)) _
    exact (mul_eq_zero_of_right _ (h _)).trans (h _).symm

theorem adjoinIdentityIdentity_9 (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (adjoinIdentity s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (adjoinIdentity s b a fun _ _ => 1).T z = T z) :
    adjoinIdentity s b a m' = (adjoinIdentity s b a m).evalIffShift T :=
  congrArg (adjoinIdentity s b a m).evalIffShift (funext fun z => (adjoinIdentityEqInl_2 b a s m' z).trans (h z))

theorem adjoinIdentityEqInl (s : ℝ) (m : Matrix κ ι ℚ) (z) : (adjoinIdentity s b a m).supportLeUniv z =
    (mvPolynomialMatrix.detEqFromCols b).supportLeUniv (fun l => z (.inl l)) + (mvPolynomialMatrix.detEqFromCols a).supportLeUniv (fun l => z (.inr l)) - s * Real.log (Fintype.card A) :=
  (kroneckerMapTraceEnd.addIdentity_55 ..).trans ((congrArg (· + _) (inlIdentity_5 ..)).trans (sub_eq_add_neg ..).symm)

theorem adjoinIdentityEqZero : (adjoinIdentity s b a 0).ex F G = 0 :=
  kroneckerMapTraceEnd.valueEqZero_84 F G (funext fun z => (adjoinIdentityEqInl_2 b a s 0 z).trans (zero_mul _))

theorem adjoinIdentityBound_3 (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (adjoinIdentity s b a (∑ j, m j)).ex F G ≤ ∑ j, (adjoinIdentity s b a (m j)).ex F G := by
  have hV : Vleft (adjoinIdentity s b a 0).y ≤ G :=
    (vleftLeAdd_3 hs _ _ (fun _ _ => 0) hR (mvPolynomialMatrix.normLeR_3 hR hb) (mvPolynomialMatrix.normLeR_3 hR ha)).trans hG
  refine le_trans (le_of_eq (congrArg (kroneckerMapTraceEnd.ex F G) (adjoinIdentityIdentity_9 b a s 0 _ _ fun z => ?_)))
    (kroneckerMapTraceEnd.hasSumGtFactorial F (adjoinIdentity s b a 0) (fun j => (adjoinIdentity s b a (m j)).T) h0 hV)
  refine (congrArg (· * _) (Matrix.sum_apply ..)).trans ((sum_mul ..).trans (Eq.symm ?_))
  exact (Finset.sum_apply ..).trans (sum_congr rfl fun j _ => adjoinIdentityEqInl_2 b a s (m j) z)

theorem adjoinIdentityBound_8 [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (adjoinIdentity s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (adjoinIdentity s b a m).ex F s := by
  obtain rfl : dec = fun μ μ' => Classical.propDecidable (μ = μ') := Subsingleton.elim ..
  classical
  let c : ∀ v, (adjoinIdentity s b a m).X v → M :=
    Sum.rec (Option.rec ρ fun _ _ => default) (Option.rec γ fun _ _ => default)
  let S : Finset (adjoinIdentity s b a m).V := {.inl none, .inr none}
  have hc : (adjoinIdentity s b a m).ExpMulCondition_2 S c := fun z hz => by
    have e := h _ _ (left_ne_zero_of_mul ((adjoinIdentityEqInl_2 b a s m z).symm.trans_ne hz))
    have hvImpl : ∀ v ∈ S, c v (z v) = ρ (z (.inl none)) := fun v hvImpl => by
      rcases mem_insert.1 hvImpl with rfl | hvImpl
      · rfl
      · obtain rfl := mem_singleton.1 hvImpl
        exact e.symm
    exact fun u hu v hv' => (hvImpl u hu).trans (hvImpl v hv').symm
  have hV : s ≤ Vleft fun v : S => (adjoinIdentity s b a m).y v := by
    have h₁ := vleftBound ![(0 : EuclideanPlane) + !₂[0, s], 0] (fun v : S => (adjoinIdentity s b a m).y v) fun j => by
      refine subset_convexHull ℝ _ ?_
      fin_cases j
      exacts [⟨⟨.inl none, mem_insert_self ..⟩, rfl⟩, ⟨⟨.inr none, mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩]
    rw [vleftEqDist] at h₁
    refine le_trans (le_of_eq ?_) h₁
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs.le]
  refine le_trans (le_of_eq (sum_congr rfl fun μ _ => congrArg (kroneckerMapTraceEnd.ex F s) ?_))
    (kroneckerMapTraceEnd.sumBound_33 F (adjoinIdentity s b a m) S c hc (mem_insert_self ..) hs hV)
  refine adjoinIdentityIdentity_9 b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr Iff.rfl (adjoinIdentityEqInl_2 b a s m z).symm (zero_mul _))

theorem adjoinIdentityBound_7 (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (hG : 0 < G) : (adjoinIdentity s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (adjoinIdentity s b a m).ex F G := by
  let g : ∀ v, (adjoinIdentity s b a m).X v → ℕ := Sum.rec (Option.rec ρ fun _ _ => 0) (Option.rec γ fun _ _ => 0)
  have hg (z : ∀ v, (adjoinIdentity s b a m).X v) : ∑ v, g v (z v) = ρ (z (.inl none)) + γ (z (.inr none)) :=
    (Fintype.sum_sum_type fun v => g v (z v)).trans (congrArg₂ (· + ·)
      ((Fintype.sum_option fun v => g (.inl v) (z (.inl v))).trans ((congrArg _ sum_const_zero).trans (add_zero _)))
      ((Fintype.sum_option fun v => g (.inr v) (z (.inr v))).trans ((congrArg _ sum_const_zero).trans (add_zero _))))
  refine le_trans (le_of_eq (congrArg (kroneckerMapTraceEnd.ex F G) ?_)) ((kroneckerMapTraceEnd.sumIdentity_646 (adjoinIdentity s b a m) g e fun z hz =>
    (h _ _ (left_ne_zero_of_mul ((adjoinIdentityEqInl_2 b a s m z).symm.trans_ne hz))).trans (hg z).ge).sumLeCard F hG)
  refine adjoinIdentityIdentity_9 b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr (iff_of_eq (congrArg (· = e) (hg z).symm)) (adjoinIdentityEqInl_2 b a s m z).symm (zero_mul _))

omit [Fintype A] in
theorem mvPolynomialMatrix.addIdentity_224 (c : ℝ) (z) : (detEqFromCols fun i => (a i).up c).supportLeUniv z = (detEqFromCols a).supportLeUniv z + c := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (detEqFromCols fun i => (a i).up c).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + c) ((add_zero _).trans (Fintype.sum_option fun o => (detEqFromCols a).wt o (z o)))).trans ?_
  exact add_right_comm ..

theorem adjoinIdentityEqExp (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (adjoinIdentity s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (adjoinIdentity s b a m).ex F G := by
  refine Eq.trans (kroneckerMapTraceEnd.zXConditionEq F G ((adjoinIdentity s b a m).up (c + c'))
    (adjoinIdentity s (fun k => (b k).up c) (fun i => (a i).up c') m).wt (adjoinIdentity s b a m).finsuppStrictBound fun z => ?_) (kroneckerMapTraceEnd.expIdentity_8 F _ _)
  have key {x y x' y' w : ℝ} (h : x' = x + c) (h' : y' = y + c') : x' + y' - w = x + y - w + (c + c') := by linarith
  exact (adjoinIdentityEqInl (fun k => (b k).up c) (fun i => (a i).up c') s m z).trans
    ((key (mvPolynomialMatrix.addIdentity_224 b c _) (mvPolynomialMatrix.addIdentity_224 a c' _)).trans
      ((kroneckerMapTraceEnd.addIdentity_55 ..).trans (congrArg (· + (c + c')) (adjoinIdentityEqInl b a s m z))).symm)

theorem adjoinIdentityZXCondition (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (adjoinIdentity s b a m).ZXCondition (adjoinIdentity s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  refine kroneckerMapTraceEnd.ZXCondition.up (kroneckerMapTraceEnd.ZXCondition.trans ?_ (shiftUncurry (mvPolynomialMatrix.comapSubmoduleGt b f) (mvPolynomialMatrix.comapSubmoduleGt a e) _).evalDistinct) _
  rw [comapSubmoduleIdentity_10 s _ _ _ _ fun g => ?_]
  · exact kroneckerMapTraceEnd.ZXCondition.reflImpl _
  · exact Fintype.sum_equiv (f.prodCongr (Equiv.refl A)) _ _ fun β =>
      Fintype.sum_equiv (e.prodCongr (Equiv.refl A)) _ _ fun α => rfl

theorem adjoinIdentityIdentity_2 (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (adjoinIdentity s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (adjoinIdentity s b a m).ex F G := by
  refine kroneckerMapTraceEnd.notNotIteTrueEq F G ?_ (adjoinIdentityZXCondition b a m e f)
  simpa [Function.comp_assoc] using adjoinIdentityZXCondition (s := s) (b ∘ f) (a ∘ e) (m.submatrix f e) e.symm f.symm

theorem adjoinIdentityBound_2 (a' : ι' → mvPolynomialMatrix A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').ZXCondition (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (adjoinIdentity s b a' (m * q)).ex F G ≤
      (adjoinIdentity s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  rw [adjoinIdentity, adjoinIdentity, kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.expIdentity_8, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (sumLeExp_2 F s _ a a' q h _ hR ha hG))
    (Real.exp_pos _).le
  refine congrArg (fun k => (integralIdentityIdentity_2 s (mvPolynomialMatrix.detEqFromCols b) (mvPolynomialMatrix.detEqFromCols a') k).ex F G) (funext₂ fun β α => ?_)
  split_ifs <;> simp [Matrix.mul_apply]

theorem adjoinIdentityBound_6 (b' : κ' → mvPolynomialMatrix A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').ZXCondition (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG : 0 < G) :
    (adjoinIdentity s b' a (p * m)).ex F G ≤
      (adjoinIdentity s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  rw [adjoinIdentity, adjoinIdentity, kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.expIdentity_8, mul_assoc, addZeroFinCasesGt, addZeroFinCasesGt F G s (mvPolynomialMatrix.detEqFromCols b)]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (sumLeExp_2 F (-s) _ b b' (fun k k' => p k' k) (fun k k' => h k' k) _ hR hb hG)) (Real.exp_pos _).le
  refine congrArg (fun k => (integralIdentityIdentity_2 (-s) (mvPolynomialMatrix.detEqFromCols a) (mvPolynomialMatrix.detEqFromCols b') k).ex F G) (funext₂ fun α β => ?_)
  split_ifs <;> simp [Matrix.mul_apply, mul_comm]

open Classical in
private theorem adjoinIdentityEqComapSubmodule (k : κ) (i : ι) (c : ℚ) : adjoinIdentity s b a (Matrix.single k i c) =
    (integralIdentityIdentity_2 s ((mvPolynomialMatrix.detEqFromCols b).comapSubmodule (Prod.mk k)) ((mvPolynomialMatrix.detEqFromCols a).comapSubmodule (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  refine congrArg (kroneckerMapTraceEnd.up · _) (comapSubmoduleIdentity_10 s _ _ _ _ fun f => ?_).symm
  simp [Fintype.sum_prod_type, Matrix.single_apply, ite_and, eq_comm]

open Classical in
theorem adjoinIdentityMatrix_2 (k : κ) (i : ι) (c : ℚ) : (adjoinIdentity s b a (Matrix.single k i c)).ZXCondition (evalEqZero s (b k) (a i)) :=
  adjoinIdentityEqComapSubmodule b a k i c ▸ ((zXConditionGt ..).trans
    (shiftUncurry (mvPolynomialMatrix.comapSubmoduleLoc b k) (mvPolynomialMatrix.comapSubmoduleLoc a i) _).evalDistinct).up _

open Classical in
theorem zXConditionAdjoinIdentity (k : κ) (i : ι) : (evalEqZero s (b k) (a i)).ZXCondition (adjoinIdentity s b a (Matrix.single k i 1)) := by
  rw [adjoinIdentityEqComapSubmodule]
  simp only [one_mul]
  exact (shiftUncurry (mvPolynomialMatrix.locComapSubmodule_2 b k) (mvPolynomialMatrix.locComapSubmodule_2 a i) _).evalDistinct.up _

theorem adjoinIdentityLeSum (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (adjoinIdentity s b a m).ex F G ≤ ∑ k, ∑ i, (evalEqZero s (b k) (a i)).ex F G := by
  classical
  have h := adjoinIdentityBound_3 F b a hs (fun p : κ × ι => Matrix.single p.1 p.2 (m p.1 p.2)) hR hb ha hG h0
  simp only [Fintype.sum_prod_type, ← Matrix.matrix_eq_sum_single] at h
  refine h.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  convert (adjoinIdentityMatrix_2 b a k i (m k i)).sumLeCard F h0

theorem expIdentity_42 (t u : mvPolynomialMatrix A) (c c' : ℝ) :
    (evalEqZero s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (evalEqZero s t u).ex F G := by
  rw [evalEqZero, evalEqZero, addIdentity_217, kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.expIdentity_8, mul_left_comm]

end ArithmeticProofFramework.FlatRealization
