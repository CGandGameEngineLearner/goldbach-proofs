-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.SliceAtOne.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 ef2d910049b12a6532f55332679bf7abc777c4404bd1321f869a30c205845bd4.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.RootDatumMatchD

namespace V4UMPA
noncomputable section
open MvPolynomial
open scoped Matrix

/-- Right-translation `k`-algebra automorphism of `k[Bool × Fin m × Fin m]` sending `x ↦ x * g₀`. -/
def rightTransHom {k : Type} [Field k] {m : ℕ} (g₀ : (Matrix (Fin m) (Fin m) k)ˣ) :
    MvPolynomial (Bool × Fin m × Fin m) k →ₐ[k] MvPolynomial (Bool × Fin m × Fin m) k :=
  aeval fun ⟨bl, i, j⟩ =>
    if bl then ∑ l : Fin m, X (true, i, l) * C (g₀.val l j)
    else ∑ l : Fin m, C (g₀.inv i l) * X (false, l, j)

lemma eval_rightTransHom {k : Type} [Field k] {m : ℕ}
    (g₀ x : (Matrix (Fin m) (Fin m) k)ˣ) (f : MvPolynomial (Bool × Fin m × Fin m) k) :
    eval (matPt x) (rightTransHom g₀ f) = eval (matPt (x * g₀)) f := by
  change aeval (matPt x) (rightTransHom g₀ f) = aeval (matPt (x * g₀)) f
  have hcomp : (aeval (matPt x)).comp (rightTransHom g₀) = aeval (matPt (x * g₀)) := by
    apply MvPolynomial.algHom_ext; rintro ⟨bl, i, j⟩
    cases bl
    · simp only [AlgHom.comp_apply, rightTransHom, aeval_X, Bool.false_eq_true, ite_false,
        map_sum, map_mul, aeval_C, matPt]
      change ∑ l, g₀.inv i l * x.inv l j = (g₀.inv * x.inv) i j
      rw [Matrix.mul_apply]
    · simp only [AlgHom.comp_apply, rightTransHom, aeval_X, ite_true,
        map_sum, map_mul, aeval_C, matPt]
      change ∑ l, x.val i l * g₀.val l j = (x.val * g₀.val) i j
      rw [Matrix.mul_apply]
  exact congrFun (congrArg DFunLike.coe hcomp) f

lemma rightTransHom_comp {k : Type} [Field k] {m : ℕ}
    (g₁ g₂ : (Matrix (Fin m) (Fin m) k)ˣ) :
    (rightTransHom g₁).comp (rightTransHom g₂) = rightTransHom (g₁ * g₂) := by
  apply MvPolynomial.algHom_ext; rintro ⟨bl, i, j⟩
  cases bl
  · simp only [AlgHom.comp_apply, rightTransHom, aeval_X, Bool.false_eq_true, ite_false,
      map_sum, map_mul, aeval_C, algebraMap_eq]
    calc ∑ l, C (g₂.inv i l) * ∑ q, C (g₁.inv l q) * X (false, q, j)
        = ∑ q, (∑ l, C (g₂.inv i l * g₁.inv l q)) * X (false, q, j) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
      _ = ∑ q, C ((g₁ * g₂).inv i q) * X (false, q, j) :=
          Finset.sum_congr rfl fun q _ => by
            congr 2; rw [← map_sum]; congr 1
  · simp only [AlgHom.comp_apply, rightTransHom, aeval_X, ite_true,
      map_sum, map_mul, aeval_C, algebraMap_eq]
    calc ∑ l, (∑ q, X (true, i, q) * C (g₁.val q l)) * C (g₂.val l j)
        = ∑ q, X (true, i, q) * ∑ l, C (g₁.val q l * g₂.val l j) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
      _ = ∑ q, X (true, i, q) * C ((g₁ * g₂).val q j) :=
          Finset.sum_congr rfl fun q _ => by
            congr 2; rw [← map_sum]; congr 1

lemma rightTransHom_one {k : Type} [Field k] {m : ℕ} :
    rightTransHom (1 : (Matrix (Fin m) (Fin m) k)ˣ) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext; rintro ⟨bl, i, j⟩
  cases bl
  · simp [rightTransHom, Matrix.one_apply]
  · simp [rightTransHom, Matrix.one_apply]

private lemma pderiv_rightTransHom_at_one {k : Type} [Field k] {m : ℕ}
    (x₀ : (Matrix (Fin m) (Fin m) k)ˣ)
    (f : MvPolynomial (Bool × Fin m × Fin m) k) (u : Bool × Fin m × Fin m) :
    eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (pderiv u (rightTransHom x₀ f)) =
      ∑ v : Bool × Fin m × Fin m,
        eval (matPt x₀) (pderiv v f) *
          eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (pderiv u (rightTransHom x₀ (X v))) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb =>
    simp only [map_add, ha, hb, add_mul, Finset.sum_add_distrib]
  | mul_X a w ha =>
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      ha, eval_rightTransHom, eval_rightTransHom, one_mul, eval_X]
    have hRHS : ∀ v : Bool × Fin m × Fin m,
        eval (matPt x₀) (pderiv v (a * X w)) =
          eval (matPt x₀) a * (if w = v then 1 else 0) +
            eval (matPt x₀) (pderiv v a) * matPt x₀ w := fun v => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        eval_X, pderiv_X]
      have h1 : eval (matPt x₀) (Pi.single (M := fun _ => MvPolynomial (Bool × Fin m × Fin m) k) v 1 w) =
          if w = v then 1 else 0 := by
        by_cases hwv : w = v
        · subst hwv; simp
        · simp [hwv]
      rw [h1]; ring
    simp_rw [hRHS, add_mul, Finset.sum_add_distrib]
    rw [add_comm (eval (matPt x₀) a * _), add_comm (∑ v, eval (matPt x₀) a * _ * _)]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    · simp only [mul_assoc, ite_mul, one_mul, zero_mul]
      rw [← Finset.mul_sum, Finset.sum_ite_eq, if_pos (Finset.mem_univ w)]

private lemma exists_col_minor_ne_zero {k : Type} [Field k] {ι : Type} [DecidableEq ι] :
    ∀ (r : ℕ) (rows : Fin r → (ι → k)),
      LinearIndependent k rows →
      ∃ cols : Fin r ↪ ι, (Matrix.of fun i j : Fin r => rows i (cols j)).det ≠ 0 := by
  intro r
  induction r with
  | zero =>
    intro _ _
    exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, by simp⟩
  | succ r ih =>
    intro rows hli
    let rows' : Fin r → (ι → k) := fun i => rows i.castSucc
    have hli' : LinearIndependent k rows' := hli.comp Fin.castSucc (Fin.castSucc_injective r)
    obtain ⟨cols', hdet'⟩ := ih rows' hli'
    let A : Matrix (Fin r) (Fin r) k := Matrix.of fun i j => rows' i (cols' j)
    have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet'
    let w : Fin r → k := Matrix.vecMul (fun j => rows (Fin.last r) (cols' j)) A⁻¹
    have hdiff_ne : ∃ u : ι, rows (Fin.last r) u - ∑ i : Fin r, w i * rows' i u ≠ 0 := by
      by_contra hall; push Not at hall
      let coeff : Fin (r + 1) → k := Fin.snoc (fun i => -w i) 1
      have hdep : ∑ i : Fin (r + 1), coeff i • rows i = 0 := by
        funext u
        rw [Finset.sum_apply, Fin.sum_univ_castSucc]
        simp only [coeff, Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul,
          neg_mul, one_mul, Finset.sum_neg_distrib, Pi.zero_apply]
        have h0 : rows (Fin.last r) u = ∑ i : Fin r, w i * rows' i u := sub_eq_zero.mp (hall u)
        rw [h0]
        change -(∑ i : Fin r, w i * rows' i u) + ∑ i : Fin r, w i * rows' i u = 0
        exact neg_add_cancel _
      have hlast0 := Fintype.linearIndependent_iff.mp hli coeff hdep (Fin.last r)
      simp only [coeff, Fin.snoc_last] at hlast0
      exact one_ne_zero hlast0
    obtain ⟨u₀, hu₀⟩ := hdiff_ne
    have hu₀_not : u₀ ∉ Set.range cols' := by
      rintro ⟨j, rfl⟩
      apply hu₀
      have hw_eq : ∑ i : Fin r, w i * A i j = rows (Fin.last r) (cols' j) := by
        have hvm : Matrix.vecMul w A = fun j => rows (Fin.last r) (cols' j) := by
          dsimp only [w]
          rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A hA_unit, Matrix.vecMul_one]
        simpa [Matrix.vecMul, dotProduct] using congrFun hvm j
      exact sub_eq_zero.mpr hw_eq.symm
    let colsFn : Fin (r + 1) → ι := Fin.snoc cols' u₀
    have hcols_inj : Function.Injective colsFn := fun a b hab => by
      rcases Fin.eq_castSucc_or_eq_last a with ⟨a', ha⟩ | ha <;>
        rcases Fin.eq_castSucc_or_eq_last b with ⟨b', hb⟩ | hb <;>
        rw [ha, hb] at hab ⊢
      · congr 1; apply cols'.injective; simpa [colsFn] using hab
      · exfalso; apply hu₀_not; exact ⟨a', by simpa [colsFn] using hab⟩
      · exfalso; apply hu₀_not; exact ⟨b', by simpa [colsFn] using hab.symm⟩
    let cols : Fin (r + 1) ↪ ι := ⟨colsFn, hcols_inj⟩
    refine ⟨cols, ?_⟩
    intro hdet0
    let M : Matrix (Fin (r + 1)) (Fin (r + 1)) k := Matrix.of fun i j => rows i (cols j)
    have hdt : Mᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
    obtain ⟨v, hv0, hv_t⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdt
    have hv_eq : Matrix.vecMul v M = 0 := by rwa [Matrix.mulVec_transpose] at hv_t
    have hv_last : v (Fin.last r) ≠ 0 := by
      intro hvl
      have hv' : Matrix.vecMul (fun i : Fin r => v i.castSucc) A = 0 := funext fun j => by
        have h := congrFun hv_eq j.castSucc
        rw [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc] at h
        simp only [M, cols, colsFn, Matrix.of_apply, hvl, zero_mul, add_zero] at h
        simpa [A, rows', Matrix.vecMul, dotProduct] using h
      have h0' : (fun i : Fin r => v i.castSucc) = 0 := by
        have h := congrArg (fun x => Matrix.vecMul x A⁻¹) hv'
        rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hA_unit,
          Matrix.vecMul_one] at h
        exact h
      apply hv0; funext i
      exact Fin.lastCases hvl (fun i' => congrFun h0' i') i
    let w' : Fin r → k := fun i => -(v (Fin.last r))⁻¹ * v i.castSucc
    have hw'_eq : w' = w := by
      have h1 : Matrix.vecMul w' A = fun j => rows (Fin.last r) (cols' j) := funext fun j => by
        have h := congrFun hv_eq j.castSucc
        rw [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc] at h
        simp only [M, cols, colsFn, Matrix.of_apply] at h
        have hsum : ∑ i : Fin r, v i.castSucc * A i j = -v (Fin.last r) * rows (Fin.last r) (cols' j) := by
          have hz : ∑ i : Fin r, v i.castSucc * A i j + v (Fin.last r) * rows (Fin.last r) (cols' j) = 0 := by
            simpa [A, rows', cols, colsFn] using h
          rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hz
        calc ∑ i : Fin r, w' i * A i j
            = -(v (Fin.last r))⁻¹ * ∑ i : Fin r, v i.castSucc * A i j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by dsimp only [w']; ring
          _ = -(v (Fin.last r))⁻¹ * (-v (Fin.last r) * rows (Fin.last r) (cols' j)) := by rw [hsum]
          _ = rows (Fin.last r) (cols' j) := by field_simp [hv_last]
      have h := congrArg (fun x => Matrix.vecMul x A⁻¹) h1
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hA_unit, Matrix.vecMul_one] at h
      exact h
    have hlast := congrFun hv_eq (Fin.last r)
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc] at hlast
    simp only [M, cols, colsFn, Matrix.of_apply] at hlast
    have h0' : rows (Fin.last r) u₀ - ∑ i : Fin r, w i * rows' i u₀ = 0 := by
      rw [← hw'_eq]
      have hmul : ∑ i : Fin r, w' i * rows' i u₀ =
          -(v (Fin.last r))⁻¹ * ∑ i : Fin r, v i.castSucc * rows' i u₀ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by dsimp only [w']; ring
      rw [hmul]
      have hs : ∑ i : Fin r, v i.castSucc * rows' i u₀ = -v (Fin.last r) * rows (Fin.last r) u₀ := by
        have hz : ∑ i : Fin r, v i.castSucc * rows' i u₀ + v (Fin.last r) * rows (Fin.last r) u₀ = 0 := by
          simpa [rows', cols, colsFn] using hlast
        rw [neg_mul]; exact eq_neg_of_add_eq_zero_left hz
      rw [hs]; field_simp [hv_last]; ring
    exact hu₀ h0'

/-- Translate a smooth Jacobian slice of a prime group ideal `fiber = vanIdeal R` to the identity `1`! -/
theorem exists_jac_slice_at_one {k : Type} [Field k] [IsAlgClosed k] {m : ℕ}
    (R : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k)) [fiber.IsPrime]
    (hvan_R : vanIdeal R = fiber) :
    ∃ (c : ℕ) (cols : Fin c ↪ Bool × Fin m × Fin m)
      (g_k : Fin c → MvPolynomial (Bool × Fin m × Fin m) k)
      (D_k : MvPolynomial (Bool × Fin m × Fin m) k),
      (∀ i, g_k i ∈ fiber) ∧
      (∀ h ∈ fiber, ∃ M : ℕ, D_k ^ M * h ∈ Ideal.span (Set.range g_k)) ∧
      eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) D_k ≠ 0 ∧
      eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
        (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det ≠ 0 := by
  classical
  obtain ⟨c, cols₀, g₀, D₀, hg₀_mem, hD₀_not, hD₀_span, hjac₀_not⟩ := exists_jac_slice_prime fiber
  have hprod_not : D₀ * (Matrix.of fun i j : Fin c => pderiv (cols₀ j) (g₀ i)).det ∉ vanIdeal R := by
    rw [hvan_R]; intro hmem
    rcases (inferInstance : fiber.IsPrime).mem_or_mem hmem with h1 | h2
    · exact hD₀_not h1
    · exact hjac₀_not h2
  have hex : ∃ x ∈ R, eval (matPt x) D₀ ≠ 0 ∧
      eval (matPt x) (Matrix.of fun i j : Fin c => pderiv (cols₀ j) (g₀ i)).det ≠ 0 := by
    by_contra hnone; push Not at hnone
    apply hprod_not; intro x hx
    rw [map_mul]
    by_cases h1 : eval (matPt x) D₀ = 0
    · rw [h1, zero_mul]
    · rw [hnone x hx h1, mul_zero]
  obtain ⟨x₀, hx₀_R, hD₀_x, hjac₀_x⟩ := hex
  let g_k : Fin c → MvPolynomial (Bool × Fin m × Fin m) k := fun i => rightTransHom x₀ (g₀ i)
  let D_k : MvPolynomial (Bool × Fin m × Fin m) k := rightTransHom x₀ D₀
  have hmem_trans : ∀ (x : (Matrix (Fin m) (Fin m) k)ˣ), x ∈ R →
      ∀ f ∈ fiber, rightTransHom x f ∈ fiber := fun x hx f hf => by
    rw [← hvan_R] at hf ⊢; intro y hy
    rw [eval_rightTransHom]; exact hf (y * x) (R.mul_mem hy hx)
  have hg_mem : ∀ i, g_k i ∈ fiber := fun i => hmem_trans x₀ hx₀_R _ (hg₀_mem i)
  have hD_span : ∀ h ∈ fiber, ∃ M : ℕ, D_k ^ M * h ∈ Ideal.span (Set.range g_k) := fun h hh => by
    have hpre : rightTransHom x₀⁻¹ h ∈ fiber := hmem_trans x₀⁻¹ (R.inv_mem hx₀_R) h hh
    obtain ⟨M, hM⟩ := hD₀_span _ hpre
    refine ⟨M, ?_⟩
    have hmap := Ideal.mem_map_of_mem (rightTransHom x₀).toRingHom hM
    have hLHS : rightTransHom x₀ (D₀ ^ M * rightTransHom x₀⁻¹ h) = D_k ^ M * h := by
      rw [map_mul, map_pow]
      have hcomp : rightTransHom x₀ (rightTransHom x₀⁻¹ h) = h := by
        change ((rightTransHom x₀).comp (rightTransHom x₀⁻¹)) h = h
        rw [rightTransHom_comp, mul_inv_cancel, rightTransHom_one]; rfl
      rw [hcomp]
    rw [show (rightTransHom x₀).toRingHom (D₀ ^ M * rightTransHom x₀⁻¹ h) =
      rightTransHom x₀ (D₀ ^ M * rightTransHom x₀⁻¹ h) from rfl, hLHS] at hmap
    rw [Ideal.map_span] at hmap
    have hrange : (rightTransHom x₀).toRingHom '' Set.range g₀ = Set.range g_k := by
      ext q; simp [g_k]
    rwa [hrange] at hmap
  have hD_one : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) D_k ≠ 0 := by
    rw [eval_rightTransHom, one_mul]; exact hD₀_x
  have hlin_ind : LinearIndependent k (fun i : Fin c =>
      fun u : Bool × Fin m × Fin m => eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (pderiv u (g_k i))) := by
    rw [Fintype.linearIndependent_iff]; intro α hα
    have hinv_sum : ∀ v : Bool × Fin m × Fin m, ∑ i : Fin c, α i * eval (matPt x₀) (pderiv v (g₀ i)) = 0 := by
      intro v
      have hsub : ∀ (w : Bool × Fin m × Fin m),
          ∑ u : Bool × Fin m × Fin m,
            eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (pderiv u (rightTransHom x₀ (X w))) *
            eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (pderiv v (rightTransHom x₀⁻¹ (X u))) =
          if w = v then 1 else 0 := fun w => by
        have hcomp : rightTransHom x₀⁻¹ (rightTransHom x₀ (X w)) = X w := by
          change ((rightTransHom x₀⁻¹).comp (rightTransHom x₀)) (X w) = X w
          rw [rightTransHom_comp, inv_mul_cancel, rightTransHom_one]; rfl
        have h1 := pderiv_rightTransHom_at_one x₀⁻¹ (rightTransHom x₀ (X w)) v
        rw [hcomp, pderiv_X] at h1
        have hpd_const : ∀ u : Bool × Fin m × Fin m,
            eval (matPt x₀⁻¹) (pderiv u (rightTransHom x₀ (X w))) =
              eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (pderiv u (rightTransHom x₀ (X w))) := fun u => by
          rcases w with ⟨bl, i, j⟩; rcases u with ⟨bl', a, b⟩
          cases bl <;> cases bl' <;>
            simp [rightTransHom, map_sum, Derivation.leibniz, pderiv_X, Pi.single_apply,
              apply_ite (eval (matPt x₀⁻¹)), apply_ite (eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)))]
        simp_rw [hpd_const] at h1
        have hL : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
            (Pi.single (M := fun _ => MvPolynomial (Bool × Fin m × Fin m) k) v 1 w) =
            if w = v then 1 else 0 := by
          by_cases hwv : w = v
          · subst hwv; simp
          · simp [hwv]
        exact h1.symm.trans hL
      calc ∑ i : Fin c, α i * eval (matPt x₀) (pderiv v (g₀ i))
          = ∑ w, (∑ i : Fin c, α i * eval (matPt x₀) (pderiv w (g₀ i))) * (if w = v then 1 else 0) := by
            simp
        _ = ∑ w, (∑ i : Fin c, α i * eval (matPt x₀) (pderiv w (g₀ i))) *
              ∑ u, eval (matPt 1) (pderiv u (rightTransHom x₀ (X w))) *
                eval (matPt 1) (pderiv v (rightTransHom x₀⁻¹ (X u))) :=
            Finset.sum_congr rfl fun w _ => by rw [hsub w]
        _ = ∑ u, (∑ i : Fin c, α i *
              ∑ w, eval (matPt x₀) (pderiv w (g₀ i)) *
                eval (matPt 1) (pderiv u (rightTransHom x₀ (X w)))) *
              eval (matPt 1) (pderiv v (rightTransHom x₀⁻¹ (X u))) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => by ring
        _ = ∑ u, (∑ i : Fin c, α i * eval (matPt 1) (pderiv u (g_k i))) *
              eval (matPt 1) (pderiv v (rightTransHom x₀⁻¹ (X u))) :=
            Finset.sum_congr rfl fun u _ => by
              congr 1; exact Finset.sum_congr rfl fun i _ => by rw [pderiv_rightTransHom_at_one x₀ (g₀ i) u]
        _ = 0 := Finset.sum_eq_zero fun u _ => by
            have hu0 : ∑ i : Fin c, α i * eval (matPt 1) (pderiv u (g_k i)) = 0 := by
              simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hα u
            rw [hu0, zero_mul]
    let M₀ : Matrix (Fin c) (Fin c) k := Matrix.of fun i j => eval (matPt x₀) (pderiv (cols₀ j) (g₀ i))
    have hM₀_det : M₀.det ≠ 0 := by
      have hm : (eval (matPt x₀)).mapMatrix (Matrix.of fun i j : Fin c => pderiv (cols₀ j) (g₀ i)) = M₀ := rfl
      rw [← hm, ← RingHom.map_det]; exact hjac₀_x
    have hvec : M₀.vecMul α = 0 := funext fun j => by
      simpa [Matrix.vecMul, dotProduct, M₀] using hinv_sum (cols₀ j)
    have h1 := congrArg (fun w => Matrix.vecMul w M₀⁻¹) hvec
    simp only [Matrix.zero_vecMul] at h1
    have hmul : M₀ * M₀⁻¹ = 1 := Matrix.mul_nonsing_inv M₀ (isUnit_iff_ne_zero.mpr hM₀_det)
    have h2 : Matrix.vecMul (Matrix.vecMul α M₀) M₀⁻¹ = α := by
      rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one]
    exact fun i => congrFun (h2.symm.trans h1) i
  obtain ⟨cols, hdet⟩ := exists_col_minor_ne_zero c _ hlin_ind
  refine ⟨c, cols, g_k, D_k, hg_mem, hD_span, hD_one, ?_⟩
  have hm : (eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))).mapMatrix
      (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)) =
      Matrix.of fun i j : Fin c => eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (pderiv (cols j) (g_k i)) := rfl
  rw [RingHom.map_det, hm]; exact hdet

end
end V4UMPA
