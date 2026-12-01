import New.Colmez.GlobalIntertwiningGL

/-!
# The unramified part of the constant term for complex `s`, `Re s > 1`

The statements of `GlobalIntertwining.lean` and `GlobalIntertwiningGL.lean` on the half plane
`Re s > 1` (there: real `s > 1`):

* `entireRayHeckeL_eq_exp_neg_tsum_log`: for a non-principal narrow ray-class character `η` and
  `Re s > 1`, `L(s, η) = exp (-∑_v log (1 - η(v) q_v^{-s}))` (the tree's Euler product in
  logarithmic form, `New.eq_exp_neg_tsum_log_of_mulHom`);
* `hasProd_eulerQuotC`: `∏_{v ∉ S} (1 - η(v) q_v^{-(s+1)}) / (1 - η(v) q_v^{-s})
  = (L(s, η) / L(s+1, η)) / ∏_{v ∈ S} (…)`;
* **`hasProd_intertwining_GL_complex`**, **`hasProd_intertwining_quadChar_GL_complex`**: the
  product over the unramified places of the local intertwining integrals at `(g_v, u_v)` is
  `L(s, η) / L(s+1, η)` divided by the Euler quotients of `S`, times the finite product of the
  normalised terms — for `η = P.quadChar`, `g ∈ GL₂(𝔸_k)`, `u ∈ k^×`.

The summability of the logarithms of the Euler factors at complex `s = σ + it` is the tree's
statement at real `σ` for the coefficients `η(v) q_v^{-it}` of absolute value at most `1`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Complex DedekindZetaZeroFree MeasureTheory Matrix

open scoped Classical

variable {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}

/-- `q_v^{-s} = q_v^{-it} · q_v^{-σ}` for `s = σ + it`. -/
lemma q_cpow_neg_eq (v : FinPlace k) (s : ℂ) :
    (v.q : ℂ) ^ (-s) = (v.q : ℂ) ^ (-((s.im : ℂ) * I)) * (v.q : ℂ) ^ (-((s.re : ℝ) : ℂ)) := by
  have hq : (v.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_one.trans v.one_lt_q).ne'
  rw [← Complex.cpow_add _ _ hq]
  congr 1
  conv_lhs => rw [← Complex.re_add_im s]
  ring

/-- The coefficients `η(v) q_v^{-it}` have absolute value at most `1`. -/
lemma norm_twist_le_one (hm : m ≠ ⊥) (η : RayClassCharacter k m) (t : ℝ) (v : FinPlace k) :
    ‖η v.asIdeal * (v.q : ℂ) ^ (-((t : ℂ) * I))‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans v.one_lt_q)]
  have hre : (-((t : ℂ) * I)).re = 0 := by simp
  rw [hre, Real.rpow_zero, mul_one]
  exact norm_rayClassChar_le_one k hm η _

/-- The logarithms of the Euler factors are summable for `Re s > 1`. -/
lemma summable_log_euler (hm : m ≠ ⊥) (η : RayClassCharacter k m) {s : ℂ} (hs : 1 < s.re) :
    Summable fun v : FinPlace k ↦ Complex.log (1 + -(η v.asIdeal * (v.q : ℂ) ^ (-s))) := by
  have h := summable_log_one_add_neg_mul_cpow_of_norm_le_one
    (a := fun v : FinPlace k ↦ η v.asIdeal * (v.q : ℂ) ^ (-((s.im : ℂ) * I)))
    (norm_twist_le_one hm η s.im) hs
  refine h.congr fun v ↦ ?_
  rw [q_cpow_neg_eq v s, mul_assoc]

/-- The Euler factors do not vanish for `Re s > 1`. -/
lemma euler_factor_ne_zero (hm : m ≠ ⊥) (η : RayClassCharacter k m) {s : ℂ} (hs : 1 < s.re)
    (v : FinPlace k) : 1 + -(η v.asIdeal * (v.q : ℂ) ^ (-s)) ≠ 0 := by
  have h := one_add_neg_mul_cpow_mem_slitPlane_of_norm_le_one
    (a := fun v : FinPlace k ↦ η v.asIdeal * (v.q : ℂ) ^ (-((s.im : ℂ) * I)))
    (norm_twist_le_one hm η s.im) hs.le v
  rw [q_cpow_neg_eq v s, ← mul_assoc]
  exact Complex.slitPlane_ne_zero h

/-- **The Euler product of a non-principal ray-class `L`-function in logarithmic form**, for
`Re s > 1`. -/
theorem entireRayHeckeL_eq_exp_neg_tsum_log (hm : m ≠ ⊥) (η : RayClassCharacter k m)
    (hnon : ¬ η.IsPrincipal) {s : ℂ} (hs : 1 < s.re) :
    entireRayHeckeL k η s =
      cexp (-∑' v : FinPlace k, Complex.log (1 + -(η v.asIdeal * (v.q : ℂ) ^ (-s)))) := by
  obtain ⟨L, hL_ent, -⟩ := exists_entire_rayHeckeL_ne_zero_of_re_gt k hm η
  rw [entireRayHeckeL_eq_of_isEntireRayHeckeL hL_ent]
  let χI : Ideal (𝓞 k) →* ℂ :=
    { toFun := η
      map_one' := by rw [Ideal.one_eq_top]; exact η.map_top'
      map_mul' := η.map_mul' }
  have hL_dir (z : ℂ) (hz : 1 < z.re) :
      L z = (if η.IsPrincipal then z - 1 else 1) *
        ∑' I : {I : Ideal (𝓞 k) // I ≠ ⊥}, χI I.1 * (I.1.absNorm : ℂ) ^ (-z) := by
    rw [hL_ent.2 z hz, tsum_rayClassChar_eq_tsum_ne_bot]
    rfl
  have h := eq_exp_neg_tsum_log_of_mulHom (χI := χI) (norm_rayClassChar_le_one k hm η)
    hL_ent.1 hL_dir hs
  rw [h, ite_eq_right_of_eq_false _ _ (eq_false hnon), one_mul]
  rfl

/-- The quotient of Euler factors `(1 - a q_v^{-(s+1)}) / (1 - a q_v^{-s})`, complex `s`. -/
def eulerQuotC (v : FinPlace k) (a : ℂ) (s : ℂ) : ℂ :=
  (1 - a * (v.q : ℂ) ^ (-(s + 1))) / (1 - a * (v.q : ℂ) ^ (-s))

/-- **The product of the quotients of Euler factors outside a finite set**, `Re s > 1`. -/
theorem hasProd_eulerQuotC (hm : m ≠ ⊥) (η : RayClassCharacter k m) (hnon : ¬ η.IsPrincipal)
    (S : Finset (FinPlace k)) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : FinPlace k ↦ if v ∈ S then 1 else eulerQuotC v (η v.asIdeal) s)
      (entireRayHeckeL k η s / entireRayHeckeL k η (s + 1) /
        ∏ v ∈ S, eulerQuotC v (η v.asIdeal) s) := by
  have hs1 : 1 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  obtain ⟨l0, hl0⟩ : ∃ l0 : FinPlace k → ℂ, l0 = fun v ↦
      Complex.log (1 + -(η v.asIdeal * (v.q : ℂ) ^ (-s))) := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ l1 : FinPlace k → ℂ, l1 = fun v ↦
      Complex.log (1 + -(η v.asIdeal * (v.q : ℂ) ^ (-(s + 1)))) := ⟨_, rfl⟩
  have hS0 : Summable l0 := hl0 ▸ summable_log_euler hm η hs
  have hS1 : Summable l1 := hl1 ▸ summable_log_euler hm η hs1
  have hE0 : entireRayHeckeL k η s = cexp (-∑' v, l0 v) := by
    rw [entireRayHeckeL_eq_exp_neg_tsum_log hm η hnon hs, hl0]
  have hE1 : entireRayHeckeL k η (s + 1) = cexp (-∑' v, l1 v) := by
    rw [entireRayHeckeL_eq_exp_neg_tsum_log hm η hnon hs1, hl1]
  have hexp0 : ∀ v : FinPlace k, cexp (l0 v) = 1 - η v.asIdeal * (v.q : ℂ) ^ (-s) := by
    intro v
    rw [hl0]
    change cexp (Complex.log (1 + -(η v.asIdeal * (v.q : ℂ) ^ (-s)))) = _
    rw [Complex.exp_log (euler_factor_ne_zero hm η hs v), sub_eq_add_neg]
  have hexp1 : ∀ v : FinPlace k,
      cexp (l1 v) = 1 - η v.asIdeal * (v.q : ℂ) ^ (-(s + 1)) := by
    intro v
    rw [hl1]
    change cexp (Complex.log (1 + -(η v.asIdeal * (v.q : ℂ) ^ (-(s + 1))))) = _
    rw [Complex.exp_log (euler_factor_ne_zero hm η hs1 v), sub_eq_add_neg]
  have hquot : ∀ v : FinPlace k, cexp (l1 v - l0 v) = eulerQuotC v (η v.asIdeal) s := fun v ↦ by
    rw [Complex.exp_sub, hexp0, hexp1, eulerQuotC]
  have hsum : HasSum (fun v : FinPlace k ↦ (l1 v - l0 v) - if v ∈ S then l1 v - l0 v else 0)
      ((∑' v, l1 v - ∑' v, l0 v) - ∑ v ∈ S, (l1 v - l0 v)) := by
    refine (hS1.hasSum.sub hS0.hasSum).sub ?_
    have h : HasSum (fun v : FinPlace k ↦ if v ∈ S then l1 v - l0 v else 0)
        (∑ v ∈ S, if v ∈ S then l1 v - l0 v else 0) :=
      hasSum_sum_of_ne_finset_zero fun v hv ↦ by simp [hv]
    have e : ∑ v ∈ S, (if v ∈ S then l1 v - l0 v else 0) = ∑ v ∈ S, (l1 v - l0 v) :=
      Finset.sum_congr rfl fun v hv ↦ by simp [hv]
    rw [e] at h
    exact h
  have hprod := hsum.cexp
  have hfun : (cexp ∘ fun v : FinPlace k ↦ (l1 v - l0 v) - if v ∈ S then l1 v - l0 v else 0) =
      fun v : FinPlace k ↦ if v ∈ S then 1 else eulerQuotC v (η v.asIdeal) s := by
    funext v
    by_cases hv : v ∈ S
    · simp [hv]
    · simp only [Function.comp_apply, hv, ↓reduceIte, sub_zero]
      exact hquot v
  rw [hfun] at hprod
  have hval : cexp ((∑' v, l1 v - ∑' v, l0 v) - ∑ v ∈ S, (l1 v - l0 v)) =
      entireRayHeckeL k η s / entireRayHeckeL k η (s + 1) /
        ∏ v ∈ S, eulerQuotC v (η v.asIdeal) s := by
    rw [Complex.exp_sub, Complex.exp_sum, hE0, hE1, Finset.prod_congr rfl fun v _ ↦ hquot v,
      Complex.exp_sub, Complex.exp_neg, Complex.exp_neg, inv_div_inv]
  rw [hval] at hprod
  exact hprod

/-- **The unramified part of the constant term at a general `(g, u)`, `Re s > 1`.** -/
theorem hasProd_intertwining_GL_complex {n : Type} [Fintype n] (hm : m ≠ ⊥)
    (η : RayClassCharacter k m) (hnon : ¬ η.IsPrincipal) (D : ∀ v : FinPlace k, WeilDatum k v n)
    (S T : Finset (FinPlace k))
    (hD : ∀ v, v ∉ S → (D v).IsUnramified ∧ (D v).m = 1 ∧
      (D v).chiC (uniformizer v) = η v.asIdeal)
    (g : ∀ v : FinPlace k, GL (Fin 2) (LocField v)) (u : ∀ v : FinPlace k, (LocField v)ˣ)
    (hT : ∀ v, v ∉ T → (∀ i j, (g v).1 i j ∈ LocInt v) ∧
      Valued.v ((GeneralLinearGroup.det (g v) : (LocField v)ˣ) : LocField v) = 1 ∧
      Valued.v ((u v : (LocField v)ˣ) : LocField v) = 1) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : FinPlace k ↦ if v ∈ S then 1 else
        ∫ b : LocField v, (D v).eisSecGL s (SpecialLinearGroup.toGL (sl2W * sl2N b) * g v) (u v))
      (entireRayHeckeL k η s / entireRayHeckeL k η (s + 1) /
          (∏ v ∈ S, eulerQuotC v (η v.asIdeal) s) *
        ∏ v ∈ T, if v ∈ S then 1 else (D v).normTerm s (g v) (u v)) := by
  have h1 := hasProd_eulerQuotC hm η hnon S hs
  have h2 : HasProd (fun v : FinPlace k ↦ if v ∈ S then 1 else (D v).normTerm s (g v) (u v))
      (∏ v ∈ T, if v ∈ S then 1 else (D v).normTerm s (g v) (u v)) := by
    refine hasProd_prod_of_ne_finset_one fun v hv ↦ ?_
    by_cases hS : v ∈ S
    · simp [hS]
    · simp only [hS, ↓reduceIte]
      obtain ⟨hg, hdet, hu⟩ := hT v hv
      exact (hD v hS).1.normTerm_eq_one _ _ hg hdet _ hu
  have hfun : (fun v : FinPlace k ↦ if v ∈ S then 1 else
      ∫ b : LocField v, (D v).eisSecGL s (SpecialLinearGroup.toGL (sl2W * sl2N b) * g v) (u v)) =
      fun v : FinPlace k ↦ (if v ∈ S then 1 else eulerQuotC v (η v.asIdeal) s) *
        (if v ∈ S then 1 else (D v).normTerm s (g v) (u v)) := by
    funext v
    by_cases hS : v ∈ S
    · simp [hS]
    · obtain ⟨hur, hm1, hχ⟩ := hD v hS
      have hs' : 0 < s.re := by linarith
      simp only [hS, ↓reduceIte]
      rw [hur.integral_eisSecGL hm1 s hs' (g v) (u v), hχ, eulerQuotC, WeilDatum.normTerm]
      ring
  rw [hfun]
  exact h1.mul h2

variable [NumberField.IsTotallyReal k] [Algebra k Ω]

/-- **The unramified part of the constant term of the Eisenstein series of the norm form of
`P.F / k`** at `g ∈ GL₂(𝔸_k)`, `u ∈ k^×`, for `Re s > 1`. -/
theorem hasProd_intertwining_quadChar_GL_complex (P : New.Parameters k)
    (g : GL (Fin 2) (AdeleRing (𝓞 k) k)) (u : kˣ) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : FinPlace k ↦
        if v ∈ (normFormDatum P).unram.toFinset then 1
        else ∫ b : LocField v, ((normFormDatum P).fin v).eisSecGL s
          (SpecialLinearGroup.toGL (sl2W * sl2N b) * evalFiniteGL k v g) (locUnit v u))
      (entireRayHeckeL k P.quadChar s / entireRayHeckeL k P.quadChar (s + 1) /
          (∏ v ∈ (normFormDatum P).unram.toFinset, eulerQuotC v (P.quadChar v.asIdeal) s) *
        ∏ v ∈ badGU g u, if v ∈ (normFormDatum P).unram.toFinset then 1
          else ((normFormDatum P).fin v).normTerm s (evalFiniteGL k v g) (locUnit v u)) := by
  refine hasProd_intertwining_GL_complex P.isPrime_span_δ.2.1 P.quadChar
    P.quadChar_not_isPrincipal (fun v ↦ (normFormDatum P).fin v) _ (badGU g u) (fun v hv ↦ ?_)
    (fun v ↦ evalFiniteGL k v g) (fun v ↦ locUnit v u) (fun v hv ↦ ?_) hs
  · have hur : ((normFormDatum P).fin v).IsUnramified := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv
      exact hv
    exact ⟨hur, (normFormDatum_hasDisc P).fin_m v, chiC_uniformizer_eq_quadChar P v hur⟩
  · rw [badGU, Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at hv
    exact ⟨hv.1.1, hv.1.2, hv.2⟩

end ERH.Colmez
