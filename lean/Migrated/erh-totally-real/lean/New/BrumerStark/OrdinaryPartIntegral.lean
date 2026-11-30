import New.BrumerStark.OrdinaryPart
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# The ordinary projector is an integral polynomial in the operators

`K` is an algebraically closed field with a non-archimedean absolute value (`ℂ_p`, `ℚ̄_p`), `M` a
finite-dimensional `K`-vector space and `u i` commuting endomorphisms whose eigenvalues have
absolute value `≤ 1` (true when the `u i` keep a lattice). The ordinary projector
`OrdinaryPart.proj u IsUnitSystem` (onto the simultaneous generalized eigenspaces whose
eigenvalues are all units) is then a product of polynomials in the `u i` with coefficients of
absolute value `≤ 1`:

* `norm_le_one_of_stable`: the eigenvalues of an operator keeping a lattice (an additive subgroup
  containing a nonzero multiple of every vector and no line) have absolute value `≤ 1`.
* `exists_unit_poly`: for one operator `T` there is `g ∈ K[X]` with `‖g.coeff j‖ ≤ 1` such that
  `g(T)` is the identity on the generalized eigenspaces of `T` with unit eigenvalue and `0` on the
  others. (The minimal polynomial is `f_u f_n` with the unit and non-unit roots; the roots of the
  two factors differ by units, so `a f_u + b f_n = 1` with integral `a`, `b`; `g = b f_n`.)
* `proj_eq_prod`: `proj u IsUnitSystem` is the product of the `g_i(u i)`.
* `proj_mem_of_stable`: it maps into itself every additive subgroup of `M` stable under the
  scalars of absolute value `≤ 1` and under the `u i` (an integral lattice of forms).
* `commute_proj`: it commutes with every endomorphism commuting with the `u i` (the diamond
  operators, the action of a coefficient ring).

No limit `lim U^(n!)` and no completeness of `K` is used.
-/

noncomputable section

open Module Module.End Polynomial

namespace New.BrumerStark.OrdinaryPart

variable {K M : Type*} [NormedField K] [IsUltrametricDist K]

variable (K) in
/-- The elements of absolute value `≤ 1`. -/
def unitBall : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb ↦ by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]
    calc ‖a‖ * ‖b‖ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg b) zero_le_one
      _ = 1 := mul_one 1
  one_mem' := by
    show ‖(1 : K)‖ ≤ 1
    rw [norm_one]
  add_mem' := fun {a b} ha hb ↦ le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le ha hb)
  zero_mem' := by
    show ‖(0 : K)‖ ≤ 1
    rw [norm_zero]
    exact zero_le_one
  neg_mem' := fun {a} ha ↦ by
    show ‖-a‖ ≤ 1
    rw [norm_neg]
    exact ha

/-- `∏ (X - a)` over elements of absolute value `1` and `∏ (X - b)` over elements of absolute
value `< 1` are coprime over the unit ball. -/
theorem isCoprime_prod_X_sub_C (s t : Multiset (unitBall K))
    (h : ∀ a ∈ s, ∀ b ∈ t, ‖(a : K)‖ = 1 ∧ ‖(b : K)‖ < 1) :
    IsCoprime (s.map fun a ↦ (X - C a : (unitBall K)[X])).prod
      (t.map fun b ↦ (X - C b : (unitBall K)[X])).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero]
    exact isCoprime_one_left
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine IsCoprime.mul_left ?_ (ih fun a' ha' ↦ h a' (Multiset.mem_cons_of_mem ha'))
    have ha : ∀ b ∈ t, ‖(a : K)‖ = 1 ∧ ‖(b : K)‖ < 1 :=
      fun b hb ↦ h a (Multiset.mem_cons_self a s) b hb
    clear ih h
    induction t using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero]
      exact isCoprime_one_right
    | cons b t iht =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      refine IsCoprime.mul_right ?_ (iht fun b' hb' ↦ ha b' (Multiset.mem_cons_of_mem hb'))
      obtain ⟨h1, h2⟩ := ha b (Multiset.mem_cons_self b t)
      have hn : ‖(b : K) - a‖ = 1 := by
        have h3 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (b : K))
          (y := -(a : K)) (by rw [norm_neg, h1]; exact h2.ne)
        rw [norm_neg, h1, max_eq_right h2.le] at h3
        rwa [sub_eq_add_neg]
      have hne : (b : K) - a ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      have hcmem : ((b : K) - a)⁻¹ ∈ unitBall K := by
        show ‖((b : K) - a)⁻¹‖ ≤ 1
        rw [norm_inv, hn, inv_one]
      have hc : (⟨((b : K) - a)⁻¹, hcmem⟩ : unitBall K) * (b - a) = 1 :=
        Subtype.ext (inv_mul_cancel₀ hne)
      refine ⟨C ⟨((b : K) - a)⁻¹, hcmem⟩, -C ⟨((b : K) - a)⁻¹, hcmem⟩, ?_⟩
      calc C (⟨((b : K) - a)⁻¹, hcmem⟩ : unitBall K) * (X - C a) +
            -C (⟨((b : K) - a)⁻¹, hcmem⟩ : unitBall K) * (X - C b) =
          C ((⟨((b : K) - a)⁻¹, hcmem⟩ : unitBall K) * (b - a)) := by
            rw [C_mul, C_sub]
            ring
        _ = 1 := by rw [hc, C_1]

variable [AddCommGroup M] [Module K M]

omit [IsUltrametricDist K] in
/-- A generalized eigenvector for `μ` killed by `h(T)` with `h(μ) ≠ 0` is zero. -/
theorem eq_zero_of_aeval_eq_zero (T : End K M) {μ : K} {w : M} (hw : w ∈ T.maxGenEigenspace μ)
    {h : K[X]} (hμ : h.eval μ ≠ 0) (hh : aeval T h w = 0) : w = 0 := by
  obtain ⟨N, hN⟩ := (mem_maxGenEigenspace T μ w).1 hw
  have hcop : IsCoprime ((X - C μ) ^ N) h := by
    refine IsCoprime.pow_left ((irreducible_X_sub_C μ).coprime_iff_not_dvd.2 fun hdvd ↦ hμ ?_)
    exact dvd_iff_isRoot.1 hdvd
  obtain ⟨c, d, hcd⟩ := hcop
  have e1 : aeval T ((X - C μ) ^ N) = (T - μ • (1 : End K M)) ^ N := by
    rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have h1 := congrArg (fun q : K[X] ↦ aeval T q w) hcd
  simp only [map_add, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp,
    one_apply_eq_self] at h1
  rw [e1, hN, hh, map_zero, map_zero, add_zero] at h1
  exact h1.symm

omit [IsUltrametricDist K] in
/-- Polynomials in `T` keep the generalized eigenspaces of `T`. -/
theorem aeval_mem_maxGenEigenspace (T : End K M) {μ : K} {v : M}
    (hv : v ∈ T.maxGenEigenspace μ) (q : K[X]) : aeval T q v ∈ T.maxGenEigenspace μ := by
  obtain ⟨N, hN⟩ := (mem_maxGenEigenspace T μ v).1 hv
  refine (mem_maxGenEigenspace T μ _).2 ⟨N, ?_⟩
  have e1 : aeval T ((X - C μ) ^ N) = (T - μ • (1 : End K M)) ^ N := by
    rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  rw [← e1, ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, e1, hN,
    map_zero]

omit [IsUltrametricDist K] in
/-- The eigenvalues of an operator keeping a lattice have absolute value `≤ 1`: `Λ` is an additive
subgroup stable under `T`, containing a nonzero multiple of every vector and no line. -/
theorem norm_le_one_of_stable (T : End K M) (Λ : AddSubgroup M) (hT : ∀ v ∈ Λ, T v ∈ Λ)
    (hspan : ∀ v : M, ∃ c : K, c ≠ 0 ∧ c • v ∈ Λ)
    (hbdd : ∀ v : M, v ≠ 0 → ∃ B : ℝ, ∀ c : K, c • v ∈ Λ → ‖c‖ ≤ B) {μ : K}
    (hμ : T.HasEigenvalue μ) : ‖μ‖ ≤ 1 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨c, hc0, hcv⟩ := hspan v
  have hw0 : c • v ≠ 0 := smul_ne_zero hc0 hv.2
  have hTw : ∀ a : K, T (a • c • v) = (a * μ) • c • v := fun a ↦ by
    rw [map_smul, map_smul, hv.apply_eq_smul, smul_smul c μ, mul_comm c μ, ← smul_smul μ c,
      smul_smul a μ]
  obtain ⟨B, hB⟩ := hbdd (c • v) hw0
  have hpow : ∀ r : ℕ, μ ^ r • c • v ∈ Λ := by
    intro r
    induction r with
    | zero =>
      rw [pow_zero, one_smul]
      exact hcv
    | succ r ih =>
      rw [pow_succ, ← hTw]
      exact hT _ ih
  by_contra hgt
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt B (lt_of_not_ge hgt)
  have h1 := hB (μ ^ r) (hpow r)
  rw [norm_pow] at h1
  exact absurd h1 (not_le.2 hr)

variable [IsAlgClosed K] [FiniteDimensional K M]

/-- For an operator with eigenvalues of absolute value `≤ 1`, a polynomial `g` with coefficients
of absolute value `≤ 1` such that `g(T)` is the identity on the generalized eigenspaces with unit
eigenvalue and zero on the others. -/
theorem exists_unit_poly (T : End K M) (hT : ∀ μ, T.HasEigenvalue μ → ‖μ‖ ≤ 1) :
    ∃ g : K[X], (∀ j, ‖g.coeff j‖ ≤ 1) ∧
      (∀ μ, ‖μ‖ = 1 → ∀ v ∈ T.maxGenEigenspace μ, aeval T g v = v) ∧
      (∀ μ, ‖μ‖ ≠ 1 → ∀ v ∈ T.maxGenEigenspace μ, aeval T g v = 0) := by
  set f := minpoly K T with hfdef
  have hmonic : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral T)
  have hf : f = (f.roots.map (X - C ·)).prod :=
    (IsAlgClosed.splits f).eq_prod_roots_of_monic hmonic
  have hroots : ∀ μ ∈ f.roots, μ ∈ unitBall K := fun μ hμ ↦
    hT μ (hasEigenvalue_iff_isRoot.2 ((mem_roots hmonic.ne_zero).1 hμ))
  -- the roots as elements of the unit ball
  set R : Multiset (unitBall K) := f.roots.pmap (fun μ hμ ↦ (⟨μ, hμ⟩ : unitBall K)) hroots
    with hRdef
  have hRval : R.map (fun a : unitBall K ↦ (a : K)) = f.roots := by
    rw [hRdef, Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']
  set s := R.filter fun a : unitBall K ↦ ‖(a : K)‖ = 1 with hsdef
  set t := R.filter fun a : unitBall K ↦ ¬‖(a : K)‖ = 1 with htdef
  have hst : s + t = R := Multiset.filter_add_not _ R
  have hs1 : ∀ a ∈ s, ‖(a : K)‖ = 1 := fun a ha ↦ (Multiset.mem_filter.1 ha).2
  have ht1 : ∀ b ∈ t, ‖(b : K)‖ < 1 := fun b hb ↦
    lt_of_le_of_ne b.2 (Multiset.mem_filter.1 hb).2
  obtain ⟨a, b, hab⟩ := isCoprime_prod_X_sub_C s t fun a ha b hb ↦ ⟨hs1 a ha, ht1 b hb⟩
  set φ : unitBall K →+* K := (unitBall K).subtype with hφdef
  -- the two factors over `K`
  have hmap : ∀ m : Multiset (unitBall K),
      (m.map fun a : unitBall K ↦ (X - C a : (unitBall K)[X])).prod.map φ =
        (m.map fun a : unitBall K ↦ (X - C (a : K) : K[X])).prod := by
    intro m
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ ↦ ?_)
    show (X - C x : (unitBall K)[X]).map φ = X - C (x : K)
    rw [Polynomial.map_sub, map_X, map_C]
    rfl
  set Fu : K[X] := (s.map fun a : unitBall K ↦ (X - C (a : K) : K[X])).prod with hFu
  set Fn : K[X] := (t.map fun a : unitBall K ↦ (X - C (a : K) : K[X])).prod with hFn
  have hFuFn : Fu * Fn = f := by
    rw [hFu, hFn, ← Multiset.prod_add, ← Multiset.map_add, hst]
    conv_rhs => rw [hf, ← hRval, Multiset.map_map]
    rfl
  have hbez : a.map φ * Fu + b.map φ * Fn = 1 := by
    have h1 := congrArg (Polynomial.map φ) hab
    rwa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hmap s, hmap t,
      Polynomial.map_one] at h1
  have hfT : aeval T f = 0 := minpoly.aeval K T
  -- the values of the two factors
  have hFu_ne : ∀ μ : K, ‖μ‖ ≠ 1 → Fu.eval μ ≠ 0 := by
    intro μ hμ
    rw [hFu, eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 h0
    have e : μ = (x : K) := by
      have h1 : μ - (x : K) = 0 := by simpa using hx0
      exact sub_eq_zero.1 h1
    exact hμ (e ▸ hs1 x hx)
  have hFn_ne : ∀ μ : K, ‖μ‖ = 1 → Fn.eval μ ≠ 0 := by
    intro μ hμ
    rw [hFn, eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 h0
    have e : μ = (x : K) := by
      have h1 : μ - (x : K) = 0 := by simpa using hx0
      exact sub_eq_zero.1 h1
    exact (ht1 x hx).ne (e ▸ hμ)
  refine ⟨b.map φ * Fn, fun j ↦ ?_, fun μ hμ v hv ↦ ?_, fun μ hμ v hv ↦ ?_⟩
  · have e : b.map φ * Fn = (b * (t.map fun a : unitBall K ↦ (X - C a : (unitBall K)[X])).prod).map φ := by
      rw [Polynomial.map_mul, hmap t]
    rw [e, coeff_map]
    exact ((b * (t.map fun a : unitBall K ↦ (X - C a : (unitBall K)[X])).prod).coeff j).2
  · -- unit eigenvalue: `Fu(T) v = 0`
    have hw : aeval T Fu v = 0 := by
      refine eq_zero_of_aeval_eq_zero T (aeval_mem_maxGenEigenspace T hv Fu) (hFn_ne μ hμ) ?_
      rw [← mul_apply_eq_comp, ← map_mul, mul_comm, hFuFn, hfT]
      rfl
    have h1 := congrArg (fun q : K[X] ↦ aeval T q v) hbez
    simp only [map_add, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp,
      one_apply_eq_self] at h1
    rw [hw, map_zero, zero_add] at h1
    rw [map_mul, mul_apply_eq_comp]
    exact h1
  · -- non-unit eigenvalue: `Fn(T) v = 0`
    have hw : aeval T Fn v = 0 := by
      refine eq_zero_of_aeval_eq_zero T (aeval_mem_maxGenEigenspace T hv Fn) (hFu_ne μ hμ) ?_
      rw [← mul_apply_eq_comp, ← map_mul, hFuFn, hfT]
      rfl
    rw [map_mul, mul_apply_eq_comp, hw, map_zero]

section Family

variable {ι : Type*} (u : ι → End K M)

/-- The systems of eigenvalues that are all units. -/
def IsUnitSystem (χ : ι → K) : Prop := ∀ i, ‖χ i‖ = 1

variable {u}
omit [IsUltrametricDist K] [IsAlgClosed K] [FiniteDimensional K M] in
/-- On a simultaneous generalized eigenspace, a product of the `g_i(u i)` is the identity if all
the eigenvalues involved are units and zero otherwise. -/
theorem prod_apply_of_mem_of (g : ι → K[X])
    (hg1 : ∀ i μ, ‖μ‖ = 1 → ∀ v ∈ (u i).maxGenEigenspace μ, aeval (u i) (g i) v = v)
    (hg0 : ∀ i μ, ‖μ‖ ≠ 1 → ∀ v ∈ (u i).maxGenEigenspace μ, aeval (u i) (g i) v = 0)
    (χ : ι → K) {v : M} (hv : v ∈ ⨅ i, (u i).maxGenEigenspace (χ i))
    (l : List ι) :
    (l.map fun i ↦ aeval (u i) (g i)).prod v = v ∧ (∀ i ∈ l, ‖χ i‖ = 1) ∨
      (l.map fun i ↦ aeval (u i) (g i)).prod v = 0 ∧ ¬∀ i ∈ l, ‖χ i‖ = 1 := by
  have hvi : ∀ i, v ∈ (u i).maxGenEigenspace (χ i) := fun i ↦ (Submodule.mem_iInf _).1 hv i
  induction l with
  | nil =>
    refine Or.inl ⟨?_, fun i hi ↦ absurd hi List.not_mem_nil⟩
    rw [List.map_nil, List.prod_nil, one_apply_eq_self]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]
      by_cases hi : ‖χ i‖ = 1
      · refine Or.inl ⟨hg1 i (χ i) hi v (hvi i), fun j hj ↦ ?_⟩
        rcases List.mem_cons.1 hj with rfl | hj'
        · exact hi
        · exact h2 j hj'
      · exact Or.inr ⟨hg0 i (χ i) hi v (hvi i),
          fun hall ↦ hi (hall i List.mem_cons_self)⟩
    · rw [h1, map_zero]
      exact Or.inr ⟨rfl, fun hall ↦ h2 fun j hj ↦ hall j (List.mem_cons_of_mem i hj)⟩

omit [IsUltrametricDist K] in
/-- The ordinary projector is the product of the `g_i(u i)`, for any polynomials `g_i` such that
`g_i(u i)` is the identity on the generalized eigenspaces of `u i` with unit eigenvalue and zero on
the others. -/
theorem proj_eq_prod_of [Fintype ι] (g : ι → K[X])
    (hg1 : ∀ i μ, ‖μ‖ = 1 → ∀ v ∈ (u i).maxGenEigenspace μ, aeval (u i) (g i) v = v)
    (hg0 : ∀ i μ, ‖μ‖ ≠ 1 → ∀ v ∈ (u i).maxGenEigenspace μ, aeval (u i) (g i) v = 0)
    (hcomm : Pairwise fun i j ↦ Commute (u i) (u j)) :
    proj u IsUnitSystem hcomm =
      (Finset.univ.toList.map fun i ↦ aeval (u i) (g i)).prod := by
  set E : End K M := (Finset.univ.toList.map fun i ↦ aeval (u i) (g i)).prod with hE
  have hall : ∀ (χ : ι → K) (P : Prop), ((∀ i ∈ Finset.univ.toList, ‖χ i‖ = 1) ↔ IsUnitSystem χ) :=
    fun χ _ ↦ ⟨fun h i ↦ h i (Finset.mem_toList.2 (Finset.mem_univ i)), fun h i _ ↦ h i⟩
  have hord : ordPart u IsUnitSystem ≤ LinearMap.eqLocus E LinearMap.id := by
    refine iSup₂_le fun χ hχ v hv ↦ ?_
    rcases prod_apply_of_mem_of g hg1 hg0 χ hv Finset.univ.toList with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact h1
    · exact absurd ((hall χ True).2 hχ) h2
  have hrest : restPart u IsUnitSystem ≤ LinearMap.ker E := by
    refine iSup₂_le fun χ hχ v hv ↦ ?_
    rcases prod_apply_of_mem_of g hg1 hg0 χ hv Finset.univ.toList with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact absurd ((hall χ True).1 h2) hχ
    · exact h1
  refine LinearMap.ext fun m ↦ ?_
  have hm : m ∈ ordPart u IsUnitSystem ⊔ restPart u IsUnitSystem := by
    rw [(isCompl IsUnitSystem hcomm).sup_eq_top]
    trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hm
  have e1 : proj u IsUnitSystem hcomm (a + b) = a := by
    rw [map_add, proj_apply_of_mem IsUnitSystem hcomm ha]
    have h1 : proj u IsUnitSystem hcomm b = 0 :=
      Submodule.projection_apply_right (isCompl IsUnitSystem hcomm) ⟨b, hb⟩
    rw [h1, add_zero]
  have e2 : E a = a := hord ha
  have e3 : E b = 0 := hrest hb
  rw [e1, map_add, e2, e3, add_zero]

variable (hint : ∀ i μ, (u i).HasEigenvalue μ → ‖μ‖ ≤ 1)

/-- The polynomial of `exists_unit_poly` for `u i`. -/
def unitPoly (i : ι) : K[X] := Classical.choose (exists_unit_poly (u i) (hint i))

theorem norm_coeff_unitPoly (i : ι) (j : ℕ) : ‖(unitPoly hint i).coeff j‖ ≤ 1 :=
  (Classical.choose_spec (exists_unit_poly (u i) (hint i))).1 j

theorem unitPoly_apply_unit (i : ι) {μ : K} (hμ : ‖μ‖ = 1) {v : M}
    (hv : v ∈ (u i).maxGenEigenspace μ) : aeval (u i) (unitPoly hint i) v = v :=
  (Classical.choose_spec (exists_unit_poly (u i) (hint i))).2.1 μ hμ v hv

theorem unitPoly_apply_not_unit (i : ι) {μ : K} (hμ : ‖μ‖ ≠ 1) {v : M}
    (hv : v ∈ (u i).maxGenEigenspace μ) : aeval (u i) (unitPoly hint i) v = 0 :=
  (Classical.choose_spec (exists_unit_poly (u i) (hint i))).2.2 μ hμ v hv

/-- The ordinary projector is the product of the `g_i(u i)`. -/
theorem proj_eq_prod [Fintype ι] (hcomm : Pairwise fun i j ↦ Commute (u i) (u j)) :
    proj u IsUnitSystem hcomm =
      (Finset.univ.toList.map fun i ↦ aeval (u i) (unitPoly hint i)).prod :=
  proj_eq_prod_of (unitPoly hint) (fun i _ hμ _ hv ↦ unitPoly_apply_unit hint i hμ hv)
    (fun i _ hμ _ hv ↦ unitPoly_apply_not_unit hint i hμ hv) hcomm

include hint

/-- The ordinary projector keeps every additive subgroup stable under the scalars of absolute
value `≤ 1` and under the `u i`: it preserves integral lattices. -/
theorem proj_mem_of_stable [Fintype ι] (hcomm : Pairwise fun i j ↦ Commute (u i) (u j))
    (Λ : AddSubgroup M) (hsmul : ∀ c : K, ‖c‖ ≤ 1 → ∀ v ∈ Λ, c • v ∈ Λ)
    (hu : ∀ i, ∀ v ∈ Λ, u i v ∈ Λ) {v : M} (hv : v ∈ Λ) :
    proj u IsUnitSystem hcomm v ∈ Λ := by
  rw [proj_eq_prod hint hcomm]
  have hpow : ∀ (i : ι) (n : ℕ), ∀ w ∈ Λ, ((u i) ^ n) w ∈ Λ := by
    intro i n
    induction n with
    | zero =>
      intro w hw
      rw [pow_zero, one_apply_eq_self]
      exact hw
    | succ n ih =>
      intro w hw
      rw [pow_succ', mul_apply_eq_comp]
      exact hu i _ (ih w hw)
  have hstep : ∀ i, ∀ w ∈ Λ, aeval (u i) (unitPoly hint i) w ∈ Λ := by
    intro i w hw
    rw [aeval_endomorphism]
    exact Λ.sum_mem fun n _ ↦ hsmul _ (norm_coeff_unitPoly hint i n) _ (hpow i n w hw)
  have hlist : ∀ l : List ι, ∀ w ∈ Λ,
      (l.map fun i ↦ aeval (u i) (unitPoly hint i)).prod w ∈ Λ := by
    intro l
    induction l with
    | nil =>
      intro w hw
      rw [List.map_nil, List.prod_nil, one_apply_eq_self]
      exact hw
    | cons i l ih =>
      intro w hw
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      exact hstep i _ (ih w hw)
  exact hlist _ v hv

/-- The ordinary projector commutes with every endomorphism commuting with the `u i`. -/
theorem commute_proj [Fintype ι] (hcomm : Pairwise fun i j ↦ Commute (u i) (u j)) {S : End K M}
    (hS : ∀ i, Commute S (u i)) : Commute S (proj u IsUnitSystem hcomm) := by
  rw [proj_eq_prod hint hcomm]
  refine Commute.list_prod_right _ _ fun x hx ↦ ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  have hmem : aeval (u i) (unitPoly hint i) ∈ Subalgebra.centralizer K ({S} : Set (End K M)) := by
    have h1 : Algebra.adjoin K ({u i} : Set (End K M)) ≤
        Subalgebra.centralizer K ({S} : Set (End K M)) := by
      refine Algebra.adjoin_le fun x hx ↦ ?_
      rw [Set.mem_singleton_iff.1 hx]
      exact (Subalgebra.mem_centralizer_iff K).2 fun g hg ↦ by
        rw [Set.mem_singleton_iff.1 hg]
        exact (hS i).eq
    exact h1 (aeval_mem_adjoin_singleton K (u i))
  exact ((Subalgebra.mem_centralizer_iff K).1 hmem S (Set.mem_singleton S))

end Family

end New.BrumerStark.OrdinaryPart
