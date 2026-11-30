import Lib.CM.Colmez.TangentMapFunctor
import Lib.CM.Colmez.LocalNormComparison
import Lib.CM.Colmez.HodgeDualIsogeny

/-!
# Theorem 2.2 of Yuan–Zhang at the finite places, by isogenies of degree prime to `p`

Let `A`, `B`, `A'`, `B'` be commutative group schemes over `Spec 𝓞 K` with an action of the
integers of a number field `E`, with charts at the origins of the generic fibres in which the
`i`-th coordinate vector generates the `i`-th coordinate line of the Lie lattice, and on whose
`i`-th tangent line `𝓞 E` acts through `τ` (for `A`, `B`) and through `τ'` (for `A'`, `B'`).
Let `f : A ⟶ B` and `f' : B' ⟶ A'` have diagonal tangent maps `diag c`, `diag c'`.

`HasPrimeToPFactorisations p …`: there are `δ ∈ 𝓞 E`, integers `n`, `n'`, `N`, `N'` prime to `p`,
and homomorphisms `β : A ⟶ B`, `βt : B ⟶ A`, `β' : B' ⟶ A'`, `βt' : A' ⟶ B'` with diagonal
tangent maps, with `β ≫ βt = N`, `β' ≫ βt' = N'`, `f ≫ n = β ≫ δ` and `f' ≫ n' = β' ≫ δ`.
(For CM abelian schemes of one type with lattices `I`, `J` and `f` = multiplication by `α`:
`β ∈ J I⁻¹` with `[J : β I] = N` prime to `p`, `βt = N β⁻¹`, `n = N`, `δ = N α β⁻¹`; on the dual
side the same elements.)

* `abs_norm_tangent_eq_of_primeToP`: if such data exist for every prime `p`, then
  `|N_{K/ℚ} (c i)| = |N_{K/ℚ} (c' i)|`.
* `hodgeMarkedHeight_eq_of_dual_homs_of_primeToP`: hence, with the archimedean comparison
  (`norm_mul_norm_mul_norm_eq_of_dual_homs`), `h(B, i) = h(A, i)` — Theorem 2.2.

No `p`-divisible group, Tate module or Cartier duality is used: an isogeny of degree prime to `p`
is invertible on the Lie lattices at `p` because its tangent entries divide its degree.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module

variable {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [NumberField E]
  {A B A' B' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] [AddObj A'] [AddObj B']
  [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B] [ModuleObj (𝓞 E) A'] [ModuleObj (𝓞 E) B']
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
  {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
  {VB' : B'.left.Opens} {zB' : ι → Γ(B'.left, VB')}
  {mA mB mA' mB' : 𝓞 E → Matrix ι ι (of K)}

omit [NumberField E] [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B] in
/-- The tangent map depends only on the morphism. -/
lemma toMatrix'_tangentMapₗ_congr {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
    {mA mB : O → Matrix ι ι (of K)} {f g : A ⟶ B} [IsAdditive f] [IsAdditive g] (h : f = g)
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB) :
    LinearMap.toMatrix' (tangentMapₗ f zB hzA hzB (genDualBase_eq K)) =
      LinearMap.toMatrix' (tangentMapₗ g zB hzA hzB (genDualBase_eq K)) := by
  subst h
  rfl

/-- **Data of isogenies of degree prime to `p`** through which `f` and `f'` factor up to the
action of one element `δ` of the order. -/
def HasPrimeToPFactorisations (p : ℕ) (f : A ⟶ B) (f' : B' ⟶ A')
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    (hzB' : IsLieChart B' (genericBase K) VB' zB' mB') : Prop :=
  ∃ (δ : 𝓞 E) (n n' N N' : ℤ) (β : A ⟶ B) (βt : B ⟶ A) (β' : B' ⟶ A') (βt' : A' ⟶ B')
    (_ : IsAdditive β) (_ : IsAdditive βt) (_ : IsAdditive β') (_ : IsAdditive βt')
    (u v u' v' : ι → K),
    δ ≠ 0 ∧ ¬(p : ℤ) ∣ n ∧ ¬(p : ℤ) ∣ n' ∧ ¬(p : ℤ) ∣ N ∧ ¬(p : ℤ) ∣ N' ∧
    β ≫ βt = (N : 𝓞 E) • 𝟙 A ∧ β' ≫ βt' = (N' : 𝓞 E) • 𝟙 B' ∧
    f ≫ ((n : 𝓞 E) • 𝟙 B) = β ≫ (δ • 𝟙 B) ∧ f' ≫ ((n' : 𝓞 E) • 𝟙 A') = β' ≫ (δ • 𝟙 A') ∧
    LinearMap.toMatrix' (tangentMapₗ β zB hzA hzB (genDualBase_eq K)) = Matrix.diagonal u ∧
    LinearMap.toMatrix' (tangentMapₗ βt zA hzB hzA (genDualBase_eq K)) = Matrix.diagonal v ∧
    LinearMap.toMatrix' (tangentMapₗ β' zA' hzB' hzA' (genDualBase_eq K)) = Matrix.diagonal u' ∧
    LinearMap.toMatrix' (tangentMapₗ βt' zB' hzA' hzB' (genDualBase_eq K)) = Matrix.diagonal v'

omit [NumberField E] in
/-- One side of the factorisation: for `f : A ⟶ B` with `f ≫ n = β ≫ δ` and `β ≫ βt = N`, the
tangent entries satisfy `n * c i = τ δ * u i` and `u i * v i = N` with `u i`, `v i` integers. -/
lemma exists_int_factorisation_of_hom (f β : A ⟶ B) (βt : B ⟶ A) [IsAdditive f] [IsAdditive β]
    [IsAdditive βt] [IsAdditive (β ≫ βt)]
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (τ : E →+* K) (i : ι) (hmA : ∀ a : 𝓞 E, mA a i i = τ a) (hmB : ∀ a : 𝓞 E, mB a i i = τ a)
    (hprimA : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice A zA ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimB : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice B zB ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    {c u v : ι → K} (δ : 𝓞 E) (n N : ℤ)
    [IsAdditive ((N : 𝓞 E) • 𝟙 A)] [IsAdditive ((n : 𝓞 E) • 𝟙 B)] [IsAdditive (δ • 𝟙 B)]
    [IsAdditive (f ≫ ((n : 𝓞 E) • 𝟙 B))] [IsAdditive (β ≫ (δ • 𝟙 B))]
    (hββ : β ≫ βt = (N : 𝓞 E) • 𝟙 A) (hf : f ≫ ((n : 𝓞 E) • 𝟙 B) = β ≫ (δ • 𝟙 B))
    (hc : LinearMap.toMatrix' (tangentMapₗ f zB hzA hzB (genDualBase_eq K)) = Matrix.diagonal c)
    (hu : LinearMap.toMatrix' (tangentMapₗ β zB hzA hzB (genDualBase_eq K)) = Matrix.diagonal u)
    (hv : LinearMap.toMatrix' (tangentMapₗ βt zA hzB hzA (genDualBase_eq K)) =
      Matrix.diagonal v) :
    ∃ U W : 𝓞 K, U * W = (N : 𝓞 K) ∧ (n : K) * c i = τ δ * U := by
  have h1A : (Pi.single i 1 : ι → K) ∈ lieLattice A zA := (hprimA 1).2 ⟨1, map_one _⟩
  have h1B : (Pi.single i 1 : ι → K) ∈ lieLattice B zB := (hprimB 1).2 ⟨1, map_one _⟩
  obtain ⟨U, hU⟩ := single_mul_mem_range_of_diagonal β hzA hzB hu i h1A fun x hx ↦ (hprimB x).1 hx
  obtain ⟨W, hW⟩ := single_mul_mem_range_of_diagonal βt hzB hzA hv i h1B fun x hx ↦ (hprimA x).1 hx
  -- `u i * v i = N`
  have huv : v i * u i = (N : K) := by
    have h := toMatrix'_tangentMapₗ_comp β βt hzA hzB hzA (genDualBase_eq K)
    rw [toMatrix'_tangentMapₗ_congr hββ hzA hzA, toMatrix'_tangentMapₗ_smul_id _ hzA, hv, hu,
      Matrix.diagonal_mul_diagonal] at h
    have h2 := congrFun (congrFun h i) i
    rw [Matrix.diagonal_apply_eq, hmA] at h2
    rw [← h2]
    simp
  -- `n * c i = τ δ * u i`
  have hnc : (n : K) * c i = τ δ * u i := by
    have h := toMatrix'_tangentMapₗ_comp f ((n : 𝓞 E) • 𝟙 B) hzA hzB hzB (genDualBase_eq K)
    have h' := toMatrix'_tangentMapₗ_comp β (δ • 𝟙 B) hzA hzB hzB (genDualBase_eq K)
    rw [toMatrix'_tangentMapₗ_congr hf hzA hzB, h', toMatrix'_tangentMapₗ_smul_id _ hzB,
      toMatrix'_tangentMapₗ_smul_id _ hzB, hc, hu] at h
    have h2 := congrFun (congrFun h i) i
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, hmB, hmB] at h2
    have hn : τ ((n : 𝓞 E) : E) = (n : K) := by simp
    rw [hn] at h2
    exact h2.symm
  refine ⟨U, W, ?_, ?_⟩
  · apply RingOfIntegers.coe_injective
    push_cast
    change algebraMap (𝓞 K) K U * algebraMap (𝓞 K) K W = _
    rw [hU, hW, mul_comm, huv]
    simp
  · rw [hnc]
    congr 1
    exact hU.symm

/-- **The finite places of Theorem 2.2.** If for every prime `p` the homomorphisms `f` and `f'`
factor through isogenies of degree prime to `p` up to one element of the order, the `i`-th tangent
entries of `f` and `f'` have the same absolute norm. -/
theorem abs_norm_tangent_eq_of_primeToP (f : A ⟶ B) (f' : B' ⟶ A') [IsAdditive f] [IsAdditive f']
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    (hzB' : IsLieChart B' (genericBase K) VB' zB' mB')
    (τ τ' : E →+* K) (i : ι)
    (hmA : ∀ a : 𝓞 E, mA a i i = τ a) (hmB : ∀ a : 𝓞 E, mB a i i = τ a)
    (hmA' : ∀ a : 𝓞 E, mA' a i i = τ' a) (hmB' : ∀ a : 𝓞 E, mB' a i i = τ' a)
    (hprimA : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice A zA ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimB : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice B zB ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimA' : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice A' zA' ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimB' : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice B' zB' ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    {c c' : ι → K} (hci : c i ≠ 0) (hci' : c' i ≠ 0)
    (hc : LinearMap.toMatrix' (tangentMapₗ f zB hzA hzB (genDualBase_eq K)) = Matrix.diagonal c)
    (hc' : LinearMap.toMatrix' (tangentMapₗ f' zA' hzB' hzA' (genDualBase_eq K)) =
      Matrix.diagonal c')
    (h : ∀ p : ℕ, p.Prime → HasPrimeToPFactorisations (E := E) p f f' hzA hzB hzA' hzB') :
    |Algebra.norm ℚ (c i)| = |Algebra.norm ℚ (c' i)| := by
  refine abs_norm_eq_of_local_factorisations τ τ' hci hci' fun p hp ↦ ?_
  obtain ⟨δ, n, n', N, N', β, βt, β', βt', _, _, _, _, u, v, u', v', hδ, hn, hn', hN, hN', hββ,
    hββ', hf, hf', hu, hv, hu', hv'⟩ := h p hp
  obtain ⟨U, W, hUW, hnc⟩ := exists_int_factorisation_of_hom f β βt hzA hzB τ i hmA hmB hprimA
    hprimB δ n N hββ hf hc hu hv
  obtain ⟨U', W', hUW', hnc'⟩ := exists_int_factorisation_of_hom f' β' βt' hzB' hzA' τ' i hmB'
    hmA' hprimB' hprimA' δ n' N' hββ' hf' hc' hu' hv'
  exact ⟨(δ : E), n, n', N, N', U, W, U', W', by exact_mod_cast hδ, hn, hn', hN, hN', hUW, hUW',
    hnc, hnc'⟩

/-- **Theorem 2.2 of Yuan–Zhang in charts.** Along a dual pair of homomorphisms that factor, for
every prime `p`, through isogenies of degree prime to `p`, the part of the height at the marked
direction `i` does not change. The hypothesis `harch` is the archimedean comparison
`norm_mul_norm_mul_norm_eq_of_dual_homs`. -/
theorem hodgeMarkedHeight_eq_of_dual_homs_of_primeToP (f : A ⟶ B) (f' : B' ⟶ A') [IsAdditive f]
    [IsAdditive f']
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    (hzB' : IsLieChart B' (genericBase K) VB' zB' mB')
    (τ τ' : E →+* K) (i : ι)
    (hmA : ∀ a : 𝓞 E, mA a i i = τ a) (hmB : ∀ a : 𝓞 E, mB a i i = τ a)
    (hmA' : ∀ a : 𝓞 E, mA' a i i = τ' a) (hmB' : ∀ a : 𝓞 E, mB' a i i = τ' a)
    (hprimA : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice A zA ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimB : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice B zB ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimA' : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice A' zA' ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimB' : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice B' zB' ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    {c c' : ι → K} (hci : c i ≠ 0) (hci' : c' i ≠ 0)
    (hc : LinearMap.toMatrix' (tangentMapₗ f zB hzA hzB (genDualBase_eq K)) = Matrix.diagonal c)
    (hc' : LinearMap.toMatrix' (tangentMapₗ f' zA' hzB' hzA' (genDualBase_eq K)) =
      Matrix.diagonal c')
    (h : ∀ p : ℕ, p.Prime → HasPrimeToPFactorisations (E := E) p f f' hzA hzB hzA' hzB')
    (tA tA' tB tB' : (K →+* ℂ) → ι → ℂ)
    (htA : ∀ σ, tA σ i ≠ 0) (htA' : ∀ σ, tA' σ i ≠ 0) (htB : ∀ σ, tB σ i ≠ 0)
    (htB' : ∀ σ, tB' σ i ≠ 0)
    (harch : ∀ σ : K →+* ℂ,
      ‖tB σ i‖ * ‖tB' σ i‖ * ‖σ (c i)‖ = ‖tA σ i‖ * ‖tA' σ i‖ * ‖σ (c' i)‖) :
    hodgeMarkedHeight K tB tB' i = hodgeMarkedHeight K tA tA' i := by
  have h1 := hodgeMarkedHeight_sub_eq_log_norm_of_dual_homs tA tA' tB tB' c c' i htA htA' htB
    htB' hci hci' harch
  have h2 := abs_norm_tangent_eq_of_primeToP f f' hzA hzB hzA' hzB' τ τ' i hmA hmB hmA' hmB'
    hprimA hprimB hprimA' hprimB' hci hci' hc hc' h
  have h3 : |(Algebra.norm ℚ (c' i) : ℝ)| = |(Algebra.norm ℚ (c i) : ℝ)| := by
    rw [← Rat.cast_abs, ← Rat.cast_abs, h2]
  rw [h3, sub_self, zero_div] at h1
  exact sub_eq_zero.mp h1

end New.Arakelov
