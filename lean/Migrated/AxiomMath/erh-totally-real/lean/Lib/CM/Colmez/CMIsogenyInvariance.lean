import Lib.CM.Colmez.PrimeToPDegree
import Lib.CM.Colmez.DiagonalIndex
import Lib.CM.Colmez.IsogenyFormula

/-!
# The Faltings height of a CM abelian scheme does not change along an isogeny of the CM type

Colmez: the Faltings height of an abelian variety with complex multiplication by the maximal
order of `E` depends only on the CM type. Here, in charts: let `f : A ⟶ B` be a homomorphism of
smooth commutative group schemes over `Spec 𝓞 K` with an action of `𝓞 E`, in eigen-charts with
characters `emb i : E → K` (`2 · #ι = [E : ℚ]`) whose coordinate vectors generate the coordinate
lines of the Lie lattices, with tangent map `diag c`. Suppose

* `f` has `D` points in its kernel over every complex embedding of `K`;
* for every prime `p`, `f` factors through an isogeny of degree prime to `p` up to an element of
  the order whose norm is `D` up to integers prime to `p` (`HasPrimeToPFactorisation`);
* the Lie lattices of `A` and `B` have the same index over the standard lattice (the index
  theorem: both are the discriminant of the type).

Then the Faltings heights of `A` and `B` computed in these charts are equal
(`IsFaltingsHeight.eq_of_cm_isogeny`).

Proof: the isogeny formula `x_B − x_A = (½ Σ_σ log D − log [L_B : M_f L_A]) / [K : ℚ]`
(erh-15), `[L_B : M_f L_A] = ∏_i |N (c i)|` (`relIndex_map_diagonal_mul`), and
`|N (c i)| ^ [E : ℚ] = D ^ [K : ℚ]` (`abs_norm_tangent_pow_eq_of_primeToP`), so that
`log [L_B : M_f L_A] = #ι · ([K : ℚ] / [E : ℚ]) log D = ([K : ℚ] / 2) log D`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module

variable {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [NumberField E]
  {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)}
  {mA mB : 𝓞 E → Matrix ι ι (of K)}

/-- **Isogeny invariance of the Faltings height of CM abelian schemes, in charts.** -/
theorem IsFaltingsHeight.eq_of_cm_isogeny {d d' : ℕ}
    (hsmA : SmoothOfRelativeDimension d A.hom) (hsmB : SmoothOfRelativeDimension d' B.hom)
    (f : A ⟶ B) [IsAdditive f]
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzB : IsLieChart B (genericBase K) VB zB mB)
    (emb : ι → (E →+* K)) (hmA : ∀ (a : 𝓞 E) (i : ι), mA a i i = emb i a)
    (hmB : ∀ (a : 𝓞 E) (i : ι), mB a i i = emb i a)
    (hprimA : ∀ (i : ι) (x : K), (Pi.single i x : ι → K) ∈ lieLattice A zA ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    (hprimB : ∀ (i : ι) (x : K), (Pi.single i x : ι → K) ∈ lieLattice B zB ↔
      x ∈ (algebraMap (𝓞 K) K).range)
    {c : ι → K} (hc0 : ∀ i, c i ≠ 0)
    (hc : LinearMap.toMatrix' (tangentMapₗ f zB hzA hzB (genDualBase_eq K)) = Matrix.diagonal c)
    {D : ℕ} (hD : D ≠ 0)
    (hdeg : ∀ σ : K →+* ℂ, Nat.card (compHom f (T := Over.mk (complexBase σ))).ker = D)
    (hloc : ∀ p : ℕ, p.Prime → HasPrimeToPFactorisation (E := E) p f D hzA hzB)
    (hidx : (stdLattice K ι).toAddSubgroup.relIndex (lieLattice A zA).toAddSubgroup =
      (stdLattice K ι).toAddSubgroup.relIndex (lieLattice B zB).toAddSubgroup)
    (hidx0 : (stdLattice K ι).toAddSubgroup.relIndex (lieLattice A zA).toAddSubgroup ≠ 0)
    (hcard : 2 * Fintype.card ι = finrank ℚ E)
    {xA xB : ℝ} (hA : IsFaltingsHeight A zA xA) (hB : IsFaltingsHeight B zB xB) :
    xB = xA := by
  -- the tangent entries are integers
  have h1A (i : ι) : (Pi.single i 1 : ι → K) ∈ lieLattice A zA := (hprimA i 1).2 ⟨1, map_one _⟩
  have h1B (i : ι) : (Pi.single i 1 : ι → K) ∈ lieLattice B zB := (hprimB i 1).2 ⟨1, map_one _⟩
  have hint (i : ι) : c i ∈ (algebraMap (𝓞 K) K).range :=
    single_mul_mem_range_of_diagonal f hzA hzB hc i (h1A i) fun x hx ↦ (hprimB i x).1 hx
  choose C hC using hint
  have hC0 (i : ι) : C i ≠ 0 := by
    rintro h0
    apply hc0 i
    rw [← hC i, h0, map_zero]
  -- the tangent map is the diagonal map
  have hT : tangentMapₗ f zB hzA hzB (genDualBase_eq K) = diagLin C := by
    have h := congrArg Matrix.toLin' hc
    rw [Matrix.toLin'_toMatrix'] at h
    rw [h]
    congr 2
    funext i
    exact (hC i).symm
  have hbij : Function.Bijective (tangentMapₗ f zB hzA hzB (genDualBase_eq K)) := by
    rw [hT]
    exact ⟨diagLin_injective C hC0,
      LinearMap.injective_iff_surjective.mp (diagLin_injective C hC0)⟩
  have hformula := IsFaltingsHeight.sub_eq_of_hom (O := 𝓞 E) f hsmA hsmB hzA hzB hbij hA hB
  -- the index
  have hstdA : stdLattice K ι ≤ lieLattice A zA := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h1A i
  have hstdB : stdLattice K ι ≤ lieLattice B zB := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h1B i
  have hAB := map_tangentMap_lieLattice_le f hzA hzB
  rw [hT] at hAB hformula
  have hmul := relIndex_map_diagonal_mul C hC0 hstdA hstdB hAB
  rw [← hidx] at hmul
  have hindex : ((lieLattice A zA).map ((diagLin C).restrictScalars (𝓞 K))).toAddSubgroup.relIndex
      (lieLattice B zB).toAddSubgroup = ∏ i, (Algebra.norm ℤ (C i)).natAbs := by
    rw [mul_comm] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hidx0) hmul
  -- the logarithm of the index
  have hE : (finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
  have hlog (i : ι) : Real.log ((Algebra.norm ℤ (C i)).natAbs : ℝ) =
      (finrank ℚ K : ℝ) / finrank ℚ E * Real.log D := by
    have h := abs_norm_tangent_pow_eq_of_primeToP f hD hzA hzB (emb i) i (fun a ↦ hmA a i)
      (fun a ↦ hmB a i) (hprimA i) (hprimB i) (hc0 i) hc hloc
    have h2 : ((Algebra.norm ℤ (C i)).natAbs : ℝ) = ((|Algebra.norm ℚ (c i)| : ℚ) : ℝ) := by
      rw [← hC i, ← Algebra.coe_norm_int, Nat.cast_natAbs]
      push_cast
      rfl
    have h3 : ((|Algebra.norm ℚ (c i)| : ℚ) : ℝ) ^ finrank ℚ E = (D : ℝ) ^ finrank ℚ K := by
      exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) h
    have h4 := congrArg Real.log h3
    rw [Real.log_pow, Real.log_pow] at h4
    rw [h2]
    field_simp
    linarith
  have hlogidx : Real.log (((lieLattice A zA).map
      ((diagLin C).restrictScalars (𝓞 K))).toAddSubgroup.relIndex
        (lieLattice B zB).toAddSubgroup : ℝ) = (finrank ℚ K : ℝ) / 2 * Real.log D := by
    rw [hindex, Nat.cast_prod, Real.log_prod (fun i _ ↦ by
      have : (Algebra.norm ℤ (C i)) ≠ 0 := Algebra.norm_ne_zero_iff.mpr (hC0 i)
      exact_mod_cast Int.natAbs_ne_zero.mpr this)]
    simp only [hlog, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc2 : (Fintype.card ι : ℝ) = (finrank ℚ E : ℝ) / 2 := by
      have : ((2 * Fintype.card ι : ℕ) : ℝ) = (finrank ℚ E : ℝ) := by rw [hcard]
      push_cast at this
      linarith
    rw [hc2]
    field_simp
  have hsum : ∑ σ : K →+* ℂ,
      Real.log (Nat.card (compHom f (T := Over.mk (complexBase σ))).ker) =
      (finrank ℚ K : ℝ) * Real.log D := by
    simp only [hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [NumberField.Embeddings.card K ℂ]
  rw [hsum, hlogidx] at hformula
  have : xB - xA = 0 := by
    rw [hformula]
    ring
  exact sub_eq_zero.mp this

end New.Arakelov
