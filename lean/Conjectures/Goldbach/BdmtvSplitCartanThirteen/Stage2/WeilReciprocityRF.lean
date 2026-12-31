import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.DivisorsCore

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 2 (Weil Reciprocity for `RatFunc F` and Block-Triangular Determinant Helper)

Provides:
1. `det_short_exact`, `norm_algEquiv`, `norm_pi_eq_prod`: general linear-algebra helpers for
   determinants on short exact sequences and norms on finite products of finite-dimensional
   algebras over a field `F`.
2. `polyQuotBasis`, `polyNorm`, and `polyNorm_reciprocity`: resultant reciprocity for nonzero
   polynomials `p, q : Polynomial F` over an arbitrary field `F`, proved via splitting fields.
3. `PlaceRF`, `placeDegRF`, `ordRF`, `resAtRF`, `normResRF`, `tameSymRF`, and
   **`prod_tameSymRF_eq_one`**: Weil reciprocity (`∏ᶠ v, tameSymRF v r₁ r₂ = 1`) for the rational
   function field `RatFunc F` in arbitrary characteristic.
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Classical

/-! ## 1. Block Upper-Triangular Determinant Helper and Norm on Products -/

/-- Determinant multiplicativity on a short exact sequence of finite-dimensional vector spaces
`0 → V1 →[i] V →[π] V2 → 0` with commuting endomorphisms `T1, T, T2`. -/
theorem det_short_exact {F V V1 V2 : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup V1] [Module F V1] [FiniteDimensional F V1]
    [AddCommGroup V2] [Module F V2] [FiniteDimensional F V2]
    (i : V1 →ₗ[F] V) (π : V →ₗ[F] V2)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hexact : LinearMap.ker π = LinearMap.range i)
    (T : V →ₗ[F] V) (T1 : V1 →ₗ[F] V1) (T2 : V2 →ₗ[F] V2)
    (h1 : T ∘ₗ i = i ∘ₗ T1) (h2 : π ∘ₗ T = T2 ∘ₗ π) :
    LinearMap.det T = LinearMap.det T1 * LinearMap.det T2 := by
  let b1 : Module.Basis (Fin (Module.finrank F V1)) F V1 := Module.finBasis F V1
  let b2 : Module.Basis (Fin (Module.finrank F V2)) F V2 := Module.finBasis F V2
  let s : Fin (Module.finrank F V2) → V := fun j => Classical.choose (hπ (b2 j))
  have hs : ∀ j, π (s j) = b2 j := fun j => Classical.choose_spec (hπ (b2 j))
  let vfam : Fin (Module.finrank F V1) ⊕ Fin (Module.finrank F V2) → V :=
    Sum.elim (fun k => i (b1 k)) s
  have hli : LinearIndependent F vfam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_split : ∑ k, c (Sum.inl k) • i (b1 k) + ∑ j, c (Sum.inr j) • s j = 0 := by
      simpa [vfam, Fintype.sum_sum_type] using hc
    have hπ_sum : ∑ j, c (Sum.inr j) • b2 j = 0 := by
      have h0 := congrArg π hc_split
      rw [map_add, map_zero, map_sum, map_sum] at h0
      have hleft : ∑ k, π (c (Sum.inl k) • i (b1 k)) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        rw [map_smul]
        have hker : i (b1 k) ∈ LinearMap.ker π := by
          rw [hexact]; exact ⟨b1 k, rfl⟩
        rw [LinearMap.mem_ker.mp hker, smul_zero]
      rw [hleft, zero_add] at h0
      simpa [map_smul, hs] using h0
    have hcr : ∀ j, c (Sum.inr j) = 0 := Fintype.linearIndependent_iff.mp b2.linearIndependent _ hπ_sum
    have hcl_sum : ∑ k, c (Sum.inl k) • b1 k = 0 := by
      have hright : ∑ j, c (Sum.inr j) • s j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hcr j, zero_smul]
      rw [hright, add_zero] at hc_split
      apply hi
      rw [map_sum, map_zero]
      simpa [map_smul] using hc_split
    have hcl : ∀ k, c (Sum.inl k) = 0 := Fintype.linearIndependent_iff.mp b1.linearIndependent _ hcl_sum
    rintro (k | j)
    · exact hcl k
    · exact hcr j
  have hsp : ⊤ ≤ Submodule.span F (Set.range vfam) := by
    intro v _
    let w2 : V := ∑ j, (b2.repr (π v) j) • s j
    have hdiff_ker : v - w2 ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, map_sum]
      have hw2 : ∑ j, π ((b2.repr (π v) j) • s j) = π v := by
        simp [map_smul, hs]
      rw [hw2, sub_self]
    rw [hexact] at hdiff_ker
    rcases hdiff_ker with ⟨u, hu⟩
    have hv_eq : v = ∑ k, (b1.repr u k) • vfam (Sum.inl k) +
        ∑ j, (b2.repr (π v) j) • vfam (Sum.inr j) := by
      have hu_eq : i u = ∑ k, (b1.repr u k) • i (b1 k) := by
        conv_lhs => rw [← b1.sum_repr u]
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ => map_smul i _ _
      calc v = (v - w2) + w2 := by abel
        _ = i u + w2 := by rw [hu]
        _ = ∑ k, (b1.repr u k) • vfam (Sum.inl k) +
            ∑ j, (b2.repr (π v) j) • vfam (Sum.inr j) := by
          rw [hu_eq]; rfl
    rw [hv_eq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => ?_) (Submodule.sum_mem _ fun j _ => ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl k, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
  let b : Module.Basis (Fin (Module.finrank F V1) ⊕ Fin (Module.finrank F V2)) F V :=
    Module.Basis.mk hli hsp
  have hb_inl : ∀ k, b (Sum.inl k) = i (b1 k) := fun k => by simp [b, vfam]
  have hb_inr : ∀ j, b (Sum.inr j) = s j := fun j => by simp [b, vfam]
  have hT_inl : ∀ k, T (b (Sum.inl k)) = ∑ m, (b1.repr (T1 (b1 k)) m) • b (Sum.inl m) := by
    intro k
    rw [hb_inl]
    have hcomp : T (i (b1 k)) = i (T1 (b1 k)) := LinearMap.congr_fun h1 (b1 k)
    rw [hcomp]
    conv_lhs => rw [← b1.sum_repr (T1 (b1 k))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, hb_inl]
  let B : Matrix (Fin (Module.finrank F V1)) (Fin (Module.finrank F V2)) F :=
    Matrix.of fun m j => b.repr (T (b (Sum.inr j))) (Sum.inl m)
  have hmat : LinearMap.toMatrix b b T =
      Matrix.fromBlocks (LinearMap.toMatrix b1 b1 T1) B 0
        (LinearMap.toMatrix b2 b2 T2) := by
    ext r c
    cases r with
    | inl m =>
      cases c with
      | inl k =>
        rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply,
          hT_inl k, map_sum, Finset.sum_apply']
        rw [Finset.sum_eq_single m]
        · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same, mul_one]
        · intro x _ hxm
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self,
            Finsupp.single_eq_of_ne (fun h => hxm (Sum.inl.inj h).symm), mul_zero]
        · intro h; exact absurd (Finset.mem_univ m) h
      | inr j =>
        rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂]
        rfl
    | inr l =>
      cases c with
      | inl k =>
        rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
          hT_inl k, map_sum, Finset.sum_apply']
        apply Finset.sum_eq_zero
        intro x _
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self,
          Finsupp.single_eq_of_ne (by intro h; cases h), mul_zero]
      | inr j =>
        rw [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply]
        have hrepr := congrArg π (b.sum_repr (T (b (Sum.inr j))))
        rw [map_sum, Fintype.sum_sum_type] at hrepr
        have hleft0 : ∑ k, π ((b.repr (T (b (Sum.inr j))) (Sum.inl k)) • b (Sum.inl k)) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          rw [map_smul, hb_inl]
          have hker : i (b1 k) ∈ LinearMap.ker π := by rw [hexact]; exact ⟨b1 k, rfl⟩
          rw [LinearMap.mem_ker.mp hker, smul_zero]
        rw [hleft0, zero_add] at hrepr
        have hright : ∑ p, (b.repr (T (b (Sum.inr j))) (Sum.inr p)) • b2 p = T2 (b2 j) := by
          have hcomp : π (T (s j)) = T2 (π (s j)) := LinearMap.congr_fun h2 (s j)
          rw [hb_inr, hcomp, hs] at hrepr
          simpa [map_smul, hb_inr, hs] using hrepr
        have hcoeff := congrArg (fun v => b2.repr v l) hright
        rw [map_sum, Finset.sum_apply', Finset.sum_eq_single l] at hcoeff
        · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b2.repr_self, Finsupp.single_eq_same, mul_one] at hcoeff
          exact hcoeff
        · intro x _ hxl
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b2.repr_self,
            Finsupp.single_eq_of_ne hxl.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ l) h
  rw [← LinearMap.det_toMatrix b T, hmat, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix b1 T1, LinearMap.det_toMatrix b2 T2]

/-- `Algebra.norm` is invariant under algebra isomorphisms. -/
theorem norm_algEquiv {F A B : Type*} [Field F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (e : A ≃ₐ[F] B) (x : A) :
    Algebra.norm F (e x) = Algebra.norm F x := by
  rw [Algebra.norm_apply, Algebra.norm_apply]
  have hconj : Algebra.lmul F B (e x) =
      (e.toLinearEquiv : A →ₗ[F] B) ∘ₗ Algebra.lmul F A x ∘ₗ (e.toLinearEquiv.symm : B →ₗ[F] A) := by
    ext y
    change e x * y = e (x * e.symm y)
    rw [map_mul, AlgEquiv.apply_symm_apply]
  rw [hconj]
  exact LinearMap.det_conj (Algebra.lmul F A x) e.toLinearEquiv

/-- `Algebra.norm` on a binary product of finite-dimensional `F`-algebras is the product of norms. -/
theorem norm_prod_eq_mul {F A B : Type*} [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    (x : A × B) :
    Algebra.norm F x = Algebra.norm F x.1 * Algebra.norm F x.2 := by
  rw [Algebra.norm_apply, Algebra.norm_apply, Algebra.norm_apply]
  refine det_short_exact (LinearMap.inl F A B) (LinearMap.snd F A B)
    (fun a1 a2 h => by simpa using congrArg Prod.fst h)
    (fun b => ⟨(0, b), rfl⟩)
    (by
      ext ⟨a, b⟩
      simp only [LinearMap.mem_ker, LinearMap.snd_apply, LinearMap.mem_range, LinearMap.inl_apply,
        Prod.mk.injEq]
      exact ⟨fun hb => ⟨a, rfl, hb.symm⟩, fun ⟨_, _, hb⟩ => hb.symm⟩)
    (Algebra.lmul F (A × B) x) (Algebra.lmul F A x.1) (Algebra.lmul F B x.2)
    (by apply LinearMap.ext; intro a; ext <;> simp)
    (by apply LinearMap.ext; intro p; rfl)

/-- `Algebra.norm` on a finite product of finite-dimensional `F`-algebras equals the product of
component norms. -/
theorem norm_pi_eq_prod {F ι : Type*} [Field F] [Fintype ι]
    (B : ι → Type*) [∀ i, Ring (B i)] [∀ i, Algebra F (B i)]
    [∀ i, FiniteDimensional F (B i)] (x : ∀ i, B i) :
    Algebra.norm F x = ∏ i : ι, Algebra.norm F (x i) := by
  suffices h : ∀ (s : Finset ι) (y : ∀ i : s, B i.1),
      Algebra.norm F y = ∏ i ∈ s.attach, Algebra.norm F (y i) by
    let e : (∀ i : ι, B i) ≃ₐ[F] (∀ i : (Finset.univ : Finset ι), B i.1) :=
      { toFun := fun f i => f i.1
        invFun := fun f i => f ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    rw [← norm_algEquiv e x, h Finset.univ (e x)]
    exact Finset.prod_attach Finset.univ (fun i => Algebra.norm F (x i))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y
    have hsub : Subsingleton (∀ i : (∅ : Finset ι), B i.1) :=
      ⟨fun a b => funext fun i => absurd i.2 (Finset.notMem_empty _)⟩
    rw [Finset.attach_empty, Finset.prod_empty, Algebra.norm_apply]
    have hfin0 : Module.finrank F (∀ i : (∅ : Finset ι), B i.1) = 0 := Module.finrank_zero_of_subsingleton
    let b0 : Module.Basis (Fin 0) F (∀ i : (∅ : Finset ι), B i.1) :=
      (Module.finBasis F (∀ i : (∅ : Finset ι), B i.1)).reindex (finCongr hfin0)
    rw [← LinearMap.det_toMatrix b0]
    exact Matrix.det_isEmpty
  | insert a s ha ih =>
    intro y
    let e : (∀ i : ↥(insert a s), B i.1) ≃ₐ[F] (B a × (∀ i : ↥s, B i.1)) :=
      { toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩,
          fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i =>
          if hia : i.1 = a then cast (congrArg B hia.symm) p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hia⟩
        left_inv := fun f => by
          ext ⟨i, hi⟩
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        right_inv := fun ⟨ba, fs⟩ => by
          apply Prod.ext
          · simp
          · funext i
            have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
            simp [hne]
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    rw [← norm_algEquiv e y, norm_prod_eq_mul, ih (e y).2]
    have hprod : ∏ i ∈ (insert a s).attach, Algebra.norm F (y i) =
        Algebra.norm F (y ⟨a, Finset.mem_insert_self a s⟩) *
        ∏ i ∈ s.attach, Algebra.norm F (y ⟨i.1, Finset.mem_insert_of_mem i.2⟩) := by
      have h1 := Finset.prod_attach (insert a s)
        (fun i => if hi : i ∈ insert a s then Algebra.norm F (y ⟨i, hi⟩) else 1)
      have h2 := Finset.prod_attach s
        (fun i => if hi : i ∈ insert a s then Algebra.norm F (y ⟨i, hi⟩) else 1)
      have hL : ∏ i ∈ (insert a s).attach, Algebra.norm F (y i) =
          ∏ i ∈ insert a s, (if hi : i ∈ insert a s then Algebra.norm F (y ⟨i, hi⟩) else 1) := by
        rw [← h1]
        exact Finset.prod_congr rfl fun i _ => by simp [i.2]
      have hR : ∏ i ∈ s.attach, Algebra.norm F (y ⟨i.1, Finset.mem_insert_of_mem i.2⟩) =
          ∏ i ∈ s, (if hi : i ∈ insert a s then Algebra.norm F (y ⟨i, hi⟩) else 1) := by
        rw [← h2]
        exact Finset.prod_congr rfl fun i _ => by simp [Finset.mem_insert_of_mem i.2]
      rw [hL, hR, Finset.prod_insert ha]
      simp
    rw [hprod]; rfl

/-! ## 2. Polynomial Quotient Basis, `polyNorm`, and Resultant Reciprocity -/

/-- Monic normalization `C p.leadingCoeff⁻¹ * p` of a polynomial `p : Polynomial F`. -/
noncomputable def monicNorm {F : Type*} [Field F] (p : Polynomial F) : Polynomial F :=
  Polynomial.C p.leadingCoeff⁻¹ * p

theorem monicNorm_monic {F : Type*} [Field F] {p : Polynomial F} (hp : p ≠ 0) :
    (monicNorm p).Monic := by
  rw [monicNorm, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp)]

theorem monicNorm_natDegree {F : Type*} [Field F] {p : Polynomial F} (hp : p ≠ 0) :
    (monicNorm p).natDegree = p.natDegree := by
  rw [monicNorm, Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp))]

theorem ideal_span_monicNorm {F : Type*} [Field F] {p : Polynomial F} (hp : p ≠ 0) :
    Ideal.span ({monicNorm p} : Set (Polynomial F)) = Ideal.span ({p} : Set (Polynomial F)) := by
  apply le_antisymm
  · rw [Ideal.span_singleton_le_span_singleton]; exact ⟨Polynomial.C p.leadingCoeff⁻¹, mul_comm _ _⟩
  · rw [Ideal.span_singleton_le_span_singleton]
    refine ⟨Polynomial.C p.leadingCoeff, ?_⟩
    rw [monicNorm, mul_comm, ← mul_assoc, ← Polynomial.C_mul,
      mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp), map_one, one_mul]

private lemma modByMonic_smul {F : Type*} [Field F] (c : F) (r q : Polynomial F) (hq : q.Monic) :
    Polynomial.modByMonic (c • r) q = c • Polynomial.modByMonic r q := by
  by_cases hc : c = 0
  · subst hc; simp [Polynomial.zero_modByMonic]
  · have hdiv : Polynomial.modByMonic r q + q * Polynomial.divByMonic r q = r :=
      Polynomial.modByMonic_add_div r q
    have hlt : (c • Polynomial.modByMonic r q).degree < q.degree := by
      rw [Polynomial.smul_eq_C_mul, Polynomial.degree_C_mul hc]
      exact Polynomial.degree_modByMonic_lt r hq
    have hmul0 : Polynomial.modByMonic (q * (c • Polynomial.divByMonic r q)) q = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hq).mpr ⟨_, rfl⟩
    have heq : c • r = c • Polynomial.modByMonic r q + q * (c • Polynomial.divByMonic r q) := by
      rw [mul_smul_comm, ← smul_add, hdiv]
    rw [heq, Polynomial.add_modByMonic, hmul0, add_zero, (Polynomial.modByMonic_eq_self_iff hq).mpr hlt]

/-- Explicit `F`-basis `{1, X, ..., X^(deg p - 1)}` of `Polynomial F ⧸ Ideal.span {p}` for `p ≠ 0`,
working uniformly even when `p.natDegree = 0`. -/
noncomputable def polyQuotBasis {F : Type*} [Field F] (p : Polynomial F) (hp : p ≠ 0) :
    Module.Basis (Fin p.natDegree) F (Polynomial F ⧸ Ideal.span ({p} : Set (Polynomial F))) := by
  have hm : (monicNorm p).Monic := monicNorm_monic hp
  have hdeg : (monicNorm p).natDegree = p.natDegree := monicNorm_natDegree hp
  have hspan : Ideal.span ({monicNorm p} : Set (Polynomial F)) = Ideal.span ({p} : Set (Polynomial F)) :=
    ideal_span_monicNorm hp
  let toFun : (Polynomial F ⧸ Ideal.span ({p} : Set (Polynomial F))) →ₗ[F] (Fin p.natDegree → F) :=
    Submodule.liftQ ((Ideal.span ({p} : Set (Polynomial F))).restrictScalars F)
      { toFun := fun r (i : Fin p.natDegree) => (Polynomial.modByMonic r (monicNorm p)).coeff i.1
        map_add' := fun r1 r2 => by
          ext i
          rw [Polynomial.add_modByMonic, Polynomial.coeff_add]; rfl
        map_smul' := fun c r => by
          ext i
          rw [modByMonic_smul c r (monicNorm p) hm, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
          rfl }
      (by
        intro r hr
        rw [LinearMap.mem_ker]
        ext i
        change r ∈ Ideal.span ({p} : Set (Polynomial F)) at hr
        rw [← hspan, Ideal.mem_span_singleton] at hr
        have hrem : Polynomial.modByMonic r (monicNorm p) = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr hr
        simp [hrem])
  let invFun : (Fin p.natDegree → F) →ₗ[F] (Polynomial F ⧸ Ideal.span ({p} : Set (Polynomial F))) :=
    { toFun := fun v => Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F)))
        (∑ i : Fin p.natDegree, Polynomial.C (v i) * Polynomial.X ^ i.1)
      map_add' := fun v1 v2 => by
        rw [← map_add]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [add_mul]
      map_smul' := fun c v => by
        have hsmul : ∀ r : Polynomial F,
            Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F))) (Polynomial.C c * r) =
            c • Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F))) r := by
          intro r
          rw [← Polynomial.smul_eq_C_mul]
          exact map_smul (Ideal.Quotient.mkₐ F (Ideal.span ({p} : Set (Polynomial F)))) c r
        simp only [RingHom.id_apply, ← hsmul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_assoc] }
  have hleft : Function.LeftInverse invFun toFun := by
    intro q
    induction q using Quotient.inductionOn' with
    | h r =>
      change invFun (fun i => (Polynomial.modByMonic r (monicNorm p)).coeff i.1) =
        Ideal.Quotient.mk _ r
      have hrem_eq : ∑ i : Fin p.natDegree,
          Polynomial.C ((Polynomial.modByMonic r (monicNorm p)).coeff i.1) * Polynomial.X ^ i.1 =
          Polynomial.modByMonic r (monicNorm p) := by
        ext n
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply]
        by_cases hn : n < p.natDegree
        · rw [Finset.sum_eq_single ⟨n, hn⟩]
          · simp
          · intro j _ hne
            have hj : j.1 ≠ n := fun h => hne (Fin.ext h)
            simp [Ne.symm hj]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · have hzero : (Polynomial.modByMonic r (monicNorm p)).coeff n = 0 := by
            by_cases hr0 : Polynomial.modByMonic r (monicNorm p) = 0
            · simp [hr0]
            · apply Polynomial.coeff_eq_zero_of_natDegree_lt
              have hlt := Polynomial.natDegree_modByMonic_lt r hm (fun h1 =>
                hr0 (by rw [h1, Polynomial.modByMonic_one]))
              omega
          rw [hzero]
          apply Finset.sum_eq_zero
          intro j _
          have hj : n ≠ j.1 := by omega
          simp [hj]
      change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ r
      rw [hrem_eq, Ideal.Quotient.eq, ← hspan, Ideal.mem_span_singleton]
      refine ⟨-Polynomial.divByMonic r (monicNorm p), ?_⟩
      have hdiv := Polynomial.modByMonic_add_div r (monicNorm p)
      linear_combination hdiv
  have hright : Function.RightInverse invFun toFun := by
    intro v
    ext j
    change (Polynomial.modByMonic
      (∑ i : Fin p.natDegree, Polynomial.C (v i) * Polynomial.X ^ i.1) (monicNorm p)).coeff j.1 = v j
    have hdeg_lt : (∑ i : Fin p.natDegree, Polynomial.C (v i) * Polynomial.X ^ i.1).degree <
        (monicNorm p).degree := by
      have hm_deg : (monicNorm p).degree = (p.natDegree : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hm.ne_zero, hdeg]
      rw [hm_deg]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe p.natDegree)).mpr ?_
      intro i _
      calc (Polynomial.C (v i) * Polynomial.X ^ i.1).degree
          ≤ (Polynomial.C (v i)).degree + (Polynomial.X ^ i.1).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (i.1 : WithBot ℕ) := by
            gcongr
            · exact Polynomial.degree_C_le
            · exact Polynomial.degree_X_pow_le i.1
        _ = (i.1 : WithBot ℕ) := zero_add _
        _ < (p.natDegree : WithBot ℕ) := WithBot.coe_lt_coe.mpr i.2
    rw [(Polynomial.modByMonic_eq_self_iff hm).mpr hdeg_lt, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      have hi : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      simp [Ne.symm hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  exact Module.Basis.ofEquivFun (LinearEquiv.ofLinearMap toFun invFun
    (LinearMap.ext fun v => hright v) (LinearMap.ext fun q => hleft q))

theorem polyQuotBasis_repr_mk {F : Type*} [Field F] {p : Polynomial F} (hp : p ≠ 0)
    (r : Polynomial F) (i : Fin p.natDegree) :
    (polyQuotBasis p hp).repr (Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F))) r) i =
      (Polynomial.modByMonic r (monicNorm p)).coeff i.1 := by
  unfold polyQuotBasis
  rw [Module.Basis.ofEquivFun_repr_apply]
  rfl

theorem polyQuotBasis_apply {F : Type*} [Field F] {p : Polynomial F} (hp : p ≠ 0)
    (i : Fin p.natDegree) :
    polyQuotBasis p hp i = Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F))) (Polynomial.X ^ i.1) := by
  apply (polyQuotBasis p hp).repr.injective
  ext j
  rw [Module.Basis.repr_self, Finsupp.single_apply, polyQuotBasis_repr_mk]
  have hm := monicNorm_monic hp
  have hlt : (Polynomial.X ^ i.1 : Polynomial F).degree < (monicNorm p).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hm.ne_zero, monicNorm_natDegree hp]
    exact WithBot.coe_lt_coe.mpr i.2
  rw [(Polynomial.modByMonic_eq_self_iff hm).mpr hlt, Polynomial.coeff_X_pow]
  by_cases h : i = j
  · subst h; simp
  · have h' : j.1 ≠ i.1 := fun he => h (Fin.ext he.symm)
    simp [h, h']

theorem polyQuot_finiteDimensional {F : Type*} [Field F] {p : Polynomial F} (hp : p ≠ 0) :
    FiniteDimensional F (Polynomial F ⧸ Ideal.span ({p} : Set (Polynomial F))) :=
  Module.Finite.of_basis (polyQuotBasis p hp)

/-- The polynomial resultant norm `N_{F[X]/(p) / F}(q mod p)`. -/
noncomputable def polyNorm {F : Type*} [Field F] (p q : Polynomial F) : F :=
  Algebra.norm F (Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F))) q)

theorem polyNorm_mul_right {F : Type*} [Field F] (p q1 q2 : Polynomial F) :
    polyNorm p (q1 * q2) = polyNorm p q1 * polyNorm p q2 := by
  simp only [polyNorm, map_mul]

theorem polyNorm_one_right {F : Type*} [Field F] (p : Polynomial F) :
    polyNorm p 1 = 1 := by
  simp only [polyNorm, map_one]

theorem polyNorm_C_left {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (q : Polynomial F) :
    polyNorm (Polynomial.C c) q = 1 := by
  have hp : Polynomial.C c ≠ 0 := Polynomial.C_ne_zero.mpr hc
  rw [polyNorm, Algebra.norm_eq_matrix_det (polyQuotBasis (Polynomial.C c) hp)]
  have h0 : (Polynomial.C c).natDegree = 0 := Polynomial.natDegree_C c
  let e : Fin (Polynomial.C c).natDegree ≃ Empty :=
    (finCongr h0).trans finZeroEquiv
  have : IsEmpty (Fin (Polynomial.C c).natDegree) := e.isEmpty
  exact Matrix.det_isEmpty

theorem polyNorm_C_right {F : Type*} [Field F] {p : Polynomial F} (hp : p ≠ 0) (c : F) :
    polyNorm p (Polynomial.C c) = c ^ p.natDegree := by
  have : FiniteDimensional F (Polynomial F ⧸ Ideal.span ({p} : Set (Polynomial F))) :=
    polyQuot_finiteDimensional hp
  have hmk : Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial F))) (Polynomial.C c) =
      algebraMap F (Polynomial F ⧸ Ideal.span ({p} : Set (Polynomial F))) c := rfl
  rw [polyNorm, hmk, Algebra.norm_algebraMap, Module.finrank_eq_card_basis (polyQuotBasis p hp),
    Fintype.card_fin]

theorem polyNorm_X_sub_C {F : Type*} [Field F] (a : F) (q : Polynomial F) :
    polyNorm (Polynomial.X - Polynomial.C a) q = q.eval a := by
  have hp : Polynomial.X - Polynomial.C a ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have hmon : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
  have hdeg : (Polynomial.X - Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
  have hmn : monicNorm (Polynomial.X - Polynomial.C a) = Polynomial.X - Polynomial.C a := by
    rw [monicNorm, hmon.leadingCoeff, inv_one, map_one, one_mul]
  let b := (polyQuotBasis (Polynomial.X - Polynomial.C a) hp).reindex (finCongr hdeg)
  rw [polyNorm, Algebra.norm_eq_matrix_det b, Matrix.det_fin_one,
    Algebra.leftMulMatrix_eq_repr_mul]
  have hb0 : b 0 = Ideal.Quotient.mk (Ideal.span ({Polynomial.X - Polynomial.C a} : Set (Polynomial F))) 1 := by
    rw [Module.Basis.reindex_apply, polyQuotBasis_apply]
    simp
  rw [hb0, map_one, mul_one, Module.Basis.repr_reindex_apply, polyQuotBasis_repr_mk, hmn,
    Polynomial.modByMonic_X_sub_C_eq_C_eval]
  simp

/-- Multiplicativity of `polyNorm` in the modulus, via `det_short_exact`. -/
theorem polyNorm_mul_left {F : Type*} [Field F] {p1 p2 : Polynomial F}
    (hp1 : p1 ≠ 0) (hp2 : p2 ≠ 0) (q : Polynomial F) :
    polyNorm (p1 * p2) q = polyNorm p1 q * polyNorm p2 q := by
  have hp12 : p1 * p2 ≠ 0 := mul_ne_zero hp1 hp2
  have := polyQuot_finiteDimensional hp1
  have := polyQuot_finiteDimensional hp2
  have := polyQuot_finiteDimensional hp12
  let I1 : Ideal (Polynomial F) := Ideal.span ({p1} : Set (Polynomial F))
  let I2 : Ideal (Polynomial F) := Ideal.span ({p2} : Set (Polynomial F))
  let I12 : Ideal (Polynomial F) := Ideal.span ({p1 * p2} : Set (Polynomial F))
  have hle : I12 ≤ I1 := Ideal.span_singleton_le_span_singleton.mpr ⟨p2, rfl⟩
  let πAlg : (Polynomial F ⧸ I12) →ₐ[F] (Polynomial F ⧸ I1) :=
    Ideal.Quotient.liftₐ I12 (Ideal.Quotient.mkₐ F I1) (fun r hr => by
      change Ideal.Quotient.mk I1 r = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle hr))
  let π : (Polynomial F ⧸ I12) →ₗ[F] (Polynomial F ⧸ I1) := πAlg.toLinearMap
  let i : (Polynomial F ⧸ I2) →ₗ[F] (Polynomial F ⧸ I12) :=
    Submodule.liftQ (I2.restrictScalars F)
      { toFun := fun r => Ideal.Quotient.mk I12 (p1 * r)
        map_add' := fun r1 r2 => by rw [mul_add, map_add]
        map_smul' := fun c r => by
          change Ideal.Quotient.mk I12 (p1 * (c • r)) = c • Ideal.Quotient.mk I12 (p1 * r)
          rw [Polynomial.smul_eq_C_mul, show p1 * (Polynomial.C c * r) = Polynomial.C c * (p1 * r) by ring,
            ← Polynomial.smul_eq_C_mul]
          exact map_smul (Ideal.Quotient.mkₐ F I12) c (p1 * r) }
      (by
        intro r hr
        rw [LinearMap.mem_ker]
        change Ideal.Quotient.mk I12 (p1 * r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        change r ∈ I2 at hr
        rw [Ideal.mem_span_singleton] at hr
        rcases hr with ⟨u, rfl⟩
        exact ⟨u, by ring⟩)
  have hi_inj : Function.Injective i := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Quotient.inductionOn' with
    | h r =>
      change Ideal.Quotient.mk I12 (p1 * r) = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
      rcases hx with ⟨u, hu⟩
      change Ideal.Quotient.mk I2 r = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨u, mul_left_cancel₀ hp1 (by linear_combination hu)⟩
  have hπ_surj : Function.Surjective π := by
    intro y
    induction y using Quotient.inductionOn' with
    | h r => exact ⟨Ideal.Quotient.mk I12 r, rfl⟩
  have hexact : LinearMap.ker π = LinearMap.range i := by
    ext x
    induction x using Quotient.inductionOn' with
    | h r =>
      simp only [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro h0
        change Ideal.Quotient.mk I1 r = 0 at h0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
        rcases h0 with ⟨u, rfl⟩
        exact ⟨Ideal.Quotient.mk I2 u, rfl⟩
      · rintro ⟨y, hy⟩
        induction y using Quotient.inductionOn' with
        | h u =>
          change Ideal.Quotient.mk I12 (p1 * u) = Ideal.Quotient.mk I12 r at hy
          have hπeq := congrArg π hy
          change Ideal.Quotient.mk I1 (p1 * u) = Ideal.Quotient.mk I1 r at hπeq
          change Ideal.Quotient.mk I1 r = 0
          rw [← hπeq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact ⟨u, rfl⟩
  rw [polyNorm, polyNorm, polyNorm, Algebra.norm_apply, Algebra.norm_apply, Algebra.norm_apply,
    mul_comm (LinearMap.det _)]
  exact det_short_exact i π hi_inj hπ_surj hexact
    (Algebra.lmul F (Polynomial F ⧸ I12) (Ideal.Quotient.mk I12 q))
    (Algebra.lmul F (Polynomial F ⧸ I2) (Ideal.Quotient.mk I2 q))
    (Algebra.lmul F (Polynomial F ⧸ I1) (Ideal.Quotient.mk I1 q))
    (by
      apply LinearMap.ext; intro x
      induction x using Quotient.inductionOn' with
      | h r =>
        change Ideal.Quotient.mk I12 (q * (p1 * r)) = Ideal.Quotient.mk I12 (p1 * (q * r))
        congr 1; ring)
    (by
      apply LinearMap.ext; intro x
      induction x using Quotient.inductionOn' with
      | h r => rfl)

/-- Base change commutes with `polyNorm`. -/
theorem polyNorm_map {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    {p : Polynomial F} (hp : p ≠ 0) (q : Polynomial F) :
    φ (polyNorm p q) = polyNorm (p.map φ) (q.map φ) := by
  have hp' : p.map φ ≠ 0 := by
    intro h0
    apply hp
    exact Polynomial.map_injective φ φ.injective (by rw [h0, Polynomial.map_zero])
  have hdeg : (p.map φ).natDegree = p.natDegree := Polynomial.natDegree_map_eq_of_injective φ.injective p
  have hmn : monicNorm (p.map φ) = (monicNorm p).map φ := by
    simp only [monicNorm, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.leadingCoeff_map_of_injective φ.injective, map_inv₀]
  let bF := polyQuotBasis p hp
  let bL := (polyQuotBasis (p.map φ) hp').reindex (finCongr hdeg)
  rw [polyNorm, polyNorm, Algebra.norm_eq_matrix_det bF, Algebra.norm_eq_matrix_det bL,
    RingHom.map_det]
  congr 1
  ext j i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  change φ (bF.repr (Ideal.Quotient.mk _ q * bF i) j) =
    bL.repr (Ideal.Quotient.mk _ (q.map φ) * bL i) j
  have hbi : bF i = Ideal.Quotient.mk _ (Polynomial.X ^ i.1) := polyQuotBasis_apply hp i
  have hbiL : bL i = Ideal.Quotient.mk _ (Polynomial.X ^ i.1) := by
    rw [Module.Basis.reindex_apply, polyQuotBasis_apply]
    simp
  rw [hbi, hbiL, ← map_mul, ← map_mul, Module.Basis.repr_reindex_apply,
    polyQuotBasis_repr_mk, polyQuotBasis_repr_mk]
  rw [hmn, ← Polynomial.coeff_map, Polynomial.map_modByMonic φ (monicNorm_monic hp),
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  rfl

/-- Resultant reciprocity for split nonzero polynomials `p, q : Polynomial F`. -/
private theorem polyNorm_reciprocity_splits {F : Type*} [Field F]
    {p q : Polynomial F} (hp : p ≠ 0) (hq : q ≠ 0) (hps : p.Splits) (hqs : q.Splits) :
    p.leadingCoeff ^ q.natDegree * polyNorm p q =
      (-1 : F) ^ (p.natDegree * q.natDegree) * q.leadingCoeff ^ p.natDegree * polyNorm q p := by
  obtain ⟨mp, hmp⟩ := Polynomial.splits_iff_exists_multiset.mp hps
  obtain ⟨mq, hmq⟩ := Polynomial.splits_iff_exists_multiset.mp hqs
  have hprod_ne : ∀ m : Multiset F, (m.map fun a => Polynomial.X - Polynomial.C a).prod ≠ 0 := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact mul_ne_zero (Polynomial.X_sub_C_ne_zero a) ih
  have hprod_deg : ∀ m : Multiset F,
      (m.map fun a => Polynomial.X - Polynomial.C a).prod.natDegree = m.card := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons,
        Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) (hprod_ne s),
        Polynomial.natDegree_X_sub_C, ih, Multiset.card_cons]
      omega
  have hmp_card : mp.card = p.natDegree := by
    have h := congrArg Polynomial.natDegree hmp
    rw [Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hp), hprod_deg] at h
    exact h.symm
  have hmq_card : mq.card = q.natDegree := by
    have h := congrArg Polynomial.natDegree hmq
    rw [Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hq), hprod_deg] at h
    exact h.symm
  have hpolyNorm_multiset : ∀ (m : Multiset F) (r : Polynomial F),
      polyNorm (m.map fun a => Polynomial.X - Polynomial.C a).prod r =
        (m.map fun a => r.eval a).prod := by
    intro m r
    induction m using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero]
      have h1 : (1 : Polynomial F) = Polynomial.C 1 := by simp
      rw [h1, polyNorm_C_left one_ne_zero]
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        polyNorm_mul_left (Polynomial.X_sub_C_ne_zero a) (hprod_ne s), polyNorm_X_sub_C, ih]
  have heval_multiset : ∀ (m : Multiset F) (x : F),
      ((m.map fun a => Polynomial.X - Polynomial.C a).prod).eval x =
        (m.map fun a => x - a).prod := by
    intro m x
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ih]
  have hPQ : polyNorm p q = q.leadingCoeff ^ mp.card *
      (mp.map fun a => (mq.map fun b => a - b).prod).prod := by
    conv_lhs => rw [hmp]
    rw [polyNorm_mul_left (Polynomial.C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp))
      (hprod_ne mp), polyNorm_C_left (Polynomial.leadingCoeff_ne_zero.mpr hp), one_mul,
      hpolyNorm_multiset]
    have hstep : ∀ m : Multiset F,
        (m.map fun a => q.eval a).prod =
          q.leadingCoeff ^ m.card * (m.map fun a => (mq.map fun b => a - b).prod).prod := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
          Multiset.card_cons, pow_succ, ih]
        have hqa : q.eval a = q.leadingCoeff * (mq.map fun b => a - b).prod := by
          conv_lhs => rw [hmq]
          rw [Polynomial.eval_mul, Polynomial.eval_C, heval_multiset]
        rw [hqa]; ring
    exact hstep mp
  have hQP : polyNorm q p = p.leadingCoeff ^ mq.card *
      (mq.map fun b => (mp.map fun a => b - a).prod).prod := by
    conv_lhs => rw [hmq]
    rw [polyNorm_mul_left (Polynomial.C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq))
      (hprod_ne mq), polyNorm_C_left (Polynomial.leadingCoeff_ne_zero.mpr hq), one_mul,
      hpolyNorm_multiset]
    have hstep : ∀ m : Multiset F,
        (m.map fun b => p.eval b).prod =
          p.leadingCoeff ^ m.card * (m.map fun b => (mp.map fun a => b - a).prod).prod := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons b s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
          Multiset.card_cons, pow_succ, ih]
        have hpb : p.eval b = p.leadingCoeff * (mp.map fun a => b - a).prod := by
          conv_lhs => rw [hmp]
          rw [Polynomial.eval_mul, Polynomial.eval_C, heval_multiset]
        rw [hpb]; ring
    exact hstep mq
  have hswap : ∀ (m1 m2 : Multiset F),
      (m1.map fun a => (m2.map fun b => a - b).prod).prod =
        (-1 : F) ^ (m1.card * m2.card) * (m2.map fun b => (m1.map fun a => b - a).prod).prod := by
    intro m1
    induction m1 using Multiset.induction_on with
    | empty =>
      intro m2
      simp
    | cons a s ih =>
      intro m2
      rw [Multiset.map_cons, Multiset.prod_cons, ih m2, Multiset.card_cons]
      have hrow : (m2.map fun b => (b - a) * (s.map fun x => b - x).prod).prod =
          (m2.map fun b => b - a).prod *
            (m2.map fun b => (s.map fun x => b - x).prod).prod := by
        induction m2 using Multiset.induction_on with
        | empty => simp
        | cons b t iht =>
          simp only [Multiset.map_cons, Multiset.prod_cons]
          rw [iht]; ring
      have hneg : ∀ m : Multiset F,
          (m.map fun b => a - b).prod = (-1 : F) ^ m.card * (m.map fun b => b - a).prod := by
        intro m
        induction m using Multiset.induction_on with
        | empty => simp
        | cons b t iht =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
            Multiset.card_cons, pow_succ, iht]
          ring
      have hmap_cons : (m2.map fun b => ((a ::ₘ s).map fun x => b - x).prod).prod =
          (m2.map fun b => (b - a) * (s.map fun x => b - x).prod).prod := by
        congr 1
        exact Multiset.map_congr rfl fun b _ => by rw [Multiset.map_cons, Multiset.prod_cons]
      rw [hmap_cons, hrow, hneg m2, show (s.card + 1) * m2.card = m2.card + s.card * m2.card by ring,
        pow_add]
      ring
  rw [hPQ, hQP, hswap mp mq, hmp_card, hmq_card]
  ring

/-- **Resultant reciprocity** over an arbitrary field `F`: for nonzero `p, q : Polynomial F`,
`p.leadingCoeff ^ q.natDegree * polyNorm p q = (-1)^(deg p * deg q) * q.leadingCoeff ^ p.natDegree * polyNorm q p`. -/
theorem polyNorm_reciprocity {F : Type*} [Field F] {p q : Polynomial F} (hp : p ≠ 0) (hq : q ≠ 0) :
    p.leadingCoeff ^ q.natDegree * polyNorm p q =
      (-1 : F) ^ (p.natDegree * q.natDegree) * q.leadingCoeff ^ p.natDegree * polyNorm q p := by
  let L := (p * q).SplittingField
  let φ : F →+* L := algebraMap F L
  apply φ.injective
  have hsp : ((p * q).map φ).Splits := Polynomial.SplittingField.splits (p * q)
  rw [Polynomial.map_mul] at hsp
  have hp_ne : p.map φ ≠ 0 := by
    intro h0; exact hp (Polynomial.map_injective φ φ.injective (by rw [h0, Polynomial.map_zero]))
  have hq_ne : q.map φ ≠ 0 := by
    intro h0; exact hq (Polynomial.map_injective φ φ.injective (by rw [h0, Polynomial.map_zero]))
  have hps : (p.map φ).Splits := hsp.of_dvd (mul_ne_zero hp_ne hq_ne) ⟨q.map φ, rfl⟩
  have hqs : (q.map φ).Splits := hsp.of_dvd (mul_ne_zero hp_ne hq_ne) ⟨p.map φ, mul_comm _ _⟩
  have hrec := polyNorm_reciprocity_splits hp_ne hq_ne hps hqs
  simp only [Polynomial.leadingCoeff_map_of_injective φ.injective,
    Polynomial.natDegree_map_eq_of_injective φ.injective] at hrec
  simp only [map_mul, map_pow, map_neg, map_one, polyNorm_map φ hp q, polyNorm_map φ hq p]
  exact hrec

/-! ## 3. Places, Orders, Residues, and Tame Symbols on `RatFunc F` -/

/-- Places of `ℙ¹_F`: finite places (`HeightOneSpectrum (Polynomial F)`) and the point at infinity. -/
abbrev PlaceRF (F : Type*) [Field F] :=
  IsDedekindDomain.HeightOneSpectrum (Polynomial F) ⊕ Unit

/-- Finite place of `RatFunc F`. -/
abbrev PlaceRF.fin {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) : PlaceRF F :=
  Sum.inl p

/-- Infinite place of `RatFunc F` (`Y = ∞`). -/
abbrev PlaceRF.inf (F : Type*) [Field F] : PlaceRF F :=
  Sum.inr ()

/-- Monic irreducible generator of a height-one prime ideal of `Polynomial F`. -/
noncomputable def specGen {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) : Polynomial F :=
  monicNorm (Submodule.IsPrincipal.generator p.asIdeal)

theorem specGen_ne_zero {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) : specGen p ≠ 0 := by
  have hg : Submodule.IsPrincipal.generator p.asIdeal ≠ 0 := by
    intro h
    apply p.ne_bot
    rw [← Submodule.IsPrincipal.span_singleton_generator p.asIdeal, h, Ideal.submodule_span_eq,
      Ideal.span_singleton_zero]
  exact (monicNorm_monic hg).ne_zero

theorem specGen_monic {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) : (specGen p).Monic := by
  have hg : Submodule.IsPrincipal.generator p.asIdeal ≠ 0 := by
    intro h
    apply p.ne_bot
    rw [← Submodule.IsPrincipal.span_singleton_generator p.asIdeal, h, Ideal.submodule_span_eq,
      Ideal.span_singleton_zero]
  exact monicNorm_monic hg

theorem asIdeal_eq_span_specGen {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :
    p.asIdeal = Ideal.span ({specGen p} : Set (Polynomial F)) := by
  have hg : Submodule.IsPrincipal.generator p.asIdeal ≠ 0 := by
    intro h
    apply p.ne_bot
    rw [← Submodule.IsPrincipal.span_singleton_generator p.asIdeal, h, Ideal.submodule_span_eq,
      Ideal.span_singleton_zero]
  rw [specGen, ideal_span_monicNorm hg, ← Ideal.submodule_span_eq,
    Submodule.IsPrincipal.span_singleton_generator]

theorem specGen_irreducible {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) : Irreducible (specGen p) := by
  have hprime : Prime (specGen p) := by
    rw [← Ideal.span_singleton_prime (specGen_ne_zero p), ← asIdeal_eq_span_specGen]
    exact p.isPrime
  exact hprime.irreducible

theorem specGen_eq_of_associated {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) {g : Polynomial F}
    (hg_mon : g.Monic) (hspan : p.asIdeal = Ideal.span ({g} : Set (Polynomial F))) :
    specGen p = g := by
  have heq : Ideal.span ({specGen p} : Set (Polynomial F)) = Ideal.span ({g} : Set (Polynomial F)) := by
    rw [← asIdeal_eq_span_specGen, hspan]
  have hassoc : Associated (specGen p) g := Ideal.span_singleton_eq_span_singleton.mp heq
  exact Polynomial.eq_of_monic_of_associated (specGen_monic p) hg_mon hassoc

/-- Degree of a place of `RatFunc F`. -/
noncomputable def placeDegRF {F : Type*} [Field F] : PlaceRF F → ℕ
  | Sum.inl p => (specGen p).natDegree
  | Sum.inr () => 1

theorem placeDegRF_fin_eq_finrank {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :
    placeDegRF (PlaceRF.fin p) = Module.finrank F (Polynomial F ⧸ p.asIdeal) := by
  rw [placeDegRF, asIdeal_eq_span_specGen p]
  have := polyQuot_finiteDimensional (specGen_ne_zero p)
  rw [Module.finrank_eq_card_basis (polyQuotBasis (specGen p) (specGen_ne_zero p)), Fintype.card_fin]

/-- Discrete valuation (order) at a place of `RatFunc F`. -/
noncomputable def ordRF {F : Type*} [Field F] (v : PlaceRF F) (r : (RatFunc F)ˣ) : ℤ :=
  match v with
  | Sum.inl p => -WithZero.log (p.valuation (RatFunc F) r.val)
  | Sum.inr () => (ratFuncToLaurent F r.val).order

theorem ordRF_one {F : Type*} [Field F] (v : PlaceRF F) : ordRF v 1 = 0 := by
  cases v with
  | inl p => simp [ordRF]
  | inr u => cases u; simp [ordRF]

theorem ordRF_mul {F : Type*} [Field F] (v : PlaceRF F) (r1 r2 : (RatFunc F)ˣ) :
    ordRF v (r1 * r2) = ordRF v r1 + ordRF v r2 := by
  cases v with
  | inl p =>
    simp only [ordRF, Units.val_mul, map_mul]
    rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr r1.ne_zero)
      ((Valuation.ne_zero_iff _).mpr r2.ne_zero)]
    ring
  | inr u =>
    cases u
    simp only [ordRF, Units.val_mul, map_mul]
    have h1 : ratFuncToLaurent F r1.val ≠ 0 :=
      fun h => r1.ne_zero ((ratFuncToLaurent F).injective (by rwa [map_zero]))
    have h2 : ratFuncToLaurent F r2.val ≠ 0 :=
      fun h => r2.ne_zero ((ratFuncToLaurent F).injective (by rwa [map_zero]))
    exact HahnSeries.order_mul h1 h2

theorem ordRF_inv {F : Type*} [Field F] (v : PlaceRF F) (r : (RatFunc F)ˣ) :
    ordRF v r⁻¹ = -ordRF v r := by
  have h := ordRF_mul v r r⁻¹
  rw [mul_inv_cancel, ordRF_one] at h
  omega

theorem ordRF_pow {F : Type*} [Field F] (v : PlaceRF F) (r : (RatFunc F)ˣ) (n : ℕ) :
    ordRF v (r ^ n) = (n : ℤ) * ordRF v r := by
  induction n with
  | zero => simp [ordRF_one]
  | succ k ih => rw [pow_succ, ordRF_mul, ih]; push_cast; ring

theorem ordRF_zpow {F : Type*} [Field F] (v : PlaceRF F) (r : (RatFunc F)ˣ) (n : ℤ) :
    ordRF v (r ^ n) = n * ordRF v r := by
  cases n with
  | ofNat k => simp [ordRF_pow]
  | negSucc k => rw [zpow_negSucc, ordRF_inv, ordRF_pow, Int.negSucc_eq]; push_cast; ring

theorem ordRF_fin_algebraMap {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F))
    {q : Polynomial F} (hq : q ≠ 0) :
    ordRF (PlaceRF.fin p) (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) q)
      (fun h => hq (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))) =
      (multiplicity p.asIdeal (Ideal.span ({q} : Set (Polynomial F))) : ℤ) := by
  simp only [ordRF, Units.val_mk0,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity p hq,
    WithZero.log_exp, neg_neg]

theorem ordRF_inf_algebraMap {F : Type*} [Field F] {q : Polynomial F} (hq : q ≠ 0) :
    ordRF (PlaceRF.inf F) (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) q)
      (fun h => hq (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))) =
      -(q.natDegree : ℤ) := by
  simp only [ordRF, Units.val_mk0, ratFuncToLaurent_algebraMap]
  exact polyToLaurentInfty_order F hq

theorem ordRF_fin_specGen_self {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :
    ordRF (PlaceRF.fin p) (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen p))
      (fun h => specGen_ne_zero p (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))) = 1 := by
  rw [ordRF_fin_algebraMap, ← asIdeal_eq_span_specGen]
  have h1 : multiplicity p.asIdeal p.asIdeal = 1 :=
    multiplicity_self (FiniteMultiplicity.of_prime_left p.prime p.ne_bot)
  rw [h1]; rfl

theorem ordRF_fin_specGen_of_ne {F : Type*} [Field F]
    {p q : IsDedekindDomain.HeightOneSpectrum (Polynomial F)} (hne : p ≠ q) :
    ordRF (PlaceRF.fin p) (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen q))
      (fun h => specGen_ne_zero q (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))) = 0 := by
  rw [ordRF_fin_algebraMap, ← asIdeal_eq_span_specGen]
  have hndvd : ¬ p.asIdeal ∣ q.asIdeal := by
    rw [Ideal.dvd_iff_le]
    intro hle
    have hmax : q.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime q.ne_bot q.isPrime
    exact hne (IsDedekindDomain.HeightOneSpectrum.ext (hmax.eq_of_le p.isPrime.ne_top hle).symm)
  rw [multiplicity_eq_zero_of_not_dvd hndvd]; rfl

theorem ordRF_const {F : Type*} [Field F] (v : PlaceRF F) {c : F} (hc : c ≠ 0) :
    ordRF v (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c))
      (fun h => Polynomial.C_ne_zero.mpr hc
        (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))) = 0 := by
  cases v with
  | inl p =>
    rw [ordRF_fin_algebraMap]
    have htop : Ideal.span ({Polynomial.C c} : Set (Polynomial F)) = ⊤ :=
      Ideal.span_singleton_eq_top.mpr (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
    rw [htop]
    have hndvd : ¬ p.asIdeal ∣ (⊤ : Ideal (Polynomial F)) := by
      rw [Ideal.dvd_iff_le]; intro h; exact p.isPrime.ne_top (top_le_iff.mp h)
    rw [multiplicity_eq_zero_of_not_dvd hndvd]; rfl
  | inr u =>
    cases u
    rw [ordRF_inf_algebraMap, Polynomial.natDegree_C]; rfl

theorem ordRF_fin_eq_zero_iff_notMem {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) {q : Polynomial F} (hq : q ≠ 0) :
    ordRF (PlaceRF.fin p) (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) q)
      (fun h => hq (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))) = 0 ↔
      q ∉ p.asIdeal := by
  rw [ordRF_fin_algebraMap, Nat.cast_eq_zero]
  have hfin : FiniteMultiplicity p.asIdeal (Ideal.span ({q} : Set (Polynomial F))) :=
    FiniteMultiplicity.of_prime_left p.prime (mt Ideal.span_singleton_eq_bot.mp hq)
  constructor
  · intro h0 hmem
    have hdvd : p.asIdeal ∣ Ideal.span ({q} : Set (Polynomial F)) := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hmem
    have hge : 1 ≤ multiplicity p.asIdeal (Ideal.span ({q} : Set (Polynomial F))) :=
      (hfin.pow_dvd_iff_le_multiplicity).mp (by simpa using hdvd)
    omega
  · intro hnot
    exact multiplicity_eq_zero_of_not_dvd (by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hnot)

theorem ordRF_fin_nonneg_of_algebraMap {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) {q : Polynomial F} (hq : q ≠ 0) :
    0 ≤ ordRF (PlaceRF.fin p) (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) q)
      (fun h => hq (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))) := by
  rw [ordRF_fin_algebraMap]; exact Nat.cast_nonneg _

theorem ordRF_fin_nonneg_iff_denom_notMem {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) (r : (RatFunc F)ˣ) :
    0 ≤ ordRF (PlaceRF.fin p) r ↔ r.val.denom ∉ p.asIdeal := by
  have hnum_ne : r.val.num ≠ 0 := RatFunc.num_ne_zero r.ne_zero
  have hden_ne : r.val.denom ≠ 0 := RatFunc.denom_ne_zero r.val
  let un : (RatFunc F)ˣ := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) r.val.num)
    (fun h => hnum_ne (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))
  let ud : (RatFunc F)ˣ := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) r.val.denom)
    (fun h => hden_ne (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))
  have hr_eq : r = un * ud⁻¹ := by
    ext
    change r.val = algebraMap (Polynomial F) (RatFunc F) r.val.num *
      (algebraMap (Polynomial F) (RatFunc F) r.val.denom)⁻¹
    rw [← div_eq_mul_inv]
    exact (RatFunc.num_div_denom r.val).symm
  have hord : ordRF (PlaceRF.fin p) r = ordRF (PlaceRF.fin p) un - ordRF (PlaceRF.fin p) ud := by
    rw [hr_eq, ordRF_mul, ordRF_inv, sub_eq_add_neg]
  have hn_nn : 0 ≤ ordRF (PlaceRF.fin p) un := ordRF_fin_nonneg_of_algebraMap p hnum_ne
  have hd_nn : 0 ≤ ordRF (PlaceRF.fin p) ud := ordRF_fin_nonneg_of_algebraMap p hden_ne
  constructor
  · intro hnn hmem
    have hd_pos : 0 < ordRF (PlaceRF.fin p) ud := by
      have hne0 : ordRF (PlaceRF.fin p) ud ≠ 0 :=
        mt (ordRF_fin_eq_zero_iff_notMem p hden_ne).mp (not_not.mpr hmem)
      omega
    have hn_pos : 0 < ordRF (PlaceRF.fin p) un := by omega
    have hn_mem : r.val.num ∈ p.asIdeal := by
      by_contra hnot
      have h0 := (ordRF_fin_eq_zero_iff_notMem p hnum_ne).mpr hnot
      change ordRF (PlaceRF.fin p) un = 0 at h0
      omega
    rcases RatFunc.isCoprime_num_denom r.val with ⟨a, b, hab⟩
    have h1 : (1 : Polynomial F) ∈ p.asIdeal := by
      rw [← hab]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hn_mem) (Ideal.mul_mem_left _ b hmem)
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  · intro hnot
    have hd0 : ordRF (PlaceRF.fin p) ud = 0 := (ordRF_fin_eq_zero_iff_notMem p hden_ne).mpr hnot
    omega

theorem ordRF_fin_eq_zero_iff_num_denom_notMem {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) (r : (RatFunc F)ˣ) :
    ordRF (PlaceRF.fin p) r = 0 ↔ r.val.num ∉ p.asIdeal ∧ r.val.denom ∉ p.asIdeal := by
  have hnum_ne : r.val.num ≠ 0 := RatFunc.num_ne_zero r.ne_zero
  have hden_ne : r.val.denom ≠ 0 := RatFunc.denom_ne_zero r.val
  let un : (RatFunc F)ˣ := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) r.val.num)
    (fun h => hnum_ne (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))
  let ud : (RatFunc F)ˣ := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) r.val.denom)
    (fun h => hden_ne (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))
  have hr_eq : r = un * ud⁻¹ := by
    ext
    change r.val = algebraMap (Polynomial F) (RatFunc F) r.val.num *
      (algebraMap (Polynomial F) (RatFunc F) r.val.denom)⁻¹
    rw [← div_eq_mul_inv]
    exact (RatFunc.num_div_denom r.val).symm
  have hord : ordRF (PlaceRF.fin p) r = ordRF (PlaceRF.fin p) un - ordRF (PlaceRF.fin p) ud := by
    rw [hr_eq, ordRF_mul, ordRF_inv, sub_eq_add_neg]
  constructor
  · intro h0
    have hd : r.val.denom ∉ p.asIdeal :=
      (ordRF_fin_nonneg_iff_denom_notMem p r).mp (by omega)
    have hd0 : ordRF (PlaceRF.fin p) ud = 0 := (ordRF_fin_eq_zero_iff_notMem p hden_ne).mpr hd
    have hn0 : ordRF (PlaceRF.fin p) un = 0 := by omega
    exact ⟨(ordRF_fin_eq_zero_iff_notMem p hnum_ne).mp hn0, hd⟩
  · rintro ⟨hn, hd⟩
    rw [hord, (ordRF_fin_eq_zero_iff_notMem p hnum_ne).mpr hn,
      (ordRF_fin_eq_zero_iff_notMem p hden_ne).mpr hd, sub_self]

/-- Residue field instance for `Polynomial F ⧸ p.asIdeal`. -/
noncomputable instance polyQuotField {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :
    Field (Polynomial F ⧸ p.asIdeal) :=
  letI : p.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime p.ne_bot p.isPrime
  Ideal.Quotient.field p.asIdeal

/-- Residue of `r : RatFunc F` at a finite place `p` of `Polynomial F`. -/
noncomputable def resAtRF {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) (r : RatFunc F) :
    Polynomial F ⧸ p.asIdeal :=
  Ideal.Quotient.mk p.asIdeal r.num * (Ideal.Quotient.mk p.asIdeal r.denom)⁻¹

theorem resAtRF_eq_of_mul {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F))
    {r : RatFunc F} {n d : Polynomial F} (hd : d ∉ p.asIdeal)
    (heq : algebraMap (Polynomial F) (RatFunc F) d * r = algebraMap (Polynomial F) (RatFunc F) n) :
    resAtRF p r = Ideal.Quotient.mk p.asIdeal n * (Ideal.Quotient.mk p.asIdeal d)⁻¹ := by
  have hd_ne : d ≠ 0 := fun h => hd (h ▸ p.asIdeal.zero_mem)
  have hden_ne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hpoly : d * r.num = r.denom * n := by
    apply IsFractionRing.injective (Polynomial F) (RatFunc F)
    rw [map_mul, map_mul]
    have hnd : algebraMap (Polynomial F) (RatFunc F) r.denom * r =
        algebraMap (Polynomial F) (RatFunc F) r.num := by
      have hden_rf : algebraMap (Polynomial F) (RatFunc F) r.denom ≠ 0 :=
        fun h => hden_ne (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))
      calc algebraMap (Polynomial F) (RatFunc F) r.denom * r
          = algebraMap (Polynomial F) (RatFunc F) r.denom *
              (algebraMap (Polynomial F) (RatFunc F) r.num /
                algebraMap (Polynomial F) (RatFunc F) r.denom) := by
            rw [RatFunc.num_div_denom]
        _ = algebraMap (Polynomial F) (RatFunc F) r.num := mul_div_cancel₀ _ hden_rf
    calc algebraMap (Polynomial F) (RatFunc F) d * algebraMap (Polynomial F) (RatFunc F) r.num
        = algebraMap (Polynomial F) (RatFunc F) d * (algebraMap (Polynomial F) (RatFunc F) r.denom * r) := by
          rw [hnd]
      _ = algebraMap (Polynomial F) (RatFunc F) r.denom * (algebraMap (Polynomial F) (RatFunc F) d * r) := by
          ring
      _ = algebraMap (Polynomial F) (RatFunc F) r.denom * algebraMap (Polynomial F) (RatFunc F) n := by
          rw [heq]
  have hden_notMem : r.denom ∉ p.asIdeal := by
    by_cases hr0 : r = 0
    · subst hr0; simp only [RatFunc.denom_zero]
      exact fun h1 => p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    · change (Units.mk0 r hr0).val.denom ∉ p.asIdeal
      rw [← ordRF_fin_nonneg_iff_denom_notMem p (Units.mk0 r hr0)]
      have hdn : n ≠ 0 := by
        intro hn0
        rw [hn0, map_zero] at heq
        rcases mul_eq_zero.mp heq with hd0 | hr0'
        · exact hd_ne (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))
        · exact hr0 hr0'
      let ud := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) d)
        (fun h => hd_ne (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))
      let un := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) n)
        (fun h => hdn (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))
      have hu : ud * Units.mk0 r hr0 = un := by ext; exact heq
      have ho := congrArg (ordRF (PlaceRF.fin p)) hu
      rw [ordRF_mul, (ordRF_fin_eq_zero_iff_notMem p hd_ne).mpr hd, zero_add] at ho
      rw [ho]
      exact ordRF_fin_nonneg_of_algebraMap p hdn
  have hmk_d : Ideal.Quotient.mk p.asIdeal d ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp hd
  have hmk_den : Ideal.Quotient.mk p.asIdeal r.denom ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp hden_notMem
  have hmk := congrArg (Ideal.Quotient.mk p.asIdeal) hpoly
  rw [map_mul, map_mul] at hmk
  unfold resAtRF
  rw [mul_inv_eq_iff_eq_mul₀ hmk_den]
  calc Ideal.Quotient.mk p.asIdeal r.num
      = (Ideal.Quotient.mk p.asIdeal d)⁻¹ * (Ideal.Quotient.mk p.asIdeal d * Ideal.Quotient.mk p.asIdeal r.num) := by
        rw [inv_mul_cancel_left₀ hmk_d]
    _ = (Ideal.Quotient.mk p.asIdeal d)⁻¹ * (Ideal.Quotient.mk p.asIdeal r.denom * Ideal.Quotient.mk p.asIdeal n) := by
        rw [hmk]
    _ = Ideal.Quotient.mk p.asIdeal n * (Ideal.Quotient.mk p.asIdeal d)⁻¹ * Ideal.Quotient.mk p.asIdeal r.denom := by
        ring

theorem resAtRF_algebraMap {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) (q : Polynomial F) :
    resAtRF p (algebraMap (Polynomial F) (RatFunc F) q) = Ideal.Quotient.mk p.asIdeal q := by
  have h1 : (1 : Polynomial F) ∉ p.asIdeal := fun h => p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  rw [resAtRF_eq_of_mul p (n := q) (d := 1) h1 (by simp), map_one, inv_one, mul_one]

theorem resAtRF_one {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) : resAtRF p 1 = 1 := by
  rw [← map_one (algebraMap (Polynomial F) (RatFunc F)), resAtRF_algebraMap, map_one]

theorem resAtRF_mul {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F))
    {r1 r2 : (RatFunc F)ˣ}
    (h1 : 0 ≤ ordRF (PlaceRF.fin p) r1) (h2 : 0 ≤ ordRF (PlaceRF.fin p) r2) :
    resAtRF p (r1.val * r2.val) = resAtRF p r1.val * resAtRF p r2.val := by
  have hd1 : r1.val.denom ∉ p.asIdeal := (ordRF_fin_nonneg_iff_denom_notMem p r1).mp h1
  have hd2 : r2.val.denom ∉ p.asIdeal := (ordRF_fin_nonneg_iff_denom_notMem p r2).mp h2
  have hd12 : r1.val.denom * r2.val.denom ∉ p.asIdeal := fun h =>
    (p.isPrime.mem_or_mem h).elim hd1 hd2
  have hnd1 : algebraMap (Polynomial F) (RatFunc F) r1.val.denom * r1.val =
      algebraMap (Polynomial F) (RatFunc F) r1.val.num := by
    have hden_rf : algebraMap (Polynomial F) (RatFunc F) r1.val.denom ≠ 0 :=
      fun h => RatFunc.denom_ne_zero r1.val
        (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))
    calc algebraMap (Polynomial F) (RatFunc F) r1.val.denom * r1.val
        = algebraMap (Polynomial F) (RatFunc F) r1.val.denom *
            (algebraMap (Polynomial F) (RatFunc F) r1.val.num /
              algebraMap (Polynomial F) (RatFunc F) r1.val.denom) := by
          rw [RatFunc.num_div_denom]
      _ = algebraMap (Polynomial F) (RatFunc F) r1.val.num := mul_div_cancel₀ _ hden_rf
  have hnd2 : algebraMap (Polynomial F) (RatFunc F) r2.val.denom * r2.val =
      algebraMap (Polynomial F) (RatFunc F) r2.val.num := by
    have hden_rf : algebraMap (Polynomial F) (RatFunc F) r2.val.denom ≠ 0 :=
      fun h => RatFunc.denom_ne_zero r2.val
        (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))
    calc algebraMap (Polynomial F) (RatFunc F) r2.val.denom * r2.val
        = algebraMap (Polynomial F) (RatFunc F) r2.val.denom *
            (algebraMap (Polynomial F) (RatFunc F) r2.val.num /
              algebraMap (Polynomial F) (RatFunc F) r2.val.denom) := by
          rw [RatFunc.num_div_denom]
      _ = algebraMap (Polynomial F) (RatFunc F) r2.val.num := mul_div_cancel₀ _ hden_rf
  have hmul : algebraMap (Polynomial F) (RatFunc F) (r1.val.denom * r2.val.denom) * (r1.val * r2.val) =
      algebraMap (Polynomial F) (RatFunc F) (r1.val.num * r2.val.num) := by
    rw [map_mul, map_mul]
    calc algebraMap (Polynomial F) (RatFunc F) r1.val.denom *
          algebraMap (Polynomial F) (RatFunc F) r2.val.denom * (r1.val * r2.val)
        = (algebraMap (Polynomial F) (RatFunc F) r1.val.denom * r1.val) *
          (algebraMap (Polynomial F) (RatFunc F) r2.val.denom * r2.val) := by ring
      _ = algebraMap (Polynomial F) (RatFunc F) r1.val.num *
          algebraMap (Polynomial F) (RatFunc F) r2.val.num := by rw [hnd1, hnd2]
  rw [resAtRF_eq_of_mul p hd12 hmul, map_mul, map_mul, mul_inv]
  unfold resAtRF; ring

theorem resAtRF_inv {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F))
    {r : (RatFunc F)ˣ} (h0 : ordRF (PlaceRF.fin p) r = 0) :
    resAtRF p r⁻¹.val = (resAtRF p r.val)⁻¹ := by
  have h0inv : ordRF (PlaceRF.fin p) r⁻¹ = 0 := by rw [ordRF_inv, h0, neg_zero]
  have hprod : resAtRF p r.val * resAtRF p r⁻¹.val = 1 := by
    rw [← resAtRF_mul p (le_of_eq h0.symm) (le_of_eq h0inv.symm), Units.mul_inv, resAtRF_one]
  exact inv_eq_of_mul_eq_one_right hprod |>.symm

/-- Norm of the residue of `r : RatFunc F` at a place `v : PlaceRF F`. -/
noncomputable def normResRF {F : Type*} [Field F] (v : PlaceRF F) (r : RatFunc F) : F :=
  match v with
  | Sum.inl p => Algebra.norm F (resAtRF p r)
  | Sum.inr () => (ratFuncToLaurent F r).coeff 0

theorem normResRF_one {F : Type*} [Field F] (v : PlaceRF F) : normResRF v 1 = 1 := by
  cases v with
  | inl p => simp [normResRF, resAtRF_one]
  | inr u => cases u; simp [normResRF]

/-- Helper: `coeff 0` of a product of two Laurent series of order `≥ 0` is the product of their
`coeff 0`. -/
theorem laurent_coeff_zero_mul {F : Type*} [Field F] {s1 s2 : LaurentSeries F}
    (h1 : ∀ k < 0, s1.coeff k = 0) (h2 : ∀ k < 0, s2.coeff k = 0) :
    (s1 * s2).coeff 0 = s1.coeff 0 * s2.coeff 0 := by
  rw [HahnSeries.coeff_mul]
  have hsub : ∀ p ∈ Finset.antidiagonal s1.isPWO_support s2.isPWO_support (0 : ℤ),
      p ≠ ((0 : ℤ), (0 : ℤ)) → s1.coeff p.1 * s2.coeff p.2 = 0 := by
    rintro ⟨a, b⟩ hp hne
    have hab : a + b = 0 := (Finset.mem_antidiagonal.mp hp).2.2
    have hneg : a < 0 ∨ b < 0 := by
      by_contra hnot
      push Not at hnot
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      exact hne (Prod.ext ha hb)
    rcases hneg with ha | hb
    · rw [h1 a ha, zero_mul]
    · rw [h2 b hb, mul_zero]
  by_cases h00 : ((0 : ℤ), (0 : ℤ)) ∈ Finset.antidiagonal s1.isPWO_support s2.isPWO_support (0 : ℤ)
  · rw [Finset.sum_eq_single ((0 : ℤ), (0 : ℤ))
      (fun p hp hne => hsub p hp hne) (fun h => absurd h00 h)]
  · rw [Finset.sum_eq_zero (fun p hp => hsub p hp (fun heq => h00 (heq ▸ hp)))]
    rw [Finset.mem_antidiagonal] at h00
    by_cases hs1 : s1.coeff 0 = 0
    · rw [hs1, zero_mul]
    · by_cases hs2 : s2.coeff 0 = 0
      · rw [hs2, mul_zero]
      · exfalso; exact h00 ⟨hs1, hs2, add_zero 0⟩

theorem laurent_coeff_lt_zero_of_order_nonneg {F : Type*} [Field F] {s : LaurentSeries F}
    (hs : s ≠ 0) (hord : 0 ≤ s.order) : ∀ k < 0, s.coeff k = 0 := by
  intro k hk
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop (by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hs]
    exact WithTop.coe_lt_coe.mpr (lt_of_lt_of_le hk hord))

theorem normResRF_mul {F : Type*} [Field F] (v : PlaceRF F) {r1 r2 : (RatFunc F)ˣ}
    (h1 : 0 ≤ ordRF v r1) (h2 : 0 ≤ ordRF v r2) :
    normResRF v (r1.val * r2.val) = normResRF v r1.val * normResRF v r2.val := by
  cases v with
  | inl p =>
    simp only [normResRF]
    rw [resAtRF_mul p h1 h2, map_mul]
  | inr u =>
    cases u
    simp only [normResRF, map_mul]
    have hs1 : ratFuncToLaurent F r1.val ≠ 0 :=
      fun h => r1.ne_zero ((ratFuncToLaurent F).injective (by rwa [map_zero]))
    have hs2 : ratFuncToLaurent F r2.val ≠ 0 :=
      fun h => r2.ne_zero ((ratFuncToLaurent F).injective (by rwa [map_zero]))
    exact laurent_coeff_zero_mul
      (laurent_coeff_lt_zero_of_order_nonneg hs1 h1)
      (laurent_coeff_lt_zero_of_order_nonneg hs2 h2)

theorem normResRF_inv {F : Type*} [Field F] (v : PlaceRF F) {r : (RatFunc F)ˣ}
    (h0 : ordRF v r = 0) :
    normResRF v r⁻¹.val = (normResRF v r.val)⁻¹ := by
  have h0inv : ordRF v r⁻¹ = 0 := by rw [ordRF_inv, h0, neg_zero]
  have hprod : normResRF v r.val * normResRF v r⁻¹.val = 1 := by
    rw [← normResRF_mul v (le_of_eq h0.symm) (le_of_eq h0inv.symm), Units.mul_inv, normResRF_one]
  exact (inv_eq_of_mul_eq_one_right hprod).symm

theorem normResRF_zpow {F : Type*} [Field F] (v : PlaceRF F) {r : (RatFunc F)ˣ}
    (h0 : ordRF v r = 0) (n : ℤ) :
    normResRF v (r ^ n).val = (normResRF v r.val) ^ n := by
  have hpow : ∀ k : ℕ, normResRF v (r ^ k).val = (normResRF v r.val) ^ k := by
    intro k
    induction k with
    | zero => simp [normResRF_one]
    | succ m ih =>
      have hm0 : 0 ≤ ordRF v (r ^ m) := by rw [ordRF_pow, h0, mul_zero]
      rw [pow_succ, Units.val_mul, normResRF_mul v hm0 (le_of_eq h0.symm), ih, pow_succ]
  cases n with
  | ofNat k =>
    change normResRF v (r ^ (k : ℤ)).val = (normResRF v r.val) ^ (k : ℤ)
    rw [zpow_natCast, zpow_natCast]; exact hpow k
  | negSucc k =>
    rw [zpow_negSucc, normResRF_inv v (by rw [ordRF_pow, h0, mul_zero]), hpow (k + 1), zpow_negSucc]

theorem normResRF_fin_algebraMap {F : Type*} [Field F]
    (p : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) (q : Polynomial F) :
    normResRF (PlaceRF.fin p) (algebraMap (Polynomial F) (RatFunc F) q) = polyNorm (specGen p) q := by
  simp only [normResRF, resAtRF_algebraMap, polyNorm]
  let e : (Polynomial F ⧸ p.asIdeal) ≃ₐ[F] (Polynomial F ⧸ Ideal.span ({specGen p} : Set (Polynomial F))) :=
    Ideal.quotientEquivAlgOfEq F (asIdeal_eq_span_specGen p)
  rw [← norm_algEquiv e]
  rfl

/-- Leading-coefficient formula at `∞` for a ratio of polynomials of equal degree. -/
theorem normResRF_inf_zpow_poly {F : Type*} [Field F]
    {p q : Polynomial F} (hp : p ≠ 0) (hq : q ≠ 0) :
    normResRF (PlaceRF.inf F)
      ((Units.mk0 (algebraMap (Polynomial F) (RatFunc F) p)
        (fun h => hp (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))) ^
          (-(q.natDegree : ℤ)) *
       (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) q)
        (fun h => hq (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))) ^
          (p.natDegree : ℤ)).val =
      q.leadingCoeff ^ p.natDegree * (p.leadingCoeff ^ q.natDegree)⁻¹ := by
  let up := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) p)
    (fun h => hp (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))
  let uq := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) q)
    (fun h => hq (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))
  let lp := polyToLaurentInfty F p
  let lq := polyToLaurentInfty F q
  have hlp : lp ≠ 0 := fun h => hp (polyToLaurentInfty_injective F (by rwa [map_zero]))
  have hlq : lq ≠ 0 := fun h => hq (polyToLaurentInfty_injective F (by rwa [map_zero]))
  have h_coeff : ∀ (r : Polynomial F) (hr : r ≠ 0),
      (HahnSeries.single (r.natDegree : ℤ) (1 : F) * polyToLaurentInfty F r).coeff 0 = r.leadingCoeff := by
    intro r _
    rw [HahnSeries.coeff_single_mul, one_mul, zero_sub, polyToLaurentInfty_coeff]
    have hle : -(r.natDegree : ℤ) ≤ 0 := by omega
    simp [hle]
  have h_nn : ∀ (r : Polynomial F) (hr : r ≠ 0),
      ∀ k < 0, (HahnSeries.single (r.natDegree : ℤ) (1 : F) * polyToLaurentInfty F r).coeff k = 0 := by
    intro r _ k hk
    rw [HahnSeries.coeff_single_mul, one_mul, polyToLaurentInfty_coeff]
    split_ifs with hle
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt; omega
    · rfl
  let sp := HahnSeries.single (p.natDegree : ℤ) (1 : F) * lp
  let sq_ := HahnSeries.single (q.natDegree : ℤ) (1 : F) * lq
  have hsp_nn : ∀ k < 0, sp.coeff k = 0 := h_nn p hp
  have hsq_nn : ∀ k < 0, sq_.coeff k = 0 := h_nn q hq
  have hpow_nn : ∀ (s : LaurentSeries F) (hs : ∀ k < 0, s.coeff k = 0) (n : ℕ),
      (∀ k < 0, (s ^ n).coeff k = 0) ∧ (s ^ n).coeff 0 = (s.coeff 0) ^ n := by
    intro s hs n
    induction n with
    | zero =>
      refine ⟨fun k hk => ?_, by simp⟩
      rw [pow_zero, HahnSeries.coeff_one]; simp [ne_of_lt hk]
    | succ m ih =>
      refine ⟨fun k hk => ?_, ?_⟩
      · rw [pow_succ, HahnSeries.coeff_mul]
        apply Finset.sum_eq_zero
        rintro ⟨a, b⟩ hab
        have hsum : a + b = k := (Finset.mem_antidiagonal.mp hab).2.2
        have hlt : a < 0 ∨ b < 0 := by omega
        rcases hlt with ha | hb
        · rw [ih.1 a ha, zero_mul]
        · rw [hs b hb, mul_zero]
      · rw [pow_succ, laurent_coeff_zero_mul ih.1 hs, ih.2, pow_succ]
  have hsp_pow := hpow_nn sp hsp_nn q.natDegree
  have hsq_pow := hpow_nn sq_ hsq_nn p.natDegree
  have hsp0 : sp.coeff 0 = p.leadingCoeff := h_coeff p hp
  have hsq0 : sq_.coeff 0 = q.leadingCoeff := h_coeff q hq
  have hsingle_pow : ∀ (a : ℤ) (n : ℕ),
      (HahnSeries.single a (1 : F) : LaurentSeries F) ^ n = HahnSeries.single (n * a) 1 := by
    intro a n
    induction n with
    | zero => simp [HahnSeries.single_zero_one]
    | succ m ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
      congr 1; push_cast; ring
  have hratio_eq : ratFuncToLaurent F (up ^ (-(q.natDegree : ℤ)) * uq ^ (p.natDegree : ℤ)).val *
      sp ^ q.natDegree = sq_ ^ p.natDegree := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      zpow_neg, zpow_natCast, zpow_natCast, map_mul, map_inv₀, map_pow, map_pow]
    have hup_l : ratFuncToLaurent F up.val = lp := ratFuncToLaurent_algebraMap F p
    have huq_l : ratFuncToLaurent F uq.val = lq := ratFuncToLaurent_algebraMap F q
    rw [hup_l, huq_l]
    dsimp only [sp, sq_]
    rw [mul_pow, mul_pow, hsingle_pow, hsingle_pow]
    have hmul_comm_deg : (q.natDegree : ℤ) * (p.natDegree : ℤ) = (p.natDegree : ℤ) * (q.natDegree : ℤ) :=
      mul_comm _ _
    rw [hmul_comm_deg]
    have hlp_pow : lp ^ q.natDegree ≠ 0 := pow_ne_zero _ hlp
    calc (lp ^ q.natDegree)⁻¹ * lq ^ p.natDegree *
          (HahnSeries.single ((p.natDegree : ℤ) * (q.natDegree : ℤ)) 1 * lp ^ q.natDegree)
        = HahnSeries.single ((p.natDegree : ℤ) * (q.natDegree : ℤ)) 1 * lq ^ p.natDegree *
          ((lp ^ q.natDegree)⁻¹ * lp ^ q.natDegree) := by ring
      _ = HahnSeries.single ((p.natDegree : ℤ) * (q.natDegree : ℤ)) 1 * lq ^ p.natDegree := by
          rw [inv_mul_cancel₀ hlp_pow, mul_one]
  have hord0 : 0 ≤ ordRF (PlaceRF.inf F) (up ^ (-(q.natDegree : ℤ)) * uq ^ (p.natDegree : ℤ)) := by
    rw [ordRF_mul, ordRF_zpow, ordRF_zpow, ordRF_inf_algebraMap hp, ordRF_inf_algebraMap hq]
    have : -(q.natDegree : ℤ) * -(p.natDegree : ℤ) + (p.natDegree : ℤ) * -(q.natDegree : ℤ) = 0 := by ring
    omega
  have hr_ne : ratFuncToLaurent F (up ^ (-(q.natDegree : ℤ)) * uq ^ (p.natDegree : ℤ)).val ≠ 0 :=
    fun h => (up ^ (-(q.natDegree : ℤ)) * uq ^ (p.natDegree : ℤ)).ne_zero
      ((ratFuncToLaurent F).injective (by rwa [map_zero]))
  have hcoeff0 := congrArg (fun s : LaurentSeries F => s.coeff 0) hratio_eq
  rw [laurent_coeff_zero_mul (laurent_coeff_lt_zero_of_order_nonneg hr_ne hord0) hsp_pow.1,
    hsp_pow.2, hsq_pow.2, hsp0, hsq0] at hcoeff0
  have hplc_ne : p.leadingCoeff ^ q.natDegree ≠ 0 :=
    pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hp)
  exact eq_mul_inv_iff_mul_eq₀ hplc_ne |>.mpr hcoeff0

/-- The tame symbol at a place `v` of `RatFunc F`. -/
noncomputable def tameSymRF {F : Type*} [Field F] (v : PlaceRF F) (r1 r2 : (RatFunc F)ˣ) : F :=
  ((-1 : F) ^ (ordRF v r1 * ordRF v r2)) ^ placeDegRF v *
    normResRF v (r1 ^ ordRF v r2 * r2 ^ (-ordRF v r1)).val

theorem tameSymRF_eq_one_of_ord_zero {F : Type*} [Field F] (v : PlaceRF F)
    {r1 r2 : (RatFunc F)ˣ} (h1 : ordRF v r1 = 0) (h2 : ordRF v r2 = 0) :
    tameSymRF v r1 r2 = 1 := by
  simp [tameSymRF, h1, h2, normResRF_one]

theorem tameSymRF_mul_left {F : Type*} [Field F] (v : PlaceRF F) (r1 r2 s : (RatFunc F)ˣ) :
    tameSymRF v (r1 * r2) s = tameSymRF v r1 s * tameSymRF v r2 s := by
  simp only [tameSymRF, ordRF_mul]
  have hord1 : 0 ≤ ordRF v (r1 ^ ordRF v s * s ^ (-ordRF v r1)) := by
    rw [ordRF_mul, ordRF_zpow, ordRF_zpow]; linarith
  have hord2 : 0 ≤ ordRF v (r2 ^ ordRF v s * s ^ (-ordRF v r2)) := by
    rw [ordRF_mul, ordRF_zpow, ordRF_zpow]; linarith
  have hu : (r1 * r2) ^ ordRF v s * s ^ (-(ordRF v r1 + ordRF v r2)) =
      (r1 ^ ordRF v s * s ^ (-ordRF v r1)) * (r2 ^ ordRF v s * s ^ (-ordRF v r2)) := by
    rw [mul_zpow, neg_add, zpow_add]; ac_rfl
  rw [hu, Units.val_mul, normResRF_mul v hord1 hord2, add_mul, zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
    mul_pow]
  ring

theorem tameSymRF_symm {F : Type*} [Field F] (v : PlaceRF F) (r1 r2 : (RatFunc F)ˣ) :
    tameSymRF v r1 r2 = (tameSymRF v r2 r1)⁻¹ := by
  simp only [tameSymRF]
  have hinv_u : (r2 ^ ordRF v r1 * r1 ^ (-ordRF v r2))⁻¹ =
      r1 ^ ordRF v r2 * r2 ^ (-ordRF v r1) := by
    rw [mul_inv, ← zpow_neg, ← zpow_neg, neg_neg, mul_comm]
  have hord0 : ordRF v (r2 ^ ordRF v r1 * r1 ^ (-ordRF v r2)) = 0 := by
    rw [ordRF_mul, ordRF_zpow, ordRF_zpow]; ring
  rw [← hinv_u, normResRF_inv v hord0, mul_inv]
  congr 1
  rw [mul_comm (ordRF v r1) (ordRF v r2), ← inv_pow, ← zpow_neg]
  congr 1
  have hneg : ((-1 : F) ^ (ordRF v r2 * ordRF v r1))⁻¹ = (-1 : F) ^ (ordRF v r2 * ordRF v r1) := by
    rcases Int.even_or_odd (ordRF v r2 * ordRF v r1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, zpow_mul]; norm_num
    · rw [hk, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul]; norm_num
  rw [← zpow_neg] at hneg
  exact hneg.symm

theorem tameSymRF_mul_right {F : Type*} [Field F] (v : PlaceRF F) (r s1 s2 : (RatFunc F)ˣ) :
    tameSymRF v r (s1 * s2) = tameSymRF v r s1 * tameSymRF v r s2 := by
  rw [tameSymRF_symm, tameSymRF_mul_left, mul_inv, ← tameSymRF_symm, ← tameSymRF_symm]

theorem tameSymRF_one_left {F : Type*} [Field F] (v : PlaceRF F) (s : (RatFunc F)ˣ) :
    tameSymRF v 1 s = 1 := by
  simp [tameSymRF, ordRF_one, normResRF_one]

theorem tameSymRF_inv_left {F : Type*} [Field F] (v : PlaceRF F) (r s : (RatFunc F)ˣ) :
    tameSymRF v r⁻¹ s = (tameSymRF v r s)⁻¹ := by
  have h := tameSymRF_mul_left v r r⁻¹ s
  rw [mul_inv_cancel, tameSymRF_one_left] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

theorem tameSymRF_inv_right {F : Type*} [Field F] (v : PlaceRF F) (r s : (RatFunc F)ˣ) :
    tameSymRF v r s⁻¹ = (tameSymRF v r s)⁻¹ := by
  rw [tameSymRF_symm, tameSymRF_inv_left, ← tameSymRF_symm]

/-- Finite support of `v ↦ tameSymRF v r1 r2`. -/
theorem hasFiniteMulSupport_tameSymRF {F : Type*} [Field F] (r1 r2 : (RatFunc F)ˣ) :
    Function.HasFiniteMulSupport (fun v : PlaceRF F => tameSymRF v r1 r2) := by
  have hfin : ∀ r : (RatFunc F)ˣ, {p : IsDedekindDomain.HeightOneSpectrum (Polynomial F) |
      ordRF (PlaceRF.fin p) r ≠ 0}.Finite := by
    intro r
    have hnum_ne : r.val.num ≠ 0 := RatFunc.num_ne_zero r.ne_zero
    have hden_ne : r.val.denom ≠ 0 := RatFunc.denom_ne_zero r.val
    let S1 := {p : IsDedekindDomain.HeightOneSpectrum (Polynomial F) | r.val.num ∈ p.asIdeal}
    let S2 := {p : IsDedekindDomain.HeightOneSpectrum (Polynomial F) | r.val.denom ∈ p.asIdeal}
    have hS1 : S1.Finite := by
      have hf := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({r.val.num} : Set (Polynomial F)))).toFinset.finite_toSet
      refine (hf.preimage (fun p1 _ p2 _ h => IsDedekindDomain.HeightOneSpectrum.ext h)).subset ?_
      intro p hp
      change p.asIdeal ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({r.val.num} : Set (Polynomial F)))).toFinset
      rw [Multiset.mem_toFinset]
      have hdvd : p.asIdeal ∣ Ideal.span ({r.val.num} : Set (Polynomial F)) := by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hp
      have hne : Ideal.span ({r.val.num} : Set (Polynomial F)) ≠ 0 :=
        mt Ideal.span_singleton_eq_bot.mp hnum_ne
      obtain ⟨q, hq_mem, hq_assoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hne p.prime.irreducible hdvd
      rwa [associated_iff_eq.mp hq_assoc]
    have hS2 : S2.Finite := by
      have hf := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({r.val.denom} : Set (Polynomial F)))).toFinset.finite_toSet
      refine (hf.preimage (fun p1 _ p2 _ h => IsDedekindDomain.HeightOneSpectrum.ext h)).subset ?_
      intro p hp
      change p.asIdeal ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({r.val.denom} : Set (Polynomial F)))).toFinset
      rw [Multiset.mem_toFinset]
      have hdvd : p.asIdeal ∣ Ideal.span ({r.val.denom} : Set (Polynomial F)) := by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hp
      have hne : Ideal.span ({r.val.denom} : Set (Polynomial F)) ≠ 0 :=
        mt Ideal.span_singleton_eq_bot.mp hden_ne
      obtain ⟨q, hq_mem, hq_assoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hne p.prime.irreducible hdvd
      rwa [associated_iff_eq.mp hq_assoc]
    refine (hS1.union hS2).subset ?_
    intro p hp
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    exact hp ((ordRF_fin_eq_zero_iff_num_denom_notMem p r).mpr hnot)
  have hall : (Sum.inl '' ({p | ordRF (PlaceRF.fin p) r1 ≠ 0} ∪ {p | ordRF (PlaceRF.fin p) r2 ≠ 0}) ∪
      {PlaceRF.inf F}).Finite :=
    (((hfin r1).union (hfin r2)).image Sum.inl).union (Set.finite_singleton _)
  refine hall.subset ?_
  intro v hv
  cases v with
  | inr u => cases u; exact Or.inr rfl
  | inl p =>
    left
    refine ⟨p, ?_, rfl⟩
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : ordRF (PlaceRF.fin p) r1 = 0 := not_ne_iff.mp hnot.1
    have h2 : ordRF (PlaceRF.fin p) r2 = 0 := not_ne_iff.mp hnot.2
    exact hv (tameSymRF_eq_one_of_ord_zero (PlaceRF.fin p) h1 h2)

/-- Helper: `prod_tameSymRF_eq_one` for constants and a monic irreducible `specGen q`. -/
private theorem prod_tameSymRF_const_specGen {F : Type*} [Field F]
    {c : F} (hc : c ≠ 0) (q : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :
    ∏ᶠ v : PlaceRF F, tameSymRF v
      (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c))
        (fun h => Polynomial.C_ne_zero.mpr hc
          (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))))
      (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen q))
        (fun h => specGen_ne_zero q
          (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))) = 1 := by
  let uc := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c))
    (fun h => Polynomial.C_ne_zero.mpr hc
      (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))
  let uq := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen q))
    (fun h => specGen_ne_zero q
      (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))
  have hsupp : Function.mulSupport (fun v : PlaceRF F => tameSymRF v uc uq) ⊆
      ({PlaceRF.fin q, PlaceRF.inf F} : Finset (PlaceRF F)) := by
    intro v hv
    cases v with
    | inr u => cases u; simp
    | inl p =>
      by_cases hpq : p = q
      · subst hpq; simp
      · exfalso
        exact hv (tameSymRF_eq_one_of_ord_zero (PlaceRF.fin p)
          (ordRF_const (PlaceRF.fin p) hc) (ordRF_fin_specGen_of_ne hpq))
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_pair (by intro h; cases h)]
  have hq_val : tameSymRF (PlaceRF.fin q) uc uq = c ^ (specGen q).natDegree := by
    have hoc : ordRF (PlaceRF.fin q) uc = 0 := ordRF_const (PlaceRF.fin q) hc
    have hoq : ordRF (PlaceRF.fin q) uq = 1 := ordRF_fin_specGen_self q
    simp only [tameSymRF, hoc, hoq, zpow_zero, one_pow, one_mul, neg_zero, zpow_one, mul_one]
    exact (normResRF_fin_algebraMap q (Polynomial.C c)).trans (polyNorm_C_right (specGen_ne_zero q) c)
  have hinf_val : tameSymRF (PlaceRF.inf F) uc uq = (c ^ (specGen q).natDegree)⁻¹ := by
    have hoc : ordRF (PlaceRF.inf F) uc = 0 := ordRF_const (PlaceRF.inf F) hc
    have hoq : ordRF (PlaceRF.inf F) uq = -((specGen q).natDegree : ℤ) :=
      ordRF_inf_algebraMap (specGen_ne_zero q)
    simp only [tameSymRF, hoc, hoq, zero_mul, zpow_zero, one_pow, one_mul, neg_zero, mul_one]
    rw [normResRF_zpow (PlaceRF.inf F) hoc, zpow_neg, zpow_natCast]
    congr 1
    change ((ratFuncToLaurent F (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c))).coeff 0) ^ _ = _
    rw [ratFuncToLaurent_algebraMap, polyToLaurentInfty_coeff]
    simp
  rw [hq_val, hinf_val, mul_inv_cancel₀ (pow_ne_zero _ hc)]

/-- Helper: `prod_tameSymRF_eq_one` for two monic irreducibles `specGen p` and `specGen q`. -/
private theorem prod_tameSymRF_specGen_specGen {F : Type*} [Field F]
    (p q : IsDedekindDomain.HeightOneSpectrum (Polynomial F)) :
    ∏ᶠ v : PlaceRF F, tameSymRF v
      (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen p))
        (fun h => specGen_ne_zero p
          (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))))
      (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen q))
        (fun h => specGen_ne_zero q
          (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))) = 1 := by
  let up := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen p))
    (fun h => specGen_ne_zero p
      (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))
  let uq := Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen q))
    (fun h => specGen_ne_zero q
      (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))
  by_cases hpq : p = q
  · subst hpq
    have hsupp : Function.mulSupport (fun v : PlaceRF F => tameSymRF v up up) ⊆
        ({PlaceRF.fin p, PlaceRF.inf F} : Finset (PlaceRF F)) := by
      intro v hv
      cases v with
      | inr u => cases u; simp
      | inl r =>
        by_cases hrp : r = p
        · subst hrp; simp
        · exfalso
          exact hv (tameSymRF_eq_one_of_ord_zero (PlaceRF.fin r)
            (ordRF_fin_specGen_of_ne hrp) (ordRF_fin_specGen_of_ne hrp))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, Finset.prod_pair (by intro h; cases h)]
    have hp_val : tameSymRF (PlaceRF.fin p) up up = (-1 : F) ^ (specGen p).natDegree := by
      have hop : ordRF (PlaceRF.fin p) up = 1 := ordRF_fin_specGen_self p
      simp only [tameSymRF, hop, placeDegRF, mul_one, zpow_one, zpow_neg_one,
        mul_inv_cancel, Units.val_one, normResRF_one]
    have hinf_val : tameSymRF (PlaceRF.inf F) up up = (-1 : F) ^ (specGen p).natDegree := by
      have hop : ordRF (PlaceRF.inf F) up = -((specGen p).natDegree : ℤ) :=
        ordRF_inf_algebraMap (specGen_ne_zero p)
      simp only [tameSymRF, hop, placeDegRF, pow_one, neg_neg]
      have hmul1 : up ^ (-(specGen p).natDegree : ℤ) * up ^ ((specGen p).natDegree : ℤ) = 1 := by
        rw [← zpow_add, neg_add_cancel, zpow_zero]
      rw [hmul1, Units.val_one, normResRF_one, mul_one, neg_mul_neg, ← Nat.cast_mul, zpow_natCast]
      rcases Nat.even_or_odd (specGen p).natDegree with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h1 : (specGen p).natDegree * (specGen p).natDegree = 2 * (2 * k * k) := by rw [hk]; ring
        have h2 : (specGen p).natDegree = 2 * k := by omega
        rw [h1, h2, pow_mul, pow_mul]; norm_num
      · have h1 : (specGen p).natDegree * (specGen p).natDegree = 2 * (2 * k * k + 2 * k) + 1 := by rw [hk]; ring
        rw [h1, hk, pow_succ, pow_succ, pow_mul, pow_mul]; norm_num
    rw [hp_val, hinf_val, ← pow_add, ← two_mul, pow_mul]
    norm_num
  · have hsupp : Function.mulSupport (fun v : PlaceRF F => tameSymRF v up uq) ⊆
        ({PlaceRF.fin p, PlaceRF.fin q, PlaceRF.inf F} : Finset (PlaceRF F)) := by
      intro v hv
      cases v with
      | inr u => cases u; simp
      | inl r =>
        by_cases hrp : r = p
        · subst hrp; simp
        · by_cases hrq : r = q
          · subst hrq; simp
          · exfalso
            exact hv (tameSymRF_eq_one_of_ord_zero (PlaceRF.fin r)
              (ordRF_fin_specGen_of_ne hrp) (ordRF_fin_specGen_of_ne hrq))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
    have hnot1 : PlaceRF.fin p ∉ ({PlaceRF.fin q, PlaceRF.inf F} : Finset (PlaceRF F)) := by
      simp [hpq]
    have hnot2 : PlaceRF.fin q ≠ PlaceRF.inf F := by intro h; cases h
    rw [Finset.prod_insert hnot1, Finset.prod_pair hnot2]
    have hp_val : tameSymRF (PlaceRF.fin p) up uq = (polyNorm (specGen p) (specGen q))⁻¹ := by
      have hop : ordRF (PlaceRF.fin p) up = 1 := ordRF_fin_specGen_self p
      have hoq : ordRF (PlaceRF.fin p) uq = 0 := ordRF_fin_specGen_of_ne hpq
      simp only [tameSymRF, hop, hoq, mul_zero, zpow_zero, one_pow, one_mul, zpow_neg_one]
      rw [normResRF_inv (PlaceRF.fin p) hoq]
      change (normResRF (PlaceRF.fin p) (algebraMap (Polynomial F) (RatFunc F) (specGen q)))⁻¹ = _
      rw [normResRF_fin_algebraMap]
    have hq_val : tameSymRF (PlaceRF.fin q) up uq = polyNorm (specGen q) (specGen p) := by
      have hop : ordRF (PlaceRF.fin q) up = 0 := ordRF_fin_specGen_of_ne (Ne.symm hpq)
      have hoq : ordRF (PlaceRF.fin q) uq = 1 := ordRF_fin_specGen_self q
      simp only [tameSymRF, hop, hoq, zpow_zero, one_pow, one_mul, neg_zero, zpow_one, mul_one]
      exact normResRF_fin_algebraMap q (specGen p)
    have hinf_val : tameSymRF (PlaceRF.inf F) up uq =
        (-1 : F) ^ ((specGen p).natDegree * (specGen q).natDegree) := by
      have hop : ordRF (PlaceRF.inf F) up = -((specGen p).natDegree : ℤ) :=
        ordRF_inf_algebraMap (specGen_ne_zero p)
      have hoq : ordRF (PlaceRF.inf F) uq = -((specGen q).natDegree : ℤ) :=
        ordRF_inf_algebraMap (specGen_ne_zero q)
      simp only [tameSymRF, hop, hoq, placeDegRF, pow_one, neg_neg, neg_mul_neg]
      rw [normResRF_inf_zpow_poly (specGen_ne_zero p) (specGen_ne_zero q),
        (specGen_monic p).leadingCoeff, (specGen_monic q).leadingCoeff, one_pow, one_pow,
        inv_one, mul_one, mul_one, ← Nat.cast_mul, zpow_natCast]
    have hrec := polyNorm_reciprocity (specGen_ne_zero p) (specGen_ne_zero q)
    rw [(specGen_monic p).leadingCoeff, (specGen_monic q).leadingCoeff, one_pow, one_pow,
      one_mul, mul_one] at hrec
    have hpn_ne : polyNorm (specGen p) (specGen q) ≠ 0 := by
      rw [← normResRF_fin_algebraMap, normResRF, resAtRF_algebraMap]
      have : Module.Finite F (Polynomial F ⧸ p.asIdeal) := by
        rw [asIdeal_eq_span_specGen]; exact polyQuot_finiteDimensional (specGen_ne_zero p)
      have hnotmem : specGen q ∉ p.asIdeal :=
        (ordRF_fin_eq_zero_iff_notMem p (specGen_ne_zero q)).mp (ordRF_fin_specGen_of_ne hpq)
      have hmk_ne : Ideal.Quotient.mk p.asIdeal (specGen q) ≠ 0 :=
        mt Ideal.Quotient.eq_zero_iff_mem.mp hnotmem
      exact (Algebra.norm_eq_zero_iff.not).mpr hmk_ne
    rw [hp_val, hq_val, hinf_val]
    calc (polyNorm (specGen p) (specGen q))⁻¹ *
          (polyNorm (specGen q) (specGen p) * (-1 : F) ^ ((specGen p).natDegree * (specGen q).natDegree))
        = (polyNorm (specGen p) (specGen q))⁻¹ * polyNorm (specGen p) (specGen q) := by
          rw [hrec]; ring
      _ = 1 := inv_mul_cancel₀ hpn_ne

/-- Factorization induction: any nonzero polynomial `q` gives a unit in `Subgroup.closure` of
nonzero constants and `specGen p`. -/
private theorem mem_closure_poly {F : Type*} [Field F] {S : Subgroup (RatFunc F)ˣ}
    (hC : ∀ (c : F) (hc : c ≠ 0),
      Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c))
        (fun h => Polynomial.C_ne_zero.mpr hc
          (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))) ∈ S)
    (hP : ∀ p : IsDedekindDomain.HeightOneSpectrum (Polynomial F),
      Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen p))
        (fun h => specGen_ne_zero p
          (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))) ∈ S)
    {q : Polynomial F} (hq : q ≠ 0) :
    Units.mk0 (algebraMap (Polynomial F) (RatFunc F) q)
      (fun h => hq (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))) ∈ S := by
  induction hd : q.natDegree using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
      have hc0 : q.coeff 0 ≠ 0 := fun h => hq (by rw [hqC, h, Polynomial.C_0])
      have hu : Units.mk0 (algebraMap (Polynomial F) (RatFunc F) q)
          (fun h => hq (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rw [h, map_zero]))) =
          Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C (q.coeff 0)))
          (fun h => Polynomial.C_ne_zero.mpr hc0
            (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rw [h, map_zero]))) := by
        ext; simp [← hqC]
      rw [hu]; exact hC _ hc0
    · have hnotu : ¬ IsUnit q := fun hu => h0 (hd ▸ Polynomial.natDegree_eq_zero_of_isUnit hu)
      obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hq
      rcases hg_dvd with ⟨r, hr⟩
      have hg_ne : g ≠ 0 := hg_irr.ne_zero
      have hr_ne : r ≠ 0 := fun h => hq (by rw [hr, h, mul_zero])
      let gm := monicNorm g
      have hgm_mon : gm.Monic := monicNorm_monic hg_ne
      have hgm_irr : Irreducible gm := by
        have hu_lc : IsUnit (Polynomial.C g.leadingCoeff⁻¹) :=
          Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg_ne)))
        have hassoc : Associated g gm := ⟨hu_lc.unit, by simp [gm, monicNorm, mul_comm]⟩
        exact hassoc.irreducible hg_irr
      let p : IsDedekindDomain.HeightOneSpectrum (Polynomial F) :=
        { asIdeal := Ideal.span ({gm} : Set (Polynomial F))
          isPrime := (Ideal.span_singleton_prime hgm_mon.ne_zero).mpr hgm_irr.prime
          ne_bot := mt Ideal.span_singleton_eq_bot.mp hgm_mon.ne_zero }
      have hsp_eq : specGen p = gm := specGen_eq_of_associated p hgm_mon rfl
      have hq_eq : q = Polynomial.C g.leadingCoeff * specGen p * r := by
        rw [hsp_eq, hr]
        dsimp only [gm]
        rw [monicNorm]
        have hlc : Polynomial.C g.leadingCoeff * Polynomial.C g.leadingCoeff⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg_ne), map_one]
        calc g * r = (Polynomial.C g.leadingCoeff * Polynomial.C g.leadingCoeff⁻¹) * g * r := by
              rw [hlc, one_mul]
          _ = Polynomial.C g.leadingCoeff * (Polynomial.C g.leadingCoeff⁻¹ * g) * r := by ring
      have hgm_deg : 1 ≤ g.natDegree := by
        by_contra hlt
        have hg0 : g.natDegree = 0 := by omega
        exact hg_irr.not_isUnit (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hg0]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h =>
            hg_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hg0, h, map_zero])))
      have hr_deg : r.natDegree < n := by
        have hsum := Polynomial.natDegree_mul hg_ne hr_ne
        rw [← hr, hd] at hsum; omega
      have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
      have hu : Units.mk0 (algebraMap (Polynomial F) (RatFunc F) q)
          (fun h => hq (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))) =
          Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C g.leadingCoeff))
            (fun h => Polynomial.C_ne_zero.mpr hlc_ne
              (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))) *
          Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen p))
            (fun h => specGen_ne_zero p
              (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))) *
          Units.mk0 (algebraMap (Polynomial F) (RatFunc F) r)
            (fun h => hr_ne
              (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))) := by
        ext; simp only [Units.val_mul, Units.val_mk0, ← map_mul, ← hq_eq]
      rw [hu]
      exact S.mul_mem (S.mul_mem (hC g.leadingCoeff hlc_ne) (hP p)) (ih r.natDegree hr_deg hr_ne rfl)

/-- **Weil reciprocity for `RatFunc F`**: for all `r1, r2 ∈ (RatFunc F)ˣ`,
`∏ᶠ v : PlaceRF F, tameSymRF v r1 r2 = 1`. -/
theorem prod_tameSymRF_eq_one {F : Type*} [Field F] (r1 r2 : (RatFunc F)ˣ) :
    ∏ᶠ v : PlaceRF F, tameSymRF v r1 r2 = 1 := by
  have hsub_left : ∀ s : (RatFunc F)ˣ,
      (∀ (c : F) (hc : c ≠ 0), ∏ᶠ v : PlaceRF F, tameSymRF v
        (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c))
          (fun h => Polynomial.C_ne_zero.mpr hc
            (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))) s = 1) →
      (∀ p : IsDedekindDomain.HeightOneSpectrum (Polynomial F), ∏ᶠ v : PlaceRF F, tameSymRF v
        (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (specGen p))
          (fun h => specGen_ne_zero p
            (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))) s = 1) →
      ∀ r : (RatFunc F)ˣ, ∏ᶠ v : PlaceRF F, tameSymRF v r s = 1 := by
    intro s hC hP r
    let S : Subgroup (RatFunc F)ˣ :=
      { carrier := {x | ∏ᶠ v : PlaceRF F, tameSymRF v x s = 1}
        one_mem' := by
          change ∏ᶠ v : PlaceRF F, tameSymRF v 1 s = 1
          have h1 : ∀ v : PlaceRF F, tameSymRF v 1 s = 1 := fun v => by
            simp [tameSymRF, ordRF_one, normResRF_one]
          simp [h1]
        mul_mem' := by
          intro x y hx hy
          change ∏ᶠ v : PlaceRF F, tameSymRF v (x * y) s = 1
          have hmul : (fun v => tameSymRF v (x * y) s) =
              fun v => tameSymRF v x s * tameSymRF v y s :=
            funext fun v => tameSymRF_mul_left v x y s
          rw [hmul, finprod_mul_distrib (hasFiniteMulSupport_tameSymRF x s)
            (hasFiniteMulSupport_tameSymRF y s), hx, hy, mul_one]
        inv_mem' := by
          intro x hx
          change ∏ᶠ v : PlaceRF F, tameSymRF v x⁻¹ s = 1
          have hinv : (fun v => tameSymRF v x⁻¹ s) = fun v => (tameSymRF v x s)⁻¹ :=
            funext fun v => tameSymRF_inv_left v x s
          have hprod : (∏ᶠ v, tameSymRF v x s) * (∏ᶠ v, tameSymRF v x⁻¹ s) = 1 := by
            rw [← finprod_mul_distrib (hasFiniteMulSupport_tameSymRF x s)
              (hasFiniteMulSupport_tameSymRF x⁻¹ s)]
            have h1 : (fun v => tameSymRF v x s * tameSymRF v x⁻¹ s) = fun _ => 1 :=
              funext fun v => by rw [← tameSymRF_mul_left, mul_inv_cancel]; simp [tameSymRF, ordRF_one, normResRF_one]
            rw [h1, finprod_one]
          rw [hx, one_mul] at hprod
          exact hprod }
    have hnum := mem_closure_poly (S := S) hC hP (RatFunc.num_ne_zero r.ne_zero)
    have hden := mem_closure_poly (S := S) hC hP (RatFunc.denom_ne_zero r.val)
    have hr_eq : r = Units.mk0 (algebraMap (Polynomial F) (RatFunc F) r.val.num)
        (fun h => RatFunc.num_ne_zero r.ne_zero
          (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rw [h, map_zero]))) *
      (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) r.val.denom)
        (fun h => RatFunc.denom_ne_zero r.val
          (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rw [h, map_zero]))))⁻¹ := by
      ext
      change r.val = algebraMap (Polynomial F) (RatFunc F) r.val.num *
        (algebraMap (Polynomial F) (RatFunc F) r.val.denom)⁻¹
      rw [← div_eq_mul_inv]
      exact (RatFunc.num_div_denom r.val).symm
    rw [hr_eq]
    exact S.mul_mem hnum (S.inv_mem hden)
  have hsymm : ∀ a b : (RatFunc F)ˣ,
      (∏ᶠ v : PlaceRF F, tameSymRF v a b = 1) → ∏ᶠ v : PlaceRF F, tameSymRF v b a = 1 := by
    intro a b hab
    have hprod : (∏ᶠ v : PlaceRF F, tameSymRF v a b) * (∏ᶠ v : PlaceRF F, tameSymRF v b a) = 1 := by
      rw [← finprod_mul_distrib (hasFiniteMulSupport_tameSymRF a b)
        (hasFiniteMulSupport_tameSymRF b a)]
      have h1 : ∀ v : PlaceRF F, tameSymRF v a b * tameSymRF v b a = 1 := by
        intro v
        rw [tameSymRF_symm v a b]
        have hne : tameSymRF v b a ≠ 0 := by
          simp only [tameSymRF]
          refine mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) ?_
          have hord0 : ordRF v (b ^ ordRF v a * a ^ (-ordRF v b)) = 0 := by
            rw [ordRF_mul, ordRF_zpow, ordRF_zpow]; ring
          have hinv := normResRF_inv v hord0
          intro hz
          have h1' : normResRF v (b ^ ordRF v a * a ^ (-ordRF v b)).val *
              normResRF v (b ^ ordRF v a * a ^ (-ordRF v b))⁻¹.val = 1 := by
            rw [← normResRF_mul v (le_of_eq hord0.symm) (by rw [ordRF_inv, hord0, neg_zero]),
              Units.mul_inv, normResRF_one]
          rw [hz, zero_mul] at h1'
          exact zero_ne_one h1'
        exact inv_mul_cancel₀ hne
      simp [h1]
    rw [hab, one_mul] at hprod
    exact hprod
  apply hsub_left r2
  · intro c hc
    apply hsymm
    apply hsub_left
    · intro c' hc'
      have h1 : ∀ v : PlaceRF F, tameSymRF v
          (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c'))
            (fun h => Polynomial.C_ne_zero.mpr hc'
              (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))))
          (Units.mk0 (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c))
            (fun h => Polynomial.C_ne_zero.mpr hc
              (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero])))) = 1 :=
        fun v => tameSymRF_eq_one_of_ord_zero v (ordRF_const v hc') (ordRF_const v hc)
      exact finprod_eq_one_of_forall_eq_one h1
    · intro q
      exact hsymm _ _ (prod_tameSymRF_const_specGen hc q)
  · intro p
    apply hsymm
    apply hsub_left
    · intro c hc
      exact prod_tameSymRF_const_specGen hc p
    · intro q
      exact prod_tameSymRF_specGen_specGen q p

end Stage2
end BdmtvSplitCartan13
