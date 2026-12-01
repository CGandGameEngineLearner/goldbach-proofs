import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Number-field descent of subspaces and ideals with countable `Aut(ℂ / K)`-orbit

If an ideal `I` of `ℂ ⊗_K A` (for a finite-type algebra `A` over a number field `K ⊆ ℂ`) has a
countable orbit under `Aut(ℂ / K)` acting on the `ℂ` factor, then `I` is extended from an ideal `J`
of `K' ⊗_K A` for some finite extension `K' / K` in `ℂ`.

The proof is pure linear algebra plus transcendence-basis automorphisms of `ℂ`:
1. `New.isAlgebraic_of_countable_algEquiv_orbit`: any `c : ℂ` whose `Aut(ℂ / K)`-orbit is countable
   is algebraic over `K`.
2. `New.exists_reducedEchelon_generators`: for any basis `b : Basis ι L M` and any submodule
   `W : Submodule L M`, Zorn's lemma produces a subset `S ⊆ ι` with `IsCompl W (span (b '' S))`,
   giving canonical reduced-echelon generators `w_j = b j - u_j` (`j ∉ S`, `u_j ∈ span (b '' S)`)
   whose coordinates are uniquely determined by `W`.
3. `New.exists_numberField_ideal_descent`: for any finite-type `K`-algebra `A` (`[NumberField K]`),
   any ideal `I : Ideal (TensorProduct K ℂ A)` with countable `Aut(ℂ / K)`-orbit descends to an
   ideal `J : Ideal (TensorProduct K K' A)` for some `[NumberField K']` with `K ≤ K'`.
-/

noncomputable section

open TensorProduct IntermediateField

namespace New

/-! ## Section 1: Countable `Aut(ℂ / K)`-orbit implies algebraicity -/

section TranscendenceOrbit

private theorem exists_ringEquiv_extend_of_isTranscendenceBasis
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Algebra F₁ Ω] [Algebra F₂ Ω]
    (e : F₁ ≃+* F₂) {ι κ : Type*} {v₁ : ι → Ω} {v₂ : κ → Ω}
    (h₁ : IsTranscendenceBasis F₁ v₁) (h₂ : IsTranscendenceBasis F₂ v₂) (φ : ι ≃ κ) :
    ∃ σ : Ω ≃+* Ω, (∀ a : F₁, σ (algebraMap F₁ Ω a) = algebraMap F₂ Ω (e a)) ∧
      ∀ i, σ (v₁ i) = v₂ (φ i) := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v₁ h₁
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v₂ h₂
  let e' : Algebra.adjoin F₁ (Set.range v₁) ≃+* Algebra.adjoin F₂ (Set.range v₂) :=
    h₁.1.aevalEquiv.symm.toRingEquiv.trans <| (MvPolynomial.mapEquiv ι e).trans <|
      (MvPolynomial.renameEquiv F₂ φ).toRingEquiv.trans h₂.1.aevalEquiv.toRingEquiv
  have key : ∀ p : MvPolynomial ι F₁,
      IsAlgClosure.equivOfEquiv Ω Ω e' (MvPolynomial.aeval v₁ p) =
        MvPolynomial.aeval v₂ (MvPolynomial.rename φ (MvPolynomial.map (e : F₁ →+* F₂) p)) := by
    intro p
    rw [← h₁.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap,
      ← h₂.1.algebraMap_aevalEquiv]
    congr 1
    simp [e']
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e', fun a ↦ ?_, fun i ↦ ?_⟩
  · simpa using key (MvPolynomial.C a)
  · simpa using key (MvPolynomial.X i)

private theorem exists_algEquiv_apply_eq_of_transcendental
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {F : Type*} [Field F] [Algebra F Ω]
    {x y : Ω} (hx : Transcendental F x) (hy : Transcendental F y) :
    ∃ σ : Ω ≃ₐ[F] Ω, σ x = y := by
  classical
  have ind : ∀ z : Ω, Transcendental F z → AlgebraicIndepOn F id ({z} : Set Ω) := fun z hz ↦
    (algebraicIndependent_singleton_iff (⟨z, rfl⟩ : ({z} : Set Ω))).mpr hz
  obtain ⟨t₁, hxt, ht₁⟩ := exists_isTranscendenceBasis_superset (ind x hx)
  obtain ⟨t₂, hyt, ht₂⟩ := exists_isTranscendenceBasis_superset (ind y hy)
  have hx₁ : x ∈ t₁ := Set.singleton_subset_iff.mp hxt
  have hy₂ : y ∈ t₂ := Set.singleton_subset_iff.mp hyt
  obtain ⟨f⟩ := Cardinal.eq.1 (ht₁.cardinalMk_eq_trdeg.trans ht₂.cardinalMk_eq_trdeg.symm)
  let φ : t₁ ≃ t₂ := f.trans (Equiv.swap (f ⟨x, hx₁⟩) ⟨y, hy₂⟩)
  obtain ⟨σ, hσF, hσv⟩ :=
    exists_ringEquiv_extend_of_isTranscendenceBasis (RingEquiv.refl F) ht₁ ht₂ φ
  refine ⟨AlgEquiv.ofRingEquiv (f := σ) fun a ↦ hσF a, ?_⟩
  have := hσv ⟨x, hx₁⟩
  simp only [φ, Equiv.trans_apply, Equiv.swap_apply_left] at this
  exact this

/-- Any complex number whose orbit under `Aut(ℂ / K)` (for a countable subfield `K ⊆ ℂ`) is
countable must be algebraic over `K`. -/
theorem isAlgebraic_of_countable_algEquiv_orbit {K : Type*} [Field K] [Algebra K ℂ] [Countable K]
    {c : ℂ} (h_orb : (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦ σ c).Countable) :
    IsAlgebraic K c := by
  by_contra htr
  have hsub : {y : ℂ | ¬ IsAlgebraic K y} ⊆ Set.range (fun σ : ℂ ≃ₐ[K] ℂ ↦ σ c) := by
    intro y hy
    exact exists_algEquiv_apply_eq_of_transcendental htr hy
  have htr_cnt : ({y : ℂ | ¬ IsAlgebraic K y}).Countable := h_orb.mono hsub
  have halg_cnt : ({y : ℂ | IsAlgebraic K y}).Countable := Algebraic.countable K ℂ
  have huniv : (Set.univ : Set ℂ).Countable := by
    have hEq : (Set.univ : Set ℂ) = {y : ℂ | IsAlgebraic K y} ∪ {y : ℂ | ¬ IsAlgebraic K y} := by
      ext y; simp [em]
    rw [hEq]
    exact halg_cnt.union htr_cnt
  have hcnt : Countable ℂ := Set.countable_univ_iff.mp huniv
  have hle : Cardinal.mk ℂ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_complex] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

end TranscendenceOrbit

/-! ## Section 2: Reduced-echelon generators of a subspace with respect to a fixed basis -/

section ReducedEchelon

/-- For any basis `b : Basis ι L M` and any submodule `W : Submodule L M`, there exists a subset
`S ⊆ ι` such that `IsCompl W (Submodule.span L (b '' S))`, yielding canonical reduced-echelon
generators `w : {j // j ∉ S} → M` with `w j ∈ W`, `b j - w j ∈ Submodule.span L (b '' S)`, and
`Submodule.span L (Set.range w) = W`. -/
theorem exists_reducedEchelon_generators {L M ι : Type*} [Field L] [AddCommGroup M] [Module L M]
    (b : Module.Basis ι L M) (W : Submodule L M) :
    ∃ (S : Set ι), IsCompl W (Submodule.span L (b '' S)) ∧
      ∃ (w : {j : ι // j ∉ S} → M),
        (∀ j, w j ∈ W) ∧
        (∀ j, b j.1 - w j ∈ Submodule.span L (b '' S)) ∧
        Submodule.span L (Set.range w) = W := by
  classical
  let ℱ : Set (Set ι) := {S | Disjoint W (Submodule.span L (b '' S))}
  have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → ∃ ub ∈ ℱ, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    rw [Set.mem_ofPred_eq, Submodule.disjoint_def]
    intro x hxW hxU
    have hxU' : x ∈ ⨆ s ∈ c, Submodule.span L (b '' s) := by
      rw [Set.sUnion_eq_biUnion, Set.image_iUnion₂, Submodule.span_iUnion₂] at hxU
      exact hxU
    rcases c.eq_empty_or_nonempty with rfl | hne
    · simpa using hxU'
    · have : Nonempty c := hne.to_subtype
      have hbi := Submodule.coe_iSup_of_directed
        (fun s : c ↦ Submodule.span L (b '' (s : Set ι))) (by
          intro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
          rcases hch.total hs₁ hs₂ with h12 | h21
          · exact ⟨⟨s₂, hs₂⟩, Submodule.span_mono (Set.image_mono h12), le_rfl⟩
          · exact ⟨⟨s₁, hs₁⟩, le_rfl, Submodule.span_mono (Set.image_mono h21)⟩)
      have hx' : x ∈ ⨆ s : c, Submodule.span L (b '' (s : Set ι)) := by
        simpa [iSup_subtype'] using hxU'
      have hx'' : x ∈ (⋃ s : c, (Submodule.span L (b '' (s : Set ι)) : Set M)) := by
        simpa [← hbi] using hx'
      obtain ⟨⟨s, hs⟩, hxs⟩ := Set.mem_iUnion.mp hx''
      exact (Submodule.disjoint_def.mp (hc hs)) x hxW hxs
  obtain ⟨S, hS_mem, hS_max⟩ := zorn_subset ℱ hchain
  have hdisj : Disjoint W (Submodule.span L (b '' S)) := hS_mem
  have hcodisj : Codisjoint W (Submodule.span L (b '' S)) := by
    rw [codisjoint_iff, eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ S
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have hnot : ¬ Disjoint W (Submodule.span L (b '' insert i S)) := by
        intro h
        have hle : insert i S ⊆ S := hS_max h (Set.subset_insert i S)
        exact hi (hle (Set.mem_insert i S))
      rw [Submodule.disjoint_def] at hnot
      push Not at hnot
      obtain ⟨w, hwW, hwIns, hw0⟩ := hnot
      rw [Set.image_insert_eq, Submodule.mem_span_insert] at hwIns
      obtain ⟨c, u, huS, rfl⟩ := hwIns
      have hc0 : c ≠ 0 := by
        intro hc
        rw [hc, zero_smul, zero_add] at hwW hw0
        exact hw0 ((Submodule.disjoint_def.mp hdisj) u hwW huS)
      have hbi : b i = c⁻¹ • (c • b i + u) + (-c⁻¹) • u := by
        rw [smul_add, inv_smul_smul₀ hc0, neg_smul, add_assoc, add_neg_cancel, add_zero]
      rw [hbi]
      exact Submodule.add_mem_sup (W.smul_mem c⁻¹ hwW) ((Submodule.span L (b '' S)).smul_mem (-c⁻¹) huS)
  have hcompl : IsCompl W (Submodule.span L (b '' S)) := ⟨hdisj, hcodisj⟩
  have hex_w (j : {j : ι // j ∉ S}) :
      ∃ w ∈ W, b j.1 - w ∈ Submodule.span L (b '' S) := by
    have hmem : b j.1 ∈ W ⊔ Submodule.span L (b '' S) := hcompl.sup_eq_top ▸ trivial
    obtain ⟨w, hwW, u, huS, hwu⟩ := Submodule.mem_sup.mp hmem
    refine ⟨w, hwW, ?_⟩
    have : b j.1 - w = u := by rw [← hwu]; abel
    rwa [this]
  choose w hwW hwu using hex_w
  refine ⟨S, hcompl, w, hwW, hwu, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨j, rfl⟩; exact hwW j
  · intro x hxW
    let F : Finset ι := (b.repr x).support.filter (· ∉ S)
    let sum_w : M := ∑ i ∈ F.attach, (b.repr x i.1) • w ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
    have hsum_mem : sum_w ∈ Submodule.span L (Set.range w) :=
      Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.1, (Finset.mem_filter.mp i.2).2⟩, rfl⟩)
    have hsum_W : sum_w ∈ W :=
      W.sum_mem fun i _ ↦ W.smul_mem _ (hwW ⟨i.1, (Finset.mem_filter.mp i.2).2⟩)
    have hdiff_W : x - sum_w ∈ W := W.sub_mem hxW hsum_W
    have hdiff_S : x - sum_w ∈ Submodule.span L (b '' S) := by
      have hrepr_u (j : {j : ι // j ∉ S}) (k : ι) (hk : k ∉ S) :
          b.repr (b j.1 - w j) k = 0 := by
        have hmem_sp := hwu j
        revert hmem_sp
        refine Submodule.span_induction ?_ ?_ ?_ ?_
        · rintro _ ⟨s, hs, rfl⟩
          rw [b.repr_self, Finsupp.single_apply]
          exact ite_eq_right (fun h : s = k ↦ absurd (h ▸ hs) hk)
        · simp
        · intro y z _ _ hy hz; simp [map_add, hy, hz]
        · intro a y _ hy; simp [map_smul, hy]
      have hrepr_w (j : {j : ι // j ∉ S}) (k : ι) (hk : k ∉ S) :
          b.repr (w j) k = if j.1 = k then 1 else 0 := by
        have h1 := hrepr_u j k hk
        rw [map_sub, Finsupp.sub_apply, b.repr_self, Finsupp.single_apply] at h1
        exact (sub_eq_zero.mp h1).symm
      have hzero_off (k : ι) (hk : k ∉ S) : b.repr (x - sum_w) k = 0 := by
        rw [map_sub, Finsupp.sub_apply, map_sum]
        change b.repr x k - (Finsupp.applyAddHom k) (∑ i ∈ F.attach,
            b.repr ((b.repr x i.1) • w ⟨i.1, (Finset.mem_filter.mp i.2).2⟩)) = 0
        rw [map_sum]
        have hsum_eval :
            ∑ i ∈ F.attach, (b.repr ((b.repr x i.1) • w ⟨i.1, (Finset.mem_filter.mp i.2).2⟩)) k =
              b.repr x k := by
          simp_rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hrepr_w _ k hk, mul_ite, mul_one, mul_zero]
          by_cases hk_supp : k ∈ (b.repr x).support
          · have hkF : k ∈ F := Finset.mem_filter.mpr ⟨hk_supp, hk⟩
            rw [Finset.sum_eq_single ⟨k, hkF⟩]
            · simp
            · rintro ⟨j, hj⟩ _ hne
              exact ite_eq_right fun heq ↦ absurd (Subtype.ext heq) hne
            · intro hnot; exact absurd (Finset.mem_attach F ⟨k, hkF⟩) hnot
          · rw [Finset.sum_eq_zero]
            · exact (Finsupp.notMem_support_iff.mp hk_supp).symm
            · rintro ⟨j, hj⟩ _
              exact ite_eq_right fun heq ↦ absurd (heq ▸ (Finset.mem_filter.mp hj).1) hk_supp
        change b.repr x k - ∑ i ∈ F.attach,
            (b.repr ((b.repr x i.1) • w ⟨i.1, (Finset.mem_filter.mp i.2).2⟩)) k = 0
        rw [hsum_eval, sub_self]
      have hrepr_eq : x - sum_w = ∑ k ∈ (b.repr (x - sum_w)).support, b.repr (x - sum_w) k • b k := by
        have := (b.linearCombination_repr (x - sum_w)).symm
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
      rw [hrepr_eq]
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      have hkS : k ∈ S := by
        by_contra hnot
        exact Finsupp.mem_support_iff.mp hk (hzero_off k hnot)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hkS, rfl⟩)
    have hdiff_zero : x - sum_w = 0 := (Submodule.disjoint_def.mp hdisj) _ hdiff_W hdiff_S
    rwa [sub_eq_zero.mp hdiff_zero]

end ReducedEchelon

/-! ## Section 3: Number-field descent of an ideal in `ℂ ⊗_K A` with countable `Aut(ℂ / K)`-orbit -/

section IdealDescent

/-- For any finite-type `K`-algebra `A` over a number field `K ⊆ ℂ`, any ideal `I` of `ℂ ⊗_K A`
whose orbit under `Aut(ℂ / K)` (acting on the `ℂ`-factor) is countable descends to an ideal `J` of
`K' ⊗_K A` for some finite extension `K' / K` in `ℂ`. -/
theorem exists_numberField_ideal_descent
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (A : Type*) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (I : Ideal (TensorProduct K ℂ A))
    (h_orb : (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦
      I.map (Algebra.TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[K] A)).toRingHom).Countable) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (hKK' : K ≤ K')
      (_ : Algebra K K') (_ : IsScalarTower K K' ℂ)
      (J : Ideal (TensorProduct K K' A)),
      (∀ x : K, algebraMap K K' x = IntermediateField.inclusion hKK' x) ∧
      J.map (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K K' ℂ)
        (AlgHom.id K A)).toRingHom = I := by
  classical
  have hK_cnt : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  -- Choose a `K`-basis `bA` of `A`, and base-change to a `ℂ`-basis `b` of `ℂ ⊗_K A`:
  let bA := Module.Basis.ofVectorSpace K A
  let ι := Module.Basis.ofVectorSpaceIndex K A
  let b : Module.Basis ι ℂ (TensorProduct K ℂ A) := bA.baseChange ℂ
  have hb_apply (i : ι) : b i = (1 : ℂ) ⊗ₜ[K] bA i := by
    simp [b]
  -- Apply reduced-echelon decomposition to `W := I.restrictScalars ℂ`:
  let W : Submodule ℂ (TensorProduct K ℂ A) := I.restrictScalars ℂ
  obtain ⟨S, hcompl, w, hwW, hwu, hspanW⟩ := exists_reducedEchelon_generators b W
  -- Describe the semilinear action of `σ : ℂ ≃ₐ[K] ℂ` on `ℂ ⊗_K A` in coordinates of `b`:
  let act (σ : ℂ ≃ₐ[K] ℂ) : TensorProduct K ℂ A ≃ₐ[K] TensorProduct K ℂ A :=
    Algebra.TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[K] A)
  have hact_tmul (σ : ℂ ≃ₐ[K] ℂ) (c : ℂ) (a : A) :
      act σ (c ⊗ₜ[K] a) = σ c ⊗ₜ[K] a := rfl
  have hact_smul (σ : ℂ ≃ₐ[K] ℂ) (c : ℂ) (x : TensorProduct K ℂ A) :
      act σ (c • x) = σ c • act σ x := by
    refine TensorProduct.inductionOn x (fun d a ↦ ?_) (fun x y hx hy ↦ ?_)
    · change act σ ((c * d) ⊗ₜ[K] a) = σ c • (σ d ⊗ₜ[K] a)
      rw [hact_tmul, map_mul]
      rfl
    · simp [smul_add, map_add, hx, hy]
  have hact_b (σ : ℂ ≃ₐ[K] ℂ) (i : ι) : act σ (b i) = b i := by
    rw [hb_apply, hact_tmul, map_one]
  have hact_repr (σ : ℂ ≃ₐ[K] ℂ) (x : TensorProduct K ℂ A) (i : ι) :
      b.repr (act σ x) i = σ (b.repr x i) := by
    have hx : x = ∑ k ∈ (b.repr x).support, b.repr x k • b k := by
      have := (b.linearCombination_repr x).symm
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
    have h1 : act σ x = ∑ k ∈ (b.repr x).support, σ (b.repr x k) • b k := by
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hact_smul, hact_b]
    rw [h1, map_sum]
    change (Finsupp.applyAddHom i) (∑ k ∈ (b.repr x).support, b.repr (σ (b.repr x k) • b k)) = _
    rw [map_sum]
    change ∑ k ∈ (b.repr x).support, b.repr (σ (b.repr x k) • b k) i = _
    simp_rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    by_cases hi : i ∈ (b.repr x).support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; exact ite_eq_right fun h ↦ absurd h hki
      · intro hnot; exact absurd hi hnot
    · rw [Finset.sum_eq_zero]
      · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
      · intro k hk; exact ite_eq_right fun hki ↦ absurd (hki ▸ hk) hi
  have hact_spanS (σ : ℂ ≃ₐ[K] ℂ) {x : TensorProduct K ℂ A}
      (hx : x ∈ Submodule.span ℂ (b '' S)) :
      act σ x ∈ Submodule.span ℂ (b '' S) := by
    revert hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      rw [hact_b]
      exact Submodule.subset_span ⟨s, hs, rfl⟩
    · simp
    · intro y z _ _ hy hz; rw [map_add]; exact Submodule.add_mem _ hy hz
    · intro c y _ hy; rw [hact_smul]; exact Submodule.smul_mem _ _ hy
  -- Any `σ` stabilizing `I` fixes every reduced-echelon generator `w j` and its coordinates!
  have hstab_fix (σ : ℂ ≃ₐ[K] ℂ) (hσ : I.map (act σ).toRingHom = I)
      (j : {j : ι // j ∉ S}) : act σ (w j) = w j := by
    have hmemW : act σ (w j) ∈ W := by
      change act σ (w j) ∈ I
      rw [← hσ]
      exact Ideal.mem_map_of_mem _ (hwW j)
    have hdiff_W : act σ (w j) - w j ∈ W := W.sub_mem hmemW (hwW j)
    have hdiff_S : act σ (w j) - w j ∈ Submodule.span ℂ (b '' S) := by
      have h1 : b j.1 - act σ (w j) = act σ (b j.1 - w j) := by
        rw [map_sub, hact_b]
      have h2 : act σ (w j) - w j = (b j.1 - w j) - act σ (b j.1 - w j) := by
        rw [← h1]; abel
      rw [h2]
      exact Submodule.sub_mem _ (hwu j) (hact_spanS σ (hwu j))
    exact sub_eq_zero.mp ((Submodule.disjoint_def.mp hcompl.disjoint) _ hdiff_W hdiff_S)
  -- Hence every coordinate `b.repr (w j) i` has countable `Aut(ℂ / K)`-orbit, so is algebraic over `K`!
  have hcoord_alg (j : {j : ι // j ∉ S}) (i : ι) : IsAlgebraic K (b.repr (w j) i) := by
    refine isAlgebraic_of_countable_algEquiv_orbit (K := K) ?_
    have : Countable ↥(Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦ I.map (act σ).toRingHom) :=
      Set.countable_coe_iff.mpr h_orb
    let f : ↥(Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦ I.map (act σ).toRingHom) → ℂ :=
      fun ⟨_, h⟩ ↦ h.choose (b.repr (w j) i)
    have hrange : Set.range (fun σ : ℂ ≃ₐ[K] ℂ ↦ σ (b.repr (w j) i)) ⊆ Set.range f := by
      rintro _ ⟨σ, rfl⟩
      let pt : ↥(Set.range fun τ : ℂ ≃ₐ[K] ℂ ↦ I.map (act τ).toRingHom) :=
        ⟨I.map (act σ).toRingHom, ⟨σ, rfl⟩⟩
      refine ⟨pt, ?_⟩
      change pt.2.choose (b.repr (w j) i) = σ (b.repr (w j) i)
      let τ : ℂ ≃ₐ[K] ℂ := pt.2.choose
      have hτ : I.map (act τ).toRingHom = I.map (act σ).toRingHom := pt.2.choose_spec
      let ρ : ℂ ≃ₐ[K] ℂ := σ.trans τ.symm
      have hcomp_ρ : (act ρ).toRingHom = (act τ.symm).toRingHom.comp (act σ).toRingHom := by
        apply RingHom.ext
        intro x
        refine TensorProduct.inductionOn x (fun c a ↦ rfl) (fun x y hx hy ↦ ?_)
        simp only [map_add, RingHom.comp_apply] at hx hy ⊢
        rw [hx, hy]
      have hinv_τ : (act τ.symm).toRingHom.comp (act τ).toRingHom = RingHom.id _ := by
        apply RingHom.ext
        intro x
        refine TensorProduct.inductionOn x (fun c a ↦ ?_) (fun x y hx hy ↦ ?_)
        · change τ.symm (τ c) ⊗ₜ[K] a = c ⊗ₜ[K] a
          simp
        · simp only [map_add, RingHom.comp_apply, RingHom.id_apply] at hx hy ⊢
          rw [hx, hy]
      have hρ_stab : I.map (act ρ).toRingHom = I := by
        rw [hcomp_ρ, ← Ideal.map_map, ← hτ, Ideal.map_map, hinv_τ, Ideal.map_id]
      have hfix := congrArg (fun x ↦ b.repr x i) (hstab_fix ρ hρ_stab j)
      rw [hact_repr] at hfix
      change τ.symm (σ (b.repr (w j) i)) = b.repr (w j) i at hfix
      have hfin : σ (b.repr (w j) i) = τ (b.repr (w j) i) := by
        simpa using congrArg τ hfix
      exact hfin.symm
    exact (Set.countable_range f).mono hrange
  -- `ℂ ⊗_K A` is Noetherian (finite type over `ℂ`), so `I` is generated by finitely many `w j`:
  have hft_ℂ : Algebra.FiniteType ℂ (TensorProduct K ℂ A) := by
    obtain ⟨s, hs⟩ := ‹Algebra.FiniteType K A›.out
    refine ⟨⟨s.image (fun a ↦ (1 : ℂ) ⊗ₜ[K] a), eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
    refine TensorProduct.inductionOn x (fun c a ↦ ?_) (fun _ _ hx hy ↦ add_mem hx hy)
    have ha : a ∈ Algebra.adjoin K (s : Set A) := hs ▸ trivial
    have h1 : (1 : ℂ) ⊗ₜ[K] a ∈ Algebra.adjoin ℂ ((s.image fun a ↦ (1 : ℂ) ⊗ₜ[K] a) : Set _) := by
      revert ha
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_
      · intro y hy
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      · intro r
        change (1 : ℂ) ⊗ₜ[K] algebraMap K A r ∈ _
        have hr : (1 : ℂ) ⊗ₜ[K] algebraMap K A r =
            algebraMap ℂ (TensorProduct K ℂ A) (algebraMap K ℂ r) := by
          rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
          rfl
        rw [hr]
        exact Subalgebra.algebraMap_mem _ (algebraMap K ℂ r)
      · intro x₁ x₂ _ _ hx₁ hx₂
        rw [TensorProduct.tmul_add]; exact add_mem hx₁ hx₂
      · intro x₁ x₂ _ _ hx₁ hx₂
        have hmul : (1 : ℂ) ⊗ₜ[K] (x₁ * x₂) = ((1 : ℂ) ⊗ₜ[K] x₁) * ((1 : ℂ) ⊗ₜ[K] x₂) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hmul]; exact mul_mem hx₁ hx₂
    have hc : c ⊗ₜ[K] a = algebraMap ℂ (TensorProduct K ℂ A) c * ((1 : ℂ) ⊗ₜ[K] a) := by
      change c ⊗ₜ[K] a = (c ⊗ₜ[K] (1 : A)) * ((1 : ℂ) ⊗ₜ[K] a)
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hc]
    exact mul_mem (Subalgebra.algebraMap_mem _ c) h1
  have hnoeth : IsNoetherianRing (TensorProduct K ℂ A) :=
    Algebra.FiniteType.isNoetherianRing ℂ (TensorProduct K ℂ A)
  obtain ⟨G, hG⟩ := (isNoetherianRing_iff_ideal_fg (TensorProduct K ℂ A)).mp hnoeth I
  have hex_Fg (g : G) : ∃ Fg : Finset {j : ι // j ∉ S},
      (g : TensorProduct K ℂ A) ∈ Submodule.span ℂ (w '' (Fg : Set {j : ι // j ∉ S})) := by
    have hgW : (g : TensorProduct K ℂ A) ∈ Submodule.span ℂ (Set.range w) := by
      rw [hspanW]
      change (g : TensorProduct K ℂ A) ∈ I
      rw [← hG]
      exact Ideal.subset_span g.2
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hgW
    refine ⟨c.support, ?_⟩
    rw [← hc, Finsupp.sum]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  choose Fg hFg using hex_Fg
  let F_idx : Finset {j : ι // j ∉ S} := Finset.univ.biUnion Fg
  have hI_eq_span : Ideal.span (w '' (F_idx : Set {j : ι // j ∉ S})) = I := by
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨j, -, rfl⟩; exact hwW j
    · rw [← hG, Ideal.span_le]
      intro g hg
      have hg_span : g ∈ Submodule.span ℂ (w '' (Fg ⟨g, hg⟩ : Set {j : ι // j ∉ S})) := hFg ⟨g, hg⟩
      have hsub : Submodule.span ℂ (w '' (Fg ⟨g, hg⟩ : Set {j : ι // j ∉ S})) ≤
          (Ideal.span (w '' (F_idx : Set {j : ι // j ∉ S}))).restrictScalars ℂ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        exact Ideal.subset_span ⟨j, Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_univ _, hj⟩, rfl⟩
      exact hsub hg_span
  -- Adjoin the finitely many algebraic coordinates of `{w j | j ∈ F_idx}` to `K`:
  let coords : Finset ℂ := F_idx.biUnion fun j ↦ (b.repr (w j)).support.image fun i ↦ b.repr (w j) i
  have hcoords_alg : ∀ c ∈ coords, IsAlgebraic ℚ c := by
    intro c hc
    obtain ⟨j, -, hc'⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc'
    exact isAlgebraic_iff_isIntegral.mpr
      (isIntegral_trans (R := ℚ) (A := K) (B := ℂ) _ (hcoord_alg j i).isIntegral)
  let K' : IntermediateField ℚ ℂ := K ⊔ IntermediateField.adjoin ℚ (coords : Set ℂ)
  have hfin_adj : FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ (coords : Set ℂ)) :=
    IntermediateField.finiteDimensional_adjoin fun c hc ↦
      (hcoords_alg c hc).isIntegral
  have hfin_K' : FiniteDimensional ℚ K' :=
    IntermediateField.finiteDimensional_sup K (IntermediateField.adjoin ℚ (coords : Set ℂ))
  let _ : NumberField K' := { to_finiteDimensional := hfin_K' }
  have hKK' : K ≤ K' := le_sup_left
  let _ : Algebra K K' := (IntermediateField.inclusion hKK').toRingHom.toAlgebra
  let _ : IsScalarTower K K' ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let φ : TensorProduct K K' A →ₐ[K] TensorProduct K ℂ A :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom K K' ℂ) (AlgHom.id K A)
  have hw_mem (j : F_idx) (i : (b.repr (w j.1)).support) : b.repr (w j.1) i.1 ∈ K' :=
    (le_sup_right : IntermediateField.adjoin ℚ (coords : Set ℂ) ≤ K')
      (IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j.1, j.2,
          Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩)))
  let w' (j : F_idx) : TensorProduct K K' A :=
    ∑ i ∈ (b.repr (w j.1)).support.attach,
      (⟨b.repr (w j.1) i.1, hw_mem j i⟩ : K') ⊗ₜ[K] bA i.1
  have hφ_w' (j : F_idx) : φ (w' j) = w j.1 := by
    rw [map_sum]
    have hsum : ∑ i ∈ (b.repr (w j.1)).support.attach,
        φ ((⟨b.repr (w j.1) i.1, hw_mem j i⟩ : K') ⊗ₜ[K] bA i.1) =
        ∑ i ∈ (b.repr (w j.1)).support, b.repr (w j.1) i • b i := by
      rw [← Finset.sum_attach (b.repr (w j.1)).support (fun i ↦ b.repr (w j.1) i • b i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hb_apply]
      change b.repr (w j.1) i.1 ⊗ₜ[K] bA i.1 = b.repr (w j.1) i.1 • ((1 : ℂ) ⊗ₜ[K] bA i.1)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsum]
    have := b.linearCombination_repr (w j.1)
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
  let J : Ideal (TensorProduct K K' A) := Ideal.span (Set.range w')
  refine ⟨K', inferInstance, hKK', inferInstance, inferInstance, J, fun _ ↦ rfl, ?_⟩
  rw [Ideal.map_span, ← Set.range_comp]
  have hrange_eq : Set.range (φ.toRingHom ∘ w') = w '' (F_idx : Set {j : ι // j ∉ S}) := by
    ext x
    simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.1, j.2, (hφ_w' j).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, hφ_w' ⟨j, hj⟩⟩
  rw [hrange_eq, hI_eq_span]

end IdealDescent

/-! ## Section 4: Faithfully flat descent of ideal equality and local principality along `K' ↪ ℂ` -/

section FaithfullyFlatIdealDescent

private def liftCoord {K L R : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] (f : L →ₗ[K] K) : TensorProduct K L R →ₗ[K] R :=
  TensorProduct.lift
    { toFun := fun l ↦ f l • (LinearMap.id : R →ₗ[K] R)
      map_add' := fun l₁ l₂ ↦ by ext r; simp [map_add, add_smul]
      map_smul' := fun c l ↦ by ext r; simp [map_smul, mul_smul] }

private lemma liftCoord_tmul {K L R : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] (f : L →ₗ[K] K) (l : L) (r : R) :
    liftCoord f (l ⊗ₜ[K] r) = f l • r := rfl

private lemma liftCoord_mul_includeRight {K L R : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] (f : L →ₗ[K] K) (x : TensorProduct K L R) (r : R) :
    liftCoord f (x * ((1 : L) ⊗ₜ[K] r)) = liftCoord f x * r := by
  refine TensorProduct.inductionOn x (fun l a ↦ ?_) (fun u v hu hv ↦ ?_)
  · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, liftCoord_tmul, liftCoord_tmul, smul_mul_assoc]
  · rw [add_mul, map_add, map_add, add_mul, hu, hv]

/-- Expand `L ⊗_K R` in a `K`-basis of `L`: every element `x ∈ L ⊗_K R` has `R`-valued
coordinates `coord i x ∈ R` such that `coord i (x * (1 ⊗ₜ r)) = coord i x * r`,
`coord none (1 ⊗ₜ r) = r`, and `x ∈ J · (L ⊗_K R) ↔ ∀ i, coord i x ∈ J`. -/
private theorem exists_basis_coords_tensor {K L R : Type*}
    [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R] :
    ∃ (coord : Option (Module.Basis.ofVectorSpaceIndex K L) → TensorProduct K L R →ₗ[K] R),
      (∀ (x : TensorProduct K L R) (r : R) (i),
        coord i (x * ((1 : L) ⊗ₜ[K] r)) = coord i x * r) ∧
      (∀ (r : R), coord none ((1 : L) ⊗ₜ[K] r) = r) ∧
      (∀ (J : Ideal R) (x : TensorProduct K L R),
        x ∈ J.map (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom →
        ∀ i, coord i x ∈ J) ∧
      (∀ (J : Ideal R) (x : TensorProduct K L R),
        (∀ i, coord i x ∈ J) →
        x ∈ J.map (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom) := by
  classical
  let bL := Module.Basis.ofVectorSpace K L
  let ι := Module.Basis.ofVectorSpaceIndex K L
  have h1_ne : (1 : L) ≠ 0 := one_ne_zero
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, bL.repr 1 i₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply h1_ne
    exact bL.repr.injective ((Finsupp.ext h).trans (map_zero _).symm)
  let c₀ : L →ₗ[K] K := (bL.repr 1 i₀)⁻¹ • bL.coord i₀
  have hc₀_one : c₀ 1 = 1 := by
    change (bL.repr 1 i₀)⁻¹ * bL.repr 1 i₀ = 1
    exact inv_mul_cancel₀ hi₀
  let coord : Option ι → TensorProduct K L R →ₗ[K] R
    | none => liftCoord c₀
    | some i => liftCoord (bL.coord i)
  have hmul (x : TensorProduct K L R) (r : R) (i : Option ι) :
      coord i (x * ((1 : L) ⊗ₜ[K] r)) = coord i x * r := by
    cases i with
    | none => exact liftCoord_mul_includeRight c₀ x r
    | some i => exact liftCoord_mul_includeRight (bL.coord i) x r
  have hmem_J (J : Ideal R) (x : TensorProduct K L R)
      (hx : x ∈ J.map (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom)
      (i : Option ι) : coord i x ∈ J := by
    rw [Ideal.map, Submodule.mem_span_set] at hx
    obtain ⟨c, hc_supp, rfl⟩ := hx
    rw [Finsupp.sum, map_sum]
    refine J.sum_mem fun y hy ↦ ?_
    obtain ⟨r, hr, rfl⟩ := hc_supp hy
    change coord i (c ((1 : L) ⊗ₜ[K] r) * ((1 : L) ⊗ₜ[K] r)) ∈ J
    rw [hmul]
    exact J.mul_mem_left _ hr
  have hmem_of_coords (J : Ideal R) (x : TensorProduct K L R) (hx : ∀ i : Option ι, coord i x ∈ J) :
      x ∈ J.map (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom := by
    have hrec : ∀ z : TensorProduct K L R,
        ∃ F : Finset ι, z = ∑ i ∈ F, (bL i ⊗ₜ[K] (1 : R)) * ((1 : L) ⊗ₜ[K] liftCoord (bL.coord i) z) := by
      intro z
      refine TensorProduct.inductionOn z (fun l r ↦ ?_) (fun u v hu hv ↦ ?_)
      · refine ⟨(bL.repr l).support, ?_⟩
        have hl : l = ∑ i ∈ (bL.repr l).support, bL.repr l i • bL i := by
          have := (bL.linearCombination_repr l).symm
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this
        conv_lhs => rw [hl, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (bL.repr l i • bL i) ⊗ₜ[K] r = (bL i ⊗ₜ[K] (1 : R)) * ((1 : L) ⊗ₜ[K] (bL.repr l i • r))
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.smul_tmul]
      · obtain ⟨Fu, hFu⟩ := hu
        obtain ⟨Fv, hFv⟩ := hv
        refine ⟨Fu ∪ Fv, ?_⟩
        have hzero_outside (z : TensorProduct K L R) (F : Finset ι)
            (hF : z = ∑ i ∈ F, (bL i ⊗ₜ[K] (1 : R)) * ((1 : L) ⊗ₜ[K] liftCoord (bL.coord i) z))
            (k : ι) (hk : k ∉ F) : liftCoord (bL.coord k) z = 0 := by
          rw [hF, map_sum]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [liftCoord_mul_includeRight]
          have hki : i ≠ k := fun heq ↦ hk (heq ▸ hi)
          have h0 : liftCoord (bL.coord k) (bL i ⊗ₜ[K] (1 : R)) = 0 := by
            rw [liftCoord_tmul]
            change bL.repr (bL i) k • (1 : R) = 0
            rw [bL.repr_self, Finsupp.single_apply, ite_eq_right (fun h ↦ absurd h hki), zero_smul]
          rw [h0, zero_mul]
        have hu' : u = ∑ i ∈ Fu ∪ Fv, (bL i ⊗ₜ[K] (1 : R)) * ((1 : L) ⊗ₜ[K] liftCoord (bL.coord i) u) := by
          conv_lhs => rw [hFu]
          exact Finset.sum_subset Finset.subset_union_left fun k _ hk ↦ by
            rw [hzero_outside u Fu hFu k hk, TensorProduct.tmul_zero, mul_zero]
        have hv' : v = ∑ i ∈ Fu ∪ Fv, (bL i ⊗ₜ[K] (1 : R)) * ((1 : L) ⊗ₜ[K] liftCoord (bL.coord i) v) := by
          conv_lhs => rw [hFv]
          exact Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ by
            rw [hzero_outside v Fv hFv k hk, TensorProduct.tmul_zero, mul_zero]
        conv_lhs => rw [hu', hv']
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_add, TensorProduct.tmul_add, mul_add]
    obtain ⟨F, hF⟩ := hrec x
    rw [hF]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hx (some i)))
  refine ⟨coord, hmul, fun r ↦ ?_, hmem_J, hmem_of_coords⟩
  change liftCoord c₀ ((1 : L) ⊗ₜ[K] r) = r
  rw [liftCoord_tmul, hc₀_one, one_smul]

/-- **Faithfully flat reflection of ideal equality along a field extension `K ↪ L`:**
for any `K`-algebra `R` and any two ideals `J₁, J₂ : Ideal R`, if `J₁` and `J₂` have the same
extension in `L ⊗_K R`, then `J₁ = J₂`. -/
theorem ideal_eq_of_tensor_eq {K L R : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] {J₁ J₂ : Ideal R}
    (heq : J₁.map (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom =
      J₂.map (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom) :
    J₁ = J₂ := by
  obtain ⟨coord, -, hone, hmem_J, -⟩ := exists_basis_coords_tensor (K := K) (L := L) (R := R)
  have hle {A B : Ideal R}
      (h : A.map (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom ≤
        B.map (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom) :
      A ≤ B := by
    intro r hr
    rw [← hone r]
    exact hmem_J B _ (h (Ideal.mem_map_of_mem _ hr)) none
  exact le_antisymm (hle heq.le) (hle heq.symm.le)

/-- **Faithfully flat descent of local principality along a field extension `K ↪ L`:**
if `R` is a Noetherian `K`-algebra and `J : Ideal R` has the property that its extension `J · (L ⊗_K R)`
is locally principal at every prime of `L ⊗_K R`, then for every prime `𝔭` of `R` there exist
`h ∉ 𝔭` and `g ∈ J` such that `J` is generated by `g` on the basic open `D(h)` (i.e., in
`Localization.Away h`). -/
theorem exists_principal_away_of_tensor_locally_principal
    {K L R : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [IsNoetherianRing R]
    (J : Ideal R)
    (hloc : ∀ (𝔔 : Ideal (TensorProduct K L R)) [𝔔.IsPrime],
      (Ideal.map (algebraMap (TensorProduct K L R) (Localization.AtPrime 𝔔))
        (J.map (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom)).IsPrincipal)
    (𝔭 : Ideal R) [𝔭.IsPrime] :
    ∃ (h : R), h ∉ 𝔭 ∧ ∃ g ∈ J,
      J.map (algebraMap R (Localization.Away h)) =
        Ideal.span {algebraMap R (Localization.Away h) g} := by
  classical
  let S := TensorProduct K L R
  let inclR : R →+* S := (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom
  obtain ⟨coord, hmul, hone, hmem_J, hmem_of_coords⟩ :=
    exists_basis_coords_tensor (K := K) (L := L) (R := R)
  -- Step 1: find a prime ideal `𝔔` of `S` lying over `𝔭`:
  let M : Submonoid S := 𝔭.primeCompl.map inclR.toMonoidHom
  have hdisj : Disjoint (𝔭.map inclR : Set S) (M : Set S) := by
    rw [Set.disjoint_left]
    rintro _ hmem ⟨r, hr, rfl⟩
    exact hr (hone r ▸ hmem_J 𝔭 _ hmem none)
  obtain ⟨𝔔, h𝔔_prime, h𝔭Q, -⟩ := Ideal.exists_le_prime_disjoint (𝔭.map inclR) M hdisj
  -- Helper: if `u ∈ S \ 𝔔` and `u * (1 ⊗ₜ x) = v * (1 ⊗ₜ g)`, then `∃ r ∉ 𝔭, ∃ t : R, r * x = t * g`:
  have hdescend_rel (u v : S) (hu : u ∉ 𝔔) (x g : R) (heq : u * inclR x = v * inclR g) :
      ∃ r : R, r ∉ 𝔭 ∧ ∃ t : R, r * x = t * g := by
    have hex_i : ∃ i, coord i u ∉ 𝔭 := by
      by_contra h
      push Not at h
      exact hu (h𝔭Q (hmem_of_coords 𝔭 u h))
    obtain ⟨i, hi⟩ := hex_i
    refine ⟨coord i u, hi, coord i v, ?_⟩
    have hc := congrArg (coord i) heq
    change coord i (u * ((1 : L) ⊗ₜ[K] x)) = coord i (v * ((1 : L) ⊗ₜ[K] g)) at hc
    rw [hmul, hmul] at hc
    exact hc
  -- Step 2: `J_𝔔` is principal, generated by some `a ∈ J_𝔔`:
  let S_𝔔 := Localization.AtPrime 𝔔
  let locQ : S →+* S_𝔔 := algebraMap S S_𝔔
  obtain ⟨a, ha⟩ := (hloc 𝔔).principal
  have ha_span : (J.map inclR).map locQ = Ideal.span {a} := ha
  have ha_mem : a ∈ (J.map inclR).map locQ := by
    rw [ha_span]; exact Ideal.subset_span (Set.mem_singleton a)
  have hJ_map : (J.map inclR).map locQ = J.map (locQ.comp inclR) := Ideal.map_map inclR locQ
  rw [hJ_map, Ideal.map, Submodule.mem_span_set] at ha_mem
  obtain ⟨c, hc_supp, ha_eq⟩ := ha_mem
  have hex_g (y : c.support) : ∃ g ∈ J, locQ (inclR g) = y.1 := hc_supp y.2
  choose g hgJ hg_eq using hex_g
  have hex_d (y : c.support) : ∃ d : S_𝔔, locQ (inclR (g y)) = d * a := by
    have hmem : locQ (inclR (g y)) ∈ Ideal.span {a} := by
      rw [← ha_span, hJ_map]
      exact Ideal.mem_map_of_mem _ (hgJ y)
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨d, by rw [hd, mul_comm]⟩
  choose d hd using hex_d
  have hsum_a : a = (∑ y ∈ c.support.attach, c y.1 * d y) * a := by
    conv_lhs => rw [← ha_eq, Finsupp.sum]
    rw [Finset.sum_mul, ← Finset.sum_attach c.support]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change c y.1 * y.1 = c y.1 * d y * a
    rw [← hg_eq y, hd y, mul_assoc]
  obtain ⟨G, hG⟩ := (isNoetherianRing_iff_ideal_fg R).mp ‹IsNoetherianRing R› J
  obtain ⟨g₀, hg₀J, hgen_Q⟩ : ∃ g₀ ∈ J, (J.map inclR).map locQ = Ideal.span {locQ (inclR g₀)} := by
    by_cases hu : IsUnit (∑ y ∈ c.support.attach, c y.1 * d y)
    · have hex_y : ∃ y ∈ c.support.attach, IsUnit (c y.1 * d y) := by
        by_contra h
        push Not at h
        have hmem_max : ∑ y ∈ c.support.attach, c y.1 * d y ∈ IsLocalRing.maximalIdeal S_𝔔 :=
          Ideal.sum_mem _ fun y hy ↦ (IsLocalRing.mem_maximalIdeal _).mpr (h y hy)
        exact (IsLocalRing.mem_maximalIdeal _).mp hmem_max hu
      obtain ⟨y₀, -, hy₀_unit⟩ := hex_y
      have hd₀_unit : IsUnit (d y₀) := isUnit_of_mul_isUnit_right hy₀_unit
      refine ⟨g y₀, hgJ y₀, ?_⟩
      rw [ha_span, hd y₀]
      refine le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      · change a ∈ Ideal.span {d y₀ * a}
        rw [Ideal.mem_span_singleton]
        refine ⟨(hd₀_unit.unit⁻¹ : S_𝔔ˣ), ?_⟩
        rw [mul_comm, ← mul_assoc, hd₀_unit.val_inv_mul, one_mul]
      · change d y₀ * a ∈ Ideal.span {a}
        exact Ideal.mem_span_singleton.mpr ⟨d y₀, mul_comm _ _⟩
    · have h1_unit : IsUnit (1 - ∑ y ∈ c.support.attach, c y.1 * d y) := by
        have hmem : ∑ y ∈ c.support.attach, c y.1 * d y ∈ IsLocalRing.maximalIdeal S_𝔔 :=
          (IsLocalRing.mem_maximalIdeal _).mpr hu
        by_contra hnot
        have hmem2 : 1 - ∑ y ∈ c.support.attach, c y.1 * d y ∈ IsLocalRing.maximalIdeal S_𝔔 :=
          (IsLocalRing.mem_maximalIdeal _).mpr hnot
        have h1 : (1 : S_𝔔) ∈ IsLocalRing.maximalIdeal S_𝔔 := by
          simpa using (IsLocalRing.maximalIdeal S_𝔔).add_mem hmem hmem2
        exact (IsLocalRing.mem_maximalIdeal _).mp h1 isUnit_one
      have ha0 : a = 0 := by
        have h0 : (1 - ∑ y ∈ c.support.attach, c y.1 * d y) * a = 0 := by
          rw [sub_mul, one_mul, ← hsum_a, sub_self]
        exact (h1_unit.mul_right_eq_zero).mp h0
      refine ⟨0, J.zero_mem, ?_⟩
      rw [ha_span, ha0, map_zero, map_zero]
  -- Step 3: For each generator `x ∈ G`, descend `locQ (inclR x) ∈ Ideal.span {locQ (inclR g₀)}` to `R`!
  have hex_rel (x : G) : ∃ r : R, r ∉ 𝔭 ∧ ∃ t : R, r * x.1 = t * g₀ := by
    have hmem : locQ (inclR x.1) ∈ Ideal.span {locQ (inclR g₀)} := by
      rw [← hgen_Q, hJ_map]
      exact Ideal.mem_map_of_mem _ (hG ▸ Ideal.subset_span x.2)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    obtain ⟨⟨v, u_sub⟩, hvu⟩ := IsLocalization.surj 𝔔.primeCompl q
    have hloc_eq : locQ (u_sub.1 * inclR x.1) = locQ (v * inclR g₀) := by
      rw [map_mul, map_mul, hq]
      calc locQ u_sub.1 * (locQ (inclR g₀) * q)
          = (q * locQ u_sub.1) * locQ (inclR g₀) := by ring
        _ = locQ v * locQ (inclR g₀) := by rw [hvu]
    obtain ⟨w_sub, hw⟩ := (IsLocalization.eq_iff_exists 𝔔.primeCompl S_𝔔).mp hloc_eq
    have hwu_not : w_sub.1 * u_sub.1 ∉ 𝔔 := fun hm ↦
      (h𝔔_prime.mem_or_mem hm).elim w_sub.2 u_sub.2
    exact hdescend_rel (w_sub.1 * u_sub.1) (w_sub.1 * v) hwu_not x.1 g₀
      (by simpa only [mul_assoc] using hw)
  choose r hr_not t hrt using hex_rel
  let h : R := ∏ x ∈ G.attach, r x
  have hh_not : h ∉ 𝔭 := by
    have hprime : 𝔭.IsPrime := inferInstance
    intro hm
    obtain ⟨x, -, hx⟩ := hprime.prod_mem_iff.mp hm
    exact hr_not x hx
  refine ⟨h, hh_not, g₀, hg₀J, le_antisymm ?_ ?_⟩
  · rw [← hG, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    let x' : G := ⟨x, hx⟩
    have hr_dvd_h : r x' ∣ h := Finset.dvd_prod_of_mem r (Finset.mem_attach G x')
    have hr_unit : IsUnit (algebraMap R (Localization.Away h) (r x')) :=
      isUnit_of_dvd_unit (map_dvd _ hr_dvd_h)
        (IsLocalization.Away.algebraMap_isUnit h)
    have heq_loc : algebraMap R (Localization.Away h) (r x') *
        algebraMap R (Localization.Away h) x =
        algebraMap R (Localization.Away h) (t x') *
        algebraMap R (Localization.Away h) g₀ := by
      rw [← map_mul, ← map_mul, hrt x']
    change algebraMap R (Localization.Away h) x ∈ Ideal.span {algebraMap R (Localization.Away h) g₀}
    rw [Ideal.mem_span_singleton]
    refine ⟨(hr_unit.unit⁻¹ : (Localization.Away h)ˣ) * algebraMap R (Localization.Away h) (t x'), ?_⟩
    calc algebraMap R (Localization.Away h) x
        = (hr_unit.unit⁻¹ : (Localization.Away h)ˣ) *
            (algebraMap R (Localization.Away h) (r x') * algebraMap R (Localization.Away h) x) := by
            rw [← mul_assoc, hr_unit.val_inv_mul, one_mul]
      _ = (hr_unit.unit⁻¹ : (Localization.Away h)ˣ) *
            (algebraMap R (Localization.Away h) (t x') * algebraMap R (Localization.Away h) g₀) := by
            rw [heq_loc]
      _ = algebraMap R (Localization.Away h) g₀ *
            ((hr_unit.unit⁻¹ : (Localization.Away h)ˣ) * algebraMap R (Localization.Away h) (t x')) := by
            ring
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ hg₀J

end FaithfullyFlatIdealDescent

end New
