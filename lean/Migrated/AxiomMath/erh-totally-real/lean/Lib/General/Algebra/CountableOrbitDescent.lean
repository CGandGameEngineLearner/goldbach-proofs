import Lib.Base

/-!
# Subspaces with a countable orbit under the automorphisms of the complex numbers

Let `K` be a countable field with a map to `ℂ`. A complex number that is transcendental over `K`
has an uncountable orbit under the `K`-automorphisms of `ℂ`. Hence, if a family of objects indexed
by the automorphisms takes countably many values, every complex number fixed by the automorphisms
that do not move the object is algebraic over `K`. A subspace of a space of finitely supported
coordinate vectors that is stable under such a set of automorphisms, acting on the coordinates, is
spanned by its vectors with coordinates in the fixed field.

## Main results

* `New.CountableOrbit.exists_algEquiv_apply_eq`: two complex numbers transcendental over `K` are
  conjugate under a `K`-automorphism of `ℂ`.
* `New.CountableOrbit.not_countable_range_apply`: the orbit of a transcendental number is
  uncountable.
* `New.CountableOrbit.isAlgebraic_of_countable_range`: a number whose conjugates are determined
  by the values of a map with countable range is algebraic.
* `New.CountableOrbit.mem_range_of_forall_apply_eq`: a number fixed by every `K`-automorphism of
  `ℂ` lies in `K`.
* `New.CountableOrbit.span_rational_eq`: a stable subspace is spanned by its rational vectors.

## Relation to the literature

Known. The first two statements are the standard consequence of Steinitz's theorem (an isomorphism
of subfields extends to an automorphism of an algebraically closed field when the transcendence
degrees agree). The last is the descent of subspaces along a field extension whose automorphisms
have the small field as fixed field (Bourbaki, *Algèbre*, Chapitre V, §10, Proposition 6; Borel,
*Linear Algebraic Groups*, AG.14.2).
-/

open Cardinal

noncomputable section

namespace New.CountableOrbit

section Automorphisms

variable {K : Type} [Field K] [Algebra K ℂ] [Countable K]

/-- Two complex numbers that are transcendental over a countable field `K` are conjugate under a
`K`-automorphism of `ℂ`. -/
theorem exists_algEquiv_apply_eq {t s : ℂ} (ht : Transcendental K t) (hs : Transcendental K s) :
    ∃ τ : ℂ ≃ₐ[K] ℂ, τ t = s := by
  classical
  -- transcendence bases of `ℂ` over `K` through `t` and through `s`
  obtain ⟨S, hS, bS⟩ := exists_isTranscendenceBasis_superset (R := K) (s := {t})
    ((algebraicIndependent_singleton_iff (⟨t, rfl⟩ : ({t} : Set ℂ))).2 ht)
  obtain ⟨S', hS', bS'⟩ := exists_isTranscendenceBasis_superset (R := K) (s := {s})
    ((algebraicIndependent_singleton_iff (⟨s, rfl⟩ : ({s} : Set ℂ))).2 hs)
  have hK : #K ≤ ℵ₀ := mk_le_aleph0
  have hC : ℵ₀ < #ℂ := by
    rw [mk_complex]
    exact aleph0_lt_continuum
  -- both have the cardinality of `ℂ`
  have c₁ : #ℂ = #S :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ bS hK hC
  have c₂ : #ℂ = #S' :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ bS' hK hC
  obtain ⟨e₁⟩ := Cardinal.eq.1 (c₁.symm.trans c₂)
  let t' : S := ⟨t, hS rfl⟩
  let s' : S' := ⟨s, hS' rfl⟩
  -- a bijection of the bases that sends `t` to `s`
  let e : S ≃ S' := e₁.trans (Equiv.swap (e₁ t') s')
  have he : e t' = s' := by simp [e]
  -- the isomorphism of the polynomial subalgebras and its extension to `ℂ`
  let f : Algebra.adjoin K (Set.range ((↑) : S → ℂ)) ≃ₐ[K]
      Algebra.adjoin K (Set.range ((↑) : S' → ℂ)) :=
    bS.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv K e).trans bS'.1.aevalEquiv)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ bS
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ bS'
  let τ₀ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ f.toRingEquiv
  have hτ (a : Algebra.adjoin K (Set.range ((↑) : S → ℂ))) : τ₀ (a : ℂ) = (f a : ℂ) :=
    IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ f.toRingEquiv a
  have hX (i : S) : (bS.1.aevalEquiv (MvPolynomial.X i) : ℂ) = i := by
    rw [AlgebraicIndependent.aevalEquiv_apply_coe, MvPolynomial.aeval_X]
  have hX' (i : S') : (bS'.1.aevalEquiv (MvPolynomial.X i) : ℂ) = i := by
    rw [AlgebraicIndependent.aevalEquiv_apply_coe, MvPolynomial.aeval_X]
  have hf (i : S) : (f (bS.1.aevalEquiv (MvPolynomial.X i)) : ℂ) = e i := by
    simp only [f, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X]
    exact hX' (e i)
  refine ⟨AlgEquiv.ofRingEquiv (f := τ₀) fun c ↦ ?_, ?_⟩
  · have h := hτ (algebraMap K _ c)
    rw [AlgEquiv.commutes] at h
    exact h
  · have h := hτ (bS.1.aevalEquiv (MvPolynomial.X t'))
    rw [hX t', hf t', he] at h
    exact h

/-- The orbit of a complex number transcendental over a countable field `K`, under the
`K`-automorphisms of `ℂ`, is uncountable. -/
theorem not_countable_range_apply {t : ℂ} (ht : Transcendental K t) :
    ¬(Set.range fun τ : ℂ ≃ₐ[K] ℂ ↦ τ t).Countable := by
  intro h
  have halg : {x : ℂ | IsAlgebraic K x}.Countable := Algebraic.countable K ℂ
  refine not_countable_complex ((halg.union h).mono fun s _ ↦ ?_)
  by_cases hs : IsAlgebraic K s
  · exact Or.inl hs
  · exact Or.inr (exists_algEquiv_apply_eq ht hs)

/-- Let `Φ` be a map on the `K`-automorphisms of `ℂ` with countable range, and `x` a complex number
whose conjugate `τ x` depends only on `Φ τ`. Then `x` is algebraic over `K`. -/
theorem isAlgebraic_of_countable_range {α : Type*} (Φ : (ℂ ≃ₐ[K] ℂ) → α)
    (hΦ : (Set.range Φ).Countable) {x : ℂ}
    (hx : ∀ τ τ' : ℂ ≃ₐ[K] ℂ, Φ τ = Φ τ' → τ x = τ' x) : IsAlgebraic K x := by
  by_contra ht
  refine not_countable_range_apply (K := K) ht ?_
  -- the orbit of `x` is the image of the range of `Φ`
  refine (hΦ.image fun a ↦ Function.invFun Φ a x).mono ?_
  rintro _ ⟨τ, rfl⟩
  exact ⟨Φ τ, ⟨τ, rfl⟩, hx _ _ (Function.invFun_eq ⟨τ, rfl⟩)⟩

omit [Countable K] in
/-- An automorphism of the algebraic closure of `K` in `ℂ` extends to an automorphism of `ℂ`. -/
theorem exists_algEquiv_extending (σ₀ : algebraicClosure K ℂ ≃ₐ[K] algebraicClosure K ℂ) :
    ∃ τ : ℂ ≃ₐ[K] ℂ, ∀ c : algebraicClosure K ℂ, τ (c : ℂ) = (σ₀ c : ℂ) := by
  classical
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' (algebraicClosure K ℂ) ℂ
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  -- the automorphism of the polynomial subalgebra acting on the coefficients
  let e : Algebra.adjoin (algebraicClosure K ℂ) (Set.range v) ≃+*
      Algebra.adjoin (algebraicClosure K ℂ) (Set.range v) :=
    hv.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv ι σ₀.toRingEquiv).trans hv.1.aevalEquiv.toRingEquiv)
  let τ₀ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ e
  have hτ (a : Algebra.adjoin (algebraicClosure K ℂ) (Set.range v)) : τ₀ (a : ℂ) = (e a : ℂ) :=
    IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e a
  have he (c : algebraicClosure K ℂ) :
      e (algebraMap _ _ c) = algebraMap _ _ (σ₀ c) := by
    have h1 : hv.1.aevalEquiv.symm (algebraMap _ _ c) = MvPolynomial.C c := by
      rw [AlgEquiv.symm_apply_eq, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    change hv.1.aevalEquiv ((MvPolynomial.mapEquiv ι σ₀.toRingEquiv)
      (hv.1.aevalEquiv.symm (algebraMap _ _ c))) = _
    rw [h1, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq,
      AlgEquiv.commutes]
    rfl
  have key (c : algebraicClosure K ℂ) : τ₀ (c : ℂ) = (σ₀ c : ℂ) := by
    have h := hτ (algebraMap _ _ c)
    rw [he] at h
    exact h
  refine ⟨AlgEquiv.ofRingEquiv (f := τ₀) fun c ↦ ?_, key⟩
  have h := key (algebraMap K (algebraicClosure K ℂ) c)
  rw [AlgEquiv.commutes] at h
  exact h

/-- A complex number fixed by every `K`-automorphism of `ℂ` lies in the image of `K`. -/
theorem mem_range_of_forall_apply_eq {x : ℂ} (hx : ∀ τ : ℂ ≃ₐ[K] ℂ, τ x = x) :
    x ∈ (algebraMap K ℂ).range := by
  have halg : IsAlgebraic K x :=
    isAlgebraic_of_countable_range (fun _ : ℂ ≃ₐ[K] ℂ ↦ ()) (Set.to_countable _)
      fun τ τ' _ ↦ (hx τ).trans (hx τ').symm
  by_contra hmem
  have hint : IsIntegral K x := halg.isIntegral
  have : CharZero K := (algebraMap K ℂ).charZero
  -- another root of the minimal polynomial
  have hdeg : 2 ≤ (minpoly K x).natDegree := by
    by_contra h
    have h1 : (minpoly K x).natDegree = 1 := by
      have := minpoly.natDegree_pos hint
      omega
    exact hmem (minpoly.mem_range_of_degree_eq_one K x
      (by rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), h1]; rfl))
  have hsep : (minpoly K x).Separable := (minpoly.irreducible hint).separable
  have hsplit := IsAlgClosed.splits ((minpoly K x).map (algebraMap K ℂ))
  have hcard : ((minpoly K x).map (algebraMap K ℂ)).roots.toFinset.card =
      (minpoly K x).natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep.map),
      ← Polynomial.natDegree_map (algebraMap K ℂ)]
    exact (Polynomial.splits_iff_card_roots.1 hsplit)
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ ((minpoly K x).map (algebraMap K ℂ)).roots.toFinset, y ≠ x := by
    by_contra hall
    push Not at hall
    have hle : ((minpoly K x).map (algebraMap K ℂ)).roots.toFinset ⊆ {x} :=
      fun y hy ↦ Finset.mem_singleton.2 (hall y hy)
    have := Finset.card_le_card hle
    rw [hcard, Finset.card_singleton] at this
    omega
  have hy0 : Polynomial.aeval y (minpoly K x) = 0 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint)),
      Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hy
    exact hy
  have hyalg : IsAlgebraic K y := ⟨minpoly K x, minpoly.ne_zero hint, hy0⟩
  -- conjugate `y` to `x` inside the algebraic closure, then extend
  let x' : algebraicClosure K ℂ := ⟨x, mem_algebraicClosure_iff.2 halg⟩
  let y' : algebraicClosure K ℂ := ⟨y, mem_algebraicClosure_iff.2 hyalg⟩
  have hx'alg : IsAlgebraic K x' := (algebraicClosure.isAlgebraic K ℂ).isAlgebraic x'
  have hev : Polynomial.aeval y' (minpoly K x') = 0 := by
    have hmin : minpoly K x' = minpoly K x :=
      (minpoly.algebraMap_eq (algebraMap (algebraicClosure K ℂ) ℂ).injective x').symm
    rw [hmin]
    apply (algebraMap (algebraicClosure K ℂ) ℂ).injective
    rw [← Polynomial.aeval_algebraMap_apply, map_zero]
    exact hy0
  obtain ⟨σ₀, hσ₀⟩ := minpoly.exists_algEquiv_of_root hx'alg hev
  obtain ⟨τ, hτ⟩ := exists_algEquiv_extending σ₀
  have h1 := hτ y'
  rw [hσ₀] at h1
  have h2 := hx τ
  -- `τ y = x` and `τ x = x` give `y = x`
  exact hyx (τ.injective (h1.trans h2.symm))

end Automorphisms

section Span

variable {Ω ι : Type*} [Field Ω]

/-- Let `H` be a set of automorphisms of a field `Ω` whose common fixed elements lie in the subfield
`F`, and let `W` be a subspace of the finitely supported vectors over `Ω` that is stable under the
elements of `H` acting on the coordinates. Then `W` is spanned by its vectors with coordinates in
`F`. -/
theorem span_rational_eq (F : Subfield Ω) (H : Set (Ω ≃+* Ω))
    (hH : ∀ x : Ω, (∀ τ ∈ H, τ x = x) → x ∈ F) (W : Submodule Ω (ι →₀ Ω))
    (hW : ∀ τ ∈ H, ∀ w ∈ W, Finsupp.mapRange τ (map_zero τ) w ∈ W) :
    Submodule.span Ω {w : ι →₀ Ω | w ∈ W ∧ ∀ i, w i ∈ F} = W := by
  classical
  refine le_antisymm (Submodule.span_le.2 fun w hw ↦ hw.1) ?_
  -- strong induction on the size of the support
  suffices h : ∀ (n : ℕ) (w : ι →₀ Ω), w ∈ W → w.support.card ≤ n →
      w ∈ Submodule.span Ω {w : ι →₀ Ω | w ∈ W ∧ ∀ i, w i ∈ F} from
    fun w hw ↦ h _ w hw le_rfl
  intro n
  induction n with
  | zero =>
    intro w _ hn
    have : w = 0 := by simpa using hn
    rw [this]
    exact zero_mem _
  | succ n ih =>
    intro w hw hn
    by_cases hw0 : w = 0
    · rw [hw0]
      exact zero_mem _
    -- a nonzero vector of `W` with support inside that of `w`, of minimal support
    have hne : ∃ m : ℕ, ∃ v ∈ W, v ≠ 0 ∧ v.support ⊆ w.support ∧ v.support.card = m :=
      ⟨_, w, hw, hw0, subset_rfl, rfl⟩
    obtain ⟨v, hvW, hv0, hvs, hvm⟩ := Nat.find_spec hne
    have hmin (u : ι →₀ Ω) (hu : u ∈ W) (hus : u.support ⊆ w.support)
        (hlt : u.support.card < v.support.card) : u = 0 := by
      by_contra hu0
      exact Nat.find_min hne (hvm ▸ hlt) ⟨u, hu, hu0, hus, rfl⟩
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.2 hv0
    have hvi : v i₀ ≠ 0 := Finsupp.mem_support_iff.1 hi₀
    -- normalise the coordinate `i₀` to `1`
    let v₁ : ι →₀ Ω := (v i₀)⁻¹ • v
    have hv₁W : v₁ ∈ W := W.smul_mem _ hvW
    have hv₁s : v₁.support = v.support := Finsupp.support_smul_eq (inv_ne_zero hvi)
    have hv₁i : v₁ i₀ = 1 := by simp [v₁, hvi]
    -- `v₁` has coordinates in `F`
    have hv₁F : ∀ i, v₁ i ∈ F := by
      intro i
      refine hH _ fun τ hτ ↦ ?_
      have hd : Finsupp.mapRange τ (map_zero τ) v₁ - v₁ = 0 := by
        refine hmin _ (W.sub_mem (hW τ hτ v₁ hv₁W) hv₁W) ?_ ?_
        · intro j hj
          refine hvs (hv₁s ▸ ?_)
          by_contra hjs
          rw [Finsupp.notMem_support_iff] at hjs
          simp [hjs] at hj
        · refine Finset.card_lt_card ⟨?_, fun h ↦ ?_⟩
          · intro j hj
            rw [← hv₁s]
            by_contra hjs
            rw [Finsupp.notMem_support_iff] at hjs
            simp [hjs] at hj
          · have := h hi₀
            simp [hv₁i] at this
      have := congrArg (fun u : ι →₀ Ω ↦ u i) hd
      simpa [sub_eq_zero] using this
    -- subtract the multiple of `v₁` that kills the coordinate `i₀` of `w`
    have hmem : v₁ ∈ Submodule.span Ω {w : ι →₀ Ω | w ∈ W ∧ ∀ i, w i ∈ F} :=
      Submodule.subset_span ⟨hv₁W, hv₁F⟩
    have hi₀w : i₀ ∈ w.support := hvs hi₀
    have hsub : (w - w i₀ • v₁).support ⊆ w.support.erase i₀ := by
      intro j hj
      rw [Finset.mem_erase]
      refine ⟨fun hji ↦ ?_, ?_⟩
      · subst hji
        simp [hv₁i] at hj
      · by_contra hjs
        rw [Finsupp.notMem_support_iff] at hjs
        have hjv : v₁ j = 0 := by
          rw [← Finsupp.notMem_support_iff, hv₁s]
          exact fun h ↦ (Finsupp.mem_support_iff.1 (hvs h)) hjs
        simp [hjs, hjv] at hj
    have hcard : (w - w i₀ • v₁).support.card ≤ n := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hi₀w] at h1
      omega
    have h2 := ih _ (W.sub_mem hw (W.smul_mem _ hv₁W)) hcard
    have : w = (w - w i₀ • v₁) + w i₀ • v₁ := by abel
    rw [this]
    exact add_mem h2 (Submodule.smul_mem _ _ hmem)

end Span

end New.CountableOrbit
