import Mathlib

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- In characteristic `p`, every algebraic element `x` has a `p ^ k`-th power separable over `F`. -/
lemma exists_sep_pow {p : ℕ} [Fact p.Prime] {F B : Type} [Field F] [CharP F p]
    [Field B] [Algebra F B] {x : B} (hx : IsAlgebraic F x) :
    ∃ k : ℕ, IsSeparable F (x ^ (p ^ k)) := by
  have hp : p.Prime := Fact.out
  have hmain : ∀ (n : ℕ) (y : B), IsAlgebraic F y → (minpoly F y).natDegree = n →
      ∃ k : ℕ, IsSeparable F (y ^ (p ^ k)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hy hdeg
      let P := minpoly F y
      have hP_irr : Irreducible P := minpoly.irreducible hy.isIntegral
      have hP_ne : P ≠ 0 := hP_irr.ne_zero
      by_cases hder : P.derivative = 0
      · -- Every nonzero coeff sits at a multiple of `p`, so `y ^ p` satisfies a smaller-degree poly!
        have hcoeff0 : ∀ i : ℕ, ¬ p ∣ i → P.coeff i = 0 := fun i hi => by
          have hd : P.derivative.coeff (i - 1) = 0 := by rw [hder]; simp
          have hi_pos : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (fun h0 => hi (h0 ▸ dvd_zero p))
          rw [Polynomial.coeff_derivative, show i - 1 + 1 = i by omega] at hd
          have hcast_ne : ((i - 1 : ℕ) : F) + 1 ≠ 0 := by
            have he : ((i - 1 : ℕ) : F) + 1 = (i : F) := by
              rw [show ((i - 1 : ℕ) : F) + 1 = ((i - 1 + 1 : ℕ) : F) by simp,
                show i - 1 + 1 = i by omega]
            rw [he]; exact fun hc => hi ((CharP.cast_eq_zero_iff F p i).mp hc)
          exact (mul_eq_zero.mp hd).resolve_right hcast_ne
        let Q : Polynomial F :=
          ∑ j ∈ Finset.range (P.natDegree / p + 1), Polynomial.C (P.coeff (p * j)) * Polynomial.X ^ j
        have hQ_eval : Polynomial.aeval (y ^ p) Q = 0 := by
          have h0 : Polynomial.aeval y P = 0 := minpoly.aeval F y
          rw [Polynomial.aeval_eq_sum_range] at h0
          rw [← h0, show Q = ∑ j ∈ Finset.range (P.natDegree / p + 1),
            Polynomial.C (P.coeff (p * j)) * Polynomial.X ^ j from rfl, map_sum]
          symm
          have hsum_filt : ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i • y ^ i =
              ∑ i ∈ (Finset.range (P.natDegree + 1)).filter (fun i => p ∣ i), P.coeff i • y ^ i := by
            rw [Finset.sum_filter_of_ne]
            intro i _ hi; by_contra hnd; exact hi (by simp [hcoeff0 i hnd])
          rw [hsum_filt]
          refine Finset.sum_nbij' (fun i => i / p) (fun j => p * j) ?_ ?_ ?_ ?_ ?_
          · intro i hi
            have ⟨hir, hdvd⟩ := Finset.mem_filter.mp hi
            rw [Finset.mem_range] at hir ⊢
            have : i / p ≤ P.natDegree / p := Nat.div_le_div_right (by omega)
            omega
          · intro j hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right p j⟩
            rw [Finset.mem_range] at hj
            have : p * j ≤ P.natDegree := by
              have h1 : j ≤ P.natDegree / p := by omega
              exact (Nat.mul_le_mul_left p h1).trans (Nat.mul_div_le P.natDegree p)
            omega
          · intro i hi; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2
          · intro j _; exact Nat.mul_div_cancel_left j hp.pos
          · intro i hi
            have hdvd := (Finset.mem_filter.mp hi).2
            rw [Algebra.smul_def, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
              ← pow_mul, Nat.mul_div_cancel' hdvd]
        have hQ_ne : Q ≠ 0 := by
          intro hQ0
          have hdeg_dvd : p ∣ P.natDegree := by
            by_contra hnd
            exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne (hcoeff0 P.natDegree hnd)
          have hj_lt : P.natDegree / p ∈ Finset.range (P.natDegree / p + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_self _)
          have hcoeff := congrArg (fun f : Polynomial F => f.coeff (P.natDegree / p)) hQ0
          have : Q.coeff (P.natDegree / p) = P.coeff (p * (P.natDegree / p)) := by
            have hlin : Q.coeff (P.natDegree / p) =
                ∑ j ∈ Finset.range (P.natDegree / p + 1),
                  (Polynomial.C (P.coeff (p * j)) * Polynomial.X ^ j).coeff (P.natDegree / p) :=
              map_sum (Polynomial.lcoeff F (P.natDegree / p)) _ _
            rw [hlin, Finset.sum_eq_single (P.natDegree / p)]
            · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            · intro j _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
            · intro h; exact (h hj_lt).elim
          rw [this, Nat.mul_div_cancel' hdeg_dvd] at hcoeff
          exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne (by simpa using hcoeff)
        have hQ_deg : Q.natDegree ≤ P.natDegree / p :=
          Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => by
            have hj_le : j ≤ P.natDegree / p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hj_le
        have hP_pos : 0 < P.natDegree := hP_irr.natDegree_pos
        have hlt : Q.natDegree < n := by
          rw [← hdeg]
          exact lt_of_le_of_lt hQ_deg (Nat.div_lt_self hP_pos hp.one_lt)
        have hy_p_alg : IsAlgebraic F (y ^ p) := ⟨Q, hQ_ne, hQ_eval⟩
        have hmin_le : (minpoly F (y ^ p)).natDegree ≤ Q.natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd F (y ^ p) hQ_eval) hQ_ne
        obtain ⟨k, hk⟩ := ih (minpoly F (y ^ p)).natDegree (lt_of_le_of_lt hmin_le hlt)
          (y ^ p) hy_p_alg rfl
        refine ⟨k + 1, ?_⟩
        rw [pow_succ', pow_mul]
        exact hk
      · refine ⟨0, ?_⟩
        rw [pow_zero, pow_one]
        change (minpoly F y).Separable
        exact (Polynomial.separable_iff_derivative_ne_zero hP_irr).mpr hder
  exact hmain (minpoly F x).natDegree x hx rfl

private lemma isSeparable_normalClosure_of_set
    {F B : Type} [Field F] [Field B] [Algebra F B] [IsAlgClosure F B]
    (S_sep : Finset B) (hS : ∀ z ∈ S_sep, IsSeparable F z) :
    ∃ K_σ : IntermediateField F B,
      FiniteDimensional F K_σ ∧ IsGalois F K_σ ∧
      (∀ x : K_σ, IsSeparable F x.1) ∧ (∀ z ∈ S_sep, z ∈ K_σ) := by
  classical
  let P_all : Polynomial F := ∏ z ∈ S_sep, minpoly F z
  have hP_ne : P_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ =>
    minpoly.ne_zero (Algebra.IsIntegral.isIntegral z)
  let S_all : Finset B := ((P_all.map (algebraMap F B)).roots).toFinset
  let K_σ : IntermediateField F B := IntermediateField.adjoin F (S_all : Set B)
  have hP_map_ne : P_all.map (algebraMap F B) ≠ 0 :=
    Polynomial.map_ne_zero hP_ne
  have hmem_S_all : ∀ w : B, w ∈ S_all ↔ Polynomial.aeval w P_all = 0 := fun w => by
    simp only [S_all, Multiset.mem_toFinset, Polynomial.mem_roots hP_map_ne,
      Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
  have hsep_all : ∀ w ∈ S_all, IsSeparable F w := fun w hw => by
    have h0 : Polynomial.aeval w P_all = 0 := (hmem_S_all w).mp hw
    rw [map_prod] at h0
    obtain ⟨z, hz, hwz⟩ := Finset.prod_eq_zero_iff.mp h0
    have hirr : Irreducible (minpoly F z) := minpoly.irreducible (Algebra.IsIntegral.isIntegral z)
    have hmon : (minpoly F z).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral z)
    have hmin_eq : minpoly F w = minpoly F z :=
      (minpoly.eq_of_irreducible_of_monic hirr hwz hmon).symm
    change (minpoly F w).Separable
    rw [hmin_eq]
    exact hS z hz
  haveI : FiniteDimensional F K_σ :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  haveI : Algebra.IsSeparable F K_σ :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable (F := F) (E := B)).mpr
      (fun w hw => hsep_all w (Finset.mem_coe.mp hw))
  haveI : IsAlgClosed B := IsAlgClosure.isAlgClosed F
  have hsplits_B : (P_all.map (algebraMap F B)).Splits := IsAlgClosed.splits _
  have hSF : Polynomial.IsSplittingField F K_σ P_all := by
    refine ⟨?_, ?_⟩
    · have hmon : P_all.Monic := Polynomial.monic_prod_of_monic _ _ fun z _ =>
        minpoly.monic (Algebra.IsIntegral.isIntegral z)
      let pK : Polynomial K_σ := P_all.map (algebraMap F K_σ)
      have hmap_eq : pK.map K_σ.val.toRingHom = P_all.map (algebraMap F B) := by
        dsimp only [pK]; rw [Polynomial.map_map]; congr 1
      have hroots_in : ∀ r ∈ (P_all.map (algebraMap F B)).roots, r ∈ K_σ := fun r hr =>
        IntermediateField.subset_adjoin F _ (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr hr))
      have hprod_B : P_all.map (algebraMap F B) =
          ((P_all.map (algebraMap F B)).roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
        have hlc : (P_all.map (algebraMap F B)).leadingCoeff = 1 := (hmon.map (algebraMap F B)).leadingCoeff
        simpa [hlc] using hsplits_B.eq_prod_roots
      let rK : Multiset K_σ := (P_all.map (algebraMap F B)).roots.pmap
        (fun a ha => (⟨a, hroots_in a ha⟩ : K_σ)) (fun _ h => h)
      have hpK_eq : pK = (rK.map fun a => Polynomial.X - Polynomial.C a).prod := by
        apply Polynomial.map_injective K_σ.val.toRingHom K_σ.val.injective
        rw [hmap_eq, hprod_B, Polynomial.map_multiset_prod, Multiset.map_map]
        congr 1
        dsimp only [rK]
        rw [Multiset.map_pmap]
        have hfun : (fun (a : B) (h : a ∈ (P_all.map (algebraMap F B)).roots) =>
            (Polynomial.map K_σ.val.toRingHom ∘ fun a : K_σ => Polynomial.X - Polynomial.C a)
              ⟨a, hroots_in a h⟩) =
            (fun (a : B) (_ : a ∈ (P_all.map (algebraMap F B)).roots) =>
              Polynomial.X - Polynomial.C a) := by
          funext a _
          simp only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          rfl
        rw [hfun]
        exact (Multiset.pmap_eq_map (p := fun a => a ∈ (P_all.map (algebraMap F B)).roots)
          (fun a => Polynomial.X - Polynomial.C a)
          (P_all.map (algebraMap F B)).roots
          (fun _ h => h)).symm
      rw [show P_all.map (algebraMap F K_σ) = pK from rfl, hpK_eq]
      induction rK using Multiset.induction_on with
      | empty => simp [Polynomial.Splits.one]
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        exact (Polynomial.Splits.X_sub_C a).mul ih
    · apply le_antisymm le_top
      intro x _
      let A_sub : IntermediateField F B :=
        IntermediateField.adjoin F (K_σ.val '' (Polynomial.rootSet P_all K_σ))
      have hK_le : K_σ ≤ A_sub := by
        refine IntermediateField.adjoin_le_iff.mpr fun w hw => ?_
        have hw_K : w ∈ K_σ := IntermediateField.subset_adjoin F _ hw
        refine IntermediateField.subset_adjoin F _ ⟨⟨w, hw_K⟩, ?_, rfl⟩
        rw [Polynomial.mem_rootSet_of_ne hP_ne]
        apply K_σ.val.injective
        rw [map_zero]
        have h0 := (hmem_S_all w).mp (Finset.mem_coe.mp hw)
        simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using h0
      have hxA : x.1 ∈ A_sub := hK_le x.2
      have hmap_eq : (Algebra.adjoin F (Polynomial.rootSet P_all K_σ)).map K_σ.val =
          Algebra.adjoin F (K_σ.val '' (Polynomial.rootSet P_all K_σ)) :=
        AlgHom.map_adjoin K_σ.val _
      have hA_eq : A_sub.toSubalgebra =
          Algebra.adjoin F (K_σ.val '' (Polynomial.rootSet P_all K_σ)) :=
        IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun y _ =>
          (Algebra.IsIntegral.isIntegral y).isAlgebraic
      have hmem_map : x.1 ∈ (Algebra.adjoin F (Polynomial.rootSet P_all K_σ)).map K_σ.val := by
        rw [hmap_eq, ← hA_eq]; exact hxA
      obtain ⟨y, hy, hyx⟩ := hmem_map
      have heq : y = x := K_σ.val.injective hyx
      exact heq ▸ hy
  haveI : Polynomial.IsSplittingField F K_σ P_all := hSF
  haveI : Normal F K_σ := Normal.of_isSplittingField P_all
  refine ⟨K_σ, inferInstance, IsGalois.mk, fun x => ?_, fun z hz => ?_⟩
  · have hx := Algebra.IsSeparable.isSeparable F x
    have hm : minpoly F x.1 = minpoly F x := minpoly.algHom_eq K_σ.val K_σ.val.injective x
    change (minpoly F x.1).Separable
    rw [hm]; exact hx
  · refine IntermediateField.subset_adjoin F _ (Finset.mem_coe.mpr ((hmem_S_all z).mpr ?_))
    rw [map_prod]
    exact Finset.prod_eq_zero hz (minpoly.aeval F z)

/-- Given an open subgroup `U ≤ Gal(B / F)` (with `B = AlgebraicClosure F`, `CharP F p`),
there exists a finite separable Galois intermediate field `K_σ / F` inside `B` such that
`K_σ.fixingSubgroup ≤ U` and every element of `K_σ` is separable over `F`. -/
lemma exists_finite_galois_ker {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p]
    {B : Type} [Field B] [Algebra F B] [IsAlgClosure F B]
    (U : Subgroup (B ≃ₐ[F] B)) (hU : IsOpen (U : Set (B ≃ₐ[F] B))) :
    ∃ (K_σ : IntermediateField F B),
      FiniteDimensional F K_σ ∧ IsGalois F K_σ ∧
      (∀ x : K_σ, IsSeparable F x.1) ∧
      K_σ.fixingSubgroup ≤ U := by
  classical
  have hmem : (U : Set (B ≃ₐ[F] B)) ∈ nhds (1 : B ≃ₐ[F] B) := hU.mem_nhds U.one_mem
  obtain ⟨E₀, hE₀_fin, hE₀_sub⟩ := (krullTopology_mem_nhds_one_iff F B _).mp hmem
  haveI : FiniteDimensional F E₀ := hE₀_fin
  let b := Module.finBasis F E₀
  have hsep_ex : ∀ i, ∃ k : ℕ, IsSeparable F ((b i).1 ^ (p ^ k)) := fun i =>
    exists_sep_pow (Algebra.IsAlgebraic.isAlgebraic (b i).1)
  choose ks hks using hsep_ex
  let S_sep : Finset B := Finset.univ.image fun i => (b i).1 ^ (p ^ ks i)
  have hS_sep : ∀ z ∈ S_sep, IsSeparable F z := fun z hz => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hks i
  obtain ⟨K_σ, hfin, hgal, hsep, hsubS⟩ := isSeparable_normalClosure_of_set S_sep hS_sep
  have hfix_le : K_σ.fixingSubgroup ≤ U := by
    intro g hg
    apply hE₀_sub
    change g ∈ E₀.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hfix_b : ∀ i, g (b i).1 = (b i).1 := fun i => by
      have hmem_s : (b i).1 ^ (p ^ ks i) ∈ K_σ :=
        hsubS _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hg_eq : g ((b i).1 ^ (p ^ ks i)) = (b i).1 ^ (p ^ ks i) :=
        (IntermediateField.mem_fixingSubgroup_iff K_σ g).mp hg _ hmem_s
      rw [map_pow] at hg_eq
      have hchar : CharP B p := charP_of_injective_ringHom (algebraMap F B).injective p
      have hpow0 : (g (b i).1 - (b i).1) ^ (p ^ ks i) = 0 := by
        rw [sub_pow_char_pow, hg_eq, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
    have hrep := b.sum_repr ⟨x, hx⟩
    have hx_eq : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i).1 := by
      have h1 := congrArg (IntermediateField.val _) hrep.symm
      rw [map_sum] at h1
      exact h1.trans (Finset.sum_congr rfl fun i _ => rfl)
    rw [hx_eq, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hfix_b i]
  exact ⟨K_σ, hfin, hgal, hsep, hfix_le⟩

/-- Galois descent for any `Gal(M / F)`-stable `M`-subspace `W` of polynomials supported in a
finite set `S` of monomials (works in ALL characteristics, including `p = 2` and `p ∣ |Gal|`!).
Uses the unique pivot basis with respect to a linear order on `S`. -/
lemma galois_poly_subspace_descent
    {F M σ : Type} [Field F] [Field M] [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    (S : Finset (σ →₀ ℕ))
    (W : Submodule M (MvPolynomial σ M))
    (hW_supp : ∀ p ∈ W, p.support ⊆ S)
    (hW_gal : ∀ (g : M ≃ₐ[F] M) (p : MvPolynomial σ M), p ∈ W → MvPolynomial.map g.toRingHom p ∈ W) :
    ∃ (B_F : Finset (MvPolynomial σ F)),
      (∀ f ∈ B_F, MvPolynomial.map (algebraMap F M) f ∈ W) ∧
      (∀ p ∈ W, p ∈ Submodule.span M (MvPolynomial.map (algebraMap F M) '' (B_F : Set _))) := by
  classical
  let k := S.card
  let e : S ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let ord : (σ →₀ ℕ) → ℕ := fun m => if h : m ∈ S then (e ⟨m, h⟩).val else k
  have hord_inj : ∀ {m₁ m₂ : σ →₀ ℕ}, m₁ ∈ S → m₂ ∈ S → ord m₁ = ord m₂ → m₁ = m₂ := by
    intro m₁ m₂ h1 h2 heq
    simp only [ord, dite_eq_left h1, dite_eq_left h2] at heq
    exact congrArg Subtype.val (e.injective (Fin.ext heq))
  let Piv : Finset (σ →₀ ℕ) :=
    S.filter fun m => ∃ p ∈ W, p.coeff m = 1 ∧ ∀ m' ∈ p.support, ord m ≤ ord m'
  -- Existence of a reduced pivot vector for each `m ∈ Piv`, by downward induction on `ord m`.
  have hred_ex : ∀ m ∈ Piv, ∃ p ∈ W,
      p.coeff m = 1 ∧ (∀ m' ∈ Piv, m' ≠ m → p.coeff m' = 0) ∧
      (∀ m' ∈ p.support, ord m ≤ ord m') := by
    have hdown : ∀ (d : ℕ) (m : σ →₀ ℕ), k - ord m = d → m ∈ Piv →
        ∃ p ∈ W, p.coeff m = 1 ∧ (∀ m' ∈ Piv, m' ≠ m → p.coeff m' = 0) ∧
          (∀ m' ∈ p.support, ord m ≤ ord m') := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro m hd hm
        obtain ⟨hmS, p₀, hp₀W, hp₀1, hp₀_min⟩ := Finset.mem_filter.mp hm
        -- Eliminate all larger pivots `m' ∈ Piv` in `p₀.support`!
        let larger := Piv.filter fun m' => ord m < ord m'
        have hstep : ∀ (T : Finset (σ →₀ ℕ)), T ⊆ larger →
            ∃ p ∈ W, p.coeff m = 1 ∧
              (∀ m' ∈ T, p.coeff m' = 0) ∧ (∀ m' ∈ p.support, ord m ≤ ord m') := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; exact ⟨p₀, hp₀W, hp₀1, fun _ h => (Finset.notMem_empty _ h).elim, hp₀_min⟩
          | @insert m' s hm's ihT =>
            intro hsub
            obtain ⟨p, hpW, hp1, hps, hp_min⟩ := ihT (fun x hx => hsub (Finset.mem_insert_of_mem hx))
            have hm'_l : m' ∈ larger := hsub (Finset.mem_insert_self _ _)
            obtain ⟨hm'P, hm'_gt⟩ := Finset.mem_filter.mp hm'_l
            have hm'S : m' ∈ S := (Finset.mem_filter.mp hm'P).1
            have hd_lt : k - ord m' < d := by
              have hlt_k : ord m' < k := by simp [ord, dite_eq_left hm'S, (e ⟨m', hm'S⟩).isLt]
              omega
            obtain ⟨q, hqW, hq1, hq_piv, hq_min⟩ := ih (k - ord m') hd_lt m' rfl hm'P
            let p' := p - p.coeff m' • q
            refine ⟨p', W.sub_mem hpW (W.smul_mem _ hqW), ?_, ?_, ?_⟩
            · have hqm : q.coeff m = 0 := hq_piv m hm (fun heq => by rw [heq] at hm'_gt; omega)
              simp only [p', coeff_sub, coeff_smul, smul_eq_mul, hp1, hqm, mul_zero, sub_zero]
            · intro x hx
              rcases Finset.mem_insert.mp hx with hxm' | hxs
              · rw [hxm']
                simp only [p', coeff_sub, coeff_smul, smul_eq_mul, hq1, mul_one, sub_self]
              · have hne : x ≠ m' := fun heq => hm's (heq ▸ hxs)
                have hqx : q.coeff x = 0 :=
                  hq_piv x (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hxs))).1 hne
                simp only [p', coeff_sub, coeff_smul, smul_eq_mul, hps x hxs, hqx, mul_zero, sub_zero]
            · intro x hx
              by_cases hpx : p.coeff x ≠ 0
              · exact hp_min x (mem_support_iff.mpr hpx)
              · push Not at hpx
                have hqx : q.coeff x ≠ 0 := by
                  intro h0
                  have hc : p'.coeff x = 0 := by
                    simp only [p', coeff_sub, coeff_smul, smul_eq_mul, hpx, h0, mul_zero, sub_zero]
                  exact mem_support_iff.mp hx hc
                exact le_trans hm'_gt.le (hq_min x (mem_support_iff.mpr hqx))
        obtain ⟨p, hpW, hp1, hp_l, hp_min⟩ := hstep larger (fun _ h => h)
        refine ⟨p, hpW, hp1, fun m' hm' hne => ?_, hp_min⟩
        have hm'S : m' ∈ S := (Finset.mem_filter.mp hm').1
        rcases lt_trichotomy (ord m') (ord m) with hlt | heq | hgt
        · by_contra hne0
          exact not_lt_of_ge (hp_min m' (mem_support_iff.mpr hne0)) hlt
        · exact (hne (hord_inj hm'S hmS heq)).elim
        · exact hp_l m' (Finset.mem_filter.mpr ⟨hm', hgt⟩)
    intro m hm
    exact hdown (k - ord m) m rfl hm
  choose pm hpm using fun m (hm : m ∈ Piv) => hred_ex m hm
  -- Every `q ∈ W` with `q.coeff m = 0` for all `m ∈ Piv` is `0`!
  have hzero_of_piv : ∀ q ∈ W, (∀ m ∈ Piv, q.coeff m = 0) → q = 0 := by
    intro q hqW hqp
    by_contra hq0
    have hne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq0
    obtain ⟨m₀, hm₀, hm₀_min⟩ := Finset.exists_min_image q.support ord hne
    have hm₀S : m₀ ∈ S := hW_supp q hqW hm₀
    have hc_ne : q.coeff m₀ ≠ 0 := mem_support_iff.mp hm₀
    have hm₀P : m₀ ∈ Piv := Finset.mem_filter.mpr ⟨hm₀S, (q.coeff m₀)⁻¹ • q, W.smul_mem _ hqW,
      by simp only [coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc_ne],
      fun m' hm' => by
        have hq' : q.coeff m' ≠ 0 := fun h0 => mem_support_iff.mp hm' (by
          simp only [coeff_smul, smul_eq_mul, h0, mul_zero])
        exact hm₀_min m' (mem_support_iff.mpr hq')⟩
    exact hc_ne (hqp m₀ hm₀P)
  -- Each `pm m` is fixed by `Gal(M / F)`, hence comes from `F[σ]`!
  have hpm_F : ∀ (m : σ →₀ ℕ) (hm : m ∈ Piv), ∃ f : MvPolynomial σ F,
      MvPolynomial.map (algebraMap F M) f = pm m hm := by
    intro m hm
    have hfix : ∀ (g : M ≃ₐ[F] M) (t : σ →₀ ℕ), g ((pm m hm).coeff t) = (pm m hm).coeff t := by
      intro g t
      let q := MvPolynomial.map g.toRingHom (pm m hm)
      have hqW : q ∈ W := hW_gal g _ (hpm m hm).1
      have hdiff0 : q - pm m hm = 0 := hzero_of_piv (q - pm m hm) (W.sub_mem hqW (hpm m hm).1) <|
        fun m' hm' => by
          rw [coeff_sub]
          by_cases heq : m' = m
          · rw [heq]; simp [q, coeff_map, (hpm m hm).2.1]
          · simp [q, coeff_map, (hpm m hm).2.2.1 m' hm' heq]
      have hqeq : q = pm m hm := sub_eq_zero.mp hdiff0
      simpa [q, coeff_map] using congrArg (fun p : MvPolynomial σ M => p.coeff t) hqeq
    have hcoeff_F : ∀ t : σ →₀ ℕ, ∃ r : F, algebraMap F M r = (pm m hm).coeff t := fun t => by
      have hmem : (pm m hm).coeff t ∈ IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[F] M)) :=
        fun ⟨g, _⟩ => hfix g t
      rw [IsGalois.fixedField_top] at hmem
      exact hmem
    choose cf hcf using hcoeff_F
    refine ⟨∑ t ∈ (pm m hm).support, monomial t (cf t), ?_⟩
    rw [map_sum]
    conv_rhs => rw [(pm m hm).as_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_monomial, hcf t]
  choose fm hfm using fun m (hm : m ∈ Piv) => hpm_F m hm
  let B_F : Finset (MvPolynomial σ F) := Piv.attach.image fun x => fm x.1 x.2
  refine ⟨B_F, ?_, ?_⟩
  · intro f hf
    obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp hf
    rw [hfm m hm]; exact (hpm m hm).1
  · intro q hqW
    let r := q - ∑ m ∈ Piv.attach, C (q.coeff m.1) * pm m.1 m.2
    have hrW : r ∈ W := W.sub_mem hqW (sum_mem fun m _ => by
      rw [← smul_eq_C_mul]; exact W.smul_mem _ (hpm m.1 m.2).1)
    have hr0 : r = 0 := hzero_of_piv r hrW fun m hm => by
      rw [coeff_sub, coeff_sum, Finset.sum_eq_single ⟨m, hm⟩]
      · rw [coeff_C_mul, (hpm m hm).2.1, mul_one, sub_self]
      · intro m' _ hne
        rw [coeff_C_mul, (hpm m'.1 m'.2).2.2.1 m hm (fun h => hne (Subtype.ext h.symm)), mul_zero]
      · intro h; exact (h (Finset.mem_attach Piv ⟨m, hm⟩)).elim
    have hq_eq : q = ∑ m ∈ Piv.attach, q.coeff m.1 • MvPolynomial.map (algebraMap F M) (fm m.1 m.2) := by
      have := sub_eq_zero.mp hr0
      refine this.trans (Finset.sum_congr rfl fun m _ => ?_)
      rw [hfm m.1 m.2, smul_eq_C_mul]
    rw [hq_eq]
    exact sum_mem fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨fm m.1 m.2, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_attach _ _, rfl⟩), rfl⟩)

end
end V4UMPA
