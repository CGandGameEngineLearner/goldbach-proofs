import Mathlib
import Conjectures.CenterManuscripts.FieldGeometricFactorTest.Engine

namespace FieldGeometricFactorTestProof

open scoped Classical
open FieldGeometricFactorTestAux

/-! ## Section 5: Nullstellensatz and Galois root transport over AlgebraicClosure K -/

private lemma weak_nullstellensatz {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω]
    (S : Finset (MvPolynomial ℕ ℚ)) :
    Ideal.span (S : Set (MvPolynomial ℕ ℚ)) ≠ ⊤ ↔
      ∃ x : ℕ → Ω, ∀ f ∈ S, MvPolynomial.aeval x f = 0 := by
  let I := Ideal.span (S : Set (MvPolynomial ℕ ℚ))
  constructor
  · intro hi
    let W := S.biUnion MvPolynomial.vars
    let ρ : ↥W → ℕ := Subtype.val
    let J := Ideal.comap (MvPolynomial.rename (R := ℚ) ρ) I
    have hj : J ≠ ⊤ := Ideal.comap_ne_top _ hi
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal J hj
    obtain ⟨y, hy⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Ω hM
    let x : ℕ → Ω := fun i => if h : i ∈ W then y ⟨i, h⟩ else 0
    have hex : x ∘ ρ = y := by
      funext i
      simp [x, ρ]
    refine ⟨x, fun f hf => ?_⟩
    obtain ⟨q, hq⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range f ρ Subtype.val_injective
      (fun i hi => ⟨⟨i, Finset.mem_biUnion.mpr ⟨f, hf, hi⟩⟩, rfl⟩)
    have hmem : q ∈ M := hle (show MvPolynomial.rename ρ q ∈ I from
      hq.symm ▸ (Ideal.subset_span hf))
    rw [hy, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hmem
    rw [← hq, MvPolynomial.aeval_rename, hex]
    exact hmem
  · rintro ⟨x, hx⟩ htop
    have h1 : (1 : MvPolynomial ℕ ℚ) ∈ I := by
      change (1 : MvPolynomial ℕ ℚ) ∈ Ideal.span (S : Set (MvPolynomial ℕ ℚ))
      rw [htop]
      trivial
    have hzero : ∀ p ∈ I, MvPolynomial.aeval x p = 0 := by
      intro p hp
      refine Submodule.span_induction (fun f hf => hx f hf) (map_zero _)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hp
    have := hzero 1 h1
    rw [map_one] at this
    exact one_ne_zero this

private lemma lift_alg_hom_two {L Ω1 Ω2 : Type} [Field L] [Field Ω1] [Field Ω2]
    [IsAlgClosed Ω2] [Algebra L Ω1] [Algebra L Ω2] [Algebra.IsAlgebraic L Ω1] :
    ∃ σ : Ω1 →+* Ω2, ∀ x : L, σ (algebraMap L Ω1 x) = algebraMap L Ω2 x := by
  let f : Ω1 →ₐ[L] Ω2 := IsAlgClosed.lift
  exact ⟨f.toRingHom, fun x => f.commutes x⟩

private lemma lift_alg_hom_aux {L Ω : Type} [Field L] [Field Ω] [IsAlgClosed Ω]
    [Algebra ℚ L] [Algebra ℚ Ω] [Algebra L Ω] [IsScalarTower ℚ L Ω]
    [Algebra.IsAlgebraic L Ω] (φ : L →ₐ[ℚ] Ω) :
    ∃ σ : Ω →+* Ω,
      (∀ q : ℚ, σ (algebraMap ℚ Ω q) = algebraMap ℚ Ω q) ∧
      (∀ x : L, σ (algebraMap L Ω x) = φ x) := by
  obtain ⟨σ, hσ⟩ := @lift_alg_hom_two L Ω Ω _ _ _ _ ‹Algebra L Ω› φ.toRingHom.toAlgebra ‹Algebra.IsAlgebraic L Ω›
  refine ⟨σ, fun q => ?_, fun x => ?_⟩
  · conv_lhs => rw [IsScalarTower.algebraMap_apply ℚ L Ω q]
    rw [hσ (algebraMap ℚ L q)]
    exact φ.commutes q
  · exact hσ x

private lemma exists_root_transport {K : Type} [Field K] [NumberField K]
    (a : K) (l : AType) (hmin : minpoly ℚ a = polQ l)
    (α' : AlgebraicClosure K) (hroot : Polynomial.aeval α' (polQ l) = 0) :
    ∃ σ : AlgebraicClosure K →+* AlgebraicClosure K,
      (∀ q : ℚ, σ (algebraMap ℚ (AlgebraicClosure K) q) = algebraMap ℚ (AlgebraicClosure K) q) ∧
      σ α' = algebraMap K (AlgebraicClosure K) a := by
  let Ω := AlgebraicClosure K
  let α : Ω := algebraMap K Ω a
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have : Algebra.IsAlgebraic K Ω := AlgebraicClosure.isAlgebraic K
  have halg_Ω_Q : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  have hint_a : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hint_α' : IsIntegral ℚ α' := (halg_Ω_Q.isAlgebraic α').isIntegral
  have hmin_irred : Irreducible (polQ l) := hmin ▸ minpoly.irreducible hint_a
  have hmin_monic : (polQ l).Monic := hmin ▸ minpoly.monic hint_a
  have hmin_α' : minpoly ℚ α' = polQ l :=
    (minpoly.eq_of_irreducible_of_monic hmin_irred hroot hmin_monic).symm
  have hroot_α : Polynomial.aeval α (polQ l) = 0 := by
    have h1 : Polynomial.aeval α (polQ l) = algebraMap K Ω (Polynomial.aeval a (polQ l)) :=
      Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ K Ω) a (polQ l)
    rw [h1, ← hmin, minpoly.aeval, map_zero]
  let L := IntermediateField.adjoin ℚ ({α'} : Set Ω)
  let pb : PowerBasis ℚ L := IntermediateField.adjoin.powerBasis hint_α'
  have hgen_min : minpoly ℚ pb.gen = polQ l := by
    have hval_gen : (algebraMap L Ω) pb.gen = α' := by
      change (IntermediateField.val L) pb.gen = α'
      rw [IntermediateField.adjoin.powerBasis_gen]
      rfl
    have hsub : minpoly ℚ pb.gen = minpoly ℚ α' := by
      rw [← minpoly.algebraMap_eq (B' := Ω) (FaithfulSMul.algebraMap_injective L Ω) pb.gen, hval_gen]
    rw [hsub, hmin_α']
  let φ : L →ₐ[ℚ] Ω := pb.lift α (by rw [hgen_min]; exact hroot_α)
  have hφ_gen : φ pb.gen = α := pb.lift_gen α (by rw [hgen_min]; exact hroot_α)
  have : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := L) (A := Ω)
  obtain ⟨σ, hσQ, hσL⟩ := lift_alg_hom_aux φ
  refine ⟨σ, hσQ, ?_⟩
  have hα' : α' = algebraMap L Ω pb.gen := by
    rw [IntermediateField.adjoin.powerBasis_gen]
    rfl
  rw [hα', hσL, hφ_gen]

private lemma not_isUnit_of_ne_zero_deg {Ω : Type} [Field Ω] {P : MvPolynomial (Fin 2) Ω}
    {i j : ℕ} (hdeg : 1 ≤ i + j)
    (hcoeff : P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0) :
    ¬ IsUnit P := by
  intro hu
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
  rcases hu with ⟨r, _, rfl⟩
  rw [MvPolynomial.coeff_C] at hcoeff
  have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 i + Finsupp.single 1 j := by
    intro h
    have h0 := congrArg (fun f => f 0) h
    have h1 := congrArg (fun f => f 1) h
    simp at h0 h1
    omega
  exact hcoeff (ite_eq_right_iff.mpr (fun he => absurd he hne))

private lemma exists_monom_of_totalDegree {Ω : Type} [Field Ω] {P : MvPolynomial (Fin 2) Ω}
    (hP : P ≠ 0) :
    ∃ i j : ℕ, i + j = P.totalDegree ∧
      P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0 := by
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨μ, hμ_mem, hμ_max⟩ := Finset.exists_max_image P.support (fun s => s.sum fun _ n => n) hne
  have htd : P.totalDegree = μ.sum (fun _ n => n) := by
    apply le_antisymm
    · exact Finset.sup_le fun s hs => hμ_max s hs
    · exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n) hμ_mem
  refine ⟨μ 0, μ 1, ?_, ?_⟩
  · rw [htd, fin2_finsupp_sum_degree]
  · rw [← fin2_finsupp_eq μ]
    exact MvPolynomial.mem_support_iff.mp hμ_mem

private lemma totalDegree_le_of_coeffs_zero {Ω : Type} [Field Ω] {P : MvPolynomial (Fin 2) Ω}
    {d : ℕ} (h : ∀ i j : ℕ, d < i + j →
      P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) = 0) :
    P.totalDegree ≤ d := by
  refine Finset.sup_le fun μ hμ => ?_
  rw [fin2_finsupp_sum_degree]
  by_contra hlt
  have h0 := h (μ 0) (μ 1) (Nat.lt_of_not_ge hlt)
  rw [← fin2_finsupp_eq μ] at h0
  exact MvPolynomial.mem_support_iff.mp hμ h0

private lemma coeff_eq_zero_of_totalDegree_lt {Ω : Type} [Field Ω] {P : MvPolynomial (Fin 2) Ω}
    {d i j : ℕ} (hdeg : P.totalDegree ≤ d) (hij : d < i + j) :
    P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) = 0 := by
  by_contra hne
  have hmem : Finsupp.single 0 i + Finsupp.single 1 j ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hle := Finset.le_sup (f := fun μ : Fin 2 →₀ ℕ => μ.sum fun _ n => n) hmem
  rw [fin2_finsupp_sum_degree] at hle
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at hle
  change i + j ≤ P.totalDegree at hle
  omega

private lemma totalDegree_ge_of_coeff_ne_zero {Ω : Type} [Field Ω] {P : MvPolynomial (Fin 2) Ω}
    {i j : ℕ} (hc : P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0) :
    i + j ≤ P.totalDegree := by
  have hmem : Finsupp.single 0 i + Finsupp.single 1 j ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr hc
  have hle := Finset.le_sup (f := fun μ : Fin 2 →₀ ℕ => μ.sum fun _ n => n) hmem
  rw [fin2_finsupp_sum_degree] at hle
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at hle
  change i + j ≤ P.totalDegree at hle
  omega

private lemma list_sum_range {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private lemma totalDegree_pos_of_not_isUnit {Ω : Type} [Field Ω] {P : MvPolynomial (Fin 2) Ω}
    (hP : P ≠ 0) (hnu : ¬ IsUnit P) : 1 ≤ P.totalDegree := by
  by_contra h0
  have hz : P.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hz
  have hc0 : P.coeff 0 ≠ 0 := fun h => hP (by rw [hz, h, map_zero])
  exact hnu (MvPolynomial.isUnit_iff_eq_C_of_isReduced.mpr ⟨P.coeff 0, isUnit_iff_ne_zero.mpr hc0, hz⟩)

private lemma aeval_prodTerm {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    (d d1 I J : ℕ) (val : ℕ → Ω) (r s : MvPolynomial (Fin 2) Ω)
    (hr_deg : r.totalDegree ≤ d1) (hs_deg : s.totalDegree ≤ d - d1)
    (hu : ∀ a b, a + b ≤ d1 → val (uIdx d1 a b) = r.coeff (Finsupp.single 0 a + Finsupp.single 1 b))
    (hv : ∀ c e, c + e ≤ d - d1 → val (vIdx d1 (d - d1) c e) = s.coeff (Finsupp.single 0 c + Finsupp.single 1 e)) :
    MvPolynomial.aeval val (toMvPoly (prodTerm d d1 I J)) =
      (r * s).coeff (Finsupp.single 0 I + Finsupp.single 1 J) := by
  let d2 := d - d1
  have hlhs : MvPolynomial.aeval val (toMvPoly (prodTerm d d1 I J)) =
      ∑ a ∈ Finset.range (I + 1), ∑ b ∈ Finset.range (J + 1),
        r.coeff (Finsupp.single 0 a + Finsupp.single 1 b) *
        s.coeff (Finsupp.single 0 (I - a) + Finsupp.single 1 (J - b)) := by
    unfold prodTerm
    rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map, list_sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Function.comp_def]
    rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map, list_sum_range]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Function.comp_def]
    split_ifs with hcond
    · rw [toMvPoly_mul, toMvPoly_var, toMvPoly_var, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, hu a b hcond.1, hv (I - a) (J - b) hcond.2]
    · rw [toMvPoly_nil, map_zero]
      by_cases h1 : a + b ≤ d1
      · have h2 : d2 < (I - a) + (J - b) := by omega
        rw [coeff_eq_zero_of_totalDegree_lt hs_deg h2, mul_zero]
      · rw [coeff_eq_zero_of_totalDegree_lt hr_deg (Nat.lt_of_not_ge h1), zero_mul]
  rw [hlhs, MvPolynomial.coeff_mul]
  let μ0 : Fin 2 →₀ ℕ := Finsupp.single 0 I + Finsupp.single 1 J
  rw [← Finset.sum_product']
  refine Finset.sum_nbij (fun p : ℕ × ℕ =>
    (Finsupp.single 0 p.1 + Finsupp.single 1 p.2,
     Finsupp.single 0 (I - p.1) + Finsupp.single 1 (J - p.2))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext k
    fin_cases k <;> simp <;> omega
  · intro p1 _ p2 _ heq
    have h1 := congrArg (fun x => x.1 0) heq
    have h2 := congrArg (fun x => x.1 1) heq
    simp at h1 h2
    exact Prod.ext h1 h2
  · intro x hx
    rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h0 : x.1 0 + x.2 0 = I := by
      have := congrArg (fun f => f 0) hx
      simpa [μ0] using this
    have h1 : x.1 1 + x.2 1 = J := by
      have := congrArg (fun f => f 1) hx
      simpa [μ0] using this
    refine ⟨(x.1 0, x.1 1), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]; omega
    · apply Prod.ext
      · exact (fin2_finsupp_eq x.1).symm
      · ext k; fin_cases k <;> simp <;> omega
  · intro _ _; rfl

private noncomputable def buildPoly2d {Ω : Type} [CommRing Ω] (deg : ℕ) (cf : ℕ → ℕ → Ω) :
    MvPolynomial (Fin 2) Ω :=
  ∑ a ∈ Finset.range (deg + 1), ∑ b ∈ Finset.range (deg + 1),
    if a + b ≤ deg then MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) (cf a b) else 0

private lemma buildPoly2d_coeff {Ω : Type} [CommRing Ω] (deg : ℕ) (cf : ℕ → ℕ → Ω) (a b : ℕ) :
    (buildPoly2d deg cf).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
      if a + b ≤ deg then cf a b else 0 := by
  unfold buildPoly2d
  rw [MvPolynomial.coeff_sum]
  have hinner : ∀ a' ∈ Finset.range (deg + 1),
      (∑ b' ∈ Finset.range (deg + 1),
          if a' + b' ≤ deg then MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a' + Finsupp.single (1 : Fin 2) b') (cf a' b') else 0).coeff
          (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) =
      if a' = a ∧ a + b ≤ deg then cf a b else 0 := by
    intro a' _
    rw [MvPolynomial.coeff_sum]
    by_cases hcond : a' = a ∧ a + b ≤ deg
    · rcases hcond with ⟨rfl, hab⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, hab⟩ h), Finset.sum_eq_single b]
      · simp [hab]
      · intro b' _ hb'
        split_ifs with h1
        · rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
          intro h; have := congrArg (fun f => f 1) h; simp at this; exact absurd this hb'
        · simp
      · intro hb; exact absurd (Finset.mem_range.mpr (by omega)) hb
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      apply Finset.sum_eq_zero
      intro b' _
      split_ifs with h1
      · rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
        intro h
        have h0 := congrArg (fun f => f 0) h
        have h1' := congrArg (fun f => f 1) h
        simp at h0 h1'
        exact absurd ⟨h0, by omega⟩ hcond
      · simp
  trans (∑ a' ∈ Finset.range (deg + 1), if a' = a ∧ a + b ≤ deg then cf a b else 0)
  · exact Finset.sum_congr rfl hinner
  by_cases hab : a + b ≤ deg
  · rw [ite_eq_left_iff.mpr (fun h => absurd hab h), Finset.sum_eq_single a]
    · simp [hab]
    · intro a' _ ha'; simp [ha']
    · intro ha; exact absurd (Finset.mem_range.mpr (by omega)) ha
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
    apply Finset.sum_eq_zero
    intro a' _; simp [hab]

/-! ## Section 6: Soundness and Completeness of checkTrue and checkFalse -/

private lemma checkTrue_sound {K : Type} [Field K] [NumberField K]
    (a : K) (l : AType) (hmin : minpoly ℚ a = polQ l) (p : PType)
    (ct : CertTrue) (hck : checkTrue (convA l, convP p) ct = true) :
    Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (evalPF a (convP p))) := by
  let Ω := AlgebraicClosure K
  let α : Ω := algebraMap K Ω a
  let lf := convA l
  let pf := convP p
  let fsp := spOfListF lf
  rcases ct with ⟨⟨⟨d, hiQ⟩, ⟨i0, j0⟩⟩, ⟨⟨u0, v0⟩, certs⟩⟩
  simp only [checkTrue, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨hd1, hhiLen⟩, hhiAll⟩, hij0⟩, hbez0⟩, hcertLen⟩, hcertAll⟩
  have hmap : MvPolynomial.map (algebraMap K Ω) (evalPF a pf) = evalPF α pf :=
    map_evalPF (algebraMap K Ω) (fun _ => rfl) a pf
  rw [hmap]
  have hroot_α : Polynomial.aeval α (polF lf) = 0 := by
    rw [polF_convA]
    have h1 : Polynomial.aeval α (polQ l) = algebraMap K Ω (Polynomial.aeval a (polQ l)) :=
      Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ K Ω) a (polQ l)
    rw [h1, ← hmin, minpoly.aeval, map_zero]
  have hdeg_le : (evalPF α pf).totalDegree ≤ d := by
    refine totalDegree_le_of_coeffs_zero fun i j hij => ?_
    by_cases hex : ∃ t ∈ pf, t.2.1 = i ∧ t.2.2 = j
    · rcases hex with ⟨t, ht, hti, htj⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ht
      have hcond := hhiAll idx hidx
      have htget : pf.getD idx ([], 0, 0) = pf[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
      rw [htget, hti, htj, ite_eq_left_iff.mpr (fun h => absurd hij h), spEq_iff] at hcond
      rw [coeff_evalPF α pf i j (fun _ => α) rfl, hcond, toMvPoly_mul, map_mul,
        aeval_toMvPoly_spOfListF, hroot_α, zero_mul]
    · exact coeff_evalPF_zero_of_not_mem α pf i j (fun t ht h => hex ⟨t, ht, h⟩)
  have hcoeff0 : (evalPF α pf).coeff (Finsupp.single 0 i0 + Finsupp.single 1 j0) ≠ 0 := by
    intro h0
    rw [spEq_iff, toMvPoly_add, toMvPoly_mul, toMvPoly_mul, toMvPoly_one] at hbez0
    have hev := congrArg (MvPolynomial.aeval (fun _ : ℕ => α)) hbez0
    rw [map_add, map_mul, map_mul, map_one, aeval_toMvPoly_spOfListF, hroot_α, mul_zero, add_zero] at hev
    rw [← coeff_evalPF α pf i0 j0 (fun _ => α) rfl, h0, mul_zero] at hev
    exact zero_ne_one hev
  have hne : evalPF α pf ≠ 0 := fun h => hcoeff0 (by rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
  have hdeg_ge : d ≤ (evalPF α pf).totalDegree := by
    have := totalDegree_ge_of_coeff_ne_zero hcoeff0
    omega
  have hdeg_eq : (evalPF α pf).totalDegree = d := le_antisymm hdeg_le hdeg_ge
  refine ⟨not_isUnit_of_ne_zero_deg (by omega) hcoeff0, ?_⟩
  intro r s hrs
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hru, hsu⟩
  have hr0 : r ≠ 0 := fun h => hne (by rw [hrs, h, zero_mul])
  have hs0 : s ≠ 0 := fun h => hne (by rw [hrs, h, mul_zero])
  have hr_deg_pos : 1 ≤ r.totalDegree := totalDegree_pos_of_not_isUnit hr0 hru
  have hs_deg_pos : 1 ≤ s.totalDegree := totalDegree_pos_of_not_isUnit hs0 hsu
  have hsum_deg : r.totalDegree + s.totalDegree = d := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hr0 hs0, ← hrs, hdeg_eq]
  set d1 := r.totalDegree
  have hd1_lt : d1 < d := by omega
  obtain ⟨k, j_r, hkj, hck_ne⟩ := exists_monom_of_totalDegree hr0
  have hjr : j_r = d1 - k := by omega
  subst hjr
  let c := r.coeff (Finsupp.single 0 k + Finsupp.single 1 (d1 - k))
  let r' := MvPolynomial.C c⁻¹ * r
  let s' := MvPolynomial.C c * s
  have hrs' : r' * s' = evalPF α pf := by
    dsimp [r', s']
    rw [mul_assoc, ← mul_assoc r, mul_comm r (MvPolynomial.C c), mul_assoc, ← mul_assoc (MvPolynomial.C c⁻¹),
      ← map_mul, inv_mul_cancel₀ hck_ne, map_one, one_mul, hrs]
  have hr'_deg : r'.totalDegree ≤ d1 := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp [MvPolynomial.totalDegree_C, d1]
  have hs'_deg : s'.totalDegree ≤ d - d1 := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    omega
  have hr'_norm : r'.coeff (Finsupp.single 0 k + Finsupp.single 1 (d1 - k)) = 1 := by
    dsimp [r']
    rw [MvPolynomial.coeff_C_mul]
    exact inv_mul_cancel₀ hck_ne
  have hmem_sp : (d1, k) ∈ splits d := by
    unfold splits
    rw [List.mem_flatten]
    refine ⟨(List.range (d1 + 1)).map (fun t => (d1, t)), ?_, ?_⟩
    · rw [List.mem_map]
      refine ⟨d1, List.mem_range.mpr hd1_lt, ?_⟩
      simp [hr_deg_pos]
    · rw [List.mem_map]
      exact ⟨k, List.mem_range.mpr (by omega), rfl⟩
  obtain ⟨idx, hidx, hsp_idx⟩ := List.getElem_of_mem hmem_sp
  have hcert := hcertAll idx hidx
  have hdk_get : (splits d).getD idx (0, 0) = (d1, k) := by
    simp [List.getD_eq_getElem?_getD, hidx, hsp_idx]
  rw [hdk_get] at hcert
  rcases hcert with ⟨hqs_len, hdot⟩
  rw [spEq_iff, toMvPoly_dot, toMvPoly_one] at hdot
  let d2 := d - d1
  let val : ℕ → Ω := fun n =>
    if n = 0 then α
    else if h : ∃ a b, a + b ≤ d1 ∧ uIdx d1 a b = n then
      r'.coeff (Finsupp.single 0 h.choose + Finsupp.single 1 h.choose_spec.choose)
    else if h2 : ∃ c e, c + e ≤ d2 ∧ vIdx d1 d2 c e = n then
      s'.coeff (Finsupp.single 0 h2.choose + Finsupp.single 1 h2.choose_spec.choose)
    else 0
  have hval0 : val 0 = α := by simp [val]
  have hval_u : ∀ a b, a + b ≤ d1 →
      val (uIdx d1 a b) = r'.coeff (Finsupp.single 0 a + Finsupp.single 1 b) := by
    intro a b hab
    have hne0 : uIdx d1 a b ≠ 0 := uIdx_ne_zero d1 a b
    have hex : ∃ a' b', a' + b' ≤ d1 ∧ uIdx d1 a' b' = uIdx d1 a b := ⟨a, b, hab, rfl⟩
    simp only [val, hne0, ↓reduceIte, ↓reduceDIte, hex]
    have hspec := hex.choose_spec.choose_spec
    have hinj := uIdx_inj (by omega) (by omega) hspec.2
    rw [show Finsupp.single (0 : Fin 2) hex.choose + Finsupp.single (1 : Fin 2) hex.choose_spec.choose =
      Finsupp.single 0 a + Finsupp.single 1 b by rw [hinj.2, hinj.1]]
  have hval_v : ∀ c e, c + e ≤ d2 →
      val (vIdx d1 d2 c e) = s'.coeff (Finsupp.single 0 c + Finsupp.single 1 e) := by
    intro c e hce
    have hne0 : vIdx d1 d2 c e ≠ 0 := vIdx_ne_zero d1 d2 c e
    have hnotu : ¬ ∃ a b, a + b ≤ d1 ∧ uIdx d1 a b = vIdx d1 d2 c e := by
      rintro ⟨a, b, hab, heq⟩
      exact absurd heq (ne_of_lt (uIdx_lt_vIdx d1 d2 a b c e (by omega) (by omega)))
    have hex : ∃ c' e', c' + e' ≤ d2 ∧ vIdx d1 d2 c' e' = vIdx d1 d2 c e := ⟨c, e, hce, rfl⟩
    simp only [val, hne0, hnotu, ↓reduceIte, ↓reduceDIte, hex]
    have hspec := hex.choose_spec.choose_spec
    have hinj := vIdx_inj (by omega) (by omega) hspec.2
    rw [show Finsupp.single (0 : Fin 2) hex.choose + Finsupp.single (1 : Fin 2) hex.choose_spec.choose =
      Finsupp.single 0 c + Finsupp.single 1 e by rw [hinj.2, hinj.1]]
  have heqs_zero : ∀ e ∈ sysEqs lf pf d d1 k, MvPolynomial.aeval val (toMvPoly e) = 0 := by
    intro e he
    simp only [sysEqs, List.mem_cons, List.mem_map] at he
    rcases he with rfl | rfl | ⟨t, _, rfl⟩
    · rw [aeval_toMvPoly_spOfListF, hval0, hroot_α]
    · rw [toMvPoly_add, toMvPoly_var, toMvPoly_neg, toMvPoly_one, map_add, map_neg, map_one,
        MvPolynomial.aeval_X, hval_u k (d1 - k) (by omega), hr'_norm, add_neg_cancel]
    · rw [toMvPoly_add, toMvPoly_neg, map_add, map_neg,
        aeval_prodTerm d d1 t.1 t.2 val r' s' hr'_deg hs'_deg hval_u hval_v,
        ← coeff_evalPF α pf t.1 t.2 val hval0, hrs', add_neg_cancel]
  dsimp only at hqs_len hdot
  change (certs.getD idx []).length = (sysEqs lf pf d d1 k).length at hqs_len
  change ((List.range (certs.getD idx []).length).map (fun m =>
    toMvPoly ((certs.getD idx []).getD m []) * toMvPoly ((sysEqs lf pf d d1 k).getD m []))).sum = 1 at hdot
  have h1 := congrArg (MvPolynomial.aeval val) hdot
  rw [map_one, map_list_sum, List.map_map] at h1
  simp only [Function.comp_def] at h1
  have h0 : ((List.range (certs.getD idx []).length).map (fun m =>
      MvPolynomial.aeval val (toMvPoly ((certs.getD idx []).getD m []) *
        toMvPoly ((sysEqs lf pf d d1 k).getD m [])))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨m, hm, rfl⟩
    rw [List.mem_range] at hm
    have hm' : m < (sysEqs lf pf d d1 k).length := by omega
    have hmem_e : (sysEqs lf pf d d1 k).getD m [] ∈ sysEqs lf pf d d1 k := by
      simp [List.getD_eq_getElem?_getD, hm']
    rw [map_mul, heqs_zero _ hmem_e, mul_zero]
  rw [h0] at h1
  exact zero_ne_one h1

private lemma exists_spDot_of_mem_span (eqs : List SPoly)
    (htop : Ideal.span ((eqs.map toMvPoly).toFinset : Set (MvPolynomial ℕ ℚ)) = ⊤) :
    ∃ qs : List SPoly, qs.length = eqs.length ∧ spEq (spDot qs eqs) spOne = true := by
  let S : Finset (MvPolynomial ℕ ℚ) := (eqs.map toMvPoly).toFinset
  have h1_mem : (1 : MvPolynomial ℕ ℚ) ∈ Submodule.span (MvPolynomial ℕ ℚ) (S : Set (MvPolynomial ℕ ℚ)) := by
    change (1 : MvPolynomial ℕ ℚ) ∈ Ideal.span (S : Set (MvPolynomial ℕ ℚ))
    rw [htop]; trivial
  rw [Submodule.mem_span_finset] at h1_mem
  rcases h1_mem with ⟨cf_map, _, hcf_sum⟩
  let P (m : ℕ) : Prop := ∀ m' < m, toMvPoly (eqs.getD m' []) ≠ toMvPoly (eqs.getD m [])
  let coeffAt (m : ℕ) : MvPolynomial ℕ ℚ :=
    if P m then cf_map (toMvPoly (eqs.getD m [])) else 0
  have hsum_eq : ((List.range eqs.length).map (fun m => coeffAt m * toMvPoly (eqs.getD m []))).sum = 1 := by
    rw [list_sum_range, ← hcf_sum]
    have hfirst : ∀ e ∈ S, ∃! m, m < eqs.length ∧ toMvPoly (eqs.getD m []) = e ∧
        ∀ m' < m, toMvPoly (eqs.getD m' []) ≠ e := by
      intro e he
      have hex : ∃ m, m < eqs.length ∧ toMvPoly (eqs.getD m []) = e := by
        rw [List.mem_toFinset, List.mem_map] at he
        rcases he with ⟨s, hs, rfl⟩
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hs
        exact ⟨m, hm, by simp [List.getD_eq_getElem?_getD, hm]⟩
      let m0 := Nat.find hex
      have hm0 := Nat.find_spec hex
      refine ⟨m0, ⟨hm0.1, hm0.2, fun m' hm' hEq =>
        Nat.find_min hex hm' ⟨lt_trans hm' hm0.1, hEq⟩⟩, ?_⟩
      rintro m ⟨hm, hme, hmin_m⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Nat.find_min hex hlt ⟨hm, hme⟩
      · exact hmin_m m0 hgt hm0.2
    have hfilter : ∑ i ∈ Finset.range eqs.length, coeffAt i * toMvPoly (eqs.getD i []) =
        ∑ i ∈ (Finset.range eqs.length).filter P, coeffAt i * toMvPoly (eqs.getD i []) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
      simp only [Finset.mem_filter] at hnot
      have hneg : ¬ P m := fun h => hnot ⟨hm, h⟩
      dsimp only [coeffAt]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hneg), zero_mul]
    rw [hfilter]
    refine Finset.sum_nbij (fun m => toMvPoly (eqs.getD m [])) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (by simp [List.getD_eq_getElem?_getD, hm.1]))
    · intro m1 hm1 m2 hm2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm1 hm2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hm2.2 m1 hlt heq
      · exact hm1.2 m2 hgt heq.symm
    · intro e he
      rw [Finset.mem_coe] at he
      obtain ⟨m, ⟨hm, hme, hmin_m⟩, _⟩ := hfirst e he
      refine ⟨m, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hm, fun m' hm' => by rw [hme]; exact hmin_m m' hm'⟩), hme⟩
    · intro m hm
      simp only [Finset.mem_filter] at hm
      dsimp only [coeffAt]
      rw [ite_eq_left_iff.mpr (fun h => absurd hm.2 h), smul_eq_mul]
  choose toSp htoSp using exists_toMvPoly
  let qs : List SPoly := (List.range eqs.length).map (fun m => toSp (coeffAt m))
  refine ⟨qs, by simp [qs], ?_⟩
  rw [spEq_iff, toMvPoly_dot, toMvPoly_one, show qs.length = eqs.length by simp [qs]]
  trans ((List.range eqs.length).map (fun m => coeffAt m * toMvPoly (eqs.getD m []))).sum
  · congr 1
    apply List.map_congr_left
    intro m hm
    rw [List.mem_range] at hm
    have hget : qs.getD m [] = toSp (coeffAt m) := by simp [qs, List.getD_eq_getElem?_getD, hm]
    rw [hget, htoSp]
  · exact hsum_eq

private lemma checkTrue_complete {K : Type} [Field K] [NumberField K]
    (a : K) (l : AType) (hmin : minpoly ℚ a = polQ l) (p : PType)
    (hirredK : Irreducible (evalPF a (convP p)))
    (habs : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (evalPF a (convP p)))) :
    ∃ ct : CertTrue, checkTrue (convA l, convP p) ct = true := by
  let Ω := AlgebraicClosure K
  let lf := convA l
  let pf := convP p
  let fsp := spOfListF lf
  have hint_a : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hf_irred : Irreducible (polF lf) := by
    rw [polF_convA, ← hmin]; exact minpoly.irreducible hint_a
  let hK := evalPF a pf
  have hK_ne : hK ≠ 0 := hirredK.ne_zero
  set d := hK.totalDegree
  have hd1 : 1 ≤ d := totalDegree_pos_of_not_isUnit hK_ne hirredK.not_isUnit
  have univ_to_sp : ∀ q : Polynomial ℚ, ∃ s : SPoly,
      toMvPoly s = Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) q :=
    fun q => exists_toMvPoly (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) q)
  have coeffIJ_univ : ∀ i j : ℕ, ∃ c : Polynomial ℚ,
      toMvPoly (spCoeffIJ pf i j) = Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) c := by
    intro i j
    refine ⟨(pf.map (fun t => if t.2.1 = i ∧ t.2.2 = j then polF t.1 else 0)).sum, ?_⟩
    unfold spCoeffIJ
    rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
    congr 1; apply List.map_congr_left; intro t _
    simp only [Function.comp_def]
    split_ifs
    · exact toMvPoly_spOfListF t.1
    · simp [toMvPoly_nil]
  have hhi_each : ∀ t ∈ pf, ∃ q : SPoly,
      d < t.2.1 + t.2.2 → spEq (spCoeffIJ pf t.2.1 t.2.2) (spMul fsp q) = true := by
    intro t _
    by_cases hgt : d < t.2.1 + t.2.2
    · obtain ⟨c, hc⟩ := coeffIJ_univ t.2.1 t.2.2
      have hzero_K : Polynomial.aeval a c = 0 := by
        have h1 : hK.coeff (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) = 0 :=
          coeff_eq_zero_of_totalDegree_lt le_rfl hgt
        rw [coeff_evalPF a pf t.2.1 t.2.2 (fun _ => a) rfl, hc] at h1
        have hcomp : MvPolynomial.aeval (fun _ : ℕ => a)
            (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) c) =
            Polynomial.aeval a c := by
          rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval (fun _ : ℕ => a))
            (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) c, MvPolynomial.aeval_X]
        rwa [hcomp] at h1
      have hdvd : polF lf ∣ c := by
        rw [polF_convA, ← hmin]
        exact minpoly.dvd ℚ a hzero_K
      rcases hdvd with ⟨q0, hq0⟩
      obtain ⟨qsp, hqsp⟩ := univ_to_sp q0
      refine ⟨qsp, fun _ => ?_⟩
      rw [spEq_iff, toMvPoly_mul, hc, hq0, map_mul, toMvPoly_spOfListF, hqsp]
    · exact ⟨[], fun h => absurd h hgt⟩
  have hhiQ_exists : ∃ hiQ : List SPoly, hiQ.length = pf.length ∧
      ∀ idx < pf.length,
        let t := pf.getD idx ([], 0, 0)
        let q := hiQ.getD idx []
        d < t.2.1 + t.2.2 → spEq (spCoeffIJ pf t.2.1 t.2.2) (spMul fsp q) = true := by
    choose fqf hfqf using fun idx : Fin pf.length => hhi_each pf[idx.1] (List.getElem_mem idx.2)
    refine ⟨(List.finRange pf.length).map fqf, by simp, fun idx hidx => ?_⟩
    have htget : pf.getD idx ([], 0, 0) = pf[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
    have hqget : ((List.finRange pf.length).map fqf).getD idx [] = fqf ⟨idx, hidx⟩ := by
      simp [List.getD_eq_getElem?_getD, hidx]
    rw [htget, hqget]
    exact hfqf ⟨idx, hidx⟩
  obtain ⟨hiQ, hhiLen, hhiAll⟩ := hhiQ_exists
  obtain ⟨i0, j0, hij0, hcoeff0_ne⟩ := exists_monom_of_totalDegree hK_ne
  obtain ⟨c0, hc0⟩ := coeffIJ_univ i0 j0
  have hndvd : ¬ (polF lf ∣ c0) := by
    intro hdvd
    rcases hdvd with ⟨q0, rfl⟩
    have h1 : hK.coeff (Finsupp.single 0 i0 + Finsupp.single 1 j0) = 0 := by
      rw [coeff_evalPF a pf i0 j0 (fun _ => a) rfl, hc0]
      have hcomp : MvPolynomial.aeval (fun _ : ℕ => a)
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) (polF lf * q0)) =
          Polynomial.aeval a (polF lf * q0) := by
        rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval (fun _ : ℕ => a))
          (MvPolynomial.X 0 : MvPolynomial ℕ ℚ), MvPolynomial.aeval_X]
      rw [hcomp, map_mul, polF_convA, ← hmin, minpoly.aeval, zero_mul]
    exact hcoeff0_ne h1
  rcases (hf_irred.coprime_iff_not_dvd.mpr hndvd).symm with ⟨u0_p, v0_p, huv0⟩
  obtain ⟨u0, hu0⟩ := univ_to_sp u0_p
  obtain ⟨v0, hv0⟩ := univ_to_sp v0_p
  have hbez0 : spEq (spAdd (spMul u0 (spCoeffIJ pf i0 j0)) (spMul v0 fsp)) spOne = true := by
    rw [spEq_iff, toMvPoly_add, toMvPoly_mul, toMvPoly_mul, toMvPoly_one, hu0, hv0, hc0,
      toMvPoly_spOfListF, ← map_mul, ← map_mul, ← map_add, huv0, map_one]
  have hcert_each : ∀ dk ∈ splits d, ∃ qs : List SPoly,
      qs.length = (sysEqs lf pf d dk.1 dk.2).length ∧
      spEq (spDot qs (sysEqs lf pf d dk.1 dk.2)) spOne = true := by
    intro dk hdk
    have hdk_props : 1 ≤ dk.1 ∧ dk.1 < d ∧ dk.2 ≤ dk.1 := by
      unfold splits at hdk
      rw [List.mem_flatten] at hdk
      rcases hdk with ⟨sub, hsub, hmem⟩
      rw [List.mem_map] at hsub
      rcases hsub with ⟨d1, hd1_r, rfl⟩
      rw [List.mem_range] at hd1_r
      split_ifs at hmem with hge
      · rw [List.mem_map] at hmem
        rcases hmem with ⟨k, hk_r, rfl⟩
        rw [List.mem_range] at hk_r
        exact ⟨hge, hd1_r, by omega⟩
      · simp at hmem
    rcases dk with ⟨d1, k⟩
    rcases hdk_props with ⟨hd1_ge, hd1_lt, hk_le⟩
    let eqs := sysEqs lf pf d d1 k
    let S : Finset (MvPolynomial ℕ ℚ) := (eqs.map toMvPoly).toFinset
    have htop : Ideal.span (S : Set (MvPolynomial ℕ ℚ)) = ⊤ := by
      by_contra hntop
      obtain ⟨x, hx⟩ := (weak_nullstellensatz (Ω := Ω) S).mp hntop
      have hx_eqs : ∀ e ∈ eqs, MvPolynomial.aeval x (toMvPoly e) = 0 := fun e he =>
        hx (toMvPoly e) (List.mem_toFinset.mpr (List.mem_map_of_mem he))
      let α' : Ω := x 0
      have hroot' : Polynomial.aeval α' (polF lf) = 0 := by
        have h0 := hx_eqs fsp (by simp [eqs, sysEqs, fsp])
        rwa [aeval_toMvPoly_spOfListF] at h0
      let d2 := d - d1
      let r' : MvPolynomial (Fin 2) Ω := buildPoly2d d1 (fun a b => x (uIdx d1 a b))
      let s' : MvPolynomial (Fin 2) Ω := buildPoly2d d2 (fun c e => x (vIdx d1 d2 c e))
      have hr'_deg : r'.totalDegree ≤ d1 :=
        totalDegree_le_of_coeffs_zero fun a b hab => by
          rw [buildPoly2d_coeff, ite_eq_right_iff.mpr (fun h => by omega)]
      have hs'_deg : s'.totalDegree ≤ d2 :=
        totalDegree_le_of_coeffs_zero fun c e hce => by
          rw [buildPoly2d_coeff, ite_eq_right_iff.mpr (fun h => by omega)]
      have hdeg_eval' : (evalPF α' pf).totalDegree ≤ d := by
        refine totalDegree_le_of_coeffs_zero fun i j hij => ?_
        by_cases hex : ∃ t ∈ pf, t.2.1 = i ∧ t.2.2 = j
        · rcases hex with ⟨t, ht, hti, htj⟩
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ht
          have htget : pf.getD idx ([], 0, 0) = pf[idx] := by simp [List.getD_eq_getElem?_getD, hidx]
          have hq := hhiAll idx hidx
          dsimp only at hq
          rw [htget, hti, htj] at hq
          have heq := (spEq_iff _ _).mp (hq hij)
          rw [coeff_evalPF α' pf i j (fun _ => α') rfl, heq, toMvPoly_mul, map_mul,
            aeval_toMvPoly_spOfListF, hroot', zero_mul]
        · exact coeff_evalPF_zero_of_not_mem α' pf i j (fun t ht h => hex ⟨t, ht, h⟩)
      have hprod_eq : r' * s' = evalPF α' pf := by
        ext μ
        rw [fin2_finsupp_eq μ]
        by_cases hle : μ 0 + μ 1 ≤ d
        · have hmem_dp : (μ 0, μ 1) ∈ degPairs d := by
            unfold degPairs
            rw [List.mem_flatten]
            refine ⟨_, List.mem_map.mpr ⟨μ 0, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
            rw [List.mem_flatten]
            refine ⟨[(μ 0, μ 1)], List.mem_map.mpr ⟨μ 1, List.mem_range.mpr (by omega), ?_⟩, by simp⟩
            simp [hle]
          have he := hx_eqs (spAdd (prodTerm d d1 (μ 0) (μ 1)) (spNeg (spCoeffIJ pf (μ 0) (μ 1))))
            (by simp [eqs, sysEqs]; exact Or.inr (Or.inr ⟨μ 0, μ 1, hmem_dp, rfl⟩))
          rw [toMvPoly_add, toMvPoly_neg, map_add, map_neg, add_neg_eq_zero] at he
          rw [aeval_prodTerm d d1 (μ 0) (μ 1) x r' s' hr'_deg hs'_deg
            (fun a b hab => by rw [buildPoly2d_coeff, ite_eq_left_iff.mpr (fun h => absurd hab h)])
            (fun c e hce => by rw [buildPoly2d_coeff, ite_eq_left_iff.mpr (fun h => absurd hce h)])] at he
          rw [← coeff_evalPF α' pf (μ 0) (μ 1) x rfl] at he
          exact he
        · have hgt : d < μ 0 + μ 1 := Nat.lt_of_not_ge hle
          have htm : (r' * s').totalDegree ≤ d := by
            have := le_trans (MvPolynomial.totalDegree_mul r' s') (Nat.add_le_add hr'_deg hs'_deg)
            omega
          rw [coeff_eq_zero_of_totalDegree_lt htm hgt, coeff_eq_zero_of_totalDegree_lt hdeg_eval' hgt]
      have hnorm : x (uIdx d1 k (d1 - k)) = 1 := by
        have h1 := hx_eqs (spAdd (spVar (uIdx d1 k (d1 - k))) (spNeg spOne))
          (by simp [eqs, sysEqs])
        rw [toMvPoly_add, toMvPoly_var, toMvPoly_neg, toMvPoly_one, map_add, map_neg, map_one,
          MvPolynomial.aeval_X, add_neg_eq_zero] at h1
        exact h1
      have hr'_c : r'.coeff (Finsupp.single 0 k + Finsupp.single 1 (d1 - k)) = 1 := by
        rw [buildPoly2d_coeff, ite_eq_left_iff.mpr (fun h => by omega), hnorm]
      have hr'_nu : ¬ IsUnit r' :=
        not_isUnit_of_ne_zero_deg (i := k) (j := d1 - k) (by omega) (by rw [hr'_c]; exact one_ne_zero)
      have hr'_ne : r' ≠ 0 := fun h => one_ne_zero (by rw [← hr'_c, h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
      have hcoeff0' : (evalPF α' pf).coeff (Finsupp.single 0 i0 + Finsupp.single 1 j0) ≠ 0 := by
        intro h0
        have hb := (spEq_iff _ _).mp hbez0
        rw [toMvPoly_add, toMvPoly_mul, toMvPoly_mul, toMvPoly_one] at hb
        have hev := congrArg (MvPolynomial.aeval (fun _ : ℕ => α')) hb
        rw [map_add, map_mul, map_mul, map_one, aeval_toMvPoly_spOfListF, hroot', mul_zero, add_zero] at hev
        rw [← coeff_evalPF α' pf i0 j0 (fun _ => α') rfl, h0, mul_zero] at hev
        exact zero_ne_one hev
      have heval'_ne : evalPF α' pf ≠ 0 := fun h => hcoeff0' (by rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
      have hs'_ne : s' ≠ 0 := fun h => heval'_ne (by rw [← hprod_eq, h, mul_zero])
      have heval'_deg : (evalPF α' pf).totalDegree = d :=
        le_antisymm hdeg_eval' (by have := totalDegree_ge_of_coeff_ne_zero hcoeff0'; omega)
      have hs'_deg_pos : 1 ≤ s'.totalDegree := by
        have htot := MvPolynomial.totalDegree_mul_of_isDomain hr'_ne hs'_ne
        rw [hprod_eq, heval'_deg] at htot
        omega
      have hs'_nu : ¬ IsUnit s' := by
        intro hu
        rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced] at hu
        omega
      have hroot'_Q : Polynomial.aeval α' (polQ l) = 0 := by rwa [← polF_convA]
      obtain ⟨σ, hσQ, hσα⟩ := exists_root_transport a l hmin α' hroot'_Q
      have hmap_eq : MvPolynomial.map σ (evalPF α' pf) =
          MvPolynomial.map (algebraMap K Ω) (evalPF a pf) := by
        rw [map_evalPF σ hσQ α' pf, hσα, map_evalPF (algebraMap K Ω) (fun _ => rfl) a pf]
      have hfac : MvPolynomial.map (algebraMap K Ω) (evalPF a pf) =
          MvPolynomial.map σ r' * MvPolynomial.map σ s' := by
        rw [← hmap_eq, ← hprod_eq, map_mul]
      have hnu_map : ∀ {P : MvPolynomial (Fin 2) Ω}, P ≠ 0 → ¬ IsUnit P → ¬ IsUnit (MvPolynomial.map σ P) := by
        intro P hP0 hPnu
        obtain ⟨i, j, hij, hcij⟩ := exists_monom_of_totalDegree hP0
        have hpos : 1 ≤ i + j := by
          have := totalDegree_pos_of_not_isUnit hP0 hPnu
          omega
        refine not_isUnit_of_ne_zero_deg hpos ?_
        rw [MvPolynomial.coeff_map]
        intro h0
        exact hcij (σ.injective (by rw [h0, map_zero]))
      rcases habs.isUnit_or_isUnit hfac with h1 | h2
      · exact hnu_map hr'_ne hr'_nu h1
      · exact hnu_map hs'_ne hs'_nu h2
    exact exists_spDot_of_mem_span eqs htop
  choose fcert hfcert using fun idx : Fin (splits d).length =>
    hcert_each (splits d)[idx.1] (List.getElem_mem idx.2)
  let certs : List (List SPoly) := (List.finRange (splits d).length).map fcert
  refine ⟨(((d, hiQ), (i0, j0)), ((u0, v0), certs)), ?_⟩
  simp only [checkTrue, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨hd1, hhiLen⟩, ?_⟩, hij0⟩, hbez0⟩, by simp [certs]⟩, ?_⟩
  · intro idx hidx
    split_ifs with hgt
    · exact hhiAll idx hidx hgt
    · rfl
  · intro idx hidx
    have hdk : (splits d).getD idx (0, 0) = (splits d)[idx] := by
      simp [List.getD_eq_getElem?_getD, hidx]
    have hqc : certs.getD idx [] = fcert ⟨idx, hidx⟩ := by
      simp [certs, List.getD_eq_getElem?_getD, hidx]
    rw [hdk, hqc]
    exact hfcert ⟨idx, hidx⟩

private lemma checkFalse_sound {K : Type} [Field K] [NumberField K]
    (a : K) (l : AType) (hmin : minpoly ℚ a = polQ l) (p : PType)
    (cf : CertFalse) (hck : checkFalse (convA l, convP p) cf = true) :
    ¬ Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (evalPF a (convP p))) := by
  let Ω := AlgebraicClosure K
  let lf := convA l
  let pf := convP p
  rcases cf with ⟨⟨⟨⟨m, g⟩, ⟨A, Q0⟩⟩, ⟨⟨R, S⟩, Q1⟩⟩, ⟨⟨⟨i1, j1⟩, ⟨u1, v1⟩⟩, ⟨⟨i2, j2⟩, ⟨u2, v2⟩⟩⟩⟩
  simp only [checkFalse, Bool.and_eq_true, decide_eq_true_eq, fracIsZero_iff, fracVal_add,
    fracVal_neg, fracVal_one, add_neg_eq_zero, spEq_iff] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨hm1, hglen⟩, hglead⟩, hfA⟩, hRS⟩, hij1⟩, hbez1⟩, hij2⟩, hbez2⟩
  obtain ⟨hg_deg, hg_monic⟩ := polF_monic_of_cert g m hglen hglead
  have hg_pos : 0 < (Polynomial.map (algebraMap ℚ Ω) (polF g)).degree := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ Ω).injective,
      Polynomial.degree_eq_natDegree (hg_monic.ne_zero), hg_deg]
    exact WithBot.coe_pos.mpr hm1
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (Polynomial.map (algebraMap ℚ Ω) (polF g)) (ne_of_gt hg_pos)
  have hβ_root : Polynomial.aeval β (polF g) = 0 := by
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
  let α' : Ω := Polynomial.aeval β (polF A)
  have hα'_root : Polynomial.aeval α' (polF lf) = 0 := by
    have h1 := congrArg (evalZXY β) hfA
    rw [evalZXY_spEvalUnivF, toMvPoly_mul, map_mul, evalZXY_spOfListF, hβ_root, map_zero,
      zero_mul] at h1
    exact MvPolynomial.C_injective (Fin 2) Ω (by simpa using h1)
  have hprod : evalPF β R * evalPF β S = evalPF α' pf := by
    have h1 := congrArg (evalZXY β) hRS
    rw [toMvPoly_add, toMvPoly_mul, toMvPoly_neg, toMvPoly_mul, map_add, map_mul, map_neg, map_mul,
      evalZXY_spOfPF, evalZXY_spOfPF, evalZXY_spOfPFSub, evalZXY_spOfListF, hβ_root, map_zero,
      zero_mul, add_neg_eq_zero] at h1
    exact h1
  have hR_coeff : (evalPF β R).coeff (Finsupp.single 0 i1 + Finsupp.single 1 j1) ≠ 0 := by
    intro h0
    rw [toMvPoly_add, toMvPoly_mul, toMvPoly_mul, toMvPoly_one] at hbez1
    have hev := congrArg (MvPolynomial.aeval (fun _ : ℕ => β)) hbez1
    rw [map_add, map_mul, map_mul, map_one, aeval_toMvPoly_spOfListF, hβ_root, mul_zero, add_zero] at hev
    rw [← coeff_evalPF β R i1 j1 (fun _ => β) rfl, h0, mul_zero] at hev
    exact zero_ne_one hev
  have hS_coeff : (evalPF β S).coeff (Finsupp.single 0 i2 + Finsupp.single 1 j2) ≠ 0 := by
    intro h0
    rw [toMvPoly_add, toMvPoly_mul, toMvPoly_mul, toMvPoly_one] at hbez2
    have hev := congrArg (MvPolynomial.aeval (fun _ : ℕ => β)) hbez2
    rw [map_add, map_mul, map_mul, map_one, aeval_toMvPoly_spOfListF, hβ_root, mul_zero, add_zero] at hev
    rw [← coeff_evalPF β S i2 j2 (fun _ => β) rfl, h0, mul_zero] at hev
    exact zero_ne_one hev
  have hα'_Q : Polynomial.aeval α' (polQ l) = 0 := by rwa [← polF_convA]
  obtain ⟨σ, hσQ, hσα⟩ := exists_root_transport a l hmin α' hα'_Q
  intro hirred
  have hfac : MvPolynomial.map (algebraMap K Ω) (evalPF a pf) =
      MvPolynomial.map σ (evalPF β R) * MvPolynomial.map σ (evalPF β S) := by
    rw [← map_mul, hprod, map_evalPF σ hσQ α' pf, hσα, map_evalPF (algebraMap K Ω) (fun _ => rfl) a pf]
  have hnu_map : ∀ {P : MvPolynomial (Fin 2) Ω} {i j : ℕ}, 1 ≤ i + j →
      P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0 →
      ¬ IsUnit (MvPolynomial.map σ P) := by
    intro P i j hij hc
    refine not_isUnit_of_ne_zero_deg hij ?_
    rw [MvPolynomial.coeff_map]
    intro h0
    exact hc (σ.injective (by rw [h0, map_zero]))
  rcases hirred.isUnit_or_isUnit hfac with h1 | h2
  · exact hnu_map hij1 hR_coeff h1
  · exact hnu_map hij2 hS_coeff h2

private lemma checkFalse_complete {K : Type} [Field K] [NumberField K]
    (a : K) (l : AType) (hmin : minpoly ℚ a = polQ l) (p : PType)
    (hirredK : Irreducible (evalPF a (convP p)))
    (hnot : ¬ Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (evalPF a (convP p)))) :
    ∃ cf : CertFalse, checkFalse (convA l, convP p) cf = true := by
  let Ω := AlgebraicClosure K
  let α : Ω := algebraMap K Ω a
  let lf := convA l
  let pf := convP p
  have hmap : MvPolynomial.map (algebraMap K Ω) (evalPF a pf) = evalPF α pf :=
    map_evalPF (algebraMap K Ω) (fun _ => rfl) a pf
  rw [hmap] at hnot
  have hK_ne : evalPF a pf ≠ 0 := hirredK.ne_zero
  obtain ⟨i0, j0, hij0, hc0⟩ := exists_monom_of_totalDegree hK_ne
  have hd_pos : 1 ≤ (evalPF a pf).totalDegree := totalDegree_pos_of_not_isUnit hK_ne hirredK.not_isUnit
  have hα_nu : ¬ IsUnit (evalPF α pf) := by
    refine not_isUnit_of_ne_zero_deg (i := i0) (j := j0) (by omega) ?_
    rw [← hmap, MvPolynomial.coeff_map]
    intro h0
    exact hc0 ((algebraMap K Ω).injective (by rw [h0, map_zero]))
  have hfac_ex : ∃ r s : MvPolynomial (Fin 2) Ω, evalPF α pf = r * s ∧ ¬ IsUnit r ∧ ¬ IsUnit s := by
    by_contra hall
    push Not at hall
    refine hnot ⟨hα_nu, fun r s hrs => ?_⟩
    by_contra hnb
    push Not at hnb
    exact hnb.2 (hall r s hrs hnb.1)
  rcases hfac_ex with ⟨r, s, hrs, hru, hsu⟩
  have hα_ne : evalPF α pf ≠ 0 := by
    intro h0; rw [← hmap] at h0
    have := congrArg (fun x => x.coeff (Finsupp.single 0 i0 + Finsupp.single 1 j0)) h0
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact hc0 ((algebraMap K Ω).injective (by rw [this, map_zero]))
  have hr_ne : r ≠ 0 := fun h => hα_ne (by rw [hrs, h, zero_mul])
  have hs_ne : s ≠ 0 := fun h => hα_ne (by rw [hrs, h, mul_zero])
  let Sfin : Finset Ω :=
    insert α ((r.support.image (fun μ => r.coeff μ)) ∪
      (s.support.image (fun μ => s.coeff μ)))
  let L := IntermediateField.adjoin ℚ (Sfin : Set Ω)
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have : Algebra.IsAlgebraic K Ω := AlgebraicClosure.isAlgebraic K
  have halg_Ω : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  have : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (halg_Ω.isAlgebraic x).isIntegral)
  obtain ⟨β_L, hβ_gen⟩ := Field.exists_primitive_element ℚ L
  let β : Ω := β_L.1
  have hβ_int : IsIntegral ℚ β := (halg_Ω.isAlgebraic β).isIntegral
  let gpoly : Polynomial ℚ := minpoly ℚ β
  have hg_monic : gpoly.Monic := minpoly.monic hβ_int
  have hg_irred : Irreducible gpoly := minpoly.irreducible hβ_int
  have hg_deg_pos : 1 ≤ gpoly.natDegree := minpoly.natDegree_pos hβ_int
  have hrep : ∀ z ∈ Sfin, ∃ q : Polynomial ℚ, Polynomial.aeval β q = z := by
    intro z hz
    let zL : L := ⟨z, IntermediateField.subset_adjoin ℚ (Sfin : Set Ω) hz⟩
    have hmem : zL ∈ IntermediateField.adjoin ℚ ({β_L} : Set L) := by
      rw [hβ_gen]; trivial
    have hβL_alg : IsAlgebraic ℚ β_L := (Algebra.IsAlgebraic.of_finite ℚ L).isAlgebraic β_L
    have hmem_ad : zL ∈ Algebra.adjoin ℚ ({β_L} : Set L) := by
      have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hβL_alg
      change zL ∈ (IntermediateField.adjoin ℚ ({β_L} : Set L)).toSubalgebra at hmem
      rwa [hsub] at hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem_ad
    rcases hmem_ad with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have := congrArg (IntermediateField.val L) hq
    simpa [β, zL, Polynomial.aeval_algHom_apply] using this
  let m := gpoly.natDegree
  let g : List Frac := (List.range (m + 1)).map (fun k => ofRat (gpoly.coeff k))
  have hglen : g.length = m + 1 := by simp [g]
  have hglead : fracVal (g.getD m fracZero) = 1 := by
    have hgd : g.getD m fracZero = ofRat (gpoly.coeff m) := by simp [g, List.getD_eq_getElem?_getD]
    rw [hgd, fracVal_ofRat]
    exact hg_monic.leadingCoeff
  have hpolF_g : polF g = gpoly := by
    ext k
    rw [polF_coeff, hglen]
    by_cases hk : k < m + 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hk h)]
      have hgd : g.getD k fracZero = ofRat (gpoly.coeff k) := by
        simp [g, List.getD_eq_getElem?_getD, hk]
      rw [hgd, fracVal_ofRat]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  obtain ⟨Apoly, hApoly⟩ := hrep α (Finset.mem_insert_self _ _)
  obtain ⟨A, hA⟩ := exists_listF_of_poly Apoly
  have hfA_zero : Polynomial.aeval β ((polF lf).comp Apoly) = 0 := by
    rw [Polynomial.aeval_comp, hApoly, polF_convA]
    have h1 : Polynomial.aeval α (polQ l) = algebraMap K Ω (Polynomial.aeval a (polQ l)) :=
      Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ K Ω) a (polQ l)
    rw [h1, ← hmin, minpoly.aeval, map_zero]
  obtain ⟨Q0_poly, hQ0_poly⟩ := minpoly.dvd ℚ β hfA_zero
  obtain ⟨Q0, hQ0⟩ := exists_toMvPoly (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) Q0_poly)
  have hfA_eq : spEq (spEvalUnivF lf (spOfListF A)) (spMul (spOfListF g) Q0) = true := by
    rw [spEq_iff, toMvPoly_spEvalUnivF, toMvPoly_spOfListF, toMvPoly_mul, toMvPoly_spOfListF,
      hA, hpolF_g, hQ0]
    have hcomp : Polynomial.aeval (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) Apoly) (polF lf) =
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) ((polF lf).comp Apoly) := by
      rw [Polynomial.aeval_comp]
    rw [hcomp, hQ0_poly, map_mul]
  have build_lift : ∀ (P : MvPolynomial (Fin 2) Ω),
      (∀ μ ∈ P.support, P.coeff μ ∈ Sfin) →
      ∃ RP : PFType, evalPF β RP = P := by
    intro P hP
    let lst := P.support.toList
    have hmem_fn : ∀ μ : Fin 2 →₀ ℕ, ∃ v : List Frac,
        μ ∈ P.support → Polynomial.aeval β (polF v) = P.coeff μ := by
      intro μ
      by_cases h : μ ∈ P.support
      · obtain ⟨q, hq⟩ := hrep _ (hP μ h)
        obtain ⟨v, hv⟩ := exists_listF_of_poly q
        exact ⟨v, fun _ => by rw [hv, hq]⟩
      · exact ⟨[], fun h' => absurd h' h⟩
    choose fv hfv using hmem_fn
    refine ⟨lst.map (fun μ => (fv μ, μ 0, μ 1)), ?_⟩
    unfold evalPF
    rw [List.map_map]
    have hsum : (lst.map (fun μ => MvPolynomial.C (Polynomial.aeval β (polF (fv μ))) *
        MvPolynomial.X 0 ^ (μ 0) * MvPolynomial.X 1 ^ (μ 1))).sum =
        ∑ μ ∈ P.support, MvPolynomial.monomial μ (P.coeff μ) := by
      have htoL : ∑ μ ∈ P.support, MvPolynomial.monomial μ (P.coeff μ) =
          (lst.map (fun μ => MvPolynomial.monomial μ (P.coeff μ))).sum := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe]
        change _ = ((P.support.toList : Multiset (Fin 2 →₀ ℕ)).map (fun μ => MvPolynomial.monomial μ (P.coeff μ))).sum
        rw [Finset.coe_toList]; rfl
      rw [htoL]
      congr 1
      apply List.map_congr_left
      intro μ hμ
      have hμs : μ ∈ P.support := Finset.mem_toList.mp hμ
      rw [hfv μ hμs, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
        ← fin2_finsupp_eq μ]
    exact hsum.trans P.as_sum.symm
  obtain ⟨R, hR⟩ := build_lift r (fun μ hμ =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ)))
  obtain ⟨S, hS⟩ := build_lift s (fun μ hμ =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hμ)))
  let D := toMvPoly (spAdd (spMul (spOfPF R) (spOfPF S)) (spNeg (spOfPFSub pf (spOfListF A))))
  have hD_vanish : evalZXY β D = 0 := by
    dsimp [D]
    rw [toMvPoly_add, toMvPoly_mul, toMvPoly_neg, map_add, map_mul, map_neg,
      evalZXY_spOfPF, evalZXY_spOfPF, evalZXY_spOfPFSub, hR, hS, hA, hApoly, hrs, add_neg_cancel]
  have hD_supp : ∀ μ ∈ D.support, ∀ k, 2 < k → μ k = 0 := by
    have hcoeff_zero : ∀ (s : SPoly), (∀ t ∈ s, t.2.length ≤ 3) →
        ∀ (μ : ℕ →₀ ℕ) (k : ℕ), 2 < k → μ k ≠ 0 → (toMvPoly s).coeff μ = 0 := by
      intro s hs μ k hk hμk
      unfold toMvPoly
      induction s with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_monomial]
        have htl := ih (fun t ht => hs t (by simp [ht]))
        have hne : monToFinsupp hd.2 ≠ μ := by
          intro heq
          have hval := congrArg (fun f => f k) heq
          rw [monToFinsupp_apply] at hval
          have hlen := hs hd (by simp)
          have : hd.2.length ≤ k := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this] at hval
          exact hμk hval.symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_add, htl]
    have hlen_ofListF : ∀ v : List Frac, ∀ t ∈ spOfListF v, t.2.length ≤ 3 := by
      intro v t ht; unfold spOfListF at ht; rw [List.mem_map] at ht
      rcases ht with ⟨k, _, rfl⟩; simp
    have hlen_neg : ∀ s, (∀ t ∈ s, t.2.length ≤ 3) → ∀ t ∈ spNeg s, t.2.length ≤ 3 := by
      intro s hs t ht; unfold spNeg at ht; rw [List.mem_map] at ht
      rcases ht with ⟨u, hu, rfl⟩; exact hs u hu
    have hlen_scale : ∀ c s, (∀ t ∈ s, t.2.length ≤ 3) → ∀ t ∈ spScale c s, t.2.length ≤ 3 := by
      intro c s hs t ht; unfold spScale at ht; rw [List.mem_map] at ht
      rcases ht with ⟨u, hu, rfl⟩; exact hs u hu
    have hlen_mul : ∀ s1 s2, (∀ t ∈ s1, t.2.length ≤ 3) → (∀ t ∈ s2, t.2.length ≤ 3) →
        ∀ t ∈ spMul s1 s2, t.2.length ≤ 3 := by
      intro s1 s2 h1 h2 t ht
      unfold spMul at ht; rw [List.mem_flatten] at ht
      rcases ht with ⟨sub, hsub, hmem⟩
      rw [List.mem_map] at hsub; rcases hsub with ⟨t1, ht1, rfl⟩
      rw [List.mem_map] at hmem; rcases hmem with ⟨t2, ht2, rfl⟩
      simp only [monAdd, List.length_map, List.length_range]
      exact max_le (h1 t1 ht1) (h2 t2 ht2)
    have hlen_pow : ∀ s k, (∀ t ∈ s, t.2.length ≤ 3) → ∀ t ∈ spPow s k, t.2.length ≤ 3 := by
      intro s k hs
      induction k with
      | zero => intro t ht; simp [spPow, spOne] at ht; rcases ht with ⟨_, rfl⟩; simp
      | succ k ih => exact hlen_mul s (spPow s k) hs ih
    have hlen_evalUniv : ∀ v s, (∀ t ∈ s, t.2.length ≤ 3) → ∀ t ∈ spEvalUnivF v s, t.2.length ≤ 3 := by
      intro v s hs t ht
      unfold spEvalUnivF at ht; rw [List.mem_flatten] at ht
      rcases ht with ⟨sub, hsub, hmem⟩; rw [List.mem_map] at hsub; rcases hsub with ⟨k, _, rfl⟩
      exact hlen_scale _ _ (hlen_pow s k hs) t hmem
    have hlen_ofPF : ∀ X : PFType, ∀ t ∈ spOfPF X, t.2.length ≤ 3 := by
      intro X t ht; unfold spOfPF at ht; rw [List.mem_flatten] at ht
      rcases ht with ⟨sub, hsub, hmem⟩; rw [List.mem_map] at hsub; rcases hsub with ⟨u, _, rfl⟩
      exact hlen_mul _ _ (hlen_ofListF u.1) (fun z hz => by simp at hz; rcases hz with ⟨_, rfl⟩; simp) t hmem
    have hlen_ofPFSub : ∀ X : PFType, ∀ s, (∀ t ∈ s, t.2.length ≤ 3) → ∀ t ∈ spOfPFSub X s, t.2.length ≤ 3 := by
      intro X s hs t ht; unfold spOfPFSub at ht; rw [List.mem_flatten] at ht
      rcases ht with ⟨sub, hsub, hmem⟩; rw [List.mem_map] at hsub; rcases hsub with ⟨u, _, rfl⟩
      exact hlen_mul _ _ (hlen_evalUniv u.1 s hs) (fun z hz => by simp at hz; rcases hz with ⟨_, rfl⟩; simp) t hmem
    intro μ hμ k hk
    by_contra hμk
    have hz : D.coeff μ = 0 := hcoeff_zero _ (fun t ht => by
      rw [spAdd, List.mem_append] at ht
      rcases ht with h1 | h2
      · exact hlen_mul _ _ (hlen_ofPF R) (hlen_ofPF S) t h1
      · exact hlen_neg _ (hlen_ofPFSub pf _ (hlen_ofListF A)) t h2) μ k hk hμk
    exact MvPolynomial.mem_support_iff.mp hμ hz
  let slicePoly (i j : ℕ) : Polynomial ℚ :=
    ∑ μ ∈ D.support.filter (fun μ => μ 1 = i ∧ μ 2 = j), Polynomial.monomial (μ 0) (D.coeff μ)
  have hD_decomp : D = ∑ ij ∈ D.support.image (fun μ => (μ 1, μ 2)),
      Polynomial.aeval (MvPolynomial.X 0) (slicePoly ij.1 ij.2) *
      MvPolynomial.X 1 ^ ij.1 * MvPolynomial.X 2 ^ ij.2 := by
    have hpart : D = ∑ ij ∈ D.support.image (fun μ => (μ 1, μ 2)),
        ∑ μ ∈ D.support.filter (fun μ => μ 1 = ij.1 ∧ μ 2 = ij.2),
          MvPolynomial.monomial μ (D.coeff μ) := by
      conv_lhs => rw [D.as_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (t := D.support.image (fun μ => (μ 1, μ 2)))
        (g := fun μ => (μ 1, μ 2)) (fun μ hμ => Finset.mem_image_of_mem _ hμ)]
      refine Finset.sum_congr rfl fun ij _ => ?_
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext μ
      simp [Prod.ext_iff]
    conv_lhs => rw [hpart]
    refine Finset.sum_congr rfl fun ij _ => ?_
    dsimp [slicePoly]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [Finset.mem_filter] at hμ
    rcases hμ with ⟨hμs, h1, h2⟩
    have hμ_eq : μ = Finsupp.single 0 (μ 0) + Finsupp.single 1 (μ 1) + Finsupp.single 2 (μ 2) := by
      ext k
      match k with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | k + 3 =>
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        have h0 : μ (k + 3) = 0 := hD_supp μ hμs (k + 3) (by omega)
        rw [h0]
        simp
    rw [Polynomial.aeval_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial,
      mul_one, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
      ← h1, ← h2, ← hμ_eq]
  have hslice_dvd : ∀ ij ∈ D.support.image (fun μ => (μ 1, μ 2)), gpoly ∣ slicePoly ij.1 ij.2 := by
    intro ij hij
    apply minpoly.dvd ℚ β
    have h0 := congrArg (fun x => x.coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2)) hD_vanish
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hD_decomp, map_sum, MvPolynomial.coeff_sum] at h0
    have hterm : ∀ xy ∈ D.support.image (fun μ => (μ 1, μ 2)),
        (evalZXY β (Polynomial.aeval (MvPolynomial.X 0) (slicePoly xy.1 xy.2) *
            MvPolynomial.X 1 ^ xy.1 * MvPolynomial.X 2 ^ xy.2)).coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2) =
        if xy = ij then Polynomial.aeval β (slicePoly ij.1 ij.2) else 0 := by
      intro xy _
      rw [map_mul, map_mul, map_pow, map_pow, evalZXY_aeval_X0]
      have hX1 : evalZXY β (MvPolynomial.X 1) = MvPolynomial.X 0 := MvPolynomial.eval₂Hom_X' _ _ 1
      have hX2 : evalZXY β (MvPolynomial.X 2) = MvPolynomial.X 1 := MvPolynomial.eval₂Hom_X' _ _ 2
      rw [hX1, hX2, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      have heq : (Finsupp.single (0 : Fin 2) xy.1 + Finsupp.single (1 : Fin 2) xy.2 =
          Finsupp.single (0 : Fin 2) ij.1 + Finsupp.single (1 : Fin 2) ij.2) ↔ xy = ij := by
        constructor
        · intro h
          have a0 := congrArg (fun f => f 0) h; have a1 := congrArg (fun f => f 1) h
          simp at a0 a1; exact Prod.ext a0 a1
        · rintro rfl; rfl
      by_cases hxy : xy = ij
      · subst hxy; simp
      · rw [ite_eq_right_iff.mpr (fun h => absurd (heq.mp h) hxy),
          ite_eq_right_iff.mpr (fun h => absurd h hxy)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
    simpa [hij] using h0
  have hslice_dvd_all : ∀ ij : ℕ × ℕ, gpoly ∣ slicePoly ij.1 ij.2 := by
    intro ij
    by_cases h : ij ∈ D.support.image (fun μ => (μ 1, μ 2))
    · exact hslice_dvd ij h
    · have hempty : D.support.filter (fun μ => μ 1 = ij.1 ∧ μ 2 = ij.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro μ hμ ⟨h1, h2⟩
        exact h (Finset.mem_image.mpr ⟨μ, hμ, Prod.ext h1 h2⟩)
      have hz : slicePoly ij.1 ij.2 = 0 := by dsimp [slicePoly]; rw [hempty, Finset.sum_empty]
      rw [hz]; exact dvd_zero gpoly
  choose qSlice hqSlice using hslice_dvd_all
  let Q1_mv : MvPolynomial ℕ ℚ :=
    ∑ ij ∈ D.support.image (fun μ => (μ 1, μ 2)),
      Polynomial.aeval (MvPolynomial.X 0) (qSlice ij) * MvPolynomial.X 1 ^ ij.1 * MvPolynomial.X 2 ^ ij.2
  have hQ1_eq : D = Polynomial.aeval (MvPolynomial.X 0) gpoly * Q1_mv := by
    rw [hD_decomp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [hqSlice ij, map_mul]
    ring
  obtain ⟨Q1, hQ1⟩ := exists_toMvPoly Q1_mv
  have hRS_ok : spEq (spAdd (spMul (spOfPF R) (spOfPF S)) (spNeg (spOfPFSub pf (spOfListF A))))
      (spMul (spOfListF g) Q1) = true := by
    rw [spEq_iff, toMvPoly_mul, toMvPoly_spOfListF, hpolF_g, hQ1]
    exact hQ1_eq
  have build_nu : ∀ (P : MvPolynomial (Fin 2) Ω) (RP : PFType),
      evalPF β RP = P → P ≠ 0 → ¬ IsUnit P →
      ∃ i j : ℕ, 1 ≤ i + j ∧ ∃ u v : SPoly,
        spEq (spAdd (spMul u (spCoeffIJ RP i j)) (spMul v (spOfListF g))) spOne = true := by
    intro P RP hRP hP0 hPnu
    obtain ⟨i, j, hij, hcij⟩ := exists_monom_of_totalDegree hP0
    have hpos : 1 ≤ i + j := by
      have := totalDegree_pos_of_not_isUnit hP0 hPnu
      omega
    let cpoly : Polynomial ℚ := (RP.map (fun t => if t.2.1 = i ∧ t.2.2 = j then polF t.1 else 0)).sum
    have hc_eq : toMvPoly (spCoeffIJ RP i j) = Polynomial.aeval (MvPolynomial.X 0) cpoly := by
      unfold spCoeffIJ
      rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
      congr 1; apply List.map_congr_left; intro t _
      simp only [Function.comp_def]; split_ifs
      · exact toMvPoly_spOfListF t.1
      · simp [toMvPoly_nil]
    have hndvd : ¬ (gpoly ∣ cpoly) := by
      intro hdvd
      rcases hdvd with ⟨q0, hq0⟩
      have h0 : P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) = 0 := by
        rw [← hRP, coeff_evalPF β RP i j (fun _ => β) rfl, hc_eq]
        have hcomp : MvPolynomial.aeval (fun _ : ℕ => β)
            (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) cpoly) =
            Polynomial.aeval β cpoly := by
          rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval (fun _ : ℕ => β))
            (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) cpoly, MvPolynomial.aeval_X]
        rw [hcomp, hq0, map_mul, minpoly.aeval, zero_mul]
      exact hcij h0
    rcases (hg_irred.coprime_iff_not_dvd.mpr hndvd).symm with ⟨up, vp, huv⟩
    obtain ⟨u, hu⟩ := exists_toMvPoly (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) up)
    obtain ⟨v, hv⟩ := exists_toMvPoly (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial ℕ ℚ) vp)
    refine ⟨i, j, hpos, u, v, ?_⟩
    rw [spEq_iff, toMvPoly_add, toMvPoly_mul, toMvPoly_mul, toMvPoly_one, hu, hv, hc_eq,
      toMvPoly_spOfListF, hpolF_g, ← map_mul, ← map_mul, ← map_add, huv, map_one]
  obtain ⟨i1, j1, hij1, u1, v1, hbez1⟩ := build_nu r R hR hr_ne hru
  obtain ⟨i2, j2, hij2, u2, v2, hbez2⟩ := build_nu s S hS hs_ne hsu
  refine ⟨((((m, g), (A, Q0)), ((R, S), Q1)), (((i1, j1), (u1, v1)), ((i2, j2), (u2, v2)))), ?_⟩
  simp only [checkFalse, Bool.and_eq_true, decide_eq_true_eq, fracIsZero_iff, fracVal_add,
    fracVal_neg, fracVal_one, add_neg_eq_zero]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hg_deg_pos, hglen⟩, hglead⟩, hfA_eq⟩, hRS_ok⟩, hij1⟩, hbez1⟩, hij2⟩, hbez2⟩

/-! ## Section 7: Partrec search assembly -/

set_option synthInstance.maxSize 2048 in
private lemma partrec_search :
    ∃ G : AType × PType →. Bool, Partrec G ∧
      ∀ u, (∃ c : Cert, verify u c = true) →
        ∃ c : Cert, c.1 ∈ G u ∧ verify u c = true := by
  let decC : ℕ → Cert := fun n => (Encodable.decode (α := Cert) n).getD default
  have hdec : Computable decC := (Primrec.option_getD_default.comp Primrec.decode).to_comp
  have htest : Computable₂ (fun u n => verify u (decC n)) :=
    (computable_verify.comp Computable.fst (hdec.comp Computable.snd)).to₂
  let s : AType × PType →. Cert := fun u => (Nat.rfind (fun n => verify u (decC n))).map decC
  have hs : Partrec s := (Partrec.rfind htest.partrec₂).map (hdec.comp Computable.snd).to₂
  let G : AType × PType →. Bool := fun u => (s u).map Prod.fst
  have hG : Partrec G := hs.map (Computable.fst.comp Computable.snd).to₂
  refine ⟨G, hG, ?_⟩
  rintro u ⟨c, hc⟩
  have hdec_enc : decC (Encodable.encode c) = c := by
    dsimp [decC]
    rw [Encodable.encodek]
    rfl
  have he : verify u (decC (Encodable.encode c)) = true := by
    rw [hdec_enc]; exact hc
  obtain ⟨n, hn, _⟩ := Nat.rfind_min' (p := fun n => verify u (decC n)) (m := Encodable.encode c) he
  have hspec : verify u (decC n) = true := (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm
  exact ⟨decC n, Part.mem_map Prod.fst (Part.mem_map decC hn), hspec⟩

lemma main_proof :
    ∃ G : AType × PType →. Bool, Partrec G ∧
      ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : AType),
        (minpoly ℚ a = polQ l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤) →
        ∀ p : PType, Irreducible (evalPF a (convP p)) →
          ∃ b ∈ G (l, p),
            (b = true ↔ Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (evalPF a (convP p)))) := by
  obtain ⟨G, hG, hG_spec⟩ := partrec_search
  refine ⟨G, hG, ?_⟩
  intro K _ _ a l hval p hirred
  have hex : ∃ c : Cert, verify (l, p) c = true := by
    by_cases habs : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (evalPF a (convP p)))
    · obtain ⟨ct, hct⟩ := checkTrue_complete a l hval.1 p hirred habs
      exact ⟨(true, ct, default), hct⟩
    · obtain ⟨cf, hcf⟩ := checkFalse_complete a l hval.1 p hirred habs
      exact ⟨(false, default, cf), hcf⟩
  obtain ⟨c, hc_mem, hc_ok⟩ := hG_spec (l, p) hex
  refine ⟨c.1, hc_mem, ?_⟩
  cases hc1 : c.1 with
  | true =>
    simp only [true_iff]
    have hct : checkTrue (convA l, convP p) c.2.1 = true := by
      simpa [verify, verifyF, hc1] using hc_ok
    exact checkTrue_sound a l hval.1 p c.2.1 hct
  | false =>
    simp only [Bool.false_eq_true, false_iff]
    have hcf : checkFalse (convA l, convP p) c.2.2 = true := by
      simpa [verify, verifyF, hc1] using hc_ok
    exact checkFalse_sound a l hval.1 p c.2.2 hcf

end FieldGeometricFactorTestProof

theorem Conjectures.CenterManuscripts.FieldGeometricFactorTest : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); ∃ G : A × P →. Bool, Partrec G ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Irreducible (H a p) → ∃ b ∈ G (l,p), (b = true ↔ Abs a p)) := by
  classical
  dsimp only
  obtain ⟨G, hG, hspec⟩ := FieldGeometricFactorTestProof.main_proof
  refine ⟨G, hG, ?_⟩
  intro K _ _ a l hval p hirred
  have hH_eq : (p.map (fun t => MvPolynomial.C (Polynomial.aeval a
      ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2 : ℚ × ℕ → Polynomial ℚ)).sum)) *
      MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum =
      FieldGeometricFactorTestAux.evalPF a (FieldGeometricFactorTestAux.convP p) :=
    (FieldGeometricFactorTestAux.evalPF_convP a p).symm
  rw [hH_eq] at hirred ⊢
  exact hspec K a l hval p hirred
