-- Adapted from the community proof Conjectures.LanglandsBridges.V4InnerRationalParabolicCocharacters.Alg in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 2436a4046f827b0f60cd5ab997b853effc3bf49b.
-- Import paths point to the compatible assembly copies.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy

namespace IRPC
noncomputable section
open MvPolynomial Matrix Filter IntermediateField
open RPar

section AlgClosPrime
variable (p : ℕ) [Fact p.Prime]
variable (B : Type) [Field B] [IsAlgClosed B] [CharP B p]

def algClosPrime : Subfield B :=
  letI := ZMod.algebra B p
  { carrier := {x : B | IsAlgebraic (ZMod p) x}
    zero_mem' := isAlgebraic_zero
    one_mem' := isAlgebraic_one, add_mem' := fun hx hy => isAlgebraic_iff_isIntegral.mpr
      ((isAlgebraic_iff_isIntegral.mp hx).add (isAlgebraic_iff_isIntegral.mp hy))
    neg_mem' := fun hx => isAlgebraic_iff_isIntegral.mpr
      (isAlgebraic_iff_isIntegral.mp hx).neg
    mul_mem' := fun hx hy => isAlgebraic_iff_isIntegral.mpr
      ((isAlgebraic_iff_isIntegral.mp hx).mul (isAlgebraic_iff_isIntegral.mp hy))
    inv_mem' := fun {x} hx => by
      have hx' : IsIntegral (ZMod p) x := isAlgebraic_iff_isIntegral.mp hx
      change IsAlgebraic (ZMod p) x⁻¹
      by_cases h0 : x = 0
      · rw [h0, show (0 : B)⁻¹ = 0 from DivisionRing.inv_zero]; exact isAlgebraic_zero
      · letI : Invertible x := invertibleOfNonzero h0
        obtain ⟨q, hm, hq⟩ := hx'
        let r : Polynomial (ZMod p) := q.reverse
        have hrev : r.eval₂ (algebraMap (ZMod p) B) x⁻¹ = 0 := by
          have := Polynomial.eval₂_reverse_mul_pow (algebraMap (ZMod p) B) x q
          rw [invOf_eq_inv] at this
          have hq' : r.eval₂ (algebraMap (ZMod p) B) x⁻¹ * x ^ q.natDegree =
              Polynomial.eval₂ (algebraMap (ZMod p) B) x q := by
            simpa [r] using this
          rw [hq] at hq'
          exact (mul_eq_zero.mp hq').resolve_right (pow_ne_zero _ h0)
        have hr0 : r ≠ 0 := by
          intro h
          exact hm.ne_zero (Polynomial.reverse_eq_zero.mp h)
        exact ⟨r, hr0, hrev⟩ }

lemma algClosPrime_isAlgClosed : IsAlgClosed (algClosPrime p B) := by
  letI := ZMod.algebra B p
  letI : Algebra (ZMod p) (algClosPrime p B) :=
    (ZMod.castHom (dvd_refl p) (algClosPrime p B)).toAlgebra
  refine IsAlgClosed.of_exists_root _ fun q hqm hqi => ?_
  have hqd : q.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hqm.ne_zero]
    intro h0
    have hdeg0 : q.natDegree = 0 := by exact_mod_cast h0
    exact hqi.not_isUnit (by
      have hcoeff : q.coeff 0 = 1 := by
        simpa [Polynomial.leadingCoeff, hdeg0] using hqm.leadingCoeff
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hcoeff, map_one]
      exact isUnit_one)
  let qB : Polynomial B := q.map (algClosPrime p B).subtype
  have hqB : qB.degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algClosPrime p B).subtype_injective]
    exact hqd
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root qB hqB
  have hqev : Polynomial.eval₂ (algClosPrime p B).subtype x q = 0 := by
    simpa [qB, Polynomial.IsRoot, Polynomial.eval_map] using hx
  have hix : IsIntegral (algClosPrime p B) x := ⟨q, hqm, hqev⟩
  have hx0 : IsIntegral (ZMod p) x := by
    obtain ⟨f, hfm, hfx⟩ := hix
    have hcoeff : ∀ k, IsIntegral (ZMod p) (f.coeff k : B) := fun k =>
      isAlgebraic_iff_isIntegral.mp (f.coeff k).property
    let S : Subalgebra (ZMod p) B :=
      Algebra.adjoin (ZMod p) (Set.range fun k : Fin (f.natDegree + 1) => (f.coeff k : B))
    haveI : Algebra.IsIntegral (ZMod p) S := ⟨fun s => by
      have hsB : IsIntegral (ZMod p) s.val := by
        refine Algebra.adjoin_induction
          (p := fun x _ => IsIntegral (ZMod p) x) ?_ ?_ ?_ ?_ s.property
        · rintro _ ⟨k, rfl⟩; exact hcoeff k
        · intro c; exact isIntegral_algebraMap
        · intro a b _ _ ha hb; exact ha.add hb
        · intro a b _ _ ha hb; exact ha.mul hb
      obtain ⟨q, hqm, hq0⟩ := hsB
      refine ⟨q, hqm, Subtype.ext ?_⟩
      change S.val.toRingHom (Polynomial.eval₂ (algebraMap (ZMod p) S) s q) = 0
      rw [Polynomial.hom_eval₂,
        show S.val.toRingHom.comp (algebraMap (ZMod p) S) = algebraMap (ZMod p) B from
          RingHom.ext_zmod _ _]
      exact hq0⟩
    have hxS : IsIntegral S x := by
      let fS : Polynomial S :=
        ∑ k : Fin (f.natDegree + 1), Polynomial.monomial k.val ⟨f.coeff k, Algebra.subset_adjoin ⟨k, rfl⟩⟩
      have hfS_coeff (k : ℕ) : fS.coeff k = ∑ j : Fin (f.natDegree + 1),
          (Polynomial.monomial j.val (⟨f.coeff j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S)).coeff k := by
        change Polynomial.lcoeff S k fS = _
        simp [fS, map_sum]
      have hfS_map : fS.map S.val.toRingHom = f.map (algClosPrime p B).subtype := by
        ext k
        rw [Polynomial.coeff_map, Polynomial.coeff_map, hfS_coeff]
        simp only [Polynomial.coeff_monomial]
        by_cases hk : k < f.natDegree + 1
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro j _ hj; simp [show j.val ≠ k from fun h => hj (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero fun j _ => by simp [show j.val ≠ k by omega]]
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k)]
      have hfmS : fS.Monic := by
        have hfS_deg : fS.natDegree ≤ f.natDegree := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
          rw [hfS_coeff]
          exact Finset.sum_eq_zero fun j _ => by
            simp [Polynomial.coeff_monomial, show j.val ≠ k by omega]
        have hfS_top : fS.coeff f.natDegree = 1 := by
          rw [hfS_coeff, Finset.sum_eq_single ⟨f.natDegree, Nat.lt_succ_self _⟩]
          · simp only [Polynomial.coeff_monomial]
            apply Subtype.ext
            rw [Finsupp.single_eq_same]
            have hfl : f.coeff f.natDegree = 1 := hfm.leadingCoeff
            have hfl' := congrArg (algClosPrime p B).subtype hfl
            rwa [map_one] at hfl'
          · intro j _ hj; simp [Polynomial.coeff_monomial, show j.val ≠ f.natDegree from fun h => hj (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hdeg_eq : fS.natDegree = f.natDegree :=
          le_antisymm hfS_deg (Polynomial.le_natDegree_of_ne_zero (by rw [hfS_top]; exact one_ne_zero))
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hfS_top]
      refine ⟨fS, hfmS, ?_⟩
      change Polynomial.eval₂ S.val.toRingHom x fS = 0
      rw [← Polynomial.eval_map, hfS_map, Polynomial.eval_map]
      exact hfx
    exact isIntegral_trans _ hxS
  refine ⟨⟨x, isAlgebraic_iff_isIntegral.mpr hx0⟩, ?_⟩
  change Polynomial.eval _ q = 0
  apply (algClosPrime p B).subtype_injective
  rw [map_zero, ← Polynomial.eval₂_at_apply]
  exact hqev

lemma algClosPrime_sep (F : Type) [Field F] [CharP F p] [Algebra F B]
    {x : B} (hx : x ∈ algClosPrime p B) : IsSeparable F x := by
  let _ := ZMod.algebra F p
  let _ := ZMod.algebra B p
  haveI : IsScalarTower (ZMod p) F B := IsScalarTower.of_algebraMap_eq fun c => by
    have := RingHom.ext_zmod (algebraMap (ZMod p) B)
      ((algebraMap F B).comp (algebraMap (ZMod p) F))
    exact congrFun (congrArg DFunLike.coe this) c
  have hix : IsIntegral (ZMod p) x := isAlgebraic_iff_isIntegral.mp hx
  have hsep0 : (minpoly (ZMod p) x).Separable :=
    PerfectField.separable_iff_squarefree.mpr (minpoly.irreducible hix).squarefree
  have hmin : minpoly F x ∣ (minpoly (ZMod p) x).map (algebraMap (ZMod p) F) := by
    apply minpoly.dvd F x
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]
    exact minpoly.aeval (ZMod p) x
  exact Polynomial.Separable.of_dvd hsep0.map hmin

end AlgClosPrime

section E0Nullstellensatz
variable {p n : ℕ} [Fact p.Prime] {F B : Type} [Field F] [CharP F p]
variable [Field B] [Algebra F B] [IsAlgClosed B] [CharP B p]

def matrixUnitEqs (K : Type) [CommRing K] (n : ℕ) : Set (MvPolynomial (TcV.Z n) K) :=
  {q | ∃ i j : Fin n,
    q = (∑ k : Fin n, X (true, i, k) * X (false, k, j)) - C ((1 : Matrix (Fin n) (Fin n) K) i j) ∨
    q = (∑ k : Fin n, X (false, i, k) * X (true, k, j)) - C ((1 : Matrix (Fin n) (Fin n) K) i j)}

lemma mem_zeroLocus_matrixUnitEqs {K : Type} [Field K] {a : TcV.Z n → K}
    (ha : ∀ q ∈ matrixUnitEqs K n, eval a q = 0) :
    ∃ g : (Matrix (Fin n) (Fin n) K)ˣ, TcV.pt g.val g.inv = a := by
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => a (true, i, j)
  let C' : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => a (false, i, j)
  have h1 : A * C' = 1 := by
    ext i j
    have hq := ha _ ⟨i, j, Or.inl rfl⟩
    simp only [map_sub, map_sum, map_mul, eval_X, eval_C, sub_eq_zero] at hq
    simpa [A, C', Matrix.mul_apply] using hq
  have h2 : C' * A = 1 := by
    ext i j
    have hq := ha _ ⟨i, j, Or.inr rfl⟩
    simp only [map_sub, map_sum, map_mul, eval_X, eval_C, sub_eq_zero] at hq
    simpa [A, C', Matrix.mul_apply] using hq
  refine ⟨⟨A, C', h1, h2⟩, funext fun z => ?_⟩
  rcases z with ⟨_ | _, i, j⟩ <;> rfl

lemma eval_pt_map {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L)
    (g : (Matrix (Fin n) (Fin n) K)ˣ) (q : MvPolynomial (TcV.Z n) K) :
    eval (TcV.pt (φ.mapMatrix g.val) (φ.mapMatrix g.inv)) (MvPolynomial.map φ q) =
      φ (eval (TcV.pt g.val g.inv) q) := by
  rw [eval_map]
  have heq : TcV.pt (φ.mapMatrix g.val) (φ.mapMatrix g.inv) = φ ∘ TcV.pt g.val g.inv := by
    funext z; rcases z with ⟨_ | _, i, j⟩ <;> rfl
  rw [heq, eval₂_eq', eval_eq', map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun z _ => (map_pow φ _ _).symm

lemma basis_expand {E0 : Subfield B} (f : MvPolynomial (TcV.Z n) B) :
    letI : Algebra E0 B := E0.subtype.toAlgebra
    let b := Module.Basis.ofVectorSpace E0 B
    ∃ (t : Finset (Module.Basis.ofVectorSpaceIndex E0 B))
      (c : Module.Basis.ofVectorSpaceIndex E0 B → MvPolynomial (TcV.Z n) E0),
      f = ∑ μ ∈ t, C (b μ) * MvPolynomial.map E0.subtype (c μ) := by
  classical
  letI : Algebra E0 B := E0.subtype.toAlgebra
  let b := Module.Basis.ofVectorSpace E0 B
  let c : (Module.Basis.ofVectorSpaceIndex E0 B) → MvPolynomial (TcV.Z n) E0 := fun μ =>
    ∑ s ∈ f.support, C (b.repr (f.coeff s) μ) * monomial s 1
  let t : Finset (Module.Basis.ofVectorSpaceIndex E0 B) :=
    f.support.biUnion fun s => (b.repr (f.coeff s)).support
  refine ⟨t, c, ?_⟩
  ext s
  rw [coeff_sum]
  by_cases hs : s ∈ f.support
  · have hsum : ∑ μ ∈ t, (C (b μ) * MvPolynomial.map E0.subtype (c μ)).coeff s =
        ∑ μ ∈ t, b.repr (f.coeff s) μ • b μ := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [coeff_C_mul, coeff_map]
      have : (c μ).coeff s = b.repr (f.coeff s) μ := by
        simp only [c, coeff_sum, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq' f.support s]
        simp [hs]
      rw [this, mul_comm]; rfl
    rw [hsum]
    have hsub : (b.repr (f.coeff s)).support ⊆ t := fun μ hμ =>
      Finset.mem_biUnion.mpr ⟨s, hs, hμ⟩
    rw [← Finset.sum_subset hsub (fun μ _ hμ => by simp [Finsupp.notMem_support_iff.mp hμ])]
    rw [show (∑ μ ∈ (b.repr (f.coeff s)).support, b.repr (f.coeff s) μ • b μ) =
        (b.repr (f.coeff s)).sum fun μ r => r • b μ from rfl]
    exact (b.linearCombination_repr (f.coeff s)).symm
  · rw [Finsupp.notMem_support_iff.mp hs]
    refine (Finset.sum_eq_zero fun μ _ => ?_).symm
    rw [coeff_C_mul, coeff_map]
    have : (c μ).coeff s = 0 := by
      simp only [c, coeff_sum, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' f.support s]
      simp [hs]
    simp [this]

lemma e0_dense (p : ℕ) [Fact p.Prime] [CharP F p] [CharP B p]
    {S : Set (MvPolynomial (TcV.Z n) ℤ)}
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (TcV.pt g.val g.inv) q = 0)
    (f : MvPolynomial (TcV.Z n) B) (hne : ∃ g ∈ G, eval (TcV.pt g.val g.inv) f ≠ 0) :
    ∃ g ∈ G, (∀ i j, IsSeparable F (g.val i j)) ∧ eval (TcV.pt g.val g.inv) f ≠ 0 := by
  classical
  let E0 := algClosPrime p B
  letI : IsAlgClosed E0 := algClosPrime_isAlgClosed p B
  letI : Algebra E0 B := E0.subtype.toAlgebra
  let b := Module.Basis.ofVectorSpace E0 B
  obtain ⟨t, c, hf_eq⟩ := basis_expand (E0 := E0) f
  by_contra! hall
  let S0 : Set (MvPolynomial (TcV.Z n) E0) :=
    (MvPolynomial.map (Int.castRingHom E0) '' S) ∪ matrixUnitEqs E0 n
  let J0 : Ideal (MvPolynomial (TcV.Z n) E0) := Ideal.span S0
  have hvan0 : ∀ μ ∈ t, c μ ∈ vanishingIdeal E0 (zeroLocus E0 J0) := by
    intro μ hμ
    rw [mem_vanishingIdeal_iff]
    intro a ha
    obtain ⟨w, rfl⟩ := mem_zeroLocus_matrixUnitEqs fun q hq => by
      simpa [aeval_eq_eval] using ha _ (Ideal.subset_span (Or.inr hq))
    let wB : (Matrix (Fin n) (Fin n) B)ˣ := Units.map E0.subtype.mapMatrix.toMonoidHom w
    have hwG : wB ∈ G := by
      rw [hS]
      intro q hq
      have h0 : eval (TcV.pt w.val w.inv) (MvPolynomial.map (Int.castRingHom E0) q) = 0 := by
        simpa [aeval_eq_eval] using ha _ (Ideal.subset_span (Or.inl ⟨q, hq, rfl⟩))
      have heq := eval_pt_map E0.subtype w (MvPolynomial.map (Int.castRingHom E0) q)
      rw [h0, map_zero, MvPolynomial.map_map,
        RingHom.ext_int (E0.subtype.comp (Int.castRingHom E0)) (Int.castRingHom B),
        eval_map] at heq
      exact heq
    have hsep : ∀ i j, IsSeparable F (wB.val i j) := fun i j =>
      algClosPrime_sep p B F (w.val i j).property
    have hfw := hall wB hwG hsep
    rw [hf_eq, map_sum] at hfw
    have hlin : ∑ ν ∈ t, (eval (TcV.pt w.val w.inv) (c ν)) • b ν = 0 := by
      convert hfw using 2 with ν
      have hmap := eval_pt_map E0.subtype w (c ν)
      rw [map_mul, eval_C]
      change (eval (TcV.pt w.val w.inv) (c ν)) • b ν =
        b ν * eval (TcV.pt (E0.subtype.mapMatrix w.val) (E0.subtype.mapMatrix w.inv))
          (MvPolynomial.map E0.subtype (c ν))
      rw [hmap, mul_comm]; rfl
    have hli := (Fintype.linearIndependent_iff.mp (b.linearIndependent.comp
      (fun ν : t => ν.val) Subtype.val_injective))
      (fun ν : t => eval (TcV.pt w.val w.inv) (c ν.val))
    rw [← Finset.sum_attach t] at hlin
    exact hli (by simpa [Finset.univ_eq_attach] using hlin) ⟨μ, hμ⟩
  obtain ⟨g, hg, hgf⟩ := hne
  apply hgf
  rw [hf_eq, map_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  rw [map_mul, eval_C]
  have hrad : c μ ∈ J0.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := E0) J0]
    exact hvan0 μ hμ
  obtain ⟨m, hm⟩ := hrad
  have hzero_pow : (eval (TcV.pt g.val g.inv) (MvPolynomial.map E0.subtype (c μ))) ^ m = 0 := by
    rw [← map_pow, ← map_pow]
    change eval (TcV.pt g.val g.inv) (MvPolynomial.map E0.subtype (c μ ^ m)) = 0
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro r (⟨s, hs, rfl⟩ | ⟨i, j, rfl | rfl⟩)
      · rw [MvPolynomial.map_map, RingHom.ext_int (E0.subtype.comp (Int.castRingHom E0))
          (Int.castRingHom B), eval_map]
        exact (hS g).mp hg s hs
      · simp only [map_sub, map_sum, map_mul, map_X, map_C, eval_sub, eval_sum, eval_mul,
          eval_X, eval_C, map_one, sub_eq_zero]
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) g.val_inv
        simpa [TcV.pt, Matrix.mul_apply, Matrix.one_apply] using h
      · simp only [map_sub, map_sum, map_mul, map_X, map_C, eval_sub, eval_sum, eval_mul,
          eval_X, eval_C, map_one, sub_eq_zero]
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) g.inv_val
        simpa [TcV.pt, Matrix.mul_apply, Matrix.one_apply] using h
    · simp
    · intro x y _ _ hx hy; simp only [map_add, eval_add] at hx hy ⊢; exact by rw [hx, hy, add_zero]
    · intro a x _ hx; simp only [smul_eq_mul, map_mul, eval_mul] at hx ⊢; exact by rw [hx, mul_zero]
  by_cases hm0 : m = 0
  · subst hm0; simp at hzero_pow
  · rw [(pow_eq_zero_iff hm0).mp hzero_pow, mul_zero]

lemma sep_ideal_of_int_cut (p : ℕ) [Fact p.Prime] [CharP F p] [CharP B p]
    {S : Set (MvPolynomial (TcV.Z n) ℤ)}
    {G Q : Subgroup (Matrix (Fin n) (Fin n) B)ˣ} {e : Fin n → ℤ}
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (TcV.pt g.val g.inv) q = 0)
    (hQ : ∀ g, g ∈ Q ↔ g ∈ G ∧ ∀ i j, e i < e j → g.val i j = 0) :
    ∀ f : MvPolynomial (TcV.Z n) B,
      (∀ g ∈ Q, eval (TcV.pt g.val g.inv) f = 0) →
      f ∈ Ideal.span {q : MvPolynomial (TcV.Z n) B |
        (∀ g ∈ Q, eval (TcV.pt g.val g.inv) q = 0) ∧
        ∀ s, IsSeparable F (q.coeff s)} := by
  classical
  let E0 := algClosPrime p B
  letI : IsAlgClosed E0 := algClosPrime_isAlgClosed p B
  letI : Algebra E0 B := E0.subtype.toAlgebra
  let b := Module.Basis.ofVectorSpace E0 B
  intro f hf
  obtain ⟨t, c, hf_eq⟩ := basis_expand (E0 := E0) f
  let P0 : Set (MvPolynomial (TcV.Z n) E0) :=
    {q | ∃ i j : Fin n, e i < e j ∧ q = X (true, i, j)}
  let S0 : Set (MvPolynomial (TcV.Z n) E0) :=
    (MvPolynomial.map (Int.castRingHom E0) '' S) ∪ matrixUnitEqs E0 n ∪ P0
  let J0 : Ideal (MvPolynomial (TcV.Z n) E0) := Ideal.span S0
  rw [hf_eq]
  refine Ideal.sum_mem _ fun μ hμ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨?_, ?_⟩)
  · have hrad : c μ ∈ J0.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := E0) J0, mem_vanishingIdeal_iff]
      intro a ha
      obtain ⟨w, rfl⟩ := mem_zeroLocus_matrixUnitEqs fun q hq => by
        simpa [aeval_eq_eval] using ha _ (Ideal.subset_span (Or.inl (Or.inr hq)))
      let wB : (Matrix (Fin n) (Fin n) B)ˣ := Units.map E0.subtype.mapMatrix.toMonoidHom w
      have hwQ : wB ∈ Q := by
        rw [hQ]
        refine ⟨(hS wB).mpr fun q hq => ?_, fun i j hij => ?_⟩
        · have h0 : eval (TcV.pt w.val w.inv) (MvPolynomial.map (Int.castRingHom E0) q) = 0 := by
            simpa [aeval_eq_eval] using ha _ (Ideal.subset_span (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
          have heq := eval_pt_map E0.subtype w (MvPolynomial.map (Int.castRingHom E0) q)
          rw [h0, map_zero, MvPolynomial.map_map,
            RingHom.ext_int (E0.subtype.comp (Int.castRingHom E0)) (Int.castRingHom B),
            eval_map] at heq
          exact heq
        · have h0 : eval (TcV.pt w.val w.inv) (X (true, i, j)) = 0 := by
            simpa [aeval_eq_eval] using ha _ (Ideal.subset_span (Or.inr ⟨i, j, hij, rfl⟩))
          change (w.val i j : B) = 0
          simpa [TcV.pt] using congrArg E0.subtype h0
      have hfw := hf wB hwQ
      rw [hf_eq, map_sum] at hfw
      have hlin : ∑ ν ∈ t, (eval (TcV.pt w.val w.inv) (c ν)) • b ν = 0 := by
        convert hfw using 2 with ν
        have hmap := eval_pt_map E0.subtype w (c ν)
        rw [map_mul, eval_C]
        change (eval (TcV.pt w.val w.inv) (c ν)) • b ν =
          b ν * eval (TcV.pt (E0.subtype.mapMatrix w.val) (E0.subtype.mapMatrix w.inv))
            (MvPolynomial.map E0.subtype (c ν))
        rw [hmap, mul_comm]; rfl
      have hli := (Fintype.linearIndependent_iff.mp (b.linearIndependent.comp
        (fun ν : t => ν.val) Subtype.val_injective))
        (fun ν : t => eval (TcV.pt w.val w.inv) (c ν.val))
      rw [← Finset.sum_attach t] at hlin
      exact hli (by simpa [Finset.univ_eq_attach] using hlin) ⟨μ, hμ⟩
    obtain ⟨m, hm⟩ := hrad
    intro g hg
    have hpow : (eval (TcV.pt g.val g.inv) (MvPolynomial.map E0.subtype (c μ))) ^ m = 0 := by
      rw [← map_pow, ← map_pow]
      change eval (TcV.pt g.val g.inv) (MvPolynomial.map E0.subtype (c μ ^ m)) = 0
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · rintro r ((⟨s, hs, rfl⟩ | ⟨i, j, rfl | rfl⟩) | ⟨i, j, hij, rfl⟩)
        · rw [MvPolynomial.map_map, RingHom.ext_int (E0.subtype.comp (Int.castRingHom E0))
            (Int.castRingHom B), eval_map]
          exact (hS g).mp ((hQ g).mp hg).1 s hs
        · simp only [map_sub, map_sum, map_mul, map_X, map_C, eval_sub, eval_sum, eval_mul,
            eval_X, eval_C, map_one, sub_eq_zero]
          have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) g.val_inv
          simpa [TcV.pt, Matrix.mul_apply, Matrix.one_apply] using h
        · simp only [map_sub, map_sum, map_mul, map_X, map_C, eval_sub, eval_sum, eval_mul,
            eval_X, eval_C, map_one, sub_eq_zero]
          have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) g.inv_val
          simpa [TcV.pt, Matrix.mul_apply, Matrix.one_apply] using h
        · simpa [TcV.pt] using ((hQ g).mp hg).2 i j hij
      · simp
      · intro x y _ _ hx hy; simp only [map_add, eval_add] at hx hy ⊢; exact by rw [hx, hy, add_zero]
      · intro a x _ hx; simp only [smul_eq_mul, map_mul, eval_mul] at hx ⊢; exact by rw [hx, mul_zero]
    by_cases hm0 : m = 0
    · subst hm0; simp at hpow
    · exact (pow_eq_zero_iff hm0).mp hpow
  · intro s
    rw [coeff_map]
    exact algClosPrime_sep p B F ((c μ).coeff s).property

end E0Nullstellensatz

section SepConj
variable {n : ℕ} {F B : Type} [Field F] [Field B] [Algebra F B]

def conjVars (a : (Matrix (Fin n) (Fin n) B)ˣ) (z : TcV.Z n) : MvPolynomial (TcV.Z n) B :=
  match z with
  | (true, i, j) => ∑ k : Fin n, ∑ l : Fin n, C (a.val i k * a.inv l j) * X (true, k, l)
  | (false, i, j) => ∑ k : Fin n, ∑ l : Fin n, C (a.val i k * a.inv l j) * X (false, k, l)

lemma eval_conjVars (a x : (Matrix (Fin n) (Fin n) B)ˣ) (f : MvPolynomial (TcV.Z n) B) :
    eval (TcV.pt x.val x.inv) (bind₁ (conjVars a) f) =
      eval (TcV.pt (a * x * a⁻¹).val (a * x * a⁻¹).inv) f := by
  rw [← aeval_eq_eval, ← aeval_eq_eval]
  change (aeval (TcV.pt x.val x.inv)) (aeval (conjVars a) f) = _
  rw [comp_aeval_apply]
  have hfun : (fun z => (aeval (TcV.pt x.val x.inv)) (conjVars a z)) =
      TcV.pt (a * x * a⁻¹).val (a * x * a⁻¹).inv := by
    funext z
    rcases z with ⟨_ | _, i, j⟩
    · have hinv : (a * x * a⁻¹).inv = a.val * x.inv * a.inv := by
        change ((a * x * a⁻¹)⁻¹).val = a.val * x.inv * a.inv
        exact congrArg Units.val (show (a * x * a⁻¹)⁻¹ = a * x⁻¹ * a⁻¹ by group)
      simp only [conjVars, map_sum, map_mul, aeval_C, aeval_X, TcV.pt, hinv,
        Bool.false_eq_true, ↓reduceIte,
        Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    · have hval : (a * x * a⁻¹).val = a.val * x.val * a.inv := rfl
      simp only [conjVars, map_sum, map_mul, aeval_C, aeval_X, TcV.pt, hval,
        ↓reduceIte,
        Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hfun]

lemma sep_bind₁_conjVars {a : (Matrix (Fin n) (Fin n) B)ˣ} (ha : RPar.sep F a.val)
    {q : MvPolynomial (TcV.Z n) B} (hq : ∀ s, IsSeparable F (q.coeff s)) :
    ∀ s, IsSeparable F ((bind₁ (conjVars a) q).coeff s) := by
  let E := (separableClosure F B).toSubfield
  have hinv : RPar.sep F a.inv := by
    rw [← TcV.un_inv a]; exact ha.inv a.isUnit
  let qE : MvPolynomial (TcV.Z n) E :=
    ∑ s ∈ q.support, C (⟨q.coeff s, mem_separableClosure_iff.mpr (hq s)⟩ : E) * monomial s 1
  have hqE : MvPolynomial.map E.subtype qE = q := by
    ext s
    rw [coeff_map]
    simp only [qE, coeff_sum, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' q.support s]
    by_cases hs : s ∈ q.support
    · simp [hs]
    · simp [hs]; exact (Finsupp.notMem_support_iff.mp hs).symm
  let vE : TcV.Z n → MvPolynomial (TcV.Z n) E := fun z =>
    match z with
    | (true, i, j) =>
      ∑ k : Fin n, ∑ l : Fin n,
        C (⟨a.val i k, mem_separableClosure_iff.mpr (ha i k)⟩ *
           ⟨a.inv l j, mem_separableClosure_iff.mpr (hinv l j)⟩ : E) * X (true, k, l)
    | (false, i, j) =>
      ∑ k : Fin n, ∑ l : Fin n,
        C (⟨a.val i k, mem_separableClosure_iff.mpr (ha i k)⟩ *
           ⟨a.inv l j, mem_separableClosure_iff.mpr (hinv l j)⟩ : E) * X (false, k, l)
  have hvE : ∀ z, MvPolynomial.map E.subtype (vE z) = conjVars a z := by
    rintro ⟨_ | _, i, j⟩ <;> simp [vE, conjVars]
  have hbind : MvPolynomial.map E.subtype (bind₁ vE qE) = bind₁ (conjVars a) q := by
    rw [← hqE]
    induction qE using MvPolynomial.induction_on with
    | C c => simp [bind₁_C_right]
    | add x y hx hy => simp [map_add, hx, hy]
    | mul_X x z hx => simp [map_mul, hx, hvE]
  intro s
  rw [← hbind, coeff_map]
  exact mem_separableClosure_iff.mp ((bind₁ vE qE).coeff s).property

lemma conjVars_cancel_entry (a : (Matrix (Fin n) (Fin n) B)ˣ) (b : Bool) (i j : Fin n) :
    bind₁ (conjVars a⁻¹) (∑ k : Fin n, ∑ l : Fin n, C (a.val i k * a.inv l j) * X (b, k, l)) =
      X (b, i, j) := by
  have hcomp : ∀ k l, bind₁ (conjVars a⁻¹) (X (b, k, l)) =
      ∑ k' : Fin n, ∑ l' : Fin n, C (a.inv k k' * a.val l' l) * X (b, k', l') := by
    intro k l; cases b <;> simp [conjVars]
  have hsum_eq : ∑ k : Fin n, ∑ l : Fin n, C (a.val i k * a.inv l j) *
      (∑ k' : Fin n, ∑ l' : Fin n, C (a.inv k k' * a.val l' l) * X (b, k', l')) =
      ∑ k' : Fin n, ∑ l' : Fin n,
        C ((∑ k : Fin n, a.val i k * a.inv k k') * (∑ l : Fin n, a.val l' l * a.inv l j)) *
          X (b, k', l') := by
    have hcoeff (k' l' : Fin n) :
        ∑ k : Fin n, ∑ l : Fin n, a.val i k * a.inv l j * (a.inv k k' * a.val l' l) =
          (∑ k : Fin n, a.val i k * a.inv k k') * (∑ l : Fin n, a.val l' l * a.inv l j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    ext s
    simp only [coeff_sum, coeff_C_mul, coeff_X']
    calc ∑ k : Fin n, ∑ l : Fin n, a.val i k * a.inv l j *
          ∑ k' : Fin n, ∑ l' : Fin n, a.inv k k' * a.val l' l *
            (if Finsupp.single (b, k', l') 1 = s then (1 : B) else 0)
      = ∑ k' : Fin n, ∑ l' : Fin n,
          (∑ k : Fin n, ∑ l : Fin n, a.val i k * a.inv l j * (a.inv k k' * a.val l' l)) *
            (if Finsupp.single (b, k', l') 1 = s then (1 : B) else 0) := by
              simp only [Finset.mul_sum, Finset.sum_mul]
              have sum4_swap (g : Fin n → Fin n → Fin n → Fin n → B) :
                  (∑ k : Fin n, ∑ l : Fin n, ∑ k' : Fin n, ∑ l' : Fin n, g k l k' l') =
                  (∑ k' : Fin n, ∑ l' : Fin n, ∑ k : Fin n, ∑ l : Fin n, g k l k' l') := by
                calc (∑ k, ∑ l, ∑ k', ∑ l', g k l k' l')
                  = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, g p.1 p.2 q.1 q.2 := by
                      simp only [Fintype.sum_prod_type]
                _ = ∑ q : Fin n × Fin n, ∑ p : Fin n × Fin n, g p.1 p.2 q.1 q.2 := Finset.sum_comm
                _ = ∑ k', ∑ l', ∑ k, ∑ l, g k l k' l' := by simp only [Fintype.sum_prod_type]
              rw [sum4_swap]
              exact Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ =>
                Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      _ = _ := Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ => by
            rw [hcoeff]
  have hstep : bind₁ (conjVars a⁻¹)
      (∑ k : Fin n, ∑ l : Fin n, C (a.val i k * a.inv l j) * X (b, k, l)) =
      ∑ k : Fin n, ∑ l : Fin n, C (a.val i k * a.inv l j) *
        (∑ k' : Fin n, ∑ l' : Fin n, C (a.inv k k' * a.val l' l) * X (b, k', l')) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, bind₁_C_right, hcomp]
  rw [hstep, hsum_eq]
  have h1 (k') : ∑ k, a.val i k * a.inv k k' = (1 : Matrix (Fin n) (Fin n) B) i k' :=
    congrArg (fun M : Matrix (Fin n) (Fin n) B => M i k') a.val_inv
  have h2 (l') : ∑ l, a.val l' l * a.inv l j = (1 : Matrix (Fin n) (Fin n) B) l' j :=
    congrArg (fun M : Matrix (Fin n) (Fin n) B => M l' j) a.val_inv
  simp_rw [h1, h2, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l' _ hl'; simp [hl']
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun l' _ => by simp [hk'.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma conjVars_cancel (a : (Matrix (Fin n) (Fin n) B)ˣ) (f : MvPolynomial (TcV.Z n) B) :
    bind₁ (conjVars a⁻¹) (bind₁ (conjVars a) f) = f := by
  rw [bind₁_bind₁]
  have hfun : (fun z => bind₁ (conjVars a⁻¹) (conjVars a z)) = X := by
    funext z
    rcases z with ⟨_ | _, i, j⟩
    · exact conjVars_cancel_entry a false i j
    · exact conjVars_cancel_entry a true i j
  rw [hfun]; simp [bind₁_X_right]

lemma sep_ideal_conj {Q : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    {a : (Matrix (Fin n) (Fin n) B)ˣ} (ha : RPar.sep F a.val)
    (hQ : ∀ f : MvPolynomial (TcV.Z n) B,
      (∀ g ∈ Q, eval (TcV.pt g.val g.inv) f = 0) →
      f ∈ Ideal.span {q : MvPolynomial (TcV.Z n) B |
        (∀ g ∈ Q, eval (TcV.pt g.val g.inv) q = 0) ∧
        ∀ s, IsSeparable F (q.coeff s)}) :
    let Q' := Q.map (MulAut.conj a).toMonoidHom
    ∀ f : MvPolynomial (TcV.Z n) B,
      (∀ g ∈ Q', eval (TcV.pt g.val g.inv) f = 0) →
      f ∈ Ideal.span {q : MvPolynomial (TcV.Z n) B |
        (∀ g ∈ Q', eval (TcV.pt g.val g.inv) q = 0) ∧
        ∀ s, IsSeparable F (q.coeff s)} := by
  intro Q' f hf
  let f1 := bind₁ (conjVars a) f
  have hf1 : ∀ g ∈ Q, eval (TcV.pt g.val g.inv) f1 = 0 := by
    intro g hg
    rw [eval_conjVars]
    exact hf (a * g * a⁻¹) ⟨g, hg, rfl⟩
  have hinv : RPar.sep F a⁻¹.val := by
    change RPar.sep F a.inv
    rw [← TcV.un_inv a]; exact ha.inv a.isUnit
  have hmem := hQ f1 hf1
  have hcancel := conjVars_cancel a f
  rw [← hcancel]
  refine Submodule.span_induction
    (p := fun g _ => bind₁ (conjVars a⁻¹) g ∈
      Ideal.span {q : MvPolynomial (TcV.Z n) B |
        (∀ g ∈ Q', eval (TcV.pt g.val g.inv) q = 0) ∧
        ∀ s, IsSeparable F (q.coeff s)})
    ?_ ?_ ?_ ?_ hmem
  · rintro q ⟨hq0, hqsep⟩
    refine Ideal.subset_span ⟨?_, sep_bind₁_conjVars hinv hqsep⟩
    rintro _ ⟨g, hg, rfl⟩
    rw [eval_conjVars]
    have heq : a⁻¹ * ((MulAut.conj a).toMonoidHom g) * (a⁻¹)⁻¹ = g := by
      simp [MulAut.conj_apply]; group
    rw [heq]
    exact hq0 g hg
  · rw [map_zero]; exact Ideal.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Ideal.add_mem _ hx hy
  · intro r x _ hx
    rw [smul_eq_mul, map_mul]
    exact Ideal.mul_mem_left _ _ hx

end SepConj

section DerivationSep
variable {p n : ℕ} [Fact p.Prime] {F B : Type} [Field F] [CharP F p]
variable [Field B] [Algebra F B] [CharP B p]

lemma minpoly_purely_insep (L : IntermediateField F B) {y : B}
    [Algebra.IsAlgebraic F B] (hy : y ∉ L) {e : ℕ} (he : 1 ≤ e)
    (hp : y ^ (p ^ e) ∈ L) (hmin : ∀ f < e, y ^ (p ^ f) ∉ L) :
    minpoly L y = Polynomial.X ^ (p ^ e) - Polynomial.C (⟨y ^ (p ^ e), hp⟩ : L) := by
  haveI : CharP L p := ⟨fun k => by
    rw [← map_eq_zero_iff L.val L.val.injective, map_natCast, CharP.cast_eq_zero_iff B p k]⟩
  let a : L := ⟨y ^ (p ^ e), hp⟩
  let q : Polynomial L := Polynomial.X ^ (p ^ e) - Polynomial.C a
  have hqm : q.Monic := Polynomial.monic_X_pow_sub_C a (pow_ne_zero e (Fact.out : p.Prime).ne_zero)
  have hqy : Polynomial.aeval y q = 0 := by simp [q, a]
  let m : Polynomial L := minpoly L y
  have hdvd : m ∣ q := minpoly.dvd L y hqy
  have hmap : m.map L.val.toRingHom ∣ (Polynomial.X - Polynomial.C y) ^ (p ^ e) := by
    have := Polynomial.map_dvd L.val.toRingHom hdvd
    have hqmap : q.map L.val.toRingHom = (Polynomial.X - Polynomial.C y) ^ (p ^ e) := by
      simp [q, a, sub_pow_char_pow]
    rwa [hqmap] at this
  have hprime : Prime (Polynomial.X - Polynomial.C y : Polynomial B) :=
    Polynomial.prime_X_sub_C y
  obtain ⟨d, hdle, hmd⟩ := (dvd_prime_pow hprime (p ^ e)).mp hmap
  have hmon : (m.map L.val.toRingHom).Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral y)).map L.val.toRingHom
  have hmon2 : ((Polynomial.X - Polynomial.C y : Polynomial B) ^ d).Monic :=
    (Polynomial.monic_X_sub_C y).pow d
  have heqB : m.map L.val.toRingHom = (Polynomial.X - Polynomial.C y) ^ d := by
    obtain ⟨u, hu⟩ := hmd
    have hlc : ((Polynomial.X - Polynomial.C y : Polynomial B) ^ d).leadingCoeff = 1 := hmon2.leadingCoeff
    rw [← hu, Polynomial.leadingCoeff_mul, hmon.leadingCoeff, one_mul] at hlc
    have hu1 : (u : Polynomial B) = 1 := by
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      have hcoeff : (u : Polynomial B).coeff 0 = 1 := by
        simpa [Polynomial.leadingCoeff, hdeg0] using hlc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hcoeff, map_one]
    rw [← hu, hu1, mul_one]
  have hdpos : 0 < d := by
    have hmpos : 0 < m.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := L) y)
    have hdeg := congrArg Polynomial.natDegree heqB
    rw [Polynomial.natDegree_map_eq_of_injective L.val.injective, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one] at hdeg
    exact hdeg ▸ hmpos
  obtain ⟨f, u, hpu, rfl⟩ : ∃ f u : ℕ, ¬ p ∣ u ∧ d = p ^ f * u := by
    have hsplit : ∀ k : ℕ, 0 < k → ∃ f u : ℕ, ¬ p ∣ u ∧ k = p ^ f * u := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        by_cases hp : p ∣ k
        · obtain ⟨k', rfl⟩ := hp
          have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
          have hk'pos : 0 < k' := Nat.pos_of_ne_zero fun h => by simp [h] at hk
          obtain ⟨f, u, hpu, hke⟩ := ih k' (by nlinarith) hk'pos
          exact ⟨f + 1, u, hpu, by rw [pow_succ', mul_assoc, ← hke]⟩
        · exact ⟨0, k, hp, by simp⟩
    exact hsplit d hdpos
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero fun h => hpu (by simp [h])
  have hcoeff_mem : ((-1 : B) * (u : B) * y ^ (p ^ f)) ∈ L := by
    have h1 : (m.map L.val.toRingHom).coeff (p ^ f * (u - 1)) =
        (m.coeff (p ^ f * (u - 1)) : B) := Polynomial.coeff_map L.val.toRingHom _
    have h2 : ((Polynomial.X - Polynomial.C y : Polynomial B) ^ (p ^ f * u)).coeff
        (p ^ f * (u - 1)) = (-1 : B) * (u : B) * y ^ (p ^ f) := by
      rw [pow_mul, sub_pow_char_pow, sub_eq_add_neg, add_pow]
      have hsc : (∑ k ∈ Finset.range (u + 1),
          (Polynomial.X ^ p ^ f) ^ k * (-Polynomial.C y ^ p ^ f) ^ (u - k) * ((u.choose k : ℕ) : Polynomial B)).coeff
            (p ^ f * (u - 1)) =
          ∑ k ∈ Finset.range (u + 1),
            ((Polynomial.X ^ p ^ f) ^ k * (-Polynomial.C y ^ p ^ f) ^ (u - k) * ((u.choose k : ℕ) : Polynomial B)).coeff
              (p ^ f * (u - 1)) := by
        change Polynomial.lcoeff B (p ^ f * (u - 1)) _ = _
        simp [map_sum]
      rw [hsc, Finset.sum_eq_single (u - 1)]
      · have he1 : u - (u - 1) = 1 := by omega
        have hch : u.choose (u - 1) = u := by
          rw [← Nat.choose_symm (by omega : u - 1 ≤ u), he1, Nat.choose_one_right]
        rw [he1, pow_one, hch]
        have hdeg : (Polynomial.X ^ (p ^ f) : Polynomial B) ^ (u - 1) =
            Polynomial.X ^ (p ^ f * (u - 1)) := (pow_mul _ _ _).symm
        rw [hdeg, ← map_pow, mul_assoc,
          show (-Polynomial.C (y ^ p ^ f)) * (u : Polynomial B) =
            Polynomial.C ((-1 : B) * (u : B) * y ^ p ^ f) by simp; ring,
          mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · intro k hk hne
        have hlt : k ≤ u := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have hdeg : (Polynomial.X ^ (p ^ f) : Polynomial B) ^ k =
            Polynomial.X ^ (p ^ f * k) := (pow_mul _ _ _).symm
        have hmul_ne : p ^ f * (u - 1) ≠ p ^ f * k := by
          intro h
          exact hne ((Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos f) h).symm)
        rw [hdeg, ← map_pow, mul_assoc,
          show (-Polynomial.C (y ^ (p ^ f))) ^ (u - k) * ((u.choose k : ℕ) : Polynomial B) =
            Polynomial.C ((-y ^ (p ^ f)) ^ (u - k) * (u.choose k : B)) by simp,
          mul_comm (Polynomial.X ^ _), Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, if_neg hmul_ne, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [← h2, ← heqB, h1]
    exact (m.coeff _).property
  have huf : (u : B) ≠ 0 := by
    intro h
    exact hpu ((CharP.cast_eq_zero_iff B p u).mp h)
  have hpf : y ^ (p ^ f) ∈ L := by
    have hcoeff_u : ((-1 : B) * (u : B)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr one_ne_zero) huf
    have hmem_u : ((-1 : B) * (u : B)) ∈ L := mul_mem (neg_mem L.one_mem) (by
      have hnat : ∀ k : ℕ, (k : B) ∈ L := fun k => by
        induction k with
        | zero => simpa using L.zero_mem
        | succ k ihk => simpa [Nat.cast_succ] using L.add_mem ihk L.one_mem
      exact hnat u)
    have := div_mem hcoeff_mem hmem_u
    rwa [mul_div_cancel_left₀ _ hcoeff_u] at this
  have hfe : e ≤ f := by
    by_contra hlt
    exact hmin f (lt_of_not_ge hlt) hpf
  have hdeq : p ^ f * u = p ^ e := by
    have : p ^ e ≤ p ^ f := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hfe
    have hle := hdle
    nlinarith
  have hmdeg : q.natDegree ≤ m.natDegree := by
    have h1 := congrArg Polynomial.natDegree heqB
    rw [Polynomial.natDegree_map_eq_of_injective L.val.injective, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one, hdeq] at h1
    rw [h1, Polynomial.natDegree_X_pow_sub_C]
  exact Polynomial.eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral (R := L) y))
    hqm (Polynomial.associated_of_dvd_of_natDegree_le hdvd hqm.ne_zero hmdeg)

lemma exists_nonzero_sep_deriv (p : ℕ) [Fact p.Prime] [CharP F p] [CharP B p]
    [Algebra.IsAlgebraic F B]
    (s : Finset B) (hns : ∃ x ∈ s, ¬ IsSeparable F x) :
    ∃ (K : IntermediateField F B) (D : K →+ K),
      separableClosure F B ≤ K ∧
      (∀ x ∈ s, x ∈ K) ∧
      (∀ x : K, IsSeparable F x.val → D x = 0) ∧
      (∀ x y : K, D (x * y) = x * D y + D x * y) ∧
      ∃ x ∈ s, ∃ hx : x ∈ K, D ⟨x, hx⟩ ≠ 0 := by
  classical
  let Fs : IntermediateField F B := separableClosure F B
  let adj : Finset B → IntermediateField F B := fun u =>
    IntermediateField.adjoin F ((Fs : Set B) ∪ (u : Set B))
  let K : IntermediateField F B := adj s
  have hFs_le : ∀ u : Finset B, Fs ≤ adj u := fun u x hx =>
    IntermediateField.subset_adjoin F _ (Or.inl hx)
  have hmemK : ∀ x ∈ s, x ∈ K := fun x hx =>
    IntermediateField.subset_adjoin F _ (Or.inr hx)
  have hbad : ∃ t : Finset B, t ⊆ s ∧ adj t ≠ K := by
    refine ⟨∅, Finset.empty_subset s, fun heq => ?_⟩
    obtain ⟨x, hx, hnx⟩ := hns
    have hxK : x ∈ adj ∅ := heq.symm ▸ hmemK x hx
    have hFs_eq : adj ∅ = Fs := le_antisymm
      (IntermediateField.adjoin_le_iff.mpr (by simp)) (hFs_le ∅)
    rw [hFs_eq] at hxK
    exact hnx (mem_separableClosure_iff.mp hxK)
  let good : Finset ℕ := (Finset.range (s.card + 1)).filter fun k =>
    ∃ t : Finset B, t ⊆ s ∧ t.card = k ∧ adj t ≠ K
  have hgood_ne : good.Nonempty := by
    obtain ⟨t, hts, hne⟩ := hbad
    exact ⟨t.card, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card hts)), t, hts, rfl, hne⟩⟩
  let mcard := good.max' hgood_ne
  obtain ⟨t, hts, htcard, htne⟩ := (Finset.mem_filter.mp (Finset.max'_mem good hgood_ne)).2
  let L : IntermediateField F B := adj t
  have hLK : L ≤ K := IntermediateField.adjoin_le_iff.mpr fun x hx =>
    hx.elim (fun h1 => hFs_le s h1) (fun h2 => hmemK x (hts h2))
  have hex_y : ∃ y ∈ s, y ∉ L := by
    by_contra! hall
    apply htne
    exact le_antisymm hLK (IntermediateField.adjoin_le_iff.mpr fun x hx =>
      hx.elim (fun h1 => hFs_le t h1) (fun h2 => hall x h2))
  obtain ⟨y, hys, hyL⟩ := hex_y
  have hins : adj (insert y t) = K := by
    by_contra hne'
    have hsub : insert y t ⊆ s := Finset.insert_subset hys hts
    have hcard : (insert y t).card = mcard + 1 := by
      have : y ∉ t := fun hy => hyL (IntermediateField.subset_adjoin F _ (Or.inr hy))
      rw [Finset.card_insert_of_notMem this, htcard]
    have hmemG : mcard + 1 ∈ good := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcard ▸ Finset.card_le_card hsub)),
        insert y t, hsub, hcard, hne'⟩
    have := Finset.le_max' good (mcard + 1) hmemG
    omega
  have hKeq : (IntermediateField.adjoin L ({y} : Set B)).restrictScalars F = K := by
    refine le_antisymm ?_ ?_
    · let K_L : IntermediateField L B :=
        { K.toSubfield with algebraMap_mem' := fun c => hLK c.property }
      have hsub : IntermediateField.adjoin L ({y} : Set B) ≤ K_L :=
        IntermediateField.adjoin_le_iff.mpr fun z hz => by
          rw [Set.mem_singleton_iff.mp hz]; exact hmemK y hys
      intro x hx; exact hsub hx
    · rw [← hins]
      refine IntermediateField.adjoin_le_iff.mpr ?_
      intro x hx
      rcases hx with h1 | h2
      · exact IntermediateField.algebraMap_mem _ (⟨x, hFs_le t h1⟩ : L)
      · rcases Finset.mem_insert.mp h2 with rfl | hxt
        · exact IntermediateField.subset_adjoin L _ rfl
        · exact IntermediateField.algebraMap_mem _ (⟨x, IntermediateField.subset_adjoin F _ (Or.inr hxt)⟩ : L)
  have hpin : ∃ e : ℕ, y ^ (p ^ e) ∈ L := by
    have hpFs : ∃ e : ℕ, y ^ (p ^ e) ∈ Fs := by
      have h1 := RPar.eventually_sep p F (Matrix.of fun _ _ : Fin 1 => y)
      obtain ⟨e, he⟩ := h1.exists
      exact ⟨e, by simpa [RPar.fr, iterateFrobenius_def] using he 0 0⟩
    obtain ⟨e, he⟩ := hpFs
    exact ⟨e, hFs_le t he⟩
  let e := Nat.find hpin
  have he_mem : y ^ (p ^ e) ∈ L := Nat.find_spec hpin
  have he_min : ∀ f < e, y ^ (p ^ f) ∉ L := fun f hf => Nat.find_min hpin hf
  have he_pos : 1 ≤ e := by
    by_contra h0
    push_neg at h0
    have : e = 0 := by omega
    rw [this, pow_zero, pow_one] at he_mem
    exact hyL he_mem
  let m : Polynomial L := minpoly L y
  have hm_eq : m = Polynomial.X ^ (p ^ e) - Polynomial.C (⟨y ^ (p ^ e), he_mem⟩ : L) :=
    minpoly_purely_insep (p := p) L hyL he_pos he_mem he_min
  haveI : CharP L p := ⟨fun k => by
    rw [← map_eq_zero_iff L.val L.val.injective, map_natCast, CharP.cast_eq_zero_iff B p k]⟩
  have hdm : m.derivative = 0 := by
    rw [hm_eq, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
    have hpe : ((p ^ e : ℕ) : L) = 0 := by
      rw [Nat.cast_pow, CharP.cast_eq_zero L p, zero_pow (by omega)]
    rw [show (Polynomial.C ((p ^ e : ℕ) : L) : Polynomial L) = 0 by simp [hpe], zero_mul]
  let eqv : AdjoinRoot m ≃ₐ[L] IntermediateField.adjoin L ({y} : Set B) :=
    IntermediateField.adjoinRootEquivAdjoin L (Algebra.IsIntegral.isIntegral y)
  let eqvK : AdjoinRoot m ≃+* K :=
    eqv.toRingEquiv.trans (RingEquiv.subringCongr (by
      ext z; change z ∈ IntermediateField.adjoin L ({y} : Set B) ↔ z ∈ K
      exact congrArg (z ∈ ·) hKeq |> Eq.to_iff))
  let dPoly : Polynomial L →+ AdjoinRoot m :=
    (AdjoinRoot.mk m).toAddMonoidHom.comp Polynomial.derivative.toAddMonoidHom
  have hker : ∀ q ∈ (Ideal.span ({m} : Set (Polynomial L))).toAddSubgroup, dPoly q = 0 := by
    intro q hq
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
    change AdjoinRoot.mk m (m * r).derivative = 0
    rw [Polynomial.derivative_mul, hdm, zero_mul, zero_add, map_mul, AdjoinRoot.mk_self, zero_mul]
  let dAR : AdjoinRoot m →+ AdjoinRoot m :=
    QuotientAddGroup.lift (Ideal.span {m}).toAddSubgroup dPoly hker
  have hdAR_mk : ∀ f : Polynomial L, dAR (AdjoinRoot.mk m f) = AdjoinRoot.mk m f.derivative :=
    fun _ => rfl
  have hdAR_mul : ∀ a b : AdjoinRoot m, dAR (a * b) = a * dAR b + dAR a * b := by
    intro a b
    induction a using AdjoinRoot.induction_on with | ih f =>
    induction b using AdjoinRoot.induction_on with | ih g =>
    rw [← map_mul, hdAR_mk, hdAR_mk, hdAR_mk, Polynomial.derivative_mul, map_add, map_mul,
      map_mul, add_comm]
  have hdAR_C : ∀ c : L, dAR (AdjoinRoot.of m c) = 0 := by
    intro c
    change dAR (AdjoinRoot.mk m (Polynomial.C c)) = 0
    rw [hdAR_mk, Polynomial.derivative_C, map_zero]
  have hdAR_root : dAR (AdjoinRoot.root m) = 1 := by
    change dAR (AdjoinRoot.mk m Polynomial.X) = 1
    rw [hdAR_mk, Polynomial.derivative_X, map_one]
  let D : K →+ K :=
    { toFun := fun x => eqvK (dAR (eqvK.symm x))
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨K, D, hFs_le s, hmemK, ?_, ?_, y, hys, hmemK y hys, ?_⟩
  · rintro ⟨x, hx⟩ hsep
    have hxL : x ∈ L := hFs_le t (mem_separableClosure_iff.mpr hsep)
    have hof : eqvK.symm ⟨x, hx⟩ = AdjoinRoot.of m ⟨x, hxL⟩ := by
      apply eqvK.injective
      rw [eqvK.apply_symm_apply]
      apply Subtype.ext
      change x = (eqv (algebraMap L (AdjoinRoot m) ⟨x, hxL⟩)).val
      rw [eqv.commutes]; rfl
    simp [D, hof, hdAR_C]
  · intro a b
    change eqvK (dAR (eqvK.symm (a * b))) = a * eqvK (dAR (eqvK.symm b)) + eqvK (dAR (eqvK.symm a)) * b
    rw [map_mul, hdAR_mul, map_add, map_mul, map_mul, eqvK.apply_symm_apply, eqvK.apply_symm_apply]
  · have hroot : eqvK.symm ⟨y, hmemK y hys⟩ = AdjoinRoot.root m := by
      apply eqvK.injective
      rw [eqvK.apply_symm_apply]
      apply Subtype.ext
      exact (congrArg Subtype.val
        (IntermediateField.adjoinRootEquivAdjoin_apply_root L (Algebra.IsIntegral.isIntegral y))).symm
    change eqvK (dAR (eqvK.symm ⟨y, hmemK y hys⟩)) ≠ 0
    rw [hroot, hdAR_root, map_one]
    exact one_ne_zero

lemma mat_deriv_mul {K : Type} [CommRing K] (D : K →+ K)
    (hm : ∀ a b, D (a * b) = a * D b + D a * b)
    (A C' : Matrix (Fin n) (Fin n) K) :
    (Matrix.of fun i j => D ((A * C') i j)) =
      (Matrix.of fun i j => D (A i j)) * C' + A * (Matrix.of fun i j => D (C' i j)) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, hm,
    Finset.sum_add_distrib]
  rw [add_comm]

lemma mat_deriv_inv {K : Type} [CommRing K] (D : K →+ K)
    (hm : ∀ a b, D (a * b) = a * D b + D a * b)
    (h1 : D 1 = 0) (u : (Matrix (Fin n) (Fin n) K)ˣ) :
    (Matrix.of fun i j => D (u.inv i j)) =
      -(u.inv * (Matrix.of fun i j => D (u.val i j)) * u.inv) := by
  have hd1 : (Matrix.of fun i j => D ((u.val * u.inv) i j)) = 0 := by
    ext i j
    rw [u.val_inv, Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply]
    split_ifs <;> simp [h1]
  rw [mat_deriv_mul D hm u.val u.inv] at hd1
  have h0 : u.val * (Matrix.of fun i j => D (u.inv i j)) =
      -((Matrix.of fun i j => D (u.val i j)) * u.inv) :=
    eq_neg_of_add_eq_zero_right hd1
  have hmul := congrArg (u.inv * ·) h0
  rw [← Matrix.mul_assoc, u.inv_val, Matrix.one_mul, Matrix.mul_neg, ← Matrix.mul_assoc] at hmul
  rw [hmul, ← Matrix.neg_mul, ← Matrix.neg_mul]

lemma poly_deriv_eval₂ {K0 K : Type} [CommRing K0] [CommRing K]
    [Algebra K0 K] [Algebra K0 B] [Algebra K B] [IsScalarTower K0 K B]
    (D : K →+ K) (hm : ∀ a b, D (a * b) = a * D b + D a * b)
    (hD0 : ∀ c : K0, D (algebraMap K0 K c) = 0)
    (a : TcV.Z n → K) (g : MvPolynomial (TcV.Z n) K0) :
    let dpt : TcV.Z n → Polynomial B := fun z =>
      Polynomial.C (algebraMap K B (a z)) + Polynomial.X * Polynomial.C (algebraMap K B (D (a z)))
    (eval₂ (Polynomial.C.comp (algebraMap K0 B)) dpt g).coeff 0 =
        algebraMap K B (eval₂ (algebraMap K0 K) a g) ∧
    (eval₂ (Polynomial.C.comp (algebraMap K0 B)) dpt g).coeff 1 =
        algebraMap K B (D (eval₂ (algebraMap K0 K) a g)) := by
  intro dpt
  induction g using MvPolynomial.induction_on with
  | C c =>
    simp only [eval₂_C, RingHom.comp_apply, Polynomial.coeff_C_zero, Polynomial.coeff_C_succ]
    rw [hD0 c, map_zero, ← IsScalarTower.algebraMap_apply K0 K B]
    exact ⟨rfl, rfl⟩
  | add f g hf hg =>
    rw [eval₂_add, eval₂_add, Polynomial.coeff_add, Polynomial.coeff_add, hf.1, hf.2, hg.1, hg.2]
    exact ⟨(map_add _ _ _).symm, by rw [← map_add, ← map_add]⟩
  | mul_X f z hf =>
    rw [eval₂_mul, eval₂_X]
    have hdpt : dpt z = Polynomial.C (algebraMap K B (a z)) +
        Polynomial.X * Polynomial.C (algebraMap K B (D (a z))) := rfl
    rw [hdpt, mul_add, ← mul_assoc _ Polynomial.X]
    constructor
    · rw [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
        Polynomial.coeff_mul_X_zero, zero_mul, add_zero, hf.1, eval₂_mul, eval₂_X, map_mul]
    · rw [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
        Polynomial.coeff_mul_X, hf.1, hf.2, eval₂_mul, eval₂_X, hm, map_add, map_mul, map_mul, add_comm]

lemma eval_deriv_zero_sub {K : IntermediateField F B}
    (hFsK : separableClosure F B ≤ K)
    (D : K →+ K) (hm : ∀ a b, D (a * b) = a * D b + D a * b)
    (hDs : ∀ x : K, IsSeparable F x.val → D x = 0)
    (a : TcV.Z n → K) (f : MvPolynomial (TcV.Z n) B)
    (hsep : ∀ s, IsSeparable F (f.coeff s))
    (hf0 : eval (fun z => (a z).val) f = 0) :
    let dpt : TcV.Z n → Polynomial B := fun z =>
      Polynomial.C (a z).val + Polynomial.X * Polynomial.C (D (a z)).val
    (eval₂ Polynomial.C dpt f).coeff 1 = 0 := by
  let Fs : IntermediateField F B := separableClosure F B
  letI : Algebra Fs K := (IntermediateField.inclusion hFsK).toAlgebra
  letI : IsScalarTower Fs K B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f0 : MvPolynomial (TcV.Z n) Fs :=
    ∑ s ∈ f.support, C ⟨f.coeff s, mem_separableClosure_iff.mpr (hsep s)⟩ * monomial s 1
  have hf0_map : MvPolynomial.map (algebraMap Fs B) f0 = f := by
    ext s
    rw [coeff_map]
    simp only [f0, coeff_sum, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' f.support s]
    by_cases hs : s ∈ f.support
    · simp [hs]
    · simp [hs]; exact (Finsupp.notMem_support_iff.mp hs).symm
  have hD0 : ∀ c : Fs, D (algebraMap Fs K c) = 0 := fun c =>
    hDs _ (mem_separableClosure_iff.mp c.property)
  have h := (poly_deriv_eval₂ (K0 := Fs) (K := K) (B := B) D hm hD0 a f0).2
  have hev0 : eval₂ (algebraMap Fs K) a f0 = 0 := by
    apply K.val.injective
    have heq_ev : K.val.toRingHom (eval₂ (algebraMap Fs K) a f0) =
        eval (fun z => (a z).val) (MvPolynomial.map (algebraMap Fs B) f0) := by
      rw [eval_map]
      exact eval₂_comp_left K.val.toRingHom (algebraMap Fs K) a f0
    change K.val.toRingHom (eval₂ (algebraMap Fs K) a f0) = 0
    rw [heq_ev, hf0_map, hf0]
  rw [hev0, map_zero, map_zero] at h
  intro dpt
  rw [← hf0_map, eval₂_map]
  exact h

/-- If a polynomial vanishes on a set Q whose vanishing ideal is generated by Fs-coeff
polynomials, then any K-point q ∈ Q satisfies the first-order vanishing condition. -/
lemma eval_deriv_ideal_zero {K : IntermediateField F B}
    (hFsK : separableClosure F B ≤ K)
    (D : K →+ K) (hm : ∀ a b, D (a * b) = a * D b + D a * b)
    (hDs : ∀ x : K, IsSeparable F x.val → D x = 0)
    {Q : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
    (hsepQ : ∀ f : MvPolynomial (TcV.Z n) B,
      (∀ g ∈ Q, eval (TcV.pt g.val g.inv) f = 0) →
      f ∈ Ideal.span {q : MvPolynomial (TcV.Z n) B |
        (∀ g ∈ Q, eval (TcV.pt g.val g.inv) q = 0) ∧
        ∀ s, IsSeparable F (q.coeff s)})
    (q : (Matrix (Fin n) (Fin n) K)ˣ)
    (hq : Units.map K.val.mapMatrix.toMonoidHom q ∈ Q)
    (f : MvPolynomial (TcV.Z n) B)
    (hf : ∀ g ∈ Q, eval (TcV.pt g.val g.inv) f = 0) :
    let a : TcV.Z n → K := TcV.pt q.val q.inv
    let dpt : TcV.Z n → Polynomial B := fun z =>
      Polynomial.C (a z).val + Polynomial.X * Polynomial.C (D (a z)).val
    (eval₂ Polynomial.C dpt f).coeff 1 = 0 := by
  intro a dpt
  let φ : MvPolynomial (TcV.Z n) B →+* Polynomial B := eval₂Hom Polynomial.C dpt
  have hc0 : ∀ g : MvPolynomial (TcV.Z n) B, (φ g).coeff 0 = eval (fun z => (a z).val) g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add x y hx hy => rw [map_add, Polynomial.coeff_add, hx, hy, map_add]
    | mul_X x z hx =>
      rw [map_mul, Polynomial.mul_coeff_zero, hx, map_mul, eval_X]
      congr 1; simp [φ, dpt]
  have hpt_eq : (fun z => (a z).val) =
      TcV.pt (Units.map K.val.mapMatrix.toMonoidHom q).val
        (Units.map K.val.mapMatrix.toMonoidHom q).inv := by
    funext z; rcases z with ⟨_ | _, i, j⟩ <;> rfl
  have hmem := hsepQ f hf
  refine Submodule.span_induction
    (p := fun x _ => (φ x).coeff 1 = 0) ?_ ?_ ?_ ?_ hmem
  · rintro r ⟨hr0, hrsep⟩
    exact eval_deriv_zero_sub hFsK D hm hDs a r hrsep (by rw [hpt_eq]; exact hr0 _ hq)
  · rw [map_zero, Polynomial.coeff_zero]
  · intro x y _ _ hx hy
    rw [map_add, Polynomial.coeff_add, hx, hy, add_zero]
  · intro r x hx0 hx
    rw [smul_eq_mul, map_mul, Polynomial.coeff_mul]
    have hxc0 : (φ x).coeff 0 = 0 := by
      rw [hc0]
      have h0 : ∀ g ∈ Q, eval (TcV.pt g.val g.inv) x = 0 := by
        refine Submodule.span_induction
          (p := fun y _ => ∀ g ∈ Q, eval (TcV.pt g.val g.inv) y = 0)
          ?_ ?_ ?_ ?_ hx0
        · rintro q' ⟨hq', _⟩; exact hq'
        · intro _ _; rw [map_zero]
        · intro u v _ _ hu hv g hg; rw [map_add, hu g hg, hv g hg, add_zero]
        · intro u v _ hv g hg; rw [smul_eq_mul, map_mul, hv g hg, mul_zero]
      rw [hpt_eq]; exact h0 _ hq
    simp [Finset.Nat.antidiagonal_succ, hxc0, hx]

lemma mat_unit_lift {K : IntermediateField F B} {u : (Matrix (Fin n) (Fin n) B)ˣ}
    (h1 : ∀ i j, u.val i j ∈ K) :
    ∃ uK : (Matrix (Fin n) (Fin n) K)ˣ, Units.map K.val.mapMatrix.toMonoidHom uK = u := by
  have hsign : ∀ (σ : Equiv.Perm (Fin n)) (x : B), x ∈ K → (Equiv.Perm.sign σ : ℤ) • x ∈ K := by
    intro σ x hx
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · simpa using hx
    · simpa using neg_mem hx
  have hdet : u.val.det ∈ K := by
    rw [Matrix.det_apply]
    exact sum_mem fun σ _ => hsign σ _ (prod_mem fun i _ => h1 _ _)
  have hinv : ∀ i j, u.inv i j ∈ K := by
    have heq : u.inv = u.val⁻¹ := (TcV.un_inv u).symm
    rw [heq, Matrix.inv_def]
    intro i j
    have hdet' : u.val.det⁻¹ ∈ K := inv_mem hdet
    have hadj : u.val.adjugate i j ∈ K := by
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine sum_mem fun σ _ => hsign σ _ (prod_mem fun k _ => ?_)
      by_cases hk : σ k = j
      · rw [hk, Matrix.updateRow_self, Pi.single_apply]
        split_ifs
        · exact one_mem K
        · exact zero_mem K
      · rw [Matrix.updateRow_ne hk]; exact h1 _ _
    rw [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    exact mul_mem hdet' hadj
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => ⟨u.val i j, h1 i j⟩
  let C' : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => ⟨u.inv i j, hinv i j⟩
  have hAC : A * C' = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) u.val_inv
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [Matrix.mul_apply]
    change K.val (∑ k : Fin n, A i k * C' k j) = K.val ((1 : Matrix (Fin n) (Fin n) K) i j)
    rw [map_sum]
    convert h using 1
    · exact Finset.sum_congr rfl fun k _ => map_mul K.val _ _
    · by_cases hij : i = j
      · subst hij; rw [if_pos rfl, Matrix.one_apply_eq, map_one]
      · rw [if_neg hij, Matrix.one_apply_ne hij, map_zero]
  have hCA : C' * A = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) u.inv_val
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [Matrix.mul_apply]
    change K.val (∑ k : Fin n, C' i k * A k j) = K.val ((1 : Matrix (Fin n) (Fin n) K) i j)
    rw [map_sum]
    convert h using 1
    · exact Finset.sum_congr rfl fun k _ => map_mul K.val _ _
    · by_cases hij : i = j
      · subst hij; rw [if_pos rfl, Matrix.one_apply_eq, map_one]
      · rw [if_neg hij, Matrix.one_apply_ne hij, map_zero]
  refine ⟨⟨A, C', hAC, hCA⟩, Units.ext ?_⟩
  ext i j; rfl

end DerivationSep

section WeightsSep
variable {p n : ℕ} [Fact p.Prime] {F B : Type} [Field F] [CharP F p]
variable [Field B] [Algebra F B] [Normal F B] [IsAlgClosed B] [CharP B p]

lemma weights_sep (p : ℕ) [Fact p.Prime] [CharP F p] [CharP B p]
    (E : IntermediateField F B) [Fintype (Hom E)] {m : ℤ} (hm : 0 < m) :
    ∃ c : Hom E → B, ∑ a, c a = 1 ∧
      (∀ g : B ≃ₐ[F] B, ∀ a, g (c a) = c (relab E g a)) ∧
      ∀ a, ∃ b : Bˣ, b.val ∈ separableClosure F B ∧ (b ^ m : Bˣ).val = c a := by
  obtain ⟨z, hz⟩ := trace_ne E
  let t := ∑ a : Hom E, a z
  let d (a : Hom E) := a z / t
  have sc : ∑ a, d a = 1 := by unfold d; rw [← Finset.sum_div]; exact div_self hz
  have mapc (g : B ≃ₐ[F] B) (a : Hom E) : g (d a) = d (relab E g a) := by
    have gt : g t = t := by
      unfold t; rw [map_sum]
      exact Fintype.sum_equiv (relab E g) _ _ fun _ => rfl
    unfold d; rw [map_div₀, gt]; rfl
  have nz : z ≠ 0 := fun h => hz (by simp [h])
  choose b hb using fun a => IsAlgClosed.exists_pow_nat_eq (d a) (by omega : 0 < m.toNat)
  have hsp : ∀ a, ∀ᶠ l in atTop, iterateFrobenius B p l (b a) ∈ separableClosure F B := fun a =>
    (RPar.eventually_sep p F (Matrix.of fun _ _ : Fin 1 => b a)).mono fun _ h => by
      simpa [RPar.fr] using h 0 0
  obtain ⟨l, hl⟩ := (eventually_all.mpr hsp).exists
  let φ := iterateFrobenius B p l
  refine ⟨fun a => φ (d a), ?_, ?_, ?_⟩
  · rw [← map_sum, sc, map_one]
  · intro g a
    simp only [φ, iterateFrobenius_def, map_pow, mapc]
  · intro a
    have hn : b a ≠ 0 := by
      intro e
      have h := hb a
      rw [e, zero_pow (by omega : m.toNat ≠ 0)] at h
      exact div_ne_zero ((map_ne_zero a).mpr nz) hz h.symm
    let u := Units.mk0 (φ (b a)) ((map_ne_zero φ).mpr hn)
    refine ⟨u, hl a, ?_⟩
    rw [← Int.toNat_of_nonneg hm.le, zpow_natCast, Units.val_pow_eq_pow_val]
    change (φ (b a)) ^ m.toNat = φ (d a)
    rw [← map_pow, hb]

lemma diag_sep {t : Bˣ} (ht : t.val ∈ separableClosure F B) (v : Fin n → ℤ) :
    RPar.sep F (LiuWeyl.WY.pt v t) := by
  intro i j
  by_cases e : i = j
  · subst j
    rw [LiuWeyl.WY.pt, Matrix.diagonal_apply_eq, Units.val_zpow_eq_zpow_val]
    have hmem : (t.val) ^ (v i) ∈ (separableClosure F B).toSubfield := by
      cases v i with
      | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem ht k
      | negSucc k => rw [zpow_negSucc]; exact inv_mem (pow_mem ht (k + 1))
    exact mem_separableClosure_iff.mp hmem
  · rw [LiuWeyl.WY.pt, Matrix.diagonal_apply_ne _ e]
    exact mem_separableClosure_iff.mp (zero_mem _)

end WeightsSep

section Kolchin
variable {n : ℕ} {B : Type} [Field B] [IsAlgClosed B]

lemma trace_of_nilp_sub_one {m : ℕ} (M : Matrix (Fin m) (Fin m) B)
    (hn : IsNilpotent (M - 1)) : M.trace = (m : B) := by
  have htr : (M - 1).trace = 0 := by
    obtain ⟨k, hk⟩ := hn
    have hc : (M - 1).charpoly = Polynomial.X ^ m := by
      have hroot : ∀ x : B, (M - 1).charpoly.eval x = 0 → x = 0 := by
        intro x hx
        have hd : ((M - 1) - x • 1).det = 0 := by
          have hev := Matrix.eval_charpoly (M - 1) x
          rw [hx] at hev
          have hneg : (M - 1) - x • 1 = -(Matrix.scalar (Fin m) x - (M - 1)) := by
            ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
          rw [hneg, Matrix.det_neg, ← hev, mul_zero]
        obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
        have hv' : (M - 1).mulVec v = x • v := sub_eq_zero.mp (by
          simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv)
        have hpow : ∀ r : ℕ, ((M - 1) ^ r).mulVec v = (x ^ r) • v := by
          intro r; induction r with
          | zero => simp
          | succ r ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul, ih,
              smul_smul, pow_succ, mul_comm]
        have hpk := hpow k
        rw [hk, Matrix.zero_mulVec] at hpk
        have hx0 : x ^ k = 0 := (smul_eq_zero.mp hpk.symm).resolve_right hv0
        exact eq_zero_of_pow_eq_zero hx0
      have hspl : (M - 1).charpoly.Splits := IsAlgClosed.splits _
      rw [hspl.eq_prod_roots_of_monic (Matrix.charpoly_monic (M - 1))]
      have hlen : (M - 1).charpoly.roots.card = m := by
        rw [← hspl.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hall : ∀ x ∈ (M - 1).charpoly.roots, x = 0 := fun x hx =>
        hroot x (Polynomial.isRoot_of_mem_roots hx)
      have hrep : (M - 1).charpoly.roots.map (fun a => Polynomial.X - Polynomial.C a) =
          Multiset.replicate m Polynomial.X := by
        rw [Multiset.eq_replicate]
        refine ⟨by rw [Multiset.card_map, hlen], fun q hq => ?_⟩
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hq
        simp [hall a ha]
      rw [hrep, Multiset.prod_replicate]
    by_cases hm : m = 0
    · subst hm; simp [Matrix.trace]
    · haveI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      have htr_eq := Matrix.trace_eq_neg_charpoly_coeff (M - 1)
      have hne_deg : m - 1 ≠ m := by omega
      rw [hc, Polynomial.coeff_X_pow, Fintype.card_fin, if_neg hne_deg, neg_zero] at htr_eq
      exact htr_eq
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, sub_eq_zero] at htr
  exact htr

private lemma kolchin_simple_trivial {G : Type} [Group G]
    {W : Type} [AddCommGroup W] [Module B W] [Module.Finite B W] [Nontrivial W]
    (res : G →* Module.End B W)
    (hmin : ∀ W' : Submodule B W, (∀ u : G, ∀ x ∈ W', res u x ∈ W') → W' = ⊥ ∨ W' = ⊤)
    (hnil : ∀ u : G, IsNilpotent (res u - 1)) :
    ∀ u : G, res u = 1 := by
  classical
  let A : Subalgebra B (Module.End B W) := Algebra.adjoin B (Set.range res)
  letI : Module A W := Module.compHom W A.val.toRingHom
  haveI : IsSimpleOrder (Submodule A W) :=
    { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
      eq_bot_or_eq_top := fun M => by
        let M' : Submodule B W :=
          { carrier := M.carrier, zero_mem' := M.zero_mem', add_mem' := M.add_mem',
            smul_mem' := fun c x hx => M.smul_mem (algebraMap B A c) hx }
        rcases hmin M' (fun u y hy => M.smul_mem ⟨res u, Algebra.subset_adjoin ⟨u, rfl⟩⟩ hy) with hb | ht
        · left; ext x; exact ⟨fun hx => (Submodule.mem_bot B).mp (hb ▸ hx), by rintro rfl; exact M.zero_mem⟩
        · right; ext x; exact ⟨fun _ => trivial, fun _ => show x ∈ M' by rw [ht]; trivial⟩ }
  haveI : IsSimpleModule A W := {}
  haveI : FiniteDimensional B A := inferInstance
  haveI : IsArtinianRing A := IsArtinianRing.of_finite B A
  have hJ : Ring.jacobson A = ⊥ := by
    ext a
    simp only [Submodule.mem_bot]
    constructor
    · intro ha
      apply Subtype.ext; ext x
      by_contra hx0
      let M : Submodule A W :=
        { carrier := {w : W | ∃ y : A, (y * a) • x = w}
          zero_mem' := ⟨0, by simp⟩, add_mem' := by
            rintro _ _ ⟨y1, rfl⟩ ⟨y2, rfl⟩
            refine ⟨y1 + y2, ?_⟩
            rw [add_mul]
            change (y1 * a + y2 * a).val x = (y1 * a).val x + (y2 * a).val x
            rw [Subalgebra.coe_add, LinearMap.add_apply]
          smul_mem' := by
            rintro c _ ⟨y, rfl⟩
            refine ⟨c * y, ?_⟩
            rw [mul_assoc]
            rfl }
      have hMne : M ≠ ⊥ := by
        intro hb
        have : a • x ∈ (⊥ : Submodule A W) := hb ▸ ⟨1, by simp⟩
        exact hx0 ((Submodule.mem_bot A).mp this)
      have hMtop : M = ⊤ := (eq_bot_or_eq_top M).resolve_left hMne
      obtain ⟨y, hy⟩ : -x ∈ M := hMtop ▸ trivial
      have hya : (y * a + 1).val x = 0 := by
        rw [Subalgebra.coe_add, Subalgebra.coe_one, LinearMap.add_apply, Module.End.one_apply]
        change (y * a) • x + x = 0
        rw [hy, neg_add_cancel]
      have hya_mem : y * a ∈ Ideal.jacobson (⊥ : Ideal A) := by
        rw [Ideal.jacobson_bot]; exact Ideal.mul_mem_left _ y ha
      obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.mp hya_mem 1
      have hz1 : z * (y * a + 1) = 1 := by
        have h0 : z * 1 * (y * a) + z - 1 = 0 := Ideal.mem_bot.mp hz
        have h1 : z * 1 * (y * a) + z = 1 := eq_of_sub_eq_zero h0
        rw [mul_one] at h1
        rw [mul_add, mul_one]; exact h1
      have h0 : x = 0 := by
        have h1 := congrArg z.val hya
        rw [map_zero] at h1
        have h2 : (z * (y * a + 1)).val x = 0 := h1
        rw [hz1, Subalgebra.coe_one, Module.End.one_apply] at h2
        exact h2
      exact hx0 (by rw [h0, map_zero]; rfl)
    · rintro rfl; exact zero_mem _
  haveI : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr hJ
  obtain ⟨m, d, hd, ⟨eqv⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed B A
  have hm1 : ∃ i0 : Fin m, ∀ j : Fin m, j ≠ i0 → eqv.symm (Pi.single j 1) = 0 := by
    have hex : ∃ i0 : Fin m, eqv.symm (Pi.single i0 1) ≠ 0 := by
      by_contra! hall
      have hsum : (1 : A) = ∑ i : Fin m, eqv.symm (Pi.single i 1) := by
        rw [← map_sum]
        have : (∑ i : Fin m, Pi.single i (1 : Matrix (Fin (d i)) (Fin (d i)) B)) = 1 := by
          funext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [this, map_one]
      simp [hall] at hsum
    obtain ⟨i0, hi0⟩ := hex
    refine ⟨i0, fun j hj => ?_⟩
    let e : A := eqv.symm (Pi.single i0 1)
    let M : Submodule A W :=
      { carrier := {w : W | ∃ x : W, e • x = w}
        zero_mem' := ⟨0, by simp⟩, add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, smul_add _ _ _⟩
        smul_mem' := by
          rintro a _ ⟨x, rfl⟩
          refine ⟨a • x, ?_⟩
          have hcomm : a * e = e * a := by
            apply eqv.injective
            simp only [map_mul, e, AlgEquiv.apply_symm_apply]
            funext l; by_cases hl : l = i0
            · subst hl
              rw [Pi.mul_apply, Pi.mul_apply, Pi.single_eq_same, mul_one, one_mul]
            · simp [Pi.single_apply, hl, mul_zero, zero_mul]
          show e • (a • x) = a • (e • x)
          rw [← mul_smul, ← hcomm, mul_smul] }
    have hMne : M ≠ ⊥ := by
      intro hb
      apply hi0
      apply Subtype.ext; ext x
      have : e • x = 0 := (Submodule.mem_bot A).mp (hb ▸ ⟨x, rfl⟩)
      exact this
    have hMtop : M = ⊤ := eq_bot_or_eq_top M |>.resolve_left hMne
    apply Subtype.ext; ext x
    obtain ⟨y, rfl⟩ : x ∈ M := hMtop ▸ trivial
    have hmul : eqv.symm (Pi.single j 1) * e = 0 := by
      rw [← map_mul]
      have : (Pi.single j (1 : Matrix (Fin (d j)) (Fin (d j)) B) : ∀ l, Matrix (Fin (d l)) (Fin (d l)) B) *
          Pi.single i0 (1 : Matrix (Fin (d i0)) (Fin (d i0)) B) = 0 := by
        funext l
        by_cases hl1 : l = j
        · subst hl1; simp [Pi.single_apply, hj]
        · simp [Pi.single_apply, hl1]
      rw [this, map_zero]
    have hact : (eqv.symm (Pi.single j 1)).val (e • y) = ((eqv.symm (Pi.single j 1) * e) • y) :=
      (mul_smul (eqv.symm (Pi.single j 1)) e y).symm
    change ((eqv.symm (Pi.single j 1)).val (e • y) : W) = 0
    rw [hact, hmul, zero_smul]
  obtain ⟨i0, hi0⟩ := hm1
  let eqv0 : A →ₐ[B] Matrix (Fin (d i0)) (Fin (d i0)) B :=
    (Pi.evalAlgHom B (fun i => Matrix (Fin (d i)) (Fin (d i)) B) i0).comp eqv.toAlgHom
  have heqv0_surj : Function.Surjective eqv0 := fun X =>
    ⟨eqv.symm (Pi.single i0 X), by simp [eqv0]⟩
  have heqv0_inj : Function.Injective eqv0 := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have heq : eqv a = Pi.single i0 (eqv0 a) := by
      funext j
      by_cases hj : j = i0
      · subst hj; simp [eqv0]
      · simp only [Pi.single_eq_of_ne hj]
        have h0 := hi0 j hj
        have : eqv a * Pi.single j 1 = 0 := by
          rw [← eqv.apply_symm_apply (Pi.single j 1), ← map_mul,
            show a * eqv.symm (Pi.single j 1) = 0 by rw [h0, mul_zero], map_zero]
        simpa [Pi.single_apply] using congrFun this j
    rw [ha, Pi.single_zero] at heq
    exact eqv.injective (by simpa using heq)
  intro u
  have htr_res (v : G) : (eqv0 ⟨res v, Algebra.subset_adjoin ⟨v, rfl⟩⟩).trace = (d i0 : B) := by
    apply trace_of_nilp_sub_one
    obtain ⟨r, hnil_res⟩ := hnil v
    refine ⟨r, ?_⟩
    have hsub : (⟨res v, Algebra.subset_adjoin ⟨v, rfl⟩⟩ - 1 : A) ^ r = 0 :=
      Subtype.ext (by simpa using hnil_res)
    have hlin : eqv0 ⟨res v, Algebra.subset_adjoin ⟨v, rfl⟩⟩ - 1 =
        eqv0 (⟨res v, Algebra.subset_adjoin ⟨v, rfl⟩⟩ - 1) := by
      rw [sub_eq_iff_eq_add, ← map_one eqv0, ← map_add eqv0]
      exact congrArg eqv0 (sub_add_cancel (⟨res v, Algebra.subset_adjoin ⟨v, rfl⟩⟩ : A) 1).symm
    rw [hlin, ← map_pow, hsub, map_zero]
  have htr_zero : ∀ X : Matrix (Fin (d i0)) (Fin (d i0)) B,
      ((eqv0 ⟨res u, Algebra.subset_adjoin ⟨u, rfl⟩⟩ - 1) * X).trace = 0 := by
    intro X
    obtain ⟨a, rfl⟩ := heqv0_surj X
    have hcl_sub : (Submonoid.closure (Set.range res) : Set (Module.End B W)) ⊆ Set.range res := by
      intro x hx
      refine Submonoid.closure_induction (motive := fun x _ => x ∈ Set.range res)
        ?_ ?_ ?_ hx
      · exact fun _ hy => hy
      · exact ⟨1, map_one res⟩
      · rintro _ _ _ _ ⟨v1, rfl⟩ ⟨v2, rfl⟩
        exact ⟨v1 * v2, map_mul res v1 v2⟩
    have hmem_span : a.val ∈ Submodule.span B (Set.range res) := by
      have ha_mem : a.val ∈ Submodule.span B (Submonoid.closure (Set.range res) : Set (Module.End B W)) := by
        rw [← Algebra.adjoin_eq_span]; exact a.property
      exact Submodule.span_mono hcl_sub ha_mem
    let L : Submodule B (Module.End B W) :=
      Submodule.span B (Set.range res)
    have hker : ∀ b ∈ L, ∃ hb : b ∈ A,
        ((eqv0 ⟨res u, Algebra.subset_adjoin ⟨u, rfl⟩⟩ - 1) * eqv0 ⟨b, hb⟩).trace = 0 := by
      intro b hb
      refine Submodule.span_induction
        (p := fun b _ => ∃ hb : b ∈ A,
          ((eqv0 ⟨res u, Algebra.subset_adjoin ⟨u, rfl⟩⟩ - 1) * eqv0 ⟨b, hb⟩).trace = 0)
        ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨v, rfl⟩
        have hvm : res v ∈ A := Algebra.subset_adjoin ⟨v, rfl⟩
        refine ⟨hvm, ?_⟩
        rw [sub_mul, one_mul, Matrix.trace_sub, ← map_mul]
        have hmu : (⟨res u, Algebra.subset_adjoin ⟨u, rfl⟩⟩ : A) * ⟨res v, hvm⟩ =
            ⟨res (u * v), Algebra.subset_adjoin ⟨u * v, rfl⟩⟩ :=
          Subtype.ext (map_mul res u v).symm
        rw [hmu, htr_res (u * v), htr_res v, sub_self]
      · exact ⟨A.zero_mem, by
          have hz : (⟨0, A.zero_mem⟩ : A) = 0 := rfl
          rw [hz, map_zero, Matrix.mul_zero, Matrix.trace_zero]⟩
      · rintro x y _ _ ⟨hx, htx⟩ ⟨hy, hty⟩
        refine ⟨A.add_mem hx hy, ?_⟩
        have ha' : (⟨x + y, A.add_mem hx hy⟩ : A) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [ha', map_add, mul_add, Matrix.trace_add, htx, hty, add_zero]
      · rintro c x _ ⟨hx, htx⟩
        refine ⟨A.smul_mem hx c, ?_⟩
        have hs' : (⟨c • x, A.smul_mem hx c⟩ : A) = c • ⟨x, hx⟩ := rfl
        rw [hs', map_smul, Matrix.mul_smul, Matrix.trace_smul, htx, smul_zero]
    exact (hker a.val hmem_span).2
  have hmat : eqv0 ⟨res u, Algebra.subset_adjoin ⟨u, rfl⟩⟩ = 1 := by
    apply sub_eq_zero.mp
    ext i j
    have h := htr_zero (Matrix.single j i 1)
    rw [Matrix.trace] at h
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one,
      mul_zero] at h
    rw [Finset.sum_eq_single i] at h
    · rw [Finset.sum_eq_single j] at h
      · simpa using h
      · intro b _ hb; simp [hb.symm]
      · intro hab; exact absurd (Finset.mem_univ j) hab
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha.symm]
    · intro hab; exact absurd (Finset.mem_univ i) hab
  exact congrArg Subtype.val (heqv0_inj (show eqv0 ⟨res u, Algebra.subset_adjoin ⟨u, rfl⟩⟩ =
    eqv0 1 by rw [map_one]; exact hmat))

/-- Kolchin theorem: a unipotent matrix subgroup over an algebraically closed field
stabilizes a complete flag and is therefore solvable. -/
lemma kolchin_flag {V : Type} [AddCommGroup V] [Module B V] [Module.Finite B V]
    (U : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hU : ∀ u ∈ U, (u.val - 1) ^ n = 0)
    (ρ : U →* Module.End B V)
    (hnil : ∀ u : U, IsNilpotent (ρ u - 1)) :
    ∃ F : ℕ → Submodule B V, Monotone F ∧
      (∀ i ≤ Module.finrank B V, Module.finrank B (F i) = i) ∧
      ∀ u : U, ∀ i, ∀ x ∈ F i, ρ u x ∈ F i := by
  classical
  have _ := hU
  generalize hd : Module.finrank B V = d
  induction d generalizing V with
  | zero =>
    refine ⟨fun _ => ⊥, monotone_const, fun i hi => by
      have : i = 0 := by omega
      subst this; simp, fun _ _ _ hx => by simp_all⟩
  | succ d ih =>
    let S : Set ℕ := {k | 0 < k ∧ ∃ W : Submodule B V,
      Module.finrank B W = k ∧ ∀ u : U, ∀ x ∈ W, ρ u x ∈ W}
    have hSne : S.Nonempty := ⟨d + 1, Nat.succ_pos d, ⊤, by simpa using hd, fun _ _ _ => trivial⟩
    let k := Nat.find hSne
    obtain ⟨hkpos, W, hWdim, hWstab⟩ := Nat.find_spec hSne
    have hWmin : ∀ W' : Submodule B V, W' ≤ W → (∀ u : U, ∀ x ∈ W', ρ u x ∈ W') →
        W' = ⊥ ∨ W' = W := by
      intro W' hle hst
      by_cases h0 : W' = ⊥
      · exact Or.inl h0
      · right
        have hp : 0 < Module.finrank B W' := by
          haveI : Nontrivial W' := Submodule.nontrivial_iff_ne_bot.mpr h0
          exact Module.finrank_pos
        have hge : k ≤ Module.finrank B W' := Nat.find_min' hSne ⟨hp, W', rfl, hst⟩
        exact Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle)
          (hWdim.symm ▸ hge))
    have hWnt : Nontrivial W := by
      rw [← Module.finrank_pos_iff (R := B)]
      omega
    -- Restrict ρ to W
    let res : U →* Module.End B W :=
      { toFun := fun u => (ρ u).restrict (hWstab u)
        map_one' := by ext x; simp
        map_mul' := fun u v => by ext x; simp }
    have hWfix : ∀ u : U, res u = 1 := by
      haveI : Nontrivial W := hWnt
      refine kolchin_simple_trivial res (fun W' hst => ?_) (fun u => ?_)
      · rcases hWmin (W'.map W.subtype) (Submodule.map_subtype_le W W')
            (by rintro u _ ⟨y, hy, rfl⟩; exact ⟨res u y, hst u y hy, rfl⟩) with hb | ht
        · left; ext x; exact ⟨fun hx => Subtype.ext ((Submodule.mem_bot B).mp (hb ▸ ⟨x, hx, rfl⟩)),
            by rintro rfl; exact W'.zero_mem⟩
        · right; ext x; refine ⟨fun _ => trivial, fun _ => ?_⟩
          have hxW : (x : V) ∈ W'.map W.subtype := by rw [ht]; exact x.property
          obtain ⟨y, hy, hyeq⟩ := hxW; exact (Subtype.ext hyeq) ▸ hy
      · obtain ⟨r, hr⟩ := hnil u
        refine ⟨r, ?_⟩
        ext x
        have hpow : ∀ t : ℕ, ((((res u - 1) ^ t) x : W) : V) = ((ρ u - 1) ^ t) x.val := by
          intro t; induction t with
          | zero => simp
          | succ t iht =>
            rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply,
              LinearMap.sub_apply, Submodule.coe_sub, LinearMap.sub_apply, ← iht]; rfl
        rw [hpow r, hr]; simp
    -- Pick a nonzero vector in W
    obtain ⟨v0, hv0⟩ := exists_ne (0 : W)
    let L : Submodule B V := B ∙ v0.val
    have hLdim : Module.finrank B L = 1 := finrank_span_singleton (fun h => hv0 (Subtype.ext h))
    have hLfix : ∀ u : U, ∀ x ∈ L, ρ u x ∈ L := by
      intro u x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have hfix : ρ u v0.val = v0.val := congrArg (fun f : Module.End B W => (f v0).val) (hWfix u)
      rw [map_smul, hfix]
      exact Submodule.smul_mem L c (Submodule.subset_span rfl)
    let ρQ : U →* Module.End B (V ⧸ L) :=
      { toFun := fun u => Submodule.mapQ L L (ρ u) (hLfix u)
        map_one' := by ext x; simp
        map_mul' := fun u v => by ext x; simp }
    have hnilQ : ∀ u : U, IsNilpotent (ρQ u - 1) := by
      intro u
      obtain ⟨r, hr⟩ := hnil u
      refine ⟨r, ?_⟩
      apply LinearMap.ext; intro x
      induction x using Quotient.inductionOn with | h v =>
      have hpow : ∀ t : ℕ, ((ρQ u - 1) ^ t) (L.mkQ v) = L.mkQ (((ρ u - 1) ^ t) v) := by
        intro t; induction t with
        | zero => simp
        | succ t iht =>
          simp only [pow_succ', Module.End.mul_apply, iht, LinearMap.sub_apply, Module.End.one_apply]
          simp [ρQ, map_sub]
      change ((ρQ u - 1) ^ r) (L.mkQ v) = 0
      rw [hpow r, hr]; simp
    have hQdim : Module.finrank B (V ⧸ L) = d := by
      have := Submodule.finrank_quotient_add_finrank L
      omega
    obtain ⟨FQ, hFQm, hFQd, hFQs⟩ := ih ρQ hnilQ hQdim
    let F : ℕ → Submodule B V
      | 0 => ⊥
      | i + 1 => (FQ i).comap L.mkQ
    refine ⟨F, ?_, ?_, ?_⟩
    · intro i j hij
      cases i with
      | zero => exact bot_le
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact Submodule.comap_mono (hFQm (by omega))
    · intro i hi
      cases i with
      | zero => simp [F]
      | succ i =>
        have hker : L ≤ F (i + 1) := fun x hx => by
          change L.mkQ x ∈ FQ i
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hx]
          exact zero_mem _
        have hdim_eq : Module.finrank B (F (i + 1)) = Module.finrank B (FQ i) + Module.finrank B L := by
          have := LinearMap.finrank_range_add_finrank_ker (L.mkQ.domRestrict (F (i + 1)))
          have hrng : LinearMap.range (L.mkQ.domRestrict (F (i + 1))) = FQ i := by
            ext y; constructor
            · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx
            · intro hy
              obtain ⟨x, hx⟩ := Submodule.mkQ_surjective L y
              exact ⟨⟨x, by change L.mkQ x ∈ FQ i; rw [hx]; exact hy⟩, hx⟩
          have hkr : Module.finrank B (LinearMap.ker (L.mkQ.domRestrict (F (i + 1)))) =
              Module.finrank B L := by
            let fL : L →ₗ[B] LinearMap.ker (L.mkQ.domRestrict (F (i + 1))) :=
              { toFun := fun x => ⟨⟨x.val, hker x.property⟩, by
                  change L.mkQ x.val = 0
                  exact (Submodule.Quotient.mk_eq_zero L).mpr x.property⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            let e : L ≃ₗ[B] LinearMap.ker (L.mkQ.domRestrict (F (i + 1))) :=
              LinearEquiv.ofBijective fL
                ⟨fun _ _ h => Subtype.ext (congrArg (fun z => z.val.val) h),
                 fun ⟨⟨x, _⟩, hx⟩ => ⟨⟨x, (Submodule.Quotient.mk_eq_zero L).mp hx⟩, rfl⟩⟩
            exact e.finrank_eq.symm
          rw [hrng, hkr] at this
          exact this.symm
        rw [hdim_eq, hFQd i (by omega), hLdim]
    · intro u i x hx
      cases i with
      | zero => simp [F] at hx; simp [F, hx]
      | succ i =>
        change L.mkQ (ρ u x) ∈ FQ i
        have : L.mkQ (ρ u x) = ρQ u (L.mkQ x) := rfl
        rw [this]
        exact hFQs u i _ hx

lemma kolchin_solvable (U : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hU : ∀ u ∈ U, (u.val - 1) ^ n = 0) : Group.IsSolvable U := by
  let ρ : U →* Module.End B (Fin n → B) :=
    { toFun := fun u => Matrix.toLin' u.val.val
      map_one' := Matrix.toLin'_one
      map_mul' := fun u v => Matrix.toLin'_mul u.val.val v.val.val }
  have hnil : ∀ u : U, IsNilpotent (ρ u - 1) := fun u => by
    refine ⟨n, ?_⟩
    have h1 : ρ u - 1 = Matrix.toLin' (u.val.val - 1) := by
      change Matrix.toLin' u.val.val - 1 = Matrix.toLin' (u.val.val - 1)
      rw [map_sub, Matrix.toLin'_one]; rfl
    have hpow : ∀ k : ℕ, (Matrix.toLin' (u.val.val - 1)) ^ k = Matrix.toLin' ((u.val.val - 1) ^ k) := by
      intro k; induction k with
      | zero => exact Matrix.toLin'_one.symm
      | succ k ih => rw [pow_succ, ih, pow_succ, Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
    rw [h1, hpow, hU u.val u.property, map_zero]
  obtain ⟨F, hFm, hFd, hFs⟩ := kolchin_flag U hU ρ hnil
  have hFdn : ∀ i ≤ n, Module.finrank B (F i) = i := fun i hi =>
    hFd i (by simpa [Module.finrank_pi, Fintype.card_fin] using hi)
  exact FL.flag_solvable U F hFm hFdn (fun g hg => hFs ⟨g, hg⟩)

end Kolchin

end
end IRPC
