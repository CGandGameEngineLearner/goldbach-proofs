import Mathlib
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_ShaFiniteness_Pad_Defs
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place_Frobenius

/-!
# A monogenic evaluation table over the integers of C_p

The monogenic hypothesis identifies the column module directly with the span
of the Vandermonde columns. Mutual determinant divisibility gives an equality
of norms without selecting generators in a valuation ring. The integral basis
then supplies both the discriminant and nonvanishing for every logarithm.

Adapted in part from OpenAI, openai/math, Apache License 2.0,
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness/Pad
In particular Det.lean and Discr.lean. This version uses the given enumeration
over arbitrary number fields, and replaces the local triangular construction
with the stipulated equality of generated algebras.
-/

noncomputable section
namespace BsdLocal
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness NumberField

/- The coordinate difference of two evaluations on an integral algebra
is bounded by the same constant as on any set of algebra generators. -/

theorem mono_coord_adjoin {p : Nat.Primes} [Fact p.val.Prime] {d : ℕ}
    {S : Set (Fin d → ↥(PadicComplexInt p.val))} (i j : Fin d)
    {u : ℝ} (hu : 0 ≤ u)
    (hs : ∀ x ∈ S, ‖(x j : Cp p) - (x i : Cp p)‖ ≤ u)
    {x : Fin d → ↥(PadicComplexInt p.val)}
    (hx : x ∈ Algebra.adjoin ↥(PadicComplexInt p.val) S) :
    ‖(x j : Cp p) - (x i : Cp p)‖ ≤ u := by
  have unit (r : ↥(PadicComplexInt p.val)) : ‖(r : Cp p)‖ ≤ 1 := by
    rw [PadicComplex.norm_eq_norm p.val]
    exact (Valued.toNormedField.norm_le_one_iff (x := (r : Cp p))).mpr r.property
  refine Algebra.adjoin_induction (p := fun x _ => ‖(x j : Cp p) - (x i : Cp p)‖ ≤ u)
    hs ?_ ?_ ?_ hx
  · intro r
    change ‖(r : Cp p) - (r : Cp p)‖ ≤ u
    simpa only [sub_self, norm_zero] using hu
  · intro a b _ _ ha hb
    change ‖((a j : Cp p) + b j) - ((a i : Cp p) + b i)‖ ≤ u
    rw [add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  · intro a b _ _ ha hb
    change ‖(a j : Cp p) * b j - (a i : Cp p) * b i‖ ≤ u
    rw [show (a j : Cp p) * b j - (a i : Cp p) * b i =
      ((a j : Cp p) - a i) * b j + (a i : Cp p) * ((b j : Cp p) - b i) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (unit (b j))).trans ha
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (unit (a i))).trans hb

theorem mono_contact {K : Type} [Field K] [NumberField K]
    {p : Nat.Primes} [Fact p.val.Prime] {d : ℕ} (ν : Fin d ≃ FinEmb K p)
    (T : RingOfIntegers K →+* (Fin d → ↥(PadicComplexInt p.val)))
    (a : Fin d → ↥(PadicComplexInt p.val))
    (ht : ∀ z : RingOfIntegers K, ∀ i : Fin d, (T z i : Cp p) = (ν i) (z : K))
    (ha : Algebra.adjoin ↥(PadicComplexInt p.val) (Set.range T) =
      Algebra.adjoin ↥(PadicComplexInt p.val) {a}) :
    ∀ i j : Fin d, ‖(a j : Cp p) - (a i : Cp p)‖ =
      (⨆ z : RingOfIntegers K, ‖(ν j) (z : K) - (ν i) (z : K)‖) := by
  intro i j
  let f := fun z : RingOfIntegers K => ‖(ν j) (z : K) - (ν i) (z : K)‖
  have upper (z : RingOfIntegers K) : f z ≤ ‖(a j : Cp p) - (a i : Cp p)‖ := by
    unfold f
    rw [← ht z j, ← ht z i]
    refine mono_coord_adjoin (S := {a}) i j (norm_nonneg _) ?_ ?_
    · rintro x (rfl : x = a)
      exact le_rfl
    · rw [← ha]
      exact Algebra.subset_adjoin ⟨z, rfl⟩
  have bd : BddAbove (Set.range f) := ⟨_, Set.forall_mem_range.mpr upper⟩
  have nf : 0 ≤ ⨆ z, f z := (norm_nonneg _).trans (le_ciSup bd 0)
  refine le_antisymm (mono_coord_adjoin (S := Set.range T) i j nf ?_ ?_) (ciSup_le upper)
  · rintro _ ⟨z, rfl⟩
    rw [ht z j, ht z i]
    exact le_ciSup bd z
  · rw [ha]
    exact Algebra.subset_adjoin (Set.mem_singleton a)

end BsdLocal
end

noncomputable section
namespace BsdLocal
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness NumberField

/- The determinant argument is adapted from OpenAI, openai/math
   25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0,
   OAI/NumberTheory/ShaFiniteness/Pad/Det.lean (Ram.det_dvd). -/
theorem det_dvd {ι R : Type} [DecidableEq ι] [Fintype ι] [CommRing R]
    (M N : Matrix ι ι R)
    (h : Submodule.span R (Set.range N.col) ≤ Submodule.span R (Set.range M.col)) :
    M.det ∣ N.det := by
  rw [← Matrix.range_mulVecLin M] at h
  choose x hx using fun i => LinearMap.mem_range.mp (h (Submodule.subset_span ⟨i, rfl⟩))
  let X : Matrix ι ι R := .of fun i j => x j i
  have fac : M * X = N := Matrix.ext fun i j => congrFun (hx j) i
  rw [← fac, Matrix.det_mul]
  exact dvd_mul_right _ _

/- The column powers suffice because the product algebra has rank d. -/
theorem vandermonde_adjoin {R : Type} [CommRing R] [Nontrivial R] {d : ℕ} (a : Fin d → R) :
    Submodule.span R (Set.range (Matrix.vandermonde a).col) =
      (Algebra.adjoin R {a}).toSubmodule := by
  have col (i : Fin d) : (Matrix.vandermonde a).col i = a ^ i.val := by
    funext j
    rw [Matrix.col_apply, Matrix.vandermonde_apply, Pi.pow_apply]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [col]
    exact (Algebra.adjoin R {a}).pow_mem (Algebra.self_mem_adjoin_singleton R a) _
  · intro x hx
    change x ∈ Algebra.adjoin R {a} at hx
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨f, hf⟩ := hx
    have hi : IsIntegral R a := Algebra.IsIntegral.isIntegral a
    have hd : (minpoly R a).natDegree ≤ d := by
      simpa only [Module.finrank_pi, Fintype.card_fin] using minpoly.natDegree_le (A := R) a
    refine Submodule.span_mono ?_ (hi.mem_span_pow ⟨f, hf.symm⟩)
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castLE hd i, col _⟩

theorem mono_columns {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    [Fact p.val.Prime] {d : ℕ}
    (T : RingOfIntegers K →+* (Fin d → ↥(PadicComplexInt p.val)))
    (a : Fin d → ↥(PadicComplexInt p.val))
    (ha : Algebra.adjoin ↥(PadicComplexInt p.val) (Set.range T) =
      Algebra.adjoin ↥(PadicComplexInt p.val) {a}) :
    Submodule.span ↥(PadicComplexInt p.val) (Set.range (Matrix.vandermonde a).col) =
      Submodule.span ↥(PadicComplexInt p.val) (Set.range T) := by
  rw [vandermonde_adjoin, ← ha, Algebra.adjoin_eq_span]
  have h : Submonoid.closure (Set.range T) = MonoidHom.mrange T :=
    Submonoid.closure_eq (MonoidHom.mrange T)
  rw [h, MonoidHom.coe_mrange]

end BsdLocal
end

noncomputable section
namespace BsdLocal
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness NumberField

/- Adapted from OpenAI/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   OAI/NumberTheory/ShaFiniteness/Pad/Discr.lean, Apache-2.0.
   Reindex an integral basis by the given enumeration of embeddings. -/

open Module

theorem mono_basis {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    [Fact p.val.Prime] {d : ℕ} (ν : Fin d ≃ FinEmb K p)
    (T : RingOfIntegers K →+* (Fin d → ↥(PadicComplexInt p.val)))
    (ht : ∀ z : RingOfIntegers K, ∀ i : Fin d, (T z i : Cp p) = (ν i) (z : K)) :
    ∃ b : Module.Basis (Fin d) ℤ (NumberField.RingOfIntegers K),
      let M := Matrix.of (fun i j : Fin d => T (b j) i)
      Submodule.span ↥(PadicComplexInt p.val) (Set.range M.col) =
        Submodule.span ↥(PadicComplexInt p.val) (Set.range T) ∧
      (NumberField.discr K : Cp p) =
        (((M.det : ↥(PadicComplexInt p.val)) : Cp p) ^ 2) := by
  let g : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ FinEmb K p :=
    Fintype.equivOfCardEq (((Embeddings.card K (Cp p)).trans
      (finrank_eq_card_basis (integralBasis K))).symm)
  let f := g.trans ν.symm
  let b := (RingOfIntegers.basis K).reindex f
  refine ⟨b, ?_⟩
  let M := Matrix.of fun i j : Fin d => T (b j) i
  constructor
  · apply le_antisymm
    · exact Submodule.span_mono (Set.range_subset_iff.mpr fun j => ⟨b j, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      rw [← b.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_zsmul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · change (discr K : Cp p) = (algebraMap ↥(PadicComplexInt p.val) (Cp p)) M.det ^ 2
    rw [RingHom.map_det, ← map_intCast (algebraMap ℚ (Cp p)), coe_discr,
      ← Algebra.discr_reindex _ _ f,
      Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two _ _ _
        (ν.trans (RingHom.equivRatAlgHom _ _)), ← Matrix.det_transpose]
    congr 2
    ext i j
    change (ν i) (integralBasis K (f.symm j)) = (T (b j) i : Cp p)
    unfold b
    rw [integralBasis_apply, ht, Basis.reindex_apply]

end BsdLocal
end

noncomputable section
namespace BsdLocal
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness NumberField

/- With the definitions from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   (Apache-2.0), lean/OAI/NumberTheory/ShaFiniteness/Pad/Defs.lean.
   Reindex all embeddings and all integral arguments by the same automorphism. -/
theorem mono_gal {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    [Fact p.val.Prime] [IsGalois ℚ K] (v w : FinEmb K p) :
    localDiffAt v = localDiffAt w := by
  let : Algebra K (Cp p) := v.toAlgebra
  let σ : Gal(K/ℚ) := w.toRatAlgHom.restrictNormal' K
  let e : Equiv.Perm (FinEmb K p) :=
    { toFun := fun u => u.comp σ.toRingEquiv.toRingHom
      invFun := fun u => u.comp σ.symm.toRingEquiv.toRingHom
      left_inv := fun u => RingHom.ext fun x => congrArg u (σ.apply_symm_apply x)
      right_inv := fun u => RingHom.ext fun x => congrArg u (σ.symm_apply_apply x) }
  have hv : e v = w := RingHom.ext fun x => w.toRatAlgHom.restrictNormal_commutes K x
  let a := (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toEquiv
  rw [← hv]
  unfold localDiffAt
  refine finsum_eq_of_bijective e e.bijective fun u => ?_
  unfold padContact
  exact congrArg (fun r => -Real.log r)
    (a.iSup_comp (g := fun z : 𝓞 K => ‖v z - u z‖)).symm

end BsdLocal
end

noncomputable section
namespace BsdLocal
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness NumberField

/- We adapt the triangular sum argument of openai/math, Apache-2.0,
   25d68c071b4859f800ddbe07a3d51f37830104d2, ShaFiniteness/Pad/Det.lean.
   The given enumeration fixes our triangle. Nonvanishing of the full product
   below follows from the discriminant, without any choice of separating elements. -/
private theorem off_diagonal {d : ℕ} (f : Fin d → Fin d → ℝ)
    (hs : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  have upper (i : Fin d) : Finset.Ioi i = (Finset.univ.filter (fun j => i < j)) := by
    ext j
    simp
  simp_rw [upper, two_mul, Finset.sum_filter]
  conv =>
    rhs
    rhs
    rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs j i]
  rcases lt_trichotomy i j with h|h|h
  · simp [h, h.not_gt]
  · subst j
    simp [hz]
  · simp [h, h.not_gt]

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} [Fact p.val.Prime] {d : ℕ}

private theorem integral_le {x y : ↥(PadicComplexInt p.val)} (h : x ∣ y) :
    ‖(y : Cp p)‖ ≤ ‖(x : Cp p)‖ := by
  obtain ⟨z, rfl⟩ := h
  change ‖(x : Cp p) * (z : Cp p)‖ ≤ _
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [PadicComplex.norm_eq_norm]
  exact Valued.toNormedField.norm_le_one_iff.mpr z.property

omit [NumberField K] in
theorem det_contacts (ν : Fin d ≃ FinEmb K p) (a : Fin d → ↥(PadicComplexInt p.val))
    (con : ∀ i j : Fin d, ‖(a j : Cp p) - (a i : Cp p)‖ =
      ⨆ z : RingOfIntegers K, ‖ν j (z : K) - ν i (z : K)‖)
    (M : Matrix (Fin d) (Fin d) ↥(PadicComplexInt p.val))
    (dvd : (Matrix.vandermonde a).det ∣ M.det)
    (rev : M.det ∣ (Matrix.vandermonde a).det) :
    ‖(M.det : Cp p)‖ = ∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
      ⨆ z : RingOfIntegers K, ‖ν j (z : K) - ν i (z : K)‖ := by
  rw [le_antisymm (integral_le dvd) (integral_le rev), Matrix.det_vandermonde]
  change ‖algebraMap ↥(PadicComplexInt p.val) (Cp p) _‖ = _
  simp only [map_prod, norm_prod]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  exact con i j

theorem log_discr (ν : Fin d ≃ FinEmb K p)
    (M : Matrix (Fin d) (Fin d) ↥(PadicComplexInt p.val))
    (eq : (discr K : Cp p) = (M.det : Cp p) ^ 2)
    (val : ‖(M.det : Cp p)‖ = ∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
      ⨆ z : RingOfIntegers K, ‖ν j (z : K) - ν i (z : K)‖) :
    -Real.log ‖(discr K : Cp p)‖ = ∑ᶠ v : FinEmb K p, localDiffAt v := by
  let g (i j : Fin d) := ⨆ z : RingOfIntegers K, ‖ν j (z : K) - ν i (z : K)‖
  have symm (i j : Fin d) : g i j = g j i := by
    exact iSup_congr fun z => norm_sub_rev _ _
  have h : (discr K : Cp p) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
  rw [eq] at h
  have hn : ‖(M.det : Cp p)‖ ≠ 0 := norm_ne_zero_iff.mpr (fun e => h (by rw [e]; simp))
  rw [val] at hn
  have nz (i : Fin d) : ∏ j ∈ Finset.Ioi i, g i j ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)
  have contacts : (∑ᶠ v : FinEmb K p, localDiffAt v) =
      ∑ i : Fin d, ∑ j : Fin d, -Real.log (g i j) := by
    rw [← finsum_comp_equiv ν, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [localDiffAt, ← finsum_comp_equiv ν, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [symm i j]
    rfl
  rw [contacts, off_diagonal _ (fun i j => by rw [symm]) (fun i => by simp [g]),
    eq, norm_pow, val, Real.log_pow]
  change -((↑(2 : ℕ) : ℝ) * Real.log (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, g i j)) = _
  rw [Real.log_prod (fun i _ => nz i)]
  simp [Real.log_prod (Finset.prod_ne_zero_iff.mp (nz _)), Finset.sum_neg_distrib]

end BsdLocal
end

open BsdLocal NumberField OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness

theorem Conjectures.Bsd.ClosureShaMonogenicDiscriminantStage : (∀ (K : Type) [Field K] [NumberField K]
  (p : Nat.Primes) [Fact p.val.Prime]
  (d : ℕ) (ν : Fin d ≃ OAI.NumberTheory.RankCircuits.FinEmb K p),
  let R := ↥(PadicComplexInt p.val);
  ∀ (T : NumberField.RingOfIntegers K →+* (Fin d → R))
    (a : Fin d → R),
  (∀ z : NumberField.RingOfIntegers K, ∀ i : Fin d,
    ((T z i : R) : OAI.NumberTheory.RankCircuits.Cp p) =
      (ν i) (z : K)) →
  Algebra.adjoin R (Set.range T) = Algebra.adjoin R {a} →
  let C := Submodule.span R (Set.range T);
  let V := Matrix.vandermonde a;
  (∀ i j : Fin d,
    ‖((a j : R) : OAI.NumberTheory.RankCircuits.Cp p) -
      ((a i : R) : OAI.NumberTheory.RankCircuits.Cp p)‖ =
    (⨆ z : NumberField.RingOfIntegers K,
      ‖(ν j) (z : K) - (ν i) (z : K)‖)) ∧
  Submodule.span R (Set.range V.col) = C ∧
  (∀ M : Matrix (Fin d) (Fin d) R,
    Submodule.span R (Set.range M.col) = C →
    (V.det ∣ M.det ∧ M.det ∣ V.det) ∧
    ‖((M.det : R) : OAI.NumberTheory.RankCircuits.Cp p)‖ =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
        (⨆ z : NumberField.RingOfIntegers K,
          ‖(ν j) (z : K) - (ν i) (z : K)‖)) ∧
  (∃ b : Module.Basis (Fin d) ℤ (NumberField.RingOfIntegers K),
    let M := Matrix.of (fun i j : Fin d => T (b j) i);
    Submodule.span R (Set.range M.col) = C ∧
    (NumberField.discr K : OAI.NumberTheory.RankCircuits.Cp p) =
      (((M.det : R) : OAI.NumberTheory.RankCircuits.Cp p) ^ 2)) ∧
  (-Real.log ‖(NumberField.discr K : OAI.NumberTheory.RankCircuits.Cp p)‖ =
    ∑ᶠ v : OAI.NumberTheory.RankCircuits.FinEmb K p,
      OAI.NumberTheory.ShaFiniteness.localDiffAt v) ∧
  (OAI.NumberTheory.RankCircuits.diffLog K p =
      (∑ᶠ v : OAI.NumberTheory.RankCircuits.FinEmb K p,
        OAI.NumberTheory.ShaFiniteness.localDiffAt v) / (Module.finrank ℚ K : ℝ) ∧
    ∀ [IsGalois ℚ K] (v : OAI.NumberTheory.RankCircuits.FinEmb K p),
      OAI.NumberTheory.RankCircuits.diffLog K p =
        OAI.NumberTheory.ShaFiniteness.localDiffAt v)) := by
  intro K _ _ p _ d ν R T a ht ha C V
  have con := mono_contact ν T a ht ha
  have col : Submodule.span R (Set.range V.col) = C := mono_columns T a ha
  refine ⟨con, col, ?_, mono_basis ν T ht, ?_⟩
  · intro M hM
    have dvd := det_dvd V M (le_of_eq (hM.trans col.symm))
    have rev := det_dvd M V (le_of_eq (col.trans hM.symm))
    exact ⟨⟨dvd, rev⟩, det_contacts ν a con M dvd rev⟩
  · obtain ⟨b, hb, eq⟩ := mono_basis ν T ht
    let M : Matrix (Fin d) (Fin d) R := Matrix.of (fun i j => T (b j) i)
    have dvd := det_dvd V M (le_of_eq (hb.trans col.symm))
    have rev := det_dvd M V (le_of_eq (col.trans hb.symm))
    have h := log_discr ν M eq (det_contacts ν a con M dvd rev)
    refine ⟨h, ?_, ?_⟩
    · rw [diffLog, h]
    · intro _ v
      have deg : (Module.finrank ℚ K : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
      rw [diffLog, h, finsum_eq_sum_of_fintype]
      simp_rw [fun w : FinEmb K p => mono_gal w v]
      rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
        mul_div_cancel_left₀ _ deg]

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50 % ) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annota-
      tions, el-
      aborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, im-
      port, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a “NOTICE” text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS
-/
