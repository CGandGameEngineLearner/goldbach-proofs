import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Mechanically ported Layer 1 (BertiniTheory / Polar.Proof) onto ClosureShaAvCoarseV1 + ClosureShaAvApproxBaseV1.

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

namespace OAI.NumberTheory.ShaFiniteness
abbrev Amb := Conjectures.Bsd.ShaAvCoarseV1.Amb
abbrev AutC := Conjectures.Bsd.ShaAvCoarseV1.AutC
abbrev alg : Amb := Conjectures.Bsd.ShaAvCoarseV1.alg
abbrev Fixes (g : AutC) (K : Amb) : Prop := Conjectures.Bsd.ShaAvCoarseV1.Fixes g K
abbrev fixer (K : Amb) : Subgroup AutC := Conjectures.Bsd.ShaAvCoarseV1.fixer K
end OAI.NumberTheory.ShaFiniteness

namespace SAV
abbrev PV := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV
abbrev AV := Conjectures.Bsd.ShaAvCoarseV1.SAV.AV
abbrev SmoothKit := Conjectures.Bsd.ShaAvApproxBaseV1.SmoothKit
abbrev BertiniTheory := Conjectures.Bsd.ShaAvApproxBaseV1.BertiniTheory
abbrev Aug := Conjectures.Bsd.ShaAvApproxBaseV1.Aug
abbrev Inf := Conjectures.Bsd.ShaAvApproxBaseV1.Inf
abbrev Arc := Conjectures.Bsd.ShaAvApproxBaseV1.Arc
abbrev Params := Conjectures.Bsd.ShaAvApproxBaseV1.Params
abbrev dPol := @Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.dPol
lemma dPol_apply {σ : Type*} [Fintype σ] (f : MvPolynomial σ ℂ) (z v : σ → ℂ) :
    dPol f z v = ∑ i, v i * MvPolynomial.eval z (MvPolynomial.pderiv i f) := rfl
abbrev zeros := @Conjectures.Bsd.ShaAvApproxBaseV1.zeros
abbrev TransverseAt := @Conjectures.Bsd.ShaAvApproxBaseV1.TransverseAt
abbrev Transverse := @Conjectures.Bsd.ShaAvApproxBaseV1.Transverse

instance instFintypePV (X : PV) : Fintype X.ι := X.fin
instance instLinearOrderPV (X : PV) : LinearOrder X.ι := X.ord
instance instCoeSortPV : CoeSort Conjectures.Bsd.ShaAvCoarseV1.SAV.PV Type := ⟨Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.pts⟩
instance instCoeSortAV : CoeSort Conjectures.Bsd.ShaAvCoarseV1.SAV.AV Type := ⟨fun X => X.pts⟩
instance instAddCommGroupAV (X : AV) : AddCommGroup X.pts := X.add

end SAV

-- ==== SOURCE: OAI.NumberTheory.ShaAV.AG.CI.Trace ====
section
/-!
# Stable diagonal determinant

An elementary residue-style calculation used for a linear degree bound.
Over a commutative ring let `x` be a tuple of elements, `X` formal variables.
Write `Xᵢ^(n+1)` as a matrix times `(Xⱼ - xⱼ)`. The determinant, modulo the
ideal `(Xᵢ^(n+1))`, kills each `Xⱼ - xⱼ`; and its coefficient at multi-index
`(n,...,n)` is a unit.
-/

section
noncomputable section

namespace SAV.CI

open MvPolynomial Matrix

variable {σ R : Type*} [Fintype σ] [CommRing R]

/-- Constant multi-index. -/
def box (n : ℕ) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => n)

lemma box_apply (n : ℕ) (i : σ) : box n i = n := by simp [box]

lemma degree_box (n : ℕ) : (box n : σ →₀ ℕ).degree = Fintype.card σ * n := by
  simp [Finsupp.degree_eq_sum, box_apply]

omit [Fintype σ] in
private lemma coeff_pow_mul_eq_zero {d : σ →₀ ℕ} {i : σ} {a : ℕ}
    (h : d i < a) (p : MvPolynomial σ R) : (X i ^ a * p).coeff d = 0 := by
  classical
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  split
  · rename_i hle
    have := hle i
    simp only [Finsupp.single_eq_same] at this
    exact False.elim (not_le.mpr h this)
  · rfl

variable [DecidableEq σ]

lemma adj_mul_expand (M : Matrix σ σ R) (v : σ → R) (i : σ) :
    v i * M.det = ∑ j, (M j ⬝ᵥ v) * M.adjugate i j := by
  have h := mulVec_mulVec v M.adjugate M
  rw [adjugate_mul, smul_mulVec, one_mulVec] at h
  have hii := congrFun h.symm i
  rw [Pi.smul_apply, smul_eq_mul] at hii
  rw [mul_comm, hii]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma coeff_box_update {n : ℕ} {M : Matrix σ σ (MvPolynomial σ R)}
    (hM : ∀ i, M i ⬝ᵥ X = X i ^ (n + 1)) (i : σ) {v : σ → MvPolynomial σ R}
    (hv : v ⬝ᵥ X = X i ^ (n + 1)) :
    (M.updateRow i v).det.coeff (box n) = M.det.coeff (box n) := by
  rw [← sub_add_cancel v (M i), det_updateRow_add, updateRow_eq_self, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  suffices (M.updateRow i (v - M i)).det.coeff (box n) = 0 by rw [this, zero_add]
  rw [← coeff_X_mul _ i, adj_mul_expand, coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : j = i
  · subst j
    rw [updateRow_self, sub_dotProduct, hM, hv, sub_self, zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · rw [updateRow_ne h, hM]
    exact coeff_pow_mul_eq_zero (by simp [box_apply, h]) _

private lemma coeff_box_same {n : ℕ} {D : Matrix σ σ (MvPolynomial σ R)}
    (hD : ∀ i, D i ⬝ᵥ X = X i ^ (n + 1)) (s : Finset σ)
    {M : Matrix σ σ (MvPolynomial σ R)}
    (hM : ∀ i, M i ⬝ᵥ X = X i ^ (n + 1)) (he : ∀ i ∉ s, M i = D i) :
    M.det.coeff (box n) = D.det.coeff (box n) := by
  induction s using Finset.induction_on generalizing M with
  | empty =>
    rw [show M = D from Matrix.ext fun i _ => congrFun (he i (by simp)) _]
  | @insert i s _ ih =>
    rw [← coeff_box_update hM i (hD i)]
    apply ih
    · intro j
      by_cases h : j = i
      · rw [h, updateRow_self, hD]
      · rw [updateRow_ne h, hM]
    · intro j hj
      by_cases h : j = i
      · rw [h, updateRow_self]
      · rw [updateRow_ne h, he j (by simp [h, hj])]

/-- Transformation identity at the origin. -/
lemma coeff_box_eq_one {n : ℕ} {M : Matrix σ σ (MvPolynomial σ R)}
    (hM : ∀ i, M i ⬝ᵥ X = X i ^ (n + 1)) : M.det.coeff (box n) = 1 := by
  let D : Matrix σ σ (MvPolynomial σ R) := diagonal (fun i => X i ^ n)
  have hD (i) : D i ⬝ᵥ X = X i ^ (n + 1) := by
    simp [D, dotProduct, diagonal_apply, pow_succ]
  have e : D.det = monomial (box n) 1 := by
    simp [D, monomial_eq, Finsupp.prod_fintype, box_apply]
  rw [coeff_box_same hD Finset.univ hM (by simp), e]
  simp

lemma coeff_box_isUnit {n : ℕ} {M : Matrix σ σ (MvPolynomial σ R)} {x : σ → R}
    (hM : ∀ i, M i ⬝ᵥ (X - C ∘ x) = X i ^ (n + 1)) : IsUnit (M.det.coeff (box n)) := by
  rw [← Ideal.span_singleton_eq_top]
  by_contra h
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
  have hx0 (i) : x i ^ (n + 1) = 0 := by
    have hi := congrArg (eval x) (hM i)
    simpa [dotProduct] using hi.symm
  let f := Ideal.Quotient.mk m
  have hx (i) : f (x i) = 0 := by
    have hxi := congrArg f (hx0 i)
    rw [map_pow, map_zero] at hxi
    by_contra hi
    exact pow_ne_zero _ hi hxi
  have hc : f (M.det.coeff (box n)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span rfl))
  rw [← coeff_map, RingHom.map_det] at hc
  have hh : ∀ i, (MvPolynomial.map f).mapMatrix M i ⬝ᵥ X = X i ^ (n + 1) := by
    intro i
    have hi := congrArg (MvPolynomial.map f) (hM i)
    have e : (MvPolynomial.map f) ∘ (X - C ∘ x) = X := by
      ext i : 1
      simp [hx]
    rw [RingHom.map_dotProduct, e, map_pow, map_X] at hi
    exact hi
  rw [coeff_box_eq_one hh] at hc
  exact one_ne_zero hc

/-- Coefficient extraction against the determinant computes evaluation up to
one unit independent of the polynomial. -/
lemma coeff_mul_det {n : ℕ} {M : Matrix σ σ (MvPolynomial σ R)} {x : σ → R}
    (hM : ∀ i, M i ⬝ᵥ (X - C ∘ x) = X i ^ (n + 1)) (p : MvPolynomial σ R) :
    (p * M.det).coeff (box n) = eval x p * M.det.coeff (box n) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [coeff_C_mul, eval_C]
  | add p q hp hq => rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, eval_add, add_mul]
  | mul_X p i hp =>
    have h : (((X - C ∘ x : σ → MvPolynomial σ R) i * M.det) * p).coeff (box n) = 0 := by
      rw [adj_mul_expand, Finset.sum_mul, coeff_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hM, mul_assoc]
      exact coeff_pow_mul_eq_zero (by simp [box_apply]) _
    change (((X i - C (x i)) * M.det) * p).coeff (box n) = 0 at h
    rw [mul_assoc, mul_comm M.det p, sub_mul, coeff_sub, coeff_C_mul, hp, sub_eq_zero] at h
    rw [mul_comm p (X i), mul_assoc, h, eval_mul, eval_X, mul_assoc]

private lemma det_mem (I : Ideal R) (M : Matrix σ σ R) (h : ∀ i j, M i j ∈ I) :
    M.det ∈ I ^ Fintype.card σ := by
  rw [det_apply']
  refine Ideal.sum_mem _ fun τ _ => ?_
  have hh : ∏ i, M (τ i) i ∈ I ^ Fintype.card σ := by
    simpa using Ideal.prod_mem_prod (fun i (_ : i ∈ Finset.univ) => h (τ i) i)
  exact Ideal.mul_mem_left _ _ hh

lemma eval_eq_zero {n d m : ℕ} {M : Matrix σ σ (MvPolynomial σ R)} {x : σ → R}
    (hM : ∀ i, M i ⬝ᵥ (X - C ∘ x) = X i ^ (n + 1))
    (hd : ∀ i j, M i j ∈ idealOfVars σ R ^ d)
    (hm : Fintype.card σ * n < m + d * Fintype.card σ)
    {p : MvPolynomial σ R} (hp : p ∈ idealOfVars σ R ^ m) :
    eval x p = 0 := by
  have hmem := Ideal.mul_mem_mul hp (det_mem _ M hd)
  rw [← pow_mul, ← pow_add] at hmem
  have hh := (mem_pow_idealOfVars_iff' _ _).mp hmem (box n) (by rwa [degree_box])
  rw [coeff_mul_det hM] at hh
  exact (coeff_box_isUnit hM).mul_left_eq_zero.mp hh

end SAV.CI
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.AV.Pivot ====
section
/-!
# Choosing pivots for Galois descent

The coordinates of the row-reduced basis of an invariant subspace are
themselves invariant. We use this observation with finite-dimensional spaces
of polynomials, where the coordinates are coefficients and invariance is
under all ambient-field automorphisms fixing the data.
-/

section
noncomputable section

namespace SAV
open Module

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Some selection of coordinates identifies the space with a tuple space. -/
theorem exists_pivots (coord : ι → Dual k V)
    (hc : ∀ v, (∀ i, coord i v = 0) → v = 0) :
    ∃ (pivot : Fin (finrank k V) → ι) (e : V ≃ₗ[k] Fin (finrank k V) → k),
      ∀ v i, e v i = coord (pivot i) v := by
  have h : Submodule.span k (Set.range coord) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    by_contra! he
    exact hz (hc z (fun i => he _ (Set.mem_range_self i)))
  -- As in SF.exists_basis_subset.
  let b₀ := Basis.ofSpan h.ge
  let b := b₀.reindex (b₀.indexEquiv (finBasis k V).dualBasis)
  have hb (i) : ∃ j, coord j = b i := by
    dsimp only [b]
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset h.ge (Set.mem_range_self _)
  choose p hp using hb
  refine ⟨p, (evalEquiv k V).trans b.dualBasis.equivFun, fun v i => ?_⟩
  rw [LinearEquiv.trans_apply, Basis.dualBasis_equivFun, hp]
  rfl

/-- One basis is invariant under every coordinatewise field automorphism
preserving the space. -/
theorem exists_fixed_basis (coord : ι → Dual k V)
    (hc : ∀ v, (∀ i, coord i v = 0) → v = 0) :
    ∃ b : Basis (Fin (finrank k V)) k V, ∀ (g : k ≃+* k),
      (∀ v, ∃ w, ∀ i, coord i w = g (coord i v)) →
      ∀ j i, g (coord i (b j)) = coord i (b j) := by
  obtain ⟨p,e,he⟩ := exists_pivots coord hc
  let b := Basis.ofEquivFun e
  refine ⟨b, fun g hg j i => ?_⟩
  obtain ⟨w,hw⟩ := hg (b j)
  suffices w = b j from (hw i).symm.trans (congrArg (coord i) this)
  apply e.injective
  funext m
  rw [he w, hw, ← he]
  have : e = b.equivFun := by simp [b]
  rw [this, Basis.equivFun_self]
  split <;> simp

end SAV
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Polar.Avoid ====
section
/-!
# Avoidance over a residue grid
-/

namespace SAV.Polar

open MvPolynomial IsLocalRing

variable {K ι : Type*} [Field K]

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

private lemma integral_reduction (v : Valuation K Γ)
    (P : MvPolynomial ι K) (hP : P ≠ 0) :
    ∃ Q : MvPolynomial ι v.valuationSubring,
      map (residue v.valuationSubring) Q ≠ 0 ∧ Q.support ⊆ P.support ∧
      ∃ c, map v.valuationSubring.subtype Q = C c * P := by
  let A := v.valuationSubring
  obtain ⟨m, hm, h⟩ := P.support.exists_max_image (fun k => v (P.coeff k))
      (support_nonempty.mpr hP)
  have hm' : P.coeff m ≠ 0 := mem_support_iff.mp hm
  let c := (P.coeff m)⁻¹
  have hc (i) : v (c * P.coeff i) ≤ 1 := by
    by_cases hi : P.coeff i = 0
    · simp [hi]
    rw [map_mul, show v c = (v (P.coeff m))⁻¹ from map_inv₀ ..]
    exact (inv_mul_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hm'))).mpr
      (h i (mem_support_iff.mpr hi))
  have hP' : C c * P ∈ Set.range ⇑(map A.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    rintro z hz
    obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp hz
    rw [coeff_C_mul]
    exact ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := hP'
  have he (i) : (Q.coeff i).val = c * P.coeff i := by
    simpa [coeff_map, coeff_C_mul] using congrArg (fun p => AddMonoidAlgebra.coeff p i) hQ
  refine ⟨Q, fun hz => ?_, fun i hi => ?_, c, hQ⟩
  · have hmQ : Q.coeff m = 1 := Subtype.ext ((he m).trans (inv_mul_cancel₀ hm'))
    have := congrArg (fun p => AddMonoidAlgebra.coeff p m) hz
    simp [coeff_map, hmQ] at this
  · refine mem_support_iff.mpr fun hn => mem_support_iff.mp hi (Subtype.ext ?_)
    simp [he, hn]

private lemma avoid_valuation [Finite ι] (v : Valuation K Γ) (s : Finset K)
    (hint : ∀ a ∈ s, v a ≤ 1)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 1 ≤ v (a - b))
    (P : MvPolynomial ι K) (hP : P ≠ 0) (hd : P.totalDegree < s.card) :
    ∃ x : ι → K, (∀ i, x i ∈ s) ∧
      ∀ y, (∀ i, v (y i - x i) < 1) → eval y P ≠ 0 := by
  let A := v.valuationSubring
  have hclose (a b : A) :
      residue A a = residue A b ↔ v (a.val - b.val) < 1 := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    rfl
  let g (a : s) : A := ⟨a, hint _ a.2⟩
  let f : s ↪ ResidueField A :=
    ⟨fun a => residue A (g a), fun a b h => by
      apply Subtype.ext
      by_contra e
      exact (hsep _ a.2 _ b.2 e).not_gt ((hclose _ _).mp h)⟩
  let t := s.attach.map f
  obtain ⟨Q, hQ0, hQd, c, hQ⟩ := integral_reduction v P hP
  let R := map (residue A) Q
  have hd' (i) : degreeOf i R < t.card := by
    have hdeg : R.totalDegree ≤ P.totalDegree :=
      Finset.sup_mono ((support_map_subset _ _).trans hQd)
    exact (degreeOf_le_totalDegree R i).trans_lt (hdeg.trans_lt (by simpa [t] using hd))
  have hgood := mt (eq_zero_of_eval_zero_at_prod_finset R (fun _ => t) hd') hQ0
  push Not at hgood
  obtain ⟨x, hx, hx'⟩ := hgood
  choose a _ ha using fun i => Finset.mem_map.mp (hx i)
  refine ⟨fun i => a i, fun i => (a i).2, fun y hy hz => hx' ?_⟩
  have hy' (i) : v (y i) ≤ 1 := by
    rw [← sub_add_cancel (y i) (a i)]
    exact (v.map_add _ _).trans (max_le (hy i).le (hint _ (a i).2))
  let b (i) : A := ⟨y i, hy' i⟩
  have hb : eval b Q = 0 := by
    apply_fun A.subtype
    · rw [map_eval, hQ, show ⇑A.subtype ∘ b = y from rfl, map_mul, hz, mul_zero, map_zero]
    · exact Subtype.val_injective
  have hx : residue A ∘ b = x :=
    funext fun i => ((hclose (b i) (g (a i))).mpr (hy i)).trans (ha i)
  simpa only [map_eval, hx, map_zero] using congrArg (residue A) hb

/-- A nonzero polynomial of degree less than the size of a residue
grid is nonvanishing on a whole residue class. -/
theorem avoid [Finite ι] (v : AbsoluteValue K ℝ)
    (hv : ∀ a b, v (a + b) ≤ max (v a) (v b)) (s : Finset K)
    (hint : ∀ a ∈ s, v a ≤ 1)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 1 ≤ v (a - b))
    (P : MvPolynomial ι K) (hP : P ≠ 0) (hd : P.totalDegree < s.card) :
    ∃ x : ι → K, (∀ i, x i ∈ s) ∧
      ∀ y, (∀ i, v (y i - x i) < 1) → eval y P ≠ 0 := by
  let w : Valuation K NNReal := {
    toFun := fun x => ⟨v x, v.nonneg x⟩
    map_zero' := Subtype.ext (map_zero v)
    map_one' := Subtype.ext (map_one v)
    map_mul' := fun x y => Subtype.ext (map_mul v x y)
    map_add_le_max' := fun x y => hv x y
  }
  exact avoid_valuation w s hint hsep P hP hd

end SAV.Polar
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Polar.Growth ====
section
/-! # Crude polynomial bounds -/

section

namespace SAV.Polar

/-- Growth bound convenient for recording polynomial dependence. -/
def Growth (f : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ d : ℕ, f d ≤ (d + 2) ^ C

namespace Growth

variable {f g : ℕ → ℕ}

lemma id : Growth fun d => d :=
  ⟨1, fun d => by rw [pow_one]; exact Nat.le_add_right ..⟩

lemma const (n : ℕ) : Growth fun _ => n :=
  ⟨n, fun d => (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left (by omega) _)⟩

lemma add (hf : Growth f) (hg : Growth g) : Growth fun d => f d + g d := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b + 1, fun d => ?_⟩
  have hfa : f d ≤ (d + 2) ^ max a b :=
    (ha d).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  have hgb : g d ≤ (d + 2) ^ max a b :=
    (hb d).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))
  rw [pow_succ, Nat.mul_add, Nat.mul_two]
  exact (Nat.add_le_add hfa hgb).trans (Nat.le_add_left ..)

lemma mul (hf : Growth f) (hg : Growth g) : Growth fun d => f d * g d := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun d => by rw [pow_add]; exact Nat.mul_le_mul (ha d) (hb d)⟩

lemma pow (hf : Growth f) (n : ℕ) : Growth fun d => f d ^ n := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * n, fun d => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha d) n⟩

end Growth
end SAV.Polar
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Polar.Minor ====
section
/-!
# Square minors for infinite row sets

The matrix still has finitely many columns. Related finite-index rank
lemma: `BSD.C04.Minor.exists_minor`.
-/

namespace SAV.Polar

open Module Matrix

variable {K V ι σ : Type*} [Field K]

/-- Extract an independent family of the given size. -/
lemma select_independent [AddCommGroup V] [Module K V] [Fintype ι]
    {u : σ → V} {W : Submodule K V} [Module.Finite K W]
    (hu : Submodule.span K (Set.range u) = W)
    (hd : finrank K W = Fintype.card ι) :
    ∃ c : ι → σ, LinearIndependent K (u ∘ c) := by
  obtain ⟨s, hsu, hs, hli⟩ := exists_linearIndependent K (Set.range u)
  have hs' : Submodule.span K (Set.range (Subtype.val : s → V)) = W := by
    rwa [Subtype.range_val, hs]
  haveI : Module.Finite K (Submodule.span K (Set.range (Subtype.val : s → V))) :=
    hs'.symm ▸ ‹_›
  haveI := (Basis.span hli).linearIndependent.finite
  letI := Fintype.ofFinite s
  let e : ι ≃ s := Fintype.equivOfCardEq (by rw [← hd, ← hs', finrank_span_eq_card hli])
  choose c hc using fun i => hsu (e i).property
  have h : u ∘ c = Subtype.val ∘ e := funext hc
  exact ⟨c, h.symm ▸ hli.comp _ e.injective⟩

variable [Fintype ι] [DecidableEq ι]

/-- Injectivity is detected by a nonzero square minor. -/
theorem minor_test (M : Matrix σ ι K) :
    (∀ v, M *ᵥ v = 0 → v = 0) ↔ ∃ r : ι → σ, (M.submatrix r id).det ≠ 0 := by
  constructor
  · intro h
    let rows (i : σ) : (ι → K) →ₗ[K] K := (LinearMap.proj i).comp M.mulVecLin
    have sp : Submodule.span K (Set.range rows) = ⊤ := by
      refine Submodule.span_eq_top_of_ne_zero ?_
      intro v hv
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (mt (h v) hv)
      exact ⟨rows i, ⟨i, rfl⟩, hi⟩
    have hd : finrank K ((ι → K) →ₗ[K] K) = Fintype.card ι :=
      Subspace.dual_finrank_eq.trans (finrank_fintype_fun_eq_card ..)
    obtain ⟨r, hr⟩ := select_independent sp (by rwa [finrank_top])
    refine ⟨r, fun hdet => ?_⟩
    obtain ⟨v, hv, hv'⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    let Z : Submodule K ((ι → K) →ₗ[K] K) := LinearMap.ker (LinearMap.applyₗ v)
    have hZ : ⊤ ≤ Z := by
      rw [← hr.span_eq_top_of_card_eq_finrank' hd.symm]
      exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact congrFun hv' i)
    exact hv (h v (funext fun i => hZ (show rows i ∈ ⊤ from trivial)))
  · rintro ⟨r, hr⟩ v hv
    exact not_ne_iff.mp fun h => hr (exists_mulVec_eq_zero_iff.mp
      ⟨v, h, funext fun i => congrFun hv (r i)⟩)

/-- Independence of functions is detected by a square evaluation minor. -/
theorem eval_minor_test (f : ι → σ → K) :
    LinearIndependent K f ↔ ∃ x : ι → σ, (Matrix.of fun i j => f j (x i)).det ≠ 0 := by
  let M : Matrix σ ι K := .of fun i j => f j i
  change _ ↔ ∃ x : ι → σ, (M.submatrix x id).det ≠ 0
  have h (v : ι → K) : ∑ j, v j • f j = M *ᵥ v := by
    ext i
    simp [mulVec, dotProduct, M, mul_comm]
  rw [← minor_test, Fintype.linearIndependent_iff]
  simp only [h]
  exact ⟨fun h v hv => funext (h v hv), fun h v hv => congrFun (h v hv)⟩

end SAV.Polar
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Polar.Motion ====
section
/-!
# Generic motion

A generic finite list of complex parameters can be varied freely by derivations
over given countably many constants. We construct the derivations on an
algebraically independent family generating up to algebraic extension.
-/

namespace SAV.Polar

open MvPolynomial KaehlerDifferential Cardinal

variable {K L I : Type} [Field K] [Field L]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- The polynomial algebra on a transcendence basis maps formally étale
into a characteristic zero extension. -/
lemma formallyEtale_of_basis [CharZero L] [Algebra K L] {a : I → L}
    (ha : IsTranscendenceBasis K a) :
    (aeval (R := K) a).toRingHom.FormallyEtale := by
  let S := Set.range a
  let A := Algebra.adjoin K S
  let F := IntermediateField.adjoin K S
  letI : Algebra.IsAlgebraic F L := ha.isAlgebraic_field
  haveI : Algebra.FormallyEtale A F :=
    .of_isLocalization (nonZeroDivisors A)
  haveI : Algebra.FormallyEtale F L :=
    .of_isSeparable F L
  have hor : (algebraMap A L).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr (.comp _ F _)
  let e := ha.1.aevalEquiv
  have he : e.toAlgHom.toRingHom.FormallyEtale := by
    letI := e.toAlgHom.toRingHom.toAlgebra
    change Algebra.FormallyEtale (MvPolynomial I K) A
    exact Algebra.FormallyEtale.of_equiv (A := MvPolynomial I K)
      { e with commutes' := fun _ => rfl }
  exact he.comp hor

lemma exists_motion_of_basis [CharZero L] [Algebra K L] {a : I → L}
    (ha : IsTranscendenceBasis K a) (v : I → L) :
    ∃ δ : Derivation K L L, (∀ i, δ (a i) = v i) := by
  let P := MvPolynomial I K
  letI : Algebra P L := (aeval (R := K) a).toRingHom.toAlgebra
  haveI : IsScalarTower K P L :=
    .of_algebraMap_eq fun x => ((aeval (R := K) a).commutes x).symm
  haveI : Algebra.FormallyEtale P L := formallyEtale_of_basis ha
  let base : Derivation K P L := mkDerivation K v
  let lift : Ω[L⁄K] →ₗ[L] L :=
    (base.liftKaehlerDifferential.liftBaseChange L).comp
      (tensorKaehlerEquivOfFormallyEtale K P L).symm.toLinearMap
  refine ⟨lift.compDer (D K L), fun i => ?_⟩
  have hai : algebraMap P L (X i) = a i := aeval_X (R := K) a i
  change lift ((D K L) (a i)) = _
  rw [← hai]
  simp [lift, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, base]
  exact mkDerivation_X ..

/-- Parameters with arbitrary first-order motion over the constants. -/
theorem exists_parameters (ι : Type) [Countable ι] {s : Set ℂ} (hs : s.Countable) :
    ∃ a : ι → ℂ, ∀ b : ι → ℂ, ∃ D : Derivation ℚ ℂ ℂ,
        (∀ x ∈ s, D x = 0) ∧ (∀ i, D (a i) = b i) := by
  let A := IntermediateField.adjoin ℚ s
  obtain ⟨T, ht⟩ := exists_isTranscendenceBasis A ℂ
  have ha : #A ≤ ℵ₀ :=
    (IntermediateField.cardinalMk_adjoin_le ℚ s).trans <| max_le
      (max_le mk_le_aleph0 (mk_le_aleph0_iff.mpr hs)) le_rfl
  have hi : ℵ₀ < #T := by
    by_contra! h
    let r := Set.range (Subtype.val : T → ℂ)
    let E := IntermediateField.adjoin A r
    have hr : #r ≤ ℵ₀ := by simpa [r] using h
    have he : #E ≤ ℵ₀ :=
      (IntermediateField.cardinalMk_adjoin_le A r).trans <| max_le (max_le ha hr) le_rfl
    haveI : Algebra.IsAlgebraic E ℂ := ht.isAlgebraic_field
    have := (Algebra.IsAlgebraic.cardinalMk_le_max E ℂ).trans (max_le he le_rfl)
    exact (mk_complex.symm ▸ aleph0_lt_continuum).not_ge this
  obtain ⟨e⟩ : Nonempty (ι ↪ T) := (show #ι ≤ #T from mk_le_aleph0.trans hi.le)
  refine ⟨fun i => e i, fun b => ?_⟩
  obtain ⟨δ, hδ⟩ := exists_motion_of_basis ht (Function.extend e b 0)
  refine ⟨δ.restrictScalars ℚ, fun x hx =>
    δ.map_algebraMap ⟨x, IntermediateField.subset_adjoin _ _ hx⟩,
    fun i => (hδ _).trans (e.injective.extend_apply _ _ _)⟩

variable {I : Type} [Fintype I]

private def Chain (δ : Derivation ℚ ℂ ℂ) (p : MvPolynomial I ℂ) : Prop :=
  ∀ x, δ (eval x p) = ∑ i, δ (x i) * eval x (pderiv i p)

private lemma chain_of_kills_constants' (p : MvPolynomial I ℂ) :
    ∃ t : Set ℂ, t.Finite ∧ ∀ δ : Derivation ℚ ℂ ℂ, (∀ z ∈ t, δ z = 0) → Chain δ p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
      refine ⟨{a}, Set.finite_singleton _, fun δ h x => ?_⟩
      simp [h a rfl]
  | add p q hp hq =>
      obtain ⟨t, tf, hp⟩ := hp
      obtain ⟨s, sf, hq⟩ := hq
      refine ⟨t ∪ s, tf.union sf, fun δ h x => ?_⟩
      rw [map_add, map_add, hp δ (fun _ m => h _ (.inl m)),
        hq δ (fun _ m => h _ (.inr m)), ← Finset.sum_add_distrib]
      simp [mul_add]
  | mul_X p i hp =>
      obtain ⟨t, tf, hp⟩ := hp
      refine ⟨t, tf, fun δ h x => ?_⟩
      rw [map_mul, δ.leibniz, hp δ h]
      simp [pderiv_X, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum, mul_left_comm]
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ h
        simp [Pi.single_eq_of_ne (Ne.symm h)]
      · simp

/-- Finitely many constants suffice for differentiating the equations. -/
lemma chain_of_kills_constants {S : Type} [Finite S] (p : S → MvPolynomial I ℂ) :
    ∃ t : Set ℂ, t.Finite ∧ ∀ δ : Derivation ℚ ℂ ℂ, (∀ z ∈ t, δ z = 0) →
      ∀ j x, δ (eval x (p j)) = ∑ i, δ (x i) * eval x (pderiv i (p j)) := by
  choose t tf ht using fun j => chain_of_kills_constants' (p j)
  exact ⟨⋃ i, t i, Set.finite_iUnion tf, fun δ h j =>
    ht j δ (fun _ m => h _ (Set.mem_iUnion.mpr ⟨j, m⟩))⟩

end SAV.Polar
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.AG.CI.Macaulay ====
section
/-!
# Macaulay-type homogeneous bound

Here the crude linear-in-degree estimate suffices (we use the maximum of
the degrees rather than the individual ones). There is no dependence on
the number of generators. This will give spanning and interpolation
statements in high degree without needing to compute cohomology.

We give an elementary proof via diagonal determinants. Let homogeneous
generators in `k[Y]` of degrees at most `D` cut out at most the origin. They
generate `Yᵢ^(n+1)` for some large `n`, with homogeneous coefficients of
degrees at least `n+1-D`. Extend coefficients to the quotient ring by
the ideal and denote the universal point there by `x`. Each of the
generators is a combination of `(Yⱼ - xⱼ)`. Thus the column of the
`Yᵢ^(n+1)` is the product of a matrix (entries vanishing to order at
least `n+1-D`) with this difference column. In high degrees evaluation
at `x` vanishes by extracting coefficients against the determinant
(`eval_eq_zero`).
-/

section
noncomputable section

namespace SAV.CI

open MvPolynomial

variable {σ ι R k : Type*} [CommRing R] [Field k]


/-- Use homogeneous generators of an ideal in a fixed degree. -/

lemma hom_induction {f : ι → MvPolynomial σ R} {d : ι → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) {m : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous m) (hm : p ∈ Ideal.span (Set.range f))
    {P : MvPolynomial σ R → Prop}
    (h0 : P 0) (hadd : ∀ p q, P p → P q → P (p + q))
    (hterm : ∀ i n q, n + d i = m → q.IsHomogeneous n → P (q * f i)) : P p := by
  suffices aux : ∀ q, P (homogeneousComponent m (q * p)) by
    simpa [homogeneousComponent_eq_self hp] using aux 1
  clear hp
  change p ∈ Submodule.span _ _ at hm
  induction hm using Submodule.span_induction with
  | mem p h =>
    obtain ⟨i, rfl⟩ := h
    intro q
    induction q using MvPolynomial.induction_on' with
    | add q r a b =>
      rw [add_mul, map_add]
      exact hadd _ _ a b
    | monomial s r =>
      have h := isHomogeneous_monomial r (show s.degree = _ from rfl)
      rw [homogeneousComponent_of_mem (h.mul (hf i))]
      split
      · exact hterm i _ _ (Eq.symm ‹_›) h
      · exact h0
  | zero => intro q; simpa using h0
  | add _ _ _ _ a b =>
    intro q
    rw [mul_add, map_add]
    exact hadd _ _ (a q) (b q)
  | smul r x _ hx =>
    intro q
    rw [smul_eq_mul, ← mul_assoc]
    exact hx _

variable [Fintype σ]

omit [Fintype σ] in
lemma mem_order {p : MvPolynomial σ R} {m n : ℕ}
    (hp : p.IsHomogeneous m) (h : n ≤ m) : p ∈ idealOfVars σ R ^ n := by
  rw [mem_pow_idealOfVars_iff']
  exact fun _ hs => hp.coeff_eq_zero (hs.trans_le h).ne

lemma eval_zero_decomp {x : σ → R} {p : MvPolynomial σ R} (h : eval x p = 0) :
    ∃ v : σ → MvPolynomial σ R, v ⬝ᵥ (X - C ∘ x) = p := by
  let I : Ideal (MvPolynomial σ R) := Ideal.span (Set.range (X - C ∘ x))
  suffices hp : p ∈ I from (Submodule.mem_span_range_iff_exists_fun _).mp hp
  let q := Ideal.Quotient.mk I
  have he : q = q.comp (C.comp (eval x)) := by
    ext
    · simp
    · rw [RingHom.comp_apply, RingHom.comp_apply, eval_X, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_,rfl⟩)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p = 0
  rw [he, RingHom.comp_apply, RingHom.comp_apply, h, map_zero, map_zero]

private lemma row {A : Type*} [CommRing A]
    {f : ι → MvPolynomial σ R} {d : ι → ℕ} {D : ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, d i ≤ D)
    (g : R →+* A) (x : σ → A) (hx : ∀ i, eval x (map g (f i)) = 0)
    {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n)
    (hm : p ∈ Ideal.span (Set.range f)) :
    ∃ v : σ → MvPolynomial σ A, v ⬝ᵥ (X - C ∘ x) = map g p ∧
      ∀ i, v i ∈ idealOfVars σ A ^ (n - D) := by
  refine hom_induction (P := fun p => ∃ v : σ → MvPolynomial σ A, v ⬝ᵥ (X - C ∘ x) = map g p ∧ ∀ i, v i ∈ idealOfVars σ A ^ (n - D)) hf hp hm ⟨0, by simp, fun _ => by simp⟩ ?_ ?_
  · rintro _ _ ⟨v, hv, h⟩ ⟨w, hw, h'⟩
    refine ⟨v+w, by rw [add_dotProduct, hv, hw, map_add], fun i => ?_⟩
    exact add_mem (h i) (h' i)
  · intro j m q he hq
    obtain ⟨v, hv⟩ := eval_zero_decomp (hx j)
    refine ⟨map g q • v, by rw [smul_dotProduct, hv, smul_eq_mul, map_mul], fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (mem_order (hq.map _) (by have := hd j; omega))

/-- Homogeneous ideal generation above a linear bound. -/
lemma macaulay_mem_of_pow {f : ι → MvPolynomial σ R} {d : ι → ℕ} {D n m : ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, d i ≤ D)
    (hz : ∀ i : σ, X i ^ (n + 1) ∈ Ideal.span (Set.range f))
    (hm : Fintype.card σ * (D - 1) < m)
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous m) :
    p ∈ Ideal.span (Set.range f) := by
  classical
  let q := Ideal.Quotient.mk (Ideal.span (Set.range f))
  let g := q.comp C
  let x := q ∘ X
  have he (u) : eval x (map g u) = q u := by
    induction u using MvPolynomial.induction_on with
    | C r => simp [g]
    | add _ _ a b => rw [map_add, eval_add, a, b, map_add]
    | mul_X _ i a => rw [map_mul, map_X, eval_mul, a, eval_X, map_mul]; rfl
  have hx (j) : eval x (map g (f j)) = 0 := by
    rw [he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_,rfl⟩)
  choose M hM hdeg using fun i => row hf hd g x hx (isHomogeneous_X_pow _ _) (hz i)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p = 0
  rw [← he]
  refine eval_eq_zero (n := n) (M := Matrix.of M) (fun i => ?_) hdeg ?_
    (mem_order (hp.map _) le_rfl)
  · have hi := hM i
    rw [map_pow, map_X] at hi
    exact hi
  · have h : n ≤ D - 1 + (n + 1 - D) := by omega
    have hh := Nat.mul_le_mul_left (Fintype.card σ) h
    rw [mul_add, mul_comm _ (_ + 1 - _)] at hh
    omega

variable [IsAlgClosed k]

lemma macaulay_mem {f : ι → MvPolynomial σ k} {d : ι → ℕ} {D m : ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, d i ≤ D)
    (hz : ∀ x, (∀ i, eval x (f i) = 0) → x = 0)
    (hm : Fintype.card σ * (D - 1) < m)
    {p : MvPolynomial σ k} (hp : p.IsHomogeneous m) :
    p ∈ Ideal.span (Set.range f) := by
  have hv (i : σ) : ∃ n : ℕ, X i ^ n ∈ Ideal.span (Set.range f) := by
    rw [← Ideal.mem_radical_iff, ← vanishingIdeal_zeroLocus_eq_radical (K := k),
      mem_vanishingIdeal_iff]
    intro x hx
    rw [aeval_X]
    have he : x = 0 := hz x fun j => by
      rw [← aeval_eq_eval]
      exact mem_zeroLocus_iff.mp hx _ (Ideal.subset_span ⟨_,rfl⟩)
    simp [he]
  choose r hr using hv
  refine macaulay_mem_of_pow (n := Finset.univ.sup r) hf hd (fun i => ?_) hm hp
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le
    ((Finset.le_sup (f := r) (Finset.mem_univ i)).trans (Nat.le_add_right _ 1))
  rw [ha, pow_add]
  exact Ideal.mul_mem_right _ _ (hr i)

/-- Linear degree bound for empty projective zero locus, in linear span form. -/
lemma macaulay {f : ι → MvPolynomial σ k} {d : ι → ℕ} {D m : ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, d i ≤ D)
    (hz : ∀ x, (∀ i, eval x (f i) = 0) → x = 0)
    (hm : Fintype.card σ * D < m) :
    homogeneousSubmodule σ k m ≤ Submodule.span k
      {p | ∃ (i : ι) (q : MvPolynomial σ k), q.IsHomogeneous (m - d i) ∧ q * f i = p} := by
  intro p hp
  have hb : Fintype.card σ * (D - 1) < m :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hm
  refine hom_induction hf hp (macaulay_mem hf hd hz hb hp)
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) ?_
  intro i n q hn hq
  exact Submodule.subset_span ⟨i, q, (by rwa [← hn, Nat.add_sub_cancel]), rfl⟩

end SAV.CI
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.PV.Coord ====
section
/-! # Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Normalized coordinates -/

section
noncomputable section


private theorem pv_mv_eval_smul
    {ι R : Type*} [CommSemiring R] {P : MvPolynomial ι R} {d : ℕ} (h : P.IsHomogeneous d)
    (c : R) (u : ι → R) :
    P.eval (c • u) = c ^ d * P.eval u := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvd : Finsupp.degree v = d := by rw [Finsupp.degree_eq_weight_one]; exact h (MvPolynomial.mem_support_iff.mp hv)
  change (∑ i ∈ v.support, v i) = d at hvd
  simp_rw [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hvd, mul_left_comm]

namespace SAV.PV

section

variable {ι : Type} [LinearOrder ι] {u v : ι → ℂ}

theorem Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Normalized.ne_zero (h : Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Normalized u) : u ≠ 0 := by
  rintro rfl
  obtain ⟨i, hi, -⟩ := h
  exact zero_ne_one hi

theorem Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Normalized.unique {i j : ι}
    (h : u i = 1 ∧ ∀ k < i, u k = 0)
    (k : u j = 1 ∧ ∀ k < j, u k = 0) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'

  · exact (one_ne_zero (h.1.symm.trans (k.2 _ h'))).elim
  · exact h'
  · exact (one_ne_zero (k.1.symm.trans (h.2 _ h'))).elim

theorem Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Normalized.ext (h : Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Normalized u) (k : Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Normalized v)
    (e : ∀ i j, u i * v j = u j * v i) : u = v := by
  obtain ⟨i, hi, i0⟩ := h
  obtain ⟨j, hj, j0⟩ := k
  have q : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · simpa [hi, hj, j0 _ h] using e i j
    · exact h
    · simpa [hi, hj, i0 _ h] using e i j
  subst j
  funext l
  simpa [hi, hj] using e l i

end

variable (X : PV)

theorem coord_lead (x : X) : X.coord x (X.lead x) = 1 :=
  (X.normalized x).choose_spec.1

theorem coord_before (x : X) {i : X.ι} (h : i < X.lead x) : X.coord x i = 0 :=
  (X.normalized x).choose_spec.2 i h

theorem ext {x y : X}
    (e : ∀ i j, X.coord x i * X.coord y j = X.coord x j * X.coord y i) : x = y :=
  X.coord_injective (Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Normalized.ext (X.normalized x) (X.normalized y) e)
end SAV.PV
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Polar.Size ====
section
/-!
# A crude dimension bound for forms
-/

namespace SAV.PV

open Module MvPolynomial

/-- The box bound in the ambient number of coordinates. -/
lemma finrank_forms_le (X : PV) (d : ℕ) :
    finrank ℂ (X.forms d) ≤ (d + 1) ^ Fintype.card X.ι := by
  haveI : Infinite ℂ := Infinite.of_injective _ CharZero.cast_injective
  obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq ℂ (d + 1)
  let W := MvPolynomial.homogeneousSubmodule X.ι ℂ d
  let f : W →ₗ[ℂ] (X.ι → t) → ℂ := LinearMap.pi fun x =>
    (MvPolynomial.aeval (fun i => (x i).val)).toLinearMap.comp W.subtype
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun p hp => Subtype.ext ?_
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset p.val (fun _ => t)
    · intro i
      rw [ht, Nat.lt_succ_iff]
      exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans (MvPolynomial.IsHomogeneous.totalDegree_le p.property)
    · intro x hx
      rw [← MvPolynomial.aeval_eq_eval]
      exact congrFun hp (fun i => ⟨x i, hx i⟩)
  haveI : Module.Finite ℂ W := Module.Finite.of_injective f hf
  refine (Submodule.finrank_map_le _ W).trans ?_
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans (by simp [ht])

end SAV.PV
end

end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
