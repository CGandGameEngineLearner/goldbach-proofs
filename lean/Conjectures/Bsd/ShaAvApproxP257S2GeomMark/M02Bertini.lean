import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M01Bertini

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

-- ==== SOURCE: OAI.NumberTheory.ShaAV.Polar.Span ====
section
/-!
# A polynomial certificate for spanning

In a finite-dimensional space of functions, consider columns depending
polynomially on parameters. That they span at one parameter implies
that they span outside a hypersurface of degree at most the column degree
times the dimension. Only pointwise polynomiality is required.
-/

namespace SAV.Polar

open MvPolynomial Module

variable {K α : Type*} [Field K] {d D : ℕ}

/-- Polynomial function with degree bound. -/
def Poly (d : ℕ) (f : (α → K) → K) : Prop :=
  ∃ p : MvPolynomial α K, p.totalDegree ≤ d ∧ ∀ a, eval a p = f a

namespace Poly

section

variable {f : (α → K) → K}

lemma mono (h : Poly d f) (e : d ≤ D) : Poly D f := by
  obtain ⟨p, hp, he⟩ := h
  exact ⟨p, hp.trans e, he⟩

lemma const (c : K) : Poly d (fun _ : α → K => c) :=
  ⟨C c, by simp, by simp⟩

lemma const_mul (h : Poly d f) (c : K) : Poly d (fun a => c * f a) := by
  obtain ⟨p, hp, he⟩ := h
  refine ⟨C c * p, (totalDegree_mul ..).trans ?_, by simp [he]⟩
  simpa using hp

lemma affine {ι : Type*} [Fintype ι] (base : K) (u : ι → K) (g : ι → α) :
    Poly 1 (fun a => base + ∑ i, a (g i) * u i) := by
  refine ⟨C base + ∑ i, X (g i) * C (u i), ?_, by simp⟩
  refine (totalDegree_add ..).trans (max_le (by simp) ?_)
  exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul ..).trans (by simp)

lemma det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : (α → K) → Matrix ι ι K)
    (h : ∀ i j, Poly d (fun a => M a i j)) :
    Poly (Fintype.card ι * d) (fun a => (M a).det) := by
  choose p hp he using h
  refine ⟨(Matrix.of p).det, ?_, fun a => ?_⟩
  · rw [Matrix.det_apply]
    refine totalDegree_finsetSum_le fun σ _ => ?_
    refine (totalDegree_smul_le (σ.sign : ℤ) _).trans ((totalDegree_finsetProd ..).trans ?_)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp (σ i) i)
  · rw [RingHom.map_det]
    congr 1
    ext i j
    exact he i j a

end

end Poly

/-- Persistence of spanning, witnessed by a polynomial of controlled degree. -/
theorem span_certificate {ι σ : Type*} (W : Submodule K (σ → K)) [Module.Finite K W]
    (u : (α → K) → ι → σ → K) (hu : ∀ a i, u a i ∈ W)
    (hu' : ∀ i x, Poly d (fun a => u a i x)) (a₀ : α → K)
    (ha₀ : W ≤ Submodule.span K (Set.range (u a₀))) :
    ∃ p : MvPolynomial α K, eval a₀ p ≠ 0 ∧ p.totalDegree ≤ finrank K W * d ∧
      ∀ a, eval a p ≠ 0 → W ≤ Submodule.span K (Set.range (u a)) := by
  have hle (a) : Submodule.span K (Set.range (u a)) ≤ W :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr (hu a))
  obtain ⟨c, hc⟩ := select_independent ((hle a₀).antisymm ha₀) (Fintype.card_fin _).symm
  obtain ⟨x, hx⟩ := (eval_minor_test _).mp hc
  let M (a) := Matrix.of fun i j => u a (c j) (x i)
  obtain ⟨p, hp, he⟩ := Poly.det M (fun i j => hu' (c j) (x i))
  refine ⟨p, by rw [he]; exact hx, by rwa [Fintype.card_fin] at hp, fun a ha => ?_⟩
  rw [he] at ha
  have hli := (eval_minor_test (u a ∘ c)).mpr ⟨x, ha⟩
  let R := Submodule.span K (Set.range (u a ∘ c))
  have hr : R ≤ Submodule.span K (Set.range (u a)) :=
    Submodule.span_mono (Set.range_comp_subset_range _ _)
  have hd : finrank K R = finrank K W := (finrank_span_eq_card hli).trans (Fintype.card_fin _)
  exact (Submodule.eq_of_le_of_finrank_le (hr.trans (hle a)) hd.ge).ge.trans hr

end SAV.Polar
end


-- ==== SOURCE: OAI.NumberTheory.ShaFiniteness.Green.Galois ====
section
/-!
# Field theory in ℂ

Extension over a possibly uncountable subfield. For extension over a
countable subfield into Cp see OAI.NumberTheory.RankCircuits.EC.Extend.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Cardinal IntermediateField

-- Adapted from OAI.NumberTheory.RankCircuits.EC.extend_pair_inj; compare relative
-- transcendence degrees instead of absolute cardinalities.
private lemma extendCore {F R L M : Type}
    [Field F] [CommRing R] [Algebra F R] [Nontrivial R]
    [Field L] [IsAlgClosed L] [Algebra F L]
    [Field M] [IsAlgClosed M] [Algebra F M]
    (h : Algebra.trdeg F R < ℵ₀) (h' : Algebra.trdeg F L = Algebra.trdeg F M)
    (i : R →ₐ[F] L) (j : R →ₐ[F] M) (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  let := i.toRingHom.toAlgebra
  let := j.toRingHom.toAlgebra
  let := (faithfulSMul_iff_algebraMap_injective R L).mpr hi
  let := (faithfulSMul_iff_algebraMap_injective R M).mpr hj
  have : IsScalarTower F R L := .of_algebraMap_eq fun x => (i.commutes x).symm
  have : IsScalarTower F R M := .of_algebraMap_eq fun x => (j.commutes x).symm
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.mp (Cardinal.eq_of_add_eq_add_left
    (by rw [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg, trdeg_add_eq, trdeg_add_eq, h']) h)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap R _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

variable {K : Amb}

/-- Conjugacy, over an arbitrary base. -/
lemma extendAlg {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (i j : L →ₐ[K] ℂ) :
    ∃ g : AutC, Fixes g K ∧ ∀ x, g (i x) = j x := by
  obtain ⟨g,hg⟩ := extendCore (by rw [trdeg_eq_zero]; exact aleph0_pos) rfl i j i.injective j.injective
  refine ⟨g, fun z hz => ?_, hg⟩
  simpa using hg (algebraMap K _ ⟨z,hz⟩)

-- Also useful to detect algebraicity by orbit finiteness.
open Polynomial in
lemma extendTrans {z z' : ℂ} (hz : Transcendental K z) (hz' : Transcendental K z') :
    ∃ g : AutC, Fixes g K ∧ g z = z' := by
  obtain ⟨g,hg⟩ := extendCore (by simp) rfl (aeval z) (aeval z')
    (transcendental_iff_injective.mp hz) (transcendental_iff_injective.mp hz')
  refine ⟨g, fun w hw => ?_, by simpa using hg X⟩
  simpa using hg (C ⟨w,hw⟩)

lemma isAlgebraic_of_finite_orbit {z : ℂ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : AutC, Fixes g K → g z ∈ s) : IsAlgebraic K z := by
  by_contra hz
  apply Set.infinite_range_of_injective (f := fun n : ℕ => z+n) (by intro m n; simp)
  refine hs.subset ?_
  rintro _ ⟨n,rfl⟩
  change z+n ∈ s
  have hn : IsAlgebraic K (n:ℂ) := mem_algebraicClosure_iff.mp ((algebraicClosure K ℂ).natCast_mem n)
  obtain ⟨g,hg,e⟩ := extendTrans hz (z' := z+n) fun he =>
    hz (by simpa using he.sub hn)
  exact e ▸ h _ hg

lemma mem_iff_fixed {z : ℂ} :
    z ∈ K ↔ ∀ g : AutC, Fixes g K → g z = z := by
  refine ⟨fun hz _ hg => hg _ hz, fun h => ?_⟩
  let := adjoin.finiteDimensional (isAlgebraic_of_finite_orbit (Set.finite_singleton z) h).isIntegral
  have e : K⟮z⟯ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff, ← AlgHom.card _ _ ℂ, Fintype.card_eq_one_iff]
    refine ⟨K⟮z⟯.val, fun j => adjoin_algHom_ext _ ?_⟩
    rintro u (rfl : u = z)
    obtain ⟨g,hg,hj⟩ := extendAlg K⟮u⟯.val j
    exact (hj _).symm.trans (h g hg)
  obtain ⟨x,rfl⟩ := (e ▸ mem_adjoin_simple_self _ _ : z ∈ (⊥ : IntermediateField K ℂ))
  exact x.property

/-- Invariants; no closure assumption needed. -/
def invariants (s : Set AutC) : Amb where
  carrier := {x | ∀ g ∈ s, g x = x}
  zero_mem' := fun _ _ => map_zero _
  one_mem' := fun _ _ => map_one _; add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  mul_mem' hx hy g hg := by rw [map_mul, hx g hg, hy g hg]
  inv_mem' _ hx g hg := by rw [map_inv₀, hx g hg]
  algebraMap_mem' x g _ := by simp

lemma mem_invariants {s : Set AutC} {x} :
    x ∈ invariants s ↔ ∀ g ∈ s, g x = x := Iff.rfl

variable {L : Amb} {g h : AutC}

lemma fixes_iff_le : Fixes g K ↔ K ≤ invariants {g} := by
  simp [Fixes, Conjectures.Bsd.ShaAvCoarseV1.Fixes, SetLike.le_def, mem_invariants]

lemma fixes_bot (g : AutC) : Fixes g ⊥ := fixes_iff_le.mpr bot_le

lemma fixes_sup : Fixes g (K ⊔ L) ↔ Fixes g K ∧ Fixes g L := by
  simp [fixes_iff_le]

lemma fixes_adjoin {s : Set ℂ} :
    Fixes g (adjoin ℚ s) ↔ ∀ x ∈ s, g x = x := by
  simp [fixes_iff_le, adjoin_le_iff, Set.subset_def, mem_invariants]

lemma Fixes.mono (hg : Fixes g L) (e : K ≤ L) : Fixes g K :=
  fun x hx => hg x (e hx)

lemma Fixes.sup (hg : Fixes g K) (hg' : Fixes g L) : Fixes g (K ⊔ L) :=
  fixes_sup.mpr ⟨hg,hg'⟩

lemma Fixes.one (K : Amb) : Fixes 1 K := fun _ _ => rfl

lemma Fixes.mul (hg : Fixes g K) (hh : Fixes h K) : Fixes (g*h) K :=
  fun x hx => (congrArg g (hh x hx)).trans (hg x hx)

lemma Fixes.inv (hg : Fixes g K) : Fixes g⁻¹ K :=
  fun x hx => g.injective ((g.apply_symm_apply x).trans (hg x hx).symm)

lemma map_mem_alg (g : AutC) {x} : g x ∈ alg ↔ x ∈ alg :=
  map_mem_algebraicClosure_iff g.toRingHom.toRatAlgHom

lemma exists_rat_of_fixed {z : ℂ} (h : ∀ g : AutC, g z = z) :
    ∃ q : ℚ, ↑q = z :=
  mem_iff_fixed (K := ⊥) |>.mpr fun g _ => h g

end OAI.NumberTheory.ShaFiniteness
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.PV.Forms ====
section
/-! # Forms on a projective algebraic set -/

section
noncomputable section


namespace SAV.PV

open MvPolynomial hiding X

variable (X : PV) {d e : ℕ} {f g : X → ℂ}

/-- Coordinates on the i-th affine open. -/
def aff (x : X) (i j : X.ι) : ℂ := X.coord x j / X.coord x i

theorem exists_smul_normalized {ι : Type} [Fintype ι] [LinearOrder ι]
    {u : ι → ℂ} (hne : u ≠ 0) :
    ∃ (v : ι → ℂ) (c : ℂ), Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Normalized v ∧ u = c • v := by
  classical
  let s := Finset.univ.filter (fun i => u i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    exact hne (funext fun i => not_not.mp fun hi => h ⟨i, by simpa [s] using hi⟩)
  let i := s.min' hs
  have hi : u i ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  refine ⟨(u i)⁻¹ • u, u i, ⟨i, inv_mul_cancel₀ hi, fun j hj => ?_⟩, ?_⟩
  · have h : u j = 0 := not_not.mp fun hj' => hj.not_ge (s.min'_le _ (by simp [s, hj']))
    simp [h]
  · exact (smul_inv_smul₀ hi _).symm

theorem cut_smul {u : X.ι → ℂ} (hne : u ≠ 0)
    (h : ∀ (d : ℕ) (P : MvPolynomial X.ι ℂ), P.IsHomogeneous d →
      (∀ x, P.eval (X.coord x) = 0) → P.eval u = 0) :

    ∃ (x : X) (c : ℂ), u = c • X.coord x := by
  obtain ⟨v,c,hv,rfl⟩ := exists_smul_normalized hne
  have hc : c ≠ 0 := by rintro rfl; exact hne (zero_smul ..)
  obtain ⟨x,rfl⟩ := X.cut hv fun d P hP hvan => by
    have he := h d P hP hvan
    rw [hP.eval_smul] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hc)
  exact ⟨x,c,rfl⟩

theorem ev_apply (p : MvPolynomial X.ι ℂ) (x : X) :
    X.ev p x = p.eval (X.coord x) := by
  rw [Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.ev, AlgHom.pi_apply, aeval_eq_eval]

theorem ev_X (i : X.ι) : X.ev (MvPolynomial.X i) = X.var i :=
  funext fun x => by rw [ev_apply, eval_X]

theorem mem_forms :
    f ∈ X.forms d ↔ ∃ p : MvPolynomial X.ι ℂ, p.IsHomogeneous d ∧ X.ev p = f :=
  Submodule.mem_map

theorem ev_mem {p : MvPolynomial X.ι ℂ} (hp : p.IsHomogeneous d) :
    X.ev p ∈ X.forms d :=
  X.mem_forms.mpr ⟨p,hp,rfl⟩

theorem var_mem (i : X.ι) : X.var i ∈ X.forms 1 :=
  X.mem_forms.mpr ⟨_, isHomogeneous_X ℂ i, X.ev_X i⟩

theorem forms_zero : X.forms 0 = 1 := by
  rw [Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.forms, homogeneousSubmodule_zero, Submodule.map_one]

theorem forms_one : X.forms 1 = Submodule.span ℂ (Set.range X.var) := by
  rw [Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.forms, homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
    ← Set.range_comp]
  exact congrArg (fun v : X.ι → X → ℂ => Submodule.span ℂ (Set.range v)) (funext X.ev_X)

theorem const_mem (c : ℂ) : (fun _ => c) ∈ X.forms 0 := by
  rw [forms_zero]
  exact Submodule.mem_one.mpr ⟨c,rfl⟩

theorem one_mem : 1 ∈ X.forms 0 := X.const_mem 1

theorem forms_pow (n : ℕ) : X.forms 1 ^ n = X.forms n := by
  rw [Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.forms, ← Submodule.map_pow, homogeneousSubmodule_one_pow]
  rfl

theorem forms_mul (d e : ℕ) : X.forms d * X.forms e = X.forms (d + e) := by
  rw [← X.forms_pow d, ← X.forms_pow e, ← pow_add, X.forms_pow]

theorem mul_mem (hf : f ∈ X.forms d) (hg : g ∈ X.forms e) :
    f * g ∈ X.forms (d + e) := by
  rw [← X.forms_mul]
  exact Submodule.mul_mem_mul hf hg

theorem pow_mem (hf : f ∈ X.forms d) (n : ℕ) : f ^ n ∈ X.forms (d * n) := by
  rw [← X.forms_pow, pow_mul, X.forms_pow]
  exact Submodule.pow_mem_pow _ hf n

instance (d : ℕ) : Module.Finite ℂ (X.forms d) :=
  Module.Finite.iff_fg.mpr ((homogeneousSubmodule_fg ..).map _)
end SAV.PV
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.PV.Homogeneous ====
section
/-!
# Homogeneity of the vanishing ideal
-/

section
noncomputable section
namespace SAV.PV
open MvPolynomial hiding X

variable {X : PV} {P : MvPolynomial X.ι ℂ}

theorem mem_I_cone :
    P ∈ X.I ↔ ∀ (x : X) (c : ℂ), P.eval (c • X.coord x) = 0 := by
  simp [Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.I, RingHom.mem_ker]

theorem ev_eq_zero_of_mem_I (h : P ∈ X.I) : X.ev P = 0 := by
  funext x
  change aeval _ P = 0
  rw [aeval_eq_eval]
  simpa using mem_I_cone.mp h x 1

theorem mem_I_homogeneous {d : ℕ} (hp : P.IsHomogeneous d) :
    P ∈ X.I ↔ X.ev P = 0 := by
  refine ⟨ev_eq_zero_of_mem_I, fun h => mem_I_cone.mpr fun x c => ?_⟩
  rw [hp.eval_smul, ← aeval_eq_eval]
  exact mul_eq_zero_of_right _ (congrFun h x)

theorem homogeneousComponent_mem_I (h : P ∈ X.I) (d : ℕ) :
    homogeneousComponent d P ∈ X.I := by
  by_cases hd : P.totalDegree < d
  · rw [homogeneousComponent_eq_zero _ _ hd]
    exact Ideal.zero_mem _
  rw [mem_I_homogeneous (homogeneousComponent_isHomogeneous d P)]
  funext x
  change aeval (X.coord x) _ = 0
  rw [aeval_eq_eval]
  have H : ∑ i ∈ Finset.range (P.totalDegree+1), Polynomial.monomial i
      ((homogeneousComponent i P).eval (X.coord x)) = 0 := by
    have : Infinite ℂ := Infinite.of_injective _ Nat.cast_injective
    apply Polynomial.funext
    intro c
    have e := mem_I_cone.mp h x c
    rw [← sum_homogeneousComponent P, map_sum] at e
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← e]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Polynomial.eval_monomial,
        (homogeneousComponent_isHomogeneous i P).eval_smul, mul_comm]
  have hd' : d < P.totalDegree+1 := by omega
  have h0 : (∑ i ∈ Finset.range (P.totalDegree+1), Polynomial.monomial i
      ((homogeneousComponent i P).eval (X.coord x))).coeff d = 0 := by rw [H, Polynomial.coeff_zero]
  rw [Polynomial.finsetSum_coeff] at h0
  simp [Polynomial.coeff_monomial, Finsupp.single_apply, hd'] at h0
  exact h0

end SAV.PV
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Polar.Family ====
section
/-!
# Transversality at the generic parameter

For an affine family of sections given independently in each slot by a
basepoint-free linear system, differentiate the section equations using
the arbitrary motions of the parameters. This produces tangent vectors on
which the section differentials evaluate to arbitrary values.
-/

namespace SAV.Polar

noncomputable section

open MvPolynomial Module

section

/-- Finite tangent tests. -/
structure Equations (X : PV) where
  ι : Type
  [finite : Finite ι]
  f : ι → MvPolynomial X.ι ℂ
  degree : ι → ℕ
  hom : ∀ i, (f i).IsHomogeneous (degree i)
  van : ∀ i x, eval (X.coord x) (f i) = 0
  test : ∀ x j v, v ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X x j ↔
    v j = 0 ∧ ∀ i, dPol (f i) (X.coord x) v = 0



/-- A basepoint-free system plus fixed sections. -/
structure Family (X : PV) (S T : Type) (d : ℕ) where
  u : T → MvPolynomial X.ι ℂ
  f : S → MvPolynomial X.ι ℂ
  hu : ∀ i, (u i).IsHomogeneous d
  hf : ∀ j, (f j).IsHomogeneous d
  free : ∀ x, ∃ i, eval (X.coord x) (u i) ≠ 0

end

namespace Family

variable {X : PV} {S T : Type} {d : ℕ} (F : Family X S T d) [Fintype T]

section

/-- The sections at parameter `a`. -/
def P (a : S × T → ℂ) (j : S) : MvPolynomial X.ι ℂ :=
  F.f j + ∑ i, a (j, i) • F.u i

lemma hom (a : S × T → ℂ) (j : S) : (F.P a j).IsHomogeneous d := by
  let W := homogeneousSubmodule X.ι ℂ d
  exact W.add_mem (F.hf j) (W.sum_mem fun i _ => W.smul_mem _ (F.hu i))

lemma eval_P (a : S × T → ℂ) (j : S) (x) :
    eval x (F.P a j) = eval x (F.f j) + ∑ i, a (j, i) * eval x (F.u i) := by
  simp [P, smul_eq_C_mul]

lemma pderiv_P (a : S × T → ℂ) (j : S) (x) (k) :
    eval x (pderiv k (F.P a j)) =
      eval x (pderiv k (F.f j)) + ∑ i, a (j, i) * eval x (pderiv k (F.u i)) := by
  simp [P, smul_eq_C_mul]

def GoodAt (a : S × T → ℂ) (x : X) : Prop :=
  (∀ j, eval (X.coord x) (F.P a j) = 0) →
    ∃ i, X.coord x i ≠ 0 ∧
      ∀ v ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X x i,
        (∀ j, dPol (F.P a j) (X.coord x) v = 0) → v = 0

/-- Differential is injective in some affine chart at every zero. -/
def Good (a : S × T → ℂ) : Prop := ∀ x, F.GoodAt a x

end

lemma dPol_P (a : S × T → ℂ) (j : S) (x v) :
    dPol (F.P a j) x v =
      dPol (F.f j) x v + ∑ i, a (j, i) * dPol (F.u i) x v := by
  simp only [dPol_apply, pderiv_P, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_left_comm ..

/-- There is a good parameter when the number of slots equals the tangent dimension. -/
theorem exists_good [Fintype S] (E : Equations X)
    (hd : ∀ x, finrank ℂ (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X x (X.lead x)) = Fintype.card S) :
    ∃ a, F.Good a := by
  classical
  haveI : Finite E.ι := E.finite
  obtain ⟨t, ht, hchain⟩ := chain_of_kills_constants (Sum.elim E.f (Sum.elim F.f F.u))
  obtain ⟨a, ha⟩ := exists_parameters (S × T) ht.countable
  refine ⟨a, fun x hx => ⟨X.lead x, by rw [SAV.PV.coord_lead]; exact one_ne_zero, ?_⟩⟩
  let z := X.coord x
  let W := Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X x (X.lead x)
  let L : W →ₗ[ℂ] (S → ℂ) :=
    LinearMap.pi fun j => (dPol (F.P a j) z).comp W.subtype
  suffices h : Function.Surjective L by
    have he : finrank ℂ W = finrank ℂ (S → ℂ) := by simpa using hd x
    have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr h
    exact fun v hv hv' => congrArg Subtype.val
      (hi (a₁ := ⟨v, hv⟩) (a₂ := 0) (by rw [map_zero]; exact funext hv'))
  intro y
  obtain ⟨i, hi⟩ := F.free x
  let b (k : S × T) := if k.2 = i then - y k.1 / eval z (F.u i) else 0
  obtain ⟨δ, hδ, hδa⟩ := ha b
  let v (k) := δ (z k)
  have hv : v ∈ W := by
    refine (E.test ..).mpr ⟨by simp [v, z, SAV.PV.coord_lead], fun e => ?_⟩
    calc
      _ = δ (eval (X.coord x) (E.f e)) := (hchain δ hδ (.inl e) z).symm
      _ = 0 := by rw [E.van, map_zero]
  refine ⟨⟨v, hv⟩, funext fun j => ?_⟩
  change dPol (F.P a j) z v = _
  have hz : δ (eval z (F.P a j)) = 0 := (congrArg δ (hx j)).trans (map_zero δ)
  have hf : δ (eval z (F.f j)) = dPol (F.f j) z v :=
    hchain δ hδ (.inr (.inl j)) z
  have hu (l) : δ (eval z (F.u l)) = dPol (F.u l) z v :=
    hchain δ hδ (.inr (.inr l)) z
  simp only [eval_P, map_add, hf, map_sum, δ.leibniz, hu, hδa, smul_eq_mul,
    Finset.sum_add_distrib, ← add_assoc, ← dPol_P] at hz
  have : ∑ l, eval z (F.u l) * b (j, l) = - y j := by
    simp [b, z, mul_div_cancel₀ _ hi]
  exact sub_eq_zero.mp (by rwa [this, ← sub_eq_add_neg] at hz)

end Family
end
end SAV.Polar
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Smooth.DPol ====
section
/-!
# Differential identities and finite tangent tests
-/

section
noncomputable section


namespace SAV

section
open MvPolynomial
variable {σ : Type*} [Fintype σ] (f g : MvPolynomial σ ℂ) (z v : σ → ℂ)

lemma dPol_zero : dPol 0 z v = 0 := by
  simp [dPol_apply]

lemma dPol_C (c : ℂ) : dPol (C c) z v = 0 := by
  simp [dPol_apply]

lemma dPol_X (i : σ) : dPol (X i) z v = v i := by
  classical
  simp [dPol_apply, pderiv_X, Pi.single_apply, apply_ite (eval z)]

lemma dPol_add : dPol (f + g) z v = dPol f z v + dPol g z v := by
  simp [dPol_apply, mul_add, Finset.sum_add_distrib]

lemma dPol_sub : dPol (f - g) z v = dPol f z v - dPol g z v := by
  simp [dPol_apply, mul_sub, Finset.sum_sub_distrib]

lemma dPol_mul : dPol (f * g) z v = f.eval z * dPol g z v + g.eval z * dPol f z v := by
  simp only [dPol_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add]
  ac_rfl

lemma dPol_smul_point {f : MvPolynomial σ ℂ} {d : ℕ} (hf : f.IsHomogeneous d) (c : ℂ) :
    dPol f (c • z) v = c ^ (d-1) * dPol f z v := by
  rw [dPol_apply, dPol_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf.pderiv.eval_smul, mul_left_comm]

lemma dPol_vanish_of_mem_span {s : Set (MvPolynomial σ ℂ)}
    (hs : ∀ p ∈ s, p.eval z = 0 ∧ dPol p z v = 0) (hf : f ∈ Ideal.span s) :
    f.eval z = 0 ∧ dPol f z v = 0 := by
  induction hf using Submodule.span_induction with
  | mem p hp => exact hs p hp
  | zero => simp [dPol_zero]
  | add _ _ _ _ hp hq => simp [hp, hq, dPol_add]
  | smul a p _ hp => simp [smul_eq_mul, hp, dPol_mul]

end

namespace PV

/-- A generating set of homogeneous equations suffices to test tangent vectors. -/
lemma mem_tangent_of_generators (X : PV) {s : Set (MvPolynomial X.ι ℂ)}
    (hs : Ideal.span s = X.I)
    (hh : ∀ p ∈ s, ∃ d, p.IsHomogeneous d)
    {x : X} {i : X.ι} {v : X.ι → ℂ} :
    v ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X x i ↔ v i = 0 ∧ ∀ p ∈ s, dPol p (X.coord x) v = 0 := by
  have hz (p) (hp : p ∈ s) (y : X) : p.eval (X.coord y) = 0 := by
    have h : p ∈ X.I := hs ▸ Ideal.subset_span hp
    simp only [Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.I, Ideal.mem_iInf, RingHom.mem_ker] at h
    simpa using h y 1
  change (_ ∧ _) ↔ _; rw [and_congr_right_iff]
  intro _
  constructor
  · intro h p hp
    obtain ⟨d, hd⟩ := hh p hp
    exact h d p hd (hz p hp)
  · intro h d f hf hv
    have hf' : f ∈ Ideal.span s := by
      rw [hs]
      simp only [Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.I, Ideal.mem_iInf, RingHom.mem_ker, hf.eval_smul, hv, mul_zero, implies_true]
    exact (dPol_vanish_of_mem_span f _ _ (fun p hp => ⟨hz p hp x, h p hp⟩) hf').2

end PV
end SAV
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaFiniteness.Green.Number ====
section
/-!
# Ambient number fields
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open IntermediateField

variable {K L : Amb}

instance : NumberField (⊥ : Amb) := NumberField.of_module_finite ℚ _

instance [NumberField K] [NumberField L] : NumberField ↥(K ⊔ L) :=
  NumberField.of_module_finite ℚ _

instance [NumberField K] (f : ℂ →ₐ[ℚ] ℂ) : NumberField (K.map f) :=
  NumberField.of_module_finite ℚ _

instance {ι : Type*} [Finite ι] (K : ι → Amb) [∀ i, NumberField (K i)] :
    NumberField ↥(⨆ i, K i) :=
  NumberField.of_module_finite ℚ _

lemma numberField_mono [NumberField L] (h : K ≤ L) : NumberField K :=
  have : FiniteDimensional ℚ K :=
    FiniteDimensional.of_injective (inclusion h).toLinearMap (inclusion h).injective
  NumberField.of_module_finite ℚ _

lemma numberField_adjoin {s : Set ℂ} (hs : s.Finite) (h : ∀ x ∈ s, x ∈ alg) :
    NumberField (adjoin ℚ s) :=
  letI : Finite s := hs
  have : FiniteDimensional ℚ (adjoin ℚ s) :=
    finiteDimensional_adjoin (fun x hx => (mem_algebraicClosure_iff.mp (h x hx)).isIntegral)
  NumberField.of_module_finite ℚ _

lemma exists_numberField {x} (hx : x ∈ alg) : ∃ K : Amb, NumberField K ∧ x ∈ K :=
  ⟨_,numberField_adjoin (Set.finite_singleton x) (by simpa),mem_adjoin_simple_self _ _⟩

lemma le_alg (K : Amb) [NumberField K] : K ≤ alg :=
  le_algebraicClosure _ _ K

lemma mem_alg_of_finite_orbit {x} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : AutC, Fixes g alg → g x ∈ s) : x ∈ alg := by
  have := isAlgebraic_of_finite_orbit hs h
  apply mem_algebraicClosure_iff.mpr
  by_contra h'
  exact Transcendental.algebraicClosure h' this

end OAI.NumberTheory.ShaFiniteness
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.AG.CI.Transverse ====
section
/-!
# Independence of transversality of representatives and charts
-/

section

namespace SAV.PV

open MvPolynomial

variable (X : PV) {ι : Type*} {d : ℕ} {x : X} {k : X.ι}
  {f : ι → X → ℂ} {P : ι → MvPolynomial X.ι ℂ}

/-- Differentiation on tangent vectors respects equality as forms. -/
lemma dPol_congr {p q : MvPolynomial X.ι ℂ} (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (he : X.ev p = X.ev q) {v} (hv : v ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X x k) :
    dPol p (X.coord x) v = dPol q (X.coord x) v := by
  have hz := ((Iff.rfl : _ ↔ _).mp hv).2 d (p - q) (hp.sub hq) (fun y => by
    rw [← X.ev_apply, map_sub, he, sub_self, Pi.zero_apply])
  rwa [dPol_sub, sub_eq_zero] at hz

/-- Test transversality using chosen representatives. -/
lemma transverseAt_iff (hP : ∀ i, (P i).IsHomogeneous d) (he : ∀ i, X.ev (P i) = f i) :
    Conjectures.Bsd.ShaAvApproxBaseV1.TransverseAt X x d f ↔
      ∀ v ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X x (X.lead x), (∀ i, dPol (P i) (X.coord x) v = 0) → v = 0 := by
  refine ⟨fun h => h P hP he, fun h Q hQ hQe v hv hd => h v hv fun i => ?_⟩
  rw [X.dPol_congr (hP i) (hQ i) (by rw [he,hQe]) hv, hd]

private lemma dPol_radial {p : MvPolynomial X.ι ℂ} (hp : p.IsHomogeneous d)
    (he : eval (X.coord x) p = 0) :
    dPol p (X.coord x) (X.coord x) = 0 := by
  simpa [dPol_apply, he] using congrArg (eval (X.coord x)) hp.sum_X_mul_pderiv

private lemma change_chart (hP : ∀ i, (P i).IsHomogeneous d)
    (hv : ∀ i, eval (X.coord x) (P i) = 0)
    {j : X.ι} (hj : X.coord x j ≠ 0) (hk : X.coord x k ≠ 0)
    (h : ∀ v ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X x j, (∀ i, dPol (P i) (X.coord x) v = 0) → v = 0) :
    ∀ v ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X x k, (∀ i, dPol (P i) (X.coord x) v = 0) → v = 0 := by
  intro v vt vd
  obtain ⟨vk, vh⟩ := (Iff.rfl : _ ↔ _).mp vt
  let c := v j / X.coord x j
  have he : v = c • X.coord x := by
    rw [← sub_eq_zero]
    refine h _ ((Iff.rfl : _ ↔ _).mpr ⟨?_, fun d p hp hh => ?_⟩) (fun i => ?_)
    · simp [c, hj]
    · rw [map_sub, map_smul, vh d p hp hh, X.dPol_radial hp (hh x), smul_zero, sub_self]
    · rw [map_sub, map_smul, vd i, X.dPol_radial (hP i) (hv i), smul_zero, sub_self]
  rw [he, Pi.smul_apply, smul_eq_mul] at vk
  rw [he, (mul_eq_zero.mp vk).resolve_right hk, zero_smul]

/-- Test transversality at a zero in any chart containing it. -/
lemma transverseAt_iff_chart (hP : ∀ i, (P i).IsHomogeneous d)
    (he : ∀ i, X.ev (P i) = f i) (hx : x ∈ zeros f) (hk : X.coord x k ≠ 0) :
    Conjectures.Bsd.ShaAvApproxBaseV1.TransverseAt X x d f ↔
      ∀ v ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X x k, (∀ i, dPol (P i) (X.coord x) v = 0) → v = 0 := by
  have hj : X.coord x (X.lead x) ≠ 0 := by rw [coord_lead]; exact one_ne_zero
  have hv (i) : eval (X.coord x) (P i) = 0 := by rw [← X.ev_apply, he, hx i]
  rw [X.transverseAt_iff hP he]
  exact ⟨X.change_chart hP hv hj hk, X.change_chart hP hv hk hj⟩

end SAV.PV
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Polar.Eliminate ====
section
/-!
# Eliminating a projective bad locus

The complement of the bad locus is described by witnesses: nonvanishing
of a bounded-degree form depending polynomially on parameters. Suppose a
particular parameter avoids the bad locus completely (at every projective
point). The same holds away from a polynomial of controlled degree in the
parameters, by a Macaulay matrix.
-/

namespace SAV.Polar

open MvPolynomial Module

variable {α : Type} {D b : ℕ}

/-- Effective projective elimination via the basepoint-free spanning bound. -/
theorem eliminate (X : PV)
    (good : (α → ℂ) → X → Prop)
    (test : ∀ a x, good a x → ∃ k ≤ D, ∃ g : (α → ℂ) → X → ℂ,
      (∀ a, g a ∈ X.forms k) ∧ (∀ y, Poly b (fun a => g a y)) ∧
      g a x ≠ 0 ∧ ∀ a y, g a y ≠ 0 → good a y)
    (a₀ : α → ℂ) (ha₀ : ∀ x, good a₀ x)
    (m : ℕ) (hm : D ≤ m)
    (span : ∀ f : X → X → ℂ, (∀ i, f i ∈ X.forms D) → (∀ x, ∃ i, f i x ≠ 0) →
      X.forms m ≤ Submodule.span ℂ {p | ∃ i, ∃ q ∈ X.forms (m - D), p = q * f i}) :
    ∃ p : MvPolynomial α ℂ, eval a₀ p ≠ 0 ∧
      p.totalDegree ≤ (m + 1) ^ Fintype.card X.ι * b ∧
      ∀ a, eval a p ≠ 0 → ∀ x, good a x := by
  have witness (x : X) (d : ℕ) : ∃ s ∈ X.forms d, s x = 1 := by
    refine ⟨X.var (X.lead x) ^ d, ?_, by simp [Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.var, SAV.PV.coord_lead]⟩
    simpa using X.pow_mem (X.var_mem (X.lead x)) d
  have test' (x) : ∃ f : (α → ℂ) → X → ℂ,
      (∀ a, f a ∈ X.forms D) ∧ (∀ y, Poly b (fun a => f a y)) ∧
      f a₀ x ≠ 0 ∧ ∀ a y, f a y ≠ 0 → good a y := by
    obtain ⟨k, hk, g, hg, hgp, hne, hgood⟩ := test a₀ x (ha₀ x)
    obtain ⟨s, hs, hsx⟩ := witness x (D - k)
    refine ⟨fun a => s * g a, fun a => ?_, fun y => (hgp y).const_mul _,
      mul_ne_zero (by simp [hsx]) hne,
      fun a y h => hgood a y (right_ne_zero_of_mul h)⟩
    simpa only [Nat.sub_add_cancel hk] using X.mul_mem hs (hg a)
  choose f hf hfp hne hgood using test'
  let u (a) (t : X × X.forms (m - D)) := t.2.val * f t.1 a
  have hu (a t) : u a t ∈ X.forms m := by
    simpa only [Nat.sub_add_cancel hm] using X.mul_mem t.2.property (hf t.1 a)
  have hs : X.forms m ≤ Submodule.span ℂ (Set.range (u a₀)) := by
    refine (span (fun i => f i a₀) (fun i => hf i a₀) (fun x => ⟨x, hne x⟩)).trans
      (Submodule.span_mono ?_)
    rintro _ ⟨i, q, hq, rfl⟩
    exact ⟨(i, ⟨q, hq⟩), rfl⟩
  obtain ⟨p, hp, hd, hp'⟩ := span_certificate (X.forms m) u hu
    (fun t x => (hfp t.1 x).const_mul _) a₀ hs
  refine ⟨p, hp, hd.trans (Nat.mul_le_mul_right _ (X.finrank_forms_le m)), fun a ha x => ?_⟩
  by_contra hx
  let Z : Submodule ℂ (X → ℂ) := LinearMap.ker (LinearMap.proj x)
  have hz : X.forms m ≤ Z := by
    refine (hp' a ha).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨t, rfl⟩
    have : f t.1 a x = 0 := not_ne_iff.mp (mt (hgood t.1 a x) hx)
    change u a t x = 0
    simp [u, this]
  obtain ⟨s, hs, hsx⟩ := witness x m
  exact one_ne_zero (hsx.symm.trans (hz hs))

end SAV.Polar
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Polar.FormsDet ====
section
/-!
# Determinants of forms
-/

namespace SAV.PV

/-- If each row has a fixed degree, the determinant is a form of the total degree. -/
theorem forms_det_mem (X : PV) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (M : X → Matrix ι ι ℂ)
    (h : ∀ i j, (fun x => M x i j) ∈ X.forms (d i)) :
    (fun x => (M x).det) ∈ X.forms (∑ i, d i) := by
  let N (i j : ι) (x : X) := M x j i
  have he : (fun x => (M x).det) = (Matrix.of N).det := by
    funext x
    rw [← Matrix.det_transpose (M x)]
    exact ((Pi.evalRingHom _ x).map_det (Matrix.of N)).symm
  rw [he, Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  apply Submodule.smul_of_tower_mem _ (σ.sign : ℤ)
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using X.one_mem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact X.mul_mem (h a (σ a)) ih

end SAV.PV
end

end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
