import Conjectures.Bsd.ClosureShaAvBgKitsV1.N03

/-!
Galois/equation basis and unconditional proof of NNTheory (part 4/4)
for Conjectures.Bsd.ShaAvNnV1.
-/
noncomputable section
namespace Conjectures.Bsd.ShaAvNnV1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvSmoothV1

/-! ### OAI.NumberTheory.ShaAV.AV.Act -/

section

open MvPolynomial hiding X

variable {X Y : PV} {g h : AutC} {F : Amb}

private theorem gal_mem (hg : X.Stable g) {d : ℕ} {f : X.pts → ℂ} (hf : f ∈ X.forms d) :
    PVX.gal X g f ∈ X.forms d := by
  obtain ⟨P, hP, rfl⟩ := hf
  exact ⟨P.map g.toRingHom, hP.map _, (PVX.stable_gal_ev hg P).symm⟩

end

/-! ### OAI.NumberTheory.ShaAV.AV.Pivot -/

/-!
# Choosing pivots for Galois descent

The coordinates of the row-reduced basis of an invariant subspace are
themselves invariant. We use this observation with finite-dimensional spaces
of polynomials, where the coordinates are coefficients and invariance is
under all ambient-field automorphisms fixing the data.
-/

section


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


end

/-! ### OAI.NumberTheory.ShaAV.AV.Poly -/

/-!
# Galois-equivariant polynomial representatives

For each degree we fix a section of the evaluation map, i.e. a choice of
homogeneous polynomial representative of each form on a PV. This choice
is linear and commutes with all ambient automorphisms preserving the PV.
Indeed, we can insist that coefficients at certain pivot monomials vanish.
-/

section


open MvPolynomial hiding X

/-- Homogeneous vanishing polynomials of a given degree. -/
def equationsAt (X : PV) (d : ℕ) : Submodule ℂ (MvPolynomial X.ι ℂ) :=
  homogeneousSubmodule X.ι ℂ d ⊓ LinearMap.ker X.ev.toLinearMap

theorem mem_equationsAt {X : PV} {d : ℕ} {P : MvPolynomial X.ι ℂ} :
    P ∈ equationsAt X d ↔ P.IsHomogeneous d ∧ X.ev P = 0 := Iff.rfl

instance (X : PV) (d : ℕ) : Module.Finite ℂ (equationsAt X d) :=
  by
    have : Module.Finite ℂ (homogeneousSubmodule X.ι ℂ d) := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
    exact Submodule.finiteDimensional_of_le inf_le_left

variable (X : PV) (d : ℕ)

private theorem exists_slice :
    ∃ s : Set (X.ι →₀ ℕ), ∀ f ∈ X.forms d,
      ∃! P : MvPolynomial X.ι ℂ, P.IsHomogeneous d ∧ X.ev P = f ∧ ∀ i ∈ s, P.coeff i = 0 := by
  obtain ⟨p,e,he⟩ := exists_pivots
    (fun i => (lcoeff ℂ i).comp (equationsAt X d).subtype)
    (fun Q hQ => Subtype.ext (MvPolynomial.ext _ _ fun i => by simpa using hQ i))
  change ∀ Q i, e Q i = Q.val.coeff (p i) at he
  refine ⟨Set.range p, ?_⟩
  rintro _ ⟨R,hR,rfl⟩
  change R.IsHomogeneous d at hR
  let Q := e.symm (fun i => R.coeff (p i))
  have hQ := mem_equationsAt.mp Q.prop
  refine ⟨R - Q.val, ⟨hR.sub hQ.1, ?_, ?_⟩, ?_⟩
  · rw [map_sub, hQ.2, sub_zero]; rfl
  · rintro _ ⟨i,rfl⟩
    simp [← he, Q]
  · rintro P ⟨hP,hPR,hp⟩
    change X.ev P = X.ev R at hPR
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
    let U : equationsAt X d :=
      ⟨R-P, mem_equationsAt.mpr ⟨hR.sub hP, by rw [map_sub, hPR, sub_self]⟩⟩
    apply congrArg Subtype.val (show Q = U from ?_)
    apply e.injective
    funext i
    rw [he U]
    simp [Q, U, hp _ (Set.mem_range_self i)]

open Classical in
/-- A choice of polynomial representative. Defined by zero on inputs that are not forms. -/
def poly (f : X → ℂ) : MvPolynomial X.ι ℂ :=
  if hf : f ∈ X.forms d then ((exists_slice X d).choose_spec f hf).choose else 0

variable {X d} {f f' : X → ℂ}

private theorem poly_spec (hf : f ∈ X.forms d) :
    (poly X d f).IsHomogeneous d ∧ X.ev (poly X d f) = f ∧
    ∀ i ∈ (exists_slice X d).choose, (poly X d f).coeff i = 0 := by
  rw [poly, dite_eq_left hf]
  exact ((exists_slice X d).choose_spec f hf).choose_spec.1

private theorem poly_unique (hf : f ∈ X.forms d) (P : MvPolynomial X.ι ℂ)
    (hp : P.IsHomogeneous d) (he : X.ev P = f)
    (hz : ∀ i ∈ (exists_slice X d).choose, P.coeff i = 0) : poly X d f = P :=
  ((exists_slice X d).choose_spec f hf).unique (poly_spec hf) ⟨hp,he,hz⟩

theorem poly_homogeneous (X : PV) (d : ℕ) (f : X → ℂ) : (poly X d f).IsHomogeneous d := by
  by_cases hf : f ∈ X.forms d
  · exact (poly_spec hf).1
  · rw [poly, dite_eq_right hf]
    exact isHomogeneous_zero ..

theorem ev_poly (hf : f ∈ X.forms d) : X.ev (poly X d f) = f := (poly_spec hf).2.1

theorem eval_poly (hf : f ∈ X.forms d) (x : X.pts) :
    (poly X d f).eval (X.coord x) = f x := by
  rw [← aeval_eq_eval]
  exact congrFun (ev_poly hf) x

theorem poly_add (hf : f ∈ X.forms d) (hf' : f' ∈ X.forms d) :
    poly X d (f + f') = poly X d f + poly X d f' :=
  poly_unique (add_mem hf hf') _
    ((poly_spec hf).1.add (poly_spec hf').1)
    (by rw [map_add, ev_poly hf, ev_poly hf'])
    (fun i hi => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, (poly_spec hf).2.2 _ hi, (poly_spec hf').2.2 _ hi, add_zero])

theorem poly_smul (hf : f ∈ X.forms d) (c : ℂ) :
    poly X d (c • f) = c • poly X d f :=
  poly_unique (Submodule.smul_mem _ _ hf) _
    ((homogeneousSubmodule X.ι ℂ d).smul_mem c (poly_spec hf).1)
    (by rw [map_smul, ev_poly hf])
    (fun i hi => by rw [coeff_smul, (poly_spec hf).2.2 _ hi, smul_zero])

/-- The linear lift on forms. -/
def polyLinear (X : PV) (d : ℕ) :
    X.forms d →ₗ[ℂ] MvPolynomial X.ι ℂ where
  toFun f := poly X d f
  map_add' f f' := poly_add f.prop f'.prop
  map_smul' c f := poly_smul f.prop c

variable {g : AutC}

theorem stable_poly_gal (hg : X.Stable g) (hf : f ∈ X.forms d) :
    poly X d (PVX.gal X g f) = (poly X d f).map g.toRingHom :=
  poly_unique (gal_mem hg hf) _
    ((poly_spec hf).1.map _)
    (by rw [← PVX.stable_gal_ev hg, ev_poly hf])
    (fun i hi => by rw [coeff_map, (poly_spec hf).2.2 _ hi, map_zero])

theorem stable_poly_fixed (hg : X.Stable g) (hf : f ∈ X.forms d)
    (he : ∀ x, f (X.act g x) = g (f x)) :
    (poly X d f).map g.toRingHom = poly X d f := by
  rw [← stable_poly_gal hg hf, (PVX.stable_gal_eq_iff hg).mpr he]

theorem defined_poly_coeff {F : Amb} (h : X.Defined F) (hf : f ∈ X.forms d)
    (he : ∀ g, Fixes g F → ∀ x, f (X.act g x) = g (f x))
    (m : X.ι →₀ ℕ) : (poly X d f).coeff m ∈ F := by
  refine Gal.mem_iff_fixed.mpr (fun g hg => ?_)
  change g.toRingHom _ = _
  rw [← coeff_map, stable_poly_fixed (h hg) hf (he g hg)]


end

/-! ### Green.Number -/

/-!
# Ambient number fields
-/

section

namespace ShaFinLocal

open IntermediateField

variable {K L : Amb}

instance : NumberField (⊥ : Amb) := NumberField.of_module_finite ℚ _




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
  have := GalH.isAlgebraic_of_finite_orbit hs h
  apply mem_algebraicClosure_iff.mpr
  by_contra h'
  exact Transcendental.algebraicClosure h' this

end ShaFinLocal
end

/-! ### OAI.NumberTheory.ShaAV.AV.Equations -/

/-!
# Finite equations and fields of definition

We fix finite homogeneous generators of the ideal which are defined over
any field of definition of the variety.
-/

section

open MvPolynomial hiding X
open Module ShaFinLocal

variable {X : PV} {g : AutC}

theorem stable_map_mem_equationsAt (hg : X.Stable g)
    {d : ℕ} {P : MvPolynomial X.ι ℂ} (hp : P ∈ equationsAt X d) :
    P.map g.toRingHom ∈ equationsAt X d := by
  obtain ⟨h1,h2⟩ := mem_equationsAt.mp hp
  exact mem_equationsAt.mpr ⟨h1.map _, by rw [← PVX.stable_gal_ev hg, h2, map_zero]⟩

variable (X)

theorem exists_equations_basis (d : ℕ) :
    ∃ b : Basis (Fin (finrank ℂ (equationsAt X d))) ℂ (equationsAt X d),
      ∀ g, X.Stable g → ∀ j, (b j).val.map g.toRingHom = (b j).val := by
  obtain ⟨b,hb⟩ := exists_fixed_basis (fun i => (lcoeff ℂ i).comp (equationsAt X d).subtype)
    (fun P h => Subtype.ext (MvPolynomial.ext _ _ fun i => by simpa using h i))
  refine ⟨b, fun g hg j => MvPolynomial.ext _ _ fun i => (coeff_map ..).trans (hb g ?_ j i)⟩
  exact fun P => ⟨⟨_, stable_map_mem_equationsAt hg P.prop⟩, fun i => coeff_map g.toRingHom _ _⟩

private theorem finite_equations :
    ∃ s : Finset (MvPolynomial X.ι ℂ), Ideal.span (s : Set _) = X.I ∧
      ∀ P ∈ s, (∃ d, P.IsHomogeneous d) ∧ ∀ g, X.Stable g → P.map g.toRingHom = P := by
  let S := {P | P ∈ X.I ∧ (∃ d, P.IsHomogeneous d) ∧ ∀ g, X.Stable g → P.map g.toRingHom = P}
  have le (d : ℕ) (Q : equationsAt X d) : Q.val ∈ Ideal.span S := by
    obtain ⟨b,hb⟩ := exists_equations_basis X d
    let U := Submodule.comap (equationsAt X d).subtype ((Ideal.span S).restrictScalars ℂ)
    have h : ⊤ ≤ U := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      obtain ⟨h1,h2⟩ := mem_equationsAt.mp (b j).prop
      exact Ideal.subset_span (s := S) ⟨(mem_I_homogeneous h1).mpr h2, ⟨d,h1⟩, fun g hg => hb g hg j⟩
    exact h (Submodule.mem_top (x := Q))
  have h : Ideal.span S = X.I := by
    refine le_antisymm (Ideal.span_le.mpr fun _ h => h.1) ?_
    intro P hp
    rw [← sum_homogeneousComponent P]
    exact sum_mem fun d _ => le d ⟨_, mem_equationsAt.mpr
      ⟨homogeneousComponent_isHomogeneous d P,
        ev_eq_zero_of_mem_I (homogeneousComponent_mem_I hp d)⟩⟩
  have hfg : (Ideal.span S).FG := IsNoetherian.noetherian _
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
  exact ⟨s, he.symm.trans h, fun _ hp => (hs hp).2⟩

/-- Finite homogeneous generators compatible with fields of definition. -/
def equations : Finset (MvPolynomial X.ι ℂ) :=
  (finite_equations X).choose

theorem span_equations : Ideal.span (equations X : Set _) = X.I :=
  (finite_equations X).choose_spec.1

variable {X} {P : MvPolynomial X.ι ℂ}

theorem equations_mem (hp : P ∈ equations X) : P ∈ X.I := by
  rw [← span_equations X]
  exact Ideal.subset_span hp

theorem equations_homogeneous (hp : P ∈ equations X) : ∃ d, P.IsHomogeneous d :=
  ((finite_equations X).choose_spec.2 P hp).1

theorem stable_map_equations (hg : X.Stable g) (hp : P ∈ equations X) :
    P.map g.toRingHom = P :=
  ((finite_equations X).choose_spec.2 P hp).2 _ hg

theorem equations_eval (hp : P ∈ equations X) (x : X.pts) : P.eval (X.coord x) = 0 := by
  simpa using mem_I_cone.mp (equations_mem hp) x 1

theorem cut_equations {u : X.ι → ℂ} (hu : PV.Normalized u)
    (hv : ∀ P ∈ equations X, P.eval u = 0) : ∃ x, X.coord x = u := by
  have h : X.I ≤ RingHom.ker (eval u) := by
    rw [← span_equations X]
    exact Ideal.span_le.mpr fun P hp => hv P hp
  refine X.cut hu fun d P hp he => ?_
  have he' : X.ev P = 0 := by
    funext x
    change aeval (X.coord x) _ = 0
    rw [aeval_eq_eval, he]
  exact h ((mem_I_homogeneous hp).mpr he')

variable {F : Amb}

theorem defined_coeff_equations (h : X.Defined F) (hp : P ∈ equations X) (m : X.ι →₀ ℕ) :
    P.coeff m ∈ F := by
  refine Gal.mem_iff_fixed.mpr fun g hg => ?_
  change g.toRingHom _ = _
  rw [← coeff_map, stable_map_equations (h hg) hp]

theorem defined_of_equations (h : ∀ P ∈ equations X, ∀ m, P.coeff m ∈ F) : X.Defined F := by
  intro g hg
  have hs (k : AutC) (hk : Fixes k F) (x : X.pts) : ∃ y, X.coord y = k ∘ X.coord x :=
    cut_equations (by obtain ⟨i, hi, hj⟩ := X.normalized x; exact ⟨i, by simp [hi], fun j h => by simp [hj _ h]⟩) fun P hp => by
      have e : P.map k.toRingHom = P :=
        MvPolynomial.ext _ _ fun m => (coeff_map ..).trans (hk _ (h P hp m))
      exact calc
        P.eval (k ∘ X.coord x) = k (P.eval (X.coord x)) := by
          have := map_eval k.toRingHom (X.coord x) P
          rw [e] at this
          exact this.symm
        _ = 0 := by rw [equations_eval hp, map_zero]
  exact PVX.stable_of_exists (hs g hg) (hs g⁻¹ (fun z hz => by have e := hg z hz; exact (g.symm_apply_eq.mpr e.symm)))
theorem defined_of_dense (h : @Dense X.pts X.top {x | X.Rat F x}) : X.Defined F := by
  intro g hg
  have hs (k : AutC) (hk : Fixes k F) (x : X.pts) : ∃ y, X.coord y = k ∘ X.coord x := by
    apply X.cut (by obtain ⟨i, hi, hj⟩ := X.normalized x; exact ⟨i, by simp [hi], fun j h => by simp [hj _ h]⟩)
    intro d P hp he
    let Q := P.map k.symm.toRingHom
    have map (v : X.ι → ℂ) : Q.eval v = k.symm (P.eval (k ∘ v)) := by
      have := map_eval k.symm.toRingHom (k ∘ v) P
      rw [show k.symm.toRingHom ∘ (k ∘ v) = v from funext fun i => k.symm_apply_apply _] at this
      exact this.symm
    have hQ : X.ev Q ∈ X.forms d := ⟨_, hp.map _, rfl⟩
    have ho : @IsOpen X.pts X.top (Function.support (X.ev Q)) :=
      TopologicalSpace.GenerateOpen.basic _ ⟨_, _, hQ, rfl⟩
    by_contra hn
    have hx : x ∈ Function.support (X.ev Q) := by
      change aeval _ Q ≠ 0
      rw [aeval_eq_eval, map, map_ne_zero]
      exact hn
    obtain ⟨y, hy, hyr⟩ := @Dense.inter_open_nonempty X.pts X.top _ h _ ho ⟨_, hx⟩
    apply hy
    change aeval _ Q = 0
    rw [aeval_eq_eval, map, show k ∘ X.coord y = X.coord y from
      funext fun i => hk _ (hyr i), he, map_zero]
  exact PVX.stable_of_exists (hs g hg) (hs g⁻¹ (fun z hz => by have e := hg z hz; exact (g.symm_apply_eq.mpr e.symm)))
private def finiteCoefficients (X : PV) : Set ℂ :=
  ⋃ P ∈ equations X, Set.range (fun m => P.coeff m)

private theorem finite_coefficients (X : PV) : (finiteCoefficients X).Finite := by
  classical
  refine (Finset.finite_toSet (equations X)).biUnion (fun P _ => ?_)
  apply ((P.support.finite_toSet.image (fun m => P.coeff m)).insert 0).subset
  rintro _ ⟨m,rfl⟩
  by_cases hm : P.coeff m = 0
  · exact Or.inl hm
  · exact Or.inr ⟨m, mem_support_iff.mpr hm, rfl⟩

theorem defined_exists_numberField (h : X.Defined alg) :
    ∃ F : Amb, NumberField F ∧ X.Defined F := by
  have ha : ∀ x ∈ finiteCoefficients X, x ∈ alg := by
    intro x hx
    obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨m,rfl⟩ := hx
    exact defined_coeff_equations h hP m
  exact ⟨_, numberField_adjoin (finite_coefficients X) ha,
    defined_of_equations fun P hp m => IntermediateField.subset_adjoin _ _
      (Set.mem_iUnion₂.mpr ⟨P,hp,m,rfl⟩)⟩


end

/-! ### OAI.NumberTheory.ShaAV.AG.CI.BaseFree -/

/-!
# Base point free systems

Uniform linear bound for generation of high degree forms, by the
homogeneous bound with fixed equations adjoined.
-/

section



open MvPolynomial

namespace CI

variable (X : PV)

/-- Fixed homogeneous generators. -/
structure Generators where
  ι : Type
  poly : ι → MvPolynomial X.ι ℂ
  degree : ι → ℕ
  homogeneous (i) : (poly i).IsHomogeneous (degree i)
  span : Ideal.span (Set.range poly) = X.I
  bound : ℕ
  le_bound (i) : degree i ≤ bound

namespace Generators

variable {X} (G : Generators X)

lemma ev (i) : X.ev (G.poly i) = 0 := by
  have h : G.poly i ∈ X.I := by
    rw [← G.span]
    exact Ideal.subset_span ⟨_, rfl⟩
  exact ev_eq_zero_of_mem_I h

lemma cut {u : X.ι → ℂ} (hu : u ≠ 0) (hv : ∀ i, eval u (G.poly i) = 0) :
    ∃ (x : X.pts) (c : ℂ), u = c • X.coord x := by
  have hk : X.I ≤ RingHom.ker (eval u) := by
    rw [← G.span, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact hv i
  refine PVX.cut_smul X hu fun d p hp hv => hk ?_
  exact (mem_I_homogeneous hp).mpr (funext fun x => (PVX.ev_apply X p x).trans (hv x))

lemma join_homogeneous {κ : Type*} {P : κ → MvPolynomial X.ι ℂ} {d : κ → ℕ}
    (hP : ∀ i, (P i).IsHomogeneous (d i)) :
    ∀ i, (Sum.elim G.poly P i).IsHomogeneous (Sum.elim G.degree d i) := by
  rintro (i | i)
  · exact G.homogeneous i
  · exact hP i

lemma ev_mul_span {κ : Type*} {P : κ → MvPolynomial X.ι ℂ} {d : κ → ℕ}
    {f : κ → X.pts → ℂ} (hP : ∀ i, (P i).IsHomogeneous (d i))
    (he : ∀ i, X.ev (P i) = f i)
    {m : ℕ} {p : MvPolynomial X.ι ℂ} (hp : p.IsHomogeneous m)
    (h : p ∈ Ideal.span (Set.range (Sum.elim G.poly P))) :
    X.ev p ∈ Submodule.span ℂ {g | ∃ i, ∃ q ∈ X.forms (m - d i), g = q * f i} := by
  refine SAV.CI.hom_induction (P := fun q => X.ev q ∈ Submodule.span ℂ {g | ∃ i, ∃ r ∈ X.forms (m - d i), g = r * f i}) (G.join_homogeneous hP) hp h ?_ ?_ ?_
  · rw [map_zero]
    exact zero_mem _
  · intro _ _ a b
    rw [map_add]
    exact add_mem a b
  · rintro (i | i) n q hn hq <;> rw [map_mul]
    · rw [Sum.elim_inl, G.ev, mul_zero]
      exact zero_mem _
    · rw [Sum.elim_inr, he]
      refine Submodule.subset_span ⟨i, _, ?_, rfl⟩
      rw [Sum.elim_inr] at hn
      rw [← hn, Nat.add_sub_cancel]
      exact PVX.ev_mem X hq

lemma baseFree {κ : Type*} {d : κ → ℕ} {D m : ℕ} {f : κ → X.pts → ℂ}
    (hG : G.bound ≤ D) (hd : ∀ i, d i ≤ D) (hm : Fintype.card X.ι * D < m)
    (hf : ∀ i, f i ∈ X.forms (d i)) (hz : ∀ x, ∃ i, f i x ≠ 0) :
    X.forms m ≤ Submodule.span ℂ {p | ∃ i, ∃ q ∈ X.forms (m - d i), p = q * f i} := by
  choose P hP hPe using fun i => ((PVX.mem_forms X)).mp (hf i)
  let Q := Sum.elim G.poly P
  let e := Sum.elim G.degree d
  have he : ∀ i, e i ≤ D := by
    rintro (i | i)
    · exact (G.le_bound i).trans hG
    · exact hd i
  have hzero : ∀ u, (∀ i, eval u (Q i) = 0) → u = 0 := by
    intro u h
    by_contra hu
    obtain ⟨x,c,rfl⟩ := G.cut hu fun i => h (.inl i)
    have hc : c ≠ 0 := by rintro rfl; exact hu (zero_smul ..)
    obtain ⟨i,hi⟩ := hz x
    have hi' : eval (c • X.coord x) (P i) = 0 := h (.inr i)
    rw [(hP i).eval_smul, ← PVX.ev_apply, hPe] at hi'
    exact mul_ne_zero (pow_ne_zero _ hc) hi hi'
  intro g hg
  obtain ⟨p, hp, rfl⟩ := ((PVX.mem_forms X)).mp hg
  refine G.ev_mul_span hP hPe hp (SAV.CI.macaulay_mem (G.join_homogeneous hP) he hzero ?_ hp)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hm

end Generators

instance : Nonempty (Generators X) := by
  choose d hd using fun p : equations X => equations_homogeneous p.property
  refine ⟨⟨equations X, Subtype.val, d, hd, ?_, Finset.univ.sup d, ?_⟩⟩
  · simpa using span_equations X
  · exact fun i => Finset.le_sup (f := d) (Finset.mem_univ i)

end CI



variable (X : PV)

lemma exists_baseFree_mixed :
    ∃ c : ℕ, 0 < c ∧ ∀ {ι : Type} {d : ι → ℕ} {D m : ℕ} {f : ι → X.pts → ℂ},
      0 < D → (∀ i, d i ≤ D) → c * D ≤ m → (∀ i, f i ∈ X.forms (d i)) →
      (∀ x, ∃ i, f i x ≠ 0) →
      X.forms m ≤ Submodule.span ℂ {p | ∃ i, ∃ q ∈ X.forms (m - d i), p = q * f i} := by
  obtain ⟨G⟩ : Nonempty (CI.Generators X) := inferInstance
  refine ⟨Fintype.card X.ι * (G.bound + 1) + 1, Nat.succ_pos _, ?_⟩
  intro ι d D m f hD hd hm hf hz
  refine G.baseFree (D := (G.bound + 1) * D) ?_ (fun i => ?_) ?_ hf hz
  · exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ hD)
  · exact (hd i).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · rw [← mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hD) hm

/-- Base point free systems of forms of degree `d` generate in all degrees above a
fixed linear bound in `d`. -/
lemma exists_baseFree :
    ∃ c : ℕ, 0 < c ∧ ∀ {ι : Type} {d m : ℕ} {f : ι → X.pts → ℂ},
      0 < d → c * d ≤ m → (∀ i, f i ∈ X.forms d) → (∀ x, ∃ i, f i x ≠ 0) →
      X.forms m ≤ Submodule.span ℂ {p | ∃ i, ∃ q ∈ X.forms (m - d), p = q * f i} := by
  obtain ⟨c, hc, h⟩ := exists_baseFree_mixed X
  exact ⟨c, hc, fun hd => h hd (fun _ => le_rfl)⟩



end

/-! ### OAI.NumberTheory.ShaAV.NN.Proof -/

namespace SAV.NN

open MvPolynomial

private lemma rec_of_baseFree {X : PV} {σ : Type} (ξ : Arc X σ)
    (f : Option σ → X.pts → ℂ) (hf : ∀ i, f i ∈ X.forms 1) (hz : ∀ x, ∃ i, f i x ≠ 0)
    (hax : ∀ i, ξ.form 1 (f i) = axial σ ℂ i) :
    ∃ c : ℕ, Rec (axes σ ℂ) (space ξ.coord) c := by
  obtain ⟨c, _, h⟩ := exists_baseFree X
  have mem {d} {g} (hg : g ∈ X.forms d) : ξ.form d g ∈ space ξ.coord ^ d := by
    obtain ⟨P, hP, rfl⟩ := ((PVX.mem_forms X)).mp hg
    rw [ξ.form_ev hP, space_pow]
    exact ⟨P, hP, rfl⟩
  refine ⟨c, one_mem_axes, ?_, inferInstance, ?_⟩
  · rw [axes, space_le]
    intro i
    simpa only [pow_one, hax] using mem (hf i)
  · have H := h Nat.zero_lt_one (show c * 1 ≤ c + 1 by simp) hf hz
    rw [Nat.add_sub_cancel] at H
    let S := space ξ.coord ^ c * axes σ ℂ
    rw [space_pow, mul_comm]
    rintro _ ⟨P, hP, rfl⟩
    rw [AlgHom.toLinearMap_apply, ← ξ.form_ev hP]
    have hh := H (PVX.ev_mem X hP)
    generalize X.ev P = g at *
    suffices g ∈ X.forms (c + 1) ∧ ξ.form (c + 1) g ∈ S from this.2
    induction hh using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨i, q, hq, rfl⟩ := he
      rw [ξ.form_mul hq (hf i), hax]
      exact ⟨PVX.mul_mem X hq (hf i), Submodule.mul_mem_mul (mem hq) (mem_space _ _)⟩
    | zero => exact ⟨zero_mem _, by rw [Inf.form_zero]; exact zero_mem _⟩
    | add _ _ _ _ a b =>
      rw [ξ.form_add a.1 b.1]
      exact ⟨add_mem a.1 b.1, S.add_mem a.2 b.2⟩
    | smul _ _ _ a =>
      rw [ξ.form_smul _ a.1]
      exact ⟨Submodule.smul_mem _ _ a.1, S.smul_mem _ a.2⟩

variable [SmoothKit]

open Cone in
local instance : Normalization where
  detect := detect
  exists_rec X := by
    obtain ⟨p, hp, hz⟩ := select X
    suffices ∃ c, Rec (axes _ ℂ) (space (p.arc 0).coord) c by
      obtain ⟨c, h⟩ := this
      exact ⟨p, c, hp, h⟩
    let f : Option (Fin X.g) → X.pts → ℂ := fun o =>
      Option.elim o (X.var X.den) (fun i => X.ev (lin X (p.mat i)))
    apply rec_of_baseFree _ f
    · rintro (_|i)
      · exact PVX.var_mem X.toPV _
      · exact PVX.ev_mem X.toPV (lin_hom ..)
    · intro x
      by_cases h : X.coord x X.den = 0
      · obtain ⟨i, hi⟩ := hz x h
        refine ⟨some i, ?_⟩
        change X.ev _ x ≠ 0
        rwa [PVX.ev_apply, lin_eval]
      · exact ⟨none, h⟩
    · have hn : (p.arc 0).coord X.den = 1 := by
        simpa only [AV.den, p.arc_base] using (p.arc 0).norm
      rintro (_|i)
      · exact ((p.arc 0).form_var _).trans hn
      · change (p.arc 0).form 1 (X.ev _) = MvPowerSeries.X i
        rw [(p.arc 0).form_ev (lin_hom ..), ← p.evalInf_arc_zero]
        simp [lin, Params.evalInf]; exact Finset.sum_congr rfl fun j _ => by simp [Inf.aff, hn]

theorem exists_nnTheory : ∃ D : NNData, @NNTheory D := exists_theory

noncomputable instance nnData : NNData := exists_nnTheory.choose

instance nnTheory : NNTheory := exists_nnTheory.choose_spec

end SAV.NN

end Conjectures.Bsd.ShaAvNnV1
