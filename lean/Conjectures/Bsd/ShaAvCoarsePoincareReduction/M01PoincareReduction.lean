import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1

/-!
Isolated port part 1/3 (30 upstream modules).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarsePoincareReduction

namespace OAI.NumberTheory.ShaFiniteness
abbrev Amb := Conjectures.Bsd.ShaAvCoarseV1.Amb
abbrev AutC := Conjectures.Bsd.ShaAvCoarseV1.AutC
abbrev alg : Amb := Conjectures.Bsd.ShaAvCoarseV1.alg
abbrev Fixes (g : AutC) (K : Amb) : Prop := Conjectures.Bsd.ShaAvCoarseV1.Fixes g K
end OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.ShaFiniteness
abbrev Pad (p : Nat.Primes) := Conjectures.Bsd.ShaAvCoarseV1.Pad p
abbrev padRes (K : Amb) {p : Nat.Primes} (e : Pad p) := Conjectures.Bsd.ShaAvCoarseV1.padRes K e
abbrev padMap {p : Nat.Primes} (e : Pad p) := Conjectures.Bsd.ShaAvCoarseV1.padMap e
abbrev padQ {p : Nat.Primes} (e : Pad p) : Amb := Conjectures.Bsd.ShaAvCoarseV1.padQ e
end OAI.NumberTheory.ShaFiniteness

-- === BEGIN OAI.NumberTheory.RankCircuits.Place ===
section

namespace OAI.NumberTheory.RankCircuits

scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
abbrev Cp (p : Nat.Primes) := PadicComplex p.val

variable (K : Type*) [Field K]

abbrev Arch := K →+* ℂ
abbrev FinEmb (p : Nat.Primes) := K →+* Cp p
abbrev FinPlace := Σ p, FinEmb K p

end OAI.NumberTheory.RankCircuits
end
-- === END OAI.NumberTheory.RankCircuits.Place ===

-- === BEGIN OAI.NumberTheory.ShaAV.AV.Pivot ===
section
/-!
# Choosing pivots for Galois descent

The coordinates of the row-reduced basis of an invariant subspace are
themselves invariant. We use this observation with finite-dimensional spaces
of polynomials, where the coordinates are coefficients and invariance is
under all ambient-field automorphisms fixing the data.
-/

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
-- === END OAI.NumberTheory.ShaAV.AV.Pivot ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Evaluation ===
section
/-!
# Coordinates among evaluations

A finite-dimensional space is coordinatized by a subset of any separating family of tests.
We use this both to rigidify sections on projective fibers and for an elementary regularity
argument in the proof of seesaw.
-/

open Module

namespace SAV.PV

variable {k W ι : Type*} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- Extend independent tests in `s₀` to a coordinate system. -/
theorem coordinates_of_separating (ℓ : ι → Dual k W)
    (hsep : ∀ w, (∀ i, ℓ i w = 0) → w = 0)
    {s₀ : Set ι} (h : LinearIndepOn k ℓ s₀) :
    ∃ s : Set ι, s.Finite ∧ s₀ ⊆ s ∧
      ∃ b : Basis s k W, ∀ w i, b.repr w i = ℓ i.val w := by
  classical
  obtain ⟨s, -, hs, hspan, hli⟩ := exists_linearIndepOn_extension h (Set.subset_univ _)
  let D := Submodule.span k (ℓ '' s)
  have hbot : D.dualCoannihilator = ⊥ := by
    apply bot_unique
    intro w hw
    exact hsep w fun i => (Submodule.mem_dualCoannihilator w).mp hw _ (hspan ⟨i, trivial, rfl⟩)
  have htop : ⊤ ≤ Submodule.span k (Set.range fun i : s => ℓ i) := by
    rw [← Set.image_eq_range]
    change ⊤ ≤ D
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D), hbot,
        Submodule.dualAnnihilator_bot]
  let d : Basis s k (Dual k W) := .mk hli htop
  have hd (i) : d i = ℓ i.val := Basis.mk_apply ..
  haveI : Finite s := LinearIndependent.finite hli
  refine ⟨s, Set.finite_coe_iff.mp inferInstance, hs, d.dualBasis.map (evalEquiv k W).symm, ?_⟩
  intro w i
  rw [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Basis.dualBasis_repr, hd]
  rfl
variable {X : Type*}

/-- Evaluation on `a` has trivial kernel. -/
def Detects (a : Set X) (F : Submodule k (X → k)) : Prop :=
  ∀ f ∈ F, (∀ x ∈ a, f x = 0) → f = 0

/-- Evaluation on `a` is surjective. -/
def Interpolates (a : Set X) (F : Submodule k (X → k)) : Prop :=
  ∀ v : a → k, ∃ f ∈ F, ∀ x : a, f x = v x

lemma Interpolates.mono {a : Set X} {F G : Submodule k (X → k)}
    (h : Interpolates a F) (hm : F ≤ G) : Interpolates a G := by
  intro v
  obtain ⟨f, hf, he⟩ := h v
  exact ⟨f, hm hf, he⟩

lemma Detects.le {a : Set X} {F G : Submodule k (X → k)}
    (hF : Detects a F) (hG : Interpolates a G) (h : G ≤ F) :
    F ≤ G := by
  intro f hf
  obtain ⟨g, hg, he⟩ := hG (fun x => f x)
  have hall (x) (hx : x ∈ a) : (g - f) x = 0 := sub_eq_zero.mpr (he ⟨x, hx⟩)
  rw [← sub_eq_zero.mp (hF _ (F.sub_mem (h hg) hf) hall)]
  exact hg

/-- Choose test points, including one prescribed non-base point. -/
lemma exists_tests (F : Submodule k (X → k)) [FiniteDimensional k F]
    (x₀ : X) (h : ∃ f ∈ F, f x₀ ≠ 0) :
    ∃ a : Set X, a.Finite ∧ x₀ ∈ a ∧ Detects a F ∧ Interpolates a F := by
  classical
  let ℓ : X → Dual k F := fun x => (LinearMap.proj x).comp F.subtype
  have hs (w : F) (hw : ∀ x, ℓ x w = 0) : w = 0 :=
    Subtype.ext (funext hw)
  have hli : LinearIndepOn k ℓ {x₀} := by
    rw [linearIndepOn_singleton_iff]
    intro he
    obtain ⟨f, hf, hn⟩ := h
    exact hn (DFunLike.congr_fun he ⟨f, hf⟩)
  obtain ⟨a, ha, hx, b, hb⟩ := coordinates_of_separating ℓ hs hli
  letI := ha.fintype
  have hv (f : F) (x : a) : b.equivFun f x = f.val x.val := hb f x
  refine ⟨a, ha, hx rfl, ?_, ?_⟩
  · intro f hf he
    have : (⟨f, hf⟩ : F) = 0 := b.equivFun.injective (by
      rw [map_zero]
      exact funext fun x => (hv _ x).trans (he x x.prop))
    exact congrArg Subtype.val this
  · intro v
    obtain ⟨f, rfl⟩ := b.equivFun.surjective v
    exact ⟨_, f.prop, fun x => (hv f x).symm⟩

lemma Interpolates.transport {a : Set X} {F G : Submodule k (X → k)}
    {u : X → k} (h : Interpolates a F) (hu : ∀ x, u x ≠ 0)
    (hm : ∀ f ∈ F, f * u ∈ G) : Interpolates a G := by
  intro v
  obtain ⟨f, hf, he⟩ := h (fun x => v x / u x)
  exact ⟨_, hm f hf, fun x => (eq_div_iff (hu x)).mp (he x)⟩

lemma Detects.transport {a : Set X} {F G : Submodule k (X → k)}
    {u : X → k} (h : Detects a F) (hu : ∀ x, u x ≠ 0)
    (hm : ∀ f ∈ G, f / u ∈ F) : Detects a G := by
  intro f hf he
  have hz := h _ (hm f hf) (fun x hx => by rw [Pi.div_apply, he x hx, zero_div])
  exact funext fun x => (div_eq_zero_iff.mp (congrFun hz x)).resolve_right (hu x)

end SAV.PV
end
-- === END OAI.NumberTheory.ShaAV.Line.Evaluation ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Basic ===
section
/-!
# Classical projective geometry over the complex field

We work directly on points, retaining normalized homogeneous coordinates.
This file contains the lightweight core only.
-/

noncomputable section

private abbrev _pv_nhds {α : Type*} [TopologicalSpace α] := @nhds α _
private abbrev _pv_IsClosed {α : Type*} [TopologicalSpace α] := @IsClosed α _
private abbrev _pv_IsOpen {α : Type*} [TopologicalSpace α] := @IsOpen α _
private abbrev _pv_Dense {α : Type*} [TopologicalSpace α] := @Dense α _
private abbrev _pv_closure {α : Type*} [TopologicalSpace α] := @closure α _
private abbrev _pv_Irred (α : Type*) [TopologicalSpace α] := @IrreducibleSpace α _

namespace SAV

/-- First nonzero coordinate is 1. -/
def PV.Normalized {ι : Type} [LinearOrder ι] (u : ι → ℂ) : Prop :=
  ∃ i, u i = 1 ∧ ∀ j < i, u j = 0

/-- Classical projective algebraic set over ℂ (not assumed irreducible). -/
structure PV where
  pts : Type
  ι : Type
  [fin : Fintype ι]
  [ord : LinearOrder ι]
  coord : pts → ι → ℂ
  coord_injective : Function.Injective coord
  normalized : ∀ x, PV.Normalized (coord x)
  cut : ∀ {u}, PV.Normalized u →
    (∀ (d : ℕ) (P : MvPolynomial ι ℂ), P.IsHomogeneous d →
      (∀ x, P.eval (coord x) = 0) → P.eval u = 0) →
    ∃ x, coord x = u

namespace PV

instance instPVFin (X : PV) : Fintype X.ι := X.fin
instance instPVOrd (X : PV) : LinearOrder X.ι := X.ord

instance : CoeSort PV Type := ⟨pts⟩

variable (X Y : PV)

def lead (x : X) : X.ι :=
  (X.normalized x).choose

abbrev var (i : X.ι) (x : X) : ℂ := X.coord x i

/-- Evaluate on normalized coordinates. -/
def ev : MvPolynomial X.ι ℂ →ₐ[ℂ] (X → ℂ) :=
  AlgHom.pi fun x => MvPolynomial.aeval (X.coord x)

/-- Homogeneous polynomials as functions on normalized coordinates. -/
def forms (d : ℕ) : Submodule ℂ (X → ℂ) :=
  (MvPolynomial.homogeneousSubmodule X.ι ℂ d).map X.ev.toLinearMap

/-- Ideal of the punctured cone. -/
def I : Ideal (MvPolynomial X.ι ℂ) :=
  ⨅ x : X, ⨅ c : ℂ, RingHom.ker (MvPolynomial.eval (c • X.coord x))

/-- Zariski topology; not an instance. Product topology is not Zariski. -/
def top : TopologicalSpace X :=
  TopologicalSpace.generateFrom {s | ∃ d f, f ∈ X.forms d ∧ s = Function.support f}

protected abbrev nhds (x : X) : Filter X := @_pv_nhds _ X.top x

protected abbrev IsClosed (s : Set X) : Prop := @_pv_IsClosed _ X.top s

protected abbrev IsOpen (s : Set X) : Prop := @_pv_IsOpen _ X.top s

protected abbrev Dense (s : Set X) : Prop := @_pv_Dense _ X.top s

protected abbrev closure (s : Set X) : Set X := @_pv_closure _ X.top s

abbrev Irred : Prop := @_pv_Irred _ X.top

/-- Regularity of a scalar function at a point. -/
def RegAt (x : X) (f : X → ℂ) : Prop :=
  ∃ d g, g ∈ X.forms d ∧ g x ≠ 0 ∧ g * f ∈ X.forms d

/-- Regularity of a map. -/
def Reg (f : X → Y) : Prop :=
  ∀ x, ∃ (d : ℕ) (g : X → ℂ), g x ≠ 0 ∧ ∀ i, g * (Y.var i ∘ f) ∈ X.forms d

end PV

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.PV.Basic ===

-- === BEGIN OAI.NumberTheory.ShaAV.Poincare.Character ===
section
/-!
# Counting via the characters of a finite kernel

Suppose `f : A → B` is a homomorphism with finite kernel and `(s_i)_i` a family of nowhere
vanishing eigenfunctions for translation by the kernel. If no ratio `s_i/s_j` (for `i ≠ j`)
descends to `B`, the size of the family is at most that of the kernel.
-/


namespace SAV

lemma card_le_card_ker_of_separated {A B K I : Type*}
    [AddCommGroup A] [AddCommGroup B] [Field K]
    (f : A →+ B) (hf : Finite f.ker) (s : I → A → K)
    (hne : ∀ i x, s i x ≠ 0)
    (h : ∀ i x y, f y = 0 → s i (x + y) / s i x = s i y / s i 0)
    (hsep : ∀ i j (t : B → K), t ∘ f = s i / s j → i = j) :
    Finite I ∧ Nat.card I ≤ Nat.card f.ker := by
  let χ : I → Multiplicative f.ker →* K := fun i ↦
    { toFun := fun x ↦ s i x.toAdd.val / s i 0
      map_one' := div_self (hne _ _)
      map_mul' := fun x y ↦ by
        change s i (x.toAdd.val + y.toAdd.val) / s i 0 = _
        rw [mul_comm, ← h i _ _ y.toAdd.property, div_mul_div_cancel₀ (hne _ _)] }
  have hinj : Function.Injective χ := by
    intro i j e
    have : Function.FactorsThrough (s i / s j) f := by
      intro x y hxy
      have hz : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hz' : s i x / s i y = s j x / s j y := by
        have hei := h i y _ hz
        have hej := h j y _ hz
        rw [add_sub_cancel] at hei hej
        rw [hei, hej]
        exact DFunLike.congr_fun e (.ofAdd ⟨x - y, hz⟩)
      change s i x / s j x = s i y / s j y
      rw [div_eq_div_iff (hne _ _) (hne _ _)] at hz' ⊢
      exact hz'.trans (mul_comm _ _)
    obtain ⟨t, ht⟩ := (Function.factorsThrough_iff _).mp this
    exact hsep i j t ht.symm
  have hli : LinearIndependent K (fun i (x : f.ker) ↦ χ i (.ofAdd x)) :=
    (linearIndependent_monoidHom _ _).comp χ hinj
  have : Finite I := hli.finite
  refine ⟨this, ?_⟩
  cases nonempty_fintype I
  cases nonempty_fintype f.ker
  simpa only [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
    using hli.fintype_card_le_finrank

end SAV
end
-- === END OAI.NumberTheory.ShaAV.Poincare.Character ===

-- === BEGIN OAI.NumberTheory.ShaAV.Poincare.Irreducible ===
section
/-!
# Irreducible components of Noetherian groups

In an abelian group with a Noetherian topology such that subtraction is separately
continuous, any closed subgroup has an irreducible closed subgroup of finite index.

See `SAV.exists_irreducible_finite_relIndex`.
-/


open Set TopologicalSpace

namespace SAV

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Separate continuity suffices for the image of an irreducible rectangle to be irreducible.
For two opens meeting it, first find one slice meeting both opens. -/
lemma isIrreducible_image2 {s : Set X} {t : Set Y}
    (hs : IsIrreducible s) (ht : IsIrreducible t) (f : X → Y → Z)
    (hf : ∀ x, Continuous (f x)) (hf' : ∀ y, Continuous (f · y)) :
    IsIrreducible (image2 f s t) := by
  refine ⟨hs.1.image2 ht.1, ?_⟩
  rintro u v hu hv ⟨_, ⟨x, hx, y, hy, rfl⟩, hxu⟩ ⟨_, ⟨x', hx', y', hy', rfl⟩, hxv⟩
  obtain ⟨a, ha, hau, hav⟩ := hs.2 _ _ (hu.preimage (hf' y)) (hv.preimage (hf' y'))
    ⟨x, hx, hxu⟩ ⟨x', hx', hxv⟩
  obtain ⟨b, hb, hbu, hbv⟩ := ht.2 _ _ (hu.preimage (hf a)) (hv.preimage (hf a))
    ⟨y, hy, hau⟩ ⟨y', hy', hav⟩
  exact ⟨_, ⟨a, ha, b, hb, rfl⟩, hbu, hbv⟩

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

lemma sub_mem_irreducibleComponent_zero
    (hc : ∀ x : G, Continuous (x - ·)) (hc' : ∀ y : G, Continuous (· - y))
    {s : Set G} (hs : IsIrreducible s) {x y : G} (hx : x ∈ s) (hy : y ∈ s) :
    x - y ∈ irreducibleComponent (0 : G) := by
  -- C − (s − x) is irreducible and contains C, so equals C.
  have h := isIrreducible_image2 (isIrreducible_irreducibleComponent (x := (0 : G)))
    (hs.image _ (hc' x).continuousOn) _ hc hc'
  rw [← eq_irreducibleComponent h.2 (fun z hz ↦ ⟨z, hz, _, ⟨x, hx, rfl⟩, by simp⟩)]
  exact ⟨0, mem_irreducibleComponent, _, ⟨y, hy, rfl⟩, by simp⟩

lemma exists_irreducible_finite_index [NoetherianSpace G]
    (hc : ∀ x : G, Continuous (x - ·)) (hc' : ∀ y : G, Continuous (· - y)) :
    ∃ K : AddSubgroup G, IsClosed (K : Set G) ∧ IsIrreducible (K : Set G) ∧ K.index ≠ 0 := by
  -- The irreducible component through zero is a subgroup.
  let C := irreducibleComponent (0 : G)
  have hC : IsIrreducible C := isIrreducible_irreducibleComponent
  have hn {x} (hx : x ∈ C) : -x ∈ C := by
    rw [← zero_sub]
    exact sub_mem_irreducibleComponent_zero hc hc' hC mem_irreducibleComponent hx
  let K : AddSubgroup G :=
    { carrier := C
      zero_mem' := mem_irreducibleComponent
      neg_mem' := hn, add_mem' := fun hx hy ↦ by
        rw [← sub_neg_eq_add]
        exact sub_mem_irreducibleComponent_zero hc hc' hC hx (hn hy) }
  refine ⟨K, isClosed_irreducibleComponent, hC, ?_⟩
  -- Distinct cosets determine distinct irreducible components.
  let f : G ⧸ K → irreducibleComponents G :=
    fun q ↦ ⟨_, irreducibleComponent_mem_irreducibleComponents q.out⟩
  have hf : Function.Injective f := by
    intro p q hpq
    have e : irreducibleComponent p.out = irreducibleComponent q.out :=
      congrArg Subtype.val hpq
    rw [← p.out_eq, ← q.out_eq]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact sub_mem_irreducibleComponent_zero hc hc' isIrreducible_irreducibleComponent
      mem_irreducibleComponent (e.symm ▸ mem_irreducibleComponent)
  have : Finite (irreducibleComponents G) := NoetherianSpace.finite_irreducibleComponents
  have : Finite (G ⧸ K) := Finite.of_injective f hf
  exact Nat.card_pos.ne'

/-- In an abelian group with a Noetherian topology and separately continuous subtraction,
any closed subgroup has an irreducible closed subgroup of finite index. -/
lemma exists_irreducible_finite_relIndex [NoetherianSpace G]
    (hc : ∀ x : G, Continuous (x - ·)) (hc' : ∀ y : G, Continuous (· - y))
    (H : AddSubgroup G) (hH : IsClosed (H : Set G)) :
    ∃ K : AddSubgroup G, K ≤ H ∧ IsClosed (K : Set G) ∧ IsIrreducible (K : Set G) ∧
      K.relIndex H ≠ 0 := by
  have : NoetherianSpace H := NoetherianSpace.set (H : Set G)
  obtain ⟨K, hcK, hiK, hfK⟩ := exists_irreducible_finite_index (G := H)
    (fun x ↦ ((hc x.val).comp continuous_subtype_val).subtype_mk _)
    (fun y ↦ ((hc' y.val).comp continuous_subtype_val).subtype_mk _)
  refine ⟨K.map H.subtype, ?_, hH.isClosedEmbedding_subtypeVal.isClosedMap _ hcK,
    hiK.image _ continuous_subtype_val.continuousOn, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.property
  · rwa [AddSubgroup.relIndex, AddSubgroup.addSubgroupOf,
      AddSubgroup.comap_map_eq_self_of_injective H.subtype_injective]

end SAV
end
-- === END OAI.NumberTheory.ShaAV.Poincare.Irreducible ===

-- === BEGIN OAI.NumberTheory.ShaAV.Poincare.Torsion ===
section
/-!
# Counting torsion

An elementary saturation lemma. Suppose `f : A → B` has finite kernel, multiplication
by n is surjective on A, and B[n] is finite of size at most that of A[n]. Then `range f`
contains all the n-power torsion of B.
-/


namespace SAV

open Function

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma card_ker_comp (f : A →+ B) (g : B →+ C) (hf : Surjective f) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card g.ker := by
  change Nat.card (g.ker.comap f) = _
  rw [← AddSubgroup.relIndex_bot_left,
    ← AddSubgroup.relIndex_mul_relIndex _ _ _ bot_le (f.ker_le_comap g.ker),
    AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_ker,
    AddSubgroup.map_comap_eq_self_of_surjective hf]


/-- Passing to the quotient by a finite subgroup preserves the torsion number,
in n-divisible groups. -/
lemma card_torsion_eq (f : A →+ B) (hf : Surjective f) (hker : Finite f.ker)
    {n : ℕ} (hn : Surjective (n • · : A → A)) :
    Nat.card (AddMonoidHom.ker (nsmulAddMonoidHom (α := B) (n))) = Nat.card (AddMonoidHom.ker (nsmulAddMonoidHom (α := A) (n))) := by
  have h : (nsmulAddMonoidHom n).comp f = f.comp (nsmulAddMonoidHom n) :=
    AddMonoidHom.ext fun x ↦ (map_nsmul f n x).symm
  apply mul_left_cancel₀ (show Nat.card f.ker ≠ 0 from Nat.card_pos.ne')
  rw [← card_ker_comp f _ hf, h, card_ker_comp _ f hn, mul_comm]

/-- Saturation criterion via counting torsion. -/
lemma pow_torsion_le_range (f : A →+ B) (hker : Finite f.ker)
    {n : ℕ} (hn : Surjective (n • · : A → A))
    (hfin : Finite (AddMonoidHom.ker (nsmulAddMonoidHom (α := B) (n)))) (h : Nat.card (AddMonoidHom.ker (nsmulAddMonoidHom (α := B) (n))) ≤ Nat.card (AddMonoidHom.ker (nsmulAddMonoidHom (α := A) (n))))
    (m : ℕ) : (AddMonoidHom.ker (nsmulAddMonoidHom (α := B) (n ^ m))) ≤ f.range := by
  have h₁ : (AddMonoidHom.ker (nsmulAddMonoidHom (α := B) (n))) ≤ f.range := by
    rw [← card_torsion_eq _ f.rangeRestrict_surjective (by rwa [f.ker_rangeRestrict]) hn] at h
    let i : (AddMonoidHom.ker (nsmulAddMonoidHom (α := f.range) (n))) → (AddMonoidHom.ker (nsmulAddMonoidHom (α := B) (n))) := fun b ↦
      ⟨b.val.val, congrArg Subtype.val (show n • b.val = 0 from b.property)⟩
    have hi : Injective i := by
      intro _ _ heq
      exact Subtype.ext (Subtype.ext (congrArg (fun z : (AddMonoidHom.ker (nsmulAddMonoidHom (α := B) (n))) ↦ z.val) heq))
    intro b hb
    obtain ⟨x, hx⟩ := (hi.bijective_of_nat_card_le h).surjective ⟨b, hb⟩
    have heq : x.val.val = b := congrArg Subtype.val hx
    exact heq ▸ x.val.property
  induction m with
  | zero =>
    intro b hb
    rw [show b = 0 by simpa using (show (n ^ 0) • b = 0 from hb)]
    exact f.range.zero_mem
  | succ m ih =>
    intro b hb
    change (n ^ m.succ) • b = 0 at hb
    rw [pow_succ, mul_smul] at hb
    obtain ⟨a, ha⟩ := ih hb
    obtain ⟨x, rfl⟩ := hn a
    have : n • (b - f x) = 0 := by rw [smul_sub, ← map_nsmul, ha, sub_self]
    rw [← sub_add_cancel b (f x)]
    exact f.range.add_mem (h₁ this) ⟨x, rfl⟩

lemma pow_torsion_le_sup_ker (f : A →+ B) {H : AddSubgroup A}
    (hker : Finite ↥(H ⊓ f.ker)) {n : ℕ} (hn : Surjective (n • · : H → H))
    (hfin : Finite (AddMonoidHom.ker (nsmulAddMonoidHom (α := f.range) (n)))) (h : Nat.card (AddMonoidHom.ker (nsmulAddMonoidHom (α := f.range) (n))) ≤ Nat.card (AddMonoidHom.ker (nsmulAddMonoidHom (α := H) (n))))
    (m : ℕ) : (AddMonoidHom.ker (nsmulAddMonoidHom (α := A) (n ^ m))) ≤ H ⊔ f.ker := by
  let g := f.rangeRestrict.comp H.subtype
  have hg : Finite g.ker := by
    let i : g.ker → ↥(H ⊓ f.ker) := fun x ↦
      ⟨x.1.1, x.1.2, congrArg Subtype.val (show g x.1 = 0 from x.2)⟩
    exact Finite.of_injective i fun _ _ e ↦ Subtype.ext (Subtype.ext
      (congrArg (fun z : ↥(H ⊓ f.ker) ↦ z.val) e))
  intro x hx
  have : (n ^ m) • f.rangeRestrict x = 0 := by
    rw [← map_nsmul, show (n ^ m) • x = 0 from hx, map_zero]
  obtain ⟨y, hy⟩ := pow_torsion_le_range g hg hn hfin h m this
  refine AddSubgroup.mem_sup.mpr ⟨y.val, y.property, x - y.val, ?_, add_sub_cancel _ _⟩
  change f (x - y.val) = 0
  rw [map_sub, show f y.val = f x from congrArg Subtype.val hy, sub_self]

lemma sup_eq_top_of_divisible (hdiv : ∀ n : ℕ, 0 < n → Surjective (n • · : A → A))
    {H K L : AddSubgroup A} (h : H ⊔ K = ⊤) (hL : L.relIndex K ≠ 0) :
    H ⊔ L = ⊤ := by
  refine top_unique (fun x _ ↦ ?_)
  obtain ⟨y, rfl⟩ := hdiv _ (Nat.pos_of_ne_zero hL) x
  obtain ⟨z, hz, w, hw, rfl⟩ := AddSubgroup.mem_sup.mp
    (show y ∈ H ⊔ K from h.symm ▸ AddSubgroup.mem_top y)
  exact AddSubgroup.mem_sup.mpr ⟨_, H.nsmul_mem hz (L.relIndex K), _,
    L.nsmul_relIndex_mem hw, (smul_add _ _ _).symm⟩

/-- Equivariant projections for two complementary subgroups up to isogeny. -/
lemma exists_projections {H K : AddSubgroup A} (hsup : H ⊔ K = ⊤)
    (hinf : Finite ↥(H ⊓ K)) :
    ∃ (f : A →+ H) (g : A →+ K) (n : ℕ), 0 < n ∧
      (∀ x, (f x).val + (g x).val = n • x) ∧
      ∀ (a : A →+ A) (b : H →+ H) (c : K →+ K),
        (∀ y, (b y).val = a y.val) → (∀ z, (c z).val = a z.val) →
        ∀ x, f (a x) = b (f x) ∧ g (a x) = c (g x) := by
  let n := Nat.card ↥(H ⊓ K)
  let s := H.subtype.coprod K.subtype
  have hs : Surjective s := by
    intro x
    have hx : x ∈ H ⊔ K := hsup.symm ▸ AddSubgroup.mem_top x
    obtain ⟨y, hy, z, hz, e⟩ := AddSubgroup.mem_sup.mp hx
    exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), e⟩
  have hk : s.ker ≤ (AddMonoidHom.ker (nsmulAddMonoidHom (α := H × K) (n))) := by
    rintro ⟨y, z⟩ e
    have hz : z.val = -y.val := eq_neg_of_add_eq_zero_right e
    have hy : y.val ∈ H ⊓ K := ⟨y.property, by simpa [hz] using z.property⟩
    have hny : n • y.val = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((H ⊓ K).addOrderOf_dvd_natCard hy)
    change n • (y, z) = 0
    refine Prod.ext (Subtype.ext hny) (Subtype.ext ?_)
    change n • z.val = 0
    rw [hz, smul_neg, hny, neg_zero]
  let t := s.liftOfSurjective hs ⟨_, hk⟩
  have ht (p : H × K) : t (s p) = n • p := AddMonoidHom.liftOfRightInverse_comp_apply ..
  refine ⟨(AddMonoidHom.fst _ _).comp t, (AddMonoidHom.snd _ _).comp t,
    n, Nat.card_pos, ?_, ?_⟩
  · intro x
    obtain ⟨p, rfl⟩ := hs x
    change s (t (s p)) = _
    rw [ht, map_nsmul]
  · intro a b c hb hc x
    have : t (a x) = b.prodMap c (t x) := by
      obtain ⟨p, rfl⟩ := hs x
      have : a (s p) = s (b.prodMap c p) := by
        change a (p.1.val + p.2.val) = (b p.1).val + (c p.2).val
        rw [map_add, hb, hc]
      rw [this, ht, ht, map_nsmul]
    exact Prod.ext_iff.mp this

end SAV
end
-- === END OAI.NumberTheory.ShaAV.Poincare.Torsion ===

-- === BEGIN OAI.NumberTheory.ShaAV.Polar.Minor ===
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
-- === END OAI.NumberTheory.ShaAV.Polar.Minor ===

-- === BEGIN OAI.NumberTheory.ShaAV.Torus.Basic ===
section
/-!
# Torus torsion

We use real circle coordinates for interpolation and the finite grids.
-/

noncomputable section

namespace SAV

abbrev Torus (g : ℕ) := Fin (2 * g) → AddCircle (1 : ℝ)

namespace Torus

variable {g : ℕ}

theorem small_root (n : ℕ) (hn : 0 < n) (x : Torus g) :
    ∃ y : Torus g, n • y = x ∧ ‖y‖ < 1 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  choose z hz he using fun i => AddCircle.eq_coe_Ico (x i)
  refine ⟨fun i => ↑(z i / n), ?_, ?_⟩
  · funext i
    rw [Pi.smul_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne', he]
  · rw [pi_norm_lt_iff (by positivity)]
    intro i
    refine QuotientAddGroup.norm_mk_le_norm.trans_lt ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hz i).1 hn'.le)]
    exact div_lt_div_of_pos_right (hz i).2 hn'

theorem dense_torsion (g : ℕ) (ℓ : ℕ) (h : 1 < ℓ) :
    Dense {x : Torus g | ∃ k : ℕ, (ℓ ^ k) • x = 0} := by
  apply Metric.dense_iff.mpr
  intro x r hr
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/r) (show 1 < (ℓ : ℝ) by exact_mod_cast h)
  have hp : 0 < ℓ ^ k := pow_pos (by omega) _
  obtain ⟨y,hy,hy'⟩ := small_root _ hp ((ℓ ^ k) • x)
  refine ⟨x - y, ?_, k, by rw [smul_sub, hy, sub_self]⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, sub_sub_cancel]
  apply hy'.trans
  rw [div_lt_comm₀ (by positivity) hr, Nat.cast_pow]
  exact hk

variable {A : Type*} [AddCommGroup A]

theorem nsmul_surjective (e : A ≃+ Torus g) (n : ℕ) (hn : 0 < n) :
    Function.Surjective fun x : A => n • x := by
  intro x
  obtain ⟨y,hy,_⟩ := small_root n hn (e x)
  exact ⟨e.symm y, e.injective <| by rw [map_nsmul, e.apply_symm_apply, hy]⟩

theorem pos_iff (e : A ≃+ Torus g) : 0 < g ↔ Nontrivial A := by
  constructor
  · intro h
    haveI : Nonempty (Fin (2*g)) := Fin.pos_iff_nonempty.mp (by omega)
    haveI : Nontrivial (AddCircle (1 : ℝ)) := (ZMod.toAddCircle_injective 2).nontrivial
    exact e.symm.injective.nontrivial
  · intro h
    obtain ⟨x,y,hxy⟩ := exists_pair_ne A
    by_contra! hz
    exact hxy <| e.injective <| funext fun i => by have := i.isLt; omega

def torsionEquiv (e : A ≃+ Torus g) (n : ℕ) (hn : 0 < n) :
    ((nsmulAddMonoidHom (α := A) n).ker) ≃+ (Fin (2*g) → ZMod n) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let f : (Fin (2*g) → ZMod n) →+ Torus g :=
    AddMonoidHom.pi fun i => ZMod.toAddCircle.comp (Pi.evalAddMonoidHom _ i)
  have hf z : n • f z = 0 := by
    have : n • z = 0 := by
      funext i
      simp [nsmul_eq_mul]
    rw [← map_nsmul, this, map_zero]
  refine AddEquiv.symm (AddEquiv.ofBijective
    ((e.symm.toAddMonoidHom.comp f).codRestrict _ ?_) ⟨?_,?_⟩)
  · intro z
    change n • e.symm (f z) = 0
    rw [← map_nsmul, hf, map_zero]
  · intro x y he
    have he' : f x = f y := e.symm.injective (congr_arg Subtype.val he)
    funext i
    exact ZMod.toAddCircle_injective _ (congr_fun he' i)
  · rintro ⟨x,hx⟩
    change n • x = 0 at hx
    have he : n • e x = 0 := by rw [← map_nsmul, hx, map_zero]
    choose z _ hz using fun i => (AddCircle.nsmul_eq_zero_iff hn (u := e x i)).mp (congr_fun he i)
    refine ⟨fun i => z i, Subtype.ext ?_⟩
    change e.symm (f _) = x
    rw [e.symm_apply_eq]
    funext i
    change ZMod.toAddCircle (z i : ZMod n) = _
    rw [ZMod.toAddCircle_natCast]
    simpa only [mul_one] using hz i

end Torus

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Torus.Basic ===

-- === BEGIN OAI.NumberTheory.RankCircuits.EC.Extend ===
section
/-!
# Extending embeddings

A little field theory over countable subfields of the complex numbers.
Includes extension of places via embeddings in ℂ and Cp.
-/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Cardinal

private lemma dense_le {X Y : Type} [MetricSpace Y] {f : X → Y}
    (hf : DenseRange f) (h : #X ≤ 𝔠) : #Y ≤ 𝔠 := by
  choose s hs using show ∀ y, ∃ s : ℕ → X, Filter.Tendsto (f ∘ s) Filter.atTop (nhds y) from by
    intro y
    obtain ⟨t,tin,ht⟩ := mem_closure_iff_seq_limit.mp (hf y)
    choose s hs using tin
    exact ⟨s,by rwa [show f ∘ s = t from funext hs]⟩
  have hi : Function.Injective s :=
    fun y z e => tendsto_nhds_unique (hs y) (e.symm ▸ hs z)
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right h).trans continuum_power_aleph0.le

lemma mk_Cp (p : Nat.Primes) : #(Cp p) = 𝔠 := by
  refine le_antisymm (dense_le (X:=PadicAlgCl p.val)
    UniformSpace.Completion.denseRange_coe ?_)
    (continuum_le_cardinal_of_nontriviallyNormedField _)
  exact (Algebra.IsAlgebraic.cardinalMk_le_max (Padic p.val) _).trans (max_le
    (dense_le (Padic.denseRange_ratCast p.val)
      (mk_le_aleph0.trans aleph0_lt_continuum.le)) aleph0_lt_continuum.le)

variable {K L M : Type}
  [Field L] [IsAlgClosed L]
  [Field M] [IsAlgClosed M]

/-- Extend a pair of embeddings of a countable ring in algebraically
closed fields of continuum cardinality, by transcendence bases. -/
lemma extend_pair_inj [CommRing K] [Nontrivial K] [Countable K]
    (i : K →+* L) (j : K →+* M)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hL : #L = 𝔠) (hM : #M = 𝔠) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  let := i.toAlgebra
  let := j.toAlgebra
  let := (faithfulSMul_iff_algebraMap_injective K L).mpr hi
  let := (faithfulSMul_iff_algebraMap_injective K M).mpr hj
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis K M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := by
    apply Cardinal.eq.mp
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ hs mk_le_aleph0 (by rw [hL]; exact aleph0_lt_continuum),
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ ht mk_le_aleph0 (by rw [hM]; exact aleph0_lt_continuum), hL,hM]
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap K _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

variable [Field K] [Countable K]

lemma extend_pair (i : K →+* ℂ) (j : K →+* ℂ) :
    ∃ g : ℂ ≃+* ℂ, ∀ x, g (i x) = j x :=
  extend_pair_inj i j i.injective j.injective mk_complex mk_complex

lemma extend_pair_Cp {p} (i : K →+* ℂ) (j : K →+* Cp p) :
    ∃ g : ℂ ≃+* Cp p, ∀ x, g (i x) = j x :=
  extend_pair_inj i j i.injective j.injective mk_complex (mk_Cp _)

instance (p) : Nonempty (ℂ ≃+* Cp p) :=
  (extend_pair_Cp (algebraMap ℚ ℂ) (algebraMap ℚ (Cp p))).nonempty

open Polynomial IntermediateField in
lemma exists_of_fixed (i : K →+* ℂ) {z : ℂ}
    (h : ∀ g : ℂ ≃+* ℂ, (∀ x, g (i x) = i x) → g z = z) :
    ∃ x, i x = z := by
  let := i.toAlgebra
  let := i.charZero
  have hz : IsAlgebraic K z := by
    by_contra e
    have e' : Transcendental K (z+1) :=
      fun ha => e (by simpa using ha.sub isAlgebraic_one)
    let : Countable K[X] := mk_le_aleph0_iff.mp
      (Polynomial.cardinalMk_le_max.trans (max_le mk_le_aleph0 le_rfl))
    obtain ⟨g,hg⟩ := extend_pair_inj
      (aeval (R:=K) z).toRingHom (aeval (R:=K) (z+1)).toRingHom
      (transcendental_iff_injective.mp e) (transcendental_iff_injective.mp e')
      mk_complex mk_complex
    have hx := h g (fun x => by simpa using! hg (C x))
    simpa [hx] using hg X
  let := adjoin.finiteDimensional hz.isIntegral
  let : Countable K⟮z⟯ := mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max K _).trans (max_le mk_le_aleph0 le_rfl))
  have e : K⟮z⟯ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff, ← AlgHom.card _ _ ℂ, Fintype.card_eq_one_iff]
    refine ⟨K⟮z⟯.val, fun j => adjoin_algHom_ext _ ?_⟩
    intro u hu
    obtain rfl : z = u := (Set.mem_singleton_iff.mp hu).symm
    obtain ⟨g,hg⟩ := extend_pair K⟮z⟯.val.toRingHom j.toRingHom
    exact (hg _).symm.trans (h g fun x => (hg (algebraMap K _ x)).trans (j.commutes x))
  exact (e ▸ mem_adjoin_simple_self _ _ : z ∈ (⊥ : IntermediateField K ℂ))

end OAI.NumberTheory.RankCircuits.EC
end
end
-- === END OAI.NumberTheory.RankCircuits.EC.Extend ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Full ===
section

namespace SAV.PV

/-- Every section of O(d) for d ≥ 0 is given by a degree d form, phrased locally
in coordinate trivializations. This is the saturation property of projective
normality; no normality assumption on X. -/
def Full (X : PV) : Prop :=
  ∀ (d : ℕ) (f : X → ℂ),
    (∀ x i, X.var i x ≠ 0 → X.RegAt x (f / X.var i ^ d)) →
      f ∈ X.forms d

end SAV.PV
end
-- === END OAI.NumberTheory.ShaAV.Line.Full ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Coord ===
section
/-! # Normalized coordinates -/

noncomputable section

theorem pv_mv_eval_smul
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

theorem Normalized.ne_zero (h : Normalized u) : u ≠ 0 := by
  rintro rfl
  obtain ⟨i, hi, -⟩ := h
  exact zero_ne_one hi

theorem Normalized.unique {i j : ι}
    (h : u i = 1 ∧ ∀ k < i, u k = 0)
    (k : u j = 1 ∧ ∀ k < j, u k = 0) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'

  · exact (one_ne_zero (h.1.symm.trans (k.2 _ h'))).elim
  · exact h'
  · exact (one_ne_zero (k.1.symm.trans (h.2 _ h'))).elim

theorem Normalized.ext (h : Normalized u) (k : Normalized v)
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

@[simp] theorem coord_lead (x : X) : X.coord x (X.lead x) = 1 :=
  (X.normalized x).choose_spec.1

theorem coord_before (x : X) {i : X.ι} (h : i < X.lead x) : X.coord x i = 0 :=
  (X.normalized x).choose_spec.2 i h

theorem ext {x y : X}
    (e : ∀ i j, X.coord x i * X.coord y j = X.coord x j * X.coord y i) : x = y :=
  X.coord_injective ((X.normalized x).ext (X.normalized y) e)
end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.PV.Coord ===

-- === BEGIN OAI.NumberTheory.ShaAV.Smooth.Tangent ===
section
/-!
# Tangent spaces

We model a projective tangent space concretely by vectors in an affine coordinate
hyperplane annihilating the derivatives of all homogeneous vanishing polynomials.
-/

noncomputable section

namespace SAV

section Differential

variable {σ : Type*} [Fintype σ]
open MvPolynomial

/-- Differential of a polynomial at a point. -/
def dPol (f : MvPolynomial σ ℂ) (z : σ → ℂ) : (σ → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ i, v i * eval z (pderiv i f)
  map_add' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by simp [mul_assoc, Finset.mul_sum]

theorem dPol_apply (f : MvPolynomial σ ℂ) (z v : σ → ℂ) :
    dPol f z v = ∑ i, v i * eval z (pderiv i f) := rfl

end Differential

namespace PV

/-- Tangent vectors in chart `i`. Use when `X.coord x i ≠ 0`. -/
def tangent (X : PV) (x : X) (i : X.ι) : Submodule ℂ (X.ι → ℂ) where
  carrier := {v | v i = 0 ∧ ∀ (d : ℕ) (f : MvPolynomial X.ι ℂ),
    f.IsHomogeneous d → (∀ y, f.eval (X.coord y) = 0) → dPol f (X.coord x) v = 0}
  zero_mem' := (by simp); add_mem' := by
    rintro a b ⟨ai, ha⟩ ⟨bi, hb⟩
    refine ⟨by simp [ai, bi], fun d f hf hv => ?_⟩
    rw [map_add, ha d f hf hv, hb d f hf hv, zero_add]
  smul_mem' := by
    rintro c a ⟨ai, ha⟩
    refine ⟨by simp [ai], fun d f hf hv => ?_⟩
    rw [map_smul, ha d f hf hv, smul_zero]

theorem mem_tangent (X : PV) {x : X} {i : X.ι} {v : X.ι → ℂ} :
    v ∈ X.tangent x i ↔
      v i = 0 ∧ ∀ (d : ℕ) (f : MvPolynomial X.ι ℂ),
        f.IsHomogeneous d → (∀ y, f.eval (X.coord y) = 0) → dPol f (X.coord x) v = 0 :=
  Iff.rfl

end PV
end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Smooth.Tangent ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Green.Galois ===
section
/-!
# Field theory in ℂ

Extension over a possibly uncountable subfield. For extension over a
countable subfield into Cp see OAI.NumberTheory.RankCircuits.EC.Extend.
-/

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
  exact ⟨fun h x hx => mem_invariants.mpr (fun _ hmem => by rw [Set.mem_singleton_iff.mp hmem]; exact h x hx),
  fun h x hx => mem_invariants.mp (h hx) g (Set.mem_singleton g)⟩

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
-- === END OAI.NumberTheory.ShaFiniteness.Green.Galois ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Forms ===
section
/-! # Forms on a projective algebraic set -/

noncomputable section

namespace SAV.PV

open MvPolynomial hiding X

variable (X : PV) {d e : ℕ} {f g : X → ℂ}

/-- Coordinates on the i-th affine open. -/
def aff (x : X) (i j : X.ι) : ℂ := X.coord x j / X.coord x i

theorem exists_smul_normalized {ι : Type} [Fintype ι] [LinearOrder ι]
    {u : ι → ℂ} (hne : u ≠ 0) :
    ∃ (v : ι → ℂ) (c : ℂ), Normalized v ∧ u = c • v := by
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
    rw [pv_mv_eval_smul hP] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hc)
  exact ⟨x,c,rfl⟩

theorem ev_apply (p : MvPolynomial X.ι ℂ) (x : X) :
    X.ev p x = p.eval (X.coord x) := by
  rw [ev, AlgHom.pi_apply, aeval_eq_eval]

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
  rw [forms, homogeneousSubmodule_zero, Submodule.map_one]

theorem forms_one : X.forms 1 = Submodule.span ℂ (Set.range X.var) := by
  rw [forms, homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
    ← Set.range_comp]
  exact congrArg (fun v : X.ι → X → ℂ => Submodule.span ℂ (Set.range v)) (funext X.ev_X)

theorem const_mem (c : ℂ) : (fun _ => c) ∈ X.forms 0 := by
  rw [forms_zero]
  exact Submodule.mem_one.mpr ⟨c,rfl⟩

theorem one_mem : 1 ∈ X.forms 0 := X.const_mem 1

theorem forms_pow (n : ℕ) : X.forms 1 ^ n = X.forms n := by
  rw [forms, ← Submodule.map_pow, homogeneousSubmodule_one_pow]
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
-- === END OAI.NumberTheory.ShaAV.PV.Forms ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Homogeneous ===
section
/-!
# Homogeneity of the vanishing ideal
-/

noncomputable section
namespace SAV.PV
open MvPolynomial hiding X

variable {X : PV} {P : MvPolynomial X.ι ℂ}

theorem mem_I_cone :
    P ∈ X.I ↔ ∀ (x : X) (c : ℂ), P.eval (c • X.coord x) = 0 := by
  simp [I, RingHom.mem_ker]

theorem ev_eq_zero_of_mem_I (h : P ∈ X.I) : X.ev P = 0 := by
  funext x
  change aeval _ P = 0
  rw [aeval_eq_eval]
  simpa using mem_I_cone.mp h x 1

theorem mem_I_homogeneous {d : ℕ} (hp : P.IsHomogeneous d) :
    P ∈ X.I ↔ X.ev P = 0 := by
  refine ⟨ev_eq_zero_of_mem_I, fun h => mem_I_cone.mpr fun x c => ?_⟩
  rw [pv_mv_eval_smul hp, ← aeval_eq_eval]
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
        pv_mv_eval_smul (homogeneousComponent_isHomogeneous i P), mul_comm]
  have hd' : d < P.totalDegree+1 := by omega
  have hH := congrArg (fun q : Polynomial ℂ => q.coeff d) H
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hH
  have hsum : ∑ c ∈ Finset.range (P.totalDegree + 1),
      (if c = d then eval (X.coord x) (homogeneousComponent c P) else 0) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) hH
    change (if c = d then eval (X.coord x) (homogeneousComponent c P) else 0) =
      (Polynomial.monomial c (eval (X.coord x) (homogeneousComponent c P))).coeff d
    rw [Polynomial.coeff_monomial]; by_cases hcd : c = d <;> simp [hcd]
  simpa [hd'] using hsum

end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.PV.Homogeneous ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Product ===
section
/-! # Segre product -/

noncomputable section

namespace SAV.PV

open MvPolynomial hiding X

variable (X Y : PV)

abbrev segre (z : X × Y) : Lex (X.ι × Y.ι) → ℂ :=
  fun i => X.coord z.1 (ofLex i).1 * Y.coord z.2 (ofLex i).2

theorem segre_top (z : X × Y) :
    X.segre Y z (toLex (X.lead z.1, Y.lead z.2)) = 1 ∧
    ∀ j < toLex (X.lead z.1, Y.lead z.2), X.segre Y z j = 0 := by
  refine ⟨by simp [segre], fun j h => ?_⟩
  rcases (Prod.Lex.toLex_lt_toLex (x := ofLex j)).mp h with h | h
  · exact mul_eq_zero_of_left (X.coord_before z.1 h) _
  · exact mul_eq_zero_of_right _ (Y.coord_before z.2 h.2)

theorem segre_inj : Function.Injective (X.segre Y) := by
  intro z w h
  have hz := X.segre_top Y z
  rw [h] at hz
  have hi := toLex.injective (Normalized.unique hz (X.segre_top Y w))
  obtain ⟨h1,h2⟩ := Prod.mk.inj hi
  refine Prod.ext (X.coord_injective (funext fun i => ?_)) (Y.coord_injective (funext fun j => ?_))
  · have e : Y.coord w.2 (Y.lead z.2) = 1 := h2 ▸ Y.coord_lead _
    simpa [segre,e] using congrFun h (toLex (i, Y.lead z.2))
  · have e : X.coord w.1 (X.lead z.1) = 1 := h1 ▸ X.coord_lead _
    simpa [segre,e] using congrFun h (toLex (X.lead z.1, j))


theorem segre_cut {u : Lex (X.ι × Y.ι) → ℂ} (h : Normalized u)
    (k : ∀ (d : ℕ) (P : MvPolynomial _ ℂ), P.IsHomogeneous d →
      (∀ z, P.eval (X.segre Y z) = 0) → P.eval u = 0) :
    ∃ z, X.segre Y z = u := by
  obtain ⟨ij,e,l⟩ := h
  let i := (ofLex ij).1
  let j := (ofLex ij).2
  let a (s : X.ι) := toLex (s,j)
  let b (t : Y.ι) := toLex (i,t)
  obtain ⟨x,hx⟩ : ∃ x, X.coord x = u ∘ a := by
    apply X.cut ⟨i,e,fun s h => l (a s)
      ((Prod.Lex.toLex_lt_toLex (y := (i,j))).mpr (.inl h))⟩
    intro d P hP vanish
    change P.eval (u ∘ a) = 0
    rw [← eval_rename]
    refine k d _ hP.rename_isHomogeneous fun z => ?_
    have e' : X.segre Y z ∘ a = Y.coord z.2 j • X.coord z.1 := funext fun _ => mul_comm _ _
    rw [eval_rename, e', pv_mv_eval_smul hP, vanish, mul_zero]
  obtain ⟨y,hy⟩ : ∃ y, Y.coord y = u ∘ b := by
    apply Y.cut ⟨j,e,fun t h => l (b t)
      ((Prod.Lex.toLex_lt_toLex (y := (i,j))).mpr (.inr ⟨rfl,h⟩))⟩
    intro d P hP vanish
    change P.eval (u ∘ b) = 0
    rw [← eval_rename]
    refine k d _ hP.rename_isHomogeneous fun z => ?_
    have e' : X.segre Y z ∘ b = X.coord z.1 i • Y.coord z.2 := rfl
    rw [eval_rename, e', pv_mv_eval_smul hP, vanish, mul_zero]
  refine ⟨(x,y), funext fun c => ?_⟩
  change X.coord x _ * Y.coord y _ = _
  rw [hx,hy]
  have hc := k _ _
    (((isHomogeneous_X ℂ (a (ofLex c).1)).mul (isHomogeneous_X ℂ (b (ofLex c).2))).sub
      ((isHomogeneous_X ℂ c).mul (isHomogeneous_X ℂ ij))) (by
      intro z
      simp only [map_sub, map_mul, eval_X, sub_eq_zero]
      exact swap _ _ _ _)
  simpa [e, sub_eq_zero] using hc
where
  swap (a b c d : ℂ) : a * b * (c * d) = a * d * (c * b) := by ac_rfl

/-- Segre product. -/
abbrev prod : PV where
  pts := X × Y
  ι := Lex (X.ι × Y.ι)
  coord := X.segre Y
  coord_injective := X.segre_inj Y
  normalized z := ⟨_, X.segre_top Y z⟩
  cut := X.segre_cut Y

theorem prod_coord (z : X × Y) (i : X.ι) (j : Y.ι) :
    (X.prod Y).coord z (toLex (i,j)) = X.coord z.1 i * Y.coord z.2 j := rfl

theorem prod_lead (z : X × Y) :
    (X.prod Y).lead z = toLex (X.lead z.1, Y.lead z.2) :=
  Normalized.unique ((X.prod Y).normalized z).choose_spec (X.segre_top Y z)
end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.PV.Product ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Green.Number ===
section
/-!
# Ambient number fields
-/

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
-- === END OAI.NumberTheory.ShaFiniteness.Green.Number ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Basepoint ===
section
/-!
# Basepoint ideals on a classical projective variety

We use a projective Nullstellensatz in the ring of forms.  We take forms in
the concrete sense of polynomial functions on normalized points; their
degree is a predicate rather than part of the function type.
-/


open MvPolynomial Filter

namespace SAV.PV

variable (X : PV) (R : ℕ → Submodule ℂ (X → ℂ))

/-- Homogeneous ideal lifted to the ambient polynomial ring. -/
private noncomputable def liftIdeal : Ideal (MvPolynomial X.ι ℂ) :=
  Ideal.span {P | ∃ n, IsHomogeneous P n ∧ X.ev P ∈ R n}

private theorem of_mem_liftIdeal
    (hmul : ∀ m n, R m * X.forms n ≤ R (m + n))
    {d : ℕ} {P : MvPolynomial X.ι ℂ} (hP : IsHomogeneous P d)
    (h : P ∈ liftIdeal X R) : X.ev P ∈ R d := by
  rw [← homogeneousComponent_eq_self hP]
  clear hP
  unfold liftIdeal Ideal.span at h
  induction h using Submodule.closure_induction with
  | zero => simp
  | add _ _ _ _ h k =>
      rw [map_add, map_add]
      exact (R d).add_mem h k
  | smul_mem A B h =>
      obtain ⟨m, hB, h⟩ := h
      rw [smul_eq_mul, mul_comm, ← sum_homogeneousComponent A, Finset.mul_sum, map_sum, map_sum]
      apply Submodule.sum_mem
      intro n _
      have hA := homogeneousComponent_isHomogeneous n A
      rw [homogeneousComponent_of_mem (hB.mul hA)]
      split
      · subst d
        rw [map_mul]
        exact hmul m n (Submodule.mul_mem_mul h ⟨_, hA, rfl⟩)
      · simp

private theorem radical_liftIdeal
    {d : ℕ} (hd : 0 < d) {P : MvPolynomial X.ι ℂ} (hP : IsHomogeneous P d)
    (hbase : ∀ x, X.ev P x ≠ 0 → ∃ m g, g ∈ R m ∧ g ∈ X.forms m ∧ g x ≠ 0) :
    P ∈ (liftIdeal X R).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  intro u hu
  rw [aeval_eq_eval]
  by_cases hz : u = 0
  · subst u
    simpa [zero_pow hd.ne'] using pv_mv_eval_smul hP 0 0
  have hub {m : ℕ} {Q : MvPolynomial X.ι ℂ} (hQ : IsHomogeneous Q m)
      (h : X.ev Q ∈ R m) : eval u Q = 0 := by
    rw [← aeval_eq_eval]
    exact hu Q (Ideal.subset_span ⟨_, hQ, h⟩)
  obtain ⟨x, c, hx⟩ : ∃ (x : X) (c : ℂ), u = c • X.coord x := by
    apply X.cut_smul hz
    intro m Q hQ h
    apply hub hQ
    have he : X.ev Q = 0 := funext fun y ↦ by rw [ev_apply, h]; rfl
    rw [he]
    exact (R m).zero_mem
  rw [hx, pv_mv_eval_smul hP]
  by_contra hn
  have hnx : X.ev P x ≠ 0 := by
    rw [ev_apply]
    exact (mul_ne_zero_iff.mp hn).2
  obtain ⟨m, _, h, hform, hne⟩ := hbase x hnx
  obtain ⟨Q, hQ, rfl⟩ := X.mem_forms.mp hform
  have hc : c ≠ 0 := by
    rintro rfl
    exact hz (by simpa using hx)
  have hzQ := hub hQ h
  rw [hx, pv_mv_eval_smul hQ] at hzQ
  rw [ev_apply] at hne
  exact mul_ne_zero (pow_ne_zero _ hc) hne hzQ

private theorem eventually_radical_pow :
    ∀ᶠ k : ℕ in atTop, (liftIdeal X R).radical ^ k ≤ liftIdeal X R := by
  obtain ⟨n, hn⟩ := (liftIdeal X R).exists_radical_pow_le_of_fg
    (IsNoetherian.noetherian _)
  exact (eventually_ge_atTop n).mono fun _ h ↦ (Ideal.pow_le_pow_right h).trans hn

/-- In a graded module of scalar functions over forms, membership of a
positive-degree form up to taking powers can be checked by basepoints. -/
theorem eventually_pow_mem
    (hmul : ∀ m n, R m * X.forms n ≤ R (m + n))
    {d : ℕ} (hd : 0 < d) {f : X → ℂ} (hf : f ∈ X.forms d)
    (hbase : ∀ x, f x ≠ 0 → ∃ m g, g ∈ R m ∧ g ∈ X.forms m ∧ g x ≠ 0) :
    ∀ᶠ k : ℕ in atTop, f ^ k ∈ R (d * k) := by
  obtain ⟨P, hP, rfl⟩ := X.mem_forms.mp hf
  have h := radical_liftIdeal X R hd hP hbase
  refine (eventually_radical_pow X R).mono fun k hk ↦ ?_
  rw [← map_pow]
  exact of_mem_liftIdeal X R hmul (hP.pow k) (hk (Ideal.pow_mem_pow h k))

/-- If there are no basepoints, the graded module contains all forms in
sufficiently high degrees. -/
theorem eventually_forms_le
    (hmul : ∀ m n, R m * X.forms n ≤ R (m + n))
    (hbase : ∀ x, ∃ m g, g ∈ R m ∧ g ∈ X.forms m ∧ g x ≠ 0) :
    ∀ᶠ k : ℕ in atTop, X.forms k ≤ R k := by
  have h : ∀ k : ℕ, ∀ P ∈ homogeneousSubmodule X.ι ℂ 1 ^ k,
      P ∈ (liftIdeal X R).radical ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, pow_succ]
        intro P hP
        refine Submodule.mul_induction_on hP ?_ (fun _ _ ↦ Ideal.add_mem _)
        intro A hA B hB
        exact Ideal.mul_mem_mul (ih A hA)
          (radical_liftIdeal X R Nat.one_pos hB fun x _ ↦ hbase x)
  simp only [homogeneousSubmodule_one_pow] at h
  refine (eventually_radical_pow X R).mono ?_
  rintro k hk _ ⟨P, hP, rfl⟩
  exact of_mem_liftIdeal X R hmul hP (hk (h k P hP))

/-- A basepoint-free vector space of forms generates sufficiently high degrees. -/
theorem eventually_mul_forms_eq
    {d : ℕ} (V : Submodule ℂ (X → ℂ)) (hV : V ≤ X.forms d)
    (hbase : ∀ x, ∃ f ∈ V, f x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, V * X.forms n = X.forms (d + n) := by
  let J := fun k ↦ if d ≤ k then V * X.forms (k - d) else 0
  have h : ∀ᶠ k : ℕ in atTop, X.forms k ≤ J k := by
    apply X.eventually_forms_le J
    · intro m n
      by_cases h : d ≤ m
      · have h' : d ≤ m + n := by omega
        simp only [J, if_pos h, if_pos h', mul_assoc, forms_mul,
          show m + n - d = m - d + n by omega, le_refl]
      · simp [J, h]
    · intro x
      obtain ⟨f, hf, hfx⟩ := hbase x
      exact ⟨d, f, by simpa [J, forms_zero] using hf, hV hf, hfx⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  refine (eventually_ge_atTop k).mono fun n hn ↦ le_antisymm ?_ ?_
  · rw [← forms_mul]
    gcongr
  · simpa [J] using hk (d + n) (by omega)

open scoped Pointwise in
theorem eventually_span_eq
    {d : ℕ} (s : Set (X → ℂ)) (hs : ∀ f ∈ s, f ∈ X.forms d)
    (hbase : ∀ x, ∃ f ∈ s, f x ≠ 0) :
    ∀ᶠ n : ℕ in atTop,
      Submodule.span ℂ {h | ∃ f ∈ s, ∃ g ∈ X.forms n, h = f * g} =
      X.forms (d + n) := by
  have hs' : Submodule.span ℂ s ≤ X.forms d :=
    Submodule.span_le.mpr fun f hf ↦ hs f hf
  have hb : ∀ x, ∃ f ∈ Submodule.span ℂ s, f x ≠ 0 := by
    intro x
    obtain ⟨f, hf, hfx⟩ := hbase x
    exact ⟨f, Submodule.subset_span hf, hfx⟩
  refine (X.eventually_mul_forms_eq _ hs' hb).mono ?_
  intro n hn
  have : {h | ∃ f ∈ s, ∃ g ∈ X.forms n, h = f * g} = s * (X.forms n : Set (X → ℂ)) := by
    ext h
    simp only [Set.mem_setOf_eq, Set.mem_mul, SetLike.mem_coe]
    simp [eq_comm]
  rw [this, ← Submodule.span_mul_span, Submodule.span_eq, hn]

end SAV.PV

/-!
### Eventual saturation

Call `f` in degree `d` a candidate if it becomes a form after multiplying
by *any* form of positive degree. Multiplying by the coordinates realizes
candidates inside tuples of forms of degree `d + 1`. Noetherianity forces
bounded generating degrees, so at high degree every candidate already is
a form.
-/

namespace SAV.PV

variable (X : PV)

private def Candidate (d : ℕ) (f : X → ℂ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ g ∈ X.forms m, f * g ∈ X.forms (d + m)

/-- Recover a candidate from a tuple of its coordinate multiples. -/
private noncomputable def readCoeff (d : ℕ) :
    (X.ι → MvPolynomial X.ι ℂ) →+ (X → ℂ) where
  toFun A x := X.ev (homogeneousComponent (d + 1) (A (X.lead x))) x
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- Growing submodules generated by polynomial tables for candidates. -/
private noncomputable def candidateSpan (D : ℕ) :
    Submodule (MvPolynomial X.ι ℂ) (X.ι → MvPolynomial X.ι ℂ) :=
  Submodule.span _ {A | ∃ d ≤ D, ∃ f, Candidate X d f ∧
    ∀ i, IsHomogeneous (A i) (d + 1) ∧ X.ev (A i) = f * X.var i}

private theorem readCoeff_smul (n : ℕ) {d : ℕ} {A : X.ι → MvPolynomial X.ι ℂ}
    {f : X → ℂ}
    (hA : ∀ i, IsHomogeneous (A i) (d + 1) ∧ X.ev (A i) = f * X.var i)
    {m : ℕ} {B : MvPolynomial X.ι ℂ} (hB : IsHomogeneous B m) :
    readCoeff X n (B • A) = if n = d + m then f * X.ev B else 0 := by
  funext x
  have hx : X.var (X.lead x) x = 1 := X.coord_lead x
  change X.ev (homogeneousComponent (n + 1) (B * A (X.lead x))) x = _
  rw [homogeneousComponent_of_mem (hB.mul (hA _).1),
      show m + (d + 1) = d + m + 1 by omega]
  simp only [add_left_inj]
  split
  · rw [map_mul, (hA _).2, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, hx, mul_one, mul_comm]
  · rw [map_zero]

private theorem readCoeff_mem {D n : ℕ} (hn : D < n)
    {A : X.ι → MvPolynomial X.ι ℂ} (h : A ∈ candidateSpan X D) :
    readCoeff X n A ∈ X.forms n := by
  unfold candidateSpan at h
  induction h using Submodule.closure_induction with
  | zero => simp
  | add _ _ _ _ h k =>
      rw [map_add]
      exact Submodule.add_mem _ h k
  | smul_mem B A h =>
      obtain ⟨d, hd, f, hf, hA⟩ := h
      rw [← sum_homogeneousComponent B, Finset.sum_smul, map_sum]
      apply Submodule.sum_mem
      intro m _
      have hB := homogeneousComponent_isHomogeneous m B
      rw [readCoeff_smul X n hA hB]
      split
      · subst n
        exact hf m (by omega) _ ⟨_, hB, rfl⟩
      · exact Submodule.zero_mem _

private theorem eventually_candidate :
    ∀ᶠ n in atTop, ∀ f, Candidate X n f → f ∈ X.forms n := by
  have hm : Monotone (candidateSpan X) := by
    intro d e h
    apply Submodule.span_mono
    rintro A ⟨n, hn, hA⟩
    exact ⟨n, hn.trans h, hA⟩
  obtain ⟨D, hD⟩ : ∃ D, ∀ n, D ≤ n → candidateSpan X D = candidateSpan X n :=
    monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨_, hm⟩
  refine (eventually_gt_atTop D).mono fun n hn f hf ↦ ?_
  have hmultiples (i : X.ι) : ∃ P, IsHomogeneous P (n + 1) ∧ X.ev P = f * X.var i :=
    hf 1 Nat.one_pos _ (X.var_mem i)
  choose A hA using hmultiples
  have hr : readCoeff X n A = f := by
    simpa using readCoeff_smul X n hA (isHomogeneous_one _ _)
  rw [← hr]
  apply readCoeff_mem X hn
  rw [hD n hn.le]
  exact Submodule.subset_span ⟨n, le_rfl, f, hf, hA⟩

private theorem downward {p : ℕ → Prop}
    (he : ∀ᶠ k in atTop, p k)
    (step : ∀ k, (∀ l > k, p l) → p k) : p 0 := by
  obtain ⟨K, h⟩ := eventually_atTop.mp he
  induction K with
  | zero => exact h 0 le_rfl
  | succ K ih => exact ih fun k hk ↦ step k fun l hl ↦ h l (by omega)

/-- A scalar function that locally looks like a form of degree `d`
(with denominators cleared) is indeed a form. -/
def Saturated (d : ℕ) : Prop :=
  ∀ f : X → ℂ,
    (∀ x, ∃ n, ∃ g ∈ X.forms n, g x ≠ 0 ∧ f * g ∈ X.forms (d + n)) →
    f ∈ X.forms d

/-- Sections of sufficiently high degree are forms. Only the local
representation as a ratio of forms is needed. -/
theorem eventually_saturated : ∀ᶠ d in atTop, X.Saturated d := by
  obtain ⟨D, hD⟩ := eventually_atTop.mp (eventually_candidate X)
  refine (eventually_ge_atTop D).mono fun d hd f hf ↦ ?_
  let R (n) := (X.forms (d + n)).comap (LinearMap.mulLeft ℂ f)
  have he : ∀ᶠ n in atTop, X.forms n ≤ R n := by
    apply X.eventually_forms_le R
    · intro m n
      apply Submodule.mul_le.mpr
      intro g hg h hh
      change f * g ∈ X.forms (d + m) at hg
      change f * (g * h) ∈ X.forms (d + (m + n))
      rw [← mul_assoc, ← add_assoc, ← forms_mul]
      exact Submodule.mul_mem_mul hg hh
    · intro x
      obtain ⟨n, g, hg, hx, hfg⟩ := hf x
      exact ⟨n, g, hfg, hg, hx⟩
  have h0 : X.forms 0 ≤ R 0 := by
    apply downward he
    intro n ih g hg
    change f * g ∈ X.forms (d + n)
    apply hD _ (by omega)
    intro m hm h hh
    rw [mul_assoc, add_assoc]
    apply ih (n + m) (by omega)
    rw [← forms_mul]
    exact Submodule.mul_mem_mul hg hh
  simpa using (show f * 1 ∈ X.forms (d + 0) from h0 X.one_mem)

end SAV.PV
end
-- === END OAI.NumberTheory.ShaAV.PV.Basepoint ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Regular ===
section
/-! # Topology and regular functions -/

noncomputable section

namespace SAV.PV

open Filter TopologicalSpace

local instance (priority := low) _regular_top (X : PV) : TopologicalSpace X.pts := X.top

variable (X : PV) {d e : ℕ} {f g : X → ℂ} {x : X}

theorem basic_opens :
    IsTopologicalBasis {s : Set X | ∃ d f, f ∈ X.forms d ∧ s = Function.support f} := by
  apply isTopologicalBasis_of_subbasis_of_finiteInter rfl
  constructor
  · exact ⟨0,1,X.one_mem,Set.ext (by simp)⟩
  · rintro - ⟨d,f,hf,rfl⟩ - ⟨e,g,hg,rfl⟩
    exact ⟨_,_,X.mul_mem hf hg,Set.ext (by simp)⟩

theorem mem_nhds {s : Set X} :
    s ∈ X.nhds x ↔ ∃ d f, f ∈ X.forms d ∧ f x ≠ 0 ∧ Function.support f ⊆ s := by
  constructor
  · intro h
    obtain ⟨_,⟨d,f,hf,rfl⟩,hx,hsub⟩ := X.basic_opens.mem_nhds_iff.mp h
    exact ⟨d,f,hf,hx,hsub⟩
  · rintro ⟨d,f,hf,hx,hsub⟩
    exact X.basic_opens.mem_nhds_iff.mpr ⟨_,⟨d,f,hf,rfl⟩,hx,hsub⟩


theorem basis_nhds {s : Set X} (h : s ∈ X.nhds x) :
    ∃ d f, 0 < d ∧ f ∈ X.forms d ∧ f x ≠ 0 ∧ Function.support f ⊆ s := by
  obtain ⟨d,f,hf,hx,hsub⟩ := X.mem_nhds.mp h
  refine ⟨_, _, Nat.succ_pos d, X.mul_mem hf (X.var_mem (X.lead x)), ?_, ?_⟩
  · simpa [var] using hx
  · intro y hy
    exact hsub ((mul_ne_zero_iff.mp hy).1)

theorem isOpen_support (hf : f ∈ X.forms d) : X.IsOpen (Function.support f) :=
  X.basic_opens.isOpen ⟨_,_,hf,rfl⟩

theorem isClosed_zero (hf : f ∈ X.forms d) : X.IsClosed {x | f x = 0} :=
  ⟨X.isOpen_support hf⟩

theorem eventually_ne_zero (hf : f ∈ X.forms d) (hx : f x ≠ 0) :
    ∀ᶠ y in X.nhds x, f y ≠ 0 :=
  (X.isOpen_support hf).mem_nhds hx

theorem isClosed_iff {s : Set X} :
    X.IsClosed s ↔ ∀ x, (∀ d f, f ∈ X.forms d → (∀ y ∈ s, f y = 0) → f x = 0) → x ∈ s := by
  constructor
  · intro hs x hx
    by_contra hn
    obtain ⟨d,f,hf,hfx,hsub⟩ := X.mem_nhds.mp (hs.isOpen_compl.mem_nhds hn)
    refine hfx (hx d f hf (fun y hy => not_not.mp fun h => ?_))
    exact hsub h hy

  · intro hs
    refine ⟨isOpen_iff_mem_nhds.mpr fun x hn => ?_⟩
    by_contra h
    refine hn (hs x fun d f hf hvan => not_not.mp fun hx => ?_)
    exact h (X.mem_nhds.mpr ⟨d,f,hf,hx,fun y hy hys => hy (hvan y hys)⟩)

namespace RegAt

variable {X}

theorem const (c : ℂ) : X.RegAt x (fun _ => c) :=
  ⟨0,1,X.one_mem,one_ne_zero,by rw [one_mul]; exact X.const_mem _⟩

theorem zero : X.RegAt x 0 := const 0

theorem one : X.RegAt x 1 := const 1

theorem add (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f + g) := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  obtain ⟨e,b,hb,hbx,hbg⟩ := k
  refine ⟨_,_,X.mul_mem ha hb,mul_ne_zero hax hbx, ?_⟩
  rw [mul_add, mul_right_comm a b f, mul_assoc a b g]
  exact Submodule.add_mem _ (X.mul_mem haf hb) (X.mul_mem ha hbg)

theorem neg (h : X.RegAt x f) : X.RegAt x (-f) := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  exact ⟨d,a,ha,hax,by rw [mul_neg]; exact Submodule.neg_mem _ haf⟩

theorem sub (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg


theorem mul (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f * g) := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  obtain ⟨e,b,hb,hbx,hbg⟩ := k
  refine ⟨_,_,X.mul_mem ha hb,mul_ne_zero hax hbx, ?_⟩
  rw [mul_mul_mul_comm]
  exact X.mul_mem haf hbg

theorem pow (h : X.RegAt x f) (n : ℕ) : X.RegAt x (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem eventually (h : X.RegAt x f) : ∀ᶠ y in X.nhds x, X.RegAt y f := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  exact (X.eventually_ne_zero ha hax).mono fun y hy => ⟨d,a,ha,hy,haf⟩

theorem eventually_ne (h : X.RegAt x f) (hx : f x ≠ 0) :
    ∀ᶠ y in X.nhds x, f y ≠ 0 := by
  obtain ⟨_d,a,_ha,hax,haf⟩ := h
  exact (X.eventually_ne_zero haf (mul_ne_zero hax hx)).mono fun y hy =>
    (mul_ne_zero_iff.mp hy).2

end RegAt

theorem regAt_of_fraction {a b : X → ℂ} (ha : a ∈ X.forms d) (hb : b ∈ X.forms d)
    (hx : b x ≠ 0) (h : ∀ᶠ y in X.nhds x, b y * f y = a y) : X.RegAt x f := by

  obtain ⟨e,c,hc,hcx,hsub⟩ := X.mem_nhds.mp h
  refine ⟨_,_,X.mul_mem hc hb, mul_ne_zero hcx hx, ?_⟩
  have eq : c * b * f = c * a := funext fun y => by
    simp only [Pi.mul_apply, mul_assoc]
    by_cases hy : c y = 0
    · rw [hy, zero_mul, zero_mul]
    exact congrArg _ (hsub hy)
  rw [eq]
  exact X.mul_mem hc ha

theorem regAt_div (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) (hx : g x ≠ 0) :
    X.RegAt x (f / g) :=
  X.regAt_of_fraction hf hg hx ((X.eventually_ne_zero hg hx).mono fun _ hy =>
    mul_div_cancel₀ _ hy)

theorem regAt_aff {i : X.ι} (hx : X.coord x i ≠ 0) (j : X.ι) :
    X.RegAt x (fun y => X.aff y i j) :=
  X.regAt_div (X.var_mem j) (X.var_mem i) hx

namespace RegAt

variable {X}

theorem congr (h : X.RegAt x f) (k : f =ᶠ[X.nhds x] g) : X.RegAt x g := by
  obtain ⟨_d,a,ha,hax,haf⟩ := h
  exact X.regAt_of_fraction haf ha hax (k.mono fun y hy => by rw [← hy]; rfl)


theorem inv (h : X.RegAt x f) (hx : f x ≠ 0) : X.RegAt x f⁻¹ := by
  have hev := h.eventually_ne hx
  obtain ⟨_d,a,ha,hax,haf⟩ := h
  refine X.regAt_of_fraction ha haf (mul_ne_zero hax hx) (hev.mono fun y hy => ?_)
  rw [Pi.mul_apply, Pi.inv_apply, mul_assoc, mul_inv_cancel₀ hy, mul_one]

theorem div (h : X.RegAt x f) (k : X.RegAt x g) (hx : g x ≠ 0) : X.RegAt x (f / g) := by
  rw [div_eq_mul_inv]
  exact h.mul (k.inv hx)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → ℂ}
    (h : ∀ i ∈ s, X.RegAt x (f i)) : X.RegAt x (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h i (by simp)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end RegAt

end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.PV.Regular ===

-- === BEGIN OAI.NumberTheory.ShaAV.Polar.FormsDet ===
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
-- === END OAI.NumberTheory.ShaAV.Polar.FormsDet ===

-- === BEGIN OAI.NumberTheory.ShaAV.AV.Basic ===
section
/-!
# Classical abelian varieties in projective coordinates

This file introduces an abelian variety (`AV`) in the setting of classical
projective varieties (`PV`) over the ambient ℂ. We use *all* field
automorphisms over the base; `Defined` expresses that coordinate conjugation
gives a Galois action on points (respecting the group law in the AV case).
-/

noncomputable section

namespace SAV

open OAI.NumberTheory.ShaFiniteness

/-- An irreducible projective variety with a commutative group structure
whose addition and negation are regular. -/
structure AV extends PV where
  [add : AddCommGroup toPV]
  irred : toPV.Irred
  reg_add : PV.Reg (toPV.prod toPV) toPV fun x => x.1 + x.2
  reg_neg : PV.Reg toPV toPV fun x => -x

instance instAVAdd (X : AV) : AddCommGroup X.pts := X.add

instance : Coe AV PV := ⟨AV.toPV⟩
instance : CoeSort AV Type := ⟨fun X => X.pts⟩

namespace PV

variable (X : PV)

open Classical in
/-- Coordinate conjugation; return the input point if the result lies
outside the variety (we use it only when this doesn't happen). -/
def act (g : AutC) (x : X) : X :=
  if h : ∃ y, X.coord y = g ∘ X.coord x then h.choose else x

/-- Stability under `g` and its inverse. -/
structure Stable (g : AutC) : Prop where
  coord_act (x : X) (i : X.ι) : X.coord (X.act g x) i = g (X.coord x i)
  coord_act_inv (x : X) (i : X.ι) : X.coord (X.act g⁻¹ x) i = g⁻¹ (X.coord x i)

def Defined (F : Amb) : Prop :=
  ∀ ⦃g : AutC⦄, Fixes g F → X.Stable g

/-- Rationality of a point. -/
def Rat (F : Amb) (x : X) : Prop :=
  ∀ i, X.coord x i ∈ F

end PV

namespace AV

variable (X : AV)

structure Stable (g : AutC) : Prop extends X.toPV.Stable g where
  act_add (x y : X) : X.act g (x+y) = X.act g x + X.act g y

def Defined (F : Amb) : Prop :=
  ∀ ⦃g : AutC⦄, Fixes g F → X.Stable g

class Algebraic : Prop where
  exists_defined : ∃ F : Amb, NumberField F ∧ X.Defined F

end AV

variable {F K : Amb} {g h : AutC}

namespace PV

variable {X : PV} {x : X}

theorem act_eq {y : X} (h : X.coord y = g ∘ X.coord x) : X.act g x = y := by
  unfold act
  split
  · rename_i e
    exact X.coord_injective (e.choose_spec.trans h.symm)
  · rename_i he
    exact (he ⟨_,h⟩).elim

theorem stable_of_exists
    (h : ∀ x, ∃ y, X.coord y = g ∘ X.coord x)
    (h' : ∀ x, ∃ y, X.coord y = (g⁻¹ : AutC) ∘ X.coord x) : X.Stable g where
  coord_act x i := by obtain ⟨y,e⟩ := h x; rw [act_eq e, e]; rfl
  coord_act_inv x i := by obtain ⟨y,e⟩ := h' x; rw [act_eq e, e]; rfl

theorem defined_of_exists
    (h : ∀ g : AutC, Fixes g F → ∀ x, ∃ y, X.coord y = g ∘ X.coord x) : X.Defined F :=
  fun _ hg => stable_of_exists (h _ hg) (h _ hg.inv)

@[simp] theorem act_one (X : PV) (x : X) : X.act 1 x = x := act_eq rfl

theorem Stable.mul (hg : X.Stable g) (hh : X.Stable h) : X.Stable (g*h) := by
  apply stable_of_exists
  · exact fun x => ⟨X.act g (X.act h x),
      funext fun i => by rw [hg.coord_act, hh.coord_act]; rfl⟩
  · rw [mul_inv_rev]
    exact fun x => ⟨X.act h⁻¹ (X.act g⁻¹ x),
      funext fun i => by rw [hh.coord_act_inv, hg.coord_act_inv]; rfl⟩

theorem Stable.inv (hg : X.Stable g) : X.Stable g⁻¹ :=
  ⟨hg.coord_act_inv, by simpa only [inv_inv] using hg.coord_act⟩

theorem Stable.act_mul (hg : X.Stable g) (hh : X.Stable h) (x : X) :
    X.act (g*h) x = X.act g (X.act h x) :=
  act_eq (funext fun i => by rw [hg.coord_act, hh.coord_act]; rfl)

theorem Stable.act_inv_act (hg : X.Stable g) (x : X) :
    X.act g⁻¹ (X.act g x) = x := by
  rw [← hg.inv.act_mul hg, inv_mul_cancel, act_one]

theorem Stable.act_act_inv (hg : X.Stable g) (x : X) :
    X.act g (X.act g⁻¹ x) = x := by
  rw [← hg.act_mul hg.inv, mul_inv_cancel, act_one]

theorem Stable.bijective (hg : X.Stable g) : Function.Bijective (X.act g) :=
  (Equiv.mk _ _ hg.act_inv_act hg.act_act_inv).bijective

theorem Stable.surjective (hg : X.Stable g) : Function.Surjective (X.act g) :=
  hg.bijective.surjective

theorem Defined.mono (h : X.Defined F) (hFK : F ≤ K) : X.Defined K :=
  fun _ hg => h (hg.mono hFK)

theorem Rat.mono (hx : X.Rat F x) (hFK : F ≤ K) : X.Rat K x :=
  fun i => hFK (hx i)

theorem Rat.act (hx : X.Rat F x) (hg : Fixes g F) : X.act g x = x :=
  act_eq (funext fun i => (hg _ (hx i)).symm)

theorem Defined.rat_iff (h : X.Defined F) : X.Rat F x ↔ ∀ g, Fixes g F → X.act g x = x := by
  refine ⟨fun hx _ hg => hx.act hg, fun hx i => mem_iff_fixed.mpr fun g hg => ?_⟩
  rw [← (h hg).coord_act, hx g hg]

end PV

namespace AV

variable {X : AV}

theorem Stable.act_mul (hg : X.Stable g) (hh : X.Stable h) (x : X) :
    X.act (g*h) x = X.act g (X.act h x) :=
  hg.toStable.act_mul hh.toStable x

theorem Stable.act_zero (hg : X.Stable g) : X.act g 0 = 0 :=
  by exact add_left_cancel (show X.act g 0 + _ = _ from by rw [← hg.act_add, add_zero, add_zero])

def Stable.actEquiv (hg : X.Stable g) : X ≃+ X where
  toFun := X.act g
  invFun := X.act g⁻¹
  left_inv := hg.act_inv_act
  right_inv := hg.act_act_inv
  map_add' := hg.act_add

@[simp] theorem Stable.actEquiv_apply (hg : X.Stable g) (x : X) :
    hg.actEquiv x = X.act g x := rfl

theorem Stable.act_neg (hg : X.Stable g) (x : X) :
    X.act g (-x) = -X.act g x :=
  map_neg hg.actEquiv x

theorem Stable.act_sub (hg : X.Stable g) (x y : X) :
    X.act g (x - y) = X.act g x - X.act g y :=
  map_sub hg.actEquiv x y

theorem Stable.act_nsmul (hg : X.Stable g) (n : ℕ) (x : X) :
    X.act g (n • x) = n • X.act g x :=
  map_nsmul hg.actEquiv n x

theorem Stable.act_zsmul (hg : X.Stable g) (n : ℤ) (x : X) :
    X.act g (n • x) = n • X.act g x :=
  map_zsmul hg.actEquiv n x

theorem Stable.mul (hg : X.Stable g) (hh : X.Stable h) : X.Stable (g*h) :=
  ⟨hg.toStable.mul hh.toStable, fun x y => by
    rw [hg.act_mul hh, hg.act_mul hh, hg.act_mul hh, hh.act_add, hg.act_add]⟩

theorem Stable.inv (hg : X.Stable g) : X.Stable g⁻¹ :=
  ⟨hg.toStable.inv, map_add hg.actEquiv.symm⟩

theorem Defined.mono (h : X.Defined F) (hFK : F ≤ K) : X.Defined K :=
  fun _ hg => h (hg.mono hFK)

theorem Defined.pv (h : X.Defined F) : X.toPV.Defined F :=
  fun _ hg => (h hg).toStable

variable {x y : X}

theorem Defined.rat_iff (h : X.Defined F) :
    X.Rat F x ↔ ∀ g, Fixes g F → X.act g x = x :=
  h.pv.rat_iff

theorem Defined.rat_zero (h : X.Defined F) : X.Rat F 0 :=
  h.rat_iff.mpr fun _ hg => (h hg).act_zero

theorem Defined.rat_add (h : X.Defined F) (hx : X.Rat F x) (hy : X.Rat F y) :
    X.Rat F (x+y) :=
  h.rat_iff.mpr fun _ hg => by rw [(h hg).act_add, hx.act hg, hy.act hg]

theorem Defined.rat_neg (h : X.Defined F) (hx : X.Rat F x) : X.Rat F (-x) :=
  h.rat_iff.mpr fun _ hg => by rw [(h hg).act_neg, hx.act hg]

theorem Defined.rat_sub (h : X.Defined F) (hx : X.Rat F x) (hy : X.Rat F y) :
    X.Rat F (x-y) :=
  h.rat_iff.mpr fun _ hg => by rw [(h hg).act_sub, hx.act hg, hy.act hg]

theorem Defined.rat_nsmul (h : X.Defined F) (n : ℕ) (hx : X.Rat F x) :
    X.Rat F (n • x) :=
  h.rat_iff.mpr fun _ hg => by rw [(h hg).act_nsmul, hx.act hg]

theorem Defined.algebraic (h : X.Defined F) [NumberField F] : X.Algebraic :=
  ⟨F, inferInstance, h⟩

end AV

theorem PV.Defined.up {X : AV} (hp : X.toPV.Defined F)
    (hadd : ∀ g, Fixes g F → ∀ x y, X.act g (x+y) = X.act g x + X.act g y) :
    X.Defined F :=
  fun g hg => ⟨hp hg, hadd g hg⟩

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.AV.Basic ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Biforms ===
section
/-! # Forms on products -/

noncomputable section

namespace SAV.PV

/-- Pullback all scalar functions along a map of sets. -/
def precomp {α β : Type*} (f : α → β) : (β → ℂ) →ₐ[ℂ] (α → ℂ) :=
  AlgHom.pi fun x => Pi.evalAlgHom ℂ (fun _ => ℂ) (f x)

variable (X Y : PV) {d : ℕ}

/-- Forms on the Segre product are spanned by outeral products of forms. -/
theorem forms_prod (d : ℕ) :
    (X.prod Y).forms d =
      ((X.forms d).map (precomp Prod.fst).toLinearMap *
        (Y.forms d).map (precomp Prod.snd).toLinearMap :
        Submodule ℂ (X × Y → ℂ)) := by
  rw [← (X.prod Y).forms_pow d, ← X.forms_pow d, ← Y.forms_pow d,
    Submodule.map_pow, Submodule.map_pow, ← mul_pow]
  congr 1
  rw [forms_one, forms_one, forms_one, Submodule.map_span, Submodule.map_span,
    Submodule.span_mul_span]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨ij,rfl⟩
    exact ⟨_,⟨_,⟨(ofLex ij).1,rfl⟩,rfl⟩,_,⟨_,⟨(ofLex ij).2,rfl⟩,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
    exact ⟨toLex (i,j),rfl⟩

theorem prod_mem {f : X → ℂ} {g : Y → ℂ} (hf : f ∈ X.forms d) (hg : g ∈ Y.forms d) :
    (fun z => f z.1 * g z.2) ∈ (X.prod Y).forms d := by
  rw [X.forms_prod Y]
  exact Submodule.mul_mem_mul (Submodule.mem_map.mpr ⟨_,hf,rfl⟩)
    (Submodule.mem_map.mpr ⟨_,hg,rfl⟩)

variable {p : X × Y → ℂ}

theorem prod_induction (hp : p ∈ (X.prod Y).forms d)
    {P : (X × Y → ℂ) → Prop}
    (prod : ∀ f ∈ X.forms d, ∀ g ∈ Y.forms d, P (fun z => f z.1 * g z.2))
    (add : ∀ f g, P f → P g → P (f + g)) :
    P p := by
  rw [X.forms_prod Y] at hp
  refine Submodule.mul_induction_on hp ?_ add
  rintro _ ⟨_,hf,rfl⟩ _ ⟨_,hg,rfl⟩
  exact prod _ hf _ hg

theorem restrict_left_mem (hp : p ∈ (X.prod Y).forms d) (y : Y) :
    (fun x => p (x,y)) ∈ X.forms d := by
  refine X.prod_induction Y hp (P := fun p => (fun x => p (x,y)) ∈ X.forms d)
    (fun f hf g _ => ?_) (fun _ _ => Submodule.add_mem _)
  change (fun x => f x * g y) ∈ _
  simp_rw [mul_comm _ (g y)]
  exact Submodule.smul_mem _ _ hf

theorem restrict_right_mem (hp : p ∈ (X.prod Y).forms d) (x : X) :
    (fun y => p (x,y)) ∈ Y.forms d :=
  X.prod_induction Y hp (P := fun p => (fun y => p (x,y)) ∈ Y.forms d)
    (fun f _ _ hg => Submodule.smul_mem _ (f x) hg)
    (fun _ _ => Submodule.add_mem _)

end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.PV.Biforms ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Twist.Fixer ===
section
/-!
# Galois correspondence for open subgroups in the ambient-field convention
-/

noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open Module

section
variable {G X : Type*} [Group G]

lemma index_of_surjective (H : Subgroup G) (f : G → X) (hf : Function.Surjective f)
    (he : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ H) :
    H.index = Nat.card X := by
  let F : G ⧸ H → X := Quotient.lift f fun g h e =>
    (he g h).mpr (QuotientGroup.eq.mp (Quotient.sound e))
  have bi : Function.Bijective F := by
    constructor
    · intro g h
      induction g, h using Quotient.inductionOn₂ with
      | _ g h => exact fun e => QuotientGroup.eq.mpr ((he g h).mp e)
    · intro x
      obtain ⟨g,rfl⟩ := hf x
      exact ⟨↑g,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective _ bi)

lemma index_range (H : Subgroup G) (f : G → X)
    (he : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ H) :
    H.index = Nat.card (Set.range f) :=
  index_of_surjective H (Set.rangeFactorization f) Set.rangeFactorization_surjective
    fun g h => Subtype.ext_iff.trans (he g h)

end

/-- Fixing subgroup. -/
def fixer (K : Amb) : Subgroup AutC where
  carrier := {g | Fixes g K}
  one_mem' := Fixes.one _
  mul_mem' := Fixes.mul
  inv_mem' := Fixes.inv

variable {K L : Amb} {g h : AutC}

lemma mem_fixer : g ∈ fixer K ↔ Fixes g K := Iff.rfl

lemma fixer_le : fixer K ≤ fixer L ↔ L ≤ K :=
  ⟨fun h _ hx => mem_iff_fixed.mpr fun g hg => h (show g ∈ fixer K from hg) _ hx,
   fun h _ hg => Fixes.mono hg h⟩

lemma fixer_sup (K L : Amb) : fixer (K ⊔ L) = fixer K ⊓ fixer L :=
  Subgroup.ext fun _ => fixes_sup

lemma fixer_bot : fixer ⊥ = ⊤ :=
  top_unique fun _ _ => fixes_bot _

lemma mem_fixer_iff : g⁻¹ * h ∈ fixer K ↔ ∀ x ∈ K, g x = h x := by
  change (∀ x ∈ K, g.symm (h x) = x) ↔ _
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [← g.injective.eq_iff, g.apply_symm_apply, eq_comm]

/-- Restriction to a subfield. -/
def embC (K : Amb) (g : AutC) : K →ₐ[ℚ] ℂ :=
  g.toRingHom.toRatAlgHom.comp K.val

lemma embC_apply (x : K) : embC K g x = g x := rfl

lemma embC_eq : embC K g = embC K h ↔ g⁻¹ * h ∈ fixer K := by
  rw [mem_fixer_iff, DFunLike.ext_iff]
  simp only [embC_apply, Subtype.forall]

open Cardinal in
theorem countable_alg (F : Type) [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F] :
    Countable F :=
  mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ F).trans
    (max_le mk_le_aleph0 le_rfl))

lemma embC_surjective (K : Amb) [Algebra.IsAlgebraic ℚ K] : Function.Surjective (embC K) :=
  fun j => by
    have := countable_alg K
    obtain ⟨g,hg⟩ := OAI.NumberTheory.RankCircuits.EC.extend_pair K.val.toRingHom j.toRingHom
    exact ⟨g,DFunLike.ext _ _ hg⟩

lemma index_fixer (K : Amb) [NumberField K] : (fixer K).index = finrank ℚ K := by
  rw [index_of_surjective _ _ (embC_surjective K) (fun _ _ => embC_eq),
    Nat.card_eq_fintype_card, AlgHom.card]

instance (K : Amb) [NumberField K] : (fixer K).FiniteIndex :=
  ⟨by rw [index_fixer]; exact finrank_pos.ne'⟩

open Polynomial

/-- Monic polynomial with given simple roots. -/
def rootsPoly (S : Finset ℂ) : ℂ[X] :=
  ∏ x ∈ S, (X - C x)

lemma eval_rootsPoly (S : Finset ℂ) (z : ℂ) :
    (rootsPoly S).eval z = ∏ x ∈ S, (z - x) := by
  simp [rootsPoly, eval_prod]

lemma eval_rootsPoly_eq_zero (S : Finset ℂ) (z : ℂ) :
    (rootsPoly S).eval z = 0 ↔ z ∈ S := by
  simp [eval_rootsPoly, Finset.prod_eq_zero_iff, sub_eq_zero]

lemma map_rootsPoly {S T : Finset ℂ} {g : AutC}
    (h : ∀ z, z ∈ S ↔ g z ∈ T) :
    (rootsPoly S).map g.toRingHom = rootsPoly T := by
  unfold rootsPoly
  rw [Polynomial.map_prod]
  refine Finset.prod_nbij' g g.symm (fun z => (h z).mp)
    (fun z hz => (h _).mpr (by rwa [g.apply_symm_apply]))
    (fun _ _ => g.symm_apply_apply _) (fun _ _ => g.apply_symm_apply _)
    (fun z _ => ?_)
  simp

lemma rootsPoly_coeff_mem (H : Subgroup AutC) (S : Finset ℂ)
    (hs : ∀ g ∈ H, ∀ z ∈ S, g z ∈ S) (i : ℕ) :
    (rootsPoly S).coeff i ∈ invariants H := by
  intro g hg
  have e : (rootsPoly S).map g.toRingHom = rootsPoly S := by
    apply map_rootsPoly
    intro z
    refine ⟨hs g hg z, fun hz => ?_⟩
    exact g.symm_apply_apply z ▸ hs g⁻¹ (H.inv_mem hg) _ hz
  simpa [coeff_map] using congrArg (fun P => P.coeff i) e

lemma le_fixer_invariants (H : Subgroup AutC) : H ≤ fixer (invariants H) :=
  fun _ hg _ hz => hz _ hg

lemma invariants_le {H : Subgroup AutC} (h : fixer K ≤ H) : invariants H ≤ K :=
  fixer_le.mp (h.trans (le_fixer_invariants H))

/-- Recovery of an open subgroup. -/
lemma fixer_invariants (H : Subgroup AutC) (K : Amb) [NumberField K]
    (h : fixer K ≤ H) : fixer (invariants H) = H := by
  classical
  refine le_antisymm (fun g hg => ?_) (le_fixer_invariants H)
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  let x : ℂ := pb.gen
  let s := {y | ∃ τ ∈ H, τ x = y}
  have hs : s.Finite := by
    apply (Set.finite_range (fun f : K →ₐ[ℚ] ℂ => f pb.gen)).subset
    rintro _ ⟨τ,_,rfl⟩
    exact ⟨embC K τ,rfl⟩
  let S := hs.toFinset
  have hc : ∀ τ ∈ H, ∀ z ∈ S, τ z ∈ S := by
    intro τ hτ z hz
    obtain ⟨σ,hσ,rfl⟩ := hs.mem_toFinset.mp hz
    exact hs.mem_toFinset.mpr ⟨τ*σ,H.mul_mem hτ hσ,rfl⟩
  have e : (rootsPoly S).map g.toRingHom = rootsPoly S := by
    ext i
    rw [coeff_map]
    exact hg _ (rootsPoly_coeff_mem H S hc i)
  have hx : g.toRingHom x ∈ S := by
    rw [← eval_rootsPoly_eq_zero, ← e, eval_map_apply, map_eq_zero,
      eval_rootsPoly_eq_zero]
    exact hs.mem_toFinset.mpr ⟨1,H.one_mem,rfl⟩
  obtain ⟨τ,hτ,eq⟩ := hs.mem_toFinset.mp hx
  have efg : embC K τ = embC K g := pb.algHom_ext eq
  exact (mul_inv_cancel_left τ g) ▸ H.mul_mem hτ (h (embC_eq.mp efg))

lemma padRes_surjective (K : Amb) [Algebra.IsAlgebraic ℚ K] (p : Nat.Primes) :
    Function.Surjective (padRes (p := p) K) :=
  fun v => by
    have := countable_alg K
    obtain ⟨e,h⟩ := OAI.NumberTheory.RankCircuits.EC.extend_pair_Cp K.val.toRingHom v
    exact ⟨e,DFunLike.ext _ _ h⟩

end OAI.NumberTheory.ShaFiniteness
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Twist.Fixer ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Core ===
section
/-!
# Line bundles in pointwise frames

All fibres are ℂ as vector spaces: think of a line bundle with a chosen basis
at *every point separately*. This convention allows literal multiplication and
division of section values and line bundles. Isomorphism and passage to classes
will be treated separately.

A local frame is represented by a function to ℂ, nonzero near a given point.
Its class at that point is taken modulo regular units. A `Line` is such a class
at each point, locally simultaneously representable. This simply encodes local
frames with regular-unit transition functions.

The implementation via frame classes is hidden past this file.
-/

noncomputable section

namespace SAV.PV
open Filter

variable {X : PV}

private theorem val_ne (u : (X → ℂ)ˣ) (x : X) : u.val x ≠ 0 :=
  (u.isUnit.map (Pi.evalRingHom (fun _ => ℂ) x)).ne_zero

private def regularUnits (X : PV) (x : X) : Subgroup (X → ℂ)ˣ where
  carrier := {u | X.RegAt x u.val}
  one_mem' := RegAt.one ..
  mul_mem' {u v} hu hv := RegAt.mul hu hv
  inv_mem' {u} hu := by
    change X.RegAt x _
    rw [Units.val_inv_eq_inv_val]
    exact RegAt.inv hu (val_ne u x)

private def code (X : PV) (x : X) :
    (X → ℂ)ˣ →* (X → ℂ)ˣ ⧸ regularUnits X x :=
  QuotientGroup.mk' _

private theorem code_eq (x : X) (u v : (X → ℂ)ˣ) :
    code X x u = code X x v ↔ X.RegAt x (u.val / v.val) := by
  unfold code
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_iff_div_mem, ← Units.val_div_eq_div_val]
  rfl

private def coherent (X : PV) :
    Subgroup (∀ x : X, (X → ℂ)ˣ ⧸ regularUnits X x) where
  carrier := {c | ∀ x, ∃ u, ∀ᶠ y in X.nhds x, code X y u = c y}
  one_mem' x := ⟨1, Eventually.of_forall (fun y => map_one (code X y))⟩
  mul_mem' {a b} ha hb x := by
    obtain ⟨u, hu⟩ := ha x
    obtain ⟨v, hv⟩ := hb x
    exact ⟨u * v, (hu.and hv).mono fun y ⟨hy, hy'⟩ => by
      rw [map_mul, hy, hy', Pi.mul_apply]⟩
  inv_mem' {a} ha x := by
    obtain ⟨u, hu⟩ := ha x
    exact ⟨u⁻¹, hu.mono fun y hy => by rw [map_inv, hy, Pi.inv_apply]⟩

/-- Line bundles with pointwise bases. See file documentation. -/
def Line (X : PV) : Type := coherent X

instance : CommGroup X.Line := inferInstanceAs (CommGroup (coherent X))

namespace Line

private def val (L : X.Line) : ∀ x : X, (X → ℂ)ˣ ⧸ regularUnits X x :=
  (show coherent X from L).val

/-- Regularity of a section at a point. Section values are scalars, via the
pointwise bases; no compatibility condition is put on the bases. -/
def RegAt (L : X.Line) (x : X) (f : X → ℂ) : Prop :=
  ∀ u, code X x u = L.val x → X.RegAt x (f / u.val)

variable {L M : X.Line} {x : X} {f g : X → ℂ}

private theorem test {u : (X → ℂ)ˣ} (hu : code X x u = L.val x) :
    L.RegAt x f ↔ X.RegAt x (f / u.val) := by
  refine ⟨fun h => h u hu, fun h v hv => ?_⟩
  have he : f / v.val = f / u.val * (u.val / v.val) :=
    funext fun y => (div_mul_div_cancel₀ (val_ne u y)).symm
  rw [he]
  exact h.mul ((code_eq ..).mp (hu.trans hv.symm))

private theorem coherent_val (L : X.Line) (x : X) :
    ∃ u, ∀ᶠ y in X.nhds x, code X y u = L.val y :=
  (show coherent X from L).property x

private theorem exists_code (L : X.Line) (x : X) :
    ∃ u, code X x u = L.val x := by
  letI := X.top
  obtain ⟨u, h⟩ := L.coherent_val x
  exact ⟨u, h.self_of_nhds⟩

theorem exists_frame (L : X.Line) (x : X) :
    ∃ f, L.RegAt x f ∧ f x ≠ 0 := by
  obtain ⟨u, h⟩ := L.exists_code x
  refine ⟨u.val, (test h).mpr ?_, val_ne u x⟩
  rw [u.isUnit.div_self]
  exact PV.RegAt.one ..

theorem regAt_one : (1 : X.Line).RegAt x f ↔ X.RegAt x f := by
  have h : code X x 1 = (1 : X.Line).val x := map_one (code X x)
  rw [test h, Units.val_one, div_one]

theorem RegAt.congr (hf : L.RegAt x f) (he : f =ᶠ[X.nhds x] g) :
    L.RegAt x g :=
  fun u hu => (hf u hu).congr (he.div (EventuallyEq.refl ..))

theorem RegAt.eventually (hf : L.RegAt x f) :
    ∀ᶠ y in X.nhds x, L.RegAt y f := by
  letI := X.top
  obtain ⟨u, h⟩ := L.coherent_val x
  exact (h.and (hf u h.self_of_nhds).eventually).mono fun y ⟨hu, hfy⟩ =>
    (test hu).mpr hfy

theorem RegAt.nz (hf : L.RegAt x f) (hne : f x ≠ 0) :
    ∀ᶠ y in X.nhds x, f y ≠ 0 := by
  obtain ⟨u, hu⟩ := L.exists_code x
  exact ((hf u hu).eventually_ne (div_ne_zero hne (val_ne u x))).mono
    fun _ hy => (div_ne_zero_iff.mp hy).1

theorem RegAt.zero (L : X.Line) (x : X) : L.RegAt x 0 := by
  intro u _
  rw [show 0 / u.val = 0 from funext fun _ => zero_div _]
  exact PV.RegAt.zero ..

theorem RegAt.add (hf : L.RegAt x f) (hg : L.RegAt x g) : L.RegAt x (f + g) := by
  intro u hu
  rw [show (f + g) / u.val = f / u.val + g / u.val from funext fun _ => add_div ..]
  exact (hf u hu).add (hg u hu)

theorem RegAt.mul (hf : L.RegAt x f) (hg : M.RegAt x g) :
    (L * M).RegAt x (f * g) := by
  obtain ⟨u, hu⟩ := L.exists_code x
  obtain ⟨v, hv⟩ := M.exists_code x
  have h : code X x (u * v) = (L * M).val x := by rw [map_mul, hu, hv]; rfl
  rw [test h, Units.val_mul, mul_div_mul_comm]
  exact (hf u hu).mul (hg v hv)

theorem RegAt.inv (hf : L.RegAt x f) (hne : f x ≠ 0) :
    (L⁻¹).RegAt x f⁻¹ := by
  obtain ⟨u, hu⟩ := L.exists_code x
  have h : code X x u⁻¹ = (L⁻¹).val x := by rw [map_inv, hu]; rfl
  rw [test h, Units.val_inv_eq_inv_val, ← inv_div']
  exact (hf u hu).inv (div_ne_zero hne (val_ne u x))

private theorem patch (h : ∀ᶠ y in X.nhds x, f y ≠ 0) :
    ∃ u : (X → ℂ)ˣ, f =ᶠ[X.nhds x] u.val := by
  classical
  let g y := if f y = 0 then 1 else f y
  have hg y : g y ≠ 0 := by by_cases e : f y = 0 <;> simp [g, e]
  let u := Units.mkOfMulEqOne g g⁻¹ (funext fun y => mul_inv_cancel₀ (hg y))
  exact ⟨u, h.mono fun _ hy => (if_neg hy).symm⟩

private theorem regAt_unit (u : (X → ℂ)ˣ) :
    L.RegAt x u.val ↔ code X x u = L.val x := by
  obtain ⟨v, hv⟩ := L.exists_code x
  rw [test hv, ← code_eq, hv]

/-- To check equality of lines, produce common local frames. -/
theorem ext (h : ∀ x, ∃ f, L.RegAt x f ∧ M.RegAt x f ∧ f x ≠ 0) : L = M := by
  apply Subtype.ext
  change L.val = M.val
  funext x
  obtain ⟨f, hf, hf', hne⟩ := h x
  obtain ⟨u, hu⟩ := patch (hf.nz hne)
  rw [← (regAt_unit u).mp (hf.congr hu), ← (regAt_unit u).mp (hf'.congr hu)]

/-- Produce a line from local frames `t x` about each `x`. -/
theorem exists_line (t : X → X → ℂ)
    (hne : ∀ x, ∀ᶠ y in X.nhds x, t x y ≠ 0)
    (h : ∀ x, ∀ᶠ y in X.nhds x, X.RegAt y (t x / t y)) :
    ∃ L : X.Line, ∀ x, L.RegAt x (t x) := by
  letI := X.top
  choose u hu using fun x => patch (hne x)
  let c (x : X) := code X x (u x)
  have hc : c ∈ coherent X := by
    intro x
    refine ⟨u x, ?_⟩
    filter_upwards [h x, eventually_eventually_nhds.mpr (hu x)] with y hy he
    exact (code_eq ..).mpr (hy.congr (EventuallyEq.div he (hu y)))
  let L : X.Line := ⟨c, hc⟩
  have hx (x : X) : L.RegAt x (u x).val := (regAt_unit _).mpr rfl
  exact ⟨L, fun x => (hx x).congr (hu x).symm⟩

end Line

end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.Line.Core ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Detection ===
section
/-!
# Regular detection by linear tests

Unknowns live in a fixed finite-dimensional vector space. A system of regular linear tests,
separating at one point, continues to separate near that point; also, regular test readings
force regularity of the unknown. We package the linear algebra in `detect` below.
-/


open Filter Matrix Module

namespace SAV.PV

variable {X : PV} {b : X} {ι : Type*} {V : Type} [AddCommGroup V] [Module ℂ V]

section matrix
variable [Fintype ι] [DecidableEq ι] {A : X → Matrix ι ι ℂ}

lemma RegAt.det (h : ∀ i j, X.RegAt b (fun x => A x i j)) :
    X.RegAt b (fun x => (A x).det) := by
  simp_rw [Matrix.det_apply']
  rw [← Finset.sum_fn]
  apply RegAt.sum
  intro σ _
  have hp (s : Finset ι) : X.RegAt b (fun x => ∏ i ∈ s, A x (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact RegAt.one
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (h _ _).mul ih
  exact (RegAt.const _).mul (hp _)

lemma eventually_unit_matrix (h : ∀ i j, X.RegAt b (fun x => A x i j)) (hu : IsUnit (A b)) :
    ∀ᶠ x in X.nhds b, IsUnit (A x) := by
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hu ⊢
  exact (RegAt.det h).eventually_ne hu

private lemma solve_regular (h : ∀ i j, X.RegAt b (fun x => A x i j)) (hu : IsUnit (A b))
    (w : X → ι → ℂ) (hw : ∀ i, X.RegAt b (fun x => (A x *ᵥ w x) i)) (j : ι) :
    X.RegAt b (fun x => w x j) := by
  have hid (x) : (A x).cramer (A x *ᵥ w x) j = w x j * (A x).det := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
      one_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hnum : X.RegAt b (fun x => (A x).cramer (A x *ᵥ w x) j) := by
    simp_rw [cramer_apply]
    refine RegAt.det fun i k => ?_
    simp_rw [updateCol_apply]
    by_cases hx : k = j
    · simpa [hx] using hw i
    · simpa [hx] using h i k
  have hd : (A b).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  refine (hnum.div (RegAt.det h) hd).congr ?_
  filter_upwards [(RegAt.det h).eventually_ne hd] with x hx
  exact (div_eq_iff hx).mpr (hid x)

end matrix

/--
Suppose there are separating regularly varying linear tests `r x : Dual ℂ V`. More precisely,
consider as 'good' those tests whose coefficients and readings on `u` are regular near `b`,
and which annihilate the sets `P x`. If the good tests separate at `b`, then:

* `P x` consists at most of zero for nearby `x`;
* `u` has regular coordinates.

We phrase separation without choosing an index set of tests.
-/
theorem detect [FiniteDimensional ℂ V] (b : X) (P : X → V → Prop) (u : X → V)
    (hsep : ∀ v : V,
      (∀ r : X → Dual ℂ V,
        (∀ c : V, X.RegAt b (fun x => r x c)) →
        (∀ x c, P x c → r x c = 0) →
        X.RegAt b (fun x => r x (u x)) →
        r b v = 0) → v = 0) :
    (∀ᶠ x in X.nhds b, ∀ v, P x v → v = 0) ∧
    ∃ (ι : Type) (B : Basis ι ℂ V), ∀ i, X.RegAt b (fun x => B.repr (u x) i) := by
  classical
  let R := {r : X → Dual ℂ V //
    (∀ c : V, X.RegAt b (fun x => r x c)) ∧
    (∀ x c, P x c → r x c = 0) ∧
    X.RegAt b (fun x => r x (u x))}
  have h₀ (v : V) (hv : ∀ r : R, r.val b v = 0) : v = 0 :=
    hsep v fun r h₁ h₂ h₃ => hv ⟨r, h₁, h₂, h₃⟩
  obtain ⟨s, hs, -, B, hB⟩ := coordinates_of_separating (fun r : R => r.val b)
    h₀ (linearIndepOn_empty ..)
  letI := hs.fintype
  let A (x : X) : Matrix s s ℂ := of fun i j => i.val.val x (B j)
  have hA (i j) : X.RegAt b (fun x => A x i j) := i.val.prop.1 _
  have hid : A b = 1 := by
    ext i j
    rw [Matrix.one_apply]
    change i.val.val b (B j) = _
    rw [← hB, Basis.repr_self_apply]
    simp only [eq_comm]
  have hunit : IsUnit (A b) := hid.symm ▸ isUnit_one
  have mul (x) (v) (i) : (A x *ᵥ B.equivFun v) i = i.val.val x v := by
    calc
      _ = i.val.val x (∑ j, B.repr v j • B j) := by
        simp only [map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      _ = _ := by rw [Basis.sum_repr]
  constructor
  · filter_upwards [eventually_unit_matrix hA hunit] with x hx
    intro v hv
    apply B.equivFun.injective
    apply mulVec_injective_iff_isUnit.mpr hx
    ext i
    rw [mul, mul, map_zero]
    exact i.val.prop.2.1 x v hv
  · refine ⟨s, B, solve_regular hA hunit (fun x => B.equivFun (u x)) ?_⟩
    intro i
    simp_rw [mul]
    exact i.val.prop.2.2

/-- Interpolation persists near a point if the interpolants allow local lifts,
varying regularly at test points after row scaling. -/
lemma interpolation_persists {T : Type*} {a : Set T} (ha : a.Finite)
    (F : X → Submodule ℂ (T → ℂ)) (h : Interpolates a (F b))
    (u : a → X → ℂ) (hu : ∀ i x, u i x ≠ 0)
    (lift : ∀ g ∈ F b, ∃ s : X → T → ℂ,
      (∀ x, s x ∈ F x) ∧ s b = g ∧ ∀ i : a, X.RegAt b (fun x => s x i / u i x)) :
    ∀ᶠ x in X.nhds b, Interpolates a (F x) := by
  classical
  letI := ha.fintype
  have aux (j : a) : ∃ s : X → T → ℂ,
      (∀ x, s x ∈ F x) ∧
      (∀ i : a, s b i = if i = j then u i b else 0) ∧
      ∀ i : a, X.RegAt b (fun x => s x i / u i x) := by
    obtain ⟨g, hg, he⟩ := h (fun i => if i = j then u i b else 0)
    obtain ⟨s, h₁, rfl, h₂⟩ := lift g hg
    exact ⟨s, h₁, he, h₂⟩
  choose s hs he hr using aux
  let A (x : X) : Matrix a a ℂ := of fun i j => s j x i / u i x
  have hid : A b = 1 := by
    ext i j
    simp [A, he, Matrix.one_apply, ite_div, hu]
  have hreg (i j) : X.RegAt b (fun x => A x i j) := hr j i
  filter_upwards [eventually_unit_matrix hreg (hid.symm ▸ isUnit_one)] with x hx
  intro v
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.mpr hx (fun i => v i / u i x)
  refine ⟨∑ j, c j • s j x,
    Submodule.sum_mem _ (fun j _ => (F x).smul_mem _ (hs j x)), ?_⟩
  intro i
  apply (div_left_inj' (hu i x)).mp
  rw [← show (A x *ᵥ c) i = v i / u i x from congrFun hc i, Finset.sum_apply,
      div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    change c j * s j x i * (u i x)⁻¹ = s j x i / u i x * c j
    rw [mul_assoc, div_eq_mul_inv, mul_comm]

end SAV.PV
end
-- === END OAI.NumberTheory.ShaAV.Line.Detection ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Const ===
section
/-!
# Global regular functions

On an irreducible PV every global regular function is constant.
Multiply on a sufficiently high degree space of forms: a function
nonzero somewhere acts injectively, hence surjectively, so it has to
be nonzero everywhere. Now subtract a constant.
-/


namespace SAV.PV

open Filter

local instance (priority := low) _const_top (X : PV) : TopologicalSpace X.pts := X.top

variable (X : PV)

/-- In a saturated degree elements of the space of forms can be multiplied
by regular functions. -/
theorem Saturated.mul_mem {X : PV} {d : ℕ} (h : X.Saturated d) {f : X → ℂ}
    (hf : ∀ x, X.RegAt x f) {g : X → ℂ} (hg : g ∈ X.forms d) :
    f * g ∈ X.forms d := by
  apply h
  intro x
  obtain ⟨n, a, ha, hax, haf⟩ := hf x
  refine ⟨n, a, ha, hax, ?_⟩
  simpa only [mul_comm, mul_assoc, mul_left_comm] using X.mul_mem hg haf


theorem regAt_const (hirr : X.Irred) {f : X → ℂ} (hf : ∀ x, X.RegAt x f)
    (x y : X) : f x = f y := by
  by_contra hxy
  let p := f - fun _ ↦ f y
  have hp (z : X) : X.RegAt z p := (hf z).sub (RegAt.const _)
  have hpOpen : X.IsOpen (Function.support p) :=
    isOpen_iff_mem_nhds.mpr fun z hz ↦ (hp z).eventually_ne hz
  obtain ⟨d, hd⟩ := X.eventually_saturated.exists
  let T : X.forms d →ₗ[ℂ] X.forms d :=
    (LinearMap.mulLeft ℂ p).restrict (fun _ hg ↦ hd.mul_mem hp hg)
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    apply Subtype.ext
    funext z
    change g.val z = 0
    by_contra hz
    obtain ⟨w, hw, hw'⟩ := nonempty_preirreducible_inter hpOpen
      (X.isOpen_support g.property) ⟨x, sub_ne_zero.mpr hxy⟩ ⟨z, hz⟩
    exact mul_ne_zero hw hw' (congrArg (·.val w) hg)
  let b : X.forms d := ⟨X.var (X.lead y) ^ d,
    by simpa only [one_mul] using X.pow_mem (X.var_mem (X.lead y)) d⟩
  obtain ⟨g, hg⟩ := LinearMap.surjective_of_injective inj b
  have he : (f y - f y) * g.val y = (X.var (X.lead y) ^ d) y :=
    congrArg (·.val y) hg
  simp [var] at he

theorem saturated_zero (hirr : X.Irred) : X.Saturated 0 := by
  intro f hf
  have hr (x : X) : X.RegAt x f := by
    obtain ⟨n, g, hg, hgx, hfg⟩ := hf x
    exact ⟨n, g, hg, hgx, by rwa [mul_comm, ← zero_add n]⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  rw [show f = fun _ ↦ f x from funext fun y ↦ X.regAt_const hirr hr y x]
  exact X.const_mem _

end SAV.PV
end
-- === END OAI.NumberTheory.ShaAV.PV.Const ===

-- === BEGIN OAI.NumberTheory.ShaAV.PV.Morphisms ===
section
/-! # Projective morphisms -/

noncomputable section

namespace SAV.PV

open Filter

/-- Induction on a form by adding and multiplying. -/
theorem form_induction (X : PV) {P : ℕ → (X → ℂ) → Prop}
    (const : ∀ c : ℂ, P 0 (fun _ => c))
    (var : ∀ i, P 1 (X.var i))
    (zero : ∀ d, P d 0)
    (add : ∀ {d f g}, P d f → P d g → P d (f + g))
    (mul : ∀ {d e f g}, P d f → P e g → P (d + e) (f * g))
    {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d) : P d f := by
  induction d generalizing f with
  | zero =>
    rw [forms_zero, Submodule.mem_one] at hf
    obtain ⟨c,rfl⟩ := hf
    exact const c
  | succ d ih =>
    rw [← X.forms_mul d 1] at hf
    refine Submodule.mul_induction_on hf (fun f hf g hg => mul (ih hf) ?_) (fun _ _ => add)
    rw [X.forms_one] at hg
    induction hg using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact var i
    | zero => exact zero _
    | add _ _ _ _ a b => exact add a b
    | smul c _ _ a => exact mul (const c) a

/-- The degree-d forms presenting φ run as a tuple with common scalar factor g. -/
def Presents (X Y : PV) (φ : X → Y) (d : ℕ) (g : X → ℂ) : Prop :=
  ∀ i, g * (Y.var i ∘ φ) ∈ X.forms d


variable {X Y Z : PV} {φ : X → Y} {ψ : Y → Z}

theorem Presents.pull {d : ℕ} {g : X → ℂ} (h : X.Presents Y φ d g)
    {n : ℕ} {f : Y → ℂ} (hf : f ∈ Y.forms n) :
    g ^ n * (f ∘ φ) ∈ X.forms (d * n) := by
  refine Y.form_induction (P := fun n f => g ^ n * (f ∘ φ) ∈ X.forms (d*n))
    ?_ ?_ ?_ ?_ ?_ hf
  · intro c; rw [pow_zero, one_mul, mul_zero]; exact X.const_mem c
  · intro i; rw [pow_one, mul_one]; exact h i
  · intro n
    change g ^ n * 0 ∈ _
    rw [mul_zero]
    exact Submodule.zero_mem _
  · intro n f f' h1 h2
    change g ^ n * ((f ∘ φ) + (f' ∘ φ)) ∈ _
    rw [mul_add]
    exact Submodule.add_mem _ h1 h2
  · intro n m f f' h1 h2
    change g ^ (n+m) * ((f ∘ φ) * (f' ∘ φ)) ∈ _
    rw [pow_add, mul_mul_mul_comm, Nat.mul_add]
    exact X.mul_mem h1 h2

theorem Reg.presents (h : X.Reg Y φ) (x : X) :
    ∃ d g, g x ≠ 0 ∧ X.Presents Y φ d g := h x

theorem Reg.id (X : PV) : X.Reg X id := by
  intro x
  refine ⟨1,1,one_ne_zero, fun i => ?_⟩
  rw [one_mul]; exact X.var_mem _


theorem Reg.const (X Y : PV) (y : Y) : X.Reg Y (fun _ => y) := by
  intro x
  refine ⟨0,1,one_ne_zero, fun i => ?_⟩
  rw [one_mul]; exact X.const_mem _

theorem Reg.comp (k : Y.Reg Z ψ) (h : X.Reg Y φ) : X.Reg Z (ψ ∘ φ) := by
  intro x
  obtain ⟨d,g,hx,hg⟩ := h.presents x
  obtain ⟨e,t,hy,ht⟩ := k (φ x)
  refine ⟨d * e, g ^ e * (t ∘ φ), mul_ne_zero (pow_ne_zero _ hx) hy, fun i => ?_⟩
  rw [mul_assoc]
  exact hg.pull (ht i)

theorem Reg.tendsto (h : X.Reg Y φ) (x : X) : Tendsto φ (X.nhds x) (Y.nhds (φ x)) := by
  obtain ⟨d,g,hx,hg⟩ := h.presents x
  refine tendsto_def.mpr (fun s hs => X.mem_nhds.mpr ?_)
  obtain ⟨n,f,hf,hfx,hsub⟩ := Y.mem_nhds.mp hs
  exact ⟨_,_,hg.pull hf,mul_ne_zero (pow_ne_zero _ hx) hfx,
    fun _ hz => hsub (mul_ne_zero_iff.mp hz).2⟩

local instance (priority := low) _morphisms_top (X : PV) : TopologicalSpace X.pts := X.top
theorem Reg.continuous (h : X.Reg Y φ) : @Continuous X Y X.top Y.top φ :=
  continuous_iff_continuousAt.mpr h.tendsto


theorem RegAt.comp {x : X} {f : Y → ℂ} (k : Y.RegAt (φ x) f) (h : X.Reg Y φ) :
    X.RegAt x (f ∘ φ) := by
  obtain ⟨d,g,hx,hg⟩ := h.presents x
  obtain ⟨n,b,hb,hbx,hbf⟩ := k
  refine ⟨_,_, hg.pull hb,mul_ne_zero (pow_ne_zero _ hx) hbx,?_⟩
  rw [mul_assoc]
  exact hg.pull hbf

theorem Reg.isClosed_eq {φ' : X → Y} (h : X.Reg Y φ) (k : X.Reg Y φ') :
    X.IsClosed {x | φ x = φ' x} := by
  rw [X.isClosed_iff]
  intro x van
  change φ x = φ' x
  obtain ⟨d,g,hx,hg⟩ := h x
  obtain ⟨e,t,kx,ht⟩ := k x
  refine Y.ext fun i j => ?_
  apply mul_left_cancel₀ (mul_ne_zero hx kx)
  have hvan := van _ _ ((X.forms (d+e)).sub_mem
    (X.mul_mem (hg i) (ht j)) (X.mul_mem (hg j) (ht i))) (by
      intro z hz
      change φ z = φ' z at hz
      simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, hz]
      exact sub_eq_zero.mpr (by ac_rfl))

  rw [mul_mul_mul_comm (g x) (t x), mul_mul_mul_comm (g x) (t x)]
  exact sub_eq_zero.mp hvan
end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.PV.Morphisms ===

end Conjectures.Bsd.ShaAvCoarsePoincareReduction
