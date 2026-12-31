import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Module.End
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Relation
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.Ring

/- RelayProof.ForAll.LanglandsGroups.Relay.Apartment -/

/-! Pointwise stabilizers in the Kottwitz kernel. The argument uses closed faces.
The atlas records only the building axioms used by the local Hecke interface. -/

namespace RelayProof.ForAll.LanglandsGroups.Relay

variable {G Ω X V k C : Type*} [Group G] [Group Ω] [MulAction G X]

/-- For applications κ is the Kottwitz map. In particular a pointwise stabilizer
on a reduced building need not itself be the parahoric. -/
def parahoric (κ : G →* Ω) (F : Set X) : Subgroup G :=
  fixingSubgroup G F ⊓ κ.ker

theorem mem_parahoric {κ : G →* Ω} {F : Set X} {g : G} :
    g ∈ parahoric κ F ↔ (∀ x ∈ F, g • x = x) ∧ κ g = 1 :=
  and_congr (mem_fixingSubgroup_iff G) MonoidHom.mem_ker

theorem face_le (κ : G →* Ω) {F E : Set X} (h : F ⊆ E) :
    parahoric κ E ≤ parahoric κ F :=
  inf_le_inf (fixingSubgroup_antitone G X h) le_rfl

theorem parahoric_union (κ : G →* Ω) (F E : Set X) :
    parahoric κ (F ∪ E) = parahoric κ F ⊓ parahoric κ E := by
  rw [parahoric, fixingSubgroup_union, parahoric, parahoric, inf_inf_distrib_right]

theorem parahoric_translate (κ : G →* Ω) (F : Set X) (g : G) :
    parahoric κ ((fun x => g • x) '' F) =
      (parahoric κ F).map (MulAut.conj g).toMonoidHom := by
  ext h
  rw [Subgroup.mem_map_equiv, mem_parahoric, mem_parahoric]
  have eq : (MulAut.conj g).symm h = g⁻¹ * h * g := by
    change (MulAut.conj g)⁻¹ h = _
    rw [← map_inv, MulAut.conj_apply, inv_inv]
  rw [eq]
  constructor
  · rintro ⟨hf, hh⟩
    refine ⟨fun x hx => ?_, by rw [map_mul, map_mul, map_inv, hh, mul_one, inv_mul_cancel]⟩
    rw [mul_smul, mul_smul, hf _ ⟨x, hx, rfl⟩, inv_smul_smul]
  · rintro ⟨hf, hh⟩
    constructor
    · rintro _ ⟨x, hx, rfl⟩
      have e := hf x hx
      rw [mul_smul, mul_smul, inv_smul_eq_iff] at e
      exact e
    · rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_iff_eq_mul,
        mul_one, mul_eq_right] at hh
      exact hh

variable [Ring k] [AddCommGroup V] [Module k V]

/-- The transition group is supplied in the affine model. A reductive realization
specifies its extended affine Weyl action, closed facets and the Kottwitz map. -/
structure Apartment.Laws (k V C G X : Type*) [Ring k] [AddCommGroup V] [Module k V]
    [Group G] [MulAction G X]
    (chart : C → V ↪ X) (changes : Subgroup (V ≃ᵃ[k] V)) (faces : Set (Set V)) : Prop where
  inhabited : ∀ F ∈ faces, Set.Nonempty F
  stable : ∀ u ∈ changes, ∀ F ∈ faces, u '' F ∈ faces
  common : ∀ x y, ∃ c, x ∈ Set.range (chart c) ∧ y ∈ Set.range (chart c)
  overlap : ∀ c d, ∃ u ∈ changes, ∀ x y, chart c x = chart d y → u x = y
  action : ∀ (g : G) c, ∃ d, ∃ u ∈ changes, ∀ x, g • chart c x = chart d (u x)

def Apartment (k V C G X : Type*) [Ring k] [AddCommGroup V] [Module k V]
    [Group G] [MulAction G X] :=
  { d : ((C → V ↪ X) × (Subgroup (V ≃ᵃ[k] V))) × (Set (Set V)) //
    Apartment.Laws k V C G X d.1.1 d.1.2 d.2 }

namespace Apartment
variable (B : Apartment k V C G X)

def mk
    (chart : C → V ↪ X) (changes : Subgroup (V ≃ᵃ[k] V)) (faces : Set (Set V))
    (h : Laws k V C G X chart changes faces) : Apartment k V C G X :=
  ⟨⟨⟨chart, changes⟩, faces⟩, h⟩

section
variable {k V C G X : Type*} [Ring k] [AddCommGroup V] [Module k V]
  [Group G] [MulAction G X] (B : Apartment k V C G X)

abbrev chart := B.1.1.1
abbrev changes := B.1.1.2
abbrev faces := B.1.2

theorem inhabited : ∀ F ∈ B.faces, Set.Nonempty F := B.2.inhabited

theorem stable : ∀ u ∈ B.changes, ∀ F ∈ B.faces, u '' F ∈ B.faces := B.2.stable

theorem common : ∀ x y, ∃ c, x ∈ Set.range (B.chart c) ∧ y ∈ Set.range (B.chart c) := B.2.common

theorem overlap : ∀ c d, ∃ u ∈ B.changes, ∀ x y, B.chart c x = B.chart d y → u x = y := B.2.overlap

theorem action : ∀ (g : G) c, ∃ d, ∃ u ∈ B.changes, ∀ x, g • B.chart c x = B.chart d (u x) :=
  B.2.action
end

/-- The overlap condition applies simultaneously to the whole face. -/
theorem change_chart {c d : C} {F : Set V} (hf : F ∈ B.faces)
    (inside : B.chart c '' F ⊆ Set.range (B.chart d)) :
    ∃ E ∈ B.faces, B.chart c '' F = B.chart d '' E := by
  obtain ⟨u, hu, agree⟩ := B.overlap c d
  refine ⟨u '' F, B.stable u hu F hf, ?_⟩
  rw [Set.image_image]
  refine Set.image_congr fun x hx => ?_
  obtain ⟨y, hy⟩ := inside ⟨x, hx, rfl⟩
  rw [agree x y hy.symm, hy]

theorem transport (κ : G →* Ω) {F : Set V} (hf : F ∈ B.faces) (c : C) (g : G) :
    ∃ d, ∃ E ∈ B.faces, (parahoric κ (B.chart c '' F)).map (MulAut.conj g).toMonoidHom =
      parahoric κ (B.chart d '' E) := by
  obtain ⟨d, u, hu, a⟩ := B.action g c
  refine ⟨d, u '' F, B.stable u hu F hf, ?_⟩
  rw [← parahoric_translate, Set.image_image, Set.image_image]
  exact congrArg (parahoric κ) (Set.image_congr fun x _ => a x)

theorem same_chart (κ : G →* Ω) (c : C) {F E : Set V} (he : F ⊆ E) :
    parahoric κ (B.chart c '' E) ≤ parahoric κ (B.chart c '' F) :=
  face_le κ (Set.image_mono he)

/-- On a chart preserved by g this is a test in the model apartment. -/
theorem fixer_iff (κ : G →* Ω) (c : C) (F : Set V) (g : G) (u : V ≃ᵃ[k] V)
    (hg : ∀ x, g • B.chart c x = B.chart c (u x)) :
    g ∈ parahoric κ (B.chart c '' F) ↔ (∀ x ∈ F, u x = x) ∧ κ g = 1 := by
  rw [mem_parahoric]
  refine and_congr_left' ⟨fun h x hx => (B.chart c).injective ?_, ?_⟩
  · exact (hg x).symm.trans (h _ ⟨x, hx, rfl⟩)
  · rintro h _ ⟨x, hx, rfl⟩
    rw [hg, h x hx]

end Apartment
end RelayProof.ForAll.LanglandsGroups.Relay

/- RelayProof.ForAll.LanglandsGroups.Relay.Bernstein -/

/-! The coefficient algebra is usually the group algebra of the cocharacter lattice.
A simple reflection has a cleared intertwining identity. Cancellation takes place
only at the two specified regular elements. Parameters may vary with the wall. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGroups.Relay

variable {R A H J : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Ring H] [Algebra R H]

/-- Simultaneous fixed elements, without requiring a second action on the coefficient ring. -/
def invariants (σ : J → A →ₐ[R] A) : Subalgebra R A :=
  ⨅ i, (σ i).equalizer (AlgHom.id R A)

theorem mem_invariants {σ : J → A →ₐ[R] A} {a : A} :
    a ∈ invariants σ ↔ ∀ i, σ i a = a :=
  Algebra.mem_iInf

/-- An algebra acting in Laurent coordinates of the mixed Iwahori to spherical module.
The range condition is generation in the ambient endomorphism ring. -/
structure Bernstein.Laws (R A H J : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Ring H] [Algebra R H]
    (act : H →ₐ[R] Module.End R A) (theta : A →ₐ[R] H) (simple : J → H)
    (reflect : J → A →ₐ[R] A) (q : J → R) (den : J → A) (num : J → A) : Prop where
  faithful : Function.Injective act
  multiply : ∀ a b, act (theta a) b = a * b
  generate : act.range ≤ Algebra.adjoin R
    (Set.range (Algebra.lmul R A) ∪ Set.range (fun i => act (simple i)))
  cancelDen : ∀ i, IsLeftRegular (den i)
  cancelNum : ∀ i, IsLeftRegular (num i)
  cleared : ∀ i a, den i * act (simple i) a =
    (den i * algebraMap R A (q i) - num i) * a + num i * reflect i a

def Bernstein (R A H J : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Ring H] [Algebra R H] :=
  { d : (((H →ₐ[R] Module.End R A) × (A →ₐ[R] H)) ×
      ((J → H) × (J → A →ₐ[R] A))) × (((J → R) × (J → A)) × (J → A)) //
    Bernstein.Laws R A H J d.1.1.1 d.1.1.2 d.1.2.1 d.1.2.2 d.2.1.1 d.2.1.2 d.2.2 }

namespace Bernstein
variable (P : Bernstein R A H J)

def mk
    (act : H →ₐ[R] Module.End R A) (theta : A →ₐ[R] H) (simple : J → H)
    (reflect : J → A →ₐ[R] A) (q : J → R) (den : J → A) (num : J → A)
    (h : Laws R A H J act theta simple reflect q den num) : Bernstein R A H J :=
  ⟨⟨⟨⟨act, theta⟩, ⟨simple, reflect⟩⟩, ⟨⟨q, den⟩, num⟩⟩, h⟩

abbrev act := P.1.1.1.1
abbrev theta := P.1.1.1.2
abbrev simple := P.1.1.2.1
abbrev reflect := P.1.1.2.2
abbrev q := P.1.2.1.1
abbrev den := P.1.2.1.2
abbrev num := P.1.2.2

theorem faithful : Function.Injective P.act := P.2.faithful

theorem multiply : ∀ a b, P.act (P.theta a) b = a * b := P.2.multiply

theorem generate : P.act.range ≤ Algebra.adjoin R
    (Set.range (Algebra.lmul R A) ∪ Set.range (fun i => P.act (P.simple i))) := P.2.generate

theorem cancelDen : ∀ i, IsLeftRegular (P.den i) := P.2.cancelDen

theorem cancelNum : ∀ i, IsLeftRegular (P.num i) := P.2.cancelNum

theorem cleared : ∀ i a, P.den i * P.act (P.simple i) a =
    (P.den i * algebraMap R A (P.q i) - P.num i) * a + P.num i * P.reflect i a := P.2.cleared

/-- The wall equation detects invariance even when the ground ring has zero divisors. -/
theorem eigen_iff (i : J) (a : A) :
    P.act (P.simple i) a = P.q i • a ↔ P.reflect i a = a := by
  have eq : P.den i * (P.q i • a) =
      (P.den i * algebraMap R A (P.q i) - P.num i) * a + P.num i * a := by
    rw [Algebra.smul_def, sub_mul, sub_add_cancel, mul_assoc]
  rw [← (P.cancelDen i).eq_iff, P.cleared, eq, add_right_inj, (P.cancelNum i).eq_iff]

theorem eigen_one (i : J) : P.act (P.simple i) 1 = P.q i • (1 : A) :=
  (P.eigen_iff i 1).mpr (map_one _)

theorem simple_mul (a : invariants P.reflect) (i : J) (b : A) :
    P.act (P.simple i) (a.val * b) = a.val * P.act (P.simple i) b := by
  apply P.cancelDen i
  dsimp only
  rw [P.cleared, mul_left_comm (P.den i), P.cleared, map_mul, mem_invariants.mp a.property i]
  ring

theorem central (a : invariants P.reflect) : P.theta a.val ∈ Subalgebra.center R H := by
  let m := P.act (P.theta a.val)
  have hc : P.act.range ≤ Subalgebra.centralizer R {m} := by
    refine P.generate.trans (Algebra.adjoin_le ?_)
    rintro _ (⟨b, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro f (rfl : f = m)
      apply LinearMap.ext
      intro x
      change P.act (P.theta a.val) (b * x) = b * P.act (P.theta a.val) x
      rw [P.multiply, P.multiply, mul_left_comm]
    · rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro f (rfl : f = m)
      apply LinearMap.ext
      intro x
      rw [mul_apply_eq_comp, mul_apply_eq_comp, P.multiply, P.multiply, P.simple_mul]
  rw [Subalgebra.mem_center_iff]
  intro h
  apply P.faithful
  rw [map_mul, map_mul]
  exact ((Subalgebra.mem_centralizer_iff R).mp (hc ⟨h, rfl⟩) m rfl).symm

/-- Translation equivariance determines a commuting operator by its value at one. -/
theorem central_apply (z : Subalgebra.center R H) (a : A) :
    P.act z.val a = a * P.act z.val 1 := by
  have eq := Subalgebra.mem_center_iff.mp z.property (P.theta a)
  have e := LinearMap.congr_fun (congrArg P.act eq) (1 : A)
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, P.multiply,
    P.multiply, mul_one] at e
  exact e.symm

theorem central_fixed (z : Subalgebra.center R H) :
    P.act z.val 1 ∈ invariants P.reflect := by
  refine mem_invariants.mpr fun i => (P.eigen_iff i _).mp ?_
  rw [← mul_apply_eq_comp, ← map_mul, Subalgebra.mem_center_iff.mp z.property,
    map_mul, mul_apply_eq_comp, P.eigen_one, map_smul]

def centerMap : invariants P.reflect →ₐ[R] Subalgebra.center R H :=
  (P.theta.comp (invariants P.reflect).val).codRestrict _ P.central

def center : invariants P.reflect ≃ₐ[R] Subalgebra.center R H := by
  refine AlgEquiv.ofBijective P.centerMap ⟨?_, ?_⟩
  · intro a b h
    have eq := LinearMap.congr_fun (congrArg (fun z : Subalgebra.center R H =>
      P.act z.val) h) (1 : A)
    change P.act (P.theta a.val) 1 = P.act (P.theta b.val) 1 at eq
    rw [P.multiply, P.multiply, mul_one, mul_one] at eq
    exact Subtype.ext eq
  · intro z
    refine ⟨⟨_, P.central_fixed z⟩, Subtype.ext (P.faithful (LinearMap.ext fun a => ?_))⟩
    change P.act (P.theta (P.act z.val 1)) a = P.act z.val a
    rw [P.multiply, P.central_apply z a, mul_comm]

theorem center_val (a : invariants P.reflect) : (P.center a).val = P.theta a.val := rfl

end Bernstein
end RelayProof.ForAll.LanglandsGroups.Relay
end

/- RelayProof.ForAll.LanglandsGroups.Relay.Spherical -/

/-! The same mixed module carries left Iwahori and right spherical convolution.
No order of a Weyl group or volume of a parahoric is inverted here. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGroups.Relay

variable {R A H S J : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Ring H] [Algebra R H] [Ring S] [Algebra R S] {P : Bernstein R A H J}

/-- Right convolution in the same coordinates as the cleared wall equations. -/
structure Mixed.Laws (P : Bernstein R A H J) (S : Type*) [Ring S] [Algebra R S]
    (right : Sᵐᵒᵖ →ₐ[R] Module.End R A) : Prop where
  commute : ∀ h s, Commute (P.act h) (right s)
  separates : Function.Injective (fun s : S => right (MulOpposite.op s) 1)

def Mixed (P : Bernstein R A H J) (S : Type*) [Ring S] [Algebra R S] :=
  { d : Sᵐᵒᵖ →ₐ[R] Module.End R A //
    Mixed.Laws P S d }

namespace Mixed
variable (M : Mixed P S)

def mk
    (right : Sᵐᵒᵖ →ₐ[R] Module.End R A)
    (h : Laws P S right) : Mixed P S :=
  ⟨right, h⟩

section
variable {S : Type*} [Ring S] [Algebra R S] (M : Mixed P S)

abbrev right := M.1

theorem commute : ∀ h s, Commute (P.act h) (M.right s) := M.2.commute

theorem separates : Function.Injective (fun s : S => M.right (MulOpposite.op s) 1) := M.2.separates
end

/-- The geometric obligation is descent from the simultaneous wall eigenspace.
A geometric proof can check invariance on K-orbits of G/K. -/
def Descent : Prop :=
  ∀ a, (∀ i, P.act (P.simple i) a = P.q i • a) → ∃ s : S, M.right (MulOpposite.op s) 1 = a

theorem right_apply (s : S) (a : A) :
    M.right (MulOpposite.op s) a = a * M.right (MulOpposite.op s) 1 := by
  have h := LinearMap.congr_fun (M.commute (P.theta a) (MulOpposite.op s)).eq (1 : A)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, P.multiply, P.multiply, mul_one] at h
  exact h.symm

theorem right_fixed (s : S) : M.right (MulOpposite.op s) 1 ∈ invariants P.reflect := by
  refine mem_invariants.mpr fun i => (P.eigen_iff i _).mp ?_
  rw [← mul_apply_eq_comp, (M.commute _ _).eq, mul_apply_eq_comp, P.eigen_one, map_smul]

/-- The forward transform is computed on one vector, before proving descent. -/
def transform : S →ₐ[R] invariants P.reflect where
  toFun s := ⟨_, M.right_fixed s⟩
  map_one' := by
    apply Subtype.ext
    change M.right 1 1 = (1 : A)
    rw [map_one M.right, one_apply_eq_self]
  map_mul' s t := by
    apply Subtype.ext
    change M.right (MulOpposite.op (s * t)) 1 =
      M.right (MulOpposite.op s) 1 * M.right (MulOpposite.op t) 1
    rw [MulOpposite.op_mul, map_mul, mul_apply_eq_comp, M.right_apply t]
  map_zero' := by
    apply Subtype.ext
    change M.right 0 1 = (0 : A)
    rw [map_zero M.right, LinearMap.zero_apply]
  map_add' s t := by
    apply Subtype.ext
    change M.right (MulOpposite.op (s + t)) 1 =
      M.right (MulOpposite.op s) 1 + M.right (MulOpposite.op t) 1
    rw [MulOpposite.op_add, map_add, LinearMap.add_apply]
  commutes' r := by
    apply Subtype.ext
    change M.right (algebraMap R Sᵐᵒᵖ r) 1 = algebraMap R A r
    rw [M.right.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self]

theorem injective : Function.Injective M.transform :=
  fun _ _ h => M.separates (congrArg Subtype.val h)

include M in
theorem commutative (s t : S) : s * t = t * s := by
  apply M.injective
  rw [map_mul, map_mul, mul_comm]

theorem descent_iff : M.Descent ↔ Function.Surjective M.transform := by
  constructor
  · intro h a
    obtain ⟨s, hs⟩ := h a.val (fun i => (P.eigen_iff i _).mpr (mem_invariants.mp a.property i))
    exact ⟨s, Subtype.ext hs⟩
  · intro h a ha
    obtain ⟨s, hs⟩ := h ⟨a, mem_invariants.mpr fun i => (P.eigen_iff i a).mp (ha i)⟩
    exact ⟨s, congrArg Subtype.val hs⟩

def satake (d : M.Descent) : S ≃ₐ[R] invariants P.reflect :=
  AlgEquiv.ofBijective M.transform ⟨M.injective, M.descent_iff.mp d⟩

/-- Compatibility is an equality on the whole module, already valid before surjectivity. -/
theorem compatibility (s : S) :
    P.act (P.center (M.transform s)).val = M.right (MulOpposite.op s) := by
  apply LinearMap.ext
  intro a
  rw [P.center_val, P.multiply, M.right_apply s a, mul_comm]
  rfl

def fromCenter (d : M.Descent) : Subalgebra.center R H ≃ₐ[R] S :=
  P.center.symm.trans (M.satake d).symm

theorem center_action (d : M.Descent) (z : Subalgebra.center R H) :
    M.right (MulOpposite.op (M.fromCenter d z)) = P.act z.val := by
  rw [← M.compatibility]
  change P.act (P.center ((M.satake d) ((M.satake d).symm (P.center.symm z)))).val = _
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

end Mixed
end RelayProof.ForAll.LanglandsGroups.Relay
end

/- RelayProof.ForAll.LanglandsGroups.Relay.Panel -/

/-! Local constancy of the full panel sum implies descent in good characteristic.
The coordinates in the application are functions on the right coset space G/K. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGroups.Relay

variable {R A H S J X : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Ring H] [Algebra R H] [Ring S] [Algebra R S] {P : Bernstein R A H J}

/-- A wall relates two points if they belong to a common panel.
Only constancy of the full sum Tᵢ + 1 on that panel is used. -/
structure Panels.Laws (P : Bernstein R A H J) (X : Type*)
    (read : A →ₗ[R] (X → R)) (edge : J → X → X → Prop) : Prop where
  sum_eq : ∀ i x y, edge i x y → ∀ a,
    read (P.act (P.simple i) a + a) x = read (P.act (P.simple i) a + a) y

def Panels (P : Bernstein R A H J) (X : Type*) :=
  { d : (A →ₗ[R] (X → R)) × (J → X → X → Prop) //
    Panels.Laws P X d.1 d.2 }

namespace Panels
variable (D : Panels P X)

def mk
    (read : A →ₗ[R] (X → R)) (edge : J → X → X → Prop)
    (h : Laws P X read edge) : Panels P X :=
  ⟨⟨read, edge⟩, h⟩

section
variable {X : Type*} (D : Panels P X)

abbrev read := D.1.1
abbrev edge := D.1.2

theorem sum_eq : ∀ i x y, D.edge i x y → ∀ a,
    D.read (P.act (P.simple i) a + a) x = D.read (P.act (P.simple i) a + a) y := D.2.sum_eq
end

def Connected (x y : X) : Prop := Relation.EqvGen (fun u v => ∃ i, D.edge i u v) x y

theorem panel_eq (a : A) (i : J) (h : P.act (P.simple i) a = P.q i • a)
    {x y : X} (e : D.edge i x y) :
    (P.q i + 1) * D.read a x = (P.q i + 1) * D.read a y := by
  simpa only [h, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    one_mul] using D.sum_eq i x y e a

theorem constant (reg : ∀ i, IsLeftRegular (P.q i + 1)) (a : A)
    (h : ∀ i, P.act (P.simple i) a = P.q i • a)
    {x y : X} (e : D.Connected x y) : D.read a x = D.read a y := by
  induction e with
  | rel u v he =>
    obtain ⟨i, hi⟩ := he
    exact reg i (D.panel_eq a i (h i) hi)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- The last input is an extension of K-invariant functions. It does not involve
the reflection action or a spectral transform. -/
theorem descent (M : Mixed P S) (reg : ∀ i, IsLeftRegular (P.q i + 1))
    {G : Type*} [Group G] [MulAction G X] (K : Subgroup G)
    (cover : ∀ k ∈ K, ∀ x : X, D.Connected (k • x) x)
    (extend : ∀ a : A, (∀ k ∈ K, ∀ x : X, D.read a (k • x) = D.read a x) →
      ∃ s : S, M.right (MulOpposite.op s) 1 = a) : M.Descent :=
  fun a h => extend a (fun k hk x => D.constant reg a h (cover k hk x))

end Panels
end RelayProof.ForAll.LanglandsGroups.Relay
end

/- RelayProof.ForAll.LanglandsGroups.Relay.Star -/

/-! A chamber, its finite simple walls, and the chosen special vertex.
Wall subgroups generate the spherical subgroup together with the Iwahori.
This formulation includes the empty simple set. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGroups.Relay

variable {G Ω B X J : Type*} [Group G] [Group Ω] [MulAction G B] [MulAction G X]
  {κ : G →* Ω}

/-- The sets can be obtained from a chart. Generation is a geometric input. -/
structure Star.Laws (κ : G →* Ω) (B J : Type*) [MulAction G B]
    (chamber : Set B) (vertex : Set B) (face : J → Set B) : Prop where
  inside : vertex ⊆ chamber
  between : ∀ i, vertex ⊆ face i ∧ face i ⊆ chamber
  generate : parahoric κ vertex ≤ parahoric κ chamber ⊔ ⨆ i, parahoric κ (face i)

def Star (κ : G →* Ω) (B J : Type*) [MulAction G B] :=
  { d : ((Set B) × (Set B)) × (J → Set B) //
    Star.Laws κ B J d.1.1 d.1.2 d.2 }

namespace Star
variable (D : Star κ B J)

def mk
    (chamber : Set B) (vertex : Set B) (face : J → Set B)
    (h : Laws κ B J chamber vertex face) : Star κ B J :=
  ⟨⟨⟨chamber, vertex⟩, face⟩, h⟩

section
variable {B J : Type*} [MulAction G B] (D : Star κ B J)

abbrev chamber := D.1.1.1
abbrev vertex := D.1.1.2
abbrev face := D.1.2

theorem inside : D.vertex ⊆ D.chamber := D.2.inside

theorem between : ∀ i, D.vertex ⊆ D.face i ∧ D.face i ⊆ D.chamber := D.2.between

theorem generate : parahoric κ D.vertex ≤ parahoric κ D.chamber ⊔ ⨆ i, parahoric κ (D.face i) :=
  D.2.generate
end

abbrev I := parahoric κ D.chamber
abbrev K := parahoric κ D.vertex
abbrev wall (i : J) := parahoric κ (D.face i)

theorem inc : D.I ≤ D.K := face_le κ D.inside

theorem generated : D.I ⊔ ⨆ i, D.wall i = D.K :=
  le_antisymm (sup_le D.inc (iSup_le fun i => face_le κ (D.between i).1)) D.generate

/-- On a space with trivial chamber action the first condition is automatic.
On the mixed Hecke space it follows from membership of the kernel. -/
theorem invariant {T : Type*} (f : X → T)
    (small : ∀ g ∈ D.I, ∀ x, f (g • x) = f x)
    (step : ∀ i, ∀ g ∈ D.wall i, ∀ x, f (g • x) = f x) :
    ∀ g ∈ D.K, ∀ x, f (g • x) = f x := by
  let L : Subgroup G := {
    carrier := {g | ∀ x, f (g • x) = f x}
    one_mem' := fun x => congrArg f (one_smul _ x)
    mul_mem' := fun {g h} hg hh x => by rw [mul_smul, hg, hh]
    inv_mem' := fun {g} hg x => (hg (g⁻¹ • x)).symm.trans (congrArg f (smul_inv_smul g x)) }
  have h : D.K ≤ L := D.generate.trans
    (sup_le (fun g hg => small g hg) (iSup_le fun i g hg => step i g hg))
  exact fun g hg => h hg

variable {R A H S : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Ring H] [Algebra R H] [Ring S] [Algebra R S] {P : Bernstein R A H J}

def panels (read : A →ₗ[R] (X → R))
    (avg : ∀ i, ∀ g ∈ D.wall i, ∀ x a,
      read (P.act (P.simple i) a + a) (g • x) = read (P.act (P.simple i) a + a) x) :
    Panels P X :=
  Panels.mk read (fun i x y => ∃ g ∈ D.wall i, g • y = x) {
    sum_eq := by
      rintro i _ y ⟨g, hg, rfl⟩ a
      exact avg i g hg y a }

/-- If there is a finite simple wall it already contains the chamber
subgroup. Its orbits and the other wall orbits generate every vertex orbit. -/
theorem connected [Nonempty J] (read : A →ₗ[R] (X → R))
    (avg : ∀ i, ∀ g ∈ D.wall i, ∀ x a,
      read (P.act (P.simple i) a + a) (g • x) = read (P.act (P.simple i) a + a) x) :
    ∀ g ∈ D.K, ∀ x, (D.panels (P := P) read avg).Connected (g • x) x := by
  let f := Quot.mk (fun u v => ∃ i, (D.panels (P := P) read avg).edge i u v)
  have edge (i : J) (g : G) (hg : g ∈ D.wall i) (x : X) : f (g • x) = f x :=
    Quot.sound ⟨i, g, hg, rfl⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  intro g hg x
  exact Quot.eq.mp (D.invariant f (fun h hh => edge j h (face_le κ (D.between j).2 hh))
    edge g hg x)

theorem descent (M : Mixed P S) (read : A →ₗ[R] (X → R))
    (reg : ∀ i, IsLeftRegular (P.q i + 1))
    (small : ∀ a, ∀ g ∈ D.I, ∀ x, read a (g • x) = read a x)
    (avg : ∀ i, ∀ g ∈ D.wall i, ∀ x a,
      read (P.act (P.simple i) a + a) (g • x) = read (P.act (P.simple i) a + a) x)
    (extend : ∀ a : A, (∀ g ∈ D.K, ∀ x, read a (g • x) = read a x) →
      ∃ s : S, M.right (MulOpposite.op s) 1 = a) : M.Descent := by
  intro a ha
  apply extend
  refine D.invariant _ (small a) (fun i g hg x => reg i ?_)
  exact (D.panels (P := P) read avg).panel_eq a i (ha i) ⟨g, hg, rfl⟩

end Star
end RelayProof.ForAll.LanglandsGroups.Relay

/-- A parahoric generation test using only invariant subsets of the group.
For the reverse implication it suffices to take the generated subgroup itself.
The chamber term keeps the test valid when the wall family is empty. -/
theorem RelayProof.ForAll.LanglandsGroups.Relay.parahoric_generation :
    ∀ (G Ω X J : Type) [Group G] [Group Ω] [MulAction G X]
      (κ : G →* Ω) (C F : Set X) (E : J → Set X),
    F ⊆ C → (∀ i, F ⊆ E i ∧ E i ⊆ C) →
    let K := fun S : Set X => fixingSubgroup G S ⊓ κ.ker
    K C ⊔ (⨆ i, K (E i)) = K F ↔
      ∀ f : G → Prop, (∀ h ∈ K C, ∀ g, f (h * g) = f g) →
        (∀ i, ∀ h ∈ K (E i), ∀ g, f (h * g) = f g) →
        ∀ h ∈ K F, ∀ g, f (h * g) = f g := by
  intro G Ω X J _ _ _ κ C F E inside between K
  constructor
  · intro eq f small step
    let D : RelayProof.ForAll.LanglandsGroups.Relay.Star κ X J :=
      .mk C F E ⟨inside, between, le_of_eq eq.symm⟩
    exact D.invariant f small step
  · intro test
    let H := K C ⊔ (⨆ i, K (E i))
    have stable (h : G) (hh : h ∈ H) (g : G) : (h * g ∈ H) = (g ∈ H) := by
      apply propext
      exact ⟨fun hg => by simpa using H.mul_mem (H.inv_mem hh) hg, H.mul_mem hh⟩
    have small : K C ≤ H := le_sup_left
    have panel (i : J) : K (E i) ≤ H :=
      (le_iSup (fun j => K (E j)) i).trans le_sup_right
    have large : K F ≤ H := by
      intro h hh
      have e := test (fun g => g ∈ H) (fun x hx => stable x (small hx))
        (fun i x hx => stable x (panel i hx)) h hh 1
      simpa using e.mpr H.one_mem
    exact (RelayProof.ForAll.LanglandsGroups.Relay.Star.mk (κ := κ) C F E ⟨inside, between, large⟩).generated
end

/- RelayProof.ForAll.LanglandsGroups.Relay.Presentation -/

/-! Comparing a second algebra of operators with the Bernstein model.
Only the second algebra needs a new generation argument. Faithfulness is
required on the mixed space, never on its simultaneous eigenspace. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGroups.Relay.Bernstein

variable {R A H E S J : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Ring H] [Algebra R H] [Ring E] [Algebra R E] [Ring S] [Algebra R S]

/-- Test the reverse containment on any algebra generating set. -/
structure Presentation (P : Bernstein R A H J) (ρ : E →ₐ[R] Module.End R A) : Prop where
  faithful : Function.Injective ρ
  contains : P.act.range ≤ ρ.range
  generate : ∃ U : Set E, Algebra.adjoin R U = ⊤ ∧ ∀ u ∈ U, ρ u ∈ P.act.range

namespace Presentation
variable {P : Bernstein R A H J} {ρ : E →ₐ[R] Module.End R A} (h : P.Presentation ρ)

include h in
theorem same_range : ρ.range = P.act.range := by
  obtain ⟨U, hU, test⟩ := h.generate
  have le : Algebra.adjoin R U ≤ P.act.range.comap ρ := Algebra.adjoin_le test
  rw [hU] at le
  refine le_antisymm ?_ h.contains
  rintro _ ⟨u, rfl⟩
  exact le (show u ∈ (⊤ : Subalgebra R E) from trivial)

def identify : E ≃ₐ[R] H :=
  ((AlgEquiv.ofInjective ρ h.faithful).trans
    (Subalgebra.equivOfEq _ _ h.same_range)).trans (AlgEquiv.ofInjective P.act P.faithful).symm

theorem action (x : E) : P.act (h.identify x) = ρ x :=
  congrArg Subtype.val ((AlgEquiv.ofInjective P.act P.faithful).apply_symm_apply
    ((Subalgebra.equivOfEq _ _ h.same_range) ((AlgEquiv.ofInjective ρ h.faithful) x)))

theorem unique (e : E ≃ₐ[R] H) (w : ∀ x, P.act (e x) = ρ x) : e = h.identify :=
  AlgEquiv.ext fun x => P.faithful ((w x).trans (h.action x).symm)

variable (M : Mixed P S) (d : M.Descent)

/-- On the center the identification is characterized by equality of actions. -/
def center : Subalgebra.center R E ≃ₐ[R] S :=
  (Subalgebra.centerCongr h.identify).trans (M.fromCenter d)

theorem center_action (z : Subalgebra.center R E) :
    M.right (MulOpposite.op (h.center M d z)) = ρ z.val :=
  (M.center_action d (Subalgebra.centerCongr h.identify z)).trans (h.action z.val)

theorem center_iff (z : Subalgebra.center R E) (s : S) :
    h.center M d z = s ↔ M.right (MulOpposite.op s) 1 = ρ z.val 1 := by
  rw [← h.center_action M d z]
  exact ⟨fun e => by rw [e], fun e => M.separates e.symm⟩

end Presentation
end RelayProof.ForAll.LanglandsGroups.Relay.Bernstein
end

/- RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy -/

/-! Unramified transfer and the spherical fundamental lemma with specified
orbital measures. The orbital sums are over rational classes, not over elements.
X indexes G-classes and Y indexes strongly G-regular stable H-classes. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy

variable {R A B P Q X Y : Type*} [CommRing R]
  [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [Ring P] [Ring Q] [Algebra R P] [Algebra R Q]

/-- Pullback on the two spectral algebras determines the test-function transfer. -/
def transfer (s : A ≃ₐ[R] P) (t : B ≃ₐ[R] Q) (η : P →ₐ[R] Q) : A →ₐ[R] B :=
  t.symm.toAlgHom.comp (η.comp s.toAlgHom)

theorem transfer_spec (s : A ≃ₐ[R] P) (t : B ≃ₐ[R] Q) (η : P →ₐ[R] Q) (f : A) :
    t (transfer s t η f) = η (s f) :=
  t.apply_symm_apply _

theorem transfer_unique (s : A ≃ₐ[R] P) (t : B ≃ₐ[R] Q) (η : P →ₐ[R] Q) (b : A →ₐ[R] B)
    (h : ∀ f, t (b f) = η (s f)) : b = transfer s t η :=
  AlgHom.ext fun f => t.injective ((h f).trans (transfer_spec s t η f).symm)

theorem transfer_comp {D T : Type*} [Ring D] [Algebra R D] [Ring T] [Algebra R T]
    (s : A ≃ₐ[R] P) (t : B ≃ₐ[R] Q) (u : D ≃ₐ[R] T) (η : P →ₐ[R] Q) (ξ : Q →ₐ[R] T) :
    (transfer t u ξ).comp (transfer s t η) = transfer s u (ξ.comp η) := by
  apply transfer_unique
  intro f
  rw [AlgHom.comp_apply, transfer_spec, transfer_spec, AlgHom.comp_apply]

/-- Relative invariants take values in a group depending on the stable class.
The absolute normalization is specified at just one match in each nonempty fibre.
This model does not assert existence of canonical endoscopic data. -/
def Factors (R : Type*) [CommRing R] (rel : Y → X → Prop) (C : Y → Type*)
    [∀ y, Group (C y)] :=
  { inv : ∀ y, {x // rel y x} → {x // rel y x} → C y //
      ∀ y a b c, inv y a b * inv y b c = inv y a c } ×
    (∀ y, C y →* Rˣ) × (∀ y, Nonempty {x // rel y x} → {x // rel y x} × Rˣ)

namespace Factors
variable {rel : Y → X → Prop} {C : Y → Type*} [∀ y, Group (C y)]
  (D : Factors R rel C)

def mk (inv : ∀ y, {x // rel y x} → {x // rel y x} → C y)
    (cocycle : ∀ y a b c, inv y a b * inv y b c = inv y a c)
    (character : ∀ y, C y →* Rˣ)
    (anchor : ∀ y, Nonempty {x // rel y x} → {x // rel y x} × Rˣ) :
    Factors R rel C :=
  ⟨⟨inv, cocycle⟩, character, anchor⟩

section
variable {R : Type*} [CommRing R] {rel : Y → X → Prop} {C : Y → Type*}
  [∀ y, Group (C y)] (D : Factors R rel C)

abbrev inv := D.1.1
abbrev character := D.2.1
abbrev anchor := D.2.2

theorem cocycle : ∀ y a b c, D.inv y a b * D.inv y b c = D.inv y a c := D.1.2
end

def delta (y : Y) (x : {x // rel y x}) : Rˣ :=
  let a := D.anchor y ⟨x⟩
  a.2 * D.character y (D.inv y a.1 x)

theorem change_base (y : Y) (a b : {x // rel y x}) :
    D.delta y a * D.character y (D.inv y a b) = D.delta y b := by
  unfold delta
  dsimp only
  rw [mul_assoc, ← map_mul, D.cocycle]

theorem at_anchor (y : Y) (h : Nonempty {x // rel y x}) :
    D.delta y (D.anchor y h).1 = (D.anchor y h).2 := by
  have e (a : {x // rel y x}) : D.inv y a a = 1 :=
    mul_left_cancel ((D.cocycle y a a a).trans (mul_one _).symm)
  unfold delta
  dsimp only
  rw [e, map_one, mul_one]

theorem unique (y : Y) (d : {x // rel y x} → Rˣ)
    (ratio : ∀ a b, d a * D.character y (D.inv y a b) = d b)
    (base : ∀ h, d (D.anchor y h).1 = (D.anchor y h).2) : d = D.delta y := by
  funext x
  rw [← ratio (D.anchor y ⟨x⟩).1 x, base]
  rfl

/-- For test functions on all rational classes a missing match has coefficient zero. -/
def coefficient (y : Y) [DecidablePred (rel y)] (x : X) : R :=
  if h : rel y x then (D.delta y ⟨x, h⟩).val else 0

theorem nonzero_iff [Nontrivial R] (y : Y) [DecidablePred (rel y)] (x : X) :
    D.coefficient y x ≠ 0 ↔ rel y x := by
  unfold coefficient
  split
  · exact iff_of_true (Units.ne_zero _) ‹_›
  · simp [*]

variable [∀ y, Fintype {x // rel y x}] (O : X → A →ₗ[R] R) (SO : Y → B →ₗ[R] R)
  (b : A →ₐ[R] B)

def weighted (y : Y) : A →ₗ[R] R :=
  ∑ x : {x // rel y x}, (D.delta y x).val • O x.val

theorem weighted_apply (y : Y) (f : A) :
    D.weighted O y f = ∑ x : {x // rel y x}, (D.delta y x).val * O x.val f := by
  simp only [weighted, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Linear orbital forms must use the measures associated with the chosen anchor. -/
def Fundamental : Prop := ∀ y, (SO y).comp b.toLinearMap = D.weighted O y

theorem unmatched (h : D.Fundamental O SO b) (y : Y) (none : ∀ x, ¬ rel y x) (f : A) :
    SO y (b f) = 0 := by
  have : IsEmpty {x // rel y x} := ⟨fun x => none x.val x.property⟩
  exact (LinearMap.congr_fun (h y) f).trans ((D.weighted_apply O y f).trans
    (Fintype.sum_empty _))

/-- The local orbital comparison is needed on a linear basis, with no assumption
that orbital integration is multiplicative. -/
theorem on_basis {Λ : Type*} (T : Module.Basis Λ R A) :
    D.Fundamental O SO b ↔ ∀ y i, SO y (b (T i)) =
      ∑ x : {x // rel y x}, (D.delta y x).val * O x.val (T i) := by
  constructor
  · exact fun h y i => (LinearMap.congr_fun (h y) (T i)).trans (D.weighted_apply O y _)
  · exact fun h y => T.ext (fun i => (h y i).trans (D.weighted_apply O y _).symm)

end Factors
end RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy
end

/- RelayProof.ForAll.LanglandsGroups.Relay.Trace -/

/-! An optional finite trace criterion for the orbital identity.
The products need not be invertible, and the block dimensions may vary.
A geometric comparison of traces can also be supplied directly on a basis. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy.Factors
open Matrix

variable {R A B X Y : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {rel : Y → X → Prop} {C : Y → Type*} [∀ y, Group (C y)] (D : Factors R rel C)
  [∀ y, Fintype {x // rel y x}] (O : X → A →ₗ[R] R) (SO : Y → B →ₗ[R] R)
  (b : A →ₐ[R] B)

def blocks (y : Y) (m : {x // rel y x} → ℕ)
    (T : ∀ x, Matrix (Fin (m x)) (Fin (m x)) R) :=
  letI := Classical.typeDecidableEq {x // rel y x}
  blockDiagonal' (fun x => (D.delta y x).val • T x)

/-- The stable operator and the weighted block operator factor in opposite orders.
This is sufficient for the trace calculation, and is a separate input. -/
structure TraceModel.Laws (y : Y) (f : A) (n : ℕ) (m : {x // rel y x} → ℕ)
    (stable : Matrix (Fin n) (Fin n) R)
    (orbit : ∀ x, Matrix (Fin (m x)) (Fin (m x)) R)
    (L : Matrix (Fin n) (Σ x, Fin (m x)) R) (U : Matrix (Σ x, Fin (m x)) (Fin n) R) : Prop where
  stable_trace : SO y (b f) = stable.trace
  orbit_trace : ∀ x, O x.val f = (orbit x).trace
  forward : L * U = stable
  reverse : U * L = D.blocks y m orbit

def TraceModel (y : Y) (f : A) :=
  Σ n : ℕ, Σ m : {x // rel y x} → ℕ,
    { d : (Matrix (Fin n) (Fin n) R × (∀ x, Matrix (Fin (m x)) (Fin (m x)) R)) ×
        Matrix (Fin n) (Σ x, Fin (m x)) R × Matrix (Σ x, Fin (m x)) (Fin n) R //
      TraceModel.Laws D O SO b y f n m d.1.1 d.1.2 d.2.1 d.2.2 }

namespace TraceModel
variable {D O SO b} {y : Y} {f : A} (p : D.TraceModel O SO b y f)

def mk (n : ℕ) (m : {x // rel y x} → ℕ)
    (stable : Matrix (Fin n) (Fin n) R)
    (orbit : ∀ x, Matrix (Fin (m x)) (Fin (m x)) R)
    (L : Matrix (Fin n) (Σ x, Fin (m x)) R) (U : Matrix (Σ x, Fin (m x)) (Fin n) R)
    (h : Laws D O SO b y f n m stable orbit L U) : D.TraceModel O SO b y f :=
  ⟨n, m, ⟨⟨stable, orbit⟩, L, U⟩, h⟩

abbrev n : ℕ := p.1
abbrev m : {x // rel y x} → ℕ := p.2.1
abbrev stable : Matrix (Fin p.n) (Fin p.n) R := p.2.2.1.1.1
abbrev orbit : ∀ x, Matrix (Fin (p.m x)) (Fin (p.m x)) R := p.2.2.1.1.2
abbrev L : Matrix (Fin p.n) (Σ x, Fin (p.m x)) R := p.2.2.1.2.1
abbrev U : Matrix (Σ x, Fin (p.m x)) (Fin p.n) R := p.2.2.1.2.2

theorem stable_trace : SO y (b f) = p.stable.trace := p.2.2.2.stable_trace

theorem orbit_trace : ∀ x, O x.val f = (p.orbit x).trace := p.2.2.2.orbit_trace

theorem forward : p.L * p.U = p.stable := p.2.2.2.forward

theorem reverse : p.U * p.L = D.blocks y p.m p.orbit := p.2.2.2.reverse

end TraceModel

theorem trace_match (y : Y) (f : A) (p : D.TraceModel O SO b y f) :
    SO y (b f) = D.weighted O y f := by
  rw [p.stable_trace, ← p.forward, trace_mul_comm, p.reverse, D.weighted_apply]
  let := Classical.typeDecidableEq {x // rel y x}
  unfold blocks
  rw [trace_blockDiagonal']
  apply Finset.sum_congr rfl
  intro x _
  rw [trace_smul, p.orbit_trace, smul_eq_mul]

theorem of_trace_models {Λ : Type*} (T : Module.Basis Λ R A)
    (data : ∀ y i, D.TraceModel O SO b y (T i)) : D.Fundamental O SO b :=
  fun y => T.ext (fun i => D.trace_match O SO b y _ (data y i))

end RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy.Factors
end

/- RelayProof.ForAll.LanglandsGroups.Relay.Rational -/

/-! Relative invariants for a rational element with abelian geometric centralizer.
The acting group here is discrete. Continuity for a profinite group and the
choice of a duality character are separate questions. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy
open groupCohomology

structure Cartan.Laws (Γ G T : Type) [Group Γ] [Group G] [CommGroup T]
    [MulDistribMulAction Γ G] [MulDistribMulAction Γ T]
    (δ : G) (ι : T →* G) : Prop where
  fixed : ∀ σ : Γ, σ • δ = δ
  faithful : Function.Injective ι
  equivariant : ∀ (σ : Γ) t, ι (σ • t) = σ • ι t
  full : ι.range = Subgroup.centralizer {δ}

def Cartan (Γ G T : Type) [Group Γ] [Group G] [CommGroup T]
    [MulDistribMulAction Γ G] [MulDistribMulAction Γ T] :=
  { d : (G) × (T →* G) //
    Cartan.Laws Γ G T d.1 d.2 }

namespace Cartan
variable {Γ G T : Type} [Group Γ] [Group G] [CommGroup T]
  [MulDistribMulAction Γ G] [MulDistribMulAction Γ T]
variable (A : Cartan Γ G T)

def mk
    (δ : G) (ι : T →* G)
    (h : Laws Γ G T δ ι) : Cartan Γ G T :=
  ⟨⟨δ, ι⟩, h⟩

abbrev δ := A.1.1
abbrev ι := A.1.2

theorem fixed : ∀ σ : Γ, σ • A.δ = A.δ := A.2.fixed

theorem faithful : Function.Injective A.ι := A.2.faithful

theorem equivariant : ∀ (σ : Γ) t, A.ι (σ • t) = σ • A.ι t := A.2.equivariant

theorem full : A.ι.range = Subgroup.centralizer {A.δ} := A.2.full

end Cartan

namespace Cartan

variable {Γ G T : Type} [Group Γ] [Group G] [CommGroup T]
  [MulDistribMulAction Γ G] [MulDistribMulAction Γ T] (A : Cartan Γ G T)

def conjugate (z : G) : G := z * A.δ * z⁻¹

abbrev Frame := {z : G // ∀ σ : Γ, σ • A.conjugate z = A.conjugate z}

theorem same (z w : G) :
    A.conjugate z = A.conjugate w ↔ ∃ t, A.ι t = w⁻¹ * z := by
  rw [← MonoidHom.mem_range, A.full, Subgroup.mem_centralizer_singleton_iff]
  change z * A.δ * z⁻¹ = w * A.δ * w⁻¹ ↔ (w⁻¹ * z) * A.δ = A.δ * (w⁻¹ * z)
  rw [mul_inv_eq_iff_eq_mul, mul_assoc w⁻¹, inv_mul_eq_iff_eq_mul]
  simp only [mul_assoc]

theorem in_torus (z : A.Frame) (σ : Γ) : ∃ t, A.ι t = z.val⁻¹ * (σ • z.val) := by
  apply (A.same _ _).mp
  have h := z.property σ
  simpa only [conjugate, smul_mul', smul_inv', A.fixed] using h

def defect (z : A.Frame) (σ : Γ) := (A.in_torus z σ).choose

theorem move (z : A.Frame) (σ : Γ) : σ • z.val = z.val * A.ι (A.defect z σ) :=
  (eq_inv_mul_iff_mul_eq.mp (A.in_torus z σ).choose_spec).symm

theorem law (z : A.Frame) : IsMulCocycle₁ (A.defect z) := by
  intro σ τ
  rw [mul_comm]
  apply A.faithful
  apply mul_left_cancel (a := z.val)
  rw [← A.move, mul_smul, A.move z τ, smul_mul', A.move z σ, map_mul,
    A.equivariant, mul_assoc]

def obstruction (z : A.Frame) : H1 (Rep.ofMulDistribMulAction Γ T) :=
  H1π _ (cocyclesOfIsMulCocycle₁ (A.law z))

theorem obstruction_eq (z w : A.Frame) :
    A.obstruction z = A.obstruction w ↔
      ∃ t : T, ∀ σ : Γ, σ • t / t = A.defect z σ / A.defect w σ := by
  rw [obstruction, obstruction, H1π_eq_iff, coboundaries₁, LinearMap.mem_range]
  exact exists_congr fun _ => funext_iff

def Rational (z w : A.Frame) : Prop :=
  ∃ g : G, (∀ σ : Γ, σ • g = g) ∧ g * A.conjugate w.val * g⁻¹ = A.conjugate z.val

theorem frame_change (z w : A.Frame) (g : G) (t : T)
    (hz : z.val = g * w.val * A.ι t) (σ : Γ) :
    σ • g = g ↔ σ • t / t = A.defect z σ / A.defect w σ := by
  have h := A.move z σ
  rw [hz, smul_mul', smul_mul', A.move w, ← A.equivariant] at h
  simp only [mul_assoc, ← map_mul] at h
  rw [div_eq_div_iff_mul_eq_mul, mul_comm (σ • t), mul_comm (A.defect z σ)]
  constructor
  · intro hg
    rw [hg] at h
    exact A.faithful (mul_left_cancel (mul_left_cancel h))
  · intro he
    rw [he] at h
    exact mul_right_cancel h

/-- Choice of a geometric conjugator disappears exactly up to rational conjugacy.
No claim that every cohomology class occurs is needed. -/
theorem classify (z w : A.Frame) :
    A.obstruction z = A.obstruction w ↔ A.Rational z w := by
  rw [A.obstruction_eq]
  have move_point (g : G) : A.conjugate (g * w.val) = g * A.conjugate w.val * g⁻¹ := by
    simp only [conjugate, mul_inv_rev, mul_assoc]
  constructor
  · rintro ⟨t, ht⟩
    let g := z.val * (w.val * A.ι t)⁻¹
    have hz : z.val = g * w.val * A.ι t := by
      rw [mul_assoc, ← mul_inv_eq_iff_eq_mul]
    refine ⟨g, fun σ => (A.frame_change z w g t hz σ).mpr (ht σ), ?_⟩
    rw [← move_point, eq_comm, A.same]
    exact ⟨t, eq_inv_mul_iff_mul_eq.mpr hz.symm⟩
  · rintro ⟨g, hg, e⟩
    rw [← move_point, eq_comm, A.same] at e
    obtain ⟨t, ht⟩ := e
    exact ⟨t, fun σ => (A.frame_change z w g t (eq_inv_mul_iff_mul_eq.mp ht).symm σ).mp (hg σ)⟩

/-- The image consists precisely of classes that become trivial in the
ambient group. The test works for any chosen cocycle representative. -/
theorem image_iff (c : cocycles₁ (Rep.ofMulDistribMulAction Γ T)) :
    H1π _ c ∈ Set.range A.obstruction ↔
    ∃ z : G, ∀ σ : Γ, A.ι (Additive.toMul (c σ)) = z⁻¹ * (σ • z) := by
  constructor
  · rintro ⟨w, e⟩
    have h : ∃ t : T, ∀ σ : Γ,
        σ • t / t = (Additive.toMul (c σ) : T) / A.defect w σ := by
      rw [eq_comm, obstruction, H1π_eq_iff, coboundaries₁, LinearMap.mem_range] at e
      exact (exists_congr fun _ => funext_iff).mp e
    obtain ⟨t, ht⟩ := h
    refine ⟨w.val * A.ι t, fun σ => ?_⟩
    have eq := (div_eq_div_iff_mul_eq_mul.mp (ht σ)).symm
    rw [mul_comm _ t, mul_comm (σ • t)] at eq
    rw [eq_inv_mul_iff_mul_eq, smul_mul', A.move, ← A.equivariant,
      mul_assoc, mul_assoc, ← map_mul, ← map_mul, eq]
  · rintro ⟨z, hz⟩
    have fixed (σ : Γ) : σ • A.conjugate z = A.conjugate z := by
      have e := (A.same (σ • z) z).mpr ⟨_, hz σ⟩
      simpa only [conjugate, smul_mul', smul_inv', A.fixed] using e
    let w : A.Frame := ⟨z, fixed⟩
    refine ⟨w, congrArg (H1π (Rep.ofMulDistribMulAction Γ T)) ?_⟩
    apply cocycles₁_ext
    intro σ
    exact Additive.toMul.injective (A.faithful (((A.in_torus w σ).choose_spec).trans
      (hz σ).symm))

/-- Rational classes of rational points in this single geometric orbit. -/
abbrev Classes := Quotient (Setoid.ker A.obstruction)

theorem same_class (z w : A.Frame) :
    (Quotient.mk (Setoid.ker A.obstruction) z : A.Classes) = Quotient.mk _ w ↔ A.Rational z w :=
  Quotient.eq.trans (A.classify z w)

def invariant : A.Classes ↪ H1 (Rep.ofMulDistribMulAction Γ T) where
  toFun := Quotient.lift A.obstruction fun _ _ h => h
  inj' := Quotient.ind₂ fun _ _ e => Quotient.sound e

end Cartan

/-- The relative invariant is defined on rational classes themselves.
Empty fibres need no base point in the geometric group. -/
def Factors.ofClasses {Γ G : Type} {X Y R : Type*} [Group Γ] [Group G] [MulDistribMulAction Γ G]
    [CommRing R] {T : Y → Type} [∀ y, CommGroup (T y)] [∀ y, MulDistribMulAction Γ (T y)]
    {rel : Y → X → Prop}
    (A : ∀ y, Nonempty {x // rel y x} → Cartan Γ G (T y))
    (point : ∀ y (x : {x // rel y x}), (A y ⟨x⟩).Classes)
    (χ : ∀ y, Multiplicative (H1 (Rep.ofMulDistribMulAction Γ (T y))) →* Rˣ)
    (base : ∀ y, Nonempty {x // rel y x} → {x // rel y x} × Rˣ) :
    Factors R rel (fun y => Multiplicative (H1 (Rep.ofMulDistribMulAction Γ (T y)))) :=
  Factors.mk
    (fun y x x' => (Multiplicative.ofAdd ((A y ⟨x⟩).invariant (point y x)))⁻¹ *
      Multiplicative.ofAdd ((A y ⟨x'⟩).invariant (point y x')))
    (fun _ _ _ _ => by rw [mul_assoc, mul_inv_cancel_left]) χ base

end RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy
end

/- RelayProof.ForAll.LanglandsGroups.Relay.Determinant -/

/-! A concrete kernel for the reduced building of a general linear group.
In the determinant quotient, the residual scalar cannot have finite order. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGroups.Relay.Determinant
open Matrix
open scoped Matrix

variable {R F n : Type*} [CommRing R] [Field F] [Algebra R F] [Fintype n] [DecidableEq n]

abbrev units (R F : Type*) [CommRing R] [Field F] [Algebra R F] : Rˣ →* Fˣ :=
  Units.map (algebraMap R F).toMonoidHom

def kappa (R : Type*) [CommRing R] [Algebra R F] : GL n F →* Fˣ ⧸ (units R F).range :=
  (QuotientGroup.mk' _).comp GeneralLinearGroup.det

theorem kappa_one (g : GL n F) :
    kappa R g = 1 ↔ GeneralLinearGroup.det g ∈ (units R F).range :=
  QuotientGroup.eq_one_iff _

theorem integral (u : GL n R) :
    kappa R (GeneralLinearGroup.map (algebraMap R F) u) = 1 := by
  rw [kappa_one]
  refine ⟨GeneralLinearGroup.det u, Units.ext ?_⟩
  change algebraMap R F u.val.det = (u.val.map (algebraMap R F)).det
  exact RingHom.map_det _ _

variable [IsFractionRing R F] [IsIntegrallyClosed R]

theorem unit_of_pow {m : ℕ} (hm : 0 < m) (c : Fˣ)
    (h : c ^ m ∈ (units R F).range) : c ∈ (units R F).range := by
  have lift (z : Fˣ) (hz : z ^ m ∈ (units R F).range) :
      ∃ r : R, algebraMap R F r = z.val := by
    obtain ⟨u, hu⟩ := hz
    apply IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hm
    rw [← Units.val_pow_eq_pow_val, ← hu]
    exact isIntegral_algebraMap
  obtain ⟨a, ha⟩ := lift c h
  obtain ⟨b, hb⟩ := lift c⁻¹ (by rw [inv_pow]; exact (units R F).range.inv_mem h)
  have hab : a * b = 1 := by
    apply IsFractionRing.injective R F
    rw [map_mul, ha, hb, Units.mul_inv, map_one]
  exact ⟨Units.mkOfMulEqOne a b hab, Units.ext ha⟩

theorem scalar_iff [Nonempty n] (c : Fˣ) :
    kappa R (GeneralLinearGroup.scalar n c) = 1 ↔ c ∈ (units R F).range := by
  rw [kappa_one, GeneralLinearGroup.det_scalar]
  exact ⟨unit_of_pow Fintype.card_pos c, fun h => (units R F).range.pow_mem h _⟩

end RelayProof.ForAll.LanglandsGroups.Relay.Determinant
end

/- RelayProof.ForAll.LanglandsGroups.Relay.Release -/

/-! An entry point for unramified transfer before full Satake surjectivity.
A spectral pullback and explicit lifts on one linear basis suffice. -/

noncomputable section
namespace RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy

variable {R A B P Q Λ : Type*} [CommRing R]
  [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [Ring P] [Ring Q] [Algebra R P] [Algebra R Q]

structure Lifts.Laws (s : A →ₐ[R] P) (t : B →ₐ[R] Q) (η : P →ₐ[R] Q)
    (T : Module.Basis Λ R A)
    (image : Λ → B) : Prop where
  injective : Function.Injective t
  spectral : ∀ i, t (image i) = η (s (T i))

def Lifts (s : A →ₐ[R] P) (t : B →ₐ[R] Q) (η : P →ₐ[R] Q)
    (T : Module.Basis Λ R A) :=
  { d : Λ → B //
    Lifts.Laws s t η T d }

namespace Lifts
variable {s : A →ₐ[R] P} {t : B →ₐ[R] Q} {η : P →ₐ[R] Q} {T : Module.Basis Λ R A}
variable (p : Lifts s t η T)

def mk
    (image : Λ → B)
    (h : Laws s t η T image) : Lifts s t η T :=
  ⟨image, h⟩

abbrev image := p.1

include p in
theorem injective : Function.Injective t := p.2.injective

theorem spectral : ∀ i, t (p.image i) = η (s (T i)) := p.2.spectral

end Lifts

namespace Lifts
variable {s : A →ₐ[R] P} {t : B →ₐ[R] Q} {η : P →ₐ[R] Q}
  {T : Module.Basis Λ R A} (p : Lifts s t η T)

theorem extend (x : A) : t (T.constr R p.image x) = η (s x) := by
  have h : t.toLinearMap.comp (T.constr R p.image) = (η.comp s).toLinearMap := by
    apply T.ext
    intro i
    rw [LinearMap.comp_apply, Module.Basis.constr_basis]
    exact p.spectral i
  exact LinearMap.congr_fun h x

def hom : A →ₐ[R] B :=
  AlgHom.ofLinearMap (T.constr R p.image)
    (p.injective (by rw [p.extend, map_one, map_one, map_one]))
    (fun x y => p.injective (by rw [p.extend, map_mul t, p.extend, p.extend, map_mul, map_mul]))

theorem apply_basis (i : Λ) : p.hom (T i) = p.image i := T.constr_basis R p.image i

theorem unique (b : A →ₐ[R] B) (h : ∀ x, t (b x) = η (s x)) : b = p.hom :=
  AlgHom.ext fun x => p.injective ((h x).trans (p.extend x).symm)

theorem agrees (s : A ≃ₐ[R] P) (t : B ≃ₐ[R] Q)
    (u : Lifts s.toAlgHom t.toAlgHom η T) :
    u.hom = transfer s t η := transfer_unique s t η _ u.extend

variable {X Y : Type*} {rel : Y → X → Prop} {C : Y → Type*} [∀ y, Group (C y)]
  (D : Factors R rel C) [∀ y, Fintype {x // rel y x}]
  (O : X → A →ₗ[R] R) (SO : Y → B →ₗ[R] R)

theorem orbital :
    D.Fundamental O SO p.hom ↔ ∀ y i, SO y (p.image i) =
      ∑ x : {x // rel y x}, (D.delta y x).val * O x.val (T i) := by
  rw [D.on_basis O SO _ T]
  simp only [p.apply_basis]

end Lifts

/-- Injectivity comes from right convolution. Lifting a basis of the source
requires no prior knowledge of a preimage for every invariant on the target. -/
def mixedLifts {E H J : Type*} [CommRing E] [Algebra R E] [Ring H] [Algebra R H]
    {W : Bernstein R E H J} (s : A →ₐ[R] P) (M : Mixed W B)
    (η : P →ₐ[R] invariants W.reflect) (T : Module.Basis Λ R A)
    (image : Λ → B) (hs : ∀ i, M.transform (image i) = η (s (T i))) :
    Lifts s M.transform η T :=
  Lifts.mk image ⟨M.injective, hs⟩

end RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy

/-- The center comparison stated entirely in terms of the given operators.
Evaluation at the unit supplies uniqueness, including over coefficient rings
in which a parahoric volume need not be invertible. -/
theorem RelayProof.ForAll.LanglandsGroups.Relay.mixed_center_criterion :
    ∀ (R A H S J : Type) [CommRing R] [CommRing A] [Algebra R A]
      [Ring H] [Algebra R H] [Ring S] [Algebra R S]
      (act : H →ₐ[R] Module.End R A) (theta : A →ₐ[R] H) (simple : J → H)
      (reflect : J → A →ₐ[R] A) (q : J → R) (den num : J → A)
      (right : MulOpposite S →ₐ[R] Module.End R A),
    Function.Injective act →
    (∀ a b, act (theta a) b = a * b) →
    act.range ≤ Algebra.adjoin R
      (Set.range (Algebra.lmul R A) ∪ Set.range (fun i => act (simple i))) →
    (∀ i, IsLeftRegular (den i)) → (∀ i, IsLeftRegular (num i)) →
    (∀ i a, den i * act (simple i) a =
      (den i * algebraMap R A (q i) - num i) * a + num i * reflect i a) →
    (∀ h s, Commute (act h) (right s)) →
    Function.Injective (fun s : S => right (MulOpposite.op s) 1) →
    (∀ a, (∀ i, act (simple i) a = q i • a) → ∃ s : S, right (MulOpposite.op s) 1 = a) →
    ∃! e : Subalgebra.center R H ≃ₐ[R] S, ∀ z, right (MulOpposite.op (e z)) = act z.val := by
  intro R A H S J _ _ _ _ _ _ _ act theta simple reflect q den num right
    faithful multiply generate cancelDen cancelNum cleared commute separates descent
  let P := RelayProof.ForAll.LanglandsGroups.Relay.Bernstein.mk act theta simple reflect q den num
    ⟨faithful, multiply, generate, cancelDen, cancelNum, cleared⟩
  let M : RelayProof.ForAll.LanglandsGroups.Relay.Mixed P S :=
    RelayProof.ForAll.LanglandsGroups.Relay.Mixed.mk right ⟨commute, separates⟩
  have d : M.Descent := descent
  refine ⟨M.fromCenter d, M.center_action d, ?_⟩
  intro e he
  apply AlgEquiv.ext
  intro z
  exact separates (LinearMap.congr_fun ((he z).trans (M.center_action d z).symm) 1)

/-- Simultaneously determine the test-function transfer and its normalized
factors. The remaining condition is an explicit orbital identity on each
basis vector, with one normalization per nonempty fibre. -/
theorem RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy.normalized_transfer :
    ∀ (R A B P X Y Λ : Type) [CommRing R] [Ring A] [Algebra R A]
      [Ring B] [Algebra R B] [Ring P] [Algebra R P]
      (s : A →ₐ[R] P) (t : B →ₐ[R] P) (T : Module.Basis Λ R A) (g : Λ → B)
      (rel : Y → X → Prop) [∀ y, Fintype {x // rel y x}]
      (C : Y → Type) [∀ y, Group (C y)]
      (c : ∀ y, {x // rel y x} → {x // rel y x} → C y)
      (χ : ∀ y, C y →* Rˣ) (a : ∀ y, Nonempty {x // rel y x} → {x // rel y x} × Rˣ)
      (O : X → A →ₗ[R] R) (SO : Y → B →ₗ[R] R),
    Function.Injective t → (∀ i, t (g i) = s (T i)) →
    (∀ y x z w, c y x z * c y z w = c y x w) →
    ((∃! p : (A →ₐ[R] B) × (∀ y, {x // rel y x} → Rˣ),
      (∀ f, t (p.1 f) = s f) ∧ (∀ y x z, p.2 y x * χ y (c y x z) = p.2 y z) ∧
      (∀ y h, p.2 y (a y h).1 = (a y h).2) ∧
      ∀ y f, SO y (p.1 f) = ∑ x : {x // rel y x}, (p.2 y x).val * O x.val f) ↔
    ∀ y i, SO y (g i) = ∑ x : {x // rel y x},
      ((a y ⟨x⟩).2 * χ y (c y (a y ⟨x⟩).1 x)).val * O x.val (T i)) := by
  intro R A B P X Y Λ _ _ _ _ _ _ _ s t T g rel _ C _ c χ a O SO inj spec cocycle
  let D : RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy.Factors R rel C := .mk c cocycle χ a
  let L : RelayProof.ForAll.LanglandsGroups.Relay.Endoscopy.Lifts s t (AlgHom.id R P) T := .mk g ⟨inj, spec⟩
  constructor
  · rintro ⟨⟨b, d⟩, ⟨hb, hd, ha, he⟩, _⟩
    have eb : b = L.hom := L.unique b hb
    have ed : d = D.delta := funext fun y => D.unique y (d y) (hd y) (ha y)
    subst b d
    exact (L.orbital D O SO).mp fun y =>
      LinearMap.ext fun f => (he y f).trans (D.weighted_apply O y f).symm
  · intro h
    have orb := (L.orbital D O SO).mpr h
    refine ⟨⟨L.hom, D.delta⟩, ⟨L.extend, D.change_base, D.at_anchor, ?_⟩, ?_⟩
    · exact fun y f => (LinearMap.congr_fun (orb y) f).trans (D.weighted_apply O y f)
    · rintro ⟨b, d⟩ ⟨hb, hd, ha, _⟩
      exact Prod.ext (L.unique b hb) (funext fun y => D.unique y (d y) (hd y) (ha y))
end
