import New.Congruences.FirstOrder.RitterWeiss
import Lib.General.Algebra.FittingIdealExact

/-!
# Changing the local complexes of a Tate square: the cokernel on `∇`

Team T1 (Brumer–Stark conclusions), dyadic statement, node M4 of
`erh/designs/brumer-stark-dependency-map-erh-11.md`, algebraic part.

Dasgupta–Kakde–Silliman–Wang (arXiv 2310.16399), Lemma 2.3 and §4.6: when a real place is moved
from `Σ'` to `Σ`, or an unramified prime is added to `Σ`, the local complex of the Ritter–Weiss
construction is enlarged while the global complex stays the same; the Fitting ideal of `∇` is
multiplied by the Fitting ideal of the first cohomology of the quotient of the local complexes
(`2`, respectively `1 - σ⁻¹`).  Here, for two Tate squares `P`, `P'` with the same global
complex and a compatible map `(i₀, i₁)` of the local complexes:

* `nablaMap : Nabla P → Nabla P'` and `nablaCoker : Nabla P' → L₁' / (i₁ L₁ + loc' L₀')`;
* `nablaMap_nablaCoker_exact`: the sequence `Nabla P → Nabla P' → L₁' / (i₁ L₁ + loc' L₀')` is
  exact;
* `nablaCoker_surjective`: the second map is onto when the comparison `b : L₁ → G₁` of `P` is
  onto (in the source: `Σ` is not empty, and one place of `Σ` already maps onto `ℤ[G]`);
* `fitt_nabla_mul_le`: hence `Fitt (Nabla P) · Fitt (L₁' / (i₁ L₁ + loc' L₀')) ≤ Fitt (Nabla P')`,
  the inclusion needed to carry `Θ / 2^t ∈ Fitt (∇)` from the minimal pair `(Σ, Σ')` of the
  source to the pair used for `ERH.DKSWAtTwoInput` (real places and dyadic places in `Σ`).

* `mul_mem_fitt_nabla`: when that quotient is cyclic and killed by `a`:
  `a · Fitt (Nabla P) ⊆ Fitt (Nabla P')` (`a = c - 1`, i.e. `-2` on minus parts, for a real place;
  `a = σ - 1` for an unramified prime).

Next consumer: the arithmetic squares of node M2 (erh-18) for two sets of places.
-/

namespace New.OddPart.RitterWeiss

open LinearMap

variable {R L₀ L₁ L₀' L₁' G₀ G₁ : Type*} [Ring R]
  [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup L₀'] [Module R L₀'] [AddCommGroup L₁'] [Module R L₁']
  [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁]

/-- A map of Tate squares with the same global complex. -/
structure LocalMap (P : TateSquare R L₀ L₁ G₀ G₁) (P' : TateSquare R L₀' L₁' G₀ G₁) where
  /-- the map in degree zero -/
  i₀ : L₀ →ₗ[R] L₀'
  /-- the map in degree one -/
  i₁ : L₁ →ₗ[R] L₁'
  glob_eq : ∀ y, P'.glob y = P.glob y
  loc_comm : ∀ x, P'.loc (i₀ x) = i₁ (P.loc x)
  v_comm : ∀ x, P'.v (i₀ x) = P.v x
  b_comm : ∀ x, P'.b (i₁ x) = P.b x

variable {P : TateSquare R L₀ L₁ G₀ G₁} {P' : TateSquare R L₀' L₁' G₀ G₁} (f : LocalMap P P')

/-- The induced map on cycles. -/
def LocalMap.cyclesMap : cycles P →ₗ[R] cycles P' :=
  ((f.i₁.prodMap LinearMap.id).comp (cycles P).subtype).codRestrict _ fun z ↦
    (mem_cycles P' _).2 <| by
      show P'.b (f.i₁ z.val.1) = P'.glob z.val.2
      rw [f.b_comm, f.glob_eq]
      exact (mem_cycles P _).1 z.property

/-- The induced map on the modules `∇`. -/
def nablaMap : Nabla P →ₗ[R] Nabla P' :=
  (range (boundary P)).mapQ (range (boundary P')) f.cyclesMap <| by
    rintro _ ⟨x, rfl⟩
    refine ⟨f.i₀ x, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact f.loc_comm x
    · exact f.v_comm x

/-- The local component of a cycle of `P'` modulo the image of the local complex of `P` and the
local boundaries. -/
def nablaCoker : Nabla P' →ₗ[R] L₁' ⧸ (range f.i₁ ⊔ range P'.loc) :=
  (range (boundary P')).liftQ
    ((range f.i₁ ⊔ range P'.loc).mkQ.comp ((fst R L₁' G₀).comp (cycles P').subtype)) <| by
    rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right ⟨x, rfl⟩)

/-- Exactness of `Nabla P → Nabla P' → L₁' / (i₁ L₁ + loc' L₀')`. -/
theorem nablaMap_nablaCoker_exact : Function.Exact (nablaMap f) (nablaCoker f) := by
  intro z
  constructor
  · intro hz
    obtain ⟨w, rfl⟩ := (range (boundary P')).mkQ_surjective z
    have hw : w.val.1 ∈ range f.i₁ ⊔ range P'.loc := (Submodule.Quotient.mk_eq_zero _).1 hz
    obtain ⟨_, ⟨x₁, rfl⟩, _, ⟨l, rfl⟩, hx⟩ := Submodule.mem_sup.1 hw
    have hcyc : (x₁, w.val.2 - P'.v l) ∈ cycles P := by
      rw [mem_cycles]
      show P.b x₁ = P.glob (w.val.2 - P'.v l)
      rw [← f.b_comm, ← f.glob_eq, map_sub, ← P'.comm, ← (mem_cycles P' _).1 w.property, ← hx,
        map_add, add_sub_cancel_right]
    refine ⟨(range (boundary P)).mkQ ⟨_, hcyc⟩, ?_⟩
    apply (Submodule.Quotient.eq _).2
    refine ⟨-l, Subtype.ext (Prod.ext ?_ ?_)⟩
    · show P'.loc (-l) = f.i₁ x₁ - w.val.1
      rw [← hx, map_neg]
      abel
    · show P'.v (-l) = w.val.2 - P'.v l - w.val.2
      rw [map_neg]
      abel
  · rintro ⟨a, rfl⟩
    obtain ⟨w, rfl⟩ := (range (boundary P)).mkQ_surjective a
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left ⟨w.val.1, rfl⟩)

/-- Every new local class lifts to a global cycle precisely when its image in degree one can be
adjusted by an old local family and a global boundary. -/
theorem nablaCoker_surjective_iff :
    Function.Surjective (nablaCoker f) ↔ range P'.b ≤ range P.b ⊔ range P'.glob := by
  constructor
  · intro onto y hy
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨t, ht⟩ := onto ((range f.i₁ ⊔ range P'.loc).mkQ x)
    obtain ⟨z, rfl⟩ := (range (boundary P')).mkQ_surjective t
    have hz : x - z.val.1 ∈ range f.i₁ ⊔ range P'.loc :=
      (Submodule.Quotient.eq _).mp ht.symm
    obtain ⟨_, ⟨a,rfl⟩, _, ⟨c,rfl⟩, hadj⟩ := Submodule.mem_sup.mp hz
    have hx : x = (f.i₁ a + P'.loc c) + z.val.1 := by rw [hadj,sub_add_cancel]
    refine Submodule.mem_sup.mpr ⟨_, ⟨a,rfl⟩, _, ⟨P'.v c + z.val.2,rfl⟩, ?_⟩
    rw [hx]
    simp only [map_add, f.b_comm, P'.comm, (mem_cycles P' _).mp z.property, add_assoc]
  · intro h t
    obtain ⟨x,rfl⟩ := (range f.i₁ ⊔ range P'.loc).mkQ_surjective t
    obtain ⟨_, ⟨a,rfl⟩, _, ⟨g,rfl⟩, hadj⟩ := Submodule.mem_sup.mp (h (mem_range_self P'.b x))
    have hcyc : (x - f.i₁ a, g) ∈ cycles P' := by
      apply (mem_cycles P' _).mpr
      change P'.b (x - f.i₁ a) = P'.glob g
      rw [map_sub, f.b_comm, ← hadj, add_sub_cancel_left]
    refine ⟨(range (boundary P')).mkQ ⟨_,hcyc⟩, ?_⟩
    change (range f.i₁ ⊔ range P'.loc).mkQ (x - f.i₁ a) = (range f.i₁ ⊔ range P'.loc).mkQ x
    rw [map_sub, sub_eq_self]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left ⟨a,rfl⟩)

/-- The cokernel map is onto when the comparison `b` of `P` is onto. -/
theorem nablaCoker_surjective (hb : Function.Surjective P.b) :
    Function.Surjective (nablaCoker f) :=
  (nablaCoker_surjective_iff f).mpr (by rw [range_eq_top.mpr hb,top_sup_eq]; exact le_top)

/-- **Fitting ideals under a change of the local complexes** (the inclusion of Lemma 2.3 of the
source that annihilation needs). -/
theorem fitt_nabla_mul_le {R : Type} [CommRing R] {L₀ L₁ L₀' L₁' G₀ G₁ : Type*}
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₀'] [Module R L₀'] [AddCommGroup L₁'] [Module R L₁']
    [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁]
    {P : TateSquare R L₀ L₁ G₀ G₁} {P' : TateSquare R L₀' L₁' G₀ G₁} (f : LocalMap P P')
    (hb : Function.Surjective P.b) [Module.Finite R (Nabla P)] [Module.Finite R (Nabla P')]
    [Module.Finite R (L₁' ⧸ (range f.i₁ ⊔ range P'.loc))] :
    New.Selmer.fitt R (Nabla P) * New.Selmer.fitt R (L₁' ⧸ (range f.i₁ ⊔ range P'.loc)) ≤
      New.Selmer.fitt R (Nabla P') :=
  New.Selmer.fitt_mul_le_of_exact (nablaMap f) (nablaCoker f) (nablaCoker_surjective f hb)
    (nablaMap_nablaCoker_exact f)

/-- An element killing a generator of a cyclic module lies in its Fitting ideal. -/
theorem mem_fitt_of_smul_generator_eq_zero {R : Type} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] [Module.Finite R M] (x : M) (hx : Submodule.span R {x} = ⊤) {a : R}
    (ha : a • x = 0) : a ∈ New.Selmer.fitt R M := by
  have hφ : Submodule.span R (Set.range fun _ : Unit ↦ x) = ⊤ := by
    rw [Set.range_const]
    exact hx
  rw [New.Selmer.fitt_eq (fun _ : Unit ↦ x) hφ]
  have h := New.Selmer.fittingIdeal.det_mem (N := New.Selmer.relations R fun _ : Unit ↦ x)
    (B := fun _ _ ↦ a) fun _ ↦ New.Selmer.mem_relations.2 (by simpa using ha)
  convert h using 1
  exact (Matrix.det_eq_elem_of_subsingleton (fun _ _ : Unit ↦ a) ()).symm

/-- **Lemma 2.3 of the source, the inclusion, in the cyclic case.** If the quotient
`L₁' / (i₁ L₁ + loc' L₀')` is generated by the class of `x` and `a x` lies in `i₁ L₁ + loc' L₀'`
(for a real place moved into `Σ`: `a = c - 1`, which is `-2` on minus parts; for an unramified
prime added to `Σ`: `a = σ - 1`), then `a · Fitt (Nabla P) ⊆ Fitt (Nabla P')`. -/
theorem mul_mem_fitt_nabla {R : Type} [CommRing R] {L₀ L₁ L₀' L₁' G₀ G₁ : Type*}
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₀'] [Module R L₀'] [AddCommGroup L₁'] [Module R L₁']
    [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁]
    {P : TateSquare R L₀ L₁ G₀ G₁} {P' : TateSquare R L₀' L₁' G₀ G₁} (f : LocalMap P P')
    (hb : Function.Surjective P.b) [Module.Finite R (Nabla P)] [Module.Finite R (Nabla P')]
    (x : L₁') (hx : ∀ y : L₁', ∃ r : R, y - r • x ∈ range f.i₁ ⊔ range P'.loc) {a : R}
    (ha : a • x ∈ range f.i₁ ⊔ range P'.loc) {θ : R} (hθ : θ ∈ New.Selmer.fitt R (Nabla P)) :
    a * θ ∈ New.Selmer.fitt R (Nabla P') := by
  have hgen : Submodule.span R {(range f.i₁ ⊔ range P'.loc).mkQ x} = ⊤ := by
    refine top_le_iff.1 fun t _ ↦ ?_
    obtain ⟨y, rfl⟩ := (range f.i₁ ⊔ range P'.loc).mkQ_surjective t
    obtain ⟨r, hr⟩ := hx y
    rw [Submodule.mem_span_singleton]
    refine ⟨r, ?_⟩
    rw [← map_smul]
    exact ((Submodule.Quotient.eq _).2 hr).symm
  have : Module.Finite R (L₁' ⧸ (range f.i₁ ⊔ range P'.loc)) :=
    ⟨⟨{(range f.i₁ ⊔ range P'.loc).mkQ x}, by rw [Finset.coe_singleton]; exact hgen⟩⟩
  have h1 : a ∈ New.Selmer.fitt R (L₁' ⧸ (range f.i₁ ⊔ range P'.loc)) :=
    mem_fitt_of_smul_generator_eq_zero _ hgen
      (by rw [← map_smul]; exact (Submodule.Quotient.mk_eq_zero _).2 ha)
  rw [mul_comm]
  exact fitt_nabla_mul_le f hb (Ideal.mul_mem_mul hθ h1)

end New.OddPart.RitterWeiss
