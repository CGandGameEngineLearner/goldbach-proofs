import Conjectures.Liuxiv.GeneralLinearRectangularRadical
import Conjectures.Liuxiv.FunctionFieldColumnTransform
import Conjectures.Liuxiv.ProductPeriodAverage

/-!
# Rational points and compact quotients of rectangular radicals

Liu, 2612.0205v1, p. 63, Type A. The upper-right rectangular
radical has a closed inclusion into the full upper unipotent group.
Adjoin a truncated column at a time to obtain compactness modulo
rational points, using only a surjection at each step.
-/

noncomputable section
namespace Liuxiv.FunctionFieldRectangularQuotient

open Matrix Topology MeasureTheory GeneralLinearLastColumn GeneralLinearRectangularRadical
open FunctionFieldColumnTransform FunctionFieldVectorFourier UnipotentPeriodAverage
open UnitriangularWhittakerCharacter UnipotentGroupExtension PrincipalAdeleDiscreteness

abbrev Block (r n : ℕ) (R : Type*) [CommRing R] := ↥(radical r n R)

variable (r n : ℕ) (R : Type*) [CommRing R]

def incl : Block r n R →* upper n R :=
  Subgroup.inclusion (show radical r n R ≤ upper n R from fun g hg => inside_upper r g hg)

theorem val_incl (a : Block r n R) : (incl r n R a).val = a.val := rfl

theorem trivial (hr : n ≤ r) (a : Block r n R) : a = 1 :=
  Subtype.ext (inside_eq r a.val a.property hr)

def pair (hr : r ≤ n) : Block r n R × V n R →* Block r (n+1) R :=
  MonoidHom.mk' (fun p => ⟨insertCol (head r p.2) * grow p.1.val,
    inside_mul r _ _ (inside_insert r p.2 hr) (inside_grow r _ p.1.property)⟩)
    (by
      rintro ⟨g,x⟩ ⟨t,y⟩
      apply Subtype.ext
      change insertCol (head r (x * y)) * grow (g.val * t.val) =
        insertCol (head r x) * grow g.val * (insertCol (head r y) * grow t.val)
      rw [map_mul,map_mul,map_mul,mul_assoc,mul_assoc,← mul_assoc (grow g.val),
        central_head r g.val g.property,mul_assoc])

theorem pair_apply (hr : r ≤ n) (a : Block r n R) (x : V n R) :
    (pair r n R hr (a,x)).val = insertCol (head r x) * grow a.val := rfl

theorem pair_surjective (hr : r ≤ n) : Function.Surjective (pair r n R hr) := by
  intro g
  obtain ⟨a,x,ha,he⟩ := factor r _ g.property
  exact ⟨(⟨a,ha⟩,x),Subtype.ext he.symm⟩

variable [TopologicalSpace R] [IsTopologicalRing R]

theorem pair_continuous (hr : r ≤ n) : Continuous (pair r n R hr) := by
  apply continuous_induced_rng.mpr
  exact (insert_continuous.comp ((head_continuous r).comp continuous_snd)).mul
    (grow_continuous.comp (continuous_subtype_val.comp continuous_fst))

variable [T2Space R]

omit [IsTopologicalRing R] in
theorem radical_closed : IsClosed (radical r n R : Set (GL (Fin n) R)) := by
  change IsClosed {g : GL (Fin n) R | ∀ i j : Fin n, r ≤ i.val ∨ j.val < r →
    g.val i j = (1 : Matrix (Fin n) (Fin n) R) i j}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const


omit [IsTopologicalRing R] in
theorem incl_closed : IsClosedEmbedding (incl r n R) :=
  IsClosedEmbedding.of_comp
    (IsEmbedding.subtypeVal (p := fun g : GL (Fin n) R => g ∈ upper n R))
    (IsClosedEmbedding.subtypeVal (p := fun g : GL (Fin n) R => g ∈ radical r n R)
      (radical_closed r n R))

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F)

abbrev A (k F : Type*) [Field k] [Field F] [Algebra k F] (r n : ℕ) :=
  Block r n (FunctionFieldAdeleRing k F)

def lattice : Subgroup (A k F r n) :=
  (UnitriangularAdeleQuotient.rationalPoints n h).comap (incl r n _)

theorem lattice_iff (a : A k F r n) :
    a ∈ lattice r n h ↔ ∃ b : Block r n F, embed h n b.val = a.val := by
  unfold lattice
  rw [Subgroup.mem_comap,UnitriangularAdeleQuotient.rational_iff]
  constructor
  · rintro ⟨b,hb⟩
    have he : embed h n b.val = a.val := Units.ext (Matrix.ext hb)
    have hi := (inside_reflect r (diagonalEmbedding h) (diagonalEmbedding_injective h) b.val).mp
    exact ⟨⟨b.val,hi (he.symm ▸ show inside r a.val from a.property)⟩,he⟩
  rintro ⟨b,hb⟩
  exact ⟨incl r n F b,fun i j => congrArg (fun x : G k F n => x.val i j) hb⟩

theorem lattice_closed : IsClosed (lattice r n h : Set (A k F r n)) :=
  (UnitriangularAdeleQuotient.rational_closed n h).preimage (incl_closed r n _).continuous

theorem separated : T2Space (A k F r n ⧸ lattice r n h) := by
  have := lattice_closed r n h
  infer_instance

include h in
theorem exhaustion : UnipotentPeriodAverage.CompactExhaustion (A k F r n) :=
  UnitaryWeightQuotient.Pattern.pullback_exhaustion _ (incl_closed r n _)
    (UnitriangularAdeleQuotient.adelic_exhaustion n h)

theorem pair_mem (hr : r ≤ n) (u : A k F r n × Vec k F n)
    (hu : u ∈ (lattice r n h).prod (points h n)) :
    pair r n _ hr u ∈ lattice r (n+1) h := by
  rcases u with ⟨a,x⟩
  obtain ⟨b,hb⟩ := (lattice_iff r n h a).mp hu.1
  obtain ⟨y,rfl⟩ := (FunctionFieldVectorFourier.rational_iff h n x).mp hu.2
  let z : V n F := fun i => Multiplicative.ofAdd (y i)
  refine (lattice_iff r (n+1) h _).mpr ⟨pair r n F hr (b,z),?_⟩
  rw [pair_apply,pair_apply,map_mul,embed_grow,hb]
  change GeneralLinearGroup.map (diagonalEmbedding h) (insertCol (head r z)) * _ = _
  rw [← insert_map,← head_map]
  rfl


theorem pair_lattice (hr : r ≤ n) :
    ((lattice r n h).prod (points h n)).map (pair r n _ hr) = lattice r (n+1) h := by
  apply le_antisymm
  · exact Subgroup.map_le_iff_le_comap.mpr fun u hu => pair_mem r n h hr u hu
  intro g hg
  obtain ⟨b,hb⟩ := (lattice_iff r (n+1) h _).mp hg
  obtain ⟨⟨a,y⟩,rfl⟩ := pair_surjective r n F hr b
  let t : A k F r n :=
    ⟨embed h n a.val,inside_map r (diagonalEmbedding h) _ a.property⟩
  let w : Fin n → F := fun i => (y i).toAdd
  refine ⟨(t,rationalVector h n w),⟨(lattice_iff r n h t).mpr ⟨a,rfl⟩,rational_mem h n w⟩,?_⟩
  apply Subtype.ext
  rw [← hb,pair_apply,pair_apply,map_mul,embed_grow]
  change _ = GeneralLinearGroup.map (diagonalEmbedding h) (insertCol (head r y)) * _
  rw [← insert_map,← head_map]
  rfl

theorem compact_step (hr : r ≤ n) [CompactSpace (A k F r n ⧸ lattice r n h)] :
    CompactSpace (A k F r (n+1) ⧸ lattice r (n+1) h) := by
  have := FunctionFieldVectorFourier.quotient_compact h n
  obtain ⟨K,hK,hrep⟩ := ProductPeriodAverage.representatives (lattice r n h) (points h n)
    (exhaustion r n h) (pi_exhaustion (Fin n) (adele_exhaustion h))
  let p := pair r n (FunctionFieldAdeleRing k F) hr
  let q := QuotientGroup.mk (s := lattice r (n+1) h)
  have he : (q ∘ p) '' (K : Set (A k F r n × Vec k F n)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨u,rfl⟩ := pair_surjective r n _ hr g
    obtain ⟨a,ha,b,hu⟩ := hrep u⁻¹
    have hu' : u = b.val⁻¹ * a⁻¹ := by
      apply inv_injective
      rw [hu]
      simp
    refine ⟨b.val⁻¹,K.inv_mem b.property,?_⟩
    change q (p b.val⁻¹) = q (p u)
    rw [hu',map_mul,map_inv p a]
    exact (QuotientGroup.mk_mul_of_mem _ ((lattice r (n+1) h).inv_mem
      (pair_mem r n h hr a ha))).symm
  apply isCompact_univ_iff.mp
  rw [← he]
  exact hK.image (QuotientGroup.continuous_mk.comp (pair_continuous r n _ hr))

theorem compact : CompactSpace (A k F r n ⧸ lattice r n h) := by
  induction n with
  | zero =>
    have : Subsingleton (A k F r 0) :=
      ⟨fun a b => (trivial r _ _ (Nat.zero_le r) a).trans (trivial r _ _ (Nat.zero_le r) b).symm⟩
    infer_instance
  | succ m ih =>
    by_cases hr : r ≤ m
    · exact compact_step r m h hr
    have : Subsingleton (A k F r (m+1)) :=
      ⟨fun a b => (trivial r _ _ (by omega) a).trans (trivial r _ _ (by omega) b).symm⟩
    infer_instance


variable [MeasurableSpace (A k F r n ⧸ lattice r n h)] [BorelSpace (A k F r n ⧸ lattice r n h)]

theorem probability :
    ∃! μ : Measure (A k F r n ⧸ lattice r n h), IsProbabilityMeasure μ ∧ μ.Regular ∧
      SMulInvariantMeasure (A k F r n) (A k F r n ⧸ lattice r n h) μ := by
  have := compact r n h
  have := separated r n h
  exact UnipotentQuotientMeasure.quotient_probability _ (exhaustion r n h)

theorem full_probability :
    ∃ μ : Measure (A k F r n ⧸ lattice r n h), IsProbabilityMeasure μ ∧ μ.Regular ∧
      SMulInvariantMeasure (A k F r n) (A k F r n ⧸ lattice r n h) μ ∧
      μ.support = Set.univ ∧ Normalized (lattice r n h) (average (lattice r n h) μ) := by
  have := compact r n h
  have := separated r n h
  have he := exhaustion r n h
  obtain ⟨hp,hr,hi⟩ := UnipotentQuotientMeasure.probability_spec (lattice r n h) he
  exact ⟨_,hp,hr,hi,UnipotentQuotientMeasure.full_support _ he,
    UnipotentQuotientMeasure.canonical_normalized _ he⟩

omit [MeasurableSpace (A k F r n ⧸ lattice r n h)] [BorelSpace (A k F r n ⧸ lattice r n h)] in
theorem mean_exists : ∃ M, Normalized (lattice r n h) M := by
  let := borel (A k F r n ⧸ lattice r n h)
  have : BorelSpace (A k F r n ⧸ lattice r n h) := ⟨rfl⟩
  obtain ⟨μ,_,_,_,_,hm⟩ := full_probability r n h
  exact ⟨_,hm⟩

end Liuxiv.FunctionFieldRectangularQuotient
end
