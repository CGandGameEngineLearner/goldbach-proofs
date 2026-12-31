import Conjectures.Liuxiv.UnitriangularColumnExtension
import Conjectures.Liuxiv.UnitaryRationalQuotient

/-!
# Rational upper unitriangular points and integration by columns

Liu, 2612.0205v1, pp. 62 and 145.
Reduce compactness to the additive quotient of the coefficient ring.
The integral of a smooth lattice-invariant function is an iterated
average, peeling off one vector kernel at a time. The section is on
the right, so no assumption of normality of the lattice is needed.
-/

noncomputable section
namespace Liuxiv.UnitriangularAdeleQuotient

open Matrix MeasureTheory Topology
open UnitriangularWhittakerCharacter UnitriangularColumnExtension
open UnipotentGroupExtension UnipotentPeriodAverage PrincipalAdeleDiscreteness
open UnitaryWeightQuotient

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (S : Subring R) (n : ℕ)

def vectors : Subgroup (Fin n → Multiplicative R) :=
  Subgroup.pi Set.univ fun _ => S.toAddSubgroup.toSubgroup

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem intersection :
    (lattice S (n+1)).subgroupOf drop.ker = (vectors S n).comap kernelEquiv.toMonoidHom :=
  kernel_lattice S

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem zero_unique (g : upper 0 R) : g = 1 :=
  UnitriangularColumnExtension.ext fun i => Fin.elim0 i

variable (hR : UnipotentPeriodAverage.CompactExhaustion (Multiplicative R))

include hR in
theorem kernel_exhaustion :
    UnipotentPeriodAverage.CompactExhaustion (drop (n := n) (R := R)).ker :=
  Pattern.pullback_exhaustion (kernelEquiv (R := R) (n := n)).toMonoidHom
    (kernel_closed (R := R) (n := n)) (pi_exhaustion (Fin n) hR)

omit [IsTopologicalRing R] in
include hR in
theorem coefficient_neighborhoods : WeaklyLocallyCompactSpace R := by
  constructor
  intro x
  obtain ⟨U,ho,hu,hs⟩ := hR _ (isCompact_singleton (x := Multiplicative.ofAdd x))
  exact ⟨_,hu,ho.mem_nhds (hs (Set.mem_singleton _))⟩

variable [T2Space R]

include hR in
theorem exhaustion : UnipotentPeriodAverage.CompactExhaustion (upper n R) := by
  have := coefficient_neighborhoods hR
  induction n with
  | zero =>
    intro C _
    have : Subsingleton (upper 0 R) := ⟨fun x y => (zero_unique x).trans (zero_unique y).symm⟩
    exact ⟨⊤,isOpen_univ,isCompact_univ,Set.subset_univ C⟩
  | succ n ih =>
    have := locally_compact (n := n+1) (R := R)
    exact UnipotentGroupExtension.extension drop quotient_drop (kernel_exhaustion n hR) ih

variable [CompactSpace (Multiplicative R ⧸ S.toAddSubgroup.toSubgroup)]

omit [T2Space R] in
include hR in
theorem kernel_quotient :
    CompactSpace ((drop (n := n) (R := R)).ker ⧸
      (lattice S (n+1)).subgroupOf drop.ker) := by
  rw [intersection]
  have : CompactSpace ((Fin n → Multiplicative R) ⧸ vectors S n) :=
    pi_quotient (Fin n) _ hR
  exact Pattern.compact_comap (kernelEquiv (R := R) (n := n)).toMonoidHom
    (kernel_closed (R := R) (n := n)) kernelEquiv.surjective
    (vectors S n) (pi_exhaustion (Fin n) hR)

include hR in
theorem quotient_compact :
    CompactSpace (upper n R ⧸ lattice S n) := by
  have := coefficient_neighborhoods hR
  induction n with
  | zero =>
    have : Subsingleton (upper 0 R) := ⟨fun x y => (zero_unique x).trans (zero_unique y).symm⟩
    infer_instance
  | succ n ih =>
    have := kernel_quotient S n hR
    have := locally_compact (n := n+1) (R := R)
    have : CompactSpace (upper n R ⧸ (lattice S (n+1)).map drop) := by
      rw [map_lattice]
      exact ih
    exact UnipotentGroupExtension.quotient_compact drop quotient_drop
      (kernel_exhaustion n hR) (exhaustion n hR) (lattice S (n+1))

omit [T2Space R] in
include hR in
theorem vector_normalized (hs : IsClosed (S : Set R)) :
    ∃ M, Normalized (vectors S n) M := by
  let V := Fin n → Multiplicative R
  let Γ := vectors S n
  have : CompactSpace (V ⧸ Γ) := pi_quotient (Fin n) _ hR
  have : IsClosed (Γ : Set V) := isClosed_set_pi fun _ _ => hs.preimage continuous_toAdd
  let _ := borel (V ⧸ Γ)
  have : BorelSpace (V ⧸ Γ) := ⟨rfl⟩
  exact ⟨_, UnipotentQuotientMeasure.canonical_normalized Γ (pi_exhaustion (Fin n) hR)⟩

variable (A : ∀ m : ℕ, ((Fin m → Multiplicative R) → ℂ) → ℂ)

def byColumns : ∀ m : ℕ, (upper m R → ℂ) → ℂ :=
  Nat.rec (motive := fun m => (upper m R → ℂ) → ℂ) (fun f => f 1)
    (fun m rest f => rest (fun x => A m (fun v =>
      f ((kernelEquiv.symm v).val * sectionHom x))))

omit [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] in
theorem byColumns_zero (f : upper 0 R → ℂ) : byColumns A 0 f = f 1 := rfl

omit [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] in
theorem byColumns_succ (f : upper (n+1) R → ℂ) :
    byColumns A (n+1) f = byColumns A n (fun x => A n (fun v =>
      f ((kernelEquiv.symm v).val * sectionHom x))) := rfl

omit [T2Space R] [CompactSpace (Multiplicative R ⧸ S.toAddSubgroup.toSubgroup)] in
theorem kernel_normalized (ha : Normalized (vectors S n) (A n)) :
    Normalized ((lattice S (n+1)).subgroupOf drop.ker)
      (fun f => A n (f ∘ kernelEquiv.symm)) := by
  refine UnitaryRationalQuotient.transport (vectors S n) _
    (kernelEquiv (R := R) (n := n)).symm
    (kernelHomeo (R := R) (n := n)).symm.continuous ?_ ha
  intro x hx
  rw [intersection,Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact hx

include hR in
theorem columns_normalized (ha : ∀ m, Normalized (vectors S m) (A m)) :
    Normalized (lattice S n) (byColumns A n) := by
  induction n with
  | zero =>
    constructor
    · intro c
      rfl
    · intro f g _ _
      rfl
    · intro f _ x
      rw [zero_unique x, byColumns_zero, byColumns_zero, mul_one]
  | succ n ih =>
    have := kernel_quotient S n hR
    have := quotient_compact S (n+1) hR
    have hj : Normalized ((lattice S (n+1)).map drop) (byColumns A n) := by
      rw [map_lattice]
      exact ih
    exact PeriodIntegrationStages.iterated_normalized (lattice S (n+1)) drop sectionHom
      UnitriangularColumnExtension.split quotient_drop (kernel_exhaustion n hR)
      (kernel_normalized S n A (ha n)) hj

omit [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] in
theorem join_factor (x : upper n R) (v : Fin n → Multiplicative R) :
    (kernelEquiv.symm v).val * sectionHom x =
      UnitriangularColumnExtension.join x (fun i => (v i).toAdd) := by
  change UnitriangularColumnExtension.join 1 _ * sectionHom x = _
  rw [section_apply]
  apply ext_column
  · rw [map_mul, drop_join, drop_join, drop_join, one_mul]
  · funext i
    rw [column_mul]
    simp [column_join]

omit [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] in
theorem byColumns_join (f : upper (n+1) R → ℂ) :
    byColumns A (n+1) f = byColumns A n (fun x => A n (fun v =>
      f (UnitriangularColumnExtension.join x (fun i => (v i).toAdd)))) := by
  simp only [byColumns_succ, join_factor]

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [Algebra (RatFunc k) L]
    (H : IsGlobalFunctionField k L)

def rationalPoints : Subgroup (upper n (FunctionFieldAdeleRing k L)) :=
  lattice (diagonalEmbedding H).range n

theorem rational_iff (g : upper n (FunctionFieldAdeleRing k L)) :
    g ∈ rationalPoints n H ↔ ∃ a : upper n L,
      ∀ i j, diagonalEmbedding H (a.val.val i j) = g.val.val i j := by
  constructor
  · intro hg
    change ∀ i j, ∃ a : L, diagonalEmbedding H a = g.val.val i j at hg
    choose u hu using hg
    let a := Matrix.of u
    have ht : a.IsUpperTriangular := by
      intro i j hij
      apply diagonalEmbedding_injective H
      exact (hu i j).trans ((g.property.1 hij).trans (map_zero _).symm)
    have hd : ∀ i, a i i = 1 := fun i => diagonalEmbedding_injective H
      ((hu i i).trans ((g.property.2 i).trans (map_one _).symm))
    exact ⟨ofMatrix a ht hd,hu⟩
  · rintro ⟨a,ha⟩ i j
    exact ⟨a.val.val i j,ha i j⟩

theorem rational_discrete : DiscreteTopology (rationalPoints n H) := by
  have : DiscreteTopology (diagonalEmbedding H).range := principalAdeles_discrete H
  exact lattice_discrete _

theorem rational_closed :
    IsClosed (rationalPoints n H : Set (upper n (FunctionFieldAdeleRing k L))) := by
  have := rational_discrete n H
  exact Subgroup.isClosed_of_discreteTopology

include H in
theorem adelic_exhaustion :
    UnipotentPeriodAverage.CompactExhaustion (upper n (FunctionFieldAdeleRing k L)) :=
  exhaustion (R := FunctionFieldAdeleRing k L) n (adele_exhaustion H)

theorem rational_compact :
    CompactSpace (upper n (FunctionFieldAdeleRing k L) ⧸ rationalPoints n H) := by
  have : CompactSpace (AdeleAdd k L ⧸ (diagonalEmbedding H).range.toAddSubgroup.toSubgroup) :=
    adele_quotient H
  exact quotient_compact _ n (adele_exhaustion H)

theorem rational_separated :
    T2Space (upper n (FunctionFieldAdeleRing k L) ⧸ rationalPoints n H) := by
  have := rational_closed n H
  infer_instance

theorem column_averages :
    ∃ J : ∀ m : ℕ, ((Fin m → AdeleAdd k L) → ℂ) → ℂ,
      ∀ m, Normalized (vectors (diagonalEmbedding H).range m) (J m) := by
  have : CompactSpace (AdeleAdd k L ⧸ (diagonalEmbedding H).range.toAddSubgroup.toSubgroup) :=
    adele_quotient H
  choose J hJ using fun m =>
    vector_normalized (diagonalEmbedding H).range m (adele_exhaustion H) (principalAdeles_closed H)
  exact ⟨J,hJ⟩

variable [MeasurableSpace (upper n (FunctionFieldAdeleRing k L) ⧸ rationalPoints n H)]
    [BorelSpace (upper n (FunctionFieldAdeleRing k L) ⧸ rationalPoints n H)]

theorem probability :
    ∃! μ : Measure (upper n (FunctionFieldAdeleRing k L) ⧸ rationalPoints n H),
      IsProbabilityMeasure μ ∧ μ.Regular ∧ SMulInvariantMeasure
        (upper n (FunctionFieldAdeleRing k L))
        (upper n (FunctionFieldAdeleRing k L) ⧸ rationalPoints n H) μ := by
  have := rational_compact n H
  have := rational_separated n H
  have he := adelic_exhaustion n H
  exact UnipotentQuotientMeasure.quotient_probability (rationalPoints n H) he

theorem full_probability :
    ∃ μ : Measure (upper n (FunctionFieldAdeleRing k L) ⧸ rationalPoints n H),
      IsProbabilityMeasure μ ∧ μ.Regular ∧ SMulInvariantMeasure
        (upper n (FunctionFieldAdeleRing k L))
        (upper n (FunctionFieldAdeleRing k L) ⧸ rationalPoints n H) μ ∧ μ.support = Set.univ ∧
        Normalized (rationalPoints n H) (UnipotentPeriodAverage.average (rationalPoints n H) μ) := by
  have := rational_compact n H
  have := rational_separated n H
  let Γ := rationalPoints n H
  have he := adelic_exhaustion n H
  obtain ⟨hp,hr,hi⟩ := UnipotentQuotientMeasure.probability_spec Γ he
  exact ⟨_,hp,hr,hi,UnipotentQuotientMeasure.full_support Γ he,
    UnipotentQuotientMeasure.canonical_normalized Γ he⟩

variable (J : ∀ m : ℕ, ((Fin m → AdeleAdd k L) → ℂ) → ℂ)
    (hJ : ∀ m, Normalized (vectors (diagonalEmbedding H).range m) (J m))
    (μ : Measure (upper n (FunctionFieldAdeleRing k L) ⧸ rationalPoints n H))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure (upper n (FunctionFieldAdeleRing k L))
      (upper n (FunctionFieldAdeleRing k L) ⧸ rationalPoints n H) μ]

include hJ in
theorem integral_by_columns (f : upper n (FunctionFieldAdeleRing k L) → ℂ)
    (hf : Smooth (rationalPoints n H) f) :
    UnipotentPeriodAverage.average (rationalPoints n H) μ f = byColumns J n f := by
  have : CompactSpace (AdeleAdd k L ⧸ (diagonalEmbedding H).range.toAddSubgroup.toSubgroup) :=
    adele_quotient H
  have := rational_compact n H
  exact Normalized.unique _ f (adelic_exhaustion n H) hf (average_normalized _ μ)
    (columns_normalized _ n (adele_exhaustion H) J hJ)

include hJ in
theorem period_by_columns {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    (ι : upper n (FunctionFieldAdeleRing k L) →* D)
    (χ : upper n (FunctionFieldAdeleRing k L) →* ℂ) (φ : D → ℂ)
    (hi : Continuous ι) (hχ : IsLocallyConstant χ) (hf : IsLocallyConstant φ)
    (ht : ∀ γ ∈ rationalPoints n H, χ γ = 1)
    (hl : ∀ γ ∈ rationalPoints n H, ∀ x, φ (ι γ * x) = φ x) (z : D) :
    period (rationalPoints n H) ι χ φ μ z =
      byColumns J n (fun g => (χ g)⁻¹ * φ (ι g * z)) := by
  exact integral_by_columns n H J hJ μ _
    (integrand_smooth _ ι χ φ hi hχ hf ht hl z)

end Liuxiv.UnitriangularAdeleQuotient
