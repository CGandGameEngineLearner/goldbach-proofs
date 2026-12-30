import Conjectures.Liuxiv.WeilContinuousExtension
import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# A finite field of definition for a continuous Weil representation
Only the geometric subgroup has to act continuously. A compact coefficient
set admits a countable cover via Krasner, and Baire forces stabilization.
-/

namespace Liuxiv.WeilParameterFieldOfDefinition

variable {H n : Type*} [Group H] [Fintype n] [DecidableEq n]

section Algebra

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def definedOver (ρ : H →* Matrix n n L) (E : IntermediateField K L) : Subgroup H where
  carrier := {g | (∀ i j, ρ g i j ∈ E) ∧ ∀ i j, ρ g⁻¹ i j ∈ E}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, inv_one, map_one, Matrix.one_apply]
    exact ⟨fun i j => by split <;> simp, fun i j => by split <;> simp⟩
  mul_mem' := by
    intro x y hx hy
    constructor
    · intro i j
      rw [map_mul, Matrix.mul_apply]
      exact E.sum_mem fun t _ => E.mul_mem (hx.1 i t) (hy.1 t j)
    · intro i j
      rw [mul_inv_rev, map_mul, Matrix.mul_apply]
      exact E.sum_mem fun t _ => E.mul_mem (hy.2 i t) (hx.2 t j)
  inv_mem' := by
    intro x hx
    exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem mem_definedOver_iff (ρ : H →* Matrix n n L) (E : IntermediateField K L) (g : H) :
    g ∈ definedOver ρ E ↔ (∀ i j, ρ g i j ∈ E) ∧ (∀ i j, ρ g⁻¹ i j ∈ E) := Iff.rfl

theorem monotone_definedOver (ρ : H →* Matrix n n L) :
    Monotone (definedOver (K := K) ρ) := by
  intro E D h g hg
  exact ⟨fun i j => h (hg.1 i j), fun i j => h (hg.2 i j)⟩

def coefficientField (K : Type*) [Field K] [Algebra K L] (ρ : H →* Matrix n n L)
    (s : Set H) : IntermediateField K L :=
  IntermediateField.adjoin K (Set.range (fun x : s × n × n => ρ x.1.val x.2.1 x.2.2) ∪
    Set.range (fun x : s × n × n => ρ x.1.val⁻¹ x.2.1 x.2.2))

theorem coefficientField_le_iff (ρ : H →* Matrix n n L) (s : Set H)
    (E : IntermediateField K L) :
    coefficientField K ρ s ≤ E ↔ s ⊆ definedOver ρ E := by
  rw [coefficientField, IntermediateField.adjoin_le_iff, Set.union_subset_iff]
  constructor
  · rintro ⟨h, h'⟩ g hg
    exact ⟨fun i j => h ⟨(⟨g, hg⟩, i, j), rfl⟩, fun i j => h' ⟨(⟨g, hg⟩, i, j), rfl⟩⟩
  · intro h
    constructor
    · rintro _ ⟨⟨g, i, j⟩, rfl⟩
      exact (h g.property).1 i j
    · rintro _ ⟨⟨g, i, j⟩, rfl⟩
      exact (h g.property).2 i j

variable [Algebra.IsAlgebraic K L]

theorem finiteDimensional_coefficientField (ρ : H →* Matrix n n L) {s : Set H}
    (hs : s.Finite) : FiniteDimensional K (coefficientField K ρ s) := by
  have := hs.to_subtype
  unfold coefficientField
  apply IntermediateField.finiteDimensional_adjoin
  exact fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral

theorem exists_definedOver_of_finite (ρ : H →* Matrix n n L) {s : Set H} (hs : s.Finite) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ s ⊆ definedOver ρ E := by
  exact ⟨coefficientField K ρ s, finiteDimensional_coefficientField ρ hs,
    (coefficientField_le_iff ρ s _).mp le_rfl⟩

theorem exists_definedOver (ρ : H →* Matrix n n L) (g : H) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ g ∈ definedOver ρ E := by
  obtain ⟨E, hE, he⟩ := exists_definedOver_of_finite (K := K) ρ (Set.finite_singleton g)
  exact ⟨E, hE, he (Set.mem_singleton g)⟩

theorem exists_definedOver_above (ρ : H →* Matrix n n L) (E : IntermediateField K L)
    [FiniteDimensional K E] {s : Set H} (hs : s.Finite) :
    ∃ D : IntermediateField K L,
      FiniteDimensional K D ∧ E ≤ D ∧ s ⊆ definedOver ρ D := by
  obtain ⟨D, hD, hd⟩ := exists_definedOver_of_finite (K := K) ρ hs
  exact ⟨E ⊔ D, inferInstance, le_sup_left,
    fun _ hx => monotone_definedOver ρ le_sup_right (hd hx)⟩

end Algebra

section Topology

variable {K L : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedField L] [NormedAlgebra K L]

theorem isClosed_finiteField (E : IntermediateField K L) [FiniteDimensional K E] :
    IsClosed (E : Set L) :=
  E.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional

theorem isClosed_definedOver [TopologicalSpace H] [ContinuousInv H]
    (ρ : H →* Matrix n n L) (hρ : ∀ i j, Continuous (fun g => ρ g i j))
    (E : IntermediateField K L) [FiniteDimensional K E] :
    IsClosed (definedOver ρ E : Set H) := by
  have he : IsClosed {g | ∀ i j, ρ g i j ∈ E} := by
    have eq : {g | ∀ i j, ρ g i j ∈ E} =
        ⋂ i, ⋂ j, (fun g => ρ g i j) ⁻¹' (E : Set L) := by ext; simp
    rw [eq]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      (isClosed_finiteField E).preimage (hρ i j)
  exact he.inter (he.preimage continuous_inv)

end Topology

end Liuxiv.WeilParameterFieldOfDefinition

namespace Liuxiv.WeilParameterFieldOfDefinition

open Filter IntermediateField

open scoped Topology

section General

variable (K : Type*) [Field K] {L : Type*} [NormedField L] [Algebra K L]
  [Normal K L] [Algebra.IsSeparable K L] [IsKrasner K L]

theorem eventually_mem_adjoin (a : L) : ∀ᶠ b in 𝓝 a, a ∈ K⟮b⟯ := by
  classical
  let t := (minpoly K a).aroots L
  have near : ∀ᶠ b in 𝓝 a, ∀ x ∈ (t.toFinset : Set L), a ≠ x → ‖a - b‖ < ‖a - x‖ := by
    apply (eventually_all_finite t.toFinset.finite_toSet).mpr
    intro x _
    by_cases h : a = x
    · exact Eventually.of_forall fun _ h' => False.elim (h' h)
    have hn : 0 < ‖a - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    filter_upwards [Metric.ball_mem_nhds a hn] with b hb _
    rwa [← dist_eq_norm, dist_comm]
  filter_upwards [near] with b hb
  apply IsKrasner.krasner (Algebra.IsSeparable.isSeparable K a) (Normal.splits inferInstance a)
    (Algebra.IsSeparable.isIntegral K b)
  intro x hx
  exact hb x (Multiset.mem_toFinset.mpr
    ((isConjRoot_iff_mem_minpoly_aroots (Algebra.IsSeparable.isIntegral K a)).mp hx))

theorem exists_mem_adjoin_of_mem_closure {t : Set L} {a : L} (ha : a ∈ closure t) :
    ∃ b ∈ t, a ∈ K⟮b⟯ := by
  exact ((mem_closure_iff_frequently.mp ha).and_eventually
    (eventually_mem_adjoin K a)).exists

theorem exists_countable_adjoin_cover {s : Set L} (hs : IsCompact s) :
    ∃ t : Set L, t ⊆ s ∧ t.Countable ∧ ∀ a ∈ s, ∃ b ∈ t, a ∈ K⟮b⟯ := by
  obtain ⟨t, hts, ht, hd⟩ := hs.isSeparable.exists_countable_dense_subset
  exact ⟨t, hts, ht, fun _ ha => exists_mem_adjoin_of_mem_closure K (hd ha)⟩

theorem exists_monotone_finite_cover {s : Set L} (hs : IsCompact s) :
    ∃ E : ℕ → IntermediateField K L, Monotone E ∧
      (∀ n, FiniteDimensional K (E n)) ∧ ∀ a ∈ s, ∃ n, a ∈ E n := by
  obtain ⟨t, _, ht, hcov⟩ := exists_countable_adjoin_cover K hs
  obtain ⟨f, hf⟩ := (ht.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  let E (n : ℕ) := adjoin K (f '' Set.Iic n)
  refine ⟨E, fun i j hij => adjoin.mono K _ _ (Set.image_mono (Set.Iic_subset_Iic.mpr hij)),
    ?_, ?_⟩
  · intro n
    have := ((Set.finite_Iic n).image f).to_subtype
    exact finiteDimensional_adjoin fun x _ => Algebra.IsSeparable.isIntegral K x
  · intro a ha
    obtain ⟨b, hb, hab⟩ := hcov a ha
    obtain ⟨n, rfl⟩ := (show b ∈ Set.range f from hf ▸ Set.mem_insert_of_mem 0 hb)
    exact ⟨n, (adjoin_simple_le_iff.mpr (show f n ∈ E n from
      subset_adjoin K _ ⟨n, Set.mem_Iic.mpr le_rfl, rfl⟩)) hab⟩

end General

variable {ℓ : ℕ} [Fact ℓ.Prime] {s : Set (PadicAlgCl ℓ)}

theorem padic_exists_countable_adjoin_cover (hs : IsCompact s) :
    ∃ t : Set (PadicAlgCl ℓ), t ⊆ s ∧ t.Countable ∧
      ∀ a ∈ s, ∃ b ∈ t, a ∈ ℚ_[ℓ]⟮b⟯ := exists_countable_adjoin_cover ℚ_[ℓ] hs

theorem padic_exists_monotone_finite_cover (hs : IsCompact s) :
    ∃ E : ℕ → IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), Monotone E ∧
      (∀ n, FiniteDimensional ℚ_[ℓ] (E n)) ∧ ∀ a ∈ s, ∃ n, a ∈ E n := exists_monotone_finite_cover ℚ_[ℓ] hs

end Liuxiv.WeilParameterFieldOfDefinition

namespace Liuxiv.WeilParameterFieldOfDefinition

open WeilGroupDegree WeilContinuousExtension

variable {Γ H : Type*} [Group Γ] [Group H]

theorem compact_stabilization [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] (S : ℕ → Subgroup Γ) (hmono : Monotone S)
    (hclosed : ∀ i, IsClosed (S i : Set Γ)) (hcover : ∀ x, ∃ i, x ∈ S i) :
    ∃ i, S i = ⊤ := by
  have hU : (⋃ i, (S i : Set Γ)) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (hcover x)
  obtain ⟨m, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed hU
  let V (i : ℕ) := (S (max m i) : Set Γ)
  have ho (i : ℕ) : IsOpen (V i) :=
    (S (max m i)).isOpen_of_mem_nhds
      (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) (hmono (le_max_left m i)))
  have hm : Monotone V := fun _ _ hij => hmono (max_le_max le_rfl hij)
  have hu : Set.univ ⊆ ⋃ i, V i := by
    intro y _
    obtain ⟨i, hi⟩ := hcover y
    exact Set.mem_iUnion.mpr ⟨i, hmono (le_max_right m i) hi⟩
  obtain ⟨i, hi⟩ := isCompact_univ.elim_directed_cover V ho hu hm.directed_le
  exact ⟨max m i, top_unique (fun _ _ => hi (Set.mem_univ _))⟩

theorem compact_range [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] (r : Γ →* H)
    (S : ℕ → Subgroup H) (hmono : Monotone S)
    (hclosed : ∀ i, IsClosed (r ⁻¹' (S i : Set H)))
    (hcover : ∀ x, ∃ i, r x ∈ S i) :
    ∃ i, r.range ≤ S i := by
  obtain ⟨i, hi⟩ := compact_stabilization (fun i => (S i).comap r)
    (fun _ _ h _ hx => hmono h hx) hclosed hcover
  refine ⟨i, ?_⟩
  rintro _ ⟨g, rfl⟩
  change g ∈ (S i).comap r
  rw [hi]
  trivial

variable (c : Γ →* Multiplicative ProfiniteInt)

theorem range_le_of_geometric (φ : weilSubgroup c) (hφ : degInt c φ = 1)
    (r : weilSubgroup c →* H) (T : Subgroup H)
    (hg : (r.comp (geom c)).range ≤ T) (hF : r φ ∈ T) :
    r.range ≤ T := by
  rintro _ ⟨w, rfl⟩
  obtain ⟨p, m, i, rfl⟩ := weil_cover c φ hφ φ 1 hφ w
  rw [map_mul, map_mul, map_zpow, map_pow]
  exact T.mul_mem (T.mul_mem (hg ⟨p, rfl⟩) (T.zpow_mem hF m)) (T.pow_mem hF _)

theorem weil_range [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] (hc : ContinuousResidues c)
    (φ : weilSubgroup c) (hφ : degInt c φ = 1)
    (r : weilSubgroup c →* H)
    (S : ℕ → Subgroup H) (hmono : Monotone S)
    (hclosed : ∀ i, IsClosed ((r.comp (geom c)) ⁻¹' (S i : Set H)))
    (hcover : ∀ x : c.ker, ∃ i, r (geom c x) ∈ S i)
    (hF : ∃ i, r φ ∈ S i) :
    ∃ i, r.range ≤ S i := by
  have : CompactSpace c.ker := isCompact_iff_compactSpace.mp (closed_ker c hc).isCompact
  obtain ⟨i, hi⟩ := compact_range _ S hmono hclosed hcover
  obtain ⟨j, hj⟩ := hF
  exact ⟨max i j, range_le_of_geometric c φ hφ r _ (hi.trans (hmono (le_max_left i j)))
    (hmono (le_max_right i j) hj)⟩

end Liuxiv.WeilParameterFieldOfDefinition

namespace Liuxiv.WeilParameterFieldOfDefinition

open WeilGroupDegree WeilContinuousExtension

variable {Γ H n : Type*} [Group Γ] [Group H] [Fintype n] [DecidableEq n]

section General

variable (K : Type*) [NontriviallyNormedField K] [CompleteSpace K]
    {L : Type*} [NormedField L] [NormedAlgebra K L]
    [Normal K L] [Algebra.IsSeparable K L] [IsKrasner K L]

theorem compact_definedOver [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H]
    (ρ : H →* Matrix n n L) (hρ : ∀ i j, Continuous (fun g => ρ g i j)) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ definedOver ρ E = ⊤ := by
  let s := ⋃ i, ⋃ j, Set.range (fun g => ρ g i j)
  have hs : IsCompact s :=
    isCompact_iUnion fun i => isCompact_iUnion fun j => isCompact_range (hρ i j)
  obtain ⟨E, hm, hf, hcov⟩ := exists_monotone_finite_cover K hs
  have entries (g : H) : ∃ m, ∀ i j, ρ g i j ∈ E m := by
    have point (p : n × n) : ∃ m, ρ g p.1 p.2 ∈ E m :=
      hcov _ (Set.mem_iUnion.mpr ⟨p.1, Set.mem_iUnion.mpr ⟨p.2, ⟨g, rfl⟩⟩⟩)
    choose f h using point
    obtain ⟨m, hle⟩ := Finite.exists_le f
    exact ⟨m, fun i j => hm (hle (i, j)) (h (i, j))⟩
  have cover (g : H) : ∃ m, g ∈ definedOver ρ (E m) := by
    obtain ⟨a, ha⟩ := entries g
    obtain ⟨b, hb⟩ := entries g⁻¹
    exact ⟨max a b, fun i j => hm (le_max_left a b) (ha i j),
      fun i j => hm (le_max_right a b) (hb i j)⟩
  obtain ⟨m, h⟩ := compact_stabilization (fun m => definedOver ρ (E m))
    ((monotone_definedOver ρ).comp hm) (fun m => isClosed_definedOver ρ hρ _) cover
  exact ⟨E m, hf m, h⟩

theorem weil_range_definedOver [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] (c : Γ →* Multiplicative ProfiniteInt)
    (hc : ContinuousResidues c) (φ : weilSubgroup c) (hφ : degInt c φ = 1)
    (r : weilSubgroup c →* H) (ρ : H →* Matrix n n L)
    (hρ : ∀ i j, Continuous (fun x : c.ker => ρ (r (geom c x)) i j)) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ r.range ≤ definedOver ρ E := by
  have : CompactSpace c.ker := isCompact_iff_compactSpace.mp (closed_ker c hc).isCompact
  obtain ⟨E, hE, h⟩ := compact_definedOver K (ρ.comp (r.comp (geom c))) hρ
  obtain ⟨D, hD, hle, hφD⟩ := exists_definedOver_above ρ E (Set.finite_singleton (r φ))
  refine ⟨D, hD, range_le_of_geometric c φ hφ r _ ?_ (hφD (Set.mem_singleton _))⟩
  rintro _ ⟨g, rfl⟩
  apply monotone_definedOver ρ hle
  have hg : g ∈ definedOver (ρ.comp (r.comp (geom c))) E := by rw [h]; trivial
  rw [mem_definedOver_iff] at hg ⊢
  simpa only [MonoidHom.comp_apply, map_inv] using hg

theorem finiteDimensional_weil_coefficientField [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] (c : Γ →* Multiplicative ProfiniteInt)
    (hc : ContinuousResidues c) (φ : weilSubgroup c) (hφ : degInt c φ = 1)
    (ρ : weilSubgroup c →* Matrix n n L)
    (hρ : ∀ i j, Continuous (fun x : c.ker => ρ (geom c x) i j)) :
    FiniteDimensional K (coefficientField K ρ Set.univ) := by
  obtain ⟨E, _, he⟩ := weil_range_definedOver K c hc φ hφ (MonoidHom.id _) ρ hρ
  have hle : coefficientField K ρ Set.univ ≤ E :=
    (coefficientField_le_iff ρ _ _).mpr fun w _ => he ⟨w, rfl⟩
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)

end General

theorem padic_weil_coefficients {ℓ : ℕ} [Fact ℓ.Prime]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    (c : Γ →* Multiplicative ProfiniteInt) (hc : ContinuousResidues c)
    (φ : weilSubgroup c) (hφ : degInt c φ = 1)
    (ρ : weilSubgroup c →* Matrix n n (PadicAlgCl ℓ))
    (hρ : ∀ i j, Continuous (fun x : c.ker => ρ (geom c x) i j)) :
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧
      ∀ w, (∀ i j, ρ w i j ∈ E) ∧ (∀ i j, (ρ w)⁻¹ i j ∈ E) := by
  obtain ⟨E, hE, he⟩ := weil_range_definedOver ℚ_[ℓ] c hc φ hφ (MonoidHom.id _) ρ hρ
  refine ⟨E, hE, fun w => ?_⟩
  have hw : w ∈ definedOver ρ E := he ⟨w, rfl⟩
  have hinv : (ρ w)⁻¹ = ρ w⁻¹ :=
    Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])
  rw [hinv]
  exact hw

end Liuxiv.WeilParameterFieldOfDefinition
