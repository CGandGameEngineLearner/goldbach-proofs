import Mathlib
open MeasureTheory MeasureTheory.Measure RestrictedProduct
namespace LiuGlobalTransfer
set_option maxHeartbeats 2500000
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]

omit [LocallyCompactSpace G] in
private lemma hmindex (μ : Measure G) [μ.IsHaarMeasure] (U V : Subgroup G)
    (ho : IsOpen (U : Set G)) (hc : IsCompact (U : Set G)) (hv : IsOpen (V : Set G)) :
    (V.relIndex U : ENNReal) * μ ((U : Set G) ∩ V) = μ U := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hc
  have h : IsOpen (V.subgroupOf U : Set U) := hv.preimage continuous_subtype_val
  have := QuotientGroup.discreteTopology h
  have : Finite (U ⧸ V.subgroupOf U) := finite_of_compact_of_discrete
  have : (V.subgroupOf U).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have he : MeasurableEmbedding U.subtype := MeasurableEmbedding.subtype_coe ho.measurableSet
  have := IsMulLeftInvariant.comap μ he
  have eq := MeasureTheory.Subgroup.index_mul_measure (V.subgroupOf U) h.measurableSet (μ.comap U.subtype)
  rw [he.comap_apply, he.comap_apply] at eq
  have e1 : U.subtype '' (V.subgroupOf U : Set U) = (U : Set G) ∩ V := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩, fun hx => ⟨⟨x,hx.1⟩, hx.2,rfl⟩⟩
  rw [e1, Set.image_univ, show Set.range U.subtype = (U : Set G) from congrArg SetLike.coe U.range_subtype] at eq
  exact eq

private abbrev c961 (U : Subgroup G) (g : G) := U.map (MulAut.conj g).toMonoidHom

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] in
private lemma mc961 (U : Subgroup G) (g x : G) :
    x ∈ c961 U g ↔ g⁻¹ * x * g ∈ U := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change g⁻¹ * (g * y * g⁻¹) * g ∈ U
    rw [show g⁻¹ * (g * y * g⁻¹) * g = y by group]
    exact hy
  · exact fun hx => ⟨_,hx, by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩

omit [LocallyCompactSpace G] in
lemma balancedIndex_iff (μ : Measure G) [μ.IsHaarMeasure] (U : Subgroup G)
    (ho : IsOpen (U : Set G)) (hc : IsCompact (U : Set G)) (g : G) :
    (U.map (MulAut.conj g).toMonoidHom).relIndex U =
      (U.map (MulAut.conj g⁻¹).toMonoidHom).relIndex U ↔ μ.map (· * g) U = μ U := by
  have vo : IsOpen (c961 U g : Set G) := by
    rw [show (c961 U g : Set G) = (fun x => g⁻¹ * x * g) ⁻¹' U from Set.ext (mc961 U g)]
    exact ho.preimage (by fun_prop)
  have vc : IsCompact (c961 U g : Set G) := hc.image (show Continuous (fun x => g * x * g⁻¹) by fun_prop)
  have rev : c961 (c961 U g⁻¹) g = U := by
    ext x
    rw [mc961, mc961, inv_inv]
    convert Iff.rfl using 2
    group
  have e := Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj g).toMonoidHom)
    (c961 U g⁻¹) U (MulAut.conj g).injective
  change (c961 (c961 U g⁻¹) g).relIndex (c961 U g) = _ at e
  rw [rev] at e
  have eq := hmindex μ U (c961 U g) ho hc vo
  have eq' := hmindex μ (c961 U g) U vo vc ho
  rw [e, Set.inter_comm] at eq'
  have ev : μ.map (· * g) U = μ (c961 U g) := by
    rw [Measure.map_apply (measurable_mul_const g) ho.measurableSet,
      ← measure_preimage_mul μ g (c961 U g)]
    congr 1
    ext x
    change x * g ∈ U ↔ g * x ∈ c961 U g
    rw [mc961, inv_mul_cancel_left]
  rw [ev, ← eq', ← eq]
  have hpos := (ho.inter vo).measure_pos μ ⟨1,U.one_mem,(c961 U g).one_mem⟩
  have hfin := (measure_mono (Set.inter_subset_left (t := (c961 U g : Set G)))).trans_lt
    (hc.measure_lt_top (μ := μ))
  rw [ENNReal.mul_left_inj hpos.ne' hfin.ne, eq_comm (a := ((_ : ℕ) : ENNReal))]
  simp only [Nat.cast_inj]

private lemma hmright (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (U : Subgroup G)
    (ho : IsOpen (U : Set G)) (hc : IsCompact (U : Set G)) (g : G)
    (bal : (c961 U g).relIndex U = (c961 U g⁻¹).relIndex U) :
    μ.map (· * g) = μ := by
  have ev := (balancedIndex_iff μ U ho hc g).mp bal
  have : (μ.map (· * g)).Regular := Regular.map (Homeomorph.mulRight g)
  have q := isMulLeftInvariant_eq_smul_of_regular (μ.map (· * g)) μ
  let c := haarScalarFactor (μ.map (· * g)) μ
  have ec : (c : ENNReal) * μ U = 1 * μ U := by
    rw [q, _root_.smul_apply] at ev
    rw [one_mul]
    exact ev
  have co := (ENNReal.mul_left_inj (ho.measure_pos μ ⟨1,U.one_mem⟩).ne' hc.measure_lt_top.ne).mp ec
  exact q.trans ((congrArg (· • μ) (show c = 1 by exact_mod_cast co)).trans (one_smul _ _))
end



theorem restrictedHaar {ι : Type} (H : ι → Type) [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
    [∀ v, IsTopologicalGroup (H v)] [∀ v, T2Space (H v)] (K : ∀ v, Subgroup (H v))
    (hK : ∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v)))
    (bal : ∀ v (g : H v), ((K v).map (MulAut.conj g).toMonoidHom).relIndex (K v) =
      ((K v).map (MulAut.conj g⁻¹).toMonoidHom).relIndex (K v)) :
    let A := RestrictedProduct H (fun v => (K v : Set (H v))) Filter.cofinite
    letI : MeasurableSpace A := borel A
    ∃ m : MeasureTheory.Measure A, m.IsHaarMeasure ∧ m.IsMulRightInvariant := by
  classical
  let A := RestrictedProduct H (fun v => (K v : Set (H v))) Filter.cofinite
  have ho : ∀ i, IsOpen (K i : Set (H i)) := fun i => (hK i).1
  have : Fact (∀ i, IsOpen (K i : Set (H i))) := ⟨ho⟩
  have : ∀ i, CompactSpace (K i : Set (H i)) := fun i => isCompact_iff_compactSpace.mp (hK i).2
  let : MeasurableSpace A := borel A
  have : BorelSpace A := ⟨rfl⟩
  let U : Subgroup A := {
    carrier := {x | ∀ i, x i ∈ K i}
    one_mem' := fun i => (K i).one_mem
    mul_mem' := fun hx hy i => (K i).mul_mem (hx i) (hy i)
    inv_mem' := fun hx i => (K i).inv_mem (hx i) }
  have uo : IsOpen (U : Set A) := isOpen_forall_mem ho
  have uc : IsCompact (U : Set A) := by
    change IsCompact {x : A | ∀ i, x i ∈ (K i : Set (H i))}
    have eq := range_structureMap H (fun i => (K i : Set (H i))) (𝓕 := Filter.cofinite)
    exact eq ▸ isCompact_range (isEmbedding_structureMap (R := H) (A := fun i => (K i : Set (H i))) (𝓕 := Filter.cofinite)).continuous
  let μ : Measure A := haar
  refine ⟨μ, inferInstanceAs (IsHaarMeasure (haar : Measure A)), ⟨?_⟩⟩
  have hidx (i : ι) (x : H i) :
      (c961 U (mulSingle K i x)).relIndex U = (c961 (K i) x).relIndex (K i) := by
    let p : A →* H i := evalMonoidHom H (B := K) i
    have ep : U.map p = K i := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact hz i
      · intro hy
        refine ⟨mulSingle K i y, fun j => ?_, mulSingle_eq_same K i y⟩
        by_cases hj : j = i
        · subst j; rwa [mulSingle_eq_same]
        · rw [mulSingle_eq_of_ne _ _ hj]; exact (K j).one_mem
    have e : (c961 U (mulSingle K i x)).subgroupOf U =
        ((c961 (K i) x).comap p).subgroupOf U := by
      ext y
      change y.val ∈ c961 U (mulSingle K i x) ↔ y.val i ∈ c961 (K i) x
      rw [mc961, mc961]
      change (∀ j, (mulSingle K i x j)⁻¹ * y.val j * mulSingle K i x j ∈ K j) ↔ _
      constructor
      · intro hy; simpa only [mulSingle_eq_same] using hy i
      · intro hy j
        by_cases hj : j = i
        · subst j; rwa [mulSingle_eq_same]
        · rw [mulSingle_eq_of_ne _ _ hj, inv_one, one_mul, mul_one]; exact y.property j
    exact (congrArg Subgroup.index e).trans ((Subgroup.relIndex_comap _ p U).trans (by rw [ep]))
  have hs (i : ι) (x : H i) : μ.map (· * mulSingle K i x) = μ := by
    apply hmright μ U uo uc
    rw [show (mulSingle K i x)⁻¹ = mulSingle K i x⁻¹ by
          ext j
          change (mulSingle K i x j)⁻¹ = _
          by_cases hj : j = i
          · subst j; simp
          · simp [mulSingle_eq_of_ne _ _ hj],
        hidx, hidx]
    exact bal i x
  have hi (s : Set ι) (hf : s.Finite) (g : A) (hg : ∀ j, j ∉ s → g j ∈ K j) :
      μ.map (· * g) = μ := by
    induction s, hf using Set.Finite.induction_on generalizing g with
    | empty =>
      have h : g ∈ U := fun j => hg j (by simp)
      have he (x : A) (hx : x ∈ U) : c961 U x = U := by
        ext y
        rw [mc961]
        exact ⟨fun hy => by
          simpa only [mul_inv_cancel_left, mul_inv_cancel_right] using
            U.mul_mem hx (U.mul_mem hy (U.inv_mem hx)),
          fun hy => U.mul_mem (U.mul_mem (U.inv_mem hx) hy) hx⟩
      apply hmright μ U uo uc
      rw [he g h, he _ (U.inv_mem h)]
    | @insert i s _ _ ih =>
      let x := mulSingle K i (g i)
      have h : ∀ j, j ∉ s → (g * x⁻¹) j ∈ K j := by
        intro j hj
        change g j * (mulSingle K i (g i) j)⁻¹ ∈ K j
        by_cases e : j = i
        · subst j; rw [mulSingle_eq_same, mul_inv_cancel]; exact (K i).one_mem
        · rw [mulSingle_eq_of_ne _ _ e, inv_one, mul_one]
          exact hg j (by simp [e, hj])
      have eq := congrArg (Measure.map (· * x)) (ih _ h)
      rw [Measure.map_map (measurable_mul_const _) (measurable_mul_const _),
        show (· * x) ∘ (· * (g * x⁻¹)) = (· * g) by funext y; simp [mul_assoc]] at eq
      exact eq.trans (hs i _)
  intro g
  exact hi {i | g i ∉ K i} g.property g (fun _ h => not_not.mp h)
theorem restrictedHaar_of_local {ι : Type} (H : ι → Type) [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
    [∀ v, IsTopologicalGroup (H v)] [∀ v, T2Space (H v)] (K : ∀ v, Subgroup (H v))
    (hK : ∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v)))
    (hl : ∀ v, letI : MeasurableSpace (H v) := borel (H v)
      ∃ m : Measure (H v), m.IsHaarMeasure ∧ m.IsMulRightInvariant) :
    let A := RestrictedProduct H (fun v => (K v : Set (H v))) Filter.cofinite
    letI : MeasurableSpace A := borel A
    ∃ m : MeasureTheory.Measure A, m.IsHaarMeasure ∧ m.IsMulRightInvariant := by
  apply restrictedHaar H K hK
  intro i g
  let : MeasurableSpace (H i) := borel (H i)
  have : BorelSpace (H i) := ⟨rfl⟩
  obtain ⟨m, hm, hr⟩ := hl i
  apply (balancedIndex_iff m (K i) (hK i).1 (hK i).2 g).mpr
  rw [map_mul_right_eq_self]

#print axioms restrictedHaar
#print axioms restrictedHaar_of_local
end LiuGlobalTransfer
