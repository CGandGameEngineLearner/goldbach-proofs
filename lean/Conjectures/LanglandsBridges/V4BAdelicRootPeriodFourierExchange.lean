import Mathlib

import Conjectures.LanglandsBridges.V3SourceSemidirectRadicalPeriodTransport.Unique
import Conjectures.LanglandsBridges.V4SlAdelicRationalFourierDuality

open MeasureTheory in
set_option maxHeartbeats 1200000 in
lemma per420 : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let K := fun v : P => v.val.valuation.Completion
    let O := fun v : P => (Valued.v (R := K v)).valuationSubring
    let A := RestrictedProduct K (fun v => (O v : Set (K v))) Filter.cofinite
    ∀ [MeasurableSpace A] [BorelSpace A]
      (d : F →+* A) (ψ : A → ℂˣ)
      (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [SecondCountableTopology G]
      (Γ H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
      (χ : H →* ℂˣ) (x y : A → G)
      (D : Set H) (r : H → D) (μ : MeasureTheory.Measure D)
      (B : Set A) (b : A → B) (ν : MeasureTheory.Measure B),
    let root := fun z : A → G =>
      Continuous z ∧ (∀ s t, z (s+t) = z s * z t) ∧ (∀ a : F, z (d a) ∈ Γ) ∧
      ∀ (s : A) (h : H), ∃ h' : H,
        h'.val = z s * h.val * (z s)⁻¹ ∧ χ h' = χ h
    (∀ a w, (d a) w = (↑(WithVal.toVal w.val.valuation a) : K w)) →
    Continuous ψ → (∀ s t, ψ (s+t) = ψ s * ψ t) →
    (∀ a, ψ (d a) = 1) → (∃ s, ψ s ≠ 1) →
    IsLocallyConstant χ → (∀ h : H, h.val ∈ Γ → χ h = 1) →
    root x → root y →
    (∀ s t, ∃ h : H, h.val = x s * y t * (x s)⁻¹ * (y t)⁻¹ ∧ χ h = ψ (s*t)) →
    IsOpen D → IsCompact D → Continuous r → (∀ u : D, r u.val = u) →
    (∀ h l : H, r h = r l ↔ h.val * l.val⁻¹ ∈ Γ) →
    MeasureTheory.IsProbabilityMeasure μ →
    (∀ h : H, MeasureTheory.MeasurePreserving (fun u : D => r (u.val*h)) μ μ) →
    IsOpen B → IsCompact B → Continuous b → (∀ v : B, b v.val = v) →
    (∀ s t : A, b s = b t ↔ s - t ∈ Set.range d) →
    MeasureTheory.IsProbabilityMeasure ν →
    (∀ t : A, MeasureTheory.MeasurePreserving (fun v : B => b (v.val+t)) ν ν) →
    ∀ f : G → ℂ, IsLocallyConstant f → (∀ γ ∈ Γ, ∀ g, f (γ*g) = f g) →
    let C := fun g : G => ∫ u : D, ((χ u.val)⁻¹ : ℂˣ).val * f (u.val.val*g) ∂μ
    let period := fun (z : A → G) (g : G) => ∫ v : B, C (z v.val * g) ∂ν
    let L := period x
    let R := period y
    IsLocallyConstant C ∧
    (∀ (h : H) (g : G), C (h.val*g) = (χ h : ℂ) * C g)) := by
  classical
  intro k F _ _ _ _ _ P K O A _ _ d ψ G _ _ _ _ _ Γ H _ _ χ x y D r μ B b ν root
    _ _ _ _ _ hχ hχΓ _ _ _ _ hc _ hr he _ hm _ _ _ _ _ _ _ f hf hΓ C period L R
  constructor
  · apply (IsLocallyConstant.iff_exists_open C).mpr
    intro g
    let V := {p : H × G | f (p.1.val * p.2) = f (p.1.val * g)}
    have ho : IsOpen V := by
      refine isOpen_iff_mem_nhds.mpr ?_
      intro p hp
      have c1 : Continuous (fun q : H × G => q.1.val * q.2) :=
        (continuous_subtype_val.comp continuous_fst).mul continuous_snd
      have c2 : Continuous (fun q : H × G => q.1.val * g) :=
        (continuous_subtype_val.comp continuous_fst).mul continuous_const
      filter_upwards [(hf.comp_continuous c1).eventually_eq p,
        (hf.comp_continuous c2).eventually_eq p] with q hq hq'
      exact hq.trans (Eq.trans hp hq'.symm)
    have hV : D ×ˢ ({g} : Set G) ⊆ V := by
      rintro ⟨a,z⟩ ⟨_,(rfl : z = g)⟩
      exact rfl
    obtain ⟨U,W,_,hw,hu,hg,huw⟩ := generalized_tube_lemma hc isCompact_singleton ho hV
    refine ⟨W,hw,hg rfl,fun z hz => ?_⟩
    unfold C
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    exact congrArg (_ * ·) (show f (u.val.val * z) = f (u.val.val * g) from
      huw (a:=(u.val,z)) ⟨hu u.prop,hz⟩)
  intro h g
  let J := fun u : D => ((χ u.val)⁻¹ : ℂˣ).val * f (u.val.val*g)
  have hj : Continuous J := by
    have c1 : Continuous (fun u : D => ((χ u.val)⁻¹ : ℂˣ).val) :=
      Units.continuous_val.comp ((hχ.inv.continuous).comp continuous_subtype_val)
    have c2 : Continuous (fun u : D => u.val.val * g) :=
      (continuous_subtype_val.comp continuous_subtype_val).mul continuous_const
    exact c1.mul (hf.continuous.comp c2)
  have hchange : C g = ∫ u : D, J (r (u.val*h)) ∂μ := by
    have hev := integral_map (μ:=μ) (hm h).measurable.aemeasurable
      (f:=J) hj.aestronglyMeasurable
    rw [(hm h).map_eq] at hev
    exact hev
  rw [hchange, ← integral_const_mul]
  unfold C
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  let v := r (u.val*h)
  have hmΓ : (u.val*h).val * v.val.val⁻¹ ∈ Γ :=
    (he (u.val*h) v.val).mp (hr v).symm
  have hχv := hχΓ (u.val*h*v.val⁻¹) hmΓ
  rw [map_mul,map_inv,mul_inv_eq_one,map_mul] at hχv
  have hf' := hΓ _ hmΓ (v.val.val*g)
  rw [mul_assoc,inv_mul_cancel_left, Subgroup.coe_mul, mul_assoc] at hf'
  change ((χ u.val)⁻¹ : ℂˣ).val * f (u.val.val*(h.val*g)) = (χ h : ℂ) * (((χ v.val)⁻¹ : ℂˣ).val * f (v.val.val * g))
  rw [hf', ← hχv, ← mul_assoc, ← Units.val_mul, mul_inv_rev, mul_inv_cancel_left]

open MeasureTheory in
set_option maxHeartbeats 800000 in
lemma int420 {F A : Type} [Field F] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [MeasurableSpace A] [BorelSpace A] [T2Space A] (d : F →+* A) (ψ : A → ℂˣ)
    (B : Set A) (b : A → B) (ν : MeasureTheory.Measure B)
    (hc : Continuous ψ) (ha : ∀ s t, ψ (s+t) = ψ s * ψ t) (hp : ∀ a, ψ (d a) = 1)
    (hn : ∃ s, ψ s ≠ 1) (hB : IsCompact B) (hr : ∀ v : B, b v.val = v)
    (hb : ∀ s t : A, b s = b t ↔ s - t ∈ Set.range d)
    (hv : MeasureTheory.IsProbabilityMeasure ν)
    (hm : ∀ t : A, MeasureTheory.MeasurePreserving (fun v : B => b (v.val+t)) ν ν)
    (c : F →₀ ℂ) (a : F) :
    (∫ v : B, (ψ (d (-a)*v.val) : ℂ) * (∑ i ∈ c.support, c i * (ψ (d i*v.val) : ℂ)) ∂ν) = c a := by
  classical
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let χ (i : F) (v : B) : ℂ := ψ (d i * v.val)
  have hχ (i : F) : Continuous (χ i) :=
    Units.continuous_val.comp (hc.comp (continuous_const.mul continuous_subtype_val))
  have h0 : ψ 0 = 1 := by simpa using hp 0
  have rep (i : F) (s : A) : χ i (b s) = (ψ (d i*s) : ℂ) := by
    obtain ⟨r,hr'⟩ := (hb (b s).val s).mp (hr _)
    have e : (b s).val = d r + s := by rw [hr',sub_add_cancel]
    unfold χ
    rw [e,mul_add,← map_mul,ha,hp,one_mul]
  have van (i : F) (hi : i ≠ 0) : (∫ v, χ i v ∂ν) = 0 := by
    obtain ⟨s,hs⟩ := hn
    let t := d i⁻¹ * s
    have ht : d i * t = s := by
      unfold t
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hi, map_one, one_mul]
    have e : (∫ v, χ i v ∂ν) = (ψ s : ℂ) * (∫ v, χ i v ∂ν) := by
      calc
        _ = ∫ v : B, χ i (b (v.val + t)) ∂ν := by
          have eq := integral_map (hm t).measurable.aemeasurable
            ((hχ i).aestronglyMeasurable (μ := Measure.map (fun v : B => b (v.val+t)) ν))
          rw [(hm t).map_eq] at eq
          exact eq
        _ = _ := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun v => by
            change χ i (b (v.val + t)) = (ψ s : ℂ) * χ i v
            rw [rep,mul_add,ht,add_comm,ha,Units.val_mul]
    by_contra hne
    apply hs
    apply Units.ext
    exact mul_right_cancel₀ hne (e.symm.trans (one_mul _).symm)
  have hw (v : B) :
      (ψ (d (-a)*v.val) : ℂ) * (∑ i ∈ c.support, c i * (ψ (d i*v.val) : ℂ)) =
        ∑ i ∈ c.support, c i * χ (i-a) v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold χ
    rw [sub_eq_add_neg,map_add,add_mul,ha,Units.val_mul]
    ring
  simp_rw [hw]
  rw [integral_finsetSum c.support (f := fun i v => c i * χ (i-a) v) (fun i _ =>
    (continuous_const.mul (hχ (i-a))).integrable_of_hasCompactSupport (.of_compactSpace _))]
  rw [Finset.sum_eq_single a]
  · simp [χ,h0]
  · intro i _ hi
    rw [integral_const_mul,van _ (sub_ne_zero.mpr hi),mul_zero]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

open MeasureTheory in
set_option maxHeartbeats 1700000 in
lemma rat420 : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let K := fun v : P => v.val.valuation.Completion
    let O := fun v : P => (Valued.v (R := K v)).valuationSubring
    let A := RestrictedProduct K (fun v => (O v : Set (K v))) Filter.cofinite
    ∀ [MeasurableSpace A] [BorelSpace A]
      (d : F →+* A) (ψ : A → ℂˣ)
      (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [SecondCountableTopology G]
      (Γ H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
      (χ : H →* ℂˣ) (x y : A → G)
      (D : Set H) (r : H → D) (μ : MeasureTheory.Measure D)
      (B : Set A) (b : A → B) (ν : MeasureTheory.Measure B),
    let root := fun z : A → G =>
      Continuous z ∧ (∀ s t, z (s+t) = z s * z t) ∧ (∀ a : F, z (d a) ∈ Γ) ∧
      ∀ (s : A) (h : H), ∃ h' : H,
        h'.val = z s * h.val * (z s)⁻¹ ∧ χ h' = χ h
    (∀ a w, (d a) w = (↑(WithVal.toVal w.val.valuation a) : K w)) →
    Continuous ψ → (∀ s t, ψ (s+t) = ψ s * ψ t) →
    (∀ a, ψ (d a) = 1) → (∃ s, ψ s ≠ 1) →
    IsLocallyConstant χ → (∀ h : H, h.val ∈ Γ → χ h = 1) →
    root x → root y →
    (∀ s t, ∃ h : H, h.val = x s * y t * (x s)⁻¹ * (y t)⁻¹ ∧ χ h = ψ (s*t)) →
    IsOpen D → IsCompact D → Continuous r → (∀ u : D, r u.val = u) →
    (∀ h l : H, r h = r l ↔ h.val * l.val⁻¹ ∈ Γ) →
    MeasureTheory.IsProbabilityMeasure μ →
    (∀ h : H, MeasureTheory.MeasurePreserving (fun u : D => r (u.val*h)) μ μ) →
    IsOpen B → IsCompact B → Continuous b → (∀ v : B, b v.val = v) →
    (∀ s t : A, b s = b t ↔ s - t ∈ Set.range d) →
    MeasureTheory.IsProbabilityMeasure ν →
    (∀ t : A, MeasureTheory.MeasurePreserving (fun v : B => b (v.val+t)) ν ν) →
    ∀ f : G → ℂ, IsLocallyConstant f → (∀ γ ∈ Γ, ∀ g, f (γ*g) = f g) →
    let C := fun g : G => ∫ u : D, ((χ u.val)⁻¹ : ℂˣ).val * f (u.val.val*g) ∂μ
    let period := fun (z : A → G) (g : G) => ∫ v : B, C (z v.val * g) ∂ν
    let L := period x
    let R := period y
    ∀ a : F, ∀ g : G, C (x (d a)*g) = C g ∧ C (y (d a)*g) = C g) := by
  classical
  intro k F _ _ _ _ _ P K O A _ _ d ψ G _ _ _ _ _ Γ H _ _ χ x y D r μ B b ν root
    _ _ _ _ _ hχ hΓ hx hy _ ho hc hr hd he hm hu _ _ _ _ _ _ _ f hf hl C period L R a g
  have hrep (h : H) : h.val * (r h).val.val⁻¹ ∈ Γ :=
    (he h (r h).val).mp (hd (r h)).symm
  have hch (h : H) : χ (r h).val = χ h := by
    have e := hΓ (h * (r h).val⁻¹) (hrep h)
    rw [map_mul,map_inv,mul_inv_eq_one] at e
    exact e.symm
  have hff (h : H) (t : G) : f ((r h).val.val*t) = f (h.val*t) := by
    have e := hl _ (hrep h) ((r h).val.val*t)
    rw [mul_assoc,inv_mul_cancel_left] at e
    exact e.symm
  have key (z : A → G) (hz : root z) : C (z (d a)*g) = C g := by
    let w := z (d a)
    have hw : w ∈ Γ := hz.2.2.1 a
    choose T hT hχT using hz.2.2.2 (d a)
    change ∀ h : H, (T h).val = w * h.val * w⁻¹ at hT
    have hTc : Continuous T := continuous_induced_rng.mpr (by
      change Continuous fun h : H => (T h).val
      simp only [hT]
      exact (continuous_const.mul continuous_subtype_val).mul continuous_const)
    let t : D → D := fun u => r (T u.val)
    have ht : Measurable t := (hr.comp (hTc.comp continuous_subtype_val)).measurable
    have hprob : IsProbabilityMeasure (μ.map t) := by
      constructor
      rw [Measure.map_apply ht MeasurableSet.univ,Set.preimage_univ,hm.measure_univ]
    have htμ : μ.map t = μ := by
      have : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
      apply SD.unique H (Γ.comap H.subtype) D r μ _
        ⟨ho,hc,hr,hd,hrep,he,hm,hu⟩ hprob
      intro q
      obtain ⟨l,hlq,_⟩ := hz.2.2.2 (-(d a)) q
      have h0 : z 0 = 1 := by
        apply mul_left_cancel (a:=z 0)
        rw [← hz.2.1,zero_add,mul_one]
      have hneg : z (-(d a)) = w⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [show w = z (d a) from rfl,← hz.2.1,neg_add_cancel,h0]
      rw [hneg] at hlq
      have hfun : (fun u : D => r (u.val*q)) ∘ t = t ∘ (fun u : D => r (u.val*l)) := by
        funext u
        change r ((r (T u.val)).val*q) = r (T (r (u.val*l)).val)
        have h1 : r ((r (T u.val)).val*q) = r (T u.val * q) := by
          apply (he _ _).mpr
          simp only [Subgroup.coe_mul,mul_inv_rev, mul_assoc,mul_inv_cancel_left]
          exact (he _ _).mp (hd _)
        rw [h1]
        apply (he _ _).mpr
        have eq : (T u.val * q).val * (T (r (u.val*l)).val).val⁻¹ =
            w * ((u.val*l).val * (r (u.val*l)).val.val⁻¹) * w⁻¹ := by
          rw [Subgroup.coe_mul,Subgroup.coe_mul,hT,hT,hlq]
          group
        rw [eq]
        exact Γ.mul_mem (Γ.mul_mem hw (hrep _)) (Γ.inv_mem hw)
      refine ⟨(hu q).measurable,?_⟩
      rw [Measure.map_map (hu q).measurable ht,hfun,← Measure.map_map ht (hu l).measurable,
        (hu l).map_eq]
    let Φ : D → ℂ := fun u => ((χ u.val)⁻¹ : ℂˣ).val * f (u.val.val * (w*g))
    have hcΦ : Continuous Φ :=
      (Units.continuous_val.comp (hχ.continuous.comp continuous_subtype_val).inv).mul
        (hf.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const))
    change (∫ u, Φ u ∂μ) = _
    have hi := integral_map ht.aemeasurable (hcΦ.aestronglyMeasurable (μ:=μ.map t))
    rw [htμ] at hi
    rw [hi]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    change ((χ (r (T u.val)).val)⁻¹ : ℂˣ).val * f ((r (T u.val)).val.val * (w*g)) =
      ((χ u.val)⁻¹ : ℂˣ).val * f (u.val.val * g)
    rw [hch,hχT,hff,hT,mul_assoc,inv_mul_cancel_left,mul_assoc,hl _ hw]
  exact ⟨key x hx,key y hy⟩

set_option maxHeartbeats 2400000 in

theorem Conjectures.LanglandsBridges.V4BAdelicRootPeriodFourierExchange : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let K := fun v : P => v.val.valuation.Completion
    let O := fun v : P => (Valued.v (R := K v)).valuationSubring
    let A := RestrictedProduct K (fun v => (O v : Set (K v))) Filter.cofinite
    ∀ [MeasurableSpace A] [BorelSpace A]
      (d : F →+* A) (ψ : A → ℂˣ)
      (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [SecondCountableTopology G]
      (Γ H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
      (χ : H →* ℂˣ) (x y : A → G)
      (D : Set H) (r : H → D) (μ : MeasureTheory.Measure D)
      (B : Set A) (b : A → B) (ν : MeasureTheory.Measure B),
    let root := fun z : A → G =>
      Continuous z ∧ (∀ s t, z (s+t) = z s * z t) ∧ (∀ a : F, z (d a) ∈ Γ) ∧
      ∀ (s : A) (h : H), ∃ h' : H,
        h'.val = z s * h.val * (z s)⁻¹ ∧ χ h' = χ h
    (∀ a w, (d a) w = (↑(WithVal.toVal w.val.valuation a) : K w)) →
    Continuous ψ → (∀ s t, ψ (s+t) = ψ s * ψ t) →
    (∀ a, ψ (d a) = 1) → (∃ s, ψ s ≠ 1) →
    IsLocallyConstant χ → (∀ h : H, h.val ∈ Γ → χ h = 1) →
    root x → root y →
    (∀ s t, ∃ h : H, h.val = x s * y t * (x s)⁻¹ * (y t)⁻¹ ∧ χ h = ψ (s*t)) →
    IsOpen D → IsCompact D → Continuous r → (∀ u : D, r u.val = u) →
    (∀ h l : H, r h = r l ↔ h.val * l.val⁻¹ ∈ Γ) →
    MeasureTheory.IsProbabilityMeasure μ →
    (∀ h : H, MeasureTheory.MeasurePreserving (fun u : D => r (u.val*h)) μ μ) →
    IsOpen B → IsCompact B → Continuous b → (∀ v : B, b v.val = v) →
    (∀ s t : A, b s = b t ↔ s - t ∈ Set.range d) →
    MeasureTheory.IsProbabilityMeasure ν →
    (∀ t : A, MeasureTheory.MeasurePreserving (fun v : B => b (v.val+t)) ν ν) →
    ∀ f : G → ℂ, IsLocallyConstant f → (∀ γ ∈ Γ, ∀ g, f (γ*g) = f g) →
    let C := fun g : G => ∫ u : D, ((χ u.val)⁻¹ : ℂˣ).val * f (u.val.val*g) ∂μ
    let period := fun (z : A → G) (g : G) => ∫ v : B, C (z v.val * g) ∂ν
    let L := period x
    let R := period y
    IsLocallyConstant C ∧
    (∀ (h : H) (g : G), C (h.val*g) = (χ h : ℂ) * C g) ∧
    (∀ a : F, ∀ g : G, C (x (d a)*g) = C g ∧ C (y (d a)*g) = C g) ∧
    (∀ g : G, ∃ T : Finset F,
      (∀ a ∉ T, L (y (-(d a))*g) = 0 ∧ R (x (d a)*g) = 0) ∧
      ∀ t : A,
        C (x t*g) = ∑ a ∈ T, L (y (-(d a))*g) * (ψ (d a*t) : ℂ) ∧
        C (y t*g) = ∑ a ∈ T, R (x (d a)*g) * (ψ (d a*t) : ℂ)) ∧
    (∀ g : G, C g ≠ 0 → ∃ a b' : F, L (y (-(d a))*g) ≠ 0 ∧ R (x (d b')*g) ≠ 0) ∧
    (L = 0 ↔ C = 0) ∧ (R = 0 ↔ C = 0)) := by
  classical
  intro k F _ _ _ _ _ P K O A _ _ d ψ G _ _ _ _ _ Γ H _ _ χ x y D r μ B b ν root
    hd hc ha hp hn hχ hχΓ hx hy hxy hDo hDc hr hrr hreq hμ hmp hBo hBc hb hbb hbe hν hnp f hf hfΓ C period L R
  let : Fact (∀ v : P, IsOpen (O v : Set (K v))) := ⟨fun _ => Valued.isOpen_valuationSubring _⟩
  let : IsTopologicalRing A := RestrictedProduct.isTopologicalRing K (B := O)
  obtain ⟨hl,hh⟩ := per420 k F d ψ G Γ H χ x y D r μ B b ν hd hc ha hp hn hχ hχΓ hx hy hxy hDo hDc hr hrr hreq hμ hmp hBo hBc hb hbb hbe hν hnp f hf hfΓ
  have hi : ∀ a : F, ∀ g : G, C (x (d a)*g) = C g ∧ C (y (d a)*g) = C g := rat420 k F d ψ G Γ H χ x y D r μ B b ν hd hc ha hp hn hχ hχΓ hx hy hxy hDo hDc hr hrr hreq hμ hmp hBo hBc hb hbb hbe hν hnp f hf hfΓ
  obtain ⟨_,_,four⟩ := Conjectures.LanglandsBridges.V4SlAdelicRationalFourierDuality k F d ψ hd hc ha hp hn
  have hzero (z : A → G) (hz : root z) : z 0 = 1 := by
    exact mul_left_cancel (a := z 0) (by rw [← hz.2.1,add_zero,mul_one])
  have hcom (s t : A) (g : G) :
      C (x s * (y t * g)) = (ψ (s*t) : ℂ) * C (y t * (x s * g)) := by
    obtain ⟨h,he,hh'⟩ := hxy s t
    rw [← hh', ← hh, he]
    congr 1
    group
  have hex (g : G) : ∃ T : Finset F,
      (∀ a ∉ T, L (y (-(d a))*g) = 0 ∧ R (x (d a)*g) = 0) ∧
      ∀ t : A,
        C (x t*g) = ∑ a ∈ T, L (y (-(d a))*g) * (ψ (d a*t) : ℂ) ∧
        C (y t*g) = ∑ a ∈ T, R (x (d a)*g) * (ψ (d a*t) : ℂ) := by
    have hper (z : A → G) (hz : root z) (h : ∀ a g, C (z (d a)*g) = C g) :
        ∃! c : F →₀ ℂ, ∀ t, C (z t*g) = ∑ a ∈ c.support, c a * (ψ (d a*t) : ℂ) := by
      apply four (fun t => C (z t*g)) (hl.comp_continuous (hz.1.mul continuous_const))
      intro a t
      rw [add_comm, hz.2.1, mul_assoc, h]
    obtain ⟨u,hu,_⟩ := hper x hx (fun a g => (hi a g).1)
    obtain ⟨w,hw,_⟩ := hper y hy (fun a g => (hi a g).2)
    have hu' (a : F) : L (y (-(d a))*g) = u a := by
      change (∫ v : B, C (x v.val * (y (-(d a))*g)) ∂ν) = _
      rw [← int420 d ψ B b ν hc ha hp hn hBc hbb hbe hν hnp u a]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with v
      rw [hcom, mul_comm v.val, ← map_neg, (hi (-a) _).2, hu]
    have hw' (a : F) : R (x (d a)*g) = w a := by
      change (∫ v : B, C (y v.val * (x (d a)*g)) ∂ν) = _
      rw [← int420 d ψ B b ν hc ha hp hn hBc hbb hbe hν hnp w a]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with v
      rw [← hw, ← (hi a (y v.val * g)).1, hcom, ← mul_assoc (ψ (d (-a) * v.val) : ℂ),
        ← Units.val_mul, ← ha, ← add_mul, ← map_add, neg_add_cancel, map_zero, zero_mul,
        show ψ 0 = 1 by simpa using hp 0, Units.val_one, one_mul]
    refine ⟨u.support ∪ w.support, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_union, not_or] at ha
      rw [hu',hw']
      exact ⟨Finsupp.notMem_support_iff.mp ha.1,Finsupp.notMem_support_iff.mp ha.2⟩
    · intro t
      simp only [hu',hw',hu,hw]
      exact ⟨Finset.sum_subset Finset.subset_union_left (fun i _ hi => by
        rw [Finsupp.notMem_support_iff.mp hi,zero_mul]),
        Finset.sum_subset Finset.subset_union_right (fun i _ hi => by
        rw [Finsupp.notMem_support_iff.mp hi,zero_mul])⟩
  have hw (g : G) (hg : C g ≠ 0) :
      ∃ a b' : F, L (y (-(d a))*g) ≠ 0 ∧ R (x (d b')*g) ≠ 0 := by
    obtain ⟨T,_,he⟩ := hex g
    obtain ⟨h1,h2⟩ := he 0
    rw [hzero x hx,one_mul] at h1
    rw [hzero y hy,one_mul] at h2
    obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.symm.trans_ne hg)
    obtain ⟨b',_,hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h2.symm.trans_ne hg)
    exact ⟨a,b',left_ne_zero_of_mul ha,left_ne_zero_of_mul hb'⟩
  refine ⟨hl,hh,hi,hex,hw,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    funext g
    by_contra hn
    obtain ⟨a,_,he,_⟩ := hw g hn
    exact he (congrFun h _)
  · intro h
    funext g
    simp [L,period,h]
  · intro h
    funext g
    by_contra hn
    obtain ⟨_,a,_,he⟩ := hw g hn
    exact he (congrFun h _)
  · intro h
    funext g
    simp [R,period,h]
