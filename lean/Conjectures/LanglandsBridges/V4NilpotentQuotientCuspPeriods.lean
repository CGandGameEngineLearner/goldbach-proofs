import Mathlib

section
variable {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  {D C : Subgroup U} {Y : Type} [TopologicalSpace Y] [T2Space Y] {q : U → Y}

lemma cuspSurj (hDC : ∀ x : U, ∃ d ∈ D, ∃ c ∈ C, x = d * c)
    (hs : Function.Surjective q) (he : ∀ x y : U, q x = q y ↔ x * y⁻¹ ∈ D) :
    Function.Surjective (fun c : C => q c.val) := by
  intro y
  obtain ⟨x,rfl⟩ := hs y
  obtain ⟨d,hd,c,hc,rfl⟩ := hDC x
  refine ⟨⟨c,hc⟩, Eq.symm ((he _ c).mpr ?_)⟩
  simpa using hd

lemma cuspRight (hc : IsCompact (C : Set U))
    (hDC : ∀ x : U, ∃ d ∈ D, ∃ c ∈ C, x = d * c) (hq : Continuous q)
    (hs : Function.Surjective q) (he : ∀ x y : U, q x = q y ↔ x * y⁻¹ ∈ D)
    (u : U) : ∃ r : Y → Y, Continuous r ∧ ∀ x, r (q x) = q (x * u) := by
  classical
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let r : Y → Y := fun y => q ((hs y).choose * u)
  have hr : ∀ x, r (q x) = q (x * u) := by
    intro x
    apply (he _ _).mpr
    simpa [mul_assoc] using (he _ _).mp (hs (q x)).choose_spec
  refine ⟨r, ?_, hr⟩
  have hcont : Continuous (fun c : C => q c.val) := hq.comp continuous_subtype_val
  have hquot := hcont.isClosedMap.isQuotientMap hcont (cuspSurj hDC hs he)
  apply hquot.continuous_iff.mpr
  change Continuous (fun c : C => r (q c.val))
  simp_rw [hr]
  exact hq.comp (continuous_subtype_val.mul continuous_const)

lemma cuspFinite (hc : IsCompact (C : Set U)) (g : U → ℂ) (hg : IsLocallyConstant g) :
    (Set.range fun c : C => fun x : C => g (c.val * x.val)).Finite := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let F : C → C → ℂ := fun c x => g (c.val * x.val)
  suffices h : IsLocallyConstant F from h.range_finite
  intro s
  rw [isOpen_iff_forall_mem_open]
  intro c hc'
  have h1 : IsLocallyConstant (fun p : C × C => F p.1 p.2) :=
    hg.comp_continuous ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))
  have h2 : IsLocallyConstant (fun p : C × C => F c p.2) :=
    hg.comp_continuous (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  have ho : IsOpen {p : C × C | F p.1 p.2 = F c p.2} := by
    simpa only [Pi.sub_apply, sub_eq_zero] using (h1.sub h2).isOpen_fiber 0
  obtain ⟨u,v,hu,_,hcu,hv,huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := c)) (isCompact_univ (X := C)) ho (by
      rintro ⟨a,b⟩ ⟨ha,_⟩
      change a = c at ha
      subst a
      rfl)
  refine ⟨u, ?_, hu, hcu (Set.mem_singleton c)⟩
  intro a ha
  have he : F a = F c := funext fun b => huv (show (a,b) ∈ u ×ˢ v from ⟨ha,hv (Set.mem_univ _)⟩)
  change F a ∈ s
  rw [he]
  exact hc'
end

open scoped commutatorElement in
lemma avg {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [Group.IsNilpotent U]
    (D : Subgroup U) (g : U → ℂ) (hg : IsLocallyConstant g)
    (hd : ∀ d ∈ D, ∀ x, g (d*x) = g x)
    (hf : ∀ (i : ℕ) (h : U → ℂ), IsLocallyConstant h → (∀ d ∈ D, ∀ x, h (d*x) = h x) →
      (∀ z ∈ Subgroup.upperCentralSeries U i, ∀ x, h (z*x) = h x) →
      (Set.range fun z : ↥(Subgroup.upperCentralSeries U (i+1)) => fun x : U => h (z.val * x)).Finite) :
    ∃ S : Finset U, S.Nonempty ∧ ∀ x : U, ∑ s ∈ S, g (s*x) = ∑ s ∈ S, g (s*1) := by
  classical
  let Z := Subgroup.upperCentralSeries U
  let F := fun (S : Finset U) (x : U) => ∑ s ∈ S, g (s*x)
  have lc (S : Finset U) : IsLocallyConstant (F S) := by
    induction S using Finset.induction_on with
    | empty => simp [F]; exact IsLocallyConstant.const _
    | @insert a S ha ih =>
      have h : F (insert a S) = fun x => g (a*x) + F S x := by
        funext x
        simp [F, ha]
      rw [h]
      exact (hg.comp_continuous (continuous_const.mul continuous_id : Continuous (fun x : U => a*x))).comp₂ ih (· + ·)
  have aux (i : ℕ) : ∃ S : Finset U, S.Nonempty ∧ (∀ s ∈ S, s ∈ Z i) ∧
      (∀ d ∈ D, ∀ x, F S (d*x) = F S x) ∧ (∀ z ∈ Z i, ∀ x, F S (z*x) = F S x) := by
    induction i with
    | zero =>
      refine ⟨{1}, by simp, by simp, ?_, ?_⟩
      · simpa [F] using hd
      · simp [Z, Subgroup.upperCentralSeries_zero]
    | succ i ih =>
      obtain ⟨S,hs,hz,hD,hZ⟩ := ih
      let O := Set.range fun z : ↥(Z (i+1)) => fun x : U => F S (z.val*x)
      letI : Fintype O := (hf i (F S) (lc S) hD hZ).fintype
      have rep (o : O) : ∃ z : ↥(Z (i+1)), (fun x : U => F S (z.val*x)) = o.val := o.property
      choose t ht using rep
      have ev (o : O) (x : U) : F S ((t o).val*x) = o.val x := congrFun (ht o) x
      let m : O × U → U := fun p => p.2 * (t p.1).val
      let A : Finset (O × U) := Finset.univ ×ˢ S
      have inj : Set.InjOn m (A : Set (O × U)) := by
        rintro ⟨a,s⟩ ha ⟨b,r⟩ hb he
        have hs' := hz s (Finset.mem_product.mp ha).2
        have hr' := hz r (Finset.mem_product.mp hb).2
        change s * (t a).val = r * (t b).val at he
        have hab : a = b := by
          apply Subtype.ext
          funext x
          rw [← ev, ← ev, ← hZ s hs' ((t a).val*x), ← hZ r hr' ((t b).val*x),
            ← mul_assoc, he, mul_assoc]
        subst b
        exact Prod.ext rfl (mul_right_cancel he)
      have sum (x : U) : F (A.image m) x = ∑ o : O, o.val x := by
        unfold F
        rw [Finset.sum_image inj, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro o _
        simpa only [F, m, mul_assoc] using ev o x
      refine ⟨A.image m, ?_, ?_, ?_, ?_⟩
      · obtain ⟨s,hs'⟩ := hs
        let o : O := ⟨_, ⟨1,rfl⟩⟩
        exact ⟨m (o,s), Finset.mem_image.mpr ⟨(o,s), Finset.mem_product.mpr ⟨Finset.mem_univ _,hs'⟩,rfl⟩⟩
      · intro y hy
        obtain ⟨⟨o,s⟩,h,rfl⟩ := Finset.mem_image.mp hy
        exact (Z (i+1)).mul_mem (Subgroup.upperCentralSeries_mono U (Nat.le_succ i)
          (hz _ (Finset.mem_product.mp h).2)) (t o).property
      · intro d hd' x
        rw [sum, sum]
        apply Finset.sum_congr rfl
        intro o _
        have hc : ⁅(t o).val,d⁆ ∈ Z i := Subgroup.mem_upperCentralSeries_succ_iff.mp (t o).property d
        rw [← ev, ← ev, show (t o).val * (d*x) = ⁅(t o).val,d⁆ * (d * ((t o).val * x)) by
          rw [commutatorElement_def]; group, hZ _ hc, hD d hd']
      · intro z hz' x
        let tr (u : ↥(Z (i+1))) (o : O) : O :=
          ⟨fun y => o.val (u.val*y), ⟨t o * u, by funext y; simp only [Subgroup.coe_mul, mul_assoc, ev]⟩⟩
        let u : ↥(Z (i+1)) := ⟨z,hz'⟩
        let e : O ≃ O :=
          { toFun := tr u
            invFun := tr u⁻¹
            left_inv := by intro o; apply Subtype.ext; funext y; simp [tr]
            right_inv := by intro o; apply Subtype.ext; funext y; simp [tr] }
        rw [sum, sum]
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  obtain ⟨S,hs,_,_,hinv⟩ := aux (Group.nilpotencyClass U)
  refine ⟨S,hs,fun x => ?_⟩
  simpa only [F, mul_one] using hinv x (by simp [Z]) 1

open MeasureTheory
open scoped commutatorElement
section
variable {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] {D C : Subgroup U}
lemma hyOrbit (hDC : ∀ x : U, ∃ d ∈ D, ∃ c ∈ C, x = d * c)
    (i : ℕ) (h : U → ℂ) (hd : ∀ d ∈ D, ∀ x, h (d*x) = h x)
    (hz : ∀ z ∈ Subgroup.upperCentralSeries U i, ∀ x, h (z*x) = h x)
    (hk : (Set.range fun c : C => fun x : C => h (c.val * x.val)).Finite) :
    (Set.range fun z : ↥(Subgroup.upperCentralSeries U (i+1)) => fun x : U => h (z.val * x)).Finite := by
  classical
  have decomp : ∀ x : U, ∃ c : C, ∃ d ∈ D, x = d * c.val := by
    intro x
    obtain ⟨d, hd', c, hc, e⟩ := hDC x
    exact ⟨⟨c,hc⟩,d,hd',e⟩
  choose b hb using decomp
  refine (hk.image (fun f : C → ℂ => fun x : U => f (b x))).subset ?_
  rintro _ ⟨z, rfl⟩
  refine ⟨_, ⟨b z.val,rfl⟩, ?_⟩
  funext x
  have sw (y : U) : h (z.val*y) = h (y*z.val) := by
    have e := hz _ (Subgroup.mem_upperCentralSeries_succ_iff.mp z.property y) (y*z.val)
    rw [show ⁅z.val,y⁆ * (y*z.val) = z.val*y by rw [commutatorElement_def]; group] at e
    exact e
  obtain ⟨d,hd',ed⟩ := hb x
  obtain ⟨k,hk',ek⟩ := hb z.val
  change h ((b z.val).val * (b x).val) = h (z.val*x)
  conv_rhs =>
    rw [sw, ed, mul_assoc, hd d hd', ← sw, ek, mul_assoc, hd k hk']
end

open MeasureTheory
section
variable {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [SecondCountableTopology U]
    {D C : Subgroup U} [MeasurableSpace C] [BorelSpace C] {μ : Measure C}
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
lemma hyPeriod (hc : IsCompact (C : Set U))
    (hDC : ∀ x : U, ∃ d ∈ D, ∃ c ∈ C, x = d * c)
    (g : U → ℂ) (hg : Continuous g) (hd : ∀ d ∈ D, ∀ x, g (d*x) = g x)
    (ha : ∃ S : Finset U, S.Nonempty ∧ ∀ x : U, ∑ s ∈ S, g (s*x) = ∑ s ∈ S, g (s*1)) :
    ((∫ c : C, g c.val ∂μ) = 0 ↔ ∃ S : Finset U, S.Nonempty ∧ ∀ x : U, (∑ s ∈ S, g (s*x)) = 0) := by
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  have eq (s : U) : (∫ x : C, g (s*x.val) ∂μ) = ∫ x : C, g x.val ∂μ := by
    obtain ⟨d, hd', c, hc', rfl⟩ := hDC s
    simp_rw [mul_assoc, hd d hd']
    exact integral_mul_left_eq_self (μ := μ) (fun x : C => g x.val) ⟨c,hc'⟩
  have calcSum (S : Finset U) (a : ℂ) (h : ∀ x : U, ∑ s ∈ S, g (s*x) = a) :
      (S.card : ℂ) * (∫ x : C, g x.val ∂μ) = a := by
    have int (s : U) (_hs : s ∈ S) : Integrable (fun x : C => g (s*x.val)) μ :=
      (hg.comp (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have e := integral_finsetSum S int
    simp_rw [h, eq] at e
    simpa [nsmul_eq_mul] using e.symm
  constructor
  · intro hz
    obtain ⟨S,hS,h⟩ := ha
    refine ⟨S,hS,fun x => ?_⟩
    rw [h x, ← calcSum S _ h, hz, mul_zero]
  · rintro ⟨S,hS,h⟩
    exact (mul_eq_zero.mp (calcSum S 0 h)).resolve_left
      (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS))
end

open MeasureTheory
open scoped ENNReal
theorem hyFlexUnique : (by
  classical
  exact
    ∀ (U : Type) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
      [T2Space U] [SecondCountableTopology U] [Group.IsNilpotent U],
    (∀ x : U, ∃ n : ℕ, 0 < n ∧ x ^ n = 1) →
    ∀ (D C : Subgroup U), DiscreteTopology D → IsCompact (C : Set U) →
    (∀ x : U, ∃ d ∈ D, ∃ c ∈ C, x = d * c) →
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
      [MeasurableSpace Y] [BorelSpace Y] (q : U → Y),
    Continuous q → Function.Surjective q →
    (∀ x y : U, q x = q y ↔ x * y⁻¹ ∈ D) →
    ∀ [MeasurableSpace C] [BorelSpace C] (μ : MeasureTheory.Measure C),
    MeasureTheory.IsProbabilityMeasure μ → MeasureTheory.Measure.IsMulLeftInvariant μ →
    let ν := μ.map (fun c : C => q c.val)
    let inv := fun ρ : MeasureTheory.Measure Y =>
      MeasureTheory.IsProbabilityMeasure ρ ∧
      ∀ (u : U) (r : Y → Y), (∀ x, r (q x) = q (x * u)) → ρ.map r = ρ
    ∀ ρ, inv ρ → ρ = ν) := by
  classical
  intro U _ _ _ _ _ _ _ D C _ hc hdc Y _ _ _ _ q hq hs he _ _ μ hm hi ν inv ρ hr
  letI : IsProbabilityMeasure ρ := hr.1
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let Q : C → Y := fun c => q c.val
  have hQ : Continuous Q := hq.comp continuous_subtype_val
  have hQs : Function.Surjective Q := by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨d,hd,c,hc',rfl⟩ := hdc x
    exact ⟨⟨c,hc'⟩, ((he _ _).mpr (by simpa using hd) : q (d*c) = q c).symm⟩
  let R : Y → C → Y := fun y c => Q (Function.surjInv hQs y * c)
  have hR (x : U) (c : C) : R (q x) c = q (x * c.val) := by
    apply (he _ _).mpr
    change ((Function.surjInv hQs (q x)).val * c.val) * (x * c.val)⁻¹ ∈ D
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
    exact (he _ _).mp (Function.surjInv_eq hQs (q x))
  have hcont : Continuous (Function.uncurry R) := by
    let p : C × C → Y × C := fun z => (Q z.1, z.2)
    have hp : Continuous p := (hQ.comp continuous_fst).prodMk continuous_snd
    have hps : Function.Surjective p := fun z => by
      obtain ⟨a,ha⟩ := hQs z.1
      exact ⟨(a,z.2),Prod.ext ha rfl⟩
    apply (hp.isClosedMap.isQuotientMap hp hps).continuous_iff.mpr
    have hcomp : Function.uncurry R ∘ p = fun z : C × C => Q (z.1 * z.2) :=
      funext fun z => hR z.1.val z.2
    rw [hcomp]
    exact hQ.comp (continuous_fst.mul continuous_snd)
  ext A hA
  let f : Y → ℝ≥0∞ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  have hL (y : Y) : (∫⁻ c, f (R y c) ∂μ) = ν A := by
    change (∫⁻ c, (f ∘ Q) (Function.surjInv hQs y * c) ∂μ) = ν A
    rw [← lintegral_map (hf.comp hQ.measurable) (show Measurable (fun c : C => Function.surjInv hQs y * c) from (continuous_const.mul continuous_id).measurable),
        Measure.IsMulLeftInvariant.map_mul_left_eq_self]
    exact (lintegral_map hf hQ.measurable).symm.trans (lintegral_indicator_one hA)
  have hT (c : C) : (∫⁻ y, f (R y c) ∂ρ) = ρ A := by
    have hmr : Measurable (fun y => R y c) :=
      (hcont.comp (continuous_id.prodMk continuous_const)).measurable
    rw [← lintegral_map hf hmr, hr.2 c.val _ (fun x => hR x c)]
    exact lintegral_indicator_one hA
  letI : SecondCountableTopology C := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hswap := lintegral_lintegral_swap (μ := ρ) (ν := μ)
    (f := fun y c => f (R y c)) (hf.comp hcont.measurable).aemeasurable
  simpa only [hL, hT, lintegral_const, measure_univ, mul_one] using hswap.symm

private theorem hyFG (G : Type) [Group G] [Group.IsNilpotent G] :
    Group.FG G → IsMulTorsion G → Finite G := by
  refine Group.nilpotent_center_quotient_ind
    (P := fun H _ _ => Group.FG H → IsMulTorsion H → Finite H) G ?_ ?_
  · intro H _ _ _ _
    infer_instance
  · intro H _ _ ih hfg ht
    letI : Finite (H ⧸ Subgroup.center H) := ih inferInstance
      (IsMulTorsion.of_surjective (QuotientGroup.mk'_surjective _) ht)
    letI : (Subgroup.center H).FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr inferInstance
    letI : CommGroup (Subgroup.center H) := { (inferInstance : Group (Subgroup.center H)) with mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }
    letI : Finite (Subgroup.center H) :=
      CommGroup.finite_of_fg_isMulTorsion _ (ht.subgroup _)
    exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := Subgroup.center H)).symm

theorem hyLocFin {U : Type} [Group U] [Group.IsNilpotent U]
    (ht : ∀ x : U, ∃ n : ℕ, 0 < n ∧ x ^ n = 1) (s : Finset U) :
    ∃ H : Subgroup U, Finite H ∧ ∀ x ∈ s, x ∈ H := by
  let H := Subgroup.closure (s : Set U)
  have tors : IsMulTorsion U := fun x => isOfFinOrder_iff_pow_eq_one.mpr (ht x)
  have hfin : Subgroup.FG H := (Subgroup.fg_iff H).mpr ⟨s,rfl,s.finite_toSet⟩
  exact ⟨H, hyFG H ((Group.fg_iff_subgroup_fg H).mpr hfin) (tors.subgroup H),
    fun _ hx => Subgroup.subset_closure hx⟩

open MeasureTheory
open scoped ENNReal

theorem hyInvEx {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [SecondCountableTopology U] {D C : Subgroup U} {Y : Type}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {q : U → Y}
    (hf : ∀ s : Finset U, ∃ H : Subgroup U, Finite H ∧ ∀ x ∈ s, x ∈ H)
    (hc : IsCompact (C : Set U))
    (hDC : ∀ x : U, ∃ d ∈ D, ∃ c ∈ C, x = d * c) (hq : Continuous q)
    (hs : Function.Surjective q) (he : ∀ x y : U, q x = q y ↔ x * y⁻¹ ∈ D) :
    ∃ ρ : Measure Y, IsProbabilityMeasure ρ ∧
      ∀ (u : U) (r : Y → Y), (∀ x, r (q x) = q (x * u)) → ρ.map r = ρ := by
  classical
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  have hcont : Continuous (fun c : C => q c.val) := hq.comp continuous_subtype_val
  have hsur := cuspSurj hDC hs he
  letI : CompactSpace Y := hsur.compactSpace hcont
  have hquot := hcont.isClosedMap.isQuotientMap hcont hsur
  have hopen : IsOpenMap q := by
    intro V hV
    apply hquot.isCoinducing.isOpen_preimage.mp
    have hsat : q ⁻¹' (q '' V) = ⋃ d : D, (fun x => d.val * x) ⁻¹' V := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        refine Set.mem_iUnion.mpr ⟨⟨_,(he _ _).mp hxy⟩, ?_⟩
        change y * x⁻¹ * x ∈ V
        simpa using hy
      · intro hx
        obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hx
        exact ⟨d.val * x, hd, (he _ _).mpr (by simpa using d.property)⟩
    change IsOpen ((Subtype.val : C → U) ⁻¹' (q ⁻¹' (q '' V)))
    rw [hsat]
    exact (isOpen_iUnion fun d => hV.preimage (continuous_const.mul continuous_id)).preimage
      continuous_subtype_val
  letI : SecondCountableTopology Y :=
    Topology.IsOpenQuotientMap.secondCountableTopology (show IsOpenQuotientMap q from ⟨hs, hq, hopen⟩)
  letI := TopologicalSpace.metrizableSpace_of_t3_secondCountable Y
  choose R hR hact using cuspRight hc hDC hq hs he
  let T : U → Set (ProbabilityMeasure Y) := fun u => {ρ | ρ.map (R u) = ρ}
  have hclosed : ∀ u, IsClosed (T u) :=
    fun u => isClosed_eq (ProbabilityMeasure.continuous_map (hR u)) continuous_id
  have hfin : ∀ s : Finset U, (⋂ u ∈ s, T u).Nonempty := by
    intro s
    obtain ⟨H, hH, hsub⟩ := hf s
    letI := Fintype.ofFinite H
    let m : Measure Y := (Fintype.card H : ℝ≥0∞)⁻¹ •
      Measure.sum (fun x : H => Measure.dirac (q x.val))
    have hm : IsProbabilityMeasure m := by
      constructor
      simp only [m, Measure.smul_apply, Measure.sum_apply_of_countable, tsum_fintype,
        measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)
    refine ⟨⟨m, hm⟩, Set.mem_iInter₂.mpr ?_⟩
    intro u hu
    apply ProbabilityMeasure.toMeasure_injective
    change m.map (R u) = m
    ext A hA
    rw [Measure.map_apply (hR u).measurable hA]
    simp only [m, Measure.smul_apply, Measure.sum_apply_of_countable, tsum_fintype]
    congr 1
    let e := Equiv.mulRight (⟨u,hsub u hu⟩ : H)
    refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp e fun x : H => Measure.dirac (q x.val) A)
    intro x _
    rw [Measure.dirac_apply' _ ((hR u).measurable hA), Measure.dirac_apply' _ hA]
    simp only [Set.indicator, Set.mem_preimage, hact, Pi.one_apply]
    rfl
  obtain ⟨ρ,hρ⟩ := CompactSpace.iInter_nonempty hclosed hfin
  refine ⟨ρ.toMeasure, ρ.property, ?_⟩
  intro u r hr
  have eq : r = R u := by
    funext y
    obtain ⟨x, rfl⟩ := hs y
    rw [hr, hact]
  rw [eq]
  exact congrArg ProbabilityMeasure.toMeasure
    (show ρ.map (R u) = ρ from Set.mem_iInter.mp hρ u)


theorem hyInv : (by
  classical
  exact
    ∀ (U : Type) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
      [T2Space U] [SecondCountableTopology U] [Group.IsNilpotent U],
    (∀ x : U, ∃ n : ℕ, 0 < n ∧ x ^ n = 1) →
    ∀ (D C : Subgroup U), DiscreteTopology D → IsCompact (C : Set U) →
    (∀ x : U, ∃ d ∈ D, ∃ c ∈ C, x = d * c) →
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
      [MeasurableSpace Y] [BorelSpace Y] (q : U → Y),
    Continuous q → Function.Surjective q →
    (∀ x y : U, q x = q y ↔ x * y⁻¹ ∈ D) →
    ∀ [MeasurableSpace C] [BorelSpace C] (μ : MeasureTheory.Measure C),
    MeasureTheory.IsProbabilityMeasure μ → MeasureTheory.Measure.IsMulLeftInvariant μ →
    let ν := μ.map (fun c : C => q c.val)
    let inv := fun ρ : MeasureTheory.Measure Y =>
      MeasureTheory.IsProbabilityMeasure ρ ∧
      ∀ (u : U) (r : Y → Y), (∀ x, r (q x) = q (x * u)) → ρ.map r = ρ
    inv ν) := by
  classical
  intro U _ _ _ _ _ _ ht D C hd hc hdc Y _ _ _ _ q hq hs he _ _ μ hm hi ν inv
  obtain ⟨ρ, hr⟩ := hyInvEx (hyLocFin ht) hc hdc hq hs he
  have heq : ρ = ν := hyFlexUnique U ht D C hd hc hdc Y q hq hs he μ hm hi ρ hr
  exact heq ▸ (show inv ρ from hr)



theorem Conjectures.LanglandsBridges.V4NilpotentQuotientCuspPeriods : (by
  classical
  exact
    ∀ (U : Type) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
      [T2Space U] [SecondCountableTopology U] [Group.IsNilpotent U],
    (∀ x : U, ∃ n : ℕ, 0 < n ∧ x ^ n = 1) →
    ∀ (D C : Subgroup U), DiscreteTopology D → IsCompact (C : Set U) →
    (∀ x : U, ∃ d ∈ D, ∃ c ∈ C, x = d * c) →
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
      [MeasurableSpace Y] [BorelSpace Y] (q : U → Y),
    Continuous q → Function.Surjective q →
    (∀ x y : U, q x = q y ↔ x * y⁻¹ ∈ D) →
    ∀ [MeasurableSpace C] [BorelSpace C] (μ : MeasureTheory.Measure C),
    MeasureTheory.IsProbabilityMeasure μ → MeasureTheory.Measure.IsMulLeftInvariant μ →
    let ν := μ.map (fun c : C => q c.val)
    let inv := fun ρ : MeasureTheory.Measure Y =>
      MeasureTheory.IsProbabilityMeasure ρ ∧
      ∀ (u : U) (r : Y → Y), (∀ x, r (q x) = q (x * u)) → ρ.map r = ρ
    inv ν ∧ (∀ ρ, inv ρ → ρ = ν) ∧
    ∀ f : Y → ℂ, IsLocallyConstant f →
      (∫ y, f y ∂ν) = (∫ c : C, f (q c.val) ∂μ) ∧
      ((∫ y, f y ∂ν) = 0 ↔
        ∃ S : Finset U, S.Nonempty ∧ ∀ x : U, (∑ s ∈ S, f (q (s * x))) = 0)) := by
  classical
  intro U _ _ _ _ _ _ ht D C hd hc hDC Y _ _ _ _ q hq hs he _ _ μ hm hi ν inv
  obtain ⟨ρ,hρ⟩ := hyInvEx (hyLocFin ht) hc hDC hq hs he
  have e : ρ = ν := hyFlexUnique U ht D C hd hc hDC Y q hq hs he μ hm hi ρ hρ
  refine ⟨show inv ν by rw [← e]; exact hρ,
    hyFlexUnique U ht D C hd hc hDC Y q hq hs he μ hm hi, ?_⟩
  intro f hf
  have hmap : (∫ y, f y ∂ν) = (∫ c : C, f (q c.val) ∂μ) :=
    integral_map (hq.comp continuous_subtype_val).aemeasurable hf.continuous.aestronglyMeasurable
  refine ⟨hmap, ?_⟩
  rw [hmap]
  let g : U → ℂ := fun x => f (q x)
  have hg : IsLocallyConstant g := hf.comp_continuous hq
  have hD : ∀ d ∈ D, ∀ x, g (d*x) = g x := by
    intro d hd' x
    exact congrArg f ((he _ _).mpr (by simpa using hd'))
  apply hyPeriod hc hDC g hg.continuous hD
  apply avg D g hg hD
  intro i h hh hdh hzh
  exact hyOrbit hDC i h hdh hzh (cuspFinite hc h hh)
