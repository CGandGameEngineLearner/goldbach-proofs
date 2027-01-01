import Mathlib
import Conjectures.LanglandsBridges.BridgeV2CentralPeterssonPairing
import Conjectures.LanglandsBridges.BridgeV2SingleLevelCuspidalConstituent
open Module
set_option maxHeartbeats 9000000 in

theorem Conjectures.LanglandsBridges.V4SoWhittakerVisibleIrreducibleProjections : (by
  classical
  exact
    ∀ (G Y : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
      (Γ K : Subgroup G) (p : G → Y) (R : G → Y → Y) (μ : MeasureTheory.Measure Y)
      [MeasureTheory.IsFiniteMeasureOnCompacts μ] [MeasureTheory.Measure.IsOpenPosMeasure μ]
      (f : G → ℂ) (B : Finset G),
    let tr := fun (g : G) (h : G → ℂ) (a : G) => h (a*g)
    let cyc := fun h : G → ℂ => Submodule.span ℂ (Set.range (fun g => tr g h))
    let V := cyc f
    let fixed := fun h : G → ℂ => ∀ k ∈ K, tr k h = h
    Topology.IsQuotientMap p → (∀ a b, p a = p b ↔ a*b⁻¹ ∈ Γ) →
    (∀ a, MeasureTheory.MeasurePreserving (R a) μ μ) → (∀ a b, R a (p b) = p (b*a)) →
    IsOpen (K : Set G) → IsCompact (K : Set G) → f ≠ 0 → fixed f →
    (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) →
    (∀ h ∈ V, fixed h → ∀ a, h a ≠ 0 → ∃ γ ∈ Γ, ∃ b ∈ B, ∃ k ∈ K, a = γ*b*k) →
    ∃ (m : ℕ) (x : V) (P : Fin m → Module.End ℂ V),
      0 < m ∧ m ≤ B.card ∧ x.val = f ∧ (∑ i, P i) = 1 ∧
      (∀ i j, P i * P j = if i = j then P i else 0) ∧
      (∀ i g (u w : V), w.val = tr g u.val → (P i w).val = tr g (P i u).val) ∧
      (∀ i, let h := (P i x).val;
            h ≠ 0 ∧ fixed h ∧ cyc h ≤ V ∧
            (∀ g, tr g f = f → tr g h = h) ∧
            (∀ z : V, z ∈ LinearMap.range (P i) ↔ z.val ∈ cyc h) ∧
            (∀ z ∈ cyc h, z ≠ 0 → cyc z = cyc h) ∧
            (∀ (r : ℕ) (a : Fin r → G) (c : Fin r → ℂ),
              (∀ g, ∑ j, c j * f (g * a j) = 0) → ∀ g, ∑ j, c j * h (g * a j) = 0)) ∧
      ∀ (D : Type) [TopologicalSpace D] [CompactSpace D] [MeasurableSpace D] [BorelSpace D]
        (ν : MeasureTheory.Measure D) [MeasureTheory.IsProbabilityMeasure ν]
        (u : D → G) (ψ : D → ℂ) (d : G), Continuous u → Continuous ψ →
        let W := fun h : G → ℂ => ∫ t, ψ t * h (u t * d) ∂ν
        W f ≠ 0 → ∃ i, W ((P i x).val) ≠ 0) := by
  classical
  intro G Y _ _ _ _ _ _ _ Δ J p A μ _ _ f B tr cyc V fixed hp hd ha he hJo hJc hf0 hfJ hfΔ hB
  have hVtr : ∀ g h, h ∈ V → tr g h ∈ V := by
    intro g h hh
    induction hh using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨g', rfl⟩ := hh
      refine Submodule.subset_span ⟨g * g', ?_⟩
      funext x
      show f (x * (g * g')) = f (x * g * g')
      rw [mul_assoc]
    | zero => exact V.zero_mem
    | add a b _ _ ha hb => exact V.add_mem ha hb
    | smul c a _ ha => exact V.smul_mem c ha
  have hVΔ : ∀ h ∈ V, ∀ a ∈ Δ, ∀ x, h (a*x) = h x := by
    intro h hh a ha
    induction hh using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨g', rfl⟩ := hh
      intro x
      show f (a * x * g') = f (x * g')
      rw [mul_assoc, hfΔ a ha]
    | zero => exact fun x => rfl
    | add u v _ _ hu hv => exact fun x => congrArg₂ (· + ·) (hu x) (hv x)
    | smul c u _ hu => exact fun x => congrArg (c * ·) (hu x)
  have hsm : ∀ h ∈ V, ∃ L : Subgroup G, IsOpen (L : Set G) ∧ ∀ g ∈ L, tr g h = h := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨g', rfl⟩ := hh
      refine ⟨J.comap (MulAut.conj g'⁻¹).toMonoidHom, ?_, fun g hg => ?_⟩
      · refine hJo.preimage (f := fun g => g'⁻¹ * g * g'⁻¹⁻¹) ?_
        exact (continuous_const.mul continuous_id).mul continuous_const
      · have h1 : g'⁻¹ * g * g'⁻¹⁻¹ ∈ J := hg
        funext x
        have h2 := congrFun (hfJ _ h1) (x * g')
        have h3 : x * g' * (g'⁻¹ * g * g'⁻¹⁻¹) = x * g * g' := by group
        have h4 : f (x * g' * (g'⁻¹ * g * g'⁻¹⁻¹)) = f (x * g') := h2
        rw [h3] at h4
        exact h4
    | zero => exact ⟨⊤, isOpen_univ, fun g _ => rfl⟩
    | add u v _ _ hu hv =>
      obtain ⟨L, h1, h2⟩ := hu
      obtain ⟨L', h3, h4⟩ := hv
      refine ⟨L ⊓ L', h1.inter h3, fun g hg => ?_⟩
      show tr g u + tr g v = u + v
      rw [h2 g hg.1, h4 g hg.2]
    | smul c u _ hu =>
      obtain ⟨L, h1, h2⟩ := hu
      refine ⟨L, h1, fun g hg => ?_⟩
      show c • tr g u = c • u
      rw [h2 g hg]
  let R : G → V →ₗ[ℂ] V := fun g =>
    { toFun := fun x => ⟨tr g x.val, hVtr g _ x.2⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have Rm : ∀ g h x, R g (R h x) = R (g*h) x := by
    intro g h x
    apply Subtype.ext
    funext y
    show x.val (y * g * h) = x.val (y * (g * h))
    rw [mul_assoc]
  have R1 : ∀ x, R 1 x = x := by
    intro x
    apply Subtype.ext
    funext y
    show x.val (y * 1) = x.val y
    rw [mul_one]
  have cont (h) (hh : h ∈ V) : Continuous h := by
    obtain ⟨L,o,r⟩ := hsm h hh
    apply IsLocallyConstant.continuous
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have hm : ∀ᶠ y in nhds x, x⁻¹*y ∈ L := (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (o.mem_nhds (by change x⁻¹*x ∈ L;simp))
    filter_upwards [hm] with y hy
    have h' : h (x*(x⁻¹*y)) = h x := congrFun (r _ hy) x
    simpa using h'
  have compact (h) (hh : h ∈ V) :
      ∃ C : Set G, IsCompact C ∧ ∀ x, h x ≠ 0 → ∃ t : Δ, ∃ y ∈ C, x = t.val*y := by
    induction hh using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨g,rfl⟩ := hh
      let C := ⋃ b ∈ B, (fun k : G => b*k*g⁻¹) '' (J : Set G)
      refine ⟨C,B.finite_toSet.isCompact_biUnion (fun b _ => hJc.image (by fun_prop)),?_⟩
      intro x hx
      obtain ⟨γ,hγ,b,hb,k,hk,eq⟩ := hB f (Submodule.subset_span ⟨1,by simp [tr,funext_iff]⟩) hfJ _ hx
      refine ⟨⟨γ,hγ⟩,b*k*g⁻¹,Set.mem_iUnion₂.mpr ⟨b,hb,k,hk,rfl⟩,?_⟩
      change x = γ * (b*k*g⁻¹)
      rw [← mul_assoc,← mul_assoc,← eq,mul_inv_cancel_right]
    | zero => exact ⟨∅,isCompact_empty,fun x h => False.elim (h rfl)⟩
    | add x y _ _ hx hy =>
      obtain ⟨C,hc,fc⟩ := hx
      obtain ⟨D,hD,fd⟩ := hy
      refine ⟨C ∪ D,hc.union hD,?_⟩
      intro t ht
      by_cases h : x t = 0
      · obtain ⟨g,u,hu,eq⟩ := fd t (by simpa [h] using ht)
        exact ⟨g,u,Or.inr hu,eq⟩
      obtain ⟨g,u,hu,eq⟩ := fc t h
      exact ⟨g,u,Or.inl hu,eq⟩
    | smul c x _ hx =>
      obtain ⟨C,hc,fc⟩ := hx
      exact ⟨C,hc,fun t ht => fc t (fun h => ht (by simp [h]))⟩
  obtain ⟨P,hpos,herm,pin,_⟩ :=
    Conjectures.LanglandsBridges.BridgeV2CentralPeterssonPairing G Y Δ p μ A 1 1 V hp hd ha he
      continuous_const (by simp) (fun h hh => ⟨cont h hh,by simpa using
        (show ∀ t : Δ, ∀ x, h (t.val*x) = h x from fun t => hVΔ h hh _ t.property), compact h hh⟩)
  have hPinv (g) (x y u z : V) (ex : u.val = tr g x.val) (ey : z.val = tr g y.val) :
      P u z = P x y := by simpa using pin g x y u z ex ey
  have RP : ∀ g x y, P (R g x) (R g y) = P x y := fun g x y => hPinv g x y _ _ rfl rfl
  let UJ : Submodule ℂ V := ⨅ j : J, LinearMap.ker (R j.val - LinearMap.id)
  have hUJ : ∀ v, v ∈ UJ ↔ ∀ j ∈ J, R j v = v := by
    intro v
    rw [Submodule.mem_iInf]
    constructor
    · exact fun h j hj => sub_eq_zero.1 (LinearMap.mem_ker.1 (h ⟨j, hj⟩))
    · exact fun h j => LinearMap.mem_ker.2 (sub_eq_zero.2 (h j.1 j.2))
  have hUval : ∀ v ∈ UJ, ∀ j ∈ J, ∀ x, v.val (x * j) = v.val x := fun v hv j hj x =>
    congrFun (congrArg Subtype.val ((hUJ v).1 hv j hj)) x
  have hUB : ∀ v ∈ UJ, ∀ x, v.val x ≠ 0 → ∃ b ∈ B, v.val x = v.val b := by
    intro v hv x hx
    obtain ⟨a, ha, b, hb, j, hj, rfl⟩ := hB v.val v.2
      (fun j hj => congrArg Subtype.val ((hUJ v).1 hv j hj)) x hx
    exact ⟨b, hb, by rw [hUval v hv j hj, hVΔ _ v.2 a ha]⟩
  let i : UJ →ₗ[ℂ] (B → ℂ) :=
    { toFun := fun v b => v.val.val b.val
      map_add' := fun u v => rfl
      map_smul' := fun c v => rfl }
  have ii : Function.Injective i := by
    intro v v' hv
    apply sub_eq_zero.1
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_contra hx
    obtain ⟨b, hb, h⟩ := hUB (v - v').val (v - v').2 x hx
    exact hx (h.trans (sub_eq_zero.2 (congrFun hv ⟨b, hb⟩)))
  have hUf : FiniteDimensional ℂ UJ := Module.Finite.of_injective i ii
  have bound : finrank ℂ UJ ≤ B.card := by simpa using LinearMap.finrank_le_finrank_of_injective ii
  have horb : ∀ z : V, {o : V | ∃ l ∈ J, o = R l z}.Finite := by
    intro z
    obtain ⟨L', hLo', hLz⟩ := hsm z z.2
    have h1 := (sl_fin J L' hJc hLo' z.val hLz).preimage
      (f := (Subtype.val : V → (G → ℂ))) Subtype.val_injective.injOn
    refine h1.subset ?_
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨l, hl, rfl⟩
  have hfV : f ∈ V := Submodule.subset_span ⟨1, by funext x; show f (x * 1) = f x; rw [mul_one]⟩
  let F : V := ⟨f, hfV⟩
  have hFU : F ∈ UJ := (hUJ F).2 fun j hj => Subtype.ext (hfJ j hj)
  have hF : ∀ v, v ∈ Submodule.span ℂ (Set.range fun g => R g F) := by
    intro v
    have h1 : (Submodule.span ℂ (Set.range fun g => R g F)).map V.subtype = V := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    have h2 : v.val ∈ (Submodule.span ℂ (Set.range fun g => R g F)).map V.subtype := by
      rw [h1]
      exact v.2
    obtain ⟨u, hu, h3⟩ := h2
    rwa [← Subtype.ext h3]
  have hF0 : F ≠ 0 := fun h => hf0 (congrArg Subtype.val h)
  have hmap : ∀ v : V, Submodule.span ℂ (Set.range fun g => tr g v.val) =
      (Submodule.span ℂ (Set.range fun g => R g v)).map V.subtype := by
    intro v
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  let st := fun W : Submodule ℂ V => ∀ g, ∀ v ∈ W, R g v ∈ W
  let per := fun W : Submodule ℂ V => ⨅ z : W, LinearMap.ker (P z.val)
  let rk := fun W : Submodule ℂ V => finrank ℂ (W ⊓ UJ : Submodule ℂ V)
  let simpW := fun W : Submodule ℂ V => st W ∧ W ≠ ⊥ ∧
    ∀ L : Submodule ℂ V, st L → L ≠ ⊥ → L ≤ W → L = W
  have pe W v : v ∈ per W ↔ ∀ z ∈ W, P z v = 0 := by simp [per,Submodule.mem_iInf]
  have zero (v : V) (h : P v v = 0) : v = 0 := by
    by_contra ne
    have := hpos v ne
    rw [h] at this
    exact lt_irrefl _ this
  have ps W (hw : st W) : st (per W) := by
    intro g x hx
    apply (pe _ _).mpr
    intro z hz
    have he : z = R g (R g⁻¹ z) := by rw [Rm,mul_inv_cancel,R1]
    rw [he,RP]
    exact (pe _ _).mp hx _ (hw _ _ hz)
  have fd (W : Submodule ℂ V) : FiniteDimensional ℂ (W ⊓ UJ : Submodule ℂ V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have gw W (hw : st W) : ∃ w ∈ W ⊓ UJ, F-w ∈ per W ∧
      Submodule.span ℂ (Set.range fun g => R g w) = W := by
    haveI := fd W
    obtain ⟨w,hwU,h⟩ := sl_proj P hpos (W ⊓ UJ) F
    have hz := sl_avg R Rm R1 P RP J UJ hUJ horb W hw _ (UJ.sub_mem hFU hwU.2) h
    exact ⟨w,hwU,(pe _ _).mpr hz,(sl_gen R Rm R1 P zero RP F hF W hw w hwU.1 hz).1⟩
  have strict L W (hl : st L) (hw : st W) (lt : L < W) : rk L < rk W := by
    haveI := fd W
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (inf_le_inf_right UJ lt.le) ?_
    intro le
    obtain ⟨w,h,_,e⟩ := gw W hw
    apply lt.not_ge
    rw [← e]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact hl _ _ (le h).1
  have compl W (hw : st W) : IsCompl W (per W) := by
    refine ⟨Submodule.disjoint_def.mpr (fun x hx hp => zero x ((pe W x).mp hp x hx)),?_⟩
    rw [codisjoint_iff]
    apply top_unique
    obtain ⟨w,hw',hz,_⟩ := gw W hw
    have h : Submodule.span ℂ (Set.range fun g => R g F) ≤ W ⊔ per W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g,rfl⟩
      exact Submodule.mem_sup.mpr ⟨_,hw g _ hw'.1,_,ps W hw g _ hz,by rw [map_sub,add_sub_cancel]⟩
    exact fun v _ => h (hF v)
  have parts (t : ℕ) : ∀ W, st W → rk W = t →
      ∃ s : Finset (Submodule ℂ V), s.card ≤ t ∧ (∀ L ∈ s, simpW L ∧ L ≤ W) ∧
        (∀ L ∈ s, ∀ A ∈ s, L ≠ A → A ≤ per L) ∧
        ∀ D : Submodule ℂ V, (∀ L ∈ s, L ≤ D) → W ≤ D := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro W hw rt
      by_cases bot : W = ⊥
      · exact ⟨∅,by simp [bot]⟩
      have ex : ∃ n : ℕ, ∃ L, st L ∧ L ≠ ⊥ ∧ L ≤ W ∧ rk L = n := ⟨_,W,hw,bot,le_rfl,rfl⟩
      obtain ⟨L,hl,ln,lw,le⟩ := Nat.find_spec ex
      have ls : simpW L := by
        refine ⟨hl,ln,?_⟩
        intro A ha an al
        by_contra ne
        have low := Nat.find_min' ex ⟨A,ha,an,al.trans lw,rfl⟩
        exact (strict A L ha hl (lt_of_le_of_ne al ne)).not_ge (le.trans_le low)
      let D := W ⊓ per L
      have ds : st D := fun g x hx => ⟨hw g x hx.1,ps L hl g x hx.2⟩
      have dl : D < W := by
        refine lt_of_le_not_ge inf_le_left ?_
        intro h
        obtain ⟨x,hx,xn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ln
        exact xn (zero _ ((pe L _).mp (h (lw hx)).2 _ hx))
      obtain ⟨s,sz,sm,sp,su⟩ := ih _ ((strict D W ds hw dl).trans_eq rt) D ds rfl
      refine ⟨insert L s,?_,?_,?_,?_⟩
      · have := (strict D W ds hw dl).trans_eq rt
        exact (Finset.card_insert_le L s).trans (by omega)
      · intro A ha
        rcases Finset.mem_insert.mp ha with rfl|h
        · exact ⟨ls,lw⟩
        exact ⟨(sm _ h).1,(sm _ h).2.trans dl.le⟩
      · intro X hx Y hy ne
        rcases Finset.mem_insert.mp hx with rfl|h
        · exact (sm _ ((Finset.mem_insert.mp hy).resolve_left ne.symm)).2.trans inf_le_right
        rcases Finset.mem_insert.mp hy with rfl|h'
        · intro y hy
          apply (pe _ _).mpr
          intro z hz
          rw [herm,(pe _ _).mp ((sm _ h).2 hz).2 _ hy,star_zero]
        exact sp _ h _ h' ne
      intro Q h x hx
      have lq := h L (Finset.mem_insert_self _ _)
      have dq := su Q (fun A ha => h A (Finset.mem_insert_of_mem ha))
      have hm := Submodule.projection_apply_mem (compl L hl) x
      have hp := Submodule.sub_projection_mem (compl L hl) x
      have hq := dq (show x - L.projection (per L) (compl L hl) x ∈ D from ⟨W.sub_mem hx (lw hm),hp⟩)
      simpa using Q.sub_mem hq (Q.neg_mem (lq hm))
  obtain ⟨s,sz,sm,sp,su⟩ := parts _ ⊤ (fun _ _ _ => Submodule.mem_top) rfl
  let m := s.card
  have ml : m ≤ B.card := sz.trans (by unfold rk;rw [top_inf_eq];exact bound)
  have mp : 0 < m := by
    by_contra! h
    have se : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have ht := su ⊥ (by simp [se])
    exact hF0 (ht (show F ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top))
  let E : Fin m ≃ ↥s := s.equivFin.symm
  let U := fun i => (E i).val
  have smp i : simpW (U i) := (sm _ (E i).property).1
  let Q := fun i => (U i).projection (per (U i)) (compl _ (smp i).1)
  have qm i v : Q i v ∈ U i := Submodule.projection_apply_mem _ _
  have qp i v : v - Q i v ∈ per (U i) := Submodule.sub_projection_mem _ _
  have ql i v (h : v ∈ U i) : Q i v = v := Submodule.projection_apply_left _ ⟨v,h⟩
  have qr i v (h : v ∈ per (U i)) : Q i v = 0 := Submodule.projection_apply_right _ ⟨v,h⟩
  have qz i j (ne : i ≠ j) v (h : v ∈ U j) : Q i v = 0 :=
    qr _ _ (sp _ (E i).property _ (E j).property (fun e => ne (E.injective (Subtype.ext e))) h)
  have qc i g v : Q i (R g v) = R g (Q i v) := by
    have h := qr i _ (ps _ (smp i).1 g _ (qp i v))
    rw [map_sub,map_sub,ql i _ ((smp i).1 _ _ (qm i v))] at h
    exact sub_eq_zero.mp h
  have qt : ∑ i, Q i = 1 := by
    have h : ⊤ ≤ LinearMap.ker (∑ i, Q i - (1 : Module.End ℂ V)) := by
      apply su
      intro L hl
      obtain ⟨i,e⟩ := E.surjective ⟨L,hl⟩
      have eq : U i = L := congrArg Subtype.val e
      subst L
      intro v hv
      rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,LinearMap.sum_apply,
        Finset.sum_eq_single i,ql i _ hv,sub_self]
      · exact fun j _ h => qz j i h _ hv
      simp
    exact LinearMap.ext fun v => sub_eq_zero.mp (show (∑ i, Q i) v - v = 0 from
      h (show v ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top))
  have cycU i : Submodule.span ℂ (Set.range fun g => R g (Q i F)) = U i :=
    (sl_gen R Rm R1 P zero RP F hF _ (smp i).1 _ (qm i F) ((pe _ _).mp (qp i F))).1
  refine ⟨m,F,Q,mp,ml,rfl,qt,?_,?_,?_,?_⟩
  · intro i j
    split
    · rename_i e;subst j
      exact LinearMap.ext fun x => ql _ _ (qm i x)
    rename_i ne
    exact LinearMap.ext fun x => qz _ _ ne _ (qm j x)
  · intro i g u w hw
    have e : w = R g u := Subtype.ext hw
    rw [e,qc];rfl
  · intro i h
    have nz : h ≠ 0 := by
      intro e
      have n : Q i F = 0 := Subtype.ext e
      apply (smp i).2.1
      rw [eq_bot_iff,← cycU,n]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g,rfl⟩
      exact map_zero (R g)
    have respect (g) (he : tr g f = f) : tr g h = h := by
      have hh : R g F = F := Subtype.ext he
      exact congrArg Subtype.val (show R g (Q i F) = Q i F by rw [← qc,hh])
    have ch : cyc h = (U i).map V.subtype := by rw [← cycU];exact hmap _
    refine ⟨nz,fun j hj => respect j (hfJ j hj),?_,respect,?_,?_,?_⟩
    · rw [ch]
      rintro _ ⟨x,hx,rfl⟩;exact x.property
    · intro z
      rw [ch]
      constructor
      · rintro ⟨v,rfl⟩;exact ⟨_,qm _ _,rfl⟩
      rintro ⟨v,hv,e⟩
      exact ⟨v,(ql i v hv).trans (Subtype.ext e)⟩
    · rw [ch]
      rintro _ ⟨v,hv,rfl⟩ ne
      let A := Submodule.span ℂ (Set.range fun g => R g v)
      have ast : st A := by
        intro g x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨r,rfl⟩ := hy
          exact Submodule.subset_span ⟨g*r,(Rm _ _ _).symm⟩
        | zero => rw [map_zero];exact A.zero_mem
        | add x y _ _ hx hy => rw [map_add];exact A.add_mem hx hy
        | smul c x _ hx => rw [map_smul];exact A.smul_mem c hx
      have an : A ≠ ⊥ := by
        have hm : v ∈ A := Submodule.subset_span ⟨1,R1 _⟩
        intro e
        rw [e,Submodule.mem_bot] at hm
        exact ne (by rw [hm,map_zero])
      have au : A ≤ U i := by
        apply Submodule.span_le.mpr
        rintro _ ⟨g,rfl⟩
        exact (smp i).1 g _ hv
      have e := (smp i).2.2 A ast an au
      rw [← e];exact hmap v
    intro r a c hsum g
    have e : ∑ j, c j • R (a j) F = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      funext x
      rw [Finset.sum_apply]
      exact hsum x
    have q := congrArg (Q i) e
    simp only [map_sum,map_smul,qc,map_zero] at q
    have hq := congrArg Subtype.val q
    rw [Submodule.coe_sum] at hq
    have hg := congrFun hq g
    rw [Finset.sum_apply] at hg
    exact hg
  intro D _ _ _ _ ν _ u ψ d cu cp W hn
  have fe : f = ∑ i, (Q i F).val := by
    have eq : (∑ i, Q i F) = F := by rw [← LinearMap.sum_apply,qt];rfl
    rw [← Submodule.coe_sum,eq]
  by_contra! no
  apply hn
  unfold W
  rw [fe]
  simp only [Finset.sum_apply,Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ => no i
  intro i _
  exact (cp.mul ((cont _ (Q i F).property).comp (cu.mul continuous_const))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
