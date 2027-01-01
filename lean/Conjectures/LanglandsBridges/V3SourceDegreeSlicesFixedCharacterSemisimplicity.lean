import Mathlib
-- Adapted from BridgeV2CentralPeterssonPairing (F01).
namespace SlicePair


theorem pp_unit (c α β : ℂ) (hc : ‖c‖ = 1) : star (c * α) * (c * β) = star α * β := by
  have h1 : star c * c = 1 := by
    have h2 : star c * c = ((Complex.normSq c : ℝ) : ℂ) := Complex.normSq_eq_conj_mul_self.symm
    rw [h2, Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [star_mul']
  linear_combination (star α * β) * h1

theorem pp_scale (B α β c : ℂ) (hB : B ≠ 0) (hc : c ≠ 0) :
    star (α / c) * (β / c) = ((‖B‖ ^ 2 : ℝ) : ℂ) * (star (α / (c * B)) * (β / (c * B))) := by
  have h2 : star B * B = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.normSq_eq_conj_mul_self.symm
  have e : ∀ z : ℂ, z / c = B * (z / (c * B)) := fun z => by field_simp
  rw [e α, e β, star_mul', ← h2]
  ring

theorem pair : (by
  classical
  exact
    ∀ (G Y : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
      (Δ : Subgroup G) (p : G → Y) (μ : MeasureTheory.Measure Y)
      [MeasureTheory.IsFiniteMeasureOnCompacts μ] [MeasureTheory.Measure.IsOpenPosMeasure μ]
      (R : G → Y → Y) (b : G →* ℂˣ) (χ : Δ →* ℂˣ)
      (V : Submodule ℂ (G → ℂ)),
    Topology.IsQuotientMap p →
    (∀ x y, p x = p y ↔ x*y⁻¹ ∈ Δ) →
    (∀ g, MeasureTheory.MeasurePreserving (R g) μ μ) →
    (∀ g x, R g (p x) = p (x*g)) →
    Continuous b →
    (∀ t : Δ, ‖(χ t : ℂ)‖ = ‖(b t.val : ℂ)‖) →
    (∀ f ∈ V, Continuous f ∧ (∀ t : Δ, ∀ x, f (t.val*x) = (χ t : ℂ) * f x) ∧
      ∃ C : Set G, IsCompact C ∧ ∀ x, f x ≠ 0 → ∃ t : Δ, ∃ y ∈ C, x = t.val*y) →
    ∃ P : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V,
      (∀ x : V, x ≠ 0 → 0 < (P x x).re) ∧
      (∀ x y, P x y = star (P y x)) ∧
      (∀ g (x y u z : V), u.val = (fun h => x.val (h*g)) →
        z.val = (fun h => y.val (h*g)) →
        P u z = ((‖(b g : ℂ)‖ ^ 2 : ℝ) : ℂ) * P x y) ∧
      ∀ x y : V, ∃ F : Y → ℂ, Continuous F ∧ HasCompactSupport F ∧
        (∀ g, F (p g) = star (x.val g / (b g : ℂ)) * (y.val g / (b g : ℂ))) ∧
        MeasureTheory.Integrable F μ ∧ P x y = ∫ t, F t ∂μ) := by
  classical
  intro G Y _ _ _ _ _ _ _ Δ p μ _ _ R b χ V hp hpΔ hR hRp hb hχ hV
  have hb0 : ∀ g, (b g : ℂ) ≠ 0 := fun g => (b g).ne_zero
  have hbc : Continuous fun g => (b g : ℂ) := Units.continuous_val.comp hb
  let sec : Y → G := fun t => (hp.surjective t).choose
  have hsec : ∀ t, p (sec t) = t := fun t => (hp.surjective t).choose_spec
  let F : (G → ℂ) → (G → ℂ) → Y → ℂ := fun x y t =>
    star (x (sec t) / (b (sec t) : ℂ)) * (y (sec t) / (b (sec t) : ℂ))
  have hF : ∀ x ∈ V, ∀ y ∈ V, ∀ g, F x y (p g) = star (x g / (b g : ℂ)) * (y g / (b g : ℂ)) := by
    intro x hx y hy g
    have h1 := (hpΔ _ _).1 (hsec (p g))
    have h2 : sec (p g) = (sec (p g) * g⁻¹) * g := by group
    have h3 : ∀ z ∈ V, z (sec (p g)) / (b (sec (p g)) : ℂ) =
        ((χ ⟨_, h1⟩ : ℂ) / (b (sec (p g) * g⁻¹) : ℂ)) * (z g / (b g : ℂ)) := by
      intro z hz
      have h4 := (hV z hz).2.1 ⟨_, h1⟩ g
      rw [← h2] at h4
      have h5 : (b (sec (p g)) : ℂ) = (b (sec (p g) * g⁻¹) : ℂ) * (b g : ℂ) := by
        rw [← Units.val_mul, ← map_mul, ← h2]
      rw [h4, h5]
      exact mul_div_mul_comm _ _ _ _
    show star (x (sec (p g)) / _) * (y (sec (p g)) / _) = _
    rw [h3 x hx, h3 y hy]
    refine pp_unit _ _ _ ?_
    rw [norm_div, hχ ⟨_, h1⟩]
    exact div_self (norm_ne_zero_iff.2 (hb0 _))
  have hFc : ∀ x ∈ V, ∀ y ∈ V, Continuous (F x y) := by
    intro x hx y hy
    rw [hp.continuous_iff]
    have : F x y ∘ p = fun g => star (x g / (b g : ℂ)) * (y g / (b g : ℂ)) :=
      funext (hF x hx y hy)
    rw [this]
    exact (((hV x hx).1.div hbc hb0).star).mul ((hV y hy).1.div hbc hb0)
  have hFs : ∀ x ∈ V, ∀ y ∈ V, HasCompactSupport (F x y) := by
    intro x hx y hy
    obtain ⟨C, hC, hC1⟩ := (hV y hy).2.2
    refine HasCompactSupport.intro (hC.image hp.continuous) fun t ht => ?_
    obtain ⟨g, rfl⟩ := hp.surjective t
    rw [hF x hx y hy]
    by_cases h : y g = 0
    · rw [h, zero_div, mul_zero]
    · obtain ⟨d, c, hc, rfl⟩ := hC1 g h
      refine absurd ⟨c, hc, ?_⟩ ht
      rw [hpΔ]
      have h6 : c * (d.val * c)⁻¹ = d.val⁻¹ := by group
      rw [h6]
      exact Δ.inv_mem d.2
  have hFi : ∀ x ∈ V, ∀ y ∈ V, MeasureTheory.Integrable (F x y) μ := fun x hx y hy =>
    (hFc x hx y hy).integrable_of_hasCompactSupport (hFs x hx y hy)
  let P : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V :=
    { toFun := fun x =>
        { toFun := fun y => ∫ t, F x.val y.val t ∂μ
          map_add' := fun y z => by
            rw [← MeasureTheory.integral_add (hFi _ x.2 _ y.2) (hFi _ x.2 _ z.2)]
            congr 1
            funext t
            show star _ * ((y.val _ + z.val _) / _) = star _ * _ + star _ * _
            rw [add_div, mul_add]
          map_smul' := fun c y => by
            show _ = c • ∫ t, F x.val y.val t ∂μ
            rw [← MeasureTheory.integral_smul]
            congr 1
            funext t
            show star _ * ((c * y.val _) / _) = c * (star _ * _)
            rw [mul_div_assoc, mul_left_comm] }
      map_add' := fun x z => by
        ext y
        show ∫ t, F (x+z).val y.val t ∂μ = ∫ t, F x.val y.val t ∂μ + ∫ t, F z.val y.val t ∂μ
        rw [← MeasureTheory.integral_add (hFi _ x.2 _ y.2) (hFi _ z.2 _ y.2)]
        congr 1
        funext t
        show star ((x.val _ + z.val _) / _) * _ = star _ * _ + star _ * _
        rw [add_div, star_add, add_mul]
      map_smul' := fun c x => by
        ext y
        show ∫ t, F (c • x).val y.val t ∂μ = (star c) • ∫ t, F x.val y.val t ∂μ
        rw [← MeasureTheory.integral_smul]
        congr 1
        funext t
        show star ((c * x.val _) / _) * _ = star c * (star _ * _)
        rw [mul_div_assoc, star_mul', mul_assoc] }
  have hP : ∀ x y : V, P x y = ∫ t, F x.val y.val t ∂μ := fun x y => rfl
  refine ⟨P, ?_, ?_, ?_, fun x y => ⟨F x.val y.val, hFc _ x.2 _ y.2, hFs _ x.2 _ y.2,
    hF _ x.2 _ y.2, hFi _ x.2 _ y.2, rfl⟩⟩
  · intro x hx
    have h1 : ∃ g, x.val g ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (Subtype.ext (funext h))
    obtain ⟨g, hg⟩ := h1
    have h2 : (P x x).re = ∫ t, (F x.val x.val t).re ∂μ :=
      (Complex.reCLM.integral_comp_comm (hFi _ x.2 _ x.2)).symm
    have h3 : ∀ t, (F x.val x.val t).re = Complex.normSq (x.val (sec t) / (b (sec t) : ℂ)) := by
      intro t
      show (star _ * _ : ℂ).re = _
      have := Complex.normSq_eq_conj_mul_self (z := x.val (sec t) / (b (sec t) : ℂ))
      exact (congrArg Complex.re this).symm
    rw [h2]
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p g)
      (Complex.continuous_re.comp (hFc _ x.2 _ x.2))
      ((hFs _ x.2 _ x.2).comp_left Complex.zero_re) (fun t => ?_) ?_
    · show 0 ≤ (F x.val x.val t).re
      rw [h3]
      exact Complex.normSq_nonneg _
    · have h4 := hF _ x.2 _ x.2 g
      have h5 := Complex.normSq_eq_conj_mul_self (z := x.val g / (b g : ℂ))
      have h6 : (F x.val x.val (p g)).re = Complex.normSq (x.val g / (b g : ℂ)) := by
        rw [h4]
        exact (congrArg Complex.re h5).symm
      rw [h6]
      exact fun h => div_ne_zero hg (hb0 g) (Complex.normSq_eq_zero.1 h)
  · intro x y
    rw [hP, hP]
    refine Eq.trans ?_ (integral_conj (f := F y.val x.val) (μ := μ))
    congr 1
    funext t
    show star _ * _ = star (star _ * _)
    rw [star_mul', star_star, mul_comm]
  · intro g x y u z hu hz
    rw [hP, hP, ← MeasureTheory.integral_const_mul]
    have h1 : ∀ t, F u.val z.val t =
        ((‖(b g : ℂ)‖ ^ 2 : ℝ) : ℂ) * F x.val y.val (R g t) := by
      intro t
      obtain ⟨h, rfl⟩ := hp.surjective t
      rw [hRp, hF _ u.2 _ z.2, hF _ x.2 _ y.2, hu, hz, map_mul, Units.val_mul]
      exact pp_scale _ _ _ _ (hb0 g) (hb0 h)
    simp only [h1]
    have h2 : Continuous fun t => ((‖(b g : ℂ)‖ ^ 2 : ℝ) : ℂ) * F x.val y.val t :=
      continuous_const.mul (hFc _ x.2 _ y.2)
    have h3 := MeasureTheory.integral_map (μ := μ) (hR g).measurable.aemeasurable
      (f := fun t => ((‖(b g : ℂ)‖ ^ 2 : ℝ) : ℂ) * F x.val y.val t) h2.aestronglyMeasurable
    rw [(hR g).map_eq] at h3
    exact h3.symm

end SlicePair


namespace SliceAux
variable {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
private def sh (a : M) (u : M → ℂ) := fun m => u (m*a)
private def st (U : Submodule ℂ (M → ℂ)) := ∀ a u, u ∈ U → sh a u ∈ U
private def fx (J : Subgroup M) (u : M → ℂ) := ∀ a ∈ J, sh a u = u
private def fixed (J : Subgroup M) (U : Submodule ℂ (M → ℂ)) : Submodule ℂ (M → ℂ) := by
  refine ⟨⟨⟨{u | u ∈ U ∧ fx J u},?add⟩,⟨U.zero_mem,fun _ _ => rfl⟩⟩,?smul⟩
  case smul =>
    rintro c f ⟨hf,h⟩
    refine ⟨U.smul_mem c hf,fun a ha => ?_⟩
    change c • sh a f = _
    rw [h a ha]
  ·
    rintro f g ⟨hf,h⟩ ⟨hg,k⟩
    refine ⟨U.add_mem hf hg,fun a ha => ?_⟩
    change sh a f + sh a g = _
    rw [h a ha,k a ha]

private theorem logExtend {G B : Type} [AddGroup G] [AddCommGroup B]
    (d : G →+ B) (r : G →+ ℝ) (ker : d.ker ≤ r.ker) :
    ∃ l : B →+ ℝ, ∀ g, l (d g) = r g := by
  classical
  let graph := (d.prod r).range
  let good := fun H : AddSubgroup (B × ℝ) => ∀ t : ℝ, ((0 : B),t) ∈ H → t = 0
  let S := {H : AddSubgroup (B × ℝ) | graph ≤ H ∧ good H}
  have init : graph ∈ S := by
    refine ⟨le_rfl,?_⟩
    rintro t ⟨g,e⟩
    have hd : d g = 0 := congrArg Prod.fst e
    exact (show r g = t from congrArg Prod.snd e).symm.trans (ker hd)
  obtain ⟨H,_,hH⟩ := zorn_le_nonempty₀ S (by
    intro c hc chain i hi
    have ne : c.Nonempty := ⟨i,hi⟩
    let K : AddSubgroup (B × ℝ) := by
      refine ⟨⟨⟨{x | ∃ H ∈ c, x ∈ H},?_⟩,?_⟩,?_⟩
      ·
        rintro x y ⟨L,hL,h⟩ ⟨N,hN,k⟩
        rcases chain.total hL hN with e|e
        · exact ⟨N,hN,N.add_mem (e h) k⟩
        · exact ⟨L,hL,L.add_mem h (e k)⟩
      · obtain ⟨L,hL⟩ := ne; exact ⟨L,hL,L.zero_mem⟩
      · rintro x ⟨L,hL,h⟩; exact ⟨L,hL,L.neg_mem h⟩
    refine ⟨K,⟨?_,?_⟩,fun L hL x hx => ⟨L,hL,hx⟩⟩
    · obtain ⟨L,hL⟩ := ne; exact fun x hx => ⟨L,hL,(hc hL).1 hx⟩
    · rintro t ⟨L,hL,h⟩; exact (hc hL).2 t h) graph init
  have unique {a : B} {x y : ℝ} (hx : (a,x) ∈ H) (hy : (a,y) ∈ H) : x = y := by
    exact sub_eq_zero.mp (hH.prop.2 _ (by simpa using H.sub_mem hx hy))
  have total (a : B) : ∃ t : ℝ, (a,t) ∈ H := by
    have ex : ∃ t : ℝ, ∀ (n : ℤ) (x : ℝ), (n • a,x) ∈ H → x = n • t := by
      by_cases h : ∃ (m : ℤ) (y : ℝ), m ≠ 0 ∧ (m • a,y) ∈ H
      · obtain ⟨m,y,hm,hy⟩ := h
        refine ⟨y / m, fun n x hx => ?_⟩
        have e : m • x = n • y := unique (a := m • n • a) (by simpa using H.zsmul_mem hx m) (by simpa [smul_comm n m a] using H.zsmul_mem hy n)
        simp only [zsmul_eq_mul] at e ⊢
        rw [← mul_div_assoc,eq_div_iff (by exact_mod_cast hm : (m : ℝ) ≠ 0),mul_comm]; exact e
      · refine ⟨0,fun n x hx => ?_⟩
        have hn : n = 0 := by by_contra hn; exact h ⟨n,x,hn,hx⟩
        subst n; simpa using hH.prop.2 x (by simpa using hx)
    obtain ⟨t,ht⟩ := ex
    let K : AddSubgroup (B × ℝ) := by
      refine ⟨⟨⟨{p | ∃ n : ℤ, p - n • (a,t) ∈ H},?_⟩,⟨0,by simp⟩⟩,?_⟩
      ·
        rintro p q ⟨n,h⟩ ⟨m,k⟩
        exact ⟨n+m,by rw [add_smul,add_sub_add_comm]; exact H.add_mem h k⟩
      · rintro p ⟨n,h⟩; exact ⟨-n,by rw [neg_smul,neg_sub_neg]; simpa using H.neg_mem h⟩
    have le : H ≤ K := fun p h => ⟨0,by simpa using h⟩
    have g : good K := by
      rintro x ⟨n,h⟩
      have e := ht (-n) (x - n • t) (by simpa using h)
      rw [neg_smul] at e
      linarith
    exact ⟨t,hH.le_of_ge (show K ∈ S from ⟨hH.prop.1.trans le,g⟩) le (show (a,t) ∈ K from ⟨1,by simp⟩)⟩
  choose l hl using total
  exact ⟨{ toFun := l
           map_zero' := hH.prop.2 _ (hl 0)
           map_add' := fun a b => unique (hl _) (H.add_mem (hl a) (hl b)) },
    fun g => unique (hl _) (hH.prop.1 ⟨g,rfl⟩)⟩

private theorem dualSolve {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (P : E →ₛₗ[starRingEnd ℂ] Module.Dual ℂ E) (hn : ∀ x, P x x = 0 → x = 0)
    (l : Module.Dual ℂ E) : ∃ x, P x = l := by
  have hin : Function.Injective P := by
    apply (injective_iff_map_eq_zero P).mpr
    intro x h
    exact hn x (by rw [h]; rfl)
  have eq : Module.finrank ℂ E = Module.finrank ℂ (Module.Dual ℂ E) := by
    change _ = Module.finrank ℂ (E →ₗ[ℂ] ℂ)
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one]
  -- The map is conjugate-linear, but is linear over the real field.
  letI : Module ℝ E := Module.compHom E (algebraMap ℝ ℂ)
  haveI : IsScalarTower ℝ ℂ E := ⟨fun a b x => by change ((a : ℂ)*b) • x = (a : ℂ) • b • x; rw [mul_smul]⟩
  let Q : E →ₗ[ℝ] Module.Dual ℂ E := {
    toFun := P
    map_add' := map_add P
    map_smul' := by
      intro a x
      change P ((a : ℂ) • x) = a • P x
      rw [map_smulₛₗ]
      ext y
      simp }
  have eqR : Module.finrank ℝ E = Module.finrank ℝ (Module.Dual ℂ E) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, ← Module.finrank_mul_finrank ℝ ℂ (Module.Dual ℂ E),eq]
  haveI : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  haveI : FiniteDimensional ℝ (Module.Dual ℂ E) := Module.Finite.trans ℂ (Module.Dual ℂ E)
  have inj : Function.Injective Q := hin
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqR |>.mp inj) l

private theorem socle (V : Submodule ℂ (M → ℂ)) (hV : st V)
    (split : ∀ U ≤ V, st U → ∃ W ≤ V, st W ∧ (∀ u ∈ U, u ∈ W → u = 0) ∧ V ≤ U ⊔ W) :
    V = Submodule.span ℂ {u | ∃ T : Submodule ℂ (M → ℂ), T ≤ V ∧
      (T ≠ ⊥ ∧ st T ∧ ∀ U ≤ T, st U → U = ⊥ ∨ U = T) ∧ u ∈ T} := by
  classical
  let S := {u | ∃ T : Submodule ℂ (M → ℂ), T ≤ V ∧
      (T ≠ ⊥ ∧ st T ∧ ∀ U ≤ T, st U → U = ⊥ ∨ U = T) ∧ u ∈ T}
  let B := Submodule.span ℂ S
  have hB : B ≤ V := Submodule.span_le.mpr (by rintro u ⟨T,hT,_,hu⟩; exact hT hu)
  have sb : st B := by
    intro a u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨T,hT,ht,hu⟩ := hu
      exact Submodule.subset_span (show sh a u ∈ S from ⟨T,hT,ht,ht.2.1 a u hu⟩)
    | zero => exact B.zero_mem
    | add _ _ _ _ h k => exact B.add_mem h k
    | smul c _ _ h => exact B.smul_mem c h
  obtain ⟨W,hW,sw,dis,tot⟩ := split B hB sb
  refine le_antisymm (show V ≤ B from ?_) hB
  suffices W = ⊥ by simpa [this] using tot
  by_contra hn
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let D := {U : Submodule ℂ (M → ℂ) | U ≤ W ∧ st U ∧ v ∉ U}
  obtain ⟨U,_,hU⟩ := zorn_le_nonempty₀ D (by
    intro c hc chain j hj
    have ne : c.Nonempty := ⟨j,hj⟩
    haveI : Nonempty c := ne.to_subtype
    have dir : Directed (· ≤ ·) (fun i : c => i.val) := by
      intro i j
      rcases chain.total i.property j.property with h|h
      · exact ⟨j,h,le_rfl⟩
      · exact ⟨i,le_rfl,h⟩
    refine ⟨⨆ i : c, i.val,⟨iSup_le (fun i => (hc i.property).1),?_,?_⟩,fun i hi => le_iSup (fun j : c => j.val) ⟨i,hi⟩⟩
    · intro a u hu
      obtain ⟨i,hi⟩ := (Submodule.mem_iSup_of_directed _ dir).mp hu
      exact (Submodule.mem_iSup_of_directed _ dir).mpr ⟨i,(hc i.property).2.1 a u hi⟩
    · intro hm
      obtain ⟨i,hi⟩ := (Submodule.mem_iSup_of_directed _ dir).mp hm
      exact (hc i.property).2.2 hi) ⊥ (by exact ⟨bot_le,by intro a u hu; change u = 0 at hu; rw [hu]; exact Submodule.zero_mem _,by simpa using nv⟩)
  obtain ⟨L,hL,sl,dl,tl⟩ := split U (hU.prop.1.trans hW) hU.prop.2.1
  let T := W ⊓ L
  have stT : st T := fun a u h => ⟨sw a u h.1, sl a u h.2⟩
  obtain ⟨u,hu,t,ht,e⟩ := Submodule.mem_sup.mp (tl (hW hv))
  have tt : t ∈ T := ⟨by have h := W.sub_mem hv (hU.prop.1 hu); rw [← e,add_sub_cancel_left] at h; exact h,ht⟩
  have nt : t ≠ 0 := by intro h; rw [h,add_zero] at e; exact hU.prop.2.2 (e ▸ hu)
  have all (N : Submodule ℂ (M → ℂ)) (le : N ≤ T) (sn : st N) (nn : N ≠ ⊥) : t ∈ N := by
    have vm : v ∈ U ⊔ N := by
      by_contra hh
      have su : st (U ⊔ N) := by
        intro a w hw
        obtain ⟨i,hi,j,hj,rfl⟩ := Submodule.mem_sup.mp hw
        exact Submodule.mem_sup.mpr ⟨_,hU.prop.2.1 a i hi,_,sn a j hj,rfl⟩
      have lt := hU.le_of_ge (show U ⊔ N ∈ D from ⟨sup_le hU.prop.1 (le.trans inf_le_left),su,hh⟩) le_sup_left
      exact nn (eq_bot_iff.mpr fun n hn => dl n (lt (Submodule.mem_sup_right hn)) (le hn).2)
    obtain ⟨i,hi,j,hj,ej⟩ := Submodule.mem_sup.mp vm
    have eq : i-u = t-j := by rw [sub_eq_sub_iff_add_eq_add]; exact ej.trans (e.symm.trans (add_comm _ _))
    have h0 := dl _ (U.sub_mem hi hu) (by rw [eq]; exact L.sub_mem ht (le hj).2)
    rw [eq] at h0
    exact (sub_eq_zero.mp h0).symm ▸ hj
  let T' := sInf {N : Submodule ℂ (M → ℂ) | N ≤ T ∧ st N ∧ t ∈ N}
  have le' : T' ≤ T := sInf_le (show T ∈ {N : Submodule ℂ (M → ℂ) | N ≤ T ∧ st N ∧ t ∈ N} from ⟨le_rfl,stT,tt⟩)
  have tt' : t ∈ T' := Submodule.mem_sInf.mpr fun N h => h.2.2
  have sb' : st T' := fun a w hw => Submodule.mem_sInf.mpr fun N h => h.2.1 a w (Submodule.mem_sInf.mp hw N h)
  apply nt
  apply dis t _ tt.1
  apply Submodule.subset_span
  refine ⟨T',le'.trans (inf_le_left.trans hW),⟨?_,sb',?_⟩,tt'⟩
  · intro e'; rw [e'] at tt'; exact nt tt'
  · intro N h s
    by_cases n : N = ⊥
    · exact Or.inl n
    exact Or.inr (le_antisymm h (sInf_le (show N ∈ {N : Submodule ℂ (M → ℂ) | N ≤ T ∧ st N ∧ t ∈ N} from ⟨h.trans le',s,all N (h.trans le') s n⟩)))
private theorem slice_split (V : Submodule ℂ (M → ℂ)) (hV : st V)
    (smooth : ∀ u ∈ V, ∃ J : Subgroup M, IsOpen (J : Set M) ∧ IsCompact (J : Set M) ∧ fx J u)
    (detect : ∀ K : Subgroup M, IsOpen (K : Set M) → IsCompact (K : Set M) →
      ∃ F : Finset M, ∀ f ∈ V, fx K f → (∀ m ∈ F, f m = 0) → f = 0)
    (P : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V) (pos : ∀ x : V, x ≠ 0 → 0 < (P x x).re)
    (sym : ∀ x y, P x y = star (P y x)) (b : M →* ℂˣ)
    (scale : ∀ a (x y u z : V), u.val = sh a x.val → z.val = sh a y.val →
       P u z = ((‖(b a : ℂ)‖ ^ 2 : ℝ) : ℂ) * P x y) :
    V = Submodule.span ℂ {u | ∃ T : Submodule ℂ (M → ℂ), T ≤ V ∧
      (T ≠ ⊥ ∧ st T ∧ ∀ U ≤ T, st U → U = ⊥ ∨ U = T) ∧ u ∈ T} := by
  classical
  apply socle V hV
  intro U hU su
  let W : Submodule ℂ (M → ℂ) := by
    refine ⟨⟨⟨{w | ∃ hw : w ∈ V, ∀ u : U, P ⟨w,hw⟩ (Submodule.inclusion hU u) = 0},?add⟩,⟨V.zero_mem,by intro u; change P 0 _ = 0; simp⟩⟩,?smul⟩
    case smul =>
      rintro c x ⟨hx,h⟩
      refine ⟨V.smul_mem c hx,fun u => ?_⟩
      change P (c • (⟨x,hx⟩ : V)) _ = 0
      rw [map_smulₛₗ,LinearMap.smul_apply,h,smul_zero]
    ·
      rintro x y ⟨hx,h⟩ ⟨hy,k⟩
      refine ⟨V.add_mem hx hy,fun u => ?_⟩
      change P (⟨x,hx⟩ + ⟨y,hy⟩) _ = 0
      rw [map_add,LinearMap.add_apply,h,k,add_zero]
  have nondeg (x : V) (h : P x x = 0) : x = 0 := by
    by_contra hn
    have h' := pos x hn
    simp [h] at h'
  refine ⟨W,fun w hw => hw.choose,?_,?_,?_⟩
  · rintro a w ⟨hw,h⟩
    refine ⟨hV a w hw,fun u => ?_⟩
    let t : U := ⟨_,su a⁻¹ u u.property⟩
    have et : (Submodule.inclusion hU u).val = sh a (Submodule.inclusion hU t).val := by
      funext m
      change u.val m = u.val (m*a*a⁻¹)
      rw [mul_inv_cancel_right]
    rw [scale a ⟨w,hw⟩ (Submodule.inclusion hU t) ⟨_,hV a w hw⟩ (Submodule.inclusion hU u) rfl et,h,mul_zero]
  · rintro w hw ⟨hv,h⟩
    exact congrArg Subtype.val (nondeg ⟨w,hv⟩ (h ⟨w,hw⟩))
  intro w hw
  obtain ⟨J,ho,hk,hj⟩ := smooth w hw
  obtain ⟨F,hF⟩ := detect J ho hk
  let E := fixed J U
  have le : E ≤ U := fun _ h => h.1
  let ev : E →ₗ[ℂ] (↥F → ℂ) := {
    toFun := fun u m => u.val m.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  haveI : FiniteDimensional ℂ E := FiniteDimensional.of_injective ev (by
    apply (injective_iff_map_eq_zero ev).mpr
    intro u hu
    exact Subtype.ext (hF _ (hU (le u.property)) u.property.2 (fun m hm => congrFun hu ⟨m,hm⟩)))
  let i := Submodule.inclusion (le.trans hU)
  let Q : E →ₛₗ[starRingEnd ℂ] Module.Dual ℂ E := {
    toFun := fun x => (P (i x)).comp i
    map_add' := by intro x y; ext z; simp
    map_smul' := by intro c x; ext z; simp }
  obtain ⟨x,hx⟩ := dualSolve Q (fun x h => Subtype.ext (congrArg (fun z : V => z.val) (nondeg (i x) h))) ((P ⟨w,hw⟩).comp i)
  let v : V := ⟨w,hw⟩ - i x
  have orth (u : E) : P v (i u) = 0 := by
    dsimp only [v]
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
    exact (DFunLike.congr_fun hx u).symm
  have fv : fx J v.val := by
    intro a ha
    change sh a w - sh a x.val = w - x.val
    rw [hj a ha,x.property.2 a ha]
  refine Submodule.mem_sup.mpr ⟨x.val,le x.property,v.val,⟨v.property,?_⟩,by change x.val + (w - x.val) = w; abel⟩
  intro u
  obtain ⟨K,hK,_,hu⟩ := smooth u.val (hU u.property)
  let O := Set.range (fun a : J => sh a.val u.val)
  have fin : O.Finite := by
    obtain ⟨B,hB⟩ := hk.elim_finite_subcover (fun t : M => {s : M | t⁻¹*s ∈ K})
      (fun t => hK.preimage (continuous_const.mul continuous_id)) (fun s _ => Set.mem_iUnion.mpr ⟨s,by simp⟩)
    apply (B.finite_toSet.image (fun a => sh a u.val)).subset
    rintro _ ⟨a,rfl⟩
    obtain ⟨t,ht,he⟩ := Set.mem_iUnion₂.mp (hB a.property)
    refine ⟨t,ht,?_⟩
    funext m
    simpa [sh,mul_assoc] using (congrFun (hu _ he) (m*t)).symm
  haveI := fin.fintype
  haveI : Nonempty O := ⟨⟨_,(1 : J),rfl⟩⟩
  have mem (o : O) : o.val ∈ U := by obtain ⟨a,e⟩ := o.property; rw [← e]; exact su _ _ u.property
  let y : O → V := fun o => ⟨o.val,hU (mem o)⟩
  have perm (a : J) (o : O) : sh a.val o.val ∈ O := by
    obtain ⟨g,e⟩ := o.property
    exact ⟨a*g,by rw [← e]; funext m; simp [sh,mul_assoc]⟩
  have sumfix : fx J (∑ o, y o).val := by
    intro a ha
    let e : O ≃ O := {
      toFun := fun o => ⟨_,perm ⟨a,ha⟩ o⟩
      invFun := fun o => ⟨_,perm (⟨a,ha⟩ : J)⁻¹ o⟩
      left_inv := by intro o; apply Subtype.ext; funext m; simp [sh,mul_assoc]
      right_inv := by intro o; apply Subtype.ext; funext m; simp [sh,mul_assoc] }
    funext m
    simpa [sh,y,Submodule.coe_sum,Finset.sum_apply,e] using (Equiv.sum_comp e (fun o => o.val m))
  have sumU : (∑ o, y o).val ∈ U := by rw [Submodule.coe_sum]; exact U.sum_mem fun o _ => mem o
  have hz : P v (∑ o, y o) = 0 := orth ⟨_,sumU,sumfix⟩
  rw [map_sum] at hz
  by_cases h : P v (Submodule.inclusion hU u) = 0
  · exact h
  have hp : ∀ o, 0 < (P v (y o) / P v (Submodule.inclusion hU u)).re := by
    intro o
    obtain ⟨a,ea⟩ := o.property
    rw [scale a.val v (Submodule.inclusion hU u) _ _ (fv _ a.property).symm ea.symm,mul_div_cancel_right₀ _ h,Complex.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr (b _).ne_zero)
  have gt := Finset.sum_pos (s := Finset.univ) (fun o _ => hp o) Finset.univ_nonempty
  rw [← Complex.re_sum,← Finset.sum_div,hz,zero_div] at gt
  exact (lt_irrefl _ gt).elim
end SliceAux
open SliceAux

theorem Conjectures.LanglandsBridges.V3SourceDegreeSlicesFixedCharacterSemisimplicity : (by
  classical
  exact
    ∀ (M A Y : Type) [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
      [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
      (Γ Δ : Subgroup M) (d : M →* A) (p : M → Y) (R : M → Y → Y)
      (μ : MeasureTheory.Measure Y) [MeasureTheory.IsFiniteMeasureOnCompacts μ]
      [MeasureTheory.Measure.IsOpenPosMeasure μ] (C : Submodule ℂ (M → ℂ)),
    let Z := Subgroup.center M
    let shift := fun (b : M) (u : M → ℂ) => fun m => u (m*b)
    let stable := fun (V : Submodule ℂ (M → ℂ)) => ∀ b u, u ∈ V → shift b u ∈ V
    let scalar := fun (χ : ↥Z →* ℂˣ) (V : Submodule ℂ (M → ℂ)) =>
      ∀ z : ↥Z, ∀ u ∈ V, shift z.val u = (χ z : ℂ) • u
    let simple := fun (T : Submodule ℂ (M → ℂ)) => T ≠ ⊥ ∧ stable T ∧
      ∀ U : Submodule ℂ (M → ℂ), U ≤ T → stable U → U = ⊥ ∨ U = T
    let fix := fun (K : Subgroup M) (f : M → ℂ) => ∀ a ∈ K, shift a f = f
    Δ = Γ ⊔ Z → Γ ≤ d.ker → Continuous d →
    (∃ D : Finset A, ∀ m, ∃ z : ↥Z, d (z.val * m) ∈ D) →
    Topology.IsQuotientMap p → (∀ x y, p x = p y ↔ x*y⁻¹ ∈ Δ) →
    (∀ a, MeasureTheory.MeasurePreserving (R a) μ μ) → (∀ a x, R a (p x) = p (x*a)) →
    stable C → (∀ f ∈ C, ∀ γ ∈ Γ, ∀ m, f (γ*m) = f m) →
    (∀ f ∈ C, ∃ K : Subgroup M, IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ fix K f) →
    (∀ K : Subgroup M, IsOpen (K : Set M) → IsCompact (K : Set M) → ∀ a : A,
      ∃ S : Set M, IsCompact S ∧ ∀ f ∈ C, fix K f → ∀ m, d m = a → f m ≠ 0 →
        ∃ γ ∈ Γ, ∃ s ∈ S, m = γ*s) →
    (∃ S : Set M, IsCompact S ∧ ∀ z : ↥Z, d z.val = 1 → ∃ γ ∈ Γ, ∃ s ∈ S, z.val = γ*s) →
    ∀ (χ : ↥Z →* ℂˣ) (V : Submodule ℂ (M → ℂ)), V ≤ C → stable V → scalar χ V →
      (V ≠ ⊥ → ∃ b : A →* ℂˣ, ∀ z : ↥Z, ‖(χ z : ℂ)‖ = ‖(b (d z.val) : ℂ)‖) ∧
      (∀ K : Subgroup M, IsOpen (K : Set M) → IsCompact (K : Set M) →
        ∃ F : Finset M, ∀ f ∈ V, fix K f → (∀ m ∈ F, f m = 0) → f = 0) ∧
      V = Submodule.span ℂ {u | ∃ T : Submodule ℂ (M → ℂ), T ≤ V ∧ simple T ∧ u ∈ T}) := by
  classical
  intro M A Y _ _ _ _ _ _ _ _ _ _ Γ Δ d p R μ _ _ C Z shift stable scalar simple fix hΔ hΓ hd hD hp he hm hr hc hi hs ht hz χ V hv hV hχ
  obtain ⟨D,hD⟩ := hD
  have cover (K : Subgroup M) (ho : IsOpen (K : Set M)) (S : Set M) (hS : IsCompact S) :
      ∃ F : Finset M, ∀ s ∈ S, ∃ t ∈ F, t⁻¹*s ∈ K := by
    let U := fun t : M => {s : M | t⁻¹*s ∈ K}
    obtain ⟨F,hF⟩ := hS.elim_finite_subcover U (fun t => ho.preimage (continuous_const.mul continuous_id))
      (fun s _ => Set.mem_iUnion.mpr ⟨s, by simp [U]⟩)
    refine ⟨F,fun s h => ?_⟩
    obtain ⟨i,hi,hs'⟩ := Set.mem_iUnion₂.mp (hF h)
    exact ⟨i,hi,hs'⟩
  have evalEq {K : Subgroup M} {f : M → ℂ} (hf : fix K f) {t s : M} (h : t⁻¹*s ∈ K) : f s = f t := by
    simpa [shift] using congrFun (hf _ h) t
  have zval (z : ↥Z) (f : M → ℂ) (hf : f ∈ V) (m : M) : f (z.val*m) = (χ z : ℂ)*f m := by
    rw [← Subgroup.mem_center_iff.mp z.property m]
    exact congrFun (hχ z f hf) m
  have supportK (K : Subgroup M) (ho : IsOpen (K : Set M)) (hk : IsCompact (K : Set M)) :
      ∃ S : Set M, IsCompact S ∧ ∀ f ∈ V, fix K f → ∀ m, f m ≠ 0 → ∃ z : ↥Z, ∃ γ ∈ Γ, ∃ s ∈ S, z.val*m = γ*s := by
    choose S hS h using ht K ho hk
    refine ⟨⋃ a ∈ D, S a, D.finite_toSet.isCompact_biUnion (fun a _ => hS a), ?_⟩
    intro f hf hfK m hn
    obtain ⟨z,hz'⟩ := hD m
    obtain ⟨γ,hγ,s,hs',e⟩ := h _ f (hv hf) hfK (z.val*m) rfl (by rw [zval z f hf]; exact mul_ne_zero (χ z).ne_zero hn)
    exact ⟨z,γ,hγ,s,Set.mem_iUnion₂.mpr ⟨_,hz',hs'⟩,e⟩
  have detect : ∀ K : Subgroup M, IsOpen (K : Set M) → IsCompact (K : Set M) →
      ∃ F : Finset M, ∀ f ∈ V, fix K f → (∀ m ∈ F, f m = 0) → f = 0 := by
    intro K ho hk
    obtain ⟨S,hS,h⟩ := supportK K ho hk
    obtain ⟨F,hF⟩ := cover K ho S hS
    refine ⟨F,?_⟩
    intro f hf hfK h0
    funext m
    change f m = 0
    by_contra hn
    obtain ⟨z,γ,hγ,s,hss,e⟩ := h f hf hfK m hn
    obtain ⟨t,ht',he'⟩ := hF s hss
    have hn' : f (z.val*m) ≠ 0 := by rw [zval z f hf]; exact mul_ne_zero (χ z).ne_zero hn
    exact hn' (by rw [e, hi f (hv hf) γ hγ, evalEq hfK he', h0 t ht'])
  by_cases hzero : V = ⊥
  · refine ⟨fun h => (h hzero).elim,detect, le_antisymm (by rw [hzero]; exact bot_le) (Submodule.span_le.mpr ?_)⟩
    rintro u ⟨T,hT,_,hu⟩
    exact hT hu
  obtain ⟨f,hf,hfn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hzero
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := Function.ne_iff.mp hfn
  obtain ⟨K,ho,hk,hfix⟩ := hs _ (hv (hV x f hf))
  obtain ⟨S,hS,hz⟩ := hz
  obtain ⟨F,hF⟩ := cover K ho S hS
  have unitKer (z : ↥Z) (e : d z.val = 1) : ‖(χ z : ℂ)‖ = 1 := by
    let g := shift x f
    have fin : (Set.range (fun n : ℕ => (χ z : ℂ)^n * f x)).Finite := by
      apply (F.finite_toSet.image g).subset
      rintro _ ⟨n,rfl⟩
      obtain ⟨γ,hγ,s,hss,eq⟩ := hz (z^n) (by simp [e])
      obtain ⟨t,ht',het⟩ := hF s hss
      refine ⟨t,ht',?_⟩
      change shift x f t = _
      rw [← evalEq hfix het, ← hi _ (hv (hV x f hf)) γ hγ s, ← eq]
      change f (_ * x) = _
      rw [zval _ f hf, map_pow, Units.val_pow_eq_pow_val]
    haveI := fin.fintype
    let q : ℕ → Set.range (fun n : ℕ => (χ z : ℂ)^n * f x) := fun n => ⟨_,n,rfl⟩
    obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite q
    have hh := congrArg norm (mul_right_cancel₀ hx (show (χ z : ℂ)^i * f x = (χ z : ℂ)^j * f x from congrArg Subtype.val heq))
    simp only [norm_pow] at hh
    have pos := norm_pos_iff.mpr (χ z).ne_zero
    rcases lt_trichotomy ‖(χ z : ℂ)‖ 1 with h|h|h
    · exact (hij ((pow_right_strictAnti₀ pos h).injective hh)).elim
    · exact h
    · exact (hij ((pow_right_strictMono₀ h).injective hh)).elim
  have extend : ∃ b : A →* ℂˣ, ∀ z : ↥Z, ‖(χ z : ℂ)‖ = ‖(b (d z.val) : ℂ)‖ := by
    let δ := d.comp Z.subtype
    have lift : ∃ l : Additive A →+ ℝ, ∀ z : ↥Z, l (Additive.ofMul (δ z)) = Real.log ‖(χ z : ℂ)‖ := by
      let r : Additive ↥Z →+ ℝ := {
        toFun := fun z => Real.log ‖(χ z.toMul : ℂ)‖
        map_zero' := by simp
        map_add' := by
          intro a b
          simp only [toMul_add,map_mul,Units.val_mul,norm_mul]
          exact Real.log_mul (norm_ne_zero_iff.mpr (χ _).ne_zero) (norm_ne_zero_iff.mpr (χ _).ne_zero) }
      have ker : δ.toAdditive.ker ≤ r.ker := by
        intro a ha
        change d a.toMul.val = 1 at ha
        change Real.log ‖(χ a.toMul : ℂ)‖ = 0
        rw [unitKer _ ha,Real.log_one]
      obtain ⟨l,hl⟩ := logExtend δ.toAdditive r ker
      exact ⟨l,fun z => hl (Additive.ofMul z)⟩
    obtain ⟨l,hl⟩ := lift
    let b : A →* ℂˣ := MonoidHom.toHomUnits {
      toFun := fun a => (Real.exp (l (Additive.ofMul a)) : ℂ)
      map_one' := by simp
      map_mul' := by intro a b; simp [Real.exp_add] }
    refine ⟨b,fun z => ?_⟩
    change _ = ‖(Real.exp (l (Additive.ofMul (δ z))) : ℂ)‖
    rw [hl, Real.exp_log (norm_pos_iff.mpr (χ z).ne_zero),Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  obtain ⟨b,hb⟩ := extend
  refine ⟨fun _ => ⟨b,hb⟩,detect,?_⟩
  have decomp (t : Δ) : ∃ γ ∈ Γ, ∃ z : ↥Z, t.val = γ*z.val := by
    have ht' : t.val ∈ Γ ⊔ Z := (show Δ ≤ Γ ⊔ Z from hΔ.le) t.property
    obtain ⟨γ,hγ,z,hz',e⟩ := Subgroup.mem_sup_of_normal_right.mp ht'
    exact ⟨γ,hγ,⟨z,hz'⟩,e.symm⟩
  choose γ hγ z ez using decomp
  let c := fun t : Δ => χ (z t)
  have trans (u : M → ℂ) (hu : u ∈ V) (t : Δ) (m : M) : u (t.val*m) = (c t : ℂ)*u m := by
    rw [ez t,mul_assoc,hi u (hv hu) _ (hγ t),zval _ u hu]
  let ψ : Δ →* ℂˣ := {
    toFun := c
    map_one' := by
      apply Units.ext
      apply mul_right_cancel₀ hx
      rw [← trans f hf]; simp
    map_mul' := by
      intro a b
      apply Units.ext
      apply mul_right_cancel₀ hx
      rw [Units.val_mul,mul_assoc,← trans f hf,← trans f hf,← trans f hf,Subgroup.coe_mul,mul_assoc] }
  have hψ (t : Δ) : ‖(ψ t : ℂ)‖ = ‖((b.comp d) t.val : ℂ)‖ := by
    change ‖(χ (z t) : ℂ)‖ = ‖(b (d t.val) : ℂ)‖
    rw [hb,ez t,map_mul,show d (γ t) = 1 from hΓ (hγ t),one_mul]
  obtain ⟨P,hpos,hsym,hscale,_⟩ := SlicePair.pair M Y Δ p μ R (b.comp d) ψ V hp he hm hr ((continuous_of_discreteTopology (f := b)).comp hd) hψ (by
    intro u hu
    obtain ⟨J,hJ,hJc,hJu⟩ := hs u (hv hu)
    obtain ⟨B,hB,hB'⟩ := supportK J hJ hJc
    refine ⟨continuous_iff_continuousAt.mpr (fun m => ?_),trans u hu,B,hB,?_⟩
    · have hn : {a : M | m⁻¹*a ∈ J} ∈ nhds m :=
        (hJ.preimage (continuous_const.mul continuous_id : Continuous fun a : M => m⁻¹*a)).mem_nhds (by change m⁻¹*m ∈ J; simp)
      exact (show ContinuousAt (fun _ : M => u m) m from continuousAt_const).tendsto.congr' (Filter.eventually_of_mem hn (fun a ha => (evalEq hJu (t := m) (s := a) ha).symm))
    · intro m hn
      obtain ⟨w,r,hr',s,hs',e⟩ := hB' u hu hJu m hn
      refine ⟨⟨w.val⁻¹*r,by rw [hΔ]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ ((show Z ≤ Γ ⊔ Z from le_sup_right) w.property)) ((show Γ ≤ Γ ⊔ Z from le_sup_left) hr')⟩,s,hs',?_⟩
      change m = w.val⁻¹*r*s
      rw [mul_assoc,← e,inv_mul_cancel_left])
  exact slice_split V hV (fun u hu => hs u (hv hu)) detect P hpos hsym (b.comp d) hscale
