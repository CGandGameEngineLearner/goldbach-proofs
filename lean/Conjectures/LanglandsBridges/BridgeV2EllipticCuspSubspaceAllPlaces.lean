import Mathlib

/-! `el_levi` is `Conjectures.LanglandsBridges.EllipticParameterLeviCollapse`, `el_twist` is
`Conjectures.LanglandsBridges.CuspidalUnramifiedTwistRealization`. -/

theorem si_orbit {G V : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (K : Subgroup G)
    (hK : IsCompact (K : Set G)) (x : V) (hx : IsLocallyConstant (fun a => ρ a x)) :
    ∃ O : Finset V, O.Nonempty ∧ (∀ z ∈ O, ∃ k ∈ K, z = ρ k x) ∧
      ∀ k ∈ K, ρ k (∑ z ∈ O, z) = ∑ z ∈ O, z := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : (Set.range (fun k : K => ρ k.val x)).Finite :=
    (hx.comp_continuous (f := fun k : K => k.val) continuous_subtype_val).range_finite
  refine ⟨h1.toFinset, ⟨ρ 1 x, by simp only [Set.Finite.mem_toFinset]; exact ⟨1, rfl⟩⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨k, rfl⟩ := h1.mem_toFinset.1 hz
    exact ⟨k, k.2, rfl⟩
  · intro k hk
    rw [map_sum]
    refine Finset.sum_bij' (fun z _ => ρ k z) (fun z _ => ρ k⁻¹ z) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨j, rfl⟩ := h1.mem_toFinset.1 hz
      exact h1.mem_toFinset.2 ⟨⟨k, hk⟩ * j, by simp only [Subgroup.coe_mul, map_mul]; rfl⟩
    · intro z hz
      obtain ⟨j, rfl⟩ := h1.mem_toFinset.1 hz
      exact h1.mem_toFinset.2 ⟨⟨k, hk⟩⁻¹ * j, by simp only [Subgroup.coe_mul, map_mul]; rfl⟩
    · intro z _
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    · intro z _
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
    · intro z _; rfl

theorem si_stab {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (s : V) : ∀ x ∈ Submodule.span ℂ (Set.range (fun a => ρ a s)), ∀ a,
      ρ a x ∈ Submodule.span ℂ (Set.range (fun a => ρ a s)) := by
  intro x hx a
  have h : Submodule.span ℂ (Set.range (fun a => ρ a s)) ≤
      (Submodule.span ℂ (Set.range (fun a => ρ a s))).comap (ρ a) := by
    apply Submodule.span_le.2
    rintro _ ⟨b, rfl⟩
    exact Submodule.subset_span ⟨a * b, by simp only [map_mul, mul_apply_eq_comp]⟩
  exact h hx

theorem si_smooth {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (s : V) (J : Subgroup G)
    (hopen : IsOpen (J : Set G)) (hJ : ∀ j ∈ J, ρ j s = s) :
    ∀ x ∈ Submodule.span ℂ (Set.range (fun a => ρ a s)), IsLocallyConstant (fun a => ρ a x) := by
  have hs : IsLocallyConstant (fun a => ρ a s) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    have ho := hopen.preimage (continuous_const.mul continuous_id : Continuous (fun b : G => a⁻¹ * b))
    filter_upwards [ho.mem_nhds (show a ∈ (fun b : G => a⁻¹ * b) ⁻¹' (J : Set G) by simp)] with b hb
    calc
      ρ b s = ρ (a * (a⁻¹ * b)) s := by rw [mul_inv_cancel_left]
      _ = ρ a s := by rw [map_mul, mul_apply_eq_comp, hJ (a⁻¹ * b) hb]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    simpa only [Function.comp_def, map_mul, mul_apply_eq_comp] using
      hs.comp_continuous (f := fun a : G => a * b) (continuous_id.mul continuous_const)
  | zero => simp only [map_zero]; exact IsLocallyConstant.const 0
  | add x y _ _ hx hy => simp only [map_add]; exact hx.comp₂ hy (· + ·)
  | smul c x _ hx => simp only [map_smul]; exact hx.comp (c • ·)

open Finset in
theorem el_levi : (by
  classical
  exact
    ∀ (k H W : Type) [Field k] [IsAlgClosed k] [Group H] [Group W]
      (ρ : W →* H) (D : Subgroup H) (Z : Subgroup H) (n : ℕ)
      (ι : (Fin n → kˣ) →* H),
      let C := D ⊓ Subgroup.centralizer (Set.range ρ)
      Z ≤ Subgroup.centralizer (D : Set H) → Z ≤ C →
      (∃ s : Finset H, ∀ x : H, x ∈ C → ∃ y ∈ s, y⁻¹ * x ∈ Z) →
      ι.range ≤ C →
      (∀ x : H, ∃ g ∈ D, ∃ w, x = g * ρ w) →
      ι.range ≤ Z ∧ Subgroup.centralizer (ι.range : Set H) = ⊤ ∧
        D ⊓ Subgroup.centralizer (ι.range : Set H) = D) := by
  classical
  intro k H W _ _ _ _ ρ D Z n ι C hz hc hf hi he
  obtain ⟨S,hS⟩ := hf
  have sub : ι.range ≤ Z := by
    rintro _ ⟨x,rfl⟩
    have rt (i : Fin n) : ∃ z : kˣ, z ^ S.card.factorial = x i := by
      obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (x i).val (Nat.factorial_pos S.card)
      have ne : a ≠ 0 := by intro e; exact (x i).ne_zero (ha.symm.trans (by rw [e,zero_pow (Nat.factorial_pos _).ne']))
      exact ⟨Units.mk0 a ne,Units.ext ha⟩
    choose y hy using rt
    have hy' : y ^ S.card.factorial = x := by ext i; exact congrArg Units.val (hy i)
    rw [← hy',map_pow]
    have a (j : ℕ) : ∃ t ∈ S, t⁻¹ * (ι y)^j ∈ Z :=
      hS _ (hi (ι.range.pow_mem ⟨y,rfl⟩ j))
    choose t ht ht' using a
    have ex : ∃ i j, i < j ∧ j ≤ S.card ∧ t i = t j := by
      obtain ⟨i,hi',j,hj,hij,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
        (s := range (S.card+1)) (t := S) (f := t) (by simp) (fun i _ => ht i)
      rw [mem_range] at hi' hj
      rcases lt_or_gt_of_ne hij with h|h
      · exact ⟨i,j,h,by omega,eq⟩
      · exact ⟨j,i,h,by omega,eq.symm⟩
    obtain ⟨i,j,hij,hj,eq⟩ := ex
    have h : ι y ^ (j-i) ∈ Z := by
      have h1 := ht' i
      rw [eq] at h1
      have h2 := Z.mul_mem (Z.inv_mem h1) (ht' j)
      rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at h2
      rw [show j = i+(j-i) by omega,pow_add,inv_mul_cancel_left] at h2
      exact h2
    obtain ⟨b,hb⟩ := Nat.dvd_factorial (show 0 < j-i by omega) (by omega : j-i ≤ S.card)
    rw [hb,pow_mul]
    exact Z.pow_mem h b
  have eq : Subgroup.centralizer (ι.range : Set H) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    obtain ⟨g,hg,w,rfl⟩ := he x
    have h₁ := Subgroup.mem_centralizer_iff.mp (hz (sub hy)) g hg
    have h₂ := Subgroup.mem_centralizer_iff.mp (hc (sub hy)).2 (ρ w) ⟨w,rfl⟩
    rw [← mul_assoc,← h₁,mul_assoc,← h₂,mul_assoc]
  exact ⟨sub,eq,by rw [eq,inf_top_eq]⟩

theorem el_twist : (by
  classical
  exact
    ∀ (G Λ J I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CommGroup Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] [IsMulTorsionFree Λ]
      (Γ : Subgroup G) (d : G →* Λ) (b : Λ →* ℂˣ)
      (V : Submodule ℂ (G → ℂ)) (K : Subgroup G)
      (Y : J → Type) [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, MeasureTheory.Measure (Y i))
      (u : ∀ i, Y i → G) (n : I → ℕ) (a : ∀ i, Fin (n i) → G)
      (m : I → Λ) (s : I → ℂ),
      let tr := fun g (f : G → ℂ) x => f (x * g)
      let cusp := fun f : G → ℂ => (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) ∧
        ∀ i x, MeasureTheory.Integrable (fun y => f (u i y*x)) (μ i) ∧
          (∫ y, f (u i y*x) ∂(μ i)) = 0
      Continuous d → Γ ≤ d.ker → IsCompact (K : Set G) →
      (∀ i y, d (u i y) = 1) → (∀ i j, d (a i j) = m i) →
      (∀ f ∈ V, cusp f ∧ ∀ g, tr g f ∈ V) →
      (∀ f ∈ V, f ≠ 0 → Submodule.span ℂ (Set.range (fun g => tr g f)) = V) →
      ∀ f ∈ V, f ≠ 0 → (∀ k ∈ K, tr k f = f) →
      (∀ i, ∑ j, tr (a i j) f = s i • f) →
      ∃ W : Submodule ℂ (G → ℂ), ∃ e : V ≃ₗ[ℂ] W,
        (∀ x g, (e x).val g = (b (d g) : ℂ) * x.val g) ∧
        (∀ y ∈ W, cusp y ∧ ∀ g, tr g y ∈ W) ∧
        (∀ y ∈ W, y ≠ 0 → Submodule.span ℂ (Set.range (fun g => tr g y)) = W) ∧
        ∃ h ∈ W, h ≠ 0 ∧ (∀ k ∈ K, tr k h = h) ∧
          ∀ i, ∑ j, tr (a i j) h = ((b (m i) : ℂ) * s i) • h) := by
  classical
  intro G Λ J I _ _ _ _ _ _ _ Γ d b V K Y _ μ u n a m s tr cusp hd hΓ hK hu ha hv hir f hf hne hfix hev
  let T : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun z x => (b (d x)).val * z x
      map_add' := by intro z w;funext x;exact mul_add _ _ _
      map_smul' := by intro c z;funext x;exact mul_left_comm _ c _ }
  have ti : Function.Injective T := by
    intro x y h
    exact funext fun g => mul_left_cancel₀ (b (d g)).ne_zero (congrFun h g)
  let W := V.map T
  have et (g : G) (x : G → ℂ) : tr g (T x) = (b (d g)).val • T (tr g x) := by
    funext y
    change (b (d (y*g))).val * x (y*g) = (b (d g)).val * ((b (d y)).val * x (y*g))
    rw [map_mul,map_mul,Units.val_mul];ring
  have inv (x : G → ℂ) (hx : x ∈ V) (g : G) : tr g (T x) ∈ W := by
    rw [et]
    exact W.smul_mem _ ⟨_,(hv x hx).2 g,rfl⟩
  have nz : T f ≠ 0 := fun h => hne (ti (h.trans (map_zero T).symm))
  refine ⟨W,Submodule.equivMapOfInjective T ti V,fun _ _ => rfl,?_,?_,T f,
    ⟨f,hf,rfl⟩,nz,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨?_,?_⟩,inv x hx⟩
    · intro γ hγ g
      have e : d γ = 1 := hΓ hγ
      change (b (d (γ*g))).val * x (γ*g) = _
      rw [map_mul,e,one_mul,(hv x hx).1.1 γ hγ];rfl
    intro i g
    have e : (fun y => T x (u i y*g)) = (fun y => (b (d g)).val * x (u i y*g)) := by
      funext y
      change (b (d (u i y*g))).val * _ = _
      rw [map_mul,hu,one_mul]
    rw [e]
    obtain ⟨h1,h2⟩ := (hv x hx).1.2 i g
    exact ⟨h1.const_mul _,by rw [MeasureTheory.integral_const_mul,h2,mul_zero]⟩
  · rintro _ ⟨x,hx,rfl⟩ hn
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨g,rfl⟩;exact inv x hx g
    have hg := hir x hx (by intro h;rw [h,map_zero] at hn;contradiction)
    unfold W
    rw [← hg,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    apply (Submodule.smul_mem_iff _ (b (d g)).ne_zero).mp
    rw [← et]
    exact Submodule.subset_span ⟨g,rfl⟩
  · intro k hk
    have ht : ((K.map d) : Set Λ).Finite := (hK.image hd).finite_of_discrete
    letI : Finite (K.map d) := ht
    let z : K.map d := ⟨d k,⟨k,hk,rfl⟩⟩
    have he : d k = 1 := by
      by_contra h
      have ep : z.val ^ orderOf z = 1 := congrArg Subtype.val (pow_orderOf_eq_one z)
      exact (orderOf_pos z).ne' (IsMulTorsionFree.pow_right_injective h
        (show d k ^ orderOf z = d k ^ 0 from ep.trans (pow_zero _).symm))
    rw [et,he,map_one,Units.val_one,one_smul,hfix k hk]
  · intro i
    simp_rw [et,ha]
    rw [← Finset.smul_sum,← map_sum,hev,map_smul,mul_smul]

theorem el_proj {E : Type} [AddCommGroup E] [Module ℂ E]
    (P : E →ₛₗ[starRingEnd ℂ] Module.Dual ℂ E) (U : Submodule ℂ E) [FiniteDimensional ℂ U]
    (hpos : ∀ u ∈ U, u ≠ 0 → P u u ≠ 0) (f : E) : ∃ p ∈ U, ∀ u ∈ U, P u (f - p) = 0 := by
  classical
  let b := Module.finBasis ℂ U
  let A : U →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
    LinearMap.pi (fun i => (P (b i).val).comp U.subtype)
  have hz : ∀ x, (∀ i, P (b i).val x = 0) → ∀ u ∈ U, P u x = 0 := by
    intro x hx u hu
    have h := congrArg U.subtype (b.sum_repr ⟨u, hu⟩)
    rw [map_sum] at h
    change _ = u at h
    rw [← h, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, map_smulₛₗ, LinearMap.smul_apply]
    exact (congrArg _ (hx i)).trans (smul_zero _)
  have hi : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hn
    exact hpos u.val u.2 (fun h => hn (Subtype.ext h)) (hz u.val (fun i => congrFun hu i) u.val u.2)
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hi
  obtain ⟨p, hp⟩ := hs (fun i => P (b i).val f)
  refine ⟨p.val, p.2, hz _ fun i => ?_⟩
  rw [map_sub, sub_eq_zero]
  exact (congrFun hp i).symm

theorem el_min {A : Type} [Nonempty A] (φ : A → ℕ) : ∃ a, ∀ b, φ a ≤ φ b := by
  obtain ⟨a, ha⟩ := Nat.sInf_mem (Set.range_nonempty φ)
  exact ⟨a, fun b => ha.le.trans (Nat.sInf_le ⟨b, rfl⟩)⟩

theorem el_common {E I : Type} [AddCommGroup E] [Module ℂ E] (N : I → Module.End ℂ E)
    (hc : ∀ i j, Commute (N i) (N j)) (S : Finset I) :
    ∀ f : E, f ≠ 0 → (∀ i ∈ S, ∃ e : ℕ, (N i ^ e) f = 0) →
      ∃ f' : E, f' ≠ 0 ∧ (∀ i ∈ S, N i f' = 0) ∧ ∀ j, N j f = 0 → N j f' = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun f hf _ => ⟨f, hf, fun i hi => (Finset.notMem_empty i hi).elim, fun _ h => h⟩
  | insert a S _ ih =>
    intro f hf h
    have hex := h a (Finset.mem_insert_self a S)
    have h0 := Nat.find_spec hex
    have hmin := fun m => Nat.find_min hex (m := m)
    generalize Nat.find hex = e at h0 hmin
    cases e with
    | zero => exact (hf (by simpa using h0)).elim
    | succ c =>
      have hcp : ∀ (i : I) (e : ℕ) (x : E), (N i ^ e) ((N a ^ c) x) = (N a ^ c) ((N i ^ e) x) :=
        fun i e x => LinearMap.congr_fun ((hc i a).pow_pow e c).eq x
      have h1 : N a ((N a ^ c) f) = 0 := by
        rw [pow_succ'] at h0
        exact h0
      obtain ⟨f', h2, h3, h4⟩ := ih ((N a ^ c) f) (hmin c (Nat.lt_succ_self c)) (by
        intro i hi
        obtain ⟨e, he⟩ := h i (Finset.mem_insert_of_mem hi)
        exact ⟨e, by rw [hcp, he, map_zero]⟩)
      refine ⟨f', h2, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact h4 _ h1
        · exact h3 i hi
      · intro j hj
        apply h4
        have h5 := hcp j 1 f
        rw [pow_one, hj, map_zero] at h5
        exact h5

theorem el_eig {E I : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (N : I → Module.End ℂ E) (hc : ∀ i j, Commute (N i) (N j))
    (h : ∀ S : Finset I, ∃ f : E, f ≠ 0 ∧ ∀ i ∈ S, ∃ e : ℕ, (N i ^ e) f = 0) :
    ∃ f : E, f ≠ 0 ∧ ∀ i, N i f = 0 := by
  classical
  let W : Finset I → Submodule ℂ E := fun S => ⨅ i ∈ S, LinearMap.ker (N i)
  have hW : ∀ S x, x ∈ W S ↔ ∀ i ∈ S, N i x = 0 := by
    intro S x
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker]
  obtain ⟨S, hS⟩ := el_min (fun S => Module.finrank ℂ (W S))
  obtain ⟨f, hf, hf'⟩ := h S
  obtain ⟨f', h1, h2, -⟩ := el_common N hc S f hf hf'
  refine ⟨f', h1, fun i => ?_⟩
  have hle : W (insert i S) ≤ W S := fun x hx =>
    (hW S x).2 fun j hj => (hW _ x).1 hx j (Finset.mem_insert_of_mem hj)
  have he := Submodule.eq_of_le_of_finrank_le hle (hS (insert i S))
  have h3 : f' ∈ W (insert i S) := by
    rw [he]
    exact (hW S f').2 h2
  exact (hW _ f').1 h3 i (Finset.mem_insert_self i S)

/-- `L` 的固定子空间。 -/
theorem el_fix {G E : Type} [Group G] [AddCommGroup E] [Module ℂ E] (σ : Representation ℂ G E)
    (L : Subgroup G) : ∃ F : Submodule ℂ E, ∀ f, f ∈ F ↔ ∀ g ∈ L, σ g f = f :=
  ⟨⨅ g : L, LinearMap.ker (σ g.val - 1), fun f => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.val g.2⟩⟩

theorem el_avg {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup E] [Module ℂ E] (σ : Representation ℂ G E) (K : Subgroup G)
    (hK : IsCompact (K : Set G)) (v : E) (hv : IsLocallyConstant fun a => σ a v) :
    ∃ v' ∈ Submodule.span ℂ (Set.range fun g => σ g v), (∀ k ∈ K, σ k v' = v') ∧
      ∀ l : Module.Dual ℂ E, (∀ k ∈ K, l (σ k v) = l v) → l v' = l v := by
  obtain ⟨O, hne, h1, h2⟩ := si_orbit σ K hK v hv
  refine ⟨(O.card : ℂ)⁻¹ • ∑ z ∈ O, z, ?_, ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun z hz => ?_)
    obtain ⟨k, _, rfl⟩ := h1 z hz
    exact Submodule.subset_span ⟨k, rfl⟩
  · intro k hk
    rw [map_smul, h2 k hk]
  · intro l hl
    have h3 : ∀ z ∈ O, l z = l v := by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := h1 z hz
      exact hl k hk
    rw [map_smul, map_sum, Finset.sum_congr rfl h3, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hne.card_pos.ne'), one_smul]

theorem el_irr {G E I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup E] [Module ℂ E] (σ : Representation ℂ G E) (V F : Submodule ℂ E) (K : Subgroup G)
    (hK : IsCompact (K : Set G)) (hF : ∀ f, f ∈ F ↔ ∀ g ∈ K, σ g f = f)
    [FiniteDimensional ℂ ↥(V ⊓ F)]
    (P : E →ₛₗ[starRingEnd ℂ] Module.Dual ℂ E) (n : I → ℕ) (a : ∀ i, Fin (n i) → G)
    (T : I → Module.End ℂ E) (s : I → ℂ) (hV : ∀ f ∈ V, ∀ g, σ g f ∈ V)
    (hsm : ∀ f ∈ V, IsLocallyConstant fun g => σ g f)
    (hpos : ∀ f ∈ V, f ≠ 0 → P f f ≠ 0) (hherm : ∀ f ∈ V, ∀ h ∈ V, P f h = star (P h f))
    (hinv : ∀ f ∈ V, ∀ h ∈ V, ∀ g, P (σ g f) (σ g h) = P f h)
    (hT : ∀ i f, T i f = ∑ l, σ (a i l) f)
    (hTF : ∀ i, ∀ f ∈ V ⊓ F, T i f ∈ F) (hTc : ∀ i j, ∀ f ∈ V ⊓ F, T i (T j f) = T j (T i f))
    (hex : ∀ S : Finset I, ∃ f ∈ V ⊓ F, f ≠ 0 ∧
      ∀ i ∈ S, ∃ e : ℕ, ((T i - s i • (1 : Module.End ℂ E)) ^ e) f = 0) :
    ∃ f ∈ V ⊓ F, f ≠ 0 ∧ (∀ i, T i f = s i • f) ∧
      ∀ h ∈ Submodule.span ℂ (Set.range fun g => σ g f), h ≠ 0 →
        Submodule.span ℂ (Set.range fun g => σ g h) =
          Submodule.span ℂ (Set.range fun g => σ g f) := by
  classical
  have hTU : ∀ U : Submodule ℂ E, (∀ f ∈ U, ∀ g, σ g f ∈ U) → ∀ i, ∀ f ∈ U, T i f ∈ U := by
    intro U hU i f hf
    rw [hT]
    exact U.sum_mem fun l _ => hU f hf _
  have hTE : ∀ i, ∀ f ∈ V ⊓ F, T i f ∈ V ⊓ F := fun i f hf => ⟨hTU V hV i f hf.1, hTF i f hf⟩
  have hNE : ∀ i, ∀ f ∈ V ⊓ F, (T i - s i • (1 : Module.End ℂ E)) f ∈ V ⊓ F := fun i f hf =>
    (V ⊓ F).sub_mem (hTE i f hf) ((V ⊓ F).smul_mem _ hf)
  let N : I → Module.End ℂ ↥(V ⊓ F) := fun i => (T i - s i • (1 : Module.End ℂ E)).restrict (hNE i)
  have hN : ∀ i x, (N i x).val = T i x.val - s i • x.val := fun i x => rfl
  have hNp : ∀ i (e : ℕ) x, ((N i ^ e) x).val = ((T i - s i • (1 : Module.End ℂ E)) ^ e) x.val := by
    intro i e
    induction e with
    | zero => intro x; rfl
    | succ e ih =>
      intro x
      rw [pow_succ, pow_succ]
      exact ih (N i x)
  have hNc : ∀ i j, Commute (N i) (N j) := by
    intro i j
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (N i (N j x)).val = (N j (N i x)).val
    rw [hN, hN, hN, hN, map_sub, map_sub, map_smul, map_smul, hTc i j x.val x.2, smul_sub, smul_sub,
      smul_comm (s i) (s j)]
    abel
  obtain ⟨x0, hx0, hx0'⟩ := el_eig N hNc (by
    intro S
    obtain ⟨f, hf, h1, h2⟩ := hex S
    refine ⟨⟨f, hf⟩, fun h => h1 (congrArg Subtype.val h), fun i hi => ?_⟩
    obtain ⟨e, he⟩ := h2 i hi
    exact ⟨e, Subtype.ext ((hNp i e _).trans he)⟩)
  let cyc : E → Submodule ℂ E := fun f => Submodule.span ℂ (Set.range fun g => σ g f)
  have hself : ∀ f, f ∈ cyc f := fun f => Submodule.subset_span ⟨1, by simp⟩
  have hcle : ∀ (U : Submodule ℂ E), (∀ f ∈ U, ∀ g, σ g f ∈ U) → ∀ f ∈ U, cyc f ≤ U := by
    intro U hU f hf
    apply Submodule.span_le.2
    rintro _ ⟨g, rfl⟩
    exact hU f hf g
  have hcst : ∀ f, ∀ x ∈ cyc f, ∀ g, σ g x ∈ cyc f := fun f => si_stab σ f
  let Ev := {f : E // f ∈ V ⊓ F ∧ f ≠ 0 ∧ ∀ i, T i f = s i • f}
  haveI : Nonempty Ev := ⟨⟨x0.val, x0.2, fun h => hx0 (Subtype.ext h), fun i =>
    sub_eq_zero.1 ((hN i x0).symm.trans (congrArg Subtype.val (hx0' i)))⟩⟩
  obtain ⟨⟨f, hfE, hf0, hfT⟩, hmin⟩ := el_min (fun f : Ev => Module.finrank ℂ ↥(cyc f.val ⊓ F))
  refine ⟨f, hfE, hf0, hfT, fun h hh hn => ?_⟩
  change cyc h = cyc f
  have hfV : cyc f ≤ V := hcle V hV f hfE.1
  have hUf : cyc h ≤ cyc f := hcle _ (hcst f) h hh
  have hUV : cyc h ≤ V := hUf.trans hfV
  have hUK : cyc h ⊓ F ≤ V ⊓ F := inf_le_inf_right F hUV
  haveI : FiniteDimensional ℂ ↥(cyc h ⊓ F) := Submodule.finiteDimensional_of_le hUK
  haveI : FiniteDimensional ℂ ↥(cyc f ⊓ F) :=
    Submodule.finiteDimensional_of_le (inf_le_inf_right F hfV)
  obtain ⟨p, hp, hpu⟩ := el_proj P (cyc h ⊓ F) (fun u hu => hpos u (hUK hu).1) f
  obtain ⟨q, hq⟩ : ∃ q, q = f - p := ⟨_, rfl⟩
  rw [← hq] at hpu
  have hqE : q ∈ V ⊓ F := by
    rw [hq]
    exact (V ⊓ F).sub_mem hfE (hUK hp)
  have hqf : q ∈ cyc f := by
    rw [hq]
    exact (cyc f).sub_mem (hself f) (hUf hp.1)
  have hqU : ∀ u ∈ cyc h, P u q = 0 := by
    intro u hu
    obtain ⟨u', h1, h2, h3⟩ := el_avg σ K hK u (hsm u (hUV hu))
    have h4 : u' ∈ cyc h := hcle _ (hcst h) u hu h1
    have h5 := h3 (P q) (by
      intro k hk
      have h6 := hinv q hqE.1 u (hUV hu) k
      rw [(hF q).1 hqE.2 k hk] at h6
      exact h6)
    rw [hherm u (hUV hu) q hqE.1, ← h5, hherm q hqE.1 u' (hUV h4), hpu u' ⟨h4, (hF u').2 h2⟩]
    simp
  have hqg : ∀ u ∈ cyc h, ∀ g, P u (σ g q) = 0 := by
    intro u hu g
    have h1 := hinv (σ g⁻¹ u) (hUV (hcst h u hu g⁻¹)) q hqE.1 g
    have h2 : σ g (σ g⁻¹ u) = u := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [h2] at h1
    rw [h1]
    exact hqU _ (hcst h u hu g⁻¹)
  have hqT : ∀ i, T i q = s i • q := by
    intro i
    have h1 : T i q - s i • q = -(T i p - s i • p) := by
      rw [hq, map_sub, hfT, smul_sub]
      abel
    have h2 : T i q - s i • q ∈ cyc h := by
      rw [h1]
      exact (cyc h).neg_mem ((cyc h).sub_mem (hTU _ (hcst h) i p hp.1) ((cyc h).smul_mem _ hp.1))
    have h3 : P (T i q - s i • q) (T i q - s i • q) = 0 := by
      have h4 : ∀ u ∈ cyc h, P u (T i q - s i • q) = 0 := by
        intro u hu
        rw [map_sub, map_smul, hqU u hu, hT, map_sum,
          Finset.sum_eq_zero fun l _ => hqg u hu _]
        simp
      exact h4 _ h2
    by_contra hne
    exact hpos _ (hUV h2) (sub_ne_zero.2 hne) h3
  by_cases hq0 : q = 0
  · have h1 : f ∈ cyc h := by
      have h2 : f = p := sub_eq_zero.1 (hq.symm.trans hq0)
      rw [h2]
      exact hp.1
    exact le_antisymm hUf (hcle _ (hcst h) f h1)
  · exfalso
    have h1 : cyc q ⊓ F ≤ cyc f ⊓ F := inf_le_inf_right F (hcle _ (hcst f) q hqf)
    have h2 := Submodule.eq_of_le_of_finrank_le h1 (hmin ⟨q, hqE, hq0, hqT⟩)
    have h3 : f ∈ cyc q ⊓ F := by
      rw [h2]
      exact ⟨hself f, hfE.2⟩
    have h4 : h ∈ cyc q := hcle _ (hcst q) f h3.1 hh
    have h5 : cyc q ≤ LinearMap.ker (P h) := by
      apply Submodule.span_le.2
      rintro _ ⟨g, rfl⟩
      exact hqg h (hself h) g
    exact hpos h (hUV (hself h)) hn (h5 h4)

theorem el_triv {G Λ : Type} [Group G] [TopologicalSpace G] [CommGroup Λ] [TopologicalSpace Λ]
    [DiscreteTopology Λ] [IsMulTorsionFree Λ] (d : G →* Λ) (hd : Continuous d) (K : Subgroup G)
    (hK : IsCompact (K : Set G)) : ∀ k ∈ K, d k = 1 := by
  intro k hk
  have ht : ((K.map d) : Set Λ).Finite := (hK.image hd).finite_of_discrete
  letI : Finite (K.map d) := ht
  let z : K.map d := ⟨d k, ⟨k, hk, rfl⟩⟩
  by_contra h
  have ep : z.val ^ orderOf z = 1 := congrArg Subtype.val (pow_orderOf_eq_one z)
  exact (orderOf_pos z).ne' (IsMulTorsionFree.pow_right_injective h
    (show d k ^ orderOf z = d k ^ 0 from ep.trans (pow_zero _).symm))


theorem Conjectures.LanglandsBridges.BridgeV2EllipticCuspSubspaceAllPlaces : (by
  classical
  exact
    ∀ (k H W : Type) [Field k] [IsAlgClosed k] [Group H] [Group W]
      (ρ : W →* H) (D Z : Subgroup H) (r : ℕ) (ι : (Fin r → kˣ) →* H),
      let C := D ⊓ Subgroup.centralizer (Set.range ρ)
      let M := D ⊓ Subgroup.centralizer (ι.range : Set H)
      Z ≤ Subgroup.centralizer (D : Set H) → Z ≤ C →
      (∃ s : Finset H, ∀ x ∈ C, ∃ y ∈ s, y⁻¹ * x ∈ Z) →
      ι.range ≤ C → (∀ x : H, ∃ g ∈ D, ∃ w, x = g * ρ w) →
      ∀ (G Λ J I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
        [CommGroup Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] [IsMulTorsionFree Λ]
        (Γ Ξ K : Subgroup G) (d : G →* Λ) (b : Λ →* ℂˣ)
        (Y : J → Type) [∀ j, MeasurableSpace (Y j)]
        (μ : ∀ j, MeasureTheory.Measure (Y j)) (u : ∀ j, Y j → G)
        (n : I → ℕ) (a : ∀ i, Fin (n i) → G) (m : I → Λ) (s : I → ℂ)
        (fr : I → W) (ev : I → H → ℂ),
      let tr := fun g (f : G → ℂ) x => f (x * g)
      let fixed := fun (L : Subgroup G) f => ∀ g ∈ L, tr g f = f
      let cusp := fun f : G → ℂ => (∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) ∧
        ∀ j x, MeasureTheory.Integrable (fun y => f (u j y*x)) (μ j) ∧
          (∫ y, f (u j y*x) ∂(μ j)) = 0
      let cyc := fun f => Submodule.span ℂ (Set.range (fun g => tr g f))
      Continuous d → Γ ≤ d.ker → IsCompact (K : Set G) → IsOpen (K : Set G) →
      (∀ j y, d (u j y) = 1) → (∀ i l, d (a i l) = m i) →
      (∀ i, ev i (ρ (fr i)) = (b (m i) : ℂ) * s i) →
      ∀ (V : Submodule ℂ (G → ℂ)) (T : I → Module.End ℂ (G → ℂ))
        (P : (G → ℂ) →ₛₗ[starRingEnd ℂ] Module.Dual ℂ (G → ℂ)),
      (∀ f ∈ V, cusp f ∧ fixed Ξ f ∧ (∀ g, tr g f ∈ V) ∧
        ∃ L : Subgroup G, IsOpen (L : Set G) ∧ IsCompact (L : Set G) ∧ fixed L f) →
      (∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
        ∃ B : Finset G, ∀ f ∈ V, fixed L f → ∀ g, f g ≠ 0 →
          ∃ (γ : ↥Γ) (x : G), x ∈ B ∧ ∃ (z : ↥Ξ) (l : ↥L), g = γ.val * x * z.val * l.val) →
      (∀ f ∈ V, f ≠ 0 → 0 < (P f f).re) →
      (∀ f ∈ V, ∀ h ∈ V, P f h = star (P h f) ∧ ∀ g, P (tr g f) (tr g h) = P f h) →
      (∀ i f, T i f = ∑ l, tr (a i l) f) →
      (∀ i, ∀ f ∈ V, fixed K f → fixed K (T i f) ∧ ∀ j, T i (T j f) = T j (T i f)) →
      (M = D → ∀ S : Finset I, ∃ f ∈ V, f ≠ 0 ∧ fixed K f ∧
        ∀ i ∈ S, ∃ e : ℕ, ((T i - s i • (1 : Module.End ℂ (G → ℂ))) ^ e) f = 0) →
      M = D ∧ ∃ (V₀ A : Submodule ℂ (G → ℂ)) (f : G → ℂ) (e : V₀ ≃ₗ[ℂ] A),
        V₀ ≤ V ∧ f ∈ V₀ ∧ f ≠ 0 ∧ fixed K f ∧ (∀ i, T i f = s i • f) ∧
        (∀ h ∈ V₀, h ≠ 0 → cyc h = V₀) ∧
        (∀ x g, (e x).val g = (b (d g) : ℂ) * x.val g) ∧
        (∀ h ∈ A, cusp h ∧ (∀ g, tr g h ∈ A) ∧ IsLocallyConstant (fun g => tr g h)) ∧
        (∀ h ∈ A, h ≠ 0 → cyc h = A) ∧
        (∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
          ∃ B : Submodule ℂ (G → ℂ), FiniteDimensional ℂ B ∧
            ∀ h, Iff (h ∈ B) (h ∈ A ∧ fixed L h)) ∧
        ∃ h ∈ A, h ≠ 0 ∧ fixed K h ∧ ∀ i, T i h = ev i (ρ (fr i)) • h) := by
  classical
  intro k H W _ _ _ _ ρ D Z r ι C M hZ hZC hCfin hι hgen G Λ J I _ _ _ _ _ _ _ _ Γ Ξ K d b Y _ μ u
    n a m s fr ev tr fixed cusp cyc hd hΓ hK hKo hu ha hev V T P hV hsupp hpos hherm hT hTc hex
  have hMD : M = D := (el_levi k H W ρ D Z r ι hZ hZC hCfin hι hgen).2.2
  refine ⟨hMD, ?_⟩
  let σ : Representation ℂ G (G → ℂ) :=
    { toFun := fun g => LinearMap.funLeft ℂ ℂ (fun x => x * g)
      map_one' := by
        apply LinearMap.ext
        intro f
        funext x
        change f (x * 1) = f x
        rw [mul_one]
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro f
        funext x
        change f (x * (g * h)) = f (x * g * h)
        rw [mul_assoc] }
  have hσ : ∀ g f, σ g f = tr g f := fun g f => rfl
  have hfd : ∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) → ∀ F : Submodule ℂ (G → ℂ),
      (∀ f, f ∈ F ↔ ∀ g ∈ L, σ g f = f) → FiniteDimensional ℂ ↥(V ⊓ F) := by
    intro L hL hLc F hF
    obtain ⟨B, hB⟩ := hsupp L hL hLc
    let R : ↥(V ⊓ F) →ₗ[ℂ] (B → ℂ) :=
      (LinearMap.funLeft ℂ ℂ (Subtype.val : B → G)).comp (V ⊓ F).subtype
    refine FiniteDimensional.of_injective R ?_
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    funext g
    by_contra hg
    have hfL := (hF f.val).1 f.2.2
    obtain ⟨γ, x, hx, z, l, e⟩ := hB f.val f.2.1 hfL g hg
    apply hg
    have h1 : f.val g = f.val x := by
      rw [e]
      have h2 : f.val (γ.val * x * z.val * l.val) = f.val (γ.val * x * z.val) :=
        congrFun (hfL l.val l.2) _
      have h3 : f.val (γ.val * x * z.val) = f.val (γ.val * x) :=
        congrFun ((hV f.val f.2.1).2.1 z.val z.2) _
      rw [h2, h3]
      exact (hV f.val f.2.1).1.1 γ.val γ.2 x
    rw [h1]
    exact congrFun hf ⟨x, hx⟩
  obtain ⟨F, hF⟩ := el_fix σ K
  haveI := hfd K hKo hK F hF
  have hself : ∀ f : G → ℂ, f ∈ Submodule.span ℂ (Set.range fun g => σ g f) := fun f =>
    Submodule.subset_span ⟨1, by simp⟩
  obtain ⟨f, hf, hf0, hfT, hirr⟩ := el_irr σ V F K hK hF P n a T s (fun f hf => (hV f hf).2.2.1)
    (fun f hf => by
      obtain ⟨L, hL, _, hfL⟩ := (hV f hf).2.2.2
      exact si_smooth σ f L hL hfL f (hself f))
    (fun f hf hn h => by
      have h1 := hpos f hf hn
      rw [h] at h1
      simp at h1)
    (fun f hf h hh => (hherm f hf h hh).1) (fun f hf h hh => (hherm f hf h hh).2) hT
    (fun i f hf => (hF _).2 (hTc i f hf.1 ((hF f).1 hf.2)).1)
    (fun i j f hf => (hTc i f hf.1 ((hF f).1 hf.2)).2 j)
    (fun S => by
      obtain ⟨f, h1, h2, h3, h4⟩ := hex hMD S
      exact ⟨f, ⟨h1, (hF f).2 h3⟩, h2, h4⟩)
  have hfK : ∀ g ∈ K, tr g f = f := (hF f).1 hf.2
  obtain ⟨V₀, hV₀⟩ : ∃ V₀, V₀ = Submodule.span ℂ (Set.range fun g => σ g f) := ⟨_, rfl⟩
  rw [← hV₀] at hirr
  have hfV₀ : f ∈ V₀ := by
    rw [hV₀]
    exact hself f
  have hle : V₀ ≤ V := by
    rw [hV₀]
    apply Submodule.span_le.2
    rintro _ ⟨g, rfl⟩
    exact (hV f hf.1).2.2.1 g
  have hst : ∀ x ∈ V₀, ∀ g, tr g x ∈ V₀ := by
    rw [hV₀]
    exact si_stab σ f
  obtain ⟨A, e, he, hA, hAirr, h₁, h₁A, h₁0, h₁K, h₁T⟩ := el_twist G Λ J I Γ d b V₀ K Y μ u n a m s
    hd hΓ hK hu ha (fun x hx => ⟨(hV x (hle hx)).1, hst x hx⟩) hirr f hfV₀ hf0 hfK
    (fun i => (hT i f).symm.trans (hfT i))
  have hback : ∀ h ∈ A, ∃ x ∈ V₀, ∀ g, h g = (b (d g) : ℂ) * x g := by
    intro h hh
    refine ⟨(e.symm ⟨h, hh⟩).val, (e.symm ⟨h, hh⟩).2, fun g => ?_⟩
    rw [← he, LinearEquiv.apply_symm_apply]
  have hfixe : ∀ L : Subgroup G, IsCompact (L : Set G) → ∀ h x : G → ℂ,
      (∀ g, h g = (b (d g) : ℂ) * x g) → ((∀ g ∈ L, tr g h = h) ↔ ∀ g ∈ L, tr g x = x) := by
    intro L hL h x hx
    have h1 := el_triv d hd L hL
    have h2 : ∀ g ∈ L, ∀ y, h (y * g) = (b (d y) : ℂ) * x (y * g) := by
      intro g hg y
      rw [hx, map_mul, h1 g hg, mul_one]
    constructor
    · intro h3 g hg
      funext y
      have h4 := congrFun (h3 g hg) y
      change h (y * g) = h y at h4
      rw [h2 g hg, hx y] at h4
      exact mul_left_cancel₀ (b (d y)).ne_zero h4
    · intro h3 g hg
      funext y
      change h (y * g) = h y
      rw [h2 g hg, hx y]
      exact congrArg _ (congrFun (h3 g hg) y)
  refine ⟨V₀, A, f, e, hle, hfV₀, hf0, hfK, hfT, hirr, he, ?_, hAirr, ?_, h₁, h₁A, h₁0, h₁K, ?_⟩
  · intro h hh
    refine ⟨(hA h hh).1, (hA h hh).2, ?_⟩
    obtain ⟨x, hx, hxe⟩ := hback h hh
    obtain ⟨L, hL, hLc, hxL⟩ := (hV x (hle hx)).2.2.2
    exact si_smooth σ h L hL ((hfixe L hLc h x hxe).2 hxL) h (hself h)
  · intro L hL hLc
    obtain ⟨F', hF'⟩ := el_fix σ L
    haveI := hfd L hL hLc F' hF'
    have h1 : A ⊓ F' ≤ (V ⊓ F').map (LinearMap.mulLeft ℂ (fun g => (b (d g) : ℂ))) := by
      rintro h ⟨hh, hhF⟩
      obtain ⟨x, hx, hxe⟩ := hback h hh
      exact ⟨x, ⟨hle hx, (hF' x).2 ((hfixe L hLc h x hxe).1 ((hF' h).1 hhF))⟩,
        funext fun g => (hxe g).symm⟩
    exact ⟨A ⊓ F', Submodule.finiteDimensional_of_le h1, fun h => and_congr_right fun _ => hF' h⟩
  · intro i
    rw [hT, hev]
    exact h₁T i
