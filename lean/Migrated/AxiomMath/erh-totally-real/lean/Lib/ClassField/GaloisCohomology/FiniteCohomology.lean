import Lib.ClassField.GaloisCohomology.ShapiroCorestriction

/-!
# Exact sequences and finite-group cohomology on `New.H2`

This file develops the algebraic group-cohomology tools on `New.DiscreteModule` and `New.H2` needed
for global fundamental classes in `H²(G, C_H)` (DKSW Thm 4.2(2)–(3), Tate's global class field
theory):

* `New.IsTrivialH1`: vanishing of continuous 1-cohomology (`∀ f ∈ Z¹(G, M), ∃ m, f g = g m - m`).
* `New.DiscreteModule.isTrivialH1_of_isShortExact` and `exact_mapH2_of_isShortExact`: the exact
  segments `H¹(N) = 0 ∧ Injective (H²(M) → H²(N)) → H¹(P) = 0` and
  `H²(M) → H²(N) → H²(P)` for a short exact sequence `0 → M → N → P → 0` over a discrete group.
* `New.DiscreteModule.fixedModule`, `infH2`, `infH2_injective_of_isTrivialH1`, and
  `exact_infH2_resH2_of_isTrivialH1`: the exact inflation-restriction sequence
  `0 → H²(Γ/U, M^U) → H²(Γ, M) → H²(U, M)` whenever `H¹(U, M) = 0`, for any compact group `Γ`
  and open normal subgroup `U` (in particular, any finite discrete group `G` and normal `N ⊴ G`).
* `New.DiscreteModule.cyclicClass_surjective_of_isCyclic`,
  `cyclicClass_eq_zero_iff_mem_norm_of_isCyclic`, and `card_H2_eq_card_quotient_norm_of_isCyclic`:
  the Tate periodicity isomorphism `M^G / N_G(M) ≃+ H²(G, M)` for a finite cyclic group `G`.
* `New.DiscreteModule.shapiroH2_surjective`, `shapiroH2Equiv`, and `isTrivialH1_funModule_iff`:
  full Shapiro isomorphisms in degrees 1 and 2 for a finite discrete group `G` and subgroup `H ≤ G`.
* `New.DiscreteModule.resH2_injective_on_pPower`: Sylow-restriction injectivity on `p`-power
  torsion in `H²(G, M)`.
-/

noncomputable section

namespace New

open Function Submodule QuotientGroup

/-! ### Vanishing of `H¹` and long exact sequence for discrete groups -/

/-- Vanishing of continuous 1-cohomology `H¹(G, M)`: every continuous 1-cocycle is a coboundary. -/
def IsTrivialH1 {R G M : Type*} [CommRing R] [Group G] [TopologicalSpace G]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    (ρ : Representation R G M) : Prop :=
  ∀ f : Z1 ρ, ∃ m : M, ∀ g : G, f.1 g = ρ g m - m

namespace DiscreteModule

private lemma H2_mk_eq_zero_iff {R G V : Type*} [CommRing R] [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module R V] [TopologicalSpace V] [DiscreteTopology V]
    {ρ : Representation R G V} (z : Z2 ρ) :
    (Submodule.Quotient.mk z : New.H2 ρ) = 0 ↔
      ∃ c : G → V, Continuous c ∧ ∀ g h : G, z.1 (g, h) = ρ g (c h) - c (g * h) + c g :=
  Submodule.Quotient.mk_eq_zero _

section ShortExact

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {M N P : DiscreteModule R G} {ι : M.Hom N} {π : N.Hom P}

/-- If `0 → M → N → P → 0` is a short exact sequence of `G`-modules over a discrete group `G`,
`H¹(G, N) = 0`, and `H²(G, M) → H²(G, N)` is injective, then `H¹(G, P) = 0`. -/
theorem isTrivialH1_of_isShortExact (h_ex : M.IsShortExact ι π)
    (hN : IsTrivialH1 N.ρ) (h_inj : Injective ι.mapH2) :
    IsTrivialH1 P.ρ := by
  obtain ⟨hι_inj, h_exact, hπ_surj⟩ := h_ex
  intro f
  choose lift hlift using fun g : G ↦ hπ_surj (f.1 g)
  have h_mem_ker (g h : G) :
      π (N.ρ g (lift h) - lift (g * h) + lift g) = 0 := by
    rw [map_add, map_sub, π.isIntertwining, hlift, hlift, hlift, f.2.2 g h]
    abel
  choose d hd using fun p : G × G ↦ (h_exact _).1 (h_mem_ker p.1 p.2)
  have hd_mem : d ∈ Z2 M.ρ := by
    refine ⟨continuous_of_discreteTopology, fun g h k ↦ hι_inj ?_⟩
    simp only [map_add, map_sub, ι.isIntertwining, hd]
    rw [map_mul, mul_apply_eq_comp, mul_assoc]
    abel
  have h_map_zero : ι.mapH2 (Submodule.Quotient.mk ⟨d, hd_mem⟩) = 0 :=
    (H2_mk_eq_zero_iff _).2 ⟨lift, continuous_of_discreteTopology, fun g h ↦ hd (g, h)⟩
  have hd_zero : (Submodule.Quotient.mk ⟨d, hd_mem⟩ : M.H2) = 0 :=
    h_inj (h_map_zero.trans (map_zero _).symm)
  obtain ⟨b, -, hb⟩ := (H2_mk_eq_zero_iff _).1 hd_zero
  have hf_lift : (fun g : G ↦ lift g - ι (b g)) ∈ Z1 N.ρ := by
    refine ⟨continuous_of_discreteTopology, fun g h ↦ ?_⟩
    have h1 := hd (g, h)
    have hbh : d (g, h) = M.ρ g (b h) - b (g * h) + b g := hb g h
    rw [hbh, map_add, map_sub, ι.isIntertwining] at h1
    rw [map_sub]
    apply sub_eq_zero.1
    calc (lift (g * h) - ι (b (g * h))) - (lift g - ι (b g) + (N.ρ g (lift h) - N.ρ g (ι (b h))))
        = (N.ρ g (ι (b h)) - ι (b (g * h)) + ι (b g)) -
            (N.ρ g (lift h) - lift (g * h) + lift g) := by abel
      _ = 0 := sub_eq_zero.2 h1
  obtain ⟨n, hn⟩ := hN ⟨_, hf_lift⟩
  refine ⟨π n, fun g ↦ ?_⟩
  have hgn := congrArg π (hn g)
  rw [map_sub, hlift g, h_exact.apply_apply_eq_zero, sub_zero, map_sub, π.isIntertwining] at hgn
  exact hgn

/-- Exactness of `H²(G, M) → H²(G, N) → H²(G, P)` for a short exact sequence `0 → M → N → P → 0`
over a discrete group `G`. -/
theorem exact_mapH2_of_isShortExact (h_ex : M.IsShortExact ι π) :
    Exact ι.mapH2 π.mapH2 := by
  obtain ⟨hι_inj, h_exact, hπ_surj⟩ := h_ex
  intro α
  constructor
  · intro hα
    induction α using Submodule.Quotient.induction_on with | H z =>
    obtain ⟨c, -, hc⟩ := (H2_mk_eq_zero_iff _).1 hα
    choose lift hlift using fun g : G ↦ hπ_surj (c g)
    have h_ker (p : G × G) :
        π (z.1 p - (N.ρ p.1 (lift p.2) - lift (p.1 * p.2) + lift p.1)) = 0 := by
      rw [map_sub, map_add, map_sub, π.isIntertwining, hlift, hlift, hlift]
      exact sub_eq_zero.2 (hc p.1 p.2)
    choose d hd using fun p : G × G ↦ (h_exact _).1 (h_ker p)
    have hd_mem : d ∈ Z2 M.ρ := by
      refine ⟨continuous_of_discreteTopology, fun g h k ↦ hι_inj ?_⟩
      simp only [map_add, map_sub, ι.isIntertwining, hd]
      rw [z.2.2 g h k, map_mul, mul_apply_eq_comp, mul_assoc]
      abel
    refine ⟨Submodule.Quotient.mk ⟨d, hd_mem⟩, ?_⟩
    symm
    rw [← sub_eq_zero]
    refine (H2_mk_eq_zero_iff _).2 ⟨lift, continuous_of_discreteTopology, fun g h ↦ ?_⟩
    change z.1 (g, h) - ι (d (g, h)) = N.ρ g (lift h) - lift (g * h) + lift g
    rw [hd (g, h)]
    abel
  · rintro ⟨β, rfl⟩
    induction β using Submodule.Quotient.induction_on with | H z =>
    refine (H2_mk_eq_zero_iff _).2 ⟨0, continuous_zero, fun g h ↦ ?_⟩
    simpa using h_exact.apply_apply_eq_zero (z.1 (g, h))

end ShortExact

/-! ### Exact inflation-restriction sequence `0 → H²(Γ/U, M^U) → H²(Γ, M) → H²(U, M)` -/

section InflationRestriction

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (M : DiscreteModule R Γ) (U : OpenNormalSubgroup Γ)

/-- The invariants `M^U` as a discrete `Γ ⧸ U`-module over `R`. -/
def fixedModule : DiscreteModule R (Γ ⧸ U.toSubgroup) :=
  letI : DiscreteTopology (Γ ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology U.isOpen
  let act : Γ →* Module.End R (M.restrictTo U.toSubgroup).H0 :=
    { toFun := fun g : Γ ↦
        { toFun := fun m : (M.restrictTo U.toSubgroup).H0 ↦
            ⟨M.ρ g m.1, fun u : U.toSubgroup ↦ by
              have hu' : g⁻¹ * u.1 * g ∈ U.toSubgroup := U.isNormal'.conj_mem' u.1 u.2 g
              have h1 : M.ρ (g⁻¹ * u.1 * g) m.1 = m.1 := m.2 ⟨g⁻¹ * u.1 * g, hu'⟩
              change M.ρ u.1 (M.ρ g m.1) = M.ρ g m.1
              calc M.ρ u.1 (M.ρ g m.1)
                  = M.ρ (g * (g⁻¹ * u.1 * g)) m.1 := by
                      rw [← mul_apply_eq_comp, ← map_mul]
                      congr 1; group
                _ = M.ρ g (M.ρ (g⁻¹ * u.1 * g) m.1) := by rw [map_mul, mul_apply_eq_comp]
                _ = M.ρ g m.1 := congrArg (M.ρ g) h1⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
      map_one' := LinearMap.ext fun m ↦ Subtype.ext (by simp)
      map_mul' := fun g h ↦ LinearMap.ext fun m ↦ Subtype.ext (by simp [map_mul]) }
  DiscreteModule.of
    (QuotientGroup.lift U.toSubgroup act fun u hu ↦
      LinearMap.ext fun m ↦ Subtype.ext (m.2 ⟨u, hu⟩))
    continuous_of_discreteTopology

/-- The inflation map `H²(Γ/U, M^U) → H²(Γ, M)`. -/
def infH2 : (M.fixedModule U).H2 →ₗ[R] M.H2 :=
  letI : DiscreteTopology (Γ ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology U.isOpen
  pairMapH2
    ⟨QuotientGroup.mk' U.toSubgroup, continuous_quotient_mk'⟩
    (M.restrictTo U.toSubgroup).H0.subtype
    (fun _ _ ↦ rfl)

/-- For any 2-cocycle `f ∈ Z²(G, M)`, `f (1, h) = f (1, 1)`. -/
lemma Z2_one_left {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module R V]
    [TopologicalSpace V] [DiscreteTopology V] {ρ : Representation R G V} (f : Z2 ρ) (h : G) :
    f.1 (1, h) = f.1 (1, 1) := by
  have hc := f.2.2 1 1 h
  simp only [one_mul, map_one, one_apply_eq_self] at hc
  apply sub_eq_zero.1
  calc f.1 (1, h) - f.1 (1, 1)
      = (f.1 (1, h) - f.1 (1, 1) + f.1 (1, h)) - f.1 (1, h) := by abel
    _ = 0 := sub_eq_zero.2 hc.symm

/-- For any 2-cocycle `f ∈ Z²(G, M)`, `f (g, 1) = ρ g (f (1, 1))`. -/
lemma Z2_one_right {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module R V]
    [TopologicalSpace V] [DiscreteTopology V] {ρ : Representation R G V} (f : Z2 ρ) (g : G) :
    f.1 (g, 1) = ρ g (f.1 (1, 1)) := by
  have hc := f.2.2 g 1 1
  simp only [mul_one, sub_self, zero_add] at hc
  exact hc

/-- **Inflation is injective** whenever `H¹(U, M) = 0`. -/
theorem infH2_injective_of_isTrivialH1 (hH1 : IsTrivialH1 (M.restrictTo U.toSubgroup).ρ) :
    Injective (M.infH2 U) := by
  have : DiscreteTopology (Γ ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology U.isOpen
  rw [injective_iff_map_eq_zero]
  intro α hα
  induction α using Submodule.Quotient.induction_on with | H f =>
  obtain ⟨c, hc_cont, hc⟩ := (H2_mk_eq_zero_iff _).1 hα
  let a₀ : (M.restrictTo U.toSubgroup).H0 := f.1 (1, 1)
  have hf_z1 : (fun u : U.toSubgroup ↦ c u.1 - a₀.1) ∈ Z1 (M.restrictTo U.toSubgroup).ρ := by
    refine ⟨(hc_cont.comp continuous_subtype_val).sub continuous_const, fun u v ↦ ?_⟩
    have h1 := hc u.1 v.1
    have hq : ((u.1 : Γ) : Γ ⧸ U.toSubgroup) = 1 := (QuotientGroup.eq_one_iff _).2 u.2
    have hq' : ((v.1 : Γ) : Γ ⧸ U.toSubgroup) = 1 := (QuotientGroup.eq_one_iff _).2 v.2
    change (f.1 (((u.1 : Γ) : Γ ⧸ U.toSubgroup), ((v.1 : Γ) : Γ ⧸ U.toSubgroup))).1 =
      M.ρ u.1 (c v.1) - c (u.1 * v.1) + c u.1 at h1
    rw [hq, hq'] at h1
    change c (u.1 * v.1) - a₀.1 = (c u.1 - a₀.1) + M.ρ u.1 (c v.1 - a₀.1)
    have ha₀_inv : M.ρ u.1 a₀.1 = a₀.1 := a₀.2 u
    rw [map_sub, ha₀_inv]
    apply sub_eq_zero.1
    calc (c (u.1 * v.1) - a₀.1) - ((c u.1 - a₀.1) + (M.ρ u.1 (c v.1) - a₀.1))
        = a₀.1 - (M.ρ u.1 (c v.1) - c (u.1 * v.1) + c u.1) := by abel
      _ = 0 := sub_eq_zero.2 h1
  obtain ⟨m, hm⟩ := hH1 ⟨_, hf_z1⟩
  let e : Γ → M.V := fun g ↦ c g - (M.ρ g m - m)
  have he_cob (g h : Γ) :
      (f.1 (((g : Γ) : Γ ⧸ U.toSubgroup), ((h : Γ) : Γ ⧸ U.toSubgroup))).1 =
        M.ρ g (e h) - e (g * h) + e g := by
    have h1 := hc g h
    change (f.1 (((g : Γ) : Γ ⧸ U.toSubgroup), ((h : Γ) : Γ ⧸ U.toSubgroup))).1 =
      M.ρ g (c h) - c (g * h) + c g at h1
    rw [h1]
    simp only [e, map_sub, ← mul_apply_eq_comp, ← map_mul]
    abel
  have he_on_U (u : U.toSubgroup) : e u.1 = a₀.1 := by
    have h1 := hm u
    change c u.1 - a₀.1 = M.ρ u.1 m - m at h1
    dsimp only [e]
    rw [← h1]; abel
  have he_right_U (g : Γ) (u : U.toSubgroup) : e (g * u.1) = e g := by
    have h1 := he_cob g u.1
    have hq : ((u.1 : Γ) : Γ ⧸ U.toSubgroup) = 1 := (QuotientGroup.eq_one_iff _).2 u.2
    rw [hq, Z2_one_right f, he_on_U u] at h1
    change M.ρ g a₀.1 = M.ρ g a₀.1 - e (g * u.1) + e g at h1
    apply eq_of_sub_eq_zero
    calc e (g * u.1) - e g
        = M.ρ g a₀.1 - (M.ρ g a₀.1 - e (g * u.1) + e g) := by abel
      _ = 0 := sub_eq_zero.2 h1
  have he_inv_U (g : Γ) (u : U.toSubgroup) : M.ρ u.1 (e g) = e g := by
    have h1 := he_cob u.1 g
    have hq : ((u.1 : Γ) : Γ ⧸ U.toSubgroup) = 1 := (QuotientGroup.eq_one_iff _).2 u.2
    rw [hq, Z2_one_left f, he_on_U u] at h1
    have hu_conj : g⁻¹ * u.1 * g ∈ U.toSubgroup := U.isNormal'.conj_mem' u.1 u.2 g
    have h_ug : u.1 * g = g * (g⁻¹ * u.1 * g) := by group
    rw [h_ug, he_right_U g ⟨g⁻¹ * u.1 * g, hu_conj⟩] at h1
    change a₀.1 = M.ρ u.1 (e g) - e g + a₀.1 at h1
    apply eq_of_sub_eq_zero
    calc M.ρ u.1 (e g) - e g
        = (M.ρ u.1 (e g) - e g + a₀.1) - a₀.1 := by abel
      _ = 0 := sub_eq_zero.2 h1.symm
  let e_bar : Γ ⧸ U.toSubgroup → (M.restrictTo U.toSubgroup).H0 :=
    Quotient.lift (fun g : Γ ↦ ⟨e g, he_inv_U g⟩) (fun g₁ g₂ hrel ↦ Subtype.ext <| by
      change e g₁ = e g₂
      have hrel' : g₁⁻¹ * g₂ ∈ U.toSubgroup := (QuotientGroup.leftRel_apply.1 hrel)
      have hu : g₁ * (⟨g₁⁻¹ * g₂, hrel'⟩ : U.toSubgroup).1 = g₂ := by simp
      rw [← hu, he_right_U g₁ ⟨g₁⁻¹ * g₂, hrel'⟩])
  refine (H2_mk_eq_zero_iff _).2 ⟨e_bar, continuous_of_discreteTopology, fun x y ↦ ?_⟩
  induction x using QuotientGroup.induction_on with | H g =>
  induction y using QuotientGroup.induction_on with | H h =>
  apply Subtype.ext
  exact he_cob g h

/-- **Exact inflation-restriction sequence** `0 → H²(Γ/U, M^U) → H²(Γ, M) → H²(U, M)` for any
compact group `Γ` and open normal subgroup `U` with `H¹(U, M) = 0`. -/
theorem exact_infH2_resH2_of_isTrivialH1 [CompactSpace Γ]
    (hH1 : IsTrivialH1 (M.restrictTo U.toSubgroup).ρ) :
    Exact (M.infH2 U) (M.resH2 U.toSubgroup) := by
  have : DiscreteTopology (Γ ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology U.isOpen
  intro α
  constructor
  · intro hα
    induction α using Submodule.Quotient.induction_on with | H z =>
    obtain ⟨b, hb_cont, hb⟩ := (H2_mk_eq_zero_iff _).1 hα
    obtain ⟨s, hs_U, hs_mk, -⟩ := exists_coset_section U.toOpenSubgroup
    have hs_one : s 1 = 1 := hs_U 1 U.toSubgroup.one_mem
    have hs_cont : Continuous s := continuous_of_discreteTopology
    have h_u_mem (g : Γ) : (s (g : Γ ⧸ U.toSubgroup))⁻¹ * g ∈ U.toSubgroup := by
      have h1 : ((s (g : Γ ⧸ U.toSubgroup))⁻¹ * g : Γ) =
          (s (g : Γ ⧸ U.toSubgroup))⁻¹ * g := rfl
      have h2 := hs_mk (g : Γ ⧸ U.toSubgroup)
      change (((s (g : Γ ⧸ U.toSubgroup))⁻¹ * g : Γ) : Γ ⧸ U.toSubgroup) = 1 at h2
      exact (QuotientGroup.eq_one_iff _).1 h2
    let uFn : Γ → U.toSubgroup := fun g ↦ ⟨(s (g : Γ ⧸ U.toSubgroup))⁻¹ * g, h_u_mem g⟩
    have hu_cont : Continuous uFn := by
      refine Continuous.subtype_mk ?_ _
      exact ((hs_cont.comp continuous_quotient_mk').inv).mul continuous_id
    have hu_on_U (u : U.toSubgroup) : uFn u.1 = u := by
      apply Subtype.ext
      have hq : ((u.1 : Γ) : Γ ⧸ U.toSubgroup) = 1 := (QuotientGroup.eq_one_iff _).2 u.2
      simp [uFn, hq, hs_one]
    -- Step 1: adjust `z` by `c₁ g = b (uFn g)` so `z₁` vanishes on `U × U`.
    let c₁ : Γ → M.V := fun g ↦ b (uFn g)
    have hc₁_cont : Continuous c₁ := hb_cont.comp hu_cont
    let z₁_fun : Γ × Γ → M.V := fun p ↦ z.1 p - (M.ρ p.1 (c₁ p.2) - c₁ (p.1 * p.2) + c₁ p.1)
    have hz₁_mem : z₁_fun ∈ Z2 M.ρ := by
      refine ⟨z.2.1.sub (by fun_prop), fun g h k ↦ ?_⟩
      dsimp only [z₁_fun]
      rw [z.2.2 g h k]
      simp only [map_sub, map_add, ← mul_apply_eq_comp, ← map_mul, mul_assoc]
      abel
    let z₁ : Z2 M.ρ := ⟨z₁_fun, hz₁_mem⟩
    have hz₁_on_U (u v : U.toSubgroup) : z₁.1 (u.1, v.1) = 0 := by
      change z.1 (u.1, v.1) - (M.ρ u.1 (b (uFn v.1)) - b (uFn (u.1 * v.1)) + b (uFn u.1)) = 0
      rw [hu_on_U u, hu_on_U v, show uFn (u.1 * v.1) = u * v from hu_on_U (u * v)]
      exact sub_eq_zero.2 (hb u v)
    have hz₁_11 : z₁.1 (1, 1) = 0 := hz₁_on_U 1 1
    -- Step 2: adjust `z₁` by `c₂ g = -z₁ (s (g U), uFn g)` so `z₂ (g, v) = 0` for all `g, v ∈ U`.
    let c₂ : Γ → M.V := fun g ↦ -z₁.1 (s (g : Γ ⧸ U.toSubgroup), (uFn g).1)
    have hc₂_cont : Continuous c₂ :=
      (z₁.2.1.comp ((hs_cont.comp continuous_quotient_mk').prodMk
        (continuous_subtype_val.comp hu_cont))).neg
    let z₂_fun : Γ × Γ → M.V := fun p ↦ z₁.1 p - (M.ρ p.1 (c₂ p.2) - c₂ (p.1 * p.2) + c₂ p.1)
    have hz₂_mem : z₂_fun ∈ Z2 M.ρ := by
      refine ⟨z₁.2.1.sub (by fun_prop), fun g h k ↦ ?_⟩
      dsimp only [z₂_fun]
      rw [z₁.2.2 g h k]
      simp only [map_sub, map_add, ← mul_apply_eq_comp, ← map_mul, mul_assoc]
      abel
    let z₂ : Z2 M.ρ := ⟨z₂_fun, hz₂_mem⟩
    have hc₂_on_U (v : U.toSubgroup) : c₂ v.1 = 0 := by
      have hq : ((v.1 : Γ) : Γ ⧸ U.toSubgroup) = 1 := (QuotientGroup.eq_one_iff _).2 v.2
      simp only [c₂, hq, hs_one, hu_on_U v]
      rw [Z2_one_left z₁, hz₁_11, neg_zero]
    have hz₂_right_U (g : Γ) (v : U.toSubgroup) : z₂.1 (g, v.1) = 0 := by
      have hq_gv : ((g * v.1 : Γ) : Γ ⧸ U.toSubgroup) = (g : Γ ⧸ U.toSubgroup) := by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 v.2, mul_one]
      have hu_gv : (uFn (g * v.1)).1 = (uFn g).1 * v.1 := by
        simp only [uFn, hq_gv, mul_assoc]
      have h_coc := z₁.2.2 (s (g : Γ ⧸ U.toSubgroup)) (uFn g).1 v.1
      have h_sg : s (g : Γ ⧸ U.toSubgroup) * (uFn g).1 = g := by simp [uFn]
      rw [h_sg, hz₁_on_U (uFn g) v, map_zero, add_zero] at h_coc
      change z₁.1 (g, v.1) - (M.ρ g (c₂ v.1) - c₂ (g * v.1) + c₂ g) = 0
      rw [hc₂_on_U v, map_zero, zero_sub]
      simp only [c₂, hq_gv, hu_gv, h_coc]
      abel
    have hz₂_right_inv (g h : Γ) (v : U.toSubgroup) : z₂.1 (g, h * v.1) = z₂.1 (g, h) := by
      have h_coc := z₂.2.2 g h v.1
      rw [hz₂_right_U (g * h) v, hz₂_right_U h v, map_zero, add_zero] at h_coc
      exact sub_eq_zero.1 h_coc.symm
    -- Step 3: for each coset `x : Γ ⧸ U`, `u ↦ z₂ (u, s x)` is a 1-cocycle on `U`, hence a coboundary.
    have hz₂_Z1 (x : Γ ⧸ U.toSubgroup) :
        (fun u : U.toSubgroup ↦ z₂.1 (u.1, s x)) ∈ Z1 (M.restrictTo U.toSubgroup).ρ := by
      refine ⟨z₂.2.1.comp (continuous_subtype_val.prodMk continuous_const), fun u v ↦ ?_⟩
      have h_coc := z₂.2.2 u.1 v.1 (s x)
      have hv_conj : (s x)⁻¹ * v.1 * s x ∈ U.toSubgroup :=
        U.isNormal'.conj_mem' v.1 v.2 (s x)
      have h_vs : v.1 * s x = s x * ((s x)⁻¹ * v.1 * s x) := by group
      rw [h_vs, hz₂_right_inv u.1 (s x) ⟨_, hv_conj⟩, hz₂_right_U u.1 v, sub_zero] at h_coc
      exact h_coc
    have hm_ex (x : Γ ⧸ U.toSubgroup) :
        ∃ m : M.V, (x = 1 → m = 0) ∧ ∀ u : U.toSubgroup, z₂.1 (u.1, s x) = M.ρ u.1 m - m := by
      by_cases hx : x = 1
      · refine ⟨0, fun _ ↦ rfl, fun u ↦ ?_⟩
        rw [hx, hs_one, map_zero, sub_zero]
        exact hz₂_right_U u.1 1
      · obtain ⟨m, hm⟩ := hH1 ⟨_, hz₂_Z1 x⟩
        exact ⟨m, fun h ↦ absurd h hx, hm⟩
    choose m hm_one hm using hm_ex
    let c₃ : Γ → M.V := fun g ↦ m (g : Γ ⧸ U.toSubgroup)
    have hc₃_cont : Continuous c₃ := continuous_of_discreteTopology.comp continuous_quotient_mk'
    let z₃_fun : Γ × Γ → M.V := fun p ↦ z₂.1 p - (M.ρ p.1 (c₃ p.2) - c₃ (p.1 * p.2) + c₃ p.1)
    have hz₃_mem : z₃_fun ∈ Z2 M.ρ := by
      refine ⟨z₂.2.1.sub (by fun_prop), fun g h k ↦ ?_⟩
      dsimp only [z₃_fun]
      rw [z₂.2.2 g h k]
      simp only [map_sub, map_add, ← mul_apply_eq_comp, ← map_mul, mul_assoc]
      abel
    let z₃ : Z2 M.ρ := ⟨z₃_fun, hz₃_mem⟩
    have hz₃_right_U (g : Γ) (v : U.toSubgroup) : z₃.1 (g, v.1) = 0 := by
      have hq_v : ((v.1 : Γ) : Γ ⧸ U.toSubgroup) = 1 := (QuotientGroup.eq_one_iff _).2 v.2
      have hq_gv : ((g * v.1 : Γ) : Γ ⧸ U.toSubgroup) = (g : Γ ⧸ U.toSubgroup) := by
        rw [QuotientGroup.mk_mul, hq_v, mul_one]
      change z₂.1 (g, v.1) - (M.ρ g (c₃ v.1) - c₃ (g * v.1) + c₃ g) = 0
      simp only [c₃, hq_v, hq_gv, hm_one 1 rfl, map_zero, hz₂_right_U g v]
      abel
    have hz₃_left_U (u : U.toSubgroup) (g : Γ) : z₃.1 (u.1, g) = 0 := by
      have hq_u : ((u.1 : Γ) : Γ ⧸ U.toSubgroup) = 1 := (QuotientGroup.eq_one_iff _).2 u.2
      have hq_ug : ((u.1 * g : Γ) : Γ ⧸ U.toSubgroup) = (g : Γ ⧸ U.toSubgroup) := by
        rw [QuotientGroup.mk_mul, hq_u, one_mul]
      have h_sg : g = s (g : Γ ⧸ U.toSubgroup) * (uFn g).1 := by simp [uFn]
      change z₂.1 (u.1, g) - (M.ρ u.1 (c₃ g) - c₃ (u.1 * g) + c₃ u.1) = 0
      rw [h_sg, hz₂_right_inv u.1 (s (g : Γ ⧸ U.toSubgroup)) (uFn g), ← h_sg]
      simp only [c₃, hq_u, hq_ug, hm_one 1 rfl, add_zero, hm (g : Γ ⧸ U.toSubgroup) u, sub_self]
    have hz₃_right_inv (g h : Γ) (v : U.toSubgroup) : z₃.1 (g, h * v.1) = z₃.1 (g, h) := by
      have h_coc := z₃.2.2 g h v.1
      rw [hz₃_right_U (g * h) v, hz₃_right_U h v, map_zero, add_zero] at h_coc
      exact sub_eq_zero.1 h_coc.symm
    have hz₃_left_inv (g h : Γ) (u : U.toSubgroup) : z₃.1 (g * u.1, h) = z₃.1 (g, h) := by
      have h_coc := z₃.2.2 g u.1 h
      have hu_conj : h⁻¹ * u.1 * h ∈ U.toSubgroup := U.isNormal'.conj_mem' u.1 u.2 h
      have h_uh : u.1 * h = h * (h⁻¹ * u.1 * h) := by group
      rw [h_uh, hz₃_right_inv g h ⟨_, hu_conj⟩, hz₃_right_U g u, hz₃_left_U u h,
        map_zero, sub_zero, add_zero] at h_coc
      exact h_coc
    have hz₃_U_fixed (g h : Γ) (u : U.toSubgroup) : M.ρ u.1 (z₃.1 (g, h)) = z₃.1 (g, h) := by
      have h_coc := z₃.2.2 u.1 g h
      rw [hz₃_left_U u (g * h), hz₃_left_U u g, sub_zero, zero_add] at h_coc
      have hu_conj : g⁻¹ * u.1 * g ∈ U.toSubgroup := U.isNormal'.conj_mem' u.1 u.2 g
      have h_ug : u.1 * g = g * (g⁻¹ * u.1 * g) := by group
      rw [← h_coc, h_ug, hz₃_left_inv g h ⟨_, hu_conj⟩]
    let f_fun : (Γ ⧸ U.toSubgroup) × (Γ ⧸ U.toSubgroup) → (M.restrictTo U.toSubgroup).H0 :=
      fun p ↦ ⟨z₃.1 (s p.1, s p.2), hz₃_U_fixed (s p.1) (s p.2)⟩
    have hf_apply (g h : Γ) :
        (f_fun ((g : Γ ⧸ U.toSubgroup), (h : Γ ⧸ U.toSubgroup))).1 = z₃.1 (g, h) := by
      dsimp only [f_fun]
      have hg : g = s (g : Γ ⧸ U.toSubgroup) * (uFn g).1 := by simp [uFn]
      have hh : h = s (h : Γ ⧸ U.toSubgroup) * (uFn h).1 := by simp [uFn]
      conv_rhs => rw [hg, hh]
      rw [hz₃_left_inv, hz₃_right_inv]
    have hf_mem : f_fun ∈ Z2 (M.fixedModule U).ρ := by
      refine ⟨continuous_of_discreteTopology, fun x y w ↦ ?_⟩
      induction x using QuotientGroup.induction_on with | H g =>
      induction y using QuotientGroup.induction_on with | H h =>
      induction w using QuotientGroup.induction_on with | H k =>
      apply Subtype.ext
      change (f_fun (((g * h : Γ) : Γ ⧸ U.toSubgroup), (k : Γ ⧸ U.toSubgroup))).1 =
        (f_fun ((g : Γ ⧸ U.toSubgroup), ((h * k : Γ) : Γ ⧸ U.toSubgroup))).1 -
          (f_fun ((g : Γ ⧸ U.toSubgroup), (h : Γ ⧸ U.toSubgroup))).1 +
          M.ρ g (f_fun ((h : Γ ⧸ U.toSubgroup), (k : Γ ⧸ U.toSubgroup))).1
      rw [hf_apply, hf_apply, hf_apply, hf_apply]
      exact z₃.2.2 g h k
    refine ⟨Submodule.Quotient.mk ⟨f_fun, hf_mem⟩, ?_⟩
    symm
    rw [← sub_eq_zero]
    refine (H2_mk_eq_zero_iff _).2 ⟨fun g ↦ c₁ g + c₂ g + c₃ g, by fun_prop, fun g h ↦ ?_⟩
    change z.1 (g, h) - (f_fun ((g : Γ ⧸ U.toSubgroup), (h : Γ ⧸ U.toSubgroup))).1 =
      M.ρ g (c₁ h + c₂ h + c₃ h) - (c₁ (g * h) + c₂ (g * h) + c₃ (g * h)) + (c₁ g + c₂ g + c₃ g)
    rw [hf_apply]
    simp only [z₃, z₃_fun, z₂, z₂_fun, z₁, z₁_fun, map_add]
    abel
  · rintro ⟨β, rfl⟩
    induction β using Submodule.Quotient.induction_on with | H f =>
    refine (H2_mk_eq_zero_iff _).2 ⟨fun _ ↦ (f.1 (1, 1)).1, continuous_const, fun u v ↦ ?_⟩
    have hq_u : ((u.1 : Γ) : Γ ⧸ U.toSubgroup) = 1 := (QuotientGroup.eq_one_iff _).2 u.2
    have hq_v : ((v.1 : Γ) : Γ ⧸ U.toSubgroup) = 1 := (QuotientGroup.eq_one_iff _).2 v.2
    change (f.1 (((u.1 : Γ) : Γ ⧸ U.toSubgroup), ((v.1 : Γ) : Γ ⧸ U.toSubgroup))).1 =
      M.ρ u.1 (f.1 (1, 1)).1 - (f.1 (1, 1)).1 + (f.1 (1, 1)).1
    have hf_inv : M.ρ u.1 (f.1 (1, 1)).1 = (f.1 (1, 1)).1 := (f.1 (1, 1)).2 u
    rw [hq_u, hq_v, hf_inv]
    abel

end InflationRestriction

/-! ### Finite cyclic groups: `H²(G, M) ≃ M^G / N_G(M)` -/

section CyclicH2

variable {G V : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] (ρ : Representation ℤ G V)

/-- The norm endomorphism `m ↦ ∑ g : G, g • m` on a `ℤ`-representation `ρ`, landing in `V^G`. -/
def normHomRep : V →ₗ[ℤ] ρ.invariants where
  toFun m := ⟨∑ g : G, ρ g m, fun h ↦ by
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
    simp [map_mul]⟩
  map_add' _ _ := Subtype.ext (by simp [Finset.sum_add_distrib])
  map_smul' _ _ := Subtype.ext (by simp [Finset.smul_sum])

omit [TopologicalSpace G] [DiscreteTopology G] in
private lemma orderOf_eq_card_of_zpowers {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    orderOf σ = Fintype.card G := by
  have htop : Subgroup.zpowers σ = ⊤ := eq_top_iff.2 fun g _ ↦ hσ g
  rw [← Nat.card_zpowers, htop]
  exact Nat.card_coe_set_eq Set.univ |>.trans (by simp [Nat.card_eq_fintype_card])

/-- A faithful `ℚ/ℤ`-character of a finite cyclic group `G` sending a chosen generator `σ`
to `1 / |G|`. -/
def generatorChar {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) : QZChar G :=
  letI : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  have hord : orderOf σ = Fintype.card G := orderOf_eq_card_of_zpowers hσ
  let expInt (g : G) : ℤ := Classical.choose (Subgroup.mem_zpowers_iff.1 (hσ g))
  have hexp (g : G) : σ ^ expInt g = g := Classical.choose_spec (Subgroup.mem_zpowers_iff.1 (hσ g))
  let f : G →* Multiplicative QZ :=
    { toFun := fun g ↦ Multiplicative.ofAdd (QZ.ofZMod (Fintype.card G) (expInt g : ZMod (Fintype.card G)))
      map_one' := by
        have hdvd : (Fintype.card G : ℤ) ∣ expInt 1 := by
          rw [← hord]
          exact orderOf_dvd_iff_zpow_eq_one.2 (hexp 1)
        have hz : (expInt 1 : ZMod (Fintype.card G)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
        simp [hz]
      map_mul' := fun g₁ g₂ ↦ by
        have hdiff : σ ^ (expInt (g₁ * g₂) - (expInt g₁ + expInt g₂)) = 1 := by
          rw [zpow_sub, zpow_add, hexp g₁, hexp g₂, hexp (g₁ * g₂), mul_inv_cancel]
        have hdvd : (Fintype.card G : ℤ) ∣ expInt (g₁ * g₂) - (expInt g₁ + expInt g₂) := by
          rw [← hord]; exact orderOf_dvd_iff_zpow_eq_one.2 hdiff
        have heq : (expInt (g₁ * g₂) : ZMod (Fintype.card G)) =
            (expInt g₁ : ZMod (Fintype.card G)) + (expInt g₂ : ZMod (Fintype.card G)) := by
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
          push_cast at hz
          exact sub_eq_zero.1 hz
        change Multiplicative.ofAdd (QZ.ofZMod (Fintype.card G) (expInt (g₁ * g₂) : ZMod (Fintype.card G))) =
          Multiplicative.ofAdd (QZ.ofZMod (Fintype.card G) (expInt g₁ : ZMod (Fintype.card G))) *
          Multiplicative.ofAdd (QZ.ofZMod (Fintype.card G) (expInt g₂ : ZMod (Fintype.card G)))
        rw [heq, map_add, ofAdd_add] }
  ⟨fun g ↦ (f g).toAdd, continuous_of_discreteTopology, fun g h ↦ by
    change (f (g * h)).toAdd = (f g).toAdd + (f h).toAdd
    rw [map_mul, toAdd_mul]⟩

lemma generatorChar_pow {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) (k : ℕ) :
    (generatorChar hσ).1 (σ ^ k) = QZ.ofZMod (Fintype.card G) (k : ZMod (Fintype.card G)) := by
  have hord : orderOf σ = Fintype.card G := orderOf_eq_card_of_zpowers hσ
  let m : ℤ := Classical.choose (Subgroup.mem_zpowers_iff.1 (hσ (σ ^ k)))
  have hm : σ ^ m = σ ^ k := Classical.choose_spec (Subgroup.mem_zpowers_iff.1 (hσ (σ ^ k)))
  have hdiff : σ ^ (m - (k : ℤ)) = 1 := by rw [zpow_sub, zpow_natCast, hm, mul_inv_cancel]
  have hdvd : (Fintype.card G : ℤ) ∣ m - (k : ℤ) := by
    rw [← hord]; exact orderOf_dvd_iff_zpow_eq_one.2 hdiff
  have heq : (m : ZMod (Fintype.card G)) = (k : ZMod (Fintype.card G)) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
    push_cast at hz; exact sub_eq_zero.1 hz
  change QZ.ofZMod (Fintype.card G) (m : ZMod (Fintype.card G)) = _
  rw [heq]

private lemma carry_ofZMod_nat {n a b : ℕ} (ha : a < n) (hb : b < n) :
    QZ.carry (QZ.ofZMod n (a : ZMod n)) (QZ.ofZMod n (b : ZMod n)) =
      if a + b < n then 0 else 1 := by
  have hn : 0 < n := (Nat.zero_le a).trans_lt ha
  have : NeZero n := ⟨hn.ne'⟩
  have hfrac (k : ℕ) (hk : k < n) :
      (QZ.ofZMod n (k : ZMod n)).fracRep = (k : ℚ) / n := by
    have hmk : QZ.ofZMod n (k : ZMod n) = QZ.mk ((k : ℚ) / n) := by
      rw [QZ.ofZMod_apply, ZMod.val_natCast_of_lt hk]
    rw [hmk, QZ.fracRep_mk]
    have h0 : (0 : ℚ) ≤ (k : ℚ) / n := by positivity
    have h1 : (k : ℚ) / n < 1 := (div_lt_one (Nat.cast_pos.2 hn)).2 (Nat.cast_lt.2 hk)
    exact Int.fract_eq_self.2 ⟨h0, h1⟩
  rw [QZ.carry, hfrac a ha, hfrac b hb, ← add_div]
  split_ifs with hab
  · have h0 : (0 : ℚ) ≤ ((a : ℚ) + b) / n := by positivity
    have h1 : ((a : ℚ) + b) / n < 1 :=
      (div_lt_one (Nat.cast_pos.2 hn)).2 (by exact_mod_cast hab)
    exact Int.floor_eq_zero_iff.2 ⟨h0, h1⟩
  · have hge : n ≤ a + b := Nat.not_lt.1 hab
    have h1 : (1 : ℚ) ≤ ((a : ℚ) + b) / n :=
      (one_le_div (Nat.cast_pos.2 hn)).2 (by exact_mod_cast hge)
    have h2 : ((a : ℚ) + b) / n < 2 := by
      rw [div_lt_iff₀ (Nat.cast_pos.2 hn)]
      have : a + b < 2 * n := by omega
      exact_mod_cast this
    exact Int.floor_eq_iff.2 ⟨by norm_num; exact h1, by norm_num; exact h2⟩

/-- **Surjectivity of `cyclicClass` for finite cyclic `G`:** every class in `H²(G, V)` is a
cyclic symbol `(χ, w)` for some `w ∈ V^G`. -/
theorem cyclicClass_surjective_of_isCyclic {σ : G} (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    Surjective (cyclicClass ρ (generatorChar hσ)) := by
  set n := Fintype.card G
  have hn : 0 < n := Fintype.card_pos
  have hord : orderOf σ = n := orderOf_eq_card_of_zpowers hσ
  have hpow_n : σ ^ n = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
  have hex_nat (g : G) : ∃ k < n, σ ^ k = g := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hσ g)
    refine ⟨(m % (n : ℤ)).toNat, ?_, ?_⟩
    · have h1 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by positivity)
      have h2 : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by positivity)
      omega
    · have h1 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by positivity)
      rw [← zpow_natCast, Int.toNat_of_nonneg h1]
      have hdiv : (orderOf σ : ℤ) ∣ m - m % (n : ℤ) := by
        rw [hord]
        refine ⟨m / (n : ℤ), ?_⟩
        linarith [Int.emod_add_mul_ediv m (n : ℤ)]
      have hdiff : σ ^ (m - m % (n : ℤ)) = 1 := orderOf_dvd_iff_zpow_eq_one.1 hdiv
      rw [zpow_sub] at hdiff
      rw [← hm]
      exact (eq_of_mul_inv_eq_one hdiff).symm
  let idx (g : G) : ℕ := Classical.choose (hex_nat g)
  have hidx_lt (g : G) : idx g < n := (Classical.choose_spec (hex_nat g)).1
  have hidx_pow (g : G) : σ ^ idx g = g := (Classical.choose_spec (hex_nat g)).2
  have hidx_pow_eq (k : ℕ) (hk : k < n) : idx (σ ^ k) = k := by
    have h1 : σ ^ idx (σ ^ k) = σ ^ k := hidx_pow (σ ^ k)
    have hlt := hidx_lt (σ ^ k)
    have h2 : idx (σ ^ k) % n = k % n := by
      have hmod : idx (σ ^ k) ≡ k [MOD orderOf σ] := pow_eq_pow_iff_modEq.1 h1
      rwa [hord] at hmod
    exact (Nat.mod_eq_of_lt hlt).symm.trans (h2.trans (Nat.mod_eq_of_lt hk))
  intro α
  induction α using Submodule.Quotient.induction_on with | H z =>
  let c₀ : G → V := fun _ ↦ z.1 (1, 1)
  let z₀_fun : G × G → V := fun p ↦ z.1 p - (ρ p.1 (c₀ p.2) - c₀ (p.1 * p.2) + c₀ p.1)
  have hz₀_mem : z₀_fun ∈ Z2 ρ := by
    refine ⟨continuous_of_discreteTopology, fun g h k ↦ ?_⟩
    dsimp only [z₀_fun]
    rw [z.2.2 g h k]
    simp only [map_sub, map_add, ← mul_apply_eq_comp, ← map_mul, mul_assoc]
    abel
  let z₀ : Z2 ρ := ⟨z₀_fun, hz₀_mem⟩
  have hz₀_11 : z₀.1 (1, 1) = 0 := by simp [z₀, z₀_fun, c₀]
  have hz₀_one_l (g : G) : z₀.1 (1, g) = 0 := (Z2_one_left z₀ g).trans hz₀_11
  have hz₀_one_r (g : G) : z₀.1 (g, 1) = 0 := (Z2_one_right z₀ g).trans (by rw [hz₀_11, map_zero])
  let R (k : ℕ) : V := ∑ j ∈ Finset.range k, z₀.1 (σ ^ j, σ)
  have hR_zero : R 0 = 0 := by simp [R]
  have hR_succ (k : ℕ) : R (k + 1) = R k + z₀.1 (σ ^ k, σ) := Finset.sum_range_succ _ k
  have hz₀_formula (a b : ℕ) :
      z₀.1 (σ ^ a, σ ^ b) = (R (a + b) - R a) - ρ (σ ^ a) (R b) := by
    induction b with
    | zero =>
      simp only [pow_zero, add_zero, hR_zero, sub_self, map_zero]
      exact hz₀_one_r (σ ^ a)
    | succ b ih =>
      have h_coc := z₀.2.2 (σ ^ a) (σ ^ b) σ
      rw [← pow_add, ← pow_succ] at h_coc
      rw [show a + (b + 1) = (a + b) + 1 by omega, hR_succ (a + b), hR_succ b, map_add]
      apply eq_of_sub_eq_zero
      calc z₀.1 (σ ^ a, σ ^ (b + 1)) - (R (a + b) + z₀.1 (σ ^ (a + b), σ) - R a - (ρ (σ ^ a) (R b) + ρ (σ ^ a) (z₀.1 (σ ^ b, σ))))
          = (z₀.1 (σ ^ a, σ ^ (b + 1)) - z₀.1 (σ ^ a, σ ^ b) + ρ (σ ^ a) (z₀.1 (σ ^ b, σ)) - z₀.1 (σ ^ (a + b), σ)) +
              (z₀.1 (σ ^ a, σ ^ b) - (R (a + b) - R a - ρ (σ ^ a) (R b))) := by abel
        _ = 0 + 0 := by rw [sub_eq_zero.2 h_coc.symm, sub_eq_zero.2 ih]
        _ = 0 := add_zero 0
  have hw_inv : ∀ g : G, ρ g (R n) = R n := by
    have h_step : ρ σ (R n) = R n := by
      have h1 := hz₀_formula 1 n
      rw [pow_one, hpow_n, hz₀_one_r σ] at h1
      have hR1 : R 1 = 0 := by rw [hR_succ, hR_zero, zero_add, pow_zero]; exact hz₀_one_l σ
      have hRn1 : R (1 + n) = R n := by
        rw [Nat.add_comm, hR_succ, hpow_n, hz₀_one_l σ, add_zero]
      rw [hR1, hRn1, sub_zero] at h1
      exact (sub_eq_zero.1 h1.symm).symm
    intro g
    rw [← hidx_pow g]
    induction idx g with
    | zero => simp
    | succ k ih => rw [pow_succ', map_mul, mul_apply_eq_comp, ih, h_step]
  let w : ρ.invariants := ⟨R n, hw_inv⟩
  have hR_add_n (k : ℕ) : R (n + k) = R n + R k := by
    induction k with
    | zero => simp [hR_zero]
    | succ k ih =>
      rw [Nat.add_succ, hR_succ, hR_succ, ih, pow_add, hpow_n, one_mul, add_assoc]
  refine ⟨w, ?_⟩
  symm
  rw [← sub_eq_zero]
  refine (H2_mk_eq_zero_iff _).2 ⟨fun g ↦ c₀ g - R (idx g), continuous_of_discreteTopology,
    fun g h ↦ ?_⟩
  set a := idx g
  set b := idx h
  have ha : a < n := hidx_lt g
  have hb : b < n := hidx_lt h
  have hga : σ ^ a = g := hidx_pow g
  have hhb : σ ^ b = h := hidx_pow h
  change z.1 (g, h) -
      QZ.carry ((generatorChar hσ).1 g) ((generatorChar hσ).1 h) • w.1 =
    ρ g (c₀ h - R b) - (c₀ (g * h) - R (idx (g * h))) + (c₀ g - R a)
  have h_carry : QZ.carry ((generatorChar hσ).1 g) ((generatorChar hσ).1 h) =
      if a + b < n then 0 else 1 := by
    rw [← hga, ← hhb, generatorChar_pow hσ a, generatorChar_pow hσ b]
    exact carry_ofZMod_nat ha hb
  have h_z_sub : z.1 (g, h) - (ρ g (c₀ h) - c₀ (g * h) + c₀ g) = z₀.1 (σ ^ a, σ ^ b) := by
    rw [hga, hhb]
  have h_idx_mul : R (a + b) = R (idx (g * h)) + (if a + b < n then (0 : ℤ) else 1) • R n := by
    rw [← hga, ← hhb, ← pow_add]
    split_ifs with hab
    · rw [hidx_pow_eq (a + b) hab, zero_smul, add_zero]
    · set k := a + b - n
      have hge : n ≤ a + b := Nat.not_lt.1 hab
      have hlt : k < n := by omega
      have hk_eq : a + b = n + k := by omega
      have hpow_eq : σ ^ (a + b) = σ ^ k := by
        rw [hk_eq, pow_add, hpow_n, one_mul]
      rw [hpow_eq, hidx_pow_eq k hlt, one_smul, hk_eq, hR_add_n]
      exact add_comm (R n) (R k)
  rw [h_carry, map_sub]
  have h_form : z₀.1 (σ ^ a, σ ^ b) = R (a + b) - R a - ρ g (R b) := by
    simpa [hga] using hz₀_formula a b
  apply eq_of_sub_eq_zero
  calc (z.1 (g, h) - (if a + b < n then (0 : ℤ) else 1) • R n) -
        (ρ g (c₀ h) - ρ g (R b) - (c₀ (g * h) - R (idx (g * h))) + (c₀ g - R a))
      = (z.1 (g, h) - (ρ g (c₀ h) - c₀ (g * h) + c₀ g) - z₀.1 (σ ^ a, σ ^ b)) +
        (z₀.1 (σ ^ a, σ ^ b) - (R (a + b) - R a - ρ g (R b))) +
        (R (a + b) - (R (idx (g * h)) + (if a + b < n then (0 : ℤ) else 1) • R n)) := by abel
    _ = 0 + 0 + 0 := by rw [sub_eq_zero.2 h_z_sub, sub_eq_zero.2 h_form, sub_eq_zero.2 h_idx_mul]
    _ = 0 := by simp

/-- **Kernel of `cyclicClass` for finite cyclic `G`:** `(χ, w) = 0` in `H²(G, V)` if and only if
`w` lies in the image of the norm `m ↦ ∑ g : G, g • m`. -/
theorem cyclicClass_eq_zero_iff_mem_norm_of_isCyclic {σ : G}
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) (w : ρ.invariants) :
    cyclicClass ρ (generatorChar hσ) w = 0 ↔ w ∈ (normHomRep ρ).range := by
  set n := Fintype.card G
  have hord : orderOf σ = n := orderOf_eq_card_of_zpowers hσ
  have hpow_n : σ ^ n = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
  let eFin : Fin n ≃ G := Equiv.ofBijective (fun i : Fin n ↦ σ ^ i.val) <| by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j hij ↦ Fin.ext ?_, by simp [n]⟩
    have h2 : i.val % n = j.val % n := by
      have hmod : i.val ≡ j.val [MOD orderOf σ] := pow_eq_pow_iff_modEq.1 hij
      rwa [hord] at hmod
    exact (Nat.mod_eq_of_lt i.isLt).symm.trans (h2.trans (Nat.mod_eq_of_lt j.isLt))
  have hnorm_sum (m : V) : (normHomRep ρ m).1 = ∑ j ∈ Finset.range n, ρ (σ ^ j) m := by
    change ∑ g : G, ρ g m = _
    rw [← eFin.sum_comp]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ ρ (σ ^ j) m) n
  constructor
  · intro hzero
    obtain ⟨c, -, hc⟩ := (H2_mk_eq_zero_iff _).1 hzero
    by_cases hn1 : n = 1
    · refine ⟨w.1, Subtype.ext ?_⟩
      rw [hnorm_sum, hn1]
      simp
    · have hn : 0 < n := Fintype.card_pos
      have h1lt : 1 < n := by omega
      have hσ1 : (generatorChar hσ).1 σ = QZ.ofZMod (Fintype.card G) (1 : ZMod (Fintype.card G)) := by
        simpa using generatorChar_pow hσ 1
      have h_step' (j : ℕ) (hj : j < n) :
          (if j + 1 < n then (0 : ℤ) else 1) • w.1 =
            ρ (σ ^ j) (c σ) - c (σ ^ (j + 1)) + c (σ ^ j) := by
        have h1 := hc (σ ^ j) σ
        have hcarry : QZ.carry ((generatorChar hσ).1 (σ ^ j)) ((generatorChar hσ).1 σ) =
            if j + 1 < n then 0 else 1 := by
          rw [generatorChar_pow hσ j, hσ1]
          simpa using carry_ofZMod_nat hj h1lt
        change QZ.carry ((generatorChar hσ).1 (σ ^ j)) ((generatorChar hσ).1 σ) • w.1 =
          ρ (σ ^ j) (c σ) - c (σ ^ j * σ) + c (σ ^ j) at h1
        rw [hcarry, ← pow_succ] at h1
        exact h1
      refine ⟨c σ, Subtype.ext ?_⟩
      rw [hnorm_sum]
      have hsum : ∑ j ∈ Finset.range n, (if j + 1 < n then (0 : ℤ) else 1) • w.1 =
          ∑ j ∈ Finset.range n, (ρ (σ ^ j) (c σ) - c (σ ^ (j + 1)) + c (σ ^ j)) :=
        Finset.sum_congr rfl fun j hj ↦ h_step' j (Finset.mem_range.1 hj)
      have hlhs : ∑ j ∈ Finset.range n, (if j + 1 < n then (0 : ℤ) else 1) • w.1 = w.1 := by
        rw [Finset.sum_eq_single (n - 1)]
        · have : ¬(n - 1 + 1 < n) := by omega
          simp [this]
        · intro j hj hne
          have hjlt : j < n := Finset.mem_range.1 hj
          have : j + 1 < n := by omega
          simp [this]
        · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
      have hrhs : ∑ j ∈ Finset.range n, (ρ (σ ^ j) (c σ) - c (σ ^ (j + 1)) + c (σ ^ j)) =
          ∑ j ∈ Finset.range n, ρ (σ ^ j) (c σ) := by
        have htel : ∑ j ∈ Finset.range n, (c (σ ^ j) - c (σ ^ (j + 1))) =
            c (σ ^ 0) - c (σ ^ n) := Finset.sum_range_sub' (fun j ↦ c (σ ^ j)) n
        rw [pow_zero, hpow_n, sub_self] at htel
        have hsplit : ∑ j ∈ Finset.range n, (ρ (σ ^ j) (c σ) - c (σ ^ (j + 1)) + c (σ ^ j)) =
            (∑ j ∈ Finset.range n, ρ (σ ^ j) (c σ)) +
              ∑ j ∈ Finset.range n, (c (σ ^ j) - c (σ ^ (j + 1))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by abel
        rw [hsplit, htel, add_zero]
      rw [hlhs, hrhs] at hsum
      exact hsum.symm
  · rintro ⟨m, hm⟩
    have hw_eq : w.1 = ∑ j ∈ Finset.range n, ρ (σ ^ j) m := by
      rw [← hm, hnorm_sum]
    let c : G → V := fun g ↦ ∑ j ∈ Finset.range (eFin.symm g).val, ρ (σ ^ j) m
    refine (H2_mk_eq_zero_iff _).2 ⟨c, continuous_of_discreteTopology, fun g h ↦ ?_⟩
    set a := (eFin.symm g).val
    set b := (eFin.symm h).val
    have ha : a < n := (eFin.symm g).isLt
    have hb : b < n := (eFin.symm h).isLt
    have hga : σ ^ a = g := eFin.apply_symm_apply g
    have hhb : σ ^ b = h := eFin.apply_symm_apply h
    have hcarry : QZ.carry ((generatorChar hσ).1 g) ((generatorChar hσ).1 h) =
        if a + b < n then 0 else 1 := by
      rw [← hga, ← hhb, generatorChar_pow hσ a, generatorChar_pow hσ b]
      exact carry_ofZMod_nat ha hb
    have h_shift : ρ g (c h) + c g = ∑ j ∈ Finset.range (a + b), ρ (σ ^ j) m := by
      dsimp only [c]
      rw [Finset.sum_range_add, map_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hga, pow_add, map_mul, mul_apply_eq_comp]
    have h_split : ∑ j ∈ Finset.range (a + b), ρ (σ ^ j) m =
        c (g * h) + (if a + b < n then (0 : ℤ) else 1) • w.1 := by
      split_ifs with hab
      · rw [zero_smul, add_zero]
        have heq : eFin.symm (g * h) = ⟨a + b, hab⟩ := by
          apply eFin.injective
          simp [eFin, hga, hhb, pow_add]
        simp [c, heq]
      · rw [one_smul, hw_eq]
        set k := a + b - n
        have hlt : k < n := by omega
        have hk_eq : a + b = n + k := by omega
        have heq : eFin.symm (g * h) = ⟨k, hlt⟩ := by
          apply eFin.injective
          have hpow : σ ^ (a + b) = σ ^ k := by
            rw [hk_eq, pow_add, hpow_n, one_mul]
          simpa [eFin, hga, hhb, pow_add] using hpow
        simp only [c, heq]
        rw [hk_eq, Finset.sum_range_add, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add, hpow_n, one_mul]
    change QZ.carry ((generatorChar hσ).1 g) ((generatorChar hσ).1 h) • w.1 =
      ρ g (c h) - c (g * h) + c g
    rw [hcarry]
    apply eq_of_sub_eq_zero
    calc (if a + b < n then (0 : ℤ) else 1) • w.1 - (ρ g (c h) - c (g * h) + c g)
        = (c (g * h) + (if a + b < n then (0 : ℤ) else 1) • w.1) - (ρ g (c h) + c g) := by abel
      _ = 0 := sub_eq_zero.2 (h_split.symm.trans h_shift.symm)

/-- **Tate periodicity cardinality formula for finite cyclic `G`:**
`#H²(G, V) = #(V^G ⧸ N_G(V))`. -/
theorem card_H2_eq_card_quotient_norm_of_isCyclic {σ : G}
    (hσ : ∀ g : G, g ∈ Subgroup.zpowers σ) :
    Nat.card (New.H2 ρ) = Nat.card (ρ.invariants ⧸ (normHomRep ρ).range) := by
  let f : ρ.invariants →+ New.H2 ρ := cyclicClass ρ (generatorChar hσ)
  have hf_surj : Surjective f := cyclicClass_surjective_of_isCyclic ρ hσ
  have hf_ker : f.ker = (normHomRep ρ).range.toAddSubgroup := by
    ext w
    exact cyclicClass_eq_zero_iff_mem_norm_of_isCyclic ρ hσ w
  have e : (ρ.invariants ⧸ (normHomRep ρ).range) ≃+ New.H2 ρ :=
    (QuotientAddGroup.quotientAddEquivOfEq hf_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj)
  exact (Nat.card_congr e.toEquiv).symm

end CyclicH2

/-! ### Full Shapiro isomorphism for finite discrete groups -/

section FiniteShapiro

variable {R G : Type} [CommRing R] [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  (M : DiscreteModule R G) (H : Subgroup G)

/-- Full Shapiro lemma in degree 1 for a finite discrete group `G` and subgroup `H ≤ G`:
`H¹(G, Fun(G/H, M)) = 0 ↔ H¹(H, M) = 0`. -/
theorem isTrivialH1_funModule_iff :
    IsTrivialH1 (M.funModule H).ρ ↔ IsTrivialH1 (M.restrictTo H).ρ := by
  let U : OpenSubgroup G := ⟨H, isOpen_discrete _⟩
  constructor
  · intro hG f
    obtain ⟨s, hs_U, -, hs_coc⟩ := exists_coset_section U
    have hs_one : s ((1 : G) : G ⧸ H) = 1 := hs_U 1 H.one_mem
    let coc (g : G) (x : G ⧸ H) : H := ⟨(s x)⁻¹ * g * s (g⁻¹ • x), hs_coc x g⟩
    have hcoc_mul (g₁ g₂ : G) (x : G ⧸ H) :
        coc (g₁ * g₂) x = coc g₁ x * coc g₂ (g₁⁻¹ • x) := by
      apply Subtype.ext
      have hact : (g₁ * g₂)⁻¹ • x = g₂⁻¹ • (g₁⁻¹ • x) := by rw [mul_inv_rev, mul_smul]
      simp only [coc, Subgroup.coe_mul, hact]
      group
    have hcoc_one (u : H) : coc u.1 ((1 : G) : G ⧸ H) = u := by
      apply Subtype.ext
      have hact : u.1⁻¹ • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
        change ((u.1⁻¹ * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
        rw [mul_one, QuotientGroup.eq]
        simp
      simp [coc, hact, hs_one]
    let F_fun : G → (G ⧸ H → M.V) := fun g x ↦ M.ρ (s x) (f.1 (coc g x))
    have hF_mem : F_fun ∈ Z1 (M.funModule H).ρ := by
      refine ⟨continuous_of_discreteTopology, fun g₁ g₂ ↦ funext fun x ↦ ?_⟩
      change M.ρ (s x) (f.1 (coc (g₁ * g₂) x)) =
        M.ρ (s x) (f.1 (coc g₁ x)) + M.ρ g₁ (M.ρ (s (g₁⁻¹ • x)) (f.1 (coc g₂ (g₁⁻¹ • x))))
      rw [hcoc_mul, f.2.2, map_add]
      congr 1
      change M.ρ (s x) (M.ρ (coc g₁ x).1 _) = _
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      simp only [coc]; group
    obtain ⟨m, hm⟩ := hG ⟨F_fun, hF_mem⟩
    refine ⟨m ((1 : G) : G ⧸ H), fun u ↦ ?_⟩
    have h1 := congrFun (hm u.1) ((1 : G) : G ⧸ H)
    have hact : u.1⁻¹ • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
      change ((u.1⁻¹ * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
      rw [mul_one, QuotientGroup.eq]
      simp
    change f.1 u = M.ρ u.1 (m ((1 : G) : G ⧸ H)) - m ((1 : G) : G ⧸ H)
    simpa [F_fun, hcoc_one, hs_one, hact] using h1
  · intro hH F
    obtain ⟨m, hm⟩ := hH (M.shapiroZ1 U F)
    exact M.shapiro_H1 U F m hm

/-- **Surjectivity of Shapiro's map in degree 2** for a finite discrete group `G` and subgroup
`H ≤ G`. Combined with `shapiroH2_injective`, this gives the Shapiro isomorphism
`H²(G, Fun(G/H, M)) ≃ₗ[R] H²(H, M)`. -/
theorem shapiroH2_surjective :
    Surjective (M.shapiroH2 ⟨H, isOpen_discrete _⟩) := by
  let U : OpenSubgroup G := ⟨H, isOpen_discrete _⟩
  obtain ⟨s, hs_U, -, hs_coc⟩ := exists_coset_section U
  have hs_one : s ((1 : G) : G ⧸ H) = 1 := hs_U 1 H.one_mem
  let coc (g : G) (x : G ⧸ H) : H := ⟨(s x)⁻¹ * g * s (g⁻¹ • x), hs_coc x g⟩
  have hcoc_mul (g₁ g₂ : G) (x : G ⧸ H) :
      coc (g₁ * g₂) x = coc g₁ x * coc g₂ (g₁⁻¹ • x) := by
    apply Subtype.ext
    have hact : (g₁ * g₂)⁻¹ • x = g₂⁻¹ • (g₁⁻¹ • x) := by rw [mul_inv_rev, mul_smul]
    simp only [coc, Subgroup.coe_mul, hact]
    group
  have hcoc_one (u : H) : coc u.1 ((1 : G) : G ⧸ H) = u := by
    apply Subtype.ext
    have hact : u.1⁻¹ • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
      change ((u.1⁻¹ * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
      rw [mul_one, QuotientGroup.eq]
      simp
    simp [coc, hact, hs_one]
  intro α
  induction α using Submodule.Quotient.induction_on with | H f =>
  let F_fun : G × G → (G ⧸ H → M.V) :=
    fun p x ↦ M.ρ (s x) (f.1 (coc p.1 x, coc p.2 (p.1⁻¹ • x)))
  have hF_mem : F_fun ∈ Z2 (M.funModule H).ρ := by
    refine ⟨continuous_of_discreteTopology, fun g₁ g₂ g₃ ↦ funext fun x ↦ ?_⟩
    set a := coc g₁ x
    set b := coc g₂ (g₁⁻¹ • x)
    set c := coc g₃ (g₂⁻¹ • (g₁⁻¹ • x))
    have hact : (g₁ * g₂)⁻¹ • x = g₂⁻¹ • (g₁⁻¹ • x) := by rw [mul_inv_rev, mul_smul]
    change M.ρ (s x) (f.1 (coc (g₁ * g₂) x, coc g₃ ((g₁ * g₂)⁻¹ • x))) =
      M.ρ (s x) (f.1 (coc g₁ x, coc (g₂ * g₃) (g₁⁻¹ • x))) -
      M.ρ (s x) (f.1 (coc g₁ x, coc g₂ (g₁⁻¹ • x))) +
      M.ρ g₁ (M.ρ (s (g₁⁻¹ • x)) (f.1 (coc g₂ (g₁⁻¹ • x), coc g₃ (g₂⁻¹ • (g₁⁻¹ • x)))))
    rw [hact, hcoc_mul g₁ g₂ x, hcoc_mul g₂ g₃ (g₁⁻¹ • x)]
    change M.ρ (s x) (f.1 (a * b, c)) =
      M.ρ (s x) (f.1 (a, b * c)) - M.ρ (s x) (f.1 (a, b)) + M.ρ g₁ (M.ρ (s (g₁⁻¹ • x)) (f.1 (b, c)))
    rw [f.2.2 a b c, map_add, map_sub]
    congr 1
    change M.ρ (s x) (M.ρ a.1 _) = _
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
    congr 2
    simp only [a, coc]; group
  refine ⟨Submodule.Quotient.mk ⟨F_fun, hF_mem⟩, ?_⟩
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  funext ⟨u, v⟩
  have hact : u.1⁻¹ • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
    change ((u.1⁻¹ * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    rw [mul_one, QuotientGroup.eq]
    simp
  change M.ρ (s ((1 : G) : G ⧸ H)) (f.1 (coc u.1 ((1 : G) : G ⧸ H),
    coc v.1 (u.1⁻¹ • ((1 : G) : G ⧸ H)))) = f.1 (u, v)
  rw [hact, hs_one, hcoc_one u, hcoc_one v, map_one, one_apply_eq_self]

/-- **Full Shapiro isomorphism in degree 2** for a finite discrete group `G` and subgroup `H ≤ G`:
`H²(G, Fun(G/H, M)) ≃ₗ[R] H²(H, M)`. -/
def shapiroH2Equiv :
    (M.funModule H).H2 ≃ₗ[R] (M.restrictTo H).H2 :=
  LinearEquiv.ofBijective (M.shapiroH2 ⟨H, isOpen_discrete _⟩)
    ⟨M.shapiroH2_injective ⟨H, isOpen_discrete _⟩, M.shapiroH2_surjective H⟩

end FiniteShapiro

/-! ### Sylow-plus-prime-step upper bound on `#H²(G, M)` -/

section SylowBound

variable {R G : Type} [CommRing R] [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  (M : DiscreteModule R G)

/-- On a subsingleton group `G`, `H²(G, M)` is subsingleton (trivial). -/
theorem subsingleton_H2_of_subsingleton {R G' : Type} [CommRing R] [Group G']
    [TopologicalSpace G'] [Subsingleton G'] (N : DiscreteModule R G') :
    Subsingleton N.H2 := by
  refine ⟨fun a b ↦ ?_⟩
  suffices ∀ x : N.H2, x = 0 by rw [this a, this b]
  intro x
  induction x using Submodule.Quotient.induction_on with | H z =>
  refine (H2_mk_eq_zero_iff _).2 ⟨fun _ ↦ z.1 (1, 1), continuous_const, fun g h ↦ ?_⟩
  rw [Subsingleton.elim g 1, Subsingleton.elim h 1]
  simp

/-- Every class in `H²(G, M)` for a finite discrete group `G` is killed by `#G`. -/
theorem card_smul_eq_zero_H2 (x : M.H2) : Fintype.card G • x = 0 := by
  let U : OpenSubgroup G := ⟨⊥, isOpen_discrete _⟩
  have hsub : Subsingleton (M.restrictTo U.toSubgroup).H2 :=
    subsingleton_H2_of_subsingleton (M.restrictTo U.toSubgroup)
  have hres : M.resH2 U.toSubgroup x = 0 := Subsingleton.elim _ _
  have hidx := M.index_smul_eq_zero_of_resH2 U hres
  have hU_idx : U.index = Fintype.card G := by
    change (⊥ : Subgroup G).index = Fintype.card G
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card]
  rwa [hU_idx] at hidx

/-- If `[G : H] • α = 0` for a subgroup `H ≤ G`, then `resH2 H` is injective on every `p`-power
torsion element of `H²(G, M)` whenever `p ∤ [G : H]`. -/
theorem resH2_injective_on_pPower (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    {x : M.H2} {k : ℕ} (hk : p ^ k • x = 0) (hres : M.resH2 P.toSubgroup x = 0) :
    x = 0 := by
  let U : OpenSubgroup G := ⟨P.toSubgroup, isOpen_discrete _⟩
  have hidx : U.index • x = 0 := M.index_smul_eq_zero_of_resH2 U hres
  have hcp : Nat.Coprime (p ^ k) U.index :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.2 P.not_dvd_index).pow_left k
  have h_eq : ((Nat.gcd (p ^ k) U.index : ℕ) : ℤ) • x =
      (Nat.gcdA (p ^ k) U.index) • ((p ^ k : ℕ) • x) +
      (Nat.gcdB (p ^ k) U.index) • (U.index • x) := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul]
    congr 1
    linarith [Nat.gcd_eq_gcd_ab (p ^ k) U.index]
  rw [hk, hidx, smul_zero, smul_zero, add_zero, natCast_zsmul] at h_eq
  rwa [show Nat.gcd (p ^ k) U.index = 1 from hcp, one_smul] at h_eq

/-- The diagonal restriction of `H²(G, M)` to one Sylow `p`-subgroup for each prime `p ∣ #G`
is injective. -/
theorem sylow_resH2_pi_injective
    (P : ∀ p : (Fintype.card G).primeFactors, Sylow p.1 G) :
    Injective (fun x : M.H2 ↦ fun p : (Fintype.card G).primeFactors ↦
      M.resH2 (P p).toSubgroup x) := by
  intro x y hxy
  have hdiff (p : (Fintype.card G).primeFactors) : M.resH2 (P p).toSubgroup (x - y) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.2 (congrFun hxy p)
  suffices x - y = 0 from sub_eq_zero.1 this
  set z := x - y
  have hord_dvd_G : addOrderOf z ∣ Fintype.card G :=
    addOrderOf_dvd_of_nsmul_eq_zero (M.card_smul_eq_zero_H2 z)
  have hord_one : addOrderOf z = 1 := by
    refine (addOrderOf z).eq_one_iff_not_exists_prime_dvd.2 fun q hq hq_dvd ↦ ?_
    have hq_mem : q ∈ (Fintype.card G).primeFactors :=
      Nat.mem_primeFactors.2 ⟨hq, hq_dvd.trans hord_dvd_G, Fintype.card_ne_zero⟩
    have : Fact q.Prime := ⟨hq⟩
    let U : OpenSubgroup G := ⟨(P ⟨q, hq_mem⟩).toSubgroup, isOpen_discrete _⟩
    have hidx : U.index • z = 0 := M.index_smul_eq_zero_of_resH2 U (hdiff ⟨q, hq_mem⟩)
    have hq_dvd_idx : q ∣ (P ⟨q, hq_mem⟩).toSubgroup.index :=
      hq_dvd.trans (addOrderOf_dvd_of_nsmul_eq_zero hidx)
    exact (P ⟨q, hq_mem⟩).not_dvd_index hq_dvd_idx
  have hz1 : addOrderOf z • z = 0 := addOrderOf_nsmul_eq_zero z
  rwa [hord_one, one_smul] at hz1

/-- **Sylow cardinality bound for `H²(G, M)`:** if for every prime `p ∣ #G` and Sylow `p`-subgroup
`P` we have `Finite H²(P, M)` and `#H²(P, M) ≤ #P`, then `Finite H²(G, M)` and `#H²(G, M) ≤ #G`. -/
theorem finite_and_card_H2_le_of_sylow
    (hP : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      Finite (M.restrictTo P.toSubgroup).H2 ∧
        Nat.card (M.restrictTo P.toSubgroup).H2 ≤ Nat.card P) :
    Finite M.H2 ∧ Nat.card M.H2 ≤ Fintype.card G := by
  have hFact (p : (Fintype.card G).primeFactors) : Fact p.1.Prime :=
    ⟨Nat.prime_of_mem_primeFactors p.2⟩
  let P : ∀ p : (Fintype.card G).primeFactors, Sylow p.1 G :=
    fun p ↦ by
      have : Fact p.1.Prime := hFact p
      exact Classical.arbitrary (Sylow p.1 G)
  have hFinP (p : (Fintype.card G).primeFactors) :
      Finite (M.restrictTo (P p).toSubgroup).H2 := (@hP p.1 (hFact p) (P p)).1
  have hinj := M.sylow_resH2_pi_injective P
  have hfin : Finite M.H2 := Finite.of_injective _ hinj
  refine ⟨hfin, ?_⟩
  have hle : Nat.card M.H2 ≤
      Nat.card (∀ p : (Fintype.card G).primeFactors, (M.restrictTo (P p).toSubgroup).H2) :=
    Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_pi] at hle
  calc Nat.card M.H2
      ≤ ∏ p : (Fintype.card G).primeFactors, Nat.card (M.restrictTo (P p).toSubgroup).H2 := hle
    _ ≤ ∏ p : (Fintype.card G).primeFactors, Nat.card (P p) :=
        Finset.prod_le_prod fun p _ ↦ (@hP p.1 (hFact p) (P p)).2
    _ = ∏ p : (Fintype.card G).primeFactors, p.1 ^ (Fintype.card G).factorization p.1 := by
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        have : Fact p.1.Prime := hFact p
        simpa [Nat.card_eq_fintype_card] using (P p).card_eq_multiplicity
    _ = ∏ p ∈ (Fintype.card G).primeFactors, p ^ (Fintype.card G).factorization p :=
        Finset.prod_coe_sort (Fintype.card G).primeFactors
          (fun p ↦ p ^ (Fintype.card G).factorization p)
    _ = Fintype.card G := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self (Fintype.card_ne_zero (α := G))

/-- Exactness cardinality bound for `0 → A → B → C`: if `A` and `C` are finite, `f : A →+ B` is
injective, and `Exact f g`, then `B` is finite and `#B ≤ #A * #C`. -/
lemma finite_and_card_le_mul_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Finite A] [Finite C] (f : A →+ B) (g : B →+ C)
    (_hf : Injective f) (h_ex : Exact f g) :
    Finite B ∧ Nat.card B ≤ Nat.card A * Nat.card C := by
  choose sec hsec using fun y : g.range ↦ y.2
  have hmem (b : B) : ∃ a : A, f a = b - sec ⟨g b, ⟨b, rfl⟩⟩ :=
    (h_ex _).1 (by rw [map_sub, hsec ⟨g b, ⟨b, rfl⟩⟩, sub_self])
  choose a ha using hmem
  let ψ : B → A × C := fun b ↦ (a b, g b)
  have hψ : Injective ψ := fun b₁ b₂ h ↦ by
    have hg : g b₁ = g b₂ := congrArg Prod.snd h
    have ha_eq : a b₁ = a b₂ := congrArg Prod.fst h
    have hsub : b₁ - sec ⟨g b₁, ⟨b₁, rfl⟩⟩ = b₂ - sec ⟨g b₂, ⟨b₂, rfl⟩⟩ := by
      rw [← ha b₁, ← ha b₂, ha_eq]
    have hsec_eq : sec ⟨g b₁, ⟨b₁, rfl⟩⟩ = sec ⟨g b₂, ⟨b₂, rfl⟩⟩ :=
      congrArg sec (Subtype.ext hg)
    rw [hsec_eq] at hsub
    exact sub_left_inj.1 hsub
  have hfin : Finite B := Finite.of_injective ψ hψ
  refine ⟨hfin, ?_⟩
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective ψ hψ

/-- **Induction bound for a finite `p`-group:** if for every subgroup `H ≤ G` and normal subgroup
`N ⊴ H` of index `p` we have `H¹(N, M) = 0` and `#H²(H/N, M^N) ≤ p`, then
`Finite H²(G, M)` and `#H²(G, M) ≤ #G`. -/
theorem finite_and_card_H2_le_of_pGroup {p : ℕ} [Fact p.Prime] (hp : IsPGroup p G)
    (h_step : ∀ (H : Subgroup G) (N : Subgroup H) [N.Normal],
      N.index = p →
      IsTrivialH1 ((M.restrictTo H).restrictTo N).ρ ∧
        Finite ((M.restrictTo H).fixedModule ⟨⟨N, isOpen_discrete _⟩, inferInstance⟩).H2 ∧
        Nat.card ((M.restrictTo H).fixedModule ⟨⟨N, isOpen_discrete _⟩, inferInstance⟩).H2 ≤ p) :
    Finite M.H2 ∧ Nat.card M.H2 ≤ Fintype.card G := by
  suffices ∀ (n : ℕ) (H : Subgroup G), Nat.card H = n →
      Finite (M.restrictTo H).H2 ∧ Nat.card (M.restrictTo H).H2 ≤ Nat.card H by
    have htop_card : Nat.card (⊤ : Subgroup G) = Fintype.card G := by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
    have htop := this (Fintype.card G) ⊤ htop_card
    have : Finite (M.restrictTo (⊤ : Subgroup G)).H2 := htop.1
    let e : (M.restrictTo (⊤ : Subgroup G)).H2 ≃ M.H2 :=
      { toFun := pairMapH2 ⟨(Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).symm.toMonoidHom,
          continuous_of_discreteTopology⟩ LinearMap.id (fun _ _ ↦ rfl)
        invFun := M.resH2 ⊤
        left_inv := fun α ↦ by
          induction α using Submodule.Quotient.induction_on with | H z => rfl
        right_inv := fun α ↦ by
          induction α using Submodule.Quotient.induction_on with | H z => rfl }
    have hfin : Finite M.H2 := Finite.of_equiv _ e
    refine ⟨hfin, ?_⟩
    rw [← Nat.card_congr e, ← htop_card]
    exact htop.2
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hH_card
    by_cases h1 : n ≤ 1
    · have hH_pos : 0 < Nat.card H := Nat.card_pos
      have hH_eq1 : Nat.card H = 1 := by omega
      have : Subsingleton H := (Nat.card_eq_one_iff_unique.1 hH_eq1).1
      have : Subsingleton (M.restrictTo H).H2 := subsingleton_H2_of_subsingleton (M.restrictTo H)
      exact ⟨Finite.of_subsingleton, by rw [Nat.card_unique]; omega⟩
    · have hp_prime : p.Prime := Fact.out
      have hH_p : IsPGroup p H := hp.to_subgroup H
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hH_p
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        simp [hH_card] at hk
        omega
      obtain ⟨N, hN_card⟩ := Sylow.exists_subgroup_card_pow_prime p (G := H) (n := k - 1)
        (by rw [hk]; exact pow_dvd_pow p (by omega : k - 1 ≤ k))
      have hN_idx : N.index = p := by
        have hmul := N.card_mul_index
        rw [hN_card, hk, show k = (k - 1) + 1 by omega, pow_succ] at hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp_prime.pos (k - 1)) hmul
      have hN_norm : N.Normal := Subgroup.normal_of_index_eq_minFac_card <| by
        rw [hN_idx, hk, hp_prime.pow_minFac (by omega)]
      obtain ⟨hH1_N, hfin_Q, hcard_Q⟩ := h_step H N hN_idx
      let N' : Subgroup G := N.map H.subtype
      let eN : N' ≃* N := (Subgroup.equivMapOfInjective N H.subtype H.subtype_injective).symm
      have hN'_card : Nat.card N' = p ^ (k - 1) := by
        rw [Nat.card_congr eN.toEquiv, hN_card]
      have hN'_lt : Nat.card N' < n := by
        rw [hN'_card, ← hH_card, hk]
        exact Nat.pow_lt_pow_right hp_prime.one_lt (by omega)
      obtain ⟨hfin_N', hcard_N'⟩ := ih (Nat.card N') hN'_lt N' rfl
      have heN_symm_val (y : N) : (eN.symm y).1 = H.subtype y.1 := rfl
      have heN_val (x : N') : H.subtype (eN x).1 = x.1 := by
        rw [← heN_symm_val (eN x), eN.symm_apply_apply]
      let eH2 : ((M.restrictTo H).restrictTo N).H2 ≃ (M.restrictTo N').H2 :=
        { toFun := pairMapH2 ⟨eN.toMonoidHom, continuous_of_discreteTopology⟩ LinearMap.id
            (fun x m ↦ by change M.ρ (H.subtype (eN x).1) m = M.ρ x.1 m; rw [heN_val])
          invFun := pairMapH2 ⟨eN.symm.toMonoidHom, continuous_of_discreteTopology⟩ LinearMap.id
            (fun y m ↦ by change M.ρ (eN.symm y).1 m = M.ρ (H.subtype y.1) m; rw [heN_symm_val])
          left_inv := fun α ↦ by
            induction α using Submodule.Quotient.induction_on with | H z =>
            apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨a, b⟩
            exact congrArg z.1 (Prod.ext (eN.apply_symm_apply a) (eN.apply_symm_apply b))
          right_inv := fun α ↦ by
            induction α using Submodule.Quotient.induction_on with | H z =>
            apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨a, b⟩
            exact congrArg z.1 (Prod.ext (eN.symm_apply_apply a) (eN.symm_apply_apply b)) }
      have hfin_N : Finite ((M.restrictTo H).restrictTo N).H2 :=
        Finite.of_equiv _ eH2.symm
      have hcard_N : Nat.card ((M.restrictTo H).restrictTo N).H2 ≤ Nat.card N := by
        rw [Nat.card_congr eH2, hN_card]
        simpa [hN'_card] using hcard_N'
      let U : OpenNormalSubgroup H := ⟨⟨N, isOpen_discrete _⟩, hN_norm⟩
      have h_inf_inj := (M.restrictTo H).infH2_injective_of_isTrivialH1 U hH1_N
      have h_ex := (M.restrictTo H).exact_infH2_resH2_of_isTrivialH1 U hH1_N
      obtain ⟨hfin_H, hcard_H⟩ := finite_and_card_le_mul_of_exact
        ((M.restrictTo H).infH2 U).toAddMonoidHom ((M.restrictTo H).resH2 N).toAddMonoidHom
        h_inf_inj h_ex
      refine ⟨hfin_H, ?_⟩
      calc Nat.card (M.restrictTo H).H2
          ≤ Nat.card ((M.restrictTo H).fixedModule U).H2 *
              Nat.card ((M.restrictTo H).restrictTo N).H2 := hcard_H
        _ ≤ p * Nat.card N := Nat.mul_le_mul hcard_Q hcard_N
        _ = Nat.card H := by rw [← hN_idx, mul_comm, N.card_mul_index]

end SylowBound

/-! ### Vanishing of `Ĥ⁰` from subgroup-level `H¹ = H² = 0` -/

section TateH0Vanishing

variable {G V : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]

/-- Construct a `DiscreteModule ℤ G` from a representation `ρ : Representation ℤ G V`. -/
private def ofIntRep (ρ : Representation ℤ G V) : DiscreteModule ℤ G where
  V := V
  addCommGroup := inferInstance
  moduleR := inferInstance
  topologicalSpace := inferInstance
  discrete := inferInstance
  ρ := ρ
  continuous := continuous_of_discreteTopology

/-- For a finite cyclic group `G`, vanishing of `H²(G, ρ)` implies vanishing of `Ĥ⁰(G, ρ)`. -/
theorem h0Tate_of_isCyclic_of_subsingleton_H2 [IsCyclic G] (ρ : Representation ℤ G V)
    (hsub : Subsingleton (New.H2 ρ))
    (m : V) (hm : ∀ g : G, ρ g m = m) :
    ∃ x : V, ∑ g : G, ρ g x = m := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := G)
  have h0 : cyclicClass ρ (generatorChar hσ) ⟨m, hm⟩ = 0 := hsub.elim _ _
  obtain ⟨x, hx⟩ := (cyclicClass_eq_zero_iff_mem_norm_of_isCyclic ρ hσ ⟨m, hm⟩).1 h0
  exact ⟨x, congrArg Subtype.val hx⟩

private lemma sum_eq_sum_quotient_norm {H : Type} [Group H] [Fintype H]
    (N : Subgroup H) [Fintype N] [Fintype (H ⧸ N)]
    {W : Type*} [AddCommGroup W] (ρ : Representation ℤ H W) (z : W) :
    ∑ g : H, ρ g z = ∑ q : H ⧸ N, ρ q.out (∑ u : N, ρ u.1 z) := by
  classical
  let φ : (H ⧸ N) × N → H := fun p ↦ p.1.out * p.2.1
  have hφ_bij : Bijective φ := by
    refine ⟨fun ⟨q₁, u₁⟩ ⟨q₂, u₂⟩ h ↦ ?_, fun g ↦ ?_⟩
    · have hq : q₁ = q₂ := by
        dsimp only [φ] at h
        have hmem : q₁.out⁻¹ * q₂.out ∈ N := by
          have heq : q₁.out⁻¹ * q₂.out = u₁.1 * u₂.1⁻¹ := by
            calc q₁.out⁻¹ * q₂.out = q₁.out⁻¹ * (q₂.out * u₂.1) * u₂.1⁻¹ := by group
              _ = q₁.out⁻¹ * (q₁.out * u₁.1) * u₂.1⁻¹ := by rw [← h]
              _ = u₁.1 * u₂.1⁻¹ := by group
          rw [heq]
          exact N.mul_mem u₁.2 (N.inv_mem u₂.2)
        have hmk : (q₁.out : H ⧸ N) = (q₂.out : H ⧸ N) := QuotientGroup.eq.2 hmem
        simpa [QuotientGroup.out_eq'] using hmk
      subst hq
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
    · let q : H ⧸ N := QuotientGroup.mk g
      have hmem : q.out⁻¹ * g ∈ N := QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
      exact ⟨(q, ⟨q.out⁻¹ * g, hmem⟩), mul_inv_cancel_left _ _⟩
  rw [← (Equiv.ofBijective φ hφ_bij).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  change ρ (q.out * u.1) z = ρ q.out (ρ u.1 z)
  rw [map_mul, mul_apply_eq_comp]

/-- **Vanishing of `Ĥ⁰` for finite `p`-groups:** if `H¹(H, ρ) = 0` and `H²(H, ρ) = 0` for every
subgroup `H ≤ G` of a finite `p`-group `G`, then `Ĥ⁰(G, ρ) = 0`. -/
theorem h0Tate_of_pGroup_of_forall_subgroup_h1_h2 {p : ℕ} [Fact p.Prime] (hp : IsPGroup p G)
    (ρ : Representation ℤ G V)
    (h12 : ∀ H : Subgroup G,
      IsTrivialH1 (ρ.comp H.subtype) ∧ Subsingleton (New.H2 (ρ.comp H.subtype)))
    (m : V) (hm : ∀ g : G, ρ g m = m) :
    ∃ x : V, ∑ g : G, ρ g x = m := by
  classical
  let M : DiscreteModule ℤ G := ofIntRep ρ
  suffices ∀ (n : ℕ) (H : Subgroup G), Nat.card H = n →
      ∀ y : V, (∀ g : H, ρ g.1 y = y) → ∃ x : V, ∑ g : H, ρ g.1 x = y by
    obtain ⟨x, hx⟩ := this (Nat.card (⊤ : Subgroup G)) ⊤ rfl m fun g ↦ hm g.1
    refine ⟨x, ?_⟩
    rw [← (Subgroup.topEquiv (G := G)).toEquiv.sum_comp]
    exact hx
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hH_card y hy
    by_cases h1 : n ≤ 1
    · have hH_pos : 0 < Nat.card H := Nat.card_pos
      have hH_eq1 : Nat.card H = 1 := by omega
      have : Subsingleton H := (Nat.card_eq_one_iff_unique.1 hH_eq1).1
      refine ⟨y, ?_⟩
      rw [Fintype.sum_subsingleton _ (1 : H)]
      exact hy 1
    · have hp_prime : p.Prime := Fact.out
      have hH_p : IsPGroup p H := hp.to_subgroup H
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hH_p
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        rw [hH_card, pow_zero] at hk
        omega
      obtain ⟨N, hN_card⟩ := Sylow.exists_subgroup_card_pow_prime p (G := H) (n := k - 1)
        (by rw [hk]; exact pow_dvd_pow p (by omega : k - 1 ≤ k))
      have hN_idx : N.index = p := by
        have hmul := N.card_mul_index
        rw [hN_card, hk, show k = (k - 1) + 1 by omega, pow_succ] at hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp_prime.pos (k - 1)) hmul
      have hN_norm : N.Normal := Subgroup.normal_of_index_eq_minFac_card <| by
        rw [hN_idx, hk, hp_prime.pow_minFac (by omega)]
      let N' : Subgroup G := N.map H.subtype
      let eN : N' ≃* N := (Subgroup.equivMapOfInjective N H.subtype H.subtype_injective).symm
      have heN_symm_val (u : N) : (eN.symm u).1 = H.subtype u.1 := rfl
      have heN_val (u : N') : H.subtype (eN u).1 = u.1 := by
        rw [← heN_symm_val (eN u), eN.symm_apply_apply]
      have hN'_card : Nat.card N' = p ^ (k - 1) := by
        rw [Nat.card_congr eN.toEquiv, hN_card]
      have hN'_lt : Nat.card N' < n := by
        rw [hN'_card, ← hH_card, hk]
        exact Nat.pow_lt_pow_right hp_prime.one_lt (by omega)
      have hH1_N : IsTrivialH1 ((M.restrictTo H).restrictTo N).ρ := by
        intro f
        let fv : N → V := fun u ↦ f.1 u
        let f' : Z1 (ρ.comp N'.subtype) :=
          ⟨fun u ↦ fv (eN u), continuous_of_discreteTopology, fun u₁ u₂ ↦ by
            have h : fv (eN u₁ * eN u₂) =
                fv (eN u₁) + ρ (H.subtype (eN u₁).1) (fv (eN u₂)) := f.2.2 (eN u₁) (eN u₂)
            rw [← map_mul eN, heN_val u₁] at h
            exact h⟩
        obtain ⟨m₀, hm₀⟩ := (h12 N').1 f'
        refine ⟨m₀, fun u ↦ ?_⟩
        have h := hm₀ (eN.symm u)
        change fv (eN (eN.symm u)) = ρ (eN.symm u).1 m₀ - m₀ at h
        rw [eN.apply_symm_apply, heN_symm_val] at h
        exact h
      let U : OpenNormalSubgroup H := ⟨⟨N, isOpen_discrete _⟩, hN_norm⟩
      have h_inf_inj := (M.restrictTo H).infH2_injective_of_isTrivialH1 U hH1_N
      have : Subsingleton (M.restrictTo H).H2 := (h12 H).2
      have hsub_Q : Subsingleton ((M.restrictTo H).fixedModule U).H2 := h_inf_inj.subsingleton
      have : IsCyclic (H ⧸ U.toSubgroup) :=
        isCyclic_of_prime_card (p := p) (by
          change Nat.card (H ⧸ N) = p
          exact hN_idx)
      have hy_N : ∀ u : N, ρ (H.subtype u.1) y = y := fun u ↦ hy u.1
      let y_fix : ((M.restrictTo H).fixedModule U).V := ⟨y, hy_N⟩
      have hy_Q : ∀ q : H ⧸ U.toSubgroup, ((M.restrictTo H).fixedModule U).ρ q y_fix = y_fix := by
        intro q
        refine QuotientGroup.induction_on q fun g ↦ Subtype.ext ?_
        exact hy g
      obtain ⟨w, hw⟩ := h0Tate_of_isCyclic_of_subsingleton_H2
        ((M.restrictTo H).fixedModule U).ρ hsub_Q y_fix hy_Q
      obtain ⟨x, hx⟩ := ih (Nat.card N') hN'_lt N' rfl w.1 fun u ↦ by
        have h := w.2 (eN u)
        change ρ (H.subtype (eN u).1) w.1 = w.1 at h
        rwa [heN_val u] at h
      have hx_N : ∑ u : N, ρ (H.subtype u.1) x = w.1 := by
        rw [← eN.toEquiv.sum_comp]
        simpa [heN_val] using hx
      refine ⟨x, ?_⟩
      have hsum : ∑ g : H, ρ g.1 x =
          ∑ q : H ⧸ N, ρ (H.subtype q.out) (∑ u : N, ρ (H.subtype u.1) x) :=
        sum_eq_sum_quotient_norm (H := H) N (ρ.comp H.subtype) x
      rw [hsum, hx_N]
      have hw_val : ∑ q : H ⧸ U.toSubgroup, (((M.restrictTo H).fixedModule U).ρ q w).1 = y := by
        have h1 := congrArg (((M.restrictTo H).restrictTo N).ρ.invariants.subtype) hw
        have h2 := map_sum (((M.restrictTo H).restrictTo N).ρ.invariants.subtype)
          (fun q : H ⧸ U.toSubgroup ↦ (((M.restrictTo H).fixedModule U).ρ q w :
            ((M.restrictTo H).restrictTo N).ρ.invariants)) Finset.univ
        exact h2.symm.trans h1
      have hterm (q : H ⧸ U.toSubgroup) :
          (((M.restrictTo H).fixedModule U).ρ q w).1 = ρ (H.subtype q.out) w.1 := by
        conv_lhs => rw [← QuotientGroup.out_eq' q]
        rfl
      simp_rw [hterm] at hw_val
      exact hw_val

/-- **General cohomological triviality (`Ĥ⁰ = 0`):** for ANY finite discrete group `G` and ANY
representation `ρ : Representation ℤ G V`, if `H¹(H, ρ) = 0` and `H²(H, ρ) = 0` for every subgroup
`H ≤ G`, then `Ĥ⁰(G, ρ) = 0` (`∀ m ∈ V^G, ∃ x ∈ V, ∑ g : G, ρ g x = m`). -/
theorem h0Tate_of_forall_subgroup_h1_h2 (ρ : Representation ℤ G V)
    (h12 : ∀ H : Subgroup G,
      IsTrivialH1 (ρ.comp H.subtype) ∧ Subsingleton (New.H2 (ρ.comp H.subtype)))
    (m : V) (hm : ∀ g : G, ρ g m = m) :
    ∃ x : V, ∑ g : G, ρ g x = m := by
  classical
  let I : Ideal ℤ :=
    { carrier := {k : ℤ | ∃ x : V, ∑ g : G, ρ g x = k • m}
      add_mem' := by
        rintro a b ⟨xa, hxa⟩ ⟨xb, hxb⟩
        refine ⟨xa + xb, ?_⟩
        simp [map_add, Finset.sum_add_distrib, hxa, hxb, add_smul]
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨xa, hxa⟩
        refine ⟨c • xa, ?_⟩
        simp [← Finset.smul_sum, hxa, smul_smul] }
  let g₀ : ℤ := Submodule.IsPrincipal.generator I
  let d : ℕ := g₀.natAbs
  have hd_dvd_of_mem {n : ℕ} (hn : (n : ℤ) ∈ I) : d ∣ n := by
    have hmem : (n : ℤ) ∈ Ideal.span {g₀} := by
      simpa [g₀, Submodule.IsPrincipal.span_singleton_generator] using hn
    rw [Ideal.mem_span_singleton] at hmem
    exact Int.natAbs_dvd_natAbs.2 hmem
  have hd_eq_one : d = 1 := by
    by_contra hd1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have h12_P : ∀ H : Subgroup P.toSubgroup,
        IsTrivialH1 ((ρ.comp P.toSubgroup.subtype).comp H.subtype) ∧
          Subsingleton (New.H2 ((ρ.comp P.toSubgroup.subtype).comp H.subtype)) := by
      intro H
      let H' : Subgroup G := H.map P.toSubgroup.subtype
      let eH : H' ≃* H := (Subgroup.equivMapOfInjective H P.toSubgroup.subtype
        P.toSubgroup.subtype_injective).symm
      have heH_symm_val (u : H) : (eH.symm u).1 = P.toSubgroup.subtype u.1 := rfl
      have heH_val (u : H') : P.toSubgroup.subtype (eH u).1 = u.1 := by
        rw [← heH_symm_val (eH u), eH.symm_apply_apply]
      refine ⟨fun f ↦ ?_, ?_⟩
      · let f' : Z1 (ρ.comp H'.subtype) :=
          ⟨fun u ↦ f.1 (eH u), continuous_of_discreteTopology, fun u₁ u₂ ↦ by
            have h := f.2.2 (eH u₁) (eH u₂)
            rw [← map_mul eH] at h
            change f.1 (eH (u₁ * u₂)) = f.1 (eH u₁) + ρ u₁.1 (f.1 (eH u₂))
            rw [← heH_val u₁]
            exact h⟩
        obtain ⟨m₀, hm₀⟩ := (h12 H').1 f'
        refine ⟨m₀, fun u ↦ ?_⟩
        have h := hm₀ (eH.symm u)
        change f.1 (eH (eH.symm u)) = ρ (eH.symm u).1 m₀ - m₀ at h
        rw [eH.apply_symm_apply, heH_symm_val] at h
        exact h
      · have : Subsingleton (New.H2 (ρ.comp H'.subtype)) := (h12 H').2
        let eH2 : New.H2 ((ρ.comp P.toSubgroup.subtype).comp H.subtype) ≃
            New.H2 (ρ.comp H'.subtype) :=
          { toFun := pairMapH2 ⟨eH.toMonoidHom, continuous_of_discreteTopology⟩ LinearMap.id
              (fun x v ↦ by
                change ρ (P.toSubgroup.subtype (eH x).1) v = ρ x.1 v
                rw [heH_val])
            invFun := pairMapH2 ⟨eH.symm.toMonoidHom, continuous_of_discreteTopology⟩ LinearMap.id
              (fun y v ↦ by
                change ρ (eH.symm y).1 v = ρ (P.toSubgroup.subtype y.1) v
                rw [heH_symm_val])
            left_inv := fun α ↦ by
              induction α using Submodule.Quotient.induction_on with | H z =>
              apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨a, b⟩
              exact congrArg z.1 (Prod.ext (eH.apply_symm_apply a) (eH.apply_symm_apply b))
            right_inv := fun α ↦ by
              induction α using Submodule.Quotient.induction_on with | H z =>
              apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨a, b⟩
              exact congrArg z.1 (Prod.ext (eH.symm_apply_apply a) (eH.symm_apply_apply b)) }
        exact eH2.subsingleton
    obtain ⟨y, hy⟩ := h0Tate_of_pGroup_of_forall_subgroup_h1_h2 P.isPGroup
      (ρ.comp P.toSubgroup.subtype) h12_P m fun g ↦ hm g.1
    have hy' : ∑ u : P.toSubgroup, ρ u.1 y = m := hy
    have hidx_mem : (P.toSubgroup.index : ℤ) ∈ I := by
      refine ⟨y, ?_⟩
      rw [sum_eq_sum_quotient_norm (H := G) P.toSubgroup ρ y, hy']
      simp [hm, Subgroup.index, Nat.card_eq_fintype_card]
    have hp_dvd_idx : p ∣ P.toSubgroup.index := hpd.trans (hd_dvd_of_mem hidx_mem)
    exact P.not_dvd_index hp_dvd_idx
  have h1_mem : (1 : ℤ) ∈ I := by
    have hunit : IsUnit g₀ := Int.isUnit_iff_natAbs_eq.2 hd_eq_one
    have hgen : g₀ ∈ I := Submodule.IsPrincipal.generator_mem I
    rcases Int.isUnit_iff.1 hunit with h1 | hneg
    · exact h1 ▸ hgen
    · simpa [hneg] using I.neg_mem hgen
  obtain ⟨x, hx⟩ := h1_mem
  exact ⟨x, by simpa using hx⟩

end TateH0Vanishing

/-! ### Vanishing of `Ĥ⁻¹` from subgroup-level `H¹ = H² = 0` -/

section TateHNeg1Vanishing

variable {G V : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]

/-- The augmentation submodule `I_G • V := span ℤ {ρ g v - v | g : G, v : V}`. -/
def augSubmodule (ρ : Representation ℤ G V) : Submodule ℤ V :=
  Submodule.span ℤ {w : V | ∃ (g : G) (v : V), w = ρ g v - v}

omit [Fintype G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace V] [DiscreteTopology V] in
lemma sub_mem_augSubmodule (ρ : Representation ℤ G V) (g : G) (v : V) :
    ρ g v - v ∈ augSubmodule ρ :=
  Submodule.subset_span ⟨g, v, rfl⟩

omit [Fintype G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace V] [DiscreteTopology V] in
lemma augSubmodule_comp_le {H : Type} [Group H] [Fintype H] (f : H →* G)
    (ρ : Representation ℤ G V) :
    augSubmodule (ρ.comp f) ≤ augSubmodule ρ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨h, v, rfl⟩
  exact sub_mem_augSubmodule ρ (f h) v

private lemma sum_right_coset_norm {H : Type} [Group H] [Fintype H]
    (N : Subgroup H) [Fintype N] [Fintype (H ⧸ N)]
    {W : Type*} [AddCommGroup W] (ρ : Representation ℤ H W) (x : W) :
    ∑ u : N, ρ u.1 (∑ q : H ⧸ N, ρ q.out⁻¹ x) = ∑ g : H, ρ g x := by
  classical
  let φ : N × (H ⧸ N) → H := fun p ↦ p.1.1 * p.2.out⁻¹
  have hφ_bij : Bijective φ := by
    refine ⟨fun ⟨u₁, q₁⟩ ⟨u₂, q₂⟩ h ↦ ?_, fun g ↦ ?_⟩
    · have hq : q₁ = q₂ := by
        dsimp only [φ] at h
        have hmem : q₁.out⁻¹ * q₂.out ∈ N := by
          have heq : q₁.out⁻¹ * q₂.out = u₁.1⁻¹ * u₂.1 := by
            calc q₁.out⁻¹ * q₂.out = u₁.1⁻¹ * (u₁.1 * q₁.out⁻¹) * q₂.out := by group
              _ = u₁.1⁻¹ * (u₂.1 * q₂.out⁻¹) * q₂.out := by rw [h]
              _ = u₁.1⁻¹ * u₂.1 := by group
          rw [heq]
          exact N.mul_mem (N.inv_mem u₁.2) u₂.2
        have hmk : (q₁.out : H ⧸ N) = (q₂.out : H ⧸ N) := QuotientGroup.eq.2 hmem
        simpa [QuotientGroup.out_eq'] using hmk
      subst hq
      exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
    · let q : H ⧸ N := QuotientGroup.mk g⁻¹
      have hmem : g * q.out ∈ N := by
        have h1 : q.out⁻¹ * g⁻¹ ∈ N := QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
        simpa [mul_inv_rev] using N.inv_mem h1
      exact ⟨(⟨g * q.out, hmem⟩, q), by simp [φ]⟩
  rw [← (Equiv.ofBijective φ hφ_bij).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  change ρ u.1 (ρ q.out⁻¹ x) = ρ (u.1 * q.out⁻¹) x
  rw [map_mul, mul_apply_eq_comp]

/-- For a finite cyclic group `G`, vanishing of `H¹(G, ρ)` implies vanishing of `Ĥ⁻¹(G, ρ)`. -/
theorem hNeg1Tate_of_isCyclic_of_isTrivialH1 [IsCyclic G] (ρ : Representation ℤ G V)
    (h1 : IsTrivialH1 ρ) {x : V} (hx : ∑ g : G, ρ g x = 0) :
    x ∈ augSubmodule ρ := by
  classical
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := G)
  let n : ℕ := orderOf σ
  have hn_pos : 0 < n := orderOf_pos σ
  by_cases hn1 : n = 1
  · have hσ1 : σ = 1 := orderOf_eq_one_iff.1 hn1
    have hsub : Subsingleton G := ⟨fun a b ↦ by
      obtain ⟨ka, rfl⟩ := hσ a; obtain ⟨kb, rfl⟩ := hσ b
      simp [hσ1]⟩
    have hx0 : x = 0 := by
      have h1 := Fintype.sum_subsingleton (fun g : G ↦ ρ g x) (1 : G)
      simpa [hx] using h1.symm
    rw [hx0]; exact Submodule.zero_mem _
  · have hbij : Bijective (fun i : Fin n ↦ σ ^ i.1) := by
      refine ⟨fun i j hij ↦ Fin.ext ?_, fun g ↦ ?_⟩
      · have h1 := (pow_eq_pow_iff_modEq (x := σ) (n := i.1) (m := j.1)).1 hij
        change i.1 % n = j.1 % n at h1
        rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h1
      · obtain ⟨k, rfl⟩ := hσ g
        have hpos : 0 < (n : ℤ) := Int.natCast_pos.2 hn_pos
        let r : ℕ := (k % (n : ℤ)).toNat
        have hr_lt : r < n := by
          have h1 := Int.emod_lt_of_pos k hpos
          have h2 := Int.emod_nonneg k hpos.ne'
          omega
        refine ⟨⟨r, hr_lt⟩, ?_⟩
        change σ ^ r = σ ^ k
        have hr_int : (r : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')
        rw [← zpow_natCast, hr_int]
        conv_rhs => rw [← Int.mul_ediv_add_emod k (n : ℤ)]
        rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
    let eFin : Fin n ≃ G := Equiv.ofBijective _ hbij
    let S : ℕ → V := fun k ↦ ∑ i ∈ Finset.range k, ρ (σ ^ i) x
    have hSn : S n = 0 := by
      calc S n = ∑ i : Fin n, ρ (σ ^ i.1) x := (Fin.sum_univ_eq_sum_range (fun i ↦ ρ (σ ^ i) x) n).symm
        _ = ∑ g : G, ρ g x := eFin.sum_comp (fun g ↦ ρ g x)
        _ = 0 := hx
    have hS_add (a b : ℕ) : S (a + b) = S a + ρ (σ ^ a) (S b) := by
      dsimp only [S]
      rw [Finset.sum_range_add, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_add, map_mul, mul_apply_eq_comp]
    have hS_mod (k : ℕ) : S (k % n) = S k := by
      have hdiv : ∀ q : ℕ, S (n * q + k % n) = S (k % n) := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, add_assoc, add_comm n (k % n), ← add_assoc,
            hS_add (n * q + k % n) n, hSn, map_zero, add_zero, ih]
      simpa [Nat.div_add_mod k n] using (hdiv (k / n)).symm
    let z₁ : Z1 ρ :=
      ⟨fun g ↦ S (eFin.symm g).1, continuous_of_discreteTopology, fun g₁ g₂ ↦ by
        have hg₁ : σ ^ (eFin.symm g₁).1 = g₁ := eFin.apply_symm_apply g₁
        have hg₂ : σ ^ (eFin.symm g₂).1 = g₂ := eFin.apply_symm_apply g₂
        have hmul_idx : (eFin.symm (g₁ * g₂)).1 = ((eFin.symm g₁).1 + (eFin.symm g₂).1) % n := by
          have hg₁₂ : σ ^ (eFin.symm (g₁ * g₂)).1 = g₁ * g₂ := eFin.apply_symm_apply (g₁ * g₂)
          have hpow : σ ^ (eFin.symm (g₁ * g₂)).1 = σ ^ ((eFin.symm g₁).1 + (eFin.symm g₂).1) := by
            rw [hg₁₂, pow_add, hg₁, hg₂]
          have hmod := (pow_eq_pow_iff_modEq (x := σ)).1 hpow
          change (eFin.symm (g₁ * g₂)).1 % n = ((eFin.symm g₁).1 + (eFin.symm g₂).1) % n at hmod
          rwa [Nat.mod_eq_of_lt (eFin.symm (g₁ * g₂)).2] at hmod
        change S (eFin.symm (g₁ * g₂)).1 = S (eFin.symm g₁).1 + ρ g₁ (S (eFin.symm g₂).1)
        rw [hmul_idx, hS_mod, hS_add, hg₁]⟩
    obtain ⟨m₀, hm₀⟩ := h1 z₁
    have h1lt : 1 < n := by omega
    have hidx1 : eFin.symm σ = ⟨1, h1lt⟩ := eFin.injective (by simp [eFin])
    have hσ_eq := hm₀ σ
    change S (eFin.symm σ).1 = ρ σ m₀ - m₀ at hσ_eq
    rw [hidx1] at hσ_eq
    have hS1 : S 1 = x := by simp [S]
    rw [hS1] at hσ_eq
    rw [hσ_eq]
    exact sub_mem_augSubmodule ρ σ m₀

/-- **Vanishing of `Ĥ⁻¹` for finite `p`-groups:** if `H¹(H, ρ) = 0` and `H²(H, ρ) = 0` for every
subgroup `H ≤ G` of a finite `p`-group `G`, then `Ĥ⁻¹(G, ρ) = 0`. -/
theorem hNeg1Tate_of_pGroup_of_forall_subgroup_h1_h2 {p : ℕ} [Fact p.Prime] (hp : IsPGroup p G)
    (ρ : Representation ℤ G V)
    (h12 : ∀ H : Subgroup G,
      IsTrivialH1 (ρ.comp H.subtype) ∧ Subsingleton (New.H2 (ρ.comp H.subtype)))
    {x : V} (hx : ∑ g : G, ρ g x = 0) :
    x ∈ augSubmodule ρ := by
  classical
  let M : DiscreteModule ℤ G := ofIntRep ρ
  suffices ∀ (n : ℕ) (H : Subgroup G), Nat.card H = n →
      ∀ y : V, ∑ g : H, ρ g.1 y = 0 → y ∈ augSubmodule (ρ.comp H.subtype) by
    have hx' : ∑ g : (⊤ : Subgroup G), ρ g.1 x = 0 := by
      rw [← (Subgroup.topEquiv (G := G)).toEquiv.sum_comp] at hx
      exact hx
    exact augSubmodule_comp_le (⊤ : Subgroup G).subtype ρ
      (this (Nat.card (⊤ : Subgroup G)) ⊤ rfl x hx')
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hH_card y hy
    by_cases h1 : n ≤ 1
    · have hH_pos : 0 < Nat.card H := Nat.card_pos
      have hH_eq1 : Nat.card H = 1 := by omega
      have : Subsingleton H := (Nat.card_eq_one_iff_unique.1 hH_eq1).1
      have hy0 : y = 0 := by
        have hsum := Fintype.sum_subsingleton (fun g : H ↦ ρ g.1 y) (1 : H)
        simpa [hy] using hsum.symm
      rw [hy0]; exact Submodule.zero_mem _
    · have hp_prime : p.Prime := Fact.out
      have hH_p : IsPGroup p H := hp.to_subgroup H
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hH_p
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        rw [hH_card, pow_zero] at hk
        omega
      obtain ⟨N, hN_card⟩ := Sylow.exists_subgroup_card_pow_prime p (G := H) (n := k - 1)
        (by rw [hk]; exact pow_dvd_pow p (by omega : k - 1 ≤ k))
      have hN_idx : N.index = p := by
        have hmul := N.card_mul_index
        rw [hN_card, hk, show k = (k - 1) + 1 by omega, pow_succ] at hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp_prime.pos (k - 1)) hmul
      have hN_norm : N.Normal := Subgroup.normal_of_index_eq_minFac_card <| by
        rw [hN_idx, hk, hp_prime.pow_minFac (by omega)]
      let N' : Subgroup G := N.map H.subtype
      let eN : N' ≃* N := (Subgroup.equivMapOfInjective N H.subtype H.subtype_injective).symm
      have heN_symm_val (u : N) : (eN.symm u).1 = H.subtype u.1 := rfl
      have heN_val (u : N') : H.subtype (eN u).1 = u.1 := by
        rw [← heN_symm_val (eN u), eN.symm_apply_apply]
      have hN'_card : Nat.card N' = p ^ (k - 1) := by
        rw [Nat.card_congr eN.toEquiv, hN_card]
      have hN'_lt : Nat.card N' < n := by
        rw [hN'_card, ← hH_card, hk]
        exact Nat.pow_lt_pow_right hp_prime.one_lt (by omega)
      let U : OpenNormalSubgroup H := ⟨⟨N, isOpen_discrete _⟩, hN_norm⟩
      have : IsCyclic (H ⧸ U.toSubgroup) :=
        isCyclic_of_prime_card (p := p) (by change Nat.card (H ⧸ N) = p; exact hN_idx)
      -- `H¹(H ⧸ N, V^N) = 0` directly from `H¹(H, V) = 0`
      have hH1_Q : IsTrivialH1 ((M.restrictTo H).fixedModule U).ρ := by
        intro f
        let fH : Z1 (ρ.comp H.subtype) :=
          ⟨fun g ↦ (f.1 (QuotientGroup.mk g)).1, continuous_of_discreteTopology, fun g₁ g₂ ↦ by
            have h := congrArg Subtype.val (f.2.2 (QuotientGroup.mk g₁) (QuotientGroup.mk g₂))
            exact h⟩
        obtain ⟨m₀, hm₀⟩ := (h12 H).1 fH
        have hm₀_fix : ∀ u : N, ρ (H.subtype u.1) m₀ = m₀ := fun u ↦ by
          have hu1 : (QuotientGroup.mk u.1 : H ⧸ U.toSubgroup) = 1 :=
            (QuotientGroup.eq_one_iff u.1).2 u.2
          have hf1_eq : f.1 1 = 0 := left_eq_add.1 (by
            simpa only [mul_one, map_one, one_apply_eq_self] using f.2.2 1 1)
          have hf1 : (f.1 1).1 = 0 := congrArg Subtype.val hf1_eq
          have h := hm₀ u.1
          change (f.1 (QuotientGroup.mk u.1)).1 = ρ (H.subtype u.1) m₀ - m₀ at h
          rw [hu1, hf1] at h
          exact sub_eq_zero.1 h.symm
        refine ⟨⟨m₀, hm₀_fix⟩, fun q ↦ ?_⟩
        refine QuotientGroup.induction_on q fun g ↦ Subtype.ext ?_
        exact hm₀ g
      -- `yN := N_N(y) ∈ V^N` has `N_{H/N}(yN) = N_H(y) = 0`
      let yN_val : V := ∑ u : N, ρ (H.subtype u.1) y
      have hyN_fix : ∀ u : N, ρ (H.subtype u.1) yN_val = yN_val := fun u ↦ by
        dsimp only [yN_val]
        rw [map_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun v ↦ ?_
        change ρ (H.subtype u.1) (ρ (H.subtype v.1) y) = ρ (H.subtype (u * v).1) y
        rw [← mul_apply_eq_comp, ← map_mul]; rfl
      let yN : ((M.restrictTo H).fixedModule U).V := ⟨yN_val, hyN_fix⟩
      have hyN_sum : ∑ q : H ⧸ U.toSubgroup, ((M.restrictTo H).fixedModule U).ρ q yN = 0 := by
        apply Subtype.ext
        have h1 : (∑ q : H ⧸ U.toSubgroup, ((M.restrictTo H).fixedModule U).ρ q yN).1 =
            ∑ q : H ⧸ U.toSubgroup, (((M.restrictTo H).fixedModule U).ρ q yN).1 :=
          map_sum (((M.restrictTo H).restrictTo N).ρ.invariants.subtype) _ _
        rw [h1]
        have hterm (q : H ⧸ U.toSubgroup) :
            (((M.restrictTo H).fixedModule U).ρ q yN).1 = ρ (H.subtype q.out) yN_val := by
          conv_lhs => rw [← QuotientGroup.out_eq' q]
          rfl
        simp_rw [hterm]
        have hsum := sum_eq_sum_quotient_norm (H := H) N (ρ.comp H.subtype) y
        exact hsum.symm.trans hy
      have hyN_mem : yN ∈ augSubmodule ((M.restrictTo H).fixedModule U).ρ :=
        hNeg1Tate_of_isCyclic_of_isTrivialH1 _ hH1_Q hyN_sum
      -- Lift every element of `augSubmodule (H ⧸ N, V^N)` along `N_N` into `N_N(augSubmodule (H, V))`!
      have h_lift : ∀ w ∈ augSubmodule ((M.restrictTo H).fixedModule U).ρ,
          ∃ r ∈ augSubmodule (ρ.comp H.subtype), ∑ u : N, ρ (H.subtype u.1) r = w.1 := by
        intro w hw
        refine Submodule.span_induction (p := fun w _ ↦
          ∃ r ∈ augSubmodule (ρ.comp H.subtype), ∑ u : N, ρ (H.subtype u.1) r = w.1)
          ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨q, v, rfl⟩
          refine QuotientGroup.induction_on q fun g ↦ ?_
          -- Since `v ∈ V^N` and `Ĥ⁰(N', V) = 0`, write `v.1 = N_N(z)` for some `z : V`!
          have hv_N' : ∀ u : N', ρ u.1 v.1 = v.1 := fun u ↦ by
            have h := v.2 (eN u)
            change ρ (H.subtype (eN u).1) v.1 = v.1 at h
            rwa [heN_val u] at h
          have h12_N' : ∀ K : Subgroup N',
              IsTrivialH1 ((ρ.comp N'.subtype).comp K.subtype) ∧
                Subsingleton (New.H2 ((ρ.comp N'.subtype).comp K.subtype)) := by
            intro K
            let K' : Subgroup G := K.map N'.subtype
            let eK : K' ≃* K := (Subgroup.equivMapOfInjective K N'.subtype N'.subtype_injective).symm
            have heK_symm_val (u : K) : (eK.symm u).1 = N'.subtype u.1 := rfl
            have heK_val (u : K') : N'.subtype (eK u).1 = u.1 := by
              rw [← heK_symm_val (eK u), eK.symm_apply_apply]
            refine ⟨fun f ↦ ?_, ?_⟩
            · let f' : Z1 (ρ.comp K'.subtype) :=
                ⟨fun u ↦ f.1 (eK u), continuous_of_discreteTopology, fun u₁ u₂ ↦ by
                  have h := f.2.2 (eK u₁) (eK u₂)
                  rw [← map_mul eK] at h
                  change f.1 (eK (u₁ * u₂)) = f.1 (eK u₁) + ρ u₁.1 (f.1 (eK u₂))
                  rw [← heK_val u₁]; exact h⟩
              obtain ⟨m₀, hm₀⟩ := (h12 K').1 f'
              refine ⟨m₀, fun u ↦ ?_⟩
              have h := hm₀ (eK.symm u)
              change f.1 (eK (eK.symm u)) = ρ (eK.symm u).1 m₀ - m₀ at h
              rw [eK.apply_symm_apply, heK_symm_val] at h; exact h
            · have : Subsingleton (New.H2 (ρ.comp K'.subtype)) := (h12 K').2
              let eH2 : New.H2 ((ρ.comp N'.subtype).comp K.subtype) ≃ New.H2 (ρ.comp K'.subtype) :=
                { toFun := pairMapH2 ⟨eK.toMonoidHom, continuous_of_discreteTopology⟩ LinearMap.id
                    (fun a b ↦ by change ρ (N'.subtype (eK a).1) b = ρ a.1 b; rw [heK_val])
                  invFun := pairMapH2 ⟨eK.symm.toMonoidHom, continuous_of_discreteTopology⟩ LinearMap.id
                    (fun a b ↦ by change ρ (eK.symm a).1 b = ρ (N'.subtype a.1) b; rw [heK_symm_val])
                  left_inv := fun α ↦ by
                    induction α using Submodule.Quotient.induction_on with | H z =>
                    apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨a, b⟩
                    exact congrArg z.1 (Prod.ext (eK.apply_symm_apply a) (eK.apply_symm_apply b))
                  right_inv := fun α ↦ by
                    induction α using Submodule.Quotient.induction_on with | H z =>
                    apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨a, b⟩
                    exact congrArg z.1 (Prod.ext (eK.symm_apply_apply a) (eK.symm_apply_apply b)) }
              exact eH2.subsingleton
          obtain ⟨z, hz⟩ := h0Tate_of_pGroup_of_forall_subgroup_h1_h2 (hp.to_subgroup N')
            (ρ.comp N'.subtype) h12_N' v.1 hv_N'
          have hz_N : ∑ u : N, ρ (H.subtype u.1) z = v.1 := by
            rw [← eN.toEquiv.sum_comp]
            simpa [heN_val] using hz
          refine ⟨ρ (H.subtype g) z - z, sub_mem_augSubmodule (ρ.comp H.subtype) g z, ?_⟩
          have hconj : ∑ u : N, ρ (H.subtype u.1) (ρ (H.subtype g) z) =
              ρ (H.subtype g) (∑ u : N, ρ (H.subtype u.1) z) := by
            rw [map_sum]
            let eConj : N ≃ N :=
              { toFun := fun u ↦ ⟨g⁻¹ * u.1 * g, hN_norm.conj_mem' u.1 u.2 g⟩
                invFun := fun u ↦ ⟨g * u.1 * g⁻¹, hN_norm.conj_mem u.1 u.2 g⟩
                left_inv := fun u ↦ Subtype.ext (by group)
                right_inv := fun u ↦ Subtype.ext (by group) }
            refine Fintype.sum_equiv eConj _ _ fun u ↦ ?_
            change ρ (H.subtype u.1) (ρ (H.subtype g) z) =
              ρ (H.subtype g) (ρ (H.subtype (g⁻¹ * u.1 * g)) z)
            rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
              ← map_mul]
            congr 2; group
          simp only [map_sub, Finset.sum_sub_distrib, hconj, hz_N]
          rfl
        · exact ⟨0, Submodule.zero_mem _, by simp; rfl⟩
        · rintro _ _ _ _ ⟨r₁, hr₁, h1⟩ ⟨r₂, hr₂, h2⟩
          exact ⟨r₁ + r₂, Submodule.add_mem _ hr₁ hr₂, by
            simp only [map_add, Finset.sum_add_distrib]
            exact congrArg₂ (· + ·) h1 h2⟩
        · rintro a _ _ ⟨r, hr, h1⟩
          exact ⟨a • r, Submodule.smul_mem _ a hr, by
            simp only [map_zsmul, ← Finset.smul_sum]
            exact congrArg (a • ·) h1⟩
      obtain ⟨r, hr_aug, hr_sum⟩ := h_lift yN hyN_mem
      have hdiff_sum : ∑ u : N', ρ u.1 (y - r) = 0 := by
        have h1 : ∑ u : N, ρ (H.subtype u.1) (y - r) = 0 := by
          simp only [map_sub, Finset.sum_sub_distrib]
          exact sub_eq_zero.2 hr_sum.symm
        rw [← eN.toEquiv.sum_comp] at h1
        simpa [heN_val] using h1
      have hdiff_mem : y - r ∈ augSubmodule (ρ.comp N'.subtype) :=
        ih (Nat.card N') hN'_lt N' rfl (y - r) hdiff_sum
      have hle : augSubmodule (ρ.comp N'.subtype) ≤ augSubmodule (ρ.comp H.subtype) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨u, v, rfl⟩
        have h1 : (ρ.comp N'.subtype) u v - v = ρ (H.subtype (eN u).1) v - v := by
          change ρ u.1 v - v = _
          rw [heN_val]
        rw [h1]
        exact sub_mem_augSubmodule (ρ.comp H.subtype) (eN u).1 v
      have hadd := Submodule.add_mem _ (hle hdiff_mem) hr_aug
      simpa using hadd

/-- **General cohomological triviality (`Ĥ⁻¹ = 0`):** for ANY finite discrete group `G` and ANY
representation `ρ : Representation ℤ G V`, if `H¹(H, ρ) = 0` and `H²(H, ρ) = 0` for every subgroup
`H ≤ G`, then `Ĥ⁻¹(G, ρ) = 0` (`∑ g : G, ρ g x = 0 → x ∈ augSubmodule ρ`). -/
theorem hNeg1Tate_of_forall_subgroup_h1_h2 (ρ : Representation ℤ G V)
    (h12 : ∀ H : Subgroup G,
      IsTrivialH1 (ρ.comp H.subtype) ∧ Subsingleton (New.H2 (ρ.comp H.subtype)))
    {x : V} (hx : ∑ g : G, ρ g x = 0) :
    x ∈ augSubmodule ρ := by
  classical
  let I : Ideal ℤ :=
    { carrier := {k : ℤ | k • x ∈ augSubmodule ρ}
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b) • x ∈ augSubmodule ρ
        rw [add_smul]; exact Submodule.add_mem _ ha hb
      zero_mem' := by change (0 : ℤ) • x ∈ augSubmodule ρ; simp
      smul_mem' := fun c {a} ha ↦ by
        change (c * a) • x ∈ augSubmodule ρ
        rw [mul_smul]
        exact Submodule.smul_mem _ c ha }
  let g₀ : ℤ := Submodule.IsPrincipal.generator I
  let d : ℕ := g₀.natAbs
  have hd_dvd_of_mem {n : ℕ} (hn : (n : ℤ) ∈ I) : d ∣ n := by
    have hmem : (n : ℤ) ∈ Ideal.span {g₀} := by
      simpa [g₀, Submodule.IsPrincipal.span_singleton_generator] using hn
    rw [Ideal.mem_span_singleton] at hmem
    exact Int.natAbs_dvd_natAbs.2 hmem
  have hd_eq_one : d = 1 := by
    by_contra hd1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have h12_P : ∀ H : Subgroup P.toSubgroup,
        IsTrivialH1 ((ρ.comp P.toSubgroup.subtype).comp H.subtype) ∧
          Subsingleton (New.H2 ((ρ.comp P.toSubgroup.subtype).comp H.subtype)) := by
      intro H
      let H' : Subgroup G := H.map P.toSubgroup.subtype
      let eH : H' ≃* H := (Subgroup.equivMapOfInjective H P.toSubgroup.subtype
        P.toSubgroup.subtype_injective).symm
      have heH_symm_val (u : H) : (eH.symm u).1 = P.toSubgroup.subtype u.1 := rfl
      have heH_val (u : H') : P.toSubgroup.subtype (eH u).1 = u.1 := by
        rw [← heH_symm_val (eH u), eH.symm_apply_apply]
      refine ⟨fun f ↦ ?_, ?_⟩
      · let f' : Z1 (ρ.comp H'.subtype) :=
          ⟨fun u ↦ f.1 (eH u), continuous_of_discreteTopology, fun u₁ u₂ ↦ by
            have h := f.2.2 (eH u₁) (eH u₂)
            rw [← map_mul eH] at h
            change f.1 (eH (u₁ * u₂)) = f.1 (eH u₁) + ρ u₁.1 (f.1 (eH u₂))
            rw [← heH_val u₁]; exact h⟩
        obtain ⟨m₀, hm₀⟩ := (h12 H').1 f'
        refine ⟨m₀, fun u ↦ ?_⟩
        have h := hm₀ (eH.symm u)
        change f.1 (eH (eH.symm u)) = ρ (eH.symm u).1 m₀ - m₀ at h
        rw [eH.apply_symm_apply, heH_symm_val] at h; exact h
      · have : Subsingleton (New.H2 (ρ.comp H'.subtype)) := (h12 H').2
        let eH2 : New.H2 ((ρ.comp P.toSubgroup.subtype).comp H.subtype) ≃
            New.H2 (ρ.comp H'.subtype) :=
          { toFun := pairMapH2 ⟨eH.toMonoidHom, continuous_of_discreteTopology⟩ LinearMap.id
              (fun a b ↦ by change ρ (P.toSubgroup.subtype (eH a).1) b = ρ a.1 b; rw [heH_val])
            invFun := pairMapH2 ⟨eH.symm.toMonoidHom, continuous_of_discreteTopology⟩ LinearMap.id
              (fun a b ↦ by change ρ (eH.symm a).1 b = ρ (P.toSubgroup.subtype a.1) b; rw [heH_symm_val])
            left_inv := fun α ↦ by
              induction α using Submodule.Quotient.induction_on with | H z =>
              apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨a, b⟩
              exact congrArg z.1 (Prod.ext (eH.apply_symm_apply a) (eH.apply_symm_apply b))
            right_inv := fun α ↦ by
              induction α using Submodule.Quotient.induction_on with | H z =>
              apply congrArg Submodule.Quotient.mk; apply Subtype.ext; funext ⟨a, b⟩
              exact congrArg z.1 (Prod.ext (eH.symm_apply_apply a) (eH.symm_apply_apply b)) }
        exact eH2.subsingleton
    let yP : V := ∑ q : G ⧸ P.toSubgroup, ρ q.out⁻¹ x
    have hyP_sum : ∑ u : P.toSubgroup, ρ u.1 yP = 0 :=
      (sum_right_coset_norm P.toSubgroup ρ x).trans hx
    have hyP_mem : yP ∈ augSubmodule ρ :=
      augSubmodule_comp_le P.toSubgroup.subtype ρ
        (hNeg1Tate_of_pGroup_of_forall_subgroup_h1_h2 P.isPGroup
          (ρ.comp P.toSubgroup.subtype) h12_P hyP_sum)
    have hdiff_mem : yP - (P.toSubgroup.index : ℤ) • x ∈ augSubmodule ρ := by
      have heq : yP - (P.toSubgroup.index : ℤ) • x =
          ∑ q : G ⧸ P.toSubgroup, (ρ q.out⁻¹ x - x) := by
        dsimp only [yP]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          ← Nat.card_eq_fintype_card, show Nat.card (G ⧸ P.toSubgroup) = P.toSubgroup.index from rfl,
          natCast_zsmul]
      rw [heq]
      exact Submodule.sum_mem _ fun q _ ↦ sub_mem_augSubmodule ρ q.out⁻¹ x
    have hidx_mem : (P.toSubgroup.index : ℤ) ∈ I := by
      change (P.toSubgroup.index : ℤ) • x ∈ augSubmodule ρ
      have hsub := Submodule.sub_mem _ hyP_mem hdiff_mem
      simpa using hsub
    have hp_dvd_idx : p ∣ P.toSubgroup.index := hpd.trans (hd_dvd_of_mem hidx_mem)
    exact P.not_dvd_index hp_dvd_idx
  have h1_mem : (1 : ℤ) ∈ I := by
    have hunit : IsUnit g₀ := Int.isUnit_iff_natAbs_eq.2 hd_eq_one
    have hgen : g₀ ∈ I := Submodule.IsPrincipal.generator_mem I
    rcases Int.isUnit_iff.1 hunit with h1 | hneg
    · exact h1 ▸ hgen
    · simpa [hneg] using I.neg_mem hgen
  have h1' : (1 : ℤ) • x ∈ augSubmodule ρ := h1_mem
  simpa using h1'

end TateHNeg1Vanishing

end DiscreteModule

end New
