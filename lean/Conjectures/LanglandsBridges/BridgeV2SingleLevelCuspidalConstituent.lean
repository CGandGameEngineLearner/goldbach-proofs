import Mathlib

theorem sl_proj {V : Type} [AddCommGroup V] [Module ℂ V]
    (P : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V) (hpos : ∀ x : V, x ≠ 0 → 0 < (P x x).re)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] (x : V) :
    ∃ k ∈ U, ∀ u ∈ U, P u (x - k) = 0 := by
  let b := Module.finBasis ℂ U
  have hsp : ∀ y : V, (∀ i, P (b i : V) y = 0) → ∀ u ∈ U, P u y = 0 := by
    intro y hy u hu
    have h1 : (⟨u, hu⟩ : U) ∈ Submodule.span ℂ (Set.range b) := by
      rw [b.span_eq]
      exact Submodule.mem_top
    have h2 : ∀ z ∈ Submodule.span ℂ (Set.range b), P (z : V) y = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hy i
      | zero => simp
      | add z w _ _ h3 h4 => rw [Submodule.coe_add, map_add, LinearMap.add_apply, h3, h4, add_zero]
      | smul c z _ h3 => rw [Submodule.coe_smul, map_smulₛₗ, LinearMap.smul_apply, h3, smul_zero]
    exact h2 _ h1
  let T : U →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
    LinearMap.pi fun i => (P (b i : V)).comp U.subtype
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro k hk
    have h1 := hsp k (fun i => congrFun hk i) k k.2
    by_contra hne
    have h2 := hpos k (fun h => hne (Subtype.ext h))
    rw [h1] at h2
    exact lt_irrefl _ h2
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
  obtain ⟨k, hk⟩ := hsurj fun i => P (b i : V) x
  refine ⟨k, k.2, hsp _ fun i => ?_⟩
  rw [map_sub, sub_eq_zero]
  exact (congrFun hk i).symm

theorem sl_fin {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (L L' : Subgroup G)
    (hc : IsCompact (L : Set G)) (ho : IsOpen (L' : Set G)) (f : G → ℂ)
    (hf : ∀ g ∈ L', (fun x => f (x*g)) = f) :
    {h : G → ℂ | ∃ l ∈ L, h = fun x => f (x*l)}.Finite := by
  have : DiscreteTopology (G ⧸ L') := QuotientGroup.discreteTopology ho
  have h1 : ((fun g : G => (g : G ⧸ L')) '' (L : Set G)).Finite :=
    (hc.image QuotientGroup.continuous_mk).finite_of_discrete
  refine (h1.image fun y : G ⧸ L' => fun x => f (x * y.out)).subset ?_
  rintro _ ⟨l, hl, rfl⟩
  refine ⟨(l : G ⧸ L'), ⟨l, hl, rfl⟩, ?_⟩
  have h2 : l⁻¹ * (l : G ⧸ L').out ∈ L' := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  funext x
  have h3 := congrFun (hf _ h2) (x * l)
  have h4 : x * l * (l⁻¹ * (l : G ⧸ L').out) = x * (l : G ⧸ L').out := by group
  simp only [h4] at h3
  exact h3

theorem sl_avg {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (R : G → V →ₗ[ℂ] V)
    (Rm : ∀ g h x, R g (R h x) = R (g*h) x) (R1 : ∀ x, R 1 x = x)
    (P : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V)
    (RP : ∀ g x y, P (R g x) (R g y) = P x y) (J : Subgroup G) (UJ : Submodule ℂ V)
    (hUJ : ∀ v, v ∈ UJ ↔ ∀ j ∈ J, R j v = v)
    (horb : ∀ z : V, {o : V | ∃ l ∈ J, o = R l z}.Finite)
    (W : Submodule ℂ V) (hW : ∀ g, ∀ v ∈ W, R g v ∈ W) (y : V) (hy : y ∈ UJ)
    (hk : ∀ u ∈ W ⊓ UJ, P u y = 0) : ∀ z ∈ W, P z y = 0 := by
  classical
  intro z hz
  have hfin := horb z
  let O := hfin.toFinset
  have hO : ∀ o, o ∈ O ↔ ∃ l ∈ J, o = R l z := fun o => Set.Finite.mem_toFinset _
  have hstab : ∀ g ∈ J, ∀ o ∈ O, R g o ∈ O := by
    intro g hg o ho
    obtain ⟨l, hl, rfl⟩ := (hO o).1 ho
    exact (hO _).2 ⟨g*l, J.mul_mem hg hl, Rm _ _ _⟩
  have hZU : (∑ o ∈ O, o) ∈ W ⊓ UJ := by
    refine ⟨Submodule.sum_mem _ fun o ho => ?_, (hUJ _).2 fun g hg => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := (hO o).1 ho
      exact hW l z hz
    · rw [map_sum]
      refine Finset.sum_nbij' (R g) (R g⁻¹) (hstab g hg) (hstab _ (J.inv_mem hg)) ?_ ?_ ?_
      · intro o _
        rw [Rm, inv_mul_cancel, R1]
      · intro o _
        rw [Rm, mul_inv_cancel, R1]
      · intro o _
        rfl
  have h0 := hk _ hZU
  rw [map_sum, LinearMap.sum_apply] at h0
  have hr : ∀ o ∈ O, P o y = P z y := by
    intro o ho
    obtain ⟨l, hl, rfl⟩ := (hO o).1 ho
    have h1 := RP l z y
    rwa [(hUJ y).1 hy l hl] at h1
  rw [Finset.sum_congr rfl hr, Finset.sum_const, nsmul_eq_mul] at h0
  have hzO : z ∈ O := (hO z).2 ⟨1, J.one_mem, (R1 z).symm⟩
  exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hzO))

theorem sl_gen {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (R : G → V →ₗ[ℂ] V)
    (Rm : ∀ g h x, R g (R h x) = R (g*h) x) (R1 : ∀ x, R 1 x = x)
    (P : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V)
    (hP0 : ∀ y : V, P y y = 0 → y = 0)
    (RP : ∀ g x y, P (R g x) (R g y) = P x y) (F : V)
    (hF : ∀ v, v ∈ Submodule.span ℂ (Set.range fun g => R g F))
    (W : Submodule ℂ V) (hW : ∀ g, ∀ v ∈ W, R g v ∈ W) (w : V) (hw : w ∈ W)
    (hz : ∀ z ∈ W, P z (F - w) = 0) :
    Submodule.span ℂ (Set.range fun g => R g w) = W ∧
      ∀ (n : ℕ) (r : Fin n → G) (c : Fin n → ℂ) (b : ℂ),
        ∑ i, c i • R (r i) F = b • F → ∑ i, c i • R (r i) w = b • w := by
  have perp : ∀ y, (∀ z ∈ W, P z y = 0) → ∀ g, ∀ z ∈ W, P z (R g y) = 0 := by
    intro y hy g z hz
    have h2 : z = R g (R g⁻¹ z) := by rw [Rm, mul_inv_cancel, R1]
    rw [h2, RP]
    exact hy _ (hW _ _ hz)
  have hle : Submodule.span ℂ (Set.range fun g => R g w) ≤ W := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    exact hW g w hw
  constructor
  · refine le_antisymm hle fun v hv => ?_
    have h1 : ∀ v, v ∈ Submodule.span ℂ (Set.range fun g => R g F) →
        ∃ a ∈ Submodule.span ℂ (Set.range fun g => R g w), ∀ z ∈ W, P z (v - a) = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        refine ⟨R g w, Submodule.subset_span ⟨g, rfl⟩, fun z hzW => ?_⟩
        have h2 := perp _ hz g z hzW
        rwa [map_sub] at h2
      | zero => exact ⟨0, Submodule.zero_mem _, fun z _ => by rw [sub_zero, map_zero]⟩
      | add a b _ _ iha ihb =>
        obtain ⟨u, hu, h2⟩ := iha
        obtain ⟨v, hv, h3⟩ := ihb
        exact ⟨u + v, Submodule.add_mem _ hu hv, fun z hzW => by
          rw [add_sub_add_comm, map_add, h2 z hzW, h3 z hzW, add_zero]⟩
      | smul c a _ iha =>
        obtain ⟨u, hu, h2⟩ := iha
        exact ⟨c • u, Submodule.smul_mem _ c hu, fun z hzW => by
          rw [← smul_sub, map_smul, h2 z hzW, smul_zero]⟩
    obtain ⟨a, ha, h2⟩ := h1 v (hF v)
    have h3 : v - a ∈ W := W.sub_mem hv (hle ha)
    rw [sub_eq_zero.1 (hP0 _ (h2 _ h3))]
    exact ha
  · intro n r c b h
    let T : V →ₗ[ℂ] V := ∑ i, c i • R (r i) - b • LinearMap.id
    have hTs : ∀ v, T v = ∑ i, c i • R (r i) v - b • v := by
      intro v
      show (∑ i, c i • R (r i) - b • LinearMap.id : V →ₗ[ℂ] V) v = _
      rw [LinearMap.sub_apply, LinearMap.sum_apply]
      rfl
    have hTF : T F = 0 := by rw [hTs, h, sub_self]
    have hTW : T w ∈ W := by
      rw [hTs]
      exact W.sub_mem (Submodule.sum_mem _ fun i _ => W.smul_mem _ (hW _ _ hw)) (W.smul_mem _ hw)
    have hTp : ∀ z ∈ W, P z (T (F - w)) = 0 := by
      intro z hzW
      rw [hTs, map_sub, map_sum, map_smul, hz z hzW, smul_zero, sub_zero]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, perp _ hz (r i) z hzW, smul_zero]
    have hTw : T w = 0 := by
      apply hP0
      have h1 := hTp _ hTW
      rw [map_sub, hTF, zero_sub, map_neg] at h1
      exact neg_eq_zero.1 h1
    rw [hTs] at hTw
    exact sub_eq_zero.1 hTw

theorem sl_core {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (R : G → V →ₗ[ℂ] V)
    (Rm : ∀ g h x, R g (R h x) = R (g*h) x) (R1 : ∀ x, R 1 x = x)
    (P : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V)
    (hpos : ∀ x : V, x ≠ 0 → 0 < (P x x).re)
    (RP : ∀ g x y, P (R g x) (R g y) = P x y) (J : Subgroup G) (UJ : Submodule ℂ V)
    (hUJ : ∀ v, v ∈ UJ ↔ ∀ j ∈ J, R j v = v) [FiniteDimensional ℂ UJ]
    (horb : ∀ z : V, {o : V | ∃ l ∈ J, o = R l z}.Finite) (F : V) (hF0 : F ≠ 0) (hFU : F ∈ UJ)
    (hF : ∀ v, v ∈ Submodule.span ℂ (Set.range fun g => R g F)) :
    ∃ (W : Submodule ℂ V) (w : V), (∀ g, ∀ v ∈ W, R g v ∈ W) ∧ w ∈ W ∧ w ∈ UJ ∧ w ≠ 0 ∧
      Submodule.span ℂ (Set.range fun g => R g w) = W ∧
      (∀ W' : Submodule ℂ V, (∀ g, ∀ v ∈ W', R g v ∈ W') → W' ≠ ⊥ → W' ≤ W → W' = W) ∧
      ∀ (n : ℕ) (r : Fin n → G) (c : Fin n → ℂ) (b : ℂ),
        ∑ i, c i • R (r i) F = b • F → ∑ i, c i • R (r i) w = b • w := by
  classical
  have hP0 : ∀ y : V, P y y = 0 → y = 0 := by
    intro y h
    by_contra hne
    have h1 := hpos y hne
    rw [h] at h1
    exact lt_irrefl _ h1
  let stable : Submodule ℂ V → Prop := fun W => ∀ g, ∀ v ∈ W, R g v ∈ W
  have hex : ∃ n : ℕ, ∃ W, stable W ∧ W ≠ ⊥ ∧
      Module.finrank ℂ (W ⊓ UJ : Submodule ℂ V) = n :=
    ⟨_, ⊤, fun g v _ => Submodule.mem_top, fun h => hF0 (by
      have h1 : F ∈ (⊤ : Submodule ℂ V) := Submodule.mem_top
      rw [h] at h1
      exact (Submodule.mem_bot ℂ).1 h1), rfl⟩
  obtain ⟨W, hW, hWne, hWn⟩ := Nat.find_spec hex
  have hfd : FiniteDimensional ℂ (W ⊓ UJ : Submodule ℂ V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  obtain ⟨w, hwU, h⟩ := sl_proj P hpos (W ⊓ UJ) F
  have hwP := sl_avg R Rm R1 P RP J UJ hUJ horb W hW _ (UJ.sub_mem hFU hwU.2) h
  obtain ⟨hWe, hH⟩ := sl_gen R Rm R1 P hP0 RP F hF W hW w hwU.1 hwP
  refine ⟨W, w, hW, hwU.1, hwU.2, ?_, hWe, ?_, hH⟩
  · intro h
    apply hWne
    rw [eq_bot_iff, ← hWe, h]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    exact map_zero (R g)
  · intro W' h1 h2 h3
    have h4 : (W' ⊓ UJ : Submodule ℂ V) = W ⊓ UJ :=
      Submodule.eq_of_le_of_finrank_le (inf_le_inf_right UJ h3) (by
        rw [hWn]
        exact Nat.find_min' hex ⟨W', h1, h2, rfl⟩)
    have h5 : w ∈ W' ⊓ UJ := by rw [h4]; exact hwU
    refine le_antisymm h3 ?_
    rw [← hWe]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    exact h1 g w h5.1

theorem sl_cen {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (R : G → V →ₗ[ℂ] V)
    (Rm : ∀ g h x, R g (R h x) = R (g*h) x) (J : Subgroup G) (UJ : Submodule ℂ V)
    (hUJ : ∀ v, v ∈ UJ ↔ ∀ j ∈ J, R j v = v) [FiniteDimensional ℂ UJ]
    (W : Submodule ℂ V) (hW : ∀ g, ∀ v ∈ W, R g v ∈ W) (w : V) (hwU : w ∈ W ⊓ UJ) (hw0 : w ≠ 0)
    (hirr : ∀ W' : Submodule ℂ V, (∀ g, ∀ v ∈ W', R g v ∈ W') → W' ≠ ⊥ → W' ≤ W → W' = W)
    (z : Subgroup.center G) : ∃ c : ℂ, ∀ v ∈ W, R z.val v = c • v := by
  have hzc : ∀ g v, R z.val (R g v) = R g (R z.val v) := by
    intro g v
    rw [Rm, Rm, Subgroup.mem_center_iff.1 z.2 g]
  have hfd : FiniteDimensional ℂ (W ⊓ UJ : Submodule ℂ V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hnt : Nontrivial (W ⊓ UJ : Submodule ℂ V) :=
    ⟨⟨⟨w, hwU⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩
  let T : Module.End ℂ (W ⊓ UJ : Submodule ℂ V) := (R z.val).restrict (by
    intro v hv
    exact ⟨hW _ _ hv.1, (hUJ _).2 fun j hj => by rw [← hzc, (hUJ v).1 hv.2 j hj]⟩)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
  have hu1 : R z.val u.val = c • u.val := congrArg Subtype.val hu.apply_eq_smul
  let W' : Submodule ℂ V := W ⊓ LinearMap.ker (R z.val - c • LinearMap.id)
  have hW' : ∀ v, v ∈ W' ↔ v ∈ W ∧ R z.val v = c • v := fun v =>
    and_congr Iff.rfl (LinearMap.mem_ker.trans sub_eq_zero)
  refine ⟨c, fun v hv => ((hW' v).1 ((hirr W' ?_ ?_ inf_le_left).ge hv)).2⟩
  · intro g v hv
    obtain ⟨h1, h2⟩ := (hW' v).1 hv
    exact (hW' _).2 ⟨hW g v h1, by rw [hzc, h2, map_smul]⟩
  · intro h
    have h1 : u.val ∈ W' := (hW' _).2 ⟨u.2.1, hu1⟩
    rw [h] at h1
    exact hu.2 (Subtype.ext ((Submodule.mem_bot ℂ).1 h1))

theorem Conjectures.LanglandsBridges.BridgeV2SingleLevelCuspidalConstituent : (by
  classical
  exact
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (Δ J : Subgroup G) (f : G → ℂ),
    let tr := fun g (h : G → ℂ) x => h (x*g)
    let fixed := fun h => ∀ j ∈ J, tr j h = h
    let V := Submodule.span ℂ (Set.range (fun g => tr g f))
    ∀ (P : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V),
    f ≠ 0 → IsOpen (J : Set G) → IsCompact (J : Set G) → fixed f →
    (∀ a ∈ Δ, ∀ x, f (a*x) = f x) →
    (∃ B : Finset G, ∀ h ∈ V, fixed h → ∀ x, h x ≠ 0 →
      ∃ a ∈ Δ, ∃ b ∈ B, ∃ j ∈ J, x = a*b*j) →
    (∀ x : V, x ≠ 0 → 0 < (P x x).re) →
    (∀ x y, P x y = star (P y x)) →
    (∀ g (x y u z : V), u.val = tr g x.val → z.val = tr g y.val → P u z = P x y) →
    ∃ (h : G → ℂ) (ω : ↥(Subgroup.center G) →* ℂˣ),
      let A := Submodule.span ℂ (Set.range (fun g => tr g h))
      h ≠ 0 ∧ fixed h ∧ A ≤ V ∧
      (∀ y ∈ A, ∀ g, tr g y ∈ A) ∧
      (∀ y ∈ A, y ≠ 0 → Submodule.span ℂ (Set.range (fun g => tr g y)) = A) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ z, ω z ^ m = 1) ∧
      (∀ z, ∀ y ∈ A, tr z.val y = (ω z : ℂ) • y) ∧
      (∀ (n : ℕ) (r : Fin n → G) (c : Fin n → ℂ) (b : ℂ),
        (∀ x, ∑ i, c i * f (x*r i) = b * f x) →
        ∀ x, ∑ i, c i * h (x*r i) = b * h x)) := by
  classical
  intro G _ _ _ Δ J f tr fixed V P hf0 hJo hJc hfJ hfΔ hB hpos hherm hPinv
  obtain ⟨B, hB⟩ := hB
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
  have hUf : FiniteDimensional ℂ UJ := by
    let i : UJ →ₗ[ℂ] (B → ℂ) :=
      { toFun := fun v b => v.val.val b.val
        map_add' := fun u v => rfl
        map_smul' := fun c v => rfl }
    refine Module.Finite.of_injective i ?_
    intro v v' hv
    apply sub_eq_zero.1
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_contra hx
    obtain ⟨b, hb, h⟩ := hUB (v - v').val (v - v').2 x hx
    exact hx (h.trans (sub_eq_zero.2 (congrFun hv ⟨b, hb⟩)))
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
  obtain ⟨W, w, hW, hwW, hwJ, hw0, hWe, hirr, hH⟩ :=
    sl_core R Rm R1 P hpos RP J UJ hUJ horb F hF0 hFU hF
  have hwU : w ∈ W ⊓ UJ := ⟨hwW, hwJ⟩
  have hmap : ∀ v : V, Submodule.span ℂ (Set.range fun g => tr g v.val) =
      (Submodule.span ℂ (Set.range fun g => R g v)).map V.subtype := by
    intro v
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hcen := fun z => sl_cen R Rm J UJ hUJ W hW w hwU hw0 hirr z
  choose ev hev using hcen
  have hinj : ∀ a b : ℂ, a • w = b • w → a = b := fun a b h => smul_left_injective ℂ hw0 h
  let ω : Subgroup.center G →* ℂˣ := MonoidHom.toHomUnits
    { toFun := ev
      map_one' := hinj _ _ (by
        rw [← hev 1 w hwU.1, one_smul]
        exact R1 w)
      map_mul' := fun a b => hinj _ _ (by
        rw [← hev (a*b) w hwU.1, mul_smul, ← hev b w hwU.1, ← hev a _ (hW _ _ hwU.1), Rm]
        rfl) }
  have hω : ∀ z, (ω z : ℂ) = ev z := fun z => rfl
  have hw1 : w.val ≠ 0 := fun h => hw0 (Subtype.ext h)
  obtain ⟨x0, hx0⟩ : ∃ x, w.val x ≠ 0 := by
    by_contra h
    push Not at h
    exact hw1 (funext h)
  have hrange : (Set.range ω).Finite := by
    have h1 : (Set.range fun z => (ω z : ℂ)).Finite := by
      refine (B.finite_toSet.image fun b => w.val b / w.val x0).subset ?_
      rintro _ ⟨z, rfl⟩
      have h2 : w.val (x0 * z.val) = ev z * w.val x0 :=
        congrFun (congrArg Subtype.val (hev z w hwU.1)) x0
      have h3 : w.val (x0 * z.val) ≠ 0 := by
        rw [h2]
        exact mul_ne_zero (ω z).ne_zero hx0
      obtain ⟨b, hb, h4⟩ := hUB w hwU.2 _ h3
      refine ⟨b, hb, ?_⟩
      show w.val b / w.val x0 = ev z
      rw [← h4, h2, mul_div_cancel_right₀ _ hx0]
    have h2 : (Units.val '' Set.range ω).Finite := by
      rw [← Set.range_comp]
      exact h1
    exact h2.of_finite_image Units.val_injective.injOn
  have hrf : Finite ω.range := hrange
  refine ⟨w.val, ω, hw1, fun j hj => congrArg Subtype.val ((hUJ w).1 hwU.2 j hj), ?_, ?_, ?_,
    ⟨Nat.card ω.range, Nat.card_pos, fun z => ?_⟩, ?_, ?_⟩
  · rw [hmap]
    exact Submodule.map_subtype_le _ _
  · rw [hmap, hWe]
    rintro _ ⟨v, hv, rfl⟩ g
    exact ⟨R g v, hW g v hv, rfl⟩
  · rw [hmap, hWe]
    rintro _ ⟨v, hv, rfl⟩ hv0
    refine (hmap v).trans ?_
    congr 1
    refine hirr _ ?_ (fun h => ?_) ?_
    · intro g u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨g', rfl⟩ := hu
        exact Submodule.subset_span ⟨g*g', (Rm g g' v).symm⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    · have h1 : v ∈ Submodule.span ℂ (Set.range fun g => R g v) := Submodule.subset_span ⟨1, R1 v⟩
      rw [h] at h1
      exact hv0 (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h1))
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨g, rfl⟩
      exact hW g v hv
  · have h1 := pow_card_eq_one' (x := (⟨ω z, z, rfl⟩ : ω.range))
    exact congrArg Subtype.val h1
  · intro z
    rw [hmap, hWe]
    rintro _ ⟨v, hv, rfl⟩
    exact congrArg Subtype.val (hev z v hv)
  · intro n r c b hfr x
    have hs : ∀ v : V, (∑ i, c i • R (r i) v).val x = ∑ i, c i * v.val (x * r i) := by
      intro v
      rw [Submodule.coe_sum, Finset.sum_apply]
      rfl
    have h1 := hH n r c b (by
      apply Subtype.ext
      funext y
      rw [Submodule.coe_sum, Finset.sum_apply]
      exact hfr y)
    rw [← hs, h1]
    rfl
