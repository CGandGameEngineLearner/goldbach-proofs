import Mathlib

/-!
Unimodularity of a restricted product `A = ∏'_v (H v, K v)` from the local
commensurability index equality `[K v : K v ∩ g⁻¹ K v g] = [g⁻¹ K v g : K v ∩ g⁻¹ K v g]`.
-/

namespace V4LRU.Unimodular
noncomputable section

open MeasureTheory Filter Topology
open scoped RestrictedProduct ENNReal

/-- If `K₀` is a compact open subgroup of a locally compact, second-countable, T2
topological group `A`, and for every `a : A` the commensurability indices
`[K₀ : K₀ ∩ a K₀ a⁻¹]` and `[a K₀ a⁻¹ : K₀ ∩ a K₀ a⁻¹]` agree, then every left Haar
measure on `A` is also right-invariant. -/
theorem isMulRightInvariant_of_commensurable
    {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A]
    (K₀ : Subgroup A) (hKo : IsOpen (K₀ : Set A)) (hKc : IsCompact (K₀ : Set A))
    (hidx : ∀ a : A,
      let Ka : Subgroup A := K₀.map (MulAut.conj a).toMonoidHom
      Nat.card (↥K₀ ⧸ (K₀ ⊓ Ka).subgroupOf K₀) =
      Nat.card (↥Ka ⧸ (K₀ ⊓ Ka).subgroupOf Ka))
    (m : Measure A) [m.IsHaarMeasure] :
    m.IsMulRightInvariant := by
  have hmeas_mul_eq : ∀ (H U : Subgroup A),
      IsOpen (U : Set A) → IsCompact (H : Set A) → U ≤ H →
      m (H : Set A) = (Nat.card (↥H ⧸ U.subgroupOf H) : ℝ≥0∞) * m (U : Set A) := by
    intro H U hUo hHc hUH
    have hfin : Finite (↥H ⧸ U.subgroupOf H) := by
      have hcov : (H : Set A) ⊆ ⋃ h : H, (fun x => h.val * x) '' (U : Set A) := by
        intro x hx; exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, 1, U.one_mem, mul_one x⟩
      obtain ⟨s, hs⟩ := hHc.elim_finite_subcover
        (fun h : H => (fun x => h.val * x) '' (U : Set A))
        (fun h => (isOpenMap_mul_left h.val) _ hUo) hcov
      refine Finite.of_surjective (fun h : s => (QuotientGroup.mk h.val : ↥H ⧸ U.subgroupOf H))
        fun q => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨h, hh, u, hu, hhu⟩ := Set.mem_iUnion₂.mp (hs x.property)
      refine ⟨⟨h, hh⟩, QuotientGroup.eq.mpr ?_⟩
      change h.val⁻¹ * x.val ∈ U
      have : h.val⁻¹ * x.val = u := by rw [← hhu, inv_mul_cancel_left]
      rwa [this]
    have : Fintype (↥H ⧸ U.subgroupOf H) := Fintype.ofFinite _
    let rep : ↥H ⧸ U.subgroupOf H → ↥H := fun q => (QuotientGroup.mk_surjective q).choose
    have hrep : ∀ q, QuotientGroup.mk (rep q) = q :=
      fun q => (QuotientGroup.mk_surjective q).choose_spec
    have hunion : (H : Set A) = ⋃ q : ↥H ⧸ U.subgroupOf H,
        (fun x => (rep q).val * x) '' (U : Set A) := by
      ext x
      constructor
      · intro hx
        let q : ↥H ⧸ U.subgroupOf H := QuotientGroup.mk ⟨x, hx⟩
        refine Set.mem_iUnion.mpr ⟨q, (rep q).val⁻¹ * x, ?_, mul_inv_cancel_left _ _⟩
        have heq : (QuotientGroup.mk (rep q) : ↥H ⧸ U.subgroupOf H) =
            QuotientGroup.mk ⟨x, hx⟩ := hrep q
        have hmem : (rep q)⁻¹ * ⟨x, hx⟩ ∈ U.subgroupOf H := QuotientGroup.eq.mp heq
        exact hmem
      · intro hx
        obtain ⟨q, u, hu, rfl⟩ := Set.mem_iUnion.mp hx
        exact H.mul_mem (rep q).property (hUH hu)
    have hdisj : Pairwise fun q₁ q₂ : ↥H ⧸ U.subgroupOf H =>
        Disjoint ((fun x => (rep q₁).val * x) '' (U : Set A))
          ((fun x => (rep q₂).val * x) '' (U : Set A)) := by
      intro q₁ q₂ hne
      refine Set.disjoint_left.mpr fun x h1 h2 => hne ?_
      obtain ⟨u₁, hu₁, rfl⟩ := h1
      obtain ⟨u₂, hu₂, heq⟩ := h2
      rw [← hrep q₁, ← hrep q₂]
      refine QuotientGroup.eq.mpr ?_
      change (rep q₁).val⁻¹ * (rep q₂).val ∈ U
      have heq' : (rep q₂).val * u₂ = (rep q₁).val * u₁ := heq
      have : (rep q₁).val⁻¹ * (rep q₂).val = u₁ * u₂⁻¹ := by
        calc (rep q₁).val⁻¹ * (rep q₂).val
            = (rep q₁).val⁻¹ * ((rep q₂).val * u₂) * u₂⁻¹ := by group
          _ = (rep q₁).val⁻¹ * ((rep q₁).val * u₁) * u₂⁻¹ := by rw [heq']
          _ = u₁ * u₂⁻¹ := by group
      rw [this]
      exact U.mul_mem hu₁ (U.inv_mem hu₂)
    rw [hunion, measure_iUnion hdisj fun q => ((isOpenMap_mul_left (rep q).val) _ hUo).measurableSet]
    have hshift : ∀ q : ↥H ⧸ U.subgroupOf H,
        m ((fun x => (rep q).val * x) '' (U : Set A)) = m (U : Set A) := by
      intro q
      have : (fun x => (rep q).val * x) '' (U : Set A) =
          (fun x => (rep q).val⁻¹ * x) ⁻¹' (U : Set A) := by
        ext x; simp [inv_mul_eq_iff_eq_mul]
      rw [this]
      exact measure_preimage_mul m (rep q).val⁻¹ (U : Set A)
    simp only [hshift, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
  have hK₀_pos : 0 < m (K₀ : Set A) := hKo.measure_pos m ⟨1, K₀.one_mem⟩
  have hK₀_ne_top : m (K₀ : Set A) ≠ ∞ := hKc.measure_lt_top.ne
  refine ⟨fun a => ?_⟩
  let ma : Measure A := m.map (· * a)
  haveI : ma.IsHaarMeasure :=
    { toIsMulLeftInvariant :=
        ⟨fun g => by
          have hcomm : (fun x => g * x) ∘ (fun x => x * a) =
              (fun x => x * a) ∘ (fun x => g * x) := funext fun x => (mul_assoc g x a).symm
          calc ma.map (g * ·) = m.map ((g * ·) ∘ (· * a)) :=
                  Measure.map_map (continuous_const.mul continuous_id).measurable
                    (continuous_mul_const a).measurable
            _ = m.map ((· * a) ∘ (g * ·)) := by rw [hcomm]
            _ = (m.map (g * ·)).map (· * a) :=
                  (Measure.map_map (continuous_mul_const a).measurable
                    (continuous_const.mul continuous_id).measurable).symm
            _ = m.map (· * a) := by rw [map_mul_left_eq_self m g]⟩
      toIsOpenPosMeasure :=
        ⟨fun U hUo hUne => by
          rw [Measure.map_apply (continuous_mul_const a).measurable hUo.measurableSet]
          have hpos := (hUo.preimage (continuous_mul_const a)).measure_pos m
            (by
              obtain ⟨y, hy⟩ := hUne
              exact ⟨y * a⁻¹, by change y * a⁻¹ * a ∈ U; rwa [inv_mul_cancel_right]⟩)
          exact hpos.ne'⟩
      toIsFiniteMeasureOnCompacts :=
        ⟨fun K hK => by
          rw [Measure.map_apply (continuous_mul_const a).measurable hK.measurableSet]
          have hpre : (fun x => x * a) ⁻¹' K = (· * a⁻¹) '' K := by
            ext x; simp [mul_inv_eq_iff_eq_mul]
          rw [hpre]
          exact (hK.image (continuous_mul_const a⁻¹)).measure_lt_top⟩ }
  have hc : ma = Measure.haarScalarFactor ma m • m :=
    Measure.isMulLeftInvariant_eq_smul ma m
  have hKc_val : ma (K₀ : Set A) = m (K₀ : Set A) := by
    rw [Measure.map_apply (continuous_mul_const a).measurable hKo.measurableSet]
    have hpre : (fun x => x * a) ⁻¹' (K₀ : Set A) =
        (fun x => a * x) ⁻¹' ((K₀.map (MulAut.conj a).toMonoidHom : Subgroup A) : Set A) := by
      ext x; simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_map,
        MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · intro hx; exact ⟨x * a, hx, by group⟩
      · rintro ⟨y, hy, heq⟩
        have : x * a = y := by
          have h1 := congrArg (fun z => a⁻¹ * z) heq
          have h2 : y * a⁻¹ = x := by simpa [mul_assoc] using h1
          rw [← h2, inv_mul_cancel_right]
        rwa [this]
    rw [hpre, measure_preimage_mul m a]
    let Ka : Subgroup A := K₀.map (MulAut.conj a).toMonoidHom
    have hKao : IsOpen (Ka : Set A) := by
      have : (Ka : Set A) = (fun x => a⁻¹ * x * a) ⁻¹' (K₀ : Set A) := by
        ext x; simp only [Ka, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
          MulAut.conj_apply, Set.mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy
        · intro hx; exact ⟨a⁻¹ * x * a, hx, by group⟩
      rw [this]; exact hKo.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    have hKac : IsCompact (Ka : Set A) := by
      have : (Ka : Set A) = (fun y => a * y * a⁻¹) '' (K₀ : Set A) := by
        ext x; simp only [Ka, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
          MulAut.conj_apply, Set.mem_image]
      rw [this]
      exact hKc.image ((continuous_const.mul continuous_id).mul continuous_const)
    have hU_open : IsOpen ((K₀ ⊓ Ka : Subgroup A) : Set A) := hKo.inter hKao
    rw [hmeas_mul_eq Ka (K₀ ⊓ Ka) hU_open hKac inf_le_right,
        hmeas_mul_eq K₀ (K₀ ⊓ Ka) hU_open hKc inf_le_left,
        hidx a]
  have h1 : (Measure.haarScalarFactor ma m : ℝ≥0∞) * m (K₀ : Set A) = m (K₀ : Set A) := by
    have := congrArg (fun μ : Measure A => μ (K₀ : Set A)) hc
    change ma (K₀ : Set A) = (Measure.haarScalarFactor ma m : ℝ≥0∞) * m (K₀ : Set A) at this
    exact this.symm.trans hKc_val
  have hsc1 : (Measure.haarScalarFactor ma m : ℝ≥0∞) = 1 :=
    (ENNReal.mul_right_inj hK₀_pos.ne' hK₀_ne_top).mp (by
      rw [mul_comm]; simpa [mul_one] using h1)
  have hsc1' : Measure.haarScalarFactor ma m = 1 := by exact_mod_cast hsc1
  change ma = m
  rw [hc, hsc1', one_smul]

/-- Transfer local commensurability index equality to the restricted product `A`. -/
theorem restrictedProduct_commensurable_index
    {ι : Type*} [Countable ι]
    {G : ι → Type*} [∀ i, Group (G i)]
    (K : ∀ i, Subgroup (G i))
    (hlocal : ∀ i (g : G i),
      let Ki : Subgroup (G i) := (K i).map (MulAut.conj g).toMonoidHom
      Nat.card (↥(K i) ⧸ ((K i) ⊓ Ki).subgroupOf (K i)) =
      Nat.card (↥Ki ⧸ ((K i) ⊓ Ki).subgroupOf Ki))
    (a : RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite) :
    let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
    let K₀ : Subgroup A :=
      { carrier := {x | ∀ i, x i ∈ K i}
        one_mem' := fun i => (K i).one_mem
        mul_mem' := fun hx hy i => (K i).mul_mem (hx i) (hy i)
        inv_mem' := fun hx i => (K i).inv_mem (hx i) }
    let Ka : Subgroup A := K₀.map (MulAut.conj a).toMonoidHom
    Nat.card (↥K₀ ⧸ (K₀ ⊓ Ka).subgroupOf K₀) =
    Nat.card (↥Ka ⧸ (K₀ ⊓ Ka).subgroupOf Ka) := by
  classical
  intro A K₀ Ka
  let S : Finset ι := (Filter.eventually_cofinite.mp a.2).toFinset
  let Ki : ∀ i, Subgroup (G i) := fun i => (K i).map (MulAut.conj (a i)).toMonoidHom
  let Ui : ∀ i, Subgroup (G i) := fun i => K i ⊓ Ki i
  have hKa_mem : ∀ x : A, x ∈ Ka ↔ ∀ i, x i ∈ Ki i := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩ i; exact ⟨y i, hy i, rfl⟩
    · intro hx
      let y : A := a⁻¹ * x * a
      refine ⟨y, fun i => ?_, by change a * (a⁻¹ * x * a) * a⁻¹ = x; group⟩
      obtain ⟨z, hz, hze⟩ := hx i
      have : y i = z := by
        change (a i)⁻¹ * x i * a i = z
        rw [← hze]; change (a i)⁻¹ * (a i * z * (a i)⁻¹) * a i = z; group
      rwa [this]
  have houtside : ∀ i, i ∉ S → Ki i = K i := by
    intro i hi
    have hai : a i ∈ K i := by
      by_contra hnot
      exact hi ((Filter.eventually_cofinite.mp a.2).mem_toFinset.mpr hnot)
    ext x
    simp only [Ki, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (K i).mul_mem ((K i).mul_mem hai hy) ((K i).inv_mem hai)
    · intro hx
      exact ⟨(a i)⁻¹ * x * a i,
        (K i).mul_mem ((K i).mul_mem ((K i).inv_mem hai) hx) hai, by group⟩
  let φ₁ : (↥K₀ ⧸ (K₀ ⊓ Ka).subgroupOf K₀) →
      (∀ i : ↥S, ↥(K i.val) ⧸ (Ui i.val).subgroupOf (K i.val)) :=
    Quotient.lift (fun x i => QuotientGroup.mk ⟨x.val i.val, x.property i.val⟩) fun x y h => by
      funext i
      refine QuotientGroup.eq.mpr ?_
      have hxy : x⁻¹ * y ∈ (K₀ ⊓ Ka).subgroupOf K₀ :=
        QuotientGroup.eq.mp (Quotient.sound (s := QuotientGroup.leftRel _) h)
      exact ⟨hxy.1 i.val, (hKa_mem _).mp hxy.2 i.val⟩
  have hφ₁_bij : Function.Bijective φ₁ := by
    constructor
    · intro q₁ q₂ heq
      obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      refine QuotientGroup.eq.mpr ⟨fun i => (K i).mul_mem ((K i).inv_mem (x₁.property i)) (x₂.property i),
        (hKa_mem _).mpr fun i => ?_⟩
      by_cases hi : i ∈ S
      · exact (QuotientGroup.eq.mp (congrFun heq ⟨i, hi⟩)).2
      · rw [houtside i hi]
        exact (K i).mul_mem ((K i).inv_mem (x₁.property i)) (x₂.property i)
    · intro f
      let g : ∀ i, G i := fun i =>
        if hi : i ∈ S then (QuotientGroup.mk_surjective (f ⟨i, hi⟩)).choose.val else 1
      have hgK : ∀ i, g i ∈ K i := fun i => by
        by_cases hi : i ∈ S
        · simp only [g, dif_pos hi]; exact (QuotientGroup.mk_surjective (f ⟨i, hi⟩)).choose.property
        · simp only [g, dif_neg hi]; exact (K i).one_mem
      refine ⟨QuotientGroup.mk ⟨⟨g, Filter.Eventually.of_forall hgK⟩, hgK⟩, ?_⟩
      funext i
      change QuotientGroup.mk ⟨g i.val, hgK i.val⟩ = f i
      have he : (⟨g i.val, hgK i.val⟩ : ↥(K i.val)) =
          (QuotientGroup.mk_surjective (f i)).choose := Subtype.ext (dif_pos i.property)
      rw [he]
      exact (QuotientGroup.mk_surjective (f i)).choose_spec
  let φ₂ : (↥Ka ⧸ (K₀ ⊓ Ka).subgroupOf Ka) →
      (∀ i : ↥S, ↥(Ki i.val) ⧸ (Ui i.val).subgroupOf (Ki i.val)) :=
    Quotient.lift (fun x i => QuotientGroup.mk ⟨x.val i.val, (hKa_mem x.val).mp x.property i.val⟩)
      fun x y h => by
        funext i
        refine QuotientGroup.eq.mpr ?_
        have hxy : x⁻¹ * y ∈ (K₀ ⊓ Ka).subgroupOf Ka :=
          QuotientGroup.eq.mp (Quotient.sound (s := QuotientGroup.leftRel _) h)
        exact ⟨hxy.1 i.val, (hKa_mem _).mp hxy.2 i.val⟩
  have hφ₂_bij : Function.Bijective φ₂ := by
    constructor
    · intro q₁ q₂ heq
      obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      refine QuotientGroup.eq.mpr ⟨fun i => ?_, (hKa_mem _).mpr fun i =>
        (Ki i).mul_mem ((Ki i).inv_mem ((hKa_mem _).mp x₁.property i)) ((hKa_mem _).mp x₂.property i)⟩
      by_cases hi : i ∈ S
      · exact (QuotientGroup.eq.mp (congrFun heq ⟨i, hi⟩)).1
      · rw [← houtside i hi]
        exact (Ki i).mul_mem ((Ki i).inv_mem ((hKa_mem _).mp x₁.property i))
          ((hKa_mem _).mp x₂.property i)
    · intro f
      let g : ∀ i, G i := fun i =>
        if hi : i ∈ S then (QuotientGroup.mk_surjective (f ⟨i, hi⟩)).choose.val else 1
      have hgKi : ∀ i, g i ∈ Ki i := fun i => by
        by_cases hi : i ∈ S
        · simp only [g, dif_pos hi]; exact (QuotientGroup.mk_surjective (f ⟨i, hi⟩)).choose.property
        · simp only [g, dif_neg hi]; exact (Ki i).one_mem
      have hgK_ev : ∀ᶠ i in Filter.cofinite, g i ∈ K i := by
        apply Filter.eventually_cofinite.mpr
        refine (S.finite_toSet).subset fun i hi => ?_
        by_contra hnot
        exact hi (by
          change g i ∈ K i
          rw [show g i = 1 from dif_neg hnot]
          exact (K i).one_mem)
      refine ⟨QuotientGroup.mk ⟨⟨g, hgK_ev⟩, (hKa_mem _).mpr hgKi⟩, ?_⟩
      funext i
      change QuotientGroup.mk ⟨g i.val, hgKi i.val⟩ = f i
      have he : (⟨g i.val, hgKi i.val⟩ : ↥(Ki i.val)) =
          (QuotientGroup.mk_surjective (f i)).choose := Subtype.ext (dif_pos i.property)
      rw [he]
      exact (QuotientGroup.mk_surjective (f i)).choose_spec
  calc Nat.card (↥K₀ ⧸ (K₀ ⊓ Ka).subgroupOf K₀)
      = Nat.card (∀ i : ↥S, ↥(K i.val) ⧸ (Ui i.val).subgroupOf (K i.val)) :=
        Nat.card_congr (Equiv.ofBijective φ₁ hφ₁_bij)
    _ = ∏ i : ↥S, Nat.card (↥(K i.val) ⧸ (Ui i.val).subgroupOf (K i.val)) :=
        Nat.card_pi
    _ = ∏ i : ↥S, Nat.card (↥(Ki i.val) ⧸ (Ui i.val).subgroupOf (Ki i.val)) :=
        Finset.prod_congr rfl fun i _ => hlocal i.val (a i.val)
    _ = Nat.card (∀ i : ↥S, ↥(Ki i.val) ⧸ (Ui i.val).subgroupOf (Ki i.val)) :=
        (Nat.card_pi (β := fun i : ↥S => ↥(Ki i.val) ⧸ (Ui i.val).subgroupOf (Ki i.val))).symm
    _ = Nat.card (↥Ka ⧸ (K₀ ⊓ Ka).subgroupOf Ka) :=
        (Nat.card_congr (Equiv.ofBijective φ₂ hφ₂_bij)).symm

/-- Local commensurability equality from a finite-index congruence subgroup `K_m ≤ K`. -/
theorem local_commensurable_of_congruence
    {H : Type*} [Group H]
    (K : Subgroup H) (g : H)
    (Km L : Subgroup H)
    (hKmK : Km ≤ K)
    (hLK : L ≤ Km) (hLKg : L ≤ Km.map (MulAut.conj g).toMonoidHom)
    (hfinK : Finite (↥K ⧸ Km.subgroupOf K))
    (hfinL : Finite (↥Km ⧸ L.subgroupOf Km))
    (heq : Nat.card (↥Km ⧸ L.subgroupOf Km) =
      Nat.card (↥(Km.map (MulAut.conj g).toMonoidHom) ⧸
        L.subgroupOf (Km.map (MulAut.conj g).toMonoidHom))) :
    let Kg : Subgroup H := K.map (MulAut.conj g).toMonoidHom
    Nat.card (↥K ⧸ (K ⊓ Kg).subgroupOf K) =
    Nat.card (↥Kg ⧸ (K ⊓ Kg).subgroupOf Kg) := by
  intro Kg
  let Kmg : Subgroup H := Km.map (MulAut.conj g).toMonoidHom
  have hKmgKg : Kmg ≤ Kg := Subgroup.map_mono hKmK
  have hL_inf : L ≤ K ⊓ Kg := le_inf (hLK.trans hKmK) (hLKg.trans hKmgKg)
  have htower : ∀ (A B C : Subgroup H), C ≤ B → B ≤ A →
      Nat.card (↥A ⧸ C.subgroupOf A) =
      Nat.card (↥A ⧸ B.subgroupOf A) * Nat.card (↥B ⧸ C.subgroupOf B) := by
    intro A B C hCB hBA
    exact (Subgroup.relIndex_mul_relIndex C B A hCB hBA).symm.trans (mul_comm _ _)
  have hK_eq_Kg : Nat.card (↥K ⧸ Km.subgroupOf K) = Nat.card (↥Kg ⧸ Kmg.subgroupOf Kg) := by
    let e : (↥K ⧸ Km.subgroupOf K) ≃ (↥Kg ⧸ Kmg.subgroupOf Kg) :=
      Equiv.ofBijective
        (Quotient.lift (fun x => QuotientGroup.mk ⟨MulAut.conj g x.val, ⟨x.val, x.property, rfl⟩⟩)
          fun x y h => QuotientGroup.eq.mpr (by
            have hxy : x⁻¹ * y ∈ Km.subgroupOf K :=
              QuotientGroup.eq.mp (Quotient.sound (s := QuotientGroup.leftRel _) h)
            refine ⟨x.val⁻¹ * y.val, hxy, ?_⟩
            simp [MulAut.conj_apply, map_mul, map_inv]))
        ⟨fun q₁ q₂ he => by
            obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
            obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
            obtain ⟨z, hz, hze⟩ := QuotientGroup.eq.mp he
            refine QuotientGroup.eq.mpr ?_
            have : x₁.val⁻¹ * x₂.val = z := (MulAut.conj g).injective (by
              simpa [MulAut.conj_apply, mul_assoc] using hze.symm)
            change x₁.val⁻¹ * x₂.val ∈ Km
            rwa [this],
         fun q => by
            obtain ⟨⟨y, x, hx, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective q
            exact ⟨QuotientGroup.mk ⟨x, hx⟩, rfl⟩⟩
    exact Nat.card_congr e
  have h1 : Nat.card (↥K ⧸ (K ⊓ Kg).subgroupOf K) * Nat.card (↥(K ⊓ Kg) ⧸ L.subgroupOf (K ⊓ Kg)) =
      Nat.card (↥K ⧸ Km.subgroupOf K) * Nat.card (↥Km ⧸ L.subgroupOf Km) := by
    rw [← htower K (K ⊓ Kg) L hL_inf inf_le_left, ← htower K Km L hLK hKmK]
  have h2 : Nat.card (↥Kg ⧸ (K ⊓ Kg).subgroupOf Kg) * Nat.card (↥(K ⊓ Kg) ⧸ L.subgroupOf (K ⊓ Kg)) =
      Nat.card (↥Kg ⧸ Kmg.subgroupOf Kg) * Nat.card (↥Kmg ⧸ L.subgroupOf Kmg) := by
    rw [← htower Kg (K ⊓ Kg) L hL_inf inf_le_right, ← htower Kg Kmg L hLKg hKmgKg]
  rw [← hK_eq_Kg, ← heq, ← h1] at h2
  have hpos : 0 < Nat.card (↥(K ⊓ Kg) ⧸ L.subgroupOf (K ⊓ Kg)) := by
    have hK_L_ne : Nat.card (↥K ⧸ L.subgroupOf K) ≠ 0 := by
      rw [htower K Km L hLK hKmK]
      exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne'
    haveI : Finite (↥K ⧸ L.subgroupOf K) := Nat.finite_of_card_ne_zero hK_L_ne
    have hinj : Function.Injective (fun q : ↥(K ⊓ Kg) ⧸ L.subgroupOf (K ⊓ Kg) =>
        Quotient.lift (fun x : ↥(K ⊓ Kg) =>
          (QuotientGroup.mk ⟨x.val, x.property.1⟩ : ↥K ⧸ L.subgroupOf K))
          (fun x y h => QuotientGroup.eq.mpr (by
            have hxy : x⁻¹ * y ∈ L.subgroupOf (K ⊓ Kg) :=
              QuotientGroup.eq.mp (Quotient.sound (s := QuotientGroup.leftRel _) h)
            exact hxy)) q) := by
      intro q₁ q₂ h
      obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      have hmem : (⟨x₁.val, x₁.property.1⟩ : ↥K)⁻¹ * ⟨x₂.val, x₂.property.1⟩ ∈ L.subgroupOf K :=
        QuotientGroup.eq.mp h
      exact QuotientGroup.eq.mpr hmem
    haveI : Finite (↥(K ⊓ Kg) ⧸ L.subgroupOf (K ⊓ Kg)) := Finite.of_injective _ hinj
    exact Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hpos h2.symm

end
end V4LRU.Unimodular
