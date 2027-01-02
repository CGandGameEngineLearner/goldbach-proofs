import Conjectures.Liuxiv.AbelianCharacterDescent
import Mathlib.Topology.Algebra.ClopenNhdofOne

noncomputable section
namespace Liuxiv.AllSectorUnitTest

variable {E Q X k : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
    [T2Space Q] [ZeroDimensionalSpace Q] [MulAction E X] [Field k]
    (β : E →* Q) (b : X → Q) (W : Submodule k (X → k))

def Fix (K : Subgroup E) (f : X → k) : Prop :=
  ∀ g ∈ K, ∀ x, f (g • x) = f x

def Smooth (χ : Q →* kˣ) : Prop :=
  IsOpen (χ.ker : Set Q) ∧ ∃ n : ℕ, 0 < n ∧ ∀ t, χ t ^ n = 1

def twist (χ : Q →* kˣ) (f : X → k) (x : X) := (χ (b x)).val * f x

omit [T2Space Q] [ZeroDimensionalSpace Q] in
private lemma finite_quotient_of_isOpen_compact (M : Subgroup Q) (hM : IsOpen (M : Set Q)) :
    Finite (Q ⧸ M) := by
  classical
  have hcov : (Set.univ : Set Q) ⊆ ⋃ q : Q, (fun x => q * x) '' (M : Set Q) := by
    intro q _
    exact Set.mem_iUnion.mpr ⟨q, 1, M.one_mem, mul_one q⟩
  have hopen : ∀ q : Q, IsOpen ((fun x => q * x) '' (M : Set Q)) := fun q =>
    (Homeomorph.mulLeft q).isOpenMap _ hM
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  have hsurj : Function.Surjective (fun q : S => (q.1 : Q ⧸ M)) := by
    intro z
    refine Quotient.inductionOn' z fun x => ?_
    rcases Set.mem_iUnion₂.mp (hS (Set.mem_univ x)) with ⟨q, hqS, m, hm, rfl⟩
    refine ⟨⟨q, hqS⟩, ?_⟩
    symm
    change (q : Q ⧸ M) * (m : Q ⧸ M) = (q : Q ⧸ M)
    rw [(QuotientGroup.eq_one_iff m).mpr hm, mul_one]
  exact Finite.of_surjective _ hsurj

theorem obstruction [IsAlgClosed k] [CharZero k]
    (cont : Continuous β) (mult : ∀ g x, b (g • x) = β g * b x)
    (stable : ∀ f ∈ W, ∀ g : E, (fun x => f (g • x)) ∈ W)
    (sm : ∀ f ∈ W, ∃ J : Subgroup E, IsOpen (J : Set E) ∧ Fix J f)
    (K : Subgroup E) (comp : IsCompact (K : Set E))
    (f : X → k) (hf : f ∈ W) (ker : Fix (K ⊓ β.ker) f) (bad : ¬ Fix K f) :
    ∃ (χ : Q →* kˣ) (h : X → k), Smooth χ ∧ (∃ g ∈ K, χ (β g) ≠ 1) ∧
      h ∈ W ∧ h ∈ Submodule.span k (Set.range (fun g : K => fun x => f (g.val • x))) ∧
      (∀ g ∈ K, ∀ x, h (g • x) = (χ (β g)).val⁻¹ * h x) ∧
      twist b χ h ≠ 0 ∧ Fix K (twist b χ h) := by
  classical
  obtain ⟨J, hJopen, hJfix⟩ := sm f hf
  -- Cover compact K by finitely many left cosets of open subgroup J
  have hcovK : (K : Set E) ⊆ ⋃ g : K, (fun y => g.1 * y) '' (J : Set E) := by
    intro g hg
    exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, 1, J.one_mem, mul_one g⟩
  have hopenK : ∀ g : K, IsOpen ((fun y => g.1 * y) '' (J : Set E)) := fun g =>
    (Homeomorph.mulLeft g.1).isOpenMap _ hJopen
  obtain ⟨F, hF⟩ := comp.elim_finite_subcover _ hopenK hcovK
  -- Q_J = (K ⊓ J).map β is compact (hence closed) in Q, and has finite index in Q_K = K.map β
  let QK : Subgroup Q := K.map β
  let QJ : Subgroup Q := (K ⊓ J).map β
  have hKJ_comp : IsCompact ((K ⊓ J : Subgroup E) : Set E) :=
    comp.inter_right (Subgroup.isClosed_of_isOpen J hJopen)
  have hQJ_comp : IsCompact (QJ : Set Q) := by
    have heq : (QJ : Set Q) = β '' ((K ⊓ J : Subgroup E) : Set E) := rfl
    rw [heq]
    exact hKJ_comp.image cont
  have hQJ_closed : IsClosed (QJ : Set Q) := hQJ_comp.isClosed
  -- The union of non-trivial cosets β g * QJ (for g ∈ F with β g ∉ QJ) is closed and misses 1
  let Fbad : Finset K := F.filter (fun g => β g.1 ∉ QJ)
  let Bset : Set Q := ⋃ g ∈ Fbad, (fun y => β g.1 * y) '' (QJ : Set Q)
  have hBclosed : IsClosed Bset :=
    isClosed_biUnion_finset fun g _ => (Homeomorph.mulLeft (β g.1)).isClosedMap _ hQJ_closed
  have h1notB : (1 : Q) ∉ Bset := by
    intro hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨g, hgF, y, hyQJ, hy1⟩
    have hgnot : β g.1 ∉ QJ := (Finset.mem_filter.mp hgF).2
    have hbg : β g.1 = y⁻¹ := eq_inv_of_mul_eq_one_left hy1
    exact hgnot (hbg ▸ QJ.inv_mem hyQJ)
  obtain ⟨M, hMB⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    hBclosed.isOpen_compl h1notB
  have hMQK_le : M.toSubgroup ⊓ QK ≤ QJ := by
    rintro q ⟨hqM, g, hgK, rfl⟩
    by_contra hnot
    rcases Set.mem_iUnion₂.mp (hF hgK) with ⟨g0, hg0F, j, hjJ, hgj⟩
    have hjK : j ∈ K := by
      have hj_eq : j = g0.1⁻¹ * g := by rw [← hgj]; group
      rw [hj_eq]
      exact K.mul_mem (K.inv_mem g0.2) hgK
    have hbj : β j ∈ QJ := ⟨j, ⟨hjK, hjJ⟩, rfl⟩
    have hg0not : β g0.1 ∉ QJ := by
      intro hg0in
      apply hnot
      rw [← hgj, map_mul]
      exact QJ.mul_mem hg0in hbj
    have hbgB : β g ∈ Bset := by
      refine Set.mem_iUnion₂.mpr ⟨g0, Finset.mem_filter.mpr ⟨hg0F, hg0not⟩, β j, hbj, ?_⟩
      rw [← hgj, map_mul]
    exact hMB hqM hbgB
  -- Finite abelian quotient Q ⧸ M and subgroup S = QK.map (mk' M)
  have hfinQ : Finite (Q ⧸ M.toSubgroup) := finite_quotient_of_isOpen_compact M.toSubgroup M.isOpen'
  let S : Subgroup (Q ⧸ M.toSubgroup) := QK.map (QuotientGroup.mk' M.toSubgroup)
  have hfinS : Finite S := Subtype.finite
  let : Fintype S := Fintype.ofFinite S
  -- Well-defined action Φ : S → (X → k) via Φ(mk (β g)) = fun x => f (g • x)
  have hact_eq : ∀ g₁ g₂ : K,
      QuotientGroup.mk' M.toSubgroup (β g₁.1) = QuotientGroup.mk' M.toSubgroup (β g₂.1) →
      (fun x => f (g₁.1 • x)) = (fun x => f (g₂.1 • x)) := by
    intro g₁ g₂ hq
    have hdiffM : β (g₁.1 * g₂.1⁻¹) ∈ M.toSubgroup := by
      rw [map_mul, map_inv]
      have h1 : (β g₁.1 : Q ⧸ M.toSubgroup) = (β g₂.1 : Q ⧸ M.toSubgroup) := hq
      have h2 := QuotientGroup.eq.mp h1
      have h3 : (β g₂.1)⁻¹ * β g₁.1 = β g₁.1 * (β g₂.1)⁻¹ := mul_comm _ _
      rw [← h3]
      simpa using M.toSubgroup.inv_mem h2
    have hdiffQK : β (g₁.1 * g₂.1⁻¹) ∈ QK := ⟨g₁.1 * g₂.1⁻¹, K.mul_mem g₁.2 (K.inv_mem g₂.2), rfl⟩
    rcases hMQK_le ⟨hdiffM, hdiffQK⟩ with ⟨j, ⟨hjK, hjJ⟩, hbj⟩
    let u := g₁.1 * g₂.1⁻¹ * j⁻¹
    have huK : u ∈ K := K.mul_mem (K.mul_mem g₁.2 (K.inv_mem g₂.2)) (K.inv_mem hjK)
    have huKer : u ∈ β.ker := by
      rw [MonoidHom.mem_ker]
      dsimp only [u]
      rw [map_mul, map_inv, hbj, mul_inv_cancel]
    funext x
    have hg1 : g₁.1 = u * j * g₂.1 := by dsimp only [u]; group
    rw [hg1, mul_smul, mul_smul, ker u ⟨huK, huKer⟩, hJfix j hjJ]
  have hrep : ∀ s : S, ∃ g : K, QuotientGroup.mk' M.toSubgroup (β g.1) = s.1 := by
    rintro ⟨q, ⟨t, ⟨g, hgK, rfl⟩, rfl⟩⟩
    exact ⟨⟨g, hgK⟩, rfl⟩
  choose rep hrep_eq using hrep
  let Φ : S → (X → k) := fun s x => f ((rep s).1 • x)
  have hΦ_apply : ∀ g : K,
      Φ ⟨QuotientGroup.mk' M.toSubgroup (β g.1), ⟨β g.1, ⟨g.1, g.2, rfl⟩, rfl⟩⟩ =
        fun x => f (g.1 • x) := by
    intro g
    exact hact_eq (rep _) g (hrep_eq _)
  have hΦ_smul : ∀ (s : S) (g : K) (x : X),
      Φ s (g.1 • x) =
        Φ (s * ⟨QuotientGroup.mk' M.toSubgroup (β g.1), ⟨β g.1, ⟨g.1, g.2, rfl⟩, rfl⟩⟩) x := by
    intro s g x
    have h1 : Φ s (g.1 • x) = f (((rep s).1 * g.1) • x) := by
      dsimp only [Φ]
      rw [mul_smul]
    rw [h1]
    have h2 : QuotientGroup.mk' M.toSubgroup (β ((rep s).1 * g.1)) =
        (s * ⟨QuotientGroup.mk' M.toSubgroup (β g.1), ⟨β g.1, ⟨g.1, g.2, rfl⟩, rfl⟩⟩).1 := by
      rw [map_mul, map_mul, hrep_eq s]
      rfl
    exact congrFun (hact_eq ⟨(rep s).1 * g.1, K.mul_mem (rep s).2 g.2⟩ (rep _)
      (h2.trans (hrep_eq _).symm)) x
  -- Fourier decomposition over S →* kˣ
  have hfinDual : Finite (S →* kˣ) := AbelianCharacterDescent.finite_hom_units_of_finite
  let : Fintype (S →* kˣ) := Fintype.ofFinite (S →* kˣ)
  let hfun : (S →* kˣ) → (X → k) := fun ψ => ∑ s : S, (ψ s).val • Φ s
  have hdiv : ∀ (d : kˣ) (n : ℕ), 0 < n → ∃ r : kˣ, r ^ n = d :=
    fun d _ hn => AbelianCharacterDescent.units_divisible_of_isAlgClosed d hn
  have hroot : ∀ n : ℕ, 1 < n → ∃ ζ : kˣ, ζ ^ n = 1 ∧ ζ ≠ 1 :=
    fun _ hn => AbelianCharacterDescent.exists_nontrivial_root_of_unity hn
  -- Sum of hfun ψ over all ψ equals (Fintype.card (S →* kˣ)) • f
  have hsum_all : ∑ ψ : S →* kˣ, hfun ψ = (Fintype.card (S →* kˣ) : k) • f := by
    dsimp only [hfun]
    rw [Finset.sum_comm]
    have hterm : ∀ s : S, (∑ ψ : S →* kˣ, (ψ s).val • Φ s) =
        if s = 1 then (Fintype.card (S →* kˣ) : k) • f else 0 := by
      intro s
      rw [← Finset.sum_smul]
      split_ifs with hs
      · subst hs
        have h1 : (∑ ψ : S →* kˣ, (ψ 1 : k)) = (Fintype.card (S →* kˣ) : k) := by
          simp
        rw [h1]
        have hΦ1 : Φ 1 = f := by
          have h := hΦ_apply ⟨1, K.one_mem⟩
          have heq1 : (⟨QuotientGroup.mk' M.toSubgroup (β 1), ⟨β 1, ⟨1, K.one_mem, rfl⟩, rfl⟩⟩ : S) = 1 := by
            apply Subtype.ext
            simp
          rw [heq1] at h
          simpa using h
        rw [hΦ1]
      · rw [AbelianCharacterDescent.sum_char_eq_zero_of_ne_one hdiv hroot hs, zero_smul]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- There must exist ψ ≠ 1 with hfun ψ ≠ 0 (otherwise (card) • f = hfun 1 is K-fixed!)
  have hex_nontriv : ∃ ψ : S →* kˣ, ψ ≠ 1 ∧ hfun ψ ≠ 0 := by
    by_contra hall
    push Not at hall
    have honly1 : ∑ ψ : S →* kˣ, hfun ψ = hfun 1 := by
      rw [Finset.sum_eq_single (1 : S →* kˣ)]
      · intro ψ _ hne
        exact hall ψ hne
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hfix1 : Fix K (hfun 1) := by
      intro g hgK x
      dsimp only [hfun]
      rw [Finset.sum_apply, Finset.sum_apply]
      let s0 : S := ⟨QuotientGroup.mk' M.toSubgroup (β g), ⟨β g, ⟨g, hgK, rfl⟩, rfl⟩⟩
      have hterm : ∀ s : S, ((1 : S →* kˣ) s).val * Φ s (g • x) =
          ((1 : S →* kˣ) (s * s0)).val * Φ (s * s0) x := by
        intro s
        simp [hΦ_smul s ⟨g, hgK⟩ x, s0]
      simp_rw [Pi.smul_apply, smul_eq_mul, hterm]
      exact Equiv.sum_comp (Equiv.mulRight s0) (fun s => ((1 : S →* kˣ) s).val * Φ s x)
    have hcard_ne : (Fintype.card (S →* kˣ) : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
    apply bad
    intro g hgK x
    have h1 := congrFun (hsum_all.symm.trans honly1) (g • x)
    have h2 := congrFun (hsum_all.symm.trans honly1) x
    rw [hfix1 g hgK x] at h1
    have h3 : (Fintype.card (S →* kˣ) : k) * f (g • x) =
        (Fintype.card (S →* kˣ) : k) * f x := h1.trans h2.symm
    exact mul_left_cancel₀ hcard_ne h3
  obtain ⟨ψ, hψ_ne, hψ_nz⟩ := hex_nontriv
  -- Extend ψ : S →* kˣ to χQ : (Q ⧸ M) →* kˣ, and pull back to χ : Q →* kˣ
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨χQ, hχQ⟩ := AbelianCharacterDescent.exists_char_extension_of_finiteIndex hdiv S ψ
  let χ : Q →* kˣ := χQ.comp (QuotientGroup.mk' M.toSubgroup)
  have hχ_smooth : Smooth χ := by
    refine ⟨Subgroup.isOpen_mono (fun q hq => ?_) M.isOpen',
      Nat.card (Q ⧸ M.toSubgroup), Nat.card_pos, fun t => ?_⟩
    · rw [MonoidHom.mem_ker]
      change χQ (QuotientGroup.mk' M.toSubgroup q) = 1
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff q).mpr hq, map_one]
    · let : Fintype (Q ⧸ M.toSubgroup) := Fintype.ofFinite (Q ⧸ M.toSubgroup)
      change (χQ (QuotientGroup.mk' M.toSubgroup t)) ^ Nat.card (Q ⧸ M.toSubgroup) = 1
      rw [← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
  have hχ_nontriv : ∃ g ∈ K, χ (β g) ≠ 1 := by
    have hex : ∃ s : S, ψ s ≠ 1 := by
      by_contra h
      push Not at h
      exact hψ_ne (MonoidHom.ext h)
    obtain ⟨s, hs⟩ := hex
    refine ⟨(rep s).1, (rep s).2, ?_⟩
    change χQ (QuotientGroup.mk' M.toSubgroup (β (rep s).1)) ≠ 1
    rw [hrep_eq s, hχQ s]
    exact hs
  have hh_W : hfun ψ ∈ W :=
    Submodule.sum_mem W fun s _ => Submodule.smul_mem W _ (stable f hf (rep s).1)
  have hh_span : hfun ψ ∈ Submodule.span k (Set.range (fun g : K => fun x => f (g.val • x))) :=
    Submodule.sum_mem _ fun s _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨rep s, rfl⟩)
  have hh_eig : ∀ g ∈ K, ∀ x, hfun ψ (g • x) = (χ (β g)).val⁻¹ * hfun ψ x := by
    intro g hgK x
    dsimp only [hfun]
    rw [Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    let s0 : S := ⟨QuotientGroup.mk' M.toSubgroup (β g), ⟨β g, ⟨g, hgK, rfl⟩, rfl⟩⟩
    have hχg : χ (β g) = ψ s0 := by
      change χQ s0.1 = ψ s0
      exact hχQ s0
    rw [hχg]
    have hterm : ∀ s : S, (ψ s).val * Φ s (g • x) =
        (ψ s0).val⁻¹ * ((ψ (s * s0)).val * Φ (s * s0) x) := by
      intro s
      rw [hΦ_smul s ⟨g, hgK⟩ x, map_mul, Units.val_mul]
      have hne : (ψ s0 : k) ≠ 0 := (ψ s0).ne_zero
      field_simp [hne]
      rfl
    simp_rw [Pi.smul_apply, smul_eq_mul, hterm]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight s0) (fun s => (ψ s).val * Φ s x)
  have htw_nz : twist b χ (hfun ψ) ≠ 0 := by
    intro h0
    apply hψ_nz
    funext x
    have hx := congrFun h0 x
    dsimp only [twist, Pi.zero_apply] at hx
    exact (mul_eq_zero.mp hx).resolve_left (χ (b x)).ne_zero
  have htw_fix : Fix K (twist b χ (hfun ψ)) := by
    intro g hgK x
    dsimp only [twist]
    rw [mult g x, map_mul, Units.val_mul, hh_eig g hgK x]
    have hne : (χ (β g) : k) ≠ 0 := (χ (β g)).ne_zero
    field_simp [hne]
  exact ⟨χ, hfun ψ, hχ_smooth, hχ_nontriv, hh_W, hh_span, hh_eig, htw_nz, htw_fix⟩

theorem levels [IsAlgClosed k] [CharZero k] {V T H : Type} [Group T] [Group H]
    (cont : Continuous β) (mult : ∀ g x, b (g • x) = β g * b x)
    (stable : ∀ f ∈ W, ∀ g : E, (fun x => f (g • x)) ∈ W)
    (sm : ∀ f ∈ W, ∃ J : Subgroup E, IsOpen (J : Set E) ∧ Fix J f)
    (K : V → Subgroup E) (D L : Subgroup E) (sub : D ≤ L)
    (comp : ∀ v, IsCompact (K v : Set E)) (localKer : ∀ v, K v ⊓ β.ker ≤ D)
    (gen : L ≤ (⨆ v, K v).topologicalClosure)
    (I : V → Type) (j : T →* H) (inj : Function.Injective j)
    (σ : ∀ v, I v → H) (z : (Q →* kˣ) → ∀ v, I v → T)
    (unram : ∀ v i, σ v i = 1)
    (spherical : ∀ χ, Smooth χ → ∀ v, ∀ h ∈ W, twist b χ h ≠ 0 →
      Fix (K v) (twist b χ h) → ∀ i, j (z χ v i) * σ v i = 1)
    (units : ∀ χ, Smooth χ → ∀ v, (∀ i, z χ v i = 1) → ∀ g ∈ K v, χ (β g) = 1) :
    (∀ f ∈ W, Fix D f ↔ Fix L f) ∧
    ∀ χ, Smooth χ → (∀ v, ∃ a : H, ∀ i, j (z χ v i) * σ v i = a * σ v i * a⁻¹) →
      ∀ g ∈ L, χ (β g) = 1 := by
  constructor
  · intro f hf
    constructor
    · intro hDf
      have hKv : ∀ v, Fix (K v) f := by
        intro v
        by_contra hbad
        have hker : Fix (K v ⊓ β.ker) f := fun g hg x => hDf g (localKer v hg) x
        obtain ⟨χ, h, hsm, ⟨g, hgK, hne⟩, hhW, _, _, htw_nz, htw_fix⟩ :=
          obstruction β b W cont mult stable sm (K v) (comp v) f hf hker hbad
        have hzi : ∀ i, z χ v i = 1 := by
          intro i
          have h1 := spherical χ hsm v h hhW htw_nz htw_fix i
          rw [unram v i, mul_one] at h1
          exact inj (h1.trans (map_one j).symm)
        exact hne (units χ hsm v hzi g hgK)
      let S : Subgroup E :=
        { carrier := {g : E | ∀ x, f (g • x) = f x}
          mul_mem' := fun {g₁ g₂} h₁ h₂ x => by rw [mul_smul, h₁, h₂]
          one_mem' := fun x => by rw [one_smul]
          inv_mem' := fun {g} hg x => by simpa [smul_inv_smul] using (hg (g⁻¹ • x)).symm }
      obtain ⟨J, hJopen, hJfix⟩ := sm f hf
      have hSopen : IsOpen (S : Set E) := Subgroup.isOpen_mono (fun g hg => hJfix g hg) hJopen
      have hSclosed : IsClosed (S : Set E) := Subgroup.isClosed_of_isOpen S hSopen
      have hsup_le : (⨆ v, K v) ≤ S := iSup_le fun v g hg => hKv v g hg
      have hcl_le : (⨆ v, K v).topologicalClosure ≤ S :=
        hSclosed.closure_subset_iff.mpr hsup_le
      intro g hgL x
      exact hcl_le (gen hgL) x
    · intro hLf g hgD x
      exact hLf g (sub hgD) x
  · intro χ hsm hconj
    have hKv : ∀ v, K v ≤ (χ.comp β).ker := by
      intro v g hgK
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      obtain ⟨a, ha⟩ := hconj v
      have hzi : ∀ i, z χ v i = 1 := by
        intro i
        have h1 := ha i
        rw [unram v i, mul_one, mul_one, mul_inv_cancel] at h1
        exact inj (h1.trans (map_one j).symm)
      exact units χ hsm v hzi g hgK
    have hker_open : IsOpen ((χ.comp β).ker : Set E) := hsm.1.preimage cont
    have hker_closed : IsClosed ((χ.comp β).ker : Set E) :=
      Subgroup.isClosed_of_isOpen _ hker_open
    have hsup_le : (⨆ v, K v) ≤ (χ.comp β).ker := iSup_le hKv
    have hcl_le : (⨆ v, K v).topologicalClosure ≤ (χ.comp β).ker :=
      hker_closed.closure_subset_iff.mpr hsup_le
    intro g hgL
    exact hcl_le (gen hgL)

end Liuxiv.AllSectorUnitTest
