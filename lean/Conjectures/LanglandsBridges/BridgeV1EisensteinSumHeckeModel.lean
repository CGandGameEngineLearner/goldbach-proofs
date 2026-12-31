import Mathlib

theorem Esm.cover {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : Set G) (hX : IsCompact X)
    (K : Subgroup G) (hK : IsOpen (K : Set G)) : ∃ s : Finset G, ∀ x ∈ X, ∃ y ∈ s, y⁻¹ * x ∈ K := by
  obtain ⟨s, -, hs⟩ := hX.elim_nhds_subcover (fun x => {z | x⁻¹ * z ∈ K}) (fun x _ => by
    refine IsOpen.mem_nhds (hK.preimage (continuous_const_mul x⁻¹)) ?_
    change x⁻¹ * x ∈ K
    rw [inv_mul_cancel]; exact K.one_mem)
  refine ⟨s, fun x hx => ?_⟩
  obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact ⟨y, hy, h⟩

theorem Esm.reps {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (L : Subgroup G)
    (hL : IsOpen (L : Set G)) (hLc : IsCompact (L : Set G)) (a : G) : ∃ (m : ℕ) (t : Fin m → G),
      (∀ z, z ∈ DoubleCoset.doubleCoset a L L ↔ ∃ i, (t i)⁻¹ * z ∈ L) ∧
      ∀ i j, (t i)⁻¹ * t j ∈ L → i = j := by
  classical
  have hc : IsCompact (DoubleCoset.doubleCoset a (L : Set G) L) := (hLc.mul isCompact_singleton).mul hLc
  obtain ⟨s, hs⟩ := Esm.cover _ hc L hL
  let Q : Set (G ⧸ L) := (QuotientGroup.mk : G → G ⧸ L) '' DoubleCoset.doubleCoset a (L : Set G) L
  have hQ : Q.Finite := by
    refine (s.finite_toSet.image (QuotientGroup.mk : G → G ⧸ L)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, h⟩ := hs x hx
    exact ⟨y, hy, QuotientGroup.eq.mpr h⟩
  have : Finite Q := hQ
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  have ht : ∀ i, (QuotientGroup.mk (Quotient.out (e.symm i).1) : G ⧸ L) = (e.symm i).1 := fun i => Quotient.out_eq _
  refine ⟨m, fun i => Quotient.out (e.symm i).1, fun z => ⟨fun hz => ?_, ?_⟩, fun i j h => ?_⟩
  · refine ⟨e ⟨QuotientGroup.mk z, z, hz, rfl⟩, ?_⟩
    rw [← QuotientGroup.eq, ht, Equiv.symm_apply_apply]
  · rintro ⟨i, hi⟩
    rw [← QuotientGroup.eq, ht] at hi
    obtain ⟨y, hy, hy'⟩ := (e.symm i).2
    rw [← hy', QuotientGroup.eq] at hi
    rw [DoubleCoset.mem_doubleCoset] at hy ⊢
    obtain ⟨l, hl, l', hl', rfl⟩ := hy
    exact ⟨l, hl, l' * ((l * a * l')⁻¹ * z), L.mul_mem hl' hi, by group⟩
  · rw [← QuotientGroup.eq, ht, ht] at h
    exact e.symm.injective (Subtype.ext h)

theorem Esm.stab {G : Type} [Group G] (L : Subgroup G) (a : G) {m : ℕ} (t : Fin m → G)
    (h1 : ∀ z, z ∈ DoubleCoset.doubleCoset a L L ↔ ∃ i, (t i)⁻¹ * z ∈ L) (l : G) (hl : l ∈ L) (j : Fin m) :
    ∃ i, (t i)⁻¹ * (l * t j) ∈ L := by
  rw [← h1]
  have : t j ∈ DoubleCoset.doubleCoset a (L : Set G) L := (h1 _).mpr ⟨j, by rw [inv_mul_cancel]; exact L.one_mem⟩
  rw [DoubleCoset.mem_doubleCoset] at this ⊢
  obtain ⟨x, hx, y, hy, h⟩ := this
  exact ⟨l * x, L.mul_mem hl hx, y, hy, by rw [h]; group⟩

/-- Left translation by `L` permutes the representatives. -/
theorem Esm.perm {G M : Type} [Group G] [AddCommMonoid M] (L : Subgroup G) (a : G) {m : ℕ} (t : Fin m → G)
    (h1 : ∀ z, z ∈ DoubleCoset.doubleCoset a L L ↔ ∃ i, (t i)⁻¹ * z ∈ L)
    (h2 : ∀ i j, (t i)⁻¹ * t j ∈ L → i = j) (l : G) (hl : l ∈ L) (φ : G → M) (hφ : ∀ x, ∀ k ∈ L, φ (x * k) = φ x) :
    ∑ j, φ (l * t j) = ∑ j, φ (t j) := by
  choose π hπ using Esm.stab L a t h1 l hl
  have hinj : Function.Injective π := by
    intro i j h
    apply h2
    have := L.mul_mem (L.inv_mem (hπ i)) (h ▸ hπ j)
    convert this using 1
    group
  let e := Equiv.ofBijective π (Finite.injective_iff_bijective.mp hinj)
  rw [← Equiv.sum_comp e fun j => φ (t j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 : l * t j = t (π j) * ((t (π j))⁻¹ * (l * t j)) := by group
  rw [h3, hφ _ _ (hπ j)]
  rfl

/-- Sums over the coset space are invariant under `Γ`. -/
theorem Esm.gam {G D : Type} [Group G] (P Γ : Subgroup G) (δ : D → ↥Γ)
    (hδ : ∀ γ : ↥Γ, ∃! i, γ.val * (δ i).val⁻¹ ∈ P) (φ : G → ℂ)
    (hφ : ∀ η ∈ P, η ∈ Γ → ∀ b, φ (η * b) = φ b) (γ : G) (hγ : γ ∈ Γ) (a : G) (s : ℂ)
    (h : HasSum (fun i => φ ((δ i).val * a)) s) : HasSum (fun i => φ ((δ i).val * (γ * a))) s := by
  have h1 := fun i => hδ (δ i * ⟨γ, hγ⟩)
  choose π hπ hu using h1
  simp only at hπ hu
  have hinj : Function.Injective π := by
    intro i j hij
    refine (hδ (δ i)).unique (by change (δ i).val * (δ i).val⁻¹ ∈ P; rw [mul_inv_cancel]; exact P.one_mem) ?_
    have := P.mul_mem (hπ i) (P.inv_mem (hij ▸ hπ j))
    convert this using 1
    simp only [Subgroup.coe_mul]
    group
  have hsur : Function.Surjective π := by
    intro k
    obtain ⟨i, hi, -⟩ := hδ (δ k * ⟨γ, hγ⟩⁻¹)
    refine ⟨i, (hu i k ?_).symm⟩
    have := P.inv_mem hi
    convert this using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  let e := Equiv.ofBijective π ⟨hinj, hsur⟩
  refine ((Equiv.hasSum_iff e).mpr h).congr_fun ?_
  intro i
  have h3 : (δ i).val * (γ * a) = ((δ i).val * γ * (δ (π i)).val⁻¹) * ((δ (π i)).val * a) := by group
  rw [h3]
  exact hφ _ (hπ i) (Γ.mul_mem (Γ.mul_mem (δ i).2 hγ) (Γ.inv_mem (δ (π i)).2)) _

/-- The invariants of the coinduced representation. -/
def Esm.W {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (P L : Subgroup G) (τ : Representation ℂ (↥P) V) :
    Submodule ℂ (G → V) :=
  Representation.coindV P.subtype τ ⊓ ⨅ (a : G) (k : ↥L), LinearMap.ker
    ((LinearMap.proj (a * k.val) : (G → V) →ₗ[ℂ] V) - LinearMap.proj a)

theorem Esm.mem_W {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (P L : Subgroup G) (τ : Representation ℂ (↥P) V)
    (f : G → V) : f ∈ Esm.W P L τ ↔ (∀ (p : ↥P) a, f (p.val * a) = τ p (f a)) ∧ ∀ a, ∀ k ∈ L, f (a * k) = f a := by
  unfold Esm.W
  rw [Submodule.mem_inf]
  refine and_congr Iff.rfl ?_
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h a k hk
    exact sub_eq_zero.mp (h a ⟨k, hk⟩)
  · intro h a k
    exact sub_eq_zero.mpr (h a k.1 k.2)

theorem Esm.fin {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (P L : Subgroup G) (τ : Representation ℂ (↥P) V)
    (hLo : IsOpen (L : Set G)) (hLc : IsCompact (L : Set G)) (hP : IsClosed (P : Set G))
    (hτ : ∀ K : Subgroup (↥P), IsOpen (K : Set (↥P)) → IsCompact (K : Set (↥P)) →
        ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧ ∀ x, Iff (x ∈ D) (∀ k ∈ K, τ k x = x))
    (d : ℕ) (a : Fin d → G) (ha : ∀ x : G, ∃ i, ∃ p : ↥P, ∃ k : ↥L, x = p.val * a i * k.val) :
    FiniteDimensional ℂ (Esm.W P L τ) := by
  have hK : ∀ i, ∃ K : Subgroup (↥P), IsOpen (K : Set (↥P)) ∧ IsCompact (K : Set (↥P)) ∧
      ∀ p, p ∈ K → (a i)⁻¹ * p.val * a i ∈ L := by
    intro i
    let c : G ≃ₜ G := (Homeomorph.mulLeft (a i)⁻¹).trans (Homeomorph.mulRight (a i))
    let K : Subgroup (↥P) := Subgroup.comap ((MulAut.conj (a i)⁻¹).toMonoidHom.comp P.subtype) L
    have hm : ∀ p, p ∈ K ↔ (a i)⁻¹ * p.val * a i ∈ L := by
      intro p
      change (a i)⁻¹ * p.val * (a i)⁻¹⁻¹ ∈ L ↔ _
      rw [inv_inv]
    have hs : (K : Set ↥P) = (fun p : ↥P => c p.val) ⁻¹' (L : Set G) := by
      ext p
      exact hm p
    have hce : Topology.IsClosedEmbedding (fun p : ↥P => c p.val) :=
      c.isClosedEmbedding.comp hP.isClosedEmbedding_subtypeVal
    refine ⟨K, ?_, ?_, fun p hp => (hm p).mp hp⟩
    · rw [hs]; exact hLo.preimage hce.continuous
    · rw [hs]; exact hce.isCompact_preimage hLc
  choose K hKo hKc hKm using hK
  choose D hD hDm using fun i => hτ (K i) (hKo i) (hKc i)
  let r : Esm.W P L τ →ₗ[ℂ] (∀ i, D i) := LinearMap.pi fun i =>
    ((LinearMap.proj (a i)).comp (Esm.W P L τ).subtype).codRestrict (D i) (by
      intro f
      have hf := (Esm.mem_W P L τ f.1).mp f.2
      refine (hDm i _).mpr fun p hp => ?_
      change τ p (f.1 (a i)) = f.1 (a i)
      rw [← hf.1, ← hf.2 (a i) _ (hKm i p hp)]
      congr 1; group)
  refine FiniteDimensional.of_injective r ?_
  intro f g h
  apply Subtype.ext
  funext x
  have hf := (Esm.mem_W P L τ f.1).mp f.2
  have hg := (Esm.mem_W P L τ g.1).mp g.2
  obtain ⟨i, p, k, rfl⟩ := ha x
  rw [hf.2 _ _ k.2, hg.2 _ _ k.2, hf.1, hg.1]
  have h1 : f.1 (a i) = g.1 (a i) := congrArg (fun q => (q i).val) h
  rw [h1]

noncomputable def Esm.X {Z O : Type} [CommGroup Z] [CommRing O] [Algebra ℂ O] (M : Z →* O) (pt q : O →ₐ[ℂ] ℂ) : Z →* ℂ where
  toFun w := q (M w) / pt (M w)
  map_one' := by rw [map_one, map_one, map_one, div_one]
  map_mul' a b := by rw [map_mul, map_mul, map_mul, mul_div_mul_comm]

theorem Esm.X_ne {Z O : Type} [CommGroup Z] [CommRing O] [Algebra ℂ O] (M : Z →* O) (pt q : O →ₐ[ℂ] ℂ) (w : Z) :
    Esm.X M pt q w ≠ 0 := by
  intro h
  have h1 : Esm.X M pt q w * Esm.X M pt q w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

theorem Esm.X_pt {Z O : Type} [CommGroup Z] [CommRing O] [Algebra ℂ O] (M : Z →* O) (pt : O →ₐ[ℂ] ℂ) (w : Z) :
    Esm.X M pt pt w = 1 := by
  refine div_self fun h => ?_
  have h1 : pt (M w) * pt (M w⁻¹) = 1 := by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

theorem Esm.H {G Z : Type} [Group G] [CommGroup Z] (P C : Subgroup G) (h : ↥P →* Z)
    (hPC : ∀ a : G, ∃ p : ↥P, ∃ c : ↥C, a = p.val * c.val) (hC : ∀ p : ↥P, p.val ∈ C → h p = 1) :
    ∃ H : G → Z, (∀ (p : ↥P) a, H (p.val * a) = h p * H a) ∧ (∀ a, ∀ c ∈ C, H (a * c) = H a) ∧ ∀ c ∈ C, H c = 1 := by
  choose pp cc hpc using hPC
  have key : ∀ (p : ↥P) (c : G), c ∈ C → h (pp (p.val * c)) = h p := by
    intro p c hc
    have h1 := hpc (p.val * c)
    have h2 : h (p⁻¹ * pp (p.val * c)) = 1 := by
      apply hC
      have h3 : (p⁻¹ * pp (p.val * c)).val = c * ((cc (p.val * c)).val)⁻¹ := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, eq_mul_inv_iff_mul_eq, mul_assoc, ← h1]
        group
      rw [h3]
      exact C.mul_mem hc (C.inv_mem (cc _).2)
    rw [map_mul, map_inv, inv_mul_eq_one] at h2
    exact h2.symm
  refine ⟨fun a => h (pp a), fun p a => ?_, fun a c hc => ?_, fun c hc => ?_⟩
  · change h (pp (p.val * a)) = h p * h (pp a)
    have h1 : p.val * a = (p * pp a).val * (cc a).val := by
      rw [Subgroup.coe_mul, mul_assoc, ← hpc a]
    rw [h1, key _ _ (cc a).2, map_mul]
  · change h (pp (a * c)) = h (pp a)
    have h1 : a * c = (pp a).val * ((cc a).val * c) := by rw [← mul_assoc, ← hpc a]
    rw [h1, key _ _ (C.mul_mem (cc a).2 hc)]
  · change h (pp c) = 1
    have h1 : c = (1 : ↥P).val * c := by rw [Subgroup.coe_one, one_mul]
    rw [h1, key _ _ hc, map_one]

theorem Esm.T {G V Z : Type} [Group G] [AddCommGroup V] [Module ℂ V] [CommGroup Z] (P C L : Subgroup G)
    (τ : Representation ℂ (↥P) V) (hLC : L ≤ C) (h : ↥P →* Z) (H : G → Z)
    (hH1 : ∀ (p : ↥P) a, H (p.val * a) = h p * H a) (hH2 : ∀ a, ∀ c ∈ C, H (a * c) = H a)
    (a : G) {m : ℕ} (t : Fin m → G)
    (h1 : ∀ z, z ∈ DoubleCoset.doubleCoset a L L ↔ ∃ i, (t i)⁻¹ * z ∈ L)
    (h2 : ∀ i j, (t i)⁻¹ * t j ∈ L → i = j) (z : Z) :
    ∃ T : Esm.W P L τ →ₗ[ℂ] Esm.W P L τ, ∀ f g, (T f).1 g =
      ∑ j, (open Classical in if H (g * t j) = H g * z then f.1 (g * t j) else 0) := by
  classical
  let TF : (G → V) →ₗ[ℂ] (G → V) :=
    { toFun := fun f g => ∑ j, if H (g * t j) = H g * z then f (g * t j) else 0
      map_add' := by
        intro f f'
        funext g
        change (∑ j, if H (g * t j) = H g * z then f (g * t j) + f' (g * t j) else 0) =
          (∑ j, if H (g * t j) = H g * z then f (g * t j) else 0) + ∑ j, if H (g * t j) = H g * z then f' (g * t j) else 0
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rfl
        · rw [zero_add]
      map_smul' := by
        intro c f
        funext g
        change (∑ j, if H (g * t j) = H g * z then c • f (g * t j) else 0) =
          c • ∑ j, if H (g * t j) = H g * z then f (g * t j) else 0
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rfl
        · rw [smul_zero] }
  refine ⟨TF.restrict (p := Esm.W P L τ) (q := Esm.W P L τ) ?_, fun f g => ?_⟩
  · intro f hf
    rw [Esm.mem_W] at hf ⊢
    refine ⟨fun p b => ?_, fun b k hk => ?_⟩
    · change (∑ j, if H (p.val * b * t j) = H (p.val * b) * z then f (p.val * b * t j) else 0) =
        τ p (∑ j, if H (b * t j) = H b * z then f (b * t j) else 0)
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, hH1, hH1, hf.1, mul_assoc]
      simp only [mul_right_inj]
      split_ifs
      · rfl
      · rw [map_zero]
    · change (∑ j, if H (b * k * t j) = H (b * k) * z then f (b * k * t j) else 0) =
        ∑ j, if H (b * t j) = H b * z then f (b * t j) else 0
      have := Esm.perm L a t h1 h2 k hk (fun x => if H (b * x) = H b * z then f (b * x) else 0) (fun x k' hk' => by
        rw [← mul_assoc, hH2 _ _ (hLC hk'), hf.2 _ _ hk'])
      rw [hH2 b k (hLC hk), ← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc]
  · rfl

theorem Esm.hk {G V Z O : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [CommGroup Z] [CommRing O] [Algebra ℂ O]
    (M : Z →* O) (pt : O →ₐ[ℂ] ℂ) (P C L : Subgroup G) (τ : Representation ℂ (↥P) V) (hLC : L ≤ C)
    (hC : IsCompact (C : Set G)) (hLo : IsOpen (L : Set G))
    (hPC : ∀ a : G, ∃ p : ↥P, ∃ c : ↥C, a = p.val * c.val) (h : ↥P →* Z) (H : G → Z)
    (hH1 : ∀ (p : ↥P) a, H (p.val * a) = h p * H a) (hH2 : ∀ a, ∀ c ∈ C, H (a * c) = H a) (hH3 : ∀ c ∈ C, H c = 1)
    (a : G) {m : ℕ} (t : Fin m → G)
    (h1 : ∀ z, z ∈ DoubleCoset.doubleCoset a L L ↔ ∃ i, (t i)⁻¹ * z ∈ L)
    (h2 : ∀ i j, (t i)⁻¹ * t j ∈ L → i = j) {d : ℕ} (A : (Fin d → ℂ) ≃ₗ[ℂ] Esm.W P L τ) :
    ∃ Hk : Matrix (Fin d) (Fin d) O, ∀ (q : O →ₐ[ℂ] ℂ) (u : Fin d → ℂ) (g : G),
      Esm.X M pt q (H g) • (A ((Hk.map q).mulVec u)).1 g =
        ∑ j, Esm.X M pt q (H (g * t j)) • (A u).1 (g * t j) := by
  classical
  obtain ⟨s, hs⟩ := Esm.cover (C : Set G) hC L hLo
  let Zs : Finset Z := (s ×ˢ (Finset.univ : Finset (Fin m))).image fun x => H (x.1 * t x.2)
  have hZs : ∀ g j, ∃ z ∈ Zs, H (g * t j) = H g * z := by
    intro g j
    obtain ⟨p, c, rfl⟩ := hPC g
    obtain ⟨y, hy, hyc⟩ := hs c.1 c.2
    obtain ⟨i, hi⟩ := Esm.stab L a t h1 _ hyc j
    refine ⟨H (y * t i), Finset.mem_image.mpr ⟨(y, i), Finset.mem_product.mpr ⟨hy, Finset.mem_univ i⟩, rfl⟩, ?_⟩
    rw [hH1, hH3 _ c.2, mul_one, mul_assoc, hH1, ← hH2 (y * t i) _ (hLC hi)]
    congr 2
    group
  choose T hT using fun z => Esm.T P C L τ hLC h H hH1 hH2 a t h1 h2 z
  let N : Z → Matrix (Fin d) (Fin d) ℂ := fun z =>
    LinearMap.toMatrix' ((A.symm.toLinearMap.comp (T z)).comp A.toLinearMap)
  have hN : ∀ z u, A ((N z).mulVec u) = T z (A u) := by
    intro z u
    change A ((LinearMap.toMatrix' _).mulVec u) = _
    rw [LinearMap.toMatrix'_mulVec]
    exact A.apply_symm_apply _
  let Hk : Matrix (Fin d) (Fin d) O := Matrix.of fun i j => ∑ z ∈ Zs, algebraMap ℂ O (N z i j * (pt (M z))⁻¹) * M z
  refine ⟨Hk, fun q u g => ?_⟩
  have h3 : (Hk.map q).mulVec u = ∑ z ∈ Zs, Esm.X M pt q z • (N z).mulVec u := by
    funext i
    rw [Finset.sum_apply]
    change ∑ j, q (∑ z ∈ Zs, algebraMap ℂ O (N z i j * (pt (M z))⁻¹) * M z) * u j =
      ∑ z ∈ Zs, Esm.X M pt q z * ∑ j, N z i j * u j
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, AlgHom.commutes]
    change N z i j * (pt (M z))⁻¹ * q (M z) * u j = q (M z) / pt (M z) * (N z i j * u j)
    rw [div_eq_mul_inv]; ring
  have h4 : (A ((Hk.map q).mulVec u)).1 g =
      ∑ z ∈ Zs, Esm.X M pt q z • ∑ j, if H (g * t j) = H g * z then (A u).1 (g * t j) else 0 := by
    rw [h3, map_sum]
    have h5 : ∀ w : Esm.W P L τ, w.1 g = ((LinearMap.proj g).comp (Esm.W P L τ).subtype : _ →ₗ[ℂ] V) w := fun w => rfl
    rw [h5, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, map_smul, hN, ← h5, hT]
  rw [h4]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨z, hz, hzz⟩ := hZs g j
  rw [Finset.sum_eq_single z]
  · rw [ite_eq_left hzz, smul_smul, ← map_mul, ← hzz]
  · intro z' _ hne
    rw [ite_eq_right, smul_zero, smul_zero]
    rw [hzz]
    exact fun h => hne (mul_left_cancel h).symm
  · exact fun h => (h hz).elim


theorem Conjectures.LanglandsBridges.BridgeV1EisensteinSumHeckeModel : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [AddCommGroup V] [Module ℂ V] (P C L Γ : Subgroup G) (τ : Representation ℂ (↥P) V)
      (ℓ : V →ₗ[ℂ] ℂ) (N : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type)
      [CommRing O] [IsDomain O] [Algebra ℂ O]
      (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
      (pt : O →ₐ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)),
      let R := Representation.coind P.subtype τ
      let mon := fun p : ↥P => e (AddMonoidAlgebra.single (Multiplicative.toAdd (h p)) 1)
      let sectionAt := fun (x : Ω) (f : G → V) =>
        (∀ p : ↥P, ∀ a, f (p.val * a) = (ev x (mon p) / pt (mon p)) • τ p (f a)) ∧
        ∀ a, ∀ k ∈ L, f (a*k) = f a
      IsCompact (C : Set G) → IsOpen (L : Set G) → L ≤ C → IsClosed (P : Set G) →
      (∀ a : G, ∃ p : ↥P, ∃ c : ↥C, a = p.val * c.val) →
      (∀ p : ↥P, p.val ∈ C → h p = 1) →
      (∀ p : ↥P, p.val ∈ Γ → h p = 1 ∧ ∀ v, ℓ (τ p v) = ℓ v) →
      (∀ K : Subgroup (↥P), IsOpen (K : Set (↥P)) → IsCompact (K : Set (↥P)) →
        ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧
          ∀ x, Iff (x ∈ D) (∀ k ∈ K, τ k x = x)) →
      ∀ (D : Type) (δ : D → ↥Γ),
      (∀ γ : ↥Γ, ∃! i, γ.val * (δ i).val⁻¹ ∈ P) →
      (∀ x f, sectionAt x f → ∀ a : G, Summable (fun i => ℓ (f ((δ i).val * a)))) →
      ∀ σ : Representation ℂ G (G → ℂ), (∀ a f x, σ a f x = f (x * a)) →
      IsCompact (L : Set G) ∧
      (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
        ∃ (d : ℕ) (a : Fin d → G), ∀ x : G, ∃ i, ∃ p : ↥P, ∃ k : ↥K, x = p.val * a i * k.val) ∧
      ∃ (m : G → ℕ) (t : ∀ a, Fin (m a) → G)
        (d : ℕ) (ι : (Fin d → ℂ) →ₗ[ℂ] Representation.coindV P.subtype τ)
        (S : Ω → (Fin d → ℂ) →ₗ[ℂ] (G → V))
        (E : Fin d → Ω → G → ℂ) (Hk : G → Matrix (Fin d) (Fin d) O),
      let F := fun (x : Ω) (u : Fin d → ℂ) => ∑ i, u i • E i x
      (∀ a, (∀ z, Iff (z ∈ DoubleCoset.doubleCoset a L L) (∃ i, (t a i)⁻¹ * z ∈ L)) ∧
        (∀ i j, (t a i)⁻¹ * t a j ∈ L → i = j)) ∧
      Function.Injective ι ∧
      (∀ y, Iff (y ∈ LinearMap.range ι) (∀ k ∈ L, R k y = y)) ∧
      (∀ x u, sectionAt x (S x u) ∧ ∀ c ∈ C, S x u c = (ι u).val c) ∧
      (∀ x f, sectionAt x f → ∃! u, S x u = f) ∧
      (∀ x u a, HasSum (fun i => ℓ (S x u ((δ i).val * a))) (F x u a)) ∧
      (∀ x u, (∀ γ ∈ Γ, ∀ a, F x u (γ*a) = F x u a) ∧ ∀ l ∈ L, σ l (F x u) = F x u) ∧
      (∀ a x u y, (∑ j, S x u (y * t a j)) = S x (((Hk a).map (ev x)).mulVec u) y) ∧
      (∀ a x u, (∑ j, σ (t a j) (F x u)) = F x (((Hk a).map (ev x)).mulVec u)) ∧
      (∀ a u, ι (((Hk a).map pt).mulVec u) = ∑ j, R (t a j) (ι u))) := by
  intro G V _ _ _ _ _ _ P C L Γ τ ℓ N Ω O _ _ _ e ev pt h R mon sectionAt hC hLo hLC hP hPC hhC hΓ hadm D δ hδ hsum σ hσ
  classical
  have hLc : IsCompact (L : Set G) := hC.of_isClosed_subset (L.isClosed_of_isOpen hLo) hLC
  have hdc : ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
        ∃ (d : ℕ) (a : Fin d → G), ∀ x : G, ∃ i, ∃ p : ↥P, ∃ k : ↥K, x = p.val * a i * k.val := by
    intro K hK _
    obtain ⟨s, hs⟩ := Esm.cover (C : Set G) hC K hK
    refine ⟨s.card, fun i => (s.equivFin.symm i).1, fun x => ?_⟩
    obtain ⟨p, c, rfl⟩ := hPC x
    obtain ⟨y, hy, hyc⟩ := hs c.1 c.2
    refine ⟨s.equivFin ⟨y, hy⟩, p, ⟨_, hyc⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    group
  refine ⟨hLc, hdc, ?_⟩
  choose m t ht1 ht2 using fun a => Esm.reps L hLo hLc a
  obtain ⟨d0, a0, ha0⟩ := hdc L hLo hLc
  have hfin : FiniteDimensional ℂ (Esm.W P L τ) := Esm.fin P L τ hLo hLc hP hadm d0 a0 ha0
  let d := Module.finrank ℂ (Esm.W P L τ)
  let A : (Fin d → ℂ) ≃ₗ[ℂ] Esm.W P L τ := (Module.finBasis ℂ (Esm.W P L τ)).equivFun.symm
  have hA := fun u => (Esm.mem_W P L τ (A u).1).mp (A u).2
  obtain ⟨H, hH1, hH2, hH3⟩ := Esm.H P C h hPC hhC
  let M : Multiplicative (Fin N → ℤ) →* O := (e : AddMonoidAlgebra ℂ (Fin N → ℤ) →* O).comp (AddMonoidAlgebra.of ℂ (Fin N → ℤ))
  have hM : ∀ p : ↥P, mon p = M (h p) := fun p => rfl
  have hXp : ∀ (x : Ω) (p : ↥P), ev x (mon p) / pt (mon p) = Esm.X M pt (ev x) (h p) := fun x p => rfl
  choose Hk hHk using fun a => Esm.hk M pt P C L τ hLC hC hLo hPC h H hH1 hH2 hH3 a (t a) (ht1 a) (ht2 a) A
  let ι : (Fin d → ℂ) →ₗ[ℂ] Representation.coindV P.subtype τ :=
    (Submodule.inclusion (inf_le_left : Esm.W P L τ ≤ Representation.coindV P.subtype τ)).comp A.toLinearMap
  have hι : ∀ u, (ι u).1 = (A u).1 := fun u => rfl
  let S : Ω → (Fin d → ℂ) →ₗ[ℂ] (G → V) := fun x =>
    { toFun := fun u g => Esm.X M pt (ev x) (H g) • (A u).1 g
      map_add' := fun u v => by
        funext g
        rw [map_add]
        exact smul_add _ _ _
      map_smul' := fun c u => by
        funext g
        rw [map_smul]
        exact smul_comm _ _ _ }
  have hS : ∀ x u g, S x u g = Esm.X M pt (ev x) (H g) • (A u).1 g := fun x u g => rfl
  have hsec : ∀ x u, sectionAt x (S x u) := by
    intro x u
    refine ⟨fun p a => ?_, fun a k hk => ?_⟩
    · rw [hXp, hS, hS, hH1, (hA u).1, map_mul, map_smul, mul_smul]
    · rw [hS, hS, hH2 _ _ (hLC hk), (hA u).2 _ _ hk]
  let E : Fin d → Ω → G → ℂ := fun i x a => ∑' k, ℓ (S x (fun j => if i = j then 1 else 0) ((δ k).val * a))
  have hF : ∀ x (u : Fin d → ℂ) a, HasSum (fun i => ℓ (S x u ((δ i).val * a))) ((∑ i, u i • E i x) a) := by
    intro x u a
    have h1 : (∑ i, u i • E i x) a = ∑ i, u i * E i x a := by
      rw [Finset.sum_apply]; rfl
    have h2 : ∀ k, ℓ (S x u ((δ k).val * a)) =
        ∑ i, u i * ℓ (S x (fun j => if i = j then 1 else 0) ((δ k).val * a)) := by
      intro k
      rw [LinearMap.pi_apply_eq_sum_univ (S x) u, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, map_smul, smul_eq_mul]
    rw [h1]
    simp only [h2]
    exact hasSum_sum fun i _ => ((hsum x _ (hsec x _) a).hasSum).mul_left (u i)
  have hTS : ∀ a x u y, (∑ j, S x u (y * t a j)) = S x (((Hk a).map (ev x)).mulVec u) y := by
    intro a x u y
    rw [hS, hHk]
    rfl
  refine ⟨m, t, d, ι, S, E, Hk, ?_⟩
  intro F
  refine ⟨fun a => ⟨ht1 a, ht2 a⟩, ?_, ?_, fun x u => ⟨hsec x u, fun c hc => ?_⟩, ?_, hF, ?_, hTS, ?_, ?_⟩
  · intro u v huv
    have h1 : (ι u).1 = (ι v).1 := by rw [huv]
    exact A.injective (Subtype.ext h1)
  · intro y
    constructor
    · rintro ⟨u, rfl⟩ k hk
      apply Subtype.ext
      funext g
      exact (hA u).2 g k hk
    · intro hy
      have hw : y.1 ∈ Esm.W P L τ := (Esm.mem_W P L τ y.1).mpr ⟨y.2, fun g k hk =>
        congrFun (congrArg Subtype.val (hy k hk)) g⟩
      refine ⟨A.symm ⟨y.1, hw⟩, Subtype.ext ?_⟩
      rw [hι, LinearEquiv.apply_symm_apply]
  · rw [hS, hH3 c hc, map_one, one_smul, hι]
  · intro x f hf
    have hw : (fun g => (Esm.X M pt (ev x) (H g))⁻¹ • f g) ∈ Esm.W P L τ := by
      refine (Esm.mem_W P L τ _).mpr ⟨fun p g => ?_, fun g k hk => ?_⟩
      · change (Esm.X M pt (ev x) (H (p.val * g)))⁻¹ • f (p.val * g) = τ p ((Esm.X M pt (ev x) (H g))⁻¹ • f g)
        rw [hf.1, hXp, hH1, map_mul, map_smul, smul_smul, mul_inv, mul_right_comm,
          inv_mul_cancel₀ (Esm.X_ne M pt (ev x) _), one_mul]
      · change (Esm.X M pt (ev x) (H (g * k)))⁻¹ • f (g * k) = _
        rw [hf.2 _ _ hk, hH2 _ _ (hLC hk)]
    refine ⟨A.symm ⟨_, hw⟩, ?_, fun u hu => ?_⟩
    · funext g
      change S x _ g = f g
      rw [hS, LinearEquiv.apply_symm_apply]
      exact smul_inv_smul₀ (Esm.X_ne M pt (ev x) _) _
    · rw [LinearEquiv.eq_symm_apply]
      apply Subtype.ext
      funext g
      change _ = (Esm.X M pt (ev x) (H g))⁻¹ • f g
      rw [← hu, hS, inv_smul_smul₀ (Esm.X_ne M pt (ev x) _)]
  · intro x u
    refine ⟨fun γ hγ a => ?_, fun l hl => ?_⟩
    · refine (Esm.gam P Γ δ hδ (fun g => ℓ (S x u g)) (fun η hη hη' b => ?_) γ hγ a _ (hF x u a)).unique (hF x u (γ * a)) |>.symm
      have h1 := hΓ ⟨η, hη⟩ hη'
      have h2 := (hsec x u).1 ⟨η, hη⟩ b
      rw [hXp, h1.1, map_one, one_smul] at h2
      change ℓ (S x u (η * b)) = ℓ (S x u b)
      rw [show S x u (η * b) = _ from h2, h1.2]
    · funext a
      rw [hσ]
      refine (hF x u (a * l)).unique ?_
      refine (hF x u a).congr_fun fun i => ?_
      rw [← mul_assoc, (hsec x u).2 _ l hl]
  · intro a x u
    funext b
    rw [Finset.sum_apply]
    simp only [hσ]
    refine (hasSum_sum fun j _ => hF x u (b * t a j)).unique ?_
    refine (hF x (((Hk a).map (ev x)).mulVec u) b).congr_fun fun i => ?_
    rw [← hTS, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc]
  · intro a u
    apply Subtype.ext
    funext g
    have h1 := hHk a pt u g
    simp only [Esm.X_pt, one_smul] at h1
    have h2 : ∀ w : Representation.coindV P.subtype τ, w.1 g =
      ((LinearMap.proj g).comp (Representation.coindV P.subtype τ).subtype : _ →ₗ[ℂ] V) w := fun w => rfl
    rw [hι, h1, h2, map_sum]
    rfl
