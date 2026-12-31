import Mathlib

open scoped Topology in
theorem pt_box {X : Type} (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (K : ∀ i, Subgroup (G i))
    (O : Set (RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite)) (hO : IsOpen O)
    (h1 : 1 ∈ O) :
    ∃ (F : Finset X) (W : ∀ i, Set (G i)), (∀ i, IsOpen (W i) ∧ 1 ∈ W i) ∧
      ∀ a : RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite,
        (∀ i, a i ∈ K i) → (∀ i ∈ F, a i ∈ W i) → a ∈ O := by
  classical
  let m := RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) Filter.cofinite
  have hm : Continuous m := RestrictedProduct.isEmbedding_structureMap.continuous
  let e : ∀ i, (K i : Set (G i)) := fun i => ⟨1, (K i).one_mem⟩
  have he : e ∈ m ⁻¹' O := by
    have : m e = 1 := RestrictedProduct.ext _ _ fun i => rfl
    change m e ∈ O
    rw [this]; exact h1
  obtain ⟨F, u, hu, hF⟩ := isOpen_pi_iff.1 (hO.preimage hm) e he
  have hW : ∀ i, ∃ W : Set (G i), IsOpen W ∧ 1 ∈ W ∧
      (i ∈ F → ∀ (x : G i) (hx : x ∈ (K i : Set (G i))), x ∈ W → (⟨x, hx⟩ : (K i : Set (G i))) ∈ u i) := by
    intro i
    by_cases hi : i ∈ F
    · obtain ⟨W, hW, hWu⟩ := isOpen_induced_iff.1 (hu i hi).1
      refine ⟨W, hW, ?_, fun _ x hx hxW => ?_⟩
      · have h2 := (hu i hi).2
        rw [← hWu] at h2
        exact h2
      · rw [← hWu]; exact hxW
    · exact ⟨Set.univ, isOpen_univ, trivial, fun h => absurd h hi⟩
  choose W hWo hW1 hWu using hW
  refine ⟨F, W, fun i => ⟨hWo i, hW1 i⟩, fun a ha haW => ?_⟩
  have h2 : (fun i => ⟨a i, ha i⟩ : ∀ i, (K i : Set (G i))) ∈ m ⁻¹' O :=
    hF fun i hi => hWu i hi _ _ (haW i hi)
  exact h2

theorem pt_level {X : Type} (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] (K : ∀ i, Subgroup (G i)) (U : Set X)
    (hK : ∀ i, IsOpen (K i : Set (G i)))
    (hU : ∀ i ∉ U, ∀ O : Set (G i), IsOpen O → 1 ∈ O →
        ∃ D : Subgroup (G i), IsOpen (D : Set (G i)) ∧ (D : Set (G i)) ⊆ O)
    (O : Set (RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite)) (hO : IsOpen O)
    (h1 : 1 ∈ O) :
    ∃ (F : Finset X) (L : ∀ i, Subgroup (G i)), (∀ i, L i ≤ K i ∧ IsOpen (L i : Set (G i))) ∧
      (∀ i ∈ U, L i = K i) ∧ {i | L i ≠ K i}.Finite ∧
      ∀ a : RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite,
        (∀ i, a i ∈ L i) → (∀ i ∈ F, i ∈ U → a i = 1) → a ∈ O := by
  classical
  obtain ⟨F, W, hW, hF⟩ := pt_box G K O hO h1
  have hL : ∀ i, ∃ L : Subgroup (G i), (L ≤ K i ∧ IsOpen (L : Set (G i))) ∧
      (i ∈ U → L = K i) ∧ (i ∉ F → L = K i) ∧ (i ∈ F → i ∉ U → (L : Set (G i)) ⊆ W i) := by
    intro i
    by_cases h : i ∈ F ∧ i ∉ U
    · obtain ⟨D, hD, hDW⟩ := hU i h.2 (W i) (hW i).1 (hW i).2
      exact ⟨D ⊓ K i, ⟨inf_le_right, hD.inter (hK i)⟩, fun h' => absurd h' h.2,
        fun h' => absurd h.1 h', fun _ _ x hx => hDW hx.1⟩
    · exact ⟨K i, ⟨le_rfl, hK i⟩, fun _ => rfl, fun _ => rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose L hL1 hL2 hL3 hL4 using hL
  refine ⟨F, L, hL1, hL2, F.finite_toSet.subset fun i hi => ?_, fun a ha h => ?_⟩
  · by_contra h
    exact hi (hL3 i h)
  · refine hF a (fun i => (hL1 i).1 (ha i)) fun i hi => ?_
    by_cases hiU : i ∈ U
    · rw [h i hi hiU]; exact (hW i).2
    · exact hL4 i hi hiU (ha i)

theorem pt_top {X : Type} (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] (K L : ∀ i, Subgroup (G i))
    (hK : ∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i)))
    (hL : ∀ i, L i ≤ K i ∧ IsOpen (L i : Set (G i))) (hf : {i | L i ≠ K i}.Finite) :
    IsOpen {a : RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite |
      ∀ i, a i ∈ L i} ∧
    IsCompact {a : RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite |
      ∀ i, a i ∈ L i} := by
  have hev : ∀ i, Continuous fun a : RestrictedProduct G (fun i => (K i : Set (G i)))
      Filter.cofinite => a i := fun i => RestrictedProduct.continuous_eval i
  constructor
  · have h1 : IsOpen {a : RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite |
        ∀ i, a.1 i ∈ (K i : Set (G i))} := RestrictedProduct.isOpen_forall_mem fun i => (hK i).1
    have h2 := h1.inter (hf.isOpen_biInter fun i _ => (hL i).2.preimage (hev i))
    convert h2 using 1
    ext a
    constructor
    · intro h
      exact ⟨fun i => (hL i).1 (h i), Set.mem_iInter₂.2 fun i _ => h i⟩
    · rintro ⟨h, h'⟩ i
      by_cases hi : L i = K i
      · rw [hi]; exact h i
      · exact Set.mem_iInter₂.1 h' i hi
  · haveI : ∀ i, CompactSpace (K i : Set (G i)) := fun i => isCompact_iff_compactSpace.1 (hK i).2
    have h1 : IsCompact (Set.range (RestrictedProduct.structureMap G (fun i => (K i : Set (G i)))
        Filter.cofinite)) :=
      isCompact_range RestrictedProduct.isEmbedding_structureMap.continuous
    rw [RestrictedProduct.range_structureMap] at h1
    have h3 : IsClosed (⋂ i, (fun a : RestrictedProduct G (fun i => (K i : Set (G i)))
        Filter.cofinite => a i) ⁻¹' (L i : Set (G i))) :=
      isClosed_iInter fun i => ((L i).isClosed_of_isOpen (hL i).2).preimage (hev i)
    convert h1.inter_right h3 using 1
    ext a
    constructor
    · intro h
      exact ⟨fun i => (hL i).1 (h i), Set.mem_iInter.2 fun i => h i⟩
    · rintro ⟨_, h'⟩ i
      exact Set.mem_iInter.1 h' i

theorem pt_loc {G M V : Type} [Group G] [Group M] [AddCommGroup V] [Module ℂ V]
    (K P : Subgroup G) (D : Subgroup M) (q : P →* M) (s : M →* P) (d : M →* ℂˣ)
    (π : Representation ℂ M V) (v : V) (f : G → ℂ) (c : ℂ) (T : Finset M) (R : M → Finset P)
    (hI : ∀ x : G, ∃ p : P, p.val⁻¹*x ∈ K) (hqs : ∀ m, q (s m) = m)
    (hq : ∀ p, p.val ∈ K → q p ∈ D) (hs : ∀ m ∈ D, (s m).val ∈ K)
    (hf : ∀ x, ∀ k ∈ K, f (x*k) = f x)
    (hT : ∀ m ∈ T, ∀ m' ∈ T, m⁻¹*m' ∈ D → m = m')
    (hT' : ∀ p : P, f p.val ≠ 0 → ∃ m ∈ T, m⁻¹*q p ∈ D)
    (hR : ∀ m ∈ T, (∀ a ∈ R m, q a = 1 ∧ f (s m * a).val ≠ 0) ∧
          (∀ a ∈ R m, ∀ b ∈ R m, a.val⁻¹*b.val ∈ K → a = b) ∧
          (∀ a : P, q a = 1 → f (s m * a).val ≠ 0 → ∃ b ∈ R m, b.val⁻¹*a.val ∈ K))
    (hc : (∑ m ∈ T, ((d m : ℂ) * ∑ a ∈ R m, f (s m * a).val) • π m v) = c • v) :
    ∃ (n : ℕ) (y : Fin n → P), (∀ l, f (y l).val ≠ 0) ∧
      (∀ x, f x ≠ 0 → ∃! l, (y l).val⁻¹ * x ∈ K) ∧
      ∑ l, f (y l).val • ((d (q (y l)) : ℂ) • π (q (y l)) v) = c • v := by
  classical
  let E : Finset (Σ _ : M, P) := T.sigma fun m => R m
  let e : Fin E.card ≃ E := E.equivFin.symm
  have hE : ∀ l, (e l).1.1 ∈ T ∧ (e l).1.2 ∈ R (e l).1.1 := fun l => Finset.mem_sigma.1 (e l).2
  have hqy : ∀ l, q (s (e l).1.1 * (e l).1.2) = (e l).1.1 := by
    intro l
    rw [map_mul, hqs, ((hR _ (hE l).1).1 _ (hE l).2).1, mul_one]
  refine ⟨E.card, fun l => s (e l).1.1 * (e l).1.2,
    fun l => ((hR _ (hE l).1).1 _ (hE l).2).2, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp⟩ := hI x
    have hfp : f p.val ≠ 0 := by
      have h := hf p.val _ hp
      rw [mul_inv_cancel_left] at h
      rw [← h]; exact hx
    obtain ⟨m, hm, hmD⟩ := hT' p hfp
    let δ := m⁻¹ * q p
    let a : P := (s m)⁻¹ * p * (s δ)⁻¹
    have hsa : s m * a = p * (s δ)⁻¹ := by
      change s m * ((s m)⁻¹ * p * (s δ)⁻¹) = _
      group
    have hqa : q a = 1 := by
      change q ((s m)⁻¹ * p * (s δ)⁻¹) = 1
      rw [map_mul, map_mul, map_inv, map_inv, hqs, hqs]
      exact mul_inv_cancel _
    have hfa : f (s m * a).val ≠ 0 := by
      rw [hsa]
      change f (p.val * (s δ).val⁻¹) ≠ 0
      rw [hf _ _ (K.inv_mem (hs _ hmD))]
      exact hfp
    obtain ⟨b, hb, hbK⟩ := (hR m hm).2.2 a hqa hfa
    refine ⟨e.symm ⟨⟨m, b⟩, Finset.mem_sigma.2 ⟨hm, hb⟩⟩, ?_, ?_⟩
    · change (s (e (e.symm _)).1.1 * (e (e.symm _)).1.2).val⁻¹ * x ∈ K
      rw [Equiv.apply_symm_apply]
      have h1 : (s m * b).val⁻¹ * x = (b.val⁻¹ * a.val) * ((s δ).val * (p.val⁻¹ * x)) := by
        change ((s m).val * b.val)⁻¹ * x =
          (b.val⁻¹ * ((s m).val⁻¹ * p.val * (s δ).val⁻¹)) * ((s δ).val * (p.val⁻¹ * x))
        group
      change (s m * b).val⁻¹ * x ∈ K
      rw [h1]
      exact K.mul_mem hbK (K.mul_mem (hs _ hmD) hp)
    · intro l hl
      have hb' : (s m * b).val⁻¹ * x ∈ K := by
        have h1 : (s m * b).val⁻¹ * x = (b.val⁻¹ * a.val) * ((s δ).val * (p.val⁻¹ * x)) := by
          change ((s m).val * b.val)⁻¹ * x =
            (b.val⁻¹ * ((s m).val⁻¹ * p.val * (s δ).val⁻¹)) * ((s δ).val * (p.val⁻¹ * x))
          group
        rw [h1]
        exact K.mul_mem hbK (K.mul_mem (hs _ hmD) hp)
      have h2 : ((s (e l).1.1 * (e l).1.2)⁻¹ * (s m * b)).val ∈ K := by
        have h3 := K.mul_mem hl (K.inv_mem hb')
        have h4 : ((s (e l).1.1 * (e l).1.2)⁻¹ * (s m * b)).val =
            (s (e l).1.1 * (e l).1.2).val⁻¹ * x * ((s m * b).val⁻¹ * x)⁻¹ := by
          change (s (e l).1.1 * (e l).1.2).val⁻¹ * (s m * b).val = _
          group
        rw [h4]; exact h3
      have h5 := hq _ h2
      rw [map_mul, map_inv, hqy, map_mul, hqs, ((hR m hm).1 b hb).1, mul_one] at h5
      have h6 : (e l).1.1 = m := hT _ (hE l).1 _ hm h5
      have h7 : (e l).1.2 = b := by
        have hbl := (hE l).2
        rw [h6] at hbl h2
        refine (hR m hm).2.1 _ hbl _ hb ?_
        have h8 : (e l).1.2.val⁻¹ * b.val = ((s m * (e l).1.2)⁻¹ * (s m * b)).val := by
          change _ = ((s m).val * (e l).1.2.val)⁻¹ * ((s m).val * b.val)
          group
        rw [h8]; exact h2
      rw [Equiv.eq_symm_apply]
      apply Subtype.ext
      exact Sigma.ext h6 (heq_of_eq h7)
  · have h1 : ∀ l, f (s (e l).1.1 * (e l).1.2).val •
        ((d (q (s (e l).1.1 * (e l).1.2)) : ℂ) • π (q (s (e l).1.1 * (e l).1.2)) v) =
        (fun z : Σ _ : M, P => f (s z.1 * z.2).val • ((d z.1 : ℂ) • π z.1 v)) (e l).1 := by
      intro l
      rw [hqy]
    rw [Finset.sum_congr rfl fun l _ => h1 l,
      e.sum_comp fun z : E => (fun z : Σ _ : M, P => f (s z.1 * z.2).val •
        ((d z.1 : ℂ) • π z.1 v)) z.1,
      Finset.sum_coe_sort E fun z : Σ _ : M, P => f (s z.1 * z.2).val • ((d z.1 : ℂ) • π z.1 v),
      Finset.sum_sigma, ← hc]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only
    rw [← Finset.sum_smul, smul_smul, mul_comm]

theorem pt_conj {X : Type} [DecidableEq X] (G : X → Type) [∀ i, Group (G i)]
    (K L : ∀ i, Subgroup (G i)) (i : X) (hi : L i = K i)
    (j : RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite)
    (hj : ∀ i, j i ∈ L i) (x y : G i) :
    (∀ i', ((RestrictedProduct.mulSingle K i x)⁻¹ * j * RestrictedProduct.mulSingle K i y :
      RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite) i' ∈ L i') ↔
      x⁻¹ * (j i * y) ∈ K i := by
  have e : ∀ i', ((RestrictedProduct.mulSingle K i x)⁻¹ * j * RestrictedProduct.mulSingle K i y :
      RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite) i' =
      (Pi.mulSingle i x i')⁻¹ * j i' * Pi.mulSingle i y i' := fun _ => rfl
  constructor
  · intro h
    have h1 := h i
    rw [e, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, hi, mul_assoc] at h1
    exact h1
  · intro h i'
    rw [e]
    by_cases h' : i' = i
    · subst h'
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, hi, mul_assoc]
      exact h
    · rw [Pi.mulSingle_eq_of_ne h', Pi.mulSingle_eq_of_ne h', inv_one, one_mul, mul_one]
      exact hj i'

theorem Conjectures.LanglandsBridges.BridgeV1HyperspecialLevelAndParabolicTransfer : (by
  classical
  exact
    ∀ (X : Type) (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K P : ∀ i, Subgroup (G i)) (U : Set X),
      let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
      let loc := fun (i : X) (x : G i) => RestrictedProduct.mulSingle K i x
      (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
      (∀ i ∉ U, ∀ O : Set (G i), IsOpen O → 1 ∈ O →
        ∃ D : Subgroup (G i), IsOpen (D : Set (G i)) ∧ (D : Set (G i)) ⊆ O) →
      ∀ (Q : Subgroup A) (V : Type) [AddCommGroup V] [Module ℂ V]
        (τ : Representation ℂ (↥Q) V) (v : V),
      (∀ a, Iff (a ∈ Q) (∀ i, a i ∈ P i)) →
      v ≠ 0 → IsLocallyConstant (fun p => τ p v) →
      ∀ (M : U → Type) [∀ i, Group (M i)] (D : ∀ i, Subgroup (M i))
        (q : ∀ i : U, ↥(P i.val) →* M i) (s : ∀ i : U, M i →* ↥(P i.val))
        (d : ∀ i, M i →* ℂˣ) (π : ∀ i, Representation ℂ (M i) V),
      (∀ i : U, ∀ x : G i.val, ∃ p : ↥(P i.val), p.val⁻¹*x ∈ K i.val) →
      (∀ i m, q i (s i m) = m) →
      (∀ i p, p.val ∈ K i.val → q i p ∈ D i) →
      (∀ i, ∀ m ∈ D i, (s i m).val ∈ K i.val ∧ d i m = 1 ∧ π i m v = v) →
      (∀ (i : U) (p : ↥(P i.val)) (a : ↥Q), a.val = loc i.val p.val →
        τ a v = (d i (q i p) : ℂ) • π i (q i p) v) →
      ∀ (I : Type) (u : I → U) (f : ∀ t : I, G (u t).val → ℂ) (c : I → ℂ)
        (T : ∀ t : I, Finset (M (u t))) (R : ∀ t : I, M (u t) → Finset (↥(P (u t).val))),
      (∀ t, let i := u t
        (∀ x, ∀ k ∈ K i.val, f t (k*x) = f t x ∧ f t (x*k) = f t x) ∧
        (∀ m ∈ T t, ∀ m' ∈ T t, m⁻¹*m' ∈ D i → m = m') ∧
        (∀ p : ↥(P i.val), f t p.val ≠ 0 → ∃ m ∈ T t, m⁻¹*q i p ∈ D i) ∧
        (∀ m ∈ T t,
          (∀ a ∈ R t m, q i a = 1 ∧ f t (s i m * a).val ≠ 0) ∧
          (∀ a ∈ R t m, ∀ b ∈ R t m, a.val⁻¹*b.val ∈ K i.val → a = b) ∧
          (∀ a : ↥(P i.val), q i a = 1 → f t (s i m * a).val ≠ 0 →
            ∃ b ∈ R t m, b.val⁻¹*a.val ∈ K i.val)) ∧
        (∑ m ∈ T t, ((d i m : ℂ) * ∑ a ∈ R t m, f t (s i m * a).val) • π i m v) = c t • v) →
      ∃ (J : Subgroup A) (H : I → Subgroup A) (n : I → ℕ)
        (g : ∀ t, Fin (n t) → A) (w : ∀ t, Fin (n t) → ℂ),
      IsOpen (J : Set A) ∧ IsCompact (J : Set A) ∧
      (∃ L : ∀ i, Subgroup (G i), (∀ i, L i ≤ K i ∧ IsOpen (L i : Set (G i))) ∧
        (∀ i ∈ U, L i = K i) ∧ {i | L i ≠ K i}.Finite ∧
        ∀ a : A, Iff (a ∈ J) (∀ i, a i ∈ L i)) ∧
      (∀ a ∈ J, ∀ i, a i ∈ K i) ∧
      (∀ a : A, (∀ i ∈ U, a i ∈ K i) → (∀ i ∉ U, a i = 1) → a ∈ J) ∧
      (∀ p : ↥Q, p.val ∈ J → τ p v = v) ∧
      (∀ t x, Iff (x ∈ H t) (∃ y, x = loc (u t).val y)) ∧
      (∀ t, ∀ x ∈ H t, ∃ p : ↥Q, ∃ j : ↥J, x = p.val * j.val) ∧
      (∀ t, ∀ j ∈ J, ∀ x ∈ H t, j*x*j⁻¹ ∈ H t) ∧
      (∀ t l, g t l ∈ H t ∧ w t l = f t (g t l (u t).val) ∧ w t l ≠ 0) ∧
      (∀ t x, f t x ≠ 0 → ∃! l, (g t l)⁻¹ * loc (u t).val x ∈ J) ∧
      (∀ t, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin (n t)), ∀ l,
        w t (σ l) = w t l ∧ (g t (σ l))⁻¹ * j * g t l ∈ J) ∧
      (∀ t, ∀ p : Fin (n t) → ↥Q, (∀ l, (p l).val⁻¹ * g t l ∈ J) →
        ∑ l, w t l • τ (p l) v = c t • v)) := by
  classical
  intro X G _ _ _ _ K P U A loc hK hU Q V _ _ τ v hQ hv hlc M _ D q s d π hI hqs hq hD hτ I u f c T R hT
  have hloc : ∀ t, _ := fun t => pt_loc (K (u t).val) (P (u t).val) (D (u t)) (q (u t)) (s (u t))
    (d (u t)) (π (u t)) v (f t) (c t) (T t) (R t) (hI (u t)) (hqs (u t)) (hq (u t))
    (fun m hm => (hD (u t) m hm).1) (fun x k hk => ((hT t).1 x k hk).2) (hT t).2.1 (hT t).2.2.1
    (hT t).2.2.2.1 (hT t).2.2.2.2
  choose n y hy1 hy2 hy3 using hloc
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (hlc.isOpen_fiber v)
  have hO' : ∀ p : Q, p.val ∈ O ↔ τ p v = v := fun p => by
    change p ∈ Subtype.val ⁻¹' O ↔ _
    rw [hOe]; rfl
  have h1O : (1 : A) ∈ O := (hO' 1).2 (by rw [map_one]; rfl)
  obtain ⟨F, L, hL1, hL2, hL3, hL4⟩ := pt_level G K U (fun i => (hK i).1) hU O hO h1O
  let J : Subgroup A :=
    { carrier := {a | ∀ i, a i ∈ L i}
      mul_mem' := fun {a b} ha hb i => (L i).mul_mem (ha i) (hb i)
      one_mem' := fun i => (L i).one_mem
      inv_mem' := fun {a} ha i => (L i).inv_mem (ha i) }
  have hJ : ∀ a : A, a ∈ J ↔ ∀ i, a i ∈ L i := fun a => Iff.rfl
  have hle : ∀ (i : X) (x : G i) (i' : X), loc i x i' = Pi.mulSingle i x i' := fun _ _ _ => rfl
  have hlQ : ∀ (i : X) (x : G i), x ∈ P i → loc i x ∈ Q := by
    intro i x hx
    refine (hQ _).2 fun i' => ?_
    rw [hle]
    by_cases h : i' = i
    · subst h; rw [Pi.mulSingle_eq_same]; exact hx
    · rw [Pi.mulSingle_eq_of_ne h]; exact (P i').one_mem
  have hmul : ∀ (i : X) (x y : G i), loc i (x * y) = loc i x * loc i y :=
    fun i x y => RestrictedProduct.mulSingle_mul K i x y
  have hinv : ∀ (i : X) (x : G i), loc i x⁻¹ = (loc i x)⁻¹ :=
    fun i x => RestrictedProduct.mulSingle_inv K i x
  have hlJ : ∀ (i : X) (x : G i), i ∈ U → (loc i x ∈ J ↔ x ∈ K i) := by
    intro i x hi
    rw [hJ]
    constructor
    · intro h
      have h1 := h i
      rw [hle, Pi.mulSingle_eq_same, hL2 i hi] at h1
      exact h1
    · intro h i'
      rw [hle]
      by_cases h' : i' = i
      · subst h'; rw [Pi.mulSingle_eq_same, hL2 _ hi]; exact h
      · rw [Pi.mulSingle_eq_of_ne h']; exact (L i').one_mem
  have hfixl : ∀ (i : U) (p : P i.val), p.val ∈ K i.val →
      τ ⟨loc i.val p.val, hlQ _ _ p.2⟩ v = v := by
    intro i p hp
    obtain ⟨-, h2, h3⟩ := hD i _ (hq i p hp)
    rw [hτ i p ⟨loc i.val p.val, hlQ _ _ p.2⟩ rfl, h2, h3, Units.val_one, one_smul]
  have hfix : ∀ S : Finset X, (∀ i ∈ S, i ∈ U) → ∀ a : Q, a.val ∈ J →
      (∀ i ∈ F, i ∈ U → i ∉ S → a.val i = 1) → τ a v = v := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ a ha h
      exact (hO' a).1 (hL4 a.val ha fun i hi hiU => h i hi hiU (Finset.notMem_empty i))
    | insert i S hiS ih =>
      intro hS a ha h
      have hiU := hS i (Finset.mem_insert_self _ _)
      have haP : a.val i ∈ P i := (hQ _).1 a.2 i
      have haK : a.val i ∈ K i := (hL1 i).1 (ha i)
      let b : Q := ⟨loc i (a.val i), hlQ _ _ haP⟩
      have hb : τ b v = v := hfixl ⟨i, hiU⟩ ⟨a.val i, haP⟩ haK
      have hab : τ (a * b⁻¹) v = v := by
        refine ih (fun i hi => hS i (Finset.mem_insert_of_mem hi)) _
          (J.mul_mem ha (J.inv_mem ((hlJ i _ hiU).2 haK))) fun i' hi' hU' hS' => ?_
        change a.val i' * (loc i (a.val i) i')⁻¹ = 1
        rw [hle]
        by_cases h' : i' = i
        · subst h'; rw [Pi.mulSingle_eq_same, mul_inv_cancel]
        · rw [Pi.mulSingle_eq_of_ne h', inv_one, mul_one]
          exact h i' hi' hU' fun h2 => (Finset.mem_insert.1 h2).elim h' hS'
      have e : a = (a * b⁻¹) * b := (inv_mul_cancel_right a b).symm
      rw [e, map_mul]
      change τ (a * b⁻¹) (τ b v) = v
      rw [hb, hab]
  have hfixJ : ∀ p : Q, p.val ∈ J → τ p v = v := fun p hp =>
    hfix (F.filter fun i => i ∈ U) (fun i hi => (Finset.mem_filter.1 hi).2) p hp
      fun i hi hiU h => absurd (Finset.mem_filter.2 ⟨hi, hiU⟩) h
  have hfr : ∀ t x k, k ∈ K (u t).val → f t (x * k) = f t x := fun t x k hk =>
    ((hT t).1 x k hk).2
  obtain ⟨htop1, htop2⟩ := pt_top G K L hK hL1 hL3
  refine ⟨J, fun t => (RestrictedProduct.mulSingleMonoidHom K (u t).val).range, n,
    fun t l => loc (u t).val (y t l).val, fun t l => f t (y t l).val, htop1, htop2,
    ⟨L, hL1, hL2, hL3, hJ⟩, fun a ha i => (hL1 i).1 (ha i), ?_, hfixJ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a h1 h2 i
    by_cases hi : i ∈ U
    · rw [hL2 i hi]; exact h1 i hi
    · rw [h2 i hi]; exact (L i).one_mem
  · intro t x
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩; exact ⟨z, rfl⟩
  · rintro t x ⟨z, rfl⟩
    obtain ⟨p, hp⟩ := hI (u t) z
    refine ⟨⟨loc (u t).val p.val, hlQ _ _ p.2⟩, ⟨loc (u t).val (p.val⁻¹ * z),
      (hlJ _ _ (u t).2).2 hp⟩, ?_⟩
    change loc (u t).val z = loc (u t).val p.val * loc (u t).val (p.val⁻¹ * z)
    rw [← hmul, mul_inv_cancel_left]
  · rintro t j - x ⟨z, rfl⟩
    refine ⟨j (u t).val * z * (j (u t).val)⁻¹, ?_⟩
    refine RestrictedProduct.ext _ _ fun i' => ?_
    change Pi.mulSingle (u t).val (j (u t).val * z * (j (u t).val)⁻¹) i' =
      j i' * Pi.mulSingle (u t).val z i' * (j i')⁻¹
    by_cases h : i' = (u t).val
    · subst h; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, mul_one, mul_inv_cancel]
  · intro t l
    refine ⟨⟨_, rfl⟩, ?_, hy1 t l⟩
    rw [hle, Pi.mulSingle_eq_same]
  · intro t x hx
    have e : ∀ l, ((loc (u t).val (y t l).val)⁻¹ * loc (u t).val x ∈ J ↔
        (y t l).val⁻¹ * x ∈ K (u t).val) := by
      intro l
      rw [← hinv, ← hmul]
      exact hlJ _ _ (u t).2
    obtain ⟨l, hl, hl'⟩ := hy2 t x hx
    exact ⟨l, (e l).2 hl, fun l1 h1 => hl' l1 ((e l1).1 h1)⟩
  · intro t j hj
    have hjK : j (u t).val ∈ K (u t).val := (hL1 _).1 (hj _)
    have hfl : ∀ l, f t (j (u t).val * (y t l).val) = f t (y t l).val := fun l =>
      ((hT t).1 _ _ hjK).1
    have hex : ∀ l, ∃ l', (y t l').val⁻¹ * (j (u t).val * (y t l).val) ∈ K (u t).val := fun l =>
      (hy2 t _ (by rw [hfl]; exact hy1 t l)).exists
    choose σ hσ using hex
    have hinj : Function.Injective σ := by
      intro l1 l2 h12
      have h1 := hσ l1
      have h2 := hσ l2
      rw [← h12] at h2
      have h3 := (K (u t).val).mul_mem ((K (u t).val).inv_mem h1) h2
      have h4 : ((y t (σ l1)).val⁻¹ * (j (u t).val * (y t l1).val))⁻¹ *
          ((y t (σ l1)).val⁻¹ * (j (u t).val * (y t l2).val)) = (y t l1).val⁻¹ * (y t l2).val := by
        group
      rw [h4] at h3
      refine (hy2 t _ (hy1 t l2)).unique h3 ?_
      rw [inv_mul_cancel]; exact (K _).one_mem
    refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj), fun l => ⟨?_, ?_⟩⟩
    · change f t (y t (σ l)).val = f t (y t l).val
      have h1 := hfr t (y t (σ l)).val _ (hσ l)
      rw [mul_inv_cancel_left, hfl] at h1
      exact h1.symm
    · exact (pt_conj G K L (u t).val (hL2 _ (u t).2) j hj _ _).2 (hσ l)
  · intro t p hp
    rw [← hy3 t]
    refine Finset.sum_congr rfl fun l _ => ?_
    let g : Q := ⟨loc (u t).val (y t l).val, hlQ _ _ (y t l).2⟩
    have h1 : τ ((p l)⁻¹ * g) v = v := hfixJ _ (hp l)
    have h2 : τ (p l) v = τ g v := by
      conv_lhs => rw [← h1]
      have e : g = p l * ((p l)⁻¹ * g) := (mul_inv_cancel_left _ _).symm
      conv_rhs => rw [e, map_mul]
      rfl
    rw [h2, hτ (u t) (y t l) g rfl]
