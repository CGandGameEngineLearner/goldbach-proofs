import Mathlib

/-! `si_*` and `bq_*` helpers reproduced from the verified module
`Conjectures.LanglandsBridges.BridgeV1ChamberToGlobalQuotient`. -/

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

open scoped Topology in
theorem bq_sepmono {n : ℕ} (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (U : Set (Fin n → ℂ)) (ho : IsOpen U)
    (hne : U.Nonempty) (hnz : ∀ x ∈ U, ∀ j, x j ≠ 0)
    (h : ∀ x ∈ U, ∑ a ∈ s, c a * ∏ j, x j ^ a j = 0) :
    ∀ a ∈ s, c a = 0 := by
  classical
  induction s using Finset.induction_on generalizing c U with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := hne
    have hrest (b) (hb : b ∈ s) : c b = 0 := by
      obtain ⟨j,hj⟩ := Function.ne_iff.mp (show b ≠ a by rintro rfl; contradiction)
      let T (q : ℝ) (z : Fin n → ℂ) (i : Fin n) := if i = j then (q : ℂ) * z i else z i
      have ht : Continuous (fun q => T q x) := by
        apply continuous_pi
        intro i
        by_cases hij : i = j <;> simp [T, hij] <;> fun_prop
      have hlim : ∀ᶠ q in 𝓝[>] (1 : ℝ), T q x ∈ U :=
        by
          have h1 : T 1 x = x := by funext i; simp [T]
          exact (ht.continuousWithinAt).eventually (ho.mem_nhds (show T 1 x ∈ U by rw [h1]; exact hx))
      obtain ⟨q,hq,hqx⟩ := (Filter.Eventually.and (show ∀ᶠ q in 𝓝[>] (1 : ℝ), (1 : ℝ) < q from self_mem_nhdsWithin) hlim).exists
      change (1 : ℝ) < q at hq
      have htc : Continuous (T q) := by
        apply continuous_pi
        intro i
        by_cases hij : i = j <;> simp [T, hij] <;> fun_prop
      have hscale (z : Fin n → ℂ) (d : Fin n → ℤ) :
          (∏ i, T q z i ^ d i) = (q : ℂ) ^ d j * ∏ i, z i ^ d i := by
        have hh : (q : ℂ) ^ d j = ∏ i : Fin n, if i = j then (q : ℂ) ^ d i else 1 := by simp
        rw [hh, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hij : i = j <;> simp [T, hij, mul_zpow]
      have hc := ih (fun d => c d * ((q : ℂ) ^ d j - (q : ℂ) ^ a j))
        (U ∩ T q ⁻¹' U) (ho.inter (ho.preimage htc)) ⟨x,hx,hqx⟩
        (fun z hz => hnz z hz.1) (by
          intro z hz
          have h₁ := h z hz.1
          have h₂ := h (T q z) hz.2
          have hh := congrArg₂ (· - ·) h₂ (congrArg ((q : ℂ) ^ a j * ·) h₁)
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha] at hh
          simp only [hscale, mul_zero, sub_zero] at hh
          rw [← zero_add (∑ d ∈ s, c d * ((q : ℂ) ^ d j - (q : ℂ) ^ a j) * ∏ i, z i ^ d i)]
          refine Eq.trans (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)) hh
          · ring
          · intro d _; ring) b hb
      refine (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr ?_)
      intro he
      apply hj
      apply (zpow_right_strictMono₀ hq).injective
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_zpow] using he
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hds
    · have he := h x hx
      rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun b hb => by rw [hrest b hb, zero_mul])] at he
      have hz : c d * (∏ i, x i ^ d i) = 0 := by simpa using he
      exact (mul_eq_zero.mp hz).resolve_right (Finset.prod_ne_zero_iff.mpr
        fun i _ => zpow_ne_zero _ (hnz x hx i))
    · exact hrest d hds

theorem bq_dense {N : ℕ} {Ω : Set (Fin N → ℂ)} {O : Type} [CommRing O] [Algebra ℂ O]
    (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hnz : ∀ (x : Ω) (j : Fin N), x.val j ≠ 0)
    (hev : ∀ (x : Ω) (v : Fin N → ℤ) (c : ℂ),
      ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j)
    (r : O) (h : ∀ x, ev x r = 0) : r = 0 := by
  classical
  obtain ⟨a, rfl⟩ := e.surjective r
  have he : ∑ v ∈ a.coeff.support, AddMonoidAlgebra.single v (a.coeff v) = a :=
    AddMonoidAlgebra.sum_coeff_single a
  have hh := bq_sepmono a.coeff.support a.coeff Ω ho hne (fun x hx => hnz ⟨x, hx⟩) (by
    intro x hx
    have h' := h ⟨x, hx⟩
    rw [← he, map_sum, map_sum] at h'
    simpa only [hev] using h')
  rw [← he, Finset.sum_eq_zero (fun v hv => by rw [hh v hv]; simp), map_zero]

theorem ca_mat {I O Ω M : Type} [CommRing O] [Algebra ℂ O] [AddCommGroup M] [Module ℂ M]
    [Module (MvPolynomial I ℂ) M] [IsScalarTower ℂ (MvPolynomial I ℂ) M] {d : ℕ}
    (ev : Ω → O →ₐ[ℂ] ℂ) (pt : O →ₐ[ℂ] ℂ) (H : I → Matrix (Fin d) (Fin d) O) (c : I → ℂ)
    (Λ : Ω → (Fin d → ℂ) → M →ₗ[ℂ] ℂ) (hadd : ∀ x u v, Λ x (u + v) = Λ x u + Λ x v)
    (hsm : ∀ x (a : ℂ) u, Λ x (a • u) = a • Λ x u)
    (hX : ∀ x i u z, Λ x u ((MvPolynomial.X i : MvPolynomial I ℂ) • z) =
      Λ x (((H i).map (ev x)).mulVec u) z) (p : MvPolynomial I ℂ) :
    ∃ P : Matrix (Fin d) (Fin d) O,
      (∀ x u z, Λ x u (p • z) = Λ x ((P.map (ev x)).mulVec u) z) ∧
      ∀ u, (∀ i, ((H i).map pt).mulVec u = c i • u) →
        (P.map pt).mulVec u = MvPolynomial.aeval c p • u := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : ∀ (φ : O →ₐ[ℂ] ℂ) (u : Fin d → ℂ),
        ((algebraMap ℂ (Matrix (Fin d) (Fin d) O) a).map φ).mulVec u = a • u := by
      intro φ u
      change (φ.mapMatrix (algebraMap ℂ (Matrix (Fin d) (Fin d) O) a)).mulVec u = _
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    refine ⟨algebraMap ℂ _ a, fun x u z => ?_, fun u _ => ?_⟩
    · have h2 : (MvPolynomial.C a : MvPolynomial I ℂ) • z = a • z :=
        algebraMap_smul (MvPolynomial I ℂ) a z
      rw [h1, h2, map_smul, hsm]; rfl
    · rw [h1, MvPolynomial.aeval_C]; rfl
  | add p q hp hq =>
    obtain ⟨P, hP1, hP2⟩ := hp
    obtain ⟨Q, hQ1, hQ2⟩ := hq
    have h1 : ∀ (φ : O →ₐ[ℂ] ℂ) (u : Fin d → ℂ),
        ((P + Q).map φ).mulVec u = (P.map φ).mulVec u + (Q.map φ).mulVec u := by
      intro φ u
      rw [← Matrix.add_mulVec]
      exact congrArg (fun m => Matrix.mulVec m u) (map_add φ.mapMatrix P Q)
    refine ⟨P + Q, fun x u z => ?_, fun u hu => ?_⟩
    · rw [h1, hadd, add_smul, map_add, hP1, hQ1]; rfl
    · rw [h1, hP2 u hu, hQ2 u hu, map_add, add_smul]
  | mul_X p i hp =>
    obtain ⟨P, hP1, hP2⟩ := hp
    have h1 : ∀ (φ : O →ₐ[ℂ] ℂ) (u : Fin d → ℂ),
        ((H i * P).map φ).mulVec u = ((H i).map φ).mulVec ((P.map φ).mulVec u) := by
      intro φ u
      rw [Matrix.mulVec_mulVec]
      exact congrArg (fun m => Matrix.mulVec m u) (map_mul φ.mapMatrix (H i) P)
    refine ⟨H i * P, fun x u z => ?_, fun u hu => ?_⟩
    · rw [h1, mul_smul, hP1, hX]
    · rw [h1, hP2 u hu, Matrix.mulVec_smul, hu i, smul_smul, map_mul, MvPolynomial.aeval_X]

theorem ca_nak {I M : Type} [AddCommGroup M] [Module ℂ M]
    [Module (MvPolynomial I ℂ) M] [IsScalarTower ℂ (MvPolynomial I ℂ) M]
    [Module.Finite (MvPolynomial I ℂ) M] (c : I → ℂ)
    (h : ∀ p : MvPolynomial I ℂ, (∀ z : M, p • z = 0) → MvPolynomial.aeval c p = 0) :
    ∃ l : M →ₗ[ℂ] ℂ, l ≠ 0 ∧
      ∀ i z, l ((MvPolynomial.X i : MvPolynomial I ℂ) • z) = c i * l z := by
  classical
  let m : Ideal (MvPolynomial I ℂ) := RingHom.ker (MvPolynomial.aeval c : MvPolynomial I ℂ →ₐ[ℂ] ℂ)
  let N : Submodule ℂ M := (m • (⊤ : Submodule (MvPolynomial I ℂ) M)).restrictScalars ℂ
  have hN : N < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro hN
    have h1 : (⊤ : Submodule (MvPolynomial I ℂ) M) ≤ m • ⊤ := by
      intro z _
      have h2 : z ∈ N := by rw [hN]; trivial
      exact h2
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m ⊤
      Module.Finite.fg_top h1
    have h3 := h r fun z => hr0 z trivial
    have h4 : MvPolynomial.aeval c (r - 1) = 0 := hr
    rw [map_sub, h3, map_one, zero_sub] at h4
    exact one_ne_zero (neg_eq_zero.1 h4)
  obtain ⟨l, hl, hlN⟩ := Submodule.exists_le_ker_of_lt_top N hN
  refine ⟨l, hl, fun i z => ?_⟩
  have h0 : (MvPolynomial.X i - MvPolynomial.C (c i) : MvPolynomial I ℂ) ∈ m := by
    have h5 : MvPolynomial.aeval c (MvPolynomial.X i - MvPolynomial.C (c i) : MvPolynomial I ℂ) = 0 := by
      rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      exact sub_self _
    exact RingHom.mem_ker.2 h5
  have h6 : (MvPolynomial.X i - MvPolynomial.C (c i) : MvPolynomial I ℂ) • z ∈
      m • (⊤ : Submodule (MvPolynomial I ℂ) M) :=
    Submodule.smul_mem_smul h0 (Submodule.mem_top (x := z))
  have h1 : (MvPolynomial.X i - MvPolynomial.C (c i) : MvPolynomial I ℂ) • z ∈ N :=
    (Submodule.restrictScalars_mem ℂ _ _).2 h6
  have h2 : l ((MvPolynomial.X i - MvPolynomial.C (c i) : MvPolynomial I ℂ) • z) = 0 :=
    LinearMap.mem_ker.1 (hlN h1)
  have h3 : (MvPolynomial.C (c i) : MvPolynomial I ℂ) • z = c i • z :=
    algebraMap_smul (MvPolynomial I ℂ) (c i) z
  rw [sub_smul, map_sub, h3, map_smul l (c i) z, smul_eq_mul] at h2
  exact sub_eq_zero.1 h2

/-- irreducible quotient of a cyclic representation -/
theorem ca_quot {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (s : V) (hs : s ≠ 0) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (π : Representation ℂ G W)
      (q : Submodule.span ℂ (Set.range (fun a => ρ a s)) →ₗ[ℂ] W),
      Function.Surjective q ∧
      (∀ a (x y : Submodule.span ℂ (Set.range (fun a => ρ a s))),
        y.val = ρ a x.val → q y = π a (q x)) ∧
      (∀ x : Submodule.span ℂ (Set.range (fun a => ρ a s)), x.val = s → q x ≠ 0) ∧
      ∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤ := by
  classical
  let U : Submodule ℂ V := Submodule.span ℂ (Set.range (fun a => ρ a s))
  have hst : ∀ a, ∀ x ∈ U, ρ a x ∈ U := fun a x hx => si_stab ρ s x hx a
  let r : G → U →ₗ[ℂ] U := fun a => (ρ a).restrict (hst a)
  have hr1 : ∀ x, r 1 x = x := fun x => Subtype.ext (by
    change ρ 1 x.val = x.val
    rw [map_one]; rfl)
  have hrm : ∀ a b x, r (a * b) x = r a (r b x) := fun a b x => Subtype.ext (by
    change ρ (a * b) x.val = ρ a (ρ b x.val)
    rw [map_mul]; rfl)
  have hsU : s ∈ U := Submodule.subset_span ⟨1, by change ρ 1 s = s; rw [map_one]; rfl⟩
  let s' : U := ⟨s, hsU⟩
  have hgen : ∀ N : Submodule ℂ U, (∀ a, ∀ x ∈ N, r a x ∈ N) → s' ∈ N → N = ⊤ := by
    intro N hN hsN
    rw [Submodule.eq_top_iff']
    have h1 : U ≤ N.map U.subtype := by
      apply Submodule.span_le.2
      rintro _ ⟨a, rfl⟩
      exact ⟨r a s', hN a _ hsN, rfl⟩
    intro x
    obtain ⟨y, hy, hyx⟩ := h1 x.2
    have : y = x := Subtype.ext hyx
    rw [← this]; exact hy
  obtain ⟨N, -, hNmax⟩ := zorn_le_nonempty₀
    {N : Submodule ℂ U | (∀ a, ∀ x ∈ N, r a x ∈ N) ∧ s' ∉ N} (by
      intro C hC hchain y hy
      have hmem : ∀ z, z ∈ sSup C ↔ ∃ y ∈ C, z ∈ y := fun z =>
        Submodule.mem_sSup_of_directed ⟨y, hy⟩ hchain.directedOn
      refine ⟨sSup C, ⟨fun a x hx => ?_, fun h => ?_⟩, fun z hz => le_sSup hz⟩
      · obtain ⟨z, hz, hxz⟩ := (hmem x).1 hx
        exact (hmem _).2 ⟨z, hz, (hC hz).1 a x hxz⟩
      · obtain ⟨z, hz, hxz⟩ := (hmem _).1 h
        exact (hC hz).2 hxz) ⊥ ⟨fun a x hx => by
          rw [(Submodule.mem_bot ℂ).1 hx, map_zero]; exact Submodule.zero_mem _,
        fun h => hs (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h))⟩
  obtain ⟨hNst, hNs⟩ := hNmax.prop
  let π : Representation ℂ G (U ⧸ N) :=
    { toFun := fun a => N.mapQ N (r a) fun x hx => hNst a x hx
      map_one' := by
        apply LinearMap.ext
        intro x
        obtain ⟨x, rfl⟩ := N.mkQ_surjective x
        change N.mkQ (r 1 x) = N.mkQ x
        rw [hr1]
      map_mul' := fun a b => by
        apply LinearMap.ext
        intro x
        obtain ⟨x, rfl⟩ := N.mkQ_surjective x
        change N.mkQ (r (a * b) x) = N.mkQ (r a (r b x))
        rw [hrm] }
  have hπ : ∀ a x, π a (N.mkQ x) = N.mkQ (r a x) := fun _ _ => rfl
  refine ⟨U ⧸ N, inferInstance, inferInstance, π, N.mkQ, N.mkQ_surjective, ?_, ?_, ?_⟩
  · intro a x y h
    rw [hπ]
    exact congrArg N.mkQ (Subtype.ext h)
  · intro x hx h
    have h1 : x = s' := Subtype.ext hx
    rw [h1] at h
    exact hNs ((Submodule.Quotient.mk_eq_zero N).1 h)
  · intro x hx
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    let S : Submodule ℂ (U ⧸ N) := Submodule.span ℂ (Set.range (fun a => π a (N.mkQ x)))
    have hS : ∀ a, ∀ y ∈ S, π a y ∈ S := fun a y hy => si_stab π _ y hy a
    have hxS : N.mkQ x ∈ S := Submodule.subset_span ⟨1, by
      change π 1 (N.mkQ x) = _
      rw [map_one]; rfl⟩
    have hle : N ≤ S.comap N.mkQ := fun y hy => by
      change N.mkQ y ∈ S
      have h0 : N.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero N).2 hy
      rw [h0]; exact S.zero_mem
    have hst' : ∀ a, ∀ y ∈ S.comap N.mkQ, r a y ∈ S.comap N.mkQ := fun a y hy => by
      change N.mkQ (r a y) ∈ S
      rw [← hπ]; exact hS a _ hy
    have hsS : s' ∈ S.comap N.mkQ := by
      by_contra hc
      have h1 := hNmax.le_of_ge (y := S.comap N.mkQ) ⟨hst', hc⟩ hle
      exact hx ((Submodule.Quotient.mk_eq_zero N).2 (h1 hxS))
    have htop := hgen _ hst' hsS
    change S = ⊤
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    have : y ∈ S.comap N.mkQ := by rw [htop]; trivial
    exact this

theorem Conjectures.LanglandsBridges.BridgeV1ChamberAnnihilatorToAutomorphicQuotient : (by
  classical
  exact
    ∀ (G I X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (Γ J : Subgroup G) (cl : G → X)
      (σ : Representation ℂ G (G → ℂ)) (B : Submodule ℂ (G → ℂ))
      (n : I → ℕ) (g : ∀ i, Fin (n i) → G) (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
      let fixed := fun f : G → ℂ => (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f
      let cyc := fun f : G → ℂ => Submodule.span ℂ (Set.range (fun a => σ a f))
      let op := fun (i : I) (f : G → ℂ) => ∑ l, w i l • σ (g i l) f
      IsOpen (J : Set G) → IsCompact (J : Set G) → Function.Surjective cl →
      (∀ a b, Iff (cl a = cl b) (∃ γ : ↥Γ, ∃ j : ↥J, b = γ.val*a*j.val)) →
      (∀ a f x, σ a f x = f (x*a)) →
      (∀ f, fixed f → (∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧ f ∈ D ∧
        ∀ i, ∀ h ∈ D, op i h ∈ D) → f ∈ B) →
      (∀ f ∈ B, (∀ a, σ a f ∈ B) ∧ IsLocallyConstant (fun a => σ a f)) →
      (∀ f ∈ B, fixed f → (∀ i, op i f = c i • f) →
        ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
          ∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
            ∀ h, Iff (h ∈ D) (h ∈ cyc f ∧ ∀ k ∈ K, σ k h = h)) →
      ∀ [Module (MvPolynomial I ℂ) (X →₀ ℂ)] [IsScalarTower ℂ (MvPolynomial I ℂ) (X →₀ ℂ)]
        [Module.Finite (MvPolynomial I ℂ) (X →₀ ℂ)],
      let δ := fun a => Finsupp.single (cl a) (1 : ℂ)
      (∀ i a, (MvPolynomial.X i : MvPolynomial I ℂ) • δ a =
        ∑ l, w i l • δ (a * g i l)) →
      ∀ (N d : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type) [CommRing O] [IsDomain O] [Algebra ℂ O]
        (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
        (pt : O →ₐ[ℂ] ℂ) (H : I → Matrix (Fin d) (Fin d) O)
        (F : Ω → (Fin d → ℂ) →ₗ[ℂ] (G → ℂ)),
      IsOpen Ω → Ω.Nonempty → (∀ (x : Ω) (j : Fin N), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin N → ℤ) (a : ℂ),
        ev x (e (AddMonoidAlgebra.single v a)) = a * ∏ j, x.val j ^ v j) →
      (∀ x, Function.Injective (F x) ∧ ∀ u, fixed (F x u)) →
      (∀ x i u, op i (F x u) = F x (((H i).map (ev x)).mulVec u)) →
      (∃ u : Fin d → ℂ, u ≠ 0 ∧ ∀ i, ((H i).map pt).mulVec u = c i • u) →
      (∀ p : MvPolynomial I ℂ, (∀ z : X →₀ ℂ, p • z = 0) → MvPolynomial.aeval c p = 0) ∧
      ∃ f : G → ℂ, f ≠ 0 ∧ fixed f ∧ f ∈ B ∧ (∀ i, op i f = c i • f) ∧
      let U := cyc f
      U ≤ B ∧
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ G W) (q : U →ₗ[ℂ] W) (v : W),
        Function.Surjective q ∧
        (∀ a (x y : U), y.val = σ a x.val → q y = π a (q x)) ∧
        (∃ x : U, x.val = f ∧ q x = v) ∧ v ≠ 0 ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        (∀ j ∈ J, π j v = v) ∧
        (∀ i, ∑ l, w i l • π (g i l) v = c i • v) ∧
        (∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
          ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ k ∈ K, π k x = x))) := by
  classical
  intro G I X _ _ _ _ Γ J cl σ B n g w c fixed cyc op hJo hJc hcl hclJ hσ hcrit hB hadm _ _ _ δ hδ
    N d Ω O _ _ _ e ev pt H F hΩo hΩn hΩz hev hF hop hu
  have hfcl : ∀ f, fixed f → ∀ a b, cl a = cl b → f a = f b := by
    intro f hf a b h
    obtain ⟨γ, j, rfl⟩ := (hclJ a b).1 h
    have h1 := congrFun (hf.2 j.val j.2) (γ.val * a)
    rw [hσ] at h1
    rw [h1, hf.1 γ.val γ.2]
  let L : (G → ℂ) → (X →₀ ℂ) →ₗ[ℂ] ℂ := fun f =>
    Finsupp.linearCombination ℂ fun x => f (Function.surjInv hcl x)
  have hL : ∀ f, fixed f → ∀ a, L f (δ a) = f a := by
    intro f hf a
    change Finsupp.linearCombination ℂ _ (Finsupp.single (cl a) (1 : ℂ)) = _
    rw [Finsupp.linearCombination_single, one_smul]
    exact hfcl f hf _ _ (Function.surjInv_eq hcl _)
  have hext : ∀ l l' : (X →₀ ℂ) →ₗ[ℂ] ℂ, (∀ a, l (δ a) = l' (δ a)) → l = l' := by
    intro l l' h
    refine Finsupp.lhom_ext fun x r => ?_
    obtain ⟨a, rfl⟩ := hcl x
    have h1 : Finsupp.single (cl a) r = r • δ a := by
      change _ = r • Finsupp.single (cl a) (1 : ℂ)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, h a]
  have hopa : ∀ i f a, op i f a = ∑ l, w i l * f (a * g i l) := by
    intro i f a
    change (∑ l, w i l • σ (g i l) f) a = _
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [Pi.smul_apply, hσ, smul_eq_mul]
  have hXlin : ∀ (i : I) (r : ℂ) (z : X →₀ ℂ), (MvPolynomial.X i : MvPolynomial I ℂ) • (r • z) =
      r • ((MvPolynomial.X i : MvPolynomial I ℂ) • z) := fun i r z => smul_comm _ _ _
  have hann : ∀ p : MvPolynomial I ℂ, (∀ z : X →₀ ℂ, p • z = 0) → MvPolynomial.aeval c p = 0 := by
    intro p hp
    obtain ⟨P, hP1, hP2⟩ := ca_mat ev pt H c (fun x u => L (F x u))
      (fun x u v => hext _ _ fun a => by
        change L _ _ = L _ _ + L _ _
        rw [hL _ ((hF x).2 _), hL _ ((hF x).2 _), hL _ ((hF x).2 _), map_add]; rfl)
      (fun x r u => hext _ _ fun a => by
        change L _ _ = r • L _ _
        rw [hL _ ((hF x).2 _), hL _ ((hF x).2 _), map_smul]; rfl)
      (fun x i u z => by
        let Xl : (X →₀ ℂ) →ₗ[ℂ] (X →₀ ℂ) :=
          { toFun := fun z => (MvPolynomial.X i : MvPolynomial I ℂ) • z
            map_add' := fun z z' => smul_add _ z z'
            map_smul' := fun r z => hXlin i r z }
        have h1 : (L (F x u)).comp Xl = L (F x (((H i).map (ev x)).mulVec u)) := by
          refine hext _ _ fun a => ?_
          change L (F x u) ((MvPolynomial.X i : MvPolynomial I ℂ) • δ a) = _
          rw [hδ, map_sum, hL _ ((hF x).2 _), ← hop, hopa]
          exact Finset.sum_congr rfl fun l _ => by rw [map_smul, hL _ ((hF x).2 _), smul_eq_mul]
        exact LinearMap.congr_fun h1 z) p
    have hP0 : P = 0 := by
      refine Matrix.ext fun a b => bq_dense e ev hΩo hΩn hΩz hev _ fun x => ?_
      have h1 : ∀ u, (P.map (ev x)).mulVec u = 0 := by
        intro u
        apply (hF x).1
        rw [map_zero]
        funext y
        have h2 := hP1 x u (δ y)
        rw [hp, map_zero] at h2
        have h3 := hL _ ((hF x).2 ((P.map (ev x)).mulVec u)) y
        exact h3.symm.trans h2.symm
      have h2 := congrFun (h1 (Pi.single b 1)) a
      rw [Matrix.mulVec_single_one] at h2
      exact h2
    obtain ⟨u, hu0, hu1⟩ := hu
    have h1 := hP2 u hu1
    have h2 : (P.map pt).mulVec u = 0 := by
      have h3 : P.map pt = 0 := by
        rw [hP0]
        exact Matrix.ext fun a b => map_zero pt
      rw [h3, Matrix.zero_mulVec]
    rw [h2] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_right hu0
  refine ⟨hann, ?_⟩
  obtain ⟨l, hl0, hl⟩ := ca_nak c hann
  let f : G → ℂ := fun a => l (δ a)
  have hδcl : ∀ a b, cl a = cl b → δ a = δ b := fun a b h =>
    congrArg (fun x => Finsupp.single x (1 : ℂ)) h
  have hfix : fixed f := by
    refine ⟨fun γ hγ a => ?_, fun j hj => funext fun a => ?_⟩
    · refine congrArg l (hδcl _ _ (Eq.symm ((hclJ _ _).2 ⟨⟨γ, hγ⟩, 1, ?_⟩)))
      change γ * a = γ * a * 1
      rw [mul_one]
    · rw [hσ]
      refine congrArg l (hδcl _ _ (Eq.symm ((hclJ _ _).2 ⟨1, ⟨j, hj⟩, ?_⟩)))
      change a * j = 1 * a * j
      rw [one_mul]
  have hf0 : f ≠ 0 := by
    intro h
    exact hl0 (hext l 0 fun a => congrFun h a)
  have hfop : ∀ i, op i f = c i • f := by
    intro i
    funext a
    rw [hopa]
    have h1 := hl i (δ a)
    rw [hδ, map_sum] at h1
    refine Eq.trans (Finset.sum_congr rfl fun l' _ => ?_) h1
    rw [map_smul]; rfl
  have hfB : f ∈ B := by
    refine hcrit f hfix ⟨Submodule.span ℂ {f}, inferInstance, Submodule.mem_span_singleton_self f, ?_⟩
    intro i h hh
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hh
    have h1 : op i (r • f) = r • op i f := by
      change ∑ l, w i l • σ (g i l) (r • f) = r • ∑ l, w i l • σ (g i l) f
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_comm]
    rw [h1, hfop]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f))
  refine ⟨f, hf0, hfix, hfB, hfop, ?_⟩
  intro U
  have hUB : U ≤ B := by
    apply Submodule.span_le.2
    rintro _ ⟨a, rfl⟩
    exact (hB f hfB).1 a
  have hUst : ∀ a, ∀ x ∈ U, σ a x ∈ U := fun a x hx => si_stab σ f x hx a
  have hfU : f ∈ U := Submodule.subset_span ⟨1, by change σ 1 f = f; rw [map_one]; rfl⟩
  obtain ⟨W, iW, mW, π, q, hq, hqe, hqs, hsimple⟩ := ca_quot σ f hf0
  refine ⟨hUB, W, iW, mW, π, q, q ⟨f, hfU⟩, hq, hqe, ⟨⟨f, hfU⟩, rfl, rfl⟩, hqs _ rfl, ?_, hsimple,
    ?_, ?_, ?_⟩
  · intro x
    obtain ⟨x, rfl⟩ := hq x
    have h1 : IsLocallyConstant fun a => (⟨σ a x.val, hUst a _ x.2⟩ : U) :=
      IsLocallyConstant.desc _ Subtype.val (hB _ (hUB x.2)).2 Subtype.val_injective
    have h2 : (fun a => π a (q x)) = q ∘ fun a => (⟨σ a x.val, hUst a _ x.2⟩ : U) :=
      funext fun a => (hqe a x _ rfl).symm
    rw [h2]
    exact h1.comp q
  · intro j hj
    exact (hqe j ⟨f, hfU⟩ ⟨f, hfU⟩ (hfix.2 j hj).symm).symm
  · intro i
    have h1 : ∀ l, π (g i l) (q ⟨f, hfU⟩) = q ⟨σ (g i l) f, hUst _ _ hfU⟩ := fun l =>
      (hqe _ _ _ rfl).symm
    have h2 : ∑ l, w i l • (⟨σ (g i l) f, hUst _ _ hfU⟩ : U) = c i • (⟨f, hfU⟩ : U) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact hfop i
    rw [← map_smul, ← h2, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [h1, map_smul]
  · intro K hKo hKc
    obtain ⟨D0, hD0, hD0m⟩ := hadm f hfB hfix hfop K hKo hKc
    let D : Submodule ℂ W := ⟨⟨⟨{y | ∀ k ∈ K, π k y = y},
      fun {x y} hx hy k hk => by rw [map_add, hx k hk, hy k hk]⟩, fun k _ => map_zero _⟩,
      fun c x hx k hk => by rw [map_smul, hx k hk]⟩
    refine ⟨D, ?_, fun x => Iff.rfl⟩
    have hDU : D0 ≤ U := fun h hh => ((hD0m h).1 hh).1
    let p : D0 →ₗ[ℂ] W := q.comp (Submodule.inclusion hDU)
    have hle : D ≤ LinearMap.range p := by
      intro y hy
      obtain ⟨x, rfl⟩ := hq y
      obtain ⟨S, hS, hS1, hS2⟩ := si_orbit σ K hKc x.val (hB _ (hUB x.2)).2
      have hSU : ∀ z ∈ S, ∃ z' : U, z'.val = z ∧ q z' = q x := by
        intro z hz
        obtain ⟨k, hk, rfl⟩ := hS1 z hz
        exact ⟨⟨σ k x.val, hUst k _ x.2⟩, rfl, (hqe k x _ rfl).trans (hy k hk)⟩
      choose! z' hz' hqz' using hSU
      have hc : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hS.card_pos.ne'
      have h3 : (∑ z ∈ S, z' z).val ∈ D0 := by
        refine (hD0m _).2 ⟨(∑ z ∈ S, z' z).2, ?_⟩
        rw [Submodule.coe_sum, Finset.sum_congr rfl hz']
        exact hS2
      refine ⟨(S.card : ℂ)⁻¹ • ⟨(∑ z ∈ S, z' z).val, h3⟩, ?_⟩
      rw [map_smul]
      change (S.card : ℂ)⁻¹ • q (∑ z ∈ S, z' z) = q x
      rw [map_sum, Finset.sum_congr rfl hqz', Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact Submodule.finiteDimensional_of_le hle
