import Mathlib

private theorem g109adm {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ G V) (π : Representation ℂ G W) (q : V →ₗ[ℂ] W)
    (hq : Function.Surjective q) (he : ∀ a x, q (τ a x) = π a (q x))
    (hs : ∀ x : V, IsLocallyConstant (fun a => τ a x)) (L : Subgroup G)
    (hc : IsCompact (L : Set G)) (D : Submodule ℂ V) (hd : FiniteDimensional ℂ D)
    (hf : ∀ x, Iff (x ∈ D) (∀ a ∈ L, τ a x = x)) :
    ∀ x, Iff (x ∈ D.map q) (∀ a ∈ L, π a x = x) := by
  classical
  intro x
  constructor
  · rintro ⟨y, hy, rfl⟩ a ha
    rw [← he, (hf y).mp hy a ha]
  · intro hx
    obtain ⟨y, rfl⟩ := hq x
    letI : CompactSpace L := isCompact_iff_compactSpace.mp hc
    let f : L → V := fun a => τ a.val y
    have hl : IsLocallyConstant f :=
      (hs y).comp_continuous (continuous_subtype_val : Continuous (fun a : L => a.val))
    let S := hl.range_finite.toFinset
    have hm (v : V) : v ∈ S ↔ ∃ a : L, τ a.val y = v :=
      Set.Finite.mem_toFinset _
    have hp : S.Nonempty := ⟨τ (1 : L).val y, (hm _).mpr ⟨1, rfl⟩⟩
    have hn : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hp).ne'
    have hact (a : G) (ha : a ∈ L) (v : V) (hv : v ∈ S) : τ a v ∈ S := by
      obtain ⟨b, rfl⟩ := (hm v).mp hv
      apply (hm _).mpr
      refine ⟨⟨a * b.val, L.mul_mem ha b.property⟩, ?_⟩
      change τ (a * b.val) y = τ a (τ b.val y)
      rw [map_mul, Module.End.mul_apply]
    refine ⟨(S.card : ℂ)⁻¹ • ∑ v ∈ S, v, (hf _).mpr ?_, ?_⟩
    · intro a ha
      rw [map_smul, map_sum]
      apply congrArg (fun z : V => (S.card : ℂ)⁻¹ • z)
      refine Finset.sum_nbij' (τ a) (τ a⁻¹) (hact a ha) (hact a⁻¹ (L.inv_mem ha))
        ?_ ?_ (fun _ _ => rfl)
      · intro v _
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl
      · intro v _
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
    · have heq (v : V) (hv : v ∈ S) : q v = q y := by
        obtain ⟨a, rfl⟩ := (hm v).mp hv
        exact (he a.val y).trans (hx a.val a.property)
      rw [map_smul, map_sum, Finset.sum_congr rfl heq, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hn]

private theorem g109pass {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ G V) (C : Subrepresentation τ) (π : Representation ℂ G W)
    (p : C.toSubmodule →ₗ[ℂ] W) (hp : Function.Surjective p)
    (he : ∀ a y, p (C.toRepresentation a y) = π a (p y))
    (hs : ∀ x : V, IsLocallyConstant (fun a => τ a x))
    (ha : ∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
          ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ a ∈ L, τ a x = x)) :
    (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        ∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
          ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ a ∈ L, π a x = x) := by
  classical
  have hsC (y : C.toSubmodule) : IsLocallyConstant (fun a => C.toRepresentation a y) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    exact ((hs y.val).eventually_eq a).mono fun b hb => Subtype.ext hb
  constructor
  · intro x
    obtain ⟨y, rfl⟩ := hp x
    simp_rw [← he]
    exact (hsC y).comp p
  intro L ho hc
  obtain ⟨D, hd, hf⟩ := ha L ho hc
  let E := D.comap C.toSubmodule.subtype
  let f : E →ₗ[ℂ] D :=
    (C.toSubmodule.subtype.comp E.subtype).codRestrict D (fun z => z.property)
  have hfi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun d : D => d.val) h
  letI : FiniteDimensional ℂ D := hd
  letI hef : FiniteDimensional ℂ E := FiniteDimensional.of_injective f hfi
  refine ⟨E.map p, inferInstance, g109adm C.toRepresentation π p hp he hsC L hc E hef ?_⟩
  intro y
  change y.val ∈ D ↔ _
  rw [hf]
  exact ⟨fun h a ha => Subtype.ext (h a ha), fun h a ha => congrArg Subtype.val (h a ha)⟩

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.AutomorphicLevelSupportOccurrence : (by
  classical
  exact
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (Γ : Subgroup G) (A : Submodule ℂ (G → ℂ)),
      (∀ f ∈ A, ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) →
      (∀ f ∈ A, ∀ a : G, (fun g => f (g * a)) ∈ A) →
      (∀ f ∈ A, ∃ J : Subgroup G, IsOpen (J : Set G) ∧
        ∀ j ∈ J, ∀ g, f (g * j) = f g) →
      (∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
        ∃ C : Set G, IsCompact C ∧ ∀ f ∈ A, (∀ l ∈ L, ∀ g, f (g * l) = f g) →
          ∀ g, f g ≠ 0 → ∃ γ ∈ Γ, ∃ c ∈ C, g = γ * c) →
      ∃ ρ : Representation ℂ G A, (∀ a f g, (ρ a f).val g = f.val (g * a)) ∧
        ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W)
          (B : Submodule ℂ A) (q : B →ₗ[ℂ] W),
          (∀ a, ∀ x ∈ B, ρ a x ∈ B) → Function.Surjective q →
          (∀ a (x y : B), y.val = ρ a x.val → q y = π a (q x)) →
          (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
          ∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
            ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
              ∀ x, Iff (x ∈ D) (∀ a ∈ L, π a x = x)) := by
  classical
  intro G _ _ _ Γ A hleft hright hsmooth hsupp
  let T (a : G) : A →ₗ[ℂ] A :=
    { toFun := fun f => ⟨fun g => f.val (g * a), hright _ f.property a⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ρ : Representation ℂ G A :=
    { toFun := T
      map_one' := by
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        funext g
        change f.val (g * 1) = f.val g
        rw [mul_one]
      map_mul' := by
        intro a b
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        funext g
        change f.val (g * (a * b)) = f.val (g * a * b)
        rw [mul_assoc] }
  refine ⟨ρ, fun _ _ _ => rfl, ?_⟩
  intro W _ _ π B q hB hsurj heq
  let S : Subrepresentation ρ := ⟨B, fun a {_} hx => hB a _ hx⟩
  refine g109pass ρ S π q hsurj (fun a y => heq a y _ rfl) ?_ ?_
  · intro x
    obtain ⟨J, hopen, hJ⟩ := hsmooth _ x.property
    apply (IsLocallyConstant.iff_exists_open _).2
    intro a
    refine ⟨(fun b => a⁻¹ * b) ⁻¹' (J : Set G),
      hopen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
    · change a⁻¹ * a ∈ J
      rw [inv_mul_cancel]
      exact J.one_mem
    · intro b hb
      apply Subtype.ext
      funext g
      change x.val (g * b) = x.val (g * a)
      simpa only [mul_assoc, mul_inv_cancel_left] using hJ (a⁻¹ * b) hb (g * a)
  intro L hopen hcompact
  let F : Submodule ℂ A :=
    { carrier := {v | ∀ a ∈ L, ρ a v = v}
      zero_mem' := fun a _ => map_zero (ρ a), add_mem' := by
        intro v w hv hw a ha
        rw [map_add, hv a ha, hw a ha]
      smul_mem' := by
        intro c v hv a ha
        rw [map_smul, hv a ha] }
  refine ⟨F, ?_, fun _ => Iff.rfl⟩
  obtain ⟨C, hC, hsupport⟩ := hsupp L hopen hcompact
  let U (r : G) := (fun g => r⁻¹ * g) ⁻¹' (L : Set G)
  have hcover : C ⊆ ⋃ r, U r := by
    intro c _
    apply Set.mem_iUnion.mpr
    refine ⟨c, ?_⟩
    change c⁻¹ * c ∈ L
    rw [inv_mul_cancel]
    exact L.one_mem
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover U
    (fun r => hopen.preimage (continuous_const.mul continuous_id)) hcover
  let E : F →ₗ[ℂ] (↥s → ℂ) :=
    { toFun := fun v r => v.val.val r.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective E ?_
  intro u w huw
  apply sub_eq_zero.mp
  let v : F := u - w
  have hv : E v = 0 := by
    funext r
    change (E u) r - (E w) r = 0
    exact sub_eq_zero.mpr (congrFun huw r)
  change v = 0
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let f := v.val.val
  change f g = 0
  by_contra hne
  have hinv (l : G) (hl : l ∈ L) (z : G) : f (z * l) = f z :=
    congrArg (fun y : A => y.val z) (v.property l hl)
  obtain ⟨γ, hγ, c, hc, rfl⟩ := hsupport f v.val.property hinv g hne
  obtain ⟨r, hr, hrc⟩ := Set.mem_iUnion₂.mp (hs hc)
  have hr0 : f r = 0 := congrFun hv ⟨r, hr⟩
  have hc0 := hinv (r⁻¹ * c) hrc r
  rw [mul_inv_cancel_left] at hc0
  exact hne ((hleft f v.val.property γ hγ c).trans (hc0.trans hr0))

