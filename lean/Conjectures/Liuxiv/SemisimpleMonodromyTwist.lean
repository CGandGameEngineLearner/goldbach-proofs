import Mathlib.Algebra.Group.Conj
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The connected center and the degree twist

Jihao Liu, liuxiv:2612.0205v2, Lemma 2.2(1)–(2) (p. 11) and Proposition
2.6, Steps 2–3 (pp. 16–17). Divisibility replaces connectedness only in
the argument about homomorphisms into finite groups. The existence of
the required root in the fixed central torus is separate.
-/

open SemidirectProduct

namespace Liuxiv.SemisimpleMonodromyTwist

/-- Every positive integral power map on T is surjective. -/
def IsDivisible {G : Type*} [Group G] (T : Subgroup G) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ t ∈ T, ∃ u ∈ T, u ^ n = t

theorem eq_bot_of_isDivisible_of_finite {G : Type*} [Group G] {T : Subgroup G}
    (hdiv : IsDivisible T) (hfin : Finite T) : T = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall T).mpr
  intro t ht
  obtain ⟨u, hu, rfl⟩ := hdiv (Nat.card T) Nat.card_pos t ht
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨u, hu⟩ : T)))

theorem isDivisible_map {G H : Type*} [Group G] [Group H] (f : G →* H)
    {T : Subgroup G} (hdiv : IsDivisible T) : IsDivisible (T.map f) := by
  rintro n hn _ ⟨t, ht, rfl⟩
  obtain ⟨u, hu, rfl⟩ := hdiv n hn t ht
  exact ⟨f u, ⟨u, hu, rfl⟩, (map_pow f u n).symm⟩

/-- For fixed m one can take a root of t first. Its commutator with m
lies in the finite intersection and its cardinal-th power is trivial. -/
theorem divisible_central_of_finite_commutator_inter {G : Type*} [Group G]
    (Ma Mg T : Subgroup G) (hT_le : T ≤ Ma)
    (hcomm_quot : ∀ x ∈ Ma, ∀ y ∈ Ma, x * y * x⁻¹ * y⁻¹ ∈ Mg)
    (hT_norm : ∀ m ∈ Ma, ∀ t ∈ T, m * t * m⁻¹ ∈ T)
    (hT_abel : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ * t₂ = t₂ * t₁)
    (hT_div : IsDivisible T) (hinter_fin : Finite (T ⊓ Mg : Subgroup G)) :
    ∀ m ∈ Ma, ∀ t ∈ T, m * t = t * m := by
  intro m hm t ht
  let F := T ⊓ Mg
  obtain ⟨u, hu, rfl⟩ := hT_div (Nat.card F) Nat.card_pos t ht
  have hc := hT_norm m hm u hu
  have hmem : m * u * m⁻¹ * u⁻¹ ∈ F :=
    ⟨T.mul_mem hc (T.inv_mem hu), hcomm_quot m hm u (hT_le hu)⟩
  have hpow : (m * u * m⁻¹ * u⁻¹) ^ Nat.card F = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, hmem⟩ : F)))
  have h : Commute (m * u * m⁻¹) u⁻¹ := hT_abel _ hc _ (T.inv_mem hu)
  rw [h.mul_pow, conj_pow, inv_pow, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hpow
  exact hpow

theorem eq_bot_of_finite_abelianization_image {G Q : Type*} [Group G] [Group Q]
    (π : G →* Q) (Z T : Subgroup G) (hTZ : T ≤ Z) (hdiv : IsDivisible T)
    (himg_fin : Finite (T.map π)) (hker_fin : Finite (Z ⊓ π.ker : Subgroup G)) :
    T = ⊥ := by
  have hk : T ≤ π.ker := (Subgroup.map_eq_bot_iff T).mp
    (eq_bot_of_isDivisible_of_finite (isDivisible_map π hdiv) himg_fin)
  exact eq_bot_of_isDivisible_of_finite hdiv
    (Finite.of_injective _ (Subgroup.inclusion_injective (le_inf hTZ hk)))

theorem le_ker_of_finite_quotient_image {G Q : Type*} [Group G] [Group Q]
    (π : G →* Q) (Z T : Subgroup G) (hTZ : T ≤ Z) (hdiv : IsDivisible T)
    (hZ_fin : Finite (Z.map π)) : T ≤ π.ker := by
  have h : T.map π ≤ Z.map π := Subgroup.map_mono hTZ
  exact (Subgroup.map_eq_bot_iff T).mp (eq_bot_of_isDivisible_of_finite (isDivisible_map π hdiv)
    (Finite.of_injective _ (Subgroup.inclusion_injective h)))

theorem perfect_le_of_abelian_quotient {G : Type*} [Group G] (Ma Mg H : Subgroup G)
    (hH_le : H ≤ Ma)
    (hcomm_quot : ∀ x ∈ Ma, ∀ y ∈ Ma, x * y * x⁻¹ * y⁻¹ ∈ Mg)
    (hperf : H ≤ Subgroup.closure {z : G | ∃ x ∈ H, ∃ y ∈ H, z = x * y * x⁻¹ * y⁻¹}) :
    H ≤ Mg := by
  refine hperf.trans ((Subgroup.closure_le _).mpr ?_)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact hcomm_quot x (hH_le hx) y (hH_le hy)

/-- Kill the two finite coordinates together. Even the one-sided
normalization assumption suffices, by finiteness of Θ. -/
theorem exists_pow_centralizes_geom {Mab Δ : Type*} [CommGroup Mab] [Group Δ]
    {φAb : Δ →* MulAut Mab} [Finite Δ] (Θ : Subgroup (Mab ⋊[φAb] Δ)) [Finite Θ]
    (y : Mab ⋊[φAb] Δ) (hnorm : ∀ θ ∈ Θ, y * θ * y⁻¹ ∈ Θ) :
    ∃ (m : ℕ) (z : Mab), 0 < m ∧ y ^ m = SemidirectProduct.inl z ∧
      ∀ θ ∈ Θ, Commute (y ^ m) θ := by
  let f : Θ → Θ := fun t => ⟨y * t.val * y⁻¹, hnorm _ t.property⟩
  have hi : Function.Injective f := by
    intro a b h
    have he : y * a.val * y⁻¹ = y * b.val * y⁻¹ := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel (mul_right_cancel he))
  let e : Equiv.Perm Θ := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
  obtain ⟨m, hm, hp⟩ := (isOfFinOrder_of_finite (y.right, e)).exists_pow_eq_one
  have hδ : y.right ^ m = 1 := congrArg Prod.fst hp
  have he : e ^ m = 1 := congrArg Prod.snd hp
  have hr : (y ^ m).right = 1 := (map_pow rightHom y m).trans hδ
  refine ⟨m, (y ^ m).left, hm, ?_, ?_⟩
  · exact SemidirectProduct.ext rfl hr
  intro θ hθ
  let t : Θ := ⟨θ, hθ⟩
  have h (n : ℕ) : y ^ n * θ = ((e ^ n) t).val * y ^ n := by
    induction n with
    | zero => simp [t]
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, mul_assoc, ih]
      change y * (((e ^ n) t).val * y ^ n) =
        y * ((e ^ n) t).val * y⁻¹ * (y * y ^ n)
      simp [mul_assoc]
  change y ^ m * θ = θ * y ^ m
  simpa only [he, Equiv.Perm.one_apply, t] using h m

/-- The integral degree-one lift supplies a splitting for this calculation.
No commutativity of W and no finiteness of the action group are used. -/
private theorem degree_decomposition {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (w₁ : W) (hw₁ : (deg w₁).toAdd = 1) (w : W) :
    ∃ g ∈ deg.ker, ∃ n : ℤ, w = g * w₁ ^ n := by
  let n := (deg w).toAdd
  have h : deg (w₁ ^ n) = deg w := by
    apply Multiplicative.toAdd.injective
    rw [map_zpow, toAdd_zpow, hw₁, smul_eq_mul, mul_one]
  exact ⟨w * (w₁ ^ n)⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel],
    n, (inv_mul_cancel_right w _).symm⟩

theorem pow_coord_fixed_by_delta {W Mab Δ : Type*} [Group W] [CommGroup Mab] [Group Δ]
    {φAb : Δ →* MulAut Mab} (deg : W →* Multiplicative ℤ) (w₁ : W)
    (hw₁ : Multiplicative.toAdd (deg w₁) = 1) (ρbar : W →* (Mab ⋊[φAb] Δ))
    (hsurjΔ : ∀ δ : Δ, ∃ w : W, (ρbar w).right = δ)
    (m : ℕ) (z : Mab) (hym : ρbar w₁ ^ m = SemidirectProduct.inl z)
    (hcomm_geom : ∀ g ∈ deg.ker, Commute (ρbar w₁ ^ m) (ρbar g)) :
    ∀ δ : Δ, φAb δ z = z := by
  intro δ
  obtain ⟨w, rfl⟩ := hsurjΔ δ
  have h : Commute (inl z) (ρbar w) := by
    obtain ⟨g, hg, n, h⟩ := degree_decomposition deg w₁ hw₁ w
    rw [← hym, h, map_mul, map_zpow]
    exact (hcomm_geom g hg).mul_right (((Commute.refl _).pow_left m).zpow_right n)
  have he := congrArg SemidirectProduct.left h.symm.eq
  rw [mul_left, left_inl, mul_left, right_inl, left_inl, map_one, MulAut.one_apply,
    mul_comm z] at he
  exact mul_left_cancel he

private theorem inl_commute_of_fixed {M Δ : Type*} [Group M] [Group Δ]
    {φM : Δ →* MulAut M} (b : M) (hb_center : ∀ m : M, Commute b m)
    (hb_fixed : ∀ δ : Δ, φM δ b = b) (y : M ⋊[φM] Δ) : Commute (inl b) y := by
  apply SemidirectProduct.ext
  · simpa [hb_fixed] using (hb_center y.left).eq
  · simp

theorem twisted_pow_eq_one_of_root {Mab Δ : Type*} [CommGroup Mab] [Group Δ]
    {φAb : Δ →* MulAut Mab} (y : Mab ⋊[φAb] Δ) (m : ℕ) (z bbar : Mab)
    (hbbar_fixed : ∀ δ : Δ, φAb δ bbar = bbar)
    (hym : y ^ m = SemidirectProduct.inl z) (hroot : bbar ^ m = z) :
    (SemidirectProduct.inl bbar⁻¹ * y) ^ m = 1 := by
  have h := inl_commute_of_fixed bbar (fun _ => Commute.all _ _) hbbar_fixed y
  rw [map_inv, h.inv_left.mul_pow, inv_pow, ← map_pow, hroot, hym, inv_mul_cancel]

/-- The fixed central element is raised to the negative integral degree. -/
def centralDegreeTwist {W M Δ : Type*} [Group W] [Group M] [Group Δ]
    {φM : Δ →* MulAut M} (deg : W →* Multiplicative ℤ)
    (ρ : W →* (M ⋊[φM] Δ)) (b : M)
    (hb_center : ∀ m : M, Commute b m) (hb_fixed : ∀ δ : Δ, φM δ b = b) :
    W →* (M ⋊[φM] Δ) where
  toFun w := inl (b ^ (-(deg w).toAdd)) * ρ w
  map_one' := by simp
  map_mul' u v := by
    have hc := (inl_commute_of_fixed b hb_center hb_fixed (ρ u)).zpow_left (-(deg v).toAdd)
    rw [map_mul, toAdd_mul, neg_add, zpow_add, map_mul, map_mul, map_zpow,
      map_zpow, mul_assoc, ← mul_assoc _ (ρ u), hc.eq]
    simp only [mul_assoc]

theorem centralDegreeTwist_apply {W M Δ : Type*} [Group W] [Group M] [Group Δ]
    {φM : Δ →* MulAut M} (deg : W →* Multiplicative ℤ)
    (ρ : W →* (M ⋊[φM] Δ)) (b : M)
    (hb_center : ∀ m : M, Commute b m) (hb_fixed : ∀ δ : Δ, φM δ b = b) (w : W) :
    centralDegreeTwist deg ρ b hb_center hb_fixed w =
      SemidirectProduct.inl (b ^ (-(Multiplicative.toAdd (deg w)))) * ρ w := rfl

theorem centralDegreeTwist_right {W M Δ : Type*} [Group W] [Group M] [Group Δ]
    {φM : Δ →* MulAut M} (deg : W →* Multiplicative ℤ)
    (ρ : W →* (M ⋊[φM] Δ)) (b : M)
    (hb_center : ∀ m : M, Commute b m) (hb_fixed : ∀ δ : Δ, φM δ b = b) (w : W) :
    (centralDegreeTwist deg ρ b hb_center hb_fixed w).right = (ρ w).right := by
  rw [centralDegreeTwist_apply, mul_right, right_inl, one_mul]

theorem centralDegreeTwist_centralizer_eq {W M Δ : Type*} [Group W] [Group M] [Group Δ]
    {φM : Δ →* MulAut M} (deg : W →* Multiplicative ℤ)
    (ρ : W →* (M ⋊[φM] Δ)) (b : M)
    (hb_center : ∀ m : M, Commute b m) (hb_fixed : ∀ δ : Δ, φM δ b = b) (m : M) :
    (∀ w : W, SemidirectProduct.inl m * centralDegreeTwist deg ρ b hb_center hb_fixed w =
      centralDegreeTwist deg ρ b hb_center hb_fixed w * SemidirectProduct.inl m) ↔
    (∀ w : W, SemidirectProduct.inl m * ρ w = ρ w * SemidirectProduct.inl m) := by
  apply forall_congr'
  intro w
  have hc := (inl_commute_of_fixed b hb_center hb_fixed (inl m)).zpow_left (-(deg w).toAdd)
  rw [centralDegreeTwist_apply, map_zpow, ← mul_assoc, hc.symm.eq, mul_assoc, mul_assoc,
    mul_right_inj]

theorem twisted_ab_image_finite {W Mab Δ : Type*} [Group W] [CommGroup Mab] [Group Δ]
    {φAb : Δ →* MulAut Mab} (deg : W →* Multiplicative ℤ)
    (w₁ : W) (hw₁ : Multiplicative.toAdd (deg w₁) = 1) (ρbar : W →* (Mab ⋊[φAb] Δ))
    (hgeom_fin : Finite (deg.ker.map ρbar))
    (bbar : Mab) (hbbar_fixed : ∀ δ : Δ, φAb δ bbar = bbar)
    (m : ℕ) (hm : 0 < m) (hpow : (SemidirectProduct.inl bbar⁻¹ * ρbar w₁) ^ m = 1) :
    Finite (centralDegreeTwist deg ρbar bbar (fun _ => Commute.all _ _) hbbar_fixed).range := by
  let σ := centralDegreeTwist deg ρbar bbar (fun _ => Commute.all _ _) hbbar_fixed
  have hs : σ w₁ ^ m = 1 := by
    simpa only [σ, centralDegreeTwist_apply, hw₁, zpow_neg_one] using hpow
  have : Finite (Subgroup.zpowers (σ w₁)) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hs⟩).finite_zpowers
  let f : (deg.ker.map ρbar) × (Subgroup.zpowers (σ w₁)) → (Mab ⋊[φAb] Δ) :=
    fun p => p.1.val * p.2.val
  suffices h : (σ.range : Set (Mab ⋊[φAb] Δ)) ⊆ Set.range f from
    ((Set.finite_range f).subset h).to_subtype
  rintro _ ⟨w, rfl⟩
  obtain ⟨g, hg, n, rfl⟩ := degree_decomposition deg w₁ hw₁ w
  have hσ : σ g = ρbar g := by
    simp [σ, centralDegreeTwist_apply, MonoidHom.mem_ker.mp hg]
  exact ⟨(⟨ρbar g, g, hg, rfl⟩, ⟨σ w₁ ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩),
    by simp only [map_mul, map_zpow, hσ, f]⟩

end Liuxiv.SemisimpleMonodromyTwist
