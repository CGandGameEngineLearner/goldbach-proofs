import Mathlib

open Filter Topology
open scoped BigOperators

namespace HcNilCoadj

section FiniteAbelianChar

/-- Every element of the unit circle in `ℂ` has an `m`-th root on the unit circle for `m ≥ 1`. -/
lemma exists_unit_circle_root (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) (hm : 0 < m) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ m = z := by
  let θ : ℝ := Complex.arg z
  refine ⟨Complex.exp (Complex.I * ((θ / (m : ℝ) : ℝ) : ℂ)), ?_, ?_⟩
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  · rw [← Complex.exp_nat_mul]
    have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have harg : (m : ℂ) * (Complex.I * ((θ / (m : ℝ) : ℝ) : ℂ)) = (θ : ℂ) * Complex.I := by
      push_cast
      field_simp [hm_c]
    rw [harg]
    have hpol := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at hpol
    exact hpol

/-- Extend a unitary character from a subgroup `H` of a finite abelian group `G` to all of `G`. -/
lemma extend_unitary_char {G : Type*} [CommGroup G] [Fintype G]
    (H : Subgroup G) (φ : H →* ℂˣ) (hφ : ∀ x, ‖(φ x : ℂ)‖ = 1) :
    ∃ ψ : G →* ℂˣ, (∀ x : H, ψ x = φ x) ∧ (∀ g : G, ‖(ψ g : ℂ)‖ = 1) := by
  classical
  suffices h : ∀ n : ℕ, ∀ (H : Subgroup G) (φ : H →* ℂˣ),
      (∀ x, ‖(φ x : ℂ)‖ = 1) → Fintype.card G - Nat.card H ≤ n →
      ∃ ψ : G →* ℂˣ, (∀ x : H, ψ x = φ x) ∧ (∀ g : G, ‖(ψ g : ℂ)‖ = 1) by
    exact h (Fintype.card G) H φ hφ (Nat.sub_le _ _)
  intro n
  induction n with
  | zero =>
    intro H φ hφ hle
    have hcard_le : Nat.card H ≤ Fintype.card G := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_le _
    have hcard_eq : Nat.card H = Nat.card G := by
      rw [Nat.card_eq_fintype_card (α := G)]
      omega
    have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H hcard_eq
    let toH : G →* H :=
      { toFun := fun g => ⟨g, htop ▸ Subgroup.mem_top g⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine ⟨φ.comp toH, fun x => rfl, fun g => hφ _⟩
  | succ n ih =>
    intro H φ hφ hle
    by_cases htop : H = ⊤
    · let toH : G →* H :=
        { toFun := fun g => ⟨g, htop ▸ Subgroup.mem_top g⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      refine ⟨φ.comp toH, fun x => rfl, fun g => hφ _⟩
    · have hex : ∃ g : G, g ∉ H := by
        by_contra hall
        push Not at hall
        exact htop (eq_top_iff.mpr fun x _ => hall x)
      obtain ⟨g, hg⟩ := hex
      let qg : G ⧸ H := QuotientGroup.mk g
      let m : ℕ := orderOf qg
      have hm_pos : 0 < m := orderOf_pos qg
      have hgm : g ^ m ∈ H := by
        have h1 : qg ^ m = 1 := pow_orderOf_eq_one qg
        change QuotientGroup.mk (g ^ m) = (1 : G ⧸ H) at h1
        exact (QuotientGroup.eq_one_iff (g ^ m)).mp h1
      obtain ⟨w, hw_norm, hw_pow⟩ := exists_unit_circle_root (φ ⟨g ^ m, hgm⟩ : ℂ) (hφ _) m hm_pos
      have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
      let wu : ℂˣ := Units.mk0 w hw_ne
      have hwu_pow : wu ^ m = φ ⟨g ^ m, hgm⟩ := by
        ext; exact hw_pow
      let H' : Subgroup G := H ⊔ Subgroup.zpowers g
      have hmem_H' : ∀ y : H', ∃ h : H, ∃ k : ℤ, (y : G) = (h : G) * g ^ k := by
        intro y
        have hy : (y : G) ∈ H ⊔ Subgroup.zpowers g := y.2
        rw [Subgroup.mem_sup] at hy
        obtain ⟨h, hh, z, hz, heq⟩ := hy
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        exact ⟨⟨h, hh⟩, k, heq.symm⟩
      have hwd : ∀ (h₁ h₂ : H) (k₁ k₂ : ℤ), (h₁ : G) * g ^ k₁ = (h₂ : G) * g ^ k₂ →
          φ h₁ * wu ^ k₁ = φ h₂ * wu ^ k₂ := by
        intro h₁ h₂ k₁ k₂ heq
        have hgk : g ^ (k₁ - k₂) ∈ H := by
          have h1 : g ^ (k₁ - k₂) = ((h₁⁻¹ * h₂ : H) : G) := by
            rw [zpow_sub]
            have := congr_arg (fun t => (h₁ : G)⁻¹ * t * (g ^ k₂)⁻¹) heq
            simpa [mul_assoc] using this
          rw [h1]
          exact (h₁⁻¹ * h₂).2
        have hqpow : qg ^ (k₁ - k₂) = 1 := by
          change QuotientGroup.mk (g ^ (k₁ - k₂)) = 1
          exact (QuotientGroup.eq_one_iff _).mpr hgk
        have hdvd : (m : ℤ) ∣ (k₁ - k₂) := orderOf_dvd_iff_zpow_eq_one.mpr hqpow
        obtain ⟨t, ht⟩ := hdvd
        have hrel : (h₁ : G) * ((g ^ m) ^ t) = (h₂ : G) := by
          have h1 : g ^ (k₁ - k₂) = (g ^ m) ^ t := by rw [ht, zpow_mul, zpow_natCast]
          have h2 : (h₁ : G) * g ^ (k₁ - k₂) = (h₂ : G) := by
            rw [zpow_sub]
            have := congr_arg (fun x => x * (g ^ k₂)⁻¹) heq
            simpa [mul_assoc] using this
          rwa [← h1]
        have hrelH : h₁ * ⟨g ^ m, hgm⟩ ^ t = h₂ := by
          ext; simpa using hrel
        have hφ_eq : φ h₁ * (φ ⟨g ^ m, hgm⟩) ^ t = φ h₂ := by
          rw [← map_zpow, ← map_mul, hrelH]
        have hwu_k : wu ^ k₁ = wu ^ k₂ * (wu ^ m) ^ t := by
          rw [← zpow_natCast wu m, ← zpow_mul, ← zpow_add]
          congr 1; linarith
        rw [hwu_k, hwu_pow]
        calc φ h₁ * (wu ^ k₂ * (φ ⟨g ^ m, hgm⟩) ^ t)
            = (φ h₁ * (φ ⟨g ^ m, hgm⟩) ^ t) * wu ^ k₂ := by ac_rfl
          _ = φ h₂ * wu ^ k₂ := by rw [hφ_eq]
      let φ'fun : H' → ℂˣ := fun y =>
        let p := hmem_H' y
        φ p.choose * wu ^ p.choose_spec.choose
      have hφ'_eq : ∀ (y : H') (h : H) (k : ℤ), (y : G) = (h : G) * g ^ k →
          φ'fun y = φ h * wu ^ k := by
        intro y h k hy
        let p := hmem_H' y
        exact hwd p.choose h p.choose_spec.choose k (p.choose_spec.choose_spec.symm.trans hy)
      let φ' : H' →* ℂˣ :=
        { toFun := φ'fun
          map_one' := by
            rw [hφ'_eq 1 1 0 (by simp)]
            simp
          map_mul' := fun y₁ y₂ => by
            obtain ⟨h₁, k₁, hy₁⟩ := hmem_H' y₁
            obtain ⟨h₂, k₂, hy₂⟩ := hmem_H' y₂
            rw [hφ'_eq y₁ h₁ k₁ hy₁, hφ'_eq y₂ h₂ k₂ hy₂]
            have hmul : ((y₁ * y₂ : H') : G) = ((h₁ * h₂ : H) : G) * g ^ (k₁ + k₂) := by
              simp only [Subgroup.coe_mul, hy₁, hy₂, zpow_add]
              ac_rfl
            rw [hφ'_eq (y₁ * y₂) (h₁ * h₂) (k₁ + k₂) hmul, map_mul, zpow_add]
            ac_rfl }
      have hφ'_norm : ∀ y : H', ‖(φ' y : ℂ)‖ = 1 := by
        intro y
        obtain ⟨h, k, hy⟩ := hmem_H' y
        change ‖(φ'fun y : ℂ)‖ = 1
        rw [hφ'_eq y h k hy, Units.val_mul, norm_mul, hφ h, one_mul, Units.val_zpow_eq_zpow_val,
          norm_zpow]
        simp [wu, hw_norm]
      have hH_le_H' : H ≤ H' := le_sup_left
      have hcard_lt : Nat.card H < Nat.card H' := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        refine Fintype.card_lt_of_injective_of_notMem (fun x : H => (⟨x.1, hH_le_H' x.2⟩ : H'))
          (fun x₁ x₂ h => Subtype.ext (by simpa using congr_arg Subtype.val h))
          (b := (⟨g, Subgroup.mem_sup_right (Subgroup.mem_zpowers g)⟩ : H')) ?_
        rintro ⟨x, hx⟩
        exact hg (by
          have : (x : G) = g := congr_arg Subtype.val hx
          rw [← this]; exact x.2)
      have hcard_H'_le : Nat.card H' ≤ Fintype.card G := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_le _
      obtain ⟨ψ, hψ_ext, hψ_norm⟩ := ih H' φ' hφ'_norm (by omega)
      refine ⟨ψ, ?_, hψ_norm⟩
      intro x
      have h1 := hψ_ext ⟨x.1, hH_le_H' x.2⟩
      have h2 : φ' ⟨x.1, hH_le_H' x.2⟩ = φ x := by
        change φ'fun ⟨x.1, hH_le_H' x.2⟩ = φ x
        rw [hφ'_eq ⟨x.1, hH_le_H' x.2⟩ x 0 (by simp)]
        simp
      exact h1.trans h2

/-- Any non-identity element of a finite abelian group is detected by a unitary character. -/
lemma exists_unitary_char_ne_one {G : Type*} [CommGroup G] [Fintype G]
    (x : G) (hx : x ≠ 1) :
    ∃ ψ : G →* ℂˣ, (∀ g : G, ‖(ψ g : ℂ)‖ = 1) ∧ ψ x ≠ 1 := by
  classical
  let m : ℕ := orderOf x
  have hm_gt : 1 < m := by
    have hpos := orderOf_pos x
    have hne : m ≠ 1 := fun h1 => hx (orderOf_eq_one_iff.mp h1)
    omega
  let ζ : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    simp only [ζ, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hζ_ne0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hre : (2 * Real.pi / (m : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
      have him := congr_arg Complex.im hk
      simp [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re] at him
      linarith
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hkm : (k : ℝ) * (m : ℝ) = 1 := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv : (1 : ℝ) / (m : ℝ) = (k : ℝ) := by
        have := congr_arg (· / (2 * Real.pi)) hre
        field_simp [hpi, hm_ne] at this ⊢
        linarith
      field_simp [hm_ne] at hdiv ⊢
      linarith
    have hkm_int : k * (m : ℤ) = 1 := by exact_mod_cast hkm
    have hm_dvd : (m : ℤ) ∣ 1 := ⟨k, by linarith⟩
    have hm_eq : (m : ℤ) = 1 := Int.eq_one_of_dvd_one (by omega) hm_dvd
    omega
  have hζ_pow : ζ ^ m = 1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (m : ℂ) * (Complex.I * ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ)) =
        (2 * Real.pi : ℂ) * Complex.I := by
      push_cast; field_simp [hm_c]
    rw [harg, Complex.exp_two_pi_mul_I]
  let ζu : ℂˣ := Units.mk0 ζ hζ_ne0
  let H : Subgroup G := Subgroup.zpowers x
  have hwd : ∀ k₁ k₂ : ℤ, x ^ k₁ = x ^ k₂ → ζu ^ k₁ = ζu ^ k₂ := by
    intro k₁ k₂ heq
    have hsub : x ^ (k₁ - k₂) = 1 := by rw [zpow_sub, heq, mul_inv_cancel]
    obtain ⟨t, ht⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hsub
    have hζu_pow : ζu ^ m = 1 := by ext; exact hζ_pow
    have h1 : ζu ^ (k₁ - k₂) = 1 := by
      rw [ht, zpow_mul, zpow_natCast, hζu_pow, one_zpow]
    rw [zpow_sub] at h1
    exact mul_inv_eq_one.mp h1
  let φ : H →* ℂˣ :=
    { toFun := fun y => ζu ^ (Subgroup.mem_zpowers_iff.mp y.2).choose
      map_one' := by
        have h0 := (Subgroup.mem_zpowers_iff.mp (1 : H).2).choose_spec
        simpa using hwd _ 0 (h0.trans (zpow_zero x).symm)
      map_mul' := fun y₁ y₂ => by
        have h1 : x ^ (Subgroup.mem_zpowers_iff.mp y₁.2).choose = y₁.1 :=
          (Subgroup.mem_zpowers_iff.mp y₁.2).choose_spec
        have h2 : x ^ (Subgroup.mem_zpowers_iff.mp y₂.2).choose = y₂.1 :=
          (Subgroup.mem_zpowers_iff.mp y₂.2).choose_spec
        have h12 : x ^ (Subgroup.mem_zpowers_iff.mp (y₁ * y₂).2).choose = (y₁ * y₂).1 :=
          (Subgroup.mem_zpowers_iff.mp (y₁ * y₂).2).choose_spec
        have hmul : (y₁ * y₂).1 = x ^ ((Subgroup.mem_zpowers_iff.mp y₁.2).choose +
            (Subgroup.mem_zpowers_iff.mp y₂.2).choose) := by
          rw [zpow_add, h1, h2]; rfl
        rw [← zpow_add]
        exact hwd _ _ (h12.trans hmul) }
  have hφ_norm : ∀ y : H, ‖(φ y : ℂ)‖ = 1 := fun y => by
    change ‖((ζu ^ (Subgroup.mem_zpowers_iff.mp y.2).choose : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_zpow_eq_zpow_val, norm_zpow]
    simp [ζu, hζ_norm]
  have hφ_x : φ ⟨x, Subgroup.mem_zpowers x⟩ = ζu := by
    have hx1 := (Subgroup.mem_zpowers_iff.mp (Subgroup.mem_zpowers x)).choose_spec
    have h := hwd _ 1 (hx1.trans (zpow_one x).symm)
    simpa [φ] using h
  obtain ⟨ψ, hψ_ext, hψ_norm⟩ := extend_unitary_char H φ hφ_norm
  refine ⟨ψ, hψ_norm, ?_⟩
  rw [hψ_ext ⟨x, Subgroup.mem_zpowers x⟩, hφ_x]
  intro h1
  exact hζ_ne1 (congr_arg Units.val h1)

end FiniteAbelianChar

section LocalFieldChars

/-- Unit sphere `O_Fˣ` as a subgroup of `Fˣ`. -/
def unitSub (F : Type) [NontriviallyNormedField F] : Subgroup Fˣ where
  carrier := {u | ‖(u : F)‖ = 1}
  mul_mem' := fun {u v} hu hv => by
    change ‖((u * v : Fˣ) : F)‖ = 1
    rw [Units.val_mul, norm_mul, hu, hv, mul_one]
  one_mem' := by
    change ‖((1 : Fˣ) : F)‖ = 1
    simp
  inv_mem' := fun {u} hu => by
    change ‖(↑u⁻¹ : F)‖ = 1
    have h : ‖(u : F) * (↑u⁻¹ : F)‖ = 1 := by simp
    rw [norm_mul, hu, one_mul] at h
    exact h

/-- Principal congruence subgroup `U_k = {u ∈ O_Fˣ | ‖u - 1‖ ≤ ‖π‖^k}` inside `unitSub F`. -/
def congSub {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] (π : F) (k : ℕ) :
    Subgroup (unitSub F) where
  carrier := {u | ‖(u.1 : F) - 1‖ ≤ ‖π‖ ^ k}
  mul_mem' := fun {u v} hu hv => by
    change ‖((u * v : unitSub F).1 : F) - 1‖ ≤ ‖π‖ ^ k
    have h : ((u * v : unitSub F).1 : F) - 1 = (u.1 : F) * ((v.1 : F) - 1) + ((u.1 : F) - 1) := by
      simp only [Subgroup.coe_mul, Units.val_mul]; ring
    rw [h]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hu)
    rw [norm_mul, u.2, one_mul]
    exact hv
  one_mem' := by
    change ‖((1 : unitSub F).1 : F) - 1‖ ≤ ‖π‖ ^ k
    simp [pow_nonneg (norm_nonneg π)]
  inv_mem' := fun {u} hu => by
    change ‖((u⁻¹ : unitSub F).1 : F) - 1‖ ≤ ‖π‖ ^ k
    have h : ((u⁻¹ : unitSub F).1 : F) - 1 = -((↑u.1⁻¹ : F) * ((u.1 : F) - 1)) := by
      simp only [InvMemClass.coe_inv, mul_sub, mul_one, Units.inv_mul]; ring
    rw [h, norm_neg, norm_mul]
    have hi : ‖(↑u.1⁻¹ : F)‖ = 1 := (unitSub F).inv_mem u.2
    rw [hi, one_mul]
    exact hu

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]

omit [IsUltrametricDist F] [ProperSpace F] in
lemma isOpen_unitSub (π : F) (q : ℝ) (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k) :
    IsOpen (unitSub F : Set Fˣ) := by
  have hπ_pos : 0 < ‖π‖ := by rw [hπ]; positivity
  have hπ_lt : ‖π‖ < 1 := by rw [hπ]; exact inv_lt_one_of_one_lt₀ hq
  have heq : (unitSub F : Set Fˣ) =
      (fun u : Fˣ => ‖(u : F)‖) ⁻¹' Set.Ioo ‖π‖ ‖π‖⁻¹ := by
    ext u
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_Ioo]
    constructor
    · intro h
      have hu : ‖(u : F)‖ = 1 := h
      rw [hu]
      exact ⟨hπ_lt, (one_lt_inv₀ hπ_pos).mpr hπ_lt⟩
    · rintro ⟨h1, h2⟩
      change ‖(u : F)‖ = 1
      obtain ⟨k, hk⟩ := hval (u : F) u.ne_zero
      rw [hk] at h1 h2 ⊢
      have hlt1 : k < 1 := by
        by_contra hge
        have hle : (1 : ℤ) ≤ k := le_of_not_gt hge
        have hpow : ‖π‖ ^ k ≤ ‖π‖ ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ hπ_pos hπ_lt.le hle
        rw [zpow_one] at hpow
        linarith
      have hgt1 : (-1 : ℤ) < k := by
        by_contra hle
        have hge : k ≤ (-1 : ℤ) := le_of_not_gt hle
        have hpow : ‖π‖ ^ (-1 : ℤ) ≤ ‖π‖ ^ k := zpow_le_zpow_right_of_le_one₀ hπ_pos hπ_lt.le hge
        rw [zpow_neg_one] at hpow
        linarith
      have hk0 : k = 0 := by omega
      rw [hk0, zpow_zero]
  rw [heq]
  exact isOpen_Ioo.preimage (continuous_norm.comp Units.continuous_val)

lemma isCompact_unitSub : IsCompact (unitSub F : Set Fˣ) := by
  let S : Set (F × Fᵐᵒᵖ) :=
    {p | ‖p.1‖ ≤ 1 ∧ ‖MulOpposite.unop p.2‖ ≤ 1 ∧ p.1 * MulOpposite.unop p.2 = 1}
  have hS_closed : IsClosed S :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isClosed_le (continuous_norm.comp (MulOpposite.continuous_unop.comp continuous_snd)) continuous_const).inter
        (isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd)) continuous_const))
  have hB2 : IsCompact (MulOpposite.op '' Metric.closedBall (0 : F) 1) :=
    (isCompact_closedBall (0 : F) 1).image MulOpposite.continuous_op
  have hS_compact : IsCompact S :=
    ((isCompact_closedBall (0 : F) 1).prod hB2).of_isClosed_subset hS_closed (fun p hp =>
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1,
       ⟨MulOpposite.unop p.2, by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.1,
        MulOpposite.op_unop p.2⟩⟩)
  have hS_eq : Units.embedProduct F '' (unitSub F : Set Fˣ) = S := by
    ext p
    simp only [Set.mem_image, SetLike.mem_coe, unitSub, Subgroup.mem_mk, Set.mem_ofPred_eq,
      Units.embedProduct_apply, S]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hi : ‖(↑u⁻¹ : F)‖ = 1 := (unitSub F).inv_mem hu
      exact ⟨hu.le, hi.le, u.mul_inv⟩
    · rintro ⟨h1, h2, hmul⟩
      have hmul' : MulOpposite.unop p.2 * p.1 = 1 := mul_comm p.1 _ ▸ hmul
      have hnorm : ‖p.1‖ * ‖MulOpposite.unop p.2‖ = 1 := by rw [← norm_mul, hmul, norm_one]
      have hp1 : ‖p.1‖ = 1 := le_antisymm h1 (by nlinarith [norm_nonneg p.1, norm_nonneg (MulOpposite.unop p.2)])
      refine ⟨⟨p.1, MulOpposite.unop p.2, hmul, hmul'⟩, hp1, ?_⟩
      ext <;> simp
  rw [Units.isInducing_embedProduct.isCompact_iff, hS_eq]
  exact hS_compact

omit [ProperSpace F] in
lemma isOpen_congSub (π : F) (hπ_ne : π ≠ 0) (k : ℕ) :
    IsOpen (congSub π k : Set (unitSub F)) := by
  have heq : (congSub π k : Set (unitSub F)) =
      (fun u : unitSub F => (u.1 : F)) ⁻¹' Metric.closedBall (1 : F) (‖π‖ ^ k) := by
    ext u
    simp [congSub, Metric.mem_closedBall, dist_eq_norm]
  rw [heq]
  have hr : ‖π‖ ^ k ≠ 0 := pow_ne_zero k (norm_ne_zero_iff.mpr hπ_ne)
  exact (IsUltrametricDist.isOpen_closedBall (1 : F) hr).preimage
    (Units.continuous_val.comp continuous_subtype_val)

/-- Any open subgroup of the compact group `unitSub F` has finite index. -/
lemma finite_quotient_of_open_subgroup (H : Subgroup (unitSub F))
    (hH : IsOpen (H : Set (unitSub F))) : Finite (unitSub F ⧸ H) := by
  have : CompactSpace (unitSub F) := isCompact_iff_compactSpace.mp isCompact_unitSub
  have hdisc : DiscreteTopology (unitSub F ⧸ H) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    have himg : ({QuotientGroup.mk u} : Set (unitSub F ⧸ H)) =
        QuotientGroup.mk '' ((fun x : unitSub F => u * x) '' (H : Set (unitSub F))) := by
      ext r
      simp only [Set.mem_singleton_iff, Set.mem_image, SetLike.mem_coe]
      constructor
      · intro hr
        exact ⟨u, ⟨1, H.one_mem, mul_one u⟩, hr.symm⟩
      · rintro ⟨y, ⟨h, hh, rfl⟩, rfl⟩
        exact (QuotientGroup.eq).mpr (by simpa using (H.inv_mem hh))
    rw [himg]
    exact QuotientGroup.isOpenMap_coe _ ((Homeomorph.mulLeft u).isOpenMap _ hH)
  have hfin : (Set.univ : Set (unitSub F ⧸ H)).Finite :=
    isCompact_univ.finite_of_discrete
  exact Set.finite_univ_iff.mp hfin

/-- `1 + π ^ e` lies in `congSub π e` for `e ≥ 1` and `0 < ‖π‖ < 1`. -/
noncomputable def principalUnit (π : F) (hπ_lt : ‖π‖ < 1) (e : ℕ) (he : 1 ≤ e) : unitSub F :=
  have hlt : ‖π ^ e‖ < ‖(1 : F)‖ := by
    rw [norm_pow, norm_one]
    exact pow_lt_one₀ (norm_nonneg π) hπ_lt (by omega)
  have hnorm : ‖(1 : F) + π ^ e‖ = 1 := by
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : F)) (y := π ^ e) hlt.ne'
    rw [h, max_eq_left hlt.le, norm_one]
  have hne : (1 : F) + π ^ e ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  ⟨Units.mk0 ((1 : F) + π ^ e) hne, hnorm⟩

omit [ProperSpace F] in
lemma principalUnit_mem_congSub (π : F) (hπ_lt : ‖π‖ < 1) (e : ℕ) (he : 1 ≤ e) :
    principalUnit π hπ_lt e he ∈ congSub π e := by
  change ‖((1 : F) + π ^ e) - 1‖ ≤ ‖π‖ ^ e
  simp [norm_pow]

omit [ProperSpace F] in
/-- In characteristic `p ∣ a`, `1 + π ^ e` with `¬ p ∣ e` is not in `(unitSub F)^a * congSub π (e + 1)`. -/
lemma principalUnit_not_mem_pow_sup_cong (π : F) (q : ℝ) (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    (p a : ℕ) [Fact p.Prime] [CharP F p] (hpa : p ∣ a)
    (e : ℕ) (he : 1 ≤ e) (hne_dvd : ¬ p ∣ e) :
    let hπ_lt : ‖π‖ < 1 := by rw [hπ]; exact inv_lt_one_of_one_lt₀ hq
    principalUnit π hπ_lt e he ∉ (powMonoidHom (α := unitSub F) a).range ⊔ congSub π (e + 1) := by
  intro hπ_lt hmem
  have hπ_pos : 0 < ‖π‖ := by rw [hπ]; positivity
  rw [Subgroup.mem_sup] at hmem
  obtain ⟨z, hz, w, hw, heq⟩ := hmem
  obtain ⟨v, rfl⟩ := hz
  obtain ⟨b, rfl⟩ := hpa
  let y : F := (v.1 : F) ^ b
  have hva : (v.1 : F) ^ (p * b) = y ^ p := by
    simp only [y, ← pow_mul, mul_comm]
  have hu_eq : (1 : F) + π ^ e = y ^ p * (w.1 : F) := by
    have h1 := congr_arg (fun t : unitSub F => (t.1 : F)) heq
    change (v.1 : F) ^ (p * b) * (w.1 : F) = (1 : F) + π ^ e at h1
    rw [hva] at h1
    exact h1.symm
  have hwi_norm : ‖(↑w.1⁻¹ : F)‖ = 1 := (unitSub F).inv_mem w.2
  have hwi_sub : ‖(↑w.1⁻¹ : F) - 1‖ ≤ ‖π‖ ^ (e + 1) := by
    have h1 : (↑w.1⁻¹ : F) - 1 = -((↑w.1⁻¹ : F) * ((w.1 : F) - 1)) := by
      rw [mul_sub, mul_one, Units.inv_mul]; ring
    rw [h1, norm_neg, norm_mul, hwi_norm, one_mul]
    exact hw
  have hyp_sub : y ^ p - 1 = π ^ e * (↑w.1⁻¹ : F) + ((↑w.1⁻¹ : F) - 1) := by
    have h1 : y ^ p = ((1 : F) + π ^ e) * (↑w.1⁻¹ : F) := by
      rw [hu_eq, mul_assoc, Units.mul_inv, mul_one]
    rw [h1]; ring
  have hterm1 : ‖π ^ e * (↑w.1⁻¹ : F)‖ = ‖π‖ ^ e := by
    rw [norm_mul, norm_pow, hwi_norm, mul_one]
  have hlt : ‖(↑w.1⁻¹ : F) - 1‖ < ‖π ^ e * (↑w.1⁻¹ : F)‖ := by
    rw [hterm1]
    refine lt_of_le_of_lt hwi_sub ?_
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hπ_pos e) hπ_lt
  have hnorm_yp : ‖y ^ p - 1‖ = ‖π‖ ^ e := by
    rw [hyp_sub, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', hterm1,
      max_eq_left (by rw [← hterm1]; exact hlt.le)]
  have hfrob : (y - 1) ^ p = y ^ p - 1 := by
    rw [sub_pow_char, one_pow]
  have hy_ne : y - 1 ≠ 0 := by
    intro h0
    have h1 : y ^ p - 1 = 0 := by rw [← hfrob, h0, zero_pow (Fact.out : p.Prime).ne_zero]
    rw [h1, norm_zero] at hnorm_yp
    exact (pow_pos hπ_pos e).ne hnorm_yp
  obtain ⟨k, hk⟩ := hval (y - 1) hy_ne
  have hpow_eq : ‖π‖ ^ (k * (p : ℤ)) = ‖π‖ ^ (e : ℤ) := by
    rw [zpow_mul, zpow_natCast, ← hk, ← norm_pow, hfrob, hnorm_yp, zpow_natCast]
  have hexp_eq : k * (p : ℤ) = (e : ℤ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact (zpow_lt_zpow_right_of_lt_one₀ hπ_pos hπ_lt h1).ne' hpow_eq
    · exact (zpow_lt_zpow_right_of_lt_one₀ hπ_pos hπ_lt h2).ne hpow_eq
  have hdvd : (p : ℤ) ∣ (e : ℤ) := ⟨k, by linarith⟩
  exact hne_dvd (Int.ofNat_dvd.mp hdvd)

/-- Construct an infinite sequence of smooth unitary characters of `Fˣ ⧸ (Fˣ)^a` with escaping
conductors and witnesses `u n ∈ congSub π (e n)` such that `χ n [u n] ≠ 1` and `χ j [u n] = 1` for `j < n`. -/
lemma exists_infinite_smooth_chars (π : F) (q : ℝ) (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hval : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    (p a : ℕ) [Fact p.Prime] [CharP F p] (hpa : p ∣ a) :
    let P := (powMonoidHom (α := Fˣ) a).range
    let Q := Fˣ ⧸ P
    ∃ (χ : ℕ → Q →* ℂˣ) (e : ℕ → ℕ) (u : ℕ → unitSub F),
      (∀ n, n + 1 ≤ e n) ∧
      (∀ n, u n ∈ congSub π (e n)) ∧
      (∀ n q', ∃ U : Set Q, IsOpen U ∧ q' ∈ U ∧ ∀ r ∈ U, χ n r = χ n q') ∧
      (∀ n q', ‖(χ n q' : ℂ)‖ = 1) ∧
      (∀ n, χ n (QuotientGroup.mk (u n).1) ≠ 1) ∧
      (∀ j n, j < n → χ j (QuotientGroup.mk (u n).1) = 1) := by
  classical
  intro P Q
  have hπ_pos : 0 < ‖π‖ := by rw [hπ]; positivity
  have hπ_lt : ‖π‖ < 1 := by rw [hπ]; exact inv_lt_one_of_one_lt₀ hq
  have hπ_ne : π ≠ 0 := norm_pos_iff.mp hπ_pos
  let πu : Fˣ := Units.mk0 π hπ_ne
  let m : ℕ → ℕ := Nat.rec 0 (fun _ prev => p * prev + 2)
  let e : ℕ → ℕ := fun n => p * m n + 1
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm_succ : ∀ n, m (n + 1) = p * m n + 2 := fun _ => rfl
  have hm_lt : ∀ n, m n + 1 ≤ m (n + 1) := fun n => by
    rw [hm_succ]
    have h1 : m n ≤ p * m n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have he_ge : ∀ n, n + 1 ≤ e n := by
    intro n
    induction n with
    | zero => simp [e, m]
    | succ n ih =>
      have h1 : m n + 1 ≤ m (n + 1) := hm_lt n
      have h2 : p * (m n + 1) ≤ p * m (n + 1) := Nat.mul_le_mul_left p h1
      simp only [e] at ih ⊢
      nlinarith
  have he_step : ∀ n, e n + 1 ≤ e (n + 1) := by
    intro n
    have h1 : m n + 1 ≤ m (n + 1) := hm_lt n
    have h2 : p * (m n + 1) ≤ p * m (n + 1) := Nat.mul_le_mul_left p h1
    simp only [e]
    nlinarith
  have he_mono_strict : ∀ j n, j < n → e j + 1 ≤ e n := by
    intro j n hjn
    induction hjn with
    | refl => exact he_step j
    | step _ ih => exact ih.trans (le_trans (Nat.le_succ _) (he_step _))
  have he_pos : ∀ n, 1 ≤ e n := fun n => by simp [e]
  have he_ndvd : ∀ n, ¬ p ∣ e n := by
    intro n hdvd
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p (m n))).mp hdvd
    exact (Fact.out : p.Prime).not_dvd_one h1
  let u : ℕ → unitSub F := fun n => principalUnit π hπ_lt (e n) (he_pos n)
  have hu_mem : ∀ n, u n ∈ congSub π (e n) := fun n => principalUnit_mem_congSub π hπ_lt (e n) (he_pos n)
  have hstep : ∀ n : ℕ, ∃ ψU : unitSub F →* ℂˣ,
      (∀ x, ‖(ψU x : ℂ)‖ = 1) ∧
      (∀ x ∈ (powMonoidHom (α := unitSub F) a).range ⊔ congSub π (e n + 1), ψU x = 1) ∧
      ψU (u n) ≠ 1 := by
    intro n
    let H : Subgroup (unitSub F) := (powMonoidHom (α := unitSub F) a).range ⊔ congSub π (e n + 1)
    have hH_open : IsOpen (H : Set (unitSub F)) := by
      have hsub : (congSub π (e n + 1) : Set (unitSub F)) ⊆ (H : Set (unitSub F)) :=
        fun x hx => Subgroup.mem_sup_right hx
      exact Subgroup.isOpen_of_mem_nhds H (Filter.mem_of_superset
        ((isOpen_congSub π hπ_ne (e n + 1)).mem_nhds (congSub π (e n + 1)).one_mem) hsub)
    have : Finite (unitSub F ⧸ H) := finite_quotient_of_open_subgroup H hH_open
    let : Fintype (unitSub F ⧸ H) := Fintype.ofFinite _
    have hu_nmem : u n ∉ H :=
      principalUnit_not_mem_pow_sup_cong π q hq hπ hval p a hpa (e n) (he_pos n) (he_ndvd n)
    have hq_ne : (QuotientGroup.mk (u n) : unitSub F ⧸ H) ≠ 1 := fun h1 =>
      hu_nmem ((QuotientGroup.eq_one_iff (u n)).mp h1)
    obtain ⟨ψq, hψq_norm, hψq_ne⟩ := exists_unitary_char_ne_one (QuotientGroup.mk (u n) : unitSub F ⧸ H) hq_ne
    refine ⟨ψq.comp (QuotientGroup.mk' H), fun x => hψq_norm _, fun x hx => ?_, hψq_ne⟩
    change ψq (QuotientGroup.mk x) = 1
    rw [(QuotientGroup.eq_one_iff x).mpr hx, map_one]
  choose ψU hψU_norm hψU_ker hψU_ne using hstep
  have hval_u : ∀ x : Fˣ, ∃ k : ℤ, ‖(x : F)‖ = ‖π‖ ^ k := fun x => hval (x : F) x.ne_zero
  let expVal : Fˣ → ℤ := fun x => (hval_u x).choose
  have hexp_spec : ∀ x : Fˣ, ‖(x : F)‖ = ‖π‖ ^ (expVal x) := fun x => (hval_u x).choose_spec
  have hexp_uniq : ∀ (x : Fˣ) (k : ℤ), ‖(x : F)‖ = ‖π‖ ^ k → expVal x = k := by
    intro x k hk
    have h1 := (hexp_spec x).symm.trans hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (zpow_lt_zpow_right_of_lt_one₀ hπ_pos hπ_lt hlt).ne' h1
    · exact (zpow_lt_zpow_right_of_lt_one₀ hπ_pos hπ_lt hgt).ne h1
  let unitPartFun : Fˣ → unitSub F := fun x =>
    ⟨πu ^ (-(expVal x)) * x, by
      show ‖((πu ^ (-(expVal x)) * x : Fˣ) : F)‖ = 1
      rw [Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, hexp_spec x]
      show ‖π‖ ^ (-(expVal x)) * ‖π‖ ^ (expVal x) = 1
      rw [← zpow_add₀ hπ_pos.ne', neg_add_cancel, zpow_zero]⟩
  let unitPart : Fˣ →* unitSub F :=
    { toFun := unitPartFun
      map_one' := by
        ext
        have h0 : expVal 1 = 0 := hexp_uniq 1 0 (by simp)
        simp [unitPartFun, h0]
      map_mul' := fun x y => by
        ext
        have hxy : expVal (x * y) = expVal x + expVal y := hexp_uniq (x * y) (expVal x + expVal y) (by
          rw [Units.val_mul, norm_mul, hexp_spec x, hexp_spec y, zpow_add₀ hπ_pos.ne'])
        simp only [Subgroup.coe_mul, unitPartFun, hxy, neg_add, zpow_add]
        simp only [Units.val_mul]
        ring }
  have hunitPart_of_unit : ∀ v : unitSub F, unitPart v.1 = v := by
    intro v
    ext
    have hv : ‖(v.1 : F)‖ = 1 := v.2
    have h0 : expVal v.1 = 0 := hexp_uniq v.1 0 (by rw [hv, zpow_zero])
    simp [unitPart, unitPartFun, h0]
  let χ : ℕ → Q →* ℂˣ := fun n =>
    QuotientGroup.lift P ((ψU n).comp unitPart) (by
      intro x hx
      obtain ⟨y, rfl⟩ := hx
      change ψU n (unitPart (y ^ a)) = 1
      rw [map_pow]
      exact hψU_ker n _ (Subgroup.mem_sup_left ⟨unitPart y, rfl⟩))
  refine ⟨χ, e, u, he_ge, hu_mem, ?_, ?_, ?_, ?_⟩
  · intro n q'
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q'
    let U0 : Set Fˣ := (fun z : Fˣ => x * z) '' (Subtype.val '' (congSub π (e n + 1) : Set (unitSub F)))
    have hU0_open : IsOpen U0 := by
      have hsub_open : IsOpen (Subtype.val '' (congSub π (e n + 1) : Set (unitSub F))) := by
        have hopen_u := isOpen_unitSub π q hq hπ hval
        exact hopen_u.isOpenMap_subtype_val _ (isOpen_congSub π hπ_ne (e n + 1))
      exact (Homeomorph.mulLeft x).isOpenMap _ hsub_open
    refine ⟨QuotientGroup.mk '' U0, QuotientGroup.isOpenMap_coe _ hU0_open, ?_, ?_⟩
    · exact ⟨x, ⟨1, ⟨1, (congSub π (e n + 1)).one_mem, rfl⟩, mul_one x⟩, rfl⟩
    · rintro r ⟨y, ⟨z, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      change ψU n (unitPart (x * w.1)) = ψU n (unitPart x)
      rw [map_mul, map_mul, hunitPart_of_unit w, hψU_ker n w (Subgroup.mem_sup_right hw), mul_one]
  · intro n q'
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q'
    exact hψU_norm n (unitPart x)
  · intro n
    change ψU n (unitPart (u n).1) ≠ 1
    rw [hunitPart_of_unit]
    exact hψU_ne n
  · intro j n hjn
    change ψU j (unitPart (u n).1) = 1
    rw [hunitPart_of_unit]
    apply hψU_ker j (u n)
    apply Subgroup.mem_sup_right
    have hle : e j + 1 ≤ e n := he_mono_strict j n hjn
    have hpow : ‖π‖ ^ e n ≤ ‖π‖ ^ (e j + 1) := pow_le_pow_of_le_one hπ_pos.le hπ_lt.le hle
    exact (hu_mem n).trans hpow

end LocalFieldChars

end HcNilCoadj
