import New.Congruences.BrumerStark.SelmerRestrict
import New.Congruences.BrumerStark.UnitsFree

/-!
# Enlarging the smoothing set: the cokernel of `Sel_Σ^T(H) → Sel_Σ^{Σ′}(H)`

Node M5 of `erh/designs/brumer-stark-dependency-map-erh-11.md` (Theorem 3.5 of Dasgupta–Kakde from
the keystone theorem), for `ERH.DasguptaKakdeOddInput`: the sequence (14) of the source,

`0 → Sel_Σ^T(H) → Sel_Σ^{Σ′}(H) → ∏_{w ∈ Σ′_H ∖ T_H} ((𝒪_H/w)^×)^∨ → 0`,

proved before minus parts and without the snake lemma, for `T ⊆ Σ′` finite with `H_T^×`
torsion-free. The group `∏_w (𝒪_H/w)^×` appears as `A₀/B`, where `B = H_{Σ′}^×` and `A₀ ⊆ H_T^×`
is the subgroup of the elements that are units at the primes of `Σ′ ∖ T` (reduction modulo these
primes identifies `A₀/B` with the product of the unit groups of the residue fields; that
identification is not used here). `K` is an exponent of `A₀/B`.

* `unitsAt H T' S'` (`A₀`, as a subgroup of `Additive H_T^×`), `smoothIn H T' S'` (`B` inside
  `A₀`), `exists_nsmul_mem_smoothIn` (an exponent `K` exists);
* `Sel.char`: the map `Sel_Σ^{Σ′}(H) → Hom(A₀, ℤ/K)`, `[φ] ↦ (α ↦ φ(α^K) mod K)`;
* `Sel.range_restrict`: its kernel is the image of `Sel_Σ^T(H)` (exactness in the middle);
* `Sel.char_apply_of_mem`, `Sel.exists_char_eq`: its image is `Hom(A₀/B, ℤ/K)` (the characters
  that vanish on `B`), the second for `H_T^×` torsion-free
  (`exists_int_lift_of_torsionFree`: then `A₀` is free).

With `Sel.restrict_injective` this is the short exact sequence. The hypothesis that `H_T^×` is
torsion-free is the usual condition on `T` in the Brumer–Stark conjecture; without it the image
is smaller (the characters trivial on the roots of unity of `H_T^×`).
-/

open IsDedekindDomain NumberField

namespace New.BrumerStark

variable {H : Type*} [Field H] [NumberField H]

variable (H) in
/-- The order at `w` as a functional on `H_T^×`. -/
noncomputable def ordOn (T' : Set (HeightOneSpectrum (𝓞 H))) (w : HeightOneSpectrum (𝓞 H)) :
    Additive (smoothUnits H T') →+ ℤ :=
  (ordAt H w).comp (MonoidHom.toAdditive (smoothUnits H T').subtype)

variable (H) in
/-- `A₀`: the elements of `H_T^×` that are units at the primes of `Σ′ ∖ T`. -/
def unitsAt (T' S' : Set (HeightOneSpectrum (𝓞 H))) :
    AddSubgroup (Additive (smoothUnits H T')) where
  carrier := {α | ∀ w ∈ S' \ T', ordOn H T' w α = 0}
  zero_mem' := fun w _ ↦ map_zero _
  add_mem' := fun ha hb w hw ↦ by rw [map_add, ha w hw, hb w hw, add_zero]
  neg_mem' := fun ha w hw ↦ by rw [map_neg, ha w hw, neg_zero]

variable (H) in
/-- `B = H_{Σ′}^×` as a subgroup of `A₀`. -/
def smoothIn (T' S' : Set (HeightOneSpectrum (𝓞 H))) : AddSubgroup (unitsAt H T' S') where
  carrier := {d | ((Additive.toMul (d : Additive (smoothUnits H T')) : smoothUnits H T') : Hˣ) ∈
    smoothUnits H S'}
  zero_mem' := (smoothUnits H S').one_mem
  add_mem' := fun ha hb ↦ (smoothUnits H S').mul_mem ha hb
  neg_mem' := fun ha ↦ (smoothUnits H S').inv_mem ha

/-- **An exponent of `A₀/B`**: a power of an element that is a unit at the primes of `Σ′ ∖ T` is
congruent to `1` at them. -/
theorem exists_nsmul_mem_smoothIn {T' S' : Set (HeightOneSpectrum (𝓞 H))} (hS' : S'.Finite) :
    ∃ K : ℕ, 0 < K ∧ ∀ d : unitsAt H T' S', K • d ∈ smoothIn H T' S' := by
  classical
  have hA : (S' \ T').Finite := hS'.subset Set.sdiff_subset
  choose k hk0 hk using fun w : HeightOneSpectrum (𝓞 H) ↦ exists_residue_exponent w
  refine ⟨∏ w ∈ hA.toFinset, k w, Finset.prod_pos fun w _ ↦ hk0 w, fun d ↦ ?_⟩
  set γ : smoothUnits H T' := Additive.toMul (d : Additive (smoothUnits H T')) with hγ
  change ((γ ^ (∏ w ∈ hA.toFinset, k w) : smoothUnits H T') : Hˣ) ∈ smoothUnits H S'
  intro w hw
  by_cases hwT : w ∈ T'
  · exact (γ ^ (∏ w ∈ hA.toFinset, k w)).2 w hwT
  · have hwA : w ∈ S' \ T' := ⟨hw, hwT⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem k ((Set.Finite.mem_toFinset hA).2 hwA)
    have hγw : w.valuation H ((γ : Hˣ) : H) = 1 := (ordAt_eq_zero_iff w (γ : Hˣ)).1 (d.2 w hwA)
    have hv : w.valuation H (((γ : Hˣ) : H) ^ c) = 1 := by
      rw [map_pow, hγw, one_pow]
    have hlt := valuation_pow_sub_one_lt w (hk w) hv
    have e : ((((γ ^ (∏ w ∈ hA.toFinset, k w) : smoothUnits H T') : Hˣ)) : H) =
        (((γ : Hˣ) : H) ^ c) ^ k w := by
      rw [← pow_mul, mul_comm, ← hc]
      rfl
    rw [e]
    exact hlt

/-- `B` inside `A₀`, as `H_{Σ′}^×`. -/
noncomputable def toSmooth {T' S' : Set (HeightOneSpectrum (𝓞 H))} :
    smoothIn H T' S' →+ Additive (smoothUnits H S') :=
  AddMonoidHom.mk' (fun p ↦ Additive.ofMul
    ⟨((Additive.toMul ((p : unitsAt H T' S') : Additive (smoothUnits H T')) : smoothUnits H T') :
      Hˣ), p.2⟩) fun _ _ ↦ rfl

/-- `H_{Σ′}^×` as the subgroup `B` of `A₀`. -/
noncomputable def ofSmooth {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S') :
    Additive (smoothUnits H S') →+ smoothIn H T' S' :=
  AddMonoidHom.mk' (fun β ↦
    ⟨⟨Additive.ofMul (Subgroup.inclusion (smoothUnits_anti h) (Additive.toMul β)),
      fun _ hw ↦ ordAt_eq_zero_of_mem (Additive.toMul β) hw.1⟩, (Additive.toMul β).2⟩)
    fun _ _ ↦ rfl

lemma ofSmooth_toSmooth {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S')
    (p : smoothIn H T' S') : ofSmooth h (toSmooth p) = p := rfl

/-- The character `α ↦ φ(α^K) mod K` of `A₀` attached to a functional `φ` on `H_{Σ′}^×`. -/
noncomputable def selCharHom {T' S' : Set (HeightOneSpectrum (𝓞 H))} {K : ℕ}
    (hK : ∀ d : unitsAt H T' S', K • d ∈ smoothIn H T' S') :
    (Additive (smoothUnits H S') →+ ℤ) →+ (unitsAt H T' S' →+ ZMod K) :=
  AddMonoidHom.mk' (fun φ ↦ extChar (smoothIn H T' S') hK (φ.comp toSmooth)) fun φ φ' ↦ by
    refine AddMonoidHom.ext fun d ↦ ?_
    simp [extChar_apply]

/-- **The character of `φ` vanishes exactly when `φ` extends to `H_T^×`.** -/
theorem selCharHom_eq_zero_iff {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S')
    (hS' : S'.Finite) {K : ℕ} (hK0 : 0 < K)
    (hK : ∀ d : unitsAt H T' S', K • d ∈ smoothIn H T' S')
    (φ : Additive (smoothUnits H S') →+ ℤ) :
    selCharHom hK φ = 0 ↔ ∃ ψ : Additive (smoothUnits H T') →+ ℤ, resHom h ψ = φ := by
  classical
  constructor
  · intro h0
    obtain ⟨ψ0, hψ0⟩ := (extChar_eq_zero_iff (smoothIn H T' S') hK hK0 _).1 h0
    have hT' : T'.Finite := hS'.subset h
    have hA : (S' \ T').Finite := hS'.subset Set.sdiff_subset
    have hAT : Disjoint (S' \ T') T' := Set.disjoint_sdiff_left
    have hex : ∀ w : HeightOneSpectrum (𝓞 H), ∃ α : smoothUnits H T', ∀ w' ∈ S' \ T',
        ordAt H w' (Additive.ofMul (α : Hˣ)) = if w' = w then 1 else 0 :=
      fun w ↦ exists_smoothUnit_ordAt hA hT' hAT fun w' ↦ if w' = w then 1 else 0
    choose a ha using hex
    -- the retraction of `H_T^×` onto `A₀`
    let c : Additive (smoothUnits H T') →ₗ[ℤ] Additive (smoothUnits H T') :=
      LinearMap.id - ∑ w ∈ hA.toFinset,
        (ordOn H T' w).toIntLinearMap.smulRight (Additive.ofMul (a w))
    have hcα : ∀ α, c α = α - ∑ w' ∈ hA.toFinset, ordOn H T' w' α • Additive.ofMul (a w') :=
      fun α ↦ by
        simp [c, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
    have hc : ∀ α, c α ∈ unitsAt H T' S' := by
      intro α w hw
      have hterm : ∀ w' ∈ hA.toFinset,
          ordOn H T' w (ordOn H T' w' α • Additive.ofMul (a w')) =
            if w' = w then ordOn H T' w α else 0 := by
        intro w' _
        rw [map_zsmul]
        have h1 : ordOn H T' w (Additive.ofMul (a w')) = if w = w' then 1 else 0 := ha w' w hw
        rw [h1]
        by_cases hww : w' = w
        · subst hww
          simp
        · simp [hww, Ne.symm hww]
      rw [hcα, map_sub, map_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [(Set.Finite.mem_toFinset hA).2 hw, ↓reduceIte]
      exact sub_self _
    have hcB : ∀ α, (∀ w ∈ S' \ T', ordOn H T' w α = 0) → c α = α := by
      intro α hα
      rw [hcα, Finset.sum_eq_zero, sub_zero]
      intro w' hw'
      rw [hα w' ((Set.Finite.mem_toFinset hA).1 hw'), zero_smul]
    refine ⟨ψ0.comp (c.toAddMonoidHom.codRestrict (unitsAt H T' S') hc),
      AddMonoidHom.ext fun β ↦ ?_⟩
    have h1 : c.toAddMonoidHom.codRestrict (unitsAt H T' S') hc
        (Additive.ofMul (Subgroup.inclusion (smoothUnits_anti h) (Additive.toMul β))) =
        ((ofSmooth h β : smoothIn H T' S') : unitsAt H T' S') :=
      Subtype.ext (hcB _ fun w hw ↦ ordAt_eq_zero_of_mem (Additive.toMul β) hw.1)
    change ψ0 (c.toAddMonoidHom.codRestrict _ hc
      (Additive.ofMul (Subgroup.inclusion (smoothUnits_anti h) (Additive.toMul β)))) = φ β
    rw [h1, hψ0]
    rfl
  · rintro ⟨ψ, rfl⟩
    exact (extChar_eq_zero_iff _ hK hK0 _).2
      ⟨ψ.comp (unitsAt H T' S').subtype, fun _ ↦ rfl⟩

/-- **The map `Sel_Σ^{Σ′}(H) → Hom(A₀, ℤ/K)`**, `[φ] ↦ (α ↦ φ(α^K) mod K)`: the second arrow of
the sequence (14) of the source. -/
noncomputable def Sel.char {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S')
    (hS' : S'.Finite) (S : Set (HeightOneSpectrum (𝓞 H))) {K : ℕ} (hK0 : 0 < K)
    (hK : ∀ d : unitsAt H T' S', K • d ∈ smoothIn H T' S') :
    Sel H S S' →+ (unitsAt H T' S' →+ ZMod K) :=
  QuotientAddGroup.lift (divisorFunctionals H S S') (selCharHom hK) fun φ hφ ↦ by
    obtain ⟨x, -, rfl⟩ := hφ
    exact AddMonoidHom.mem_ker.2
      ((selCharHom_eq_zero_iff h hS' hK0 hK _).2 ⟨ordSum H T' x, resHom_ordSum h x⟩)

lemma Sel.char_mk {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S')
    (hS' : S'.Finite) (S : Set (HeightOneSpectrum (𝓞 H))) {K : ℕ} (hK0 : 0 < K)
    (hK : ∀ d : unitsAt H T' S', K • d ∈ smoothIn H T' S')
    (φ : Additive (smoothUnits H S') →+ ℤ) :
    Sel.char h hS' S hK0 hK (Sel.mk H S S' φ) = selCharHom hK φ := rfl

/-- **Exactness in the middle**: the image of `Sel_Σ^T(H)` in `Sel_Σ^{Σ′}(H)` is the kernel of the
map to `Hom(A₀, ℤ/K)`. -/
theorem Sel.range_restrict {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S')
    (hS' : S'.Finite) (S : Set (HeightOneSpectrum (𝓞 H))) {K : ℕ} (hK0 : 0 < K)
    (hK : ∀ d : unitsAt H T' S', K • d ∈ smoothIn H T' S') :
    (Sel.restrict h S).range = (Sel.char h hS' S hK0 hK).ker := by
  ext y
  obtain ⟨φ, rfl⟩ := Sel.mk_surjective S S' y
  rw [AddMonoidHom.mem_ker, Sel.char_mk, selCharHom_eq_zero_iff h hS' hK0 hK]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨ψ, rfl⟩ := Sel.mk_surjective S T' z
    rw [Sel.restrict_mk] at hz
    have hmem : resHom h ψ - φ ∈ divisorFunctionals H S S' := by
      refine (QuotientAddGroup.eq_zero_iff (resHom h ψ - φ)).1 ?_
      change Sel.mk H S S' (resHom h ψ - φ) = 0
      rw [map_sub, hz, sub_self]
    obtain ⟨x, -, hxφ⟩ := hmem
    refine ⟨ψ - ordSum H T' x, ?_⟩
    rw [map_sub, resHom_ordSum, hxφ]
    abel
  · rintro ⟨ψ, rfl⟩
    exact ⟨Sel.mk H S T' ψ, Sel.restrict_mk h S ψ⟩

/-- The characters in the image vanish on `B = H_{Σ′}^×`. -/
theorem Sel.char_apply_of_mem {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S')
    (hS' : S'.Finite) (S : Set (HeightOneSpectrum (𝓞 H))) {K : ℕ} (hK0 : 0 < K)
    (hK : ∀ d : unitsAt H T' S', K • d ∈ smoothIn H T' S') (y : Sel H S S')
    {d : unitsAt H T' S'} (hd : d ∈ smoothIn H T' S') : Sel.char h hS' S hK0 hK y d = 0 := by
  obtain ⟨φ, rfl⟩ := Sel.mk_surjective S S' y
  exact extChar_apply_of_mem _ hK _ hd

/-- **Surjectivity on the right**: when `H_T^×` is torsion-free, every character of `A₀` that
vanishes on `B = H_{Σ′}^×` comes from `Sel_Σ^{Σ′}(H)`. -/
theorem Sel.exists_char_eq {T' S' : Set (HeightOneSpectrum (𝓞 H))} (h : T' ⊆ S')
    (hS' : S'.Finite) (S : Set (HeightOneSpectrum (𝓞 H))) {K : ℕ} (hK0 : 0 < K)
    (hK : ∀ d : unitsAt H T' S', K • d ∈ smoothIn H T' S')
    (hT : ∀ (α : smoothUnits H T') (m : ℕ), 0 < m → α ^ m = 1 → α = 1)
    (χ : unitsAt H T' S' →+ ZMod K) (hχ : ∀ p ∈ smoothIn H T' S', χ p = 0) :
    ∃ y : Sel H S S', Sel.char h hS' S hK0 hK y = χ := by
  have : NeZero K := ⟨hK0.ne'⟩
  obtain ⟨ψ, hψ⟩ := exists_int_lift_of_torsionFree
    (ι := (MonoidHom.toAdditive (smoothUnits H T').subtype).comp (unitsAt H T' S').subtype)
    (fun a b hab ↦ Subtype.ext (Subtype.ext hab))
    (fun d m hm hmd ↦ Subtype.ext (hT _ m hm (congrArg Subtype.val hmd))) χ
  obtain ⟨φ', hφ'⟩ := exists_extChar_eq_of_lift (smoothIn H T' S') hK hK0 χ hχ ψ hψ
  refine ⟨Sel.mk H S S' (φ'.comp (ofSmooth h)), ?_⟩
  rw [Sel.char_mk]
  exact hφ'

end New.BrumerStark
