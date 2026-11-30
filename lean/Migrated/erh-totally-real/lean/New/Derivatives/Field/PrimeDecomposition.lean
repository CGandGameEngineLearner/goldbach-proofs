import Lib.ClassField.Places.ValuationSubrings
import New.Reduction.Data.FieldsAndPlaces

/-!
# Different and prime decomposition of the intrinsic CM tower `E_s = F(ζ_{q₁})`

Let `k` be a totally real number field, `F = P.F = k(√−δ)` the intrinsic CM host of `P : Parameters k`,
and `E = P.E s = F(ζ_{q₁})`. This file gives:

* `New.Parameters.placePerm`, `New.Parameters.apply_Phi_eq_Phi_placePerm`: action of `Gal(ℂ/F)`
  (or `σ : ℂ ≃+* ℂ` preserving `0 < (σ (Φ v r_E)).im`) on the infinite places of `E`.
* `New.Parameters.betaFInE`, `New.Parameters.rEInt`, `New.Parameters.HasPrimitiveRoot5040`:
  integral generators `β_F = (1 + r_F) / 2` and `r_F = 2 β_F - 1` of `𝓞 F` in `𝓞 E`.
* `New.Parameters.deltaE`, `New.Parameters.star_deltaE`, `New.Parameters.diffBound_mem_differentIdeal`,
  `New.Parameters.natAbs_discr_mul_deltaE_mem_differentIdeal`: purely imaginary different element and
  exact integer witness `|d_k| q₁ d ∈ differentIdeal ℤ (𝓞 E)`.
* `RatDifferent`: at `k = ℚ`, `P.deltaE s` generates `differentIdeal ℤ (𝓞 E)` and
  `∏ v, v (P.deltaE s) = rootDiscr E ^ numInfPlaces E`.
* `New.Parameters.natCast_notMem_sq`, `New.Parameters.intValuation_natCast_eq_exp_neg_one`,
  `New.Parameters.not_dvd_q₁_of_star_eq`, `New.Parameters.natCast_eq_neg_one_of_star_eq`:
  unramifiedness away from `q₁ d` (and locally away from `q₁` and `(δ)` via
  `natCast_notMem_sq_of_quadChar_ne_zero`) and `p ≡ -1 [MOD 2^(s+1)]` at every self-conjugate
  finite place (intrinsic `ZMod 4` parity proof).
-/

noncomputable section

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! ## Action of CM-type-preserving automorphisms of `ℂ` on `P.Φ s` -/

/-- An automorphism `σ : ℂ ≃+* ℂ` preserves the CM type `Φ` of `P.E s` if
`0 < (σ (Φ v (P.rE s))).im` at every infinite place `v : P.Φ s`. -/
def PreservesCMType (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ v : P.Φ s, 0 < (σ (Φ v (P.rE s))).im

private lemma phi_mk_comp_gal {P : Parameters k} (s : ℕ) (σ : ℂ ≃+* ℂ)
    (hσ : P.PreservesCMType s σ)
    (v : NumberField.InfinitePlace (P.E s)) (x : P.E s) :
    Φ (NumberField.InfinitePlace.mk (RingHom.comp (σ : ℂ →+* ℂ) (Φ v))) x = σ (Φ v x) :=
  RingHom.congr_fun
    (P.embOfPlace_eq_of_mk_eq s (φ := RingHom.comp (σ : ℂ →+* ℂ) (Φ v)) rfl (hσ v)).symm x

/-- If `σ : ℂ ≃+* ℂ` preserves the CM type of `P.E s`, so does `σ.symm`. -/
lemma PreservesCMType.symm {P : Parameters k} {s : ℕ} {σ : ℂ ≃+* ℂ}
    (hσ : P.PreservesCMType s σ) : P.PreservesCMType s σ.symm := by
  let f : P.Φ s → P.Φ s := fun v ↦ NumberField.InfinitePlace.mk (RingHom.comp (σ : ℂ →+* ℂ) (Φ v))
  have hf_inj : Function.Injective f := fun v₁ v₂ h ↦ by
    have hΦ : Φ v₁ = Φ v₂ := RingHom.ext fun x ↦ σ.injective <| by
      rw [← phi_mk_comp_gal s σ hσ v₁ x, ← phi_mk_comp_gal s σ hσ v₂ x]
      exact congrArg (fun u ↦ Φ u x) h
    exact Function.LeftInverse.injective mk_Φ hΦ
  intro w
  obtain ⟨v, hv⟩ := (Finite.injective_iff_surjective.1 hf_inj) w
  have h_eq : σ.symm (Φ w (P.rE s)) = Φ v (P.rE s) := by
    rw [← hv, phi_mk_comp_gal s σ hσ v (P.rE s), σ.symm_apply_apply]
  rw [h_eq]
  exact P.phi_rE_im_pos s v

/-- For any `σ : ℂ ≃+* ℂ` preserving the CM type of `P.E s` (`0 < (σ (Φ v (P.rE s))).im`), the
induced permutation of `P.Φ s`. -/
def placePerm {P : Parameters k} (s : ℕ) (σ : ℂ ≃+* ℂ)
    (hσ : P.PreservesCMType s σ) :
    Equiv.Perm (NumberField.InfinitePlace (P.E s)) where
  toFun v := NumberField.InfinitePlace.mk (RingHom.comp (σ : ℂ →+* ℂ) (Φ v))
  invFun v := NumberField.InfinitePlace.mk (RingHom.comp (σ.symm : ℂ →+* ℂ) (Φ v))
  left_inv v := by
    have h : Φ (NumberField.InfinitePlace.mk (RingHom.comp (σ.symm : ℂ →+* ℂ)
        (Φ (NumberField.InfinitePlace.mk (RingHom.comp (σ : ℂ →+* ℂ) (Φ v)))))) = Φ v :=
      RingHom.ext fun x ↦ by
        rw [phi_mk_comp_gal s σ.symm hσ.symm, phi_mk_comp_gal s σ hσ, σ.symm_apply_apply]
    exact Function.LeftInverse.injective mk_Φ h
  right_inv v := by
    have h : Φ (NumberField.InfinitePlace.mk (RingHom.comp (σ : ℂ →+* ℂ)
        (Φ (NumberField.InfinitePlace.mk (RingHom.comp (σ.symm : ℂ →+* ℂ) (Φ v)))))) = Φ v :=
      RingHom.ext fun x ↦ by
        rw [phi_mk_comp_gal s σ hσ, phi_mk_comp_gal s σ.symm hσ.symm, σ.apply_symm_apply]
    exact Function.LeftInverse.injective mk_Φ h

lemma placePerm_apply {P : Parameters k} {s : ℕ} (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ)
    (v : P.Φ s) :
    placePerm s σ hσ v = NumberField.InfinitePlace.mk (RingHom.comp (σ : ℂ →+* ℂ) (Φ v)) := rfl

lemma apply_Phi_eq_Phi_placePerm {P : Parameters k} {s : ℕ} {σ : ℂ ≃+* ℂ}
    {hσ : P.PreservesCMType s σ} (v : NumberField.InfinitePlace (P.E s)) (x : P.E s) :
    σ (Φ v x) = Φ (placePerm (P := P) s σ hσ v) x :=
  (phi_mk_comp_gal s σ hσ v x).symm

/-- Conjugating a CM-type-preserving automorphism `σ` by complex conjugation gives a
CM-type-preserving automorphism `star ∘ σ ∘ star`. -/
lemma PreservesCMType.star_conj {P : Parameters k} {s : ℕ} {σ : ℂ ≃+* ℂ}
    (hσ : P.PreservesCMType s σ) :
    P.PreservesCMType s (starRingAut * σ * starRingAut) := by
  intro v
  have h_star : star (Φ v (P.rE s)) = -Φ v (P.rE s) := by
    rw [← map_star_complex, rE, ← map_star_CM, P.star_rF, map_neg, map_neg]
  change 0 < (star (σ (star (Φ v (P.rE s))))).im
  rw [h_star, map_neg, star_neg, Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg]
  exact hσ v

/-- Conjugating `σ` by complex conjugation induces the same permutation of `P.Φ s` as `σ`. -/
lemma placePerm_star_conj {P : Parameters k} {s : ℕ} {σ : ℂ ≃+* ℂ}
    (hσ : P.PreservesCMType s σ) :
    placePerm s (starRingAut * σ * starRingAut) hσ.star_conj = placePerm s σ hσ := by
  refine Equiv.ext fun v ↦ ?_
  have h_eq : Φ (placePerm s (starRingAut * σ * starRingAut) hσ.star_conj v) =
      Φ (placePerm s σ hσ v) := RingHom.ext fun x ↦ by
    rw [← apply_Phi_eq_Phi_placePerm]
    change star (σ (star (Φ v x))) = Φ (placePerm s σ hσ v) x
    rw [← map_star_complex, apply_Phi_eq_Phi_placePerm, map_star_complex, star_star]
  exact Function.LeftInverse.injective mk_Φ h_eq

/-- Special to `ℚ`: at `k = ℚ`, `Φ v (P.rE s) = I * √d` is independent of `v : P.Φ s`. -/
lemma phi_rE_rat {P : Parameters ℚ} {s : ℕ} (v : P.Φ s) :
    Φ v (P.rE s) = Complex.I * Real.sqrt P.d := by
  rw [P.phi_rE s v, P.δ_eq_d_rat]
  have h_emb : (P.placeRow s v).embedding ((P.d : NumberField.RingOfIntegers ℚ) : ℚ) = (P.d : ℂ) := by
    rw [show ((P.d : NumberField.RingOfIntegers ℚ) : ℚ) = (P.d : ℚ) from rfl, map_natCast]
  rw [h_emb, Complex.natCast_re]

/-- Special to `ℚ`: at `k = ℚ`, every embedding `Φ v` fixes `P.F = ℚ(√-d) ⊆ ℂ`. -/
lemma phi_algebraMap_F_rat {P : Parameters ℚ} {s : ℕ} (v : P.Φ s) (x : P.F) :
    Φ v (algebraMap P.F (P.E s) x) = (x : ℂ) := by
  have h_top : Algebra.adjoin ℚ ({P.rF} : Set P.F) = ⊤ := by
    convert P.adjoin_rF_eq_top <;> exact Subsingleton.elim _ _
  have hx : x ∈ Algebra.adjoin ℚ ({P.rF} : Set P.F) := h_top.symm ▸ Algebra.mem_top
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · rintro _ rfl
    change Φ v (P.rE s) = (P.rF : ℂ)
    rw [phi_rE_rat]
    have h_emb : P.baseEmb ((P.δ : NumberField.RingOfIntegers ℚ) : ℚ) = (P.d : ℂ) := by
      rw [P.δ_eq_d_rat, show ((P.d : NumberField.RingOfIntegers ℚ) : ℚ) = (P.d : ℚ) from rfl,
        map_natCast]
    change Complex.I * Real.sqrt P.d = Complex.I * Real.sqrt (P.baseEmb (P.δ : ℚ)).re
    rw [h_emb, Complex.natCast_re]
  · intro q
    change Φ v (algebraMap P.F (P.E s) (algebraMap ℚ P.F q)) = (q : ℂ)
    rw [← IsScalarTower.algebraMap_apply ℚ P.F (P.E s)]
    simp
  · intro a b _ _ ha hb
    change Φ v (algebraMap P.F (P.E s) (a + b)) = ((a + b : P.F) : ℂ)
    simp only [map_add]; rw [ha, hb]; rfl
  · intro a b _ _ ha hb
    change Φ v (algebraMap P.F (P.E s) (a * b)) = ((a * b : P.F) : ℂ)
    simp only [map_mul]; rw [ha, hb]; rfl

/-- Special to `ℚ`: every `σ : ℂ ≃+* ℂ` has the same absolute values as a CM-type-preserving
automorphism `σ'` of `P.E s` (`0 < (σ' (Φ v (P.rE s))).im` for all `v`). -/
lemma exists_preservesCMType_norm_eq_rat (P : Parameters ℚ) (s : ℕ) (σ : ℂ ≃+* ℂ) :
    ∃ σ' : ℂ ≃+* ℂ, P.PreservesCMType s σ' ∧ ∀ z : ℂ, ‖σ z‖ = ‖σ' z‖ := by
  have h1 : (Complex.I * Real.sqrt P.d : ℂ) ^ 2 = -(P.d : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg P.d),
      neg_one_mul]
    simp
  have hsq : (σ (Complex.I * Real.sqrt P.d)) ^ 2 = (Complex.I * Real.sqrt P.d) ^ 2 := by
    rw [← map_pow, h1, map_neg, map_natCast]
  have hd_pos : 0 < Real.sqrt P.d := Real.sqrt_pos.2 (Nat.cast_pos.2 P.d_prime.pos)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hpos | hneg
  · refine ⟨σ, fun v ↦ ?_, fun _ ↦ rfl⟩
    rw [phi_rE_rat, hpos]
    simpa using hd_pos
  · refine ⟨σ.trans starRingAut, fun v ↦ ?_, fun z ↦ (norm_star (σ z)).symm⟩
    change 0 < (star (σ (Φ v (P.rE s)))).im
    rw [phi_rE_rat, hneg, star_neg, Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg]
    simpa using hd_pos

/-! ## The different of `E_s = F(ζ_{q₁})` and the purely imaginary element `deltaE` -/

section Different

open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero algebraMap

variable {P : Parameters k} {s : ℕ} {z : 𝓞 (E P s)}

/-- The chosen primitive `q₁`-th root of unity as an element of `𝓞 E_s`. -/
abbrev zetaInt (P : Parameters k) (s : ℕ) : 𝓞 (P.E s) :=
  (isPrimitiveRoot_zeta (P := P) (s := s)).toInteger

@[simp]
lemma coe_zetaInt : P.zetaInt s = P.ζ s := rfl

lemma isPrimitiveRoot_zetaInt : IsPrimitiveRoot (P.zetaInt s) (P.q₁ s) :=
  isPrimitiveRoot_zeta.toInteger_isPrimitiveRoot

/-- The intrinsic integer `β_F = (1 + r_F) / 2` of `𝓞 F`, as an element of `𝓞 E_s`. -/
abbrev betaFInE (P : Parameters k) (s : ℕ) : 𝓞 (E P s) :=
  algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.betaF

/-- Special to `ℚ`: every embedding `Φ v` maps `P.betaFInE s` to `(1 + i √d) / 2` (`quadGen P.d`). -/
lemma phi_betaFInE_rat {P : Parameters ℚ} {s : ℕ} (v : P.Φ s) :
    Φ v (P.betaFInE s : P.E s) = (1 + Complex.I * Real.sqrt P.d) / 2 := by
  have h1 : (P.betaFInE s : P.E s) = (1 + P.rE s) / 2 := by
    change algebraMap P.F (P.E s) ((1 + P.rF) / 2) = (1 + P.rE s) / 2
    simp [map_div₀, map_add, map_one, map_ofNat, rE]
  simp only [h1, map_div₀, map_add, map_one, map_ofNat, phi_rE_rat]
  rfl

/-- The integer `r_F = 2 β_F - 1` of `𝓞 F`. -/
def rFInt (P : Parameters k) : 𝓞 P.F := 2 * P.betaF - 1

@[simp]
lemma coe_rFInt : (P.rFInt : P.F) = P.rF := by
  change (2 : P.F) * ((1 + P.rF) / 2) - 1 = P.rF
  ring

/-- The integer `r_E = 2 β_F - 1 = √−δ` in `𝓞 E_s`. -/
def rEInt (P : Parameters k) (s : ℕ) : 𝓞 (E P s) :=
  algebraMap (𝓞 P.F) (𝓞 (E P s)) P.rFInt

@[simp]
lemma coe_rEInt : (P.rEInt s).val = P.rE s := by
  change algebraMap P.F (P.E s) (P.rFInt : P.F) = algebraMap P.F (P.E s) P.rF
  rw [coe_rFInt]

lemma star_rEInt : star (P.rEInt s) = -P.rEInt s :=
  RingOfIntegers.ext (by
    change (star (P.rEInt s)).val = -(P.rEInt s).val
    rw [coe_star_ringOfIntegers, coe_rEInt, rE, ← map_star_CM, P.star_rF, map_neg])

lemma galOfSubgroup_rEInt (P : Parameters k) (s : ℕ) (u : P.galSubgroup s) :
    P.galOfSubgroup s u (P.rEInt s : P.E s) = (P.rEInt s : P.E s) := by
  change P.galOfSubgroup s u (P.rEInt s).val = (P.rEInt s).val
  rw [coe_rEInt, rE, (P.galOfSubgroup s u).commutes]

/-- Two ring homomorphisms out of `P.E s` into any characteristic-zero field `R` that agree on `k`,
`P.rEInt s`, and any primitive `P.q₁ s`-th root of unity `z` are equal (host-abstract
extensionality for `ThetaProducts.lean` and `TightFrames.lean`). -/
lemma ringHom_ext_of_k_sqrt_root {R : Type*} [Field R] [CharZero R] (P : Parameters k) (s : ℕ)
    {z : P.E s} (hz : IsPrimitiveRoot z (P.q₁ s))
    {h₁ h₂ : P.E s →+* R}
    (hk : ∀ a : k, h₁ (algebraMap k (P.E s) a) = h₂ (algebraMap k (P.E s) a))
    (hsq : h₁ (P.rEInt s : P.E s) = h₂ (P.rEInt s : P.E s))
    (hz_eq : h₁ z = h₂ z) : ∀ y : P.E s, h₁ y = h₂ y := by
  have hF : ∀ c : P.F, h₁ (algebraMap P.F (P.E s) c) = h₂ (algebraMap P.F (P.E s) c) := by
    let T : Subalgebra k P.F :=
      { carrier := {c : P.F | h₁ (algebraMap P.F (P.E s) c) = h₂ (algebraMap P.F (P.E s) c)}
        mul_mem' := fun ha hb ↦ by
          change h₁ (algebraMap P.F (P.E s) (_ * _)) = h₂ (algebraMap P.F (P.E s) (_ * _))
          simp only [map_mul]; rw [ha, hb]
        one_mem' := by change h₁ (algebraMap P.F (P.E s) 1) = h₂ (algebraMap P.F (P.E s) 1); simp
        add_mem' := fun ha hb ↦ by
          change h₁ (algebraMap P.F (P.E s) (_ + _)) = h₂ (algebraMap P.F (P.E s) (_ + _))
          simp only [map_add]; rw [ha, hb]
        zero_mem' := by change h₁ (algebraMap P.F (P.E s) 0) = h₂ (algebraMap P.F (P.E s) 0); simp
        algebraMap_mem' := fun a ↦ by
          change h₁ (algebraMap P.F (P.E s) (algebraMap k P.F a)) =
            h₂ (algebraMap P.F (P.E s) (algebraMap k P.F a))
          simpa only [← IsScalarTower.algebraMap_apply k P.F (P.E s)] using hk a }
    have hle : Algebra.adjoin k ({P.rF} : Set P.F) ≤ T := by
      rw [Algebra.adjoin_le_iff]; rintro _ rfl
      change h₁ (P.rE s) = h₂ (P.rE s)
      rwa [← coe_rEInt]
    exact fun c ↦ hle (P.adjoin_rF_eq_top.symm ▸ Algebra.mem_top)
  let S : Subalgebra P.F (P.E s) :=
    { carrier := {y : P.E s | h₁ y = h₂ y}
      mul_mem' := fun ha hb ↦ by change h₁ (_ * _) = h₂ (_ * _); simp only [map_mul]; rw [ha, hb]
      one_mem' := by change h₁ 1 = h₂ 1; simp
      add_mem' := fun ha hb ↦ by change h₁ (_ + _) = h₂ (_ + _); simp only [map_add]; rw [ha, hb]
      zero_mem' := by change h₁ 0 = h₂ 0; simp
      algebraMap_mem' := hF }
  have hle : Algebra.adjoin P.F ({z} : Set (P.E s)) ≤ S := by
    rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact hz_eq
  have htop : Algebra.adjoin P.F ({z} : Set (P.E s)) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hz
  exact fun y ↦ hle (htop.symm ▸ Algebra.mem_top)

lemma star_zetaInt_pow_mul_zetaInt_pow_eq_one (c : ℕ) :
    star (P.zetaInt s) ^ c * P.zetaInt s ^ c = 1 :=
  RingOfIntegers.ext (by simp [isPrimitiveRoot_zeta.ne_zero, ne])

lemma rEInt_sq : P.rEInt s ^ 2 = -algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ := by
  apply RingOfIntegers.ext
  change (P.rEInt s).val ^ 2 = -algebraMap k (P.E s) (P.δ : k)
  rw [coe_rEInt, rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]

lemma rEInt_dvd_d : P.rEInt s ∣ (P.d : 𝓞 (P.E s)) := by
  have hδ_dvd : P.δ ∣ (P.d : 𝓞 k) :=
    Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {P.δ}))
  obtain ⟨c, hc⟩ := hδ_dvd
  refine ⟨-P.rEInt s * algebraMap (𝓞 k) (𝓞 (P.E s)) c, ?_⟩
  have h1 : (P.d : 𝓞 (P.E s)) = algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ *
      algebraMap (𝓞 k) (𝓞 (P.E s)) c := by
    have := congrArg (algebraMap (𝓞 k) (𝓞 (P.E s))) hc
    simpa [map_mul, map_natCast] using this
  rw [h1, ← neg_neg (algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ), ← rEInt_sq]
  ring

lemma star_betaFInE (P : Parameters k) (s : ℕ) : star (P.betaFInE s) = 1 - P.betaFInE s := by
  apply RingOfIntegers.ext
  have h1 := congrArg (fun x : 𝓞 P.F ↦ algebraMap P.F (P.E s) x.val) P.betaF_add_star
  simp only [map_add, map_one, coe_star_ringOfIntegers] at h1
  change (star (P.betaFInE s)).val = 1 - algebraMap P.F (P.E s) P.betaF.val
  rw [coe_star_ringOfIntegers]
  change star (algebraMap P.F (P.E s) P.betaF.val) = 1 - algebraMap P.F (P.E s) P.betaF.val
  rw [← map_star_CM]
  exact eq_sub_of_add_eq' (by simpa using h1)

lemma four_mul_betaFInE_mul_one_sub (P : Parameters k) (s : ℕ) :
    (4 : 𝓞 (P.E s)) * (P.betaFInE s * (1 - P.betaFInE s)) =
      1 + algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ := by
  apply RingOfIntegers.ext
  rw [← star_betaFInE]
  have h1 := congrArg (fun x : 𝓞 P.F ↦ algebraMap P.F (P.E s) x.val) P.four_mul_betaF_mul_star
  simp only [coe_star_ringOfIntegers, map_mul, map_add, map_one, map_ofNat] at h1
  change (4 : P.E s) * (algebraMap P.F (P.E s) P.betaF.val * (star (P.betaFInE s)).val) =
      1 + algebraMap k (P.E s) P.δ.val
  rw [coe_star_ringOfIntegers]
  change (4 : P.E s) * (algebraMap P.F (P.E s) P.betaF.val *
      star (algebraMap P.F (P.E s) P.betaF.val)) =
      1 + algebraMap k (P.E s) P.δ.val
  rw [← map_star_CM, IsScalarTower.algebraMap_apply k P.F (P.E s)]
  exact h1

/-- The field `E_s = F(ζ_{q₁})` contains a primitive root of unity of order `5040`. -/
instance : HasPrimitiveRoot5040 (P.E s) where
  exists_primitive_root := by
    have h_three : 3 ∣ towerDeg s := (dvd_pow_self 3 (Nat.succ_ne_zero _)).mul_right _
    have h_dvd : 5040 ∣ P.q₁ s := .trans (by norm_num) (mul_dvd_mul P.dvd_18480 h_three)
    exact ⟨P.ζ s ^ (P.q₁ s / 5040), isPrimitiveRoot_zeta.pow one_le (Nat.div_mul_cancel h_dvd).symm⟩

/-! ### The cyclotomic derivative `P'(ζ)` and the purely imaginary element `deltaE` -/

lemma eval_derivative_cyclotomic_dvd_q₁ (hz : IsPrimitiveRoot z (P.q₁ s)) :
    (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z ∣ P.q₁ s := by
  set f : (𝓞 (P.E s))[X] := cyclotomic (P.q₁ s) (𝓞 (P.E s))
  have h_root : f.eval z = 0 := hz.isRoot_cyclotomic one_le
  obtain ⟨Q, hQ⟩ : f ∣ X ^ P.q₁ s - 1 := cyclotomic.dvd_X_pow_sub_one _ _
  refine ⟨Q.eval z * z, ?_⟩
  calc (P.q₁ s : 𝓞 (P.E s)) = (X ^ P.q₁ s - 1 : (𝓞 (P.E s))[X]).derivative.eval z * z := by
        simp [derivative_pow, mul_assoc, pow_sub_one_mul, hz.pow_eq_one, ne]
    _ = f.derivative.eval z * (Q.eval z * z) := by simp [hQ, h_root, mul_assoc]

lemma map_differentIdeal_adjoin_eq_span (hz : IsPrimitiveRoot z (P.q₁ s)) :
    (differentIdeal ℤ (𝓞 ℚ⟮z.val⟯)).map (algebraMap (𝓞 ℚ⟮z.val⟯) (𝓞 (P.E s))) =
      span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} := by
  have hz_val : IsPrimitiveRoot z.val (P.q₁ s) := hz.map_of_injective coe_injective
  have : IsCyclotomicExtension {P.q₁ s} ℚ ℚ⟮z.val⟯ :=
    hz_val.intermediateField_adjoin_isCyclotomicExtension _
  have h_gen : IsPrimitiveRoot (AdjoinSimple.gen ℚ z.val) (P.q₁ s) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.1 hz_val
  set g : 𝓞 ℚ⟮z.val⟯ := h_gen.toInteger
  have h_cond : conductor ℤ g * differentIdeal ℤ (𝓞 ℚ⟮z.val⟯) =
      span {aeval g (minpoly ℤ g).derivative} :=
    conductor_mul_differentIdeal ℤ ℚ _ g (adjoin_primitive_root_eq_top h_gen)
  have h_minpoly : cyclotomic (P.q₁ s) ℤ = minpoly ℤ g :=
    (cyclotomic_eq_minpoly h_gen one_le).trans (minpoly_coe g)
  have h_image : algebraMap (𝓞 ℚ⟮z.val⟯) (𝓞 (P.E s)) g = z := rfl
  rw [conductor_eq_top_of_adjoin_eq_top (Rat.adjoin_singleton_eq_top h_gen), top_mul] at h_cond
  rw [h_cond, ← h_minpoly, map_span, Set.image_singleton, ← aeval_algebraMap_apply, h_image,
    ← eval_map_algebraMap, ← derivative_map, map_cyclotomic]

/-- The value at `ζ` of the derivative of the `q₁`-th cyclotomic polynomial in `𝓞 E_s`. -/
abbrev relDifferentGen (P : Parameters k) (s : ℕ) : 𝓞 (P.E s) :=
  (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval (P.zetaInt s)

lemma relDifferentGen_dvd_q₁ : P.relDifferentGen s ∣ P.q₁ s :=
  eval_derivative_cyclotomic_dvd_q₁ isPrimitiveRoot_zetaInt

@[simp↓]
lemma relDifferentGen_ne_zero (P : Parameters k) (s : ℕ) : (relDifferentGen P s).val ≠ 0 :=
  coe_ne_zero_iff.2 (ne_zero_of_dvd_ne_zero (Nat.cast_ne_zero.2 (ne _)) relDifferentGen_dvd_q₁)

lemma relDifferentGen_eq_prod_sub [DecidableEq (𝓞 (P.E s))] :
    P.relDifferentGen s =
      ∏ a ∈ (primitiveRoots (P.q₁ s) (𝓞 (P.E s))).erase (P.zetaInt s), (P.zetaInt s - a) := by
  rw [relDifferentGen, cyclotomic_eq_prod_X_sub_primitiveRoots isPrimitiveRoot_zetaInt,
    ← mul_prod_erase _ _ ((mem_primitiveRoots (pos _)).2 isPrimitiveRoot_zetaInt)]
  simp [eval_prod]

lemma exists_unit_mul_zetaInt_sub_real {a : 𝓞 (P.E s)} (ha : IsPrimitiveRoot a (P.q₁ s)) :
    ∃ u : 𝓞 (P.E s), star u * u = 1 ∧ star (u * (P.zetaInt s - a)) = u * (P.zetaInt s - a) := by
  obtain ⟨l, -, hl, rfl⟩ := isPrimitiveRoot_zetaInt.isPrimitiveRoot_iff.1 ha
  obtain ⟨e, rfl⟩ : Odd l :=
    (hl.of_dvd_right ((dvd_pow_self 2 s.succ_ne_zero).trans two_pow_dvd_q₁)).odd_of_right
  obtain ⟨i, hi_sq, hi_star⟩ : ∃ i : 𝓞 (P.E s), i * i = -1 ∧ star i = -i :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one
  set ξ : 𝓞 (P.E s) := P.zetaInt s
  have h_unit (n : ℕ) : star ξ ^ n * ξ ^ n = 1 := star_zetaInt_pow_mul_zetaInt_pow_eq_one n
  have h_factor : star ξ ^ (e + 1) * (ξ - ξ ^ (2 * e + 1)) = star ξ ^ e - ξ ^ e := by
    linear_combination star ξ ^ e * h_unit 1 - ξ ^ e * h_unit (e + 1)
  refine ⟨i * star ξ ^ (e + 1), ?_, ?_⟩
  · rw [star_mul', hi_star, star_pow, star_star]
    linear_combination -(star ξ ^ (e + 1) * ξ ^ (e + 1)) * hi_sq + h_unit (e + 1)
  · rw [mul_assoc, h_factor, star_mul', hi_star, star_sub, star_pow, star_pow, star_star]
    ring

lemma exists_unit_mul_relDifferentGen_real :
    ∃ c : 𝓞 (P.E s), star c * c = 1 ∧ star (c * P.relDifferentGen s) = c * P.relDifferentGen s := by
  classical
  set S : Finset (𝓞 (P.E s)) := (primitiveRoots (P.q₁ s) (𝓞 (P.E s))).erase (P.zetaInt s)
  have h_factor : ∀ a ∈ S, ∃ u : 𝓞 (P.E s), star u * u = 1 ∧
      star (u * (P.zetaInt s - a)) = u * (P.zetaInt s - a) := fun a ha ↦
    exists_unit_mul_zetaInt_sub_real (isPrimitiveRoot_of_mem_primitiveRoots (mem_of_mem_erase ha))
  choose! u hu hu_real using h_factor
  refine ⟨∏ a ∈ S, u a, ?_, ?_⟩
  · rw [star_prod, ← prod_mul_distrib, prod_eq_one hu]
  · rw [relDifferentGen_eq_prod_sub, ← prod_mul_distrib, star_prod, prod_congr rfl hu_real]

def differentGenPhase (P : Parameters k) (s : ℕ) : 𝓞 (P.E s) :=
  (exists_unit_mul_relDifferentGen_real (P := P) (s := s)).choose

lemma star_differentGenPhase_mul_self : star (P.differentGenPhase s) * P.differentGenPhase s = 1 :=
  exists_unit_mul_relDifferentGen_real.choose_spec.1

lemma star_differentGenPhase_mul_relDifferentGen :
    star (P.differentGenPhase s * P.relDifferentGen s) = P.differentGenPhase s * P.relDifferentGen
      s :=
  exists_unit_mul_relDifferentGen_real.choose_spec.2

lemma isUnit_differentGenPhase : IsUnit (P.differentGenPhase s) :=
  .of_mul_eq_one_right _ star_differentGenPhase_mul_self

/-- The purely imaginary integer `c * relDifferentGen * r_E` of `𝓞 E_s`. It satisfies
`|d_k| * deltaE ∈ differentIdeal ℤ (𝓞 E_s)` for every totally real `k`, and generates
`differentIdeal ℤ (𝓞 E_s)` when `k = ℚ`. -/
def deltaE (P : Parameters k) (s : ℕ) : 𝓞 (P.E s) :=
  P.differentGenPhase s * (P.relDifferentGen s * P.rEInt s)

lemma deltaE_def : P.deltaE s = P.differentGenPhase s * (P.relDifferentGen s * P.rEInt s) := rfl

lemma star_deltaE : star (P.deltaE s) = -P.deltaE s := by
  rw [deltaE_def, ← mul_assoc, star_mul', star_differentGenPhase_mul_relDifferentGen,
    star_rEInt, mul_neg]

lemma deltaE_ne_zero : (P.deltaE s : 𝓞 (P.E s)) ≠ 0 := by
  have h1 : P.differentGenPhase s ≠ 0 := isUnit_differentGenPhase.ne_zero
  have h2 : P.relDifferentGen s ≠ 0 := coe_ne_zero_iff.1 (P.relDifferentGen_ne_zero s)
  have h3 : P.rEInt s ≠ 0 := by
    intro h0
    have h1 := coe_rEInt (P := P) (s := s)
    rw [h0] at h1
    exact P.rF_ne_zero ((algebraMap P.F (P.E s)).injective (by simpa [rE] using h1.symm))
  exact mul_ne_zero h1 (mul_ne_zero h2 h3)

lemma norm_Φ_differentGenPhase (v : P.Φ s) : ‖Φ v (P.differentGenPhase s).val‖ = 1 := by
  have h_sq : ‖Φ v (P.differentGenPhase s).val‖ ^ 2 = 1 := by
    simpa [sq] using congrArg (fun x : 𝓞 (P.E s) ↦ ‖Φ v x.val‖) star_differentGenPhase_mul_self
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h_sq

/-- At every infinite place `v` of `E_s = F(ζ_{q₁})`,
`|deltaE|_v = |relDifferentGen|_v * √(ς_v(δ))` (per-place!). -/
lemma infinitePlace_apply_deltaE (v : P.Φ s) :
    v (P.deltaE s).val =
      v (P.relDifferentGen s).val * Real.sqrt ((P.placeRow s v).embedding (P.δ : k)).re := by
  have apply_eq_norm (x : P.E s) : v x = ‖Φ v x‖ := by rw [← apply, mk_Φ]
  have h_sqrt : ‖Φ v (P.rEInt s).val‖ = Real.sqrt ((P.placeRow s v).embedding (P.δ : k)).re := by
    rw [coe_rEInt, P.phi_rE s v, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp only [apply_eq_norm, deltaE_def, map_mul, norm_mul, norm_Φ_differentGenPhase, h_sqrt,
    one_mul]

/-! ### General different witnesses over any totally real base field `k` -/

private lemma aeval_derivative_mem_differentIdeal' (K L A : Type*) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [CommRing A] [IsDedekindDomain A]
    [Algebra A K] [IsFractionRing A K] [Algebra A (𝓞 L)] [Module.IsTorsionFree A (𝓞 L)]
    [Module.Finite A (𝓞 L)] [CharZero A] [Algebra A L] [IsScalarTower A K L]
    [IsScalarTower A (𝓞 L) L] {x : 𝓞 L} (hx : K[(x : L)] = ⊤) (f : A[X]) (hf : aeval x f = 0) :
    aeval x f.derivative ∈ differentIdeal A (𝓞 L) := by
  obtain ⟨g, rfl⟩ : minpoly A x ∣ f := minpoly.isIntegrallyClosed_dvd (.of_finite A x) hf
  have h_deriv : aeval x (minpoly A x * g).derivative =
      aeval x (minpoly A x).derivative * aeval x g := by
    rw [derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  have h_mul_dvd : conductor A x * differentIdeal A (𝓞 L) ∣ span {aeval x (minpoly A x * g).derivative} := by
    rw [conductor_mul_differentIdeal A K L x hx, h_deriv, ← span_singleton_mul_span_singleton]
    exact dvd_mul_right _ _
  exact Ideal.le_of_dvd ((dvd_mul_left _ _).trans h_mul_dvd) (Ideal.subset_span rfl)

private lemma natAbs_discr_mem_differentIdeal (K : Type*) [Field K] [NumberField K] :
    ((NumberField.discr K).natAbs : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K) := by
  have h_norm : (differentIdeal ℤ (𝓞 K)).absNorm = (NumberField.discr K).natAbs :=
    NumberField.absNorm_differentIdeal K (𝓞 K)
  rw [← h_norm, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, Ideal.absNorm_apply,
    Submodule.cardQuot_apply, ← nsmul_one]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_natCard _)

/-- In the intrinsic CM host `F = k(√−δ)`, the relative different `differentIdeal (𝓞 k) (𝓞 F)` is
generated by `r_F = 2 β_F - 1`, and `𝓞 F = (𝓞 k)[β_F]` is monogenic over `𝓞 k` (unconditionally
for every totally real `k`). -/
lemma differentIdeal_F_eq_span_rFInt_and_adjoin_betaF (P : Parameters k) :
    differentIdeal (𝓞 k) (𝓞 P.F) = span {P.rFInt} ∧ (𝓞 k)[P.betaF] = ⊤ := by
  have h_gen : k[(P.betaF : P.F)] = ⊤ := by
    rw [Algebra.eq_top_iff]
    intro x
    have hx : x ∈ Algebra.adjoin k ({P.rF} : Set P.F) := P.adjoin_rF_eq_top ▸ Algebra.mem_top
    have hr_mem : P.rF ∈ k[(P.betaF : P.F)] := by
      have h1 : P.rF = (2 : P.F) * (P.betaF : P.F) - 1 := by
        change P.rF = 2 * ((1 + P.rF) / 2) - 1; ring
      rw [h1]
      exact sub_mem (mul_mem (ofNat_mem _ 2) (Algebra.subset_adjoin rfl)) (one_mem _)
    have hle : Algebra.adjoin k ({P.rF} : Set P.F) ≤ k[(P.betaF : P.F)] := by
      rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact hr_mem
    exact hle hx
  obtain ⟨c, hc⟩ := P.four_dvd_one_add_δ
  let f : (𝓞 k)[X] := X ^ 2 - X + C c
  have hf : aeval P.betaF f = 0 := by
    apply RingOfIntegers.ext
    simp only [f, map_add, map_sub, map_pow, aeval_X, aeval_C]
    change ((1 + P.rF) / 2) ^ 2 - (1 + P.rF) / 2 + algebraMap (𝓞 k) P.F c = 0
    have hcF : algebraMap (𝓞 k) P.F c = (1 + algebraMap k P.F (P.δ : k)) / 4 := by
      have h1 : (4 : P.F) * algebraMap (𝓞 k) P.F c = 1 + algebraMap k P.F (P.δ : k) := by
        have h2 := congrArg (algebraMap (𝓞 k) P.F) hc
        simp only [map_add, map_one, map_mul, map_ofNat] at h2
        exact h2.symm
      rw [eq_div_iff (by norm_num : (4 : P.F) ≠ 0), mul_comm]; exact h1
    rw [hcF]
    calc ((1 + P.rF) / 2) ^ 2 - (1 + P.rF) / 2 + (1 + algebraMap k P.F (P.δ : k)) / 4
        = (P.rF ^ 2 + algebraMap k P.F (P.δ : k)) / 4 := by ring
      _ = 0 := by rw [P.rF_sq, neg_add_cancel, zero_div]
  have hderiv : aeval P.betaF f.derivative = P.rFInt := by
    have h_d : f.derivative = C 2 * X - 1 := by
      simp [f, derivative_add, derivative_sub, derivative_pow, derivative_X]
    rw [h_d]
    simp [rFInt, map_ofNat]
  have h_rF_sq : P.rFInt ^ 2 = -algebraMap (𝓞 k) (𝓞 P.F) P.δ := by
    apply RingOfIntegers.ext
    change (P.rFInt : P.F) ^ 2 = -algebraMap k P.F (P.δ : k)
    rw [coe_rFInt, P.rF_sq]
  have h_sq_eq : span {P.rFInt} ^ 2 = (span {P.δ}).map (algebraMap (𝓞 k) (𝓞 P.F)) := by
    rw [Ideal.span_singleton_pow, h_rF_sq, Ideal.span_singleton_neg, Ideal.map_span,
      Set.image_singleton]
  have h_dvd : span {P.rFInt} ∣ differentIdeal (𝓞 k) (𝓞 P.F) := by
    have : (span {P.δ} : Ideal (𝓞 k)).IsMaximal := P.isPrime_span_δ.1.isMaximal P.isPrime_span_δ.2.1
    simpa using pow_sub_one_dvd_differentIdeal (𝓞 k) (span {P.rFInt}) 2 P.isPrime_span_δ.2.1 h_sq_eq.dvd
  exact differentIdeal_eq_span_of_dvd k h_gen f hf hderiv h_dvd

lemma differentIdeal_F_eq_span_rFInt (P : Parameters k) :
    differentIdeal (𝓞 k) (𝓞 P.F) = span {P.rFInt} :=
  (P.differentIdeal_F_eq_span_rFInt_and_adjoin_betaF).1

/-- In the intrinsic CM host `F = k(√−δ)`, `r_F = 2 β_F - 1` lies in `differentIdeal (𝓞 k) (𝓞 F)`. -/
lemma rFInt_mem_differentIdeal :
    P.rFInt ∈ differentIdeal (𝓞 k) (𝓞 P.F) := by
  rw [P.differentIdeal_F_eq_span_rFInt]
  exact Ideal.subset_span rfl

/-- The extension of `differentIdeal (𝓞 k) (𝓞 P.F)` to `𝓞 E_s` is `span {P.rEInt s}`. -/
lemma map_differentIdeal_F_eq_span_rEInt :
    (differentIdeal (𝓞 k) (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))) = span {P.rEInt s} := by
  rw [P.differentIdeal_F_eq_span_rFInt, map_span, Set.image_singleton, rEInt]

/-- For every totally real base field `k`, `|d_k| * P.deltaE s` lies in `differentIdeal ℤ (𝓞 E_s)`. -/
lemma natAbs_discr_mul_deltaE_mem_differentIdeal :
    ((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.deltaE s ∈ differentIdeal ℤ (𝓞 (P.E s)) := by
  have h1 : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) ∈
      (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s))) := by
    simpa using Ideal.mem_map_of_mem (algebraMap (𝓞 k) (𝓞 (P.E s)))
      (natAbs_discr_mem_differentIdeal k)
  have h2 : P.rEInt s ∈
      (differentIdeal (𝓞 k) (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))) :=
    Ideal.mem_map_of_mem _ rFInt_mem_differentIdeal
  have h3 : P.relDifferentGen s ∈ differentIdeal (𝓞 P.F) (𝓞 (P.E s)) := by
    have h_gen : P.F[(P.zetaInt s : P.E s)] = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top isPrimitiveRoot_zeta
    have hf : aeval (P.zetaInt s) (cyclotomic (P.q₁ s) (𝓞 P.F)) = 0 := by
      rw [← eval_map_algebraMap, map_cyclotomic]
      exact isPrimitiveRoot_zetaInt.isRoot_cyclotomic one_le
    have hderiv : aeval (P.zetaInt s) (cyclotomic (P.q₁ s) (𝓞 P.F)).derivative =
        P.relDifferentGen s := by
      rw [← eval_map_algebraMap, ← derivative_map, map_cyclotomic]
    rw [← hderiv]
    exact aeval_derivative_mem_differentIdeal' P.F (P.E s) (𝓞 P.F) h_gen _ hf
  have h_tower : differentIdeal ℤ (𝓞 (P.E s)) =
      (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s))) *
        (differentIdeal (𝓞 k) (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))) *
        differentIdeal (𝓞 P.F) (𝓞 (P.E s)) := by
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.F) (𝓞 (P.E s)),
      differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 k) (𝓞 P.F),
      Ideal.map_mul, Ideal.map_map, ← IsScalarTower.algebraMap_eq (𝓞 k) (𝓞 P.F) (𝓞 (P.E s)),
      mul_comm (differentIdeal (𝓞 P.F) (𝓞 (P.E s))),
      mul_comm ((differentIdeal (𝓞 k) (𝓞 P.F)).map _)]
  rw [h_tower, deltaE_def]
  have h_prod : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.rEInt s *
      P.relDifferentGen s ∈
      (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s))) *
        (differentIdeal (𝓞 k) (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))) *
        differentIdeal (𝓞 P.F) (𝓞 (P.E s)) :=
    Ideal.mul_mem_mul (Ideal.mul_mem_mul h1 h2) h3
  have h_eq : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) *
      (P.differentGenPhase s * (P.relDifferentGen s * P.rEInt s)) =
      P.differentGenPhase s *
        (((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.rEInt s * P.relDifferentGen s) := by ring
  rw [h_eq]
  exact Ideal.mul_mem_left _ _ h_prod

/-- The integer witness `P.diffBound s = |d_k| * q₁ * d` lies in `differentIdeal ℤ (𝓞 E_s)`. -/
lemma diffBound_mem_differentIdeal :
    ((P.diffBound s : ℕ) : 𝓞 (P.E s)) ∈ differentIdeal ℤ (𝓞 (P.E s)) := by
  have h_mem : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) *
      (P.relDifferentGen s * P.rEInt s) ∈ differentIdeal ℤ (𝓞 (P.E s)) := by
    have h_u := star_differentGenPhase_mul_self (P := P) (s := s)
    have h_eq : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) *
        (P.relDifferentGen s * P.rEInt s) =
        star (P.differentGenPhase s) *
          (((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.deltaE s) := by
      rw [deltaE_def]
      calc ((NumberField.discr k).natAbs : 𝓞 (P.E s)) * (P.relDifferentGen s * P.rEInt s)
          = 1 * (((NumberField.discr k).natAbs : 𝓞 (P.E s)) *
              (P.relDifferentGen s * P.rEInt s)) := (one_mul _).symm
        _ = (star (P.differentGenPhase s) * P.differentGenPhase s) *
              (((NumberField.discr k).natAbs : 𝓞 (P.E s)) *
                (P.relDifferentGen s * P.rEInt s)) := by rw [h_u]
        _ = _ := by ring
    rw [h_eq]
    exact Ideal.mul_mem_left _ _ natAbs_discr_mul_deltaE_mem_differentIdeal
  have h_dvd : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) *
      (P.relDifferentGen s * P.rEInt s) ∣ ((P.diffBound s : ℕ) : 𝓞 (P.E s)) := by
    rw [diffBound, Nat.cast_mul, Nat.cast_mul]
    exact mul_dvd_mul_left _ (mul_dvd_mul relDifferentGen_dvd_q₁ rEInt_dvd_d)
  obtain ⟨c, hc⟩ := h_dvd
  rw [hc]
  exact Ideal.mul_mem_right c _ h_mem

/-! ### Monogenic different at `k = ℚ` -/

section RatDifferent

variable {P : Parameters ℚ} {z : 𝓞 (E P s)}

/-- Special to `ℚ`: since `differentIdeal ℤ (𝓞 ℚ) = ⊤`, the relative different
`differentIdeal (𝓞 ℚ) (𝓞 P.F) = span {P.rFInt}` identifies with `differentIdeal ℤ (𝓞 P.F)`. -/
lemma differentIdeal_F_eq_span_rFInt_rat (P : Parameters ℚ) :
    differentIdeal ℤ (𝓞 P.F) = span {P.rFInt} := by
  have h_rat : differentIdeal ℤ (𝓞 ℚ) = ⊤ := by
    rw [← Ideal.absNorm_eq_one_iff, NumberField.absNorm_differentIdeal ℚ (𝓞 ℚ),
      NumberField.discr_rat]
    rfl
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 ℚ) (𝓞 P.F),
    h_rat, Ideal.map_top, Ideal.mul_top]
  convert P.differentIdeal_F_eq_span_rFInt using 1
  congr 1
  · apply Algebra.algebra_ext
    intro x
    have hx : x = ((Rat.ringOfIntegersEquiv x : ℤ) : 𝓞 ℚ) := by
      apply Rat.ringOfIntegersEquiv.injective
      simp
    rw [hx, map_intCast, map_intCast]
  · exact proof_irrel_heq _ _

lemma span_derivative_cyclotomic_dvd_differentIdeal (hz : IsPrimitiveRoot z (P.q₁ s)) :
    span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} ∣
      differentIdeal (𝓞 P.F) (𝓞 (P.E s)) := by
  have h_coprime :
      IsCoprime (P.rEInt s) ((cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z) :=
    (P.coprime_q₁_d s).symm.cast.mono rEInt_dvd_d (eval_derivative_cyclotomic_dvd_q₁ hz)
  have h_mapF : (differentIdeal ℤ (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))) = span {P.rEInt s} := by
    rw [differentIdeal_F_eq_span_rFInt_rat, map_span, Set.image_singleton, rEInt]
  have h_coprime_different :
      IsCoprime ((differentIdeal ℤ (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))))
        ((differentIdeal ℤ (𝓞 ℚ⟮z.val⟯)).map (algebraMap (𝓞 ℚ⟮z.val⟯) (𝓞 (P.E s)))) := by
    rwa [h_mapF, map_differentIdeal_adjoin_eq_span hz, isCoprime_span_singleton_iff]
  rw [← map_differentIdeal_adjoin_eq_span hz]
  exact IsDedekindDomain.map_differentIdeal_dvd_differentIdeal ℤ (𝓞 (P.E s)) (𝓞 P.F)
    (𝓞 ℚ⟮z.val⟯) h_coprime_different

lemma differentIdeal_eq_span_and_adjoin_eq_top (hz : IsPrimitiveRoot z (P.q₁ s)) :
    differentIdeal (𝓞 P.F) (𝓞 (P.E s)) =
      span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} ∧
    (𝓞 P.F)[z] = ⊤ := by
  have hz_val : IsPrimitiveRoot z.val (P.q₁ s) := hz.map_of_injective coe_injective
  have h_gen : P.F[z.val] = ⊤ := IsCyclotomicExtension.adjoin_primitive_root_eq_top hz_val
  have h_root : aeval z (cyclotomic (P.q₁ s) (𝓞 P.F)) = 0 := by
    rw [← eval_map_algebraMap, map_cyclotomic]
    exact hz.isRoot_cyclotomic one_le
  have h_deriv : aeval z (cyclotomic (P.q₁ s) (𝓞 P.F)).derivative =
      (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z := by
    rw [← eval_map_algebraMap, ← derivative_map, map_cyclotomic]
  exact differentIdeal_eq_span_of_dvd P.F h_gen _ h_root h_deriv
    (span_derivative_cyclotomic_dvd_differentIdeal hz)

lemma differentIdeal_eq_span_derivative_cyclotomic (hz : IsPrimitiveRoot z (P.q₁ s)) :
    differentIdeal (𝓞 P.F) (𝓞 (P.E s)) =
      span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} :=
  (differentIdeal_eq_span_and_adjoin_eq_top hz).1

lemma relDifferent_spec (hz : IsPrimitiveRoot z (P.q₁ s)) :
    (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z ∣ P.q₁ s ∧
      differentIdeal (𝓞 P.F) (𝓞 (P.E s)) =
        span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} ∧
      (𝓞 P.F)[z] = ⊤ :=
  ⟨eval_derivative_cyclotomic_dvd_q₁ hz, differentIdeal_eq_span_and_adjoin_eq_top hz⟩

lemma differentIdeal_eq_span_relDifferentGen :
    differentIdeal (𝓞 P.F) (𝓞 (P.E s)) = span {P.relDifferentGen s} :=
  differentIdeal_eq_span_derivative_cyclotomic isPrimitiveRoot_zetaInt

lemma differentIdeal_eq_span_deltaE : differentIdeal ℤ (𝓞 (P.E s)) = span {P.deltaE s} := by
  have h_mapF : (differentIdeal ℤ (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))) = span {P.rEInt s} := by
    rw [differentIdeal_F_eq_span_rFInt_rat, map_span, Set.image_singleton, rEInt]
  rw [deltaE_def, span_singleton_mul_left_unit isUnit_differentGenPhase,
    differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.F),
    differentIdeal_eq_span_relDifferentGen, h_mapF, span_singleton_mul_span_singleton]

lemma prod_deltaE_eq_rootDiscr_pow :
    ∏ v : P.Φ s, v (P.deltaE s).val = rootDiscr (P.E s) ^ Core.numInfPlaces (P.E s) := by
  have h_absNorm : absNorm (span {P.deltaE s}) = (discr (P.E s)).natAbs := by
    rw [← differentIdeal_eq_span_deltaE, absNorm_differentIdeal (P.E s)]
  rw [← sq_eq_sq₀ (prod_nonneg fun v _ ↦ apply_nonneg v _) (pow_pos (rootDiscr_pos _) _).le]
  calc (∏ v : P.Φ s, v (P.deltaE s).val) ^ 2 = |(norm ℚ (P.deltaE s).val : ℝ)| := by
        simpa [prod_pow] using prod_eq_abs_norm (P.deltaE s).val
    _ = |(discr (P.E s) : ℝ)| := by
        simpa [← coe_norm_int] using congrArg (Nat.cast : ℕ → ℝ) h_absNorm
    _ = (rootDiscr (P.E s) ^ Core.numInfPlaces (P.E s)) ^ 2 := by rw [abs_discr_eq_rootDiscr_pow]

end RatDifferent

end Different

/-! ## Decomposition of rational primes in `E_s = F(ζ_{q₁})` -/

section Decomposition

open NumberField IsDedekindDomain HeightOneSpectrum Ideal Quotient FiniteField Algebra CharP ZMod
  NeZero Polynomial

attribute [local instance] Quotient.field ZMod.algebra

variable {P : Parameters k} {s p : ℕ}

lemma ne_two_of_not_dvd_q₁ (hp_not_dvd : ¬p ∣ P.q₁ s) : p ≠ 2 := by
  rintro rfl
  exact hp_not_dvd ((dvd_pow_self 2 s.succ_ne_zero).trans two_pow_dvd_q₁)

variable [hp : Fact p.Prime] {w : FinPlace (P.E s)}

lemma isCoprime_q₀_of_not_dvd (hp_not_dvd : ¬p ∣ P.q₁ s) : IsCoprime (p : ℤ) P.q₀ :=
  Nat.isCoprime_iff_coprime.2 <| hp.out.coprime_iff_not_dvd.2 fun h_dvd ↦
    hp_not_dvd (h_dvd.mul_right (towerDeg s))

lemma not_dvd_diffBound_of_not_dvd_q₁_mul_d (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    ¬p ∣ P.diffBound s := by
  obtain ⟨hp_not_dvd_q₁, -⟩ : ¬p ∣ P.q₁ s ∧ ¬p ∣ P.d := by
    rwa [hp.out.dvd_mul, not_or] at hp_not_dvd
  rw [diffBound]
  refine hp.out.not_dvd_mul (fun h_discr ↦ ?_) hp_not_dvd
  have h_rad : p ∣ discrRad k := (prime_dvd_discrRad_iff k hp.out).2 (Int.ofNat_dvd_left.2 h_discr)
  exact hp_not_dvd_q₁ ((h_rad.trans P.discrRad_dvd_q₀).mul_right (towerDeg s))

/-- Every prime `p ∤ q₁ d` is unramified in `E_s = F(ζ_{q₁})`. -/
lemma natCast_notMem_sq (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    (p : 𝓞 (P.E s)) ∉ w.asIdeal ^ 2 := by
  refine fun h_sq ↦ not_dvd_diffBound_of_not_dvd_q₁_mul_d hp_not_dvd
    ((w.natCast_mem_iff_dvd hp_mem).1 ?_)
  exact le_of_dvd (dvd_differentIdeal_of_mem_sq h_sq) diffBound_mem_differentIdeal

lemma intValuation_natCast_eq_exp_neg_one (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    w.intValuation p = WithZero.exp (-1) := by
  have mult : multiplicity w.asIdeal (span {(p : 𝓞 (P.E s))}) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by simpa using hp_mem)
      (by simpa using natCast_notMem_sq hp_mem hp_not_dvd)
  simp [intValuation_eq_exp_neg_multiplicity, ne, mult]

lemma betaFInE_mul_star_notMem_of_star_eq (h_star : star w = w) :
    P.betaFInE s * star (P.betaFInE s) ∉ w.asIdeal := by
  intro h_norm
  have h_iff : star (P.betaFInE s) ∈ w.asIdeal ↔ P.betaFInE s ∈ w.asIdeal := by
    rw [← mem_star_place, h_star]
  have h_mem : P.betaFInE s ∈ w.asIdeal := by simpa [h_iff] using w.isPrime.mem_or_mem h_norm
  exact w.isPrime.one_notMem (by simpa [star_betaFInE] using add_mem (h_iff.2 h_mem) h_mem)

/-- For every prime `p ∣ P.q₁ s`, `p` divides `P.betaFInE s * (1 - P.betaFInE s)` in `𝓞 (P.E s)`
(unconditionally for every totally real `k`, from `8 ∣ 1 + δ` and `p ∣ 1 + δ`). -/
lemma dvd_betaFInE_mul_one_sub_of_dvd_q₁ (P : Parameters k) {s p : ℕ} (hp : p.Prime)
    (h_dvd : p ∣ P.q₁ s) :
    (p : 𝓞 (P.E s)) ∣ P.betaFInE s * (1 - P.betaFInE s) := by
  obtain ⟨c, hc⟩ := P.four_dvd_one_add_δ
  have h4 : (4 : 𝓞 (P.E s)) * (P.betaFInE s * (1 - P.betaFInE s)) =
      (4 : 𝓞 (P.E s)) * algebraMap (𝓞 k) (𝓞 (P.E s)) c := by
    rw [four_mul_betaFInE_mul_one_sub]
    have := congrArg (algebraMap (𝓞 k) (𝓞 (P.E s))) hc
    simpa [map_add, map_one, map_mul, map_ofNat] using this
  have h_eq : P.betaFInE s * (1 - P.betaFInE s) = algebraMap (𝓞 k) (𝓞 (P.E s)) c :=
    mul_left_cancel₀ (by norm_num : (4 : 𝓞 (P.E s)) ≠ 0) h4
  rw [h_eq]
  rcases hp.eq_two_or_odd' with rfl | h_odd
  · obtain ⟨c', hc'⟩ := P.eight_dvd_δ_add_one
    have h4c : (4 : 𝓞 k) * c = 4 * (2 * c') := by
      calc (4 : 𝓞 k) * c = 1 + P.δ := hc.symm
        _ = P.δ + 1 := add_comm _ _
        _ = 8 * c' := hc'
        _ = 4 * (2 * c') := by ring
    have hc_eq : c = 2 * c' := mul_left_cancel₀ (by norm_num : (4 : 𝓞 k) ≠ 0) h4c
    rw [hc_eq, map_mul, map_ofNat]
    exact dvd_mul_right _ _
  · obtain ⟨d', hd'⟩ := P.dvd_δ_add_one_of_dvd_q₁ hp h_dvd
    have h_p_dvd_4c : (p : 𝓞 k) ∣ 4 * c := by
      rw [← hc, add_comm]; exact ⟨d', hd'⟩
    have hp_ne_two : p ≠ 2 := by have := Nat.odd_iff.1 h_odd; omega
    obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) 4 :=
      Nat.isCoprime_iff_coprime.2 ((hp.coprime_iff_not_dvd.2 fun h2 ↦
        hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)).pow_right 2)
    obtain ⟨e', he'⟩ := h_p_dvd_4c
    have h_p_dvd_c : (p : 𝓞 k) ∣ c := by
      refine ⟨(u : 𝓞 k) * c + (v : 𝓞 k) * e', ?_⟩
      have huv' : (u : 𝓞 k) * (p : 𝓞 k) + (v : 𝓞 k) * 4 = 1 := by exact_mod_cast huv
      calc c = ((u : 𝓞 k) * (p : 𝓞 k) + (v : 𝓞 k) * 4) * c := by rw [huv', one_mul]
        _ = (u : 𝓞 k) * (p : 𝓞 k) * c + (v : 𝓞 k) * (4 * c) := by ring
        _ = (u : 𝓞 k) * (p : 𝓞 k) * c + (v : 𝓞 k) * ((p : 𝓞 k) * e') := by rw [he']
        _ = (p : 𝓞 k) * ((u : 𝓞 k) * c + (v : 𝓞 k) * e') := by ring
    obtain ⟨t, ht⟩ := h_p_dvd_c
    rw [ht, map_mul, map_natCast]
    exact dvd_mul_right _ _

/-- A prime `p` below a self-conjugate finite place of `E_s = F(ζ_{q₁})` does not divide `q₁`
(`erh-32` C1, unconditionally for every totally real `k`). -/
lemma not_dvd_q₁_of_star_eq (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_star : star w = w) :
    ¬p ∣ P.q₁ s := by
  intro h_dvd
  apply betaFInE_mul_star_notMem_of_star_eq h_star
  rw [star_betaFInE]
  obtain ⟨t, ht⟩ := P.dvd_betaFInE_mul_one_sub_of_dvd_q₁ hp.out h_dvd
  rw [ht]
  exact Ideal.mul_mem_right _ _ hp_mem

/-- For any self-conjugate finite place `w` of `E_s = F(ζ_{q₁})` above `p`, we have
`p ≡ -1 [MOD 2 ^ (s + 1)]` (pure intrinsic `ZMod 4` parity proof). -/
lemma natCast_eq_neg_one_of_star_eq (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_star : star w = w) :
    (p : ZMod (2 ^ (s + 1))) = -1 := by
  have : CharP (𝓞 (P.E s) ⧸ w.asIdeal) p := w.charP_quotient hp_mem
  have hp_not_dvd_q₁ : ¬p ∣ P.q₁ s := not_dvd_q₁_of_star_eq hp_mem h_star
  let π : 𝓞 (P.E s) →+* 𝓞 (P.E s) ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal
  have le_comap : w.asIdeal ≤ w.asIdeal.comap (starRingAut : 𝓞 (P.E s) ≃+* 𝓞 (P.E s)) := by
    intro x hx
    change star x ∈ w.asIdeal
    rw [← mem_star_place, h_star]
    exact hx
  let induced : (𝓞 (P.E s) ⧸ w.asIdeal) →ₐ[ZMod p] 𝓞 (P.E s) ⧸ w.asIdeal :=
    .mk' (quotientMap _ _ le_comap) (ZMod.map_smul _)
  obtain ⟨⟨n, -⟩, hn : frobeniusAlgHom (ZMod p) (𝓞 (P.E s) ⧸ w.asIdeal) ^ n = induced⟩ :=
    (bijective_frobeniusAlgHom_pow (ZMod p) _).surjective induced
  have h_frob (x : 𝓞 (P.E s)) : π (star x) = π x ^ p ^ n := by
    have h1 : π (star x) = (frobeniusAlgHom (ZMod p) (𝓞 (P.E s) ⧸ w.asIdeal) ^ n) (π x) :=
      (DFunLike.congr_fun hn (Ideal.Quotient.mk w.asIdeal x)).symm
    have h2 : (frobeniusAlgHom (ZMod p) (𝓞 (P.E s) ⧸ w.asIdeal) ^ n) (π x) = π x ^ p ^ n := by
      simp [coe_frobeniusAlgHom]
    exact h1.trans h2
  have : NeZero (P.q₁ s : 𝓞 (P.E s) ⧸ w.asIdeal) := of_not_dvd _ hp_not_dvd_q₁
  have h_prim : IsPrimitiveRoot (π (P.zetaInt s)) (P.q₁ s) := isRoot_cyclotomic_iff.1 <| by
    simpa using (isPrimitiveRoot_zetaInt.isRoot_cyclotomic one_le).map (f := π)
  have h_pow_neg_one : (p : ZMod (P.q₁ s)) ^ n = -1 := by
    have h_mul : π (P.zetaInt s) ^ (p ^ n + 1) = 1 := by
      calc π (P.zetaInt s) ^ (p ^ n + 1)
          = π (P.zetaInt s) ^ p ^ n * π (P.zetaInt s) := pow_succ _ _
        _ = π (star (P.zetaInt s)) * π (P.zetaInt s) := by rw [← h_frob]
        _ = π (star (P.zetaInt s) * P.zetaInt s) := (map_mul _ _ _).symm
        _ = 1 := by simpa [pow_one] using congrArg π (star_zetaInt_pow_mul_zetaInt_pow_eq_one 1)
    have h_dvd : P.q₁ s ∣ p ^ n + 1 := h_prim.dvd_of_pow_eq_one _ h_mul
    have h_zero : ((p ^ n + 1 : ℕ) : ZMod (P.q₁ s)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h_dvd
    push_cast at h_zero
    exact eq_neg_of_add_eq_zero_left h_zero
  -- Since `4 ∣ P.q₁ s` and `p` is odd, `(p : ZMod 4) ^ 2 = 1`, so `(p : ZMod 4) ^ n = -1` forces `Odd n`.
  have h_four_dvd : 4 ∣ P.q₁ s := ((by norm_num : 4 ∣ 18480).trans P.dvd_18480).mul_right _
  have h_mod4 : (p : ZMod 4) ^ n = -1 := by
    have h_map := congrArg (ZMod.castHom h_four_dvd (ZMod 4)) h_pow_neg_one
    simpa only [map_pow, map_natCast, map_neg, map_one] using h_map
  have hp_odd : Odd p := hp.out.odd_of_ne_two (ne_two_of_not_dvd_q₁ hp_not_dvd_q₁)
  have hp_sq4 : (p : ZMod 4) ^ 2 = 1 := by
    obtain ⟨m, rfl⟩ := hp_odd
    push_cast
    have h4 : (4 : ZMod 4) = 0 := by decide
    calc (2 * (m : ZMod 4) + 1) ^ 2 = 4 * ((m : ZMod 4) ^ 2 + m) + 1 := by ring
      _ = 1 := by rw [h4, zero_mul, zero_add]
  have h_odd : Odd n := by
    by_contra h_not_odd
    obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.1 h_not_odd
    rw [← two_mul, pow_mul, hp_sq4, one_pow] at h_mod4
    exact absurd h_mod4 (by decide)
  have h_mod : (p : ZMod (2 ^ (s + 1))) ^ n = -1 := by
    have h_map := congrArg (ZMod.castHom two_pow_dvd_q₁ (ZMod (2 ^ (s + 1)))) h_pow_neg_one
    simpa only [map_pow, map_natCast, map_neg, map_one] using h_map
  have h_cop : p.Coprime (2 ^ (s + 1)) :=
    (hp.out.coprime_iff_not_dvd.2 fun h2 ↦ hp_not_dvd_q₁ (h2.trans two_pow_dvd_q₁))
  let u : (ZMod (2 ^ (s + 1)))ˣ := ((ZMod.isUnit_iff_coprime p (2 ^ (s + 1))).2 h_cop).neg.unit
  have hu_val : (u : ZMod (2 ^ (s + 1))) = -(p : ZMod (2 ^ (s + 1))) := by simp [u]
  have h_pow : u ^ n = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, hu_val, neg_pow, h_odd.neg_one_pow, h_mod]
    ring
  have h_card : u ^ 2 ^ s = 1 := by
    simpa [Nat.totient_prime_pow_succ Nat.prime_two] using ZMod.pow_totient u
  have h_unit : u = 1 :=
    (pow_eq_one_iff_of_coprime (h_odd.coprime_two_right.pow_right s)).1 ⟨h_pow, h_card⟩
  have h_eq : -(p : ZMod (2 ^ (s + 1))) = 1 := by rw [← hu_val, h_unit, Units.val_one]
  exact eq_neg_of_add_eq_zero_left (by linear_combination -h_eq)
/-! ### Primes splitting completely in `P.F` and primes congruent to `1` modulo `q₁ d` -/

/-- A prime `p ≡ 1` modulo `q₁ d` does not divide `q₁ d`. -/
@[local simp]
lemma not_dvd_q₁_mul_d_of_modEq_one (hp_modEq : p ≡ 1 [MOD P.q₁ s * P.d]) :
    ¬p ∣ P.q₁ s * P.d := fun h_dvd ↦ hp.out.not_dvd_one ((hp_modEq.dvd_iff h_dvd).1 dvd_rfl)

end Decomposition

/-! ### Intrinsic Dedekind–Kummer splitting characterization of `P.quadChar` in `P.F = k(√−δ) / k` -/

section IntrinsicPrimeSplitting

open NumberField Ideal

private lemma star_algebraMap_k_F (P : Parameters k) (a : 𝓞 k) :
    star (algebraMap (𝓞 k) (𝓞 P.F) a) = algebraMap (𝓞 k) (𝓞 P.F) a := by
  apply RingOfIntegers.ext
  change star (algebraMap k P.F (a : k)) = algebraMap k P.F (a : k)
  apply Subtype.ext
  change P.F.val.toRingHom (star (algebraMap k P.F (a : k))) =
    P.F.val.toRingHom (algebraMap k P.F (a : k))
  rw [map_star_complex]
  exact RingHom.congr_fun
    (NumberField.ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal P.baseEmb))
    (a : k)

private lemma rFInt_sq (P : Parameters k) :
    P.rFInt ^ 2 = -algebraMap (𝓞 k) (𝓞 P.F) P.δ := by
  apply RingOfIntegers.ext
  change (P.rFInt : P.F) ^ 2 = -algebraMap k P.F (P.δ : k)
  have h : (P.rFInt : P.F) = P.rF := coe_rFInt (P := P)
  rw [h, P.rF_sq]

private lemma betaF_sq_eq (P : Parameters k) :
    P.betaF ^ 2 = P.betaF - algebraMap (𝓞 k) (𝓞 P.F) P.four_dvd_one_add_δ.choose := by
  have h4eq : (4 : 𝓞 P.F) *
      (P.betaF ^ 2 - P.betaF + algebraMap (𝓞 k) (𝓞 P.F) P.four_dvd_one_add_δ.choose) = 0 := by
    have hchoose : (4 : 𝓞 P.F) * algebraMap (𝓞 k) (𝓞 P.F) P.four_dvd_one_add_δ.choose =
        1 + algebraMap (𝓞 k) (𝓞 P.F) P.δ := by
      have := congrArg (algebraMap (𝓞 k) (𝓞 P.F)) P.four_dvd_one_add_δ.choose_spec
      simpa only [map_add, map_one, map_mul, map_ofNat] using this.symm
    have hst : star P.betaF = 1 - P.betaF := eq_sub_of_add_eq' P.betaF_add_star
    have hprod := P.four_mul_betaF_mul_star
    rw [hst] at hprod
    linear_combination hchoose - hprod
  have h0 : P.betaF ^ 2 - P.betaF + algebraMap (𝓞 k) (𝓞 P.F) P.four_dvd_one_add_δ.choose = 0 :=
    mul_left_cancel₀ (by norm_num : (4 : 𝓞 P.F) ≠ 0) (by simpa using h4eq)
  linear_combination h0

/-- The `(𝓞 k)`-linear basis isomorphism `(𝓞 k × 𝓞 k) ≃ₗ[𝓞 k] 𝓞 P.F` sending
`(a, b) ↦ a + b * P.betaF` (since `(𝓞 k)[P.betaF] = ⊤`). -/
private def ringOfIntegersFEquiv (P : Parameters k) : (𝓞 k × 𝓞 k) ≃ₗ[𝓞 k] 𝓞 P.F := by
  let φ : (𝓞 k × 𝓞 k) →ₗ[𝓞 k] 𝓞 P.F :=
    { toFun := fun p ↦ algebraMap (𝓞 k) (𝓞 P.F) p.1 + algebraMap (𝓞 k) (𝓞 P.F) p.2 * P.betaF
      map_add' := fun p₁ p₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun r p ↦ by
        change algebraMap (𝓞 k) (𝓞 P.F) (r * p.1) + algebraMap (𝓞 k) (𝓞 P.F) (r * p.2) * P.betaF =
          algebraMap (𝓞 k) (𝓞 P.F) r *
            (algebraMap (𝓞 k) (𝓞 P.F) p.1 + algebraMap (𝓞 k) (𝓞 P.F) p.2 * P.betaF)
        simp only [map_mul]; ring }
  have hinj : Function.Injective φ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
    have h : algebraMap (𝓞 k) (𝓞 P.F) (a₁ - a₂) +
        algebraMap (𝓞 k) (𝓞 P.F) (b₁ - b₂) * P.betaF = 0 := by
      have h1 : algebraMap (𝓞 k) (𝓞 P.F) a₁ + algebraMap (𝓞 k) (𝓞 P.F) b₁ * P.betaF =
          algebraMap (𝓞 k) (𝓞 P.F) a₂ + algebraMap (𝓞 k) (𝓞 P.F) b₂ * P.betaF := hEq
      simp only [map_sub]
      linear_combination h1
    have hstar := congrArg star h
    rw [star_add, star_mul', star_zero, P.star_algebraMap_k_F, P.star_algebraMap_k_F,
      eq_sub_of_add_eq' P.betaF_add_star] at hstar
    have hsub : algebraMap (𝓞 k) (𝓞 P.F) (b₁ - b₂) * P.rFInt = 0 := by
      rw [rFInt]
      linear_combination h - hstar
    have hrF_ne : P.rFInt ≠ 0 := fun h0 ↦ P.rF_ne_zero (by rw [← P.coe_rFInt, h0]; rfl)
    have hb_map : algebraMap (𝓞 k) (𝓞 P.F) (b₁ - b₂) = 0 := (mul_eq_zero.1 hsub).resolve_right hrF_ne
    have h_inj_kF : Function.Injective (algebraMap (𝓞 k) (𝓞 P.F)) := fun u v huv ↦
      RingOfIntegers.ext ((algebraMap k P.F).injective (congrArg ((↑) : 𝓞 P.F → P.F) huv))
    have hb : b₁ - b₂ = 0 := h_inj_kF (hb_map.trans (map_zero _).symm)
    rw [hb, map_zero, zero_mul, add_zero] at h
    have ha : a₁ - a₂ = 0 := h_inj_kF (h.trans (map_zero _).symm)
    exact Prod.ext (sub_eq_zero.1 ha) (sub_eq_zero.1 hb)
  have hsurj : Function.Surjective φ := by
    let c := P.four_dvd_one_add_δ.choose
    let S : Subalgebra (𝓞 k) (𝓞 P.F) :=
      { carrier := Set.range φ
        mul_mem' := by
          rintro _ _ ⟨⟨a₁, b₁⟩, rfl⟩ ⟨⟨a₂, b₂⟩, rfl⟩
          refine ⟨⟨a₁ * a₂ - b₁ * b₂ * c, a₁ * b₂ + b₁ * a₂ + b₁ * b₂⟩, ?_⟩
          change algebraMap (𝓞 k) (𝓞 P.F) (a₁ * a₂ - b₁ * b₂ * c) +
              algebraMap (𝓞 k) (𝓞 P.F) (a₁ * b₂ + b₁ * a₂ + b₁ * b₂) * P.betaF =
            (algebraMap (𝓞 k) (𝓞 P.F) a₁ + algebraMap (𝓞 k) (𝓞 P.F) b₁ * P.betaF) *
              (algebraMap (𝓞 k) (𝓞 P.F) a₂ + algebraMap (𝓞 k) (𝓞 P.F) b₂ * P.betaF)
          simp only [map_add, map_sub, map_mul]
          have hsq := P.betaF_sq_eq
          linear_combination -(algebraMap (𝓞 k) (𝓞 P.F) b₁ * algebraMap (𝓞 k) (𝓞 P.F) b₂) * hsq
        one_mem' := ⟨⟨1, 0⟩, by simp [φ]⟩
        add_mem' := by
          rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
          exact ⟨p₁ + p₂, map_add φ p₁ p₂⟩
        zero_mem' := ⟨0, map_zero φ⟩
        algebraMap_mem' := fun r ↦ ⟨⟨r, 0⟩, by simp [φ]⟩ }
    have hle : Algebra.adjoin (𝓞 k) ({P.betaF} : Set (𝓞 P.F)) ≤ S := by
      rw [Algebra.adjoin_le_iff]
      rintro _ rfl
      exact ⟨⟨0, 1⟩, by simp [φ]⟩
    intro y
    exact hle (P.differentIdeal_F_eq_span_rFInt_and_adjoin_betaF.2 ▸ Algebra.mem_top)
  exact LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

private lemma ringOfIntegersFEquiv_apply (P : Parameters k) (a b : 𝓞 k) :
    P.ringOfIntegersFEquiv (a, b) =
      algebraMap (𝓞 k) (𝓞 P.F) a + algebraMap (𝓞 k) (𝓞 P.F) b * P.betaF := rfl

/-- The integral basis `1, (1 + √(-δ))/2` of the intrinsic CM order over the base. -/
def integralBetaBasis (P : Parameters k) : Module.Basis (Fin 2) (𝓞 k) (𝓞 P.F) :=
  (Module.Basis.finTwoProd (𝓞 k)).map P.ringOfIntegersFEquiv

@[simp] theorem integralBetaBasis_zero (P : Parameters k) : P.integralBetaBasis 0 = 1 := by
  simp [integralBetaBasis, ringOfIntegersFEquiv_apply]

@[simp] theorem integralBetaBasis_one (P : Parameters k) : P.integralBetaBasis 1 = P.betaF := by
  simp [integralBetaBasis, ringOfIntegersFEquiv_apply]

private lemma mem_map_ideal_F_iff (P : Parameters k) (I : Ideal (𝓞 k)) (a b : 𝓞 k) :
    P.ringOfIntegersFEquiv (a, b) ∈ I.map (algebraMap (𝓞 k) (𝓞 P.F)) ↔ a ∈ I ∧ b ∈ I := by
  let ι := algebraMap (𝓞 k) (𝓞 P.F)
  change ι a + ι b * P.betaF ∈ I.map ι ↔ a ∈ I ∧ b ∈ I
  constructor
  · intro hmem
    let J : Ideal (𝓞 P.F) :=
      { carrier := {y : 𝓞 P.F | (P.ringOfIntegersFEquiv.symm y).1 ∈ I ∧
          (P.ringOfIntegersFEquiv.symm y).2 ∈ I}
        add_mem' := fun {y₁ y₂} h₁ h₂ ↦ by
          simp only [Set.mem_ofPred_eq, map_add, Prod.fst_add, Prod.snd_add]
          exact ⟨I.add_mem h₁.1 h₂.1, I.add_mem h₁.2 h₂.2⟩
        zero_mem' := by simp [I.zero_mem]
        smul_mem' := fun r y hy ↦ by
          set p := P.ringOfIntegersFEquiv.symm r
          set q := P.ringOfIntegersFEquiv.symm y
          have hr : r = P.ringOfIntegersFEquiv p := (P.ringOfIntegersFEquiv.apply_symm_apply r).symm
          have hy' : y = P.ringOfIntegersFEquiv q := (P.ringOfIntegersFEquiv.apply_symm_apply y).symm
          let c := P.four_dvd_one_add_δ.choose
          have hmul : r * y = P.ringOfIntegersFEquiv
              (p.1 * q.1 - p.2 * q.2 * c, p.1 * q.2 + p.2 * q.1 + p.2 * q.2) := by
            rw [hr, hy']
            change (ι p.1 + ι p.2 * P.betaF) * (ι q.1 + ι q.2 * P.betaF) =
              ι (p.1 * q.1 - p.2 * q.2 * c) + ι (p.1 * q.2 + p.2 * q.1 + p.2 * q.2) * P.betaF
            simp only [map_add, map_sub, map_mul]
            linear_combination (ι p.2 * ι q.2) * P.betaF_sq_eq
          change (P.ringOfIntegersFEquiv.symm (r * y)).1 ∈ I ∧
            (P.ringOfIntegersFEquiv.symm (r * y)).2 ∈ I
          rw [hmul, LinearEquiv.symm_apply_apply]
          exact ⟨I.sub_mem (I.mul_mem_left _ hy.1) (I.mul_mem_right _ (I.mul_mem_left _ hy.2)),
            I.add_mem (I.add_mem (I.mul_mem_left _ hy.2) (I.mul_mem_left _ hy.1))
              (I.mul_mem_left _ hy.2)⟩ }
    have hle : I.map ι ≤ J := by
      rw [Ideal.map_le_iff_le_comap]
      intro u hu
      change (P.ringOfIntegersFEquiv.symm (ι u)).1 ∈ I ∧ (P.ringOfIntegersFEquiv.symm (ι u)).2 ∈ I
      have h1 : ι u = P.ringOfIntegersFEquiv (u, 0) := by simp [ringOfIntegersFEquiv_apply, ι]
      rw [h1, LinearEquiv.symm_apply_apply]
      exact ⟨hu, I.zero_mem⟩
    have hJ : P.ringOfIntegersFEquiv (a, b) ∈ J := hle hmem
    change (P.ringOfIntegersFEquiv.symm (P.ringOfIntegersFEquiv (a, b))).1 ∈ I ∧
      (P.ringOfIntegersFEquiv.symm (P.ringOfIntegersFEquiv (a, b))).2 ∈ I at hJ
    rwa [LinearEquiv.symm_apply_apply] at hJ
  · rintro ⟨ha, hb⟩
    exact (I.map ι).add_mem (Ideal.mem_map_of_mem ι ha)
      ((I.map ι).mul_mem_right P.betaF (Ideal.mem_map_of_mem ι hb))

/-- For every ideal `I` of `𝓞 k`, the extended ideal `I 𝓞 P.F` has absolute norm `I.absNorm ^ 2`. -/
lemma absNorm_map_F (P : Parameters k) (I : Ideal (𝓞 k)) :
    (I.map (algebraMap (𝓞 k) (𝓞 P.F))).absNorm = I.absNorm ^ 2 := by
  by_cases hI : I = ⊥
  · subst hI; simp
  let toQ : 𝓞 P.F →+ (𝓞 k ⧸ I) × (𝓞 k ⧸ I) :=
    { toFun := fun y ↦ (Ideal.Quotient.mk I (P.ringOfIntegersFEquiv.symm y).1,
        Ideal.Quotient.mk I (P.ringOfIntegersFEquiv.symm y).2)
      map_zero' := by simp
      map_add' := fun y₁ y₂ ↦ by simp }
  have h_ker : ∀ y, y ∈ I.map (algebraMap (𝓞 k) (𝓞 P.F)) ↔ toQ y = 0 := fun y ↦ by
    set p := P.ringOfIntegersFEquiv.symm y
    have hy : y = P.ringOfIntegersFEquiv p := (P.ringOfIntegersFEquiv.apply_symm_apply y).symm
    conv_lhs => rw [hy]
    rw [P.mem_map_ideal_F_iff I p.1 p.2]
    simp only [toQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero,
      Ideal.Quotient.eq_zero_iff_mem, p]
  let eQ : (𝓞 P.F ⧸ (I.map (algebraMap (𝓞 k) (𝓞 P.F))).toAddSubgroup) ≃
      (𝓞 k ⧸ I.toAddSubgroup) × (𝓞 k ⧸ I.toAddSubgroup) :=
    Equiv.ofBijective
      (QuotientAddGroup.lift _ toQ fun y hy ↦ (h_ker y).1 hy)
      ⟨fun u₁ u₂ hEq ↦ by
        induction u₁ using QuotientAddGroup.induction_on with
        | H y₁ =>
          induction u₂ using QuotientAddGroup.induction_on with
          | H y₂ =>
            apply QuotientAddGroup.eq.2
            change -y₁ + y₂ ∈ I.map (algebraMap (𝓞 k) (𝓞 P.F))
            rw [h_ker, map_add, map_neg, neg_add_eq_zero]
            exact hEq,
       fun ⟨u₁, u₂⟩ ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u₁
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective u₂
        refine ⟨QuotientAddGroup.mk (P.ringOfIntegersFEquiv (a, b)), ?_⟩
        change (Ideal.Quotient.mk I (P.ringOfIntegersFEquiv.symm (P.ringOfIntegersFEquiv (a, b))).1,
          Ideal.Quotient.mk I (P.ringOfIntegersFEquiv.symm (P.ringOfIntegersFEquiv (a, b))).2) = _
        rw [LinearEquiv.symm_apply_apply]; rfl⟩
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot, Submodule.cardQuot,
    AddSubgroup.index_eq_card, AddSubgroup.index_eq_card, Nat.card_congr eQ, Nat.card_prod, sq]

/-- Given `x : 𝓞 k` with `x ^ 2 - x + c ∈ q.asIdeal`, the surjective ring homomorphism
`𝓞 P.F →+* 𝓞 k ⧸ q.asIdeal` sending `a + b * P.betaF ↦ a + b * x mod q.asIdeal`. -/
private def evalBetaMod (P : Parameters k) (q : FinPlace k) {x : 𝓞 k}
    (hx : x ^ 2 - x + P.four_dvd_one_add_δ.choose ∈ q.asIdeal) :
    𝓞 P.F →+* (𝓞 k ⧸ q.asIdeal) where
  toFun y :=
    Ideal.Quotient.mk q.asIdeal (P.ringOfIntegersFEquiv.symm y).1 +
      Ideal.Quotient.mk q.asIdeal (P.ringOfIntegersFEquiv.symm y).2 *
        Ideal.Quotient.mk q.asIdeal x
  map_one' := by
    have h1 : (1 : 𝓞 P.F) = P.ringOfIntegersFEquiv (1, 0) := by simp [ringOfIntegersFEquiv_apply]
    rw [h1, LinearEquiv.symm_apply_apply]; simp
  map_zero' := by simp
  map_add' y₁ y₂ := by simp only [map_add, Prod.fst_add, Prod.snd_add]; ring
  map_mul' y₁ y₂ := by
    set p₁ := P.ringOfIntegersFEquiv.symm y₁
    set p₂ := P.ringOfIntegersFEquiv.symm y₂
    have hy₁ : y₁ = P.ringOfIntegersFEquiv p₁ := (P.ringOfIntegersFEquiv.apply_symm_apply y₁).symm
    have hy₂ : y₂ = P.ringOfIntegersFEquiv p₂ := (P.ringOfIntegersFEquiv.apply_symm_apply y₂).symm
    let c := P.four_dvd_one_add_δ.choose
    have hmul : y₁ * y₂ = P.ringOfIntegersFEquiv
        (p₁.1 * p₂.1 - p₁.2 * p₂.2 * c, p₁.1 * p₂.2 + p₁.2 * p₂.1 + p₁.2 * p₂.2) := by
      rw [hy₁, hy₂]
      change (algebraMap (𝓞 k) (𝓞 P.F) p₁.1 + algebraMap (𝓞 k) (𝓞 P.F) p₁.2 * P.betaF) *
          (algebraMap (𝓞 k) (𝓞 P.F) p₂.1 + algebraMap (𝓞 k) (𝓞 P.F) p₂.2 * P.betaF) =
        algebraMap (𝓞 k) (𝓞 P.F) (p₁.1 * p₂.1 - p₁.2 * p₂.2 * c) +
          algebraMap (𝓞 k) (𝓞 P.F) (p₁.1 * p₂.2 + p₁.2 * p₂.1 + p₁.2 * p₂.2) * P.betaF
      simp only [map_add, map_sub, map_mul]
      linear_combination (algebraMap (𝓞 k) (𝓞 P.F) p₁.2 * algebraMap (𝓞 k) (𝓞 P.F) p₂.2) * P.betaF_sq_eq
    rw [hmul, LinearEquiv.symm_apply_apply]
    have hx0 : Ideal.Quotient.mk q.asIdeal x ^ 2 - Ideal.Quotient.mk q.asIdeal x +
        Ideal.Quotient.mk q.asIdeal c = 0 := by
      have h := (Ideal.Quotient.eq_zero_iff_mem).2 hx
      simpa only [map_add, map_sub, map_pow] using h
    simp only [map_add, map_sub, map_mul]
    linear_combination -(Ideal.Quotient.mk q.asIdeal p₁.2 * Ideal.Quotient.mk q.asIdeal p₂.2) * hx0

private lemma evalBetaMod_surjective (P : Parameters k) (q : FinPlace k) {x : 𝓞 k}
    (hx : x ^ 2 - x + P.four_dvd_one_add_δ.choose ∈ q.asIdeal) :
    Function.Surjective (P.evalBetaMod q hx) := by
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨P.ringOfIntegersFEquiv (a, 0), ?_⟩
  simp [evalBetaMod]

private lemma evalBetaMod_algebraMap (P : Parameters k) (q : FinPlace k) {x : 𝓞 k}
    (hx : x ^ 2 - x + P.four_dvd_one_add_δ.choose ∈ q.asIdeal) (a : 𝓞 k) :
    P.evalBetaMod q hx (algebraMap (𝓞 k) (𝓞 P.F) a) = Ideal.Quotient.mk q.asIdeal a := by
  have h1 : algebraMap (𝓞 k) (𝓞 P.F) a = P.ringOfIntegersFEquiv (a, 0) := by
    simp [ringOfIntegersFEquiv_apply]
  rw [h1]
  simp [evalBetaMod]

private lemma evalBetaMod_betaF (P : Parameters k) (q : FinPlace k) {x : 𝓞 k}
    (hx : x ^ 2 - x + P.four_dvd_one_add_δ.choose ∈ q.asIdeal) :
    P.evalBetaMod q hx P.betaF = Ideal.Quotient.mk q.asIdeal x := by
  have h1 : P.betaF = P.ringOfIntegersFEquiv (0, 1) := by simp [ringOfIntegersFEquiv_apply]
  rw [h1]
  simp [evalBetaMod]

private lemma absNorm_ker_evalBetaMod (P : Parameters k) (q : FinPlace k) {x : 𝓞 k}
    (hx : x ^ 2 - x + P.four_dvd_one_add_δ.choose ∈ q.asIdeal) :
    (RingHom.ker (P.evalBetaMod q hx)).absNorm = q.q := by
  have hsurj := P.evalBetaMod_surjective q hx
  let e : (𝓞 P.F ⧸ RingHom.ker (P.evalBetaMod q hx)) ≃+* (𝓞 k ⧸ q.asIdeal) :=
    RingHom.quotientKerEquivOfSurjective hsurj
  change (RingHom.ker (P.evalBetaMod q hx)).absNorm = q.asIdeal.absNorm
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot, Submodule.cardQuot,
    AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
  exact Nat.card_congr e.toEquiv

private lemma ker_evalBetaMod_isPrime_and_ne_bot (P : Parameters k) (q : FinPlace k) {x : 𝓞 k}
    (hx : x ^ 2 - x + P.four_dvd_one_add_δ.choose ∈ q.asIdeal) :
    (RingHom.ker (P.evalBetaMod q hx)).IsPrime ∧ RingHom.ker (P.evalBetaMod q hx) ≠ ⊥ := by
  have : q.asIdeal.IsMaximal := q.isMaximal
  let : Field (𝓞 k ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
  have hprime : (RingHom.ker (P.evalBetaMod q hx)).IsPrime :=
    RingHom.ker_isPrime (P.evalBetaMod q hx)
  have hne : RingHom.ker (P.evalBetaMod q hx) ≠ ⊥ := by
    intro hbot
    have hnorm := P.absNorm_ker_evalBetaMod q hx
    rw [hbot, Ideal.absNorm_bot] at hnorm
    exact (zero_lt_one.trans q.one_lt_q).ne hnorm
  exact ⟨hprime, hne⟩

/-- Every prime `w : FinPlace P.F` lying over `q : FinPlace k` has `q.q ≤ w.q`, and
`q.asIdeal.map (algebraMap (𝓞 k) (𝓞 P.F))` either is `w.asIdeal` (`w.q = q.q ^ 2`) or factors as
`w.asIdeal * w'.asIdeal` with `w.q = q.q` and `w'.q = q.q`. -/
lemma map_eq_or_exists_map_eq_mul (P : Parameters k) {q : FinPlace k} {w : FinPlace P.F}
    (hw : w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) = q.asIdeal) :
    (q.asIdeal.map (algebraMap (𝓞 k) (𝓞 P.F)) = w.asIdeal ∧ w.q = q.q ^ 2) ∨
      ∃ w' : FinPlace P.F,
        q.asIdeal.map (algebraMap (𝓞 k) (𝓞 P.F)) = w.asIdeal * w'.asIdeal ∧
          w.q = q.q ∧ w'.q = q.q ∧ w'.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) = q.asIdeal := by
  let ι := algebraMap (𝓞 k) (𝓞 P.F)
  have hle_q (u : FinPlace P.F) (hu : u.asIdeal.comap ι = q.asIdeal) : q.q ≤ u.q := by
    let resMap : (𝓞 k ⧸ q.asIdeal) →+* (𝓞 P.F ⧸ u.asIdeal) :=
      Ideal.Quotient.lift q.asIdeal ((Ideal.Quotient.mk u.asIdeal).comp ι)
        fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.2 (by rwa [← Ideal.mem_comap, hu])
    have hinj : Function.Injective resMap := by
      rw [RingHom.injective_iff_ker_eq_bot]
      ext y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      simp only [RingHom.mem_ker, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mk u.asIdeal (ι x) = 0 ↔ x ∈ q.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hu]
    have hfin_u : Finite (𝓞 P.F ⧸ u.asIdeal) := u.asIdeal.finiteQuotientOfFreeOfNeBot u.ne_bot
    have hfin_q : Finite (𝓞 k ⧸ q.asIdeal) := q.asIdeal.finiteQuotientOfFreeOfNeBot q.ne_bot
    have : Finite (𝓞 P.F ⧸ u.asIdeal.toAddSubgroup) := hfin_u
    have : Finite (𝓞 k ⧸ q.asIdeal.toAddSubgroup) := hfin_q
    change q.asIdeal.absNorm ≤ u.asIdeal.absNorm
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot, Submodule.cardQuot,
      AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
    exact Nat.card_le_card_of_injective resMap hinj
  have hmap_le : q.asIdeal.map ι ≤ w.asIdeal := Ideal.map_le_iff_le_comap.2 hw.ge
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 hmap_le
  have hnorm : w.q * J.absNorm = q.q ^ 2 := by
    have h1 := congrArg Ideal.absNorm hJ
    rw [P.absNorm_map_F q.asIdeal, map_mul] at h1
    exact h1.symm
  by_cases hJ_top : J = ⊤
  · rw [hJ_top, Ideal.mul_top] at hJ
    rw [hJ_top, Ideal.absNorm_top, mul_one] at hnorm
    exact .inl ⟨hJ, hnorm⟩
  · obtain ⟨M, hM_max, hJ_le⟩ := Ideal.exists_le_maximal J hJ_top
    have hM_ne_bot : M ≠ ⊥ := by
      intro hbot
      have hJ_bot : J = ⊥ := le_bot_iff.1 (hbot ▸ hJ_le)
      rw [hJ_bot, Ideal.absNorm_bot, mul_zero] at hnorm
      exact (pow_ne_zero 2 (zero_lt_one.trans q.one_lt_q).ne') hnorm.symm
    let w' : FinPlace P.F := ⟨M, hM_max.isPrime, hM_ne_bot⟩
    have hw'_comap : w'.asIdeal.comap ι = q.asIdeal := by
      have hle_m : q.asIdeal ≤ w'.asIdeal.comap ι :=
        Ideal.map_le_iff_le_comap.1 (hJ ▸ Ideal.mul_le_right.trans hJ_le)
      have hcomap_ne_top : w'.asIdeal.comap ι ≠ ⊤ := fun htop ↦
        w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
          (by simpa using (Ideal.eq_top_iff_one _).1 htop))
      exact (q.isMaximal.eq_of_le hcomap_ne_top hle_m).symm
    have hw_ge : q.q ≤ w.q := hle_q w hw
    have hw'_ge : q.q ≤ w'.q := hle_q w' hw'_comap
    have hM_dvd : w'.q ∣ J.absNorm := Ideal.absNorm_dvd_absNorm_of_le hJ_le
    have hJ_pos : 0 < J.absNorm :=
      Nat.pos_of_ne_zero fun h0 ↦ (pow_ne_zero 2 (zero_lt_one.trans q.one_lt_q).ne')
        (by rw [← hnorm, h0, mul_zero])
    have hw'_le_J : w'.q ≤ J.absNorm := Nat.le_of_dvd hJ_pos hM_dvd
    have hw_eq : w.q = q.q := by nlinarith
    have hJ_eq : J.absNorm = q.q :=
      Nat.eq_of_mul_eq_mul_left (zero_lt_one.trans q.one_lt_q) (by rw [← hw_eq, hnorm, sq, hw_eq])
    have hw'_eq : w'.q = q.q := by omega
    obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.2 hJ_le
    have hK_norm : K.absNorm = 1 := by
      have h1 := congrArg Ideal.absNorm hK
      rw [map_mul, hJ_eq] at h1
      change q.q = w'.q * K.absNorm at h1
      rw [hw'_eq] at h1
      exact Nat.eq_of_mul_eq_mul_left (zero_lt_one.trans q.one_lt_q) (by simpa using h1.symm)
    have hJ_eq_w' : J = w'.asIdeal := by
      rw [hK, Ideal.absNorm_eq_one_iff.1 hK_norm, Ideal.mul_top]
    rw [hJ_eq_w'] at hJ
    exact .inr ⟨w', hJ, hw_eq, hw'_eq, hw'_comap⟩

/-- **Ramification biconditional (all totally real `k`):** `P.quadChar q.asIdeal = 0` iff `q`
ramifies in `P.F = k(√−δ)`, i.e. `q.asIdeal 𝓞 P.F = w.asIdeal ^ 2` for some `w : FinPlace P.F`. -/
theorem quadChar_eq_zero_iff_ramified (P : Parameters k) (q : FinPlace k) :
    P.quadChar q.asIdeal = 0 ↔
      ∃ w : FinPlace P.F, q.asIdeal.map (algebraMap (𝓞 k) (𝓞 P.F)) = w.asIdeal ^ 2 := by
  let ι := algebraMap (𝓞 k) (𝓞 P.F)
  constructor
  · intro h0
    have hq_span : q.asIdeal = Ideal.span {P.δ} := (P.quadChar_prime_eq_zero_iff q).1 h0
    have h_sq_eq : q.asIdeal.map ι = Ideal.span {P.rFInt} ^ 2 := by
      rw [hq_span, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, P.rFInt_sq,
        Ideal.span_singleton_neg]
    have hnorm_sq : (Ideal.span {P.rFInt}).absNorm ^ 2 = P.d ^ 2 := by
      rw [← map_pow, ← h_sq_eq, P.absNorm_map_F, hq_span]; rfl
    have hnorm : (Ideal.span {P.rFInt}).absNorm = P.d := by nlinarith
    have hprime : (Ideal.span {P.rFInt}).IsPrime :=
      Ideal.isPrime_of_irreducible_absNorm (by rw [hnorm]; exact (Nat.prime_iff.1 P.d_prime).irreducible)
    have hne : Ideal.span {P.rFInt} ≠ ⊥ := by
      intro hbot; rw [hbot, Ideal.absNorm_bot] at hnorm; exact P.d_prime.ne_zero hnorm.symm
    exact ⟨⟨Ideal.span {P.rFInt}, hprime, hne⟩, h_sq_eq⟩
  · rintro ⟨w, hw⟩
    have hdvd : w.asIdeal ∣ differentIdeal (𝓞 k) (𝓞 P.F) := by
      have : q.asIdeal.IsMaximal := q.isMaximal
      simpa using pow_sub_one_dvd_differentIdeal (𝓞 k) w.asIdeal 2 q.ne_bot hw.symm.dvd
    rw [P.differentIdeal_F_eq_span_rFInt] at hdvd
    have hrF_mem : P.rFInt ∈ w.asIdeal := Ideal.le_of_dvd hdvd (Ideal.subset_span rfl)
    have hδ_in_w : ι P.δ ∈ w.asIdeal := by
      have h1 : P.rFInt ^ 2 ∈ w.asIdeal := by rw [sq]; exact w.asIdeal.mul_mem_left _ hrF_mem
      rw [P.rFInt_sq] at h1
      simpa using w.asIdeal.neg_mem h1
    have hw_comap : w.asIdeal.comap ι = q.asIdeal := by
      have hle : q.asIdeal ≤ w.asIdeal.comap ι :=
        Ideal.map_le_iff_le_comap.1 (hw ▸ Ideal.pow_le_self two_ne_zero)
      have hne_top : w.asIdeal.comap ι ≠ ⊤ := fun htop ↦
        w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
          (by simpa using (Ideal.eq_top_iff_one _).1 htop))
      exact (q.isMaximal.eq_of_le hne_top hle).symm
    have hδ_mem : P.δ ∈ q.asIdeal := by rwa [← hw_comap]
    rw [P.quadChar_apply_prime]
    exact (New.quadCharPrime_eq_zero_iff P.four_dvd_one_add_δ q).2 hδ_mem

/-- **Splitting biconditional (all totally real `k`, including `q ∣ 2` and `q ∣ d_k`):**
`P.quadChar q.asIdeal = 1` iff `q` splits in `P.F = k(√−δ)`, i.e. `q.asIdeal 𝓞 P.F = w₁ * w₂`
for two distinct finite places `w₁ ≠ w₂` of `P.F` (necessarily `w₂ = star w₁` and `w₁.q = w₂.q = q.q`). -/
theorem quadChar_eq_one_iff_splits (P : Parameters k) (q : FinPlace k) :
    P.quadChar q.asIdeal = 1 ↔
      ∃ w₁ w₂ : FinPlace P.F, w₁ ≠ w₂ ∧
        q.asIdeal.map (algebraMap (𝓞 k) (𝓞 P.F)) = w₁.asIdeal * w₂.asIdeal := by
  let ι := algebraMap (𝓞 k) (𝓞 P.F)
  constructor
  · intro h1
    have hδ_not : P.δ ∉ q.asIdeal := fun hmem ↦ by
      have h0 : P.quadChar q.asIdeal = 0 := by
        rw [P.quadChar_apply_prime]
        exact (New.quadCharPrime_eq_zero_iff P.four_dvd_one_add_δ q).2 hmem
      rw [h1] at h0; norm_num at h0
    have hroot : ∃ x : 𝓞 k, x ^ 2 - x + P.four_dvd_one_add_δ.choose ∈ q.asIdeal := by
      rw [P.quadChar_apply_prime, New.quadCharPrime, ite_eq_right hδ_not,
        dite_eq_left P.four_dvd_one_add_δ] at h1
      by_contra hno
      rw [ite_eq_right hno] at h1
      norm_num at h1
    obtain ⟨x, hx⟩ := hroot
    have hx' : (1 - x) ^ 2 - (1 - x) + P.four_dvd_one_add_δ.choose ∈ q.asIdeal := by
      have hEq : (1 - x) ^ 2 - (1 - x) + P.four_dvd_one_add_δ.choose =
          x ^ 2 - x + P.four_dvd_one_add_δ.choose := by ring
      rwa [hEq]
    have h1p := P.ker_evalBetaMod_isPrime_and_ne_bot q hx
    have h2p := P.ker_evalBetaMod_isPrime_and_ne_bot q hx'
    let w₁ : FinPlace P.F := ⟨RingHom.ker (P.evalBetaMod q hx), h1p.1, h1p.2⟩
    let w₂ : FinPlace P.F := ⟨RingHom.ker (P.evalBetaMod q hx'), h2p.1, h2p.2⟩
    have hw_ne : w₁ ≠ w₂ := by
      intro hEq
      have hEqI : w₁.asIdeal = w₂.asIdeal := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hEq
      have hm1 : P.betaF - ι x ∈ w₁.asIdeal := by
        change P.evalBetaMod q hx (P.betaF - ι x) = 0
        rw [map_sub, P.evalBetaMod_betaF, P.evalBetaMod_algebraMap, sub_self]
      have hm2 : P.betaF - ι (1 - x) ∈ w₁.asIdeal := by
        rw [hEqI]
        change P.evalBetaMod q hx' (P.betaF - ι (1 - x)) = 0
        rw [map_sub, P.evalBetaMod_betaF, P.evalBetaMod_algebraMap, sub_self]
      have hdiff : ι (1 - 2 * x) ∈ w₁.asIdeal := by
        have h := w₁.asIdeal.sub_mem hm1 hm2
        have hEq2 : (P.betaF - ι x) - (P.betaF - ι (1 - x)) = ι (1 - 2 * x) := by
          simp only [map_sub, map_one, map_mul, map_ofNat]; ring
        rwa [hEq2] at h
      have h12x : 1 - 2 * x ∈ q.asIdeal := by
        have h0 : P.evalBetaMod q hx (ι (1 - 2 * x)) = 0 := hdiff
        rw [P.evalBetaMod_algebraMap] at h0
        exact (Ideal.Quotient.eq_zero_iff_mem).1 h0
      have hδ_mem : P.δ ∈ q.asIdeal := by
        have hcomb : 4 * (x ^ 2 - x + P.four_dvd_one_add_δ.choose) - (1 - 2 * x) ^ 2 ∈ q.asIdeal :=
          q.asIdeal.sub_mem (q.asIdeal.mul_mem_left 4 hx)
            (by rw [sq]; exact q.asIdeal.mul_mem_left _ h12x)
        have h4c : 4 * P.four_dvd_one_add_δ.choose = 1 + P.δ :=
          P.four_dvd_one_add_δ.choose_spec.symm
        have hEq3 : 4 * (x ^ 2 - x + P.four_dvd_one_add_δ.choose) - (1 - 2 * x) ^ 2 = P.δ := by
          linear_combination h4c
        rwa [hEq3] at hcomb
      exact hδ_not hδ_mem
    have hmap_le1 : q.asIdeal.map ι ≤ w₁.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change P.evalBetaMod q hx (ι a) = 0
      rw [P.evalBetaMod_algebraMap]
      exact (Ideal.Quotient.eq_zero_iff_mem).2 ha
    have hmap_le2 : q.asIdeal.map ι ≤ w₂.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change P.evalBetaMod q hx' (ι a) = 0
      rw [P.evalBetaMod_algebraMap]
      exact (Ideal.Quotient.eq_zero_iff_mem).2 ha
    have hcop : w₁.asIdeal ⊔ w₂.asIdeal = ⊤ :=
      w₁.isMaximal.coprime_of_ne w₂.isMaximal (fun h ↦ hw_ne (IsDedekindDomain.HeightOneSpectrum.ext h))
    have hle_mul : q.asIdeal.map ι ≤ w₁.asIdeal * w₂.asIdeal := by
      rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.2 hcop)]
      exact le_inf hmap_le1 hmap_le2
    obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.2 hle_mul
    have hK_norm : K.absNorm = 1 := by
      have h1 := congrArg Ideal.absNorm hK
      rw [P.absNorm_map_F, map_mul, map_mul] at h1
      have hn1 : w₁.asIdeal.absNorm = q.q := P.absNorm_ker_evalBetaMod q hx
      have hn2 : w₂.asIdeal.absNorm = q.q := P.absNorm_ker_evalBetaMod q hx'
      rw [hn1, hn2, ← sq] at h1
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (zero_lt_one.trans q.one_lt_q) 2)
        (by simpa using h1.symm)
    rw [Ideal.absNorm_eq_one_iff.1 hK_norm, Ideal.mul_top] at hK
    exact ⟨w₁, w₂, hw_ne, hK⟩
  · rintro ⟨w₁, w₂, hw_ne, hmul⟩
    have hw₁_comap : w₁.asIdeal.comap ι = q.asIdeal := by
      have hle : q.asIdeal ≤ w₁.asIdeal.comap ι :=
        Ideal.map_le_iff_le_comap.1 (hmul ▸ Ideal.mul_le_left)
      have hne_top : w₁.asIdeal.comap ι ≠ ⊤ := fun htop ↦
        w₁.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
          (by simpa using (Ideal.eq_top_iff_one _).1 htop))
      exact (q.isMaximal.eq_of_le hne_top hle).symm
    have hδ_not : P.δ ∉ q.asIdeal := by
      intro hmem
      have h0 : P.quadChar q.asIdeal = 0 := by
        rw [P.quadChar_apply_prime]
        exact (New.quadCharPrime_eq_zero_iff P.four_dvd_one_add_δ q).2 hmem
      obtain ⟨w₀, hw₀⟩ := (P.quadChar_eq_zero_iff_ramified q).1 h0
      have hEq : w₁.asIdeal * w₂.asIdeal = w₀.asIdeal ^ 2 := hmul.symm.trans hw₀
      have hle1 : w₀.asIdeal ^ 2 ≤ w₁.asIdeal := hEq ▸ Ideal.mul_le_left
      have hle2 : w₀.asIdeal ^ 2 ≤ w₂.asIdeal := hEq ▸ Ideal.mul_le_right
      have h1 : w₀.asIdeal = w₁.asIdeal :=
        w₀.isMaximal.eq_of_le w₁.isPrime.ne_top (w₁.isPrime.le_of_pow_le hle1)
      have h2 : w₀.asIdeal = w₂.asIdeal :=
        w₀.isMaximal.eq_of_le w₂.isPrime.ne_top (w₂.isPrime.le_of_pow_le hle2)
      exact hw_ne (IsDedekindDomain.HeightOneSpectrum.ext (h1.symm.trans h2))
    have hw₁_q : w₁.q = q.q := by
      rcases P.map_eq_or_exists_map_eq_mul hw₁_comap with ⟨heq, _⟩ | ⟨_, _, hq1, _, _⟩
      · exfalso
        have hEq : w₁.asIdeal = w₁.asIdeal * w₂.asIdeal := heq.symm.trans hmul
        have hnorm := congrArg Ideal.absNorm hEq
        rw [map_mul] at hnorm
        have h1 : w₂.asIdeal.absNorm = 1 :=
          Nat.eq_of_mul_eq_mul_left (zero_lt_one.trans w₁.one_lt_q) (by simpa using hnorm.symm)
        exact w₂.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h1)
      · exact hq1
    -- Since `w₁.q = q.q`, the residue map `𝓞 k / q →+* 𝓞 P.F / w₁` is surjective, giving a root of `X^2 - X + c`.
    let resMap : (𝓞 k ⧸ q.asIdeal) →+* (𝓞 P.F ⧸ w₁.asIdeal) :=
      Ideal.Quotient.lift q.asIdeal ((Ideal.Quotient.mk w₁.asIdeal).comp ι)
        fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.2 (by rwa [← Ideal.mem_comap, hw₁_comap])
    have h_res_inj : Function.Injective resMap := by
      rw [RingHom.injective_iff_ker_eq_bot]
      ext y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      simp only [RingHom.mem_ker, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mk w₁.asIdeal (ι x) = 0 ↔ x ∈ q.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hw₁_comap]
    have h_res_surj : Function.Surjective resMap := by
      have : Finite (𝓞 k ⧸ q.asIdeal) := q.asIdeal.finiteQuotientOfFreeOfNeBot q.ne_bot
      have : Finite (𝓞 P.F ⧸ w₁.asIdeal) := w₁.asIdeal.finiteQuotientOfFreeOfNeBot w₁.ne_bot
      have : Fintype (𝓞 k ⧸ q.asIdeal) := Fintype.ofFinite _
      have : Fintype (𝓞 P.F ⧸ w₁.asIdeal) := Fintype.ofFinite _
      have hcard : Fintype.card (𝓞 k ⧸ q.asIdeal) = Fintype.card (𝓞 P.F ⧸ w₁.asIdeal) := by
        have h1 : q.asIdeal.absNorm = w₁.asIdeal.absNorm := hw₁_q.symm
        rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot, Submodule.cardQuot,
          AddSubgroup.index_eq_card, AddSubgroup.index_eq_card] at h1
        change Nat.card (𝓞 k ⧸ q.asIdeal) = Nat.card (𝓞 P.F ⧸ w₁.asIdeal) at h1
        rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
      exact ((Fintype.bijective_iff_injective_and_card resMap).2 ⟨h_res_inj, hcard⟩).2
    obtain ⟨y, hy⟩ := h_res_surj (Ideal.Quotient.mk w₁.asIdeal P.betaF)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx_sub : ι x - P.betaF ∈ w₁.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      exact sub_eq_zero.2 hy
    have h_root : x ^ 2 - x + P.four_dvd_one_add_δ.choose ∈ q.asIdeal := by
      rw [← hw₁_comap, Ideal.mem_comap, map_add, map_sub, map_pow]
      have hdiff : ι x ^ 2 - ι x + ι P.four_dvd_one_add_δ.choose =
          (ι x - P.betaF) * (ι x + P.betaF - 1) := by
        linear_combination P.betaF_sq_eq
      rw [hdiff]
      exact w₁.asIdeal.mul_mem_right _ hx_sub
    rw [P.quadChar_apply_prime, New.quadCharPrime, ite_eq_right hδ_not,
      dite_eq_left P.four_dvd_one_add_δ, ite_eq_left ⟨x, h_root⟩]

/-- **Inertia biconditional (all totally real `k`, including `q ∣ 2` and `q ∣ d_k`):**
`P.quadChar q.asIdeal = -1` iff `q` is inert in `P.F = k(√−δ)`, i.e. `q.asIdeal 𝓞 P.F` is prime. -/
theorem quadChar_eq_neg_one_iff_inert (P : Parameters k) (q : FinPlace k) :
    P.quadChar q.asIdeal = -1 ↔ (q.asIdeal.map (algebraMap (𝓞 k) (𝓞 P.F))).IsPrime := by
  let ι := algebraMap (𝓞 k) (𝓞 P.F)
  constructor
  · intro hm1
    have h_inj_kF : Function.Injective ι := fun a b hab ↦
      RingOfIntegers.ext ((algebraMap k P.F).injective (congrArg ((↑) : 𝓞 P.F → P.F) hab))
    obtain ⟨W, -, hW_prime, hW_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (R := 𝓞 k) (S := 𝓞 P.F) q.asIdeal ⊥ (by simp)
    have hW_ne : W ≠ ⊥ := fun hbot ↦ q.ne_bot (by
      rw [← hW_over, hbot]; exact Ideal.comap_bot_of_injective ι h_inj_kF)
    let w : FinPlace P.F := ⟨W, hW_prime, hW_ne⟩
    rcases P.map_eq_or_exists_map_eq_mul (w := w) hW_over with ⟨heq, _⟩ | ⟨w', hmul, _, _, _⟩
    · rw [heq]; exact w.isPrime
    · exfalso
      by_cases hww' : w = w'
      · subst hww'
        rw [← sq] at hmul
        have h0 := (P.quadChar_eq_zero_iff_ramified q).2 ⟨w, hmul⟩
        rw [hm1] at h0; norm_num at h0
      · have h1 := (P.quadChar_eq_one_iff_splits q).2 ⟨w, w', hww', hmul⟩
        rw [hm1] at h1; norm_num at h1
  · intro hprime
    rcases P.quadChar_prime_values q with h0 | h1 | hm1
    · exfalso
      obtain ⟨w, hw⟩ := (P.quadChar_eq_zero_iff_ramified q).1 h0
      rw [hw] at hprime
      have hle : w.asIdeal ≤ w.asIdeal ^ 2 := hprime.le_of_pow_le le_rfl
      have hnorm := Ideal.absNorm_dvd_absNorm_of_le hle
      rw [map_pow, sq] at hnorm
      have h1 : w.asIdeal.absNorm = 1 :=
        Nat.eq_of_mul_eq_mul_left (zero_lt_one.trans w.one_lt_q)
          (by
            have hle' : w.asIdeal.absNorm * w.asIdeal.absNorm ≤ w.asIdeal.absNorm :=
              Nat.le_of_dvd (zero_lt_one.trans w.one_lt_q) hnorm
            nlinarith [w.one_lt_q])
      exact w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h1)
    · exfalso
      obtain ⟨w₁, w₂, hne, hmul⟩ := (P.quadChar_eq_one_iff_splits q).1 h1
      rw [hmul] at hprime
      rcases hprime.mul_le.1 le_rfl with hle1 | hle2
      · have hnorm := Ideal.absNorm_dvd_absNorm_of_le hle1
        rw [map_mul] at hnorm
        have hle' := Nat.le_of_dvd (zero_lt_one.trans w₁.one_lt_q) hnorm
        have hpos2 : 1 < w₂.asIdeal.absNorm := w₂.one_lt_q
        nlinarith [w₁.one_lt_q]
      · have hnorm := Ideal.absNorm_dvd_absNorm_of_le hle2
        rw [map_mul] at hnorm
        have hle' := Nat.le_of_dvd (zero_lt_one.trans w₂.one_lt_q) hnorm
        have hpos1 : 1 < w₁.asIdeal.absNorm := w₁.one_lt_q
        nlinarith [w₂.one_lt_q]
    · exact hm1

/-- **Complex-conjugation splitting biconditional (all totally real `k`):** for any prime `w` of
`P.F = k(√−δ)` lying above `q : FinPlace k`, `P.quadChar q.asIdeal = 1 ↔ star w ≠ w`. -/
theorem quadChar_eq_one_iff_star_ne (P : Parameters k) {q : FinPlace k} {w : FinPlace P.F}
    (hw : w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) = q.asIdeal) :
    P.quadChar q.asIdeal = 1 ↔ star w ≠ w := by
  let ι := algebraMap (𝓞 k) (𝓞 P.F)
  have hstar_comap : (star w).asIdeal.comap ι = q.asIdeal := by
    ext a
    simp only [Ideal.mem_comap, mem_star_place]
    rw [P.star_algebraMap_k_F, ← Ideal.mem_comap, hw]
  constructor
  · intro h1 hstar
    obtain ⟨w₁, w₂, hne, hmul⟩ := (P.quadChar_eq_one_iff_splits q).1 h1
    have hδ_not : P.δ ∉ q.asIdeal := fun hmem ↦ by
      have h0 : P.quadChar q.asIdeal = 0 := by
        rw [P.quadChar_apply_prime]
        exact (New.quadCharPrime_eq_zero_iff P.four_dvd_one_add_δ q).2 hmem
      rw [h1] at h0; norm_num at h0
    have hw_q : w.q = q.q := by
      rcases P.map_eq_or_exists_map_eq_mul hw with ⟨heq, _⟩ | ⟨_, _, hq1, _, _⟩
      · exfalso
        have hm1 := (P.quadChar_eq_neg_one_iff_inert q).2 (heq ▸ w.isPrime)
        rw [h1] at hm1; norm_num at hm1
      · exact hq1
    -- Since `w.q = q.q`, pick `x : 𝓞 k` with `ι x ≡ P.betaF mod w.asIdeal`.
    let resMap : (𝓞 k ⧸ q.asIdeal) →+* (𝓞 P.F ⧸ w.asIdeal) :=
      Ideal.Quotient.lift q.asIdeal ((Ideal.Quotient.mk w.asIdeal).comp ι)
        fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.2 (by rwa [← Ideal.mem_comap, hw])
    have h_res_inj : Function.Injective resMap := by
      rw [RingHom.injective_iff_ker_eq_bot]
      ext y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      simp only [RingHom.mem_ker, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mk w.asIdeal (ι x) = 0 ↔ x ∈ q.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hw]
    have h_res_surj : Function.Surjective resMap := by
      have : Finite (𝓞 k ⧸ q.asIdeal) := q.asIdeal.finiteQuotientOfFreeOfNeBot q.ne_bot
      have : Finite (𝓞 P.F ⧸ w.asIdeal) := w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
      have : Fintype (𝓞 k ⧸ q.asIdeal) := Fintype.ofFinite _
      have : Fintype (𝓞 P.F ⧸ w.asIdeal) := Fintype.ofFinite _
      have hcard : Fintype.card (𝓞 k ⧸ q.asIdeal) = Fintype.card (𝓞 P.F ⧸ w.asIdeal) := by
        have h1' : q.asIdeal.absNorm = w.asIdeal.absNorm := hw_q.symm
        rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot, Submodule.cardQuot,
          AddSubgroup.index_eq_card, AddSubgroup.index_eq_card] at h1'
        change Nat.card (𝓞 k ⧸ q.asIdeal) = Nat.card (𝓞 P.F ⧸ w.asIdeal) at h1'
        rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1'
      exact ((Fintype.bijective_iff_injective_and_card resMap).2 ⟨h_res_inj, hcard⟩).2
    obtain ⟨y, hy⟩ := h_res_surj (Ideal.Quotient.mk w.asIdeal P.betaF)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx_sub : ι x - P.betaF ∈ w.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      exact sub_eq_zero.2 hy
    have hx_star : ι x - star P.betaF ∈ w.asIdeal := by
      have hmem : star (ι x - P.betaF) ∈ w.asIdeal := by
        rw [← mem_star_place, hstar]; exact hx_sub
      rwa [star_sub, P.star_algebraMap_k_F] at hmem
    have hrF_in : P.rFInt ∈ w.asIdeal := by
      have hsub := w.asIdeal.sub_mem hx_star hx_sub
      have hEq : (ι x - star P.betaF) - (ι x - P.betaF) = P.rFInt := by
        have hst : star P.betaF = 1 - P.betaF := eq_sub_of_add_eq' P.betaF_add_star
        rw [hst, rFInt]; ring
      rwa [hEq] at hsub
    have hδ_in_w : ι P.δ ∈ w.asIdeal := by
      have h1' : P.rFInt ^ 2 ∈ w.asIdeal := by rw [sq]; exact w.asIdeal.mul_mem_left _ hrF_in
      rw [P.rFInt_sq] at h1'
      simpa using w.asIdeal.neg_mem h1'
    exact hδ_not (by rwa [← hw])
  · intro hstar_ne
    have hmap_le1 : q.asIdeal.map ι ≤ w.asIdeal := Ideal.map_le_iff_le_comap.2 hw.ge
    have hmap_le2 : q.asIdeal.map ι ≤ (star w).asIdeal := Ideal.map_le_iff_le_comap.2 hstar_comap.ge
    have hcop : w.asIdeal ⊔ (star w).asIdeal = ⊤ :=
      w.isMaximal.coprime_of_ne (star w).isMaximal
        (fun h ↦ hstar_ne (IsDedekindDomain.HeightOneSpectrum.ext h.symm))
    have hle_mul : q.asIdeal.map ι ≤ w.asIdeal * (star w).asIdeal := by
      rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.2 hcop)]
      exact le_inf hmap_le1 hmap_le2
    obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.2 hle_mul
    have hw_q : w.q = q.q := by
      rcases P.map_eq_or_exists_map_eq_mul hw with ⟨heq, _⟩ | ⟨_, _, hq1, _, _⟩
      · exfalso
        have hle : w.asIdeal ≤ (star w).asIdeal := heq ▸ hmap_le2
        have heqw := w.isMaximal.eq_of_le (star w).isPrime.ne_top hle
        exact hstar_ne (IsDedekindDomain.HeightOneSpectrum.ext heqw.symm)
      · exact hq1
    have hsw_q : (star w).q = q.q := by
      rcases P.map_eq_or_exists_map_eq_mul hstar_comap with ⟨heq, _⟩ | ⟨_, _, hq1, _, _⟩
      · exfalso
        have hle : (star w).asIdeal ≤ w.asIdeal := heq ▸ hmap_le1
        have heqw := (star w).isMaximal.eq_of_le w.isPrime.ne_top hle
        exact hstar_ne (IsDedekindDomain.HeightOneSpectrum.ext heqw)
      · exact hq1
    have hK_norm : K.absNorm = 1 := by
      have h1 := congrArg Ideal.absNorm hK
      rw [P.absNorm_map_F, map_mul, map_mul] at h1
      change q.q ^ 2 = w.q * (star w).q * K.absNorm at h1
      rw [hw_q, hsw_q, ← sq] at h1
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (zero_lt_one.trans q.one_lt_q) 2)
        (by simpa using h1.symm)
    rw [Ideal.absNorm_eq_one_iff.1 hK_norm, Ideal.mul_top] at hK
    exact (P.quadChar_eq_one_iff_splits q).2 ⟨w, star w, hstar_ne.symm, hK⟩

/-- **Norm-square inertia biconditional (all totally real `k`):** for any prime `w` of `P.F` lying
over `q : FinPlace k`, `P.quadChar q.asIdeal = -1 ↔ w.q = q.q ^ 2`. -/
theorem quadChar_eq_neg_one_iff_q_eq_sq (P : Parameters k) {q : FinPlace k} {w : FinPlace P.F}
    (hw : w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) = q.asIdeal) :
    P.quadChar q.asIdeal = -1 ↔ w.q = q.q ^ 2 := by
  rw [P.quadChar_eq_neg_one_iff_inert q]
  rcases P.map_eq_or_exists_map_eq_mul hw with ⟨heq, hsq⟩ | ⟨w', hmul, hw_q, _, _⟩
  · rw [heq]
    exact ⟨fun _ ↦ hsq, fun _ ↦ w.isPrime⟩
  · have hneq : w.q ≠ q.q ^ 2 := by
      rw [hw_q]; nlinarith [q.one_lt_q]
    have hnot : ¬(q.asIdeal.map (algebraMap (𝓞 k) (𝓞 P.F))).IsPrime := by
      intro hp
      rw [hmul] at hp
      rcases hp.mul_le.1 le_rfl with hle1 | hle2
      · have hnorm := Ideal.absNorm_dvd_absNorm_of_le hle1
        rw [map_mul] at hnorm
        have hle' := Nat.le_of_dvd (zero_lt_one.trans w.one_lt_q) hnorm
        nlinarith [w.one_lt_q, w'.one_lt_q]
      · have hnorm := Ideal.absNorm_dvd_absNorm_of_le hle2
        rw [map_mul] at hnorm
        have hle' := Nat.le_of_dvd (zero_lt_one.trans w'.one_lt_q) hnorm
        nlinarith [w.one_lt_q, w'.one_lt_q]
    exact ⟨fun h ↦ absurd h hnot, fun h ↦ absurd h hneq⟩

/-- **Degree-one relative norm biconditional (all totally real `k`):** for any prime `w` of `P.F`
lying over `q : FinPlace k`, `P.quadChar q.asIdeal ≠ -1 ↔ w.q = q.q`. -/
theorem quadChar_ne_neg_one_iff_q_eq (P : Parameters k) {q : FinPlace k} {w : FinPlace P.F}
    (hw : w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) = q.asIdeal) :
    P.quadChar q.asIdeal ≠ -1 ↔ w.q = q.q := by
  rw [ne_eq, P.quadChar_eq_neg_one_iff_q_eq_sq hw]
  rcases P.map_eq_or_exists_map_eq_mul hw with ⟨_, hsq⟩ | ⟨_, _, hq, _, _⟩
  · rw [hsq]
    have hne : q.q ^ 2 ≠ q.q := by nlinarith [q.one_lt_q]
    simp [hne]
  · rw [hq]
    have hne : q.q ≠ q.q ^ 2 := by nlinarith [q.one_lt_q]
    simp [hne]

/-- **Complete-splitting biconditional in `P.F = k(√−δ)` (all totally real `k`):**
a rational prime `p` splits completely in `P.F` iff `p` splits completely in `k` AND every prime
`q ∣ p` of `k` has `P.quadChar q.asIdeal = 1`. -/
theorem splitsCompletely_F_iff (P : Parameters k) {p : ℕ} (hp : p.Prime) :
    SplitsCompletely P.F p ↔
      SplitsCompletely k p ∧ ∀ q ∈ finPlacesAbove k p, P.quadChar q.asIdeal = 1 := by
  let ι := algebraMap (𝓞 k) (𝓞 P.F)
  have h_inj_kF : Function.Injective ι := fun a b hab ↦
    RingOfIntegers.ext ((algebraMap k P.F).injective (congrArg ((↑) : 𝓞 P.F → P.F) hab))
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h_spl
    have h_each (q : FinPlace k) (hq : (p : 𝓞 k) ∈ q.asIdeal) :
        (q.q = p ∧ (p : 𝓞 k) ∉ q.asIdeal ^ 2) ∧ P.quadChar q.asIdeal = 1 := by
      have h0 : P.localWeight q 1 = 0 :=
        P.localWeight_eq_zero_of_splitsCompletely hp h_spl ((mem_finPlacesAbove_iff hp).2 hq) 1
      rw [Parameters.localWeight, ite_eq_right one_ne_zero] at h0
      have h_inner : (if q.asIdeal.inertiaDeg ℤ ∣ 1 then
          (P.quadChar q.asIdeal ^ (1 / q.asIdeal.inertiaDeg ℤ)).re /
            (q.asIdeal.ramificationIdx ℤ : ℝ)
        else 0) = 1 := by linarith
      have hf1 : q.asIdeal.inertiaDeg ℤ = 1 := by
        by_contra hne
        have hndvd : ¬q.asIdeal.inertiaDeg ℤ ∣ 1 := fun hd ↦ hne (Nat.dvd_one.1 hd)
        rw [ite_eq_right hndvd] at h_inner
        norm_num at h_inner
      rw [ite_eq_left (hf1 ▸ dvd_rfl), hf1, Nat.div_one, pow_one] at h_inner
      have he_pos : (1 : ℝ) ≤ (q.asIdeal.ramificationIdx ℤ : ℝ) := by
        exact_mod_cast q.asIdeal.ramificationIdx_pos ℤ
      have hre_le : (P.quadChar q.asIdeal).re ≤ 1 :=
        (Complex.re_le_norm _).trans (P.norm_quadChar_le_one q.asIdeal)
      have hre_eq : (P.quadChar q.asIdeal).re = (q.asIdeal.ramificationIdx ℤ : ℝ) :=
        (div_eq_one_iff_eq (by linarith)).1 h_inner
      have he1 : q.asIdeal.ramificationIdx ℤ = 1 := by
        have hle : (q.asIdeal.ramificationIdx ℤ : ℝ) ≤ 1 := hre_eq ▸ hre_le
        have hnat : q.asIdeal.ramificationIdx ℤ ≤ 1 := by exact_mod_cast hle
        have hpos : 0 < q.asIdeal.ramificationIdx ℤ := q.asIdeal.ramificationIdx_pos ℤ
        omega
      have hre1 : (P.quadChar q.asIdeal).re = 1 := by rw [hre_eq, he1, Nat.cast_one]
      have hqc1 : P.quadChar q.asIdeal = 1 := by
        rcases P.quadChar_prime_values q with h | h | h
        · rw [h] at hre1; norm_num at hre1
        · exact h
        · rw [h] at hre1; norm_num at hre1
      have hq_p : q.q = p := by rw [q.q_eq_pow_inertiaDeg hq, hf1, pow_one]
      have hnsq : (p : 𝓞 k) ∉ q.asIdeal ^ 2 := by
        intro hmem2
        have hdvd2 : q.asIdeal ^ 2 ∣ Ideal.span {(p : 𝓞 k)} :=
          Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hmem2)
        have hmult := ramificationIdx_eq_multiplicity_natCast hq
        have hfin_m : FiniteMultiplicity q.asIdeal (Ideal.span {(p : 𝓞 k)}) :=
          FiniteMultiplicity.of_prime_left q.prime (by simp [hp.ne_zero])
        have h2le : 2 ≤ multiplicity q.asIdeal (Ideal.span {(p : 𝓞 k)}) :=
          hfin_m.le_multiplicity_of_pow_dvd hdvd2
        omega
      exact ⟨⟨hq_p, hnsq⟩, hqc1⟩
    exact ⟨fun q hq ↦ (h_each q hq).1, fun q hq ↦ (h_each q ((mem_finPlacesAbove_iff hp).1 hq)).2⟩
  · rintro ⟨h_spl_k, h_qc⟩ w hw
    have hw_comap_prime : (w.asIdeal.comap ι).IsPrime := Ideal.comap_isPrime ι w.asIdeal
    have hw_comap_ne_bot : w.asIdeal.comap ι ≠ ⊥ := by
      intro hbot
      have hp_in : (p : 𝓞 k) ∈ w.asIdeal.comap ι := by
        change ι (p : 𝓞 k) ∈ w.asIdeal
        simpa only [map_natCast] using hw
      rw [hbot, Ideal.mem_bot] at hp_in
      exact hp.ne_zero (Nat.cast_eq_zero.1 hp_in)
    let q : FinPlace k := ⟨w.asIdeal.comap ι, hw_comap_prime, hw_comap_ne_bot⟩
    have hp_mem_q : (p : 𝓞 k) ∈ q.asIdeal := by
      change ι (p : 𝓞 k) ∈ w.asIdeal
      simpa only [map_natCast] using hw
    have hq_mem : q ∈ finPlacesAbove k p := (mem_finPlacesAbove_iff hp).2 hp_mem_q
    have hq_p : q.q = p := h_spl_k.q_eq hp_mem_q
    have hq_nsq : (p : 𝓞 k) ∉ q.asIdeal ^ 2 := h_spl_k.notMem_sq hp_mem_q
    have hqc1 : P.quadChar q.asIdeal = 1 := h_qc q hq_mem
    have hw_q : w.q = p := by
      rw [← hq_p]
      exact (P.quadChar_ne_neg_one_iff_q_eq (q := q) rfl).1 (by rw [hqc1]; norm_num)
    refine ⟨hw_q, ?_⟩
    -- Factor `(p) = q * K` in `𝓞 k` with `q ∤ K`, then `(p) 𝓞 P.F = w₁ * w₂ * (K 𝓞 P.F)` is squarefree at `w`.
    obtain ⟨w₁, w₂, hne12, hmul⟩ := (P.quadChar_eq_one_iff_splits q).1 hqc1
    obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hp_mem_q)
    have hK_not_le : ¬K ≤ q.asIdeal := fun hle ↦ by
      have hmul_le : q.asIdeal * K ≤ q.asIdeal ^ 2 := by
        rw [sq]; exact Ideal.mul_mono le_rfl hle
      exact hq_nsq (hmul_le (hK ▸ Ideal.subset_span rfl))
    have hK_cop : K ⊔ q.asIdeal = ⊤ := by
      by_contra hnt
      have hle : q.asIdeal ≤ K ⊔ q.asIdeal := le_sup_right
      have heq := q.isMaximal.eq_of_le hnt hle
      exact hK_not_le (le_sup_left.trans heq.symm.le)
    have hK_map_not_le : ¬K.map ι ≤ w.asIdeal := fun hle ↦ by
      have h1 : K ≤ w.asIdeal.comap ι := Ideal.map_le_iff_le_comap.1 hle
      exact hK_not_le h1
    have hspan_F : Ideal.span {(p : 𝓞 P.F)} = w₁.asIdeal * w₂.asIdeal * K.map ι := by
      have h1 := congrArg (Ideal.map ι) hK
      rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_mul, hmul] at h1
      exact h1
    intro hp_sq
    have hdvd_sq : w.asIdeal ^ 2 ∣ w₁.asIdeal * w₂.asIdeal * K.map ι := by
      rw [← hspan_F]
      exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hp_sq)
    have hw_not_K : ¬w.asIdeal ∣ K.map ι := fun hd ↦ hK_map_not_le (Ideal.le_of_dvd hd)
    have hw_dvd_12 : w.asIdeal ∣ w₁.asIdeal * w₂.asIdeal := by
      have h1 : w.asIdeal ∣ w₁.asIdeal * w₂.asIdeal * K.map ι :=
        (dvd_pow_self w.asIdeal two_ne_zero).trans hdvd_sq
      exact (w.prime.dvd_or_dvd h1).resolve_right hw_not_K
    rcases w.prime.dvd_or_dvd hw_dvd_12 with hd1 | hd2
    · have hw_eq : w.asIdeal = w₁.asIdeal :=
        w₁.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hd1) |>.symm
      rw [hw_eq] at hdvd_sq hw_not_K
      have h1 : w₁.asIdeal ∣ w₂.asIdeal * K.map ι := by
        rw [sq, mul_assoc] at hdvd_sq
        exact (mul_dvd_mul_iff_left w₁.ne_bot).1 hdvd_sq
      rcases w₁.prime.dvd_or_dvd h1 with hd12 | hdK
      · have hEq := w₂.isMaximal.eq_of_le w₁.isPrime.ne_top (Ideal.le_of_dvd hd12)
        exact hne12 (IsDedekindDomain.HeightOneSpectrum.ext hEq.symm)
      · exact hw_not_K hdK
    · have hw_eq : w.asIdeal = w₂.asIdeal :=
        w₂.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hd2) |>.symm
      rw [hw_eq] at hdvd_sq hw_not_K
      have h1 : w₂.asIdeal ∣ w₁.asIdeal * K.map ι := by
        rw [sq, mul_comm w₁.asIdeal w₂.asIdeal, mul_assoc] at hdvd_sq
        exact (mul_dvd_mul_iff_left w₂.ne_bot).1 hdvd_sq
      rcases w₂.prime.dvd_or_dvd h1 with hd21 | hdK
      · have hEq := w₁.isMaximal.eq_of_le w₂.isPrime.ne_top (Ideal.le_of_dvd hd21)
        exact hne12 (IsDedekindDomain.HeightOneSpectrum.ext hEq)
      · exact hw_not_K hdK

/-- **Local-weight vanishing biconditional (all totally real `k`):** for a rational prime `p`,
`P.localWeight q e = 0` for all `q ∣ p` and all `e : ℕ` iff `SplitsCompletely P.F p`. -/
theorem localWeight_eq_zero_forall_iff (P : Parameters k) {p : ℕ} (hp : p.Prime) :
    (∀ q ∈ finPlacesAbove k p, ∀ e : ℕ, P.localWeight q e = 0) ↔ SplitsCompletely P.F p := by
  constructor
  · intro hall
    rw [P.splitsCompletely_F_iff hp]
    have : Fact p.Prime := ⟨hp⟩
    have h_each (q : FinPlace k) (hq : (p : 𝓞 k) ∈ q.asIdeal) :
        (q.q = p ∧ (p : 𝓞 k) ∉ q.asIdeal ^ 2) ∧ P.quadChar q.asIdeal = 1 := by
      have h0 : P.localWeight q 1 = 0 := hall q ((mem_finPlacesAbove_iff hp).2 hq) 1
      rw [Parameters.localWeight, ite_eq_right one_ne_zero] at h0
      have h_inner : (if q.asIdeal.inertiaDeg ℤ ∣ 1 then
          (P.quadChar q.asIdeal ^ (1 / q.asIdeal.inertiaDeg ℤ)).re /
            (q.asIdeal.ramificationIdx ℤ : ℝ)
        else 0) = 1 := by linarith
      have hf1 : q.asIdeal.inertiaDeg ℤ = 1 := by
        by_contra hne
        have hndvd : ¬q.asIdeal.inertiaDeg ℤ ∣ 1 := fun hd ↦ hne (Nat.dvd_one.1 hd)
        rw [ite_eq_right hndvd] at h_inner
        norm_num at h_inner
      rw [ite_eq_left (hf1 ▸ dvd_rfl), hf1, Nat.div_one, pow_one] at h_inner
      have he_pos : (1 : ℝ) ≤ (q.asIdeal.ramificationIdx ℤ : ℝ) := by
        exact_mod_cast q.asIdeal.ramificationIdx_pos ℤ
      have hre_le : (P.quadChar q.asIdeal).re ≤ 1 :=
        (Complex.re_le_norm _).trans (P.norm_quadChar_le_one q.asIdeal)
      have hre_eq : (P.quadChar q.asIdeal).re = (q.asIdeal.ramificationIdx ℤ : ℝ) :=
        (div_eq_one_iff_eq (by linarith)).1 h_inner
      have he1 : q.asIdeal.ramificationIdx ℤ = 1 := by
        have hle : (q.asIdeal.ramificationIdx ℤ : ℝ) ≤ 1 := hre_eq ▸ hre_le
        have hnat : q.asIdeal.ramificationIdx ℤ ≤ 1 := by exact_mod_cast hle
        have hpos : 0 < q.asIdeal.ramificationIdx ℤ := q.asIdeal.ramificationIdx_pos ℤ
        omega
      have hre1 : (P.quadChar q.asIdeal).re = 1 := by rw [hre_eq, he1, Nat.cast_one]
      have hqc1 : P.quadChar q.asIdeal = 1 := by
        rcases P.quadChar_prime_values q with h | h | h
        · rw [h] at hre1; norm_num at hre1
        · exact h
        · rw [h] at hre1; norm_num at hre1
      have hq_p : q.q = p := by rw [q.q_eq_pow_inertiaDeg hq, hf1, pow_one]
      have hnsq : (p : 𝓞 k) ∉ q.asIdeal ^ 2 := by
        intro hmem2
        have hdvd2 : q.asIdeal ^ 2 ∣ Ideal.span {(p : 𝓞 k)} :=
          Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hmem2)
        have hmult := ramificationIdx_eq_multiplicity_natCast hq
        have hfin_m : FiniteMultiplicity q.asIdeal (Ideal.span {(p : 𝓞 k)}) :=
          FiniteMultiplicity.of_prime_left q.prime (by simp [hp.ne_zero])
        have h2le : 2 ≤ multiplicity q.asIdeal (Ideal.span {(p : 𝓞 k)}) :=
          hfin_m.le_multiplicity_of_pow_dvd hdvd2
        omega
      exact ⟨⟨hq_p, hnsq⟩, hqc1⟩
    exact ⟨fun q hq ↦ (h_each q hq).1, fun q hq ↦ (h_each q ((mem_finPlacesAbove_iff hp).1 hq)).2⟩
  · intro h_spl q hq e
    exact P.localWeight_eq_zero_of_splitsCompletely hp h_spl hq e

/-- If `q : FinPlace k` splits in `P.F = k(√−δ)` (`P.quadChar q.asIdeal = 1`), then no finite
place `wE` of the cyclotomic tower `P.E s = P.F(ζ_{q₁})` lying above `q` is fixed by complex
conjugation (`star wE ≠ wE`). -/
theorem star_ne_of_quadChar_eq_one_E (P : Parameters k) {s : ℕ} {q : FinPlace k}
    {wE : FinPlace (P.E s)}
    (hwE : wE.asIdeal.comap (algebraMap (𝓞 k) (𝓞 (P.E s))) = q.asIdeal)
    (h1 : P.quadChar q.asIdeal = 1) :
    star wE ≠ wE := by
  let ιFE := algebraMap (𝓞 P.F) (𝓞 (P.E s))
  have hcomp : algebraMap (𝓞 k) (𝓞 (P.E s)) = ιFE.comp (algebraMap (𝓞 k) (𝓞 P.F)) := by
    ext a
    exact IsScalarTower.algebraMap_apply k P.F (P.E s) (a : k)
  have hwF_prime : (wE.asIdeal.comap ιFE).IsPrime := Ideal.comap_isPrime ιFE wE.asIdeal
  have hwF_ne : wE.asIdeal.comap ιFE ≠ ⊥ := by
    intro hbot
    apply q.ne_bot
    rw [← hwE, hcomp, ← Ideal.comap_comap, hbot]
    have h_inj : Function.Injective (algebraMap (𝓞 k) (𝓞 P.F)) := fun a b hab ↦
      RingOfIntegers.ext ((algebraMap k P.F).injective (congrArg ((↑) : 𝓞 P.F → P.F) hab))
    exact Ideal.comap_bot_of_injective _ h_inj
  let wF : FinPlace P.F := ⟨wE.asIdeal.comap ιFE, hwF_prime, hwF_ne⟩
  have hwF_comap : wF.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) = q.asIdeal := by
    rw [← hwE, hcomp, ← Ideal.comap_comap]
  have hstar_F : star wF ≠ wF := (P.quadChar_eq_one_iff_star_ne hwF_comap).1 h1
  intro hstar_E
  apply hstar_F
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext x
  rw [mem_star_place]
  have hmap_star : ιFE (star x) = star (ιFE x) := by
    apply RingOfIntegers.ext
    change algebraMap P.F (P.E s) (star (x : P.F)) = star (algebraMap P.F (P.E s) (x : P.F))
    obtain ⟨ψ⟩ : Nonempty (P.E s →+* ℂ) := inferInstance
    apply ψ.injective
    rw [map_star_complex, ← RingHom.comp_apply, map_star_complex]
    rfl
  change ιFE (star x) ∈ wE.asIdeal ↔ ιFE x ∈ wE.asIdeal
  rw [hmap_star, ← mem_star_place, hstar_E]

/-- Contrapositive of `star_ne_of_quadChar_eq_one_E`: if a finite place `wE` of `P.E s` lying above
`q : FinPlace k` satisfies `star wE = wE`, then `P.quadChar q.asIdeal ≠ 1`. -/
theorem quadChar_ne_one_of_star_eq_E (P : Parameters k) {s : ℕ} {q : FinPlace k}
    {wE : FinPlace (P.E s)}
    (hwE : wE.asIdeal.comap (algebraMap (𝓞 k) (𝓞 (P.E s))) = q.asIdeal)
    (hstar : star wE = wE) :
    P.quadChar q.asIdeal ≠ 1 := fun h1 ↦
  P.star_ne_of_quadChar_eq_one_E hwE h1 hstar

private lemma frobAtGal_pow_F_comp_k (P : Parameters k) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k) (i₀ : P.F →+* ℂ) (e : ℕ) :
    let ς : InfinitePlace k := InfinitePlace.mk (i₀.comp (algebraMap k P.F))
    let L := galoisClosureC P.F
    let emb : P.F →+* ℂ :=
      L.val.toRingHom.comp ((frobAtGal L ^ e).toRingHom.comp (toGaloisClosureC P.F i₀).toRingHom)
    emb.comp (algebraMap k P.F) = (frobPlace k e ς).embedding := by
  intro ς L emb
  let φ : Gal(L / ℚ) := frobAtGal L ^ e
  have hς_emb : ς.embedding = i₀.comp (algebraMap k P.F) := by
    have h_isReal := NumberField.IsTotallyReal.complexEmbedding_isReal ς.embedding
    rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding ς) with h | h
    · exact h
    · rw [ComplexEmbedding.isReal_iff.1 h_isReal] at h; exact h
  let Fk := galoisClosureC k
  let e₁ : k →+* PadicAlgCl p :=
    (padicEmbOfPlace L).toRingHom.comp
      ((φ.toAlgHom.comp (toGaloisClosureC P.F i₀)).toRingHom.comp (algebraMap k P.F))
  let e₂ : k →+* PadicAlgCl p :=
    (padicEmbOfPlace Fk).toRingHom.comp
      (toGaloisClosureC k (frobPlace k e ς).embedding).toRingHom
  have h_cong (x : 𝓞 k) : (intQpBar p).valuation (e₁ x - e₂ x) < 1 := by
    have h_norm_lt : ‖e₁ x - e₂ x‖ < 1 := by
      rw [← norm_algebraMap' ℂ_[p] (e₁ x - e₂ x), map_sub]
      have hm1 : algebraMap (PadicAlgCl p) ℂ_[p] (e₁ x) = ιₚ (emb (algebraMap k P.F x)) :=
        algebraMap_padicEmbOfPlace L _
      have hm2 : algebraMap (PadicAlgCl p) ℂ_[p] (e₂ x) =
          ιₚ ((frobPlace k e ς).embedding (x : k)) :=
        algebraMap_padicEmbOfPlace Fk _
      rw [hm1, hm2, ← map_sub]
      let xL : 𝓞 L := ⟨toGaloisClosureC P.F i₀ (algebraMap k P.F x),
        x.2.map ((toGaloisClosureC P.F i₀).toRingHom.comp (algebraMap k P.F)).toIntAlgHom⟩
      have hL_frob : ‖ιₚ (emb (algebraMap k P.F x) - (ς.embedding (x : k)) ^ (p ^ e))‖ < 1 := by
        have h := frobAtGal_pow_spec L e xL
        have hval : (xL : ℂ) = ς.embedding (x : k) := by
          change i₀ (algebraMap k P.F x) = _
          rw [hς_emb]; rfl
        rw [hval] at h
        exact h
      let xF : 𝓞 Fk := ⟨toGaloisClosureC k ς.embedding (x : k),
        x.2.map (toGaloisClosureC k ς.embedding).toRingHom.toIntAlgHom⟩
      have hF_frob : ‖ιₚ ((frobPlace k e ς).embedding (x : k) - (ς.embedding (x : k)) ^ (p ^ e))‖ < 1 := by
        have h := frobAtGal_pow_spec Fk e xF
        rw [frobPlace_embedding]
        exact h
      have hsub : emb (algebraMap k P.F x) - (frobPlace k e ς).embedding (x : k) =
          (emb (algebraMap k P.F x) - (ς.embedding (x : k)) ^ (p ^ e)) +
          -((frobPlace k e ς).embedding (x : k) - (ς.embedding (x : k)) ^ (p ^ e)) := by ring
      rw [hsub, map_add, map_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt hL_frob (by rw [norm_neg]; exact hF_frob))
    by_cases hz : e₁ x - e₂ x = 0
    · simp [hz]
    · have h_not_inv : (e₁ x - e₂ x)⁻¹ ∉ intQpBar p := by
        intro hmem
        have hle : ‖(e₁ x - e₂ x)⁻¹‖ ≤ 1 := hmem
        rw [_root_.norm_inv] at hle
        exact not_lt_of_ge ((inv_le_one₀ (norm_pos_iff.2 hz)).1 hle) h_norm_lt
      exact lt_of_not_ge fun hge ↦ h_not_inv <| by
        rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
        exact inv_le_one_of_one_le₀ hge
  have h_e_eq : e₁ = e₂ :=
    ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr (A := intQpBar p)
      (by simp [intQpBar, norm_p_lt_one]) hp_discr h_cong
  ext x
  have hx := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (RingHom.congr_fun h_e_eq x)
  have hm1 : algebraMap (PadicAlgCl p) ℂ_[p] (e₁ x) = ιₚ (emb (algebraMap k P.F x)) :=
    algebraMap_padicEmbOfPlace L _
  have hm2 : algebraMap (PadicAlgCl p) ℂ_[p] (e₂ x) = ιₚ ((frobPlace k e ς).embedding x) :=
    algebraMap_padicEmbOfPlace Fk _
  rw [hm1, hm2] at hx
  exact ιₚ.injective hx

/-- **Intrinsic Frobenius-pattern biconditionals on `P.F = k(√−δ)` (all totally real `k`, ALL
unramified primes `p`, including `p = 2` and `p = P.d` at `q ≠ (P.δ)`):**
for any embedding `i₀ : P.F →+* ℂ` (inducing real place `ς` of `k`, base prime `q = primeBelow ς`,
and residue degree `f = q.asIdeal.inertiaDeg ℤ`) with `¬(p : ℤ) ∣ NumberField.discr k` and
`P.quadChar q.asIdeal ≠ 0` (`q` unramified in `P.F / k`), the `f`-th power of arithmetic Frobenius
`emb = (frobAtGal (galoisClosureC P.F) ^ f) ∘ i₀` satisfies:
1. `emb = i₀ ∨ emb = (starRingEnd ℂ).comp i₀`;
2. `P.quadChar q.asIdeal = 1 ↔ emb = i₀` (`frobAtGal ^ f` fixes `i₀`);
3. `P.quadChar q.asIdeal = -1 ↔ emb = (starRingEnd ℂ).comp i₀` (`frobAtGal ^ f` acts as `star` on `i₀`). -/
theorem frobAtGal_pow_inertiaDeg_F_iff (P : Parameters k) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k) (i₀ : P.F →+* ℂ)
    (hq_unram : P.quadChar
      (primeBelow (InfinitePlace.mk (i₀.comp (algebraMap k P.F))) (p := p)).asIdeal ≠ 0) :
    let ς : InfinitePlace k := InfinitePlace.mk (i₀.comp (algebraMap k P.F))
    let q : FinPlace k := primeBelow ς (p := p)
    let f : ℕ := q.asIdeal.inertiaDeg ℤ
    let L := galoisClosureC P.F
    let emb : P.F →+* ℂ :=
      L.val.toRingHom.comp ((frobAtGal L ^ f).toRingHom.comp (toGaloisClosureC P.F i₀).toRingHom)
    (emb = i₀ ∨ emb = (starRingEnd ℂ).comp i₀) ∧
    (P.quadChar q.asIdeal = 1 ↔ emb = i₀) ∧
    (P.quadChar q.asIdeal = -1 ↔ emb = (starRingEnd ℂ).comp i₀) := by
  intro ς q f L emb
  have hς_emb : ς.embedding = i₀.comp (algebraMap k P.F) := by
    have h_isReal := NumberField.IsTotallyReal.complexEmbedding_isReal ς.embedding
    rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding ς) with h | h
    · exact h
    · rw [ComplexEmbedding.isReal_iff.1 h_isReal] at h; exact h
  -- Step 1: `emb` agrees with `i₀` on `k` (since `f = q.asIdeal.inertiaDeg ℤ` fixes `ς` under `frobPlace`).
  have h_emb_k : emb.comp (algebraMap k P.F) = ς.embedding := by
    have h1 : emb.comp (algebraMap k P.F) = (frobPlace k f ς).embedding :=
      P.frobAtGal_pow_F_comp_k hp_discr i₀ f
    rwa [(frobPlace_eq_self_iff ς hp_discr f).2 dvd_rfl] at h1
  -- Step 2: `emb = i₀ ∨ emb = (starRingEnd ℂ).comp i₀` since `emb` agrees with `i₀` on `k` and `P.F = k[P.rF]`.
  have h_dich : emb = i₀ ∨ emb = (starRingEnd ℂ).comp i₀ := by
    have h_rF_sq : emb P.rF ^ 2 = i₀ P.rF ^ 2 := by
      rw [← map_pow, ← map_pow, P.rF_sq, map_neg, map_neg]
      have hk := RingHom.congr_fun h_emb_k (P.δ : k)
      rw [hς_emb] at hk
      exact congrArg Neg.neg hk
    have h_ext (g : P.F →+* ℂ) (hk : g.comp (algebraMap k P.F) = i₀.comp (algebraMap k P.F))
        (hr : emb P.rF = g P.rF) : emb = g := by
      let Esub : Subalgebra k P.F :=
        { carrier := {y : P.F | emb y = g y}
          mul_mem' := fun {a b} ha hb ↦ by
            change emb (a * b) = g (a * b); rw [map_mul, map_mul, ha, hb]
          one_mem' := by change emb 1 = g 1; simp
          add_mem' := fun {a b} ha hb ↦ by
            change emb (a + b) = g (a + b); rw [map_add, map_add, ha, hb]
          zero_mem' := by change emb 0 = g 0; simp
          algebraMap_mem' := fun a ↦ by
            change emb (algebraMap k P.F a) = g (algebraMap k P.F a)
            have h1 := RingHom.congr_fun h_emb_k a
            have h2 := RingHom.congr_fun hk a
            rw [hς_emb] at h1
            exact h1.trans h2.symm }
      have hle : Algebra.adjoin k ({P.rF} : Set P.F) ≤ Esub := by
        rw [Algebra.adjoin_le_iff]; rintro _ rfl; exact hr
      ext y
      exact hle (P.adjoin_rF_eq_top ▸ Algebra.mem_top)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h_rF_sq with hr | hr
    · exact .inl (h_ext i₀ rfl hr)
    · refine .inr (h_ext ((starRingEnd ℂ).comp i₀) ?_ ?_)
      · ext a
        change (starRingEnd ℂ) ((i₀.comp (algebraMap k P.F)) a) = (i₀.comp (algebraMap k P.F)) a
        rw [← hς_emb]
        exact RingHom.congr_fun
          (NumberField.ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal ς.embedding)) a
      · change emb P.rF = star (i₀ P.rF)
        rw [← map_star_complex, P.star_rF, map_neg, hr]
  have h_ne_conj : i₀ ≠ (starRingEnd ℂ).comp i₀ := by
    intro hEq
    have h1 := RingHom.congr_fun hEq P.rF
    change i₀ P.rF = star (i₀ P.rF) at h1
    rw [← map_star_complex, P.star_rF, map_neg] at h1
    have h0 : (2 : ℂ) * i₀ P.rF = 0 := by linear_combination h1
    exact P.rF_ne_zero (i₀.injective ((mul_eq_zero.1 h0).resolve_left two_ne_zero |>.trans (map_zero i₀).symm))
  -- Step 3: Connect `emb P.betaF ≡ (i₀ P.betaF) ^ (p ^ f)` modulo `w = placeOfEmb (ιₚ.comp i₀)`.
  let w : FinPlace P.F := placeOfEmb (ιₚ.comp i₀)
  have hw_comap : w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 P.F)) = q.asIdeal := by
    ext a
    rw [Ideal.mem_comap, mem_placeOfEmb]
    change ‖ιₚ ((i₀.comp (algebraMap k P.F)) (a : k))‖ < 1 ↔ ‖ιₚ (ς.embedding (a : k))‖ < 1
    rw [hς_emb]
  have hβ_frob : ‖ιₚ (emb (P.betaF : P.F) - (i₀ (P.betaF : P.F)) ^ (p ^ f))‖ < 1 := by
    let βL : 𝓞 L := ⟨toGaloisClosureC P.F i₀ (P.betaF : P.F),
      P.betaF.2.map (toGaloisClosureC P.F i₀).toRingHom.toIntAlgHom⟩
    exact frobAtGal_pow_spec L f βL
  have hq_pow : q.q = p ^ f := q.q_eq_pow_inertiaDeg (natCast_mem_primeBelow ς)
  have hδ_not : P.δ ∉ q.asIdeal := fun hmem ↦
    hq_unram (by rw [P.quadChar_apply_prime]; exact (New.quadCharPrime_eq_zero_iff P.four_dvd_one_add_δ q).2 hmem)
  -- Step 4: Forward direction `P.quadChar q = 1 → emb = i₀`.
  have h_one_imp : P.quadChar q.asIdeal = 1 → emb = i₀ := by
    intro h1
    have hw_q : w.q = p ^ f := by
      rw [← hq_pow]
      exact (P.quadChar_ne_neg_one_iff_q_eq hw_comap).1 (by rw [h1]; norm_num)
    have hβ_pow_w : P.betaF ^ (p ^ f) - P.betaF ∈ w.asIdeal := by
      have : w.asIdeal.IsMaximal := w.isMaximal
      let : Field (𝓞 P.F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      have : Finite (𝓞 P.F ⧸ w.asIdeal) := w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
      let : Fintype (𝓞 P.F ⧸ w.asIdeal) := Fintype.ofFinite _
      have hcard_w : Fintype.card (𝓞 P.F ⧸ w.asIdeal) = p ^ f := by
        have h' : w.asIdeal.absNorm = p ^ f := hw_q
        rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card] at h'
        change Nat.card (𝓞 P.F ⧸ w.asIdeal) = p ^ f at h'
        rwa [Nat.card_eq_fintype_card] at h'
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ← hcard_w,
        FiniteField.pow_card, sub_self]
    have hβ_pow_norm : ‖ιₚ ((i₀ (P.betaF : P.F)) ^ (p ^ f) - i₀ (P.betaF : P.F))‖ < 1 := by
      have hmem := (mem_placeOfEmb (ιₚ.comp i₀) _).1 hβ_pow_w
      simpa only [RingHom.comp_apply, map_sub, map_pow] using hmem
    have hdiff_lt : ‖ιₚ (emb (P.betaF : P.F) - i₀ (P.betaF : P.F))‖ < 1 := by
      have hsub : emb (P.betaF : P.F) - i₀ (P.betaF : P.F) =
          (emb (P.betaF : P.F) - (i₀ (P.betaF : P.F)) ^ (p ^ f)) +
          ((i₀ (P.betaF : P.F)) ^ (p ^ f) - i₀ (P.betaF : P.F)) := by ring
      rw [hsub, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hβ_frob hβ_pow_norm)
    rcases h_dich with h | h
    · exact h
    · exfalso
      have hβ_conj : emb (P.betaF : P.F) - i₀ (P.betaF : P.F) = -i₀ (P.rFInt : P.F) := by
        rw [h]
        change star (i₀ (P.betaF : P.F)) - i₀ (P.betaF : P.F) = -i₀ (P.rFInt : P.F)
        have hcoe : (P.rFInt : P.F) = P.rF := coe_rFInt (P := P)
        rw [← map_star_complex, hcoe]
        have hst : star (P.betaF : P.F) = 1 - (P.betaF : P.F) := by
          have := congrArg ((↑) : 𝓞 P.F → P.F) (eq_sub_of_add_eq' P.betaF_add_star)
          simpa using this
        have hrF : P.rF = 2 * (P.betaF : P.F) - 1 := by
          change P.rF = 2 * ((1 + P.rF) / 2) - 1; ring
        rw [hst, hrF, map_sub, map_sub, map_mul, map_ofNat, map_one]
        ring
      rw [hβ_conj, map_neg, norm_neg] at hdiff_lt
      have hrF_mem : P.rFInt ∈ w.asIdeal := (mem_placeOfEmb (ιₚ.comp i₀) P.rFInt).2 hdiff_lt
      have hδ_in_w : algebraMap (𝓞 k) (𝓞 P.F) P.δ ∈ w.asIdeal := by
        have hsq : P.rFInt ^ 2 ∈ w.asIdeal := by rw [sq]; exact w.asIdeal.mul_mem_left _ hrF_mem
        rw [P.rFInt_sq] at hsq
        simpa using w.asIdeal.neg_mem hsq
      exact hδ_not (by rwa [← hw_comap])
  -- Step 5: Forward direction `P.quadChar q = -1 → emb = (starRingEnd ℂ).comp i₀`.
  have h_neg1_imp : P.quadChar q.asIdeal = -1 → emb = (starRingEnd ℂ).comp i₀ := by
    intro hm1
    rcases h_dich with h | h
    · exfalso
      rw [h] at hβ_frob
      have hβ_mem : P.betaF - P.betaF ^ (p ^ f) ∈ w.asIdeal := by
        rw [mem_placeOfEmb]
        simpa only [RingHom.comp_apply, map_sub, map_pow] using hβ_frob
      have : w.asIdeal.IsMaximal := w.isMaximal
      let : Field (𝓞 P.F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      have : Finite (𝓞 P.F ⧸ w.asIdeal) := w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
      let : Fintype (𝓞 P.F ⧸ w.asIdeal) := Fintype.ofFinite _
      have hchar_w : CharP (𝓞 P.F ⧸ w.asIdeal) p :=
        w.charP_quotient (by
          rw [mem_placeOfEmb]
          simp only [map_natCast, norm_p_eq_inv]
          exact inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
      let mkw : 𝓞 P.F →+* (𝓞 P.F ⧸ w.asIdeal) := Ideal.Quotient.mk w.asIdeal
      have hβ_fix : mkw P.betaF ^ (p ^ f) = mkw P.betaF := by
        have h0 : mkw (P.betaF - P.betaF ^ (p ^ f)) = 0 := (Ideal.Quotient.eq_zero_iff_mem).2 hβ_mem
        rw [map_sub, map_pow] at h0
        exact (sub_eq_zero.1 h0).symm
      have hk_fix (a : 𝓞 k) : mkw (algebraMap (𝓞 k) (𝓞 P.F) a) ^ (p ^ f) =
          mkw (algebraMap (𝓞 k) (𝓞 P.F) a) := by
        have : q.asIdeal.IsMaximal := q.isMaximal
        let : Field (𝓞 k ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
        have : Finite (𝓞 k ⧸ q.asIdeal) := q.asIdeal.finiteQuotientOfFreeOfNeBot q.ne_bot
        let : Fintype (𝓞 k ⧸ q.asIdeal) := Fintype.ofFinite _
        have hcard_q : Fintype.card (𝓞 k ⧸ q.asIdeal) = p ^ f := by
          have h' : q.asIdeal.absNorm = p ^ f := hq_pow
          rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card] at h'
          change Nat.card (𝓞 k ⧸ q.asIdeal) = p ^ f at h'
          rwa [Nat.card_eq_fintype_card] at h'
        have ha_mem : a ^ (p ^ f) - a ∈ q.asIdeal := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ← hcard_q,
            FiniteField.pow_card, sub_self]
        have ha_w : algebraMap (𝓞 k) (𝓞 P.F) (a ^ (p ^ f) - a) ∈ w.asIdeal := by
          rwa [← Ideal.mem_comap, hw_comap]
        have h0 : mkw (algebraMap (𝓞 k) (𝓞 P.F) (a ^ (p ^ f) - a)) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).2 ha_w
        rw [map_sub, map_pow, map_sub, map_pow] at h0
        exact sub_eq_zero.1 h0
      have hall_fix (z : 𝓞 P.F ⧸ w.asIdeal) : z ^ (p ^ f) = z := by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        set ab := P.ringOfIntegersFEquiv.symm y
        have hy : y = algebraMap (𝓞 k) (𝓞 P.F) ab.1 + algebraMap (𝓞 k) (𝓞 P.F) ab.2 * P.betaF :=
          (P.ringOfIntegersFEquiv.apply_symm_apply y).symm
        change mkw y ^ (p ^ f) = mkw y
        rw [hy, map_add, map_mul, add_pow_char_pow, mul_pow, hk_fix ab.1, hk_fix ab.2, hβ_fix]
      -- Every `z ∈ 𝓞 P.F ⧸ w.asIdeal` is a root of `X ^ (p ^ f) - X`, so `w.q ≤ p ^ f`.
      let : DecidableEq (𝓞 P.F ⧸ w.asIdeal) := Classical.decEq _
      have hcard_le : Fintype.card (𝓞 P.F ⧸ w.asIdeal) ≤ p ^ f := by
        let poly : Polynomial (𝓞 P.F ⧸ w.asIdeal) := Polynomial.X ^ (p ^ f) - Polynomial.X
        have hpoly_ne : poly ≠ 0 := by
          intro h0
          have hcoeff := congrArg (fun g : Polynomial (𝓞 P.F ⧸ w.asIdeal) ↦ g.coeff (p ^ f)) h0
          have hgt : 1 < p ^ f := Nat.one_lt_pow (q.asIdeal.inertiaDeg_pos ℤ).ne' hp.out.one_lt
          simp [poly, Polynomial.coeff_X, hgt.ne] at hcoeff
        have hsub : (Finset.univ : Finset (𝓞 P.F ⧸ w.asIdeal)) ⊆ poly.roots.toFinset := by
          intro z _
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
          simp [poly, hall_fix z]
        calc Fintype.card (𝓞 P.F ⧸ w.asIdeal)
            = (Finset.univ : Finset (𝓞 P.F ⧸ w.asIdeal)).card := rfl
          _ ≤ poly.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ poly.roots.card := Multiset.toFinset_card_le _
          _ ≤ poly.natDegree := Polynomial.card_roots' _
          _ ≤ p ^ f := by
              have hle1 : (Polynomial.X ^ (p ^ f) : Polynomial (𝓞 P.F ⧸ w.asIdeal)).natDegree ≤ p ^ f :=
                Polynomial.natDegree_X_pow_le _
              have hle2 : (Polynomial.X : Polynomial (𝓞 P.F ⧸ w.asIdeal)).natDegree ≤ p ^ f := by
                have := Nat.one_le_pow f p hp.out.pos
                exact Polynomial.natDegree_X_le.trans this
              exact (Polynomial.natDegree_sub_le _ _).trans (max_le hle1 hle2)
      have hw_sq : w.q = (p ^ f) ^ 2 := by
        rw [← hq_pow]
        exact (P.quadChar_eq_neg_one_iff_q_eq_sq hw_comap).1 hm1
      have hcard_w : Fintype.card (𝓞 P.F ⧸ w.asIdeal) = (p ^ f) ^ 2 := by
        have h' : w.asIdeal.absNorm = (p ^ f) ^ 2 := hw_sq
        rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card] at h'
        change Nat.card (𝓞 P.F ⧸ w.asIdeal) = (p ^ f) ^ 2 at h'
        rwa [Nat.card_eq_fintype_card] at h'
      rw [hcard_w] at hcard_le
      have hpf_gt : 1 < p ^ f := Nat.one_lt_pow (q.asIdeal.inertiaDeg_pos ℤ).ne' hp.out.one_lt
      nlinarith
    · exact h
  refine ⟨h_dich, ⟨h_one_imp, fun hEq ↦ ?_⟩, ⟨h_neg1_imp, fun hEq ↦ ?_⟩⟩
  · rcases P.quadChar_prime_values q with h0 | h1 | hm1
    · exact absurd h0 hq_unram
    · exact h1
    · exact absurd (hEq.symm.trans (h_neg1_imp hm1)) h_ne_conj
  · rcases P.quadChar_prime_values q with h0 | h1 | hm1
    · exact absurd h0 hq_unram
    · exact absurd ((h_one_imp h1).symm.trans hEq) h_ne_conj
    · exact hm1

/-- **All-exponent intrinsic Frobenius-pattern & local-weight biconditional on `P.F = k(√−δ)`
(all totally real `k`, ALL unramified primes `p` incl. `p = 2` and `p = P.d` at `q ≠ (P.δ)`):**
for every exponent `e : ℕ`, letting `emb_e = (frobAtGal (galoisClosureC P.F) ^ e) ∘ i₀`:
1. `emb_e = i₀ ↔ f ∣ e ∧ (P.quadChar q.asIdeal = 1 ∨ Even (e / f))`;
2. `emb_e = (starRingEnd ℂ).comp i₀ ↔ f ∣ e ∧ P.quadChar q.asIdeal = -1 ∧ Odd (e / f)`;
3. `P.localWeight q e = 1 ↔ emb_e = (starRingEnd ℂ).comp i₀` (unifying the analytic weight
   `P.localWeight`, the algebraic character `P.quadChar`, and the Galois Frobenius conjugation
   pattern in one single biconditional). -/
theorem frobAtGal_pow_F_iff (P : Parameters k) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k) (i₀ : P.F →+* ℂ)
    (hq_unram : P.quadChar
      (primeBelow (InfinitePlace.mk (i₀.comp (algebraMap k P.F))) (p := p)).asIdeal ≠ 0) (e : ℕ) :
    let ς : InfinitePlace k := InfinitePlace.mk (i₀.comp (algebraMap k P.F))
    let q : FinPlace k := primeBelow ς (p := p)
    let f : ℕ := q.asIdeal.inertiaDeg ℤ
    let L := galoisClosureC P.F
    let emb : P.F →+* ℂ :=
      L.val.toRingHom.comp ((frobAtGal L ^ e).toRingHom.comp (toGaloisClosureC P.F i₀).toRingHom)
    (emb = i₀ ↔ f ∣ e ∧ (P.quadChar q.asIdeal = 1 ∨ Even (e / f))) ∧
    (emb = (starRingEnd ℂ).comp i₀ ↔ f ∣ e ∧ P.quadChar q.asIdeal = -1 ∧ Odd (e / f)) ∧
    (P.localWeight q e = 1 ↔ emb = (starRingEnd ℂ).comp i₀) := by
  intro ς q f L emb
  have hς_emb : ς.embedding = i₀.comp (algebraMap k P.F) := by
    have h_isReal := NumberField.IsTotallyReal.complexEmbedding_isReal ς.embedding
    rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding ς) with h | h
    · exact h
    · rw [ComplexEmbedding.isReal_iff.1 h_isReal] at h; exact h
  have h_ne_conj : i₀ ≠ (starRingEnd ℂ).comp i₀ := by
    intro hEq
    have h1 := RingHom.congr_fun hEq P.rF
    change i₀ P.rF = star (i₀ P.rF) at h1
    rw [← map_star_complex, P.star_rF, map_neg] at h1
    have h0 : (2 : ℂ) * i₀ P.rF = 0 := by linear_combination h1
    exact P.rF_ne_zero (i₀.injective ((mul_eq_zero.1 h0).resolve_left two_ne_zero |>.trans (map_zero i₀).symm))
  have h_conj_k : ((starRingEnd ℂ).comp i₀).comp (algebraMap k P.F) = ς.embedding := by
    ext a
    change (starRingEnd ℂ) ((i₀.comp (algebraMap k P.F)) a) = ς.embedding a
    rw [← hς_emb]
    exact RingHom.congr_fun
      (NumberField.ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal ς.embedding)) a
  have h_emb_k : emb.comp (algebraMap k P.F) = (frobPlace k e ς).embedding :=
    P.frobAtGal_pow_F_comp_k hp_discr i₀ e
  -- Helper: if `f ∣ e`, evaluate `(frobAtGal L ^ f) ^ (e / f)` on `toGaloisClosureC P.F i₀`.
  have h_iter (hfdvd : f ∣ e) :
      (P.quadChar q.asIdeal = 1 → emb = i₀) ∧
      (P.quadChar q.asIdeal = -1 →
        emb = if Even (e / f) then i₀ else (starRingEnd ℂ).comp i₀) := by
    have hbase := P.frobAtGal_pow_inertiaDeg_F_iff hp_discr i₀ hq_unram
    set φf : Gal(L / ℚ) := frobAtGal L ^ f
    set t : ℕ := e / f
    have he_eq : e = f * t := (Nat.mul_div_cancel' hfdvd).symm
    have hpow_eq : frobAtGal L ^ e = φf ^ t := by rw [he_eq, pow_mul]
    constructor
    · intro h1
      have hfix : ∀ x : P.F, φf (toGaloisClosureC P.F i₀ x) = toGaloisClosureC P.F i₀ x := by
        intro x
        apply Subtype.ext
        exact RingHom.congr_fun (hbase.2.1.1 h1) x
      have hfix_pow (n : ℕ) (x : P.F) :
          (φf ^ n) (toGaloisClosureC P.F i₀ x) = toGaloisClosureC P.F i₀ x := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, hfix]
      ext x
      change (L.val ((frobAtGal L ^ e) (toGaloisClosureC P.F i₀ x))) = i₀ x
      rw [hpow_eq, hfix_pow t x]
      rfl
    · intro hm1
      have hconj : ∀ x : P.F, φf (toGaloisClosureC P.F i₀ x) = toGaloisClosureC P.F i₀ (star x) := by
        intro x
        apply Subtype.ext
        have h1 := RingHom.congr_fun (hbase.2.2.1 hm1) x
        change L.val (φf (toGaloisClosureC P.F i₀ x)) = (starRingEnd ℂ) (i₀ x) at h1
        change L.val (φf (toGaloisClosureC P.F i₀ x)) = i₀ (star x)
        rw [h1]
        exact (map_star_complex i₀ x).symm
      have hconj_pow (n : ℕ) (x : P.F) :
          (φf ^ n) (toGaloisClosureC P.F i₀ x) =
            if Even n then toGaloisClosureC P.F i₀ x else toGaloisClosureC P.F i₀ (star x) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih]
          by_cases hn : Even n
          · have hodd : ¬Even (n + 1) := by obtain ⟨r, rfl⟩ := hn; intro ⟨m, hm⟩; omega
            rw [ite_eq_left hn, ite_eq_right hodd, hconj]
          · have hev : Even (n + 1) := by
              obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 hn; exact ⟨r + 1, by omega⟩
            rw [ite_eq_right hn, ite_eq_left hev, hconj, star_star]
      ext x
      change L.val ((frobAtGal L ^ e) (toGaloisClosureC P.F i₀ x)) =
        (if Even t then i₀ else (starRingEnd ℂ).comp i₀) x
      rw [hpow_eq, hconj_pow t x]
      split_ifs
      · rfl
      · change i₀ (star x) = (starRingEnd ℂ) (i₀ x)
        exact map_star_complex i₀ x
  -- Establish clauses (1) and (2).
  have h1_iff : emb = i₀ ↔ f ∣ e ∧ (P.quadChar q.asIdeal = 1 ∨ Even (e / f)) := by
    constructor
    · intro heq
      have hfk : frobPlace k e ς = ς := by
        have h1 : (frobPlace k e ς).embedding = ς.embedding := by
          rw [← h_emb_k, heq, hς_emb]
        rw [← InfinitePlace.mk_embedding (frobPlace k e ς), h1, InfinitePlace.mk_embedding]
      have hfdvd : f ∣ e := (frobPlace_eq_self_iff ς hp_discr e).1 hfk
      refine ⟨hfdvd, ?_⟩
      rcases P.quadChar_prime_values q with h0 | h1 | hm1
      · exact absurd h0 hq_unram
      · exact .inl h1
      · refine .inr ?_
        have h2 := (h_iter hfdvd).2 hm1
        by_contra hnot
        rw [ite_eq_right hnot] at h2
        exact h_ne_conj (heq.symm.trans h2)
    · rintro ⟨hfdvd, h1 | hev⟩
      · exact (h_iter hfdvd).1 h1
      · rcases P.quadChar_prime_values q with h0 | h1 | hm1
        · exact absurd h0 hq_unram
        · exact (h_iter hfdvd).1 h1
        · simpa [hev] using (h_iter hfdvd).2 hm1
  have h2_iff : emb = (starRingEnd ℂ).comp i₀ ↔ f ∣ e ∧ P.quadChar q.asIdeal = -1 ∧ Odd (e / f) := by
    constructor
    · intro heq
      have hfk : frobPlace k e ς = ς := by
        have h1 : (frobPlace k e ς).embedding = ς.embedding := by
          rw [← h_emb_k, heq, h_conj_k]
        rw [← InfinitePlace.mk_embedding (frobPlace k e ς), h1, InfinitePlace.mk_embedding]
      have hfdvd : f ∣ e := (frobPlace_eq_self_iff ς hp_discr e).1 hfk
      refine ⟨hfdvd, ?_⟩
      rcases P.quadChar_prime_values q with h0 | h1 | hm1
      · exact absurd h0 hq_unram
      · exfalso; exact h_ne_conj (((h_iter hfdvd).1 h1).symm.trans heq)
      · refine ⟨hm1, ?_⟩
        have h2 := (h_iter hfdvd).2 hm1
        by_contra hnot
        have hev : Even (e / f) := Nat.not_odd_iff_even.1 hnot
        rw [ite_eq_left hev] at h2
        exact h_ne_conj (h2.symm.trans heq)
    · rintro ⟨hfdvd, hm1, hodd⟩
      have h2 := (h_iter hfdvd).2 hm1
      rw [ite_eq_right (Nat.not_even_iff_odd.2 hodd)] at h2
      exact h2
  -- Clause (3): `P.localWeight q e = 1 ↔ emb = (starRingEnd ℂ).comp i₀`.
  have h3_iff : P.localWeight q e = 1 ↔ emb = (starRingEnd ℂ).comp i₀ := by
    rw [h2_iff]
    have he1 : q.asIdeal.ramificationIdx ℤ = 1 :=
      ramificationIdx_eq_one_of_not_dvd_discr hp_discr (natCast_mem_primeBelow ς)
    rw [Parameters.localWeight]
    constructor
    · intro hwt
      by_cases he0 : e = 0
      · rw [ite_eq_left he0] at hwt; norm_num at hwt
      · rw [ite_eq_right he0] at hwt
        by_cases hfdvd : f ∣ e
        · rw [ite_eq_left hfdvd, he1, Nat.cast_one, div_one] at hwt
          have hre : (P.quadChar q.asIdeal ^ (e / f)).re = -1 := by linarith
          rcases P.quadChar_prime_values q with h0 | h1 | hm1
          · exact absurd h0 hq_unram
          · rw [h1, one_pow, Complex.one_re] at hre; norm_num at hre
          · refine ⟨hfdvd, hm1, ?_⟩
            by_contra hnot
            have hev : Even (e / f) := Nat.not_odd_iff_even.1 hnot
            rw [hm1, hev.neg_one_pow, Complex.one_re] at hre; norm_num at hre
        · rw [ite_eq_right hfdvd] at hwt; norm_num at hwt
    · rintro ⟨hfdvd, hm1, hodd⟩
      have he0 : e ≠ 0 := by
        intro h0
        rw [h0, Nat.zero_div] at hodd
        exact Nat.not_odd_zero hodd
      rw [ite_eq_right he0, ite_eq_left hfdvd, he1, Nat.cast_one, div_one, hm1, hodd.neg_one_pow]
      norm_num
  exact ⟨h1_iff, h2_iff, h3_iff⟩

/-- If `p` splits completely in the intrinsic CM host `P.F = k(√−δ)`, then every prime `q ∣ p`
of `k` satisfies `P.quadChar q.asIdeal = 1`. -/
lemma quadChar_eq_one_of_splitsCompletely (P : Parameters k) {p : ℕ} (hp : p.Prime)
    (h_spl : SplitsCompletely P.F p) {q : FinPlace k} (hq : q ∈ finPlacesAbove k p) :
    P.quadChar q.asIdeal = 1 :=
  ((P.splitsCompletely_F_iff hp).1 h_spl).2 q hq

/-- Complete splitting in the cyclotomic tower `P.E s = P.F(ζ_{q₁})` descends to the intrinsic CM
host `P.F = k(√−δ)`. -/
lemma splitsCompletely_F_of_splitsCompletely_E (P : Parameters k) {s p : ℕ} (hp : p.Prime)
    (h_spl : SplitsCompletely (P.E s) p) :
    SplitsCompletely P.F p :=
  h_spl.of_algHom hp (IsScalarTower.toAlgHom ℚ P.F (P.E s))

/-- Every rational prime `p` that splits completely in `P.E s` has `P.quadChar q.asIdeal = 1` at
every prime `q ∣ p` of `k` (and `P.localWeight q e = 0` for every `e`). -/
lemma quadChar_eq_one_of_splitsCompletely_E (P : Parameters k) {s p : ℕ} (hp : p.Prime)
    (h_spl : SplitsCompletely (P.E s) p) {q : FinPlace k} (hq : q ∈ finPlacesAbove k p) :
    P.quadChar q.asIdeal = 1 :=
  P.quadChar_eq_one_of_splitsCompletely hp (P.splitsCompletely_F_of_splitsCompletely_E hp h_spl) hq

/-- **Local unramifiedness of `E_s = F(ζ_{q₁})` without `p ≠ P.d` (all totally real `k`):**
if `w` lies above `p ∤ P.q₁ s` and above `q : FinPlace k` with `P.quadChar q.asIdeal ≠ 0`
(i.e. `q ≠ (P.δ)`), then `p` is unramified at `w` (`(p : 𝓞 (P.E s)) ∉ w.asIdeal ^ 2`) —
including primes `q ≠ (P.δ)` above `p = P.d` when `[k : ℚ] ≥ 2`. -/
theorem natCast_notMem_sq_of_quadChar_ne_zero (P : Parameters k) {s p : ℕ} [hp : Fact p.Prime]
    {w : FinPlace (P.E s)} {q : FinPlace k}
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hp_not_dvd : ¬p ∣ P.q₁ s)
    (hw_comap : w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 (P.E s))) = q.asIdeal)
    (hq : P.quadChar q.asIdeal ≠ 0) :
    (p : 𝓞 (P.E s)) ∉ w.asIdeal ^ 2 := by
  intro h_sq
  have h_mem_w : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.deltaE s ∈ w.asIdeal :=
    le_of_dvd (dvd_differentIdeal_of_mem_sq h_sq) natAbs_discr_mul_deltaE_mem_differentIdeal
  rw [deltaE_def] at h_mem_w
  rcases w.isPrime.mem_or_mem h_mem_w with h_discr | h_rest
  · have h_dvd : p ∣ (NumberField.discr k).natAbs := (w.natCast_mem_iff_dvd hp_mem).1 h_discr
    have h_rad : p ∣ discrRad k :=
      (prime_dvd_discrRad_iff k hp.out).2 (Int.ofNat_dvd_left.2 h_dvd)
    exact hp_not_dvd ((h_rad.trans P.discrRad_dvd_q₀).mul_right (towerDeg s))
  · rcases w.isPrime.mem_or_mem h_rest with h_unit | h_rest2
    · exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h_unit isUnit_differentGenPhase)
    · rcases w.isPrime.mem_or_mem h_rest2 with h_rel | h_rE
      · obtain ⟨c, hc⟩ := relDifferentGen_dvd_q₁ (P := P) (s := s)
        have hq1_mem : (P.q₁ s : 𝓞 (P.E s)) ∈ w.asIdeal := by
          rw [hc]; exact w.asIdeal.mul_mem_right c h_rel
        exact hp_not_dvd ((w.natCast_mem_iff_dvd hp_mem).1 hq1_mem)
      · have hsq : P.rEInt s ^ 2 ∈ w.asIdeal := by
          rw [sq]; exact w.asIdeal.mul_mem_left _ h_rE
        rw [rEInt_sq] at hsq
        have hδ_w : algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ ∈ w.asIdeal := by
          simpa using w.asIdeal.neg_mem hsq
        have hδ_q : P.δ ∈ q.asIdeal := by rwa [← hw_comap]
        exact hq (by
          rw [P.quadChar_apply_prime]
          exact (New.quadCharPrime_eq_zero_iff P.four_dvd_one_add_δ q).2 hδ_q)

/-- **Local uniformiser valuation of `p` at `w` without `p ≠ P.d` (all totally real `k`):**
if `w` lies above `p ∤ P.q₁ s` and `q : FinPlace k` with `P.quadChar q.asIdeal ≠ 0`, then
`w.intValuation p = WithZero.exp (-1)`. -/
theorem intValuation_natCast_eq_exp_neg_one_of_quadChar_ne_zero (P : Parameters k) {s p : ℕ}
    [hp : Fact p.Prime] {w : FinPlace (P.E s)} {q : FinPlace k}
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hp_not_dvd : ¬p ∣ P.q₁ s)
    (hw_comap : w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 (P.E s))) = q.asIdeal)
    (hq : P.quadChar q.asIdeal ≠ 0) :
    w.intValuation p = WithZero.exp (-1) := by
  have mult : multiplicity w.asIdeal (span {(p : 𝓞 (P.E s))}) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by simpa using hp_mem)
      (by simpa using P.natCast_notMem_sq_of_quadChar_ne_zero hp_mem hp_not_dvd hw_comap hq)
  simp [IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity, NeZero.ne, mult]

/-- **Local `p`-adic norm characterization of `P.rE s` (ramified case):**
for every `τ : P.Φ s` and every prime `p`, `‖ιₚ (Φ τ (P.rE s))‖ < 1` iff
`P.quadChar (primeBelow (P.placeRow s τ)).asIdeal = 0` (i.e. `primeBelow (P.placeRow s τ) = (P.δ)`). -/
theorem norm_phi_rE_lt_one_iff_quadChar_eq_zero (P : Parameters k) {s p : ℕ} [Fact p.Prime]
    [PadicPlace p] (τ : P.Φ s) :
    ‖ιₚ (Φ τ (P.rE s))‖ < 1 ↔
      P.quadChar (primeBelow (P.placeRow s τ) (p := p)).asIdeal = 0 := by
  set q : FinPlace k := primeBelow (P.placeRow s τ) (p := p)
  have hsq : ‖ιₚ (Φ τ (P.rE s))‖ ^ 2 = ‖ιₚ ((P.placeRow s τ).embedding (P.δ : k))‖ := by
    rw [← norm_pow, ← map_pow, ← map_pow]
    have hrE_sq : (P.rE s) ^ 2 = -algebraMap k (P.E s) (P.δ : k) := by
      rw [rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]
    rw [hrE_sq, map_neg, map_neg, norm_neg, P.placeRow_embedding s τ, RingHom.comp_apply]
  have h_lt_sq : ‖ιₚ (Φ τ (P.rE s))‖ < 1 ↔ ‖ιₚ (Φ τ (P.rE s))‖ ^ 2 < 1 := by
    constructor
    · intro h
      nlinarith [norm_nonneg (ιₚ (Φ τ (P.rE s)))]
    · intro h
      by_contra hge
      exact not_le.2 h (by nlinarith [not_lt.1 hge])
  rw [h_lt_sq, hsq, P.quadChar_apply_prime, New.quadCharPrime_eq_zero_iff P.four_dvd_one_add_δ q,
    show q = placeOfEmb (ιₚ.comp (P.placeRow s τ).embedding) from
      primeBelow_eq_placeOfEmb (P.placeRow s τ),
    mem_placeOfEmb]
  rfl

/-- **Local `p`-adic norm characterization of `P.rE s` (unramified case):**
for every `τ : P.Φ s` and every prime `p`, `‖ιₚ (Φ τ (P.rE s))‖ = 1` iff
`P.quadChar (primeBelow (P.placeRow s τ)).asIdeal ≠ 0` (covering inert primes `q ≠ (P.δ)` above
`p = P.d` when `[k : ℚ] ≥ 2`). -/
theorem norm_phi_rE_eq_one_iff_quadChar_ne_zero (P : Parameters k) {s p : ℕ} [Fact p.Prime]
    [PadicPlace p] (τ : P.Φ s) :
    ‖ιₚ (Φ τ (P.rE s))‖ = 1 ↔
      P.quadChar (primeBelow (P.placeRow s τ) (p := p)).asIdeal ≠ 0 := by
  have hle : ‖ιₚ (Φ τ (P.rE s))‖ ≤ 1 := by
    simpa only [RingHom.comp_apply, coe_rEInt] using
      norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) (P.rEInt s)
  rw [ne_eq, ← P.norm_phi_rE_lt_one_iff_quadChar_eq_zero τ]
  constructor
  · intro h; linarith
  · intro h; exact le_antisymm hle (not_lt.1 h)

/-- **Exact primitivity of `P.quadChar` at conductor `Ideal.span {P.δ}` (`lead-c` 19:28 UTC
Check (a)):** for every totally real `k` and `P : Parameters k`, `P.quadChar` is PRIMITIVE of exact
conductor `Ideal.span {P.δ}` (so `entireRayHeckeL k P.quadChar` is the primitive Hecke `L`-function
of `P.F / k` with no Euler factors removed at primes dividing `2` or `q₀`). -/
theorem quadChar_isPrimitive (P : Parameters k) : P.quadChar.IsPrimitive :=
  New.quadRayClassChar_isPrimitive k P.δ_totPos P.four_dvd_one_add_δ P.isPrime_span_δ.1

/-- **Sign law for `P.quadChar` on elements `≡ 1 mod (P.δ)`:** for every nonzero `α : 𝓞 k` with
`α - 1 ∈ Ideal.span {P.δ}`, `P.quadChar (Ideal.span {α}) = if 0 < Algebra.norm ℚ (α : k) then 1 else -1`
(implying `P.quadChar` is totally odd: every real place of `k` has sign parity `-1`). -/
theorem quadChar_span_eq_of_congr_one (P : Parameters k) {α : 𝓞 k} (hα : α ≠ 0)
    (hα_mod : α - 1 ∈ Ideal.span {P.δ}) :
    P.quadChar (Ideal.span {α}) = if 0 < Algebra.norm ℚ (α : k) then 1 else -1 :=
  New.quadRayClassChar_span_eq_of_congr_one k P.δ_totPos P.four_dvd_one_add_δ hα hα_mod

end IntrinsicPrimeSplitting

end New.Parameters

end
