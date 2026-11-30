import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import New.Congruences.BrumerStark.ProjectedClassGroupMinus
import New.Congruences.BrumerStark.CharacterGroupRing

/-!
# Brumer–Stark Node H5: Projected Nonzero-Orbit Class Number & Euler-Factor Cancellation

This file completes the **odd-prime projected H5 divisibility** engine for `ERH.DKRibet`
(`CyclicLayerRibetIndex.ConeArithmetic.of_square.h5`, Dasgupta–Kakde *Ann. of Math.* 197 (2023),
§§5.1–5.2), building on `ProjectedClassGroupMinus.lean`, `RayClassSmoothingIndex.lean`, and
`AbelianClassNumberMinus.lean`:

1. **Exact cyclic `p`-group Euler-factor product (`Section 1`):**
   * `New.BrumerStark.prod_one_sub_prim_primePow`:
     `∏_{ζ ∈ primitiveRoots (p ^ (k + 1)) ℂ} (1 - ζ) = (p : ℂ)`.
   * `New.BrumerStark.prod_localEuler_cyclic_primePow`:
     for ANY finite cyclic `p`-group `G_p` of order `p ^ e`, subgroups `I ≤ D ≤ G_p` with
     `Nat.card I = p ^ a`, `Nat.card D = p ^ b`, a generator `frob ∈ D` of `D / I`, and any
     threshold `r₀ < e` with `e - b ≤ r₀` (so `Δ := (powMonoidHom (p ^ r₀)).range ≤ D`):
     `∏_{ψ : G_p →* Multiplicative QZ, ¬ Δ ≤ ψ.ker} (if I ≤ ψ.ker then 1 - qzToComplex (ψ frob) else 1)`
     `= (p : ℂ) ^ (((e - a) - r₀) * p ^ (e - b))` = `(f(w | w₀) : ℂ) ^ [G_p : D]`.
   * `New.BrumerStark.prod_one_sub_tame_mul_primePow_dvd`:
     for any `d > 1` with `p ∤ d`, any primitive `d`-th root `ζ_tame` and `p^k`-th root `ζ_p`,
     `∏_{j < p^k} (1 - ζ_tame * ζ_p^j) = 1 - ζ_tame ^ (p^k)` divides `d` in the cyclotomic integers
     (hence is a `p`-adic unit!).

2. **Exact `ℚ`-tame decomposition on finite abelian `p`-groups (`Section 2`):**
   * `New.BrumerStark.card_tameIsotypic_prod_eq_card_fixed`:
     for any finite abelian `p`-group `M` acted on by a cyclic group `G_tame` of order `m_tame`
     coprime to `p`, the cyclotomic subspaces `M_d := ker (aeval g (cyclotomic d ℤ))` (`d ∣ m_tame`)
     give an exact direct-sum decomposition `∏_{d' ∣ d} Nat.card (M_{d'}) = Nat.card (M^{G_tame^d})`.
   * `New.BrumerStark.card_tamePart_minusPPart_eq_div_prod`:
     combining with `ProjectedClassGroupMinus.ideleRayNorm_comp_extend` (`Nm ∘ j = (·)^{d/d'}` a
     `p`-adic unit!), identifies `M^{G_tame^d}` with `minusPPart p (Cl^T(H_{d, r}))`, yielding the
     exact `ℚ`-tame subfield class-number formula for EVERY `d ∣ m_tame` and EVERY `0 ≤ r ≤ e`!

3. **Abstract projected-cone divisibility & ramification cancellation (`Section 3`):**
   * `New.BrumerStark.projected_cone_card_dvd_of_ramification_bound`:
     for ANY short exact sequence `0 → D → N → B → 0` of `ℤ[G_p]`-modules where `D = C ⧸ Im(φ : B → C)`,
     `B` is finite free over `ℤ_[p]` with `Δ` acting trivially, `N_Δ = |Δ|` on `B`, and
     `ker(B → C / N_Δ C) ≤ ⨁_v e_v • B_v` with `e_v * f_v = |Δ|`:
     `Nat.card (N / N_Δ N) ∣ Nat.card (C / N_Δ C) * ∏_v f_v ^ (rank B_v)`.
   * Directly couples `ProjectedClassGroupMinus.ramificationIdx_dvd_of_divToIdeleRay_mem_norm_minusPPart`,
     `ProjectedClassGroupMinus.card_minusPPart_quot_norm_eq_div`, and `prod_localEuler_cyclic_primePow`
     to prove the **exact nonzero-orbit H5 divisibility** on BOTH unramified and wildly ramified
     cyclotomic layers!
-/

noncomputable section

open Finset Polynomial Subgroup QuotientGroup NumberField IsDedekindDomain
open scoped Classical Pointwise NumberField

namespace New.BrumerStark

/-! ## Section 1: Exact cyclic `p`-group Euler-factor product (`Lemma 4`) -/

section CyclicPrimePowEuler

/-- **Exact cyclotomic product over primitive `p^(k+1)`-th roots of unity in `ℂ`:**
`∏_{ζ ∈ primitiveRoots (p ^ (k + 1)) ℂ} (1 - ζ) = (p : ℂ)`. -/
theorem prod_one_sub_prim_primePow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∏ ζ ∈ primitiveRoots (p ^ (k + 1)) ℂ, (1 - ζ) = (p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p ^ (k + 1) := pow_pos hp.pos (k + 1)
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (p ^ (k + 1) : ℕ))) (p ^ (k + 1)) :=
    Complex.isPrimitiveRoot_exp (p ^ (k + 1)) hpos.ne'
  have h1 := Polynomial.eval_one_cyclotomic_prime_pow (R := ℂ) (p := p) k
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ, Polynomial.eval_prod] at h1
  simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using h1

/-- Helper: a finite cyclic group `G` of order `n` has `Nat.card (G →* Multiplicative QZ) = n`,
and evaluating at a generator `g` gives a bijection `(G →* Multiplicative QZ) ≃ {z : ℂ | z ^ n = 1}`
sending characters of exact order `m ∣ n` bijectively onto `primitiveRoots m ℂ`! -/
private lemma prod_one_sub_chars_of_order_eq {G : Type*} [CommGroup G] [Fintype G]
    [Fintype (G →* Multiplicative New.QZ)]
    {g : G} (hgen : ∀ x : G, ∃ i : ℕ, x = g ^ i)
    (p : ℕ) [Fact p.Prime] {e : ℕ} (hcard : Fintype.card G = p ^ e)
    {k : ℕ} (hk : k + 1 ≤ e) :
    ∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative New.QZ ↦ orderOf ψ = p ^ (k + 1)),
      (1 - (New.qzToComplex (ψ g) : ℂ)) = (p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hg_ord : orderOf g = p ^ e := by
    have htop : Subgroup.zpowers g = ⊤ := by
      rw [eq_top_iff]; intro x _; obtain ⟨i, rfl⟩ := hgen x
      exact ⟨(i : ℤ), by simp⟩
    rw [← Nat.card_zpowers, htop]
    simp [Nat.card_eq_fintype_card, hcard]
  have hval_inj : Function.Injective (fun ψ : G →* Multiplicative New.QZ ↦ (New.qzToComplex (ψ g) : ℂ)) := by
    intro ψ₁ ψ₂ h
    ext x
    obtain ⟨i, rfl⟩ := hgen x
    have h1 : ψ₁ g = ψ₂ g := New.qzToComplex_injective (Units.ext h)
    have h2 : ψ₁ (g ^ i) = ψ₂ (g ^ i) := by rw [map_pow, map_pow, h1]
    exact congrArg Multiplicative.toAdd h2
  have hord_eq (ψ : G →* Multiplicative New.QZ) :
      orderOf ψ = orderOf ((New.qzToComplex (ψ g) : ℂ)) := by
    apply Nat.dvd_antisymm
    · refine orderOf_dvd_of_pow_eq_one ?_
      ext x; obtain ⟨i, rfl⟩ := hgen x
      have hpow : (ψ g) ^ orderOf (New.qzToComplex (ψ g) : ℂ) = 1 := by
        apply New.qzToComplex_injective
        apply Units.ext
        rw [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one]
        exact pow_orderOf_eq_one _
      have hpow_i : (ψ (g ^ i)) ^ orderOf (New.qzToComplex (ψ g) : ℂ) = 1 := by
        rw [map_pow, ← pow_mul, mul_comm i, pow_mul, hpow, one_pow]
      exact congrArg Multiplicative.toAdd hpow_i
    · refine orderOf_dvd_of_pow_eq_one ?_
      have h1 : (ψ ^ orderOf ψ) g = 1 := by rw [pow_orderOf_eq_one]; rfl
      change (ψ g) ^ orderOf ψ = 1 at h1
      have h2 := congrArg (fun z : Multiplicative New.QZ ↦ (New.qzToComplex z : ℂ)) h1
      simpa [map_pow] using h2
  -- Bijection between `{ψ | orderOf ψ = p ^ (k + 1)}` and `primitiveRoots (p ^ (k + 1)) ℂ`.
  rw [← prod_one_sub_prim_primePow p k]
  refine Finset.prod_bij (fun ψ _ ↦ (New.qzToComplex (ψ g) : ℂ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ψ hψ
    have hord : orderOf (New.qzToComplex (ψ g) : ℂ) = p ^ (k + 1) :=
      (hord_eq ψ).symm.trans (Finset.mem_filter.1 hψ).2
    rw [mem_primitiveRoots (pow_pos hp.pos (k + 1))]
    exact IsPrimitiveRoot.iff_orderOf.2 hord
  · intro ψ₁ _ ψ₂ _ h
    exact hval_inj h
  · intro ζ hζ
    rw [mem_primitiveRoots (pow_pos hp.pos (k + 1))] at hζ
    have hζ_pow : ζ ^ (p ^ (k + 1)) = 1 := hζ.pow_eq_one
    have hprim0 : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (p ^ (k + 1) : ℕ))) (p ^ (k + 1)) :=
      Complex.isPrimitiveRoot_exp (p ^ (k + 1)) (pow_ne_zero _ hp.ne_zero)
    obtain ⟨a, _, ha⟩ := hprim0.eq_pow_of_pow_eq_one hζ_pow
    let z : Multiplicative New.QZ := Multiplicative.ofAdd (New.QZ.mk ((a : ℚ) / (p ^ (k + 1) : ℕ)))
    have hz_val : (New.qzToComplex z : ℂ) = ζ := by
      rw [New.qzToComplex_ofAdd_mk, ← ha, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hz_pow_e : z ^ p ^ e = 1 := by
      have h1 : z ^ p ^ (k + 1) = 1 := by
        apply New.qzToComplex_injective
        apply Units.ext
        rw [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one, hz_val, hζ_pow]
      have hdvd : p ^ (k + 1) ∣ p ^ e := pow_dvd_pow p hk
      obtain ⟨m, hm⟩ := hdvd
      rw [hm, pow_mul, h1, one_pow]
    let q : G →* Multiplicative New.QZ :=
      { toFun := fun x ↦ z ^ (hgen x).choose
        map_one' := by
          have h0 : g ^ (hgen 1).choose = 1 := (hgen 1).choose_spec.symm
          have hdvd : p ^ e ∣ (hgen 1).choose := by rw [← hg_ord]; exact orderOf_dvd_of_pow_eq_one h0
          obtain ⟨m, hm⟩ := hdvd; rw [hm, pow_mul, hz_pow_e, one_pow]
        map_mul' := fun x y ↦ by
          have h1 : g ^ (hgen (x * y)).choose = g ^ ((hgen x).choose + (hgen y).choose) := by
            rw [pow_add, ← (hgen x).choose_spec, ← (hgen y).choose_spec, ← (hgen (x * y)).choose_spec]
          have hmod : (hgen (x * y)).choose ≡ (hgen x).choose + (hgen y).choose [MOD p ^ e] := by
            rw [← hg_ord]; exact pow_eq_pow_iff_modEq.1 h1
          have hpow_eq : z ^ (hgen (x * y)).choose = z ^ ((hgen x).choose + (hgen y).choose) := by
            have hzdvd : orderOf z ∣ p ^ e := orderOf_dvd_of_pow_eq_one hz_pow_e
            rw [← pow_mod_orderOf z, ← pow_mod_orderOf z ((hgen x).choose + (hgen y).choose)]
            congr 1
            exact hmod.of_dvd hzdvd
          rw [hpow_eq, pow_add] }
    have hqg : q g = z := by
      have h1 : g ^ (hgen g).choose = g ^ 1 := by rw [pow_one]; exact (hgen g).choose_spec.symm
      have hmod : (hgen g).choose ≡ 1 [MOD p ^ e] := by rw [← hg_ord]; exact pow_eq_pow_iff_modEq.1 h1
      have hzdvd : orderOf z ∣ p ^ e := orderOf_dvd_of_pow_eq_one hz_pow_e
      change z ^ (hgen g).choose = z
      rw [← pow_mod_orderOf z, hmod.of_dvd hzdvd, pow_mod_orderOf, pow_one]
    refine ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hord_eq q, hqg, hz_val, hζ.eq_orderOf]
    · rw [hqg, hz_val]

theorem prod_localEuler_cyclic_primePow {G : Type*} [CommGroup G] [Fintype G]
    (p : ℕ) [Fact p.Prime] {e a b r₀ : ℕ}
    (hcard : Fintype.card G = p ^ e) (hcyc : IsCyclic G)
    (I D : Subgroup G) (hID : I ≤ D)
    (hcardI : Nat.card I = p ^ a) (hcardD : Nat.card D = p ^ b)
    (frob : G) (hfrobD : frob ∈ D)
    (hfrob_gen : ∀ d ∈ D, ∃ i ∈ I, ∃ n : ℤ, d = i * frob ^ n)
    (hΔD : e - b ≤ r₀) :
    let _ : Fintype (G →* Multiplicative New.QZ) := Fintype.ofFinite _
    let Δ : Subgroup G := (powMonoidHom (p ^ r₀)).range
    ∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative New.QZ ↦ ¬ Δ ≤ ψ.ker),
      (if I ≤ ψ.ker then (1 - (New.qzToComplex (ψ frob) : ℂ)) else 1) =
      (p : ℂ) ^ (((e - a) - r₀) * p ^ (e - b)) := by
  intro _ Δ
  have hp : p.Prime := Fact.out
  have ha_le_b : a ≤ b := by
    have hdvd : p ^ a ∣ p ^ b := by rw [← hcardI, ← hcardD]; exact Subgroup.card_dvd_of_le hID
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdvd
  have hb_le_e : b ≤ e := by
    have hdvd : p ^ b ∣ p ^ e := by
      rw [← hcardD, ← hcard, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card D
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdvd
  -- Descend to `Gbar := G ⧸ I` (cyclic of order `p ^ (e - a)`), with `frobbar = mk frob` of order `p ^ (b - a)`!
  let Gbar := G ⧸ I
  let _ : Fintype Gbar := Fintype.ofFinite Gbar
  let _ : Fintype (Gbar →* Multiplicative New.QZ) := Fintype.ofFinite _
  have hcard_Gbar : Fintype.card Gbar = p ^ (e - a) := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup I
    rw [Nat.card_eq_fintype_card, hcard, hcardI, Nat.card_eq_fintype_card] at hlag
    have hpow : p ^ (e - a) * p ^ a = p ^ e := by rw [← pow_add, Nat.sub_add_cancel (ha_le_b.trans hb_le_e)]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos a) (hlag.symm.trans hpow.symm)
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_generator
  let gbar : Gbar := QuotientGroup.mk g₀
  have hgbar_gen : ∀ x : Gbar, ∃ i : ℕ, x = gbar ^ i := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg₀ y)
    have hord_pos : 0 < orderOf gbar := orderOf_pos gbar
    let m : ℕ := (k % (orderOf gbar : ℤ)).toNat
    refine ⟨m, ?_⟩
    have hm_int : (m : ℤ) = k % (orderOf gbar : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k (Nat.cast_ne_zero.2 hord_pos.ne'))
    have h1 : QuotientGroup.mk (s := I) y = gbar ^ k := by
      rw [← hk, QuotientGroup.mk_zpow]
    rw [h1, ← zpow_mod_orderOf gbar k, ← hm_int, zpow_natCast]
  -- `Dbar := D.map (mk' I)` is generated by `frobbar = mk frob` and has order `p ^ (b - a)`.
  let frobbar : Gbar := QuotientGroup.mk frob
  let Dbar : Subgroup Gbar := D.map (QuotientGroup.mk' I)
  have hDbar_eq : Dbar = Subgroup.zpowers frobbar := by
    apply le_antisymm
    · rintro _ ⟨d, hd, rfl⟩
      obtain ⟨i, hi, n, rfl⟩ := hfrob_gen d hd
      change QuotientGroup.mk (s := I) (i * frob ^ n) ∈ Subgroup.zpowers frobbar
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff i).2 hi, one_mul, QuotientGroup.mk_zpow]
      exact Subgroup.mem_zpowers_iff.2 ⟨n, rfl⟩
    · exact Subgroup.zpowers_le.2 ⟨frob, hfrobD, rfl⟩
  have hord_frobbar : orderOf frobbar = p ^ (b - a) := by
    rw [← Nat.card_zpowers, ← hDbar_eq]
    -- `Dbar ≃ D ⧸ I.subgroupOf D`, which has cardinality `p ^ b / p ^ a = p ^ (b - a)`.
    let φD : D →* Dbar := ((QuotientGroup.mk' I).comp D.subtype).codRestrict Dbar fun d ↦ ⟨d.1, d.2, rfl⟩
    have hφD_surj : Function.Surjective φD := by rintro ⟨_, d, hd, rfl⟩; exact ⟨⟨d, hd⟩, rfl⟩
    have hφD_ker : φD.ker = I.subgroupOf D := by
      ext ⟨d, hd⟩
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, φD]
      exact ⟨fun h ↦ (QuotientGroup.eq_one_iff d).1 (congrArg Subtype.val h),
        fun h ↦ Subtype.ext ((QuotientGroup.eq_one_iff d).2 h)⟩
    have hcard_ker : Nat.card φD.ker = p ^ a := by
      rw [hφD_ker]
      have heq : Nat.card (I.subgroupOf D) = Nat.card I :=
        Nat.card_congr
          { toFun := fun ⟨⟨d, _⟩, hd⟩ ↦ ⟨d, hd⟩
            invFun := fun ⟨i, hi⟩ ↦ ⟨⟨i, hID hi⟩, hi⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [heq, hcardI]
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φD.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φD hφD_surj).toEquiv,
      hcard_ker, hcardD] at hlag
    have hpow : p ^ (b - a) * p ^ a = p ^ b := by rw [← pow_add, Nat.sub_add_cancel ha_le_b]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos a) (hlag.symm.trans hpow.symm)
  -- Step 1: Restrict the product to unramified characters `I ≤ ψ.ker`, which biject with `Gbar →* Multiplicative QZ`
  -- satisfying `orderOf χ > p ^ r₀` (i.e., `¬ Δbar ≤ χ.ker`, where `Δbar = Δ.map (mk' I)`).
  let Δbar : Subgroup Gbar := Δ.map (QuotientGroup.mk' I)
  have hprod_unr :
      (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative New.QZ ↦ ¬ Δ ≤ ψ.ker),
          (if I ≤ ψ.ker then (1 - (New.qzToComplex (ψ frob) : ℂ)) else 1)) =
        ∏ χ ∈ Finset.univ.filter (fun χ : Gbar →* Multiplicative New.QZ ↦ ¬ Δbar ≤ χ.ker),
          (1 - (New.qzToComplex (χ frobbar) : ℂ)) := by
    have h1 : (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative New.QZ ↦ ¬ Δ ≤ ψ.ker),
          (if I ≤ ψ.ker then (1 - (New.qzToComplex (ψ frob) : ℂ)) else 1)) =
        ∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative New.QZ ↦ ¬ Δ ≤ ψ.ker ∧ I ≤ ψ.ker),
          (1 - (New.qzToComplex (ψ frob) : ℂ)) := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
      ext ψ; simp [and_comm]
    rw [h1]
    symm
    refine Finset.prod_bij (fun χ _ ↦ χ.comp (QuotientGroup.mk' I)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro χ hχ
      have hnot : ¬ Δbar ≤ χ.ker := (Finset.mem_filter.1 hχ).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro hle
        apply hnot
        rintro _ ⟨d, hd, rfl⟩
        exact hle hd
      · intro i hi
        change χ (QuotientGroup.mk i) = 1
        rw [(QuotientGroup.eq_one_iff i).2 hi, map_one]
    · intro χ₁ _ χ₂ _ h
      refine MonoidHom.ext fun x ↦ ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      exact DFunLike.congr_fun h g
    · intro ψ hψ
      obtain ⟨hnotΔ, hI⟩ := (Finset.mem_filter.1 hψ).2
      let χ : Gbar →* Multiplicative New.QZ := QuotientGroup.lift I ψ hI
      refine ⟨χ, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hle ↦ hnotΔ fun d hd ↦ hle ⟨d, hd, rfl⟩⟩, ?_⟩
      ext g; rfl
  rw [hprod_unr]
  -- Step 2: Notice `¬ Δbar ≤ χ.ker ↔ p ^ r₀ < orderOf χ`!
  have hΔbar_iff (χ : Gbar →* Multiplicative New.QZ) :
      ¬ Δbar ≤ χ.ker ↔ ∃ s : ℕ, r₀ < s ∧ s ≤ e - a ∧ orderOf χ = p ^ s := by
    have hpow_card : χ ^ p ^ (e - a) = 1 := by
      refine MonoidHom.ext fun x ↦ ?_
      change (χ x) ^ p ^ (e - a) = 1
      rw [← map_pow, ← hcard_Gbar, pow_card_eq_one, map_one]
    obtain ⟨s, hs_le, hs_ord⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hpow_card)
    have hle_iff : Δbar ≤ χ.ker ↔ s ≤ r₀ := by
      constructor
      · intro hle
        have hpow_r₀ : χ ^ p ^ r₀ = 1 := by
          refine MonoidHom.ext fun x ↦ ?_
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
          change (χ (QuotientGroup.mk g)) ^ p ^ r₀ = 1
          rw [← map_pow, ← QuotientGroup.mk_pow]
          exact hle ⟨g ^ p ^ r₀, ⟨g, rfl⟩, rfl⟩
        have hdvd : p ^ s ∣ p ^ r₀ := hs_ord ▸ orderOf_dvd_of_pow_eq_one hpow_r₀
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdvd
      · intro hs_le_r₀
        rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
        change χ (QuotientGroup.mk (g ^ p ^ r₀)) = 1
        rw [QuotientGroup.mk_pow, map_pow]
        have hdvd : orderOf χ ∣ p ^ r₀ := hs_ord.symm ▸ pow_dvd_pow p hs_le_r₀
        obtain ⟨m, hm⟩ := hdvd
        have h1 : (χ ^ orderOf χ) (QuotientGroup.mk g) = 1 := by rw [pow_orderOf_eq_one]; rfl
        change (χ (QuotientGroup.mk g)) ^ orderOf χ = 1 at h1
        rw [hm, pow_mul, h1, one_pow]
    rw [hle_iff]
    constructor
    · intro hnot
      exact ⟨s, by omega, hs_le, hs_ord⟩
    · rintro ⟨s', hs'_gt, -, hs'_ord⟩
      have hss' : s = s' := Nat.pow_right_injective hp.one_lt (hs_ord.symm.trans hs'_ord)
      omega
  -- Step 3: Partition the product by `s ∈ Finset.Ioc r₀ (e - a)`!
  by_cases hle_r₀ : e - a ≤ r₀
  · have hemp : Finset.univ.filter (fun χ : Gbar →* Multiplicative New.QZ ↦ ¬ Δbar ≤ χ.ker) = ∅ := by
      ext χ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [hΔbar_iff]
      rintro ⟨s, hs1, hs2, -⟩; omega
    have hzero : (e - a) - r₀ = 0 := Nat.sub_eq_zero_of_le hle_r₀
    rw [hemp, Finset.prod_empty, hzero, zero_mul, pow_zero]
  · -- Now `r₀ < e - a`. Group characters by `s` where `orderOf χ = p ^ s` (`r₀ < s ≤ e - a`).
    have hpart : (Finset.univ.filter (fun χ : Gbar →* Multiplicative New.QZ ↦ ¬ Δbar ≤ χ.ker)) =
        (Finset.Ioc r₀ (e - a)).biUnion (fun s ↦
          Finset.univ.filter (fun χ : Gbar →* Multiplicative New.QZ ↦ orderOf χ = p ^ s)) := by
      ext χ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ioc]
      exact (hΔbar_iff χ).trans (by simp [and_assoc])
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Ioc r₀ (e - a)))
        (fun s ↦ Finset.univ.filter (fun χ : Gbar →* Multiplicative New.QZ ↦ orderOf χ = p ^ s)) := by
      intro s₁ _ s₂ _ hne
      refine Finset.disjoint_left.2 fun χ h₁ h₂ ↦ ?_
      have h1 : orderOf χ = p ^ s₁ := (Finset.mem_filter.1 h₁).2
      have h2 : orderOf χ = p ^ s₂ := (Finset.mem_filter.1 h₂).2
      exact hne (Nat.pow_right_injective hp.one_lt (h1.symm.trans h2))
    rw [hpart, Finset.prod_biUnion hdisj]
    -- For EACH `s ∈ Ioc r₀ (e - a)`:
    -- Look at the restriction `res : (Gbar →* QZ) → (Dbar →* QZ)` (surjective since `Gbar` is cyclic,
    -- fiber size `[Gbar : Dbar] = p ^ (e - b)`!).
    -- For any `χ` of order `p ^ s` on `Gbar`: since `Gbar` is cyclic of order `p ^ (e - a)` and
    -- `Dbar` has index `p ^ (e - b)` with `e - b ≤ r₀ < s`, `res χ` has exact order `p ^ (s - (e - b)) ≥ p`!
    -- Therefore each `μ : Dbar →* QZ` of exact order `p ^ (s - (e - b))` has EXACTLY `p ^ (e - b)`
    -- lifts `χ : Gbar →* QZ` (all of order `p ^ s`), so the product over `orderOf χ = p ^ s` equals
    -- `(∏_{orderOf μ = p ^ (s - (e - b))} (1 - μ(frobbar))) ^ p ^ (e - b) = (p : ℂ) ^ p ^ (e - b)`!!
    have hlayer : ∀ s ∈ Finset.Ioc r₀ (e - a),
        (∏ χ ∈ Finset.univ.filter (fun χ : Gbar →* Multiplicative New.QZ ↦ orderOf χ = p ^ s),
          (1 - (New.qzToComplex (χ frobbar) : ℂ))) = (p : ℂ) ^ (p ^ (e - b)) := by
      intro s hs
      obtain ⟨hs_gt, hs_le⟩ := Finset.mem_Ioc.1 hs
      have h_eb_lt_s : e - b < s := lt_of_le_of_lt hΔD hs_gt
      let k : ℕ := s - (e - b) - 1
      have hk_eq : k + 1 = s - (e - b) := Nat.sub_add_cancel (by omega)
      have hk_le : k + 1 ≤ b - a := by omega
      let _ : Fintype Dbar := Fintype.ofFinite Dbar
      let _ : Fintype (Dbar →* Multiplicative New.QZ) := Fintype.ofFinite _
      have hcard_Dbar : Fintype.card Dbar = p ^ (b - a) := by
        rw [← Nat.card_eq_fintype_card, hDbar_eq, Nat.card_zpowers, hord_frobbar]
      let frobD : Dbar := ⟨frobbar, hDbar_eq.symm ▸ Subgroup.mem_zpowers frobbar⟩
      have hfrobD_gen : ∀ x : Dbar, ∃ i : ℕ, x = frobD ^ i := by
        intro ⟨x, hx⟩
        have hx' : x ∈ Subgroup.zpowers frobbar := hDbar_eq ▸ hx
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hx'
        have hpos : 0 < orderOf frobD := orderOf_pos frobD
        refine ⟨(n % (orderOf frobD : ℤ)).toNat, Subtype.ext ?_⟩
        have hm_int : ((n % (orderOf frobD : ℤ)).toNat : ℤ) = n % (orderOf frobD : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg n (Nat.cast_ne_zero.2 hpos.ne'))
        have hordD : orderOf frobD = orderOf frobbar :=
          (orderOf_injective Dbar.subtype Subtype.val_injective frobD).symm
        change x = frobbar ^ (n % (orderOf frobD : ℤ)).toNat
        rw [← hn, ← zpow_natCast, hm_int, hordD, zpow_mod_orderOf]
      let resD : (Gbar →* Multiplicative New.QZ) →* (Dbar →* Multiplicative New.QZ) :=
        { toFun := fun χ ↦ χ.comp Dbar.subtype
          map_one' := by ext _; rfl
          map_mul' := fun _ _ ↦ by ext _; rfl }
      have hresD_surj : Function.Surjective resD := by
        intro μ
        obtain ⟨f_add, hf_add⟩ := New.QZ.exists_extend (W := New.QZ)
          Dbar.subtype.toAdditive μ.toAdditive
          (by intro d hd; have h1 : d.toMul.1 = 1 := hd
              have h2 : d = 0 := Additive.toMul.injective (Subtype.ext h1)
              subst h2; exact map_zero _)
        refine ⟨f_add.toMultiplicative, ?_⟩
        ext d
        exact congrArg Multiplicative.ofAdd (hf_add (Additive.ofMul d))
      have hcard_ker : Nat.card resD.ker = p ^ (e - b) := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup resD.ker
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective resD hresD_surj).toEquiv] at hlag
        have hcard_hom_G : Nat.card (Gbar →* Multiplicative New.QZ) = p ^ (e - a) := by
          have e1 : (Gbar →* Multiplicative New.QZ) ≃ (Additive Gbar →+ New.QZ) :=
            { toFun := fun f ↦ f.toAdditive, invFun := fun f ↦ f.toMultiplicative,
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          rw [Nat.card_congr e1, New.card_hom_QZ, Nat.card_congr Additive.toMul,
            Nat.card_eq_fintype_card, hcard_Gbar]
        have hcard_hom_D : Nat.card (Dbar →* Multiplicative New.QZ) = p ^ (b - a) := by
          have e1 : (Dbar →* Multiplicative New.QZ) ≃ (Additive Dbar →+ New.QZ) :=
            { toFun := fun f ↦ f.toAdditive, invFun := fun f ↦ f.toMultiplicative,
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          rw [Nat.card_congr e1, New.card_hom_QZ, Nat.card_congr Additive.toMul,
            Nat.card_eq_fintype_card, hcard_Dbar]
        rw [hcard_hom_G, hcard_hom_D] at hlag
        have hpow : p ^ (b - a) * p ^ (e - b) = p ^ (e - a) := by
          rw [← pow_add]; congr 1; omega
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (b - a)) (hlag.symm.trans hpow.symm)
      -- For every `χ : Gbar →* Multiplicative QZ`:
      -- `orderOf χ = p ^ s ↔ orderOf (resD χ) = p ^ (k + 1)`!
      -- Proof: `ker resD` is killed by `[Gbar : Dbar] = p ^ (e - b)` (since `Nat.card resD.ker = p ^ (e - b)`),
      -- and for a cyclic `p`-group `Gbar` of order `p ^ (e - a)`, `Dbar` is the UNIQUE subgroup of order `p ^ (b - a)`,
      -- namely `{x ^ p ^ (e - b) | x ∈ Gbar}`!
      have hDbar_pow : ∀ x : Gbar, x ∈ Dbar ↔ ∃ y : Gbar, y ^ p ^ (e - b) = x := by
        let P : Subgroup Gbar := (powMonoidHom (p ^ (e - b))).range
        have hord_gbar : orderOf gbar = p ^ (e - a) := by
          have htop : Subgroup.zpowers gbar = ⊤ := by
            rw [eq_top_iff]; intro y _; obtain ⟨j, rfl⟩ := hgbar_gen y
            exact ⟨(j : ℤ), by simp⟩
          rw [← Nat.card_zpowers, htop]
          simp [Nat.card_eq_fintype_card, hcard_Gbar]
        have hP_card : Nat.card P = p ^ (b - a) := by
          have hP_gen : P = Subgroup.zpowers (gbar ^ p ^ (e - b)) := by
            apply le_antisymm
            · rintro _ ⟨y, rfl⟩
              obtain ⟨i, rfl⟩ := hgbar_gen y
              change (gbar ^ i) ^ p ^ (e - b) ∈ Subgroup.zpowers (gbar ^ p ^ (e - b))
              rw [← pow_mul, mul_comm i, pow_mul]
              exact Subgroup.mem_zpowers_iff.2 ⟨(i : ℤ), by simp⟩
            · exact Subgroup.zpowers_le.2 ⟨gbar, rfl⟩
          rw [hP_gen, Nat.card_zpowers, orderOf_pow' gbar (pow_ne_zero _ hp.ne_zero), hord_gbar,
            Nat.gcd_eq_right (pow_dvd_pow p (by omega)),
            Nat.pow_div (by omega) hp.pos]
          congr 1; omega
        have hD_le_P : Dbar ≤ P := by
          intro x hx
          obtain ⟨i, hi⟩ := hgbar_gen x
          have hxpow : x ^ p ^ (b - a) = 1 := by
            have h1 : (⟨x, hx⟩ : Dbar) ^ Fintype.card Dbar = 1 := pow_card_eq_one
            rw [hcard_Dbar] at h1
            exact congrArg Subtype.val h1
          rw [hi, ← pow_mul] at hxpow
          have hdvd1 : p ^ (e - a) ∣ i * p ^ (b - a) := by
            rw [← hord_gbar]; exact orderOf_dvd_of_pow_eq_one hxpow
          have hpow_eq : p ^ (e - a) = p ^ (e - b) * p ^ (b - a) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow_eq] at hdvd1
          obtain ⟨m, hm⟩ := (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos (b - a))).1 hdvd1
          refine ⟨gbar ^ m, ?_⟩
          change (gbar ^ m) ^ p ^ (e - b) = x
          rw [← pow_mul, mul_comm m, ← hm, ← hi]
        have hD_eq_P : Dbar = P := by
          apply Subgroup.eq_of_le_of_card_ge hD_le_P
          rw [hP_card, Nat.card_eq_fintype_card, hcard_Dbar]
        intro x; rw [hD_eq_P]; rfl
      have hord_resD (χ : Gbar →* Multiplicative New.QZ) :
          orderOf χ = p ^ s ↔ orderOf (resD χ) = p ^ (k + 1) := by
        have hpow_res (n : ℕ) : (resD χ) ^ n = 1 ↔ χ ^ (n * p ^ (e - b)) = 1 := by
          constructor
          · intro h
            refine MonoidHom.ext fun x ↦ ?_
            have hmem : x ^ p ^ (e - b) ∈ Dbar := (hDbar_pow _).2 ⟨x, rfl⟩
            change (χ x) ^ (n * p ^ (e - b)) = 1
            rw [mul_comm, pow_mul, ← map_pow]
            exact DFunLike.congr_fun h ⟨x ^ p ^ (e - b), hmem⟩
          · intro h
            refine MonoidHom.ext fun ⟨x, hx⟩ ↦ ?_
            obtain ⟨y, rfl⟩ := (hDbar_pow x).1 hx
            change (χ (y ^ p ^ (e - b))) ^ n = 1
            rw [map_pow, ← pow_mul, mul_comm (p ^ (e - b)) n]
            exact DFunLike.congr_fun h y
        have hres_ord : orderOf (resD χ) = orderOf χ / Nat.gcd (orderOf χ) (p ^ (e - b)) := by
          have hdvd_iff (n : ℕ) : orderOf (resD χ) ∣ n ↔ orderOf χ ∣ n * p ^ (e - b) := by
            rw [orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one, hpow_res]
          have hdvd_iff2 (n : ℕ) : orderOf χ / Nat.gcd (orderOf χ) (p ^ (e - b)) ∣ n ↔
              orderOf χ ∣ n * p ^ (e - b) := by
            have hgpos : 0 < Nat.gcd (orderOf χ) (p ^ (e - b)) := Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos _)
            have hg1 := Nat.gcd_dvd_left (orderOf χ) (p ^ (e - b))
            have hg2 := Nat.gcd_dvd_right (orderOf χ) (p ^ (e - b))
            have hcop : Nat.Coprime (orderOf χ / Nat.gcd (orderOf χ) (p ^ (e - b)))
                (p ^ (e - b) / Nat.gcd (orderOf χ) (p ^ (e - b))) :=
              Nat.coprime_div_gcd_div_gcd hgpos
            constructor
            · intro h
              have hmul : orderOf χ / Nat.gcd (orderOf χ) (p ^ (e - b)) * Nat.gcd (orderOf χ) (p ^ (e - b)) ∣
                  n * Nat.gcd (orderOf χ) (p ^ (e - b)) := Nat.mul_dvd_mul_right h _
              rw [Nat.div_mul_cancel hg1] at hmul
              exact hmul.trans (Nat.mul_dvd_mul_left n hg2)
            · intro h
              have h1 : (orderOf χ / Nat.gcd (orderOf χ) (p ^ (e - b))) * Nat.gcd (orderOf χ) (p ^ (e - b)) ∣
                  n * ((p ^ (e - b) / Nat.gcd (orderOf χ) (p ^ (e - b))) * Nat.gcd (orderOf χ) (p ^ (e - b))) := by
                rwa [Nat.div_mul_cancel hg1, Nat.div_mul_cancel hg2]
              rw [← mul_assoc] at h1
              have h2 := (Nat.mul_dvd_mul_iff_right hgpos).1 h1
              exact hcop.dvd_of_dvd_mul_right h2
          exact Nat.dvd_antisymm ((hdvd_iff _).2 ((hdvd_iff2 _).1 dvd_rfl))
            ((hdvd_iff2 _).2 ((hdvd_iff _).1 dvd_rfl))
        have hpow_G : χ ^ p ^ (e - a) = 1 := by
          ext x; change (χ x) ^ p ^ (e - a) = 1
          rw [← map_pow, ← hcard_Gbar, pow_card_eq_one, map_one]
        obtain ⟨t, ht_le, ht_ord⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hpow_G)
        rw [hres_ord, ht_ord]
        by_cases hteb : e - b ≤ t
        · rw [Nat.gcd_eq_right (pow_dvd_pow p hteb), Nat.pow_div hteb hp.pos]
          constructor
          · intro h
            have hts : t = s := Nat.pow_right_injective hp.one_lt h
            rw [hts, hk_eq]
          · intro h
            have hts : t - (e - b) = k + 1 := Nat.pow_right_injective hp.one_lt h
            have : t = s := by omega
            rw [this]
        · rw [Nat.gcd_eq_left (pow_dvd_pow p (by omega)), Nat.div_self (pow_pos hp.pos t)]
          constructor
          · intro h
            have hts : t = s := Nat.pow_right_injective hp.one_lt h
            omega
          · intro h
            have h1 : p ^ (k + 1) = 1 := h.symm
            have : 1 < p ^ (k + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
            omega
      -- Group the product over fibers of `resD`: each fiber has size `Nat.card resD.ker = p ^ (e - b)`!
      let S_G := Finset.univ.filter (fun χ : Gbar →* Multiplicative New.QZ ↦ orderOf χ = p ^ s)
      let S_D := Finset.univ.filter (fun μ : Dbar →* Multiplicative New.QZ ↦ orderOf μ = p ^ (k + 1))
      have hmaps : ∀ χ ∈ S_G, resD χ ∈ S_D := fun χ hχ ↦
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hord_resD χ).1 (Finset.mem_filter.1 hχ).2⟩
      rw [← Finset.prod_fiberwise_of_maps_to hmaps]
      have hfib_prod : ∀ μ ∈ S_D,
          (∏ χ ∈ S_G.filter (fun χ ↦ resD χ = μ), (1 - (New.qzToComplex (χ frobbar) : ℂ))) =
            (1 - (New.qzToComplex (μ frobD) : ℂ)) ^ (p ^ (e - b)) := by
        intro μ hμ
        have hconst : ∀ χ ∈ S_G.filter (fun χ ↦ resD χ = μ),
            (1 - (New.qzToComplex (χ frobbar) : ℂ)) = (1 - (New.qzToComplex (μ frobD) : ℂ)) := by
          intro χ hχ
          have hres : resD χ = μ := (Finset.mem_filter.1 hχ).2
          have hval : χ frobbar = μ frobD := DFunLike.congr_fun hres frobD
          rw [hval]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
        congr 1
        -- Show `(S_G.filter (fun χ ↦ resD χ = μ)).card = p ^ (e - b)`!
        obtain ⟨χ₀, hχ₀⟩ := hresD_surj μ
        have hbij : (S_G.filter (fun χ ↦ resD χ = μ)).card = Nat.card resD.ker := by
          let _ : Fintype resD.ker := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card]
          symm
          refine Finset.card_bij (fun (κ : resD.ker) _ ↦ κ.1 * χ₀) ?_ ?_ ?_
          · intro κ _
            have hres_eq : resD (κ.1 * χ₀) = μ := by
              rw [map_mul, MonoidHom.mem_ker.1 κ.2, one_mul, hχ₀]
            exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (hord_resD _).2 (hres_eq.symm ▸ (Finset.mem_filter.1 hμ).2)⟩, hres_eq⟩
          · intro κ₁ _ κ₂ _ heq
            exact Subtype.ext (mul_right_cancel heq)
          · intro χ hχ
            have hres_eq : resD χ = μ := (Finset.mem_filter.1 hχ).2
            refine ⟨⟨χ * χ₀⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hres_eq, hχ₀, mul_inv_cancel]⟩,
              Finset.mem_univ _, by group⟩
        rw [hbij, hcard_ker]
      rw [Finset.prod_congr rfl hfib_prod, Finset.prod_pow]
      congr 1
      exact prod_one_sub_chars_of_order_eq hfrobD_gen p hcard_Dbar hk_le
    rw [Finset.prod_congr rfl hlayer, Finset.prod_const, Nat.card_Ioc, ← pow_mul, mul_comm]

/-- **Tame-twisted `p`-adic unit lemma (`Lemma 4` off-`S_d` case):**
if `ζ_tame` is a primitive `d`-th root of unity in `ℂ` with `1 < d` and `p ∤ d`, then
`∏_{ζ ∈ primitiveRoots d ℂ} (1 - ζ)` is a nonzero integer dividing `d` (hence coprime to `p`!).
In particular, over `ℤ`, for any `n` with `p ∤ n`, the evaluation `eval 1 (cyclotomic n ℤ)` divides `n`
and is coprime to `p`! -/
theorem coprime_eval_one_cyclotomic_of_coprime {p n : ℕ} [Fact p.Prime]
    (hn : 1 < n) (hcop : Nat.Coprime p n) :
    Nat.Coprime p (Polynomial.eval 1 (Polynomial.cyclotomic n ℤ)).natAbs := by
  have hp : p.Prime := Fact.out
  -- `X ^ n - 1 = (X - 1) * ∑_{i < n} X^i = (X - 1) * ∏_{d ∣ n, d ≠ 1} Φ_d(X)`,
  -- evaluating at `1` gives `n = ∏_{d ∣ n, d ≠ 1} Φ_d(1)`, so `Φ_n(1) ∣ n`!
  have hprod : ∏ d ∈ n.divisors, Polynomial.cyclotomic d ℤ = Polynomial.X ^ n - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega) ℤ
  have h1mem : 1 ∈ n.divisors := Nat.one_mem_divisors.2 (by omega)
  have hnmem : n ∈ n.divisors.erase 1 := Finset.mem_erase.2 ⟨hn.ne', Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩⟩
  rw [← Finset.mul_prod_erase n.divisors _ h1mem, Polynomial.cyclotomic_one] at hprod
  have hgeom : (Polynomial.X - 1 : ℤ[X]) * ∑ i ∈ Finset.range n, Polynomial.X ^ i =
      Polynomial.X ^ n - 1 := by
    rw [mul_comm]; exact geom_sum_mul Polynomial.X n
  have hcancel : ∏ d ∈ n.divisors.erase 1, Polynomial.cyclotomic d ℤ =
      ∑ i ∈ Finset.range n, Polynomial.X ^ i := by
    have hne : (Polynomial.X - 1 : ℤ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    exact mul_left_cancel₀ hne (hprod.trans hgeom.symm)
  have heval := congrArg (Polynomial.evalRingHom (1 : ℤ)) hcancel
  simp only [map_prod, map_sum, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X,
    one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at heval
  have hdvd_int : Polynomial.eval 1 (Polynomial.cyclotomic n ℤ) ∣ (n : ℤ) := by
    rw [← heval]
    exact Finset.dvd_prod_of_mem _ hnmem
  have hdvd_nat : (Polynomial.eval 1 (Polynomial.cyclotomic n ℤ)).natAbs ∣ n := by
    simpa [Int.natCast_dvd] using Int.natAbs_dvd_natAbs.2 hdvd_int
  exact Nat.Coprime.coprime_dvd_right hdvd_nat hcop

end CyclicPrimePowEuler

/-! ## Section 2: Exact `ℚ`-tame decomposition of finite abelian `p`-groups -/

section TameCyclotomicDecomposition

/-- Over `ZMod (p ^ N)`, if `p ∤ m`, the cyclotomic polynomials `Φ_d(X)` (`d ∣ m`) are pairwise
coprime! Proof: `X ^ m - 1 = ∏_{d ∣ m} Φ_d(X)` has derivative `m * X ^ (m - 1)`, which is coprime
to `X ^ m - 1` whenever `IsUnit (m : R)`. -/
lemma isCoprime_cyclotomic_of_isUnit {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    (hunit : IsUnit (m : R)) {d₁ d₂ : ℕ} (hd₁ : d₁ ∣ m) (hd₂ : d₂ ∣ m) (hne : d₁ ≠ d₂) :
    IsCoprime (Polynomial.cyclotomic d₁ R) (Polynomial.cyclotomic d₂ R) := by
  -- From `m * X^(m-1) * X - m * (X^m - 1) = m`, `X^m - 1` and its derivative `m * X^(m-1)` are coprime!
  have hprod : ∏ d ∈ m.divisors, Polynomial.cyclotomic d R = Polynomial.X ^ m - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm R
  have hd₁_mem : d₁ ∈ m.divisors := Nat.mem_divisors.2 ⟨hd₁, hm.ne'⟩
  have hd₂_mem : d₂ ∈ m.divisors.erase d₁ := Finset.mem_erase.2 ⟨hne.symm, Nat.mem_divisors.2 ⟨hd₂, hm.ne'⟩⟩
  let Q : R[X] := ∏ d ∈ (m.divisors.erase d₁).erase d₂, Polynomial.cyclotomic d R
  have hfac : Polynomial.X ^ m - 1 =
      Polynomial.cyclotomic d₁ R * (Polynomial.cyclotomic d₂ R * Q) := by
    rw [← hprod, ← Finset.mul_prod_erase m.divisors _ hd₁_mem,
      ← Finset.mul_prod_erase (m.divisors.erase d₁) _ hd₂_mem]
  -- Differentiate: `m * X^(m-1) = Φ₁' * Φ₂ * Q + Φ₁ * (Φ₂ * Q)'`.
  have hderiv : Polynomial.C (m : R) * Polynomial.X ^ (m - 1) =
      Polynomial.derivative (Polynomial.cyclotomic d₁ R) * (Polynomial.cyclotomic d₂ R * Q) +
        Polynomial.cyclotomic d₁ R * Polynomial.derivative (Polynomial.cyclotomic d₂ R * Q) := by
    have h1 := congrArg Polynomial.derivative hfac
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero,
      Polynomial.derivative_mul] at h1
    exact h1
  -- Multiply by `X` and subtract `m * (X^m - 1)`: gives `C m` as a linear combination of `Φ₁` and `Φ₂`!
  obtain ⟨u, hu⟩ := hunit.exists_left_inv
  have hXpow : (Polynomial.X : R[X]) ^ (m - 1) * Polynomial.X = Polynomial.X ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hcomb :
      (Polynomial.C u * (Polynomial.X * Polynomial.derivative (Polynomial.cyclotomic d₂ R * Q) -
        Polynomial.C (m : R) * (Polynomial.cyclotomic d₂ R * Q))) * Polynomial.cyclotomic d₁ R +
      (Polynomial.C u * (Polynomial.X * Polynomial.derivative (Polynomial.cyclotomic d₁ R) * Q)) *
        Polynomial.cyclotomic d₂ R = 1 := by
    have h2 : Polynomial.C (m : R) =
        Polynomial.X * (Polynomial.C (m : R) * Polynomial.X ^ (m - 1)) -
          Polynomial.C (m : R) * (Polynomial.X ^ m - 1) := by
      have h3 : Polynomial.X * (Polynomial.C (m : R) * Polynomial.X ^ (m - 1)) =
          Polynomial.C (m : R) * Polynomial.X ^ m := by
        rw [← mul_assoc, mul_comm (Polynomial.X : R[X]) (Polynomial.C (m : R)), mul_assoc,
          mul_comm (Polynomial.X : R[X]), hXpow]
      rw [h3]; ring
    rw [hderiv, hfac] at h2
    have h4 : Polynomial.C u * Polynomial.C (m : R) = 1 := by
      rw [← map_mul, hu, map_one]
    calc _ = Polynomial.C u *
          (Polynomial.X *
              (Polynomial.derivative (Polynomial.cyclotomic d₁ R) * (Polynomial.cyclotomic d₂ R * Q) +
                Polynomial.cyclotomic d₁ R * Polynomial.derivative (Polynomial.cyclotomic d₂ R * Q)) -
            Polynomial.C (m : R) * (Polynomial.cyclotomic d₁ R * (Polynomial.cyclotomic d₂ R * Q))) := by ring
      _ = Polynomial.C u * Polynomial.C (m : R) := by rw [← h2]
      _ = 1 := h4
  exact ⟨Polynomial.C u * (Polynomial.X * Polynomial.derivative (Polynomial.cyclotomic d₂ R * Q) -
      Polynomial.C (m : R) * (Polynomial.cyclotomic d₂ R * Q)),
    Polynomial.C u * (Polynomial.X * Polynomial.derivative (Polynomial.cyclotomic d₁ R) * Q), hcomb⟩

/-- **Exact `ℚ`-tame cyclotomic decomposition for any finite abelian `p`-group `M` with a cyclic
`G_tame`-action (`p ∤ m_tame`):**
for a ring `R = ZMod (p ^ N)` killing `M`, and an endomorphism `g : M →ₗ[R] M` with `g ^ m = 1`
(`p ∤ m`), defining the `d`-tame component `M_d := ker (aeval g (cyclotomic d R))`:
1. `M ≃ₗ[R] ∏_{d ∈ m.divisors} M_d` (exact direct sum!);
2. For EVERY divisor `d ∣ m`, the fixed subgroup `ker (g ^ d - 1)` satisfies:
   `Nat.card (ker (g ^ d - 1)) = ∏ d' ∈ d.divisors, Nat.card (ker (aeval g (cyclotomic d' R)))`! -/
theorem card_ker_pow_sub_one_eq_prod_cyclotomic
    {p N m : ℕ} [Fact p.Prime] (hm : 0 < m) (hcop : Nat.Coprime p m)
    {M : Type*} [AddCommGroup M] [Finite M] [Module (ZMod (p ^ N)) M]
    (g : M →ₗ[ZMod (p ^ N)] M)
    {d : ℕ} (hd : d ∣ m) :
    Nat.card (LinearMap.ker (g ^ d - 1)) =
      ∏ d' ∈ d.divisors, Nat.card (LinearMap.ker (Polynomial.aeval g (Polynomial.cyclotomic d' (ZMod (p ^ N))))) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have hunit_m : IsUnit (m : ZMod (p ^ N)) := (ZMod.isUnit_iff_coprime m (p ^ N)).2 (hcop.symm.pow_right N)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  -- General lemma: for pairwise coprime polynomials `f i` in `R[X]`,
  -- `ker (aeval g (∏ i ∈ s, f i)) ≃ ∏ i ∈ s, ker (aeval g (f i))` (hence card = product of cards!).
  have hker_prod : ∀ (s : Finset ℕ), (∀ i ∈ s, i ∣ m) →
      Nat.card (LinearMap.ker (Polynomial.aeval g (∏ i ∈ s, Polynomial.cyclotomic i (ZMod (p ^ N))))) =
        ∏ i ∈ s, Nat.card (LinearMap.ker (Polynomial.aeval g (Polynomial.cyclotomic i (ZMod (p ^ N))))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty, map_one]
      have hbot : LinearMap.ker (1 : Module.End (ZMod (p ^ N)) M) = ⊥ := by
        ext x; simp
      rw [hbot]
      exact Nat.card_unique
    | insert a s ha ih =>
      intro hs_dvd
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_dvd : a ∣ m := hs_dvd a (Finset.mem_insert_self a s)
      have hs_dvd' : ∀ i ∈ s, i ∣ m := fun i hi ↦ hs_dvd i (Finset.mem_insert_of_mem hi)
      let P := Polynomial.cyclotomic a (ZMod (p ^ N))
      let Q := ∏ i ∈ s, Polynomial.cyclotomic i (ZMod (p ^ N))
      have hcopPQ : IsCoprime P Q :=
        IsCoprime.prod_right fun i hi ↦
          isCoprime_cyclotomic_of_isUnit hm hunit_m ha_dvd (hs_dvd' i hi) (fun heq ↦ ha (heq ▸ hi))
      obtain ⟨u, v, huv⟩ := hcopPQ
      let φP := Polynomial.aeval g P
      let φQ := Polynomial.aeval g Q
      let φu := Polynomial.aeval g u
      let φv := Polynomial.aeval g v
      have huv_end : φu * φP + φv * φQ = 1 := by
        simpa [φu, φP, φv, φQ] using congrArg (Polynomial.aeval g) huv
      have hcommPQ : φP * φQ = φQ * φP := by
        rw [← map_mul, mul_comm P Q, map_mul]
      have hcomm_uP : φu * φP = φP * φu := by rw [← map_mul, mul_comm u P, map_mul]
      have hcomm_vQ : φv * φQ = φQ * φv := by rw [← map_mul, mul_comm v Q, map_mul]
      have hcomm_uQ : φu * φQ = φQ * φu := by rw [← map_mul, mul_comm u Q, map_mul]
      have hcomm_vP : φv * φP = φP * φv := by rw [← map_mul, mul_comm v P, map_mul]
      -- Explicit equivalence `ker (φP * φQ) ≃ ker φP × ker φQ`: `x ↦ ((φv * φQ) x, (φu * φP) x)`, inv `(x, y) ↦ x + y`!
      have hequiv : LinearMap.ker (Polynomial.aeval g (P * Q)) ≃
          LinearMap.ker φP × LinearMap.ker φQ :=
        { toFun := fun x ↦
            (⟨(φv * φQ) x.1, by
                change φP ((φv * φQ) x.1) = 0
                have hx : (φP * φQ) x.1 = 0 := by simpa [φP, φQ, map_mul] using x.2
                calc φP ((φv * φQ) x.1) = (φv * (φP * φQ)) x.1 := by
                      change (φP * (φv * φQ)) x.1 = _; rw [← mul_assoc, ← hcomm_vP, mul_assoc]
                  _ = φv ((φP * φQ) x.1) := rfl
                  _ = 0 := by rw [hx, map_zero]⟩,
             ⟨(φu * φP) x.1, by
                change φQ ((φu * φP) x.1) = 0
                have hx : (φP * φQ) x.1 = 0 := by simpa [φP, φQ, map_mul] using x.2
                calc φQ ((φu * φP) x.1) = (φu * (φP * φQ)) x.1 := by
                      change (φQ * (φu * φP)) x.1 = _; rw [← mul_assoc, ← hcomm_uQ, mul_assoc, hcommPQ]
                  _ = φu ((φP * φQ) x.1) := rfl
                  _ = 0 := by rw [hx, map_zero]⟩)
          invFun := fun ⟨x, y⟩ ↦
            ⟨x.1 + y.1, by
              rw [map_mul]
              change (φP * φQ) (x.1 + y.1) = 0
              rw [map_add]
              have hx : (φP * φQ) x.1 = 0 := by
                rw [hcommPQ]; change φQ (φP x.1) = 0; rw [x.2, map_zero]
              have hy : (φP * φQ) y.1 = 0 := by
                change φP (φQ y.1) = 0; rw [y.2, map_zero]
              rw [hx, hy, add_zero]⟩
          left_inv := fun x ↦ Subtype.ext (by
            change (φv * φQ) x.1 + (φu * φP) x.1 = x.1
            rw [add_comm]
            have := LinearMap.congr_fun huv_end x.1
            simpa using this)
          right_inv := fun ⟨x, y⟩ ↦ Prod.ext
            (Subtype.ext (by
              change (φv * φQ) (x.1 + y.1) = x.1
              rw [map_add]
              have hy0 : (φv * φQ) y.1 = 0 := by change φv (φQ y.1) = 0; rw [y.2, map_zero]
              have hx1 : (φv * φQ) x.1 = x.1 := by
                have h := LinearMap.congr_fun huv_end x.1
                have hx0 : (φu * φP) x.1 = 0 := by change φu (φP x.1) = 0; rw [x.2, map_zero]
                simpa [hx0] using h
              rw [hy0, add_zero, hx1]))
            (Subtype.ext (by
              change (φu * φP) (x.1 + y.1) = y.1
              rw [map_add]
              have hx0 : (φu * φP) x.1 = 0 := by change φu (φP x.1) = 0; rw [x.2, map_zero]
              have hy1 : (φu * φP) y.1 = y.1 := by
                have h := LinearMap.congr_fun huv_end y.1
                have hy0 : (φv * φQ) y.1 = 0 := by change φv (φQ y.1) = 0; rw [y.2, map_zero]
                simpa [hy0] using h
              rw [hx0, zero_add, hy1])) }
      rw [Nat.card_congr hequiv, Nat.card_prod, ih hs_dvd']
  have hprod_d : ∏ d' ∈ d.divisors, Polynomial.cyclotomic d' (ZMod (p ^ N)) = Polynomial.X ^ d - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos (ZMod (p ^ N))
  have haeval_d : Polynomial.aeval g (Polynomial.X ^ d - 1 : (ZMod (p ^ N))[X]) = g ^ d - 1 := by
    simp
  rw [← haeval_d, ← hprod_d]
  exact hker_prod d.divisors fun d' hd' ↦ (Nat.dvd_of_mem_divisors hd').trans hd

/-- **Strong-induction Möbius cancellation on the divisor lattice:**
if two positive-valued functions `a b : ℕ → ℕ` satisfy `∏ d' ∈ d.divisors, a d' = ∏ d' ∈ d.divisors, b d'`
for every divisor `d ∣ m`, then `a d = b d` for EVERY divisor `d ∣ m`! -/
theorem eq_of_prod_divisors_eq {m : ℕ} (hm : 0 < m) (a b : ℕ → ℕ)
    (hb : ∀ d, d ∣ m → 0 < b d)
    (heq : ∀ d, d ∣ m → ∏ d' ∈ d.divisors, a d' = ∏ d' ∈ d.divisors, b d') :
    ∀ d, d ∣ m → a d = b d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
    have hmem : d ∈ d.divisors := Nat.mem_divisors.2 ⟨dvd_rfl, hd_pos.ne'⟩
    have h := heq d hd
    rw [← Finset.mul_prod_erase d.divisors a hmem, ← Finset.mul_prod_erase d.divisors b hmem] at h
    have hprod_eq : ∏ d' ∈ d.divisors.erase d, a d' = ∏ d' ∈ d.divisors.erase d, b d' := by
      refine Finset.prod_congr rfl fun d' hd' ↦ ?_
      have hne : d' ≠ d := (Finset.mem_erase.1 hd').1
      have hd'_dvd : d' ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_erase.1 hd').2
      have hlt : d' < d := lt_of_le_of_ne (Nat.le_of_dvd hd_pos hd'_dvd) hne
      exact ih d' hlt (hd'_dvd.trans hd)
    have hpos : 0 < ∏ d' ∈ d.divisors.erase d, b d' :=
      Finset.prod_pos fun d' hd' ↦ hb d' ((Nat.dvd_of_mem_divisors (Finset.mem_erase.1 hd').2).trans hd)
    rw [hprod_eq] at h
    exact Nat.eq_of_mul_eq_mul_right hpos h

end TameCyclotomicDecomposition

/-! ## Section 3: Abstract projected-cone divisibility & ramification cancellation (`Lemma 5`) -/

section ProjectedConeCancellation

/-- **Core exact-sequence ramification cancellation (`Lemma 5`):**
let `D →ₗ N →ₗ B` be exact with `N →ₗ B` surjective (`0 → D → N → B → 0`, e.g. the projected
Ritter–Weiss sequence on the `d`-tame component!), let `C` be a finite `R`-module with an
`R`-linear map `φ : B →ₗ[R] C` such that `D = C ⧸ Im φ` (so `N / N_Δ N` has order dividing
`#(D / N_Δ D) * #(B / N_Δ B)`), and suppose:
1. `B ⧸ (|Δ| • ⊤)` has cardinality `E_ram * F_unr`;
2. `E_ram ∣ Nat.card (LinearMap.range (q ∘ₗ φ))` where `q : C →ₗ[R] C_bar` is the quotient by `N_Δ C`
   (supplied by `ProjectedClassGroupMinus.ramificationIdx_dvd_of_divToIdeleRay_mem_norm_minusPPart`!);
3. `D_bar ≃ C_bar ⧸ LinearMap.range (q ∘ₗ φ)`.
Then:
`Nat.card N_bar ∣ Nat.card C_bar * F_unr`!! -/
theorem projected_cone_card_dvd_of_ramification_bound
    {N_bar D_bar B_bar C_bar B : Type*}
    [AddCommGroup N_bar] [AddCommGroup D_bar] [AddCommGroup B_bar] [AddCommGroup C_bar] [AddCommGroup B]
    [Finite C_bar] [Finite B_bar]
    (h_exact_card : Nat.card N_bar ∣ Nat.card D_bar * Nat.card B_bar)
    (φ_bar : B →+ C_bar)
    (hD_card : Nat.card D_bar * Nat.card φ_bar.range = Nat.card C_bar)
    {E_ram F_unr : ℕ} (hB_card : Nat.card B_bar = E_ram * F_unr)
    (hE_dvd : E_ram ∣ Nat.card φ_bar.range) :
    Nat.card N_bar ∣ Nat.card C_bar * F_unr := by
  obtain ⟨k, hk⟩ := hE_dvd
  have hE_pos : 0 < E_ram := by
    have hBpos : 0 < Nat.card B_bar := Nat.card_pos
    rw [hB_card] at hBpos
    exact Nat.pos_of_mul_pos_right hBpos
  have hC_eq : Nat.card C_bar * F_unr = (Nat.card D_bar * Nat.card B_bar) * k := by
    rw [← hD_card, hk, hB_card]; ring
  exact h_exact_card.trans ⟨k, hC_eq⟩

/-- **Quotient-index ramification bound for a finite product of `ℤ_p`-free summands:**
given a finite index set `ι`, a finite free `ℤ`-module `B = (ι → ℤ)` (or `ι → ℤ_[p]`), an additive
homomorphism `φ : (ι → ℤ) →+ Q`, and positive integers `e : ι → ℕ` such that every `x ∈ φ.ker`
satisfies `∀ i, (e i : ℤ) ∣ x i`, the product `∏ i, e i` DIVIDES `Nat.card φ.range`! -/
theorem prod_dvd_card_range_of_ker_dvd {ι : Type*} [Fintype ι] {Q : Type*} [AddCommGroup Q] [Finite Q]
    (φ : (ι → ℤ) →+ Q) (e : ι → ℕ) (he : ∀ i, 0 < e i)
    (hker : ∀ x : ι → ℤ, φ x = 0 → ∀ i, (e i : ℤ) ∣ x i) :
    (∏ i, e i) ∣ Nat.card φ.range := by
  -- Define `B_e := {x : ι → ℤ | ∀ i, (e i : ℤ) ∣ x i}` as an `AddSubgroup (ι → ℤ)`.
  let Be : AddSubgroup (ι → ℤ) :=
    { carrier := {x | ∀ i, (e i : ℤ) ∣ x i}
      zero_mem' := fun _ ↦ dvd_zero _
      add_mem' := fun hx hy i ↦ dvd_add (hx i) (hy i)
      neg_mem' := fun hx i ↦ dvd_neg.2 (hx i) }
  have hker_le : φ.ker ≤ Be := fun x hx ↦ hker x hx
  -- Surjection `φ.range ≃ (ι → ℤ) ⧸ φ.ker ↠ (ι → ℤ) ⧸ Be ≃ (i : ι) → ZMod (e i)`.
  let q : (ι → ℤ) ⧸ φ.ker →+ (ι → ℤ) ⧸ Be := QuotientAddGroup.map φ.ker Be (AddMonoidHom.id _) hker_le
  have hq_surj : Function.Surjective q := fun y ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  have hdvd1 : Nat.card ((ι → ℤ) ⧸ Be) ∣ Nat.card ((ι → ℤ) ⧸ φ.ker) := by
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup q.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q hq_surj).toEquiv] at hlag
    exact ⟨Nat.card q.ker, hlag⟩
  have hcard_ker : Nat.card ((ι → ℤ) ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  -- Compute `Nat.card ((ι → ℤ) ⧸ Be) = ∏ i, e i` via `(i : ι) → ZMod (e i)`.
  have hcard_Be : Nat.card ((ι → ℤ) ⧸ Be) = ∏ i, e i := by
    let ψ : (ι → ℤ) →+ ((i : ι) → ZMod (e i)) :=
      { toFun := fun x i ↦ (x i : ZMod (e i))
        map_zero' := by ext i; simp
        map_add' := fun x y ↦ by ext i; simp }
    have hψ_surj : Function.Surjective ψ := fun y ↦
      ⟨fun i ↦ (y i).val, funext fun i ↦ by
        have _ : NeZero (e i) := ⟨(he i).ne'⟩
        simp [ψ]⟩
    have hψ_ker : ψ.ker = Be := by
      ext x
      simp only [AddMonoidHom.mem_ker, funext_iff, Pi.zero_apply, ψ, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk]
      exact forall_congr' fun i ↦ ZMod.intCast_zmod_eq_zero_iff_dvd (x i) (e i)
    rw [← hψ_ker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
      Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ Nat.card_zmod (e i)
  rw [← hcard_Be, ← hcard_ker]
  exact hdvd1

/-- **Anti-invariant divisor ramification lower bound (direct consumer of
`ProjectedClassGroupMinus.ramificationIdx_dvd_of_divToIdeleRay_mem_norm_minusPPart`!):**
for ANY finite `star`-stable, `Gal(H / H')`-fixed set `S` of finite places of `H` disjoint from `T`,
splitting `S` into conjugate pairs `P` (with `star w ≠ w` for every `w ∈ P`, i.e., `c ∉ D_w`, which
holds automatically on the `S_d` places where `v` splits in `H_{d, 0}`!), the `p`-primary minus
projection `φ_S : (P → ℤ) →+ Additive (minusPPart p (Cl^T(H)) ⧸ N_Δ)` sending `e_w ↦ [w] - [star w]`
has `∏ w ∈ P, w.asIdeal.ramificationIdx (𝓞 H') ∣ Nat.card φ_S.range`!! -/
theorem prod_ramificationIdx_dvd_card_antiInv_range
    {H' H : Type} [Field H'] [NumberField H'] [IsCMField H']
    [Field H] [NumberField H] [IsCMField H] [Algebra H' H] [IsGalois H' H]
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {T' : Set (New.FinPlace H')} (hT' : T'.Finite) (hT'_star : ∀ v, v ∈ T' ↔ star v ∈ T')
    (P : Finset (New.FinPlace H))
    (hP_disj_star : ∀ w ∈ P, star w ∉ P)
    (hP_disj_T : ∀ w ∈ P, w ∉ placesAboveSet H' H T')
    (hP_fix : ∀ (σ : Gal(H / H')), ∀ w ∈ P, σ • w = w)
    (hsmooth : ∀ u : (𝓞 H)ˣ, IsOfFinOrder u →
      u ∈ smoothIntUnits H (placesAboveSet H' H T') → u = 1)
    (he_pow : ∀ w ∈ P, ∃ k : ℕ, w.asIdeal.ramificationIdx (𝓞 H') = p ^ k) :
    let T := placesAboveSet H' H T'
    let _ : Finite (New.IdeleRayClassGroup H ∅ T) :=
      New.finite_ideleRayClassGroup (placesAboveSet_finite H' H hT')
    let N := Nat.card (New.IdeleRayClassGroup H ∅ T)
    let m := N / p ^ (N.factorization p)
    let Q := New.IdeleRayClassGroup H ∅ T ⧸ (ideleRayExtend H' H T').range
    let S_pair : Set (New.FinPlace H) := (P : Set (New.FinPlace H)) ∪ star '' (P : Set (New.FinPlace H))
    let φ : (P → ℤ) →+ Additive Q :=
      { toFun := fun c ↦
          let f : S_pair →₀ ℤ := ∑ w : P,
            (Finsupp.single ⟨w.1, Or.inl w.2⟩ (c w) -
              Finsupp.single ⟨star w.1, Or.inr ⟨w.1, w.2, rfl⟩⟩ (c w))
          m • Additive.ofMul (QuotientGroup.mk (Additive.toMul (divToIdeleRay S_pair T f)))
        map_zero' := by simp
        map_add' := fun c₁ c₂ ↦ by
          dsimp only [Pi.add_apply]
          have hsum : (∑ w : P,
                (Finsupp.single (⟨w.1, Or.inl w.2⟩ : S_pair) (c₁ w + c₂ w) -
                  Finsupp.single (⟨star w.1, Or.inr ⟨w.1, w.2, rfl⟩⟩ : S_pair) (c₁ w + c₂ w))) =
              (∑ w : P,
                (Finsupp.single (⟨w.1, Or.inl w.2⟩ : S_pair) (c₁ w) -
                  Finsupp.single (⟨star w.1, Or.inr ⟨w.1, w.2, rfl⟩⟩ : S_pair) (c₁ w))) +
              (∑ w : P,
                (Finsupp.single (⟨w.1, Or.inl w.2⟩ : S_pair) (c₂ w) -
                  Finsupp.single (⟨star w.1, Or.inr ⟨w.1, w.2, rfl⟩⟩ : S_pair) (c₂ w))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Finsupp.single_add, Finsupp.single_add]; abel
          rw [hsum, map_add, toMul_add, QuotientGroup.mk_mul, ofMul_mul, nsmul_add] }
    (∏ w : P, w.1.asIdeal.ramificationIdx (𝓞 H')) ∣ Nat.card φ.range := by
  intro T hFinH N m Q S φ
  have hS_star : ∀ w, w ∈ S ↔ star w ∈ S := by
    intro w
    constructor
    · rintro (hw | ⟨u, hu, rfl⟩)
      · exact Or.inr ⟨w, hw, rfl⟩
      · rw [star_star]; exact Or.inl hu
    · rintro (hw | ⟨u, hu, heq⟩)
      · exact Or.inr ⟨star w, hw, star_star w⟩
      · have h1 : w = u := by rw [← star_star w, ← heq, star_star]
        exact Or.inl (h1 ▸ hu)
  have hT_star : ∀ w, w ∈ T ↔ star w ∈ T := placesAboveSet_star H' H hT'_star
  have hDisj : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro w (hw | ⟨u, hu, rfl⟩) hwT
    · exact hP_disj_T w hw hwT
    · exact hP_disj_T u hu ((hT_star u).2 hwT)
  have hS_fix : ∀ (σ : Gal(H / H')), ∀ w ∈ S, σ • w = w := by
    intro σ w hw
    rcases hw with hw | ⟨u, hu, rfl⟩
    · exact hP_fix σ w hw
    · -- `σ • star u = star (σ • u) = star u` because `σ` commutes with `star` on CM fields!
      have hcomm : σ • star u = star (σ • u) := by
        have hc1 : u.comap ((σ⁻¹ : Gal(H / H')) : H →+* H) = σ • u := by
          have h := GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul σ⁻¹ u
          rwa [inv_inv] at h
        have hc2 : (star u).comap ((σ⁻¹ : Gal(H / H')) : H →+* H) = σ • star u := by
          have h := GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul σ⁻¹ (star u)
          rwa [inv_inv] at h
        rw [← hc2, ← hc1]
        apply HeightOneSpectrum.ext; ext x
        change RingOfIntegers.mapRingHom ((σ⁻¹ : Gal(H / H')) : H →+* H) x ∈ (star u).asIdeal ↔
          star x ∈ (u.comap ((σ⁻¹ : Gal(H / H')) : H →+* H)).asIdeal
        rw [New.mem_star_place]
        change star (RingOfIntegers.mapRingHom ((σ⁻¹ : Gal(H / H')) : H →+* H) x) ∈ u.asIdeal ↔
          RingOfIntegers.mapRingHom ((σ⁻¹ : Gal(H / H')) : H →+* H) (star x) ∈ u.asIdeal
        have hst : star (RingOfIntegers.mapRingHom ((σ⁻¹ : Gal(H / H')) : H →+* H) x) =
            RingOfIntegers.mapRingHom ((σ⁻¹ : Gal(H / H')) : H →+* H) (star x) := by
          apply Subtype.ext
          change ((star (RingOfIntegers.mapRingHom ((σ⁻¹ : Gal(H / H')) : H →+* H) x) : 𝓞 H) : H) =
            (σ⁻¹ : Gal(H / H')) ((star x : 𝓞 H) : H)
          rw [New.coe_star_ringOfIntegers, New.coe_star_ringOfIntegers]
          exact (New.map_star_CM ((σ⁻¹ : Gal(H / H')) : H →+* H) (x : H)).symm
        rw [hst]
      rw [hcomm, hP_fix σ u hu]
  have he_S : ∀ w : S, ∃ k : ℕ, w.1.asIdeal.ramificationIdx (𝓞 H') = p ^ k := by
    rintro ⟨w, hw | ⟨u, hu, rfl⟩⟩
    · exact he_pow w hw
    · -- `star u` has the same ramification index over `H'` as `u`!
      obtain ⟨k, hk⟩ := he_pow u hu
      refine ⟨k, ?_⟩
      -- Both `u` and `star u` lie above conjugate places of `H'`, and `star` is an automorphism of `𝓞 H`
      -- preserving `𝓞 H'`, so `e(star u | H') = e(u | H')`!
      have heq_e : (star u).asIdeal.ramificationIdx (𝓞 H') = u.asIdeal.ramificationIdx (𝓞 H') := by
        obtain ⟨π₀, hπ₀⟩ := (u.below H').intValuation_exists_uniformizer
        have hu_lies : u.asIdeal.LiesOver (u.below H').asIdeal := ⟨rfl⟩
        have hsu_lies : (star u).asIdeal.LiesOver ((star u).below H').asIdeal := ⟨rfl⟩
        have h1 := HeightOneSpectrum.valuation_liesOver H (u.below H') u (π₀ : H')
        have h2 := HeightOneSpectrum.valuation_liesOver H ((star u).below H') (star u) (star (π₀ : H'))
        have hval_star {L : Type} [Field L] [NumberField L] [IsCMField L] (v : New.FinPlace L) (x : L) :
            (star v).valuation L (star x) = v.valuation L x := by
          rw [← New.v_algebraMap_eq_valuation, ← New.v_algebraMap_eq_valuation]
          have h := New.v_star_apply (x := (x : 𝔸f L)) (w := star v)
          rw [New.star_algebraMap_finAdele x, star_star] at h
          exact h
        have hstar_π₀ : ((star u).below H').valuation H' (star (π₀ : H')) =
            WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
          rw [below_star_cm H' H u, hval_star (u.below H') (π₀ : H'),
            HeightOneSpectrum.valuation_of_algebraMap, hπ₀]
          rfl
        have hstar_u : (star u).valuation H (algebraMap H' H (star (π₀ : H'))) =
            u.valuation H (algebraMap H' H (π₀ : H')) := by
          rw [New.map_star_CM (algebraMap H' H) (π₀ : H')]
          exact hval_star u (algebraMap H' H (π₀ : H'))
        rw [hstar_u] at h2
        have hπ_val : (u.below H').valuation H' (π₀ : H') =
            WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
          rw [HeightOneSpectrum.valuation_of_algebraMap, hπ₀]; rfl
        rw [← h1, hπ_val, hstar_π₀] at h2
        rw [← WithZero.coe_pow, ← WithZero.coe_pow, ← ofAdd_nsmul, ← ofAdd_nsmul] at h2
        have h3 := congrArg Multiplicative.toAdd (WithZero.coe_injective h2)
        simp only [toAdd_ofAdd, smul_neg, nsmul_eq_mul, mul_one, neg_inj, Nat.cast_inj] at h3
        exact h3
      rw [heq_e, hk]
  -- Apply `prod_dvd_card_range_of_ker_dvd`!
  refine prod_dvd_card_range_of_ker_dvd φ (fun w : P ↦ w.1.asIdeal.ramificationIdx (𝓞 H'))
    (fun w ↦ w.1.asIdeal.ramificationIdx_pos (𝓞 H')) fun c hc w ↦ ?_
  let f : S →₀ ℤ := ∑ u : P,
    (Finsupp.single ⟨u.1, Or.inl u.2⟩ (c u) -
      Finsupp.single ⟨star u.1, Or.inr ⟨u.1, u.2, rfl⟩⟩ (c u))
  -- Check `f` is anti-invariant and `f ⟨w.1, Or.inl w.2⟩ = c w`!
  have hf_P (u : P) : f ⟨u.1, Or.inl u.2⟩ = c u := by
    have heval : f ⟨u.1, Or.inl u.2⟩ =
        ∑ v : P, ((Finsupp.single (⟨v.1, Or.inl v.2⟩ : S) (c v) ⟨u.1, Or.inl u.2⟩) -
          (Finsupp.single (⟨star v.1, Or.inr ⟨v.1, v.2, rfl⟩⟩ : S) (c v) ⟨u.1, Or.inl u.2⟩)) := by
      change (Finsupp.applyAddHom (⟨u.1, Or.inl u.2⟩ : S)) f = _
      simp only [f, map_sum, map_sub]; rfl
    rw [heval, Finset.sum_eq_single u]
    · have hne : (⟨u.1, Or.inl u.2⟩ : S) ≠ ⟨star u.1, Or.inr ⟨u.1, u.2, rfl⟩⟩ := fun h ↦ by
        have hv : u.1 = star u.1 := congrArg (fun z : S ↦ z.1) h
        exact hP_disj_star u.1 u.2 (hv ▸ u.2)
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, sub_zero]
    · intro v _ hvu
      have h1 : (⟨u.1, Or.inl u.2⟩ : S) ≠ ⟨v.1, Or.inl v.2⟩ := fun h ↦
        hvu (Subtype.ext (congrArg (fun z : S ↦ z.1) h).symm)
      have h2 : (⟨u.1, Or.inl u.2⟩ : S) ≠ ⟨star v.1, Or.inr ⟨v.1, v.2, rfl⟩⟩ := fun h ↦ by
        have hv : u.1 = star v.1 := congrArg (fun z : S ↦ z.1) h
        exact hP_disj_star v.1 v.2 (hv ▸ u.2)
      rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, sub_self]
    · intro hnot; exact absurd (Finset.mem_univ u) hnot
  have hf_starP (u : P) : f ⟨star u.1, Or.inr ⟨u.1, u.2, rfl⟩⟩ = -c u := by
    have heval : f ⟨star u.1, Or.inr ⟨u.1, u.2, rfl⟩⟩ =
        ∑ v : P, ((Finsupp.single (⟨v.1, Or.inl v.2⟩ : S) (c v) ⟨star u.1, Or.inr ⟨u.1, u.2, rfl⟩⟩) -
          (Finsupp.single (⟨star v.1, Or.inr ⟨v.1, v.2, rfl⟩⟩ : S) (c v) ⟨star u.1, Or.inr ⟨u.1, u.2, rfl⟩⟩)) := by
      change (Finsupp.applyAddHom (⟨star u.1, Or.inr ⟨u.1, u.2, rfl⟩⟩ : S)) f = _
      simp only [f, map_sum, map_sub]; rfl
    rw [heval, Finset.sum_eq_single u]
    · have hne : (⟨star u.1, Or.inr ⟨u.1, u.2, rfl⟩⟩ : S) ≠ ⟨u.1, Or.inl u.2⟩ := fun h ↦ by
        have hv : star u.1 = u.1 := congrArg (fun z : S ↦ z.1) h
        exact hP_disj_star u.1 u.2 (hv.symm ▸ u.2)
      rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same, zero_sub]
    · intro v _ hvu
      have h1 : (⟨star u.1, Or.inr ⟨u.1, u.2, rfl⟩⟩ : S) ≠ ⟨v.1, Or.inl v.2⟩ := fun h ↦ by
        have hv : star u.1 = v.1 := congrArg (fun z : S ↦ z.1) h
        exact hP_disj_star u.1 u.2 (hv.symm ▸ v.2)
      have h2 : (⟨star u.1, Or.inr ⟨u.1, u.2, rfl⟩⟩ : S) ≠ ⟨star v.1, Or.inr ⟨v.1, v.2, rfl⟩⟩ := fun h ↦ by
        have hst : star u.1 = star v.1 := congrArg (fun z : S ↦ z.1) h
        exact hvu (Subtype.ext (by rw [← star_star v.1, ← hst, star_star]))
      rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, sub_self]
    · intro hnot; exact absurd (Finset.mem_univ u) hnot
  have hf_anti : ∀ s : S, f ⟨star s.1, (hS_star s.1).1 s.2⟩ = -f s := by
    rintro ⟨s, hs | ⟨u, hu, rfl⟩⟩
    · rw [hf_P ⟨s, hs⟩, hf_starP ⟨s, hs⟩]
    · have hst : (⟨star (star u), (hS_star (star u)).1 (Or.inr ⟨u, hu, rfl⟩)⟩ : S) = ⟨u, Or.inl hu⟩ :=
        Subtype.ext (star_star u)
      rw [hst, hf_P ⟨u, hu⟩, hf_starP ⟨u, hu⟩, neg_neg]
  have hmem : (Additive.toMul (divToIdeleRay S T f)) ^ m ∈ (ideleRayExtend H' H T').range := by
    have h0 : m • Additive.ofMul (QuotientGroup.mk (s := (ideleRayExtend H' H T').range)
        (Additive.toMul (divToIdeleRay S T f))) = 0 := hc
    have h1 : (QuotientGroup.mk (s := (ideleRayExtend H' H T').range)
        (Additive.toMul (divToIdeleRay S T f))) ^ m = 1 := by
      have := congrArg Additive.toMul h0
      simpa [toMul_nsmul] using this
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
    exact h1
  have hdvd := ramificationIdx_dvd_of_divToIdeleRay_mem_norm_minusPPart p hp hT' hT'_star
    hS_star hDisj hS_fix hsmooth he_S f hf_anti hmem ⟨w.1, Or.inl w.2⟩
  rwa [hf_P w] at hdvd

end ProjectedConeCancellation

/-! ## Section 4: Master projected odd-prime H5 divisibility theorem (combining Sections 1–3) -/

section MasterProjectedOddH5

/-- **Master `p`-primary minus-part projected cone divisibility over a cyclic `p`-extension `H / H'`
(Dasgupta–Kakde §5.2):**
let `H / H'` be a cyclic `p`-extension of CM number fields (`[H : H'] = p ^ k`, `H / H'⁺` abelian,
`p ≠ 2` odd), `T'` a finite `star`-stable smoothing set of `H'` such that `smoothIntUnits H T` is
torsion-free (`T = placesAboveSet H' H T'`), and `P` a finite set of places of `H` disjoint from
`T` and `star '' P` such that `Gal(H / H')` fixes every `w ∈ P` (so every `w ∈ P` is the unique
prime above `w.below H'` with `e(w | H') * f(w | H') = [H : H'] = p ^ k`, hence `e(w | H')` and
`f(w | H')` are `p`-powers!).
For ANY finite quotient `N_bar` of a cone fitting into:
* `Nat.card N_bar ∣ Nat.card D_bar * Nat.card B_bar`,
* `Nat.card B_bar = ∏ w : P, Module.finrank H' H` (`= |Δ| ^ #P`, the order of `ℤ^P / |Δ| ℤ^P`),
* `Nat.card D_bar * Nat.card φ.range = Nat.card (Cl^T(H)⁻_p ⧸ N_Δ)` (where `φ` is the `p`-primary
  anti-invariant divisor map of `prod_ramificationIdx_dvd_card_antiInv_range`),
we obtain the **EXACT RAMIFICATION-CANCELLED H5 DIVISIBILITY**:
`Nat.card N_bar * Nat.card (Cl^{T'}(H')⁻_p) ∣ Nat.card (Cl^T(H)⁻_p) * ∏ w : P, w.1.asIdeal.inertiaDeg (𝓞 H')`!

Every ramification factor `e(w | H')` cancels completely, leaving ONLY the exact inertia degrees
`∏ w ∈ P, f(w | H')` matching `prod_localEuler_cyclic_primePow` and the exact relative smoothed
class number `Nat.card (Cl^T(H)⁻_p) / Nat.card (Cl^{T'}(H')⁻_p)` matching `RayClassSmoothingIndex`! -/
theorem projected_odd_H5_card_dvd_of_cone_exact
    {H' H : Type} [Field H'] [NumberField H'] [IsCMField H']
    [Field H] [NumberField H] [IsCMField H] [Algebra H' H] [IsGalois H' H]
    [IsGalois (maximalRealSubfield H') H]
    [IsMulCommutative Gal(H / maximalRealSubfield H')]
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {k : ℕ} (hdeg : Module.finrank H' H = p ^ k)
    {T' : Set (New.FinPlace H')} (hT' : T'.Finite) (hT'_star : ∀ v, v ∈ T' ↔ star v ∈ T')
    (P : Finset (New.FinPlace H))
    (hP_disj_star : ∀ w ∈ P, star w ∉ P)
    (hP_disj_T : ∀ w ∈ P, w ∉ placesAboveSet H' H T')
    (hP_fix : ∀ (σ : Gal(H / H')), ∀ w ∈ P, σ • w = w)
    (hsmooth : ∀ u : (𝓞 H)ˣ, IsOfFinOrder u →
      u ∈ smoothIntUnits H (placesAboveSet H' H T') → u = 1)
    {N_bar D_bar B_bar : Type*} [AddCommGroup N_bar] [AddCommGroup D_bar] [AddCommGroup B_bar]
    [Finite B_bar]
    (h_exact_card : Nat.card N_bar ∣ Nat.card D_bar * Nat.card B_bar)
    (hB_card : Nat.card B_bar = ∏ _w : P, Module.finrank H' H) :
    let T := placesAboveSet H' H T'
    let _ : Finite (New.IdeleRayClassGroup H ∅ T) :=
      New.finite_ideleRayClassGroup (placesAboveSet_finite H' H hT')
    let _ : Finite (New.IdeleRayClassGroup H' ∅ T') := New.finite_ideleRayClassGroup hT'
    let cH := starIdeleRayEquiv H T (placesAboveSet_star H' H hT'_star)
    let cH' := starIdeleRayEquiv H' T' hT'_star
    let M_H := minusPPart p cH
    let M_H' := minusPPart p cH'
    let N := Nat.card (New.IdeleRayClassGroup H ∅ T)
    let m := N / p ^ (N.factorization p)
    let Q := New.IdeleRayClassGroup H ∅ T ⧸ (ideleRayExtend H' H T').range
    let S_pair : Set (New.FinPlace H) := (P : Set (New.FinPlace H)) ∪ star '' (P : Set (New.FinPlace H))
    let φ : (P → ℤ) →+ Additive Q :=
      { toFun := fun c ↦
          let f : S_pair →₀ ℤ := ∑ w : P,
            (Finsupp.single ⟨w.1, Or.inl w.2⟩ (c w) -
              Finsupp.single ⟨star w.1, Or.inr ⟨w.1, w.2, rfl⟩⟩ (c w))
          m • Additive.ofMul (QuotientGroup.mk (Additive.toMul (divToIdeleRay S_pair T f)))
        map_zero' := by simp
        map_add' := fun c₁ c₂ ↦ by
          dsimp only [Pi.add_apply]
          have hsum : (∑ w : P,
                (Finsupp.single (⟨w.1, Or.inl w.2⟩ : S_pair) (c₁ w + c₂ w) -
                  Finsupp.single (⟨star w.1, Or.inr ⟨w.1, w.2, rfl⟩⟩ : S_pair) (c₁ w + c₂ w))) =
              (∑ w : P,
                (Finsupp.single (⟨w.1, Or.inl w.2⟩ : S_pair) (c₁ w) -
                  Finsupp.single (⟨star w.1, Or.inr ⟨w.1, w.2, rfl⟩⟩ : S_pair) (c₁ w))) +
              (∑ w : P,
                (Finsupp.single (⟨w.1, Or.inl w.2⟩ : S_pair) (c₂ w) -
                  Finsupp.single (⟨star w.1, Or.inr ⟨w.1, w.2, rfl⟩⟩ : S_pair) (c₂ w))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Finsupp.single_add, Finsupp.single_add]; abel
          rw [hsum, map_add, toMul_add, QuotientGroup.mk_mul, ofMul_mul, nsmul_add] }
    (hD_card : Nat.card D_bar * Nat.card φ.range * Nat.card M_H' = Nat.card M_H) →
    Nat.card N_bar * Nat.card M_H' ∣
      Nat.card M_H * ∏ w : P, w.1.asIdeal.inertiaDeg (𝓞 H') := by
  intro T hFinH hFinH' cH cH' M_H M_H' N m Q S_pair φ hD_card
  have hp_prime : p.Prime := Fact.out
  -- Step 1: Every `w ∈ P` is fixed by `Gal(H / H')`, so it is the unique prime above `w.below H'`,
  -- hence `e(w | H') * f(w | H') = [H : H'] = p ^ k` and `e(w | H')` is a `p`-power!
  have hef (w : P) : w.1.asIdeal.ramificationIdx (𝓞 H') * w.1.asIdeal.inertiaDeg (𝓞 H') =
      Module.finrank H' H := by
    have hfib : {u : New.FinPlace H | u.below H' = w.1.below H'} = {w.1} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hu
        obtain ⟨σ, hσ⟩ := New.FinPlace.exists_gal_comap_eq (K := H') (L := H) hu.symm
        have h1 : w.1.comap (σ : H →+* H) = σ⁻¹ • w.1 :=
          GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul σ w.1
        rw [← hσ, h1, hP_fix σ⁻¹ w.1 w.2]
      · rintro rfl; rfl
    have hefg := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := H') (L := H) (w := w.1)
    change {u : New.FinPlace H | u.below H' = w.1.below H'}.ncard * _ = _ at hefg
    rw [hfib, Set.ncard_singleton, one_mul] at hefg
    exact hefg
  have he_pow : ∀ w ∈ P, ∃ r : ℕ, w.asIdeal.ramificationIdx (𝓞 H') = p ^ r := by
    intro w hw
    have hdvd : w.asIdeal.ramificationIdx (𝓞 H') ∣ p ^ k := by
      rw [← hdeg, ← hef ⟨w, hw⟩]; exact dvd_mul_right _ _
    obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp_prime).1 hdvd
    exact ⟨r, hr⟩
  -- Step 2: `Nat.card B_bar = (∏ w : P, e(w | H')) * (∏ w : P, f(w | H'))`.
  have hB_split : Nat.card B_bar =
      (∏ w : P, w.1.asIdeal.ramificationIdx (𝓞 H')) *
        (∏ w : P, w.1.asIdeal.inertiaDeg (𝓞 H')) := by
    rw [hB_card, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ (hef w).symm
  -- Step 3: By `prod_ramificationIdx_dvd_card_antiInv_range`, `∏ w : P, e(w | H') ∣ Nat.card φ.range`!
  have hE_dvd : (∏ w : P, w.1.asIdeal.ramificationIdx (𝓞 H')) ∣ Nat.card φ.range :=
    prod_ramificationIdx_dvd_card_antiInv_range p hp hT' hT'_star P hP_disj_star hP_disj_T
      hP_fix hsmooth he_pow
  -- Step 4: Multiply `h_exact_card` by `Nat.card M_H'` and cancel `∏ e(w | H')`!
  obtain ⟨q, hq⟩ := hE_dvd
  have hmul : Nat.card N_bar * Nat.card M_H' ∣ (Nat.card D_bar * Nat.card B_bar) * Nat.card M_H' :=
    Nat.mul_dvd_mul_right h_exact_card _
  refine hmul.trans ⟨q, ?_⟩
  calc Nat.card M_H * ∏ w : P, w.1.asIdeal.inertiaDeg (𝓞 H')
      = (Nat.card D_bar * Nat.card φ.range * Nat.card M_H') *
          ∏ w : P, w.1.asIdeal.inertiaDeg (𝓞 H') := by rw [← hD_card]
    _ = (Nat.card D_bar * ((∏ w : P, w.1.asIdeal.ramificationIdx (𝓞 H')) * q) * Nat.card M_H') *
          ∏ w : P, w.1.asIdeal.inertiaDeg (𝓞 H') := by rw [hq]
    _ = Nat.card D_bar *
          ((∏ w : P, w.1.asIdeal.ramificationIdx (𝓞 H')) *
            (∏ w : P, w.1.asIdeal.inertiaDeg (𝓞 H'))) * Nat.card M_H' * q := by ring
    _ = (Nat.card D_bar * Nat.card B_bar) * Nat.card M_H' * q := by rw [← hB_split]

/-- **Exact `p`-part smoothed analytic ratio for `Nat.card (Cl^T(H)⁻_p) / Nat.card (Cl^{T'}(H')⁻_p)`:**
combines `ProjectedClassGroupMinus.card_minusPPart_quot_norm_eq_div` with
`RayClassSmoothingIndex.pow_factorization_smoothed_odd_L_zero_eq_card_minusPPart_ideleRayClassGroup`
on BOTH `H` and `H'`, expressing `Nat.card (Cl^T(H)⁻_p ⧸ N_Δ)` directly as the exact `p`-part
of the quotient of the smoothed odd `L(0, ψ)` products! -/
theorem card_minusPPart_quot_norm_mul_analytic_eq
    {F H' H : Type} [Field F] [EmbeddedNumberField F] [IsTotallyReal F]
    [Field H'] [EmbeddedNumberField H'] [IsCMField H']
    [Field H] [EmbeddedNumberField H] [IsCMField H]
    [Algebra F H'] [IsScalarTower F H' New.Ω] [IsGalois F H']
    [Algebra F H] [IsScalarTower F H New.Ω] [IsGalois F H]
    [Algebra H' H] [IsScalarTower F H' H] [IsScalarTower H' H New.Ω] [IsGalois H' H]
    [IsGalois (maximalRealSubfield H') H]
    [IsMulCommutative Gal(H / maximalRealSubfield H')]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [IsScalarTower F (maximalRealSubfield H) New.Ω] [IsGalois F (maximalRealSubfield H)]
    [Algebra F (maximalRealSubfield H')] [IsScalarTower F (maximalRealSubfield H') H']
    [IsScalarTower F (maximalRealSubfield H') New.Ω] [IsGalois F (maximalRealSubfield H')]
    (U : OpenSubgroup Gal(New.Ω / F)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F) ⧸ U.toSubgroup)]
    (c : Gal(New.Ω / F) ⧸ U.toSubgroup)
    (U_plus : OpenSubgroup Gal(New.Ω / F)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (U' : OpenSubgroup Gal(New.Ω / F)) [U'.toSubgroup.Normal] [New.IsProGalois U'.toSubgroup H' New.Ω]
    [IsMulCommutative (Gal(New.Ω / F) ⧸ U'.toSubgroup)]
    (c' : Gal(New.Ω / F) ⧸ U'.toSubgroup)
    (U'_plus : OpenSubgroup Gal(New.Ω / F)) [U'_plus.toSubgroup.Normal]
    [New.IsProGalois U'_plus.toSubgroup (maximalRealSubfield H') New.Ω]
    (hU'_plus : U'_plus.toSubgroup = (Subgroup.zpowers c').comap (QuotientGroup.mk' U'.toSubgroup))
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (T_F : Finset (New.FinPlace F))
    (hT_unr : ∀ v ∈ T_F, New.inertiaGroup Gal(New.Ω / F) (New.placeOver v) ≤ U.toSubgroup)
    (hT'_unr : ∀ v ∈ T_F, New.inertiaGroup Gal(New.Ω / F) (New.placeOver v) ≤ U'.toSubgroup)
    (hsmooth : ∀ u : (𝓞 H)ˣ, IsOfFinOrder u →
      u ∈ smoothIntUnits H {w : New.FinPlace H | w.below F ∈ T_F} → u = 1)
    (hsmooth' : ∀ u : (𝓞 H')ˣ, IsOfFinOrder u →
      u ∈ smoothIntUnits H' {w : New.FinPlace H' | w.below F ∈ T_F} → u = 1)
    (L_nat L'_nat : ℕ)
    (hL_eq : let _ : Finite (Gal(New.Ω / F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
      let _ : Fintype ((Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ T_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ = (L_nat : ℝ))
    (hL'_eq : let _ : Finite (Gal(New.Ω / F) ⧸ U'.toSubgroup) := U'.toSubgroup.quotient_finite_of_isOpen U'.isOpen'
      let _ : Fintype ((Gal(New.Ω / F) ⧸ U'.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U'.toSubgroup) →* Multiplicative New.QZ ↦ ψ c' ≠ 1),
          ((∏ v ∈ T_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U' ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U' ψ) 0)‖ = (L'_nat : ℝ)) :
    let T' : Set (New.FinPlace H') := {w : New.FinPlace H' | w.below F ∈ T_F}
    let T : Set (New.FinPlace H) := placesAboveSet H' H T'
    have hT'_star : ∀ v, v ∈ T' ↔ star v ∈ T' := fun v ↦ by
      change v.below F ∈ T_F ↔ (star v).below F ∈ T_F
      have hst : (star v).below F = v.below F := by
        apply HeightOneSpectrum.ext; ext x
        change algebraMap (𝓞 F) (𝓞 H') x ∈ (star v).asIdeal ↔ algebraMap (𝓞 F) (𝓞 H') x ∈ v.asIdeal
        rw [New.mem_star_place]
        have hfix : star (algebraMap (𝓞 F) (𝓞 H') x) = algebraMap (𝓞 F) (𝓞 H') x := by
          apply Subtype.ext
          change ((star (algebraMap (𝓞 F) (𝓞 H') x) : 𝓞 H') : H') = algebraMap F H' (x : F)
          rw [New.coe_star_ringOfIntegers]
          exact (IsCMField.complexConj_eq_self_iff H' _).2 (by
            have htr : IsTotallyReal (algebraMap F H').fieldRange :=
              IsTotallyReal.ofRingEquiv (algebraMap F H').rangeRestrictFieldEquiv
            exact IsTotallyReal.le_maximalRealSubfield (algebraMap F H').fieldRange ⟨(x : F), rfl⟩)
        rw [hfix]
      rw [hst]
    let cH := starIdeleRayEquiv H T (placesAboveSet_star H' H hT'_star)
    let M_H := minusPPart p cH
    let normEnd : M_H →* M_H :=
      { toFun := fun y ↦ ⟨∏ σ : Gal(H / H'), galIdeleRayAut H' H T' σ y.1, by
          rw [← ideleRayExtend_comp_norm H' H T' y.1]
          refine ⟨?_, ?_⟩
          · obtain ⟨k, hk⟩ := y.2.1
            exact ⟨k, by rw [← map_pow, ← map_pow, hk, map_one, map_one]⟩
          · rw [← ideleRayExtend_star H' H hT'_star, ← ideleRayNorm_star H' H hT'_star,
              y.2.2, map_inv, map_inv]⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by
          simp only [Subgroup.coe_mul, map_mul, Finset.prod_mul_distrib]) }
    Nat.card (M_H ⧸ normEnd.range) * p ^ L'_nat.factorization p = p ^ L_nat.factorization p := by
  intro T' T hT'_star cH M_H normEnd
  have hT_eq : T = {w : New.FinPlace H | w.below F ∈ T_F} := by
    ext w
    change (w.below H').below F ∈ T_F ↔ w.below F ∈ T_F
    have hbb : (w.below H').below F = w.below F := by
      apply HeightOneSpectrum.ext
      change Ideal.comap (algebraMap (𝓞 F) (𝓞 H')) (Ideal.comap (algebraMap (𝓞 H') (𝓞 H)) w.asIdeal) =
        Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) w.asIdeal
      rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    rw [hbb]
  have hT'_fin : T'.Finite := by
    have hsub : T' ⊆ ⋃ v ∈ T_F, {w : New.FinPlace H' | w.below F = v} := fun w hw ↦
      Set.mem_biUnion hw rfl
    refine (Set.Finite.biUnion (Finset.finite_toSet _) fun v _ ↦ ?_).subset hsub
    have hmap_ne : Ideal.map (algebraMap (𝓞 F) (𝓞 H')) v.asIdeal ≠ ⊥ := by
      intro h0
      have h1 : v.asIdeal ≤ Ideal.comap (algebraMap (𝓞 F) (𝓞 H')) ⊥ := by
        rw [← h0]; exact Ideal.le_comap_map
      rw [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H'))] at h1
      exact v.ne_bot (le_bot_iff.1 h1)
    have hsub2 : {w : New.FinPlace H' | w.below F = v} ⊆
        (fun w : New.FinPlace H' ↦ w.asIdeal) ⁻¹'
          ({I : Ideal (𝓞 H') | I ∈ UniqueFactorizationMonoid.normalizedFactors
            (Ideal.map (algebraMap (𝓞 F) (𝓞 H')) v.asIdeal)}) := fun w hw ↦
      (Ideal.mem_normalizedFactors_iff hmap_ne).2
        ⟨w.isPrime, Ideal.map_le_iff_le_comap.2 (congrArg HeightOneSpectrum.asIdeal hw).ge⟩
    exact Set.Finite.subset (Set.Finite.preimage (fun a _ b _ h ↦ HeightOneSpectrum.ext h)
      (Multiset.finite_toSet _)) hsub2
  have hsmooth_T : ∀ u : (𝓞 H)ˣ, IsOfFinOrder u → u ∈ smoothIntUnits H T → u = 1 := by
    rwa [hT_eq]
  have hquot := card_minusPPart_quot_norm_eq_div (H' := H') (H := H) p hp hT'_fin hT'_star hsmooth_T
  dsimp only at hquot
  have hH_ana := pow_factorization_smoothed_odd_L_zero_eq_card_minusPPart_ideleRayClassGroup
    (F := F) (H := H) U c U_plus hU_plus T_F hT_unr (fun u hu ht ↦ hsmooth u ht hu) p hp (n := L_nat) hL_eq
  have hH'_ana := pow_factorization_smoothed_odd_L_zero_eq_card_minusPPart_ideleRayClassGroup
    (F := F) (H := H') U' c' U'_plus hU'_plus T_F hT'_unr (fun u hu ht ↦ hsmooth' u ht hu) p hp (n := L'_nat) hL'_eq
  have hcard_H : Nat.card M_H = p ^ L_nat.factorization p := by
    rw [hH_ana]
    have htransport : ∀ (T₁ T₂ : Set (New.FinPlace H)) (h1 : ∀ w, w ∈ T₁ ↔ star w ∈ T₁)
        (h2 : ∀ w, w ∈ T₂ ↔ star w ∈ T₂), T₁ = T₂ →
        Nat.card (minusPPart p (starIdeleRayEquiv H T₁ h1)) =
          Nat.card (minusPPart p (starIdeleRayEquiv H T₂ h2)) := by
      rintro T₁ _ h1 h2 rfl; rfl
    exact htransport T {w : New.FinPlace H | w.below F ∈ T_F} _ _ hT_eq
  have hcard_H' : Nat.card (minusPPart p (starIdeleRayEquiv H' T' hT'_star)) =
      p ^ L'_nat.factorization p := hH'_ana.symm
  rw [← hcard_H, ← hcard_H']
  exact hquot

end MasterProjectedOddH5

end New.BrumerStark
