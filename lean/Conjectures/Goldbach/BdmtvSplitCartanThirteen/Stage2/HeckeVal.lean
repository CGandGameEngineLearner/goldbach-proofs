import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelPair

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 2: Complete Classification of Discrete Valuations on `QfFuncField F`

Proves `exists_unique_place_of_val`: every nontrivial additive `ℤ`-valuation on `(QfFuncField F)ˣ`
trivial on `Fˣ` equals `e • ordAt v` for a unique `v : Place F` and unique `e : ℕ` with `0 < e`.
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Polynomial Classical

/-! ## Section 2: Complete Classification of Discrete Valuations on `QfFuncField F` -/

/-- A nontrivial additive `ℤ`-valuation on `Kˣ` trivial on `Fˣ`. -/
structure DiscVal (F K : Type*) [Field F] [Field K] [Algebra F K] where
  val : Kˣ → ℤ
  val_mul : ∀ f g : Kˣ, val (f * g) = val f + val g
  trivial_base : ∀ (c : F) (hc : algebraMap F K c ≠ 0),
    val (Units.mk0 (algebraMap F K c) hc) = 0
  ultrametric : ∀ {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0),
    min (val (Units.mk0 x hx)) (val (Units.mk0 y hy)) ≤ val (Units.mk0 (x + y) hxy)
  nontrivial : ∃ f : Kˣ, val f ≠ 0

abbrev QfValuation (F : Type*) [Field F] := DiscVal F (QfFuncField F)

namespace DiscVal

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem val_one (V : DiscVal F K) : V.val 1 = 0 := by
  have h := V.val_mul 1 1; rw [mul_one] at h; omega

theorem val_inv (V : DiscVal F K) (f : Kˣ) :
    V.val f⁻¹ = -V.val f := by
  have h := V.val_mul f f⁻¹; rw [mul_inv_cancel, V.val_one] at h; omega

theorem val_div (V : DiscVal F K) (f g : Kˣ) :
    V.val (f / g) = V.val f - V.val g := by
  rw [div_eq_mul_inv, V.val_mul, V.val_inv]; ring

theorem val_pow (V : DiscVal F K) (f : Kˣ) (n : ℕ) :
    V.val (f ^ n) = (n : ℤ) * V.val f := by
  induction n with
  | zero => simp [V.val_one]
  | succ k ih => rw [pow_succ, V.val_mul, ih]; push_cast; ring

theorem val_zpow (V : DiscVal F K) (f : Kˣ) (n : ℤ) :
    V.val (f ^ n) = n * V.val f := by
  cases n with
  | ofNat k => simpa using V.val_pow f k
  | negSucc k => rw [zpow_negSucc, V.val_inv, V.val_pow, Int.negSucc_eq]; push_cast; ring

theorem val_neg (V : DiscVal F K) (f : Kˣ) :
    V.val (-f) = V.val f := by
  have hm1_ne : algebraMap F K (-1) ≠ 0 := by
    rw [map_neg, map_one]; exact neg_ne_zero.mpr one_ne_zero
  have hm1 : -f = Units.mk0 (algebraMap F K (-1)) hm1_ne * f := by
    ext; simp
  rw [hm1, V.val_mul, V.trivial_base (-1) hm1_ne, zero_add]

theorem val_sub_ge (V : DiscVal F K)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (V.val (Units.mk0 x hx)) (V.val (Units.mk0 y hy)) ≤ V.val (Units.mk0 (x - y) hxy) := by
  have hny : -y ≠ 0 := neg_ne_zero.mpr hy
  have hadd : x + (-y) ≠ 0 := by rwa [← sub_eq_add_neg]
  have h1 := V.ultrametric hx hny hadd
  have hu1 : Units.mk0 (-y) hny = -(Units.mk0 y hy) := by ext; rfl
  have hu2 : Units.mk0 (x + -y) hadd = Units.mk0 (x - y) hxy := by ext; ring
  rwa [hu1, V.val_neg, hu2] at h1

theorem val_add_eq_left_of_lt (V : DiscVal F K)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : V.val (Units.mk0 x hx) < V.val (Units.mk0 y hy)) :
    ∃ hxy : x + y ≠ 0, V.val (Units.mk0 (x + y) hxy) = V.val (Units.mk0 x hx) := by
  have hxy : x + y ≠ 0 := by
    intro h0
    have hyeq : y = -x := eq_neg_of_add_eq_zero_right h0
    have hu : Units.mk0 y hy = -(Units.mk0 x hx) := by ext; exact hyeq
    rw [hu, V.val_neg] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hxy, le_antisymm ?_ ?_⟩
  · have hsub : (x + y) - y ≠ 0 := by rwa [add_sub_cancel_right]
    have hge := V.val_sub_ge hxy hy hsub
    have hu : Units.mk0 ((x + y) - y) hsub = Units.mk0 x hx := by ext; ring
    rw [hu] at hge
    omega
  · have hge := V.ultrametric hx hy hxy
    omega

theorem val_sum_ge (V : DiscVal F K) {ι : Type*}
    (s : Finset ι) (f : ι → K) (m : ℤ)
    (hf : ∀ i ∈ s, ∀ hi : f i ≠ 0, m ≤ V.val (Units.mk0 (f i) hi)) :
    ∀ hs : (∑ i ∈ s, f i) ≠ 0, m ≤ V.val (Units.mk0 (∑ i ∈ s, f i) hs) := by
  induction s using Finset.induction_on with
  | empty => intro hs; simp at hs
  | insert a s ha ih =>
    intro hs
    have hsum_ins := Finset.sum_insert (f := f) ha
    have hs' : f a + ∑ i ∈ s, f i ≠ 0 := hsum_ins ▸ hs
    have hu : Units.mk0 (∑ i ∈ insert a s, f i) hs = Units.mk0 (f a + ∑ i ∈ s, f i) hs' :=
      Units.ext hsum_ins
    rw [hu]
    by_cases hfa : f a = 0
    · have hu2 : Units.mk0 (f a + ∑ i ∈ s, f i) hs' =
          Units.mk0 (∑ i ∈ s, f i) (by rwa [hfa, zero_add] at hs') :=
        Units.ext (show f a + ∑ i ∈ s, f i = ∑ i ∈ s, f i by rw [hfa, zero_add])
      rw [hu2]
      exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) _
    · by_cases hfs : (∑ i ∈ s, f i) = 0
      · have hu2 : Units.mk0 (f a + ∑ i ∈ s, f i) hs' = Units.mk0 (f a) hfa :=
          Units.ext (show f a + ∑ i ∈ s, f i = f a by rw [hfs, add_zero])
        rw [hu2]
        exact hf a (Finset.mem_insert_self a s) hfa
      · exact le_trans (le_min (hf a (Finset.mem_insert_self a s) hfa)
          (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) hfs))
          (V.ultrametric hfa hfs hs')

theorem val_poly_ge (V : DiscVal F K)
    {t : K} (ht : t ≠ 0) (ht_nn : 0 ≤ V.val (Units.mk0 t ht))
    (p : Polynomial F) :
    ∀ hp : Polynomial.eval₂ (algebraMap F K) t p ≠ 0,
      0 ≤ V.val (Units.mk0 (Polynomial.eval₂ (algebraMap F K) t p) hp) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    intro hp
    have heq := Polynomial.eval₂_add (algebraMap F K) (x := t) (p := p1) (q := p2)
    have hp' : Polynomial.eval₂ (algebraMap F K) t p1 + Polynomial.eval₂ (algebraMap F K) t p2 ≠ 0 :=
      heq ▸ hp
    have hu : Units.mk0 (Polynomial.eval₂ (algebraMap F K) t (p1 + p2)) hp =
        Units.mk0 (Polynomial.eval₂ (algebraMap F K) t p1 + Polynomial.eval₂ (algebraMap F K) t p2) hp' :=
      Units.ext heq
    rw [hu]
    by_cases h1 : Polynomial.eval₂ (algebraMap F K) t p1 = 0
    · have hu2 : Units.mk0 (Polynomial.eval₂ (algebraMap F K) t p1 + Polynomial.eval₂ (algebraMap F K) t p2) hp' =
          Units.mk0 (Polynomial.eval₂ (algebraMap F K) t p2) (by rwa [h1, zero_add] at hp') :=
        Units.ext (show Polynomial.eval₂ (algebraMap F K) t p1 + Polynomial.eval₂ (algebraMap F K) t p2 =
          Polynomial.eval₂ (algebraMap F K) t p2 by rw [h1, zero_add])
      rw [hu2]; exact ih2 _
    · by_cases h2 : Polynomial.eval₂ (algebraMap F K) t p2 = 0
      · have hu2 : Units.mk0 (Polynomial.eval₂ (algebraMap F K) t p1 + Polynomial.eval₂ (algebraMap F K) t p2) hp' =
            Units.mk0 (Polynomial.eval₂ (algebraMap F K) t p1) (by rwa [h2, add_zero] at hp') :=
          Units.ext (show Polynomial.eval₂ (algebraMap F K) t p1 + Polynomial.eval₂ (algebraMap F K) t p2 =
            Polynomial.eval₂ (algebraMap F K) t p1 by rw [h2, add_zero])
        rw [hu2]; exact ih1 _
      · exact le_trans (le_min (ih1 h1) (ih2 h2)) (V.ultrametric h1 h2 hp')
  | monomial n c =>
    intro hp
    have heq : Polynomial.eval₂ (algebraMap F K) t (Polynomial.monomial n c) = algebraMap F K c * t ^ n :=
      Polynomial.eval₂_monomial (algebraMap F K) t
    have hp' : algebraMap F K c * t ^ n ≠ 0 := heq ▸ hp
    have hcK : algebraMap F K c ≠ 0 := fun h0 => hp' (by rw [h0, zero_mul])
    have hu : Units.mk0 (Polynomial.eval₂ (algebraMap F K) t (Polynomial.monomial n c)) hp =
        Units.mk0 (algebraMap F K c) hcK * (Units.mk0 t ht) ^ n := Units.ext heq
    rw [hu, V.val_mul, V.val_pow, V.trivial_base c hcK, zero_add]
    exact mul_nonneg (Nat.cast_nonneg n) ht_nn

end DiscVal

/-- Every place `v : Place F` is uniquely determined by its normalized valuation (even up to positive scaling). -/
theorem place_eq_of_ordAt_mul_eq {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {v₁ v₂ : Place F} {e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (heq : ∀ f : (QfFuncField F)ˣ, (e₁ : ℤ) * ordAt v₁ f = (e₂ : ℤ) * ordAt v₂ f) :
    v₁ = v₂ ∧ e₁ = e₂ := by
  have hY_ne : affYK F ≠ 0 := by
    intro h0
    have haff : affY F = 0 := affToFuncField_injective F (by rwa [map_zero])
    have hQ : qfPoly (1 : F) 1 1 = 0 := by unfold qfPoly; ring
    have h1 := congrArg (evAffPt (1 : F) 1 hQ) haff
    rw [evAffPt_affY, map_zero] at h1
    exact one_ne_zero h1
  have hY_inf : ∀ p : InfPlace, ordAt (Place.inf p) (Units.mk0 (affYK F) hY_ne) = -1 := fun p => by
    have hmap : infEmb F p (affYK F) = laurentTInv F := by
      change infEmb F p (affToFuncField F (AdjoinRoot.of (qfPolyY F) Polynomial.X)) = _
      rw [affToFuncField_of, infEmb_of, ratFuncToLaurent_algebraMap]
      simp [polyToLaurentInfty]
    change (infEmb F p (affYK F)).order = -1
    rw [hmap, laurentTInv, HahnSeries.order_single (a := (-1 : ℤ)) (r := (1 : F)) one_ne_zero]
  have hX_inf : ∀ p : InfPlace, ordAt (Place.inf p) (Units.mk0 (affXK F) (affXK_ne_zero F)) =
      match p with | .P0 => -2 | .P1 => 1 | .P2 => -1 := fun p => by
    have hmap : infEmb F p (affXK F) = infAlpha F p := by
      change infEmb F p (affToFuncField F (AdjoinRoot.root (qfPolyY F))) = _
      rw [affToFuncField_root, infEmb_root]
    change (infEmb F p (affXK F)).order = _
    rw [hmap]
    cases p with
    | P0 => exact infAlpha_order_P0 F
    | P1 => exact infAlpha_order_P1 F
    | P2 => exact infAlpha_order_P2 F
  have hv_eq : v₁ = v₂ := by
    cases v₁ with
    | inl w₁ =>
      cases v₂ with
      | inr p₂ =>
        have h := heq (Units.mk0 (affYK F) hY_ne)
        have h1 : 0 ≤ ordAt (Place.fin w₁) (Units.mk0 (affYK F) hY_ne) := by
          have hu : Units.mk0 (affYK F) hY_ne =
              Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (affY F))
                (fun h0 => by exact hY_ne h0) := by ext; rfl
          rw [hu, ordAt_fin_algebraMap w₁ (fun h0 => hY_ne (by rw [affYK, h0, map_zero]))]
          exact Nat.cast_nonneg _
        rw [hY_inf p₂] at h
        nlinarith
      | inl w₂ =>
        congr 1
        apply IsDedekindDomain.HeightOneSpectrum.ext
        have hsub : ∀ (u₁ u₂ : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)),
            (∀ a : QfAffRing F, a ∈ u₁.asIdeal → a ∈ u₂.asIdeal) → u₁.asIdeal ≤ u₂.asIdeal :=
          fun _ _ h => h
        have hmax₁ : w₁.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w₁.ne_bot w₁.isPrime
        refine hmax₁.eq_of_le w₂.isPrime.ne_top ?_
        intro a ha
        by_cases ha0 : a = 0
        · rw [ha0]; exact Ideal.zero_mem _
        · have haK : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0 :=
            fun h0 => ha0 (affToFuncField_injective F (by rwa [map_zero]))
          have h := heq (Units.mk0 _ haK)
          rw [ordAt_fin_algebraMap w₁ ha0, ordAt_fin_algebraMap w₂ ha0] at h
          have hfin₁ : FiniteMultiplicity w₁.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) :=
            FiniteMultiplicity.of_prime_left w₁.prime (mt Ideal.span_singleton_eq_bot.mp ha0)
          have hge1 : 1 ≤ multiplicity w₁.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) := by
            rw [← hfin₁.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
              Ideal.span_singleton_le_iff_mem]
            exact ha
          have hge2 : 1 ≤ multiplicity w₂.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) := by
            nlinarith
          have hfin₂ : FiniteMultiplicity w₂.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) :=
            FiniteMultiplicity.of_prime_left w₂.prime (mt Ideal.span_singleton_eq_bot.mp ha0)
          rw [← hfin₂.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
            Ideal.span_singleton_le_iff_mem] at hge2
          exact hge2
    | inr p₁ =>
      cases v₂ with
      | inl w₂ =>
        have h := heq (Units.mk0 (affYK F) hY_ne)
        have h2 : 0 ≤ ordAt (Place.fin w₂) (Units.mk0 (affYK F) hY_ne) := by
          have hu : Units.mk0 (affYK F) hY_ne =
              Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (affY F))
                (fun h0 => by exact hY_ne h0) := by ext; rfl
          rw [hu, ordAt_fin_algebraMap w₂ (fun h0 => hY_ne (by rw [affYK, h0, map_zero]))]
          exact Nat.cast_nonneg _
        rw [hY_inf p₁] at h
        nlinarith
      | inr p₂ =>
        have hY := heq (Units.mk0 (affYK F) hY_ne)
        rw [hY_inf p₁, hY_inf p₂] at hY
        have he_eq : (e₁ : ℤ) = (e₂ : ℤ) := by omega
        have hX := heq (Units.mk0 (affXK F) (affXK_ne_zero F))
        rw [hX_inf p₁, hX_inf p₂, he_eq] at hX
        cases p₁ <;> cases p₂ <;> simp at hX ⊢ <;> omega
  subst hv_eq
  obtain ⟨π, hπ⟩ := exists_uniformizer_place v₁
  have h := heq π
  rw [hπ, mul_one, mul_one] at h
  exact ⟨rfl, Int.ofNat.inj h⟩

/-- Helper: if `V.val (affYK F) ≥ 0`, then `V.val (affXK F) ≥ 0`. -/
private lemma fin_val_affX_nonneg {F : Type*} [Field F]
    (V : QfValuation F) {hY : affYK F ≠ 0} (hY_nn : 0 ≤ V.val (Units.mk0 (affYK F) hY)) :
    0 ≤ V.val (Units.mk0 (affXK F) (affXK_ne_zero F)) := by
  by_contra hlt
  push Not at hlt
  set r := V.val (Units.mk0 (affXK F) (affXK_ne_zero F))
  have hX3 : (affXK F) ^ 3 ≠ 0 := pow_ne_zero 3 (affXK_ne_zero F)
  have hX3_val : V.val (Units.mk0 ((affXK F) ^ 3) hX3) = 3 * r := by
    have hu : Units.mk0 ((affXK F) ^ 3) hX3 = (Units.mk0 (affXK F) (affXK_ne_zero F)) ^ 3 := by ext; rfl
    rw [hu, V.val_pow]; dsimp only [r]; ring
  have hQ := qfPoly_affXK_affYK F
  have hrew : (affXK F) ^ 3 =
      ((affYK F) ^ 2 + 3) * (affXK F) ^ 2 +
      (-((affYK F) ^ 3 + 2 * affYK F + 1)) * affXK F +
      (-((affYK F) ^ 2 - 3 * affYK F + 1)) := by
    unfold qfPoly at hQ; linear_combination hQ
  have hpoly_nn : ∀ p : Polynomial F,
      ∀ hp : Polynomial.eval₂ (algebraMap F (QfFuncField F)) (affYK F) p ≠ 0,
        0 ≤ V.val (Units.mk0 _ hp) := V.val_poly_ge hY hY_nn
  have hc2 : ∀ h : ((affYK F) ^ 2 + 3) * (affXK F) ^ 2 ≠ 0, 2 * r ≤ V.val (Units.mk0 _ h) := fun h => by
    have h1 : (affYK F) ^ 2 + 3 ≠ 0 := fun h0 => h (by rw [h0, zero_mul])
    have hp : Polynomial.eval₂ (algebraMap F (QfFuncField F)) (affYK F) (Polynomial.X ^ 2 + 3) =
        (affYK F) ^ 2 + 3 := by simp
    have hu : Units.mk0 (((affYK F) ^ 2 + 3) * (affXK F) ^ 2) h =
        Units.mk0 ((affYK F) ^ 2 + 3) h1 * (Units.mk0 (affXK F) (affXK_ne_zero F)) ^ 2 := by ext; rfl
    rw [hu, V.val_mul, V.val_pow]
    have := hpoly_nn (Polynomial.X ^ 2 + 3) (hp.symm ▸ h1)
    have heq1 : Units.mk0 _ (hp.symm ▸ h1) = Units.mk0 _ h1 := Units.ext hp
    rw [heq1] at this
    change 2 * r ≤ _ + 2 * r; omega
  have hc1 : ∀ h : (-((affYK F) ^ 3 + 2 * affYK F + 1)) * affXK F ≠ 0,
      2 * r ≤ V.val (Units.mk0 _ h) := fun h => by
    have h1 : -((affYK F) ^ 3 + 2 * affYK F + 1) ≠ 0 := fun h0 => h (by rw [h0, zero_mul])
    have hp : Polynomial.eval₂ (algebraMap F (QfFuncField F)) (affYK F)
        (-(Polynomial.X ^ 3 + 2 * Polynomial.X + 1)) = -((affYK F) ^ 3 + 2 * affYK F + 1) := by simp
    have hu : Units.mk0 ((-((affYK F) ^ 3 + 2 * affYK F + 1)) * affXK F) h =
        Units.mk0 (-((affYK F) ^ 3 + 2 * affYK F + 1)) h1 * Units.mk0 (affXK F) (affXK_ne_zero F) := by ext; rfl
    rw [hu, V.val_mul]
    have := hpoly_nn (-(Polynomial.X ^ 3 + 2 * Polynomial.X + 1)) (hp.symm ▸ h1)
    have heq1 : Units.mk0 _ (hp.symm ▸ h1) = Units.mk0 _ h1 := Units.ext hp
    rw [heq1] at this
    omega
  have hc0 : ∀ h : -((affYK F) ^ 2 - 3 * affYK F + 1) ≠ 0, 2 * r ≤ V.val (Units.mk0 _ h) := fun h => by
    have hp : Polynomial.eval₂ (algebraMap F (QfFuncField F)) (affYK F)
        (-(Polynomial.X ^ 2 - 3 * Polynomial.X + 1)) = -((affYK F) ^ 2 - 3 * affYK F + 1) := by simp
    have := hpoly_nn (-(Polynomial.X ^ 2 - 3 * Polynomial.X + 1)) (hp.symm ▸ h)
    have heq1 : Units.mk0 _ (hp.symm ▸ h) = Units.mk0 _ h := Units.ext hp
    rw [heq1] at this
    omega
  have hsum_ge : ∀ {a b : QfFuncField F},
      (∀ ha : a ≠ 0, 2 * r ≤ V.val (Units.mk0 a ha)) →
      (∀ hb : b ≠ 0, 2 * r ≤ V.val (Units.mk0 b hb)) →
      ∀ hab : a + b ≠ 0, 2 * r ≤ V.val (Units.mk0 (a + b) hab) := fun {a b} ha hb hab => by
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_add] at hab ⊢; exact hb hab
    · by_cases hb0 : b = 0
      · subst hb0; simp only [add_zero] at hab ⊢; exact ha hab
      · exact le_trans (le_min (ha ha0) (hb hb0)) (V.ultrametric ha0 hb0 hab)
  have hge := hsum_ge (hsum_ge hc2 hc1) hc0 (hrew ▸ hX3)
  have hsame : Units.mk0 _ (hrew ▸ hX3) = Units.mk0 ((affXK F) ^ 3) hX3 := Units.ext hrew.symm
  rw [hsame, hX3_val] at hge
  omega

/-- Helper: `algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) q)` equals
polynomial evaluation of `q` at `affYK F`. -/
private lemma affRing_of_eq_eval₂ {F : Type*} [Field F] (q : Polynomial F) :
    algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) q) =
      Polynomial.eval₂ (algebraMap F (QfFuncField F)) (affYK F) q := by
  induction q using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 => simp only [map_add, Polynomial.eval₂_add, ih1, ih2]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    congr 1
    exact (IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F) c).symm

/-- Helper: every `a : QfAffRing F` writes as `p0(Y) + p1(Y) * X + p2(Y) * X^2` in `QfFuncField F`. -/
private lemma exists_affRing_deg2_repr {F : Type*} [Field F] (a : QfAffRing F) :
    ∃ p0 p1 p2 : Polynomial F,
      algebraMap (QfAffRing F) (QfFuncField F) a =
        Polynomial.eval₂ (algebraMap F (QfFuncField F)) (affYK F) p0 +
        Polynomial.eval₂ (algebraMap F (QfFuncField F)) (affYK F) p1 * affXK F +
        Polynomial.eval₂ (algebraMap F (QfFuncField F)) (affYK F) p2 * (affXK F) ^ 2 := by
  let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
  have hdimA : pbA.dim = 3 := by simp [pbA, qfPolyY_natDegree]
  let p0 := pbA.basis.repr a ⟨0, by omega⟩
  let p1 := pbA.basis.repr a ⟨1, by omega⟩
  let p2 := pbA.basis.repr a ⟨2, by omega⟩
  refine ⟨p0, p1, p2, ?_⟩
  have ha_repr : a = AdjoinRoot.of (qfPolyY F) p0 + AdjoinRoot.of (qfPolyY F) p1 * affX F +
      AdjoinRoot.of (qfPolyY F) p2 * (affX F) ^ 2 := by
    have hsum := (pbA.basis.sum_repr a).symm
    have h3 : (∑ i : Fin pbA.dim, pbA.basis.repr a i • pbA.basis i) =
        ∑ i : Fin 3, pbA.basis.repr a ⟨i.1, by omega⟩ • pbA.basis ⟨i.1, by omega⟩ :=
      Finset.sum_equiv (finCongr hdimA) (fun _ => by simp) (fun _ _ => rfl)
    rw [h3, Fin.sum_univ_three] at hsum
    have hgen : pbA.gen = affX F := AdjoinRoot.powerBasis'_gen (qfPolyY_monic F)
    simpa [p0, p1, p2, pbA.basis_eq_pow, Algebra.smul_def, hgen] using hsum
  conv_lhs => rw [ha_repr]
  simp only [map_add, map_mul, map_pow, affRing_of_eq_eval₂]
  rfl

/-- Abstract 3-term nonnegativity helper over any `[Field K]` (zero `AdjoinRoot` kernel cost!). -/
private lemma discVal_three_term_nonneg {F K : Type*} [Field F] [Field K] [Algebra F K]
    (V : DiscVal F K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hx_nn : 0 ≤ V.val (Units.mk0 x hx)) (hy_nn : 0 ≤ V.val (Units.mk0 y hy))
    (p0 p1 p2 : Polynomial F) {z : K} (hz : z ≠ 0)
    (hz_eq : z = Polynomial.eval₂ (algebraMap F K) y p0 +
      Polynomial.eval₂ (algebraMap F K) y p1 * x +
      Polynomial.eval₂ (algebraMap F K) y p2 * x ^ 2) :
    0 ≤ V.val (Units.mk0 z hz) := by
  have hadd_nn : ∀ {u v : K},
      (∀ hu : u ≠ 0, 0 ≤ V.val (Units.mk0 u hu)) →
      (∀ hv : v ≠ 0, 0 ≤ V.val (Units.mk0 v hv)) →
      ∀ huv : u + v ≠ 0, 0 ≤ V.val (Units.mk0 (u + v) huv) := fun {u v} hu hv huv => by
    by_cases hu0 : u = 0
    · subst hu0; simp only [zero_add] at huv ⊢; exact hv huv
    · by_cases hv0 : v = 0
      · subst hv0; simp only [add_zero] at huv ⊢; exact hu huv
      · exact le_trans (le_min (hu hu0) (hv hv0)) (V.ultrametric hu0 hv0 huv)
  have h1_nn : ∀ h : Polynomial.eval₂ (algebraMap F K) y p1 * x ≠ 0, 0 ≤ V.val (Units.mk0 _ h) := fun h => by
    have hq1 : Polynomial.eval₂ (algebraMap F K) y p1 ≠ 0 := fun h0 => h (by rw [h0, zero_mul])
    have hu : Units.mk0 _ h = Units.mk0 _ hq1 * Units.mk0 x hx := by ext; rfl
    rw [hu, V.val_mul]; exact add_nonneg (V.val_poly_ge hy hy_nn p1 hq1) hx_nn
  have h2_nn : ∀ h : Polynomial.eval₂ (algebraMap F K) y p2 * x ^ 2 ≠ 0, 0 ≤ V.val (Units.mk0 _ h) := fun h => by
    have hq2 : Polynomial.eval₂ (algebraMap F K) y p2 ≠ 0 := fun h0 => h (by rw [h0, zero_mul])
    have hu : Units.mk0 _ h = Units.mk0 _ hq2 * (Units.mk0 x hx) ^ 2 := by ext; rfl
    rw [hu, V.val_mul, V.val_pow]; exact add_nonneg (V.val_poly_ge hy hy_nn p2 hq2) (by omega)
  have hge := hadd_nn (hadd_nn (V.val_poly_ge hy hy_nn p0) h1_nn) h2_nn (hz_eq ▸ hz)
  have hu : Units.mk0 _ (hz_eq ▸ hz) = Units.mk0 z hz := Units.ext hz_eq.symm
  rwa [hu] at hge

/-- Helper: if `V.val (affYK F) ≥ 0`, then `V.val (algebraMap a) ≥ 0` for every nonzero `a ∈ QfAffRing F`. -/
private lemma fin_val_affRing_nonneg {F : Type*} [Field F]
    (V : QfValuation F) {hY : affYK F ≠ 0} (hY_nn : 0 ≤ V.val (Units.mk0 (affYK F) hY))
    (a : QfAffRing F) (ha : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0) :
    0 ≤ V.val (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a) ha) := by
  obtain ⟨p0, p1, p2, ha_eq⟩ := exists_affRing_deg2_repr a
  exact discVal_three_term_nonneg V (affXK_ne_zero F) hY (fin_val_affX_nonneg V hY_nn) hY_nn p0 p1 p2 ha ha_eq

/-- Case 1 of valuation classification: if `V.val (affYK F) ≥ 0`, then `V.val = e • ordAt (Place.fin w)`. -/
private theorem exists_fin_place_of_val {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (V : QfValuation F) {hY : affYK F ≠ 0} (hY_nn : 0 ≤ V.val (Units.mk0 (affYK F) hY)) :
    ∃ (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) (e : ℕ), 0 < e ∧
      ∀ f : (QfFuncField F)ˣ, V.val f = (e : ℤ) * ordAt (Place.fin w) f := by
  have haff_nn := fin_val_affRing_nonneg V hY_nn
  -- Center prime ideal `P := {a ∈ QfAffRing F | a = 0 ∨ V.val a > 0}`!
  let P : Ideal (QfAffRing F) :=
    { carrier := {a | a = 0 ∨ ∃ ha : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0,
        0 < V.val (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a) ha)}
      zero_mem' := Or.inl rfl, add_mem' := by
        intro a b ha hb
        by_cases hab0 : a + b = 0
        · exact Or.inl hab0
        · right
          have habK : algebraMap (QfAffRing F) (QfFuncField F) (a + b) ≠ 0 :=
            fun h0 => hab0 (affToFuncField_injective F (by rwa [map_zero]))
          refine ⟨habK, ?_⟩
          rcases ha with rfl | ⟨haK, ha_pos⟩
          · simp only [zero_add] at hab0 ⊢
            rcases hb with rfl | ⟨hbK, hb_pos⟩
            · exact absurd rfl hab0
            · simpa using hb_pos
          · rcases hb with rfl | ⟨hbK, hb_pos⟩
            · simpa using ha_pos
            · have hsum := map_add (algebraMap (QfAffRing F) (QfFuncField F)) a b
              have habK' : algebraMap (QfAffRing F) (QfFuncField F) a +
                  algebraMap (QfAffRing F) (QfFuncField F) b ≠ 0 := hsum ▸ habK
              have hu : Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (a + b)) habK =
                  Units.mk0 _ habK' := Units.ext hsum
              rw [hu]
              exact lt_of_lt_of_le (lt_min ha_pos hb_pos) (V.ultrametric haK hbK habK')
      smul_mem' := by
        intro c a ha
        by_cases hca0 : c * a = 0
        · exact Or.inl hca0
        · right
          have hc0 : c ≠ 0 := fun h0 => hca0 (by rw [h0, zero_mul])
          have ha0 : a ≠ 0 := fun h0 => hca0 (by rw [h0, mul_zero])
          have hcK : algebraMap (QfAffRing F) (QfFuncField F) c ≠ 0 :=
            fun h0 => hc0 (affToFuncField_injective F (by rwa [map_zero]))
          have haK : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0 :=
            fun h0 => ha0 (affToFuncField_injective F (by rwa [map_zero]))
          have hcaK : algebraMap (QfAffRing F) (QfFuncField F) (c * a) ≠ 0 :=
            fun h0 => hca0 (affToFuncField_injective F (by rwa [map_zero]))
          refine ⟨hcaK, ?_⟩
          have hu : Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (c * a)) hcaK =
              Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) c) hcK *
              Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a) haK := by ext; simp [map_mul]
          change 0 < V.val (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (c * a)) hcaK)
          rw [hu, V.val_mul]
          rcases ha with rfl | ⟨_, ha_pos⟩
          · exact absurd rfl ha0
          · have hc_nn := haff_nn c hcK
            omega }
  have hP_prime : P.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : QfAffRing F) ∈ P := htop ▸ Submodule.mem_top
      rcases h1 with h0 | ⟨h1K, hpos⟩
      · exact one_ne_zero h0
      · have hu : Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) 1) h1K = 1 := by ext; simp
        rw [hu, V.val_one] at hpos; omega
    · intro a b hab
      by_cases ha0 : a = 0
      · left; exact Or.inl ha0
      · by_cases hb0 : b = 0
        · right; exact Or.inl hb0
        · have haK : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0 :=
            fun h0 => ha0 (affToFuncField_injective F (by rwa [map_zero]))
          have hbK : algebraMap (QfAffRing F) (QfFuncField F) b ≠ 0 :=
            fun h0 => hb0 (affToFuncField_injective F (by rwa [map_zero]))
          have habK : algebraMap (QfAffRing F) (QfFuncField F) (a * b) ≠ 0 :=
            fun h0 => mul_ne_zero ha0 hb0 (affToFuncField_injective F (by rwa [map_zero]))
          rcases hab with h0 | ⟨_, hpos⟩
          · exact absurd h0 (mul_ne_zero ha0 hb0)
          · have hu : Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (a * b)) habK =
                Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a) haK *
                Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) b) hbK := by ext; simp [map_mul]
            rw [hu, V.val_mul] at hpos
            have ha_nn := haff_nn a haK
            have hb_nn := haff_nn b hbK
            by_cases ha_p : 0 < V.val (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a) haK)
            · left; exact Or.inr ⟨haK, ha_p⟩
            · right; exact Or.inr ⟨hbK, by omega⟩
  have hP_ne_bot : P ≠ ⊥ := by
    obtain ⟨f, hf⟩ := V.nontrivial
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := QfAffRing F) f.val
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := fun h0 => f.ne_zero (by rw [← hab, h0, map_zero, zero_div])
    have haK : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0 :=
      fun h0 => ha0 (affToFuncField_injective F (by rwa [map_zero]))
    have hbK : algebraMap (QfAffRing F) (QfFuncField F) b ≠ 0 :=
      fun h0 => hb0 (affToFuncField_injective F (by rwa [map_zero]))
    have hf_eq : f = Units.mk0 _ haK / Units.mk0 _ hbK := by ext; exact hab.symm
    rw [hf_eq, V.val_div] at hf
    have ha_nn := haff_nn a haK
    have hb_nn := haff_nn b hbK
    intro hbot
    have ha_0 : V.val (Units.mk0 _ haK) = 0 := by
      by_contra hne
      have haP : a ∈ P := Or.inr ⟨haK, by omega⟩
      rw [hbot] at haP; exact ha0 haP
    have hb_0 : V.val (Units.mk0 _ hbK) = 0 := by
      by_contra hne
      have hbP : b ∈ P := Or.inr ⟨hbK, by omega⟩
      rw [hbot] at hbP; exact hb0 hbP
    omega
  let w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F) := ⟨P, hP_prime, hP_ne_bot⟩
  obtain ⟨π, hπ0, hπ_ord⟩ := exists_uniformizer_fin w
  have hπK : algebraMap (QfAffRing F) (QfFuncField F) π ≠ 0 :=
    fun h0 => hπ0 (affToFuncField_injective F (by rwa [map_zero]))
  have hπ_mem : π ∈ w.asIdeal := by
    have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) :=
      FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hπ0)
    have h1 : 1 ≤ multiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) := by
      rw [ordAt_fin_algebraMap w hπ0] at hπ_ord; omega
    rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem] at h1
    exact h1
  have hπ_pos : 0 < V.val (Units.mk0 _ hπK) := by
    rcases hπ_mem with h0 | ⟨_, hp⟩
    · exact absurd h0 hπ0
    · exact hp
  let e : ℕ := (V.val (Units.mk0 _ hπK)).toNat
  have he_pos : 0 < e := by dsimp [e]; omega
  have he_eq : (e : ℤ) = V.val (Units.mk0 _ hπK) := Int.toNat_of_nonneg (by omega)
  refine ⟨w, e, he_pos, ?_⟩
  have haff_eq : ∀ (n : ℕ) (a : QfAffRing F) (ha : a ≠ 0),
      multiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) = n →
      V.val (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a)
        (fun h0 => ha (affToFuncField_injective F (by rwa [map_zero])))) = (e : ℤ) * (n : ℤ) := by
    intro n
    induction n with
    | zero =>
      intro a ha hm
      have haK : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0 :=
        fun h0 => ha (affToFuncField_injective F (by rwa [map_zero]))
      have ha_nmem : a ∉ w.asIdeal := by
        intro hmem
        have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) :=
          FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp ha)
        have h1 : 1 ≤ multiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) := by
          rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
            Ideal.span_singleton_le_iff_mem]
          exact hmem
        omega
      have ha_nn := haff_nn a haK
      have ha_not_pos : ¬ (0 < V.val (Units.mk0 _ haK)) := fun hpos =>
        ha_nmem (Or.inr ⟨haK, hpos⟩)
      simp only [Nat.cast_zero, mul_zero]; omega
    | succ k ih =>
      intro a ha hm
      have haK : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0 :=
        fun h0 => ha (affToFuncField_injective F (by rwa [map_zero]))
      have ha_mem : a ∈ w.asIdeal := by
        have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) :=
          FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp ha)
        have h1 : 1 ≤ multiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) := by omega
        rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
          Ideal.span_singleton_le_iff_mem] at h1
        exact h1
      have hπ_dvd : w.asIdeal ∣ Ideal.span ({π} : Set (QfAffRing F)) := by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hπ_mem
      rcases hπ_dvd with ⟨J, hπJ⟩
      have hJ_nle : ¬ (J ≤ w.asIdeal) := by
        intro hle
        have h2 : w.asIdeal ^ 2 ∣ Ideal.span ({π} : Set (QfAffRing F)) := by
          rw [sq, hπJ]; exact mul_dvd_mul_left w.asIdeal (Ideal.dvd_iff_le.mpr hle)
        have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) :=
          FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp hπ0)
        have hge2 : 2 ≤ multiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) :=
          (hfin.pow_dvd_iff_le_multiplicity).mp h2
        rw [ordAt_fin_algebraMap w hπ0] at hπ_ord; omega
      rw [IsConcreteLE.not_le_iff_exists] at hJ_nle
      rcases hJ_nle with ⟨b, hbJ, hb_nmem⟩
      have hb0 : b ≠ 0 := fun h0 => hb_nmem (by rw [h0]; exact Ideal.zero_mem _)
      have hbK : algebraMap (QfAffRing F) (QfFuncField F) b ≠ 0 :=
        fun h0 => hb0 (affToFuncField_injective F (by rwa [map_zero]))
      have hba_mem : a * b ∈ Ideal.span ({π} : Set (QfAffRing F)) := by
        rw [hπJ]; exact Ideal.mul_mem_mul ha_mem hbJ
      rw [Ideal.mem_span_singleton] at hba_mem
      rcases hba_mem with ⟨c, hc⟩
      have hc0 : c ≠ 0 := fun h0 => mul_ne_zero ha hb0 (by rw [hc, h0, mul_zero])
      have hcK : algebraMap (QfAffRing F) (QfFuncField F) c ≠ 0 :=
        fun h0 => hc0 (affToFuncField_injective F (by rwa [map_zero]))
      have hb_m0 : multiplicity w.asIdeal (Ideal.span ({b} : Set (QfAffRing F))) = 0 :=
        multiplicity_eq_zero_of_not_dvd (by rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hb_nmem)
      have hπ_m1 : multiplicity w.asIdeal (Ideal.span ({π} : Set (QfAffRing F))) = 1 := by
        rw [ordAt_fin_algebraMap w hπ0] at hπ_ord; omega
      have hmul_id : Ideal.span ({a} : Set (QfAffRing F)) * Ideal.span ({b} : Set (QfAffRing F)) =
          Ideal.span ({π} : Set (QfAffRing F)) * Ideal.span ({c} : Set (QfAffRing F)) := by
        rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hc]
      have hfin_ab : FiniteMultiplicity w.asIdeal
          (Ideal.span ({a} : Set (QfAffRing F)) * Ideal.span ({b} : Set (QfAffRing F))) :=
        FiniteMultiplicity.of_prime_left w.prime
          (by rw [Ideal.span_singleton_mul_span_singleton]; exact mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero ha hb0))
      have hfin_πc : FiniteMultiplicity w.asIdeal
          (Ideal.span ({π} : Set (QfAffRing F)) * Ideal.span ({c} : Set (QfAffRing F))) :=
        hmul_id ▸ hfin_ab
      have hm_eq := congrArg (multiplicity w.asIdeal) hmul_id
      rw [multiplicity_mul w.prime hfin_ab, multiplicity_mul w.prime hfin_πc, hm, hb_m0, hπ_m1] at hm_eq
      have hc_mk : multiplicity w.asIdeal (Ideal.span ({c} : Set (QfAffRing F))) = k := by omega
      have hprod : Units.mk0 _ haK * Units.mk0 _ hbK = Units.mk0 _ hπK * Units.mk0 _ hcK := by
        ext; change algebraMap _ _ a * algebraMap _ _ b = algebraMap _ _ π * algebraMap _ _ c
        rw [← map_mul, ← map_mul, hc]
      have hval_eq := congrArg V.val hprod
      rw [V.val_mul, V.val_mul] at hval_eq
      have hb_v0 : V.val (Units.mk0 _ hbK) = 0 := by
        have hb_nn := haff_nn b hbK
        have hb_np : ¬ (0 < V.val (Units.mk0 _ hbK)) := fun hp => hb_nmem (Or.inr ⟨hbK, hp⟩)
        omega
      have hc_vk := ih c hc0 hc_mk
      rw [hb_v0, add_zero, ← he_eq, hc_vk] at hval_eq
      rw [hval_eq]; push_cast; ring
  intro f
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := QfAffRing F) f.val
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := fun h0 => f.ne_zero (by rw [← hab, h0, map_zero, zero_div])
  have haK : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0 :=
    fun h0 => ha0 (affToFuncField_injective F (by rwa [map_zero]))
  have hbK : algebraMap (QfAffRing F) (QfFuncField F) b ≠ 0 :=
    fun h0 => hb0 (affToFuncField_injective F (by rwa [map_zero]))
  have hf_eq : f = Units.mk0 _ haK / Units.mk0 _ hbK := by ext; exact hab.symm
  rw [hf_eq, V.val_div, ordAt_div, ordAt_fin_algebraMap w ha0, ordAt_fin_algebraMap w hb0,
    haff_eq _ a ha0 rfl, haff_eq _ b hb0 rfl]
  ring

/-- Helper: truncated power series evaluation of `w ∈ PowerSeries ℤ` at `t` in `QfFuncField F`. -/
private noncomputable def evalTruncPS {F : Type*} [Field F] (s : PowerSeries ℤ) (N : ℕ)
    (t : QfFuncField F) : QfFuncField F :=
  ∑ k ∈ Finset.range N, ((PowerSeries.coeff (R := ℤ) k s : ℤ) : QfFuncField F) * t ^ k

/-- Helper: Hensel approximation for a root `w` of `w + A(t) + B(t)*w + C(t)*w^2 + D(t)*w^3 = 0`
in `QfFuncField F` with `V.val t = e > 0` and `V.val w ≥ e`! -/
private lemma hensel_val_sub_trunc_ge {F : Type*} [Field F]
    (V : QfValuation F) {t : QfFuncField F} (ht : t ≠ 0) {e : ℕ} (he : 0 < e)
    (ht_val : V.val (Units.mk0 t ht) = (e : ℤ))
    (A B C D : ℕ → ℤ) (hA0 : A 0 = 0) (hB0 : B 0 = 0) (degB : ℕ)
    (hA_deg : ∀ n > degB, A n = 0) (hB_deg : ∀ n > degB, B n = 0)
    (hC_deg : ∀ n > degB, C n = 0) (hD_deg : ∀ n > degB, D n = 0)
    (w : QfFuncField F)
    (hw_ge : ∀ hw0 : w ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 w hw0))
    (hw_eq : w + evalTruncPS (PowerSeries.mk A) (degB + 1) t
      + evalTruncPS (PowerSeries.mk B) (degB + 1) t * w
      + evalTruncPS (PowerSeries.mk C) (degB + 1) t * w ^ 2
      + evalTruncPS (PowerSeries.mk D) (degB + 1) t * w ^ 3 = 0)
    (N : ℕ) :
    ∀ hne : w - evalTruncPS (solveCubicPS A B C D) N t ≠ 0,
      (N : ℤ) * (e : ℤ) ≤ V.val (Units.mk0 (w - evalTruncPS (solveCubicPS A B C D) N t) hne) := by
  intro hne
  set wPS := solveCubicPS A B C D
  set wN := evalTruncPS wPS N t
  set At := evalTruncPS (PowerSeries.mk A) (degB + 1) t
  set Bt := evalTruncPS (PowerSeries.mk B) (degB + 1) t
  set Ct := evalTruncPS (PowerSeries.mk C) (degB + 1) t
  set Dt := evalTruncPS (PowerSeries.mk D) (degB + 1) t
  have hint_ge : ∀ (z : ℤ) (hz : (z : QfFuncField F) ≠ 0), 0 ≤ V.val (Units.mk0 (z : QfFuncField F) hz) := by
    intro z hz
    have hzF : (z : F) ≠ 0 := fun h0 => hz (by
      have := congrArg (algebraMap F (QfFuncField F)) h0
      simpa using this)
    have hmap : algebraMap F (QfFuncField F) (z : F) = (z : QfFuncField F) := by simp
    have hu : Units.mk0 (z : QfFuncField F) hz = Units.mk0 (algebraMap F (QfFuncField F) (z : F)) (hmap.symm ▸ hz) :=
      Units.ext hmap.symm
    rw [hu, V.trivial_base (z : F) _]
  have hterm_ge : ∀ (z : ℤ) (k : ℕ) (h : (z : QfFuncField F) * t ^ k ≠ 0),
      (k : ℤ) * (e : ℤ) ≤ V.val (Units.mk0 ((z : QfFuncField F) * t ^ k) h) := by
    intro z k h
    have hz : (z : QfFuncField F) ≠ 0 := fun h0 => h (by rw [h0, zero_mul])
    have hu : Units.mk0 ((z : QfFuncField F) * t ^ k) h =
        Units.mk0 (z : QfFuncField F) hz * (Units.mk0 t ht) ^ k := by ext; rfl
    rw [hu, V.val_mul, V.val_pow, ht_val]
    have := hint_ge z hz; omega
  have hps_ge : ∀ (s : PowerSeries ℤ) (M : ℕ) (h0 : PowerSeries.coeff 0 s = 0)
      (h : evalTruncPS s M t ≠ 0), (e : ℤ) ≤ V.val (Units.mk0 (evalTruncPS s M t) h) := by
    intro s M h0 h
    refine V.val_sum_ge (Finset.range M) _ (e : ℤ) (fun k _ hk => ?_) h
    cases k with
    | zero => exfalso; apply hk; simp [h0]
    | succ m =>
      have := hterm_ge (PowerSeries.coeff (m + 1) s) (m + 1) hk
      have hle : (e : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * (e : ℤ) := by
        have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
        push_cast; nlinarith
      omega
  have hps_nn : ∀ (s : PowerSeries ℤ) (M : ℕ) (h : evalTruncPS s M t ≠ 0),
      0 ≤ V.val (Units.mk0 (evalTruncPS s M t) h) := by
    intro s M h
    refine V.val_sum_ge (Finset.range M) _ 0 (fun k _ hk => ?_) h
    have := hterm_ge (PowerSeries.coeff k s) k hk
    nlinarith
  have hwN_ge : ∀ h : wN ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 wN h) :=
    hps_ge wPS N (by simp [wPS, solveCubicPS, solveCubicCoeff])
  have hBt_ge : ∀ h : Bt ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 Bt h) :=
    hps_ge (PowerSeries.mk B) (degB + 1) (by simp [hB0])
  -- Factor `P(w) - P(wN) = (w - wN) * U`, where `U = 1 + Bt + Ct*(w + wN) + Dt*(w^2 + w*wN + wN^2)` has `V.val U = 0`!
  set U : QfFuncField F := 1 + (Bt + Ct * (w + wN) + Dt * (w ^ 2 + w * wN + wN ^ 2))
  have hU_rest_ge : ∀ h : Bt + Ct * (w + wN) + Dt * (w ^ 2 + w * wN + wN ^ 2) ≠ 0,
      (e : ℤ) ≤ V.val (Units.mk0 _ h) := by
    have hadd_ge : ∀ {x y : QfFuncField F},
        (∀ hx : x ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 x hx)) →
        (∀ hy : y ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 y hy)) →
        ∀ hxy : x + y ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 (x + y) hxy) := fun {x y} hx hy hxy => by
      by_cases hx0 : x = 0
      · subst hx0; simp only [zero_add] at hxy ⊢; exact hy hxy
      · by_cases hy0 : y = 0
        · subst hy0; simp only [add_zero] at hxy ⊢; exact hx hxy
        · exact le_trans (le_min (hx hx0) (hy hy0)) (V.ultrametric hx0 hy0 hxy)
    have hmul_ge : ∀ {x y : QfFuncField F},
        (∀ hx : x ≠ 0, 0 ≤ V.val (Units.mk0 x hx)) →
        (∀ hy : y ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 y hy)) →
        ∀ hxy : x * y ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 (x * y) hxy) := fun {x y} hx hy hxy => by
      have hx0 : x ≠ 0 := fun h0 => hxy (by rw [h0, zero_mul])
      have hy0 : y ≠ 0 := fun h0 => hxy (by rw [h0, mul_zero])
      have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx0 * Units.mk0 y hy0 := by ext; rfl
      rw [hu, V.val_mul]; have := hx hx0; have := hy hy0; omega
    have hmul_nn : ∀ {x y : QfFuncField F},
        (∀ hx : x ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 x hx)) →
        (∀ hy : y ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 y hy)) →
        ∀ hxy : x * y ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 (x * y) hxy) := fun {x y} hx hy hxy =>
      hmul_ge (fun h => le_trans (Nat.cast_nonneg e) (hx h)) hy hxy
    refine hadd_ge (hadd_ge hBt_ge (hmul_ge (hps_nn _ _) (hadd_ge hw_ge hwN_ge)))
      (hmul_ge (hps_nn _ _) (hadd_ge (hadd_ge (fun h => by
        have hu : Units.mk0 (w ^ 2) h = Units.mk0 (w * w) (sq w ▸ h) := Units.ext (sq w)
        rw [hu]; exact hmul_nn hw_ge hw_ge _) (hmul_nn hw_ge hwN_ge))
        (fun h => by
          have hu : Units.mk0 (wN ^ 2) h = Units.mk0 (wN * wN) (sq wN ▸ h) := Units.ext (sq wN)
          rw [hu]; exact hmul_nn hwN_ge hwN_ge _)))
  have hU_ne0 : U ≠ 0 := by
    by_cases hr : Bt + Ct * (w + wN) + Dt * (w ^ 2 + w * wN + wN ^ 2) = 0
    · simp [U, hr]
    · exact (V.val_add_eq_left_of_lt one_ne_zero hr (by
        have h1 : Units.mk0 (1 : QfFuncField F) one_ne_zero = 1 := by ext; rfl
        rw [h1, V.val_one]; have := hU_rest_ge hr; omega)).1
  have hU_val : V.val (Units.mk0 U hU_ne0) = 0 := by
    by_cases hr : Bt + Ct * (w + wN) + Dt * (w ^ 2 + w * wN + wN ^ 2) = 0
    · have hu : Units.mk0 U hU_ne0 = 1 := Units.ext (show U = 1 by simp [U, hr])
      rw [hu, V.val_one]
    · have hlt : V.val (Units.mk0 (1 : QfFuncField F) one_ne_zero) < V.val (Units.mk0 _ hr) := by
        have h1 : Units.mk0 (1 : QfFuncField F) one_ne_zero = 1 := by ext; rfl
        rw [h1, V.val_one]; have := hU_rest_ge hr; omega
      obtain ⟨hneU, hvalU⟩ := V.val_add_eq_left_of_lt one_ne_zero hr hlt
      have h1 : Units.mk0 (1 : QfFuncField F) one_ne_zero = 1 := by ext; rfl
      simpa [h1, V.val_one] using hvalU
  have hU_ne : U ≠ 0 ∧ V.val (Units.mk0 U hU_ne0) = 0 := ⟨hU_ne0, hU_val⟩
  -- Next: `P(wN)` evaluated at `t` comes from an integer polynomial `P_Z ∈ Polynomial ℤ` whose coeffs `< N` are ALL `0`!
  let truncPoly (s : PowerSeries ℤ) (M : ℕ) : Polynomial ℤ :=
    ∑ k ∈ Finset.range M, Polynomial.C (PowerSeries.coeff (R := ℤ) k s) * Polynomial.X ^ k
  have heval_trunc : ∀ (s : PowerSeries ℤ) (M : ℕ),
      Polynomial.eval₂ (Int.castRingHom (QfFuncField F)) t (truncPoly s M) = evalTruncPS s M t := by
    intro s M
    change Polynomial.eval₂RingHom (Int.castRingHom (QfFuncField F)) t (truncPoly s M) = evalTruncPS s M t
    simp only [truncPoly, evalTruncPS, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval₂_C]; simp
  let wN_P := truncPoly wPS N
  let A_P := truncPoly (PowerSeries.mk A) (degB + 1)
  let B_P := truncPoly (PowerSeries.mk B) (degB + 1)
  let C_P := truncPoly (PowerSeries.mk C) (degB + 1)
  let D_P := truncPoly (PowerSeries.mk D) (degB + 1)
  let ResP : Polynomial ℤ := wN_P + A_P + B_P * wN_P + C_P * wN_P ^ 2 + D_P * wN_P ^ 3
  -- Every coefficient `k < N` of `ResP` equals the `k`-th coefficient of `solveCubicPS_eq_zero`, i.e., `0`!
  have hResP_zero : ∀ k < N, ResP.coeff k = 0 := by
    intro k hk
    have hps_trunc_eq : ∀ (s : PowerSeries ℤ) (M : ℕ), ∀ j < M,
        PowerSeries.coeff (R := ℤ) j (truncPoly s M : PowerSeries ℤ) = PowerSeries.coeff (R := ℤ) j s := by
      intro s M j hj
      rw [Polynomial.coeff_coe]
      change (Polynomial.lcoeff ℤ j) (truncPoly s M) = PowerSeries.coeff (R := ℤ) j s
      simp only [truncPoly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
    have hpoly_all : ∀ (f : ℕ → ℤ) (hf : ∀ n > degB, f n = 0),
        (truncPoly (PowerSeries.mk f) (degB + 1) : PowerSeries ℤ) = PowerSeries.mk f := by
      intro f hf
      ext j
      rw [Polynomial.coeff_coe, PowerSeries.coeff_mk]
      change (Polynomial.lcoeff ℤ j) (truncPoly (PowerSeries.mk f) (degB + 1)) = f j
      simp only [truncPoly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, PowerSeries.coeff_mk]
      by_cases hj : j ≤ degB
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [hf j (by omega)]
        refine Finset.sum_eq_zero fun i hi => ?_
        have := Finset.mem_range.mp hi
        simp [show j ≠ i by omega]
    have hmul_agree : ∀ (p1 p2 q1 q2 : PowerSeries ℤ),
        (∀ j < N, PowerSeries.coeff j p1 = PowerSeries.coeff j q1) →
        (∀ j < N, PowerSeries.coeff j p2 = PowerSeries.coeff j q2) →
        ∀ j < N, PowerSeries.coeff j (p1 * p2) = PowerSeries.coeff j (q1 * q2) := by
      intro p1 p2 q1 q2 h1 h2 j hj
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [h1 x.1 (by omega), h2 x.2 (by omega)]
    have hw_ag : ∀ j < N, PowerSeries.coeff j (wN_P : PowerSeries ℤ) = PowerSeries.coeff j wPS :=
      fun j hj => hps_trunc_eq wPS N j hj
    have hw2_ag : ∀ j < N, PowerSeries.coeff j ((wN_P : PowerSeries ℤ) ^ 2) = PowerSeries.coeff j (wPS ^ 2) := by
      rw [sq, sq]; exact hmul_agree _ _ _ _ hw_ag hw_ag
    have hw3_ag : ∀ j < N, PowerSeries.coeff j ((wN_P : PowerSeries ℤ) ^ 3) = PowerSeries.coeff j (wPS ^ 3) := by
      rw [pow_succ, pow_succ]; exact hmul_agree _ _ _ _ hw2_ag hw_ag
    have hEq_ps := solveCubicPS_eq_zero A B C D hA0 hB0
    have hk0 := congrArg (PowerSeries.coeff (R := ℤ) k) hEq_ps
    simp only [map_add, map_zero] at hk0
    rw [← Polynomial.coeff_coe]
    have hcoe : (ResP : PowerSeries ℤ) = (wN_P : PowerSeries ℤ) + PowerSeries.mk A
        + PowerSeries.mk B * (wN_P : PowerSeries ℤ) + PowerSeries.mk C * (wN_P : PowerSeries ℤ) ^ 2
        + PowerSeries.mk D * (wN_P : PowerSeries ℤ) ^ 3 := by
      simp only [ResP, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
        A_P, B_P, C_P, D_P, hpoly_all A hA_deg, hpoly_all B hB_deg, hpoly_all C hC_deg, hpoly_all D hD_deg]
    rw [hcoe, map_add, map_add, map_add, map_add, hw_ag k hk,
      hmul_agree _ _ _ _ (fun _ _ => rfl) hw_ag k hk,
      hmul_agree _ _ _ _ (fun _ _ => rfl) hw2_ag k hk,
      hmul_agree _ _ _ _ (fun _ _ => rfl) hw3_ag k hk]
    exact hk0
  have hResP_eval : Polynomial.eval₂ (Int.castRingHom (QfFuncField F)) t ResP = -(w - wN) * U := by
    simp only [ResP, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      heval_trunc, wN_P, A_P, B_P, C_P, D_P]
    change wN + At + Bt * wN + Ct * wN ^ 2 + Dt * wN ^ 3 = -(w - wN) * U
    dsimp only [U]; linear_combination hw_eq
  have hResP_ne : Polynomial.eval₂ (Int.castRingHom (QfFuncField F)) t ResP ≠ 0 := by
    rw [hResP_eval]; exact mul_ne_zero (neg_ne_zero.mpr hne) hU_ne.1
  have hResP_val_ge : (N : ℤ) * (e : ℤ) ≤
      V.val (Units.mk0 (Polynomial.eval₂ (Int.castRingHom (QfFuncField F)) t ResP) hResP_ne) := by
    have heq_sum := Polynomial.eval₂_eq_sum_range (f := Int.castRingHom (QfFuncField F)) (x := t) (p := ResP)
    have hResP_ne' : ∑ k ∈ Finset.range (ResP.natDegree + 1),
        (Int.castRingHom (QfFuncField F)) (ResP.coeff k) * t ^ k ≠ 0 := heq_sum ▸ hResP_ne
    have hu_sum : Units.mk0 (Polynomial.eval₂ (Int.castRingHom (QfFuncField F)) t ResP) hResP_ne =
        Units.mk0 _ hResP_ne' := Units.ext heq_sum
    rw [hu_sum]
    refine V.val_sum_ge (Finset.range (ResP.natDegree + 1)) _ ((N : ℤ) * (e : ℤ)) (fun k _ hk => ?_) hResP_ne'
    have hkne : ResP.coeff k ≠ 0 := fun h0 => hk (by simp [h0])
    have hkN : N ≤ k := by by_contra hlt; exact hkne (hResP_zero k (by omega))
    have h1 := hterm_ge (ResP.coeff k) k (by simpa using hk)
    have h2 : (N : ℤ) * (e : ℤ) ≤ (k : ℤ) * (e : ℤ) := by nlinarith
    have hu : Units.mk0 ((Int.castRingHom (QfFuncField F)) (ResP.coeff k) * t ^ k) hk =
        Units.mk0 ((ResP.coeff k : QfFuncField F) * t ^ k) (by simpa using hk) := Units.ext (by simp)
    rw [hu]; omega
  have hprod : Units.mk0 (Polynomial.eval₂ (Int.castRingHom (QfFuncField F)) t ResP) hResP_ne =
      -(Units.mk0 (w - wN) hne) * Units.mk0 U hU_ne.1 := by
    ext; change Polynomial.eval₂ _ t ResP = -(w - wN) * U; exact hResP_eval
  rw [hprod, V.val_mul, V.val_neg, hU_ne.2, add_zero] at hResP_val_ge
  exact hResP_val_ge

/-- Helper: sum of two finite Laurent polynomials in an abstract field `K`. -/
private lemma laurent_add_abs {F K : Type*} [Field F] [Field K] [Algebra F K] {t : K}
    {x1 x2 : K}
    (h1 : ∃ (A1 B1 : ℤ) (c1 : ℤ → F), x1 = ∑ k ∈ Finset.Icc A1 B1, algebraMap F K (c1 k) * t ^ k)
    (h2 : ∃ (A2 B2 : ℤ) (c2 : ℤ → F), x2 = ∑ k ∈ Finset.Icc A2 B2, algebraMap F K (c2 k) * t ^ k) :
    ∃ (A B : ℤ) (c : ℤ → F), x1 + x2 = ∑ k ∈ Finset.Icc A B, algebraMap F K (c k) * t ^ k := by
  rcases h1 with ⟨A1, B1, c1, rfl⟩
  rcases h2 with ⟨A2, B2, c2, rfl⟩
  refine ⟨min A1 A2, max B1 B2,
    fun k => (if k ∈ Finset.Icc A1 B1 then c1 k else 0) + (if k ∈ Finset.Icc A2 B2 then c2 k else 0), ?_⟩
  simp only [map_add, add_mul, Finset.sum_add_distrib]
  have hsub1 : Finset.Icc A1 B1 ⊆ Finset.Icc (min A1 A2) (max B1 B2) := fun k hk => by
    rw [Finset.mem_Icc] at hk ⊢; exact ⟨le_trans (min_le_left _ _) hk.1, le_trans hk.2 (le_max_left _ _)⟩
  have hsub2 : Finset.Icc A2 B2 ⊆ Finset.Icc (min A1 A2) (max B1 B2) := fun k hk => by
    rw [Finset.mem_Icc] at hk ⊢; exact ⟨le_trans (min_le_right _ _) hk.1, le_trans hk.2 (le_max_right _ _)⟩
  congr 1
  · rw [← Finset.sum_subset hsub1 (fun k _ hk => by simp [hk])]
    exact Finset.sum_congr rfl fun k hk => by simp [hk]
  · rw [← Finset.sum_subset hsub2 (fun k _ hk => by simp [hk])]
    exact Finset.sum_congr rfl fun k hk => by simp [hk]

/-- Helper: product of two finite Laurent polynomials in an abstract field `K`. -/
private lemma laurent_mul_abs {F K : Type*} [Field F] [Field K] [Algebra F K] {t : K} (ht : t ≠ 0)
    {x1 x2 : K}
    (h1 : ∃ (A1 B1 : ℤ) (c1 : ℤ → F), x1 = ∑ k ∈ Finset.Icc A1 B1, algebraMap F K (c1 k) * t ^ k)
    (h2 : ∃ (A2 B2 : ℤ) (c2 : ℤ → F), x2 = ∑ k ∈ Finset.Icc A2 B2, algebraMap F K (c2 k) * t ^ k) :
    ∃ (A B : ℤ) (c : ℤ → F), x1 * x2 = ∑ k ∈ Finset.Icc A B, algebraMap F K (c k) * t ^ k := by
  rcases h1 with ⟨A1, B1, c1, rfl⟩
  rcases h2 with ⟨A2, B2, c2, rfl⟩
  refine ⟨A1 + A2, B1 + B2, fun k => ∑ i ∈ Finset.Icc A1 B1, if k - i ∈ Finset.Icc A2 B2 then c1 i * c2 (k - i) else 0, ?_⟩
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc ∑ i ∈ Finset.Icc A1 B1, ∑ j ∈ Finset.Icc A2 B2,
        algebraMap F K (c1 i) * t ^ i * (algebraMap F K (c2 j) * t ^ j)
      = ∑ i ∈ Finset.Icc A1 B1, ∑ k ∈ Finset.Icc (A1 + A2) (B1 + B2),
          algebraMap F K (if k - i ∈ Finset.Icc A2 B2 then c1 i * c2 (k - i) else 0) * t ^ k := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        symm
        have hterm_ite : ∀ k : ℤ,
            algebraMap F K (if k - i ∈ Finset.Icc A2 B2 then c1 i * c2 (k - i) else 0) * t ^ k =
              if k - i ∈ Finset.Icc A2 B2 then algebraMap F K (c1 i * c2 (k - i)) * t ^ k else 0 := fun k => by
          split_ifs <;> simp
        simp_rw [hterm_ite]
        rw [← Finset.sum_filter (p := fun k => k - i ∈ Finset.Icc A2 B2)]
        refine Finset.sum_bij (fun k _ => k - i) ?_ ?_ ?_ ?_
        · intro k hk; exact (Finset.mem_filter.mp hk).2
        · intro k1 _ k2 _ h; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          refine ⟨i + j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simpa using hj⟩, by ring⟩
        · intro k _
          simp only [map_mul]
          have htp : t ^ i * t ^ (k - i) = t ^ k := by rw [← zpow_add₀ ht]; congr 1; ring
          calc algebraMap F K (c1 i) * algebraMap F K (c2 (k - i)) * t ^ k
              = algebraMap F K (c1 i) * algebraMap F K (c2 (k - i)) * (t ^ i * t ^ (k - i)) := by rw [htp]
            _ = algebraMap F K (c1 i) * t ^ i * (algebraMap F K (c2 (k - i)) * t ^ (k - i)) := by ring
    _ = ∑ k ∈ Finset.Icc (A1 + A2) (B1 + B2),
          algebraMap F K (∑ i ∈ Finset.Icc A1 B1, if k - i ∈ Finset.Icc A2 B2 then c1 i * c2 (k - i) else 0) * t ^ k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by rw [map_sum, Finset.sum_mul]

/-- Helper: if `V.val (affYK F) = -e < 0`, `V.val (affXK F) ≥ -2e`, and `affXK F` is approximated
to arbitrarily high precision by finite Laurent polynomials in `t = (affYK F)⁻¹` agreeing with
`infEmb F p (affXK F)`, then `V.val = e • ordAt (Place.inf p)`. -/
private lemma inf_val_of_approx {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (V : QfValuation F) {hY : affYK F ≠ 0} {e : ℕ} (he_pos : 0 < e)
    (hY_val : V.val (Units.mk0 (affYK F) hY) = -(e : ℤ))
    (hX_val_ge : -2 * (e : ℤ) ≤ V.val (Units.mk0 (affXK F) (affXK_ne_zero F)))
    (p : InfPlace)
    (happrox : ∀ N : ℕ, ∃ α : QfFuncField F,
      (∀ h : affXK F - α ≠ 0, ((N : ℤ) - 2) * (e : ℤ) ≤ V.val (Units.mk0 (affXK F - α) h)) ∧
      (∀ k : ℤ, k < (N : ℤ) - 2 → (infEmb F p (affXK F - α)).coeff k = 0) ∧
      (∃ (M0 M1 : ℤ) (c : ℤ → F),
        α = ∑ k ∈ Finset.Icc M0 M1, algebraMap F (QfFuncField F) (c k) * ((affYK F)⁻¹) ^ k)) :
    ∀ f : (QfFuncField F)ˣ, V.val f = (e : ℤ) * ordAt (Place.inf p) f := by
  let t : QfFuncField F := (affYK F)⁻¹
  have ht : t ≠ 0 := inv_ne_zero hY
  have ht_val : V.val (Units.mk0 t ht) = (e : ℤ) := by
    have hu : Units.mk0 t ht = (Units.mk0 (affYK F) hY)⁻¹ := by ext; rfl
    rw [hu, V.val_inv, hY_val]; ring
  have hinf_t : infEmb F p t = laurentT F := by
    change infEmb F p (affYK F)⁻¹ = laurentT F
    have hY_emb : infEmb F p (affYK F) = laurentTInv F := by
      change infEmb F p (affToFuncField F (AdjoinRoot.of (qfPolyY F) Polynomial.X)) = _
      rw [affToFuncField_of, infEmb_of, ratFuncToLaurent_algebraMap]
      simp [polyToLaurentInfty]
    rw [map_inv₀, hY_emb, laurentTInv_eq_inv, inv_inv]
  have hinf_t_zpow : ∀ k : ℤ, infEmb F p (t ^ k) = HahnSeries.single k (1 : F) := fun k => by
    rw [map_zpow₀, hinf_t]
    induction k with
    | zero => simp [HahnSeries.single_zero_one]
    | succ n ih =>
      rw [zpow_add_one₀ (laurentT_ne_zero F), ih, laurentT, HahnSeries.single_mul_single, one_mul]
    | pred n ih =>
      rw [zpow_sub_one₀ (laurentT_ne_zero F), ih, ← laurentTInv_eq_inv, laurentTInv,
        HahnSeries.single_mul_single, one_mul, sub_eq_add_neg]
  -- Value of a finite Laurent polynomial `∑ k ∈ Icc A B, c_k * t^k` equals `e * (infEmb p _).order`!
  have hlaurent_val : ∀ (A B : ℤ) (c : ℤ → F),
      let L := ∑ k ∈ Finset.Icc A B, algebraMap F (QfFuncField F) (c k) * t ^ k
      ∀ hL : L ≠ 0, V.val (Units.mk0 L hL) = (e : ℤ) * (infEmb F p L).order := by
    intro A B c L hL
    have hL_emb : infEmb F p L = ∑ k ∈ Finset.Icc A B, HahnSeries.single k (c k) := by
      simp only [L, map_sum, map_mul, hinf_t_zpow]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmap : infEmb F p (algebraMap F (QfFuncField F) (c k)) = HahnSeries.C (c k) := by
        change infEmb F p (AdjoinRoot.of (qfPolyY_ratFunc F) (algebraMap F (RatFunc F) (c k))) = _
        rw [infEmb_of]
        change ratFuncToLaurent F (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C (c k))) = _
        rw [ratFuncToLaurent_algebraMap]; simp [polyToLaurentInfty]
      rw [hmap, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    have hL_coeff : ∀ j : ℤ, (infEmb F p L).coeff j = if j ∈ Finset.Icc A B then c j else 0 := by
      intro j
      rw [hL_emb, HahnSeries.coeff_sum]
      by_cases hj : j ∈ Finset.Icc A B
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; rw [HahnSeries.coeff_single_of_ne (Ne.symm hkj)]
        · intro h; exact absurd hj h
      · simp only [hj, ↓reduceIte]
        exact Finset.sum_eq_zero fun k hk => HahnSeries.coeff_single_of_ne (fun h => hj (h ▸ hk))
    set m : ℤ := (infEmb F p L).order
    have hL_emb_ne : infEmb F p L ≠ 0 := fun h0 => hL (infEmb_injective F p (by rwa [map_zero]))
    have hcm_ne : (infEmb F p L).coeff m ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hL_emb_ne
    have hm_mem : m ∈ Finset.Icc A B := by
      by_contra hnot; rw [hL_coeff m, ite_eq_right_iff.mpr (fun h => absurd h hnot)] at hcm_ne; exact hcm_ne rfl
    have hcmF_ne : c m ≠ 0 := by rwa [hL_coeff m, ite_eq_left_iff.mpr (fun h => absurd hm_mem h)] at hcm_ne
    have hcmK_ne : algebraMap F (QfFuncField F) (c m) * t ^ m ≠ 0 :=
      mul_ne_zero (fun h0 => hcmF_ne ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero])))
        (zpow_ne_zero m ht)
    have hcm_val : V.val (Units.mk0 (algebraMap F (QfFuncField F) (c m) * t ^ m) hcmK_ne) = (e : ℤ) * m := by
      have hcK : algebraMap F (QfFuncField F) (c m) ≠ 0 :=
        fun h0 => hcmF_ne ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))
      have hu : Units.mk0 (algebraMap F (QfFuncField F) (c m) * t ^ m) hcmK_ne =
          Units.mk0 (algebraMap F (QfFuncField F) (c m)) hcK * (Units.mk0 t ht) ^ m := by ext; simp
      rw [hu, V.val_mul, V.val_zpow, V.trivial_base (c m) _, zero_add, ht_val]
      ring
    have hsplit : L = algebraMap F (QfFuncField F) (c m) * t ^ m +
        ∑ k ∈ (Finset.Icc A B).erase m, algebraMap F (QfFuncField F) (c k) * t ^ k :=
      (Finset.add_sum_erase _ _ hm_mem).symm
    set tail := ∑ k ∈ (Finset.Icc A B).erase m, algebraMap F (QfFuncField F) (c k) * t ^ k
    have htail_ge : ∀ htail : tail ≠ 0, (e : ℤ) * (m + 1) ≤ V.val (Units.mk0 tail htail) := fun htail => by
      refine V.val_sum_ge ((Finset.Icc A B).erase m) _ ((e : ℤ) * (m + 1)) (fun k hk htk => ?_) htail
      have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
      have hk_mem : k ∈ Finset.Icc A B := (Finset.mem_erase.mp hk).2
      have hck_ne : c k ≠ 0 := fun h0 => htk (by rw [h0, map_zero, zero_mul])
      have hlt : ¬ (k < m) := fun hkl => by
        have h0 : (infEmb F p L).coeff k = 0 := HahnSeries.coeff_eq_zero_of_lt_order hkl
        rw [hL_coeff k, ite_eq_left_iff.mpr (fun h => absurd hk_mem h)] at h0; exact hck_ne h0
      have hk_ge : m + 1 ≤ k := by omega
      have hcK : algebraMap F (QfFuncField F) (c k) ≠ 0 :=
        fun h0 => hck_ne ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))
      have hu : Units.mk0 (algebraMap F (QfFuncField F) (c k) * t ^ k) htk =
          Units.mk0 (algebraMap F (QfFuncField F) (c k)) hcK * (Units.mk0 t ht) ^ k := by ext; simp
      rw [hu, V.val_mul, V.val_zpow, V.trivial_base (c k) _, zero_add, ht_val]
      nlinarith
    by_cases htail0 : tail = 0
    · have hLeq : L = algebraMap F (QfFuncField F) (c m) * t ^ m := by rw [hsplit, htail0, add_zero]
      have hu : Units.mk0 L hL = Units.mk0 (algebraMap F (QfFuncField F) (c m) * t ^ m) hcmK_ne :=
        Units.ext hLeq
      rw [hu, hcm_val]
    · obtain ⟨hne, hv⟩ := V.val_add_eq_left_of_lt hcmK_ne htail0 (by have := htail_ge htail0; nlinarith)
      have hu : Units.mk0 L hL = Units.mk0 _ hne := Units.ext hsplit
      rw [hu, hv, hcm_val]
  -- Product of two finite Laurent polynomials is a finite Laurent polynomial, and any `p(Y)` is too!
  have hpoly_laurent : ∀ q : Polynomial F,
      ∃ (A B : ℤ) (c : ℤ → F),
        algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) q) =
          ∑ k ∈ Finset.Icc A B, algebraMap F (QfFuncField F) (c k) * t ^ k := by
    intro q
    refine ⟨-(q.natDegree : ℤ), 0, fun k => if k ≤ 0 then q.coeff (-k).toNat else 0, ?_⟩
    have hev : algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) q) =
        Polynomial.eval₂ (algebraMap F (QfFuncField F)) (affYK F) q := by
      induction q using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 => simp only [map_add, Polynomial.eval₂_add, ih1, ih2]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
        congr 1; exact (IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F) c).symm
    rw [hev, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_bij (fun (i : ℕ) _ => -(i : ℤ)) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i1 _ i2 _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      refine ⟨(-k).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      have hle : -(i : ℤ) ≤ 0 := by omega
      simp only [hle, ↓reduceIte, neg_neg, Int.toNat_natCast]
      congr 1
      rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]
  have hadd_laurent : ∀ {x1 x2 : QfFuncField F},
      (∃ (A1 B1 : ℤ) (c1 : ℤ → F), x1 = ∑ k ∈ Finset.Icc A1 B1, algebraMap F (QfFuncField F) (c1 k) * t ^ k) →
      (∃ (A2 B2 : ℤ) (c2 : ℤ → F), x2 = ∑ k ∈ Finset.Icc A2 B2, algebraMap F (QfFuncField F) (c2 k) * t ^ k) →
      ∃ (A B : ℤ) (c : ℤ → F), x1 + x2 = ∑ k ∈ Finset.Icc A B, algebraMap F (QfFuncField F) (c k) * t ^ k :=
    fun h1 h2 => laurent_add_abs h1 h2
  have hmul_laurent : ∀ {x1 x2 : QfFuncField F},
      (∃ (A1 B1 : ℤ) (c1 : ℤ → F), x1 = ∑ k ∈ Finset.Icc A1 B1, algebraMap F (QfFuncField F) (c1 k) * t ^ k) →
      (∃ (A2 B2 : ℤ) (c2 : ℤ → F), x2 = ∑ k ∈ Finset.Icc A2 B2, algebraMap F (QfFuncField F) (c2 k) * t ^ k) →
      ∃ (A B : ℤ) (c : ℤ → F), x1 * x2 = ∑ k ∈ Finset.Icc A B, algebraMap F (QfFuncField F) (c k) * t ^ k :=
    fun h1 h2 => laurent_mul_abs ht h1 h2
  -- Now prove `V.val (algebraMap a) = e * ordAt (Place.inf p) (algebraMap a)` for every nonzero `a ∈ QfAffRing F`!
  have haff_eq : ∀ (a : QfAffRing F) (ha : a ≠ 0),
      let haK : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0 :=
        fun h0 => ha (affToFuncField_injective F (by rwa [map_zero]))
      V.val (Units.mk0 _ haK) = (e : ℤ) * ordAt (Place.inf p) (Units.mk0 _ haK) := by
    intro a ha haK
    let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
    have hdimA : pbA.dim = 3 := by simp [pbA, qfPolyY_natDegree]
    let p0 := pbA.basis.repr a ⟨0, by omega⟩
    let p1 := pbA.basis.repr a ⟨1, by omega⟩
    let p2 := pbA.basis.repr a ⟨2, by omega⟩
    have ha_repr : a = AdjoinRoot.of (qfPolyY F) p0 + AdjoinRoot.of (qfPolyY F) p1 * affX F +
        AdjoinRoot.of (qfPolyY F) p2 * (affX F) ^ 2 := by
      have hsum := (pbA.basis.sum_repr a).symm
      have h3 : (∑ i : Fin pbA.dim, pbA.basis.repr a i • pbA.basis i) =
          ∑ i : Fin 3, pbA.basis.repr a ⟨i.1, by omega⟩ • pbA.basis ⟨i.1, by omega⟩ :=
        Finset.sum_equiv (finCongr hdimA) (fun _ => by simp) (fun _ _ => rfl)
      rw [h3, Fin.sum_univ_three] at hsum
      have hgen : pbA.gen = affX F := AdjoinRoot.powerBasis'_gen (qfPolyY_monic F)
      simpa [p0, p1, p2, pbA.basis_eq_pow, Algebra.smul_def, hgen] using hsum
    set q0 := algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) p0)
    set q1 := algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) p1)
    set q2 := algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) p2)
    have haK_eq : algebraMap (QfAffRing F) (QfFuncField F) a =
        q0 + q1 * affXK F + q2 * (affXK F) ^ 2 := by
      conv_lhs => rw [ha_repr]
      simp only [map_add, map_mul, map_pow]; rfl
    set m : ℤ := (infEmb F p (algebraMap (QfAffRing F) (QfFuncField F) a)).order
    let D : ℕ := max p0.natDegree (max p1.natDegree p2.natDegree)
    let N : ℕ := (max 0 m).toNat + D + 10
    obtain ⟨α, hα_val, hα_emb, hα_laur⟩ := happrox N
    -- Bound valuations and Laurent orders of `q1`, `q2`, `affXK`, `α`!
    have hq_val_ge : ∀ (q : Polynomial F)
        (h : algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) q) ≠ 0),
        -(q.natDegree : ℤ) * (e : ℤ) ≤ V.val (Units.mk0 _ h) := by
      intro q h
      rcases hpoly_laurent q with ⟨A, B, c, hqL⟩
      have h1 := hlaurent_val A B c (hqL ▸ h)
      have hu : Units.mk0 _ (hqL ▸ h) = Units.mk0 _ h := Units.ext hqL.symm
      rw [hu] at h1
      have hq0 : q ≠ 0 := fun h0 => h (by rw [h0, map_zero, map_zero])
      have hq_emb : (infEmb F p (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) q))).order =
          -(q.natDegree : ℤ) := by
        change (infEmb F p (affToFuncField F (AdjoinRoot.of (qfPolyY F) q))).order = _
        rw [affToFuncField_of, infEmb_of, ratFuncToLaurent_algebraMap, polyToLaurentInfty_order F hq0]
      rw [h1, ← hqL, hq_emb]; ring_nf; exact le_rfl
    have hq_ord_ge : ∀ (q : Polynomial F) (j : ℤ), j < -(q.natDegree : ℤ) →
        (infEmb F p (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) q))).coeff j = 0 := by
      intro q j hj
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hq_emb : (infEmb F p (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) q))).order =
            -(q.natDegree : ℤ) := by
          change (infEmb F p (affToFuncField F (AdjoinRoot.of (qfPolyY F) q))).order = _
          rw [affToFuncField_of, infEmb_of, ratFuncToLaurent_algebraMap, polyToLaurentInfty_order F hq0]
        exact HahnSeries.coeff_eq_zero_of_lt_order (by rwa [hq_emb])
    -- `hX_val_ge` passed as hypothesis!
    have hα_val_ge : ∀ hα : α ≠ 0, -2 * (e : ℤ) ≤ V.val (Units.mk0 α hα) := fun hα => by
      by_cases hdiff : affXK F - α = 0
      · have hEq : α = affXK F := (sub_eq_zero.mp hdiff).symm
        have hu : Units.mk0 α hα = Units.mk0 (affXK F) (affXK_ne_zero F) := Units.ext hEq
        rw [hu]; exact hX_val_ge
      · have h1 := hα_val hdiff
        have hsub : affXK F - (affXK F - α) ≠ 0 := by rwa [sub_sub_cancel]
        have h2 := V.val_sub_ge (affXK_ne_zero F) hdiff hsub
        have hu : Units.mk0 (affXK F - (affXK F - α)) hsub = Units.mk0 α hα := Units.ext (by ring)
        rw [hu] at h2
        have hN2 : -2 * (e : ℤ) ≤ ((N : ℤ) - 2) * (e : ℤ) := by dsimp [N]; nlinarith
        omega
    have hX_emb_ord : ∀ j : ℤ, j < -2 → (infEmb F p (affXK F)).coeff j = 0 := fun j hj => by
      have hmap : infEmb F p (affXK F) = infAlpha F p := by
        change infEmb F p (affToFuncField F (AdjoinRoot.root (qfPolyY F))) = _
        rw [affToFuncField_root, infEmb_root]
      rw [hmap]
      have hord : -2 ≤ (infAlpha F p).order := by
        cases p <;> simp [infAlpha_order_P0, infAlpha_order_P1, infAlpha_order_P2]
      exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hj hord)
    have hα_emb_ord : ∀ j : ℤ, j < -2 → (infEmb F p α).coeff j = 0 := fun j hj => by
      have h1 := hα_emb j (by dsimp [N]; omega)
      rw [map_sub, HahnSeries.coeff_sub, hX_emb_ord j hj, zero_sub, neg_eq_zero] at h1
      exact h1
    set L := q0 + q1 * α + q2 * α ^ 2
    have hL_laur : ∃ (A B : ℤ) (c : ℤ → F), L = ∑ k ∈ Finset.Icc A B, algebraMap F (QfFuncField F) (c k) * t ^ k :=
      hadd_laurent (hadd_laurent (hpoly_laurent p0) (hmul_laurent (hpoly_laurent p1) hα_laur))
        (hmul_laurent (hpoly_laurent p2) (by rw [sq]; exact hmul_laurent hα_laur hα_laur))
    -- Bound `a - L = (affXK - α) * (q1 + q2 * (affXK + α))` in BOTH `V.val` AND `infEmb F p`!
    have hdiff_eq : algebraMap (QfAffRing F) (QfFuncField F) a - L =
        (affXK F - α) * (q1 + q2 * (affXK F + α)) := by
      rw [haK_eq]; dsimp only [L]; ring
    have hdiff_val : ∀ hd : algebraMap (QfAffRing F) (QfFuncField F) a - L ≠ 0,
        (m + 1) * (e : ℤ) ≤ V.val (Units.mk0 _ hd) := fun hd => by
      have hd' : (affXK F - α) * (q1 + q2 * (affXK F + α)) ≠ 0 := hdiff_eq ▸ hd
      have h1 : affXK F - α ≠ 0 := fun h0 => hd' (by rw [h0, zero_mul])
      have h2 : q1 + q2 * (affXK F + α) ≠ 0 := fun h0 => hd' (by rw [h0, mul_zero])
      have hu : Units.mk0 _ hd = Units.mk0 (affXK F - α) h1 * Units.mk0 (q1 + q2 * (affXK F + α)) h2 := Units.ext hdiff_eq
      rw [hu, V.val_mul]
      have hv1 := hα_val h1
      have hv2 : (-(D : ℤ) - 2) * (e : ℤ) ≤ V.val (Units.mk0 (q1 + q2 * (affXK F + α)) h2) := by
        have hq1_ge : ∀ h : q1 ≠ 0, (-(D : ℤ) - 2) * (e : ℤ) ≤ V.val (Units.mk0 q1 h) := fun h => by
          have := hq_val_ge p1 h
          have hD : p1.natDegree ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
          nlinarith
        have hq2_ge : ∀ h : q2 * (affXK F + α) ≠ 0, (-(D : ℤ) - 2) * (e : ℤ) ≤ V.val (Units.mk0 _ h) := fun h => by
          have hq20 : q2 ≠ 0 := fun h0 => h (by rw [h0, zero_mul])
          have hXa0 : affXK F + α ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
          have hu' : Units.mk0 _ h = Units.mk0 q2 hq20 * Units.mk0 (affXK F + α) hXa0 := by ext; rfl
          rw [hu', V.val_mul]
          have h_q2 := hq_val_ge p2 hq20
          have h_Xa : -2 * (e : ℤ) ≤ V.val (Units.mk0 (affXK F + α) hXa0) := by
            by_cases hα0 : α = 0
            · simp only [hα0, add_zero] at hXa0 ⊢; exact hX_val_ge
            · exact le_trans (le_min hX_val_ge (hα_val_ge hα0)) (V.ultrametric (affXK_ne_zero F) hα0 hXa0)
          have hD : p2.natDegree ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
          nlinarith
        by_cases hq10 : q1 = 0
        · simp only [hq10, zero_add] at h2 ⊢; exact hq2_ge h2
        · by_cases hq20 : q2 * (affXK F + α) = 0
          · simp only [hq20, add_zero] at h2 ⊢; exact hq1_ge hq10
          · exact le_trans (le_min (hq1_ge hq10) (hq2_ge hq20)) (V.ultrametric hq10 hq20 h2)
      have hmN : m + (D : ℤ) + 5 ≤ (N : ℤ) := by dsimp [N]; omega
      have hN_big : (m + 1) * (e : ℤ) ≤ ((N : ℤ) - 2) * (e : ℤ) + (-(D : ℤ) - 2) * (e : ℤ) := by nlinarith
      omega
    have hdiff_emb : ∀ j ≤ m, (infEmb F p (algebraMap (QfAffRing F) (QfFuncField F) a - L)).coeff j = 0 := by
      intro j hj
      rw [hdiff_eq, map_mul, HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' : x.1 + x.2 = j := (Finset.mem_antidiagonal.mp hx).2.2
      by_cases hx1 : x.1 < (N : ℤ) - 2
      · rw [hα_emb x.1 hx1, zero_mul]
      · have hx2 : x.2 < -(D : ℤ) - 2 := by dsimp [N] at hx1; omega
        have hfac0 : (infEmb F p (q1 + q2 * (affXK F + α))).coeff x.2 = 0 := by
          rw [map_add, HahnSeries.coeff_add, hq_ord_ge p1 x.2 (by
            have hD : p1.natDegree ≤ D := le_trans (le_max_left _ _) (le_max_right _ _); omega),
            zero_add, map_mul, HahnSeries.coeff_mul]
          refine Finset.sum_eq_zero fun y hy => ?_
          have hy' : y.1 + y.2 = x.2 := (Finset.mem_antidiagonal.mp hy).2.2
          by_cases hy1 : y.1 < -(p2.natDegree : ℤ)
          · rw [hq_ord_ge p2 y.1 hy1, zero_mul]
          · have hy2 : y.2 < -2 := by
              have hD : p2.natDegree ≤ D := le_trans (le_max_right _ _) (le_max_right _ _); omega
            rw [map_add, HahnSeries.coeff_add, hX_emb_ord y.2 hy2, hα_emb_ord y.2 hy2, add_zero, mul_zero]
        rw [hfac0, mul_zero]
    -- Therefore `infEmb p L` has the EXACT SAME order `m` as `infEmb p a`!
    have hL_ord : (infEmb F p L).order = m := by
      refine laurent_order_eq ?_ ?_
      · have h0 := hdiff_emb m le_rfl
        rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero] at h0
        rw [← h0]
        exact HahnSeries.coeff_order_eq_zero.not.mpr (fun h => haK (infEmb_injective F p (by rwa [map_zero])))
      · intro j hj
        have h0 := hdiff_emb j (le_of_lt hj)
        rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero] at h0
        rw [← h0]
        exact HahnSeries.coeff_eq_zero_of_lt_order hj
    have hL_ne : L ≠ 0 := by
      intro h0; rw [h0, map_zero, HahnSeries.order_zero] at hL_ord
      have h0' := hdiff_emb m le_rfl
      rw [h0, sub_zero] at h0'
      exact HahnSeries.coeff_order_eq_zero.not.mpr (fun h => haK (infEmb_injective F p (by rwa [map_zero]))) h0'
    rcases hL_laur with ⟨A, B, c, hL_eq⟩
    have hL_val : V.val (Units.mk0 L hL_ne) = (e : ℤ) * m := by
      have h1 := hlaurent_val A B c (hL_eq ▸ hL_ne)
      have hu : Units.mk0 _ (hL_eq ▸ hL_ne) = Units.mk0 L hL_ne := Units.ext hL_eq.symm
      rw [hu, ← hL_eq, hL_ord] at h1
      exact h1
    by_cases hd0 : algebraMap (QfAffRing F) (QfFuncField F) a - L = 0
    · have hEq := sub_eq_zero.mp hd0
      have hu : Units.mk0 _ haK = Units.mk0 L hL_ne := Units.ext hEq
      rw [hu, hL_val]; dsimp only [ordAt, Units.val_mk0]; rw [hL_ord]
    · obtain ⟨hne, hv⟩ := V.val_add_eq_left_of_lt hL_ne hd0 (by have := hdiff_val hd0; nlinarith)
      have hEq : algebraMap (QfAffRing F) (QfFuncField F) a = L + (algebraMap (QfAffRing F) (QfFuncField F) a - L) := by ring
      have hu : Units.mk0 _ haK = Units.mk0 _ hne := Units.ext hEq
      rw [hu, hv, hL_val]; dsimp only [ordAt, Units.val_mk0]; rw [← hEq]
  intro f
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := QfAffRing F) f.val
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := fun h0 => f.ne_zero (by rw [← hab, h0, map_zero, zero_div])
  have haK : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0 :=
    fun h0 => ha0 (affToFuncField_injective F (by rwa [map_zero]))
  have hbK : algebraMap (QfAffRing F) (QfFuncField F) b ≠ 0 :=
    fun h0 => hb0 (affToFuncField_injective F (by rwa [map_zero]))
  have hf_eq : f = Units.mk0 _ haK / Units.mk0 _ hbK := by ext; exact hab.symm
  rw [hf_eq, V.val_div, ordAt_div, haff_eq a ha0, haff_eq b hb0]; ring

/-- Newton polygon trichotomy at infinity: if `V.val (affYK F) = -e < 0`, then
`V.val (affXK F) ∈ {-2e, +e, -e}`. -/
private lemma inf_slope_trichotomy {F : Type*} [Field F]
    (V : QfValuation F) {hY : affYK F ≠ 0} {e : ℕ} (he_pos : 0 < e)
    (hY_val : V.val (Units.mk0 (affYK F) hY) = -(e : ℤ)) :
    V.val (Units.mk0 (affXK F) (affXK_ne_zero F)) = -2 * (e : ℤ) ∨
      V.val (Units.mk0 (affXK F) (affXK_ne_zero F)) = (e : ℤ) ∨
      V.val (Units.mk0 (affXK F) (affXK_ne_zero F)) = -(e : ℤ) := by
  -- Newton polygon of `X^3 + (-Y^2 - 3)*X^2 + (Y^3 + 2Y + 1)*X + (Y^2 - 3Y + 1) = 0`:
  set r : ℤ := V.val (Units.mk0 (affXK F) (affXK_ne_zero F))
  have hc2_val : ∃ h : -((affYK F) ^ 2) - 3 ≠ 0, V.val (Units.mk0 _ h) = -2 * (e : ℤ) := by
    have h1 : -((affYK F) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hY)
    have h1_val : V.val (Units.mk0 _ h1) = -2 * (e : ℤ) := by
      have hu : Units.mk0 (-((affYK F) ^ 2)) h1 = -((Units.mk0 (affYK F) hY) ^ 2) := by ext; rfl
      rw [hu, V.val_neg, V.val_pow, hY_val]; ring
    by_cases h3 : (-3 : QfFuncField F) = 0
    · have heq : -((affYK F) ^ 2) - 3 = -((affYK F) ^ 2) := by linear_combination h3
      refine ⟨heq.symm ▸ h1, ?_⟩
      have hu : Units.mk0 (-((affYK F) ^ 2) - 3) (heq.symm ▸ h1) = Units.mk0 _ h1 := Units.ext heq
      rw [hu, h1_val]
    · have h3_val : V.val (Units.mk0 (-3 : QfFuncField F) h3) = 0 := by
        have hm : algebraMap F (QfFuncField F) (-3 : F) = (-3 : QfFuncField F) := by simp [map_neg, map_ofNat]
        have hu : Units.mk0 (-3 : QfFuncField F) h3 = Units.mk0 (algebraMap F (QfFuncField F) (-3 : F)) (hm.symm ▸ h3) :=
          Units.ext hm.symm
        rw [hu, V.trivial_base (-3) _]
      obtain ⟨hne, hv⟩ := V.val_add_eq_left_of_lt h1 h3 (by omega)
      refine ⟨by rwa [sub_eq_add_neg], ?_⟩
      have hu : Units.mk0 (-affYK F ^ 2 - 3) (by rwa [sub_eq_add_neg]) = Units.mk0 (-affYK F ^ 2 + -3) hne :=
        Units.ext (sub_eq_add_neg _ _)
      rw [hu, hv, h1_val]
  have hc1_val : ∃ h : (affYK F) ^ 3 + 2 * affYK F + 1 ≠ 0, V.val (Units.mk0 _ h) = -3 * (e : ℤ) := by
    have hY3 : (affYK F) ^ 3 ≠ 0 := pow_ne_zero 3 hY
    have hY3_v : V.val (Units.mk0 _ hY3) = -3 * (e : ℤ) := by
      have hu : Units.mk0 ((affYK F) ^ 3) hY3 = (Units.mk0 (affYK F) hY) ^ 3 := by ext; rfl
      rw [hu, V.val_pow, hY_val]; ring
    have hrest_ge : ∀ h : 2 * affYK F + 1 ≠ 0, -(e : ℤ) ≤ V.val (Units.mk0 _ h) := fun h => by
      have h1_v : V.val (Units.mk0 (1 : QfFuncField F) one_ne_zero) = 0 := by
        have hu : Units.mk0 (1 : QfFuncField F) one_ne_zero = 1 := by ext; rfl
        rw [hu, V.val_one]
      by_cases h2 : (2 : QfFuncField F) * affYK F = 0
      · simp only [h2, zero_add] at h ⊢; rw [h1_v]; omega
      · have h2_v : V.val (Units.mk0 _ h2) = -(e : ℤ) := by
          have h20 : (2 : QfFuncField F) ≠ 0 := fun h0 => h2 (by rw [h0, zero_mul])
          have hm : algebraMap F (QfFuncField F) (2 : F) = (2 : QfFuncField F) := by simp [map_ofNat]
          have hu : Units.mk0 (2 * affYK F) h2 =
              Units.mk0 (algebraMap F (QfFuncField F) (2 : F)) (hm.symm ▸ h20) * Units.mk0 (affYK F) hY := by
            ext; simp [hm]
          rw [hu, V.val_mul, V.trivial_base 2 _, zero_add, hY_val]
        exact le_trans (le_min (by omega) (by omega)) (V.ultrametric h2 one_ne_zero h)
    by_cases hr0 : 2 * affYK F + 1 = 0
    · have heq : affYK F ^ 3 + 2 * affYK F + 1 = affYK F ^ 3 := by linear_combination hr0
      refine ⟨heq.symm ▸ hY3, ?_⟩
      have hu : Units.mk0 (affYK F ^ 3 + 2 * affYK F + 1) (heq.symm ▸ hY3) =
          Units.mk0 (affYK F ^ 3) hY3 := Units.ext heq
      rw [hu, hY3_v]
    · obtain ⟨hne, hv⟩ := V.val_add_eq_left_of_lt hY3 hr0 (by have := hrest_ge hr0; omega)
      refine ⟨by rwa [add_assoc], ?_⟩
      have hu : Units.mk0 (affYK F ^ 3 + 2 * affYK F + 1) (by rwa [add_assoc]) = Units.mk0 _ hne :=
        Units.ext (add_assoc _ _ _)
      rw [hu, hv, hY3_v]
  have hc0_val : ∃ h : (affYK F) ^ 2 - 3 * affYK F + 1 ≠ 0, V.val (Units.mk0 _ h) = -2 * (e : ℤ) := by
    have hY2 : (affYK F) ^ 2 ≠ 0 := pow_ne_zero 2 hY
    have hY2_v : V.val (Units.mk0 _ hY2) = -2 * (e : ℤ) := by
      have hu : Units.mk0 ((affYK F) ^ 2) hY2 = (Units.mk0 (affYK F) hY) ^ 2 := by ext; rfl
      rw [hu, V.val_pow, hY_val]; ring
    have hrest_ge : ∀ h : -3 * affYK F + 1 ≠ 0, -(e : ℤ) ≤ V.val (Units.mk0 _ h) := fun h => by
      have h1_v : V.val (Units.mk0 (1 : QfFuncField F) one_ne_zero) = 0 := by
        have hu : Units.mk0 (1 : QfFuncField F) one_ne_zero = 1 := by ext; rfl
        rw [hu, V.val_one]
      by_cases h3 : (-3 : QfFuncField F) * affYK F = 0
      · simp only [h3, zero_add] at h ⊢; rw [h1_v]; omega
      · have h3_v : V.val (Units.mk0 _ h3) = -(e : ℤ) := by
          have h30 : (-3 : QfFuncField F) ≠ 0 := fun h0 => h3 (by rw [h0, zero_mul])
          have hm : algebraMap F (QfFuncField F) (-3 : F) = (-3 : QfFuncField F) := by simp [map_neg, map_ofNat]
          have hu : Units.mk0 (-3 * affYK F) h3 =
              Units.mk0 (algebraMap F (QfFuncField F) (-3 : F)) (hm.symm ▸ h30) * Units.mk0 (affYK F) hY := by
            ext; simp [hm]
          rw [hu, V.val_mul, V.trivial_base (-3) _, zero_add, hY_val]
        exact le_trans (le_min (by omega) (by omega)) (V.ultrametric h3 one_ne_zero h)
    by_cases hr0 : -3 * affYK F + 1 = 0
    · have heq : affYK F ^ 2 - 3 * affYK F + 1 = affYK F ^ 2 := by linear_combination hr0
      refine ⟨heq.symm ▸ hY2, ?_⟩
      have hu : Units.mk0 (affYK F ^ 2 - 3 * affYK F + 1) (heq.symm ▸ hY2) = Units.mk0 (affYK F ^ 2) hY2 :=
        Units.ext heq
      rw [hu, hY2_v]
    · obtain ⟨hne, hv⟩ := V.val_add_eq_left_of_lt hY2 hr0 (by have := hrest_ge hr0; omega)
      have heq : affYK F ^ 2 - 3 * affYK F + 1 = affYK F ^ 2 + (-3 * affYK F + 1) := by ring
      refine ⟨heq.symm ▸ hne, ?_⟩
      have hu : Units.mk0 (affYK F ^ 2 - 3 * affYK F + 1) (heq.symm ▸ hne) = Units.mk0 _ hne := Units.ext heq
      rw [hu, hv, hY2_v]
  rcases hc2_val with ⟨hC2, hC2_v⟩
  rcases hc1_val with ⟨hC1, hC1_v⟩
  rcases hc0_val with ⟨hC0, hC0_v⟩
  set t3 := (affXK F) ^ 3
  set t2 := (-(affYK F) ^ 2 - 3) * (affXK F) ^ 2
  set t1 := ((affYK F) ^ 3 + 2 * affYK F + 1) * affXK F
  set t0 := (affYK F) ^ 2 - 3 * affYK F + 1
  have ht3 : t3 ≠ 0 := pow_ne_zero 3 (affXK_ne_zero F)
  have ht2 : t2 ≠ 0 := mul_ne_zero hC2 (pow_ne_zero 2 (affXK_ne_zero F))
  have ht1 : t1 ≠ 0 := mul_ne_zero hC1 (affXK_ne_zero F)
  have ht0 : t0 ≠ 0 := hC0
  have hv3 : V.val (Units.mk0 t3 ht3) = 3 * r := by
    have hu : Units.mk0 t3 ht3 = (Units.mk0 (affXK F) (affXK_ne_zero F)) ^ 3 := by ext; rfl
    rw [hu, V.val_pow]; dsimp only [r]; ring
  have hv2 : V.val (Units.mk0 t2 ht2) = 2 * r - 2 * (e : ℤ) := by
    have hu : Units.mk0 t2 ht2 = Units.mk0 _ hC2 * (Units.mk0 (affXK F) (affXK_ne_zero F)) ^ 2 := by ext; rfl
    rw [hu, V.val_mul, V.val_pow, hC2_v]; ring
  have hv1 : V.val (Units.mk0 t1 ht1) = r - 3 * (e : ℤ) := by
    have hu : Units.mk0 t1 ht1 = Units.mk0 _ hC1 * Units.mk0 (affXK F) (affXK_ne_zero F) := by ext; rfl
    rw [hu, V.val_mul, hC1_v]; ring
  have hv0 : V.val (Units.mk0 t0 ht0) = -2 * (e : ℤ) := hC0_v
  have hsum0 : t3 + t2 + t1 + t0 = 0 := by
    have hQ := qfPoly_affXK_affYK F; unfold qfPoly at hQ; linear_combination hQ
  -- No term can be strictly smaller than all three other terms!
  have hnot_min : ∀ (a b c d : QfFuncField F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0),
      a + b + c + d = 0 →
      V.val (Units.mk0 a ha) < V.val (Units.mk0 b hb) →
      V.val (Units.mk0 a ha) < V.val (Units.mk0 c hc) →
      V.val (Units.mk0 a ha) < V.val (Units.mk0 d hd) → False := by
    intro a b c d ha hb hc hd h0 h1 h2 h3
    obtain ⟨hab, hvab⟩ := V.val_add_eq_left_of_lt ha hb h1
    obtain ⟨habc, hvabc⟩ := V.val_add_eq_left_of_lt hab hc (by omega)
    obtain ⟨habcd, _⟩ := V.val_add_eq_left_of_lt habc hd (by omega)
    exact habcd h0
  have hslope : r = -2 * (e : ℤ) ∨ r = (e : ℤ) ∨ r = -(e : ℤ) := by
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hr2, hr1, hrm1⟩
    by_cases hlt1 : r < -2 * (e : ℤ)
    · exact hnot_min t3 t2 t1 t0 ht3 ht2 ht1 ht0 hsum0 (by omega) (by omega) (by omega)
    · by_cases hlt2 : r < -(e : ℤ)
      · exact hnot_min t2 t3 t1 t0 ht2 ht3 ht1 ht0 (by linear_combination hsum0) (by omega) (by omega) (by omega)
      · by_cases hlt3 : r < (e : ℤ)
        · exact hnot_min t1 t3 t2 t0 ht1 ht3 ht2 ht0 (by linear_combination hsum0) (by omega) (by omega) (by omega)
        · exact hnot_min t0 t3 t2 t1 ht0 ht3 ht2 ht1 (by linear_combination hsum0) (by omega) (by omega) (by omega)
  exact hslope

/-- Case 2 of valuation classification: if `V.val (affYK F) < 0`, then `V.val = e • ordAt (Place.inf p)`
for a unique `p : InfPlace` and `e > 0`! -/
private theorem exists_inf_place_of_val {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (V : QfValuation F) {hY : affYK F ≠ 0} (hY_neg : V.val (Units.mk0 (affYK F) hY) < 0) :
    ∃ (p : InfPlace) (e : ℕ), 0 < e ∧
      ∀ f : (QfFuncField F)ˣ, V.val f = (e : ℤ) * ordAt (Place.inf p) f := by
  let t : QfFuncField F := (affYK F)⁻¹
  have ht : t ≠ 0 := inv_ne_zero hY
  let e : ℕ := (-V.val (Units.mk0 (affYK F) hY)).toNat
  have he_pos : 0 < e := by dsimp [e]; omega
  have ht_val : V.val (Units.mk0 t ht) = (e : ℤ) := by
    have hu : Units.mk0 t ht = (Units.mk0 (affYK F) hY)⁻¹ := by ext; rfl
    rw [hu, V.val_inv]; dsimp [e]; omega
  have hY_val : V.val (Units.mk0 (affYK F) hY) = -(e : ℤ) := by dsimp [e]; omega
  have hslope := inf_slope_trichotomy V he_pos hY_val
  set r : ℤ := V.val (Units.mk0 (affXK F) (affXK_ne_zero F))
  have hX_val_ge : -2 * (e : ℤ) ≤ V.val (Units.mk0 (affXK F) (affXK_ne_zero F)) := by
    change -2 * (e : ℤ) ≤ r; rcases hslope with h | h | h <;> omega
  have hfinish := inf_val_of_approx V he_pos hY_val hX_val_ge
  -- Now verify the 3 slopes (`r = -2e → P0`, `r = +e → P1`, `r = -e → P2`) using `hensel_val_sub_trunc_ge`!
  have hinf_t : ∀ p : InfPlace, infEmb F p t = laurentT F := fun p => by
    change infEmb F p (affYK F)⁻¹ = laurentT F
    have hY_emb : infEmb F p (affYK F) = laurentTInv F := by
      change infEmb F p (affToFuncField F (AdjoinRoot.of (qfPolyY F) Polynomial.X)) = _
      rw [affToFuncField_of, infEmb_of, ratFuncToLaurent_algebraMap]; simp [polyToLaurentInfty]
    rw [map_inv₀, hY_emb, laurentTInv_eq_inv, inv_inv]
  have hinf_trunc : ∀ (p : InfPlace) (s : PowerSeries ℤ) (N : ℕ) (k : ℤ),
      k < (N : ℤ) → (infEmb F p (evalTruncPS s N t)).coeff k = (psIntToLaurent F s).coeff k := by
    intro p s N k hk
    simp only [evalTruncPS, map_sum, map_mul, map_pow, map_intCast, hinf_t p, HahnSeries.coeff_sum]
    have hpow : ∀ n : ℕ, (laurentT F) ^ n = HahnSeries.single (n : ℤ) (1 : F) := fun n => by
      induction n with
      | zero => simp [HahnSeries.single_zero_one]
      | succ m ih => rw [pow_succ, ih, laurentT, HahnSeries.single_mul_single, one_mul]; push_cast; rfl
    have hterm : ∀ n : ℕ, ((PowerSeries.coeff (R := ℤ) n s : ℤ) : LaurentSeries F) * (laurentT F) ^ n =
        HahnSeries.single (n : ℤ) ((PowerSeries.coeff (R := ℤ) n s : ℤ) : F) := fun n => by
      have hc : ((PowerSeries.coeff (R := ℤ) n s : ℤ) : LaurentSeries F) =
          HahnSeries.C ((PowerSeries.coeff (R := ℤ) n s : ℤ) : F) := by simp
      simp only [hpow n, hc, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    simp_rw [hterm]
    cases k with
    | negSucc m =>
      rw [psIntToLaurent_coeff_neg F s (by omega)]
      refine Finset.sum_eq_zero fun n _ => HahnSeries.coeff_single_of_ne (by omega)
    | ofNat m =>
      change (∑ n ∈ Finset.range N, (HahnSeries.single (n : ℤ) ((PowerSeries.coeff (R := ℤ) n s : ℤ) : F)).coeff (m : ℤ)) =
        (psIntToLaurent F s).coeff (m : ℤ)
      rw [psIntToLaurent_coeff_ofNat]
      rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hnm; rw [HahnSeries.coeff_single_of_ne (by omega)]
      · intro hnot; have hkm : (m : ℤ) < (N : ℤ) := hk; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hevalTrunc_laur : ∀ (s : PowerSeries ℤ) (N : ℕ),
      ∃ (A B : ℤ) (c : ℤ → F), evalTruncPS s N t = ∑ k ∈ Finset.Icc A B, algebraMap F (QfFuncField F) (c k) * t ^ k := by
    intro s N
    refine ⟨0, (N : ℤ) - 1, fun k => if 0 ≤ k then ((PowerSeries.coeff (R := ℤ) k.toNat s : ℤ) : F) else 0, ?_⟩
    dsimp only [evalTruncPS]
    refine Finset.sum_bij (fun (i : ℕ) _ => (i : ℤ)) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i1 _ i2 _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      have hk0 := hk.1; have hk1 := hk.2
      refine ⟨k.toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      simp [zpow_natCast]
  have hevalTrunc_shift_laur : ∀ (s : PowerSeries ℤ) (N : ℕ) (m : ℤ),
      ∃ (A B : ℤ) (c : ℤ → F), t ^ m * (1 + evalTruncPS s N t) =
        ∑ k ∈ Finset.Icc A B, algebraMap F (QfFuncField F) (c k) * t ^ k := by
    intro s N m
    refine ⟨m, m + (N : ℤ),
      fun k => (if k = m then 1 else 0) +
        (if m ≤ k ∧ k < m + (N : ℤ) then ((PowerSeries.coeff (R := ℤ) (k - m).toNat s : ℤ) : F) else 0), ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    have hsum1 : ∑ k ∈ Finset.Icc m (m + (N : ℤ)),
        algebraMap F (QfFuncField F) (if k = m then 1 else 0) * t ^ k = t ^ m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hnot
    have hsum2 : ∑ k ∈ Finset.Icc m (m + (N : ℤ)),
        algebraMap F (QfFuncField F) (if m ≤ k ∧ k < m + (N : ℤ) then
          ((PowerSeries.coeff (R := ℤ) (k - m).toNat s : ℤ) : F) else 0) * t ^ k =
        t ^ m * evalTruncPS s N t := by
      dsimp only [evalTruncPS]
      rw [Finset.mul_sum]
      symm
      rw [← Finset.sum_subset (show Finset.Ico m (m + (N : ℤ)) ⊆ Finset.Icc m (m + (N : ℤ)) by
        intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega)]
      · refine Finset.sum_bij (fun (i : ℕ) _ => m + (i : ℤ)) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
        · intro i1 _ i2 _ h; omega
        · intro k hk; rw [Finset.mem_Ico] at hk
          refine ⟨(k - m).toNat, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi
          rw [Finset.mem_range] at hi
          have hcond : m ≤ m + (i : ℤ) ∧ m + (i : ℤ) < m + (N : ℤ) := ⟨by omega, by omega⟩
          simp only [hcond, and_self, ↓reduceIte, add_sub_cancel_left, Int.toNat_natCast,
            map_intCast]
          rw [zpow_add₀ ht, zpow_natCast]; ring
      · intro k hk hnot
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_Ico] at hnot
        have hcond : ¬ (m ≤ k ∧ k < m + (N : ℤ)) := fun h => hnot h
        simp [hcond]
    rw [hsum1, hsum2, mul_add, mul_one]
  have hQ := qfPoly_affXK_affYK F
  have htY : t * affYK F = 1 := inv_mul_cancel₀ hY
  have hY_eq : affYK F = t⁻¹ := (inv_inv (affYK F)).symm
  -- Helper to prove `w + A(t) + B(t)*w + C(t)*w^2 + D(t)*w^3 = 0` from `qfPoly`!
  rcases hslope with hr0 | hr1 | hr2
  · -- Slope `-2e`: `P0`, `u := t^2 * X`, `w := u - 1`!
    refine ⟨.P0, e, he_pos, hfinish .P0 ?_⟩
    set u : QfFuncField F := t ^ 2 * affXK F
    set w : QfFuncField F := u - 1
    have hu_ne : u ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht) (affXK_ne_zero F)
    have hu_val : V.val (Units.mk0 u hu_ne) = 0 := by
      have hu : Units.mk0 u hu_ne = (Units.mk0 t ht) ^ 2 * Units.mk0 (affXK F) (affXK_ne_zero F) := by ext; rfl
      rw [hu, V.val_mul, V.val_pow, ht_val]; omega
    have hu_eq : u ^ 3 - (1 + 3 * t ^ 2) * u ^ 2 + (t + 2 * t ^ 3 + t ^ 4) * u + (t ^ 4 - 3 * t ^ 5 + t ^ 6) = 0 := by
      have hmul : t ^ 6 * qfPoly (affXK F) (affYK F) 1 = 0 := by rw [hQ, mul_zero]
      unfold qfPoly at hmul
      dsimp only [u]; field_simp [ht, hY] at hmul ⊢
      rw [hY_eq] at hmul; field_simp [ht] at hmul
      linear_combination hmul
    have hw_ge : ∀ hw0 : w ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 w hw0) := fun hw0 => by
      have hrew : u ^ 2 * w = 3 * t ^ 2 * u ^ 2 - (t + 2 * t ^ 3 + t ^ 4) * u - (t ^ 4 - 3 * t ^ 5 + t ^ 6) := by
        dsimp only [w]; linear_combination hu_eq
      have hterm_t : ∀ (z : ℤ) (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (h : (z : QfFuncField F) * t ^ k * u ^ j ≠ 0),
          (e : ℤ) ≤ V.val (Units.mk0 _ h) := by
        intro z k hk j h
        have hz : (z : QfFuncField F) ≠ 0 := fun h0 => h (by rw [h0, zero_mul, zero_mul])
        have hzF : (z : F) ≠ 0 := fun h0 => hz (by have := congrArg (algebraMap F (QfFuncField F)) h0; simpa using this)
        have hm : algebraMap F (QfFuncField F) (z : F) = (z : QfFuncField F) := by simp
        have h1 : Units.mk0 _ h = Units.mk0 (algebraMap F (QfFuncField F) (z : F)) (hm.symm ▸ hz) *
            (Units.mk0 t ht) ^ k * (Units.mk0 u hu_ne) ^ j := by ext; simp [hm]
        rw [h1, V.val_mul, V.val_mul, V.val_pow, V.val_pow,
          V.trivial_base (z : F) _, ht_val, hu_val]
        nlinarith
      have hsum_terms : u ^ 2 * w =
          ((3 : ℤ) : QfFuncField F) * t ^ 2 * u ^ 2 + ((-1 : ℤ) : QfFuncField F) * t ^ 1 * u ^ 1 +
          ((-2 : ℤ) : QfFuncField F) * t ^ 3 * u ^ 1 + ((-1 : ℤ) : QfFuncField F) * t ^ 4 * u ^ 1 +
          ((-1 : ℤ) : QfFuncField F) * t ^ 4 * u ^ 0 + ((3 : ℤ) : QfFuncField F) * t ^ 5 * u ^ 0 +
          ((-1 : ℤ) : QfFuncField F) * t ^ 6 * u ^ 0 := by
        push_cast; linear_combination hrew
      have hadd_ge : ∀ {x y : QfFuncField F},
          (∀ hx : x ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 x hx)) →
          (∀ hy : y ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 y hy)) →
          ∀ hxy : x + y ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 (x + y) hxy) := fun {x y} hx hy hxy => by
        by_cases hx0 : x = 0
        · subst hx0; simp only [zero_add] at hxy ⊢; exact hy hxy
        · by_cases hy0 : y = 0
          · subst hy0; simp only [add_zero] at hxy ⊢; exact hx hxy
          · exact le_trans (le_min (hx hx0) (hy hy0)) (V.ultrametric hx0 hy0 hxy)
      have hu2w : u ^ 2 * w ≠ 0 := mul_ne_zero (pow_ne_zero 2 hu_ne) hw0
      have hge := hadd_ge (hadd_ge (hadd_ge (hadd_ge (hadd_ge (hadd_ge
        (hterm_t 3 2 (by omega) 2) (hterm_t (-1) 1 (by omega) 1))
        (hterm_t (-2) 3 (by omega) 1)) (hterm_t (-1) 4 (by omega) 1))
        (hterm_t (-1) 4 (by omega) 0)) (hterm_t 3 5 (by omega) 0))
        (hterm_t (-1) 6 (by omega) 0) (hsum_terms ▸ hu2w)
      have hsame : Units.mk0 _ (hsum_terms ▸ hu2w) = (Units.mk0 u hu_ne) ^ 2 * Units.mk0 w hw0 :=
        Units.ext hsum_terms.symm
      rw [hsame, V.val_mul, V.val_pow, hu_val] at hge
      omega
    have hw_poly_eq : w + evalTruncPS (PowerSeries.mk (fun n => match n with | 1 => 1 | 2 => -3 | 3 => 2 | 4 => 2 | 5 => -3 | 6 => 1 | _ => 0)) 7 t
        + evalTruncPS (PowerSeries.mk (fun n => match n with | 1 => 1 | 2 => -6 | 3 => 2 | 4 => 1 | _ => 0)) 7 t * w
        + evalTruncPS (PowerSeries.mk (fun n => match n with | 0 => 2 | 2 => -3 | _ => 0)) 7 t * w ^ 2
        + evalTruncPS (PowerSeries.mk (fun n => match n with | 0 => 1 | _ => 0)) 7 t * w ^ 3 = 0 := by
      simp only [evalTruncPS, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        PowerSeries.coeff_mk, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
      have huw : u - (1 + w) = 0 := by dsimp only [w]; ring
      linear_combination hu_eq - (u ^ 2 + u * (1 + w) + (1 + w) ^ 2 - (1 + 3 * t ^ 2) * (u + (1 + w)) + (t + 2 * t ^ 3 + t ^ 4)) * huw
    intro N
    let cA0' : ℕ → ℤ := fun n => match n with | 1 => 1 | 2 => -3 | 3 => 2 | 4 => 2 | 5 => -3 | 6 => 1 | _ => 0
    let cB0' : ℕ → ℤ := fun n => match n with | 1 => 1 | 2 => -6 | 3 => 2 | 4 => 1 | _ => 0
    let cC0' : ℕ → ℤ := fun n => match n with | 0 => 2 | 2 => -3 | _ => 0
    let cD0' : ℕ → ℤ := fun n => match n with | 0 => 1 | _ => 0
    refine ⟨t ^ (-2 : ℤ) * (1 + evalTruncPS w0Z N t), ?_, ?_, hevalTrunc_shift_laur w0Z N (-2)⟩
    · intro hne
      have hdiff : affXK F - t ^ (-2 : ℤ) * (1 + evalTruncPS w0Z N t) =
          t ^ (-2 : ℤ) * (w - evalTruncPS w0Z N t) := by
        dsimp only [w, u]; rw [zpow_neg, zpow_two]; field_simp [ht]; ring
      have hne' : w - evalTruncPS w0Z N t ≠ 0 := fun h0 => hne (by rw [hdiff, h0, mul_zero])
      have hu_eq' : Units.mk0 (affXK F - t ^ (-2 : ℤ) * (1 + evalTruncPS w0Z N t)) hne =
          (Units.mk0 t ht) ^ (-2 : ℤ) * Units.mk0 (w - evalTruncPS w0Z N t) hne' := by
        ext; simp only [Units.val_mk0, Units.val_mul, Units.val_zpow_eq_zpow_val]; exact hdiff
      rw [hu_eq', V.val_mul, V.val_zpow, ht_val]
      have h1 := hensel_val_sub_trunc_ge V ht he_pos ht_val cA0' cB0' cC0' cD0' rfl rfl 6
        (fun n hn => by match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega | _ + 7 => rfl)
        (fun n hn => by match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega | _ + 7 => rfl)
        (fun n hn => by match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega | _ + 7 => rfl)
        (fun n hn => by match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega | _ + 7 => rfl)
        w hw_ge hw_poly_eq N hne'
      change (N : ℤ) * (e : ℤ) ≤ V.val (Units.mk0 (w - evalTruncPS w0Z N t) hne') at h1; nlinarith
    · intro k hk
      have hX_emb : infEmb F .P0 (affXK F) = infAlpha F .P0 := by
        change infEmb F .P0 (affToFuncField F (AdjoinRoot.root (qfPolyY F))) = _
        rw [affToFuncField_root, infEmb_root]
      rw [map_sub, map_mul, map_add, map_one, hX_emb, map_zpow₀, hinf_t .P0]
      have hpow2 : (laurentT F) ^ (-2 : ℤ) = HahnSeries.single (-2 : ℤ) (1 : F) := by
        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← inv_pow,
          ← laurentTInv_eq_inv, laurentTInv, sq, HahnSeries.single_mul_single, one_mul]; rfl
      rw [hpow2, infAlpha, laurentTInv, sq, HahnSeries.single_mul_single, one_mul,
        show (-1 : ℤ) + (-1 : ℤ) = -2 by rfl, ← mul_sub,
        show (1 + psIntToLaurent F w0Z) - (1 + infEmb F .P0 (evalTruncPS w0Z N t)) =
          psIntToLaurent F w0Z - infEmb F .P0 (evalTruncPS w0Z N t) by ring,
        HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sub,
        hinf_trunc .P0 w0Z N (k - -2) (by omega), sub_self]
  · -- Slope `+e`: `P1`, `w := affXK F` directly (`infAlpha .P1 = psIntToLaurent F w1Z`)!
    refine ⟨.P1, e, he_pos, hfinish .P1 ?_⟩
    set w : QfFuncField F := affXK F
    have hw_ge : ∀ hw0 : w ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 w hw0) := fun hw0 => by
      have hu : Units.mk0 w hw0 = Units.mk0 (affXK F) (affXK_ne_zero F) := Units.ext rfl
      rw [hu]; change (e : ℤ) ≤ r; omega
    have hw_eq : t ^ 3 * w ^ 3 - (t + 3 * t ^ 3) * w ^ 2 + (1 + 2 * t ^ 2 + t ^ 3) * w +
        (t - 3 * t ^ 2 + t ^ 3) = 0 := by
      have hmul : t ^ 3 * qfPoly (affXK F) (affYK F) 1 = 0 := by rw [hQ, mul_zero]
      unfold qfPoly at hmul
      dsimp only [w]; rw [hY_eq] at hmul; field_simp [ht] at hmul
      linear_combination hmul
    have hw_poly_eq : w + evalTruncPS (PowerSeries.mk (fun n => match n with | 1 => 1 | 2 => -3 | 3 => 1 | _ => 0)) 4 t
        + evalTruncPS (PowerSeries.mk (fun n => match n with | 2 => 2 | 3 => 1 | _ => 0)) 4 t * w
        + evalTruncPS (PowerSeries.mk (fun n => match n with | 1 => -1 | 3 => -3 | _ => 0)) 4 t * w ^ 2
        + evalTruncPS (PowerSeries.mk (fun n => match n with | 3 => 1 | _ => 0)) 4 t * w ^ 3 = 0 := by
      simp only [evalTruncPS, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        PowerSeries.coeff_mk, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
      linear_combination hw_eq
    intro N
    let cA1' : ℕ → ℤ := fun n => match n with | 1 => 1 | 2 => -3 | 3 => 1 | _ => 0
    let cB1' : ℕ → ℤ := fun n => match n with | 2 => 2 | 3 => 1 | _ => 0
    let cC1' : ℕ → ℤ := fun n => match n with | 1 => -1 | 3 => -3 | _ => 0
    let cD1' : ℕ → ℤ := fun n => match n with | 3 => 1 | _ => 0
    refine ⟨evalTruncPS w1Z N t, ?_, ?_, hevalTrunc_laur w1Z N⟩
    · intro hne
      have h1 := hensel_val_sub_trunc_ge V ht he_pos ht_val cA1' cB1' cC1' cD1' rfl rfl 3
        (fun n hn => by match n with | 0 | 1 | 2 | 3 => omega | _ + 4 => rfl)
        (fun n hn => by match n with | 0 | 1 | 2 | 3 => omega | _ + 4 => rfl)
        (fun n hn => by match n with | 0 | 1 | 2 | 3 => omega | _ + 4 => rfl)
        (fun n hn => by match n with | 0 | 1 | 2 | 3 => omega | _ + 4 => rfl)
        w hw_ge hw_poly_eq N hne
      change (N : ℤ) * (e : ℤ) ≤ V.val (Units.mk0 (affXK F - evalTruncPS w1Z N t) hne) at h1; nlinarith
    · intro k hk
      have hX_emb : infEmb F .P1 (affXK F) = infAlpha F .P1 := by
        change infEmb F .P1 (affToFuncField F (AdjoinRoot.root (qfPolyY F))) = _
        rw [affToFuncField_root, infEmb_root]
      rw [map_sub, hX_emb, infAlpha, HahnSeries.coeff_sub,
        hinf_trunc .P1 w1Z N k (by omega), sub_self]
  · -- Slope `-e`: `P2`, `u := t * affXK F`, `w := u - 1` (`infAlpha .P2 = t⁻¹ * (1 + w2Z)`)!
    refine ⟨.P2, e, he_pos, hfinish .P2 ?_⟩
    set u : QfFuncField F := t * affXK F
    set w : QfFuncField F := u - 1
    have hu_ne : u ≠ 0 := mul_ne_zero ht (affXK_ne_zero F)
    have hu_val : V.val (Units.mk0 u hu_ne) = 0 := by
      have hu : Units.mk0 u hu_ne = Units.mk0 t ht * Units.mk0 (affXK F) (affXK_ne_zero F) := by ext; rfl
      rw [hu, V.val_mul, ht_val]; omega
    have hu_eq : t * u ^ 3 - (1 + 3 * t ^ 2) * u ^ 2 + (1 + 2 * t ^ 2 + t ^ 3) * u +
        (t ^ 2 - 3 * t ^ 3 + t ^ 4) = 0 := by
      have hmul : t ^ 4 * qfPoly (affXK F) (affYK F) 1 = 0 := by rw [hQ, mul_zero]
      unfold qfPoly at hmul
      dsimp only [u]; rw [hY_eq] at hmul; field_simp [ht] at hmul
      linear_combination hmul
    have hw_ge : ∀ hw0 : w ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 w hw0) := fun hw0 => by
      have hrew : u * w = t * u ^ 3 - 3 * t ^ 2 * u ^ 2 + (2 * t ^ 2 + t ^ 3) * u +
          (t ^ 2 - 3 * t ^ 3 + t ^ 4) := by
        dsimp only [w]; linear_combination -hu_eq
      have hterm_t : ∀ (z : ℤ) (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (h : (z : QfFuncField F) * t ^ k * u ^ j ≠ 0),
          (e : ℤ) ≤ V.val (Units.mk0 _ h) := by
        intro z k hk j h
        have hz : (z : QfFuncField F) ≠ 0 := fun h0 => h (by rw [h0, zero_mul, zero_mul])
        have hzF : (z : F) ≠ 0 := fun h0 => hz (by have := congrArg (algebraMap F (QfFuncField F)) h0; simpa using this)
        have hm : algebraMap F (QfFuncField F) (z : F) = (z : QfFuncField F) := by simp
        have h1 : Units.mk0 _ h = Units.mk0 (algebraMap F (QfFuncField F) (z : F)) (hm.symm ▸ hz) *
            (Units.mk0 t ht) ^ k * (Units.mk0 u hu_ne) ^ j := by ext; simp [hm]
        rw [h1, V.val_mul, V.val_mul, V.val_pow, V.val_pow,
          V.trivial_base (z : F) _, ht_val, hu_val]
        nlinarith
      have hsum_terms : u * w =
          ((1 : ℤ) : QfFuncField F) * t ^ 1 * u ^ 3 + ((-3 : ℤ) : QfFuncField F) * t ^ 2 * u ^ 2 +
          ((2 : ℤ) : QfFuncField F) * t ^ 2 * u ^ 1 + ((1 : ℤ) : QfFuncField F) * t ^ 3 * u ^ 1 +
          ((1 : ℤ) : QfFuncField F) * t ^ 2 * u ^ 0 + ((-3 : ℤ) : QfFuncField F) * t ^ 3 * u ^ 0 +
          ((1 : ℤ) : QfFuncField F) * t ^ 4 * u ^ 0 := by
        push_cast; linear_combination hrew
      have hadd_ge : ∀ {x y : QfFuncField F},
          (∀ hx : x ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 x hx)) →
          (∀ hy : y ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 y hy)) →
          ∀ hxy : x + y ≠ 0, (e : ℤ) ≤ V.val (Units.mk0 (x + y) hxy) := fun {x y} hx hy hxy => by
        by_cases hx0 : x = 0
        · subst hx0; simp only [zero_add] at hxy ⊢; exact hy hxy
        · by_cases hy0 : y = 0
          · subst hy0; simp only [add_zero] at hxy ⊢; exact hx hxy
          · exact le_trans (le_min (hx hx0) (hy hy0)) (V.ultrametric hx0 hy0 hxy)
      have huw : u * w ≠ 0 := mul_ne_zero hu_ne hw0
      have hge := hadd_ge (hadd_ge (hadd_ge (hadd_ge (hadd_ge (hadd_ge
        (hterm_t 1 1 (by omega) 3) (hterm_t (-3) 2 (by omega) 2))
        (hterm_t 2 2 (by omega) 1)) (hterm_t 1 3 (by omega) 1))
        (hterm_t 1 2 (by omega) 0)) (hterm_t (-3) 3 (by omega) 0))
        (hterm_t 1 4 (by omega) 0) (hsum_terms ▸ huw)
      have hsame : Units.mk0 _ (hsum_terms ▸ huw) = Units.mk0 u hu_ne * Units.mk0 w hw0 :=
        Units.ext hsum_terms.symm
      rw [hsame, V.val_mul, hu_val] at hge
      omega
    have hw_poly_eq : w + evalTruncPS (PowerSeries.mk (fun n => match n with | 1 => -1 | 3 => 2 | 4 => -1 | _ => 0)) 5 t
        + evalTruncPS (PowerSeries.mk (fun n => match n with | 1 => -3 | 2 => 4 | 3 => -1 | _ => 0)) 5 t * w
        + evalTruncPS (PowerSeries.mk (fun n => match n with | 0 => 1 | 1 => -3 | 2 => 3 | _ => 0)) 5 t * w ^ 2
        + evalTruncPS (PowerSeries.mk (fun n => match n with | 1 => -1 | _ => 0)) 5 t * w ^ 3 = 0 := by
      simp only [evalTruncPS, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        PowerSeries.coeff_mk, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
      have huw : u - (1 + w) = 0 := by dsimp only [w]; ring
      linear_combination -hu_eq + (t * (u ^ 2 + u * (1 + w) + (1 + w) ^ 2) - (1 + 3 * t ^ 2) * (u + (1 + w)) + (1 + 2 * t ^ 2 + t ^ 3)) * huw
    intro N
    let cA2' : ℕ → ℤ := fun n => match n with | 1 => -1 | 3 => 2 | 4 => -1 | _ => 0
    let cB2' : ℕ → ℤ := fun n => match n with | 1 => -3 | 2 => 4 | 3 => -1 | _ => 0
    let cC2' : ℕ → ℤ := fun n => match n with | 0 => 1 | 1 => -3 | 2 => 3 | _ => 0
    let cD2' : ℕ → ℤ := fun n => match n with | 1 => -1 | _ => 0
    refine ⟨t ^ (-1 : ℤ) * (1 + evalTruncPS w2Z N t), ?_, ?_, hevalTrunc_shift_laur w2Z N (-1)⟩
    · intro hne
      have hdiff : affXK F - t ^ (-1 : ℤ) * (1 + evalTruncPS w2Z N t) =
          t ^ (-1 : ℤ) * (w - evalTruncPS w2Z N t) := by
        dsimp only [w, u]; rw [zpow_neg_one]; field_simp [ht]; ring
      have hne' : w - evalTruncPS w2Z N t ≠ 0 := fun h0 => hne (by rw [hdiff, h0, mul_zero])
      have hu_eq' : Units.mk0 (affXK F - t ^ (-1 : ℤ) * (1 + evalTruncPS w2Z N t)) hne =
          (Units.mk0 t ht) ^ (-1 : ℤ) * Units.mk0 (w - evalTruncPS w2Z N t) hne' := by
        ext; simp only [Units.val_mk0, Units.val_mul, Units.val_zpow_eq_zpow_val]; exact hdiff
      rw [hu_eq', V.val_mul, V.val_zpow, ht_val]
      have h1 := hensel_val_sub_trunc_ge V ht he_pos ht_val cA2' cB2' cC2' cD2' rfl rfl 4
        (fun n hn => by match n with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl)
        (fun n hn => by match n with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl)
        (fun n hn => by match n with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl)
        (fun n hn => by match n with | 0 | 1 | 2 | 3 | 4 => omega | _ + 5 => rfl)
        w hw_ge hw_poly_eq N hne'
      change (N : ℤ) * (e : ℤ) ≤ V.val (Units.mk0 (w - evalTruncPS w2Z N t) hne') at h1; nlinarith
    · intro k hk
      have hX_emb : infEmb F .P2 (affXK F) = infAlpha F .P2 := by
        change infEmb F .P2 (affToFuncField F (AdjoinRoot.root (qfPolyY F))) = _
        rw [affToFuncField_root, infEmb_root]
      rw [map_sub, map_mul, map_add, map_one, hX_emb, map_zpow₀, hinf_t .P2]
      have hpow1 : (laurentT F) ^ (-1 : ℤ) = HahnSeries.single (-1 : ℤ) (1 : F) := by
        rw [zpow_neg_one, ← laurentTInv_eq_inv]; rfl
      rw [hpow1, infAlpha, laurentTInv, ← mul_sub,
        show (1 + psIntToLaurent F w2Z) - (1 + infEmb F .P2 (evalTruncPS w2Z N t)) =
          psIntToLaurent F w2Z - infEmb F .P2 (evalTruncPS w2Z N t) by ring,
        HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sub,
        hinf_trunc .P2 w2Z N (k - -1) (by omega), sub_self]

/-- **Complete Classification of Discrete Valuations on `QfFuncField F`**:
Every nontrivial additive `ℤ`-valuation `V` on `(QfFuncField F)ˣ` trivial on `Fˣ` equals
`e • ordAt v` for a unique place `v : Place F` and unique positive multiplicity `e : ℕ`. -/
theorem exists_unique_place_of_val {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (V : QfValuation F) :
    ∃! ve : Place F × ℕ, 0 < ve.2 ∧ ∀ f : (QfFuncField F)ˣ, V.val f = (ve.2 : ℤ) * ordAt ve.1 f := by
  have hY_ne : affYK F ≠ 0 := by
    intro h0
    have haff : affY F = 0 := affToFuncField_injective F (by rwa [map_zero])
    have hQ : qfPoly (1 : F) 1 1 = 0 := by unfold qfPoly; ring
    have h1 := congrArg (evAffPt (1 : F) 1 hQ) haff
    rw [evAffPt_affY, map_zero] at h1
    exact one_ne_zero h1
  have hex : ∃ ve : Place F × ℕ,
      0 < ve.2 ∧ ∀ f : (QfFuncField F)ˣ, V.val f = (ve.2 : ℤ) * ordAt ve.1 f := by
    by_cases hY_nn : 0 ≤ V.val (Units.mk0 (affYK F) hY_ne)
    · obtain ⟨w, e, he, hval⟩ := exists_fin_place_of_val V hY_nn
      exact ⟨(Place.fin w, e), he, hval⟩
    · obtain ⟨p, e, he, hval⟩ := exists_inf_place_of_val V (lt_of_not_ge hY_nn)
      exact ⟨(Place.inf p, e), he, hval⟩
  rcases hex with ⟨ve, hve⟩
  refine ⟨ve, hve, fun ve' hve' => ?_⟩
  have hmul : ∀ f : (QfFuncField F)ˣ, (ve'.2 : ℤ) * ordAt ve'.1 f = (ve.2 : ℤ) * ordAt ve.1 f :=
    fun f => by rw [← hve'.2 f, ← hve.2 f]
  obtain ⟨hv_eq, he_eq⟩ := place_eq_of_ordAt_mul_eq hve'.1 hve.1 hmul
  exact Prod.ext hv_eq he_eq

end Stage2
end BdmtvSplitCartan13
