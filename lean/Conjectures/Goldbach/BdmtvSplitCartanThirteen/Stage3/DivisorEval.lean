import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.FiniteFields

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 3: Moving Lemma & Determinant Formula for `evalDiv` on `Q_f`

Provides the general algebraic-geometric tools needed for 7-descent on `J(Q_f)`:
1. **Effective Moving Lemma** (`exists_avoiding_homSpace`, `exists_disjoint_rep`): over ANY
   field `F` with `(13 : F) ≠ 0` (including finite fields such as `𝔽₂`), every `x : Pic0 F`
   is represented by `D_B - D_A` with `D_A, D_B ≥ 0` of equal degree avoiding any given
   finite set of places `S`.
2. **Determinant Formula** (`evalDiv_divHomRatio_eq_det_ratio`): for a purely affine
   effective divisor `E ≥ 0` disjoint from `divHom d A` and `divHom d B`,
   `evalDiv (A / B) E = det(M_A) / det(M_B)` where `M_A, M_B` are the matrices of
   multiplication by `A, B` from `V m F ⧸ homSpace m E` to `V (d + m) F ⧸ homSpace (d + m) E`.
3. **Field Base-Change Compatibility** (`map_evalDiv_divHomRatio`): for any `φ : F →+* L`,
   `φ (evalDiv (A / B) E) = evalDiv (φ(A) / φ(B)) (mapDiv φ E)`.
4. **Good-Reduction Valuation Vanishing** (`valAt_evalDiv_divHomRatio_eq_zero`): for any
   prime `π ≁ √13` of `OK13`, primitive `A, B : V d OK13`, and effective `E : Stage2.Div K13`
   whose reduction mod `π` avoids `{P₀, P₁, P₂} ∪ supp(divHom d Ā) ∪ supp(divHom d B̄)`,
   `K13.valAt π (evalDiv (A / B) E) = 0`.
-/

namespace BdmtvSplitCartan13
namespace Stage3

open scoped Classical
open Stage2

/-! ## Section 1: Moving Lemma Over Any Field With `13 ≠ 0` -/

private lemma pi_mkQ_surjective_of_finrank_eq {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {ι : Type*} [Fintype ι]
    (U : ι → Submodule F V)
    (hdim : Module.finrank F V =
      Module.finrank F (LinearMap.ker (LinearMap.pi fun i => (U i).mkQ)) +
        ∑ i : ι, Module.finrank F (V ⧸ U i)) :
    Function.Surjective (LinearMap.pi fun i => (U i).mkQ) := by
  have : ∀ i : ι, FiniteDimensional F (V ⧸ U i) := fun _ => inferInstance
  have : FiniteDimensional F (∀ i : ι, V ⧸ U i) := Module.Finite.pi
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi fun i => (U i).mkQ)
  rw [Module.finrank_pi_fintype F]
  omega

theorem homSpace_anti {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] {d : ℕ}
    {E1 E2 : Stage2.Div F} (h : E1 ≤ E2) : homSpace d E2 ≤ homSpace d E1 := by
  intro v hv
  rw [mem_homSpace_iff] at hv ⊢
  intro hv0
  exact le_trans h (hv hv0)

/-- Exact finite-set avoidance in `homSpace d E`: works over EVERY field `F` with `(13 : F) ≠ 0`,
including finite fields (`𝔽₂`, `𝔽₃`, etc.), via exact Riemann-Roch codimension additivity! -/
theorem exists_avoiding_homSpace {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E : Stage2.Div F} (hE : 0 ≤ E) (S : Finset (Place F)) (d : ℕ)
    (hd : (degDiv E).toNat + (∑ v ∈ S, placeDeg v) + 7 ≤ 4 * d) :
    ∃ (g : V d F) (hg : g ≠ 0),
      g ∈ homSpace d E ∧ ∀ v ∈ S, (divHom d g hg - E) v = 0 := by
  let W := homSpace d E
  have hE_deg_nn : 0 ≤ degDiv E := degDiv_nonneg_of_nonneg hE
  have hdimW : Module.finrank F W = 4 * d - 2 - (degDiv E).toNat :=
    finrank_homSpace_eq d hE (by omega)
  by_cases hS : S.Nonempty
  · let U : ↥S → Submodule F W := fun v =>
      (homSpace d (E + Finsupp.single v.1 1)).comap W.subtype
    let Φ : W →ₗ[F] (∀ v : ↥S, W ⧸ U v) :=
      LinearMap.pi fun v => (U v).mkQ
    have hdimU : ∀ v : ↥S, Module.finrank F (U v) =
        4 * d - 2 - ((degDiv E).toNat + placeDeg v.1) := fun v => by
      have hle : homSpace d (E + Finsupp.single v.1 1) ≤ W :=
        homSpace_anti (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (by norm_num)))
      have hmap : (U v).map W.subtype = homSpace d (E + Finsupp.single v.1 1) := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
      have heq_dim : Module.finrank F (U v) =
          Module.finrank F (homSpace d (E + Finsupp.single v.1 1)) := by
        rw [← hmap]
        exact (Submodule.equivMapOfInjective W.subtype W.injective_subtype (U v)).finrank_eq
      have hEv_nn : 0 ≤ E + Finsupp.single v.1 1 := add_nonneg hE (Finsupp.single_nonneg.mpr (by norm_num))
      have hEv_deg : degDiv (E + Finsupp.single v.1 1) = degDiv E + (placeDeg v.1 : ℤ) := by
        rw [map_add, degDiv_single, mul_one]
      have hEv_toNat : (degDiv (E + Finsupp.single v.1 1)).toNat =
          (degDiv E).toNat + placeDeg v.1 := by
        rw [hEv_deg]; omega
      have hle_sum : placeDeg v.1 ≤ ∑ u ∈ S, placeDeg u :=
        Finset.single_le_sum (f := placeDeg) (fun _ _ => Nat.zero_le _) v.2
      rw [heq_dim, finrank_homSpace_eq d hEv_nn (by omega), hEv_toNat]
    have hdimQ : ∀ v : ↥S, Module.finrank F (W ⧸ U v) = placeDeg v.1 := fun v => by
      have h := Submodule.finrank_quotient_add_finrank (U v)
      have hle_sum : placeDeg v.1 ≤ ∑ u ∈ S, placeDeg u :=
        Finset.single_le_sum (f := placeDeg) (fun _ _ => Nat.zero_le _) v.2
      rw [hdimU v, hdimW] at h
      omega
    let ES : Stage2.Div F := E + ∑ v ∈ S, Finsupp.single v (1 : ℤ)
    have hsum_apply_aux : ∀ (T : Finset (Place F)) (p : Place F),
        (∑ v ∈ T, Finsupp.single v (1 : ℤ)) p = if p ∈ T then 1 else 0 := fun T p => by
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
        by_cases hpa : a = p
        · subst hpa; simp [ha]
        · simp [hpa, Ne.symm hpa]
    have hsum_apply : ∀ p : Place F,
        (∑ v ∈ S, Finsupp.single v (1 : ℤ)) p = if p ∈ S then 1 else 0 := hsum_apply_aux S
    have hES_nn : 0 ≤ ES := add_nonneg hE (fun p => by
      simp only [Finsupp.zero_apply, hsum_apply]; split_ifs <;> norm_num)
    have hES_deg : degDiv ES = degDiv E + ((∑ v ∈ S, placeDeg v : ℕ) : ℤ) := by
      simp only [ES, map_add, map_sum, degDiv_single, mul_one, Nat.cast_sum]
    have hES_toNat : (degDiv ES).toNat = (degDiv E).toNat + ∑ v ∈ S, placeDeg v := by
      rw [hES_deg]; omega
    have hker : LinearMap.ker Φ = (homSpace d ES).comap W.subtype := by
      ext ⟨w, hw⟩
      simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
        Φ, LinearMap.pi_apply, funext_iff, Pi.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, U]
      constructor
      · intro h
        rw [mem_homSpace_iff]
        intro hw0 p
        simp only [ES, Finsupp.add_apply, hsum_apply]
        by_cases hp : p ∈ S
        · simp only [hp, ↓reduceIte]
          have hv := h ⟨p, hp⟩
          rw [mem_homSpace_iff] at hv
          have hvp := hv hw0 p
          simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using hvp
        · simp only [hp, ↓reduceIte, add_zero]
          rw [mem_homSpace_iff] at hw
          exact hw hw0 p
      · intro h ⟨v, hv⟩
        rw [mem_homSpace_iff] at h ⊢
        intro hw0 p
        have hp := h hw0 p
        simp only [ES, Finsupp.add_apply, hsum_apply] at hp
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        by_cases hvp : v = p
        · subst hvp; simpa [hv] using hp
        · simp only [hvp, ↓reduceIte, add_zero]
          rw [mem_homSpace_iff] at hw
          exact hw hw0 p
    have hdim_ker : Module.finrank F (LinearMap.ker Φ) =
        4 * d - 2 - ((degDiv E).toNat + ∑ v ∈ S, placeDeg v) := by
      have hle : homSpace d ES ≤ W :=
        homSpace_anti (le_add_of_nonneg_right fun p => by
          simp only [Finsupp.zero_apply, hsum_apply]; split_ifs <;> norm_num)
      have hmap : (LinearMap.ker Φ).map W.subtype = homSpace d ES := by
        rw [hker, Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
      have heq_dim : Module.finrank F (LinearMap.ker Φ) = Module.finrank F (homSpace d ES) := by
        rw [← hmap]
        exact (Submodule.equivMapOfInjective W.subtype W.injective_subtype
          (LinearMap.ker Φ)).finrank_eq
      rw [heq_dim, finrank_homSpace_eq d hES_nn (by omega), hES_toNat]
    have hsurj : Function.Surjective Φ := by
      refine pi_mkQ_surjective_of_finrank_eq U ?_
      change Module.finrank F W =
        Module.finrank F (LinearMap.ker Φ) + ∑ v : ↥S, Module.finrank F (W ⧸ U v)
      simp_rw [hdimQ]
      rw [Finset.univ_eq_attach, Finset.sum_attach S placeDeg, hdim_ker, hdimW]
      omega
    have hex_nz : ∀ v : ↥S, ∃ y : W ⧸ U v, y ≠ 0 := fun v => by
      have hpos : 0 < Module.finrank F (W ⧸ U v) := by rw [hdimQ v]; exact placeDeg_pos v.1
      by_contra hall
      push Not at hall
      have : Subsingleton (W ⧸ U v) := ⟨fun a b => by rw [hall a, hall b]⟩
      rw [Module.finrank_zero_of_subsingleton] at hpos
      omega
    let target : ∀ v : ↥S, W ⧸ U v := fun v => Classical.choose (hex_nz v)
    have htarget : ∀ v : ↥S, target v ≠ 0 := fun v => Classical.choose_spec (hex_nz v)
    obtain ⟨⟨g, hgW⟩, hgΦ⟩ := hsurj target
    have hg_ne : g ≠ 0 := by
      intro h0
      obtain ⟨v0, hv0⟩ := hS
      have h1 := congrFun hgΦ ⟨v0, hv0⟩
      have hz : (⟨g, hgW⟩ : W) = 0 := Subtype.ext h0
      rw [hz, map_zero] at h1
      exact htarget ⟨v0, hv0⟩ h1.symm
    refine ⟨g, hg_ne, hgW, fun v hv => ?_⟩
    have hnot : g ∉ homSpace d (E + Finsupp.single v 1) := by
      intro hmem
      have h1 := congrFun hgΦ ⟨v, hv⟩
      have h0 : Φ ⟨g, hgW⟩ ⟨v, hv⟩ = 0 := by
        change (U ⟨v, hv⟩).mkQ ⟨g, hgW⟩ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hmem
      exact htarget ⟨v, hv⟩ (h1.symm.trans h0)
    have hge : E v ≤ divHom d g hg_ne v := (mem_homSpace_iff.mp hgW) hg_ne v
    have hnot_gt : ¬ (E v + 1 ≤ divHom d g hg_ne v) := by
      intro hgt
      apply hnot
      rw [mem_homSpace_iff]
      intro _ p
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      by_cases hvp : v = p
      · subst hvp; simpa using hgt
      · simp only [hvp, ↓reduceIte, add_zero]
        exact (mem_homSpace_iff.mp hgW) hg_ne p
    simp only [Finsupp.sub_apply]
    omega
  · have hpos : 0 < Module.finrank F W := by rw [hdimW]; omega
    have hne_bot : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hpos; omega
    obtain ⟨g, hgW, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    exact ⟨g, hg_ne, hgW, fun v hv => absurd ⟨v, hv⟩ hS⟩

/-- **Moving Lemma**: over ANY field `F` with `(13 : F) ≠ 0`, every `x : Pic0 F` equals
`[D_B - D_A]` for effective divisors `D_A, D_B ≥ 0` of equal degree avoiding any finite `S`. -/
theorem exists_disjoint_rep {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (x : Pic0 F) (S : Finset (Place F)) :
    ∃ (D_A D_B : Stage2.Div F) (_ : 0 ≤ D_A) (_ : 0 ≤ D_B) (hdeg : degDiv D_A = degDiv D_B),
      x = mkPic0 (D_B - D_A) (by rw [map_sub, hdeg, sub_self]) ∧
      (∀ v ∈ S, D_A v = 0) ∧ (∀ v ∈ S, D_B v = 0) := by
  obtain ⟨E, hE_nn, hE_deg, hx⟩ := exists_eff_deg3_rep x
  let E0 : Stage2.Div F := 3 • Finsupp.single (Place.inf .P0) 1
  have hE0_nn : 0 ≤ E0 := smul_nonneg (by norm_num) (Finsupp.single_nonneg.mpr (by norm_num))
  have hE0_deg : degDiv E0 = 3 := by
    simp [E0, degDiv_single, placeDeg]
  let d : ℕ := (∑ v ∈ S, placeDeg v) + 3
  have hdE : (degDiv E).toNat + (∑ v ∈ S, placeDeg v) + 7 ≤ 4 * d := by
    rw [hE_deg]; dsimp only [d]; omega
  have hdE0 : (degDiv E0).toNat + (∑ v ∈ S, placeDeg v) + 7 ≤ 4 * d := by
    rw [hE0_deg]; dsimp only [d]; omega
  obtain ⟨g, hg, hg_mem, hg_av⟩ := exists_avoiding_homSpace hE_nn S d hdE
  obtain ⟨h, hh, hh_mem, hh_av⟩ := exists_avoiding_homSpace hE0_nn S d hdE0
  let D_A : Stage2.Div F := divHom d g hg - E
  let D_B : Stage2.Div F := divHom d h hh - E0
  have hDA_nn : 0 ≤ D_A := sub_nonneg.mpr ((mem_homSpace_iff.mp hg_mem) hg)
  have hDB_nn : 0 ≤ D_B := sub_nonneg.mpr ((mem_homSpace_iff.mp hh_mem) hh)
  have hdeg : degDiv D_A = degDiv D_B := by
    simp only [D_A, D_B, map_sub, degDiv_divHom, hE_deg, hE0_deg]
  refine ⟨D_A, D_B, hDA_nn, hDB_nn, hdeg, ?_, hg_av, hh_av⟩
  have hdiff : D_B - D_A = (E - E0) + (divHom d h hh - divHom d g hg) := by
    dsimp only [D_A, D_B]; abel
  have hprin : mkPic0 (divHom d h hh - divHom d g hg)
      (by rw [map_sub, degDiv_divHom, degDiv_divHom, sub_self]) = 0 :=
    divHom_sub_mem_Prin d h g hh hg
  have hmk : ∀ {A B : Stage2.Div F} (hA : degDiv A = 0) (hB : degDiv B = 0),
      A = B → mkPic0 A hA = mkPic0 B hB := by rintro _ _ _ _ rfl; rfl
  have hadd : mkPic0 (E - E0) (by rw [map_sub, hE_deg, hE0_deg, sub_self]) +
      mkPic0 (divHom d h hh - divHom d g hg)
        (by rw [map_sub, degDiv_divHom, degDiv_divHom, sub_self]) =
      mkPic0 (D_B - D_A) (by rw [map_sub, hdeg, sub_self]) := by
    change QuotientAddGroup.mk _ + QuotientAddGroup.mk _ = QuotientAddGroup.mk _
    rw [← QuotientAddGroup.mk_add]
    exact hmk _ _ hdiff.symm
  rw [hx, ← add_zero (mkPic0 (E - E0) _), ← hprin]
  exact hadd

/-! ## Section 2: Affine Divisor Evaluation as a Matrix Determinant Ratio -/

theorem toAffFunc_mulV (d1 d2 : ℕ) {F : Type*} [Field F] (u : V d1 F) (v : V d2 F) :
    toAffFunc (d1 + d2) (mulV d1 d2 u v) = toAffFunc d1 u * toAffFunc d2 v := by
  apply affToFuncField_injective F
  change toFuncField (d1 + d2) (mulV d1 d2 u v) =
    algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d1 u * toAffFunc d2 v)
  rw [toFuncField_mulV, map_mul]
  rfl

theorem mapV_mulV {d1 d2 : ℕ} {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (u : V d1 A) (v : V d2 A) :
    mapV (d1 + d2) φ (mulV d1 d2 u v) = mulV d1 d2 (mapV d1 φ u) (mapV d2 φ v) := by
  ext t
  simp only [mapV, mulV, LinearMap.mk₂_apply, map_sum, map_mul, map_intCast]

/-- Every effective purely affine divisor `E` equals `idealDiv I hI` for a nonzero ideal `I`. -/
theorem exists_idealDiv_of_affine {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E : Stage2.Div F} (hE : 0 ≤ E) (hinf : ∀ p : InfPlace, E (Place.inf p) = 0) :
    ∃ (I : Ideal (QfAffRing F)) (hI : I ≠ ⊥), E = idealDiv I hI := by
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :=
    E.support.preimage Place.fin (fun _ _ _ _ h => Sum.inl.inj h)
  let I : Ideal (QfAffRing F) := ∏ w ∈ S, w.asIdeal ^ (E (Place.fin w)).toNat
  have hI : I ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ w.ne_bot
  refine ⟨I, hI, ?_⟩
  have hdiv_prod : ∀ (T : Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing F)))
      (e : IsDedekindDomain.HeightOneSpectrum (QfAffRing F) → ℕ)
      (hT : ∏ w ∈ T, w.asIdeal ^ e w ≠ ⊥),
      idealDiv (∏ w ∈ T, w.asIdeal ^ e w) hT =
        ∑ w ∈ T, (e w : ℤ) • Finsupp.single (Place.fin w) 1 := by
    intro T e
    induction T using Finset.induction_on with
    | empty =>
      intro hT
      have h1 : (∏ w ∈ (∅ : Finset _), w.asIdeal ^ e w) = ⊤ := by
        rw [Finset.prod_empty, Ideal.one_eq_top]
      revert hT; rw [h1]; intro _
      simp only [Finset.sum_empty]; exact idealDiv_top (F := F)
    | @insert a s ha ih =>
      intro hT
      have hpa : a.asIdeal ^ e a ≠ ⊥ := pow_ne_zero _ a.ne_bot
      have hps : ∏ w ∈ s, w.asIdeal ^ e w ≠ ⊥ :=
        Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ w.ne_bot
      have hpow : ∀ n : ℕ, (hn : a.asIdeal ^ n ≠ ⊥) →
          idealDiv (a.asIdeal ^ n) hn = (n : ℤ) • Finsupp.single (Place.fin a) 1 := by
        intro n
        induction n with
        | zero =>
          intro hn
          have h1 : a.asIdeal ^ 0 = ⊤ := by rw [pow_zero, Ideal.one_eq_top]
          revert hn; rw [h1]; intro _
          simp only [Nat.cast_zero, zero_smul]; exact idealDiv_top (F := F)
        | succ k ihk =>
          intro hn
          have hk : a.asIdeal ^ k ≠ ⊥ := pow_ne_zero _ a.ne_bot
          have heq : idealDiv (a.asIdeal ^ (k + 1)) hn =
              idealDiv (a.asIdeal ^ k * a.asIdeal) (mul_ne_zero hk a.ne_bot) := by congr 1
          rw [heq, idealDiv_mul hk a.ne_bot, ihk hk, idealDiv_prime a,
            Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      have heq2 : idealDiv (∏ w ∈ insert a s, w.asIdeal ^ e w) hT =
          idealDiv (a.asIdeal ^ e a * ∏ w ∈ s, w.asIdeal ^ e w) (mul_ne_zero hpa hps) := by
        congr 1; exact Finset.prod_insert ha
      rw [heq2, idealDiv_mul hpa hps, hpow (e a) hpa, ih hps, Finset.sum_insert ha]
  have hsum_apply : ∀ (T : Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing F)))
      (g : IsDedekindDomain.HeightOneSpectrum (QfAffRing F) → Stage2.Div F) (p : Place F),
      (∑ w ∈ T, g w) p = ∑ w ∈ T, g w p := fun T g p => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  rw [hdiv_prod S (fun w => (E (Place.fin w)).toNat) hI]
  ext v
  cases v with
  | inr p =>
    rw [hinf p, hsum_apply]
    symm
    exact Finset.sum_eq_zero fun w _ => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (by simp), smul_zero]
  | inl u =>
    rw [hsum_apply]
    by_cases hu : Place.fin u ∈ E.support
    · have huS : u ∈ S := Finset.mem_preimage.mpr hu
      rw [Finset.sum_eq_single u]
      · rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
        have hnn : 0 ≤ E (Place.fin u) := hE (Place.fin u)
        exact (Int.toNat_of_nonneg hnn).symm
      · intro w _ hwu
        rw [Finsupp.smul_apply,
          Finsupp.single_eq_of_ne (fun h => hwu (Sum.inl.inj h).symm), smul_zero]
      · intro hnot; exact absurd huS hnot
    · have hu0 : E (Place.fin u) = 0 := Finsupp.notMem_support_iff.mp hu
      rw [hu0]
      symm
      exact Finset.sum_eq_zero fun w hw => by
        have hwu : w ≠ u := fun h => hu (h ▸ Finset.mem_preimage.mp hw)
        rw [Finsupp.smul_apply,
          Finsupp.single_eq_of_ne (fun h => hwu (Sum.inl.inj h).symm), smul_zero]

private lemma finset_prod_eq_iInf_coprime {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (f : ι → Ideal R)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (f i) (f j)) :
    ∏ i ∈ s, f i = ⨅ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.iInf_insert, ih (fun i hi j hj hij =>
      hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]
    have hcop_a : IsCoprime (f a) (∏ j ∈ t, f j) :=
      IsCoprime.prod_right fun j hj =>
        hcop a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
    rw [← ih (fun i hi j hj hij =>
      hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]
    exact Ideal.mul_eq_inf_of_isCoprime hcop_a

/-- CRT norm formula for ANY nonzero ideal `I` of `QfAffRing F`:
`Algebra.norm F (Ideal.Quotient.mk I a) = ∏ v ∈ (idealDiv I hI).support, (normRes v a) ^ (idealDiv I hI v)`. -/
theorem norm_quot_idealDiv_eq_prod {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {I : Ideal (QfAffRing F)} (hI : I ≠ ⊥) (a : QfAffRing F) :
    Algebra.norm F (Ideal.Quotient.mk I a) =
      ∏ v ∈ (idealDiv I hI).support,
        (normRes v (algebraMap (QfAffRing F) (QfFuncField F) a)) ^ (idealDiv I hI v).toNat := by
  have hfin_I : {w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F) | w.asIdeal ∣ I}.Finite :=
    Ideal.finite_factors (by rwa [Ideal.zero_eq_bot])
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) := hfin_I.toFinset
  have hprod : ∏ w ∈ S, w.asIdeal ^ multiplicity w.asIdeal I = I := by
    conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI]
    exact (finprod_eq_prod_of_mulSupport_subset
      (f := fun w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F) =>
        w.asIdeal ^ multiplicity w.asIdeal I)
      (fun w hw => by
        rw [Function.mem_mulSupport] at hw
        rw [Finset.mem_coe, hfin_I.mem_toFinset]
        by_contra hndvd
        apply hw
        rw [multiplicity_eq_zero_of_not_dvd hndvd, pow_zero])).symm
  let J : ↥S → Ideal (QfAffRing F) := fun w => w.1.asIdeal ^ multiplicity w.1.asIdeal I
  have hcop : Pairwise (Function.onFun IsCoprime J) := by
    intro w1 w2 hne
    have hne' : w1.1 ≠ w2.1 := fun h => hne (Subtype.ext h)
    have hmax1 := Ring.DimensionLEOne.maximalOfPrime w1.1.ne_bot w1.1.isPrime
    have hmax2 := Ring.DimensionLEOne.maximalOfPrime w2.1.ne_bot w2.1.isPrime
    exact (Ideal.isCoprime_iff_sup_eq.mpr (hmax1.coprime_of_ne hmax2
      (fun h => hne' (IsDedekindDomain.HeightOneSpectrum.ext h)))).pow
  have hinf : I = ⨅ w : ↥S, J w := by
    rw [← hprod, finset_prod_eq_iInf_coprime S (fun w => w.asIdeal ^ multiplicity w.asIdeal I)]
    · simp only [J, iInf_subtype]
    · intro w1 hw1 w2 hw2 hne
      exact hcop (i := ⟨w1, hw1⟩) (j := ⟨w2, hw2⟩) (fun h => hne (congrArg Subtype.val h))
  let eRing := (Ideal.quotEquivOfEq hinf).trans (Ideal.quotientInfRingEquivPiQuotient J hcop)
  let eAlg : (QfAffRing F ⧸ I) ≃ₐ[F] (∀ w : ↥S, QfAffRing F ⧸ J w) :=
    { toRingEquiv := eRing
      commutes' := fun c => by funext w; rfl }
  have : ∀ w : ↥S, FiniteDimensional F (QfAffRing F ⧸ J w) :=
    fun w => qfAffRing_quot_finite_of_ne_bot _ (pow_ne_zero _ w.1.ne_bot)
  rw [← norm_algEquiv eAlg, norm_pi_eq_prod]
  have hstep : ∏ w : ↥S, Algebra.norm F (eAlg (Ideal.Quotient.mk I a) w) =
      ∏ w ∈ S, (normRes (Place.fin w) (algebraMap (QfAffRing F) (QfFuncField F) a)) ^
        (idealDiv I hI (Place.fin w)).toNat := by
    rw [Finset.univ_eq_attach]
    trans ∏ w ∈ S.attach, (normRes (Place.fin w.1) (algebraMap (QfAffRing F) (QfFuncField F) a)) ^
        (idealDiv I hI (Place.fin w.1)).toNat
    · refine Finset.prod_congr rfl fun w _ => ?_
      have happ : eAlg (Ideal.Quotient.mk I a) w = Ideal.Quotient.mk (J w) a := rfl
      rw [happ, norm_quot_pow_eq_pow, idealDiv_apply_fin, Int.toNat_natCast]
      simp only [normRes, resAtFin_algebraMap]
    · exact Finset.prod_attach S (fun w =>
        (normRes (Place.fin w) (algebraMap (QfAffRing F) (QfFuncField F) a)) ^
          (idealDiv I hI (Place.fin w)).toNat)
  rw [hstep]
  have hsupp_sub : (idealDiv I hI).support ⊆ S.image Place.fin := by
    intro v hv
    rw [Finsupp.mem_support_iff] at hv
    cases v with
    | inr p => rw [idealDiv_apply_inf] at hv; exact absurd rfl hv
    | inl w =>
      rw [idealDiv_apply_fin] at hv
      have hpos : 0 < multiplicity w.asIdeal I := by omega
      have hdvd : w.asIdeal ∣ I := by
        by_contra hndvd
        rw [multiplicity_eq_zero_of_not_dvd hndvd] at hpos; omega
      exact Finset.mem_image.mpr ⟨w, hfin_I.mem_toFinset.mpr hdvd, rfl⟩
  have himg : ∏ v ∈ S.image Place.fin,
      (normRes v (algebraMap (QfAffRing F) (QfFuncField F) a)) ^ (idealDiv I hI v).toNat =
      ∏ w ∈ S, (normRes (Place.fin w) (algebraMap (QfAffRing F) (QfFuncField F) a)) ^
        (idealDiv I hI (Place.fin w)).toNat :=
    Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h)
  rw [← himg]
  symm
  refine Finset.prod_subset hsupp_sub fun v _ hv_not => ?_
  rw [Finsupp.notMem_support_iff.mp hv_not, Int.toNat_zero, pow_zero]

/-- Clean restatement of `norm_quot_idealDiv_eq_prod` matching `evalDiv` of a homogeneous ratio. -/
theorem norm_quot_idealDiv_eq_evalDiv {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {I : Ideal (QfAffRing F)} (hI : I ≠ ⊥) {d : ℕ} (A B : V d F) (hA : A ≠ 0) (hB : B ≠ 0)
    (hdisjA : Disjoint (idealDiv I hI).support (divHom d A hA).support)
    (hdisjB : Disjoint (idealDiv I hI).support (divHom d B hB).support) :
    evalDiv (toFuncFieldUnit d A hA / toFuncFieldUnit d B hB) (idealDiv I hI) =
      Algebra.norm F (Ideal.Quotient.mk I (toAffFunc d A)) /
        Algebra.norm F (Ideal.Quotient.mk I (toAffFunc d B)) := by
  have hordA : ∀ v ∈ (idealDiv I hI).support, ordAt v (toFuncFieldUnit d A hA) = 0 := fun v hv => by
    cases v with
    | inr p =>
      exfalso; exact (Finsupp.mem_support_iff.mp hv) (idealDiv_apply_inf hI p)
    | inl w =>
      have h0 : divHom d A hA (Place.fin w) = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisjA hv)
      simpa [divHom, H_Z_apply_fin, divFuncRaw_apply] using h0
  have hordB : ∀ v ∈ (idealDiv I hI).support, ordAt v (toFuncFieldUnit d B hB) = 0 := fun v hv => by
    cases v with
    | inr p =>
      exfalso; exact (Finsupp.mem_support_iff.mp hv) (idealDiv_apply_inf hI p)
    | inl w =>
      have h0 : divHom d B hB (Place.fin w) = 0 :=
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisjB hv)
      simpa [divHom, H_Z_apply_fin, divFuncRaw_apply] using h0
  have hvalA : (toFuncFieldUnit d A hA).val = algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d A) := rfl
  have hvalB : (toFuncFieldUnit d B hB).val = algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d B) := rfl
  rw [norm_quot_idealDiv_eq_prod hI (toAffFunc d A), norm_quot_idealDiv_eq_prod hI (toAffFunc d B),
    ← Finset.prod_div_distrib]
  unfold evalDiv
  refine Finset.prod_congr rfl fun v hv => ?_
  have hnn : 0 ≤ idealDiv I hI v := by
    cases v with
    | inl w => rw [idealDiv_apply_fin]; exact Int.natCast_nonneg _
    | inr p => rw [idealDiv_apply_inf]
  have hpow : ∀ x : F, x ^ (idealDiv I hI v) = x ^ (idealDiv I hI v).toNat := fun x => by
    conv_lhs => rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
  rw [hpow, ← div_pow, ← hvalA, ← hvalB]
  congr 1
  have hinv_ord : ordAt v (toFuncFieldUnit d B hB)⁻¹ = 0 := by rw [ordAt_inv, hordB v hv, neg_zero]
  have hdiv_ord : 0 ≤ ordAt v (toFuncFieldUnit d A hA / toFuncFieldUnit d B hB) := by
    rw [div_eq_mul_inv, ordAt_mul, hordA v hv, hinv_ord, add_zero]
  have hmul : normRes v (toFuncFieldUnit d A hA / toFuncFieldUnit d B hB).val *
      normRes v (toFuncFieldUnit d B hB).val = normRes v (toFuncFieldUnit d A hA).val := by
    rw [← normRes_mul v hdiv_ord (le_of_eq (hordB v hv).symm)]
    congr 1
    rw [← Units.val_mul, div_mul_cancel]
  exact eq_div_of_mul_eq (normRes_ne_zero v (hordB v hv)) hmul

/-- Multiplication by `f : V d F` induces a linear map
`V m F ⧸ homSpace m E →ₗ[F] V (d + m) F ⧸ homSpace (d + m) E`. -/
noncomputable def mulVQuot (d m : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : V d F) (E : Stage2.Div F) :
    (V m F ⧸ homSpace m E) →ₗ[F] (V (d + m) F ⧸ homSpace (d + m) E) :=
  Submodule.mapQ (homSpace m E) (homSpace (d + m) E) (mulV d m f) (by
    intro v hv
    rw [Submodule.mem_comap]
    rw [mem_homSpace_iff] at hv ⊢
    intro hfv
    have hf0 : f ≠ 0 := fun h => hfv (by rw [h, map_zero, LinearMap.zero_apply])
    have hv0 : v ≠ 0 := fun h => hfv (by rw [h, map_zero])
    rw [divHom_mulV d m f v hf0 hv0 hfv]
    exact le_add_of_nonneg_of_le (divHom_nonneg d f hf0) (hv hv0))

theorem mulVQuot_mk (d m : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : V d F) (E : Stage2.Div F) (v : V m F) :
    mulVQuot d m f E (Submodule.Quotient.mk v) = Submodule.Quotient.mk (mulV d m f v) := rfl

theorem mulVQuot_injective_of_disjoint {d m : ℕ} {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {f : V d F} (hf : f ≠ 0) {E : Stage2.Div F} (_hE : 0 ≤ E)
    (hdisj : Disjoint E.support (divHom d f hf).support) :
    Function.Injective (mulVQuot d m f E) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [mulVQuot_mk, Submodule.Quotient.mk_eq_zero] at hq
  rw [Submodule.Quotient.mk_eq_zero, mem_homSpace_iff]
  intro hv0 p
  have hfv : mulV d m f v ≠ 0 := mulV_ne_zero hf hv0
  have hle := (mem_homSpace_iff.mp hq) hfv p
  rw [divHom_mulV d m f v hf hv0 hfv, Finsupp.add_apply] at hle
  by_cases hp : p ∈ E.support
  · have hf0 : divHom d f hf p = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hp)
    omega
  · have hE0 : E p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [hE0]; exact divHom_nonneg m v hv0 p

theorem disjoint_of_mulVQuot_injective {d m : ℕ} {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {f : V d F} (hf : f ≠ 0) {E : Stage2.Div F} (hE : 0 ≤ E)
    (hm : (degDiv E).toNat + 7 ≤ 4 * m)
    (hinj : Function.Injective (mulVQuot d m f E)) :
    Disjoint E.support (divHom d f hf).support := by
  rw [Finset.disjoint_left]
  intro v hvE hvf
  have hEv_pos : 0 < E v := by
    have h0 := hE v; simp only [Finsupp.zero_apply] at h0
    have hne := Finsupp.mem_support_iff.mp hvE; omega
  have hfv_pos : 0 < divHom d f hf v := by
    have h0 := divHom_nonneg d f hf v; simp only [Finsupp.zero_apply] at h0
    have hne := Finsupp.mem_support_iff.mp hvf; omega
  let E' : Stage2.Div F := E - Finsupp.single v 1
  have hE'_nn : 0 ≤ E' := fun p => by
    simp only [Finsupp.zero_apply, E', Finsupp.sub_apply, Finsupp.single_apply]
    by_cases hvp : v = p
    · subst hvp; simp only [↓reduceIte]; omega
    · simp only [hvp, ↓reduceIte, sub_zero]; exact hE p
  have hE'_le : E' ≤ E := fun p => by
    simp only [E', Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hE'_deg : degDiv E' = degDiv E - (placeDeg v : ℤ) := by
    simp [E', map_sub, degDiv_single]
  have hdeg_ge : (placeDeg v : ℤ) ≤ degDiv E := by
    have h0 := degDiv_nonneg_of_nonneg hE'_nn; omega
  have hE'_toNat : (degDiv E').toNat + placeDeg v = (degDiv E).toNat := by
    have h0 := degDiv_nonneg_of_nonneg hE'_nn
    have h1 := degDiv_nonneg_of_nonneg hE
    omega
  have hdim_lt : Module.finrank F (homSpace m E) < Module.finrank F (homSpace m E') := by
    rw [finrank_homSpace_eq m hE hm, finrank_homSpace_eq m hE'_nn (by omega)]
    have hpos := placeDeg_pos v
    omega
  have hlt_sub : homSpace m E < homSpace m E' :=
    lt_of_le_of_ne (homSpace_anti hE'_le) (fun heq => by rw [heq] at hdim_lt; omega)
  obtain ⟨g, hgE', hg_notE⟩ := IsConcreteLE.exists_of_lt hlt_sub
  have hg_ne : g ≠ 0 := fun h0 => hg_notE (by rw [h0]; exact Submodule.zero_mem _)
  have hq_ne : (Submodule.Quotient.mk g : V m F ⧸ homSpace m E) ≠ 0 := by
    rw [ne_eq, Submodule.Quotient.mk_eq_zero]; exact hg_notE
  have hmul_mem : mulV d m f g ∈ homSpace (d + m) E := by
    rw [mem_homSpace_iff]
    intro hfg p
    rw [divHom_mulV d m f g hf hg_ne hfg, Finsupp.add_apply]
    have h1 := (mem_homSpace_iff.mp hgE') hg_ne p
    simp only [E', Finsupp.sub_apply, Finsupp.single_apply] at h1
    by_cases hvp : v = p
    · subst hvp; simp only [↓reduceIte] at h1; omega
    · simp only [hvp, ↓reduceIte, sub_zero] at h1
      have h2 := divHom_nonneg d f hf p; simp only [Finsupp.zero_apply] at h2; omega
  have hq_zero : mulVQuot d m f E (Submodule.Quotient.mk g) = 0 := by
    rw [mulVQuot_mk, Submodule.Quotient.mk_eq_zero]; exact hmul_mem
  exact hq_ne (hinj (hq_zero.trans (map_zero _).symm))

/-- Canonical isomorphism `V m F ⧸ homSpace m (idealDiv I hI) ≃ₗ[F] QfAffRing F ⧸ I`
whenever `4 * m ≥ (degDiv (idealDiv I hI)).toNat + 7`. -/
noncomputable def homSpaceQuotEquivAffQuot (m : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {I : Ideal (QfAffRing F)} (hI : I ≠ ⊥)
    (hm : (degDiv (idealDiv I hI)).toNat + 7 ≤ 4 * m) :
    (V m F ⧸ homSpace m (idealDiv I hI)) ≃ₗ[F] (QfAffRing F ⧸ I) := by
  let τ : V m F →ₗ[F] (QfAffRing F ⧸ I) :=
    (Ideal.Quotient.mkₐ F I).toLinearMap.comp (toAffFunc m)
  have hker : LinearMap.ker τ = homSpace m (idealDiv I hI) := by
    ext v
    rw [LinearMap.mem_ker, mem_homSpace_idealDiv_iff hI m v]
    exact Ideal.Quotient.eq_zero_iff_mem
  let φ : (V m F ⧸ homSpace m (idealDiv I hI)) →ₗ[F] (QfAffRing F ⧸ I) :=
    Submodule.liftQ (homSpace m (idealDiv I hI)) τ (le_of_eq hker.symm)
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
  have hE_nn : 0 ≤ idealDiv I hI := fun v => by
    simp only [Finsupp.zero_apply]
    cases v with
    | inl w => rw [idealDiv_apply_fin]; exact Int.natCast_nonneg _
    | inr p => rw [idealDiv_apply_inf]
  have hfd_quot : FiniteDimensional F (QfAffRing F ⧸ I) := qfAffRing_quot_finite_of_ne_bot I hI
  have hdim_dom : Module.finrank F (V m F ⧸ homSpace m (idealDiv I hI)) =
      (degDiv (idealDiv I hI)).toNat := by
    have h := Submodule.finrank_quotient_add_finrank (homSpace m (idealDiv I hI))
    rw [finrank_homSpace_eq m hE_nn hm, Module.finrank_pi, card_reducedMon_eq m (by omega)] at h
    omega
  have hdim_cod : Module.finrank F (QfAffRing F ⧸ I) = (degDiv (idealDiv I hI)).toNat := by
    have h := degDiv_idealDiv_eq_finrank hI
    omega
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, hdim_dom, hdim_cod]
  exact LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

theorem homSpaceQuotEquivAffQuot_mk (m : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {I : Ideal (QfAffRing F)} (hI : I ≠ ⊥)
    (hm : (degDiv (idealDiv I hI)).toNat + 7 ≤ 4 * m) (v : V m F) :
    homSpaceQuotEquivAffQuot m hI hm (Submodule.Quotient.mk v) =
      Ideal.Quotient.mk I (toAffFunc m v) := rfl

theorem finrank_V_quot_homSpace (m : ℕ) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E : Stage2.Div F} (hE : 0 ≤ E) (hm : (degDiv E).toNat + 7 ≤ 4 * m) :
    Module.finrank F (V m F ⧸ homSpace m E) = (degDiv E).toNat := by
  have h := Submodule.finrank_quotient_add_finrank (homSpace m E)
  rw [finrank_homSpace_eq m hE hm, Module.finrank_pi, card_reducedMon_eq m (by omega)] at h
  omega

/-- **Master Matrix-Determinant Formula for `evalDiv`**:
For a purely affine effective divisor `E ≥ 0` disjoint from `divHom d A` and `divHom d B`,
and ANY `F`-bases `b1, b2` of `V m F ⧸ homSpace m E` and `V (d + m) F ⧸ homSpace (d + m) E`
(with `4 * m ≥ (degDiv E).toNat + 7`),
`evalDiv (A / B) E = det(toMatrix b1 b2 (mulVQuot A)) / det(toMatrix b1 b2 (mulVQuot B))`. -/
theorem evalDiv_divHomRatio_eq_det_ratio {d m : ℕ} {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {A B : V d F} (hA : A ≠ 0) (hB : B ≠ 0)
    {E : Stage2.Div F} (hE : 0 ≤ E) (hinf : ∀ p : InfPlace, E (Place.inf p) = 0)
    (hdisjA : Disjoint E.support (divHom d A hA).support)
    (hdisjB : Disjoint E.support (divHom d B hB).support)
    (hm : (degDiv E).toNat + 7 ≤ 4 * m)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b1 : Module.Basis ι F (V m F ⧸ homSpace m E))
    (b2 : Module.Basis ι F (V (d + m) F ⧸ homSpace (d + m) E)) :
    evalDiv (toFuncFieldUnit d A hA / toFuncFieldUnit d B hB) E =
      (LinearMap.toMatrix b1 b2 (mulVQuot d m A E)).det /
        (LinearMap.toMatrix b1 b2 (mulVQuot d m B E)).det := by
  obtain ⟨I, hI, rfl⟩ := exists_idealDiv_of_affine hE hinf
  have hm' : (degDiv (idealDiv I hI)).toNat + 7 ≤ 4 * (d + m) := by omega
  let e1 := homSpaceQuotEquivAffQuot m hI hm
  let e2 := homSpaceQuotEquivAffQuot (d + m) hI hm'
  have hcomm : ∀ f : V d F,
      e2.toLinearMap.comp (mulVQuot d m f (idealDiv I hI)) =
        (Algebra.lmul F (QfAffRing F ⧸ I) (Ideal.Quotient.mk I (toAffFunc d f))).comp
          e1.toLinearMap := fun f => by
    apply LinearMap.ext; intro q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Ideal.Quotient.mk I (toAffFunc (d + m) (mulV d m f v)) =
      Ideal.Quotient.mk I (toAffFunc d f) * Ideal.Quotient.mk I (toAffFunc m v)
    rw [toAffFunc_mulV, map_mul]
  let bI1 : Module.Basis ι F (QfAffRing F ⧸ I) := b1.map e1
  let bI2 : Module.Basis ι F (QfAffRing F ⧸ I) := b2.map e2
  let P : Matrix ι ι F := LinearMap.toMatrix bI1 bI2 LinearMap.id
  have hP_det : P.det ≠ 0 := by
    have hinv : P * LinearMap.toMatrix bI2 bI1 LinearMap.id = 1 := by
      rw [← LinearMap.toMatrix_comp bI2 bI1 bI2, LinearMap.id_comp, LinearMap.toMatrix_id]
    intro h0
    have := congrArg Matrix.det hinv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hmat : ∀ f : V d F,
      LinearMap.toMatrix b1 b2 (mulVQuot d m f (idealDiv I hI)) =
        P * LinearMap.toMatrix bI1 bI1
          (Algebra.lmul F (QfAffRing F ⧸ I) (Ideal.Quotient.mk I (toAffFunc d f))) := fun f => by
    have h1 : LinearMap.toMatrix b1 b2 (mulVQuot d m f (idealDiv I hI)) =
        LinearMap.toMatrix bI1 bI2
          (Algebra.lmul F (QfAffRing F ⧸ I) (Ideal.Quotient.mk I (toAffFunc d f))) := by
      ext i j
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      have hrepr : ∀ x : V (d + m) F ⧸ homSpace (d + m) (idealDiv I hI),
          b2.repr x i = bI2.repr (e2 x) i := fun x => by simp [bI2]
      rw [hrepr]
      have hbj : bI1 j = e1 (b1 j) := by simp [bI1]
      rw [hbj]
      exact congrArg (fun x => bI2.repr x i) (congrArg (fun L => L (b1 j)) (hcomm f))
    rw [h1, ← LinearMap.toMatrix_comp bI1 bI1 bI2, LinearMap.id_comp]
  have hdet_eq : ∀ f : V d F,
      (LinearMap.toMatrix b1 b2 (mulVQuot d m f (idealDiv I hI))).det =
        P.det * Algebra.norm F (Ideal.Quotient.mk I (toAffFunc d f)) := fun f => by
    rw [hmat f, Matrix.det_mul, LinearMap.det_toMatrix bI1, Algebra.norm_apply]
  rw [hdet_eq A, hdet_eq B, mul_div_mul_left _ _ hP_det,
    norm_quot_idealDiv_eq_evalDiv hI A B hA hB hdisjA hdisjB]

/-! ## Section 3: Field Base Change & Good-Reduction Valuation Vanishing -/

private lemma mkQ_sum {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (T : Finset ι) (f : ι → M) :
    (Submodule.Quotient.mk (∑ i ∈ T, f i) : M ⧸ S) = ∑ i ∈ T, Submodule.Quotient.mk (f i) :=
  map_sum S.mkQ f T

private lemma mapV_sum {d : ℕ} {R S ι : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (T : Finset ι) (f : ι → V d R) :
    mapV d φ (∑ i ∈ T, f i) = ∑ i ∈ T, mapV d φ (f i) := by
  induction T using Finset.induction_on with
  | empty => simp [mapV_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mapV_add, ih]

private lemma basis_pushforward_field {m : ℕ} {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    {E : Stage2.Div F} (hE : 0 ≤ E) (hm : (degDiv E).toNat + 3 ≤ m)
    {N : ℕ} (hN : N = (degDiv E).toNat)
    (b : Module.Basis (Fin N) F (V m F ⧸ homSpace m E))
    (u : Fin N → V m F) (hu : ∀ i, Submodule.Quotient.mk (u i) = b i) :
    ∃ bL : Module.Basis (Fin N) L (V m L ⧸ homSpace m (mapDiv φ E)),
      ∀ i, bL i = Submodule.Quotient.mk (mapV m φ (u i)) := by
  have hEL_nn : 0 ≤ mapDiv φ E := by
    rw [mapDiv, specDiv_of_nonneg (R := F) φ hE]; exact specEff_nonneg (R := F) φ hE
  have hEL_deg : degDiv (mapDiv φ E) = degDiv E := degDiv_mapDiv φ E
  have hsp_eq : specSubspace F φ m (homSpace m E) = homSpace m (mapDiv φ E) := by
    rw [mapDiv, specDiv_of_nonneg (R := F) φ hE]
    exact specSubspace_homSpace_eq (R := F) φ hE hm
  let fam : Fin N → V m L ⧸ homSpace m (mapDiv φ E) :=
    fun i => Submodule.Quotient.mk (mapV m φ (u i))
  have hspan : ⊤ ≤ Submodule.span L (Set.range fam) := by
    intro q _
    obtain ⟨vL, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hvL : vL = ∑ t : ReducedMon m, (vL t) • mapV m φ (Pi.single t (1 : F)) := by
      ext t'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mapV, Pi.single_apply]
      rw [Finset.sum_eq_single t']
      · simp
      · intro t _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ t') h
    rw [hvL, mkQ_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [Submodule.Quotient.mk_smul]
    refine Submodule.smul_mem _ _ ?_
    let e0 : V m F := Pi.single t (1 : F)
    have hdiff_F : e0 - ∑ i : Fin N, b.repr (Submodule.Quotient.mk e0) i • u i ∈ homSpace m E := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, mkQ_sum]
      simp_rw [Submodule.Quotient.mk_smul, hu]
      rw [b.sum_repr, sub_self]
    have hdiff_L : mapV m φ e0 - ∑ i : Fin N, φ (b.repr (Submodule.Quotient.mk e0) i) • mapV m φ (u i) ∈
        homSpace m (mapDiv φ E) := by
      rw [← hsp_eq]
      have h1 : mapV m φ (e0 - ∑ i : Fin N, b.repr (Submodule.Quotient.mk e0) i • u i) ∈
          specSubspace F φ m (homSpace m E) :=
        Submodule.subset_span ⟨_, hdiff_F, rfl⟩
      have h2 : mapV m φ (e0 - ∑ i : Fin N, b.repr (Submodule.Quotient.mk e0) i • u i) =
          mapV m φ e0 - ∑ i : Fin N, φ (b.repr (Submodule.Quotient.mk e0) i) • mapV m φ (u i) := by
        rw [show e0 - ∑ i : Fin N, b.repr (Submodule.Quotient.mk e0) i • u i =
            e0 + -(∑ i : Fin N, b.repr (Submodule.Quotient.mk e0) i • u i) from sub_eq_add_neg _ _,
          mapV_add, show mapV m φ (-(∑ i : Fin N, b.repr (Submodule.Quotient.mk e0) i • u i)) =
            -mapV m φ (∑ i : Fin N, b.repr (Submodule.Quotient.mk e0) i • u i) from by
              funext r; simp [mapV],
          ← sub_eq_add_neg, mapV_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => mapV_smul m φ _ _
      rwa [← h2]
    have hmk_eq : (Submodule.Quotient.mk (mapV m φ e0) : V m L ⧸ homSpace m (mapDiv φ E)) =
        ∑ i : Fin N, φ (b.repr (Submodule.Quotient.mk e0) i) • fam i := by
      rw [← sub_eq_zero]
      have hsum_mk : ∑ i : Fin N, φ (b.repr (Submodule.Quotient.mk e0) i) • fam i =
          Submodule.Quotient.mk (∑ i : Fin N, φ (b.repr (Submodule.Quotient.mk e0) i) • mapV m φ (u i)) := by
        rw [mkQ_sum]; simp_rw [Submodule.Quotient.mk_smul]; rfl
      rw [hsum_mk, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      exact hdiff_L
    rw [hmk_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcard : Fintype.card (Fin N) = Module.finrank L (V m L ⧸ homSpace m (mapDiv φ E)) := by
    rw [Fintype.card_fin, finrank_V_quot_homSpace m hEL_nn (by rw [hEL_deg]; omega), hEL_deg, hN]
  exact ⟨basisOfTopLeSpanOfCardEqFinrank fam hspan hcard, fun i => by simp [fam]⟩

private lemma divHom_linFormZ {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] :
    have hZ : (linFormV1 (0 : F) 0 1) ≠ 0 := by
      intro h0
      have hv := congrArg (fun v => evalV 1 v 1 1 1) h0
      rw [evalV_zero, evalV_linFormV1 (h := by unfold qfPoly; ring)] at hv
      norm_num at hv
    divHom 1 (linFormV1 (0 : F) 0 1) hZ = H_Z F := by
  intro hZ
  have haff : toAffFunc 1 (linFormV1 (0 : F) 0 1) = 1 := by
    have hmap : mapV 1 (algebraMap F (QfAffRing F)) (linFormV1 (0 : F) 0 1) =
        linFormV1 (0 : QfAffRing F) 0 1 := by
      simp [linFormV1, mapV_monToV]
    have hev : evalV 1 (linFormV1 (0 : QfAffRing F) 0 1) (affX F) (affY F) 1 = 1 := by
      rw [evalV_linFormV1 (h := qfPoly_affX_affY F)]; ring
    have hto : toAffFunc 1 (linFormV1 (0 : F) 0 1) =
        evalV 1 (mapV 1 (algebraMap F (QfAffRing F)) (linFormV1 (0 : F) 0 1)) (affX F) (affY F) 1 := by
      rw [toAffFunc_apply, evalV]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.smul_def, ← mul_assoc]
      simp only [mapV, one_pow, mul_one]
    rw [hto, hmap, hev]
  have hu : toFuncFieldUnit 1 (linFormV1 (0 : F) 0 1) hZ = 1 := by
    ext
    change algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc 1 (linFormV1 0 0 1)) = 1
    rw [haff, map_one]
  rw [divHom, hu, divFuncRaw_one, zero_add, one_smul]

/-- **Field Base-Change Compatibility of `evalDiv` on Homogeneous Ratios**:
For any field homomorphism `φ : F →+* L` and purely affine effective `E ≥ 0` disjoint from
`divHom d A` and `divHom d B`,
`φ (evalDiv (A / B) E) = evalDiv (φ(A) / φ(B)) (mapDiv φ E)`. -/
theorem map_evalDiv_divHomRatio {d : ℕ} {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    {A B : V d F} (hA : A ≠ 0) (hB : B ≠ 0)
    {E : Stage2.Div F} (hE : 0 ≤ E) (hinf : ∀ p : InfPlace, E (Place.inf p) = 0)
    (hdisjA : Disjoint E.support (divHom d A hA).support)
    (hdisjB : Disjoint E.support (divHom d B hB).support) :
    have hAL : mapV d φ A ≠ 0 := fun h0 => hA (by
      ext m; exact φ.injective ((congrFun h0 m).trans (map_zero φ).symm))
    have hBL : mapV d φ B ≠ 0 := fun h0 => hB (by
      ext m; exact φ.injective ((congrFun h0 m).trans (map_zero φ).symm))
    φ (evalDiv (toFuncFieldUnit d A hA / toFuncFieldUnit d B hB) E) =
      evalDiv (toFuncFieldUnit d (mapV d φ A) hAL / toFuncFieldUnit d (mapV d φ B) hBL)
        (mapDiv φ E) := by
  intro hAL hBL
  let N : ℕ := (degDiv E).toNat
  let m : ℕ := N + 3
  have hm3 : N + 3 ≤ m := le_rfl
  have hm7 : N + 7 ≤ 4 * m := by dsimp only [m]; omega
  have hEL_nn : 0 ≤ mapDiv φ E := by
    rw [mapDiv, specDiv_of_nonneg (R := F) φ hE]; exact specEff_nonneg (R := F) φ hE
  have hEL_deg : degDiv (mapDiv φ E) = degDiv E := degDiv_mapDiv φ E
  have hdim1 : Module.finrank F (V m F ⧸ homSpace m E) = N := finrank_V_quot_homSpace m hE hm7
  have hdim2 : Module.finrank F (V (d + m) F ⧸ homSpace (d + m) E) = N :=
    finrank_V_quot_homSpace (d + m) hE (by omega)
  have hdimZ : Module.finrank F (V (1 + m) F ⧸ homSpace (1 + m) E) = N :=
    finrank_V_quot_homSpace (1 + m) hE (by omega)
  let b1 : Module.Basis (Fin N) F (V m F ⧸ homSpace m E) :=
    (Module.finBasis F _).reindex (finCongr hdim1)
  let b2 : Module.Basis (Fin N) F (V (d + m) F ⧸ homSpace (d + m) E) :=
    (Module.finBasis F _).reindex (finCongr hdim2)
  let bZ : Module.Basis (Fin N) F (V (1 + m) F ⧸ homSpace (1 + m) E) :=
    (Module.finBasis F _).reindex (finCongr hdimZ)
  let u1 : Fin N → V m F := fun i => Classical.choose (Submodule.Quotient.mk_surjective _ (b1 i))
  have hu1 : ∀ i, Submodule.Quotient.mk (u1 i) = b1 i :=
    fun i => Classical.choose_spec (Submodule.Quotient.mk_surjective _ (b1 i))
  let u2 : Fin N → V (d + m) F := fun i => Classical.choose (Submodule.Quotient.mk_surjective _ (b2 i))
  have hu2 : ∀ i, Submodule.Quotient.mk (u2 i) = b2 i :=
    fun i => Classical.choose_spec (Submodule.Quotient.mk_surjective _ (b2 i))
  let uZ : Fin N → V (1 + m) F := fun i => Classical.choose (Submodule.Quotient.mk_surjective _ (bZ i))
  have huZ : ∀ i, Submodule.Quotient.mk (uZ i) = bZ i :=
    fun i => Classical.choose_spec (Submodule.Quotient.mk_surjective _ (bZ i))
  obtain ⟨b1L, hb1L⟩ := basis_pushforward_field φ hE hm3 rfl b1 u1 hu1
  obtain ⟨b2L, hb2L⟩ := basis_pushforward_field φ hE (by omega) rfl b2 u2 hu2
  obtain ⟨bZL, hbZL⟩ := basis_pushforward_field φ hE (by omega) rfl bZ uZ huZ
  -- Generic matrix base-change helper for `mulVQuot d0 m f E`
  have hmat_push : ∀ {d0 : ℕ} (f : V d0 F)
      (bT : Module.Basis (Fin N) F (V (d0 + m) F ⧸ homSpace (d0 + m) E))
      (uT : Fin N → V (d0 + m) F) (huT : ∀ i, Submodule.Quotient.mk (uT i) = bT i)
      (bTL : Module.Basis (Fin N) L (V (d0 + m) L ⧸ homSpace (d0 + m) (mapDiv φ E)))
      (hbTL : ∀ i, bTL i = Submodule.Quotient.mk (mapV (d0 + m) φ (uT i))),
      LinearMap.toMatrix b1L bTL (mulVQuot d0 m (mapV d0 φ f) (mapDiv φ E)) =
        (LinearMap.toMatrix b1 bT (mulVQuot d0 m f E)).map φ := by
    intro d0 f bT uT huT bTL hbTL
    have hsp_eq : specSubspace F φ (d0 + m) (homSpace (d0 + m) E) =
        homSpace (d0 + m) (mapDiv φ E) := by
      rw [mapDiv, specDiv_of_nonneg (R := F) φ hE]
      exact specSubspace_homSpace_eq (R := F) φ hE (by omega)
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
    set M := LinearMap.toMatrix b1 bT (mulVQuot d0 m f E)
    have hdiff_F : mulV d0 m f (u1 j) - ∑ k : Fin N, M k j • uT k ∈ homSpace (d0 + m) E := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, mkQ_sum]
      simp_rw [Submodule.Quotient.mk_smul, huT]
      have h1 : (Submodule.Quotient.mk (mulV d0 m f (u1 j)) : V (d0 + m) F ⧸ homSpace (d0 + m) E) =
          mulVQuot d0 m f E (b1 j) := by rw [← hu1 j]; rfl
      rw [h1]
      have h2 : ∑ k : Fin N, M k j • bT k = mulVQuot d0 m f E (b1 j) := by
        simpa only [M, LinearMap.toMatrix_apply] using bT.sum_repr (mulVQuot d0 m f E (b1 j))
      rw [h2, sub_self]
    have hdiff_L : mulV d0 m (mapV d0 φ f) (mapV m φ (u1 j)) -
        ∑ k : Fin N, φ (M k j) • mapV (d0 + m) φ (uT k) ∈ homSpace (d0 + m) (mapDiv φ E) := by
      rw [← hsp_eq]
      have h1 : mapV (d0 + m) φ (mulV d0 m f (u1 j) - ∑ k : Fin N, M k j • uT k) ∈
          specSubspace F φ (d0 + m) (homSpace (d0 + m) E) :=
        Submodule.subset_span ⟨_, hdiff_F, rfl⟩
      have h2 : mapV (d0 + m) φ (mulV d0 m f (u1 j) - ∑ k : Fin N, M k j • uT k) =
          mulV d0 m (mapV d0 φ f) (mapV m φ (u1 j)) -
            ∑ k : Fin N, φ (M k j) • mapV (d0 + m) φ (uT k) := by
        rw [show mulV d0 m f (u1 j) - ∑ k : Fin N, M k j • uT k =
            mulV d0 m f (u1 j) + -(∑ k : Fin N, M k j • uT k) from sub_eq_add_neg _ _,
          mapV_add, show mapV (d0 + m) φ (-(∑ k : Fin N, M k j • uT k)) =
            -mapV (d0 + m) φ (∑ k : Fin N, M k j • uT k) from by funext r; simp [mapV],
          ← sub_eq_add_neg, mapV_mulV, mapV_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ => mapV_smul (d0 + m) φ _ _
      rwa [← h2]
    have hrel_L : mulVQuot d0 m (mapV d0 φ f) (mapDiv φ E) (b1L j) =
        ∑ k : Fin N, φ (M k j) • bTL k := by
      rw [hb1L j, mulVQuot_mk, ← sub_eq_zero]
      have hsum : ∑ k : Fin N, φ (M k j) • bTL k =
          Submodule.Quotient.mk (∑ k : Fin N, φ (M k j) • mapV (d0 + m) φ (uT k)) := by
        rw [mkQ_sum]; simp_rw [Submodule.Quotient.mk_smul, hbTL]
      rw [hsum, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      exact hdiff_L
    rw [hrel_L, map_sum, Finset.sum_apply', Finset.sum_eq_single i]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bTL.repr_self, Finsupp.single_eq_same, mul_one]
      dsimp only [M]
      rw [LinearMap.toMatrix_apply]
    · intro k _ hki
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bTL.repr_self,
        Finsupp.single_eq_of_ne hki.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  -- Helper: injectivity of `mulVQuot` over `F` gives nonzero det over `F`, hence over `L`, hence disjointness!
  have hdisj_push : ∀ {d0 : ℕ} (f : V d0 F) (hf : f ≠ 0)
      (hfL : mapV d0 φ f ≠ 0)
      (bT : Module.Basis (Fin N) F (V (d0 + m) F ⧸ homSpace (d0 + m) E))
      (uT : Fin N → V (d0 + m) F) (huT : ∀ i, Submodule.Quotient.mk (uT i) = bT i)
      (bTL : Module.Basis (Fin N) L (V (d0 + m) L ⧸ homSpace (d0 + m) (mapDiv φ E)))
      (hbTL : ∀ i, bTL i = Submodule.Quotient.mk (mapV (d0 + m) φ (uT i))),
      Disjoint E.support (divHom d0 f hf).support →
      Disjoint (mapDiv φ E).support (divHom d0 (mapV d0 φ f) hfL).support := by
    intro d0 f hf hfL bT uT huT bTL hbTL hdisj
    have hinjF : Function.Injective (mulVQuot d0 m f E) :=
      mulVQuot_injective_of_disjoint hf hE hdisj
    have hbijF : Function.Bijective (mulVQuot d0 m f E) := by
      refine ⟨hinjF, ?_⟩
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hinjF, finrank_V_quot_homSpace m hE hm7,
        finrank_V_quot_homSpace (d0 + m) hE (by omega)]
    let eF := LinearEquiv.ofBijective (mulVQuot d0 m f E) hbijF
    have hdetF : (LinearMap.toMatrix b1 bT (mulVQuot d0 m f E)).det ≠ 0 := by
      have hinv : LinearMap.toMatrix b1 bT (mulVQuot d0 m f E) *
          LinearMap.toMatrix bT b1 eF.symm.toLinearMap = 1 := by
        rw [← LinearMap.toMatrix_comp bT b1 bT]
        have hcomp : (mulVQuot d0 m f E).comp eF.symm.toLinearMap = LinearMap.id := by
          apply LinearMap.ext; intro x; exact eF.apply_symm_apply x
        rw [hcomp, LinearMap.toMatrix_id]
      intro h0
      have := congrArg Matrix.det hinv
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    have hdetL : (LinearMap.toMatrix b1L bTL (mulVQuot d0 m (mapV d0 φ f) (mapDiv φ E))).det ≠ 0 := by
      rw [hmat_push f bT uT huT bTL hbTL]
      change (φ.mapMatrix (LinearMap.toMatrix b1 bT (mulVQuot d0 m f E))).det ≠ 0
      rw [← RingHom.map_det]
      exact (map_ne_zero_iff φ φ.injective).mpr hdetF
    have hinjL : Function.Injective (mulVQuot d0 m (mapV d0 φ f) (mapDiv φ E)) := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      have hmul0 : (LinearMap.toMatrix b1L bTL (mulVQuot d0 m (mapV d0 φ f) (mapDiv φ E))).mulVec
          (b1L.repr q) = 0 := by
        rw [LinearMap.toMatrix_mulVec_repr, hq, map_zero]; rfl
      have hvec0 : b1L.repr q = 0 :=
        Finsupp.ext fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetL hmul0) i
      exact b1L.repr.injective (hvec0.trans (map_zero _).symm)
    exact disjoint_of_mulVQuot_injective hfL hEL_nn (by rw [hEL_deg]; exact hm7) hinjL
  have hdisjAL : Disjoint (mapDiv φ E).support (divHom d (mapV d φ A) hAL).support :=
    hdisj_push A hA hAL b2 u2 hu2 b2L hb2L hdisjA
  have hdisjBL : Disjoint (mapDiv φ E).support (divHom d (mapV d φ B) hBL).support :=
    hdisj_push B hB hBL b2 u2 hu2 b2L hb2L hdisjB
  have hZ_F : (linFormV1 (0 : F) 0 1) ≠ 0 := by
    intro h0; have hv := congrArg (fun v => evalV 1 v 1 1 1) h0
    rw [evalV_zero, evalV_linFormV1 (h := by unfold qfPoly; ring)] at hv; norm_num at hv
  have hZ_L : mapV 1 φ (linFormV1 (0 : F) 0 1) ≠ 0 := fun h0 => hZ_F (by
    ext r; exact φ.injective ((congrFun h0 r).trans (map_zero φ).symm))
  have hdisjZ : Disjoint E.support (divHom 1 (linFormV1 (0 : F) 0 1) hZ_F).support := by
    rw [divHom_linFormZ, Finset.disjoint_left]
    intro v hvE hvH
    cases v with
    | inl w => exact (Finsupp.mem_support_iff.mp hvH) (H_Z_apply_fin w)
    | inr p => exact (Finsupp.mem_support_iff.mp hvE) (hinf p)
  have hdisjZL := hdisj_push (linFormV1 0 0 1) hZ_F hZ_L bZ uZ huZ bZL hbZL hdisjZ
  have hmapZ : mapV 1 φ (linFormV1 (0 : F) 0 1) = linFormV1 (0 : L) 0 1 := by
    simp [linFormV1, mapV_monToV]
  have hinfL : ∀ p : InfPlace, mapDiv φ E (Place.inf p) = 0 := fun p => by
    have hHZ_mem : Place.inf p ∈ (divHom 1 (mapV 1 φ (linFormV1 (0 : F) 0 1)) hZ_L).support := by
      have hdivZ : divHom 1 (mapV 1 φ (linFormV1 (0 : F) 0 1)) hZ_L = H_Z L := by
        have hcongr : ∀ {f g : V 1 L} (hf : f ≠ 0) (hg : g ≠ 0), f = g →
            divHom 1 f hf = divHom 1 g hg := by rintro _ _ _ _ rfl; rfl
        rw [hcongr hZ_L (by rwa [← hmapZ]) hmapZ]
        exact divHom_linFormZ
      rw [hdivZ, Finsupp.mem_support_iff]
      cases p <;> simp [H_Z_apply_P0, H_Z_apply_P1, H_Z_apply_P2]
    exact Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisjZL hHZ_mem)
  rw [evalDiv_divHomRatio_eq_det_ratio hA hB hE hinf hdisjA hdisjB hm7 b1 b2,
    evalDiv_divHomRatio_eq_det_ratio hAL hBL hEL_nn hinfL hdisjAL hdisjBL (by rw [hEL_deg]; exact hm7) b1L b2L,
    map_div₀, hmat_push A b2 u2 hu2 b2L hb2L, hmat_push B b2 u2 hu2 b2L hb2L]
  change φ _ / φ _ = (φ.mapMatrix _).det / (φ.mapMatrix _).det
  rw [← RingHom.map_det, ← RingHom.map_det]

/-- Base-change preserves disjointness of an effective divisor `E` from `divHom d f`. -/
theorem disjoint_mapDiv_divHom {d : ℕ} {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    {f : V d F} (hf : f ≠ 0) {E : Stage2.Div F} (hE : 0 ≤ E)
    (hdisj : Disjoint E.support (divHom d f hf).support) :
    have hfL : mapV d φ f ≠ 0 := fun h0 => hf (by
      ext r; exact φ.injective ((congrFun h0 r).trans (map_zero φ).symm))
    Disjoint (mapDiv φ E).support (divHom d (mapV d φ f) hfL).support := by
  intro hfL
  let N : ℕ := (degDiv E).toNat
  let m : ℕ := N + 3
  have hm7 : N + 7 ≤ 4 * m := by dsimp only [m]; omega
  have hEL_nn : 0 ≤ mapDiv φ E := by
    rw [mapDiv, specDiv_of_nonneg (R := F) φ hE]; exact specEff_nonneg (R := F) φ hE
  have hEL_deg : degDiv (mapDiv φ E) = degDiv E := degDiv_mapDiv φ E
  have hdim1 : Module.finrank F (V m F ⧸ homSpace m E) = N := finrank_V_quot_homSpace m hE hm7
  have hdim2 : Module.finrank F (V (d + m) F ⧸ homSpace (d + m) E) = N :=
    finrank_V_quot_homSpace (d + m) hE (by omega)
  let b1 : Module.Basis (Fin N) F (V m F ⧸ homSpace m E) :=
    (Module.finBasis F _).reindex (finCongr hdim1)
  let b2 : Module.Basis (Fin N) F (V (d + m) F ⧸ homSpace (d + m) E) :=
    (Module.finBasis F _).reindex (finCongr hdim2)
  let u1 : Fin N → V m F := fun i => Classical.choose (Submodule.Quotient.mk_surjective _ (b1 i))
  have hu1 : ∀ i, Submodule.Quotient.mk (u1 i) = b1 i :=
    fun i => Classical.choose_spec (Submodule.Quotient.mk_surjective _ (b1 i))
  let u2 : Fin N → V (d + m) F := fun i => Classical.choose (Submodule.Quotient.mk_surjective _ (b2 i))
  have hu2 : ∀ i, Submodule.Quotient.mk (u2 i) = b2 i :=
    fun i => Classical.choose_spec (Submodule.Quotient.mk_surjective _ (b2 i))
  obtain ⟨b1L, hb1L⟩ := basis_pushforward_field φ hE le_rfl rfl b1 u1 hu1
  obtain ⟨b2L, hb2L⟩ := basis_pushforward_field φ hE (by omega) rfl b2 u2 hu2
  have hsp_eq : specSubspace F φ (d + m) (homSpace (d + m) E) =
      homSpace (d + m) (mapDiv φ E) := by
    rw [mapDiv, specDiv_of_nonneg (R := F) φ hE]
    exact specSubspace_homSpace_eq (R := F) φ hE (by omega)
  have hmat : LinearMap.toMatrix b1L b2L (mulVQuot d m (mapV d φ f) (mapDiv φ E)) =
      (LinearMap.toMatrix b1 b2 (mulVQuot d m f E)).map φ := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
    set M := LinearMap.toMatrix b1 b2 (mulVQuot d m f E)
    have hdiff_F : mulV d m f (u1 j) - ∑ k : Fin N, M k j • u2 k ∈ homSpace (d + m) E := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, mkQ_sum]
      simp_rw [Submodule.Quotient.mk_smul, hu2]
      have h1 : (Submodule.Quotient.mk (mulV d m f (u1 j)) : V (d + m) F ⧸ homSpace (d + m) E) =
          mulVQuot d m f E (b1 j) := by rw [← hu1 j]; rfl
      rw [h1]
      have h2 : ∑ k : Fin N, M k j • b2 k = mulVQuot d m f E (b1 j) := by
        simpa only [M, LinearMap.toMatrix_apply] using b2.sum_repr (mulVQuot d m f E (b1 j))
      rw [h2, sub_self]
    have hdiff_L : mulV d m (mapV d φ f) (mapV m φ (u1 j)) -
        ∑ k : Fin N, φ (M k j) • mapV (d + m) φ (u2 k) ∈ homSpace (d + m) (mapDiv φ E) := by
      rw [← hsp_eq]
      have h1 : mapV (d + m) φ (mulV d m f (u1 j) - ∑ k : Fin N, M k j • u2 k) ∈
          specSubspace F φ (d + m) (homSpace (d + m) E) :=
        Submodule.subset_span ⟨_, hdiff_F, rfl⟩
      have h2 : mapV (d + m) φ (mulV d m f (u1 j) - ∑ k : Fin N, M k j • u2 k) =
          mulV d m (mapV d φ f) (mapV m φ (u1 j)) -
            ∑ k : Fin N, φ (M k j) • mapV (d + m) φ (u2 k) := by
        rw [show mulV d m f (u1 j) - ∑ k : Fin N, M k j • u2 k =
            mulV d m f (u1 j) + -(∑ k : Fin N, M k j • u2 k) from sub_eq_add_neg _ _,
          mapV_add, show mapV (d + m) φ (-(∑ k : Fin N, M k j • u2 k)) =
            -mapV (d + m) φ (∑ k : Fin N, M k j • u2 k) from by funext r; simp [mapV],
          ← sub_eq_add_neg, mapV_mulV, mapV_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ => mapV_smul (d + m) φ _ _
      rwa [← h2]
    have hrel_L : mulVQuot d m (mapV d φ f) (mapDiv φ E) (b1L j) =
        ∑ k : Fin N, φ (M k j) • b2L k := by
      rw [hb1L j, mulVQuot_mk, ← sub_eq_zero]
      have hsum : ∑ k : Fin N, φ (M k j) • b2L k =
          Submodule.Quotient.mk (∑ k : Fin N, φ (M k j) • mapV (d + m) φ (u2 k)) := by
        rw [mkQ_sum]; simp_rw [Submodule.Quotient.mk_smul, hb2L]
      rw [hsum, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      exact hdiff_L
    rw [hrel_L, map_sum, Finset.sum_apply', Finset.sum_eq_single i]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b2L.repr_self, Finsupp.single_eq_same, mul_one]
      dsimp only [M]
      rw [LinearMap.toMatrix_apply]
    · intro k _ hki
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b2L.repr_self,
        Finsupp.single_eq_of_ne hki.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hinjF : Function.Injective (mulVQuot d m f E) :=
    mulVQuot_injective_of_disjoint hf hE hdisj
  have hbijF : Function.Bijective (mulVQuot d m f E) := by
    refine ⟨hinjF, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinjF, finrank_V_quot_homSpace m hE hm7,
      finrank_V_quot_homSpace (d + m) hE (by omega)]
  let eF := LinearEquiv.ofBijective (mulVQuot d m f E) hbijF
  have hdetF : (LinearMap.toMatrix b1 b2 (mulVQuot d m f E)).det ≠ 0 := by
    have hinv : LinearMap.toMatrix b1 b2 (mulVQuot d m f E) *
        LinearMap.toMatrix b2 b1 eF.symm.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix_comp b2 b1 b2]
      have hcomp : (mulVQuot d m f E).comp eF.symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext; intro x; exact eF.apply_symm_apply x
      rw [hcomp, LinearMap.toMatrix_id]
    intro h0
    have := congrArg Matrix.det hinv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hdetL : (LinearMap.toMatrix b1L b2L (mulVQuot d m (mapV d φ f) (mapDiv φ E))).det ≠ 0 := by
    rw [hmat]
    change (φ.mapMatrix (LinearMap.toMatrix b1 b2 (mulVQuot d m f E))).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff φ φ.injective).mpr hdetF
  have hinjL : Function.Injective (mulVQuot d m (mapV d φ f) (mapDiv φ E)) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have hmul0 : (LinearMap.toMatrix b1L b2L (mulVQuot d m (mapV d φ f) (mapDiv φ E))).mulVec
        (b1L.repr q) = 0 := by
      rw [LinearMap.toMatrix_mulVec_repr, hq, map_zero]; rfl
    have hvec0 : b1L.repr q = 0 :=
      Finsupp.ext fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetL hmul0) i
    exact b1L.repr.injective (hvec0.trans (map_zero _).symm)
  exact disjoint_of_mulVQuot_injective hfL hEL_nn (by rw [hEL_deg]; exact hm7) hinjL

/-- Base-change preserves purely affine effective divisors. -/
theorem mapDiv_inf_eq_zero_of_affine {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    {E : Stage2.Div F} (hE : 0 ≤ E) (hinf : ∀ p : InfPlace, E (Place.inf p) = 0) :
    ∀ p : InfPlace, mapDiv φ E (Place.inf p) = 0 := by
  have hZ_F : (linFormV1 (0 : F) 0 1) ≠ 0 := by
    intro h0; have hv := congrArg (fun v => evalV 1 v 1 1 1) h0
    rw [evalV_zero, evalV_linFormV1 (h := by unfold qfPoly; ring)] at hv; norm_num at hv
  have hdisjZ : Disjoint E.support (divHom 1 (linFormV1 (0 : F) 0 1) hZ_F).support := by
    rw [divHom_linFormZ, Finset.disjoint_left]
    intro v hvE hvH
    cases v with
    | inl w => exact (Finsupp.mem_support_iff.mp hvH) (H_Z_apply_fin w)
    | inr p => exact (Finsupp.mem_support_iff.mp hvE) (hinf p)
  have hdisjZL := disjoint_mapDiv_divHom φ hZ_F hE hdisjZ
  have hmapZ : mapV 1 φ (linFormV1 (0 : F) 0 1) = linFormV1 (0 : L) 0 1 := by
    simp [linFormV1, mapV_monToV]
  intro p
  have hZ_L : mapV 1 φ (linFormV1 (0 : F) 0 1) ≠ 0 := fun h0 => hZ_F (by
    ext r; exact φ.injective ((congrFun h0 r).trans (map_zero φ).symm))
  have hHZ_mem : Place.inf p ∈ (divHom 1 (mapV 1 φ (linFormV1 (0 : F) 0 1)) hZ_L).support := by
    have hdivZ : divHom 1 (mapV 1 φ (linFormV1 (0 : F) 0 1)) hZ_L = H_Z L := by
      have hcongr : ∀ {f g : V 1 L} (hf : f ≠ 0) (hg : g ≠ 0), f = g →
          divHom 1 f hf = divHom 1 g hg := by rintro _ _ _ _ rfl; rfl
      rw [hcongr hZ_L (by rwa [← hmapZ]) hmapZ]
      exact divHom_linFormZ
    rw [hdivZ, Finsupp.mem_support_iff]
    cases p <;> simp [H_Z_apply_P0, H_Z_apply_P1, H_Z_apply_P2]
  exact Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisjZL hHZ_mem)

theorem disjoint_upstairs_of_redDiv_OK13 {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : OK13 →+* k) {D1 D2 : Stage2.Div K13} (h1 : 0 ≤ D1) (h2 : 0 ≤ D2)
    (hdisj : Disjoint (redDiv_OK13 φ D1).support (redDiv_OK13 φ D2).support) :
    Disjoint D1.support D2.support := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have hle1 : Finsupp.single v 1 ≤ D1 := fun p => by
    simp only [Finsupp.single_apply]
    by_cases h : v = p
    · subst h; simp only [↓reduceIte]
      have h0 := h1 v; simp only [Finsupp.zero_apply] at h0
      have hne := Finsupp.mem_support_iff.mp hv1; omega
    · simp only [h, ↓reduceIte]; exact h1 p
  have hle2 : Finsupp.single v 1 ≤ D2 := fun p => by
    simp only [Finsupp.single_apply]
    by_cases h : v = p
    · subst h; simp only [↓reduceIte]
      have h0 := h2 v; simp only [Finsupp.zero_apply] at h0
      have hne := Finsupp.mem_support_iff.mp hv2; omega
    · simp only [h, ↓reduceIte]; exact h2 p
  have hmono : ∀ {X Y : Stage2.Div K13}, X ≤ Y → redDiv_OK13 φ X ≤ redDiv_OK13 φ Y := fun {X Y} hXY => by
    have hnn : 0 ≤ Y - X := sub_nonneg.mpr hXY
    have hr : 0 ≤ redDiv_OK13 φ (Y - X) := by
      rw [redDiv_OK13, specDiv_of_nonneg (R := OK13) φ hnn]; exact specEff_nonneg (R := OK13) φ hnn
    rw [map_sub] at hr
    exact sub_nonneg.mp hr
  let R : Stage2.Div k := redDiv_OK13 φ (Finsupp.single v 1)
  have hR_nn : 0 ≤ R := by
    have hs : (0 : Stage2.Div K13) ≤ Finsupp.single v 1 := Finsupp.single_nonneg.mpr (by norm_num)
    rw [show R = redDiv_OK13 φ (Finsupp.single v 1) from rfl, redDiv_OK13,
      specDiv_of_nonneg (R := OK13) φ hs]
    exact specEff_nonneg (R := OK13) φ hs
  have hR_deg : degDiv R = (placeDeg v : ℤ) := by
    have hs : (0 : Stage2.Div K13) ≤ Finsupp.single v 1 := Finsupp.single_nonneg.mpr (by norm_num)
    rw [show R = redDiv_OK13 φ (Finsupp.single v 1) from rfl, redDiv_OK13,
      specDiv_of_nonneg (R := OK13) φ hs, degDiv_specEff (R := OK13) φ hs, degDiv_single, mul_one]
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, map_zero] at hR_deg; have := placeDeg_pos v; omega
  obtain ⟨u, hu⟩ : R.support.Nonempty := Finsupp.support_nonempty_iff.mpr hR_ne
  have hRu : 0 < R u := by
    have h0 := hR_nn u; simp only [Finsupp.zero_apply] at h0
    have hne := Finsupp.mem_support_iff.mp hu; omega
  have hu1 : u ∈ (redDiv_OK13 φ D1).support := by
    rw [Finsupp.mem_support_iff]
    have hle := hmono hle1 u
    dsimp only [R] at hRu; omega
  have hu2 : u ∈ (redDiv_OK13 φ D2).support := by
    rw [Finsupp.mem_support_iff]
    have hle := hmono hle2 u
    dsimp only [R] at hRu; omega
  exact Finset.disjoint_left.mp hdisj hu1 hu2

private lemma exists_denom_clear_OK13 (m : ℕ) (w : V m K13) :
    ∃ (t : OK13) (v : V m OK13), t ≠ 0 ∧ K13.ofOK t • w = mapV m K13.ofOK v := by
  let D : ℕ := ∏ r : ReducedMon m, K13.denom (w r)
  have hD_pos : 0 < D := Finset.prod_pos fun r _ => K13.denom_pos (w r)
  have hD_ok_ne : (D : OK13) ≠ 0 := by
    intro h0
    have ha := congrArg OK13.a h0
    simp only [OK13.natCast_a, OK13.zero_a] at ha
    omega
  let v : V m OK13 := fun r =>
    K13.numer (w r) * ((∏ s ∈ Finset.univ.erase r, K13.denom (w s) : ℕ) : OK13)
  refine ⟨(D : OK13), v, hD_ok_ne, ?_⟩
  funext r
  simp only [Pi.smul_apply, smul_eq_mul, mapV, v]
  have hD_split : D = K13.denom (w r) * ∏ s ∈ Finset.univ.erase r, K13.denom (w s) :=
    (Finset.mul_prod_erase Finset.univ (fun s => K13.denom (w s)) (Finset.mem_univ r)).symm
  have hnum := K13.ofOK_numer_eq_denom_mul (w r)
  rw [hD_split, Nat.cast_mul, map_mul, map_mul, hnum]
  ring

private lemma basis_lift_OK13 {m : ℕ} {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : OK13 →+* k) (hφ_surj : Function.Surjective φ)
    {E : Stage2.Div K13} (hE : 0 ≤ E) (hm : (degDiv E).toNat + 3 ≤ m) :
    let N := (degDiv E).toNat
    let Λ : Submodule OK13 (V m OK13) :=
      { carrier := {v | mapV m K13.ofOK v ∈ homSpace m E}, add_mem' := fun ha hb => by
          change mapV m K13.ofOK (_ + _) ∈ homSpace m E
          rw [mapV_add]; exact Submodule.add_mem _ ha hb
        zero_mem' := by
          change mapV m K13.ofOK 0 ∈ homSpace m E
          rw [mapV_zero]; exact Submodule.zero_mem _
        smul_mem' := fun r v hv => by
          change mapV m K13.ofOK (r • v) ∈ homSpace m E
          rw [mapV_smul]; exact Submodule.smul_mem _ _ hv }
    ∃ (bOK : Module.Basis (Fin N) OK13 (V m OK13 ⧸ Λ))
      (u : Fin N → V m OK13)
      (bK : Module.Basis (Fin N) K13 (V m K13 ⧸ homSpace m E))
      (bk : Module.Basis (Fin N) k (V m k ⧸ homSpace m (redDiv_OK13 φ E))),
      (∀ i, Submodule.Quotient.mk (u i) = bOK i) ∧
      (∀ i, bK i = Submodule.Quotient.mk (mapV m K13.ofOK (u i))) ∧
      (∀ i, bk i = Submodule.Quotient.mk (mapV m φ (u i))) := by
  intro N Λ
  let Q := V m OK13 ⧸ Λ
  have : Module.Finite OK13 (V m OK13) := inferInstance
  have : Module.Finite OK13 Q := Module.Finite.quotient OK13 Λ
  have : Module.IsTorsionFree OK13 Q := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r q hrq
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hrq
      rw [Submodule.Quotient.mk_eq_zero]
      change mapV m K13.ofOK (r • v) ∈ homSpace m E at hrq
      rw [mapV_smul] at hrq
      have hrK : K13.ofOK r ≠ 0 := by rwa [ne_eq, K13.ofOK_eq_zero_iff]
      have h1 := Submodule.smul_mem (homSpace m E) (K13.ofOK r)⁻¹ hrq
      rwa [inv_smul_smul₀ hrK] at h1
  have : Module.Free OK13 Q := Module.free_of_finite_type_torsion_free'
  let I := Module.Free.ChooseBasisIndex OK13 Q
  have : Fintype I := Module.Free.ChooseBasisIndex.fintype OK13 Q
  let b0 : Module.Basis I OK13 Q := Module.Free.chooseBasis OK13 Q
  let u0 : I → V m OK13 := fun i => Classical.choose (Submodule.Quotient.mk_surjective _ (b0 i))
  have hu0 : ∀ i, Submodule.Quotient.mk (u0 i) = b0 i :=
    fun i => Classical.choose_spec (Submodule.Quotient.mk_surjective _ (b0 i))
  -- Prove `u0_K` is a `K13`-basis of `V m K13 ⧸ homSpace m E`
  let famK : I → V m K13 ⧸ homSpace m E := fun i => Submodule.Quotient.mk (mapV m K13.ofOK (u0 i))
  have hliK : LinearIndependent K13 famK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ i : I, K13.denom (c i)
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => K13.denom_pos (c i)
    have hD_ok_ne : (D : OK13) ≠ 0 := by
      intro h0; have ha := congrArg OK13.a h0; simp only [OK13.natCast_a, OK13.zero_a] at ha; omega
    let a : I → OK13 := fun i =>
      K13.numer (c i) * ((∏ j ∈ Finset.univ.erase i, K13.denom (c j) : ℕ) : OK13)
    have ha_eq : ∀ i, K13.ofOK (a i) = K13.ofOK (D : OK13) * c i := fun i => by
      have hsplit : D = K13.denom (c i) * ∏ j ∈ Finset.univ.erase i, K13.denom (c j) :=
        (Finset.mul_prod_erase Finset.univ (fun j => K13.denom (c j)) (Finset.mem_univ i)).symm
      simp only [a, hsplit, Nat.cast_mul, map_mul, K13.ofOK_numer_eq_denom_mul (c i)]; ring
    have hsum0 : ∑ i : I, a i • b0 i = 0 := by
      have hmem : ∑ i : I, a i • u0 i ∈ Λ := by
        change mapV m K13.ofOK (∑ i : I, a i • u0 i) ∈ homSpace m E
        rw [mapV_sum]
        have hmk0 : (Submodule.Quotient.mk (∑ i : I, mapV m K13.ofOK (a i • u0 i)) :
            V m K13 ⧸ homSpace m E) = 0 := by
          rw [mkQ_sum]
          have hrew : ∑ i : I, (Submodule.Quotient.mk (mapV m K13.ofOK (a i • u0 i)) :
              V m K13 ⧸ homSpace m E) = K13.ofOK (D : OK13) • ∑ i : I, c i • famK i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mapV_smul, Submodule.Quotient.mk_smul, ha_eq i, mul_smul]
          rw [hrew, hc, smul_zero]
        exact (Submodule.Quotient.mk_eq_zero _).mp hmk0
      have h1 : (Submodule.Quotient.mk (∑ i : I, a i • u0 i) : Q) = 0 :=
        (Submodule.Quotient.mk_eq_zero Λ).mpr hmem
      rw [mkQ_sum] at h1
      simpa only [Submodule.Quotient.mk_smul, hu0] using h1
    have ha0 : ∀ i, a i = 0 := fun i => (Fintype.linearIndependent_iff.mp b0.linearIndependent) a hsum0 i
    intro i
    have hDK : K13.ofOK (D : OK13) ≠ 0 := by rwa [ne_eq, K13.ofOK_eq_zero_iff]
    have h1 := ha_eq i
    rw [ha0 i, map_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hDK
  have hspK : ⊤ ≤ Submodule.span K13 (Set.range famK) := by
    intro q _
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨t, v, ht, htv⟩ := exists_denom_clear_OK13 m w
    have hv_diff : v - ∑ i : I, b0.repr (Submodule.Quotient.mk v) i • u0 i ∈ Λ := by
      rw [← Submodule.Quotient.mk_eq_zero Λ, Submodule.Quotient.mk_sub, mkQ_sum]
      simp_rw [Submodule.Quotient.mk_smul, hu0]
      rw [b0.sum_repr, sub_self]
    have htK : K13.ofOK t ≠ 0 := by rwa [ne_eq, K13.ofOK_eq_zero_iff]
    have hw_eq : (Submodule.Quotient.mk w : V m K13 ⧸ homSpace m E) =
        ∑ i : I, ((K13.ofOK t)⁻¹ * K13.ofOK (b0.repr (Submodule.Quotient.mk v) i)) • famK i := by
      apply smul_right_injective (V m K13 ⧸ homSpace m E) htK
      dsimp only
      rw [← Submodule.Quotient.mk_smul, htv, Finset.smul_sum]
      have hrhs : ∑ i : I, K13.ofOK t • (((K13.ofOK t)⁻¹ * K13.ofOK (b0.repr (Submodule.Quotient.mk v) i)) • famK i) =
          Submodule.Quotient.mk (∑ i : I, K13.ofOK (b0.repr (Submodule.Quotient.mk v) i) • mapV m K13.ofOK (u0 i)) := by
        rw [mkQ_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_smul, ← mul_assoc, mul_inv_cancel₀ htK, one_mul, Submodule.Quotient.mk_smul]
      rw [hrhs, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      have h2 : mapV m K13.ofOK (v - ∑ i : I, b0.repr (Submodule.Quotient.mk v) i • u0 i) =
          mapV m K13.ofOK v - ∑ i : I, K13.ofOK (b0.repr (Submodule.Quotient.mk v) i) • mapV m K13.ofOK (u0 i) := by
        rw [show v - ∑ i : I, b0.repr (Submodule.Quotient.mk v) i • u0 i =
            v + -(∑ i : I, b0.repr (Submodule.Quotient.mk v) i • u0 i) from sub_eq_add_neg _ _,
          mapV_add, show mapV m K13.ofOK (-(∑ i : I, b0.repr (Submodule.Quotient.mk v) i • u0 i)) =
            -mapV m K13.ofOK (∑ i : I, b0.repr (Submodule.Quotient.mk v) i • u0 i) from by
              funext r; simp [mapV],
          ← sub_eq_add_neg, mapV_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => mapV_smul m K13.ofOK _ _
      rw [← h2]; exact hv_diff
    rw [hw_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bK0 : Module.Basis I K13 (V m K13 ⧸ homSpace m E) := Module.Basis.mk hliK hspK
  have hcardI : Fintype.card I = N := by
    rw [← Module.finrank_eq_card_basis bK0, finrank_V_quot_homSpace m hE (by omega)]
  let eFin : I ≃ Fin N := Fintype.equivFinOfCardEq hcardI
  let bOK : Module.Basis (Fin N) OK13 Q := b0.reindex eFin
  let u : Fin N → V m OK13 := fun i => u0 (eFin.symm i)
  let bK : Module.Basis (Fin N) K13 (V m K13 ⧸ homSpace m E) := bK0.reindex eFin
  have hu : ∀ i, Submodule.Quotient.mk (u i) = bOK i := fun i => by
    simp only [bOK, u, Module.Basis.reindex_apply, hu0]
  have hbK : ∀ i, bK i = Submodule.Quotient.mk (mapV m K13.ofOK (u i)) := fun i => by
    simp only [bK, bK0, u, Module.Basis.reindex_apply, Module.Basis.coe_mk, famK]
  -- Now prove `u_k` is a `k`-basis of `V m k ⧸ homSpace m (redDiv_OK13 φ E)`!
  have hEk_nn : 0 ≤ redDiv_OK13 φ E := by
    rw [redDiv_OK13, specDiv_of_nonneg (R := OK13) φ hE]; exact specEff_nonneg (R := OK13) φ hE
  have hEk_deg : degDiv (redDiv_OK13 φ E) = degDiv E := by
    rw [redDiv_OK13, specDiv_of_nonneg (R := OK13) φ hE, degDiv_specEff (R := OK13) φ hE]
  have hsp_eq : specSubspace OK13 φ m (homSpace m E) = homSpace m (redDiv_OK13 φ E) := by
    rw [redDiv_OK13, specDiv_of_nonneg (R := OK13) φ hE]
    exact specSubspace_homSpace_eq (R := OK13) φ hE hm
  let famk : Fin N → V m k ⧸ homSpace m (redDiv_OK13 φ E) :=
    fun i => Submodule.Quotient.mk (mapV m φ (u i))
  have hspk : ⊤ ≤ Submodule.span k (Set.range famk) := by
    intro q _
    obtain ⟨vk, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    let vOK : V m OK13 := fun r => Classical.choose (hφ_surj (vk r))
    have hvOK : mapV m φ vOK = vk := by
      ext r; exact Classical.choose_spec (hφ_surj (vk r))
    have hv_diff : vOK - ∑ i : Fin N, bOK.repr (Submodule.Quotient.mk vOK) i • u i ∈ Λ := by
      rw [← Submodule.Quotient.mk_eq_zero Λ, Submodule.Quotient.mk_sub, mkQ_sum]
      simp_rw [Submodule.Quotient.mk_smul, hu]
      rw [bOK.sum_repr, sub_self]
    have hdiff_k : vk - ∑ i : Fin N, φ (bOK.repr (Submodule.Quotient.mk vOK) i) • mapV m φ (u i) ∈
        homSpace m (redDiv_OK13 φ E) := by
      rw [← hsp_eq]
      have h1 : mapV m φ (vOK - ∑ i : Fin N, bOK.repr (Submodule.Quotient.mk vOK) i • u i) ∈
          specSubspace OK13 φ m (homSpace m E) :=
        Submodule.subset_span ⟨_, hv_diff, rfl⟩
      have h2 : mapV m φ (vOK - ∑ i : Fin N, bOK.repr (Submodule.Quotient.mk vOK) i • u i) =
          vk - ∑ i : Fin N, φ (bOK.repr (Submodule.Quotient.mk vOK) i) • mapV m φ (u i) := by
        rw [show vOK - ∑ i : Fin N, bOK.repr (Submodule.Quotient.mk vOK) i • u i =
            vOK + -(∑ i : Fin N, bOK.repr (Submodule.Quotient.mk vOK) i • u i) from sub_eq_add_neg _ _,
          mapV_add, show mapV m φ (-(∑ i : Fin N, bOK.repr (Submodule.Quotient.mk vOK) i • u i)) =
            -mapV m φ (∑ i : Fin N, bOK.repr (Submodule.Quotient.mk vOK) i • u i) from by
              funext r; simp [mapV],
          ← sub_eq_add_neg, hvOK, mapV_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => mapV_smul m φ _ _
      rwa [← h2]
    have hmk_eq : (Submodule.Quotient.mk vk : V m k ⧸ homSpace m (redDiv_OK13 φ E)) =
        ∑ i : Fin N, φ (bOK.repr (Submodule.Quotient.mk vOK) i) • famk i := by
      rw [← sub_eq_zero]
      have hsum : ∑ i : Fin N, φ (bOK.repr (Submodule.Quotient.mk vOK) i) • famk i =
          Submodule.Quotient.mk (∑ i : Fin N, φ (bOK.repr (Submodule.Quotient.mk vOK) i) • mapV m φ (u i)) := by
        rw [mkQ_sum]; simp_rw [Submodule.Quotient.mk_smul]; rfl
      rw [hsum, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      exact hdiff_k
    rw [hmk_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcardk : Fintype.card (Fin N) = Module.finrank k (V m k ⧸ homSpace m (redDiv_OK13 φ E)) := by
    rw [Fintype.card_fin, finrank_V_quot_homSpace m hEk_nn (by rw [hEk_deg]; omega), hEk_deg]
  let bk : Module.Basis (Fin N) k (V m k ⧸ homSpace m (redDiv_OK13 φ E)) :=
    basisOfTopLeSpanOfCardEqFinrank famk hspk hcardk
  exact ⟨bOK, u, bK, bk, hu, hbK, fun i => by simp [bk, famk]⟩

/-- For any prime `π` of `OK13` not associated to `√13`, `(13 : OK13) ∉ Ideal.span {π}`. -/
theorem thirteen_notMem_span_prime {π : OK13} (hπ : Prime π) (hπ13 : ¬ Associated π OK13.sqrt13) :
    (13 : OK13) ∉ Ideal.span ({π} : Set OK13) := by
  intro hmem
  rw [Ideal.mem_span_singleton] at hmem
  have hsq : π ∣ OK13.sqrt13 ^ 2 := by rwa [OK13.sqrt13_sq]
  have hdvd : π ∣ OK13.sqrt13 := hπ.dvd_of_dvd_pow hsq
  rcases hdvd with ⟨c, hc⟩
  have hcu : IsUnit c := by
    rcases OK13.prime_sqrt13.irreducible.isUnit_or_isUnit hc with h1 | h2
    · exact absurd h1 hπ.not_isUnit
    · exact h2
  rcases hcu with ⟨u, rfl⟩
  exact hπ13 ⟨u, hc.symm⟩

/-- **Good-Reduction Valuation Vanishing**:
For ANY prime `π` of `OK13`, surjective ring hom `φ : OK13 →+* k` into a field `k` with `(13 : k) ≠ 0`
and `ker φ = Ideal.span {π}`, primitive `A, B : V d OK13`, and effective `E : Stage2.Div K13`
whose reduction `Ē = redDiv_OK13 φ E` avoids `{P₀, P₁, P₂}`, `divHom d Ā`, and
`divHom d B̄`, we have `K13.valAt π (evalDiv (A / B) E) = 0`! -/
theorem valAt_evalDiv_divHomRatio_eq_zero {d : ℕ} {π : OK13} (hπ : Prime π)
    {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : OK13 →+* k) (hφ_surj : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span ({π} : Set OK13))
    {A B : V d OK13}
    {E : Stage2.Div K13} (hE : 0 ≤ E)
    (hA_bar : mapV d φ A ≠ 0) (hB_bar : mapV d φ B ≠ 0)
    (hinf_bar : ∀ p : InfPlace, redDiv_OK13 φ E (Place.inf p) = 0)
    (hdisjA_bar : Disjoint (redDiv_OK13 φ E).support (divHom d (mapV d φ A) hA_bar).support)
    (hdisjB_bar : Disjoint (redDiv_OK13 φ E).support (divHom d (mapV d φ B) hB_bar).support) :
    have hAK : mapV d K13.ofOK A ≠ 0 := fun h0 => hA_bar (by
      ext r; have hr := congrFun h0 r
      have hAr : A r = 0 := K13.ofOK_injective (hr.trans (map_zero _).symm)
      simp [mapV, hAr])
    have hBK : mapV d K13.ofOK B ≠ 0 := fun h0 => hB_bar (by
      ext r; have hr := congrFun h0 r
      have hBr : B r = 0 := K13.ofOK_injective (hr.trans (map_zero _).symm)
      simp [mapV, hBr])
    K13.valAt π (evalDiv (toFuncFieldUnit d (mapV d K13.ofOK A) hAK /
      toFuncFieldUnit d (mapV d K13.ofOK B) hBK) E) = 0 := by
  intro hAK hBK
  have hEk_nn : 0 ≤ redDiv_OK13 φ E := by
    rw [redDiv_OK13, specDiv_of_nonneg (R := OK13) φ hE]; exact specEff_nonneg (R := OK13) φ hE
  have hEk_deg : degDiv (redDiv_OK13 φ E) = degDiv E := by
    rw [redDiv_OK13, specDiv_of_nonneg (R := OK13) φ hE, degDiv_specEff (R := OK13) φ hE]
  have hredA : redDiv_OK13 φ (divHom d (mapV d K13.ofOK A) hAK) = divHom d (mapV d φ A) hA_bar :=
    specDiv_divHom_primitive (R := OK13) (K := K13) φ A hA_bar
  have hredB : redDiv_OK13 φ (divHom d (mapV d K13.ofOK B) hBK) = divHom d (mapV d φ B) hB_bar :=
    specDiv_divHom_primitive (R := OK13) (K := K13) φ B hB_bar
  have hdisjA : Disjoint E.support (divHom d (mapV d K13.ofOK A) hAK).support :=
    disjoint_upstairs_of_redDiv_OK13 φ hE (divHom_nonneg d (mapV d K13.ofOK A) hAK)
      (by rw [hredA]; exact hdisjA_bar)
  have hdisjB : Disjoint E.support (divHom d (mapV d K13.ofOK B) hBK).support :=
    disjoint_upstairs_of_redDiv_OK13 φ hE (divHom_nonneg d (mapV d K13.ofOK B) hBK)
      (by rw [hredB]; exact hdisjB_bar)
  have hZ_ok : mapV 1 φ (linFormV1 (0 : OK13) 0 1) ≠ 0 := by
    intro h0; have hv := congrArg (fun v => evalV 1 v 1 1 1) h0
    rw [evalV_zero, show mapV 1 φ (linFormV1 (0 : OK13) 0 1) = linFormV1 0 0 1 by
      simp [linFormV1, mapV_monToV],
      evalV_linFormV1 (h := by unfold qfPoly; ring)] at hv
    norm_num at hv
  have hZ_K : mapV 1 K13.ofOK (linFormV1 (0 : OK13) 0 1) ≠ 0 := fun h0 => hZ_ok (by
    ext r; have hr := congrFun h0 r
    have hZr : linFormV1 (0 : OK13) 0 1 r = 0 := K13.ofOK_injective (hr.trans (map_zero _).symm)
    simp [mapV, hZr])
  have hredZ : redDiv_OK13 φ (divHom 1 (mapV 1 K13.ofOK (linFormV1 (0 : OK13) 0 1)) hZ_K) =
      divHom 1 (mapV 1 φ (linFormV1 (0 : OK13) 0 1)) hZ_ok :=
    specDiv_divHom_primitive (R := OK13) (K := K13) φ (linFormV1 0 0 1) hZ_ok
  have hmapZ_k : mapV 1 φ (linFormV1 (0 : OK13) 0 1) = linFormV1 0 0 1 := by
    simp [linFormV1, mapV_monToV]
  have hmapZ_K : mapV 1 K13.ofOK (linFormV1 (0 : OK13) 0 1) = linFormV1 0 0 1 := by
    simp [linFormV1, mapV_monToV]
  have hdivZ_k : divHom 1 (mapV 1 φ (linFormV1 (0 : OK13) 0 1)) hZ_ok = H_Z k := by
    have hcongr : ∀ {f g : V 1 k} (hf : f ≠ 0) (hg : g ≠ 0), f = g →
        divHom 1 f hf = divHom 1 g hg := by rintro _ _ _ _ rfl; rfl
    rw [hcongr hZ_ok (by rwa [← hmapZ_k]) hmapZ_k]; exact divHom_linFormZ
  have hdivZ_K : divHom 1 (mapV 1 K13.ofOK (linFormV1 (0 : OK13) 0 1)) hZ_K = H_Z K13 := by
    have hcongr : ∀ {f g : V 1 K13} (hf : f ≠ 0) (hg : g ≠ 0), f = g →
        divHom 1 f hf = divHom 1 g hg := by rintro _ _ _ _ rfl; rfl
    rw [hcongr hZ_K (by rwa [← hmapZ_K]) hmapZ_K]; exact divHom_linFormZ
  have hdisjZ_bar : Disjoint (redDiv_OK13 φ E).support
      (divHom 1 (mapV 1 φ (linFormV1 (0 : OK13) 0 1)) hZ_ok).support := by
    rw [hdivZ_k, Finset.disjoint_left]
    intro v hvE hvH
    cases v with
    | inl w => exact (Finsupp.mem_support_iff.mp hvH) (H_Z_apply_fin w)
    | inr p => exact (Finsupp.mem_support_iff.mp hvE) (hinf_bar p)
  have hdisjZ_K : Disjoint E.support (divHom 1 (mapV 1 K13.ofOK (linFormV1 (0 : OK13) 0 1)) hZ_K).support :=
    disjoint_upstairs_of_redDiv_OK13 φ hE
      (divHom_nonneg 1 (mapV 1 K13.ofOK (linFormV1 (0 : OK13) 0 1)) hZ_K)
      (by rw [hredZ]; exact hdisjZ_bar)
  have hinf : ∀ p : InfPlace, E (Place.inf p) = 0 := fun p => by
    have hmem : Place.inf p ∈ (divHom 1 (mapV 1 K13.ofOK (linFormV1 (0 : OK13) 0 1)) hZ_K).support := by
      rw [hdivZ_K, Finsupp.mem_support_iff]
      cases p <;> simp [H_Z_apply_P0, H_Z_apply_P1, H_Z_apply_P2]
    exact Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisjZ_K hmem)
  -- Lift integral bases over `OK13` at degrees `m` and `d + m`
  let N : ℕ := (degDiv E).toNat
  let m : ℕ := N + 3
  have hm7 : N + 7 ≤ 4 * m := by dsimp only [m]; omega
  obtain ⟨b1OK, u1, b1K, b1k, hu1, hb1K, hb1k⟩ :=
    basis_lift_OK13 φ hφ_surj hE (m := m) le_rfl
  obtain ⟨b2OK, u2, b2K, b2k, hu2, hb2K, hb2k⟩ :=
    basis_lift_OK13 φ hφ_surj hE (m := d + m) (by omega)
  let Λ1 : Submodule OK13 (V m OK13) :=
    { carrier := {v | mapV m K13.ofOK v ∈ homSpace m E}, add_mem' := fun ha hb => by
        change mapV m K13.ofOK (_ + _) ∈ homSpace m E
        rw [mapV_add]; exact Submodule.add_mem _ ha hb
      zero_mem' := by
        change mapV m K13.ofOK 0 ∈ homSpace m E
        rw [mapV_zero]; exact Submodule.zero_mem _
      smul_mem' := fun r v hv => by
        change mapV m K13.ofOK (r • v) ∈ homSpace m E
        rw [mapV_smul]; exact Submodule.smul_mem _ _ hv }
  let Λ2 : Submodule OK13 (V (d + m) OK13) :=
    { carrier := {v | mapV (d + m) K13.ofOK v ∈ homSpace (d + m) E}, add_mem' := fun ha hb => by
        change mapV (d + m) K13.ofOK (_ + _) ∈ homSpace (d + m) E
        rw [mapV_add]; exact Submodule.add_mem _ ha hb
      zero_mem' := by
        change mapV (d + m) K13.ofOK 0 ∈ homSpace (d + m) E
        rw [mapV_zero]; exact Submodule.zero_mem _
      smul_mem' := fun r v hv => by
        change mapV (d + m) K13.ofOK (r • v) ∈ homSpace (d + m) E
        rw [mapV_smul]; exact Submodule.smul_mem _ _ hv }
  have hsp2_eq : specSubspace OK13 φ (d + m) (homSpace (d + m) E) =
      homSpace (d + m) (redDiv_OK13 φ E) := by
    rw [redDiv_OK13, specDiv_of_nonneg (R := OK13) φ hE]
    exact specSubspace_homSpace_eq (R := OK13) φ hE (by omega)
  -- Integral multiplication map `Q1 →ₗ[OK13] Q2` for any `f : V d OK13`
  let μOK : V d OK13 → ((V m OK13 ⧸ Λ1) →ₗ[OK13] (V (d + m) OK13 ⧸ Λ2)) := fun f =>
    Submodule.mapQ Λ1 Λ2 (mulV d m f) (by
      intro v hv
      change mapV (d + m) K13.ofOK (mulV d m f v) ∈ homSpace (d + m) E
      rw [mapV_mulV]
      have h1 : mulVQuot d m (mapV d K13.ofOK f) E (Submodule.Quotient.mk (mapV m K13.ofOK v)) = 0 := by
        have h0 : (Submodule.Quotient.mk (mapV m K13.ofOK v) : V m K13 ⧸ homSpace m E) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hv
        rw [h0, map_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mp h1)
  have hmat_K : ∀ f : V d OK13,
      LinearMap.toMatrix b1K b2K (mulVQuot d m (mapV d K13.ofOK f) E) =
        (LinearMap.toMatrix b1OK b2OK (μOK f)).map K13.ofOK := fun f => by
    apply Matrix.ext; intro i j
    rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
    set M := LinearMap.toMatrix b1OK b2OK (μOK f)
    have hdiff : mulV d m f (u1 j) - ∑ r : Fin N, M r j • u2 r ∈ Λ2 := by
      rw [← Submodule.Quotient.mk_eq_zero Λ2, Submodule.Quotient.mk_sub, mkQ_sum]
      simp_rw [Submodule.Quotient.mk_smul, hu2]
      have h1 : (Submodule.Quotient.mk (mulV d m f (u1 j)) : V (d + m) OK13 ⧸ Λ2) =
          μOK f (b1OK j) := by rw [← hu1 j]; rfl
      rw [h1]
      have h2 : ∑ r : Fin N, M r j • b2OK r = μOK f (b1OK j) := by
        simpa only [M, LinearMap.toMatrix_apply] using b2OK.sum_repr (μOK f (b1OK j))
      rw [h2, sub_self]
    have hrelK : mulVQuot d m (mapV d K13.ofOK f) E (b1K j) =
        ∑ r : Fin N, K13.ofOK (M r j) • b2K r := by
      rw [hb1K j, mulVQuot_mk, ← sub_eq_zero]
      have hsum : ∑ r : Fin N, K13.ofOK (M r j) • b2K r =
          Submodule.Quotient.mk (∑ r : Fin N, K13.ofOK (M r j) • mapV (d + m) K13.ofOK (u2 r)) := by
        rw [mkQ_sum]; simp_rw [Submodule.Quotient.mk_smul, hb2K]
      rw [hsum, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      have h2 : mapV (d + m) K13.ofOK (mulV d m f (u1 j) - ∑ r : Fin N, M r j • u2 r) =
          mulV d m (mapV d K13.ofOK f) (mapV m K13.ofOK (u1 j)) -
            ∑ r : Fin N, K13.ofOK (M r j) • mapV (d + m) K13.ofOK (u2 r) := by
        rw [show mulV d m f (u1 j) - ∑ r : Fin N, M r j • u2 r =
            mulV d m f (u1 j) + -(∑ r : Fin N, M r j • u2 r) from sub_eq_add_neg _ _,
          mapV_add, show mapV (d + m) K13.ofOK (-(∑ r : Fin N, M r j • u2 r)) =
            -mapV (d + m) K13.ofOK (∑ r : Fin N, M r j • u2 r) from by funext t; simp [mapV],
          ← sub_eq_add_neg, mapV_mulV, mapV_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ => mapV_smul (d + m) K13.ofOK _ _
      rw [← h2]; exact hdiff
    rw [hrelK, map_sum, Finset.sum_apply', Finset.sum_eq_single i]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b2K.repr_self, Finsupp.single_eq_same, mul_one]
      dsimp only [M]
      rw [LinearMap.toMatrix_apply]
    · intro r _ hri
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b2K.repr_self,
        Finsupp.single_eq_of_ne hri.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hmat_k : ∀ f : V d OK13,
      LinearMap.toMatrix b1k b2k (mulVQuot d m (mapV d φ f) (redDiv_OK13 φ E)) =
        (LinearMap.toMatrix b1OK b2OK (μOK f)).map φ := fun f => by
    apply Matrix.ext; intro i j
    rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
    set M := LinearMap.toMatrix b1OK b2OK (μOK f)
    have hdiff : mulV d m f (u1 j) - ∑ r : Fin N, M r j • u2 r ∈ Λ2 := by
      rw [← Submodule.Quotient.mk_eq_zero Λ2, Submodule.Quotient.mk_sub, mkQ_sum]
      simp_rw [Submodule.Quotient.mk_smul, hu2]
      have h1 : (Submodule.Quotient.mk (mulV d m f (u1 j)) : V (d + m) OK13 ⧸ Λ2) =
          μOK f (b1OK j) := by rw [← hu1 j]; rfl
      rw [h1]
      have h2 : ∑ r : Fin N, M r j • b2OK r = μOK f (b1OK j) := by
        simpa only [M, LinearMap.toMatrix_apply] using b2OK.sum_repr (μOK f (b1OK j))
      rw [h2, sub_self]
    have hrelk : mulVQuot d m (mapV d φ f) (redDiv_OK13 φ E) (b1k j) =
        ∑ r : Fin N, φ (M r j) • b2k r := by
      rw [hb1k j, mulVQuot_mk, ← sub_eq_zero]
      have hsum : ∑ r : Fin N, φ (M r j) • b2k r =
          Submodule.Quotient.mk (∑ r : Fin N, φ (M r j) • mapV (d + m) φ (u2 r)) := by
        rw [mkQ_sum]; simp_rw [Submodule.Quotient.mk_smul, hb2k]
      rw [hsum, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, ← hsp2_eq]
      have h1 : mapV (d + m) φ (mulV d m f (u1 j) - ∑ r : Fin N, M r j • u2 r) ∈
          specSubspace OK13 φ (d + m) (homSpace (d + m) E) :=
        Submodule.subset_span ⟨_, hdiff, rfl⟩
      have h2 : mapV (d + m) φ (mulV d m f (u1 j) - ∑ r : Fin N, M r j • u2 r) =
          mulV d m (mapV d φ f) (mapV m φ (u1 j)) -
            ∑ r : Fin N, φ (M r j) • mapV (d + m) φ (u2 r) := by
        rw [show mulV d m f (u1 j) - ∑ r : Fin N, M r j • u2 r =
            mulV d m f (u1 j) + -(∑ r : Fin N, M r j • u2 r) from sub_eq_add_neg _ _,
          mapV_add, show mapV (d + m) φ (-(∑ r : Fin N, M r j • u2 r)) =
            -mapV (d + m) φ (∑ r : Fin N, M r j • u2 r) from by funext t; simp [mapV],
          ← sub_eq_add_neg, mapV_mulV, mapV_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ => mapV_smul (d + m) φ _ _
      rwa [← h2]
    rw [hrelk, map_sum, Finset.sum_apply', Finset.sum_eq_single i]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b2k.repr_self, Finsupp.single_eq_same, mul_one]
      dsimp only [M]
      rw [LinearMap.toMatrix_apply]
    · intro r _ hri
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b2k.repr_self,
        Finsupp.single_eq_of_ne hri.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hdet_not_dvd : ∀ (f : V d OK13) (hf_bar : mapV d φ f ≠ 0),
      Disjoint (redDiv_OK13 φ E).support (divHom d (mapV d φ f) hf_bar).support →
      (LinearMap.toMatrix b1OK b2OK (μOK f)).det ≠ 0 ∧
        multiplicity π (LinearMap.toMatrix b1OK b2OK (μOK f)).det = 0 := by
    intro f hf_bar hdisj_bar
    have hinj := mulVQuot_injective_of_disjoint (m := m) hf_bar hEk_nn hdisj_bar
    have hbij : Function.Bijective (mulVQuot d m (mapV d φ f) (redDiv_OK13 φ E)) := by
      refine ⟨hinj, ?_⟩
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hinj,
        finrank_V_quot_homSpace m hEk_nn (by rw [hEk_deg]; exact hm7),
        finrank_V_quot_homSpace (d + m) hEk_nn (by rw [hEk_deg]; omega)]
    let ef := LinearEquiv.ofBijective _ hbij
    have hdetk : (LinearMap.toMatrix b1k b2k (mulVQuot d m (mapV d φ f) (redDiv_OK13 φ E))).det ≠ 0 := by
      have hinv : LinearMap.toMatrix b1k b2k (mulVQuot d m (mapV d φ f) (redDiv_OK13 φ E)) *
          LinearMap.toMatrix b2k b1k ef.symm.toLinearMap = 1 := by
        rw [← LinearMap.toMatrix_comp b2k b1k b2k]
        have hcomp : (mulVQuot d m (mapV d φ f) (redDiv_OK13 φ E)).comp ef.symm.toLinearMap = LinearMap.id := by
          apply LinearMap.ext; intro x; exact ef.apply_symm_apply x
        rw [hcomp, LinearMap.toMatrix_id]
      intro h0
      have := congrArg Matrix.det hinv
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    rw [hmat_k f] at hdetk
    have hφ_det : φ (LinearMap.toMatrix b1OK b2OK (μOK f)).det ≠ 0 := by
      rwa [RingHom.map_det]
    have hne0 : (LinearMap.toMatrix b1OK b2OK (μOK f)).det ≠ 0 :=
      fun h0 => hφ_det (by rw [h0, map_zero])
    have hndvd : ¬ (π ∣ (LinearMap.toMatrix b1OK b2OK (μOK f)).det) := by
      intro hdvd
      apply hφ_det
      have hmem : (LinearMap.toMatrix b1OK b2OK (μOK f)).det ∈ RingHom.ker φ := by
        rw [hker]; exact Ideal.mem_span_singleton.mpr hdvd
      exact hmem
    exact ⟨hne0, multiplicity_eq_zero_of_not_dvd hndvd⟩
  obtain ⟨hdetA_ne, hmulA⟩ := hdet_not_dvd A hA_bar hdisjA_bar
  obtain ⟨hdetB_ne, hmulB⟩ := hdet_not_dvd B hB_bar hdisjB_bar
  have heval_eq : evalDiv (toFuncFieldUnit d (mapV d K13.ofOK A) hAK /
      toFuncFieldUnit d (mapV d K13.ofOK B) hBK) E =
      K13.ofOK (LinearMap.toMatrix b1OK b2OK (μOK A)).det /
        K13.ofOK (LinearMap.toMatrix b1OK b2OK (μOK B)).det := by
    rw [evalDiv_divHomRatio_eq_det_ratio hAK hBK hE hinf hdisjA hdisjB hm7 b1K b2K,
      hmat_K A, hmat_K B]
    change (K13.ofOK.mapMatrix _).det / (K13.ofOK.mapMatrix _).det = _
    rw [← RingHom.map_det, ← RingHom.map_det]
  rw [K13.valAt_eq_of_eq_div hπ hdetA_ne hdetB_ne heval_eq, hmulA, hmulB]
  norm_num

end Stage3
end BdmtvSplitCartan13
