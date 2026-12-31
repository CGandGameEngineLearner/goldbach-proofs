import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeData

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 2: Base-Change Injectivity & Function Field `T2FuncField` of the Hecke Correspondence `T₂`

Constructs:
1. `mapPic0_injective`: for ANY field homomorphism `φ : F →+* L` with `(13 : F) ≠ 0`,
   `mapPic0 φ : Pic0 F →+ Pic0 L` is injective.
2. `mapAff`, `mapFunc`, `mapFuncU` lifting `φ : F →+* L` to `QfAffRing` and `QfFuncField`,
   with `mapDiv_divFuncRaw : mapDiv φ (divFuncRaw f) = divFuncRaw (mapFuncU φ f)`.
3. For any field `F` of characteristic `0` (`[Field F] [CharZero F]`):
   - The monic cubic `t2PolyK F : Polynomial (QfFuncField F)` defining `Γ_{T₂}`, proved
     irreducible via Eisenstein valuation at `P₆ = (5/2, 3/2, 1)`.
   - The degree-3 separable field extension `T2FuncField F := AdjoinRoot (t2PolyK F)`,
     with both projections `t2Proj1, t2Proj2 : QfFuncField F →ₐ[F] T2FuncField F`,
     exact involution `t2Swap : T2FuncField F ≃ₐ[F] T2FuncField F` swapping `t2Proj1 ↔ t2Proj2`,
     and multiplicative norm `t2Norm F : (QfFuncField F)ˣ →* (QfFuncField F)ˣ`.
   - Functoriality `mapT2Func φ : T2FuncField F →+* T2FuncField L` and
     `mapFuncU_t2Norm : mapFuncU φ (t2Norm F g) = t2Norm L (mapFuncU φ g)`.
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Polynomial Classical

/-! ## Section 1: Injectivity of `mapPic0` and Function-Field Base Change `mapFunc` -/

private lemma mem_homSpace_iff_mul_Vk {d k : ℕ} (hk : 1 ≤ k) {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E : Div F} (f : V d F) :
    f ∈ homSpace d E ↔ ∀ q : V k F, mulV d k f q ∈ homSpace (d + k) E := by
  constructor
  · intro hf q hfq
    have hf0 : f ≠ 0 := by rintro rfl; exact hfq (by simp)
    have hq0 : q ≠ 0 := by rintro rfl; exact hfq (by simp)
    rw [divHom_mulV d k f q hf0 hq0 hfq]
    exact le_add_of_le_of_nonneg (hf hf0) (divHom_nonneg k q hq0)
  · intro hall hf0
    have htopk : (⊤ : Submodule F (V k F)) ≠ ⊥ := by
      intro hbot
      have hne : monToV k 0 0 k ≠ (0 : V k F) := by
        intro h0; have := congrFun h0 ⟨(0, 0, k), ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
        simp [monToV, redMonCoeff_of_reduced] at this
      exact hne (by have : monToV k 0 0 k ∈ (⊥ : Submodule F (V k F)) := hbot ▸ Submodule.mem_top; exact this)
    have hle_gcd : E - divHom d f hf0 ≤ gcdDiv k (⊤ : Submodule F (V k F)) htopk := by
      rw [le_gcdDiv_iff]
      intro q _ hq p
      have hfq : mulV d k f q ≠ 0 := mulV_ne_zero hf0 hq
      have h := hall q hfq p
      rw [divHom_mulV d k f q hf0 hq hfq] at h
      simp only [Finsupp.sub_apply, Finsupp.add_apply] at h ⊢
      omega
    intro p
    have hp := hle_gcd p
    rw [gcdDiv_eq_zero_top k hk] at hp
    simp only [Finsupp.sub_apply, Finsupp.zero_apply] at hp
    omega

private lemma exists_nonzero_of_finrank_pos' {F M : Type*} [Field F] [AddCommGroup M]
    [Module F M] {S : Submodule F M} (h : 0 < Module.finrank F S) : ∃ x ∈ S, x ≠ 0 := by
  have hne : S ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at h; exact lt_irrefl 0 h
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

private lemma mapV_single {d : ℕ} {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    (m : ReducedMon d) :
    mapV d φ (Pi.single m (1 : F)) = Pi.single m (1 : L) := by
  ext k
  by_cases h : k = m
  · subst h; simp [mapV]
  · simp [mapV, Pi.single_eq_of_ne h]

/-- Base-change vanishing lemma: if `E ≥ 0` on `Q_f / F` has `homSpace d E = ⊥`,
then `homSpace d (mapDiv φ E) = ⊥` over `L`! -/
theorem homSpace_mapDiv_eq_bot {d : ℕ} {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    {E : Div F} (hE : 0 ≤ E) (hbot : homSpace d E = ⊥) :
    homSpace d (mapDiv φ E) = ⊥ := by
  let k : ℕ := (degDiv E).toNat + 3
  have hk : 1 ≤ k := by dsimp [k]; omega
  let d2 : ℕ := d + k
  have hd2_ge : (degDiv E).toNat + 3 ≤ d2 := by dsimp [d2, k]; omega
  let S : Submodule F (V d2 F) := homSpace d2 E
  have hspec_S : specSubspace F φ d2 S = homSpace d2 (mapDiv φ E) := by
    rw [mapDiv, specDiv_of_nonneg (R := F) φ hE]
    exact specSubspace_homSpace_eq (R := F) φ hE hd2_ge
  let Q := V d2 F ⧸ S
  let bQ : Module.Basis (Fin (Module.finrank F Q)) F Q := Module.finBasis F Q
  let r := Module.finrank F Q
  let evalF : (ReducedMon k × Fin r) → V d2 F →ₗ[F] F :=
    fun p => (bQ.coord p.2).comp S.mkQ
  let T : V d F →ₗ[F] (ReducedMon k × Fin r → F) :=
    LinearMap.pi fun p => (evalF p).comp ((mulV d k).flip (Pi.single p.1 (1 : F)))
  have hT_inj : Function.Injective T := by
    rw [LinearMap.ker_eq_bot.symm, eq_bot_iff]
    intro f hf
    have hf_mem : f ∈ homSpace d E := by
      rw [mem_homSpace_iff_mul_Vk hk]
      intro q
      have hq : q = ∑ m : ReducedMon k, q m • Pi.single m (1 : F) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hq, map_sum]
      refine Submodule.sum_mem _ fun m _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      change mulV d k f (Pi.single m (1 : F)) ∈ S
      rw [← Submodule.Quotient.mk_eq_zero]
      apply bQ.repr.injective
      ext i
      have hi : (bQ.repr (S.mkQ (mulV d k f (Pi.single m (1 : F))))) i = 0 := congrFun hf (m, i)
      simpa [Submodule.mkQ_apply] using hi
    rwa [hbot] at hf_mem
  obtain ⟨R, hRT⟩ := LinearMap.exists_leftInverse_of_injective T (LinearMap.ker_eq_bot.mpr hT_inj)
  let bD := Pi.basisFun F (ReducedMon d)
  let bC := Pi.basisFun F (ReducedMon k × Fin r)
  let A : Matrix (ReducedMon k × Fin r) (ReducedMon d) F := LinearMap.toMatrix bD bC T
  let B : Matrix (ReducedMon d) (ReducedMon k × Fin r) F := LinearMap.toMatrix bC bD R
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix_comp bD bC bD R T, hRT, LinearMap.toMatrix_id]
  have hBA_L : (B.map φ) * (A.map φ) = 1 := by
    rw [← Matrix.map_mul, hBA, Matrix.map_one φ (map_zero φ) (map_one φ)]
  rw [eq_bot_iff]
  intro fL hfL
  let lamF : Fin r → ReducedMon d2 → F := fun i j => (bQ.coord i) (S.mkQ (Pi.single j (1 : F)))
  have hlamF_eval : ∀ (i : Fin r) (w : V d2 F),
      (bQ.coord i) (S.mkQ w) = ∑ j : ReducedMon d2, lamF i j * w j := by
    intro i w
    have hw : w = ∑ j : ReducedMon d2, w j • Pi.single j (1 : F) := by
      ext j'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  have hlamL_zero : ∀ (i : Fin r) (wL : V d2 L), wL ∈ homSpace d2 (mapDiv φ E) →
      ∑ j : ReducedMon d2, φ (lamF i j) * wL j = 0 := by
    intro i wL hwL
    rw [← hspec_S] at hwL
    refine Submodule.span_induction
      (p := fun wL _ => ∑ j : ReducedMon d2, φ (lamF i j) * wL j = 0) ?_ ?_ ?_ ?_ hwL
    · rintro _ ⟨w, hwS, rfl⟩
      have hwS' : w ∈ S := hwS
      have h0 : ∑ j : ReducedMon d2, lamF i j * w j = 0 := by
        rw [← hlamF_eval i w, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hwS', map_zero]
      have h1 := congrArg φ h0
      simpa [mapV, map_sum, map_mul] using h1
    · simp
    · intro x y _ _ hx hy
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro c x _ hx
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ j : ReducedMon d2, φ (lamF i j) * (c * x j)
          = c * ∑ j : ReducedMon d2, φ (lamF i j) * x j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [hx, mul_zero]
  have hAfL : (A.map φ).mulVec fL = 0 := by
    ext p
    rcases p with ⟨m, i⟩
    have hmul_mem : mulV d k fL (Pi.single m (1 : L)) ∈ homSpace d2 (mapDiv φ E) :=
      (mem_homSpace_iff_mul_Vk hk fL).mp hfL (Pi.single m (1 : L))
    have h0 := hlamL_zero i (mulV d k fL (Pi.single m (1 : L))) hmul_mem
    have hfL_sum : fL = ∑ j : ReducedMon d, fL j • Pi.single j (1 : L) := by
      ext j'; simp [Finset.sum_apply, Pi.single_apply]
    have hmul_expand : ∀ t : ReducedMon d2,
        mulV d k fL (Pi.single m (1 : L)) t =
          ∑ j : ReducedMon d, fL j * φ (mulV d k (Pi.single j (1 : F)) (Pi.single m (1 : F)) t) := by
      intro t
      conv_lhs => rw [hfL_sum]
      rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      have hmp := congrFun (mapV_mulV d k φ (Pi.single j (1 : F)) (Pi.single m (1 : F))) t
      rw [mapV_single, mapV_single] at hmp
      exact hmp.symm
    have hA_entry : ∀ j : ReducedMon d,
        A (m, i) j = ∑ t : ReducedMon d2, lamF i t * mulV d k (Pi.single j (1 : F)) (Pi.single m (1 : F)) t := by
      intro j
      change T (Pi.single j (1 : F)) (m, i) = _
      dsimp only [T, evalF, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.flip_apply]
      exact hlamF_eval i (mulV d k (Pi.single j (1 : F)) (Pi.single m (1 : F)))
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    calc ∑ j : ReducedMon d, φ (A (m, i) j) * fL j
        = ∑ j : ReducedMon d,
            (∑ t : ReducedMon d2, φ (lamF i t) * φ (mulV d k (Pi.single j (1 : F)) (Pi.single m (1 : F)) t)) *
              fL j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hA_entry j, map_sum]
            simp only [map_mul]
      _ = ∑ t : ReducedMon d2, φ (lamF i t) *
            ∑ j : ReducedMon d, fL j * φ (mulV d k (Pi.single j (1 : F)) (Pi.single m (1 : F)) t) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ t : ReducedMon d2, φ (lamF i t) * mulV d k fL (Pi.single m (1 : L)) t := by
            refine Finset.sum_congr rfl fun t _ => by rw [← hmul_expand t]
      _ = 0 := h0
  have hzero : fL = 0 := by
    have := congrArg ((B.map φ).mulVec) hAfL
    rwa [Matrix.mulVec_mulVec, hBA_L, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact hzero

/-- **Injectivity of Jacobian Base Change**: for ANY field homomorphism `φ : F →+* L` with
`(13 : F) ≠ 0` and `(13 : L) ≠ 0`, `mapPic0 φ : Pic0 F →+ Pic0 L` is injective! -/
theorem mapPic0_injective {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L) :
    Function.Injective (mapPic0 φ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    have hDdeg : degDiv D.1 = 0 := D.2
    have hD : (QuotientAddGroup.mk D : Pic0 F) = mkPic0 D.1 hDdeg := rfl
    rw [hD, mapDiv_mkPic0, mkPic0_eq_zero_iff] at hx
    rcases hx with ⟨g, hg⟩
    let A := divPosPart D.1
    let B := divNegPart D.1
    have hAB : D.1 = A - B := (divPosPart_sub_divNegPart D.1).symm
    have hA_nn : 0 ≤ A := divPosPart_nonneg D.1
    have hB_nn : 0 ≤ B := divNegPart_nonneg D.1
    have hB_deg_nn := degDiv_nonneg_of_nonneg hB_nn
    let d : ℕ := (degDiv B).toNat + 3
    have hdim_pos : 0 < Module.finrank F (homSpace d B) := by
      rw [finrank_homSpace_eq d hB_nn (by omega)]; omega
    obtain ⟨h, hh_mem, hh_ne⟩ := exists_nonzero_of_finrank_pos' hdim_pos
    let E : Div F := divHom d h hh_ne - B + A
    have hE_nn : 0 ≤ E := add_nonneg (sub_nonneg.mpr (hh_mem hh_ne)) hA_nn
    have hE_deg : degDiv E = 4 * (d : ℤ) := by
      have hdegAB : degDiv A - degDiv B = 0 := by rw [← map_sub, ← hAB]; exact hDdeg
      rw [show E = divHom d h hh_ne - B + A from rfl, map_add, map_sub, degDiv_divHom]
      omega
    have hhL_ne : mapV d φ h ≠ 0 := by
      intro h0; apply hh_ne; ext m
      exact φ.injective ((congrFun h0 m).trans (map_zero φ).symm)
    have hmapE_eq : mapDiv φ E = divHom d (mapV d φ h) hhL_ne + divFuncRaw g := by
      have hsub_eq : E = divHom d h hh_ne + D.1 := by simp only [E, hAB]; abel
      rw [hsub_eq, map_add, mapDiv_divHom φ h hh_ne, hg]
    have hgh_rr : g.val * toFuncField d (mapV d φ h) ∈ rrSpace (d • H_Z L) := by
      intro h0 p
      have hu : Units.mk0 (g.val * toFuncField d (mapV d φ h)) h0 = g * toFuncFieldUnit d (mapV d φ h) hhL_ne := by
        ext; rfl
      rw [hu, ordAt_mul]
      have hE_p : 0 ≤ mapDiv φ E p := by
        rw [mapDiv, specDiv_of_nonneg (R := F) φ hE_nn]
        exact specEff_nonneg (R := F) φ hE_nn p
      rw [hmapE_eq] at hE_p
      simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, nsmul_eq_mul] at hE_p ⊢
      omega
    obtain ⟨fL, hfL_eq⟩ := toFuncField_surj_rrSpace d hgh_rr
    have hfL_ne : fL ≠ 0 := fun h0 => mul_ne_zero g.ne_zero (toFuncFieldUnit d (mapV d φ h) hhL_ne).ne_zero
      (by change g.val * toFuncField d (mapV d φ h) = 0; rw [← hfL_eq, h0, map_zero])
    have hfL_mem : fL ∈ homSpace d (mapDiv φ E) := by
      intro hf0 p
      have hu : toFuncFieldUnit d fL hf0 = g * toFuncFieldUnit d (mapV d φ h) hhL_ne := by
        ext; exact hfL_eq
      rw [hmapE_eq, divHom, divHom]
      simp only [Finsupp.add_apply, divFuncRaw_apply, hu, ordAt_mul]
      omega
    have hhom_ne_bot : homSpace d E ≠ ⊥ := by
      intro hbot
      have hLbot := homSpace_mapDiv_eq_bot φ hE_nn hbot
      rw [hLbot, Submodule.mem_bot] at hfL_mem
      exact hfL_ne hfL_mem
    have hex_f : ∃ f ∈ homSpace d E, f ≠ 0 := by
      by_contra hall; push Not at hall
      exact hhom_ne_bot (eq_bot_iff.mpr fun f hf => hall f hf)
    rcases hex_f with ⟨f, hf_mem, hf_ne⟩
    have hEf : E = divHom d f hf_ne :=
      eq_of_le_of_degDiv_eq (hf_mem hf_ne) (by rw [hE_deg, degDiv_divHom])
    rw [hD, mkPic0_eq_zero_iff]
    refine ⟨toFuncFieldUnit d f hf_ne / toFuncFieldUnit d h hh_ne, ?_⟩
    have hD_eq : D.1 = divHom d f hf_ne - divHom d h hh_ne := by
      have hsub_eq : E = divHom d h hh_ne + D.1 := by simp only [E, hAB]; abel
      rw [← hEf, hsub_eq]; abel
    rw [hD_eq]
    ext p
    rw [divFuncRaw_apply, ordAt_div, divHom, divHom]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, divFuncRaw_apply]
    ring

/-! ### Function-Field Base Change `mapAff`, `mapFunc`, `mapFuncU` -/

/-- Ring homomorphism `QfAffRing F →+* QfAffRing L` induced by `φ : F →+* L`. -/
noncomputable def mapAff {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    QfAffRing F →+* QfAffRing L :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (qfPolyY L)).comp (Polynomial.mapRingHom φ))
    (affX L)
    (by
      have hQ := qfPoly_affX_affY L
      conv_lhs => arg 3; unfold qfPolyY
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_add,
        Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C]
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, map_add, map_sub,
        map_mul, map_pow, map_neg, map_one, map_ofNat]
      change (affX L) ^ 3 + (-(affY L) ^ 2 - 3) * (affX L) ^ 2 +
        ((affY L) ^ 3 + 2 * affY L + 1) * affX L + ((affY L) ^ 2 - 3 * affY L + 1) = 0
      unfold qfPoly at hQ
      linear_combination hQ)

theorem mapAff_of {F L : Type*} [Field F] [Field L] (φ : F →+* L) (p : Polynomial F) :
    mapAff φ (AdjoinRoot.of (qfPolyY F) p) = AdjoinRoot.of (qfPolyY L) (p.map φ) := by
  exact AdjoinRoot.lift_of _

theorem mapAff_affX {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    mapAff φ (affX F) = affX L := by simp [mapAff, affX]

theorem mapAff_affY {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    mapAff φ (affY F) = affY L := by simp [mapAff, affY]

theorem mapAff_algebraMap {F L : Type*} [Field F] [Field L] (φ : F →+* L) (c : F) :
    mapAff φ (algebraMap F (QfAffRing F) c) = algebraMap L (QfAffRing L) (φ c) := by
  change mapAff φ (AdjoinRoot.of (qfPolyY F) (Polynomial.C c)) =
    AdjoinRoot.of (qfPolyY L) (Polynomial.C (φ c))
  rw [mapAff_of, Polynomial.map_C]

theorem mapAff_injective {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    Function.Injective (mapAff φ) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  let pbF := AdjoinRoot.powerBasis' (qfPolyY_monic F)
  let pbL := AdjoinRoot.powerBasis' (qfPolyY_monic L)
  have hdimF : pbF.dim = 3 := by simp [pbF, qfPolyY_natDegree]
  have hdimL : pbL.dim = 3 := by simp [pbL, qfPolyY_natDegree]
  let bF : Module.Basis (Fin 3) (Polynomial F) (QfAffRing F) := pbF.basis.reindex (finCongr hdimF)
  let bL : Module.Basis (Fin 3) (Polynomial L) (QfAffRing L) := pbL.basis.reindex (finCongr hdimL)
  have hbF : ∀ i : Fin 3, bF i = (affX F) ^ (i : ℕ) := fun i => by
    have hgenF : pbF.gen = affX F := AdjoinRoot.powerBasis'_gen (qfPolyY_monic F)
    simp [bF, hgenF]
  have hbL : ∀ i : Fin 3, bL i = (affX L) ^ (i : ℕ) := fun i => by
    have hgenL : pbL.gen = affX L := AdjoinRoot.powerBasis'_gen (qfPolyY_monic L)
    simp [bL, hgenL]
  have ha_repr : a = ∑ i : Fin 3, (bF.repr a i) • bF i := (bF.sum_repr a).symm
  have hmap : mapAff φ a = ∑ i : Fin 3, (Polynomial.map φ (bF.repr a i)) • bL i := by
    conv_lhs => rw [ha_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbF i, hbL i, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, mapAff_affX]
    change mapAff φ (AdjoinRoot.of (qfPolyY F) (bF.repr a i)) * (affX L) ^ (i : ℕ) =
      AdjoinRoot.of (qfPolyY L) ((bF.repr a i).map φ) * (affX L) ^ (i : ℕ)
    rw [mapAff_of]
  rw [hmap] at ha
  have hzero : ∀ i : Fin 3, bF.repr a i = 0 := by
    intro i
    have hi : bL.repr (∑ k : Fin 3, (Polynomial.map φ (bF.repr a k)) • bL k) i = 0 := by
      rw [ha, map_zero]; rfl
    have hcoeff : bL.repr (∑ k : Fin 3, (Polynomial.map φ (bF.repr a k)) • bL k) i =
        Polynomial.map φ (bF.repr a i) := by
      rw [map_sum, Finset.sum_apply', Finset.sum_eq_single i]
      · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bL.repr_self, Finsupp.single_eq_same, mul_one]
      · intro k _ hki
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bL.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hki), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hcoeff] at hi
    exact Polynomial.map_injective φ φ.injective (by rwa [Polynomial.map_zero])
  rw [ha_repr]; simp [hzero]

/-- Field homomorphism `QfFuncField F →+* QfFuncField L` induced by `φ : F →+* L`. -/
noncomputable def mapFunc {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    QfFuncField F →+* QfFuncField L :=
  IsFractionRing.lift (A := QfAffRing F) (K := QfFuncField F)
    (g := (algebraMap (QfAffRing L) (QfFuncField L)).comp (mapAff φ))
    ((affToFuncField_injective L).comp (mapAff_injective φ))

theorem mapFunc_algebraMap_aff {F L : Type*} [Field F] [Field L] (φ : F →+* L) (a : QfAffRing F) :
    mapFunc φ (algebraMap (QfAffRing F) (QfFuncField F) a) =
      algebraMap (QfAffRing L) (QfFuncField L) (mapAff φ a) :=
  IsFractionRing.lift_algebraMap _ a

theorem mapFunc_algebraMap {F L : Type*} [Field F] [Field L] (φ : F →+* L) (c : F) :
    mapFunc φ (algebraMap F (QfFuncField F) c) = algebraMap L (QfFuncField L) (φ c) := by
  rw [IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F),
    mapFunc_algebraMap_aff, mapAff_algebraMap,
    ← IsScalarTower.algebraMap_apply L (QfAffRing L) (QfFuncField L)]

theorem mapAff_toAffFunc {d : ℕ} {F L : Type*} [Field F] [Field L] (φ : F →+* L) (v : V d F) :
    mapAff φ (toAffFunc d v) = toAffFunc d (mapV d φ v) := by
  simp only [toAffFunc_apply, map_sum, map_mul, map_pow, Algebra.smul_def,
    mapAff_algebraMap, mapAff_affX, mapAff_affY, mapV]

theorem mapFunc_toFuncField {d : ℕ} {F L : Type*} [Field F] [Field L] (φ : F →+* L) (v : V d F) :
    mapFunc φ (toFuncField d v) = toFuncField d (mapV d φ v) := by
  change mapFunc φ (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d v)) =
    algebraMap (QfAffRing L) (QfFuncField L) (toAffFunc d (mapV d φ v))
  rw [mapFunc_algebraMap_aff, mapAff_toAffFunc]

/-- Units homomorphism `(QfFuncField F)ˣ →* (QfFuncField L)ˣ` induced by `φ : F →+* L`. -/
noncomputable def mapFuncU {F L : Type*} [Field F] [Field L] (φ : F →+* L) :
    (QfFuncField F)ˣ →* (QfFuncField L)ˣ :=
  Units.map (mapFunc φ).toMonoidHom

theorem mapDiv_divFuncRaw {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L) (f : (QfFuncField F)ˣ) :
    mapDiv φ (divFuncRaw f) = divFuncRaw (mapFuncU φ f) := by
  let A := divPosPart (divFuncRaw f)
  let B := divNegPart (divFuncRaw f)
  have hAB : divFuncRaw f = A - B := (divPosPart_sub_divNegPart (divFuncRaw f)).symm
  have hB_nn : 0 ≤ B := divNegPart_nonneg (divFuncRaw f)
  have hB_deg_nn := degDiv_nonneg_of_nonneg hB_nn
  let d : ℕ := (degDiv B).toNat + 3
  have hdim_pos : 0 < Module.finrank F (homSpace d B) := by
    rw [finrank_homSpace_eq d hB_nn (by omega)]; omega
  obtain ⟨h, hh_mem, hh_ne⟩ := exists_nonzero_of_finrank_pos' hdim_pos
  have hf_h_mem : f.val * toFuncField d h ∈ rrSpace (d • H_Z F) := by
    intro h0 p
    have hu : Units.mk0 (f.val * toFuncField d h) h0 = f * toFuncFieldUnit d h hh_ne := by ext; rfl
    rw [hu, ordAt_mul]
    have hBh := hh_mem hh_ne p
    have hABp := congrFun (congrArg DFunLike.coe hAB) p
    have hAp : 0 ≤ A p := divPosPart_nonneg _ p
    simp only [divHom, Finsupp.add_apply, Finsupp.sub_apply, divFuncRaw_apply,
      Finsupp.smul_apply, nsmul_eq_mul] at hBh hABp ⊢
    omega
  obtain ⟨g, hg_eq⟩ := toFuncField_surj_rrSpace d hf_h_mem
  have hg_ne : g ≠ 0 := fun h0 => mul_ne_zero f.ne_zero (toFuncFieldUnit d h hh_ne).ne_zero
    (by change f.val * toFuncField d h = 0; rw [← hg_eq, h0, map_zero])
  have hf_u : f = toFuncFieldUnit d g hg_ne / toFuncFieldUnit d h hh_ne := by
    ext; exact eq_div_of_mul_eq (toFuncFieldUnit d h hh_ne).ne_zero hg_eq.symm
  have hdiv_f : divFuncRaw f = divHom d g hg_ne - divHom d h hh_ne := by
    rw [hf_u, div_eq_mul_inv, divFuncRaw_mul, divFuncRaw_inv]
    ext p; simp [divHom]; ring
  have hgL_ne : mapV d φ g ≠ 0 := fun h0 => hg_ne (by ext m; exact φ.injective ((congrFun h0 m).trans (map_zero φ).symm))
  have hhL_ne : mapV d φ h ≠ 0 := fun h0 => hh_ne (by ext m; exact φ.injective ((congrFun h0 m).trans (map_zero φ).symm))
  have hmap_f : mapFuncU φ f = toFuncFieldUnit d (mapV d φ g) hgL_ne / toFuncFieldUnit d (mapV d φ h) hhL_ne := by
    ext
    change mapFunc φ f.val = toFuncField d (mapV d φ g) / toFuncField d (mapV d φ h)
    rw [← mapFunc_toFuncField φ g, ← mapFunc_toFuncField φ h, ← map_div₀]
    congr 1
    exact eq_div_of_mul_eq (toFuncFieldUnit d h hh_ne).ne_zero hg_eq.symm
  rw [hdiv_f, map_sub, mapDiv_divHom φ g hg_ne, mapDiv_divHom φ h hh_ne, hmap_f,
    div_eq_mul_inv, divFuncRaw_mul, divFuncRaw_inv]
  ext p; simp [divHom]; ring

/-! ## Section 2: The Degree-3 Correspondence Function Field `T2FuncField F` (Characteristic 0) -/

private lemma map_qfPoly' {R S Φ : Type*} [CommRing R] [CommRing S]
    [FunLike Φ R S] [RingHomClass Φ R S] (f : Φ) (x y z : R) :
    f (qfPoly x y z) = qfPoly (f x) (f y) (f z) := by
  simp only [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma map_t2Den' {R S Φ : Type*} [CommRing R] [CommRing S]
    [FunLike Φ R S] [RingHomClass Φ R S] (f : Φ) (x y z : R) :
    f (t2Den x y z) = t2Den (f x) (f y) (f z) := by
  simp only [t2Den, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma map_t2E1z' {R S Φ : Type*} [CommRing R] [CommRing S]
    [FunLike Φ R S] [RingHomClass Φ R S] (f : Φ) (x y z : R) :
    f (t2E1z x y z) = t2E1z (f x) (f y) (f z) := by
  simp only [t2E1z, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma map_t2E2z' {R S Φ : Type*} [CommRing R] [CommRing S]
    [FunLike Φ R S] [RingHomClass Φ R S] (f : Φ) (x y z : R) :
    f (t2E2z x y z) = t2E2z (f x) (f y) (f z) := by
  simp only [t2E2z, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]

private lemma map_t2E3z' {R S Φ : Type*} [CommRing R] [CommRing S]
    [FunLike Φ R S] [RingHomClass Φ R S] (f : Φ) (x y z : R) :
    f (t2E3z x y z) = t2E3z (f x) (f y) (f z) := by
  simp only [t2E3z, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]

private lemma map_t2P0' {R S Φ : Type*} [CommRing R] [CommRing S]
    [FunLike Φ R S] [RingHomClass Φ R S] (f : Φ) (x y z : R) :
    f (t2P0 x y z) = t2P0 (f x) (f y) (f z) := by
  simp only [t2P0, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]

private lemma map_t2P1' {R S Φ : Type*} [CommRing R] [CommRing S]
    [FunLike Φ R S] [RingHomClass Φ R S] (f : Φ) (x y z : R) :
    f (t2P1 x y z) = t2P1 (f x) (f y) (f z) := by
  simp only [t2P1, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]

private lemma map_t2P2' {R S Φ : Type*} [CommRing R] [CommRing S]
    [FunLike Φ R S] [RingHomClass Φ R S] (f : Φ) (x y z : R) :
    f (t2P2 x y z) = t2P2 (f x) (f y) (f z) := by
  simp only [t2P2, map_add, map_sub, map_mul, map_pow, map_ofNat]

private lemma map_t2P3' {R S Φ : Type*} [CommRing R] [CommRing S]
    [FunLike Φ R S] [RingHomClass Φ R S] (f : Φ) (x y z : R) :
    f (t2P3 x y z) = t2P3 (f x) (f y) (f z) := by
  simp only [t2P3, map_add, map_sub, map_mul, map_pow, map_ofNat]

instance fact_thirteen_ne_zero_of_charZero (F : Type*) [Field F] [CharZero F] :
    Fact ((13 : F) ≠ 0) := ⟨by norm_num⟩

/-- Generic affine coordinates `X, Y` in `QfFuncField F`. -/
noncomputable def affXK (F : Type*) [Field F] : QfFuncField F :=
  algebraMap (QfAffRing F) (QfFuncField F) (affX F)

noncomputable def affYK (F : Type*) [Field F] : QfFuncField F :=
  algebraMap (QfAffRing F) (QfFuncField F) (affY F)

theorem qfPoly_affXK_affYK (F : Type*) [Field F] : qfPoly (affXK F) (affYK F) 1 = 0 := by
  have h := congrArg (algebraMap (QfAffRing F) (QfFuncField F)) (qfPoly_affX_affY F)
  rw [map_qfPoly', map_one, map_zero] at h
  exact h

theorem affXK_ne_zero (F : Type*) [Field F] : affXK F ≠ 0 := by
  intro h0
  have haff : affX F = 0 := affToFuncField_injective F (by rwa [map_zero])
  have hQ : qfPoly (1 : F) 0 1 = 0 := by unfold qfPoly; ring
  have h1 := congrArg (evAffPt (1 : F) 0 hQ) haff
  rw [evAffPt_affX, map_zero] at h1
  exact one_ne_zero h1

theorem t2Den_aff_ne_zero (F : Type*) [Field F] [CharZero F] :
    t2Den (affX F) (affY F) 1 ≠ 0 := by
  intro h0
  have hQ : qfPoly (1 : F) 0 1 = 0 := by unfold qfPoly; ring
  have h1 := congrArg (evAffPt (1 : F) 0 hQ) h0
  rw [map_t2Den', evAffPt_affX, evAffPt_affY, map_one, map_zero] at h1
  unfold t2Den at h1; norm_num at h1

theorem t2P3_aff_ne_zero (F : Type*) [Field F] [CharZero F] :
    t2P3 (affX F) (affY F) 1 ≠ 0 := by
  intro h0
  have hQ : qfPoly (1 : F) 0 1 = 0 := by unfold qfPoly; ring
  have h1 := congrArg (evAffPt (1 : F) 0 hQ) h0
  rw [map_t2P3', evAffPt_affX, evAffPt_affY, map_one, map_zero] at h1
  unfold t2P3 at h1; norm_num at h1

theorem t2E3z_aff_ne_zero (F : Type*) [Field F] [CharZero F] :
    t2E3z (affX F) (affY F) 1 ≠ 0 := by
  intro h0
  have hQ : qfPoly (1 : F) 0 1 = 0 := by unfold qfPoly; ring
  have h1 := congrArg (evAffPt (1 : F) 0 hQ) h0
  rw [map_t2E3z', evAffPt_affX, evAffPt_affY, map_one, map_zero] at h1
  unfold t2E3z at h1; norm_num at h1

theorem t2DenK_ne_zero (F : Type*) [Field F] [CharZero F] :
    t2Den (affXK F) (affYK F) 1 ≠ 0 := by
  intro h0
  apply t2Den_aff_ne_zero F
  apply affToFuncField_injective F
  rw [map_zero, map_t2Den', map_one]
  exact h0

theorem t2P3K_ne_zero (F : Type*) [Field F] [CharZero F] :
    t2P3 (affXK F) (affYK F) 1 ≠ 0 := by
  intro h0
  apply t2P3_aff_ne_zero F
  apply affToFuncField_injective F
  rw [map_zero, map_t2P3', map_one]
  exact h0

theorem t2E3zK_ne_zero (F : Type*) [Field F] [CharZero F] :
    t2E3z (affXK F) (affYK F) 1 ≠ 0 := by
  intro h0
  apply t2E3z_aff_ne_zero F
  apply affToFuncField_injective F
  rw [map_zero, map_t2E3z', map_one]
  exact h0

/-- The monic cubic polynomial `Z'^3 - (e₁/d) Z'^2 + (e₂/d) Z' - (e₃/d)` over `QfFuncField F`
defining the Hecke correspondence `Γ_{T₂}` in the primary chart. -/
noncomputable def t2PolyK (F : Type*) [Field F] : Polynomial (QfFuncField F) :=
  let d := t2Den (affXK F) (affYK F) 1
  Polynomial.X ^ 3
    - Polynomial.C (t2E1z (affXK F) (affYK F) 1 / d) * Polynomial.X ^ 2
    + Polynomial.C (t2E2z (affXK F) (affYK F) 1 / d) * Polynomial.X
    - Polynomial.C (t2E3z (affXK F) (affYK F) 1 / d)

theorem t2PolyK_monic (F : Type*) [Field F] : (t2PolyK F).Monic := by
  unfold t2PolyK
  have h1 : (Polynomial.X ^ 3 -
      Polynomial.C (t2E1z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) * Polynomial.X ^ 2 +
      Polynomial.C (t2E2z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) * Polynomial.X -
      Polynomial.C (t2E3z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) :
      Polynomial (QfFuncField F)) =
      Polynomial.X ^ 3 +
      (-Polynomial.C (t2E1z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) * Polynomial.X ^ 2 +
       Polynomial.C (t2E2z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) * Polynomial.X -
       Polynomial.C (t2E3z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1)) := by ring
  rw [h1]
  refine Polynomial.monic_X_pow_add ?_
  have hdeg2 : (-Polynomial.C (t2E1z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) * Polynomial.X ^ 2).degree < 3 := by
    calc (-Polynomial.C _ * Polynomial.X ^ 2).degree
        ≤ (-Polynomial.C _).degree + (Polynomial.X ^ 2).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 2 := add_le_add (by rw [Polynomial.degree_neg]; exact Polynomial.degree_C_le) (by simp)
      _ < 3 := by decide
  have hdeg1 : (Polynomial.C (t2E2z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) * Polynomial.X).degree < 3 := by
    calc (Polynomial.C _ * Polynomial.X).degree
        ≤ (Polynomial.C _).degree + (Polynomial.X).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
      _ < 3 := by decide
  have hdeg0 : (Polynomial.C (t2E3z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1)).degree < 3 :=
    lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  exact (Polynomial.degree_sub_le _ _).trans_lt
    (max_lt ((Polynomial.degree_add_le _ _).trans_lt (max_lt hdeg2 hdeg1)) hdeg0)

theorem t2PolyK_natDegree (F : Type*) [Field F] : (t2PolyK F).natDegree = 3 := by
  have hdeg2 : (-Polynomial.C (t2E1z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) * Polynomial.X ^ 2).degree < 3 := by
    calc (-Polynomial.C _ * Polynomial.X ^ 2).degree
        ≤ (-Polynomial.C _).degree + (Polynomial.X ^ 2).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 2 := add_le_add (by rw [Polynomial.degree_neg]; exact Polynomial.degree_C_le) (by simp)
      _ < 3 := by decide
  have hdeg1 : (Polynomial.C (t2E2z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) * Polynomial.X).degree < 3 := by
    calc (Polynomial.C _ * Polynomial.X).degree
        ≤ (Polynomial.C _).degree + (Polynomial.X).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
      _ < 3 := by decide
  have hdeg0 : (Polynomial.C (t2E3z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1)).degree < 3 :=
    lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hrest : (-Polynomial.C (t2E1z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) * Polynomial.X ^ 2 +
      Polynomial.C (t2E2z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) * Polynomial.X -
      Polynomial.C (t2E3z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1)).degree < (Polynomial.X ^ 3 : Polynomial (QfFuncField F)).degree := by
    rw [Polynomial.degree_X_pow]
    exact (Polynomial.degree_sub_le _ _).trans_lt
      (max_lt ((Polynomial.degree_add_le _ _).trans_lt (max_lt hdeg2 hdeg1)) hdeg0)
  have h1 : t2PolyK F = Polynomial.X ^ 3 +
      (-Polynomial.C (t2E1z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) * Polynomial.X ^ 2 +
       Polynomial.C (t2E2z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) * Polynomial.X -
       Polynomial.C (t2E3z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1)) := by
    unfold t2PolyK; ring
  rw [h1, Polynomial.natDegree_eq_of_degree_eq_some]
  rw [Polynomial.degree_add_eq_left_of_degree_lt hrest, Polynomial.degree_X_pow]

private lemma affPtSpectrum_asIdeal_le_span {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (x0 y0 : F) (hQ : qfPoly x0 y0 1 = 0) :
    (affPtSpectrum x0 y0 hQ).asIdeal ≤
      Ideal.span ({affX F - algebraMap F (QfAffRing F) x0,
        affY F - algebraMap F (QfAffRing F) y0} : Set (QfAffRing F)) := by
  set I := Ideal.span ({affX F - algebraMap F (QfAffRing F) x0,
    affY F - algebraMap F (QfAffRing F) y0} : Set (QfAffRing F))
  have hu : affX F - algebraMap F (QfAffRing F) x0 ∈ I := Ideal.subset_span (by simp)
  have hv : affY F - algebraMap F (QfAffRing F) y0 ∈ I := Ideal.subset_span (by simp)
  have hmem : ∀ r : QfAffRing F, r - algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ r) ∈ I := by
    have hmul : ∀ a b : QfAffRing F,
        a - algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ a) ∈ I →
        b - algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ b) ∈ I →
        a * b - algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ (a * b)) ∈ I := by
      intro a b ha hb
      have heq : a * b - algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ (a * b)) =
          (a - algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ a)) * b +
          algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ a) *
            (b - algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ b)) := by
        rw [map_mul, map_mul]; ring
      rw [heq]
      exact Ideal.add_mem I (Ideal.mul_mem_right b I ha) (Ideal.mul_mem_left I _ hb)
    have hpow : ∀ (a : QfAffRing F) (n : ℕ),
        a - algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ a) ∈ I →
        a ^ n - algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ (a ^ n)) ∈ I := by
      intro a n ha
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ]; exact hmul _ _ ih ha
    have hpoly : ∀ q : Polynomial F,
        AdjoinRoot.of (qfPolyY F) q -
          algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ (AdjoinRoot.of (qfPolyY F) q)) ∈ I := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 =>
        have heq : AdjoinRoot.of (qfPolyY F) (p1 + p2) -
            algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ (AdjoinRoot.of (qfPolyY F) (p1 + p2))) =
            (AdjoinRoot.of (qfPolyY F) p1 -
              algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ (AdjoinRoot.of (qfPolyY F) p1))) +
            (AdjoinRoot.of (qfPolyY F) p2 -
              algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ (AdjoinRoot.of (qfPolyY F) p2))) := by
          simp only [map_add]; ring
        rw [heq]; exact Ideal.add_mem I ih1 ih2
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        refine hmul _ _ ?_ (hpow _ n (by
          change affY F - algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ (affY F)) ∈ I
          rwa [evAffPt_affY]))
        have hc : AdjoinRoot.of (qfPolyY F) (Polynomial.C c) = algebraMap F (QfAffRing F) c := rfl
        rw [hc, show evAffPt x0 y0 hQ (algebraMap F (QfAffRing F) c) = c from by simp, sub_self]
        exact I.zero_mem
    intro r
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective r
    induction P using Polynomial.induction_on' with
    | add P1 P2 ih1 ih2 =>
      have heq : AdjoinRoot.mk (qfPolyY F) (P1 + P2) -
          algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ (AdjoinRoot.mk (qfPolyY F) (P1 + P2))) =
          (AdjoinRoot.mk (qfPolyY F) P1 -
            algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ (AdjoinRoot.mk (qfPolyY F) P1))) +
          (AdjoinRoot.mk (qfPolyY F) P2 -
            algebraMap F (QfAffRing F) (evAffPt x0 y0 hQ (AdjoinRoot.mk (qfPolyY F) P2))) := by
        simp only [map_add]; ring
      rw [heq]; exact Ideal.add_mem I ih1 ih2
    | monomial n q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC : AdjoinRoot.mk (qfPolyY F) (Polynomial.C q) = AdjoinRoot.of (qfPolyY F) q := rfl
      have hX : AdjoinRoot.mk (qfPolyY F) Polynomial.X = affX F := rfl
      rw [hC, hX]
      exact hmul _ _ (hpoly q) (hpow _ n (by simpa [evAffPt_affX] using hu))
  intro r hr
  have hev : evAffPt x0 y0 hQ r = 0 := hr
  have hrI := hmem r
  rw [hev, map_zero, sub_zero] at hrI
  exact hrI

/-- **Eisenstein Irreducibility of `t2PolyK F` at `P₆ = (5/2, 3/2, 1)`** for every char-0 field `F`! -/
theorem t2PolyK_irreducible (F : Type*) [Field F] [CharZero F] :
    Irreducible (t2PolyK F) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [t2PolyK_natDegree]; decide) ?_
  intro r hr
  have hQ6 : qfPoly ((5 : F) / 2) ((3 : F) / 2) 1 = 0 := by unfold qfPoly; norm_num
  let w6 := affPtSpectrum ((5 : F) / 2) ((3 : F) / 2) hQ6
  let dA : QfAffRing F := t2Den (affX F) (affY F) 1
  let e1A : QfAffRing F := t2E1z (affX F) (affY F) 1
  let e2A : QfAffRing F := t2E2z (affX F) (affY F) 1
  let e3A : QfAffRing F := t2E3z (affX F) (affY F) 1
  have hd_notMem : dA ∉ w6.asIdeal := by
    change evAffPt ((5 : F) / 2) ((3 : F) / 2) hQ6 dA ≠ 0
    dsimp only [dA]; rw [map_t2Den', evAffPt_affX, evAffPt_affY, map_one]
    unfold t2Den; norm_num
  have he1_mem : e1A ∈ w6.asIdeal := by
    change evAffPt ((5 : F) / 2) ((3 : F) / 2) hQ6 e1A = 0
    dsimp only [e1A]; rw [map_t2E1z', evAffPt_affX, evAffPt_affY, map_one]
    unfold t2E1z; norm_num
  have he2_mem : e2A ∈ w6.asIdeal := by
    change evAffPt ((5 : F) / 2) ((3 : F) / 2) hQ6 e2A = 0
    dsimp only [e2A]; rw [map_t2E2z', evAffPt_affX, evAffPt_affY, map_one]
    unfold t2E2z; norm_num
  have he3_mem : e3A ∈ w6.asIdeal := by
    change evAffPt ((5 : F) / 2) ((3 : F) / 2) hQ6 e3A = 0
    dsimp only [e3A]; rw [map_t2E3z', evAffPt_affX, evAffPt_affY, map_one]
    unfold t2E3z; norm_num
  -- Prove `e3A ∉ w6.asIdeal ^ 2` via exact Jacobian identities at `(5/2, 3/2)`!
  have he3_not2 : e3A ∉ w6.asIdeal ^ 2 := by
    intro hmem2
    let u : QfAffRing F := affX F - algebraMap F (QfAffRing F) ((5 : F) / 2)
    let v : QfAffRing F := affY F - algebraMap F (QfAffRing F) ((3 : F) / 2)
    have hu_mem : u ∈ w6.asIdeal := by
      change evAffPt ((5 : F) / 2) ((3 : F) / 2) hQ6 u = 0
      simp [u, evAffPt_affX]
    have hv_mem : v ∈ w6.asIdeal := by
      change evAffPt ((5 : F) / 2) ((3 : F) / 2) hQ6 v = 0
      simp [v, evAffPt_affY]
    have hu2 : u ^ 2 ∈ w6.asIdeal ^ 2 := by rw [sq, sq]; exact Ideal.mul_mem_mul hu_mem hu_mem
    have huv : u * v ∈ w6.asIdeal ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hu_mem hv_mem
    have hv2 : v ^ 2 ∈ w6.asIdeal ^ 2 := by rw [sq, sq]; exact Ideal.mul_mem_mul hv_mem hv_mem
    have hQaff : qfPoly (affX F) (affY F) 1 = 0 := qfPoly_affX_affY F
    have h52 : algebraMap F (QfAffRing F) ((5 : F) / 2) * 2 = 5 := by
      rw [← map_ofNat (algebraMap F (QfAffRing F)) 2, ← map_mul,
        show ((5 : F) / 2) * 2 = 5 by norm_num, map_ofNat]
    have h32 : algebraMap F (QfAffRing F) ((3 : F) / 2) * 2 = 3 := by
      rw [← map_ofNat (algebraMap F (QfAffRing F)) 2, ← map_mul,
        show ((3 : F) / 2) * 2 = 3 by norm_num, map_ofNat]
    have h617v : (617 : QfAffRing F) * v =
        -e3A + 216 * qfPoly (affX F) (affY F) 1
        + u ^ 2 * (-216 * u + 216 * v ^ 2 + 648 * v - 490)
        + (u * v) * (-216 * v ^ 2 + 112 * v + 1334)
        + v ^ 2 * (-516 * v - 1220) := by
      have h2u : 2 * u = 2 * affX F - 5 := by dsimp [u]; linear_combination -h52
      have h2v : 2 * v = 2 * affY F - 3 := by dsimp [v]; linear_combination -h32
      have h2u2 : 4 * u ^ 2 = (2 * affX F - 5) ^ 2 := by linear_combination (2 * u + (2 * affX F - 5)) * h2u
      have h2v2 : 4 * v ^ 2 = (2 * affY F - 3) ^ 2 := by linear_combination (2 * v + (2 * affY F - 3)) * h2v
      have h2u3 : 8 * u ^ 3 = (2 * affX F - 5) ^ 3 := by
        calc 8 * u ^ 3 = (2 * u) ^ 3 := by ring
          _ = (2 * affX F - 5) ^ 3 := by rw [h2u]
      have h2v3 : 8 * v ^ 3 = (2 * affY F - 3) ^ 3 := by
        calc 8 * v ^ 3 = (2 * v) ^ 3 := by ring
          _ = (2 * affY F - 3) ^ 3 := by rw [h2v]
      have h2uv : 4 * (u * v) = (2 * affX F - 5) * (2 * affY F - 3) := by
        calc 4 * (u * v) = (2 * u) * (2 * v) := by ring
          _ = (2 * affX F - 5) * (2 * affY F - 3) := by rw [h2u, h2v]
      have h2u2v : 8 * (u ^ 2 * v) = (2 * affX F - 5) ^ 2 * (2 * affY F - 3) := by
        calc 8 * (u ^ 2 * v) = (2 * u) ^ 2 * (2 * v) := by ring
          _ = _ := by rw [h2u, h2v]
      have h2uv2 : 8 * (u * v ^ 2) = (2 * affX F - 5) * (2 * affY F - 3) ^ 2 := by
        calc 8 * (u * v ^ 2) = (2 * u) * (2 * v) ^ 2 := by ring
          _ = _ := by rw [h2u, h2v]
      have h2u2v2 : 16 * (u ^ 2 * v ^ 2) = (2 * affX F - 5) ^ 2 * (2 * affY F - 3) ^ 2 := by
        calc 16 * (u ^ 2 * v ^ 2) = (2 * u) ^ 2 * (2 * v) ^ 2 := by ring
          _ = _ := by rw [h2u, h2v]
      have h2uv3 : 16 * (u * v ^ 3) = (2 * affX F - 5) * (2 * affY F - 3) ^ 3 := by
        calc 16 * (u * v ^ 3) = (2 * u) * (2 * v) ^ 3 := by ring
          _ = _ := by rw [h2u, h2v]
      have h16 : (16 : QfAffRing F) * ((617 : QfAffRing F) * v -
          (-e3A + 216 * qfPoly (affX F) (affY F) 1
          + u ^ 2 * (-216 * u + 216 * v ^ 2 + 648 * v - 490)
          + (u * v) * (-216 * v ^ 2 + 112 * v + 1334)
          + v ^ 2 * (-516 * v - 1220))) = 0 := by
        dsimp only [e3A, t2E3z, qfPoly]
        linear_combination 4936 * h2v + 432 * h2u3 - 216 * h2u2v2 - 1296 * h2u2v + 1960 * h2u2 +
          216 * h2uv3 - 224 * h2uv2 - 5336 * h2uv + 1032 * h2v3 + 4880 * h2v2
      have h16_inv : algebraMap F (QfAffRing F) ((16 : F)⁻¹) * (16 : QfAffRing F) = 1 := by
        rw [← map_ofNat (algebraMap F (QfAffRing F)) 16, ← map_mul,
          show (16 : F)⁻¹ * 16 = 1 by norm_num, map_one]
      have := congrArg (fun z => algebraMap F (QfAffRing F) ((16 : F)⁻¹) * z) h16
      rw [mul_zero, ← mul_assoc, h16_inv, one_mul] at this
      exact sub_eq_zero.mp this
    have h617u : (617 : QfAffRing F) * u =
        -25 * e3A + 464 * qfPoly (affX F) (affY F) 1
        + u ^ 2 * (-464 * u + 464 * v ^ 2 + 1392 * v - 1144)
        + (u * v) * (-464 * v ^ 2 + 332 * v + 2500)
        + v ^ 2 * (-560 * v - 884) := by
      have h2u : 2 * u = 2 * affX F - 5 := by dsimp [u]; linear_combination -h52
      have h2v : 2 * v = 2 * affY F - 3 := by dsimp [v]; linear_combination -h32
      have h2u2 : 4 * u ^ 2 = (2 * affX F - 5) ^ 2 := by linear_combination (2 * u + (2 * affX F - 5)) * h2u
      have h2v2 : 4 * v ^ 2 = (2 * affY F - 3) ^ 2 := by linear_combination (2 * v + (2 * affY F - 3)) * h2v
      have h2u3 : 8 * u ^ 3 = (2 * affX F - 5) ^ 3 := by
        calc 8 * u ^ 3 = (2 * u) ^ 3 := by ring
          _ = (2 * affX F - 5) ^ 3 := by rw [h2u]
      have h2v3 : 8 * v ^ 3 = (2 * affY F - 3) ^ 3 := by
        calc 8 * v ^ 3 = (2 * v) ^ 3 := by ring
          _ = (2 * affY F - 3) ^ 3 := by rw [h2v]
      have h2uv : 4 * (u * v) = (2 * affX F - 5) * (2 * affY F - 3) := by
        calc 4 * (u * v) = (2 * u) * (2 * v) := by ring
          _ = (2 * affX F - 5) * (2 * affY F - 3) := by rw [h2u, h2v]
      have h2u2v : 8 * (u ^ 2 * v) = (2 * affX F - 5) ^ 2 * (2 * affY F - 3) := by
        calc 8 * (u ^ 2 * v) = (2 * u) ^ 2 * (2 * v) := by ring
          _ = _ := by rw [h2u, h2v]
      have h2uv2 : 8 * (u * v ^ 2) = (2 * affX F - 5) * (2 * affY F - 3) ^ 2 := by
        calc 8 * (u * v ^ 2) = (2 * u) * (2 * v) ^ 2 := by ring
          _ = _ := by rw [h2u, h2v]
      have h2u2v2 : 16 * (u ^ 2 * v ^ 2) = (2 * affX F - 5) ^ 2 * (2 * affY F - 3) ^ 2 := by
        calc 16 * (u ^ 2 * v ^ 2) = (2 * u) ^ 2 * (2 * v) ^ 2 := by ring
          _ = _ := by rw [h2u, h2v]
      have h2uv3 : 16 * (u * v ^ 3) = (2 * affX F - 5) * (2 * affY F - 3) ^ 3 := by
        calc 16 * (u * v ^ 3) = (2 * u) * (2 * v) ^ 3 := by ring
          _ = _ := by rw [h2u, h2v]
      have h16 : (16 : QfAffRing F) * ((617 : QfAffRing F) * u -
          (-25 * e3A + 464 * qfPoly (affX F) (affY F) 1
          + u ^ 2 * (-464 * u + 464 * v ^ 2 + 1392 * v - 1144)
          + (u * v) * (-464 * v ^ 2 + 332 * v + 2500)
          + v ^ 2 * (-560 * v - 884))) = 0 := by
        dsimp only [e3A, t2E3z, qfPoly]
        linear_combination 4936 * h2u + 928 * h2u3 - 464 * h2u2v2 - 2784 * h2u2v + 4576 * h2u2 +
          464 * h2uv3 - 664 * h2uv2 - 10000 * h2uv + 1120 * h2v3 + 3536 * h2v2
      have h16_inv : algebraMap F (QfAffRing F) ((16 : F)⁻¹) * (16 : QfAffRing F) = 1 := by
        rw [← map_ofNat (algebraMap F (QfAffRing F)) 16, ← map_mul,
          show (16 : F)⁻¹ * 16 = 1 by norm_num, map_one]
      have := congrArg (fun z => algebraMap F (QfAffRing F) ((16 : F)⁻¹) * z) h16
      rw [mul_zero, ← mul_assoc, h16_inv, one_mul] at this
      exact sub_eq_zero.mp this
    rw [hQaff, mul_zero, add_zero] at h617v
    rw [hQaff, mul_zero, add_zero] at h617u
    have h617v_mem : (617 : QfAffRing F) * v ∈ w6.asIdeal ^ 2 := by
      rw [h617v]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Submodule.neg_mem _ hmem2)
        (Ideal.mul_mem_right _ _ hu2)) (Ideal.mul_mem_right _ _ huv)) (Ideal.mul_mem_right _ _ hv2)
    have h617u_mem : (617 : QfAffRing F) * u ∈ w6.asIdeal ^ 2 := by
      rw [h617u]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ (-25) hmem2)
        (Ideal.mul_mem_right _ _ hu2)) (Ideal.mul_mem_right _ _ huv)) (Ideal.mul_mem_right _ _ hv2)
    have h617_inv : algebraMap F (QfAffRing F) ((617 : F)⁻¹) * (617 : QfAffRing F) = 1 := by
      rw [← map_ofNat (algebraMap F (QfAffRing F)) 617, ← map_mul,
        show (617 : F)⁻¹ * 617 = 1 by norm_num, map_one]
    have hv_mem2 : v ∈ w6.asIdeal ^ 2 := by
      have := Ideal.mul_mem_left _ (algebraMap F (QfAffRing F) ((617 : F)⁻¹)) h617v_mem
      rwa [← mul_assoc, h617_inv, one_mul] at this
    have hu_mem2 : u ∈ w6.asIdeal ^ 2 := by
      have := Ideal.mul_mem_left _ (algebraMap F (QfAffRing F) ((617 : F)⁻¹)) h617u_mem
      rwa [← mul_assoc, h617_inv, one_mul] at this
    have hle : w6.asIdeal ≤ w6.asIdeal ^ 2 := by
      refine (affPtSpectrum_asIdeal_le_span ((5 : F) / 2) ((3 : F) / 2) hQ6).trans ?_
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact hu_mem2
      · exact hv_mem2
    have hlt : w6.asIdeal ^ 2 < w6.asIdeal := by
      refine lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) fun heq => w6.isPrime.ne_top ?_
      have hmul : w6.asIdeal * w6.asIdeal = w6.asIdeal * ⊤ := by rw [← sq, heq, Ideal.mul_top]
      exact mul_left_cancel₀ w6.ne_bot hmul
    exact not_le_of_gt hlt hle
  -- Now compare `ordAt (Place.fin w6)` on `r^3 = (e1/d) r^2 - (e2/d) r + (e3/d)`!
  have hd_ord : ordAt (Place.fin w6) (Units.mk0 (t2Den (affXK F) (affYK F) 1) (t2DenK_ne_zero F)) = 0 := by
    have hmap : t2Den (affXK F) (affYK F) 1 = algebraMap (QfAffRing F) (QfFuncField F) dA := by
      dsimp only [dA]; rw [map_t2Den', map_one]; rfl
    have heq : Units.mk0 (t2Den (affXK F) (affYK F) 1) (t2DenK_ne_zero F) =
        Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) dA)
          (fun h => t2Den_aff_ne_zero F (affToFuncField_injective F (by rwa [map_zero]))) :=
      Units.ext hmap
    rw [heq, ordAt_fin_algebraMap w6 (t2Den_aff_ne_zero F)]
    have hndvd : ¬ w6.asIdeal ∣ Ideal.span ({dA} : Set (QfAffRing F)) := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hd_notMem
    rw [multiplicity_eq_zero_of_not_dvd hndvd]; rfl
  have he3_ord : ordAt (Place.fin w6) (Units.mk0 (t2E3z (affXK F) (affYK F) 1) (t2E3zK_ne_zero F)) = 1 := by
    have hmap : t2E3z (affXK F) (affYK F) 1 = algebraMap (QfAffRing F) (QfFuncField F) e3A := by
      dsimp only [e3A]; rw [map_t2E3z', map_one]; rfl
    have heq : Units.mk0 (t2E3z (affXK F) (affYK F) 1) (t2E3zK_ne_zero F) =
        Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) e3A)
          (fun h => t2E3z_aff_ne_zero F (affToFuncField_injective F (by rwa [map_zero]))) :=
      Units.ext hmap
    rw [heq, ordAt_fin_algebraMap w6 (t2E3z_aff_ne_zero F)]
    have hfin : FiniteMultiplicity w6.asIdeal (Ideal.span ({e3A} : Set (QfAffRing F))) :=
      FiniteMultiplicity.of_prime_left w6.prime (mt Ideal.span_singleton_eq_bot.mp (t2E3z_aff_ne_zero F))
    have hge1 : 1 ≤ multiplicity w6.asIdeal (Ideal.span ({e3A} : Set (QfAffRing F))) := by
      rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact he3_mem
    have hlt2 : ¬ 2 ≤ multiplicity w6.asIdeal (Ideal.span ({e3A} : Set (QfAffRing F))) := by
      rw [← hfin.pow_dvd_iff_le_multiplicity, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact he3_not2
    have h1 : multiplicity w6.asIdeal (Ideal.span ({e3A} : Set (QfAffRing F))) = 1 := by omega
    rw [h1]; rfl
  have hmem_ord_ge1 : ∀ (a : QfAffRing F), a ∈ w6.asIdeal → ∀ (ha : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0),
      1 ≤ ordAt (Place.fin w6) (Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a) ha) := by
    intro a ha_mem ha
    have ha0 : a ≠ 0 := fun h0 => ha (by rw [h0, map_zero])
    have heq : Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a) ha =
        Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) a)
          (fun h => ha0 (affToFuncField_injective F (by rwa [map_zero]))) := by ext; rfl
    rw [heq, ordAt_fin_algebraMap w6 ha0]
    have hfin : FiniteMultiplicity w6.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) :=
      FiniteMultiplicity.of_prime_left w6.prime (mt Ideal.span_singleton_eq_bot.mp ha0)
    have h1 : 1 ≤ multiplicity w6.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) := by
      rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact ha_mem
    omega
  set dK := t2Den (affXK F) (affYK F) 1
  set c1 := t2E1z (affXK F) (affYK F) 1 / dK
  set c2 := t2E2z (affXK F) (affYK F) 1 / dK
  set c3 := t2E3z (affXK F) (affYK F) 1 / dK
  have hroot_eq : r ^ 3 - c1 * r ^ 2 + c2 * r - c3 = 0 := by
    simpa [Polynomial.IsRoot, t2PolyK, dK, c1, c2, c3] using hr
  have hc3_ne : c3 ≠ 0 := div_ne_zero (t2E3zK_ne_zero F) (t2DenK_ne_zero F)
  have hr_ne : r ≠ 0 := by
    rintro rfl; simp at hroot_eq; exact hc3_ne hroot_eq
  have hc3_ord : ordAt (Place.fin w6) (Units.mk0 c3 hc3_ne) = 1 := by
    have hu : Units.mk0 c3 hc3_ne = Units.mk0 (t2E3z (affXK F) (affYK F) 1) (t2E3zK_ne_zero F) /
        Units.mk0 dK (t2DenK_ne_zero F) := by ext; rfl
    rw [hu, ordAt_div, he3_ord, hd_ord, sub_zero]
  have hc1_ord : ∀ h : c1 ≠ 0, 1 ≤ ordAt (Place.fin w6) (Units.mk0 c1 h) := fun h => by
    have h1 : t2E1z (affXK F) (affYK F) 1 ≠ 0 := fun h0 => h (by simp [c1, h0])
    have hu : Units.mk0 c1 h = Units.mk0 (t2E1z (affXK F) (affYK F) 1) h1 / Units.mk0 dK (t2DenK_ne_zero F) := by
      ext; rfl
    rw [hu, ordAt_div, hd_ord, sub_zero]
    have hmap : t2E1z (affXK F) (affYK F) 1 = algebraMap (QfAffRing F) (QfFuncField F) e1A := by
      dsimp only [e1A]; rw [map_t2E1z', map_one]; rfl
    have h1' : algebraMap (QfAffRing F) (QfFuncField F) e1A ≠ 0 := by rwa [← hmap]
    have hu2 : Units.mk0 (t2E1z (affXK F) (affYK F) 1) h1 =
        Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) e1A) h1' := by ext; exact hmap
    rw [hu2]; exact hmem_ord_ge1 e1A he1_mem h1'
  have hc2_ord : ∀ h : c2 ≠ 0, 1 ≤ ordAt (Place.fin w6) (Units.mk0 c2 h) := fun h => by
    have h2 : t2E2z (affXK F) (affYK F) 1 ≠ 0 := fun h0 => h (by simp [c2, h0])
    have hu : Units.mk0 c2 h = Units.mk0 (t2E2z (affXK F) (affYK F) 1) h2 / Units.mk0 dK (t2DenK_ne_zero F) := by
      ext; rfl
    rw [hu, ordAt_div, hd_ord, sub_zero]
    have hmap : t2E2z (affXK F) (affYK F) 1 = algebraMap (QfAffRing F) (QfFuncField F) e2A := by
      dsimp only [e2A]; rw [map_t2E2z', map_one]; rfl
    have h2' : algebraMap (QfAffRing F) (QfFuncField F) e2A ≠ 0 := by rwa [← hmap]
    have hu2 : Units.mk0 (t2E2z (affXK F) (affYK F) 1) h2 =
        Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) e2A) h2' := by ext; exact hmap
    rw [hu2]; exact hmem_ord_ge1 e2A he2_mem h2'
  -- Helper: if `x ≠ 0` and `∀ (ha : a ≠ 0), m ≤ ord(a)`, etc., bound sum via `ordAt_add_ge`
  have hord_sum_ge : ∀ (a b : QfFuncField F) (m : ℤ),
      (∀ ha : a ≠ 0, m ≤ ordAt (Place.fin w6) (Units.mk0 a ha)) →
      (∀ hb : b ≠ 0, m ≤ ordAt (Place.fin w6) (Units.mk0 b hb)) →
      ∀ hab : a + b ≠ 0, m ≤ ordAt (Place.fin w6) (Units.mk0 (a + b) hab) := by
    intro a b m ha hb hab
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_add] at hab ⊢; exact hb hab
    · by_cases hb0 : b = 0
      · subst hb0; simp only [add_zero] at hab ⊢; exact ha hab
      · exact le_trans (le_min (ha ha0) (hb hb0)) (ordAt_add_ge (Place.fin w6) ha0 hb0 hab)
  set vr : ℤ := ordAt (Place.fin w6) (Units.mk0 r hr_ne)
  by_cases hvr : vr ≤ 0
  · -- `r^3 = c1 * r^2 + (-c2 * r) + c3`: LHS has order `3 * vr`, RHS has order `≥ 2 * vr + 1 > 3 * vr`!
    have hlhs_ne : r ^ 3 ≠ 0 := pow_ne_zero 3 hr_ne
    have hlhs_ord : ordAt (Place.fin w6) (Units.mk0 (r ^ 3) hlhs_ne) = 3 * vr := by
      have hu : Units.mk0 (r ^ 3) hlhs_ne = (Units.mk0 r hr_ne) ^ 3 := by ext; rfl
      rw [hu, ordAt_pow]; rfl
    have heq : r ^ 3 = (c1 * r ^ 2 + (-c2 * r)) + c3 := by linear_combination hroot_eq
    have hge : 2 * vr + 1 ≤ ordAt (Place.fin w6) (Units.mk0 ((c1 * r ^ 2 + (-c2 * r)) + c3) (heq ▸ hlhs_ne)) := by
      refine hord_sum_ge _ _ _ (hord_sum_ge _ _ _ ?_ ?_) ?_ _
      · intro h
        have hc1_ne : c1 ≠ 0 := fun h0 => h (by simp [h0])
        have hu : Units.mk0 (c1 * r ^ 2) h = Units.mk0 c1 hc1_ne * (Units.mk0 r hr_ne) ^ 2 := by ext; rfl
        rw [hu, ordAt_mul, ordAt_pow]; have := hc1_ord hc1_ne; omega
      · intro h
        have hc2_ne : c2 ≠ 0 := fun h0 => h (by simp [h0])
        have hu : Units.mk0 (-c2 * r) h = -(Units.mk0 c2 hc2_ne * Units.mk0 r hr_ne) := by ext; simp
        rw [hu, ordAt_neg, ordAt_mul]; have := hc2_ord hc2_ne; omega
      · intro _; rw [hc3_ord]; omega
    have hsame : Units.mk0 ((c1 * r ^ 2 + (-c2 * r)) + c3) (heq ▸ hlhs_ne) = Units.mk0 (r ^ 3) hlhs_ne := by
      ext; exact heq.symm
    rw [hsame, hlhs_ord] at hge
    omega
  · -- `vr ≥ 1`: `c3 = r^3 + (-c1 * r^2) + c2 * r`: LHS has order `1`, RHS has order `≥ 2`!
    have heq : c3 = (r ^ 3 + (-c1 * r ^ 2)) + c2 * r := by linear_combination -hroot_eq
    have hge : 2 ≤ ordAt (Place.fin w6) (Units.mk0 ((r ^ 3 + (-c1 * r ^ 2)) + c2 * r) (heq ▸ hc3_ne)) := by
      refine hord_sum_ge _ _ _ (hord_sum_ge _ _ _ ?_ ?_) ?_ _
      · intro h
        have hu : Units.mk0 (r ^ 3) h = (Units.mk0 r hr_ne) ^ 3 := by ext; rfl
        rw [hu, ordAt_pow]; omega
      · intro h
        have hc1_ne : c1 ≠ 0 := fun h0 => h (by simp [h0])
        have hu : Units.mk0 (-c1 * r ^ 2) h = -(Units.mk0 c1 hc1_ne * (Units.mk0 r hr_ne) ^ 2) := by ext; simp
        rw [hu, ordAt_neg, ordAt_mul, ordAt_pow]; have := hc1_ord hc1_ne; omega
      · intro h
        have hc2_ne : c2 ≠ 0 := fun h0 => h (by simp [h0])
        have hu : Units.mk0 (c2 * r) h = Units.mk0 c2 hc2_ne * Units.mk0 r hr_ne := by ext; rfl
        rw [hu, ordAt_mul]; have := hc2_ord hc2_ne; omega
    have hsame : Units.mk0 ((r ^ 3 + (-c1 * r ^ 2)) + c2 * r) (heq ▸ hc3_ne) = Units.mk0 c3 hc3_ne := by
      ext; exact heq.symm
    rw [hsame, hc3_ord] at hge
    omega

/-- The degree-3 correspondence function field `F(Γ_{T₂}) := QfFuncField F [Z'] / (t2PolyK F)`. -/
abbrev T2FuncField (F : Type*) [Field F] := AdjoinRoot (t2PolyK F)

noncomputable instance instFieldT2FuncField (F : Type*) [Field F] [CharZero F] :
    Field (T2FuncField F) :=
  @AdjoinRoot.instField (QfFuncField F) _ (t2PolyK F) ⟨t2PolyK_irreducible F⟩

instance instCharZeroQfFuncField (F : Type*) [Field F] [CharZero F] :
    CharZero (QfFuncField F) :=
  charZero_of_injective_algebraMap (algebraMap F (QfFuncField F)).injective

instance instCharZeroT2FuncField (F : Type*) [Field F] [CharZero F] :
    CharZero (T2FuncField F) :=
  charZero_of_injective_algebraMap (algebraMap F (T2FuncField F)).injective

theorem finrank_T2FuncField (F : Type*) [Field F] [CharZero F] :
    Module.finrank (QfFuncField F) (T2FuncField F) = 3 := by
  let pb := AdjoinRoot.powerBasis (t2PolyK_monic F).ne_zero
  simpa [pb, AdjoinRoot.powerBasis_dim, t2PolyK_natDegree] using pb.finrank

instance instFiniteDimensionalT2FuncField (F : Type*) [Field F] [CharZero F] :
    FiniteDimensional (QfFuncField F) (T2FuncField F) :=
  (AdjoinRoot.powerBasis (t2PolyK_monic F).ne_zero).finite

instance instIsSeparableT2FuncField (F : Type*) [Field F] [CharZero F] :
    Algebra.IsSeparable (QfFuncField F) (T2FuncField F) := inferInstance

/-- Canonical first projection `π₁ : QfFuncField F →ₐ[F] T2FuncField F`. -/
noncomputable def t2Proj1 (F : Type*) [Field F] : QfFuncField F →ₐ[F] T2FuncField F where
  toRingHom := AdjoinRoot.of (t2PolyK F)
  commutes' _ := rfl

/-- Canonical `z'` root in `T2FuncField F`. -/
noncomputable def t2ZRoot (F : Type*) [Field F] : T2FuncField F := AdjoinRoot.root (t2PolyK F)

theorem t2Cubic_t2ZRoot (F : Type*) [Field F] [CharZero F] :
    t2Cubic (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 (t2ZRoot F) = 0 := by
  have h := AdjoinRoot.eval₂_root (t2PolyK F)
  have hmul : t2Proj1 F (t2Den (affXK F) (affYK F) 1) *
      Polynomial.eval₂ (AdjoinRoot.of (t2PolyK F)) (t2ZRoot F) (t2PolyK F) = 0 := by
    rw [show t2ZRoot F = AdjoinRoot.root (t2PolyK F) from rfl, h, mul_zero]
  have hd_ne : t2Den (affXK F) (affYK F) 1 ≠ 0 := t2DenK_ne_zero F
  have hev : t2Proj1 F (t2Den (affXK F) (affYK F) 1) *
      Polynomial.eval₂ (AdjoinRoot.of (t2PolyK F)) (t2ZRoot F) (t2PolyK F) =
      t2Cubic (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 (t2ZRoot F) := by
    conv_lhs => arg 2; arg 3; unfold t2PolyK
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C]
    change t2Proj1 F (t2Den (affXK F) (affYK F) 1) *
      (t2ZRoot F ^ 3 - t2Proj1 F (t2E1z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) * t2ZRoot F ^ 2 +
       t2Proj1 F (t2E2z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1) * t2ZRoot F -
       t2Proj1 F (t2E3z (affXK F) (affYK F) 1 / t2Den (affXK F) (affYK F) 1)) = _
    simp only [map_div₀]
    have hd1 : t2Proj1 F (t2Den (affXK F) (affYK F) 1) ≠ 0 := by
      intro h0; exact hd_ne ((t2Proj1 F).injective (by rwa [map_zero]))
    have hD : t2Proj1 F (t2Den (affXK F) (affYK F) 1) = t2Den (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 := by
      rw [map_t2Den', map_one]
    have hE1 : t2Proj1 F (t2E1z (affXK F) (affYK F) 1) = t2E1z (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 := by
      rw [map_t2E1z', map_one]
    have hE2 : t2Proj1 F (t2E2z (affXK F) (affYK F) 1) = t2E2z (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 := by
      rw [map_t2E2z', map_one]
    have hE3 : t2Proj1 F (t2E3z (affXK F) (affYK F) 1) = t2E3z (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 := by
      rw [map_t2E3z', map_one]
    dsimp only [t2Cubic]
    rw [← hD, ← hE1, ← hE2, ← hE3]
    field_simp [hd1]
  rwa [← hev]

theorem t2ZRoot_ne_zero (F : Type*) [Field F] [CharZero F] : t2ZRoot F ≠ 0 := by
  intro h0
  have h := t2Cubic_t2ZRoot F
  rw [h0] at h
  simp only [t2Cubic, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero,
    sub_zero, add_zero, zero_sub, neg_eq_zero] at h
  have he3 : t2Proj1 F (t2E3z (affXK F) (affYK F) 1) = 0 := by
    rw [map_t2E3z', map_one]; exact h
  exact t2E3zK_ne_zero F ((t2Proj1 F).injective (by rwa [map_zero]))

/-- Canonical `y'` coordinate in `T2FuncField F` via `t2YRel = 0`. -/
noncomputable def t2YRoot (F : Type*) [Field F] [CharZero F] : T2FuncField F :=
  -(t2P0 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 +
    t2P1 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 * t2ZRoot F +
    t2P2 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 * t2ZRoot F ^ 2) /
    t2P3 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1

theorem t2P3_proj1_ne_zero (F : Type*) [Field F] [CharZero F] :
    t2P3 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 ≠ 0 := by
  have heq : t2P3 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 = t2Proj1 F (t2P3 (affXK F) (affYK F) 1) := by
    rw [map_t2P3', map_one]
  rw [heq]; intro h0; exact t2P3K_ne_zero F ((t2Proj1 F).injective (by rwa [map_zero]))

theorem t2Den_proj1_ne_zero (F : Type*) [Field F] [CharZero F] :
    t2Den (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 ≠ 0 := by
  have heq : t2Den (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 = t2Proj1 F (t2Den (affXK F) (affYK F) 1) := by
    rw [map_t2Den', map_one]
  rw [heq]; intro h0; exact t2DenK_ne_zero F ((t2Proj1 F).injective (by rwa [map_zero]))

theorem t2YRel_t2YRoot (F : Type*) [Field F] [CharZero F] :
    t2YRel (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 (t2YRoot F) (t2ZRoot F) = 0 := by
  dsimp only [t2YRel, t2YRoot]
  have hp3 := t2P3_proj1_ne_zero F
  field_simp [hp3]; ring

theorem qfPoly_t2Roots (F : Type*) [Field F] [CharZero F] :
    qfPoly 1 (t2YRoot F) (t2ZRoot F) = 0 := by
  have hQ : qfPoly (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 = 0 := by
    have := congrArg (t2Proj1 F) (qfPoly_affXK_affYK F)
    rw [map_qfPoly', map_one, map_zero] at this
    exact this
  exact t2_incidence_proj hQ (t2Cubic_t2ZRoot F) (t2YRel_t2YRoot F)
    (t2Den_proj1_ne_zero F) (t2P3_proj1_ne_zero F)

theorem qfPoly_t2AffCoords (F : Type*) [Field F] [CharZero F] :
    qfPoly ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 = 0 := by
  have hz := t2ZRoot_ne_zero F
  have h1 : (t2ZRoot F)⁻¹ * t2ZRoot F = 1 := inv_mul_cancel₀ hz
  have h := qfPoly_homog (t2ZRoot F)⁻¹ 1 (t2YRoot F) (t2ZRoot F)
  rw [qfPoly_t2Roots F, mul_zero, mul_one, h1, ← div_eq_inv_mul] at h
  exact h

/-- Second projection on the affine ring `QfAffRing F →ₐ[F] T2FuncField F` (`X ↦ 1/z', Y ↦ y'/z'`). -/
noncomputable def t2Proj2Aff (F : Type*) [Field F] [CharZero F] :
    QfAffRing F →ₐ[F] T2FuncField F where
  toRingHom :=
    AdjoinRoot.lift
      (Polynomial.eval₂RingHom (algebraMap F (T2FuncField F)) (t2YRoot F / t2ZRoot F))
      ((t2ZRoot F)⁻¹)
      (by
        have hQ := qfPoly_t2AffCoords F
        unfold qfPolyY
        rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_add,
          Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C]
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_sub,
          Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_X,
          Polynomial.eval₂_one, Polynomial.eval₂_ofNat]
        unfold qfPoly at hQ
        linear_combination hQ)
  commutes' c := by
    change AdjoinRoot.lift _ _ _ (AdjoinRoot.of (qfPolyY F) (Polynomial.C c)) = _
    simp

theorem t2Proj2Aff_of (F : Type*) [Field F] [CharZero F] (q : Polynomial F) :
    t2Proj2Aff F (AdjoinRoot.of (qfPolyY F) q) =
      Polynomial.eval₂ (algebraMap F (T2FuncField F)) (t2YRoot F / t2ZRoot F) q := by
  simp [t2Proj2Aff]

theorem t2Proj2Aff_affX (F : Type*) [Field F] [CharZero F] :
    t2Proj2Aff F (affX F) = (t2ZRoot F)⁻¹ := by simp [t2Proj2Aff, affX]

theorem t2Proj2Aff_affY (F : Type*) [Field F] [CharZero F] :
    t2Proj2Aff F (affY F) = t2YRoot F / t2ZRoot F := by simp [t2Proj2Aff, affY]

private def t2SymMat1Adj : Matrix (Fin 6) (Fin 6) ℤ :=
  !![44724, 32922, 52182, 79383, 67324, 81652;
     32922, 10550, 52280, -8747, 18975, 72412;
     52182, 52280, 51424, 20571, 29140, 48337;
     79383, -8747, 20571, -22370, 25635, 58322;
     67324, 18975, 29140, 25635, 13850, 11815;
     81652, 72412, 48337, 58322, 11815, -2896]

private theorem t2SymMat1Adj_mul :
    t2SymMat1Adj * t2SymMat1 = Matrix.diagonal (fun _ : Fin 6 => (-342293 : ℤ)) := by
  decide

private lemma no_deg2_poly_on_qf {K E : Type*} [Field K] [Field E] [Algebra K E]
    (x y : E) (hQ : qfPoly x y 1 = 0)
    (hy : ∀ q : Polynomial K, Polynomial.eval₂ (algebraMap K E) y q = 0 → q = 0)
    (c : Fin 6 → K) (hc : c ≠ 0)
    (hC : algebraMap K E (c 0) * x ^ 2 +
      (algebraMap K E (c 1) * y + algebraMap K E (c 2)) * x +
      (algebraMap K E (c 3) * y ^ 2 + algebraMap K E (c 4) * y + algebraMap K E (c 5)) = 0) :
    False := by
  let ιY : Polynomial K →+* E := Polynomial.eval₂RingHom (algebraMap K E) y
  have hιY_inj : Function.Injective ιY := (injective_iff_map_eq_zero ιY).mpr hy
  let ιRF : RatFunc K →+* E := IsFractionRing.lift (A := Polynomial K) (K := RatFunc K) hιY_inj
  have hι : ∀ q : Polynomial K, ιRF (algebraMap (Polynomial K) (RatFunc K) q) = ιY q :=
    IsFractionRing.lift_algebraMap hιY_inj
  let p2 : Polynomial K := Polynomial.C (c 0)
  let p1 : Polynomial K := Polynomial.C (c 1) * Polynomial.X + Polynomial.C (c 2)
  let p0 : Polynomial K := Polynomial.C (c 3) * Polynomial.X ^ 2 + Polynomial.C (c 4) * Polynomial.X + Polynomial.C (c 5)
  let Qx : Polynomial (RatFunc K) :=
    Polynomial.C (algebraMap (Polynomial K) (RatFunc K) p2) * Polynomial.X ^ 2 +
    Polynomial.C (algebraMap (Polynomial K) (RatFunc K) p1) * Polynomial.X +
    Polynomial.C (algebraMap (Polynomial K) (RatFunc K) p0)
  have hQx_ne : Qx ≠ 0 := by
    intro h0
    have hcoeff : ∀ k : ℕ, Qx.coeff k = 0 := fun k => by rw [h0]; rfl
    have hinjRF : Function.Injective (algebraMap (Polynomial K) (RatFunc K)) :=
      IsFractionRing.injective (Polynomial K) (RatFunc K)
    have hp2_0 : p2 = 0 := hinjRF (by
      rw [map_zero]; have h := hcoeff 2
      simp only [Qx, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C, ↓reduceIte, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero, add_zero] at h
      exact h)
    have hp1_0 : p1 = 0 := hinjRF (by
      rw [map_zero]; have h := hcoeff 1
      simp only [Qx, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C, ↓reduceIte, Nat.one_ne_zero, show (1 : ℕ) ≠ 2 by decide, zero_add, add_zero] at h
      exact h)
    have hp0_0 : p0 = 0 := hinjRF (by
      rw [map_zero]; have h := hcoeff 0
      simp only [Qx, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C, ↓reduceIte, zero_ne_one, show (0 : ℕ) ≠ 2 by decide, zero_add] at h
      exact h)
    apply hc; funext i; fin_cases i
    · have := congrArg (fun p : Polynomial K => p.coeff 0) hp2_0; simpa [p2] using this
    · have := congrArg (fun p : Polynomial K => p.coeff 1) hp1_0; simpa [p1] using this
    · have := congrArg (fun p : Polynomial K => p.coeff 0) hp1_0; simpa [p1] using this
    · have := congrArg (fun p : Polynomial K => p.coeff 2) hp0_0; simpa [p0] using this
    · have := congrArg (fun p : Polynomial K => p.coeff 1) hp0_0; simpa [p0] using this
    · have := congrArg (fun p : Polynomial K => p.coeff 0) hp0_0; simpa [p0] using this
  have hQx_deg : Qx.natDegree ≤ 2 := by
    refine Polynomial.natDegree_le_of_degree_le ?_
    have hd2 : (Polynomial.C (algebraMap (Polynomial K) (RatFunc K) p2) * Polynomial.X ^ 2).degree ≤ 2 := by
      calc (Polynomial.C _ * Polynomial.X ^ 2).degree
          ≤ (Polynomial.C _).degree + (Polynomial.X ^ 2).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by simp)
        _ = 2 := by decide
    have hd1 : (Polynomial.C (algebraMap (Polynomial K) (RatFunc K) p1) * Polynomial.X).degree ≤ 2 := by
      calc (Polynomial.C _ * Polynomial.X).degree
          ≤ (Polynomial.C _).degree + (Polynomial.X).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
        _ ≤ 2 := by decide
    have hd0 : (Polynomial.C (algebraMap (Polynomial K) (RatFunc K) p0)).degree ≤ 2 :=
      Polynomial.degree_C_le.trans (by decide)
    exact (Polynomial.degree_add_le _ _).trans (max_le ((Polynomial.degree_add_le _ _).trans (max_le hd2 hd1)) hd0)
  have hQx_root : Polynomial.eval₂ ιRF x Qx = 0 := by
    simp only [Qx, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, hι]
    simp only [p2, p1, p0, ιY, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact hC
  have hQ_root : Polynomial.eval₂ ιRF x (qfPolyY_ratFunc K) = 0 := by
    unfold qfPolyY_ratFunc qfPolyY
    rw [Polynomial.eval₂_map]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, RingHom.comp_apply, hι, ιY, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_sub, Polynomial.eval₂_neg, Polynomial.eval₂_one, Polynomial.eval₂_ofNat]
    unfold qfPoly at hQ; linear_combination hQ
  let : Algebra (RatFunc K) E := ιRF.toAlgebra
  have hdvd : qfPolyY_ratFunc K ∣ Qx := by
    have hmin : minpoly (RatFunc K) x = qfPolyY_ratFunc K :=
      (minpoly.eq_of_irreducible_of_monic (qfPolyY_ratFunc_irreducible K) hQ_root (qfPolyY_ratFunc_monic K)).symm
    rw [← hmin]
    exact minpoly.dvd (RatFunc K) x hQx_root
  have hle3 : 3 ≤ Qx.natDegree := by
    rw [← qfPolyY_ratFunc_natDegree K]
    exact Polynomial.natDegree_le_of_dvd hdvd hQx_ne
  omega

/-- `t2YRoot / t2ZRoot` is transcendental over `F` (proved from `t2SymMat1Adj * t2SymMat1 = -342293 I`
and `qfPolyY_ratFunc_irreducible`)! -/
theorem t2YRoot_div_t2ZRoot_transcendental (F : Type*) [Field F] [CharZero F]
    (p : Polynomial F) (hp : Polynomial.aeval (t2YRoot F / t2ZRoot F) p = 0) : p = 0 := by
  by_contra hp0
  have hyz_int : IsIntegral F (t2YRoot F / t2ZRoot F) :=
    IsAlgebraic.isIntegral ⟨p, hp0, by simpa using hp⟩
  let L := IntermediateField.adjoin F ({t2YRoot F / t2ZRoot F, (t2ZRoot F)⁻¹} : Set (T2FuncField F))
  have hx_int : IsIntegral (IntermediateField.adjoin F {t2YRoot F / t2ZRoot F}) ((t2ZRoot F)⁻¹) := by
    let q : Polynomial (IntermediateField.adjoin F {t2YRoot F / t2ZRoot F}) :=
      Polynomial.X ^ 3 +
        Polynomial.C (-(⟨t2YRoot F / t2ZRoot F, IntermediateField.mem_adjoin_simple_self _ _⟩ ^ 2) - 3) * Polynomial.X ^ 2 +
        Polynomial.C (⟨t2YRoot F / t2ZRoot F, IntermediateField.mem_adjoin_simple_self _ _⟩ ^ 3 +
          2 * ⟨t2YRoot F / t2ZRoot F, IntermediateField.mem_adjoin_simple_self _ _⟩ + 1) * Polynomial.X +
        Polynomial.C (⟨t2YRoot F / t2ZRoot F, IntermediateField.mem_adjoin_simple_self _ _⟩ ^ 2 -
          3 * ⟨t2YRoot F / t2ZRoot F, IntermediateField.mem_adjoin_simple_self _ _⟩ + 1)
    refine ⟨q, ?_, ?_⟩
    · have h1 : q = Polynomial.X ^ 3 +
          (Polynomial.C (-(⟨t2YRoot F / t2ZRoot F, IntermediateField.mem_adjoin_simple_self _ _⟩ ^ 2) - 3) * Polynomial.X ^ 2 +
           Polynomial.C (⟨t2YRoot F / t2ZRoot F, IntermediateField.mem_adjoin_simple_self _ _⟩ ^ 3 +
            2 * ⟨t2YRoot F / t2ZRoot F, IntermediateField.mem_adjoin_simple_self _ _⟩ + 1) * Polynomial.X +
           Polynomial.C (⟨t2YRoot F / t2ZRoot F, IntermediateField.mem_adjoin_simple_self _ _⟩ ^ 2 -
            3 * ⟨t2YRoot F / t2ZRoot F, IntermediateField.mem_adjoin_simple_self _ _⟩ + 1)) := by
        dsimp only [q]; ring
      rw [h1]
      refine Polynomial.monic_X_pow_add
        ((Polynomial.degree_add_le _ _).trans_lt (max_lt
          ((Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_))
      · calc (Polynomial.C _ * Polynomial.X ^ 2).degree
            ≤ (Polynomial.C _).degree + (Polynomial.X ^ 2).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by simp)
          _ < 3 := by decide
      · calc (Polynomial.C _ * Polynomial.X).degree
            ≤ (Polynomial.C _).degree + (Polynomial.X).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < 3 := by decide
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    · have hQ := qfPoly_t2AffCoords F
      simp only [q, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      change ((t2ZRoot F)⁻¹) ^ 3 + (-(t2YRoot F / t2ZRoot F) ^ 2 - 3) * ((t2ZRoot F)⁻¹) ^ 2 +
        ((t2YRoot F / t2ZRoot F) ^ 3 + 2 * (t2YRoot F / t2ZRoot F) + 1) * (t2ZRoot F)⁻¹ +
        ((t2YRoot F / t2ZRoot F) ^ 2 - 3 * (t2YRoot F / t2ZRoot F) + 1) = 0
      unfold qfPoly at hQ; linear_combination hQ
  have hinv_int : IsIntegral F ((t2ZRoot F)⁻¹) := by
    have : FiniteDimensional F (IntermediateField.adjoin F {t2YRoot F / t2ZRoot F}) :=
      IntermediateField.adjoin.finiteDimensional hyz_int
    have : Algebra.IsIntegral F (IntermediateField.adjoin F {t2YRoot F / t2ZRoot F}) :=
      Algebra.IsIntegral.of_finite F _
    exact isIntegral_trans (A := IntermediateField.adjoin F {t2YRoot F / t2ZRoot F}) _ hx_int
  have hL_fin : FiniteDimensional F L := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    rintro x (rfl | rfl)
    · exact hyz_int
    · exact hinv_int
  have hz_mem : t2ZRoot F ∈ L := by
    have h1 : (t2ZRoot F)⁻¹ ∈ L := IntermediateField.subset_adjoin F _ (by simp)
    simpa [inv_inv] using L.inv_mem h1
  have hy_mem : t2YRoot F ∈ L := by
    have h1 : t2YRoot F / t2ZRoot F ∈ L := IntermediateField.subset_adjoin F _ (by simp)
    have h2 : (t2YRoot F / t2ZRoot F) * t2ZRoot F = t2YRoot F := div_mul_cancel₀ _ (t2ZRoot_ne_zero F)
    rw [← h2]; exact L.mul_mem h1 hz_mem
  have hQ1 : qfPoly (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 = 0 := by
    have := congrArg (t2Proj1 F) (qfPoly_affXK_affYK F)
    rw [map_qfPoly', map_one, map_zero] at this
    exact this
  have hC1 : t2Conic1 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 1 (t2YRoot F) (t2ZRoot F) = 0 :=
    (t2_primary_implies_InT2Conic hQ1 (t2Cubic_t2ZRoot F) (t2YRel_t2YRoot F)
      (t2Den_proj1_ne_zero F) (t2P3_proj1_ne_zero F)).1
  let v : Fin 6 → L := fun j => quadVec (1 : L) ⟨t2YRoot F, hy_mem⟩ ⟨t2ZRoot F, hz_mem⟩ j
  let c : Fin 6 → L := (t2SymMat1.map (Int.castRingHom L)).mulVec v
  have hc_ne : c ≠ 0 := by
    intro h0
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
    have hmul : (t2SymMat1Adj.map (Int.castRingHom L)) * (t2SymMat1.map (Int.castRingHom L)) =
        Matrix.diagonal (fun _ : Fin 6 => ((-342293 : ℤ) : L)) := by
      rw [← Matrix.map_mul, t2SymMat1Adj_mul]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal, hij]
    have hvec := congrArg ((t2SymMat1Adj.map (Int.castRingHom L)).mulVec) h0
    rw [Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero] at hvec
    have h0' : ((-342293 : ℤ) : L) * v 0 = 0 := by
      have := congrFun hvec 0
      simpa [Matrix.mulVec_diagonal] using this
    have hne : ((-342293 : ℤ) : L) ≠ 0 := by norm_num
    have hv0 : v 0 = 0 := (mul_eq_zero.mp h0').resolve_left hne
    simp [v, quadVec] at hv0
  have hY_trans_L : ∀ q : Polynomial L, Polynomial.eval₂ L.val (t2Proj1 F (affYK F)) q = 0 → q = 0 := by
    intro q hq
    by_contra hq0
    have hY_int_L : IsIntegral L (t2Proj1 F (affYK F)) :=
      IsAlgebraic.isIntegral (K := L) ⟨q, hq0, by rw [Polynomial.aeval_def]; exact hq⟩
    have : Algebra.IsIntegral F L := Algebra.IsIntegral.of_finite F L
    have hY_int_F : IsIntegral F (t2Proj1 F (affYK F)) := isIntegral_trans (A := L) _ hY_int_L
    have h1 : ∀ g : Polynomial F,
        t2Proj1 F (affToFuncField F (AdjoinRoot.of (qfPolyY F) g)) =
          Polynomial.aeval (t2Proj1 F (affYK F)) g := by
      intro g
      induction g using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 => simp only [map_add, ih1, ih2]
      | monomial n a =>
        simp only [Polynomial.aeval_monomial]
        have hc : AdjoinRoot.of (qfPolyY F) (Polynomial.monomial n a) =
            algebraMap F (QfAffRing F) a * (affY F) ^ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
        rw [hc, map_mul, map_pow, map_mul, map_pow]
        congr 1
        change t2Proj1 F (algebraMap (QfAffRing F) (QfFuncField F) (algebraMap F (QfAffRing F) a)) = _
        rw [← IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F)]
        exact (t2Proj1 F).commutes a
    rcases hY_int_F with ⟨g, hg_mon, hg_ev⟩
    have hg0 : g ≠ 0 := hg_mon.ne_zero
    have hg_aff : AdjoinRoot.of (qfPolyY F) g = 0 := by
      apply affToFuncField_injective F
      apply (t2Proj1 F).injective
      rw [map_zero, map_zero]
      change t2Proj1 F (affToFuncField F (AdjoinRoot.of (qfPolyY F) g)) = 0
      rw [h1 g]; exact hg_ev
    have hg_rf : algebraMap (Polynomial F) (RatFunc F) g = 0 :=
      (AdjoinRoot.of (qfPolyY_ratFunc F)).injective (by
        rw [map_zero, ← affToFuncField_of F g, hg_aff, map_zero])
    exact hg0 (IsFractionRing.injective (Polynomial F) (RatFunc F) (by rwa [map_zero]))
  have hcval : ∀ i : Fin 6, (c i).val = ∑ j : Fin 6, (t2SymMat1 i j : T2FuncField F) *
      quadVec (1 : T2FuncField F) (t2YRoot F) (t2ZRoot F) j := fun i => by
    change L.val (∑ j : Fin 6, (t2SymMat1 i j : L) * v j) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_intCast]
    congr 1
    fin_cases j <;> simp [v, quadVec]
  have hconic_expand :
      t2Conic1 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 1 (t2YRoot F) (t2ZRoot F) =
      algebraMap L (T2FuncField F) (c 0) * (t2Proj1 F (affXK F)) ^ 2 +
      (algebraMap L (T2FuncField F) (c 1) * t2Proj1 F (affYK F) + algebraMap L (T2FuncField F) (c 2)) *
        t2Proj1 F (affXK F) +
      (algebraMap L (T2FuncField F) (c 3) * (t2Proj1 F (affYK F)) ^ 2 +
        algebraMap L (T2FuncField F) (c 4) * t2Proj1 F (affYK F) + algebraMap L (T2FuncField F) (c 5)) := by
    have hsum : t2Conic1 (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 1 (t2YRoot F) (t2ZRoot F) =
        ∑ i : Fin 6, quadVec (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 i * (c i).val := by
      unfold t2Conic1 evalBiquad
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcval i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, Fin.sum_univ_six]
    change _ = (c 0).val * (t2Proj1 F (affXK F)) ^ 2 +
      ((c 1).val * t2Proj1 F (affYK F) + (c 2).val) * t2Proj1 F (affXK F) +
      ((c 3).val * (t2Proj1 F (affYK F)) ^ 2 + (c 4).val * t2Proj1 F (affYK F) + (c 5).val)
    simp only [quadVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact no_deg2_poly_on_qf (K := L) (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) hQ1
    (fun q hq => hY_trans_L q hq) c hc_ne (hconic_expand.symm.trans hC1)

/-- Injectivity of the second projection `t2Proj2Aff : QfAffRing F →ₐ[F] T2FuncField F`! -/
theorem t2Proj2Aff_injective (F : Type*) [Field F] [CharZero F] :
    Function.Injective (t2Proj2Aff F) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  let pbA := AdjoinRoot.powerBasis' (qfPolyY_monic F)
  have hdimA : pbA.dim = 3 := by simp [pbA, qfPolyY_natDegree]
  let p0 : Polynomial F := pbA.basis.repr a ⟨0, by omega⟩
  let p1 : Polynomial F := pbA.basis.repr a ⟨1, by omega⟩
  let p2 : Polynomial F := pbA.basis.repr a ⟨2, by omega⟩
  have ha_repr : a = AdjoinRoot.of (qfPolyY F) p0 + AdjoinRoot.of (qfPolyY F) p1 * affX F +
      AdjoinRoot.of (qfPolyY F) p2 * (affX F) ^ 2 := by
    have hsum := (pbA.basis.sum_repr a).symm
    have h3 : (∑ i : Fin pbA.dim, pbA.basis.repr a i • pbA.basis i) =
        ∑ i : Fin 3, pbA.basis.repr a ⟨i.1, by omega⟩ • pbA.basis ⟨i.1, by omega⟩ :=
      Finset.sum_equiv (finCongr hdimA) (fun _ => by simp) (fun _ _ => rfl)
    rw [h3, Fin.sum_univ_three] at hsum
    have hgen : pbA.gen = affX F := AdjoinRoot.powerBasis'_gen (qfPolyY_monic F)
    simpa [p0, p1, p2, pbA.basis_eq_pow, Algebra.smul_def, hgen] using hsum
  let ιY : Polynomial F →+* T2FuncField F :=
    Polynomial.eval₂RingHom (algebraMap F (T2FuncField F)) (t2YRoot F / t2ZRoot F)
  have hιY_inj : Function.Injective ιY :=
    (injective_iff_map_eq_zero ιY).mpr fun p hp =>
      t2YRoot_div_t2ZRoot_transcendental F p (by simpa [ιY, Polynomial.aeval_def] using hp)
  let ιRF : RatFunc F →+* T2FuncField F := IsFractionRing.lift (A := Polynomial F) (K := RatFunc F) hιY_inj
  let : Algebra (RatFunc F) (T2FuncField F) := ιRF.toAlgebra
  have hQ_root : Polynomial.eval₂ ιRF ((t2ZRoot F)⁻¹) (qfPolyY_ratFunc F) = 0 := by
    have hι : ∀ q : Polynomial F, ιRF (algebraMap (Polynomial F) (RatFunc F) q) = ιY q :=
      IsFractionRing.lift_algebraMap hιY_inj
    unfold qfPolyY_ratFunc qfPolyY
    rw [Polynomial.eval₂_map]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, RingHom.comp_apply, hι, ιY, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_sub, Polynomial.eval₂_neg, Polynomial.eval₂_one, Polynomial.eval₂_ofNat]
    have hQ := qfPoly_t2AffCoords F; unfold qfPoly at hQ; linear_combination hQ
  let Qx : Polynomial (RatFunc F) :=
    Polynomial.C (algebraMap (Polynomial F) (RatFunc F) p2) * Polynomial.X ^ 2 +
    Polynomial.C (algebraMap (Polynomial F) (RatFunc F) p1) * Polynomial.X +
    Polynomial.C (algebraMap (Polynomial F) (RatFunc F) p0)
  have hQx_root : Polynomial.eval₂ ιRF ((t2ZRoot F)⁻¹) Qx = 0 := by
    have hι : ∀ q : Polynomial F, ιRF (algebraMap (Polynomial F) (RatFunc F) q) = ιY q :=
      IsFractionRing.lift_algebraMap hιY_inj
    have hev : t2Proj2Aff F a =
        ιY p0 + ιY p1 * (t2ZRoot F)⁻¹ + ιY p2 * ((t2ZRoot F)⁻¹) ^ 2 := by
      conv_lhs => rw [ha_repr]
      simp only [map_add, map_mul, map_pow, t2Proj2Aff_affX, t2Proj2Aff_of]
      rfl
    rw [hev] at ha
    simp only [Qx, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, hι]
    linear_combination ha
  have hQx_zero : Qx = 0 := by
    by_contra hne
    have hmin : minpoly (RatFunc F) ((t2ZRoot F)⁻¹) = qfPolyY_ratFunc F :=
      (minpoly.eq_of_irreducible_of_monic (qfPolyY_ratFunc_irreducible F) hQ_root (qfPolyY_ratFunc_monic F)).symm
    have hdvd : qfPolyY_ratFunc F ∣ Qx := by
      rw [← hmin]; exact minpoly.dvd (RatFunc F) ((t2ZRoot F)⁻¹) hQx_root
    have hle3 : 3 ≤ Qx.natDegree := by
      rw [← qfPolyY_ratFunc_natDegree F]; exact Polynomial.natDegree_le_of_dvd hdvd hne
    have hdeg2 : Qx.natDegree ≤ 2 := by
      refine Polynomial.natDegree_le_of_degree_le ?_
      have hd2 : (Polynomial.C (algebraMap (Polynomial F) (RatFunc F) p2) * Polynomial.X ^ 2).degree ≤ 2 := by
        calc (Polynomial.C _ * Polynomial.X ^ 2).degree
            ≤ (Polynomial.C _).degree + (Polynomial.X ^ 2).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by simp)
          _ = 2 := by decide
      have hd1 : (Polynomial.C (algebraMap (Polynomial F) (RatFunc F) p1) * Polynomial.X).degree ≤ 2 := by
        calc (Polynomial.C _ * Polynomial.X).degree
            ≤ (Polynomial.C _).degree + (Polynomial.X).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ ≤ 2 := by decide
      have hd0 : (Polynomial.C (algebraMap (Polynomial F) (RatFunc F) p0)).degree ≤ 2 :=
        Polynomial.degree_C_le.trans (by decide)
      exact (Polynomial.degree_add_le _ _).trans (max_le ((Polynomial.degree_add_le _ _).trans (max_le hd2 hd1)) hd0)
    omega
  have hinjRF : Function.Injective (algebraMap (Polynomial F) (RatFunc F)) :=
    IsFractionRing.injective (Polynomial F) (RatFunc F)
  have hp0_0 : p0 = 0 := hinjRF (by
    rw [map_zero]
    have := congrArg (fun q : Polynomial (RatFunc F) => q.coeff 0) hQx_zero
    simp only [Qx, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, Polynomial.coeff_zero] at this
    simpa using this)
  have hp1_0 : p1 = 0 := hinjRF (by
    rw [map_zero]
    have := congrArg (fun q : Polynomial (RatFunc F) => q.coeff 1) hQx_zero
    simp only [Qx, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, Polynomial.coeff_zero] at this
    simpa using this)
  have hp2_0 : p2 = 0 := hinjRF (by
    rw [map_zero]
    have := congrArg (fun q : Polynomial (RatFunc F) => q.coeff 2) hQx_zero
    simp only [Qx, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, Polynomial.coeff_zero] at this
    simpa using this)
  rw [ha_repr, hp0_0, hp1_0, hp2_0]; simp

/-- Second projection `π₂ : QfFuncField F →ₐ[F] T2FuncField F` (`X ↦ 1/z', Y ↦ y'/z'`). -/
noncomputable def t2Proj2 (F : Type*) [Field F] [CharZero F] :
    QfFuncField F →ₐ[F] T2FuncField F where
  toRingHom := IsFractionRing.lift (A := QfAffRing F) (K := QfFuncField F) (t2Proj2Aff_injective F)
  commutes' c := by
    change IsFractionRing.lift (A := QfAffRing F) (K := QfFuncField F) (t2Proj2Aff_injective F)
      (algebraMap F (QfFuncField F) c) = _
    rw [IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F),
      IsFractionRing.lift_algebraMap (t2Proj2Aff_injective F)]
    exact (t2Proj2Aff F).commutes c

theorem t2Proj2_affXK (F : Type*) [Field F] [CharZero F] :
    t2Proj2 F (affXK F) = (t2ZRoot F)⁻¹ := by
  change IsFractionRing.lift (A := QfAffRing F) (K := QfFuncField F) (t2Proj2Aff_injective F)
    (algebraMap (QfAffRing F) (QfFuncField F) (affX F)) = _
  rw [IsFractionRing.lift_algebraMap (t2Proj2Aff_injective F)]; exact t2Proj2Aff_affX F

theorem t2Proj2_affYK (F : Type*) [Field F] [CharZero F] :
    t2Proj2 F (affYK F) = t2YRoot F / t2ZRoot F := by
  change IsFractionRing.lift (A := QfAffRing F) (K := QfFuncField F) (t2Proj2Aff_injective F)
    (algebraMap (QfAffRing F) (QfFuncField F) (affY F)) = _
  rw [IsFractionRing.lift_algebraMap (t2Proj2Aff_injective F)]; exact t2Proj2Aff_affY F

private theorem t2SwapHom_proof (F : Type*) [Field F] [CharZero F] :
    Polynomial.eval₂ (t2Proj2 F).toRingHom ((t2Proj1 F (affXK F))⁻¹) (t2PolyK F) = 0 := by
  have hQ : qfPoly (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 = 0 := by
    have := congrArg (t2Proj1 F) (qfPoly_affXK_affYK F)
    rw [map_qfPoly', map_one, map_zero] at this
    exact this
  have hX1_ne : t2Proj1 F (affXK F) ≠ 0 := fun h0 =>
    affXK_ne_zero F ((t2Proj1 F).injective (by rwa [map_zero]))
  have hsym := (t2_symm_proj hQ (t2Cubic_t2ZRoot F) (t2YRel_t2YRoot F)
    (t2Den_proj1_ne_zero F) (t2P3_proj1_ne_zero F) hX1_ne).1
  have hcz : t2Cubic ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 ((t2Proj1 F (affXK F))⁻¹) = 0 := by
    have hz := t2ZRoot_ne_zero F
    have h1 : (t2ZRoot F)⁻¹ * t2ZRoot F = 1 := inv_mul_cancel₀ hz
    have hh := t2Cubic_homog (t2ZRoot F)⁻¹ 1 (t2YRoot F) (t2ZRoot F) ((t2Proj1 F (affXK F))⁻¹)
    rw [mul_one, h1, ← div_eq_inv_mul] at hh
    rw [one_div] at hsym
    rw [hh, hsym, mul_zero]
  have hd2_ne : t2Den ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 ≠ 0 := by
    have heq : t2Den ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 = t2Proj2 F (t2Den (affXK F) (affYK F) 1) := by
      rw [map_t2Den', t2Proj2_affXK, t2Proj2_affYK, map_one]
    rw [heq]; intro h0; exact t2DenK_ne_zero F ((t2Proj2 F).injective (by rwa [map_zero]))
  dsimp only [t2PolyK]
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_div₀]
  have hD : t2Proj2 F (t2Den (affXK F) (affYK F) 1) = t2Den ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 := by
    rw [map_t2Den', t2Proj2_affXK, t2Proj2_affYK, map_one]
  have hE1 : t2Proj2 F (t2E1z (affXK F) (affYK F) 1) = t2E1z ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 := by
    rw [map_t2E1z', t2Proj2_affXK, t2Proj2_affYK, map_one]
  have hE2 : t2Proj2 F (t2E2z (affXK F) (affYK F) 1) = t2E2z ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 := by
    rw [map_t2E2z', t2Proj2_affXK, t2Proj2_affYK, map_one]
  have hE3 : t2Proj2 F (t2E3z (affXK F) (affYK F) 1) = t2E3z ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 := by
    rw [map_t2E3z', t2Proj2_affXK, t2Proj2_affYK, map_one]
  rw [hD, hE1, hE2, hE3]
  have hmul : t2Den ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 *
      (((t2Proj1 F (affXK F))⁻¹) ^ 3 -
        t2E1z ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 / t2Den ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 *
          ((t2Proj1 F (affXK F))⁻¹) ^ 2 +
        t2E2z ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 / t2Den ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 *
          (t2Proj1 F (affXK F))⁻¹ -
        t2E3z ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 / t2Den ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1) = 0 := by
    calc _ = t2Cubic ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 ((t2Proj1 F (affXK F))⁻¹) := by
          dsimp only [t2Cubic]; field_simp [hd2_ne]
      _ = 0 := hcz
  exact (mul_eq_zero.mp hmul).resolve_left hd2_ne

/-- The exact symmetry involution `τ : T2FuncField F ≃ₐ[F] T2FuncField F` swapping `t2Proj1 ↔ t2Proj2`! -/
noncomputable def t2SwapHom (F : Type*) [Field F] [CharZero F] :
    T2FuncField F →ₐ[F] T2FuncField F where
  toRingHom := AdjoinRoot.lift (t2Proj2 F).toRingHom ((t2Proj1 F (affXK F))⁻¹) (t2SwapHom_proof F)
  commutes' c := by
    change AdjoinRoot.lift (t2Proj2 F).toRingHom _ (t2SwapHom_proof F)
      (AdjoinRoot.of (t2PolyK F) (algebraMap F (QfFuncField F) c)) = _
    rw [AdjoinRoot.lift_of]
    exact (t2Proj2 F).commutes c

theorem t2SwapHom_proj1 (F : Type*) [Field F] [CharZero F] (a : QfFuncField F) :
    t2SwapHom F (t2Proj1 F a) = t2Proj2 F a := by
  change AdjoinRoot.lift (t2Proj2 F).toRingHom ((t2Proj1 F (affXK F))⁻¹) (t2SwapHom_proof F)
    (AdjoinRoot.of (t2PolyK F) a) = (t2Proj2 F).toRingHom a
  exact AdjoinRoot.lift_of (t2SwapHom_proof F)

theorem t2SwapHom_zRoot (F : Type*) [Field F] [CharZero F] :
    t2SwapHom F (t2ZRoot F) = (t2Proj1 F (affXK F))⁻¹ := by
  simp [t2SwapHom, t2ZRoot]

theorem t2SwapHom_yRoot (F : Type*) [Field F] [CharZero F] :
    t2SwapHom F (t2YRoot F) = t2Proj1 F (affYK F) / t2Proj1 F (affXK F) := by
  have hQ : qfPoly (t2Proj1 F (affXK F)) (t2Proj1 F (affYK F)) 1 = 0 := by
    have := congrArg (t2Proj1 F) (qfPoly_affXK_affYK F)
    rw [map_qfPoly', map_one, map_zero] at this
    exact this
  have hX1_ne : t2Proj1 F (affXK F) ≠ 0 := fun h0 =>
    affXK_ne_zero F ((t2Proj1 F).injective (by rwa [map_zero]))
  have hsym := (t2_symm_proj hQ (t2Cubic_t2ZRoot F) (t2YRel_t2YRoot F)
    (t2Den_proj1_ne_zero F) (t2P3_proj1_ne_zero F) hX1_ne).2
  have hy2 : t2YRel ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1
      (t2Proj1 F (affYK F) / t2Proj1 F (affXK F)) ((t2Proj1 F (affXK F))⁻¹) = 0 := by
    have hz := t2ZRoot_ne_zero F
    have h1 : (t2ZRoot F)⁻¹ * t2ZRoot F = 1 := inv_mul_cancel₀ hz
    have hh := t2YRel_homog (t2ZRoot F)⁻¹ 1 (t2YRoot F) (t2ZRoot F)
      (t2Proj1 F (affYK F) / t2Proj1 F (affXK F)) ((t2Proj1 F (affXK F))⁻¹)
    rw [mul_one, h1, ← div_eq_inv_mul] at hh
    rw [one_div] at hsym
    rw [hh, hsym, mul_zero]
  have hp32_ne : t2P3 ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 ≠ 0 := by
    have heq : t2P3 ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 = t2Proj2 F (t2P3 (affXK F) (affYK F) 1) := by
      rw [map_t2P3', t2Proj2_affXK, t2Proj2_affYK, map_one]
    rw [heq]; intro h0; exact t2P3K_ne_zero F ((t2Proj2 F).injective (by rwa [map_zero]))
  have hswap_yrel := congrArg (t2SwapHom F) (t2YRel_t2YRoot F)
  dsimp only [t2YRel] at hswap_yrel
  rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_zero,
    map_t2P0', map_t2P1', map_t2P2', map_t2P3', map_one,
    t2SwapHom_proj1, t2SwapHom_proj1, t2Proj2_affXK, t2Proj2_affYK, t2SwapHom_zRoot] at hswap_yrel
  have hdiff : t2P3 ((t2ZRoot F)⁻¹) (t2YRoot F / t2ZRoot F) 1 *
      (t2SwapHom F (t2YRoot F) - t2Proj1 F (affYK F) / t2Proj1 F (affXK F)) = 0 := by
    dsimp only [t2YRel] at hy2
    linear_combination hswap_yrel - hy2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hp32_ne)

theorem t2SwapHom_proj2 (F : Type*) [Field F] [CharZero F] (a : QfFuncField F) :
    t2SwapHom F (t2Proj2 F a) = t2Proj1 F a := by
  have hX1_ne : t2Proj1 F (affXK F) ≠ 0 := fun h0 =>
    affXK_ne_zero F ((t2Proj1 F).injective (by rwa [map_zero]))
  have hX : t2SwapHom F (t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (affX F))) =
      t2Proj1 F (algebraMap (QfAffRing F) (QfFuncField F) (affX F)) := by
    change t2SwapHom F (t2Proj2 F (affXK F)) = t2Proj1 F (affXK F)
    rw [t2Proj2_affXK, map_inv₀, t2SwapHom_zRoot, inv_inv]
  have hY : t2SwapHom F (t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (affY F))) =
      t2Proj1 F (algebraMap (QfAffRing F) (QfFuncField F) (affY F)) := by
    change t2SwapHom F (t2Proj2 F (affYK F)) = t2Proj1 F (affYK F)
    rw [t2Proj2_affYK, map_div₀, t2SwapHom_yRoot, t2SwapHom_zRoot]
    field_simp [hX1_ne]
  have hP : ∀ q : Polynomial F,
      t2SwapHom F (t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) q))) =
        t2Proj1 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) q)) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp only [map_add, ih1, ih2]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hc : AdjoinRoot.of (qfPolyY F) (Polynomial.C c) = algebraMap F (QfAffRing F) c := rfl
      have hXy : AdjoinRoot.of (qfPolyY F) Polynomial.X = affY F := rfl
      rw [hc, hXy, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hY]
      rw [← IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F),
        (t2Proj2 F).commutes, (t2SwapHom F).commutes, map_mul, map_pow, (t2Proj1 F).commutes]
  have haff : ∀ r : QfAffRing F,
      t2SwapHom F (t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) r)) =
        t2Proj1 F (algebraMap (QfAffRing F) (QfFuncField F) r) := by
    intro r
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective r
    induction P using Polynomial.induction_on' with
    | add P1 P2 ih1 ih2 => simp only [map_add, ih1, ih2]
    | monomial n q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC : AdjoinRoot.mk (qfPolyY F) (Polynomial.C q) = AdjoinRoot.of (qfPolyY F) q := rfl
      have hX' : AdjoinRoot.mk (qfPolyY F) Polynomial.X = affX F := rfl
      rw [hC, hX', map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hP q, hX, map_mul, map_pow]
  obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective (A := QfAffRing F) a
  simp only [map_div₀, haff num, haff den]

theorem t2SwapHom_invol (F : Type*) [Field F] [CharZero F] (w : T2FuncField F) :
    t2SwapHom F (t2SwapHom F w) = w := by
  let pb := AdjoinRoot.powerBasis (t2PolyK_monic F).ne_zero
  rw [← pb.basis.sum_repr w, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pb.basis_eq_pow, Algebra.smul_def]
  change t2SwapHom F (t2SwapHom F (t2Proj1 F (pb.basis.repr w i) * t2ZRoot F ^ (i : ℕ))) =
    t2Proj1 F (pb.basis.repr w i) * t2ZRoot F ^ (i : ℕ)
  simp only [map_mul, map_pow, t2SwapHom_proj1, t2SwapHom_proj2, t2SwapHom_zRoot, map_inv₀,
    t2Proj2_affXK, inv_inv]

/-- `t2Swap F : T2FuncField F ≃ₐ[F] T2FuncField F` as an `F`-algebra automorphism of order 2. -/
noncomputable def t2Swap (F : Type*) [Field F] [CharZero F] :
    T2FuncField F ≃ₐ[F] T2FuncField F :=
  AlgEquiv.ofAlgHom (t2SwapHom F) (t2SwapHom F)
    (AlgHom.ext (t2SwapHom_invol F)) (AlgHom.ext (t2SwapHom_invol F))

theorem t2Swap_proj1 (F : Type*) [Field F] [CharZero F] (a : QfFuncField F) :
    t2Swap F (t2Proj1 F a) = t2Proj2 F a := t2SwapHom_proj1 F a

theorem t2Swap_proj2 (F : Type*) [Field F] [CharZero F] (a : QfFuncField F) :
    t2Swap F (t2Proj2 F a) = t2Proj1 F a := t2SwapHom_proj2 F a

theorem t2Swap_symm (F : Type*) [Field F] [CharZero F] :
    (t2Swap F).symm = t2Swap F := rfl

/-! ### The Correspondence Norm `t2Norm` and Base-Change Functoriality `mapT2Func` -/

/-- Multiplicative norm `t2Norm F g := N_{F(Γ_{T₂})/F(Q_f)}(π₂(g))` on `(QfFuncField F)ˣ`. -/
noncomputable def t2Norm (F : Type*) [Field F] [CharZero F] :
    (QfFuncField F)ˣ →* (QfFuncField F)ˣ :=
  (Units.map (Algebra.norm (QfFuncField F) (S := T2FuncField F))).comp
    (Units.map (t2Proj2 F).toRingHom.toMonoidHom)

theorem t2Norm_val (F : Type*) [Field F] [CharZero F] (g : (QfFuncField F)ˣ) :
    (t2Norm F g).val = Algebra.norm (QfFuncField F) (t2Proj2 F g.val) := rfl

/-- Field homomorphism `T2FuncField F →+* T2FuncField L` induced by `φ : F →+* L` (char 0). -/
noncomputable def mapT2Func {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    (φ : F →+* L) : T2FuncField F →+* T2FuncField L :=
  AdjoinRoot.lift ((AdjoinRoot.of (t2PolyK L)).comp (mapFunc φ)) (t2ZRoot L) (by
    have hmap_poly : (t2PolyK F).map (mapFunc φ) = t2PolyK L := by
      have hX : mapFunc φ (affXK F) = affXK L := by
        rw [affXK, mapFunc_algebraMap_aff, mapAff_affX]; rfl
      have hY : mapFunc φ (affYK F) = affYK L := by
        rw [affYK, mapFunc_algebraMap_aff, mapAff_affY]; rfl
      have hDen : mapFunc φ (t2Den (affXK F) (affYK F) 1) = t2Den (affXK L) (affYK L) 1 := by
        rw [map_t2Den', hX, hY, map_one]
      have hE1 : mapFunc φ (t2E1z (affXK F) (affYK F) 1) = t2E1z (affXK L) (affYK L) 1 := by
        rw [map_t2E1z', hX, hY, map_one]
      have hE2 : mapFunc φ (t2E2z (affXK F) (affYK F) 1) = t2E2z (affXK L) (affYK L) 1 := by
        rw [map_t2E2z', hX, hY, map_one]
      have hE3 : mapFunc φ (t2E3z (affXK F) (affYK F) 1) = t2E3z (affXK L) (affYK L) 1 := by
        rw [map_t2E3z', hX, hY, map_one]
      simp only [t2PolyK, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_div₀, hDen, hE1, hE2, hE3]
    rw [← Polynomial.eval₂_map, hmap_poly]
    exact AdjoinRoot.eval₂_root (t2PolyK L))

theorem mapT2Func_proj1 {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    (φ : F →+* L) (a : QfFuncField F) :
    mapT2Func φ (t2Proj1 F a) = t2Proj1 L (mapFunc φ a) := by
  exact AdjoinRoot.lift_of _

theorem mapT2Func_zRoot {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    (φ : F →+* L) :
    mapT2Func φ (t2ZRoot F) = t2ZRoot L := by
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.root (t2PolyK F)) = _
  simp

theorem mapT2Func_yRoot {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    (φ : F →+* L) :
    mapT2Func φ (t2YRoot F) = t2YRoot L := by
  have hX : mapFunc φ (affXK F) = affXK L := by rw [affXK, mapFunc_algebraMap_aff, mapAff_affX]; rfl
  have hY : mapFunc φ (affYK F) = affYK L := by rw [affYK, mapFunc_algebraMap_aff, mapAff_affY]; rfl
  dsimp only [t2YRoot]
  rw [map_div₀, map_neg, map_add, map_add, map_mul, map_mul, map_pow,
    map_t2P0', map_t2P1', map_t2P2', map_t2P3', map_one,
    mapT2Func_proj1, mapT2Func_proj1, mapT2Func_zRoot, hX, hY]

theorem mapT2Func_proj2 {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    (φ : F →+* L) (a : QfFuncField F) :
    mapT2Func φ (t2Proj2 F a) = t2Proj2 L (mapFunc φ a) := by
  have hX : mapT2Func φ (t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (affX F))) =
      t2Proj2 L (mapFunc φ (algebraMap (QfAffRing F) (QfFuncField F) (affX F))) := by
    rw [mapFunc_algebraMap_aff, mapAff_affX]
    change mapT2Func φ (t2Proj2 F (affXK F)) = t2Proj2 L (affXK L)
    rw [t2Proj2_affXK, t2Proj2_affXK, map_inv₀, mapT2Func_zRoot]
  have hY : mapT2Func φ (t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (affY F))) =
      t2Proj2 L (mapFunc φ (algebraMap (QfAffRing F) (QfFuncField F) (affY F))) := by
    rw [mapFunc_algebraMap_aff, mapAff_affY]
    change mapT2Func φ (t2Proj2 F (affYK F)) = t2Proj2 L (affYK L)
    rw [t2Proj2_affYK, t2Proj2_affYK, map_div₀, mapT2Func_yRoot, mapT2Func_zRoot]
  have hP : ∀ q : Polynomial F,
      mapT2Func φ (t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) q))) =
        t2Proj2 L (mapFunc φ (algebraMap (QfAffRing F) (QfFuncField F) (AdjoinRoot.of (qfPolyY F) q))) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp only [map_add, ih1, ih2]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hc : AdjoinRoot.of (qfPolyY F) (Polynomial.C c) = algebraMap F (QfAffRing F) c := rfl
      have hXy : AdjoinRoot.of (qfPolyY F) Polynomial.X = affY F := rfl
      rw [hc, hXy]
      simp only [map_mul, map_pow]
      have h1 : mapT2Func φ (t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) (algebraMap F (QfAffRing F) c))) =
          t2Proj2 L (mapFunc φ (algebraMap (QfAffRing F) (QfFuncField F) (algebraMap F (QfAffRing F) c))) := by
        rw [← IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F), mapFunc_algebraMap,
          (t2Proj2 F).commutes, (t2Proj2 L).commutes]
        change mapT2Func φ (t2Proj1 F (algebraMap F (QfFuncField F) c)) =
          t2Proj1 L (algebraMap L (QfFuncField L) (φ c))
        rw [mapT2Func_proj1, mapFunc_algebraMap]
      rw [h1, hY]
  have haff : ∀ r : QfAffRing F,
      mapT2Func φ (t2Proj2 F (algebraMap (QfAffRing F) (QfFuncField F) r)) =
        t2Proj2 L (mapFunc φ (algebraMap (QfAffRing F) (QfFuncField F) r)) := by
    intro r
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective r
    induction P using Polynomial.induction_on' with
    | add P1 P2 ih1 ih2 => simp only [map_add, ih1, ih2]
    | monomial n q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC : AdjoinRoot.mk (qfPolyY F) (Polynomial.C q) = AdjoinRoot.of (qfPolyY F) q := rfl
      have hX' : AdjoinRoot.mk (qfPolyY F) Polynomial.X = affX F := rfl
      rw [hC, hX']
      simp only [map_mul, map_pow, hP q, hX]
  obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective (A := QfAffRing F) a
  simp only [map_div₀, haff num, haff den]

/-- Base-change compatibility of the correspondence norm `t2Norm`:
`mapFuncU φ (t2Norm F g) = t2Norm L (mapFuncU φ g)`. -/
theorem mapFuncU_t2Norm {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    (φ : F →+* L) (g : (QfFuncField F)ˣ) :
    mapFuncU φ (t2Norm F g) = t2Norm L (mapFuncU φ g) := by
  ext
  change mapFunc φ (Algebra.norm (QfFuncField F) (t2Proj2 F g.val)) =
    Algebra.norm (QfFuncField L) (t2Proj2 L (mapFunc φ g.val))
  let pbF := AdjoinRoot.powerBasis (t2PolyK_monic F).ne_zero
  let pbL := AdjoinRoot.powerBasis (t2PolyK_monic L).ne_zero
  have hdimF : pbF.dim = 3 := by simp [pbF, t2PolyK_natDegree]
  have hdimL : pbL.dim = 3 := by simp [pbL, t2PolyK_natDegree]
  let bF : Module.Basis (Fin 3) (QfFuncField F) (T2FuncField F) := pbF.basis.reindex (finCongr hdimF)
  let bL : Module.Basis (Fin 3) (QfFuncField L) (T2FuncField L) := pbL.basis.reindex (finCongr hdimL)
  rw [Algebra.norm_eq_matrix_det bF, Algebra.norm_eq_matrix_det bL, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  have hmap_b : ∀ k : Fin 3, mapT2Func φ (bF k) = bL k := fun k => by
    have h1 : bF k = (t2ZRoot F) ^ (k : ℕ) := by simp [bF, pbF, AdjoinRoot.powerBasis_gen, t2ZRoot]
    have h2 : bL k = (t2ZRoot L) ^ (k : ℕ) := by simp [bL, pbL, AdjoinRoot.powerBasis_gen, t2ZRoot]
    rw [h1, h2, map_pow, mapT2Func_zRoot]
  have hmulF : t2Proj2 F g.val * bF j =
      ∑ k : Fin 3, Algebra.leftMulMatrix bF (t2Proj2 F g.val) k j • bF k := by
    conv_lhs => rw [← bF.sum_repr (t2Proj2 F g.val * bF j)]
    refine Finset.sum_congr rfl fun k _ => by rw [Algebra.leftMulMatrix_eq_repr_mul]
  have hmulL : t2Proj2 L (mapFunc φ g.val) * bL j =
      ∑ k : Fin 3, mapFunc φ (Algebra.leftMulMatrix bF (t2Proj2 F g.val) k j) • bL k := by
    rw [← mapT2Func_proj2 φ g.val, ← hmap_b j, ← map_mul, hmulF, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hmap_b k]
    congr 1
    exact mapT2Func_proj1 φ _
  rw [Algebra.leftMulMatrix_eq_repr_mul bL, hmulL, map_sum, Finset.sum_apply', Finset.sum_eq_single i]
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bL.repr_self, Finsupp.single_eq_same, mul_one]
  · intro l _ hli
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bL.repr_self,
      Finsupp.single_eq_of_ne hli.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

end Stage2
end BdmtvSplitCartan13
