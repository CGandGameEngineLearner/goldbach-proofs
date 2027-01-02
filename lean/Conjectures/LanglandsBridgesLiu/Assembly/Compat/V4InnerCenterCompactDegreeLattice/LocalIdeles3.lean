-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.LocalIdeles3.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 675026d429fc7c84ca64c3c545814e61a0acb2f71532442fbfd558e9fbfa23a3.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Picard
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Center
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart2
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart3
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart4
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.EqsGroup
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.OrdComplete
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.GlobalOrbit
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.GlobalDeg
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.LocalIdeles
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.LocalIdeles2
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree

noncomputable section
namespace ICCDL
open MvPolynomial LB4Liuxiv LB4Liuxiv.FunctionFieldIdeleDivisor LB4Liuxiv.FunctionFieldPrincipalDegree
open scoped Matrix

section LocalCompactAndOrd

private lemma functionField_of_finite (p : ℕ) [Fact p.Prime]
    {F L : Type} [Field F] [Field L] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Algebra F L] [FiniteDimensional F L] :
    letI : Algebra (RatFunc (ZMod p)) L :=
      ((algebraMap F L).comp (algebraMap (RatFunc (ZMod p)) F)).toAlgebra
    FunctionField (ZMod p) L := by
  classical
  letI : Algebra (RatFunc (ZMod p)) L :=
    ((algebraMap F L).comp (algebraMap (RatFunc (ZMod p)) F)).toAlgebra
  haveI hF : Module.Finite (RatFunc (ZMod p)) F := inferInstance
  let bF := Module.finBasis (RatFunc (ZMod p)) F
  let bL := Module.finBasis F L
  let s : Finset L := Finset.univ.image fun ij : Fin (Module.finrank (RatFunc (ZMod p)) F) × Fin (Module.finrank F L) =>
    algebraMap F L (bF ij.1) * bL ij.2
  refine ⟨⟨s, eq_top_iff.mpr fun x _ => ?_⟩⟩
  have hx : x = ∑ j, algebraMap F L (bL.repr x j) * bL j := by
    conv_lhs => rw [← bL.sum_repr x]
    exact Finset.sum_congr rfl fun j _ => Algebra.smul_def _ _
  rw [hx]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hc : bL.repr x j = ∑ i, algebraMap (RatFunc (ZMod p)) F (bF.repr (bL.repr x j) i) * bF i := by
    conv_lhs => rw [← bF.sum_repr (bL.repr x j)]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  rw [hc, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_mul, mul_assoc]
  change bF.repr (bL.repr x j) i • (algebraMap F L (bF i) * bL j) ∈ Submodule.span (RatFunc (ZMod p)) (s : Set L)
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))

private lemma local_compact_and_ord_L_aux {p : ℕ} [Fact p.Prime]
    {F L : Type} [Field F] [Field L] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (ιLB : L →ₐ[F] AlgebraicClosure F)
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    [v.val.valuation.IsRankOneDiscrete]
    (V : ValuationSubring (AlgebraicClosure F))
    [(V.comap ιLB.toRingHom).valuation.IsRankOneDiscrete]
    (hcomapF : V.comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (e_v : ℕ) (γ_v : V.ValueGroup)
    (hval_F : let inc := fun x : AlgebraicClosure F =>
                (↑(WithVal.toVal V.valuation x) : V.valuation.Completion)
              ∀ y : Fˣ, haveI := v.property
              Valued.v (inc (algebraMap F (AlgebraicClosure F) y.val)) =
                γ_v ^ LB4Liuxiv.DiscreteValuationOrder.ord v.val.valuation y)
    (hord_map : let w0 := V.comap ιLB.toRingHom
                haveI := v.property
                haveI := (dvr_and_prime_of_comap (F := F) (L := L) v.val w0 (by
                  ext c; have hc := SetLike.ext_iff.mp hcomapF c
                  change ιLB (algebraMap F L c) ∈ V ↔ c ∈ v.val
                  rwa [ιLB.commutes c])).1
                ∀ y : Fˣ,
                  LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation
                    (Units.map (algebraMap F L).toMonoidHom y) =
                  (e_v : ℤ) * LB4Liuxiv.DiscreteValuationOrder.ord v.val.valuation y) :
    let E := V.valuation.Completion
    let O : Subring E := (Valued.v (R := E)).valuationSubring.toSubring
    let inc : AlgebraicClosure F →+* E :=
      UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
    let w0 : ValuationSubring L := V.comap ιLB.toRingHom
    letI := v.property
    let hw0_dvr := (dvr_and_prime_of_comap (F := F) (L := L) v.val w0 (by
      ext c; have hc := SetLike.ext_iff.mp hcomapF c
      change ιLB (algebraMap F L c) ∈ V ↔ c ∈ v.val
      rwa [ιLB.commutes c])).1
    letI := hw0_dvr
    let C : Set E := (O : Set E) ∩ closure (inc '' Set.range ιLB)
    ∃ γL : V.ValueGroup,
      IsCompact C ∧ C ⊆ (O : Set E) ∧
      0 < γL ∧ γL < 1 ∧
      γL ^ (e_v : ℤ) = γ_v ∧
      (∀ x : Lˣ, Valued.v (inc (ιLB x.val)) = γL ^ LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation x) ∧
      (∀ x ∈ closure (inc '' Set.range ιLB), x ≠ 0 →
        ∃ m : ℤ, Valued.v x = γL ^ m) := by
  letI : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  letI : IsScalarTower (ZMod p) (RatFunc (ZMod p)) F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra (ZMod p) L :=
    ((algebraMap F L).comp (algebraMap (ZMod p) F)).toAlgebra
  letI : IsScalarTower (ZMod p) F L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra (RatFunc (ZMod p)) L :=
    ((algebraMap F L).comp (algebraMap (RatFunc (ZMod p)) F)).toAlgebra
  letI : IsScalarTower (RatFunc (ZMod p)) F L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower (ZMod p) (RatFunc (ZMod p)) L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FunctionField (ZMod p) L := Module.Finite.trans F L
  let kL := constSubfield p L
  letI : Algebra (RatFunc kL) L := (constRatFuncHom p L).toAlgebra
  let hkL : IsGlobalFunctionField kL L := isGlobalFunctionField_constSubfield p L
  let B := AlgebraicClosure F
  let E := V.valuation.Completion
  let O : Subring E := (Valued.v (R := E)).valuationSubring.toSubring
  let inc : B →+* E :=
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
  let w0 : ValuationSubring L := V.comap ιLB.toRingHom
  have hcomap_FL : w0.comap (algebraMap F L) = v.val := by
    ext c; have hc := SetLike.ext_iff.mp hcomapF c
    change ιLB (algebraMap F L c) ∈ V ↔ c ∈ v.val
    rwa [ιLB.commutes c]
  haveI : IsDiscreteValuationRing v.val := v.property
  haveI : IsDiscreteValuationRing w0 :=
    (dvr_and_prime_of_comap (F := F) (L := L) v.val w0 hcomap_FL).1
  let w0P : GlobalFunctionFieldPlace kL L := placeEquiv hkL ⟨w0, inferInstance⟩
  have hinc_v : ∀ b : B, Valued.v (inc b) = V.valuation b := fun b =>
    Valued.valuedCompletion_apply (WithVal.toVal V.valuation b)
  obtain ⟨πL, hπL⟩ := LB4Liuxiv.DiscreteValuationOrder.exists_order_one w0.valuation
  let γL : V.ValueGroup := Valued.v (inc (ιLB πL.val))
  have hγL_bd : 0 < γL ∧ γL < 1 := by
    have hγ_eq : γL = V.valuation (ιLB πL.val) := hinc_v _
    refine ⟨by rw [hγ_eq, zero_lt_iff, ne_eq, Valuation.zero_iff]
               exact fun h0 => πL.ne_zero (ιLB.injective (by rwa [map_zero])), ?_⟩
    have hlt := (LB4Liuxiv.DiscreteValuationOrder.ord_pos_iff w0.valuation πL).mp (by rw [hπL]; omega)
    rw [hγ_eq]
    have hle : V.valuation (ιLB πL.val) ≤ 1 := (V.valuation_le_one_iff _).mpr ((w0.valuation_le_one_iff _).mp hlt.le)
    refine lt_of_le_of_ne hle fun he => hlt.not_ge ?_
    have hinv : w0.valuation πL.val⁻¹ ≤ 1 := (w0.valuation_le_one_iff _).mpr (by
      change ιLB πL.val⁻¹ ∈ V; rw [map_inv₀, ← V.valuation_le_one_iff, map_inv₀, he, inv_one])
    rw [map_inv₀] at hinv
    exact (inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr πL.ne_zero))).mp hinv
  have hval_L : ∀ x : Lˣ, Valued.v (inc (ιLB x.val)) =
      γL ^ LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation x := fun x => by
    let m : ℤ := LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation x
    let u : Lˣ := x * πL⁻¹ ^ m
    have hu_ord : LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation u = 0 := by
      rw [LB4Liuxiv.DiscreteValuationOrder.ord_mul, LB4Liuxiv.DiscreteValuationOrder.ord_zpow,
        LB4Liuxiv.DiscreteValuationOrder.ord_inv, hπL]; omega
    have hu_le : V.valuation (ιLB u.val) ≤ 1 := (V.valuation_le_one_iff (ιLB u.val)).mpr
      ((w0.valuation_le_one_iff u.val).mp ((LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff w0.valuation u).mp (by omega)))
    have hu_ge : V.valuation (ιLB u⁻¹.val) ≤ 1 := (V.valuation_le_one_iff (ιLB u⁻¹.val)).mpr
      ((w0.valuation_le_one_iff u⁻¹.val).mp ((LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff w0.valuation u⁻¹).mp (by
        rw [LB4Liuxiv.DiscreteValuationOrder.ord_inv]; omega)))
    have hu_eq : V.valuation (ιLB u.val) = 1 := le_antisymm hu_le (by
      have hpos : 0 < V.valuation (ιLB u.val) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr fun h0 => u.ne_zero (ιLB.injective (by rwa [map_zero])))
      have hinv : (V.valuation (ιLB u.val))⁻¹ ≤ 1 := by
        simpa [map_inv₀] using hu_ge
      exact (inv_le_one₀ hpos).mp hinv)
    have hfac : ιLB x.val = ιLB u.val * ιLB πL.val ^ m := by
      have hU : x = u * πL ^ m := by dsimp [u]; group
      have h1 := congrArg (fun z : Lˣ => ιLB z.val) hU
      rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀] at h1
      exact h1
    rw [hinc_v, hfac, map_mul, map_zpow₀, hu_eq, one_mul, show γL = V.valuation (ιLB πL.val) from hinc_v _]
  have hγ_pow : γL ^ (e_v : ℤ) = γ_v := by
    obtain ⟨πF, hπF⟩ := LB4Liuxiv.DiscreteValuationOrder.exists_order_one v.val.valuation
    have h1 := hval_F πF
    rw [hπF, zpow_one] at h1
    rw [← h1]
    have h2 := hval_L (Units.map (algebraMap F L).toMonoidHom πF)
    rw [hord_map πF, hπF, mul_one] at h2
    rw [show ιLB ((Units.map (algebraMap F L).toMonoidHom πF).val) = algebraMap F B πF.val from
      ιLB.commutes πF.val] at h2
    exact h2.symm
  have hclosure_val : ∀ x ∈ closure (inc '' Set.range ιLB), x ≠ 0 →
      ∃ m : ℤ, Valued.v x = γL ^ m := fun x hx hx0 =>
    val_in_zpowers_of_mem_closure hγL_bd.1 (by
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      by_cases hy0 : y = 0
      · left; simp [hy0]
      · right; exact ⟨_, hval_L (Units.mk0 y hy0)⟩) hx hx0
  let vLv : Valuation w0P.localField w0.ValueGroup := Valued.v
  haveI : vLv.IsRankOneDiscrete := w0P.localValuation_discrete hkL
  let gLv : w0.ValueGroup := (Valuation.IsRankOneDiscrete.generator vLv : _)
  have hgL_pos : 0 < gLv := Units.zero_lt _
  have hgL_lt1 : gLv < 1 := Valuation.IsRankOneDiscrete.generator_lt_one vLv
  have hgen_eq : gLv = (Valuation.IsRankOneDiscrete.generator w0.valuation : _) := by
    let g2 : w0.ValueGroup := (Valuation.IsRankOneDiscrete.generator w0.valuation : _)
    obtain ⟨y2, hy2⟩ := w0.valuation_surjective gLv
    have hy2n : y2 ≠ 0 := fun h0 => by rw [h0, map_zero] at hy2; exact hgL_pos.ne' hy2.symm
    let k1 := LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.mk0 y2 hy2n)
    have hk1 : g2 ^ k1 = gLv := by rw [← hy2]; exact LB4Liuxiv.DiscreteValuationOrder.pow_ord _ _
    obtain ⟨y1, hy1⟩ := w0P.localValuation_surjective g2
    have hy1n : y1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hy1; exact (Units.zero_lt _).ne' hy1.symm
    let k2 := LB4Liuxiv.DiscreteValuationOrder.ord vLv (Units.mk0 y1 hy1n)
    have hk2 : gLv ^ k2 = g2 := by rw [← hy1]; exact LB4Liuxiv.DiscreteValuationOrder.pow_ord _ _
    have hlk_eq : gLv ^ (k2 * k1) = gLv := by rw [zpow_mul, hk2, hk1]
    have hlk : k2 * k1 = 1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      · exact ne_of_lt (by calc gLv = gLv ^ (1 : ℤ) := (zpow_one gLv).symm
          _ < gLv ^ (k2 * k1) := zpow_lt_zpow_right_of_lt_one₀ hgL_pos hgL_lt1 h) hlk_eq.symm
      · exact ne_of_lt (by calc gLv ^ (k2 * k1) < gLv ^ (1 : ℤ) := zpow_lt_zpow_right_of_lt_one₀ hgL_pos hgL_lt1 h
          _ = gLv := zpow_one gLv) hlk_eq
    have hk1_pos : 0 < k1 := by
      by_contra hle; push Not at hle
      exact hgL_lt1.not_ge (hk1 ▸ (by
        calc (1 : w0.ValueGroup) = g2 ^ (0 : ℤ) := (zpow_zero g2).symm
          _ ≤ g2 ^ k1 := zpow_le_zpow_right_of_le_one₀ (Units.zero_lt _)
            (Valuation.IsRankOneDiscrete.generator_lt_one w0.valuation).le hle))
    have hk1_1 : k1 = 1 := by
      have := Int.le_of_dvd one_pos ⟨k2, by rw [mul_comm]; exact hlk.symm⟩; omega
    rw [hk1_1, zpow_one] at hk1; exact hk1.symm
  have hcomp_C : IsCompact ((O : Set E) ∩ closure (inc '' Set.range ιLB)) := by
    let incL : L →+* E := inc.comp ιLB.toRingHom
    have hbd_L : ∀ (x : L) (n : ℤ), vLv (w0P.toLocal x) ≤ gLv ^ (-n) → Valued.v (incL x) ≤ γL ^ (-n) :=
      fun x n hx => by
        by_cases hx0 : x = 0
        · simp [hx0]
        · let xU : Lˣ := Units.mk0 x hx0
          rw [show incL x = inc (ιLB xU.val) from rfl, hval_L xU]
          have h1 : w0.valuation x ≤ gLv ^ (-n) := by
            have := hx; rw [show vLv (w0P.toLocal x) = w0.valuation x from w0P.valuation_algebraMap x] at this
            exact this
          rw [show w0.valuation x = (Valuation.IsRankOneDiscrete.generator w0.valuation : _) ^
              LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation xU from
            (LB4Liuxiv.DiscreteValuationOrder.pow_ord w0.valuation xU).symm, ← hgen_eq] at h1
          have hle_n : -n ≤ LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation xU := by
            by_contra hlt; push Not at hlt
            exact h1.not_gt (zpow_lt_zpow_right_of_lt_one₀ hgL_pos hgL_lt1 hlt)
          exact zpow_le_zpow_right_of_le_one₀ hγL_bd.1 hγL_bd.2.le hle_n
    let f_dense : Set.range w0P.toLocal → E := fun z => incL (Classical.choose z.property)
    have hf_eq : ∀ x : L, f_dense ⟨w0P.toLocal x, ⟨x, rfl⟩⟩ = incL x := fun x => by
      dsimp [f_dense]
      congr 1; exact w0P.algebraMap_injective (Classical.choose_spec (⟨x, rfl⟩ : ∃ y, w0P.toLocal y = w0P.toLocal x))
    have hπL_v : vLv (w0P.toLocal πL.val) = gLv := by
      rw [show vLv (w0P.toLocal πL.val) = w0.valuation πL.val from w0P.valuation_algebraMap πL.val,
        show w0.valuation πL.val = (Valuation.IsRankOneDiscrete.generator w0.valuation : _) ^ (1 : ℤ) by
          rw [← hπL]; exact (LB4Liuxiv.DiscreteValuationOrder.pow_ord w0.valuation πL).symm,
        zpow_one, ← hgen_eq]
    have huc : UniformContinuous f_dense := by
      rw [uniformContinuous_iff_eventually]
      intro U hU
      obtain ⟨ε, _, hε⟩ := (Valued.hasBasis_uniformity E V.ValueGroup).mem_iff.mp hU
      have hε_pos : 0 < MonoidWithZeroHom.ValueGroup₀.embedding ε.val :=
        MonoidWithZeroHom.ValueGroup₀.embedding_unit_pos ε
      have harch : ∃ n : ℤ, γL ^ (-n) < MonoidWithZeroHom.ValueGroup₀.embedding ε.val := by
        obtain ⟨b, hb⟩ := ValuationSubring.valuation_surjective V (MonoidWithZeroHom.ValueGroup₀.embedding ε.val)
        have hpos_b : 0 < V.valuation b := by rwa [hb]
        obtain ⟨πF, hπF⟩ := LB4Liuxiv.DiscreteValuationOrder.exists_order_one v.val.valuation
        have hincb_ne : inc b ≠ 0 := fun h0 => hpos_b.ne' (by rw [← hinc_v b, h0, map_zero])
        obtain ⟨k, hk⟩ := archimedean_completion_alg v.val V hcomapF πF hπF (inc b) hincb_ne
        have hγ_eq : Valued.v (inc (algebraMap F B πF.val)) = γ_v := by
          have := hval_F πF; rw [hπF, zpow_one] at this; exact this
        refine ⟨-((k : ℤ) * (e_v : ℤ)), ?_⟩
        rw [neg_neg, zpow_mul', hγ_pow, zpow_natCast, ← hγ_eq, ← hb, ← hinc_v b]; exact hk.1
      obtain ⟨n, hn⟩ := harch
      let δ : vLv.ValueGroup₀ˣ :=
        Units.mk0 (vLv.restrict (w0P.toLocal (πL.val ^ (-n))))
          (ne_of_gt ((vLv.restrict_pos_iff _).mpr (by
            rw [map_zpow₀ w0P.toLocal, map_zpow₀, hπL_v]; exact zpow_pos hgL_pos (-n))))
      refine Filter.mem_of_superset
        (Filter.mem_comap.mpr ⟨{q : w0P.localField × w0P.localField | vLv.restrict (q.2 - q.1) < δ.1},
          (Valued.hasBasis_uniformity w0P.localField w0.ValueGroup).mem_of_mem (i := δ) trivial,
          fun _ hq => hq⟩) ?_
      rintro ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩⟩ hp
      apply hε
      change Valued.v.restrict (f_dense ⟨w0P.toLocal b, ⟨b, rfl⟩⟩ - f_dense ⟨w0P.toLocal a, ⟨a, rfl⟩⟩) < ε.val
      rw [hf_eq b, hf_eq a, ← map_sub, show b - a = -(a - b) by ring, map_neg, Valuation.map_neg]
      have h1 : vLv (w0P.toLocal (a - b)) ≤ gLv ^ (-n) := by
        have h0 := (Valuation.restrict_lt_iff_lt_embedding _).mp hp
        change vLv (w0P.toLocal b - w0P.toLocal a) <
          MonoidWithZeroHom.ValueGroup₀.embedding (vLv.restrict (w0P.toLocal (πL.val ^ (-n)))) at h0
        rw [Valuation.embedding_restrict, map_zpow₀ w0P.toLocal, map_zpow₀, hπL_v, ← map_sub,
          show b - a = -(a - b) by ring, map_neg, Valuation.map_neg] at h0
        exact h0.le
      rw [Valuation.restrict_lt_iff_lt_embedding]
      exact (hbd_L (a - b) n h1).trans_lt hn
    have hdense_rng : DenseRange (Subtype.val : Set.range w0P.toLocal → w0P.localField) := by
      rw [DenseRange, Subtype.range_coe]; exact w0P.algebraMap_denseRange
    have hdi : IsDenseInducing (Subtype.val : Set.range w0P.toLocal → w0P.localField) :=
      IsDenseInducing.mk Topology.IsInducing.subtypeVal hdense_rng
    let ιL : w0P.localField → E := hdi.extend f_dense
    have hιL_cont : Continuous ιL :=
      (Dense.uniformContinuous_extend w0P.algebraMap_denseRange huc).continuous
    have hιL_eq : ∀ x : L, ιL (w0P.toLocal x) = incL x := fun x =>
      (hdi.extend_eq huc.continuous ⟨w0P.toLocal x, ⟨x, rfl⟩⟩).trans (hf_eq x)
    have hcomp_img : IsCompact (ιL '' (w0P.localIntegers : Set w0P.localField)) :=
      (w0P.localIntegers_compact hkL).image hιL_cont
    have hC_closed : IsClosed ((O : Set E) ∩ closure (inc '' Set.range ιLB)) :=
      (Valued.isClosed_integer E).inter isClosed_closure
    have hC_sub : (O : Set E) ∩ closure (inc '' Set.range ιLB) ⊆
        ιL '' (w0P.localIntegers : Set w0P.localField) := fun y ⟨hyO, hycl⟩ => by
      rw [← hcomp_img.isClosed.closure_eq, mem_closure_iff]
      intro U hU hyU
      have hU' := hU.inter (Valued.isOpen_integer E)
      obtain ⟨_, ⟨hU1, hO1⟩, _, ⟨z, rfl⟩, rfl⟩ := mem_closure_iff.mp hycl _ hU' ⟨hyU, hyO⟩
      have hz_w0 : z ∈ w0 := by
        change ιLB z ∈ V; rw [← V.valuation_le_one_iff, ← hinc_v (ιLB z)]; exact hO1
      have hz_int : w0P.toLocal z ∈ w0P.localIntegers :=
        (w0P.mem_localIntegers_iff z).mpr hz_w0
      exact ⟨inc (ιLB z), hU1, ⟨w0P.toLocal z, hz_int, hιL_eq z⟩⟩
    exact hcomp_img.of_isClosed_subset hC_closed hC_sub
  exact ⟨γL, hcomp_C, Set.inter_subset_left, hγL_bd.1, hγL_bd.2, hγ_pow, hval_L, hclosure_val⟩

/-- For each place `v` of `F` and `V` extending `v` to `B = AlgebraicClosure F`, the set
`C := O_E ∩ closure (inc '' L)` is compact, and `Valued.v` on `closure (inc '' L) \ {0}` takes
values in `γL ^ ℤ` where `γL = Valued.v (inc πL)` satisfies `γL ^ e_v = γ_v`. -/
lemma local_compact_and_ord_L {p : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    [v.val.valuation.IsRankOneDiscrete]
    (V : ValuationSubring (AlgebraicClosure F))
    [(V.comap (algebraMap L (AlgebraicClosure F))).valuation.IsRankOneDiscrete]
    (hcomapF : V.comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (e_v : ℕ) (γ_v : V.ValueGroup)
    (hval_F : let inc := fun x : AlgebraicClosure F =>
                (↑(WithVal.toVal V.valuation x) : V.valuation.Completion)
              ∀ y : Fˣ, haveI := v.property
              Valued.v (inc (algebraMap F (AlgebraicClosure F) y.val)) =
                γ_v ^ LB4Liuxiv.DiscreteValuationOrder.ord v.val.valuation y)
    (hord_map : let w0 := V.comap (algebraMap L (AlgebraicClosure F))
                haveI := v.property
                haveI := (dvr_and_prime_of_comap (F := F) (L := L) v.val w0 (by
                  ext c; exact (SetLike.ext_iff.mp hcomapF c))).1
                ∀ y : Fˣ,
                  LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation
                    (Units.map (algebraMap F L).toMonoidHom y) =
                  (e_v : ℤ) * LB4Liuxiv.DiscreteValuationOrder.ord v.val.valuation y) :
    let E := V.valuation.Completion
    let O : Subring E := (Valued.v (R := E)).valuationSubring.toSubring
    let inc : AlgebraicClosure F →+* E :=
      UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
    let w0 : ValuationSubring L := V.comap (algebraMap L (AlgebraicClosure F))
    letI := v.property
    let hw0_dvr := (dvr_and_prime_of_comap (F := F) (L := L) v.val w0 (by
      ext c; exact (SetLike.ext_iff.mp hcomapF c))).1
    letI := hw0_dvr
    let C : Set E := (O : Set E) ∩ closure (inc '' (L : Set (AlgebraicClosure F)))
    ∃ γL : V.ValueGroup,
      IsCompact C ∧ C ⊆ (O : Set E) ∧
      0 < γL ∧ γL < 1 ∧
      γL ^ (e_v : ℤ) = γ_v ∧
      (∀ x : Lˣ, Valued.v (inc x.val.val) = γL ^ LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation x) ∧
      (∀ x ∈ closure (inc '' (L : Set (AlgebraicClosure F))), x ≠ 0 →
        ∃ m : ℤ, Valued.v x = γL ^ m) := by
  have hrng : Set.range L.val = (L : Set (AlgebraicClosure F)) := by
    ext x; exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  haveI : (V.comap L.val.toRingHom).valuation.IsRankOneDiscrete :=
    inferInstanceAs ((V.comap (algebraMap L (AlgebraicClosure F))).valuation.IsRankOneDiscrete)
  obtain ⟨γL, h1, h2, h3, h4, h5, h6, h7⟩ :=
    local_compact_and_ord_L_aux (p := p) (F := F) (L := ↥L) L.val v V hcomapF e_v γ_v hval_F hord_map
  have hLval : L.val.toRingHom = algebraMap (↥L) (AlgebraicClosure F) := rfl
  refine ⟨γL, ?_, ?_, h3, h4, h5, fun x => ?_, ?_⟩
  · simpa only [hrng] using h1
  · simpa only [hrng] using h2
  · have hw : V.comap L.val.toRingHom = V.comap (algebraMap (↥L) (AlgebraicClosure F)) := by ext y; rfl
    have hord_eq : ∀ (w1 w2 : ValuationSubring ↥L) [w1.valuation.IsRankOneDiscrete] [w2.valuation.IsRankOneDiscrete],
        w1 = w2 → LB4Liuxiv.DiscreteValuationOrder.ord w1.valuation x = LB4Liuxiv.DiscreteValuationOrder.ord w2.valuation x := by
      intro w1 w2 i1 i2 he; subst he; cases Subsingleton.elim i1 i2; rfl
    exact (h6 x).trans (congrArg (γL ^ ·) (hord_eq _ _ hw))
  · simpa only [hrng] using h7

end LocalCompactAndOrd

section FiniteCosets

/-- Given a free abelian relation lattice `Λ_Q = {e : Fin n → ℤ | ∑ i, e i • w i ∈ Q}` and a
tuple `u : Fin n → Lˣ` satisfying `∏ i, u i ^ e i = 1` for all `e ∈ Λ_Q`, plus `hmd.2.2.2.1`
(`X` is spanned by `w` over `ℤ`), there exists `t : Fin r → Lˣ` with `TcV.ev t (w i) = u i` for
all `i` and `TcV.ev t d.1 = 1` for all `d ∈ D`. -/
lemma exists_torus_of_relations {n r : ℕ} {L : Type} [Field L]
    (w : Fin n → TcV.X r) (D : Finset (TcV.X r × TcV.X r))
    (hspan : ∀ a : TcV.X r, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * w i j)
    (u : Fin n → Lˣ)
    (hrel : ∀ e : Fin n → ℤ,
      (∑ i : Fin n, e i • w i) ∈ AddSubgroup.closure ((fun d => d.1) '' (D : Set (TcV.X r × TcV.X r))) →
      ∏ i : Fin n, u i ^ e i = 1) :
    ∃ t : Fin r → Lˣ, (∀ i : Fin n, TcV.ev t (w i) = u i) ∧ (∀ d ∈ D, TcV.ev t d.1 = 1) := by
  classical
  let Q : AddSubgroup (TcV.X r) :=
    AddSubgroup.closure ((fun d => d.1) '' (D : Set (TcV.X r × TcV.X r)))
  choose c_w hc_w using fun k : Fin r => hspan (Pi.single k 1)
  let t : Fin r → Lˣ := fun k => ∏ i : Fin n, u i ^ c_w k i
  have hpz : ∀ {α : Type} (s : Finset α) (f : α → Lˣ) (m : ℤ),
      (∏ a ∈ s, f a) ^ m = ∏ a ∈ s, f a ^ m := fun s f m => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]
  have hps : ∀ {α : Type} (s : Finset α) (x : Lˣ) (f : α → ℤ),
      ∏ a ∈ s, x ^ f a = x ^ ∑ a ∈ s, f a := fun s x f => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
  have hev_t : ∀ a : TcV.X r, TcV.ev t a = ∏ i : Fin n, u i ^ (∑ k : Fin r, c_w k i * a k) := fun a => by
    unfold TcV.ev
    simp_rw [t, hpz, ← zpow_mul]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ => hps _ _ _
  have hsum_eq : ∀ a : TcV.X r, ∑ i : Fin n, (∑ k : Fin r, c_w k i * a k) • w i = a := fun a => by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ k : Fin r, ∑ i : Fin n, c_w k i * a k * w i j
        = ∑ k : Fin r, (∑ i : Fin n, c_w k i * w i j) * a k :=
          Finset.sum_congr rfl fun k _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ k : Fin r, (Pi.single k (1 : ℤ) : Fin r → ℤ) j * a k :=
          Finset.sum_congr rfl fun k _ => by rw [← hc_w k j]
      _ = a j := by
          rw [Finset.sum_eq_single j (fun k _ hkj => by simp [Pi.single_eq_of_ne hkj.symm]) (by simp)]
          simp
  refine ⟨t, fun i0 => ?_, fun d hd => ?_⟩
  · rw [hev_t]
    let e : Fin n → ℤ := fun i => (∑ k : Fin r, c_w k i * w i0 k) - if i = i0 then 1 else 0
    have he_mem : ∑ i : Fin n, e i • w i ∈ Q := by
      have h0 : ∑ i : Fin n, e i • w i = 0 := by
        simp_rw [e, sub_smul, Finset.sum_sub_distrib, hsum_eq (w i0)]
        have : ∑ i : Fin n, (if i = i0 then (1 : ℤ) else 0) • w i = w i0 := by
          rw [Finset.sum_eq_single i0 (fun i _ hi => by simp [hi]) (by simp)]; simp
        rw [this, sub_self]
      rw [h0]; exact Q.zero_mem
    have h1 := hrel e he_mem
    have hsp : ∏ i : Fin n, u i ^ e i =
        (∏ i : Fin n, u i ^ (∑ k : Fin r, c_w k i * w i0 k)) * (u i0)⁻¹ := by
      have hterm : ∀ i : Fin n, u i ^ e i =
          u i ^ (∑ k : Fin r, c_w k i * w i0 k) * (u i ^ (if i = i0 then (1 : ℤ) else 0))⁻¹ := fun i => by
        dsimp [e]; rw [zpow_sub]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      congr 1; congr 1
      rw [Finset.prod_eq_single i0 (fun i _ hi => by simp [hi]) (by simp)]; simp
    exact mul_inv_eq_one.mp (hsp.symm.trans h1)
  · rw [hev_t]
    exact hrel (fun i => ∑ k : Fin r, c_w k i * d.1 k) (by
      rw [hsum_eq d.1]; exact AddSubgroup.subset_closure ⟨d, hd, rfl⟩)

/-- Abstract `(r, c, z)` pigeonhole lemma on a subgroup `kerDeg` of `Z(A)` equipped with
Galois-equivariant divisors `D_i(a) : Place(L) →₀ ℤ` of weighted degree `0` satisfying all
`Λ_Q`-relations: yields finitely many coset representatives `S_rep ⊆ kerDeg` such that every
`a ∈ kerDeg` decomposes as `b * k * r` with `r ∈ S_rep`, `b` arising from a `Gal(L/F)`-equivariant
tuple `u_i = ev t (w i)` (`t : Fin r → Lˣ`, `ev t d.1 = 1`), and `D_i(k) = 0` for all `i`. -/
lemma finite_cosets_from_divisors {n r : ℕ}
    {kL L : Type} [Field kL] [Field L] [Algebra kL L] [Algebra (RatFunc kL) L]
    (hkL : IsGlobalFunctionField kL L)
    {F : Type*} [Field F] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (σL : (L ≃ₐ[F] L) →* Equiv.Perm (Fin n))
    (w : Fin n → TcV.X r) (D : Finset (TcV.X r × TcV.X r))
    (hspan : ∀ a : TcV.X r, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * w i j)
    {Hgrp : Type*} [CommGroup Hgrp]
    (divOf : Hgrp → Fin n → (GlobalFunctionFieldPlace kL L →₀ ℤ))
    (hdiv_one : ∀ i, divOf 1 i = 0)
    (hdiv_mul : ∀ a b i, divOf (a * b) i = divOf a i + divOf b i)
    (hdiv_inv : ∀ a i, divOf a⁻¹ i = -divOf a i)
    (hdiv_deg0 : ∀ a i, LB4Liuxiv.FunctionFieldIdeleDegree.weighted (divOf a i) = 0)
    (hdiv_rel : ∀ (a : Hgrp) (e : Fin n → ℤ),
      (∑ i : Fin n, e i • w i) ∈ AddSubgroup.closure ((fun d => d.1) '' (D : Set (TcV.X r × TcV.X r))) →
      ∑ i : Fin n, e i • divOf a i = 0)
    (hdiv_gal : ∀ (a : Hgrp) (g : L ≃ₐ[F] L) (i : Fin n) (wP : GlobalFunctionFieldPlace kL L),
      letI : IsDiscreteValuationRing wP.valSubring := isDiscreteValuationRing wP hkL
      let wg := wP.valSubring.comap g.toRingHom
      letI : IsDiscreteValuationRing wg := by
        let e : wg ≃+* wP.valSubring :=
          { toFun := fun x => ⟨g x.val, x.property⟩
            invFun := fun y => ⟨g⁻¹ y.val, by change g (g.symm y.val) ∈ wP.valSubring; rw [g.apply_symm_apply]; exact y.property⟩
            left_inv := fun x => Subtype.ext (g.symm_apply_apply x.val)
            right_inv := fun y => Subtype.ext (g.apply_symm_apply y.val)
            map_mul' := fun x y => Subtype.ext (map_mul g x.val y.val)
            map_add' := fun x y => Subtype.ext (map_add g x.val y.val) }
        exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
      divOf a (σL g i) wP = divOf a i (placeEquiv hkL ⟨wg, inferInstance⟩)) :
    ∃ S_rep : Finset Hgrp,
      ∀ a : Hgrp, ∃ r0 ∈ S_rep, ∃ t : Fin r → Lˣ,
        (∀ (g : L ≃ₐ[F] L) (i : Fin n), g (TcV.ev t (w i)).val = (TcV.ev t (w (σL g i))).val) ∧
        (∀ d ∈ D, TcV.ev t d.1 = 1) ∧
        (∀ i : Fin n, divOf (a * r0⁻¹) i = divisor hkL (diagonalUnitsEmbedding hkL (TcV.ev t (w i)))) := by
  classical
  haveI : Finite kL := hkL.1
  haveI : Finite (L ≃ₐ[F] L) := inferInstance
  let Q : AddSubgroup (TcV.X r) :=
    AddSubgroup.closure ((fun d => d.1) '' (D : Set (TcV.X r × TcV.X r)))
  let ΛQ : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {e | ∑ i : Fin n, e i • w i ∈ Q}
      zero_mem' := by change ∑ i : Fin n, (0 : ℤ) • w i ∈ Q; simp [Q.zero_mem], add_mem' := fun {a b} ha hb => by
        change ∑ i : Fin n, (a i + b i) • w i ∈ Q
        simp_rw [add_smul, Finset.sum_add_distrib]; exact Q.add_mem ha hb
      smul_mem' := fun c e he => by
        change ∑ i : Fin n, (c * e i) • w i ∈ Q
        simp_rw [mul_smul, ← Finset.smul_sum]; exact Q.zsmul_mem he c }
  haveI : Module.Free ℤ ΛQ := inferInstance
  haveI : Module.Finite ℤ ΛQ := inferInstance
  let qQ : ℕ := Module.finrank ℤ ΛQ
  let bΛ : Module.Basis (Fin qQ) ℤ ΛQ := Module.finBasis ℤ ΛQ
  -- Finite Picard representatives R_L.
  obtain ⟨R_L, hRL_deg, hRL_rep⟩ := picZero_finite hkL
  -- Helper: divisor of g x at wP equals divisor of x at wP.comap g!
  have hdiv_gal_x : ∀ (g : L ≃ₐ[F] L) (x : Lˣ) (wP : GlobalFunctionFieldPlace kL L),
      letI : IsDiscreteValuationRing wP.valSubring := isDiscreteValuationRing wP hkL
      let wg := wP.valSubring.comap g.toRingHom
      letI : IsDiscreteValuationRing wg := by
        let e : wg ≃+* wP.valSubring :=
          { toFun := fun z => ⟨g z.val, z.property⟩
            invFun := fun y => ⟨g⁻¹ y.val, by change g (g.symm y.val) ∈ wP.valSubring; rw [g.apply_symm_apply]; exact y.property⟩
            left_inv := fun z => Subtype.ext (g.symm_apply_apply z.val)
            right_inv := fun y => Subtype.ext (g.apply_symm_apply y.val)
            map_mul' := fun a b => Subtype.ext (map_mul g a.val b.val)
            map_add' := fun a b => Subtype.ext (map_add g a.val b.val) }
        exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
      divisor hkL (diagonalUnitsEmbedding hkL (Units.map g.toRingHom.toMonoidHom x)) wP =
      divisor hkL (diagonalUnitsEmbedding hkL x) (placeEquiv hkL ⟨wg, inferInstance⟩) := by
    intro g x wP
    haveI : IsDiscreteValuationRing wP.valSubring := isDiscreteValuationRing wP hkL
    let wg := wP.valSubring.comap g.toRingHom
    haveI : IsDiscreteValuationRing wg := by
      let e : wg ≃+* wP.valSubring :=
        { toFun := fun z => ⟨g z.val, z.property⟩
          invFun := fun y => ⟨g⁻¹ y.val, by change g (g.symm y.val) ∈ wP.valSubring; rw [g.apply_symm_apply]; exact y.property⟩
          left_inv := fun z => Subtype.ext (g.symm_apply_apply z.val)
          right_inv := fun y => Subtype.ext (g.apply_symm_apply y.val)
          map_mul' := fun a b => Subtype.ext (map_mul g a.val b.val)
          map_add' := fun a b => Subtype.ext (map_add g a.val b.val) }
      exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
    let wgP := placeEquiv hkL ⟨wg, inferInstance⟩
    -- Compare via ord on wP.valSubring and wg: both are positive iff val < 1!
    have hiff : ∀ y : Lˣ,
        0 ≤ ordAt hkL wP (ideleGroupEquiv kL L (diagonalUnitsEmbedding hkL (Units.map g.toRingHom.toMonoidHom y)) wP) ↔
        0 ≤ ordAt hkL wgP (ideleGroupEquiv kL L (diagonalUnitsEmbedding hkL y) wgP) := fun y => by
      haveI : (valuationAt wP).IsRankOneDiscrete := wP.localValuation_discrete hkL
      haveI : (valuationAt wgP).IsRankOneDiscrete := wgP.localValuation_discrete hkL
      rw [show ordAt hkL wP _ = LB4Liuxiv.DiscreteValuationOrder.ord (valuationAt wP) _ from rfl,
        show ordAt hkL wgP _ = LB4Liuxiv.DiscreteValuationOrder.ord (valuationAt wgP) _ from rfl,
        LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff, LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff]
      change valuationAt wP _ ≤ 1 ↔ valuationAt wgP _ ≤ 1
      simp only [ideleGroupEquiv_apply, diagonalUnitsEmbedding_apply, valuationAt,
        wP.valuation_algebraMap, wgP.valuation_algebraMap,
        wP.valSubring.valuation_le_one_iff, wgP.valSubring.valuation_le_one_iff]
      rfl
    have hord_eq : ∀ (y : Lˣ),
        ordAt hkL wP (ideleGroupEquiv kL L (diagonalUnitsEmbedding hkL (Units.map g.toRingHom.toMonoidHom y)) wP) =
        ordAt hkL wgP (ideleGroupEquiv kL L (diagonalUnitsEmbedding hkL y) wgP) := fun y => by
      haveI : (valuationAt wP).IsRankOneDiscrete := wP.localValuation_discrete hkL
      haveI : (valuationAt wgP).IsRankOneDiscrete := wgP.localValuation_discrete hkL
      obtain ⟨π, hπ⟩ := LB4Liuxiv.DiscreteValuationOrder.exists_order_one wg.valuation
      let gπ := Units.map g.toRingHom.toMonoidHom π
      have hord_any : ∀ (qP : GlobalFunctionFieldPlace kL L) (z : Lˣ),
          haveI : IsDiscreteValuationRing qP.valSubring := ((placeEquiv hkL).symm qP).property
          ordAt hkL qP (ideleGroupEquiv kL L (diagonalUnitsEmbedding hkL z) qP) =
          LB4Liuxiv.DiscreteValuationOrder.ord qP.valSubring.valuation z := fun qP z => by
        haveI : IsDiscreteValuationRing qP.valSubring := ((placeEquiv hkL).symm qP).property
        haveI : (valuationAt qP).IsRankOneDiscrete := qP.localValuation_discrete hkL
        let g1 : qP.valSubring.ValueGroup := (Valuation.IsRankOneDiscrete.generator (valuationAt qP) : _)
        let g2 : qP.valSubring.ValueGroup := (Valuation.IsRankOneDiscrete.generator qP.valSubring.valuation : _)
        obtain ⟨y2, hy2⟩ := qP.valSubring.valuation_surjective g1
        have hy2n : y2 ≠ 0 := fun h0 => by rw [h0, map_zero] at hy2; exact (Units.zero_lt _).ne' hy2.symm
        let k1 := LB4Liuxiv.DiscreteValuationOrder.ord qP.valSubring.valuation (Units.mk0 y2 hy2n)
        have hk1 : g2 ^ k1 = g1 := by rw [← hy2]; exact LB4Liuxiv.DiscreteValuationOrder.pow_ord _ _
        obtain ⟨y1, hy1⟩ := qP.localValuation_surjective g2
        have hy1n : y1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hy1; exact (Units.zero_lt _).ne' hy1.symm
        let k2 := LB4Liuxiv.DiscreteValuationOrder.ord (valuationAt qP) (Units.mk0 y1 hy1n)
        have hk2 : g1 ^ k2 = g2 := by rw [← hy1]; exact LB4Liuxiv.DiscreteValuationOrder.pow_ord _ _
        have hlt_g1 : g1 < 1 := Valuation.IsRankOneDiscrete.generator_lt_one (valuationAt qP)
        have hlk : k2 * k1 = 1 := by
          have heq : g1 ^ (k2 * k1) = g1 := by rw [zpow_mul, hk2, hk1]
          by_contra hne; rcases lt_or_gt_of_ne hne with h | h
          · exact ne_of_lt (by calc g1 = g1 ^ (1 : ℤ) := (zpow_one g1).symm
              _ < g1 ^ (k2 * k1) := zpow_lt_zpow_right_of_lt_one₀ (Units.zero_lt _) hlt_g1 h) heq.symm
          · exact ne_of_lt (by calc g1 ^ (k2 * k1) < g1 ^ (1 : ℤ) := zpow_lt_zpow_right_of_lt_one₀ (Units.zero_lt _) hlt_g1 h
              _ = g1 := zpow_one g1) heq
        have hk1_pos : 0 < k1 := by
          by_contra hle; push Not at hle
          exact hlt_g1.not_ge (hk1 ▸ by
            calc (1 : qP.valSubring.ValueGroup) = g2 ^ (0 : ℤ) := (zpow_zero g2).symm
              _ ≤ g2 ^ k1 := zpow_le_zpow_right_of_le_one₀ (Units.zero_lt _)
                (Valuation.IsRankOneDiscrete.generator_lt_one qP.valSubring.valuation).le hle)
        have hk1_1 : k1 = 1 := by have := Int.le_of_dvd one_pos ⟨k2, by rw [mul_comm]; exact hlk.symm⟩; omega
        have hg_eq : g1 = g2 := by rw [hk1_1, zpow_one] at hk1; exact hk1.symm
        apply (LB4Liuxiv.DiscreteValuationOrder.pow_strictAnti (valuationAt qP)).injective
        change g1 ^ LB4Liuxiv.DiscreteValuationOrder.ord (valuationAt qP) _ =
          g1 ^ LB4Liuxiv.DiscreteValuationOrder.ord qP.valSubring.valuation z
        rw [show g1 ^ LB4Liuxiv.DiscreteValuationOrder.ord (valuationAt qP) _ = _ from
          LB4Liuxiv.DiscreteValuationOrder.pow_ord (valuationAt qP) _,
          hg_eq, LB4Liuxiv.DiscreteValuationOrder.pow_ord qP.valSubring.valuation z]
        simp only [ideleGroupEquiv_apply, diagonalUnitsEmbedding_apply, valuationAt]
        exact qP.valuation_algebraMap z.val
      have hord_wP_eq := hord_any wP
      have hord_wgP_eq : ∀ z : Lˣ,
          ordAt hkL wgP (ideleGroupEquiv kL L (diagonalUnitsEmbedding hkL z) wgP) =
          LB4Liuxiv.DiscreteValuationOrder.ord wg.valuation z := fun z => hord_any wgP z
      rw [hord_wP_eq, hord_wgP_eq]
      -- Order-preserving equivalence of value groups ⇒ same ord!
      have hpos_iff : ∀ z : Lˣ,
          0 ≤ LB4Liuxiv.DiscreteValuationOrder.ord wP.valSubring.valuation (Units.map g.toRingHom.toMonoidHom z) ↔
          0 ≤ LB4Liuxiv.DiscreteValuationOrder.ord wg.valuation z := fun z => by
        rw [LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff, LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff,
          wP.valSubring.valuation_le_one_iff, wg.valuation_le_one_iff]; rfl
      have hlt_iff : ∀ z : Lˣ,
          0 < LB4Liuxiv.DiscreteValuationOrder.ord wP.valSubring.valuation (Units.map g.toRingHom.toMonoidHom z) ↔
          0 < LB4Liuxiv.DiscreteValuationOrder.ord wg.valuation z := fun z => by
        have h1 := hpos_iff z⁻¹; rw [map_inv, LB4Liuxiv.DiscreteValuationOrder.ord_inv,
          LB4Liuxiv.DiscreteValuationOrder.ord_inv] at h1
        have h2 := hpos_iff z; omega
      have hπ_wP : LB4Liuxiv.DiscreteValuationOrder.ord wP.valSubring.valuation gπ = 1 := by
        have hpos : 0 < LB4Liuxiv.DiscreteValuationOrder.ord wP.valSubring.valuation gπ :=
          (hlt_iff π).mpr (by rw [hπ]; omega)
        obtain ⟨ϖ, hϖ⟩ := LB4Liuxiv.DiscreteValuationOrder.exists_order_one wP.valSubring.valuation
        let ginv_ϖ := Units.map g⁻¹.toRingHom.toMonoidHom ϖ
        have hϖ_pos : 0 < LB4Liuxiv.DiscreteValuationOrder.ord wg.valuation ginv_ϖ :=
          (hlt_iff ginv_ϖ).mp (by
            have : Units.map g.toRingHom.toMonoidHom ginv_ϖ = ϖ := Units.ext (g.apply_symm_apply ϖ.val)
            rw [this, hϖ]; omega)
        have hdiv : 0 ≤ LB4Liuxiv.DiscreteValuationOrder.ord wg.valuation (ginv_ϖ * π⁻¹) := by
          rw [LB4Liuxiv.DiscreteValuationOrder.ord_mul, LB4Liuxiv.DiscreteValuationOrder.ord_inv, hπ]; omega
        have hdiv' := (hpos_iff (ginv_ϖ * π⁻¹)).mpr hdiv
        have hgp_eq : Units.map g.toRingHom.toMonoidHom (ginv_ϖ * π⁻¹) = ϖ * gπ⁻¹ := by
          rw [map_mul, map_inv]; congr 1; exact Units.ext (g.apply_symm_apply ϖ.val)
        rw [hgp_eq, LB4Liuxiv.DiscreteValuationOrder.ord_mul, LB4Liuxiv.DiscreteValuationOrder.ord_inv, hϖ] at hdiv'
        omega
      let m := LB4Liuxiv.DiscreteValuationOrder.ord wg.valuation y
      let u := y * π⁻¹ ^ m
      have hu0 : LB4Liuxiv.DiscreteValuationOrder.ord wg.valuation u = 0 := by
        rw [LB4Liuxiv.DiscreteValuationOrder.ord_mul, LB4Liuxiv.DiscreteValuationOrder.ord_zpow,
          LB4Liuxiv.DiscreteValuationOrder.ord_inv, hπ]; omega
      have hu0' : LB4Liuxiv.DiscreteValuationOrder.ord wP.valSubring.valuation (Units.map g.toRingHom.toMonoidHom u) = 0 := by
        have h1 := (hpos_iff u).mpr (by omega)
        have h2 := (hpos_iff u⁻¹).mpr (by rw [LB4Liuxiv.DiscreteValuationOrder.ord_inv]; omega)
        rw [map_inv, LB4Liuxiv.DiscreteValuationOrder.ord_inv] at h2; omega
      have hy_eq : y = u * π ^ m := by dsimp [u]; group
      rw [hy_eq, map_mul, map_zpow, LB4Liuxiv.DiscreteValuationOrder.ord_mul,
        LB4Liuxiv.DiscreteValuationOrder.ord_zpow, hu0', hπ_wP, zero_add, mul_one]
      rw [LB4Liuxiv.DiscreteValuationOrder.ord_mul, LB4Liuxiv.DiscreteValuationOrder.ord_zpow, hu0, hπ, zero_add, mul_one]
    exact hord_eq x
  -- Step 1: For each a ∈ Hgrp, choose r(a) : Fin n → R_L and x(a) : Fin n → Lˣ.
  have hrep : ∀ a : Hgrp, ∀ i : Fin n,
      ∃ r0 ∈ R_L, ∃ x : Lˣ, divOf a i - r0 = divisor hkL (diagonalUnitsEmbedding hkL x) :=
    fun a i => hRL_rep (divOf a i) (hdiv_deg0 a i)
  choose rOf hrOf_mem xOf hxOf using hrep
  -- Step 2: For each occurring tuple r ∈ range rOf, choose basepoint a_r.
  let aBase : (Fin n → R_L) → Hgrp := fun rT =>
    if h : ∃ a : Hgrp, (fun i => (⟨rOf a i, hrOf_mem a i⟩ : R_L)) = rT then h.choose else 1
  have haBase_spec : ∀ a : Hgrp,
      ∀ i : Fin n, rOf (aBase (fun j => ⟨rOf a j, hrOf_mem a j⟩)) i = rOf a i := fun a i => by
    have hex : ∃ b : Hgrp, (fun j => (⟨rOf b j, hrOf_mem b j⟩ : R_L)) = fun j => ⟨rOf a j, hrOf_mem a j⟩ := ⟨a, rfl⟩
    dsimp only [aBase]; rw [dif_pos hex]
    exact congrArg Subtype.val (congrFun hex.choose_spec i)
  let uOf : Hgrp → Fin n → Lˣ := fun a i => xOf a i * (xOf (aBase (fun j => ⟨rOf a j, hrOf_mem a j⟩)) i)⁻¹
  have huOf_div : ∀ a i,
      divisor hkL (diagonalUnitsEmbedding hkL (uOf a i)) =
      divOf (a * (aBase (fun j => ⟨rOf a j, hrOf_mem a j⟩))⁻¹) i := fun a i => by
    dsimp [uOf]
    rw [map_mul, map_inv, divisor_mul, divisor_inv, ← hxOf a i, ← hxOf _ i, haBase_spec a i,
      hdiv_mul, hdiv_inv]
    abel
  -- Step 3: Build the finite invariants (r(a), c(a), z(a))!
  have hc_ex : ∀ (a : Hgrp) (g : L ≃ₐ[F] L) (i : Fin n),
      ∃ c : kLˣ, algebraMap kL L c.val =
        (Units.map g.toRingHom.toMonoidHom (uOf a i) * (uOf a (σL g i))⁻¹).val := fun a g i => by
    apply mem_const_of_divisor_zero hkL
    ext wP
    rw [map_mul, map_inv, divisor_mul, divisor_inv]
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.zero_apply]
    rw [hdiv_gal_x g (uOf a i) wP, huOf_div a i, huOf_div a (σL g i), hdiv_gal _ g i wP]
    omega
  choose cOf hcOf using hc_ex
  have hz_ex : ∀ (a : Hgrp) (k : Fin qQ),
      ∃ c : kLˣ, algebraMap kL L c.val = (∏ i : Fin n, uOf a i ^ (bΛ k).val i).val := fun a k => by
    apply mem_const_of_divisor_zero hkL
    have hdp : ∀ (s : Finset (Fin n)) (fn : Fin n → Lˣ),
        divisor hkL (diagonalUnitsEmbedding hkL (∏ i ∈ s, fn i)) =
        ∑ i ∈ s, divisor hkL (diagonalUnitsEmbedding hkL (fn i)) := fun s fn => by
      induction s using Finset.induction_on with
      | empty => simp [divisor_one]
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx, map_mul, divisor_mul, ih]
    rw [hdp]
    have hdzp : ∀ (z : Lˣ) (k : ℤ),
        divisor hkL (diagonalUnitsEmbedding hkL (z ^ k)) =
        k • divisor hkL (diagonalUnitsEmbedding hkL z) := fun z k => by
      change Multiplicative.toAdd (divisorHom hkL (diagonalUnitsEmbedding hkL (z ^ k))) = _
      rw [map_zpow, map_zpow]
      rfl
    simp_rw [hdzp, huOf_div a]
    exact hdiv_rel _ (bΛ k).val (bΛ k).property
  choose zOf hzOf using hz_ex
  let InvType := (Fin n → R_L) × ((L ≃ₐ[F] L) → Fin n → kLˣ) × (Fin qQ → kLˣ)
  haveI : Finite InvType := inferInstance
  let invOf : Hgrp → InvType := fun a =>
    (fun i => ⟨rOf a i, hrOf_mem a i⟩, cOf a, zOf a)
  -- Choose one representative per occurring invariant in InvType (finite!).
  let F_img : Set InvType := Set.range invOf
  have hF_fin : F_img.Finite := Set.toFinite F_img
  let repOf : F_img → Hgrp := fun t => Classical.choose t.property
  have hrep_inv : ∀ t : F_img, invOf (repOf t) = t.val := fun t => Classical.choose_spec t.property
  letI : Fintype F_img := hF_fin.fintype
  let S_rep : Finset Hgrp := Finset.univ.image repOf
  refine ⟨S_rep, fun a => ?_⟩
  let r0 : Hgrp := repOf ⟨invOf a, ⟨a, rfl⟩⟩
  have hr0_mem : r0 ∈ S_rep := Finset.mem_image.mpr ⟨⟨invOf a, ⟨a, rfl⟩⟩, Finset.mem_univ _, rfl⟩
  have hinv_eq : invOf r0 = invOf a := hrep_inv ⟨invOf a, ⟨a, rfl⟩⟩
  have hr_eq : (fun j => (⟨rOf r0 j, hrOf_mem r0 j⟩ : R_L)) = fun j => ⟨rOf a j, hrOf_mem a j⟩ :=
    congrArg Prod.fst hinv_eq
  have hc_eq : cOf r0 = cOf a := congrArg (fun x => x.2.1) hinv_eq
  have hz_eq : zOf r0 = zOf a := congrArg (fun x => x.2.2) hinv_eq
  let u : Fin n → Lˣ := fun i => uOf a i * (uOf r0 i)⁻¹
  have hu_gal : ∀ (g : L ≃ₐ[F] L) (i : Fin n), g (u i).val = (u (σL g i)).val := fun g i => by
    have h1 : Units.map g.toRingHom.toMonoidHom (uOf a i) * (uOf a (σL g i))⁻¹ =
        Units.map g.toRingHom.toMonoidHom (uOf r0 i) * (uOf r0 (σL g i))⁻¹ := Units.ext (by
      rw [← hcOf a g i, ← hcOf r0 g i, hc_eq])
    have h2 : Units.map g.toRingHom.toMonoidHom (u i) = u (σL g i) := by
      have hgen : ∀ (f : Lˣ →* Lˣ),
          f (uOf a i) * (uOf a (σL g i))⁻¹ = f (uOf r0 i) * (uOf r0 (σL g i))⁻¹ →
          f (uOf a i) * (f (uOf r0 i))⁻¹ = uOf a (σL g i) * (uOf r0 (σL g i))⁻¹ := by
        intro f hf
        have hs : f (uOf a i) = f (uOf r0 i) * (uOf r0 (σL g i))⁻¹ * uOf a (σL g i) := by
          simpa [mul_assoc] using congrArg (· * uOf a (σL g i)) hf
        rw [hs]
        calc f (uOf r0 i) * (uOf r0 (σL g i))⁻¹ * uOf a (σL g i) * (f (uOf r0 i))⁻¹
            = (f (uOf r0 i) * (f (uOf r0 i))⁻¹) * (uOf a (σL g i) * (uOf r0 (σL g i))⁻¹) := by
              rw [mul_assoc (f (uOf r0 i)), mul_assoc (f (uOf r0 i)),
                mul_comm ((uOf r0 (σL g i))⁻¹ * uOf a (σL g i)) _, ← mul_assoc]
              exact congrArg (f (uOf r0 i) * (f (uOf r0 i))⁻¹ * ·) (mul_comm _ _)
          _ = uOf a (σL g i) * (uOf r0 (σL g i))⁻¹ := by rw [mul_inv_cancel, one_mul]
      dsimp [u]; rw [map_mul, map_inv]
      exact hgen _ h1
    exact congrArg Units.val h2
  have hu_rel : ∀ e : Fin n → ℤ, ∑ i : Fin n, e i • w i ∈ Q → ∏ i : Fin n, u i ^ e i = 1 := fun e he => by
    have hbas : ∀ k : Fin qQ, ∏ i : Fin n, u i ^ (bΛ k).val i = 1 := fun k => by
      have h1 : ∏ i : Fin n, uOf a i ^ (bΛ k).val i = ∏ i : Fin n, uOf r0 i ^ (bΛ k).val i :=
        Units.ext (by rw [← hzOf a k, ← hzOf r0 k, hz_eq])
      simp_rw [u, mul_zpow, inv_zpow, Finset.prod_mul_distrib, Finset.prod_inv_distrib, h1, mul_inv_cancel]
    have he_rep : e = ∑ k : Fin qQ, bΛ.repr ⟨e, he⟩ k • (bΛ k).val := by
      have h := congrArg Subtype.val (bΛ.sum_repr ⟨e, he⟩)
      rw [Submodule.coe_sum] at h; exact h.symm
    have hprod_eq : ∀ (s : Finset (Fin qQ)),
        ∏ i : Fin n, u i ^ (∑ k ∈ s, bΛ.repr ⟨e, he⟩ k * (bΛ k).val i) = 1 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        simp_rw [Finset.sum_insert hk, zpow_add, Finset.prod_mul_distrib, ih, mul_one]
        have hpz : ∏ i : Fin n, u i ^ (bΛ.repr ⟨e, he⟩ k * (bΛ k).val i) =
            (∏ i : Fin n, u i ^ (bΛ k).val i) ^ (bΛ.repr ⟨e, he⟩ k) := by
          have : ∀ (t : Finset (Fin n)) (f : Fin n → Lˣ) (m : ℤ),
              ∏ i ∈ t, f i ^ m = (∏ i ∈ t, f i) ^ m := fun t f m => by
            induction t using Finset.induction_on with
            | empty => simp
            | @insert x t hx iht => rw [Finset.prod_insert hx, Finset.prod_insert hx, mul_zpow, iht]
          rw [← this]; exact Finset.prod_congr rfl fun i _ => by rw [mul_comm, zpow_mul]
        rw [hpz, hbas k, one_zpow]
    have hfun : ∀ i : Fin n, e i = ∑ k : Fin qQ, bΛ.repr ⟨e, he⟩ k * (bΛ k).val i := fun i => by
      have := congrFun he_rep i; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    simpa [hfun] using hprod_eq Finset.univ
  obtain ⟨t, ht_w, ht_D⟩ := exists_torus_of_relations w D hspan u hu_rel
  refine ⟨r0, hr0_mem, t, fun g i => by rw [ht_w i, ht_w (σL g i)]; exact hu_gal g i, ht_D, fun i => ?_⟩
  rw [ht_w i]; dsimp [u]
  rw [map_mul, map_inv, divisor_mul, divisor_inv, huOf_div a i, huOf_div r0 i, hr_eq,
    hdiv_mul, hdiv_inv, hdiv_mul, hdiv_inv, hdiv_mul, hdiv_inv]
  abel

end FiniteCosets

end ICCDL
