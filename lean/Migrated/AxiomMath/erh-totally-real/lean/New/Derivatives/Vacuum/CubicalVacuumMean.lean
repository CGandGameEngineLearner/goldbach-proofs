import New.Derivatives.Vacuum.CubicalFibreEvaluation

/-! # A stage-uniform cubical vacuum mean from the bottom averaged Colmez formula -/

noncomputable section

open New NumberField
open scoped Classical

namespace ERH.VacuumDescent

namespace CubicalFibreModel

open AlgebraicGeometry CategoryTheory New.Space

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
variable {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
variable {F : (InfinitePlace E × Unit → ℂ) → ℂ} {S : M.chart → PointFn M.X}

/-- The reduction of the given section is nonzero at a geometric point over the
specified finite place of the coefficient field. A witness may depend on the place. -/
def NonzeroOnSpecialFibre (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (σ : K →+* ℂ) (S : M.chart → PointFn M.X) (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  ∃ (x : Spec (CommRingCat.of (IsLocalRing.ResidueField (embValRing (p := p)))) ⟶ M.X)
    (i : M.chart), x ≫ M.group.hom = specMap (IsLocalRing.residue _) ≫ integralBase σ p ∧
      LandsIn x (M.line.opens i) ∧ S i _ x ≠ 0

/-- A unit torsion reading yields a nonzero value of the reduced section in its
own cubical chart. This supplies the primitivity condition in the rank-one key formula. -/
theorem TorsionCharts.nonzeroOnSpecialFibre (D : M.TorsionCharts σ F S)
    (hS : M.line.IsSection S) {p d : ℕ} [Fact p.Prime] [PadicPlace p]
    (A : D.ResidueAction p d) (hd : d ≠ 0) : M.NonzeroOnSpecialFibre σ S p := by
  obtain ⟨γ, hγ, hu⟩ := A.exists_unit_ratShift hd hS
  let t := D.divisionPoint p γ hγ
  have hnorm := D.norm_ratShift_eq hS hd t.period t.generic t.killed t.lands
  have hz : ‖ιₚ ((S t.chart _ t.lift : embValRing) : ℂ)‖ = 1 := hnorm.symm.trans hu
  let z := S t.chart _ t.lift
  have hz0 : (z : ℂ) ≠ 0 := by
    intro h0
    change ‖ιₚ (z : ℂ)‖ = 1 at hz
    simp [h0] at hz
  have hzunit : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(z : ℂ)⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ hz0)⟩
    change ‖ιₚ ((z : ℂ)⁻¹)‖ ≤ 1
    rw [map_inv₀, norm_inv, show ‖ιₚ (z : ℂ)‖ = 1 from hz, inv_one]
  let r := IsLocalRing.residue (embValRing (p := p))
  refine ⟨specMap r ≫ t.lift, t.chart, ?_, t.lands.comp _, ?_⟩
  · have hbase := congrArg (fun f ↦ f ≫ M.group.hom) t.killed
    simpa only [Category.assoc, multiple, origin, (d • 𝟙 M.group).w,
      (0 : Over.mk (𝟙 _) ⟶ M.group).w, Over.mk_hom, Category.comp_id] using
      congrArg (fun f ↦ specMap r ≫ f) hbase
  · rw [hS.1 t.chart (CommRingCat.ofHom r) t.lift t.lands]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hzunit

end CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The stable height of each bottom type, in the finite-`L` convention used in
`YuanZhangAveraged.avg_eq`. This identity needs only the unmarked averaged formula. -/
theorem bottomTotalHeight_eq_of_yuanZhang {P : Parameters k} {h : P.BottomCMType → ℝ}
    (Y : ERH.YuanZhangAveraged P h) (Φ : P.BottomCMType) :
    h Φ = -(1 / 2 : ℝ) * (logDeriv (entireRayHeckeL k P.quadChar) 0).re -
      (1 / 4 : ℝ) * Real.log (((NumberField.discr P.F).natAbs : ℝ) /
        ((NumberField.discr k).natAbs : ℝ)) := by
  have hc (Ψ : P.BottomCMType) : h Ψ = h Φ := by
    obtain ⟨γ, hγ⟩ := P.exists_gal_map_bottomCMType Φ Ψ
    rw [← hγ, Y.gal_invariant]
  have : Nonempty P.BottomCMType := ⟨Φ⟩
  have hn : (Fintype.card P.BottomCMType : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun Ψ _ ↦ hc Ψ)
  simpa only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]
    using Y.avg_eq

/-- The bottom height in the normalization of the uncompleted Hecke L-function. -/
def bottomColmezHeight (P : Parameters k) : ℝ :=
  -(1 / 2 : ℝ) * (logDeriv (entireRayHeckeL k P.quadChar) 0).re -
    (1 / 4 : ℝ) * Real.log (((NumberField.discr P.F).natAbs : ℝ) /
      ((NumberField.discr k).natAbs : ℝ))

/-- A stable product isomorphism may identify powers. Its positive exponent cancels
from the induced height, even if the bottom factors are given at different CM types. -/
theorem inducedHeight_eq_finrank_mul_colmez (P : Parameters k) (s : ℕ)
    {h : P.BottomCMType → ℝ} (Y : ERH.YuanZhangAveraged P h) {stageHeight : ℝ}
    (types : Fin (Module.finrank P.F (P.E s)) → P.BottomCMType)
    (stableProduct : ∃ m : ℕ, 0 < m ∧ (m : ℝ) * stageHeight = ∑ i, (m : ℝ) * h (types i)) :
    stageHeight = (Module.finrank P.F (P.E s) : ℝ) * bottomColmezHeight P := by
  obtain ⟨m, hm, hprod⟩ := stableProduct
  have hH (Φ : P.BottomCMType) : h Φ = bottomColmezHeight P := bottomTotalHeight_eq_of_yuanZhang Y Φ
  simp only [hH, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hprod
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hm.ne')
  rw [hprod]
  ring

/-- Exact coefficient of the stage dimension in the mean log L² norm of the
primitive section, with multiplicity two at complex places. -/
def cubicalColmezSlope (P : Parameters k) : ℝ :=
  bottomColmezHeight P / (2 * Module.finrank ℚ k) + Real.log (2 * Real.pi) / 4

/-- The geometric slope formula gives the embedding mean in every coefficient
extension. In particular the unchanged section works in the image of its
specified embedding into ℂ, the field used for the conjugate allowance. -/
theorem cubicalEmbeddingMean_le_of_yuanZhang (P : Parameters k) (s : ℕ)
    {h : P.BottomCMType → ℝ} (Y : ERH.YuanZhangAveraged P h)
    {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] (ι : L →ₐ[ℚ] K)
    (height : InfinitePlace L → ℝ) {stageHeight : ℝ}
    (types : Fin (Module.finrank P.F (P.E s)) → P.BottomCMType)
    (stableProduct : ∃ m : ℕ, 0 < m ∧ (m : ℝ) * stageHeight = ∑ i, (m : ℝ) * h (types i))
    (keyFormula : (∑ w : InfinitePlace L, (w.mult : ℝ) * height w) / Module.finrank ℚ L ≤
      stageHeight / 2 + (Core.numInfPlaces (P.E s) : ℝ) / 4 * Real.log (2 * Real.pi)) :
    avgOverComplexEmbsOf K (fun η ↦ height (InfinitePlace.mk (η.comp ι).toRingHom)) ≤
      cubicalColmezSlope P * (Core.numInfPlaces (P.E s) : ℝ) := by
  rw [avgOverComplexEmbsOf_comap_hom ι (fun η ↦ height (InfinitePlace.mk η.toRingHom)),
    avgOverComplexEmbsOf_comp_mk_eq]
  refine keyFormula.trans (le_of_eq ?_)
  rw [
    inducedHeight_eq_finrank_mul_colmez P s Y types stableProduct]
  have hdim : 2 * Core.numInfPlaces (P.E s) =
      2 * (Module.finrank ℚ k * Module.finrank P.F (P.E s)) := by
    calc _ = Module.finrank ℚ (P.E s) := (finrank_eq_two_mul_card_infinitePlace (P.E s)).symm
         _ = _ := by
           rw [← Module.finrank_mul_finrank ℚ P.F (P.E s), ← Module.finrank_mul_finrank ℚ k P.F,
             P.finrank_k_F]
           ring
  rw [Nat.eq_of_mul_eq_mul_left two_pos hdim, Nat.cast_mul, cubicalColmezSlope]
  field_simp [Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := k)).ne']

/-- Each cubical stage has the quadratic mean required by the balancing constructor, with
one explicit constant from the bottom `L`-value. `keyFormula` is the primitive rank-one
Bost–Moret-Bailly slope formula. `stableProduct` is equality of stable heights after
taking a common positive power of the stage and its bottom Steinitz factors. -/
theorem cubicalVacuumMean_of_yuanZhang
    (P : Parameters k) {h : P.BottomCMType → ℝ} (Y : ERH.YuanZhangAveraged P h)
    (L : ℕ → Type) [∀ n, Field (L n)] [∀ n, NumberField (L n)]
    (height : ∀ n, InfinitePlace (L n) → ℝ) (stageHeight : ℕ → ℝ)
    (types : ∀ n, Fin (Module.finrank P.F (P.E n)) → P.BottomCMType)
    (stableProduct : ∀ n, ∃ m : ℕ, 0 < m ∧
      (m : ℝ) * stageHeight n = ∑ i, (m : ℝ) * h (types n i))
    (keyFormula : ∀ n, (∑ w : InfinitePlace (L n), (w.mult : ℝ) * height n w) /
      Module.finrank ℚ (L n) ≤ stageHeight n / 2 +
        (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi)) (n : ℕ) :
    let H := -(1 / 2 : ℝ) * (logDeriv (entireRayHeckeL k P.quadChar) 0).re -
      (1 / 4 : ℝ) * Real.log (((NumberField.discr P.F).natAbs : ℝ) /
        ((NumberField.discr k).natAbs : ℝ))
    (∑ w : InfinitePlace (L n), (w.mult : ℝ) * height n w) / Module.finrank ℚ (L n) ≤
      max H 0 * (P.q₁ n : ℝ) ^ 2 / 2 +
        (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi) := by
  intro H
  have hs : stageHeight n = (Module.finrank P.F (P.E n) : ℝ) * H :=
    inducedHeight_eq_finrank_mul_colmez P n Y (types n) (stableProduct n)
  have hd : Module.finrank P.F (P.E n) ≤ P.q₁ n := by
    rw [← IsGalois.card_aut_eq_finrank P.F (P.E n), Nat.card_eq_fintype_card,
      Fintype.card_congr (P.galOfSubgroup n).symm.toEquiv]
    exact (Nat.le_mul_of_pos_right _ Module.finrank_pos).trans
      ((P.card_galSubgroup_mul_finrank n).le.trans (P.q₁ n).totient_le)
  have hq : (1 : ℝ) ≤ P.q₁ n := Nat.one_le_cast.mpr (NeZero.pos (P.q₁ n))
  have hq2 : (P.q₁ n : ℝ) ≤ (P.q₁ n : ℝ) ^ 2 := by nlinarith
  refine (keyFormula n).trans ?_
  rw [hs]
  have hle := mul_le_mul (le_max_left H 0) ((Nat.cast_le.mpr hd).trans hq2)
    (Nat.cast_nonneg (Module.finrank P.F (P.E n))) (le_max_right H 0)
  linarith [show (Module.finrank P.F (P.E n) : ℝ) * H = H * Module.finrank P.F (P.E n) by ring]

end ERH.VacuumDescent
