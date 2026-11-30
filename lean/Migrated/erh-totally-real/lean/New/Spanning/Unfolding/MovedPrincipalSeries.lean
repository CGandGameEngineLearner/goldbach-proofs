import New.Spanning.Unfolding.SharpPrincipalSeries
import New.UpperBound.Seesaw.MovedPeriodIdentity

open NumberField Matrix MeasureTheory
open scoped Classical ENNReal

namespace New.Filling.Fits

variable {E : Type} [Field E] [CMType E] [LocallyUnramifiedCM E] {𝔰 : Shape}
  {ε : 𝔰.BesselIndex → ℤˣ} [DiscreteSeries.UnitarySignFrame 𝔰 ε]
  {S : Filling E 𝔰} [S.IsAdmissible] {V : Space E 𝔰.BesselIndex ε}
  {l : InfinitePlace E → HCParam ε} {kw : InfinitePlace E → ℕ → ℕ}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}

omit [S.IsAdmissible] [LocallyUnramifiedCM E] in
/-- A moved Bessel seed at an adelic point is the original seed at its conjugate, with the
same cutoff in the common real chart. -/
theorem cutBesselOn_rescaleSkew (X : S.Fits V l kw Y η)
    (lam : Eˣ) (hstar : star lam.val = lam.val)
    (k : stdLevel E 𝔰.BesselIndex) (V' : Space E 𝔰.BesselIndex ε) (hJ : V'.J = V.J)
    (hx : V'.x = (U.map toAdele (by simp) rfl (⟨Filling.stringDiag 𝔰 lam, by
      rw [X.J_eq_ratGram]
      exact S.stringDiag_mem_G lam hstar⟩ : U V.J)).1 * V.x *
      (G.toUnitary (((1 : GInf E ε), k.val) : New.G E ε)).1)
    (β : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞)
    (a : S.Classes × S.BesselCoord) (x : New.G E ε) :
    let K : New.G E ε := (1, k.val)
    (S.rescaleSkew lam hstar).cutBesselOn V' (hJ.trans X.J_eq_ratGram) η β a x =
      X.cutBesselWith β a (K * x * K⁻¹) := by
  let K : New.G E ε := (1, k.val)
  let S' := S.rescaleSkew lam hstar
  let hJ' : V'.J = S'.ratGram := hJ.trans X.J_eq_ratGram
  let q := K * x * K⁻¹
  obtain ⟨hi, hf, _⟩ := X.rescaleSkew_charts lam hstar k V' hJ hx
  have hInf : q.1 = x.1 := by simp [q, K]
  have hy : S'.realHomeomorphOn V' hJ' x.1 = X.realHomeomorph q.1 :=
    (hi x.1).trans (congrArg X.realHomeomorph hInf.symm)
  have hm : (S'.classRep a.1)⁻¹ * (S'.inclHFin η * S'.finiteEquivOn V' hJ' η x.2) =
      (S.classRep a.1)⁻¹ * (S.inclHFin η * X.finiteEquiv q.2) :=
    congrArg₂ (· * ·) (congrArg Inv.inv (S.classRep_rescaleSkew lam hstar a.1))
      (congrArg₂ (· * ·) (S.inclHFin_rescaleSkew lam hstar η) (hf x.2))
  let A := (S.classRep a.1)⁻¹ * (S.inclHFin η * X.finiteEquiv q.2) ∈ S.principalLevel
  let A' := (S'.classRep a.1)⁻¹ * (S'.inclHFin η * S'.finiteEquivOn V' hJ' η x.2) ∈ S'.principalLevel
  have hA : A' ↔ A := (congrArg (· ∈ S.principalLevel) hm).to_iff
  let y := X.realHomeomorph q.1
  let y' := S'.realHomeomorphOn V' hJ' x.1
  change (if A' then (β a.1 y').toReal • S.besselFn .full y' a.2 else 0) =
    (β a.1 y).toReal • (if A then S.besselFn .full y a.2 else 0)
  by_cases h : A
  · rw [ite_eq_left (hA.mpr h), ite_eq_left h]
    exact congrArg (fun t ↦ (β a.1 t).toReal • S.besselFn .full t a.2) hy
  · rw [ite_eq_right (hA.not.mpr h), ite_eq_right h, smul_zero]

/-- The intrinsic rational series on each moved space converges to the transported
principal form. Its absolute length-tail constant depends only on the original source vector
and fit, uniformly over real skew rescalings, integral frame changes, cutoffs and test points. -/
theorem exists_principalSeries_rescaleSkew (X : S.Fits V l kw Y η)
    (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
    ∃ M : NNReal, ∀ (lam : Eˣ) (hstar : star lam.val = lam.val)
      (k : stdLevel E 𝔰.BesselIndex) (V' : Space E 𝔰.BesselIndex ε) (hJ : V'.J = V.J),
      V'.x = (U.map toAdele (by simp) rfl
        (⟨Filling.stringDiag 𝔰 lam, by
          rw [X.J_eq_ratGram]
          exact S.stringDiag_mem_G lam hstar⟩ : U V.J)).1 * V.x *
        (G.toUnitary (((1 : GInf E ε), k.val) : New.G E ε)).1 →
      ∀ β : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞,
        (∀ c y, ∑' u : (S.rescaleSkew lam hstar).classUnipotent c,
          β c ((S.rescaleSkew lam hstar).ratToInf u * y) = 1) →
      ∀ g' : New.G E ε,
        let S' := S.rescaleSkew lam hstar
        let hJ' : V'.J = S'.ratGram := hJ.trans X.J_eq_ratGram
        let K : New.G E ε := (1, k.val)
        let F := fun γ : V'.Γ ↦ ∑ a, φ a * S'.cutBesselOn V' hJ' η β a (γ * g')
        let L := fun γ : V'.Γ ↦ S'.scaledBesselLengthProd (S'.realHomeomorphOn V' hJ' (γ * g').1)
        (Summable (fun γ ↦ ‖F γ‖) ∧ HasSum F ((X.poincareMap φ).val (K * g' * K⁻¹))) ∧
        ∀ B : ℝ, ENNReal.ofReal B ^ (2 * (𝔰.r ^ 3 * Core.numInfPlaces E)) *
          (∑' γ, if B ≤ L γ then ‖F γ‖ₑ else 0) ≤ M := by
  obtain ⟨M, hM⟩ := X.exists_principalSeries_allCutoffs φ
  refine ⟨M, fun lam hstar k V' hJ hx β hβ g' ↦ ?_⟩
  let S' := S.rescaleSkew lam hstar
  let hJ' : V'.J = S'.ratGram := hJ.trans X.J_eq_ratGram
  let K : New.G E ε := (1, k.val)
  let g := K * g' * K⁻¹
  let d := S.stringDiagG lam hstar
  let er : S.G E ≃* V'.Γ := (MulEquiv.subgroupCongr (congrArg U hJ'.symm)).trans
    (V'.ratEmbed.ofInjective V'.ratEmbed_injective)
  let e : V.Γ ≃ V'.Γ := (X.ratEquiv.symm.trans ((MulAut.conj d).trans er)).toEquiv
  obtain ⟨hreal, hfin, hrat⟩ := X.rescaleSkew_charts lam hstar k V' hJ hx
  have hm (γ : V.Γ) : (e γ : New.G E ε) * g' = K⁻¹ * (γ * g) * K := by
    have h : (e γ : New.G E ε) = K⁻¹ * (γ : New.G E ε) * K := by
      change (er (d * X.ratEquiv.symm γ * d⁻¹) : New.G E ε) = K⁻¹ * (γ : New.G E ε) * K
      have hr (δ : S.G E) : (er (d * δ * d⁻¹) : New.G E ε) = K⁻¹ * (X.ratEquiv δ : New.G E ε) * K :=
        hrat δ
      simpa only [MulEquiv.apply_symm_apply] using hr (X.ratEquiv.symm γ)
    rw [h]
    dsimp only [g]
    group
  have hInf (γ : V.Γ) :
      S'.realHomeomorphOn V' hJ' (e γ * g').1 = X.realHomeomorph (γ * g).1 := by
    rw [hreal, hm]
    simp [K]
  let F := fun γ : V'.Γ ↦ ∑ a, φ a * S'.cutBesselOn V' hJ' η β a (γ * g')
  have he (γ : V.Γ) : F (e γ) = ∑ a, φ a * X.cutBesselWith β a (γ * g) := by
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (φ a * ·) ?_
    rw [X.cutBesselOn_rescaleSkew lam hstar k V' hJ hx β a, hm]
    change X.cutBesselWith β a (K * (K⁻¹ * (γ * g) * K) * K⁻¹) = _
    rw [show K * (K⁻¹ * (γ * g) * K) * K⁻¹ = (γ : New.G E ε) * g by group]
  let L := fun γ : V'.Γ ↦ S'.scaledBesselLengthProd (S'.realHomeomorphOn V' hJ' (γ * g').1)
  have hl (γ : V.Γ) : L (e γ) = S.scaledBesselLengthProd (X.realHomeomorph (γ * g).1) := by
    dsimp only [L]
    rw [hInf]
    rfl
  have hn c y : ∑' u : S.classUnipotent c, β c (S.ratToInf u * y) = 1 :=
    (S.tsum_orbit_rescaleSkew lam hstar c (β c) y).symm.trans (hβ c y)
  obtain ⟨⟨_, hs⟩, ht⟩ := hM β hn g
  have hsum : HasSum F ((X.poincareMap φ).val g) := by
    rw [← e.hasSum_iff]
    simpa only [Function.comp_def, he] using hs
  refine ⟨⟨hsum.summable.norm, hsum⟩, fun B ↦ ?_⟩
  change ENNReal.ofReal B ^ _ * (∑' γ : V'.Γ, if B ≤ L γ then ‖F γ‖ₑ else 0) ≤ _
  rw [← e.tsum_eq]
  simpa only [he, hl] using ht B

section Unfolding

variable (X : S.Fits V l kw Y η) (lam : Eˣ) (hstar : star lam.val = lam.val)
  (k : stdLevel E 𝔰.BesselIndex) (V' : Space E 𝔰.BesselIndex ε) (hJ : V'.J = V.J)
  (hx : V'.x = (U.map toAdele (by simp) rfl (⟨Filling.stringDiag 𝔰 lam, by
    rw [X.J_eq_ratGram]
    exact S.stringDiag_mem_G lam hstar⟩ : U V.J)).1 * V.x *
    (G.toUnitary (((1 : GInf E ε), k.val) : New.G E ε)).1)
  (hΓ : V'.Γ = (V.move (1, k.val)).Γ)
  (β : S.Classes → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞)
  (hβ : ∀ c y, ∑' u : (S.rescaleSkew lam hstar).classUnipotent c,
    β c ((S.rescaleSkew lam hstar).ratToInf u * y) = 1)
  (hβm : ∀ c, Measurable (β c))

include hx hΓ hβ hβm in
private theorem integrable_mul_cutBesselOn_rescaleSkew (a : S.Classes × S.BesselCoord)
    {e : GInf E ε → ℂ} {z : New.G E ε → ℂ} (hz : V'.IsForm e z) :
    Integrable fun x ↦ z x * (S.rescaleSkew lam hstar).cutBesselOn V' (hJ.trans X.J_eq_ratGram) η β a x := by
  let K : New.G E ε := (1, k.val)
  let z₀ := (ERH.MovedPeriod.conjPullbackFormEquiv V V' e k.val hΓ).symm ⟨z, hz⟩
  have hn c y : ∑' u : S.classUnipotent c, β c (S.ratToInf u * y) = 1 :=
    (S.tsum_orbit_rescaleSkew lam hstar c (β c) y).symm.trans (hβ c y)
  have H := X.integrable_mul_cutBesselWith β hn hβm a z₀.property
  refine ((H.comp_mul_right K⁻¹).comp_mul_left K).congr (.of_forall fun x ↦ ?_)
  change z₀ (K * x * K⁻¹) * X.cutBesselWith β a (K * x * K⁻¹) = _
  have heval : z₀ (K * x * K⁻¹) = z x := calc
    _ = z (K⁻¹ * (K * x * K⁻¹) * K) :=
      ERH.MovedPeriod.conjPullbackFormEquiv_symm_apply V V' e k.val hΓ ⟨z, hz⟩ _
    _ = z x := congrArg z (by group)
  exact congrArg₂ (· * ·) heval (X.cutBesselOn_rescaleSkew lam hstar k V' hJ hx β a x).symm

include hβm in
/-- Petersson unfolding on the moved quotient for any measurable normalized cutoff. -/
theorem integral_poincareMapOn_rescaleSkew (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord))
    {e : GInf E ε → ℂ} {z : New.G E ε → ℂ} (hz : V'.IsForm e z) :
    let P := X.poincareMapOn_rescaleSkew lam hstar k V' hJ hx hΓ β hβ
    let C := (S.rescaleSkew lam hstar).cutBesselOn V' (hJ.trans X.J_eq_ratGram) η β
    Integrable (fun x ↦ z x * (P φ).val x) V'.Γ.quotMeasure ∧
      ∫ x, z x * (P φ).val x ∂V'.Γ.quotMeasure = ∑ a, φ a * ∫ x, z x * C a x := by
  let P := X.poincareMapOn_rescaleSkew lam hstar k V' hJ hx hΓ β hβ
  let C := (S.rescaleSkew lam hstar).cutBesselOn V' (hJ.trans X.J_eq_ratGram) η β
  let T := fun x : New.G E ε ↦ ∑ a, φ a * (z x * C a x)
  have hI a := (X.integrable_mul_cutBesselOn_rescaleSkew lam hstar k V' hJ hx hΓ β hβ hβm a hz).const_mul (φ a)
  have hT : Integrable T := integrable_finsetSum _ fun a _ ↦ hI a
  obtain ⟨_, h⟩ := X.exists_principalSeries_rescaleSkew φ
  have heval (x : New.G E ε) : ∑' γ : V'.Γ, T (γ * x) = z x * (P φ).val x := by
    have hs := (h lam hstar k V' hJ hx β hβ x).1.2
    have hmap := X.poincareMapOn_rescaleSkew_apply_eq lam hstar k V' hJ hx hΓ β hβ φ x
    rw [show (P φ).val x = _ from hmap, ← hs.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun γ ↦ ?_
    simp only [T, C, hz.rat_mul _ γ.property, Finset.mul_sum, mul_left_comm]
  have H := integral_quotMeasure_tsum V'.Γ hT
  simpa only [P, C, heval, T, integral_finsetSum _ (fun a _ ↦ hI a), integral_const_mul] using H

end Unfolding

end New.Filling.Fits
