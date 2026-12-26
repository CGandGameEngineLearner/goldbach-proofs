import Mathlib.NumberTheory.ModularForms.NormTrace
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M01
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M02

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M03.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Nebentypus.EichlerGamma1SPoly
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset CongruenceSubgroup MeasureTheory Set
open RamanujanPeterssonGeneral
open RamanujanPeterssonGeneral.An4
open Filter Topology UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise
theorem slash_cuspForm_gamma1 (N : ℕ) [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma1 N) k) (γ : SL(2, ℤ)) :
    ExpDecayAn3 (fun z : ℂ => if h : 0 < z.im then (⇑f ∣[k] γ) (UpperHalfPlane.mk z h) else 0) ∧
    DifferentiableOn ℂ (fun z : ℂ => if h : 0 < z.im then (⇑f ∣[k] γ) (UpperHalfPlane.mk z h) else 0)
      UHPAn3 := by
  set σ : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ with hσ
  let f' := CuspForm.translate f σ
  have hf' : ⇑f' = ⇑f ∣[k] γ := CuspForm.coe_translate f γ
  haveI hΓ' : (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma1 N))).IsArithmetic := by
    have e : (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ))
        (Matrix.SpecialLinearGroup.mapGL ℚ γ) = σ := by
      ext i j
      simp [hσ, Matrix.SpecialLinearGroup.mapGL]
    have := Subgroup.IsArithmetic.conj (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
        (Gamma1 N)) (Matrix.SpecialLinearGroup.mapGL ℚ γ)⁻¹
    rw [map_inv, e] at this
    exact this
  have hh : 0 < (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma1 N))).strictWidthInfty := Subgroup.strictWidthInfty_pos _
  have hmem := Subgroup.strictWidthInfty_mem_strictPeriods
    (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma1 N)))
  set h := (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma1 N))).strictWidthInfty with hhdef
  have hbig := CuspFormClass.exp_decay_atImInfty f' hh hmem
  obtain ⟨C1, hC1pos, hC1⟩ := hbig.exists_pos
  have hC1' := hC1.bound
  rw [UpperHalfPlane.atImInfty, eventually_comap, eventually_atTop] at hC1'
  obtain ⟨Y, hY⟩ := hC1'
  obtain ⟨C0, hC0⟩ := CuspFormClass.exists_bound f'
  have hk2 : (0:ℝ) ≤ (k:ℝ) / 2 := by
    have : (0:ℝ) < k := by exact_mod_cast hk
    linarith
  have hhol : DifferentiableOn ℂ (f' ∘ UpperHalfPlane.ofComplex) UHPAn3 :=
    UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f')
  have hgeq : ∀ z : ℂ, (hz : 0 < z.im) →
      (fun z : ℂ => if h : 0 < z.im then (⇑f ∣[k] γ) (UpperHalfPlane.mk z h) else 0) z =
        f' (UpperHalfPlane.mk z hz) := fun z hz => by
    simp only [hz, dite_eq_left, hf']
  refine ⟨?_, ?_⟩
  · intro ε hε
    set c : ℝ := 2 * Real.pi / h with hc
    have hcpos : 0 < c := by positivity
    refine ⟨max C1 (|C0| / ε ^ ((k:ℝ) / 2) * Real.exp (c * Y)), c, hcpos, fun τ hτ => ?_⟩
    have hτ0 : 0 < τ.im := lt_of_lt_of_le hε hτ
    rw [hgeq τ hτ0]
    by_cases hYτ : Y ≤ τ.im
    · have := hY τ.im hYτ (UpperHalfPlane.mk τ hτ0) rfl
      simp only [UpperHalfPlane.mk_im] at this
      refine this.trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have e : -2 * Real.pi * τ.im / h = -c * τ.im := by rw [hc]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · push Not at hYτ
      have h1 := hC0 (UpperHalfPlane.mk τ hτ0)
      simp only [UpperHalfPlane.mk_im] at h1
      have hp : ε ^ ((k:ℝ) / 2) ≤ τ.im ^ ((k:ℝ) / 2) := Real.rpow_le_rpow hε.le hτ hk2
      have hεp : 0 < ε ^ ((k:ℝ) / 2) := Real.rpow_pos_of_pos hε _
      have h2 : ‖f' (UpperHalfPlane.mk τ hτ0)‖ ≤ |C0| / ε ^ ((k:ℝ) / 2) := by
        refine h1.trans ?_
        calc C0 / τ.im ^ ((k:ℝ) / 2) ≤ |C0| / τ.im ^ ((k:ℝ) / 2) :=
              div_le_div_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hτ0.le _)
          _ ≤ |C0| / ε ^ ((k:ℝ) / 2) :=
              div_le_div_of_nonneg_left (abs_nonneg _) hεp hp
      refine h2.trans ?_
      have h3 : 1 ≤ Real.exp (c * (Y - τ.im)) := Real.one_le_exp (by nlinarith)
      have h4 : Real.exp (c * Y) * Real.exp (-c * τ.im) = Real.exp (c * (Y - τ.im)) *
          1 := by rw [← Real.exp_add]; ring_nf
      calc |C0| / ε ^ ((k:ℝ) / 2) ≤ |C0| / ε ^ ((k:ℝ) / 2) * (Real.exp (c * Y) *
            Real.exp (-c * τ.im)) := by
            rw [h4, mul_one]
            exact le_mul_of_one_le_right (by positivity) h3
        _ = |C0| / ε ^ ((k:ℝ) / 2) * Real.exp (c * Y) * Real.exp (-c * τ.im) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · refine (hhol.congr fun z hz => ?_)
    have hz' : 0 < z.im := hz
    exact (hgeq z hz').trans (by rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz'])
private lemma rowAct_matS_gamma1 {N : ℕ} (y : PVec N) :
    rowAct N y matS = ![y 1, -y 0] := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matS, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
private lemma fibre_matS_gamma1 {N : ℕ} [NeZero N] (x : PVec N) :
    (Finset.univ.filter fun y : PVec N => rowAct N y matS = x) = {![-x 1, x 0]} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    rowAct_matS_gamma1]
  constructor
  · intro h
    have h0 : y 1 = x 0 := by simpa using congrFun h 0
    have h1 : -y 0 = x 1 := by simpa using congrFun h 1
    ext i
    fin_cases i
    · simp [← h1]
    · simpa using h0
  · intro h
    subst h
    ext i
    fin_cases i <;> simp
private lemma addOrderOf_S_gamma1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    addOrderOf (![-x 1, x 0] : PVec N) = N := by
  let f : PVec N →+ PVec N := AddMonoidHom.mk' (fun y => ![-y 1, y 0]) (by
    intro a b
    ext i
    fin_cases i <;> simp <;> ring)
  have hf : Function.Injective f := by
    intro a b hab
    have h0 : -a 1 = -b 1 := by simpa [f] using congrFun hab 0
    have h1 : a 0 = b 0 := by simpa [f] using congrFun hab 1
    ext i
    fin_cases i
    · exact h1
    · simpa using h0
  have := addOrderOf_injective f hf x
  rw [hx] at this
  exact this
private lemma S_row_gamma1 (L : SL(2, ℤ)) :
    ((L * ModularGroup.S) 1 0 : ℤ) = L 1 1 ∧ ((L * ModularGroup.S) 1 1 : ℤ) = - L 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
private lemma slash_S_apply_gamma1 (h : UpperHalfPlane → ℂ) (k : ℤ) (τ : UpperHalfPlane) :
    (h ∣[k] ModularGroup.S) τ = h (ModularGroup.S • τ) * (τ : ℂ) ^ (-k) := by
  have hd : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S)) (τ : ℂ) = τ := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_S]
  rw [ModularForm.SL_slash_def]
  simp only
  rw [hd]
theorem exists_poly_eichFam₁_S (N : ℕ) [NeZero N] (w : ℕ)
    (f : CuspForm (Gamma1 N) ((w : ℤ) + 2)) (x : PVec N) (hx : addOrderOf x = N) :
    ∃ P ∈ degreeLT ℂ (w + 1), ∀ z : ℂ, 0 < z.im →
      eichFam₁ N w f x z - actF N w matS (eichFam₁ N w f) x z = P.eval z := by
  set x' : PVec N := ![-x 1, x 0] with hx'
  have hx'o : addOrderOf x' = N := addOrderOf_S_gamma1 hx
  have hk : (0 : ℤ) < (w : ℤ) + 2 := by omega
  have hslash : ((⇑f ∣[((w : ℤ) + 2)] liftSL N x') ∣[((w : ℤ) + 2)] ModularGroup.S) =
      ⇑f ∣[((w : ℤ) + 2)] liftSL N x := by
    rw [← SlashAction.slash_mul]
    refine slash_eq_of_row_gamma1 f _ _ fun i => ?_
    have h' := congrFun (liftSL_row_an1 hx'o) 0
    have h'' := congrFun (liftSL_row_an1 hx'o) 1
    have h1 := congrFun (liftSL_row_an1 hx) 0
    have h2 := congrFun (liftSL_row_an1 hx) 1
    obtain ⟨e0, e1⟩ := S_row_gamma1 (liftSL N x')
    fin_cases i
    · show (((liftSL N x' * ModularGroup.S) 1 0 : ℤ) : ZMod N) = (((liftSL N x) 1 0 : ℤ) : ZMod N)
      rw [e0, h'', h1]
      simp [hx']
    · show (((liftSL N x' * ModularGroup.S) 1 1 : ℤ) : ZMod N) = (((liftSL N x) 1 1 : ℤ) : ZMod N)
      rw [e1]
      push_cast
      rw [h', h2]
      simp [hx']
  set g := famF₁ N ((w : ℤ) + 2) f x with hgdef
  set g' := famF₁ N ((w : ℤ) + 2) f x' with hg'def
  have hrel : ∀ z ∈ UHP_an1, g z = (z ^ (w + 2))⁻¹ * g' (-z⁻¹) := by
    intro z hz
    have hz' : 0 < z.im := hz
    have hz2 : 0 < (-z⁻¹).im := neg_inv_mem_UHP_an1 hz
    have := congrFun hslash (UpperHalfPlane.mk z hz')
    rw [slash_S_apply_gamma1] at this
    have hS : ModularGroup.S • UpperHalfPlane.mk z hz' = UpperHalfPlane.mk (-z⁻¹) hz2 := by
      rw [UpperHalfPlane.modular_S_smul]
      ext
      simp only [UpperHalfPlane.mk_coe]
      exact inv_neg
    rw [hS] at this
    simp only [hgdef, hg'def, famF₁, dite_eq_left hz', dite_eq_left hz2]
    rw [← this]
    have e : (z : ℂ) ^ (-((w : ℤ) + 2)) = (z ^ (w + 2))⁻¹ := by
      rw [zpow_neg]
      congr 1
    simp only [UpperHalfPlane.mk_coe, e]
    ring
  obtain ⟨hdec, hd⟩ := slash_cuspForm_gamma1 N hk f (liftSL N x)
  obtain ⟨hdec', hd'⟩ := slash_cuspForm_gamma1 N hk f (liftSL N x')
  have hd1 : DifferentiableOn ℂ g UHPAn3 := hd
  have hdec1 : ExpDecayAn3 g := hdec
  have hd2 : DifferentiableOn ℂ g' UHPAn3 := hd'
  have hdec2 : ExpDecayAn3 g' := hdec'
  set c : ℂ := (-1) ^ (w + 1) * (w.factorial : ℂ) with hc
  have hE := iterate_deriv_eich_an1 w hd1 hdec1
  have hE' := iterate_deriv_eich_an1 w hd2 hdec2
  have hE'an := analyticOnNhd_eich_an1 hd2 hdec2 w
  have hEan := analyticOnNhd_eich_an1 hd1 hdec1 w
  have hKan := analyticOnNhd_Phi_an1 (w : ℤ) hE'an
  have hK : EqOn (deriv^[w + 1] (Phi_an1 (w : ℤ) (eich w g'))) (fun z => c * g z) UHP_an1 := by
    have hb := bol_an1 (w + 1) (a := (w : ℤ)) (H := eich w g') (by push_cast; ring) hE'an
    intro z hz
    rw [hb hz]
    simp only [Phi_an1]
    rw [hE' (neg_inv_mem_UHP_an1 hz), hrel z hz]
    have e : z ^ (-(w : ℤ) - 2) = (z ^ (w + 2))⁻¹ := by
      rw [show -(w : ℤ) - 2 = -((w + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    rw [e]
    ring
  have hKc : AnalyticOnNhd ℂ (fun z => (-1 : ℂ) * Phi_an1 (w : ℤ) (eich w g') z) UHP_an1 :=
    fun y hy => analyticAt_const.mul (hKan y hy)
  have hP : EqOn (deriv^[w + 1] (fun z => eich w g z + (-1) * Phi_an1 (w : ℤ) (eich w g') z)) 0
      UHP_an1 := by
    intro z hz
    have := iterate_deriv_add_an1 hEan hKc (w + 1) hz
    rw [this]
    beta_reduce
    rw [iterate_deriv_const_mul_an1 hKan (-1) (w + 1) hz, hE hz]
    beta_reduce
    rw [hK hz, hc]
    simp only [Pi.zero_apply]
    ring
  obtain ⟨p, hp, hpe⟩ := exists_poly_of_iterate_deriv_eq_zero_an1 w
    (fun y hy => (hEan y hy).add (hKc y hy)) hP
  refine ⟨p, hp, fun z hz => ?_⟩
  have hzU : z ∈ UHP_an1 := hz
  have := hpe hzU
  have hj : jj matS z = z := by simp [jj, matS]
  have hm : mob matS z = -z⁻¹ := by
    simp only [mob, hj]
    simp [matS]
    field_simp
  unfold actF
  rw [fibre_matS_gamma1, Finset.sum_singleton, hj, hm]
  simp only [Pi.add_apply, Pi.mul_apply, Phi_an1, zpow_natCast] at this
  unfold eichFam₁
  linear_combination this
def Pfam₁ {N : ℕ} [NeZero N] (w : ℕ) {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ) : FunN N := fun x =>
  if h : addOrderOf x = N then
    Classical.choose (exists_poly_eichFam₁_S N w f.toCuspForm x h)
  else 0
theorem Pfam₁_mem_degree {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ) (x : PVec N) :
    Pfam₁ w f x ∈ degreeLT ℂ (w + 1) := by
  unfold Pfam₁
  split_ifs with h
  · exact (Classical.choose_spec
      (exists_poly_eichFam₁_S N w f.toCuspForm x h)).1
  · exact zero_mem _
theorem Pfam₁_spec {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (x : PVec N) (hx : addOrderOf x = N) (z : ℂ) (hz : 0 < z.im) :
    eichFam₁ N w f.toCuspForm x z -
        actF N w matS (eichFam₁ N w f.toCuspForm) x z =
      (Pfam₁ w f x).eval z := by
  unfold Pfam₁
  rw [dite_eq_left hx]
  exact (Classical.choose_spec
    (exists_poly_eichFam₁_S N w f.toCuspForm x hx)).2 z hz
private theorem goodMat_S_gamma1 (N : ℕ) : GoodMat N matS :=
  ⟨by simp [matS, Matrix.det_fin_two], by simp [matS, Matrix.det_fin_two]⟩
theorem Pfam₁_eq_alg {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (x : PVec N) (z : ℂ) (hz : 0 < z.im) :
    (Pfam₁ w f x).eval z = algActF N w (1 - hk matS) (Fm₁ f) x z := by
  rw [algActF_sub, algActF_one, algActF_hk]
  unfold Fm₁
  rw [actF_msk N w matS (goodMat_S_gamma1 N)]
  unfold msk
  by_cases h : addOrderOf x = N
  · rw [ite_eq_left ⟨h, hz⟩, ite_eq_left ⟨h, hz⟩,
      Pfam₁_spec w f x h z hz]
  · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
    unfold Pfam₁
    rw [dite_eq_right h]
    simp
private theorem posDet_oneSubS_gamma1 : PosDet (1 - hk matS) :=
  PosDet.one.sub (PosDet.hk (by rw [det_matS]; norm_num))
theorem Pfam₁_algActN {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (ξ : HeckeAlg) (hξ : PosDet ξ) (y : PVec N) (z : ℂ)
    (hz : 0 < z.im) :
    (algActN N w ξ (Pfam₁ w f) y).eval z =
      algActF N w ((1 - hk matS) * ξ) (Fm₁ f) y z := by
  rw [algActN_eval N w ξ _ (Pfam₁_mem_degree w f) y z (hξ.jj hz),
    algActF_mul N w _ ξ _ y z (hξ.jj hz)]
  exact algActF_congr N w ξ _ _ y z
    (fun M hM x => Pfam₁_eq_alg w f x _ (hξ.mob hz M hM))
theorem Pfam₁_centralParity {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = centralScalar w) (v : PVec N) :
    Pfam₁ w f (-v) = centralScalar w • Pfam₁ w f v := by
  refine funN_ext_upper (L := N)
    (Φ := fun _ => Pfam₁ w f (-v))
    (Φ' := fun _ => centralScalar w • Pfam₁ w f v)
    (fun y z hz => ?_) |> fun h => congrFun h v
  rw [eval_smul, smul_eq_mul,
    Pfam₁_eq_alg w f (-v) z hz, Pfam₁_eq_alg w f v z hz,
    algActF_centralParity N w _ (Fm₁ f) (Fm₁_centralParity f hχ) v z]
theorem Pfam₁_mem_VNParity {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = centralScalar w) :
    Pfam₁ w f ∈ VNParity N w := by
  intro v
  refine ⟨Pfam₁_mem_degree w f v, ?_, Pfam₁_centralParity w f hχ v⟩
  intro hv
  unfold Pfam₁
  rw [dite_eq_right hv]
private theorem algActF_zero_alg_gamma1 {N : ℕ} [NeZero N] (w : ℕ)
    (ψ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) :
    algActF N w 0 ψ y z = 0 := by
  rw [algActF_def, linA_zero]
theorem Pfam₁_kill {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = centralScalar w)
    (ξ : HeckeAlg) (hξ : PosDet ξ)
    (hp : PMEq ((1 - hk matS) * ξ) 0 ∨
      ∃ ξ', PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * ξ')) :
    algActN N w ξ (Pfam₁ w f) = 0 := by
  have hzero : algActN N w ξ (Pfam₁ w f) = (0 : FunN N) :=
    funN_ext_upper (fun y z hz => by
      rw [Pfam₁_algActN w f ξ hξ y z hz]
      show _ = (0 : ℂ[X]).eval z
      rw [eval_zero]
      rcases hp with hp | ⟨ξ', hξ'⟩
      · rw [algActF_pmEq_of_centralParity N w hp _
          (Fm₁_centralParity f hχ), algActF_zero_alg_gamma1]
      · rw [algActF_pmEq_of_centralParity N w hξ' _
          (Fm₁_centralParity f hχ),
          algActF_one_sub_T_mul N w ξ' _ (Fm₁_T f) (Fm₁_zero f)])
  exact hzero
theorem Pfam₁_mem_WNParity {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = centralScalar w) :
    Pfam₁ w f ∈ WNParity N w := by
  rw [mem_WNParity_iff]
  refine ⟨Pfam₁_mem_VNParity w f hχ, ?_, ?_⟩
  · exact Pfam₁_kill w f hχ _
      (PosDet.one.add (PosDet.hk (by rw [det_matS]; norm_num)))
      (Or.inl pmEq_S)
  · exact Pfam₁_kill w f hχ _
      ((PosDet.one.add (PosDet.hk (by rw [det_matU]; norm_num))).add
        (PosDet.hk (by rw [det_matUU]; norm_num)))
      (Or.inr ⟨_, pmEq_U⟩)
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeAux
section
noncomputable section
namespace RamanujanPeterssonGeneral
open scoped MatrixGroups ModularForm Manifold Pointwise
open CongruenceSubgroup UpperHalfPlane MeasureTheory Asymptotics Filter Set
def slT_an2 (N : ℕ) : SL(2, ℤ) := ⟨!![1, (N : ℤ); 0, 1], by simp⟩
theorem slash_exp_decay_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (γ : SL(2,ℤ)) :
   ∃ c > 0, (⇑f ∣[k] γ) =O[atImInfty] fun τ : ℍ => Real.exp (-c * τ.im) := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) with hg
  have hmem : (N : ℝ) ∈ (ConjAct.toConjAct g⁻¹ • (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have key : (ConjAct.toConjAct g⁻¹)⁻¹ • (Matrix.GeneralLinearGroup.upperRightHom (N : ℝ)) =
        Matrix.SpecialLinearGroup.mapGL ℝ (γ * (slT_an2 N) * γ⁻¹) := by
      have hT : Matrix.SpecialLinearGroup.mapGL ℝ (slT_an2 N) =
          Matrix.GeneralLinearGroup.upperRightHom (N : ℝ) := by
        ext i j
        change (((slT_an2 N : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℝ)) i j = _
        fin_cases i <;> fin_cases j <;> simp [slT_an2]
      have e : (ConjAct.toConjAct g⁻¹)⁻¹ = ConjAct.toConjAct g := by simp
      rw [e, map_mul, map_mul, hT, map_inv, ConjAct.smul_def]
      rfl
    rw [key]
    exact Subgroup.mem_map_of_mem _ (by
      rw [Gamma0_mem]
      have h1 := γ.det_coe
      rw [Matrix.det_fin_two] at h1
      have h2 : ((γ * slT_an2 N * γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
          -((N : ℤ) * (γ 1 0 : ℤ) * (γ 1 0 : ℤ)) := by
        have hs : (slT_an2 N : Matrix (Fin 2) (Fin 2) ℤ) = !![1, (N : ℤ); 0, 1] := rfl
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hs,
          Matrix.SpecialLinearGroup.coe_inv]
        simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [h2]
      simp)
  have h := CuspFormClass.exp_decay_atImInfty (CuspForm.translate f g) hN hmem
  refine ⟨2 * Real.pi / N, by positivity, ?_⟩
  rw [hg, CuspForm.coe_translate] at h
  exact h.congr_right (fun τ => by congr 1; ring)
theorem integrableOn_ray_an2 (G : ℍ → ℂ) (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G) (c : ℝ) (hc : 0 < c)
    (hdec : G =O[atImInfty] fun τ : ℍ => Real.exp (-c * τ.im)) (w : ℕ) (u : ℂ) (hu : 0 < u.im) :
    IntegrableOn (fun t : ℝ => (G ∘ ofComplex) (u + Complex.I * t) * (Complex.I * t) ^ w * Complex.I)
      (Ioi 0) := by
  have hcont : ContinuousOn (G ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.1 hG).continuousOn
  have hpath : ∀ t : ℝ, 0 ≤ t → 0 < (u + Complex.I * t).im := fun t ht => by
    simp; positivity
  set F : ℝ → ℂ := fun t => (G ∘ ofComplex) (u + Complex.I * t) * (Complex.I * t) ^ w * Complex.I with hF
  have hFc : ContinuousOn F (Ici 0) := by
    have h1 : ContinuousOn (fun t : ℝ => (G ∘ ofComplex) (u + Complex.I * t)) (Ici 0) :=
      hcont.comp (by fun_prop) (fun t ht => hpath t ht)
    exact (h1.mul (by fun_prop)).mul continuousOn_const
  have hnorm : IntegrableOn (fun t => ‖F t‖) (Ioi 0) := by
    refine integrable_of_isBigO_exp_neg (b := c / 2) (by positivity) hFc.norm ?_
    have h1 : (fun t : ℝ => (G ∘ ofComplex) (u + Complex.I * t)) =O[atTop]
        fun t : ℝ => Real.exp (-c * (u.im + t)) := by
      have ht : Tendsto (fun t : ℝ => (ofComplex (u + Complex.I * t) : ℍ)) atTop atImInfty := by
        rw [atImInfty, tendsto_comap_iff]
        refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ u.im tendsto_id)
        filter_upwards [eventually_ge_atTop 0] with t ht
        rw [Function.comp_apply, ofComplex_apply_of_im_pos (hpath t ht)]
        simp
      have := hdec.comp_tendsto ht
      refine this.congr' ?_ ?_
      · exact Eventually.of_forall fun t => rfl
      · filter_upwards [eventually_ge_atTop 0] with t ht
        rw [Function.comp_apply, ofComplex_apply_of_im_pos (hpath t ht)]
        simp
    have h2 : (fun t : ℝ => t ^ w) =O[atTop] fun t : ℝ => Real.exp (c / 2 * t) :=
      (isLittleO_pow_exp_pos_mul_atTop w (by positivity)).isBigO
    have h3 := h1.norm_left.mul h2.norm_left
    have h4 : (fun t => ‖F t‖) =ᶠ[atTop] fun t => ‖(G ∘ ofComplex) (u + Complex.I * t)‖ * ‖t ^ w‖ := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp [hF, norm_pow, abs_of_nonneg ht]
    have h5 : (fun t : ℝ => Real.exp (-c * (u.im + t)) * Real.exp (c / 2 * t)) =O[atTop]
        fun t : ℝ => Real.exp (-(c / 2) * t) := by
      refine (isBigO_const_mul_self (Real.exp (-c * u.im)) (fun t : ℝ => Real.exp (-(c / 2) * t)) atTop).congr_left ?_
      intro t
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    exact (h4.isBigO.trans (h3.trans h5))
  have hmeas : AEStronglyMeasurable F (volume.restrict (Ioi (0 : ℝ))) :=
    (hFc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  exact Integrable.mono' hnorm hmeas (Eventually.of_forall fun t => le_rfl)
theorem mdifferentiable_slash_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (γ : SL(2, ℤ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (⇑f ∣[k] γ) := by
  rw [ModularForm.SL_slash, ← CuspForm.coe_translate f γ]
  exact (CuspForm.translate f (Matrix.SpecialLinearGroup.toGL
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ))).holo'
theorem integrableOn_famF_an2 (N : ℕ) [NeZero N] (w : ℕ) (f : CuspForm (Gamma0 N) ((w : ℤ) + 2))
    (x : PVec N) (u : ℂ) (hu : 0 < u.im) :
    IntegrableOn (fun t : ℝ => famF N ((w : ℤ) + 2) f x (u + Complex.I * t) *
      (Complex.I * t) ^ w * Complex.I) (Ioi 0) := by
  obtain ⟨c, hc, hdec⟩ := slash_exp_decay_an2 N ((w : ℤ) + 2) f (liftSL N x)
  refine (integrableOn_ray_an2 _ (mdifferentiable_slash_an2 N _ f _) c hc hdec w u hu).congr_fun ?_
    measurableSet_Ioi
  intro t ht
  have him : 0 < (u + Complex.I * t).im := by
    have : (0 : ℝ) < t := ht
    simp; positivity
  simp only [Function.comp_apply, famF, dite_eq_left him, ofComplex_apply_of_im_pos him]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeSlash
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
open scoped MatrixGroups ModularForm
open UpperHalfPlane
theorem det_map_cast_an2 (M : Mat2) : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) := by
  simp [Matrix.det_fin_two]
open Classical in
def glM_an2 (M : Mat2) : GL (Fin 2) ℝ :=
  if h : M.det ≠ 0 then
    Matrix.GeneralLinearGroup.mkOfDetNeZero (M.map (Int.cast : ℤ → ℝ)) (by
      rw [det_map_cast_an2]
      exact_mod_cast h)
  else 1
theorem coe_glM_an2 (M : Mat2) (h : M.det ≠ 0) :
    (glM_an2 M : Matrix (Fin 2) (Fin 2) ℝ) = M.map (Int.cast : ℤ → ℝ) := by
  simp [glM_an2, h]
theorem det_glM_an2 (M : Mat2) (h : M.det ≠ 0) :
    ((Matrix.GeneralLinearGroup.det (glM_an2 M) : ℝˣ) : ℝ) = (M.det : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_glM_an2 M h, det_map_cast_an2]
theorem glM_an2_mul (A B : Mat2) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    glM_an2 (A * B) = glM_an2 A * glM_an2 B := by
  have hAB : (A * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hA hB
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, coe_glM_an2 _ hAB, coe_glM_an2 _ hA, coe_glM_an2 _ hB]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem glM_an2_sl (γ : SL(2, ℤ)) :
    glM_an2 (γ : Mat2) = Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) := by
  have h : (γ : Mat2).det ≠ 0 := by simp
  ext i j
  rw [coe_glM_an2 _ h]
  rfl
theorem denom_glM_an2 (M : Mat2) (h : M.det ≠ 0) (z : ℂ) :
    denom (glM_an2 M) z = jj M z := by
  simp [denom, jj, coe_glM_an2 M h]
theorem num_glM_an2 (M : Mat2) (h : M.det ≠ 0) (z : ℂ) :
    num (glM_an2 M) z = (M 0 0 : ℂ) * z + M 0 1 := by
  simp [num, coe_glM_an2 M h]
theorem coe_smul_glM_an2 (M : Mat2) (h : 0 < M.det) (τ : ℍ) :
    ((glM_an2 M • τ : ℍ) : ℂ) = mob M τ := by
  rw [coe_smul_of_det_pos (by rw [det_glM_an2 M h.ne']; exact_mod_cast h), denom_glM_an2 M h.ne',
    num_glM_an2 M h.ne']
  rfl
theorem slash_glM_an2 (k : ℤ) (g : ℍ → ℂ) (M : Mat2) (h : 0 < M.det) (τ : ℍ) :
    (g ∣[k] glM_an2 M) τ = g (glM_an2 M • τ) * (M.det : ℂ) ^ (k - 1) * jj M τ ^ (-k) := by
  have hd : (0 : ℝ) < M.det := by exact_mod_cast h
  have hσ : σ (glM_an2 M) = ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [σ, ite_eq_left (by rw [det_glM_an2 M h.ne']; exact hd)]
  rw [ModularForm.slash_apply, denom_glM_an2 M h.ne', det_glM_an2 M h.ne', abs_of_pos hd, hσ]
  simp
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeQExp
section
noncomputable section
namespace RamanujanPeterssonGeneral
open scoped MatrixGroups ModularForm
open CongruenceSubgroup UpperHalfPlane
theorem one_mem_strictPeriods_an2 (N : ℕ) :
    (1 : ℝ) ∈ ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  have hT : Matrix.SpecialLinearGroup.mapGL ℝ (slT_an2 1) =
      Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ) := by
    ext i j
    change (((slT_an2 1 : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℝ)) i j = _
    fin_cases i <;> fin_cases j <;> simp [slT_an2]
  rw [← hT]
  refine Subgroup.mem_map_of_mem _ ?_
  rw [Gamma0_mem]
  simp [slT_an2]
theorem hecke_qexp_eigen_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (p : ℕ)
    [Fact p.Prime] (c : ℂ) (he : IsHeckeEigenformAt f p c) (z : ℍ) :
    (1 / (p : ℂ)) * ∑ b ∈ Finset.range p,
        f (ofComplex (((1 : ℕ) * (z : ℂ) + (b : ℂ)) / (p : ℂ))) +
      (p : ℂ) ^ (k - 1) * f (ofComplex ((((p : ℕ) : ℂ) * (z : ℂ) + ((0 : ℕ) : ℂ)) / ((1 : ℕ) : ℂ))) =
      c * f z := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hF : ∀ w : ℍ, HasSum (fun n => (qExpansion 1 (⇑f)).coeff n *
      Function.Periodic.qParam 1 (w : ℂ) ^ n) (f w) :=
    fun w => ModularForm.hasSum_qExpansion f one_pos (one_mem_strictPeriods_an2 N) w
  have h1 := RamanujanPetersson.hasSum_hecke_piece (fun n => (qExpansion 1 (⇑f)).coeff n) (⇑f) hF
    1 p one_pos hp z
  have h2 := RamanujanPetersson.hasSum_hecke_piece (fun n => (qExpansion 1 (⇑f)).coeff n) (⇑f) hF
    p 1 hp one_pos z
  have h3 := (h1.mul_left (1 / (p : ℂ))).add (h2.mul_left ((p : ℂ) ^ (k - 1)))
  have h4 := (hF z).mul_left c
  have h5 : HasSum (fun n => c * ((qExpansion 1 (⇑f)).coeff n *
      Function.Periodic.qParam 1 (z : ℂ) ^ n)) ((1 / (p : ℂ)) * ∑ b ∈ Finset.range p,
        f (ofComplex (((1 : ℕ) * (z : ℂ) + (b : ℂ)) / (p : ℂ))) +
      (p : ℂ) ^ (k - 1) * ∑ b ∈ Finset.range 1,
        f (ofComplex ((((p : ℕ) : ℂ) * (z : ℂ) + (b : ℂ)) / ((1 : ℕ) : ℂ)))) := by
    refine Eq.mp (congrArg (fun F => HasSum F _) ?_) h3
    funext n
    have hn := he n
    simp only [coeff] at hn
    by_cases hpn : p ∣ n
    · simp only [hpn, ite_true, one_dvd, Nat.cast_one, one_mul, Nat.div_one] at hn ⊢
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [← mul_assoc, one_div, inv_mul_cancel₀ hp0, one_mul]
      linear_combination (Function.Periodic.qParam 1 (z : ℂ) ^ n) * hn
    · simp only [hpn, ite_false, one_dvd, ite_true, Nat.cast_one, one_mul, Nat.div_one] at hn ⊢
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [← mul_assoc, one_div, inv_mul_cancel₀ hp0, one_mul]
      linear_combination (Function.Periodic.qParam 1 (z : ℂ) ^ n) * hn
  have h6 := h5.unique h4
  simpa [Finset.sum_range_one] using h6.symm.symm
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeId
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
open scoped MatrixGroups ModularForm
open CongruenceSubgroup UpperHalfPlane
def idx_an2 (p : ℕ) : Finset (Σ _ : ℕ, ℕ) := p.divisors.sigma fun a => Finset.range (p / a)
theorem det_upM_an2 (p a b : ℕ) (ha : a ∣ p) : (upM_an2 a b (p / a)).det = p := by
  rw [upM_an2, Matrix.det_fin_two_of]
  have : a * (p / a) = p := Nat.mul_div_cancel' ha
  simp only [mul_zero, sub_zero]
  exact_mod_cast this
theorem upM_an2_10 (a b d : ℕ) : upM_an2 a b d 1 0 = 0 := rfl
theorem upM_an2_11 (a b d : ℕ) : upM_an2 a b d 1 1 = (d : ℤ) := rfl
theorem upM_an2_00 (a b d : ℕ) : upM_an2 a b d 0 0 = (a : ℤ) := rfl
theorem upM_an2_01 (a b d : ℕ) : upM_an2 a b d 0 1 = (b : ℤ) := rfl
theorem jj_upM_an2 (a b d : ℕ) (z : ℂ) : jj (upM_an2 a b d) z = (d : ℂ) := by
  simp only [jj, upM_an2_10, upM_an2_11, Int.cast_zero, zero_mul, zero_add, Int.cast_natCast]
theorem slash_upM_an2 (k : ℤ) (g : ℍ → ℂ) (p a b : ℕ) (ha : a ∣ p) (hp : 0 < p) (v : ℍ) :
    (g ∣[k] glM_an2 (upM_an2 a b (p / a))) v =
      g (glM_an2 (upM_an2 a b (p / a)) • v) * (p : ℂ) ^ (k - 1) * ((p / a : ℕ) : ℂ) ^ (-k) := by
  have hd := det_upM_an2 p a b ha
  rw [slash_glM_an2 k g _ (by rw [hd]; exact_mod_cast hp), hd, jj_upM_an2]
  simp
theorem glM_smul_eq_ofComplex_an2 (M : Mat2) (h : 0 < M.det) (τ : ℍ) :
    glM_an2 M • τ = ofComplex (mob M τ) := by
  apply UpperHalfPlane.ext
  rw [coe_smul_glM_an2 M h, ofComplex_apply_of_im_pos (mob_im h τ.im_pos)]
theorem hecke_slash_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (p : ℕ)
    [Fact p.Prime] (c : ℂ) (he : IsHeckeEigenformAt f p c) (v : ℍ) :
    ∑ i ∈ idx_an2 p, (⇑f ∣[k] glM_an2 (upM_an2 i.1 i.2 (p / i.1))) v = c * f v := by
  have hpp : p.Prime := Fact.out
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have H := hecke_qexp_eigen_an2 N k f p c he v
  have hdet : ∀ a, a ∣ p → ∀ b, 0 < (upM_an2 a b (p / a)).det := fun a ha b => by
    rw [det_upM_an2 p a b ha]; exact_mod_cast hpp.pos
  have hterm : ∀ a b, a ∣ p → (⇑f ∣[k] glM_an2 (upM_an2 a b (p / a))) v =
      f (ofComplex (((a : ℕ) * (v : ℂ) + (b : ℂ)) / ((p / a : ℕ) : ℂ))) * (p : ℂ) ^ (k - 1) *
        ((p / a : ℕ) : ℂ) ^ (-k) := by
    intro a b ha
    rw [slash_upM_an2 k _ p a b ha hpp.pos, glM_smul_eq_ofComplex_an2 _ (hdet a ha b)]
    simp only [mob, jj_upM_an2, upM_an2_00, upM_an2_01, Int.cast_natCast]
  have h1 : ∀ b : ℕ, (⇑f ∣[k] glM_an2 (upM_an2 1 b p)) v =
      f (ofComplex ((((1 : ℕ) : ℂ) * (v : ℂ) + (b : ℂ)) / (p : ℂ))) * (p : ℂ) ^ (k - 1) *
        (p : ℂ) ^ (-k) := by
    intro b
    have := hterm 1 b (one_dvd p)
    rwa [Nat.div_one] at this
  have h2 : (⇑f ∣[k] glM_an2 (upM_an2 p 0 1)) v =
      f (ofComplex (((p : ℂ) * (v : ℂ) + ((0 : ℕ) : ℂ)) / ((1 : ℕ) : ℂ))) * (p : ℂ) ^ (k - 1) *
        ((1 : ℕ) : ℂ) ^ (-k) := by
    have := hterm p 0 dvd_rfl
    rwa [Nat.div_self hpp.pos] at this
  have hq : (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-k) = 1 / p := by
    rw [← zpow_add₀ hp0]
    have : (k - 1) + -k = -1 := by ring
    rw [this]; simp
  unfold idx_an2
  rw [Finset.sum_sigma, hpp.divisors, Finset.sum_pair hpp.one_lt.ne]
  simp only [Nat.div_one, Nat.div_self hpp.pos, Finset.range_one, Finset.sum_singleton]
  rw [← H, Finset.sum_congr rfl (fun b _ => h1 b), h2]
  have e : ∀ b : ℕ, f (ofComplex ((((1 : ℕ) : ℂ) * (v : ℂ) + (b : ℂ)) / (p : ℂ))) *
      (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-k) =
      1 / (p : ℂ) * f (ofComplex ((((1 : ℕ) : ℂ) * (v : ℂ) + (b : ℂ)) / (p : ℂ))) := by
    intro b; rw [mul_assoc, hq]; ring
  rw [Finset.sum_congr rfl (fun b _ => e b), ← Finset.mul_sum]
  simp only [Nat.cast_one, one_zpow, mul_one]
  ring
theorem slash_term_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k)
    (γx γy σ : SL(2, ℤ)) (hσ : σ ∈ Gamma0 N) (M M' : Mat2) (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (h : (γx : Mat2) * M = (σ : Mat2) * M' * (γy : Mat2)) :
    ((⇑f ∣[k] γx) ∣[k] glM_an2 M) = ((⇑f ∣[k] glM_an2 M') ∣[k] γy) := by
  have hdet : ∀ g : SL(2, ℤ), (g : Mat2).det ≠ 0 := fun g => by simp
  have hσ' : ⇑f ∣[k] glM_an2 (σ : Mat2) = ⇑f := by
    rw [glM_an2_sl]
    exact SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hσ)
  rw [ModularForm.SL_slash f, ModularForm.SL_slash, ← glM_an2_sl, ← glM_an2_sl,
    ← SlashAction.slash_mul, ← glM_an2_mul _ _ (hdet _) hM, h, glM_an2_mul _ _ (by
      rw [Matrix.det_mul]; exact mul_ne_zero (hdet _) hM') (hdet _), glM_an2_mul _ _ (hdet _) hM',
    SlashAction.slash_mul, SlashAction.slash_mul, hσ']
theorem mem_idx_an2 (p a b : ℕ) (hp : 0 < p) : (⟨a, b⟩ : Σ _ : ℕ, ℕ) ∈ idx_an2 p ↔ a ∣ p ∧ b < p / a := by
  simp [idx_an2, Nat.mem_divisors, hp.ne']
theorem sum_slash_coset_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) (c : ℂ) (he : IsHeckeEigenformAt f p c) (y : PVec N)
    (hy : addOrderOf y = N) (x : (Σ _ : ℕ, ℕ) → PVec N)
    (hx : ∀ i ∈ idx_an2 p, addOrderOf (x i) = N ∧
      rowAct N (x i) (upM_an2 i.1 i.2 (p / i.1)) = y) (τ : ℍ) :
    ∑ i ∈ idx_an2 p,
      ((⇑f ∣[k] liftSL N (x i)) ∣[k] glM_an2 (upM_an2 i.1 i.2 (p / i.1))) τ =
      c * (⇑f ∣[k] liftSL N y) τ := by
  have hpp : p.Prime := Fact.out
  have hmem : ∀ i ∈ idx_an2 p, i.1 ∣ p ∧ i.2 < p / i.1 := fun i hi => by
    obtain ⟨a, b⟩ := i
    exact (mem_idx_an2 p a b hpp.pos).1 hi
  have hex : ∀ i ∈ idx_an2 p, ∃ (σ : SL(2, ℤ)) (j : Σ _ : ℕ, ℕ), σ ∈ Gamma0 N ∧ j ∈ idx_an2 p ∧
      ((liftSL N (x i) : SL(2, ℤ)) : Mat2) * upM_an2 i.1 i.2 (p / i.1) =
        (σ : Mat2) * upM_an2 j.1 j.2 (p / j.1) * ((liftSL N y : SL(2, ℤ)) : Mat2) := by
    intro i hi
    obtain ⟨σ0, a', b', hσ, ha', hb', h⟩ := exists_coset_an2 N p hpN y (x i) hy (hx i hi).1 i.1 i.2
      (hmem i hi).1 (hmem i hi).2 (hx i hi).2
    exact ⟨σ0, ⟨a', b'⟩, hσ, (mem_idx_an2 p a' b' hpp.pos).2 ⟨ha', hb'⟩, h⟩
  choose! σ ψ hσ hψ hh using hex
  have hdet : ∀ a b, a ∣ p → (upM_an2 a b (p / a)).det ≠ 0 := fun a b ha => by
    rw [det_upM_an2 p a b ha]; exact_mod_cast hpp.ne_zero
  have step1 : ∀ i ∈ idx_an2 p,
      ((⇑f ∣[k] liftSL N (x i)) ∣[k] glM_an2 (upM_an2 i.1 i.2 (p / i.1))) τ =
      ((⇑f ∣[k] glM_an2 (upM_an2 (ψ i).1 (ψ i).2 (p / (ψ i).1))) ∣[k] liftSL N y) τ := by
    intro i hi
    have hj := hmem (ψ i) (hψ i hi)
    rw [slash_term_an2 N k f _ _ (σ i) (hσ i hi) _ _ (hdet _ _ (hmem i hi).1) (hdet _ _ hj.1)
      (hh i hi)]
  rw [Finset.sum_congr rfl step1]
  have hinj : Set.InjOn ψ (idx_an2 p) := by
    intro i hi j hj hij
    have hi' := hmem i hi
    have hj' := hmem j hj
    have := coset_inj_an2 N p (x i) (x j) y i.1 i.2 j.1 j.2 (ψ i).1 (ψ i).2 hi'.1 hi'.2 hj'.1 hj'.2
      hpp.pos (σ i) (σ j) (hh i hi) (by rw [hij]; exact hh j hj)
    obtain ⟨a, b⟩ := i
    obtain ⟨a₂, b₂⟩ := j
    simp only at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  have himg : (idx_an2 p).image ψ = idx_an2 p :=
    Finset.eq_of_subset_of_card_le (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact hψ i hi) (by rw [Finset.card_image_of_injOn hinj])
  rw [← Finset.sum_image (f := fun j : Σ _ : ℕ, ℕ =>
      ((⇑f ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1))) ∣[k] liftSL N y) τ) hinj, himg]
  have hsum : ∑ j ∈ idx_an2 p, ((⇑f ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1))) ∣[k] liftSL N y) τ =
      ((∑ j ∈ idx_an2 p, (⇑f ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1)))) ∣[k] liftSL N y) τ := by
    rw [SlashAction.sum_slash]
    simp [Finset.sum_apply]
  rw [hsum]
  have hfun : (∑ j ∈ idx_an2 p, (⇑f ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1)))) = c • ⇑f := by
    funext v
    rw [Finset.sum_apply, hecke_slash_an2 N k f p c he v]
    rfl
  rw [hfun, ModularForm.SL_slash, ModularForm.SL_slash, ModularForm.smul_slash]
  have hσ : UpperHalfPlane.σ (Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (liftSL N y))) =
      ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left]
    simp
  rw [hσ]
  rfl
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeAlg
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
open scoped MatrixGroups
theorem algActF_eq_sum_of_subset_an2 (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg)
    (Ψ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) (s : Finset Mat2) (hs : ξ.coeff.support ⊆ s) :
    algActF N w ξ Ψ y z = ∑ M ∈ s, (ξ.coeff M : ℂ) * actF N w M Ψ y z := by
  unfold algActF
  refine Finset.sum_subset hs fun M _ hM => ?_
  rw [Finsupp.notMem_support_iff.mp hM]
  simp
theorem algActF_add_an2 (N : ℕ) [NeZero N] (w : ℕ) (ξ etaVar : HeckeAlg) (Ψ : PVec N → ℂ → ℂ)
    (y : PVec N) (z : ℂ) :
    algActF N w (ξ + etaVar) Ψ y z = algActF N w ξ Ψ y z + algActF N w etaVar Ψ y z := by
  classical
  have hs : (ξ + etaVar).coeff.support ⊆ ξ.coeff.support ∪ etaVar.coeff.support := by
    rw [MonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [algActF_eq_sum_of_subset_an2 _ _ _ _ _ _ _ hs,
    algActF_eq_sum_of_subset_an2 N w ξ Ψ y z (ξ.coeff.support ∪ etaVar.coeff.support)
      Finset.subset_union_left,
    algActF_eq_sum_of_subset_an2 N w etaVar Ψ y z (ξ.coeff.support ∪ etaVar.coeff.support)
      Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_add]
  simp [add_mul]
theorem algActF_zero_an2 (N : ℕ) [NeZero N] (w : ℕ) (Ψ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) :
    algActF N w 0 Ψ y z = 0 := by
  simp [algActF]
theorem algActF_hk_an2 (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (Ψ : PVec N → ℂ → ℂ) (y : PVec N)
    (z : ℂ) : algActF N w (hk M) Ψ y z = actF N w M Ψ y z := by
  have : hk M = MonoidAlgebra.single M (1 : ℚ) := by
    simp [hk, MonoidAlgebra.of_apply]
  rw [this]
  unfold algActF
  rw [MonoidAlgebra.coeff_single]
  rw [Finsupp.support_single_ne_zero _ one_ne_zero]
  simp
theorem algActF_sum_hk_an2 {ι : Type*} (N : ℕ) [NeZero N] (w : ℕ) (s : Finset ι) (g : ι → Mat2)
    (Ψ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) :
    algActF N w (∑ i ∈ s, hk (g i)) Ψ y z = ∑ i ∈ s, actF N w (g i) Ψ y z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [algActF_zero_an2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, algActF_add_an2, ih, algActF_hk_an2]
theorem exists_unique_row_an2 (N : ℕ) [NeZero N] (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod N))
    (y : PVec N) :
    ∃ x : PVec N, rowAct N x M = y ∧ ∀ x' : PVec N, rowAct N x' M = y → x' = x := by
  have hdet : IsUnit (matN N M).det := by
    have : (matN N M).det = ((M.det : ℤ) : ZMod N) := by
      simp only [matN]
      have := (Int.castRingHom (ZMod N)).map_det M
      simpa [RingHom.mapMatrix_apply] using this.symm
    rw [this]; exact hM
  refine ⟨Matrix.vecMul y (matN N M)⁻¹, ?_, ?_⟩
  · simp only [rowAct, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
  · intro x' hx'
    simp only [rowAct] at hx'
    rw [← hx', Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
theorem addOrderOf_of_rowAct_an2 (N : ℕ) [NeZero N] (M : Mat2) (x y : PVec N)
    (hy : addOrderOf y = N) (hxy : rowAct N x M = y) : addOrderOf x = N := by
  let f : PVec N →+ PVec N :=
    { toFun := fun x => rowAct N x M
      map_zero' := by simp [rowAct]
      map_add' := fun a b => by simp [rowAct, Matrix.add_vecMul] }
  have h1 : addOrderOf x ∣ N := by
    refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    funext i
    simp
  have h2 : N ∣ addOrderOf x := by
    have e : f x = y := hxy
    have : addOrderOf (f x) ∣ addOrderOf x :=
      addOrderOf_dvd_of_nsmul_eq_zero (by rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero])
    rw [e, hy] at this
    exact this
  exact Nat.dvd_antisymm h1 h2
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeChange
section
noncomputable section
namespace RamanujanPeterssonGeneral
open MeasureTheory Set
theorem eich_comp_upper_an2 (w : ℕ) (g : ℂ → ℂ) (a d : ℕ) (b : ℤ) (ha : 0 < a) (hd : 0 < d) (z : ℂ) :
    (d : ℂ) ^ w * eich w g (((a : ℂ) * z + b) / d) =
      ((a : ℂ) ^ (w + 1) / d) * eich w (fun σ => g (((a : ℂ) * σ + b) / d)) z := by
  have hr : (0 : ℝ) < (a : ℝ) / d := by positivity
  set r : ℝ := (a : ℝ) / d with hrdef
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hrC : (r : ℂ) = (a : ℂ) / d := by simp [hrdef]
  set φ : ℝ → ℂ := fun s => g (((a : ℂ) * z + b) / d + Complex.I * s) * (Complex.I * s) ^ w *
    Complex.I with hφ
  have h1 : eich w g (((a : ℂ) * z + b) / d) = ∫ s in Ioi (0 : ℝ), φ s := rfl
  have h2 := integral_comp_mul_left_Ioi φ 0 hr
  rw [mul_zero] at h2
  rw [h1, ← smul_inv_smul₀ hr.ne' (∫ s in Ioi (0 : ℝ), φ s), ← h2]
  simp only [eich]
  rw [Complex.real_smul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [hφ]
  have harg : ((a : ℂ) * z + b) / d + Complex.I * ((r * t : ℝ) : ℂ) =
      ((a : ℂ) * (z + Complex.I * t) + b) / d := by
    push_cast; rw [hrC]; field_simp; ring
  rw [harg]
  push_cast
  rw [hrC]
  field_simp
  rw [show (a : ℂ) * Complex.I * t / d = ((a : ℂ) / d) * (Complex.I * t) by ring, mul_pow, div_pow]
  field_simp
  ring
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeEich
section
noncomputable section
namespace RamanujanPeterssonGeneral
open MeasureTheory Set
open scoped MatrixGroups ModularForm
open CongruenceSubgroup
theorem eich_sum_an2 {ι : Type*} (w : ℕ) (s : Finset ι) (c : ι → ℂ) (g : ι → ℂ → ℂ) (z : ℂ)
    (hg : ∀ i ∈ s, IntegrableOn (fun t : ℝ => g i (z + Complex.I * t) * (Complex.I * t) ^ w *
      Complex.I) (Ioi 0)) :
    eich w (fun σ => ∑ i ∈ s, c i * g i σ) z = ∑ i ∈ s, c i * eich w (g i) z := by
  unfold eich
  have : ∀ t : ℝ, (∑ i ∈ s, c i * g i (z + Complex.I * t)) * (Complex.I * t) ^ w * Complex.I =
      ∑ i ∈ s, c i * (g i (z + Complex.I * t) * (Complex.I * t) ^ w * Complex.I) := by
    intro t
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [this]
  rw [integral_finsetSum _ (fun i hi => (hg i hi).const_mul (c i))]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
theorem eich_congr_an2 (w : ℕ) (g h : ℂ → ℂ) (z : ℂ) (hz : 0 < z.im)
    (hgh : ∀ σ : ℂ, 0 < σ.im → g σ = h σ) : eich w g z = eich w h z := by
  unfold eich
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have : (0 : ℝ) < t := ht
  have him : 0 < (z + Complex.I * t).im := by simp; positivity
  simp only [hgh _ him]
theorem eich_const_mul_an2 (w : ℕ) (g : ℂ → ℂ) (c z : ℂ) :
    eich w (fun σ => c * g σ) z = c * eich w g z := by
  unfold eich
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp only; ring)
theorem integrableOn_famF_scaled_an2 (N : ℕ) [NeZero N] (w : ℕ)
    (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (x : PVec N) (a d b : ℕ) (ha : 0 < a) (hd : 0 < d)
    (z : ℂ) (hz : 0 < z.im) :
    IntegrableOn (fun t : ℝ => famF N ((w : ℤ) + 2) f x (((a : ℂ) * (z + Complex.I * t) + b) / d) *
      (Complex.I * t) ^ w * Complex.I) (Ioi 0) := by
  have hr : (0 : ℝ) < (a : ℝ) / d := by positivity
  set r : ℝ := (a : ℝ) / d with hrdef
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hu : 0 < (((a : ℂ) * z + b) / d).im := by
    rw [Complex.div_natCast_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    positivity
  have h1 := integrableOn_famF_an2 N w f x (((a : ℂ) * z + b) / d) hu
  have h2 := (integrableOn_Ioi_comp_mul_left_iff _ 0 hr).2 (by simpa using h1)
  have h3 : IntegrableOn (fun t : ℝ => ((r : ℂ) ^ w)⁻¹ *
      (famF N ((w : ℤ) + 2) f x (((a : ℂ) * z + b) / d + Complex.I * ((r * t : ℝ) : ℂ)) *
        (Complex.I * ((r * t : ℝ) : ℂ)) ^ w * Complex.I)) (Ioi 0) := Integrable.const_mul h2 _
  refine IntegrableOn.congr_fun h3 (fun t ht => ?_) measurableSet_Ioi
  have hrC : (r : ℂ) = (a : ℂ) / d := by simp [hrdef]
  have harg : ((a : ℂ) * z + b) / d + Complex.I * ((r * t : ℝ) : ℂ) =
      ((a : ℂ) * (z + Complex.I * t) + b) / d := by
    push_cast; rw [hrC]; field_simp; ring
  rw [harg]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  rw [mul_pow]
  field_simp
  simp only [mul_pow]
  ring
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.Hecke
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset CongruenceSubgroup
open scoped MatrixGroups ModularForm
open UpperHalfPlane
theorem famF_eq_an2 (N : ℕ) (k : ℤ) (f : CuspForm (Gamma0 N) k) (x : PVec N) (u : ℂ)
    (hu : 0 < u.im) : famF N k f x u = (⇑f ∣[k] liftSL N x) ⟨u, hu⟩ := by
  simp [famF, hu]
theorem pointwise_an2 (N : ℕ) [NeZero N] (w : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (c : ℂ) (he : IsHeckeEigenformAt f p c)
    (y : PVec N) (hy : addOrderOf y = N) (x : (Σ _ : ℕ, ℕ) → PVec N)
    (hx : ∀ i ∈ idx_an2 p, addOrderOf (x i) = N ∧
      rowAct N (x i) (upM_an2 i.1 i.2 (p / i.1)) = y) (σ : ℂ) (hσ : 0 < σ.im) :
    ∑ i ∈ idx_an2 p, ((i.1 : ℂ) ^ (w + 1) / ((p / i.1 : ℕ) : ℂ)) *
      famF N ((w : ℤ) + 2) f (x i) (((i.1 : ℂ) * σ + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ)) =
      c * famF N ((w : ℤ) + 2) f y σ := by
  have hpp : p.Prime := Fact.out
  have key := sum_slash_coset_an2 N ((w : ℤ) + 2) f p hpN c he y hy x hx ⟨σ, hσ⟩
  rw [famF_eq_an2 N _ f y σ hσ, ← key]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨a, b⟩ := i
  obtain ⟨ha, hb⟩ := (mem_idx_an2 p a b hpp.pos).1 hi
  have hdet := det_upM_an2 p a b ha
  have hdpos : 0 < p / a :=
    Nat.div_pos (Nat.le_of_dvd hpp.pos ha) (Nat.pos_of_dvd_of_pos ha hpp.pos)
  have hMpos : 0 < (upM_an2 a b (p / a)).det := by rw [hdet]; exact_mod_cast hpp.pos
  rw [slash_glM_an2 _ _ _ hMpos, hdet, jj_upM_an2]
  have hmob : ((glM_an2 (upM_an2 a b (p / a)) • (⟨σ, hσ⟩ : ℍ) : ℍ) : ℂ) =
      ((a : ℂ) * σ + (b : ℂ)) / ((p / a : ℕ) : ℂ) := by
    rw [coe_smul_glM_an2 _ hMpos]
    simp only [mob, jj_upM_an2, upM_an2_00, upM_an2_01, Int.cast_natCast]
  have him : 0 < (((a : ℂ) * σ + (b : ℂ)) / ((p / a : ℕ) : ℂ)).im := by
    rw [← hmob]; exact UpperHalfPlane.im_pos _
  rw [famF_eq_an2 N _ f _ _ him]
  have e : (⟨((a : ℂ) * σ + (b : ℂ)) / ((p / a : ℕ) : ℂ), him⟩ : ℍ) =
      glM_an2 (upM_an2 a b (p / a)) • (⟨σ, hσ⟩ : ℍ) := UpperHalfPlane.ext hmob.symm
  rw [e]
  have hd0 : (((p / a : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hpa : (p : ℂ) = (a : ℂ) * ((p / a : ℕ) : ℂ) := by
    have : a * (p / a) = p := Nat.mul_div_cancel' ha
    exact_mod_cast this.symm
  have hk : ((w : ℤ) + 2 - 1) = ((w + 1 : ℕ) : ℤ) := by push_cast; ring
  have hk2 : -((w : ℤ) + 2) = -((w + 2 : ℕ) : ℤ) := by push_cast; ring
  dsimp only
  simp only [Int.cast_natCast]
  rw [hk, hk2, zpow_natCast, zpow_neg, zpow_natCast, hpa]
  push_cast
  field_simp
  ring
theorem algActF_heckeInfty_eichFam (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w : ℕ) (hw : Even w)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (c : ℂ)
    (he : IsHeckeEigenformAt f p c) (y : PVec N) (hy : addOrderOf y = N) (z : ℂ) (hz : 0 < z.im) :
    algActF N w (heckeInfty p) (eichFam N w f) y z = c * eichFam N w f y z := by
  have hpp : p.Prime := Fact.out
  have hheckeInfty : heckeInfty p =
      ∑ i ∈ idx_an2 p, hk (upM_an2 i.1 i.2 (p / i.1)) := by
    unfold heckeInfty idx_an2
    rw [Finset.sum_sigma]
    rfl
  rw [hheckeInfty, algActF_sum_hk_an2]
  have hmem : ∀ i ∈ idx_an2 p, i.1 ∣ p ∧ i.2 < p / i.1 := fun i hi => by
    obtain ⟨a, b⟩ := i
    exact (mem_idx_an2 p a b hpp.pos).1 hi
  have hunit : IsUnit ((p : ℤ) : ZMod N) := by
    rw [Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime p N).2 ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpN)
  have hex : ∀ i ∈ idx_an2 p, ∃ x : PVec N, rowAct N x (upM_an2 i.1 i.2 (p / i.1)) = y ∧
      ∀ x' : PVec N, rowAct N x' (upM_an2 i.1 i.2 (p / i.1)) = y → x' = x := fun i hi =>
    exists_unique_row_an2 N _ (by rw [det_upM_an2 p _ _ (hmem i hi).1]; exact hunit) y
  choose! x hxr hxu using hex
  have hx : ∀ i ∈ idx_an2 p, addOrderOf (x i) = N ∧
      rowAct N (x i) (upM_an2 i.1 i.2 (p / i.1)) = y := fun i hi =>
    ⟨addOrderOf_of_rowAct_an2 N _ (x i) y hy (hxr i hi), hxr i hi⟩
  have hact : ∀ i ∈ idx_an2 p, actF N w (upM_an2 i.1 i.2 (p / i.1)) (eichFam N w f) y z =
      ((i.1 : ℂ) ^ (w + 1) / ((p / i.1 : ℕ) : ℂ)) *
        eich w (fun σ => famF N ((w : ℤ) + 2) f (x i)
          (((i.1 : ℂ) * σ + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ))) z := by
    intro i hi
    obtain ⟨ha, hb⟩ := hmem i hi
    have hfilt : Finset.univ.filter (fun x' : PVec N =>
        rowAct N x' (upM_an2 i.1 i.2 (p / i.1)) = y) = {x i} := by
      ext x'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hxu i hi x', fun h => h ▸ hxr i hi⟩
    unfold actF
    rw [hfilt, Finset.sum_singleton, jj_upM_an2]
    simp only [eichFam, mob, jj_upM_an2, upM_an2_00, upM_an2_01, Int.cast_natCast]
    have := eich_comp_upper_an2 w (famF N ((w : ℤ) + 2) f (x i)) i.1 (p / i.1) (i.2 : ℤ)
      (Nat.pos_of_dvd_of_pos ha hpp.pos)
      (Nat.div_pos (Nat.le_of_dvd hpp.pos ha) (Nat.pos_of_dvd_of_pos ha hpp.pos)) z
    simpa using this
  rw [Finset.sum_congr rfl hact]
  have hint : ∀ i ∈ idx_an2 p, MeasureTheory.IntegrableOn (fun t : ℝ => famF N ((w : ℤ) + 2) f (x i)
      (((i.1 : ℂ) * (z + Complex.I * t) + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ)) *
      (Complex.I * t) ^ w * Complex.I) (Set.Ioi 0) := fun i hi => by
    obtain ⟨ha, hb⟩ := hmem i hi
    exact integrableOn_famF_scaled_an2 N w f (x i) i.1 (p / i.1) i.2
      (Nat.pos_of_dvd_of_pos ha hpp.pos)
      (Nat.div_pos (Nat.le_of_dvd hpp.pos ha) (Nat.pos_of_dvd_of_pos ha hpp.pos)) z hz
  rw [← eich_sum_an2 w (idx_an2 p) (fun i => (i.1 : ℂ) ^ (w + 1) / ((p / i.1 : ℕ) : ℂ))
    (fun i σ => famF N ((w : ℤ) + 2) f (x i)
      (((i.1 : ℂ) * σ + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ))) z hint]
  rw [eich_congr_an2 w _ (fun σ => c * famF N ((w : ℤ) + 2) f y σ) z hz
    (fun σ hσ => pointwise_an2 N w p hpN f c he y hy x hx σ hσ), eich_const_mul_an2]
  rfl
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.EichlerGamma1HeckeWeighted
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset CongruenceSubgroup UpperHalfPlane
open RamanujanPeterssonGeneral
open RamanujanPeterssonGeneral.An4 MeasureTheory Set
open scoped MatrixGroups ModularForm
theorem one_mem_strictPeriods_gamma1 (N : ℕ) :
    (1 : ℝ) ∈ ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  have hT : Matrix.SpecialLinearGroup.mapGL ℝ (slT_an2 1) =
      Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ) := by
    ext i j
    change (((slT_an2 1 : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℝ)) i j = _
    fin_cases i <;> fin_cases j <;> simp [slT_an2]
  rw [← hT]
  refine Subgroup.mem_map_of_mem _ ?_
  rw [Gamma1_mem]
  simp [slT_an2]
private theorem chi_p_ne_zero {N p : ℕ} [NeZero N] [Fact p.Prime]
    (hpN : ¬ p ∣ N) (χ : DirichletCharacter ℂ N) : χ p ≠ 0 := by
  have hu : IsUnit ((p : ℕ) : ZMod N) :=
    (ZMod.isUnit_iff_coprime p N).2
      ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hpN)
  exact (hu.map χ).ne_zero
theorem hecke_qexp_eigen_gamma1_weighted (N : ℕ) [NeZero N] (k : ℤ)
    {χ : DirichletCharacter ℂ N} (f : NebentypusCuspForm N k χ)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (c : ℂ)
    (he : IsHeckeEigenformAtχ f p c) (z : ℍ) :
    ((χ p)⁻¹ * ((1 / (p : ℂ)) * ∑ b ∈ Finset.range p,
        f.toCuspForm (ofComplex (((1 : ℕ) * (z : ℂ) + (b : ℂ)) / (p : ℂ))))) +
      (p : ℂ) ^ (k - 1) *
        f.toCuspForm (ofComplex ((((p : ℕ) : ℂ) * (z : ℂ) + ((0 : ℕ) : ℂ)) /
          ((1 : ℕ) : ℂ))) =
      (χ p)⁻¹ * c * f.toCuspForm z := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hχ : χ p ≠ 0 := chi_p_ne_zero hpN χ
  have hF : ∀ w : ℍ, HasSum (fun n => (qExpansion 1 (⇑f.toCuspForm)).coeff n *
      Function.Periodic.qParam 1 (w : ℂ) ^ n) (f.toCuspForm w) :=
    fun w => ModularForm.hasSum_qExpansion f.toCuspForm one_pos
      (one_mem_strictPeriods_gamma1 N) w
  have h1 := RamanujanPetersson.hasSum_hecke_piece
    (fun n => (qExpansion 1 (⇑f.toCuspForm)).coeff n) (⇑f.toCuspForm) hF
    1 p one_pos hp z
  have h2 := RamanujanPetersson.hasSum_hecke_piece
    (fun n => (qExpansion 1 (⇑f.toCuspForm)).coeff n) (⇑f.toCuspForm) hF
    p 1 hp one_pos z
  have h3 := (h1.mul_left ((χ p)⁻¹ * (1 / (p : ℂ)))).add
    (h2.mul_left ((p : ℂ) ^ (k - 1)))
  have h4 := (hF z).mul_left ((χ p)⁻¹ * c)
  have h3' := h3
  simp only [mul_assoc] at h3'
  have h5 : HasSum (fun n => ((χ p)⁻¹ * c) *
      ((qExpansion 1 (⇑f.toCuspForm)).coeff n *
        Function.Periodic.qParam 1 (z : ℂ) ^ n))
      ((χ p)⁻¹ * ((1 / (p : ℂ)) * ∑ b ∈ Finset.range p,
          f.toCuspForm (ofComplex (((1 : ℕ) * (z : ℂ) + (b : ℂ)) / (p : ℂ)))) +
        (p : ℂ) ^ (k - 1) * ∑ b ∈ Finset.range 1,
          f.toCuspForm (ofComplex ((((p : ℕ) : ℂ) * (z : ℂ) + (b : ℂ)) /
            ((1 : ℕ) : ℂ)))) := by
    refine Eq.mp (congrArg (fun F => HasSum F _) ?_) h3'
    funext n
    have hn := he n
    simp only [coeffχ, RamanujanPeterssonNebentypus.coeff] at hn
    by_cases hpn : p ∣ n
    · simp only [hpn, ite_true, one_dvd, Nat.cast_one, one_mul, Nat.div_one] at hn ⊢
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [← mul_assoc, one_div, inv_mul_cancel₀ hp0, one_mul]
      field_simp [hχ]
      linear_combination (Function.Periodic.qParam 1 (z : ℂ) ^ n) * hn
    · simp only [hpn, ite_false, one_dvd, ite_true, Nat.cast_one, one_mul, Nat.div_one] at hn ⊢
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [← mul_assoc, one_div, inv_mul_cancel₀ hp0, one_mul]
      field_simp [hχ]
      linear_combination (Function.Periodic.qParam 1 (z : ℂ) ^ n) * hn
  have h6 := h5.unique h4
  simpa [Finset.sum_range_one] using h6
theorem chi_lowerRight_eq_inv {N : ℕ} (χ : DirichletCharacter ℂ N)
    (σ : SL(2, ℤ)) (d : ℕ)
    (h : (((σ 1 1 : ℤ) : ZMod N) * (d : ZMod N) = 1)) :
    χ (((σ 1 1 : ℤ) : ZMod N)) = (χ (d : ZMod N))⁻¹ := by
  have hm := congrArg χ h
  simp only [map_mul, map_one] at hm
  exact eq_inv_of_mul_eq_one_left hm
theorem slash_term_gamma1_weighted (N : ℕ) [NeZero N] (k : ℤ)
    {χ : DirichletCharacter ℂ N} (f : NebentypusCuspForm N k χ)
    (γx γy σ : SL(2, ℤ)) (hσ : σ ∈ Gamma0 N)
    (M M' : Mat2) (hM : M.det ≠ 0) (hM' : 0 < M'.det)
    (h : (γx : Mat2) * M = (σ : Mat2) * M' * (γy : Mat2)) :
    ((⇑f.toCuspForm ∣[k] γx) ∣[k] glM_an2 M) =
      χ (((σ 1 1 : ℤ) : ZMod N)) •
        ((⇑f.toCuspForm ∣[k] glM_an2 M') ∣[k] γy) := by
  have hdet : ∀ g : SL(2, ℤ), (g : Mat2).det ≠ 0 := fun g => by simp
  have hσ' : ⇑f.toCuspForm ∣[k] glM_an2 (σ : Mat2) =
      χ (((σ 1 1 : ℤ) : ZMod N)) • ⇑f.toCuspForm := by
    rw [glM_an2_sl]
    exact f.nebentypus σ hσ
  have hscalar : UpperHalfPlane.σ (glM_an2 M') =
      ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left]
    rw [det_glM_an2 M' hM'.ne']
    exact_mod_cast hM'
  rw [ModularForm.SL_slash f.toCuspForm, ModularForm.SL_slash,
    ← glM_an2_sl, ← glM_an2_sl,
    ← SlashAction.slash_mul, ← glM_an2_mul _ _ (hdet _) hM, h,
    glM_an2_mul _ _ (by rw [Matrix.det_mul]; exact mul_ne_zero (hdet _) hM'.ne') (hdet _),
    glM_an2_mul _ _ (hdet _) hM'.ne', SlashAction.slash_mul,
    SlashAction.slash_mul, hσ', ModularForm.smul_slash, hscalar]
  have hscalarY : UpperHalfPlane.σ (glM_an2 (γy : Mat2)) =
      ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left]
    rw [det_glM_an2 (γy : Mat2) (hdet γy)]
    simp
  rw [ModularForm.smul_slash, hscalarY]
  rfl
theorem sum_slash_coset_gamma1_weighted (N : ℕ) [NeZero N] (k : ℤ)
    {χ : DirichletCharacter ℂ N} (f : NebentypusCuspForm N k χ)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (c : ℂ)
    (he : IsHeckeEigenformAtχ f p c) (y : PVec N)
    (hy : addOrderOf y = N) (x : (Σ _ : ℕ, ℕ) → PVec N)
    (hx : ∀ i ∈ idx_an2 p, addOrderOf (x i) = N ∧
      rowAct N (x i) (upM_an2 i.1 i.2 (p / i.1)) = y) (τ : ℍ) :
    ∑ i ∈ idx_an2 p,
      ((⇑f.toCuspForm ∣[k] liftSL N (x i)) ∣[k]
        glM_an2 (upM_an2 i.1 i.2 (p / i.1))) τ =
      (χ p)⁻¹ * c * (⇑f.toCuspForm ∣[k] liftSL N y) τ := by
  have hpp : p.Prime := Fact.out
  have hmem : ∀ i ∈ idx_an2 p, i.1 ∣ p ∧ i.2 < p / i.1 := fun i hi => by
    obtain ⟨a, b⟩ := i
    exact (mem_idx_an2 p a b hpp.pos).1 hi
  have hex : ∀ i ∈ idx_an2 p,
      ∃ (σ : SL(2, ℤ)) (j : Σ _ : ℕ, ℕ),
        σ ∈ Gamma0 N ∧ j ∈ idx_an2 p ∧
        ((liftSL N (x i) : SL(2, ℤ)) : Mat2) * upM_an2 i.1 i.2 (p / i.1) =
          (σ : Mat2) * upM_an2 j.1 j.2 (p / j.1) *
            ((liftSL N y : SL(2, ℤ)) : Mat2) ∧
        (((σ 1 1 : ℤ) : ZMod N) * ((p / j.1 : ℕ) : ZMod N) = 1) := by
    intro i hi
    obtain ⟨σ0, a', b', hσ, ha', hb', h, hd⟩ :=
      exists_coset_an2_with_lowerRight N p hpN y (x i) hy (hx i hi).1
        i.1 i.2 (hmem i hi).1 (hmem i hi).2 (hx i hi).2
    exact ⟨σ0, ⟨a', b'⟩, hσ,
      (mem_idx_an2 p a' b' hpp.pos).2 ⟨ha', hb'⟩, h, hd⟩
  choose! σ ψ hσ hψ hh hd using hex
  have hdet : ∀ a b, a ∣ p → (upM_an2 a b (p / a)).det ≠ 0 := fun a b ha => by
    rw [det_upM_an2 p a b ha]
    exact_mod_cast hpp.ne_zero
  have hdetpos : ∀ a b, a ∣ p → 0 < (upM_an2 a b (p / a)).det := fun a b ha => by
    rw [det_upM_an2 p a b ha]
    exact_mod_cast hpp.pos
  have step1 : ∀ i ∈ idx_an2 p,
      ((⇑f.toCuspForm ∣[k] liftSL N (x i)) ∣[k]
        glM_an2 (upM_an2 i.1 i.2 (p / i.1))) τ =
      (χ ((p / (ψ i).1 : ℕ) : ZMod N))⁻¹ *
        (((⇑f.toCuspForm ∣[k]
          glM_an2 (upM_an2 (ψ i).1 (ψ i).2 (p / (ψ i).1))) ∣[k]
            liftSL N y) τ) := by
    intro i hi
    have hj := hmem (ψ i) (hψ i hi)
    have ht := congrFun (slash_term_gamma1_weighted N k f _ _ (σ i) (hσ i hi) _ _
      (hdet _ _ (hmem i hi).1) (hdetpos _ _ hj.1) (hh i hi)) τ
    rw [chi_lowerRight_eq_inv χ (σ i) (p / (ψ i).1) (hd i hi)] at ht
    simpa [Pi.smul_apply, smul_eq_mul] using ht
  rw [Finset.sum_congr rfl step1]
  have hinj : Set.InjOn ψ (idx_an2 p) := by
    intro i hi j hj hij
    have hi' := hmem i hi
    have hj' := hmem j hj
    have hci := coset_inj_an2 N p (x i) (x j) y i.1 i.2 j.1 j.2
      (ψ i).1 (ψ i).2 hi'.1 hi'.2 hj'.1 hj'.2 hpp.pos
      (σ i) (σ j) (hh i hi) (by rw [hij]; exact hh j hj)
    obtain ⟨a, b⟩ := i
    obtain ⟨a₂, b₂⟩ := j
    simp only at hci
    obtain ⟨rfl, rfl⟩ := hci
    rfl
  have himg : (idx_an2 p).image ψ = idx_an2 p :=
    Finset.eq_of_subset_of_card_le (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact hψ i hi) (by rw [Finset.card_image_of_injOn hinj])
  rw [← Finset.sum_image (f := fun j : Σ _ : ℕ, ℕ =>
      (χ ((p / j.1 : ℕ) : ZMod N))⁻¹ *
        (((⇑f.toCuspForm ∣[k]
          glM_an2 (upM_an2 j.1 j.2 (p / j.1))) ∣[k] liftSL N y) τ)) hinj,
    himg]
  have hweighted :
      ∑ j ∈ idx_an2 p, (χ ((p / j.1 : ℕ) : ZMod N))⁻¹ •
        (⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1))) =
      ((χ p)⁻¹ * c) • (⇑f.toCuspForm : ℍ → ℂ) := by
    funext v
    have H := hecke_qexp_eigen_gamma1_weighted N k f p hpN c he v
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    unfold idx_an2
    rw [Finset.sum_sigma, hpp.divisors, Finset.sum_pair hpp.one_lt.ne]
    simp only [Nat.div_one, Nat.div_self hpp.pos, Finset.range_one,
      Finset.sum_singleton, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Nat.cast_one, map_one, inv_one, one_mul]
    have hterm : ∀ a b, a ∣ p →
        (⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 a b (p / a))) v =
          f.toCuspForm
              (ofComplex (((a : ℕ) * (v : ℂ) + (b : ℂ)) /
                ((p / a : ℕ) : ℂ))) *
            (p : ℂ) ^ (k - 1) * ((p / a : ℕ) : ℂ) ^ (-k) := by
      intro a b ha
      rw [slash_upM_an2 k _ p a b ha hpp.pos,
        glM_smul_eq_ofComplex_an2]
      · simp only [mob, jj_upM_an2, upM_an2_00, upM_an2_01,
          Int.cast_natCast]
      · rw [det_upM_an2 p a b ha]
        exact_mod_cast hpp.pos
    have h1 : ∀ b : ℕ,
        (⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 1 b p)) v =
          (1 / (p : ℂ)) * f.toCuspForm
            (ofComplex (((1 : ℕ) * (v : ℂ) + (b : ℂ)) / (p : ℂ))) := by
      intro b
      have ht := hterm 1 b (one_dvd p)
      rw [Nat.div_one] at ht
      rw [ht, mul_assoc]
      have hz : (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-k) = 1 / p := by
        rw [← zpow_add₀ hp0]
        have : (k - 1) + -k = -1 := by ring
        rw [this]
        simp
      rw [hz]
      ring
    have h2 :
        (⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 p 0 1)) v =
          (p : ℂ) ^ (k - 1) * f.toCuspForm
            (ofComplex ((((p : ℕ) : ℂ) * (v : ℂ) + ((0 : ℕ) : ℂ)) /
              ((1 : ℕ) : ℂ))) := by
      have ht := hterm p 0 dvd_rfl
      rw [Nat.div_self hpp.pos] at ht
      rw [ht]
      simp only [Nat.cast_one, one_zpow, mul_one]
      ring
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      one_mul]
    change
      (∑ b ∈ Finset.range p, (χ p)⁻¹ *
        ((⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 1 b p)) v)) +
          ((⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 p 0 1)) v) =
        (χ p)⁻¹ * c * f.toCuspForm v
    rw [Finset.sum_congr rfl (fun b _ => congrArg ((χ p)⁻¹ * ·) (h1 b)),
      h2, ← Finset.mul_sum]
    rw [← Finset.mul_sum]
    exact H
  have hsum :
      ∑ j ∈ idx_an2 p, (χ ((p / j.1 : ℕ) : ZMod N))⁻¹ *
        (((⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1))) ∣[k]
          liftSL N y) τ) =
      ((∑ j ∈ idx_an2 p, (χ ((p / j.1 : ℕ) : ZMod N))⁻¹ •
        (⇑f.toCuspForm ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1)))) ∣[k]
          liftSL N y) τ := by
    rw [SlashAction.sum_slash]
    simp [Finset.sum_apply, ModularForm.smul_slash]
  rw [hsum, hweighted, ModularForm.SL_slash, ModularForm.SL_slash,
    ModularForm.smul_slash]
  have hsigma : UpperHalfPlane.σ (Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (liftSL N y))) =
      ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left]
    simp
  rw [hsigma]
  rfl
theorem pointwise_gamma1_weighted (N : ℕ) [NeZero N] (w : ℕ)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ) (c : ℂ)
    (he : IsHeckeEigenformAtχ f p c) (y : PVec N) (hy : addOrderOf y = N)
    (x : (Σ _ : ℕ, ℕ) → PVec N)
    (hx : ∀ i ∈ idx_an2 p, addOrderOf (x i) = N ∧
      rowAct N (x i) (upM_an2 i.1 i.2 (p / i.1)) = y)
    (σ : ℂ) (hσ : 0 < σ.im) :
    ∑ i ∈ idx_an2 p, ((i.1 : ℂ) ^ (w + 1) / ((p / i.1 : ℕ) : ℂ)) *
      famF₁ N ((w : ℤ) + 2) f.toCuspForm (x i)
        (((i.1 : ℂ) * σ + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ)) =
      ((χ p)⁻¹ * c) * famF₁ N ((w : ℤ) + 2) f.toCuspForm y σ := by
  have hpp : p.Prime := Fact.out
  have key := sum_slash_coset_gamma1_weighted N ((w : ℤ) + 2) f p hpN c he
    y hy x hx ⟨σ, hσ⟩
  have fam_eq : ∀ (x : PVec N) (u : ℂ) (hu : 0 < u.im),
      famF₁ N ((w : ℤ) + 2) f.toCuspForm x u =
        (⇑f.toCuspForm ∣[((w : ℤ) + 2)] liftSL N x) ⟨u, hu⟩ := by
    intro x u hu
    simp [famF₁, hu]
  rw [fam_eq y σ hσ, ← key]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨a, b⟩ := i
  obtain ⟨ha, hb⟩ := (mem_idx_an2 p a b hpp.pos).1 hi
  have hdet := det_upM_an2 p a b ha
  have hdpos : 0 < p / a :=
    Nat.div_pos (Nat.le_of_dvd hpp.pos ha) (Nat.pos_of_dvd_of_pos ha hpp.pos)
  have hMpos : 0 < (upM_an2 a b (p / a)).det := by
    rw [hdet]
    exact_mod_cast hpp.pos
  rw [slash_glM_an2 _ _ _ hMpos, hdet, jj_upM_an2]
  have hmob : ((glM_an2 (upM_an2 a b (p / a)) • (⟨σ, hσ⟩ : ℍ) : ℍ) : ℂ) =
      ((a : ℂ) * σ + (b : ℂ)) / ((p / a : ℕ) : ℂ) := by
    rw [coe_smul_glM_an2 _ hMpos]
    simp only [mob, jj_upM_an2, upM_an2_00, upM_an2_01, Int.cast_natCast]
  have him : 0 < (((a : ℂ) * σ + (b : ℂ)) / ((p / a : ℕ) : ℂ)).im := by
    rw [← hmob]
    exact UpperHalfPlane.im_pos _
  rw [fam_eq (x ⟨a, b⟩) _ him]
  have e : (⟨((a : ℂ) * σ + (b : ℂ)) / ((p / a : ℕ) : ℂ), him⟩ : ℍ) =
      glM_an2 (upM_an2 a b (p / a)) • (⟨σ, hσ⟩ : ℍ) :=
    UpperHalfPlane.ext hmob.symm
  rw [e]
  have hd0 : (((p / a : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hpa : (p : ℂ) = (a : ℂ) * ((p / a : ℕ) : ℂ) := by
    have : a * (p / a) = p := Nat.mul_div_cancel' ha
    exact_mod_cast this.symm
  have hk : ((w : ℤ) + 2 - 1) = ((w + 1 : ℕ) : ℤ) := by push_cast; ring
  have hk2 : -((w : ℤ) + 2) = -((w + 2 : ℕ) : ℤ) := by push_cast; ring
  dsimp only
  simp only [Int.cast_natCast]
  rw [hk, hk2, zpow_natCast, zpow_neg, zpow_natCast, hpa]
  push_cast
  field_simp
  ring
private theorem integrableOn_famF₁_scaled (N : ℕ) [NeZero N] (w : ℕ)
    (f : CuspForm (Gamma1 N) ((w : ℤ) + 2)) (x : PVec N)
    (a d b : ℕ) (ha : 0 < a) (hd : 0 < d)
    (z : ℂ) (hz : 0 < z.im) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => famF₁ N ((w : ℤ) + 2) f x
        (((a : ℂ) * (z + Complex.I * t) + b) / d) *
        (Complex.I * t) ^ w * Complex.I) (Set.Ioi 0) := by
  have hk : (0 : ℤ) < (w : ℤ) + 2 := by positivity
  obtain ⟨hdec, hdiff⟩ := slash_cuspForm_gamma1 N hk f (liftSL N x)
  have hbase : ∀ (u : ℂ), 0 < u.im →
      MeasureTheory.IntegrableOn
        (fun t : ℝ => famF₁ N ((w : ℤ) + 2) f x
          (u + Complex.I * t) * (Complex.I * t) ^ w * Complex.I)
        (Set.Ioi 0) := by
    intro u hu
    exact integrableOn_eichInt_an3 hdiff.continuousOn hdec w hu
  have hr : (0 : ℝ) < (a : ℝ) / d := by positivity
  set r : ℝ := (a : ℝ) / d with hrdef
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hu : 0 < (((a : ℂ) * z + b) / d).im := by
    rw [Complex.div_natCast_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, add_zero]
    positivity
  have h1 := hbase (((a : ℂ) * z + b) / d) hu
  have h2 := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff _ 0 hr).2
    (by simpa using h1)
  have h3 : MeasureTheory.IntegrableOn (fun t : ℝ => ((r : ℂ) ^ w)⁻¹ *
      (famF₁ N ((w : ℤ) + 2) f x
        (((a : ℂ) * z + b) / d + Complex.I * ((r * t : ℝ) : ℂ)) *
        (Complex.I * ((r * t : ℝ) : ℂ)) ^ w * Complex.I)) (Set.Ioi 0) :=
    MeasureTheory.Integrable.const_mul h2 _
  refine MeasureTheory.IntegrableOn.congr_fun h3 (fun t ht => ?_)
    measurableSet_Ioi
  have hrC : (r : ℂ) = (a : ℂ) / d := by simp [hrdef]
  have harg : ((a : ℂ) * z + b) / d +
      Complex.I * ((r * t : ℝ) : ℂ) =
      ((a : ℂ) * (z + Complex.I * t) + b) / d := by
    push_cast
    rw [hrC]
    field_simp
    ring
  rw [harg]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  rw [mul_pow]
  field_simp
  simp only [mul_pow]
  ring
theorem algActF_heckeInfty_eichFam₁ (N : ℕ) [NeZero N] (hN : 5 ≤ N)
    (w : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ) (c : ℂ)
    (he : IsHeckeEigenformAtχ f p c) (y : PVec N) (hy : addOrderOf y = N)
    (z : ℂ) (hz : 0 < z.im) :
    algActF N w (heckeInfty p) (eichFam₁ N w f.toCuspForm) y z =
      (χ p)⁻¹ * c * eichFam₁ N w f.toCuspForm y z := by
  have hpp : p.Prime := Fact.out
  have hheckeInfty : heckeInfty p =
      ∑ i ∈ idx_an2 p, hk (upM_an2 i.1 i.2 (p / i.1)) := by
    unfold heckeInfty idx_an2
    rw [Finset.sum_sigma]
    rfl
  rw [hheckeInfty, algActF_sum_hk_an2]
  have hmem : ∀ i ∈ idx_an2 p, i.1 ∣ p ∧ i.2 < p / i.1 := fun i hi => by
    obtain ⟨a, b⟩ := i
    exact (mem_idx_an2 p a b hpp.pos).1 hi
  have hunit : IsUnit ((p : ℤ) : ZMod N) := by
    rw [Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime p N).2
      ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpN)
  have hex : ∀ i ∈ idx_an2 p, ∃ x : PVec N,
      rowAct N x (upM_an2 i.1 i.2 (p / i.1)) = y ∧
      ∀ x' : PVec N, rowAct N x' (upM_an2 i.1 i.2 (p / i.1)) = y → x' = x :=
    fun i hi => exists_unique_row_an2 N _
      (by rw [det_upM_an2 p _ _ (hmem i hi).1]; exact hunit) y
  choose! x hxr hxu using hex
  have hx : ∀ i ∈ idx_an2 p, addOrderOf (x i) = N ∧
      rowAct N (x i) (upM_an2 i.1 i.2 (p / i.1)) = y := fun i hi =>
    ⟨addOrderOf_of_rowAct_an2 N _ (x i) y hy (hxr i hi), hxr i hi⟩
  have hact : ∀ i ∈ idx_an2 p,
      actF N w (upM_an2 i.1 i.2 (p / i.1))
        (eichFam₁ N w f.toCuspForm) y z =
      ((i.1 : ℂ) ^ (w + 1) / ((p / i.1 : ℕ) : ℂ)) *
        eich w (fun σ => famF₁ N ((w : ℤ) + 2) f.toCuspForm (x i)
          (((i.1 : ℂ) * σ + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ))) z := by
    intro i hi
    obtain ⟨ha, hb⟩ := hmem i hi
    have hfilt : Finset.univ.filter (fun x' : PVec N =>
        rowAct N x' (upM_an2 i.1 i.2 (p / i.1)) = y) = {x i} := by
      ext x'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hxu i hi x', fun h => h ▸ hxr i hi⟩
    unfold actF
    rw [hfilt, Finset.sum_singleton, jj_upM_an2]
    simp only [eichFam₁, mob, jj_upM_an2, upM_an2_00, upM_an2_01, Int.cast_natCast]
    have ht := eich_comp_upper_an2 w (famF₁ N ((w : ℤ) + 2) f.toCuspForm (x i))
      i.1 (p / i.1) (i.2 : ℤ) (Nat.pos_of_dvd_of_pos ha hpp.pos)
      (Nat.div_pos (Nat.le_of_dvd hpp.pos ha)
        (Nat.pos_of_dvd_of_pos ha hpp.pos)) z
    simpa using ht
  rw [Finset.sum_congr rfl hact]
  have hint : ∀ i ∈ idx_an2 p, MeasureTheory.IntegrableOn
      (fun t : ℝ => famF₁ N ((w : ℤ) + 2) f.toCuspForm (x i)
        (((i.1 : ℂ) * (z + Complex.I * t) + (i.2 : ℂ)) /
          ((p / i.1 : ℕ) : ℂ)) * (Complex.I * t) ^ w * Complex.I)
      (Set.Ioi 0) := fun i hi => by
    obtain ⟨ha, hb⟩ := hmem i hi
    exact integrableOn_famF₁_scaled N w f.toCuspForm (x i)
      i.1 (p / i.1) i.2
      (Nat.pos_of_dvd_of_pos ha hpp.pos)
      (Nat.div_pos (Nat.le_of_dvd hpp.pos ha)
        (Nat.pos_of_dvd_of_pos ha hpp.pos)) z hz
  rw [← eich_sum_an2 w (idx_an2 p)
    (fun i => (i.1 : ℂ) ^ (w + 1) / ((p / i.1 : ℕ) : ℂ))
    (fun i σ => famF₁ N ((w : ℤ) + 2) f.toCuspForm (x i)
      (((i.1 : ℂ) * σ + (i.2 : ℂ)) / ((p / i.1 : ℕ) : ℂ))) z hint]
  rw [eich_congr_an2 w _
    (fun σ => ((χ p)⁻¹ * c) * famF₁ N ((w : ℤ) + 2) f.toCuspForm y σ)
    z hz (fun σ hσ => pointwise_gamma1_weighted N w p hpN f c he y hy x hx σ hσ),
    eich_const_mul_an2]
  rfl
theorem Fm₁_hecke {N : ℕ} [NeZero N] {w : ℕ}
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hN : 5 ≤ N) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (c : ℂ) (he : IsHeckeEigenformAtχ f p c)
    (y : PVec N) (z : ℂ) :
    algActF N w (heckeInfty p) (Fm₁ f) y z =
      (χ p)⁻¹ * c * Fm₁ f y z := by
  have hg : GoodAlg N (heckeInfty p) :=
    GoodAlg.of_supportedDet (Fact.out : p.Prime).one_lt.le
      (unit_natCast_of_not_dvd N p hpN) (SupportedDet_heckeInfty p)
  unfold Fm₁
  rw [algActF_msk N w _ hg]
  unfold msk
  split_ifs with h
  · exact algActF_heckeInfty_eichFam₁ N hN w p hpN f c he
      y h.1 z h.2
  · simp
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.TInv
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm
private lemma rowAct_matT_an1 {N : ℕ} (y : PVec N) :
    rowAct N y matT = ![y 0, y 0 + y 1] := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matT, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
private lemma fibre_matT_an1 {N : ℕ} [NeZero N] (x : PVec N) :
    (Finset.univ.filter fun y : PVec N => rowAct N y matT = x) = {![x 0, x 1 - x 0]} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    rowAct_matT_an1]
  constructor
  · intro h
    have h0 : y 0 = x 0 := by simpa using congrFun h 0
    have h1 : y 0 + y 1 = x 1 := by simpa using congrFun h 1
    ext i
    fin_cases i
    · simpa using h0
    · simp [← h1, h0]
  · intro h
    subst h
    ext i
    fin_cases i <;> simp
private lemma addOrderOf_T_an1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    addOrderOf (![x 0, x 1 - x 0] : PVec N) = N := by
  let f : PVec N →+ PVec N := AddMonoidHom.mk' (fun y => ![y 0, y 1 - y 0]) (by
    intro a b
    ext i
    fin_cases i <;> simp <;> ring)
  have hf : Function.Injective f := by
    intro a b hab
    have h0 : a 0 = b 0 := by simpa [f] using congrFun hab 0
    have h1 : a 1 - a 0 = b 1 - b 0 := by simpa [f] using congrFun hab 1
    ext i
    fin_cases i
    · exact h0
    · simp only [Fin.mk_one]; rw [h0] at h1; simpa using h1
  have := addOrderOf_injective f hf x
  rw [hx] at this
  exact this
private lemma slash_T_apply_an1 (h : UpperHalfPlane → ℂ) (k : ℤ) (τ : UpperHalfPlane) :
    (h ∣[k] ModularGroup.T) τ = h ((1 : ℝ) +ᵥ τ) := by
  have hd : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T)) (τ : ℂ) = 1 := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_T]
  rw [ModularForm.SL_slash_def]
  simp only
  rw [UpperHalfPlane.modular_T_smul, hd]
  simp
private lemma T_row_an1 (L : SL(2, ℤ)) :
    ((L * ModularGroup.T) 1 0 : ℤ) = L 1 0 ∧ ((L * ModularGroup.T) 1 1 : ℤ) = L 1 0 + L 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T]
theorem actF_T_eichFam (N : ℕ) [NeZero N] (w : ℕ) (f : CuspForm (Gamma0 N) ((w : ℤ) + 2))
    (x : PVec N) (hx : addOrderOf x = N) (z : ℂ) (hz : 0 < z.im) :
    actF N w matT (eichFam N w f) x z = eichFam N w f x z := by
  set x' : PVec N := ![x 0, x 1 - x 0] with hx'
  have hx'o : addOrderOf x' = N := addOrderOf_T_an1 hx
  have hslash : ((⇑f ∣[((w : ℤ) + 2)] liftSL N x') ∣[((w : ℤ) + 2)] ModularGroup.T) =
      ⇑f ∣[((w : ℤ) + 2)] liftSL N x := by
    rw [← SlashAction.slash_mul]
    refine slash_eq_of_row_an1 f _ _ fun i => ?_
    have h' := congrFun (liftSL_row_an1 hx'o) 0
    have h'' := congrFun (liftSL_row_an1 hx'o) 1
    have h1 := congrFun (liftSL_row_an1 hx) 0
    have h2 := congrFun (liftSL_row_an1 hx) 1
    obtain ⟨e0, e1⟩ := T_row_an1 (liftSL N x')
    fin_cases i
    · show (((liftSL N x' * ModularGroup.T) 1 0 : ℤ) : ZMod N) = (((liftSL N x) 1 0 : ℤ) : ZMod N)
      rw [e0, h', h1]
      simp [hx']
    · show (((liftSL N x' * ModularGroup.T) 1 1 : ℤ) : ZMod N) = (((liftSL N x) 1 1 : ℤ) : ZMod N)
      rw [e1]
      push_cast
      rw [h', h'', h2]
      simp [hx']
  have hfam : ∀ τ : ℂ, 0 < τ.im → famF N ((w : ℤ) + 2) f x' (τ + 1) = famF N ((w : ℤ) + 2) f x τ := by
    intro τ hτ
    have hτ1 : 0 < (τ + 1).im := by simpa using hτ
    simp only [famF, dite_eq_left hτ, dite_eq_left hτ1]
    have := congrFun hslash (UpperHalfPlane.mk τ hτ)
    rw [slash_T_apply_an1] at this
    have e : UpperHalfPlane.mk (τ + 1) hτ1 = (1 : ℝ) +ᵥ UpperHalfPlane.mk τ hτ := by
      ext
      simp [UpperHalfPlane.coe_vadd, add_comm]
    rw [e]
    exact this
  unfold actF
  rw [fibre_matT_an1, Finset.sum_singleton]
  have hj : jj matT z = 1 := by simp [jj, matT]
  have hm : mob matT z = z + 1 := by simp only [mob, hj, div_one]; simp [matT]
  rw [hj, hm, one_pow, one_mul]
  unfold eichFam eich
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hpos : 0 < (z + Complex.I * t).im := by
    have : (0 : ℝ) < t := ht
    simpa using add_pos_of_pos_of_nonneg hz (by simpa using this.le)
  have := hfam _ hpos
  rw [show z + 1 + Complex.I * t = z + Complex.I * t + 1 by ring, this]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.ActF
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem matN_mul_an3 (N : ℕ) (M M' : Mat2) : matN N (M * M') = matN N M * matN N M' := by
  unfold matN
  exact (Int.castRingHom (ZMod N)).mapMatrix.map_mul M M'
theorem rowAct_mul_an3 (N : ℕ) (x : PVec N) (M M' : Mat2) :
    rowAct N (rowAct N x M) M' = rowAct N x (M * M') := by
  unfold rowAct
  rw [matN_mul_an3, Matrix.vecMul_vecMul]
theorem mob_mul_an3 {M M' : Mat2} {z : ℂ} (hM' : jj M' z ≠ 0) (hM : jj M (mob M' z) ≠ 0) :
    mob (M * M') z = mob M (mob M' z) := by
  have hj := jj_mul M M' z hM'
  have e : mob M' z = ((M' 0 0 : ℂ) * z + M' 0 1) / jj M' z := rfl
  rw [← e] at hj
  have : ((M * M') 0 0 : ℂ) * z + ((M * M') 0 1 : ℂ) =
      ((M 0 0 : ℂ) * mob M' z + M 0 1) * jj M' z := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, e]
    unfold jj at hM' ⊢
    field_simp
    ring
  show (((M * M') 0 0 : ℂ) * z + ((M * M') 0 1 : ℂ)) / jj (M * M') z =
    ((M 0 0 : ℂ) * mob M' z + M 0 1) / jj M (mob M' z)
  rw [hj, this]
  exact mul_div_mul_right _ _ hM'
theorem actF_mul_an3 (N : ℕ) [NeZero N] (w : ℕ) {M M' : Mat2} (hM : 0 < M.det) (hM' : 0 < M'.det)
    (Ψ : PVec N → ℂ → ℂ) (y : PVec N) {z : ℂ} (hz : 0 < z.im) :
    actF N w (M * M') Ψ y z = actF N w M' (actF N w M Ψ) y z := by
  classical
  have hA : jj M' z ≠ 0 := jj_ne_zero hM' hz
  have hz' : 0 < (mob M' z).im := mob_im hM' hz
  have hB : jj M (mob M' z) ≠ 0 := jj_ne_zero hM hz'
  have hs : (Finset.univ.filter fun x : PVec N => rowAct N x (M * M') = y) =
      Finset.univ.filter fun x : PVec N => rowAct N (rowAct N x M) M' = y := by
    ext x; simp [rowAct_mul_an3]
  unfold actF
  rw [hs]
  have hterm : ∀ x : PVec N, jj (M * M') z ^ w * Ψ x (mob (M * M') z) =
      jj M' z ^ w * (jj M (mob M' z) ^ w * Ψ x (mob M (mob M' z))) := by
    intro x
    rw [jj_mul M M' z hA, mob_mul_an3 hA hB]
    have : mob M' z = ((M' 0 0 : ℂ) * z + M' 0 1) / jj M' z := rfl
    rw [← this, mul_pow]
    ring
  rw [Finset.sum_congr rfl fun x _ => hterm x]
  have key := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun x : PVec N =>
      rowAct N (rowAct N x M) M' = y) (t := Finset.univ.filter fun u : PVec N => rowAct N u M' = y)
      (g := fun x => rowAct N x M)
      (f := fun x => jj M' z ^ w * (jj M (mob M' z) ^ w * Ψ x (mob M (mob M' z))))
      (fun x hx => by simpa using hx)
  rw [← key]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr ?_ fun x _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨by rw [h]; exact hu, h⟩
theorem rowAct_one_an3 (N : ℕ) (x : PVec N) : rowAct N x 1 = x := by
  unfold rowAct matN
  simp
theorem rowAct_adjugate_an3 (N : ℕ) (x : PVec N) {M : Mat2} (hM : M.det = 1) :
    rowAct N (rowAct N x M) M.adjugate = x := by
  rw [rowAct_mul_an3, Matrix.mul_adjugate, hM, one_smul]
  exact rowAct_one_an3 N x
theorem addOrderOf_rowAct_an3 (N : ℕ) (x : PVec N) {M : Mat2} (hM : M.det = 1) :
    addOrderOf (rowAct N x M) = addOrderOf x := by
  let φ : PVec N →+ PVec N :=
    { toFun := fun x => rowAct N x M
      map_zero' := by simp [rowAct]
      map_add' := fun a b => by simp [rowAct, Matrix.add_vecMul] }
  have hinj : Function.Injective φ := fun a b h => by
    have e : ∀ v, rowAct N (φ v) M.adjugate = v := fun v => rowAct_adjugate_an3 N v hM
    calc a = rowAct N (φ a) M.adjugate := (e a).symm
      _ = rowAct N (φ b) M.adjugate := by rw [h]
      _ = b := e b
  exact addOrderOf_injective φ hinj x
end RamanujanPeterssonGeneral
end
end
