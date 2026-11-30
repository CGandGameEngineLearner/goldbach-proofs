import Lib.ClassField.HeckeCharacter.AlgebraicValues
import Lib.ClassField.HeckeCharacter.SplitTameCharacters
import Lib.General.Algebra.IntegralPowerSeries
import Lib.General.Analysis.MeanValueAndTaylor
import Lib.General.LinearAlgebra.MatrixNormBounds
import Lib.GLn.SchurModule.SchurNorm
import Lib.Weil.CompactLift.ThetaKernelDefs
import Lib.Weil.Construction.CrossWeilData
import Lib.Weil.Construction.ThetaDictionary
import Lib.Weil.DualPair.GaloisLaw

/-!
# Two-space, per-place Galois law, theta-section vacuum bridge, and dimension-linear jet bounds

On an intrinsic CM host `F = k(√−δ)` with `[k : ℚ] > 1` (and its cyclotomic tower `E_s = F(ζ_{q₁})`),
the single-space, single-scalar elliptic-curve route (`CMLattice P.d`, `IsThetaProduct`,
`PreservesCMType`, single-scalar `jetScale`) fails for three independent reasons formalized in
`New.Derivatives.Vacuum.IntrinsicWeilObstructions`. This file builds the general-CM replacement
engine in `Lib/Weil/`:

## Main definitions and results

* `New.Space.exists_vacuumScale_of_isThetaFunction` (Proposition V bridge): any nonzero
  `IsThetaFunction (idealLattice E Unit) F` (e.g. the frame function of a primitive global section
  `S₀ ∈ H⁰(A, L₀)` of the norm-form line on the principally polarized CM abelian variety
  `A = ℂ^Φ / Φ(𝔞₀)`) whose torsion readings `ratShift γ F 0` are `p`-integral and have
  `Aut(ℂ)`-conjugates bounded by `B` yields `c ≠ 0` such that `c • vacElem` (and its rank-`n`
  external power `c ^ card n • V.vacElem`) has all finite values `p`-integral and all conjugates
  bounded by `B ^ card n` — with zero elliptic-curve or tight-frame input.
* `New.Space.norm_omega_vac_sq_le`: uniform dimension-linear Gaussian bound
  `‖V.ω g V.vacElem y‖ ^ 2 ≤ (1 - exp (-a / 4)) ^ (-(2 * f * n + 1))` for every definite space
  over any CM field `E` with `[WeilData E]` and `0 < a ≤ π * Im (Φ w j)`.
* `New.Space.ScalesTranslationsTo`: two-space Galois law between `(E, Φ, W)` and `(E', Φ', W')`,
  with `New.Space.ScalesTranslations.to`, `map_omega`, `map_omega_of_unitary`,
  `New.norm_multiplierRatioTo`, and `ScalesTranslationsTo.norm_map_smul_vac_sq_le`.
* `New.Space.IsJetConjugationToPi`, `New.Space.map_jet_jetSeriesPi_eq_integral`, and
  `New.Space.norm_jet_sum_finHeisenbergOp_jetSeriesPi_le` (Proposition K-S / Theorem S (S2)–(S5)):
  two-space, per-place Cauchy estimate for conjugates of jets along `pairWeil` translates of a
  scaled vacuum, using per-place scales `s : InfinitePlace E → ℂ`, `s' : InfinitePlace E' → ℂ`
  satisfying `‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2 ≤ T`.
-/

noncomputable section

namespace New

open Matrix WeilData stdLattice Submodule Space NumberField InfinitePlace Fintype Finset
  MvPolynomial Real MeasureTheory Fock Complex

unseal finitePart

/-! ## 1. Proposition V theta-section-to-vacuum bridge (arbitrary CM field) -/

section VacuumBridge

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- **Proposition V theta-section-to-vacuum bridge (rank 1 and rank `n`):**
On any CM field `E` with `[CMType E]` and `[WeilData E]`, let `F : (InfinitePlace E × Unit → ℂ) → ℂ`
be a nonzero theta function for `idealLattice E Unit` (the frame function of a nonzero global
section `S₀ ∈ H⁰(A, L₀)` of the principally polarized norm-form line on `A = ℂ^Φ / Φ(𝔞₀)`).
If every rational torsion reading `ratShift γ F 0` is integral at every prime `p` and has all
`Aut(ℂ)`-conjugates bounded by `B`, then there exists `c ≠ 0` such that on EVERY standard space `V`
of rank `n`, the scaled vacuum `c ^ card n • V.vacElem` has `p`-integral finite values and all
`Aut(ℂ)`-conjugates bounded by `B ^ card n`. -/
theorem Space.exists_vacuumScale_of_isThetaFunction
    {F : (InfinitePlace E × Unit → ℂ) → ℂ} (hF_ne : F ≠ 0)
    (hF_theta : IsThetaFunction (idealLattice E Unit) F) {B : ℝ}
    (hF_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → E), ‖ιₚ (ratShift γ F 0)‖ ≤ 1)
    (hF_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → E), ‖σ (ratShift γ F 0)‖ ≤ B) :
    ∃ c ≠ (0 : ℂ),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f E),
        ‖ιₚ (c * (stdSpace E Unit).vacElem (finVec x))‖ ≤ 1) ∧
      (∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f E),
        ‖σ (c * (stdSpace E Unit).vacElem (finVec x))‖ ≤ B) ∧
      (∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd],
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : n → 𝔸f E),
          ‖ιₚ ((c ^ card n • V.vacElem) (finVec x))‖ ≤ 1) ∧
        (∀ (σ : ℂ ≃+* ℂ) (x : n → 𝔸f E),
          ‖σ ((c ^ card n • V.vacElem) (finVec x))‖ ≤ B ^ card n)) := by
  let V₁ : Space E Unit 1 := stdSpace E Unit
  obtain ⟨c, hc_eq⟩ := V₁.isThetaFunction_iff.1 hF_theta
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc_eq
    exact hF_ne hc_eq.symm
  have h_mem : c • V₁.vacElem ∈ V₁.finitePart := V₁.finitePart.smul_mem c V₁.vacElem_mem_finitePart
  have h_et : entireTheta (c • V₁.vacElem) = F := by
    rw [← entireThetaHom_apply, map_smul, entireThetaHom_apply, hc_eq]
  have h_range (x : Unit → 𝔸f E) :
      ∃ γ : Unit → E, c * V₁.vacElem (finVec x) = ratShift γ F 0 := by
    have hx : (c • V₁.vacElem) (finVec x) ∈
        Set.range (fun γ : Unit → E ↦ ratShift γ (entireTheta (c • V₁.vacElem)) 0) :=
      (V₁.range_apply_finVec_eq_range_ratShift_entireTheta h_mem).subset ⟨x, rfl⟩
    obtain ⟨γ, hγ⟩ := hx
    exact ⟨γ, by simpa [h_et, Space.smul_apply] using hγ.symm⟩
  have h_int₁ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f E) :
      ‖ιₚ (c * V₁.vacElem (finVec x))‖ ≤ 1 := by
    obtain ⟨γ, hγ⟩ := h_range x
    rw [hγ]
    exact hF_int p γ
  have h_arch₁ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f E) : ‖σ (c * V₁.vacElem (finVec x))‖ ≤ B := by
    obtain ⟨γ, hγ⟩ := h_range x
    rw [hγ]
    exact hF_arch σ γ
  refine ⟨c, hc_ne, h_int₁, h_arch₁, fun {n _ _ ε} V _ ↦ ?_⟩
  have h_prod (x : n → 𝔸f E) :
      (c ^ card n • V.vacElem) (finVec x) =
        ∏ i : n, c * V₁.vacElem (finVec fun _ : Unit ↦ x i) := by
    simp [V₁, Space.smul_apply, vacElem_apply_eq_prod_lineTheta, IsStd.signs_eq_one V,
      IsStd.point_eq_one, finVec, signedSpace, vecAtPoint, Finset.prod_mul_distrib]
  refine ⟨fun p _ _ x ↦ ?_, fun σ x ↦ ?_⟩
  · rw [h_prod, map_prod, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ h_int₁ p _
  · rw [h_prod, map_prod, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    gcongr with i
    exact h_arch₁ σ _

/-- General-CM version of `norm_dataInner_self_le`: if `‖f (finVec x)‖ ≤ M` for all finite adelic
vectors `x`, then `‖V.dataInner f f‖ ≤ M ^ 2`. -/
lemma Space.norm_dataInner_self_le_of_finVec {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space E n ε} [V.IsStd] {f : 𝒮 V} {M : ℝ}
    (h_bound : ∀ x : n → 𝔸f E, ‖f (finVec x)‖ ≤ M) :
    ‖V.dataInner f f‖ ≤ M ^ 2 := by
  suffices h_pointwise : ∀ y : n → 𝔸 E, ‖f y * starRingEnd ℂ (f y)‖ ≤ M ^ 2 by
    rw [V.dataInner_eq_quotMean]
    exact norm_quotMean_le _ h_pointwise
  refine isClosed_property (.piMap fun _ ↦ denseRange_Φ.prodMap denseRange_id)
    (isClosed_le (by fun_prop) continuous_const) fun (p : n → E × 𝔸f E) ↦ ?_
  let γ (i : n) : E := -(p i).1
  let x : n → 𝔸f E := finCoord fun i ↦ (0, (γ i : 𝔸f E) + (p i).2)
  have h_point : V.vecAtPoint γ + Pi.map (fun _ ↦ Prod.map (RingHom.pi Φ) id) p = finVec x := by
    simp [γ, x, vecAtPoint, IsStd.point_eq_one, finVec.eq_unfold, funext_iff, Prod.add_def]
  rw [← V.apply_vecAtPoint_add _ γ, h_point]
  simpa [sq, Heisenberg.norm_eq_one] using pow_le_pow_left₀ (norm_nonneg _) (h_bound x) 2

end VacuumBridge

/-! ## 2. Dimension-linear Gaussian bound on the translated unit vacuum -/

section DimensionLinearVacuum

private theorem finrank_restrictTotalDegree_le (ι K : Type*) [Fintype ι] [Field K] (k : ℕ) :
    Module.finrank K (restrictTotalDegree ι K k) ≤ (Fintype.card ι + k).choose k := by
  classical
  let S := {e : ι →₀ ℕ | e.sum (fun _ n ↦ n) ≤ k}
  let T := (univ : Finset (Option ι)).finsuppAntidiag k
  let pad (e : S) : T := by
    let v : Option ι →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun i ↦ i.elim (k - ∑ j, e.val j) e.val)
    refine ⟨v, Finset.mem_finsuppAntidiag.mpr ⟨?_, subset_univ _⟩⟩
    have he := e.property
    change e.val.sum (fun _ n ↦ n) ≤ k at he
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at he
    simpa [v, Fintype.sum_option] using Nat.sub_add_cancel he
  have hp : Function.Injective pad := by
    intro a b h
    apply Subtype.ext
    ext j
    exact congrArg (fun z : T ↦ z.val (some j)) h
  let _ : Fintype S := Fintype.ofInjective pad hp
  calc
    Module.finrank K (restrictTotalDegree ι K k) = Fintype.card S :=
      Module.finrank_eq_card_basis (basisRestrictSupport K S)
    _ ≤ Fintype.card T := Fintype.card_le_of_injective _ hp
    _ = _ := by simp [T, card_finsuppAntidiag_nat_eq_choose, Nat.add_right_comm]

private theorem card_le_choose_of_separating_polynomials {ι K S : Type*} [Fintype ι] [Field K]
    [Fintype S] (k : ℕ) (v : S → ι → K) (P : S → MvPolynomial ι K)
    (hdeg : ∀ i, (P i).totalDegree ≤ k) (hdiag : ∀ i, eval (v i) (P i) ≠ 0)
    (hoff : ∀ i j, i ≠ j → eval (v j) (P i) = 0) :
    Fintype.card S ≤ (Fintype.card ι + k).choose k := by
  classical
  let p (i : S) : restrictTotalDegree ι K k :=
    ⟨P i, (mem_restrictTotalDegree ι k _).2 (hdeg i)⟩
  have hli : LinearIndependent K p := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have h := congrArg (fun z : restrictTotalDegree ι K k ↦ eval (v j) z.val) hc
    have heval : (∑ i, c i * eval (v j) (P i)) = 0 := by
      simpa [p, Submodule.coe_sum, smul_eq_C_mul] using h
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hoff i j hij]) (by simp)] at heval
    exact (mul_eq_zero.mp heval).resolve_right (hdiag j)
  exact hli.fintype_card_le_finrank.trans (finrank_restrictTotalDegree_le ι K k)

private theorem card_le_choose_of_integral_shell {ι S : Type*} [Fintype ι] [Fintype S]
    (m : ℕ) (v : S → ι → ℝ) (hsq : ∀ i, ∑ a, v i a ^ 2 = (m : ℝ))
    (hdist : ∀ i j, i ≠ j → ∃ t : ℕ, 0 < t ∧ ∑ a, (v i a - v j a) ^ 2 = (t : ℝ)) :
    Fintype.card S ≤ (Fintype.card ι + 4 * m).choose (4 * m) := by
  classical
  let Q (i : S) (r : ℕ) : MvPolynomial ι ℝ :=
    C (2 * m - (r + 1 : ℕ) : ℝ) + ∑ a, C (-2 * v i a) * X a
  have heval (i j : S) (r : ℕ) :
      eval (v j) (Q i r) = (∑ a, (v i a - v j a) ^ 2) - (r + 1 : ℕ) := by
    have he : ∑ a, (v i a - v j a) ^ 2 =
        (∑ a, v i a ^ 2) + (∑ a, v j a ^ 2) + ∑ a, (-2 * v i a) * v j a := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [he, hsq, hsq]
    simp [Q]
    ring
  apply card_le_choose_of_separating_polynomials (4 * m) v
    (fun i ↦ ∏ r ∈ range (4 * m), Q i r)
  · intro i
    apply (totalDegree_finsetProd ..).trans
    calc
      ∑ r ∈ range (4 * m), (Q i r).totalDegree ≤ ∑ _r ∈ range (4 * m), 1 := by
        apply sum_le_sum
        intro r _
        apply (totalDegree_add ..).trans
        apply max_le (by rw [totalDegree_C]; decide)
        apply totalDegree_finsetSum_le
        intro a _
        simpa only [totalDegree_C, totalDegree_X, zero_add] using
          totalDegree_mul (C (-2 * v i a)) (X a)
      _ = _ := by simp
  · intro i
    simp only [map_prod, Finset.prod_ne_zero_iff]
    intro r _
    rw [heval]
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), sum_const_zero, zero_sub, neg_ne_zero]
    positivity
  · intro i j hij
    obtain ⟨t, ht, he⟩ := hdist i j hij
    have hle : (t : ℝ) ≤ 4 * m := calc
      _ = ∑ a, (v i a - v j a) ^ 2 := he.symm
      _ ≤ ∑ a, 2 * (v i a ^ 2 + v j a ^ 2) :=
        sum_le_sum fun a _ ↦ by nlinarith [sq_nonneg (v i a + v j a)]
      _ = _ := by rw [← mul_sum, sum_add_distrib, hsq, hsq]; ring
    have hnat : t ≤ 4 * m := by exact_mod_cast hle
    rw [map_prod]
    apply Finset.prod_eq_zero (mem_range.mpr (show t - 1 < 4 * m by omega))
    rw [heval, he, Nat.sub_add_cancel ht]
    simp

private theorem gaussian_sum_le {ι S : Type*} [Fintype ι] (v : S → ι → ℝ) (radiusSq : S → ℕ)
    (hsq : ∀ i, ∑ a, v i a ^ 2 = (radiusSq i : ℝ))
    (hdist : ∀ i j, i ≠ j → ∃ t : ℕ, 0 < t ∧ ∑ a, (v i a - v j a) ^ 2 = (t : ℝ))
    {a : ℝ} (ha : 0 < a) :
    Summable (fun i ↦ Real.exp (-a * radiusSq i)) ∧
      ∑' i, Real.exp (-a * radiusSq i) ≤ 1 / (1 - Real.exp (-a / 4)) ^ (Fintype.card ι + 1) := by
  classical
  let d := Fintype.card ι
  let r := Real.exp (-a / 4)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  let g (j : ℕ) : ℝ := ((j + d).choose d : ℝ) * r ^ j
  have hg := hasSum_choose_mul_geometric_of_norm_lt_one d hr
  have hexp (m : ℕ) : Real.exp (-a * m) = r ^ (4 * m) := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hbound (s : Finset S) :
      ∑ i ∈ s, Real.exp (-a * radiusSq i) ≤ 1 / (1 - r) ^ (d + 1) := by
    let shell (m : ℕ) := s.filter fun i ↦ radiusSq i = m
    have hcard (m : ℕ) : (shell m).card ≤ (4 * m + d).choose d := by
      have h := card_le_choose_of_integral_shell m (fun i : shell m ↦ v i.val)
        (fun i ↦ (hsq _).trans (by rw [(mem_filter.mp i.property).2]))
        (fun i j hij ↦ hdist i j (Subtype.val_injective.ne hij))
      simpa only [Fintype.card_coe, d, Nat.add_comm (Fintype.card ι), Nat.choose_symm_add
        (a := 4 * m) (b := Fintype.card ι)] using h
    calc
      _ = ∑ m ∈ s.image radiusSq, ((shell m).card : ℝ) * Real.exp (-a * m) := by
        simpa [shell, nsmul_eq_mul] using s.sum_comp (fun m : ℕ ↦ Real.exp (-a * m)) radiusSq
      _ ≤ ∑ m ∈ s.image radiusSq, g (4 * m) := by
        apply sum_le_sum
        intro m _
        rw [hexp]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard m)) (pow_nonneg (Real.exp_pos _).le _)
      _ = ∑ j ∈ (s.image radiusSq).image (4 * ·), g j := by
        symm
        apply sum_image
        intro i _ j _ h
        change 4 * i = 4 * j at h
        omega
      _ ≤ ∑' j, g j := hg.summable.sum_le_tsum _ fun j _ ↦ by dsimp [g, r]; positivity
      _ = _ := hg.tsum_eq
  exact ⟨summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hbound,
    Real.tsum_le_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hbound⟩

private theorem gaussian_norm_sum_le {V S : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (v : S → V) (radiusSq : S → ℕ)
    (hsq : ∀ i, ‖v i‖ ^ 2 = (radiusSq i : ℝ))
    (hdist : ∀ i j, i ≠ j → ∃ t : ℕ, 0 < t ∧ ‖v i - v j‖ ^ 2 = (t : ℝ))
    {a : ℝ} (ha : 0 < a) :
    Summable (fun i ↦ Real.exp (-a * ‖v i‖ ^ 2)) ∧
      ∑' i, Real.exp (-a * ‖v i‖ ^ 2) ≤
        1 / (1 - Real.exp (-a / 4)) ^ (Module.finrank ℝ V + 1) := by
  classical
  let e := (stdOrthonormalBasis ℝ V).repr
  have he (x : V) : ∑ j, (e x j) ^ 2 = ‖x‖ ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq, e.norm_map]
  have h := gaussian_sum_le (fun i j ↦ e (v i) j) radiusSq (fun i ↦ (he _).trans (hsq i))
    (fun i j hij ↦ by
      obtain ⟨t, ht, h⟩ := hdist i j hij
      refine ⟨t, ht, ?_⟩
      simpa [map_sub] using (he (v i - v j)).trans h) ha
  simpa only [hsq, Fintype.card_fin] using h

private lemma exists_natCast_eq_norm_archCoords_sq {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] (W : Space E n 1) {γ : n → E}
    (hγ : ∀ i : n, finCoord (W.vecAtPoint γ) i ∈ Ô E) :
    ∃ m : ℕ, (m : ℝ) = ‖W.archCoords γ‖ ^ 2 := by
  let h : E := star γ ⬝ᵥ W.J.mulVec γ
  let y : E := -(WeilData.traceOne * WeilData.j * h)
  have h_fin : (toAdele h).2 = ∑ i : n, star (W.vecAtPoint γ i).2 * (W.vecAtPoint γ i).2 := by
    rw [← W.stdForm_vecAtPoint]
    simp [dotProduct, stdForm, Matrix.mulVec_diagonal, Prod.snd_sum]
  have h_prod_mem : ∑ i : n,
      star (finCoord (W.vecAtPoint γ) i) * finCoord (W.vecAtPoint γ) i ∈ Ô E :=
    sum_mem fun i _ ↦ mul_mem (star_mem_Ô (hγ i)) (hγ i)
  have h_fin_eq : (toAdele h).2 =
      (WeilData.α (E := E)).val * star (WeilData.α (E := E)).val *
        ∑ i : n, star (finCoord (W.vecAtPoint γ) i) * finCoord (W.vecAtPoint γ) i := by
    rw [h_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [finCoord, star_mul']
    have h1 : (WeilData.α (E := E)).val * (WeilData.α (E := E))⁻¹.val = 1 := Units.mul_inv _
    have h2 : star (WeilData.α (E := E)).val * star (WeilData.α (E := E))⁻¹.val = 1 := by
      simp [← star_mul']
    linear_combination -star (W.vecAtPoint γ i).2 * (W.vecAtPoint γ i).2 * h1 -
      star (W.vecAtPoint γ i).2 * (W.vecAtPoint γ i).2 * (WeilData.α (E := E)).val *
        (WeilData.α (E := E))⁻¹.val * h2
  have h_triv : ∀ d ∈ differentIdeal ℤ (NumberField.RingOfIntegers E),
      algebraMap E (𝔸f E) d * algebraMap E (𝔸f E) y ∈ Ô E := by
    intro d hd
    have h_diff (w : FinPlace E) :
        Valued.v ((algebraMap E (𝔸f E) d *
          (algebraMap E (𝔸f E) WeilData.j * (WeilData.α (E := E)).val *
            star (WeilData.α (E := E)).val)) w) ≤ 1 := by
      rw [finAdele_mul_apply, map_mul, WeilData.self_dual w]
      change Valued.v (algebraMap E (LocField w) d) * _ ≤ 1
      rw [v_algebraMap_eq_intValuation]
      have hd_le : w.intValuation d ≤
          WithZero.exp (-(multiplicity w.asIdeal (differentIdeal ℤ (NumberField.RingOfIntegers E)) : ℤ)) :=
        (w.intValuation_le_pow_iff_mem d _).2 <| Ideal.dvd_span_singleton.1 <|
          (pow_multiplicity_dvd _ _).trans (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hd))
      calc w.intValuation d * WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (NumberField.RingOfIntegers E)) : ℤ)
        _ ≤ WithZero.exp (-(multiplicity w.asIdeal (differentIdeal ℤ (NumberField.RingOfIntegers E)) : ℤ)) *
              WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (NumberField.RingOfIntegers E)) : ℤ) := by gcongr
        _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    have h_step : algebraMap E (𝔸f E) d *
        (algebraMap E (𝔸f E) WeilData.j * (WeilData.α (E := E)).val *
          star (WeilData.α (E := E)).val) ∈ Ô E := mem_Ô.2 h_diff
    have h_t1 : algebraMap E (𝔸f E) (WeilData.traceOne : E) ∈ Ô E :=
      algebraMap_mem_Ô.2 WeilData.isIntegral_traceOne
    have h_eq : algebraMap E (𝔸f E) d * algebraMap E (𝔸f E) y =
        -(algebraMap E (𝔸f E) (WeilData.traceOne : E) *
          (algebraMap E (𝔸f E) d *
            (algebraMap E (𝔸f E) WeilData.j * (WeilData.α (E := E)).val *
              star (WeilData.α (E := E)).val)) *
          ∑ i : n, star (finCoord (W.vecAtPoint γ) i) * finCoord (W.vecAtPoint γ) i) := by
      simp only [y, map_neg, map_mul, ← toAdele_apply_snd h, h_fin_eq]
      ring
    rw [h_eq]
    exact neg_mem (mul_mem (mul_mem h_t1 h_step) h_prod_mem)
  have h_psi : ψf E (algebraMap E (𝔸f E) y) = 1 := by
    simpa using forall_ψf_mul_eq_one_iff.2 h_triv 1 (one_mem _)
  rw [ψf_coe, fourierChar_eq_one_iff] at h_psi
  obtain ⟨m, hm⟩ := h_psi
  have h_coeff : -(WeilData.traceOne * WeilData.j : E) = (1 - WeilData.j) / 2 := by
    rw [WeilData.traceOne]
    field [WeilData.j_ne_zero]
  have h_place (w : NumberField.InfinitePlace E) :
      Φ w h = ∑ i : n, (‖(W.vecAtPoint γ i).1 w‖ ^ 2 : ℝ) := by
    rw [← toAdele_apply_fst, ← W.stdForm_vecAtPoint]
    simp [dotProduct, stdForm, Matrix.mulVec_diagonal, Prod.fst_sum, Complex.conj_mul']
  have h_j_re (w : NumberField.InfinitePlace E) : (Φ w (WeilData.j : E)).re = 0 := by
    have h_conj : (Φ w (star (WeilData.j : E))).re = (Φ w (-(WeilData.j : E))).re := by
      rw [WeilData.star_j]
    exact self_eq_neg.mp (by simpa [-WeilData.star_j] using h_conj)
  have h_y_re (w : NumberField.InfinitePlace E) :
      2 * (Φ w y).re = ∑ i : n, ‖(W.vecAtPoint γ i).1 w‖ ^ 2 := by
    have hy : y = ((1 - WeilData.j) / 2) * h := by
      simpa [y, mul_assoc] using congrArg (· * h) h_coeff
    rw [hy, map_mul, map_div₀, map_sub, map_one, map_ofNat, h_place]
    simp [Complex.mul_re, Complex.div_ofNat_re, h_j_re, -Complex.ofReal_pow]
  have h_int : (m : ℝ) = ‖W.archCoords γ‖ ^ 2 := by
    calc (m : ℝ) = ((Algebra.trace ℚ E y : ℚ) : ℝ) := hm.symm
      _ = ∑ w : NumberField.InfinitePlace E, 2 * (Φ w y).re := by
          exact_mod_cast trace_eq_sum_Φ y
      _ = ‖W.archCoords γ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, sum_prod_type]
          simp [h_y_re, archCoords]
  have hm_nonneg : 0 ≤ m := by
    have : (0 : ℝ) ≤ (m : ℝ) := h_int.symm ▸ sq_nonneg _
    exact_mod_cast this
  refine ⟨m.toNat, ?_⟩
  rw [← h_int]
  exact_mod_cast Int.toNat_of_nonneg hm_nonneg

/-- **Dimension-linear Gaussian bound on the translated unit vacuum:**
For any definite space `V` of rank `n` over ANY CM field `E` with `[WeilData E]` and any uniform
Gaussian rate lower bound `0 < a ≤ π * Im (Φ w j)` across all infinite places `w`,
`‖V.ω g V.vacElem y‖ ^ 2 ≤ (1 - exp (-a / 4)) ^ (-(2 * f * n + 1))`. -/
theorem Space.norm_omega_vac_sq_le {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] (V : Space E n 1) (g : G E (1 : n → ℤˣ)) (y : n → 𝔸 E)
    {a : ℝ} (ha : 0 < a) (hw : ∀ w : InfinitePlace E, a ≤ π * (Φ w (WeilData.j : E)).im) :
    ‖V.ω g V.vacElem y‖ ^ 2 ≤
      1 / (1 - Real.exp (-a / 4)) ^ (2 * (card (InfinitePlace E) * card n) + 1) := by
  classical
  let W := V.move g
  let S : Set (n → E) := {γ | ∀ i, finCoord (W.vecAtPoint γ) i ∈ Ô E}
  choose radius hr using fun γ : S ↦ exists_natCast_eq_norm_archCoords_sq W γ.property
  have hmass := gaussian_norm_sum_le (fun γ : S ↦ W.archCoords γ)
    radius (fun γ ↦ (hr γ).symm) (fun γ δ h ↦ by
      have hsub : ∀ i, finCoord (W.vecAtPoint (γ.val - δ.val)) i ∈ Ô E := fun i ↦ by
        simpa [finCoord, mul_sub] using sub_mem (γ.property i) (δ.property i)
      obtain ⟨m, hm⟩ := exists_natCast_eq_norm_archCoords_sq W hsub
      have h_pos : 0 < ‖W.archCoords (γ.val - δ.val)‖ := by
        obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
        exact norm_pos_iff.2 fun h_zero ↦ sub_ne_zero.2 (Subtype.val_injective.ne h) <|
          W.eq_zero_of_vecAtPoint_fst_eq_zero (w := w)
            (funext fun i ↦ congrArg (fun z : EuclideanSpace ℂ _ ↦ z (w, i)) h_zero)
      have hm_pos : 0 < m := by
        have : (0 : ℝ) < (m : ℝ) := hm.symm ▸ pow_pos h_pos 2
        exact_mod_cast this
      exact ⟨m, hm_pos, by simpa [map_sub] using hm.symm⟩) ha
  let f : 𝒮 V := V.ϱ y (V.ω g V.vacElem)
  have hcoeff (γ : n → E) : ‖V.dataInner f (V.ϱ (V.vecAtPoint γ) f)‖ ≤
      Function.extend Subtype.val (fun γ : S ↦ Real.exp (-a * ‖W.archCoords γ‖ ^ 2)) 0 γ := by
    have hmove : ‖V.dataInner f (V.ϱ (V.vecAtPoint γ) f)‖ = ‖vacuumFn (W.vecAtPoint γ)‖ := by
      rw [vecAtPoint_move, ← V.dataInner_omega_vacElem_rho]
      simp [f, rho_swap _ _ y, Heisenberg.norm_eq_one]
    rw [hmove, vacuumFn]
    by_cases hγ : γ ∈ S
    · rw [Subtype.val_injective.extend_apply (fun γ : S ↦ Real.exp (-a * ‖W.archCoords γ‖ ^ 2))
        (0 : (n → E) → ℝ) ⟨γ, hγ⟩]
      change ∀ i, _ ∈ Ô E at hγ
      rw [ite_eq_left hγ, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
      rw [EuclideanSpace.norm_sq_eq, sum_prod_type_right, neg_mul, Finset.mul_sum, neg_le_neg_iff]
      refine sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (hw w) (sq_nonneg _)
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨x, rfl⟩; exact hγ x.2), Pi.zero_apply]
      change ¬ ∀ i, _ ∈ Ô E at hγ
      rw [ite_eq_right hγ, mul_zero, norm_zero]
  have hseries : HasSum (fun γ : n → E ↦ V.dataInner f (V.ϱ (V.vecAtPoint γ) f))
      (V.θ f * starRingEnd ℂ (V.θ f)) := hasSum_dataInner ..
  calc
    ‖V.ω g V.vacElem y‖ ^ 2 = ‖V.θ f * starRingEnd ℂ (V.θ f)‖ := by
      rw [show V.ω g V.vacElem y = V.θ f from (theta_rho ..).symm]
      simp [sq]
    _ ≤ ∑' γ : S, Real.exp (-a * ‖W.archCoords γ‖ ^ 2) :=
      hseries.norm_le_of_bounded
        ((hasSum_extend_zero Subtype.val_injective).2 hmass.1.hasSum) hcoeff
    _ ≤ _ := by simpa [finrank_real_of_complex, finrank_euclideanSpace, card_prod] using hmass.2

end DimensionLinearVacuum

/-! ## 3. Two-space Galois law (`ScalesTranslationsTo`) and dimension-linear vacuum bound -/

section TwoSpaceGaloisLaw

variable {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
  {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- Two-space Galois law: a `σ`-semilinear map `L : 𝒮 V → 𝒮 V'` between Hermitian spaces over two
CM fields `(E, Φ, W)` and `(E', Φ', W')` (in particular, a field and its conjugate CM type `(E, σΦ, W')`)
moves finite translations by an additive map `β : 𝔸f E →+ 𝔸f E'`. -/
structure Space.ScalesTranslationsTo (V : Space E n s) (V' : Space E' n s) (σ : ℂ →+* ℂ)
    (β : 𝔸f E →+ 𝔸f E') (L : 𝒮 V →ₛₗ[σ] 𝒮 V') : Prop where
  /-- On the standard lattice, `σ` takes the phase of `x` to the phase of `β x`. -/
  map_semichar {x : n → 𝔸f E} (hx : x ∈ stdLattice E n) :
    σ (semichar x) = semichar (β ∘ x)
  /-- `L` maps the finite part into the finite part. -/
  map_mem {f : 𝒮 V} (hf : f ∈ V.finitePart) : L f ∈ V'.finitePart
  /-- On the finite part, `L (ϱ(finVec x) f) = ϱ'(finVec (β x)) (L f)`. -/
  map_rho {f : 𝒮 V} (hf : f ∈ V.finitePart) (x : n → 𝔸f E) :
    L (V.ϱ (finVec x) f) = V'.ϱ (finVec (β ∘ x)) (L f)

/-- Single-space `ScalesTranslations` is the specialization of `ScalesTranslationsTo` to `V' = V`
and `β = AddMonoidHom.mulLeft b`. -/
lemma Space.ScalesTranslations.to {V : Space E n s} {σ : ℂ →+* ℂ} {b : 𝔸f E}
    {L : 𝒮 V →ₛₗ[σ] 𝒮 V} (hL : V.ScalesTranslations σ b L) :
    V.ScalesTranslationsTo V σ (AddMonoidHom.mulLeft b) L := by
  have h_comp (x : n → 𝔸f E) : AddMonoidHom.mulLeft b ∘ x = b • x := rfl
  refine ⟨fun {x} _ ↦ ?_, hL.map_mem, fun hf x ↦ by rw [h_comp, hL.map_rho hf]⟩
  rw [h_comp]
  simp only [semichar, hL.map_selfDualAddChar, star_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  ring_nf

/-- Two-space finite Weil multiplier ratio `σ(Δ g / ‖Δ g‖²) / (Δ' g' / ‖Δ' g'‖²)`. -/
def multiplierRatioTo (σ : ℂ →+* ℂ) (g : Gf E n) (g' : Gf E' n) : ℂ :=
  σ (finMultiplier g / ‖finMultiplier g‖ ^ 2) / (finMultiplier g' / ‖finMultiplier g'‖ ^ 2)

private lemma omega_rho_finVec {V : Space E n s} (g : Gf E n) (x : n → 𝔸f E) (f : 𝒮 V) :
    V.ω (1, g) (V.ϱ (finVec x) f) = V.ϱ (finVec (g.val.val *ᵥ x)) (V.ω (1, g) f) := by
  rw [omega_rho, mulVec_finVec]
  rfl

private lemma semichar_mulVec (g : Gf E n) (x : n → 𝔸f E) :
    semichar (g.val.val *ᵥ x) = semichar x := by
  simp [semichar]

omit [WeilData E] [WeilData E'] in
private lemma exists_bijective_quotient_comap {β : 𝔸f E →+ 𝔸f E'} {g : Gf E n}
    {g' : Gf E' n} (hβ : ∀ x ∈ stdLattice E n, β ∘ x ∈ stdLattice E' n)
    (hβ_surj : ∀ y ∈ stdLattice E' n, ∃ x ∈ stdLattice E n, β ∘ x = y)
    (hβ_refl : ∀ x : n → 𝔸f E, β ∘ x ∈ stdLattice E' n → x ∈ stdLattice E n)
    (hg : ∀ x : n → 𝔸f E, β ∘ (g.val.val *ᵥ x) = g'.val.val *ᵥ (β ∘ x)) :
    ∃ perm : stdLattice E n ⧸
          ((stdLattice E n).comap g.val.val.mulVecLin).addSubgroupOf (stdLattice E n) →
        stdLattice E' n ⧸
          ((stdLattice E' n).comap g'.val.val.mulVecLin).addSubgroupOf (stdLattice E' n),
      Function.Bijective perm ∧ ∀ x : stdLattice E n,
        perm (QuotientAddGroup.mk x) = QuotientAddGroup.mk ⟨β ∘ x.val, hβ x.val x.2⟩ := by
  let Λ : AddSubgroup (n → 𝔸f E) := stdLattice E n
  let Λ₀ : AddSubgroup Λ := (Λ.comap g.val.val.mulVecLin).addSubgroupOf Λ
  let Λ' : AddSubgroup (n → 𝔸f E') := stdLattice E' n
  let Λ₀' : AddSubgroup Λ' := (Λ'.comap g'.val.val.mulVecLin).addSubgroupOf Λ'
  let φ : Λ →+ Λ' :=
    { toFun x := ⟨β ∘ x.val, hβ x.val x.2⟩
      map_zero' := Subtype.ext (funext fun _ ↦ map_zero β)
      map_add' x y := Subtype.ext (funext fun _ ↦ map_add β _ _) }
  have h_iff (x : Λ) : φ x ∈ Λ₀' ↔ x ∈ Λ₀ := by
    change g'.val.val *ᵥ (β ∘ x.val) ∈ Λ' ↔ g.val.val *ᵥ x.val ∈ Λ
    rw [← hg]
    exact ⟨hβ_refl _, hβ _⟩
  let perm : Λ ⧸ Λ₀ →+ Λ' ⧸ Λ₀' := QuotientAddGroup.map Λ₀ Λ₀' φ fun x hx ↦ (h_iff x).mpr hx
  refine ⟨perm, ⟨(injective_iff_map_eq_zero perm).mpr fun q hq ↦ ?_, fun q' ↦ ?_⟩, fun _ ↦ rfl⟩
  · induction q using QuotientAddGroup.induction_on with
    | H x =>
      have hq' : (QuotientAddGroup.mk (φ x) : Λ' ⧸ Λ₀') = 0 := hq
      exact (QuotientAddGroup.eq_zero_iff (N := Λ₀) x).mpr
        ((h_iff x).mp ((QuotientAddGroup.eq_zero_iff (N := Λ₀') (φ x)).mp hq'))
  · induction q' using QuotientAddGroup.induction_on with
    | H y =>
      obtain ⟨x, hx, hxy⟩ := hβ_surj y.val y.2
      exact ⟨QuotientAddGroup.mk ⟨x, hx⟩, congrArg QuotientAddGroup.mk (Subtype.ext hxy)⟩

lemma norm_finMultiplier_eq_of_comp_mulVec {β : 𝔸f E →+ 𝔸f E'} {g : Gf E n}
    {g' : Gf E' n} (hβ : ∀ x ∈ stdLattice E n, β ∘ x ∈ stdLattice E' n)
    (hβ_surj : ∀ y ∈ stdLattice E' n, ∃ x ∈ stdLattice E n, β ∘ x = y)
    (hβ_refl : ∀ x : n → 𝔸f E, β ∘ x ∈ stdLattice E' n → x ∈ stdLattice E n)
    (hg : ∀ x : n → 𝔸f E, β ∘ (g.val.val *ᵥ x) = g'.val.val *ᵥ (β ∘ x)) :
    ‖finMultiplier g‖ = ‖finMultiplier g'‖ := by
  obtain ⟨perm, h_bij, -⟩ := exists_bijective_quotient_comap hβ hβ_surj hβ_refl hg
  have h_sq : ‖finMultiplier g‖ ^ 2 = ‖finMultiplier g'‖ ^ 2 := by
    rw [norm_finMultiplier_sq, norm_finMultiplier_sq]
    exact congrArg Nat.cast (Nat.card_eq_of_bijective perm h_bij)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h_sq

lemma multiplierRatioTo_eq_div {β : 𝔸f E →+ 𝔸f E'} {g : Gf E n}
    {g' : Gf E' n} (hβ : ∀ x ∈ stdLattice E n, β ∘ x ∈ stdLattice E' n)
    (hβ_surj : ∀ y ∈ stdLattice E' n, ∃ x ∈ stdLattice E n, β ∘ x = y)
    (hβ_refl : ∀ x : n → 𝔸f E, β ∘ x ∈ stdLattice E' n → x ∈ stdLattice E n)
    (hg : ∀ x : n → 𝔸f E, β ∘ (g.val.val *ᵥ x) = g'.val.val *ᵥ (β ∘ x)) (σ : ℂ →+* ℂ) :
    multiplierRatioTo σ g g' = σ (finMultiplier g) / finMultiplier g' := by
  have h_index : σ ((‖finMultiplier g‖ : ℂ) ^ 2) = (‖finMultiplier g‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, norm_finMultiplier_sq, Complex.ofReal_natCast, map_natCast]
  have h_ne : (‖finMultiplier g'‖ : ℂ) ^ 2 ≠ 0 := by simpa using finMultiplier_ne_zero g'
  rw [multiplierRatioTo, map_div₀, h_index,
    norm_finMultiplier_eq_of_comp_mulVec hβ hβ_surj hβ_refl hg,
    div_div_div_cancel_right₀ h_ne]

/-- Under a lattice-preserving two-space intertwiner, the finite multiplier ratio has norm `1`. -/
theorem norm_multiplierRatioTo {β : 𝔸f E →+ 𝔸f E'} {g : Gf E n} {g' : Gf E' n}
    (hβ : ∀ x ∈ stdLattice E n, β ∘ x ∈ stdLattice E' n)
    (hβ_surj : ∀ y ∈ stdLattice E' n, ∃ x ∈ stdLattice E n, β ∘ x = y)
    (hβ_refl : ∀ x : n → 𝔸f E, β ∘ x ∈ stdLattice E' n → x ∈ stdLattice E n)
    (hg : ∀ x : n → 𝔸f E, β ∘ (g.val.val *ᵥ x) = g'.val.val *ᵥ (β ∘ x)) (σ : ℂ →+* ℂ) :
    ‖multiplierRatioTo σ g g'‖ = 1 := by
  have h_ne : ‖finMultiplier g‖ ≠ 0 := norm_ne_zero_iff.mpr (finMultiplier_ne_zero g)
  have h_sq_ratio : ‖multiplierRatio σ g‖ ^ 2 = 1 := by
    rw [← norm_pow, multiplierRatio_sq]
    simp [upsilonU1_hasWeight.norm_map_eq_one, _root_.funext_iff, Circle.norm_coe]
  have h_mratio : ‖multiplierRatio σ g‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h_sq_ratio
  have h_ratio : ‖σ (finMultiplier g)‖ = ‖finMultiplier g‖ := by
    rwa [multiplierRatio, norm_div, div_eq_one_iff_eq h_ne] at h_mratio
  rw [multiplierRatioTo_eq_div hβ hβ_surj hβ_refl hg, norm_div, h_ratio,
    norm_finMultiplier_eq_of_comp_mulVec hβ hβ_surj hβ_refl hg, div_self]
  rwa [← norm_finMultiplier_eq_of_comp_mulVec hβ hβ_surj hβ_refl hg]

namespace Space.ScalesTranslationsTo

variable {V : Space E n s} {V' : Space E' n s} {σ : ℂ →+* ℂ}
  {β : 𝔸f E →+ 𝔸f E'} {L : 𝒮 V →ₛₗ[σ] 𝒮 V'} {f : 𝒮 V}

lemma map_finHeisenbergOp (hL : V.ScalesTranslationsTo V' σ β L) (hf : f ∈ V.finitePart)
    (x : n → 𝔸f E) :
    L (V.finHeisenbergOp x f) = σ (semichar x) • V'.ϱ (finVec (β ∘ x)) (L f) := by
  simp only [finHeisenbergOp, _root_.smul_apply, map_smulₛₗ, hL.map_rho hf]

lemma map_finHeisenbergOp_of_mem (hL : V.ScalesTranslationsTo V' σ β L) (hf : f ∈ V.finitePart)
    {x : n → 𝔸f E} (hx : x ∈ stdLattice E n) :
    L (V.finHeisenbergOp x f) = V'.finHeisenbergOp (β ∘ x) (L f) := by
  rw [hL.map_finHeisenbergOp hf, hL.map_semichar hx]
  rfl

lemma exists_map_vacElem (hL : V.ScalesTranslationsTo V' σ β L)
    (hβ : ∀ y ∈ stdLattice E' n, ∃ x ∈ stdLattice E n, β ∘ x = y) :
    ∃ c : ℂ, L V.vacElem = c • V'.vacElem := by
  have h_fix (y : n → 𝔸f E') (hy : y ∈ stdLattice E' n) :
      V'.finHeisenbergOp y (L V.vacElem) = L V.vacElem := by
    obtain ⟨x, hx, rfl⟩ := hβ y hy
    rw [← hL.map_finHeisenbergOp_of_mem vacElem_mem_finitePart hx, finHeisenbergOp_vacElem hx]
  simpa [Prod.mk_one_one] using exists_eq_smul_omega_vacElem (g := 1)
    (hL.map_mem vacElem_mem_finitePart) (by simpa using h_fix)

lemma map_finHeisenbergOp_vacElem (hL : V.ScalesTranslationsTo V' σ β L) {c : ℂ}
    (hc : L V.vacElem = c • V'.vacElem) (x : n → 𝔸f E) :
    L (V.finHeisenbergOp x V.vacElem) =
      (c * σ (semichar x)) • V'.ϱ (finVec (β ∘ x)) V'.vacElem := by
  rw [hL.map_finHeisenbergOp vacElem_mem_finitePart, hc, map_smul, smul_smul, mul_comm]

theorem map_omega (hL : V.ScalesTranslationsTo V' σ β L)
    (hβ : ∀ x ∈ stdLattice E n, β ∘ x ∈ stdLattice E' n)
    (hβ_surj : ∀ y ∈ stdLattice E' n, ∃ x ∈ stdLattice E n, β ∘ x = y)
    (hβ_refl : ∀ x : n → 𝔸f E, β ∘ x ∈ stdLattice E' n → x ∈ stdLattice E n)
    {g : Gf E n} {g' : Gf E' n}
    (hg : ∀ x : n → 𝔸f E, β ∘ (g.val.val *ᵥ x) = g'.val.val *ᵥ (β ∘ x))
    (hf : f ∈ V.finitePart) :
    L (V.ω (1, g) f) = multiplierRatioTo σ g g' • V'.ω (1, g') (L f) := by
  obtain ⟨c, hc⟩ := hL.exists_map_vacElem hβ_surj
  let Λ : AddSubgroup (n → 𝔸f E) := stdLattice E n
  let Λ₀ : AddSubgroup Λ := (Λ.comap g.val.val.mulVecLin).addSubgroupOf Λ
  have h_finite : Finite (Λ ⧸ Λ₀) :=
    Nat.finite_of_card_ne_zero (isCompact_stdLattice.relIndex_ne_zero_add
      (isOpen_stdLattice.preimage (f := g.val.val.mulVec) (by fun_prop)))
  have h_term (x : Λ) : L (V.finHeisenbergOp (g.val.val *ᵥ x.val) V.vacElem) =
      c • V'.finHeisenbergOp (g'.val.val *ᵥ (β ∘ x.val)) V'.vacElem := by
    rw [hL.map_finHeisenbergOp_vacElem hc, semichar_mulVec, hL.map_semichar x.2, hg,
      ← semichar_mulVec g' (β ∘ x.val), mul_smul]
    rfl
  have h_sum : L (∑ᶠ q : Λ ⧸ Λ₀, V.finHeisenbergOp (g.val.val *ᵥ q.out.val) V.vacElem) =
      c • ∑ᶠ q : Λ ⧸ Λ₀, V'.finHeisenbergOp (g'.val.val *ᵥ (β ∘ q.out.val)) V'.vacElem := by
    simp only [map_finsum L (Set.toFinite _), h_term]
    rw [← smul_finsum]
  have h_finsum :
      ∑ᶠ q : Λ ⧸ Λ₀, V'.finHeisenbergOp (g'.val.val *ᵥ (β ∘ q.out.val)) V'.vacElem =
        ∑ᶠ q : stdLattice E' n ⧸
            ((stdLattice E' n).comap g'.val.val.mulVecLin).addSubgroupOf (stdLattice E' n),
          V'.finHeisenbergOp (g'.val.val *ᵥ q.out.val) V'.vacElem := by
    obtain ⟨perm, h_bij, h_mk⟩ := exists_bijective_quotient_comap hβ hβ_surj hβ_refl hg
    refine finsum_eq_of_bijective perm h_bij fun q ↦ ?_
    have h_rep : QuotientAddGroup.mk ⟨β ∘ q.out.val, hβ q.out.val q.out.2⟩ = perm q :=
      (h_mk q.out).symm.trans (congrArg perm q.out_eq')
    exact (V'.finHeisenbergOp_mulVec_out_vacElem h_rep).symm
  have h_ne : finMultiplier g' / (‖finMultiplier g'‖ : ℂ) ^ 2 ≠ 0 :=
    div_ne_zero (finMultiplier_ne_zero g') (by simpa using finMultiplier_ne_zero g')
  have h_vac : L (V.ω (1, g) V.vacElem) = multiplierRatioTo σ g g' • V'.ω (1, g') (L V.vacElem) := by
    rw [hc, map_smul, omega_vacElem_sum, omega_vacElem_sum, map_smulₛₗ, h_sum, h_finsum,
      smul_smul, smul_smul, smul_smul, multiplierRatioTo, mul_right_comm, div_mul_cancel₀ _ h_ne]
  induction hf using span_induction with
  | mem _ h_gen =>
    obtain ⟨x, rfl⟩ := h_gen
    rw [omega_finHeisenbergOp, hL.map_finHeisenbergOp
      (omega_mem_finitePart g vacElem_mem_finitePart), h_vac,
      hL.map_finHeisenbergOp vacElem_mem_finitePart, map_smul, map_smul, omega_rho_finVec,
      semichar_mulVec, hg, smul_comm]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx, smul_comm (σ r)]

lemma omega_inv_comp (hL : V.ScalesTranslationsTo V' σ β L) (u : unitary (𝔸f E')) :
    V.ScalesTranslationsTo V' σ ((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β)
      ((V'.ω (1, (scalarFin n u)⁻¹)).toLinearMap ∘ₛₗ L) := by
  have h_scalar (x : n → 𝔸f E) : (scalarFin n u)⁻¹.val.val *ᵥ (β ∘ x) =
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x := by
    rw [← map_inv, scalarFin_mulVec]
    rfl
  refine ⟨fun {x} hx ↦ ?_, fun hf ↦ omega_mem_finitePart _ (hL.map_mem hf), fun {f} hf x ↦ ?_⟩
  · rw [← h_scalar, semichar_mulVec, hL.map_semichar hx]
  · change V'.ω (1, (scalarFin n u)⁻¹) (L (V.ϱ (finVec x) f)) =
      V'.ϱ (finVec _) (V'.ω (1, (scalarFin n u)⁻¹) (L f))
    rw [hL.map_rho hf, omega_rho_finVec, h_scalar]

theorem map_omega_of_unitary (hL : V.ScalesTranslationsTo V' σ β L) (u : unitary (𝔸f E'))
    (hβ : ∀ x ∈ stdLattice E n,
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x ∈ stdLattice E' n)
    (hβ_surj : ∀ y ∈ stdLattice E' n, ∃ x ∈ stdLattice E n,
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x = y)
    (hβ_refl : ∀ x : n → 𝔸f E,
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x ∈ stdLattice E' n →
        x ∈ stdLattice E n)
    {g : Gf E n} {g' : Gf E' n}
    (hg : ∀ x : n → 𝔸f E, β ∘ (g.val.val *ᵥ x) = g'.val.val *ᵥ (β ∘ x))
    (hf : f ∈ V.finitePart) :
    L (V.ω (1, g) f) = multiplierRatioTo σ g g' • V'.ω (1, g') (L f) := by
  have hg₀ (x : n → 𝔸f E) :
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ (g.val.val *ᵥ x) =
        g'.val.val *ᵥ (⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x) := by
    have h_smul (y : n → 𝔸f E) :
        ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ y =
          (u⁻¹ : unitary (𝔸f E')).val • (β ∘ y) := rfl
    rw [h_smul, h_smul, hg, mulVec_smul]
  have h_unit : V'.ω (1, (scalarFin n u)⁻¹) (L (V.ω (1, g) f)) =
      multiplierRatioTo σ g g' • V'.ω (1, g') (V'.ω (1, (scalarFin n u)⁻¹) (L f)) :=
    (hL.omega_inv_comp u).map_omega hβ hβ_surj hβ_refl hg₀ hf
  simpa [rep_apply_apply, (Seesaw.commute_scalarFin g').left_comm, Prod.mk_one_one] using
    congrArg (V'.ω (1, scalarFin n u)) h_unit

/-- **Two-space dimension-linear bound on conjugated translates of a scaled vacuum:**
Combines `ScalesTranslationsTo.map_omega_of_unitary`, `norm_multiplierRatioTo`,
`norm_dataInner_self_le_of_finVec`, and `norm_omega_vac_sq_le` across two CM types / Weil data. -/
theorem norm_map_smul_vac_sq_le {V : Space E n 1} {V' : Space E' n 1} [V'.IsStd]
    {σ : ℂ →+* ℂ} {β : 𝔸f E →+ 𝔸f E'} {L : 𝒮 V →ₛₗ[σ] 𝒮 V'}
    (hL : V.ScalesTranslationsTo V' σ β L) (u : unitary (𝔸f E'))
    (hβ : ∀ x ∈ stdLattice E n,
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x ∈ stdLattice E' n)
    (hβ_surj : ∀ y ∈ stdLattice E' n, ∃ x ∈ stdLattice E n,
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x = y)
    (hβ_refl : ∀ x : n → 𝔸f E,
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x ∈ stdLattice E' n →
        x ∈ stdLattice E n)
    {φ : Gf E n → Gf E' n}
    (hφ : ∀ (g : Gf E n) (x : n → 𝔸f E), β ∘ (g.val.val *ᵥ x) = (φ g).val.val *ᵥ (β ∘ x))
    (c : ℂ) {M : ℝ} (hM : ∀ v : n → 𝔸f E', ‖L (c • V.vacElem) (finVec v)‖ ≤ M)
    {a : ℝ} (ha : 0 < a) (hw : ∀ w : InfinitePlace E', a ≤ π * (Φ w (WeilData.j : E')).im)
    (x : n → 𝔸f E) (g : Gf E n) (y : n → 𝔸 E') :
    ‖L (V.ϱ (finVec x) (V.ω (1, g) (c • V.vacElem))) y‖ ^ 2 ≤
      M ^ 2 * (1 / (1 - Real.exp (-a / 4)) ^ (2 * (card (InfinitePlace E') * card n) + 1)) := by
  obtain ⟨d, hd⟩ := (hL.omega_inv_comp u).exists_map_vacElem hβ_surj
  have hvac : L V.vacElem = d • V'.ω (1, scalarFin n u) V'.vacElem := by
    simpa [rep_apply_apply, Prod.mk_one_one] using congrArg (V'.ω (1, scalarFin n u)) hd
  have hφ₀ (x : n → 𝔸f E) :
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ (g.val.val *ᵥ x) =
        (φ g).val.val *ᵥ (⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x) := by
    have h_smul (y : n → 𝔸f E) :
        ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ y =
          (u⁻¹ : unitary (𝔸f E')).val • (β ∘ y) := rfl
    rw [h_smul, h_smul, hφ, mulVec_smul]
  have h_ratio : ‖multiplierRatioTo σ g (φ g)‖ = 1 :=
    norm_multiplierRatioTo hβ hβ_surj hβ_refl hφ₀ σ
  let z := σ c * d
  have himage : L (c • V.vacElem) = z • V'.ω (1, scalarFin n u) V'.vacElem := by
    simp [z, hvac, smul_smul]
  have hz : ‖z‖ ^ 2 ≤ M ^ 2 := by
    have h := V'.norm_dataInner_self_le_of_finVec hM
    simpa [himage, sq] using h
  have hmem := V.finitePart.smul_mem c V.vacElem_mem_finitePart
  calc
    _ = ‖z‖ ^ 2 * ‖V'.ω (1, φ g * scalarFin n u) V'.vacElem (y + finVec (β ∘ x))‖ ^ 2 := by
      rw [hL.map_rho (omega_mem_finitePart g hmem),
        hL.map_omega_of_unitary u hβ hβ_surj hβ_refl (hφ g) hmem, himage]
      simp [h_ratio, rep_apply_apply, Heisenberg.norm_eq_one, mul_pow]
    _ ≤ _ := mul_le_mul hz (V'.norm_omega_vac_sq_le _ _ ha hw) (sq_nonneg _) (sq_nonneg _)

end Space.ScalesTranslationsTo

end TwoSpaceGaloisLaw

/-! ## 4. Two-space, per-place jet conjugation and Proposition K-S Cauchy bound -/

section TwoSpacePerPlaceJets

variable {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']

/-- **Two-space, per-place jet conjugation** (`Theorem S (S2)` / `H7 (c')`):
Replaces single-space, single-scalar `Parameters.IsJetConjugation` on intrinsic hosts with `[k : ℚ] > 1`. -/
structure Space.IsJetConjugationToPi {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space E n ε) (V' : Space E' n ε) (σ : ℂ →+* ℂ)
    (e : InfinitePlace E ≃ InfinitePlace E')
    (s : InfinitePlace E → ℂ) (s' : InfinitePlace E' → ℂ)
    (β : 𝔸f E →+ 𝔸f E') (L : 𝒮 V →ₛₗ[σ] 𝒮 V') : Prop where
  /-- `L` moves finite translations from `V` to `V'` by `β`. -/
  scalesTranslations : V.ScalesTranslationsTo V' σ β L
  /-- On `V.finitePart`, `σ` maps the per-place jet series at `s` to that of `L f` at `s'`,
  renaming places along `e`. -/
  isJetConjugate : ∀ f ∈ V.finitePart, IsJetConjugateToPi σ e s s' f (L f)

/-- A per-place factor `c : InfinitePlace E → ℂ` in `V.jetSeriesPi (c * s)` moves into the
differential operator as `aeval (fun x ↦ c x.1 • X x) Q`. -/
lemma Space.jet_jetSeriesPi_mul {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
    (V : Space E ι ε) (c s : InfinitePlace E → ℂ)
    (Q : MvPolynomial (InfinitePlace E × ι) ℂ) (F : 𝒮 V) :
    jet ℂ Q (V.jetSeriesPi (fun τ ↦ c τ * s τ) F) =
      jet ℂ (aeval (fun x : InfinitePlace E × ι ↦ c x.1 • X x) Q) (V.jetSeriesPi s F) := by
  have h_scale :
      bind₁ (fun x : InfinitePlace E × ι ↦ (c x.1 * s x.1) • X x) Q =
        bind₁ (fun x : InfinitePlace E × ι ↦ s x.1 • X x)
          (aeval (fun x : InfinitePlace E × ι ↦ c x.1 • X x) Q) := by
    rw [Q.as_sum]
    simp [monomial_eq, ← C_mul', mul_assoc]
  rw [jet_jetSeriesPi_eq_theta, jet_jetSeriesPi_eq_theta, aeval_eq_bind₁, aeval_eq_bind₁, h_scale]

/-- **Two-space, per-place Gaussian integral representation of conjugate jets:**
Generalizes `Space.map_jet_eq_integral` to two spaces `(V, V')` over `(E, E')` and per-place scales
`(s, s')`. -/
lemma Space.map_jet_jetSeriesPi_eq_integral {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
    (hε : ε = 1) {V : Space E ι ε} {V' : Space E' ι ε} {σ : ℂ →+* ℂ}
    {e : InfinitePlace E ≃ InfinitePlace E'}
    {s : InfinitePlace E → ℂ} {s' : InfinitePlace E' → ℂ} {F : 𝒮 V} {F' : 𝒮 V'}
    (h_conj : IsJetConjugateToPi σ e s s' F F') (Q : MvPolynomial (InfinitePlace E × ι) ℂ) :
    σ (jet ℂ Q (V.jetSeriesPi s F)) =
      ∫ y : InfinitePlace E' × ι → ℂ,
        eval (fun x ↦ s' x.1 * star (y x)) (rename (Prod.map e id) (Q.map σ)) *
          realVac y * F' (realVec y) ∂normalizedVolume (InfinitePlace E' × ι) := by
  subst hε
  set Q' := rename (Prod.map e id) (Q.map σ)
  have h_rename : rename (Prod.map e.symm id) Q' = Q.map σ := by
    simp [Q', Prod.map_comp_map]
  have h_jet : σ (jet ℂ Q (V.jetSeriesPi s F)) = jet ℂ Q' (V'.jetSeriesPi s' F') :=
    calc _ = jet ℂ (Q.map σ) ((V'.jetSeriesPi s' F').rename (Prod.map e.symm id)) := by
          rw [← h_conj]
          exact map_jet σ _ _
      _ = jet ℂ Q' (V'.jetSeriesPi s' F') :=
          jet_rename (e.symm.prodCongr (Equiv.refl ι)).toEmbedding h_rename _
  rw [h_jet, jet_jetSeriesPi_eq_theta, theta_integrated]
  congr! 2 with y
  rw [polyVector_apply, Q'.as_sum]
  simp [monomial_eq, ← C_mul', holomorphicCoord_eq, realSigns]

private lemma norm_integral_normalizedVolume_le' {ι : Type} [Fintype ι] [DecidableEq ι] {a C : ℝ}
    (ha : 0 < a) {f : (ι → ℂ) → ℂ}
    (hf : ∀ y : ι → ℂ, ‖f y‖ ≤ C * Real.exp (-a⁻¹ * ∑ i : ι, ‖y i‖ ^ 2)) :
    ‖∫ y : ι → ℂ, f y ∂normalizedVolume ι‖ ≤ C * a ^ card ι := by
  have h_int : ∫ y : ι → ℂ, Real.exp (-a⁻¹ * ∑ i : ι, ‖y i‖ ^ 2) ∂normalizedVolume ι = a ^ card ι := by
    rw [normalizedVolume, integral_smul_nnreal_measure,
      HasGaussianIntegral.integral_exp_eq (by positivity)]
    simp [NNReal.smul_def, mul_pow, Real.pi_ne_zero]
  rw [← h_int, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (.const_mul ?_ C) (.of_forall hf)
  exact .of_integral_ne_zero (h_int.trans_ne (by positivity))

/-- **Two-space, per-place Cauchy estimate (Proposition K-S core):**
For ANY two definite spaces `(V, V')` over `(E, E')`, per-place scales `c, s : InfinitePlace E → ℂ`,
`s' : InfinitePlace E' → ℂ` satisfying `∀ τ, ‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2 ≤ T` (e.g.
`c τ = τ(π_M)` and `‖s' (e τ)‖² ≤ e^{2ε} / Ω_F` from Theorem S (S3)), and any `F, F'` with
`IsJetConjugateToPi σ e s s' F F'` and `‖F' (realVec y)‖ ≤ exp M`, every polynomial `Q` with
conjugate exponential growth `‖σ (eval z Q)‖ ≤ A * exp (w + L R)` on `∑ ‖σ (z i)‖² ≤ T (2 L + 2) R`
satisfies `‖σ (jet ℂ Q (V.jetSeriesPi (c * s) F))‖ ≤ exp (M + w) * (2 L + 2) ^ card (Φ × ι) * A`. -/
theorem Space.norm_jet_jetSeriesPi_le_of_isJetConjugateToPi {ι : Type} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} (hε : ε = 1) {V : Space E ι ε} {V' : Space E' ι ε} {σ : ℂ ≃+* ℂ}
    {e : InfinitePlace E ≃ InfinitePlace E'}
    {c s : InfinitePlace E → ℂ} {s' : InfinitePlace E' → ℂ} {F : 𝒮 V} {F' : 𝒮 V'}
    (h_conj : IsJetConjugateToPi (σ : ℂ →+* ℂ) e s s' F F')
    {M : ℝ} (hF' : ∀ y : InfinitePlace E' × ι → ℂ, ‖F' (realVec y)‖ ≤ Real.exp M)
    {Q : MvPolynomial (InfinitePlace E × ι) ℂ} {L : ℕ} {w A T : ℝ}
    (hT : ∀ τ : InfinitePlace E, ‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2 ≤ T)
    (hQ : ∀ (z : InfinitePlace E × ι → ℂ) (R : ℝ),
      ∑ i, ‖σ (z i)‖ ^ 2 ≤ T * (2 * L + 2) * R → ‖σ (eval z Q)‖ ≤ A * Real.exp (w + L * R)) :
    ‖σ (jet ℂ Q (V.jetSeriesPi (fun τ ↦ c τ * s τ) F))‖ ≤
      Real.exp (M + w) * (2 * L + 2) ^ card (InfinitePlace E × ι) * A := by
  let Q' : MvPolynomial (InfinitePlace E' × ι) ℂ :=
    rename (Prod.map e id)
      (MvPolynomial.map (σ : ℂ →+* ℂ) (aeval (fun x : InfinitePlace E × ι ↦ c x.1 • X x) Q))
  have h_integrand (y : InfinitePlace E' × ι → ℂ) :
      ‖eval (fun x ↦ s' x.1 * star (y x)) Q' * realVac y * F' (realVec y)‖ ≤
        A * Real.exp (M + w) * Real.exp (-(2 * L + 2 : ℝ)⁻¹ * ∑ i, ‖y i‖ ^ 2) := by
    let e_prod : InfinitePlace E × ι ≃ InfinitePlace E' × ι := e.prodCongr (Equiv.refl ι)
    let z : InfinitePlace E × ι → ℂ :=
      fun i ↦ c i.1 * σ.symm (s' (e i.1) * star (y (e_prod i)))
    set N : ℝ := ∑ i, ‖y i‖ ^ 2
    have h_eval : eval (fun x ↦ s' x.1 * star (y x)) Q' = σ (eval z Q) := by
      unfold Q'
      rw [Q.as_sum]
      simp [z, e_prod, monomial_eq, ← C_mul']
    have hz : ∑ i, ‖σ (z i)‖ ^ 2 ≤ T * (2 * L + 2) * (N / (2 * L + 2)) := by
      have h_term (i : InfinitePlace E × ι) :
          ‖σ (z i)‖ ^ 2 ≤ T * ‖y (e_prod i)‖ ^ 2 := by
        have h1 : ‖σ (z i)‖ ^ 2 = (‖σ (c i.1)‖ ^ 2 * ‖s' (e i.1)‖ ^ 2) * ‖y (e_prod i)‖ ^ 2 := by
          simp [z, mul_pow, mul_assoc]
        rw [h1]
        exact mul_le_mul_of_nonneg_right (hT i.1) (sq_nonneg _)
      calc ∑ i, ‖σ (z i)‖ ^ 2
        _ ≤ ∑ i, T * ‖y (e_prod i)‖ ^ 2 := sum_le_sum fun i _ ↦ h_term i
        _ = T * ∑ i, ‖y (e_prod i)‖ ^ 2 := (mul_sum _ _ _).symm
        _ = T * N := by rw [e_prod.sum_comp fun i ↦ ‖y i‖ ^ 2]
        _ = T * (2 * L + 2) * (N / (2 * L + 2)) := by field
    have h_vac : ‖realVac y‖ = Real.exp (-N / 2) := by
      rw [realVac, star_dotProduct_self_eq_sum, Complex.norm_exp]
      norm_cast
    calc ‖eval (fun x ↦ s' x.1 * star (y x)) Q' * realVac y * F' (realVec y)‖
      _ ≤ A * Real.exp (w + L * (N / (2 * L + 2))) * Real.exp (-N / 2) * Real.exp M := by
          grw [norm_mul₃_le, hF' y, h_eval, hQ z _ hz, h_vac]
      _ = A * Real.exp (M + w) * Real.exp (-(2 * L + 2 : ℝ)⁻¹ * N) := by
          simp only [mul_assoc, ← Real.exp_add]
          congr 2
          field
  have h_card : card (InfinitePlace E' × ι) = card (InfinitePlace E × ι) := by
    simpa [card_prod] using congrArg (· * card ι) (Fintype.card_congr e.symm)
  calc ‖σ (jet ℂ Q (V.jetSeriesPi (fun τ ↦ c τ * s τ) F))‖
    _ = ‖∫ y : InfinitePlace E' × ι → ℂ,
          eval (fun x ↦ s' x.1 * star (y x)) Q' * realVac y * F' (realVec y)
            ∂normalizedVolume (InfinitePlace E' × ι)‖ := by
        rw [V.jet_jetSeriesPi_mul]
        exact congrArg norm (Space.map_jet_jetSeriesPi_eq_integral hε h_conj _)
    _ ≤ A * Real.exp (M + w) * (2 * L + 2) ^ card (InfinitePlace E' × ι) :=
        norm_integral_normalizedVolume_le' (by positivity) h_integrand
    _ = Real.exp (M + w) * (2 * L + 2) ^ card (InfinitePlace E × ι) * A := by
        rw [h_card]; ring

private lemma norm_map_smul_vac_sq_le_of_eq {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (hε : ε = 1) {V : Space E n ε} {V' : Space E' n ε} [V'.IsStd]
    {σ : ℂ →+* ℂ} {β : 𝔸f E →+ 𝔸f E'} {L : 𝒮 V →ₛₗ[σ] 𝒮 V'}
    (hL : V.ScalesTranslationsTo V' σ β L) (u : unitary (𝔸f E'))
    (hβ : ∀ x ∈ stdLattice E n,
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x ∈ stdLattice E' n)
    (hβ_surj : ∀ y ∈ stdLattice E' n, ∃ x ∈ stdLattice E n,
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x = y)
    (hβ_refl : ∀ x : n → 𝔸f E,
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x ∈ stdLattice E' n →
        x ∈ stdLattice E n)
    {φ : Gf E n → Gf E' n}
    (hφ : ∀ (g : Gf E n) (x : n → 𝔸f E), β ∘ (g.val.val *ᵥ x) = (φ g).val.val *ᵥ (β ∘ x))
    (c : ℂ) {M : ℝ} (hM : ∀ v : n → 𝔸f E', ‖L (c • V.vacElem) (finVec v)‖ ≤ M)
    {a : ℝ} (ha : 0 < a) (hw : ∀ w : InfinitePlace E', a ≤ π * (Φ w (WeilData.j : E')).im)
    (x : n → 𝔸f E) (g : Gf E n) (y : n → 𝔸 E') :
    ‖L (V.ϱ (finVec x) (V.ω (1, g) (c • V.vacElem))) y‖ ^ 2 ≤
      M ^ 2 * (1 / (1 - Real.exp (-a / 4)) ^ (2 * (card (InfinitePlace E') * card n) + 1)) := by
  subst hε
  exact hL.norm_map_smul_vac_sq_le u hβ hβ_surj hβ_refl hφ c hM ha hw x g y

/-- Shared finite-Heisenberg + `pairWeil` triangle inequality: given a uniform per-translate jet
bound `C * A` (`0 ≤ C * A`) for every `(x, k)`, bounds the `σ`-conjugate of the jet of `pairWeil`
on any finite linear combination `∑ r x • finHeisenbergOp x (c₀ • vacElem)`. -/
private lemma pairWeil_finHeisenbergOp_jet_sum_le
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {ea eb : InfinitePlace E → ℤ} {a_ch b_ch : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a_ch ea ψ] [AutChar.HasWeight b_ch eb ψ']
    {σ : ℂ ≃+* ℂ} {s_sc : InfinitePlace E → ℂ} (c₀ : ℂ)
    (r : (n' × n → 𝔸f E) →₀ ℂ) {B : ℝ} (hB : ∑ x ∈ r.support, ‖σ (r x)‖ ≤ B)
    (g : Gf E n) (h : Gf E n')
    {Q : MvPolynomial (InfinitePlace E × n' × n) ℂ} {C A : ℝ}
    (hCA : 0 ≤ C * A)
    (h_one : ∀ (x : n' × n → 𝔸f E) (k : Gf E (n' × n)),
      ‖σ (jet ℂ Q (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi s_sc
        (((stdSpace E n).hom (stdSpace E n')).ϱ (finVec x)
          (((stdSpace E n).hom (stdSpace E n')).ω (1, k)
            (c₀ • ((stdSpace E n).hom (stdSpace E n')).vacElem)))))‖ ≤ C * A) :
    ‖σ (jet ℂ Q (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi s_sc
        (pairWeil (stdSpace E n) (stdSpace E n') a_ch b_ch ((1, g), 1, h)
          (∑ x ∈ r.support, r x •
            ((stdSpace E n).hom (stdSpace E n')).finHeisenbergOp x
              (c₀ • ((stdSpace E n).hom (stdSpace E n')).vacElem)))))‖ ≤
      B * C * A := by
  let V := (stdSpace E n).hom (stdSpace E n')
  let p : G E (1 : n → ℤˣ) × G E (1 : n' → ℤˣ) := ((1, g), 1, h)
  let W := pairWeil (stdSpace E n) (stdSpace E n') a_ch b_ch p
  have h_term (x : n' × n → 𝔸f E) :
      ‖σ (jet ℂ Q (V.jetSeriesPi s_sc (W (V.finHeisenbergOp x (c₀ • V.vacElem)))))‖ ≤ C * A := by
    let k : Gf E (n' × n) := (G.onHom p).2
    obtain ⟨ζ, hζ, h_fin⟩ := V.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho (k.val.val *ᵥ x)
    have h_move : W (V.finHeisenbergOp x (c₀ • V.vacElem)) =
        (pairChar a_ch b_ch p * ζ) •
          V.ϱ (finVec (k.val.val *ᵥ x)) (V.ω (1, k) (c₀ • V.vacElem)) := by
      rw [show W = pairWeil (stdSpace E n) (stdSpace E n') a_ch b_ch p from rfl,
        pairWeil_apply, G.onHom_fin, omega_finHeisenbergOp, h_fin, mul_smul]
      rfl
    have h_char : ‖σ (pairChar a_ch b_ch p)‖ = 1 := by
      simp [p, pairChar_apply, AutChar.HasWeight.norm_map_eq_one, _root_.funext_iff]
    have h_unit : ‖σ (pairChar a_ch b_ch p * ζ)‖ = 1 := by
      rw [map_mul, norm_mul, h_char, one_mul]
      exact (MonoidHom.isOfFinOrder (σ : ℂ →* ℂ) hζ).norm_eq_one
    rw [h_move, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul, h_unit, one_mul]
    exact h_one _ k
  calc
    _ = ‖∑ x ∈ r.support, σ (r x) *
          σ (jet ℂ Q (V.jetSeriesPi s_sc (W (V.finHeisenbergOp x (c₀ • V.vacElem)))))‖ := by
        change ‖σ (jet ℂ Q (V.jetSeriesPi s_sc
          (W (∑ x ∈ r.support, r x • V.finHeisenbergOp x (c₀ • V.vacElem)))))‖ = _
        simp only [map_sum, map_smul, smul_eq_mul, map_mul]
    _ ≤ ∑ x ∈ r.support, ‖σ (r x)‖ * (C * A) :=
        norm_sum_le_of_le _ fun x _ ↦ by grw [norm_mul, h_term]
    _ ≤ B * (C * A) := by grw [← sum_mul, hB]
    _ = B * C * A := by rw [mul_assoc B]

/-- **End-to-end two-space, per-place jet bound (Proposition K-S + Proposition V):**
For a finite combination `∑ r x • finHeisenbergOp x (c₀ • vacElem)` on `Hom(stdSpace E n, stdSpace E n')`
moved by `pairWeil`, given ANY two-space per-place jet conjugation `IsJetConjugationToPi` to a
conjugate CM type `(E', Φ', W')` with Gaussian rate `a > 0`, finite vacuum bound `M₀`, and per-place
scale bound `∀ τ, ‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2 ≤ T`, every polynomial `Q` with conjugate
exponential growth `(T, L, w, A)` satisfies the dimension-linear two-space bound. -/
theorem Space.norm_jet_sum_finHeisenbergOp_jetSeriesPi_le
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {ea eb : InfinitePlace E → ℤ} {a_ch b_ch : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a_ch ea ψ] [AutChar.HasWeight b_ch eb ψ']
    {V' : Space E' (n' × n) (homSigns 1 1)}
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {c s : InfinitePlace E → ℂ} {s' : InfinitePlace E' → ℂ}
    {β : 𝔸f E →+ 𝔸f E'} {Λ : 𝒮 ((stdSpace E n).hom (stdSpace E n')) →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V'}
    (hΛ : ((stdSpace E n).hom (stdSpace E n')).IsJetConjugationToPi V' (σ : ℂ →+* ℂ) e s s' β Λ)
    (u : unitary (𝔸f E'))
    (hβ : ∀ x ∈ stdLattice E (n' × n),
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x ∈ stdLattice E' (n' × n))
    (hβ_surj : ∀ y ∈ stdLattice E' (n' × n), ∃ x ∈ stdLattice E (n' × n),
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x = y)
    (hβ_refl : ∀ x : n' × n → 𝔸f E,
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x ∈ stdLattice E' (n' × n) →
        x ∈ stdLattice E (n' × n))
    {φ : Gf E (n' × n) → Gf E' (n' × n)}
    (hφ : ∀ (g : Gf E (n' × n)) (x : n' × n → 𝔸f E),
      β ∘ (g.val.val *ᵥ x) = (φ g).val.val *ᵥ (β ∘ x))
    [V'.IsStd]
    (c₀ : ℂ) {M₀ a_rate M : ℝ}
    (hM₀ : ∀ v : n' × n → 𝔸f E',
      ‖Λ (c₀ • ((stdSpace E n).hom (stdSpace E n')).vacElem) (finVec v)‖ ≤ M₀)
    (ha_rate : 0 < a_rate)
    (hw_rate : ∀ w : InfinitePlace E', a_rate ≤ π * (Φ w (WeilData.j : E')).im)
    (hM_sq : M₀ ^ 2 *
        (1 / (1 - Real.exp (-a_rate / 4)) ^ (2 * (card (InfinitePlace E') * card (n' × n)) + 1)) ≤
      Real.exp M ^ 2)
    (r : (n' × n → 𝔸f E) →₀ ℂ) {B : ℝ} (hB : ∑ x ∈ r.support, ‖σ (r x)‖ ≤ B)
    (g : Gf E n) (h : Gf E n')
    {Q : MvPolynomial (InfinitePlace E × n' × n) ℂ} {L : ℕ} {w A T : ℝ}
    (hT : ∀ τ : InfinitePlace E, ‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2 ≤ T)
    (hQ : ∀ (z : InfinitePlace E × n' × n → ℂ) (R : ℝ),
      ∑ i, ‖σ (z i)‖ ^ 2 ≤ T * (2 * L + 2) * R → ‖σ (eval z Q)‖ ≤ A * Real.exp (w + L * R)) :
    ‖σ (jet ℂ Q (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi (fun τ ↦ c τ * s τ)
        (pairWeil (stdSpace E n) (stdSpace E n') a_ch b_ch ((1, g), 1, h)
          (∑ x ∈ r.support, r x •
            ((stdSpace E n).hom (stdSpace E n')).finHeisenbergOp x
              (c₀ • ((stdSpace E n).hom (stdSpace E n')).vacElem)))))‖ ≤
      B * (Real.exp (M + w) * (2 * L + 2) ^ card (InfinitePlace E × n' × n)) * A := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (by simpa using hQ 0 0 (by simp))) (Real.exp_pos w)
  have hε : homSigns (1 : n → ℤˣ) (1 : n' → ℤˣ) = 1 := by ext; simp [homSigns, pairSign]
  refine pairWeil_finHeisenbergOp_jet_sum_le c₀ r hB g h (by positivity) fun x k ↦ ?_
  have h_mem := rho_finVec_mem_finitePart x (omega_mem_finitePart k
    (((stdSpace E n).hom (stdSpace E n')).finitePart.smul_mem c₀
      ((stdSpace E n).hom (stdSpace E n')).vacElem_mem_finitePart))
  exact Space.norm_jet_jetSeriesPi_le_of_isJetConjugateToPi hε (hΛ.isJetConjugate _ h_mem)
    (fun y ↦ le_of_sq_le_sq
      ((norm_map_smul_vac_sq_le_of_eq hε hΛ.scalesTranslations u hβ hβ_surj hβ_refl hφ c₀ hM₀
        ha_rate hw_rate x k (realVec y)).trans hM_sq)
      (Real.exp_nonneg M))
    hT hQ

/-! ## 5. Exact per-place Schur growth and two-space per-place Schur-jet Gram bound -/

/-- **Per-place weighted monomial growth (Codex PR `#1426`, `physical-theta-coordinate-transport.md` §3 eq. (9)):**
Retains individual per-place log-scale summands `u τ` with ZERO `max_τ` loss: if
`∑ τ, ∑ i ∈ I, exp (-u τ) * ρ τ i ≤ (2 L + 2) * R`, then
`√(∏ τ, ∏ i ∈ I, (ρ τ i) ^ l (τ, i)) ≤ exp ((∑ τ, ∑ i ∈ I, (l/L + log l! + l * u τ)) / 2 + L R)`. -/
lemma sqrt_prod_pow_le_exp_pi {Φ : Type*} [Fintype Φ] (I : Finset ℕ) (ρ : Φ → ℕ → NNReal)
    (l : Φ × ℕ → ℕ) {L R : ℝ} (u : Φ → ℝ) (hL : 0 < L)
    (h_sum : ∑ τ : Φ, ∑ i ∈ I, Real.exp (-u τ) * (ρ τ i : ℝ) ≤ (2 * L + 2) * R) :
    √(∏ τ : Φ, ∏ i ∈ I, (ρ τ i : ℝ) ^ l (τ, i)) ≤
      Real.exp ((∑ τ : Φ, ∑ i ∈ I,
        (l (τ, i) / L + Real.log (l (τ, i)).factorial + l (τ, i) * u τ)) / 2 + L * R) := by
  set S : ℝ := ∑ τ : Φ, ∑ i ∈ I, Real.exp (-u τ) * (ρ τ i : ℝ) with hS
  have h_tail : S / Real.exp L⁻¹ ≤ 2 * (L * R) :=
    calc S / Real.exp L⁻¹
      _ ≤ (2 * L + 2) * R / (L⁻¹ + 1) := by
          grw [← Real.add_one_le_exp L⁻¹, h_sum]
      _ = 2 * (L * R) := by field
  set w : ℝ := ∑ τ : Φ, ∑ i ∈ I,
    (l (τ, i) / L + Real.log (l (τ, i)).factorial + l (τ, i) * u τ) with hw
  have h_term (τ : Φ) (i : ℕ) :
      (ρ τ i : ℝ) / Real.exp (u τ + L⁻¹) = Real.exp (-u τ) * (ρ τ i : ℝ) / Real.exp L⁻¹ := by
    rw [Real.exp_add, Real.exp_neg]
    ring
  have h_prod : ∏ τ : Φ, ∏ i ∈ I, (ρ τ i : ℝ) ^ l (τ, i) ≤ Real.exp (w + S / Real.exp L⁻¹) :=
    calc ∏ τ : Φ, ∏ i ∈ I, (ρ τ i : ℝ) ^ l (τ, i)
      _ ≤ ∏ τ : Φ, ∏ i ∈ I,
            Real.exp (Real.log (l (τ, i)).factorial + l (τ, i) * (u τ + L⁻¹) +
              (ρ τ i : ℝ) / Real.exp (u τ + L⁻¹)) := by
          gcongr with τ _ i _
          exact pow_le_exp_log_factorial_add _ _ _
      _ = Real.exp (w + S / Real.exp L⁻¹) := by
          simp only [h_term, hw, hS, ← Real.exp_sum, Finset.sum_div, ← Finset.sum_add_distrib]
          congr! 3
          ring
  grw [h_prod, h_tail, ← Real.exp_half, add_div, mul_div_cancel_left₀ _ two_ne_zero]

/-- Per-place Schur growth exponent: half the sum of `l / L + log l! + l * u τ` over all infinite
places `τ` and rows `i < card n`, preserving unequal per-place log-scales `u τ` without collapsing
to a single maximum across places (Codex PR `#1426` `physical-theta-coordinate-transport.md` §3 eq. (9)). -/
noncomputable def schurGrowthExponentPi (n n' : Type) [Fintype n] [Fintype n'] {Φ : Type} [Fintype Φ]
    (κ : Φ → ℕ → ℕ) (L : ℕ) (u : Φ → ℝ) : ℝ :=
  (∑ τ : Φ, ∑ i ∈ range (card n),
    (diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i) / L +
      Real.log (diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i)).factorial +
      diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i) * u τ)) / 2

omit [WeilData E] in
/-- Weighted per-place conjugate growth of `schurCoeffPoly y ξ`. -/
lemma hasWeightedConjugateGrowth_schurCoeffPoly {n n' : Type} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] {κ : InfinitePlace E → ℕ → ℕ} {eb e : InfinitePlace E → ℤ}
    (hκ : IsLiftWeight n n' κ eb e) {σ : ℂ ≃+* ℂ} {y : WeylIndex n' κ → ℂ}
    (hy : ∀ η : WeylIndex n' κ → ℂ, ‖σ (y ⬝ᵥ η)‖ ≤ √(weylNormSq (σ ∘ η)))
    (ξ : WeylIndex n κ → ℂ) (L : ℕ+) (u : InfinitePlace E → ℝ)
    (z : InfinitePlace E × n' × n → ℂ) (R : ℝ)
    (hz : ∑ τ : InfinitePlace E,
        Real.exp (-u τ) * ∑ p : n' × n, ‖σ (z (τ, p))‖ ^ 2 ≤ (2 * (L : ℝ) + 2) * R) :
    ‖σ (eval z (schurCoeffPoly y ξ))‖ ≤
      √(weylNormSq (σ ∘ ξ)) * Real.exp (schurGrowthExponentPi n n' κ L u + L * R) := by
  have h_fits : FitsRanks (fun _ : InfinitePlace E ↦ n) (fun _ : InfinitePlace E ↦ n') κ := hκ.1
  set l : InfinitePlace E × ℕ →₀ ℕ := diagramWeight (rankAt fun _ : InfinitePlace E ↦ n') κ
  let Z : InfinitePlace E → Matrix n' n ℂ := fun τ ↦ Matrix.of fun j i ↦ z (τ, j, i)
  obtain ⟨ρ, h_row, h_op⟩ : ∃ ρ : InfinitePlace E → ℕ → NNReal,
      (∀ τ : InfinitePlace E,
        ∑ i ∈ range (card n), (ρ τ i : ℝ) ≤ ∑ j : n', ∑ i : n, ‖σ (z (τ, j, i))‖ ^ 2) ∧
      ∀ η : WeylIndex n κ → ℂ, weylNormSq (schur κ (fun τ ↦ (Z τ).map σ) *ᵥ η) ≤
        (∏ τ : InfinitePlace E, ∏ i ∈ range (card n), (ρ τ i : ℝ) ^ l (τ, i)) *
          weylNormSq η := by
    simpa [Z] using weylNormSq_schur_le h_fits fun τ ↦ (Z τ).map σ
  have h_sum : ∑ τ : InfinitePlace E, ∑ i ∈ range (card n), Real.exp (-u τ) * (ρ τ i : ℝ) ≤
      (2 * (L : ℝ) + 2) * R := by
    refine (Finset.sum_le_sum fun τ _ ↦ ?_).trans hz
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    exact mul_le_mul_of_nonneg_left (h_row τ) (Real.exp_nonneg _)
  have h_map : σ ∘ (schur κ Z *ᵥ ξ) = schur κ (fun τ ↦ (Z τ).map σ) *ᵥ (σ ∘ ξ) := by
    rw [schur_map h_fits]
    exact funext ((σ : ℂ →+* ℂ).map_mulVec _ ξ)
  calc ‖σ (eval z (schurCoeffPoly y ξ))‖
    _ ≤ √(weylNormSq (schur κ (fun τ ↦ (Z τ).map σ) *ᵥ (σ ∘ ξ))) := by
        grw [eval_schurCoeffPoly h_fits, hy, h_map]
    _ ≤ √(weylNormSq (σ ∘ ξ)) * Real.exp (schurGrowthExponentPi n n' κ L u + L * R) := by
        grw [h_op, Real.sqrt_mul (by positivity),
          sqrt_prod_pow_le_exp_pi _ ρ l u (Nat.cast_pos.2 L.pos) h_sum, mul_comm,
          schurGrowthExponentPi]

/-- **Two-space, per-place weighted Cauchy estimate:**
Uses exact per-place scale bounds `‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2 ≤ exp (u τ)` (zero `max_τ` loss). -/
theorem Space.norm_jet_jetSeriesPi_le_of_weighted_growth {ι : Type} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} (hε : ε = 1) {V : Space E ι ε} {V' : Space E' ι ε} {σ : ℂ ≃+* ℂ}
    {e : InfinitePlace E ≃ InfinitePlace E'}
    {c s : InfinitePlace E → ℂ} {s' : InfinitePlace E' → ℂ} {F : 𝒮 V} {F' : 𝒮 V'}
    (h_conj : IsJetConjugateToPi (σ : ℂ →+* ℂ) e s s' F F')
    {M : ℝ} (hF' : ∀ y : InfinitePlace E' × ι → ℂ, ‖F' (realVec y)‖ ≤ Real.exp M)
    {Q : MvPolynomial (InfinitePlace E × ι) ℂ} {L : ℕ} {w A : ℝ} (u : InfinitePlace E → ℝ)
    (hu : ∀ τ : InfinitePlace E, ‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2 ≤ Real.exp (u τ))
    (hQ : ∀ (z : InfinitePlace E × ι → ℂ) (R : ℝ),
      ∑ τ : InfinitePlace E, Real.exp (-u τ) * ∑ i : ι, ‖σ (z (τ, i))‖ ^ 2 ≤ (2 * L + 2) * R →
        ‖σ (eval z Q)‖ ≤ A * Real.exp (w + L * R)) :
    ‖σ (jet ℂ Q (V.jetSeriesPi (fun τ ↦ c τ * s τ) F))‖ ≤
      Real.exp (M + w) * (2 * L + 2) ^ card (InfinitePlace E × ι) * A := by
  let Q' : MvPolynomial (InfinitePlace E' × ι) ℂ :=
    rename (Prod.map e id)
      (MvPolynomial.map (σ : ℂ →+* ℂ) (aeval (fun x : InfinitePlace E × ι ↦ c x.1 • X x) Q))
  have h_integrand (y : InfinitePlace E' × ι → ℂ) :
      ‖eval (fun x ↦ s' x.1 * star (y x)) Q' * realVac y * F' (realVec y)‖ ≤
        A * Real.exp (M + w) * Real.exp (-(2 * L + 2 : ℝ)⁻¹ * ∑ i, ‖y i‖ ^ 2) := by
    let e_prod : InfinitePlace E × ι ≃ InfinitePlace E' × ι := e.prodCongr (Equiv.refl ι)
    let z : InfinitePlace E × ι → ℂ :=
      fun i ↦ c i.1 * σ.symm (s' (e i.1) * star (y (e_prod i)))
    set N : ℝ := ∑ i, ‖y i‖ ^ 2
    have h_eval : eval (fun x ↦ s' x.1 * star (y x)) Q' = σ (eval z Q) := by
      unfold Q'
      rw [Q.as_sum]
      simp [z, e_prod, monomial_eq, ← C_mul']
    have hz : ∑ τ : InfinitePlace E, Real.exp (-u τ) * ∑ i : ι, ‖σ (z (τ, i))‖ ^ 2 ≤
        (2 * (L : ℝ) + 2) * (N / (2 * L + 2)) := by
      have h_place (τ : InfinitePlace E) :
          Real.exp (-u τ) * ∑ i : ι, ‖σ (z (τ, i))‖ ^ 2 ≤ ∑ i : ι, ‖y (e τ, i)‖ ^ 2 := by
        have h_eq : ∑ i : ι, ‖σ (z (τ, i))‖ ^ 2 =
            (‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2) * ∑ i : ι, ‖y (e τ, i)‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [z, e_prod, mul_pow, mul_assoc]
        rw [h_eq, ← mul_assoc]
        have h1 : Real.exp (-u τ) * (‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2) ≤ 1 := by
          calc Real.exp (-u τ) * (‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2)
            _ ≤ Real.exp (-u τ) * Real.exp (u τ) := mul_le_mul_of_nonneg_left (hu τ) (Real.exp_nonneg _)
            _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h1
      calc ∑ τ : InfinitePlace E, Real.exp (-u τ) * ∑ i : ι, ‖σ (z (τ, i))‖ ^ 2
        _ ≤ ∑ τ : InfinitePlace E, ∑ i : ι, ‖y (e τ, i)‖ ^ 2 :=
            Finset.sum_le_sum fun τ _ ↦ h_place τ
        _ = N := by
            simp only [N, Fintype.sum_prod_type]
            exact e.sum_comp fun τ' ↦ ∑ i : ι, ‖y (τ', i)‖ ^ 2
        _ = (2 * (L : ℝ) + 2) * (N / (2 * L + 2)) := by field
    have h_vac : ‖realVac y‖ = Real.exp (-N / 2) := by
      rw [realVac, star_dotProduct_self_eq_sum, Complex.norm_exp]
      norm_cast
    calc ‖eval (fun x ↦ s' x.1 * star (y x)) Q' * realVac y * F' (realVec y)‖
      _ ≤ A * Real.exp (w + L * (N / (2 * L + 2))) * Real.exp (-N / 2) * Real.exp M := by
          grw [norm_mul₃_le, hF' y, h_eval, hQ z _ hz, h_vac]
      _ = A * Real.exp (M + w) * Real.exp (-(2 * L + 2 : ℝ)⁻¹ * N) := by
          simp only [mul_assoc, ← Real.exp_add]
          congr 2
          field
  have h_card : card (InfinitePlace E' × ι) = card (InfinitePlace E × ι) := by
    simpa [card_prod] using congrArg (· * card ι) (Fintype.card_congr e.symm)
  calc ‖σ (jet ℂ Q (V.jetSeriesPi (fun τ ↦ c τ * s τ) F))‖
    _ = ‖∫ y : InfinitePlace E' × ι → ℂ,
          eval (fun x ↦ s' x.1 * star (y x)) Q' * realVac y * F' (realVec y)
            ∂normalizedVolume (InfinitePlace E' × ι)‖ := by
        rw [V.jet_jetSeriesPi_mul]
        exact congrArg norm (Space.map_jet_jetSeriesPi_eq_integral hε h_conj _)
    _ ≤ A * Real.exp (M + w) * (2 * L + 2) ^ card (InfinitePlace E' × ι) :=
        norm_integral_normalizedVolume_le' (by positivity) h_integrand
    _ = Real.exp (M + w) * (2 * L + 2) ^ card (InfinitePlace E × ι) * A := by
        rw [h_card]; ring

/-- **Two-space, per-place weighted jet bound for `pairWeil` on a vacuum combination (direct
vacuum-bound form for `ERH.HasConjugateDatum` / `JetConjugatesAndBounds`):**
Given a direct uniform bound `‖Λ (V.ϱ (finVec x) (V.ω (1, k) (c₀ • V.vacElem))) (realVec y)‖ ≤ exp M`
and weighted per-place growth of `Q` at log-scales `u τ` (`‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2 ≤ exp (u τ)`),
bounds `‖σ (jet ℂ Q (V.jetSeriesPi (fun τ ↦ c τ * s τ) (pairWeil … (∑ r x • finHeisenbergOp x (c₀ • vacElem)))))‖`. -/
theorem Space.norm_jet_pairWeil_jetSeriesPi_le_of_vacBound
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {ea eb : InfinitePlace E → ℤ} {a_ch b_ch : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a_ch ea ψ] [AutChar.HasWeight b_ch eb ψ']
    {V' : Space E' (n' × n) (homSigns 1 1)}
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {c s : InfinitePlace E → ℂ} {s' : InfinitePlace E' → ℂ}
    {β : 𝔸f E →+ 𝔸f E'} {Λ : 𝒮 ((stdSpace E n).hom (stdSpace E n')) →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V'}
    (hΛ : ((stdSpace E n).hom (stdSpace E n')).IsJetConjugationToPi V' (σ : ℂ →+* ℂ) e s s' β Λ)
    (c₀ : ℂ) {M : ℝ}
    (h_vac_bd : ∀ (x : n' × n → 𝔸f E) (k : Gf E (n' × n)) (y : InfinitePlace E' × n' × n → ℂ),
      ‖Λ (((stdSpace E n).hom (stdSpace E n')).ϱ (finVec x)
        (((stdSpace E n).hom (stdSpace E n')).ω (1, k)
          (c₀ • ((stdSpace E n).hom (stdSpace E n')).vacElem))) (realVec y)‖ ≤ Real.exp M)
    (r : (n' × n → 𝔸f E) →₀ ℂ) {B : ℝ} (hB : ∑ x ∈ r.support, ‖σ (r x)‖ ≤ B)
    (g : Gf E n) (h : Gf E n')
    {Q : MvPolynomial (InfinitePlace E × n' × n) ℂ} {L : ℕ} {w A : ℝ}
    (u : InfinitePlace E → ℝ)
    (hu : ∀ τ : InfinitePlace E, ‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2 ≤ Real.exp (u τ))
    (hQ : ∀ (z : InfinitePlace E × n' × n → ℂ) (R : ℝ),
      ∑ τ : InfinitePlace E, Real.exp (-u τ) * ∑ i : n' × n, ‖σ (z (τ, i))‖ ^ 2 ≤ (2 * L + 2) * R →
        ‖σ (eval z Q)‖ ≤ A * Real.exp (w + L * R)) :
    ‖σ (jet ℂ Q (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi (fun τ ↦ c τ * s τ)
        (pairWeil (stdSpace E n) (stdSpace E n') a_ch b_ch ((1, g), 1, h)
          (∑ x ∈ r.support, r x •
            ((stdSpace E n).hom (stdSpace E n')).finHeisenbergOp x
              (c₀ • ((stdSpace E n).hom (stdSpace E n')).vacElem)))))‖ ≤
      B * (Real.exp (M + w) * (2 * (L : ℝ) + 2) ^ card (InfinitePlace E × n' × n)) * A := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (by simpa using hQ 0 0 (by simp))) (Real.exp_pos w)
  have hε : homSigns (1 : n → ℤˣ) (1 : n' → ℤˣ) = 1 := by ext; simp [homSigns, pairSign]
  refine pairWeil_finHeisenbergOp_jet_sum_le c₀ r hB g h (by positivity) fun x k ↦ ?_
  have h_mem := rho_finVec_mem_finitePart x (omega_mem_finitePart k
    (((stdSpace E n).hom (stdSpace E n')).finitePart.smul_mem c₀
      ((stdSpace E n).hom (stdSpace E n')).vacElem_mem_finitePart))
  exact Space.norm_jet_jetSeriesPi_le_of_weighted_growth hε (hΛ.isJetConjugate _ h_mem)
    (h_vac_bd x k) u hu hQ

/-- **Two-space, per-place Schur-jet Gram norm bound (direct vacuum-bound form for
`ERH.HasConjugateDatum` / `JetConjugatesAndBounds`):**
Combines `Space.norm_jet_pairWeil_jetSeriesPi_le_of_vacBound` and `hasWeightedConjugateGrowth_schurCoeffPoly`
with exact per-place log-scales `u τ` (`‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2 ≤ exp (u τ)`). -/
theorem Space.sqrt_weylNormSq_schurJet_jetSeriesPi_le_of_vacBound
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {ea eb : InfinitePlace E → ℤ} {a_ch b_ch : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a_ch ea ψ] [AutChar.HasWeight b_ch eb ψ']
    {V' : Space E' (n' × n) (homSigns 1 1)}
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {c s : InfinitePlace E → ℂ} {s' : InfinitePlace E' → ℂ}
    {β : 𝔸f E →+ 𝔸f E'} {Λ : 𝒮 ((stdSpace E n).hom (stdSpace E n')) →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V'}
    (hΛ : ((stdSpace E n).hom (stdSpace E n')).IsJetConjugationToPi V' (σ : ℂ →+* ℂ) e s s' β Λ)
    (c₀ : ℂ) {M : ℝ}
    (h_vac_bd : ∀ (x : n' × n → 𝔸f E) (k : Gf E (n' × n)) (y : InfinitePlace E' × n' × n → ℂ),
      ‖Λ (((stdSpace E n).hom (stdSpace E n')).ϱ (finVec x)
        (((stdSpace E n).hom (stdSpace E n')).ω (1, k)
          (c₀ • ((stdSpace E n).hom (stdSpace E n')).vacElem))) (realVec y)‖ ≤ Real.exp M)
    (r : (n' × n → 𝔸f E) →₀ ℂ) {B : ℝ} (hB : ∑ x ∈ r.support, ‖σ (r x)‖ ≤ B)
    (g : Gf E n) (h : Gf E n') (L : ℕ+)
    {κ : InfinitePlace E → ℕ → ℕ} {e_wt : InfinitePlace E → ℤ}
    (hκ : IsLiftWeight n n' κ eb e_wt) (u : InfinitePlace E → ℝ)
    (hu : ∀ τ : InfinitePlace E, ‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2 ≤ Real.exp (u τ))
    (ξ : WeylIndex n κ → ℂ) :
    √(weylNormSq (σ ∘ (schurJet κ
        (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi (fun τ ↦ c τ * s τ)
          (pairWeil (stdSpace E n) (stdSpace E n') a_ch b_ch ((1, g), 1, h)
            (∑ x ∈ r.support, r x •
              ((stdSpace E n).hom (stdSpace E n')).finHeisenbergOp x
                (c₀ • ((stdSpace E n).hom (stdSpace E n')).vacElem)))) *ᵥ ξ))) ≤
      B * (Real.exp (M + schurGrowthExponentPi n n' κ L u) *
        (2 * (L : ℝ) + 2) ^ card (InfinitePlace E × n' × n)) * √(weylNormSq (σ ∘ ξ)) := by
  refine sqrt_weylNormSq_le_of_dual σ fun y hy ↦ ?_
  rw [dotProduct_schurJet_mulVec]
  exact Space.norm_jet_pairWeil_jetSeriesPi_le_of_vacBound hΛ c₀ h_vac_bd r hB g h
    u hu (fun z R hz ↦ hasWeightedConjugateGrowth_schurCoeffPoly hκ hy ξ L u z R hz)

/-- **Two-space, per-place Schur-jet Gram norm bound (replaces single-space
`Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` for `[k : ℚ] ≥ 2`):**
Combines `Space.sqrt_weylNormSq_schurJet_jetSeriesPi_le_of_vacBound` and the dimension-linear
Gaussian vacuum bound with exact per-place log-scales `u τ`
(`‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2 ≤ exp (u τ)`) and zero `max_τ` loss. -/
theorem Space.sqrt_weylNormSq_schurJet_jetSeriesPi_le
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {ea eb : InfinitePlace E → ℤ} {a_ch b_ch : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a_ch ea ψ] [AutChar.HasWeight b_ch eb ψ']
    {V' : Space E' (n' × n) (homSigns 1 1)}
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {c s : InfinitePlace E → ℂ} {s' : InfinitePlace E' → ℂ}
    {β : 𝔸f E →+ 𝔸f E'} {Λ : 𝒮 ((stdSpace E n).hom (stdSpace E n')) →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V'}
    (hΛ : ((stdSpace E n).hom (stdSpace E n')).IsJetConjugationToPi V' (σ : ℂ →+* ℂ) e s s' β Λ)
    (u_unit : unitary (𝔸f E'))
    (hβ : ∀ x ∈ stdLattice E (n' × n),
      ⇑((AddMonoidHom.mulLeft (u_unit⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x ∈ stdLattice E' (n' × n))
    (hβ_surj : ∀ y ∈ stdLattice E' (n' × n), ∃ x ∈ stdLattice E (n' × n),
      ⇑((AddMonoidHom.mulLeft (u_unit⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x = y)
    (hβ_refl : ∀ x : n' × n → 𝔸f E,
      ⇑((AddMonoidHom.mulLeft (u_unit⁻¹ : unitary (𝔸f E')).val).comp β) ∘ x ∈ stdLattice E' (n' × n) →
        x ∈ stdLattice E (n' × n))
    {φ : Gf E (n' × n) → Gf E' (n' × n)}
    (hφ : ∀ (g : Gf E (n' × n)) (x : n' × n → 𝔸f E),
      β ∘ (g.val.val *ᵥ x) = (φ g).val.val *ᵥ (β ∘ x))
    [V'.IsStd]
    (c₀ : ℂ) {M₀ a_rate M : ℝ}
    (hM₀ : ∀ v : n' × n → 𝔸f E',
      ‖Λ (c₀ • ((stdSpace E n).hom (stdSpace E n')).vacElem) (finVec v)‖ ≤ M₀)
    (ha_rate : 0 < a_rate)
    (hw_rate : ∀ w : InfinitePlace E', a_rate ≤ π * (Φ w (WeilData.j : E')).im)
    (hM_sq : M₀ ^ 2 *
        (1 / (1 - Real.exp (-a_rate / 4)) ^ (2 * (card (InfinitePlace E') * card (n' × n)) + 1)) ≤
      Real.exp M ^ 2)
    (r : (n' × n → 𝔸f E) →₀ ℂ) {B : ℝ} (hB : ∑ x ∈ r.support, ‖σ (r x)‖ ≤ B)
    (g : Gf E n) (h : Gf E n') (L : ℕ+)
    {κ : InfinitePlace E → ℕ → ℕ} {e_wt : InfinitePlace E → ℤ}
    (hκ : IsLiftWeight n n' κ eb e_wt) (u : InfinitePlace E → ℝ)
    (hu : ∀ τ : InfinitePlace E, ‖σ (c τ)‖ ^ 2 * ‖s' (e τ)‖ ^ 2 ≤ Real.exp (u τ))
    (ξ : WeylIndex n κ → ℂ) :
    √(weylNormSq (σ ∘ (schurJet κ
        (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi (fun τ ↦ c τ * s τ)
          (pairWeil (stdSpace E n) (stdSpace E n') a_ch b_ch ((1, g), 1, h)
            (∑ x ∈ r.support, r x •
              ((stdSpace E n).hom (stdSpace E n')).finHeisenbergOp x
                (c₀ • ((stdSpace E n).hom (stdSpace E n')).vacElem)))) *ᵥ ξ))) ≤
      B * (Real.exp (M + schurGrowthExponentPi n n' κ L u) *
        (2 * (L : ℝ) + 2) ^ card (InfinitePlace E × n' × n)) * √(weylNormSq (σ ∘ ξ)) := by
  have hε : homSigns (1 : n → ℤˣ) (1 : n' → ℤˣ) = 1 := by ext; simp [homSigns, pairSign]
  exact Space.sqrt_weylNormSq_schurJet_jetSeriesPi_le_of_vacBound hΛ c₀
    (fun x k y ↦ le_of_sq_le_sq
      ((norm_map_smul_vac_sq_le_of_eq hε hΛ.scalesTranslations u_unit hβ hβ_surj hβ_refl hφ c₀ hM₀
        ha_rate hw_rate x k (realVec y)).trans hM_sq)
      (Real.exp_nonneg M))
    r hB g h L hκ u hu ξ

/-- Two-space finite-point evaluation law `σ (f (finVec x)) = L f (finVec (β ∘ x))` for
`IsJetConjugationToPi`. -/
lemma Space.IsJetConjugationToPi.map_apply_finVec {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space E n ε} {V' : Space E' n ε}
    {σ : ℂ →+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ} {β : 𝔸f E →+ 𝔸f E'}
    {L : 𝒮 V →ₛₗ[σ] 𝒮 V'} (hL : V.IsJetConjugationToPi V' σ e s₀ t β L)
    {f : 𝒮 V} (hf : f ∈ V.finitePart) (x : n → 𝔸f E) :
    σ (f (finVec x)) = L f (finVec (β ∘ x)) := by
  have h_jet : IsJetConjugateToPi σ e s₀ t (V.ϱ (finVec x) f) (V'.ϱ (finVec (β ∘ x)) (L f)) := by
    rw [← hL.scalesTranslations.map_rho hf]
    exact hL.isJetConjugate _ (rho_finVec_mem_finitePart x hf)
  have hc := congrArg MvPowerSeries.constantCoeff h_jet
  simpa [Space.constantCoeff_jetSeriesPi, rho_finVec_mem_finitePart, hf,
    hL.scalesTranslations.map_mem hf] using hc

end TwoSpacePerPlaceJets

/-! ## 6. Conjugate-datum repair engine (Codex `conjugate-datum-repair.md` §§1–6) -/

section ConjugateDatumRepair

open NumberField Complex Finset Fintype MvPowerSeries MvPolynomial WeilData Space stdLattice
  Unitary IsDedekindDomain.HeightOneSpectrum

/-- Replacing only the `PlaceEmbedding` of a `CMType E` keeps `toNumberField` and `toIsCMField`
definitionally identical (`rfl`), so `InfinitePlace E`, `FinPlace E`, `𝔸f E`, `Ô E`, `Gf E n`,
`stdLattice E n`, `LevelPlaces E`, `unitary (𝔸f E)`, and `unitary (𝔸 E)` are all definitionally
identical across the original and conjugated CM types. -/
@[instance_reducible]
def CMType.withEmbedding {E : Type*} [Field E] [cE : CMType E] (pe : PlaceEmbedding E) :
    CMType E where
  toNumberField := cE.toNumberField
  toIsCMField := cE.toIsCMField
  toPlaceEmbedding := pe

/-- Type synonym for a CM field `E` carrying a conjugated `PlaceEmbedding` `pe'`.
Definitionally equal to `E`, so `InfinitePlace`, `FinPlace`, `𝔸f`, `Ô`, `Gf`, `stdLattice`,
`LevelPlaces`, `unitary (𝔸f ·)`, and `unitary (𝔸 ·)` are all definitionally identical to those of `E`,
while typeclass synthesis cleanly selects `cE.withEmbedding pe'` and any `WeilData` on it with zero
diamonds. -/
def WithPlaceEmbedding (E : Type*) [Field E] [CMType E] (_pe : PlaceEmbedding E) : Type _ := E

namespace WithPlaceEmbedding

variable {E : Type*} [Field E] [cE : CMType E] {pe' : PlaceEmbedding E}

instance : Field (WithPlaceEmbedding E pe') := ‹Field E›

instance : NumberField (WithPlaceEmbedding E pe') := cE.toNumberField

instance : IsCMField (WithPlaceEmbedding E pe') := cE.toIsCMField

instance : CMType (WithPlaceEmbedding E pe') := cE.withEmbedding pe'

end WithPlaceEmbedding

/-- Unconditional infinite-place permutation induced by ANY `σ : ℂ ≃+* ℂ` on ANY CM field `E`:
`v ↦ InfinitePlace.mk (σ ∘ Φ v)` (requires ZERO `PreservesCMType`). -/
def placeEquivOfRingEquiv (E : Type*) [Field E] [CMType E] (σ : ℂ ≃+* ℂ) :
    InfinitePlace E ≃ InfinitePlace E where
  toFun v := InfinitePlace.mk ((σ : ℂ →+* ℂ).comp (Φ v))
  invFun w := InfinitePlace.mk ((σ.symm : ℂ →+* ℂ).comp (Φ w))
  left_inv v := by
    dsimp only
    have h_eq : InfinitePlace.mk (Φ (InfinitePlace.mk ((σ : ℂ →+* ℂ).comp (Φ v)))) =
        InfinitePlace.mk ((σ : ℂ →+* ℂ).comp (Φ v)) := mk_Φ _
    rcases InfinitePlace.mk_eq_iff.1 h_eq with h1 | h2
    · have h_comp : (σ.symm : ℂ →+* ℂ).comp (Φ (InfinitePlace.mk ((σ : ℂ →+* ℂ).comp (Φ v)))) =
          Φ v := by
        ext x
        have := congrArg (fun f : E →+* ℂ ↦ σ.symm (f x)) h1
        simpa using this
      rw [h_comp, mk_Φ]
    · have h_comp : (σ.symm : ℂ →+* ℂ).comp (Φ (InfinitePlace.mk ((σ : ℂ →+* ℂ).comp (Φ v)))) =
          (starRingEnd ℂ).comp (Φ v) := by
        ext x
        have hx := congrArg (fun f : E →+* ℂ ↦ f x) h2
        simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply, starRingEnd_apply] at hx ⊢
        have h_star : Φ (InfinitePlace.mk ((σ : ℂ →+* ℂ).comp (Φ v))) x = star (σ (Φ v x)) := by
          simpa using congrArg star hx
        have h_cm : star (σ (Φ v x)) = σ (Φ v (star x)) :=
          (map_star_complex ((σ : ℂ →+* ℂ).comp (Φ v)) x).symm
        change σ.symm (Φ (InfinitePlace.mk ((σ : ℂ →+* ℂ).comp (Φ v))) x) = star (Φ v x)
        rw [h_star, h_cm, RingEquiv.symm_apply_apply, map_star_complex]
      rw [h_comp, ← mk_Φ v, InfinitePlace.mk_eq_iff]
      exact Or.inr (by ext x; simp)
  right_inv w := by
    dsimp only
    have h_eq : InfinitePlace.mk (Φ (InfinitePlace.mk ((σ.symm : ℂ →+* ℂ).comp (Φ w)))) =
        InfinitePlace.mk ((σ.symm : ℂ →+* ℂ).comp (Φ w)) := mk_Φ _
    rcases InfinitePlace.mk_eq_iff.1 h_eq with h1 | h2
    · have h_comp : (σ : ℂ →+* ℂ).comp (Φ (InfinitePlace.mk ((σ.symm : ℂ →+* ℂ).comp (Φ w)))) =
          Φ w := by
        ext x
        have := congrArg (fun f : E →+* ℂ ↦ σ (f x)) h1
        simpa using this
      rw [h_comp, mk_Φ]
    · have h_comp : (σ : ℂ →+* ℂ).comp (Φ (InfinitePlace.mk ((σ.symm : ℂ →+* ℂ).comp (Φ w)))) =
          (starRingEnd ℂ).comp (Φ w) := by
        ext x
        have hx := congrArg (fun f : E →+* ℂ ↦ f x) h2
        simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply, starRingEnd_apply] at hx ⊢
        have h_star : Φ (InfinitePlace.mk ((σ.symm : ℂ →+* ℂ).comp (Φ w))) x =
            star (σ.symm (Φ w x)) := by
          simpa using congrArg star hx
        have h_cm : star (σ.symm (Φ w x)) = σ.symm (Φ w (star x)) :=
          (map_star_complex ((σ.symm : ℂ →+* ℂ).comp (Φ w)) x).symm
        change σ (Φ (InfinitePlace.mk ((σ.symm : ℂ →+* ℂ).comp (Φ w))) x) = star (Φ w x)
        rw [h_star, h_cm, RingEquiv.apply_symm_apply, map_star_complex]
      rw [h_comp, ← mk_Φ w, InfinitePlace.mk_eq_iff]
      exact Or.inr (by ext x; simp)

lemma placeEquivOfRingEquiv_star_conj (E : Type*) [Field E] [CMType E] {σ σ' : ℂ ≃+* ℂ}
    (hσ' : ∀ z : ℂ, σ' z = star (σ (star z))) :
    placeEquivOfRingEquiv E σ' = placeEquivOfRingEquiv E σ := by
  refine Equiv.ext fun v ↦ ?_
  change InfinitePlace.mk ((σ' : ℂ →+* ℂ).comp (Φ v)) =
    InfinitePlace.mk ((σ : ℂ →+* ℂ).comp (Φ v))
  rw [InfinitePlace.mk_eq_iff]
  left
  ext x
  change σ' (Φ v x) = σ (Φ v x)
  rw [hσ']
  have h1 : star (Φ v x) = Φ v (star x) := (map_star_complex (Φ v) x).symm
  have h2 : σ (Φ v (star x)) = star (σ (Φ v x)) := by
    simpa [RingHom.comp_apply] using map_star_complex ((σ : ℂ →+* ℂ).comp (Φ v)) x
  rw [h1, h2, star_star]

/-- The **conjugate CM type `σ ∘ Φ`** on the same underlying CM field `E`, defined unconditionally
for EVERY `σ : ℂ ≃+* ℂ` (Codex `conjugate-datum-repair.md` §§1–3). -/
@[instance_reducible]
def CMType.conjBy {E : Type*} [Field E] [cE : CMType E] (σ : ℂ ≃+* ℂ) : CMType E :=
  cE.withEmbedding
    { Φ w := (σ : ℂ →+* ℂ).comp (Φ ((placeEquivOfRingEquiv E σ).symm w))
      mk_Φ w := (placeEquivOfRingEquiv E σ).apply_symm_apply w }

/-- For EVERY `σ : ℂ ≃+* ℂ`, `v : InfinitePlace E`, and `x : E`, `σ (Φ v x)` equals
`Φ_{cE.conjBy σ} (placeEquivOfRingEquiv E σ v) x` (unconditional — zero `PreservesCMType`). -/
lemma CMType.conjBy_Phi {E : Type*} [Field E] [cE : CMType E] (σ : ℂ ≃+* ℂ)
    (v : InfinitePlace E) (x : E) :
    σ (Φ v x) = @PlaceEmbedding.Φ E _ (cE.conjBy σ).toPlaceEmbedding
      (placeEquivOfRingEquiv E σ v) x := by
  change σ (Φ v x) = σ (Φ ((placeEquivOfRingEquiv E σ).symm (placeEquivOfRingEquiv E σ v)) x)
  rw [(placeEquivOfRingEquiv E σ).symm_apply_apply]

/-- The complex-conjugated automorphism `σ' = star ∘ σ ∘ star` satisfies the EXACT SAME CM-type
identity onto the EXACT SAME conjugate CM type `cE.conjBy σ` and place permutation
`placeEquivOfRingEquiv E σ`. -/
lemma CMType.conjBy_Phi_star_conj {E : Type*} [Field E] [cE : CMType E] (σ : ℂ ≃+* ℂ)
    (v : InfinitePlace E) (x : E) :
    star (σ (star (Φ v x))) = @PlaceEmbedding.Φ E _ (cE.conjBy σ).toPlaceEmbedding
      (placeEquivOfRingEquiv E σ v) x := by
  have h1 : star (Φ v x) = Φ v (star x) := (map_star_complex (Φ v) x).symm
  have h2 : σ (Φ v (star x)) = star (σ (Φ v x)) := by
    simpa [RingHom.comp_apply] using map_star_complex ((σ : ℂ →+* ℂ).comp (Φ v)) x
  rw [h1, h2, star_star]
  exact cE.conjBy_Phi σ v x

/-! ### §3 eqs. (2), (3), (3a): Unit normalized Tate multiplier & signed semicharacter -/

/-- **Codex `conjugate-datum-repair.md` §3 eqs. (2)–(3):**
If the geometric Tate-module multiplier `b_geom : (𝔸f E)ˣ` maps `α Ô_E` onto `α_σ Ô_E`, then the
normalized finite multiplier `b_σ = α_σ⁻¹ * b_geom * α` is a **unit of `Ô_E`** (`b_σ ∈ (Ô E)ˣ`).
Consequently, `β = AddMonoidHom.mulLeft b_σ` preserves `stdLattice E n` bijectively, reflects
membership, and commutes with every matrix `g ∈ Gf E n` — directly supplying all lattice and
matrix hypotheses of `ScalesTranslationsTo.norm_map_smul_vac_sq_le` with `u_unit = 1` and `φ = id`. -/
theorem normalizedTateMultiplier_mem_units {E : Type} [Field E] [NumberField E]
    (b_geom α α_σ : (𝔸f E)ˣ)
    (h_lat : ∀ x : 𝔸f E, (b_geom.val * α.val) * x ∈ (fun y ↦ α_σ.val * y) '' (Ô E : Set (𝔸f E)) ↔
      x ∈ Ô E) :
    let b_σ : (𝔸f E)ˣ := α_σ⁻¹ * b_geom * α
    (b_σ.val ∈ Ô E ∧ b_σ⁻¹.val ∈ Ô E) ∧
    ∀ (n : Type) [Fintype n] [DecidableEq n],
      let β : 𝔸f E →+ 𝔸f E := AddMonoidHom.mulLeft b_σ.val
      (∀ x ∈ stdLattice E n, β ∘ x ∈ stdLattice E n) ∧
      (∀ y ∈ stdLattice E n, ∃ x ∈ stdLattice E n, β ∘ x = y) ∧
      (∀ x : n → 𝔸f E, β ∘ x ∈ stdLattice E n → x ∈ stdLattice E n) ∧
      ∀ (M : Matrix n n (𝔸f E)) (x : n → 𝔸f E), β ∘ (M *ᵥ x) = M *ᵥ (β ∘ x) := by
  intro b_σ
  have hb_mem : b_σ.val ∈ Ô E := by
    obtain ⟨y, hy_mem, hy_eq⟩ := (h_lat 1).2 (one_mem _)
    have h_eq : b_σ.val = y := by
      have := congrArg (α_σ⁻¹.val * ·) hy_eq
      simp only [b_σ, Units.val_mul, mul_one, ← mul_assoc, Units.inv_mul, one_mul] at this ⊢
      exact this.symm
    rwa [h_eq]
  have hb_inv_mem : b_σ⁻¹.val ∈ Ô E := by
    have h1 : (b_geom.val * α.val) * b_σ⁻¹.val = α_σ.val * 1 := by
      have hb_inv : b_σ⁻¹.val = α⁻¹.val * b_geom⁻¹.val * α_σ.val := by
        simp [b_σ, _root_.mul_inv_rev, mul_assoc]
      rw [hb_inv, mul_one]
      calc (b_geom.val * α.val) * (α⁻¹.val * b_geom⁻¹.val * α_σ.val)
        _ = b_geom.val * (α.val * α⁻¹.val) * b_geom⁻¹.val * α_σ.val := by simp [mul_assoc]
        _ = α_σ.val := by simp
    exact (h_lat b_σ⁻¹.val).1 ⟨1, one_mem _, h1.symm⟩
  refine ⟨⟨hb_mem, hb_inv_mem⟩, fun n _ _ ↦ ?_⟩
  intro β
  refine ⟨fun x hx i ↦ mul_mem hb_mem (hx i), fun y hy ↦ ⟨fun i ↦ b_σ⁻¹.val * y i,
    fun i ↦ mul_mem hb_inv_mem (hy i), funext fun i ↦ ?_⟩, fun x hx i ↦ ?_, fun M x ↦ ?_⟩
  · change b_σ.val * (b_σ⁻¹.val * y i) = y i
    rw [← mul_assoc, Units.mul_inv, one_mul]
  · have hxi : b_σ.val * x i ∈ Ô E := hx i
    have h1 : b_σ⁻¹.val * (b_σ.val * x i) ∈ Ô E := mul_mem hb_inv_mem hxi
    rwa [← mul_assoc, Units.inv_mul, one_mul] at h1
  · funext i
    change b_σ.val * (M *ᵥ x) i = (M *ᵥ fun j ↦ b_σ.val * x j) i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

/-- **Codex `conjugate-datum-repair.md` §3 eq. (3a) (signed semicharacter phase triviality):**
If `q_int ∈ Ô E` (standing for `(π_γ - 1) / 4`), `κ ∈ Ô E` (the cyclotomic unit `κ(σ)`), and
`y : 𝔸f E` lies in the inverse different at every finite place
(`∀ w, v(y w) ≤ exp (mult_w D_E)`, as for `y = (α x) * star (α x)` when `I * star I ⊆ D_E⁻¹`),
then `ψf E (-(κ * q_int * y)) = 1`. -/
theorem psi_f_signed_phase_eq_one_of_congr_one_mod_four {E : Type} [Field E] [NumberField E]
    {κ q_int y : 𝔸f E} (hκ : κ ∈ Ô E) (hq : q_int ∈ Ô E)
    (hy : ∀ w : FinPlace E, Valued.v (y w) ≤
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ)) :
    ψf E (-(κ * q_int * y)) = 1 := by
  have h_triv : ∀ d ∈ differentIdeal ℤ (𝓞 E), algebraMap E (𝔸f E) d * (-(κ * q_int * y)) ∈ Ô E := by
    intro d hd
    have h_dy : algebraMap E (𝔸f E) d * y ∈ Ô E := by
      rw [mem_Ô]
      intro w
      rw [finAdele_mul_apply, map_mul]
      change Valued.v (algebraMap E (LocField w) d) * Valued.v (y w) ≤ 1
      rw [v_algebraMap_eq_intValuation]
      have hd_le : w.intValuation d ≤
          WithZero.exp (-(multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ)) :=
        (w.intValuation_le_pow_iff_mem d _).2 <| Ideal.dvd_span_singleton.1 <|
          (pow_multiplicity_dvd _ _).trans (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hd))
      calc w.intValuation d * Valued.v (y w)
        _ ≤ WithZero.exp (-(multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ)) *
              WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ) := by
            exact mul_le_mul' hd_le (hy w)
        _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    have h_eq : algebraMap E (𝔸f E) d * (-(κ * q_int * y)) =
        -(κ * q_int * (algebraMap E (𝔸f E) d * y)) := by ring
    rw [h_eq]
    exact neg_mem (mul_mem (mul_mem hκ hq) h_dy)
  simpa using (forall_ψf_mul_eq_one_iff (E := E) (x := -(κ * q_int * y))).2 h_triv 1 (one_mem _)

/-- **Codex `conjugate-datum-repair.md` §3 eq. (3a) (`map_semichar` from actual-class `π_γ ≡ 1 mod 4`):**
Under `σ (ψf z) = ψf (κ * z)` (`κ ∈ Ô E`), `(π_γ - 1) / 4 ∈ Ô E`, `b_geom * star b_geom = κ * π_γ`,
and `α_E * star α_E ⊆ D_E⁻¹`, the normalized multiplier `b_σ = α_σ⁻¹ * b_geom * α` satisfies
`σ (semichar_E x) = semichar_{E'} (b_σ • x)` for every `x ∈ stdLattice E n`. -/
theorem map_semichar_of_actualClass_tate {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] (pe' : PlaceEmbedding E) [WeilData (WithPlaceEmbedding E pe')]
    {σ : ℂ →+* ℂ} {κ q_int π_γ : 𝔸f E} {b_geom : (𝔸f E)ˣ}
    (hκ : κ ∈ Ô E) (hq : q_int ∈ Ô E)
    (hπ : π_γ - 1 = 4 * q_int)
    (hψ_σ : ∀ z : 𝔸f E, σ (ψf E z) = ψf E (κ * z))
    (h_norm : b_geom.val * star b_geom.val = κ * π_γ)
    (h_diff : ∀ w : FinPlace E,
      Valued.v (((WeilData.α (E := E)).val * star (WeilData.α (E := E)).val) w) ≤
        WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ))
    {x : n → 𝔸f E} (hx : x ∈ stdLattice E n) :
    let b_σ : 𝔸f E :=
      (show 𝔸f E from (WeilData.α (E := WithPlaceEmbedding E pe'))⁻¹.val) *
        b_geom.val * (WeilData.α (E := E)).val
    σ (stdLattice.semichar (E := E) x) =
      stdLattice.semichar (E := WithPlaceEmbedding E pe') (b_σ • x) := by
  intro b_σ
  let α₁ : (𝔸f E)ˣ := WeilData.α (E := E)
  let α₂ : (𝔸f E)ˣ := WeilData.α (E := WithPlaceEmbedding E pe')
  have h_prod : α₂.val • (b_σ • x) = b_geom.val • (α₁.val • x) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, b_σ, α₁, α₂]
    calc α₂.val * (α₂⁻¹.val * b_geom.val * α₁.val * x i)
      _ = (α₂.val * α₂⁻¹.val) * (b_geom.val * (α₁.val * x i)) := by ring
      _ = b_geom.val * (α₁.val * x i) := by rw [Units.mul_inv, one_mul]
  let γ : n → 𝔸f E := α₁.val • x
  let S : 𝔸f E := star γ ⬝ᵥ γ
  have hS_diff : ∀ w : FinPlace E, Valued.v (S w) ≤
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ) := by
    intro w
    have hS_eq : S = (α₁.val * star α₁.val) * (star x ⬝ᵥ x) := by
      simp only [S, γ, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have hxx : star x ⬝ᵥ x ∈ Ô E :=
      sum_mem fun i _ ↦ mul_mem (star_mem_Ô (hx i)) (hx i)
    rw [hS_eq, finAdele_mul_apply, map_mul]
    exact (mul_le_mul_of_nonneg_left (mem_Ô.1 hxx w) bot_le).trans (by simpa using h_diff w)
  have h_four_half : (4 : 𝔸f E) * (half * half) = 1 := by
    have h2 : (2 : 𝔸f E) * half = 1 := two_mul_half
    calc (4 : 𝔸f E) * (half * half)
      _ = ((2 : 𝔸f E) * half) * ((2 : 𝔸f E) * half) := by ring
      _ = 1 := by rw [h2, mul_one]
  have h_target_arg : -(half * half * (star (α₂.val • (b_σ • x)) ⬝ᵥ (α₂.val • (b_σ • x)))) =
      κ * (-(half * half * S)) + -(κ * q_int * S) := by
    rw [h_prod]
    have h_dot : star (b_geom.val • γ) ⬝ᵥ (b_geom.val • γ) = (b_geom.val * star b_geom.val) * S := by
      simp only [S, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [h_dot, h_norm]
    have hπ' : π_γ = 1 + 4 * q_int := eq_add_of_sub_eq' hπ
    rw [hπ']
    linear_combination -(κ * q_int * S) * h_four_half
  have h1 : stdLattice.semichar (E := E) x = (ψf E (-(half * half * S)) : ℂ) :=
    stdLattice.semichar_eq_ψf (E := E) x
  have h2 : stdLattice.semichar (E := WithPlaceEmbedding E pe') (b_σ • x) =
      (ψf E (-(half * half * (star (α₂.val • (b_σ • x)) ⬝ᵥ (α₂.val • (b_σ • x))))) : ℂ) :=
    stdLattice.semichar_eq_ψf (E := WithPlaceEmbedding E pe') (b_σ • x)
  rw [h1, h2, hψ_σ, h_target_arg, AddChar.map_add_eq_mul, Circle.coe_mul,
    psi_f_signed_phase_eq_one_of_congr_one_mod_four hκ hq hS_diff, Circle.coe_one, mul_one]

/-! ### Two-CM-type Weil, Schrödinger, multiplier-ratio, and Hecke-character laws on the same field `E` -/

section SameFieldTwoCM

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- Two-CM-type version of `v_eq_one_of_map_selfDualAddChar` on `WithPlaceEmbedding E pe'`:
if `σ` carries `selfDualAddChar E` to `selfDualAddChar (WithPlaceEmbedding E pe')` scaled by `t`,
then `t` is a unit at every finite place. -/
lemma v_eq_one_of_map_selfDualAddChar_sameField (pe' : PlaceEmbedding E)
    [WeilData (WithPlaceEmbedding E pe')] {σ : ℂ →+* ℂ} {t : 𝔸f E}
    (hψ : ∀ z : 𝔸f E, σ (selfDualAddChar E z) =
      selfDualAddChar (WithPlaceEmbedding E pe') (t * z))
    (w : FinPlace E) : Valued.v (t w) = 1 := by
  have h_dual (z : 𝔸f E) : t * z ∈ Ô E ↔ z ∈ Ô E := by
    have h1 : (∀ y ∈ Ô E, selfDualAddChar (WithPlaceEmbedding E pe') ((t * z) * y) = 1) ↔
        t * z ∈ Ô E :=
      forall_selfDualAddChar_mul_eq_one_iff (E := WithPlaceEmbedding E pe') (t * z)
    rw [← h1, ← forall_selfDualAddChar_mul_eq_one_iff (E := E) z]
    simp_rw [mul_assoc t, ← hψ, map_eq_one_iff σ σ.injective]
  have h_single (z : 𝔸f E) (x : LocField w) :
      z * singleAdele w x ∈ Ô E ↔ Valued.v (x * z w) ≤ 1 := by
    rw [mem_Ô, ← and_forall_ne w]
    simp +contextual [mul_comm x, -map_mul]
  have h_local (x : LocField w) : Valued.v (x * t w) ≤ 1 ↔ Valued.v x ≤ 1 := by
    rw [← h_single, h_dual, ← one_mul (singleAdele w x), h_single]
    simp
  refine LE.le.eq_of_not_lt (by simpa using (h_local 1).2 (by simp)) ?_
  rw [← v_uniformizer_inv_mul_le_one_iff, h_local, ← mul_one (uniformizer w).val⁻¹,
    v_uniformizer_inv_mul_le_one_iff]
  simp

/-- Two-CM-type version of `map_schrodingerAct_boxIndicator` on `WithPlaceEmbedding E pe'`. -/
lemma map_schrodingerAct_boxIndicator_sameField {n : Type} [Fintype n] [DecidableEq n]
    (pe' : PlaceEmbedding E) [WeilData (WithPlaceEmbedding E pe')] {σ : ℂ →+* ℂ} {a : 𝔸f E}
    {R : Set (FinPlace E)}
    (hψ : ∀ z : 𝔸f E, σ (selfDualAddChar E z) =
      selfDualAddChar (WithPlaceEmbedding E pe') (a * star a * z))
    (ha : idem R * a = idem R) (y : n → 𝔸f E) :
    σ ∘ schrodingerAct (E := E) R y (boxIndicator n R) =
      schrodingerAct (E := WithPlaceEmbedding E pe') R (a • y) (boxIndicator n R) := by
  ext x
  have h_cut (z : n → 𝔸f E) : idem R • (z + a • y) = idem R • (z + y) := by simp [smul_smul, ha]
  have h_box : σ (boxIndicator n R (x + y)) = boxIndicator n R (x + a • y) := by
    classical
    simp [integralBox, smul_smul, ha, apply_ite σ]
  have h_phase : a * star a * (half * star y ⬝ᵥ idem R • (x + (x + y))) =
      half * star (a • y) ⬝ᵥ idem R • (x + (x + a • y)) := by
    rw [← add_assoc, ← add_assoc, h_cut, star_smul, smul_dotProduct, dotProduct_smul]
    linear_combination (star a * half * star y ⬝ᵥ (x + x + y)) * ha
  have h_lhs : (σ ∘ schrodingerAct (E := E) R y (boxIndicator n R)) x =
      σ (selfDualAddChar E (half * star y ⬝ᵥ idem R • (x + (x + y)))) *
        σ (boxIndicator n R (x + y)) := by
    simp only [schrodingerAct, Function.comp_apply, LinearMap.pi_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, map_mul]
  have h_rhs : schrodingerAct (E := WithPlaceEmbedding E pe') R (a • y) (boxIndicator n R) x =
      selfDualAddChar (WithPlaceEmbedding E pe')
        (half * star (a • y) ⬝ᵥ idem R • (x + (x + a • y))) *
        boxIndicator n R (x + a • y) := rfl
  rw [h_lhs, h_rhs, hψ, h_phase, h_box]
  rfl

/-- Two-CM-type version of `Space.ScalesTranslations.exists_map_schrodingerOp` on
`WithPlaceEmbedding E pe'`: maps `V.schrodingerOp R Ψ V.vacElem` to
`c • V'.ω (1, scalarFin n u) (V'.schrodingerOp R (σ ∘ Ψ) V'.vacElem)`. -/
theorem Space.ScalesTranslationsTo.exists_map_schrodingerOp_sameField {n : Type} [Fintype n]
    [DecidableEq n] {s : n → ℤˣ} (pe' : PlaceEmbedding E) [WeilData (WithPlaceEmbedding E pe')]
    {V : Space E n s} {V' : Space (WithPlaceEmbedding E pe') n s}
    {σ : ℂ →+* ℂ} {b : 𝔸f E} {L : 𝒮 V →ₛₗ[σ] 𝒮 V'}
    (hL : V.ScalesTranslationsTo V' σ (AddMonoidHom.mulLeft b) L)
    (hψ : ∀ z : 𝔸f E, σ (selfDualAddChar E z) =
      selfDualAddChar (WithPlaceEmbedding E pe') (b * star b * z))
    {R : Set (FinPlace E)} (hR : R.IsConjDisjoint) :
    ∃ (c : ℂ) (u : unitary (𝔸f E)),
      L V.vacElem = c • V'.ω (1, scalarFin n u) V'.vacElem ∧
      ∀ Ψ : (n → 𝔸f E) → ℂ, IsSchwartzBruhat R Ψ →
        L (V.schrodingerOp R Ψ V.vacElem) = c • V'.ω (1, scalarFin n u)
          (V'.schrodingerOp R (σ ∘ Ψ) V'.vacElem) := by
  obtain ⟨u, a, rfl, ha⟩ :=
    exists_unitary_mul_unit hR (v_eq_one_of_map_selfDualAddChar_sameField pe' hψ)
  let L₀ : 𝒮 V →ₛₗ[σ] 𝒮 V' := (V'.ω (1, (scalarFin n u)⁻¹)).toLinearMap ∘ₛₗ L
  have hβ_eq : (AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E)).val).comp
      (AddMonoidHom.mulLeft (u.val * a.val.val)) = AddMonoidHom.mulLeft a.val.val := by
    refine AddMonoidHom.ext fun z ↦ ?_
    change (u⁻¹ : unitary (𝔸f E)).val * (u.val * a.val.val * z) = a.val.val * z
    rw [← mul_assoc, ← mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mul]
  have hL₀ : V.ScalesTranslationsTo V' σ (AddMonoidHom.mulLeft a.val.val) L₀ := by
    rw [← hβ_eq]
    exact hL.omega_inv_comp u
  have hψ_a (z : 𝔸f E) : σ (selfDualAddChar E z) =
      selfDualAddChar (WithPlaceEmbedding E pe') (a.val.val * star a.val.val * z) := by
    rw [hψ z, star_mul', mul_mul_mul_comm, mul_star_self_of_mem u.2, one_mul]
  have ha_surj : ∀ y ∈ stdLattice (WithPlaceEmbedding E pe') n, ∃ x ∈ stdLattice E n,
      (AddMonoidHom.mulLeft a.val.val) ∘ x = y := by
    intro (y : n → 𝔸f E) (hy : y ∈ stdLattice E n)
    refine ⟨a⁻¹.val.val • y, smul_mem_stdLattice a⁻¹.val.2 hy, funext fun i ↦ ?_⟩
    change a.val.val * (a⁻¹.val.val * y i) = y i
    rw [← mul_assoc, ← Subring.coe_mul, a.mul_inv, Subring.coe_one, one_mul]
  obtain ⟨c, hc⟩ := hL₀.exists_map_vacElem ha_surj
  have h_move {f : 𝒮 V} {f' : 𝒮 V'} (h : L₀ f = c • f') :
      L f = c • V'.ω (1, scalarFin n u) f' := by
    simpa [L₀, rep_apply_apply, Prod.mk_one_one] using congrArg (V'.ω (1, scalarFin n u)) h
  refine ⟨c, u, h_move hc, fun Ψ hΨ ↦ h_move ?_⟩
  obtain ⟨d, rfl : ∑ y ∈ d.support, d y • schrodingerAct (E := E) R y (boxIndicator n R) = Ψ⟩ :=
    mem_range_schrodingerCombination hR hΨ
  let E' := WithPlaceEmbedding E pe'
  let R' : Set (FinPlace E') := R
  have hR' : R'.IsConjDisjoint := hR
  let a' (y : n → 𝔸f E) : n → 𝔸f E' := a.val.val • y
  have h_term (y : n → 𝔸f E) :
      L₀ (V.schrodingerOp R (schrodingerAct (E := E) R y (boxIndicator n R)) V.vacElem) =
        c • V'.schrodingerOp R'
          (schrodingerAct (E := E') R' (a' y) (boxIndicator n R'))
          V'.vacElem := by
    rw [V.schrodingerOp_schrodingerAct_boxIndicator hR,
      V'.schrodingerOp_schrodingerAct_boxIndicator hR',
      projOn_vacElem, projOn_vacElem, hL₀.map_rho vacElem_mem_finitePart, hc, map_smul]
    have h_comp : (fun i ↦ a.val.val * (idem R.conjClosure * y i) : n → 𝔸f E') =
        idem R'.conjClosure • a' y := by
      funext i
      change a.val.val * (idem R.conjClosure * y i) = idem R.conjClosure * (a.val.val * y i)
      ring
    exact congrArg (fun v : n → 𝔸f E' ↦ c • V'.ϱ (finVec v) V'.vacElem) h_comp
  let Ψ' : (n → 𝔸f E') → ℂ := σ ∘ ∑ y ∈ d.support, d y • schrodingerAct (E := E) R y (boxIndicator n R)
  have h_sum : Ψ' = ∑ y ∈ d.support, σ (d y) •
        schrodingerAct (E := E') R' (a' y) (boxIndicator n R') := by
    ext x
    let x₀ : n → 𝔸f E := x
    change σ ((∑ y ∈ d.support, d y • schrodingerAct (E := E) R y (boxIndicator n R)) x₀) =
      (∑ y ∈ d.support, σ (d y) • schrodingerAct (E := E') R' (a' y) (boxIndicator n R')) x
    rw [Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact congrArg (σ (d y) * ·) (congrFun (map_schrodingerAct_boxIndicator_sameField pe' hψ_a ha y) x₀)
  change L₀ (V.schrodingerOp R (∑ y ∈ d.support, d y • schrodingerAct (E := E) R y (boxIndicator n R)) V.vacElem) =
    c • V'.schrodingerOp R' Ψ' V'.vacElem
  rw [h_sum]
  simp only [map_sum, map_smul, map_smulₛₗ, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, h_term, Finset.smul_sum, smul_comm c]

/-- Two-CM-type square of `multiplierRatioTo σ g g` on `WithPlaceEmbedding E pe'`:
`(multiplierRatioTo σ g g) ^ 2 = upsilonU1' (detFin 1 g) / σ (upsilonU1 (detFin 1 g))`. -/
lemma multiplierRatioTo_sq_sameField {n : Type} [Fintype n] [DecidableEq n]
    (pe' : PlaceEmbedding E) [WeilData (WithPlaceEmbedding E pe')]
    (σ : ℂ →+* ℂ) (g : Gf E n) :
    (multiplierRatioTo (E := E) (E' := WithPlaceEmbedding E pe') σ g g) ^ 2 =
      (upsilonU1 (E := WithPlaceEmbedding E pe')).val (detFin 1 g) /
        σ (upsilonU1.val (detFin 1 g)) := by
  let E' := WithPlaceEmbedding E pe'
  let g' : Gf E' n := g
  set m₁ : ℂ := finMultiplier (E := E) g
  set m₂ : ℂ := finMultiplier (E := E') g'
  have h_eq : multiplierRatioTo (E := E) (E' := E') σ g g' = σ m₁ / m₂ :=
    multiplierRatioTo_eq_div (E := E) (E' := E') (β := AddMonoidHom.id (𝔸f E))
      (fun _ hx ↦ hx) (fun y hy ↦ ⟨y, hy, rfl⟩) (fun _ hx ↦ hx) (fun _ ↦ rfl) σ
  have h_norm₁ := norm_finMultiplier_sq (E := E) g
  have h_norm₂ := norm_finMultiplier_sq (E := E') g'
  have h_mul_conj : σ m₁ * σ (star m₁) = m₂ * star m₂ := by
    rw [← map_mul]
    change σ (m₁ * starRingEnd ℂ m₁) = m₂ * starRingEnd ℂ m₂
    rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      h_norm₁, h_norm₂, Complex.ofReal_natCast, Complex.ofReal_natCast, map_natCast]
    rfl
  have h_det : Unitary.toUnits (detFin 1 g) = finIdeleIncl g.val.det := by
    refine Units.ext (Prod.ext ?_ (G.det_snd (1, g)))
    exact (det_fst (1, g)).trans (funext fun _ ↦ by simp)
  have h_det' : Unitary.toUnits (detFin (E := E') 1 g') = finIdeleIncl (K := E') g'.val.det := h_det
  have h_ratio₁ : star m₁ = upsilonU1.val (detFin 1 g) * m₁ := by
    change starRingEnd ℂ (finMultiplier (E := E) g) = _
    rw [upsilonU1_apply, h_det, upsilon_mul_finMultiplier]
  have h_ratio₂ : star m₂ = (upsilonU1 (E := E')).val (detFin (E := E') 1 g') * m₂ := by
    change starRingEnd ℂ (finMultiplier (E := E') g') = _
    rw [upsilonU1_apply (E := E'), h_det', upsilon_mul_finMultiplier (E := E')]
  have h_norm : σ m₁ ^ 2 * σ (upsilonU1.val (detFin 1 g)) =
      (upsilonU1 (E := E')).val (detFin (E := E') 1 g') * m₂ ^ 2 := by
    rw [h_ratio₁, h_ratio₂, map_mul] at h_mul_conj
    linear_combination h_mul_conj
  change (multiplierRatioTo (E := E) (E' := E') σ g g') ^ 2 =
    (upsilonU1 (E := E')).val (detFin (E := E') 1 g') / σ (upsilonU1.val (detFin 1 g))
  rw [h_eq, div_pow, div_eq_div_iff (pow_ne_zero 2 (finMultiplier_ne_zero (E := E') g')) (by simp)]
  exact h_norm

/-- Two-CM-type cancellation `multiplierRatioTo σ g g * star (multiplierRatioTo σ' g g) = 1`
for `σ' x = star (σ (star x))`. -/
lemma multiplierRatioTo_mul_conj_sameField {n : Type} [Fintype n] [DecidableEq n]
    (pe' : PlaceEmbedding E) [WeilData (WithPlaceEmbedding E pe')]
    {σ σ' : ℂ →+* ℂ} (hσ' : ∀ x : ℂ, σ' x = star (σ (star x))) (g : Gf E n) :
    multiplierRatioTo (E := E) (E' := WithPlaceEmbedding E pe') σ g g *
        star (multiplierRatioTo (E := E) (E' := WithPlaceEmbedding E pe') σ' g g) = 1 := by
  let E' := WithPlaceEmbedding E pe'
  let g' : Gf E' n := g
  set m₁ : ℂ := finMultiplier (E := E) g
  set m₂ : ℂ := finMultiplier (E := E') g'
  have h_eq (τ : ℂ →+* ℂ) : multiplierRatioTo (E := E) (E' := E') τ g g' = τ m₁ / m₂ :=
    multiplierRatioTo_eq_div (E := E) (E' := E') (β := AddMonoidHom.id (𝔸f E))
      (fun _ hx ↦ hx) (fun y hy ↦ ⟨y, hy, rfl⟩) (fun _ hx ↦ hx) (fun _ ↦ rfl) τ
  have h_norm₁ := norm_finMultiplier_sq (E := E) g
  have h_norm₂ := norm_finMultiplier_sq (E := E') g'
  have h_mul_conj : σ m₁ * σ (star m₁) = m₂ * star m₂ := by
    rw [← map_mul]
    change σ (m₁ * starRingEnd ℂ m₁) = m₂ * starRingEnd ℂ m₂
    rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      h_norm₁, h_norm₂, Complex.ofReal_natCast, Complex.ofReal_natCast, map_natCast]
    rfl
  have h_ne : m₂ ≠ 0 := finMultiplier_ne_zero (E := E') g'
  change multiplierRatioTo (E := E) (E' := E') σ g g' *
      star (multiplierRatioTo (E := E) (E' := E') σ' g g') = 1
  rw [h_eq σ, h_eq σ', star_div₀, hσ', star_star, div_mul_div_comm, h_mul_conj,
    div_self (mul_ne_zero h_ne (star_ne_zero.2 h_ne))]

omit [WeilData E] in
/-- **Two-CM-type Galois conjugation of `U(1)` automorphic characters on `WithPlaceEmbedding E pe'`:**
Generalizes `AutChar.HasWeight.exists_conj` from fixed CM type to ANY conjugate CM type `pe'`
satisfying `∀ v x, σ (Φ v x) = Φ_{pe'} (p v) x` (in particular `cE.conjBy σ` for EVERY
`σ : ℂ ≃+* ℂ`, with ZERO `PreservesCMType`). -/
lemma AutChar.HasWeight.exists_conj_sameField (pe' : PlaceEmbedding E)
    {μ : AutChar E} {e : InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h : μ.HasWeight e ψ) {σ : ℂ ≃+* ℂ} {p : InfinitePlace E ≃ InfinitePlace E}
    (hσp : ∀ (v : InfinitePlace E) (x : E),
      σ (@PlaceEmbedding.Φ E _ ‹CMType E›.toPlaceEmbedding v x) =
        @PlaceEmbedding.Φ E _ pe' (p v) x) :
    ∃ ν : AutChar (WithPlaceEmbedding E pe'),
      ν.HasWeight (e ∘ p.symm)
        (fun w : FinPlace (WithPlaceEmbedding E pe') ↦
          let w₀ : FinPlace E := w
          (ψ w₀).ringHomComp (σ : ℂ →+* ℂ)) ∧
      ∀ u : unitary (𝔸 E), (u : 𝔸 E).fst = 1 → ν.val u = σ (μ.val u) := by
  let E' := WithPlaceEmbedding E pe'
  let Φ₀ : InfinitePlace E → E →+* ℂ := @PlaceEmbedding.Φ E _ ‹CMType E›.toPlaceEmbedding
  let toU : unitary (𝔸 E') →* unitary (𝔸 E) :=
    { toFun u := u
      map_one' := rfl
      map_mul' _ _ := rfl }
  let finOnly : unitary (𝔸 E) →* unitary (𝔸 E) :=
    { toFun u := ⟨(1, (u : 𝔸 E).snd), by
        have hu := Unitary.mem_iff.1 u.2
        have h1 : star (u : 𝔸 E).snd * (u : 𝔸 E).snd = 1 := congrArg Prod.snd hu.1
        have h2 : (u : 𝔸 E).snd * star (u : 𝔸 E).snd = 1 := congrArg Prod.snd hu.2
        rw [Unitary.mem_iff]
        exact ⟨Prod.ext (by simp) h1, Prod.ext (by simp) h2⟩⟩
      map_one' := Subtype.ext (Prod.ext rfl rfl)
      map_mul' _ _ := Subtype.ext (Prod.ext (by simp) rfl) }
  let χ : unitary (𝔸 E') →* ℂ :=
    { toFun u := (∏ v : InfinitePlace E, (toU u : 𝔸 E).fst (p v) ^ e v) * σ (μ.val (finOnly (toU u)))
      map_one' := by simp
      map_mul' u v := by
        simp only [map_mul, Submonoid.coe_mul, Prod.fst_mul, Pi.mul_apply, mul_zpow,
          Finset.prod_mul_distrib, Circle.coe_mul]
        ring }
  have hχ (u : unitary (𝔸 E')) :
      χ u = (∏ v : InfinitePlace E, (toU u : 𝔸 E).fst (p v) ^ e v) * σ (μ.val (finOnly (toU u))) := rfl
  have h_rat : rationalU1 (E := E') ≤ χ.ker := by
    intro u hu
    obtain ⟨y', hy⟩ := exists_unitary_of_mem_rationalU1 (E := E') hu
    let y : unitary E := y'
    have hy_snd : algebraMap E (𝔸f E) (y : E) = (toU u : 𝔸 E).snd := congrArg Prod.snd hy
    have hu_snd := Unitary.mem_iff.1 (toU u).2
    let u_orig : unitary (𝔸 E) := ⟨@toAdele E _ _ ‹CMType E›.toPlaceEmbedding (y : E), by
      have hyu := Unitary.mem_iff.1 y.2
      rw [Unitary.mem_iff]
      refine ⟨Prod.ext (funext fun v ↦ ?_) ?_, Prod.ext (funext fun v ↦ ?_) ?_⟩
      · change star (Φ₀ v (y : E)) * Φ₀ v (y : E) = 1
        rw [← map_star_complex, ← map_mul, hyu.1, map_one]
      · change star (algebraMap E (𝔸f E) (y : E)) * algebraMap E (𝔸f E) (y : E) = 1
        rw [hy_snd]; exact congrArg Prod.snd hu_snd.1
      · change Φ₀ v (y : E) * star (Φ₀ v (y : E)) = 1
        rw [← map_star_complex, ← map_mul, hyu.2, map_one]
      · change algebraMap E (𝔸f E) (y : E) * star (algebraMap E (𝔸f E) (y : E)) = 1
        rw [hy_snd]; exact congrArg Prod.snd hu_snd.2⟩
    have hu_orig_rat : u_orig ∈ rationalU1 (E := E) := ⟨(y : E), rfl⟩
    let archInv : unitary (𝔸 E) := u_orig⁻¹ * finOnly (toU u)
    have h_decomp : finOnly (toU u) = u_orig * archInv := (mul_inv_cancel_left u_orig _).symm
    have h_archInv_snd : (archInv : 𝔸 E).snd = 1 := by
      change star (algebraMap E (𝔸f E) (y : E)) * (toU u : 𝔸 E).snd = 1
      rw [hy_snd]
      exact congrArg Prod.snd hu_snd.1
    have h_archInv_fst (v : InfinitePlace E) : (archInv : 𝔸 E).fst v = (Φ₀ v (y : E))⁻¹ := by
      change star (Φ₀ v (y : E)) * 1 = (Φ₀ v (y : E))⁻¹
      rw [mul_one]
      have h_unit : star (Φ₀ v (y : E)) * Φ₀ v (y : E) = 1 := by
        rw [← map_star_complex, ← map_mul, (Unitary.mem_iff.1 y.2).1, map_one]
      exact (inv_eq_of_mul_eq_one_left h_unit).symm
    have hμ_orig : μ.val u_orig = 1 := μ.property u_orig hu_orig_rat
    have hμ_arch : (μ.val archInv : ℂ) = ∏ v : InfinitePlace E, (Φ₀ v (y : E))⁻¹ ^ e v := by
      have h_mem : (archInv : 𝔸 E).snd ∈ Ô E := h_archInv_snd ▸ one_mem _
      have h_eq := h.apply_eq archInv h_mem
      have h_tame : (∏ᶠ w : FinPlace E, ψ w (reduceAt w ⟨(archInv : 𝔸 E).snd, h_mem⟩)) = 1 :=
        finprod_eq_one_of_forall_eq_one fun w ↦ by
          have h1 : (⟨(archInv : 𝔸 E).snd, h_mem⟩ : Ô E) = 1 := Subtype.ext h_archInv_snd
          rw [h1, map_one, map_one]
      simpa [h_archInv_fst, h_tame] using h_eq
    have h_arch_u (v : InfinitePlace E) : (toU u : 𝔸 E).fst (p v) = σ (Φ₀ v (y : E)) :=
      (congrArg (fun a : 𝔸 E' ↦ a.fst (p v)) hy).symm.trans (hσp v (y : E)).symm
    change χ u = 1
    rw [hχ, h_decomp, map_mul, hμ_orig, one_mul, hμ_arch, map_prod]
    simp_rw [h_arch_u, map_zpow₀, map_inv₀, _root_.inv_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun v _ ↦ mul_inv_cancel₀ (zpow_ne_zero _ ?_)
    intro h0
    have h1 := congrArg (fun a ↦ σ (Φ₀ v a)) (Unitary.mem_iff.1 y.2).2
    rw [map_mul, map_mul, h0, zero_mul, map_one, map_one] at h1
    exact zero_ne_one h1
  let ψ' : (w : FinPlace E') → MulChar (ResField w) ℂ :=
    fun w ↦ let w₀ : FinPlace E := w; (ψ w₀).ringHomComp (σ : ℂ →+* ℂ)
  have h_level : ∀ w : FinPlace E', w ∉ h.finite_ramification.toFinset → ψ' w = 1 := by
    intro w hw
    let w₀ : FinPlace E := w
    have hψ1 : ψ w₀ = 1 := by
      by_contra hne
      exact hw (h.finite_ramification.mem_toFinset.2 hne)
    change (ψ w₀).ringHomComp (σ : ℂ →+* ℂ) = 1
    simp [hψ1]
  have h_formula : ∀ (u : unitary (𝔸 E')) (hu : (u : 𝔸 E').snd ∈ Ô E'),
      χ u = (∏ v : InfinitePlace E', (u : 𝔸 E').fst v ^ (e ∘ p.symm) v) *
        ∏ᶠ w : FinPlace E', ψ' w (reduceAt w ⟨(u : 𝔸 E').snd, hu⟩) := by
    intro u hu
    rw [hχ, ← p.symm.prod_comp]
    have h_fin_eq : (μ.val (finOnly (toU u)) : ℂ) =
        ∏ᶠ w : FinPlace E, ψ w (reduceAt w ⟨(toU u : 𝔸 E).snd, hu⟩) := by
      have h1 := h.apply_eq (finOnly (toU u)) hu
      simpa [finOnly] using h1
    rw [h_fin_eq, MulEquivClass.map_finprod]
    congr 1
    exact Finset.prod_congr rfl fun v _ ↦ by
      simp only [p.apply_symm_apply, Function.comp_apply]
      rfl
  obtain ⟨ν, hν, hνχ⟩ := AutChar.exists_hasWeight (E := E')
    (S := h.finite_ramification.toFinset) (e := e ∘ p.symm) (ψ := ψ') χ h_rat h_level h_formula
  refine ⟨ν, hν, fun u hu ↦ ?_⟩
  let u' : unitary (𝔸 E') := u
  have h_fin_self : finOnly (toU u') = u := Subtype.ext (Prod.ext hu.symm rfl)
  change (ν.val u' : ℂ) = σ (μ.val u)
  rw [hνχ u', hχ u', h_fin_self]
  have hfst : ∀ v : InfinitePlace E, (toU u' : 𝔸 E).fst (p v) = 1 := fun v ↦ by
    change (u : 𝔸 E).fst (p v) = 1
    rw [hu]; rfl
  simp [hfst]

/-- Any finite adele `b` conjugating `selfDualAddChar` from `E` to `WithPlaceEmbedding E pe'` is
a unit in `𝔸f E`. -/
lemma isUnit_of_map_selfDualAddChar_sameField (pe' : PlaceEmbedding E)
    [WeilData (WithPlaceEmbedding E pe')] {σ : ℂ →+* ℂ} {b : 𝔸f E}
    (hψ : ∀ z : 𝔸f E, σ (selfDualAddChar E z) =
      selfDualAddChar (WithPlaceEmbedding E pe') (b * star b * z)) :
    IsUnit b := by
  obtain ⟨u, a, rfl, -⟩ :=
    exists_unitary_mul_unit (R := (∅ : Set (FinPlace E))) disjoint_bot_left
      (v_eq_one_of_map_selfDualAddChar_sameField pe' hψ)
  exact isUnit_coe.mul (a.isUnit.map (Ô E).subtype)

/-- Two-CM-type Weil-operator intertwining on `WithPlaceEmbedding E pe'`: for ANY `b : 𝔸f E`
with `σ (selfDualAddChar E z) = selfDualAddChar E' (b * star b * z)` (covering both `b ∈ (Ô E)ˣ` on
`[k : ℚ] ≥ 2` and arbitrary `b ∈ (𝔸f E)ˣ` at `k = ℚ`), `L (V.ω (1, g) f) = multiplierRatioTo σ g g •
V'.ω (1, g) (L f)` on `V.finitePart`. -/
theorem Space.ScalesTranslationsTo.map_omega_sameField {n : Type} [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (pe' : PlaceEmbedding E) [WeilData (WithPlaceEmbedding E pe')]
    {V : Space E n s} {V' : Space (WithPlaceEmbedding E pe') n s}
    {σ : ℂ →+* ℂ} {b : 𝔸f E} {L : 𝒮 V →ₛₗ[σ] 𝒮 V'}
    (hL : V.ScalesTranslationsTo V' σ (AddMonoidHom.mulLeft b) L)
    (hψ : ∀ z : 𝔸f E, σ (selfDualAddChar E z) =
      selfDualAddChar (WithPlaceEmbedding E pe') (b * star b * z))
    (g : Gf E n) {f : 𝒮 V} (hf : f ∈ V.finitePart) :
    L (V.ω (1, g) f) =
      multiplierRatioTo (E := E) (E' := WithPlaceEmbedding E pe') σ g g • V'.ω (1, g) (L f) := by
  let E' := WithPlaceEmbedding E pe'
  obtain ⟨u, a, rfl, -⟩ :=
    exists_unitary_mul_unit (R := (∅ : Set (FinPlace E))) disjoint_bot_left
      (v_eq_one_of_map_selfDualAddChar_sameField pe' hψ)
  let u' : unitary (𝔸f E') := u
  have hβ_pt (z : 𝔸f E) :
      ((AddMonoidHom.mulLeft (u'⁻¹ : unitary (𝔸f E')).val).comp
        (AddMonoidHom.mulLeft (u.val * a.val.val))) z = a.val.val * z := by
    change (u⁻¹ : unitary (𝔸f E)).val * (u.val * a.val.val * z) = a.val.val * z
    rw [← mul_assoc, ← mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mul]
  have hβ : ∀ x ∈ stdLattice E n,
      ⇑((AddMonoidHom.mulLeft (u'⁻¹ : unitary (𝔸f E')).val).comp
        (AddMonoidHom.mulLeft (u.val * a.val.val))) ∘ x ∈ stdLattice E' n := by
    intro x hx i
    change ((AddMonoidHom.mulLeft (u'⁻¹ : unitary (𝔸f E')).val).comp
      (AddMonoidHom.mulLeft (u.val * a.val.val))) (x i) ∈ Ô E
    rw [hβ_pt]
    exact (Ô E).mul_mem a.val.2 (hx i)
  have hβ_surj : ∀ y ∈ stdLattice E' n, ∃ x ∈ stdLattice E n,
      ⇑((AddMonoidHom.mulLeft (u'⁻¹ : unitary (𝔸f E')).val).comp
        (AddMonoidHom.mulLeft (u.val * a.val.val))) ∘ x = y := by
    intro (y : n → 𝔸f E) (hy : y ∈ stdLattice E n)
    refine ⟨a⁻¹.val.val • y, smul_mem_stdLattice a⁻¹.val.2 hy, funext fun i ↦ ?_⟩
    change ((AddMonoidHom.mulLeft (u'⁻¹ : unitary (𝔸f E')).val).comp
      (AddMonoidHom.mulLeft (u.val * a.val.val))) (a⁻¹.val.val * y i) = y i
    rw [hβ_pt, ← mul_assoc, ← Subring.coe_mul, a.mul_inv, Subring.coe_one, one_mul]
  have hβ_refl : ∀ x : n → 𝔸f E,
      ⇑((AddMonoidHom.mulLeft (u'⁻¹ : unitary (𝔸f E')).val).comp
        (AddMonoidHom.mulLeft (u.val * a.val.val))) ∘ x ∈ stdLattice E' n →
        x ∈ stdLattice E n := by
    intro x hx i
    have hxi : a.val.val * x i ∈ Ô E := by
      have h0 : ((AddMonoidHom.mulLeft (u'⁻¹ : unitary (𝔸f E')).val).comp
        (AddMonoidHom.mulLeft (u.val * a.val.val))) (x i) ∈ Ô E := hx i
      rwa [hβ_pt] at h0
    have h1 : a⁻¹.val.val * (a.val.val * x i) ∈ Ô E := (Ô E).mul_mem a⁻¹.val.2 hxi
    rwa [← mul_assoc, ← Subring.coe_mul, a.inv_mul, Subring.coe_one, one_mul] at h1
  have hφ (x : n → 𝔸f E) :
      ⇑(AddMonoidHom.mulLeft (u.val * a.val.val)) ∘ (g.val.val *ᵥ x) =
        g.val.val *ᵥ (⇑(AddMonoidHom.mulLeft (u.val * a.val.val)) ∘ x) := by
    funext i
    change u.val * a.val.val * (g.val.val *ᵥ x) i = (g.val.val *ᵥ fun j ↦ u.val * a.val.val * x j) i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  exact hL.map_omega_of_unitary u' hβ hβ_surj hβ_refl hφ hf

/-- Two-CM-type norm of `multiplierRatioTo σ g g` on `WithPlaceEmbedding E pe'` equals `1`. -/
lemma norm_multiplierRatioTo_sameField {n : Type} [Fintype n] [DecidableEq n]
    (pe' : PlaceEmbedding E) [WeilData (WithPlaceEmbedding E pe')]
    (σ : ℂ →+* ℂ) (g : Gf E n) :
    ‖multiplierRatioTo (E := E) (E' := WithPlaceEmbedding E pe') σ g g‖ = 1 :=
  norm_multiplierRatioTo (E := E) (E' := WithPlaceEmbedding E pe') (β := AddMonoidHom.id (𝔸f E))
    (fun _ h ↦ h) (fun y hy ↦ ⟨y, hy, rfl⟩) (fun _ h ↦ h) (fun _ ↦ rfl) σ

end SameFieldTwoCM

/-! ## 7. Cross-`WeilData` composition of `Space.IsJetConjugationToPi` (`two-target-check.md` §C.11) -/

section CrossWeilDataTransport

open NumberField InfinitePlace WeilData Space stdLattice

/-- Composing a two-space per-place jet conjugation `L₂ : 𝒮 V →ₛₗ[σ'] 𝒮[W₂] V₂` with a
cross-`WeilData` change `D : WeilDataChange W₁ W₂ r` transports `L₂` directly into the first
target `𝒮[W₁] V₁` (`two-target-lower-witness.md` §5 eqs. (7)–(8), `two-target-check.md` item 11),
scaling the per-place target profile by unit-modulus phases `D.phase` (`‖t₁ τ‖ = ‖t₂ τ‖`),
multiplying the finite translation scale `b₂` by the unitary idele `D.u`, preserving
self-dual additive-character covariance and vacuum nonvanishing, and never using `W₂.υ`. -/
theorem Space.IsJetConjugationToPi.comp_weilDataChange
    {E E' n : Type} [Field E] [CMType E] [W : WeilData E] [Field E'] [CMType E']
    {W₁ W₂ : WeilData E'} {r : E'ˣ} (D : WeilDataChange W₁ W₂ r)
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space E n ε} {V₁ V₂ : Space E' n ε} [V₁.IsStd] [V₂.IsStd]
    {σ' : ℂ →+* ℂ} {φE : E ≃+* E'} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s₀ : InfinitePlace E → ℂ} {t₂ : InfinitePlace E' → ℂ} {b₂ : 𝔸f E'}
    {L₂ : @𝒮 E _ _ W n _ _ ε V →ₛₗ[σ'] @𝒮 E' _ _ W₂ n _ _ ε V₂}
    (hL₂ : @Space.IsJetConjugationToPi E E' _ _ W _ _ W₂ n _ _ ε V V₂ σ' e s₀ t₂
      ((AddMonoidHom.mulLeft b₂).comp (adeleMap φE.toRingHom).toAddMonoidHom) L₂)
    (hb₂_norm : ∀ w : FinPlace E', Valued.v ((b₂ * star b₂) w) = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      let L₁ : @𝒮 E _ _ W n _ _ ε V →ₛₗ[σ'] @𝒮 E' _ _ W₁ n _ _ ε V₁ :=
        (c • D.modelMap V₁ V₂).toLinearMap ∘ₛₗ L₂
      let t₁ : InfinitePlace E' → ℂ := fun τ ↦ D.phase τ * t₂ τ
      let b₁ : 𝔸f E' := D.u.val * b₂
      (∀ τ : InfinitePlace E', ‖t₁ τ‖ = ‖t₂ τ‖) ∧
      (∀ τ : InfinitePlace E', t₂ τ ≠ 0 → t₁ τ ≠ 0) ∧
      (L₂ (@Space.vacElem E _ _ W n _ _ ε V) ≠ 0 →
        L₁ (@Space.vacElem E _ _ W n _ _ ε V) ≠ 0) ∧
      ((∀ z : 𝔸f E,
          σ' (@stdLattice.selfDualAddChar E _ _ W z) =
            @stdLattice.selfDualAddChar E' _ _ W₂ (b₂ * star b₂ * adeleMap φE.toRingHom z)) →
        ∀ z : 𝔸f E,
          σ' (@stdLattice.selfDualAddChar E _ _ W z) =
            @stdLattice.selfDualAddChar E' _ _ W₁ (b₁ * star b₁ * adeleMap φE.toRingHom z)) ∧
      @Space.IsJetConjugationToPi E E' _ _ W _ _ W₁ n _ _ ε V V₁ σ' e s₀ t₁
        ((AddMonoidHom.mulLeft b₁).comp (adeleMap φE.toRingHom).toAddMonoidHom) L₁ := by
  obtain ⟨c, hc_norm, hjet⟩ := D.exists_jetSeriesPi_eq V₁ V₂
  have hc_ne : c ≠ 0 := norm_pos_iff.1 (hc_norm.symm ▸ one_pos)
  have h_semi₂ := @Space.ScalesTranslationsTo.map_semichar E E' _ _ W _ _ W₂ n _ _ ε V V₂ σ' _ L₂
    hL₂.scalesTranslations
  have h_mem₂ := @Space.ScalesTranslationsTo.map_mem E E' _ _ W _ _ W₂ n _ _ ε V V₂ σ' _ L₂
    hL₂.scalesTranslations
  have h_rho₂ := @Space.ScalesTranslationsTo.map_rho E E' _ _ W _ _ W₂ n _ _ ε V V₂ σ' _ L₂
    hL₂.scalesTranslations
  have h_jc₂ := @Space.IsJetConjugationToPi.isJetConjugate E E' _ _ W _ _ W₂ n _ _ ε V V₂ σ'
    e s₀ t₂ _ L₂ hL₂
  let : WeilData E' := W₁
  refine ⟨c, hc_norm, fun τ ↦ by simp [D.norm_phase],
    fun τ ht₂ ↦ mul_ne_zero (D.phase_ne_zero τ) ht₂, fun hvac h0 ↦ ?_, fun hψ₂ z ↦ ?_,
    ⟨⟨fun {x} hx ↦ ?_, fun {f} hf ↦ ?_, fun {f} hf x ↦ ?_⟩, fun f hf ↦ ?_⟩⟩
  · have h_map0 : D.modelMap V₁ V₂ (L₂ (@Space.vacElem E _ _ W n _ _ ε V)) = 0 :=
      (smul_eq_zero.1 h0).resolve_left hc_ne
    exact hvac (D.modelMap_injective V₁ V₂ (h_map0.trans (map_zero _).symm))
  · rw [D.selfDualAddChar_mul_unitary, hψ₂ z]
  · obtain ⟨u₂, a₂, hb₂_eq, -⟩ :=
      exists_unitary_mul_unit (R := (∅ : Set (FinPlace E'))) disjoint_bot_left hb₂_norm
    let y : n → 𝔸f E' := a₂.val.val • (adeleMap φE.toRingHom ∘ x)
    have hy : y ∈ stdLattice E' n := fun i ↦
      (Ô E').mul_mem a₂.val.2 ((adeleMap_mem_Ô φE.toRingHom).2 (hx i))
    have h_comp₁ : ⇑((AddMonoidHom.mulLeft (D.u.val * b₂)).comp
        (adeleMap φE.toRingHom).toAddMonoidHom) ∘ x = (D.u * u₂ : unitary (𝔸f E')).val • y := by
      funext i
      change D.u.val * b₂ * adeleMap φE.toRingHom (x i) =
        (D.u.val * u₂.val) * (a₂.val.val * adeleMap φE.toRingHom (x i))
      rw [hb₂_eq]
      ring
    have h_comp₂ : ⇑((AddMonoidHom.mulLeft b₂).comp
        (adeleMap φE.toRingHom).toAddMonoidHom) ∘ x = u₂.val • y := by
      funext i
      change b₂ * adeleMap φE.toRingHom (x i) = u₂.val * (a₂.val.val * adeleMap φE.toRingHom (x i))
      rw [hb₂_eq, mul_assoc]
    rw [h_comp₁, @stdLattice.semichar_smul_unitary E' n _ _ W₁ _ (D.u * u₂) y,
      D.semichar_eq_of_mem_stdLattice hy, ← @stdLattice.semichar_smul_unitary E' n _ _ W₂ _ u₂ y,
      ← h_comp₂]
    exact h_semi₂ hx
  · exact V₁.finitePart.smul_mem c (D.map_mem_finitePart V₁ V₂ (h_mem₂ hf))
  · change c • D.modelMap V₁ V₂ (L₂ (@Space.ϱ E _ _ W n _ _ ε V (@finVec E _ _ W n x) f)) =
      @Space.ϱ E' _ _ W₁ n _ _ ε V₁
        (@finVec E' _ _ W₁ n (⇑((AddMonoidHom.mulLeft (D.u.val * b₂)).comp
          (adeleMap φE.toRingHom).toAddMonoidHom) ∘ x))
        (c • D.modelMap V₁ V₂ (L₂ f))
    rw [h_rho₂ hf x, D.map_finVec, map_smul]
    refine congrArg (fun v ↦ c • V₁.ϱ (finVec v) (D.modelMap V₁ V₂ (L₂ f))) (funext fun i ↦ ?_)
    change D.u.val * (b₂ * adeleMap φE.toRingHom (x i)) =
      D.u.val * b₂ * adeleMap φE.toRingHom (x i)
    rw [mul_assoc]
  · change (MvPowerSeries.map σ' (@Space.jetSeriesPi E _ _ W n _ _ ε V s₀ f)) =
      (@Space.jetSeriesPi E' _ _ W₁ n _ _ ε V₁ (fun τ ↦ D.phase τ * t₂ τ)
        (c • D.modelMap V₁ V₂ (L₂ f))).rename (Prod.map e.symm id)
    rw [h_jc₂ f hf, hjet t₂ (L₂ f), map_smul]
    ext α
    simp [MvPowerSeries.coeff_rename]

end CrossWeilDataTransport

end ConjugateDatumRepair

end New

end
