import Lib.General.NumberTheory.PadicLimitsValuation
import New.Derivatives.Vacuum.CharacterChartAlgebra

/-! # The uniformizer and tame generator on one Raynaud kernel chart -/

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat NumberField New New.Space New.Raynaud
open MvPowerSeries Matrix Tate.FormalInverse Tate.ParamsJacobian
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

/-- The row presentation and projector identities of either marked prime in
the first-exit criterion. The complementary matrix is the Jacobian of the
uniformizer itself. -/
structure RaynaudFirstExitQuotient {I : Type} [Fintype I] [DecidableEq I]
    (p h : ℕ) [Fact p.Prime] (H : Fin h → MvPowerSeries I ℂ_[p])
    (Sε Sπ : I → MvPowerSeries I ℂ_[p]) (ζ : ℂ_[p]) : Prop where
  rows : ∀ ℓ : I → ℂ_[p], (∀ j, ‖ℓ j‖ ≤ 1) → ∃ c : Fin h → ℂ_[p], (∀ j, ‖c j‖ ≤ 1) ∧
    ∃ (n : ℕ) (N : Fin n → Matrix I I ℂ_[p]) (v : Fin n → I → ℂ_[p]),
      (∀ i, N i ∈ ({jac Sπ} : Set _)) ∧ (∀ i j, ‖v i j‖ ≤ 1) ∧
      ℓ = ∑ j, c j • grad (H j) + ∑ i, v i ᵥ* N i
  projectors : ∀ N ∈ ({jac Sπ} : Set _), ∀ j : Fin h, ∃ B : Matrix I I ℂ_[p],
    (∀ i k, ‖B i k‖ ≤ 1) ∧
    N * Tate.CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ j.val) =
      B * Tate.CyclicBasis.proj (jac Sε) ζ (p ^ h) (p ^ j.val) * jac Sπ

/-- Formal identities for the chosen Raynaud generators over the coefficient field,
with the two scalar substitutions and multiplication by p in the same variables. -/
structure RaynaudGeneratorAction {I : Type} (p h : ℕ) [Fact p.Prime]
    (H : Fin h → MvPowerSeries I ℂ_[p]) (Sε Sπ Sp : I → MvPowerSeries I ℂ_[p]) (ζ : ℂ_[p]) : Prop where
  tame_integral : ∀ i e, ‖coeff e (Sε i)‖ ≤ 1
  tame_center : ∀ i, constantCoeff (Sε i) = 0
  pi_integral : ∀ i e, ‖coeff e (Sπ i)‖ ≤ 1
  pi_center : ∀ i, constantCoeff (Sπ i) = 0
  periodic : Tate.LimitEndomorphism.iter Sε (p ^ h) = Sε
  pi_tame : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ
  p_tame : ∀ i, (Sp i).subst Sε = (Sε i).subst Sp
  p_pi : ∀ i, (Sp i).subst Sπ = (Sπ i).subst Sp
  integral : ∀ j e, ‖coeff e (H j)‖ ≤ 1
  center : ∀ j, constantCoeff (H j) = 0
  homogeneous : ∀ j, (H j).subst Sε = C (ζ ^ p ^ j.val) * H j

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
  {p : ℕ} [Fact p.Prime] [PadicPlace p] {σ : P.E s →+* ℂ} {I : Type} [Fintype I] [DecidableEq I]

local notation "R" => embValRing (p := p)
local notation "D" => valRingCp p
local notation "w₀" => placeOfEmb (ιₚ.comp σ)
local notation "κ₀" => (𝓞 (Parameters.E P s) ⧸ IsDedekindDomain.HeightOneSpectrum.asIdeal w₀)
attribute [local instance] geometricChartAlgebra

open Filter Topology in
/-- The residue test for a scalar eigenvalue may be made at any CM embedding
and on any order element, in particular on the Rosati conjugate of the lift. -/
theorem tame_row_scalar_limit {r : ℕ+} {χ : MulChar κ₀ R} (a : 𝓞 (P.E s))
    (lift : ∀ t, IsLocalRing.residue R (χ t) = cmPrimeResidue p σ t)
    (prim : IsPrimitiveRoot (ιₚ (χ (Ideal.Quotient.mk (w₀).asIdeal a) : ℂ)) (p ^ (r : ℕ) - 1))
    (φ : P.E s →+* ℂ) (x : 𝓞 (P.E s)) (j : ℕ)
    (row : reducedCMEmbedding p φ x = reducedCMEmbedding p σ a ^ p ^ j) :
    let ζ := ιₚ (χ (Ideal.Quotient.mk (w₀).asIdeal a) : ℂ)
    ∀ N : ℕ, ∃ n₀, ∀ n ≥ n₀,
      ‖ζ ^ p ^ j - ιₚ (φ (x : P.E s)) ^ (p ^ (r : ℕ)) ^ n‖ ≤ ‖(p : ℂ_[p])‖ ^ N := by
  intro ζ
  let q := p ^ (r : ℕ)
  have hq : 1 < q := one_lt_pow₀ (Fact.out : p.Prime).one_lt r.pos.ne'
  have unit : ‖ζ‖ = 1 := (prim.isOfFinOrder (Nat.sub_pos_of_lt hq).ne').norm_eq_one
  have fixed : ζ ^ q = ζ := by
    calc ζ ^ q = ζ ^ ((q-1)+1) := by rw [Nat.sub_add_cancel hq.le]
         _ = ζ := by rw [pow_succ,prim.pow_eq_one,one_mul]
  let b := Ideal.Quotient.mk (w₀).asIdeal a
  let y : valRingCp p := ⟨ζ ^ p ^ j, by simp [norm_pow,unit]⟩
  let x' : valRingCp p := ⟨ιₚ (φ (x : P.E s)), norm_ringOfIntegers_le (ιₚ.comp φ) x⟩
  have eq : IsLocalRing.residue R (integralCMEmbedding p φ x) = IsLocalRing.residue R (χ b ^ p ^ j) := by
    rw [map_pow,lift]
    exact row
  have close : ‖ιₚ ((integralCMEmbedding p φ x : R) : ℂ) - ιₚ ((χ b ^ p ^ j : R) : ℂ)‖ < 1 := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff] at eq
    rwa [← map_sub]
  have red : IsLocalRing.residue (valRingCp p) x' = IsLocalRing.residue _ y := by
    apply residue_eq_iff_valuation_sub_lt_one.mpr
    change ‖ιₚ (φ (x : P.E s)) - ζ ^ p ^ j‖₊ < 1
    apply (NNReal.coe_lt_coe).mp
    change ‖ιₚ (φ (x : P.E s)) - ιₚ ((χ b : ℂ) ^ p ^ j)‖ < 1 at close
    rwa [map_pow] at close
  have converges := tendsto_pow_pow_of_residue_eq (dvd_pow_self p r.pos.ne') red
    (show ‖y.val‖ = 1 by simp [y,norm_pow,unit]) (fun n ↦ by
      change (ζ ^ p ^ j) ^ q ^ n = ζ ^ p ^ j
      rw [pow_right_comm]
      exact congrArg (· ^ p ^ j) (by simpa using Function.iterate_fixed (f := fun z : ℂ_[p] ↦ z ^ q) fixed n))
  intro N
  have pos : 0 < ‖(p : ℂ_[p])‖ ^ N := pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) _
  obtain ⟨n₀,near⟩ := (Metric.tendsto_atTop.mp converges) _ pos
  refine ⟨n₀,fun n hn ↦ ?_⟩
  rw [norm_sub_rev]
  simpa only [dist_eq_norm] using (near n hn).le

open CharacterChartAlgebra in
omit [DecidableEq I] in
/-- The coordinates of the completed tame scalar are the coefficientwise limit
of iterates of the global order scalar on the same formal point. -/
theorem supported_scalar_iter_limit
    {A : Over (Spec (of R))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {U : A.left.Opens} {z : I → Γ(A.left,U)} {Y : specOver R (MvPowerSeries I R) ⟶ A}
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    {L : κ₀ →ₙ* (MvPowerSeries I D →ₐ[D] MvPowerSeries I D)}
    (act : IsTameChartAction hY p w₀ L) {g : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    {r : ℕ+} (card : Fintype.card κ₀ = p ^ (r : ℕ)) (a : 𝓞 (P.E s))
    (away : ∀ v : FinPlace (P.E s), v ≠ w₀ → (p : 𝓞 (P.E s)) ∈ v.asIdeal → a ∈ v.asIdeal) :
    ∀ N m : ℕ, ∃ n₀, ∀ n ≥ n₀, ∀ i : I,
      Tate.LimitEndomorphism.CongrBelow (‖(p : ℂ_[p])‖ ^ N) m
        (coordinates (L (Ideal.Quotient.mk (w₀).asIdeal a)) i)
        (Tate.LimitEndomorphism.iter (coordinates (formalOrderPullback hY D a)) ((p ^ (r : ℕ)) ^ n) i) := by
  intro N m
  let S := formalOrderPullback hY D
  obtain ⟨n₀,jet⟩ := act.supported_powers_on_jet hY p w₀ dim r.pos
    (Nat.card_eq_fintype_card.trans card) a away (N+m)
  refine ⟨n₀,fun n hn i e he ↦ ?_⟩
  have subst (G : MvPowerSeries I D) : S a G = G.subst (fun i ↦ S a (MvPowerSeries.X i)) := by
    simp only [S,formalOrderPullback_X]
    exact substAlgHom_apply ((hY.2.2.2 a).choose.map (algebraMap R D)) G
  rw [extended_iter (S a) (formalOrderPullback_center hY D a) subst,← map_pow]
  have coeffs := Ideal.Quotient.eq.mp (jet n hn (MvPowerSeries.X i)) e
  have inc : N ≤ N+m-e.degree := by omega
  have mem := Ideal.pow_le_pow_right (I := Ideal.span {(p : D)}) inc coeffs
  rw [map_sub, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at mem
  obtain ⟨t,ht⟩ := mem
  simp only [coordinates, coeff_map]
  rw [← map_sub,ht,map_mul,map_pow,map_natCast,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) t.property

open CharacterChartAlgebra in
/-- The choice of global uniformizer in the tangent tests simultaneously
supplies the primitive root, the tame iterate fixing the kernel, and both
quotient tests for the original fundamental generators. -/
theorem HasUniformizerTangentTests.exists_firstExitQuotient
    {A : Over (Spec (of R))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {U : A.left.Opens} {z : I → Γ(A.left,U)} {Y : specOver R (MvPowerSeries I R) ⟶ A}
    {m : 𝓞 (P.E s) → Matrix I I R} (chart : IsLieChart A (𝟙 _) U z m)
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    {r : ℕ+} {χ : MulChar κ₀ R} {L : κ₀ →ₙ* (MvPowerSeries I D →ₐ[D] MvPowerSeries I D)}
    {H : Fin r → MvPowerSeries I D}
    (act : IsTameChartAction hY p w₀ L) (card : Fintype.card κ₀ = p ^ (r : ℕ))
    (lift : ∀ u, IsLocalRing.residue R (χ u) = cmPrimeResidue p σ u)
    (tests : HasUniformizerTangentTests σ χ m L H) :
    ∃ a : 𝓞 (P.E s), let b := Ideal.Quotient.mk (w₀).asIdeal a
      let π := a ^ Fintype.card κ₀ˣ - 1
      let Sε := coordinates (L b)
      let Sπ := coordinates (formalOrderPullback hY D π)
      let ζ := ιₚ (χ b : ℂ)
      (∀ v : FinPlace (P.E s), v ≠ w₀ → (p : 𝓞 (P.E s)) ∈ v.asIdeal → a ∈ v.asIdeal) ∧
      π ∈ (w₀).asIdeal ∧ π ∉ (w₀).asIdeal ^ 2 ∧ IsPrimitiveRoot ζ (p ^ (r : ℕ) - 1) ∧
      Tate.LimitEndomorphism.iter Sε (p ^ (r : ℕ)) = Sε ∧
      Tate.LimitEndomorphism.iter Sε (p ^ (r : ℕ) - 1) = coordinates (L 1) ∧
      RaynaudFirstExitQuotient p r (fun j ↦ (H j).map (valRingCp p).subtype) Sε Sπ ζ := by
  let := valuationRingAdicComplete p
  obtain ⟨a,ord,member,first,_,_,inv,away,_⟩ := tests
  let b := Ideal.Quotient.mk (w₀).asIdeal a
  let π := a ^ Fintype.card κ₀ˣ - 1
  have nonzero : b ≠ 0 := by
    intro h
    change orderOf b = Fintype.card κ₀ˣ at ord
    rw [h,orderOf_zero] at ord
    exact Fintype.card_pos.ne' ord.symm
  let u := Units.mk0 b nonzero
  have prim := primitive_lift χ (ιₚ.comp embValRing.subtype) (ιₚ.injective.comp Subtype.val_injective)
    (IsLocalRing.residue R) (cmPrimeResidue p σ) lift u
    (ord.trans ((Fintype.card_units (α := κ₀)).trans (congrArg (· - 1) card)))
  have center := act.center (hY := hY) (p := p) (w := w₀) b
  have subst := act.substitution (hY := hY) (p := p) (w := w₀) b
  have pow := tame_action_powers L u
  have it (n : ℕ) := extended_iter (L b) center subst n
  refine ⟨a,away,member,first,prim,(it _).trans (congrArg coordinates (card ▸ pow.2)),
    (it _).trans (congrArg coordinates (card ▸ pow.1)),?_⟩
  let M := (m π).map (algebraMap R D)
  let Sπ := coordinates (formalOrderPullback hY D π)
  have jm : M.map (valRingCp p).subtype = jac Sπ := (scalar_jac_coordinates chart hY π).symm
  have com := act.commute_global_jacobian (hY := hY) (p := p) (w := w₀) chart π b
  have cm : Commute (jac Sπ) (jac (coordinates (L b))) := by
    rw [← jm,jac_coordinates]
    exact com.map ((valRingCp p).subtype.mapMatrix : Matrix I I D →+* Matrix I I ℂ_[p])
  constructor
  · intro ℓ int
    have row := cp_row_presentation H M inv.choose_spec.2.2 ℓ int
    rwa [jm] at row
  · intro N hN j
    obtain rfl : N = jac Sπ := hN
    refine ⟨1,fun i k ↦ by by_cases e : i = k <;> simp [Matrix.one_apply,e],?_⟩
    rw [one_mul]
    exact (Tate.CyclicBasis.commute_proj _ _ _ _ _ cm).eq

end ERH.VacuumDescent.CubicalFibreModel
