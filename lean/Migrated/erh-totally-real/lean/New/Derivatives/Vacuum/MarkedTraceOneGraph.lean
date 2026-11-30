import New.Derivatives.Vacuum.CubicalFrameRoot
import New.Derivatives.Vacuum.TaylorPoint
import New.Derivatives.Vacuum.MarkedLieCoordinates
import New.Derivatives.Vacuum.MarkedTraceOneSeries

/-! # The trace-one Picard frame on the signed complex chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Space New.Variety NumberField Complex
open Filter Topology

namespace ERH.VacuumDescent.CubicalFibreModel

variable {V : Type} [FinComplexSpace V] {Y : Scheme.{0}} {I : Type}
    {L : LineBundle Y I} {t : V → (Spec (CommRingCat.of ℂ) ⟶ Y)}

/-- On a full period lattice, an algebraic frame paired with an analytic
trivialization of periodic norm has constant evaluation. -/
theorem AnalyticPowerFrame.constant_of_periodic_norm (A : AnalyticPowerFrame L t 1)
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (ht : ∀ z, HolomorphicAt t z)
    (period : ∀ z l, l ∈ Λ → t (z + l) = t z)
    (unit : ∀ z l, l ∈ Λ → ∀ i, LandsIn (t z) (L.opens i) →
      ‖A.value (z + l) i‖ = ‖A.value z i‖)
    {s : I → PointFn Y} (frame : L.IsFrame s) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z i, LandsIn (t z) (L.opens i) → A.value z i * s i _ (t z) = c := by
  classical
  choose J hJ using fun z ↦ L.exists_landsIn (t z)
  let f (z : V) := A.value z (J z) * s (J z) _ (t z)
  have read (z : V) (i : I) (hi : LandsIn (t z) (L.opens i)) :
      f z = A.value z i * s i _ (t z) := by
    have change := A.changeChart z (J z) i (hJ z) hi
    simp only [pow_one] at change
    dsimp only [f]
    rw [frame.1.2 _ _ _ _ (hJ z) hi, ← mul_assoc, change]
  have diff : Differentiable ℂ f := by
    intro z
    obtain ⟨near,reg⟩ := ht z (frame.1.1 (J z)) (hJ z)
    exact ((A.analytic z _ (hJ z)).mul reg).differentiableAt.congr_of_eventuallyEq
      (near.mono fun w hw ↦ read w _ hw)
  have compact : IsCompact (Set.range fun z : V ↦ ‖f z‖) :=
    IsZLattice.isCompact_range_of_periodic Λ _ diff.continuous.norm fun z l hl ↦ by
      have eq := period z l hl
      rw [read (z+l) (J z) (eq ▸ hJ z), read z _ (hJ z), eq, norm_mul, norm_mul, unit z l hl _ (hJ z)]
  obtain ⟨m,hm⟩ := compact.bddAbove
  have bounded := isBounded_iff_forall_norm_le.mpr ⟨m, Set.forall_mem_range.mpr (fun z ↦ hm ⟨z,rfl⟩)⟩
  refine ⟨f 0, mul_ne_zero (A.unit _ _ (hJ 0)) (frame.2 _ _ _ (hJ 0)).ne_zero, fun z i hi ↦ ?_⟩
  exact (read z i hi).symm.trans (diff.apply_eq_apply_of_bounded bounded z 0)

variable {E : Type} [Field E] [CMType E] [WeilData E]

omit [WeilData E] in
private theorem graph_form (a : 𝓞 E) (tr : a + star a = 1)
    (x y : InfinitePlace E × Unit → ℂ) :
    fockForm _ (cmActionFock E Unit (1+a) x) (cmActionFock E Unit (1+a) y) =
      2 * fockForm _ x y + fockForm _ (cmActionFock E Unit a x) (cmActionFock E Unit a y) := by
  simp only [fockForm_apply, dotProduct, Pi.star_apply, cmActionFock_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have sum : Φ j.1 (a : E) + star (Φ j.1 (a : E)) = 1 := by
    have e : (a : E) + star (a : E) = 1 := congrArg (fun r : 𝓞 E ↦ (r : E)) tr
    simpa only [map_add, map_one, map_star_complex] using congrArg (Φ j.1) e
  rw [show ((1+a : 𝓞 E) : E) = 1 + (a : E) from rfl]
  simp only [map_add, map_one, star_mul', star_add, star_one]
  linear_combination star (x j) * y j * sum

/-- The norm of the analytic multiplier of the trace-one Picard identity,
also for a CM integer transported to a new marking. -/
theorem ahMultiplier_traceOne_norm (a : 𝓞 E) (tr : a + star a = 1)
    (γ : Unit → E) (z : InfinitePlace E × Unit → ℂ) :
    ‖ahMultiplier (((1+a : 𝓞 E) : E) • γ) (cmActionFock E Unit (1+a) z)‖ =
      ‖ahMultiplier γ z‖ ^ 2 * ‖ahMultiplier ((a : E) • γ) (cmActionFock E Unit a z)‖ := by
  have norm (δ : Unit → E) (v : InfinitePlace E × Unit → ℂ) : ‖ahMultiplier δ v‖ =
      Real.exp ((fockForm _ (realImage δ) v + fockForm _ (realImage δ) (realImage δ) / 2).re) := by
    simp [ahMultiplier, (stdLattice.isOfFinOrder_semichar _).norm_eq_one, Complex.norm_exp]
  rw [norm, norm, norm, ← cmActionFock_realImage, ← cmActionFock_realImage,
    graph_form a tr, graph_form a tr, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp [Complex.add_re, Complex.div_ofNat_re, Complex.mul_re]
  ring

local notation "W" => InfinitePlace E × Unit → ℂ

/-- The same algebraic isomorphism evaluates, up to one constant, to the
trace-one quotient of the analytic signed basis on every occupied chart. -/
theorem AnalyticPowerFrame.traceOne_evaluation
    {t : W → (Spec (CommRingCat.of ℂ) ⟶ Y)} (A : AnalyticPowerFrame L t 1)
    (ht : ∀ z, HolomorphicAt t z) (period : ∀ l ∈ realLattice E Unit, ∀ z, t (z + l) = t z)
    (signed : ∀ γ ∈ idealLattice E Unit, ∀ z i, LandsIn (t z) (L.opens i) →
      A.value (z + realImage γ) i = ahMultiplier γ z * A.value z i)
    (a : 𝓞 E) (tr : a + star a = 1) (b c : Y ⟶ Y)
    (hb : ∀ z, t (cmActionFock E Unit a z) = t z ≫ b)
    (hc : ∀ z, t (cmActionFock E Unit (1+a) z) = t z ≫ c)
    {s : (((I × I) × I) × I) → PointFn Y}
    (frame : (((L.mul L).mul (L.pull b)).mul (L.pull c).inv).IsFrame s) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ z i,
      LandsIn (t z) (L.opens i) → LandsIn (t (cmActionFock E Unit a z)) (L.opens i) →
      LandsIn (t (cmActionFock E Unit (1+a) z)) (L.opens i) →
      A.value z i ^ 2 * A.value (cmActionFock E Unit a z) i * s (((i,i),i),i) _ (t z) =
        d * A.value (cmActionFock E Unit (1+a) z) i := by
  let G := (((A.tensor A).tensor (A.pullLinear b _ hb)).tensor (A.pullLinear c _ hc).dual)
  have invNorm (z l : W) (hl : l ∈ realLattice E Unit) (p : ((I × I) × I) × I)
      (inside : LandsIn (t z) ((((L.mul L).mul (L.pull b)).mul (L.pull c).inv).opens p)) : ‖G.value (z+l) p‖ = ‖G.value z p‖ := by
    obtain ⟨γ,hγ,rfl⟩ := mem_realLattice.mp hl
    obtain ⟨h123,h4⟩ := landsIn_inf.mp inside
    obtain ⟨h12,h3⟩ := landsIn_inf.mp h123
    obtain ⟨h1,h2⟩ := landsIn_inf.mp h12
    have h3' := (hb z).symm ▸ landsIn_preimage.mp h3
    have h4' := (hc z).symm ▸ landsIn_preimage.mp h4
    change ‖(A.value _ _ * A.value _ _ * A.value (cmActionFock E Unit a _) _ ) *
      (A.value (cmActionFock E Unit (1+a) _) _)⁻¹‖ = _
    simp only [map_add (cmActionFock E Unit a), map_add (cmActionFock E Unit (1+a)), cmActionFock_realImage, signed _ hγ _ _ h1, signed _ hγ _ _ h2,
      signed _ (smul_mem_idealLattice (coe_mem_Ô a) hγ) _ _ h3',
      signed _ (smul_mem_idealLattice (coe_mem_Ô (1+a)) hγ) _ _ h4', norm_mul, norm_inv,
      ahMultiplier_traceOne_norm a tr, G, AnalyticPowerFrame.tensor, AnalyticPowerFrame.dual,
      AnalyticPowerFrame.pullLinear]
    have nz (δ : Unit → E) (y : W) : ‖ahMultiplier δ y‖ ≠ 0 := by
      simp [ahMultiplier, semichar_ne_zero]
    field_simp [nz]
  obtain ⟨d,hd,read⟩ := G.constant_of_periodic_norm (realLattice E Unit) ht
    (fun z l hl ↦ period l hl z) invNorm frame
  refine ⟨d,hd,fun z i hi hj hk ↦ ?_⟩
  have inside : LandsIn (t z) ((((L.mul L).mul (L.pull b)).mul (L.pull c).inv).opens (((i,i),i),i)) :=
    landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hi,hi⟩, landsIn_preimage.mpr (hb z ▸ hj)⟩,
      landsIn_preimage.mpr (hc z ▸ hk)⟩
  have expr := read z _ inside
  change (A.value z i * A.value z i * A.value (cmActionFock E Unit a z) i *
    (A.value (cmActionFock E Unit (1+a) z) i)⁻¹) * _ = d at expr
  field_simp [A.unit _ _ hk] at expr
  exact (div_eq_iff (A.unit _ _ hk)).mp expr

omit [WeilData E] in
/-- The rigidified value of a regular graph frame is its Taylor value divided
by its constant value. This formula is valid on a ray through a zero of the
theta section, since it only uses local bases of the line. -/
theorem AnalyticPowerFrame.traceOne_taylor
    {t : W → (Spec (CommRingCat.of ℂ) ⟶ Y)} (A : AnalyticPowerFrame L t 1)
    (ht : ∀ z, HolomorphicAt t z) (a : 𝓞 E) (b c : Y ⟶ Y)
    (hb : ∀ z, t (cmActionFock E Unit a z) = t z ≫ b)
    (hc : ∀ z, t (cmActionFock E Unit (1+a) z) = t z ≫ c)
    {s : (((I × I) × I) × I) → PointFn Y}
    (frame : (((L.mul L).mul (L.pull b)).mul (L.pull c).inv).IsFrame s)
    {i : I} (hi : LandsIn (t 0) (L.opens i))
    (eval : ∃ d : ℂ, d ≠ 0 ∧ ∀ z, LandsIn (t z) (L.opens i) →
      LandsIn (t (cmActionFock E Unit a z)) (L.opens i) →
      LandsIn (t (cmActionFock E Unit (1+a) z)) (L.opens i) →
      A.value z i ^ 2 * A.value (cmActionFock E Unit a z) i * s (((i,i),i),i) _ (t z) =
        d * A.value (cmActionFock E Unit (1+a) z) i)
    {v : ℂ → W} (hv : AnalyticAt ℂ v 0) (v₀ : v 0 = 0)
    {u} (hu : IsTaylorArc (fun x ↦ t (v x)) u) :
    let B := fun (g : W → W) ↦ taylorAtZero (fun z ↦ A.value (g (v z)) i / A.value 0 i)
    B (cmActionFock E Unit (1+a)) = B id ^ 2 * B (cmActionFock E Unit a) *
      (PowerSeries.C (s (((i,i),i),i) _ (t 0))⁻¹ * s (((i,i),i),i) _ u) := by
  let r := s (((i,i),i),i)
  let β := cmActionFock E Unit a
  let δ := cmActionFock E Unit (1+a)
  have inside : LandsIn (t 0) ((((L.mul L).mul (L.pull b)).mul (L.pull c).inv).opens (((i,i),i),i)) :=
    landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hi,hi⟩,
      landsIn_preimage.mpr ((hb 0) ▸ (by simpa using hi))⟩,
      landsIn_preimage.mpr ((hc 0) ▸ (by simpa using hi))⟩
  have holo := (ht (v 0)).comp hv
  obtain ⟨near,hr⟩ := holo (frame.1.1 (((i,i),i),i)) (show LandsIn (t (v 0)) _ from v₀ ▸ inside)
  have r₀ : r _ (t 0) ≠ 0 := (frame.2 _ _ _ inside).ne_zero
  have A₀ := A.unit 0 i hi
  obtain ⟨d,_,hd⟩ := eval
  have at0 := hd 0 hi (by simpa using hi) (by simpa using hi)
  simp only [map_zero] at at0
  have d₀ : d = A.value 0 i ^ 2 * r _ (t 0) := by
    apply mul_right_cancel₀ A₀
    rw [← at0]
    dsimp only [r]
    ring
  rw [d₀] at hd
  let F (z : W) := A.value z i / A.value 0 i
  have analytic : AnalyticAt ℂ F 0 := (A.analytic 0 i hi).div_const
  have an : AnalyticAt ℂ (fun z ↦ F (v z)) 0 := analytic.comp_of_eq hv v₀
  have anβ : AnalyticAt ℂ (fun z ↦ F (β (v z))) 0 :=
    analytic.comp_of_eq ((β.analyticAt (v 0)).comp hv) (by simp [v₀])
  have germ : (fun z ↦ F (δ (v z))) =ᶠ[𝓝 0]
      fun z ↦ (F (v z) ^ 2 * F (β (v z))) * ((r _ (t 0))⁻¹ * r _ (t (v z))) := by
    filter_upwards [near] with z h
    obtain ⟨h123,h4⟩ := landsIn_inf.mp h
    obtain ⟨h12,h3⟩ := landsIn_inf.mp h123
    have e := hd (v z) (landsIn_inf.mp h12).1 ((hb _).symm ▸ landsIn_preimage.mp h3)
      ((hc _).symm ▸ landsIn_preimage.mp h4)
    dsimp only [F,β,δ]
    field_simp [A₀, r₀]
    linear_combination -e
  have read := (hu _ r (frame.1.1 _) (show LandsIn (t (v 0)) _ from v₀ ▸ inside)).2
  change taylorAtZero (fun z ↦ F (δ (v z))) = _
  rw [New.MarkedFrame.taylorAtZero_eq_of_germ germ, taylorAtZero_mul (f := fun z ↦ F (v z) ^ 2 * F (β (v z)))
    (g := fun z ↦ (r _ (t 0))⁻¹ * r _ (t (v z))) ((an.pow 2).mul anβ) (analyticAt_const.mul hr),
    taylorAtZero_mul (f := fun z ↦ F (v z) ^ 2) (g := fun z ↦ F (β (v z))) (an.pow 2) anβ, taylorAtZero_pow an,
    taylorAtZero_mul (f := fun _ ↦ (r _ (t 0))⁻¹) analyticAt_const hr, taylorAtZero_const, ← read]
  rfl

end ERH.VacuumDescent.CubicalFibreModel
