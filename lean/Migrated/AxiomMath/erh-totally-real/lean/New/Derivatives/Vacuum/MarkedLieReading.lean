import Lib.CM.Colmez.EigenChart
import Lib.Shimura.AbelianScheme.GenericOverlap
import Lib.Shimura.AbelianScheme.LinearModelCoefficients
import New.Derivatives.Field.HalfIdealTransport
import New.Derivatives.Sharpness.TamePrincipalOffLevel
import New.Derivatives.Vacuum.MarkedIntegralTangent
import New.Derivatives.Vacuum.MarkedStageEtalePresentation
import New.Derivatives.Vacuum.MarkedStageRosati
import New.Derivatives.Vacuum.MarkedFibreDimension
import New.Derivatives.Vacuum.MarkedStageConjugation
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.VacuumFromOneStage

/-! # Marked valuation charts from the physical height coordinates -/

noncomputable section

open New New.Space New.Variety New.Arakelov CategoryTheory AlgebraicGeometry NumberField CommRingCat
open scoped MonoidalCategory Classical

namespace ERH.VacuumDescent.PrincipalThetaModel

open CubicalFibreModel

variable {K : IntermediateField ℚ ℂ} [NumberField K] (D : PrincipalThetaModel K)

/-- A tame projective multiplication pullback of the signed line at a finite
reading. It only uses the group and the line of the given principal model. -/
def HasTameProjectiveReading (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  let A := (Over.pullback (integralBase K.val.toRingHom p)).obj D.group
  let π := ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app D.group).left
  ∃ (J : Type) (_ : Finite J) (q : ℕ) (_ : p.Coprime q) (N : LineBundle A.left J),
    N.IsProjEmbedding A.hom ∧ N.picClass = ((D.line.pull π).pull (q • 𝟙 A).left).picClass

private lemma isProjEmbedding_mul_isLinearSystem {X S : Scheme.{0}} {s : X ⟶ S} {ι κ : Type}
    {N : LineBundle X ι} {V : LineBundle X κ}
    (hN : N.IsProjEmbedding s) (hV : V.IsLinearSystem) :
    (N.mul V).IsProjEmbedding s where
  isLinearSystem := hN.isLinearSystem.mul hV
  isProper := hN.isProper
  eq_of_transition_eq {ij A a b} ha hb h_coord h_base := by
    obtain ⟨haN, haV⟩ := landsIn_inf.1 ha
    obtain ⟨hbN, hbV⟩ := landsIn_inf.1 hb
    refine hN.eq_of_transition_eq haN hbN (fun j ↦ ?_) h_base
    have h := h_coord (j, ij.2)
    simpa only [LineBundle.mul_transition, Pi.mul_apply, V.transition_self ij.2 A a haV,
      V.transition_self ij.2 A b hbV, mul_one] using h

/-- A fixed projective power together with finite linear systems for the square and
cube embeds every power at least two above that fixed exponent. -/
theorem exists_projectiveSystem_of_two_three {X S : Scheme.{0}} {f : X ⟶ S}
    {ι J J₂ J₃ : Type} [Finite J] [Finite J₂] [Finite J₃] {L : LineBundle X ι}
    {H : LineBundle X J} {V₂ : LineBundle X J₂} {V₃ : LineBundle X J₃} {d n : ℕ}
    (emb : H.IsProjEmbedding f) (hc : H.picClass = d • L.picClass)
    (two : V₂.IsLinearSystem) (h₂ : V₂.picClass = 2 • L.picClass)
    (three : V₃.IsLinearSystem) (h₃ : V₃.picClass = 3 • L.picClass) (hn : d + 2 ≤ n) :
    ∃ (I : Type) (_ : Finite I) (N : LineBundle X I), N.IsProjEmbedding f ∧
      N.picClass = n • L.picClass := by
  let m := n - d
  let a := if m % 2 = 0 then m / 2 else (m - 3) / 2
  let b := if m % 2 = 0 then 0 else 1
  have eqn : d + (2 * a + 3 * b) = n := by dsimp [a, b, m]; split_ifs <;> omega
  let N := H.mul ((V₂.pow a).mul (V₃.pow b))
  have hpow {κ : Type} {V : LineBundle X κ} (v : V.IsLinearSystem) (r : ℕ) :
      (V.pow r).IsLinearSystem := LineBundle.IsLinearSystem.pi fun _ ↦ v
  refine ⟨_, inferInstance, N, isProjEmbedding_mul_isLinearSystem emb
    ((hpow two a).mul (hpow three b)), ?_⟩
  change (H.mul ((V₂.pow a).mul (V₃.pow b))).picClass = _
  rw [LineBundle.picClass_mul, LineBundle.picClass_mul, LineBundle.picClass_pow,
    LineBundle.picClass_pow, hc, h₂, h₃, smul_smul, smul_smul, ← add_smul, ← add_smul,
    Nat.mul_comm a 2, Nat.mul_comm b 3, eqn]

private lemma picClass_atPoint_nsmul_eq_sq {S : Scheme.{0}} {A : Over S} [AddObj A]
    {c : Pic A.left} (hpar : c.ParallelogramLaw) (h0 : c.atPoint (0 : A ⟶ A) = 0)
    (q : ℕ) : c.atPoint (q • 𝟙 A) = (q * q) • c := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    match q with
    | 0 => simpa only [zero_smul, zero_mul] using h0
    | 1 => rw [one_smul, mul_one, one_smul]; exact Pic.pull_id c
    | n + 2 =>
      have h1 := ih (n + 1) (by omega)
      have h0' := ih n (by omega)
      have hp := hpar ((n + 1) • 𝟙 A) (𝟙 A)
      have hadd : (n + 1) • (𝟙 A : A ⟶ A) + 𝟙 A = (n + 2) • 𝟙 A := by
        simpa only [one_smul] using (add_smul (n + 1) 1 (𝟙 A)).symm
      have hsub : (n + 1) • (𝟙 A : A ⟶ A) - 𝟙 A = n • 𝟙 A := by
        rw [add_smul, one_smul, add_sub_cancel_right]
      have hid : c.atPoint (𝟙 A) = c := Pic.pull_id c
      rw [hadd, hsub, h1, h0', hid, h0, smul_zero, add_zero] at hp
      have hsq : (n + 2) * (n + 2) + n * n = 2 * ((n + 1) * (n + 1)) + 2 := by ring
      have hgoal : c.atPoint ((n + 2) • 𝟙 A) + (n * n) • c =
          ((n + 2) * (n + 2) + n * n) • c := by
        rw [hp, hsq, add_smul, smul_add, ← mul_smul]
      exact add_right_cancel (hgoal.trans (add_smul _ _ _))

/-- **Unconditional Lefschetz discharge of `HasTameProjectiveReading p` from ANY ONE projective
embedding of ANY multiple `d₀ • (D.line.pull π)` (NO `p.Coprime d₀`, NO two coprime embeddings,
NO `pull (q • 𝟙 A)` matching):** combines `TamePrincipalOffLevel.exists_linearSystem_two_and_three_of_principal`
with `isProjEmbedding_mul_isLinearSystem` and the Frobenius coin decomposition `q^2 - d₀ = 2a + 3b`. -/
theorem hasTameProjectiveReading_of_projectivePower
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)
    (u : Uniformisation ((Over.pullback (CubicalFibreModel.complexBase K.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ)) (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    {J₀ : Type} [Finite J₀] {d₀ : ℕ}
    {N₀ : LineBundle ((Over.pullback (integralBase K.val.toRingHom p)).obj D.group).left J₀}
    (hN₀_emb : N₀.IsProjEmbedding ((Over.pullback (integralBase K.val.toRingHom p)).obj D.group).hom)
    (hN₀_cls : N₀.picClass =
      d₀ • (D.line.pull ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app D.group).left).picClass) :
    D.HasTameProjectiveReading p := by
  let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
  let cube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
  let A := (Over.pullback (integralBase K.val.toRingHom p)).obj D.group
  let π := ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app D.group).left
  let L₁ : LineBundle A.left D.chart := D.line.pull π
  obtain ⟨⟨r₂, V₂_raw, hV₂, linV₂⟩, ⟨r₃, V₃_raw, hV₃, linV₃⟩⟩ :=
    ERH.GeometricSuppliers.exists_linearSystem_two_and_three_of_principal D cube_fib par p
  let V₂ : LineBundle A.left (Fin r₂) := V₂_raw
  let V₃ : LineBundle A.left (Fin r₃) := V₃_raw
  have hL₁_eq : (placeLine K.val.toRingHom (D.model par) p 1).picClass =
      L₁.picClass := by
    change ((D.line.pow 1).pull π).picClass = (D.line.pull π).picClass
    rw [← Pic.pull_picClass, LineBundle.picClass_pow, one_smul, Pic.pull_picClass]
  have hV₂' : V₂.picClass = 2 • L₁.picClass := hV₂.trans (congrArg (2 • ·) hL₁_eq)
  have hV₃' : V₃.picClass = 3 • L₁.picClass := hV₃.trans (congrArg (3 • ·) hL₁_eq)
  have linV₂' : V₂.IsLinearSystem := linV₂
  have linV₃' : V₃.IsLinearSystem := linV₃
  let q : ℕ := if p ∣ (d₀ + 2) then d₀ + 3 else d₀ + 2
  have hq_cop : p.Coprime q := by
    dsimp only [q]
    split_ifs with h
    · refine hp.out.coprime_iff_not_dvd.2 fun h3 ↦ ?_
      have h1 : p ∣ 1 := by
        have := Nat.dvd_sub h3 h
        rwa [show d₀ + 3 - (d₀ + 2) = 1 by omega] at this
      exact hp.out.not_dvd_one h1
    · exact hp.out.coprime_iff_not_dvd.2 h
  have hq_ge : d₀ + 2 ≤ q * q := by
    have hq2 : d₀ + 2 ≤ q := by dsimp only [q]; split_ifs <;> omega
    have hq_pos : 1 ≤ q := by omega
    calc d₀ + 2 ≤ q := hq2
      _ = q * 1 := (mul_one q).symm
      _ ≤ q * q := Nat.mul_le_mul_left q hq_pos
  obtain ⟨J, fin, N, hN_emb, cls⟩ := exists_projectiveSystem_of_two_three
    hN₀_emb hN₀_cls linV₂' hV₂' linV₃' hV₃' hq_ge
  have hbc := isGroupBaseChange_counit (O := ℤ) (integralBase K.val.toRingHom p) (A := D.group)
  have hpar_A : L₁.picClass.ParallelogramLaw := by
    rw [← Pic.pull_picClass]
    exact hbc.parallelogram_pull _ par
  have hzero_A : L₁.picClass.atPoint (0 : A ⟶ A) = 0 := by
    have hcomp : (0 : A ⟶ A).left =
        A.hom ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left := by
      change (0 : A ⟶ A).left =
        (CartesianMonoidalCategory.toUnit A ≫
          (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A)).left
      rw [AddMonObj.comp_zero]
    rw [Pic.atPoint, hcomp, Pic.pull_comp, Pic.pull_picClass,
      ERH.GeometricSuppliers.picClass_spec_localRing_eq_zero, map_zero]
  have hpull_q : (L₁.pull (q • 𝟙 A).left).picClass = (q * q) • L₁.picClass := by
    rw [← Pic.pull_picClass]
    exact picClass_atPoint_nsmul_eq_sq hpar_A hzero_A q
  exact ⟨J, fin, q, hq_cop, N, hN_emb, cls.trans hpull_q.symm⟩

/-- **Global single-embedding discharge of `∀ p, D.HasTameProjectiveReading p`:**
pulling back ANY ONE global projective embedding `N₀` of ANY multiple `d₀ • D.line` over
`Spec (𝓞 K)` supplies `D.HasTameProjectiveReading p` at EVERY prime `p` and every `[PadicPlace p]`
(including primes `p ∣ d₀`!). -/
theorem hasTameProjectiveReading_of_globalProjectivePower
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)
    (u : Uniformisation ((Over.pullback (CubicalFibreModel.complexBase K.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ)) (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    {J₀ : Type} [Finite J₀] {d₀ : ℕ} {N₀ : LineBundle D.group.left J₀}
    (hN₀_emb : N₀.IsProjEmbedding D.group.hom)
    (hN₀_cls : N₀.picClass = d₀ • D.line.picClass)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    D.HasTameProjectiveReading p := by
  let f := integralBase K.val.toRingHom p
  let A := (Over.pullback f).obj D.group
  let π := ((Over.mapPullbackAdj f).counit.app D.group).left
  have hsq : IsPullback π A.hom D.group.hom f :=
    (isGroupBaseChange_counit (O := ℤ) (A := D.group) f).isPullback
  refine D.hasTameProjectiveReading_of_projectivePower P s u lat powers p (d₀ := d₀)
    (N₀ := N₀.pull π) (hN₀_emb.of_isPullback hsq) ?_
  rw [← Pic.pull_picClass, hN₀_cls, map_nsmul, Pic.pull_picClass]

end ERH.VacuumDescent.PrincipalThetaModel

namespace ERH.VacuumDescent.CubicalFibreModel

private theorem chosenReading_exp_projection {K R : Type} [Field K] [Ring R]
    (σ : K →+* ℂ) (B : CubicalFibreModel (Spec (of (𝓞 K)))) [ModuleObj R B.group]
    (p : ℕ) [Fact p.Prime] [PadicPlace p] {V : Type} [FinComplexSpace V]
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj B.group) V) (z : V) :
    let h := (exists_integralReadingProjection (R := R) σ B p).choose_spec
    atGeneric (uniformisationOfComplexFibre h.1 u).expMap z ≫
      ((Over.mapPullbackAdj (integralBase σ p)).counit B.group).left = (markedExpMap (M := B) u z).left := by
  intro h
  rw [uniformisationOfComplexFibre_generic h.1 u z, Category.assoc, h.2]
  simp [markedExpMapOfBaseChange, complexPointEquiv, complexBaseIso, IsGroupBaseChange.pointEquiv_apply]

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    {s : ℕ} {T : ERH.ThetaModel P s} (G : MarkedPrincipalCMStage P s T.K)
local instance : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action

/-- Equip the principal model used for the vacuum with its given integral
CM action and the signed divisor furnished by its marked theta powers. -/
def ofMarkedPowers (T : ERH.ThetaModel P s) (D : ERH.VacuumDescent.PrincipalThetaModel T.K)
    (act : ModuleObj (𝓞 (P.E s)) D.group) (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation ((Over.pullback (complexBase T.K.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ)) (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (cm : letI := act; ∀ (a : 𝓞 (P.E s)) z, u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z) :
    MarkedPrincipalCMStage P s T.K :=
  letI : ModuleObj (𝓞 (P.E s)) (D.model par).group := act
  ⟨D, act, par, u, lat, markedExpMap_cm (M := D.model par) u cm, powers.signedDivisor lat par⟩

/-- Each upper marking is a tangent of the specified integral principal stage. -/
def HasIntegralMarkedTangents : Prop :=
  ∀ j : P.Φ s × Unit,
  let C := (G.geometricChart (TM := T)).chart
  let v := (Pi.single j (T.s_upper j.1) : P.Φ s × Unit → ℂ)
  ∃ x : Over.mk (intDualBase T.K) ⟶ G.principal.group,
      IsIntegralTangent G.principal.group x ∧
      IsJet (fun a ↦ (C.expMap a).left) 0 (LinearMap.applyₗ v)
        (specMap (dualMap (T.K.val.toRingHom.comp (algebraMap (𝓞 T.K) T.K))) ≫ x.left)

/-- The vector in one marked direction at its actual upper scale is the
complex jet of a tangent over the integers of the coefficient field. -/
theorem integralMarkedTangents_of_lieLattice
    {U : G.principal.group.left.Opens} {w : P.Φ s → Γ(G.principal.group.left,U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K)}
    (hw : IsLieChart G.principal.group (genericBase T.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ,
      (G.geometricChart (TM := T)).chart.coordinateDeriv w (fun j ↦ T.s_upper j.1 * x j.1) = x)
    (integ : ∀ i, (Pi.single i 1 : P.Φ s → T.K) ∈ lieLattice G.principal.group w) :
    G.HasIntegralMarkedTangents (T := T) := by
  classical
  intro j C v
  let η := T.K.val.toRingHom
  let c := (Pi.single j.1 1 : P.Φ s → T.K)
  have vec : (fun a : P.Φ s × Unit ↦ T.s_upper a.1 * ((Pi.single j.1 1 : P.Φ s → ℂ) a.1)) = v := by
    funext a
    rcases j with ⟨i,⟨⟩⟩
    rcases a with ⟨i',⟨⟩⟩
    by_cases h : i' = i <;> simp [v, h]
  have hcoords (i : P.Φ s) :
      fderiv ℂ (fun v ↦ PointFn.ofSection (w i) (of ℂ) (C.expMap v).left) 0 v = η (c i) := by
    have eq := congrFun (dual (Pi.single j.1 1)) i
    rw [vec] at eq
    change C.coordinateDeriv w v i = η (c i)
    simpa [C,c,η,Pi.single_apply,apply_ite] using eq
  exact exists_integral_tangent_of_jet_coords hw η C.expMap (C.holomorphic 0) v c (integ _) hcoords

/-- The global height tangents, relative dimension and Rosati adjunction give the
integral Lie readings on the same principal model at every finite place. -/
theorem integralLieReadings_of_integralTangents
    (proj : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], G.principal.HasTameProjectiveReading p)
    (integ : G.HasIntegralMarkedTangents (T := T)) :
    G.principal.HasIntegralLieReadings (P := P) G.uniformisation G.parallelogram T.s_upper := by
  classical
  refine ⟨G.action, G.uniformisation_cm, ?_⟩
  intro p _ _
  obtain ⟨J, _, q, hq, N, emb, hclass⟩ := proj p
  refine ⟨J, inferInstance, q, hq, N, emb, hclass, ?_⟩
  let M := G.principal.model G.parallelogram
  let : ModuleObj (𝓞 (P.E s)) M.group := G.action
  let η := T.K.val.toRingHom
  let f := (exists_integralReadingProjection (R := 𝓞 (P.E s)) η M p).choose_spec
  let L := uniformisationOfComplexFibre f.1 G.uniformisation
  let π := ((Over.mapPullbackAdj (integralBase η p)).counit.app G.principal.group).left
  change ∀ j : P.Φ s × Unit, New.MarkedFrame.IsIntegralLieVector L (Pi.single j (T.s_upper j.1))
  intro j
  obtain ⟨x,hx,jet⟩ := integ j
  apply integralLieVector_of_integral_tangent η L _ x hx
  have project (a : P.Φ s × Unit → ℂ) :
      atGeneric L.expMap a ≫ π = ((G.geometricChart (TM := T)).chart.expMap a).left :=
    chosenReading_exp_projection (R := 𝓞 (P.E s)) η M p G.uniformisation a
  change IsJet (fun a ↦ atGeneric L.expMap a ≫ π) 0 _ _
  simp_rw [project]
  exact jet

/-- Single global projective embedding + global integral marked tangents discharge
`HasIntegralLieReadings` at every prime `p` (ZERO coprimality condition on `d₀`, ZERO
`SmoothOfRelativeDimension`, ZERO `HasComplexRosati`). -/
theorem integralLieReadings_of_globalProjectivePower_and_integralTangents
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    {J₀ : Type} [Finite J₀] {d₀ : ℕ} {N₀ : LineBundle G.principal.group.left J₀}
    (hN₀_emb : N₀.IsProjEmbedding G.principal.group.hom)
    (hN₀_cls : N₀.picClass = d₀ • G.principal.line.picClass)
    (integ : G.HasIntegralMarkedTangents (T := T)) :
    G.principal.HasIntegralLieReadings (P := P) G.uniformisation G.parallelogram T.s_upper :=
  G.integralLieReadings_of_integralTangents
    (fun p _ _ ↦ G.principal.hasTameProjectiveReading_of_globalProjectivePower P s
      G.uniformisation G.lattice powers hN₀_emb hN₀_cls p)
    integ

/-- **Non-principal eigenline discharge of `HasIntegralLieReadings`:**
even when the eigenline ideal in `lieLattice G.principal.group w` is non-principal over `𝓞 T.K`,
if at every `(p, ιₚ)` and every mark `j : P.Φ s × Unit` the upper-scale derivative in a Lie chart
`(U, w, m)` is an `embValRing p`-multiple (`‖ιₚ λ‖ ≤ 1`) of a vector `c ∈ lieLattice G.principal.group w`
(where `c` may vary with `(p, ιₚ)`!), then `HasIntegralLieReadings` holds at every prime `p`
(discharging BOTH `markedSections` `C/END-11` AND `C/END-16` on the same marked stage). -/
theorem integralLieReadings_of_localLieLattice
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    {J₀ : Type} [Finite J₀] {d₀ : ℕ} {N₀ : LineBundle G.principal.group.left J₀}
    (hN₀_emb : N₀.IsProjEmbedding G.principal.group.hom)
    (hN₀_cls : N₀.picClass = d₀ • G.principal.line.picClass)
    {U : G.principal.group.left.Opens} {w : P.Φ s → Γ(G.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K)}
    (hw : IsLieChart G.principal.group (genericBase T.K) U w m)
    (hloc : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (j : P.Φ s × Unit),
      ∃ (c : P.Φ s → T.K) (a : ℂ),
        c ∈ lieLattice G.principal.group w ∧ ‖ιₚ a‖ ≤ 1 ∧
        ∀ i, fderiv ℂ (fun v ↦ PointFn.ofSection (w i) (of ℂ)
            ((G.geometricChart (TM := T)).chart.expMap v).left) 0
          (Pi.single j (T.s_upper j.1)) = a * T.K.val (c i)) :
    G.principal.HasIntegralLieReadings (P := P) G.uniformisation G.parallelogram T.s_upper := by
  classical
  refine ⟨G.action, G.uniformisation_cm, ?_⟩
  intro p _ _
  obtain ⟨J, _, q, hq, N, emb, hclass⟩ :=
    G.principal.hasTameProjectiveReading_of_globalProjectivePower P s
      G.uniformisation G.lattice powers hN₀_emb hN₀_cls p
  refine ⟨J, inferInstance, q, hq, N, emb, hclass, ?_⟩
  let M := G.principal.model G.parallelogram
  let : ModuleObj (𝓞 (P.E s)) M.group := G.action
  let η := T.K.val.toRingHom
  let f := (exists_integralReadingProjection (R := 𝓞 (P.E s)) η M p).choose_spec
  let L := uniformisationOfComplexFibre f.1 G.uniformisation
  let π := ((Over.mapPullbackAdj (integralBase η p)).counit.app G.principal.group).left
  have project (a : P.Φ s × Unit → ℂ) :
      atGeneric L.expMap a ≫ π = ((G.geometricChart (TM := T)).chart.expMap a).left :=
    chosenReading_exp_projection (R := 𝓞 (P.E s)) η M p G.uniformisation a
  change ∀ j : P.Φ s × Unit, New.MarkedFrame.IsIntegralLieVector L (Pi.single j (T.s_upper j.1))
  intro j
  obtain ⟨c, a, hc_lat, ha_le, hder⟩ := hloc p j
  let C := (G.geometricChart (TM := T)).chart
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : ∀ i, fderiv ℂ (fun v ↦ PointFn.ofSection (w i) (of ℂ) (C.expMap v).left) 0
        (Pi.single j (T.s_upper j.1)) = η ((0 : P.Φ s → T.K) i) := by
      intro i
      simpa only [zero_mul, Pi.zero_apply, map_zero] using hder i
    obtain ⟨x, hx, hjet⟩ := exists_integral_tangent_of_jet_coords hw η C.expMap (C.holomorphic 0)
      (Pi.single j (T.s_upper j.1)) 0 (lieLattice G.principal.group w).zero_mem h0
    apply integralLieVector_of_integral_tangent η L _ x hx
    change IsJet (fun v ↦ atGeneric L.expMap v ≫ π) 0 _ _
    simp_rw [project]
    exact hjet
  · let v₀ : P.Φ s × Unit → ℂ := a⁻¹ • (Pi.single j (T.s_upper j.1) : P.Φ s × Unit → ℂ)
    have hv₀_eq : a • v₀ = Pi.single j (T.s_upper j.1) := by
      simp only [v₀, smul_smul, mul_inv_cancel₀ ha0, one_smul]
    have hv₀_der : ∀ i, fderiv ℂ (fun v ↦ PointFn.ofSection (w i) (of ℂ) (C.expMap v).left) 0 v₀ =
        η (c i) := by
      intro i
      change fderiv ℂ _ 0 (a⁻¹ • _) = _
      rw [map_smul, hder i, smul_eq_mul, inv_mul_cancel_left₀ ha0]
      rfl
    obtain ⟨x, hx, hjet⟩ := exists_integral_tangent_of_jet_coords hw η C.expMap (C.holomorphic 0)
      v₀ c hc_lat hv₀_der
    have hlie₀ : New.MarkedFrame.IsIntegralLieVector L v₀ := by
      apply integralLieVector_of_integral_tangent η L _ x hx
      change IsJet (fun v ↦ atGeneric L.expMap v ≫ π) 0 _ _
      simp_rw [project]
      exact hjet
    rw [← hv₀_eq]
    exact hlie₀.smul_of_norm_le_one ha_le

/-- **Automatic global CM eigenchart on any `MarkedPrincipalCMStage`** whose base field `K`
contains the image of `𝓞 (P.E s)` under every marked place `τ : P.Φ s`:
combines `powers.relativeDimension` + `TangentCoordinates.exists_isLieChart` +
`New.Arakelov.exists_eigenChart` with **ZERO** chart input! -/
theorem exists_eigenChart_marked
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (hK_split : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), Φ τ (a : P.E s) ∈ K) :
    let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
    let : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
    let χ : 𝓞 (P.E s) → P.Φ s → K := fun a τ ↦ ⟨Φ τ (a : P.E s), hK_split a τ⟩
    ∃ (V : G.principal.group.left.Opens) (z : P.Φ s → Γ(G.principal.group.left, V)) (t : P.Φ s → ℂ),
      (∀ τ, t τ ≠ 0) ∧
      IsLieChart G.principal.group (genericBase K) V z (fun a ↦ Matrix.diagonal (χ a)) ∧
      ∀ (i j : P.Φ s),
        fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
            PointFn.ofSection (z i) (of ℂ)
              (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation v).left) 0
          (Pi.single (j, ()) 1) = if i = j then (t j)⁻¹ else 0 := by
  classical
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
  let χ : 𝓞 (P.E s) → P.Φ s → K := fun a τ ↦ ⟨Φ τ (a : P.E s), hK_split a τ⟩
  have hd : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G.principal.group.hom :=
    powers.relativeDimension
  obtain ⟨V₀, z₀_fin, m₀_fin, hz₀_fin⟩ :=
    New.exists_isLieChart (O := 𝓞 (P.E s)) hd (genericBase K)
  have hlie_fin : IsLieChart G.principal.group (genericBase K) V₀ z₀_fin m₀_fin := by
    have h := hz₀_fin (φ := 𝟙 (of K)) (by rw [Spec.map_id, Category.id_comp])
    simpa using h
  -- Reindex the `Fin (card (P.Φ s))` Lie chart to `P.Φ s`.
  let eqv : P.Φ s ≃ Fin (Fintype.card (P.Φ s)) := Fintype.equivFin (P.Φ s)
  let z₀ : P.Φ s → Γ(G.principal.group.left, V₀) := fun τ ↦ z₀_fin (eqv τ)
  let m₀ : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K) :=
    fun a i j ↦ m₀_fin a (eqv i) (eqv j)
  have hlie₀ : IsLieChart G.principal.group (genericBase K) V₀ z₀ m₀ := by
    refine ⟨?_, fun C φ t' ht' ↦ ?_⟩
    · intro C D ψ hψ t' y l hy hyt hl
      have hl' : ψ ∘ (l ∘ eqv.symm) = (fun s ↦ PointFn.ofSection s D y) ∘ z₀_fin := by
        funext k
        simpa [z₀, Function.comp_def] using congrFun hl (eqv.symm k)
      obtain ⟨v, ⟨hv1, hv2⟩, hvu⟩ := hlie_fin.isEtaleChart y (l ∘ eqv.symm) hy hyt hl'
      refine ⟨v, ⟨hv1, funext fun τ ↦ ?_⟩, fun w ⟨hw1, hw2⟩ ↦ hvu w ⟨hw1, funext fun k ↦ ?_⟩⟩
      · simpa [z₀, Function.comp_def] using congrFun hv2 (eqv τ)
      · simpa [z₀, Function.comp_def] using congrFun hw2 (eqv.symm k)
    · refine ⟨hlie_fin.zero_landsIn ht', fun D ψ _ y hy ↦ ⟨fun a ↦ ?_, fun x hx ↦ ?_⟩⟩
      · funext τ
        have h1 := congrFun (hlie_fin.tangentCoords_smul ht' hy a) (eqv τ)
        change tangentCoords z₀_fin (a • y) (eqv τ) =
          ((m₀ a).map φ.hom).mulVec (tangentCoords z₀ y) τ
        rw [h1]
        change ∑ k : Fin (Fintype.card (P.Φ s)),
            φ.hom (m₀_fin a (eqv τ) k) * tangentCoords z₀_fin y k =
          ∑ j : P.Φ s, φ.hom (m₀_fin a (eqv τ) (eqv j)) * tangentCoords z₀_fin y (eqv j)
        exact (Equiv.sum_comp eqv (fun k ↦ φ.hom (m₀_fin a (eqv τ) k) * tangentCoords z₀_fin y k)).symm
      · funext τ
        exact congrFun (hlie_fin.tangentCoords_add ht' hy hx) (eqv τ)
  -- Define the `P.Φ s → ℂ` exponential `e_Φ` and show it is a holomorphic immersion at `0`.
  let emb_Φ : (P.Φ s → ℂ) →ₗ[ℂ] (P.Φ s × Unit → ℂ) :=
    { toFun := fun v q ↦ v q.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e_Φ : (P.Φ s → ℂ) →+ (Over.mk (Arakelov.complexBase K.val.toRingHom) ⟶ G.principal.group) :=
    (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation).comp
      emb_Φ.toAddMonoidHom
  let hbc := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase K.val.toRingHom)
    (A := G.principal.group)
  let : ModuleObj ℤ (G.principal.model G.parallelogram).group := New.instModuleObjInt
  have h_imm_prod : IsHolomorphicImmersionAt
      (fun v : P.Φ s × Unit → ℂ ↦
        (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation v).left) 0 := by
    have hfun : (fun v : P.Φ s × Unit → ℂ ↦
        (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation v).left) =
        fun v ↦ atGeneric (O := ℂ) G.uniformisation.expMap v ≫
          ((Over.mapPullbackAdj (CubicalFibreModel.complexBase K.val.toRingHom)).counit.app
            G.principal.group).left := by
      funext v
      exact (complexPointEquiv_left (M := G.principal.model G.parallelogram)
        (isGroupBaseChange_counit (O := ℤ) (CubicalFibreModel.complexBase K.val.toRingHom))
        (G.uniformisation.expMap v)).symm
    rw [hfun]
    exact G.uniformisation.isHolomorphicImmersionAt_of_isPullback hbc.isPullback 0
  let cle : (P.Φ s → ℂ) ≃L[ℂ] (P.Φ s × Unit → ℂ) :=
    (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.prodPUnit (P.Φ s))).toContinuousLinearEquiv
  have hcle (v : P.Φ s → ℂ) : cle v = emb_Φ v := rfl
  have h_imm : IsHolomorphicImmersionAt (fun v : P.Φ s → ℂ ↦ (e_Φ v).left) 0 := by
    have hcomp : (fun v : P.Φ s → ℂ ↦ (e_Φ v).left) =
        (fun w : P.Φ s × Unit → ℂ ↦
          (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation w).left) ∘ cle :=
      rfl
    rw [hcomp]
    have hhol : HolomorphicAt ((fun w : P.Φ s × Unit → ℂ ↦
        (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation w).left) ∘ cle) 0 := by
      have h0 : cle 0 = 0 := map_zero cle
      exact (h0 ▸ h_imm_prod.1).comp (cle.toContinuousLinearMap.analyticAt 0)
    refine ⟨hhol, fun v hv ↦ ?_⟩
    have hcle_v : cle v = 0 := by
      apply h_imm_prod.2 (cle v)
      rw [New.isFirstOrderConst_iff]
      intro U' g hU'_mem
      have hv_eq := (New.isFirstOrderConst_iff.1 hv) U' g
        (by rw [Function.comp_apply, map_zero]; exact hU'_mem)
      have hdiff : DifferentiableAt ℂ
          (fun w : P.Φ s × Unit → ℂ ↦ PointFn.ofSection g (of ℂ)
            (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation w).left) 0 :=
        (h_imm_prod.1 (PointFn.isRegularOn_ofSection g) hU'_mem).2.differentiableAt
      have h1 := ((map_zero cle ▸ hdiff.hasFDerivAt).comp (0 : P.Φ s → ℂ) (cle.hasFDerivAt (x := 0))).fderiv
      have hchain : fderiv ℂ (fun x : P.Φ s → ℂ ↦ PointFn.ofSection g (of ℂ)
          (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation (cle x)).left) 0 v =
          fderiv ℂ (fun w : P.Φ s × Unit → ℂ ↦ PointFn.ofSection g (of ℂ)
            (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation w).left) 0 (cle v) := by
        change (fderiv ℂ ((fun w ↦ PointFn.ofSection g (of ℂ)
          (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation w).left) ∘ cle) 0) v = _
        rw [h1, ContinuousLinearMap.comp_apply, map_zero cle]
        rfl
      exact hchain.symm.trans hv_eq
    exact cle.injective (hcle_v.trans (map_zero cle).symm)
  have hR (a : 𝓞 (P.E s)) (v : P.Φ s → ℂ) :
      e_Φ ((Matrix.diagonal fun τ ↦ K.val (χ a τ)).mulVec v) = a • e_Φ v := by
    have hvec : emb_Φ ((Matrix.diagonal fun τ ↦ K.val (χ a τ)).mulVec v) =
        cmActionFock (P.E s) Unit a (emb_Φ v) := by
      funext ⟨τ, ⟨⟩⟩
      simp [emb_Φ, cmActionFock, Matrix.mulVec_diagonal, χ]
    change markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation
        (emb_Φ ((Matrix.diagonal fun τ ↦ K.val (χ a τ)).mulVec v)) = _
    rw [hvec]
    exact G.cm_marked a (emb_Φ v)
  have hχ : ∀ τ₁ τ₂ : P.Φ s, τ₁ ≠ τ₂ → ∃ a : 𝓞 (P.E s), χ a τ₁ ≠ χ a τ₂ := by
    intro τ₁ τ₂ hne
    by_contra hall
    push Not at hall
    apply hne
    rw [← PlaceEmbedding.mk_Φ τ₁, ← PlaceEmbedding.mk_Φ τ₂]
    congr 1
    apply RingHom.ext
    intro x
    obtain ⟨b, d, _, hbd⟩ := IsFractionRing.div_surjective (A := 𝓞 (P.E s)) x
    have h1 : Φ τ₁ (b : P.E s) = Φ τ₂ (b : P.E s) := congrArg K.val (hall b)
    have h2 : Φ τ₁ (d : P.E s) = Φ τ₂ (d : P.E s) := congrArg K.val (hall d)
    have hx : x = (b : P.E s) / (d : P.E s) := hbd.symm
    rw [hx, map_div₀, map_div₀, h1, h2]
  obtain ⟨V', hV', w_mat, t, ht, hz', hder⟩ :=
    New.Arakelov.exists_eigenChart hlie₀ K.val.toRingHom e_Φ h_imm χ hR hχ
  refine ⟨V', linearChart hV' w_mat z₀, t, ht, hz', fun i j ↦ ?_⟩
  have h0_lands : LandsIn (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation 0).left V' := by
    have h0 := hz'.zero_landsIn (φ := CommRingCat.ofHom K.val.toRingHom)
      (t := CubicalFibreModel.complexBase K.val.toRingHom)
      (by rw [genericBase, CubicalFibreModel.complexBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp])
    rw [map_zero (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation)]
    exact h0
  have hdiff : DifferentiableAt ℂ
      (fun w : P.Φ s × Unit → ℂ ↦ PointFn.ofSection (linearChart hV' w_mat z₀ i) (of ℂ)
        (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation w).left) 0 :=
    (h_imm_prod.1 (PointFn.isRegularOn_ofSection _) h0_lands).2.differentiableAt
  have hcle_single : cle (Pi.single j 1) = Pi.single (j, ()) 1 := by
    funext ⟨τ, ⟨⟩⟩
    by_cases h : τ = j
    · subst h; simp [cle]
    · simp [cle, h]
  have hchain : fderiv ℂ (fun x : P.Φ s → ℂ ↦
      PointFn.ofSection (linearChart hV' w_mat z₀ i) (of ℂ) (e_Φ x).left) 0 (Pi.single j 1) =
      fderiv ℂ (fun w : P.Φ s × Unit → ℂ ↦
        PointFn.ofSection (linearChart hV' w_mat z₀ i) (of ℂ)
          (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation w).left) 0
        (Pi.single (j, ()) 1) := by
    have h1 := ((map_zero cle ▸ hdiff.hasFDerivAt).comp (0 : P.Φ s → ℂ) (cle.hasFDerivAt (x := 0))).fderiv
    change (fderiv ℂ ((fun w ↦ PointFn.ofSection (linearChart hV' w_mat z₀ i) (of ℂ)
      (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation w).left) ∘ cle) 0)
        (Pi.single j 1) = _
    rw [h1, ContinuousLinearMap.comp_apply, map_zero cle]
    exact congrArg _ hcle_single
  exact hchain.symm.trans (hder i j)

/-- **Chart-free, non-principal eigenline discharge of `HasIntegralLieReadings`:**
given ONLY ONE global projective embedding `N₀` of ANY `d₀ • G.principal.line` and splitting
`hK_split` (`Φ τ (a : P.E s) ∈ T.K`), if on the canonical eigenchart `(V, z, t)` constructed by
`exists_eigenChart_marked`, the upper scales `T.s_upper` are `p`-integrally bounded by the
eigenline lattice at every prime `(p, ιₚ)`, then `G.principal.HasIntegralLieReadings` holds at
every prime `p` (ZERO chart input, ZERO principalization, ZERO coprime-embedding pair!). -/
theorem integralLieReadings_of_eigenChart_scaleBound
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    {J₀ : Type} [Finite J₀] {d₀ : ℕ} {N₀ : LineBundle G.principal.group.left J₀}
    (hN₀_emb : N₀.IsProjEmbedding G.principal.group.hom)
    (hN₀_cls : N₀.picClass = d₀ • G.principal.line.picClass)
    (hK_split : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), Φ τ (a : P.E s) ∈ T.K)
    (hbound :
      ∀ (V : G.principal.group.left.Opens) (z : P.Φ s → Γ(G.principal.group.left, V))
        (t : P.Φ s → ℂ),
        (∀ τ, t τ ≠ 0) →
        IsLieChart G.principal.group (genericBase T.K) V z
          (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ ⟨Φ τ (a : P.E s), hK_split a τ⟩) →
        (∀ i j : P.Φ s,
          fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
              PointFn.ofSection (z i) (of ℂ)
                (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation v).left) 0
            (Pi.single (j, ()) 1) = if i = j then (t j)⁻¹ else 0) →
        ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
          ∃ c : T.K, c ≠ 0 ∧ Pi.single τ c ∈ lieLattice G.principal.group z ∧
            ‖ιₚ (T.s_upper τ / (T.K.val c * t τ))‖ ≤ 1) :
    G.principal.HasIntegralLieReadings (P := P) G.uniformisation G.parallelogram T.s_upper := by
  obtain ⟨V, z, t, ht, hz, hder⟩ := G.exists_eigenChart_marked powers hK_split
  refine G.integralLieReadings_of_localLieLattice powers hN₀_emb hN₀_cls hz fun p _ _ j ↦ ?_
  rcases j with ⟨τ, ⟨⟩⟩
  obtain ⟨c, hc0, hc_lat, hle⟩ := hbound V z t ht hz hder p τ
  refine ⟨Pi.single τ c, T.s_upper τ / (T.K.val c * t τ), hc_lat, hle, fun i ↦ ?_⟩
  have h1 : fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ)
      ((G.geometricChart (TM := T)).chart.expMap v).left) 0 (Pi.single (τ, ()) (T.s_upper τ)) =
      T.s_upper τ * (if i = τ then (t τ)⁻¹ else 0) := by
    have hsm : (Pi.single (τ, ()) (T.s_upper τ) : P.Φ s × Unit → ℂ) =
        T.s_upper τ • Pi.single (τ, ()) (1 : ℂ) := by
      funext ⟨j', ⟨⟩⟩
      by_cases h : j' = τ <;> simp [h]
    rw [hsm, map_smul, smul_eq_mul]
    exact congrArg (T.s_upper τ * ·) (hder i τ)
  rw [h1]
  by_cases hi : i = τ
  · subst hi
    simp only [↓reduceIte, Pi.single_eq_same]
    have hcn : T.K.val c ≠ 0 := (map_ne_zero T.K.val).2 hc0
    field_simp [hcn, ht i]
  · simp [hi]

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

/-! ### Base-Change Transport of Marked Integral Tangents (`EF-PLAN-002 · D2`) -/

private lemma continuousLinearMap_eq_zero_of_range_subset_lattice
    {V : Type} [FinComplexSpace V] {L : Submodule ℤ V} [IsFullRankLattice L]
    (H : V →L[ℂ] V) (hH : ∀ z, H z ∈ L) (z : V) : H z = 0 := by
  have h0_open : IsOpen ({(⟨0, L.zero_mem⟩ : L)} : Set L) := isOpen_discrete _
  rw [isOpen_induced_iff] at h0_open
  obtain ⟨U, hU_open, hU_eq⟩ := h0_open
  have h0U : (0 : V) ∈ U := by
    have hmem : (⟨0, L.zero_mem⟩ : L) ∈ (Subtype.val ⁻¹' U : Set L) := by
      rw [hU_eq]; exact Set.mem_singleton _
    exact hmem
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℂ)⁻¹) • H z) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℂ)⁻¹)) Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto 0).comp hnat
    simpa using hinv.smul_const (H z)
  obtain ⟨n, hn⟩ := (htend.eventually (hU_open.mem_nhds h0U)).exists
  have hmemL : ((n + 1 : ℂ)⁻¹) • H z ∈ L := by
    rw [← map_smul]; exact hH _
  have hsub : (⟨((n + 1 : ℂ)⁻¹) • H z, hmemL⟩ : L) = ⟨0, L.zero_mem⟩ := by
    have : (⟨((n + 1 : ℂ)⁻¹) • H z, hmemL⟩ : L) ∈ (Subtype.val ⁻¹' U : Set L) := hn
    rw [hU_eq, Set.mem_singleton_iff] at this
    exact this
  have hsmul0 : ((n + 1 : ℂ)⁻¹) • H z = 0 := congrArg Subtype.val hsub
  have hne : ((n + 1 : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  exact (smul_eq_zero.mp hsmul0).resolve_left hne

private lemma exists_ringOfIntegers_ne_phi {E : Type} [Field E] [CMType E]
    {τ₁ τ₂ : InfinitePlace E} (hne : τ₁ ≠ τ₂) :
    ∃ a : 𝓞 E, Φ τ₁ (a : E) ≠ Φ τ₂ (a : E) := by
  have hne_hom : (Φ τ₁ : E →+* ℂ) ≠ Φ τ₂ := fun h ↦ hne (by
    rw [← mk_Φ τ₁, ← mk_Φ τ₂, h])
  have hne_fun : (Φ τ₁ : E → ℂ) ≠ Φ τ₂ := fun h ↦ hne_hom (RingHom.ext (congrFun h))
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne_fun
  obtain ⟨a, d, hd, hax⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
  by_contra! hall
  apply hx
  rw [← hax, map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (hall a) (hall d)

private lemma exists_unit_of_cmLinear_aut_realLattice
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    (F F' : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ))
    (hFF' : ∀ z, F (F' z) = z)
    (hcmF : ∀ (a : 𝓞 (P.E s)) z, F (cmActionFock (P.E s) Unit a z) = cmActionFock (P.E s) Unit a (F z))
    (hcmF' : ∀ (a : 𝓞 (P.E s)) z, F' (cmActionFock (P.E s) Unit a z) = cmActionFock (P.E s) Unit a (F' z))
    (hlatF : ∀ z ∈ realLattice (P.E s) Unit, F z ∈ realLattice (P.E s) Unit)
    (hlatF' : ∀ z ∈ realLattice (P.E s) Unit, F' z ∈ realLattice (P.E s) Unit) :
    ∃ u : (𝓞 (P.E s))ˣ, ∀ z, F z = cmActionFock (P.E s) Unit u.val z := by
  classical
  have hdiag : ∀ (H : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ)),
      (∀ (a : 𝓞 (P.E s)) z, H (cmActionFock (P.E s) Unit a z) = cmActionFock (P.E s) Unit a (H z)) →
      ∃ lam : P.Φ s → ℂ, ∀ z τ, H z (τ, ()) = lam τ * z (τ, ()) := by
    intro H hcmH
    refine ⟨fun τ ↦ H (Pi.single (τ, ()) 1) (τ, ()), fun z τ ↦ ?_⟩
    have hz_eq : z = ∑ σ : P.Φ s, z (σ, ()) • (Pi.single (σ, ()) 1 : P.Φ s × Unit → ℂ) := by
      ext ⟨σ, ⟨⟩⟩
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz_eq]
    rw [map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single τ]
    · simp [map_smul, mul_comm]
    · intro σ _ hστ
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      obtain ⟨a, ha⟩ := exists_ringOfIntegers_ne_phi (E := P.E s) hστ
      have hcomm := congrFun (hcmH a (Pi.single (σ, ()) 1)) (τ, ())
      have hsingle : cmActionFock (P.E s) Unit a (Pi.single (σ, ()) 1) =
          Φ σ (a : P.E s) • (Pi.single (σ, ()) 1 : P.Φ s × Unit → ℂ) := by
        ext ⟨ρ, ⟨⟩⟩
        by_cases h : ρ = σ <;> simp [cmActionFock, h]
      rw [hsingle, map_smul, Pi.smul_apply, smul_eq_mul] at hcomm
      change Φ σ (a : P.E s) * H (Pi.single (σ, ()) 1) (τ, ()) =
        Φ τ (a : P.E s) * H (Pi.single (σ, ()) 1) (τ, ()) at hcomm
      have hzero : H (Pi.single (σ, ()) 1) (τ, ()) = 0 := by
        by_contra hnz
        exact ha (mul_right_cancel₀ hnz hcomm)
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ τ) h
  obtain ⟨lam, hlam⟩ := hdiag F hcmF
  obtain ⟨lam', hlam'⟩ := hdiag F' hcmF'
  have hreal_mem : ∀ {H : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ)} {μ : P.Φ s → ℂ},
      (∀ z τ, H z (τ, ()) = μ τ * z (τ, ())) →
      (∀ z ∈ realLattice (P.E s) Unit, H z ∈ realLattice (P.E s) Unit) →
      ∃ u : 𝓞 (P.E s), ∀ τ, μ τ = Φ τ (u : P.E s) := by
    intro H μ hH hlatH
    have hex : ∃ x₀ : P.E s, x₀ ≠ 0 ∧ (fun _ : Unit ↦ x₀) ∈ idealLattice (P.E s) Unit := by
      obtain ⟨w₀⟩ := (inferInstance : Nonempty (FinPlace (P.E s)))
      obtain ⟨x₀, hx₀_mem, hx₀_val⟩ := exists_mem_idealLattice_valuation_eq_alpha (E := P.E s) w₀
      refine ⟨x₀, ?_, hx₀_mem⟩
      intro h0
      rw [h0, map_zero] at hx₀_val
      have hv0 : Valued.v ((0 : 𝔸f (P.E s)) w₀) = 0 := map_zero _
      rw [hv0] at hx₀_val
      exact (valuation_units_ne_zero (WeilData.α : (𝔸f (P.E s))ˣ) w₀) hx₀_val.symm
    obtain ⟨x₀, hx₀_ne, hx₀_mem⟩ := hex
    have hH0 : H (realImage (fun _ : Unit ↦ x₀)) ∈ realLattice (P.E s) Unit :=
      hlatH _ (mem_realLattice.mpr ⟨_, hx₀_mem, rfl⟩)
    obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := mem_realLattice.mp hH0
    let uE : P.E s := y₀ () / x₀
    have hμ_eq : ∀ τ : P.Φ s, μ τ = Φ τ uE := fun τ ↦ by
      have h1 := congrFun hy₀_eq (τ, ())
      rw [hH] at h1
      simp only [realImage_apply] at h1
      have hsc_ne : ((WeilData.scaleIdele (P.E s)).val.1 τ : ℂ) ≠ 0 := by
        intro h0
        have hm := congrFun (congrArg (fun x : 𝔸 (P.E s) ↦ x.1)
          (WeilData.scaleIdele (P.E s)).mul_inv) τ
        change (WeilData.scaleIdele (P.E s)).val.1 τ * (WeilData.scaleIdele (P.E s))⁻¹.val.1 τ = 1 at hm
        rw [h0, zero_mul] at hm
        exact zero_ne_one hm
      have h1' : Φ τ (y₀ ()) = μ τ * Φ τ x₀ := by
        rw [← mul_div_assoc] at h1
        exact (div_left_inj₀ hsc_ne).mp h1
      have hxC : Φ τ x₀ ≠ 0 := (map_ne_zero (Φ τ)).mpr hx₀_ne
      dsimp only [uE]
      rw [map_div₀, eq_div_iff hxC]
      exact h1'.symm
    have hu_int : IsIntegral ℤ uE := by
      rw [← algebraMap_mem_Ô, mem_Ô]
      intro w
      obtain ⟨x, hx_mem, hx_val⟩ := exists_mem_idealLattice_valuation_eq_alpha (E := P.E s) w
      have hHx : H (realImage (fun _ : Unit ↦ x)) ∈ realLattice (P.E s) Unit :=
        hlatH _ (mem_realLattice.mpr ⟨_, hx_mem, rfl⟩)
      obtain ⟨y, hy_mem, hy_eq⟩ := mem_realLattice.mp hHx
      have hy_val : y () = uE * x := by
        obtain ⟨τ₀⟩ := (inferInstance : Nonempty (P.Φ s))
        apply (Φ τ₀).injective
        have h1 := congrFun hy_eq (τ₀, ())
        rw [hH, hμ_eq] at h1
        simp only [realImage_apply] at h1
        have hsc_ne : ((WeilData.scaleIdele (P.E s)).val.1 τ₀ : ℂ) ≠ 0 := by
          intro h0
          have hm := congrFun (congrArg (fun x : 𝔸 (P.E s) ↦ x.1)
            (WeilData.scaleIdele (P.E s)).mul_inv) τ₀
          change (WeilData.scaleIdele (P.E s)).val.1 τ₀ * (WeilData.scaleIdele (P.E s))⁻¹.val.1 τ₀ = 1 at hm
          rw [h0, zero_mul] at hm
          exact zero_ne_one hm
        rw [← mul_div_assoc] at h1
        rw [map_mul]
        exact (div_left_inj₀ hsc_ne).mp h1
      have hux_mem : (fun _ : Unit ↦ uE * x) ∈ idealLattice (P.E s) Unit := by
        have : (fun _ : Unit ↦ uE * x) = y := funext fun ⟨⟩ ↦ hy_val.symm
        exact this ▸ hy_mem
      have hle := (mem_idealLattice_unit_iff_valuation_le_alpha (E := P.E s) (uE * x)).mp hux_mem w
      rw [map_mul, finAdele_mul_apply, map_mul, hx_val] at hle
      have hα_pos : (0 : WithZero (Multiplicative ℤ)) < Valued.v ((WeilData.α : (𝔸f (P.E s))ˣ).val w) :=
        zero_lt_iff.mpr (valuation_units_ne_zero _ w)
      exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hα_pos
    exact ⟨⟨uE, hu_int⟩, hμ_eq⟩
  obtain ⟨u, hu⟩ := hreal_mem hlam hlatF
  obtain ⟨u', hu'⟩ := hreal_mem hlam' hlatF'
  have huu' : u * u' = 1 := by
    obtain ⟨τ₀⟩ := (inferInstance : Nonempty (P.Φ s))
    apply Subtype.ext
    apply (Φ τ₀).injective
    have h1 := congrFun (hFF' (Pi.single (τ₀, ()) 1)) (τ₀, ())
    rw [hlam, hlam', hu, hu'] at h1
    simp only [Pi.single_eq_same, mul_one] at h1
    change Φ τ₀ (u.val * u'.val) = Φ τ₀ 1
    rw [map_mul, map_one]
    exact h1
  have hu'u : u' * u = 1 := by rw [mul_comm]; exact huu'
  refine ⟨⟨u, u', huu', hu'u⟩, fun z ↦ ?_⟩
  ext ⟨τ, ⟨⟩⟩
  rw [hlam, hu]
  rfl

/-- **Marked base-change existence from `IsBaseChangeOf` alone (`EF-PLAN-002 · D2`):**
given ANY `G : MarkedPrincipalCMStage P s K` and `W : MarkedPrincipalCMStage P s M` with
`(W.toIntegralCMStage P s).IsBaseChangeOf G.principal.group` (e.g., `ERH.canonicalCMStageOver P s M hM`
over `ERH.canonicalCMStage P s`), adjusts the group base-change projection by a canonical unit
`u ∈ (𝓞 (P.E s))ˣ` so that it intertwines the marked complex exponentials identically! -/
theorem exists_markedBaseChange_of_isBaseChangeOf
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {K M : IntermediateField ℚ ℂ} [NumberField K] [NumberField M]
    (G : MarkedPrincipalCMStage P s K) (W : MarkedPrincipalCMStage P s M)
    (hbc : letI := G.action; (W.toIntegralCMStage P s).IsBaseChangeOf G.principal.group) :
    ∃ (hKM : K ≤ M)
      (π : (Over.map (specMap (ringOfIntegersIncl hKM))).obj W.principal.group ⟶ G.principal.group),
      (letI := G.action; letI := W.action; IsGroupBaseChange (R := 𝓞 (P.E s)) _ π) ∧
      ∀ z : P.Φ s × Unit → ℂ, (W.chart.expMap z).left ≫ π.left = (G.chart.expMap z).left := by
  let _ : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let _ : ModuleObj (𝓞 (P.E s)) W.principal.group := W.action
  let _ : ModuleObj (𝓞 (P.E s)) (W.toIntegralCMStage P s).principal.group := W.action
  obtain ⟨hKM, π₀, hπ₀⟩ := hbc
  change IsGroupBaseChange (R := 𝓞 (P.E s)) (specMap (ringOfIntegersIncl hKM)) π₀ at hπ₀
  let f := specMap (ringOfIntegersIncl hKM)
  let W_ℂ := (Over.pullback (complexBase M.val.toRingHom)).obj W.principal.group
  let G_ℂ := (Over.pullback (complexBase K.val.toRingHom)).obj G.principal.group
  let hW_ℂ := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := W.principal.group) (complexBase M.val.toRingHom)
  let hG_ℂ := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) (complexBase K.val.toRingHom)
  have hf_comp : complexBase M.val.toRingHom ≫ f = complexBase K.val.toRingHom := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  obtain ⟨p_comp, hp_comp, hp_comp_left⟩ :=
    ModelDescent.compose_linear_base_changes hf_comp hW_ℂ hπ₀
  obtain ⟨e₀, he₀_lin, he₀_eq⟩ :=
    ModelDescent.exists_linearIso_over_model hp_comp hG_ℂ
  have he₀_inv_comp : e₀.inv.left ≫ p_comp.left =
      ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left := by
    have h1 := congrArg Over.Hom.left he₀_eq
    change e₀.hom.left ≫ _ = p_comp.left at h1
    rw [← h1, ← Category.assoc, show e₀.inv.left ≫ e₀.hom.left = 𝟙 G_ℂ.left from by
      rw [← Over.comp_left, e₀.inv_hom_id]; rfl, Category.id_comp]
  have isLin_inv : ∀ {X Y : Over (Spec ⟨ℂ⟩)} [AddObj X] [AddObj Y]
      [ModuleObj (𝓞 (P.E s)) X] [ModuleObj (𝓞 (P.E s)) Y]
      (e : X ≅ Y), IsLinear (R := 𝓞 (P.E s)) e.hom → IsLinear (R := 𝓞 (P.E s)) e.inv := by
    intro X Y _ _ _ _ e he
    let _ := he
    refine
      { toIsAddMonHom :=
          { zero_hom := by
              apply (cancel_mono e.hom).mp
              rw [Category.assoc, e.inv_hom_id, Category.comp_id]
              exact (IsAddMonHom.zero_hom (f := e.hom)).symm
            add_hom := by
              apply (cancel_mono e.hom).mp
              rw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.assoc,
                IsAddMonHom.add_hom, ← Category.assoc (e.inv ⊗ₘ e.inv),
                MonoidalCategory.tensorHom_comp_tensorHom, e.inv_hom_id,
                MonoidalCategory.id_tensorHom_id, Category.id_comp] }
        smul_id_comp := fun c ↦ by
          apply (cancel_mono e.hom).mp
          rw [Category.assoc, e.inv_hom_id, Category.comp_id, IsLinear.smul_comp, e.inv_hom_id] }
  have isLin_comp : ∀ {X Y Z : Over (Spec ⟨ℂ⟩)} [AddObj X] [AddObj Y] [AddObj Z]
      [ModuleObj (𝓞 (P.E s)) X] [ModuleObj (𝓞 (P.E s)) Y] [ModuleObj (𝓞 (P.E s)) Z]
      {a : X ⟶ Y} {b : Y ⟶ Z},
      IsLinear (R := 𝓞 (P.E s)) a → IsLinear (R := 𝓞 (P.E s)) b →
      IsLinear (R := 𝓞 (P.E s)) (a ≫ b) := by
    intro X Y Z _ _ _ _ _ _ a b ha hb
    let _ := ha; let _ := hb
    exact
      { toIsAddMonHom := inferInstance
        smul_id_comp := fun c ↦ by
          rw [← Category.assoc, ha.smul_id_comp, IsLinear.smul_comp] }
  obtain ⟨iG, ⟨hiG_lin, hiG_exp⟩, _⟩ := G.existsUnique_cmVarietyIso P s
  obtain ⟨iW, ⟨hiW_lin, hiW_exp⟩, _⟩ := W.existsUnique_cmVarietyIso P s
  let φ : W_ℂ ≅ W_ℂ := e₀ ≪≫ iG ≪≫ iW.symm
  have hφ_lin : IsLinear (R := 𝓞 (P.E s)) φ.hom :=
    isLin_comp he₀_lin (isLin_comp hiG_lin (isLin_inv iW hiW_lin))
  have hψ_lin : IsLinear (R := 𝓞 (P.E s)) φ.inv := isLin_inv φ hφ_lin
  let _ := hφ_lin; let _ := hψ_lin
  let γ_ψ : (P.Φ s × Unit → ℂ) →+ (𝟙_ (Over (Spec ⟨ℂ⟩)) ⟶ W_ℂ) :=
    (IsAddMonHom.addMonoidHom φ.inv _).comp W.uniformisation.expMap
  let γ_φ : (P.Φ s × Unit → ℂ) →+ (𝟙_ (Over (Spec ⟨ℂ⟩)) ⟶ W_ℂ) :=
    (IsAddMonHom.addMonoidHom φ.hom _).comp W.uniformisation.expMap
  have hγ_ψ_hol : HolomorphicAt (atGeneric γ_ψ) 0 := by
    have hfun : atGeneric γ_ψ = fun w ↦ atGeneric W.uniformisation.expMap w ≫ φ.inv.left := by
      funext w
      change (CartesianMonoidalCategory.toUnit (Over.mk (ValuativeArc.genericPt (O := ℂ))) ≫
        (W.uniformisation.expMap w ≫ φ.inv)).left = _
      rw [← Category.assoc]
      rfl
    rw [hfun]
    exact (W.uniformisation.immersive 0).1.comp_hom φ.inv.left
  have hγ_φ_hol : HolomorphicAt (atGeneric γ_φ) 0 := by
    have hfun : atGeneric γ_φ = fun w ↦ atGeneric W.uniformisation.expMap w ≫ φ.hom.left := by
      funext w
      change (CartesianMonoidalCategory.toUnit (Over.mk (ValuativeArc.genericPt (O := ℂ))) ≫
        (W.uniformisation.expMap w ≫ φ.hom)).left = _
      rw [← Category.assoc]
      rfl
    rw [hfun]
    exact (W.uniformisation.immersive 0).1.comp_hom φ.hom.left
  obtain ⟨F, hF⟩ := W.uniformisation.universal γ_ψ hγ_ψ_hol
  obtain ⟨F', hF'⟩ := W.uniformisation.universal γ_φ hγ_φ_hol
  have hFF' : ∀ z, F (F' z) = z := fun z ↦ by
    have h0 := continuousLinearMap_eq_zero_of_range_subset_lattice (L := W.uniformisation.lattice)
      (F.comp F' - ContinuousLinearMap.id ℂ _) (fun w ↦ by
        rw [W.uniformisation.eq_zero_iff]
        simp only [sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_sub, hF]
        change W.uniformisation.expMap (F' w) ≫ φ.inv - W.uniformisation.expMap w = 0
        rw [hF']
        change W.uniformisation.expMap w ≫ φ.hom ≫ φ.inv - W.uniformisation.expMap w = 0
        rw [φ.hom_inv_id, Category.comp_id, sub_self]) z
    simpa [sub_eq_zero] using h0
  let hcm_clm (a : 𝓞 (P.E s)) : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := cmActionFock (P.E s) Unit a
        map_add' := fun x y ↦ by ext i; simp [cmActionFock, mul_add]
        map_smul' := fun c x ↦ by ext i; simp [cmActionFock] }
  have hcmF : ∀ (a : 𝓞 (P.E s)) z, F (cmActionFock (P.E s) Unit a z) = cmActionFock (P.E s) Unit a (F z) := by
    intro a z
    have h0 := continuousLinearMap_eq_zero_of_range_subset_lattice (L := W.uniformisation.lattice)
      (F.comp (hcm_clm a) - (hcm_clm a).comp F) (fun w ↦ by
        rw [W.uniformisation.eq_zero_iff]
        simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
        change W.uniformisation.expMap (F (cmActionFock (P.E s) Unit a w)) -
          W.uniformisation.expMap (cmActionFock (P.E s) Unit a (F w)) = 0
        rw [hF, W.uniformisation_cm a (F w), hF]
        change (W.uniformisation.expMap (cmActionFock (P.E s) Unit a w)) ≫ φ.inv -
          a • (W.uniformisation.expMap w ≫ φ.inv) = 0
        rw [W.uniformisation_cm a w, IsLinear.smul_comp, sub_self]) z
    simpa [sub_eq_zero, hcm_clm] using h0
  have hcmF' : ∀ (a : 𝓞 (P.E s)) z, F' (cmActionFock (P.E s) Unit a z) = cmActionFock (P.E s) Unit a (F' z) := by
    intro a z
    have h0 := continuousLinearMap_eq_zero_of_range_subset_lattice (L := W.uniformisation.lattice)
      (F'.comp (hcm_clm a) - (hcm_clm a).comp F') (fun w ↦ by
        rw [W.uniformisation.eq_zero_iff]
        simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
        change W.uniformisation.expMap (F' (cmActionFock (P.E s) Unit a w)) -
          W.uniformisation.expMap (cmActionFock (P.E s) Unit a (F' w)) = 0
        rw [hF', W.uniformisation_cm a (F' w), hF']
        change (W.uniformisation.expMap (cmActionFock (P.E s) Unit a w)) ≫ φ.hom -
          a • (W.uniformisation.expMap w ≫ φ.hom) = 0
        rw [W.uniformisation_cm a w, IsLinear.smul_comp, sub_self]) z
    simpa [sub_eq_zero, hcm_clm] using h0
  have hlatF : ∀ z ∈ realLattice (P.E s) Unit, F z ∈ realLattice (P.E s) Unit := fun z hz ↦ by
    rw [← W.lattice, W.uniformisation.eq_zero_iff] at hz ⊢
    rw [hF]
    change W.uniformisation.expMap z ≫ φ.inv = 0
    rw [hz]
    exact (IsAddMonHom.addMonoidHom φ.inv _).map_zero
  have hlatF' : ∀ z ∈ realLattice (P.E s) Unit, F' z ∈ realLattice (P.E s) Unit := fun z hz ↦ by
    rw [← W.lattice, W.uniformisation.eq_zero_iff] at hz ⊢
    rw [hF']
    change W.uniformisation.expMap z ≫ φ.hom = 0
    rw [hz]
    exact (IsAddMonHom.addMonoidHom φ.hom _).map_zero
  obtain ⟨u, hu⟩ := exists_unit_of_cmLinear_aut_realLattice F F' hFF' hcmF hcmF' hlatF hlatF'
  let e_u : W.principal.group ≅ W.principal.group :=
    { hom := u.val • 𝟙 W.principal.group
      inv := u⁻¹.val • 𝟙 W.principal.group
      hom_inv_id := by
        rw [ModuleObj.comp_smul, Category.comp_id, ← mul_smul, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_smul]
      inv_hom_id := by
        rw [ModuleObj.comp_smul, Category.comp_id, ← mul_smul, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, one_smul] }
  let π : (Over.map f).obj W.principal.group ⟶ G.principal.group := (Over.map f).map e_u.hom ≫ π₀
  have hπ : IsGroupBaseChange (R := 𝓞 (P.E s)) f π :=
    { isPullback := by
        have : IsIso e_u.hom.left :=
          ⟨e_u.inv.left, congrArg Over.Hom.left e_u.hom_inv_id, congrArg Over.Hom.left e_u.inv_hom_id⟩
        have h1 : IsPullback e_u.hom.left W.principal.group.hom W.principal.group.hom (𝟙 _) :=
          IsPullback.of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
        have h2 := h1.paste_horiz hπ₀.isPullback
        rw [Category.id_comp] at h2
        exact h2
      linear := fun {U} ↦
        { map_add := fun x y ↦ by
            have hcomp (t : U ⟶ W.principal.group) :
                (Over.map f).map t ≫ π = (Over.map f).map (u.val • t) ≫ π₀ := by
              have h1 : t ≫ e_u.hom = u.val • t := by simp [e_u]
              calc (Over.map f).map t ≫ π
                  = (Over.map f).map t ≫ (Over.map f).map e_u.hom ≫ π₀ := rfl
                _ = ((Over.map f).map t ≫ (Over.map f).map e_u.hom) ≫ π₀ := (Category.assoc ..).symm
                _ = (Over.map f).map (t ≫ e_u.hom) ≫ π₀ := by rw [Functor.map_comp]
                _ = (Over.map f).map (u.val • t) ≫ π₀ := by rw [h1]
            rw [hcomp, hcomp, hcomp, smul_add]
            exact hπ₀.linear.map_add (u.val • x) (u.val • y)
          map_smul := fun c x ↦ by
            have hcomp (t : U ⟶ W.principal.group) :
                (Over.map f).map t ≫ π = (Over.map f).map (u.val • t) ≫ π₀ := by
              have h1 : t ≫ e_u.hom = u.val • t := by simp [e_u]
              calc (Over.map f).map t ≫ π
                  = (Over.map f).map t ≫ (Over.map f).map e_u.hom ≫ π₀ := rfl
                _ = ((Over.map f).map t ≫ (Over.map f).map e_u.hom) ≫ π₀ := (Category.assoc ..).symm
                _ = (Over.map f).map (t ≫ e_u.hom) ≫ π₀ := by rw [Functor.map_comp]
                _ = (Over.map f).map (u.val • t) ≫ π₀ := by rw [h1]
            rw [hcomp, hcomp, smul_comm u.val c]
            exact hπ₀.linear.map_smul c (u.val • x) } }
  refine ⟨hKM, π, hπ, fun z ↦ ?_⟩
  have hexp_u : u.val • W.uniformisation.expMap z = W.uniformisation.expMap z ≫ φ.inv := by
    rw [← W.uniformisation_cm u.val z, ← hu z, hF]; rfl
  have hW_smul : (u.val • W.uniformisation.expMap z).left ≫
      ((Over.mapPullbackAdj (complexBase M.val.toRingHom)).counit.app W.principal.group).left =
      (W.uniformisation.expMap z).left ≫
        ((Over.mapPullbackAdj (complexBase M.val.toRingHom)).counit.app W.principal.group).left ≫
        e_u.hom.left := by
    have h1 := hW_ℂ.linear.map_smul u.val (W.uniformisation.expMap z)
    let pt : (Over.map (complexBase M.val.toRingHom)).obj (𝟙_ (Over (Spec ⟨ℂ⟩))) ⟶ W.principal.group :=
      (Over.map (complexBase M.val.toRingHom)).map (W.uniformisation.expMap z) ≫
        (Over.mapPullbackAdj (complexBase M.val.toRingHom)).counit.app W.principal.group
    have h2 : u.val • pt = pt ≫ e_u.hom := by
      change u.val • pt = pt ≫ (u.val • 𝟙 W.principal.group)
      rw [ModuleObj.comp_smul, Category.comp_id]
    have h3 : (Over.map (complexBase M.val.toRingHom)).map (u.val • W.uniformisation.expMap z) ≫
        (Over.mapPullbackAdj (complexBase M.val.toRingHom)).counit.app W.principal.group =
        pt ≫ e_u.hom := h1.trans h2
    simpa [pt, Category.assoc] using congrArg Over.Hom.left h3
  have hchartW : (W.chart.expMap z).left = (W.uniformisation.expMap z).left ≫
      ((Over.mapPullbackAdj (complexBase M.val.toRingHom)).counit.app W.principal.group).left :=
    Category.id_comp _
  have hchartG : (G.chart.expMap z).left = (G.uniformisation.expMap z).left ≫
      ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left :=
    Category.id_comp _
  have hφ_inv_exp : W.uniformisation.expMap z ≫ φ.inv = G.uniformisation.expMap z ≫ e₀.inv := by
    change W.uniformisation.expMap z ≫ iW.hom ≫ iG.inv ≫ e₀.inv = _
    rw [← Category.assoc, hiW_exp, ← hiG_exp, Category.assoc, Iso.hom_inv_id_assoc]
  rw [hchartW, hchartG]
  let cW := ((Over.mapPullbackAdj (complexBase M.val.toRingHom)).counit.app W.principal.group).left
  calc
    ((W.uniformisation.expMap z).left ≫ cW) ≫ π.left
      = ((W.uniformisation.expMap z).left ≫ cW) ≫ (e_u.hom.left ≫ π₀.left) := rfl
    _ = ((W.uniformisation.expMap z).left ≫ cW ≫ e_u.hom.left) ≫ π₀.left := by
        simp only [Category.assoc]; rfl
    _ = ((u.val • W.uniformisation.expMap z).left ≫ cW) ≫ π₀.left := by
        rw [← hW_smul]
    _ = ((W.uniformisation.expMap z ≫ φ.inv).left ≫ cW) ≫ π₀.left := by
        rw [hexp_u]
    _ = ((G.uniformisation.expMap z ≫ e₀.inv).left ≫ cW) ≫ π₀.left := by
        rw [hφ_inv_exp]
    _ = (G.uniformisation.expMap z).left ≫ e₀.inv.left ≫ (cW ≫ π₀.left) := by
        simp only [Over.comp_left, Category.assoc]; rfl
    _ = (G.uniformisation.expMap z).left ≫ e₀.inv.left ≫ p_comp.left := by
        rw [← hp_comp_left]
    _ = (G.uniformisation.expMap z).left ≫
          ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app G.principal.group).left := by
        rw [he₀_inv_comp]

/-- **Base-change transport of `HasIntegralMarkedTangents` across `IsBaseChangeOf` (`EF-PLAN-002 · D2`):**
given ANY `G : MarkedPrincipalCMStage P s K` and `W : MarkedPrincipalCMStage P s M` with
`(W.toIntegralCMStage P s).IsBaseChangeOf G.principal.group` (e.g., `ERH.canonicalCMStageOver P s M hM`
over `ERH.canonicalCMStage P s`), any integral marked tangents on `G` at `t : P.Φ s → ℂ` pull back
unconditionally to `W.HasIntegralMarkedTangents` at any `TM` over `M` with `TM.s_upper = t`! -/
theorem hasIntegralMarkedTangents_of_isBaseChangeOf
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K) {TM : ERH.ThetaModel P s}
    (W : MarkedPrincipalCMStage P s TM.K)
    (hbc : letI := G.action; (W.toIntegralCMStage P s).IsBaseChangeOf G.principal.group)
    (htan : ∀ j : P.Φ s × Unit,
      let v := (Pi.single j (TM.s_upper j.1) : P.Φ s × Unit → ℂ)
      ∃ x : Over.mk (intDualBase K) ⟶ G.principal.group,
        IsIntegralTangent G.principal.group x ∧
        IsJet (fun a ↦ (G.chart.expMap a).left) 0 (LinearMap.applyₗ v)
          (specMap (dualMap (K.val.toRingHom.comp (algebraMap (𝓞 K) K))) ≫ x.left)) :
    W.HasIntegralMarkedTangents (T := TM) := by
  let _ : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let _ : ModuleObj (𝓞 (P.E s)) W.principal.group := W.action
  obtain ⟨hKM, π, hπ, hmark⟩ := exists_markedBaseChange_of_isBaseChangeOf G W hbc
  let α : 𝓞 K →+* 𝓞 TM.K := ringOfIntegersIncl hKM
  have hb : specMap (dualMap α) ≫ intDualBase K = intDualBase TM.K ≫ specMap α := by
    rw [intDualBase, intDualBase, ← Spec.map_comp, ← Spec.map_comp, ← ofHom_comp, ← ofHom_comp,
      dualMap_comp_inlHom]
  intro j C v
  obtain ⟨x, hx, hjet⟩ := htan j
  obtain ⟨y, hy, _⟩ := hπ.existsUnique_push_eq (u := intDualBase TM.K) rfl (dualRestrict α hb x)
  have hy_int : IsIntegralTangent W.principal.group y :=
    (hπ.isInfinitesimal_push_iff (dualFst (𝓞 TM.K)) rfl y).1 (hy ▸ isInfinitesimal_dualRestrict α hb hx)
  have hhol : HolomorphicAt (fun a ↦ (W.chart.expMap a).left) 0 := W.chart.holomorphic 0
  obtain ⟨j₀, hj₀⟩ := hhol.exists_isJet (M := ℂ) (LinearMap.applyₗ v)
  have hj₀_eq : j₀ = specMap (dualMap (TM.K.val.toRingHom.comp (algebraMap (𝓞 TM.K) TM.K))) ≫ y.left := by
    apply hπ.isPullback.hom_ext
    · have hyp : y.left ≫ π.left = specMap (dualMap α) ≫ x.left := congrArg Over.Hom.left hy
      rw [Category.assoc, hyp, ← Spec.map_comp_assoc, ← ofHom_comp, ← dualMap_comp]
      have hcomp_eq : (TM.K.val.toRingHom.comp (algebraMap (𝓞 TM.K) TM.K)).comp α =
          K.val.toRingHom.comp (algebraMap (𝓞 K) K) := by
        ext a; rfl
      rw [hcomp_eq]
      have hjet_comp : IsJet (X := G.principal.group.left) (fun a ↦ (G.chart.expMap a).left) 0
          (LinearMap.applyₗ v) (j₀ ≫ π.left) := by
        have h1 := hj₀.comp_hom π.left
        simpa only [Function.comp_def, hmark] using h1
      exact hjet_comp.unique hjet
    · have hbase (a : P.Φ s × Unit → ℂ) :
          (W.chart.expMap a).left ≫ (W.principal.model W.parallelogram).group.hom = complexBase TM.K.val.toRingHom :=
        Over.w (W.chart.expMap a)
      have h1 := hj₀.comp_base_eq hbase
      change j₀ ≫ W.principal.group.hom = _ at h1
      change j₀ ≫ W.principal.group.hom = _
      rw [h1, Category.assoc, Over.w y]
      change specMap (TrivSqZeroExt.inlHom ℂ ℂ) ≫ complexBase TM.K.val.toRingHom =
        specMap (dualMap (TM.K.val.toRingHom.comp (algebraMap (𝓞 TM.K) TM.K))) ≫ intDualBase TM.K
      rw [complexBase, intDualBase, ← Spec.map_comp, ← Spec.map_comp, ← ofHom_comp, ← ofHom_comp,
        dualMap_comp_inlHom]
  exact ⟨y, hy_int, hj₀_eq ▸ hj₀⟩

/-! ### ZERO-`IsProjEmbedding` discharge of `markedSections` (`C/END-11`) from `HasIntegralMarkedTangents` ALONE -/

private lemma isProjEmbedding_mul_isLinearSystem' {X S : Scheme.{0}} {s : X ⟶ S} {ι κ : Type}
    {N : LineBundle X ι} {V : LineBundle X κ}
    (hN : N.IsProjEmbedding s) (hV : V.IsLinearSystem) :
    (N.mul V).IsProjEmbedding s where
  isLinearSystem := hN.isLinearSystem.mul hV
  isProper := hN.isProper
  eq_of_transition_eq {ij A a b} ha hb h_coord h_base := by
    obtain ⟨haN, haV⟩ := landsIn_inf.1 ha
    obtain ⟨hbN, hbV⟩ := landsIn_inf.1 hb
    refine hN.eq_of_transition_eq haN hbN (fun j ↦ ?_) h_base
    have h := h_coord (j, ij.2)
    simpa only [LineBundle.mul_transition, Pi.mul_apply, V.transition_self ij.2 A a haV,
      V.transition_self ij.2 A b hbV, mul_one] using h

/-- **Unconditional CM rotation Picard invariance over `Spec (𝓞 K)` (ZERO `N₀.IsProjEmbedding`!):**
for ANY `G : MarkedPrincipalCMStage P s K` and ANY norm-one CM integer `r : 𝓞 (P.E s)`
(`r * star r = 1`), `(G.principal.line.pull (r • 𝟙 G.principal.group).left).picClass = G.principal.line.picClass`!
Proof: `2 • diff = 0` from `ParallelogramLaw` + `rosati`, `q_ℂ^2 • diff_ℂ = 0` for odd `q_ℂ = 2 * d + 3`
via `exists_picard_symmetry_of_theta` on the complex fibre (where `HasMarkedThetaPowers` supplies an
ample embedding `N` of `d • L_ℂ` and Lefschetz supplies `2 • L_ℂ, 3 • L_ℂ`), hence `diff_ℂ = 0` and
`Pic.eq_zero_of_pull_abelian_fibre_eq_zero` descends `diff = 0` to `Spec (𝓞 K)`. -/
theorem picClass_pull_rotation
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s p : ℕ}
    [Fact p.Prime] [PadicPlace p] {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K) (r : 𝓞 (P.E s)) (hr : r * star r = 1) :
    letI : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
    (G.principal.line.pull (r • 𝟙 G.principal.group).left).picClass = G.principal.line.picClass := by
  let _ : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let _ : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
  let η := K.val.toRingHom
  let powers := G.hasMarkedThetaPowers P s
  let par := G.parallelogram
  let cube_fib := G.principal.cubeLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers
  have hrosati {B : Over (Spec (of (𝓞 K)))} (b : 𝓞 (P.E s)) (x y : B ⟶ G.principal.group) :
      G.principal.line.picClass.pairing (b • x) y = G.principal.line.picClass.pairing x (star b • y) :=
    G.principal.rosati_of_markedThetaPowers P s G.uniformisation G.lattice powers G.uniformisation_cm b x y
  let Y := (Over.pullback (complexBase η)).obj G.principal.group
  let π_ℂ : Y.left ⟶ G.principal.group.left :=
    ((Over.mapPullbackAdj (complexBase η)).counit.app G.principal.group).left
  let L_ℂ : LineBundle Y.left G.principal.chart := G.principal.line.pull π_ℂ
  let f_ℂ := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) (complexBase η)
  have hpar_ℂ : L_ℂ.picClass.ParallelogramLaw := f_ℂ.parallelogram_pull _ par
  have hrosati_ℂ {B : Over (Spec (of ℂ))} (b : 𝓞 (P.E s)) (x y : B ⟶ Y) :
      L_ℂ.picClass.pairing (b • x) y = L_ℂ.picClass.pairing x (star b • y) := by
    rw [← Pic.pull_picClass, f_ℂ.pairing_pull, f_ℂ.pairing_pull, map_smul, map_smul, hrosati]
  have htwo_ℂ : 2 • (L_ℂ.picClass.pull (r • 𝟙 Y).left - L_ℂ.picClass) = 0 := by
    have hpair_self (x : Y ⟶ Y) : L_ℂ.picClass.pairing x x = 2 • L_ℂ.picClass.atPoint x := by
      have h2x : L_ℂ.picClass.atPoint (x + x) = 4 • L_ℂ.picClass.atPoint x := by
        have h := hpar_ℂ x x
        rw [sub_self, Variety.atPoint_zero, add_zero] at h
        linear_combination (norm := module) h
      rw [Pic.pairing, h2x, Variety.atPoint_zero]
      module
    have h1 : 2 • L_ℂ.picClass.atPoint (r • 𝟙 Y) = 2 • L_ℂ.picClass.atPoint (𝟙 Y) := by
      rw [← hpair_self (r • 𝟙 Y), ← hpair_self (𝟙 Y), hrosati_ℂ r (𝟙 Y) (r • 𝟙 Y),
        smul_smul, mul_comm (star r) r, hr, one_smul]
    have h1' : 2 • L_ℂ.picClass.pull (r • 𝟙 Y).left = 2 • L_ℂ.picClass := by
      simpa only [Pic.atPoint, Over.id_left, Pic.pull_id] using h1
    rw [smul_sub, h1', sub_self]
  -- Construct an odd square projective power `M_ℂ` of `L_ℂ` on `Y` over `Spec ℂ`.
  let A_p := (Over.pullback (integralBase η p)).obj G.principal.group
  let π_p : A_p.left ⟶ G.principal.group.left :=
    ((Over.mapPullbackAdj (integralBase η p)).counit.app G.principal.group).left
  let L_p : LineBundle A_p.left G.principal.chart := G.principal.line.pull π_p
  obtain ⟨⟨r₂, V₂_raw, hV₂, linV₂⟩, ⟨r₃, V₃_raw, hV₃, linV₃⟩⟩ :=
    ERH.GeometricSuppliers.exists_linearSystem_two_and_three_of_principal G.principal cube_fib par p
  obtain ⟨_, d, J, _, N, hN_cls, hN_emb, -⟩ := powers
  let proj := (exists_integralReadingProjection (R := 𝓞 (P.E s)) η (G.principal.model par) p).choose
  have hproj_comp : proj.left ≫ π_p = π_ℂ :=
    (exists_integralReadingProjection (R := 𝓞 (P.E s)) η (G.principal.model par) p).choose_spec.2
  have hL_p_eq : (placeLine η (G.principal.model par) p 1).picClass = L_p.picClass := by
    change ((G.principal.line.pow 1).pull π_p).picClass = (G.principal.line.pull π_p).picClass
    rw [← Pic.pull_picClass, LineBundle.picClass_pow, one_smul, Pic.pull_picClass]
  let V₂_ℂ : LineBundle Y.left (Fin r₂) := V₂_raw.pull proj.left
  let V₃_ℂ : LineBundle Y.left (Fin r₃) := V₃_raw.pull proj.left
  have hV₂_ℂ : V₂_ℂ.picClass = 2 • L_ℂ.picClass := by
    change (V₂_raw.pull proj.left).picClass = 2 • (G.principal.line.pull π_ℂ).picClass
    rw [← Pic.pull_picClass, hV₂, hL_p_eq]
    refine (map_nsmul (Pic.pull proj.left) 2 L_p.picClass).trans (congrArg (2 • ·) ?_)
    rw [← Pic.pull_picClass, ← Pic.pull_picClass]
    exact (Pic.pull_comp π_p proj.left G.principal.line.picClass).symm.trans
      (congrArg (fun f ↦ Pic.pull f G.principal.line.picClass) hproj_comp)
  have hV₃_ℂ : V₃_ℂ.picClass = 3 • L_ℂ.picClass := by
    change (V₃_raw.pull proj.left).picClass = 3 • (G.principal.line.pull π_ℂ).picClass
    rw [← Pic.pull_picClass, hV₃, hL_p_eq]
    refine (map_nsmul (Pic.pull proj.left) 3 L_p.picClass).trans (congrArg (3 • ·) ?_)
    rw [← Pic.pull_picClass, ← Pic.pull_picClass]
    exact (Pic.pull_comp π_p proj.left G.principal.line.picClass).symm.trans
      (congrArg (fun f ↦ Pic.pull f G.principal.line.picClass) hproj_comp)
  let q_ℂ : ℕ := 2 * d + 3
  have hq_ge : d + 2 ≤ q_ℂ * q_ℂ := by
    have : d + 2 ≤ q_ℂ := by dsimp only [q_ℂ]; omega
    calc d + 2 ≤ q_ℂ := this
      _ = q_ℂ * 1 := (mul_one _).symm
      _ ≤ q_ℂ * q_ℂ := Nat.mul_le_mul_left _ (by omega)
  let m : ℕ := q_ℂ * q_ℂ - d
  have hm2 : 2 ≤ m := by omega
  let a : ℕ := if m % 2 = 0 then m / 2 else (m - 3) / 2
  let b : ℕ := if m % 2 = 0 then 0 else 1
  have hab : d + (2 * a + 3 * b) = q_ℂ * q_ℂ := by dsimp only [a, b, m]; split_ifs <;> omega
  let M_ℂ := N.mul ((V₂_ℂ.pow a).mul (V₃_ℂ.pow b))
  have hlin_pow : ∀ {κ : Type} {V : LineBundle Y.left κ}, V.IsLinearSystem →
      ∀ n : ℕ, (V.pow n).IsLinearSystem := fun hV n ↦ LineBundle.IsLinearSystem.pi fun _ ↦ hV
  have hM_emb : M_ℂ.IsProjEmbedding Y.hom :=
    isProjEmbedding_mul_isLinearSystem' hN_emb
      ((hlin_pow (linV₂.pull proj.left) a).mul (hlin_pow (linV₃.pull proj.left) b))
  have hM_cls : M_ℂ.picClass = (L_ℂ.pull (q_ℂ • 𝟙 Y).left).picClass := by
    rw [← Pic.pull_picClass, Variety.pull_nsmul_eq_sq_smul hpar_ℂ q_ℂ]
    change (N.mul ((V₂_ℂ.pow a).mul (V₃_ℂ.pow b))).picClass = q_ℂ ^ 2 • L_ℂ.picClass
    rw [LineBundle.picClass_mul, LineBundle.picClass_mul, LineBundle.picClass_pow,
      LineBundle.picClass_pow, hN_cls, hV₂_ℂ, hV₃_ℂ, smul_smul, smul_smul,
      ← add_smul, ← add_smul, show a * 2 = 2 * a from mul_comm _ _, show b * 3 = 3 * b from mul_comm _ _,
      hab, sq]
  -- Apply `CoverFrame.exists_markedThetaCoords` + `exists_picard_symmetry_of_theta` on `Y` over `Spec ℂ`.
  let C := G.chart
  have hpt (w : P.Φ s × Unit → ℂ) : atGeneric (O := ℂ) G.uniformisation.expMap w ≫ π_ℂ = C.point w := by
    change atGeneric (O := ℂ) G.uniformisation.expMap w ≫ π_ℂ =
      atGeneric (O := ℂ) G.uniformisation.expMap w ≫ π_ℂ
    rfl
  have hlands (w : P.Φ s × Unit → ℂ) (i : G.principal.chart) :
      LandsIn (atGeneric (O := ℂ) G.uniformisation.expMap w) (L_ℂ.opens i) ↔
        LandsIn (C.point w) (G.principal.line.opens i) :=
    landsIn_preimage.trans (hpt w ▸ Iff.rfl)
  let F : AppellHumbertLine.CoverFrame (atGeneric (O := ℂ) G.uniformisation.expMap) L_ℂ :=
    { value := C.basis
      nonzero := fun w i hi ↦ C.nonzero w i ((hlands w i).mp hi)
      analytic := fun w i hi ↦ C.analytic w i ((hlands w i).mp hi)
      transition := fun w i j hi hj ↦ by
        change C.basis w i * G.principal.line.transition i j _ (atGeneric (O := ℂ) G.uniformisation.expMap w ≫ π_ℂ) = _
        rw [hpt]
        exact C.transition w i j ((hlands w i).mp hi) ((hlands w j).mp hj) }
  obtain ⟨θ, χ, ⟨H⟩, hχ⟩ := F.exists_markedThetaCoords G.uniformisation G.lattice
    (fun γ hγ w i hi ↦ C.automorphy γ hγ w i ((hlands w i).mp hi)) hM_emb.isLinearSystem q_ℂ hM_cls
  let Q := cmActionFock (P.E s) Unit r
  let B : ThetaTori.LatticeForm G.uniformisation.lattice :=
    pullForm (q_ℂ • ContinuousLinearMap.id ℂ _) (fockForm _)
  have hq0 : q_ℂ ≠ 0 := by dsimp only [q_ℂ]; omega
  have hBr : B = q_ℂ ^ 2 • fockForm _ := MarkedFrame.pullForm_nsmul_id_eq (U := G.uniformisation) _ _
  let _ : IsPosRiemann B := hBr ▸ (isPosRiemann_fockForm (X := InfinitePlace (P.E s) × Unit)).nsmul (pow_ne_zero _ hq0)
  have hL_lat : ∀ l ∈ G.uniformisation.lattice, Q l ∈ G.uniformisation.lattice :=
    G.lattice ▸ (isHermitianAction_realLattice (P.E s) Unit).map_mem r
  have hr' : (r : P.E s) * star (r : P.E s) = (1 : ℕ) := by exact_mod_cast hr
  have hB_rot : B.pullForm Q = B := MarkedFrame.pullForm_rotation q_ℂ r hr
  have hχ_rot (l) (hl : l ∈ G.uniformisation.lattice) : χ (Q l) = χ l := by
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp (G.lattice ▸ hl)
    change χ (cmActionFock (P.E s) Unit r (realImage γ)) = _
    rw [cmActionFock_realImage, hχ _ (smul_mem_idealLattice (coe_mem_Ô r) hγ), hχ _ hγ,
      smul_comm q_ℂ (r : P.E s), semichar_finiteImage_smul_eq_pow hr', pow_one]
  have hM_par : M_ℂ.picClass.ParallelogramLaw := by
    rw [hM_cls, ← Pic.pull_picClass, Variety.pull_nsmul_eq_sq_smul hpar_ℂ q_ℂ]
    intro T x y
    have h := congrArg ((q_ℂ ^ 2) • ·) (hpar_ℂ x y)
    simp only [Pic.atPoint, map_nsmul, smul_add, smul_comm (2 : ℕ) (q_ℂ ^ 2)] at h ⊢
    exact h
  have hq_unit : IsUnit ((q_ℂ ^ 2 : ℕ) : ℂ) := Ne.isUnit (Nat.cast_ne_zero.mpr (pow_ne_zero 2 hq0))
  obtain ⟨R, _, hR_exp, hR_pic⟩ := exists_picard_symmetry_of_theta G.uniformisation H hM_emb hM_par
    hq_unit (MarkedFrame.dualLattice_lifts_of_pull hM_cls G.lattice hpar_ℂ) Q hL_lat hB_rot hχ_rot
  have hR_eq : R = r • 𝟙 Y := by
    have hsep := isSeparatingFamily_atGeneric_of_surjective G.uniformisation.surjective
    rw [atGeneric_eq] at hsep
    refine hsep.hom_ext fun z ↦ ?_
    rw [hR_exp z, G.uniformisation_cm r z, ModuleObj.comp_smul, Category.comp_id]
  rw [hR_eq] at hR_pic
  have hodd_ℂ : q_ℂ ^ 2 • (L_ℂ.picClass.pull (r • 𝟙 Y).left - L_ℂ.picClass) = 0 := by
    have h1 : (M_ℂ.pull (r • 𝟙 Y).left).picClass = M_ℂ.picClass := hR_pic
    rw [← Pic.pull_picClass, hM_cls, ← Pic.pull_picClass, Variety.pull_nsmul_eq_sq_smul hpar_ℂ q_ℂ,
      map_nsmul] at h1
    rw [smul_sub, h1, sub_self]
  have hdiff_ℂ : L_ℂ.picClass.pull (r • 𝟙 Y).left - L_ℂ.picClass = 0 := by
    have hq_odd : q_ℂ ^ 2 = 2 * (q_ℂ ^ 2 / 2) + 1 := by
      have : q_ℂ % 2 = 1 := by dsimp only [q_ℂ]; omega
      have : (q_ℂ * q_ℂ) % 2 = 1 := by rw [Nat.mul_mod, this]
      rw [sq]; omega
    let D := L_ℂ.picClass.pull (r • 𝟙 Y).left - L_ℂ.picClass
    change D = 0
    have h1 : (2 * (q_ℂ ^ 2 / 2) + 1) • D = 0 := by rwa [← hq_odd]
    rw [add_smul, one_smul, mul_comm, mul_smul, htwo_ℂ, smul_zero, zero_add] at h1
    exact h1
  -- Descend `diff = 0` from `Y` over `Spec ℂ` to `G.principal.group` over `Spec (𝓞 K)`!
  let diff : Pic G.principal.group.left :=
    G.principal.line.picClass.pull (r • 𝟙 G.principal.group).left - G.principal.line.picClass
  have hzero : diff.pull (0 : 𝟙_ (Over (Spec (of (𝓞 K)))) ⟶ G.principal.group).left = 0 := by
    change (G.principal.line.picClass.pull (r • 𝟙 G.principal.group).left - G.principal.line.picClass).pull
      (0 : 𝟙_ _ ⟶ G.principal.group).left = 0
    rw [map_sub, ← Pic.pull_comp, ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id, smul_zero, sub_self]
  have hcomm_r : (r • 𝟙 Y).left ≫ π_ℂ = π_ℂ ≫ (r • 𝟙 G.principal.group).left := by
    have h1 : f_ℂ.pointEquiv (r • 𝟙 Y) = r • f_ℂ.pointEquiv (𝟙 Y) := map_smul f_ℂ.pointEquiv r (𝟙 Y)
    have h2 : f_ℂ.pointEquiv (𝟙 Y) ≫ (r • 𝟙 G.principal.group) = r • f_ℂ.pointEquiv (𝟙 Y) := by
      rw [ModuleObj.comp_smul, Category.comp_id]
    have h3 := congrArg Over.Hom.left (h1.trans h2.symm)
    simpa only [f_ℂ.pointEquiv_apply, Over.map_obj_left, Over.map_map_left, Over.comp_left,
      Over.id_left, Category.id_comp] using h3
  have hfib : diff.pull π_ℂ = 0 := by
    change (G.principal.line.picClass.pull (r • 𝟙 G.principal.group).left - G.principal.line.picClass).pull π_ℂ = 0
    rw [map_sub, ← Pic.pull_comp, ← hcomm_r, Pic.pull_comp]
    simpa only [L_ℂ, Pic.pull_picClass] using hdiff_ℂ
  have hvanish : diff = 0 :=
    Pic.eq_zero_of_pull_abelian_fibre_eq_zero (η.comp (algebraMap (𝓞 K) K))
      (K.val.injective.comp (IsFractionRing.injective (𝓞 K) K)) G.principal.group
      (IsPullback.of_hasPullback G.principal.group.hom (complexBase η)) hzero hfib
  rw [← Pic.pull_picClass]
  exact sub_eq_zero.mp hvanish

/-- **ZERO-`IsProjEmbedding` discharge of `M.HasMarkedEndpointSections` (`C/END-11`) from
`G.HasIntegralMarkedTangents` ALONE!**
Uses Lefschetz basepoint-freeness (`V₂.pow 2` for `p ≠ 2`, `V₃.pow 3` for `p = 2` — ZERO global
or local projective embedding `N₀`!), `picClass_pull_rotation`, and
`New.Parameters.hasMarkedEndpointSections_of_linearSystem_and_integralLie`! -/
theorem markedEndpointSections_of_integralMarkedTangents
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] {M : ERH.ThetaModel P s}
    (G : MarkedPrincipalCMStage P s M.K)
    (hVac : P.HasIntegralVacuum)
    (integ : G.HasIntegralMarkedTangents (T := M))
    {δ : 𝓞 P.F} (hδ : δ ≠ 0) :
    M.HasMarkedEndpointSections (p := p) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) := by
  let _ : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let _ : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
  let η := M.K.val.toRingHom
  let powers := G.hasMarkedThetaPowers P s
  let par := G.parallelogram
  let cube_fib := G.principal.cubeLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers
  let A := (Over.pullback (integralBase η p)).obj G.principal.group
  let π : A.left ⟶ G.principal.group.left :=
    ((Over.mapPullbackAdj (integralBase η p)).counit.app G.principal.group).left
  let L : LineBundle A.left G.principal.chart := G.principal.line.pull π
  let f_p := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) (integralBase η p)
  have hpar_p : L.picClass.ParallelogramLaw := f_p.parallelogram_pull _ par
  have hrosati {B : Over (Spec (of (𝓞 M.K)))} (b : 𝓞 (P.E s)) (x y : B ⟶ G.principal.group) :
      G.principal.line.picClass.pairing (b • x) y = G.principal.line.picClass.pairing x (star b • y) :=
    G.principal.rosati_of_markedThetaPowers P s G.uniformisation G.lattice powers G.uniformisation_cm b x y
  have hrosati_p {B : Over (Spec (of (embValRing (p := p))))} (b : 𝓞 (P.E s)) (x y : B ⟶ A) :
      L.picClass.pairing (b • x) y = L.picClass.pairing x (star b • y) := by
    rw [← Pic.pull_picClass, f_p.pairing_pull, f_p.pairing_pull, map_smul, map_smul, hrosati]
  have hrot_L (r : 𝓞 (P.E s)) (hr : r * star r = 1) : (L.pull (r • 𝟙 A).left).picClass = L.picClass := by
    have hcomm : (r • 𝟙 A).left ≫ π = π ≫ (r • 𝟙 G.principal.group).left := by
      have h1 : f_p.pointEquiv (r • 𝟙 A) = r • f_p.pointEquiv (𝟙 A) := map_smul f_p.pointEquiv r (𝟙 A)
      have h2 : f_p.pointEquiv (𝟙 A) ≫ (r • 𝟙 G.principal.group) = r • f_p.pointEquiv (𝟙 A) := by
        rw [ModuleObj.comp_smul, Category.comp_id]
      have h3 := congrArg Over.Hom.left (h1.trans h2.symm)
      simpa only [f_p.pointEquiv_apply, Over.map_obj_left, Over.map_map_left, Over.comp_left,
        Over.id_left, Category.id_comp] using h3
    change ((G.principal.line.pull π).pull (r • 𝟙 A).left).picClass = (G.principal.line.pull π).picClass
    rw [← LineBundle.pull_comp, hcomm, LineBundle.pull_comp, ← Pic.pull_picClass,
      G.picClass_pull_rotation (p := p) r hr, Pic.pull_picClass]
  obtain ⟨⟨r₂, V₂_raw, hV₂, linV₂⟩, ⟨r₃, V₃_raw, hV₃, linV₃⟩⟩ :=
    ERH.GeometricSuppliers.exists_linearSystem_two_and_three_of_principal G.principal cube_fib par p
  have hL_eq : (placeLine η (G.principal.model par) p 1).picClass = L.picClass := by
    change ((G.principal.line.pow 1).pull π).picClass = (G.principal.line.pull π).picClass
    rw [← Pic.pull_picClass, LineBundle.picClass_pow, one_smul, Pic.pull_picClass]
  have hlin_pow : ∀ {κ : Type} {V : LineBundle A.left κ}, V.IsLinearSystem →
      ∀ n : ℕ, (V.pow n).IsLinearSystem := fun hV n ↦ LineBundle.IsLinearSystem.pi fun _ ↦ hV
  let proj := (exists_integralReadingProjection (R := 𝓞 (P.E s)) η (G.principal.model par) p).choose_spec.1
  let U := uniformisationOfComplexFibre proj G.uniformisation
  have hpoint (w : P.Φ s × Unit → ℂ) : atGeneric U.expMap w ≫ π = G.chart.point w := by
    have hproj :=
      (exists_integralReadingProjection (R := 𝓞 (P.E s)) η (G.principal.model par) p).choose_spec.2
    have hstep : atGeneric U.expMap w ≫ π =
        atGeneric G.uniformisation.expMap w ≫
          ((Over.mapPullbackAdj (complexBase η)).counit (G.principal.model par).group).left := by
      rw [uniformisationOfComplexFibre_generic proj G.uniformisation]
      exact (Category.assoc (atGeneric G.uniformisation.expMap w) _ _).trans
        (congrArg (atGeneric G.uniformisation.expMap w ≫ ·) hproj)
    rw [hstep]; exact (Category.id_comp _).symm
  have hlands (w : P.Φ s × Unit → ℂ) (i : G.principal.chart) :
      LandsIn (atGeneric U.expMap w) (L.opens i) ↔ LandsIn (G.chart.point w) (G.principal.line.opens i) :=
    landsIn_preimage.trans (hpoint w ▸ Iff.rfl)
  let F : AppellHumbertLine.CoverFrame (atGeneric U.expMap) L :=
    { value := G.chart.basis
      nonzero := fun w i hi ↦ G.chart.nonzero w i ((hlands w i).mp hi)
      analytic := fun w i hi ↦ G.chart.analytic w i ((hlands w i).mp hi)
      transition := fun w i j hi hj ↦ by
        change G.chart.basis w i * G.principal.line.transition i j _ (atGeneric U.expMap w ≫ π) = _
        rw [hpoint]
        exact G.chart.transition w i j ((hlands w i).mp hi) ((hlands w j).mp hj) }
  have hlie : ∀ j : P.Φ s × Unit, New.MarkedFrame.IsIntegralLieVector U (Pi.single j (M.s_upper j.1)) := by
    intro j
    obtain ⟨x, hx, jet⟩ := integ j
    apply integralLieVector_of_integral_tangent η U _ x hx
    have project (a : P.Φ s × Unit → ℂ) :
        atGeneric U.expMap a ≫ π = ((G.geometricChart (TM := M)).chart.expMap a).left :=
      chosenReading_exp_projection (R := 𝓞 (P.E s)) η (G.principal.model par) p G.uniformisation a
    change IsJet (fun a ↦ atGeneric U.expMap a ≫ π) 0 _ _
    simp_rw [project]
    exact jet
  obtain ⟨d_rel, hsmooth_D⟩ := IsAbelianScheme.exists_relativeDimension_numberRing G.principal.group
  have : SmoothOfRelativeDimension d_rel G.principal.group.hom := hsmooth_D
  have hsmooth_A : SmoothOfRelativeDimension d_rel A.hom :=
    inferInstanceAs (SmoothOfRelativeDimension d_rel (Limits.pullback.snd G.principal.group.hom _))
  have hδ_E : algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 P.F) (𝓞 (P.E s)))).mpr hδ
  have run_with : ∀ {ι : Type} [Finite ι] {q : ℕ} (hq : p.Coprime q)
      (N : LineBundle A.left ι) (hN_lin : N.IsLinearSystem)
      (hN_cls : N.picClass = (L.pull (q • 𝟙 A).left).picClass),
      M.HasMarkedEndpointSections (p := p) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) := by
    intro ι _ q hq N hN_lin hN_cls
    obtain ⟨θ, χ, ⟨H⟩, hχ⟩ := F.exists_markedThetaCoords U G.lattice
      (fun γ hγ w i hi ↦ G.chart.automorphy γ hγ w i ((hlands w i).mp hi)) hN_lin q hN_cls
    obtain ⟨i, hi⟩ := N.exists_landsIn (atGeneric U.expMap 0)
    obtain ⟨η_θ, ⟨⟨normalized⟩, _⟩, _⟩ := H.existsUnique_normalizedAt U.holomorphicAt U.atGeneric_add_of_mem hi
    have hrot_N (r : 𝓞 (P.E s)) (hr : r * star r = 1) : (N.pull (r • 𝟙 A).left).picClass = N.picClass := by
      rw [← Pic.pull_picClass, hN_cls, ← Pic.pull_picClass, Variety.pull_nsmul_eq_sq_smul hpar_p q,
        map_nsmul, Pic.pull_picClass, hrot_L r hr]
    exact New.Parameters.hasMarkedEndpointSections_of_linearSystem_and_integralLie M hVac normalized
      G.lattice hq hN_cls hpar_p hχ (uniformisationOfComplexFibre_smul proj G.uniformisation _ G.uniformisation_cm)
      hrosati_p hrot_N hsmooth_A hlie hδ_E
  let V₂ : LineBundle A.left (Fin r₂) := V₂_raw
  let V₃ : LineBundle A.left (Fin r₃) := V₃_raw
  by_cases hp2 : p = 2
  · have hq3 : p.Coprime 3 := by subst hp2; decide
    refine run_with hq3 (V₃.pow 3) (hlin_pow linV₃ 3) ?_
    rw [← Pic.pull_picClass, Variety.pull_nsmul_eq_sq_smul hpar_p 3, LineBundle.picClass_pow]
    change 3 • V₃_raw.picClass = 3 ^ 2 • L.picClass
    rw [hV₃, hL_eq]
    exact (mul_smul 3 3 L.picClass).symm
  · have hq2 : p.Coprime 2 := hp.out.coprime_iff_not_dvd.2 fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)
    refine run_with hq2 (V₂.pow 2) (hlin_pow linV₂ 2) ?_
    rw [← Pic.pull_picClass, Variety.pull_nsmul_eq_sq_smul hpar_p 2, LineBundle.picClass_pow]
    change 2 • V₂_raw.picClass = 2 ^ 2 • L.picClass
    rw [hV₂, hL_eq]
    exact (mul_smul 2 2 L.picClass).symm

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage
