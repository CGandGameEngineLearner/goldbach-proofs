import ResearchSupport.DeltaGln.DeltaNormal
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.CompleteLFunction
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.EigenformParameter
import Mathlib.NumberTheory.ModularForms.LFunction
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SymmetricRoots

/-!
Level-one Δ. Use the previously proved Mordell recurrence, the classical
adelic dictionary from gln and the weight-twelve FE pair in Mathlib.
The Euler product argument is from gln CompleteLFunction, lines 11–88.
-/
set_option autoImplicit false
noncomputable section
namespace GoldbachGL.Rational
open GeneralLinearForms GeneralLinearForms.ClassicalNewforms
open UpperHalfPlane hiding I
open CongruenceSubgroup DeltaEuler
open scoped Classical

/- The community proof supplies the actual Fourier coefficients, including
   the factor p^11. We convert its transform into the level-one convention
   used by FiniteCoverTheory before applying the normalization lemma. -/
open scoped MatrixGroups in
private theorem mordellEigenform :
    ∃ f : CuspForm (Gamma1 1) 12,
      FiniteCoverTheory.Statement.IsHolomorphicEigenform
        (1 : DirichletCharacter ℂ 1) f MordellHecke.a := by
  have lev : Gamma1 1 = CongruenceSubgroup.Gamma 1 := by
    rw [Gamma_one_top]
    exact top_unique fun A _ => (Gamma1_mem _ A).2
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have cusp : ∃ f : CuspForm (Gamma1 1) 12, ⇑f = ModularForm.discriminant := by
    rw [lev, Gamma_one_coe_eq_SL]
    exact ⟨CuspForm.discriminant, CuspForm.coe_discriminant⟩
  obtain ⟨f, hf⟩ := cusp
  have triv (u : ZMod 1) : (1 : DirichletCharacter ℂ 1) u = 1 := by
    rw [Subsingleton.elim u 1, map_one]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro γ _ z
    have ht := SlashInvariantForm.slash_action_eqn' (Γ := 𝒮ℒ) (k := 12)
      CuspForm.discriminant (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩ z
    change ModularForm.discriminant (γ • z) =
      (((γ 1 0 : ℝ) : ℂ) * z + ((γ 1 1 : ℝ) : ℂ)) ^ (12 : ℤ) *
        ModularForm.discriminant z at ht
    simpa only [hf, triv, one_mul, Complex.ofReal_intCast] using ht
  · intro hz
    have h0 : f UpperHalfPlane.I = 0 :=
      congrArg (fun g : CuspForm (Gamma1 1) 12 => g UpperHalfPlane.I) hz
    rw [hf] at h0
    exact ModularForm.discriminant_ne_zero _ h0
  · intro p hp _ z
    letI : NeZero p := ⟨hp.ne_zero⟩
    have he : MordellHecke.heckeSum p MordellHecke.D z =
        MordellHecke.a p * ModularForm.discriminant z := by
      apply (MordellHecke.expansionD hp z).unique
      simpa only [MordellHecke.fourierRecurrence hp, mul_assoc, MordellHecke.D,
        ofComplex_apply] using (MordellHecke.atD z z.im_pos).mul_left (MordellHecke.a p)
    rw [MordellHecke.heckeSum_eq_range hp, mul_comm ((p : ℂ)⁻¹), ← div_eq_mul_inv] at he
    simpa only [hf, triv, one_mul, MordellHecke.D,
      show (12 : ℤ) - 1 = ((11 : ℕ) : ℤ) by decide, zpow_natCast] using he

/- Analytic continuation and the functional equation come from Mathlib's
   strong FE pair. The only real-axis identity needed is at positive t. -/
section DeltaMellin
open Complex MeasureTheory
open scoped MatrixGroups ComplexConjugate
open GeneralLinearForms.ClassicalNewforms.NewformCompleteLFunction

private def deltaLambda : ℂ → ℂ :=
  ModularForm.Λ (Γ := 𝒮ℒ) (k := 12) (by decide) CuspForm.discriminant

private theorem deltaLambda_diff : Differentiable ℂ deltaLambda :=
  CuspForm.differentiable_Λ (Γ := 𝒮ℒ) (k := 12) (by decide) CuspForm.discriminant

private theorem deltaLambda_flip (s : ℂ) : deltaLambda (12 - s) = deltaLambda s := by
  let P := ModularForm.weakFEPair (Γ := 𝒮ℒ) (k := 12) (by decide) CuspForm.discriminant
  have strong : IsStrongFEPair P :=
    CuspForm.isStrongFEPair (Γ := 𝒮ℒ) (k := 12) (by decide) CuspForm.discriminant
  have gf : P.g = P.f := by
    funext t
    exact congrFun (SlashInvariantForm.slash_action_eqn (Γ := 𝒮ℒ) (k := 12)
      CuspForm.discriminant (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S)
      ⟨ModularGroup.S, rfl⟩) (ofComplex (I * t))
  have eq : P.symm.Λ = P.Λ := by rw [strong.symm_Λ_eq, strong.Λ_eq, gf]
  have hk : (P.k : ℂ) = 12 := by
    change (((12 : ℤ) : ℝ) : ℂ) = 12
    norm_num
  have he : P.ε = 1 := by
    change I ^ ((12 : ℕ) : ℤ) = 1
    rw [zpow_natCast, show (12 : ℕ) = 2 * 6 by decide, pow_mul, I_sq]
    norm_num
  have h := P.functional_equation s
  rw [eq, hk, he, one_smul] at h
  exact h

private theorem delta_axis_real (t : ℝ) (ht : 0 < t) :
    conj (MordellHecke.D (I * t)) = MordellHecke.D (I * t) := by
  have q : conj (Function.Periodic.qParam 1 (I * t)) =
      Function.Periodic.qParam 1 (I * t) := by
    rw [Function.Periodic.qParam, ofReal_one, div_one, ← exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, conj_I, conj_ofReal]
    ring
  have a (j : ℕ) : conj (MordellHecke.a j) = MordellHecke.a j := by
    rw [← tau_fourier]
    simp
  have h := MordellHecke.atD (I * t) (by simpa using ht)
  symm
  apply h.unique
  simpa only [map_mul, map_pow, q, a] using Complex.hasSum_conj'.2 h

private theorem deltaLambda_real (s : ℂ) :
    conj (deltaLambda (conj s)) = deltaLambda s := by
  unfold deltaLambda
  rw [CuspForm.Λ_eq_mellin, ← mellin_conj]
  unfold mellin
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  exact congrArg (fun z : ℂ => (t : ℂ) ^ (s - 1) • z) (delta_axis_real t ht)

private theorem delta_series {s : ℂ} (hs : 7 < s.re) :
    HasSum (LSeries.term MordellHecke.a s) (deltaLambda s * (2 / Gammaℂ s)) := by
  have h₀ : s ≠ 0 := by intro e; rw [e, zero_re] at hs; norm_num at hs
  have h := CuspForm.hasSum_L (Γ := 𝒮ℒ) (k := 12) (by decide)
    CuspForm.discriminant (s := s) (by norm_num <;> linarith)
  rw [Subgroup.strictWidthInfty_SL2Z, ofReal_one, one_cpow, one_mul,
    ModularForm.L_apply_of_ne_zero _ _ h₀] at h
  exact h.congr_fun fun n => LSeries.term_of_ne_zero' h₀ MordellHecke.a n

end DeltaMellin

/- The rank-two theorem is used only for the local norm here. The entire
   function and the reflection identity are the ones proved in Mathlib. -/
section DeltaFunctional
open Complex
open scoped MatrixGroups ComplexConjugate
open GeneralLinearForms.ClassicalNewforms.NewformCompleteLFunction
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial)

theorem delta_adelic : DeltaAdelic glnTrace := by
  obtain ⟨f, h⟩ := mordellEigenform
  have first : MordellHecke.a 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  have unscale : (fun n : ℕ => (Real.sqrt n : ℂ) ^ 11 * glnTrace n) =
      MordellHecke.a := by
    funext n
    by_cases hn : n = 0
    · subst n
      simp [first]
    · unfold glnTrace
      exact mul_div_cancel₀ _ (pow_ne_zero _ (ofReal_ne_zero.2
        (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))).ne'))
  unfold DeltaAdelic
  rw [unscale]
  exact FiniteCoverTheory.Rational.dictionary.holomorphic 1 one_pos 1 11 f _ h

theorem delta_unit (p : Nat.Primes) :
    ∀ z ∈ roots (1 : DirichletCharacter ℂ 1) glnTrace p, ‖z‖ = 1 := by
  obtain ⟨g, -, h⟩ := delta_adelic
  obtain ⟨i, hi⟩ := RationalAutomorphy.place
  let v := i p
  have ep : v.asIdeal.absNorm = (p : ℕ) := (hi p).1
  have nd : ¬v.asIdeal.absNorm ∣ 1 := by rw [ep]; exact p.2.not_dvd_one
  have r := FiniteCoverTheory.Forms.AllPrimesCuspForms.ramanujan
    (f := g) (v := v) (mt (h v).1.1 nd)
  have c := GeneralLinearForms.Link.ST.Half.coefficients ((h v).2 nd)
  have t : g.α v + g.β v = glnTrace v.asIdeal.absNorm :=
    c.1.trans (mul_div_cancel_left₀ _ (GeneralLinearForms.Link.ST.Half.sqrt_ne v 11))
  have d := c.2
  rw [ep] at t d
  rw [Symm.roots_of (1 : DirichletCharacter ℂ 1) glnTrace t d]
  intro z hz
  have m := (Multiset.mem_filter.1 hz).1
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
  rcases m with rfl | rfl
  · exact r.1
  · exact r.2

private theorem prime_scale (p : ℕ) :
    (p : ℂ) ^ ((11 : ℂ) / 2) = (Real.sqrt p : ℂ) ^ 11 := by
  have h := Complex.ofReal_cpow (show (0 : ℝ) ≤ p by positivity) (11 / 2)
  have r : (p : ℝ) ^ ((11 : ℝ) / 2) = Real.sqrt p ^ 11 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    exact congrArg (fun y : ℝ => (p : ℝ) ^ y) (by norm_num : (11 : ℝ) / 2 = (1 / 2 : ℝ) * (11 : ℕ))
  rw [r] at h
  push_cast at h
  exact h.symm

private theorem normalizeFactor (a X : ℂ) {r : ℂ} (hr : r ≠ 0) :
    1 - a / r * X + 1 * X^2 = 1 - a * (X / r) + r * r * (X / r)^2 := by
  field_simp
  <;> ring

private theorem delta_euler_factor (s : ℂ) (p : Nat.Primes) :
    (eulerFactorPolynomial (roots (1 : DirichletCharacter ℂ 1) glnTrace p)
        (((p : ℕ) : ℂ) ^ (-s)))⁻¹ =
    (1 - MordellHecke.a p * ((p : ℕ) : ℂ) ^ (-(s + 11 / 2)) +
      ((p : ℕ) : ℂ)^11 * (((p : ℕ) : ℂ) ^ (-(s + 11 / 2)))^2)⁻¹ := by
  have np : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have nr : (Real.sqrt (p : ℕ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 p.2.pos)).ne'
  have shift : ((p : ℕ) : ℂ) ^ (-(s + 11 / 2)) =
      ((p : ℕ) : ℂ) ^ (-s) / (Real.sqrt (p : ℕ) : ℂ)^11 := by
    rw [neg_add, cpow_add _ _ np, cpow_neg _ (11 / 2), prime_scale, div_eq_mul_inv]
  have sq : ((p : ℕ) : ℂ)^11 =
      (Real.sqrt (p : ℕ) : ℂ)^11 * (Real.sqrt (p : ℕ) : ℂ)^11 := by
    rw [← mul_pow, ← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), ofReal_natCast]
  have one : (1 : DirichletCharacter ℂ 1) (p : ℕ) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  rw [eulerFactorPolynomial, roots_prod, one, glnTrace, shift, sq]
  exact congrArg Inv.inv (normalizeFactor (MordellHecke.a p) (((p : ℕ) : ℂ) ^ (-s)) (pow_ne_zero 11 nr))

private theorem delta_euler {s : ℂ} (hs : 2 < s.re) :
    HasProd (fun p : Nat.Primes =>
      (eulerFactorPolynomial (roots (1 : DirichletCharacter ℂ 1) glnTrace p)
        (((p : ℕ) : ℂ) ^ (-s)))⁻¹)
      (deltaLambda (s + 11 / 2) * (2 / Gammaℂ (s + 11 / 2))) := by
  have hc : 7 < (s + 11 / 2).re := by
    rw [add_re, div_ofNat_re, re_ofNat]
    linarith
  have H := delta_series hc
  have value : LSeries MordellHecke.a (s + 11 / 2) =
      deltaLambda (s + 11 / 2) * (2 / Gammaℂ (s + 11 / 2)) := H.tsum_eq
  have first : MordellHecke.a 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one
  have recu (p m : ℕ) (hp : p.Prime) (_ : m ≠ 0) :
      MordellHecke.a (p * m) = MordellHecke.a p * MordellHecke.a m -
        if p ∣ m then (p : ℂ)^11 * MordellHecke.a (m/p) else 0 := by
    letI : NeZero p := ⟨hp.ne_zero⟩
    exact eq_sub_of_add_eq (MordellHecke.fourierRecurrence hp m)
  rw [← value]
  refine (euler (a := MordellHecke.a) (s := s + 11 / 2) (u := MordellHecke.a) (v := fun p : ℕ => (p : ℂ)^11)
    first recu H.summable).congr_fun (delta_euler_factor s)

theorem delta_equation : DeltaEquation glnTrace := by
  have shifts : (ArchimedeanType.hol 11).shifts 0 1 =
      ({11 / 2, 11 / 2 + 1} : Multiset ℂ) := by
    norm_num [ArchimedeanType.shifts, Multiset.range_succ]
  unfold DeltaEquation
  rw [shifts]
  refine ⟨⟨2, fun p => ⟨(roots_mem ..).1, fun z hz =>
      ⟨((roots_mem ..).2 z hz).1, ?_⟩⟩⟩, ?_, by norm_num, norm_one,
    0, fun s => 2 * deltaLambda (s + 11 / 2), ?_, ?_, ?_⟩
  · rw [delta_unit p z hz]
    apply Real.lt_sqrt_of_sq_lt
    rw [one_pow]
    exact_mod_cast p.2.one_lt
  · intro m hm
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> norm_num
  · have := deltaLambda_diff
    fun_prop
  · intro s
    rw [one_mul, map_mul, map_ofNat, show 1 - conj s + 11 / 2 =
        conj (1 - s + 11 / 2) by simp [map_ofNat], deltaLambda_real,
      show 1 - s + 11 / 2 = 12 - (s + 11 / 2) by ring, deltaLambda_flip]
  · intro s hs
    rw [invGammaFactor_eq_prod_inv]
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, ofReal_natCast,
      Nat.cast_one, ofReal_one, one_cpow, one_mul, div_one, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    rw [← add_assoc s (11 / 2) 1, Gammaℝ_mul_Gammaℝ_add_one]
    rw [show 2 * deltaLambda (s + 11 / 2) * (Gammaℂ (s + 11 / 2))⁻¹ =
        deltaLambda (s + 11 / 2) * (2 / Gammaℂ (s + 11 / 2)) by rw [div_eq_mul_inv]; ring]
    exact delta_euler hs

end DeltaFunctional

abbrev localRoots (m : ℕ) (p : ℕ) : Multiset ℂ :=
  symRoots (unitRoot (deltaAngle p)) m

theorem localRoots_card (m p : ℕ) : (localRoots m p).card = m + 1 := by
  simp [localRoots, symRoots]

theorem trace_from_unit_disc {p : ℕ} (hb : ‖glnTrace p‖ ≤ 2) :
    glnTrace p = 2 * (Real.cos (deltaAngle p) : ℂ) := by
  rw [glnTrace_eq, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs] at hb
  have b : |normalized p| ≤ 1 := by linarith
  rw [glnTrace_eq, deltaAngle, Real.cos_arccos (abs_le.mp b).1 (abs_le.mp b).2]

theorem identify_roots {b : ℕ → ℂ} {p : ℕ} (e : b p = glnTrace p)
    (u : ∀ z ∈ roots (1 : DirichletCharacter ℂ 1) b p, ‖z‖ ≤ 1) (m : ℕ) :
    sym m (roots (1 : DirichletCharacter ℂ 1) b p) = localRoots m p := by
  have h1 : (1 : DirichletCharacter ℂ 1) p = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  obtain ⟨x,y,hxy,-,r⟩ := Symm.roots_good (1 : DirichletCharacter ℂ 1) b
    (p:=p) (by rw [h1]; exact one_ne_zero)
  have hb : ‖glnTrace p‖ ≤ 2 := by
    rw [← e, ← hxy]
    have hx := u x (by rw [r]; simp)
    have hy := u y (by rw [r]; simp)
    linarith [norm_add_le x y]
  let z := unitRoot (deltaAngle p)
  have nz : z ≠ 0 := unitRoot_ne_zero _
  have hsum : z⁻¹ + z = b p := by
    rw [add_comm, e, trace_from_unit_disc hb]
    exact unitRoot_trace _
  have hprod : z⁻¹ * z = (1 : DirichletCharacter ℂ 1) p := (inv_mul_cancel₀ nz).trans h1.symm
  have hr : roots (1 : DirichletCharacter ℂ 1) b p = {z⁻¹,z} := by
    rw [Symm.roots_of (1 : DirichletCharacter ℂ 1) b (p:=p) hsum hprod]
    simp [nz]
  rw [hr, Symm.pair_range]
  change (Multiset.range (m+1)).map (fun j => z⁻¹ ^ j * z ^ (m-j)) =
    (Multiset.range (m+1)).map (fun j => z ^ (m-j) * z⁻¹ ^ j)
  exact congrArg (fun f : ℕ → ℂ => (Multiset.range (m+1)).map f) (funext fun j => mul_comm _ _)

end GoldbachGL.Rational
