-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.RationalAutomorphy
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.DegreeTwoCharacters
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.FourthMoments
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.LarsenAlternative
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.RankTwo
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.TraceZeroMatrices
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.UpperHalfPlane

open NumberField Filter Polynomial
open GaussianFoundations LanglandsGroupTheory FiniteCoverTheory.Statement
open ModelCorollaries.Statement (Corresponds)
open FiniteCoverTheory.Forms (atCoset unitExp)

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.RationalAutomorphy
open GeneralLinearForms.Link GeneralLinearForms.Link.ST
variable {M : ℕ} {χ : DirichletCharacter ℂ M}

theorem deltaForm_of {b : ℕ → ℂ} {w : ℕ} {s} (pos : 0 < M) (h : HasAdelicForm χ (fun p => (√(p : ℝ) : ℂ) ^ w * b p) w s) : ∃ g : RankTwoForms.Statement.Eigenform ℚ,
    (∀ᶠ v in cofinite, satake g v = sys (roots χ b) v) ∧ FiniteDet (satake g) ∧ (M = 1 → ¬SelfTwist (satake g) ∧ ∀ τ, HasExponents g.φ τ s (-s)) := by
  obtain ⟨g, ex, h⟩ := h
  have good : ∀ᶠ v : NumberFieldPrime ℚ in cofinite, g.α v * g.β v ≠ 0 ∧ g.α v + g.β v = b v.asIdeal.absNorm ∧ g.α v * g.β v = χ v.asIdeal.absNorm := by
    filter_upwards [(Automorphic.primeFactors g.level).eventually_cofinite_notMem] with v n
    replace n := mt (Automorphic.mem_primeFactors g.level_ne_bot).2 n
    have r := FiniteCoverTheory.Forms.AllPrimesCuspForms.ramanujan n
    have c := Half.coefficients ((h v).2 (mt (h v).1.2 n))
    exact ⟨norm_ne_zero_iff.1 (by simp [r]), c.1.trans (mul_div_cancel_left₀ _ (Half.sqrt_ne v w)), c.2⟩
  refine ⟨g, good.mono fun v ⟨n, a, m⟩ => ?_, ⟨M.totient, Nat.totient_pos.2 pos, good.mono fun v ⟨n, a, m⟩ => ?_⟩, fun e => ?_⟩
  · rw [sys, roots, ← a, ← m, show X ^ 2 - C (g.α v + g.β v) * X + C (g.α v * g.β v) = (X - C (g.α v)) * (X - C (g.β v)) by simp only [map_add, map_mul]; ring,
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C, Multiset.filter_eq_self.2 (by simpa [not_or] using n)]
    rfl
  · obtain ⟨u, hu⟩ : IsUnit (v.asIdeal.absNorm : ZMod M) := by_contra fun u => n (m.trans (MulChar.map_nonunit _ u))
    rw [show (satake g v).prod = χ u by rw [hu, ← m]; simp [satake], ← map_pow, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one, map_one]
  have top : g.level = ⊤ := by
    by_contra ne
    obtain ⟨P, max, le⟩ := Ideal.exists_le_maximal _ ne
    let v : NumberFieldPrime ℚ := ⟨P, max.isPrime, fun z => g.level_ne_bot (le_bot_iff.1 (z ▸ le))⟩
    exact (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm v).ne_one (Nat.dvd_one.1 (e ▸ (h v).1.1 (Ideal.dvd_iff_le.2 le)))
  refine ⟨?_, ex⟩
  rintro ⟨ψ, fr, t⟩
  have tw : ∀ᶠ v : NumberFieldPrime ℚ in cofinite, ψ.χ v.asIdeal ^ 2 = 1 := by
    filter_upwards [good, t] with v ⟨n, _⟩ t
    have p := congr(($t).prod)
    simp only [satake, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton] at p
    exact mul_right_cancel₀ n (by linear_combination -p)
  obtain ⟨ψ', u, same⟩ := st_unr ℚ g ψ top t
  have := st_dir ψ' ((same.and tw).mono fun v k => k.1 ▸ k.2)
  rw [u, Ideal.absNorm_top] at this
  obtain ⟨η, k⟩ := this
  refine fr (same.mono fun v e n => n ?_)
  rw [← e, ← k, Subsingleton.elim (v.asIdeal.absNorm : ZMod 1) 1, map_one]

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} (Λ : Labels N ℚ)

include Λ in
theorem deltaForm (hE : Equipped L) (a : IsAbsolute N)
    (hi : ∃ ι, FiniteCoverTheory.IsInfinite N ι) (w M : ℕ) (χ : DirichletCharacter ℂ M) (b : ℕ → ℂ) (hw : 0 < w) (pos : 0 < M) (h : FiniteCoverTheory.Statement.HasAdelicForm χ (fun p => (√(p : ℝ) : ℂ) ^ w * b p) w ((w : ℂ) / 2)) : ∃ ρ : Rep Z 2, (∀ t, ρ (Z.real t) = 1) ∧
    (∀ᶠ p in cofinite, (ρ (frob N p)).1.charpoly.roots = roots χ b p) ∧ (M = 1 → ∀ s : Matrix.unitaryGroup (Fin 2) ℂ, s.1.det = 1 → s ∈ Set.range ρ) := by
  obtain ⟨g, e, fin, one⟩ := deltaForm_of pos h
  obtain ⟨ρ, irr, cor⟩ := (st_two Λ hE a).2 g
  obtain ⟨t, σ, still, cs, sq, z⟩ := st_norm Λ _ ρ _ irr cor
  obtain rfl := z fin
  rw [show tw (satake g) 0 = satake g from funext fun v => by simp [tw]] at cs
  refine ⟨σ.comp (into Λ), fun t => still _ t rfl, (corr Λ _ _).1 ((cs.and e).mono fun v k => ⟨k.1.1, fun u f => (k.1.2 u f).trans k.2⟩), fun m s hs => ?_⟩
  obtain ⟨ι, i⟩ := hi
  have fourth : Fourth (satake g) :=
    (satoTateMoments_holds Λ 2 ρ _ irr cor).2 2 2
      (Chars.fourth irr (RankTwo.no_twist (st_two Λ hE a) cor (one m).1))
  have ne : (w : ℂ) / 2 ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.2 hw.ne') (by norm_num)
  obtain ⟨G, lw, mem⟩ := st_law Λ Unit (fun _ => 2) (fun _ => σ) _ fun _ => ⟨still, cs⟩
  have full : Full (fun _ : Unit => 2) G := by
    refine st_larsen _ (st_proj _) G lw.1 (mixedFourthMoments_holds _ ℚ _ G lw (fun _ => fourth) Subsingleton.pairwise) fun _ => ?_
    obtain ⟨g, z, ns⟩ := delta_nonScalar Λ ι hE a i (f := g)
      (fun _ => (w : ℂ) / 2) (fun _ => -((w : ℂ) / 2)) (one m).2 cor
      (fun eq => ne (by linear_combination (1 / 2) * congrFun eq (algebraMap ℚ ℂ)))
    have c : Continuous unitExp := Units.isEmbedding_val₀.continuous_iff.2 Complex.continuous_exp
    refine ⟨fun r _ => σ (atCoset Λ ι g (unitExp (r * z))), ⟨continuous_pi fun j => σ.continuous.comp ((atCoset Λ ι g).continuous.comp
      (c.comp (by fun_prop))), fun r s => funext fun j => ?_⟩, fun r => (mem _).2 ⟨_, rfl⟩, ?_⟩
    · have : unitExp ((r + s : ℝ) * z) = unitExp (r * z) * unitExp (s * z) := Units.ext (by simp [unitExp, add_mul, Complex.exp_add])
      simp only [this, map_mul, Pi.mul_apply]
    · rw [scalar_iff_traceNormSq_eq] at ns ⊢
      simpa only [Complex.ofReal_one, one_mul, sq] using ns
  obtain ⟨u, hu⟩ := (mem _).1 (full (fun _ => s) fun _ => hs)
  exact ⟨u, (congrFun hu ()).symm⟩

end GeneralLinearForms.ClassicalNewforms.RationalAutomorphy
