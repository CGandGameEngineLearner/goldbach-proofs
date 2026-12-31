-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.AdelicLift
import GaussianModel.MaassForms.Automorphic.AdelicLift.HeckeOperators

noncomputable section
namespace Automorphic.Example
open NumberField Matrix.GeneralLinearGroup RankTwoForms.Statement Function Rat.HeightOneSpectrum
open GaussianFoundations.Ideles hiding real level continuous_real
open Maass.Automorphic.Lift (heckeSum)
open scoped AdeleRing MatrixGroups UpperHalfPlane

section
variable {k : Type} [Field k]

def row (x : Option k) : Matrix (Fin 2) (Fin 2) k := x.elim !![0, 0; 0, 1] fun b => !![1, b; 0, 0]

def column (y : Option k) : Matrix (Fin 2) (Fin 2) k := y.elim !![1, 0; 0, 0] fun b => !![0, b; 0, 1]

theorem exists_pairing {M : Matrix (Fin 2) (Fin 2) k} (h : M.det ≠ 0) : ∃ e : Option k → Option k, Injective e ∧ ∀ y, row (e y) * M * column y = 0 := by
  let r (x : Option k) (s t : k) := x.elim t (s + · * t)
  let c (y : Option k) (i) := y.elim (M i 0) (M i 0 * · + M i 1)
  have (s t : k) : ∃ x, r x s t = 0 := by
    by_cases z : t = 0
    exacts [⟨none, z⟩, ⟨some (-s / t), by simp [r, z]⟩]
  choose e z using fun y => this (c y 0) (c y 1)
  rw [Matrix.det_fin_two] at h
  refine ⟨e, fun y y' q => ?_, fun y => ?_⟩ <;> have a := z y
  · have b := z y'
    rw [q] at a; clear q z
    generalize e y' = x at a b
    cases x <;> cases y <;> cases y' <;> simp only [r, c, Option.elim] at a b <;> grind
  · clear z; generalize e y = x at a
    rw [M.eta_fin_two]
    cases x <;> cases y <;> simp [r, c, row, column, ← Matrix.ext_iff] at a ⊢ <;> linear_combination a

end

def digit {F : Type} [Field F] [NumberField F] (v : Place F) : 𝓞 F →+* v.adicCompletion F := algebraMap ..

theorem tower {F : Type} [Field F] [NumberField F] (v : Place F) (x : 𝓞 F) : digit v x = algebraMap F _ x := IsScalarTower.algebraMap_apply ..

variable (v : Place ℚ)

theorem pnorm_rat : pnorm v = primesEquiv v := by
  rw [pnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr ((Ideal.quotientEquiv _ _ (Rat.IsIntegralClosure.intEquiv _) (span_natGenerator v)).trans
    (Int.quotientSpanNatEquivZMod _)).toEquiv).trans (Nat.card_zmod _)

theorem prime_pnorm : (pnorm v).Prime := pnorm_rat v ▸ (primesEquiv v).2

scoped instance instFactPrimePnormRat : Fact (pnorm v).Prime := ⟨prime_pnorm v⟩

theorem eq_span : v.asIdeal = .span {(pnorm v : 𝓞 ℚ)} := by
  have := congrArg (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm) (span_natGenerator v)
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_symm, Ideal.comap_map_of_bijective _ (RingEquiv.bijective _)] at this
  rw [pnorm_rat]; exact this.symm

variable {v} {ϖ : (v.adicCompletion ℚ)ˣ}

theorem ev_self : ev v (atFin v ϖ).1 = ϖ := congrArg Units.val (fin_self ϖ)

theorem ev_other {w} (h : w ≠ v) : ev w (atFin v ϖ).1 = 1 := congrArg Units.val (fin_ne h ϖ)

theorem norm_self (h : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) : ‖ev v (atFin v ϖ).1‖ = (pnorm v : ℝ)⁻¹ := by rw [ev_self, norm_eq_zpow h, zpow_neg_one]

theorem norm_prime (h : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) (w) : ‖ev w (rat (pnorm v))‖ = ‖ev w (atFin v ϖ).1‖ := by
  rw [rat, ev_algebraMap, ← map_natCast (algebraMap (𝓞 ℚ) ℚ)]
  obtain rfl | n := eq_or_ne w v
  · rw [ev_self, norm_eq_zpow h]; apply norm_eq_zpow
    rw [valued_algebraMap, w.valuation_of_algebraMap, w.intValuation_singleton (Nat.cast_ne_zero.2 (prime_pnorm w).ne_zero) (eq_span w)]
  · rw [ev_other n, norm_one]
    refine (norm_int_le w _).eq_of_not_lt fun l => n ?_
    rw [norm_int_lt_iff, ← Ideal.span_singleton_le_iff_mem, ← eq_span] at l
    exact IsDedekindDomain.HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top l).symm

open Classical in
theorem ev_adeleAt (x) : ev v (adeleAt v x) = x := Pi.single_eq_same (M := fun w : Place ℚ => w.adicCompletion ℚ) v x

open Classical in
theorem adeleAt_mem {x} (h : ‖x‖ ≤ 1) : adeleAt v x ∈ integral ℚ := fun w => by
  obtain rfl | n := eq_or_ne w v
  · rwa [ev_adeleAt]
  · rw [show ev w (adeleAt v x) = 0 from Pi.single_eq_of_ne (M := fun w : Place ℚ => w.adicCompletion ℚ) n x]; simp

variable (v)

theorem exists_graph : ∃ R : Subring (𝔸[ℚ] × ZMod (pnorm v)), (∀ x, x ∈ integral ℚ ↔ ∃ n, (x, n) ∈ R) ∧ ∀ x n, (x, n) ∈ R → (n = 0 ↔ ‖ev v x‖ < 1) := by
  have := Fact.mk (primesEquiv v).2
  have e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod (pnorm v) :=
    ((IsLocalRing.ResidueField.mapEquiv (adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans PadicInt.residueField).trans
      (ZMod.ringEquivCongr (pnorm_rat v).symm)
  let r : integral ℚ →+* v.adicCompletionIntegers ℚ := (ev v).restrict _ _ fun _ h => mem_integers.2 (h v)
  refine ⟨((integral ℚ).subtype.prod (e.toRingHom.comp ((IsLocalRing.residue _).comp r))).range, fun x => ⟨fun h => ⟨_, ⟨x, h⟩, rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨n, y, k⟩; obtain ⟨rfl, -⟩ := Prod.mk.inj k; exact y.2
  · rintro x n ⟨y, k⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
    exact e.map_eq_zero_iff.trans ((IsLocalRing.residue_eq_zero_iff _).trans ((Valuation.mem_maximalIdeal_iff _ _).trans Valued.toNormedField.norm_lt_one_iff.symm))

def classical (x : Option (ZMod (pnorm v))) : GL (Fin 2) ℚ :=
  mkOfDetNeZero (x.elim !![pnorm v, 0; 0, 1] fun b => !![1, b.val; 0, pnorm v]) (by cases x <;> simp [(prime_pnorm v).ne_zero])

theorem det_classical (x) : (classical v x).1.det = pnorm v := by cases x <;> simp [classical]

variable {v} {f : ℍ → ℂ} (modular : ∀ (s : SL(2, ℤ)) z, f (s • z) = f z) (unif : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ))
include modular unif

end Automorphic.Example
