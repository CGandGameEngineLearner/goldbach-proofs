import Mathlib
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr1

/-!
Division and grid fields on a platform abelian variety, with control of the
local different at primes where the adelic slack is trivial.

Port of OAI `ShaAV/Twist/Grid` and `ShaAV/Twist/Bounds` (`AV.inertiaGood`).
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Module

namespace AV

variable [SAV.MetricKit] (X : SAV.AV) [X.Standard] {F K : Amb} [NumberField F]
  [NumberField K] (d : X.Defined F) {m : ℕ}

/-- Inertia fixes prime-to-`p` division points (of the transported action) at
primes where the slack is trivial. -/
theorem inertiaGood {p : Nat.Primes} (good : ∀ e : Pad p, X.slack.toFun (.fin e) = 1) :
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.GAction.InertiaGood
      ((avToL X).auto (def_toL d)) p := by
  haveI := padsP
  haveI := algebraic' X d
  intro m prime e x hx g hg he
  have ge : F ≤ padAlg e := (le_alg F).trans (alg_le_padAlg _)
  have hrat : X.toPV.Rat (padAlg e) x := (auto_defined_of_le X d ge).mp hx
  rw [smul_sub, sub_eq_zero] at he
  have he' : m • X.toPV.act g.val x = m • x := he
  have hc : X.toPV.chord (.fin e) (X.toPV.act g.val x) x < 1 :=
    Met.Rat.chord_inertia hrat (d g.property).toStable hg
  exact Met.eq_of_nsmul_eq X (good e) ((W.v_nat_unit e m).mpr prime) he' hc

variable [SAV.TorusKit]

theorem exists_division_field (d : X.Defined F) (h : F ≤ K) (pos : 0 < m)
    {x : X.pts} (hx : X.toPV.Rat K (m • x)) :
    ∃ (L : Amb) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ m ^ (2 * X.g) * finrank ℚ K ∧
      X.toPV.Rat L x ∧
      ∀ p : Nat.Primes, (∀ e : Pad p, X.slack.toFun (.fin e) = 1) → ¬ p.val ∣ m →
        ∀ e : Pad p, localDiff L e = localDiff K e := by
  haveI := torusL
  obtain ⟨L, hL, hKL, hdeg, hd, he⟩ :=
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV.exists_division_field (avToL X)
      (def_toL d) h pos hx
  exact ⟨L, hL, hKL, hdeg, hd, fun p hs hp e => he p (inertiaGood X d hs) hp e⟩

theorem exists_grid_field (d : X.Defined F) (h : F ≤ K) (pos : 0 < m) :
    ∃ (L : Amb) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ m ^ ((2 * X.g) ^ 2) * finrank ℚ K ∧
      (∀ t : X.pts, m • t = 0 → X.toPV.Rat L t) ∧
      ∀ p : Nat.Primes, (∀ e : Pad p, X.slack.toFun (.fin e) = 1) → ¬ p.val ∣ m →
        ∀ e : Pad p, localDiff L e = localDiff K e := by
  haveI := torusL
  obtain ⟨L, hL, hKL, hdeg, hd, he⟩ :=
    Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.AV.exists_grid_field (avToL X)
      (def_toL d) h pos
  exact ⟨L, hL, hKL, hdeg, hd, fun p hs hp e => he p (inertiaGood X d hs) hp e⟩

end AV

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr
