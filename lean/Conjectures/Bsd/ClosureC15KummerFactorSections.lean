import Conjectures.Bsd.ClosureExportTowerBridge.GeoB
import Conjectures.Bsd.ClosureRadcomCubeLaw.EllCube

/-! Assembling the already verified Kummer matrix and factor section lemmas
of @neckaero (L-bsd-closure-radcom-cube-law, CI job_534dfd9b1a0ae5dbb98d4efa),
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0479b4af81eb6205647984a4e0e15dfdc34bc789 .
The community proof establishes the unit multiplier unconditionally, so the
additional uniqueness premise of this task is not needed. -/
noncomputable section
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG
open CategoryTheory

theorem Conjectures.Bsd.ClosureC15KummerFactorSections : ∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (A : Type) [CommRing A] [E.Smooth A], (∀ (R : Conjectures.Bsd.SeedEcTower.AG.LR A) (P Q : Conjectures.Bsd.SeedEcTower.Curve.X E A R), ∃! u : Rˣ, ∀ i j : Bool, (P.col Q j).pair i = (u : R) * ((P+Q).kum.pair i * (P-Q).kum.pair j)) → (∀ i : Bool, ((fun ⦃R : Conjectures.Bsd.SeedEcTower.AG.LR A⦄ (P : Conjectures.Bsd.SeedEcTower.Curve.X E A R) => P.kum.pair i) : (Conjectures.Bsd.SeedEcTower.Curve.X E A).Fn) ∈ ((2 : ℕ) • (Conjectures.Bsd.SeedEcTower.Curve.theta E A)).sects) ∧ (∀ (Y : Conjectures.Bsd.SeedEcTower.AG.Space A), (Conjectures.Bsd.SeedEcTower.Curve.theta E A).pull (0 : Quiver.Hom Y (Conjectures.Bsd.SeedEcTower.Curve.X E A)) = 0) ∧ (∀ (Y : Conjectures.Bsd.SeedEcTower.AG.Space A) (p q : Quiver.Hom Y (Conjectures.Bsd.SeedEcTower.Curve.X E A)) (i j : Bool), ((fun ⦃R : Conjectures.Bsd.SeedEcTower.AG.LR A⦄ (y : Y R) => ((p y).col (q y) j).pair i) : Y.Fn) ∈ ((4 : ℕ) • (Conjectures.Bsd.SeedEcTower.Curve.theta E A).pull p + (4 : ℕ) • (Conjectures.Bsd.SeedEcTower.Curve.theta E A).pull q).sects) ∧ (∀ (Y : Conjectures.Bsd.SeedEcTower.AG.Space A) (p q : Quiver.Hom Y (Conjectures.Bsd.SeedEcTower.Curve.X E A)), ∃ v : Y.Fn, IsUnit v ∧ v ∈ ((4 : ℕ) • (Conjectures.Bsd.SeedEcTower.Curve.theta E A).pull p + (4 : ℕ) • (Conjectures.Bsd.SeedEcTower.Curve.theta E A).pull q - ((2 : ℕ) • (Conjectures.Bsd.SeedEcTower.Curve.theta E A).pull (p+q) + (2 : ℕ) • (Conjectures.Bsd.SeedEcTower.Curve.theta E A).pull (p-q))).sects ∧ (∀ (R : Conjectures.Bsd.SeedEcTower.AG.LR A) (y : Y R) (i j : Bool), ((p y).col (q y) j).pair i = v (R := R) y * (((p y)+(q y)).kum.pair i * ((p y)-(q y)).kum.pair j)) ∧ (∀ (R : Conjectures.Bsd.SeedEcTower.AG.LR A) (y : Y R), (p y = 0 ∨ q y = 0) → v (R := R) y = 1) ∧ (p = q → v ∈ ((8 : ℕ) • (Conjectures.Bsd.SeedEcTower.Curve.theta E A).pull p - (2 : ℕ) • (Conjectures.Bsd.SeedEcTower.Curve.theta E A).pull (p+p)).sects)) := by
  intro E A _ _ _
  refine ⟨fun i => E.sk_mem A i, fun Y => Curve.pull_zero_theta Y,
    fun Y p q i j => Curve.kumMatrix_mem p q i j, ?_⟩
  intro Y p q
  refine ⟨Curve.sqFactor p q, Curve.sqFactor_isUnit p q, Curve.sqFactor_mem p q,
    ?_, ?_, ?_⟩
  · intro R y i j
    rw [Curve.sqFactor_apply]
    exact (p y).col_pair (q y) i j
  · intro R y h
    rw [Curve.sqFactor_apply]
    rcases h with h|h <;> simp [h]
  · rintro rfl
    exact Curve.dupFactor_mem p
