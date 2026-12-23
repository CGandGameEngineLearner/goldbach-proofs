import Conjectures.Bsd.ClosureEcExistence.EcMetricExists
import Conjectures.Bsd.ClosureExportTowerBridge.GeoA
import Conjectures.Bsd.ClosureSeedPlace

/- Uses the independently verified community module Conjectures.Bsd.LfunctionRational
   (in the EcMetricExists dependency closure), notably Parts 13, 57 and 58:
   @finn-fengming, commit c653ab980e71f79ef42b93488d9e8bae1dca9a9e,
   CI job_9795c8661776fcdedac503da, verify_proof.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c653ab980e71f79ef42b93488d9e8bae1dca9a9e -/
noncomputable section
open OAI.NumberTheory.RankCircuits
open Conjectures.Bsd
theorem Conjectures.Bsd.ClosureC15GeoPlaceTransfer : ∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (K : Type) [Field K] [Countable K] (i : K →+* ℂ) (v : Conjectures.Bsd.SeedPlace.Place K), (∃ (G : OAI.NumberTheory.RankCircuits.EC.Geo) (e : Conjectures.Bsd.SeedEcTower.Curve.Point E ℂ ≃+ OAI.NumberTheory.RankCircuits.EC.Pt), G.a = E.a ∧ G.b = E.b ∧ (∀ P : Conjectures.Bsd.SeedEcTower.Curve.Point E ℂ, G.T.x (e P) = Conjectures.Bsd.SeedEcTower.Curve.Point.x (E := E) P ∧ G.T.y (e P) = Conjectures.Bsd.SeedEcTower.Curve.Point.y (E := E) P) ∧ (∀ P : OAI.NumberTheory.RankCircuits.EC.Pt, Conjectures.Bsd.SeedEcTower.Curve.Point.x (E := E) (e.symm P) = G.T.x P ∧ Conjectures.Bsd.SeedEcTower.Curve.Point.y (E := E) (e.symm P) = G.T.y P) ∧ (∀ (σ : ℂ ≃+* ℂ) (P : Conjectures.Bsd.SeedEcTower.Curve.Point E ℂ), e (Conjectures.Bsd.SeedEcTower.Curve.map E σ.toRingHom P) = G.auto σ (e P))) ∧ (∃ w : OAI.NumberTheory.RankCircuits.EC.World, ∀ x : K, w.v (i x) = v.abs x) := by
  classical
  intro E K _ _ i v
  obtain ⟨T, h⟩ := EC.exists_fits E.disc
  let M := h.model
  obtain ⟨G,hG⟩ := M.exists_geo
  let D := EC.standard.curve h.smooth
  let c := SeedEC.Curve.pointEquiv E ℂ
  let f := D.map M.curve (RingHom.id ℂ)
  have hf : Function.Bijective f :=
    ⟨D.map_injective M.curve _, fun P =>
      (D.mem_range M.curve (RingHom.id ℂ) P).mpr
        ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩
  let e0 := AddEquiv.ofBijective f hf
  let e : E.Point ℂ ≃+ EC.Pt := c.trans e0
  have hx (P : E.Point ℂ) : M.T.x (e P) = SeedEcTower.Curve.Point.x P := by
    change M.curve.x (D.map M.curve (RingHom.id ℂ) (c P)) = _
    refine (D.x_map M.curve (RingHom.id ℂ) (c P)).trans ?_
    cases P <;> rfl
  have hy (P : E.Point ℂ) : M.T.y (e P) = SeedEcTower.Curve.Point.y P := by
    change M.curve.y (D.map M.curve (RingHom.id ℂ) (c P)) = _
    refine (D.y_map M.curve (RingHom.id ℂ) (c P)).trans ?_
    cases P <;> rfl
  constructor
  · refine ⟨G,e,?_,?_,?_,?_,?_⟩
    · exact congrArg EC.Model.a hG
    · exact congrArg EC.Model.b hG
    · intro P
      rw [hG]
      exact ⟨hx P,hy P⟩
    · intro P
      rw [hG]
      exact ⟨by simpa only [AddEquiv.apply_symm_apply] using (hx (e.symm P)).symm,
        by simpa only [AddEquiv.apply_symm_apply] using (hy (e.symm P)).symm⟩
    · intro σ P
      rw [hG]
      apply M.curve.ext
      · simp
      · change M.T.x (e (SeedEcTower.Curve.map E σ.toRingHom P)) = M.T.x (M.auto σ (e P))
        rw [hx, M.auto_x, hx, SeedEcTower.Curve.Point.x_map] ; rfl
      · change M.T.y (e (SeedEcTower.Curve.map E σ.toRingHom P)) = M.T.y (M.auto σ (e P))
        rw [hy, M.auto_y, hy, SeedEcTower.Curve.Point.y_map] ; rfl
  · cases v with
    | arch j =>
      obtain ⟨g,hg⟩ := EC.extend_pair i j
      refine ⟨EC.World.inf g, fun x => ?_⟩
      change ‖g (i x)‖ = ‖j x‖
      rw [hg x]
    | fin q =>
      obtain ⟨p,j⟩ := q
      obtain ⟨g,hg⟩ := EC.extend_pair_Cp i j
      refine ⟨EC.World.fin g, fun x => ?_⟩
      change ‖g (i x)‖ = ‖j x‖
      rw [hg x]
