import Conjectures.Bsd.ClosureEcExistence.EcMetricExists

/- Reuses the verified LfunctionRational development in the permitted dependency
   closure, especially Parts 12, 13, 58 and 60, by @finn-fengming:
   c653ab980e71f79ef42b93488d9e8bae1dca9a9e; CI job_9795c8661776fcdedac503da.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c653ab980e71f79ef42b93488d9e8bae1dca9a9e -/
noncomputable section
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.Reef

private abbrev shortR (E : EC.Model) : WeierstrassCurve ℚ :=
  (EC.shortCurve E.a E.b).map (Int.castRingHom ℚ)

private theorem shortFrame (E : EC.Model) :
    ∃ f : Pt (spread (shortR E) ℂ) ≃+ EC.Pt,
      (∀ P, E.T.x (f P) = P.x ∧ E.T.y (f P) = P.y) ∧
      ∀ (g : ℂ ≃+* ℂ) (P : Pt (spread (shortR E) ℂ)),
        f (Pt.act g.toRingHom P) = E.auto g (f P) := by
  classical
  let : (shortR E).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, shortR, WeierstrassCurve.map_Δ,
      EC.shortCurve_delta, isUnit_iff_ne_zero]
    exact EC.smooth_char_zero E.disc
  have b : Berth E.T (spread (shortR E) ℂ) := by
    constructor <;> simp [spread, shortR, EC.shortCurve, E.fits.A, E.fits.B]
  have hcov (g : ℂ ≃+* ℂ) (P : EC.Pt) :
      b.equiv (E.auto g P) = Pt.act g.toRingHom (b.equiv P) := by
    apply Pt.ext <;> simp [b.x_equiv,b.y_equiv]
  refine ⟨b.equiv.symm, fun P => ⟨?_,?_⟩, fun g P => ?_⟩
  · simpa only [AddEquiv.apply_symm_apply] using (b.x_equiv (b.equiv.symm P)).symm
  · simpa only [AddEquiv.apply_symm_apply] using (b.y_equiv (b.equiv.symm P)).symm
  · apply b.equiv.injective
    rw [AddEquiv.apply_symm_apply, hcov, AddEquiv.apply_symm_apply]

private theorem transportFrame (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (E : EC.Model) (c : WeierstrassCurve.VariableChange ℚ) (hc : c • W = shortR E) :
    ∃ f : Pt (spread W ℂ) ≃+ EC.Pt,
      ∀ (g : ℂ ≃+* ℂ) (P : Pt (spread W ℂ)),
        f (Pt.act g.toRingHom P) = E.auto g (f P) := by
  obtain ⟨f,hxy,hg⟩ := shortFrame E
  refine ⟨(Pt.spreadChange c hc).trans f, fun g P => ?_⟩
  change f (Pt.spreadChange c hc (Pt.act g.toRingHom P)) =
    E.auto g (f (Pt.spreadChange c hc P))
  rw [Pt.spreadChange_act, hg]

private theorem modelFrame (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (E : EC.Model) (c : WeierstrassCurve.VariableChange ℚ), c • W = shortR E := by
  obtain ⟨V, ⟨h1,h2,h3,hd⟩,c,hc⟩ := HW.exists_short W
  have hV : V = EC.shortCurve V.a₄ V.a₆ := by
    ext <;> simp [EC.shortCurve,h1,h2,h3]
  have hs : 4*V.a₄^3 + 27*V.a₆^2 ≠ 0 := by
    intro hn
    apply hd
    calc
      V.Δ = (EC.shortCurve V.a₄ V.a₆).Δ := congrArg WeierstrassCurve.Δ hV
      _ = 0 := by rw [EC.shortCurve_delta,EC.discriminant,hn,mul_zero]
  obtain ⟨T,hT⟩ := EC.exists_fits hs
  exact ⟨hT.model,c,hc.trans (congrArg (fun U => U.map (Int.castRingHom ℚ)) hV)⟩
theorem Conjectures.Bsd.ClosureShaDescentModelFrameStage : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
  (∀ E : OAI.NumberTheory.RankCircuits.EC.Model,
    ∃ f : OAI.NumberTheory.RankCircuits.XL.Reef.Pt (OAI.NumberTheory.RankCircuits.XL.Reef.spread ((OAI.NumberTheory.RankCircuits.EC.shortCurve E.a E.b).map (Int.castRingHom ℚ)) ℂ) ≃+ OAI.NumberTheory.RankCircuits.EC.Pt,
      (∀ P : OAI.NumberTheory.RankCircuits.XL.Reef.Pt (OAI.NumberTheory.RankCircuits.XL.Reef.spread ((OAI.NumberTheory.RankCircuits.EC.shortCurve E.a E.b).map (Int.castRingHom ℚ)) ℂ),
        E.T.x (f P) = OAI.NumberTheory.RankCircuits.XL.Reef.Pt.x P ∧
        E.T.y (f P) = OAI.NumberTheory.RankCircuits.XL.Reef.Pt.y P) ∧
      ∀ (g : ℂ ≃+* ℂ) (P : OAI.NumberTheory.RankCircuits.XL.Reef.Pt (OAI.NumberTheory.RankCircuits.XL.Reef.spread ((OAI.NumberTheory.RankCircuits.EC.shortCurve E.a E.b).map (Int.castRingHom ℚ)) ℂ)), f (OAI.NumberTheory.RankCircuits.XL.Reef.Pt.act g.toRingHom P) = E.auto g (f P)) ∧
  (∀ (E : OAI.NumberTheory.RankCircuits.EC.Model) (c : WeierstrassCurve.VariableChange ℚ),
    c • W = ((OAI.NumberTheory.RankCircuits.EC.shortCurve E.a E.b).map (Int.castRingHom ℚ)) →
    ∃ f : OAI.NumberTheory.RankCircuits.XL.Reef.Pt (OAI.NumberTheory.RankCircuits.XL.Reef.spread W ℂ) ≃+ OAI.NumberTheory.RankCircuits.EC.Pt, ∀ (g : ℂ ≃+* ℂ) (P : OAI.NumberTheory.RankCircuits.XL.Reef.Pt (OAI.NumberTheory.RankCircuits.XL.Reef.spread W ℂ)), f (OAI.NumberTheory.RankCircuits.XL.Reef.Pt.act g.toRingHom P) = E.auto g (f P)) ∧
  (∃ (E : OAI.NumberTheory.RankCircuits.EC.Model) (c : WeierstrassCurve.VariableChange ℚ),
    c • W = ((OAI.NumberTheory.RankCircuits.EC.shortCurve E.a E.b).map (Int.castRingHom ℚ)) ∧
    ∃ f : OAI.NumberTheory.RankCircuits.XL.Reef.Pt (OAI.NumberTheory.RankCircuits.XL.Reef.spread W ℂ) ≃+ OAI.NumberTheory.RankCircuits.EC.Pt, ∀ (g : ℂ ≃+* ℂ) (P : OAI.NumberTheory.RankCircuits.XL.Reef.Pt (OAI.NumberTheory.RankCircuits.XL.Reef.spread W ℂ)), f (OAI.NumberTheory.RankCircuits.XL.Reef.Pt.act g.toRingHom P) = E.auto g (f P)) ∧
  (∃ (E : OAI.NumberTheory.RankCircuits.EC.Geo) (c : WeierstrassCurve.VariableChange ℚ),
    c • W = ((OAI.NumberTheory.RankCircuits.EC.shortCurve E.a E.b).map (Int.castRingHom ℚ)) ∧
    ∃ f : OAI.NumberTheory.RankCircuits.XL.Reef.Pt (OAI.NumberTheory.RankCircuits.XL.Reef.spread W ℂ) ≃+ OAI.NumberTheory.RankCircuits.EC.Pt, ∀ (g : ℂ ≃+* ℂ) (P : OAI.NumberTheory.RankCircuits.XL.Reef.Pt (OAI.NumberTheory.RankCircuits.XL.Reef.spread W ℂ)), f (OAI.NumberTheory.RankCircuits.XL.Reef.Pt.act g.toRingHom P) = E.auto g (f P)) ∧
  (∀ (E : OAI.NumberTheory.RankCircuits.EC.Model) (f : OAI.NumberTheory.RankCircuits.XL.Reef.Pt (OAI.NumberTheory.RankCircuits.XL.Reef.spread W ℂ) ≃+ OAI.NumberTheory.RankCircuits.EC.Pt),
    (∀ (g : ℂ ≃+* ℂ) (P : OAI.NumberTheory.RankCircuits.XL.Reef.Pt (OAI.NumberTheory.RankCircuits.XL.Reef.spread W ℂ)), f (OAI.NumberTheory.RankCircuits.XL.Reef.Pt.act g.toRingHom P) = E.auto g (f P)) →
    (∀ (Ω : Type*) [Field Ω] [CharZero Ω] (i : Ω →+* ℂ),
      Function.Injective (fun P : OAI.NumberTheory.RankCircuits.XL.Reef.Pt (OAI.NumberTheory.RankCircuits.XL.Reef.spread W Ω) => f (OAI.NumberTheory.RankCircuits.XL.Reef.Pt.act i P))) ∧
    (∀ (Ω Ω' : Type*) [Field Ω] [Field Ω'] [CharZero Ω] [CharZero Ω']
      (i : Ω →+* ℂ) (j : Ω' →+* Ω) (i' : Ω' →+* ℂ),
      (∀ x : Ω', i (j x) = i' x) →
      ∀ P : OAI.NumberTheory.RankCircuits.XL.Reef.Pt (OAI.NumberTheory.RankCircuits.XL.Reef.spread W Ω'), f (OAI.NumberTheory.RankCircuits.XL.Reef.Pt.act i (OAI.NumberTheory.RankCircuits.XL.Reef.Pt.act j P)) = f (OAI.NumberTheory.RankCircuits.XL.Reef.Pt.act i' P)) ∧
    (∀ (Ω : Type*) [Field Ω] [CharZero Ω]
      (i : Ω →+* ℂ) (s : Ω →+* Ω) (g : ℂ ≃+* ℂ),
      (∀ x : Ω, i (s x) = g (i x)) →
      ∀ P : OAI.NumberTheory.RankCircuits.XL.Reef.Pt (OAI.NumberTheory.RankCircuits.XL.Reef.spread W Ω), f (OAI.NumberTheory.RankCircuits.XL.Reef.Pt.act i (OAI.NumberTheory.RankCircuits.XL.Reef.Pt.act s P)) = E.auto g (f (OAI.NumberTheory.RankCircuits.XL.Reef.Pt.act i P)))) := by
  intro W _
  refine ⟨shortFrame,transportFrame W,?_,?_,?_⟩
  · obtain ⟨E,c,hc⟩ := modelFrame W
    exact ⟨E,c,hc,transportFrame W E c hc⟩
  · obtain ⟨E,c,hc⟩ := modelFrame W
    obtain ⟨G,hG⟩ := E.exists_geo
    refine ⟨G,c,?_,?_⟩
    · change c • W = shortR G.toModel
      rw [hG]
      exact hc
    · rw [hG]
      exact transportFrame W E c hc
  · intro E f hcov
    refine ⟨?_,?_,?_⟩
    · intro Ω _ _ i
      exact f.injective.comp (Pt.act_injective i)
    · intro Ω Ω' _ _ _ _ i j i' h P
      rw [Pt.act_act, show i.comp j = i' from RingHom.ext h]
    · intro Ω _ _ i s g h P
      rw [Pt.act_act, show i.comp s = g.toRingHom.comp i from RingHom.ext h,
        ← Pt.act_act, hcov]
