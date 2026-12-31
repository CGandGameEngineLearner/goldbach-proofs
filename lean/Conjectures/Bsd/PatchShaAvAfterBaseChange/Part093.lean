import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part002
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P079
-- SPDX-License-Identifier: Apache-2.0

-- Factory
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs,
Conjectures.Bsd.ShaAvArenaV2MxTheory.M05RawBridge and
Conjectures.Bsd.ShaAvJetsComplete.M14bBridgeComplete.
Retain the finite table and calibration, before extension to the internal model.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section

namespace Conjectures.Bsd.FiniteCalibrationBc

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Filter Polynomial

private abbrev MJet := Conjectures.Bsd.ShaAvMxBaseV1.Jets.Jet

private lemma jet_trunc_eq (k : ℕ) (p : ℂ[X]) :
    Conjectures.Bsd.ShaAvMxBaseV1.Jets.Jet.trunc k p =
      Conjectures.Bsd.ShaAvJetsComplete.Jet.trunc k p := rfl

private lemma record_to_jets {K : Amb} {p : Nat.Primes} (e : ℂ ≃+* Cp p)
    {I : Type*} {k : ℕ} {Y : I → ℂ[X]} {x : I → MJet k ℂ}
    (h : Conjectures.Bsd.ShaAvMxBaseV1.Jets.Record K e Y x) :
    Conjectures.Bsd.ShaAvJetsComplete.Record K e Y x := by
  have _ : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨g, hg, hx⟩ := h
  refine ⟨g, ?_, fun i => (hx i).trans (jet_trunc_eq k _)⟩
  rw [Conjectures.Bsd.ShaAvJetsComplete.polys.mem]
  intro n
  exact ⟨(hg n).1, (hg n).2⟩

private lemma records_to_jets {I : Type} {K : Amb} {p : Nat.Primes} (e : ℂ ≃+* Cp p)
    {T : Type} {Y : T → ℂ[X]} {M : T → Matrix I I (PowerSeries ℂ)}
    (h : Conjectures.Bsd.ShaAvMxBaseV1.Jets.Raw.Records K e Y M) :
    Conjectures.Bsd.ShaAvJetsComplete.Raw.Records K e Y M := by
  intro k x y
  exact record_to_jets e (h k x y)

private abbrev shapeToJets (s : Conjectures.Bsd.ShaAvMxBaseV1.Jets.Raw.Shape) :
    Conjectures.Bsd.ShaAvJetsComplete.Raw.Shape where
  I := s.I
  ft := s.ft
  dec := s.dec
  wt := s.wt
  edge := s.edge

private abbrev domainToJets {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    {A : ArenaV u K} {d : ℕ}
    (D : Conjectures.Bsd.ShaAvMxBaseV1.Jets.Raw.Domain A d) :
    Conjectures.Bsd.ShaAvJetsComplete.Raw.Domain A d where
  Site := D.Site
  tor := D.tor
  tor_zero := D.tor_zero
  site_tor := D.site_tor
  site_z := D.site_z
  Path := D.Path
  still := D.still
  axis := D.axis

private abbrev packToJets {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    {A : ArenaV u K} {d : ℕ} [NeZero d]
    {D : Conjectures.Bsd.ShaAvMxBaseV1.Jets.Raw.Domain A d}
    {s : Conjectures.Bsd.ShaAvMxBaseV1.Jets.Raw.Shape}
    (P : Conjectures.Bsd.ShaAvMxBaseV1.Jets.Raw.Pack D s) :
    Conjectures.Bsd.ShaAvJetsComplete.Raw.Pack (domainToJets D) (shapeToJets s) where
  eval := P.eval
  center := P.center

private lemma pack_forward_eq {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    {A : ArenaV u K} {d : ℕ} [NeZero d]
    {D : Conjectures.Bsd.ShaAvMxBaseV1.Jets.Raw.Domain A d}
    {s : Conjectures.Bsd.ShaAvMxBaseV1.Jets.Raw.Shape}
    (P : Conjectures.Bsd.ShaAvMxBaseV1.Jets.Raw.Pack D s)
    (z : A.Zone) (a : D.Path) (k : ℕ) :
    (packToJets P).forward z a k = P.forward z a k := by
  let _ : Fintype s.I := s.ft
  let _ : DecidableEq s.I := s.dec
  ext x y
  exact Conjectures.Bsd.ShaAvJetsComplete.Jet.press_coeff k (P.eval z a) x y

private lemma theory_to_jets {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    {A : ArenaV u K}
    (h : Conjectures.Bsd.ShaAvMxBaseV1.Jets.Raw.Theory A) :
    Conjectures.Bsd.ShaAvJetsComplete.Raw.Theory A := by
  intro d hd hdvd
  obtain ⟨D, t, P, hC⟩ := h d hdvd
  refine ⟨domainToJets D, fun j => shapeToJets (t j), fun j => packToJets (P j), ?_⟩
  exact {
    static := hC.static.mono fun j hs => {
      based := hs.based
      center := hs.center
      still := hs.still
      identity := hs.identity
      gl := fun z hz q hq e => ⟨(hs.gl z hz q hq e).entry, (hs.gl z hz q hq e).det⟩
      price := hs.price
    }
    tor := hC.tor
    formal := hC.formal
    growth := hC.growth
    walk := fun hd z hz a => by
      obtain ⟨b, hb0, hbn, hstep⟩ := hC.walk hd z hz a
      refine ⟨b, hb0, hbn, fun i hi => ?_⟩
      rcases hstep i hi with heq | ⟨e, c, hst⟩
      · exact Or.inl heq
      · refine Or.inr ⟨e, c, hst.mono fun j hj k => ?_⟩
        obtain ⟨L, R, hL, hR, hrk⟩ := hj k
        refine ⟨L, R, ⟨hL.based, hL.cost, hL.unit, hL.edge⟩,
          ⟨hR.based, hR.cost, hR.unit, hR.edge⟩, ?_⟩
        rw [pack_forward_eq (P j), pack_forward_eq (P j), pack_forward_eq (P j)]
        exact hrk
    overlap := fun hd z hz a => by
      obtain ⟨c, hov⟩ := hC.overlap hd z hz a
      refine ⟨c, hov.mono fun j hj k => ?_⟩
      obtain ⟨M, hMb, hMc, hMoff, hMdiff⟩ := hj k
      refine ⟨M, hMb, hMc, hMoff, fun x y hxy => ?_⟩
      rw [pack_forward_eq (P j), pack_forward_eq (P j)] at hxy
      exact hMdiff x y hxy
    ram := fun S i hi q hq w τ => by
      obtain ⟨e, he, a, hstill, hrec⟩ := hC.ram S i hi q hq w τ
      refine ⟨e, he, a, hstill, hrec.mono fun j hj => records_to_jets e hj⟩
    meet := fun S i hi w σ t hhit => by
      obtain ⟨e, he, a, b, hrec⟩ := hC.meet S i hi w σ t hhit
      refine ⟨e, he, a, b, hrec.mono fun j hj => records_to_jets e hj⟩
    fit := hC.fit
    perm := hC.perm
    loc := hC.loc.mono fun j hl => {
      tor := hl.tor
      formal := fun hd e k hk => by
        rw [pack_forward_eq (P j)]
        exact hl.formal hd e k hk
    }
  }


theorem build {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (A : ArenaV u K) (h : A.SuppliedBc) : Nonempty (ShaAvJetsComplete.Raw.Factory A) := by
  obtain ⟨B⟩ := ShaAvJetsComplete.Raw.Theory.directory (theory_to_jets h.1)
  obtain ⟨J, hJ⟩ := B.calibration
  exact ⟨B.factory J hJ⟩

end Conjectures.Bsd.FiniteCalibrationBc
end
end

-- WorldIndexBc
section
/- SPDX-License-Identifier: Apache-2.0
Compatibility of absolute sums on the two standard systems of places. -/

noncomputable section
namespace Conjectures.Bsd.WorldIndexBc
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
open Filter ShaAvJetsComplete.Gr

def down : World → ShaAvCoarseV1.World
  | .inf σ => .inf σ
  | .fin σ => .fin σ

theorem down_abs (w : World) : (down w).v = w.v := by cases w <;> rfl

def mapPlace (K : ShaAvCoarseV1.Amb) : Place K ≃ ShaAvCoarseV1.Place K where
  toFun
    | .arch σ => .arch σ
    | .fin e => .fin e
  invFun
    | .arch σ => .arch σ
    | .fin e => .fin e
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v <;> rfl

def locate (K : ShaAvCoarseV1.Amb) : World → Place K
  | .inf e => .arch (e.toRingHom.comp K.val.toRingHom)
  | .fin e => .fin ⟨_, e.toRingHom.comp K.val.toRingHom⟩

lemma commutes (K : ShaAvCoarseV1.Amb) (w : World) :
    mapPlace K (locate K w) = ShaAvCoarseV1.place K (down w) := by cases w <;> rfl

lemma transfer {f : ShaAvCoarseV1.World → ℝ} (hf : ShaAvCoarseV1.WFinite f) :
    ∃ (K : ShaAvCoarseV1.Amb) (_ : NumberField K) (g : Place K → ℝ),
      (∀ᶠ v in cofinite, g v = 0) ∧
      (∀ w, g (locate K w) = f (down w)) ∧ psum g = ShaAvCoarseV1.asum f := by
  obtain ⟨K, k, h⟩ := hf.field
  let F (v : ShaAvCoarseV1.Place K) := f (liftWorld v)
  have hF : ∀ᶠ v in cofinite, F v = 0 := wf_lift_cofinite hf h
  refine ⟨K, k, F ∘ mapPlace K, (mapPlace K).injective.tendsto_cofinite.eventually hF, ?_, ?_⟩
  · intro w
    rw [Function.comp_apply, commutes]
    exact h (place_liftWorld _)
  · have eq : ShaAvCoarseV1.asum f = ShaAvCoarseV1.psum F := by
      rw [← asum_spec K _ hF]
      exact asum_congr fun w => (h (place_liftWorld _)).symm
    rw [eq]
    exact congrArg (fun x : ℝ => x / (Module.finrank ℚ K : ℝ)) (finsum_comp_equiv (mapPlace K) (f := F))
end Conjectures.Bsd.WorldIndexBc
end
end

-- Weight
section
/- SPDX-License-Identifier: Apache-2.0
Transfer the simultaneous height certificate for an ordinary finite matrix. -/

noncomputable section
namespace Conjectures.Bsd.WorldIndexBc
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.RFS

lemma locate_eq (K : ShaAvCoarseV1.Amb) (w : World) : locate K w = place K w := by
  cases w <;> rfl

theorem tag {K : ShaAvCoarseV1.Amb} {ι : Type*} {M : Matrix ι ι K} {c : ℝ}
    (h : ShaAvJetsComplete.Tag M c) : Jets.Tag M c := by
  obtain ⟨f,hf,h0,hc,hv⟩ := h
  obtain ⟨F,nF,g,hg,e,a⟩ := transfer hf
  have e' (w : World) : g (place F w) = f (down w) := by rw [← locate_eq]; exact e w
  refine ⟨fun w => g (place F w), WFinite.place hg, ?_, ?_, ?_⟩
  · intro w
    dsimp only
    rw [e']
    exact h0 _
  · rw [asum_spec F _ hg, a]
    exact hc
  · intro w i j
    dsimp only
    rw [e', ← down_abs w]
    exact hv _ _ _
end Conjectures.Bsd.WorldIndexBc
end
end
