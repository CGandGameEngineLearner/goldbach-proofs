import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.C07PhaseV

/-!
`C07.Input` and `C07.Stage` faithful signature exports over `SeedEcTower.Tower`,
`TowerUnified.Tests`, `RadcomC06Faithful`, `SeedC07.{QGroup,Rotation,PhaseRF}`,
and `Coh.Strong` / `strongN`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C07/D/Stage.lean, C03/Strong/N.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.RadcomC06Faithful

/-- Strong morphisms preserve neutral objects (`C03/Strong/Neutral.lean`). -/
private lemma strongNeutral {W V : Coh} [W.Strict] [V.Strict] [V.Metric]
    (F : W.Strong V) {A : W.C.Ob} (h : W.Neutral A) : V.Neutral (F.c.ob A) where
  bundle := F.toMap.bundle h.bundle
  eq := by
    have hr : V.r (F.c.ob A) = W.r A := by
      show (V.η.ob (F.c.ob A)).rk = (W.η.ob A).rk
      rw [F.toMap.eta_ob, F.toMap.rk]
    rw [F.toMap.d, hr]; exact h.semi.eq
  le {X} hx := by
    let p : Pens (Fin 0) W.G.Cut := ⟨Fin.elim0, Fin.elim0⟩
    have hP : (V.D (F.c.ob A)).P (p.map F.g.cut) 0 = (W.D A).P p 0 :=
      F.P_fin h.bundle p 0 (fun i => i.elim0) (fun i => i.elim0)
    have hH : (V.D (F.c.ob A)).H 0 = (W.D A).H 0 := by
      have h1 : (V.D (F.c.ob A)).P (p.map F.g.cut) 0 = (V.D (F.c.ob A)).H 0 := by
        unfold Deg.P Deg.H Deg.penalize Deg.score
        congr 1; ext y; simp [p, Pens.loss, Pens.map]
      have h2 : (W.D A).P p 0 = (W.D A).H 0 := by
        unfold Deg.P Deg.H Deg.penalize Deg.score
        congr 1; ext y; simp [p, Pens.loss]
      rw [← h1, hP, h2]
    obtain ⟨c, hc⟩ := Coh.Metric.bdd (F.toMap.bundle h.bundle)
    have hbddV : BddAbove ((V.D (F.c.ob A)).score 0 '' {x | (V.D (F.c.ob A)).Reg x}) :=
      ⟨c, by rintro _ ⟨Y, hY, rfl⟩; simpa [Deg.score, Coh.D] using hc hY⟩
    have hleH : V.deg (F.c.ob A) X ≤ (V.D (F.c.ob A)).H 0 := by
      have := le_csSup hbddV ⟨X, hx, rfl⟩
      simpa [Deg.score, Deg.H, Coh.D] using this
    have hne : ((W.D A).score 0 '' {x | (W.D A).Reg x}).Nonempty :=
      ⟨_, ⊥, ⟨⟨h.bundle, bot_le⟩, ⟨⊥, bot_le, Map.PP.bot⟩⟩, rfl⟩
    have hWle : (W.D A).H 0 ≤ 0 := by
      refine csSup_le hne ?_
      rintro _ ⟨Y, hY, rfl⟩
      simpa [Deg.score, Coh.D] using h.le hY
    rw [zero_mul]
    exact hleH.trans (hH.le.trans hWle)

/-- Restriction of a strong morphism `f : W.Strong V` to neutral bundle sheets (`C03/Strong/N.lean`). -/
def strongN {W V : Coh} [W.Strict] [V.Strict] [V.Metric] (f : W.Strong V) :
    (cohN W).Map (cohN V) where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob A := ⟨f.c.ob A.1, strongNeutral f A.2⟩
  arr g := Narrow.narrowArr (f.c.arr (Narrow.widenArr g))
    (by rw [f.c.src_arr]; exact strongNeutral f g.src.2)
    (by rw [f.c.tgt_arr]; exact strongNeutral f g.tgt.2)
  src_arr g := Subtype.ext (f.c.src_arr (Narrow.widenArr g))
  tgt_arr g := Subtype.ext (f.c.tgt_arr (Narrow.widenArr g))
  arr_id' A _ := Narrow.widenArr_inj (f.c.arr_id' A.1 (Map.Total.all A.1))
  arr_add' g1 g2 hp _ _ := Narrow.widenArr_inj
    (f.c.arr_add' (Narrow.widenArr g1) (Narrow.widenArr g2)
      ⟨congrArg Subtype.val hp.src, congrArg Subtype.val hp.tgt⟩
      (Map.Total.all _) (Map.Total.all _))
  arr_comp' g2 g1 hm _ _ _ := Narrow.widenArr_inj
    (f.c.arr_comp' (Narrow.widenArr g2) (Narrow.widenArr g1)
      (congrArg Subtype.val hm) (Map.Total.all _) (Map.Total.all _) (Map.Total.all _))

/-- Frobenius trace of an elliptic curve at a prime (`EC/Defs.lean`). -/
def curveTr (E : SeedEcTower.Curve) (p : Nat.Primes) : ℤ :=
  letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
  (p.val : ℤ) + 1 - (Nat.card (E.Point (ZMod p.val)) : ℤ)

/-- Input supply to build a primed C07 stage (`C07/D/Stage.lean`). -/
structure C07Input {T : SeedEcTower.Tower} {W : Coh} [Coords W]
    (P : GoodSet) [RRegular W P] (Y : TowerUnified.Tests T (cohN W)) (K : ℝ) : Prop where
  primes : ∀ h : SeedEcTower.Color, ∀ p ∈ P, CurveGood (h.curve T.E) p
  good : TestsExt.Good Y
  tagged : TestsExt.Tagged Y
  nonneg : 0 ≤ K
  supply (s : Finset ℕ) : s.Nonempty → (∀ i ∈ s, SeedEcTower.color i = .E) →
    ∃ (q : PacketRF W P T.E) (m : TowerUnified.MarkMap T (R W P)),
      PacketRFExt.Full q s 1 K ∧ PacketRFExt.Marked q s m

/-- Main C07 stage theorem interface (`C07/D/Stage.lean`). -/
class C07Stage [EvalTheory] : Prop where
  build {T : SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coords W] [W.Dense] [W.Trimmed] [Monster W] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [RRegular W P] {Y : TowerUnified.Tests T (cohN W)} {K : ℝ}
    (h : C07Input P Y K) :
    ∃ (G : QGroup) (R : Rotation (W.evalBase P) G) (F : PhaseRF W P G),
      G.Full ∧ R.Haar ∧ R.Trace (curveTr T.E) ∧ F.Ready R ∧ F.fam.ρ = 1 ∧
      PhaseV.PrimedAll Y K R
  push {T : SeedEcTower.Tower} [T.Laws] [T.Levels] [T.Bridge]
    {P : GoodSet}
    {W : Coh} [Coords W] [RRegular W P] [W.Scaled] [W.TorComplete]
    {V : Coh} [Coords V] [RRegular V P] [V.Scaled] [V.TorComplete]
    {G : QGroup} {Y : TowerUnified.Tests T (cohN W)} {R : Rotation (W.evalBase P) G} {K : ℝ}
    (h : PhaseV.PrimedAll Y K R) (primes : ∀ p ∈ P, CurveGood T.E p)
    (f : W.Strong V) [f.toMap.Here] [MapCoords f.toMap] :
    PhaseV.PrimedAll (Y.push (strongN f)) K (R.push f)

end Conjectures.Bsd.RadcomMegaC07C08
