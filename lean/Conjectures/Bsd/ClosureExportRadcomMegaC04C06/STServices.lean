import Mathlib
import Conjectures.Bsd.ClosureExportRadcomProviders2

/-!
Faithful plain-term signature export for `ST.CheapService`, `ST.Law`, and `ST.UpgradeService`
over `ClosureExportRadcomProviders2` (union-safe under `Conjectures.Bsd.RadcomMegaC04C06`).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
ST/ExcessDefs.lean, ST/SepTheory.lean, ST/Services.lean, C08/Profile/Defs.lean, C09/Energy/Chain.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC04C06

open Filter Set Topology MeasureTheory
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08

private def mulRightHomeo {G : QGroup} (y : Z G) : Z G ≃ₜ Z G :=
  Z.equivProd.toHomeomorph.trans <|
    ((Homeomorph.addRight y.t).prodCongr (Homeomorph.mulRight y.g)).trans
      Z.equivProd.toHomeomorph.symm

/-- Right translate `P_y` (`C08/Profile/Defs.lean:216`). -/
def profileRt {G : QGroup} (P : Profile G) (y : Z G) : Profile G where
  toFun z := P (z * y⁻¹)
  nonneg _ := P.nonneg _
  measurable := P.measurable.comp (mulRightHomeo y⁻¹).continuous.measurable
  bddAbove := ⟨P.height, by rintro _ ⟨z, rfl⟩; exact P.le_height _⟩
  hasCompactSupport := P.hasCompactSupport.comp_homeomorph (mulRightHomeo y⁻¹)

/-- Layerability of profile test predicates (`C09/Energy/Chain.lean:16`). -/
structure ProfileLayerable {G : QGroup} (test : Profile G → Prop) : Prop where
  sup ⦃P Q⦄ : test P → test Q → test (P ⊔ Q)
  inf ⦃P Q⦄ : test P → test Q → test (P ⊓ Q)
  bump (z : Z G) {U : Set (Z G)} (hU : U ∈ 𝓝 z) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) :
    ∃ P, test P ∧ P.Lsc ∧ P.support ⊆ U ∧ P.height ≤ h + δ ∧ h < P z

/-- Vague ultralimit measure along `U` of `R.window n` (`ST/ExcessDefs.lean:18`). -/
def rotSigma {B : EvalBase} {G : QGroup} (R : Rotation B G) (U : Ultrafilter ℝ) :
    Measure (Z G) :=
  letI := Classical.propDecidable
  if h : ∃ μ, IsFiniteMeasureOnCompacts μ ∧ VagueTendsto R.window U μ then h.choose else 0

/-- Excess locus for a profile (`ST/ExcessDefs.lean:28`). -/
def rotExcess {B : EvalBase} {G : QGroup} (R : Rotation B G)
    (U : Ultrafilter ℝ) (w : ℝ) (P : Profile G) : Set (Z G) :=
  {z | w < ∫ y, P (z / y) ∂(rotSigma R U)}

/-- Cheap enlargement for profile kernels of rank `r` at width `w` (`ST/ExcessDefs.lean:35`). -/
def rotCheap {B : EvalBase} {G : QGroup} (R : Rotation B G)
    (U : Ultrafilter ℝ) (w : ℝ) (r : Profile G → ℝ) : Prop :=
  ∀ (P : Profile G), Continuous P →
    ∀ (b : Profile G), (∀ z, b z ≤ 1) → closure b.support ⊆ rotExcess R U w P →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n in U.toFilter,
      r P - r (P ⊔ (profileRt b (Z.tau n)).scale h) ≤ ε * h

/-- Weak separator statement at negative bands for tape of fixed width (`ST/SepTheory.lean:261`). -/
def NegativeSep {G : QGroup} (w : ℝ) (cost : Profile G → EReal) : Prop :=
  ∀ ⦃F U : Set G⦄, IsCompact F → IsOpen U → F ⊆ U →
    ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atBot,
      ∀ B : Box, B.ell = ℓ → B.lo = t → B.mass = w →
        ∃ P, B.sector F ≤ P ∧ P ≤ B.sector U ∧ cost P ≤ ↑ε

/-- Cheap enlargement and negative-band separator service (`ST/Services.lean:15`). -/
class CheapService [EvalTheory] : Prop where
  cheap {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Seeded R) {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop)
      {w : ℝ} (hw : 0 < w) :
    rotCheap R U w (fun P => len (F.ker w P) / F.fam.ρ)
  negativeSep {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Seeded R) {w : ℝ} (hw : 0 < w) :
    NegativeSep w (F.h w)

/-- Regularity approximation and kernel laws (`ST/Services.lean:27`). -/
structure STLaw {W : Coh} {S : GoodSet} {G : QGroup} (F : PhaseRF W S G) : Prop where
  layerable : ProfileLayerable F.Test
  dense : Dense {P | F.Test P}
  visible (w P) : W.Visible (F.fam.T w) (F.ker w P)
  visible_slotKer (B w P) : W.Visible (F.fam.S B w) (F.slotKer B w P)
  low (w : ℝ) (P : Profile G) :
    W.Cheap (F.fam.T w) atTop (fun n => F.ker w (profileRt P (Z.tau (-n))))
  focus {w : ℝ} (hw : 0 < w) (z : Z G) {ε : ℝ} (hε : 0 < ε) :
    ∃ P, F.Test P ∧ P.ThinAt z ε ∧ 0 < P.mass ∧
      F.h w P ≤ ↑(w * P.comass + ε * P.mass : ℝ)

/-- Upgrade service from `Seeded` + `Haar` to `Prefull` and `STLaw` (`ST/Services.lean:38`). -/
class UpgradeService [EvalTheory] : Prop where
  prefull {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Seeded R) (r : R.Haar) : F.Prefull R
  law {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Prefull R) : STLaw F

end Conjectures.Bsd.RadcomMegaC04C06
