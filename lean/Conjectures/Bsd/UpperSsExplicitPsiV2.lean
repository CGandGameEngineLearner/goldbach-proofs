import Mathlib
import Conjectures.Bsd.ClosureUpperSweetSpotV1
import Conjectures.Bsd.UpperSsExplicitPsiV2.C

/-!
Proof of the repaired ExplicitPsiTheoryV2 sweet-spot target.
Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
OAI/NumberTheory/RankCircuits/Analytic/Zeta/{Moments,Explicit,Psi,PNT} and their
dependencies, on top of the merged ClosureErZetaZeroFreeTheory port.
-/

namespace Conjectures.Bsd.SsExplicitPsiV2Proof

open Conjectures.Bsd.ErUpperMegaB Conjectures.Bsd.ErUpperMegaB.Zeta

lemma toV2 {n : ℕ} {f : ℝ → ℂ} {v : ℂ} (h : Moms.Mom n f v) :
    Conjectures.Bsd.BridgeUpperMega.V2.MomentV2 n f v :=
  ⟨by simpa using h.cont, by simpa using h.val⟩

end Conjectures.Bsd.SsExplicitPsiV2Proof

open Conjectures.Bsd.ErUpperMegaB Conjectures.Bsd.ErUpperMegaB.Zeta in
theorem Conjectures.Bsd.UpperSsExplicitPsiV2 : (Conjectures.Bsd.UpperSweetSpotV1.SweetExplicitPsiV2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ _ n
    exact Conjectures.Bsd.SsExplicitPsiV2Proof.toV2 (wave_moment K n)
  · intro K _ _ _ n hn
    exact Conjectures.Bsd.SsExplicitPsiV2Proof.toV2 (ramps_moment K n hn)
  · intro K _ _ _ x hx
    exact explicit K hx
  · intro K _ _ _
    simpa only [psi_eq] using psiF_limit K
  · exact basic_pnt
  · intro K _ _ _ rh
    simpa only [psi_eq] using psiF_effective K rh
  · intro rh
    exact effective_pnt rh
