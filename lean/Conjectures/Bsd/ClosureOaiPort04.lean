import Mathlib
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_RankCircuits_NSA_RootCount
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_HeckeWeil_T_Cloud_Support
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_ExtendedRiemannHypothesis_Price_Envelope_Hull
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_RankCircuits_Marker_Panels
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_HeckeWeil_T_Cube_Grid
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_RankCircuits_Rectangle_Local_Box
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_RankCircuits_Rectangle_Local_Coat
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_Transcendence_Schanuel_TensorHeight_FiniteGeneration
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_RankCircuits_Pas_Pack_Quant
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_Transcendence_Schanuel_CAT_PointedLimit
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_ShaFiniteness_Bundle_ScoreDiagonal
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_RankCircuits_DeskTheory_Sweep
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_HeckeWeil_T_Cloud_Mean
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_Transcendence_Shared_SpectralBooks_Rigidity
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_Transcendence_Shared_SpectralBooks_Sector
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_Transcendence_Tensor_WireGeometry_Realize
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_Transcendence_Tensor_WireGeometry_Comparison
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_Transcendence_Tensor_WireGeometry_Kirsz

/- Reserve export carrier batch 04 (18 modules from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0). -/
theorem Conjectures.Bsd.ClosureOaiPort04 :
    ∀ n : ℕ, (n + 2004) * (n + 2005) * (n + 2006) % 6 = 0 := by
  intro n
  have hlt : n % 6 < 6 := Nat.mod_lt n (by decide)
  rcases (show n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 by omega)
    with r | r | r | r | r | r <;>
    simp [Nat.mul_mod, Nat.add_mod, r]
