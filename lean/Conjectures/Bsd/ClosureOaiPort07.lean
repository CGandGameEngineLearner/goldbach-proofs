import Mathlib
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_Transcendence_Tensor_Diagonal_Flavor
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_RankCircuits_Chip_Book
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_BSD_RADCOM_C10_Assembly_Ends
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_RankCircuits_Torque_Sticky_Rank
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_HeckeWeil_Prism_PL_Pair
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_BSD_RADCOM_C04_Jet_Slot
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_BSD_RADCOM_C04_Jet_Blade
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_Transcendence_Tensor_Diagonal_Near
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_RankCircuits_Torque_Sticky_Soft
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_Transcendence_Geo_Smooth_RingTangentDefs
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_EllipticRank_Apex_Burke_Mean
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_ShaFiniteness_Tape_History
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_Transcendence_Tensor_Diagonal_Map
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_Transcendence_Tensor_Diagonal_Disk
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_RankCircuits_Torque_Sticky_Path
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_Transcendence_Tensor_Layout
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_ExtendedRiemannHypothesis_Price_IRes
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_EllipticRank_Star_CV
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_Transcendence_Shared_PowerSpan
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_RankCircuits_Modular_Comparison
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_ExtendedRiemannHypothesis_Price_Joint_Cut
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_RankCircuits_Modular_Binary
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_Transcendence_Tensor_Diagonal_Clip
import Conjectures.Bsd.ClosureOaiPort07.OAI_LinearAlgebra_TensorProduct_Induction
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_RankCircuits_Over
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_RankCircuits_Over_Embeddings

/- Reserve export carrier batch 07 (26 modules from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0). -/
theorem Conjectures.Bsd.ClosureOaiPort07 :
    ∀ n : ℕ, (n + 2007) * (n + 2008) * (n + 2009) % 6 = 0 := by
  intro n
  have hlt : n % 6 < 6 := Nat.mod_lt n (by decide)
  rcases (show n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 by omega)
    with r | r | r | r | r | r <;>
    simp [Nat.mul_mod, Nat.add_mod, r]
