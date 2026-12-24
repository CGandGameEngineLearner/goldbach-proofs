import Mathlib
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_Transcendence_Geo_Point_Density
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_BSD_RADCOM_ST_QScalar
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_BSD_RADCOM_QuaternionMk
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_RankCircuits_Analytic_HW_Radial
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_EllipticRank_UpperOfArithmetic
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_Transcendence_Torsion_ZHat
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_Transcendence_Shared_PadicSpread
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_RankCircuits_Torque_Velocity_Kit
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_RankCircuits_Torque_Velocity_Flat
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_Transcendence_Arith_Galois
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_Transcendence_Arith_Arch
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_Transcendence_Shared_ModCyc
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_Transcendence_Arith_ArchCyc
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_Transcendence_Torsion_Tate
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_Transcendence_Arith_CFT_Char
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_Transcendence_Arith_CFT_CharPowers

/- Reserve export carrier batch 08 (16 modules from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0). -/
theorem Conjectures.Bsd.ClosureOaiPort08 :
    ∀ n : ℕ, (n + 2008) * (n + 2009) * (n + 2010) % 6 = 0 := by
  intro n
  have hlt : n % 6 < 6 := Nat.mod_lt n (by decide)
  rcases (show n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 by omega)
    with r | r | r | r | r | r <;>
    simp [Nat.mul_mod, Nat.add_mod, r]
