import ConstantFrob
namespace ResearchSupport.Defs.Ramanujan.C3
open Field IsLocalRing
variable {F : Type} [Field F] {v u : Ramanujan.Place F}

def FixesConstants (g : absoluteGaloisGroup F) : Prop :=
  ∀ (q n : ℕ) [ExpChar (AlgebraicClosure F) q], 1 < q^n →
    ∀ x : AlgebraicClosure F, x^(q^n) = x → galAct g x = x

theorem constant_power (p : PlaceLift v) (d : ℕ)
    (q n : ℕ) [ExpChar (AlgebraicClosure F) q] (hn : 1 < q ^ n)
    (x : AlgebraicClosure F) (hx : x ^ (q^n) = x) :
    galAct ((p.toGlobal p.frame.frob)⁻¹ ^ d) x = x ^ (Nat.card (ResidueField v.val)^d) := by
  induction d with
  | zero => rw [pow_zero,pow_zero,pow_one];rfl
  | succ d ih =>
    rw [pow_succ,pow_succ,pow_mul]
    change galAct ((p.toGlobal p.frame.frob)⁻¹ ^ d) (galAct (p.toGlobal p.frame.frob)⁻¹ x) = _
    rw [constant_frob p q n hn x hx,map_pow,ih]

theorem degree_difference (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (p : PlaceLift v) (a : PlaceLift u) :
    FixesConstants ((p.toGlobal p.frame.frob) ^ placeDegree k u *
      (a.toGlobal a.frame.frob)⁻¹ ^ placeDegree k v) := by
  intro q n _ hn x hx
  have e : galAct ((a.toGlobal a.frame.frob)⁻¹ ^ placeDegree k v) x =
      galAct ((p.toGlobal p.frame.frob)⁻¹ ^ placeDegree k u) x := by
    rw [constant_power a _ q n hn x hx,constant_power p _ q n hn x hx,
      GRPeriods.residue_card k u,GRPeriods.residue_card k v,← pow_mul,← pow_mul,mul_comm]
  change galAct ((p.toGlobal p.frame.frob)^placeDegree k u)
    (galAct ((a.toGlobal a.frame.frob)⁻¹ ^ placeDegree k v) x) = _
  rw [e,inv_pow]
  exact (galAct ((p.toGlobal p.frame.frob)^placeDegree k u)).apply_symm_apply x
