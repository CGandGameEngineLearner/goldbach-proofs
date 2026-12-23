import Conjectures.ArxivProblems.KuperbergArea.Defs

namespace KuperbergArea

/-! ### Section 1: Exact Integer Polynomial Engine (Degree 1, 2, 4) -/

structure P1 where
  c000 : ℤ
  c001 : ℤ
  c010 : ℤ
  c100 : ℤ

structure P2 where
  c000 : ℤ
  c001 : ℤ
  c010 : ℤ
  c100 : ℤ
  c002 : ℤ
  c011 : ℤ
  c020 : ℤ
  c101 : ℤ
  c110 : ℤ
  c200 : ℤ

structure P4 where
  c000 : ℤ
  c001 : ℤ
  c010 : ℤ
  c100 : ℤ
  c002 : ℤ
  c011 : ℤ
  c020 : ℤ
  c101 : ℤ
  c110 : ℤ
  c200 : ℤ
  c003 : ℤ
  c012 : ℤ
  c021 : ℤ
  c030 : ℤ
  c102 : ℤ
  c111 : ℤ
  c120 : ℤ
  c201 : ℤ
  c210 : ℤ
  c300 : ℤ
  c004 : ℤ
  c013 : ℤ
  c022 : ℤ
  c031 : ℤ
  c040 : ℤ
  c103 : ℤ
  c112 : ℤ
  c121 : ℤ
  c130 : ℤ
  c202 : ℤ
  c211 : ℤ
  c220 : ℤ
  c301 : ℤ
  c310 : ℤ
  c400 : ℤ

def P1.zero : P1 := ⟨0, 0, 0, 0⟩

def P1.toP2 (p : P1) : P2 :=
  ⟨p.c000, p.c001, p.c010, p.c100, 0, 0, 0, 0, 0, 0⟩

def P1.eval (p : P1) (ξ η ζ : ℝ) : ℝ :=
  (p.c000 : ℝ) + (p.c001 : ℝ) * (ζ) + (p.c010 : ℝ) * (η) + (p.c100 : ℝ) * (ξ)

def P1.mul (p q : P1) : P2 where
  c000 := p.c000 * q.c000
  c001 := p.c000 * q.c001 + p.c001 * q.c000
  c010 := p.c000 * q.c010 + p.c010 * q.c000
  c100 := p.c000 * q.c100 + p.c100 * q.c000
  c002 := p.c001 * q.c001
  c011 := p.c001 * q.c010 + p.c010 * q.c001
  c020 := p.c010 * q.c010
  c101 := p.c001 * q.c100 + p.c100 * q.c001
  c110 := p.c010 * q.c100 + p.c100 * q.c010
  c200 := p.c100 * q.c100

def P2.zero : P2 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def P2.eval (p : P2) (ξ η ζ : ℝ) : ℝ :=
  (p.c000 : ℝ) +
  (p.c001 : ℝ) * (ζ) +
  (p.c010 : ℝ) * (η) +
  (p.c100 : ℝ) * (ξ) +
  (p.c002 : ℝ) * (ζ ^ 2) +
  (p.c011 : ℝ) * (η * ζ) +
  (p.c020 : ℝ) * (η ^ 2) +
  (p.c101 : ℝ) * (ξ * ζ) +
  (p.c110 : ℝ) * (ξ * η) +
  (p.c200 : ℝ) * (ξ ^ 2)

def P2.mul (p q : P2) : P4 where
  c000 := p.c000 * q.c000
  c001 := p.c000 * q.c001 + p.c001 * q.c000
  c010 := p.c000 * q.c010 + p.c010 * q.c000
  c100 := p.c000 * q.c100 + p.c100 * q.c000
  c002 := p.c000 * q.c002 + p.c001 * q.c001 + p.c002 * q.c000
  c011 := p.c000 * q.c011 + p.c001 * q.c010 + p.c010 * q.c001 + p.c011 * q.c000
  c020 := p.c000 * q.c020 + p.c010 * q.c010 + p.c020 * q.c000
  c101 := p.c000 * q.c101 + p.c001 * q.c100 + p.c100 * q.c001 + p.c101 * q.c000
  c110 := p.c000 * q.c110 + p.c010 * q.c100 + p.c100 * q.c010 + p.c110 * q.c000
  c200 := p.c000 * q.c200 + p.c100 * q.c100 + p.c200 * q.c000
  c003 := p.c001 * q.c002 + p.c002 * q.c001
  c012 := p.c001 * q.c011 + p.c010 * q.c002 + p.c002 * q.c010 + p.c011 * q.c001
  c021 := p.c001 * q.c020 + p.c010 * q.c011 + p.c011 * q.c010 + p.c020 * q.c001
  c030 := p.c010 * q.c020 + p.c020 * q.c010
  c102 := p.c001 * q.c101 + p.c100 * q.c002 + p.c002 * q.c100 + p.c101 * q.c001
  c111 := p.c001 * q.c110 + p.c010 * q.c101 + p.c100 * q.c011 + p.c011 * q.c100 + p.c101 * q.c010 + p.c110 * q.c001
  c120 := p.c010 * q.c110 + p.c100 * q.c020 + p.c020 * q.c100 + p.c110 * q.c010
  c201 := p.c001 * q.c200 + p.c100 * q.c101 + p.c101 * q.c100 + p.c200 * q.c001
  c210 := p.c010 * q.c200 + p.c100 * q.c110 + p.c110 * q.c100 + p.c200 * q.c010
  c300 := p.c100 * q.c200 + p.c200 * q.c100
  c004 := p.c002 * q.c002
  c013 := p.c002 * q.c011 + p.c011 * q.c002
  c022 := p.c002 * q.c020 + p.c011 * q.c011 + p.c020 * q.c002
  c031 := p.c011 * q.c020 + p.c020 * q.c011
  c040 := p.c020 * q.c020
  c103 := p.c002 * q.c101 + p.c101 * q.c002
  c112 := p.c002 * q.c110 + p.c011 * q.c101 + p.c101 * q.c011 + p.c110 * q.c002
  c121 := p.c011 * q.c110 + p.c020 * q.c101 + p.c101 * q.c020 + p.c110 * q.c011
  c130 := p.c020 * q.c110 + p.c110 * q.c020
  c202 := p.c002 * q.c200 + p.c101 * q.c101 + p.c200 * q.c002
  c211 := p.c011 * q.c200 + p.c101 * q.c110 + p.c110 * q.c101 + p.c200 * q.c011
  c220 := p.c020 * q.c200 + p.c110 * q.c110 + p.c200 * q.c020
  c301 := p.c101 * q.c200 + p.c200 * q.c101
  c310 := p.c110 * q.c200 + p.c200 * q.c110
  c400 := p.c200 * q.c200

def P4.zero : P4 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def P4.add (p q : P4) : P4 :=
  ⟨p.c000 + q.c000, p.c001 + q.c001, p.c010 + q.c010, p.c100 + q.c100, p.c002 + q.c002, p.c011 + q.c011, p.c020 + q.c020, p.c101 + q.c101, p.c110 + q.c110, p.c200 + q.c200, p.c003 + q.c003, p.c012 + q.c012, p.c021 + q.c021, p.c030 + q.c030, p.c102 + q.c102, p.c111 + q.c111, p.c120 + q.c120, p.c201 + q.c201, p.c210 + q.c210, p.c300 + q.c300, p.c004 + q.c004, p.c013 + q.c013, p.c022 + q.c022, p.c031 + q.c031, p.c040 + q.c040, p.c103 + q.c103, p.c112 + q.c112, p.c121 + q.c121, p.c130 + q.c130, p.c202 + q.c202, p.c211 + q.c211, p.c220 + q.c220, p.c301 + q.c301, p.c310 + q.c310, p.c400 + q.c400⟩

def P4.sub (p q : P4) : P4 :=
  ⟨p.c000 - q.c000, p.c001 - q.c001, p.c010 - q.c010, p.c100 - q.c100, p.c002 - q.c002, p.c011 - q.c011, p.c020 - q.c020, p.c101 - q.c101, p.c110 - q.c110, p.c200 - q.c200, p.c003 - q.c003, p.c012 - q.c012, p.c021 - q.c021, p.c030 - q.c030, p.c102 - q.c102, p.c111 - q.c111, p.c120 - q.c120, p.c201 - q.c201, p.c210 - q.c210, p.c300 - q.c300, p.c004 - q.c004, p.c013 - q.c013, p.c022 - q.c022, p.c031 - q.c031, p.c040 - q.c040, p.c103 - q.c103, p.c112 - q.c112, p.c121 - q.c121, p.c130 - q.c130, p.c202 - q.c202, p.c211 - q.c211, p.c220 - q.c220, p.c301 - q.c301, p.c310 - q.c310, p.c400 - q.c400⟩

def P4.neg (p : P4) : P4 :=
  ⟨-p.c000, -p.c001, -p.c010, -p.c100, -p.c002, -p.c011, -p.c020, -p.c101, -p.c110, -p.c200, -p.c003, -p.c012, -p.c021, -p.c030, -p.c102, -p.c111, -p.c120, -p.c201, -p.c210, -p.c300, -p.c004, -p.c013, -p.c022, -p.c031, -p.c040, -p.c103, -p.c112, -p.c121, -p.c130, -p.c202, -p.c211, -p.c220, -p.c301, -p.c310, -p.c400⟩

def P4.smul (k : ℤ) (p : P4) : P4 :=
  ⟨k * p.c000, k * p.c001, k * p.c010, k * p.c100, k * p.c002, k * p.c011, k * p.c020, k * p.c101, k * p.c110, k * p.c200, k * p.c003, k * p.c012, k * p.c021, k * p.c030, k * p.c102, k * p.c111, k * p.c120, k * p.c201, k * p.c210, k * p.c300, k * p.c004, k * p.c013, k * p.c022, k * p.c031, k * p.c040, k * p.c103, k * p.c112, k * p.c121, k * p.c130, k * p.c202, k * p.c211, k * p.c220, k * p.c301, k * p.c310, k * p.c400⟩

def P4.evalNonConst (p : P4) (ξ η ζ : ℝ) : ℝ :=
  (p.c001 : ℝ) * (ζ) +
  (p.c010 : ℝ) * (η) +
  (p.c100 : ℝ) * (ξ) +
  (p.c002 : ℝ) * (ζ ^ 2) +
  (p.c011 : ℝ) * (η * ζ) +
  (p.c020 : ℝ) * (η ^ 2) +
  (p.c101 : ℝ) * (ξ * ζ) +
  (p.c110 : ℝ) * (ξ * η) +
  (p.c200 : ℝ) * (ξ ^ 2) +
  (p.c003 : ℝ) * (ζ ^ 3) +
  (p.c012 : ℝ) * (η * ζ ^ 2) +
  (p.c021 : ℝ) * (η ^ 2 * ζ) +
  (p.c030 : ℝ) * (η ^ 3) +
  (p.c102 : ℝ) * (ξ * ζ ^ 2) +
  (p.c111 : ℝ) * (ξ * η * ζ) +
  (p.c120 : ℝ) * (ξ * η ^ 2) +
  (p.c201 : ℝ) * (ξ ^ 2 * ζ) +
  (p.c210 : ℝ) * (ξ ^ 2 * η) +
  (p.c300 : ℝ) * (ξ ^ 3) +
  (p.c004 : ℝ) * (ζ ^ 4) +
  (p.c013 : ℝ) * (η * ζ ^ 3) +
  (p.c022 : ℝ) * (η ^ 2 * ζ ^ 2) +
  (p.c031 : ℝ) * (η ^ 3 * ζ) +
  (p.c040 : ℝ) * (η ^ 4) +
  (p.c103 : ℝ) * (ξ * ζ ^ 3) +
  (p.c112 : ℝ) * (ξ * η * ζ ^ 2) +
  (p.c121 : ℝ) * (ξ * η ^ 2 * ζ) +
  (p.c130 : ℝ) * (ξ * η ^ 3) +
  (p.c202 : ℝ) * (ξ ^ 2 * ζ ^ 2) +
  (p.c211 : ℝ) * (ξ ^ 2 * η * ζ) +
  (p.c220 : ℝ) * (ξ ^ 2 * η ^ 2) +
  (p.c301 : ℝ) * (ξ ^ 3 * ζ) +
  (p.c310 : ℝ) * (ξ ^ 3 * η) +
  (p.c400 : ℝ) * (ξ ^ 4)

def P4.eval (p : P4) (ξ η ζ : ℝ) : ℝ :=
  (p.c000 : ℝ) + p.evalNonConst ξ η ζ

def P4.l1NonConst (p : P4) : ℕ :=
  p.c001.natAbs + p.c010.natAbs + p.c100.natAbs + p.c002.natAbs + p.c011.natAbs + p.c020.natAbs + p.c101.natAbs + p.c110.natAbs + p.c200.natAbs + p.c003.natAbs + p.c012.natAbs + p.c021.natAbs + p.c030.natAbs + p.c102.natAbs + p.c111.natAbs + p.c120.natAbs + p.c201.natAbs + p.c210.natAbs + p.c300.natAbs + p.c004.natAbs + p.c013.natAbs + p.c022.natAbs + p.c031.natAbs + p.c040.natAbs + p.c103.natAbs + p.c112.natAbs + p.c121.natAbs + p.c130.natAbs + p.c202.natAbs + p.c211.natAbs + p.c220.natAbs + p.c301.natAbs + p.c310.natAbs + p.c400.natAbs

def P4.l1 (p : P4) : ℕ :=
  p.c000.natAbs + p.l1NonConst

lemma P1.eval_toP2 (p : P1) (ξ η ζ : ℝ) : p.toP2.eval ξ η ζ = p.eval ξ η ζ := by
  unfold P1.toP2 P2.eval P1.eval; push_cast; ring

lemma P1.eval_mul (p q : P1) (ξ η ζ : ℝ) :
    (P1.mul p q).eval ξ η ζ = p.eval ξ η ζ * q.eval ξ η ζ := by
  unfold P1.mul P2.eval P1.eval; push_cast; ring

lemma P2.eval_zero (ξ η ζ : ℝ) : P2.zero.eval ξ η ζ = 0 := by
  unfold P2.zero P2.eval; norm_num

lemma P4.eval_zero (ξ η ζ : ℝ) : P4.zero.eval ξ η ζ = 0 := by
  unfold P4.zero P4.eval P4.evalNonConst; norm_num

lemma P4.eval_add (p q : P4) (ξ η ζ : ℝ) :
    (P4.add p q).eval ξ η ζ = p.eval ξ η ζ + q.eval ξ η ζ := by
  unfold P4.add P4.eval P4.evalNonConst; push_cast; ring

lemma P4.eval_sub (p q : P4) (ξ η ζ : ℝ) :
    (P4.sub p q).eval ξ η ζ = p.eval ξ η ζ - q.eval ξ η ζ := by
  unfold P4.sub P4.eval P4.evalNonConst; push_cast; ring

lemma P4.eval_neg (p : P4) (ξ η ζ : ℝ) :
    (P4.neg p).eval ξ η ζ = -p.eval ξ η ζ := by
  unfold P4.neg P4.eval P4.evalNonConst; push_cast; ring

lemma P4.eval_smul (k : ℤ) (p : P4) (ξ η ζ : ℝ) :
    (P4.smul k p).eval ξ η ζ = (k : ℝ) * p.eval ξ η ζ := by
  unfold P4.smul P4.eval P4.evalNonConst; push_cast; ring

lemma P2.eval_mul (p q : P2) (ξ η ζ : ℝ) :
    (P2.mul p q).eval ξ η ζ = p.eval ξ η ζ * q.eval ξ η ζ := by
  have h1 : ((p.c000 : ℝ) + (p.c001 : ℝ) * (ζ) + (p.c010 : ℝ) * (η) + (p.c100 : ℝ) * (ξ)) * q.eval ξ η ζ =
      ((p.c000 : ℝ) * (q.c000 : ℝ)) + ((p.c000 : ℝ) * (q.c001 : ℝ) + (p.c001 : ℝ) * (q.c000 : ℝ)) * (ζ) + ((p.c000 : ℝ) * (q.c010 : ℝ) + (p.c010 : ℝ) * (q.c000 : ℝ)) * (η) + ((p.c000 : ℝ) * (q.c100 : ℝ) + (p.c100 : ℝ) * (q.c000 : ℝ)) * (ξ) + ((p.c000 : ℝ) * (q.c002 : ℝ) + (p.c001 : ℝ) * (q.c001 : ℝ)) * (ζ ^ 2) + ((p.c000 : ℝ) * (q.c011 : ℝ) + (p.c001 : ℝ) * (q.c010 : ℝ) + (p.c010 : ℝ) * (q.c001 : ℝ)) * (η * ζ) + ((p.c000 : ℝ) * (q.c020 : ℝ) + (p.c010 : ℝ) * (q.c010 : ℝ)) * (η ^ 2) + ((p.c000 : ℝ) * (q.c101 : ℝ) + (p.c001 : ℝ) * (q.c100 : ℝ) + (p.c100 : ℝ) * (q.c001 : ℝ)) * (ξ * ζ) + ((p.c000 : ℝ) * (q.c110 : ℝ) + (p.c010 : ℝ) * (q.c100 : ℝ) + (p.c100 : ℝ) * (q.c010 : ℝ)) * (ξ * η) + ((p.c000 : ℝ) * (q.c200 : ℝ) + (p.c100 : ℝ) * (q.c100 : ℝ)) * (ξ ^ 2) + ((p.c001 : ℝ) * (q.c002 : ℝ)) * (ζ ^ 3) + ((p.c001 : ℝ) * (q.c011 : ℝ) + (p.c010 : ℝ) * (q.c002 : ℝ)) * (η * ζ ^ 2) + ((p.c001 : ℝ) * (q.c020 : ℝ) + (p.c010 : ℝ) * (q.c011 : ℝ)) * (η ^ 2 * ζ) + ((p.c010 : ℝ) * (q.c020 : ℝ)) * (η ^ 3) + ((p.c001 : ℝ) * (q.c101 : ℝ) + (p.c100 : ℝ) * (q.c002 : ℝ)) * (ξ * ζ ^ 2) + ((p.c001 : ℝ) * (q.c110 : ℝ) + (p.c010 : ℝ) * (q.c101 : ℝ) + (p.c100 : ℝ) * (q.c011 : ℝ)) * (ξ * η * ζ) + ((p.c010 : ℝ) * (q.c110 : ℝ) + (p.c100 : ℝ) * (q.c020 : ℝ)) * (ξ * η ^ 2) + ((p.c001 : ℝ) * (q.c200 : ℝ) + (p.c100 : ℝ) * (q.c101 : ℝ)) * (ξ ^ 2 * ζ) + ((p.c010 : ℝ) * (q.c200 : ℝ) + (p.c100 : ℝ) * (q.c110 : ℝ)) * (ξ ^ 2 * η) + ((p.c100 : ℝ) * (q.c200 : ℝ)) * (ξ ^ 3) := by
    unfold P2.eval; ring
  have h2 : ((p.c002 : ℝ) * (ζ ^ 2) + (p.c011 : ℝ) * (η * ζ) + (p.c020 : ℝ) * (η ^ 2) + (p.c101 : ℝ) * (ξ * ζ) + (p.c110 : ℝ) * (ξ * η) + (p.c200 : ℝ) * (ξ ^ 2)) * q.eval ξ η ζ =
      ((p.c002 : ℝ) * (q.c000 : ℝ)) * (ζ ^ 2) + ((p.c011 : ℝ) * (q.c000 : ℝ)) * (η * ζ) + ((p.c020 : ℝ) * (q.c000 : ℝ)) * (η ^ 2) + ((p.c101 : ℝ) * (q.c000 : ℝ)) * (ξ * ζ) + ((p.c110 : ℝ) * (q.c000 : ℝ)) * (ξ * η) + ((p.c200 : ℝ) * (q.c000 : ℝ)) * (ξ ^ 2) + ((p.c002 : ℝ) * (q.c001 : ℝ)) * (ζ ^ 3) + ((p.c002 : ℝ) * (q.c010 : ℝ) + (p.c011 : ℝ) * (q.c001 : ℝ)) * (η * ζ ^ 2) + ((p.c011 : ℝ) * (q.c010 : ℝ) + (p.c020 : ℝ) * (q.c001 : ℝ)) * (η ^ 2 * ζ) + ((p.c020 : ℝ) * (q.c010 : ℝ)) * (η ^ 3) + ((p.c002 : ℝ) * (q.c100 : ℝ) + (p.c101 : ℝ) * (q.c001 : ℝ)) * (ξ * ζ ^ 2) + ((p.c011 : ℝ) * (q.c100 : ℝ) + (p.c101 : ℝ) * (q.c010 : ℝ) + (p.c110 : ℝ) * (q.c001 : ℝ)) * (ξ * η * ζ) + ((p.c020 : ℝ) * (q.c100 : ℝ) + (p.c110 : ℝ) * (q.c010 : ℝ)) * (ξ * η ^ 2) + ((p.c101 : ℝ) * (q.c100 : ℝ) + (p.c200 : ℝ) * (q.c001 : ℝ)) * (ξ ^ 2 * ζ) + ((p.c110 : ℝ) * (q.c100 : ℝ) + (p.c200 : ℝ) * (q.c010 : ℝ)) * (ξ ^ 2 * η) + ((p.c200 : ℝ) * (q.c100 : ℝ)) * (ξ ^ 3) + ((p.c002 : ℝ) * (q.c002 : ℝ)) * (ζ ^ 4) + ((p.c002 : ℝ) * (q.c011 : ℝ) + (p.c011 : ℝ) * (q.c002 : ℝ)) * (η * ζ ^ 3) + ((p.c002 : ℝ) * (q.c020 : ℝ) + (p.c011 : ℝ) * (q.c011 : ℝ) + (p.c020 : ℝ) * (q.c002 : ℝ)) * (η ^ 2 * ζ ^ 2) + ((p.c011 : ℝ) * (q.c020 : ℝ) + (p.c020 : ℝ) * (q.c011 : ℝ)) * (η ^ 3 * ζ) + ((p.c020 : ℝ) * (q.c020 : ℝ)) * (η ^ 4) + ((p.c002 : ℝ) * (q.c101 : ℝ) + (p.c101 : ℝ) * (q.c002 : ℝ)) * (ξ * ζ ^ 3) + ((p.c002 : ℝ) * (q.c110 : ℝ) + (p.c011 : ℝ) * (q.c101 : ℝ) + (p.c101 : ℝ) * (q.c011 : ℝ) + (p.c110 : ℝ) * (q.c002 : ℝ)) * (ξ * η * ζ ^ 2) + ((p.c011 : ℝ) * (q.c110 : ℝ) + (p.c020 : ℝ) * (q.c101 : ℝ) + (p.c101 : ℝ) * (q.c020 : ℝ) + (p.c110 : ℝ) * (q.c011 : ℝ)) * (ξ * η ^ 2 * ζ) + ((p.c020 : ℝ) * (q.c110 : ℝ) + (p.c110 : ℝ) * (q.c020 : ℝ)) * (ξ * η ^ 3) + ((p.c002 : ℝ) * (q.c200 : ℝ) + (p.c101 : ℝ) * (q.c101 : ℝ) + (p.c200 : ℝ) * (q.c002 : ℝ)) * (ξ ^ 2 * ζ ^ 2) + ((p.c011 : ℝ) * (q.c200 : ℝ) + (p.c101 : ℝ) * (q.c110 : ℝ) + (p.c110 : ℝ) * (q.c101 : ℝ) + (p.c200 : ℝ) * (q.c011 : ℝ)) * (ξ ^ 2 * η * ζ) + ((p.c020 : ℝ) * (q.c200 : ℝ) + (p.c110 : ℝ) * (q.c110 : ℝ) + (p.c200 : ℝ) * (q.c020 : ℝ)) * (ξ ^ 2 * η ^ 2) + ((p.c101 : ℝ) * (q.c200 : ℝ) + (p.c200 : ℝ) * (q.c101 : ℝ)) * (ξ ^ 3 * ζ) + ((p.c110 : ℝ) * (q.c200 : ℝ) + (p.c200 : ℝ) * (q.c110 : ℝ)) * (ξ ^ 3 * η) + ((p.c200 : ℝ) * (q.c200 : ℝ)) * (ξ ^ 4) := by
    unfold P2.eval; ring
  have hsum : p.eval ξ η ζ * q.eval ξ η ζ =
      ((p.c000 : ℝ) + (p.c001 : ℝ) * (ζ) + (p.c010 : ℝ) * (η) + (p.c100 : ℝ) * (ξ)) * q.eval ξ η ζ +
      ((p.c002 : ℝ) * (ζ ^ 2) + (p.c011 : ℝ) * (η * ζ) + (p.c020 : ℝ) * (η ^ 2) + (p.c101 : ℝ) * (ξ * ζ) + (p.c110 : ℝ) * (ξ * η) + (p.c200 : ℝ) * (ξ ^ 2)) * q.eval ξ η ζ := by
    unfold P2.eval; ring
  rw [hsum, h1, h2]
  unfold P2.mul P4.eval P4.evalNonConst; push_cast; ring

lemma abs_monomial_le_one {ξ η ζ : ℝ} (hξ : |ξ| ≤ 1) (hη : |η| ≤ 1) (hζ : |ζ| ≤ 1)
    (a b c : ℕ) : |ξ ^ a * η ^ b * ζ ^ c| ≤ 1 := by
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  have h1 : |ξ| ^ a ≤ 1 := pow_le_one₀ (abs_nonneg ξ) hξ
  have h2 : |η| ^ b ≤ 1 := pow_le_one₀ (abs_nonneg η) hη
  have h3 : |ζ| ^ c ≤ 1 := pow_le_one₀ (abs_nonneg ζ) hζ
  have h12 : |ξ| ^ a * |η| ^ b ≤ 1 := by nlinarith [pow_nonneg (abs_nonneg ξ) a, pow_nonneg (abs_nonneg η) b]
  nlinarith [pow_nonneg (abs_nonneg ξ) a, pow_nonneg (abs_nonneg η) b, pow_nonneg (abs_nonneg ζ) c]

lemma abs_int_mul_le {k : ℤ} {m : ℝ} (hm : |m| ≤ 1) :
    |(k : ℝ) * m| ≤ ((k.natAbs : ℕ) : ℝ) := by
  have hk : |(k : ℝ)| = ((k.natAbs : ℕ) : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [abs_mul, hk]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) hm

lemma P4.abs_evalNonConst_le (p : P4) {ξ η ζ : ℝ}
    (hξ : |ξ| ≤ 1) (hη : |η| ≤ 1) (hζ : |ζ| ≤ 1) :
    |p.evalNonConst ξ η ζ| ≤ (p.l1NonConst : ℝ) := by
  unfold P4.evalNonConst P4.l1NonConst
  push_cast
  have ht0 : |(p.c001 : ℝ) * (ζ)| ≤ ((p.c001.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 0 0 1
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht1 : |(p.c010 : ℝ) * (η)| ≤ ((p.c010.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 0 1 0
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht2 : |(p.c100 : ℝ) * (ξ)| ≤ ((p.c100.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 1 0 0
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht3 : |(p.c002 : ℝ) * (ζ ^ 2)| ≤ ((p.c002.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 0 0 2
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht4 : |(p.c011 : ℝ) * (η * ζ)| ≤ ((p.c011.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 0 1 1
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht5 : |(p.c020 : ℝ) * (η ^ 2)| ≤ ((p.c020.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 0 2 0
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht6 : |(p.c101 : ℝ) * (ξ * ζ)| ≤ ((p.c101.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 1 0 1
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht7 : |(p.c110 : ℝ) * (ξ * η)| ≤ ((p.c110.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 1 1 0
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht8 : |(p.c200 : ℝ) * (ξ ^ 2)| ≤ ((p.c200.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 2 0 0
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht9 : |(p.c003 : ℝ) * (ζ ^ 3)| ≤ ((p.c003.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 0 0 3
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht10 : |(p.c012 : ℝ) * (η * ζ ^ 2)| ≤ ((p.c012.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 0 1 2
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht11 : |(p.c021 : ℝ) * (η ^ 2 * ζ)| ≤ ((p.c021.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 0 2 1
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht12 : |(p.c030 : ℝ) * (η ^ 3)| ≤ ((p.c030.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 0 3 0
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht13 : |(p.c102 : ℝ) * (ξ * ζ ^ 2)| ≤ ((p.c102.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 1 0 2
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht14 : |(p.c111 : ℝ) * (ξ * η * ζ)| ≤ ((p.c111.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 1 1 1
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht15 : |(p.c120 : ℝ) * (ξ * η ^ 2)| ≤ ((p.c120.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 1 2 0
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht16 : |(p.c201 : ℝ) * (ξ ^ 2 * ζ)| ≤ ((p.c201.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 2 0 1
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht17 : |(p.c210 : ℝ) * (ξ ^ 2 * η)| ≤ ((p.c210.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 2 1 0
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht18 : |(p.c300 : ℝ) * (ξ ^ 3)| ≤ ((p.c300.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 3 0 0
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht19 : |(p.c004 : ℝ) * (ζ ^ 4)| ≤ ((p.c004.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 0 0 4
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht20 : |(p.c013 : ℝ) * (η * ζ ^ 3)| ≤ ((p.c013.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 0 1 3
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht21 : |(p.c022 : ℝ) * (η ^ 2 * ζ ^ 2)| ≤ ((p.c022.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 0 2 2
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht22 : |(p.c031 : ℝ) * (η ^ 3 * ζ)| ≤ ((p.c031.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 0 3 1
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht23 : |(p.c040 : ℝ) * (η ^ 4)| ≤ ((p.c040.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 0 4 0
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht24 : |(p.c103 : ℝ) * (ξ * ζ ^ 3)| ≤ ((p.c103.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 1 0 3
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht25 : |(p.c112 : ℝ) * (ξ * η * ζ ^ 2)| ≤ ((p.c112.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 1 1 2
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht26 : |(p.c121 : ℝ) * (ξ * η ^ 2 * ζ)| ≤ ((p.c121.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 1 2 1
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht27 : |(p.c130 : ℝ) * (ξ * η ^ 3)| ≤ ((p.c130.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 1 3 0
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht28 : |(p.c202 : ℝ) * (ξ ^ 2 * ζ ^ 2)| ≤ ((p.c202.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 2 0 2
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht29 : |(p.c211 : ℝ) * (ξ ^ 2 * η * ζ)| ≤ ((p.c211.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 2 1 1
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht30 : |(p.c220 : ℝ) * (ξ ^ 2 * η ^ 2)| ≤ ((p.c220.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 2 2 0
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht31 : |(p.c301 : ℝ) * (ξ ^ 3 * ζ)| ≤ ((p.c301.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 3 0 1
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht32 : |(p.c310 : ℝ) * (ξ ^ 3 * η)| ≤ ((p.c310.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 3 1 0
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have ht33 : |(p.c400 : ℝ) * (ξ ^ 4)| ≤ ((p.c400.natAbs : ℕ) : ℝ) := by
    refine abs_int_mul_le ?_
    have hm := abs_monomial_le_one hξ hη hζ 4 0 0
    simpa [pow_zero, pow_one, one_mul, mul_one, mul_assoc] using hm
  have hstep : ∀ (x y bx by_ : ℝ), |x| ≤ bx → |y| ≤ by_ → |x + y| ≤ bx + by_ :=
    fun x y bx by_ hx hy => (abs_add_le x y).trans (add_le_add hx hy)
  exact hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (hstep _ _ _ _ (ht0) ht1) ht2) ht3) ht4) ht5) ht6) ht7) ht8) ht9) ht10) ht11) ht12) ht13) ht14) ht15) ht16) ht17) ht18) ht19) ht20) ht21) ht22) ht23) ht24) ht25) ht26) ht27) ht28) ht29) ht30) ht31) ht32) ht33

lemma P4.abs_eval_le_l1 (p : P4) {ξ η ζ : ℝ}
    (hξ : |ξ| ≤ 1) (hη : |η| ≤ 1) (hζ : |ζ| ≤ 1) :
    |p.eval ξ η ζ| ≤ (p.l1 : ℝ) := by
  unfold P4.eval P4.l1
  push_cast
  have h0 : |(p.c000 : ℝ)| = ((p.c000.natAbs : ℕ) : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hnc := p.abs_evalNonConst_le hξ hη hζ
  calc |(p.c000 : ℝ) + p.evalNonConst ξ η ζ|
      ≤ |(p.c000 : ℝ)| + |p.evalNonConst ξ η ζ| := abs_add_le _ _
    _ ≤ ((p.c000.natAbs : ℕ) : ℝ) + (p.l1NonConst : ℝ) := by linarith

lemma P4.lower_le_eval (p : P4) {ξ η ζ : ℝ}
    (hξ : |ξ| ≤ 1) (hη : |η| ≤ 1) (hζ : |ζ| ≤ 1) :
    (p.c000 : ℝ) - (p.l1NonConst : ℝ) ≤ p.eval ξ η ζ := by
  unfold P4.eval
  have hnc := (abs_le.mp (p.abs_evalNonConst_le hξ hη hζ)).1
  linarith

lemma P4.two_const_sub_l1_le_eval (p : P4) {ξ η ζ : ℝ}
    (hξ : |ξ| ≤ 1) (hη : |η| ≤ 1) (hζ : |ζ| ≤ 1) :
    (2 * p.c000 - (p.l1 : ℤ) : ℝ) ≤ p.eval ξ η ζ := by
  have hl := p.lower_le_eval hξ hη hζ
  have hnat : (p.c000 : ℝ) ≤ |(p.c000 : ℝ)| := le_abs_self _
  unfold P4.l1
  push_cast
  linarith

def sumP4 {α : Type} (L : List α) (f : α → P4) : P4 :=
  L.foldr (fun x acc => P4.add (f x) acc) P4.zero

lemma eval_sumP4 {α : Type} (L : List α) (f : α → P4) (g : α → ℝ) (s ξ η ζ : ℝ)
    (h : ∀ x ∈ L, (f x).eval ξ η ζ = s * g x) :
    (sumP4 L f).eval ξ η ζ = s * (L.map g).sum := by
  induction L with
  | nil => simp [sumP4, P4.eval_zero]
  | cons x xs ih =>
    simp only [sumP4, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [P4.eval_add, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    ring

/-! ### Section 2: Geometric Parameters and Scaled Geometry -/

noncomputable section

def xi4 (E : ℝ) : ℝ := 4 * E - 1
def eta4 (C : ℝ) : ℝ := 2 * C - 3
def zeta4 (r : ℝ) : ℝ := 2 * r - 1
def Q0_4 (C : ℝ) : ℝ := 2 * C
def D4 (C r : ℝ) : ℝ := C - 1 - r
def a4 (E C : ℝ) : ℝ := (C - E) / 2
def b4 (E C : ℝ) : ℝ := (C + E) / 2
def R4 (E C : ℝ) : ℝ := (5963 / 1000 : ℝ) * Q0_4 C - 4 * (2 + E ^ 2 + C ^ 2)
def hScale4 : ℝ := 530000000

lemma abs_xi4_le_one {E : ℝ} (h0 : 0 ≤ E) (h1 : E ≤ 1 / 2) : |xi4 E| ≤ 1 := by
  unfold xi4; rw [abs_le]; constructor <;> linarith

lemma abs_eta4_le_one {C : ℝ} (h0 : 1 ≤ C) (h1 : C ≤ 2) : |eta4 C| ≤ 1 := by
  unfold eta4; rw [abs_le]; constructor <;> linarith

lemma abs_zeta4_le_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : |zeta4 r| ≤ 1 := by
  unfold zeta4; rw [abs_le]; constructor <;> linarith

def QZ4 (E C r : ℝ) : Fin 8 → Pt
  | 0 => (Q0_4 C, 0)
  | 1 => (2 * r + 2 + 2 * b4 E C * E, 2 * C * b4 E C)
  | 2 => (0, Q0_4 C)
  | 3 => (2 * r - 2 + 2 * a4 E C * E, 2 * C * a4 E C)
  | 4 => (-Q0_4 C, 0)
  | 5 => (2 * r - 2 - 2 * b4 E C * E, -2 * C * b4 E C)
  | 6 => (0, -Q0_4 C)
  | 7 => (2 * r + 2 - 2 * a4 E C * E, -2 * C * a4 E C)

def Qn4 (E C r : ℝ) : Fin 10 → Pt
  | 0 => -rot90 (QZ4 E C r 1 - QZ4 E C r 0)
  | 1 => -rot90 (QZ4 E C r 2 - QZ4 E C r 1)
  | 2 => -rot90 (QZ4 E C r 3 - QZ4 E C r 2)
  | 3 => -rot90 (QZ4 E C r 4 - QZ4 E C r 3)
  | 4 => -rot90 (QZ4 E C r 5 - QZ4 E C r 4)
  | 5 => -rot90 (QZ4 E C r 6 - QZ4 E C r 5)
  | 6 => -rot90 (QZ4 E C r 7 - QZ4 E C r 6)
  | 7 => -rot90 (QZ4 E C r 0 - QZ4 E C r 7)
  | 8 => -rot90 (QZ4 E C r 4 - QZ4 E C r 1)
  | 9 => -rot90 (QZ4 E C r 7 - QZ4 E C r 4)

def Qh4 (E C r : ℝ) : Fin 8 → ℝ
  | 0 => det2 (AVert 0) (QZ4 E C r 1)
  | 1 => det2 (QZ4 E C r 1) (AVert 1)
  | 2 => det2 (AVert 1) (QZ4 E C r 3)
  | 3 => det2 (QZ4 E C r 3) (AVert 2)
  | 4 => det2 (AVert 2) (QZ4 E C r 5)
  | 5 => det2 (QZ4 E C r 5) (AVert 3)
  | 6 => det2 (AVert 3) (QZ4 E C r 7)
  | 7 => det2 (QZ4 E C r 7) (AVert 0)

lemma sum_Qh4 (E C r : ℝ) : ∑ j : Fin 8, Qh4 E C r j = 4 * (2 + E ^ 2 + C ^ 2) := by
  rw [Fin.sum_univ_eight]
  simp [Qh4, QZ4, AVert, det2, a4, b4]
  ring

def Qn4_P2x : Fin 10 → P2
  | 0 => ⟨42, 0, 26, 6, 0, 0, 4, 0, 2, 0⟩
  | 1 => ⟨6, 0, -10, -6, 0, 0, -4, 0, -2, 0⟩
  | 2 => ⟨-18, 0, 6, -6, 0, 0, 4, 0, -2, 0⟩
  | 3 => ⟨-30, 0, -22, 6, 0, 0, -4, 0, 2, 0⟩
  | 4 => ⟨-42, 0, -26, -6, 0, 0, -4, 0, -2, 0⟩
  | 5 => ⟨-6, 0, 10, 6, 0, 0, 4, 0, 2, 0⟩
  | 6 => ⟨18, 0, -6, 6, 0, 0, -4, 0, 2, 0⟩
  | 7 => ⟨30, 0, 22, -6, 0, 0, 4, 0, -2, 0⟩
  | 8 => ⟨-42, 0, -26, -6, 0, 0, -4, 0, -2, 0⟩
  | 9 => ⟨-30, 0, -22, 6, 0, 0, -4, 0, 2, 0⟩

def Qn4_P2y : Fin 10 → P2
  | 0 => ⟨-7, -16, 14, -8, 0, 0, 0, 0, -2, -1⟩
  | 1 => ⟨55, 16, 2, 8, 0, 0, 0, 0, 2, 1⟩
  | 2 => ⟨11, -16, -2, -4, 0, 0, 0, 0, -2, 1⟩
  | 3 => ⟨37, 16, 18, 4, 0, 0, 0, 0, 2, -1⟩
  | 4 => ⟨-25, -16, -14, 8, 0, 0, 0, 0, 2, 1⟩
  | 5 => ⟨-23, 16, -2, -8, 0, 0, 0, 0, -2, -1⟩
  | 6 => ⟨-43, -16, 2, 4, 0, 0, 0, 0, 2, -1⟩
  | 7 => ⟨-5, 16, -18, -4, 0, 0, 0, 0, -2, 1⟩
  | 8 => ⟨103, 16, 18, 8, 0, 0, 0, 0, 2, 1⟩
  | 9 => ⟨-91, -16, -14, 4, 0, 0, 0, 0, 2, -1⟩

def Qh4_P2 : Fin 8 → P2
  | 0 => ⟨42, 0, 26, 6, 0, 0, 4, 0, 2, 0⟩
  | 1 => ⟨55, 16, 2, 8, 0, 0, 0, 0, 2, 1⟩
  | 2 => ⟨11, -16, -2, -4, 0, 0, 0, 0, -2, 1⟩
  | 3 => ⟨30, 0, 22, -6, 0, 0, 4, 0, -2, 0⟩
  | 4 => ⟨42, 0, 26, 6, 0, 0, 4, 0, 2, 0⟩
  | 5 => ⟨23, -16, 2, 8, 0, 0, 0, 0, 2, 1⟩
  | 6 => ⟨43, 16, -2, -4, 0, 0, 0, 0, -2, 1⟩
  | 7 => ⟨30, 0, 22, -6, 0, 0, 4, 0, -2, 0⟩

def nuFac4_P2 : P2 := ⟨612, -75, 204, 0, 0, -25, 0, 0, 0, 0⟩
def thetaFac4_P2 : P2 := ⟨0, -3, 3, 0, 0, -1, 1, 0, 0, 0⟩
def R4_P2 : P2 := ⟨639, 0, -37, -500, 0, 0, -1000, 0, 0, -250⟩

lemma Qn4_P2x_eval (E C r : ℝ) (j : Fin 10) :
    (Qn4_P2x j).eval (xi4 E) (eta4 C) (zeta4 r) = 16 * (Qn4 E C r j).1 := by
  fin_cases j <;> simp [Qn4_P2x, P2.eval, Qn4, QZ4, rot90, xi4, eta4, zeta4, Q0_4, a4, b4] <;> ring

lemma Qn4_P2y_eval (E C r : ℝ) (j : Fin 10) :
    (Qn4_P2y j).eval (xi4 E) (eta4 C) (zeta4 r) = 16 * (Qn4 E C r j).2 := by
  fin_cases j <;> simp [Qn4_P2y, P2.eval, Qn4, QZ4, rot90, xi4, eta4, zeta4, Q0_4, a4, b4] <;> ring

lemma Qh4_P2_eval (E C r : ℝ) (j : Fin 8) :
    (Qh4_P2 j).eval (xi4 E) (eta4 C) (zeta4 r) = 16 * Qh4 E C r j := by
  fin_cases j <;> simp [Qh4_P2, P2.eval, Qh4, QZ4, AVert, det2, xi4, eta4, zeta4, a4, b4] <;> ring

lemma nuFac4_P2_eval (E C r : ℝ) :
    nuFac4_P2.eval (xi4 E) (eta4 C) (zeta4 r) = 50 * Q0_4 C * (458 / 100 - r) := by
  simp [nuFac4_P2, P2.eval, xi4, eta4, zeta4, Q0_4]; ring

lemma thetaFac4_P2_eval (E C r : ℝ) :
    thetaFac4_P2.eval (xi4 E) (eta4 C) (zeta4 r) = 2 * Q0_4 C * D4 C r := by
  simp [thetaFac4_P2, P2.eval, xi4, eta4, zeta4, Q0_4, D4]; ring

lemma R4_P2_eval (E C r : ℝ) :
    R4_P2.eval (xi4 E) (eta4 C) (zeta4 r) = 1000 * R4 E C := by
  simp [R4_P2, P2.eval, xi4, eta4, zeta4, R4, Q0_4]; ring

/-! ### Section 3: Appendix A Weights, Linear Functional (4.8), Upper Bound (4.11) -/

def w4_00_P2 : P2 := ⟨3037130, 793535, 1384703, 236401, -156737, 806091, 191456, 384469, -24952, 17928⟩
def w4_07_P2 : P2 := ⟨177025, 350090, -333591, -166729, 174053, -330859, 157397, -165369, 157400, 39348⟩
def w4_11_P2 : P2 := ⟨829584, -936421, 899571, -220341, 410989, -908973, 813394, 24148, -385245, 9502⟩
def w4_21_P2 : P2 := ⟨998843, 943795, -18199, 838387, 45990, -99741, 7435, 752689, 66629, -7125⟩
def w4_22_P2 : P2 := ⟨2873865, 273944, 1271159, 375017, 68797, -617269, 619989, 103818, 153338, 86188⟩
def w4_23_P2 : P2 := ⟨113121, -176862, 288683, 111913, -133925, 63039, 70840, 28086, 84012, 20⟩
def w4_32_P2 : P2 := ⟨197755, 319204, 58828, 151646, 322464, 243735, 46039, -4953, -63757, 35829⟩
def w4_33_P2 : P2 := ⟨2303935, -243585, 1137726, 491941, 271163, 437578, 24609, -226936, 272384, 111312⟩
def w4_44_P2 : P2 := ⟨2098905, 165807, 783791, 156841, 151246, 267234, 104938, 164769, -12907, 66652⟩
def w4_45_P2 : P2 := ⟨190231, 516540, 106733, 177499, 353968, 145819, 15144, 240501, 49635, 41773⟩
def w4_54_P2 : P2 := ⟨4583, -22653, 51340, -1016, 37224, -163794, 181267, 3602, -7869, 35⟩
def w4_55_P2 : P2 := ⟨2772901, 457371, 882723, 137517, 88525, -647204, 565283, 225585, -217148, -26327⟩
def w4_66_P2 : P2 := ⟨1647097, -874767, 1627751, 628165, 376775, -760257, 800734, 35818, 292960, 135086⟩
def w4_70_P2 : P2 := ⟨349514, 462754, -621178, -30568, 359688, -392661, 282342, -214286, -38124, 3702⟩
def w4_77_P2 : P2 := ⟨2901977, 119980, 1640322, 118279, -51306, 694448, 125645, -405467, 344250, 53065⟩
def nu4_P2 : P2 := ⟨573629, 572854, 533310, -164378, -5, 533507, 39, -167033, -1085, 9744⟩
def mu4_P2 : P2 := ⟨2993147, 1003139, 1208118, 297880, 1295950, -697656, 822775, -251215, 54882, 135736⟩
def theta4_P2 : P2 := ⟨123093, 68084, -64742, -32270, 0, 0, 0, 0, 0, 0⟩

def w4_P2 : Fin 8 → Fin 8 → P2
  | 0, 0 => w4_00_P2
  | 0, 7 => w4_07_P2
  | 1, 1 => w4_11_P2
  | 2, 1 => w4_21_P2
  | 2, 2 => w4_22_P2
  | 2, 3 => w4_23_P2
  | 3, 2 => w4_32_P2
  | 3, 3 => w4_33_P2
  | 4, 4 => w4_44_P2
  | 4, 5 => w4_45_P2
  | 5, 4 => w4_54_P2
  | 5, 5 => w4_55_P2
  | 6, 6 => w4_66_P2
  | 7, 0 => w4_70_P2
  | 7, 7 => w4_77_P2
  | _, _ => P2.zero

def w4 (E C r : ℝ) (i j : Fin 8) : ℝ :=
  (w4_P2 i j).eval (xi4 E) (eta4 C) (zeta4 r) / 100

def nu4 (E C r : ℝ) : ℝ := nu4_P2.eval (xi4 E) (eta4 C) (zeta4 r) / 100
def mu4 (E C r : ℝ) : ℝ := mu4_P2.eval (xi4 E) (eta4 C) (zeta4 r) / 100
def theta4 (E C r : ℝ) : ℝ := theta4_P2.eval (xi4 E) (eta4 C) (zeta4 r) / 100

def gamma4 (E : ℝ) : Fin 8 → ℝ
  | 0 => 1 - 2 * E
  | 7 => 1
  | _ => 0

def dVec4 (E C r : ℝ) (i : Fin 8) : Pt :=
  (∑ j : Fin 8, w4 E C r i j • Qn4 E C r ⟨j.1, by omega⟩) +
    (if i = 2 then nu4 E C r • Qn4 E C r 8 else 0) +
    (if i = 5 then nu4 E C r • Qn4 E C r 9 else 0)

def L_val4 (E C r : ℝ) (U : Fin 8 → Pt) : ℝ :=
  ∑ i : Fin 8, dot2 (dVec4 E C r i) (U i)

lemma L_val4_split (E C r : ℝ) (U : Fin 8 → Pt) :
    L_val4 E C r U =
      (∑ i : Fin 4, dot2 (dVec4 E C r ⟨2 * i.1, by omega⟩) (U ⟨2 * i.1, by omega⟩)) +
      (∑ i : Fin 4, dot2 (dVec4 E C r ⟨2 * i.1 + 1, by omega⟩) (U ⟨2 * i.1 + 1, by omega⟩)) := by
  unfold L_val4
  rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
  have h0 : (⟨2 * (0 : Fin 4).1, by omega⟩ : Fin 8) = 0 := rfl
  have h2 : (⟨2 * (1 : Fin 4).1, by omega⟩ : Fin 8) = 2 := rfl
  have h4 : (⟨2 * (2 : Fin 4).1, by omega⟩ : Fin 8) = 4 := rfl
  have h6 : (⟨2 * (3 : Fin 4).1, by omega⟩ : Fin 8) = 6 := rfl
  have h1 : (⟨2 * (0 : Fin 4).1 + 1, by omega⟩ : Fin 8) = 1 := rfl
  have h3 : (⟨2 * (1 : Fin 4).1 + 1, by omega⟩ : Fin 8) = 3 := rfl
  have h5 : (⟨2 * (2 : Fin 4).1 + 1, by omega⟩ : Fin 8) = 5 := rfl
  have h7 : (⟨2 * (3 : Fin 4).1 + 1, by omega⟩ : Fin 8) = 7 := rfl
  rw [h0, h2, h4, h6, h1, h3, h5, h7]
  ring

def P_bound4 (E C r : ℝ) : ℝ :=
  (∑ i : Fin 8, ∑ j : Fin 8, w4 E C r i j * Qh4 E C r j) +
    nu4 E C r * Q0_4 C * (458 / 100 - r) +
    theta4 E C r * Q0_4 C * D4 C r +
    mu4 E C r * R4 E C

def rho0_4 : ℝ := 117 / 125
def sigma0_4 : ℝ := 44 / 125
def rho1_4 : ℝ := 96 / 265
def sigma1_4 : ℝ := 247 / 265

def T0_4 (E C r : ℝ) : ℝ :=
  let s1 := dVec4 E C r 0 - dVec4 E C r 4
  let s2 := dVec4 E C r 2 - dVec4 E C r 6
  rho0_4 * (s1.1 + s2.2) + sigma0_4 * (s1.2 - s2.1)

def B0_4 (E C r : ℝ) : ℝ :=
  (dVec4 E C r 2 - dVec4 E C r 6).2 - (dVec4 E C r 0 - dVec4 E C r 4).1

def N0_4 (E C r : ℝ) : ℝ :=
  -(dVec4 E C r 0 - dVec4 E C r 4).2 - (dVec4 E C r 2 - dVec4 E C r 6).1

def T1_4 (E C r : ℝ) : ℝ :=
  let s1 := dVec4 E C r 1 - dVec4 E C r 5
  let s2 := dVec4 E C r 3 - dVec4 E C r 7
  rho1_4 * (s1.1 + s2.2) + sigma1_4 * (s1.2 - s2.1)

def B1_4 (E C r : ℝ) : ℝ :=
  (dVec4 E C r 3 - dVec4 E C r 7).2 - (dVec4 E C r 1 - dVec4 E C r 5).1

def N1_4 (E C r : ℝ) : ℝ :=
  -(dVec4 E C r 1 - dVec4 E C r 5).2 - (dVec4 E C r 3 - dVec4 E C r 7).1

/-! ### Section 4: The 22 Certificate Rows and Residual Polynomials (4.15) -/

structure QuadRow where
  a : P2
  b : P2
  c : P2

structure AffRow where
  fi : Fin 4
  a : P1
  b : P1
  c : P1

def affFactor4 (E C r : ℝ) : Fin 4 → ℝ
  | 0 => 4 * E
  | 1 => 2 * r
  | 2 => 2 * D4 C r
  | 3 => R4 E C

def affFactor4_P2 : Fin 4 → P2
  | 0 => (⟨1, 0, 0, 1⟩ : P1).toP2
  | 1 => (⟨1, 1, 0, 0⟩ : P1).toP2
  | 2 => (⟨0, -1, 1, 0⟩ : P1).toP2
  | 3 => R4_P2

def affFactor4_scale : Fin 4 → ℤ
  | 0 => 53000
  | 1 => 53000
  | 2 => 53000
  | 3 => 53

lemma affFactor4_P2_eval (E C r : ℝ) (k : Fin 4) :
    (affFactor4_scale k : ℝ) * (affFactor4_P2 k).eval (xi4 E) (eta4 C) (zeta4 r) =
      (53000 : ℝ) * affFactor4 E C r k := by
  fin_cases k
  · simp [affFactor4_scale, affFactor4_P2, affFactor4, P1.toP2, P2.eval, xi4]
  · simp [affFactor4_scale, affFactor4_P2, affFactor4, P1.toP2, P2.eval, zeta4]
  · simp [affFactor4_scale, affFactor4_P2, affFactor4, P1.toP2, P2.eval, eta4, zeta4, D4]; ring
  · simp only [affFactor4_scale, affFactor4_P2, affFactor4, R4_P2_eval]; push_cast; ring

lemma affFactor4_nonneg {E C r D R : ℝ} (hE0 : 0 ≤ E) (hr0 : 0 ≤ r)
    (hD0 : 0 ≤ D) (hD : D = C - 1 - r)
    (hR0 : 0 ≤ R) (hR : R = 2 * C * (5963 / 1000) - 4 * (2 + E ^ 2 + C ^ 2))
    (k : Fin 4) : 0 ≤ affFactor4 E C r k := by
  fin_cases k
  · simp only [affFactor4]; linarith
  · simp only [affFactor4]; linarith
  · simp only [affFactor4, D4]; linarith
  · simp only [affFactor4, R4, Q0_4]; linarith

def QuadRow.eval_b2c2 (row : QuadRow) (ξ η ζ : ℝ) : ℝ :=
  (row.b.eval ξ η ζ / 100) ^ 2 + (row.c.eval ξ η ζ / 100) ^ 2
def QuadRow.eval_a2 (row : QuadRow) (ξ η ζ : ℝ) : ℝ :=
  (row.a.eval ξ η ζ / 100) ^ 2
def QuadRow.eval_ab (row : QuadRow) (ξ η ζ : ℝ) : ℝ :=
  (row.a.eval ξ η ζ / 100) * (row.b.eval ξ η ζ / 100)
def QuadRow.eval_ac (row : QuadRow) (ξ η ζ : ℝ) : ℝ :=
  (row.a.eval ξ η ζ / 100) * (row.c.eval ξ η ζ / 100)

def QuadRow.p4_b2c2 (row : QuadRow) : P4 :=
  P4.smul 53000 (P4.add (P2.mul row.b row.b) (P2.mul row.c row.c))
def QuadRow.p4_a2 (row : QuadRow) : P4 :=
  P4.smul 53000 (P2.mul row.a row.a)
def QuadRow.p4_ab (row : QuadRow) : P4 :=
  P4.smul 53000 (P2.mul row.a row.b)
def QuadRow.p4_ac (row : QuadRow) : P4 :=
  P4.smul 53000 (P2.mul row.a row.c)

lemma QuadRow.p4_b2c2_eval (row : QuadRow) (ξ η ζ : ℝ) :
    row.p4_b2c2.eval ξ η ζ = hScale4 * row.eval_b2c2 ξ η ζ := by
  unfold p4_b2c2 eval_b2c2 hScale4
  rw [P4.eval_smul, P4.eval_add, P2.eval_mul, P2.eval_mul]; push_cast; ring
lemma QuadRow.p4_a2_eval (row : QuadRow) (ξ η ζ : ℝ) :
    row.p4_a2.eval ξ η ζ = hScale4 * row.eval_a2 ξ η ζ := by
  unfold p4_a2 eval_a2 hScale4
  rw [P4.eval_smul, P2.eval_mul]; push_cast; ring
lemma QuadRow.p4_ab_eval (row : QuadRow) (ξ η ζ : ℝ) :
    row.p4_ab.eval ξ η ζ = hScale4 * row.eval_ab ξ η ζ := by
  unfold p4_ab eval_ab hScale4
  rw [P4.eval_smul, P2.eval_mul]; push_cast; ring
lemma QuadRow.p4_ac_eval (row : QuadRow) (ξ η ζ : ℝ) :
    row.p4_ac.eval ξ η ζ = hScale4 * row.eval_ac ξ η ζ := by
  unfold p4_ac eval_ac hScale4
  rw [P4.eval_smul, P2.eval_mul]; push_cast; ring

def AffRow.eval_b2c2 (row : AffRow) (E C r : ℝ) : ℝ :=
  affFactor4 E C r row.fi *
    ((row.b.eval (xi4 E) (eta4 C) (zeta4 r) / 100) ^ 2 +
     (row.c.eval (xi4 E) (eta4 C) (zeta4 r) / 100) ^ 2)
def AffRow.eval_a2 (row : AffRow) (E C r : ℝ) : ℝ :=
  affFactor4 E C r row.fi * (row.a.eval (xi4 E) (eta4 C) (zeta4 r) / 100) ^ 2
def AffRow.eval_ab (row : AffRow) (E C r : ℝ) : ℝ :=
  affFactor4 E C r row.fi *
    (row.a.eval (xi4 E) (eta4 C) (zeta4 r) / 100) *
    (row.b.eval (xi4 E) (eta4 C) (zeta4 r) / 100)
def AffRow.eval_ac (row : AffRow) (E C r : ℝ) : ℝ :=
  affFactor4 E C r row.fi *
    (row.a.eval (xi4 E) (eta4 C) (zeta4 r) / 100) *
    (row.c.eval (xi4 E) (eta4 C) (zeta4 r) / 100)

def AffRow.p4_prod (row : AffRow) (u v : P1) : P4 :=
  P4.smul (affFactor4_scale row.fi) (P2.mul (affFactor4_P2 row.fi) (P1.mul u v))
def AffRow.p4_b2c2 (row : AffRow) : P4 :=
  P4.add (row.p4_prod row.b row.b) (row.p4_prod row.c row.c)
def AffRow.p4_a2 (row : AffRow) : P4 := row.p4_prod row.a row.a
def AffRow.p4_ab (row : AffRow) : P4 := row.p4_prod row.a row.b
def AffRow.p4_ac (row : AffRow) : P4 := row.p4_prod row.a row.c

lemma AffRow.p4_prod_eval (row : AffRow) (u v : P1) (E C r : ℝ) :
    (row.p4_prod u v).eval (xi4 E) (eta4 C) (zeta4 r) =
      hScale4 * (affFactor4 E C r row.fi *
        (u.eval (xi4 E) (eta4 C) (zeta4 r) / 100) *
        (v.eval (xi4 E) (eta4 C) (zeta4 r) / 100)) := by
  unfold p4_prod hScale4
  rw [P4.eval_smul, P2.eval_mul, P1.eval_mul]
  have hf := affFactor4_P2_eval E C r row.fi
  calc (affFactor4_scale row.fi : ℝ) *
        ((affFactor4_P2 row.fi).eval (xi4 E) (eta4 C) (zeta4 r) *
          (u.eval (xi4 E) (eta4 C) (zeta4 r) * v.eval (xi4 E) (eta4 C) (zeta4 r)))
      = ((affFactor4_scale row.fi : ℝ) *
          (affFactor4_P2 row.fi).eval (xi4 E) (eta4 C) (zeta4 r)) *
          (u.eval (xi4 E) (eta4 C) (zeta4 r) * v.eval (xi4 E) (eta4 C) (zeta4 r)) := by ring
    _ = (53000 : ℝ) * affFactor4 E C r row.fi *
          (u.eval (xi4 E) (eta4 C) (zeta4 r) * v.eval (xi4 E) (eta4 C) (zeta4 r)) := by rw [hf]
    _ = _ := by ring

lemma AffRow.p4_b2c2_eval (row : AffRow) (E C r : ℝ) :
    row.p4_b2c2.eval (xi4 E) (eta4 C) (zeta4 r) = hScale4 * row.eval_b2c2 E C r := by
  unfold p4_b2c2 eval_b2c2
  rw [P4.eval_add, row.p4_prod_eval, row.p4_prod_eval]; ring
lemma AffRow.p4_a2_eval (row : AffRow) (E C r : ℝ) :
    row.p4_a2.eval (xi4 E) (eta4 C) (zeta4 r) = hScale4 * row.eval_a2 E C r := by
  unfold p4_a2 eval_a2; rw [row.p4_prod_eval]; ring
lemma AffRow.p4_ab_eval (row : AffRow) (E C r : ℝ) :
    row.p4_ab.eval (xi4 E) (eta4 C) (zeta4 r) = hScale4 * row.eval_ab E C r := by
  unfold p4_ab eval_ab; exact row.p4_prod_eval row.a row.b E C r
lemma AffRow.p4_ac_eval (row : AffRow) (E C r : ℝ) :
    row.p4_ac.eval (xi4 E) (eta4 C) (zeta4 r) = hScale4 * row.eval_ac E C r := by
  unfold p4_ac eval_ac; exact row.p4_prod_eval row.a row.c E C r

def group0QuadRows : List QuadRow := [
  ⟨⟨58960, 8995, 26336, -2040, 0, 0, 0, 1454, -2779, 1269⟩,
   ⟨-1336, -602, -5411, 0, 0, -2377, -979, 1152, -1882, 0⟩,
   ⟨4634, 0, -2552, 3864, 0, 0, -2303, -1624, 3124, -247⟩⟩,
  ⟨⟨10864, 10576, -39607, -2592, 0, -8250, -4241, 2425, -6430, 4316⟩,
   ⟨0, 0, 0, 615, 0, -1063, 2586, 0, 1093, 291⟩,
   ⟨0, 0, -4256, 0, 0, -1368, 3188, 0, -2311, -167⟩⟩,
  ⟨⟨6809, -22267, 0, 12003, 0, 0, -12721, 4393, 4518, 833⟩,
   ⟨0, 1067, -507, 0, 0, 0, 0, 0, 0, 502⟩,
   ⟨0, -2464, -2257, 1335, 0, -1512, 1524, -3135, 0, 1488⟩⟩,
  ⟨⟨0, 0, 0, -7477, 0, -8892, 4108, -2721, -10965, -944⟩,
   ⟨0, 0, 0, 0, 0, 465, 0, -821, -373, 290⟩,
   ⟨0, 0, 3150, -1701, 0, 4655, -1200, -3163, 0, 0⟩⟩
]

def group0AffRows : List AffRow := [
  ⟨0, ⟨41038, 23791, 11973, -1245⟩, ⟨1635, 2808, -1316, 1209⟩, ⟨3724, 2435, -859, 2406⟩⟩,
  ⟨0, ⟨-9770, 5284, 0, 7180⟩, ⟨0, -261, 0, 0⟩, ⟨0, 1679, 2451, -865⟩⟩,
  ⟨1, ⟨-1945, -20601, 7098, 9231⟩, ⟨-1110, -1864, -2129, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨2, ⟨-42225, -19404, 0, 0⟩, ⟨0, -845, 0, 0⟩, ⟨-2902, -660, 2696, -2431⟩⟩,
  ⟨3, ⟨22414, 12240, 4132, 1403⟩, ⟨0, 0, 0, 0⟩, ⟨0, -1370, -1035, 524⟩⟩,
  ⟨3, ⟨0, -6694, 14440, -5485⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨3, ⟨0, -1231, 0, 7446⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
]

def group1QuadRows : List QuadRow := [
  ⟨⟨39990, 24561, -7960, 0, 0, 4041, 0, -6594, 3702, 0⟩,
   ⟨4796, 3527, 5079, 3860, 0, 4232, 0, 1508, 0, 0⟩,
   ⟨0, 0, 1432, -411, 0, 0, -275, 630, 1090, -299⟩⟩,
  ⟨⟨5140, -6262, 31591, -4300, 0, -6107, 10935, -6395, 0, 0⟩,
   ⟨0, -995, 0, 736, 0, -5880, 4921, -1445, 3498, 559⟩,
   ⟨0, 0, 0, 0, 0, 0, 1573, 0, 0, 0⟩⟩,
  ⟨⟨0, 7431, 0, 0, 0, -16006, 15102, -2159, 0, 0⟩,
   ⟨2704, 4814, 5109, 0, 0, 5182, 4200, -1376, 1262, 0⟩,
   ⟨0, 0, 0, 0, 0, 0, 0, 159, -347, 0⟩⟩,
  ⟨⟨-9527, 9030, 4080, 5727, 0, 8133, -9297, -5517, 9076, -3683⟩,
   ⟨0, 2700, 1813, 0, 0, 4796, 0, 0, 1394, 1328⟩,
   ⟨0, 0, -1715, 527, 0, 0, 0, 0, -889, 0⟩⟩
]

def group1AffRows : List AffRow := [
  ⟨0, ⟨-20655, 24155, -19600, 3522⟩, ⟨-2100, 3521, -6057, -2709⟩, ⟨0, 0, -1596, 173⟩⟩,
  ⟨1, ⟨46601, -8156, 17843, 0⟩, ⟨2922, -4410, 5493, 4476⟩, ⟨1703, 3881, 2653, -949⟩⟩,
  ⟨1, ⟨5210, 0, -19640, 2060⟩, ⟨2922, 5938, 0, 502⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨2, ⟨-44502, -6538, 6256, 4697⟩, ⟨-3905, 0, -3475, -3980⟩, ⟨-822, -660, 0, 0⟩⟩,
  ⟨3, ⟨0, 1992, -2594, -4360⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨3, ⟨10601, -19501, 21346, -5490⟩, ⟨3240, 0, 4090, 2897⟩, ⟨0, 0, 353, -193⟩⟩,
  ⟨3, ⟨11900, 9482, 0, -2775⟩, ⟨0, -262, 0, 193⟩, ⟨0, -678, -1711, 445⟩⟩
]

def V0_4 (E C r : ℝ) : ℝ :=
  (group0QuadRows.map (fun row => row.eval_b2c2 (xi4 E) (eta4 C) (zeta4 r))).sum +
  (group0AffRows.map (fun row => row.eval_b2c2 E C r)).sum
def S0_a2_4 (E C r : ℝ) : ℝ :=
  (group0QuadRows.map (fun row => row.eval_a2 (xi4 E) (eta4 C) (zeta4 r))).sum +
  (group0AffRows.map (fun row => row.eval_a2 E C r)).sum
def S0_ab_4 (E C r : ℝ) : ℝ :=
  (group0QuadRows.map (fun row => row.eval_ab (xi4 E) (eta4 C) (zeta4 r))).sum +
  (group0AffRows.map (fun row => row.eval_ab E C r)).sum
def S0_ac_4 (E C r : ℝ) : ℝ :=
  (group0QuadRows.map (fun row => row.eval_ac (xi4 E) (eta4 C) (zeta4 r))).sum +
  (group0AffRows.map (fun row => row.eval_ac E C r)).sum

def A0_star4 (E C r : ℝ) : ℝ := 2 * T0_4 E C r - V0_4 E C r - S0_a2_4 E C r
def B0_star4 (E C r : ℝ) : ℝ := B0_4 E C r - S0_ab_4 E C r
def N0_star4 (E C r : ℝ) : ℝ := N0_4 E C r - S0_ac_4 E C r

def V1_4 (E C r : ℝ) : ℝ :=
  (group1QuadRows.map (fun row => row.eval_b2c2 (xi4 E) (eta4 C) (zeta4 r))).sum +
  (group1AffRows.map (fun row => row.eval_b2c2 E C r)).sum
def S1_a2_4 (E C r : ℝ) : ℝ :=
  (group1QuadRows.map (fun row => row.eval_a2 (xi4 E) (eta4 C) (zeta4 r))).sum +
  (group1AffRows.map (fun row => row.eval_a2 E C r)).sum
def S1_ab_4 (E C r : ℝ) : ℝ :=
  (group1QuadRows.map (fun row => row.eval_ab (xi4 E) (eta4 C) (zeta4 r))).sum +
  (group1AffRows.map (fun row => row.eval_ab E C r)).sum
def S1_ac_4 (E C r : ℝ) : ℝ :=
  (group1QuadRows.map (fun row => row.eval_ac (xi4 E) (eta4 C) (zeta4 r))).sum +
  (group1AffRows.map (fun row => row.eval_ac E C r)).sum

def A1_star4 (E C r : ℝ) : ℝ := 2 * T1_4 E C r - V1_4 E C r - S1_a2_4 E C r
def B1_star4 (E C r : ℝ) : ℝ := B1_4 E C r - S1_ab_4 E C r
def N1_star4 (E C r : ℝ) : ℝ := N1_4 E C r - S1_ac_4 E C r

def G_val4 (E C r : ℝ) : ℝ :=
  T0_4 E C r + T1_4 E C r - P_bound4 E C r - V0_4 E C r - V1_4 E C r

/-! ### Section 5: All 18 Simplex Sign Inequalities (4.9) -/

def qform4 (h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 : ℝ) : ℝ :=
  h11 * l1 ^ 2 + 2 * h12 * l1 * l2 + 2 * h13 * l1 * l3 + 2 * h14 * l1 * l4 +
  h22 * l2 ^ 2 + 2 * h23 * l2 * l3 + 2 * h24 * l2 * l4 +
  h33 * l3 ^ 2 + 2 * h34 * l3 * l4 + h44 * l4 ^ 2

lemma qform4_nonneg_of_nonneg
    {h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 : ℝ}
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4)
    (c11 : 0 ≤ h11) (c12 : 0 ≤ h12) (c13 : 0 ≤ h13) (c14 : 0 ≤ h14)
    (c22 : 0 ≤ h22) (c23 : 0 ≤ h23) (c24 : 0 ≤ h24)
    (c33 : 0 ≤ h33) (c34 : 0 ≤ h34) (c44 : 0 ≤ h44) :
    0 ≤ qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 := by
  unfold qform4; positivity

lemma qform4_nonneg_pivot2
    {h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 : ℝ}
    (hl1 : 0 ≤ l1) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4)
    (hp : 0 < h22)
    (m11 : 0 ≤ h22 * h11 - h12 ^ 2)
    (m13 : 0 ≤ h22 * h13 - h12 * h23)
    (m14 : 0 ≤ h22 * h14 - h12 * h24)
    (m33 : 0 ≤ h22 * h33 - h23 ^ 2)
    (m34 : 0 ≤ h22 * h34 - h23 * h24)
    (m44 : 0 ≤ h22 * h44 - h24 ^ 2) :
    0 ≤ qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 := by
  have hkey : h22 * qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 =
      (h12 * l1 + h22 * l2 + h23 * l3 + h24 * l4) ^ 2 +
      (h22 * h11 - h12 ^ 2) * l1 ^ 2 + 2 * (h22 * h13 - h12 * h23) * l1 * l3 +
      2 * (h22 * h14 - h12 * h24) * l1 * l4 + (h22 * h33 - h23 ^ 2) * l3 ^ 2 +
      2 * (h22 * h34 - h23 * h24) * l3 * l4 + (h22 * h44 - h24 ^ 2) * l4 ^ 2 := by
    unfold qform4; ring
  have hrhs : 0 ≤ h22 * qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 := by
    rw [hkey]; positivity
  nlinarith

lemma qform4_nonneg_pivot3
    {h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 : ℝ}
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl4 : 0 ≤ l4)
    (hp : 0 < h33)
    (m11 : 0 ≤ h33 * h11 - h13 ^ 2)
    (m12 : 0 ≤ h33 * h12 - h13 * h23)
    (m14 : 0 ≤ h33 * h14 - h13 * h34)
    (m22 : 0 ≤ h33 * h22 - h23 ^ 2)
    (m24 : 0 ≤ h33 * h24 - h23 * h34)
    (m44 : 0 ≤ h33 * h44 - h34 ^ 2) :
    0 ≤ qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 := by
  have hkey : h33 * qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 =
      (h13 * l1 + h23 * l2 + h33 * l3 + h34 * l4) ^ 2 +
      (h33 * h11 - h13 ^ 2) * l1 ^ 2 + 2 * (h33 * h12 - h13 * h23) * l1 * l2 +
      2 * (h33 * h14 - h13 * h34) * l1 * l4 + (h33 * h22 - h23 ^ 2) * l2 ^ 2 +
      2 * (h33 * h24 - h23 * h34) * l2 * l4 + (h33 * h44 - h34 ^ 2) * l4 ^ 2 := by
    unfold qform4; ring
  have hrhs : 0 ≤ h33 * qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 := by
    rw [hkey]; positivity
  nlinarith

lemma qform4_nonneg_pivot4
    {h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 : ℝ}
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (hp : 0 < h44)
    (m11 : 0 ≤ h44 * h11 - h14 ^ 2)
    (m12 : 0 ≤ h44 * h12 - h14 * h24)
    (m13 : 0 ≤ h44 * h13 - h14 * h34)
    (m22 : 0 ≤ h44 * h22 - h24 ^ 2)
    (m23 : 0 ≤ h44 * h23 - h24 * h34)
    (m33 : 0 ≤ h44 * h33 - h34 ^ 2) :
    0 ≤ qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 := by
  have hkey : h44 * qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 =
      (h14 * l1 + h24 * l2 + h34 * l3 + h44 * l4) ^ 2 +
      (h44 * h11 - h14 ^ 2) * l1 ^ 2 + 2 * (h44 * h12 - h14 * h24) * l1 * l2 +
      2 * (h44 * h13 - h14 * h34) * l1 * l3 + (h44 * h22 - h24 ^ 2) * l2 ^ 2 +
      2 * (h44 * h23 - h24 * h34) * l2 * l3 + (h44 * h33 - h34 ^ 2) * l3 ^ 2 := by
    unfold qform4; ring
  have hrhs : 0 ≤ h44 * qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 := by
    rw [hkey]; positivity
  nlinarith

lemma qform4_nonneg_setaside1_pivot4
    {h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 : ℝ}
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4)
    (c11 : 0 ≤ h11) (c12 : 0 ≤ h12) (c13 : 0 ≤ h13) (c14 : 0 ≤ h14)
    (hp : 0 < h44)
    (m22 : 0 ≤ h44 * h22 - h24 ^ 2)
    (m23 : 0 ≤ h44 * h23 - h24 * h34)
    (m33 : 0 ≤ h44 * h33 - h34 ^ 2) :
    0 ≤ qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 := by
  have hkey : h44 * qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 =
      h44 * (h11 * l1 ^ 2 + 2 * h12 * l1 * l2 + 2 * h13 * l1 * l3 + 2 * h14 * l1 * l4) +
      (h24 * l2 + h34 * l3 + h44 * l4) ^ 2 +
      (h44 * h22 - h24 ^ 2) * l2 ^ 2 + 2 * (h44 * h23 - h24 * h34) * l2 * l3 +
      (h44 * h33 - h34 ^ 2) * l3 ^ 2 := by
    unfold qform4; ring
  have hrhs : 0 ≤ h44 * qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 := by
    rw [hkey]; positivity
  nlinarith

lemma qform4_nonneg_pivot34
    {h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 : ℝ}
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2)
    (hp3 : 0 < h33)
    (hp4 : 0 < h33 * h44 - h34 ^ 2)
    (hm11 : 0 ≤ (h33 * h44 - h34 ^ 2) * (h33 * h11 - h13 ^ 2) - (h33 * h14 - h13 * h34) ^ 2)
    (hm12 : 0 ≤ (h33 * h44 - h34 ^ 2) * (h33 * h12 - h13 * h23) - (h33 * h14 - h13 * h34) * (h33 * h24 - h23 * h34))
    (hm22 : 0 ≤ (h33 * h44 - h34 ^ 2) * (h33 * h22 - h23 ^ 2) - (h33 * h24 - h23 * h34) ^ 2) :
    0 ≤ qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 := by
  have hkey : h33 * (h33 * h44 - h34 ^ 2) *
      qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 =
      (h33 * h44 - h34 ^ 2) * (h13 * l1 + h23 * l2 + h33 * l3 + h34 * l4) ^ 2 +
      ((h33 * h14 - h13 * h34) * l1 + (h33 * h24 - h23 * h34) * l2 + (h33 * h44 - h34 ^ 2) * l4) ^ 2 +
      ((h33 * h44 - h34 ^ 2) * (h33 * h11 - h13 ^ 2) - (h33 * h14 - h13 * h34) ^ 2) * l1 ^ 2 +
      2 * ((h33 * h44 - h34 ^ 2) * (h33 * h12 - h13 * h23) - (h33 * h14 - h13 * h34) * (h33 * h24 - h23 * h34)) * l1 * l2 +
      ((h33 * h44 - h34 ^ 2) * (h33 * h22 - h23 ^ 2) - (h33 * h24 - h23 * h34) ^ 2) * l2 ^ 2 := by
    unfold qform4; ring
  have hrhs : 0 ≤ h33 * (h33 * h44 - h34 ^ 2) *
      qform4 h11 h12 h13 h14 h22 h23 h24 h33 h34 h44 l1 l2 l3 l4 := by
    rw [hkey]; positivity
  have hpos : 0 < h33 * (h33 * h44 - h34 ^ 2) := mul_pos hp3 hp4
  nlinarith

theorem mu4_nonneg {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : 0 ≤ mu4 E C r := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (mu4 E C r) =
      qform4 (33200676 : ℝ) (42555798 : ℝ) (24075168 : ℝ) (37512858 : ℝ) (105119432 : ℝ) (14189656 : ℝ) (52246416 : ℝ) (154214422 : ℝ) (74834156 : ℝ) (122456990 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, mu4, mu4_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hl3 : 0 ≤ l3 := by simp only [l3]; linarith
  have hl4 : 0 ≤ l4 := by simp only [l4]; linarith
  have hq : 0 ≤ qform4 (33200676 : ℝ) (42555798 : ℝ) (24075168 : ℝ) (37512858 : ℝ) (105119432 : ℝ) (14189656 : ℝ) (52246416 : ℝ) (154214422 : ℝ) (74834156 : ℝ) (122456990 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_of_nonneg hl1 hl2 hl3 hl4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem theta4_nonneg {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : 0 ≤ theta4 E C r := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (theta4 E C r) =
      qform4 (2736378 : ℝ) (1381038 : ℝ) (2806560 : ℝ) (1376796 : ℝ) (25698 : ℝ) (1451220 : ℝ) (21456 : ℝ) (2876742 : ℝ) (1446978 : ℝ) (17214 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, theta4, theta4_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hl3 : 0 ≤ l3 := by simp only [l3]; linarith
  have hl4 : 0 ≤ l4 := by simp only [l4]; linarith
  have hq : 0 ≤ qform4 (2736378 : ℝ) (1381038 : ℝ) (2806560 : ℝ) (1376796 : ℝ) (25698 : ℝ) (1451220 : ℝ) (21456 : ℝ) (2876742 : ℝ) (1446978 : ℝ) (17214 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_of_nonneg hl1 hl2 hl3 hl4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem nu4_nonneg {E C r D : ℝ} (_hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : 0 ≤ nu4 E C r := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (nu4 E C r) =
      qform4 (126180 : ℝ) (-535236 : ℝ) (4477380 : ℝ) (143190 : ℝ) (2622996 : ℝ) (-12659600 : ℝ) (-624556 : ℝ) (61115598 : ℝ) (30640055 : ℝ) (164022 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, nu4, nu4_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl3 : 0 ≤ l3 := by simp only [l3]; linarith
  have hl4 : 0 ≤ l4 := by simp only [l4]; linarith
  have hq : 0 ≤ qform4 (126180 : ℝ) (-535236 : ℝ) (4477380 : ℝ) (143190 : ℝ) (2622996 : ℝ) (-12659600 : ℝ) (-624556 : ℝ) (61115598 : ℝ) (30640055 : ℝ) (164022 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_pivot2 hl1 hl3 hl4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_07_nonneg {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : 0 ≤ w4 E C r 0 7 := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (w4 E C r 0 7) =
      qform4 (6466050 : ℝ) (-3507102 : ℝ) (6955056 : ℝ) (-3507396 : ℝ) (1944162 : ℝ) (-3799058 : ℝ) (1944652 : ℝ) (7501980 : ℝ) (-3805575 : ℝ) (1944064 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, w4, w4_P2, w4_07_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hl4 : 0 ≤ l4 := by simp only [l4]; linarith
  have hq : 0 ≤ qform4 (6466050 : ℝ) (-3507102 : ℝ) (6955056 : ℝ) (-3507396 : ℝ) (1944162 : ℝ) (-3799058 : ℝ) (1944652 : ℝ) (7501980 : ℝ) (-3805575 : ℝ) (1944064 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_pivot3 hl1 hl2 hl4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_21_nonneg {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : 0 ≤ w4 E C r 2 1 := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (w4 E C r 2 1) =
      qform4 (13266 : ℝ) (1412664 : ℝ) (4190376 : ℝ) (14169 : ℝ) (19062 : ℝ) (85882938 : ℝ) (7943209 : ℝ) (3828518 : ℝ) (32600 : ℝ) (743702 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, w4, w4_P2, w4_21_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hl3 : 0 ≤ l3 := by simp only [l3]; linarith
  have hl4 : 0 ≤ l4 := by simp only [l4]; linarith
  have hq : 0 ≤ qform4 (13266 : ℝ) (1412664 : ℝ) (4190376 : ℝ) (14169 : ℝ) (19062 : ℝ) (85882938 : ℝ) (7943209 : ℝ) (3828518 : ℝ) (32600 : ℝ) (743702 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_of_nonneg hl1 hl2 hl3 hl4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_23_nonneg {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : 0 ≤ w4 E C r 2 3 := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (w4 E C r 2 3) =
      qform4 (26262 : ℝ) (16812 : ℝ) (22377 : ℝ) (25254 : ℝ) (15202 : ℝ) (10998531 : ℝ) (8248980 : ℝ) (13984 : ℝ) (10052600 : ℝ) (6966566 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, w4, w4_P2, w4_23_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hl3 : 0 ≤ l3 := by simp only [l3]; linarith
  have hl4 : 0 ≤ l4 := by simp only [l4]; linarith
  have hq : 0 ≤ qform4 (26262 : ℝ) (16812 : ℝ) (22377 : ℝ) (25254 : ℝ) (15202 : ℝ) (10998531 : ℝ) (8248980 : ℝ) (13984 : ℝ) (10052600 : ℝ) (6966566 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_of_nonneg hl1 hl2 hl3 hl4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_32_nonneg {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : 0 ≤ w4 E C r 3 2 := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (w4 E C r 3 2) =
      qform4 (4453812 : ℝ) (10699128 : ℝ) (-11878602 : ℝ) (-23976 : ℝ) (30989412 : ℝ) (-12366866 : ℝ) (-26846 : ℝ) (31788308 : ℝ) (98447 : ℝ) (10058 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, w4, w4_P2, w4_32_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hl4 : 0 ≤ l4 := by simp only [l4]; linarith
  have hq : 0 ≤ qform4 (4453812 : ℝ) (10699128 : ℝ) (-11878602 : ℝ) (-23976 : ℝ) (30989412 : ℝ) (-12366866 : ℝ) (-26846 : ℝ) (31788308 : ℝ) (98447 : ℝ) (10058 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_pivot3 hl1 hl2 hl4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_45_nonneg {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : 0 ≤ w4 E C r 4 5 := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (w4 E C r 4 5) =
      qform4 (4253382 : ℝ) (-3986304 : ℝ) (-10377843 : ℝ) (1754193 : ℝ) (4149026 : ℝ) (9815799 : ℝ) (-1621263 : ℝ) (25454170 : ℝ) (-4247789 : ℝ) (739116 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, w4, w4_P2, w4_45_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hl4 : 0 ≤ l4 := by simp only [l4]; linarith
  have hq : 0 ≤ qform4 (4253382 : ℝ) (-3986304 : ℝ) (-10377843 : ℝ) (1754193 : ℝ) (4149026 : ℝ) (9815799 : ℝ) (-1621263 : ℝ) (25454170 : ℝ) (-4247789 : ℝ) (739116 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_pivot3 hl1 hl2 hl4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_54_nonneg {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : 0 ≤ w4 E C r 5 4 := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (w4 E C r 5 4) =
      qform4 (492786 : ℝ) (626388 : ℝ) (-1112454 : ℝ) (-2437365 : ℝ) (773710 : ℝ) (-1397018 : ℝ) (-3074925 : ℝ) (2642612 : ℝ) (5695655 : ℝ) (12396650 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, w4, w4_P2, w4_54_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hl3 : 0 ≤ l3 := by simp only [l3]; linarith
  have hq : 0 ≤ qform4 (492786 : ℝ) (626388 : ℝ) (-1112454 : ℝ) (-2437365 : ℝ) (773710 : ℝ) (-1397018 : ℝ) (-3074925 : ℝ) (2642612 : ℝ) (5695655 : ℝ) (12396650 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_pivot4 hl1 hl2 hl3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_70_nonneg {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : 0 ≤ w4 E C r 7 0 := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (w4 E C r 7 0) =
      qform4 (9705006 : ℝ) (18711402 : ℝ) (1205214 : ℝ) (-6151611 : ℝ) (29168982 : ℝ) (-14524570 : ℝ) (-881367 : ℝ) (17143584 : ℝ) (-6222276 : ℝ) (5661288 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, w4, w4_P2, w4_70_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hq : 0 ≤ qform4 (9705006 : ℝ) (18711402 : ℝ) (1205214 : ℝ) (-6151611 : ℝ) (29168982 : ℝ) (-14524570 : ℝ) (-881367 : ℝ) (17143584 : ℝ) (-6222276 : ℝ) (5661288 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_pivot34 hl1 hl2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_diag_le_0 {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : w4 E C r 0 0 ≤ mu4 E C r + gamma4 E 0 * theta4 E C r := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (mu4 E C r + gamma4 E 0 * theta4 E C r - w4 E C r 0 0) =
      qform4 (2803626 : ℝ) (14287791 : ℝ) (-9130821 : ℝ) (1122534 : ℝ) (78277612 : ℝ) (-52283714 : ℝ) (23602789 : ℝ) (35800114 : ℝ) (-22626254 : ℝ) (61310704 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, mu4, mu4_P2, gamma4, theta4, theta4_P2, w4, w4_P2, w4_00_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hq : 0 ≤ qform4 (2803626 : ℝ) (14287791 : ℝ) (-9130821 : ℝ) (1122534 : ℝ) (78277612 : ℝ) (-52283714 : ℝ) (23602789 : ℝ) (35800114 : ℝ) (-22626254 : ℝ) (61310704 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_pivot34 hl1 hl2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_diag_le_1 {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : w4 E C r 1 1 ≤ mu4 E C r + gamma4 E 1 * theta4 E C r := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (mu4 E C r + gamma4 E 1 * theta4 E C r - w4 E C r 1 1) =
      qform4 (14290056 : ℝ) (18531594 : ℝ) (11602581 : ℝ) (6695217 : ℝ) (72256860 : ℝ) (31990991 : ℝ) (54069201 : ℝ) (117269688 : ℝ) (15281613 : ℝ) (19716 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, mu4, mu4_P2, gamma4, theta4, theta4_P2, w4, w4_P2, w4_11_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hl3 : 0 ≤ l3 := by simp only [l3]; linarith
  have hl4 : 0 ≤ l4 := by simp only [l4]; linarith
  have hq : 0 ≤ qform4 (14290056 : ℝ) (18531594 : ℝ) (11602581 : ℝ) (6695217 : ℝ) (72256860 : ℝ) (31990991 : ℝ) (54069201 : ℝ) (117269688 : ℝ) (15281613 : ℝ) (19716 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_of_nonneg hl1 hl2 hl3 hl4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_diag_le_2 {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : w4 E C r 2 2 ≤ mu4 E C r + gamma4 E 2 * theta4 E C r := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (mu4 E C r + gamma4 E 2 * theta4 E C r - w4 E C r 2 2) =
      qform4 (8565768 : ℝ) (20210520 : ℝ) (-24602913 : ℝ) (2480598 : ℝ) (51278088 : ℝ) (-57400083 : ℝ) (4476662 : ℝ) (74484502 : ℝ) (-14754018 : ℝ) (16268456 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, mu4, mu4_P2, gamma4, theta4, theta4_P2, w4, w4_P2, w4_22_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hq : 0 ≤ qform4 (8565768 : ℝ) (20210520 : ℝ) (-24602913 : ℝ) (2480598 : ℝ) (51278088 : ℝ) (-57400083 : ℝ) (4476662 : ℝ) (74484502 : ℝ) (-14754018 : ℝ) (16268456 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_pivot34 hl1 hl2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_diag_le_3 {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : w4 E C r 3 3 ≤ mu4 E C r + gamma4 E 3 * theta4 E C r := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (mu4 E C r + gamma4 E 3 * theta4 E C r - w4 E C r 3 3) =
      qform4 (657342 : ℝ) (609966 : ℝ) (4509981 : ℝ) (-2979942 : ℝ) (10136798 : ℝ) (-19231933 : ℝ) (-24342514 : ℝ) (75759082 : ℝ) (23466499 : ℝ) (71603042 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, mu4, mu4_P2, gamma4, theta4, theta4_P2, w4, w4_P2, w4_33_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hq : 0 ≤ qform4 (657342 : ℝ) (609966 : ℝ) (4509981 : ℝ) (-2979942 : ℝ) (10136798 : ℝ) (-19231933 : ℝ) (-24342514 : ℝ) (75759082 : ℝ) (23466499 : ℝ) (71603042 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_pivot34 hl1 hl2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_diag_le_4 {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : w4 E C r 4 4 ≤ mu4 E C r + gamma4 E 4 * theta4 E C r := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (mu4 E C r + gamma4 E 4 * theta4 E C r - w4 E C r 4 4) =
      qform4 (1981512 : ℝ) (16726284 : ℝ) (-1912896 : ℝ) (-417654 : ℝ) (58551984 : ℝ) (-21291234 : ℝ) (20970440 : ℝ) (82162494 : ℝ) (18756354 : ℝ) (67531206 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, mu4, mu4_P2, gamma4, theta4, theta4_P2, w4, w4_P2, w4_44_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hl4 : 0 ≤ l4 := by simp only [l4]; linarith
  have hq : 0 ≤ qform4 (1981512 : ℝ) (16726284 : ℝ) (-1912896 : ℝ) (-417654 : ℝ) (58551984 : ℝ) (-21291234 : ℝ) (20970440 : ℝ) (82162494 : ℝ) (18756354 : ℝ) (67531206 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_pivot3 hl1 hl2 hl4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_diag_le_5 {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : w4 E C r 5 5 ≤ mu4 E C r + gamma4 E 5 * theta4 E C r := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (mu4 E C r + gamma4 E 5 * theta4 E C r - w4 E C r 5 5) =
      qform4 (10088604 : ℝ) (11810898 : ℝ) (-26724333 : ℝ) (1454097 : ℝ) (77061888 : ℝ) (-45069499 : ℝ) (29835331 : ℝ) (75080300 : ℝ) (-12596772 : ℝ) (18053806 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, mu4, mu4_P2, gamma4, theta4, theta4_P2, w4, w4_P2, w4_55_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hq : 0 ≤ qform4 (10088604 : ℝ) (11810898 : ℝ) (-26724333 : ℝ) (1454097 : ℝ) (77061888 : ℝ) (-45069499 : ℝ) (29835331 : ℝ) (75080300 : ℝ) (-12596772 : ℝ) (18053806 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_pivot34 hl1 hl2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_diag_le_6 {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : w4 E C r 6 6 ≤ mu4 E C r + gamma4 E 6 * theta4 E C r := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (mu4 E C r + gamma4 E 6 * theta4 E C r - w4 E C r 6 6) =
      qform4 (12553524 : ℝ) (20681616 : ℝ) (12044274 : ℝ) (6500526 : ℝ) (29064508 : ℝ) (-31288512 : ℝ) (-8703026 : ℝ) (109909090 : ℝ) (11218743 : ℝ) (2607546 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, mu4, mu4_P2, gamma4, theta4, theta4_P2, w4, w4_P2, w4_66_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hl3 : 0 ≤ l3 := by simp only [l3]; linarith
  have hl4 : 0 ≤ l4 := by simp only [l4]; linarith
  have hq : 0 ≤ qform4 (12553524 : ℝ) (20681616 : ℝ) (12044274 : ℝ) (6500526 : ℝ) (29064508 : ℝ) (-31288512 : ℝ) (-8703026 : ℝ) (109909090 : ℝ) (11218743 : ℝ) (2607546 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_setaside1_pivot4 hl1 hl2 hl3 hl4 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_diag_le_7 {E C r D : ℝ} (hE : 0 ≤ E) (_hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) : w4 E C r 7 7 ≤ mu4 E C r + gamma4 E 7 * theta4 E C r := by
  set l1 : ℝ := 1 - 6 / 7 * (E + r + D)
  set l2 : ℝ := 6 / 7 * E
  set l3 : ℝ := 6 / 7 * r
  set l4 : ℝ := 6 / 7 * D
  have hid : (1800 : ℝ) * (mu4 E C r + gamma4 E 7 * theta4 E C r - w4 E C r 7 7) =
      qform4 (3824496 : ℝ) (8742906 : ℝ) (-11193675 : ℝ) (-579918 : ℝ) (46068348 : ℝ) (-19516633 : ℝ) (-24019572 : ℝ) (37711790 : ℝ) (-15492445 : ℝ) (63334408 : ℝ) l1 l2 l3 l4 := by
    subst hD
    simp only [l1, l2, l3, l4, qform4, mu4, mu4_P2, gamma4, theta4, theta4_P2, w4, w4_P2, w4_77_P2, P2.eval, xi4, eta4, zeta4]
    push_cast; ring
  have hl1 : 0 ≤ l1 := by simp only [l1]; linarith
  have hl2 : 0 ≤ l2 := by simp only [l2]; linarith
  have hq : 0 ≤ qform4 (3824496 : ℝ) (8742906 : ℝ) (-11193675 : ℝ) (-579918 : ℝ) (46068348 : ℝ) (-19516633 : ℝ) (-24019572 : ℝ) (37711790 : ℝ) (-15492445 : ℝ) (63334408 : ℝ) l1 l2 l3 l4 :=
    qform4_nonneg_pivot34 hl1 hl2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem w4_offdiag_nonneg {E C r D : ℝ} (hE : 0 ≤ E) (hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6)
    (i j : Fin 8) (hij : i ≠ j) : 0 ≤ w4 E C r i j := by
  match i, j with
  | 0, 7 => exact w4_07_nonneg hE hr hD0 hD hS
  | 2, 1 => exact w4_21_nonneg hE hr hD0 hD hS
  | 2, 3 => exact w4_23_nonneg hE hr hD0 hD hS
  | 3, 2 => exact w4_32_nonneg hE hr hD0 hD hS
  | 4, 5 => exact w4_45_nonneg hE hr hD0 hD hS
  | 5, 4 => exact w4_54_nonneg hE hr hD0 hD hS
  | 7, 0 => exact w4_70_nonneg hE hr hD0 hD hS
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => exact (hij rfl).elim
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
  | 2, 0 | 2, 4 | 2, 5 | 2, 6 | 2, 7
  | 3, 0 | 3, 1 | 3, 4 | 3, 5 | 3, 6 | 3, 7
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 6 | 4, 7
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 6 | 5, 7
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7
  | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 => simp [w4, w4_P2, P2.eval_zero]

theorem w4_diag_le {E C r D : ℝ} (hE : 0 ≤ E) (hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6)
    (i : Fin 8) : w4 E C r i i ≤ mu4 E C r + gamma4 E i * theta4 E C r := by
  fin_cases i
  · exact w4_diag_le_0 hE hr hD0 hD hS
  · exact w4_diag_le_1 hE hr hD0 hD hS
  · exact w4_diag_le_2 hE hr hD0 hD hS
  · exact w4_diag_le_3 hE hr hD0 hD hS
  · exact w4_diag_le_4 hE hr hD0 hD hS
  · exact w4_diag_le_5 hE hr hD0 hD hS
  · exact w4_diag_le_6 hE hr hD0 hD hS
  · exact w4_diag_le_7 hE hr hD0 hD hS

theorem simplex_signs4 {E C r D : ℝ} (hE : 0 ≤ E) (hr : 0 ≤ r) (hD0 : 0 ≤ D)
    (hD : D = C - 1 - r) (hS : E + r + D ≤ 7 / 6) :
    0 ≤ mu4 E C r ∧ 0 ≤ theta4 E C r ∧ 0 ≤ nu4 E C r ∧
    (∀ i j : Fin 8, i ≠ j → 0 ≤ w4 E C r i j) ∧
    (∀ i : Fin 8, w4 E C r i i ≤ mu4 E C r + gamma4 E i * theta4 E C r) :=
  ⟨mu4_nonneg hE hr hD0 hD hS, theta4_nonneg hE hr hD0 hD hS, nu4_nonneg hE hr hD0 hD hS,
   w4_offdiag_nonneg hE hr hD0 hD hS, w4_diag_le hE hr hD0 hD hS⟩

end

end KuperbergArea
