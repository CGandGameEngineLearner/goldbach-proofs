import Mathlib

/-! Resolution of propositional clauses by natural-number masks.
The positive and negative masks are disjunctions. A clash between the
negative mask on the left and the positive mask on the right is removed
only when it is unique. The guards make every instruction sound. -/

namespace Deduced

structure Clause where
  pos : ℕ
  neg : ℕ

namespace Clause

def Holds (v : ℕ → Prop) (a : Clause) : Prop :=
  (∃ i, a.pos.testBit i = true ∧ v i) ∨ ∃ i, a.neg.testBit i = true ∧ ¬ v i

def cut (a b : Clause) : Clause :=
  let u := a.neg &&& b.pos
  if u &&& (u-1) == 0 then
    ⟨a.pos ||| (b.pos ^^^ u), b.neg ||| (a.neg ^^^ u)⟩
  else a

variable {v : ℕ → Prop} {a b : Clause}

theorem Holds.cut (ha : Holds v a) (hb : Holds v b) : Holds v (a.cut b) := by
  let u := a.neg &&& b.pos
  change Holds v (if u &&& (u-1) == 0 then
      ⟨a.pos ||| (b.pos ^^^ u), b.neg ||| (a.neg ^^^ u)⟩ else a)
  split
  · rename_i hu
    rw [beq_iff_eq] at hu
    rcases ha with ⟨i,hi,h⟩|⟨i,hi,h⟩
    · exact Or.inl ⟨i, by simp [hi], h⟩
    rcases hb with ⟨j,hj,k⟩|⟨j,hj,k⟩
    · by_cases hi' : u.testBit i = true
      · by_cases hj' : u.testBit j = true
        · have hn : u ≠ 0 := fun hz => by simp [hz] at hi'
          obtain ⟨d,hd⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn).mp hu
          rw [hd,Nat.testBit_two_pow,decide_eq_true_eq] at hi' hj'
          exact (h (hi'.symm.trans hj' ▸ k)).elim
        exact Or.inl ⟨j, by simp [hj,hj'], k⟩
      exact Or.inr ⟨i, by simp [hi,hi'], h⟩
    exact Or.inr ⟨j, by simp [hj], k⟩
  · exact ha

theorem empty : ¬ Holds v ⟨0,0⟩ := by simp [Holds]

def single (x : ℕ) (p : Bool) : Clause :=
  if p then ⟨1 <<< x,0⟩ else ⟨0,1 <<< x⟩

def union (a b : Clause) : Clause := ⟨a.pos ||| b.pos, a.neg ||| b.neg⟩

theorem holds_single {x : ℕ} {p : Bool} :
    Holds v (single x p) ↔ if p then v x else ¬v x := by
  cases p <;> simp [single,Holds,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem holds_union : Holds v (a.union b) ↔ Holds v a ∨ Holds v b := by
  simp only [Holds,union,Nat.testBit_or,Bool.or_eq_true]
  grind

end Clause

end Deduced

namespace Deduced

abbrev Table := ℕ → Clause
def Valid (v : ℕ → Prop) (f : Table) : Prop := ∀ j, (f j).Holds v

/-- Evaluate a block of binary instructions. Negative premises stand
on the left of the cut. Local registers are assigned in increasing order. -/
def run (t : ℕ → ℕ) : ℕ → ℕ → Table → Table
  | 0, a, f =>
    let w := t a
    fun _ => (f (w &&& 65535)).cut (f (w >>> 16))
  | k+1, a, f =>
    let m := a+(1 <<< k)
    let low := run t k a f
    let g := fun i => if a ≤ i ∧ i < m then low i else f i
    let high := run t k m g
    fun i => if i < m then low i else high i

theorem Valid.run {v : ℕ → Prop} {f : Table} (hf : Valid v f) (t : ℕ → ℕ) (k a : ℕ) :
    Valid v (Deduced.run t k a f) := by
  induction k generalizing a f with
  | zero =>
    intro i
    rw [Deduced.run]
    exact Clause.Holds.cut (hf _) (hf _)
  | succ k ih =>
    intro i
    rw [Deduced.run]
    dsimp only
    split
    · exact ih hf a i
    · refine ih ?_ _ i
      intro x
      dsimp only
      split
      · exact ih hf a x
      · exact hf x

end Deduced

/-! Resolution proofs in independently checkable blocks. A block has
local registers, access to all premises, and access to previously
checked entries. Its published outputs must match the ledger exactly. -/

namespace Deduced

def Covered (v : ℕ → Prop) (r : Table) (n : ℕ) := ∀ j < n, (r j).Holds v

def initial (p r : Table) (n i : ℕ) : Clause :=
  if 8192 ≤ i ∧ i < 8192+n then r (i-8192) else p (i-32768)

def same (a b : Clause) := a.pos == b.pos && a.neg == b.neg

def checkAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | j+1 => f j && checkAll f j

theorem checked {f : ℕ → Bool} {n : ℕ} (h : checkAll f n = true) :
    ∀ j < n, f j = true := by
  induction n with
  | zero => intros; omega
  | succ i ih =>
    rw [checkAll,Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hl|rfl
    · exact ih h.2 j hl
    · exact h.1

def block (p r : Table) (n m k : ℕ) (commands out : ℕ → ℕ) :=
  let x := run commands k 0 (initial p r n)
  checkAll (fun j => same (x (out j)) (r (n+j))) m

theorem advance {p r : Table} {v : ℕ → Prop} {n : ℕ} (m k : ℕ)
    (commands out : ℕ → ℕ) (hp : Valid v p) (hr : Covered v r n)
    (h : block p r n m k commands out = true) :
    Covered v r (n+m) := by
  have base : Valid v (initial p r n) := by
    intro i
    unfold initial
    split
    · exact hr _ (by omega)
    · exact hp _
  intro t ht
  by_cases hlt : t < n
  · exact hr t hlt
  have hx := checked (f:=fun j =>
      same (run commands k 0 (initial p r n) (out j)) (r (n+j)))
    (n:=m) h (t-n) (by omega)
  rw [Nat.add_sub_of_le (le_of_not_gt hlt),same,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hx
  have he : run commands k 0 (initial p r n) (out (t-n)) = r t := by
    cases h₁ : run commands k 0 (initial p r n) (out (t-n))
    cases h₂ : r t
    rw [h₁,h₂] at hx
    exact congrArg₂ Clause.mk hx.1 hx.2
  rw [← he]
  exact base.run commands k 0 _

theorem first {v : ℕ → Prop} {r : Table} : Covered v r 0 := by
  intro j hj
  omega

theorem impossible {v : ℕ → Prop} {r : Table} {n : ℕ}
    (h : Covered v r n) (i : ℕ) (hi : i < n) (hh : same (r i) ⟨0,0⟩ = true) : False := by
  have he : r i = ⟨0,0⟩ := by
    cases h₁ : r i
    rw [h₁,same,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hh
    exact congrArg₂ Clause.mk hh.1 hh.2
  have hs := h i hi
  rw [he] at hs
  exact Clause.empty hs

end Deduced
