import Mathlib
import Conjectures.TriangleLogSaving.Kb03

namespace LiftFan
open Finset Extra
open OnePoint (ucol)
open JRSeven (D)

def vcol (i : ℕ) := vec i 0 + 5 * vec i 1 + 17 * vec i 2 + 73 * vec i 3

def comb (a b : ℕ) := a ||| b
instance : Std.Commutative comb := ⟨Nat.or_comm⟩
instance : Std.Associative comb := ⟨Nat.or_assoc⟩
def bitset (A : Finset ℕ) := A.fold comb 0 (fun i => 2^(pos i))

def lin (u v : ℤ) : GVec := ![u-v,5*u-v,17*u-v,73*u-v,0]
def test (A : Finset ℕ) :=
  lineOK (lin (∑ i ∈ A, ucol i) (∑ i ∈ A, vcol i)) (bitset (insert 175 A))
lemma bits (A : Finset ℕ) (r) : (bitset A).testBit (pos r) = true ↔ r ∈ A := by
  induction A using Finset.induction with
  | empty => simp [bitset]
  | @insert a A ha ih =>
    have ij : pos a = pos r ↔ r = a := by unfold pos;omega
    unfold bitset at ih ⊢
    rw [fold_insert ha,comb,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,ij,ih,mem_insert]

lemma good {A : Finset ℕ} {e : ℕ} (t : test A = true)
    (he : e < 175) (out : e ∉ A) :
    (∑ i ∈ A,vcol i) * ucol e ≠ (∑ i ∈ A,ucol i) * vcol e := by
  obtain ⟨h,ht⟩ := Bool.and_eq_true_iff.mp t
  intro eq
  let u := ∑ i ∈ A,ucol i
  let v := ∑ i ∈ A,vcol i
  have z : bil (lin u v) (vec e) = 0 := by
    change v * ucol e = u * vcol e at eq
    unfold ucol vcol at eq
    simp only [bil,lin,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    linear_combination -eq
  have bit := zero_bit (r := e) (mem_range.mpr (by omega)) (of_decide_eq_true h) z
  have b := congrArg (fun y : ℕ => y.testBit (pos e)) (beq_iff_eq.mp ht)
  have mem : e ∈ insert 175 A := by
    apply (bits _ _).mp
    simpa only [Nat.testBit_or,bit,Bool.true_or] using b.symm
  exact out ((mem_insert.mp mem).resolve_left he.ne)

noncomputable section
open scoped Classical
open OnePoint (val moving mv bounded earlier u_eq)
lemma v_eq (d : ℕ → ℝ) : ∑ i ∈ I, (vcol i : ℝ) * val d i = 0 := by
  simp only [vcol,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [earlier d 0 (by decide),earlier d 1 (by decide),
      earlier d 2 (by decide),earlier d 3 (by decide)]
  ring

variable {e : ℕ} {d : ℕ → ℝ}
lemma projected (helt : e < 175) {b : ℝ}
    (same : ∀ i ∈ moving e d, val d i = b)
    {w : ℕ → ℤ} (zero : ∑ i ∈ I, (w i : ℝ) * val d i = 0) :
    (w e : ℝ) * val d e + (↑(∑ i ∈ moving e d, w i) : ℝ) * b = 0 := by
  have he : e ∈ I := mem_range.mpr (helt.trans (by decide : 175 < 176))
  have eq : ∑ i ∈ insert e (moving e d), (w i : ℝ) * val d i = 0 := by
    refine Eq.trans (sum_subset (insert_subset he (bounded e d)) ?_) zero
    intro i hi hn
    have hz : val d i = 0 := by
      by_contra nz
      exact hn (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr
        ⟨fun b => hn (mem_insert.mpr (.inl b)),hi⟩,nz⟩))
    rw [hz,mul_zero]
  rw [sum_insert (fun a => (mv a).2.1 rfl)] at eq
  rw [Int.cast_sum,sum_mul]
  refine Eq.trans (congrArg ((w e:ℝ) * val d e + ·) ?_) eq
  exact sum_congr rfl fun i hi => by rw [same _ hi]


lemma not_constant (h : e < 175) (cert : test (moving e d) = true)
    (ne : (moving e d).Nonempty) {b : ℝ}
    (same : ∀ i ∈ moving e d, val d i = b) : False := by
  let A := moving e d
  have neq := good cert h (fun he => (mv he).2.1 rfl)
  have left := projected h same (v_eq d)
  have right := projected h same (u_eq d)
  have z : ((∑ i ∈ A, vcol i : ℤ) : ℝ) * ucol e - ((∑ i ∈ A, ucol i : ℤ) : ℝ) * vcol e ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast neq)
  obtain ⟨a,aa⟩ := ne
  apply (mem_filter.mp aa).2
  rw [same a aa]
  apply (mul_eq_zero.mp (show
    (((∑ i ∈ A, vcol i : ℤ) : ℝ) * ucol e - ((∑ i ∈ A, ucol i : ℤ) : ℝ) * vcol e) * b = 0 by
      unfold A
      linear_combination (ucol e:ℝ) * left - (vcol e:ℝ) * right)).resolve_left z

end
end LiftFan
