import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Finish

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Scan
open FourPlan Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
variable {n m a b : ℕ} {P : List ℕ} {S : Finset Alt}


/- Keep the full mask in the high bits, with a bounded low-order
   residue. Extracting the high part is an exact operation. -/

def foldMask (v : ℕ) :=
  Nat.add (Nat.shiftLeft v 32) (Nat.mod v 2147483647)
def fastMask (v : ℕ) (F : ℕ → Bool) : Bool :=
  fastNat (foldMask v) fun i => F (Nat.shiftRight i 32)


def spin (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, v => v == 0
  | n+1, v =>
    if v = 0 then true else
    fastNat (lowCode v) fun a => f a && fastMask (v ^^^ (1 <<< a)) (spin f n)



def sprint (finish : List ℕ → Bool) (flex : ℕ) (P : List ℕ)
    (deny : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, r, _, A => (r == 0) && finish A
  | z+1, r, B, A =>
    if r = 0 then finish A else
    fastMask (roll P B r) fun E => spin (fun n =>
      fastNat (Nat.sub r (units n)) fun r2 =>
      if Nat.beq r2 0 then finish (n :: A)
      else fastMask (Nat.land (Nat.land B (further flex n)) (if Nat.ble 336 n then deny n else allCodes))
        fun B2 => sprint finish flex P deny z r2 B2 (n :: A)) 392 E


def checkSprint (M : ℕ → ℕ → ℕ) (k : ℕ) :=
  let P := column k
  fastMask (flexible P) fun free =>
  fastMask (seeds M k P true) fun core =>
  fastMask (seeds M k P false) fun rest =>
  sprint (finish P) free P (blocked M k) 6 6 core [] &&
    sprint (finish P) free P (narrow core) 6 6 rest []


lemma fastMask_eq (v : ℕ) (F : ℕ → Bool) : fastMask v F = F v := by
  rw [fastMask, fastNat_eq]
  have lt : v % 2147483647 < 2^32 :=
    (Nat.mod_lt v (by decide : 0 < 2147483647)).trans (by decide)
  change F (((v <<< 32) + v % 2147483647) >>> 32) = F v
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.add_comm,Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt lt,Nat.zero_add]

lemma spin_eq (F : ℕ → Bool) (z v : ℕ) : spin F z v = iterate F z v := by
  induction z generalizing v with
  | zero => rfl
  | succ z ih =>
    rw [spin,iterate]
    simp only [fastMask_eq,fastNat_eq,ih]

lemma sprint_eq (F : List ℕ → Bool) (flex : ℕ) (P : List ℕ) (deny : ℕ → ℕ)
    (z r B : ℕ) (A : List ℕ) :
    sprint F flex P deny z r B A = walkQ F flex P deny z r B A := by
  induction z generalizing r B A with
  | zero => rfl
  | succ z ih =>
    rw [sprint,walkQ]
    simp only [fastMask_eq,fastNat_eq,spin_eq,ih]

def run (M : ℕ → ℕ → ℕ) (k : ℕ) := fastNat k (checkSprint M)

lemma run_eq (M : ℕ → ℕ → ℕ) (k : ℕ) : run M k = inspectPlan M k := by
  simp only [run,fastNat_eq,checkSprint,inspectPlan,fastMask_eq,sprint_eq]


end Scan

end TapeRigidity.JD04
end
