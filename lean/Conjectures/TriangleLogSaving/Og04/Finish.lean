import Conjectures.TriangleLogSaving.Og04.Sparse
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Complete
import Conjectures.TriangleLogSaving.Og04.Certified
import Conjectures.TriangleLogSaving.Og04.Leaf
import Conjectures.TriangleLogSaving.Og04.Walk

/- Specialization of JD04, Finish (wcwishson). Only the recovery-dependent
   arguments change. The original finite certificates are imported unchanged. -/

section
noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Scan
open FourPlan Stripe Matching

theorem quickCharges_valid_tests {f : ℕ → ℕ} {L : Block} {H : Family} {P A : List ℕ}
    (g : TestState f L H) (c : Core f L) (ep : P.toFinset = par ∩ L)
    (np : P.length = 4) (v : ∀ n ∈ A, n < 392 ∧ Valid L H (choice (par ∩ L) n))
    (len : (P ++ A.flatMap atoms).length = 10) (k : ℕ) :
    (quickCharges P A).testBit (assignment f (P ++ A.flatMap atoms) k) = true := by
  have nd : P.Nodup := by
    have h : P.toFinset.card = P.length := by rw [ep,c.m,np]
    exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (P : Multiset ℕ))).mp h
  have n := len
  rw [List.length_append,np] at n
  rw [quickCharges,Quick.stream_eq np nd (fun i h => (v i h).1) n]
  exact charges_valid_tests g c ep np v len k

end TapeRigidity.JD04.Scan
end
end
section
noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Scan
open FourPlan Stripe

theorem rapidCharges_valid_tests {f : ℕ → ℕ} {L : Block} {H : Family} {P A : List ℕ}
    (g : TestState f L H) (c : Core f L) (ep : P.toFinset = par ∩ L)
    (np : P.length = 4) (v : ∀ n ∈ A, n < 392 ∧ Valid L H (choice (par ∩ L) n))
    (len : (P ++ A.flatMap atoms).length = 10) (k : ℕ) :
    (rapidCharges P A).testBit (assignment f (P ++ A.flatMap atoms) k) = true := by
  have n := len
  rw [List.length_append,np] at n
  rw [rapidCharges_eq P A v (by omega)]
  exact quickCharges_valid_tests g c ep np v len k

end TapeRigidity.JD04.Scan
end
end
