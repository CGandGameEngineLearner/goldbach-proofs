import Erdos963OrdinarySeven
import Erdos963ParityLift

/-! Transfer a certificate for the ten ordered four-term collisions to
ordinary dissociation of five entries from a set of eight odd integers. -/
open Erdos963SixtyFour
namespace Erdos963OrdinarySmall

def FiveCollision (a b c d e : ℤ) : Prop :=
  a+d=b+c ∨ a+b+c=d ∨ a+e=b+c ∨ a+b+c=e ∨ a+e=b+d ∨ a+b+d=e ∨
    a+e=c+d ∨ a+c+d=e ∨ b+e=c+d ∨ b+c+d=e

def EightCertificate : Prop :=
  ∀ (q : Fin 8 → ℤ), 0<2*q 0+1 → StrictMono q →
    ∃ a b c d e : Fin 8, a<b ∧ b<c ∧ c<d ∧ d<e ∧
      ¬FiveCollision (2*q a+1) (2*q b+1) (2*q c+1) (2*q d+1) (2*q e+1)

theorem eight_odd_of_certificate (cert : EightCertificate) (A : Finset ℤ)
    (hA : ∀ x∈A, 0<x ∧ ¬ (2:ℤ)∣x) (big : 7<A.card) : HasSubset A 5 := by
  classical
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq (show 8≤A.card by omega)
  let x : Fin 8 → ℤ := S.orderEmbOfFin hcard
  have asc : StrictMono x := (S.orderEmbOfFin hcard).strictMono
  have mem (i : Fin 8) : x i∈A := hS (S.orderEmbOfFin_mem hcard i)
  let q (i : Fin 8) := (x i-1)/2
  have eq (i : Fin 8) : 2*q i+1=x i := by
    have odd := (hA _ (mem i)).2
    dsimp [q]
    omega
  have qasc : StrictMono q := by
    intro i j hij
    have iE := eq i
    have jE := eq j
    have lt := asc hij
    omega
  obtain ⟨a,b,c,d,e,hab,hbc,hcd,hde,avoid⟩ :=
    cert q (by rw [eq]; exact (hA _ (mem _)).1) qasc
  simp only [eq, FiveCollision, not_or] at avoid
  apply extract (v:=![x a,x b,x c,x d,x e])
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> first | exact asc hab | exact asc hbc | exact asc hcd | exact asc hde
  · intro i
    fin_cases i <;> exact mem _
  · apply odd_five_clear (hA _ (mem _)).1 (asc hab) (asc hbc) (asc hcd) (asc hde)
      (hA _ (mem a)).2 (hA _ (mem b)).2 (hA _ (mem c)).2 (hA _ (mem d)).2 (hA _ (mem e)).2
    all_goals unfold Clash; omega

theorem fourteen_positive_of_certificate (cert : EightCertificate) (A : Finset ℤ)
    (pos : ∀ x∈A, 0<x) (big : 13<A.card) : HasSubset A 5 :=
  Erdos963ParityLift.positive_bound (u:=6) (v:=7) seven_positive (eight_odd_of_certificate cert) A pos big

#print axioms eight_odd_of_certificate
#print axioms fourteen_positive_of_certificate
end Erdos963OrdinarySmall
