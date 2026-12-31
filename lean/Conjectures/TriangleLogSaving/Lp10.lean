import Conjectures.TriangleLogSaving.Lp10.Layer0
import Conjectures.TriangleLogSaving.Lp10.Layer1
import Conjectures.TriangleLogSaving.Lp10.Layer2
import Conjectures.TriangleLogSaving.Lp10.Layer3
import Conjectures.TriangleLogSaving.Lp10.Layer4
import Conjectures.TriangleLogSaving.Lp10.Layer5
import Conjectures.TriangleLogSaving.Lp10.Layer6
import Conjectures.TriangleLogSaving.Lp10.Layer7
import Conjectures.TriangleLogSaving.Lp10.Layer8
import Conjectures.TriangleLogSaving.Lp10.Layer9
import Conjectures.TriangleLogSaving.Lp10.Layer10
namespace LP1462
open DC1429 DN1439
def ax (i : Fin 20) : List Col :=
  match i.val with
  | 0 => ax0
  | 1 => ax1
  | 2 => ax2
  | 3 => ax3
  | 4 => ax4
  | 5 => ax5
  | 6 => ax6
  | 7 => ax7
  | 8 => ax8
  | 9 => ax9
  | 10 => ax10
  | 11 => ax11
  | 12 => ax12
  | 13 => ax13
  | 14 => ax14
  | 15 => ax15
  | 16 => ax16
  | 17 => ax17
  | 18 => ax18
  | 19 => ax19
  | _ => []
def bx (i : Fin 20) : List Col :=
  match i.val with
  | 0 => bx0
  | 1 => bx1
  | 2 => bx2
  | 3 => bx3
  | 4 => bx4
  | 5 => bx5
  | 6 => bx6
  | 7 => bx7
  | 8 => bx8
  | 9 => bx9
  | 10 => bx10
  | 11 => bx11
  | 12 => bx12
  | 13 => bx13
  | 14 => bx14
  | 15 => bx15
  | 16 => bx16
  | 17 => bx17
  | 18 => bx18
  | 19 => bx19
  | _ => []
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem allPacked : ∀ i, Packed roots i (ax i) (bx i) := by
  intro i
  fin_cases i
  · exact pack0
  · exact pack1
  · exact pack2
  · exact pack3
  · exact pack4
  · exact pack5
  · exact pack6
  · exact pack7
  · exact pack8
  · exact pack9
  · exact pack10
  · exact pack11
  · exact pack12
  · exact pack13
  · exact pack14
  · exact pack15
  · exact pack16
  · exact pack17
  · exact pack18
  · exact pack19
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem disjointCheck : increases (ranking (serial ax bx)) = true := by decide +kernel
end LP1462
namespace LP1462
open DC1429 DN1439
theorem ready :
    ∃ (p : ℕ → ℕ) (S T : Fin 20 → Finset ℕ),
    (∀ i, S i ⊆ A) ∧ (∀ i, T i ⊆ A) ∧
    (∀ i, Disjoint (rows (S i)) (rows (T i))) ∧
    (Pairwise fun i j => Disjoint (rows (S i) ∪ rows (T i)) (rows (S j) ∪ rows (T j))) ∧
    (∀ i d, d ∈ Finset.Icc 1 lim →
      divs (S i) d + (lower p i).count d = divs (T i) d + (upper p i).count d) ∧
    (∀ i, mass (S i) = mass (T i) + gain i) := by
  exact ⟨roots, _, _, summary roots ax bx allPacked disjointCheck⟩
end LP1462

set_option maxHeartbeats 3200000 in

theorem Conjectures.TriangleLogSaving.Lp10 : (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let G := fun S : Finset ℕ => ((rows S).filter Nat.Prime).card
let C := fun (S : Finset ℕ) (h : ℕ) => (S.filter fun j => (j+h) % k ∈ S).card
let I := Finset.Icc 1 (k/2)
let b := fun (S : Finset ℕ) (h : ℕ) => (C S h + C (A \ S) h) % 2
∃ R : Finset ℕ, R ⊆ A ∧ ∀ U : Finset ℕ, U ⊆ I → U.card = 12 →
  ∃ S T : Finset ℕ, S ⊆ A ∧ T ⊆ A ∧ same R S ∧ same R T ∧
    (∀ h ∈ U, b S h = b T h) ∧ G S ≠ G T) := by
  obtain ⟨p,S,T,subS,subT,_,sep,hv,hg⟩ := LP1462.ready
  exact LP1462.collide p S T subS subT sep hv hg
