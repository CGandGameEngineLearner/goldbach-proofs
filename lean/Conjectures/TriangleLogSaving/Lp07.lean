import Conjectures.TriangleLogSaving.Lp07.Layer0
import Conjectures.TriangleLogSaving.Lp07.Layer1
import Conjectures.TriangleLogSaving.Lp07.Layer2
import Conjectures.TriangleLogSaving.Lp07.Layer3
import Conjectures.TriangleLogSaving.Lp07.Layer4
import Conjectures.TriangleLogSaving.Lp07.Layer5
import Conjectures.TriangleLogSaving.Lp07.Layer6
import Conjectures.TriangleLogSaving.Lp07.Layer7
import Conjectures.TriangleLogSaving.Lp07.Layer8
namespace LP1446
open DC1429 DN1439
def ax (i : Fin 52) : List Col :=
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
  | 20 => ax20
  | 21 => ax21
  | 22 => ax22
  | 23 => ax23
  | 24 => ax24
  | 25 => ax25
  | 26 => ax26
  | 27 => ax27
  | 28 => ax28
  | 29 => ax29
  | 30 => ax30
  | 31 => ax31
  | 32 => ax32
  | 33 => ax33
  | 34 => ax34
  | 35 => ax35
  | 36 => ax36
  | 37 => ax37
  | 38 => ax38
  | 39 => ax39
  | 40 => ax40
  | 41 => ax41
  | 42 => ax42
  | 43 => ax43
  | 44 => ax44
  | 45 => ax45
  | 46 => ax46
  | 47 => ax47
  | 48 => ax48
  | 49 => ax49
  | 50 => ax50
  | 51 => ax51
  | _ => []
def bx (i : Fin 52) : List Col :=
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
  | 20 => bx20
  | 21 => bx21
  | 22 => bx22
  | 23 => bx23
  | 24 => bx24
  | 25 => bx25
  | 26 => bx26
  | 27 => bx27
  | 28 => bx28
  | 29 => bx29
  | 30 => bx30
  | 31 => bx31
  | 32 => bx32
  | 33 => bx33
  | 34 => bx34
  | 35 => bx35
  | 36 => bx36
  | 37 => bx37
  | 38 => bx38
  | 39 => bx39
  | 40 => bx40
  | 41 => bx41
  | 42 => bx42
  | 43 => bx43
  | 44 => bx44
  | 45 => bx45
  | 46 => bx46
  | 47 => bx47
  | 48 => bx48
  | 49 => bx49
  | 50 => bx50
  | 51 => bx51
  | _ => []
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 9000 in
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
  · exact pack20
  · exact pack21
  · exact pack22
  · exact pack23
  · exact pack24
  · exact pack25
  · exact pack26
  · exact pack27
  · exact pack28
  · exact pack29
  · exact pack30
  · exact pack31
  · exact pack32
  · exact pack33
  · exact pack34
  · exact pack35
  · exact pack36
  · exact pack37
  · exact pack38
  · exact pack39
  · exact pack40
  · exact pack41
  · exact pack42
  · exact pack43
  · exact pack44
  · exact pack45
  · exact pack46
  · exact pack47
  · exact pack48
  · exact pack49
  · exact pack50
  · exact pack51
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 9000 in
theorem disjointCheck : increases (ranking (serial ax bx)) = true := by decide +kernel
end LP1446


theorem Conjectures.TriangleLogSaving.Lp07 : (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let G := fun S : Finset ℕ => ((rows S).filter Nat.Prime).card
let Z : Finset ℕ := {248669423, 1044418559, 1116589593, 1707097634, 1993661154, 2139177194, 2297620964, 2502733319, 2678781569, 3017106918, 3026398274, 3104715213, 3125554089, 3131935959, 3164091663, 3191292143, 3197595809, 3251560233, 3260450529, 3311913903, 3323788844, 3332305478, 3348382343, 3349562388, 3375163584}
let p := fun S U : Finset ℕ => (S ∩ U).card % 2
let dx := fun S T : Finset ℕ => (S \ T) ∪ (T \ S)
∀ U : Fin 16 → Finset ℕ, (∀ i, U i ⊆ Z) →
  ∃ S T : Finset ℕ, S ⊆ A ∧ T ⊆ A ∧ same S T ∧ (∀ i, p S (U i) = p T (U i)) ∧
    G T < G S ∧ 2 * (G S - G T) = (dx S T ∩ Z).card) := by
  exact LP1446.done LP1446.roots LP1446.ax LP1446.bx LP1446.allPacked LP1446.disjointCheck
