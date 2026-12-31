import Conjectures.TriangleLogSaving.Dc10.Layer0
import Conjectures.TriangleLogSaving.Dc10.Layer1
import Conjectures.TriangleLogSaving.Dc10.Layer2
import Conjectures.TriangleLogSaving.Dc10.Layer3
import Conjectures.TriangleLogSaving.Dc10.Layer4
import Conjectures.TriangleLogSaving.Dc10.Layer5
import Conjectures.TriangleLogSaving.Dc10.Layer6
namespace DC1429
def la : List Col := ((((la0 ++ la1) ++ (la2 ++ (la3 ++ la4))) ++ ((la5 ++ la6) ++ (la7 ++ (la8 ++ la9)))) ++ (((la10 ++ la11) ++ (la12 ++ (la13 ++ la14))) ++ ((la15 ++ (la16 ++ la17)) ++ (la18 ++ (la19 ++ la20)))))
def lb : List Col := ((((lb0 ++ lb1) ++ (lb2 ++ (lb3 ++ lb4))) ++ ((lb5 ++ lb6) ++ (lb7 ++ (lb8 ++ lb9)))) ++ (((lb10 ++ lb11) ++ (lb12 ++ (lb13 ++ lb14))) ++ ((lb15 ++ (lb16 ++ lb17)) ++ (lb18 ++ (lb19 ++ lb20)))))
theorem certPr : Valid (la ++ lb) := joinP (joinP (joinP (joinP (joinP pla0 pla1) (joinP pla2 (joinP pla3 pla4))) (joinP (joinP pla5 pla6) (joinP pla7 (joinP pla8 pla9)))) (joinP (joinP (joinP pla10 pla11) (joinP pla12 (joinP pla13 pla14))) (joinP (joinP pla15 (joinP pla16 pla17)) (joinP pla18 (joinP pla19 pla20))))) (joinP (joinP (joinP (joinP plb0 plb1) (joinP plb2 (joinP plb3 plb4))) (joinP (joinP plb5 plb6) (joinP plb7 (joinP plb8 plb9)))) (joinP (joinP (joinP plb10 plb11) (joinP plb12 (joinP plb13 plb14))) (joinP (joinP plb15 (joinP plb16 plb17)) (joinP plb18 (joinP plb19 plb20)))))
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 9000 in
theorem certvalid : ((la ++ lb).flatMap items).all chk = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 9000 in
theorem certdistinct : increases (ranking (((la ++ lb).flatMap items).map Prod.fst)) = true := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 9000 in
theorem certsameSize : (la.flatMap items).length = (lb.flatMap items).length := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 9000 in
theorem certsameDiv : ranking ((la.flatMap items).flatMap vis) = ranking ((lb.flatMap items).flatMap vis) := by decide +kernel
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 9000 in
theorem certprDiff : countP (la.flatMap items) = countP (lb.flatMap items) + 12 := by decide +kernel
end DC1429


theorem Conjectures.TriangleLogSaving.Dc10 : (open scoped Classical in
let N : ℕ := 82990547640
let D : ℕ := 9218586
let a : ℕ := 21
let X := N/2
let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ x < X
let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
 (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
let n : ℕ := 3^a
let J := Finset.range n
let u := fun (S : Finset ℕ) (j : ℕ) =>
 let x := N/4+1+2*j
 (if j=0 then (5:ℤ) else 0) + (if x ∈ R then (if x ∈ S then (1:ℤ) else -1) else 0)
let C := fun (S : Finset ℕ) (b h : ℕ) =>
 ∑ x ∈ J, ∑ y ∈ J, ∑ z ∈ J,
 if (x+(b-1)*y) % n = (h+b*z) % n then u S x*u S y*u S z else 0
let eq := fun (S T : Finset ℕ) (b : ℕ) =>
 ∀ h ∈ J, C S b h - C T b h = C S b ((h+n/3) % n) - C T b ((h+n/3) % n)
let col := fun x : ℕ => Finset.image (fun i => x + (2*n/3)*i) (Finset.range 3)
let A := (Finset.range N).filter fun x => col x ⊆ F
let rows := fun H : Finset ℕ => H.biUnion col
∃ A₁ A₂ : Finset ℕ, A₁ ⊆ A ∧ A₂ ⊆ A ∧ Disjoint A₁ A₂ ∧
 let S := rows A₁
 let T := rows A₂
 same S T ∧ eq S T 2 ∧ G S = G T + 12) := by
  exact DC1429.solve DC1429.la DC1429.lb DC1429.certPr DC1429.certvalid DC1429.certdistinct DC1429.certsameSize DC1429.certsameDiv DC1429.certprDiff
