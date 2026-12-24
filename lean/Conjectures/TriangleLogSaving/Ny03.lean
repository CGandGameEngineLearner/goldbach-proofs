import Mathlib
import Conjectures.Cuts.Refutea150738d8e32fca60c92b58a.Base

/- SPDX-License-Identifier: Apache-2.0
   NY03 construction and verification by wswaq. Based on dududuguo's
   KT05 counterexample, Conjectures.Cuts.Refutea150738d8e32fca60c92b58a.Base
   in goldbach-proofs, including the labels, owners and unchanged incidences.
   KT05 in turn credits xc01 (KT04) and the JD05, JR06 and JE01 authors.
   Here three pairs of child rows are repartitioned, 94/95, 138/140, 175/176.
   The separation test, its certificates and the positive collision are new.
-/
open Finset
open scoped Classical
noncomputable section
namespace WNy03

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def D := range 171
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def I := range 179
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def P := range 28
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def K := Ico 28 179
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def owners : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,22,0,1,19,12,4,6,23,16,19,18,3,8,26,12,13,23,7,16,5,15,2,25,7,14,6,25,10,21,9,16,16,21,12,19,18,22,8,15,2,26,12,26,14,24,18,20,5,18,4,13,0,0,0,1,1,1,2,2,2,2,3,3,3,4,4,4,4,4,5,5,5,5,5,6,6,7,7,7,7,8,8,8,9,9,9,10,10,10,10,11,11,11,11,12,12,12,12,13,13,13,13,14,14,14,15,15,16,16,17,17,17,17,17,18,18,18,18,19,19,20,20,20,20,20,20,21,21,21,21,21,22,22,22,22,23,23,23,24,24,25,25,25,26,26,26,27,27,27,27,27]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def owner (i : ℕ) := owners.getD i 0
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def rows : List (List ℕ) := [[0,2,3,20,74,75,76,77,78,79,80],[1,2,3,12,55,74,75,81,82,83,84],[29,30,44,48,49,56,57,73,85,86,87,88,89,90,91,92,93,94],[10,11,13,14,15,38,51,52,95,96,97,98,99,100,101],[5,6,7,18,19,21,22,28,45,46,62,70,71,72,102,103,104,105,106,107,108,109,110,111,112,113],[4,26,27,34,37,58,68,69,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129],[8,9,35,36,43,47,130,131,132,133,134,135,136],[23,24,31,32,33,63,64,65,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152],[16,17,25,50,53,54,60,61,153,154,155,156,157,158,159,160,161],[39,40,41,42,59,66,67,162,163,164,165,166,167,168,169,170],[5,38,39,76,77,78,85,86,130,137,138,139,140,153,154,155],[8,57,58,61,64,72,81,95,114,137,138,141,153,154,162,163,164],[0,4,6,7,17,18,19,30,31,47,48,59,60,87,88,89,96,97,98,102,103,142,143,156,157],[13,20,21,33,40,54,69,71,73,90,91,92,104,105,106,107,115,116,117,131,132,144,145,158,159],[32,34,35,62,63,67,79,80,118,119,160,165],[26,28,29,53,55,82,120,121,146,147,161],[1,9,10,11,23,25,27,41,43,44,45,99,108,122,133,148,149,166],[16,22,24,42,49,52,83,84,93,94,100,101,109,110,111,123,124,125,126,134,150,151,152,167,168,169],[12,14,15,36,37,46,50,51,56,65,66,68,70,112,113,127,128,129,135,136,170],[4,5,12,13,23,47,49,100,101,102,156],[9,14,15,48,51,65,67,76,79,85,86,104,105,112,113,115,116,120,123,124,155,160,161,167,170],[17,27,28,36,38,40,44,46,63,66,69,70,77,78,80,117,118,135,136,146,147,148,165],[0,1,21,26,39,50,52,83,84,90,106,107,109,130,134,139,140],[8,10,11,20,22,24,25,54,55,60,68,87,96,110,144,145,166,168],[30,41,62,64,88,119,127,150,151,158,159],[29,31,35,37,57,71,81,97,98,125,126,133,142,149,152,162],[2,3,16,18,19,32,45,56,58,59,61,72,73,82,91,99,114,121,131,157],[6,7,33,34,42,43,53,74,75,89,92,93,94,95,103,108,111,122,128,129,132,141,143,163,164,169],[0,1],[0,2],[1,3],[4,5],[4,6],[5,7],[8,9],[8,10],[9,11],[12,13],[12,14],[13,15],[16,17],[16,18],[17,19],[20,21],[20,22],[23,24],[23,25],[26,27],[26,28],[29,30],[29,31],[32,33],[32,34],[35,36],[35,37],[38,39],[38,40],[41,42],[41,43],[44,45],[44,46],[47,48],[47,49],[50,51],[50,52],[53,54],[53,55],[56,57],[56,58],[59,60],[59,61],[62,63],[62,64],[65,66],[65,67],[68,69],[68,70],[71,72],[71,73],[3,76,80],[74,77,79],[75,78],[2,55,81,83],[74,82],[75,84],[48,90,93],[49,88,92],[73,85,89],[86,87,91,94],[10,51,98,100],[11,95,97,101],[14,52,96,99],[6,70,105,109],[18,28,104,108],[19,21,110,112],[22,46,103,106],[45,102,107,111,113],[34,117,120,126,127],[37,116,122],[58,115,125],[114,119,124,128],[118,121,123,129],[43,130,131,136],[132,133,134,135],[31,138,144,148,150],[63,139,141,142,151],[64,140,145,146,149],[137,143,147,152],[25,153,157,158,160],[60,154,159,161],[61,155,156],[39,66,164,167],[40,67,163,168],[162,165,166,169,170],[76,138],[77,130,137,155],[78,86,139,153],[85,140,154],[57,61,95,138],[58,141,154,162],[64,81,114,153,164],[72,137,163],[7,30,98,157],[18,87,97,143],[31,89,96,102],[88,103,142,156],[33,69,105,158],[40,92,106,115,145],[54,90,104,117,131],[91,107,116,132,144,159],[67,80,119],[79,118],[160,165],[82,120,147],[121,146,161],[10,27,108,149],[99,122,133,148,166],[22,83,100,125,169],[24,52,93,126],[42,49,84,110,123,152],[111,134,150,167],[94,101,109,124,151,168],[15,129,136],[36,113,128],[37,112,135],[46,127,170],[100,156],[101,102],[14,86,104,123,160],[15,124,161],[48,76,112],[51,79,85,116,167],[105,120,155,170],[113,115],[27,63,78,136],[28,36,69,77,148],[66,80,117],[70,147,165],[118,135,146],[21,134,139],[39,90,109],[83,107,140],[84,106,130],[11,55,60,110,145],[24,54,87,166],[25,96,144,168],[30,127,151,159],[88,119,150,158],[57,125,142],[81,98,133,152],[97,126,149,162],[2,45,114,131],[3,72,91,121,157],[19,73,82,99],[6,33,43,93,95],[7,128,169],[34,42,89,108,132,141],[74,92,111,129,143,163],[75,94,103,122,164]]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def cols : List (List ℕ) := [[0,12,22,28,29],[1,16,22,28,30],[0,1,26,29,82,171],[0,1,26,30,79,172],[5,12,19,31,32],[4,10,19,31,33],[4,12,27,32,92,174],[4,12,27,33,122,175],[6,11,23,34,35],[6,16,20,34,36],[3,16,23,35,89,135],[3,16,23,36,90,163],[1,18,19,37,38],[3,13,19,37,39],[3,18,20,38,91,148],[3,18,20,39,142,149],[8,17,26,40,41],[8,12,21,40,42],[4,12,26,41,93,123],[4,12,26,42,94,173],[0,13,23,43,44],[4,13,22,43,94,159],[4,17,23,44,95,137],[7,16,19,45,46],[7,17,23,45,138,164],[8,16,23,46,108,165],[5,15,22,47,48],[5,16,21,47,135,154],[4,15,21,48,93,155],[2,15,25,49,50],[2,12,24,49,122,166],[7,12,25,50,104,124],[7,14,26,51,52],[7,13,27,51,126,174],[5,14,27,52,97,176],[6,14,25,53,54],[6,18,21,53,143,155],[5,18,25,54,98,144],[3,10,21,55,56],[9,10,22,55,111,160],[9,13,21,56,112,127],[9,16,24,57,58],[9,17,27,57,139,176],[6,16,27,58,102,174],[2,16,21,59,60],[4,16,26,59,96,171],[4,18,21,60,95,145],[6,12,19,61,62],[2,12,20,61,85,150],[2,17,19,62,86,139],[8,18,22,63,64],[3,18,20,63,89,151],[3,17,22,64,91,138],[8,15,27,65,66],[8,13,23,65,128,164],[1,15,23,66,82,163],[2,18,26,67,68],[2,11,25,67,118,168],[5,11,26,68,99,119],[9,12,26,69,70],[8,12,23,69,109,163],[8,11,26,70,110,118],[4,14,24,71,72],[7,14,21,71,105,154],[7,11,24,72,106,120],[7,18,20,73,74],[9,18,21,73,111,156],[9,14,20,74,112,130],[5,18,23,75,76],[5,13,21,75,126,155],[4,18,21,76,92,157],[4,13,25,77,78],[4,11,26,77,121,172],[2,13,26,78,87,173],[0,1,27,80,83,177],[0,1,27,81,84,178],[0,10,20,79,114,150],[0,10,21,80,115,155],[0,10,21,81,116,154],[0,14,20,80,131,151],[0,14,21,79,130,156],[1,11,25,82,120,169],[1,15,26,83,133,173],[1,17,22,82,137,161],[1,17,22,84,139,162],[2,10,20,87,117,151],[2,10,20,88,116,148],[2,12,23,88,123,164],[2,12,24,86,125,167],[2,12,27,87,124,176],[2,13,22,85,128,160],[2,13,26,88,129,172],[2,13,27,86,127,177],[2,17,27,85,138,174],[2,17,27,88,141,178],[3,11,27,90,118,174],[3,12,23,91,124,165],[3,12,25,90,123,170],[3,12,25,89,122,169],[3,16,26,91,136,173],[3,17,19,89,137,146],[3,17,19,90,141,147],[4,12,19,96,124,147],[4,12,27,95,125,178],[4,13,20,93,128,148],[4,13,20,92,126,152],[4,13,22,95,127,162],[4,13,22,96,129,161],[4,16,27,93,135,176],[4,17,22,92,141,160],[4,17,23,94,139,163],[4,17,27,96,140,177],[4,18,20,94,144,150],[4,18,20,96,143,153],[5,11,26,100,120,171],[5,13,20,99,127,153],[5,13,20,98,129,151],[5,13,21,97,128,156],[5,14,21,101,131,158],[5,14,24,100,130,167],[5,15,20,97,133,152],[5,15,26,101,134,172],[5,16,27,98,136,178],[5,17,20,101,139,148],[5,17,20,100,141,149],[5,17,25,99,137,168],[5,17,25,97,138,170],[5,18,24,97,145,166],[5,18,27,100,143,175],[5,18,27,101,142,177],[6,10,22,102,115,162],[6,13,26,102,128,171],[6,13,27,103,129,176],[6,16,25,103,136,169],[6,17,22,103,140,159],[6,18,21,103,144,158],[6,18,21,102,142,154],[7,10,11,107,115,121],[7,10,11,104,114,118],[7,10,22,105,116,159],[7,10,22,106,117,161],[7,11,27,105,119,176],[7,12,25,105,125,168],[7,12,27,107,123,177],[7,13,23,104,129,165],[7,13,23,106,127,163],[7,15,21,106,134,158],[7,15,21,107,133,157],[7,16,21,104,136,155],[7,16,25,106,135,170],[7,17,24,104,140,167],[7,17,24,105,141,166],[7,17,25,107,139,169],[8,10,11,108,116,120],[8,10,11,109,117,119],[8,10,20,110,115,152],[8,12,19,110,125,146],[8,12,26,108,122,172],[8,13,24,108,126,167],[8,13,24,109,129,166],[8,14,20,108,132,148],[8,15,20,109,134,149],[9,11,25,113,119,170],[9,11,27,112,121,177],[9,11,27,111,120,178],[9,14,21,113,132,157],[9,16,23,113,136,164],[9,17,20,111,140,151],[9,17,23,112,141,165],[9,17,27,113,137,175],[9,18,20,113,145,152]]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def row (i : ℕ) := rows.getD i []
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def col (x : ℕ) := cols.getD x []
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def r (i : ℕ) := (row i).toFinset
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def pts (x : ℕ) := (col x).toFinset
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def gap (p : ℕ) := r p \ (K.filter fun i => owner i = p).biUnion r
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def S (x : ℕ) := (P.filter fun p => (gap p).card = 1 ∧ x ∉ r p).biUnion gap
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def E (x : ℕ) := K.filter fun i => x ∉ r i ∧ ¬Disjoint (r i) (S x)
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def H := I.image r
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def lin (U : Finset ℕ) (w : ℕ → ℝ) := ∑ x ∈ D, if x ∈ U then -w x else w x

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def place (l : List ℕ) (u s : ℕ) : ℕ :=
  l.foldr (fun i a => (u <<< (s*i)) ||| a) 0
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def bars : ℕ := place (List.range 171) 1 171
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def flags (i : ℕ) :=
  place (row i) ((2^171)-1) 171 ^^^ place (row i) bars 1

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def pos (x y : ℕ) := 171*x + y

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def act (x y : ℕ) :=
  (col x).filter (fun i => !(col y).contains i) ++
  (col y).filter (fun i => !(col x).contains i)

/- Bits of the first mask survive every test. Bits of the second
    survive all but at most one test. -/
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def cover : List ℕ → ℕ × ℕ
  | [] => ((2^29241)-1,(2^29241)-1)
  | i :: t => let h := cover t
              (h.1 &&& flags i, h.1 ||| (h.2 &&& flags i))

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def check (x y : ℕ) : Bool :=
  decide (y ≤ x) || ((cover (act x y)).2 ==
    ((1 <<< pos x y) ||| (1 <<< pos y x)))
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def sweep (x : ℕ) : Bool := (List.range 171).all (check x)


set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma labels : A ∈ D.powersetCard 80 ∧ B ∈ D.powersetCard 80 ∧ A ≠ B ∧
    (D \ (A ∪ B)).card = 74 := by
  simp only [mem_powersetCard]; decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma rowSub : ∀ i ∈ I, r i ⊆ D := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma indexOK : ∀ x ∈ D, I.filter (fun i => x ∈ r i) = pts x := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def num (s : Finset ℕ) : ℕ := ∑ x ∈ s, 2^x
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma distinct : (I.image (num ∘ r)).card = I.card := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma unique : H.card = 179 := by
  have hin : Set.InjOn r (I : Set ℕ) := fun _ h _ g e =>
    injOn_of_card_image_eq distinct h g (congrArg num e)
  exact (card_image_of_injOn hin).trans (card_range _)
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma degrees : ∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3 := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma bounds : ∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧
    1 ≤ (gap p).card ∧ (gap p).card ≤ 2 := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma children : ∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧
    2 ≤ (r i).card ∧ (r i).card ≤ 7 := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma siblings : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j) :=
  by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma edge : ∀ i ∈ K, ¬Disjoint (r i) (P.biUnion gap) → (r i).card = 2 :=
  by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma codes : ∀ i ∈ I, Even (r i ∩ A).card ∧ Even (r i ∩ B).card := by
  simp only [Nat.even_iff]
  decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma size1 : ∀ p ∈ P, (gap p).card = 1 := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma apart : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap p) (gap q) := by decide +kernel


/- Each child meeting the gap set either joins two gaps or has its own
   distinct outside point. At least one endpoint of the five double edges
   is outside S x.  If all five edges meet S x this gives an extra point. -/
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def exceptions : Finset ℕ := {28,31,34,37,40}
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def mate (i : ℕ) := ([180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,2,3,211,6,7,214,10,11,217,14,15,220,18,19,21,22,24,25,27,28,30,31,33,34,36,37,39,40,42,43,45,46,48,49,51,52,54,55,57,58,60,61,63,64,66,67,69,70,72,73,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358] : List ℕ).getD i 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma mate_count : (K.image mate).card = K.card := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma mate_spec : ∀ i ∈ K, i ∉ exceptions → ¬Disjoint (r i) (P.biUnion gap) →
    mate i ∈ r i ∧ mate i ∉ P.biUnion gap := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma exc_size : exceptions.card = 5 := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma exc_sub : exceptions.biUnion r ⊆ P.biUnion gap := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma charge : ∀ x ∈ D \ P.biUnion gap, ∃ y ∈ exceptions.biUnion r, y ∉ S x :=
  by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma law : ∀ x ∈ D \ P.biUnion gap, (E x).card ≤
    ((E x).biUnion r \ S x).card + (179-175) := by
  intro x hx
  have hS : S x ⊆ P.biUnion gap := by
    intro y hy
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨p,(mem_filter.mp hp).1,h⟩
  have h (i) (hi : i ∈ E x) : i ∈ K ∧ ¬Disjoint (r i) (P.biUnion gap) := by
    obtain ⟨hk,_,hd⟩ := mem_filter.mp hi
    exact ⟨hk,fun hh => hd (Disjoint.mono_right hS hh)⟩
  let M := E x \ exceptions
  let T := (E x).biUnion r \ S x
  have inj : Set.InjOn mate (M : Set ℕ) := by
    intro i hi j hj he
    exact injOn_of_card_image_eq mate_count (h i (mem_sdiff.mp hi).1).1
      (h j (mem_sdiff.mp hj).1).1 he
  have mm : ∀ z ∈ M.image mate, z ∈ T ∧ z ∉ P.biUnion gap := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨he,hn⟩ := mem_sdiff.mp hi
    obtain ⟨ha,hb⟩ := mate_spec i (h i he).1 hn (h i he).2
    exact ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,he,ha⟩,fun e => hb (hS e)⟩,hb⟩
  have sub : M.image mate ⊆ T := fun z hz => (mm z hz).1
  have hh : M.card + (E x ∩ exceptions).card = (E x).card :=
    card_sdiff_add_card_inter _ _
  have hi : (E x ∩ exceptions).card ≤ 5 :=
    (card_le_card inter_subset_right).trans exc_size.le
  have eq := card_image_of_injOn inj
  change (E x).card ≤ T.card + 4
  by_cases hc : (E x ∩ exceptions).card ≤ 4
  · have he := card_le_card sub
    omega
  · have hd : E x ∩ exceptions = exceptions :=
      eq_of_subset_of_card_le inter_subset_right (by rw [exc_size]; omega)
    obtain ⟨y,hy,hn⟩ := charge x hx
    obtain ⟨i,hi',hy'⟩ := mem_biUnion.mp hy
    have he : i ∈ E x := inter_eq_right.mp hd hi'
    have hyT : y ∈ T := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,he,hy'⟩,hn⟩
    have lt := card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨y,hyT,fun g => (mm y g).2 (exc_sub hy)⟩)
    omega

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma place_spec (l : List ℕ) (u s k : ℕ) :
    (place l u s).testBit k = true ↔
    ∃ a ∈ l, s*a ≤ k ∧ u.testBit (k-s*a) = true := by
  induction l with
  | nil => simp [place]
  | cons a l ih =>
    change ((u <<< (s*a)) ||| place l u s).testBit k = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq]
    simp

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma xy_unique {x y z w : ℕ} (hy : y ∈ D) (hw : w ∈ D)
    (h : pos x y = pos z w) : x = z ∧ y = w := by
  unfold pos at h
  have := mem_range.mp hy
  have := mem_range.mp hw
  omega

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma bars_spec (k : ℕ) :
    bars.testBit k = true ↔ ∃ a ∈ D, k = 171 * a := by
  have h (i : ℕ) : (1:ℕ).testBit i = true ↔ 0 = i := by
    rw [show (1:ℕ) = 2^0 from rfl, Nat.testBit_two_pow,decide_eq_true_eq]
  unfold bars
  rw [place_spec]
  simp_rw [h]
  simp only [D,List.mem_range,mem_range]
  constructor
  · rintro ⟨a,ha,hl,he⟩
    exact ⟨a,ha,by omega⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,ha,le_rfl,by omega⟩

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def sep (U : Finset ℕ) (x y : ℕ) := (x ∈ U ↔ y ∉ U)

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma flags_spec {x y i : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hi : r i ⊆ D) :
    (flags i).testBit (pos x y) = true ↔ sep (r i) x y := by
  have hh := mem_range.mp hy
  have ha : (place (row i) ((2^171)-1) 171).testBit (pos x y) = true ↔ x ∈ r i := by
    rw [place_spec]
    simp only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq,r,List.mem_toFinset,pos]
    constructor
    · rintro ⟨a,ha,h₁,h₂⟩
      rwa [show x = a by omega]
    · exact fun h => ⟨x,h,by omega,by omega⟩
  have hb : (place (row i) bars 1).testBit (pos x y) = true ↔ y ∈ r i := by
    rw [place_spec]
    simp only [one_mul,bars_spec,r,List.mem_toFinset]
    constructor
    · rintro ⟨a,ha,hk,b,hb,he⟩
      have hd : a ∈ D := hi (List.mem_toFinset.mpr ha)
      have he' : pos x y = pos b a := by unfold pos at *; omega
      rw [(xy_unique hy hd he').2]
      exact ha
    · intro h
      refine ⟨y,h,?_,x,hx,?_⟩ <;> unfold pos <;> omega
  rw [flags, Nat.testBit_xor]
  unfold sep
  have iff (a b : Bool) : (a ^^ b) = true ↔ (a = true ↔ ¬ b = true) := by
    cases a <;> cases b <;> decide
  rw [iff,ha,hb]


set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma exists_hit (l : List ℕ) (k : ℕ) (h : (cover l).1.testBit k ≠ true)
    (hk : k < 29241) : ∃ i ∈ l, (flags i).testBit k ≠ true := by
  induction l with
  | nil => simp [cover,Nat.testBit_two_pow_sub_one,hk] at h
  | cons i l ih =>
    rw [cover] at h
    change ((cover l).1 &&& flags i).testBit k ≠ true at h
    by_cases ha : (flags i).testBit k = true
    · obtain ⟨j,hj,hj'⟩ := ih (fun hh => h (by rw [Nat.testBit_and,ha,hh]; rfl))
      exact ⟨j,List.mem_cons_of_mem _ hj,hj'⟩
    · exact ⟨i,List.mem_cons_self,ha⟩

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma two_hits (l : List ℕ) (k : ℕ) (h : (cover l).2.testBit k ≠ true)
    (hk : k < 29241) (hn : l.Nodup) :
    ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ (flags i).testBit k ≠ true ∧
      (flags j).testBit k ≠ true := by
  induction l with
  | nil => simp [cover,Nat.testBit_two_pow_sub_one,hk] at h
  | cons i l ih =>
    have ht := List.nodup_cons.mp hn
    change ((cover l).1 ||| ((cover l).2 &&& flags i)).testBit k ≠ true at h
    rw [ne_eq,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at h
    by_cases hi : (flags i).testBit k = true
    · obtain ⟨a,ha,b,hb,hab,ua,ub⟩ := ih (fun hu => h (.inr ⟨hu,hi⟩)) ht.2
      exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,hab,ua,ub⟩
    · obtain ⟨j,hj,hj'⟩ := exists_hit l k (fun hh => h (.inl hh)) hk
      exact ⟨i,List.mem_cons_self,j,List.mem_cons_of_mem _ hj,
        fun e => ht.1 (e.symm ▸ hj),hi,hj'⟩

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma checked {x y z w : ℕ} (xy : x < y)
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (ne : ¬(x=z ∧ y=w)) (ne' : ¬(y=z ∧ x=w))
    (hc : check x y = true) (hn : (act x y).Nodup) :
    ∃ i ∈ act x y, ∃ j ∈ act x y, i ≠ j ∧ (flags i).testBit (pos z w) ≠ true ∧
      (flags j).testBit (pos z w) ≠ true := by
  have hp : pos z w < 29241 := by
    unfold pos
    have ha := mem_range.mp hz
    have hb := mem_range.mp hw
    omega
  apply two_hits _ _ _ hp hn
  have he : (cover (act x y)).2 = ((1 <<< pos x y) ||| (1 <<< pos y x)) := by
    simpa [check,not_le.mpr xy] using hc
  rw [ne_eq,he,Nat.testBit_or,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,
    Nat.testBit_two_pow,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  rintro (h|h)
  · exact ne (xy_unique hy hw h)
  · exact ne' (xy_unique hx hw h)

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part0 : ([0,1,2,3,4,5,6,7] : List ℕ).all sweep = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part1 : ([8,9,10,11,12,13,14,15] : List ℕ).all sweep = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part2 : ([16,17,18,19,20,21,22,23] : List ℕ).all sweep = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part3 : ([24,25,26,27,28,29,30,31] : List ℕ).all sweep = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part4 : ([32,33,34,35,36,37,38,39] : List ℕ).all sweep = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part5 : ([40,41,42,43,44,45,46,47] : List ℕ).all sweep = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part6 : ([48,49,50,51,52,53,54,55] : List ℕ).all sweep = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part7 : ([56,57,58,59,60,61,62,63] : List ℕ).all sweep = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part8 : ([64,65,66,67,68,69,70,71] : List ℕ).all sweep = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part9 : ([72,73,74,75,76,77,78,79] : List ℕ).all sweep = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part10 : ([80,81,82,83,84,85,86,87,88,89,90,91] : List ℕ).all sweep = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part11 : ([92,93,94,95,96,97,98,99,100,101,102,103] : List ℕ).all sweep = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part12 : ([104,105,106,107,108,109,110,111,112,113,114,115] : List ℕ).all sweep = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part13 : ([116,117,118,119,120,121,122,123,124,125,126,127] : List ℕ).all sweep = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part14 : ([128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151] : List ℕ).all sweep = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma part15 : ([152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170] : List ℕ).all sweep = true := by decide +kernel


set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma pass : ∀ x ∈ D, sweep x = true := by
  suffices h : ([0,1,2,3,4,5,6,7] ++
    [8,9,10,11,12,13,14,15] ++
    [16,17,18,19,20,21,22,23] ++
    [24,25,26,27,28,29,30,31] ++
    [32,33,34,35,36,37,38,39] ++
    [40,41,42,43,44,45,46,47] ++
    [48,49,50,51,52,53,54,55] ++
    [56,57,58,59,60,61,62,63] ++
    [64,65,66,67,68,69,70,71] ++
    [72,73,74,75,76,77,78,79] ++
    [80,81,82,83,84,85,86,87,88,89,90,91] ++
    [92,93,94,95,96,97,98,99,100,101,102,103] ++
    [104,105,106,107,108,109,110,111,112,113,114,115] ++
    [116,117,118,119,120,121,122,123,124,125,126,127] ++
    [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151] ++
    [152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170] : List ℕ).all sweep = true by
    intro x hx
    refine List.all_eq_true.mp h x ?_
    have h : ([0,1,2,3,4,5,6,7] ++
      [8,9,10,11,12,13,14,15] ++
      [16,17,18,19,20,21,22,23] ++
      [24,25,26,27,28,29,30,31] ++
      [32,33,34,35,36,37,38,39] ++
      [40,41,42,43,44,45,46,47] ++
      [48,49,50,51,52,53,54,55] ++
      [56,57,58,59,60,61,62,63] ++
      [64,65,66,67,68,69,70,71] ++
      [72,73,74,75,76,77,78,79] ++
      [80,81,82,83,84,85,86,87,88,89,90,91] ++
      [92,93,94,95,96,97,98,99,100,101,102,103] ++
      [104,105,106,107,108,109,110,111,112,113,114,115] ++
      [116,117,118,119,120,121,122,123,124,125,126,127] ++
      [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151] ++
      [152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170] : List ℕ) = List.range 171 := by decide +kernel
    rw [h, List.mem_range]
    exact mem_range.mp hx
  simp only [List.all_append,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨part0,part1⟩,part2⟩,part3⟩,part4⟩,part5⟩,part6⟩,part7⟩,part8⟩,part9⟩,part10⟩,part11⟩,part12⟩,part13⟩,part14⟩,part15⟩


set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma nodupCol : ∀ x ∈ D, (col x).Nodup := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma actNodup {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) : (act x y).Nodup := by
  refine List.nodup_append.mpr ⟨(nodupCol x hx).filter _,(nodupCol y hy).filter _,?_⟩
  simp only [List.mem_filter, Bool.not_eq_true', ←Bool.not_eq_true,List.contains_iff_mem]
  rintro i ⟨hi,h⟩ j ⟨hj,_⟩ e
  exact h (e.symm ▸ hj)


set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma bridge3 (a b c : Prop) (hab : a ↔ ¬ b) (hbc : ¬ (b ↔ ¬ c)) :
    a ↔ ¬ c := by tauto

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma act_mem {x y i : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hi : i ∈ act x y) :
    i ∈ I ∧ sep (r i) x y := by
  have mem {a : ℕ} (ha : a ∈ D) : i ∈ col a ↔ i ∈ I ∧ a ∈ r i := by
    rw [← List.mem_toFinset, ← show I.filter (fun j => a ∈ r j) = (col a).toFinset from
      indexOK a ha,mem_filter]
  simp only [act,List.mem_append,List.mem_filter,Bool.not_eq_true',←Bool.not_eq_true,
    List.contains_iff_mem,mem hx,mem hy] at hi
  unfold sep
  tauto

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sep_symm (U : Finset ℕ) (x y : ℕ) : sep U x y ↔ sep U y x := by
  unfold sep; tauto

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma ordered {x y z w : ℕ} (xy : x < y)
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (ne : ¬(x=z ∧ y=w)) (ne' : ¬(y=z ∧ x=w)) :
    2 ≤ (H.filter fun U => sep U x y ∧ ¬sep U z w).card := by
  have hc := List.all_eq_true.mp (pass x hx) y (List.mem_range.mpr (mem_range.mp hy))
  obtain ⟨i,hi,j,hj,hne,gi,gj⟩ := checked xy hx hy hz hw ne ne' hc (actNodup hx hy)
  have aux (k : ℕ) (h : k ∈ act x y) (g : (flags k).testBit (pos z w) ≠ true) :
      r k ∈ H.filter fun U => sep U x y ∧ ¬sep U z w := by
    obtain ⟨hk,hh⟩ := act_mem hx hy h
    exact mem_filter.mpr ⟨mem_image_of_mem r hk,hh,fun hs =>
      g ((flags_spec hz hw (rowSub k hk)).mpr hs)⟩
  have inj : Set.InjOn r (I : Set ℕ) := injOn_of_card_image_eq (unique.trans (card_range _).symm)
  exact one_lt_card.mpr ⟨_,aux i hi gi,_,aux j hj gj,
    fun e => hne (inj (act_mem hx hy hi).1 (act_mem hx hy hj).1 e)⟩

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma two_sep {x y z w : ℕ} (xy : x ≠ y)
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (ne : ¬(x=z ∧ y=w)) (ne' : ¬(y=z ∧ x=w)) :
    2 ≤ (H.filter fun U => sep U x y ∧ ¬sep U z w).card := by
  rcases lt_or_gt_of_ne xy with h|h
  · exact ordered h hx hy hz hw ne ne'
  suffices he : (H.filter fun U => sep U x y ∧ ¬sep U z w) =
      H.filter fun U => sep U y x ∧ ¬sep U z w by
    exact he.symm ▸ ordered h hy hx hz hw ne' ne
  exact filter_congr fun U _ => and_congr_left' (sep_symm _ _ _)

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma three_sep {x y z : ℕ} (xy : x ≠ y) (xz : x ≠ z)
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) :
    2 ≤ (H.filter fun U => sep U x y ∧ sep U x z).card := by
  have bound := two_sep xy hx hy hy hz (fun h => xy h.1) (fun h => xz h.2)
  refine bound.trans (card_le_card ?_)
  intro U h
  obtain ⟨hu,ha,hb⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hu,ha,?_⟩
  exact bridge3 (x ∈ U) (y ∈ U) (z ∈ U) ha hb


set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def key (i : ℕ) : ℤ := ([20216,117847,313416,138788,189000,-449851,289676,336760,-212472,21840,297593,-229548,772478,434119,48,363612,235106,279472,252244,175680,164772,127432,364572,99432,228408,283260,128260,240056,-706562,30360,470101,389259,-406502,-570468,-35964,357468,-172526,-236079,171372,-31444,437720,-151916,-644094,-42151,-30552,-333244,66762,811611,-608880,-409108,-70116,-382880,398876,-100472,8552,-295349,212600,298728,-303018,-19010,-175880,-625982,-130788,70800,5920,419596,-329728,-243108,30252,-572974,131460,225396,-161788,-265012,-7700,367019,212220,-11608,-413707,-219224,173096,74960,80777,3441,41593,-217208,-36796,-132488,-221168,-145636,31140,-172560,-314424,260108,-116044,92012,-155896,531047,469355,459611,479135,680143,18788,-106248,-368032,-169432,-142232,-77772,176024,245476,363192,12860,81212,-109092,144119,-287065,3,-162325,300172,542340,449464,441096,-347090,-716866,-473286,-798874,-147447,-396139,-493383,-137427,220892,122836,426244,-283560,-204964,-204094,6,-148300,-135128,-119920,2024,-117104,-167936,-237608,-82496,-3744,181060,-26912,-73552,124640,73588,96,155044,268552,-39140,149792,331700,14592,456,-348432,79548,-213304,-202500,149124,233772,116212,-77040,2432,56872,-220736,-27736,103604,-36136,151464,456,197088,-239112,-73592,-13608] : List ℤ).getD i 0
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def masks : List (List ℤ) := [[4599,19367,66726,28800,41103,-81900,66231,70407,-34038,13131,62532,-37413,153405,81368,0,70758,47394,59355,53847,39015,37269,31410,74709,23931,48015,66960,30780,50616,-134604,6768,98011,71928,-77571,-109701,-14805,66933,-31212,-39041,31689,-5265,81495,-32715,-127395,-917,-4104,-66456,14517,158319,-117009,-77463,-22104,-76662,80352,-25992,-2322,-58374,40509,53712,-57375,-4338,-36315,-126702,-27072,7911,2448,78318,-60777,-49356,2880,-113607,21168,47673,-31914,-53010,-3636,67806,41193,-8001,-76553,-42480,38349,17451,23635,6832,14356,-42921,-7785,-26883,-46458,-22950,8001,-31536,-62676,51570,-22113,16749,-29790,102384,90279,89190,90270,130707,-1989,-24624,-71379,-33498,-27630,-15399,30384,47223,69507,-3357,9621,-26118,25857,-59058,0,-34767,54873,101340,83412,83808,-70254,-139266,-92412,-155484,-20852,-71162,-91241,-22139,48492,24660,86454,-52299,-40068,-39231,0,-31815,-28899,-25362,-1521,-23850,-33507,-47664,-21987,-1917,32472,-6444,-15192,23733,17100,0,28665,50112,-11115,27045,62856,0,0,-69273,16236,-40374,-37548,27963,46539,22689,-15552,0,3087,-51084,-13023,19728,-5400,29439,0,39708,-46575,-14886,-1512],[-4599,-19367,-66726,-28800,-41103,81900,-66231,-70407,34038,-13131,-62532,37413,-153405,-81368,0,-70758,-47394,-59355,-53847,-39015,-37269,-31410,-74709,-23931,-48015,-66960,-30780,-50616,134604,-6768,-98011,-71928,77571,109701,14805,-66933,31212,39041,-31689,5265,-81495,32715,127395,917,4104,66456,-14517,-158319,117009,77463,22104,76662,-80352,25992,2322,58374,-40509,-53712,57375,4338,36315,126702,27072,-7911,-2448,-78318,60777,49356,-2880,113607,-21168,-47673,31914,53010,3636,-67806,-41193,8001,76553,42480,-38349,-17451,-23635,-6832,-14356,42921,7785,26883,46458,22950,-8001,31536,62676,-51570,22455,-16407,29790,-102384,-90279,-89190,-90270,-130707,1989,24624,71379,33498,27630,15399,-30384,-47223,-69507,3357,-9621,26118,-25857,59058,0,34767,-54873,-101340,-83412,-83808,70254,139266,92412,155484,20852,71162,91241,22139,-48492,-24660,-86454,52299,40068,39231,0,31815,28899,25362,1521,23850,33507,47664,21987,1917,-32472,6444,15192,-23733,-17100,0,-28665,-50112,11115,-27045,-62856,0,0,69273,-16236,40374,37548,-27963,-46539,-22689,15552,0,-3087,51084,13023,-19728,5400,-29439,0,-39708,46575,14886,1512],[5121,19915,66024,30132,41499,-80280,64665,70857,-32238,11439,61704,-37089,152199,80926,0,71118,46782,57807,52659,38403,36675,30582,74205,22995,47007,64944,30438,50274,-133308,5778,96401,71190,-77517,-108801,-12789,66213,-31338,-38815,31833,-6651,80163,-32175,-126711,-1627,-3420,-66744,14697,155169,-116217,-76779,-21312,-77148,79848,-24282,-1332,-58086,39663,55242,-56475,-4392,-35001,-124398,-26874,8487,882,76266,-61425,-47250,2124,-112293,22212,46665,-31176,-51642,-4554,66906,41715,-7335,-76039,-42102,37557,16677,23303,6266,13790,-42921,-7227,-26181,-45288,-23958,7335,-32184,-62460,50238,-22257,15813,-29772,100782,89001,88200,89082,129051,-1251,-22914,-71001,-34020,-28008,-15993,29214,45243,67329,-1251,12249,-23490,26181,-57744,0,-34227,53343,100602,82404,82260,-69840,-138204,-91692,-154008,-20914,-70864,-90223,-22327,48186,24642,85464,-52569,-40554,-38169,0,-30699,-26847,-24138,-675,-23040,-32571,-46404,-20997,-1557,32310,-6642,-15120,23751,16416,0,28269,49338,-10089,26775,62208,0,0,-68751,15984,-40536,-37584,28089,46269,22545,-14616,0,4023,-49482,-12411,19440,-5778,28827,0,38664,-46629,-15138,-1782],[-5121,-19915,-66024,-30132,-41499,80280,-64665,-70857,32238,-11439,-61704,37089,-152199,-80926,0,-71118,-46782,-57807,-52659,-38403,-36675,-30582,-74205,-22995,-47007,-64944,-30438,-50274,133308,-5778,-96401,-71190,77517,108801,12789,-66213,31338,38815,-31833,6651,-80163,32175,126711,1627,3420,66744,-14697,-155169,116217,76779,21312,77148,-79848,24282,1332,58086,-39663,-55242,56475,4392,35001,124398,26874,-8487,-882,-76266,61425,47250,-2124,112293,-22212,-46665,31176,51642,4554,-66906,-41715,7335,76039,42102,-37557,-16677,-23303,-6266,-13790,42921,7227,26181,45288,23958,-7335,32184,62460,-50238,22257,-15813,29772,-100782,-89001,-88200,-89082,-129051,1251,22914,71001,34020,28008,15993,-29214,-45243,-67329,1251,-12249,23490,-26181,57744,0,34227,-53343,-100602,-82404,-82260,69840,138204,91692,154008,20914,70864,90223,22327,-48186,-24642,-85464,52569,40554,38169,0,30699,27189,24138,1017,23040,32571,46404,20997,1557,-32310,6642,15120,-23751,-16416,0,-28269,-49338,10089,-26775,-62208,0,0,68751,-15984,40536,37584,-28089,-46269,-22545,14616,0,-4023,49482,12411,-19440,5778,-28827,0,-38664,46629,15138,1782],[4932,20548,66744,29691,41733,-82152,65403,70983,-33786,12087,62676,-37908,154098,82684,0,71766,47664,59022,53667,39114,37350,31212,75042,23499,47997,66069,30951,50958,-135387,6561,97379,72324,-78138,-110601,-13401,67653,-31770,-40312,32229,-5931,81801,-32742,-128079,-1936,-3933,-67194,14679,158391,-117801,-77976,-21357,-77544,80856,-24795,-1431,-58833,40500,55260,-57762,-4284,-36090,-126099,-27270,8532,1791,78147,-61839,-48555,2439,-113895,22005,47484,-31968,-52668,-4086,68193,42039,-7641,-77599,-42687,38115,17028,22751,5840,13535,-43434,-7488,-26730,-46089,-23994,7641,-32256,-63405,51192,-22653,16317,-30321,102618,90531,89667,90774,131337,-1017,-23598,-71757,-33831,-27936,-15660,30186,46809,69120,-2214,11268,-24984,26388,-58833,0,-34794,54864,102249,84078,83988,-70326,-139986,-92790,-156105,-21835,-72505,-92278,-23167,48627,24849,86931,-53055,-40779,-39267,0,-31392,-28044,-24876,-999,-23634,-33417,-47385,-21438,-1593,32805,-6588,-15435,23886,16587,0,28719,50202,-10602,27144,63162,0,0,-69624,16488,-40725,-38025,28521,46980,23004,-15291,0,4032,-50292,-12267,19503,-5877,29196,0,39555,-47034,-15147,-1755],[-4932,-20548,-66744,-29691,-41733,82152,-65403,-70983,33786,-12087,-62676,37908,-154098,-82684,0,-71766,-47664,-59022,-53667,-39114,-37350,-31212,-75042,-23499,-47997,-66069,-30951,-50958,135387,-6561,-97379,-72324,78138,110601,13401,-67653,31770,40312,-32229,5931,-81801,32742,128079,1936,3933,67194,-14679,-158391,117801,77976,21357,77544,-80856,24795,1431,58833,-40500,-55260,57762,4284,36090,126099,27270,-8532,-1791,-78147,61839,48555,-2439,113895,-22005,-47484,31968,52668,4086,-68193,-42039,7641,77599,42687,-38115,-17028,-22751,-5840,-13535,43434,7488,26730,46089,23994,-7641,32256,63405,-51192,22653,-16317,30321,-102618,-90531,-89667,-90774,-131337,1017,23598,71757,33831,27936,15660,-30186,-46809,-69120,2214,-11268,24984,-26388,58833,0,34794,-54864,-102249,-84078,-83988,70326,139986,92790,156105,21835,72505,92278,23167,-48627,-24849,-86931,53055,40779,39267,0,31392,28044,24876,999,23634,33417,47385,21438,1593,-32805,6588,15435,-23886,-16587,0,-28719,-50202,10602,-27144,-63162,0,0,69624,-16488,40725,38025,-28521,-46980,-23004,15291,0,-4032,50292,12267,-19503,5877,-29196,0,-39384,47205,15147,1755]]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def vector (j i : ℕ) : ℤ := (masks.getD j []).getD i 0
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def factor (j : ℕ) : ℤ := ([342,342,342,342,171,171] : List ℤ).getD j 0
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def replaced : List ℕ := [94,95,138,140,175,176]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def prev (j : ℕ) : Finset ℕ := (([[19,22,106,112],[21,46,103,110],[24,93,134],[52,111,126,150,167],[7,42,128,141],[34,89,108,132,169]] : List (List ℕ)).getD j []).toFinset

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def first (x : ℕ) : ℤ := ([10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,14,6,6,10,10,40,10,10,10,8,12,12,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,9,9,10,11,11,7,10,11,10,9,8,11,9,11,9,12,1627,11,9,9,10,10,9,10,11,11,9,11,7,9,13,7,13,11,9,19,11,9,11,11,15,9,9,9,9,7,5,14,9,9,9,13,11,10,7,13,9,17,5,9,10,13,11,15,12,7,11,9,7,9,12,11,11,7,11,7,7,7,9,11,9,11,11,10,11,11,14,7,15,9,7,5,13,9,11] : List ℤ).getD x 0
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def second (x : ℕ) : ℤ := ([10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,6,14,14,10,10,40,10,10,10,12,8,8,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,11,11,10,9,9,13,10,9,10,11,12,9,11,9,11,8,1633,9,11,11,10,10,11,10,9,9,11,9,13,11,7,13,7,9,11,1,9,11,9,9,5,11,11,11,11,13,15,6,11,11,11,7,9,10,13,7,11,3,15,11,10,7,9,5,8,13,9,11,13,11,8,9,9,13,9,13,13,13,11,9,11,9,9,10,9,9,6,13,5,11,13,15,7,11,9] : List ℤ).getD x 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def coeff (u : ℕ → ℤ) (x : ℕ) : ℤ := (∑ i ∈ I, u i) - 2 * ∑ i ∈ pts x, u i
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def atU (U : Finset ℕ) (x : ℕ) : ℤ := if x ∈ U then -1 else 1
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
def signed (i : ℕ) (u : ℕ → ℤ) : ℤ := (∑ x ∈ D, u x) - 2 * ∑ x ∈ r i, u x


set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma keyNZ : ∀ i ∈ I, key i ≠ 0 := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma keyOK : ∀ x ∈ D, coeff key x = 0 := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma replaceOK : ∀ j ∈ range 6, factor j ≠ 0 ∧
    ∀ x ∈ D, coeff (vector j) x = factor j * atU (prev j) x := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma exampleOK : (∀ x ∈ D, 0 < first x ∧ 0 < second x) ∧
    (∀ i ∈ I, signed i first ^ 2 = signed i second ^ 2) ∧
    44 ∈ D ∧ first 44 ≠ second 44 := by decide +kernel


set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma expand_signed {i : ℕ} (hi : i ∈ I) (d : ℕ → ℝ) :
    lin (r i) d = (∑ x ∈ D, d x) - 2 * ∑ x ∈ r i, d x := by
  have h : (∑ x ∈ D, if x ∈ r i then d x else 0) = ∑ x ∈ r i, d x := by
    rw [sum_ite_mem,inter_eq_right.mpr (rowSub i hi)]
  rw [← h, mul_sum, ←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split <;> ring

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma lin_eval (U : Finset ℕ) (d : ℕ → ℝ) :
    lin U d = ∑ x ∈ D, (atU U x : ℝ) * d x := by
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ U <;> simp [atU,hx]

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma one_coeff (u : ℕ → ℤ) {x : ℕ} (hx : x ∈ D) :
    (∑ i ∈ I, u i * atU (r i) x) = coeff u x := by
  unfold coeff
  rw [←indexOK x hx,sum_filter,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold atU
  split <;> ring

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma dual (u : ℕ → ℤ) (d : ℕ → ℝ) :
    (∑ i ∈ I, (u i : ℝ) * lin (r i) d) =
    ∑ x ∈ D, (coeff u x : ℝ) * d x := by
  simp_rw [lin_eval, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [←one_coeff u hx,Int.cast_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul,mul_assoc]

/- One nowhere-zero relation suffices to restore any erased row. -/
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma restore (e : ℕ) (he : e ∈ I) (d : ℕ → ℝ)
    (h : ∀ i ∈ I, i ≠ e → lin (r i) d = 0) : ∀ i ∈ I, lin (r i) d = 0 := by
  intro j hj
  by_cases hj' : j = e
  · subst j
    have eq := dual key d
    rw [sum_eq_single_of_mem e he (fun i hi hne => by rw [h i hi hne,mul_zero]),
      sum_eq_zero (fun x hx => by rw [keyOK x hx,Int.cast_zero,zero_mul])] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast keyNZ e he)
  · exact h j hj hj'

/- The readings in the six modified positions of the original table are
    recovered by exact integer linear combinations of the new readings. -/
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma old_six (d : ℕ → ℝ) (h : ∀ i ∈ I, lin (r i) d = 0)
    (j : ℕ) (hj : j ∈ range 6) : lin (prev j) d = 0 := by
  have eq := dual (vector j) d
  rw [sum_eq_zero (fun i hi => by rw [h i hi,mul_zero])] at eq
  have hh : (factor j : ℝ) * lin (prev j) d = 0 := by
    rw [lin_eval,mul_sum,eq]
    refine sum_congr rfl fun x hx => ?_
    rw [(replaceOK j hj).2 x hx,Int.cast_mul,mul_assoc]
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (replaceOK j hj).1)

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma cast_signed {i : ℕ} (hi : i ∈ I) (w : ℕ → ℤ) :
    lin (r i) (fun k => (w k : ℝ)) = (signed i w : ℝ) := by
  rw [expand_signed hi,signed]; push_cast; rfl

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma positive_pair :
    ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x ∧ 0 < v x) ∧
      (∀ i ∈ I, lin (r i) w ^ 2 = lin (r i) v ^ 2) ∧ ∃ x ∈ D, w x ≠ v x := by
  obtain ⟨p,e,hx,hn⟩ := exampleOK
  refine ⟨fun x => first x,fun x => second x,?_,?_,44,hx,?_⟩
  · intro x h
    exact ⟨Int.cast_pos.mpr (p x h).1, Int.cast_pos.mpr (p x h).2⟩
  · intro i hi
    rw [cast_signed hi,cast_signed hi]
    exact_mod_cast e i hi
  · intro eq
    exact hn (Int.cast_injective (α:=ℝ) eq)


/- The parent rows are unchanged. The four-set condition therefore
   transfers from the previously checked incidence system. -/
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma shared : ∀ i ∈ P, r i = KAO.r i := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma four : ∀ W ∈ P.powersetCard 4,
    ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j) := by
  intro W hw
  obtain ⟨i,hi,j,hj,hij,hd⟩ := KAO.structureOK.2.2.2.1 W hw
  have sub := (mem_powersetCard.mp hw).1
  exact ⟨i,hi,j,hj,hij,by rw [shared i (sub hi),shared j (sub hj)]; exact hd⟩

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma dictionary : ∀ i ∈ I, r i = KAO.r i ∨ ∃ j ∈ range 6, prev j = KAO.r i := by
  decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma erase_ok (U : Finset ℕ) (hU : U ∈ H) (d : ℕ → ℝ)
    (hd : ∀ V ∈ H.erase U, lin V d = 0) : ∀ x ∈ D, d x = 0 := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hU
  have inj : Set.InjOn r (I : Set ℕ) := injOn_of_card_image_eq (unique.trans (card_range _).symm)
  have all := restore e he d (fun i hi hne => hd _ <| mem_erase.mpr
    ⟨fun h => hne (inj hi he h),mem_image_of_mem r hi⟩)
  apply KAO.linearOK d
  intro i hi
  change lin (KAO.r i) d = 0
  rcases dictionary i hi with h|⟨j,hj,h⟩
  · rw [←h]; exact all i hi
  · rw [←h]; exact old_six d all j hj


set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma transport_count {s : Finset (Finset ℕ)} {p q : Finset ℕ → Prop}
    [DecidablePred p] [DecidablePred q] (h : 2 ≤ (s.filter p).card)
    (he : ∀ a, p a ↔ q a) : 2 ≤ (s.filter q).card := by
  have eq : s.filter p = s.filter q := filter_congr fun a _ => he a
  rw [←eq]; exact h


end WNy03
end

open WNy03 in
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
theorem Conjectures.TriangleLogSaving.Ny03 : (
open scoped Classical in
let D := Finset.range 171
let n : ℕ := 179
let I := Finset.range n
let P := Finset.range 28
let K := Finset.Ico 28 n
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let tests := fun H : Finset (Finset ℕ) =>
  (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => sep U x y ∧ sep U x z).card ∧
    ∀ w ∈ D, w ≠ x → w ≠ y → w ≠ z →
      2 ≤ (H.filter fun U => sep U x y ∧ ¬ sep U z w).card) ∧
  ∀ E ∈ H, ∀ d : ℕ → ℝ, (∀ U ∈ H.erase E, lin U d = 0) → ∀ i ∈ D, d i = 0
∃ A ∈ D.powersetCard 80, ∃ B ∈ D.powersetCard 80, A ≠ B ∧
let Z := D \ (A ∪ B)
Z.card = 74 ∧
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = n ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, enc (r i)) ∧
  (∀ p ∈ P, (gap p).card = 1) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap p) (gap q))
∃ r owner, design r owner ∧ tests (I.image r) ∧
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  let S := fun x => (P.filter fun p => (gap p).card = 1 ∧ x ∉ r p).biUnion gap
  let E := fun x => K.filter fun i => x ∉ r i ∧ ¬ Disjoint (r i) (S x)
  let law := ∀ x ∈ D \ P.biUnion gap, (E x).card ≤ ((E x).biUnion r \ S x).card + (n-175)
  law ∧ ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x ∧ 0 < v x) ∧
    (∀ i ∈ I, (lin (r i) w)^2 = (lin (r i) v)^2) ∧ ∃ x ∈ D, w x ≠ v x
) := by
  classical
  refine ⟨A,labels.1,B,labels.2.1,labels.2.2.1,labels.2.2.2,r,owner,?_,?_,law,positive_pair⟩
  · exact ⟨rowSub,unique,degrees,four,bounds,children,siblings,edge,codes,size1,apart⟩
  · refine ⟨?_,erase_ok⟩
    intro x hx y hy z hz hxy hxz hyz
    refine ⟨transport_count (three_sep hxy hxz hx hy hz) (fun _ => Iff.rfl),?_⟩
    intro w hw _ _ _
    exact transport_count (two_sep hxy hx hy hz hw (fun e => hxz e.1) (fun e => hyz e.1))
      (fun _ => Iff.rfl)
