import Mathlib

/- SPDX-License-Identifier: Apache-2.0
   Based on xc01's Kt04 in goldbach-proofs at b1fd62e7d8
   and the Jd05, Jr06 and Je01 proofs credited there.
   The 179 rows and the certificates here are new.

   All 28 gaps are singletons. The first 74 points have neither
   label. Five children join two singleton gaps each, accounting
   for ten shared incidences. The claimed bound would be 84 ≤ 82.

   The proof first handles differences supported in a union of two
   parents. In the remaining case the rows on which the signed
   readings differ form a clique after erasure. Nested rows have
   equal signed differences. Integer relations on these differences
   force the erased reading, and then each surviving reading, to
   agree. Triangular elimination recovers the signal. -/
namespace KAO
open Finset
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def D := range 171
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def I := range 179
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def owners : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,22,0,1,19,12,4,6,23,16,19,18,3,8,26,12,13,23,7,16,5,15,2,25,7,14,6,25,10,21,9,16,16,21,12,19,18,22,8,15,2,26,12,26,14,24,18,20,5,18,4,13,0,0,0,1,1,1,2,2,2,2,3,3,3,4,4,4,4,4,5,5,5,5,5,6,6,7,7,7,7,8,8,8,9,9,9,10,10,10,10,11,11,11,11,12,12,12,12,13,13,13,13,14,14,14,15,15,16,16,17,17,17,17,17,18,18,18,18,19,19,20,20,20,20,20,20,21,21,21,21,21,22,22,22,22,23,23,23,24,24,25,25,25,26,26,26,27,27,27,27,27]
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def owner (i : ℕ) := owners.getD i 0
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def rowTable : List (List ℕ) := [[0,2,3,20,74,75,76,77,78,79,80],[1,2,3,12,55,74,75,81,82,83,84],[29,30,44,48,49,56,57,73,85,86,87,88,89,90,91,92,93,94],[10,11,13,14,15,38,51,52,95,96,97,98,99,100,101],[5,6,7,18,19,21,22,28,45,46,62,70,71,72,102,103,104,105,106,107,108,109,110,111,112,113],[4,26,27,34,37,58,68,69,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129],[8,9,35,36,43,47,130,131,132,133,134,135,136],[23,24,31,32,33,63,64,65,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152],[16,17,25,50,53,54,60,61,153,154,155,156,157,158,159,160,161],[39,40,41,42,59,66,67,162,163,164,165,166,167,168,169,170],[5,38,39,76,77,78,85,86,130,137,138,139,140,153,154,155],[8,57,58,61,64,72,81,95,114,137,138,141,153,154,162,163,164],[0,4,6,7,17,18,19,30,31,47,48,59,60,87,88,89,96,97,98,102,103,142,143,156,157],[13,20,21,33,40,54,69,71,73,90,91,92,104,105,106,107,115,116,117,131,132,144,145,158,159],[32,34,35,62,63,67,79,80,118,119,160,165],[26,28,29,53,55,82,120,121,146,147,161],[1,9,10,11,23,25,27,41,43,44,45,99,108,122,133,148,149,166],[16,22,24,42,49,52,83,84,93,94,100,101,109,110,111,123,124,125,126,134,150,151,152,167,168,169],[12,14,15,36,37,46,50,51,56,65,66,68,70,112,113,127,128,129,135,136,170],[4,5,12,13,23,47,49,100,101,102,156],[9,14,15,48,51,65,67,76,79,85,86,104,105,112,113,115,116,120,123,124,155,160,161,167,170],[17,27,28,36,38,40,44,46,63,66,69,70,77,78,80,117,118,135,136,146,147,148,165],[0,1,21,26,39,50,52,83,84,90,106,107,109,130,134,139,140],[8,10,11,20,22,24,25,54,55,60,68,87,96,110,144,145,166,168],[30,41,62,64,88,119,127,150,151,158,159],[29,31,35,37,57,71,81,97,98,125,126,133,142,149,152,162],[2,3,16,18,19,32,45,56,58,59,61,72,73,82,91,99,114,121,131,157],[6,7,33,34,42,43,53,74,75,89,92,93,94,95,103,108,111,122,128,129,132,141,143,163,164,169],[0,1],[0,2],[1,3],[4,5],[4,6],[5,7],[8,9],[8,10],[9,11],[12,13],[12,14],[13,15],[16,17],[16,18],[17,19],[20,21],[20,22],[23,24],[23,25],[26,27],[26,28],[29,30],[29,31],[32,33],[32,34],[35,36],[35,37],[38,39],[38,40],[41,42],[41,43],[44,45],[44,46],[47,48],[47,49],[50,51],[50,52],[53,54],[53,55],[56,57],[56,58],[59,60],[59,61],[62,63],[62,64],[65,66],[65,67],[68,69],[68,70],[71,72],[71,73],[3,76,80],[74,77,79],[75,78],[2,55,81,83],[74,82],[75,84],[48,90,93],[49,88,92],[73,85,89],[86,87,91,94],[10,51,98,100],[11,95,97,101],[14,52,96,99],[6,70,105,109],[18,28,104,108],[19,22,106,112],[21,46,103,110],[45,102,107,111,113],[34,117,120,126,127],[37,116,122],[58,115,125],[114,119,124,128],[118,121,123,129],[43,130,131,136],[132,133,134,135],[31,138,144,148,150],[63,139,141,142,151],[64,140,145,146,149],[137,143,147,152],[25,153,157,158,160],[60,154,159,161],[61,155,156],[39,66,164,167],[40,67,163,168],[162,165,166,169,170],[76,138],[77,130,137,155],[78,86,139,153],[85,140,154],[57,61,95,138],[58,141,154,162],[64,81,114,153,164],[72,137,163],[7,30,98,157],[18,87,97,143],[31,89,96,102],[88,103,142,156],[33,69,105,158],[40,92,106,115,145],[54,90,104,117,131],[91,107,116,132,144,159],[67,80,119],[79,118],[160,165],[82,120,147],[121,146,161],[10,27,108,149],[99,122,133,148,166],[22,83,100,125,169],[24,93,134],[42,49,84,110,123,152],[52,111,126,150,167],[94,101,109,124,151,168],[15,129,136],[36,113,128],[37,112,135],[46,127,170],[100,156],[101,102],[14,86,104,123,160],[15,124,161],[48,76,112],[51,79,85,116,167],[105,120,155,170],[113,115],[27,63,78,136],[28,36,69,77,148],[66,80,117],[70,147,165],[118,135,146],[21,134,139],[39,90,109],[83,107,140],[84,106,130],[11,55,60,110,145],[24,54,87,166],[25,96,144,168],[30,127,151,159],[88,119,150,158],[57,125,142],[81,98,133,152],[97,126,149,162],[2,45,114,131],[3,72,91,121,157],[19,73,82,99],[6,33,43,93,95],[7,42,128,141],[34,89,108,132,169],[74,92,111,129,143,163],[75,94,103,122,164]]
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def rowList (i : ℕ) := rowTable.getD i []
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def labels : List (List ℕ) := [[29,28,22,12,0],[30,28,22,16,1],[171,82,29,26,1,0],[172,79,30,26,1,0],[32,31,19,12,5],[33,31,19,10,4],[174,92,32,27,12,4],[175,122,33,27,12,4],[35,34,23,11,6],[36,34,20,16,6],[135,89,35,23,16,3],[163,90,36,23,16,3],[38,37,19,18,1],[39,37,19,13,3],[148,91,38,20,18,3],[149,142,39,20,18,3],[41,40,26,17,8],[42,40,21,12,8],[123,93,41,26,12,4],[173,94,42,26,12,4],[44,43,23,13,0],[159,95,43,22,13,4],[137,94,44,23,17,4],[46,45,19,16,7],[164,138,45,23,17,7],[165,108,46,23,16,8],[48,47,22,15,5],[154,135,47,21,16,5],[155,93,48,21,15,4],[50,49,25,15,2],[166,122,49,24,12,2],[124,104,50,25,12,7],[52,51,26,14,7],[174,126,51,27,13,7],[176,97,52,27,14,5],[54,53,25,14,6],[155,143,53,21,18,6],[144,98,54,25,18,5],[56,55,21,10,3],[160,111,55,22,10,9],[127,112,56,21,13,9],[58,57,24,16,9],[175,139,57,27,17,9],[174,102,58,27,16,6],[60,59,21,16,2],[171,96,59,26,16,4],[145,95,60,21,18,4],[62,61,19,12,6],[150,85,61,20,12,2],[139,86,62,19,17,2],[64,63,22,18,8],[151,89,63,20,18,3],[140,91,64,22,17,3],[66,65,27,15,8],[164,128,65,23,13,8],[163,82,66,23,15,1],[68,67,26,18,2],[168,118,67,25,11,2],[119,99,68,26,11,5],[70,69,26,12,9],[163,109,69,23,12,8],[118,110,70,26,11,8],[72,71,24,14,4],[154,105,71,21,14,7],[120,106,72,24,11,7],[74,73,20,18,7],[156,111,73,21,18,9],[130,112,74,20,14,9],[76,75,23,18,5],[155,126,75,21,13,5],[157,92,76,21,18,4],[78,77,25,13,4],[172,121,77,26,11,4],[173,87,78,26,13,2],[177,83,80,27,1,0],[178,84,81,27,1,0],[150,114,79,20,10,0],[155,115,80,21,10,0],[154,116,81,21,10,0],[151,131,80,20,14,0],[156,130,79,21,14,0],[169,120,82,25,11,1],[173,133,83,26,15,1],[161,137,82,22,17,1],[162,139,84,22,17,1],[151,117,87,20,10,2],[148,116,88,20,10,2],[164,123,88,23,12,2],[167,125,86,24,12,2],[176,124,87,27,12,2],[160,128,85,22,13,2],[172,129,88,26,13,2],[177,127,86,27,13,2],[174,138,85,27,17,2],[178,141,88,27,17,2],[174,118,90,27,11,3],[165,124,91,23,12,3],[170,123,90,25,12,3],[169,122,89,25,12,3],[173,136,91,26,16,3],[146,137,89,19,17,3],[147,141,90,19,17,3],[147,124,96,19,12,4],[178,125,95,27,12,4],[148,128,93,20,13,4],[152,126,92,20,13,4],[162,127,94,22,13,4],[161,129,96,22,13,4],[176,135,93,27,16,4],[160,141,92,22,17,4],[163,139,95,23,17,4],[177,140,96,27,17,4],[150,144,94,20,18,4],[153,143,96,20,18,4],[171,120,100,26,11,5],[153,127,99,20,13,5],[151,129,98,20,13,5],[156,128,97,21,13,5],[158,131,101,21,14,5],[167,130,100,24,14,5],[152,133,97,20,15,5],[172,134,101,26,15,5],[178,136,98,27,16,5],[148,139,101,20,17,5],[149,141,100,20,17,5],[168,137,99,25,17,5],[170,140,97,25,17,5],[166,145,97,24,18,5],[175,143,100,27,18,5],[177,142,101,27,18,5],[162,115,102,22,10,6],[171,128,102,26,13,6],[176,129,103,27,13,6],[169,136,103,25,16,6],[159,138,103,22,17,6],[158,144,103,21,18,6],[154,142,102,21,18,6],[121,115,107,11,10,7],[118,114,104,11,10,7],[159,116,105,22,10,7],[161,117,106,22,10,7],[175,119,105,27,11,7],[168,125,105,25,12,7],[177,123,107,27,12,7],[165,129,104,23,13,7],[163,127,106,23,13,7],[158,134,106,21,15,7],[157,133,107,21,15,7],[155,136,104,21,16,7],[170,135,106,25,16,7],[167,140,104,24,17,7],[166,141,105,24,17,7],[169,139,107,25,17,7],[120,116,108,11,10,8],[119,117,109,11,10,8],[152,115,110,20,10,8],[146,125,110,19,12,8],[172,122,108,26,12,8],[167,126,108,24,13,8],[166,129,109,24,13,8],[148,132,108,20,14,8],[149,134,109,20,15,8],[170,119,113,25,11,9],[177,121,112,27,11,9],[178,120,111,27,11,9],[157,132,113,21,14,9],[164,136,113,23,16,9],[151,140,111,20,17,9],[165,141,112,23,17,9],[176,137,113,27,17,9],[152,145,113,20,18,9]]
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def candidates (x : ℕ) := labels.getD x []
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def r (i : ℕ) := (rowList i).toFinset
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def pts (x : ℕ) := (candidates x).toFinset
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
noncomputable def sc (d : ℕ → ℝ) (U : Finset ℕ) := ∑ x ∈ D, if x ∈ U then -d x else d x
end KAO
namespace KAO
open Finset

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma rowOK : ∀ i ∈ I, r i ⊆ D ∧ (r i).card ≤ 26 := by decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma ptsOK : ∀ x ∈ D, (I.filter fun i => x ∈ r i) = pts x := by decide +kernel

end KAO
namespace KAO
open Finset
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def parents : Finset ℕ := Finset.range 28
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def clash (e : ℕ) (S A : Finset ℕ) : Prop :=
  ∃ i ∈ I, i ≠ e ∧ ∃ j ∈ I, j ≠ e ∧ (r i ∩ A).card = 1 ∧ (r j ∩ A).card = 1 ∧
    Disjoint (r i ∩ S) (r j ∩ S)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def fits (x : ℕ) (U V : Finset ℕ) : Prop :=
  (Disjoint U V → x ∈ U ∪ V) ∧ (U ⊆ V → x ∉ V ∨ x ∈ U)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def pairOK : Prop := ∀ e : ℕ, ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ T : Finset ℕ, T ⊆ D →
  (∀ z ∈ T, ∀ i ∈ I, i ≠ e → (r i ∩ {x,y}).card = 1 → ∀ j ∈ I, j ≠ e → (r j ∩ {x,y}).card = 1 →
    fits z (r i) (r j) ∧ fits z (r i ∩ T) (r j ∩ T)) → T ⊆ ({x,y} : Finset ℕ)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def sweepOK : Prop := ∀ p ∈ parents, ∀ q ∈ parents, ∀ A : Finset ℕ,
  A ⊆ r p ∪ r q → 1 < A.card → ∀ e : ℕ,
  (∀ x ∈ A, ∀ i ∈ I, i ≠ e → r i ∩ (r p ∪ r q) ≠ {x}) → clash e (r p ∪ r q) A
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def Good (w : ℕ → ℝ) := (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
end KAO
/- The structural requirements are those of the KT01 design
   (E005-TLS-KT01, Apache-2.0). As in JR11/Clique by cyrofan, check the
   absence of four pairwise intersecting parents via their intersection
   graph. Here we intersect three open neighborhoods simultaneously. -/
namespace KAO
open Finset

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
private def kids : Finset ℕ := Ico 28 179
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
private def missed (p : ℕ) := r p \ ((kids.filter fun i => owner i = p).biUnion r)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
private def stamp (U : Finset ℕ) : ℕ := ∑ x ∈ U, 2^x

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
private lemma stampCount : (I.image (stamp ∘ r)).card = I.card := by decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma rowInjective : Set.InjOn r (↑I : Set ℕ) := by
  intro i hi j hj he
  exact injOn_of_card_image_eq stampCount hi hj (congrArg stamp he)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
private lemma rowCount : (I.image r).card = 179 :=
  (card_image_of_injOn rowInjective).trans (card_range _)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
private def links (i : ℕ) : ℕ :=
  ([217084930,248481793,268418048,251608064,268434432,268433408,251624448,268434432,234880000,267877376,7867357,260048894,267912189,267912189,254804977,250610102,267912190,265815038,267912190,472574,522237,391165,505855,506879,490420,523006,523263,523263] : List ℕ).getD i 0

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
private lemma adjacent : ∀ i ∈ parents, ∀ j ∈ parents,
    i ≠ j → ¬ Disjoint (r i) (r j) → (links i).testBit j = true := by decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
private lemma triangles : ∀ i ∈ parents, ∀ j ∈ parents, (links i).testBit j = true →
    ∀ k ∈ parents, (links i).testBit k = true → (links j).testBit k = true →
    links i &&& links j &&& links k = 0 := by decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
private lemma fourParents : ∀ W ∈ parents.powersetCard 4,
    ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j) := by
  intro W hW
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hW
  by_contra! h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ :=
    three_lt_card_iff.mp (show 3 < W.card by omega)
  have edge {i j} (hi : i ∈ W) (hj : j ∈ W) (hne : i ≠ j) :=
    adjacent i (sub hi) j (sub hj) hne (h i hi j hj hne)
  have zero := triangles a (sub ha) b (sub hb) (edge ha hb ab)
    c (sub hc) (edge ha hc ac) (edge hb hc bc)
  have hd' : (links a &&& links b &&& links c).testBit d = true := by
    rw [Nat.testBit_and,Nat.testBit_and,edge ha hd ad,edge hb hd bd,edge hc hd cd]
    rfl
  simp [zero] at hd'

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
private lemma degrees : ∀ x ∈ D, (parents.filter fun p => x ∈ r p).card = 3 := by
  decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
private lemma parentSizes : ∀ p ∈ parents, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧
    1 ≤ (missed p).card ∧ (missed p).card ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma counts :
    A ∈ D.powersetCard 80 ∧ B ∈ D.powersetCard 80 ∧ A ≠ B ∧
    ¬ 3 * (parents.filter fun p => (missed p).card = 1).card ≤
      (D \ (A ∪ B)).card + 2 * (179-175) := by
  simp only [mem_powersetCard]
  decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma encoded : ∀ i ∈ I, Even (r i ∩ A).card ∧ Even (r i ∩ B).card := by
  simp only [Nat.even_iff]
  decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
private lemma childSizes : ∀ i ∈ kids, owner i ∈ parents ∧ r i ⊆ r (owner i) ∧
    2 ≤ (r i).card ∧ (r i).card ≤ 7 := by
  decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
private lemma siblings : ∀ i ∈ kids, ∀ j ∈ kids, i ≠ j → owner i = owner j → Disjoint (r i) (r j) := by
  decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
private lemma leaks : ∀ i ∈ kids, ¬ Disjoint (r i) (parents.biUnion missed) → (r i).card = 2 := by
  decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma structureOK :
  let P := parents
  let K := Ico 28 179
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 179 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) := by
  exact ⟨fun i hi => (rowOK i hi).1, rowCount, degrees, fourParents,
    parentSizes, childSizes, siblings, leaks⟩

end KAO
namespace KAO
/- SPDX-License-Identifier: Apache-2.0
   Adapted from fyyyaug's JD05 in goldbach-proofs, modules Scene, Vacant,
   Passed and Disjoint. The source credits alkaid910's Jr06
   (SHA256 1ec332bb05816800c5c74899e7e640c960be76a1674433b75f03d15f48e75776).
   Every row is contained in its designated parent, with each parent
   designated as its own owner. One row is erased. -/
open Finset
namespace KBScene
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma inside {i : ℕ} (hi : i ∈ I) : r i ⊆ D := (rowOK i hi).1

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
noncomputable def score (w : ℕ → ℝ) (i : ℕ) :=
  (∑ x ∈ D, w x) - 2 * ∑ x ∈ r i, w x

noncomputable section
open scoped Classical
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def live (m : ℕ → ℝ) := D.filter fun x => 0 < m x
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def diff (d : ℕ → ℝ) := D.filter fun x => d x ≠ 0
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def Half (m : ℕ → ℝ) (B : Finset ℕ) := 2 * ∑ x ∈ B, m x = ∑ x ∈ D, m x

structure Scene (e : ℕ) (m d : ℕ → ℝ) : Prop where
  nn : ∀ x ∈ D, 0 ≤ m x
  incl : diff d ⊆ live m
  size : 3 ≤ (live m).card
  bal : ∀ i ∈ I, i ≠ e → score d i ≠ 0 → Half m (r i)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma pos_in (m) : live m ⊆ D := filter_subset _ _
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma supp_in (d) : diff d ⊆ D := filter_subset _ _

variable {e : ℕ} {m d : ℕ → ℝ}

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma vanish (h : Scene e m d) {A B : Finset ℕ} (ab : A ⊆ B) (hb : B ⊆ D)
    (eq : ∑ x ∈ A, m x = ∑ x ∈ B, m x) {z : ℕ} (hz : z ∈ live m)
    (bz : z ∈ B) : z ∈ A := by
  by_contra out
  have hh := sum_sdiff_eq_sub (f:=m) ab
  rw [eq,sub_self] at hh
  have h0 := (sum_eq_zero_iff_of_nonneg (fun x hx => h.nn x (hb (mem_sdiff.mp hx).1))).mp hh
  exact (mem_filter.mp hz).2.ne' (h0 z (mem_sdiff.mpr ⟨bz,out⟩))

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma full (h : Scene e m d) {A B : Finset ℕ} (ha : A ⊆ D) (hb : B ⊆ D)
    (u : Half m A) (v : Half m B) (hd : Disjoint A B) : live m ⊆ A ∪ B := by
  intro x hx
  apply vanish h (union_subset ha hb) Subset.rfl _ hx (pos_in _ hx)
  rw [sum_union hd]
  unfold Half at u v
  linarith

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma bind (h : Scene e m d) {i j : ℕ} (hiI : i ∈ I) (hjI : j ∈ I)
    (hi : Half m (r i)) (hj : Half m (r j)) {x} (hx : x ∈ live m) :
    fits x (r i) (r j) := by
  refine ⟨fun hd => full h (inside hiI) (inside hjI) hi hj hd hx,?_⟩
  intro hs
  apply or_iff_not_imp_left.mpr
  intro hxj
  apply vanish h hs (inside hjI) _ hx (not_not.mp hxj)
  unfold Half at hi hj
  linarith

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma mass_pos (h : Scene e m d) : 0 < ∑ x ∈ D, m x := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (live m).card by have := h.size;omega)
  exact sum_pos' (s:=D) (f:=m) h.nn ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma restrict_sum {B C : Finset ℕ} (hb : B ⊆ D) (hc : diff d ⊆ C) :
    ∑ x ∈ B ∩ C, d x = ∑ x ∈ B, d x :=
  sum_subset inter_subset_left fun _ hx hout => by_contra fun hn =>
    hout (mem_inter.mpr ⟨hx,hc (mem_filter.mpr ⟨hb hx,hn⟩)⟩)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma one_nonzero {B : Finset ℕ} (hb : B ⊆ D) (hc : (B ∩ diff d).card = 1) :
    ∑ x ∈ B, d x ≠ 0 := by
  obtain ⟨x,hx⟩ := card_eq_one.mp hc
  have h : x ∈ diff d := (mem_inter.mp (show x ∈ B ∩ diff d by rw [hx];simp)).2
  rw [← restrict_sum hb (Subset.rfl : diff d ⊆ diff d),hx,sum_singleton]
  exact (mem_filter.mp h).2

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma iso_bal (h : Scene e m d) (hz : (∑ x ∈ D,d x) = 0) {i} (hi : i ∈ I)
    (ie : i ≠ e) (hc : (r i ∩ diff d).card = 1) : Half m (r i) := by
  apply h.bal i hi ie
  have hn := one_nonzero (inside hi) hc
  simp [score,hz,hn]

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def light (m d : ℕ → ℝ) := (diff d).filter fun x => ¬ Half m {x}

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma bright_unique (h : Scene e m d) {x y} (hx : x ∈ diff d) (hy : y ∈ diff d)
    (u : Half m {x}) (v : Half m {y}) : x = y := by
  by_contra ne
  have hx' : ({x} : Finset ℕ) ⊆ D := singleton_subset_iff.mpr (supp_in d hx)
  have hy' : ({y} : Finset ℕ) ⊆ D := singleton_subset_iff.mpr (supp_in d hy)
  have hc := h.size.trans (card_le_card (full h hx' hy' u v (by simpa using ne)))
  simp [card_pair ne] at hc

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma light_size (h : Scene e m d) (hd : 3 ≤ (diff d).card) :
    1 < (light m d).card := by
  have hsub : light m d ⊆ diff d := filter_subset _ _
  have one : (diff d \ light m d).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hm⟩ := mem_sdiff.mp hy
    exact bright_unique h hx hy (by_contra fun e => hn (mem_filter.mpr ⟨hx,e⟩))
      (by_contra fun e => hm (mem_filter.mpr ⟨hy,e⟩))
  have := card_sdiff_add_card_eq_card hsub
  omega

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma expose_light (h : Scene e m d) (hz : (∑ x ∈ D,d x) = 0)
    {B : Finset ℕ} (hs : live m ⊆ B) (x) (hx : x ∈ light m d)
    (i) (hi : i ∈ I) (ie : i ≠ e) : r i ∩ B ≠ {x} := by
  intro he
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  have hr : x ∈ r i := (mem_inter.mp (show x ∈ r i ∩ B by rw [he];simp)).1
  have hh : r i ∩ diff d = {x} := by
    apply Subset.antisymm
    · rw [← he]
      exact inter_subset_inter Subset.rfl (h.incl.trans hs)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hr,hx⟩)
  have bal := iso_bal h hz hi ie (by rw [hh,card_singleton])
  have hsum : ∑ y ∈ r i ∩ B,m y = ∑ y ∈ r i,m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (inside hi hy))
    exact hout (mem_inter.mpr ⟨hy,hs (mem_filter.mpr ⟨inside hi hy,hpos⟩)⟩)
  unfold Half at bal
  rw [← hsum,he] at bal
  exact hl bal

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma no_bright (h : Scene e m d) (hz : (∑ x ∈ D,d x) = 0) (hc : 1 < (light m d).card)
    {i} (hi : i ∈ I) (ie : i ≠ e) (one : (r i ∩ light m d).card = 1)
    {y} (hy : y ∈ diff d) (hy' : Half m {y}) (out : y ∉ r i) : False := by
  have eq : r i ∩ diff d = r i ∩ light m d := by
    refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (filter_subset ..))
    intro z hz
    obtain ⟨hr,hd⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hr,mem_filter.mpr ⟨hd,fun u => out ((bright_unique h hd hy u hy') ▸ hr)⟩⟩
  have hh := iso_bal h hz hi ie (by rw [eq,one])
  have sub := full h (inside hi) (singleton_subset_iff.mpr (supp_in d hy)) hh hy' (by simpa using out)
  have inc : light m d ⊆ r i := by
    intro z hz
    obtain ⟨hd,hn⟩ := mem_filter.mp hz
    rcases mem_union.mp (sub (h.incl hd)) with hr|hr
    · exact hr
    · rw [mem_singleton.mp hr] at hn
      exact (hn hy').elim
  rw [inter_eq_right.mpr inc] at one
  omega
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma restrict_bal (h : Scene e m d) {B : Finset ℕ} (hs : live m ⊆ B)
    {i} (hi : i ∈ I) (hbal : Half m (r i)) : Half m (r i ∩ B) := by
  have eq : ∑ y ∈ r i ∩ B,m y = ∑ y ∈ r i,m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (inside hi hy))
    exact hout (mem_inter.mpr ⟨hy,hs (mem_filter.mpr ⟨inside hi hy,hpos⟩)⟩)
  rw [Half,eq];exact hbal

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma readout (w : ℕ → ℝ) {i : ℕ} (hi : i ∈ I) :
    sc w (r i) = score w i := by
  unfold sc
  have e (x : ℕ) : (if x ∈ r i then -w x else w x) =
      w x - 2*(if x ∈ r i then w x else 0) := by split <;> ring
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum,sum_ite_mem,inter_eq_right.mpr (inside hi)]
  rfl

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma make_scene {w v : ℕ → ℝ}
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x)
    (hc : 3 ≤ (live w).card)
    (he : ∀ i ∈ I, i ≠ e → score w i ^ 2 = score v i ^ 2) :
    Scene e (w+v) (w-v) := by
  constructor
  · exact fun x hx => add_nonneg (hw _ hx) (hv _ hx)
  · intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    change 0 < w x + v x
    change w x - v x ≠ 0 at hd
    rcases hd.lt_or_gt with a|a <;> linarith [hw x hx,hv x hx]
  · apply hc.trans
    apply card_le_card
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,add_pos_of_pos_of_nonneg hp (hv _ hx)⟩
  · intro i hi ie hn
    have eq := sq_eq_sq_iff_eq_or_eq_neg.mp (he i hi ie)
    simp only [score,Half,Pi.sub_apply,Pi.add_apply,sum_add_distrib,sum_sub_distrib] at eq hn ⊢
    rcases eq with eq|eq
    · exact (hn (by linarith only [eq])).elim
    · linarith only [eq]

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma many (h : Scene e m d) (pairs : pairOK) (hz : (∑ x ∈ D,d x) = 0)
    (ex : (diff d).Nonempty) : 3 ≤ (diff d).card := by
  have lo := card_pos.mpr ex
  have neq : (diff d).card ≠ 1 := by
    intro one
    exact one_nonzero (Subset.rfl : D ⊆ D)
      (by rw [inter_eq_right.mpr (supp_in d),one]) hz
  by_contra lt
  obtain ⟨x,y,hn,hxy⟩ := card_eq_two.mp (show (diff d).card = 2 by omega)
  have hx : x ∈ D := supp_in d (by simp [hxy])
  have hy : y ∈ D := supp_in d (by simp [hxy])
  have sub : live m ⊆ {x,y} := by
    apply pairs e x hx y hy hn (live m) (pos_in m)
    intro z hz' i hi ie hic j hj je hjc
    have u := iso_bal h hz hi ie (by rwa [hxy])
    have v := iso_bal h hz hj je (by rwa [hxy])
    refine ⟨bind h hi hj u v hz',?_⟩
    have u' := restrict_bal h (Subset.rfl : live m ⊆ live m) hi u
    have v' := restrict_bal h (Subset.rfl : live m ⊆ live m) hj v
    have a : r i ∩ live m ⊆ D := inter_subset_left.trans (inside hi)
    have b : r j ∩ live m ⊆ D := inter_subset_left.trans (inside hj)
    refine ⟨fun hd => full h a b u' v' hd hz',?_⟩
    intro hs
    apply or_iff_not_imp_left.mpr
    intro hxj
    apply vanish h hs b _ hz' (not_not.mp hxj)
    unfold Half at u' v'
    linarith only [u',v']
  have bad := h.size.trans (card_le_card sub)
  rw [card_pair hn] at bad
  omega

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma total_zero (h : Scene e m d) {U : Finset ℕ} (hs : live m ⊆ U)
    (vac : ∃ k ∈ I, k ≠ e ∧ Disjoint (r k) U) : (∑ x ∈ D, d x) = 0 := by
  obtain ⟨k,hk,ke,hd⟩ := vac
  have dz : ∑ x ∈ r k,d x = 0 := by
    refine sum_eq_zero (fun x hx => by_contra fun hn => ?_)
    exact disjoint_left.mp hd hx (hs (h.incl (mem_filter.mpr ⟨inside hk hx,hn⟩)))
  have mz : ∑ x ∈ r k,m x = 0 := by
    refine sum_eq_zero (fun x hx => le_antisymm (le_of_not_gt fun hn => ?_) (h.nn x (inside hk hx)))
    exact disjoint_left.mp hd hx (hs (mem_filter.mpr ⟨inside hk hx,hn⟩))
  by_contra hn
  have hh := h.bal k hk ke (by simpa [score,dz] using hn)
  rw [Half,mz,mul_zero] at hh
  exact (mass_pos h).ne hh

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma recover_bucket (h : Scene e m d) (pairs : pairOK) (sweep : sweepOK)
    {p q : ℕ} (hp : p ∈ parents) (hq : q ∈ parents)
    (vac : ∃ k ∈ I, k ≠ e ∧ Disjoint (r k) (r p ∪ r q))
    (hs : live m ⊆ r p ∪ r q) : ∀ x ∈ D,d x = 0 := by
  intro x hx
  by_contra hn
  have hz := total_zero h hs vac
  have hc := many h pairs hz ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩
  have ha := light_size h hc
  have sub := h.incl.trans hs
  obtain ⟨i,hi,ie,j,hj,je,oi,oj,ds⟩ :=
    sweep p hp q hq (light m d) ((filter_subset ..).trans sub) ha e (expose_light h hz hs)
  have hd : diff d = light m d := by
    refine Subset.antisymm ?_ (filter_subset ..)
    intro y hy
    refine mem_filter.mpr ⟨hy,fun u => ?_⟩
    by_cases iy : y ∈ r i
    · apply no_bright h hz ha hj je oj hy u
      exact fun jy => disjoint_left.mp ds (mem_inter.mpr ⟨iy,sub hy⟩) (mem_inter.mpr ⟨jy,sub hy⟩)
    exact no_bright h hz ha hi ie oi hy u iy
  rw [← hd] at oi oj
  have hh := full h (inter_subset_left.trans (inside hi)) (inter_subset_left.trans (inside hj))
    (restrict_bal h hs hi (iso_bal h hz hi ie oi)) (restrict_bal h hs hj (iso_bal h hz hj je oj)) ds
  have le : diff d ⊆ (r i ∩ diff d) ∪ (r j ∩ diff d) := by
    intro z hz'
    rcases mem_union.mp (hh (h.incl hz')) with hi'|hj'
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hi').1,hz'⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hj').1,hz'⟩)
  have le' := (hc.trans (card_le_card le)).trans (card_union_le _ _)
  omega

end
end KBScene

namespace KBScene
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma ownerOK : ∀ i ∈ I, owner i ∈ parents ∧ r i ⊆ r (owner i) := by decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma parentOK : ∀ i ∈ I, ∃ p ∈ parents, r i ⊆ r p := by
  exact fun i hi => ⟨owner i, ownerOK i hi⟩

-- Each pair of parents has a spare child in each of two disjoint
-- ranges, so at least one of these choices survives the erasure.

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma spare₁ : ∀ p ∈ parents, ∀ q ∈ parents, ∃ i : Fin 40,
    Disjoint (r (28+i.val)) (r p) ∧ Disjoint (r (28+i.val)) (r q) := by decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma spare₂ : ∀ p ∈ parents, ∀ q ∈ parents, ∃ i : Fin 40,
    Disjoint (r (68+i.val)) (r p) ∧ Disjoint (r (68+i.val)) (r q) := by decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma vacOK (e p q : ℕ) (hp : p ∈ parents) (hq : q ∈ parents) :
    ∃ i ∈ I, i ≠ e ∧ Disjoint (r i) (r p ∪ r q) := by
  by_cases h : e < 68
  · obtain ⟨i,hp',hq'⟩ := spare₂ p hp q hq
    exact ⟨68+i.val, mem_range.mpr (by omega),by omega,disjoint_union_right.mpr ⟨hp',hq'⟩⟩
  obtain ⟨i,hp',hq'⟩ := spare₁ p hp q hq
  exact ⟨28+i.val, mem_range.mpr (by omega),by omega,disjoint_union_right.mpr ⟨hp',hq'⟩⟩
end KBScene

open KBScene in
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma restrictActive (e : ℕ) (w v : ℕ → ℝ) (hw : Good w) (hv : Good v)
    (hg : ∀ i ∈ I, i ≠ e → sc w (r i) ^ 2 = sc v (r i) ^ 2)
    (hn : ¬ ∀ x ∈ D, w x = v x) (pair : pairOK) (sweep : sweepOK) :
    ∀ i ∈ I, i ≠ e → sc (w-v) (r i) ≠ 0 →
    ∀ j ∈ I, j ≠ e → sc (w-v) (r j) ≠ 0 →
    ¬ Disjoint (r i) (r j) ∧ (r i ⊆ r j → sc (w-v) (r i) = sc (w-v) (r j) ∧
      ∀ x ∈ r j, x ∉ r i → (w-v) x = 0) := by
  have h : Scene e (w+v) (w-v) := make_scene hw.1 hv.1 hw.2 (by
    intro k hk ke
    rw [← readout w hk, ← readout v hk]
    exact hg k hk ke)
  intro i hi ie si j hj je sj
  rw [readout (w-v) hi] at si ⊢
  rw [readout (w-v) hj] at sj ⊢
  have left := h.bal i hi ie si
  have right := h.bal j hj je sj
  constructor
  · intro hd
    have hsub := full h (inside hi) (inside hj) left right hd
    obtain ⟨p,hp,hu⟩ := parentOK i hi
    obtain ⟨q,hq,ht⟩ := parentOK j hj
    have hz := recover_bucket h pair sweep hp hq (vacOK e p q hp hq)
      (hsub.trans (union_subset_union hu ht))
    exact hn fun x hx => sub_eq_zero.mp (hz x hx)
  intro hs
  have zero (x : ℕ) (hx : x ∈ r j) (out : x ∉ r i) : (w-v) x = 0 := by
    by_contra nz
    have liveX := h.incl (mem_filter.mpr ⟨inside hj hx,nz⟩)
    exact out (vanish h hs (inside hj) (by
      unfold Half at left right
      linarith only [left,right]) liveX hx)
  have se : ∑ x ∈ r i, (w-v) x = ∑ x ∈ r j, (w-v) x := sum_subset hs zero
  exact ⟨by unfold score; rw [se],zero⟩
end KAO
/- SPDX-License-Identifier: Apache-2.0
Mask and isolation checks adapted from goldbach-proofs, fyyyaug's
Jd05.Bits and Jd05.Screen (in turn adapted from alkaid910's Jr06).
KT04 checks the 28 parent rows against the 179 rows of the witness. -/
namespace KAO.SweepCert
open Finset

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def mask (s : List ℕ) := s.foldr (fun i m => 2^i ||| m) (0:ℕ)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma mark {s : List ℕ} {x : ℕ} : (mask s).testBit x = true ↔ x ∈ s := by
  induction s with
  | nil => simp [mask]
  | cons a s ih =>
    change (2^a ||| mask s).testBit x = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,ih]
    simp [eq_comm]

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def rb (i : ℕ) := mask (rowList i)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma bit {i : ℕ} (_hi : i ∈ I) (x : ℕ) : (rb i).testBit x = true ↔ x ∈ r i := by
  simp only [rb,mark,r,List.mem_toFinset]

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def avoids (e : ℕ) (ab : ℕ × ℕ) := (ab.1 != e) && (ab.2 != e)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def twice (v : List (ℕ × ℕ)) : Bool :=
  match v with
  | [] => false
  | (a,b)::r => r.any (avoids a) && r.any (avoids b)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma twice_ok {v : List (ℕ × ℕ)} (h : twice v = true) (e : ℕ) :
    ∃ t ∈ v, avoids e t = true := by
  match v with
  | [] => simp [twice] at h
  | (a,b)::r =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    by_cases e1 : a = e
    · obtain ⟨t,u,k⟩ := List.any_eq_true.mp ha
      exact ⟨t,List.mem_cons_of_mem _ u,e1 ▸ k⟩
    by_cases e2 : b = e
    · obtain ⟨t,u,k⟩ := List.any_eq_true.mp hb
      exact ⟨t,List.mem_cons_of_mem _ u,e2 ▸ k⟩
    exact ⟨(a,b),List.mem_cons_self,by simp [avoids,e1,e2]⟩

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
abbrev Clash (S A : Finset ℕ) (e : ℕ) := clash e S A
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def iso (a x i : ℕ) : Bool := decide (i < 179) && ((rb i &&& a) == 2^x)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma iso_ok {A : List ℕ} {x i : ℕ} (h : iso (mask A) x i = true) :
    i ∈ I ∧ r i ∩ A.toFinset = {x} := by
  simp only [iso,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hi : i ∈ I := mem_range.mpr h.1
  refine ⟨hi,?_⟩
  ext y
  have hz := congrArg (fun n : ℕ => n.testBit y = true) h.2
  simp only [Nat.testBit_and,Bool.and_eq_true,bit hi,mark,Nat.testBit_two_pow,
    decide_eq_true_eq] at hz
  rw [mem_inter,List.mem_toFinset,mem_singleton,eq_comm (a:=y)]
  exact Iff.of_eq hz

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def opts (a : ℕ) (xs : List ℕ) :=
  xs.flatMap fun x => (candidates x).filter (iso a x)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def conflicts (s : ℕ) (v : List ℕ) :=
  v.flatMap fun i => ((v.filter fun j => (rb i &&& rb j &&& s) == 0).map (fun j => (i,j)))

/- In a branch, keep is already part of the light support and more
contains the still undecided points. A pair that works on this whole
interval certifies every continuation at once. -/
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def ready (s : ℕ) (more keep : List ℕ) : Bool :=
  twice (conflicts s (opts (mask (more ++ keep)) keep))

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma ready_ok {S more keep : List ℕ} {A : Finset ℕ}
    (h : ready (mask S) more keep = true) (e : ℕ)
    (lo : ∀ x ∈ keep, x ∈ A) (hi : ∀ x ∈ A, x ∈ more ∨ x ∈ keep) :
    Clash S.toFinset A e := by
  unfold ready at h
  obtain ⟨⟨i,j⟩,hp,hne⟩ := twice_ok h e
  simp only [conflicts,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq,
    beq_iff_eq] at hp
  obtain ⟨a,ha,b,⟨hb,hd⟩,rfl,rfl⟩ := hp
  simp only [avoids,Bool.and_eq_true,bne_iff_ne] at hne
  have alone (k : ℕ) (hk : k ∈ opts (mask (more ++ keep)) keep) :
      k ∈ I ∧ (r k ∩ A).card = 1 := by
    obtain ⟨x,hx,hh⟩ := List.mem_flatMap.mp hk
    obtain ⟨hk',he⟩ := iso_ok (List.mem_filter.mp hh).2
    have sub : A ⊆ (more ++ keep).toFinset := by
      intro y hy
      exact List.mem_toFinset.mpr (List.mem_append.mpr (hi y hy))
    have eq : r k ∩ A = {x} := by
      refine Subset.antisymm ?_ ?_
      · rw [← he]
        exact inter_subset_inter Subset.rfl sub
      · have h1 : x ∈ r k ∩ (more ++ keep).toFinset := by rw [he]; simp
        exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h1).1,lo _ hx⟩)
    exact ⟨hk',by rw [eq,card_singleton]⟩
  obtain ⟨hi,hi'⟩ := alone _ ha
  obtain ⟨hj,hj'⟩ := alone _ hb
  refine ⟨_,hi,hne.1,_,hj,hne.2,hi',hj',disjoint_left.mpr ?_⟩
  intro x hx hy
  have hz : (rb a &&& rb b &&& mask S).testBit x = true := by
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
      bit hi,bit hj,mark]
    exact ⟨⟨(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩,List.mem_toFinset.mp (mem_inter.mp hx).2⟩
  rw [hd] at hz
  simp at hz

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def exposed (s x : ℕ) := (candidates x).any (iso s x)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma expose {S : List ℕ} {x : ℕ} (h : exposed (mask S) x = true) :
    ∃ i ∈ I, r i ∩ S.toFinset = {x} := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  exact ⟨i,iso_ok hi⟩

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def prune (s : ℕ) : List ℕ → List ℕ → Bool
  | [], keep => keep.length < 2 || ready s [] keep
  | x :: xs, keep =>
    (decide (2 ≤ keep.length) && ready s (x :: xs) keep) ||
    (prune s xs keep && prune s xs (x :: keep))

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma prune_ok {S : List ℕ} {A : Finset ℕ} (e : ℕ) (hc : 1 < A.card)
    (more keep : List ℕ) (h : prune (mask S) more keep = true)
    (lo : ∀ x ∈ keep, x ∈ A) (hi : ∀ x ∈ A, x ∈ more ∨ x ∈ keep) :
    Clash S.toFinset A e := by
  induction more generalizing keep with
  | nil =>
    have sub : A ⊆ keep.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr ((hi x hx).resolve_left (by simp))
    have len := (card_le_card sub).trans (List.toFinset_card_le keep)
    have hs : ¬ keep.length < 2 := by omega
    simp only [prune,hs,decide_false,Bool.false_or] at h
    exact ready_ok h e lo hi
  | cons x xs ih =>
    rw [prune,Bool.or_eq_true] at h
    rcases h with cert|branches
    · exact ready_ok (Bool.and_eq_true_iff.mp cert).2 e lo hi
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp branches
    by_cases hx : x ∈ A
    · refine ih (x :: keep) right ?_ ?_
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hx
        · exact lo y hy
      · intro y hy
        have h' := hi y hy
        simp only [List.mem_cons] at h' ⊢
        tauto
    · refine ih keep left lo ?_
      intro y hy
      rcases hi y hy with h'|h'
      · rcases List.mem_cons.mp h' with rfl|h'
        · exact (hx hy).elim
        · exact .inl h'
      · exact .inr h'

-- An isolated difference on a light point can only be hidden by the
-- one erasure. A possible light support thus has at most one exposed
-- point. Enumerate subsets of the unexposed points with this one extra.
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def screen (s : List ℕ) :=
  let b := s.dedup
  let p := exposed (mask s)
  let y := b.filter p
  let z := b.filter fun x => !p x
  (List.range 2).all fun n =>
    (y.sublistsLen n).all fun u => prune (mask s) z u

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma screen_ok {s : List ℕ} (h : screen s = true) {A : Finset ℕ}
    (ha : A ⊆ s.toFinset) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ I, r i ∩ s.toFinset = {x} → i = e) : Clash s.toFinset A e := by
  let p := exposed (mask s)
  let y := s.dedup.filter p
  let z := s.dedup.filter fun x => !p x
  let keep := fun x => decide (x ∈ A)
  let t := z.filter keep
  let u := y.filter keep
  have hu : ∀ x ∈ u, x ∈ A ∧ exposed (mask s) x = true := by
    simp [u,y,keep,p]
  have hle : u.toFinset.card ≤ 1 := by
    by_contra! hbig
    obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp hbig
    obtain ⟨ax,ex⟩ := hu x (List.mem_toFinset.mp hx)
    obtain ⟨ay,ey⟩ := hu y (List.mem_toFinset.mp hy)
    obtain ⟨i,hi,ui⟩ := expose ex
    obtain ⟨j,hj,uj⟩ := expose ey
    rw [light _ ax _ hi ui] at ui
    rw [light _ ay _ hj uj] at uj
    exact hxy (singleton_inj.mp (ui.symm.trans uj))
  have hn : u.Nodup := (List.nodup_dedup _).filter _ |>.filter _
  have len : u.length < 2 := by rw [← List.toFinset_card_of_nodup hn]; omega
  have hy : u ∈ y.sublistsLen u.length := List.mem_sublistsLen.mpr ⟨List.filter_sublist,rfl⟩
  have h1 := List.all_eq_true.mp h u.length (List.mem_range.mpr len)
  have h2 := List.all_eq_true.mp h1 u hy
  refine prune_ok e hc z u h2 (fun x hx => (hu x hx).1) ?_
  intro x hx
  have hx' := List.mem_toFinset.mp (ha hx)
  simp only [z,u,y,List.mem_filter,List.mem_dedup,keep,decide_eq_true_eq]
  cases p x <;> simp [hx,hx']


set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def board (p q : ℕ) := rowList p ++ rowList q

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def indices : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma indices_ok : indices.toFinset = parents ∧ parents ⊆ I := by decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def safeRow (p : ℕ) : Bool :=
  indices.all fun q => decide (q < p) || screen (board p q)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma safe_ok {p q : ℕ} (_hp : p ∈ parents) (hq : q ∈ parents) (hle : p ≤ q)
    (h : safeRow p = true) (A : Finset ℕ) (ha : A ⊆ r p ∪ r q) (hc : 1 < A.card)
    (e : ℕ) (ne : ∀ x ∈ A, ∀ i ∈ I, i ≠ e → r i ∩ (r p ∪ r q) ≠ {x}) : clash e (r p ∪ r q) A := by
  have mem : q ∈ indices := List.mem_toFinset.mp (indices_ok.1.symm ▸ hq)
  have hs := List.all_eq_true.mp h q mem
  simp only [not_lt.mpr hle,decide_false,Bool.false_or] at hs
  have eq : (board p q).toFinset = r p ∪ r q := by
    rw [board,List.toFinset_append];rfl
  rw [← eq] at ha ne ⊢
  exact screen_ok hs ha hc e (fun x hx i hi he => Classical.byContradiction fun h => ne x hx i hi h he)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma sweep_all (h : ∀ p ∈ parents, safeRow p = true) : sweepOK := by
  intro p hp q hq A ha hc e ne
  rcases le_total p q with hle|hle
  · exact safe_ok hp hq hle (h p hp) A ha hc e ne
  · rw [union_comm] at ha ne ⊢
    exact safe_ok hq hp hle (h q hq) A ha hc e ne

end KAO.SweepCert

namespace KAO.PairCert
open Finset SweepCert
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def world : ℕ := 2^171-1
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def selectOne (x y i : ℕ) : Bool :=
  i < 179 && ((rb i &&& (2^x ||| 2^y)) == 2^x || (rb i &&& (2^x ||| 2^y)) == 2^y)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def shrink (m i j : ℕ) :=
  if rb i &&& rb j &&& m = 0 then m &&& (rb i ||| rb j)
  else if rb i &&& rb j = rb i then m &&& (rb i ||| (world ^^^ rb j))
  else m
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def Admits (e x y : ℕ) (T : Finset ℕ) : Prop :=
  ∀ z ∈ T, ∀ i ∈ I, i ≠ e → (r i ∩ {x,y}).card = 1 → ∀ j ∈ I, j ≠ e → (r j ∩ {x,y}).card = 1 →
    fits z (r i) (r j) ∧ fits z (r i ∩ T) (r j ∩ T)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma world_bit {z : ℕ} (hz : z ∈ D) : world.testBit z = true := by
  have h : ∀ a : Fin 171, world.testBit a = true := by decide +kernel
  exact h ⟨z, mem_range.mp hz⟩

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma one_ok {x y i : ℕ} (h : selectOne x y i = true) :
    i ∈ I ∧ (r i ∩ {x,y}).card = 1 := by
  simp only [selectOne, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  have hi : i ∈ I := mem_range.mpr h.1
  refine ⟨hi, ?_⟩
  have aux (a : ℕ) (ha : rb i &&& (2^x ||| 2^y) = 2^a) : r i ∩ {x,y} = {a} := by
    ext z
    have h' := congrArg (fun n : ℕ => n.testBit z) ha
    change (rb i &&& (2^x ||| 2^y)).testBit z = (2^a : ℕ).testBit z at h'
    have hh := congrArg (fun v : Bool => v = true) h'
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Bool.and_eq_true,
       Bool.or_eq_true, decide_eq_true_eq, bit hi, eq_iff_iff] at hh
    simpa only [mem_inter, mem_insert, mem_singleton, eq_comm] using hh
  rcases h.2 with u|u
  · rw [aux x u,card_singleton]
  · rw [aux y u,card_singleton]

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma shrink_ok {T : Finset ℕ} {m i j : ℕ} (ht : T ⊆ D)
    (hi : i ∈ I) (hj : j ∈ I) (hm : ∀ z ∈ T, m.testBit z = true)
    (h : ∀ z ∈ T, fits z (r i) (r j) ∧ fits z (r i ∩ T) (r j ∩ T)) :
    ∀ z ∈ T, (shrink m i j).testBit z = true := by
  intro z hz
  unfold shrink
  split
  · next hd =>
    have ds : Disjoint (r i ∩ T) (r j ∩ T) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      have h' : (rb i &&& rb j &&& m).testBit x = true := by
        simp only [Nat.testBit_and, Bool.and_eq_true, bit hi,bit hj]
        exact ⟨⟨(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩,hm _ (mem_inter.mp hx).2⟩
      simp [hd] at h'
    simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true,bit hi,bit hj]
    refine ⟨hm _ hz,?_⟩
    exact (mem_union.mp ((h z hz).2.1 ds)).imp (fun x => (mem_inter.mp x).1) (fun y => (mem_inter.mp y).1)
  split
  · next he =>
    have hs : r i ⊆ r j := by
      intro x hx
      have hx' : (rb i &&& rb j).testBit x = true := by rw [he,bit hi]; exact hx
      rw [Nat.testBit_and,Bool.and_eq_true,bit hi,bit hj] at hx'
      exact hx'.2
    rcases (h z hz).1.2 hs with h'|h'
    · have hf := Bool.eq_false_iff.mpr (mt (bit hj z).mp h')
      simp [Nat.testBit_and,hm _ hz,Nat.testBit_or,Nat.testBit_xor,world_bit (ht hz),hf]
    · simp [Nat.testBit_and,hm _ hz,Nat.testBit_or,(bit hi z).mpr h']
  exact hm _ hz


set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
/-- Compare disjoint or nested rows separating the two points. -/
def plan (x y : ℕ) :=
  let a := (candidates x).filter (selectOne x y)
  let b := (candidates y).filter (selectOne x y)
  a.zip b ++ a.product b ++ a.product a ++ b.product b

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def attempt (x y e : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], m => m == (2^x ||| 2^y)
  | (i,j)::l, m =>
    m == (2^x ||| 2^y) ||
      attempt x y e l (if e != i && e != j && selectOne x y i && selectOne x y j
        then shrink m i j else m)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def check (x y : ℕ) :=
  (179 :: (candidates x ++ candidates y)).all fun e => attempt x y e (plan x y) world

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma success {e u x y : ℕ} {T : Finset ℕ} (ht : T ⊆ D) (h : Admits e x y T)
    (l : List (ℕ × ℕ)) {m : ℕ} (hm : ∀ z ∈ T, m.testBit z = true)
    (ok : ∀ i j, (i,j) ∈ l → u ≠ i → u ≠ j → e ≠ i ∧ e ≠ j)
    (hc : attempt x y u l m = true) : T ⊆ ({x,y} : Finset ℕ) := by
  have finish (m : ℕ) (hm : ∀ z ∈ T, m.testBit z = true)
      (eq : m = 2^x ||| 2^y) : T ⊆ ({x,y} : Finset ℕ) := by
    intro z hz
    have a := hm z hz
    rw [eq,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,Nat.testBit_two_pow] at a
    simp only [decide_eq_true_eq] at a
    simpa only [mem_insert,mem_singleton,eq_comm] using a
  induction l generalizing m with
  | nil => exact finish m hm (beq_iff_eq.mp hc)
  | cons q l ih =>
    obtain ⟨i,j⟩ := q
    rw [attempt,Bool.or_eq_true] at hc
    rcases hc with solved|go
    · exact finish _ hm (beq_iff_eq.mp solved)
    refine ih ?_ (fun a b mem => ok a b (List.mem_cons_of_mem _ mem)) go
    split
    · next yes =>
      simp only [Bool.and_eq_true,bne_iff_ne] at yes
      obtain ⟨⟨⟨ui,uj⟩,si⟩,sj⟩ := yes
      obtain ⟨ei,ej⟩ := ok _ _ List.mem_cons_self ui uj
      obtain ⟨hi,ix⟩ := one_ok si
      obtain ⟨hj,jx⟩ := one_ok sj
      exact shrink_ok ht hi hj hm fun z hz => h z hz i hi ei.symm ix j hj ej.symm jx
    exact hm

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma checked (x y e : ℕ) {T : Finset ℕ} (ht : T ⊆ D) (h : Admits e x y T)
    (hc : check x y = true) : T ⊆ ({x,y} : Finset ℕ) := by
  let S := candidates x ++ candidates y
  let u := if e ∈ S then e else 179
  have hu : u ∈ 179 :: S := by unfold u; split <;> simp_all only [List.mem_cons,or_true,true_or]
  refine success ht h _ (fun z hz => world_bit (ht hz)) ?_ (List.all_eq_true.mp hc u hu)
  intro i j m ui uj
  by_cases es : e ∈ S
  · simpa [u,es] using And.intro ui uj
  have mem : i ∈ S ∧ j ∈ S := by
    have pr {a b : List ℕ} (h : (i,j) ∈ a.product b) : i ∈ a ∧ j ∈ b := by
      simpa [List.product] using h
    simp only [plan,List.mem_append] at m
    simp only [S,List.mem_append]
    rcases m with inl|inr
    · rcases inl with inl|inr
      · rcases inl with z|p
        · exact ⟨Or.inl (List.mem_filter.mp (List.of_mem_zip z).1).1,
            Or.inr (List.mem_filter.mp (List.of_mem_zip z).2).1⟩
        exact ⟨Or.inl (List.mem_filter.mp (pr p).1).1,Or.inr (List.mem_filter.mp (pr p).2).1⟩
      exact ⟨Or.inl (List.mem_filter.mp (pr inr).1).1,Or.inl (List.mem_filter.mp (pr inr).2).1⟩
    exact ⟨Or.inr (List.mem_filter.mp (pr inr).1).1,Or.inr (List.mem_filter.mp (pr inr).2).1⟩
  exact ⟨fun eq => es (eq.symm ▸ mem.1),fun eq => es (eq.symm ▸ mem.2)⟩
end KAO.PairCert
namespace KAO
open Finset PairCert
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma pairDoneOf (a : ∀ x ∈ D, ∀ y ∈ D, x < y → check x y = true) : pairOK := by
  intro e x hx y hy hne T hz h
  rcases lt_or_gt_of_ne hne with lt|lt
  · exact checked x y e hz h (a _ hx _ hy lt)
  have he : ({y,x} : Finset ℕ) = {x,y} := pair_comm y x
  rw [← he]
  apply checked y x e hz _ (a _ hy _ hx lt)
  unfold Admits
  rw [he]
  exact h
end KAO

namespace KAO
open Finset
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def signed (w a : ℕ) : ℤ :=
  (a % 2^w : ℕ) - (if a % 2^w < 2^(w-1) then 0 else (2^w:ℤ))

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def val (w a i : ℕ) : ℤ := signed w (a >>> (w*i))
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def traceV (w a x : ℕ) : ℤ := ∑ i ∈ pts x, val w a i

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma expand (d : ℕ → ℝ) (u : ℕ → ℤ) :
    (∑ i ∈ I, (u i : ℝ) * ∑ x ∈ r i, d x) =
      ∑ x ∈ D, ((∑ i ∈ pts x, u i : ℤ) : ℝ) * d x := by
  have eq (i) (hi : i ∈ I) : (∑ x ∈ r i, d x) =
      ∑ x ∈ D, if x ∈ r i then d x else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr (rowOK i hi).1]
  calc
    _ = ∑ i ∈ I, ∑ x ∈ D, if x ∈ r i then (u i : ℝ) * d x else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [eq i hi,mul_sum]
      simp [mul_ite]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      rw [← ptsOK x hx, Int.cast_sum, sum_mul, sum_filter]

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma signSum (d : ℕ → ℝ) {i} (hi : i ∈ I) :
    sc d (r i) = (∑ x ∈ D, d x) - 2 * ∑ x ∈ r i, d x := by
  have eq (x) : (if x ∈ r i then -d x else d x) =
      d x - 2*(if x ∈ r i then d x else 0) := by split <;> ring
  unfold sc
  simp_rw [eq]
  rw [sum_sub_distrib,← mul_sum,sum_ite_mem,inter_eq_right.mpr (rowOK i hi).1]

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma weighted (d : ℕ → ℝ) (u : ℕ → ℤ) :
    (∑ i ∈ I, (u i : ℝ) * sc d (r i)) =
      ∑ x ∈ D, (((∑ i ∈ I, u i) - 2 * ∑ i ∈ pts x, u i : ℤ) : ℝ) * d x := by
  calc
    _ = ∑ i ∈ I, ((u i : ℝ)*(∑ x ∈ D, d x) - 2 * ((u i : ℝ)* ∑ x ∈ r i, d x)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [signSum d hi]
      ring
    _ = _ := by
      rw [sum_sub_distrib,← mul_sum,expand,← sum_mul, mul_sum,mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x hx => ?_
      push_cast
      ring

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
abbrev Pivot := ℕ × ℕ × ℕ
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
/-- Each pivot stores a point, a bit width and packed signed multipliers of the row sums. -/
def planP : List Pivot := [
(76,12,0x3000005a03ce5c12a26613dd94d48d2211c07cfef001f750c30f6fa9fb00eafac035000fc71100c31fa2df134178f38e4fe52c58db4df8020f36fe4010f2df26efd0cb2a614d06b15ff7d000023096024fad086ef60ea000fab25ff5d0c1feadacba1ab7b71f50ff3e3a0190b60980e2d6ecf10000080d308f05803afb5fc701b03a234157333e10ef2ee7ff4f9af2c01e1021a00f8fd7d82d9fff71fdd970f7119dc7ee30c7c9721ee5b0c2bfaeabd9ff7eee4150b080f8111e50cfc0a31bed4f0b51ba121f8bf9301a148001051eac1fbd7bf5e06df09da90d7173e1fe5705a1ec000f172c1ed2062f6d000e870ea1ed002000d9de90f58f69f89f924d61eaff836301b08ee6519e050ee4),
(85,12,0x5800005a04ce2410a2b6195decd70d4a144094007019f950ab0e6fc9f880faf8406d000fbf1100ab21a2bf144160f78e4fe2ac10d5cdb0f80ea6f6cfc8eb5f46eed10b31e1cd0a318ff9d00003b0b6ff4f2d076efe0da000f932dff15071f92cc4b31a6faf1ef0f83dbaff108e0900bad76d110000080c3057030052fadfef04b04a27c0ff2f3de8f3aec7fd4f82f3cffe10a1a80f8ff7daad7ffe71f5d3711f159da7ed3147c0724ee13072bb2e8bd9ff76ee4190a880d80a9eb0d241131cede706d1da149fc3f3b00a1a0039071dfc1cbce3f6e0b5f69d810af18bdcfe6f08a1c4000ec7299ec204af65000e8f10224509a000d6de58f58f99f9101252623200033b00b06ee6d1a6068eb4),
(19,12,0xfa8000fa6fb41dcef6d4ae6b2142902b6ebcf6cff9fe706bf55f1a037078f0607cf93000041ef0f55de6d41ebcea00881b11d63f02a4250fec0c6000fa40b70ba113ef5ce2e33f5de71063000fc5f4a00c0d3f8a102f2600006dd210ebf8f06e33c4cf59150f11007d24600ff72f70f4628a2ef000ff8f3dfa9fd0fae053011fb5fb6d84f01d0d2180c613902c07e0c4002ef6e58f08009256281019e0b2c9ee1ea725912deb93f9db21edf8e44e17526108a11ce70578f28f571502dceede32219f93e26eb703d0c5ff6e6005bf8f170e3531d092f4b09727ff51e75231191f76e3c000139d6713efb609b000171efedbbffa0002931a80a806706ffeeadadce000cc5ff5f92193e5af9814c),
(165,14,0x1220000144042b9720f5899215ff84edabb62611d0206002c04df9b42790d1bf23f9b837af9681670003f1b0f582791df09fb1218506f7bb9e9e5fb202dadb7dc0193d48000012af5bfd4ef0b43992bb0625089c57ffa24000031c27affbbd5506b3c520c70000fa1ca05f38c1c9fab34f0bbdec23b877c6cfa17826ff7c21208102b2db4b557000001c0b1c15f031811cfb7ffab03cc10623103cf2b2788ef41bbabfde3e4af4d000e0ee05f00ddbfcdde0b711fecc711d8cc3f112cf7a3ef2444dc82c82ce5041cec2c3ad9dd8fe14f000578b28031e0a97b08d66039719cb81106d4696121fefff5c4032167bedb061faf81a4f52bf7b025df68f71b0a4c577e14fa5307386700003bc925cfb920463dd70003ac90e407f30000000db6fa2ef68be75f9affee49587b80000bbf00c419ce93c5ec059bb76),
(100,9,0x3c001006ee0486b20f2353a51985c2c160207047fff78afb61d007dc32062216c4820f9edb896acde8c03e70005fdbedea0a50c580b907e80006077f3d30578c3400f39c39ffbeadb26b2196773cba0000342a13d0e7001fb097ffea09f97e0180931874c7b0f3f2fe3ecef7e04e440e01359b4fa8f322291de87a643ae96b660bb172b47e2ef0ea4a1c0378f363d21737fa45187f3b2111ffb839c82161bcc2105e481439d0f4c423500720afd3fd79c01db159600000cfee7d3f6fb8699c54001c80a10e210023cd),
(66,7,0x1f007cf647c65d80c70ee9ebaf5f1e7cff05d4774000be83e9bfd7dfe485a1305800401e408115d6ee8f5bc000f7e43930823e00119070924ad9b468205980007eff2c50003001047c0207d7bd1fb793083c2851013c7101f068c07dcd76de546e757b09014228d890dc9afc0bfca6be200471ebfc5f7e42ba0de87c276e6740f82e0bbfc004b9090e18004edac0002a482fc01ca86d01a7f801bc7e0b),
(54,5,0x1784443109108c6383c010346003bbdebbb27c42f780200884008820008018336c7bc0f1396b537fe8b80073dc0101edf342184840ef3f0f3e007bdec110406fc210badc7c3c20f3d10bbdc208613afe00bc5fe102ef0436739af281606300d000500800100081283e0701c08402),
(82,5,0xf1b56a781fd7000080440001e0037bdeb7b004c6418020000016b40f03c0e88a821bc005802128e72908200000318000801ceff9ad87a509be21000007bcae651af787376c6240561269210009eb707cf081ff9b02fa81d013c2208800280400005f68003085c17b3c068020efc0),
(140,5,0xf68c84001f51bdee83dcf005e0006529865e775ad681e008000189e070000f062208401200217339df80000040e7002080420fc041847dff03ce784240014226caf0867c17e0c77fff1b7f2039e5082607bdf0911e1e341e0086d5806060181001b21800d001cf78e201000f8c9e),
(134,3,0x1c9200240000000000000ffffc004000000000000007ffbfe00000000000000000000000007039001e00fc0078e002000380081f8001c001c7000240000048000000),
(142,6,0x2002f7421237eeb848908200407cf06f4003f105311148ef4deccb203c005000f8d508081f800bc202286100012f440328a293bf7603e140cb30030be00403d0073432f6fb6ff6d7924c440eae111a521390cea8fe01ab9ebbf4b9c0242c864020510fee431ca3b62acd04fb61cfcac24e0321b203d03824e000bf8036fbe70a00e000e48276),
(79,5,0x70863040128c00003fdf87e00006219443ff7bbdf01f00400010a1080000f83f080200180006f39d7fff07c20e7001f8002080241805e0743def8422003a1174608008c0fffdff9ff933f107a23080407fe1084de16ba1ff842eec220681c0001d11000e781ff80e20101ff887e),
(168,4,0xf0f120df124ceff0fff1e00001fddff222523010e001ecd0f1000efde000d2f0365631400f02200e1001111e0e3122111fed0330e4df2f13c3f63f11e40ff3fe00cf030edf3f43f02fb54ec01e30101dd00420300bd0e0f1ef2),
(83,5,0x78002081e00849d701ef801e27800000a1f802120c04f0800073c0003de100000fbfef7800f789e008e538804003c000000d880218444fffe3080600001ef00801045a10827e7c20217a10783f0788000bfe078c3df802f8881003da40bde003c60001fe7800100020037e0001e0fc02),
(102,2,0x40000000000000000003c00010000001500000000c0c150000000350000003300011000100000004003000c),
(161,4,0xfe22200f3200000ff0f000ff0000fefefe000100012fff000000000002f00eccc1100010ff00100ffff0111fff00001110fe00e3eff1e100efff02d010ef200100f010201ef00f01e0100e0d00001200f10000400101f10f),
(7,3,0x1c9200240000000000000ffffc00400000000000000401ffe00000000000000000000000007039001e00fc00780002000380081f8009c001c7000240000008000000),
(87,3,0x200002fc700703800f000440e001f8009240000000e08007e40000fc0e000012480080092000073c2c000b80302010000110002101ff608001000c001c0008040e07),
(92,3,0x7fe07fc020000003ffbf2092401c0000000e080001c0040000000480200e402492080000011cf03e7c82891c1010e0800f23824f0bf400041001fc0000000180fc0),
(11,2,0xfff00000000000000000000000000000000000030000000000000000003000000010000000000),
(127,4,0xf11100011000001001000010000efefff00020000f000000000000001000f000f00000011000000000ffff111000000000f00f101010000fe110100f010101000e00010ffe00122c0000f0f00002100000000000f001f00),
(108,3,0x70000493c0000180001000000e071c0e00000000000000040480207e3f24800003fe38007e072010100011d70002070002012780390001c0000040000181e01),
(116,4,0xff000f0012000f00f0000000f000deff0f010200100ff00001ffff0010f00000000000000000000f000ff0f112000000f000ff02f0ff100e0d001110f0ff0010f0e00f00ffeff121c10e000e010021000101000000001f00),
(39,2,0x54000000000000000040000000400000000000000000c0),
(157,2,0x40000000000000000000000013000000000000000c4c15000000001c0000034000013d0100000000000000c),
(133,3,0x70093fe0000000000000400082400080012400000000000000000001c000000000020003ffc100824120023800003a1c00070080401c00381c80001c01c0000040001),
(164,2,0xc000000014000030000040000000000400000000001000000005000003d000000000c0000000),
(126,3,0x27fe41d800492000080004490401c0e01240000000e08000000000000e000001c000000000100e3c1e012401f8009e002080380493ff4010421c0fc01c0000000000),
(48,2,0x5000000000000000000004000400000000100000000000003000),
(78,3,0x20724003fe00078048000200000007e00036d800000000000001c7207fbf007ff82510381c9c37007030e4003f038e01180e0803e08600704000004200000107f),
(86,2,0xfc00001c000000000100100100001000300000003000c0541c03300000000c01c4c0005c410000000000003),
(60,3,0x1c9200240000000000000ffffc00400000000000000401c0000000000000000000000000007039009e00fc00400002000380081f8009c001c7000240000000000000),
(42,2,0xf000000000000000000000000000000000000000000000030000000c0000000000000001000000000000),
(150,3,0x3fe00e00001000000000fc000004000004007ffc0000000000000000000007000078000e01fc81ff000180000000e000381f8038008c47040000200001000000000),
(69,2,0x54000000d000000000004000ff000000000000c00000000c1c01d000c000100003400031330000001000000),
(63,2,0x3ff0000000c00c000000000000000000c0000000000000100),
(130,3,0x400000000400000000000000000000000000000000000000001c0000007011200000000000000000000000001000000000008000000000000000000007),
(45,2,0x154000000004000400004000000000000000000000030),
(109,2,0x1000000f000100000000000000000000000000c0000000000300000000c000c00c000004000000000),
(146,2,0x10001003000001100000000000000000000000000000400000001100000000000000000030000000),
(114,3,0x7000000000038008000200000007e0003ffc0000000000000007200000000001240e001c8e3f20003800003f0000001c0e08007087000000000041000000038),
(33,2,0xfc00000000000000000000000000000000000000000000000003300000000c0000c00000010000000000000),
(91,2,0x315000000000000000010000ff00000000000000000000004000c000c00101000300003130c000001000000),
(3,2,0xff00000000000000000000000000c000c000000003000031300000001000000),
(144,2,0x3f0400000000f000001400030000000000000000004000300000103000300130000c00c0040040c0000000),
(72,2,0x3f000000000000000000000000000000000000000000000c00000000003030000000000004000000000000),
(152,3,0x380000000000000000000000001f800000004000000000000000000000000000004000000000018800000000003f0000000000001f9000000000200000000000),
(95,3,0x1c0000000000000000000fc00000400000000000000000000000000000000000000000000000000000001c0078000000038000038009c00000000200000000000000),
(169,2,0x1000000000000000c000000003010000000000000000540001c0000000000010000000400000000000003),
(151,2,0xc0030000c00c0000400003f00000000000040040000000054000c34000000f00004000000400000010000003),
(51,2,0x3c000010000000000000000c0000000000300000000f000001700000000040000000),
(103,2,0x3000000000040000000000000000003000000000001c000000000000000000000000000000),
(145,2,0x10030000000000000000040000000000000c00000010c000001c000034000000000000000000000000000),
(111,2,0x3000c000c0000000000000000000000000041000000000000034000000000000000000000000000000000),
(143,2,0x40000000000040000000000000003000000000000000000000003d00000000000000000000),
(105,2,0x100000003400000000000000000000f4000000000000000),
(163,2,0x100000000000000000034000000034000000000000000000000000000),
(123,2,0x3fc0000300000001000000000000000000040001500000000300000003003d1000130010000000000c),
(162,2,0x30003fc00000c0000040000000000000000000001000000000000300000000c00003d00300100000000000),
(132,2,0x30000000000000400000000000004000000000000000000000000000000000000000000000000000),
(141,2,0xc0030000000c0000400003f00000000000000040000000000000c34000000f00000000000000000010000000),
(153,2,0x400000000000000000000300000000000000000fc00000000000000000c000000c00000000000001),
(148,2,0x140000000010000300000000000000000010000000110000000000000000c0000000),
(129,2,0x15403000001000000000000000000000000000015000000001000000004000c400110030000000000c),
(15,2,0x3f0000000000000000000004c003000000000000004),
(81,2,0x100000003400000000000000003d00000000000000),
(131,2,0x40000000000000000000000000000000000000000000000000000000000000000000003d00000000000000),
(36,2,0x3f00000000000000000000000000000c00000000f00000000000000000010000000),
(119,2,0x10000000000000000000000000c034000000000000000000000000000000000000),
(57,2,0x103000000000000000000000340000000000000000000000000000000000),
(99,2,0x400000000000000000000000000000000000000000000003400000000000000000000000000000000000000),
(117,2,0x100000000000000000000000000000000000000c000000000000000000000000000000000000000),
(97,2,0xc0000000000000000000000000001000000000000000000000000000000000000000000000),
(158,2,0x1000000000000000000000000000000000000000000000000000000000000000),
(167,2,0x40000000000000000000000000000000000000000000000000000000),
(94,2,0x100000000000000000000000000000000000000000000),
(147,2,0x4000000000000000000000000000000000000000340000000000000000000000000000000000000),
(149,2,0x15400000000000c0000000000000000000000000000000000100000000400001700100300000000000),
(104,2,0x15400000000000000000000000000000000c0000000000000100000001001700000100300000000000),
(110,2,0xc00000054000000001c00000004000000400000000000003),
(96,2,0xc000000005000000000000000000000000000000000000000001000000010000400400000c000000000),
(166,2,0x3000000005000000000000000000000000000000000000000001000000004000400400000c000000000),
(159,2,0x3000000000000000140000000000000000000000000000000010000000050000000000000000c0000000),
(98,2,0x140000300000000000000000000000000010000000050000000000000000c0000000),
(128,2,0x30000000c0000400000000000000000000040000000000000034000000000000000000000000000000000),
(155,2,0x30000000000000000010000000000000000000340000000000000000000000000000000000),
(27,2,0x3fc0000000000000000000000000000000000000000000000300000000c00000000300100000000000),
(106,2,0x1000000000000000000000000000000000000003040000000000000000000000000000000000000000),
(170,2,0x4000000000000000000000000000000000000000003400000000000000000000000000000),
(122,2,0x10000000000000000000003400000000000000000000000000),
(89,2,0x40003400000000000000000000000000000000000000),
(88,2,0x10000000000034000000000000000000000000000000),
(135,2,0x10000000000000c00000000000000000000000000000000000000000000000000000000000000000),
(21,2,0xfc00000000000000000c000000c00000000000001),
(77,2,0xc10000000000000000000000000000000000000000),
(115,2,0x3000000000000000000000000000000000040000000000000034000000000000000000000000000000000),
(125,2,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
(107,2,0x400000000000000000000000000000000000000000000000000000000000000000000000000000000),
(90,2,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000),
(139,2,0x40000000000000000000000000000000000000000000000000000000000000000000000000000000),
(112,2,0x1000000000000000000000000000000000000000000000000000000000000000000000000000),
(124,2,0x400000000000000000000000000000000000000000000000000000000000000000000000000),
(136,2,0x100000000000000000000000000000000000000000000000000000000000000000000000),
(30,2,0x3c00000000000000000000000000000000300000000f000000000000000040000000),
(121,2,0x10000000000000000000000000000000000000000000000000000000000000000000),
(120,2,0x4000000000000000000000000000000000000000000000000000000000000000000),
(137,2,0x4000000000000000000000000000000000000000000000000000000000000),
(154,2,0x40000000000000000000000000000000000000000000000000000000000),
(80,2,0x4000000000000000000000000000000000000000),
(93,2,0x5000300000000000000000000000000000000000001000000004000400400000c000000000),
(18,2,0x1700000000000000000000),
(14,2,0x5c000000000000000000),
(10,2,0x1700000000000000000),
(6,2,0x5c000000000000000),
(2,2,0x1700000000000000),
(84,2,0x10c0000000000000000000000000000000000000000),
(73,2,0x1c00000000000000000000000000000000000000),
(70,2,0x1c0000000000000000000000000000000000000),
(67,2,0x1c000000000000000000000000000000000000),
(64,2,0x1c00000000000000000000000000000000000),
(61,2,0x1c0000000000000000000000000000000000),
(58,2,0x1c000000000000000000000000000000000),
(55,2,0x1c00000000000000000000000000000000),
(52,2,0x1c0000000000000000000000000000000),
(24,2,0xf00000000000000000000000000000000000000000300000000c000c00c000004000000000),
(49,2,0x1c000000000000000000000000000000),
(46,2,0x1c00000000000000000000000000000),
(43,2,0x1c0000000000000000000000000000),
(40,2,0x1c000000000000000000000000000),
(37,2,0x1c00000000000000000000000000),
(34,2,0x1c0000000000000000000000000),
(31,2,0x1c000000000000000000000000),
(28,2,0x1c00000000000000000000000),
(25,2,0x1c0000000000000000000000),
(22,2,0x1c000000000000000000000),
(113,2,0x40000000000000000000000000000000000000000000000000000000000000000000000000000),
(101,2,0x40000000000000000000000000000000000000000000000000000000000000000000000000),
(156,2,0x10000000000000000000000000000000000000000000000000000000000000000000000000),
(160,2,0x1000000000000000000000000000000000000000000000000000000000000000000),
(118,2,0x400000000000000000000000000000000000000000000000000000000000000000),
(138,2,0x1000000000000000000000000000000000000000000000000000000000),
(74,2,0x400000000000000000000000000000000000000000),
(75,2,0x40000000000000000000000000000000000000000),
(17,2,0x1000000000000000000000),
(13,2,0x40000000000000000000),
(9,2,0x1000000000000000000),
(5,2,0x40000000000000000),
(1,2,0x1000000000000000),
(71,2,0x400000000000000000000000000000000000000),
(68,2,0x40000000000000000000000000000000000000),
(65,2,0x4000000000000000000000000000000000000),
(62,2,0x400000000000000000000000000000000000),
(59,2,0x40000000000000000000000000000000000),
(56,2,0x4000000000000000000000000000000000),
(53,2,0x400000000000000000000000000000000),
(50,2,0x40000000000000000000000000000000),
(47,2,0x4000000000000000000000000000000),
(44,2,0x400000000000000000000000000000),
(41,2,0x40000000000000000000000000000),
(38,2,0x4000000000000000000000000000),
(35,2,0x400000000000000000000000000),
(32,2,0x40000000000000000000000000),
(29,2,0x4000000000000000000000000),
(26,2,0x400000000000000000000000),
(23,2,0x40000000000000000000000),
(20,2,0x4000000000000000000000),
(16,2,0x100000000000000000000),
(12,2,0x4000000000000000000),
(8,2,0x100000000000000000),
(4,2,0x4000000000000000),
(0,2,0x100000000000000)]

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def checkedP : List Pivot → Bool
  | [] => true
  | (x,w,a)::rest =>
    traceV w a x != 0 && rest.all (fun t => traceV w a t.1 == 0) && checkedP rest

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma pivotsWork (d : ℕ → ℝ) (raw : ∀ i ∈ I, ∑ x ∈ r i, d x = 0)
    (l : List Pivot) (good : checkedP l = true)
    (away : ∀ y ∈ D, y ∉ l.map Prod.fst → d y = 0) : ∀ y ∈ D, d y = 0 := by
  induction l with
  | nil => simpa using away
  | cons t l ih =>
    obtain ⟨x,w,a⟩ := t
    simp only [checkedP,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] at good
    apply ih good.2
    intro y hy miss
    by_cases yx : y = x
    · subst y
      have z := expand d (val w a)
      rw [sum_eq_zero (fun i hi => by rw [raw i hi,mul_zero])] at z
      change 0 = ∑ y ∈ D, (traceV w a y : ℝ) * d y at z
      rw [sum_eq_single_of_mem x hy] at z
      · exact (mul_eq_zero.mp z.symm).resolve_left (by exact_mod_cast good.1.1)
      intro y hy' ne
      by_cases found : y ∈ l.map Prod.fst
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp found
        rw [good.1.2 _ hv,Int.cast_zero,zero_mul]
      rw [away y hy' (by simp [ne,found]),mul_zero]
    exact away y hy (by simp [yx,miss])

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def massV (i : ℕ) : ℤ := if i < 28 then 1 else 0
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma massOK : ∀ x ∈ D, (∑ i ∈ I, massV i) - 2 * (∑ i ∈ pts x, massV i) = 22 := by
  decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma pivOK : checkedP planP = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma spanOK : ∀ x ∈ D, x ∈ planP.map Prod.fst := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma linearOK (d : ℕ → ℝ) (z : ∀ i ∈ I, sc d (r i) = 0) :
    ∀ x ∈ D, d x = 0 := by
  have m := weighted d massV
  rw [sum_eq_zero (fun i hi => by rw [z i hi,mul_zero])] at m
  have dz : (∑ x ∈ D, d x) = 0 := by
    have e : 0 = (22:ℝ) * ∑ x ∈ D, d x := by
      rw [m,mul_sum]
      exact sum_congr rfl fun x hx => by rw [massOK x hx];norm_num
    exact (mul_eq_zero.mp e.symm).resolve_left (by norm_num)
  refine pivotsWork d ?_ planP pivOK (fun x hx out => (out (spanOK x hx)).elim)
  intro i hi
  have hk := z i hi
  rw [signSum d hi,dz] at hk
  linarith

end KAO
/- Adapted from the Wedge and Lanes modules in fyyyaug’s JD05 proof.
Four choices encode the extra vanishing constraints from containment. -/
/- SPDX-License-Identifier: Apache-2.0
   The angular tests below use a five-dimensional variant of the
   four-dimensional method in Je01 (SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365).
   The last coordinate is reserved for a possible extra equation. -/
namespace KAO

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
abbrev GVec := Fin 5 → ℤ
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def mkV (a b c d e : ℤ) : GVec :=
  fun i => match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def bil (a b : GVec) := a 0*b 0 + a 1*b 1 + a 2*b 2 + a 3*b 3 + a 4*b 4
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def minor (a b c : GVec) (i j k : Fin 5) : ℤ :=
  a i*(b j*c k - b k*c j) - a j*(b i*c k - b k*c i) + a k*(b i*c j - b j*c i)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def cofac (a b c d : GVec) (i j k l : Fin 5) : ℤ :=
  a i*minor b c d j k l - a j*minor b c d i k l +
  a k*minor b c d i j l - a l*minor b c d i j k
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def normal (a b c d : GVec) : GVec :=
  mkV (cofac a b c d 1 2 3 4) (-cofac a b c d 0 2 3 4) (cofac a b c d 0 1 3 4) (-cofac a b c d 0 1 2 4) (cofac a b c d 0 1 2 3)

open Finset

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def extra (o : Fin 4) : ℕ := if o = 1 then 94 else if o = 2 then 99 else if o = 3 then 106 else 171
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def v0 := val 29 0x7e322103f651641ee320940220b9c0bcae763a211a29b96038cf18a2cd0fca10a09b722205092524e44b6ac7a53b9e3e471b3dfdeeba209642457bc9009bca26f580b066b209c0870799014d019e073000abf4afde710000e03d3bf02b0aff8ac63de902925f0ac1257e17e53fef69a0714b2a08102cfaf85a46e4864a6af01e56c34116b38c3f2975000cf548cfd43e6479e1510015f17741141d7c10ee62579a678db6438359d7b773a0226c6b7d60b7782ebaf0dfffd6ecfff06e90043d4e3b65f331e2a72aae87642e7ad5dd73d3f5857ffffed7064a176f17f385431d6295ee791f2058ba220cf40d21011c1449943d2e42cf6b1015fea03e553acc29b00d4e7bfb09706c5fb37b6bc21cac45241ce9a6e0ee31e080000261ffe6ae0f8b498b7fff3db801ad68010634940b205a50773d73826d17ac0914154e2f0da4736027bb4909c0c2912a000e0293207e2d43808ebd5007fdea00d44862006760a3caa5289d067440e455d3803309668b220648474289e025151f6f93a0c4706731de34d7cefa118e90d78873be99362de4fd94e2b94a276d471070540c5ade0088c43a0ad8a0cd2a458213135c19e2b1c079dacc780cbb40f5df1e1e3032b0ef734890a854d80987d531f8843e6cc8816e0f0313fbdd56c55cdf9114f3d548905e4689bdef124dfac8b14f1893ce76a7054bca3e00417912d8da19d4b0d55185876d7e51f3b78aa06cf6691084fb27f53fd1db1f91f628832e710d224ebc1452e9b9576c8f3d0051021926433379ac8112ca46ee484237caec973c93e245fcbf959dab493b6c30e9f3e51088de791fd2186d48e0283150be63460c20d0b64f6ece5efc66895ac5b1b1dbf1ceb6095a4e967273b23bb01391c41063e0f4b816705ab6fbbf99a6c093416a
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def v1 := val 30 0x3f32c3e0ff8dda83e3e2f88ff24b2c062d02d0e6de5ea36410818ee4991d0ae41f10313f3980c6e5c68e8376743d9c1b30fcfcf07006195840bdc4c53d08e8ccf295db6023a0aa408930403c810fc806b914c00422914fe2df6001130a7cf2ea550bd34532ee120592b3f3537eef61714bb23da0212d9bc0083f313c192e7d20e2ef360213b544081bf460fe3615002a5f7b800a5c343f0393200b071bd034299a410961603c60abacd540dfe3b262cf4fee72333cd876fc0bb58633ffff558fe8b3093f7d6790f3c1eff3e16e040ed3e4b100a0e764f077382bffff122061dbebb7f872fe0762e36bc61fc0a01f418386185dd644761a11547cd3c4859739012935a0fc59c6b0614ad08ed75be9397a3158e5c690039e772e82955c4e0bd67584fffffc9bfe76866f5d8f04be9e25a2fc712298042640806898050329877c045511b3f875908de9097c390f823cc949f9306956ee00fe9d720455c8bc00948840173b6400d5a0223f3ed210ed0e6f238b01ec0e4889d80211cb142e0178a09a0f9bc0156080b646ead61f3ef273c4cb6dcf399e290806bb3c03e17163c7c123c316a0373637af9818c370b3c425c083fbb2a2062091cc1c77f7a02e898980e2ff7f3ba45d8c48ab7e03c2aeea0e8bb2c28772548034ac8743e6ea80cd1ca5260ad2293cf45c6fd38f051c8f132aaa83655178f8a251b3ed79588f0386d63ccc4dd0f52257104b43930da5439b07c15f2c1512ee43ea7068010d660109e7bd46f56e2f7381144182263e38886eb374f402b1a36e4837cef36f8effe5f137be36eb7c0c92543e75ab28fd4aa7afed701aec0e6d055da0eab8f4dd4bcff1d9678fbc932cf188b403c11395bbf7c0198c17c8c53f52b13f7e97badda3e8304f5028723fe03766ee1cda47eac4b40784bb6b30c3897bf5c1d113ebd23f0c0af3d4b
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def v2 := val 27 0x3ff000206fa0045274cf395d1002c1fa3f01f967ad9734f45fbcc57ae9e0918cc81029c5c1321b5010ee9a0426cc1054f15e08e60ade6f7f68091d4a069f92efa0e901e784cb3d980847c85176f794b000095c4b6f1b247119142e37da697b704ab737e006a25258f5dda21fc67d881e9e9e097017007b6071e3a42c3f4b880030a95404657b032d9d002fa4a308458f2fc57589f4b03abd81fea030a8e6f2cdc95c72df0bf979340001a62fa45279eb933d86dacdb0f26a64167dee46a06bcbbce1ea7fffa28fe5f265ee54eaba7d3bf7535456f0fa549ed1218020555f0be0df20d175bc0de5780338eed056700c1a20bdc30dcad080c5f8065005c2e14e088534f7bfffeac7f50e88f5a1a65d3a346bbfc784710bd6cebe4dede9f854ba4004572a8f0cf263f71f28a7cb88cfad0a452c005cc97808aa1cbe3a84c0357b4efe6c995e0c0c9bad4ace76bc8e004752a00d8e1d3fed60e039a202fba10d5d7c0338247d897fee032e71e89c21a5ec89af2dc7f8003211e25a5fc708102f7155032d9fc0ef8259efe0ea9408d6077acde4196a56df7a417892a0787a79990e743c2c40e3080d5b2f47b5043a1b874886205d0bd59d3b7b448ccf7128ec0b9412012413d7c2588cfcc9de43461e702edc0f086336805f82141bf6eab655c1301e6f44276dedc2c0cbdb82d999114e5b8e205d35f77df50449ba60042bc6f43b657e4abef74416e4f70c1c7eb53c0fe989fc7f38b758d1a51507485efec938c7c63b03f9ed96d02122e202003affa426cec43f5bff1c0a2181c9bf64cd5fed9f5f7d6230376779a17dcb84e82c700ff678c83c43d93fdaf124fe53ce3
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def v3 := val 29 0x7f0fb8000639cc1f948118fcdd3c809694a43b32e471c196388f0bfb6e15196040b3c07005902598f28f3687d6e54c0049e7a8066038c0a8e6ae7a210693d85359012465cc0513d907b2f0f601b2d9600609a3c00aa280037fbed3ba24471e2aabfce29c68866c35433b0257d1d0380580bf3ce00c39535051799705daaa001a77e480a9d2c00065e10019aa3e804f88a802fd7d0039c96381ac7c9a0bba8a77a0a2a937684991e47afbcfc345d277f2505022940e800014f8fdd2cee7e0a0f83f1d3ec40146d8ef69213d069732ebc34f1a1fffefd8045a13e7319b43003672d1e0ac118fe19b120815aff0d55cdd88a5ab343970a4602a648800097d482a08998f7b215678d616a3ccc3b41e08189828db24418ea5eb3ffffa99fee728cf600d787b8da603e7b1f59f4f153800d429e038ed3d3f9f1949f25f218e3ddaf874dcbdd3417f3883060a000d2c27c06e72153fc66d600bb4c5009d9b247d46e583b5252f1cbb5f20ec578b003d45b308b40fb03c27d140033b006f5c70d064ab169ea36d14f1085a60e09bb502d5d9adebafbd428a921a711c1620565ba89ebf16d8333eabc0863e310991f48c11b89e810138317919ad48fa5f481eb7f060e92e51c0e964900cbb21a1f1f01c4e3a7d0415a171d3d31d939d11c198f2ee6ac05a91f5bee68409f5963d8f34a80c7df8237beb2c1d82b4cdd0e4f72b20d2098101e578c1f9a66ee1500c56113e0413c573ca9deccdf6136d1d00c48b133e99a1f1c904a82eec2086fd288e8709b63f3f8c6625e743252f9da00a7aee0d9a0c9aea9e31ab92ed543627b344f4bdda501b1102b1480f446b7de23f2bf489c87f5af430fe455c66c1d7d2ba9c6065f39d4a6dc03cec7b10ea4bd00ea3505460f4ec7e24d7b3726abff2a23d
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def v4 := val 1 0x0
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def v5 := val 18 0x42000003aaecfcd23c4883ad3002943d3591b98561c17c5c240208248e724b8b8efa59b422abadd2c63ee84834ecc077a3b266000005c62fc383bb2adaeb2d532e0763891000840a752fe7f1075002d63f7100370024f4ffbe3e0600cbd8341413f5bf01ac16533336fe16b383216b580000f91ab5134d67e3e076d5553e2f4fa330000012b6814320425b5f8ef6133f1e842739268242cb8906010d293f2c0bf78147403f43eadc18e10662e00003f870e162b9452fd143ceacfd19bee62fc5e86e2cf7d606342e6328b160076f038a229563e1ec009a004a4d7a73424001e4005c2486738ab21560bb05613508b302cb57948e2fbda91ce21090afca4411eb5e9c39cb0715af8ac82864069e064603d5c3af90001b8bc602b923a7ea38d911ad2ef59b2f2cc813bda1a28e2bbb6cdfdc36a8e3f5b8c8681cae8833af4c93a976035f899bedf10b1fca1c6c82c42cf3b2ef68f00aece6d97ce746a7f5c1c71a1f00ac0c0dd85df95a1ee31fc02b22f04458bf97ec59e9e44a41d27b7f7ef377e84ef3115fce97d3efeccc77d4ffcc2c48a3
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def v6 := val 20 0x11e00000006bc400058ea898182e41f6bc0be02d6a48cf7d0cea9413c98073d805c360292af90320bd7e0dcdcfb23af93600e8e4f9eb8ff8b200000ff1a608820080fe1a284294160cc880dcb0ef8b0e2df6eb9f4cdaf0e3e08e27b008c40fc9dc065680b9a0fd2e2f41bcee5020a6ce2543c167220150e0f216f3d02000000053e0249c0ace8051620ebfcfda5c0c26400000f968e1ad16f66420ad2afc564e7b38c276ab5486c050af9ba00355ee85041031a1665c168f016294dd08cd7b0a00000fe95008a9e03876013f0fc404f6f32f1b26f926efc9841d488166462ea5ee8320f0434ef1e6fbf08f8a44ec2b8ffd6c0e6d41c040181b0f2fc6d4554e1696fe8061f202e59460b3860bb9ae1e26fa7be08626d4bc62236ce79ee0e6d4c7a84eaa0ee7996f55acf20e80d520c00500e2301094ae25a0d565807e3e257acd4c7608d321a2840b56af414e0431e076c40db5004faa06f4af46b82132ee562eeadec040e2f67fadc33a053461bbdedfb16dca460874423838122c1063074116b008b514bd50a8a3122c101767242a52872307815122c1ed103fb0e10a231fd7fb0c73b097b55675d2d72507e71429ff196af23f8dfc2532ac2d19a6102829
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def v7 := val 13 0x7e80001f4cfc40d23b59b34ec31360ae05bcee47c20045ffe08b79ebc280ae05078b0151f9600001cbbc1e7ae065d0bb31d100c80d886b875024c104058049419c0b8094c1b410379ab569d66f95750820c000fdd7b53f700a6f7a0853c580000556d0828de7e01612a117ca9248f058003438cfe77a53da1e3c4122478001ff0f2d7b8bea1f8c04b0dcbf95f8cdcc754b3343e010e08c80300cc0d47f135f99c0d8801489f84c200970189a5e12ee711c8475e723696f10695e7c4060aa8f8410411c75813e1e10eef0d81211ebae42158bd2dc8cedf03a81b5ccceb873fbebc5a8e051428289f260f71ebbca5d1a1e10d4b899c28e41f956e03edfddff6a7907f75d57e2a72ffc830a4fd8fba7db1eb8f57e5af8afe49caf789bb67fdce51f7c61bb

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def extraV (o : Fin 4) := if o = 1 then v5 else if o = 2 then v6 else if o = 3 then v7 else v4
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def vecAt (o : Fin 4) (i : ℕ) : GVec := mkV (v0 i) (v1 i) (v2 i) (v3 i) (extraV o i)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def packV (z : ℕ → ℤ) := ∑ i ∈ I, 2^(160*i) * z i
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def lanes (o : Fin 4) : GVec :=
  mkV (packV v0) (packV v1) (packV v2) (packV v3) (packV (extraV o))

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def steps : ℕ := (2^(160*179)-1)/(2^160-1)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def heads : ℕ := steps * 2^159
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def bias : ℤ := ↑(heads + steps)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def pos (r : ℕ) := 160*r+159
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def width (r : ℕ) : ℤ := 2^(160*r)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def high (r : ℕ) : ℤ := 2^(pos r)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def upper (o : Fin 4) (r : ℕ) (l : Fin 5) : ℤ := (lanes o l + high r)/(2*high r)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def tailD (o : Fin 4) (r : ℕ) (l : Fin 5) : ℤ :=
  lanes o l - 2*high r * upper o r l - width r * vecAt o r l

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def digitOK (o : Fin 4) (r : ℕ) : Prop :=
  heads.testBit (pos r) = true ∧
  high r + width r ≤ bias % (2*high r) ∧
  bias % (2*high r) ≤ high r + 2*width r ∧
  ∀ l : Fin 5, |tailD o r l| * 2^125 ≤ width r
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
instance (o : Fin 4) (r : ℕ) : Decidable (digitOK o r) := by unfold digitOK;infer_instance

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma digit_valid : ∀ o : Fin 4, ∀ r : Fin 179, digitOK o r := by decide +kernel

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def small (a : GVec) : Prop := ∀ i, |a i| ≤ 2^116
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
instance (a : GVec) : Decidable (small a) := by unfold small;infer_instance

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def both (o : Fin 4) (a : GVec) : ℕ :=
  (bias + 2*bil a (lanes o)).toNat &&& (bias - 2*bil a (lanes o)).toNat &&& heads
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def signedOK (o : Fin 4) (a : GVec) : Prop :=
  small a ∧ 0 ≤ bias + 2*bil a (lanes o) ∧ 0 ≤ bias - 2*bil a (lanes o)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
instance (o : Fin 4) (a : GVec) : Decidable (signedOK o a) := by unfold signedOK;infer_instance


set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma upper_bit {p : ℕ} {t h y : ℤ} (ht : 0 ≤ t)
    (he : t = y + 2*(2:ℤ)^p*h) (hl : 2^p ≤ y) (hu : y < 2*2^p) :
    t.toNat.testBit p = true := by
  have hmod : ((t.toNat % 2^(p+1) : ℕ) : ℤ) = y := by
    rw [Int.natCast_emod,Int.toNat_of_nonneg ht,Int.natCast_pow,show ((2:ℕ):ℤ)=2 by rfl,pow_succ',
      he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (le_trans (by positivity) hl) hu]
  have lo : 1*2^p ≤ t.toNat % 2^(p+1) := by
    rw [one_mul]
    exact_mod_cast hl.trans_eq hmod.symm
  have hi : t.toNat % 2^(p+1) < (1+1)*2^p := by
    rw [show 1+1=2 by rfl,← pow_succ']
    exact Nat.mod_lt _ (by positivity)
  have hb := Nat.testBit_mod_two_pow t.toNat (p+1) p
  simpa [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt_le lo hi] using hb.symm

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma high_eq (r : ℕ) : high r = 2^159*width r := by
  rw [high,pos,pow_add,mul_comm,width]

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma no_carry {o : Fin 4} {r : ℕ} (h : digitOK o r) {a : GVec} (ha : small a) :
    |2*bil a (tailD o r)| ≤ width r := by
  have he (i) : |a i * tailD o r i| * 16 ≤ width r := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_right (ha i) (abs_nonneg (tailD o r i))
    linarith [h.2.2.2 i,abs_nonneg (tailD o r i)]
  have hb (i) := abs_le.mp (show |a i*tailD o r i| ≤ width r / 16 from
    (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<16)).mpr (he i))
  unfold bil
  rw [abs_le]
  constructor <;> linarith [hb 0,hb 1,hb 2,hb 3,hb 4,Int.emod_nonneg (width r) (by decide : (16:ℤ) ≠ 0),
    Int.emod_add_mul_ediv (width r) 16]


-- The two packed integers use the same positive bias. If the dot
-- product in lane r vanishes, the signed lower digits can move the
-- residue by at most one unit of that lane, so both o high bits are set.
-- Only this implication is required for a certificate of independence.
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma zero_bit {o : Fin 4} {r : ℕ} (hr : r ∈ I) {a : GVec} (ha : signedOK o a)
    (hz : bil a (vecAt o r) = 0) : (both o a).testBit (pos r) = true := by
  have h : digitOK o r := digit_valid o ⟨_,mem_range.mp hr⟩
  have eq : bil a (lanes o) = bil a (tailD o r) + 2*high r*bil a (upper o r) := by
    calc
      _ = bil a (tailD o r) + 2*high r*bil a (upper o r) + width r*bil a (vecAt o r) := by
        unfold bil tailD; ring
      _ = _ := by rw [hz,mul_zero,add_zero]
  have hq := Int.emod_add_mul_ediv bias (2*high r)
  have hd := abs_le.mp (no_carry h ha.1)
  have hh : 3*width r < high r := by
    rw [high_eq]
    exact mul_lt_mul_of_pos_right (by decide) (by unfold width; positivity)
  have hp : high r = 2^(pos r) := rfl
  have L : (bias + 2*bil a (lanes o)).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) + 2*bil a (tailD o r))
      (h:=bias/(2*high r)+2*bil a (upper o r)) ha.2.1
    · rw [← hp,eq];linear_combination -hq
    · rw [← hp];linarith [h.2.1]
    · rw [← hp];linarith [h.2.2.1]
  have M : (bias - 2*bil a (lanes o)).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) - 2*bil a (tailD o r))
      (h:=bias/(2*high r)-2*bil a (upper o r)) ha.2.2
    · rw [← hp,eq];linear_combination -hq
    · rw [← hp];linarith [h.2.1]
    · rw [← hp];linarith [h.2.2.1]
  rw [both,Nat.testBit_and,Nat.testBit_and,L,M,h.1]
  rfl


end KAO

namespace KAO
open Finset

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def vecCheck (o : Fin 4) (l : Fin 5) (x : ℕ) : ℤ :=
  (∑ i ∈ I, vecAt o i l) - 2 * ∑ i ∈ pts x, vecAt o i l
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma checkAnn : ∀ o : Fin 4, ∀ l : Fin 5, ∀ x ∈ D, x ≠ extra o →
    vecCheck o l x = 0 := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma ann (d : ℕ → ℝ) (o : Fin 4) (ho : extra o ∈ D → d (extra o) = 0) :
    ∀ l : Fin 5, (∑ i ∈ I, (vecAt o i l : ℝ) * sc d (r i)) = 0 := by
  intro l
  rw [weighted d (fun i => vecAt o i l)]
  apply sum_eq_zero
  intro x hx
  change (vecCheck o l x : ℝ) * d x = 0
  by_cases e : x = extra o
  · rw [e,ho (e ▸ hx),mul_zero]
  rw [checkAnn o l x hx e,Int.cast_zero,zero_mul]
end KAO

namespace KAO
open Finset
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def graph : List (List ℕ) := [[1,10,12,13,14,20,21,22,23,26,27,28,29,30,43,44,79,80,81,82,83,84,114,115,116,130,131,150,151,154,155,156,171,172,177,178],[11,15,16,17,18,19,22,23,25,26,27,28,29,30,37,38,66,79,80,81,82,83,84,120,133,137,139,161,162,163,169,171,172,173,177,178],[10,11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,49,50,59,60,61,62,67,68,78,85,86,87,88,116,117,118,122,123,124,125,127,128,129,138,139,141,148,150,151,160,164,166,167,168,172,173,174,176,177,178],[10,11,12,13,16,17,18,19,20,21,22,23,25,26,27,35,36,37,38,39,55,56,63,64,89,90,91,118,122,123,124,135,136,137,140,141,142,146,147,148,149,151,163,165,169,170,173,174],[10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,31,32,33,41,42,43,44,48,59,60,71,72,76,77,78,92,93,94,95,96,121,122,123,124,125,126,127,128,129,135,137,139,140,141,143,144,145,147,148,150,152,153,155,157,159,160,161,162,163,171,172,173,174,175,176,177,178],[11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,31,32,47,48,52,54,68,75,76,97,98,99,100,101,119,120,126,127,128,129,130,131,133,134,135,136,137,139,140,141,142,143,144,145,148,149,151,152,153,154,155,156,158,166,167,168,170,171,172,175,176,177,178],[10,11,12,13,14,16,17,18,19,20,21,22,23,25,26,27,34,35,36,53,54,58,61,62,102,103,115,128,129,136,138,142,143,144,154,155,158,159,162,169,171,174,176],[10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,45,46,50,51,52,71,72,73,74,104,105,106,107,114,115,116,117,118,119,120,121,123,124,125,126,127,129,133,134,135,136,138,139,140,141,154,155,157,158,159,161,163,164,165,166,167,168,169,170,174,175,177],[10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,40,41,42,46,63,64,65,66,69,70,108,109,110,115,116,117,118,119,120,122,125,126,128,129,132,134,146,148,149,152,163,164,165,166,167,172],[10,11,12,13,14,16,17,18,20,21,22,23,24,25,26,27,55,56,57,58,69,70,73,74,111,112,113,119,120,121,127,130,132,136,137,139,140,141,145,151,152,156,157,160,164,165,170,175,176,177,178],[11,19,20,21,22,31,33,55,56,79,80,81,87,88,102,104,105,106,107,108,109,110,111,114,115,116,117,118,119,120,121,148,150,151,152,154,155,159,160,161,162],[23,24,25,26,27,34,35,67,68,70,72,77,82,90,99,100,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,168,169,170,171,172,174,175,177,178],[19,20,21,22,23,24,25,26,27,28,29,31,32,33,40,41,42,49,50,61,62,69,70,85,86,87,88,89,90,91,92,93,94,95,96,104,105,107,108,109,110,122,123,124,125,146,147,150,163,164,165,166,167,168,169,170,172,173,174,175,176,177,178],[19,20,21,22,23,24,25,26,27,37,39,43,44,51,56,65,75,77,78,85,86,87,88,92,93,94,95,96,97,98,99,102,103,104,106,108,109,112,126,127,128,129,148,151,152,153,155,156,159,160,161,162,163,164,165,166,167,171,172,173,174,176,177],[20,21,24,25,26,27,51,52,53,54,71,72,74,79,80,97,100,101,105,108,112,113,130,131,132,148,151,154,156,157,158,167,176],[20,21,22,23,25,26,27,47,48,49,50,65,66,82,83,93,97,101,106,107,109,133,134,149,152,155,157,158,163,172,173],[19,20,21,22,23,24,25,26,27,28,30,34,35,36,45,46,47,57,58,59,60,89,90,91,93,96,98,102,103,104,106,108,113,135,136,154,155,163,164,165,169,170,171,173,174,176,178],[19,20,22,23,24,25,26,27,40,41,44,45,57,62,64,82,84,85,86,88,89,90,91,92,94,95,96,97,99,100,101,103,104,105,107,111,112,113,137,138,139,140,141,146,147,148,149,151,159,160,161,162,163,164,165,166,167,168,169,170,174,175,176,177,178],[19,20,21,22,23,24,25,26,27,37,38,39,53,54,60,63,64,67,68,73,74,75,76,89,91,92,94,95,96,97,98,100,101,102,103,111,113,142,143,144,145,148,149,150,151,152,153,154,155,156,157,158,166,175,177],[31,32,33,37,38,39,45,46,61,62,86,89,90,96,110,124,125,137,139,141,146,147],[34,36,38,39,61,63,73,74,79,80,85,87,88,89,91,92,93,94,96,97,98,99,100,101,108,109,110,111,112,113,114,115,116,117,126,127,128,129,130,131,132,133,134,139,140,141,142,143,144,145,148,149,150,151,152,153],[40,42,47,48,53,55,56,59,60,71,73,75,76,79,80,81,92,93,95,97,101,102,103,104,105,106,107,111,112,113,115,116,126,127,128,130,131,132,133,134,135,136,142,143,144,145,154,155,156,157,158],[28,29,30,43,47,48,55,63,64,82,84,85,91,92,94,95,96,102,103,105,106,111,115,116,117,127,128,129,137,138,139,140,141,159,160,161,162],[34,35,36,43,44,45,46,65,66,69,75,76,82,88,89,90,91,94,95,104,106,108,109,112,113,123,124,127,128,129,135,136,137,138,139,141,163,164,165],[49,57,58,71,72,86,97,100,104,105,106,108,109,120,122,125,126,129,130,140,141,145,166,167],[49,50,53,54,67,77,78,82,89,90,97,98,99,103,104,105,106,107,113,118,119,120,122,123,124,125,135,136,137,139,140,144,168,169,170],[29,30,40,41,42,51,52,59,67,68,69,70,77,78,79,82,83,87,88,91,93,94,96,99,100,101,102,108,110,118,119,120,121,122,123,128,129,133,134,136,171,172,173],[32,33,51,52,57,58,65,66,80,81,83,84,85,86,87,88,90,92,93,95,96,97,98,100,101,102,103,105,107,111,112,113,118,119,120,121,122,123,124,125,126,127,129,135,136,137,138,139,140,141,142,143,174,175,176,177,178],[29,30],[82,171],[79,172],[32,33],[92,174],[122,175],[35,36],[89,135],[90,163],[38,39],[91,148],[142,149],[41,42],[93,123],[94,173],[44,95,159],[94,137],[46,138,164],[108,165],[48,135,154],[93,155],[50,122,166],[104,124],[52,126,174],[97,176],[54,143,155],[98,144],[56,111,160],[112,127],[58,139,175],[102,174],[60,96,171],[95,145],[62,85,150],[86,139],[64,89,151],[91,140],[66,128,164],[82,163],[68,118,168],[99,119],[70,109,163],[110,118],[72,105,154],[106,120],[74,111,156],[112,130],[76,126,155],[92,157],[78,121,172],[87,173],[114,130,150,156,172],[83,115,131,151,155,177],[84,116,154,178],[120,137,161,163,169,171],[133,173,177],[139,162,178],[128,138,150,160,174],[125,127,139,167,177],[117,124,151,173,176],[116,123,129,141,148,164,172,178],[122,135,137,146,151,169],[118,123,141,147,163,170,174],[124,136,140,148,165,173],[126,141,152,157,160,174],[123,128,135,148,155,176],[127,137,144,150,162,173],[125,139,145,159,163,178],[124,129,140,143,147,153,161,171,177],[128,133,140,145,152,156,166,170,176],[129,136,144,151,178],[119,127,137,153,168],[120,130,141,143,149,167,171,175],[131,134,139,142,148,158,172,177],[115,128,142,154,162,171,174],[129,136,138,144,158,159,169,176],[114,118,124,129,136,140,155,165,167],[116,119,125,141,154,159,166,168,175],[117,120,127,134,135,158,161,163,170],[115,121,123,133,139,157,169,177],[116,120,122,126,132,148,165,167,172],[117,119,129,134,149,163,166],[115,118,125,146,152],[120,140,151,156,160,178],[121,127,130,141,165,177],[119,132,136,137,145,152,157,164,170,176],[118,150],[121,152,155,162],[120,148,154,159],[119,151,161],[168,174],[170,175],[169,171,178],[172,177],[166,169,172,175],[164,170,177],[147,165,176],[146,167,168,178],[152,155,167,174],[153,162,163,177],[148,156,160,164,171],[151,161,165,166,172,176],[156,167],[151,158],[148,157],[152,157,173],[149,158,172],[154,170,176],[155,164,169,173,178],[146,161,168,176],[159,164,174],[148,162,163,169,175],[151,167,170,177],[147,149,160,165,166,178],[149,154,177],[153,155,175],[150,158],[152,166],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def nbr (i : ℕ) := (graph.getD i []).toFinset
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma graphOK : ∀ i ∈ I, ∀ j ∈ I, i < j → j ∈ nbr i ∨ Disjoint (r i) (r j) := by
  decide +kernel
end KAO
namespace KAO
open Finset

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
/-- Use an additional equation only when a nested pair forces the corresponding coordinate to vanish. -/
def flag (T : Finset ℕ) : Fin 4 :=
  if 2 ∈ T ∧ 49 ∈ T then 1 else
  if 17 ∈ T ∧ 138 ∈ T then 1 else
  if 17 ∈ T ∧ 139 ∈ T then 1 else
  if 17 ∈ T ∧ 137 ∈ T then 1 else
  if 16 ∈ T ∧ 58 ∈ T then 2 else
  if 26 ∈ T ∧ 172 ∈ T then 2 else
  if 13 ∈ T ∧ 129 ∈ T then 3 else
  0
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def rep (T : Finset ℕ) (j : ℕ) :=
  if 28 ≤ j ∧ owner j ∈ T then owner j else j

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def vector (T : Finset ℕ) (i : ℕ) : GVec :=
  fun l => ∑ j ∈ T with rep T j = i, vecAt (flag T) j l

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def chooseVec (T : Finset ℕ) (l : List ℕ) : GVec :=
  let cols := (l.filter (fun j => rep T j == j)).map (vector T)
  normal (cols.getD 0 (mkV 1 3 5 7 11)) (cols.getD 1 (mkV 3 1 9 3 13))
    (cols.getD 2 (mkV 7 11 3 2 9)) (cols.getD 3 (mkV 101 93 89 67 157))

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def coeff (a : GVec) (T : Finset ℕ) (i : ℕ) : ℤ :=
  ∑ j ∈ T with rep T j = i, bil a (vecAt (flag T) j)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def marks (l : List ℕ) := l.foldr (fun i v => (2^pos i) ||| v) 0
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def valid (l : List ℕ) : Bool :=
  let T := l.toFinset
  let a := chooseVec T l
  decide (signedOK (flag T) a) && ((both (flag T) a ||| marks l) == marks l) &&
    decide (∀ j ∈ T, coeff a T j = 0)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def testC : ℕ → List ℕ → Finset ℕ → Bool
| 0, l, U => decide (U = ∅) && valid l
| k+1, l, U => valid l &&
  decide (∀ j ∈ U, testC k (j::l) (U ∩ nbr j) = true)
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def goodRoot (i : ℕ) := testC 6 [i] (nbr i)
end KAO
namespace KAO
open Finset

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def picked (T : Finset ℕ) : Prop :=
  ∃ a : GVec, (∀ j ∈ T, coeff a T j = 0) ∧
   ∀ e ∈ I, e ∉ T → bil a (vecAt (flag T) e) ≠ 0

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma markSpec (j : ℕ) (l : List ℕ) :
    (marks l).testBit (pos j) = true ↔ j ∈ l.toFinset := by
  have inj : Function.Injective pos := by intro x y h; unfold pos at h;omega
  induction l with
  | nil => simp [marks]
  | cons i l ih =>
    change ((2^pos i) ||| marks l).testBit (pos j) = true ↔ _
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,
      inj.eq_iff,List.toFinset_cons,mem_insert]
    exact or_congr eq_comm Iff.rfl

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma sound (l : List ℕ) (h : valid l = true) : picked l.toFinset := by
  unfold valid at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨_,h.2,?_⟩
  intro e he en hz
  have H := zero_bit he h.1.1 hz
  have b := congrArg (fun n : ℕ => n.testBit (pos e)) h.1.2
  simp only [Nat.testBit_or,H,Bool.true_or] at b
  exact en ((markSpec _ _).mp b.symm)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma groupExtend (k : ℕ) (l : List ℕ) (S U : Finset ℕ)
    (hsub : S ⊆ U) (hg : ∀ x ∈ S, ∀ y ∈ S, x < y → y ∈ nbr x)
    (hc : testC k l U = true) : picked (l.toFinset ∪ S) := by
  induction k generalizing l S U with
  | zero =>
    rw [testC, Bool.and_eq_true] at hc
    have hu : U = ∅ := of_decide_eq_true hc.1
    have he : S = ∅ := eq_empty_of_forall_notMem fun x hx => notMem_empty x (hu ▸ hsub hx)
    rw [he, union_empty]
    exact sound l hc.2
  | succ k ih =>
    rw [testC, Bool.and_eq_true] at hc
    by_cases hn : S.Nonempty
    · let x := S.min' hn
      have hx : x ∈ S := min'_mem S hn
      have hnext : S.erase x ⊆ U ∩ nbr x := by
        intro y hy
        obtain ⟨hne,hyt⟩ := mem_erase.mp hy
        have hlt : x < y := lt_of_le_of_ne (min'_le S y hyt) hne.symm
        exact mem_inter.mpr ⟨hsub hyt,hg x hx y hyt hlt⟩
      have hg' : ∀ a ∈ S.erase x, ∀ b ∈ S.erase x, a < b → b ∈ nbr a :=
        fun a ha b hb => hg a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
      have hh := ih (x::l) (S.erase x) (U ∩ nbr x) hnext hg'
        ((of_decide_eq_true hc.2) x (hsub hx))
      rwa [List.toFinset_cons, insert_union, ← union_insert, insert_erase hx] at hh
    · rw [not_nonempty_iff_eq_empty.mp hn, union_empty]
      exact sound l hc.1

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma groupRoot (T : Finset ℕ) (hi : T ⊆ I) (hne : T.Nonempty)
    (hg : ∀ i ∈ T, ∀ j ∈ T, i < j → j ∈ nbr i)
    (hc : ∀ i ∈ I, goodRoot i = true) :
    picked T := by
  let i := T.min' hne
  have hit : i ∈ T := min'_mem T hne
  have hsub : T.erase i ⊆ nbr i := by
    intro j hj
    obtain ⟨hji,hjt⟩ := mem_erase.mp hj
    exact hg i hit j hjt (lt_of_le_of_ne (min'_le T j hjt) hji.symm)
  have hg' : ∀ a ∈ T.erase i, ∀ b ∈ T.erase i, a < b → b ∈ nbr a :=
    fun a ha b hb => hg a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
  have step := groupExtend 6 [i] (T.erase i) (nbr i) hsub hg' (hc i (hi hit))
  simpa only [List.toFinset_cons,List.toFinset_nil,insert_union,empty_union,insert_erase hit] using step


set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma forced (T : Finset ℕ) (s : ℕ → ℝ) (e : ℕ) (he : e ∈ I) (en : e ∉ T)
    (hs : ∀ j ∈ T, rep T j ∈ T ∧ s j = s (rep T j))
    (supp : ∀ j ∈ I, j ≠ e → s j ≠ 0 → j ∈ T)
    (hv : ∀ l : Fin 5, (∑ i ∈ I, (vecAt (flag T) i l : ℝ)*s i) = 0)
    (sub : T ⊆ I) (hp : picked T) : s e = 0 := by
  obtain ⟨a,ha,hn⟩ := hp
  let f := fun j => (bil a (vecAt (flag T) j) : ℝ)*s j
  have fall : ∑ i ∈ I, f i = 0 := by
    simp only [f,bil,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum,
      hv,mul_zero,add_zero]
  have hzero : ∑ i ∈ T, f i = 0 := by
    have hr := fun (j : ℕ) (hj : j ∈ T) => (hs j hj).1
    rw [← sum_fiberwise_of_maps_to hr f]
    apply sum_eq_zero
    intro k hk
    have z : (coeff a T k : ℝ) * s k = 0 := by rw [ha k hk,Int.cast_zero,zero_mul]
    rw [coeff,Int.cast_sum,sum_mul] at z
    refine Eq.trans (sum_congr rfl ?_) z
    intro j hj
    unfold f
    rw [(hs j (mem_filter.mp hj).1).2,(mem_filter.mp hj).2]
  rw [← sum_subset (insert_subset he sub)] at fall
  · rw [sum_insert en,hzero,add_zero] at fall
    exact (mul_eq_zero.mp fall).resolve_left (by exact_mod_cast hn e he en)
  · intro j hj out
    have sj : s j = 0 := by
      by_contra n
      exact out (mem_insert_of_mem (supp j hj (fun h => out (mem_insert.mpr (.inl h))) n))
    simp [f,sj]
end KAO
namespace KAO
open Finset
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def coherent (d : ℕ → ℝ) (T : Finset ℕ) := ∀ i ∈ T, ∀ j ∈ T,
    ¬ Disjoint (r i) (r j) ∧ (r i ⊆ r j → sc d (r i) = sc d (r j) ∧
      ∀ x ∈ r j, x ∉ r i → d x = 0)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma project (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true)
    (d : ℕ → ℝ) (e : ℕ) (he : e ∈ I) (T : Finset ℕ) (ht : T ⊆ I) (en : e ∉ T)
    (sup : ∀ j ∈ I, j ≠ e → sc d (r j) ≠ 0 → j ∈ T) (h : coherent d T) :
    sc d (r e) = 0 := by
  apply forced T (fun i => sc d (r i)) e he en _ sup _ ht
  · by_cases non : T.Nonempty
    · refine groupRoot T ht non ?_ root
      intro i hi j hj lt
      exact (graphOK i (ht hi) j (ht hj) lt).resolve_right (h i hi j hj).1
    · rw [not_nonempty_iff_eq_empty.mp non]
      exact sound [] emp
  · intro j hj
    unfold rep
    split
    · next w =>
      exact ⟨w.2, ((h j hj _ w.2).2 (KBScene.ownerOK j (ht hj)).2).1⟩
    · exact ⟨hj,rfl⟩
  · apply ann
    unfold flag
    by_cases z : 2 ∈ T ∧ 49 ∈ T
    · rw [ite_eq_left z]
      intro _
      exact ((h 49 z.2 2 z.1).2 (by decide +kernel)).2 94 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right z]
    by_cases z : 17 ∈ T ∧ 138 ∈ T
    · rw [ite_eq_left z]
      intro _
      exact ((h 138 z.2 17 z.1).2 (by decide +kernel)).2 94 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right z]
    by_cases z : 17 ∈ T ∧ 139 ∈ T
    · rw [ite_eq_left z]
      intro _
      exact ((h 139 z.2 17 z.1).2 (by decide +kernel)).2 94 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right z]
    by_cases z : 17 ∈ T ∧ 137 ∈ T
    · rw [ite_eq_left z]
      intro _
      exact ((h 137 z.2 17 z.1).2 (by decide +kernel)).2 94 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right z]
    by_cases z : 16 ∈ T ∧ 58 ∈ T
    · rw [ite_eq_left z]
      intro _
      exact ((h 58 z.2 16 z.1).2 (by decide +kernel)).2 99 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right z]
    by_cases z : 26 ∈ T ∧ 172 ∈ T
    · rw [ite_eq_left z]
      intro _
      exact ((h 172 z.2 26 z.1).2 (by decide +kernel)).2 99 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right z]
    by_cases z : 13 ∈ T ∧ 129 ∈ T
    · rw [ite_eq_left z]
      intro _
      exact ((h 129 z.2 13 z.1).2 (by decide +kernel)).2 106 (by decide +kernel) (by decide +kernel)
    rw [ite_eq_right z]
    intro hD
    exact absurd hD (by decide +kernel : extra 0 ∉ D)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma recover (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true)
    (hp : pairOK) (hs : sweepOK) (e : ℕ) (he : e ∈ I) (w v : ℕ → ℝ) (hw : Good w) (hv : Good v)
    (hg : ∀ i ∈ I, i ≠ e → sc w (r i) ^ 2 = sc v (r i) ^ 2) :
    ∀ x ∈ D, w x = v x := by
  classical
  by_contra hn
  let d := w - v
  let s := fun i => sc d (r i)
  let T := (I.erase e).filter fun i => s i ≠ 0
  have ti : T ⊆ I := (filter_subset ..).trans (erase_subset ..)
  have te : e ∉ T := fun z => (mem_erase.mp (mem_filter.mp z).1).1 rfl
  have co : coherent d T := by
    have h := restrictActive e w v hw hv hg hn hp hs
    intro i hi j hj
    exact h i (ti hi) (mem_erase.mp (mem_filter.mp hi).1).1 (mem_filter.mp hi).2
      j (ti hj) (mem_erase.mp (mem_filter.mp hj).1).1 (mem_filter.mp hj).2
  have ez : s e = 0 := project root emp d e he T ti te
    (fun _ hj ne nz => mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hj⟩,nz⟩) co
  have all (i : ℕ) (hi : i ∈ I) : s i = 0 := by
    apply project root emp d i hi (T.erase i) ((erase_subset ..).trans ti) (by simp)
    · intro j hj nij n
      exact mem_erase.mpr ⟨nij,mem_filter.mpr ⟨mem_erase.mpr ⟨fun a => n (a ▸ ez),hj⟩,n⟩⟩
    · exact fun a ha b hb => co a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  apply hn
  intro x hx
  exact sub_eq_zero.mp (linearOK d all x hx)

set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
lemma bridge (root : ∀ i ∈ I, goodRoot i = true) (emp : valid [] = true)
    (hp : pairOK) (hs : sweepOK) (E : Finset ℕ) (hE : E ∈ I.image r)
    (w v : ℕ → ℝ) (hw : Good w) (hv : Good v)
    (hg : ∀ U ∈ (I.image r).erase E, sc w U ^ 2 = sc v U ^ 2) :
    ∀ x ∈ D, w x = v x := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hE
  apply recover root emp hp hs e he w v hw hv
  intro i hi ne
  exact hg _ (mem_erase.mpr ⟨fun eq => ne (rowInjective hi he eq),mem_image_of_mem r hi⟩)

end KAO

namespace KAO
open Finset PairCert
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 32768 in
def pairAt (x : ℕ) := (List.range 171).all fun y => decide (y ≤ x) || check x y
end KAO
