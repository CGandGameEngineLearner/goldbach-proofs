import Mathlib
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Entry
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.EndMatch
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Scan
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankCertified

/- SPDX-License-Identifier: Apache-2.0
OA09 has a negative answer. A pair in a movable child cannot share
a second parent. Further exclusions follow by counting all possible
directions of separation on particular triples and quadruples.

For each parent we enumerate compatible rows, then partition its
movable points. Charging only rows new to their sibling group is a
lower bound on the number of edits. The common budget and 66 further
separation tests leave a covering list of 736 row families.

If two strictly positive signals agree in the squared readings, the rows
where the signed readings differ must form an intersecting antichain.
This limits their number to three. Integer relations on the readings
rule out sets of two or three such rows in each family. The erasure
hypothesis handles a single row and the case of equal signed readings.

The frozen layout and its structural properties are from KT05 by
dududuguo. Entry uses the tape decoding lemma of WOa01. The argument in
RankBridge adapts the geometry and determinant checks of WOa03. -/

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 32768 in
theorem Conjectures.Cuts.Refute2c090e20a4b5543255783ff6 : ¬ (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272246198175345406899331438663584563424123507168591702442936227917108602116411916505246020432297500161024591567147655782855953851707147949884084206848414780207601377169799983350178454356231229303226102604034200386786305662762014855540775621890032757538417029431214407408623063930654521596696296968003588509433521036295444484436624405963096181728095666226315080065890053178911382035151087902067715974246367153806168231541202509632058251889990678099054238140380520045410961363216814659897908596336023519074040673362746790232153497452915190846801914302784609695205483125513248803193621467291579552168523214762818306214358599005439336712273092527528883594943482287415992034413147485267868506423132442393262910108794251371814433336394248289175752561347340722316122095578467494860857123502433062141277101260846922256264697004792473329735529205714835523865229946777331605208391250664617788342602941359563779778065734560912416956349497547278194690480589280207173850490565073106862193824428610130399945071264207737113996616493735990006210360602262076475525041216767435619127517221886278887893240124374112361596766192159529051376488289451661530219507286959948402500449178993623752531694897207535358731534330303337421382336409482214443923702096874570362132965151583819902921792522387804156934679931482496842278324261363958025334192786375590852816740796883086497705351160731606016406468937192668773374992826233889706807800651972414523618850928615473310454316180598573082428614842781352867978520535503407820039857572944994024271115813321021771506152406498106757271720395912475119061980899183854153354847855542852249684495665072361908872281823403504406342794005908237620308620896992077761244126654871011076125117958327342560788764326628913935651421909469285007894941786475594828466043265337489508488604722185327169490125144253532202205626758930147715120331951690932457901469238044725997608198642860877714255090643313655522386370964661393636241826334819965000357176425953629191424819965358726978255671467290847238989343455469912651762751045579645998049171464515842216699146381033966923774943663467075445634750355291234199236306003171224706225853026166323790732564139500862073523060587197856832167875791484646371797772991926173228585015917986961253250124603685770337153178205829339303517096994644109333216954322955230153283646153833375798591886551204748788380385782884165249200929840670986001836814550776250835829938926589014256209155474394934778121782722628702359968963562753
let old := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
let B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let n : ℕ := 179
let P := Finset.range 28
let K := Finset.Ico 28 179
let owner := fun i : ℕ => ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,22,0,1,19,12,4,6,23,16,19,18,3,8,26,12,13,23,7,16,5,15,2,25,7,14,6,25,10,21,9,16,16,21,12,19,18,22,8,15,2,26,12,26,14,24,18,20,5,18,4,13,0,0,0,1,1,1,2,2,2,2,3,3,3,4,4,4,4,4,5,5,5,5,5,6,6,7,7,7,7,8,8,8,9,9,9,10,10,10,10,11,11,11,11,12,12,12,12,13,13,13,13,14,14,14,15,15,16,16,17,17,17,17,17,18,18,18,18,19,19,20,20,20,20,20,20,21,21,21,21,21,22,22,22,22,23,23,23,24,24,25,25,25,26,26,26,27,27,27,27,27] : List ℕ).getD i 0
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let tests := fun H : Finset (Finset ℕ) =>
  (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => sep U x y ∧ sep U x z).card ∧
    ∀ w ∈ D, w ≠ x → w ≠ y → w ≠ z →
      2 ≤ (H.filter fun U => sep U x y ∧ ¬ sep U z w).card) ∧
  ∀ E ∈ H, ∀ d : ℕ → ℝ, (∀ U ∈ H.erase E, lin U d = 0) → ∀ i ∈ D, d i = 0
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
let touched := fun (r : ℕ → Finset ℕ) => I.filter fun i => r i ≠ old i
let profile := fun U : Finset ℕ => (U.card, (U ∩ A).card, (U ∩ B).card, (U ∩ A ∩ B).card)
∃ r : ℕ → Finset ℕ, design r owner ∧ tests (I.image r) ∧
  (∀ p ∈ P, r p = old p) ∧ (∀ i ∈ I, profile (r i) = profile (old i)) ∧
  (∀ p ∈ P, ((K.filter fun i => owner i = p).biUnion r) =
    ((K.filter fun i => owner i = p).biUnion old)) ∧
  (∀ i ∈ K, (old i).card = 2 → r i = old i) ∧
  (touched r).card ≤ 6 ∧
  ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x ∧ 0 < v x) ∧ (∃ x ∈ D, w x ≠ v x) ∧
    ∀ i ∈ I, (lin (r i) w)^2 = (lin (r i) v)^2) := by
  apply OA09.entry
  intro r h hs profileEq budget bad
  have gr : ∀ i ∈ OA09Fix.I, OA09Search.grade (r i) = OA09Search.grade (KAO.r i) := by
    intro i hi
    let combine := fun x : ℕ × ℕ × ℕ × ℕ =>
      x.1 + 32 * x.2.1 + 1024 * x.2.2.1 + 32768 * x.2.2.2
    rw [OA09Search.grade_formula, OA09Search.grade_formula]
    exact congrArg combine (profileEq i hi)
  obtain ⟨k,hk,he⟩ := OA09Search.covered h gr budget
  rw [OA09Search.match_family hs hk he] at bad
  exact OA09Rank.certified k hk bad
