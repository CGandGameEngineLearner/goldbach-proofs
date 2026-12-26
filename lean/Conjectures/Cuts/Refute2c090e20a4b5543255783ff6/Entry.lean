import Mathlib
import Conjectures.TriangleLogSaving.Oa01.P1
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Laws
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankBridge

open Finset OA09Fix

namespace OA09

def profile (U : Finset ℕ) :=
  (U.card, (U ∩ KAO.A).card, (U ∩ KAO.B).card, (U ∩ KAO.A ∩ KAO.B).card)

private lemma child_in {i : ℕ} (hi : i ∈ K) : i ∈ I :=
  mem_range.mpr (mem_Ico.mp hi).2

private lemma parent_in {i : ℕ} (hi : i ∈ P) : i ∈ I :=
  mem_range.mpr ((mem_range.mp hi).trans (by decide : 28 < 179))

private lemma old_siblings :
    ∀ i ∈ K, ∀ j ∈ K, i ≠ j → KAO.owner i = KAO.owner j →
      Disjoint (KAO.r i) (KAO.r j) :=
  KAO.structureOK.2.2.2.2.2.2.1

/-- Children of size two must stay fixed. Removing their rows
from each side of the union equality preserves it by disjointness. -/
private lemma movers_subset {r s : ℕ → Finset ℕ} {p : ℕ}
    (siblings : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → KAO.owner i = KAO.owner j →
      Disjoint (r i) (r j))
    (locked : ∀ i ∈ K, (KAO.r i).card = 2 → r i = s i)
    (hu : ((K.filter fun i => KAO.owner i = p).biUnion r) =
      ((K.filter fun i => KAO.owner i = p).biUnion s)) :
    (mov p).biUnion r ⊆ (mov p).biUnion s := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
  obtain ⟨hi, hip, hlarge⟩ := mem_filter.mp hi
  have h : x ∈ (K.filter fun j => KAO.owner j = p).biUnion s :=
    hu ▸ mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi, hip⟩, hxi⟩
  obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp h
  obtain ⟨hj, hjp⟩ := mem_filter.mp hj
  refine mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hj, hjp, ?_⟩, hxj⟩
  have hmin : 2 ≤ (KAO.r j).card :=
    (KAO.structureOK.2.2.2.2.2.1 j hj).2.2.1
  rcases hmin.eq_or_lt with htwo | hgt
  · have hne : i ≠ j := by
      rintro rfl
      exact hlarge.ne htwo
    rw [← locked j hj htwo.symm] at hxj
    exact False.elim (disjoint_left.mp (siblings i hi j hj hne (hip.trans hjp.symm)) hxi hxj)
  · exact hgt

end OA09

open OA09

set_option maxRecDepth 8192 in
/- Decode the frozen tape using WOa01.old_eq_r0 from OA01. The original
   sibling and size facts come from KAO.structureOK in KT05. -/
theorem OA09.entry (finish : ∀ r : ℕ → Finset ℕ, Laws r → (∀ i ∈ I, r i ⊆ D) →
    (∀ i ∈ I, profile (r i) = profile (KAO.r i)) →
    (I.filter fun i => r i ≠ KAO.r i).card ≤ 6 → ¬ OA09Rank.Bad (I.image r)) : ¬ (open scoped Classical in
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
  classical
  extract_lets dom idx tape old lin a b
  rename_i touched prof
  intro h
  obtain ⟨r, ⟨sub, -, -, -, -, -, siblings, -⟩, ⟨tested, erase⟩, fixed, profiles,
    unions, locked, count, w, v, pos, distinct, squares⟩ := h
  have hrow (i : ℕ) (hi : i ∈ I) : old i = KAO.r i := by
    refine Eq.trans ?_ (WOa01.old_eq_r0 i hi)
    unfold old
    ext x
    simp only [mem_filter]
    exact Iff.rfl
  have hfix (i : ℕ) (hi : i ∈ P) : r i = KAO.r i :=
    (fixed i hi).trans (hrow i (parent_in hi))
  have hlock (i : ℕ) (hi : i ∈ K) (hs : (KAO.r i).card = 2) : r i = KAO.r i := by
    have h := hrow i (child_in hi)
    exact (locked i hi ((congrArg Finset.card h).trans hs)).trans h
  have ha : a = KAO.A := by
    ext x
    dsimp only [a, KAO.A]
    simp only [mem_insert, mem_singleton]
  have hb : b = KAO.B := by
    ext x
    dsimp only [b, KAO.B]
    simp only [mem_insert, mem_singleton]
  have hprof (U : Finset ℕ) : prof U = profile U := by
    unfold prof profile
    rw [ha, hb]
    congr!
  have hsize (i : ℕ) (hi : i ∈ I) : profile (r i) = profile (KAO.r i) := by
    rw [← hrow i hi, ← hprof, ← hprof]
    exact profiles i hi
  have hunion (p : ℕ) (hp : p ∈ P) :
      (K.filter fun i => KAO.owner i = p).biUnion r =
      (K.filter fun i => KAO.owner i = p).biUnion KAO.r := by
    have h := unions p hp
    refine Eq.trans ?_ (Eq.trans h ?_)
    · congr!
    · refine Eq.trans ?_ (show (K.filter fun i => KAO.owner i = p).biUnion old =
        (K.filter fun i => KAO.owner i = p).biUnion KAO.r from
        biUnion_congr rfl fun i hi => hrow i (child_in (mem_filter.mp hi).1))
      congr!
  refine finish r ?_ sub hsize ?_ ?_
  · refine ⟨?_, ?_, siblings, ?_, ?_, ?_⟩
    · intro i hi h
      by_cases hparent : i ∈ P
      · exact hfix i hparent
      · exact hlock i (mem_Ico.mpr ⟨le_of_not_gt (fun h => hparent (mem_range.mpr h)),
          mem_range.mp hi⟩) (h.resolve_left hparent)
    · intro p hp
      exact Subset.antisymm (movers_subset siblings hlock (hunion p hp))
        (movers_subset old_siblings (fun i hi h => (hlock i hi h).symm) (hunion p hp).symm)
    · exact fun i hi => congrArg Prod.fst (hsize i (child_in hi))
    · intro x hx y hy z hz hxy hxz hyz
      convert (tested x hx y hy z hz hxy hxz hyz).1 using 1
      congr!
    · intro x hx y hy z hz u hu hxy hxz hyz hux huy huz
      convert (tested x hx y hy z hz hxy hxz hyz).2 u hu hux huy huz using 1
      congr!
  · apply le_trans _ count
    unfold touched
    apply card_le_card
    intro i hi
    simp only [mem_filter] at hi ⊢
    exact ⟨hi.1, fun h => hi.2 (h.trans (hrow i hi.1))⟩
  · have hlin : lin = OA09Rank.lin := by
      funext U d
      unfold lin OA09Rank.lin
      congr!
    refine ⟨?_, w, v, pos, distinct, ?_⟩
    · rw [hlin] at erase
      convert erase using 1
      congr!
    · intro U hU
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hU
      rw [← hlin]
      exact squares i hi
