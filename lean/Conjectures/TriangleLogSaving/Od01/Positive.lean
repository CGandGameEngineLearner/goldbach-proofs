import Mathlib
import Conjectures.TriangleLogSaving.Od01.Design
import Conjectures.TriangleLogSaving.Od01.Linear
import Conjectures.TriangleLogSaving.Od01.Petals
import Conjectures.TriangleLogSaving.Od01.Space

/- GoodM -/

namespace Reed
open Finset

theorem goodM : joint (row 2) own := by
  refine ⟨fixed_design,⟨fixed_separates,oneDeleteM⟩,twoDeleteM,?_,actual_flips.2⟩
  rw [← card_pos,actual_flips.1]
  decide
end Reed

/- IntendedM -/

namespace Reed
open Finset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem intended : fits 110 112 {69,73,120,130} := by
  have le : old 110 = cells (code 0 110) := actual 0 (by decide) 110 (by decide)
  have ri : old 112 = cells (code 0 112) := actual 0 (by decide) 112 (by decide)
  have elem : ({69,73,120,130} : Finset ℕ) ⊆ old 110 ∪ old 112 ∧
      ({69,73,120,130} : Finset ℕ) ≠ old 110 ∧
      ({69,73,120,130} : Finset ℕ) ≠ old 112 ∧
      ∀ y ∈ old 110 ∪ old 112, 69 ≤ y := by
    rw [le,ri]
    decide +kernel
  exact ⟨by decide, by decide, by decide, by decide +kernel, elem.1, elem.2.1, elem.2.2.1,
    ⟨69, by simp, elem.2.2.2⟩, goodM⟩
end Reed

/- LiftM -/

namespace Reed
open Finset
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem liftM (sol : ∀ i j C, fits i j C ↔ i = 110 ∧ j = 112 ∧ C = {69,73,120,130}) : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let P := Finset.range 28
let K := Finset.Ico 28 175
let enc := fun U : Finset ℕ =>
  Even (U ∩ (Finset.Ico 48 91 ∪ Finset.Ico 134 171)).card ∧
  Even (U ∩ Finset.Ico 91 171).card
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let tests := fun H : Finset (Finset ℕ) =>
  (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => sep U x y ∧ sep U x z).card ∧
    ∀ w ∈ D, w ≠ x → w ≠ y → w ≠ z →
      2 ≤ (H.filter fun U => sep U x y ∧ ¬ sep U z w).card) ∧
  ∀ E ∈ H, ∀ d : ℕ → ℝ, (∀ U ∈ H.erase E, lin U d = 0) → ∀ i ∈ D, d i = 0
let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (P.filter fun p => (gap p).card = 2).card = 11 ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, enc (r i)) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap p) (gap q))
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let flips := fun (r : ℕ → Finset ℕ) => I.powerset.filter fun G => ∃ w v,
  pos w ∧ pos v ∧ ¬ eqD w v ∧ (∀ i ∈ I, (lin (r i) w)^2 = (lin (r i) v)^2) ∧
  (I.filter fun i => lin (r i) w ≠ lin (r i) v) = G
let joint := fun r owner => design r owner ∧ tests (I.image r) ∧
  (∀ E ∈ I.powersetCard 2, ∀ d : ℕ → ℝ, (∀ i ∈ I \ E, lin (r i) d = 0) → ∀ x ∈ D, d x = 0) ∧
  (flips r).Nonempty ∧ ∀ G ∈ flips r, G.card = 3 ∧ ∃ x ∈ D, ∀ i ∈ G, x ∈ r i
let tape : ℕ := 44840068257934684564130772388455318069540281901367335390123381757215028318605546673768237082803782979714871060127679517673544422563105511932119997847497457566234091011095107667205440511060177851954087558819678726235385518246936065191172650283443629058268580462704974410820031916134312763767248654525429307922312515936037300353751498694165179267338588201932829779506923396070108096422397382308550903356548767015255238909102870311416465768404423782242544955487275919877265322751458133648533950100969907014646393353186144197325347828601690920865452126131674810348107181629539518698977406099316846495931089517504176458096409393431771231849531186573150925299387484117796720304378702298738912786985520309497578342753477109094790782676649511577114301020456538126900252094274784867183427431137952869394803365427073819158867717936835344723493211645278458026859853380165486879525678231398332707446763014883351099961258782876869879178529209160898504041340374796561994942297892015183869352355717832678910903988483429231421876888700748954487656815265326313694859988511266465011972378145526526461336497935921553727044911927369496425533538195663098355090371197552798648927189124423843990771742363991558843418054732105902316990058994776299179945676425341525753506975711129195204585213176900149269855090216458094831416464197310996509376617008705917517257843395751736879326436985661577565034373287230443660013489712469680562277729335783663138498726326255704294230176079819971858556844258262353595935412824494821285904493207987983956430179277595801604032065196704524652287703505351593003690417854866062443005025818730662039691681987602984863952861647210502444802560244218811370247104088311224141086785082330956339363425578304646668856901137516293456590669444782579970946126370521285195447468065786878017713197328562038793492213204263398866530202950140895910960108427153098642789529028494066799619737167593103711015179392878389645963743038360773943945320880269162737360224908459938839781398817702717040332120570197450567740559276787571737928462758554104377249557104558294654072355338870203601558204561277027705695931511190119327885045824204580446048039077385795145036801470921436662079747033623791259543693046340031232422598833472721192467006453021104617901498151824416810381415559182670838658146422729014888309899771156961345417325195617034050183252224369711133340217295653723309607842887642951673670827706626447915002176089009289121289877383807100814376749172640533640164356333237788479240
let old := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let owners : ℕ := 219151937311367379564705764931947747025673249946648323792179285814816277945885053872407924312729153619841381689471553138990475285477192502267581484652275337124199379864663467900151745174144603231496690710946856454737932622300556012228700590344702899943279171831840
let own := fun i : ℕ => (owners / 2^(5*i)) % 32
let change := fun (i j : ℕ) (C : Finset ℕ) (n : ℕ) =>
  if n = i then C else if n = j then (old i ∪ old j) \ C else old n
let ok := fun i j C =>
  i ∈ K ∧ j ∈ K ∧ i < j ∧ own i = own j ∧ C ⊆ old i ∪ old j ∧
  C ≠ old i ∧ C ≠ old j ∧ (∃ x ∈ C, ∀ y ∈ old i ∪ old j, x ≤ y) ∧
  joint (change i j C) own
∀ i j C, ok i j C ↔ i = 110 ∧ j = 112 ∧ C = {69,73,120,130}) := by
  intro d i p k enc0 lin0 sep0 tests0 design0 pos0 eq0 flips0 joint0 tape0 old0 owners0 own0 change0 ok0
  let view {α : Type} (s : Finset α) (q : α → Prop) :=
    @Finset.filter α q (fun x => Classical.propDecidable (q x)) s
  have norm {α : Type} (s : Finset α) (q : α → Prop) [h : DecidablePred q] :
      s.filter q = view s q := by
    ext x
    simp only [view,mem_filter]
  have en : enc0 = enc := by
    funext U
    unfold enc0 enc
    apply congrArg₂ And
    · apply congrArg Even
      apply congrArg Finset.card
      ext x
      simp only [A,mem_inter,mem_union,mem_Ico]
    · apply congrArg Even
      apply congrArg Finset.card
      ext x
      simp only [B,mem_inter,mem_Ico]
  have el : lin0 = lin := by
    funext U w
    unfold lin0 lin
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ U <;> simp only [hx,ite_true,ite_false]
  have es : sep0 = sep := rfl
  have dn : (fun a b : ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ℕ) := Subsingleton.elim _ _
  have df : (fun a b : Finset ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Finset ℕ)) := Subsingleton.elim _ _
  have et : tests0 = tests := by
    funext H
    simp only [tests0,tests,separates,norm,es,el,d,D]
    rw [df]
  have ed : design0 = design := by
    funext r owner
    simp only [design0,design,norm,en,d,D,i,I,p,P,k,K]
    rw [dn,df]
  have ef : flips0 = flips := by
    classical
    funext r
    ext G
    unfold flips0 flips
    rw [mem_filter,mem_filter]
    refine and_congr_right fun _ => exists_congr fun w => exists_congr fun v => ?_
    simp only [el,pos0,pos,eq0,eqD,d,D,i,I]
  have ej : joint0 = joint := by
    funext r owner
    simp only [joint0,joint,ed,et,ef,el,d,D,i,I]
    rw [dn,df]
  have eo : old0 = old := by
    funext j
    ext x
    simp only [old0,old,recRows,mem_filter]
    rfl
  have ec : change0 = amend := by
    funext a b C n
    simp only [change0,eo,amend]
    split_ifs
    · rfl
    · ext x
      simp only [mem_sdiff,mem_union]
    · rfl
  have ew : own0 = own := rfl
  have ok : ok0 = fits := by
    funext a b C
    simp only [ok0,fits,eo,ew,ec,ej,k,K]
    rw [dn]
  rw [ok,dn]
  exact sol
end Reed
