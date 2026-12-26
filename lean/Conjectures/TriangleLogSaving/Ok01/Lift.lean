import Mathlib
import Conjectures.TriangleLogSaving.Ok01.Conversion

namespace K
open Finset
open scoped Classical
set_option maxRecDepth 65536 in
set_option maxHeartbeats 18000000 in
theorem bridge
    (correct : ∀ t : Bool, Q t = deck t)
    (dataOK : ∀ t : Bool, profile t (if t then 900 else 869) (if t then 468 else 457)) :
    (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let L : Finset ℕ := {30,37,47,103,121,173}
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let N := Finset.range 176
let G := insert 175 L
let src := fun i => if i = 175 then (∅ : Finset ℕ) else r i
let row := fun (f : ℕ → Finset ℕ) i => src i ∪ (if i ∈ G then f i else ∅)
let orig := fun i : ℕ =>
  if i = 30 then ({10,78,170} : Finset ℕ) else
  if i = 37 then ({45,61,95} : Finset ℕ) else
  if i = 47 then ({96,112,124} : Finset ℕ) else
  if i = 103 then ({7,9,77} : Finset ℕ) else
  if i = 121 then ({39,51,79} : Finset ℕ) else
  if i = 173 then ({34,44,67} : Finset ℕ) else
  if i = 175 then ({40,105,154} : Finset ℕ) else
  ∅
let alt := fun i => orig (if i = 103 then 121 else if i = 121 then 103 else i)
let quads := fun (h : ℕ → Finset ℕ) =>
  (N.powersetCard 4).filter fun F => ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ i ∈ F, lin (h i) m = 0
let profile := fun (f : ℕ → Finset ℕ) (c b : ℕ) =>
  let F := quads (row f)
  let count := fun E : Finset ℕ => (F.filter fun q => Disjoint q E).card
  F.card = c ∧ (∀ q ∈ F, (q ∩ G).card = 1) ∧
    (F.filter fun q => ∃ x ∈ D, ∀ i ∈ q, x ∈ row f i).card = 220 ∧
    count {121,173} = b ∧ ∀ E ∈ N.powersetCard 2, count E ≤ b → E = {121,173}
profile orig 869 457 ∧ profile alt 900 468) := by
  intro d raw rr le lin0 n gg src0 row0 orig0 alt0 qs0 p0
  have same {α : Type} (s : Finset α) (q p : α → Prop) (dq : DecidablePred q)
      (dp : DecidablePred p) (he : ∀ a ∈ s, q a ↔ p a) :
      @Finset.filter α q dq s = @Finset.filter α p dp s := by
    letI i := dq
    letI j := dp
    ext x
    simp only [mem_filter]
    exact and_congr_right (he x)
  have dn : (fun a b : ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ℕ) := Subsingleton.elim _ _
  have re : rr = K.given := by
    funext i
    unfold rr K.given
    refine same _ _ _ _ _ ?_
    intro x _
    rfl
  have ge : gg = K.extra := by
    simp only [gg,le,K.extra,K.L]
    rw [dn]
  have el : lin0 = K.lin := by
    funext U w
    unfold lin0 K.lin
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ U <;> simp only [hx,ite_true,ite_false]
  have se : src0 = K.src := by
    funext i
    by_cases h : i = 175 <;> simp only [src0,K.src,h,re,ite_true,ite_false]
  have ro : row0 = K.row := by
    funext f i
    by_cases h : i ∈ K.extra <;> simp only [row0,K.row,se,ge,h,ite_true,ite_false]
    all_goals try rw [dn]
  have oe : orig0 = K.orig := by
    funext i
    unfold orig0 K.orig
    rw [dn]
    split_ifs <;> rfl
  have ae : alt0 = alt := by
    funext i
    unfold alt0 alt
    rw [oe]
    split_ifs <;> rfl
  have qe : qs0 = qs := by
    funext f
    unfold qs0 qs
    refine same _ _ _ _ _ ?_
    intro F _
    rw [el]
    <;> rfl
  have res (t : Bool) (c b : ℕ) (ok : profile t c b) : p0 (opt t) c b := by
    have qeq : qs0 (row0 (opt t)) = deck t := by rw [qe, ro, qs_eq, correct]
    have g : gg = G := ge.trans (by decide)
    have fe :
        @Finset.filter (Finset ℕ) (fun q => ∃ x ∈ d, ∀ i ∈ q, x ∈ row0 (opt t) i)
          (fun q => Classical.propDecidable _) (deck t) =
        (deck t).filter (fun q => ∃ x ∈ D, ∀ i ∈ q, x ∈ R t i) := by
      refine same _ _ _ _ _ ?_
      intro q hq
      rw [← correct] at hq
      have sub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).1
      rw [ro]
      refine exists_congr fun x => and_congr_right fun _ =>
        forall_congr' fun i => forall_congr' fun hi => ?_
      rw [rowEq t (sub hi)]
    have fc (E : Finset ℕ) : @Finset.filter (Finset ℕ) (fun q => Disjoint q E)
          (fun q => Classical.propDecidable _) (deck t) =
        (deck t).filter (fun q => Disjoint q E) := by
      refine same _ _ _ _ _ ?_
      intro q _
      rfl
    simp only [p0,qeq,g,fe,fc]
    unfold profile at ok
    rw [dn]
    exact ok
  rw [oe, ae]
  exact ⟨res false 869 457 (dataOK false),res true 900 468 (dataOK true)⟩
end K
