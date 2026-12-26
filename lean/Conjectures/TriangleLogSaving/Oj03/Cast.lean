import Mathlib
import Conjectures.TriangleLogSaving.Oj03.Data

/- RawThree -/

namespace J
open Finset
open scoped Classical
def tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
def byteAt (x j : ℕ) := (tape / 2^(8*(6*x+j))) % 256
def old (i : ℕ) := D.filter fun x => ∃ j ∈ Finset.range 6, byteAt x j = i+1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 160000000 in
theorem coord : (List.range 176).all (fun i => (List.range 171).all fun x =>
  ((List.range 6).any fun j => byteAt x j == i+1) == (code0 i).testBit x) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem bounded : (List.range 171).all (fun x =>
    (List.range 6).all fun j => decide (byteAt x j ≤ 176)) = true := by decide +kernel

theorem old_eq : old = r := by
  funext i
  ext x
  simp only [old,r,mem_filter]
  refine and_congr_right fun hx => ?_
  have hX := List.mem_range.mpr (mem_range.mp hx)
  by_cases hi : i < 176
  · have h := List.all_eq_true.mp (List.all_eq_true.mp coord i (List.mem_range.mpr hi)) x hX
    rw [← beq_iff_eq.mp h]
    simp [List.any_eq_true]
  · have hl : packed0 < 2^(171*i) := lt_of_lt_of_le
      (show packed0 < 2^(171*176) by decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hn : ¬ ∃ j ∈ range 6, byteAt x j = i+1 := by
      rintro ⟨j,hj,he⟩
      have le := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp bounded x hX)
        j (List.mem_range.mpr (mem_range.mp hj)))
      omega
    rw [iff_false_intro hn]
    simp [code0,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt hl]
end J

/- Recast -/

namespace J
open Finset
open scoped Classical
set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
theorem recast (hv : valid best) (hp : passes N (row best))
    (hc : (quads (row best)).card = 798)
    (hu : ∀ f, valid f → passes N (row f) → (quads (row f)).card ≤ 798 → ∀ i ∈ G, f i = best i) :
    (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let L : Finset ℕ := {30,37,47,103,121,173}
let B := (I \ L).image r
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let laws := D.powerset.filter fun W => Even W.card ∧ ∀ U ∈ B, Even (U ∩ W).card
let ok := fun U : Finset ℕ => ∀ W ∈ laws, Even (U ∩ W).card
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
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let passes := fun (A : Finset ℕ) (h : ℕ → Finset ℕ) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (A.filter fun i => sep (h i) x y ∧ sep (h i) x z).card ∧
    ∀ t ∈ D, t ≠ x → t ≠ y → t ≠ z →
    2 ≤ (A.filter fun i => sep (h i) x y ∧ ¬ sep (h i) z t).card
let X := G.biUnion orig
let valid := fun (f : ℕ → Finset ℕ) =>
  G.biUnion f = X ∧ ∀ i ∈ G, (f i).card = 3 ∧ ok (row f i)
let best := fun i : ℕ =>
  if i = 30 then ({10,78,170} : Finset ℕ) else
  if i = 37 then ({61,79,95} : Finset ℕ) else
  if i = 47 then ({39,45,51} : Finset ℕ) else
  if i = 103 then ({9,77,96} : Finset ℕ) else
  if i = 121 then ({7,105,112} : Finset ℕ) else
  if i = 173 then ({34,44,67} : Finset ℕ) else
  if i = 175 then ({40,124,154} : Finset ℕ) else
  ∅
let quads := fun (h : ℕ → Finset ℕ) =>
  (N.powersetCard 4).filter fun F => ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ i ∈ F, lin (h i) m = 0
valid best ∧ passes N (row best) ∧ (quads (row best)).card = 798 ∧
  ∀ f, valid f → passes N (row f) → (quads (row f)).card ≤ 798 → ∀ i ∈ G, f i = best i) := by
  intro d ii raw rr le bb lin0 laws0 ok0 n gg src0 row0 orig0 sep0 pass0 xx va0 best0 qs0
  have same {α : Type} (s : Finset α) (q p : α → Prop) (dq : DecidablePred q)
      (dp : DecidablePred p) (he : ∀ a ∈ s, q a ↔ p a) :
      @Finset.filter α q dq s = @Finset.filter α p dp s := by
    ext x
    simp only [mem_filter]
    exact and_congr_right (he x)
  have dn : (fun a b : ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ℕ) := Subsingleton.elim _ _
  have df : (fun a b : Finset ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Finset ℕ)) := Subsingleton.elim _ _
  have re : rr = r := by
    rw [← old_eq]
    funext i
    unfold rr old
    refine same _ _ _ _ _ ?_
    intro x _
    rfl
  have ll : le = L := by
    unfold le L
    rw [dn]
  have ge : gg = G := by
    unfold gg G
    rw [ll,dn]
  have be : bb = B := by
    simp only [bb,B,ll,re,ii,I]
    rw [dn,df]
  have lw : laws0 = laws := by
    unfold laws0 laws
    refine same _ _ _ _ _ ?_
    intro F _
    rw [be,dn]
  have oe0 : ok0 = ok := by
    unfold ok0 ok
    rw [lw,dn]
  have el : lin0 = lin := by
    funext U w
    unfold lin0 lin
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ U <;> simp only [hx,ite_true,ite_false]
  have se : src0 = src := by
    funext i
    by_cases h : i = 175 <;> simp only [src0,src,h,re,ite_true,ite_false]
  have ro : row0 = row := by
    funext f i
    by_cases h : i ∈ G <;> simp only [row0,row,se,ge,h,ite_true,ite_false]
    all_goals try rw [dn]
  have oe : orig0 = orig := by
    funext i
    unfold orig0 orig
    rw [dn]
    split_ifs <;> rfl
  have ee : best0 = best := by
    funext i
    unfold best0 best
    rw [dn]
    split_ifs <;> rfl
  have xe : xx = X := by
    unfold xx X
    rw [ge,oe,dn]
  have ve : va0 = valid := by
    unfold va0 valid
    rw [ge,xe,oe0,ro,dn]
  have pe : pass0 = passes := by
    funext A h
    apply propext
    unfold pass0 passes
    refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun y =>
      forall_congr' fun _ => forall_congr' fun z => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => and_congr ?_ ?_
    · apply iff_of_eq
      apply congrArg (fun a : Finset ℕ => 2 ≤ a.card)
      exact same _ _ _ _ _ (fun _ _ => Iff.rfl)
    · refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
        forall_congr' fun _ => forall_congr' fun _ => ?_
      apply iff_of_eq
      apply congrArg (fun a : Finset ℕ => 2 ≤ a.card)
      exact same _ _ _ _ _ (fun _ _ => Iff.rfl)
  have qe : qs0 = quads := by
    funext f
    unfold qs0 quads
    refine same _ _ _ _ _ ?_
    intro F _
    rw [el]
    <;> rfl
  rw [ve,pe,ro,ee,qe,ge]
  exact ⟨hv,hp,hc,hu⟩
end J
