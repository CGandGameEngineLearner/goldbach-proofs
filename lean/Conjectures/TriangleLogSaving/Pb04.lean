import Mathlib

import Conjectures.TriangleLogSaving.Pb04.SwResult

/- Classify single replacements by checking the 4777 possible signatures.
   SwScan reduces the list to 220 pairs. SwDeny rules out 27 with explicit
   positive signals. For the others SwHead applies Pb05 and SwLift uses
   independent integer relations after the prescribed row deletion. -/

open Finset F F.Nine
open scoped Classical

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in

theorem Conjectures.TriangleLogSaving.Pb04 : (open scoped Classical in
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
let small := fun C : Finset ℕ => C ⊆ D ∧ C ∉ B ∧ C.card ≤ 85
let quads := fun M : Finset (Finset ℕ) => (M.powersetCard 4).filter fun F =>
  ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ ∀ C ∈ F, lin C m = 0
let free := fun M : Finset (Finset ℕ) => quads M = ∅
let E := D.powerset.filter fun C => small C ∧ ok C ∧ free (insert C B)
let tests := (D ×ˢ D ×ˢ D ×ˢ D).filter fun t =>
  let (x,y,z,u) := t
  (x = z ∧ y < u ∧ x ≠ y ∧ x ≠ u) ∨ (x < y ∧ z < u ∧ ({x,y,z,u} : Finset ℕ).card = 4)
let hit := fun (C : Finset ℕ) (t : ℕ × ℕ × ℕ × ℕ) =>
  let (x,y,z,u) := t
  (x ∈ C ↔ y ∉ C) ∧ (if x = z then (x ∈ C ↔ u ∉ C) else (z ∈ C ↔ u ∈ C))
let count := fun (M : Finset (Finset ℕ)) (t : ℕ × ℕ × ℕ × ℕ) => (M.filter fun C => hit C t).card
let three := fun M => ∀ t ∈ tests, t.1 = t.2.2.1 → 2 ≤ count M t
let four := fun M => ∀ t ∈ tests, t.1 ≠ t.2.2.1 → 2 ≤ count M t
let sep := fun M => three M ∧ four M
let live := fun C => ∃ d : ℕ → ℝ, (∀ U ∈ B, lin U d = 0) ∧ lin C d ≠ 0
let act := fun H : Finset (Finset ℕ) => H.filter live
let H₀ : Finset (Finset ℕ) := {{12,142},{80,86,90},{83,119,132},{0,17,30,63,135,141},{124,126,169},{46,121,131,164},{55,134,148},{83,91,135,139,158},{0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170},{164,165},{21,34,35,63,67,76,78,85,89,99,158,160},{37,43}}
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
let inj := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → same M w v → eqD w v
let safe := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ C ∈ M, inj p (M.erase C)
let fixedThree : Finset (Finset ℕ) := {{20,29,31},{29,50},{37,53}}
let master := H₀ ∪ fixedThree
let admiss := fun H : Finset (Finset ℕ) => H ⊆ E ∧ free (B ∪ H) ∧ sep (B ∪ H) ∧ safe pos (B ∪ H)
let optimum := (E.powersetCard 15).filter admiss
let adj := optimum.filter fun H => (master \ H).card = 1
let v : Finset ℕ := {12,80,83,86,90,119,132,142}
adj.card = 193 ∧
(adj.filter fun H => (act H).card ≠ 7) =
  {insert v (master.erase {12,142}),insert v (master.erase {83,119,132})} ∧
∀ H ∈ adj, (act H).card = 6 ∨ (act H).card = 7) := by
  intro d ii raw rr le bb lin0 laws0 ok0 sm0 quad0 free0 ep0 tests0 hit0 count0 tri0 four0 sep0
    live0 act0 h00 pos0 eqD0 same0 inj0 safe0 fix0 master0 adm0 opt0 adj0 v0
  have same_filter {α : Type} (s : Finset α) (q p : α → Prop) (dq : DecidablePred q)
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
    refine same_filter _ _ _ _ _ ?_
    intro x _
    rfl
  have ll : le = L := by
    unfold le L
    rw [dn]
  have be : bb = B := by
    simp only [bb,B,ll,re,ii,I]
    rw [dn,df]
  have lw : laws0 = laws := by
    unfold laws0 laws
    refine same_filter _ _ _ _ _ ?_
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
  have sm : sm0 = small := by
    unfold sm0 small
    rw [be]
    rfl
  have qu : quad0 = quads := by
    funext M
    unfold quad0 quads
    refine same_filter _ _ _ _ _ ?_
    intro G _
    rw [el]
    rfl
  have fr : free0 = free := by
    unfold free0 free
    rw [qu]
  have ts : tests0 = tests := by
    unfold tests0 tests
    refine same_filter _ _ _ _ _ ?_
    intro t _
    rw [dn]
  have hh : hit0 = hit := by
    funext V t
    obtain ⟨x,y,z,w⟩ := t
    by_cases he : x = z <;> simp only [hit0,hit,he,ite_true,ite_false]
  have cc : count0 = count := by
    funext V t
    unfold count0 count
    apply congrArg Finset.card
    refine same_filter _ _ _ _ _ ?_
    intro C _
    rw [hh]
  have th : tri0 = three := by
    unfold tri0 three
    rw [ts,cc]
  have fo : four0 = four := by
    unfold four0 four
    rw [ts,cc]
  have se : sep0 = sep := by
    unfold sep0 sep
    rw [th,fo]
  have sh : same0 = same := by
    unfold same0 same
    rw [el]
  have ih : inj0 = inj := by
    unfold inj0 inj
    rw [sh]
    rfl
  have sa : safe0 = safe := by
    unfold safe0 safe
    rw [ih,df]
  have ep : ep0 = E := by
    unfold ep0 E
    refine same_filter _ _ _ _ _ ?_
    intro C _
    rw [sm,oe0,fr,be,df]
  have lv : live0 = live := by
    unfold live0 live
    rw [be,el]
  have ac : act0 = act := by
    funext G
    unfold act0 act
    refine same_filter _ _ _ _ _ ?_
    intro C _
    rw [lv]
  have ad : adm0 = admiss := by
    unfold adm0 admiss
    rw [ep,fr,se,sa,be,df]
    rfl
  have opt : opt0 = (E.powersetCard 15).filter admiss := by
    unfold opt0
    rw [ep]
    refine same_filter _ _ _ _ _ ?_
    intro G _
    rw [ad]
  have h0 : h00 = inserted := by
    unfold h00
    rw [F.Switch.restored,dn,df]
    rfl
  have fx : fix0 = fixedThree := by
    unfold fix0 fixedThree
    rw [dn,df]
  have mx : master0 = inserted ∪ fixedThree := by
    unfold master0
    rw [h0,fx,df]
  have aj : adj0 = F.Switch.adj := by
    unfold adj0 F.Switch.adj
    rw [opt]
    refine same_filter _ _ _ _ _ ?_
    intro G _
    rw [mx,df]
  have ve : v0 = F.Switch.V := by
    unfold v0 F.Switch.V
    rw [dn]
  have dff : (fun a b : Finset (Finset ℕ) => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Finset (Finset ℕ))) := Subsingleton.elim _ _
  have fin := F.Switch.conclusion
  rw [aj,ac,mx,ve,dn,df,dff]
  refine ⟨fin.1,?_,fin.2.2⟩
  refine Eq.trans ?_ fin.2.1
  refine same_filter _ _ _ _ _ ?_
  intro G _
  rfl
