import Mathlib
import Conjectures.TriangleLogSaving.Os03.Bad
import Conjectures.TriangleLogSaving.Os03.BaseRank
import Conjectures.TriangleLogSaving.Os03.Bound
import Conjectures.TriangleLogSaving.Os03.Cast
import Conjectures.TriangleLogSaving.Os03.Combine
import Conjectures.TriangleLogSaving.Os03.Core
import Conjectures.TriangleLogSaving.Os03.Decision
import Conjectures.TriangleLogSaving.Os03.Dimension
import Conjectures.TriangleLogSaving.Os03.Finish
import Conjectures.TriangleLogSaving.Os03.Fit
import Conjectures.TriangleLogSaving.Os03.Gaps
import Conjectures.TriangleLogSaving.Os03.Geometry
import Conjectures.TriangleLogSaving.Os03.Guide
import Conjectures.TriangleLogSaving.Os03.Inventory
import Conjectures.TriangleLogSaving.Os03.Join
import Conjectures.TriangleLogSaving.Os03.Label
import Conjectures.TriangleLogSaving.Os03.Law
import Conjectures.TriangleLogSaving.Os03.LocalSet
import Conjectures.TriangleLogSaving.Os03.MapBack
import Conjectures.TriangleLogSaving.Os03.Mark
import Conjectures.TriangleLogSaving.Os03.MaskCover
import Conjectures.TriangleLogSaving.Os03.Own
import Conjectures.TriangleLogSaving.Os03.Pass0
import Conjectures.TriangleLogSaving.Os03.Pass1
import Conjectures.TriangleLogSaving.Os03.Pass2
import Conjectures.TriangleLogSaving.Os03.Pass3
import Conjectures.TriangleLogSaving.Os03.Pass4
import Conjectures.TriangleLogSaving.Os03.Pass5
import Conjectures.TriangleLogSaving.Os03.Pass6
import Conjectures.TriangleLogSaving.Os03.Pass7
import Conjectures.TriangleLogSaving.Os03.Probe
import Conjectures.TriangleLogSaving.Os03.Raised
import Conjectures.TriangleLogSaving.Os03.Sample
import Conjectures.TriangleLogSaving.Os03.Sec0
import Conjectures.TriangleLogSaving.Os03.Sec1
import Conjectures.TriangleLogSaving.Os03.Sec2
import Conjectures.TriangleLogSaving.Os03.Sec3
import Conjectures.TriangleLogSaving.Os03.Sec4
import Conjectures.TriangleLogSaving.Os03.Sec5
import Conjectures.TriangleLogSaving.Os03.Sec6
import Conjectures.TriangleLogSaving.Os03.Sec7
import Conjectures.TriangleLogSaving.Os03.Sec8
import Conjectures.TriangleLogSaving.Os03.Sector
import Conjectures.TriangleLogSaving.Os03.ShelfA
import Conjectures.TriangleLogSaving.Os03.ShelfB
import Conjectures.TriangleLogSaving.Os03.SubA
import Conjectures.TriangleLogSaving.Os03.SubB
import Conjectures.TriangleLogSaving.Os03.SubC
import Conjectures.TriangleLogSaving.Os03.SubD
import Conjectures.TriangleLogSaving.Os03.Tape
import Conjectures.TriangleLogSaving.Os03.Tested
import Conjectures.TriangleLogSaving.Os03.Upper
import Conjectures.TriangleLogSaving.Os03.Witness

theorem Conjectures.TriangleLogSaving.Os03 : (open scoped Classical in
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
let full := fun M : Finset (Finset ℕ) =>
  ∀ d : ℕ → ℝ, (∀ C ∈ M, lin C d = 0) → ∀ x ∈ D, d x = 0
let live := fun C => ∃ d : ℕ → ℝ, (∀ U ∈ B, lin U d = 0) ∧ lin C d ≠ 0
let act := fun H : Finset (Finset ℕ) => H.filter live
let profile := fun (p : Finset (Finset ℕ) → Prop) (k : ℕ) =>
  (E.powersetCard k).filter fun A => ∃ H, p H ∧ act H = A
let ten := fun H : Finset (Finset ℕ) => H ⊆ E ∧ H.card = 10 ∧ sep (B ∪ H)
let P := profile ten 2
(∀ H, ten H → (act H).card ≤ 2) ∧ P.card = 12 ∧ (P.filter fun A => full (B ∪ A)).card = 8) := by
  exact F.recast F.result
