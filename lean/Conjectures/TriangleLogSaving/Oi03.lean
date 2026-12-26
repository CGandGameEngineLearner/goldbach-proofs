import Mathlib
import Conjectures.TriangleLogSaving.Oi03.Data
import Conjectures.TriangleLogSaving.Oi03.Even
import Conjectures.TriangleLogSaving.Oi03.Linear
import Conjectures.TriangleLogSaving.Oi03.Lower
import Conjectures.TriangleLogSaving.Oi03.Pairs
import Conjectures.TriangleLogSaving.Oi03.Tree

/- Decompose repairs by containment in a parent. For the wide case we
   use the exhaustive cut tree developed for OI01. In the narrow case
   explicit five-point configurations force the pairs in each parent
   to have equal membership. The parity test now leaves only row 13. -/
open Orchard Finset
open scoped Classical

namespace Orchard

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem locations : ∀ i ∈ P,
    (164 ∈ cells (rowCode i) → i = 6 ∨ i = 13 ∨ i = 19) ∧
    (99 ∈ cells (rowCode i) → 121 ∉ cells (rowCode i)) := by decide +kernel

theorem found : fixes = solutions := by
  apply Subset.antisymm
  · intro U hu
    obtain ⟨hp,ok⟩ := mem_filter.mp hu
    by_cases h : ∀ i ∈ P, ¬ U ⊆ r i
    · exact mem_union_right core (Repair.choose (wide_only actual (mem_filter.mpr ⟨hp,h⟩)) ok)
    push Not at h
    obtain ⟨i,hi,sub⟩ := h
    have v := locations i hi
    rw [← actual i (Book.par_sub hi)] at v
    have ha : 164 ∈ U := by
      by_contra hn
      have s : 99 ∈ U := by by_contra he; exact hn (ok.2.1.mpr he)
      have t : 121 ∈ U := by by_contra he; exact hn (ok.2.2.mpr he)
      exact v.2 (sub s) (sub t)
    apply mem_union_left
    rcases v.1 (sub ha) with rfl|rfl|rfl
    · exact parity6 actual hp sub ha ok (coupled6 actual hp sub ha)
    · exact parity13 actual hp sub ha ok (coupled13 actual hp sub ha)
    · exact parity19 actual hp sub ha ok (coupled19 actual hp sub ha)
  · intro U hu
    exact mem_filter.mpr ⟨solutions_pool actual hu,Repair.all_pass hu⟩

theorem result : fixes.card = 27 ∧ ∀ U ∈ fixes, spanTest keep3 U := by
  rw [found]
  exact ⟨Repair.number,Span.complete_span actual⟩

end Orchard

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.TriangleLogSaving.Oi03 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lost : Finset ℕ := {30,37,47,103,121,173}
let keep := I \ lost
let B := keep.image r
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let pool := D.powerset.filter fun U =>
  U.Nonempty ∧ U.card ≤ 85 ∧ U ∉ B ∧
  ¬ ∃ F ∈ (insert U B).powersetCard 4, ∃ m : ℕ → ℝ,
    (∀ i ∈ D, 0 < m i) ∧ ∀ V ∈ F, lin V m = 0
let spanTest := fun (L : Finset ℕ) (U : Finset ℕ) =>
  ∀ w : ℕ → ℝ, (∀ i ∈ L, lin (r i) w = 0) → lin U w = 0
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let W : Finset ℕ := {0,1,2,3,4,9,11,19,20,21,22,25,26,28,30,31,32,33,34,35,37,43,44,45,53,54,55,57,58,62,63,64,65,66,67,69,71,72,73,78,79,80,83,84,85,86,87,91,99,104,105,107,108,109,110,111,113,114,121,122,124,126,127,128,132,134,135,138,139,145,146,150,152,154,155,156,159,163,164,165}
let fixes := pool.filter fun U => Even (U ∩ W).card ∧ sep U 164 99 ∧ sep U 164 121
fixes.card = 27 ∧ ∀ U ∈ fixes, spanTest (keep \ {27,124,137}) U) := by
  have con := Orchard.result
  intro d i t g lost0 keep0 b lin0 pool0 span0 sep0 w0 fix0
  have er : g = Orchard.r := by
    funext j
    ext x
    simp only [g,Orchard.r,mem_filter]
    rfl
  have eb : b = Orchard.B := by
    ext u
    simp only [b, Orchard.B, er, keep0, Orchard.keep, lost0, Orchard.lost,
      mem_image,mem_sdiff,mem_insert,mem_singleton]
    rfl
  have el : lin0 = Orchard.lin := by
    funext U w
    unfold lin0 Orchard.lin
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ U <;> simp only [hx,ite_true,ite_false]
  have ep : pool0 = Orchard.pool := by
    ext U
    simp only [pool0,Orchard.pool,mem_filter,eb,el,Finset.mem_powersetCard,Finset.subset_iff,
      Finset.mem_insert]
    rfl
  have et : span0 = Orchard.spanTest := by
    funext L U
    unfold span0 Orchard.spanTest
    rw [el,er]
  have eW : w0 = Orchard.W := by
    ext z
    simp only [w0,Orchard.W,mem_insert,mem_singleton]
  have ef : fix0 = Orchard.fixes := by
    ext U
    simp only [fix0,Orchard.fixes,mem_filter,ep,pass3,sep0,sep,eW]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    apply iff_of_eq
    apply congrArg Even
    apply congrArg card
    ext z
    simp only [mem_inter]
  rw [ef,et]
  exact ⟨con.1,by
    intro U hu
    have h := con.2 U hu
    convert h using 1
    ext z
    simp only [keep0,Orchard.keep3,Orchard.keep,lost0,Orchard.lost,mem_sdiff,mem_insert,mem_singleton]
    rfl⟩
