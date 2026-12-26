import Conjectures.TriangleLogSaving.Ok02.Lower
import Conjectures.TriangleLogSaving.Ok02.Upper

namespace OK2
open Finset
open scoped Classical

private lemma winSpec : ∀ E ∈ wins, E ⊆ N ∧ E.card = 11 ∧ ¬ G ⊆ E := by
  decide +kernel

lemma result : (∀ E ∈ N.powerset, hitAll E → 11 ≤ E.card) ∧
    ((N.powersetCard 11).filter hitAll).card = 5 := by
  refine ⟨fun _ _ h => (lower h).1,?_⟩
  have eq : (N.powersetCard 11).filter hitAll = wins := by
    ext E
    rw [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨_,hc⟩,hh⟩
      exact (lower hh).2 hc
    · intro hw
      obtain ⟨hN,hc,hG⟩ := winSpec E hw
      exact ⟨⟨hN,hc⟩,hG,fun _ hq => cover hq E hw⟩
  rw [eq]
  decide

end OK2

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Conjectures.TriangleLogSaving.Ok02 : (open scoped Classical in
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
let quads := fun (h : ℕ → Finset ℕ) =>
  (N.powersetCard 4).filter fun F => ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ i ∈ F, lin (h i) m = 0
let hitAll := fun E : Finset ℕ => ¬ G ⊆ E ∧ ∀ q ∈ quads (row orig), (q ∩ E).Nonempty
(∀ E ∈ N.powerset, hitAll E → 11 ≤ E.card) ∧
  ((N.powersetCard 11).filter hitAll).card = 5) := by
  classical
  intro d tape' r' l lin' n g src' row' orig' quads' hit'
  have hl : l = OK2.L := by
    ext x
    simp only [l, OK2.L, @Finset.mem_insert, Finset.mem_singleton]
  have hg : g = OK2.G := by
    ext x
    simp only [g, OK2.G, @Finset.mem_insert, hl]
  have hr : r' = OK2.r := by
    funext i
    ext x
    simp only [r', OK2.r, @Finset.mem_filter] <;> rfl
  have hs : src' = OK2.src := by
    funext i
    by_cases hi : i = 175 <;> simp only [src',OK2.src,hi,hr,ite_true,ite_false,eq_self]
  have hrow : row' = OK2.row := by
    funext f i
    ext x
    by_cases hi : i ∈ OK2.G
    · have hi' : i ∈ g := hg.symm ▸ hi
      simp only [row', OK2.row, @Finset.mem_union, if_pos hi', if_pos hi, hs]
    · have hi' : i ∉ g := hg.symm ▸ hi
      simp only [row', OK2.row, @Finset.mem_union, if_neg hi', if_neg hi, hs]
  have ho : orig' = OK2.orig := by
    funext i
    dsimp only [orig',OK2.orig]
    split_ifs <;> ext x <;> simp only [@Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] <;> rfl
  have hlin : lin' = OK2.lin := by
    funext U w
    dsimp only [lin', OK2.lin]
    apply Finset.sum_congr (show d = OK2.D from rfl)
    intro i _
    by_cases hi : i ∈ U
    · simp only [if_pos hi]
    · simp only [if_neg hi]
  have hq : quads' = OK2.quads := by
    funext H
    apply Finset.ext
    intro F
    dsimp only [quads',OK2.quads]
    rw [@Finset.mem_filter, @Finset.mem_filter]
    apply and_congr Iff.rfl
    apply exists_congr
    intro m
    apply and_congr Iff.rfl
    apply forall_congr'
    intro i
    apply forall_congr'
    intro _
    rw [hlin]
  have he : hit' = OK2.hitAll := by
    funext E
    apply propext
    dsimp only [hit',OK2.hitAll]
    rw [hg,hq,hrow,ho]
    <;> simp only [Finset.Nonempty,@Finset.mem_inter]
  constructor
  · intro E hm ht
    rw [he] at ht
    exact (OK2.lower ht).1
  · refine Eq.trans (congrArg Finset.card ?_) OK2.result.2
    apply Finset.ext
    intro E
    rw [@Finset.mem_filter,@Finset.mem_filter,he] <;> rfl
