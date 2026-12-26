import Mathlib
import Conjectures.TriangleLogSaving.Ok03.Exact
import Conjectures.TriangleLogSaving.Ok03.CoverCheck

/- SPDX-License-Identifier: Apache-2.0 -/

theorem Conjectures.TriangleLogSaving.Ok03 : (open scoped Classical in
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
let drops := fun (f : ℕ → Finset ℕ) (k : ℕ) =>
  (N.powersetCard k).filter fun E => ∃ d : ℕ → ℝ, (∃ x ∈ D, d x ≠ 0) ∧
    ∀ i ∈ N \ E, lin (row f i) d = 0
drops orig 4 = ∅ ∧ drops alt 3 = ∅ ∧
  drops alt 4 = {{43,56,89,132},{74,114,149,159}} ∧
  (drops orig 5).card = 2888 ∧ (drops alt 5).card = 3818 ∧
  (drops orig 5 ∩ drops alt 5).card = 63) := by
  extract_lets D tape r L lin N G src row orig alt drops
  have hmain := Conjectures.TriangleLogSaving.Ok03.Exact.main_ok03
    Conjectures.TriangleLogSaving.Ok03.CoverCheck.origAll
    Conjectures.TriangleLogSaving.Ok03.CoverCheck.altAll
    Conjectures.TriangleLogSaving.Ok03.CoverCheck.origAll_ok
    Conjectures.TriangleLogSaving.Ok03.CoverCheck.altAll_ok
    Conjectures.TriangleLogSaving.Ok03.CoverCheck.origCov_spec
    Conjectures.TriangleLogSaving.Ok03.CoverCheck.altCov_spec
  have htape : tape = Conjectures.TriangleLogSaving.Ok03.ExactDataO.tapeVal := rfl
  have hL : ∀ x, x ∈ L ↔ x ∈ Conjectures.TriangleLogSaving.Ok03.Exact.L := fun x => by
    simp only [L, Conjectures.TriangleLogSaving.Ok03.Exact.L, Finset.mem_insert, Finset.mem_singleton]
  have hG : ∀ x, x ∈ G ↔ x ∈ Conjectures.TriangleLogSaving.Ok03.Exact.G := fun x => by
    simp only [G, Conjectures.TriangleLogSaving.Ok03.Exact.G, Finset.mem_insert, hL]
  have hr : ∀ i, r i = Conjectures.TriangleLogSaving.Ok03.Exact.rFn i := fun i => by
    ext x
    simp only [r, Conjectures.TriangleLogSaving.Ok03.Exact.rFn, Finset.mem_filter, D,
      Conjectures.TriangleLogSaving.Ok03.Exact.D, htape]
  have hsrc : ∀ i, src i = Conjectures.TriangleLogSaving.Ok03.Exact.srcFn i := fun i => by
    dsimp only [src, Conjectures.TriangleLogSaving.Ok03.Exact.srcFn]
    by_cases hi : i = 175
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi, hr]
  have hrow : ∀ f i, row f i = Conjectures.TriangleLogSaving.Ok03.Exact.rowFn f i := fun f i => by
    ext x
    rw [Conjectures.TriangleLogSaving.Ok03.Exact.mem_rowFn_union]
    simp only [row, Finset.mem_union, hsrc]
    apply or_congr_right
    by_cases hg : i ∈ Conjectures.TriangleLogSaving.Ok03.Exact.G
    · have hg' : i ∈ G := (hG i).mpr hg
      rw [if_pos hg', if_pos hg]
    · have hg' : i ∉ G := fun h => hg ((hG i).mp h)
      rw [if_neg hg', if_neg hg]
  have hlin : ∀ U w, lin U w = Conjectures.TriangleLogSaving.Ok03.Exact.linFn U w := fun U w => by
    simp only [lin, Conjectures.TriangleLogSaving.Ok03.Exact.linFn, D,
      Conjectures.TriangleLogSaving.Ok03.Exact.D]
  have horig : orig = Conjectures.TriangleLogSaving.Ok03.Exact.origFn := by
    funext i
    dsimp only [orig, Conjectures.TriangleLogSaving.Ok03.Exact.origFn]
    by_cases h30 : i = 30
    · rw [if_pos h30, if_pos h30]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [if_neg h30, if_neg h30]
    by_cases h37 : i = 37
    · rw [if_pos h37, if_pos h37]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [if_neg h37, if_neg h37]
    by_cases h47 : i = 47
    · rw [if_pos h47, if_pos h47]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [if_neg h47, if_neg h47]
    by_cases h103 : i = 103
    · rw [if_pos h103, if_pos h103]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [if_neg h103, if_neg h103]
    by_cases h121 : i = 121
    · rw [if_pos h121, if_pos h121]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [if_neg h121, if_neg h121]
    by_cases h173 : i = 173
    · rw [if_pos h173, if_pos h173]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [if_neg h173, if_neg h173]
    by_cases h175 : i = 175
    · rw [if_pos h175, if_pos h175]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [if_neg h175, if_neg h175]
  have halt : alt = Conjectures.TriangleLogSaving.Ok03.Exact.altFn := by
    funext i
    dsimp only [alt, Conjectures.TriangleLogSaving.Ok03.Exact.altFn]
    rw [horig]
    by_cases h103 : i = 103
    · rw [if_pos h103, if_pos h103]
    rw [if_neg h103, if_neg h103]
    by_cases h121 : i = 121
    · rw [if_pos h121, if_pos h121]
    rw [if_neg h121, if_neg h121]
  have hdrops : ∀ f k, drops f k = Conjectures.TriangleLogSaving.Ok03.Exact.dropsFn f k := fun f k => by
    ext E
    dsimp only [drops, Conjectures.TriangleLogSaving.Ok03.Exact.dropsFn]
    rw [@Finset.mem_filter, @Finset.mem_filter]
    dsimp only [N, Conjectures.TriangleLogSaving.Ok03.Exact.N, D, Conjectures.TriangleLogSaving.Ok03.Exact.D]
    apply and_congr_right; intro _
    apply exists_congr; intro d
    apply and_congr_right; intro _
    apply forall_congr'; intro i
    rw [@Finset.mem_sdiff]
    change (i ∈ Finset.range 176 ∧ i ∉ E → lin (row f i) d = 0) ↔
      (i ∈ Finset.range 176 ∧ i ∉ E → Conjectures.TriangleLogSaving.Ok03.Exact.linFn (Conjectures.TriangleLogSaving.Ok03.Exact.rowFn f i) d = 0)
    apply imp_congr_right; intro _
    rw [hrow, hlin]
  rcases hmain with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdrops, horig]; exact h1
  · rw [hdrops, halt]; exact h2
  · rw [hdrops, halt, h3]
    ext S
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl) <;> [left; right; left; right] <;> ext x <;>
      simp only [Finset.mem_insert, Finset.mem_singleton]
  · rw [hdrops, horig]; exact h4
  · rw [hdrops, halt]; exact h5
  · rw [← h6]
    apply congrArg Finset.card
    ext E
    rw [@Finset.mem_inter, @Finset.mem_inter, hdrops, hdrops, horig, halt]
