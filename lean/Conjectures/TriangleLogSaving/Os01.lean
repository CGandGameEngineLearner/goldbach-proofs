import Mathlib
import Conjectures.TriangleLogSaving.Os01.Result

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in

theorem Conjectures.TriangleLogSaving.Os01 : (open scoped Classical in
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
let small := fun C : Finset ℕ => C ⊆ D ∧ C ∉ B ∧ C.card ≤ 85
let basic := fun H : Finset (Finset ℕ) => ∀ C ∈ H, small C
let quads := fun M : Finset (Finset ℕ) => (M.powersetCard 4).filter fun F =>
  ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ ∀ C ∈ F, lin C m = 0
let free := fun M : Finset (Finset ℕ) => quads M = ∅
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
let both := fun H : Finset (Finset ℕ) => free (B ∪ H) ∧ sep (B ∪ H)
let sharp := fun (p : Finset (Finset ℕ) → Prop) (n : ℕ) =>
  (∃ H, p H ∧ H.card = n) ∧ ∀ H, p H → n ≤ H.card
∀ F : Finset (Finset ℕ), F ⊆ laws → ∅ ∈ F →
  (∀ X ∈ F, ∀ Y ∈ F, (X \ Y) ∪ (Y \ X) ∈ F) →
  let high := ∃ W ∈ F, Odd (W ∩ r 30).card ∧ 12 ∈ W
  let mid := ∃ W ∈ F, Odd (W ∩ r 30).card
  sharp (fun H => basic H ∧ both H ∧ ∀ C ∈ H, ∀ W ∈ F, Even (C ∩ W).card)
    (if high then 10 else if mid then 9 else 6)) := by
  intro D' I' tape' row' L' B' lin' laws' small' basic' quads' free' tests' hit' count' three' four' sep' both' sharp'
  have hrow : row' = OS01.r := by
    funext i
    ext x
    simp only [row', OS01.r,K.given,@Finset.mem_filter]
    rfl
  have hL : L' = OS01.L := by
    unfold L' OS01.L K.L
    congr 25 <;> apply Subsingleton.elim
  have hB : B' = OS01.B := by
    ext C
    simp only [B', OS01.B, @Finset.mem_image, @Finset.mem_sdiff,hL,hrow]
    rfl
  have hlin : lin' = OS01.lin := by
    funext C w
    unfold lin' OS01.lin K.lin
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ C <;> simp [hi]
  have hlaws : laws' = OS01.laws := by
    ext W
    simp only [laws',OS01.laws,@Finset.mem_filter,hB]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun C => imp_congr_right fun _ => ?_))
    apply iff_of_eq
    apply congrArg Even
    apply congrArg Finset.card
    ext i
    simp only [@Finset.mem_inter]
  have hquads : quads' = OS01.quads := by
    funext M
    ext F
    simp only [quads', OS01.quads, @Finset.mem_filter,hlin]
    rfl
  have htests : tests' = OS01.tests := by
    ext t
    rcases t with ⟨x,y,z,u⟩
    simp only [tests', OS01.tests, @Finset.mem_filter]
    refine and_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
    apply iff_of_eq
    congr 15 <;> apply Subsingleton.elim
  have hhit : hit' = OS01.hit := by
    funext C t
    rcases t with ⟨x,y,z,u⟩
    simp only [hit',OS01.hit]
  have hcount : count' = OS01.count := by
    funext M t
    apply congrArg Finset.card
    ext C
    simp only [@Finset.mem_filter,hhit]
  have hv : basic' = OS01.basic := by
    funext M
    dsimp only [basic',OS01.basic,small',OS01.small]
    rw [hB]
    rfl
  have hf : free' = OS01.free := by
    funext M
    dsimp only [free',OS01.free]
    rw [hquads]
  have ht : three' = OS01.three := by
    funext M
    dsimp only [three',OS01.three]
    rw [htests,hcount]
  have hu : four' = OS01.four := by
    funext M
    dsimp only [four',OS01.four]
    rw [htests,hcount]
  have hs : sep' = OS01.sep := by
    funext M
    dsimp only [sep',OS01.sep]
    rw [ht,hu]
  have hb : both' = OS01.both := by
    funext M
    dsimp only [both',OS01.both]
    rw [hf,hB,hs]
    congr 12 <;> apply Subsingleton.elim
  rw [hlaws,hv,hb]
  rw [show sharp' = OS01.sharp from rfl]
  intro F hF e c
  have z := OS01.result F hF e (by
    intro X hx Y hy
    exact Eq.mp (congrArg (fun Z => Z ∈ F) (by
      ext i
      simp only [@Finset.mem_union,@Finset.mem_sdiff])) (c X hx Y hy))
  rw [hrow]
  intro high' mid'
  have hh : high' = OS01.high F := by
    dsimp only [high',OS01.high]
    congr! 22
  have hm : mid' = OS01.mid F := by
    dsimp only [mid',OS01.mid]
    congr! 22
  rw [hh,hm]
  apply Eq.mp _ z
  unfold OS01.accepts
  congr! 22
