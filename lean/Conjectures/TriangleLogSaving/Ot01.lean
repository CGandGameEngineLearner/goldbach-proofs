import Mathlib
import Conjectures.TriangleLogSaving.Ot01.Result

set_option maxRecDepth 16384 in
set_option maxHeartbeats 750000 in

theorem Conjectures.TriangleLogSaving.Ot01 : (open scoped Classical in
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
let valid := fun H : Finset (Finset ℕ) => ∀ C ∈ H, small C ∧ ok C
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
let both := fun H : Finset (Finset ℕ) => free (B ∪ H) ∧ sep (B ∪ H)
let full := fun M : Finset (Finset ℕ) =>
  ∀ d : ℕ → ℝ, (∀ C ∈ M, lin C d = 0) → ∀ x ∈ D, d x = 0
let live := fun C => ∃ d : ℕ → ℝ, (∀ U ∈ B, lin U d = 0) ∧ lin C d ≠ 0
let act := fun H : Finset (Finset ℕ) => H.filter live
let profile := fun (p : Finset (Finset ℕ) → Prop) (k : ℕ) =>
  (E.powersetCard k).filter fun A => ∃ H, p H ∧ act H = A
let eleven := fun H : Finset (Finset ℕ) => H.card = 11 ∧ valid H ∧ both H ∧ ∀ C ∈ H, full ((B ∪ H).erase C)
(∀ H, eleven H → (act H).card = 3 ∨ (act H).card = 4) ∧
profile eleven 3 = {{{12,142},{80,86,90},{83,119,132}}} ∧ (profile eleven 4).card = 40) := by
  intro D' I' tape' row' L' B' lin' laws' ok' small' valid' quads' free' E' tests' hit' count' three' four' sep' both' full' live' act' profile' eleven'
  have hrow : row' = OT01.r := by
    funext i
    ext x
    simp only [row', OT01.r,K.given,@Finset.mem_filter]
    rfl
  have hL : L' = OT01.L := by
    unfold L' OT01.L K.L
    congr 25 <;> apply Subsingleton.elim
  have hB : B' = OT01.B := by
    ext C
    simp only [B', OT01.B, @Finset.mem_image, @Finset.mem_sdiff,hL,hrow]
    rfl
  have hlin : lin' = OT01.lin := by
    funext C w
    unfold lin' OT01.lin K.lin
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ C <;> simp [hi]
  have hlaws : laws' = OT01.laws := by
    ext W
    simp only [laws',OT01.laws,@Finset.mem_filter,hB]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun C => imp_congr_right fun _ => ?_))
    apply iff_of_eq
    apply congrArg Even
    apply congrArg Finset.card
    ext i
    simp only [@Finset.mem_inter]
  have hok : ok' = OT01.ok := by
    funext U
    simp only [ok',OT01.ok,hlaws]
    apply propext
    refine forall_congr' fun W => imp_congr_right fun _ => ?_
    apply iff_of_eq
    apply congrArg Even
    apply congrArg Finset.card
    ext i
    simp only [@Finset.mem_inter]
  have hquads : quads' = OT01.quads := by
    funext M
    ext F
    simp only [quads', OT01.quads, @Finset.mem_filter,hlin]
    rfl
  have htests : tests' = OT01.tests := by
    ext t
    rcases t with ⟨x,y,z,u⟩
    simp only [tests', OT01.tests, @Finset.mem_filter]
    refine and_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
    apply iff_of_eq
    congr 15 <;> apply Subsingleton.elim
  have hhit : hit' = OT01.hit := by
    funext C t
    rcases t with ⟨x,y,z,u⟩
    simp only [hit',OT01.hit]
  have hcount : count' = OT01.count := by
    funext M t
    apply congrArg Finset.card
    ext C
    simp only [@Finset.mem_filter,hhit]
  have hv : valid' = OT01.valid := by
    funext M
    dsimp only [valid',OT01.valid,small',OT01.small]
    rw [hB,hok]
    rfl
  have hf : free' = OT01.free := by
    funext M
    dsimp only [free',OT01.free]
    rw [hquads]
  have ht : three' = OT01.three := by
    funext M
    dsimp only [three',OT01.three]
    rw [htests,hcount]
  have hu : four' = OT01.four := by
    funext M
    dsimp only [four',OT01.four]
    rw [htests,hcount]
  have hs : sep' = OT01.sep := by
    funext M
    dsimp only [sep',OT01.sep]
    rw [ht,hu]
  have hb : both' = OT01.both := by
    funext M
    dsimp only [both',OT01.both]
    rw [hf,hB,hs]
    congr 12 <;> apply Subsingleton.elim
  have hfull : full' = OT01.full := by
    funext M
    dsimp only [full',OT01.full]
    rw [hlin]
    rfl
  have hel : eleven' = OT01.eleven := by
    funext X
    dsimp only [eleven',OT01.eleven]
    rw [hv,hb,hfull,hB]
    congr! 16
  have hE : E' = OT01.E := by
    ext C
    simp only [E', OT01.E, @Finset.mem_filter]
    simp only [small', OT01.small, hB, hok, hf]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    apply iff_of_eq
    apply congrArg OT01.free
    ext U
    simp only [@Finset.mem_insert]
  have hl : live' = OT01.live := by
    funext C
    dsimp only [live',OT01.live]
    rw [hB,hlin]
  have ha : act' = OT01.act := by
    funext X
    ext C
    simp only [act',OT01.act,@Finset.mem_filter,hl]
  have hp : profile' = OT01.profile := by
    funext p k
    ext X
    simp only [profile',OT01.profile,@Finset.mem_filter,hE,ha]
  rw [ha,hel,hp]
  apply Eq.mp _ OT01.result
  congr! 16
