import Mathlib
import Conjectures.TriangleLogSaving.Or03.Weighted
import Conjectures.TriangleLogSaving.Or03.Counts
import Conjectures.TriangleLogSaving.Or03.Lower

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in

theorem Conjectures.TriangleLogSaving.Or03 : (open scoped Classical in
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
let P : Finset (ℕ × ℕ × ℕ × ℕ) := {(0,92,0,126),(12,46,12,126),(46,43,46,47),(63,34,63,95),(91,37,91,62),(126,0,126,42),(148,100,148,134),(158,112,158,139),(164,99,164,121),(14,126,15,117),(32,80,42,139),(55,154,101,108),(90,140,40,142)}
let W : Finset (ℕ × ℕ × ℕ × ℕ) := {(46,43,46,47),(55,154,101,108),(91,37,91,62),(148,100,148,134),(164,99,164,121),(158,112,158,139)}
(∀ t ∈ P, t ∈ tests ∧ count B t = 1) ∧
(∀ C ∈ E, (P.filter fun t => hit C t).card + (W.filter fun t => hit C t).card ≤ 2) ∧
∀ s ∈ P, ∃ H : Finset (Finset ℕ), H ⊆ E ∧ H.card ≤ 9 ∧ ∀ t ∈ P.erase s, 2 ≤ count (B ∪ H) t) := by
  intro D' I' tape' row' L' B' lin' laws' ok' small' quads' free' E' tests' hit' count' P' W'
  have hrow : row' = OR03.r := by
    funext i
    ext x
    simp only [row', OR03.r,K.given,@Finset.mem_filter]
    rfl
  have hL : L' = OR03.L := by
    unfold L' OR03.L K.L
    congr 25 <;> apply Subsingleton.elim
  have hB : B' = OR03.B := by
    ext C
    simp only [B', OR03.B, @Finset.mem_image, @Finset.mem_sdiff,hL,hrow]
    rfl
  have hlin : lin' = OR03.lin := by
    funext C w
    unfold lin' OR03.lin K.lin
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ C <;> simp [hi]
  have hlaws : laws' = OR03.laws := by
    ext W
    simp only [laws',OR03.laws,@Finset.mem_filter,hB]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun C => imp_congr_right fun _ => ?_))
    apply iff_of_eq
    apply congrArg Even
    apply congrArg Finset.card
    ext i
    simp only [@Finset.mem_inter]
  have hok : ok' = OR03.ok := by
    funext U
    simp only [ok',OR03.ok,hlaws]
    apply propext
    refine forall_congr' fun W => imp_congr_right fun _ => ?_
    apply iff_of_eq
    apply congrArg Even
    apply congrArg Finset.card
    ext i
    simp only [@Finset.mem_inter]
  have hquads : quads' = OR03.quads := by
    funext M
    ext F
    simp only [quads', OR03.quads, @Finset.mem_filter,hlin]
    rfl
  have hE : E' = OR03.E := by
    ext C
    dsimp only [E', OR03.E]
    rw [@Finset.mem_filter,@Finset.mem_filter]
    simp only [small', OR03.small,hB,hok,free',OR03.free,hquads]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    apply iff_of_eq
    congr 4; apply Subsingleton.elim
  have htests : tests' = OR03.tests := by
    ext t
    rcases t with ⟨x,y,z,u⟩
    simp only [tests', OR03.tests, @Finset.mem_filter]
    refine and_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
    apply iff_of_eq
    congr 15 <;> apply Subsingleton.elim
  have hhit : hit' = OR03.hit := by
    funext C t
    rcases t with ⟨x,y,z,u⟩
    simp only [hit',OR03.hit]
  have hcount : count' = OR03.count := by
    funext M t
    apply congrArg Finset.card
    ext C
    simp only [@Finset.mem_filter,hhit]
  have hP : P' = OR03.P := by
    ext t
    simp only [P', OR03.P,@Finset.mem_insert,@Finset.mem_singleton]
  have hW : W' = OR03.W := by
    ext t
    simp only [W', OR03.W,@Finset.mem_insert,@Finset.mem_singleton]
  rw [hP,hW,htests,hcount,hB,hE,hhit]
  refine ⟨OR03.baseline,?_,?_⟩
  · intro C hc
    convert OR03.weighted C hc using 1
  · intro s hs
    obtain ⟨H,he,sz,ht⟩ := OR03.irredundant OR03.admissible s hs
    refine ⟨H,he,sz,?_⟩
    intro t h
    rw [@Finset.mem_erase] at h
    have a := ht t (Finset.mem_erase.mpr h)
    convert a using 1
    congr 6; apply Subsingleton.elim
