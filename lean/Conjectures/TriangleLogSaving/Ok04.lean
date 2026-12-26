import Mathlib
import Conjectures.TriangleLogSaving.Ok04.Transport
import Conjectures.TriangleLogSaving.Ok04.Conclusion
import Conjectures.TriangleLogSaving.Ok04.Table

/-!
Strict positivity forces any two changed signs to lie on intersecting,
incomparable rows. All such sets of size at most three can be covered
by tested triples. The five dual coordinates from OH05 then turn a
hypothetical smaller collision into a zero minor outside the exception
mask. For the converse we construct positive means and nonzero directions
and perturb both ways, retaining the original decoded rows throughout.
-/

theorem Conjectures.TriangleLogSaving.Ok04 : (open scoped Classical in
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
let special : Finset (Finset ℕ) :=
  {{13,14},{27,50},{39,49},{120,138},{63,128},{70,120}}
let caseN := fun (E : Finset ℕ) (k : ℕ) =>
  ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x ∧ 0 < v x) ∧ (∃ x ∈ D, w x ≠ v x) ∧
    (∀ i ∈ N \ E, (lin (row orig i) w)^2 = (lin (row orig i) v)^2) ∧
    ((N \ E).filter fun i => lin (row orig i) w ≠ lin (row orig i) v).card = k
∀ E ∈ N.powersetCard 2, let k := if E ∈ special then 3 else 4
                       caseN E k ∧ ∀ m : ℕ, caseN E m → k ≤ m) := by
  intro D tape r L lin N G src row orig special caseN E he
  have hD : D = Summit.D := rfl
  have hn : N = Summit.I := rfl
  have hl (i : ℕ) (hi : i ∈ Summit.I \ E) (w : ℕ → ℝ) :
      lin (row orig i) w = Summit.lin w i := by
    have horig : orig i = Summit.OK4.okBest i := by
      unfold orig Summit.OK4.okBest
      split_ifs <;> ext x <;> simp only [Finset.mem_insert,Finset.mem_singleton]
    apply Summit.OK4.okLin i (row orig i) _ w
    intro x hx
    rw [Summit.OK4.okMembership i x (Finset.mem_sdiff.mp hi).1 hx]
    have hG : G = Summit.OK4.okG := by
      ext j
      simp only [G,L,Summit.OK4.okG,Finset.mem_insert,Finset.mem_singleton]
    unfold row src r
    simp only [hG,hD,horig,Finset.mem_union]
    split_ifs <;> simp_all only [Finset.mem_filter,Finset.notMem_empty,
      ne_eq,true_and,false_and,or_false,false_or,not_true_eq_false,not_false_eq_true,
      Summit.OK4.okByte, Summit.OK4.okTape, tape]
  have eq (m : ℕ) : caseN E m ↔ Summit.OK4.Collision E m := by
    unfold caseN Summit.OK4.Collision
    simp only [hn,hD]
    refine exists_congr fun w => exists_congr fun v => and_congr_right' ?_
    refine and_congr_right' (and_congr ?_ ?_)
    · refine forall_congr' fun i => ?_
      simp only [Finset.mem_sdiff]
      refine imp_congr_right fun hi => ?_
      rw [hl i (Finset.mem_sdiff.mpr hi) w,hl i (Finset.mem_sdiff.mpr hi) v]
    · apply iff_of_eq
      refine congrArg (fun s : Finset ℕ => s.card = m) ?_
      ext i
      simp only [Finset.mem_filter,Finset.mem_sdiff]
      refine and_congr_right fun hi => ?_
      rw [hl i (Finset.mem_sdiff.mpr hi) w,hl i (Finset.mem_sdiff.mpr hi) v]
  have hs : special = Summit.OK4.special := by
    unfold special Summit.OK4.special
    congr 14 <;> apply Subsingleton.elim
  have result := Summit.OK4.solve Summit.OK4.grid_checked (E:=E)
    (by rwa [hn] at he)
  dsimp only at result ⊢
  simp only [eq,hs]
  exact result
