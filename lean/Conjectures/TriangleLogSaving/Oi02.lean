import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Compare
import Conjectures.TriangleLogSaving.Oi02.Quads
import Conjectures.TriangleLogSaving.Oi02.Reduction
import Conjectures.TriangleLogSaving.Oi02.Triples

/- The classification uses the incidence data and the wide-cut tree
   of OI01. Inside a parent, a surviving cut is inside a child or
   consists of whole children together with a subset of the remainder.
   These choices reduce the linear tests to one test per seed.
   Finally we use the column signatures of the surviving rows. -/
open Finset
namespace Orchard

theorem assembled : E.card = 4776 ∧ A.card = 358 ∧ T.card = 270 ∧ F.card = 16 := by
  have ha := Seeds.remaining.trans Seeds.exception_set
  have hc : ∀ {x y z t : ℕ}, x ∈ D → y ∈ D → z ∈ D → t ∈ D →
      (fails x y z t ↔ mismatch x y z t = true) := by
    intro x y z t
    exact fails_iff actual ha
  exact ⟨Seeds.approved_size, by rw [Seeds.remaining,Seeds.red_size],
    triple_count hc,four_count hc⟩
end Orchard
open Orchard
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.TriangleLogSaving.Oi02 : (open scoped Classical in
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
let laws := D.powerset.filter fun W =>
  Even W.card ∧ ∀ U ∈ B, Even (U ∩ W).card
let allowed := fun U : Finset ℕ => ∀ W ∈ laws, Even (U ∩ W).card
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let E := pool.filter allowed
let A := E.filter fun U => ¬ spanTest keep U
let count := fun (V : Finset (Finset ℕ)) x y z t =>
  (V.filter fun U => sep U x y ∧ if x = z then sep U z t else ¬ sep U z t).card
let fails := fun x y z t => count B x y z t + count A x y z t < 2
let T := ((D ×ˢ D) ×ˢ D).filter fun g =>
  let x := g.1.1
  let y := g.1.2
  let z := g.2
  x ≠ y ∧ x ≠ z ∧ y < z ∧ fails x y x z
let F := ((D ×ˢ D) ×ˢ (D ×ˢ D)).filter fun g =>
  let x := g.1.1
  let y := g.1.2
  let z := g.2.1
  let t := g.2.2
  x < y ∧ z < t ∧ x ≠ z ∧ x ≠ t ∧ y ≠ z ∧ y ≠ t ∧ fails x y z t
E.card = 4776 ∧ A.card = 358 ∧ T.card = 270 ∧ F.card = 16) := by
  have con := Orchard.assembled
  intro d i t g lost0 keep0 b lin0 pool0 span0 laws0 allowed0 sep0 e0 a0 count0 fails0 t0 f0
  have er : g = Orchard.r := by
    funext j
    ext x
    simp only [g,Orchard.r,mem_filter]
    rfl
  have ek : keep0 = Orchard.keep := by
    ext u
    simp only [keep0,Orchard.keep,lost0,Orchard.lost,mem_sdiff,mem_insert,mem_singleton]
    rfl
  have eb : b = Orchard.B := by
    ext u
    simp only [b,Orchard.B,er,ek,mem_image]
  have el : lin0 = Orchard.lin := by
    funext U w
    unfold lin0 Orchard.lin
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ U <;> simp only [hx,ite_true,ite_false]
  have ep : pool0 = Orchard.pool := by
    ext U
    simp only [pool0,Orchard.pool,mem_filter,eb,el,mem_powersetCard,Finset.subset_iff,mem_insert]
    rfl
  have et : span0 = Orchard.spanTest := by
    funext L U
    unfold span0 Orchard.spanTest
    rw [el,er]
  have ew : laws0 = Orchard.laws := by
    ext W
    simp only [laws0,Orchard.laws,mem_filter,eb]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun U => forall_congr' fun _ => ?_))
    apply iff_of_eq
    apply congrArg Even
    apply congrArg card
    ext x
    simp only [mem_inter]
  have ea : allowed0 = Orchard.allowed := by
    funext U
    apply propext
    simp only [allowed0,Orchard.allowed,ew]
    refine forall_congr' fun W => forall_congr' fun _ => ?_
    apply iff_of_eq
    apply congrArg Even
    apply congrArg card
    ext x
    simp only [mem_inter]
  have ee : e0 = Orchard.E := by
    ext U
    simp only [e0,Orchard.E,mem_filter,ep,ea]
  have en : a0 = Orchard.A := by
    ext U
    simp only [a0,Orchard.A,mem_filter,ee,et,ek]
  have ec : count0 = Orchard.count := by
    funext V x y z u
    unfold count0 Orchard.count
    apply congrArg card
    ext U
    by_cases h : x = z <;> simp [mem_filter,sep0,Orchard.sep,h]
  have em : fails0 = Orchard.fails := by
    funext x y z u
    unfold fails0 Orchard.fails
    rw [ec,eb,en]
  have eT : t0 = Orchard.T := by
    ext g
    simp only [t0,Orchard.T,mem_filter,em]
    rfl
  have eF : f0 = Orchard.F := by
    ext g
    simp only [f0,Orchard.F,mem_filter,em]
    rfl
  rw [ee,en,eT,eF]
  exact con
