import Mathlib
import Conjectures.TriangleLogSaving.Ow04.MatchTable
import Conjectures.TriangleLogSaving.Ow01
import Conjectures.TriangleLogSaving.Ow04.OWFinal

/- OW04. After any erasure, we treat disjoint and intersecting active
   rows separately. The first case uses the zero sum and finite support
   tests. In the second case, nested active rows have equal coefficients.
   We check all nonempty sublists of three nested chains in each of the
   1507 covering cliques against integral relations on the 184 rows.
   The conversion of the frozen finite sets to OU02 adapts wcwishson,
   goldbach-proofs 0d54efb11be5ef5f41dd744a71f34ebe766ff08a,
   lean/Conjectures/TriangleLogSaving/Ou02.lean, Apache-2.0.
   The positive-mass exclusion is the third conjunct of Ow01.
   Nonnegative recovery instead uses the full 184-row erasure theorem. -/

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem Conjectures.TriangleLogSaving.Ow04 : (open scoped Classical in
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
let full := fun M : Finset (Finset ℕ) =>
  ∀ d : ℕ → ℝ, (∀ C ∈ M, lin C d = 0) → ∀ x ∈ D, d x = 0
let double := fun M : Finset (Finset ℕ) => ∀ F ∈ M.powersetCard 2, full (M \ F)
let H₀ : Finset (Finset ℕ) := {{12,142},{80,86,90},{83,119,132},{0,17,30,63,135,141},{124,126,169},{46,121,131,164},{55,134,148},{83,91,135,139,158},{0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170},{164,165},{21,34,35,63,67,76,78,85,89,99,158,160},{37,43}}
let M₀ := B ∪ H₀
let fixes := D.powerset.filter fun C => small C ∧ ok C ∧ C ∉ M₀ ∧ free (insert C M₀) ∧ double (insert C M₀)
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun i => 0 < w i).card
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
let inj := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → same M w v → eqD w v
let safe := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ C ∈ M, inj p (M.erase C)
∃ H ∈ fixes.powersetCard 3, free (M₀ ∪ H) ∧ safe good (M₀ ∪ H)) := by
  intro D' I' tape' row' L' B' lin' laws' ok' small' quads' free' full' double' H' M' fixes'
    good' eqD' same' inj' safe'
  have hrow : row' = OU02.r := by
    funext i
    ext x
    simp only [row', OU02.r,K.given,@Finset.mem_filter]
    rfl
  have hL : L' = OU02.L := by
    unfold L' OU02.L K.L
    congr 25 <;> apply Subsingleton.elim
  have hB : B' = OU02.B := by
    ext C
    simp only [B', OU02.B, @Finset.mem_image, @Finset.mem_sdiff,hL,hrow]
    rfl
  have hlin : lin' = OU02.lin := by
    funext C w
    unfold lin' OU02.lin K.lin
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ C <;> simp [hi]
  have hlaws : laws' = OU02.laws := by
    ext W
    simp only [laws',OU02.laws,@Finset.mem_filter,hB]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun C => imp_congr_right fun _ => ?_))
    apply iff_of_eq
    apply congrArg Even
    apply congrArg Finset.card
    ext i
    simp only [@Finset.mem_inter]
  have hok : ok' = OU02.ok := by
    funext U
    simp only [ok',OU02.ok,hlaws]
    apply propext
    refine forall_congr' fun W => imp_congr_right fun _ => ?_
    apply iff_of_eq
    apply congrArg Even
    apply congrArg Finset.card
    ext i
    simp only [@Finset.mem_inter]
  have hquads : quads' = OU02.quads := by
    funext M
    ext F
    simp only [quads', OU02.quads, @Finset.mem_filter,hlin]
    rfl
  have hf : free' = OU02.free := by
    funext M
    dsimp only [free',OU02.free]
    rw [hquads]
  have hfull : full' = OU02.full := by
    funext M
    dsimp only [full',OU02.full]
    rw [hlin]
    rfl
  have hd : double' = OU02.double := by
    funext M
    dsimp only [double',OU02.double]
    rw [hfull]
    congr! 16
  have hM : M' = OU02.M₀ := by
    unfold M' OU02.M₀
    rw [hB]
    congr! 5
    ext U
    simp only [H',OU02.H₀,@Finset.mem_insert,@Finset.mem_singleton,Finset.ext_iff]
  have hfix : fixes' = OU02.fixes := by
    ext C
    unfold fixes' OU02.fixes
    rw [@Finset.mem_filter,@Finset.mem_filter]
    dsimp only [small',OU02.small]
    rw [hB,hok,hM,hf,hd]
    congr! 22
  have good_eq : good' = OWFixed.good := by
    funext w
    unfold good' OWFixed.good
    congr! 12
  have align (i : ℕ) (w : ℕ → ℝ) : lin' (OWFixed.row i) w = OWFixed.lin w i := by
    unfold lin' OWFixed.lin
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x ∈ OWFixed.row i <;> simp [h]
  have transfer (S : Finset (Finset ℕ)) (hs : S = OU02.M₀ ∪ OWBridge.three) :
      safe' good' S := by
    rw [hs, OWBridge.table_eq, good_eq]
    intro C hc w v hw hv same
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
    apply OWFixed.robust e he w v hw hv
    intro i hi
    obtain ⟨ne, hi⟩ := Finset.mem_erase.mp hi
    rw [← align i w, ← align i v]
    apply same
    rw [@Finset.mem_erase]
    exact ⟨fun eq => ne (OWFixed.inj hi he eq), Finset.mem_image_of_mem OWFixed.row hi⟩
  refine ⟨OWBridge.three, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, transfer _ ?_⟩
  · rw [hfix]
    exact OWBridge.winners
  · decide
  · apply Eq.mp _ Conjectures.TriangleLogSaving.Ow01.2.2.1
    apply congrArg free'
    ext C
    conv => lhs; rw [@Finset.mem_union]
    conv => rhs; rw [@Finset.mem_union]
    refine or_congr Iff.rfl ?_
    simp only [OWBridge.three, @Finset.mem_insert,
      @Finset.mem_singleton, Finset.ext_iff]
  · ext C
    simp only [@Finset.mem_union, hM]
