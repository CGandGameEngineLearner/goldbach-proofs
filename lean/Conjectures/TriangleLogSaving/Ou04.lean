import Mathlib
import Conjectures.TriangleLogSaving.Ou04.Bridge
import Conjectures.TriangleLogSaving.Ou04.Positive
import Conjectures.TriangleLogSaving.Ou04.Checked

open Seven Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in

theorem Conjectures.TriangleLogSaving.Ou04 : (open scoped Classical in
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
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let robust := fun M : Finset (Finset ℕ) => ∀ C ∈ M, ∀ w v : ℕ → ℝ, pos w → pos v →
  (∀ U ∈ M.erase C, (lin U w)^2 = (lin U v)^2) → ∀ x ∈ D, w x = v x
∃ H, valid H ∧ H.card = 7 ∧ free (B ∪ H) ∧ robust (B ∪ H)) := by
  intro D I tape r L B lin laws ok small valid quads free pos robust
  have eqr : r = orig := by
    funext i
    ext x
    simp only [r,orig,mem_filter]
    rfl
  have eqB : B = core.image row := by
    refine Eq.trans ?_ original
    ext U
    simp only [B,eqr,mem_image,old,I,L,mem_sdiff,mem_insert,mem_singleton]
  have eqM : B ∪ Seven.H = M := by
    rw [eqB]
    ext U
    simp only [Seven.H,M,mem_union,mem_image]
    rw [← cover]
    simp only [mem_union,or_and_right,exists_or]
  have hl (i : ℕ) (w : ℕ → ℝ) : lin (row i) w = Seven.lin w i := by
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ row i <;> simp [hx]
  refine ⟨Seven.H,?_,size_H,?_,?_⟩
  · intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    refine ⟨⟨row_sub _ (size_rest.2.1 hi),?_,size_bound _ hi⟩,?_⟩
    · rw [eqB]
      exact fresh hi
    intro W hW
    simp only [laws,mem_filter,eqB] at hW
    have z (j : ℕ) (hj : j ∈ core) : Even (row j ∩ W).card := by
      convert hW.2.2 (row j) (mem_image_of_mem row hj) using 2
      ext x
      simp only [mem_inter]
    convert parity W z i hi using 2
    ext x
    simp only [mem_inter]
  · unfold free
    apply eq_empty_iff_forall_notMem.mpr
    intro F hf
    simp only [quads,mem_filter,mem_powersetCard] at hf
    obtain ⟨⟨hs,hc⟩,m,hm,hz⟩ := hf
    have sub : F ⊆ M := by
      intro U hu
      have h := hs hu
      simp only [mem_union] at h
      rw [← eqM,mem_union]
      exact h
    have le := lift_four (m := m) hm sub (fun i _ h => (hl i m).symm.trans (hz _ h))
    omega
  · intro C hc w v hw hv sq
    have cm : C ∈ M := by
      rw [← eqM,mem_union]
      simpa only [mem_union] using hc
    obtain ⟨e,he,rfl⟩ := mem_image.mp cm
    apply recover_pos Gale.tested he w v hw hv
    intro i hi
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    have rne : row i ≠ row e := fun h => hne (inj hi' he h)
    have hu : row i ∈ B ∪ Seven.H := by
      rw [eqM]
      exact mem_image_of_mem _ hi'
    rw [← hl i w,← hl i v]
    apply sq (row i)
    simp only [mem_erase,mem_union] at hu ⊢
    exact ⟨rne,hu⟩
