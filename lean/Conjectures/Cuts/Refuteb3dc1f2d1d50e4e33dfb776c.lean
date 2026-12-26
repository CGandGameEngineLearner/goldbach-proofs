import Conjectures.Cuts.Refuteb3dc1f2d1d50e4e33dfb776c.First
import Conjectures.Cuts.Refuteb3dc1f2d1d50e4e33dfb776c.Second
import Conjectures.Cuts.Refuteb3dc1f2d1d50e4e33dfb776c.Last
import Conjectures.Cuts.Refuteb3dc1f2d1d50e4e33dfb776c.Signals
import Conjectures.Cuts.Refuteb3dc1f2d1d50e4e33dfb776c.Counting

open Finset

private theorem osInsideProof (i : ℕ) (hi : i < 26) :
    otInsideCheck osJudge i (otCells i) = true := by
  by_cases h : i < 13
  · exact List.all_eq_true.mp osEarlyProof i (List.mem_range.mpr h)
  have ht := List.all_eq_true.mp osLaterProof (i-13) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega : 13 ≤ i)] at ht
  exact ht

private theorem osEach (C : Finset ℕ) (hv : otValid C)
    (hf : otFree (insert C otB)) : osRule (otCode C) = true := by
  let a := otCode C
  have hrow : otRow a = C := otCode_row hv.1
  have hmem (i : ℕ) (hi : i < 169) : otRow (otOld i) ∈ insert C otB :=
    mem_insert_of_mem (otOldMem _ hi)
  have hc : otRow a ∈ insert C otB := by rw [hrow]; exact mem_insert_self _ _
  have hperm : otPermitted a := fun i hi j hj k hk =>
    otFour _ _ _ _ hf (hmem _ hi) (hmem _ hj) (hmem _ hk) hc
  have hval : otValid (otRow a) := by rwa [hrow]
  apply osJudge_ok a hval hperm
  by_cases ha : ∃ i < 26, a &&& otOld i = a
  · obtain ⟨i,hi,hei⟩ := ha
    exact otInside_ok i _ (osInsideProof i hi) osSmallProof a (otCode_bound _) hperm hei
  · exact otOuter osOuterProof a (otCode_bound _) (fun i hi hei => ha ⟨i,hi,hei⟩)
      hval.2.2.1 (by rwa [hrow])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem osRefute (H : Finset (Finset ℕ)) (hv : ∀ C ∈ H, otValid C)
    (hcard : H.card = 7) (hs : osStrong (otB ∪ H)) (r : Finset ℕ) (hr : r ∈ H)
    (hfree : ∀ C ∈ H.erase r, otFree (insert C otB)) : False := by
  have hsep := osStrong_sep (otB ∪ H) ⟨r,mem_union_right _ hr⟩ hs
  have hfull : osFull ((otB \ osTri) ∪ (H.erase r)) := by
    have hEq : insert r (otB ∪ H.erase r) = otB ∪ H := by
      ext x
      simp only [mem_insert,mem_union,mem_erase]
      by_cases he : x = r
      · subst x
        simp [hr]
      · simp [he]
    exact osStrong_full (H.erase r) r (Eq.mpr (congrArg osStrong hEq) hs)
  have hsize : (H.erase r).card ≤ 6 := by
    rw [card_erase_of_mem hr,hcard]
    all_goals decide
  obtain ⟨A,hA,B,hB,hne,za,zb⟩ := osTwoOf osZero_ok H r hsep hv
    (fun C hC => osEach _ (hv C (mem_of_mem_erase hC)) (hfree _ hC))
  exact hne (osRank5 _ hsize hfull hA hB za zb)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Refuteb3dc1f2d1d50e4e33dfb776c : ¬ (open scoped Classical in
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
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let strong := fun M : Finset (Finset ℕ) => ∀ C ∈ M, ∀ w v : ℕ → ℝ, good w → good v →
  (∀ U ∈ M.erase C, (lin U w)^2 = (lin U v)^2) → ∀ x ∈ D, w x = v x
∃ H, valid H ∧ H.card = 7 ∧ strong (B ∪ H) ∧
  (H.filter fun C => ¬free (insert C B)).card = 1) := by
  change (open scoped Classical in
    letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
    let D := Finset.range 171
    let I := Finset.range 175
    let tape : ℕ := ouTape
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
    let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
    let strong := fun M : Finset (Finset ℕ) => ∀ C ∈ M, ∀ w v : ℕ → ℝ, good w → good v →
      (∀ U ∈ M.erase C, (lin U w)^2 = (lin U v)^2) → ∀ x ∈ D, w x = v x
    ¬ ∃ H, valid H ∧ H.card = 7 ∧ strong (B ∪ H) ∧
      (H.filter fun C => ¬free (insert C B)).card = 1)
  have hnat : (fun a b : ℕ => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ℕ) :=
    Subsingleton.elim _ _
  have hfin : (fun a b : Finset ℕ => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq (Finset ℕ)) :=
    Subsingleton.elim _ _
  rw [hnat,hfin]
  intro D I tape r L B lin laws ok small valid quads free good strong he
  have hr (i x : ℕ) : x ∈ r i ↔ x ∈ range 171 ∧
      ∃ j ∈ range 6, (ouTape / 2^(8*(6*x+j))) % 256 = i+1 := by
    let _dec : (p : Prop) → Decidable p := Classical.propDecidable
    exact ⟨fun h => mem_filter.mp h, fun h => mem_filter.mpr h⟩
  clear_value r
  have hb : otB = B := otRows r hr
  have hlin : lin = ouLin := by
    funext U w
    dsimp only [lin,D,ouLin]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ U <;> simp [hi]
  obtain ⟨H,hv,hcard,hs,hbad⟩ := he
  obtain ⟨R,hR⟩ := card_eq_one.mp hbad
  have hrH : R ∈ H := by
    have h := mem_singleton_self R
    rw [← hR] at h
    simp only [mem_filter] at h
    exact h.1
  have hsafe : ∀ C ∈ H.erase R, free (insert C B) := by
    intro C hc
    obtain ⟨hne,hmem⟩ := mem_erase.mp hc
    by_contra hbadC
    apply hne
    apply mem_singleton.mp
    rw [← hR]
    simp only [mem_filter]
    exact ⟨hmem,hbadC⟩
  have hstrong : strong = osStrong := by
    funext M
    dsimp only [strong]
    rw [hlin]
    rfl
  rw [hstrong,← hb] at hs
  refine osRefute H ?_ hcard hs R hrH ?_
  · intro C hC
    obtain ⟨⟨hc,hb',hk⟩,ho⟩ := hv C hC
    refine ⟨hc,?_,hk,?_⟩
    · rw [hb]
      exact hb'
    · intro W hW
      apply ho W
      dsimp only [laws]
      simp only [mem_filter,mem_powerset]
      rw [← hb]
      exact hW
  · intro C hC F hF m hm hzero
    have hf := hsafe C hC
    dsimp only [free,quads] at hf
    rw [hlin,← hb] at hf
    apply eq_empty_iff_forall_notMem.mp hf F
    simp only [mem_filter]
    exact ⟨hF,m,hm,hzero⟩
