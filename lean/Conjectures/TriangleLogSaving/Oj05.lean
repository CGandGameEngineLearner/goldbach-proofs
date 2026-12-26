import Mathlib
import Conjectures.TriangleLogSaving.Oj05.Laws
import Conjectures.TriangleLogSaving.Oj05.Intersect
import Conjectures.TriangleLogSaving.Oj05.Pairs
import Conjectures.TriangleLogSaving.Oj05.Disjoint

/- Adapted from the Apache-2.0 Oh05 proofs by carl-joseph-lee,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c33fb4e14d98/lean/Conjectures/TriangleLogSaving/Oh05
Modified for Oj05: changed completion, incidence tables, linear algebra
and support certificates. The original proof structure is used with the
new row data and fresh kernel checks. -/

/- The recovery argument and the checks for distinct readings adapt
Oh05.lean, Oh05/Transport.lean and Oh05/Pairs.lean. For this construction
we add twenty points across seven rows. The
parity constraints follow from explicit binary row combinations in Laws. -/


namespace Summit
open Finset

theorem robust : Robust := by
  apply robust_of_scene
  intro e he m d h
  by_cases meet : ∀ i ∈ active e d, ∀ j ∈ active e d, (row i ∩ row j).Nonempty
  · exact intersecting he h meet
  push Not at meet
  obtain ⟨i,hi,j,hj,hd⟩ := meet
  have dis : Disjoint (row i) (row j) := by
    rw [disjoint_iff_inter_eq_empty]
    simpa using hd
  have hz := h.zero_total hi hj dis
  have wide := h.disjoint_size hi hj dis hz (fun _ hx _ hy hxy =>
    pair_impossible he h hx hy hxy)
  exact (large_impossible he h hi hj dis hz wide).elim

end Summit

namespace Summit
open Finset

private def ojTape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170

private def ojByte (x j : ℕ) := (ojTape / 2^(8*(6*x+j))) % 256

private def ojG : Finset ℕ := insert 175 {30,37,47,103,121,173}

private def ojBest : ℕ → Finset ℕ := fun i : ℕ =>
  if i = 30 then ({10,78,170} : Finset ℕ) else
  if i = 37 then ({61,79} : Finset ℕ) else
  if i = 47 then ({39,45,51} : Finset ℕ) else
  if i = 103 then ({9,77,96} : Finset ℕ) else
  if i = 121 then ({7,105,112} : Finset ℕ) else
  if i = 173 then ({34,44,67} : Finset ℕ) else
  if i = 175 then ({40,124,154} : Finset ℕ) else
  ∅

private def ojEntries (x : ℕ) : Finset ℕ :=
  ((((range 6).image (ojByte x)).erase 0).erase 176) ∪
    ((ojG.filter fun i => x ∈ ojBest i).image Nat.succ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ojChecked : ∀ x ∈ D, (column x).toFinset.image Nat.succ = ojEntries x := by
  decide +kernel

private theorem ojMembership (i x : ℕ) (hi : i ∈ I) (hx : x ∈ D) :
    x ∈ row i ↔
      (i ≠ 175 ∧ ∃ j ∈ range 6, ojByte x j = i+1) ∨ (i ∈ ojG ∧ x ∈ ojBest i) := by
  have he : i.succ ∈ (column x).toFinset.image Nat.succ ↔ x ∈ row i := by
    simp [mem_column hx,hi]
  rw [← he,ojChecked x hx]
  simp [ojEntries,Nat.succ_eq_add_one,show 176 = Nat.succ 175 by rfl]

private theorem ojLin (i : ℕ) (S : Finset ℕ) (p : DecidablePred (fun x => x ∈ S))
    (w : ℕ → ℝ) (hs : ∀ x ∈ D, x ∈ S ↔ x ∈ row i) :
    (∑ x ∈ D, @ite ℝ (x ∈ S) (p x) (-w x) (w x)) = lin w i := by
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : x ∈ S
  · rw [ite_eq_left h,ite_eq_left ((hs x hx).mp h)]
  · rw [ite_eq_right h,ite_eq_right (mt (hs x hx).mpr h)]

private theorem ojGood (w : ℕ → ℝ) (p : DecidablePred (fun x => 0 < w x))
    (hw : (∀ x ∈ D, 0 ≤ w x) ∧
      3 ≤ (@Finset.filter ℕ (fun x => 0 < w x) p D).card) : good w := by
  refine ⟨hw.1,?_⟩
  refine le_trans hw.2 (le_of_eq ?_)
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem code_bound : ∀ i ∈ I, code i < 2^171 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem diffs : codes.Nodup := by decide +kernel

set_option maxRecDepth 4096 in
theorem distinct_rows : Set.InjOn row (↑I : Set ℕ) := by
  intro i hi j hj heq
  have ceq : code i = code j := by
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases hx : x ∈ D
    · have hh : x ∈ row i ↔ x ∈ row j := by rw [heq]
      simpa [mem_row,hx] using hh
    · have hx' : 171 ≤ x := le_of_not_gt (mt mem_range.mpr hx)
      have t : (2 : ℕ)^171 ≤ 2^x := Nat.pow_le_pow_right (by decide) hx'
      rw [Nat.testBit_eq_false_of_lt ((code_bound i hi).trans_le t),
        Nat.testBit_eq_false_of_lt ((code_bound j hj).trans_le t)]
  have l : codes.length = 176 := by decide +kernel
  have ui : i < codes.length := l.symm ▸ mem_range.mp hi
  have uj : j < codes.length := l.symm ▸ mem_range.mp hj
  change codes.getD i 0 = codes.getD j 0 at ceq
  rw [List.getD_eq_getElem _ _ ui,List.getD_eq_getElem _ _ uj] at ceq
  exact diffs.getElem_inj_iff.mp ceq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem ojProps : ∀ i ∈ ojG,
    i ∈ I ∧ ojBest i ⊆ D ∧ (ojBest i).Nonempty ∧ (row i).card ≤ 85 ∧
    ∀ x ∈ ojBest i, ∀ j ∈ range 6, ojByte x j ≠ i+1 := by
  decide +kernel

private theorem ojCost : (∑ i ∈ ojG, (ojBest i).card) ≤ 20 := by decide +kernel

private theorem ojEven {U V : Finset ℕ} (h : Even U.card) (he : ∀ x, x ∈ U ↔ x ∈ V) :
    Even V.card := (Finset.ext he : U = V) ▸ h

private theorem ojOutside {j : ℕ} (h : j ∉ ({30,37,47,103,121,173,175} : Finset ℕ)) :
    j ∉ ojG := by
  simp only [ojG,Finset.mem_insert,Finset.mem_singleton,not_or] at h ⊢
  exact ⟨h.2.2.2.2.2.2,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

private theorem ojImageSize (e : DecidableEq (Finset ℕ)) (s : Finset ℕ)
    (f : ℕ → Finset ℕ) (hf : Set.InjOn f (↑s : Set ℕ)) :
    (@Finset.image ℕ (Finset ℕ) e f s).card = s.card := by
  letI := e
  exact Finset.card_image_of_injOn hf

end Summit


set_option maxHeartbeats 1200000 in
theorem Conjectures.TriangleLogSaving.Oj05 : (open scoped Classical in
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
let N := Finset.range 176
let G := insert 175 L
let src := fun i => if i = 175 then (∅ : Finset ℕ) else r i
let row := fun (f : ℕ → Finset ℕ) i => src i ∪ (if i ∈ G then f i else ∅)
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let robust := fun h : ℕ → Finset ℕ =>
  ∀ e ∈ N, ∀ w v : ℕ → ℝ, good w → good v →
    (∀ i ∈ N.erase e, (lin (h i) w)^2 = (lin (h i) v)^2) → ∀ x ∈ D, w x = v x
∃ f : ℕ → Finset ℕ, (∀ i ∈ G, f i ⊆ D ∧ Disjoint (src i) (f i) ∧
    (i ∈ L → (f i).Nonempty) ∧ (row f i).card ≤ 85 ∧ ok (row f i)) ∧
  (∑ i ∈ G, (f i).card) ≤ 20 ∧ (N.image (row f)).card = 176 ∧ robust (row f)) := by
  intro D I tape r L B lin laws ok N G src row good robust
  have hG : G = Summit.ojG := by
    ext j
    simp only [G,L,Summit.ojG,Finset.mem_insert,Finset.mem_singleton]
  have hD : D = Summit.D := rfl
  have heq (i : ℕ) (hi : i ∈ Summit.I) : row Summit.ojBest i = Summit.row i := by
    ext x
    by_cases hx : x ∈ Summit.D
    · rw [Summit.ojMembership i x hi hx]
      unfold row src r
      simp only [hG,hD,Finset.mem_union]
      split_ifs <;> simp_all only [Finset.mem_filter,Finset.notMem_empty,
        ne_eq,true_and,false_and,or_false,false_or,not_true_eq_false,not_false_eq_true,
        Summit.ojByte,Summit.ojTape,tape]
    · have ht : x ∉ Summit.row i := fun h => hx (Summit.row_sub i hi h)
      have hf : i ∈ G → x ∉ Summit.ojBest i := by
        rw [hG]
        exact fun h h' => hx ((Summit.ojProps i h).2.1 h')
      unfold row src r
      split_ifs <;> simp_all only [Finset.mem_union,Finset.mem_filter,Finset.notMem_empty,
        false_and,or_false]
  refine ⟨Summit.ojBest,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hi',hsub,hne,hcard,hfree⟩ := Summit.ojProps i (hG ▸ hi)
    refine ⟨hsub,?_,fun _ => hne,by rw [heq i hi'];exact hcard,?_⟩
    · apply Finset.disjoint_left.mpr
      intro x hs hx
      unfold src at hs
      split_ifs at hs
      · exact Finset.notMem_empty _ hs
      · simp only [r,Finset.mem_filter] at hs
        obtain ⟨_,j,hj,hh⟩ := hs
        exact hfree x hx j hj hh
    · intro W hW
      simp only [laws,Finset.mem_filter] at hW
      obtain ⟨_,he,hb⟩ := hW
      have hpre : ∀ j ∈ Summit.I, j ∉ ({30,37,47,103,121,173,175} : Finset ℕ) →
          Even ((Summit.row j ∩ W).card) := by
        intro j hj hd
        have hjG : j ∉ G := hG.symm ▸ Summit.ojOutside hd
        have hjp : j ≠ 175 ∧ j ∉ L := by simpa only [G,Finset.mem_insert,not_or] using hjG
        obtain ⟨hj175,hjL⟩ := hjp
        have hjI : j ∈ I := Finset.mem_range.mpr (by
          have hj' : j < 176 := Finset.mem_range.mp hj
          omega)
        have hB : r j ∈ B := by
          simp only [B,Finset.mem_image,Finset.mem_sdiff]
          exact ⟨j,⟨hjI,hjL⟩,rfl⟩
        have hrow : Summit.row j = r j := by
          rw [← heq j hj]
          simp only [row,src,ite_eq_right hjG,ite_eq_right hj175,Finset.union_empty]
        rw [hrow]
        exact Summit.ojEven (hb _ hB) (fun x => by simp only [Finset.mem_inter])
      rw [heq i hi']
      exact Summit.ojEven (Summit.new_ok W he hpre i hi') (fun x => by simp only [Finset.mem_inter])
  · rw [hG]
    exact Summit.ojCost
  · have hinj : Set.InjOn (row Summit.ojBest) (↑N : Set ℕ) := by
      intro i hi j hj h
      rw [heq i hi,heq j hj] at h
      exact Summit.distinct_rows hi hj h
    exact (Summit.ojImageSize _ N _ hinj).trans (Finset.card_range _)
  · intro e he w v hw hv hs
    refine Summit.robust e he w v (Summit.ojGood w _ hw) (Summit.ojGood v _ hv) ?_
    intro i hi
    have hri := heq i (Finset.mem_erase.mp hi).2
    have hl (z : ℕ → ℝ) : lin (row Summit.ojBest i) z = Summit.lin z i :=
      Summit.ojLin i (row Summit.ojBest i) _ z (fun _ _ => by rw [hri])
    rw [← hl w,← hl v]
    apply hs i
    simp only [Finset.mem_erase] at hi ⊢
    exact hi
