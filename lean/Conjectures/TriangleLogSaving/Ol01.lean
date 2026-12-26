import Mathlib
import Conjectures.Cuts.Refute49d428871f026481babf6370
import Conjectures.TriangleLogSaving.Oe03.Witness

/-!
The assignments in OE02 and OE03 each realize 169 specified rows.
The OE02 lower bound shows that neither assignment realizes even one
additional row. The dimension and rank-one arguments of OH03 apply
without any assumption about the subsequent decoding problem.
-/
namespace OLClassification
open OE Finset
open scoped Classical

theorem possibilities (f : ℕ → ℕ) (hf : bij f) (hc : (miss f).card = 6) :
    miss f = OE.Witness.holes ∨ miss f = O3.Witness.holes := by
  have si : miss f ⊆ I := filter_subset _ _
  obtain ⟨Y,h⟩ := O3.model_of (relabel_profile hf) si hc.le (relabel_supported hf)
  rcases RH.two_cases hf h (RH.higher h) with ⟨ht,_⟩|hs
  · exact Or.inr ht
  · exact Or.inl hs

theorem exact_holes {f : ℕ → ℕ} (hf : bij f) (H : Finset ℕ) (hc : H.card ≤ 6)
    (hr : ∀ {i : ℕ}, i < 175 → i ∉ H → ∃ V ∈ firstCols.powerset, hit f i V) :
    miss f = H := by
  apply eq_of_subset_of_card_le _ (hc.trans (lower f hf))
  intro i hi
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  exact Classical.byContradiction fun h => hn (hr (mem_range.mp hi) h)

theorem result :
    (∃ f, bij f ∧ miss f = OE.Witness.holes) ∧
    (∃ f, bij f ∧ miss f = O3.Witness.holes) ∧
    ∀ f, bij f → (miss f).card = 6 →
      miss f = OE.Witness.holes ∨ miss f = O3.Witness.holes := by
  refine ⟨⟨_,OE.Witness.assign_bij,?_⟩,⟨_,O3.Witness.assign_bij,?_⟩,possibilities⟩
  · exact exact_holes OE.Witness.assign_bij _ (by decide) OE.Witness.realized
  · exact exact_holes O3.Witness.assign_bij _ (by decide) O3.Witness.realized

end OLClassification

private theorem sameFilter {s t : Finset ℕ} {p q : ℕ → Prop} (dp : DecidablePred p) (dq : DecidablePred q)
    (hst : s = t) (hpq : p = q) : @Finset.filter ℕ p dp s = @Finset.filter ℕ q dq t := by
  ext i
  simp only [Finset.mem_filter,hst,hpq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem Conjectures.TriangleLogSaving.Ol01 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let bij := fun f : ℕ → ℕ => Set.BijOn f (↑D : Set ℕ) (↑Q : Set ℕ)
let hit := fun (f : ℕ → ℕ) i V => cut V = (r i).image f ∨ cut V = Q \ ((r i).image f)
let firstCols := Finset.range 166
let miss := fun f => I.filter fun i => ¬ ∃ V ∈ firstCols.powerset, hit f i V
let S : Finset ℕ := {30,37,47,103,121,173}
let T : Finset ℕ := {21,22,44,96,102,122}
(∃ f, bij f ∧ miss f = S) ∧ (∃ f, bij f ∧ miss f = T) ∧
  ∀ f, bij f → (miss f).card = 6 → miss f = S ∨ miss f = T) := by
  intro D I rows nonres bit Q cut tape r bij hit firstCols miss S T
  have hQ : Q = JG13KPrime.Q0 := by
    ext q
    simp only [Q,rows,JG13KPrime.Q0,JG13KPrime.rowsQ,Finset.mem_filter]
  have hb : bit = JG13KPrime.bit0 := by
    funext q j
    by_cases hp : nonres q (Nat.nth Nat.Prime j)
    · exact (ite_eq_left hp).trans (ite_eq_left (show JG13KPrime.nonres0 q (Nat.nth Nat.Prime j) from hp)).symm
    · exact (ite_eq_right hp).trans (ite_eq_right (show ¬ JG13KPrime.nonres0 q (Nat.nth Nat.Prime j) from hp)).symm
  have hc : cut = JG13KPrime.cut0 := by
    funext s
    ext q
    simp only [cut,JG13KPrime.cut0,Finset.mem_filter,hQ,hb]
  have hr : r = OE.row := by
    funext i
    ext x
    simp only [r,OE.row,Finset.mem_filter]
    rfl
  have hm : miss = OE.miss := by
    funext f
    unfold miss OE.miss
    refine @sameFilter _ _ _ _ ?_ ?_ ?_ ?_
    · rfl
    funext i
    have de : (fun a b : ℕ => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq ℕ) := Subsingleton.elim _ _
    simp only [hit,OE.hit,hQ,hr,hc]
    rw [de]
    rfl
  have hj : bij = OE.bij := by
    funext f
    simp only [bij,OE.bij,hQ]
    rfl
  have de : (fun a b : ℕ => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq ℕ) := Subsingleton.elim _ _
  rw [hm,hj]
  unfold S T
  rw [de]
  exact OLClassification.result
