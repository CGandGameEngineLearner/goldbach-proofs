import Conjectures.TriangleLogSaving.Oj01.Sound
import Conjectures.TriangleLogSaving.Oj01.Check
import Conjectures.TriangleLogSaving.Oj01.Necessary

/- The four-point test allows the second pair to share its last point
with the first pair. Taking that point to be y proves the three-point test. -/
namespace OJOne
open Finset

private theorem reverseSep {U : Finset ℕ} {x y : ℕ} (h : sep U y x) : sep U x y := by
  unfold sep at *
  tauto

private theorem thirdSep {U : Finset ℕ} {x y z : ℕ} (p : sep U x y) (q : ¬sep U z y) :
    sep U x z := by
  unfold sep at *
  tauto

theorem allTests (b : Bool) {x y z t : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (ht : t ∈ D) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    2 ≤ (N.filter fun i => sep (row (plan b) i) x y ∧ ¬ sep (row (plan b) i) z t).card := by
  have check {u v : ℕ} (hu : u ∈ D) (hv : v < u) : pairCheck b u v = true := by
    have ht₀ := List.all_eq_true.mp (everyPoint u hu) v (List.mem_range.mpr hv)
    cases b
    · exact (Bool.and_eq_true_iff.mp ht₀).1
    · exact (Bool.and_eq_true_iff.mp ht₀).2
  rcases lt_or_gt_of_ne hxy with a|a
  · refine le_trans (pairBound b hy hx hz ht hyz hxz (check hy a)) (card_le_card ?_)
    intro i hi
    obtain ⟨h,p,q⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨h,?_,q⟩
    exact reverseSep p
  · exact pairBound b hx hy hz ht hxz hyz (check hx a)

theorem sufficient (b : Bool) : passes N (row (plan b)) := by
  intro x hx y hy z hz hxy hxz hyz
  refine ⟨?_,fun t ht _ _ _ => allTests b hx hy hz ht hxy hxz hyz⟩
  refine le_trans (allTests b hx hy hz hy hxy hxz hyz) (card_le_card ?_)
  intro i hi
  obtain ⟨h,p,q⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨h,p,?_⟩
  exact thirdSep p q

theorem result (f : ℕ → Finset ℕ) (h175 : f 175 = orig 175) (himg : L.image f = L.image orig) :
    passes N (row f) ↔ (∀ i ∈ G, f i = orig i) ∨ (∀ i ∈ G, f i = alt i) := by
  refine ⟨necessary f h175 himg, ?_⟩
  have applyPlan (b : Bool) (h : ∀ i ∈ G, f i = plan b i) : passes N (row f) := by
    have e : row f = row (plan b) := by
      funext i
      by_cases a : i ∈ G
      · simp only [row, h i a]
      · simp only [row, a, ↓reduceIte]
    rw [e]
    exact sufficient b
  rintro (h|h)
  · exact applyPlan false h
  · exact applyPlan true h

theorem sameBound {S : Finset ℕ} {p q : ℕ → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (h : ∀ i, p i ↔ q i) :
    2 ≤ (@Finset.filter ℕ p dp S).card ↔ 2 ≤ (@Finset.filter ℕ q dq S).card := by
  have e : @Finset.filter ℕ p dp S = @Finset.filter ℕ q dq S := by
    ext i
    rw [@Finset.mem_filter, @Finset.mem_filter, h]
  rw [e]

end OJOne

theorem Conjectures.TriangleLogSaving.Oj01 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let L : Finset ℕ := {30,37,47,103,121,173}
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
let alt := fun i => orig (if i = 103 then 121 else if i = 121 then 103 else i)
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let passes := fun (A : Finset ℕ) (h : ℕ → Finset ℕ) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (A.filter fun i => sep (h i) x y ∧ sep (h i) x z).card ∧
    ∀ t ∈ D, t ≠ x → t ≠ y → t ≠ z →
    2 ≤ (A.filter fun i => sep (h i) x y ∧ ¬ sep (h i) z t).card
∀ f : ℕ → Finset ℕ, f 175 = orig 175 → L.image f = L.image orig →
  (passes N (row f) ↔ (∀ i ∈ G, f i = orig i) ∨ (∀ i ∈ G, f i = alt i))) := by
  intro D tape r L N G src row orig alt sep passes f h1 h2
  have hl : L = OJOne.L := by
    ext x
    simp only [L, OJOne.L, @Finset.mem_insert, Finset.mem_singleton]
  have hg : G = OJOne.G := by
    ext x
    simp only [G, OJOne.G, @Finset.mem_insert, hl]
  have hr : r = OJOne.r := by
    funext i
    ext x
    dsimp only [r, OJOne.r]
    rw [@Finset.mem_filter, @Finset.mem_filter]
    rfl
  have er : row f = OJOne.row f := by
    funext i
    ext x
    simp only [row, OJOne.row, src, OJOne.src, hr, hg, @Finset.mem_union]
  have eo : orig = OJOne.orig := by
    funext i
    ext x
    dsimp only [orig, OJOne.orig]
    split_ifs <;> simp only [@Finset.mem_insert, Finset.mem_singleton]
  have ea : alt = OJOne.alt := by
    funext i
    dsimp only [alt, OJOne.alt]
    rw [eo]
    split_ifs <;> rfl
  rw [eo] at h1 h2
  have himg : OJOne.L.image f = OJOne.L.image OJOne.orig := by
    ext x
    have h := Finset.ext_iff.mp h2 x
    simp only [@Finset.mem_image, hl] at h ⊢
    exact h
  rw [eo, ea, hg]
  refine Iff.trans ?_ (OJOne.result f h1 himg)
  rw [er]
  dsimp only [passes, OJOne.passes]
  repeat' refine forall_congr' (fun _ => ?_)
  refine and_congr ?_ ?_
  · exact OJOne.sameBound (fun _ => Iff.rfl)
  · repeat' refine forall_congr' (fun _ => ?_)
    exact OJOne.sameBound (fun _ => Iff.rfl)
