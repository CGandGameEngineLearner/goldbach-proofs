import Conjectures.TriangleLogSaving.Ou04.Incidence

namespace Seven
open Finset


def tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
def M := I.image row
def old := range 175 \ ({30,37,47,103,121,173} : Finset ℕ)
def label (i : ℕ) := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 174] : List ℕ).getD i 0
def byte (x j : ℕ) := tape / 2^(8*(6*x+j)) % 256
def orig (i : ℕ) := D.filter fun x => ∃ j ∈ range 6, byte x j = i+1
def core := range 169
def rest := Ico 169 176
def H := rest.image row

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem cover : core ∪ rest = I := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem relabel : core.image label = old ∧ (core.image label).card = core.card := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem size_rest : rest.card = 7 ∧ rest ⊆ I ∧ core ⊆ I ∧ Disjoint core rest := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem cols : ∀ x ∈ D,
    (((column x).toFinset.filter fun i => i < 169).image (fun i => label i+1)) =
    (((range 6).image (byte x)).filter fun i => 1 ≤ i ∧ i-1 ∈ old) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem same_row {i : ℕ} (hi : i ∈ core) : row i = orig (label i) := by
  have il : i < 169 := mem_range.mp hi
  have hi' : i ∈ I := mem_range.mpr (by omega : i < 176)
  have ho : label i ∈ old := relabel.1 ▸ mem_image_of_mem label hi
  ext x
  rw [orig,mem_filter]
  constructor
  · intro h
    have hx := row_sub i hi' h
    have c := cols x hx
    have m : label i+1 ∈ ((column x).toFinset.filter fun t => t < 169).image
        (fun t => label t+1) :=
      mem_image.mpr ⟨i,mem_filter.mpr ⟨List.mem_toFinset.mpr
        ((mem_column hx).mpr ⟨hi',h⟩),il⟩,rfl⟩
    rw [c] at m
    exact ⟨hx,mem_image.mp (mem_filter.mp m).1⟩
  · rintro ⟨hx,h⟩
    have m : label i+1 ∈ ((range 6).image (byte x)).filter
        (fun u => 1 ≤ u ∧ u-1 ∈ old) :=
      mem_filter.mpr ⟨mem_image.mpr h,Nat.succ_pos _,by simpa using ho⟩
    rw [← cols x hx] at m
    obtain ⟨j,hj,he⟩ := mem_image.mp m
    obtain ⟨hm,lt⟩ := mem_filter.mp hj
    have e : j = i := card_image_iff.mp relabel.2 (mem_range.mpr lt) hi (Nat.succ.inj he)
    subst j
    exact ((mem_column hx).mp (List.mem_toFinset.mp hm)).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem table_eq : old.image orig ∪ H = M := by
  have h : old.image orig = core.image row := by
    rw [← relabel.1,image_image]
    exact image_congr fun i hi => (same_row hi).symm
  rw [h, H, ← image_union,cover]
  rfl

def selected : ℕ → List ℕ := fun i =>
  if i = 169 then [0, 3, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 22, 23, 24, 25, 29, 31, 32, 37, 38, 39, 40, 42, 44, 46, 47, 48, 49, 53, 58, 60, 61, 62, 65, 67, 70, 71, 72, 74, 75, 77, 81, 82, 83, 85, 86, 87, 88, 91, 93, 94, 96, 97, 99, 101, 105, 107, 111, 112, 113, 114, 115, 116, 117, 119, 122, 124, 126, 127, 129, 130, 132, 134, 139, 142, 143, 144, 146, 149, 151, 152, 153, 154, 155, 156, 160, 165] else
  if i = 170 then [0, 3, 5, 8, 10, 11, 13, 14, 16, 18, 19, 21, 24, 26, 29, 30, 33, 38, 39, 40, 41, 45, 46, 49, 50, 52, 55, 58, 59, 60, 62, 65, 66, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 85, 87, 88, 89, 91, 92, 95, 97, 98, 100, 101, 104, 106, 107, 108, 112, 114, 116, 117, 118, 119, 124, 126, 128, 132, 133, 135, 137, 141, 142, 143, 144, 148, 151, 152, 155, 157, 158, 159, 162, 165, 166, 167] else
  if i = 171 then [1, 2, 3, 4, 7, 11, 15, 16, 18, 19, 20, 23, 24, 25, 29, 33, 34, 37, 39, 40, 44, 45, 47, 49, 51, 54, 56, 58, 61, 64, 65, 67, 68, 70, 71, 72, 73, 76, 78, 79, 81, 84, 86, 87, 91, 95, 96, 99, 100, 102, 104, 105, 106, 107, 109, 114, 115, 118, 119, 121, 122, 124, 128, 129, 131, 133, 135, 138, 140, 141, 142, 144, 145, 146, 147, 148, 151, 152, 153, 155, 159, 162, 165, 166] else
  if i = 172 then [0, 1, 2, 4, 9, 10, 11, 13, 15, 20, 23, 24, 26, 28, 31, 32, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 50, 51, 55, 58, 59, 60, 61, 63, 66, 68, 69, 70, 72, 74, 75, 77, 78, 79, 85, 86, 87, 88, 89, 91, 93, 94, 95, 96, 98, 104, 105, 106, 107, 109, 115, 118, 120, 123, 124, 125, 127, 128, 129, 132, 133, 134, 138, 139, 143, 144, 145, 147, 148, 150, 153, 154, 155, 156, 157, 159, 160, 161, 163] else
  if i = 173 then [4, 6, 7, 10, 11, 13, 15, 17, 18, 20, 22, 25, 30, 32, 35, 36, 37, 39, 41, 42, 43, 46, 48, 50, 51, 52, 54, 56, 59, 60, 62, 64, 66, 67, 68, 71, 74, 78, 81, 83, 86, 90, 95, 101, 102, 104, 105, 106, 110, 111, 114, 116, 120, 122, 123, 124, 127, 129, 130, 133, 136, 141, 143, 144, 145, 148, 149, 151, 153, 156, 159, 162, 165, 166, 167] else
  if i = 174 then [3, 5, 6, 7, 9, 10, 18, 20, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 38, 42, 43, 44, 46, 48, 49, 50, 56, 58, 60, 61, 64, 65, 66, 67, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 106, 107, 109, 110, 112, 113, 116, 118, 120, 121, 125, 127, 129, 130, 133, 134, 135, 136, 137, 138, 139, 140, 143, 144, 147, 149, 153, 156, 162] else
  if i = 175 then [2, 5, 6, 7, 10, 12, 13, 14, 16, 17, 19, 21, 24, 26, 29, 36, 38, 39, 40, 42, 44, 45, 47, 50, 51, 52, 53, 57, 60, 64, 65, 66, 67, 70, 72, 73, 76, 77, 79, 80, 82, 83, 85, 86, 87, 91, 92, 93, 94, 96, 98, 99, 101, 102, 103, 104, 107, 110, 112, 113, 114, 117, 119, 122, 125, 126, 130, 131, 132, 135, 138, 139, 140, 141, 142, 143, 144, 147, 149, 150, 151, 154, 155, 157, 158, 167] else
  []

def foldRows : List ℕ → ℕ
  | [] => 0
  | i :: l => code i ^^^ foldRows l

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem reconstruction : ∀ i ∈ rest,
    foldRows (selected i) = code i ∧ ∀ j ∈ selected i, j ∈ core := by
  decide +kernel

def sliceOf (a : ℕ) := D.filter (fun x => a.testBit x)

theorem xorLaw (W : Finset ℕ) (a b : ℕ) (ha : Even (sliceOf a ∩ W).card)
    (hb : Even (sliceOf b ∩ W).card) : Even (sliceOf (a ^^^ b) ∩ W).card := by
  let A := sliceOf a ∩ W
  let B := sliceOf b ∩ W
  have e : sliceOf (a ^^^ b) ∩ W = (A ∪ B) \ (A ∩ B) := by
    ext x
    simp only [A,B,sliceOf,mem_filter,mem_inter,mem_sdiff,mem_union,Nat.testBit_xor]
    cases (a.testBit x) <;> cases (b.testBit x) <;> simp <;> tauto
  rw [e,Nat.even_iff]
  have s : A ∩ B ⊆ A ∪ B := fun _ h => mem_union_left _ (mem_inter.mp h).1
  have h1 := card_sdiff_add_card_eq_card s
  have h2 := card_union_add_card_inter A B
  have ha' : A.card % 2 = 0 := Nat.even_iff.mp ha
  have hb' : B.card % 2 = 0 := Nat.even_iff.mp hb
  omega

theorem parity (W : Finset ℕ) (hW : ∀ j ∈ core, Even (row j ∩ W).card)
    (i : ℕ) (hi : i ∈ rest) : Even (row i ∩ W).card := by
  have step (l : List ℕ) (hl : ∀ j ∈ l, j ∈ core) :
      Even (sliceOf (foldRows l) ∩ W).card := by
    induction l with
    | nil => simp [foldRows,sliceOf]
    | cons j l ih =>
      rw [foldRows]
      exact xorLaw W _ _ (hW j (hl j (by simp)))
        (ih fun k hk => hl k (by simp [hk]))
  have t := reconstruction i hi
  have z := step (selected i) t.2
  rw [t.1] at z
  exact z


set_option maxRecDepth 8192 in
theorem size_bound : ∀ i ∈ rest, (row i).card ≤ 85 := by decide +kernel

theorem size_H : H.card = 7 :=
  (card_image_of_injOn (show Set.InjOn row (rest : Set ℕ) from
      fun _ hi _ hj => inj (size_rest.2.1 hi) (size_rest.2.1 hj))).trans size_rest.1

theorem original : old.image orig = core.image row := by
  rw [← relabel.1,image_image]
  exact image_congr fun i hi => (same_row hi).symm

theorem fresh {i : ℕ} (hi : i ∈ rest) : row i ∉ core.image row := by
  intro h
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  have ne := disjoint_left.mp size_rest.2.2.2 hj
  exact ne ((inj (size_rest.2.2.1 hj) (size_rest.2.1 hi) e).symm ▸ hi)

end Seven
