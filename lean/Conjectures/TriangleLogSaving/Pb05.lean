import Mathlib
import Conjectures.TriangleLogSaving.Pb05.Negative
import Conjectures.TriangleLogSaving.Pb05.Mat169
import Conjectures.TriangleLogSaving.Pb05.Mat170
import Conjectures.TriangleLogSaving.Pb05.Mat171

/- The incidence bridge adapts Ow01/Incidence.lean and Ow01.lean
   from goldbach-proofs (Apache-2.0). The criterion is monotone.
   There are three minimal positive cases and eight maximal failures. -/

open Finset
namespace PB5

private def ouRidx (i : ℕ) : ℕ :=
  if i < 30 then i else if i < 36 then i+1 else if i < 45 then i+2 else
  if i < 100 then i+3 else if i < 117 then i+4 else if i < 168 then i+5 else i+6

private def ouRinv (k : ℕ) : ℕ :=
  if k < 30 then k else if k < 37 then k-1 else if k < 47 then k-2 else
  if k < 103 then k-3 else if k < 121 then k-4 else if k < 173 then k-5 else k-6

private theorem ouRforw (i : ℕ) (hi : i < 169) : ouRidx i ∈ range 175 \ ouL := by
  simp only [ouL,mem_sdiff,mem_range,mem_insert,mem_singleton]
  unfold ouRidx
  split_ifs <;> omega

private theorem ouRback (k : ℕ) (hk : k ∈ range 175 \ ouL) :
    ouRinv k < 169 ∧ ouRidx (ouRinv k) = k := by
  simp only [ouL,mem_sdiff,mem_range,mem_insert,mem_singleton] at hk
  unfold ouRinv
  split_ifs <;> unfold ouRidx <;> split_ifs <;> omega

private def ouRcol (x : ℕ) : Bool :=
  let slots := (List.range 6).map fun j => (ouTape / 2^(8*(6*x+j))) % 256
  (List.range 169).all fun i => (ouRM i).testBit x == slots.contains (ouRidx i + 1)

set_option maxRecDepth 4096 in
private theorem ouRcolumns : (List.range 171).all ouRcol = true := by
  decide +kernel

private theorem ouRmatch (r : ℕ → Finset ℕ)
    (hr : ∀ i x, x ∈ r i ↔ x ∈ range 171 ∧
      ∃ j ∈ range 6, (ouTape / 2^(8*(6*x+j))) % 256 = i+1)
    (i : ℕ) (hi : i < 169) : ouRow i = r (ouRidx i) := by
  ext x
  rw [ouRow,mem_filter,hr]
  refine and_congr_right fun hx => ?_
  have hc := List.all_eq_true.mp ouRcolumns x (List.mem_range.mpr (mem_range.mp hx))
  unfold ouRcol at hc
  have he := beq_iff_eq.mp (List.all_eq_true.mp hc i (List.mem_range.mpr hi))
  rw [he]
  simp only [List.contains_iff_mem, List.mem_map, List.mem_range, mem_range]

private def owRtest (i : ℕ) (L : List ℕ) : Bool :=
  (L.all fun x => x < 171) &&
    ((List.range 171).all fun x => (ouRM i).testBit x == L.contains x)

private theorem owRspec (i : ℕ) (L : List ℕ) (ht : owRtest i L = true) :
    ouRow i = L.toFinset := by
  simp only [owRtest,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    beq_iff_eq,decide_eq_true_eq] at ht
  ext x
  simp only [ouRow,mem_filter,mem_range,List.mem_toFinset]
  refine ⟨fun h => List.contains_iff_mem.mp ((ht.2 x h.1).symm.trans h.2), fun h => ?_⟩
  exact ⟨ht.1 x h, (ht.2 x (ht.1 x h)).trans (List.contains_iff_mem.mpr h)⟩

set_option maxRecDepth 8192 in
private theorem owRow169 : ouRow 169 = {12,142} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 169 [12,142] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow170 : ouRow 170 = {80,86,90} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 170 [80,86,90] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow171 : ouRow 171 = {83,119,132} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 171 [83,119,132] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow172 : ouRow 172 = {0,17,30,63,135,141} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 172 [0,17,30,63,135,141] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow173 : ouRow 173 = {124,126,169} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 173 [124,126,169] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow174 : ouRow 174 = {46,121,131,164} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 174 [46,121,131,164] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow175 : ouRow 175 = {55,134,148} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 175 [55,134,148] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow176 : ouRow 176 = {83,91,135,139,158} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 176 [83,91,135,139,158] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow177 : ouRow 177 = {0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 177 [0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow178 : ouRow 178 = {164,165} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 178 [164,165] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow179 : ouRow 179 = {21,34,35,63,67,76,78,85,89,99,158,160} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 179 [21,34,35,63,67,76,78,85,89,99,158,160] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow180 : ouRow 180 = {37,43} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 180 [37,43] (by decide +kernel)

set_option maxRecDepth 8192 in
theorem owRow181 : ouRow 181 = {20,29,31} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 181 [20,29,31] (by decide +kernel)

set_option maxRecDepth 8192 in
theorem owRow182 : ouRow 182 = {29,50} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 182 [29,50] (by decide +kernel)

set_option maxRecDepth 8192 in
theorem owRow183 : ouRow 183 = {37,53} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 183 [37,53] (by decide +kernel)

set_option maxRecDepth 4096 in
theorem baseRows (r : ℕ → Finset ℕ)
    (hr : ∀ i x, x ∈ r i ↔ x ∈ range 171 ∧
      ∃ j ∈ range 6, (ouTape / 2^(8*(6*x+j))) % 256 = i+1) :
    (range 169).image ouRow = (range 175 \ ouL).image r := by
    ext C
    constructor
    · intro hC
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hC
      exact mem_image.mpr ⟨ouRidx i,ouRforw i (mem_range.mp hi),
        (ouRmatch r hr i (mem_range.mp hi)).symm⟩
    · intro hC
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hC
      obtain ⟨hi,he⟩ := ouRback k hk
      exact mem_image.mpr ⟨ouRinv k, mem_range.mpr hi, (ouRmatch r hr _ hi).trans (congrArg r he)⟩

set_option maxRecDepth 4096 in
theorem owRows (r : ℕ → Finset ℕ)
    (hr : ∀ i x, x ∈ r i ↔ x ∈ range 171 ∧
      ∃ j ∈ range 6, (ouTape / 2^(8*(6*x+j))) % 256 = i+1) :
    (range 181).image ouRow = ((range 175 \ ouL).image r) ∪ owH₀ := by
  have hB := baseRows r hr

  have hs : range 181 = range 169 ∪ {169,170,171,172,173,174,175,176,177,178,179,180} := by
    ext i
    simp only [mem_union,mem_range,mem_insert,mem_singleton]
    omega
  rw [hs,image_union,hB]
  simp only [image_insert,image_singleton,owH₀,owRow169,owRow170,owRow171,owRow172,
    owRow173,owRow174,owRow175,owRow176,owRow177,owRow178,owRow179,owRow180]

theorem owRows184 :
    (range 184).image ouRow = (range 181).image ouRow ∪ owThree := by
  have hs : range 184 = range 181 ∪ {181,182,183} := by
    ext i
    simp only [mem_union,mem_range,mem_insert,mem_singleton]
    omega
  rw [hs,image_union]
  simp only [image_insert,image_singleton,owThree,owRow181,owRow182,owRow183]


def keyRows : Finset (Finset ℕ) :=
  {ouRow 181,ouRow 182,ouRow 183} ∪ {ouRow 180,ouRow 174}

def choiceRows : Finset (Finset ℕ) := {ouRow 169,ouRow 170,ouRow 171}

private theorem diffRows {i j : ℕ} (hi : i < 184) (hj : j < 184) (ne : i ≠ j) :
    ouRow i ≠ ouRow j := fun h => ne (ouInj i j hi hj h)

private theorem cardTest (H : Finset (Finset ℕ)) :
    2 ≤ (H ∩ choiceRows).card ↔
      (ouRow 169 ∈ H ∧ ouRow 170 ∈ H) ∨ (ouRow 169 ∈ H ∧ ouRow 171 ∈ H) ∨
      (ouRow 170 ∈ H ∧ ouRow 171 ∈ H) := by
  change 1 < (H ∩ choiceRows).card ↔ _
  rw [one_lt_card]
  constructor
  · rintro ⟨u,hu,v,hv,hne⟩
    simp only [choiceRows,mem_inter,mem_insert,mem_singleton] at hu hv
    rcases hu with ⟨hu,rfl|rfl|rfl⟩ <;>
      rcases hv with ⟨hv,rfl|rfl|rfl⟩ <;> first | exact (hne rfl).elim | tauto
  · have m (i : ℕ) (h : i = 169 ∨ i = 170 ∨ i = 171) (hi : ouRow i ∈ H) :
        ouRow i ∈ H ∩ choiceRows := by
      refine mem_inter.mpr ⟨hi,?_⟩
      rcases h with rfl|rfl|rfl <;> simp [choiceRows]
    rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩)
    · exact ⟨_,m 169 (by decide) a,_,m 170 (by decide) b,diffRows (by decide) (by decide) (by decide)⟩
    · exact ⟨_,m 169 (by decide) a,_,m 171 (by decide) b,diffRows (by decide) (by decide) (by decide)⟩
    · exact ⟨_,m 170 (by decide) a,_,m 171 (by decide) b,diffRows (by decide) (by decide) (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem criterion (H : Finset (Finset ℕ))
    (sub : (range 169).image ouRow ∪ H ⊆ (range 184).image ouRow) :
    Robust ((range 169).image ouRow ∪ H) ↔
      keyRows ⊆ H ∧ 2 ≤ (H ∩ choiceRows).card := by
  rw [cardTest]
  have onlyH {i : ℕ} (lo : 169 ≤ i) (hi : i < 184) (mem : ouRow i ∈ (range 169).image ouRow ∪ H) :
      ouRow i ∈ H := by
    rcases mem_union.mp mem with h|h
    · obtain ⟨j,hj,he⟩ := mem_image.mp h
      have hh := mem_range.mp hj
      have := ouInj j i (by omega) hi he
      omega
    · exact h
  constructor
  · intro hr
    obtain ⟨p,q,r,s,t,ab,ac,bc⟩ := must subset_union_left sub hr
    constructor
    · simp only [keyRows,union_subset_iff,insert_subset_iff,singleton_subset_iff]
      exact ⟨⟨onlyH (by decide) (by decide) r,onlyH (by decide) (by decide) s,
        onlyH (by decide) (by decide) t⟩,onlyH (by decide) (by decide) q,
        onlyH (by decide) (by decide) p⟩
    · have a := ab.imp (onlyH (i:=169) (by decide) (by decide)) (onlyH (i:=170) (by decide) (by decide))
      have b := ac.imp (onlyH (i:=169) (by decide) (by decide)) (onlyH (i:=171) (by decide) (by decide))
      have c := bc.imp (onlyH (i:=170) (by decide) (by decide)) (onlyH (i:=171) (by decide) (by decide))
      rcases a with ha|hb
      · rcases c with hb|hc
        · exact Or.inl ⟨ha,hb⟩
        · exact Or.inr (Or.inl ⟨ha,hc⟩)
      · rcases b with ha|hc
        · exact Or.inl ⟨ha,hb⟩
        · exact Or.inr (Or.inr ⟨hb,hc⟩)
  · rintro ⟨hz,hh⟩
    have step (a : ℕ) (la : 169 ≤ a) (ua : a ≤ 171) (tbl : ℕ → ℕ) (ht : GoodTable a tbl)
        (hp : ∀ i, 169 ≤ i → i < 172 → i ≠ a → ouRow i ∈ H) :
        Robust ((range 169).image ouRow ∪ H) := by
      apply sufficient sub la ua ht
      intro i hi
      simp only [keep,decide_eq_true_eq] at hi
      rcases hi with h|⟨l,u,ne⟩|rfl|⟨l,u⟩
      · exact mem_union_left _ (mem_image_of_mem ouRow (mem_range.mpr h))
      · exact mem_union_right _ (hp i l u ne)
      · exact mem_union_right _ (hz (by simp [keyRows]))
      · have h : i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 := by omega
        exact mem_union_right _ (hz (by rcases h with rfl | rfl | rfl | rfl <;> simp [keyRows]))
    rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
    · apply step 171 (by decide) (by decide) _ good171
      intro i lo hi ne
      rcases (show i = 169 ∨ i = 170 by omega) with rfl|rfl <;> assumption
    · apply step 170 (by decide) (by decide) _ good170
      intro i lo hi ne
      rcases (show i = 169 ∨ i = 171 by omega) with rfl|rfl <;> assumption
    · apply step 169 (by decide) (by decide) _ good169
      intro i lo hi ne
      rcases (show i = 170 ∨ i = 171 by omega) with rfl|rfl <;> assumption

end PB5

open PB5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.TriangleLogSaving.Pb05 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let L : Finset ℕ := {30,37,47,103,121,173}
let B := (I \ L).image r
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let H₀ : Finset (Finset ℕ) := {{12,142},{80,86,90},{83,119,132},{0,17,30,63,135,141},{124,126,169},{46,121,131,164},{55,134,148},{83,91,135,139,158},{0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170},{164,165},{21,34,35,63,67,76,78,85,89,99,158,160},{37,43}}
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
let inj := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → same M w v → eqD w v
let safe := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ C ∈ M, inj p (M.erase C)
let fixedThree : Finset (Finset ℕ) := {{20,29,31},{29,50},{37,53}}
let master := H₀ ∪ fixedThree
let A : Finset (Finset ℕ) := {{12,142},{80,86,90},{83,119,132}}
let Z := fixedThree ∪ {{37,43},{46,121,131,164}}
∀ H ∈ master.powerset, safe pos (B ∪ H) ↔ Z ⊆ H ∧ 2 ≤ (H ∩ A).card) := by
  have hnat : (fun a b : ℕ => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ℕ) :=
    Subsingleton.elim _ _
  have hfin : (fun a b : Finset ℕ => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq (Finset ℕ)) :=
    Subsingleton.elim _ _
  rw [hnat, hfin]
  intro D I tape r L B lin H₀ pos eqD same inj safe fixedThree master A Z H hH
  have hr (i x : ℕ) : x ∈ r i ↔ x ∈ range 171 ∧
      ∃ j ∈ range 6, (ouTape / 2^(8*(6*x+j))) % 256 = i+1 := by
    let _dec : (p : Prop) → Decidable p := Classical.propDecidable
    exact ⟨fun h => mem_filter.mp h, fun h => mem_filter.mpr h⟩
  clear_value r
  have hb : B = (range 169).image ouRow := (baseRows r hr).symm
  have ht : B ∪ master = (range 184).image ouRow := by
    rw [owRows184,owRows r hr,union_assoc]
    rfl
  have hz : Z = keyRows := by
    unfold keyRows
    rw [owRow181,owRow182,owRow183,owRow180,owRow174]
  have ha : A = choiceRows := by
    unfold choiceRows
    rw [owRow169,owRow170,owRow171]
  have hlin : lin = ouLin := by
    funext U w
    dsimp only [lin,D,ouLin]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ U <;> simp [hi]
  have hs : B ∪ H ⊆ (range 184).image ouRow := by
    rw [← ht]
    exact union_subset_union (Subset.refl B) (mem_powerset.mp hH)
  dsimp only [safe,inj,pos,same,eqD]
  rw [hz,ha,hlin,hb]
  rw [hb] at hs
  exact criterion H hs
