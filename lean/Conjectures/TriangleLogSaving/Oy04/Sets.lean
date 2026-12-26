import Conjectures.TriangleLogSaving.Oy04.Core
import Conjectures.TriangleLogSaving.Oy04.Rows
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

open Finset

private def y4Rtest (i : ℕ) (L : List ℕ) : Bool :=
  (L.all fun x => x < 171) &&
    ((List.range 171).all fun x => (y4RM i).testBit x == L.contains x)

private theorem y4Rspec (i : ℕ) (L : List ℕ) (ht : y4Rtest i L = true) :
    y4Row i = L.toFinset := by
  simp only [y4Rtest,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    beq_iff_eq,decide_eq_true_eq] at ht
  ext x
  simp only [y4Row,mem_filter,mem_range,List.mem_toFinset]
  refine ⟨fun h => List.contains_iff_mem.mp ((ht.2 x h.1).symm.trans h.2), fun h => ?_⟩
  exact ⟨ht.1 x h, (ht.2 x (ht.1 x h)).trans (List.contains_iff_mem.mpr h)⟩


set_option maxRecDepth 8192 in
private theorem y4Val0 : y4Row 181 = {12,80,83} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    y4Rspec 181 [12,80,83] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem y4Val1 : y4Row 182 = {12,86,90,119,132} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    y4Rspec 182 [12,86,90,119,132] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem y4Val2 : y4Row 183 = {12,83,86,90} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    y4Rspec 183 [12,83,86,90] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem y4Val3 : y4Row 184 = {12,80,119,132} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    y4Rspec 184 [12,80,119,132] (by decide +kernel)

def y4Left := ({181,182} : Finset ℕ).image y4Row
def y4Right := ({183,184} : Finset ℕ).image y4Row
def y4New := Ico 181 185
def y4Triple (h : ℕ) := (y4New.erase h).image y4Row
def y4Common := ((range 181).filter fun i => y4Bad i = true).image y4Row

theorem y4Left_eq : y4Left = {{12,80,83},{12,86,90,119,132}} := by
  rw [y4Left,image_insert,image_singleton,y4Val0,y4Val1]

theorem y4Right_eq : y4Right = {{12,83,86,90},{12,80,119,132}} := by
  rw [y4Right,image_insert,image_singleton,y4Val2,y4Val3]

theorem y4New_eq : y4Left ∪ y4Right = y4New.image y4Row := by
  rw [y4Left,y4Right,← image_union]
  have h : ({181,182} : Finset ℕ) ∪ {183,184} = y4New := by
    ext i
    simp only [mem_union,mem_insert,mem_singleton,y4New,mem_Ico]
    omega
  rw [h]

theorem y4Old_eq : ovM = (range 181).image y4Row := by
  refine image_congr ?_
  intro i hi
  exact (y4Row_old i (mem_range.mp hi)).symm

theorem y4Table_eq (h : ℕ) (hh : 181 ≤ h) : ovM ∪ y4Triple h = y4Table h := by
  rw [y4Old_eq,y4Triple,y4Table,← image_union]
  have ht : range 181 ∪ y4New.erase h = (range 185).erase h := by
    ext i
    simp only [mem_union,mem_range,mem_erase,y4New,mem_Ico]
    omega
  rw [ht]

theorem y4MemTriple (i h : ℕ) (hi : i < 185) :
    y4Row i ∈ y4Triple h ↔ i ≠ h ∧ 181 ≤ i := by
  constructor
  · intro hm
    obtain ⟨j,hj,he⟩ := mem_image.mp hm
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
    rw [← y4InjRow j i hj' hi he]
    exact ⟨hn,hj⟩
  · rintro ⟨hne,hb⟩
    exact mem_image_of_mem _ (mem_erase.mpr ⟨hne,mem_Ico.mpr ⟨hb,hi⟩⟩)

theorem y4Pair_eq (h : ℕ) (hh : 181 ≤ h) (hh' : h < 185) :
    (if y4Left ⊆ y4Triple h then y4Left else y4Right) =
      ((y4New.erase h).erase (y4Mate h)).image y4Row := by
  have hs : y4Left ⊆ y4Triple h ↔ 181 ≠ h ∧ 182 ≠ h := by
    rw [y4Left,image_insert,image_singleton,insert_subset_iff,singleton_subset_iff,
        y4MemTriple 181 h (by decide),y4MemTriple 182 h (by decide)]
    omega
  by_cases hl : y4Left ⊆ y4Triple h
  · rw [ite_eq_left hl,y4Left]
    have ht := hs.mp hl
    apply congrArg (Finset.image y4Row)
    ext i
    simp only [mem_insert,mem_singleton,mem_erase,y4New,mem_Ico,y4Mate]
    split <;> omega
  · rw [ite_eq_right hl,y4Right]
    have ht := mt hs.mpr hl
    apply congrArg (Finset.image y4Row)
    ext i
    simp only [mem_insert,mem_singleton,mem_erase,y4New,mem_Ico,y4Mate]
    split <;> omega

private theorem y4New_size : (y4New.image y4Row).card = 4 := by
  have h : y4New.card = 4 := by simp [y4New]
  rw [card_image_of_injOn, h]
  intro i hi j hj
  exact y4InjRow i j (mem_Ico.mp hi).2 (mem_Ico.mp hj).2

theorem y4Triple_eq (H : Finset (Finset ℕ)) :
    H ∈ (y4Left ∪ y4Right).powersetCard 3 ↔
      ∃ h, 181 ≤ h ∧ h < 185 ∧ H = y4Triple h := by
  rw [y4New_eq,mem_powersetCard]
  constructor
  · rintro ⟨hs,hc⟩
    have hc' : (y4New.image y4Row \ H).card = 1 := by
      rw [card_sdiff_of_subset hs,y4New_size,hc]
    obtain ⟨C,hC⟩ := card_eq_one.mp hc'
    have hmem : C ∈ y4New.image y4Row \ H := by rw [hC]; exact mem_singleton_self _
    obtain ⟨hmem,hn⟩ := mem_sdiff.mp hmem
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hmem
    obtain ⟨hh,hh'⟩ := mem_Ico.mp hh
    refine ⟨h,hh,hh',?_⟩
    ext V
    constructor
    · intro hv
      obtain ⟨e,he,rfl⟩ := mem_image.mp (hs hv)
      exact mem_image_of_mem _ (mem_erase.mpr ⟨fun heq => hn (heq ▸ hv),he⟩)
    · intro hv
      obtain ⟨e,he,rfl⟩ := mem_image.mp hv
      obtain ⟨hne,he⟩ := mem_erase.mp he
      by_contra hm
      have ht : y4Row e ∈ y4New.image y4Row \ H :=
        mem_sdiff.mpr ⟨mem_image_of_mem _ he,hm⟩
      rw [hC,mem_singleton] at ht
      exact hne (y4InjRow _ _ (mem_Ico.mp he).2 hh' ht)
  · rintro ⟨h,hh,hh',rfl⟩
    refine ⟨image_mono y4Row (erase_subset h y4New),?_⟩
    rw [y4Triple,card_image_of_injOn,card_erase_of_mem (show h ∈ y4New from mem_Ico.mpr ⟨hh,hh'⟩)]
    · simp [y4New]
    · intro i hi j hj
      exact y4InjRow i j (mem_Ico.mp (mem_of_mem_erase hi)).2 (mem_Ico.mp (mem_of_mem_erase hj)).2

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem y4Count : y4Common.card = 118 := by
  rw [y4Common,card_image_of_injOn]
  · decide +kernel
  · intro i hi j hj
    exact y4InjRow i j (lt_trans (mem_range.mp (mem_filter.mp hi).1) (by decide : 181 < 185))
      (lt_trans (mem_range.mp (mem_filter.mp hj).1) (by decide : 181 < 185))

open scoped Classical

noncomputable def y4Victims (H : Finset (Finset ℕ)) :=
  (ovM ∪ H).filter fun C => ¬ y4Inj ((ovM ∪ H).erase C)

noncomputable def y4Weak :=
  ovM.filter fun C => ∃ U ∈ ovM, U ≠ C ∧
    ¬ (∀ d : ℕ → ℝ, (∀ V ∈ (ovM.erase C).erase U, ouLin V d = 0) → ∀ x ∈ range 171, d x = 0)

noncomputable def y4Shared :=
  ovM.filter fun C => ∀ H ∈ (y4Left ∪ y4Right).powersetCard 3, C ∈ y4Victims H

private theorem y4Counted (e : ℕ) (he : e < 181) :
    y4Row e ∈ y4Common ↔ y4Bad e = true := by
  constructor
  · intro h
    obtain ⟨i,hi,heq⟩ := mem_image.mp h
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    rw [← y4InjRow i e (by omega) (by omega) heq]
    exact hb
  · intro h
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr he,h⟩)

private theorem y4OldSub : y4Common ⊆ ovM := by
  rw [y4Old_eq]
  exact image_mono y4Row (filter_subset _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem y4Summary
    (hlower : ∀ h e : ℕ, 181 ≤ h → h < 185 → e < 185 →
      (e < 181 ∧ y4Bad e = true) ∨ (181 ≤ e ∧ e ≠ h ∧ e ≠ y4Mate h) →
      ¬ y4Inj ((y4Table h).erase (y4Row e)))
    (hupper : ∀ h e : ℕ, 181 ≤ h → h < 185 → e < 185 →
      (e < 181 ∧ y4Bad e = false) ∨ e = y4Mate h →
      y4Inj ((y4Table h).erase (y4Row e)))
    (hfrag : ∀ i : ℕ, i < 181 →
      (∃ U ∈ ovM, U ≠ ouRow i ∧ ¬ (∀ d : ℕ → ℝ,
        (∀ C ∈ (ovM.erase (ouRow i)).erase U, ouLin C d = 0) → ∀ x ∈ range 171, d x = 0)) →
      y4Bad i = true) :
    y4Shared.card = 118 ∧ y4Weak ⊆ y4Shared ∧
      ∀ H ∈ (y4Left ∪ y4Right).powersetCard 3,
        y4Inj (ovM ∪ H) ∧ y4Victims H ∩ ovM = y4Shared ∧
          y4Victims H ∩ H = (if y4Left ⊆ H then y4Left else y4Right) := by
  have old (H : Finset (Finset ℕ)) (hH : H ∈ (y4Left ∪ y4Right).powersetCard 3) :
      y4Victims H ∩ ovM = y4Common := by
    obtain ⟨h,hh,hh',rfl⟩ := (y4Triple_eq H).mp hH
    ext C
    by_cases hc : C ∈ ovM
    · have hmo : C ∈ (range 181).image y4Row := by rw [← y4Old_eq]; exact hc
      obtain ⟨e,he,rfl⟩ := mem_image.mp hmo
      replace he := mem_range.mp he
      have hu := mem_union_left (y4Triple h) hc
      rw [mem_inter,y4Victims,mem_filter,and_iff_left hc,and_iff_right hu,
          y4Table_eq h hh,y4Counted e he]
      constructor
      · intro hn
        cases hb : y4Bad e with
        | true => rfl
        | false => exact False.elim (hn (hupper h e hh hh' (by omega) (.inl ⟨he,hb⟩)))
      · exact fun hb => hlower h e hh hh' (by omega) (.inl ⟨he,hb⟩)
    · exact iff_of_false (fun t => hc (mem_inter.mp t).2) (fun t => hc (y4OldSub t))
  have hall : y4Shared = y4Common := by
    ext C
    rw [y4Shared,mem_filter]
    constructor
    · rintro ⟨hc,ha⟩
      have ht := (y4Triple_eq (y4Triple 181)).mpr ⟨181,le_rfl,by decide,rfl⟩
      rw [← old _ ht]
      exact mem_inter.mpr ⟨ha _ ht,hc⟩
    · intro hc
      refine ⟨y4OldSub hc,?_⟩
      intro H hH
      rw [← old H hH] at hc
      exact (mem_inter.mp hc).1
  rw [hall]
  refine ⟨y4Count,?_,?_⟩
  · intro C hc
    obtain ⟨hm,hw⟩ := mem_filter.mp hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    replace hi := mem_range.mp hi
    have hb := hfrag i hi hw
    rw [← y4Row_old i hi]
    exact (y4Counted i hi).mpr hb
  intro H hH
  refine ⟨?_,old H hH,?_⟩
  · obtain ⟨h,hh,hh',rfl⟩ := (y4Triple_eq H).mp hH
    rw [y4Table_eq h hh]
    have hb : y4Mate h < 185 := by unfold y4Mate; split <;> omega
    intro w v hw hv hd
    apply hupper h (y4Mate h) hh hh' hb (.inr rfl) w v hw hv
    exact fun C hc => hd C (mem_of_mem_erase hc)
  · obtain ⟨h,hh,hh',rfl⟩ := (y4Triple_eq H).mp hH
    rw [y4Pair_eq h hh hh']
    ext C
    constructor
    · intro hc
      obtain ⟨hhit,ht⟩ := mem_inter.mp hc
      obtain ⟨e,he,rfl⟩ := mem_image.mp ht
      have he' := (mem_Ico.mp (mem_of_mem_erase he)).2
      have hn := (mem_filter.mp hhit).2
      rw [y4Table_eq h hh] at hn
      have hm : e ≠ y4Mate h := fun hme => hn (hupper h e hh hh' he' (.inr hme))
      exact mem_image_of_mem _ (mem_erase.mpr ⟨hm,he⟩)
    · intro hc
      obtain ⟨e,he,rfl⟩ := mem_image.mp hc
      obtain ⟨hm,he⟩ := mem_erase.mp he
      have hn := (mem_erase.mp he).1
      obtain ⟨hb,he'⟩ := mem_Ico.mp (mem_of_mem_erase he)
      have ht : y4Row e ∈ y4Triple h := mem_image_of_mem _ he
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_right _ ht,?_⟩,ht⟩
      rw [y4Table_eq h hh]
      exact hlower h e hh hh' he' (.inr ⟨hb,hn,hm⟩)

private theorem y4Viff (C : Finset ℕ) (H : Finset (Finset ℕ)) :
    C ∈ y4Victims H ↔ C ∈ ovM ∪ H ∧ ¬y4Inj ((ovM ∪ H).erase C) := by
  classical
  unfold y4Victims
  rw [mem_filter]

private theorem y4Wiff (C : Finset ℕ) :
    C ∈ y4Weak ↔ C ∈ ovM ∧ ∃ U ∈ ovM, U ≠ C ∧
      ¬ (∀ d : ℕ → ℝ, (∀ V ∈ (ovM.erase C).erase U, ouLin V d = 0) → ∀ x ∈ range 171, d x = 0) := by
  classical
  unfold y4Weak
  rw [mem_filter]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem y4Bridge
    (hy : y4Shared.card = 118 ∧ y4Weak ⊆ y4Shared ∧
      ∀ H ∈ (y4Left ∪ y4Right).powersetCard 3,
        y4Inj (ovM ∪ H) ∧ y4Victims H ∩ ovM = y4Shared ∧
          y4Victims H ∩ H = (if y4Left ⊆ H then y4Left else y4Right)) : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let L : Finset ℕ := {30,37,47,103,121,173}
let B := (I \ L).image r
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let full := fun M : Finset (Finset ℕ) =>
  ∀ d : ℕ → ℝ, (∀ C ∈ M, lin C d = 0) → ∀ x ∈ D, d x = 0
let H₀ : Finset (Finset ℕ) := {{12,142},{80,86,90},{83,119,132},{0,17,30,63,135,141},{124,126,169},{46,121,131,164},{55,134,148},{83,91,135,139,158},{0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170},{164,165},{21,34,35,63,67,76,78,85,89,99,158,160},{37,43}}
let M₀ := B ∪ H₀
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
let inj := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → same M w v → eqD w v
let oldfrag := M₀.filter fun C => ∃ U ∈ M₀, U ≠ C ∧ ¬full ((M₀.erase C).erase U)
let leftPair : Finset (Finset ℕ) := {{12,80,83},{12,86,90,119,132}}
let rightPair : Finset (Finset ℕ) := {{12,83,86,90},{12,80,119,132}}
let fourNew := leftPair ∪ rightPair
let fail := fun H => (M₀ ∪ H).filter fun C => ¬ inj pos ((M₀ ∪ H).erase C)
let triples := fourNew.powersetCard 3
let common := M₀.filter fun C => ∀ H ∈ triples, C ∈ fail H
common.card = 118 ∧ oldfrag ⊆ common ∧
∀ H ∈ triples, inj pos (M₀ ∪ H) ∧ fail H ∩ M₀ = common ∧
  (fail H ∩ H) = (if leftPair ⊆ H then leftPair else rightPair)) := by
  have hnat : (fun a b : ℕ => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ℕ) :=
    Subsingleton.elim _ _
  have hfin : (fun a b : Finset ℕ => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq (Finset ℕ)) :=
    Subsingleton.elim _ _
  rw [hnat, hfin]
  intro D I tape r L B lin full H₀ M₀ pos eqD same inj oldfrag leftPair rightPair fourNew fail triples common
  have hr (i x : ℕ) : x ∈ r i ↔ x ∈ range 171 ∧
      ∃ j ∈ range 6, (ouTape / 2^(8*(6*x+j))) % 256 = i+1 := by
    let _dec : (p : Prop) → Decidable p := Classical.propDecidable
    exact ⟨fun h => mem_filter.mp h, fun h => mem_filter.mpr h⟩
  clear_value r
  have hrows := owRows r hr
  have hlin : lin = ouLin := by
    funext U w
    dsimp only [lin, D, ouLin]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ U <;> simp [hi]
  have hM : M₀ = (range 181).image ouRow := hrows.symm
  have hl : leftPair = y4Left := y4Left_eq.symm
  have hr' : rightPair = y4Right := y4Right_eq.symm
  have ht : triples = (y4Left ∪ y4Right).powersetCard 3 := by
    dsimp only [triples,fourNew]
    rw [hl,hr']
  have hf (H : Finset (Finset ℕ)) : fail H = y4Victims H := by
    ext C
    rw [y4Viff]
    dsimp only [fail,inj,pos,same,eqD]
    simp only [mem_filter,hM,hlin,y4Inj,o4same,o4pos,o4eq,ovM,D]
  have ho : oldfrag = y4Weak := by
    ext C
    rw [y4Wiff]
    dsimp only [oldfrag,full]
    simp only [mem_filter,hM,hlin,ovM,D]
  have hc : common = y4Shared := by
    ext C
    dsimp only [common]
    simp only [mem_filter,hM,hf,ht,y4Shared,ovM]
  rw [ho,hc,ht]
  refine ⟨hy.1,hy.2.1,?_⟩
  intro H hH
  obtain ⟨ha,hb,hd⟩ := hy.2.2 H hH
  refine ⟨?_,?_,?_⟩
  · dsimp only [inj,pos,same,eqD]
    rw [hM,hlin]
    exact ha
  · rw [hf,hM]
    exact hb
  · simpa only [hf,hl,hr'] using hd
