import Conjectures.TriangleLogSaving.Ow01.Left0
import Conjectures.TriangleLogSaving.Ow01.Left44
import Conjectures.TriangleLogSaving.Ow01.Left88
import Conjectures.TriangleLogSaving.Ow01.Left132
import Conjectures.TriangleLogSaving.Ow01.Incidence
import Conjectures.TriangleLogSaving.Ow01.Minors
import Conjectures.TriangleLogSaving.Ow01.Double
import Conjectures.TriangleLogSaving.Ow01.Collision

open Finset

private theorem ouHaveSpan : ∀ x < 171, ouSpan x := by
  intro x hx
  by_cases h : x < 44
  · exact ouInv_sound ouIV0 x (by omega) (by omega)
  by_cases h' : x < 88
  · exact ouInv_sound ouIV44 x (by omega) (by omega)
  by_cases h'' : x < 132
  · exact ouInv_sound ouIV88 x (by omega) (by omega)
  exact ouInv_sound ouIV132 x (by omega) (by omega)

private theorem ouHaveKT : ∀ r < 4, ouKT r = true := by
  intro r hr
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact ouKT0
  · exact ouKT1
  · exact ouKT2
  · exact ouKT3

private theorem ouRob (C : Finset ℕ) (hC : C ∈ (range 184).image ouRow)
    (w v : ℕ → ℝ) (hw : ∀ x ∈ range 171, 0 < w x) (hv : ∀ x ∈ range 171, 0 < v x)
    (hm : ∀ U ∈ ((range 184).image ouRow).erase C, (ouLin U w)^2 = (ouLin U v)^2)
    (x : ℕ) (hx : x ∈ range 171) : w x = v x := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hC
  let m := fun y => w y + v y
  let d := fun y => w y - v y
  obtain ⟨a,b,c,hab,hbc,hc,ht,hcover⟩ := ouCover ouFF ouFF_checked m
    (fun y hy => add_pos (hw y hy) (hv y hy))
  have hsup (i : ℕ) (hi : i < 184) (ha : i ≠ a) (hb : i ≠ b) (hc' : i ≠ c)
      (he' : i ≠ e) : ouLin (ouRow i) d = 0 := by
    have hne : ouRow i ≠ ouRow e := fun h => he' (ouInj i e hi (mem_range.mp he) h)
    refine ouDiff _ _ _ (hm (ouRow i) (mem_erase.mpr ⟨hne,mem_image_of_mem _ (mem_range.mpr hi)⟩)) ?_
    intro h
    rcases hcover i hi h with h|h|h
    · exact ha h
    · exact hb h
    · exact hc' h
  have hzero := ouK_sound a b c hab hbc hc ht e (fun i => ouLin (ouRow i) d) hsup
    (ouK_real ouHaveKT d)
  exact sub_eq_zero.mp (ouDot_full ouHaveSpan d (fun i hi => hzero i (by omega)) x hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.TriangleLogSaving.Ow01 : (open scoped Classical in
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
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
let inj := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → same M w v → eqD w v
let safe := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ C ∈ M, inj p (M.erase C)
let fixedThree : Finset (Finset ℕ) := {{20,29,31},{29,50},{37,53}}
(∀ a : ℕ → ℝ, ∃ w v, pos w ∧ pos v ∧ ¬eqD w v ∧ same M₀ w v ∧
  (∑ x ∈ D, w x) = (∑ x ∈ D, v x) ∧
  (∑ x ∈ D, a x * w x) = (∑ x ∈ D, a x * v x)) ∧
fixedThree ⊆ fixes ∧ free (M₀ ∪ fixedThree) ∧ safe pos (M₀ ∪ fixedThree)) := by
  have hnat : (fun a b : ℕ => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ℕ) :=
    Subsingleton.elim _ _
  have hfin : (fun a b : Finset ℕ => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq (Finset ℕ)) :=
    Subsingleton.elim _ _
  rw [hnat, hfin]
  intro D I tape r L B lin laws ok small quads free full double H₀ M₀ fixes pos eqD same inj safe fixedThree
  have hr (i x : ℕ) : x ∈ r i ↔ x ∈ range 171 ∧
      ∃ j ∈ range 6, (ouTape / 2^(8*(6*x+j))) % 256 = i+1 := by
    let _dec : (p : Prop) → Decidable p := Classical.propDecidable
    exact ⟨fun h => mem_filter.mp h, fun h => mem_filter.mpr h⟩
  clear_value r
  have hrows := owRows r hr
  have hvalid := owValid r hr
  have hlin : lin = ouLin := by
    funext U w
    dsimp only [lin, D, ouLin]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ U <;> simp [hi]
  have hM : M₀ = (range 181).image ouRow := hrows.symm
  have hT : fixedThree = owThree := rfl
  have hall : M₀ ∪ fixedThree = (range 184).image ouRow := by
    rw [hM,hT,owRows184]
  have hfree : free (M₀ ∪ fixedThree) := by
    dsimp only [free,quads]
    rw [hall,hlin]
    apply eq_empty_iff_forall_notMem.mpr
    intro F hF
    apply eq_empty_iff_forall_notMem.mp ouFree F
    simp only [mem_filter] at hF ⊢
    exact hF
  refine ⟨?_,?_,hfree,?_⟩
  · dsimp only [pos,eqD,same]
    rw [hM,hlin]
    exact owCollision
  · intro C hC
    rw [hT] at hC
    obtain ⟨hsmall,hok,hout⟩ := hvalid C hC
    simp only [fixes,mem_filter]
    refine ⟨mem_powerset.mpr hsmall.1,hsmall,?_,hout,?_,?_⟩
    · intro W hW
      apply hok W
      simp only [laws,mem_filter] at hW ⊢
      exact hW
    · have hsub : insert C M₀ ⊆ M₀ ∪ fixedThree := by
        rw [hT]
        exact insert_subset (mem_union_right _ hC) subset_union_left
      dsimp only [free,quads] at hfree ⊢
      apply eq_empty_iff_forall_notMem.mpr
      intro F hF
      simp only [mem_filter] at hF
      obtain ⟨hs,hp⟩ := hF
      obtain ⟨h1,h2⟩ := mem_powersetCard.mp hs
      apply eq_empty_iff_forall_notMem.mp hfree F
      simp only [mem_filter]
      exact ⟨mem_powersetCard.mpr ⟨h1.trans hsub,h2⟩,hp⟩
    · obtain ⟨j,hj,hj',rfl⟩ : ∃ j : ℕ, 181 ≤ j ∧ j < 184 ∧ ouRow j = C := by
        simp only [owThree,mem_insert,mem_singleton] at hC
        rcases hC with rfl|rfl|rfl
        · exact ⟨181,by decide,by decide,owRow181⟩
        · exact ⟨182,by decide,by decide,owRow182⟩
        · exact ⟨183,by decide,by decide,owRow183⟩
      dsimp only [double,full]
      rw [hM,hlin]
      exact owDouble (ouDot_full ouHaveSpan) ouInj j hj hj'
  · dsimp only [safe,inj,same,pos,eqD]
    rw [hall,hlin]
    exact ouRob
