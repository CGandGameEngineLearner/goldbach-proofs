import Conjectures.TriangleLogSaving.Pb06.Winners

namespace F.Cup.PB06
open Finset
open scoped Classical

/-- A row missing from X cannot be represented in X by a different index if
    two sets on which the encoding is injective contain that row and cover X. -/
private theorem distinct_images {f : ℕ → Finset ℕ} {X Y Z : Finset ℕ} {i : ℕ}
    (hy : Set.InjOn f (↑Y : Set ℕ)) (hz : Set.InjOn f (↑Z : Set ℕ))
    (hx : i ∉ X) (iy : i ∈ Y) (iz : i ∈ Z) (hsub : X ⊆ Y ∪ Z) :
    X.image f ≠ Y.image f := by
  intro e
  have hm : f i ∈ X.image f := e.symm ▸ mem_image_of_mem _ iy
  obtain ⟨a,ha,he⟩ := mem_image.mp hm
  have hai : a = i := (mem_union.mp (hsub ha)).elim
    (fun h => hy h iy he) (fun h => hz h iz he)
  exact hx (hai ▸ ha)

/-- Separate the two fibers using their different singleton gap sets. -/
private theorem split_counts {α β : Type} [DecidableEq α] [DecidableEq β]
    {s y : Finset α} {x : α} {t u : β} (g : α → Finset β)
    (hs : s = insert x y) (hy : y.card = 3) (hne : t ≠ u)
    (gx : g x = {t}) (gy : ∀ a ∈ y, g a = {u}) :
    s.card = 4 ∧ (s.filter fun a => t ∈ g a).card = 1 ∧
      (s.filter fun a => u ∈ g a).card = 3 ∧ ∀ a ∈ s, t ∈ g a ∨ u ∈ g a := by
  have hxy : x ∉ y := by
    intro h
    exact hne (singleton_inj.mp (gx.symm.trans (gy _ h)))
  have hitT : (s.filter fun a => t ∈ g a) = {x} := by
    ext a
    rw [hs,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h|h,ha⟩
      · exact h
      · rw [gy a h,mem_singleton] at ha
        exact (hne ha).elim
    · rintro rfl
      exact ⟨Or.inl rfl, by rw [gx,mem_singleton]⟩
  have hitU : (s.filter fun a => u ∈ g a) = y := by
    ext a
    rw [hs,mem_filter,mem_insert]
    constructor
    · rintro ⟨rfl|h,ha⟩
      · rw [gx,mem_singleton] at ha
        exact (hne ha.symm).elim
      · exact h
    · intro h
      exact ⟨Or.inr h,by rw [gy a h,mem_singleton]⟩
  rw [hitT,hitU,card_singleton,hs,card_insert_of_notMem hxy,hy]
  refine ⟨rfl,rfl,rfl,?_⟩
  intro a ha
  rcases mem_insert.mp ha with rfl|h
  · left
    rw [gx,mem_singleton]
  · right
    rw [gy a h,mem_singleton]

private theorem near_size {H : Finset (Finset ℕ)} (h : H ∈ nearSet) : H.card = 14 :=
  (mem_powersetCard.mp (mem_filter.mp h).1).2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem gap_not_safe_of_hole {G : Finset (Finset ℕ)} {x y u : ℕ} (hG : G.Nonempty)
    (hx : x ∈ D) (hy : y ∈ D) (hu : u ∈ D) (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    (hg : (x,y,x,u) ∈ gapsOf G) : ¬ safe PB06.Neg.good G := by
  apply PB06.gap_not_safe G x y u hx hy hu hxy hxu hyu hG
  have he : (G.filter fun C => (x ∈ C ↔ y ∉ C) ∧ (x ∈ C ↔ u ∉ C)).card =
      count G (x,y,x,u) := by
    unfold count
    apply congrArg Finset.card
    ext C
    simp [mem_filter,hit]
  rw [he]
  exact (mem_filter.mp hg).2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 15000000 in
theorem conclude :
    (open scoped Classical in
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
let E := D.powerset.filter fun C => small C ∧ ok C ∧ free (insert C B)
let tests := (D ×ˢ D ×ˢ D ×ˢ D).filter fun t =>
  let (x,y,z,u) := t
  (x = z ∧ y < u ∧ x ≠ y ∧ x ≠ u) ∨ (x < y ∧ z < u ∧ ({x,y,z,u} : Finset ℕ).card = 4)
let hit := fun (C : Finset ℕ) (t : ℕ × ℕ × ℕ × ℕ) =>
  let (x,y,z,u) := t
  (x ∈ C ↔ y ∉ C) ∧ (if x = z then (x ∈ C ↔ u ∉ C) else (z ∈ C ↔ u ∈ C))
let count := fun (M : Finset (Finset ℕ)) (t : ℕ × ℕ × ℕ × ℕ) => (M.filter fun C => hit C t).card
let H₀ : Finset (Finset ℕ) := {{12,142},{80,86,90},{83,119,132},{0,17,30,63,135,141},{124,126,169},{46,121,131,164},{55,134,148},{83,91,135,139,158},{0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170},{164,165},{21,34,35,63,67,76,78,85,89,99,158,160},{37,43}}
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun i => 0 < w i).card
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
let inj := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → same M w v → eqD w v
let safe := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ C ∈ M, inj p (M.erase C)
let fixedThree : Finset (Finset ℕ) := {{20,29,31},{29,50},{37,53}}
let master := H₀ ∪ fixedThree
let gaps := fun G : Finset (Finset ℕ) => tests.filter fun t => count G t < 2
let near := (E.powersetCard 14).filter fun H => (master \ H).card = 2 ∧
  free (B ∪ H) ∧ safe pos (B ∪ H) ∧ (gaps (B ∪ H)).card = 1
let t : ℕ × ℕ × ℕ × ℕ := (158,112,158,139)
let u : ℕ × ℕ × ℕ × ℕ := (164,99,164,121)
near.card = 4 ∧ (near.filter fun H => t ∈ gaps (B ∪ H)).card = 1 ∧
(near.filter fun H => u ∈ gaps (B ∪ H)).card = 3 ∧
∀ H ∈ near, ¬ safe good (B ∪ H)) := by
  apply transfer
  let X := trial 1856 2297 1848
  let A := trial 3090 4 2639
  let J := trial 3090 2 2639
  let K := trial 3090 8 2639
  let y := ({A.image normRow, J.image normRow, K.image normRow} : Finset (Finset (Finset ℕ)))
  have hn (H : Finset (Finset ℕ)) :
      H ∈ nearSet ↔ H = X.image normRow ∨ H = A.image normRow ∨
        H = J.image normRow ∨ H = K.image normRow := near_iff H
  have hs : nearSet = insert (X.image normRow) y := by
    ext H
    simp only [y,hn H,mem_insert,mem_singleton]
  have hx : X.image normRow ∈ nearSet := (hn _).mpr (.inl rfl)
  have ha : A.image normRow ∈ nearSet := (hn _).mpr (.inr (.inl rfl))
  have hj : J.image normRow ∈ nearSet := (hn _).mpr (.inr (.inr (.inl rfl)))
  have hk : K.image normRow ∈ nearSet := (hn _).mpr (.inr (.inr (.inr rfl)))
  have ij : Set.InjOn normRow (↑J : Set ℕ) :=
    card_image_iff.mp ((near_size hj).trans (by unfold J; decide +kernel))
  have ik : Set.InjOn normRow (↑K : Set ℕ) :=
    card_image_iff.mp ((near_size hk).trans (by unfold K; decide +kernel))
  have ia : Set.InjOn normRow (↑A : Set ℕ) :=
    card_image_iff.mp ((near_size ha).trans (by unfold A; decide +kernel))
  have hy : y.card = 3 := by
    apply card_triple_eq_three_iff.mpr
    refine ⟨distinct_images (i := 4) ij ik ?_ ?_ ?_ ?_,
      distinct_images (i := 4) ik ij ?_ ?_ ?_ ?_,
      distinct_images (i := 2) ik ia ?_ ?_ ?_ ?_⟩ <;>
      simp only [A,J,K] <;> decide +kernel
  let g := fun H => gapsOf (B ∪ H)
  have gx : g (X.image normRow) = {(158,112,158,139)} := by
    exact (goodTrial hx misses_1856_2297 (by unfold X; decide +kernel)).trans
      (congrArg singleton probe678)
  have gy : ∀ H ∈ y, g H = {(164,99,164,121)} := by
    intro H hH
    simp only [y,mem_insert,mem_singleton] at hH
    rw [← probe725]
    rcases hH with rfl|rfl|rfl
    · exact goodTrial ha misses_3090_4 (by unfold A; decide +kernel)
    · exact goodTrial hj misses_3090_2 (by unfold J; decide +kernel)
    · exact goodTrial hk misses_3090_8 (by unfold K; decide +kernel)
  obtain ⟨h4,h1,h3,hgap⟩ := split_counts g hs hy (by decide) gx gy
  refine ⟨h4,h1,h3,?_⟩
  intro H hH
  have hG : (B ∪ H).Nonempty := by
    obtain ⟨C,hC⟩ := card_pos.mp (show 0 < H.card from by rw [near_size hH]; decide)
    exact ⟨C,mem_union_right _ hC⟩
  rcases hgap H hH with ht|hu
  · exact gap_not_safe_of_hole hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ht
  · exact gap_not_safe_of_hole hG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hu

end F.Cup.PB06
