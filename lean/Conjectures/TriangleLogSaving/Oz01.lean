import Mathlib
import Conjectures.TriangleLogSaving.Ow02.Result
import Conjectures.TriangleLogSaving.Ou01.Bridge

/- The reduction of a quartet to its old rows and the converse construction
   adapt Ow02.Quartet and Ow02.Sufficient (Apache-2.0). The frozen-family
   conversion at the end adapts Ow02.lean. Here we keep both row indices
   and classify *all* quartets for the three exceptional pairs. -/

namespace OZ01
open PairErasure Finset OV01 OV03 OW02

def leftIds : Finset ℕ := {1,117,177}
def rightIds : Finset ℕ := {11,140}
def stars : Rows := {{29,50},{50,68},{50,87,108}}
def keys : Finset (ℕ × ℕ) := {(1,10),(1,25),(10,25)}
def leftRows := leftIds.image row
def rightRows := rightIds.image row

open scoped Classical in
noncomputable def wins := OW02.both.filter fun P => ¬ safe P

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem star_table :
    (OU02.winners.filter fun C => C ⊆ row 160).filter (fun C => 50 ∈ C) = stars ∧
    (OU02.winners.filter fun C => 50 ∈ C).card = 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem names :
    ({row 1,row 117} : Rows) ∪ (OU02.H₀.filter fun C => 50 ∈ C) = leftRows ∧
    ({row 11,row 140} : Rows) = rightRows := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem key_table :
    keys.image choice = stars.powersetCard 2 ∧ (keys.image choice).card = 3 ∧
      ∀ p ∈ keys, p.1 ∈ range 42 ∧ p.2 ∈ range 42 ∧ p.1 < p.2 ∧
        OW02.ok p = true ∧ fails p = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem winners_exact : wins = keys.image choice := by
  classical
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro P hP
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hP
    obtain ⟨hb,hc,hlt,a,b⟩ := key_table.2.2 p hp
    have hidx : p ∈ indices := mem_filter.mpr ⟨mem_product.mpr ⟨hb,hc⟩,hlt⟩
    have sub : choice p ⊆ OU02.fixes :=
      insert_subset_iff.mpr ⟨fix_mem hb,singleton_subset_iff.mpr (fix_mem hc)⟩
    have ne : w p.1 ≠ w p.2 := fun e => hlt.ne (win_inj hb hc e)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,card_pair ne⟩,
      (recovery p hidx).mpr a⟩,(quartets p hidx).mpr b⟩
  · exact le_of_eq (OW02.answer.2.1.trans key_table.2.1.symm)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem neighborhoods :
    ∀ p ∈ keys, near (w p.1) (w p.2) = [1,11,117,140,177] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem edges_exact :
    ∀ i ∈ ([1,11,117,140,177] : List ℕ), ∀ j ∈ ([1,11,117,140,177] : List ℕ),
      edge i j = true →
      (i ∈ leftIds ∧ j ∈ rightIds) ∨ (j ∈ leftIds ∧ i ∈ rightIds) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem grid :
    ∀ i ∈ leftIds, ∀ j ∈ rightIds, i ∈ I ∧ j ∈ I ∧ i ≠ j ∧ i ∉ fam ∧
      ∀ p ∈ keys, ready (w p.1) (w p.2) i j = true := by decide +kernel

/- Positive mass makes the observation strictly decrease along any
   proper inclusion of subsets of D. -/
set_option maxRecDepth 8192 in
private lemma balanced_subset {A B : Finset ℕ} {m : ℕ → ℝ} (hm : Pos m)
    (ha : obs A m = 0) (hb : obs B m = 0) (hd : B ⊆ D) (ab : A ⊆ B) : A = B := by
  apply Subset.antisymm ab
  intro x hx
  by_contra hn
  have lt : obs B m < obs A m := by
    unfold obs
    apply sum_lt_sum
    · intro y hy
      by_cases a : y ∈ A
      · simp only [a,ab a,ite_true,le_refl]
      · rw [ite_eq_right a]
        split
        · exact neg_le_self (hm y hy).le
        · exact le_rfl
    · exact ⟨x,hd hx,by rw [ite_eq_left hx,ite_eq_right hn]; exact neg_lt_self (hm x (hd hx))⟩
  exact lt.ne (hb.trans ha.symm)

/- Columns 0, 1 and 10 provide a direct certificate that no new cut
   is the complement of an old one. -/
set_option maxRecDepth 8192 in
private lemma sparse_new : ∀ b ∈ range 42, 10 ∉ OU02.winner b ∧
    (0 ∉ OU02.winner b ∨ 1 ∉ OU02.winner b) := by
  decide +kernel

set_option maxRecDepth 8192 in
private lemma sparse_old : ∀ i ∈ I, (code i).testBit 10 = true →
    (code i).testBit 0 = false ∧ (code i).testBit 1 = false := by
  decide +kernel

set_option maxRecDepth 8192 in
private lemma not_complement {C : Finset ℕ} (hc : C ∈ OU02.fixes)
    {i : ℕ} (hi : i ∈ I) : C ≠ D \ row i := by
  rw [fix_eq] at hc
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
  obtain ⟨no,absent⟩ := sparse_new b hb
  intro eq
  have at10 : 10 ∈ row i :=
    by_contra fun neg => no (eq.symm ▸ mem_sdiff.mpr ⟨by decide,neg⟩)
  obtain ⟨a,c⟩ := sparse_old i hi (mem_row.mp at10).2
  rw [eq] at absent
  simp only [mem_sdiff,mem_row,a,c,Bool.false_eq_true,and_false,not_false_eq_true,and_true] at absent
  exact absent.elim (fun h => h (by decide)) (fun h => h (by decide))

set_option maxRecDepth 8192 in
private lemma crosses {C A : Finset ℕ} (hc : C ∈ OU02.fixes) (ha : A ⊆ D)
    (ne : C ≠ A) (nc : C ≠ D \ A) {b : ℕ} (bits : ∀ x ∈ D, b.testBit x = true ↔ x ∈ A)
    {m : ℕ → ℝ} (hm : Pos m) (c : obs C m = 0) (a : obs A m = 0) :
    (((OU02.mark C &&& b) != 0) && ((OU02.mark C &&& b) != OU02.mark C) &&
      ((OU02.mark C &&& b) != b)) = true := by
  have mem (x : ℕ) (hx : x ∈ D) :
      (OU02.mark C &&& b).testBit x = true ↔ x ∈ C ∧ x ∈ A := by
    rw [Nat.testBit_and,Bool.and_eq_true,OU02.mem_mark,bits x hx]
  simp only [Bool.and_eq_true,bne_iff_ne]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro eq
    apply nc
    have oa : obs (D \ A) m = 0 := by
      rw [← neg_zero,← a]
      unfold obs
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro x hx
      by_cases h : x ∈ A <;> simp [mem_sdiff,hx,h]
    apply balanced_subset hm c oa sdiff_subset
    intro x hx
    have xd := fix_sub hc hx
    refine mem_sdiff.mpr ⟨xd,fun h => ?_⟩
    have contradiction := (mem x xd).mpr ⟨hx,h⟩
    simp [eq] at contradiction
  · intro eq
    apply ne
    apply balanced_subset hm c a ha
    intro x hx
    exact ((mem x (fix_sub hc hx)).mp (by rw [eq,OU02.mem_mark]; exact hx)).2
  · intro eq
    apply ne.symm
    apply balanced_subset hm a c (fix_sub hc)
    intro x hx
    exact ((mem x (ha hx)).mp (by rw [eq,bits x (ha hx)]; exact hx)).1

set_option maxRecDepth 8192 in
private lemma old_cross {C : Finset ℕ} {i : ℕ} (hc : C ∈ OU02.fixes) (hi : i ∈ I)
    {m : ℕ → ℝ} (hm : Pos m) (c : obs C m = 0) (a : obs (row i) m = 0) :
    joins C i = true := by
  have ne : C ≠ row i := fun e => fix_out hc (e.symm ▸ mem_image_of_mem _ hi)
  exact crosses hc (row_sub i hi) ne (not_complement hc hi) (b := code i)
    (fun x hx => by rw [mem_row,and_iff_right hx]) hm c a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private theorem reduce_four {C E : Finset ℕ} (hc : C ∈ OU02.fixes) (he : E ∈ OU02.fixes)
    (hne : C ≠ E) {F : Rows} (hF : F ∈ OU02.quads (M ∪ {C,E})) :
    ∃ i ∈ near C E, ∃ j ∈ near C E, edge i j = true ∧ F = {C,E} ∪ {row i,row j} := by
  classical
  obtain ⟨ht,m,hm,hz⟩ := mem_filter.mp hF
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
  have z : ∀ U ∈ F, obs U m = 0 := hz
  have both_needed (U : Finset ℕ) (hu : U ∈ OU02.fixes) : ¬ F ⊆ insert U M := by
    intro le
    have good : OU02.quads (insert U OU02.M₀) = ∅ := (mem_filter.mp hu).2.2.2.2.1
    rw [OU02.original] at good
    have bad : F ∈ OU02.quads (insert U M) :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨le,sz⟩,m,hm,hz⟩
    rw [good] at bad
    exact notMem_empty _ bad
  have cf : C ∈ F := by
    by_contra no
    apply both_needed E he
    intro U hu
    have v := sub hu
    rw [mem_union,mem_insert,mem_singleton] at v
    rw [mem_insert]
    exact v.elim Or.inr (fun a => Or.inl (a.resolve_left (fun e => no (e ▸ hu))))
  have ef : E ∈ F := by
    by_contra no
    apply both_needed C hc
    intro U hu
    have v := sub hu
    rw [mem_union,mem_insert,mem_singleton] at v
    rw [mem_insert]
    exact v.elim Or.inr (fun a => Or.inl (a.resolve_right (fun e => no (e ▸ hu))))
  have inF : ({C,E} : Rows) ⊆ F := insert_subset_iff.mpr ⟨cf,singleton_subset_iff.mpr ef⟩
  have old : F \ {C,E} ⊆ M := by
    intro U hu
    obtain ⟨mem,n⟩ := mem_sdiff.mp hu
    exact (mem_union.mp (sub mem)).resolve_right n
  have card : (F \ {C,E}).card = 2 := by rw [card_sdiff_of_subset inF,sz,card_pair hne]
  obtain ⟨i,hi,j,hj,ij,eq⟩ := split2 old card
  have inside : ({row i,row j} : Rows) ⊆ F := by rw [← eq]; exact sdiff_subset
  have near_of (k : ℕ) (hk : k ∈ I) (hf : row k ∈ F) : k ∈ near C E :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hk),
      Bool.and_eq_true_iff.mpr ⟨old_cross hc hk hm (z _ cf) (z _ hf),
        old_cross he hk hm (z _ ef) (z _ hf)⟩⟩
  have fi := inside (mem_insert_self _ _)
  have fj := inside (mem_insert_of_mem (mem_singleton_self _))
  refine ⟨i,near_of i hi fi,j,near_of j hj fj,
    edge_of_zero hi hj ij.ne hm (z _ fi) (z _ fj),?_⟩
  rw [← eq,union_comm,sdiff_union_of_subset inF]

set_option maxRecDepth 8192 in
private theorem realize_four {C E : Finset ℕ} (hc : C ∈ OU02.fixes) (he : E ∈ OU02.fixes)
    (hne : C ≠ E) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j)
    (h : Balanced C E i j) : {C,E} ∪ {row i,row j} ∈ OU02.quads (M ∪ {C,E}) := by
  classical
  obtain ⟨m,dom,a,b,c,e⟩ := h (fun _ => 0)
  have pm : Pos m := fun x hx => by simpa using dom x hx
  have old : ({row i,row j} : Rows) ⊆ M :=
    insert_subset_iff.mpr ⟨mem_image_of_mem _ hi,singleton_subset_iff.mpr (mem_image_of_mem _ hj)⟩
  have noE : E ∉ ({row i,row j} : Rows) := fun mem => fix_out he (old mem)
  have noC : C ∉ ({E,row i,row j} : Rows) := fun mem =>
    fix_out hc (old ((mem_insert.mp mem).resolve_left hne))
  have card : ({C,E,row i,row j} : Rows).card = 4 := by
    rw [card_insert_of_notMem noC,card_insert_of_notMem noE,
      card_pair (fun eq => ij (inj hi hj eq))]
  have sub : ({C,E,row i,row j} : Rows) ⊆ M ∪ {C,E} := by
    rw [insert_subset_iff,insert_subset_iff]
    exact ⟨mem_union_right _ (mem_insert_self _ _),
      mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)),
      fun _ hu => mem_union_left _ (old hu)⟩
  have bad : ({C,E,row i,row j} : Rows) ∈ OU02.quads (M ∪ {C,E}) := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,card⟩,m,pm,?_⟩
    intro U hu
    rw [mem_insert,mem_insert,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact c
    · exact e
    · exact a
    · exact b
  simpa only [insert_union,singleton_union] using bad

def blocks (P : Rows) : Finset Rows :=
  (leftRows ×ˢ rightRows).image (fun z => P ∪ {z.1,z.2})

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1100000 in
theorem all_four {P : Rows} (hP : P ∈ wins) :
    OU02.quads (M ∪ P) = blocks P := by
  rw [winners_exact] at hP
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hP
  obtain ⟨hb,hc,hlt,_⟩ := key_table.2.2 p hp
  have ne : w p.1 ≠ w p.2 := fun e => hlt.ne (win_inj hb hc e)
  ext F
  constructor
  · intro hF
    obtain ⟨i,hi,j,hj,hij,eq⟩ := reduce_four (fix_mem hb) (fix_mem hc) ne hF
    rw [neighborhoods p hp] at hi hj
    rcases edges_exact i hi j hj hij with ⟨li,rj⟩|⟨lj,ri⟩
    · exact mem_image.mpr ⟨(row i,row j),mem_product.mpr
        ⟨mem_image_of_mem row li,mem_image_of_mem row rj⟩,eq.symm⟩
    · rw [pair_comm (row i)] at eq
      exact mem_image.mpr ⟨(row j,row i),mem_product.mpr
        ⟨mem_image_of_mem row lj,mem_image_of_mem row ri⟩,eq.symm⟩
  · intro hF
    obtain ⟨⟨U,V⟩,hz,rfl⟩ := mem_image.mp hF
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    change U ∈ leftRows at hu
    change V ∈ rightRows at hv
    obtain ⟨i,li,rfl⟩ := mem_image.mp hu
    obtain ⟨j,rj,rfl⟩ := mem_image.mp hv
    obtain ⟨hi,hj,ij,_,hr⟩ := grid i li j rj
    exact realize_four (fix_mem hb) (fix_mem hc) ne hi hj ij (ready_balanced (hr p hp))

set_option maxRecDepth 8192 in
theorem all_rank (U : Finset ℕ) (hu : U ∈ leftRows) (V : Finset ℕ) (hv : V ∈ rightRows) :
    Full ((M.erase U).erase V) := by
  obtain ⟨i,li,rfl⟩ := mem_image.mp hu
  obtain ⟨j,rj,rfl⟩ := mem_image.mp hv
  obtain ⟨hi,hj,ij,hout,_⟩ := grid i li j rj
  have eq : (M.erase (row i)).erase (row j) = M \ {row i,row j} := by
    ext U
    simp only [mem_erase,mem_sdiff,mem_insert,mem_singleton]
    constructor
    · rintro ⟨nj,ni,h⟩
      exact ⟨h,fun h' => h'.elim ni nj⟩
    · rintro ⟨h,n⟩
      exact ⟨fun e => n (.inr e),fun e => n (.inl e),h⟩
  rw [eq]
  exact good hi hj ij hout

end OZ01

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.TriangleLogSaving.Oz01 : (open scoped Classical in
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
let inside := fixes.filter fun C => C ⊆ r 165
let star := inside.filter fun C => 50 ∈ C
let X := ({r 1,r 122} : Finset (Finset ℕ)) ∪ (H₀.filter fun C => 50 ∈ C)
let Y : Finset (Finset ℕ) := {r 11,r 145}
let win := (fixes.powersetCard 2).filter fun P => ¬ free (M₀ ∪ P) ∧ inj pos (M₀ ∪ P)
star = {{29,50},{50,68},{50,87,108}} ∧ (fixes.filter fun C => 50 ∈ C).card = 4 ∧
win = star.powersetCard 2 ∧ ∀ P ∈ win,
  quads (M₀ ∪ P) = (X ×ˢ Y).image (fun z => P ∪ {z.1,z.2}) ∧
  ∀ U ∈ X, ∀ V ∈ Y, full ((M₀.erase U).erase V)) := by
  intro D' I' tape' row' L' B' lin' laws' ok' small' quads' free' full' double' H' M' fixes'
    pos eqD same inj inside star X Y win
  have hrow : row' = OU02.r := by
    funext i
    ext x
    simp only [row', OU02.r,K.given,@Finset.mem_filter]
    rfl
  have hL : L' = OU02.L := by
    unfold L' OU02.L K.L
    congr 25 <;> apply Subsingleton.elim
  have hB : B' = OU02.B := by
    ext C
    simp only [B', OU02.B, @Finset.mem_image, @Finset.mem_sdiff,hL,hrow]
    rfl
  have hlin : lin' = OU02.lin := by
    funext C w
    unfold lin' OU02.lin K.lin
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ C <;> simp [hi]
  have hlaws : laws' = OU02.laws := by
    ext W
    simp only [laws',OU02.laws,@Finset.mem_filter,hB]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun C => imp_congr_right fun _ => ?_))
    apply iff_of_eq
    apply congrArg Even
    apply congrArg Finset.card
    ext i
    simp only [@Finset.mem_inter]
  have hok : ok' = OU02.ok := by
    funext U
    simp only [ok',OU02.ok,hlaws]
    apply propext
    refine forall_congr' fun W => imp_congr_right fun _ => ?_
    apply iff_of_eq
    apply congrArg Even
    apply congrArg Finset.card
    ext i
    simp only [@Finset.mem_inter]
  have hquads : quads' = OU02.quads := by
    funext M
    ext F
    simp only [quads', OU02.quads, @Finset.mem_filter,hlin]
    rfl
  have hf : free' = OU02.free := by
    funext M
    dsimp only [free',OU02.free]
    rw [hquads]
  have hfull : full' = OU02.full := by
    funext M
    dsimp only [full',OU02.full]
    rw [hlin]
    rfl
  have hd : double' = OU02.double := by
    funext M
    dsimp only [double',OU02.double]
    rw [hfull]
    congr! 16
  have hM : M' = OU02.M₀ := by
    unfold M' OU02.M₀
    rw [hB]
    congr! 5
    ext U
    simp only [H',OU02.H₀,@Finset.mem_insert,@Finset.mem_singleton,Finset.ext_iff]
  have hfix : fixes' = OU02.fixes := by
    ext C
    unfold fixes' OU02.fixes
    rw [@Finset.mem_filter,@Finset.mem_filter]
    dsimp only [small',OU02.small]
    rw [hB,hok,hM,hf,hd]
    congr! 22
  have er : M' = PairErasure.M := hM.trans OU02.original
  have eo : lin' = PairErasure.obs := hlin
  let _decEq : DecidableEq (Finset ℕ) := fun a b => Classical.propDecidable (a = b)
  have hu (H : Finset (Finset ℕ)) : inj pos (M' ∪ H) ↔ OW02.unique H := by
    simp only [inj,pos,eqD,same,eo,er,OW02.unique,PairErasure.Pos,D',PairErasure.D,
      @Finset.mem_union]
  have hs (H : Finset (Finset ℕ)) : free' (M' ∪ H) ↔ OW02.safe H := by
    unfold OW02.safe
    rw [hf]
    apply iff_of_eq
    apply congrArg OU02.free
    ext U
    simp only [@Finset.mem_union,er]
  have hw : win = OZ01.wins := by
    ext P
    simp only [win,OZ01.wins,OW02.both,OW02.sols,@Finset.mem_filter,hfix,hu,hs]
    tauto
  have eH : H' = OU02.H₀ := by
    ext U
    simp only [H',OU02.H₀,@Finset.mem_insert,@Finset.mem_singleton,Finset.ext_iff]
  have rorig {i : ℕ} (hi : i ∈ PairErasure.core) :
      row' (PairErasure.label i) = PairErasure.row i := by
    rw [hrow]
    exact (PairErasure.same_row hi).symm
  have e1 : row' 1 = PairErasure.row 1 := rorig (i := 1) (by decide)
  have e11 : row' 11 = PairErasure.row 11 := rorig (i := 11) (by decide)
  have e122 : row' 122 = PairErasure.row 117 := rorig (i := 117) (by decide)
  have e145 : row' 145 = PairErasure.row 140 := rorig (i := 140) (by decide)
  have e165 : row' 165 = PairErasure.row 160 := rorig (i := 160) (by decide)
  have eX : X = OZ01.leftRows := by
    refine Eq.trans ?_ OZ01.names.1
    ext U
    simp only [X,@Finset.mem_union,@Finset.mem_insert,@Finset.mem_singleton,
      @Finset.mem_filter,e1,e122,eH]
  have eY : Y = OZ01.rightRows := by
    refine Eq.trans ?_ OZ01.names.2
    ext U
    simp only [Y,@Finset.mem_insert,@Finset.mem_singleton,e11,e145]
  have es : star = OZ01.stars := by
    refine Eq.trans ?_ OZ01.star_table.1
    ext U
    simp only [star,inside,@Finset.mem_filter,hfix,OV03.fix_eq,e165]
  refine ⟨?_,?_,?_,?_⟩
  · rw [es]
    ext U
    simp only [OZ01.stars,@Finset.mem_insert,@Finset.mem_singleton,Finset.ext_iff]
  · refine Eq.trans (congrArg Finset.card ?_) OZ01.star_table.2
    ext U
    simp only [@Finset.mem_filter,hfix,OV03.fix_eq]
  · rw [hw,es,OZ01.winners_exact]
    exact OZ01.key_table.1
  · intro P hp
    rw [hw] at hp
    constructor
    · rw [hquads]
      refine Eq.trans ?_ ((OZ01.all_four hp).trans ?_)
      · apply congrArg OU02.quads
        ext U
        simp only [@Finset.mem_union,er]
      · ext F
        simp only [OZ01.blocks,@Finset.mem_image,@Finset.mem_product,eX,eY]
        congr! 8
    · intro U hU V hV
      rw [eX] at hU
      rw [eY] at hV
      rw [hfull]
      exact (show OU02.full ((M'.erase U).erase V) from by
        unfold OU02.full
        have hset : ∀ d : ℕ → ℝ, (∀ C ∈ (M'.erase U).erase V, OU02.lin C d = 0) →
            ∀ x ∈ PairErasure.D, d x = 0 := by
          intro d hd
          apply OZ01.all_rank U hU V hV d
          intro C hC
          apply hd C
          simp only [@Finset.mem_erase,er] at hC ⊢
          exact hC
        exact hset)
