import Conjectures.TriangleLogSaving.Jg07

/- The dual mask theorem and the parity obstruction come from RG02,
   which uses JG11.Decoder. Count the bits of the two masks one byte
   at a time. Each nibble of the constant below contains the weight of
   the byte at the corresponding index. -/
namespace KLOW
open Finset JG11

def weight (n w : ℕ) := ((range n).filter (fun i => w.testBit i)).card

def byte (x : ℕ) := ((0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 : ℕ) >>> (4*x)) % 16

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma byteOK : ∀ x ∈ range 256, byte x = weight 8 x := by decide +kernel

def count : ℕ → ℕ → ℕ
  | 0, w => if w.testBit 0 then 1 else 0
  | n+1, w => byte (w % 256) + count n (w >>> 8)

lemma byte_eq (w : ℕ) : byte (w % 256) = weight 8 w := by
  rw [byteOK _ (mem_range.mpr (Nat.mod_lt _ (by decide)))]
  unfold weight
  congr 1
  apply filter_congr
  intro i hi
  change ((w % 2^8).testBit i = true) ↔ _
  rw [Nat.testBit_mod_two_pow]
  simp [mem_range.mp hi]

lemma split (n w : ℕ) : weight (8+n) w = weight 8 w + weight n (w >>> 8) := by
  have h (k a : ℕ) : weight k a = ∑ i ∈ range k, if a.testBit i then (1:ℕ) else 0 := by
    simp [weight,sum_boole]
  rw [h,h,h,sum_range_add]
  simp only [Nat.testBit_shiftRight,Nat.add_comm 8]

lemma countOK (n w : ℕ) : count n w = weight (8*n+1) w := by
  induction n generalizing w with
  | zero =>
    cases h : w.testBit 0 <;> simp [count,weight,range_one,filter_singleton,h]
  | succ n ih =>
    rw [show 8*(n+1)+1 = 8+(8*n+1) by omega, split, count, byte_eq, ih]

def expensive (x y : ℕ) :=
  let a := tag x ^^^ tag y
  59 ≤ count 21 a ∧ 59 ≤ count 21 (a ^^^ ker)
instance (x y : ℕ) : Decidable (expensive x y) := by unfold expensive; infer_instance

def checkRow (x : ℕ) := ∀ y ∈ range x, RGTwo.code y = RGTwo.code x → expensive y x
instance (x : ℕ) : Decidable (checkRow x) := by unfold checkRow; infer_instance

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 8192 in
private lemma batch0 : ∀ x ∈ range 88, 0 ≤ x → checkRow x := by decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 8192 in
private lemma batch1 : ∀ x ∈ range 123, 88 ≤ x → checkRow x := by decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 8192 in
private lemma batch2 : ∀ x ∈ range 149, 123 ≤ x → checkRow x := by decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 8192 in
private lemma batch3 : ∀ x ∈ range 171, 149 ≤ x → checkRow x := by decide +kernel

lemma prices {x y : ℕ} (hy : y ∈ JR11Code.D) (lt : x < y) (he : RGTwo.code x = RGTwo.code y) :
    59 ≤ (JG11.decode (tag x ^^^ tag y)).card ∧
    59 ≤ (JG11.decode ((tag x ^^^ tag y) ^^^ ker)).card := by
  have byRow : checkRow y := by
    by_cases a : y < 88
    · exact batch0 _ (mem_range.mpr a) (Nat.zero_le _)
    by_cases b : y < 123
    · exact batch1 _ (mem_range.mpr b) (Nat.le_of_not_lt a)
    by_cases c : y < 149
    · exact batch2 _ (mem_range.mpr c) (Nat.le_of_not_lt b)
    exact batch3 _ hy (Nat.le_of_not_lt c)
  have h := byRow x (mem_range.mpr lt) he
  unfold expensive at h
  simp only [countOK] at h
  exact h

end KLOW

/- The lower bound holds even for pairs overlapping the three marked
   points or already present in the family. We work in the increasing
   prime order used by JR11, then transport along JG07's permutation. -/
namespace KLOW
open Finset JR11Code PhaseRows

private lemma stripe {x : ℕ} (hx : x ∈ D) (i : ℕ) :
    q x ∈ RGTwo.stripe i ↔ (RGTwo.code x).testBit i = true := by
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    obtain ⟨hy,ht⟩ := mem_filter.mp hy
    rwa [← distinct hy hx e]
  exact fun h => mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩

private lemma alone {p t : ℕ} {S : Finset ℕ} (h : p ∈ S) (n : t ∉ S) :
    S ∩ {p,t} = {p} := by
  ext z
  rw [mem_inter,mem_insert,mem_singleton,mem_singleton]
  exact ⟨fun a => a.2.resolve_right (fun e => n (e ▸ a.1)),
    fun e => ⟨e.symm ▸ h,Or.inl e⟩⟩

private lemma ordered {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (lt : x < y)
    {V : Finset ℕ} (hs : V ⊆ range 169)
    (h : cut V = {q x,q y} ∨ cut V = rowset \ {q x,q y}) : 59 ≤ V.card := by
  have he : RGTwo.code x = RGTwo.code y := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hz := RGTwo.nullCut hs h i
    rw [Bool.eq_iff_iff, ← stripe hx, ← stripe hy]
    constructor
    · intro a
      by_contra b
      rw [alone a b,card_singleton,Nat.cast_one] at hz
      exact one_ne_zero hz
    · intro a
      by_contra b
      rw [pair_comm,alone a b,card_singleton,Nat.cast_one] at hz
      exact one_ne_zero hz
  have hcost := prices hy lt he
  rcases RGTwo.twoCosts hx hy lt.ne hs h with rfl | rfl
  · exact hcost.1
  · exact hcost.2

lemma anyPair {U V : Finset ℕ} (hu : U ∈ JRSeven.D.powersetCard 2)
    (hs : V ⊆ range 169)
    (h : cut V = U.image JRSeven.q ∨ cut V = rowset \ U.image JRSeven.q) :
    59 ≤ V.card := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hu
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp sz
  have ha := sub (mem_insert_self a {b})
  have hb := sub (mem_insert_of_mem (mem_singleton_self b))
  have toRow (i) (hi : i ∈ JRSeven.D) : ∃ x ∈ D, q x = JRSeven.q i :=
    mem_image.mp (imageQ.symm ▸ (JRSeven.points i hi).2)
  obtain ⟨x,hx,hxa⟩ := toRow a ha
  obtain ⟨y,hy,hyb⟩ := toRow b hb
  have n : x ≠ y := fun e => ne (JRSeven.separated a ha b hb
    (hxa.symm.trans ((congrArg q e).trans hyb)))
  rw [image_insert,image_singleton,← hxa,← hyb] at h
  rcases lt_or_gt_of_ne n with lt|gt
  · exact ordered hx hy lt hs h
  rw [pair_comm] at h
  exact ordered hy hx gt hs h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
lemma lower : (open scoped Classical in
let D := Finset.range 171
let tape : ℕ := 44828133989530488373263082299836426084311983731031720275328120302016306649887866777064797597114316820747537550718859974748651730371454182424207614336774313020739855768786701788042274285836511586249677956376761496480060089294351973462150824699349763210653111723466436092959943511108255679061022551358114317859170307996577861333750629210046290692591432987926870701447697380811336519077246601056929021531724319467166391936302803717269921935057762170165026215325762561145272574695332644195857479593241363093247507621644765769039545557802380721683805234597234039131129095648503627302729232474889356612310787196624037070443177108119770908294007561420873114902211618181891681068794951341668512469342516562939243215973569273528518728430362225865036876555473953115478047423822162674514496420028030862025787778299054804416208262304726861844074259297984219520263925888306915494207442645775711424153701234038446937798594497877781556085572340350760892699694938635930432537284344543211031301570975885567929675517231309286934934390924007144684105444363657685503082820887700544988426310807581674169723132806043992972910539236568024472651134552850884209341653740586582047433974221363063763875847814845473740691062262759191614658907870086103571250642941790162862518893603804989739795875702389367766275062457878414869504118152704149646440608715851557268969095214491016935080761491705759049135823252847311666960084879096292191649468695193918569376268250310370390368379975488006813584996365933822695625762831250855074244176495443809388583210017664099353784900714571585226838187532916729544610465003033042296124029289335042181777027903612933167533852152142737786944017469168649524933930882116974639605692397848239749525615058735551955573581252277587014592242888114026459915893169721502494891351877686572266472881969251455626696386716190836547569749423087267151550471806861196196348130070895047479666732313809581074261188526632594929799047401486841308872038373459394898453917307162102371340434362328338789324106251891376198132367360910714145123028589385371866515536734893771223003247534709439408983061160675123431922714873340859555393261279487847238375344977805249864331238927401843707184532476898648795857350079951691293399818635091085555313585278057127754914931803196992423507573591436125319985257948920317553095817061424184443028654646546223881949153723972656675122408686316575895224461038672191582977604849802991671193577781971118541134844958040063807128934934621182370978308105806132347649
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let b := fun i : ℕ =>
  if i = 28 then ({42, 60, 81} : Finset ℕ) else
  if i = 29 then ({2, 25, 63} : Finset ℕ) else
  if i = 30 then ({3, 28, 64} : Finset ℕ) else
  if i = 31 then ({7, 30, 69} : Finset ℕ) else
  if i = 33 then ({9, 32, 73} : Finset ℕ) else
  if i = 35 then ({8, 51, 77} : Finset ℕ) else
  if i = 52 then ({40, 49, 108} : Finset ℕ) else
  if i = 75 then ({31, 48, 140} : Finset ℕ) else
  if i = 78 then ({0, 23, 150} : Finset ℕ) else
  row i
let I := Finset.range 175
let C := I.image b
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let permute : ℕ := 3686971445213100271328382669024180343273744491036150715614693374862655643492191974580678704944878495034267280746136930036367726046600311789135058517613437531434234860173294905845731306606956055350396168186365259328947616933318904785604771080516863276897326862553254472786160015538408324811893588973574889695362994677185442671128672033919763708735999146578278328525479192003023703692341715670664021852562303988656563749423938439297537026680045557731316849895032208510199286809770522707164819579473092104106649722920152153568526277838049754558747400345635690759681604642375726352881664192174052949933801157017155766715056825252556719178175568640544622252968702021995141035636665897455397286268787952401137660811670373123324097930250485510710830475443304323985086089334341905
let f := fun x : ℕ => (permute / 2^(15*x)) % 32768
∀ U ∈ D.powersetCard 2, U ∉ C → Disjoint U ({13,95,154} : Finset ℕ) →
  ∀ V ∈ (Finset.range 169).powerset, (cut V = U.image f ∨ cut V = Q \ U.image f) →
  59 ≤ V.card) := by
  classical
  simp only [ite_not, ← Nat.shiftRight_eq_div_pow]
  intro U hU _ _ V hV h
  exact anyPair hU (mem_powerset.mp hV) h

end KLOW
