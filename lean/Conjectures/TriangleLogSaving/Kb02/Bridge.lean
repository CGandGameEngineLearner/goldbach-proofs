import Conjectures.TriangleLogSaving.Kb02.Cuts
import Conjectures.TriangleLogSaving.Kb02.Bits

/- Four-point completion of C. The sixth-point pair 76,85 from the earlier
JD05 construction has been removed, so that every test uses the new row.
The input's index 175 is outside range 175. -/
namespace Extra
open Finset
open JRSeven (D q)
noncomputable section
def baseRow (i : ℕ) :=
  if i = 28 then ({42, 60, 81} : Finset ℕ) else
  if i = 29 then ({2, 25, 63} : Finset ℕ) else
  if i = 30 then ({3, 28, 64} : Finset ℕ) else
  if i = 31 then ({7, 30, 69} : Finset ℕ) else
  if i = 33 then ({9, 32, 73} : Finset ℕ) else
  if i = 35 then ({8, 51, 77} : Finset ℕ) else
  if i = 52 then ({40, 49, 108} : Finset ℕ) else
  if i = 75 then ({31, 48, 140} : Finset ℕ) else
  if i = 78 then ({0, 23, 150} : Finset ℕ) else
  if i = 175 then ({76, 85, 88, 91, 105, 109} : Finset ℕ) else
  JRSeven.row i

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma exceptional : ∀ i : Fin 175, JRSeven.ok.testBit i.val = false →
    baseRow i.val = R i.val := by decide +kernel

lemma baseRowEq (i : ℕ) (h : i ∈ JRSeven.I) : baseRow i = R i := by
  by_cases t : JRSeven.ok.testBit i = true
  · have hi : i < 175 := mem_range.mp h
    have one : ∀ j : Fin 175, JRSeven.ok.testBit j.val = true →
        j.val ≠ 28 ∧ j.val ≠ 29 ∧ j.val ≠ 30 ∧ j.val ≠ 31 ∧ j.val ≠ 33 ∧ j.val ≠ 35 ∧
        j.val ≠ 52 ∧ j.val ≠ 75 ∧ j.val ≠ 78 := by decide +kernel
    obtain ⟨a,b,c,d,e,f,g,k,l⟩ := one ⟨i,hi⟩ t
    have m : i ≠ 175 := Nat.ne_of_lt hi
    rw [old_eq h t]
    simp only [baseRow, a,b,c,d,e,f,g,k,l,m, ↓reduceIte]
  · exact exceptional ⟨_,mem_range.mp h⟩ (Bool.eq_false_iff.mpr t)

lemma initialImage : JRSeven.I.image baseRow = JRSeven.I.image R :=
  image_congr (fun i h => baseRowEq i h)

lemma unionEq : insert (R 175) (JRSeven.I.image baseRow) = I.image R := by
  have w : I = insert 175 JRSeven.I := range_add_one
  rw [initialImage,w,image_insert]

set_option maxHeartbeats 12000000 in
lemma uniqueRows : ((List.range 176).map rb).Nodup := by decide +kernel

lemma injR : Set.InjOn R (↑I : Set ℕ) := by
  intro i hi j hj e
  apply List.inj_on_of_nodup_map uniqueRows (List.mem_range.mpr (mem_range.mp hi))
    (List.mem_range.mpr (mem_range.mp hj))
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [bit hi, bit hj,e]

lemma freshRow : R 175 ∉ JRSeven.I.image baseRow := by
  rw [initialImage]
  intro a
  obtain ⟨i,hi,e⟩ := mem_image.mp a
  have u : i < 175 := mem_range.mp hi
  exact (Nat.ne_of_lt u) (injR (mem_range.mpr (Nat.lt_succ_of_lt u)) (by decide) e)

lemma last : R 175 = {88,91,105,109} := by
  rw [← tab (by decide : 175 ∈ I)]
  decide +kernel

lemma permutation : (fun x : ℕ => (JRSeven.permute / 2^(15*x)) % 32768) = q := by
  funext x
  simp only [JRSeven.q,Nat.shiftRight_eq_div_pow]

def Recovery := ∀ ⦃e : ℕ⦄ ⦃m d : ℕ → ℝ⦄, e ∈ I → Scene e m d → ∀ x ∈ D, d x = 0

lemma recoveryOn (recov : Recovery) :
    ∀ E ∈ I.image R, ∀ w v : ℕ → ℝ,
    ((∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (live w).card) →
    ((∀ x ∈ D, 0 ≤ v x) ∧ 3 ≤ (live v).card) →
    (∀ U ∈ (I.image R).erase E,
       (∑ x ∈ D, if x ∈ U then -w x else w x)^2 =
       (∑ x ∈ D, if x ∈ U then -v x else v x)^2) → ∀ i ∈ D, w i = v i := by
  intro E hE w v hw hv hsq
  obtain ⟨e,he,rfl⟩ := mem_image.mp hE
  have h : ∀ i ∈ I, i ≠ e → score w i ^ 2 = score v i ^ 2 := by
    intro i hi ne
    rw [← readout, ← readout]
    exact hsq (R i) (mem_erase.mpr ⟨fun u => ne (injR hi he u),mem_image_of_mem R hi⟩)
  have hm := make_scene hw.1 hv.1 hw.2 h
  exact fun i hi => sub_eq_zero.mp (recov he hm i hi)

end
end Extra
open Extra
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem Extra.reduceKB (recov : Extra.Recovery) : (open scoped Classical in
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
  if i = 175 then ({76, 85, 88, 91, 105, 109} : Finset ℕ) else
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
let allowed := fun U : Finset ℕ => U ⊆ D ∧ U.Nonempty ∧ 2*U.card < 171 ∧
  ∃ V ∈ (Finset.range 169).powerset, cut V = U.image f ∨ cut V = Q \ U.image f
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
∃ U : Finset ℕ, allowed U ∧ U ∉ C ∧ U.card ≤ 5 ∧ robust D (insert U C)) := by
  classical
  simp only [ite_not]
  refine ⟨Extra.R 175, ⟨Extra.inside _, ?_, ?_, Extra.V 175, Finset.mem_powerset.mpr (Extra.allowed _), ?_⟩,
    Extra.freshRow, ?_, ?_⟩
  · rw [Extra.last]; decide
  · rw [Extra.last]; decide
  · have a := Extra.transfer 175 (by decide)
    rw [← Extra.permutation] at a
    exact a
  · rw [Extra.last]; decide
  · have h := Extra.recoveryOn recov
    rw [← Extra.unionEq] at h
    exact h
