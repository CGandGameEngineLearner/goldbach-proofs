import Mathlib
import Conjectures.TriangleLogSaving.Nc02.Orbits
import Conjectures.TriangleLogSaving.Nc02.Cover

namespace MenuChoice
open Finset ColumnBans
open ProjectionRows (six nine eye)
open SingletonCuts (Z)
open JRSeven (D)
open scoped Classical

set_option maxRecDepth 8192 in
theorem sufficient {S} (hs : S ⊆ D) (ha : Meets S six) (hb : Meets S nine) : Wins S := by
  intro e he w v hw hv a u
  by_contra ns
  have hn : LiftFrame.Distinct (w-v) := fun h => ns (fun x hx => sub_eq_zero.mp (h x hx))
  have h := LiftFrame.measurements he hw.1 hv.1 hw.2 a
  have kill (x) (hx : x ∈ S) : eye x (w-v) = 0 := by
    have eq := u x hx
    rw [OnePoint.read,OnePoint.read,ProjectionRows.read_single (hs hx),ProjectionRows.read_single (hs hx)] at eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with same|op
    · simp only [ProjectionRows.eye,Pi.sub_apply,sum_sub_distrib] at same ⊢
      linarith
    exfalso
    apply LiftFrame.radial h hn (LiftFrame.usable h hn).1 (hs hx)
    simp only [ProjectionRows.eye,Extra.Half,Pi.add_apply,sum_add_distrib,sum_singleton] at op ⊢
    linarith
  rcases MenuRank.orbits h hn with ax|ax
  · obtain ⟨x,s,m⟩ := ha
    exact ax x m (kill x s)
  obtain ⟨x,s,m⟩ := hb
  exact ax x m (kill x s)

/-- An exact characterization of arbitrary menus of obtainable singleton tests. -/
theorem classification {S} (hs : S ⊆ Z) : Wins S ↔ Meets S six ∧ Meets S nine :=
  ⟨necessary hs,fun h => sufficient (fun _ hx => (mem_filter.mp (hs hx)).1) h.1 h.2⟩

set_option maxRecDepth 8192 in
theorem upper : Stock reserve := by
  obtain ⟨h,_,g⟩ := choices
  refine ⟨h,?_⟩
  intro j hj
  obtain ⟨x,hx,tx,ax,y,hy,ty,ay⟩ := g j hj
  have sub : ({x,y} : Finset ℕ) ⊆ reserve := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨hx,hy⟩
  refine ⟨{x,y},mem_powerset.mpr sub,?_,?_,
    sufficient (sub.trans h) ⟨x,by simp,tx⟩ ⟨y,by simp,ty⟩⟩
  · by_cases e : x = y <;> simp [e]
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact good_ok ax
  exact good_ok ay

end MenuChoice

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Nc02 : (open scoped Classical in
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
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let permute : ℕ := 3686971445213100271328382669024180343273744491036150715614693374862655643492191974580678704944878495034267280746136930036367726046600311789135058517613437531434234860173294905845731306606956055350396168186365259328947616933318904785604771080516863276897326862553254472786160015538408324811893588973574889695362994677185442671128672033919763708735999146578278328525479192003023703692341715670664021852562303988656563749423938439297537026680045557731316849895032208510199286809770522707164819579473092104106649722920152153568526277838049754558747400345635690759681604642375726352881664192174052949933801157017155766715056825252556719178175568640544622252968702021995141035636665897455397286268787952401137660811670373123324097930250485510710830475443304323985086089334341905
let f := fun x : ℕ => (permute / 2^(15*x)) % 32768
let avail := fun (j x : ℕ) =>
  ∃ V ∈ ((Finset.range 169).erase j).powerset, cut V = {f x} ∨ cut V = Q \ {f x}
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let same := fun w v : ℕ → ℝ => ∀ i ∈ D, w i = v i
let agree := fun (e : ℕ) (w v : ℕ → ℝ) => ∀ i ∈ I.erase e, sq D (b i) w = sq D (b i) v
let J : Finset ℕ := {79,110,113,120,141,159}
let works := fun k : ℕ => ∃ T ∈ D.powerset, T.card ≤ k ∧
  ∀ j ∈ J, ∃ S ∈ T.powerset, S.card ≤ 2 ∧ (∀ x ∈ S, avail j x) ∧
    ∀ e ∈ I, ∀ w v : ℕ → ℝ, good D w → good D v → agree e w v →
      (∀ x ∈ S, sq D {x} w = sq D {x} v) → same w v
works 4 ∧ ¬ works 3) := by
  classical
  intro D tape row b I rows nonres bit Q cut permute f avail good sq same agree J works
  have hb (i) (hi : i ∈ I) : b i = Extra.R i := by
    have h : i < 175 := Finset.mem_range.mp hi
    rw [← PrefixRank.match_row hi,PrefixRank.patched,ite_eq_right h.ne]
    rfl
  have bridge (e w v) : agree e w v ↔ LiftFrame.Agree e w v := by
    constructor
    · intro a i hi ne
      rw [← hb i hi]
      exact a i (Finset.mem_erase.mpr ⟨ne,hi⟩)
    intro a i hi
    obtain ⟨ne,hi⟩ := Finset.mem_erase.mp hi
    rw [hb i hi]
    exact a i hi ne
  constructor
  · obtain ⟨sub,bound,_⟩ := MenuChoice.choices
    refine ⟨MenuChoice.reserve,Finset.mem_powerset.mpr sub,bound,?_⟩
    intro j hj
    obtain ⟨S,hS,k,p,u⟩ := MenuChoice.upper.2 j hj
    exact ⟨S,hS,k,p,fun e he w v hw hv a => u e he w v hw hv ((bridge e w v).mp a)⟩
  rintro ⟨T,ht,sz,l⟩
  have stock : MenuChoice.Stock T := by
    refine ⟨Finset.mem_powerset.mp ht,?_⟩
    intro j hj
    obtain ⟨S,hS,k,p,u⟩ := l j hj
    exact ⟨S,hS,k,p,fun e he w v hw hv a => u e he w v hw hv ((bridge e w v).mpr a)⟩
  exact (by decide : ¬ (4:ℕ) ≤ 3) ((MenuChoice.minimal stock).trans sz)
