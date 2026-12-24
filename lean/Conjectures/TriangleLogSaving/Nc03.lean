import Mathlib
import Conjectures.TriangleLogSaving.Nc03.Nc03Lower
import Conjectures.TriangleLogSaving.Nc03.Nc03Upper

theorem Conjectures.TriangleLogSaving.Nc03 : (open scoped Classical in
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
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let same := fun w v : ℕ → ℝ => ∀ i ∈ D, w i = v i
let agree := fun (e : ℕ) (w v : ℕ → ℝ) => ∀ i ∈ I.erase e, sq D (b i) w = sq D (b i) v
let pos := fun w : ℕ → ℝ => ∀ i ∈ D, 0 < w i
let works := fun (e : ℕ) (V : Finset ℕ) =>
  let U := D.filter fun x => f x ∈ cut V
  ∀ w v : ℕ → ℝ, pos w → pos v → agree e w v →
    sq D U w = sq D U v → same w v
let masks := (Finset.range 169).powerset.filter fun V => 1 ≤ V.card ∧ V.card ≤ 3
(masks.filter fun V => ∀ e ∈ I, works e V) = {{17,43,148},{76,120,121}}) := by
  intro D tape row b I rows nonres bit Q cut permute f sq same agree pos works masks
  ext V
  simp only [Finset.mem_filter, masks, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
  have hf : f = NC03Core.fVal := by
    funext x
    change (permute / 2 ^ (15 * x)) % 32768 = (NC03Core.permVal >>> (15 * x)) &&& 32767
    rw [show permute = NC03Core.permVal from rfl, Nat.shiftRight_eq_div_pow]
    change (NC03Core.permVal / 2 ^ (15 * x)) % 2 ^ 15 = (NC03Core.permVal / 2 ^ (15 * x)) &&& (2 ^ 15 - 1)
    exact (Nat.and_two_pow_sub_one_eq_mod _ 15).symm
  have hsq : ∀ (U : Finset ℕ) (w : ℕ → ℝ), sq D U w = NC03Bridge.sc0 w U ^ 2 := fun _ _ => rfl
  have hb : b = NC03Bridge.b0 := rfl
  have hQ : Q = NC03Bridge.Q0 := by
    ext q
    simp only [Q, NC03Bridge.Q0, rows, NC03Bridge.rowsQ, Finset.mem_filter, Finset.mem_range]
  have hbit : bit = NC03Bridge.bit0 := by
    funext q j; unfold bit NC03Bridge.bit0 nonres NC03Bridge.nonres0
    by_cases h : ¬∃ x < q, x * x % q = Nat.nth Nat.Prime j % q <;> simp [h]
  have hcut : cut = NC03Bridge.cut0 := by
    funext V; ext q
    simp only [cut, NC03Bridge.cut0, Finset.mem_filter, hQ, hbit]
  have hD : D = NC03Bridge.D0 := rfl
  have hI : I = NC03Bridge.I0 := rfl
  constructor
  · rintro ⟨⟨hVsub, hVlo, hVhi⟩, hw⟩
    by_cases hA : V = ({17, 43, 148} : Finset ℕ)
    · exact Or.inl hA
    by_cases hB : V = ({76, 120, 121} : Finset ℕ)
    · exact Or.inr hB
    exfalso
    have hw174 : ∀ w v : ℕ → ℝ, (∀ i ∈ NC03Bridge.D0, 0 < w i) → (∀ i ∈ NC03Bridge.D0, 0 < v i) →
        (∀ i ∈ NC03Bridge.I0.erase 174, NC03Bridge.sc0 w (NC03Bridge.b0 i) ^ 2 = NC03Bridge.sc0 v (NC03Bridge.b0 i) ^ 2) →
        NC03Bridge.sc0 w (NC03Bridge.D0.filter fun x => NC03Core.fVal x ∈ NC03Bridge.cut0 V) ^ 2 =
          NC03Bridge.sc0 v (NC03Bridge.D0.filter fun x => NC03Core.fVal x ∈ NC03Bridge.cut0 V) ^ 2 →
        ∀ i ∈ NC03Bridge.D0, w i = v i := by
      have h174 := hw 174 (Finset.mem_range.mpr (by norm_num))
      simpa only [works, agree, pos, same, sq, NC03Bridge.sc0, hb, hcut, hf, hD, hI] using h174
    let L := V.sort (· ≤ ·)
    have hLlen : L.length = V.card := Finset.length_sort _
    have hLpw : L.Pairwise (· < ·) := by
      have h1 := Finset.pairwise_sort V (· ≤ ·)
      have h2 := Finset.sort_nodup V (· ≤ ·)
      exact List.pairwise_iff_getElem.mpr fun a b ha hb hab =>
        lt_of_le_of_ne ((List.pairwise_iff_getElem.mp h1) a b ha hb hab)
          (fun he => absurd he ((List.pairwise_iff_getElem.mp h2) a b ha hb hab))
    have hLmem : ∀ x, x ∈ L ↔ x ∈ V := fun x => Finset.mem_sort _
    match hL : L with
    | [] => simp at hLlen; omega
    | [a] =>
      have ha : a < 169 := Finset.mem_range.mp (hVsub ((hLmem a).mp (by simp)))
      have hVe : V = {a} := by ext z; rw [← hLmem]; simp
      exact NC03Bridge.nc03_lower_not_works_single a ha (by simpa [hVe] using hw174)
    | [a, c] =>
      have ha : a < 169 := Finset.mem_range.mp (hVsub ((hLmem a).mp (by simp)))
      have hc : c < 169 := Finset.mem_range.mp (hVsub ((hLmem c).mp (by simp)))
      have hac : a < c := (List.pairwise_cons.mp hLpw).1 c (by simp)
      have hVe : V = {a, c} := by ext z; rw [← hLmem]; simp
      exact NC03Bridge.nc03_lower_not_works_pair a c ha hc hac (by simpa [hVe] using hw174)
    | [a, c, d] =>
      have ha : a < 169 := Finset.mem_range.mp (hVsub ((hLmem a).mp (by simp)))
      have hc : c < 169 := Finset.mem_range.mp (hVsub ((hLmem c).mp (by simp)))
      have hd : d < 169 := Finset.mem_range.mp (hVsub ((hLmem d).mp (by simp)))
      have hac : a < c := (List.pairwise_cons.mp hLpw).1 c (by simp)
      have hcd : c < d := (List.pairwise_cons.mp (List.pairwise_cons.mp hLpw).2).1 d (by simp)
      have hVe : V = {a, c, d} := by ext z; rw [← hLmem]; simp
      have hneA : ¬ (a = 17 ∧ c = 43 ∧ d = 148) := by rintro ⟨rfl, rfl, rfl⟩; exact hA hVe
      have hneB : ¬ (a = 76 ∧ c = 120 ∧ d = 121) := by rintro ⟨rfl, rfl, rfl⟩; exact hB hVe
      exact NC03Bridge.nc03_lower_not_works_triple a c d ha hc hd hac hcd hneA hneB (by simpa [hVe] using hw174)
    | _ :: _ :: _ :: _ :: _ =>
      have : 4 ≤ V.card := by rw [← hLlen]; simp
      omega
  · rintro (rfl | rfl)
    · refine ⟨⟨?_, by decide, by decide⟩, fun e heI => ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by norm_num)
      · simpa only [works, agree, pos, same, sq, NC03Bridge.sc0, hb, hcut, hf, hD, hI] using NC03Bridge.works_A e heI
    · refine ⟨⟨?_, by decide, by decide⟩, fun e heI => ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by norm_num)
      · simpa only [works, agree, pos, same, sq, NC03Bridge.sc0, hb, hcut, hf, hD, hI] using NC03Bridge.works_B e heI
