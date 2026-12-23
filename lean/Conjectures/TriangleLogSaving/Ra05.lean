import Mathlib
import Conjectures.TriangleLogSaving.Rg01
import Conjectures.TriangleLogSaving.Rg02
import Conjectures.TriangleLogSaving.Ra05.Bridge

theorem Conjectures.TriangleLogSaving.Ra05 : (open scoped Classical in
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 49015477768323113037693431032479005366124546488577395532876866348182464089039892595634842680280456982072754497318181909695750610079724134915354948163829532967745915050510842869726299290518533365589265300354211524454307310412393239900248180570514643611325489151810015883347030248500034381248294938729835242182588619059866131673238148097360387487502582612979532269689901445553443169542043022117901614751132132493125466845788887399511230601498184568777859750881213485856592474608501633625485228719414083440115436977579640326321494625918691237169599324710576970910273521141340719057952938950464220245381880281372963860378160127726537233278582462540746316742927158572723518895096552697698984448066712353835570223812906106062401658168667651565629802856289892297391463259252623660759903182556905994707792936486988670832773634536161387453685001641152430103220422584823323835646471361720555687579504353550339075486133416757658620240375444484998672181844816852006535340410213566680241949239509245611734664268804348213037404343543608399288780454690908191090478877558691537310894578288322389629697322243650589806613317417973143064925650735492051539679600300794962469745327021774626811428159978185390114648459989788486820435941566497625308872478569682427091985066199677960102444587830029526078755607871530787912864607162261788417906511078240990695986085596530032454461470994939990341044326548568896570608142867752363420406829903970240591044075051346174843115465880682404773750068125368960442384644740859679148278712220428463100108288505912877638696183018802098807696087702665099015325252587936763943299265989261828902417865471654713757508097605319340369557186426926340798012753801217482442877619322060201653753693832117947791150334842098355765649714171829024854305798083270641584542310395878760834410419945150637587394844646880894047082852649309727143174382492571785119220380713959502828353128239718735327009650928234998024649936136929244103171122988291859233181782788264192205528232027057343713599704862892659284270616566606125773745061690379077536847411315944883050841975432960169159053083159265780186872858672333772838893116820206622452277340912123097444027017050301849502579282981455506842345988563828517157844327641633394527283868732259092863458705405299932015267924257618168771517283272238507048051425968028986654822073627321269687984833499359813993254954245647387169886618913776851544176151971009382634108601265498827568863319676399621559986596268710162343725661022325307084552
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let bij := fun f : ℕ → ℕ => D.image f = Q ∧ Set.InjOn f (↑D : Set ℕ)
let matchRow := fun (f : ℕ → ℕ) (i : ℕ) (V : Finset ℕ) =>
  cut V = (row i).image f ∨ cut V = Q \ (row i).image f
let masks := (Finset.range 169).powerset
let valid := fun (f : ℕ → ℕ) (m : ℕ → Finset ℕ) => bij f ∧
  (∀ i ∈ I, m i ∈ masks ∧ matchRow f i (m i)) ∧ (I.image m).card = 175
let fn := fun (a : Fin 171 → Fin 16814) (x : ℕ) =>
  if h : x < 171 then (a ⟨x,h⟩).val else 0
let pop := (Finset.univ : Finset (Fin 171 → Fin 16814)).filter fun a => ∃ m, valid (fn a) m
let pairs := I.filter fun i => (row i).card = 2
let short := fun a i => ∃ V ∈ masks, matchRow (fn a) i V ∧ V.card ≤ 80
let pairOK := pop.filter fun a => ∀ i ∈ pairs, short a i
let close := pop.filter fun a => ∃ b ∈ pairOK,
  (D.filter fun x => fn a x ≠ fn b x).card ≤ 18
0 < pairOK.card ∧ 1000 * close.card ≤ pop.card) := by
  classical
  extract_lets D I tape row rows nonres bit Q cut bij matchRow masks valid fn pop pairs short pairOK close
  have htape : tape = JG11.tape := rfl
  have hQ : Q = PhaseRows.rowset := by
    ext q; simp only [Q, rows, PhaseRows.rowset, Finset.mem_filter]
  have hbit : ∀ q j, bit q j = PhaseRows.bit q j := fun q j => by
    dsimp only [bit, nonres, PhaseRows.bit]
    split_ifs <;> simp_all
  have hcut : ∀ V, cut V = JR11Code.cut V := fun V => by
    ext q
    dsimp only [cut, JR11Code.cut]
    simp only [Finset.mem_filter, hQ]
    refine and_congr Iff.rfl ?_
    have hs : (∑ j ∈ V, bit q j) = ∑ j ∈ V, PhaseRows.bit q j :=
      Finset.sum_congr rfl fun j _ => hbit q j
    rw [hs]
  have hrow : ∀ i, row i = JG11.row i := fun i => by
    ext x
    constructor <;> intro hx
    · have h1 := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨h1.1, by simpa only [JG11.byteAt, ← htape] using h1.2⟩
    · have h1 := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨h1.1, by simpa only [JG11.byteAt, ← htape] using h1.2⟩
  have hmr : ∀ f i V, matchRow f i V ↔ Ra05Aux.matchR f i V := fun f i V => by
    dsimp only [matchRow, Ra05Aux.matchR]
    rw [hcut, hrow, hQ]
  refine Ra05Bridge.main_bridge pop pairOK close ?_ ?_ ?_
  · intro a
    have hm : a ∈ pop ↔ ∃ m, valid (fn a) m := by
      change a ∈ Finset.filter _ Finset.univ ↔ _
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    rw [hm]
    refine exists_congr fun m => ?_
    dsimp only [valid, bij, masks, Ra05Aux.EncM, Ra05Aux.BijD, Ra05Aux.masks]
    rw [hQ]
    exact and_congr Iff.rfl (and_congr (forall_congr' fun i => imp_congr Iff.rfl (and_congr Iff.rfl (hmr _ i (m i)))) Iff.rfl)
  · intro a
    have hm : a ∈ pairOK ↔ a ∈ pop ∧ ∀ i ∈ pairs, short a i := by
      change a ∈ Finset.filter _ pop ↔ _
      exact Finset.mem_filter
    rw [hm]
    refine and_congr Iff.rfl ?_
    constructor
    · intro h i hi hcard
      have hip : i ∈ pairs := Finset.mem_filter.mpr ⟨hi, by rw [hrow]; exact hcard⟩
      obtain ⟨V, hVm, hVmr, hVc⟩ := h i hip
      exact ⟨V, hVm, (hmr _ i V).mp hVmr, hVc⟩
    · intro h i hip
      obtain ⟨hi, hcard⟩ := Finset.mem_filter.mp hip
      rw [hrow] at hcard
      obtain ⟨V, hVm, hVmr, hVc⟩ := h i hi hcard
      exact ⟨V, hVm, (hmr _ i V).mpr hVmr, hVc⟩
  · intro a
    have hm : a ∈ close ↔ a ∈ pop ∧ ∃ b ∈ pairOK, (D.filter fun x => fn a x ≠ fn b x).card ≤ 18 := by
      change a ∈ Finset.filter _ pop ↔ _
      exact Finset.mem_filter
    rw [hm]
    refine and_congr Iff.rfl (exists_congr fun b => and_congr Iff.rfl ?_)
    have heq : (D.filter fun x => fn a x ≠ fn b x) = (JR11Code.D.filter fun x => Ra05Aux.fn a x ≠ Ra05Aux.fn b x) := by
      ext x
      constructor <;> intro hx
      · exact Finset.mem_filter.mpr (Finset.mem_filter.mp hx)
      · exact Finset.mem_filter.mpr (Finset.mem_filter.mp hx)
    rw [heq]
