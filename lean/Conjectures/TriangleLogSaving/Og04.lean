import Mathlib
import Conjectures.TriangleLogSaving.Og04.Complete

open TapeRigidity.JD04

/- OG04. In the obstruction argument of JD04, recovery is needed for
   strictly positive perturbations and for separation of a marked point
   from the other two in a triple. The latter uses only the two atoms
   specified in this statement. We transport those pairs through the
   bijection and apply the same verified finite obstruction.

   The tape is JR06 by alkaid910. We use JG08 by fyyyaug, the packing
   argument of carl-joseph-lee in WeightedRowLoss, and JD04 by wcwishson. -/

theorem Conjectures.TriangleLogSaving.Og04 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 44828133989530488373263082299836426084311983731031720275328120302016306649887866777064797597114316820747537550718859974748651730371454182424207614336774313020739855768786701788042274285836511586249677956376761496480060089294351973462150824699349763210653111723466436092959943511108255679061022551358114317859170307996577861333750629210046290692591432987926870701447697380811336519077246601056929021531724319467166391936302803717269921935057762170165026215325762561145272574695332644195857479593241363093247507621644765769039545557802380721683805234597234039131129095648503627302729232474889356612310787196624037070443177108119770908294007561420873114902211618181891681068794951341668512469342516562939243215973569273528518728430362225865036876555473953115478047423822162674514496420028030862025787778299054804416208262304726861844074259297984219520263925888306915494207442645775711424153701234038446937798594497877781556085572340350760892699694938635930432537284344543211031301570975885567929675517231309286934934390924007144684105444363657685503082820887700544988426310807581674169723132806043992972910539236568024472651134552850884209341653740586582047433974221363063763875847814845473740691062262759191614658907870086103571250642941790162862518893603804989739795875702389367766275062457878414869504118152704149646440608715851557268969095214491016935080761491705759049135823252847311666960084879096292191649468695193918569376268250310370390368379975488006813584996365933822695625762831250855074244176495443809388583210017664099353784900714571585226838187532916729544610465003033042296124029289335042181777027903612933167533852152142737786944017469168649524933930882116974639605692397848239749525615058735551955573581252277587014592242888114026459915893169721502494891351877686572266472881969251455626696386716190836547569749423087267151550471806861196196348130070895047479666732313809581074261188526632594929799047401486841308872038373459394898453917307162102371340434362328338789324106251891376198132367360910714145123028589385371866515536734893771223003247534709439408983061160675123431922714873340859555393261279487847238375344977805249864331238927401843707184532476898648795857350079951691293399818635091085555313585278057127754914931803196992423507573591436125319985257948920317553095817061424184443028654646546223881949153723972656675122408686316575895224461038672191582977604849802991671193577781971118541134844958040063807128934934621182370978308105806132347649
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
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let pos := fun w : ℕ → ℝ => ∀ i ∈ Q, 0 < w i
let atom := fun (x y z : ℕ) (c : ℝ) (i : ℕ) =>
  if i = x then c else if i = y then 4-c else if i = z then (1:ℝ) else 0
∀ f, bij f → ∀ H : Finset (Finset ℕ), H ⊆ masks → H.card = 175 →
  165 ≤ (I.filter fun i => ∃ V ∈ H, matchRow f i V).card →
  ∃ E ∈ H, ∃ w v : ℕ → ℝ, (∃ i ∈ Q, w i ≠ v i) ∧
    (∀ U ∈ H.erase E, sq Q (cut U) w = sq Q (cut U) v) ∧
    ((pos w ∧ pos v) ∨ ∃ x ∈ Q, ∃ y ∈ Q, ∃ z ∈ Q, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      w = atom x y z 1 ∧ v = atom x y z 2)) := by
  classical
  intro D I tape row rows nonres bit Q cut bij matchRow masks sq pos atom
  rintro f ⟨hQ,hf⟩ H hs hc hn
  have natDec : (fun a b : ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ℕ) := Subsingleton.elim _ _
  have maskDec : (fun a b : Finset ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Finset ℕ)) := Subsingleton.elim _ _
  have eqQ : Q = PhaseRows.rowset := by
    ext x
    simp only [Q, rows, PhaseRows.rowset, Finset.mem_filter]
  have eqRow (i : ℕ) : row i = JRSeven.row i := by
    ext x
    let p := fun y : ℕ => ∃ j ∈ Finset.range 6, JRSeven.entry y j = i + 1
    exact (@Finset.mem_filter ℕ p (fun a => Classical.propDecidable (p a)) D x).trans
      (@Finset.mem_filter ℕ p (inferInstanceAs (DecidablePred
        (fun y => ∃ j ∈ Finset.range 6, JRSeven.entry y j = i + 1))) JRSeven.D x).symm
  have eqBit (q j : ℕ) : bit q j = PhaseRows.bit q j := by
    by_cases h : ∃ x : ℕ, x < q ∧ (x*x) % q = Nat.nth Nat.Prime j % q
    · simp [bit,nonres,PhaseRows.bit,h]
    · simp [bit,nonres,PhaseRows.bit,h]
  have eqCut (V : Finset ℕ) : cut V = JRSeven.cut V := by
    ext x
    simp only [cut, eqQ, JRSeven.cut, eqBit, Finset.mem_filter]
  have eqAtom (x y z : ℕ) (c : ℝ) : atom x y z c = OGWitness.atom x y z c := by
    funext i
    dsimp only [atom, OGWitness.atom]
    split_ifs <;> rfl
  have eqSq (V : Finset ℕ) (w : ℕ → ℝ) :
      sq Q (cut V) w = (∑ q ∈ PhaseRows.rowset, if q ∈ JRSeven.cut V then -w q else w q)^2 := by
    unfold sq
    rw [eqQ, eqCut]
    refine congrArg (fun z : ℝ => z ^ 2) ?_
    refine Finset.sum_congr (rfl : PhaseRows.rowset = PhaseRows.rowset) ?_
    intro i _
    split_ifs <;> rfl
  rw [natDec,eqQ] at hQ
  by_contra bad
  refine (normalize_tests f hQ hf H hs hc ?_ ?_).elim ?_
  · apply hn.trans
    apply Finset.card_le_card
    intro i hi
    let p := fun i => ∃ v ∈ H, matchRow f i v
    obtain ⟨ir,v,hv,m⟩ := (@Finset.mem_filter ℕ p (fun a => Classical.propDecidable (p a)) I i).mp hi
    refine Finset.mem_filter.mpr ⟨ir,v,hv,?_⟩
    unfold matchRow at m
    rw [eqCut, eqQ, eqRow, natDec] at m
    exact m
  · intro E he w v test same x hx
    by_contra diff
    apply bad
    refine ⟨E,he,w,v,⟨x,eqQ.symm ▸ hx,diff⟩,?_,?_⟩
    · rw [maskDec]
      intro U hu
      rw [eqSq, eqSq]
      exact same U hu
    · simp only [pos, eqQ, eqAtom]
      exact test
  · rintro L ⟨T,g⟩
    exact eliminate_tests g
