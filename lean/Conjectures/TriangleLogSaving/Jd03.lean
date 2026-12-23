import Conjectures.TriangleLogSaving.Jd03.Pairs
import Conjectures.TriangleLogSaving.Jd03.Rank

open Finset
open JRSeven (q D I cut)
namespace JD03

abbrev sep (V : Finset ℕ) (x y : ℕ) := (x ∈ cut V ↔ y ∉ cut V)

lemma sep_iff (i : ℕ) {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) :
    sep (M i) (q x) (q y) ↔ side i x ≠ side i y := by
  rw [sep, read i x hx, read i y hy]
  cases side i x <;> cases side i y <;> cases flips.testBit i <;> decide

-- Pick any witness, then erase its index to obtain a different mask.
lemma two (P : Finset ℕ → Prop) [DecidablePred P]
    (h : ∀ e : ℕ, ∃ i ∈ I, i ≠ e ∧ P (M i)) : 2 ≤ (H.filter P).card := by
  obtain ⟨i,hi,_,a⟩ := h 175
  obtain ⟨j,hj,ne,b⟩ := h i
  exact one_lt_card.mpr ⟨M j, mem_filter.mpr ⟨mem_image_of_mem M hj,b⟩,
    M i, mem_filter.mpr ⟨mem_image_of_mem M hi,a⟩, fun he => ne (inj_M hj hi he)⟩

open scoped Classical in
lemma tests : ∀ x ∈ PhaseRows.rowset, ∀ y ∈ PhaseRows.rowset, ∀ z ∈ PhaseRows.rowset,
    x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun V => sep V x y ∧ sep V x z).card ∧
    ∀ w ∈ PhaseRows.rowset, w ≠ x → w ≠ y → w ≠ z →
      2 ≤ (H.filter fun V => sep V x y ∧ ¬ sep V z w).card := by
  rw [← JRSeven.imageQ]
  intro x hx y hy z hz xy xz yz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  have ab : a ≠ b := fun e => xy (congrArg q e)
  have ac : a ≠ c := fun e => xz (congrArg q e)
  have bc : b ≠ c := fun e => yz (congrArg q e)
  constructor
  · apply two
    intro e
    obtain ⟨i,hi,ne,s,t⟩ := separates ha hb hb hc ab bc
      ⟨fun h => (ab h).elim, fun _ => ac⟩ e
    exact ⟨i,hi,ne,(sep_iff i ha hb).mpr s,(sep_iff i ha hc).mpr (t ▸ s)⟩
  · intro w hw _ _ wz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
    have cd : c ≠ d := fun h => wz (congrArg q h.symm)
    apply two
    intro e
    obtain ⟨i,hi,ne,s,t⟩ := separates ha hb hc hd ab cd
      ⟨fun h => (ac h).elim, fun h => (bc h).elim⟩ e
    exact ⟨i,hi,ne,(sep_iff i ha hb).mpr s, fun h => (sep_iff i hc hd).mp h t⟩

end JD03

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Jd03 : (open scoped Classical in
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
let sep := fun (V : Finset ℕ) (x y : ℕ) => (x ∈ cut V ↔ y ∉ cut V)
let test := fun H : Finset (Finset ℕ) => ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, x ≠ y → x ≠ z → y ≠ z →
  2 ≤ (H.filter fun V => sep V x y ∧ sep V x z).card ∧
  ∀ w ∈ Q, w ≠ x → w ≠ y → w ≠ z →
    2 ≤ (H.filter fun V => sep V x y ∧ ¬ sep V z w).card
let full := fun H : Finset (Finset ℕ) => ∀ E ∈ H, ∀ d : ℕ → ℝ,
  (∀ V ∈ H.erase E, (∑ q ∈ Q, if q ∈ cut V then -d q else d q) = 0) → ∀ q ∈ Q, d q = 0
∃ f, bij f ∧ ∃ H : Finset (Finset ℕ), H ⊆ masks ∧ H.card = 175 ∧
  166 ≤ (I.filter fun i => ∃ V ∈ H, matchRow f i V).card ∧ test H ∧ full H) := by
  classical
  simp only [ite_not]
  exact ⟨q, ⟨JRSeven.imageQ, JD03.inj_q⟩, JD03.H, JD03.allowed, JD03.size_H,
    JD03.many, JD03.tests, JD03.full⟩
