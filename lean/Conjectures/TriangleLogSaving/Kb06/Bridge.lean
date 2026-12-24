import Conjectures.TriangleLogSaving.Kb06.Masks

/- SPDX-License-Identifier: Apache-2.0
Relate the explicit rows to the frozen tape using the JD03 bit identity.
Every row has a mask up to complementation, in the prescribed ordering. -/

namespace KB06
open Finset
open JRSeven (q row cut)
open PhaseRows (rowset)

lemma original {i : ℕ} (hi : i ∈ K) : row i = R i := by
  rw [preserved hi]
  have hi' := (mem_sdiff.mp hi).1
  ext x
  by_cases hx : x ∈ D
  · rw [← JRSeven.belongs x i hx,JD03.bit_eq hi' hx,C28.bit hi']
  · exact iff_of_false (fun h => hx (mem_filter.mp h).1)
      (fun h => hx (C28.inside i h))

lemma fixed_eq :
    ((range 175) \ ({28, 29, 30, 31, 33, 35, 52, 75, 78} : Finset ℕ)).image row =
      K.image R := by
  have h : range 175 \ ({28, 29, 30, 31, 33, 35, 52, 75, 78} : Finset ℕ) = K := by
    decide +kernel
  rw [h]
  exact image_congr (fun _ hi => original hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma distinct : ((List.range 176).map rb).Nodup := by decide +kernel

lemma injR : Set.InjOn R (↑I : Set ℕ) := by
  intro i hi j hj eq
  apply List.inj_on_of_nodup_map distinct (List.mem_range.mpr (mem_range.mp hi))
    (List.mem_range.mpr (mem_range.mp hj))
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [bit hi,bit hj,eq]

set_option maxHeartbeats 20000000 in
lemma bound {i : ℕ} (hi : i ∈ I) : (R i).Nonempty ∧ 2*(R i).card < 171 := by
  rw [← tab hi]
  exact (show ∀ j : Fin 176, (rows j.val).toFinset.Nonempty ∧
    2*(rows j.val).toFinset.card < 171 by decide +kernel) ⟨i,mem_range.mp hi⟩

lemma transfer {i : ℕ} (hi : i ∈ I) :
    cut (M i) = (R i).image q ∨ cut (M i) = rowset \ (R i).image q := by
  have sub : (R i).image q ⊆ rowset := by
    rw [← JRSeven.imageQ]
    exact image_mono _ (inside i)
  have onQ (p : ℕ) (hp : p ∈ rowset) :
      p ∈ cut (M i) ↔ if flips.testBit i then p ∉ (R i).image q else p ∈ (R i).image q := by
    rw [← JRSeven.imageQ] at hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have eq : q x ∈ (R i).image q ↔ x ∈ R i := by
      refine ⟨fun hm => ?_, mem_image_of_mem _⟩
      obtain ⟨y,hy,eq⟩ := mem_image.mp hm
      exact JD03.inj_q (inside i hy) hx eq ▸ hy
    rw [read i x hx, side_bit hi hx,eq,← bit hi]
    cases flips.testBit i <;> cases (rb i).testBit x <;> decide
  cases h : flips.testBit i
  · left
    ext p
    by_cases hp : p ∈ rowset
    · simpa [h] using onQ p hp
    exact iff_of_false (fun m => hp (mem_filter.mp m).1) (fun m => hp (sub m))
  · right
    ext p
    by_cases hp : p ∈ rowset
    · simpa [h,hp] using onQ p hp
    exact iff_of_false (fun m => hp (mem_filter.mp m).1) (fun m => hp (mem_sdiff.mp m).1)

lemma additional {i : ℕ} (hi : i ∈ I) (hk : i ∉ K) :
    R i ∈ I.image R \ K.image R := by
  refine mem_sdiff.mpr ⟨mem_image_of_mem _ hi,?_⟩
  intro h
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  exact hk (injR (in_I hj) hi e ▸ hj)

def Recovery := ∀ ⦃e : ℕ⦄ ⦃m d : ℕ → ℝ⦄, e ∈ I → Scene e m d → ∀ x ∈ D, d x = 0

lemma permutation : (fun x : ℕ => (JRSeven.permute / 2^(15*x)) % 32768) = q := by
  funext x
  simp only [JRSeven.q,Nat.shiftRight_eq_div_pow]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem finish (recov : Recovery) : (open scoped Classical in
let D := Finset.range 171
let tape : ℕ := 44828133989530488373263082299836426084311983731031720275328120302016306649887866777064797597114316820747537550718859974748651730371454182424207614336774313020739855768786701788042274285836511586249677956376761496480060089294351973462150824699349763210653111723466436092959943511108255679061022551358114317859170307996577861333750629210046290692591432987926870701447697380811336519077246601056929021531724319467166391936302803717269921935057762170165026215325762561145272574695332644195857479593241363093247507621644765769039545557802380721683805234597234039131129095648503627302729232474889356612310787196624037070443177108119770908294007561420873114902211618181891681068794951341668512469342516562939243215973569273528518728430362225865036876555473953115478047423822162674514496420028030862025787778299054804416208262304726861844074259297984219520263925888306915494207442645775711424153701234038446937798594497877781556085572340350760892699694938635930432537284344543211031301570975885567929675517231309286934934390924007144684105444363657685503082820887700544988426310807581674169723132806043992972910539236568024472651134552850884209341653740586582047433974221363063763875847814845473740691062262759191614658907870086103571250642941790162862518893603804989739795875702389367766275062457878414869504118152704149646440608715851557268969095214491016935080761491705759049135823252847311666960084879096292191649468695193918569376268250310370390368379975488006813584996365933822695625762831250855074244176495443809388583210017664099353784900714571585226838187532916729544610465003033042296124029289335042181777027903612933167533852152142737786944017469168649524933930882116974639605692397848239749525615058735551955573581252277587014592242888114026459915893169721502494891351877686572266472881969251455626696386716190836547569749423087267151550471806861196196348130070895047479666732313809581074261188526632594929799047401486841308872038373459394898453917307162102371340434362328338789324106251891376198132367360910714145123028589385371866515536734893771223003247534709439408983061160675123431922714873340859555393261279487847238375344977805249864331238927401843707184532476898648795857350079951691293399818635091085555313585278057127754914931803196992423507573591436125319985257948920317553095817061424184443028654646546223881949153723972656675122408686316575895224461038672191582977604849802991671193577781971118541134844958040063807128934934621182370978308105806132347649
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lost : Finset ℕ := {28, 29, 30, 31, 33, 35, 52, 75, 78}
let fixed := ((Finset.range 175) \ lost).image row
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
∃ H : Finset (Finset ℕ), H.card = 176 ∧ fixed ⊆ H ∧ (∀ U ∈ H, allowed U) ∧ robust D H ∧
  ∃ U ∈ H \ fixed, ∃ V ∈ H \ fixed, U ≠ V ∧ ¬ Disjoint U V) := by
  classical
  simp only [ite_not]
  erw [fixed_eq,permutation]
  refine ⟨I.image R,?_,image_mono _ (fun _ h => in_I h),?_,?_,?_⟩
  · rw [card_image_of_injOn injR,I,card_range]
  · intro U h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨inside i,(bound hi).1,(bound hi).2,M i,allowed (mem_image_of_mem M hi),transfer hi⟩
  · intro E hE w v hw hv hs
    obtain ⟨e,he,rfl⟩ := mem_image.mp hE
    have eq (i) (hi : i ∈ I) (ne : i ≠ e) : score w i ^ 2 = score v i ^ 2 := by
      rw [← readout,← readout]
      exact hs (R i) (mem_erase.mpr ⟨fun h => ne (injR hi he h),mem_image_of_mem _ hi⟩)
    intro x hx
    exact sub_eq_zero.mp (recov he (make_scene hw.1 hv.1 hw.2 eq) x hx)
  · have h₀ : 28 ∈ I := by decide
    have h₁ : 175 ∈ I := by decide
    refine ⟨R 28,additional h₀ (by decide),R 175,additional h₁ (by decide),
      fun e => (by decide : (28:ℕ) ≠ 175) (injR h₀ h₁ e),?_⟩
    obtain ⟨x,hx⟩ := (bound h₀).1
    exact not_disjoint_iff.mpr ⟨x,hx,nested hx⟩

end KB06
