import Mathlib
import Conjectures.TriangleLogSaving.Ks03.Boundary

/- The same positive perturbation preserves the full set of singleton
   agreements, so it also applies to a menu chosen after an erasure. -/
namespace LiftFrame
open Finset Extra
open OnePoint (read moving)
open JRSeven (D)
noncomputable section
open scoped Classical

lemma point_read {x} (hx : x ∈ D) (u : ℕ → ℝ) : read {x} u = pointVal x u ^ 2 := by
  have t (y : ℕ) : (if y ∈ ({x} : Finset ℕ) then -u y else u y) =
      u y - 2 * (if y ∈ ({x} : Finset ℕ) then u y else 0) := by split <;> ring
  unfold OnePoint.read pointVal
  simp_rw [t]
  rw [sum_sub_distrib,← mul_sum,sum_ite_mem,
    inter_eq_right.mpr (singleton_subset_iff.mpr hx),sum_singleton]

lemma add_score (u z : ℕ → ℝ) (i : ℕ) : score (u+z) i = score u i + score z i := by
  simp only [score,Pi.add_apply,sum_add_distrib]
  ring

def Agree (e : ℕ) (w v : ℕ → ℝ) :=
  ∀ i ∈ range 175, i ≠ e → read (R i) w = read (R i) v

set_option maxRecDepth 8192 in
theorem interior {e} {w v : ℕ → ℝ} (he : e ∈ range 175)
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x) (hc : 3 ≤ (live w).card)
    (agree : Agree e w v) (hn : Distinct (w-v)) :
    ∃ z : ℕ → ℝ, (∀ x ∈ D, 0 < z x) ∧ Agree e (w+z) (v+z) ∧
      ∀ x ∈ D, read {x} w = read {x} v → read {x} (w+z) = read {x} (v+z) := by
  have h := measurements he hw hv hc agree
  obtain ⟨fan,z,posz,bal⟩ := usable h hn
  refine ⟨z,posz,?_,?_⟩
  · intro i hi ne
    have a := agree i hi ne
    rw [OnePoint.read,OnePoint.read,readout,readout] at a ⊢
    rw [add_score,add_score]
    by_cases eq : score w i = score v i
    · rw [eq]
    have q : i ∈ moving e (w-v) := by
      rw [erase_eq]
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hi,by rw [PrefixRank.score_sub];exact sub_ne_zero.mpr eq⟩⟩
    have zero : score z i = 0 := sub_eq_zero.mpr (bal i q).symm
    rw [zero,add_zero,add_zero]
    exact a
  intro x hx test
  simp only [point_read hx] at test ⊢
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp test with same|opposite
  · apply congrArg (· ^ 2)
    simp only [pointVal,Pi.add_apply,sum_add_distrib] at same ⊢
    linarith only [same]
  apply (radial h hn fan hx _).elim
  simp only [pointVal,Half,Pi.add_apply,sum_singleton,sum_add_distrib] at opposite ⊢
  linarith only [opposite]

end
end LiftFrame


theorem Conjectures.TriangleLogSaving.Ks03 : (open scoped Classical in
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
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let pos := fun w : ℕ → ℝ => ∀ i ∈ D, 0 < w i
let same := fun w v : ℕ → ℝ => ∀ i ∈ D, w i = v i
let agree := fun (e : ℕ) (w v : ℕ → ℝ) => ∀ i ∈ I.erase e, sq D (b i) w = sq D (b i) v
let works := fun (x : ℕ) (P : (ℕ → ℝ) → Prop) =>
  ∀ e ∈ I, ∀ w v : ℕ → ℝ, P w → P v → agree e w v →
    sq D {x} w = sq D {x} v → same w v
∀ x ∈ D, works x pos → works x (good D)) := by
  classical
  intro D tape row b I good sq pos same agree works x hx pass e he w v hw hv a u
  have hb (i) (hi : i ∈ I) : b i = Extra.R i := by
    have h : i < 175 := Finset.mem_range.mp hi
    rw [← PrefixRank.match_row hi,PrefixRank.patched,ite_eq_right h.ne]
    rfl
  have aa : LiftFrame.Agree e w v := by
    intro i hi hi'
    rw [← hb i hi]
    exact a i (Finset.mem_erase.mpr ⟨hi',hi⟩)
  by_cases distinct : LiftFrame.Distinct (w-v)
  · obtain ⟨z,hz,ag,keep⟩ := LiftFrame.interior he hw.1 hv.1 hw.2 aa distinct
    have strong : agree e (w+z) (v+z) := by
      intro i hi
      obtain ⟨ne,hi⟩ := Finset.mem_erase.mp hi
      rw [hb i hi]
      exact ag i hi ne
    have eq := pass e he (w+z) (v+z)
      (fun y hy => add_pos_of_nonneg_of_pos (hw.1 y hy) (hz y hy))
      (fun y hy => add_pos_of_nonneg_of_pos (hv.1 y hy) (hz y hy))
      strong (keep x hx u)
    exact fun i hi => add_right_cancel (eq i hi)
  exact fun i hi => sub_eq_zero.mp (not_not.mp distinct i hi)
