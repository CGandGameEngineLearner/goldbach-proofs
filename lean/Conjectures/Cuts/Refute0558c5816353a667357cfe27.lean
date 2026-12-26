import Mathlib
import Conjectures.TriangleLogSaving.Os04.Finish
import Conjectures.TriangleLogSaving.Os04.Tape

/- Counterexample to OY03.  Use F.sample 5 and the second design listed
   below. The active pairs differ. After erasing r 27, the squared observations
   of sig 0 and sig 1 agree everywhere. The integer witnesses use the old
   matrix from Os04 (lausegeorge), and the rank construction of Ou01
   (rrnadesuwa) to find the direction. All signal checks are direct. -/

section
namespace OY3
open F Finset
def mask (j : ℕ) : ℕ := (0x104000000000000000004000000020010000d146af071a27671618a85821701800400084003495140000000000a00000000000000000000000000000000c000000000000000000000000000000000000000000800000004010000000000000000002000000000000014000000000000000000000000000000000000000000800011000000000010100000000000000000000000000400100000000000000000002000000000000000000000008004000000000800000000000000008000000000000000000000044800000000000000001000 >>> (171*j)) % (2^171)
def line (j : ℕ) := paint (mask j)
def other := (range 10).image line
def oldCode (j : ℕ) : ℕ := (0x10400000000000500000000000000200881402200000030008000001800000000000000000000000000000000000000005146af071a27671618a858217018004000840034951000800011000000000010100000000000000000000000000400100000000000000000002000000000000000800000004010000000000000000002000000000002000000000050000000000000000000000000000000000000041000000000000000001000000008004000200000000040020000000020000000000000000000000000000000000000000220800000000000000000000000000400000000000000000000000000000001000 >>> (171*j)) % (2^171)
def supplement := (range 12).image fun j => paint (oldCode j)
def original := B ∪ supplement
def allRows := original ∪ other ∪ sample 5
end OY3
end

section
/- The sum-to-list conversion follows Os04/Dimension, by lausegeorge,
   https://github.com/CGandGameEngineLearner/goldbach-proofs
   Apache-2.0.  The two signals are 500000 m ± d. The centre m has
   value 164 on 12, 2 on 80 and 83, and 1 elsewhere. -/
namespace OY3
open F Finset

def signal (s i : ℕ) : ℤ :=
  (((if s = 0 then 0x1ca458038115808192a00dc16c0210054034457808b99100e918002313400430c5006f62a011dd4c021305805af5780939e900ca73401fe600040e76805db2300f42400259c7403d090007255300e515201efb9003c1ae007037500cfae0022bc0c029dec8081997012be9601fe60003934e8081ba301088a8028484c0430c5007995e00b409801e848003d090006539a014f94401c943801f1c8808bc2700dc16c018215c03b24d807a120010982c02064a803948b007a12000e0456022e64402f17a806f62a012ce3a01fe60002ed9180748c000c10ae01c954c029816808eea600a834c020fb2c040dd18081ced00d115e020665c033eb8006e0b600f424002313400503338084c1600a6ffe01ca2a404d0fa007269d01273d20194e6803a460004c59e01d3e1802064a804200a811083d00f06b801efb90038115807a120007c72201a4cf403fcc0007dda5011dd4c01ca45803a4600083ecb00f51c4018215c045cc8806861900bb646024e7a40392a98081ba300e4d3a01fb33c06718800a066700b57f401e0d70037ef6008b2bd010332e025279c03d090007a12000ba284023182003df7200746da00c820400a7f7803499e80728a900cfae0023134004809f009a1f400e615a026deec03d471005e2f500e91800299904020d22805302d0104bb601f76940262cf00c48f800c19ba024fef80385b6008b1bf012ae9601f418003d0900096f0900df6dc0269c9804d958ce22a9d009bf1e01ddabc037c8d007a12000c7ce80207918033eb8005a4b5015b8d401a18640621d3008640f else 0x2064a804200a8072916010c31401c08ac045cc880688af00ff300019f5c003705b0084c1600ca73401bd8a801f1c88060857011dd4c01d23000392a9809671d00f42400176c8c03d0900081ced010332e01e0d7003df720083ecb01189a001a4cf405033380728a900bc5ea01d2300040dd1807269d00dfbd8014c0b403705b007a8e201343e801e848003d090008eea60098b3c02074c805af578068619010c314024e7a403eed2807a12000dec5401ca458040c95007a120010802a01a22bc04afa58084c1600bb64601d230004b38e807f98001273d202073b4050909806539a014013401c0dd403934e8072553011732201ca2a4046268008618a00f4240019f5c0029dec806f62a0141482020665c02d0260081ba300c10ae023ba9803fcc000a7ca201fcae801ca45803811580d7c4300f7dc801e0d7004200a807a120016bd5e022bc0c03a460007649b00ca73402064a803fcc0007037500f32bc024e7a4034457808bc27012ce3a018215c040e76807269d010374601d55c4012f980053bd90132c8c01efb9004222a0068f8300e5152017e16403d090007a120012e1fc019f0e003c1ae007fb66012027c0328988045781808199701189a0019f5c0032081005a04c01023260162a1403ccaf0095f4b00ff3000136ffc0593fd80a121300e38ca01d926c053e51002f9480126ac60180a08041b6a006908100bd5ea01dc78003d090005d3370108da40166c6802c7c7ce44663014c56201f2e44042493007a120012079801c8fe80462680099d8b008cbac022f09c017f4d006de31 : ℕ) >>> (27*i)) % 134217728 : ℕ)

def summand (s a i : ℕ) : ℤ := if a.testBit i then -signal s i else signal s i
def value (s a : ℕ) := ((List.range 171).map (summand s a)).sum
def agree (a : ℕ) : Prop := (value 0 a)^2 = (value 1 a)^2
instance (a : ℕ) : Decidable (agree a) := by unfold agree; infer_instance

noncomputable def sig (s i : ℕ) : ℝ := signal s i

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem evaluate (s a : ℕ) : lin (paint a) (sig s) = (value s a : ℝ) := by
  have hs : ∑ i ∈ D, summand s a i = value s a := by
    rw [D,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    rfl
  rw [← hs,Int.cast_sum,lin]
  apply sum_congr rfl
  intro i hi
  simp only [summand,sig,paint,mem_filter,hi,true_and]
  split <;> simp

theorem same_row {a : ℕ} (ha : agree a) :
    (lin (paint a) (sig 0))^2 = (lin (paint a) (sig 1))^2 := by
  rw [evaluate,evaluate,← Int.cast_pow,← Int.cast_pow,show (value 0 a)^2 = (value 1 a)^2 from ha]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem checked_base : ∀ i ∈ List.range 175, i ∉ L → i ≠ 27 → agree (code i) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem checked_extra :
    (∀ j ∈ List.range 12, agree (oldCode j)) ∧
    (∀ j ∈ List.range 10, agree (mask j) ∧ agree (word 5 j)) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem checked_pos : ∀ i ∈ List.range 171, 0 < signal 0 i ∧ 0 < signal 1 i := by
  decide +kernel

theorem differs : sig 0 0 ≠ sig 1 0 := by
  have h : signal 0 0 ≠ signal 1 0 := by decide +kernel
  exact fun e => h (Int.cast_injective e)

theorem ok_signal : ∀ C ∈ allRows.erase (r 27), (lin C (sig 0))^2 = (lin C (sig 1))^2 := by
  intro C hc
  obtain ⟨hne,hm⟩ := mem_erase.mp hc
  rcases mem_union.mp hm with hp|ht
  · rcases mem_union.mp hp with ho|hh
    · rcases mem_union.mp ho with hb|hs
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
        obtain ⟨hi,hl⟩ := mem_sdiff.mp hi
        exact same_row (checked_base i (List.mem_range.mpr (mem_range.mp hi)) hl
          (fun eq => hne (congrArg r eq)))
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
        exact same_row (checked_extra.1 j (List.mem_range.mpr (mem_range.mp hj)))
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
      exact same_row (checked_extra.2 j (List.mem_range.mpr (mem_range.mp hj))).1
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact same_row (checked_extra.2 j (List.mem_range.mpr (mem_range.mp hj))).2

theorem erased_mem : r 27 ∈ allRows := by
  apply mem_union_left
  apply mem_union_left
  apply mem_union_left
  exact mem_image_of_mem r (show 27 ∈ I \ L by decide)

end OY3
end

section
/- Adapted from lausegeorge's Os04/Fit (Apache-2.0).
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/TriangleLogSaving/Os04/Fit.lean
   The roof here lists the old rows crossing row 8
   of the replacement family. -/
namespace OY3
open F Finset
open scoped Classical

private def roof8 : ℕ := 0x5fffffefff80000208088800fe20828a0cdc8ffffe00

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
private lemma checked8 :
    lawWt (mask 8) ≤ 85 ∧
    (∀ m ∈ lawMasks, lawWt (mask 8 &&& m) % 2 = 0) ∧
    Shield.tri roof8 = false ∧
    (∀ i ∈ I \ L, code i ≠ mask 8 ∧ code i ≠ (mask 8 ^^^ full) ∧
      (roof8.testBit i = true ∨ Shield.cut (code i) (mask 8) = false)) := by
  decide +kernel

private lemma absent8 (h : ∀ i ∈ I \ L, code i ≠ mask 8 ∧
    code i ≠ (mask 8 ^^^ full)) :
    line 8 ∉ B ∧ D \ line 8 ∉ B := by
  have he (i : ℕ) (u : ℕ) (hu : ∀ x, 171 ≤ x → u.testBit x = false)
      (ha : r i = paint u) : code i = u := by
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases hx : x < 171
    · have hh : x ∈ r i ↔ x ∈ paint u := by rw [ha]
      have hd : x ∈ D := mem_range.mpr hx
      exact Bool.eq_iff_iff.mpr (by simpa [r,paint,hd] using hh)
    · rw [hu x (by omega),F.code,Nat.testBit_mod_two_pow]
      simp [hx]
  have hz : ∀ x, 171 ≤ x → (mask 8).testBit x = false := by
    intro x hx
    rw [mask,Nat.testBit_mod_two_pow]
    simp [show ¬ x < 171 by omega]
  constructor
  · intro hb
    obtain ⟨i,hi,hb⟩ := mem_image.mp hb
    exact (h i hi).1 (he i _ hz hb)
  · intro hb
    obtain ⟨i,hi,hb⟩ := mem_image.mp hb
    apply (h i hi).2
    apply he
    · intro x hx
      rw [Nat.testBit_xor,hz x hx,full,Nat.testBit_two_pow_sub_one]
      simp [show ¬ x < 171 by omega]
    · rw [hb]
      ext x
      by_cases hd : x ∈ D
      · have ht : full.testBit x = true := by
          rw [full,Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (mem_range.mp hd)
        simp [paint,line,Nat.testBit_xor,ht,hd]
      · simp [paint,line,hd]

theorem fits : line 8 ∈ E := by
  obtain ⟨hc,hp,ht,hr⟩ := checked8
  obtain ⟨hb,hco⟩ := absent8 (by
    intro i hi
    exact ⟨(hr i hi).1,(hr i hi).2.1⟩)
  have hd : line 8 ⊆ D := filter_subset _ _
  have hs : small (line 8) := ⟨hd,hb,by rw [line,lawWt_eq]; exact hc⟩
  refine mem_filter.mpr ⟨mem_powerset.mpr hd,hs,?_,(free_iff hs).mpr ?_⟩
  · rw [ok_iff_masks]
    intro m hm
    rw [line,lawMeet,Nat.even_iff]
    exact hp m hm
  · apply roof_clear _ _ hd hb hco ht
    intro i hi h
    exact (hr i hi).2.2.resolve_right (by simp [Shield.mix_cut h])

end OY3
end

section
/- Adapted from lausegeorge's Os04/Enough (Apache-2.0).
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/TriangleLogSaving/Os04/Enough.lean
   We use the same adjacency criterion and clique enumeration, with
   the ten replacement rows of OY03 in place of the OS04 sample. -/
namespace OY3
open F Finset
open scoped Classical

namespace QuadBound
open F.EdgeBound

def rowMasks : List ℕ :=
  ((List.range 175).filter fun i => decide (i ∉ L)).map F.code ++
    (List.range 10).map mask

theorem represent : ∀ C ∈ B ∪ other, ∃ x ∈ rowMasks, paint x = C := by
  intro C hC
  rcases mem_union.mp hC with hb | hi
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    obtain ⟨hd,hl⟩ := mem_sdiff.mp hi
    exact ⟨F.code i,List.mem_append.mpr (Or.inl (List.mem_map.mpr
      ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hd),decide_eq_true hl⟩,rfl⟩)),rfl⟩
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨mask j,List.mem_append.mpr (Or.inr (List.mem_map.mpr
      ⟨j,List.mem_range.mpr (mem_range.mp hj),rfl⟩)),rfl⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 16384 in
theorem bound : (blocks rowMasks).toFinset.card ≤ 4 := by decide +kernel

theorem inside : quads (B ∪ other) ⊆ (blocks rowMasks).toFinset.image (fun U => U.image paint) := by
  intro S hs
  obtain ⟨hS,m,pos,hz⟩ := mem_filter.mp hs
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
  obtain ⟨X,hX⟩ := card_pos.mp (show 0 < S.card by omega)
  have he : (S.erase X).card = 3 := by rw [card_erase_of_mem hX,hcard]
  obtain ⟨Y,Z,W,hyz,hyw,hzw,hrest⟩ := card_eq_three.mp he
  have hY : Y ∈ S.erase X := by rw [hrest]; simp
  have hZ : Z ∈ S.erase X := by rw [hrest]; simp
  have hW : W ∈ S.erase X := by rw [hrest]; simp
  obtain ⟨a,ha,rfl⟩ := represent _ (hsub hX)
  obtain ⟨b,hb,rfl⟩ := represent _ (hsub (mem_erase.mp hY).2)
  obtain ⟨c,hc,rfl⟩ := represent _ (hsub (mem_erase.mp hZ).2)
  obtain ⟨d,hd,rfl⟩ := represent _ (hsub (mem_erase.mp hW).2)
  have za := hz _ hX
  have zb := hz _ (mem_erase.mp hY).2
  have zc := hz _ (mem_erase.mp hZ).2
  have zd := hz _ (mem_erase.mp hW).2

  have hd0 := present ha hb hc hd (adj_ok pos za zb (mem_erase.mp hY).1.symm)
    (adj_ok pos za zc (mem_erase.mp hZ).1.symm)
    (adj_ok pos za zd (mem_erase.mp hW).1.symm)
    (adj_ok pos zb zc hyz) (adj_ok pos zb zd hyw)
    (adj_ok pos zc zd hzw)
  refine mem_image.mpr ⟨{a,b,c,d},List.mem_toFinset.mpr hd0,?_⟩
  rw [image_insert,image_insert,image_insert,image_singleton,← hrest,insert_erase hX]

end QuadBound

theorem four : (quads (B ∪ other)).card ≤ 4 :=
  (card_le_card QuadBound.inside).trans (card_image_le.trans QuadBound.bound)

end OY3
end

section
/- Adapted from Os04/Tested and Os04/Gaps by lausegeorge (Apache-2.0).
   https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/main/lean/Conjectures/TriangleLogSaving/Os04
   Check the ten replacement masks on all 784 gaps, with two distinct
   witnesses for the unique test missed by every base row. -/
namespace OY3
open F Finset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem cover_other :
    GapSolve.every mask = true ∧ GapSolve.twice mask = true := by
  decide +kernel

theorem separated (h : other ⊆ E) : sep (B ∪ other) :=
  GapSolve.works (R := mask) h (fun _ hj => mem_image_of_mem line hj)
    cover_other.1 cover_other.2

end OY3
end

section
namespace OY3
open F Finset
open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem numeric :
    other.card = 10 ∧ (∀ j ∈ List.range 2, mask j = word 2 j) ∧
    (∀ j ∈ List.range 10, 2 ≤ j → j ≠ 8 → mask j = word 5 j) ∧
    showrow 2 0 ∉ couple 5 := by decide +kernel

theorem part : couple 2 ⊆ other := by
  intro C hc
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  have hlt := mem_range.mp hj
  exact mem_image.mpr ⟨j,mem_range.mpr (by omega),congrArg paint
    (numeric.2.1 j (List.mem_range.mpr hlt))⟩

theorem inside (h : line 8 ∈ E) : other ⊆ E := by
  intro C hc
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  have hj' := mem_range.mp hj
  by_cases hs : j < 2
  · rw [line,numeric.2.1 j (List.mem_range.mpr hs)]
    exact sample_sub (show 2 < 12 by decide) (mem_image_of_mem (showrow 2) hj)
  by_cases he : j = 8
  · exact he.symm ▸ h
  rw [line,numeric.2.2.1 j (List.mem_range.mpr hj') (by omega) he]
  exact sample_sub (show 5 < 12 by decide) (mem_image_of_mem (showrow 5) hj)

theorem distinct : act other ≠ act (sample 5) := by
  have det : detects := fun h => live_axis h
  have hmem : showrow 2 0 ∈ couple 2 :=
    mem_image_of_mem _ (show 0 ∈ range 2 by decide)
  have ht : showrow 2 0 ∈ act other :=
    mem_filter.mpr ⟨part hmem,(mem_filter.mp
      (show showrow 2 0 ∈ act (sample 2) by rw [sample_act det (by decide : 2 < 12)]; exact hmem)).2⟩
  intro he
  rw [he,sample_act det (by decide : 5 < 12)] at ht
  exact numeric.2.2.2 ht

noncomputable def designs := (E.powersetCard 10).filter fun A => ten A ∧ fullRank (B ∪ A)
noncomputable def good := designs.filter fun A => (quads (B ∪ A)).card = 4

theorem good_of {H : Finset (Finset ℕ)} (ht : ten H) (hf : fullRank (B ∪ H))
    (h4 : (quads (B ∪ H)).card ≤ 4) : H ∈ good :=
  mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht.1,ht.2.1⟩,ht,hf⟩,
    le_antisymm h4 (unavoidable _ ht hf)⟩

theorem other_good (h : line 8 ∈ E) : other ∈ good := by
  have hs := inside h
  refine good_of ⟨hs,numeric.1,separated hs⟩ ?_ OY3.four
  have hf := (Probe.rank_sample 2 (by decide)).mpr (by decide +kernel)
  intro d hd
  exact hf d fun C hc => hd C (union_subset_union (Subset.refl _) part hc)

theorem sample_good : sample 5 ∈ good := by
  have hk : 5 < 12 := by decide
  have hs := sample_sub hk
  refine good_of ⟨hs,(sample_checked 5 (List.mem_range.mpr hk)).1,sep_sample _ hk hs⟩ ?_ four_suffice
  have hf := (Probe.rank_sample 5 (by decide)).mpr (by decide +kernel)
  intro d hd
  exact hf d fun C hc => hd C (union_subset_union (Subset.refl _) (couple_sub 5) hc)

end OY3
end

section
/- Recasting the original tape follows lausegeorge's Os04/Cast.lean,
   https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/main/lean/Conjectures/TriangleLogSaving/Os04
   Apache-2.0. -/
open F Finset
open scoped Classical
namespace OY3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem supplement_ok : ({{12,142},{80,86,90},{83,119,132},{0,17,30,63,135,141},{124,126,169},{46,121,131,164},{55,134,148},{83,91,135,139,158},{0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170},{164,165},{21,34,35,63,67,76,78,85,89,99,158,160},{37,43}} : Finset (Finset ℕ)) = supplement := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem negative : (open scoped Classical in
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
let E := D.powerset.filter fun C => small C ∧ ok C ∧ free (insert C B)
let tests := (D ×ˢ D ×ˢ D ×ˢ D).filter fun t =>
  let (x,y,z,u) := t
  (x = z ∧ y < u ∧ x ≠ y ∧ x ≠ u) ∨ (x < y ∧ z < u ∧ ({x,y,z,u} : Finset ℕ).card = 4)
let hit := fun (C : Finset ℕ) (t : ℕ × ℕ × ℕ × ℕ) =>
  let (x,y,z,u) := t
  (x ∈ C ↔ y ∉ C) ∧ (if x = z then (x ∈ C ↔ u ∉ C) else (z ∈ C ↔ u ∈ C))
let count := fun (M : Finset (Finset ℕ)) (t : ℕ × ℕ × ℕ × ℕ) => (M.filter fun C => hit C t).card
let three := fun M => ∀ t ∈ tests, t.1 = t.2.2.1 → 2 ≤ count M t
let four := fun M => ∀ t ∈ tests, t.1 ≠ t.2.2.1 → 2 ≤ count M t
let sep := fun M => three M ∧ four M
let full := fun M : Finset (Finset ℕ) =>
  ∀ d : ℕ → ℝ, (∀ C ∈ M, lin C d = 0) → ∀ x ∈ D, d x = 0
let ten := fun H : Finset (Finset ℕ) => H ⊆ E ∧ H.card = 10 ∧ sep (B ∪ H)
let live := fun C => ∃ d : ℕ → ℝ, (∀ U ∈ B, lin U d = 0) ∧ lin C d ≠ 0
let act := fun H : Finset (Finset ℕ) => H.filter live
let H₀ : Finset (Finset ℕ) := {{12,142},{80,86,90},{83,119,132},{0,17,30,63,135,141},{124,126,169},{46,121,131,164},{55,134,148},{83,91,135,139,158},{0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170},{164,165},{21,34,35,63,67,76,78,85,89,99,158,160},{37,43}}
let M₀ := B ∪ H₀
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
let inj := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → same M w v → eqD w v
let safe := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ C ∈ M, inj p (M.erase C)
let family := (E.powersetCard 10).filter fun H => ten H ∧ full (B ∪ H)
let best := family.filter fun H => (quads (B ∪ H)).card = 4
¬ ((∃ H ∈ best, ∃ K ∈ best, act H ≠ act K) ∧
∀ H ∈ best, ∀ K ∈ best, safe pos (M₀ ∪ H ∪ K) ↔ act H ≠ act K)) := by
  intro d ii raw rr le bb lin0 laws0 ok0 sm0 quad0 free0 pool tests0 hit0 count0 tri0 four0 sep0 full0 ten0 live0 act0 supp0 orig0 pos0 eq0 same0 inj0 safe0 designs0 good0
  have same {α : Type} (s : Finset α) (q p : α → Prop) (dq : DecidablePred q)
      (dp : DecidablePred p) (he : ∀ a ∈ s, q a ↔ p a) :
      @Finset.filter α q dq s = @Finset.filter α p dp s := by
    ext x
    simp only [mem_filter]
    exact and_congr_right (he x)
  have dn : (fun a b : ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ℕ) := Subsingleton.elim _ _
  have df : (fun a b : Finset ℕ => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Finset ℕ)) := Subsingleton.elim _ _
  have re : rr = r := by
    rw [← old_eq]
    funext i
    unfold rr old
    refine same _ _ _ _ _ ?_
    intro x _
    rfl
  have ll : le = L := by
    unfold le L
    rw [dn]
  have be : bb = B := by
    simp only [bb,B,ll,re,ii,I]
    rw [dn,df]
  have lw : laws0 = laws := by
    unfold laws0 laws
    refine same _ _ _ _ _ ?_
    intro F _
    rw [be,dn]
  have oe0 : ok0 = ok := by
    unfold ok0 ok
    rw [lw,dn]
  have el : lin0 = lin := by
    funext U w
    unfold lin0 lin
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ U <;> simp only [hx,ite_true,ite_false]
  have sm : sm0 = small := by
    unfold sm0 small
    rw [be]
    rfl
  have qu : quad0 = quads := by
    funext M
    unfold quad0 quads
    refine same _ _ _ _ _ ?_
    intro G _
    rw [el]
    rfl
  have fr : free0 = free := by
    unfold free0 free
    rw [qu]
  have ee : pool = E := by
    unfold pool E
    refine same _ _ _ _ _ ?_
    intro C _
    rw [sm,oe0,fr,be,df]
  have ts : tests0 = tests := by
    unfold tests0 tests
    refine same _ _ _ _ _ ?_
    intro t _
    rw [dn]
  have hh : hit0 = hit := by
    funext V t
    obtain ⟨x,y,z,w⟩ := t
    by_cases he : x = z <;> simp only [hit0,hit,he,ite_true,ite_false]
  have cc : count0 = count := by
    funext V t
    unfold count0 count
    apply congrArg Finset.card
    refine same _ _ _ _ _ ?_
    intro C _
    rw [hh]
  have th : tri0 = three := by
    unfold tri0 three
    rw [ts,cc]
  have fo : four0 = F.four := by
    unfold four0 F.four
    rw [ts,cc]
  have se : sep0 = sep := by
    unfold sep0 sep
    rw [th,fo]
  have fu : full0 = fullRank := by
    unfold full0 fullRank
    rw [el]
    rfl
  have te : ten0 = ten := by
    unfold ten0 ten
    rw [ee,se,be,df]

  have lv : live0 = live := by
    unfold live0 live
    rw [be,el]
  have ae : act0 = act := by
    funext A
    unfold act0 act
    refine same _ _ _ _ _ ?_
    intro x _
    rw [lv]
  have de : designs0 = designs := by
    unfold designs0 designs
    rw [ee]
    refine same _ _ _ _ _ ?_
    intro x _
    rw [te,fu,be,df]
  have ge : good0 = good := by
    unfold good0 good
    rw [de]
    refine same _ _ _ _ _ ?_
    intro x _
    rw [qu,be,df]
  have se0 : supp0 = supplement := by
    unfold supp0
    rw [df,dn]
    exact supplement_ok
  have mo : orig0 = original := by
    unfold orig0 original
    rw [be,se0,df]
  intro h
  rw [ge,ae,mo,df] at h
  have hs := (h.2 other (other_good fits) (sample 5) sample_good).mpr distinct
  have hh : same0 (allRows.erase (r 27)) (sig 0) (sig 1) := by
    unfold same0
    rw [el]
    exact ok_signal
  have hpo : pos0 (sig 0) := fun x hx => Int.cast_pos.mpr
    (checked_pos x (List.mem_range.mpr (mem_range.mp hx))).1
  have hpv : pos0 (sig 1) := fun x hx => Int.cast_pos.mpr
    (checked_pos x (List.mem_range.mpr (mem_range.mp hx))).2
  have hn := hs (r 27) erased_mem
  unfold inj0 at hn
  rw [df] at hn
  exact differs (hn _ _ hpo hpv hh 0 (by decide))
end OY3

theorem Conjectures.Cuts.Refute0558c5816353a667357cfe27 : ¬ (open scoped Classical in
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
let E := D.powerset.filter fun C => small C ∧ ok C ∧ free (insert C B)
let tests := (D ×ˢ D ×ˢ D ×ˢ D).filter fun t =>
  let (x,y,z,u) := t
  (x = z ∧ y < u ∧ x ≠ y ∧ x ≠ u) ∨ (x < y ∧ z < u ∧ ({x,y,z,u} : Finset ℕ).card = 4)
let hit := fun (C : Finset ℕ) (t : ℕ × ℕ × ℕ × ℕ) =>
  let (x,y,z,u) := t
  (x ∈ C ↔ y ∉ C) ∧ (if x = z then (x ∈ C ↔ u ∉ C) else (z ∈ C ↔ u ∈ C))
let count := fun (M : Finset (Finset ℕ)) (t : ℕ × ℕ × ℕ × ℕ) => (M.filter fun C => hit C t).card
let three := fun M => ∀ t ∈ tests, t.1 = t.2.2.1 → 2 ≤ count M t
let four := fun M => ∀ t ∈ tests, t.1 ≠ t.2.2.1 → 2 ≤ count M t
let sep := fun M => three M ∧ four M
let full := fun M : Finset (Finset ℕ) =>
  ∀ d : ℕ → ℝ, (∀ C ∈ M, lin C d = 0) → ∀ x ∈ D, d x = 0
let ten := fun H : Finset (Finset ℕ) => H ⊆ E ∧ H.card = 10 ∧ sep (B ∪ H)
let live := fun C => ∃ d : ℕ → ℝ, (∀ U ∈ B, lin U d = 0) ∧ lin C d ≠ 0
let act := fun H : Finset (Finset ℕ) => H.filter live
let H₀ : Finset (Finset ℕ) := {{12,142},{80,86,90},{83,119,132},{0,17,30,63,135,141},{124,126,169},{46,121,131,164},{55,134,148},{83,91,135,139,158},{0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170},{164,165},{21,34,35,63,67,76,78,85,89,99,158,160},{37,43}}
let M₀ := B ∪ H₀
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
let inj := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → same M w v → eqD w v
let safe := fun (p : (ℕ → ℝ) → Prop) (M : Finset (Finset ℕ)) =>
  ∀ C ∈ M, inj p (M.erase C)
let family := (E.powersetCard 10).filter fun H => ten H ∧ full (B ∪ H)
let best := family.filter fun H => (quads (B ∪ H)).card = 4
(∃ H ∈ best, ∃ K ∈ best, act H ≠ act K) ∧
∀ H ∈ best, ∀ K ∈ best, safe pos (M₀ ∪ H ∪ K) ↔ act H ≠ act K) := by
  exact OY3.negative
end
