import Mathlib
import Conjectures.TriangleLogSaving.Od01.Relation
import Conjectures.TriangleLogSaving.Od01.Space
import Conjectures.TriangleLogSaving.Od01.Third

/- ShapeD -/

namespace Reed
open Finset
namespace FrameShape

def sized (b i : ℕ) : Bool := decide (2 ≤ mark b i ∧ mark b i ≤ 6)
def star (b i j x : ℕ) : Bool := (code b i &&& code b j == 2 ^ x)

def test (b : ℕ) (f : Frame) : Bool :=
  decide (f.i < 175 ∧ f.j < 175 ∧ f.k < 175) &&
    (!decide (f.x < 171) ||
      (star b f.i f.j f.x && star b f.i f.k f.x && star b f.j f.k f.x &&
        sized b f.i && sized b f.j && sized b f.k))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem board0 : (frames 0).all (test 0) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem board1 : (frames 1).all (test 1) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem board2 : (frames 2).all (test 2) = true := by decide +kernel

theorem meet {b i j x : ℕ} (hb : b < 3) (hi : i ∈ I) (hj : j ∈ I) (hx : x < 171)
    (e : star b i j x = true) : row b i ∩ row b j = {x} := by
  have eq : code b i &&& code b j = 2 ^ x := beq_iff_eq.mp e
  rw [actual b hb i hi, actual b hb j hj]
  ext y
  have iff : (code b i).testBit y = true ∧ (code b j).testBit y = true ↔ y = x := by
    rw [← Bool.and_eq_true, ← Nat.testBit_and, eq, Nat.testBit_two_pow, decide_eq_true_eq,
      (eq_comm : x = y ↔ y = x)]
  rw [mem_inter, mem_cells, mem_cells, mem_singleton]
  constructor
  · exact fun h => iff.mp ⟨h.1.2,h.2.2⟩
  · intro h
    have m : y ∈ D := h.symm ▸ (show x ∈ D from mem_range.mpr hx)
    exact ⟨⟨m,(iff.mpr h).1⟩,⟨m,(iff.mpr h).2⟩⟩

theorem bound {b i : ℕ} (hb : b < 3) (hi : i ∈ I) (s : sized b i = true) :
    2 ≤ (row b i).card ∧ (row b i).card ≤ 6 := by
  rw [← (spot_ok b hb i hi).2.2]
  exact of_decide_eq_true s

end FrameShape

theorem shapeD {b : ℕ} (hb : b < 3) {f : Frame} (hf : f ∈ frames b) :
    (f.i ∈ I ∧ f.j ∈ I ∧ f.k ∈ I) ∧
    (f.x < 171 → (row b f.i ∩ row b f.j = {f.x}) ∧
      (row b f.i ∩ row b f.k = {f.x}) ∧ (row b f.j ∩ row b f.k = {f.x}) ∧
      (2 ≤ (row b f.i).card ∧ (row b f.i).card ≤ 6) ∧
      (2 ≤ (row b f.j).card ∧ (row b f.j).card ≤ 6) ∧
      (2 ≤ (row b f.k).card ∧ (row b f.k).card ≤ 6)) := by
  have h : (frames b).all (FrameShape.test b) = true := by
    interval_cases b
    · exact FrameShape.board0
    · exact FrameShape.board1
    · exact FrameShape.board2
  have e := List.all_eq_true.mp h f hf
  simp only [FrameShape.test, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at e
  have hi : f.i ∈ I := mem_range.mpr e.1.1
  have hj : f.j ∈ I := mem_range.mpr e.1.2.1
  have hk : f.k ∈ I := mem_range.mpr e.1.2.2
  refine ⟨⟨hi,hj,hk⟩, ?_⟩
  intro hx
  have r := e.2.resolve_left (by simp [hx])
  obtain ⟨⟨⟨⟨⟨a,b'⟩,c⟩,u⟩,v⟩,w⟩ := r
  exact ⟨FrameShape.meet hb hi hj hx a, FrameShape.meet hb hi hk hx b',
    FrameShape.meet hb hj hk hx c, FrameShape.bound hb hi u,
    FrameShape.bound hb hj v, FrameShape.bound hb hk w⟩
end Reed

/- DriftD -/

namespace Reed
open Finset

namespace DriftCheck

def tot (f : Frame) (l : List ℕ) := (l.map (valD f)).sum

def test (b : ℕ) (f : Frame) : Bool :=
  (tot f (List.range 171) == 171 * 131072) && decide (f.i < 175) &&
  (tot f (spots b f.i) != mark b f.i * 131072) &&
  (List.range 175).all fun i =>
    i == f.i || i == f.j || i == f.k || tot f (spots b i) == mark b i * 131072

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem board0 : (frames 0).all (test 0) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem board1 : (frames 1).all (test 1) = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem board2 : (frames 2).all (test 2) = true := by decide +kernel

theorem fold {l : List ℕ} (nd : l.Nodup) (f : Frame) :
    ∑ x ∈ l.toFinset, drift f x = (tot f l : ℝ) - (l.length : ℝ) * 131072 := by
  unfold tot
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons, sum_insert (mt List.mem_toFinset.mp hx), ih hl]
    simp only [drift, List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_one]
    ring

theorem signed {C : Finset ℕ} (hc : C ⊆ D) (w : ℕ → ℝ) :
    lin C w = (∑ x ∈ D, w x) - 2 * ∑ x ∈ C, w x := by
  have h : D.filter (fun x => x ∈ C) = C := by
    ext x
    rw [mem_filter]
    exact ⟨And.right, fun hx => ⟨hc hx,hx⟩⟩
  have aux : (∑ x ∈ D, if x ∈ C then w x else 0) = ∑ x ∈ C, w x := by
    rw [← sum_filter, h]
  unfold lin
  rw [← aux, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro x hx
  split <;> ring

theorem ceq (a b : ℕ) : (a : ℝ) = (b : ℝ) * 131072 ↔ a = b * 131072 := by
  norm_cast

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem clean {b : ℕ} (hb : b < 3) {f : Frame} (pass : test b f = true) :
    (∑ x ∈ D, drift f x) = 0 ∧ homogeneous (row b) {f.i,f.j,f.k} (drift f) ∧
      lin (row b f.i) (drift f) ≠ 0 := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true] at pass
  obtain ⟨⟨⟨total,lt⟩,bad⟩,rest⟩ := pass
  have zero : (∑ x ∈ D, drift f x) = 0 := by
    rw [D, ← List.toFinset_range, fold List.nodup_range, total, List.length_range]
    norm_num
  have eq (i : ℕ) (hi : i ∈ I) :
      lin (row b i) (drift f) = 0 ↔ tot f (spots b i) = mark b i * 131072 := by
    obtain ⟨nd,v,_⟩ := spot_ok b hb i hi
    rw [signed (size_ok b hb i hi).1, zero, ← v, fold nd, zero_sub, neg_eq_zero,
      mul_eq_zero, or_iff_right (show (2 : ℝ) ≠ 0 by norm_num), sub_eq_zero]
    exact ceq (tot f (spots b i)) (mark b i)
  refine ⟨zero, ?_, mt (eq f.i (mem_range.mpr lt)).mp bad⟩
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have hs := rest i (mem_range.mp hi)
  simp only [mem_insert, mem_singleton] at hn
  apply (eq i hi).mpr
  exact hs.resolve_left (fun h => hn (or_assoc.mp h))

end DriftCheck

theorem drift_ok {b : ℕ} (hb : b < 3) {f : Frame} (hf : f ∈ frames b) :
    (∑ x ∈ D, drift f x) = 0 ∧ homogeneous (row b) {f.i,f.j,f.k} (drift f) ∧
      lin (row b f.i) (drift f) ≠ 0 := by
  have h : (frames b).all (DriftCheck.test b) = true := by
    interval_cases b
    · exact DriftCheck.board0
    · exact DriftCheck.board1
    · exact DriftCheck.board2
  exact DriftCheck.clean hb (List.all_eq_true.mp h f hf)

end Reed

/- RankCases -/

namespace Reed
open Finset
namespace RankCases

def read (v x : ℕ) : ℕ := (v >>> (8 * x)) % 256
noncomputable def vector (v x : ℕ) : ℝ := (read v x : ℝ) - 128
def zeroSum (v : ℕ) (l : List ℕ) : Bool := (l.map (read v)).sum == l.length * 128

def altered (i j : ℕ) (p q : List ℕ) (k : ℕ) : List ℕ :=
  if k = i then p else if k = j then q else spots 0 k

def verify (i j u : ℕ) (p q : List ℕ) (a b x v : ℕ) : Bool :=
  decide (a < 175 ∧ b < 175 ∧ a ≠ b ∧ x < 171) &&
  decide p.Nodup && decide q.Nodup && decide (p.toFinset = cells u) &&
  decide (q.toFinset = ((spots 0 i).toFinset ∪ (spots 0 j).toFinset) \ cells u) &&
  (read v x != 128) && zeroSum v (List.range 171) &&
  (List.range 175).all fun k => k == a || k == b || zeroSum v (altered i j p q k)

theorem total {v : ℕ} {l : List ℕ} (nd : l.Nodup) (h : zeroSum v l = true) :
    ∑ i ∈ l.toFinset, vector v i = 0 := by
  have eq : (l.map (read v)).sum = l.length * 128 := beq_iff_eq.mp h
  have aux (s : List ℕ) (ns : s.Nodup) :
      ∑ i ∈ s.toFinset, vector v i = ((s.map (read v)).sum : ℝ) - (s.length : ℝ) * 128 := by
    induction s with
    | nil => simp
    | cons a s ih =>
      obtain ⟨ha,hs⟩ := List.nodup_cons.mp ns
      rw [List.toFinset_cons, sum_insert (mt List.mem_toFinset.mp ha), ih hs]
      simp only [vector,List.map_cons,List.sum_cons,Nat.cast_add,List.length_cons,Nat.cast_one]
      ring
  rw [aux l nd,eq]
  push_cast
  ring

theorem reject {i j u : ℕ} {p q : List ℕ} {a b x v : ℕ}
    (hf : fits i j (cells u)) (test : verify i j u p q a b x v = true) : False := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,beq_iff_eq] at test
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,hb,ne,hx⟩,pn⟩,qn⟩,ep⟩,eq⟩,nonzero⟩,s⟩,z⟩ := test
  obtain ⟨hi,hj,_,_,_,_,_,_,joint'⟩ := hf
  have old_ok (k : ℕ) (hk : k ∈ I) : (spots 0 k).Nodup ∧ (spots 0 k).toFinset = old k :=
    ⟨(spot_ok 0 (by decide) k hk).1,(spot_ok 0 (by decide) k hk).2.1⟩
  rw [(old_ok i (mem_range.mpr (mem_Ico.mp hi).2)).2,
    (old_ok j (mem_range.mpr (mem_Ico.mp hj).2)).2] at eq
  have value (k : ℕ) (hk : k ∈ I) : (altered i j p q k).Nodup ∧
      (altered i j p q k).toFinset = amend i j (cells u) k := by
    unfold altered amend
    split_ifs
    · exact ⟨pn,ep⟩
    · exact ⟨qn,eq⟩
    · exact old_ok k hk
  have base : ∑ t ∈ D, vector v t = 0 := by
    rw [D,← List.toFinset_range]
    exact total List.nodup_range s
  have er : ({a,b} : Finset ℕ) ∈ I.powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset (mem_range.mpr ha)
      (singleton_subset_iff.mpr (mem_range.mpr hb)),card_pair ne⟩
  have lin0 (k : ℕ) (hk : k ∈ I \ ({a,b} : Finset ℕ)) :
      lin (amend i j (cells u) k) (vector v) = 0 := by
    obtain ⟨ki,out⟩ := mem_sdiff.mp hk
    simp only [mem_insert,mem_singleton] at out
    have h := (z k (mem_range.mp ki)).resolve_left out
    obtain ⟨nd,ev⟩ := value k ki
    rw [DriftCheck.signed (joint'.1.1 k ki),base,← ev,total nd h]
    ring
  have bad := joint'.2.2.1 _ er (vector v) lin0 x (mem_range.mpr hx)
  exact nonzero (by exact_mod_cast (sub_eq_zero.mp bad : (read v x : ℝ) = 128))

def vec0 : ℕ := 3057183322318289764448178961272065582215627489547143702042376041532092975705900685123353256237455903004071221705676489296170757675754861299495086554562967882924832958507815716381571776569663433371605962257603269082914828563768729171796078551316584755426198621399355017407694647738027068934104712713741807474120804462754401592428344257296369930636136132536754788390780007784976753008993932072124226688213846098048

def vec2 : ℕ := 3056492150945182559204795535514280014832333411670654017222024139050895165564312037139970311724945131401506825215152954146094690533326876685892540193436526863677844455898978415042296333600378451524681697728914364430409181257245744238731783993638999159809686295471248565346321810045649457563684274075710620293470402791887981861751292148668921985930630217560169688265016464348799425267698019332437047524916002324608

def vec3 : ℕ := 3763074309420928781261917985563507483028491159026991315416710091967048817159094542060543697391774589450236793243053467343781177451570340153356805987096671631352773993909514689967270465161833153944669293750309212117616096142020886830113707316884266324870108677436076692558014470913964578181417128125467101146650800663961743819949066139073178881202459045046870427963656893214861219356730791983812933517080382177408

def vec4 : ℕ := 3385017738567788333511335257848680764662657953783556558046597694532227831100700003087744695494477213911539421453583970835458471883485959018779214464560722512501485446488498517883805550456403162085158635831770967598892472826502414031762925231946689033440370664390769404560198459463927817955472019396129543034090147024375607579413422144577843237375371353924063869521132111989039687664023865368279944478852741365888

def vec5 : ℕ := 3259584842585715842999983666912700667300907758301773025471953162592783139438389589634447932839032833545792305071558159940757890825636298054924430705992869562349711538095064956307688869415170725778353414719360829952188322783019855997943201402487921323547471933674446214057774297221737993308589195359798323522485736279826269148691538481270374365691286690793067640640245289900407209598018071182918824544241683824768

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem pass0 : verify 33 156 16400
    [4,14] [17,39,75,76] 57 165 3 vec0 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem pass1 : verify 60 156 113336795588871485145090
    [1,14,75,76] [17,45] 57 165 3 vec0 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem pass2 : verify 109 112 21932261930451111902912816494625718272
    [15,119,124] [58,69,78,130,153] 37 119 21 vec2 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem pass3 : verify 109 112 11417981562915326981024942312352684414253170688
    [15,69,124,153] [58,78,119,130] 34 113 9 vec3 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem pass4 : verify 109 112 11417981562915326981025244544095818447698558976
    [15,58,69,78,124,153] [119,130] 29 114 15 vec4 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem pass5 : verify 110 111 935366756882550020717878311007616567333141929263104
    [73,120,152,167,169] [134,157,163,164] 30 39 29 vec5 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem pass7 : verify 159 162 1496577676626844588245643871711572008275645783080964
    [2,51,72,79,102,170] [53,57,64,101,163] 57 165 3 vec0 = true := by
  decide +kernel

end RankCases

theorem bad_rank {i j u : ℕ} (hf : fits i j (cells u)) (h : (i,j,u) ∈ survivors) :
    i = 110 ∧ j = 112 ∧ cells u = {69,73,120,130} := by
  simp only [survivors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact (RankCases.reject hf RankCases.pass0).elim
  · exact (RankCases.reject hf RankCases.pass1).elim
  · exact (RankCases.reject hf RankCases.pass2).elim
  · exact (RankCases.reject hf RankCases.pass3).elim
  · exact (RankCases.reject hf RankCases.pass4).elim
  · exact (RankCases.reject hf RankCases.pass5).elim
  · exact ⟨rfl,rfl,by decide +kernel⟩
  · exact (RankCases.reject hf RankCases.pass7).elim

end Reed
