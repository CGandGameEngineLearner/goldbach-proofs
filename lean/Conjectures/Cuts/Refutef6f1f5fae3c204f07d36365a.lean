import Mathlib
import Conjectures.TriangleLogSaving.Ka01
import Conjectures.TriangleLogSaving.Kb03.Mask

/- SPDX-License-Identifier: Apache-2.0
An obstruction for phase measurements at fixed total mass.
A dependence modulo constants suffices after bisecting a set of rows.
We reuse the general signed rank lemmas of KA01 and the JD05 frame
imported by KB03. -/
namespace UnitAmbiguity
open Finset Filter Topology BalancedBand
noncomputable section

def Allowed (D : Finset ℕ) (w : Signal) :=
  ((∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card) ∧ ∑ x ∈ D,w x = 1

def Blind (D : Finset ℕ) (a : ℕ → Finset ℕ) (J : Finset ℕ) :=
  ∃ w v : Signal, Allowed D w ∧ Allowed D v ∧ ¬ (∀ x ∈ D, w x = v x) ∧
    ∀ i ∈ J, read D (a i) w ^ 2 = read D (a i) v ^ 2

variable {D I J : Finset ℕ} {a : ℕ → Finset ℕ}

lemma normalize {w : Signal} (big : 3 ≤ D.card) (hw : ∀ x ∈ D,0 < w x)
    {s : ℝ} (hs : 0 < s) (eq : ∑ x ∈ D, w x = s) : Allowed D (s⁻¹ • w) := by
  have pos (x) (hx : x ∈ D) : 0 < (s⁻¹ • w) x := mul_pos (by positivity) (hw x hx)
  refine ⟨⟨fun x hx => (pos x hx).le,?_⟩,?_⟩
  · rw [filter_true_of_mem pos]
    exact big
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,eq,inv_mul_cancel₀ hs.ne']

lemma perturb {m d : Signal} (big : 3 ≤ D.card) (hm : ∀ x ∈ D,0 < m x)
    (zero : ∑ x ∈ D,d x = 0) (nz : ∃ x ∈ D,d x ≠ 0)
    (rows : ∀ i ∈ I,read D (a i) m = 0 ∨ read D (a i) d = 0) :
    Blind D a I := by
  let s := ∑ x ∈ D, m x
  have hs : 0 < s := sum_pos hm (card_pos.mp (by omega))
  have small (v : Signal) : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ D,0 < (m + t • v) x := by
    refine D.eventually_all.mpr fun x hx => ?_
    have c : ContinuousAt (fun t : ℝ => (m + t • v) x) 0 := by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      fun_prop
    exact continuousAt_const.eventually_lt c (by simpa using hm _ hx)
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ (∀ x ∈ D,0 < (m + t • d) x) ∧
      ∀ x ∈ D,0 < (m + t • (-d)) x :=
    Eventually.and self_mem_nhdsWithin (((small d).and (small (-d))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,p,q⟩ := ev.exists
  refine ⟨_,_,normalize big p hs ?_,normalize big q hs ?_,?_,?_⟩
  · simp [s,sum_add_distrib,← mul_sum,zero]
  · simp [s,sum_add_distrib,sum_neg_distrib,← mul_sum,zero]
  · obtain ⟨x,hx,nx⟩ := nz
    intro bad
    have e := bad x hx
    simp only [Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul,mul_neg] at e
    have k := mul_left_cancel₀ (inv_ne_zero hs.ne') e
    exact (mul_ne_zero ht.ne' nx) (by linarith)
  intro i hi
  have neg : read D (a i) (-d) = -read D (a i) d := by simpa using read_mul D (a i) d (-1)
  rw [read_mul,read_mul,read_add,read_add,read_mul,read_mul,neg]
  rcases rows i hi with h|h <;> rw [h] <;> ring

theorem dependency {m : Signal} {c : ℕ → ℝ} {r : ℕ} (big : 3 ≤ D.card)
    (hm : ∀ x ∈ D,0 < m x) (size : J.card < D.card)
    (bal : ∀ i ∈ I, i ∉ J → read D (a i) m = 0)
    (hr : r ∈ J) (cr : c r ≠ 0)
    (rel : ∀ d : Signal, ∑ x ∈ D, d x = 0 → ∑ i ∈ J, c i * read D (a i) d = 0) :
    Blind D a I := by
  obtain ⟨b,hb⟩ : ∃ b, b ∉ J := Infinite.exists_notMem_finset J
  let a' := fun i => if i = b then ∅ else a i
  have sub : (insert b (J.erase r)).card < D.card := by
    have bound := card_insert_le b (J.erase r)
    have eq := card_erase_add_one hr
    omega
  obtain ⟨d,nz,null⟩ := kernel a' sub
  have z := null b (mem_insert_self ..)
  have zero : ∑ x ∈ D,d x = 0 := by simpa [a',BalancedBand.read] using z
  have rest (i) (hi : i ∈ J) (ne : i ≠ r) : read D (a i) d = 0 := by
    have u := null i (mem_insert_of_mem (mem_erase.mpr ⟨ne,hi⟩))
    simpa [a',show i ≠ b from fun e => hb (e ▸ hi)] using u
  have t := rel d zero
  rw [sum_eq_single_of_mem r hr (fun i hi ne => by rw [rest i hi ne,mul_zero])] at t
  apply perturb big hm zero nz
  intro i hi
  by_cases hj : i ∈ J
  · right
    rcases eq_or_ne i r with rfl|ne
    · exact (mul_eq_zero.mp t).resolve_left cr
    exact rest i hj ne
  exact Or.inl (bal i hi hj)


def mix (x y z : ℕ) (s t : ℝ) : Signal := fun i =>
  (if i = x then s else 0) + (if i = y then t else 0) + (if i = z then 1/4 else 0)

lemma mix_sum (U : Finset ℕ) (x y z : ℕ) (s t : ℝ) :
    ∑ i ∈ U, mix x y z s t i =
      (if x ∈ U then s else 0) + (if y ∈ U then t else 0) + (if z ∈ U then 1/4 else 0) := by
  simp only [mix,sum_add_distrib,sum_ite_eq']

lemma mass3 {x y z : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (u : s + t = 3/4) : Allowed D (mix x y z s t) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i _
    unfold mix
    split_ifs <;> positivity
  · have sub : ({x,y,z} : Finset ℕ) ⊆ D.filter (fun i => 0 < mix x y z s t i) := by
      simp [insert_subset_iff,hx,hy,hz,mix,xy,xz,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz,hs,ht]
    simpa [xy,xz,yz] using card_le_card sub
  rw [mix_sum,ite_eq_left hx,ite_eq_left hy,ite_eq_left hz,u]
  norm_num

theorem triple {x y z : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (together : ∀ i ∈ I, (x ∈ a i ↔ y ∈ a i) ∨ (x ∈ a i ↔ z ∈ a i)) :
    Blind D a I := by
  have p := mass3 hx hy hz xy xz yz (s:=3/8) (t:=3/8) (by norm_num) (by norm_num) (by norm_num)
  have q := mass3 hx hy hz xy xz yz (s:=1/8) (t:=5/8) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨_,_,p,q,fun eq => ?_,?_⟩
  · have neq := eq x hx
    norm_num [mix,xy,xz] at neq
  intro i hi
  rw [BalancedBand.read,BalancedBand.read,p.2,q.2,mix_sum,mix_sum]
  rcases together i hi with h|h <;> simp only [h] <;> split_ifs <;> norm_num

end
end UnitAmbiguity

/- There is a very sparse integral dependence on the constant-mass
slice. Two positive bisections cover 187 parent pairs, and sixteen
more pairs have explicit three-point witnesses. -/
namespace TwoErasure
open Finset Extra BalancedBand UnitAmbiguity
open JRSeven (D)

def word : ℕ :=
  613728663480200217811845093888501143080144122143525944669013264836292169271697950550092123829215252437729708381712531918763986170295944438385020047790535984207

def wt (i : ℕ) : ℤ := (((word >>> (3*i)) % 8 : ℕ) : ℤ) - 4

lemma at_point : ∀ x ∈ D, ∑ i ∈ points x,wt i = 0 := by decide +kernel

lemma relation (d : Signal) (zero : ∑ x ∈ D, d x = 0) :
    ∑ i ∈ I,(wt i : ℝ) * BalancedBand.read D (R i) d = 0 := by
  have expand (i : ℕ) : (wt i : ℝ) * BalancedBand.read D (R i) d =
      ∑ x ∈ D, (if hit x i then (wt i : ℝ) else 0) * (-2*d x) := by
    rw [BalancedBand.read,zero,R,sum_filter]
    simp only [ite_mul,zero_mul,← sum_filter,← mul_sum,sub_eq_neg_add,add_zero]
    ring
  simp_rw [expand]
  rw [sum_comm]
  apply sum_eq_zero
  intro x hx
  rw [← sum_mul,← sum_filter]
  have t : ∑ i ∈ traceCol x,(wt i : ℝ) = 0 := by
    rw [point_eq hx]
    exact_mod_cast at_point x hx
  exact mul_eq_zero.mpr (.inl t)

def group : Finset ℕ := {4,6,7,8,9,10,11,12,13,14,15,16,17,18,20,21,23,25,26,27}

def bisect (b : Bool) : Finset ℕ :=
  if b then {12,13,25,35} else {7,35,97,148}

def mass (b : Bool) (x : ℕ) : ℕ :=
  1 + if b then
    match x with
    | 51 => 287
    | 65 => 136
    | 57 => 137
    | 77 => 151
    | _ => 0
  else
    match x with
    | 77 => 177
    | 51 => 15
    | 63 => 13
    | 55 => 14
    | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma setup : group ⊆ range 28 ∧ (∀ i ∈ group, wt i = 0) ∧
    ∀ b : Bool, bisect b ⊆ I ∧ (bisect b).card = 4 ∧
      (∀ i ∈ bisect b, wt i = 0 ∧ (∑ x ∈ D, mass b x) =
        2 * ∑ x ∈ (rows i).toFinset, mass b x) := by decide +kernel

lemma in_frame {E : Finset ℕ} (sub : E ⊆ range 28) : E ⊆ I :=
  sub.trans (range_mono (by decide : 28 ≤ 176))

set_option maxRecDepth 4096 in
lemma covered {E : Finset ℕ} (sub : E ⊆ group) (size : E.card = 2) {b}
    (dis : Disjoint E (bisect b)) : Blind D R (I \ E) := by
  let J := I \ (E ∪ bisect b)
  let m : Signal := fun x => mass b x
  obtain ⟨inside,erased,f⟩ := setup
  obtain ⟨bi,sz,prop⟩ := f b
  have both := union_subset (in_frame (sub.trans inside)) bi
  have num : J.card < D.card := by
    unfold J
    rw [card_sdiff_of_subset both,card_union_of_disjoint dis,size,sz]
    decide
  have rest (i) (hi : i ∈ I) (out : i ∉ J) : wt i = 0 := by
    have u := by_contra fun h => out (mem_sdiff.mpr ⟨hi,h⟩)
    rcases mem_union.mp u with a|a
    · exact erased i (sub a)
    exact (prop i a).1
  have w0 : wt 0 ≠ 0 := by decide +kernel
  have ind : 0 ∈ J := by_contra (fun out => w0 (rest 0 (by decide) out))
  have pos (x) (_ : x ∈ D) : 0 < m x := by
    unfold m
    exact_mod_cast (show 0 < mass b x by unfold mass; omega)
  apply dependency (c:=fun i => (wt i : ℝ)) (by decide) pos num _ ind (by exact_mod_cast w0)
  · intro d zero
    exact (sum_subset (sdiff_subset (s:=I) (t:= E ∪ bisect b)) (fun i hi n => by
      rw [rest i hi n,Int.cast_zero,zero_mul])).trans (relation d zero)
  intro i hi out
  have a : i ∈ bisect b := by
    by_contra na
    exact out (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun h =>
      na ((mem_union.mp h).resolve_left (mem_sdiff.mp hi).2)⟩)
  rw [BalancedBand.read,sub_eq_zero]
  have t := (prop i a).2
  rw [tab (bi a)] at t
  unfold m
  exact_mod_cast t


abbrev Example := ℕ × ℕ × ℕ × ℕ × ℕ

def tests : List Example :=
  [(0,14,25,63,137),(0,20,42,81,136),(1,8,1,81,116),(1,14,25,2,137),
   (1,15,28,64,138),(2,9,13,95,154),(2,15,28,3,138),(2,16,30,69,139),
   (3,10,15,96,155),(3,16,30,7,139),(3,17,31,71,140),(5,12,21,101,149),
   (5,18,32,9,147),(17,19,31,48,71),(19,26,58,111,124),(23,24,49,40,129)]

def pair (t : Example) : Finset ℕ := {t.1,t.2.1}

def easy (x y z : ℕ) (i : ℕ) :=
  ((rb i).testBit x == (rb i).testBit y) || ((rb i).testBit x == (rb i).testBit z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
lemma checked : ∀ t ∈ tests, pair t ⊆ range 28 ∧ (pair t).card = 2 ∧
    let x := t.2.2.1
    let y := t.2.2.2.1
    let z := t.2.2.2.2
    x ∈ D ∧ y ∈ D ∧ z ∈ D ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ∀ i ∈ I, i ∉ pair t → easy x y z i = true := by decide +kernel

lemma isolated (t) (ht : t ∈ tests) : Blind D R (I \ pair t) := by
  obtain ⟨_,_,x,y,z,xy,xz,yz,ok⟩ := checked t ht
  apply UnitAmbiguity.triple x y z xy xz yz
  intro i hi
  obtain ⟨hi,n⟩ := mem_sdiff.mp hi
  have v := ok i hi n
  simp only [easy,Bool.or_eq_true,beq_iff_eq] at v
  simp only [← bit hi]
  exact v.imp (fun e => by rw [e]) (fun e => by rw [e])

def pool : Finset (Finset ℕ) :=
  ((group.powersetCard 2).filter (fun E =>
    Disjoint E (bisect false) ∨ Disjoint E (bisect true))) ∪ (tests.map pair).toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
lemma size : pool.card = 203 := by decide +kernel

lemma qualify (E) (he : E ∈ pool) :
    E ⊆ range 28 ∧ E.card = 2 ∧ Blind D R (I \ E) := by
  rcases mem_union.mp he with p|p
  · obtain ⟨a,b⟩ := mem_filter.mp p
    obtain ⟨sub,n⟩ := mem_powersetCard.mp a
    exact ⟨sub.trans setup.1,n,b.elim (covered sub n) (covered sub n)⟩
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp p)
  exact ⟨(checked t ht).1,(checked t ht).2.1,isolated t ht⟩

lemma match_all {i} (hi : i ∈ I) : OnePoint.patched i = R i := by
  rcases (show i ≤ 175 from Nat.le_of_lt_succ (mem_range.mp hi)).eq_or_lt with rfl|lt
  · rw [← tab hi]
    decide +kernel
  exact OnePoint.match_row (mem_range.mpr lt)


end TwoErasure

open TwoErasure
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem Conjectures.Cuts.Refutef6f1f5fae3c204f07d36365a : ¬ (open scoped Classical in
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
let J := Finset.range 176
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let agree := fun (H : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ U ∈ H, sq D U w = sq D U v
let same := fun w v : ℕ → ℝ => ∀ i ∈ D, w i = v i
let unit := fun w : ℕ → ℝ => good D w ∧ ∑ i ∈ D, w i = 1
let count := fun k : ℕ => ((J.powersetCard 2).filter fun E =>
  (E ∩ Finset.range 28).card = k ∧
  ∃ w v : ℕ → ℝ, unit w ∧ unit v ∧ ¬ same w v ∧ agree ((J \ E).image b) w v).card
count 0 = 10874 ∧ count 1 = 1909 ∧ count 2 = 189) := by
  classical
  intro h
  dsimp only at h
  have goal := h.2.2
  suffices 203 ≤ ((Extra.I.powersetCard 2).filter (fun E =>
      (E ∩ Finset.range 28).card = 2 ∧
      ∃ w v : BalancedBand.Signal, UnitAmbiguity.Allowed JRSeven.D w ∧
        UnitAmbiguity.Allowed JRSeven.D v ∧ ¬ (∀ i ∈ JRSeven.D, w i = v i) ∧
        ∀ U ∈ (Extra.I \ E).image OnePoint.patched,
          (∑ x ∈ JRSeven.D, if x ∈ U then -w x else w x)^2 =
          (∑ x ∈ JRSeven.D, if x ∈ U then -v x else v x)^2)).card by
    exact (show ¬(203:ℕ) ≤ 189 by decide) (this.trans_eq goal)
  apply le_trans (le_of_eq size.symm)
  apply Finset.card_le_card
  intro E he
  obtain ⟨sub,n,w,v,hw,hv,ne,eq⟩ := qualify E he
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨in_frame sub,n⟩,
    by rw [Finset.inter_eq_left.mpr sub,n],w,v,hw,hv,ne,?_⟩
  intro U hU
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hU
  rw [match_all (Finset.mem_sdiff.mp hi).1,BalancedBand.read_eq (Extra.inside i),
    BalancedBand.read_eq (Extra.inside i)]
  exact eq i hi
