import Mathlib
import Conjectures.TriangleLogSaving.Jz08
import Conjectures.TriangleLogSaving.Jy10

/- A rigidity theorem for a finite signed measurement system.
The tape of JD04 is from JR06 (alkaid910). JG07 and the refutation of
JG08 (fyyyaug) give the sparse label count and the extremal nine-loss
obstruction. Here repeated damage and arbitrary replacements are handled
by a weighted packing, the rank and geometry results of JZ08 and JY10,
and a charge count in a quotient of a free abelian group. -/

open Finset BalancedCuts

namespace TapeRigidity

variable {D U V A B C : Block} {H : Family}

def Sparse (D : Block) (H : Family) : Prop :=
  ∀ E ∈ H, ∀ w v : Signal,
    (∀ x ∈ D, 0 ≤ w x) → 3 ≤ (D.filter (fun i => 0 < w i)).card →
    (∀ x ∈ D, 0 ≤ v x) → 3 ≤ (D.filter (fun i => 0 < v i)).card →
    (∀ U ∈ H.erase E, read D U w ^ 2 = read D U v ^ 2) → ∀ i ∈ D, w i = v i

lemma Sparse.strict (h : Sparse D H) (size : 3 ≤ D.card) : Strict D H := by
  intro E he w v pos
  apply h E he w v (fun i hi => (pos i hi).1.le) _ (fun i hi => (pos i hi).2.le)
  · rwa [filter_true_of_mem (fun i hi => (pos i hi).2)]
  · rwa [filter_true_of_mem (fun i hi => (pos i hi).1)]

/-- Erasing one row must still leave a row isolating any specified member of a triple. -/
lemma Sparse.separate (h : Sparse D H) {E : Block} (he : E ∈ H) {x y z : ℕ}
    (xd : x ∈ D) (yd : y ∈ D) (zd : z ∈ D) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ U ∈ H.erase E, ((x ∈ U ∧ y ∉ U ∧ z ∉ U) ∨ (x ∉ U ∧ y ∈ U ∧ z ∈ U)) := by
  classical
  by_contra! no
  let w := unitAt x 1 + unitAt y 3 + unitAt z 1
  let v := unitAt x 2 + unitAt y 2 + unitAt z 1
  have support (m : Signal) (a : 0 < m x) (b : 0 < m y) (c : 0 < m z) :
      3 ≤ (D.filter (fun i => 0 < m i)).card := by
    have s : ({x,y,z} : Block) ⊆ D.filter (fun i => 0 < m i) := by
      simp [insert_subset_iff,xd,yd,zd,a,b,c]
    simpa [xy,xz,yz] using card_le_card s
  have ew : w x = 1 := by simp [w,unitAt,xy,xz]
  have ev : v x = 2 := by simp [v,unitAt,xy,xz]
  have pos (t : ℝ) (i j : ℕ) (ht : 0 ≤ t) : 0 ≤ unitAt i t j := by
    unfold unitAt
    split <;> first | exact ht | exact le_rfl
  have same : ∀ U ∈ H.erase E, read D U w ^ 2 = read D U v ^ 2 := by
    intro U hu
    have miss := no U hu
    simp only [w,v,read_add,pulse xd,pulse yd,pulse zd]
    by_cases a : x ∈ U <;> by_cases b : y ∈ U <;> by_cases c : z ∈ U <;>
      simp [a,b,c] at miss <;> norm_num [a,b,c]
  have hh := h E he w v (fun i _ => add_nonneg (add_nonneg (pos _ _ _ (by norm_num))
    (pos _ _ _ (by norm_num))) (pos _ _ _ (by norm_num))) (support w (by rw [ew];norm_num)
      (by simp [w,unitAt,xy.symm,yz]) (by simp [w,unitAt,xz.symm,yz.symm]))
    (fun i _ => add_nonneg (add_nonneg (pos _ _ _ (by norm_num))
    (pos _ _ _ (by norm_num))) (pos _ _ _ (by norm_num))) (support v (by rw [ev];norm_num)
      (by norm_num [v,unitAt,xy.symm,yz]) (by norm_num [v,unitAt,xz.symm,yz.symm])) same x xd
  norm_num [ew,ev] at hh


/-- An occupied triple with a private point in each of its members. -/
structure Fork (D : Block) (H : Family) (A B C : Block) (x : ℕ) : Prop where
  rows : A ∈ H ∧ B ∈ H ∧ C ∈ H
  top : x ∈ A ∧ x ∈ B ∧ x ∈ C
  left : ∃ a ∈ A, a ∉ B ∧ a ∉ C
  mid : ∃ b ∈ B, b ∉ A ∧ b ∉ C
  right : ∃ c ∈ C, c ∉ A ∧ c ∉ B
  thin : A.card + B.card + C.card ≤ 66

/-- Exceptional way to cross three old rows through a common point. -/
def Roof (A B C U : Block) : Prop :=
  A ∩ B ⊆ C ∧ A ∩ B ⊆ U ∧ (A \ C) ⊆ U ∧ (B \ C) ⊆ U

variable {x : ℕ}

lemma Fork.exterior (h : Fork D H A B C x) (d : D.card = 171) (small : U.card ≤ 85) :
    ¬ D ⊆ A ∪ B ∪ C ∪ U := by
  intro t
  have := card_le_card t
  have := card_union_le (A ∪ B ∪ C) U
  have := card_union_le (A ∪ B) C
  have := card_union_le A B
  have := h.thin
  omega

lemma forkSides (h : Fork D H A B C x) (d : D.card = 171) (small : U.card ≤ 85)
    (dom : H ⊆ D.powerset) (free : FourFree D H) (mem : U ∈ H)
    (meetA : (A ∩ U).Nonempty) (meetB : (B ∩ U).Nonempty) (meetC : (C ∩ U).Nonempty)
    (ua : ¬ U ⊆ A) (ub : ¬ U ⊆ B) (uc : ¬ U ⊆ C)
    (au : ¬ A ⊆ U) (bu : ¬ B ⊆ U) (cu : ¬ C ⊆ U) :
    ∃ f, JOk D {A,B,C,U} f := by
  classical
  let W : Family := {A,B,C,U}
  have wh : W ⊆ H := by simp [W,insert_subset_iff,h.rows.1,h.rows.2.1,h.rows.2.2,mem]
  have sub {S} (hs : S ∈ H) := mem_powerset.mp (dom hs)
  have abx : (A ∩ B).Nonempty := ⟨x,mem_inter.mpr ⟨h.top.1,h.top.2.1⟩⟩
  have acx : (A ∩ C).Nonempty := ⟨x,mem_inter.mpr ⟨h.top.1,h.top.2.2⟩⟩
  have bcx : (B ∩ C).Nonempty := ⟨x,mem_inter.mpr ⟨h.top.2.1,h.top.2.2⟩⟩
  have top : ∀ S ∈ W, ∀ T ∈ W, S ≠ T → (S ∩ T).Nonempty := by
    simp [W,abx,acx,bcx,meetA,meetB,meetC,inter_comm B A,inter_comm C A,
      inter_comm C B,inter_comm U A,inter_comm U B,inter_comm U C]
  obtain ⟨a,ha,ab,ac⟩ := h.left
  obtain ⟨b,hb,ba,bc⟩ := h.mid
  obtain ⟨c,hc,ca,cb⟩ := h.right
  have aB : ¬ A ⊆ B := fun e => ab (e ha)
  have aC : ¬ A ⊆ C := fun e => ac (e ha)
  have bA : ¬ B ⊆ A := fun e => ba (e hb)
  have bC : ¬ B ⊆ C := fun e => bc (e hb)
  have cA : ¬ C ⊆ A := fun e => ca (e hc)
  have cB : ¬ C ⊆ B := fun e => cb (e hc)
  have sep : ∀ S ∈ W, ∀ T ∈ W, S ≠ T → ¬ S ⊆ T := by
    simp [W,aB,aC,bA,bC,cA,cB,ua,ub,uc,au,bu,cu]
  have out := h.exterior d small
  obtain ⟨t,ht⟩ := sdiff_nonempty.mpr out
  simp only [mem_sdiff, mem_union, not_or] at ht
  have away : ∀ S ∈ W, t ∉ S := by
    simpa [W] using And.intro ht.2.1.1.1 (And.intro ht.2.1.1.2 (And.intro ht.2.1.2 ht.2.2))
  have cr : JCross D W := by
    intro S hs T ht' st k r
    obtain ⟨s,hs'⟩ := sdiff_nonempty.mpr (sep S hs T ht' st)
    obtain ⟨q,hq⟩ := sdiff_nonempty.mpr (sep T ht' S hs st.symm)
    obtain ⟨si,so⟩ := mem_sdiff.mp hs'
    obtain ⟨qi,qo⟩ := mem_sdiff.mp hq
    cases k <;> cases r
    · exact ⟨t,ht.1,by simp [jyHit,away S hs],by simp [jyHit,away T ht']⟩
    · exact ⟨q,sub (wh ht') qi,by simp [jyHit,qo],by simp [jyHit,qi]⟩
    · exact ⟨s,sub (wh hs) si,by simp [jyHit,si],by simp [jyHit,so]⟩
    · obtain ⟨x,hx⟩ := top S hs T ht' st
      obtain ⟨l,r⟩ := mem_inter.mp hx
      exact ⟨x,sub (wh hs) l,by simp [jyHit,l],by simp [jyHit,r]⟩
  apply jyLocal D W (wh.trans dom) cr _ W (Subset.refl _)
  · have ne {S T : Block} (a : ¬ S ⊆ T) : S ≠ T := fun e => a e.subset
    simp [W,ne aB,ne aC,ne bC,ne au,ne bu,ne cu]
  · rintro ⟨F,hF,n,r⟩
    exact free ⟨F,mem_powerset.mpr ((mem_powerset.mp hF).trans wh),n,r⟩

def vote (r s : Bool) := if r = s then (1:ℕ) else 0

/-- The finite part of the four-row argument. At the common point and its
opposite exactly two sides must be chosen each way. The three private points
exclude the orientation selecting the new side. -/
lemma votes : ∀ a b c v qa qb qc qt : Bool,
    vote true a + vote true b + vote true c + vote true v ≤ 2 →
    vote false a + vote false b + vote false c + vote qt v ≤ 2 →
    vote true a + vote false b + vote false c + vote qa v ≤ 2 →
    vote false a + vote true b + vote false c + vote qb v ≤ 2 →
    vote false a + vote false b + vote true c + vote qc v ≤ 2 →
    (a = true ∧ b = true ∧ c = false ∧ v = false) ∨
    (b = true ∧ c = true ∧ a = false ∧ v = false) ∨
    (c = true ∧ a = true ∧ b = false ∧ v = false) := by decide +kernel

lemma roof_of_vote (a : A ⊆ D) (b : B ⊆ D)
    (v : ∀ t ∈ D, vote (decide (t ∈ A)) true + vote (decide (t ∈ B)) true +
      vote (decide (t ∈ C)) false + vote (decide (t ∈ U)) false ≤ 2) : Roof A B C U := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨l,r⟩ := mem_inter.mp hi
    by_contra hc
    have := v i (a l)
    simp [vote,l,r,hc] at this
    omega
  · intro i hi
    obtain ⟨l,r⟩ := mem_inter.mp hi
    by_contra hu
    have := v i (a l)
    simp [vote,l,r,hu] at this
    omega
  · intro i hi
    obtain ⟨l,r⟩ := mem_sdiff.mp hi
    by_contra hu
    have := v i (a l)
    simp [vote,l,r,hu] at this
  · intro i hi
    obtain ⟨l,r⟩ := mem_sdiff.mp hi
    by_contra hu
    have := v i (b l)
    simp [vote,l,r,hu] at this

def face (D U : Block) (x : ℕ) := if x ∈ U then U else D \ U

lemma forkRoof (h : Fork D H A B C x) (d : D.card = 171) (small : U.card ≤ 85)
    (dom : H ⊆ D.powerset) (free : FourFree D H) (mem : U ∈ H)
    (meetA : (A ∩ U).Nonempty) (meetB : (B ∩ U).Nonempty) (meetC : (C ∩ U).Nonempty)
    (ua : ¬ U ⊆ A) (ub : ¬ U ⊆ B) (uc : ¬ U ⊆ C)
    (au : ¬ A ⊆ U) (bu : ¬ B ⊆ U) (cu : ¬ C ⊆ U) :
    Roof A B C (face D U x) ∨ Roof B C A (face D U x) ∨ Roof C A B (face D U x) := by
  obtain ⟨f,ok⟩ := forkSides h d small dom free mem meetA meetB meetC ua ub uc au bu cu
  have sub {S} (hs : S ∈ H) := mem_powerset.mp (dom hs)
  obtain ⟨a,ha,ab,ac⟩ := h.left
  obtain ⟨b,hb,ba,bc⟩ := h.mid
  obtain ⟨c,hc,ca,cb⟩ := h.right
  have out := h.exterior d small
  obtain ⟨t,ht⟩ := sdiff_nonempty.mpr out
  simp only [mem_sdiff,mem_union,not_or] at ht
  have A' := sub h.rows.1
  have B' := sub h.rows.2.1
  have C' := sub h.rows.2.2
  have V0 (i : ℕ) (hi : i ∈ D) : vote (decide (i ∈ A)) (f A) +
      vote (decide (i ∈ B)) (f B) + vote (decide (i ∈ C)) (f C) +
      vote (decide (i ∈ U)) (f U) ≤ 2 := by
    have ne {S T : Block} (m : ¬ S ⊆ T) : S ≠ T := fun e => m e.subset
    have ab' : A ≠ B := fun e => ab (e ▸ ha)
    have ac' : A ≠ C := fun e => ac (e ▸ ha)
    have bc' : B ≠ C := fun e => bc (e ▸ hb)
    have test (Y : Block) : jyHit Y (f Y) i ↔ decide (i ∈ Y) = f Y := by
      cases e : f Y <;> simp [jyHit]
    have k := ok i hi
    rw [card_filter] at k
    simpa only [sum_insert,mem_insert,mem_singleton,ab',ac',bc',ne au,ne bu,ne cu,
      not_false_eq_true,or_false,sum_singleton,test,vote,← add_assoc] using k
  let u := if x ∈ U then f U else !(f U)
  have V (i : ℕ) (hi : i ∈ D) : vote (decide (i ∈ A)) (f A) +
      vote (decide (i ∈ B)) (f B) + vote (decide (i ∈ C)) (f C) +
      vote (decide (i ∈ face D U x)) u ≤ 2 := by
    have e : vote (decide (i ∈ face D U x)) u = vote (decide (i ∈ U)) (f U) := by
      by_cases top : x ∈ U
      · simp [face,u,top]
      · cases k : f U <;> by_cases m : i ∈ U <;> simp [face,u,top,m,hi,k,vote]
    rw [e]
    exact V0 i hi
  have hx : x ∈ face D U x := by
    by_cases k : x ∈ U <;> simp [face,k,A' h.top.1]
  have choices := votes (f A) (f B) (f C) u
    (decide (a ∈ face D U x)) (decide (b ∈ face D U x))
    (decide (c ∈ face D U x)) (decide (t ∈ face D U x))
    (by simpa [h.top.1,h.top.2.1,h.top.2.2,hx] using V x (A' h.top.1))
    (by simpa [ht.2.1.1.1,ht.2.1.1.2,ht.2.1.2] using V t ht.1)
    (by simpa [ha,ab,ac] using V a (A' ha))
    (by simpa [hb,ba,bc] using V b (B' hb))
    (by simpa [hc,ca,cb] using V c (C' hc))
  rcases choices with ⟨fa,fb,fc,fu⟩|⟨fb,fc,fa,fu⟩|⟨fc,fa,fb,fu⟩
  · exact Or.inl (roof_of_vote A' B' (by simpa only [fa,fb,fc,fu] using V))
  · right; left
    apply roof_of_vote B' C'
    intro i hi
    have k := V i hi
    rw [fa,fb,fc,fu] at k
    omega
  · right; right
    apply roof_of_vote C' A'
    intro i hi
    have k := V i hi
    rw [fa,fb,fc,fu] at k
    omega


/-- If two directions have private points outside the new cut,
the third is comparable to the cut unless the cut lies in one of the other two. -/
lemma forkSmall (h : Fork D H A B C x) (d : D.card = 171) (small : U.card ≤ 85)
    (dom : H ⊆ D.powerset) (free : FourFree D H) (mem : U ∈ H) (hx : x ∈ U)
    (l : ∃ b ∈ B, b ∉ A ∧ b ∉ C ∧ b ∉ U)
    (r : ∃ c ∈ C, c ∉ A ∧ c ∉ B ∧ c ∉ U) :
    U ⊆ A ∨ A ⊆ U ∨ U ⊆ B ∨ U ⊆ C := by
  by_contra! no
  obtain ⟨b,hb,ba,bc,bv⟩ := l
  obtain ⟨c,hc,ca,cb,cv⟩ := r
  have z := forkRoof h d small dom free mem
    ⟨x,mem_inter.mpr ⟨h.top.1,hx⟩⟩ ⟨x,mem_inter.mpr ⟨h.top.2.1,hx⟩⟩
    ⟨x,mem_inter.mpr ⟨h.top.2.2,hx⟩⟩ no.1 no.2.2.1 no.2.2.2 no.2.1
    (fun h => bv (h hb)) (fun h => cv (h hc))
  rw [show face D U x = U by simp [face,hx]] at z
  rcases z with s|s|s
  · exact bv (s.2.2.2 (mem_sdiff.mpr ⟨hb,bc⟩))
  · exact bv (s.2.2.1 (mem_sdiff.mpr ⟨hb,ba⟩))
  · exact cv (s.2.2.1 (mem_sdiff.mpr ⟨hc,cb⟩))

end TapeRigidity

namespace TapeRigidity

/-- Points, rows, parent rows, child rows and the two-element rows. -/
def pts := range 171
def rows := range 175
def par := range 28
def kids := Ico 28 175
def pairs := Ico 28 84
def owner (i : ℕ) := i % 28
def below (p : ℕ) := kids.filter fun i => owner i = p

def tape : ℕ := 44828133989530488373263082299836426084311983731031720275328120302016306649887866777064797597114316820747537550718859974748651730371454182424207614336774313020739855768786701788042274285836511586249677956376761496480060089294351973462150824699349763210653111723466436092959943511108255679061022551358114317859170307996577861333750629210046290692591432987926870701447697380811336519077246601056929021531724319467166391936302803717269921935057762170165026215325762561145272574695332644195857479593241363093247507621644765769039545557802380721683805234597234039131129095648503627302729232474889356612310787196624037070443177108119770908294007561420873114902211618181891681068794951341668512469342516562939243215973569273528518728430362225865036876555473953115478047423822162674514496420028030862025787778299054804416208262304726861844074259297984219520263925888306915494207442645775711424153701234038446937798594497877781556085572340350760892699694938635930432537284344543211031301570975885567929675517231309286934934390924007144684105444363657685503082820887700544988426310807581674169723132806043992972910539236568024472651134552850884209341653740586582047433974221363063763875847814845473740691062262759191614658907870086103571250642941790162862518893603804989739795875702389367766275062457878414869504118152704149646440608715851557268969095214491016935080761491705759049135823252847311666960084879096292191649468695193918569376268250310370390368379975488006813584996365933822695625762831250855074244176495443809388583210017664099353784900714571585226838187532916729544610465003033042296124029289335042181777027903612933167533852152142737786944017469168649524933930882116974639605692397848239749525615058735551955573581252277587014592242888114026459915893169721502494891351877686572266472881969251455626696386716190836547569749423087267151550471806861196196348130070895047479666732313809581074261188526632594929799047401486841308872038373459394898453917307162102371340434362328338789324106251891376198132367360910714145123028589385371866515536734893771223003247534709439408983061160675123431922714873340859555393261279487847238375344977805249864331238927401843707184532476898648795857350079951691293399818635091085555313585278057127754914931803196992423507573591436125319985257948920317553095817061424184443028654646546223881949153723972656675122408686316575895224461038672191582977604849802991671193577781971118541134844958040063807128934934621182370978308105806132347649

/-- Transpose of the input. The row lists below are verified against the tape. -/
def entries (i : ℕ) : List ℕ := ([
    [0, 6, 7, 11, 19, 34, 41, 42, 60, 63, 89, 91, 107, 111, 112, 113, 114, 137, 150, 151], [1, 8, 11, 12, 20, 25, 35, 43, 63, 64, 92, 93, 94, 103, 113, 115, 138, 151, 152, 160, 162], [0, 2, 12, 14, 22, 28, 36, 45, 64, 69, 78, 95, 97, 104, 115, 116, 118, 139, 152, 154],
    [1, 3, 14, 24, 30, 37, 46, 54, 69, 71, 79, 96, 99, 105, 116, 119, 121, 140, 154, 155, 161, 166], [2, 4, 18, 26, 31, 38, 47, 71, 82, 98, 100, 108, 119, 120, 121, 122, 155, 158, 167, 169], [3, 5, 7, 18, 27, 32, 39, 50, 73, 76, 83, 101, 102, 109, 120, 123, 125, 134, 149, 158],
    [4, 5, 6, 8, 29, 33, 40, 52, 60, 73, 76, 87, 90, 106, 110, 112, 123, 131, 136, 149, 150], [8, 9, 27, 53, 58, 64, 66, 77, 80, 88, 101, 115, 124, 132, 146, 153, 159, 160], [0, 10, 29, 53, 55, 59, 67, 69, 77, 80, 81, 90, 116, 118, 126, 135, 148, 153],
    [1, 13, 19, 44, 55, 56, 68, 80, 81, 84, 91, 119, 127, 141, 153, 161, 166], [2, 15, 20, 48, 55, 56, 61, 70, 81, 84, 85, 92, 120, 128, 142, 167, 169], [3, 5, 16, 17, 49, 56, 61, 72, 73, 84, 85, 86, 95, 123, 129, 143, 147],
    [4, 21, 24, 51, 60, 61, 65, 72, 74, 85, 86, 88, 96, 112, 130, 144, 159, 163], [7, 23, 26, 53, 57, 62, 63, 65, 75, 77, 86, 88, 98, 113, 133, 145, 159], [23, 25, 29, 33, 39, 40, 50, 67, 78, 90, 97, 104, 126, 127, 131, 134, 156, 157],
    [9, 19, 28, 33, 34, 42, 52, 68, 79, 91, 99, 105, 114, 117, 127, 128, 136, 157], [10, 20, 25, 30, 34, 35, 41, 70, 82, 92, 100, 108, 117, 128, 129, 137, 162, 164], [13, 22, 28, 31, 35, 36, 43, 72, 83, 95, 102, 109, 118, 129, 130, 138, 164, 165],
    [15, 24, 30, 32, 36, 37, 45, 54, 65, 87, 96, 106, 110, 130, 133, 139, 165, 168], [17, 26, 31, 37, 38, 40, 46, 75, 89, 98, 107, 111, 122, 124, 133, 140, 168, 170], [21, 27, 32, 38, 39, 42, 47, 93, 94, 101, 103, 124, 125, 126, 146, 147, 156, 170],
    [21, 44, 52, 59, 62, 75, 76, 93, 94, 103, 117, 135, 136, 145, 148, 149, 162], [6, 22, 23, 41, 44, 48, 66, 78, 97, 104, 132, 137, 141, 146, 150, 161, 164, 166], [9, 11, 43, 48, 49, 54, 67, 79, 99, 105, 135, 138, 142, 148, 151, 165, 167, 169],
    [10, 12, 16, 45, 49, 51, 68, 82, 100, 108, 122, 139, 141, 143, 152, 168], [13, 14, 46, 51, 57, 70, 74, 83, 102, 109, 125, 140, 142, 144, 154, 163, 170], [15, 16, 47, 57, 58, 62, 71, 87, 106, 110, 121, 131, 143, 145, 147, 155, 156],
    [17, 18, 50, 58, 59, 66, 74, 89, 107, 111, 114, 132, 134, 144, 157, 158, 160, 163], [42, 60], [25, 63],
    [28, 64], [30, 69], [31, 71],
    [32, 73], [40, 76], [8, 77],
    [0, 80], [1, 81], [2, 84],
    [3, 85], [4, 86], [7, 88],
    [23, 90], [9, 91], [10, 92],
    [13, 95], [15, 96], [17, 98],
    [21, 101], [59, 103], [44, 104],
    [48, 105], [49, 108], [51, 109],
    [57, 110], [58, 111], [7, 112],
    [8, 113], [0, 115], [1, 116],
    [2, 119], [3, 120], [4, 123],
    [58, 124], [59, 126], [44, 127],
    [48, 128], [49, 129], [51, 130],
    [57, 133], [40, 134], [42, 136],
    [25, 137], [28, 138], [30, 139],
    [31, 140], [32, 147], [21, 149],
    [23, 150], [9, 151], [10, 152],
    [13, 154], [15, 155], [17, 158],
    [11, 89, 91, 137], [20, 43, 103, 115], [36, 97, 152, 154],
    [37, 71, 79, 154], [121, 122, 167], [18, 76, 101, 102],
    [29, 106, 112], [88, 146, 153, 160], [29, 53, 81, 118, 135],
    [56, 68, 80, 161], [61, 70, 81, 169], [61, 95, 123, 143],
    [72, 74, 96, 159], [63, 65, 77, 98, 145], [29, 39, 97, 157],
    [19, 52, 79, 128, 157], [20, 41, 100, 117, 129], [35, 72, 109, 118, 165],
    [24, 45, 87, 133, 165], [38, 89, 133], [39, 94, 124],
    [52, 75, 93, 135], [41, 78, 141, 146], [11, 67, 99, 165, 169],
    [122, 139, 141], [46, 70, 74, 102], [16, 87, 121, 156],
    [50, 66, 107, 144], [34, 107, 150, 151], [35, 93, 151, 152],
    [14, 104, 118, 139], [14, 54, 155, 166], [18, 98, 100, 155],
    [27, 50, 109, 123], [33, 87, 149, 150], [53, 66, 101, 115],
    [69, 90, 148, 153], [55, 91, 119, 141], [56, 92, 120, 142],
    [5, 56, 86, 147], [24, 60, 61, 88, 163], [26, 62, 113, 159],
    [33, 50, 67, 104, 156], [33, 68, 105, 114, 117], [34, 70, 108, 162, 164],
    [22, 83, 129, 130], [36, 54, 65, 110, 168], [26, 46, 107, 124, 168],
    [27, 47, 93, 126, 170], [62, 136, 162], [6, 66, 97, 164, 166],
    [54, 135, 138, 167], [12, 16, 82, 168], [14, 83, 144, 170],
    [47, 106, 143, 145], [18, 89, 132, 157, 163], [6, 63, 114],
    [11, 64, 92, 94], [12, 69, 78, 95], [24, 46, 105, 119],
    [38, 82, 158, 169], [5, 125, 134], [52, 60, 73, 131],
    [27, 64, 80, 132, 159], [55, 67, 77, 116], [19, 84, 153, 166],
    [20, 55, 85, 167], [16, 72, 73, 84], [65, 85, 112, 144],
    [53, 75, 86], [78, 126, 127, 131], [34, 99, 127],
    [35, 82, 128], [36, 43, 102, 164], [37, 106, 130],
    [37, 75, 111, 122, 170], [38, 103, 125, 146, 156], [76, 94, 117, 145, 148],
    [22, 132, 137, 161], [43, 79, 142, 148], [45, 68, 100, 143],
    [125, 140, 142, 163], [62, 71, 131, 147], [74, 114, 134, 160],
    [19, 41, 111, 113], [12, 138, 160, 162], [22, 45, 116],
    [96, 99, 121, 140, 161], [26, 47, 108, 120], [39, 83, 149, 158],
    [5, 6, 90, 110, 136]] : List (List ℕ)).getD i []
def row (i : ℕ) := (entries i).toFinset

def bitmap : List ℕ → ℕ
  | [] => 0
  | y :: ys => 2^y ||| bitmap ys

def bitrow (i : ℕ) := bitmap (entries i)

lemma from_bits (ys : List ℕ) (x : ℕ) :
    (bitmap ys).testBit x = true ↔ x ∈ ys := by
  induction ys with
  | nil => simp [bitmap]
  | cons y ys ih => simp only [bitmap,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,ih,
      List.mem_cons,decide_eq_true_eq]; rw [eq_comm (a := y)]

lemma asRow {i x : ℕ} : x ∈ row i ↔ (bitrow i).testBit x = true := by
  simp [row,bitrow,from_bits]

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && scan f n

lemma scan_all {f : ℕ → Bool} {n : ℕ} (h : scan f n = true) {x : ℕ} (hx : x < n) :
    f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hx) with e|e
    · exact e ▸ h.1
    · exact ih h.2 e

def read8 (w k : ℕ) := (w >>> (8*k)) % 256

/-- The unique uncovered point in a parent. -/
def gap (p : ℕ) := read8 0x3b3a393331302c2a28201f1e1c191715110f0d0a0908070403020100 p
/-- The parent whose uncovered point is one of the two entries. -/
def base (i : ℕ) := read8 0xb0a0908070d0c1211100f0e141319181716151b1a040302010006051a19181716151b0c0b0a0908070d05040302010006131211100f0e14 (i-28)
def tip (i : ℕ) := read8 0x9e9b9a98979695938c8b8a898886858281807f7e7c7b7877747371706f6e6d6c6968676562605f5c5b5a5856555451504d4c494745403f3c (i-28)
def mate (i : ℕ) := read8 0x2f2e2d2c2b2a3021201f1e1d1c2236353433323137282726252423293f4544434241404d535251504f4e383e3d3c3b3a39464c4b4a494847 (i-28)
def pivot (i : ℕ) := gap (base i)

lemma pcard : pts.card = 171 := card_range _
lemma rcard : rows.card = 175 := card_range _
lemma npar : par.card = 28 := card_range _
lemma nkid : kids.card = 147 := by decide +kernel
lemma npair : pairs.card = 56 := by decide +kernel


def slot (x j : ℕ) := (tape / 2^(8*(6*x+j))) % 256

def putBit (k : ℕ) := if k = 0 then 0 else (2:ℕ)^(k-1)

lemma slot_bit (k i : ℕ) : (putBit k).testBit i = true ↔ k = i+1 := by
  cases k with
  | zero => simp [putBit]
  | succ k => simp [putBit,Nat.testBit_two_pow,eq_comm]

def column (x : ℕ) := putBit (slot x 0) ||| putBit (slot x 1) ||| putBit (slot x 2)
  ||| putBit (slot x 3) ||| putBit (slot x 4) ||| putBit (slot x 5)

lemma col_mem (i x : ℕ) : (column x).testBit i = true ↔
    ∃ j ∈ range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1 := by
  simp only [column,Nat.testBit_or,Bool.or_eq_true,slot_bit,slot,mem_range]
  constructor
  · rintro (((((e|e)|e)|e)|e)|e)
    · exact ⟨0,by decide,e⟩
    · exact ⟨1,by decide,e⟩
    · exact ⟨2,by decide,e⟩
    · exact ⟨3,by decide,e⟩
    · exact ⟨4,by decide,e⟩
    · exact ⟨5,by decide,e⟩
  · rintro ⟨j,hj,e⟩
    interval_cases j <;> simp only [e, true_or, or_true]

def agrees (i : ℕ) := scan (fun x => (bitrow i).testBit x == (column x).testBit i) 171

set_option maxHeartbeats 4000000 in
lemma rowSub_checked : ∀ i ∈ rows, ∀ x ∈ row i, x < 171 := by decide +kernel

lemma rowSub {i : ℕ} (hi : i ∈ rows) : row i ⊆ pts :=
  fun x hx => mem_range.mpr (rowSub_checked i hi x hx)

set_option maxHeartbeats 4000000 in
lemma agreeAll : scan agrees 175 = true := by decide +kernel

lemma original {i : ℕ} (hi : i ∈ rows) :
    row i = pts.filter fun x => ∃ j ∈ range 6,
      (tape / 2^(8*(6*x+j))) % 256 = i+1 := by
  ext x
  rw [mem_filter,← col_mem]
  by_cases h : x ∈ pts
  · have ok := scan_all agreeAll (mem_range.mp hi)
    have e := beq_iff_eq.mp (scan_all (f := fun x => (bitrow i).testBit x ==
      (column x).testBit i) ok (mem_range.mp h))
    rw [asRow,e,and_iff_right h]
  · simp [h,show x ∉ row i from fun m => h (rowSub hi m)]
set_option maxHeartbeats 8000000 in
lemma sizes : (∀ p ∈ par, 11 ≤ (row p).card ∧ (row p).card ≤ 22) ∧
    (∀ i ∈ kids, 2 ≤ (row i).card ∧ (row i).card ≤ 5) ∧
    (∀ p ∈ par, (below p).card ≤ 6) := by decide +kernel

variable {i j p q r t : ℕ}

lemma par_rows : par ⊆ rows := fun i hi =>
  mem_range.mpr ((mem_range.mp hi).trans (show 28 < 175 by decide))

lemma kids_rows : kids ⊆ rows := fun _ hi => mem_range.mpr (mem_Ico.mp hi).2

lemma pair_kid : pairs ⊆ kids := fun i hi =>
  mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans (by decide)⟩

lemma own (i : ℕ) : owner i ∈ par := mem_range.mpr (Nat.mod_lt _ (by decide))

lemma own_par (hp : p ∈ par) : owner p = p := Nat.mod_eq_of_lt (mem_range.mp hp)

lemma child (hi : i ∈ kids) : i ∈ below (owner i) := mem_filter.mpr ⟨hi,rfl⟩

lemma unchild (hi : i ∈ below p) : i ∈ kids ∧ owner i = p := mem_filter.mp hi

lemma all_rows (hi : i ∈ rows) : i ∈ par ∨ i ∈ kids := by
  by_cases h : i < 28
  · exact Or.inl (mem_range.mpr h)
  · exact Or.inr (mem_Ico.mpr ⟨not_lt.mp h,mem_range.mp hi⟩)


/- Each parent is a disjoint union of one pivot and its children. -/
set_option maxHeartbeats 6000000 in
lemma partition_rows : ∀ p ∈ par,
    gap p ∉ ((below p).biUnion row) ∧
    row p = insert (gap p) ((below p).biUnion row) ∧
    ∀ i ∈ below p, ∀ j ∈ below p, i ≠ j → Disjoint (row i) (row j) := by decide +kernel

lemma memberGap (hp : p ∈ par) : gap p ∈ row p :=
  (partition_rows p hp).2.1.symm ▸ mem_insert_self _ _

lemma gp (hp : p ∈ par) : gap p ∈ pts := rowSub (par_rows hp) (memberGap hp)

lemma inside (hi : i ∈ below p) : row i ⊆ row p := by
  have hp : p ∈ par := (unchild hi).2 ▸ own i
  rw [(partition_rows p hp).2.1]
  exact fun _ hx => mem_insert_of_mem (mem_biUnion.mpr ⟨_,hi,hx⟩)

lemma gap_miss (hp : p ∈ par) (hi : i ∈ below p) : gap p ∉ row i :=
  fun m => (partition_rows p hp).1 (mem_biUnion.mpr ⟨_,hi,m⟩)

lemma kids_total {G : Type} [AddCommMonoid G] (w : ℕ → G) (hp : p ∈ par) :
    ∑ x ∈ row p, w x = w (gap p) + ∑ i ∈ below p, ∑ x ∈ row i, w x := by
  obtain ⟨out,e,disj⟩ := partition_rows p hp
  rw [e,sum_insert out,sum_biUnion (fun i hi j hj hn => disj i hi j hj hn)]


/- The row graph has two arms at every pivot. The second endpoints,
called tips, are distinct and separate from all pivots. -/
set_option maxHeartbeats 4000000 in
lemma armData : ∀ i ∈ pairs,
    base i ∈ par ∧ mate i ∈ pairs ∧ base (mate i) = base i ∧ mate (mate i) = i ∧
    owner i ≠ owner (mate i) ∧ base i ≠ owner i ∧
    row i = {pivot i,tip i} ∧
    (∀ p ∈ par, gap p ≠ tip i) ∧
    (∀ p ∈ par, gap (owner i) ∉ row p ∨ tip (mate i) ∉ row p) ∧
    (∀ y ∈ row (base i), y ∈ row (owner i) → y = pivot i) := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma armUnique : (∀ p ∈ par, ∀ q ∈ par, gap p = gap q → p = q) ∧
    (∀ i ∈ pairs, ∀ j ∈ pairs, tip i = tip j → i = j) ∧
    (∀ p ∈ par, (pairs.filter (fun i => base i = p)).card = 2) := by decide +kernel

lemma baseP (hi : i ∈ pairs) : base i ∈ par := (armData i hi).1
lemma mateP (hi : i ∈ pairs) : mate i ∈ pairs := (armData i hi).2.1
lemma sameBase (hi : i ∈ pairs) : base (mate i) = base i := (armData i hi).2.2.1
lemma mate2 (hi : i ∈ pairs) : mate (mate i) = i := (armData i hi).2.2.2.1
lemma own_ne (hi : i ∈ pairs) : owner i ≠ owner (mate i) := (armData i hi).2.2.2.2.1
lemma base_ne (hi : i ∈ pairs) : base i ≠ owner i := (armData i hi).2.2.2.2.2.1
lemma pair_row (hi : i ∈ pairs) : row i = {pivot i,tip i} :=
  (armData i hi).2.2.2.2.2.2.1

lemma gap_tip (hp : p ∈ par) (hi : i ∈ pairs) : gap p ≠ tip i :=
  (armData i hi).2.2.2.2.2.2.2.1 p hp

lemma not_both (hi : i ∈ pairs) (hp : p ∈ par) :
    gap (owner i) ∉ row p ∨ tip (mate i) ∉ row p :=
  (armData i hi).2.2.2.2.2.2.2.2.1 p hp

lemma privateEdge (hi : i ∈ pairs) {y} (l : y ∈ row (base i)) (r : y ∈ row (owner i)) :
    y = pivot i := (armData i hi).2.2.2.2.2.2.2.2.2 y l r

lemma in_pair (hi : i ∈ pairs) : pivot i ∈ row i ∧ tip i ∈ row i := by simp [pair_row hi]
lemma in_owner (hi : i ∈ pairs) : pivot i ∈ row (owner i) :=
  inside (child (pair_kid hi)) (in_pair hi).1
lemma tip_owner (hi : i ∈ pairs) : tip i ∈ row (owner i) :=
  inside (child (pair_kid hi)) (in_pair hi).2
lemma tip_pt (hi : i ∈ pairs) : tip i ∈ pts :=
  rowSub (kids_rows (pair_kid hi)) (in_pair hi).2
lemma pivot_mate (hi : i ∈ pairs) : pivot (mate i) = pivot i :=
  congrArg gap (sameBase hi)


def stems (x : ℕ) := par.filter fun p => x ∈ row p
def armsAt (p : ℕ) := pairs.filter fun i => base i = p
def suspects (y : ℕ) := par.filter fun p =>
  y ≠ gap p ∧ ∀ i ∈ armsAt p, y ∈ row (owner i)

set_option maxHeartbeats 5000000 in
lemma valency : ∀ x ∈ pts, (stems x).card = 3 := by decide +kernel

set_option maxHeartbeats 5000000 in
lemma damage : ∀ t ∈ pts, (suspects t).card ≤ 2 := by decide +kernel

set_option maxHeartbeats 6000000 in
lemma simple : ∀ i ∈ kids, ∀ p ∈ par, owner i ≠ p →
    ((row i).filter (fun y => y ∈ row p)).card ≤ 1 := by decide +kernel

set_option maxHeartbeats 5000000 in
lemma room : ∀ p ∈ par, ∀ q ∈ par, p ≠ q → (row p ∩ row q).card ≤ 5 :=
  by decide +kernel


lemma exclusive (hp : p ∈ par) (hq : q ∈ par) (hr : r ∈ par)
    (pq : p ≠ q) (pr : p ≠ r) : ∃ y ∈ row p, y ∉ row q ∧ y ∉ row r := by
  by_contra! contra
  have incl : row p ⊆ (row p ∩ row q) ∪ (row p ∩ row r) := by
    intro y hy
    by_cases yq : y ∈ row q
    · exact mem_union_left _ (mem_inter.mpr ⟨hy,yq⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hy,contra y hy yq⟩)
  have bound := (card_le_card incl).trans (card_union_le _ _)
  have := room p hp q hq pq
  have := room p hp r hr pr
  have := (sizes.1 p hp).1
  omega

lemma transversal (hi : i ∈ kids) (hq : q ∈ par) (ne : owner i ≠ q) {x y}
    (xi : x ∈ row i) (xq : x ∈ row q) (yi : y ∈ row i) (yq : y ∈ row q) : x = y :=
  card_le_one.mp (simple i hi q hq ne) _ (mem_filter.mpr ⟨xi,xq⟩) _ (mem_filter.mpr ⟨yi,yq⟩)

lemma separate_child (hi : i ∈ kids) (hq : q ∈ par) (hr : r ∈ par)
    (nq : owner i ≠ q) (nr : owner i ≠ r) {x}
    (xi : x ∈ row i) (xq : x ∈ row q) (xr : x ∈ row r) :
    ∃ y ∈ row i, y ∉ row q ∧ y ∉ row r := by
  obtain ⟨y,hy,yn⟩ := exists_mem_ne ((sizes.2.1 i hi).1 : 1 < (row i).card) x
  exact ⟨y,hy,fun m => yn (transversal hi hq nq hy m xi xq),
    fun m => yn (transversal hi hr nr hy m xi xr)⟩

lemma stems_mem {x} : p ∈ stems x ↔ p ∈ par ∧ x ∈ row p := mem_filter

lemma pivotStems (hi : i ∈ pairs) :
    stems (pivot i) = {base i,owner i,owner (mate i)} := by
  have ne : base i ≠ owner (mate i) := by
    simpa only [sameBase hi] using base_ne (mateP hi)
  apply (eq_of_subset_of_card_le _ _).symm
  · have a : pivot i ∈ row (base i) := memberGap (baseP hi)
    have b := in_owner hi
    have c : pivot i ∈ row (owner (mate i)) := by
      rw [← pivot_mate hi]
      exact in_owner (mateP hi)
    simp [insert_subset_iff,stems_mem,a,b,c,baseP hi,own]
  · rw [valency (pivot i) (gp (baseP hi))]
    simp [base_ne hi,ne,own_ne hi]

lemma child_unique (hi : i ∈ below p) (hj : j ∈ below p) {x}
    (xi : x ∈ row i) (xj : x ∈ row j) : i = j := by
  by_contra n
  have hp : p ∈ par := (unchild hi).2 ▸ own i
  exact disjoint_left.mp ((partition_rows p hp).2.2 i hi j hj n) xi xj

lemma child_at (hp : p ∈ par) {x} (hx : x ∈ row p) (hn : x ≠ gap p) :
    ∃ i ∈ below p, x ∈ row i := by
  rw [(partition_rows p hp).2.1,mem_insert,mem_biUnion] at hx
  exact hx.resolve_left hn


/- A two-round covering calculation for the case of a row which is not
contained in a parent. A term (k,m) can explain the points of k on one
side of a cut only when the entire mask m lies on that side. -/
def bits (n : ℕ) := pts.filter fun x => n.testBit x
def full : ℕ := 2^171 - 1
def diff (a b : ℕ) := a &&& (full ^^^ b)

lemma bits_mem {x : ℕ} {a : ℕ} : x ∈ bits a ↔ x ∈ pts ∧ a.testBit x = true := mem_filter
lemma bits_sub (n : ℕ) : bits n ⊆ pts := filter_subset _ _

lemma bits_row (hi : i ∈ rows) : bits (bitrow i) = row i := by
  ext x
  exact bits_mem.trans ⟨fun h => asRow.mpr h.2,fun h => ⟨rowSub hi h,asRow.mp h⟩⟩

lemma bits_and (a b : ℕ) : bits (a &&& b) = bits a ∩ bits b := by
  ext x
  simp only [bits_mem,mem_inter,Nat.testBit_and,Bool.and_eq_true]
  tauto

lemma bits_or (a b : ℕ) : bits (a ||| b) = bits a ∪ bits b := by
  ext x
  simp only [bits_mem,mem_union,Nat.testBit_or,Bool.or_eq_true]
  tauto

lemma bits_diff (a b : ℕ) : bits (diff a b) = bits a \ bits b := by
  ext x
  by_cases h : x ∈ pts
  · simp only [bits_mem,diff,full,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,mem_sdiff]
    simp [h,mem_range.mp h]
  · simp [bits_mem,h]

lemma bits_full : bits full = pts := by
  ext x
  simp only [full,bits_mem,pts,Nat.testBit_two_pow_sub_one,mem_range]
  simp

lemma bits_empty (n : ℕ) : bits n = ∅ ↔ n % (2^171) = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_mod_two_pow]
    by_cases k : x < 171
    · have m : x ∉ bits n := by rw [h];simp
      simpa [bits_mem,pts,k] using m
    · simp [k]
  · intro h
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx,e⟩ := bits_mem.mp hx
    have g := congrArg (fun k => Nat.testBit k x) h
    simp only [Nat.testBit_mod_two_pow] at g
    simp [mem_range.mp hx,e] at g

def volume (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => volume a n + if a.testBit n then 1 else 0

lemma bits_count (a : ℕ) : (bits a).card = volume a 171 := by
  unfold bits pts
  generalize 171 = n
  induction n with
  | zero => simp [volume]
  | succ n ih =>
    rw [volume,← ih,card_filter,card_filter,sum_range_succ]

def pocket (a b c : ℕ) := ((a &&& b) ||| diff a c) ||| diff b c

def checks (x a b c : ℕ) (extra : List (ℕ × ℕ)) : Bool :=
  (diff (a &&& b) c % 2^171 != 0) || (diff a (pocket a b c) % 2^171 == 0)
  || (diff b (pocket a b c) % 2^171 == 0)
  || extra.any (fun e => e.1.testBit x && e.2 == pocket a b c)

def Explained (extra : List (ℕ × ℕ)) (x : ℕ) (U : Block) : Prop :=
  (∃ p ∈ par, x ∈ row p ∧ row p ⊆ U) ∨
  ∃ e ∈ extra, x ∈ bits e.1 ∧ bits e.2 ⊆ U

lemma check_sound (hp : p ∈ par) (hq : q ∈ par) (hr : r ∈ par)
    {x : ℕ} {U : Block} {extra : List (ℕ × ℕ)}
    (a : x ∈ row p) (b : x ∈ row q)
    (roof : Roof (row p) (row q) (row r) U)
    (ok : checks x (bitrow p) (bitrow q) (bitrow r) extra = true) :
    Explained extra x U := by
  have em : diff (bitrow p &&& bitrow q) (bitrow r) % 2^171 = 0 := by
    rw [← bits_empty,bits_diff,bits_and,bits_row (par_rows hp),
      bits_row (par_rows hq),bits_row (par_rows hr)]
    exact sdiff_eq_empty_iff_subset.mpr roof.1
  have s : bits (pocket (bitrow p) (bitrow q) (bitrow r)) ⊆ U := by
    rw [pocket,bits_or,bits_or,bits_and,bits_diff,bits_diff,bits_row (par_rows hp),
      bits_row (par_rows hq),bits_row (par_rows hr)]
    exact union_subset (union_subset roof.2.1 roof.2.2.1) roof.2.2.2
  simp only [checks,em,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,
    beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at ok
  rcases ok with (m|m)|⟨e,he,hx,t⟩
  · rw [← bits_empty,bits_diff,bits_row (par_rows hp)] at m
    exact Or.inl ⟨p,hp,a,(sdiff_eq_empty_iff_subset.mp m).trans s⟩
  · rw [← bits_empty,bits_diff,bits_row (par_rows hq)] at m
    exact Or.inl ⟨q,hq,b,(sdiff_eq_empty_iff_subset.mp m).trans s⟩
  · exact Or.inr ⟨e,he,bits_mem.mpr ⟨rowSub (par_rows hp) a,hx⟩,t.symm ▸ s⟩


/-- Extra options needed when a parent intersection is contained in a third.
The first mask is the intersection. The second is forced on its side. -/
def corners : List (ℕ × ℕ) := [
  (0x80000000000000000, 0x2a0308044488000030a0000c0080047098202800a00),
  (0x100000000000000000, 0x100210089010424121800048010001a240610011600),
  (0x400000000000000000, 0x41c0401120220203050000c04400208420c42006400),
  (0x8000000000000000000, 0x5040030118014208880620018000810516080220000),
  (0x20000020000000000000, 0x1200a0405200040442282acaa0000024800481),
  (0x200000080000000000000, 0x28000104081415000001422206828a1000020108405),
  (0x1000000100000000000000, 0x420208a002888000008851031001021000000b202a),
  (0x2000002000000000000000, 0x2888001400501010001112204423089000001308014),
  (0x4000000000000000000000, 0xa80220802000480502a00c3220000048300a8),
  (0x40000000000000020000000, 0x2700180085144000483322018b0000020000571),
  (0x80000000000000000080000, 0x4202c02200008388000a13000091801200000828c3),
  (0x100000000000000000100000, 0x28101804400010a008070320001a181080000109906),
  (0x800000000000000000000000, 0x50888000818010280704221210220000003502d),
  (0x1000000000000000001000000, 0x4a8c01100002910209016085a0300840000120401a),
  (0x4000000000000000004000000, 0x280c80200000382101401442082c220800004840094),
  (0x20000000000000000008000000, 0x1c2200050090820600109320504240000080403a8),
  (0x80600000000000000000000000, 0x401118c0400700a00a07000000180008cc90a101902),
  (0x102000040000000000000000000, 0x35000848c0580102840040290004219232005005),
  (0x208000080000000000000000000, 0x422c00110182b40209080080b0001044265108400a),
  (0x1010000400000000000000000000, 0x2944800020303a01014100400c00000824cc6140014),
  (0x2040000800000000000000000000, 0x3040200446094020608008130000040899984400a8),
  (0x4400008000000000000000000000, 0x1200060092408014401048012021050213361000170),
  (0x8800020000000000000000000000, 0x50000c01220140388040a00080090004764840808c1),
  (0x10000000000001000000000000000, 0x880810204000788010b600502b008060401280881),
  (0x20000000000008000000000000000, 0x581020420000a008471402803c220080806901102),
  (0x80000000000010000000000000000, 0x8604081010580122810160250420201018404205),
  (0x100000000000200000000000000000, 0x420a101080429002090403a0a808e040206100040a),
  (0x400000000000000000000000000000, 0x300210048640402040040b210808a00808a0002400),
  (0x800000000000000000000000000000, 0x28042002000858010140817001001809040840c2014),
  (0x1000000000000000000000000000000, 0x20404129002060103a124021850081081080a8),
  (0x8000000000002000000000000000020, 0x48810a0801440084f003003112010220030170),
  (0x10000000000000000000000000000000, 0x1018200103014088804030128050420412084020300),
  (0x40000000000000000000000000000000, 0x400021c0080705000a06003202008a0844108200401),
  (0x80000000000000000000000000000000, 0x4212002048c0800102041340080184118022802002),
  (0x100000000000000000000000000000000, 0x2802000410181040208083280102191040210088204),
  (0x200000000000000000000000000000000, 0x40008820308201010107402402102020442130428),
  (0x1000000000000000040000000000000000, 0x5a6041225000048902020044040805120000c60040),
  (0x200000000000000000000000000000000000, 0x1100144aa100400111200044004000b220000c11440),
  (0x400000000000000000000000000000000000, 0x428049154802000224800088408024a480000006a00),
  (0x800000000000000000000000000000010000, 0x1001902a80806005410008400904608a00000019400),
  (0x2000000000000000000004000000000000000, 0x4183a818802204480608010804c10900000218000),
  (0x4000000000000000000000000000000000000, 0x452104c22006000018260004000000196c100e00040),
  (0x8000000000000000000000000000000000000, 0x400000c0002780000a0e0700300210204c108220028),
  (0x10008000000000000000000000000000000000, 0x2a400b2458000200288600098004053180000200a00),
  (0x20000000000000000010000000000000000000, 0x4403200c0212020e0600818004804108108240088),
  (0x40000000000000000000000000000000000040, 0x520064211808004502048052040011110220c00170),
  (0x80000000000000000000000000000000000800, 0x2a000d0428000058a080a0080081043060400080ac1),
  (0x100000000000000000000000000000000001000, 0x1050180a4000402109070040010800a080802111d02),
  (0x200000000000000000100000000000000000000, 0x438204201090880020091100150500100008082302),
  (0x400000000000000000000000000000000004000, 0x4080501480020482142800844410208201010407005),
  (0x800000002000000000000800000000000000000, 0x421c0a900802104609008080a0464040204101c00a),
  (0x4000000000000000000000000000000000040000, 0x2896801001006849814020404840c00804084060014),
  (0x8000000000000000010000000000000000000000, 0x98205001410090021012105053408000009200310),
  (0x10000000000000000000000000000000000000000, 0xd6181044000068880720004008804080802161802),
  (0x420000000000000000000000000000000000000000, 0x520c4412100210030b0000c0a40041422041c04048),
  (0x2800000000000000000000000000000000000000000, 0x2a0489004800680121c000480880042884084040a10)]

def first (x : ℕ) := slot x 0 - 1
def second (x : ℕ) := slot x 1 - 1
def third (x : ℕ) := slot x 2 - 1

set_option maxHeartbeats 4000000 in
lemma indices : ∀ x ∈ pts, first x ∈ par ∧ second x ∈ par ∧ third x ∈ par ∧
    first x ≠ second x ∧ first x ≠ third x ∧ second x ≠ third x ∧
    x ∈ row (first x) ∧ x ∈ row (second x) ∧ x ∈ row (third x) := by decide +kernel

def checkPoint (x : ℕ) :=
  let a := bitrow (first x)
  let b := bitrow (second x)
  let c := bitrow (third x)
  checks x a b c corners && checks x b c a corners && checks x c a b corners

set_option maxHeartbeats 5000000 in
lemma sufficient : scan checkPoint 171 = true := by decide +kernel

def kinds := ((List.range 28).map fun p => (bitrow p,bitrow p)) ++ corners

def canStay (seed : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e :: l => if (e.2 &&& seed) % 2^171 == 0 then e.1 ||| canStay seed l
    else canStay seed l

def forceMore (seed : ℕ) := diff full (canStay seed kinds)
def crowded (seed : ℕ) := decide (85 < volume (forceMore (forceMore seed)) 171)


structure Geometry (H : Family) : Prop where
  dom : H ⊆ pts.powerset
  short : ∀ U ∈ H, U.card ≤ 85
  parent : ∀ p ∈ par, row p ∈ H
  free : FourFree pts H

variable {H : Family} {U : Block}

lemma Geometry.fork (g : Geometry H) (hp : p ∈ par) (hq : q ∈ par) (hr : r ∈ par)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) {x}
    (a : x ∈ row p) (b : x ∈ row q) (c : x ∈ row r) :
    Fork pts H (row p) (row q) (row r) x := by
  refine ⟨⟨g.parent _ hp,g.parent _ hq,g.parent _ hr⟩,⟨a,b,c⟩,exclusive hp hq hr pq pr,
    exclusive hq hp hr pq.symm qr,exclusive hr hp hq pr.symm qr.symm,?_⟩
  have := (sizes.1 p hp).2
  have := (sizes.1 q hq).2
  have := (sizes.1 r hr).2
  omega

lemma explain (g : Geometry H) (u : U ∈ H) (wide : ∀ p ∈ par, ¬ U ⊆ row p)
    {x} (hx : x ∈ pts) : Explained corners x (face pts U x) := by
  obtain ⟨hp,hq,hr,pq,pr,qr,a,b,c⟩ := indices x hx
  by_cases old : ∃ p ∈ par, x ∈ row p ∧ row p ⊆ face pts U x
  · exact Or.inl old
  have split {p} (s : p ∈ par) (m : x ∈ row p) :
      (row p ∩ U).Nonempty ∧ ¬ row p ⊆ U := by
    constructor
    · by_contra no
      apply old
      have nx : x ∉ U := fun v => no ⟨x,mem_inter.mpr ⟨m,v⟩⟩
      refine ⟨_,s,m,?_⟩
      rw [face,ite_eq_right nx]
      exact fun t ht => mem_sdiff.mpr ⟨rowSub (par_rows s) ht,
        fun v => no ⟨t,mem_inter.mpr ⟨ht,v⟩⟩⟩
    · intro sub
      exact old ⟨_,s,m,by simpa only [face,ite_eq_left (sub m)] using sub⟩
  have ov := forkRoof (g.fork hp hq hr pq pr qr a b c) pcard (g.short _ u) g.dom g.free u
    (split hp a).1 (split hq b).1 (split hr c).1 (wide _ hp) (wide _ hq) (wide _ hr)
    (split hp a).2 (split hq b).2 (split hr c).2
  have ok := scan_all sufficient (mem_range.mp hx)
  simp only [checkPoint,Bool.and_eq_true] at ok
  rcases ov with o|o|o
  · exact check_sound hp hq hr a b o ok.1.1
  · exact check_sound hq hr hp b c o ok.1.2
  · exact check_sound hr hp hq c a o ok.2

lemma still_there {e : ℕ × ℕ} {seed} {l : List (ℕ × ℕ)}
    (m : e ∈ l) (away : Disjoint (bits e.2) (bits seed)) :
    bits e.1 ⊆ bits (canStay seed l) := by
  induction l with
  | nil => simp at m
  | cons a l ih =>
    rcases List.mem_cons.mp m with rfl|m
    · have h := disjoint_iff_inter_eq_empty.mp away
      rw [← bits_and,bits_empty] at h
      simp only [canStay,h,beq_self_eq_true,ite_true,bits_or]
      exact subset_union_left
    · rw [canStay]
      split
      · rw [bits_or]
        exact (ih m).trans subset_union_right
      · exact ih m

lemma grow_inside (g : Geometry H) (u : U ∈ H) (wide : ∀ p ∈ par, ¬ U ⊆ row p)
    {seed : ℕ} (m : bits seed ⊆ U) : bits (forceMore seed) ⊆ U := by
  rw [forceMore,bits_diff,bits_full]
  intro x hx
  obtain ⟨xd,out⟩ := mem_sdiff.mp hx
  by_contra no
  have e := explain g u wide xd
  rw [face,ite_eq_right no] at e
  have disj {S : Block} (s : S ⊆ pts \ U) : Disjoint S (bits seed) :=
    disjoint_left.mpr (fun _ h t => (mem_sdiff.mp (s h)).2 (m t))
  apply out
  rcases e with ⟨p,hp,k,h⟩|⟨a,ha,ax,t⟩
  · have ins : (bitrow p,bitrow p) ∈ kinds :=
      List.mem_append_left _ (List.mem_map.mpr ⟨p,List.mem_range.mpr (mem_range.mp hp),rfl⟩)
    rw [← bits_row (par_rows hp)] at k h
    have use := still_there (seed := seed) (l := kinds) (e := (bitrow p,bitrow p)) ins (disj h)
    exact use k
  · have ins : a ∈ kinds := List.mem_append_right _ ha
    exact still_there (seed := seed) (l := kinds) (e := a) ins (disj t) ax

lemma cannot_grow (g : Geometry H) (u : U ∈ H) (wide : ∀ p ∈ par, ¬ U ⊆ row p)
    {seed : ℕ} (m : bits seed ⊆ U) (bad : crowded seed = true) : False := by
  have bound := (card_le_card (grow_inside g u wide (grow_inside g u wide m))).trans (g.short _ u)
  rw [bits_count] at bound
  exact (not_lt.mpr bound) (of_decide_eq_true bad)


set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
lemma heavy_corner : corners.all (fun e => crowded e.2) = true := by decide +kernel

def heavyAt (p q : ℕ) :=
  decide (q ≤ p) || ((bitrow p &&& bitrow q) % 2^171 == 0) || crowded (bitrow p ||| bitrow q)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma heavy_pair : scan (fun p => scan (heavyAt p) 28) 28 = true := by decide +kernel


/-- Large-scale rigidity. Every cut not contained in a parent is a disjoint
union of whole parents and has zero integral against any signal annihilating them. -/
lemma wide_zero (g : Geometry H) (u : U ∈ H) (wide : ∀ p ∈ par, ¬ U ⊆ row p)
    {d : Signal} (z : ∀ p ∈ par, ∑ x ∈ row p, d x = 0) : ∑ x ∈ U, d x = 0 := by
  let owners := par.filter fun p => row p ⊆ U
  have e : U = owners.biUnion row := by
    ext x
    rw [mem_biUnion]
    constructor
    · intro hx
      have ov := explain g u wide (mem_powerset.mp (g.dom u) hx)
      rw [face,ite_eq_left hx] at ov
      rcases ov with ⟨p,hp,px,m⟩|⟨a,ma,_,s⟩
      · exact ⟨p,mem_filter.mpr ⟨hp,m⟩,px⟩
      · exact False.elim (cannot_grow g u wide s (List.all_eq_true.mp heavy_corner a ma))
    · rintro ⟨p,ph,hx⟩
      exact (mem_filter.mp ph).2 hx
  have separate {p q} (hp : p ∈ owners) (hq : q ∈ owners) (lt : p < q) :
      Disjoint (row p) (row q) := by
    obtain ⟨a,ha⟩ := mem_filter.mp hp
    obtain ⟨b,hb⟩ := mem_filter.mp hq
    have ok := scan_all (scan_all heavy_pair (mem_range.mp a)) (mem_range.mp b)
    simp only [heavyAt,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    rcases ok with (ge|t)|bad
    · exact (lt.not_ge ge).elim
    · rw [← bits_empty,bits_and,bits_row (par_rows a),bits_row (par_rows b)] at t
      exact disjoint_iff_inter_eq_empty.mpr t
    · have m : bits (bitrow p ||| bitrow q) ⊆ U := by
        rw [bits_or,bits_row (par_rows a),bits_row (par_rows b)]
        exact union_subset ha hb
      exact (cannot_grow g u wide m bad).elim
  have disj : (owners : Set ℕ).PairwiseDisjoint row := by
    intro p hp q hq ne
    rcases lt_or_gt_of_ne ne with a|a
    · exact separate hp hq a
    · exact (separate hq hp a).symm
  rw [e,sum_biUnion disj]
  exact sum_eq_zero fun p hp => z p (mem_filter.mp hp).1


/-- Integer packing on the nongap points. Each child uses at most four
units and all children of any one parent together use at most nineteen.
Consequently 27 lost rows, two protected families and an extra child
can account for at most 150 units out of 152. -/
def weight (x : ℕ) : ℕ := (0x494002002898d02ca04221149909905b8130104034006e40d208000961c00911105a0020902022808c2000000000008408200000008000000001001000000000 >>> (3*x)) % 8
def mass (U : Block) := ∑ x ∈ U, weight x
def toll (J : Block) := ∑ i ∈ J, mass (row i)

set_option maxHeartbeats 4000000 in
lemma packing : mass pts = 152 ∧ (∀ p ∈ par, weight (gap p) = 0) ∧
    (∀ i ∈ kids, mass (row i) ≤ 4) ∧ ∀ p ∈ par, toll (below p) ≤ 19 := by decide +kernel

lemma toll_below (hp : p ∈ par) : toll (below p) ≤ 19 := packing.2.2.2 _ hp
lemma toll_child (hi : i ∈ kids) : mass (row i) ≤ 4 := packing.2.2.1 _ hi

lemma union_price (f : ℕ → ℕ) (S T : Block) :
    ∑ x ∈ S ∪ T, f x ≤ (∑ x ∈ S, f x) + ∑ x ∈ T, f x := by
  rw [← Finset.sum_union_inter]
  exact Nat.le_add_right _ _

lemma toll_union (J K : Block) : toll (J ∪ K) ≤ toll J + toll K :=
  union_price _ J K

lemma toll_arm (hi : i ∈ kids) (hp : p ∈ par) : toll (insert i (below p)) ≤ 23 := by
  have a := toll_union {i} (below p)
  rw [singleton_union] at a
  have b : toll {i} ≤ 4 := by simpa [toll] using toll_child hi
  have := toll_below hp
  omega

lemma mass_bound (J : Block) : mass (J.biUnion row) ≤ toll J := by
  induction J using Finset.induction_on with
  | empty => simp [mass,toll]
  | @insert i J h ih =>
    have e : (insert i J).biUnion row = row i ∪ J.biUnion row := by
      ext x
      simp only [mem_biUnion,mem_insert,mem_union,or_and_right,exists_or,exists_eq_left]
    rw [e]
    have t : toll (insert i J) = mass (row i) + toll J := sum_insert h
    rw [t]
    exact (union_price _ _ _).trans (Nat.add_le_add_left ih _)

def ReserveOK (J : Block) : Prop := J.card ≤ 13 ∧ toll J ≤ 42

lemma reserveEmpty : ReserveOK ∅ := by simp [ReserveOK,toll]

/-- A measurement which can be discarded and whose result is forced by a
small local collection contradicts the exact rank budget. -/
structure Live (H : Family) (L : Block) : Prop extends Geometry H where
  count : H.card = 175
  recov : Sparse pts H
  lost : L ⊆ rows
  budget : L.card ≤ 27
  kept : ∀ p ∈ par, p ∉ L
  retained : ∀ i ∈ rows, i ∉ L → row i ∈ H

variable {L : Block}

lemma outside_card {α : Type} {s t : Finset α} (h : s.card < t.card) : ∃ x ∈ t, x ∉ s := by
  by_contra! a
  exact h.not_ge (card_le_card a)

lemma small_at (hi : i ∈ kids) (x : ℕ) : ∃ y ∈ row i, y ≠ x :=
  exists_mem_ne (sizes.2.1 i hi).1 x

lemma cross_child (hi : i ∈ kids) (hj : j ∈ kids) (ne : owner i ≠ owner j)
    {x} (a : x ∈ row i) (b : x ∈ row j) : Cross pts (row i) (row j) := by
  have sub := rowSub (kids_rows hi)
  have sub' := rowSub (kids_rows hj)
  have ib := (sizes.2.1 i hi).2
  have jb := (sizes.2.1 j hj).2
  have u := card_union_le (row i) (row j)
  have n := pcard
  obtain ⟨y,hy,yn⟩ := small_at hi x
  obtain ⟨z,hz,zn⟩ := small_at hj x
  obtain ⟨w,hw,out⟩ := outside_card (show (row i ∪ row j).card < pts.card by omega)
  refine ⟨⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨sub a,a⟩,b⟩⟩,
    ⟨y,mem_sdiff.mpr ⟨mem_inter.mpr ⟨sub hy,hy⟩,?_⟩⟩,
    ⟨z,mem_sdiff.mpr ⟨mem_inter.mpr ⟨sub' hz,hz⟩,?_⟩⟩,⟨w,mem_sdiff.mpr ⟨hw,out⟩⟩⟩
  · exact fun m => yn (transversal hi (own j) ne hy (inside (child hj) m) a (inside (child hj) b))
  · exact fun m => zn (transversal hj (own i) ne.symm hz (inside (child hi) m) b (inside (child hi) a))

lemma cross_ne {S T} (h : Cross pts S T) : S ≠ T := by
  rintro rfl
  obtain ⟨x,hx⟩ := h.2.1
  exact (mem_sdiff.mp hx).2 (mem_inter.mp (mem_sdiff.mp hx).1).2

lemma reverse_cross {S T} (h : Cross pts S T) : Cross pts T S := by
  unfold Cross at *
  rw [inter_assoc,inter_comm T S,← inter_assoc,union_comm]
  exact ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩


lemma safePoint (budget : L.card ≤ 27) {J : Block} (cap : ReserveOK J) :
    ∃ x ∈ pts, (∀ p ∈ par, x ≠ gap p) ∧ ∀ i ∈ kids, x ∈ row i → i ∉ L ∪ J := by
  let B := kids ∩ L
  have n : B.card ≤ 27 := (card_le_card inter_subset_right).trans budget
  have spent : toll B ≤ 108 := by
    have t := sum_le_card_nsmul B (fun i => mass (row i)) 4 fun i hi =>
      toll_child (mem_inter.mp hi).1
    exact t.trans (by rw [smul_eq_mul];omega)
  have free : mass (par.image gap) = 0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact packing.2.1 p hp
  have sub : ¬ pts ⊆ par.image gap ∪ ((B ∪ J).biUnion row) := by
    intro h
    have bound := (sum_le_sum_of_subset (f := weight) h).trans (union_price _ _ _)
    change mass pts ≤ mass (par.image gap) + mass ((B ∪ J).biUnion row) at bound
    rw [packing.1,free,zero_add] at bound
    have := bound.trans ((mass_bound _).trans (toll_union B J))
    have := cap.2
    omega
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr sub
  obtain ⟨xd,out⟩ := mem_sdiff.mp hx
  refine ⟨x,xd,fun p hp e => out (mem_union_left _ (mem_image.mpr ⟨p,hp,e.symm⟩)),?_⟩
  intro i hi xi h
  have b : i ∈ B ∪ J := mem_union.mpr ((mem_union.mp h).imp_left fun m => mem_inter.mpr ⟨hi,m⟩)
  exact out (mem_union_right _ (mem_biUnion.mpr ⟨i,b,xi⟩))

def reserve (J : Block) := (par.image row) ∪ (J.image row)

def Fresh (L : Block) (U : Block) := ∀ i ∈ rows, i ∉ L → row i ≠ U

lemma clear_triple (budget : L.card ≤ 27)
    (retained : ∀ i ∈ rows, i ∉ L → row i ∈ H) {J : Block} (jk : J ⊆ kids) (cap : ReserveOK J)
    (new : Fresh L U) :
    ∃ F : Family, F ⊆ H ∧ F.card = 3 ∧ U ∉ F ∧ Disjoint F (reserve J) ∧
      (∀ T ∈ F, T ≠ ∅ ∧ T ≠ pts) ∧ ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Cross pts S T := by
  obtain ⟨x,xd,ex,ok⟩ := safePoint budget cap
  obtain ⟨hp,hq,hr,pq,pr,qr,a,b,c⟩ := indices x xd
  obtain ⟨i,hi,xi⟩ := child_at hp a (ex _ hp)
  obtain ⟨j,hj,xj⟩ := child_at hq b (ex _ hq)
  obtain ⟨k,hk,xk⟩ := child_at hr c (ex _ hr)
  obtain ⟨ic,io⟩ := unchild hi
  obtain ⟨jc,jo⟩ := unchild hj
  obtain ⟨kc,ko⟩ := unchild hk
  have ab := cross_child ic jc (fun e => pq (io.symm.trans (e.trans jo))) xi xj
  have ac := cross_child ic kc (fun e => pr (io.symm.trans (e.trans ko))) xi xk
  have bc := cross_child jc kc (fun e => qr (jo.symm.trans (e.trans ko))) xj xk
  let F : Family := {row i,row j,row k}
  have exrow : ∀ S ∈ F, ∃ v ∈ kids, x ∈ row v ∧ S = row v := by
    intro S hs
    simp only [F,mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · exact ⟨i,ic,xi,rfl⟩
    · exact ⟨j,jc,xj,rfl⟩
    · exact ⟨k,kc,xk,rfl⟩
  refine ⟨F,?_,?_,?_,?_,?_,?_⟩
  · intro S hs
    obtain ⟨v,hv,xv,rfl⟩ := exrow S hs
    exact retained _ (kids_rows hv) (fun h => ok _ hv xv (mem_union_left _ h))
  · simp [F,cross_ne ab,cross_ne ac,cross_ne bc]
  · intro t
    obtain ⟨v,hv,xv,e⟩ := exrow U t
    exact new _ (kids_rows hv) (fun h => ok _ hv xv (mem_union_left _ h)) e.symm
  · apply disjoint_left.mpr
    intro S hs sub
    obtain ⟨v,hv,xv,rfl⟩ := exrow S hs
    rcases mem_union.mp sub with pp|jj
    · obtain ⟨p,hp',e⟩ := mem_image.mp pp
      have l := (sizes.1 p hp').1
      rw [e] at l
      have := (sizes.2.1 v hv).2
      omega
    · obtain ⟨t,ht,e⟩ := mem_image.mp jj
      exact ok _ (jk ht) (e.symm ▸ xv) (mem_union_right _ ht)
  · intro S hs
    obtain ⟨v,hv,xv,rfl⟩ := exrow S hs
    refine ⟨nonempty_iff_ne_empty.mp ⟨x,xv⟩,fun e => ?_⟩
    have := (sizes.2.1 v hv).2
    rw [e,pcard] at this
    omega
  · simp [F,ab,ac,bc,reverse_cross ab,reverse_cross ac,reverse_cross bc]

lemma sum_parents (w : Signal) :
    (∑ p ∈ par, ∑ x ∈ row p, w x) = 3 * (∑ x ∈ pts, w x) := by
  calc
    _ = ∑ p ∈ par, ∑ x ∈ pts, if x ∈ row p then w x else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [sum_ite_mem,inter_eq_right.mpr (rowSub (par_rows hp))]
    _ = _ := by
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro x hx
      have := valency x hx
      unfold stems at this
      rw [← sum_filter,sum_const,this,nsmul_eq_mul]
      norm_num

lemma from_reads {d : Signal} (h : ∀ p ∈ par, read pts (row p) d = 0) :
    (∑ x ∈ pts,d x) = 0 := by
  have a (p : ℕ) (hp : p ∈ par) :
      2 * (∑ x ∈ row p, d x) = ∑ x ∈ pts,d x := by
    have m := (zero_iff _).mp (h p hp)
    rwa [inter_eq_right.mpr (rowSub (par_rows hp))] at m
  have c := sum_congr (s₁ := par) rfl a
  rw [← mul_sum,sum_parents,sum_const,npar,nsmul_eq_mul] at c
  norm_num at c
  linarith


theorem independent (g : Live H L) (mem : U ∈ H) (new : Fresh L U)
    {J : Block} (jk : J ⊆ kids) (cap : ReserveOK J) :
    ∃ d : Signal, (∀ p ∈ par, ∑ x ∈ row p, d x = 0) ∧
      (∀ i ∈ J, i ∉ L → ∑ x ∈ row i, d x = 0) ∧ ∑ x ∈ U, d x ≠ 0 := by
  obtain ⟨F,sub,nf,out,dis,proper,cross⟩ := clear_triple g.budget g.retained jk cap new
  let skip := insert U (F ∪ reserve J)
  have k : skip.card < H.card := by
    have := (card_image_le (s := J) (f := row)).trans cap.1
    have := (card_image_le (s := par) (f := row)).trans npar.le
    have r : (reserve J).card ≤ 41 := by
      unfold reserve
      have := card_union_le (par.image row) (J.image row)
      omega
    have := card_union_le F (reserve J)
    have t := card_insert_le U (F ∪ reserve J)
    rw [g.count]
    unfold skip
    omega
  obtain ⟨E,e,o⟩ := outside_card k
  simp only [skip,mem_insert,mem_union,not_or] at o
  have sub' : F ⊆ H.erase E :=
    fun S hS => mem_erase.mpr ⟨fun he => o.2.1 (he ▸ hS),sub hS⟩
  have size : H.card ≤ pts.card + 4 := by rw [g.count,pcard]
  have pos : 3 ≤ pts.card := by rw [pcard];decide
  have f := ((criterion (card_pos.mp (by omega)) g.dom size).mp
    (g.recov.strict pos)).2 E e F (mem_powerset.mpr sub') nf.le proper
      (fun _ hi _ hj n => Or.inl (cross _ hi _ hj n))
  let M := H.erase E \ F
  have hu : U ∈ M := mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm o.1,mem⟩,out⟩
  have short : (M.erase U).card < pts.card := by
    have t := card_sdiff_add_card_eq_card sub'
    rw [card_erase_of_mem e,g.count,nf] at t
    rw [card_erase_of_mem hu,pcard]
    change M.card + 3 = 174 at t
    omega
  obtain ⟨d,⟨i,hi,di⟩,zero⟩ := null_read short
  have forces {S} (a : S ∈ H) (b : S ∈ reserve J) (ne : S ≠ U) :
      read pts S d = 0 := by
    apply zero
    exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨fun u => o.2.2 (u ▸ b),a⟩,disjoint_right.mp dis b⟩⟩
  have pa (p : ℕ) (hp : p ∈ par) : read pts (row p) d = 0 :=
    forces (g.parent p hp) (mem_union_left _ (mem_image_of_mem row hp))
      (new _ (par_rows hp) (g.kept p hp))
  have z := from_reads pa
  have test {S} (a : S ∈ H) : read pts S d = 0 ↔ ∑ x ∈ S, d x = 0 := by
    rw [zero_iff,inter_eq_right.mpr (mem_powerset.mp (g.dom a)),z]
    norm_num
  refine ⟨d,fun p hp => (test (g.parent _ hp)).mp (pa _ hp),?_,?_⟩
  · intro j hj jn
    have a := g.retained j (kids_rows (jk hj)) jn
    exact (test a).mp (forces a (mem_union_right _ (mem_image_of_mem row hj))
      (new _ (kids_rows (jk hj)) jn))
  · intro bad
    apply di
    apply f d _ i hi
    intro S hS
    by_cases h : S = U
    · rw [h]
      exact (test mem).mpr bad
    · exact zero S (mem_erase.mpr ⟨h,hS⟩)


/- Relabeling constraints, in arbitrary additive coefficients. -/
def touched (L : Block) := L.image owner
def clean (L : Block) := par \ touched L
def links (L : Block) := pairs.filter fun i => base i ∈ clean L
def broken (L : Block) := links L ∩ L
def fixed (L : Block) := ((clean L).image gap) ∪ (((links L) \ L).image tip)

lemma untouched (hp : p ∈ clean L) (h : owner i = p) : i ∉ L :=
  fun hi => (mem_sdiff.mp hp).2 (mem_image.mpr ⟨i,hi,h⟩)

lemma clean_sub : clean L ⊆ par := sdiff_subset
lemma touched_sub : touched L ⊆ par := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact own i

lemma goodOwner (hp : p ∈ clean L) : p ∉ L :=
  untouched hp (own_par (clean_sub hp))

lemma clean_links (L : Block) : (links L).card = 2 * (clean L).card := by
  unfold links
  rw [← sum_card_fiberwise_eq_card_filter]
  calc
    _ = ∑ _p ∈ clean L, 2 := sum_congr rfl fun p hp => armUnique.2.2 _ (clean_sub hp)
    _ = _ := by simp [mul_comm]

lemma fixed_count (L : Block) :
    (fixed L).card + (broken L).card + 3 * (touched L).card = 84 := by
  have sep : Disjoint ((clean L).image gap) (((links L) \ L).image tip) := by
    apply disjoint_left.mpr
    intro t ha hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨i,hi,e⟩ := mem_image.mp hb
    exact gap_tip (clean_sub hp) (mem_filter.mp (mem_sdiff.mp hi).1).1 e.symm
  have ih : Set.InjOn gap (clean L : Set ℕ) :=
    fun p hp q hq => armUnique.1 p (clean_sub hp) q (clean_sub hq)
  have ik : Set.InjOn tip (↑(links L \ L) : Set ℕ) := by
    intro i hi j hj
    exact armUnique.2.1 i (mem_filter.mp (mem_sdiff.mp hi).1).1 j
      (mem_filter.mp (mem_sdiff.mp hj).1).1
  have total := clean_links L
  have t := card_sdiff_add_card_eq_card (touched_sub (L := L))
  change (clean L).card + (touched L).card = _ at t
  rw [npar] at t
  rw [fixed,card_union_of_disjoint sep,card_image_of_injOn ih,card_image_of_injOn ik]
  have r := card_sdiff_add_card_inter (links L) L
  unfold broken
  omega

lemma fixed_sub (L : Block) : fixed L ⊆ pts := by
  intro x h
  rcases mem_union.mp h with a|b
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp a
    exact gp (clean_sub hp)
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp b
    exact tip_pt (mem_filter.mp (mem_sdiff.mp hi).1).1

lemma cancel_gap {G : Type} [AddCommGroup G] {w : ℕ → G} (hp : p ∈ par)
    (h : ∑ x ∈ row p, w x = 0) (c : ∀ j ∈ below p, ∑ x ∈ row j, w x = 0) :
    w (gap p) = 0 := by
  rwa [kids_total w hp,sum_eq_zero c,add_zero] at h

lemma tip_sum {G : Type} [AddCommGroup G] (w : ℕ → G) (h : i ∈ pairs) :
    ∑ x ∈ row i, w x = w (pivot i) + w (tip i) := by
  rw [pair_row h,pivot,sum_pair (gap_tip (baseP h) h)]

lemma fixed_zero {G : Type} [AddCommGroup G] {w : ℕ → G}
    (z : ∀ i ∈ rows, i ∉ L → ∑ x ∈ row i, w x = 0) {t} (m : t ∈ fixed L) :
    w t = 0 := by
  have zero {p} (hp : p ∈ clean L) : w (gap p) = 0 :=
    cancel_gap (clean_sub hp) (z _ (par_rows (clean_sub hp)) (goodOwner hp))
      fun _ hj => z _ (kids_rows (unchild hj).1) (untouched hp (unchild hj).2)
  rcases mem_union.mp m with ha|hb
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact zero hp
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    obtain ⟨l,n⟩ := mem_sdiff.mp hi
    obtain ⟨m,hp⟩ := mem_filter.mp l
    have h := z i (kids_rows (pair_kid m)) n
    rwa [tip_sum w m,pivot,zero hp,zero_add] at h


def repeated (L : Block) := (touched L).filter fun p =>
  2 ≤ (L.filter (fun i => owner i = p)).card

def nearOwner (p : ℕ) := pairs.filter fun i => owner i = p ∨ owner (mate i) = p

def charged (L : Block) (t : ℕ) := (broken L).filter fun i =>
  mate i ∉ L ∧ t ≠ pivot i ∧ t ∈ row (owner i) ∧ t ∈ row (owner (mate i))

lemma broken_pair (h : i ∈ broken L) : i ∈ pairs := (mem_filter.mp (mem_inter.mp h).1).1
lemma broken_base (h : i ∈ broken L) : base i ∈ clean L := (mem_filter.mp (mem_inter.mp h).1).2
lemma broken_lost (h : i ∈ broken L) : i ∈ L := (mem_inter.mp h).2

lemma repeat_budget (L : Block) : (touched L).card + (repeated L).card ≤ L.card := by
  have maps : Set.MapsTo owner L (touched L) := fun i hi => mem_image_of_mem _ hi
  unfold repeated
  conv => rhs; rw [card_eq_sum_card_fiberwise maps]
  have one : (touched L).card = ∑ _i ∈ touched L, (1:ℕ) := by simp
  rw [one,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have pos : 0 < (L.filter fun i => owner i = p).card := by
    obtain ⟨i,hi,e⟩ := mem_image.mp hp
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
  split <;> omega

lemma at_most_one (h : owner i ∉ repeated L) (m : i ∈ L) (n : j ∈ L) (e : owner j = owner i) :
    j = i := by
  have t : owner i ∈ touched L := mem_image_of_mem owner m
  have l : (L.filter fun j => owner j = owner i).card ≤ 1 := by
    by_contra! c
    exact h (mem_filter.mpr ⟨t,c⟩)
  exact card_le_one.mp l _ (mem_filter.mpr ⟨n,e⟩) _ (mem_filter.mpr ⟨m,rfl⟩)

set_option maxHeartbeats 2000000 in
lemma near_size : ∀ p ∈ par, (nearOwner p).card ≤ 4 := by decide +kernel

lemma armOptions (hi : i ∈ pairs) {j} (hj : j ∈ pairs) (eq : base j = base i) :
    j = i ∨ j = mate i := by
  have off : i ≠ mate i := fun e => own_ne hi (congrArg owner e)
  have e : armsAt (base i) = {i,mate i} := by
    apply (eq_of_subset_of_card_le _ _).symm
    · simp [insert_subset_iff,armsAt,hi,mateP hi,sameBase hi]
    · unfold armsAt
      rw [armUnique.2.2 _ (baseP hi)]
      simp [off]
  have h : j ∈ armsAt (base i) := mem_filter.mpr ⟨hj,eq⟩
  simpa [e] using h

lemma charge_budget (L : Block) {t} (ht : t ∈ pts) : (charged L t).card ≤ 2 := by
  apply le_trans _ (damage t ht)
  apply card_le_card_of_injOn base
  · intro i hi
    obtain ⟨bi,_,ne,xi,yi⟩ := mem_filter.mp hi
    have pi := broken_pair bi
    refine mem_filter.mpr ⟨baseP pi,ne,?_⟩
    intro j hj
    obtain ⟨pj,same⟩ := mem_filter.mp hj
    rcases armOptions pi pj same with rfl|rfl
    · exact xi
    · exact yi
  · intro i hi j hj e
    obtain ⟨bi,keep,_⟩ := mem_filter.mp hi
    have bj := (mem_filter.mp hj).1
    rcases armOptions (broken_pair bi) (broken_pair bj) e.symm with a|a
    · exact a.symm
    · exact (keep (a ▸ broken_lost bj)).elim



/-- A zero pivot belonging to a damaged parent can cost both directions of
a single lost pair. No pivot can be the extra point of a different overlap. -/
def sunk (L : Block) (t : ℕ) := L.filter fun j =>
  owner j ∉ repeated L ∧ gap (owner j) = t

def trouble (L : Block) (t : ℕ) := charged L t ∪
  (sunk L t).biUnion (fun j => ({j,mate j} : Block))

set_option maxHeartbeats 3000000 in
lemma noPivot : ∀ i ∈ pairs, ∀ p ∈ par, gap p ∈ row (owner i) →
    gap p ∈ row (owner (mate i)) → gap p = pivot i := by decide +kernel

lemma bad_count (L : Block) {t} (ht : t ∈ pts) : (trouble L t).card ≤ 2 := by
  by_cases e : sunk L t = ∅
  · simpa [trouble,e] using charge_budget L ht
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr e
  obtain ⟨jl,light,eq⟩ := mem_filter.mp hj
  have one : (sunk L t).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨ul,lu,eu⟩ := mem_filter.mp hu
    obtain ⟨vl,_,ev⟩ := mem_filter.mp hv
    exact (at_most_one lu ul vl (armUnique.1 _ (own v) _ (own u) (ev.trans eu.symm))).symm
  have zero : charged L t = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨b,_,n,ti,tm⟩ := mem_filter.mp hi
    rw [← eq] at ti tm n
    exact n (noPivot i (broken_pair b) _ (own j) ti tm)
  rw [trouble,zero,empty_union]
  apply le_trans (card_biUnion_le_card_mul _ _ 2 ?_) (by omega)
  intro i _
  exact (card_insert_le _ _).trans (by simp)

lemma dimmed {Z : Block}
    {i j} (avoid : i ∉ (Z \ fixed L).biUnion (trouble L))
    (lost : j ∈ L) (regular : owner j ∉ repeated L) (near : i = j ∨ i = mate j) :
    gap (owner j) ∉ Z := by
  intro hz
  have nf : gap (owner j) ∉ fixed L := by
    intro m
    rcases mem_union.mp m with a|b
    · obtain ⟨p,hp,eq⟩ := mem_image.mp a
      exact untouched hp (armUnique.1 _ (own j) _ (clean_sub hp) eq.symm) lost
    · obtain ⟨k,hk,eq⟩ := mem_image.mp b
      exact gap_tip (own j) (mem_filter.mp (mem_sdiff.mp hk).1).1 eq.symm
  apply avoid
  refine mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨hz,nf⟩,mem_union_right _ ?_⟩
  exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨lost,regular,rfl⟩,by simpa only [mem_insert,mem_singleton] using near⟩

/-- An uncovered member of a broken pair for which both neighboring parents
have lost at most one child. The last property controls their overlap. -/
structure Selected (L Z : Block) (i : ℕ) : Prop where
  brokenRow : i ∈ broken L
  left : owner i ∉ repeated L
  right : owner (mate i) ∉ repeated L
  bright : gap (owner i) ∉ Z
  other : mate i ∈ L → gap (owner (mate i)) ∉ Z
  rigid : ∀ t ∈ Z, mate i ∉ L → t ≠ pivot i →
    t ∈ row (owner i) → t ∈ row (owner (mate i)) → t ∈ fixed L

def loss (L : Block) := 2 * (touched L).card + 4 * L.card + (L ∩ pairs).card

lemma broken_size (L : Block) : (broken L).card ≤ (L ∩ pairs).card :=
  card_le_card fun _ hi => mem_inter.mpr ⟨broken_lost hi,broken_pair hi⟩

lemma loss_upper (L : Block) : loss L ≤ 7 * L.card := by
  have : (touched L).card ≤ L.card := card_image_le
  have : (L ∩ pairs).card ≤ L.card := card_le_card inter_subset_left
  unfold loss
  omega

lemma limited {Z : Block} (sub : fixed L ⊆ Z) (small : 2 * Z.card + loss L < 168) :
    L.card ≤ 27 := by
  have v := fixed_count L
  have b := broken_size L
  have y : (broken L).card ≤ (links L).card := card_le_card inter_subset_left
  have n := clean_links L
  have z := card_le_card sub
  have t := card_sdiff_add_card_eq_card (touched_sub (L := L))
  change (clean L).card + (touched L).card = _ at t
  rw [npar] at t
  unfold loss at small
  omega

theorem selection {Z : Block} (zd : Z ⊆ pts) (cap : 2 * Z.card + loss L < 168)
    (sub : fixed L ⊆ Z) : ∃ i, Selected L Z i := by
  let bad := (repeated L).biUnion nearOwner ∪ (Z \ fixed L).biUnion (trouble L)
  have k := broken_size L
  unfold loss at cap
  have r := repeat_budget L
  have v := fixed_count L
  have t := card_sdiff_add_card_eq_card sub
  have b : (broken L).card ≤ L.card := card_le_card inter_subset_right
  have w : (touched L).card ≤ L.card := card_image_le
  have y := card_biUnion_le_card_mul (repeated L) nearOwner 4
    fun p hp => near_size _ (touched_sub (mem_filter.mp hp).1)
  have z := card_biUnion_le_card_mul (Z \ fixed L) (trouble L) 2
    fun x hx => bad_count _ (zd (mem_sdiff.mp hx).1)
  have t' : bad.card < (broken L).card := by
    have un := card_union_le ((repeated L).biUnion nearOwner) ((Z \ fixed L).biUnion (trouble L))
    unfold bad
    omega
  obtain ⟨i,hi,good⟩ := outside_card t'
  have pi := broken_pair hi
  have left : owner i ∉ repeated L :=
    fun h => good (mem_union_left _ (mem_biUnion.mpr
      ⟨_,h,mem_filter.mpr ⟨pi,Or.inl rfl⟩⟩))
  have right : owner (mate i) ∉ repeated L :=
    fun h => good (mem_union_left _ (mem_biUnion.mpr
      ⟨_,h,mem_filter.mpr ⟨pi,Or.inr rfl⟩⟩))
  have avoid : i ∉ (Z \ fixed L).biUnion (trouble L) := fun h => good (mem_union_right _ h)
  refine ⟨i,hi,left,right,dimmed avoid (broken_lost hi) left (Or.inl rfl),
    fun h => dimmed avoid h right (Or.inr (mate2 pi).symm),?_⟩
  intro t hz ok ne xi yi
  by_contra no
  exact avoid (mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨hz,no⟩,
    mem_union_left _ (mem_filter.mpr ⟨hi,ok,ne,xi,yi⟩)⟩)


section Window
variable {G : Type} [AddCommGroup G]
open scoped Classical
noncomputable def blank (a : ℕ → G) := pts.filter fun x => a x = 0
def neutral (H : Family) (a : ℕ → G) := ∀ S ∈ H, ∑ x ∈ S, a x = 0

lemma live_fixed (g : Live H L) {a : ℕ → G} (w : neutral H a) :
    fixed L ⊆ blank a := by
  intro t h
  exact mem_filter.mpr ⟨fixed_sub L h,fixed_zero (fun j hj e => w _ (g.retained _ hj e)) h⟩

lemma charge_tip (g : Live H L) {a : ℕ → G} (w : neutral H a)
    (pi : i ∈ pairs) (cp : base i ∈ clean L) (li : i ∈ L)
    (reg : owner i ∉ repeated L) (br : gap (owner i) ∉ blank a) :
    a (tip i) ≠ 0 := by
  intro zero
  have rr := live_fixed g w (mem_union_left _ (mem_image_of_mem gap cp))
  have r : a (pivot i) = 0 := (mem_filter.mp rr).2
  apply br
  refine mem_filter.mpr ⟨gp (own i),cancel_gap (own i) (w _ (g.parent _ (own i))) ?_⟩
  intro j hj
  by_cases h : j ∈ L
  · have e := at_most_one reg li h (unchild hj).2
    rw [e,tip_sum _ pi,r,zero,zero_add]
  · exact w _ (g.retained _ (kids_rows (unchild hj).1) h)

/-- Fixing a tip requires only the children around its anchor and the arm itself. -/
lemma hold (h : t ∈ fixed L) : ∃ J : Block, J ⊆ kids ∧ J.card ≤ 7 ∧ toll J ≤ 23 ∧
    ∀ d : Signal, (∀ p ∈ par, ∑ x ∈ row p, d x = 0) →
      (∀ j ∈ J, j ∉ L → ∑ x ∈ row j, d x = 0) → d t = 0 := by
  rcases mem_union.mp h with l|r
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp l
    have m := clean_sub hp
    exact ⟨below p,filter_subset _ _,(sizes.2.2 p m).trans (by decide),(toll_below m).trans (by decide),
      fun d z a => cancel_gap m (z p m) fun j hj => a j hj (untouched hp (unchild hj).2)⟩
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp r
    obtain ⟨o,n⟩ := mem_sdiff.mp hi
    obtain ⟨pi,cl⟩ := mem_filter.mp o
    have hp := baseP pi
    refine ⟨insert i (below (base i)),insert_subset (pair_kid pi) (filter_subset _ _),
      (card_insert_le _ _).trans (Nat.succ_le_succ (sizes.2.2 _ hp)),toll_arm (pair_kid pi) hp,?_⟩
    intro d z a
    have h := a i (mem_insert_self _ _) n
    have k : d (gap (base i)) = 0 :=
      cancel_gap hp (z _ hp) fun j hj =>
        a j (mem_insert_of_mem hj) (untouched cl (unchild hj).2)
    rwa [tip_sum _ pi,pivot,k,zero_add] at h

/-- No new row is an old forced singleton, or the union of two such
singletons when one of them is a clean pivot. -/
lemma no_small (g : Live H L) (mem : U ∈ H) (new : Fresh L U)
    (hp : p ∈ clean L) (sub : U ⊆ {gap p,t}) (m : t ∈ fixed L) : False := by
  obtain ⟨J,jk,n,cost,holdJ⟩ := hold m
  have pp := clean_sub hp
  have cap : (below p ∪ J).card ≤ 13 :=
    (card_union_le _ _).trans (Nat.add_le_add (sizes.2.2 _ pp) n)
  obtain ⟨d,pa,ki,bad⟩ := independent g mem new (union_subset (filter_subset _ _) jk)
    ⟨cap,(toll_union _ _).trans (Nat.add_le_add (toll_below pp) cost)⟩
  have z := cancel_gap pp (pa _ pp) fun i h =>
    ki i (mem_union_left J h) (untouched hp (unchild h).2)
  have a := holdJ d pa fun i h => ki i (mem_union_right _ h)
  apply bad
  apply sum_eq_zero
  intro x hx
  have h := sub hx
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact z
  · exact a

end Window


def Local (p : ℕ) (U : Block) :=
  U ⊆ row p ∧ ∀ q ∈ par, U ⊆ row q → q = p

lemma neighbors (hp : p ∈ par) {y} (hy : y ∈ row p) :
    ∃ q ∈ par, ∃ r ∈ par, q ≠ p ∧ r ≠ p ∧ q ≠ r ∧ y ∈ row q ∧ y ∈ row r := by
  have pm : p ∈ stems y := stems_mem.mpr ⟨hp,hy⟩
  have n : 1 < ((stems y).erase p).card := by
    rw [card_erase_of_mem pm,valency _ (rowSub (par_rows hp) hy)]
    decide
  obtain ⟨q,hq,r,hr,ne⟩ := one_lt_card.mp n
  obtain ⟨qp,q'⟩ := mem_erase.mp hq
  obtain ⟨rp,r'⟩ := mem_erase.mp hr
  obtain ⟨a,b⟩ := stems_mem.mp q'
  obtain ⟨c,d⟩ := stems_mem.mp r'
  exact ⟨q,a,r,c,qp,rp,ne,b,d⟩

lemma last_neighbor (hp : p ∈ par) (q : ℕ)
    {t} (a : t ∈ row p) :
    ∃ r ∈ par, r ≠ p ∧ r ≠ q ∧ t ∈ row r := by
  obtain ⟨l,lm,r,rm,lp,rp,lr,v,w⟩ := neighbors hp a
  by_cases e : l = q
  · exact ⟨r,rm,rp,e ▸ lr.symm,w⟩
  · exact ⟨l,lm,lp,e,v⟩

/-- A new row sitting in only one parent is comparable with each old
child it touches. -/
lemma nesting (g : Live H L) (mem : U ∈ H) (loc : Local p U)
    (hi : i ∈ below p) (live : i ∉ L) (no : ¬ U ⊆ row i)
    {y} (yi : y ∈ row i) (yu : y ∈ U) : row i ⊆ U := by
  obtain ⟨ki,ip⟩ := unchild hi
  have hp : p ∈ par := ip ▸ own i
  obtain ⟨q,hq,r,hr,qp,rp,qr,yq,yr⟩ := neighbors hp (loc.1 yu)
  obtain ⟨v,qv,pv,rv⟩ := exclusive hq hp hr qp qr
  obtain ⟨w,rw,pw,qw⟩ := exclusive hr hp hq rp qr.symm
  have vi : v ∉ row i := fun h => pv (inside hi h)
  have wi : w ∉ row i := fun h => pw (inside hi h)
  have f : Fork pts H (row i) (row q) (row r) y := by
    refine ⟨⟨g.retained _ (kids_rows ki) live,g.parent _ hq,g.parent _ hr⟩,
      ⟨yi,yq,yr⟩,separate_child ki hq hr (ip ▸ qp.symm) (ip ▸ rp.symm) yi yq yr,
      ⟨v,qv,vi,rv⟩,⟨w,rw,wi,qw⟩,?_⟩
    have := (sizes.2.1 _ ki).2
    have := (sizes.1 _ hq).2
    have := (sizes.1 _ hr).2
    omega
  rcases forkSmall f pcard (g.short _ mem) g.dom g.free mem yu
    ⟨v,qv,vi,rv,fun h => pv (loc.1 h)⟩ ⟨w,rw,wi,qw,fun h => pw (loc.1 h)⟩ with a|a|a|a
  · exact (no a).elim
  · exact a
  · exact (qp (loc.2 _ hq a)).elim
  · exact (rp (loc.2 _ hr a)).elim


def restrictTo {G : Type} [Zero G] (U : Block) (w : ℕ → G) (x : ℕ) :=
  if x ∈ U then w x else 0

lemma part_sum {G : Type} [AddCommGroup G] (loc : Local p U) (hp : p ∈ par) (w : ℕ → G) :
    ∑ x ∈ U, w x = restrictTo U w (gap p) +
      ∑ i ∈ below p, ∑ x ∈ row i, restrictTo U w x := by
  rw [← kids_total _ hp]
  unfold restrictTo
  rw [sum_ite_mem,inter_eq_right.mpr loc.1]

lemma zero_part {G : Type} [AddCommGroup G] (g : Live H L) (mem : U ∈ H) (loc : Local p U)
    (hi : i ∈ below p) (live : i ∉ L) (no : ¬ U ⊆ row i)
    {w : ℕ → G} (z : ∑ x ∈ row i, w x = 0) : ∑ x ∈ row i, restrictTo U w x = 0 := by
  by_cases meet : ∃ x ∈ row i, x ∈ U
  · obtain ⟨x,xi,xu⟩ := meet
    have whole := nesting g mem loc hi live no xi xu
    rw [← z]
    exact sum_congr rfl fun x hx => ite_eq_left (whole hx)
  · exact sum_eq_zero fun x hx => ite_eq_right (show x ∉ U from fun m => meet ⟨x,hx,m⟩)

lemma forbid_anchor (g : Live H L) (mem : U ∈ H) (new : Fresh L U)
    (loc : Local p U) (cl : p ∈ clean L) (a : gap p ∈ U) : False := by
  have hp := clean_sub cl
  obtain ⟨d,pa,ki,bad⟩ := independent g mem new (show below p ⊆ kids from filter_subset _ _)
    ⟨(sizes.2.2 _ hp).trans (by decide),(toll_below hp).trans (by decide)⟩
  have z (j) (hj : j ∈ below p) := ki j hj (untouched cl (unchild hj).2)
  have y : restrictTo U d (gap p) = 0 := by
    simp [restrictTo,cancel_gap hp (pa p hp) z]
  apply bad
  rw [part_sum loc hp,y,zero_add]
  exact sum_eq_zero fun j hj =>
    zero_part g mem loc hj (untouched cl (unchild hj).2) (fun h => gap_miss hp hj (h a)) (z _ hj)

/-- Within a parent with a broken two-point row the only possible extra
terms come from the pivot and the other two distinguished points. -/
lemma isolated_sum {G : Type} [AddCommGroup G] (g : Live H L) (mem : U ∈ H)
    (loc : Local (owner i) U) (pi : i ∈ pairs) (li : i ∈ L)
    (reg : owner i ∉ repeated L) (xu : pivot i ∈ U)
    {w : ℕ → G} (zero : ∀ j ∈ below (owner i), j ∉ L → ∑ x ∈ row j, w x = 0) :
    ∑ x ∈ U, w x = restrictTo U w (gap (owner i)) +
      (w (pivot i) + restrictTo U w (tip i)) := by
  rw [part_sum loc (own i),sum_eq_single_of_mem i (child (pair_kid pi))]
  · rw [tip_sum _ pi]
    simp [restrictTo,xu]
  · intro j hj ne
    have la : j ∉ L := fun h => ne (at_most_one reg li h (unchild hj).2)
    have no : ¬ U ⊆ row j := fun h =>
      ne (child_unique hj (child (pair_kid pi)) (h xu) (in_pair pi).1)
    exact zero_part g mem loc hj la no (zero j hj la)

lemma forbid_broken {G : Type} [AddCommGroup G] {a : ℕ → G}
    (g : Live H L) (w : neutral H a) (mem : U ∈ H) (new : Fresh L U)
    (loc : Local (owner i) U) (pi : i ∈ pairs) (li : i ∈ L)
    (cp : base i ∈ clean L) (reg : owner i ∉ repeated L) (xu : pivot i ∈ U)
    (bright : gap (owner i) ∉ blank a)
    (lack : gap (owner i) ∉ U ∨ tip i ∉ U) : False := by
  classical
  have active : a (gap (owner i)) ≠ 0 :=
    fun e => bright (mem_filter.mpr ⟨gp (own i),e⟩)
  have tip_live := charge_tip g w pi cp li reg bright
  have z := live_fixed g w (mem_union_left _ (mem_image_of_mem gap cp))
  have x0 : a (pivot i) = 0 := (mem_filter.mp z).2
  have h := isolated_sum g mem loc pi li reg xu (w := a)
    (fun j hj n => w _ (g.retained _ (kids_rows (unchild hj).1) n))
  rw [w _ mem,x0,zero_add] at h
  have off : gap (owner i) ∉ U ∧ tip i ∉ U := by
    by_cases b : gap (owner i) ∈ U <;> by_cases t : tip i ∈ U <;>
      simp [restrictTo,b,t,Ne.symm active,Ne.symm tip_live] at lack h ⊢
  have cap : (below (base i) ∪ below (owner i)).card ≤ 13 := by
    have l := sizes.2.2 _ (baseP pi)
    have r := sizes.2.2 _ (own i)
    have := card_union_le (below (base i)) (below (owner i))
    omega
  have sub : below (base i) ∪ below (owner i) ⊆ kids :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  obtain ⟨d,pa,ki,bad⟩ := independent g mem new sub ⟨cap,by
    have := toll_union (below (base i)) (below (owner i))
    have := toll_below (baseP pi)
    have := toll_below (own i)
    omega⟩
  have dx := cancel_gap (baseP pi) (pa _ (baseP pi)) fun j hj =>
    ki _ (mem_union_left _ hj) (untouched cp (unchild hj).2)
  apply bad
  rw [isolated_sum g mem loc pi li reg xu (w := d)
    (fun j hj => ki j (mem_union_right _ hj))]
  simp [restrictTo,pivot,off.1,off.2,dx]


/-- A point shared by two children and a third parent. Their two
private witnesses are both outside the intersection of the owners. -/
lemma no_corner {b c : ℕ} (g : Live H L) (u : U ∈ H)
    (hi : i ∈ below b) (hj : j ∈ below c) (hp : p ∈ par)
    (bc : b ≠ c) (bp : b ≠ p) (cp : c ≠ p)
    (li : i ∉ L) (lj : j ∉ L)
    (ub : U ⊆ row b) (uc : U ⊆ row c)
    (ui : ¬ U ⊆ row i) (uj : ¬ U ⊆ row j) (up : ¬ U ⊆ row p)
    (ti : t ∈ row i) (tj : t ∈ row j) (tp : t ∈ row p) (tu : t ∈ U) : False := by
  obtain ⟨ki,ib⟩ := unchild hi
  obtain ⟨kj,jc⟩ := unchild hj
  have bh : b ∈ par := ib ▸ own i
  have ch : c ∈ par := jc ▸ own j
  obtain ⟨v,vb,vc,vp⟩ := separate_child ki ch hp (ib ▸ bc) (ib ▸ bp)
    ti (inside hj tj) tp
  obtain ⟨w,wc,wb,wp⟩ := separate_child kj bh hp (jc ▸ bc.symm) (jc ▸ cp)
    tj (inside hi ti) tp
  obtain ⟨z,zp,zb,zc⟩ := exclusive hp bh ch bp.symm cp.symm
  have vi : v ∉ row j := fun m => vc (inside hj m)
  have wj : w ∉ row i := fun m => wb (inside hi m)
  have fork : Fork pts H (row p) (row i) (row j) t := by
    refine ⟨⟨g.parent _ hp,g.retained _ (kids_rows ki) li,g.retained _ (kids_rows kj) lj⟩,
      ⟨tp,ti,tj⟩,⟨z,zp,fun h => zb (inside hi h),fun h => zc (inside hj h)⟩,
      ⟨v,vb,vp,vi⟩,⟨w,wc,wp,wj⟩,?_⟩
    have := (sizes.1 _ hp).2
    have := (sizes.2.1 _ ki).2
    have := (sizes.2.1 _ kj).2
    omega
  rcases forkSmall fork pcard (g.short _ u) g.dom g.free u tu
    ⟨v,vb,vp,vi,fun m => vc (uc m)⟩ ⟨w,wc,wp,wj,fun m => wb (ub m)⟩ with e|e|e|e
  · exact up e
  · exact zb (ub (e zp))
  · exact ui e
  · exact uj e

lemma sharing {Z : Block} (s : Selected L Z i) (g : Live H L) (u : U ∈ H)
    (xu : pivot i ∈ U) (ub : U ⊆ row (owner i)) (uc : U ⊆ row (owner (mate i)))
    {t} (tu : t ∈ U) (ne : t ≠ pivot i) :
    mate i ∉ L ∧ U ⊆ {pivot i,t} := by
  have pi := broken_pair s.brokenRow
  have mi := mateP pi
  have bc := own_ne pi
  have xb := in_owner pi
  have xc := uc xu
  have both {y} (yu : y ∈ U) (yn : y ≠ pivot i) (p : ℕ) (hp : p ∈ par) :
      y ≠ gap p := by
    intro e
    apply yn
    rw [e]
    exact noPivot i pi p hp (e ▸ ub yu) (e ▸ uc yu)
  have must {y} (yu : y ∈ U) (yn : y ≠ pivot i) :
      ∃ j ∈ below (owner (mate i)), y ∈ row j ∧ j ∈ L ∧ j ≠ mate i := by
    have yb := ub yu
    have yc := uc yu
    obtain ⟨k,hk,yk⟩ := child_at (own i) yb (both yu yn _ (own i))
    obtain ⟨j,hj,yj⟩ := child_at (own (mate i)) yc (both yu yn _ (own (mate i)))
    obtain ⟨p,hp,pb,pc,yp⟩ := last_neighbor (own i) (owner (mate i)) yb
    have xp : pivot i ∉ row p := by
      intro v
      have f := stems_mem.mpr ⟨hp,v⟩
      rw [pivotStems pi] at f
      simp only [mem_insert,mem_singleton,pb,pc,or_false] at f
      exact yn (privateEdge pi (f ▸ yp) yb)
    have xk : pivot i ∉ row k := fun h =>
      yn (transversal (unchild hk).1 (own (mate i))
        (fun e => bc ((unchild hk).2.symm.trans e)) yk yc h xc)
    have xj : pivot i ∉ row j := fun h =>
      yn (transversal (unchild hj).1 (own i)
        (fun e => bc.symm ((unchild hj).2.symm.trans e)) yj yb h xb)
    have lk : k ∉ L := by
      intro m
      have e := at_most_one s.left (broken_lost s.brokenRow) m (unchild hk).2
      exact xk (e.symm ▸ (in_pair pi).1)
    refine ⟨j,hj,yj,?_,?_⟩
    · by_contra n
      exact no_corner g u hk hj hp bc pb.symm pc.symm lk n ub uc
        (fun h => xk (h xu)) (fun h => xj (h xu)) (fun h => xp (h xu)) yk yj yp yu
    · intro e
      apply xj
      rw [e,← pivot_mate pi]
      exact (in_pair mi).1
  obtain ⟨j,hj,tj,lj,jm⟩ := must tu ne
  refine ⟨fun m => jm (at_most_one s.right m lj (unchild hj).2),?_⟩
  intro y hy
  rw [mem_insert,mem_singleton]
  by_cases h : y = pivot i
  · exact Or.inl h
  obtain ⟨v,hv,yv,lv,_⟩ := must hy h
  have e : v = j := by
    have light : owner j ∉ repeated L := (unchild hj).2.symm ▸ s.right
    exact at_most_one light lj lv ((unchild hv).2.trans (unchild hj).2.symm)
  exact Or.inr (transversal (unchild hj).1 (own i)
    (fun d => bc.symm ((unchild hj).2.symm.trans d)) (e ▸ yv) (ub hy) tj (ub tu))


lemma no_double {G : Type} [AddCommGroup G] {a : ℕ → G} (s : Selected L (blank a) i)
    (g : Live H L) (w : neutral H a) (u : U ∈ H) (new : Fresh L U)
    (xu : pivot i ∈ U) (ub : U ⊆ row (owner i)) (uc : U ⊆ row (owner (mate i))) :
    False := by
  classical
  have cl := broken_base s.brokenRow
  have m : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap cl)
  by_cases small : U ⊆ {pivot i}
  · exact no_small g u new cl (t := pivot i) (fun _ hy => mem_insert_of_mem (small hy)) m
  obtain ⟨t,ht⟩ := sdiff_nonempty.mpr small
  simp only [mem_sdiff,mem_singleton] at ht
  obtain ⟨live,sub⟩ := sharing s g u xu ub uc ht.1 ht.2
  have e : U = {pivot i,t} := Subset.antisymm sub (by simp [insert_subset_iff,xu,ht.1])
  have z : a (pivot i) = 0 := (mem_filter.mp (live_fixed g w m)).2
  have k := w _ u
  rw [e,sum_pair (Ne.symm ht.2),z,zero_add] at k
  have d := mem_powerset.mp (g.dom u) ht.1
  exact no_small g u new cl sub (s.rigid t (mem_filter.mpr ⟨d,k⟩)
    live ht.2 (ub ht.1) (uc ht.1))

lemma alone (g : Live H L) (u : U ∈ H) (new : Fresh L U) (cp : base i ∈ clean L)
    (xu : pivot i ∈ U) (sub : U ⊆ {pivot i}) : False := by
  have m : pivot i ∈ fixed L := mem_union_left _ (mem_image_of_mem gap cp)
  have e : U = {pivot i} := Subset.antisymm sub (singleton_subset_iff.mpr xu)
  exact no_small g u new cp (t := pivot i)
    (by rw [e];exact singleton_subset_iff.mpr (mem_insert_self _ _)) m

lemma must_sit (g : Live H L) (mem : U ∈ H) (new : Fresh L U) :
    ∃ p ∈ par, U ⊆ row p := by
  by_contra! wide
  obtain ⟨d,pa,_,bad⟩ := independent g mem new (empty_subset kids) reserveEmpty
  exact bad (wide_zero g.toGeometry mem wide pa)

lemma single_parent {G : Type} [AddCommGroup G] {a : ℕ → G} (s : Selected L (blank a) i)
    (g : Live H L) (w : neutral H a) (u : U ∈ H) (new : Fresh L U) (xu : pivot i ∈ U) :
    Local (base i) U ∨ Local (owner i) U ∨ Local (owner (mate i)) U := by
  have pi := broken_pair s.brokenRow
  have cp := broken_base s.brokenRow
  have ys : ∃ y ∈ U, y ≠ pivot i := by
    by_contra! no
    exact alone g u new cp xu fun _ h => mem_singleton.mpr (no _ h)
  obtain ⟨y,yu,yn⟩ := ys
  have al (sub : U ⊆ row (base i)) (b : U ⊆ row (owner i)) :=
    yn (privateEdge pi (sub yu) (b yu))
  have ar (sub : U ⊆ row (base i)) (b : U ⊆ row (owner (mate i))) : False := by
    apply yn
    rw [← pivot_mate pi]
    exact privateEdge (mateP pi) (by rw [sameBase pi]; exact sub yu) (b yu)
  have bc := no_double s g w u new xu
  have pick {p} (hp : p ∈ par) (sub : U ⊆ row p) :
      p = base i ∨ p = owner i ∨ p = owner (mate i) := by
    have k := stems_mem.mpr ⟨hp,sub xu⟩
    simpa only [pivotStems pi,mem_insert,mem_singleton] using k
  obtain ⟨p,hp,sub⟩ := must_sit g u new
  rcases pick hp sub with rfl|rfl|rfl
  · left
    refine ⟨sub,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact e
    · exact (al sub (e ▸ h)).elim
    · exact (ar sub (e ▸ h)).elim
  · right; left
    refine ⟨sub,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact (al (e ▸ h) sub).elim
    · exact e
    · exact (bc sub (e ▸ h)).elim
  · right; right
    refine ⟨sub,?_⟩
    intro q hq h
    rcases pick hq h with e|e|e
    · exact (ar (e ▸ h) sub).elim
    · exact (bc (e ▸ h) sub).elim
    · exact e

lemma old_exclusive (pi : i ∈ pairs) (hj : j ∈ rows) (xj : pivot i ∈ row j)
    (gout : gap (owner i) ∉ row j) (zout : tip (mate i) ∉ row j) :
    j = base i ∨ j = i := by
  have pick {p} (hp : p ∈ par) (h : pivot i ∈ row p) :
      p = base i ∨ p = owner i ∨ p = owner (mate i) := by
    have k := stems_mem.mpr ⟨hp,h⟩
    simpa only [pivotStems pi,mem_insert,mem_singleton] using k
  rcases all_rows hj with h|h
  · rcases pick h xj with e|e|e
    · exact Or.inl e
    · exact (gout (e.symm ▸ memberGap (own i))).elim
    · exact (zout (e.symm ▸ tip_owner (mateP pi))).elim
  · have c := child h
    rcases pick (own j) (inside c xj) with e|e|e
    · exact (gap_miss (baseP pi) (e ▸ c : j ∈ below (base i)) xj).elim
    · exact Or.inr (child_unique (e ▸ c) (child (pair_kid pi)) xj (in_pair pi).1)
    · have d := child_unique (e ▸ c : j ∈ below (owner (mate i)))
        (child (pair_kid (mateP pi))) xj (by rw [← pivot_mate pi];exact (in_pair (mateP pi)).1)
      exact (zout (d.symm ▸ (in_pair (mateP pi)).2)).elim

lemma no_reverse (pi : i ∈ pairs) (hp : p ∈ par) (sub : U ⊆ row p)
    (gu : gap (owner i) ∈ U) (zu : tip (mate i) ∈ U) : False :=
  (not_both pi hp).elim (fun h => h (sub gu)) (fun h => h (sub zu))

/-- Erase the clean base. The one missing arm admits no valid replacement. -/
lemma contradiction {G : Type} [AddCommGroup G] {a : ℕ → G} (s : Selected L (blank a) i)
    (g : Live H L) (w : neutral H a) : False := by
  have pi := broken_pair s.brokenRow
  have cp := broken_base s.brokenRow
  have li := broken_lost s.brokenRow
  have mi := mateP pi
  have xy : pivot i ≠ gap (owner i) :=
    fun e => base_ne pi (armUnique.1 _ (baseP pi) _ (own i) e)
  obtain ⟨U,hu,sep⟩ := g.recov.separate (g.parent _ (baseP pi))
    (gp (baseP pi)) (gp (own i)) (tip_pt mi) xy (gap_tip (baseP pi) mi) (gap_tip (own i) mi)
  obtain ⟨ne,u⟩ := mem_erase.mp hu
  have new : Fresh L U := by
    intro j hj lj e
    subst U
    rcases sep with ⟨x,y,z⟩|⟨_,y,z⟩
    · exact (old_exclusive pi hj x y z).elim (fun eq => ne (congrArg row eq))
        (fun eq => lj (eq.symm ▸ li))
    · rcases all_rows hj with h|h
      · exact no_reverse pi h Subset.rfl y z
      · exact no_reverse pi (own j) (inside (child h)) y z
  rcases sep with ⟨x,y,z⟩|⟨_,y,z⟩
  · rcases single_parent s g w u new x with loc|loc|loc
    · exact forbid_anchor g u new loc cp x
    · exact forbid_broken g w u new loc pi li cp s.left x s.bright (.inl y)
    · have xm : pivot (mate i) ∈ U := by rw [pivot_mate pi]; exact x
      by_cases m : mate i ∈ L
      · exact forbid_broken g w u new loc mi m (by rw [sameBase pi];exact cp)
          s.right xm (s.other m) (.inr z)
      have sub : U ⊆ row (mate i) := by
        by_contra no
        exact z (nesting g u loc (child (pair_kid mi)) m no (in_pair mi).1 xm (in_pair mi).2)
      apply alone g u new cp x
      intro t ht
      have b := sub ht
      rw [pair_row mi,pivot_mate pi,mem_insert,mem_singleton] at b
      exact mem_singleton.mpr (b.resolve_right (fun e => z (e ▸ ht)))
  · obtain ⟨p,hp,sub⟩ := must_sit g u new
    exact no_reverse pi hp sub y z

/-- The indexed version allows repeated or complementary readings. -/
def Indexed {α : Type} [DecidableEq α] (M : Finset α) (c : α → Block) : Prop :=
  ∀ E ∈ M, ∀ w v : Signal,
    (∀ x ∈ pts, 0 ≤ w x) → 3 ≤ (pts.filter (fun i => 0 < w i)).card →
    (∀ x ∈ pts, 0 ≤ v x) → 3 ≤ (pts.filter (fun i => 0 < v i)).card →
    (∀ U ∈ M.erase E, read pts (c U) w ^ 2 = read pts (c U) v ^ 2) →
    ∀ i ∈ pts, w i = v i

variable {α : Type} [DecidableEq α] {M : Finset α} {c : α → Block}

/-- Any collision in the unsigned measurements spends an extra row of rank,
even if the colliding indices are kept during the erasure. -/
lemma no_collision (count : M.card = 175) (dom : M.image c ⊆ pts.powerset)
    (recov : Indexed M c) (n : L.card ≤ 27)
    (ret : ∀ i ∈ rows, i ∉ L → row i ∈ M.image c) : Set.InjOn c (↑M : Set α) := by
  have fresh : Fresh L pts := by
    intro i hi _ e
    rcases all_rows hi with hp|hk
    · have h := (sizes.1 i hp).2
      rw [e,pcard] at h
      omega
    · have h := (sizes.2.1 i hk).2
      rw [e,pcard] at h
      omega
  obtain ⟨F,sub,nf,_,_,proper,cross⟩ := clear_triple n ret (empty_subset kids) reserveEmpty fresh
  obtain ⟨m,pos,bal⟩ := threeMass nf.le (D := pts) (by
    intro S hs
    have incl := mem_powerset.mp (dom (sub hs))
    rw [Split,inter_eq_right.mpr incl]
    exact ⟨nonempty_iff_ne_empty.mpr (proper S hs).1,
      nonempty_iff_ne_empty.mpr (fun e =>
        (proper S hs).2 (Subset.antisymm incl (sdiff_eq_empty_iff_subset.mp e)))⟩)
    (fun _ hs _ ht ne => .inl (cross _ hs _ ht ne))
  have rank (E) (e : E ∈ M) : 171 ≤ ((M.erase E).image c \ F).card := by
    by_contra! bad
    obtain ⟨d,⟨x,hx,b⟩,h⟩ := null_read (show ((M.erase E).image c \ F).card < pts.card from
      by rwa [pcard])
    have strict (w v : Signal) (p : ∀ x ∈ pts, 0 < w x ∧ 0 < v x)
        (eq : ∀ S ∈ (M.erase E).image c, read pts S w ^ 2 = read pts S v ^ 2) :
        ∀ y ∈ pts, w y = v y := by
      apply recov E e w v (fun i hi => (p i hi).1.le) _ (fun i hi => (p i hi).2.le)
      · rw [filter_true_of_mem (fun i hi => (p i hi).2),pcard]; decide
      · exact fun _ hU => eq _ (mem_image_of_mem c hU)
      · rw [filter_true_of_mem (fun i hi => (p i hi).1),pcard]; decide
    exact b (perturb pos bal strict d h x hx)
  intro V hv W hw f
  obtain ⟨S,hs,hv'⟩ := outside_card (show ({c V} : Family).card < ((M.erase V).image c \ F).card
    by have := rank V hv;rw [card_singleton];omega)
  obtain ⟨es,ns⟩ := mem_sdiff.mp hs
  obtain ⟨E,he,rfl⟩ := mem_image.mp es
  have e := mem_of_mem_erase he
  have keep : F ⊆ (M.erase E).image c := by
    intro T ht
    obtain ⟨U,hu,rfl⟩ := mem_image.mp (sub ht)
    exact mem_image_of_mem c (mem_erase.mpr ⟨fun z => ns (z ▸ ht),hu⟩)
  have sz := card_sdiff_add_card_eq_card keep
  have r := rank E e
  have lim := card_image_le (s := M.erase E) (f := c)
  have k := card_erase_of_mem e
  have inj := card_image_iff.mp (show ((M.erase E).image c).card = (M.erase E).card by omega)
  have ne : c E ≠ c V := fun a => hv' (mem_singleton.mpr a)
  exact inj (mem_erase.mpr ⟨fun a => ne (congrArg c a.symm),hv⟩)
    (mem_erase.mpr ⟨fun a => ne ((congrArg c a.symm).trans f.symm),hw⟩) f

/-- Arbitrary additive conservation laws cost at least a half unit per
isolated broken arm in addition to the immediate singleton constraints. -/
theorem tradeoff {G : Type} [AddCommGroup G] (a : ℕ → G)
    (count : M.card = 175) (dom : M.image c ⊆ pts.powerset)
    (short : ∀ U ∈ M.image c, U.card ≤ 85) (recov : Indexed M c)
    (w : neutral (M.image c) a)
    (lost : L ⊆ rows) (retained : ∀ i ∈ rows, i ∉ L → row i ∈ M.image c)
    (kept : ∀ p ∈ par, p ∉ L) :
    168 ≤ 2 * (blank a).card + loss L := by
  classical
  by_contra! cap
  have sub : fixed L ⊆ blank a := fun _ ht =>
    mem_filter.mpr ⟨fixed_sub L ht,fixed_zero (fun j hj lj => w _ (retained _ hj lj)) ht⟩
  have budget := limited sub cap
  have inj := no_collision count dom recov budget retained
  have nh := (card_image_of_injOn inj).trans count
  have strict : Sparse pts (M.image c) := by
    intro S hs w v pw sw pv sv eq
    obtain ⟨E,e,rfl⟩ := mem_image.mp hs
    apply recov E e w v pw sw pv sv
    intro U hu
    obtain ⟨ne,h⟩ := mem_erase.mp hu
    exact eq _ (mem_erase.mpr ⟨fun f => ne (inj h e f),mem_image_of_mem c h⟩)
  obtain ⟨i,s⟩ := selection (filter_subset _ _) cap sub
  have len : 3 ≤ pts.card := by rw [pcard];decide
  have g : Live (M.image c) L :=
    ⟨⟨dom,short,fun p hp => retained p (par_rows hp) (kept p hp),
      fourFree (card_pos.mp (by omega)) dom (by rw [nh,pcard]) (strict.strict len)⟩,
      nh,strict,lost,budget,kept,retained⟩
  exact contradiction s g w

/-- The integral incidence lattice is more restrictive than the real row
span. Its singleton coordinates give simultaneous constraints in every group. -/
def basis (x : ℕ) : ℕ → ℤ := Pi.single x 1
def lattice (H : Family) : Submodule ℤ (ℕ → ℤ) :=
  Submodule.span ℤ ((fun U : Block => ∑ x ∈ U, basis x) '' (↑H : Set Block))

open scoped Classical in
noncomputable def singles (H : Family) := pts.filter fun x => basis x ∈ lattice H

theorem singleton_bound (count : M.card = 175) (dom : M.image c ⊆ pts.powerset)
    (short : ∀ U ∈ M.image c, U.card ≤ 85) (recov : Indexed M c)
    (lost : L ⊆ rows) (retained : ∀ i ∈ rows, i ∉ L → row i ∈ M.image c)
    (kept : ∀ p ∈ par, p ∉ L) :
    168 ≤ 2 * (singles (M.image c)).card + loss L := by
  classical
  let T := lattice (M.image c)
  let a := fun x => T.mkQ (basis x)
  have w : neutral (M.image c) a := by
    intro U hu
    unfold a
    rw [← map_sum,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨U,hu,rfl⟩
  have eq : singles (M.image c) = blank a := by
    apply filter_congr
    intro x _
    exact (Submodule.Quotient.mk_eq_zero T).symm
  rw [eq]
  exact tradeoff a count dom short recov w lost retained kept

end TapeRigidity

open TapeRigidity

theorem Conjectures.TriangleLogSaving.WeightedRowLoss : (by
  classical
  exact
    let D := Finset.range 171
    let I := Finset.range 175
    let tape : ℕ := 44828133989530488373263082299836426084311983731031720275328120302016306649887866777064797597114316820747537550718859974748651730371454182424207614336774313020739855768786701788042274285836511586249677956376761496480060089294351973462150824699349763210653111723466436092959943511108255679061022551358114317859170307996577861333750629210046290692591432987926870701447697380811336519077246601056929021531724319467166391936302803717269921935057762170165026215325762561145272574695332644195857479593241363093247507621644765769039545557802380721683805234597234039131129095648503627302729232474889356612310787196624037070443177108119770908294007561420873114902211618181891681068794951341668512469342516562939243215973569273528518728430362225865036876555473953115478047423822162674514496420028030862025787778299054804416208262304726861844074259297984219520263925888306915494207442645775711424153701234038446937798594497877781556085572340350760892699694938635930432537284344543211031301570975885567929675517231309286934934390924007144684105444363657685503082820887700544988426310807581674169723132806043992972910539236568024472651134552850884209341653740586582047433974221363063763875847814845473740691062262759191614658907870086103571250642941790162862518893603804989739795875702389367766275062457878414869504118152704149646440608715851557268969095214491016935080761491705759049135823252847311666960084879096292191649468695193918569376268250310370390368379975488006813584996365933822695625762831250855074244176495443809388583210017664099353784900714571585226838187532916729544610465003033042296124029289335042181777027903612933167533852152142737786944017469168649524933930882116974639605692397848239749525615058735551955573581252277587014592242888114026459915893169721502494891351877686572266472881969251455626696386716190836547569749423087267151550471806861196196348130070895047479666732313809581074261188526632594929799047401486841308872038373459394898453917307162102371340434362328338789324106251891376198132367360910714145123028589385371866515536734893771223003247534709439408983061160675123431922714873340859555393261279487847238375344977805249864331238927401843707184532476898648795857350079951691293399818635091085555313585278057127754914931803196992423507573591436125319985257948920317553095817061424184443028654646546223881949153723972656675122408686316575895224461038672191582977604849802991671193577781971118541134844958040063807128934934621182370978308105806132347649
    let R := fun i : ℕ => D.filter fun x =>
      ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
    let good := fun w : ℕ → ℝ =>
      (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
    let measure := fun (U : Finset ℕ) (w : ℕ → ℝ) =>
      (∑ x ∈ D, if x ∈ U then -w x else w x)^2
    let e := fun x : ℕ => (Pi.single x 1 : ℕ → ℤ)
    ∀ (α : Type) [DecidableEq α] (J : Finset α) (c : α → Finset ℕ),
      let H := J.image c
      let L := I.filter fun i => R i ∉ H
      let t := (L.image fun i => i % 28).card
      let s := (L ∩ Finset.Ico 28 84).card
      let W := Submodule.span ℤ ((fun U : Finset ℕ => ∑ x ∈ U, e x) '' (↑H : Set (Finset ℕ)))
      let Z := D.filter fun x => e x ∈ W
      J.card = 175 →
      (∀ i ∈ J, c i ⊆ D ∧ (c i).card ≤ 85) →
      (∀ p ∈ Finset.range 28, R p ∈ H) →
      (∀ j ∈ J, ∀ w v : ℕ → ℝ, good w → good v →
        (∀ i ∈ J.erase j, measure (c i) w = measure (c i) v) → ∀ x ∈ D, w x = v x) →
      168 ≤ 2 * Z.card + 2 * t + 4 * L.card + s) := by
  classical
  intro D I tape R good measure e α dec J c H L t s W Z count dom kept recov
  have readRow (i : ℕ) (hi : i ∈ rows) : R i = row i := (original hi).symm
  have sub : H ⊆ pts.powerset := by
    intro U h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (dom i hi).1
  have short : ∀ U ∈ H, U.card ≤ 85 := by
    intro U h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (dom i hi).2
  have safe : Indexed J c := by
    intro j hj w v pw sw pv sv
    exact recov j hj w v ⟨pw,sw⟩ ⟨pv,sv⟩
  rw [Nat.add_assoc (2 * Z.card) (2 * t) (4 * L.card),Nat.add_assoc (2 * Z.card)]
  apply singleton_bound (L := L) count sub short safe (filter_subset _ _)
  · intro i hi h
    rw [← readRow _ hi]
    by_contra absent
    exact h (mem_filter.mpr ⟨hi,absent⟩)
  · intro p hp h
    exact (mem_filter.mp h).2 (kept p hp)
