import Mathlib
import Conjectures.TriangleLogSaving.Ka02

/- Ratio bands in finite signed phase retrieval. The common part of two
balanced sets has exactly as much mass as their joint exterior. For a
singleton intersection at the critical ratio this determines every
exterior coordinate, separately in both signals. -/
namespace BalancedBand

open Finset
abbrev Signal := ℕ → ℝ

def Band (D : Finset ℕ) (c : ℝ) (w : Signal) :=
  (∀ x ∈ D, 0 < w x) ∧ ∀ x ∈ D, ∀ y ∈ D, w x ≤ c * w y

def read (D U : Finset ℕ) (w : Signal) :=
  (∑ x ∈ D, w x) - 2 * ∑ x ∈ U, w x

variable {D U V : Finset ℕ} {m w v : Signal} {c : ℝ}

lemma read_eq (sub : U ⊆ D) (w : Signal) :
    (∑ x ∈ D, if x ∈ U then -w x else w x) = read D U w := by
  unfold read
  have eq : (∑ x ∈ U, w x) = ∑ x ∈ D, if x ∈ U then w x else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr sub]
  rw [eq, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by split <;> ring

lemma exterior (hu : U ⊆ D) (hv : V ⊆ D) (a : read D U m = 0) (b : read D V m = 0) :
    ∑ x ∈ D \ (U ∪ V), m x = ∑ x ∈ U ∩ V, m x := by
  unfold read at a b
  linarith only [a,b,sum_union_inter (s₁:=U) (s₂:=V) (f:=m),
    sum_sdiff (f:=m) (union_subset hu hv)]

theorem equality {x : ℕ} {n : ℕ} (hu : U ⊆ D) (hv : V ⊆ D) (meet : U ∩ V = {x})
    (size : (D \ (U ∪ V)).card = n) (a : read D U (w+v) = 0) (b : read D V (w+v) = 0)
    (hw : Band D c w) (hv' : Band D c v) (le : c ≤ n) :
    ∀ y ∈ D \ (U ∪ V), w x = n * w y ∧ v x = n * v y := by
  have hx : x ∈ D := hu (mem_inter.mp (show x ∈ U ∩ V by rw [meet]; simp)).1
  have bd {t : Signal} (ht : Band D c t) (y) (hy : y ∈ D \ (U ∪ V)) : t x ≤ n * t y := by
    have yd := (mem_sdiff.mp hy).1
    exact (ht.2 x hx y yd).trans (mul_le_mul_of_nonneg_right le (ht.1 _ yd).le)
  have eq := exterior hu hv a b
  rw [meet,sum_singleton] at eq
  have allEq : ∀ y ∈ D \ (U ∪ V), (w+v) x = (n : ℝ) * (w+v) y := by
    refine (sum_eq_sum_iff_of_le ?_).mp ?_
    · intro y hy
      simp only [Pi.add_apply,mul_add]
      exact add_le_add (bd hw y hy) (bd hv' y hy)
    · rw [sum_const,size,nsmul_eq_mul,← mul_sum, eq]
  intro y hy
  have h := allEq y hy
  simp only [Pi.add_apply,mul_add] at h
  constructor <;> linarith only [h,bd hw y hy,bd hv' y hy]

lemma alternative (D U : Finset ℕ) (w v : Signal) (h : read D U w ^ 2 = read D U v ^ 2) :
    read D U (w-v) = 0 ∨ read D U (w+v) = 0 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with eq|eq
  · left
    simp only [read, Pi.sub_apply,sum_sub_distrib] at *
    linarith
  right
  simp only [read, Pi.add_apply,sum_add_distrib] at *
  linarith


lemma read_add (D U : Finset ℕ) (w v : Signal) :
    read D U (w+v) = read D U w + read D U v := by
  simp only [read,Pi.add_apply,sum_add_distrib]
  ring

lemma read_mul (D U : Finset ℕ) (w : Signal) (t : ℝ) :
    read D U (t • w) = t * read D U w := by
  simp only [read,Pi.smul_apply,smul_eq_mul,← mul_sum]
  ring

def extend (D : Finset ℕ) (w : ↥D → ℝ) : Signal := fun x => if h : x ∈ D then w ⟨x,h⟩ else 0

def sample (D J : Finset ℕ) (a : ℕ → Finset ℕ) : (↥D → ℝ) →ₗ[ℝ] (↥J → ℝ) where
  toFun w i := read D (a i) (extend D w)
  map_add' w v := by
    have add : extend D (w+v) = extend D w + extend D v := by
      funext x
      by_cases h : x ∈ D <;> simp [extend,h]
    funext i
    exact (congrArg (read D (a i)) add).trans (read_add ..)
  map_smul' t w := by
    have mul : extend D (t • w) = t • extend D w := by
      funext x
      by_cases h : x ∈ D <;> simp [extend,h]
    funext i
    exact (congrArg (read D (a i)) mul).trans (read_mul ..)

lemma kernel {J : Finset ℕ} (a : ℕ → Finset ℕ) (n : J.card < D.card) :
    ∃ d : Signal, (∃ x ∈ D, d x ≠ 0) ∧ ∀ i ∈ J, read D (a i) d = 0 := by
  have h : (sample D J a).ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa only [Module.finrank_pi,Fintype.card_coe])
  obtain ⟨d,hd,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨extend D d,?_,fun i hi => congrFun (LinearMap.mem_ker.mp hd) ⟨i,hi⟩⟩
  by_contra! no
  apply nz
  funext x
  simpa [extend,x.property] using no x x.property

open Filter Topology

lemma inside (d : Signal) (hp : ∀ x ∈ D, 0 < m x)
    (hb : ∀ x ∈ D, ∀ y ∈ D, m x < c * m y) :
    ∀ᶠ t : ℝ in 𝓝 0, Band D c (m + t • d) := by
  have hc (x) : ContinuousAt (fun t : ℝ => (m + t • d) x) 0 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have p : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ D, 0 < (m + t • d) x := by
    refine D.eventually_all.mpr fun x hx => ?_
    exact continuousAt_const.eventually_lt (hc x) (by simpa using hp x hx)
  have b : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ D, ∀ y ∈ D, (m + t • d) x < c * (m + t • d) y := by
    refine D.eventually_all.mpr fun x hx => D.eventually_all.mpr fun y hy => ?_
    exact (hc x).eventually_lt (continuousAt_const.mul (hc y)) (by simpa using hb x hx y hy)
  filter_upwards [p,b] with t pt bt
  exact ⟨pt, fun x hx y hy => (bt x hx y hy).le⟩


/- If all but fewer than |D| rows bisect a strictly interior signal,
the remaining linear forms cannot separate a symmetric perturbation. -/
theorem ambiguity {I J : Finset ℕ} (a : ℕ → Finset ℕ) (n : J.card < D.card)
    (hp : ∀ x ∈ D, 0 < m x) (hb : ∀ x ∈ D, ∀ y ∈ D, m x < c * m y)
    (bal : ∀ i ∈ I, i ∉ J → read D (a i) m = 0) :
    ∃ w v : Signal, Band D c w ∧ Band D c v ∧
      (∀ i ∈ I, read D (a i) w ^ 2 = read D (a i) v ^ 2) ∧ ¬ ∀ x ∈ D, w x = v x := by
  obtain ⟨d,⟨x,hx,nx⟩,null⟩ := kernel a n
  have both := (inside d hp hb).and (inside (-d) hp hb)
  have e : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ Band D c (m + t • d) ∧ Band D c (m + t • (-d)) :=
    Eventually.and self_mem_nhdsWithin (both.filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,wp,vp⟩ := e.exists
  refine ⟨_,_,wp,vp,?_,?_⟩
  · intro i hi
    rw [read_add,read_add, read_mul,read_mul]
    have hn : read D (a i) (-d) = -read D (a i) d := by
      simpa using read_mul D (a i) d (-1)
    rw [hn]
    by_cases ij : i ∈ J
    · simp [null i ij]
    rw [bal i hi ij]
    ring
  intro h
  have ne := mul_ne_zero ht.ne' nx
  have eq := h x hx
  simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,mul_neg] at eq
  exact ne (by linarith only [eq])

lemma no_disjoint (hu : U ⊆ D) (hv : V ⊆ D) (ds : Disjoint U V)
    (card : U.card + V.card < D.card) (hp : ∀ x ∈ D, 0 < m x) (a : read D U m = 0) :
    read D V m ≠ 0 := by
  intro b
  have ex : (D \ (U ∪ V)).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset (union_subset hu hv),card_union_of_disjoint ds]
    omega
  have p := sum_pos (fun x hx => hp x (mem_sdiff.mp hx).1) ex
  rw [exterior hu hv a b,disjoint_iff_inter_eq_empty.mp ds,sum_empty] at p
  exact (lt_irrefl _ p)


/- Boundary identifiability. Two clean probes of different sizes fix
the exterior level and the total difference. One isolating probe per
remaining point then suffices. -/
lemma boundary {x : ℕ} {n : ℕ} {P Q : Finset ℕ}
    (hu : U ⊆ D) (hv : V ⊆ D) (meet : U ∩ V = {x})
    (size : (D \ (U ∪ V)).card = n) (a : read D U (w+v) = 0) (b : read D V (w+v) = 0)
    (hw : Band D c w) (hv' : Band D c v) (le : c ≤ n) (pn : 0 < n)
    (p : P ⊆ D \ (U ∪ V)) (q : Q ⊆ D \ (U ∪ V)) (ne : P.card ≠ Q.card)
    (rp : read D P (w-v) = 0) (rq : read D Q (w-v) = 0)
    (iso : ∀ y ∈ U ∪ V, y ≠ x →
      ∃ S ⊆ D, S ∩ (U ∪ V) = {y} ∧ read D S (w-v) = 0) :
    ∀ y ∈ D, w y = v y := by
  let d := w-v
  let r := d x / (n:ℝ)
  have ext : ∀ y ∈ D \ (U ∪ V), d y = r := by
    intro y hy
    obtain ⟨a',b'⟩ := equality hu hv meet size a b hw hv' le y hy
    apply (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr
    simp only [d,Pi.sub_apply,a',b']
    ring
  have level (S : Finset ℕ) (hs : S ⊆ D \ (U ∪ V)) (rd : read D S d = 0) :
      (∑ z ∈ D, d z) = 2 * S.card * r := by
    have eq : (∑ z ∈ S, d z) = ∑ _z ∈ S, r := sum_congr rfl fun z hz => ext z (hs hz)
    unfold read at rd
    rw [eq,sum_const,nsmul_eq_mul] at rd
    linarith
  have rn : r = 0 := by
    have h : (P.card : ℝ) - Q.card ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    exact (mul_eq_zero.mp (show ((P.card:ℝ) - Q.card) * r = 0 by
      linarith only [level P p rp,level Q q rq])).resolve_left h
  have tot := level P p rp
  rw [rn,mul_zero] at tot
  have ze : ∀ y ∈ D \ (U ∪ V), d y = 0 := fun y hy => (ext y hy).trans rn
  intro y hy
  apply sub_eq_zero.mp
  change d y = 0
  by_cases yz : y ∈ U ∪ V
  · by_cases yx : y = x
    · subst y
      exact (div_eq_zero_iff.mp rn).resolve_right (by positivity)
    obtain ⟨S,hs,ht,rd⟩ := iso y yz yx
    have ys : y ∈ S := (mem_inter.mp (show y ∈ S ∩ (U ∪ V) by rw [ht];simp)).1
    have e : ∑ z ∈ S, d z = d y := by
      apply sum_eq_single_of_mem y ys
      intro z hz ne'
      refine ze z (mem_sdiff.mpr ⟨hs hz, fun hz' => ne' ?_⟩)
      exact mem_singleton.mp (ht ▸ (show z ∈ S ∩ (U ∪ V) from mem_inter.mpr ⟨hz,hz'⟩))
    change read D S d = 0 at rd
    rw [read,tot,e] at rd
    linarith
  exact ze y (mem_sdiff.mpr ⟨hy,yz⟩)

end BalancedBand

namespace HubBand
open Finset BalancedBand
open RepairDual (repair lost)
open C28 (D)
open Puncture (I)

def U (i : ℕ) := if i ∈ lost then insert 81 (C28.rows i).toFinset else (C28.rows i).toFinset

lemma row {i : ℕ} (hi : i ∈ I) : JRSeven.row i = C28.R i := by
  ext x
  by_cases hx : x ∈ D
  · rw [← JRSeven.belongs x i hx, JD03.bit_eq hi hx, C28.bit hi]
  have h : x ∉ JRSeven.row i := fun h => hx (mem_filter.mp h).1
  exact iff_of_false h fun h => hx (C28.inside i h)

lemma table_eq {i : ℕ} (hi : i ∈ I) : U i = repair i := by
  simp only [U,repair, C28.tab hi,row hi]

lemma contained {i : ℕ} (hi : i ∈ I) : U i ⊆ D := by
  unfold U
  rw [C28.tab hi]
  split
  · exact insert_subset (by decide) (C28.inside i)
  exact C28.inside i

lemma read_U (w : Signal) {i : ℕ} (hi : i ∈ I) :
    read D (U i) w = JD03.value w i := by
  rw [← read_eq (contained hi),table_eq hi]
  exact RepairDual.read w hi

lemma in_range : lost ⊆ I := by rw [RepairDual.lost_eq]; exact RepairDual.range_B

def tags : Finset ℕ := {57,42,72,73,74,32,76,71,67,124,140,141,120,151,148,172,165,112}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
lemma probes : ∀ i ∈ lost, (U i).card = 3 ∧ 81 ∈ U i ∧
    ∀ j ∈ lost, i ≠ j →
      U i ∩ U j = {81} ∧ (U i ∪ U j).card = 5 ∧
      Disjoint (U 34) (U i ∪ U j) ∧ Disjoint (U 88) (U i ∪ U j) ∧
      ∀ y ∈ U i ∪ U j, y ≠ 81 →
        ∃ k ∈ tags, (U k).card ≤ 5 ∧ U k ∩ (U i ∪ U j) = {y} ∧
          (Disjoint (U i) (U k) ∨ Disjoint (U j) (U k)) := by
  decide +kernel

lemma distinct : (U 34).card = 2 ∧ (U 88).card = 3 := by decide +kernel
lemma valid : tags ⊆ I := by decide +kernel

def midpoint : Signal := fun x => 1 + if x = 81 then 165 else 0

lemma total (S : Finset ℕ) (hs : 81 ∈ S) : ∑ x ∈ S, midpoint x = S.card + 165 := by
  simp [midpoint,sum_add_distrib,hs]

set_option maxRecDepth 8192 in
lemma sharp {c : ℝ} (hc : 166 < c) :
    ∃ w v : Signal, Band D c w ∧ Band D c v ∧
      (∀ i ∈ I, read D (U i) w ^ 2 = read D (U i) v ^ 2) ∧ ¬ ∀ x ∈ D, w x = v x := by
  have n : (I \ lost).card < D.card := by
    rw [card_sdiff_of_subset in_range, RepairDual.lost_eq, JD03.size_B]
    decide
  have lo (x : ℕ) : 1 ≤ midpoint x := by unfold midpoint; split <;> norm_num
  have hi (x : ℕ) : midpoint x ≤ 166 := by unfold midpoint; split <;> norm_num
  refine ambiguity (m:=midpoint) U n (fun x _ => zero_lt_one.trans_le (lo x)) ?_ ?_
  · intro x _ y _
    exact (hi x).trans_lt (hc.trans_le (le_mul_of_one_le_right (by linarith) (lo y)))
  intro i hi hn
  have h : i ∈ lost := by_contra fun ha => hn (mem_sdiff.mpr ⟨hi,ha⟩)
  have t := probes i h
  rw [BalancedBand.read,total D (by decide),total _ t.2.1,t.1,show D.card = 171 from card_range 171]
  norm_num

lemma determine {c : ℝ} {w v : Signal} (le : c ≤ 166)
    (hw : Band D c w) (hv : Band D c v)
    (ag : ∀ i ∈ I, read D (U i) w ^ 2 = read D (U i) v ^ 2) :
    ∀ x ∈ D, w x = v x := by
  classical
  by_contra ns
  have count : 3 ≤ (C28.live w).card := by
    have f : C28.live w = D := filter_true_of_mem hw.1
    rw [f,show D.card = 171 from card_range 171]
    decide
  have obs : ∀ i ∈ I, JD03.value w i ^ 2 = JD03.value v i ^ 2 := by
    intro i hi
    rw [← read_U _ hi,← read_U _ hi]
    exact ag i hi
  have b := RepairDual.two RepairDual.certified (fun x hx => (hw.1 x hx).le)
    (fun x hx => (hv.1 x hx).le) count obs ns
  rw [← RepairDual.lost_eq] at b
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp b
  obtain ⟨hi,bi⟩ := mem_filter.mp hi
  obtain ⟨hj,bj⟩ := mem_filter.mp hj
  rw [← read_U _ (in_range hi)] at bi
  rw [← read_U _ (in_range hj)] at bj
  obtain ⟨ij,sz,dp,dq,iso⟩ := (probes i hi).2.2 j hj ne
  have ui := contained (in_range hi)
  have uj := contained (in_range hj)
  have pos (x) (hx : x ∈ D) : 0 < (w+v) x := add_pos (hw.1 x hx) (hv.1 x hx)
  have ok {k : ℕ} (hk : k ∈ I) (len : (U k).card ≤ 5)
      (ds : Disjoint (U i) (U k) ∨ Disjoint (U j) (U k)) :
      read D (U k) (w-v) = 0 := by
    refine (alternative _ _ _ _ (ag k hk)).resolve_right ?_
    rcases ds with ha|ha
    · exact no_disjoint ui (contained hk) ha (by
        rw [(probes i hi).1,show D.card = 171 from card_range 171]; omega) pos bi
    exact no_disjoint uj (contained hk) ha (by
      rw [(probes j hj).1,show D.card = 171 from card_range 171]; omega) pos bj
  have s : (D \ (U i ∪ U j)).card = 166 := by
    rw [card_sdiff_of_subset (union_subset ui uj),sz,show D.card = 171 from card_range 171]
  have p : 34 ∈ I := by decide
  have q : 88 ∈ I := by decide
  obtain ⟨hp,hq⟩ := distinct
  have sub {S : Finset ℕ} (hs : S ⊆ D) (hd : Disjoint S (U i ∪ U j)) :
      S ⊆ D \ (U i ∪ U j) :=
    fun _ hx => mem_sdiff.mpr ⟨hs hx,disjoint_left.mp hd hx⟩
  apply ns
  refine boundary ui uj ij s bi bj hw hv (by simpa using le) (by decide)
    (sub (contained p) dp) (sub (contained q) dq) (by omega)
    (ok p (by omega) (.inl (disjoint_union_left.mp dp.symm).1))
    (ok q (by omega) (.inl (disjoint_union_left.mp dq.symm).1)) ?_
  intro y hy hn
  obtain ⟨k,hk,len,tr,ds⟩ := iso y hy hn
  exact ⟨U k,contained (valid hk),tr,ok (valid hk) len ds⟩

end HubBand


theorem Conjectures.TriangleLogSaving.Ka01 : (open scoped Classical in
let D := Finset.range 171
let tape : ℕ := 44828133989530488373263082299836426084311983731031720275328120302016306649887866777064797597114316820747537550718859974748651730371454182424207614336774313020739855768786701788042274285836511586249677956376761496480060089294351973462150824699349763210653111723466436092959943511108255679061022551358114317859170307996577861333750629210046290692591432987926870701447697380811336519077246601056929021531724319467166391936302803717269921935057762170165026215325762561145272574695332644195857479593241363093247507621644765769039545557802380721683805234597234039131129095648503627302729232474889356612310787196624037070443177108119770908294007561420873114902211618181891681068794951341668512469342516562939243215973569273528518728430362225865036876555473953115478047423822162674514496420028030862025787778299054804416208262304726861844074259297984219520263925888306915494207442645775711424153701234038446937798594497877781556085572340350760892699694938635930432537284344543211031301570975885567929675517231309286934934390924007144684105444363657685503082820887700544988426310807581674169723132806043992972910539236568024472651134552850884209341653740586582047433974221363063763875847814845473740691062262759191614658907870086103571250642941790162862518893603804989739795875702389367766275062457878414869504118152704149646440608715851557268969095214491016935080761491705759049135823252847311666960084879096292191649468695193918569376268250310370390368379975488006813584996365933822695625762831250855074244176495443809388583210017664099353784900714571585226838187532916729544610465003033042296124029289335042181777027903612933167533852152142737786944017469168649524933930882116974639605692397848239749525615058735551955573581252277587014592242888114026459915893169721502494891351877686572266472881969251455626696386716190836547569749423087267151550471806861196196348130070895047479666732313809581074261188526632594929799047401486841308872038373459394898453917307162102371340434362328338789324106251891376198132367360910714145123028589385371866515536734893771223003247534709439408983061160675123431922714873340859555393261279487847238375344977805249864331238927401843707184532476898648795857350079951691293399818635091085555313585278057127754914931803196992423507573591436125319985257948920317553095817061424184443028654646546223881949153723972656675122408686316575895224461038672191582977604849802991671193577781971118541134844958040063807128934934621182370978308105806132347649
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lost : Finset ℕ := {28, 29, 30, 31, 33, 35, 52, 75, 78}
let a := fun i : ℕ => if i ∈ lost then insert 81 (row i) else row i
let I := Finset.range 175
let A := I.image a
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let pos := fun w : ℕ → ℝ => ∀ i ∈ D, 0 < w i
let agree := fun (H : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ U ∈ H, sq D U w = sq D U v
let same := fun w v : ℕ → ℝ => ∀ i ∈ D, w i = v i
let box := fun (c : ℝ) (w : ℕ → ℝ) => pos w ∧ ∀ i ∈ D, ∀ j ∈ D, w i ≤ c*w j
∀ c : ℝ, 1 ≤ c →
  ((∀ w v : ℕ → ℝ, box c w → box c v → agree A w v → same w v) ↔ c ≤ 166)) := by
  classical
  intro D tape row lost a I A sq pos agree same box c _hc
  have reading (w : ℕ → ℝ) {i : ℕ} (hi : i ∈ Puncture.I) :
      sq D (a i) w = BalancedBand.read C28.D (HubBand.U i) w ^ 2 := by
    rw [← BalancedBand.read_eq (HubBand.contained hi),HubBand.table_eq hi]
    rfl
  constructor
  · intro h
    by_contra! big
    obtain ⟨w,v,hw,hv,ag,ns⟩ := HubBand.sharp big
    refine ns (h w v hw hv ?_)
    intro S hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    rw [reading w hi,reading v hi]
    exact ag i hi
  intro le w v hw hv ag
  refine HubBand.determine le hw hv fun i hi => ?_
  rw [← reading w hi,← reading v hi]
  exact ag (a i) (Finset.mem_image_of_mem a hi)
