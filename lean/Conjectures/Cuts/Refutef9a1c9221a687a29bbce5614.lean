import Mathlib

namespace ODTwo
open Finset
abbrev D := range 171
abbrev I := range 175
abbrev K := Ico 28 175
abbrev Row := ℕ → Finset ℕ
def L (U : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ x ∈ D, if x ∈ U then -w x else w x

lemma nullvec (r : Row) (S : Finset ℕ) (hs : S.card = 170) :
    ∃ d : ℕ → ℝ, (∃ x ∈ D, d x ≠ 0) ∧ ∀ i ∈ S, L (r i) d = 0 := by
  let extD : (↥D → ℝ) → ℕ → ℝ := fun f x => if h : x ∈ D then f ⟨x,h⟩ else 0
  let F : (↥D → ℝ) →ₗ[ℝ] (↥S → ℝ) :=
    { toFun := fun f i => L (r i.val) (extD f)
      map_add' := by
        intro f g
        funext i
        change L (r i.val) (extD (f+g)) = L (r i.val) (extD f) + L (r i.val) (extD g)
        unfold L
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x hx => ?_
        simp only [extD,dif_pos hx,Pi.add_apply]
        split <;> ring
      map_smul' := by
        intro c f
        funext i
        change L (r i.val) (extD (c • f)) = c * L (r i.val) (extD f)
        unfold L
        rw [mul_sum]
        refine sum_congr rfl fun x hx => ?_
        simp only [extD,dif_pos hx,Pi.smul_apply,smul_eq_mul]
        split <;> ring }
  have hn : ¬ Function.Injective F := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_pi, Fintype.card_coe, hs, D, card_range] at hle
    omega
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨f,g,hfg,hne⟩ := hn
  refine ⟨extD (f-g), ?_, ?_⟩
  · by_contra! he
    apply hne
    funext x
    exact sub_eq_zero.mp (by simpa only [extD,dif_pos x.property,Pi.sub_apply] using he x.val x.property)
  · intro i hi
    have hz : F (f-g) = 0 := by rw [map_sub,hfg,sub_self]
    exact congrFun hz ⟨i,hi⟩

def Rigid (r : Row) : Prop :=
  ∀ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x) → (∀ x ∈ D, 0 < v x) →
    (¬ ∀ x ∈ D, w x = v x) → (∀ i ∈ I, L (r i) w ^ 2 = L (r i) v ^ 2) →
    let F := I.filter fun i => L (r i) w ≠ L (r i) v
    F.card = 3 ∧ ∃ x ∈ D, ∀ i ∈ F, x ∈ r i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
lemma collide {r : Row} (hr : Rigid r) (T : Finset ℕ) (ht : T.card = 3)
    (empty : ∀ x ∈ D, ¬ ∀ i ∈ T, x ∈ r i)
    (d m : ℕ → ℝ) (hd : ∃ x ∈ D, d x ≠ 0) (hm : ∀ x ∈ D, 1 ≤ m x)
    (zd : ∀ i ∈ I, i ∉ T → L (r i) d = 0)
    (zm : ∀ i ∈ T, L (r i) m = 0) : False := by
  let C := (∑ x ∈ D, |d x|) + 1
  have bound (x : ℕ) (hx : x ∈ D) : |d x| < C * m x := by
    have h : |d x| < C := by
      have hle : |d x| ≤ ∑ y ∈ D, |d y| :=
        single_le_sum (f := fun y => |d y|) (fun y _ => abs_nonneg _) hx
      unfold C
      exact lt_of_le_of_lt hle (lt_add_one _)
    exact h.trans_le (le_mul_of_one_le_right ((abs_nonneg _).trans h.le) (hm x hx))
  let w := fun x => C * m x + d x
  let v := fun x => C * m x - d x
  have hw (x) (hx : x ∈ D) : 0 < w x := by
    unfold w
    linarith only [(abs_lt.mp (bound x hx)).1]
  have hv (x) (hx : x ∈ D) : 0 < v x :=
    sub_pos.mpr (abs_lt.mp (bound x hx)).2
  have ne : ¬ ∀ x ∈ D, w x = v x := by
    obtain ⟨x,hx,hn⟩ := hd
    intro he
    have h := he x hx
    unfold w v at h
    apply hn
    linarith only [h]
  have forms (U : Finset ℕ) :
      L U w = C * L U m + L U d ∧ L U v = C * L U m - L U d := by
    unfold L
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    constructor <;> refine sum_congr rfl fun x _ => ?_ <;>
      by_cases h : x ∈ U <;> simp [h,w,v] <;> ring
  have eq (i) (hi : i ∈ I) (hn : i ∉ T) : L (r i) w = L (r i) v := by
    rw [(forms _).1,(forms _).2,zd i hi hn,add_zero,sub_zero]
  have sq (i) (hi : i ∈ I) : L (r i) w ^ 2 = L (r i) v ^ 2 := by
    by_cases h : i ∈ T
    · rw [(forms _).1,(forms _).2,zm i h]
      ring
    · rw [eq i hi h]
  obtain ⟨hc,x,hx,hall⟩ := hr w v hw hv ne sq
  have sub : (I.filter fun i => L (r i) w ≠ L (r i) v) ⊆ T := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    exact Classical.byContradiction fun h => hn (eq i hi h)
  have e := eq_of_subset_of_card_le sub (ht.trans hc.symm).le
  rw [e] at hall
  exact empty x hx hall

def tape : ℕ := 46238415905912328041844419888981794716437254841736298532706016241138133440395820103067448489387599504134054964045177005676922855440515551124564652518833315302504518550789485809716169998383693462558460299872234328413903605017408846443610101392363424996386811341302379995049019921121544313715054111968695764665311807539595166760149829198105956778474797906143985050270157964466035304854290004891984015931391464631652084949740700744095704833660382762157998370762749883980453579846952222486106042873964619990889033315651673833116636037949016575312717925937012947841017369422532944473402610400336611008677328097778328764920659955867090244593670891085018176754142622720837691459458842260498462355957483007354746763476636294816642507625370665729775097528544006959249576826646519095297269115567326622779465306024176824822994254155015888223716540166021472778310600031599206056574287449697817947035999088580194895810191113792750132157326371952172388071110857456953870865147368239564222950604777294111411076520422066675875897245056739809904881059685181608788017257806506993879949000515726738177765948040971820218992598562923645388067213275334536084119293481003641176384839105497646663709897183469339928286520688898072675454156081098067386528901644148180255169806455260307144637569679920771257192809537673287368545759853141542099960240995734416645724273197534463752704314436493425759859733320426786508607985636112884491013169231435834700810071546590839479540539027292328078750452351342195651567463587891884213257978242933017060285477361296007424446517926412323659762151795708623713480381620442690934107228843766050458779010237555827590985098381177377563526651095421365566104201439294040985518583046580735104602495637773505287978768452403320188313205660690941299590764513529164755890879381479135979047731900618976932068516370651309269919201076323103599792384971831163431759074650616383368027243046735608389986232925995157132712523070655298413363565203318392849155968502964806171916552590788851075870836516540792097885322482005398948345662296979047686499406149149421473013058090563341501761266063502341840567347099305234610814039477845016426458205651993256277398915700720966720189521726474051087719301645211629987289034136607555810481367554404460970018257738239650385404010816397957273021357842751582891745780747991228099560508875514967149805085283525413624892327437565873145365694616426141362890255131596976223441110673857175455907241046099439814997752133894915980236735395826727915272
def old := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
def owners : ℕ := 219151937311367379564705764931947747025673249946648323792179285814816277945885053872407924312729153619841381689471553138990475285477192502267581484652275337124199379864663467900151745174144603231496690710946856454737932622300556012228700590344702899943279171831840
def own := fun i : ℕ => (owners / 2^(5*i)) % 32
def kids (p : ℕ) := K.filter fun i => own i = p
def gap (p : ℕ) := old p \ (kids p).biUnion old
def gaps := (range 28).biUnion gap

lemma formula (U : Finset ℕ) (hu : U ⊆ D) (d : ℕ → ℝ) :
    L U d = (∑ x ∈ D, d x) - 2 * ∑ x ∈ U, d x := by
  have e : D.filter (fun x => x ∈ U) = U := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp fun h => hu h)
  unfold L
  conv_rhs => rw [← e, sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ U <;> simp [h] <;> ring

structure Data (r : Row) : Prop where
  inside : ∀ i ∈ I, r i ⊆ D
  three : ∀ x ∈ D, ((range 28).filter fun p => x ∈ r p).card = 3
  child : ∀ i ∈ K, r i ⊆ r (own i)
  dis : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → own i = own j → Disjoint (r i) (r j)
  par : ∀ i ∈ range 28, r i = old i
  un : ∀ p ∈ range 28, (kids p).biUnion r = (kids p).biUnion old
  fixed : ∀ i ∈ K, ¬ Disjoint (old i) gaps → r i = old i

variable {r : Row} {d : ℕ → ℝ}

lemma total (h : Data r) (z : ∀ i ∈ range 28, L (r i) d = 0) :
    ∑ x ∈ D, d x = 0 := by
  have hz : (∑ i ∈ range 28, L (r i) d) = 0 := sum_eq_zero z
  unfold L at hz
  rw [sum_comm] at hz
  have e (x) (hx : x ∈ D) :
      (∑ i ∈ range 28, if x ∈ r i then -d x else d x) = 22 * d x := by
    calc
      _ = ∑ i ∈ range 28, (d x - 2 * (if x ∈ r i then d x else 0)) := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hx' : x ∈ r i <;> simp [hx'] <;> ring
      _ = _ := by
        rw [sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const,
          h.three x hx,card_range]
        norm_num
        <;> ring
  rw [sum_congr rfl e, ← mul_sum] at hz
  linarith

lemma kidsum (h : Data r) (hp : ∀ i ∈ range 28, L (r i) d = 0)
    (p x : ℕ) (p0 : p ∈ range 28) (hx : gap p = {x}) :
    (∑ i ∈ kids p, L (r i) d) = 2 * d x := by
  have z := total h hp
  have sub : (kids p).biUnion r ⊆ r p := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
    obtain ⟨hk,he⟩ := mem_filter.mp hi
    rw [← he]
    exact h.child i hk hy
  have g : r p \ (kids p).biUnion r = {x} := by rw [h.par p p0,h.un p p0]; exact hx
  have u := sum_sdiff sub (f := d)
  rw [g,sum_singleton] at u
  have pw : Set.PairwiseDisjoint (↑(kids p) : Set ℕ) r := by
    intro i hi j hj hn
    obtain ⟨hi,ei⟩ := mem_filter.mp hi
    obtain ⟨hj,ej⟩ := mem_filter.mp hj
    exact h.dis i hi j hj hn (ei.trans ej.symm)
  rw [sum_biUnion pw] at u
  have zp := hp p p0
  rw [formula _ (h.inside p (mem_range.mpr (lt_trans (mem_range.mp p0) (by decide : 28 < 175)))), z] at zp
  calc
    _ = ∑ i ∈ kids p, (-2 : ℝ) * ∑ y ∈ r i, d y := by
      refine sum_congr rfl fun i hi => ?_
      have hi' : i ∈ K := (mem_filter.mp hi).1
      rw [formula _ (h.inside i (mem_range.mpr (mem_Ico.mp hi').2)), z]
      ring
    _ = _ := by rw [← mul_sum]; linarith


set_option maxHeartbeats 800000 in
lemma preserve (r : Row)
    (dis : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → own i = own j → Disjoint (r i) (r j))
    (un : ∀ p ∈ range 28, (kids p).biUnion r = (kids p).biUnion old)
    (size : ∀ i ∈ K, (r i).card = (old i).card)
    (cnt : (K.filter fun i => r i ≠ old i).card ≤ 4) :
    (∀ i ∈ ({112,142,160} : Finset ℕ), r i = old i) ∨
    (∀ i ∈ ({114,144,153} : Finset ℕ), r i = old i) ∨
    (∀ i ∈ ({124,138,157} : Finset ℕ), r i = old i) := by
  let C := K.filter fun i => r i ≠ old i
  let block := fun P : Finset ℕ => C.filter fun i => own i ∈ P
  have step (T P : Finset ℕ) (ht : ∀ i ∈ T, i ∈ K ∧ own i ∈ range 28 ∧ own i ∈ P)
      (h : ¬ ∀ i ∈ T, r i = old i) : 2 ≤ (block P).card := by
    push_neg at h
    obtain ⟨i, hi, hne⟩ := h
    obtain ⟨ik, ip, iP⟩ := ht i hi
    have ex : ∃ x ∈ r i, x ∉ old i := by
      by_contra! hs
      exact hne (eq_of_subset_of_card_le (fun x hx => hs x hx) (size i ik).ge)
    obtain ⟨x, hx, nx⟩ := ex
    have hix : x ∈ (kids (own i)).biUnion r :=
      mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨ik, rfl⟩, hx⟩
    rw [un _ ip] at hix
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hix
    obtain ⟨jk, jo⟩ := mem_filter.mp hj
    have ij : i ≠ j := by
      rintro rfl
      exact nx hxj
    have nj : r j ≠ old j := by
      intro e
      apply disjoint_left.mp (dis i ik j jk ij jo.symm) hx
      rw [e]
      exact hxj
    have ib : i ∈ block P := mem_filter.mpr ⟨mem_filter.mpr ⟨ik, hne⟩, iP⟩
    have jb : j ∈ block P :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨jk, nj⟩, by rw [jo]; exact iP⟩
    have sub : ({i,j} : Finset ℕ) ⊆ block P := insert_subset_iff.mpr ⟨ib, singleton_subset_iff.mpr jb⟩
    have two : ({i,j} : Finset ℕ).card = 2 := card_pair_eq_two_iff.mpr ij
    exact two.symm.le.trans (card_le_card sub)
  have sep (P Q : Finset ℕ) (h : Disjoint P Q) : Disjoint (block P) (block Q) :=
    disjoint_left.mpr fun _ hp hq =>
      disjoint_left.mp h (mem_filter.mp hp).2 (mem_filter.mp hq).2
  let A : Finset ℕ := {3,15,22}
  let B : Finset ℕ := {4,16,20}
  let E : Finset ℕ := {8,14,21}
  by_cases ha : ∀ i ∈ ({112,142,160} : Finset ℕ), r i = old i
  · exact Or.inl ha
  by_cases hb : ∀ i ∈ ({114,144,153} : Finset ℕ), r i = old i
  · exact Or.inr (Or.inl hb)
  refine Or.inr (Or.inr ?_)
  by_contra he
  have ca := step {112,142,160} A (by dsimp only [A]; decide +kernel) ha
  have cb := step {114,144,153} B (by dsimp only [B]; decide +kernel) hb
  have ce := step {124,138,157} E (by dsimp only [E]; decide +kernel) he
  have sub : (block A ∪ block B) ∪ block E ⊆ C :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have bd := (card_le_card sub).trans cnt
  have ab := sep A B (by dsimp only [A,B]; decide)
  have abe := disjoint_union_left.mpr ⟨sep A E (by dsimp only [A,E]; decide), sep B E (by dsimp only [B,E]; decide)⟩
  rw [card_union_of_disjoint abe, card_union_of_disjoint ab] at bd
  omega

def special : Finset ℕ := {112,142,160,114,144,153,124,138,157}
def rest (T : Finset ℕ) := I \ insert 120 (insert 130 T)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma gaps4 : gap 7 = {34} ∧ gap 25 = {23} ∧ gap 12 = {19} ∧ gap 26 = {10} := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma restore (h : Data r) (T : Finset ℕ) (ts : T ⊆ special)
    (z : ∀ i ∈ rest T, L (r i) d = 0) :
    ∀ i ∈ I, i ∉ T → L (r i) d = 0 := by
  have ss : rest special ⊆ rest T := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hi,fun he => hn (insert_subset_insert 120 (insert_subset_insert 130 ts) he)⟩
  have hp : ∀ i ∈ range 28, L (r i) d = 0 :=
    fun i hi => z i (ss ((by decide +kernel : range 28 ⊆ rest special) hi))
  have zz := total h hp
  obtain ⟨g7,g25,g12,g26⟩ := gaps4
  have vanish (p x : ℕ) (hp' : p ∈ range 28) (g : gap p = {x})
      (sub : kids p ⊆ rest special) : d x = 0 := by
    have e := kidsum h hp p x hp' g
    have e0 : (∑ i ∈ kids p, L (r i) d) = 0 :=
      sum_eq_zero fun i hi => z i (ss (sub hi))
    linarith
  have a := vanish 25 23 (by decide) g25 (by decide +kernel)
  have b := vanish 26 10 (by decide) g26 (by decide +kernel)
  have pair (i x y p : ℕ) (hi : i ∈ K) (hi' : i ∈ rest special)
      (p0 : p ∈ range 28) (g : gap p = {x}) (e : old i = {x,y}) (ne : x ≠ y) :
      d x + d y = 0 := by
    have he := h.fixed i hi (by
      intro hd
      have xx : x ∈ old i := by rw [e]; simp
      exact disjoint_left.mp hd xx
        (mem_biUnion.mpr ⟨p,p0,by rw [g]; simp⟩))
    have v := z i (ss hi')
    rw [formula _ (h.inside i (mem_sdiff.mp (ss hi')).1), zz, he, e,
        sum_insert (by simpa only [mem_singleton] using ne),sum_singleton] at v
    linarith
  have ab := pair 46 23 32 25 (by decide) (by decide) (by decide) g25 (by decide +kernel) (by decide)
  have ac := pair 52 34 32 7 (by decide) (by decide) (by decide) g7 (by decide +kernel) (by decide)
  have bc := pair 36 10 19 26 (by decide) (by decide) (by decide) g26 (by decide +kernel) (by decide)
  have pick (p x i : ℕ) (p0 : p ∈ range 28) (g : gap p = {x}) (dx : d x = 0)
      (hi : i ∈ kids p) (sub : (kids p).erase i ⊆ rest special) : L (r i) d = 0 := by
    have e := kidsum h hp p x p0 g
    rw [sum_eq_single_of_mem i hi (fun j hj hn => z j (ss (sub (mem_erase.mpr ⟨hn,hj⟩)))),dx,mul_zero] at e
    exact e
  intro i hi hn
  by_cases u : i = 120
  · subst i
    exact pick 7 34 120 (by decide) g7 (by linarith) (by decide +kernel) (by decide +kernel)
  by_cases v : i = 130
  · subst i
    exact pick 12 19 130 (by decide) g12 (by linarith) (by decide +kernel) (by decide +kernel)
  exact z i (mem_sdiff.mpr ⟨hi,by simp only [mem_insert]; tauto⟩)


def balance (U : Finset ℕ) (w : ℕ → ℤ) : ℤ :=
  ∑ x ∈ D, if x ∈ U then -w x else w x

lemma castBalance (U : Finset ℕ) (w : ℕ → ℤ) :
    L U (fun x => (w x : ℝ)) = (balance U w : ℝ) := by
  unfold L balance
  rw [Int.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ U <;> simp [h]

lemma finish (h : Data r) (hr : Rigid r) (T : Finset ℕ) (eq : ∀ i ∈ T, r i = old i)
    (ts : T ⊆ special) (ht : T.card = 3) (hs : (rest T).card = 170)
    (w : ℕ → ℤ) (pos : ∀ x ∈ D, 1 ≤ w x)
    (he : ∀ x ∈ D, ¬ ∀ i ∈ T, x ∈ old i)
    (bal : ∀ i ∈ T, balance (old i) w = 0) : False := by
  obtain ⟨d,hd,hz⟩ := nullvec r (rest T) hs
  refine collide hr T ht ?_ d (fun x => (w x : ℝ)) hd ?_ (restore h T ts hz) ?_
  · intro x hx allx
    exact he x hx fun i hi => by rw [← eq i hi]; exact allx i hi
  · intro x hx
    exact_mod_cast pos x hx
  · intro i hi
    rw [eq i hi,castBalance,bal i hi,Int.cast_zero]
def w0 (x : ℕ) : ℤ := if x = 61 then 161 else if x = 142 then 161 else if x = 148 then 162 else 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma block0 (h : Data r) (hr : Rigid r)
    (eq : ∀ i ∈ ({112,142,160} : Finset ℕ), r i = old i) : False := by
  exact finish h hr {112,142,160} eq (by decide +kernel) (by decide) (by decide +kernel)
    w0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def w1 (x : ℕ) : ℤ := if x = 9 then 163 else if x = 62 then 164 else if x = 69 then 161 else 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma block1 (h : Data r) (hr : Rigid r)
    (eq : ∀ i ∈ ({114,144,153} : Finset ℕ), r i = old i) : False := by
  exact finish h hr {114,144,153} eq (by decide +kernel) (by decide) (by decide +kernel)
    w1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def w2 (x : ℕ) : ℤ := if x = 60 then 162 else if x = 113 then 161 else if x = 135 then 161 else 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma block2 (h : Data r) (hr : Rigid r)
    (eq : ∀ i ∈ ({124,138,157} : Finset ℕ), r i = old i) : False := by
  exact finish h hr {124,138,157} eq (by decide +kernel) (by decide) (by decide +kernel)
    w2 (by decide +kernel) (by decide +kernel) (by decide +kernel)


end ODTwo

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.Cuts.Refutef9a1c9221a687a29bbce5614 : ¬ (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let P := Finset.range 28
let K := Finset.Ico 28 175
let enc := fun U : Finset ℕ =>
  Even (U ∩ (Finset.Ico 48 91 ∪ Finset.Ico 134 171)).card ∧
  Even (U ∩ Finset.Ico 91 171).card
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let tests := fun H : Finset (Finset ℕ) =>
  (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => sep U x y ∧ sep U x z).card ∧
    ∀ w ∈ D, w ≠ x → w ≠ y → w ≠ z →
      2 ≤ (H.filter fun U => sep U x y ∧ ¬ sep U z w).card) ∧
  ∀ E ∈ H, ∀ d : ℕ → ℝ, (∀ U ∈ H.erase E, lin U d = 0) → ∀ i ∈ D, d i = 0
let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (P.filter fun p => (gap p).card = 2).card = 11 ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, enc (r i)) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap p) (gap q))
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let flips := fun (r : ℕ → Finset ℕ) => I.powerset.filter fun G => ∃ w v,
  pos w ∧ pos v ∧ ¬ eqD w v ∧ (∀ i ∈ I, (lin (r i) w)^2 = (lin (r i) v)^2) ∧
  (I.filter fun i => lin (r i) w ≠ lin (r i) v) = G
let joint := fun r owner => design r owner ∧ tests (I.image r) ∧
  (∀ E ∈ I.powersetCard 2, ∀ d : ℕ → ℝ, (∀ i ∈ I \ E, lin (r i) d = 0) → ∀ x ∈ D, d x = 0) ∧
  (flips r).Nonempty ∧ ∀ G ∈ flips r, G.card = 3 ∧ ∃ x ∈ D, ∀ i ∈ G, x ∈ r i
let tape : ℕ := 46238415905912328041844419888981794716437254841736298532706016241138133440395820103067448489387599504134054964045177005676922855440515551124564652518833315302504518550789485809716169998383693462558460299872234328413903605017408846443610101392363424996386811341302379995049019921121544313715054111968695764665311807539595166760149829198105956778474797906143985050270157964466035304854290004891984015931391464631652084949740700744095704833660382762157998370762749883980453579846952222486106042873964619990889033315651673833116636037949016575312717925937012947841017369422532944473402610400336611008677328097778328764920659955867090244593670891085018176754142622720837691459458842260498462355957483007354746763476636294816642507625370665729775097528544006959249576826646519095297269115567326622779465306024176824822994254155015888223716540166021472778310600031599206056574287449697817947035999088580194895810191113792750132157326371952172388071110857456953870865147368239564222950604777294111411076520422066675875897245056739809904881059685181608788017257806506993879949000515726738177765948040971820218992598562923645388067213275334536084119293481003641176384839105497646663709897183469339928286520688898072675454156081098067386528901644148180255169806455260307144637569679920771257192809537673287368545759853141542099960240995734416645724273197534463752704314436493425759859733320426786508607985636112884491013169231435834700810071546590839479540539027292328078750452351342195651567463587891884213257978242933017060285477361296007424446517926412323659762151795708623713480381620442690934107228843766050458779010237555827590985098381177377563526651095421365566104201439294040985518583046580735104602495637773505287978768452403320188313205660690941299590764513529164755890879381479135979047731900618976932068516370651309269919201076323103599792384971831163431759074650616383368027243046735608389986232925995157132712523070655298413363565203318392849155968502964806171916552590788851075870836516540792097885322482005398948345662296979047686499406149149421473013058090563341501761266063502341840567347099305234610814039477845016426458205651993256277398915700720966720189521726474051087719301645211629987289034136607555810481367554404460970018257738239650385404010816397957273021357842751582891745780747991228099560508875514967149805085283525413624892327437565873145365694616426141362890255131596976223441110673857175455907241046099439814997752133894915980236735395826727915272
let old := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let owners : ℕ := 219151937311367379564705764931947747025673249946648323792179285814816277945885053872407924312729153619841381689471553138990475285477192502267581484652275337124199379864663467900151745174144603231496690710946856454737932622300556012228700590344702899943279171831840
let own := fun i : ℕ => (owners / 2^(5*i)) % 32
let A := Finset.Ico 48 91 ∪ Finset.Ico 134 171
let B := Finset.Ico 91 171
let prof := fun U : Finset ℕ => (U.card,(U ∩ A).card,(U ∩ B).card,(U ∩ A ∩ B).card)
let kids := fun p : ℕ => K.filter fun i => own i = p
let gaps := P.biUnion fun p => old p \ ((kids p).biUnion old)
∃ r, joint r own ∧ (∀ i ∈ P, r i = old i) ∧ (∀ i ∈ K, prof (r i) = prof (old i)) ∧
  (∀ p ∈ P, (kids p).biUnion r = (kids p).biUnion old) ∧
  (∀ i ∈ K, ¬ Disjoint (old i) gaps → r i = old i) ∧
  (K.filter fun i => r i ≠ old i).card ≤ 4) := by
  change (open scoped Classical in
    letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
    let D := Finset.range 171
    let I := Finset.range 175
    let P := Finset.range 28
    let K := Finset.Ico 28 175
    let enc := fun U : Finset ℕ =>
      Even (U ∩ (Finset.Ico 48 91 ∪ Finset.Ico 134 171)).card ∧
      Even (U ∩ Finset.Ico 91 171).card
    let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ i ∈ D, if i ∈ U then -w i else w i
    let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
    let tests := fun H : Finset (Finset ℕ) =>
      (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
        2 ≤ (H.filter fun U => sep U x y ∧ sep U x z).card ∧
        ∀ w ∈ D, w ≠ x → w ≠ y → w ≠ z →
          2 ≤ (H.filter fun U => sep U x y ∧ ¬ sep U z w).card) ∧
      ∀ E ∈ H, ∀ d : ℕ → ℝ, (∀ U ∈ H.erase E, lin U d = 0) → ∀ i ∈ D, d i = 0
    let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
      let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
      (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = 175 ∧
      (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
      (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
      (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
      (P.filter fun p => (gap p).card = 2).card = 11 ∧
      (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
      (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
      (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
      (∀ i ∈ I, enc (r i)) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap p) (gap q))
    let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
    let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
    let flips := fun (r : ℕ → Finset ℕ) => I.powerset.filter fun G => ∃ w v,
      pos w ∧ pos v ∧ ¬ eqD w v ∧ (∀ i ∈ I, (lin (r i) w)^2 = (lin (r i) v)^2) ∧
      (I.filter fun i => lin (r i) w ≠ lin (r i) v) = G
    let joint := fun r owner => design r owner ∧ tests (I.image r) ∧
      (∀ E ∈ I.powersetCard 2, ∀ d : ℕ → ℝ, (∀ i ∈ I \ E, lin (r i) d = 0) → ∀ x ∈ D, d x = 0) ∧
      (flips r).Nonempty ∧ ∀ G ∈ flips r, G.card = 3 ∧ ∃ x ∈ D, ∀ i ∈ G, x ∈ r i
    let tape : ℕ := 46238415905912328041844419888981794716437254841736298532706016241138133440395820103067448489387599504134054964045177005676922855440515551124564652518833315302504518550789485809716169998383693462558460299872234328413903605017408846443610101392363424996386811341302379995049019921121544313715054111968695764665311807539595166760149829198105956778474797906143985050270157964466035304854290004891984015931391464631652084949740700744095704833660382762157998370762749883980453579846952222486106042873964619990889033315651673833116636037949016575312717925937012947841017369422532944473402610400336611008677328097778328764920659955867090244593670891085018176754142622720837691459458842260498462355957483007354746763476636294816642507625370665729775097528544006959249576826646519095297269115567326622779465306024176824822994254155015888223716540166021472778310600031599206056574287449697817947035999088580194895810191113792750132157326371952172388071110857456953870865147368239564222950604777294111411076520422066675875897245056739809904881059685181608788017257806506993879949000515726738177765948040971820218992598562923645388067213275334536084119293481003641176384839105497646663709897183469339928286520688898072675454156081098067386528901644148180255169806455260307144637569679920771257192809537673287368545759853141542099960240995734416645724273197534463752704314436493425759859733320426786508607985636112884491013169231435834700810071546590839479540539027292328078750452351342195651567463587891884213257978242933017060285477361296007424446517926412323659762151795708623713480381620442690934107228843766050458779010237555827590985098381177377563526651095421365566104201439294040985518583046580735104602495637773505287978768452403320188313205660690941299590764513529164755890879381479135979047731900618976932068516370651309269919201076323103599792384971831163431759074650616383368027243046735608389986232925995157132712523070655298413363565203318392849155968502964806171916552590788851075870836516540792097885322482005398948345662296979047686499406149149421473013058090563341501761266063502341840567347099305234610814039477845016426458205651993256277398915700720966720189521726474051087719301645211629987289034136607555810481367554404460970018257738239650385404010816397957273021357842751582891745780747991228099560508875514967149805085283525413624892327437565873145365694616426141362890255131596976223441110673857175455907241046099439814997752133894915980236735395826727915272
    let old := fun i : ℕ => D.filter fun x =>
      ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
    let owners : ℕ := 219151937311367379564705764931947747025673249946648323792179285814816277945885053872407924312729153619841381689471553138990475285477192502267581484652275337124199379864663467900151745174144603231496690710946856454737932622300556012228700590344702899943279171831840
    let own := fun i : ℕ => (owners / 2^(5*i)) % 32
    let A := Finset.Ico 48 91 ∪ Finset.Ico 134 171
    let B := Finset.Ico 91 171
    let prof := fun U : Finset ℕ => (U.card,(U ∩ A).card,(U ∩ B).card,(U ∩ A ∩ B).card)
    let kids := fun p : ℕ => K.filter fun i => own i = p
    let gaps := P.biUnion fun p => old p \ ((kids p).biUnion old)
    ¬ ∃ r, joint r own ∧ (∀ i ∈ P, r i = old i) ∧ (∀ i ∈ K, prof (r i) = prof (old i)) ∧
      (∀ p ∈ P, (kids p).biUnion r = (kids p).biUnion old) ∧
      (∀ i ∈ K, ¬ Disjoint (old i) gaps → r i = old i) ∧
      (K.filter fun i => r i ≠ old i).card ≤ 4)
  intro D I P K enc lin sep tests design pos eqD flips joint tape old owners own A B prof kids gaps
  classical
  rintro ⟨r,⟨designR,_,_,_,uniq⟩,par,pf,un,fix,cnt⟩
  obtain ⟨inside,_,three,_,_,_,child,dis,_⟩ := designR
  have dn : (fun i j : ℕ => Classical.propDecidable (i = j)) = instDecidableEqNat :=
    Subsingleton.elim _ _
  have eold : old = ODTwo.old := by
    funext i
    ext x
    simp only [old, ODTwo.old, Finset.mem_filter] <;> rfl
  have ekids : kids = ODTwo.kids := by
    funext p
    ext x
    simp only [kids, ODTwo.kids, Finset.mem_filter] <;> rfl
  have egaps : gaps = ODTwo.gaps := by
    unfold gaps
    rw [eold,ekids,dn]
    <;> rfl
  rw [eold] at par pf
  rw [eold,egaps] at fix
  rw [ekids,eold,dn] at un
  have count : (ODTwo.K.filter fun i => r i ≠ ODTwo.old i).card ≤ 4 := by
    refine le_trans ?_ cnt
    apply le_of_eq
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,eold] <;> rfl
  have h : ODTwo.Data r := by
    refine ⟨inside,?_,fun i hi => (child i hi).2.1,dis,par,un,fix⟩
    intro x hx
    refine Eq.trans ?_ (three x hx)
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter] <;> rfl
  have el : lin = ODTwo.L := by
    funext U w
    unfold lin ODTwo.L
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases e : x ∈ U <;> simp [e]
  have hr : ODTwo.Rigid r := by
    intro w v hw hv ne sq
    let F := ODTwo.I.filter fun i => ODTwo.L (r i) w ≠ ODTwo.L (r i) v
    apply uniq F
    unfold flips
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),w,v,hw,hv,ne,?_,?_⟩
    · rw [el]
      exact sq
    · ext i
      simp only [Finset.mem_filter,F,el] <;> rfl
  rcases ODTwo.preserve r dis un (fun i hi => congrArg Prod.fst (pf i hi)) count with a | b | c
  · exact ODTwo.block0 h hr a
  · exact ODTwo.block1 h hr b
  · exact ODTwo.block2 h hr c
