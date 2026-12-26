import Mathlib
import Conjectures.TriangleLogSaving.Ov03.Result
import Conjectures.TriangleLogSaving.Ov04.Shape
import Conjectures.TriangleLogSaving.Ov04.NoFour

/- The row-family identification below follows OV03 in the verified library.
   The four-cell interpolation adapts OV01.Centers, replacing zero
   targets by prescribed real observations. Both are Apache-2.0. -/

namespace PA01
open PairErasure Finset OV01 OV04
open scoped Classical

def Triangle (x y z : ℕ → ℝ) :=
  Pos x ∧ Pos y ∧ Pos z ∧ ¬Equal x y ∧ ¬Equal x z ∧ ¬Equal y z ∧ Same x y ∧ Same x z

def Drawn (F : Finset (Finset ℕ)) := ∃ x y z, Triangle x y z ∧
  ∀ U, U ∈ F ↔ U ∈ M ∧ (obs U x ≠ obs U y ∨ obs U x ≠ obs U z)

set_option maxRecDepth 8192 in
private lemma translate (i j k : ℕ) (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (x y z : ℕ → ℝ) (xy : FlipPair x y i j) (xz : FlipPair x z i k) (U : Finset ℕ) :
    U ∈ three (i,j,k) ↔ U ∈ M ∧ (obs U x ≠ obs U y ∨ obs U x ≠ obs U z) := by
  have sub : three (i,j,k) ⊆ M := by
    rw [three, insert_subset_iff, insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hj,mem_image_of_mem _ hk⟩
  by_cases hu : U ∈ M
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    have he (b : ℕ) (hb : b ∈ I) : row a = row b ↔ a = b :=
      ⟨fun e => inj ha hb e,congrArg row⟩
    rw [and_iff_right (show row a ∈ M from mem_image_of_mem _ ha)]
    change row a ∈ three (i,j,k) ↔ lin x a ≠ lin y a ∨ lin x a ≠ lin z a
    rw [xy a ha,xz a ha]
    simp only [three,mem_insert,mem_singleton,he _ hi,he _ hj,he _ hk]
    exact ⟨fun h => h.elim (fun e => Or.inl (Or.inl e))
      (fun f => f.elim (fun e => Or.inl (Or.inr e)) (fun e => Or.inr (Or.inr e))),
      fun h => h.elim (fun f => f.elim Or.inl (fun e => Or.inr (Or.inl e)))
        (fun f => f.elim Or.inl (fun e => Or.inr (Or.inr e)))⟩
  · exact iff_of_false (fun h => hu (sub h)) (fun h => hu h.1)

private lemma constant_moment {i : ℕ} (hi : i ∈ fam) (e : ℕ) :
    moment e i = PairErasure.z 171 i := by
  unfold moment
  rw [sum_eq_single_of_mem 171 (show 171 ∈ checks by decide)]
  · norm_num
  · intro a ha h
    have he : a ∈ extra := by
      rw [checks,mem_Ico] at ha
      rw [extra,mem_Ico]
      omega
    rw [zeros a he i hi,mul_zero]

private lemma passes {i j k : ℕ} (hi : i ∈ fam) (hj : j ∈ fam) (hk : k ∈ fam) :
    OV01.pass i j k = true := by
  have h : OV01.det i j k = 0 := by
    simp only [OV01.det,constant_moment hi,constant_moment hj,constant_moment hk]
    ring
  unfold OV01.pass
  simp [h,OV01.jump,constant_moment hi,constant_moment hj,constant_moment hk]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem necessary {F : Finset (Finset ℕ)} (hf : Drawn F) : F ∈ OV03.common := by
  obtain ⟨x,y,z,⟨px,py,pz,xy,xz,yz,sy,sz⟩,hF⟩ := hf
  obtain ⟨a,b,c,fa,fb,fc,ab,ac,bc,_,_,p,q,_,hV⟩ :=
    shape px (no_four (S := variableSet x) (filter_subset _ _) (clique px)) px py pz
      (fun _ _ => rfl) sy sz xy xz yz
  have hf : F = three (a,b,c) := Finset.ext fun U => (hF U).trans
    (translate a b c (fam_sub fa) (fam_sub fb) (fam_sub fc) x y z p q U).symm
  have img : F = (variableSet x).image row := by
    rw [hf,hV,image_insert,image_insert,image_singleton] <;> rfl
  have fs : variableSet x ⊆ fam := by
    rw [hV, insert_subset_iff, insert_subset_iff, singleton_subset_iff]
    exact ⟨fa,fb,fc⟩
  have vs : variableSet x ⊆ I := filter_subset _ _
  have cc : F.card = 3 := by
    rw [img,card_image_of_injOn (show Set.InjOn row (↑(variableSet x) : Set ℕ)
      from fun _ hi _ hj => inj (vs hi) (vs hj)),hV]
    rw [card_insert_of_notMem (show a ∉ ({b,c} : Finset ℕ) by simp [ab,ac]),card_pair bc]
  obtain ⟨i,hi,j,hj,k,hk,ij,jk,eq⟩ := split3 (F:=F) (fun U h => ((hF U).mp h).1) cc
  have back (d : ℕ) (hd : d ∈ I) (h : row d ∈ F) : d ∈ variableSet x := by
    rw [img] at h
    obtain ⟨n,hn,en⟩ := mem_image.mp h
    exact inj (vs hn) hd en ▸ hn
  have vi := back i hi (by rw [eq]; simp)
  have vj := back j hj (by rw [eq]; simp)
  have vk := back k hk (by rw [eq]; simp)
  have t : (i,j,k) ∈ triplets := mem3.mpr
    ⟨hi,hj,hk,ij,jk,clique px i vi j vj ij.ne,clique px i vi k vk (ij.trans jk).ne,
     clique px j vj k vk jk.ne,passes (fs vi) (fs vj) (fs vk)⟩
  refine mem_image.mpr ⟨(i,j,k),List.mem_toFinset.mpr
    (List.mem_filter.mpr ⟨OV03.mem_t.mpr t,?_⟩),eq.symm⟩
  simp only [OV03.isCore, Bool.and_eq_true]
  exact ⟨⟨(mem_filter.mp (fs vi)).2,(mem_filter.mp (fs vj)).2⟩,(mem_filter.mp (fs vk)).2⟩

private lemma read_same {x y : ℕ → ℝ} (h : Equal x y) (i : ℕ) : lin x i = lin y i := by
  unfold lin
  exact sum_congr rfl fun t ht => by rw [h t ht]

private lemma only_one {x y : ℕ → ℝ} {i : ℕ} (hi : i ∈ I)
    (h : ∀ a ∈ I, a ≠ i → lin x a = lin y a) : Equal x y := by
  have apply_fun_sub : ∀ t ∈ D, x t - y t = 0 := by
    apply PairErasure.single _ (mem_image_of_mem row hi : row i ∈ M) (fun t => x t - y t)
    intro U hu
    obtain ⟨ne,hU⟩ := mem_erase.mp hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hU
    rw [obs_minus,sub_eq_zero]
    exact h a ha (fun e => ne (congrArg row e))
  exact fun t ht => sub_eq_zero.mp (apply_fun_sub t ht)

private lemma signed {x y : ℕ → ℝ} (h : Same x y) {i : ℕ} (hi : i ∈ I) :
    lin x i = lin y i ∨ lin x i = -lin y i :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (h _ (mem_image_of_mem row hi))

private lemma branch {x y u : ℕ → ℝ} {i : ℕ} (hi : i ∈ I) (s : Same x y)
    (t : Same x u) (d : lin x i ≠ lin y i) : lin u i = lin x i ∨ lin u i = lin y i := by
  rcases signed t hi with h|h
  · exact Or.inl h.symm
  · exact Or.inr (neg_inj.mp (h.symm.trans ((signed s hi).resolve_left d)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1700000 in
theorem unique_fourth {x y z : ℕ → ℝ} (t : Triangle x y z) (u : ℕ → ℝ)
    (pu : Pos u) (su : Same x u) : Equal x u ∨ Equal y u ∨ Equal z u := by
  obtain ⟨px,py,pz,xy,xz,yz,sy,sz⟩ := t
  obtain ⟨i,j,k,fi,fj,fk,ij,ik,jk,_,_,p,q,_,hV⟩ :=
    shape px (no_four (S := variableSet x) (filter_subset _ _) (clique px)) px py pz
      (fun _ _ => rfl) sy sz xy xz yz
  have hi := fam_sub fi
  have hj := fam_sub fj
  have hk := fam_sub fk
  have di := (p _ hi).mpr (Or.inl rfl)
  have dj := (p _ hj).mpr (Or.inr rfl)
  have dk := (q _ hk).mpr (Or.inr rfl)
  have yik : lin x k = lin y k := by
    by_contra h
    exact ((p k hk).mp h).elim ik.symm jk.symm
  have zij : lin x j = lin z j := by
    by_contra h
    exact ((q j hj).mp h).elim ij.symm jk
  have iz : lin y i = lin z i := by
    exact ((branch hi sy sz di).resolve_left (Ne.symm ((q i hi).mpr (Or.inl rfl)))).symm
  have outside (v : ℕ → ℝ) (pv : Pos v) (sv : Same x v)
      (a : ℕ) (ha : a ∈ I) (ai : a ≠ i) (aj : a ≠ j) (ak : a ≠ k) :
      lin v a = lin x a := by
    by_contra n
    have m : a ∈ variableSet x := mem_filter.mpr ⟨ha,v,pv,sv,n⟩
    rw [hV] at m
    simp [ai,aj,ak] at m
  have check (v : ℕ → ℝ) (pv : Pos v) (sv : Same x v) (a : ℕ) (ha : a ∈ I)
      (i' : a = i ∨ lin u i = lin v i) (j' : a = j ∨ lin u j = lin v j)
      (k' : a = k ∨ lin u k = lin v k) : Equal v u := by
    apply only_one ha
    intro b hb hn
    by_cases bi : b = i
    · subst b
      exact (i'.resolve_left (Ne.symm hn)).symm
    by_cases bj : b = j
    · subst b
      exact (j'.resolve_left (Ne.symm hn)).symm
    by_cases bk : b = k
    · subst b
      exact (k'.resolve_left (Ne.symm hn)).symm
    exact (outside v pv sv b hb bi bj bk).trans (outside u pu su b hb bi bj bk).symm
  rcases branch hi sy su di with ui|ui
  · rcases branch hj sy su dj with uj|uj
    · exact Or.inl (check x px (fun _ _ => rfl) k hk (.inr ui) (.inr uj) (.inl rfl))
    rcases branch hk sz su dk with uk|uk
    · exact Or.inl (check x px (fun _ _ => rfl) j hj (.inr ui) (.inl rfl) (.inr uk))
    have pair : Equal (fun t => x t + u t) (fun t => y t + z t) := by
      apply only_one hi
      intro a ha ai
      change obs (row a) (fun t => x t + u t) = obs (row a) (fun t => y t + z t)
      rw [obs_plus,obs_plus]
      change lin x a + lin u a = lin y a + lin z a
      by_cases aj : a = j
      · subst a
        rw [uj,← zij,add_comm]
      by_cases ak : a = k
      · subst a
        rw [uk,← yik]
      rw [outside u pu su a ha ai aj ak,outside y py sy a ha ai aj ak,
        outside z pz sz a ha ai aj ak]
    have h := read_same pair i
    change obs (row i) (fun t => x t + u t) = obs (row i) (fun t => y t + z t) at h
    rw [obs_plus,obs_plus] at h
    change lin x i + lin u i = lin y i + lin z i at h
    exact (di (by linarith only [h,ui,iz])).elim
  · rcases branch hj sy su dj with uj|uj
    · exact Or.inr (Or.inr (check z pz sz k hk (.inr (ui.trans iz)) (.inr (uj.trans zij)) (.inl rfl)))
    · exact Or.inr (Or.inl (check y py sy k hk (.inr ui) (.inr uj) (.inl rfl)))

private noncomputable def bump (x : ℕ) (t : ℝ) (y : ℕ) := if y = x then t else 0

private lemma bump_nonneg (x y : ℕ) {t : ℝ} (h : 0 ≤ t) : 0 ≤ bump x t y := by
  unfold bump
  split
  · exact h
  · exact le_rfl

private lemma obs_bump (U : Finset ℕ) {x : ℕ} (hx : x ∈ D) (t : ℝ) :
    obs U (bump x t) = if x ∈ U then -t else t := by
  unfold obs
  rw [sum_eq_single_of_mem x hx]
  · simp [bump]
  · intro y _ ne
    simp [bump,ne]

/- Choose one point in each of the four cells of the given parity.
   The three signed observations on those points are mutually orthogonal,
   and each vanishes on constant weights. -/
private theorem interpolate {A B C : Finset ℕ}
    (h : ∃ p : Bool, ∀ i j k : Bool, (i ^^ j ^^ k) = p →
      ∃ x ∈ D, (x ∈ A ↔ i = true) ∧ (x ∈ B ↔ j = true) ∧ (x ∈ C ↔ k = true))
    (d : ℕ → ℝ) (r s t : ℝ) :
    ∃ m : ℕ → ℝ, (∀ x ∈ D, |d x| < m x) ∧
      obs A m = r ∧ obs B m = s ∧ obs C m = t := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨x,hx,ax,bx,cx⟩ := hp false false p (by cases p <;> rfl)
  obtain ⟨y,hy,ay,by',cy⟩ := hp false true (!p) (by cases p <;> rfl)
  obtain ⟨z,hz,az,bz,cz⟩ := hp true false (!p) (by cases p <;> rfl)
  obtain ⟨w,hw,aw,bw,cw⟩ := hp true true p (by cases p <;> rfl)
  let u (v : ℕ) := |d v| + 1
  let a := obs A u - r
  let b := obs B u - s
  let c := if p then -(obs C u - t) else obs C u - t
  let L := |a| + |b| + |c|
  let X := (L-a-b-c)/4
  let Y := (L-a+b+c)/4
  let Z := (L+a-b+c)/4
  let W := (L+a+b-c)/4
  refine ⟨fun i => u i + bump x X i + bump y Y i + bump z Z i + bump w W i,?_,?_,?_,?_⟩
  · intro i _
    have lx : 0 ≤ X := by
      unfold X L
      linarith only [le_abs_self a,le_abs_self b,le_abs_self c]
    have ly : 0 ≤ Y := by
      unfold Y L
      linarith only [le_abs_self a,neg_le_abs b,neg_le_abs c]
    have lz : 0 ≤ Z := by
      unfold Z L
      linarith only [neg_le_abs a,le_abs_self b,neg_le_abs c]
    have lw : 0 ≤ W := by
      unfold W L
      linarith only [neg_le_abs a,neg_le_abs b,le_abs_self c]
    unfold u
    linarith only [bump_nonneg x i lx,bump_nonneg y i ly,bump_nonneg z i lz,bump_nonneg w i lw]
  · simp only [obs_plus,obs_bump A hx,obs_bump A hy,obs_bump A hz,obs_bump A hw,
      ax,ay,az,aw,Bool.false_eq_true,ite_false,ite_true]
    unfold X Y Z W a
    ring
  · simp only [obs_plus,obs_bump B hx,obs_bump B hy,obs_bump B hz,obs_bump B hw,
      bx,by',bz,bw,Bool.false_eq_true,ite_false,ite_true]
    unfold X Y Z W b
    ring
  · simp only [obs_plus,obs_bump C hx,obs_bump C hy,obs_bump C hz,obs_bump C hw,
      cx,cy,cz,cw]
    unfold X Y Z W c
    cases p <;> simp <;> ring


private lemma scale_support {i j : ℕ} {d : ℕ → ℝ}
    (hd : ∀ q ∈ I, lin d q ≠ 0 ↔ q = i ∨ q = j) (r : ℝ) (hr : r ≠ 0) :
    ∀ q ∈ I, lin (fun n => r * d n) q ≠ 0 ↔ q = i ∨ q = j := by
  intro q hq
  rw [← hd q hq]
  have h : lin (fun n => r * d n) q = r * lin d q := by
    unfold lin
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    split <;> ring
  rw [h]
  exact ⟨fun u g => u (by rw [g,mul_zero]),mul_ne_zero hr⟩

private lemma scale_value (i : ℕ) (r : ℝ) (d : ℕ → ℝ) :
    lin (fun n => r * d n) i = r * lin d i := by
  unfold lin
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  split <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma reflect_two {d x : ℕ → ℝ} {i j : ℕ}
    (hd : ∀ q ∈ I, lin d q ≠ 0 ↔ q = i ∨ q = j)
    (hi : lin x i = lin d i) (hj : lin x j = lin d j) :
    Same x (fun t => x t - d t - d t) ∧ FlipPair x (fun t => x t - d t - d t) i j := by
  have h (a : ℕ) : lin (fun t => x t - d t - d t) a = lin x a - lin d a - lin d a := by
    change obs (row a) (fun t => x t - d t - d t) = _
    rw [obs_minus,obs_minus] <;> rfl
  constructor
  · intro U hU
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hU
    change (lin x a)^2 = (lin (fun t => x t - d t - d t) a)^2
    rw [h a]
    by_cases nz : lin d a ≠ 0
    · rcases (hd a ha).mp nz with rfl|rfl
      · rw [hi]
        ring
      · rw [hj]
        ring
    · rw [not_ne_iff.mp nz,sub_zero,sub_zero]
  · intro a ha
    rw [h a,← hd a ha]
    constructor <;> intro h₀ h₁
    · exact h₀ (by rw [h₁,sub_zero,sub_zero])
    · exact h₀ (by linarith only [h₁])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem sufficient {F : Finset (Finset ℕ)} (hf : F ∈ OV03.common) : Drawn F := by
  obtain ⟨⟨i,j,k⟩,mem,rfl⟩ := mem_image.mp hf
  obtain ⟨ht,hbits⟩ := List.mem_filter.mp (List.mem_toFinset.mp mem)
  have h := OV03.mem_t.mp ht
  have cert : certified i j k := count3.2 _ h
  obtain ⟨hi,hj,hk,ij,jk,_⟩ := mem3.mp h
  simp only [OV03.isCore,Bool.and_eq_true] at hbits
  have fi : i ∈ fam := mem_filter.mpr ⟨hi,hbits.1.1⟩
  have fj : j ∈ fam := mem_filter.mpr ⟨hj,hbits.1.2⟩
  have fk : k ∈ fam := mem_filter.mpr ⟨hk,hbits.2⟩
  obtain ⟨d,hd⟩ := dir2 fi fj ij
  obtain ⟨e,he⟩ := dir2 fi fk (ij.trans jk)
  let d' (t : ℕ) := lin e i * d t
  let e' (t : ℕ) := lin d i * e t
  have dp := scale_support hd (lin e i) ((he i hi).mpr (Or.inl rfl))
  have ep := scale_support he (lin d i) ((hd i hi).mpr (Or.inl rfl))
  have eq : lin d' i = lin e' i := by
    unfold d' e'
    rw [scale_value,scale_value,mul_comm]
  have par := center3_bits hi hj hk cert.2.2.2
  obtain ⟨x,hx,xi,xj,xk⟩ := interpolate par (fun t => 2*|d' t| + 2*|e' t|)
    (lin d' i) (lin d' j) (lin e' k)
  let y (t : ℕ) := x t - d' t - d' t
  let w (t : ℕ) := x t - e' t - e' t
  have px : Pos x := fun t ht => lt_of_le_of_lt (abs_nonneg _) (hx t ht)
  have py : Pos y := by
    intro t ht
    unfold y
    linarith only [le_abs_self (d' t), abs_nonneg (e' t),
      (le_abs_self _).trans_lt (hx t ht)]
  have pw : Pos w := by
    intro t ht
    unfold w
    linarith only [le_abs_self (e' t), abs_nonneg (d' t),
      (le_abs_self _).trans_lt (hx t ht)]
  have xi' : lin x i = lin d' i := xi
  obtain ⟨sy,p⟩ := reflect_two (x:=x) (d:=d') dp xi' xj
  obtain ⟨sw,q⟩ := reflect_two (x:=x) (d:=e') ep (xi'.trans eq) xk
  have xy : ¬Equal x y := fun hx => (p i hi).mpr (.inl rfl) (read_same hx i)
  have xw : ¬Equal x w := fun hx => (q i hi).mpr (.inl rfl) (read_same hx i)
  have yw : ¬Equal y w := by
    intro a
    have hne : lin x j ≠ lin w j :=
      fun h => (p j hj).mpr (.inr rfl) (h.trans (read_same a j).symm)
    exact ((q j hj).mp hne).elim ij.ne' jk.ne
  exact ⟨x,y,w,⟨px,py,pw,xy,xw,yw,sy,sw⟩,translate i j k hi hj hk x y w p q⟩

theorem drawn_iff (F : Finset (Finset ℕ)) : Drawn F ↔ F ∈ OV03.core := by
  rw [OV03.eq_core OV03.detected]
  exact ⟨necessary,sufficient⟩

end PA01


set_option maxRecDepth 16384 in
set_option maxHeartbeats 2200000 in
theorem Conjectures.TriangleLogSaving.Pa01 : (open scoped Classical in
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
let full := fun M : Finset (Finset ℕ) =>
  ∀ d : ℕ → ℝ, (∀ C ∈ M, lin C d = 0) → ∀ x ∈ D, d x = 0
let double := fun M : Finset (Finset ℕ) => ∀ F ∈ M.powersetCard 2, full (M \ F)
let H₀ : Finset (Finset ℕ) := {{12,142},{80,86,90},{83,119,132},{0,17,30,63,135,141},{124,126,169},{46,121,131,164},{55,134,148},{83,91,135,139,158},{0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170},{164,165},{21,34,35,63,67,76,78,85,89,99,158,160},{37,43}}
let M₀ := B ∪ H₀
let fixes := D.powerset.filter fun C => small C ∧ ok C ∧ C ∉ M₀ ∧ free (insert C M₀) ∧ double (insert C M₀)
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let same := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ C ∈ M, (lin C w)^2 = (lin C v)^2
let diff := fun (M : Finset (Finset ℕ)) (w v : ℕ → ℝ) => M.filter fun C => lin C w ≠ lin C v
let exactSet := fun M F => ∃ w v, pos w ∧ pos v ∧ ¬ eqD w v ∧ same M w v ∧ diff M w v = F
let corners := (M₀.powersetCard 3).filter fun F => ∀ C ∈ fixes, exactSet (insert C M₀) F
let triad := fun (x y z : ℕ → ℝ) =>
  pos x ∧ pos y ∧ pos z ∧ ¬ eqD x y ∧ ¬ eqD x z ∧ ¬ eqD y z ∧ same M₀ x y ∧ same M₀ x z
let flex := fun (x y z : ℕ → ℝ) => diff M₀ x y ∪ diff M₀ x z
let realized := (M₀.powerset).filter fun F =>
  ∃ x y z, triad x y z ∧ flex x y z = F
realized = corners ∧ realized.card = 30 ∧
∀ x y z, triad x y z → ∀ u, pos u → same M₀ x u → eqD x u ∨ eqD y u ∨ eqD z u) := by
  intro D' I' tape' row' L' B' lin' laws' ok' small' quads' free' full' double' H' M' fixes'
    pos eqD same diff exactSet corners triad flex realized
  have hrow : row' = OU02.r := by
    funext i
    ext x
    simp only [row', OU02.r,K.given,@Finset.mem_filter]
    rfl
  have hL : L' = OU02.L := by
    unfold L' OU02.L K.L
    congr 25 <;> apply Subsingleton.elim
  have hB : B' = OU02.B := by
    ext C
    simp only [B', OU02.B, @Finset.mem_image, @Finset.mem_sdiff,hL,hrow]
    rfl
  have hlin : lin' = OU02.lin := by
    funext C w
    unfold lin' OU02.lin K.lin
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ C <;> simp [hi]
  have hlaws : laws' = OU02.laws := by
    ext W
    simp only [laws',OU02.laws,@Finset.mem_filter,hB]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun C => imp_congr_right fun _ => ?_))
    apply iff_of_eq
    apply congrArg Even
    apply congrArg Finset.card
    ext i
    simp only [@Finset.mem_inter]
  have hok : ok' = OU02.ok := by
    funext U
    simp only [ok',OU02.ok,hlaws]
    apply propext
    refine forall_congr' fun W => imp_congr_right fun _ => ?_
    apply iff_of_eq
    apply congrArg Even
    apply congrArg Finset.card
    ext i
    simp only [@Finset.mem_inter]
  have hquads : quads' = OU02.quads := by
    funext M
    ext F
    simp only [quads', OU02.quads, @Finset.mem_filter,hlin]
    rfl
  have hf : free' = OU02.free := by
    funext M
    dsimp only [free',OU02.free]
    rw [hquads]
  have hfull : full' = OU02.full := by
    funext M
    dsimp only [full',OU02.full]
    rw [hlin]
    rfl
  have hd : double' = OU02.double := by
    funext M
    dsimp only [double',OU02.double]
    rw [hfull]
    congr! 16
  have hM : M' = OU02.M₀ := by
    unfold M' OU02.M₀
    rw [hB]
    congr! 5
    ext U
    simp only [H',OU02.H₀,@Finset.mem_insert,@Finset.mem_singleton,Finset.ext_iff]
  have hfix : fixes' = OU02.fixes := by
    ext C
    unfold fixes' OU02.fixes
    rw [@Finset.mem_filter,@Finset.mem_filter]
    dsimp only [small',OU02.small]
    rw [hB,hok,hM,hf,hd]
    congr! 22
  have er : M' = PairErasure.M := hM.trans OU02.original
  have eo : lin' = PairErasure.obs := hlin
  let _decEq : DecidableEq (Finset ℕ) := fun a b => Classical.propDecidable (a = b)
  have he (C : Finset ℕ) (F : Finset (Finset ℕ)) :
      exactSet (insert C M') F ↔ OV03.Mode C F := by
    simp only [exactSet,pos,eqD,same,diff,er,eo,D',OV03.Mode,
      PairErasure.Pos,PairErasure.D,Finset.ext_iff,@Finset.mem_filter,@Finset.mem_insert]
    constructor
    · rintro ⟨w,v,hw,hv,hn,hs,h⟩
      exact ⟨w,v,hw,hv,hn,hs,fun U => (h U).symm⟩
    · rintro ⟨w,v,hw,hv,hn,hs,h⟩
      exact ⟨w,v,hw,hv,hn,hs,fun U => (h U).symm⟩
  have hc : corners = OV03.core := by
    ext F
    unfold corners OV03.core
    rw [@Finset.mem_filter,@Finset.mem_filter]
    refine and_congr ?_ ?_
    · rw [er]
    · rw [hfix]
      exact forall_congr' fun C => imp_congr_right fun _ => he C F
  have ht (x y z : ℕ → ℝ) : triad x y z ↔ PA01.Triangle x y z := by
    unfold triad pos eqD same
    rw [er,eo] <;> rfl
  have hv (x y z : ℕ → ℝ) (F : Finset (Finset ℕ)) :
      flex x y z = F ↔ ∀ U, U ∈ F ↔ U ∈ PairErasure.M ∧
        (PairErasure.obs U x ≠ PairErasure.obs U y ∨ PairErasure.obs U x ≠ PairErasure.obs U z) := by
    simp only [flex,diff,er,eo,Finset.ext_iff,@Finset.mem_union,@Finset.mem_filter]
    refine forall_congr' fun U => ?_
    tauto
  have hr : realized = OV03.core := by
    ext F
    unfold realized
    rw [@Finset.mem_filter, @Finset.mem_powerset, ← PA01.drawn_iff, er]
    constructor
    · rintro ⟨_,x,y,z,h,e⟩
      exact ⟨x,y,z,(ht x y z).mp h,(hv x y z F).mp e⟩
    · rintro ⟨x,y,z,h,e⟩
      exact ⟨fun U hu => ((e U).mp hu).1,x,y,z,(ht x y z).mpr h,(hv x y z F).mpr e⟩
  refine ⟨hr.trans hc.symm,?_,?_⟩
  · rw [hr]
    exact OV03.answer.1
  · intro x y z h u hu hs
    unfold same at hs
    rw [er,eo] at hs
    exact PA01.unique_fourth ((ht x y z).mp h) u hu hs
