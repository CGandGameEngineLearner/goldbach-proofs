import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Analysis

namespace RepairFamily
open Finset Extra
open JRSeven (D)

variable {q i j k t r x : ℕ}

def usable (a : ℕ) (l : List ℕ) := (opts a l).filter (fun i => decide (i ∉ fresh))
def seen (s x : ℕ) := (cols x).any fun i => decide (i ∉ fresh) && iso s x i

def guardSet (s : ℕ) (maybe sure : List ℕ) :=
  twice (conflicts s (usable (mask (maybe ++ sure)) sure))

def scan (s : ℕ) : List ℕ → List ℕ → Bool
  | [], keep => keep.length < 2 || guardSet s [] keep
  | a::as,keep =>
    (decide (2 ≤ keep.length) && guardSet s (a::as) keep) ||
      (scan s as keep && scan s as (a::keep))

def check (s : List ℕ) :=
  let z := mask s
  let l := s.dedup
  let pool := l.filter fun x => !seen z x
  scan z pool [] && (l.filter (seen z)).all fun x => scan z pool [x]

lemma member {a : ℕ} {s : List ℕ} {i : ℕ} (h : i ∈ usable a s) :
    i ∉ fresh ∧ ∃ x ∈ s, iso a x i = true := by
  simp only [usable,List.mem_filter,decide_eq_true_eq,opts,List.mem_flatMap] at h
  obtain ⟨⟨x,hx,_,iso⟩,ne⟩ := h
  exact ⟨ne,x,hx,iso⟩

def ClashIn (S A : Finset ℕ) (e : ℕ) :=
  ∃ i ∈ I, i ∉ fresh ∧ i ≠ e ∧ ∃ j ∈ I, j ∉ fresh ∧ j ≠ e ∧
    (R i ∩ A).card = 1 ∧ (R j ∩ A).card = 1 ∧ Disjoint (R i ∩ S) (R j ∩ S)

lemma guard_ok {s maybe sure : List ℕ} {A : Finset ℕ}
    (g : guardSet (mask s) maybe sure = true)
    (lo : ∀ x ∈ sure, x ∈ A) (hi : ∀ x ∈ A, x ∈ maybe ∨ x ∈ sure) (e : ℕ) :
    ClashIn s.toFinset A e := by
  let V := usable (mask (maybe ++ sure)) sure
  have pick {i} (h : i ∈ V) : i ∈ I ∧ i ∉ fresh ∧ (R i ∩ A).card = 1 := by
    obtain ⟨u,x,hx,a⟩ := member h
    obtain ⟨v,c⟩ := iso_ok a
    have sup : A ⊆ (maybe ++ sure).toFinset :=
      fun y hy => List.mem_toFinset.mpr (List.mem_append.mpr (hi y hy))
    have le := inter_subset_inter (Subset.rfl : R i ⊆ R i) sup
    rw [c] at le
    have rv : x ∈ R i := (mem_inter.mp (show x ∈ R i ∩ (maybe ++ sure).toFinset by
      rw [c]; exact mem_singleton_self _)).1
    have eq := Subset.antisymm le (singleton_subset_iff.mpr (mem_inter.mpr ⟨rv,lo x hx⟩))
    exact ⟨v,u,by rw [eq,card_singleton]⟩
  obtain ⟨⟨i,j⟩,a,b⟩ := twice_ok g e
  simp only [conflicts,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq,beq_iff_eq] at a
  obtain ⟨i,hi,j,⟨hj,z⟩,rfl,rfl⟩ := a
  obtain ⟨ii,it,ic⟩ := pick hi
  obtain ⟨ji,jt,jc⟩ := pick hj
  simp only [avoids,Bool.and_eq_true,bne_iff_ne] at b
  refine ⟨i,ii,it,b.1,j,ji,jt,b.2,ic,jc,disjoint_left.mpr ?_⟩
  intro x hz hx
  have w : (rb i &&& rb j &&& mask s).testBit x = true := by
    rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,bit ii,bit ji,mark]
    exact ⟨⟨(mem_inter.mp hz).1,(mem_inter.mp hx).1⟩,List.mem_toFinset.mp (mem_inter.mp hx).2⟩
  simp [z] at w


lemma scan_ok {s : List ℕ} {A : Finset ℕ} (e) (size : 1 < A.card)
    (maybe sure : List ℕ) (test : scan (mask s) maybe sure = true)
    (lo : ∀ x ∈ sure, x ∈ A) (hi : ∀ x ∈ A, x ∈ maybe ∨ x ∈ sure) :
    ClashIn s.toFinset A e := by
  induction maybe generalizing sure with
  | nil =>
    have sub : A ⊆ sure.toFinset := fun x hx =>
      List.mem_toFinset.mpr ((hi x hx).resolve_left (by simp))
    have len := (card_le_card sub).trans (List.toFinset_card_le sure)
    have ns : ¬sure.length < 2 := by omega
    simp only [scan,ns,decide_false,Bool.false_or] at test
    exact guard_ok test lo hi e
  | cons x xs ih =>
    rw [scan,Bool.or_eq_true] at test
    rcases test with good|both
    · exact guard_ok (Bool.and_eq_true_iff.mp good).2 lo hi e
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
    by_cases hx : x ∈ A
    · refine ih (x::sure) b ?_ ?_
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hx
        exact lo _ hy
      · intro y hy
        simpa only [List.mem_cons,or_assoc,or_left_comm] using (hi y hy)
    refine ih sure a lo ?_
    intro y hy
    have ne : y ≠ x := fun he => hx (he ▸ hy)
    simpa only [List.mem_cons,ne,false_or] using hi y hy

lemma check_ok {s : List ℕ} {A : Finset ℕ} (test : check s = true)
    (sub : A ⊆ s.toFinset) (size : 1 < A.card) (e : ℕ)
    (exp : ∀ x ∈ A, ∀ i ∈ I, i ∉ fresh → R i ∩ s.toFinset = {x} → i = e) :
    ClashIn s.toFinset A e := by
  let p := seen (mask s)
  let pool := s.dedup.filter fun x => !p x
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
  have mem (x) (hx : x ∈ A) : x ∈ s.dedup := List.mem_dedup.mpr (List.mem_toFinset.mp (sub hx))
  have forced (x) (hx : x ∈ A) (u : p x = true) : R e ∩ s.toFinset = {x} := by
    obtain ⟨i,_,t⟩ := List.any_eq_true.mp u
    obtain ⟨v,r⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨hi,he⟩ := iso_ok r
    rw [exp x hx i hi (of_decide_eq_true v) he] at he
    exact he
  by_cases h : ∃ x ∈ A, p x = true
  · obtain ⟨x,hx,u⟩ := h
    have t := List.all_eq_true.mp b x (List.mem_filter.mpr ⟨mem x hx,u⟩)
    refine scan_ok e size pool [x] t (by simpa) ?_
    intro y hy
    by_cases v : p y = true
    · exact Or.inr (List.mem_singleton.mpr (singleton_inj.mp
        ((forced y hy v).symm.trans (forced x hx u))))
    exact Or.inl (List.mem_filter.mpr ⟨mem y hy,by simp [v]⟩)
  refine scan_ok e size pool [] a (by simp) ?_
  intro y hy
  have v : ¬p y = true := fun t => h ⟨y,hy,t⟩
  exact Or.inl (List.mem_filter.mpr ⟨mem y hy,by simp [v]⟩)

/- A single check for all eight modified matrices. Use only the 166
unchanged ordinary rows for the light-support search of KB03. Enlarge
every block to include all of its possible versions. -/
def envelope (i : ℕ) : List ℕ :=
  if i = 28 then first else if i ∈ swaps then 81 :: Extra.rows i else Extra.rows i

lemma guard (hq : q ∈ swaps) (hi : i ∈ I) : panel q i ⊆ (envelope (label i)).toFinset := by
  by_cases hf : i ∈ fresh
  · exact (by decide +kernel : ∀ q ∈ swaps, ∀ i ∈ fresh,
      panel q i ⊆ (envelope (label i)).toFinset) q hq i hf
  have a := lt_of_not_ge (mt (fresh_iff i).mp hf)
  have eq : envelope (label i) = Extra.rows (label i) :=
    (by decide +kernel : ∀ j ∈ range 28, envelope j = Extra.rows j) _ (mem_range.mpr a)
  rw [eq,tab (parent_in i),old hq hi a]
  exact par hi

def boardList (u v : ℕ) := envelope (block u) ++ envelope (block v)
def emptyPair (s : List ℕ) :=
  (List.range 48).filter fun i => decide (i ∉ fresh) && (rb i &&& mask s == 0)
def room (s : List ℕ) := ((emptyPair s).toFinset.card ≥ 2)
instance (s) : Decidable (room s) := by unfold room; infer_instance

def areas (u : ℕ) := (List.range 38).all fun v => decide (v < u) ||
  (decide (room (boardList u v)) && check (boardList u v))
def Safe : Prop := ∀ u < 38, areas u = true
def groupOK (a n : ℕ) := (List.range n).all fun i => areas (a+i)

lemma combine {a n : ℕ} (h : groupOK a n = true) {i : ℕ} (lo : a ≤ i) (hi : i < a+n) :
    areas i = true := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  exact List.all_eq_true.mp h k (List.mem_range.mpr (by omega))

lemma chamber (good : Safe) (hq : q ∈ swaps) (hi : i ∈ I) (hj : j ∈ I) :
    ∃ s : List ℕ, panel q i ∪ panel q j ⊆ s.toFinset ∧ room s ∧ check s = true := by
  have each {i} (h : i ∈ I) :
      group i < 38 ∧ panel q i ⊆ (envelope (block (group i))).toFinset := by
    refine ⟨(grouped h).1,?_⟩
    have e : label i = block (group i) := row_label ⟨_,mem_range.mp h⟩
    rw [← e];exact guard hq h
  have sorted {u v} (hu : u < 38) (hv : v < 38) (le : u ≤ v) :
      room (boardList u v) ∧ check (boardList u v) = true := by
    have t := List.all_eq_true.mp (good u hu) v (List.mem_range.mpr hv)
    simpa [not_lt.mpr le] using t
  obtain ⟨a,b⟩ := each hi
  obtain ⟨c,d⟩ := each hj
  rcases le_total (group i) (group j) with le|le
  · refine ⟨_,?_,sorted a c le⟩
    rw [boardList,List.toFinset_append]
    exact union_subset_union b d
  · refine ⟨_,?_,sorted c a le⟩
    rw [boardList,List.toFinset_append,union_comm (panel q i)]
    exact union_subset_union d b

lemma vacant {s : List ℕ} (hr : room s) (e : ℕ) :
    ∃ i ∈ I, i ∉ fresh ∧ i ≠ e ∧ Disjoint (R i) s.toFinset := by
  have r : ¬(emptyPair s).toFinset ⊆ ({e} : Finset ℕ) := by
    intro t
    have h := card_le_card t
    rw [card_singleton] at h
    unfold room at hr
    omega
  obtain ⟨i,hi,ne⟩ := not_subset.mp r
  obtain ⟨a,b⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
  have h : i ∈ I := mem_range.mpr ((List.mem_range.mp a).trans (by decide))
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp b
  refine ⟨i,h,of_decide_eq_true u,by simpa using ne,disjoint_left.mpr ?_⟩
  intro x hx hy
  have c : (rb i &&& mask s).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit h,mark];exact ⟨hx,List.mem_toFinset.mp hy⟩
  simp [beq_iff_eq.mp v] at c

noncomputable section
variable {e : ℕ} {m d : ℕ → ℝ}
open scoped Classical
lemma fixed_active (h : Readings q e m d) (hi : i ∈ I) (fix : i ∉ fresh)
    (he : i ≠ e) (nz : score d i ≠ 0) : Half m (R i) := by
  have u := old h.plan hi (lt_of_not_ge (mt (fresh_iff i).mp fix))
  rw [← u]
  apply h.half
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨he,hi⟩,by rwa [measure,u]⟩

set_option maxRecDepth 8192 in
lemma zero_sum (h : Readings q e m d) {s : List ℕ} (hr : room s)
    (hs : live m ⊆ s.toFinset) : (∑ x ∈ D, d x) = 0 := by
  obtain ⟨i,hi,ht,he,out⟩ := vacant hr e
  have empty := disjoint_iff_inter_eq_empty.mp out
  have dz := restrict_sum (inside i) (h.support.trans hs)
  rw [empty,sum_empty] at dz
  by_contra hn
  have nz : score d i ≠ 0 := by simpa [score,←dz] using hn
  have hh := restrict_bal h.mass hs (fixed_active h hi ht he nz)
  rw [Half,empty,sum_empty,mul_zero] at hh
  exact (mass_pos h.mass).ne hh

lemma fixed_half (h : Readings q e m d) (hz : (∑ x ∈ D, d x) = 0) {i} (hi : i ∈ I)
    (ht : i ∉ fresh) (he : i ≠ e) (one : (R i ∩ diff d).card = 1) : Half m (R i) := by
  have nh := one_nonzero (inside i) one
  exact fixed_active h hi ht he (by simp [score,hz,nh])
lemma lit_unique (h : Readings q e m d) {x y} (hx : x ∈ diff d) (hy : y ∈ diff d)
    (u : Half m {x}) (v : Half m {y}) : x = y := by
  by_contra ne
  have sub := full h.mass (singleton_subset_iff.mpr (supp_in d hx))
    (singleton_subset_iff.mpr (supp_in d hy)) u v (by simpa using ne)
  have bound := h.mass.size.trans (card_le_card sub)
  simp [card_pair ne] at bound

lemma two_dim (h : Readings q e m d) (hd : 3 ≤ (diff d).card) : 1 < (light m d).card := by
  have one : (diff d \ light m d).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    simp only [light,mem_sdiff,mem_filter,not_and,not_not] at hx hy
    exact lit_unique h hx.1 hy.1 (hx.2 hx.1) (hy.2 hy.1)
  have := card_sdiff_add_card_eq_card (show light m d ⊆ diff d from filter_subset ..)
  omega


lemma exposed_out (h : Readings q e m d) (hz : (∑ x ∈ D, d x) = 0)
    {S} (hs : live m ⊆ S) (x) (hx : x ∈ light m d)
    (i) (hi : i ∈ I) (ht : i ∉ fresh) (iso : R i ∩ S = {x}) : i = e := by
  by_contra ne
  obtain ⟨dx,small⟩ := mem_filter.mp hx
  have sub := inter_subset_inter (Subset.rfl : R i ⊆ R i) (h.support.trans hs)
  rw [iso] at sub
  have rx := (mem_inter.mp (show x ∈ R i ∩ S by rw [iso]; simp)).1
  have one := Subset.antisymm sub (singleton_subset_iff.mpr (mem_inter.mpr ⟨rx,dx⟩))
  have bal := fixed_half h hz hi ht ne (by rw [one,card_singleton])
  exact small (iso ▸ restrict_bal h.mass hs bal)

lemma avoid (h : Readings q e m d) (hz : (∑ x ∈ D, d x) = 0) (size : 1 < (light m d).card)
    {i} (hi : i ∈ I) (ht : i ∉ fresh) (he : i ≠ e) (one : (R i ∩ light m d).card = 1)
    {x} (hx : x ∈ diff d) (lit : Half m {x}) : x ∈ R i := by
  by_contra out
  have eq : R i ∩ diff d = R i ∩ light m d := by
    refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (filter_subset ..))
    intro z h
    obtain ⟨rz,dz⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨rz,mem_filter.mpr ⟨dz,fun l => out (lit_unique ‹Readings q e m d› dz hx l lit ▸ rz)⟩⟩
  have bal := fixed_half h hz hi ht he (by rw [eq,one])
  have sub := full h.mass (inside i) (singleton_subset_iff.mpr (supp_in d hx))
    bal lit (by simpa using out)
  have all : light m d ⊆ R i := by
    intro z hz
    obtain ⟨dz,small⟩ := mem_filter.mp hz
    exact (mem_union.mp (sub (h.support dz))).resolve_right fun hz =>
      small ((mem_singleton.mp hz).symm ▸ lit)
  rw [inter_eq_right.mpr all] at one
  omega

lemma no_clash (h : Readings q e m d) (hz : (∑ x ∈ D, d x) = 0)
    {S} (hs : live m ⊆ S) (large : 3 ≤ (diff d).card)
    (hit : ClashIn S (light m d) e) : False := by
  obtain ⟨i,hi,it,ie,j,hj,jt,je,oi,oj,disj⟩ := hit
  have few := two_dim h large
  have sub := h.support.trans hs
  have eq : light m d = diff d := by
    refine Subset.antisymm (filter_subset ..) ?_
    intro x hx
    refine mem_filter.mpr ⟨hx,fun lit => ?_⟩
    exact disjoint_left.mp disj
      (mem_inter.mpr ⟨avoid h hz few hi it ie oi hx lit,sub hx⟩)
      (mem_inter.mpr ⟨avoid h hz few hj jt je oj hx lit,sub hx⟩)
  rw [eq] at oi oj
  have a := restrict_bal h.mass hs (fixed_half h hz hi it ie oi)
  have b := restrict_bal h.mass hs (fixed_half h hz hj jt je oj)
  have both := full h.mass (inter_subset_left.trans (inside i))
    (inter_subset_left.trans (inside j)) a b disj
  have le : diff d ⊆ (R i ∩ diff d) ∪ (R j ∩ diff d) := by
    intro x hx
    rcases mem_union.mp (both (h.support hx)) with rx|rx
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp rx).1,hx⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp rx).1,hx⟩)
  have bound := (large.trans (card_le_card le)).trans (card_union_le _ _)
  omega


end

end RepairFamily
