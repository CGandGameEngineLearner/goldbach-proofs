import Mathlib
import Conjectures.TriangleLogSaving.Ka02.Rank

namespace RepairDual
open Finset
open C28 (D R rb live diff Half label score touch paired bundle)
open Puncture (I V vol equation)
open JD03 (B value)

lemma invert (h : Valid) {i j k r : ℕ} {u v w : Bool}
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : label i < label j) (jk : label j < label k)
    (a : touch i j) (b : touch i k) (c : touch j k)
    (ui : u = true → 28 ≤ i) (vj : v = true → 28 ≤ j) (wk : w = true → 28 ≤ k)
    (hr : r ∈ B) (ri : r ≠ i) (rj : r ≠ j) (rk : r ≠ k) :
    vol (groupCol i u) (groupCol j v) (groupCol k w) (col r) ≠ 0 := by
  have h₀ := h i hi
  unfold goodRow at h₀
  have h₁ := List.all_eq_true.mp h₀ j
    (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hj), C28.later_ok hi hj ij a⟩)
  have h₂ := List.all_eq_true.mp h₁ k
    (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hk), C28.later_ok hi hk (ij.trans jk) b⟩)
  simp only [C28.later_ok hj hk jk c, Bool.not_true, Bool.false_or, goodTriple] at h₂
  have h₃ := List.all_eq_true.mp h₂ u (C28.choice ui)
  have h₄ := List.all_eq_true.mp h₃ v (C28.choice vj)
  have h₅ := List.all_eq_true.mp h₄ w (C28.choice wk)
  rw [← spikes_correct,List.mem_toFinset] at hr
  simpa [ri,rj,rk] using List.all_eq_true.mp h₅ r hr


def misses (p q i : ℕ) := rb i &&& (rb p ||| rb q) = 0
instance (p q i) : Decidable (misses p q i) := inferInstanceAs (Decidable (_ = (0 : ℕ)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma outside : ∀ p q : Fin 28,
    (∃ i ∈ range 37, i ∉ lost ∧ misses p q i) ∧
      2 ≤ (lost.filter (misses p q)).card := by decide +kernel

lemma empty {p q i : ℕ} (hp : p ∈ I) (hq : q ∈ I) (hi : i ∈ I)
    (h : misses p q i) : Disjoint (R i) (R p ∪ R q) := by
  refine disjoint_left.mpr fun x hx he => ?_
  have b : (rb i &&& (rb p ||| rb q)).testBit x = true := by
    rw [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,
      C28.bit hi,C28.bit hp,C28.bit hq]
    exact ⟨hx,mem_union.mp he⟩
  unfold misses at h
  simp [h] at b

noncomputable section
open scoped Classical

def moving (d : ℕ → ℝ) := (I \ B).filter fun i => value d i ≠ 0
lemma moving_in (d) : moving d ⊆ I := (filter_subset ..).trans sdiff_subset

structure Data (e : ℕ) (m d : ℕ → ℝ) : Prop where
  mass : C28.Scene 0 m 0
  visible : diff d ⊆ live m
  balance : ∀ i ∈ moving d, Half m (R i)
  off : ∀ i ∈ B, i ≠ e → value d i = 0

variable {e : ℕ} {m d : ℕ → ℝ}

lemma unchanged (d : ℕ → ℝ) {i : ℕ} (hi : i ∈ I) (hn : i ∉ B) :
    score d i = value d i := by simp [JD03.score_eq d hi, hn]

lemma center (h : Data e m d) (he : e ∈ I) (hz : d 81 = 0) :
    ∀ x ∈ D, d x = 0 := by
  refine C28.recover he ⟨h.mass.nn,h.visible,h.mass.size,?_⟩
  intro i hi
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  obtain ⟨ne,hi⟩ := mem_erase.mp hi
  have v : value d i ≠ 0 := by simpa [JD03.score_eq d hi,hz] using hn
  exact h.balance i (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,fun b => v (h.off i b ne)⟩,v⟩)


lemma clear_sum {t : ℕ → ℝ} {i : ℕ} (h : ∀ x ∈ live m, x ∉ R i)
    (ht : diff t ⊆ live m) : ∑ x ∈ R i, t x = 0 := by
  refine sum_eq_zero fun x hx => ?_
  by_contra hn
  exact h x (ht (mem_filter.mpr ⟨C28.inside i hx, hn⟩)) hx

/- A disjoint pair confines all the mass to two parent sets. A clean
row missing both parents forces zero total difference. Two raw repairs
also miss both, and at least one has zero modified score. -/
set_option maxRecDepth 4096 in
lemma confined (h : Data e m d) {p q : ℕ} (hp : p < 28) (hq : q < 28)
    (hs : live m ⊆ R p ∪ R q) : d 81 = 0 := by
  have pi : p ∈ I := mem_range.mpr (show p < 175 by omega)
  have qi : q ∈ I := mem_range.mpr (show q < 175 by omega)
  have clear {i : ℕ} (hi : i ∈ I) (ho : misses p q i) (x) (hx : x ∈ live m) : x ∉ R i :=
    fun hh => disjoint_left.mp (empty pi qi hi ho) hh (hs hx)
  have h0 {i : ℕ} (hi : i ∈ I) (ho : misses p q i) :
      score d i = ∑ x ∈ D, d x := by
    rw [score,clear_sum (clear hi ho) h.visible,mul_zero,sub_zero]
  obtain ⟨⟨i,hi,bi,ai⟩,bt⟩ := outside ⟨p,hp⟩ ⟨q,hq⟩
  rw [lost_eq] at bi bt
  have ii : i ∈ I := by
    have := mem_range.mp hi
    exact mem_range.mpr (show i < 175 by omega)
  have ze : value d i = 0 := by
    by_contra hn
    have bal := h.balance i (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ii,bi⟩,hn⟩)
    have vis : diff m ⊆ live m := by
      intro x hx
      obtain ⟨hx,hne⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,lt_of_le_of_ne (h.mass.nn x hx) (Ne.symm hne)⟩
    unfold Half at bal
    rw [clear_sum (clear ii ai) vis, mul_zero] at bal
    exact (C28.mass_pos (e:=0) (m:=m) (d:=0) h.mass).ne bal
  have hs' : ∃ r ∈ B, r ≠ e ∧ misses p q r := by
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp bt
    obtain ⟨ha,oa⟩ := mem_filter.mp ha
    obtain ⟨hb,ob⟩ := mem_filter.mp hb
    by_cases h : a = e
    · exact ⟨b,hb,h ▸ ne.symm,ob⟩
    exact ⟨a,ha,h,oa⟩
  obtain ⟨r,hr,ne,ar⟩ := hs'
  have eq := (h0 (range_B hr) ar).trans (h0 ii ai).symm
  rw [JD03.score_eq _ (range_B hr), ite_eq_left hr, h.off _ hr ne, unchanged _ ii bi, ze] at eq
  linarith

lemma paired_rows (h : Data e m d) (hz : d 81 ≠ 0) :
    ∀ i ∈ moving d, ∀ j ∈ moving d, touch i j := by
  intro i hi j hj ha
  have hh := C28.full h.mass (C28.inside _) (C28.inside _)
    (h.balance i hi) (h.balance j hj) ha
  exact hz (confined h (Nat.mod_lt i (by decide : 0 < 28)) (Nat.mod_lt j (by decide : 0 < 28))
    (hh.trans (union_subset_union (fun _ hx => C28.par hx) (fun _ hx => C28.par hx))))


def fiber (d : ℕ → ℝ) (i : ℕ) := bundle i (paired (moving d) i)

lemma tied (h : Data e m d) {i : ℕ} (a : paired (moving d) i = true) :
    value d (label i) = value d i := by
  obtain ⟨hi,_,hj⟩ := of_decide_eq_true a
  have hi' := mem_sdiff.mp (mem_filter.mp hi).1
  have hj' := mem_sdiff.mp (mem_filter.mp hj).1
  rw [← unchanged _ hi'.1 hi'.2, ← unchanged _ hj'.1 hj'.2]
  have sub : R i ⊆ R (label i) := fun _ hx => C28.par hx
  suffices ∑ x ∈ R i, d x = ∑ x ∈ R (label i), d x by rw [score,score,this]
  refine sum_subset sub fun x hx hx' => ?_
  by_contra hn
  have hz := h.visible (mem_filter.mpr ⟨C28.inside _ hx,hn⟩)
  have cut := C28.bind h.mass (h.balance _ hi) (h.balance _ hj) hz
  exact hx' ((cut.2 sub).resolve_left (not_not.mpr hx))

lemma fiber_sum (h : Data e m d) (i : ℕ) (p : Fin 4) :
    ∑ a ∈ fiber d i, (col a p : ℝ) * value d a =
      (groupCol i (paired (moving d) i) p : ℝ) * value d i := by
  by_cases hp : paired (moving d) i = true
  · have b : 28 ≤ i := (of_decide_eq_true hp).2.1
    have ne : i ≠ i % 28 := by omega
    have t : value d (i % 28) = value d i := tied h hp
    simp [fiber,bundle,hp,groupCol,label,ne,t,add_mul]
  simp [fiber,bundle,hp,groupCol]

lemma fiber_zero (h : Data e m d) {i : ℕ} (z : value d i = 0) :
    ∀ a ∈ fiber d i, value d a = 0 := by
  unfold fiber bundle
  split
  · next hp =>
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact z
    rw [mem_singleton.mp ha]
    exact (tied h hp).trans z
  simpa

lemma spare (he : e ∈ B) {U : Finset ℕ} (u : U.card ≤ 6) :
    ∃ r ∈ B, r ∉ U ∧ (e ∈ U ∨ r = e) := by
  by_cases h : e ∈ U
  · have n : ¬ B ⊆ U := by
      intro hu
      have t := card_le_card hu
      rw [JD03.size_B] at t
      omega
    obtain ⟨r,hr,hn⟩ := not_subset.mp n
    exact ⟨r,hr,hn,.inl h⟩
  exact ⟨e,he,h,.inr rfl⟩

lemma self_fiber (i : ℕ) : i ∈ fiber d i := by
  unfold fiber bundle
  split <;> simp


/- Mark only changing unmodified rows. Their representative rows give
one triangle after padding. Each representative stands for a singleton
or for a nested pair with equal signed difference. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
lemma recover (certified : Valid) (he : e ∈ B) (h : Data e m d) :
    ∀ x ∈ D, d x = 0 := by
  by_cases hz : d 81 = 0
  · exact center h (range_B he) hz
  have clique := C28.rep_fam (moving_in d) (paired_rows h hz)
  obtain ⟨W,hw,t,three⟩ := clique.fill
  obtain ⟨i,hi,j,hj,k,hk,ij,jk,ws⟩ := t.triangle three
  let U := fiber d i ∪ fiber d j ∪ fiber d k
  have ui : U ⊆ I := union_subset
    (union_subset (C28.bsub (t.rows hi) _) (C28.bsub (t.rows hj) _)) (C28.bsub (t.rows hk) _)
  have us : U.card ≤ 6 := (card_union_le _ _).trans (add_le_add
    ((card_union_le _ _).trans (add_le_add (C28.bsize ..) (C28.bsize ..))) (C28.bsize ..))
  obtain ⟨r,hr,out,replace⟩ := spare he us
  have v (a) (ha : a ∈ I) (notin : a ∉ insert r U) : value d a = 0 := by
    by_cases hb : a ∈ B
    · refine h.off a hb fun eq => ?_
      subst a
      exact notin (mem_insert.mpr (replace.symm.imp_left Eq.symm))
    by_contra hn
    obtain ⟨s,hs,hg⟩ := C28.cover
      (show a ∈ moving d from mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,hb⟩,hn⟩)
    have hw' := hw hs
    rw [ws] at hw'
    simp only [mem_insert,mem_singleton] at hw'
    apply notin
    refine mem_insert_of_mem ?_
    change a ∈ fiber d s at hg
    simp only [U,mem_union]
    rcases hw' with rfl|rfl|rfl
    · exact .inl (.inl hg)
    · exact .inl (.inr hg)
    · exact .inr hg
  have rd : ∀ a ∈ U, r ≠ a := fun a ha e' => out (e'.symm ▸ ha)
  have count (a) (ha : paired (moving d) a = true) : 28 ≤ a := (of_decide_eq_true ha).2.1
  have nons := invert certified (t.rows hi) (t.rows hj) (t.rows hk) ij jk
    (t.hits i hi j hj) (t.hits i hi k hk) (t.hits j hj k hk)
    (count i) (count j) (count k) hr
    (rd _ (mem_union_left _ (mem_union_left _ (self_fiber i))))
    (rd _ (mem_union_left _ (mem_union_right _ (self_fiber j))))
    (rd _ (mem_union_right _ (self_fiber k)))
  let g (a) := groupCol a (paired (moving d) a)
  have lin : equation (g i) (g j) (g k) (col r)
      (value d i) (value d j) (value d k) (value d r) := by
    intro p
    have z : ∑ a ∈ insert r U, (col a p : ℝ) * value d a = 0 := by
      exact (sum_subset (insert_subset (range_B hr) ui)
        (fun a ha hn => by rw [v a ha hn,mul_zero])).trans (relation d p)
    have a : Disjoint (fiber d i) (fiber d j) := C28.bdisj ij _ _
    have b : Disjoint (fiber d i ∪ fiber d j) (fiber d k) :=
      disjoint_union_left.mpr ⟨C28.bdisj (ij.trans jk) _ _, C28.bdisj jk _ _⟩
    unfold U at *
    rw [sum_insert out, sum_union b, sum_union a, fiber_sum h, fiber_sum h, fiber_sum h] at z
    exact (add_comm _ _).trans z
  obtain ⟨zi,zj,zk,zr⟩ := Puncture.independent nons lin
  refine JD03.recover d (range_B hr) fun a ha ne => ?_
  by_cases n : a ∈ U
  · simp only [U,mem_union] at n
    rcases n with (s|s)|s
    · exact fiber_zero h zi a s
    · exact fiber_zero h zj a s
    · exact fiber_zero h zk a s
  exact v a ha (by simp only [mem_insert, ne, n, or_self, not_false_eq_true])


lemma sub (w v : ℕ → ℝ) (i : ℕ) : value (w-v) i = value w i - value v i := by
  unfold value
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by simp only [Pi.sub_apply]; split <;> ring

lemma add (w v : ℕ → ℝ) (i : ℕ) : value (w+v) i = value w i + value v i := by
  unfold value
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by simp only [Pi.add_apply]; split <;> ring

lemma alternative {w v : ℕ → ℝ} {i : ℕ} (h : value w i ^ 2 = value v i ^ 2) :
    value (w-v) i = 0 ∨ value (w+v) i = 0 := by
  rw [sub,add,sub_eq_zero,add_eq_zero_iff_eq_neg]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

theorem two (certified : Valid) {w v : ℕ → ℝ}
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x) (many : 3 ≤ (live w).card)
    (ag : ∀ i ∈ I, value w i ^ 2 = value v i ^ 2) (ns : ¬ ∀ x ∈ D, w x = v x) :
    2 ≤ (B.filter fun i => value (w+v) i = 0).card := by
  classical
  let F := B.filter fun i => value (w+v) i = 0
  by_contra! small
  obtain ⟨e,he,hf⟩ : ∃ e ∈ B, ∀ i ∈ F, i = e := by
    by_cases ex : F.Nonempty
    · obtain ⟨e,he⟩ := ex
      have tiny : F.card ≤ 1 := Nat.le_of_lt_succ small
      exact ⟨e,(mem_filter.mp he).1,fun i hi => card_le_one.mp tiny i hi e he⟩
    exact ⟨28, by rw [← lost_eq]; decide,fun i hi => (ex ⟨i,hi⟩).elim⟩
  have mass : C28.Scene 0 (w+v) 0 := by
    refine ⟨fun x hx => add_nonneg (hw x hx) (hv x hx),?_,many.trans (card_le_card ?_),?_⟩
    · intro x hx
      exact ((mem_filter.mp hx).2 rfl).elim
    · intro x hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,add_pos_of_pos_of_nonneg hp (hv x hx)⟩
    · intro i hi
      exact ((mem_filter.mp hi).2 (by simp [score])).elim
  have dat : Data e (w+v) (w-v) := by
    refine ⟨mass,?_,?_,?_⟩
    · intro x hx
      obtain ⟨hx,nz⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hx,?_⟩
      change w x - v x ≠ 0 at nz
      change 0 < w x + v x
      rcases nz.lt_or_gt with z|z <;> linarith only [hw x hx,hv x hx,z]
    · intro i hi
      obtain ⟨hi,nz⟩ := mem_filter.mp hi
      obtain ⟨hi,hb⟩ := mem_sdiff.mp hi
      have z := (alternative (ag i hi)).resolve_left nz
      rw [← unchanged _ hi hb,score] at z
      exact (sub_eq_zero.mp z).symm
    · intro i hi ne
      exact (alternative (ag i (range_B hi))).resolve_right
        (fun h => ne (hf i (mem_filter.mpr ⟨hi,h⟩)))
  exact ns (fun x hx => sub_eq_zero.mp (recover certified he dat x hx))

def repair (i : ℕ) := if i ∈ lost then insert 81 (JRSeven.row i) else JRSeven.row i

lemma repaired {i x : ℕ} (hi : i ∈ I) (hx : x ∈ D) :
    x ∈ repair i ↔ JD03.side i x := by
  unfold repair JD03.side JD03.column
  rw [lost_eq,Nat.testBit_or,Bool.or_eq_true,JRSeven.belongs x i hx]
  by_cases h : x = 81
  · subst x
    by_cases bi : i ∈ B
    · simp [bi,(mem_filter.mp bi).2]
    have no : ¬JD03.missing.testBit i = true := fun ha => bi (mem_filter.mpr ⟨hi,ha⟩)
    simp [bi,no]
  split <;> simp [h]

lemma read (w : ℕ → ℝ) {i : ℕ} (hi : i ∈ I) :
    (∑ x ∈ D, if x ∈ repair i then -w x else w x) = value w i :=
  sum_congr rfl fun _ hx => if_congr (repaired hi hx) rfl rfl

end
end RepairDual
