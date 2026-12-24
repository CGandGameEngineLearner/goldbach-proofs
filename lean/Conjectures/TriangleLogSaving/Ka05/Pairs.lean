import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Common

namespace RepairFamily
open Finset Extra
open JRSeven (D)

variable {q i j k t r x : ℕ}

/- Pair certificates. The old frame already recovers when both
original scores vanish. Thus a two-point difference at zero total
only needs testing at six possible starting points per configuration.
Each byte chooses a coloring so that one tested class survives. Zero
chooses direct deletion. A second restriction resolves the final tie.
The support bound extends JD05.Pair and KB03.Support. -/

def eligible (q x y i : ℕ) : Bool :=
  decide (i < 176) && ((code q i &&& mask [x,y] == 2^x) || (code q i &&& mask [x,y] == 2^y))
def candidates (q x y : ℕ) := (28 :: q :: (cols x ++ cols y)).filter (eligible q x y)

def window (q : ℕ) (V : List ℕ) :=
  meet V fun i => meet V fun j => bound (code q i) (code q j)

def closeTest (q a : ℕ) (V : List ℕ) :=
  let b := window q V
  (b == a) || (V.any fun i => V.any fun j =>
    ((code q i &&& code q j &&& b) == 0) && (((code q i ||| code q j) &&& b) == a))

def pairAt (q x y t : ℕ) : Bool :=
  let v := candidates q x y
  let check := closeTest q (mask [x,y])
  if t = 0 then
    (176 :: v).all fun e => check (v.filter (· != e))
  else
    check (v.filter (color t)) && check (v.filter fun z => !color t z)

def start (q : ℕ) := Extra.rows 28 ++ Extra.rows q
def testDyed (q : ℕ) (hints : ℕ → ℕ) :=
  (start q).all fun x => (List.range 171).all fun y =>
    (x == y) || pairAt q x y ((hints x >>> (8*y)) % 256)
def PairGood (q : ℕ) := ∃ hints, testDyed q hints = true

variable {y z e : ℕ}
lemma only_one (h : eligible q x y i = true) : i ∈ I ∧ (panel q i ∩ {x,y}).card = 1 := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at h
  have hi : i ∈ I := mem_range.mpr h.1
  have aux {k : ℕ} (he : code q i &&& mask [x,y] = 2^k) :
      panel q i ∩ {x,y} = {k} := by
    ext p
    have u := congrArg (fun a : ℕ => a.testBit p = true) he
    simp only [Nat.testBit_and,Bool.and_eq_true,parts hi,mark,Nat.testBit_two_pow,
      decide_eq_true_eq,List.mem_cons,eq_comm (a:=k)] at u
    simpa using Iff.of_eq u
  exact ⟨hi,h.2.elim (fun b => by rw [aux b,card_singleton]) (fun b => by rw [aux b,card_singleton])⟩

lemma pair_set (good : PairGood q) (hx : x ∈ start q) (hy : y ∈ D)
    (ne : x ≠ y) (e : ℕ) :
    ∃ V, (∀ i ∈ V,i ∈ I ∧ i ≠ e ∧ (panel q i ∩ {x,y}).card = 1) ∧
      closeTest q (mask [x,y]) V = true := by
  obtain ⟨hints,ok⟩ := good
  let t := (hints x >>> (8*y)) % 256
  let v := candidates q x y
  have pass : pairAt q x y t = true := by
    have a := List.all_eq_true.mp ok x hx
    simpa only [beq_iff_eq,ne,decide_false,Bool.false_or,Bool.or_eq_true,false_or] using
      List.all_eq_true.mp a y (List.mem_range.mpr (mem_range.mp hy))
  have build (V : List ℕ) (sub : ∀ i ∈ V, i ∈ v ∧ i ≠ e) :
      ∀ i ∈ V, i ∈ I ∧ i ≠ e ∧ (panel q i ∩ {x,y}).card = 1 := by
    intro i hi
    obtain ⟨u,w⟩ := sub i hi
    obtain ⟨a,b⟩ := only_one (List.mem_filter.mp u).2
    exact ⟨a,w,b⟩
  dsimp only [pairAt] at pass
  split at pass
  · let f := if e ∈ v then e else 176
    have fe : f ∈ 176 :: v := by unfold f; split <;> simp_all only [List.mem_cons,true_or,or_true]
    refine ⟨v.filter (· != f),build _ ?_,List.all_eq_true.mp pass f fe⟩
    intro i hi
    obtain ⟨hi,u⟩ := List.mem_filter.mp hi
    exact ⟨hi,fun eq => by subst i; simp [f,hi] at u⟩
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp pass
  by_cases g : color t e = true
  · refine ⟨_,build _ ?_,b⟩
    intro i hi
    obtain ⟨hi,u⟩ := List.mem_filter.mp hi
    exact ⟨hi,fun eq => by subst i; simp [g] at u⟩
  refine ⟨_,build _ ?_,a⟩
  intro i hi
  obtain ⟨hi,u⟩ := List.mem_filter.mp hi
  exact ⟨hi,fun eq => by subst i; exact g u⟩

lemma bound_step {z i j : ℕ} (hz : z ∈ D) (hi : i ∈ I) (hj : j ∈ I)
    (h : fits z (panel q i) (panel q j)) :
    (bound (code q i) (code q j)).testBit z = true := by
  unfold bound
  have hw := world_ok hz
  split
  · next he =>
    have hd : Disjoint (panel q i) (panel q j) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      have e : (code q i &&& code q j).testBit x = true := by
        rw [Nat.testBit_and,Bool.and_eq_true,parts hi,parts hj]; exact ⟨hx,hy⟩
      simp [he] at e
    rw [Nat.testBit_or,Bool.or_eq_true,parts hi,parts hj]
    exact mem_union.mp (h.1 hd)
  split
  · next he =>
    have hs : panel q i ⊆ panel q j := by
      intro x hx
      have hx' : (code q i &&& code q j).testBit x = true := by rw [he,parts hi]; exact hx
      rw [Nat.testBit_and,Bool.and_eq_true,parts hi,parts hj] at hx'
      exact hx'.2
    rcases h.2 hs with h'|h'
    · have hf := Bool.eq_false_iff.mpr (mt (parts hj z).mp h')
      simp [Nat.testBit_or,Nat.testBit_xor,hw,hf]
    · simp [Nat.testBit_or,(parts hi z).mpr h']
  exact hw

noncomputable section
variable {m d : ℕ → ℝ}
open scoped Classical
lemma compatible (h : Readings q e m d) {U V : Finset ℕ}
    (hu : U ⊆ D) (hv : V ⊆ D) (u : Half m U) (v : Half m V)
    (hz : z ∈ live m) : fits z U V := by
  refine ⟨fun ds => full h.mass hu hv u v ds hz,?_⟩
  intro hs
  apply or_iff_not_imp_left.mpr
  intro hn
  apply vanish h.mass hs hv _ hz (not_not.mp hn)
  unfold Half at u v
  linarith

lemma cut_down (h : Readings q e m d) {U} (sub : U ⊆ D) (b : Half m U) :
    Half m (U ∩ live m) := by
  have eq : ∑ x ∈ U ∩ live m,m x = ∑ x ∈ U,m x := by
    refine sum_subset inter_subset_left fun x hx out =>
      le_antisymm (le_of_not_gt fun t => ?_) (h.mass.nn x (sub hx))
    exact out (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨sub hx,t⟩⟩)
  rwa [Half,eq]

lemma close_window (h : Readings q e m d) {V : List ℕ}
    (ok : closeTest q (mask [x,y]) V = true)
    (sub : ∀ i ∈ V, i ∈ I) (hf : ∀ i ∈ V, Half m (panel q i)) : live m ⊆ ({x,y} : Finset ℕ) := by
  have known {z} (hz : z ∈ live m) : (window q V).testBit z = true := by
    have hz' := pos_in m hz
    exact meet_ok hz' fun i hi => meet_ok hz' fun j hj =>
      bound_step hz' (sub i hi) (sub j hj)
        (compatible h (insideD h.plan (sub _ hi)) (insideD h.plan (sub _ hj)) (hf i hi) (hf j hj) hz)
  intro z hz
  suffices (mask [x,y]).testBit z = true by simpa [mark] using this
  rcases Bool.or_eq_true_iff.mp ok with eq|eq
  · rw [← beq_iff_eq.mp eq];exact known hz
  obtain ⟨i,hi,hit⟩ := List.any_eq_true.mp eq
  obtain ⟨j,hj,r⟩ := List.any_eq_true.mp hit
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp r
  have ds : Disjoint (panel q i ∩ live m) (panel q j ∩ live m) := by
    refine disjoint_left.mpr fun w u v => ?_
    have t : (code q i &&& code q j &&& window q V).testBit w = true := by
      rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,
        parts (sub i hi),parts (sub j hj)]
      exact ⟨⟨(mem_inter.mp u).1,(mem_inter.mp v).1⟩, known (mem_inter.mp u).2⟩
    simp [beq_iff_eq.mp a] at t
  have si := insideD h.plan (sub i hi)
  have sj := insideD h.plan (sub j hj)
  have liveIn := full h.mass (inter_subset_left.trans si) (inter_subset_left.trans sj)
    (cut_down h si (hf i hi)) (cut_down h sj (hf j hj)) ds hz
  rw [← beq_iff_eq.mp b,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,
    parts (sub i hi),parts (sub j hj)]
  exact ⟨mem_union.mp ((union_subset_union inter_subset_left inter_subset_left) liveIn),known hz⟩

lemma pair_bound (h : Readings q e m d) (pass : PairGood q) (hz : (∑ x ∈ D, d x) = 0)
    (hx : x ∈ start q) (ax : x ∈ diff d) : 3 ≤ (diff d).card := by
  have lo : 0 < (diff d).card := card_pos.mpr ⟨x,ax⟩
  have ne : (diff d).card ≠ 1 := fun u =>
    one_nonzero (Subset.rfl : D ⊆ D) (by rw [inter_eq_right.mpr (supp_in d),u]) hz
  by_contra small
  have er : ((diff d).erase x).card = 1 := by rw [card_erase_of_mem ax]; omega
  obtain ⟨y,hy⟩ := card_eq_one.mp er
  obtain ⟨n,ay⟩ := mem_erase.mp (show y ∈ (diff d).erase x by rw [hy];simp)
  have eq : diff d = {x,y} := by rw [← hy,insert_erase ax]
  obtain ⟨V,act,limit⟩ := pair_set pass hx (supp_in d ay) (Ne.symm n) e
  have halves (i) (hi : i ∈ V) : Half m (panel q i) := by
    obtain ⟨a,b,c⟩ := act i hi
    have nz := one_nonzero (d:=d) (insideD h.plan a) (by rwa [eq])
    exact h.half i (mem_filter.mpr ⟨mem_erase.mpr ⟨b,a⟩,by simp [measure,hz,nz]⟩)
  have le := close_window h limit (fun i hi => (act i hi).1) halves
  have size := h.mass.size.trans (card_le_card le)
  rw [card_pair (Ne.symm n)] at size
  omega

lemma saved (h : Readings q e m d) (hz : (∑ x ∈ D, d x) = 0)
    (quiet : ∀ x ∈ start q, x ∉ diff d) : ∀ x ∈ D,d x = 0 := by
  apply Extra.recover Extra.collision h.erased (m:=m)
  refine ⟨h.mass.nn,h.support,h.mass.size,?_⟩
  intro i hi
  obtain ⟨hi,nz⟩ := mem_filter.mp hi
  obtain ⟨he,hi⟩ := mem_erase.mp hi
  have miss : ¬ (i = 28 ∨ i = q) := by
    intro eq
    have z : ∑ x ∈ R i, d x = 0 := by
      refine sum_eq_zero fun x hx => ?_
      have hdx := inside i hx
      rw [← tab hi,List.mem_toFinset] at hx
      apply by_contra
      intro hn
      apply quiet x _ (mem_filter.mpr ⟨hdx,hn⟩)
      rw [start,List.mem_append]
      rcases eq with rfl|rfl
      · exact Or.inl hx
      exact Or.inr hx
    exact nz (by rw [score,hz,z];ring)
  obtain ⟨a,b⟩ := not_or.mp miss
  have u := rest hi a b
  rw [← u]
  exact h.half i (mem_filter.mpr ⟨mem_erase.mpr ⟨he,hi⟩,by rwa [measure,u]⟩)

theorem recover_panel (good : Safe) (pass : PairGood q) (passed : Passed q)
    (bound : Sound q) (ok : solid q) (h : Readings q e m d) : ∀ x ∈ D,d x = 0 := by
  by_cases cl : ∀ i ∈ moving q e d, ∀ j ∈ moving q e d, link q i j
  · exact overlap passed bound ok h cl
  push Not at cl
  obtain ⟨i,hi,j,hj,ds⟩ := cl
  have ci := (mv hi).1
  have cj := (mv hj).1
  obtain ⟨s,sub,hr,test⟩ := chamber good h.plan ci cj
  have hs := (full h.mass (insideD h.plan ci) (insideD h.plan cj) (h.half i hi) (h.half j hj)
    (not_not.mp ds)).trans sub
  have hz := zero_sum h hr hs
  by_cases quiet : ∀ x ∈ start q, x ∉ diff d
  · exact saved h hz quiet
  push Not at quiet
  obtain ⟨x,hx,ax⟩ := quiet
  have large := pair_bound h pass hz hx ax
  have lightIn : light m d ⊆ s.toFinset := (filter_subset ..).trans (h.support.trans hs)
  exact (no_clash h hz hs large
    (check_ok test lightIn (two_dim h large) e (exposed_out h hz hs))).elim

end

end RepairFamily
