import Conjectures.TriangleLogSaving.Jg13.Common

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K
open Finset
namespace KBScene
lemma inside {i : ℕ} (hi : i ∈ I) : r i ⊆ D := rowOK i hi

noncomputable def score (w : ℕ → ℝ) (i : ℕ) :=
  (∑ x ∈ D, w x) - 2 * ∑ x ∈ r i, w x

noncomputable section
open scoped Classical
def live (m : ℕ → ℝ) := D.filter fun x => 0 < m x
def diff (d : ℕ → ℝ) := D.filter fun x => d x ≠ 0
def Half (m : ℕ → ℝ) (B : Finset ℕ) := 2 * ∑ x ∈ B, m x = ∑ x ∈ D, m x

structure Scene (e : ℕ) (m d : ℕ → ℝ) : Prop where
  nn : ∀ x ∈ D, 0 ≤ m x
  incl : diff d ⊆ live m
  size : 3 ≤ (live m).card
  bal : ∀ i ∈ I, i ≠ e → score d i ≠ 0 → Half m (r i)

lemma pos_in (m) : live m ⊆ D := filter_subset _ _
lemma supp_in (d) : diff d ⊆ D := filter_subset _ _

variable {e : ℕ} {m d : ℕ → ℝ}

lemma vanish (h : Scene e m d) {A B : Finset ℕ} (ab : A ⊆ B) (hb : B ⊆ D)
    (eq : ∑ x ∈ A, m x = ∑ x ∈ B, m x) {z : ℕ} (hz : z ∈ live m)
    (bz : z ∈ B) : z ∈ A := by
  by_contra out
  have hh := sum_sdiff_eq_sub (f := m) ab
  rw [eq, sub_self] at hh
  have h0 := (sum_eq_zero_iff_of_nonneg (fun x hx => h.nn x (hb (mem_sdiff.mp hx).1))).mp hh
  exact (mem_filter.mp hz).2.ne' (h0 z (mem_sdiff.mpr ⟨bz, out⟩))

lemma full (h : Scene e m d) {A B : Finset ℕ} (ha : A ⊆ D) (hb : B ⊆ D)
    (u : Half m A) (v : Half m B) (hd : Disjoint A B) : live m ⊆ A ∪ B := by
  intro x hx
  apply vanish h (union_subset ha hb) Subset.rfl _ hx (pos_in _ hx)
  rw [sum_union hd]
  unfold Half at u v
  linarith

lemma bind (h : Scene e m d) {i j : ℕ} (hiI : i ∈ I) (hjI : j ∈ I)
    (hi : Half m (r i)) (hj : Half m (r j)) {x} (hx : x ∈ live m) :
    fits x (r i) (r j) := by
  refine ⟨fun hd => full h (inside hiI) (inside hjI) hi hj hd hx, ?_⟩
  intro hs
  apply or_iff_not_imp_left.mpr
  intro hxj
  apply vanish h hs (inside hjI) _ hx (not_not.mp hxj)
  unfold Half at hi hj
  linarith

set_option maxRecDepth 4096 in
lemma mass_pos (h : Scene e m d) : 0 < ∑ x ∈ D, m x := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (live m).card by have := h.size; omega)
  exact sum_pos' (s := D) (f := m) h.nn ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

lemma restrict_sum {B C : Finset ℕ} (hb : B ⊆ D) (hc : diff d ⊆ C) :
    ∑ x ∈ B ∩ C, d x = ∑ x ∈ B, d x :=
  sum_subset inter_subset_left fun _ hx hout => by_contra fun hn =>
    hout (mem_inter.mpr ⟨hx, hc (mem_filter.mpr ⟨hb hx, hn⟩)⟩)

lemma one_nonzero {B : Finset ℕ} (hb : B ⊆ D) (hc : (B ∩ diff d).card = 1) :
    ∑ x ∈ B, d x ≠ 0 := by
  obtain ⟨x, hx⟩ := card_eq_one.mp hc
  have h : x ∈ diff d := (mem_inter.mp (show x ∈ B ∩ diff d by rw [hx]; simp)).2
  rw [← restrict_sum hb (Subset.rfl : diff d ⊆ diff d), hx, sum_singleton]
  exact (mem_filter.mp h).2

lemma iso_bal (h : Scene e m d) (hz : (∑ x ∈ D, d x) = 0) {i} (hi : i ∈ I)
    (ie : i ≠ e) (hc : (r i ∩ diff d).card = 1) : Half m (r i) := by
  apply h.bal i hi ie
  have hn := one_nonzero (inside hi) hc
  simp [score, hz, hn]

def light (m d : ℕ → ℝ) := (diff d).filter fun x => ¬ Half m {x}

lemma bright_unique (h : Scene e m d) {x y} (hx : x ∈ diff d) (hy : y ∈ diff d)
    (u : Half m {x}) (v : Half m {y}) : x = y := by
  by_contra ne
  have hx' : ({x} : Finset ℕ) ⊆ D := singleton_subset_iff.mpr (supp_in d hx)
  have hy' : ({y} : Finset ℕ) ⊆ D := singleton_subset_iff.mpr (supp_in d hy)
  have hc := h.size.trans (card_le_card (full h hx' hy' u v (by simpa using ne)))
  simp [card_pair ne] at hc

lemma light_size (h : Scene e m d) (hd : 3 ≤ (diff d).card) :
    1 < (light m d).card := by
  have hsub : light m d ⊆ diff d := filter_subset _ _
  have one : (diff d \ light m d).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    obtain ⟨hy, hm⟩ := mem_sdiff.mp hy
    exact bright_unique h hx hy (by_contra fun e => hn (mem_filter.mpr ⟨hx, e⟩))
      (by_contra fun e => hm (mem_filter.mpr ⟨hy, e⟩))
  have := card_sdiff_add_card_eq_card hsub
  omega

lemma expose_light (h : Scene e m d) (hz : (∑ x ∈ D, d x) = 0)
    {B : Finset ℕ} (hs : live m ⊆ B) (x) (hx : x ∈ light m d)
    (i) (hi : i ∈ I) (ie : i ≠ e) : r i ∩ B ≠ {x} := by
  intro he
  obtain ⟨hx, hl⟩ := mem_filter.mp hx
  have hr : x ∈ r i := (mem_inter.mp (show x ∈ r i ∩ B by rw [he]; simp)).1
  have hh : r i ∩ diff d = {x} := by
    apply Subset.antisymm
    · rw [← he]
      exact inter_subset_inter Subset.rfl (h.incl.trans hs)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hr, hx⟩)
  have bal := iso_bal h hz hi ie (by rw [hh, card_singleton])
  have hsum : ∑ y ∈ r i ∩ B, m y = ∑ y ∈ r i, m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (inside hi hy))
    exact hout (mem_inter.mpr ⟨hy, hs (mem_filter.mpr ⟨inside hi hy, hpos⟩)⟩)
  unfold Half at bal
  rw [← hsum, he] at bal
  exact hl bal

lemma no_bright (h : Scene e m d) (hz : (∑ x ∈ D, d x) = 0) (hc : 1 < (light m d).card)
    {i} (hi : i ∈ I) (ie : i ≠ e) (one : (r i ∩ light m d).card = 1)
    {y} (hy : y ∈ diff d) (hy' : Half m {y}) (out : y ∉ r i) : False := by
  have eq : r i ∩ diff d = r i ∩ light m d := by
    refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (filter_subset ..))
    intro z hz
    obtain ⟨hr, hd⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hr, mem_filter.mpr ⟨hd, fun u => out ((bright_unique h hd hy u hy') ▸ hr)⟩⟩
  have hh := iso_bal h hz hi ie (by rw [eq, one])
  have sub := full h (inside hi) (singleton_subset_iff.mpr (supp_in d hy)) hh hy' (by simpa using out)
  have inc : light m d ⊆ r i := by
    intro z hz
    obtain ⟨hd, hn⟩ := mem_filter.mp hz
    rcases mem_union.mp (sub (h.incl hd)) with hr | hr
    · exact hr
    · rw [mem_singleton.mp hr] at hn
      exact (hn hy').elim
  rw [inter_eq_right.mpr inc] at one
  omega

lemma restrict_bal (h : Scene e m d) {B : Finset ℕ} (hs : live m ⊆ B)
    {i} (hi : i ∈ I) (hbal : Half m (r i)) : Half m (r i ∩ B) := by
  have eq : ∑ y ∈ r i ∩ B, m y = ∑ y ∈ r i, m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (inside hi hy))
    exact hout (mem_inter.mpr ⟨hy, hs (mem_filter.mpr ⟨inside hi hy, hpos⟩)⟩)
  rw [Half, eq]; exact hbal

lemma readout (w : ℕ → ℝ) {i : ℕ} (hi : i ∈ I) :
    sc w (r i) = score w i := by
  unfold sc
  have e (x : ℕ) : (if x ∈ r i then -w x else w x) =
      w x - 2 * (if x ∈ r i then w x else 0) := by split <;> ring
  simp_rw [e]
  rw [sum_sub_distrib, ← mul_sum, sum_ite_mem, inter_eq_right.mpr (inside hi)]
  rfl

lemma make_scene {w v : ℕ → ℝ}
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x)
    (hc : 3 ≤ (live w).card)
    (he : ∀ i ∈ I, i ≠ e → score w i ^ 2 = score v i ^ 2) :
    Scene e (w + v) (w - v) := by
  constructor
  · exact fun x hx => add_nonneg (hw _ hx) (hv _ hx)
  · intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx, ?_⟩
    change 0 < w x + v x
    change w x - v x ≠ 0 at hd
    rcases hd.lt_or_gt with a | a <;> linarith [hw x hx, hv x hx]
  · apply hc.trans
    apply card_le_card
    intro x hx
    obtain ⟨hx, hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, add_pos_of_pos_of_nonneg hp (hv _ hx)⟩
  · intro i hi ie hn
    have eq := sq_eq_sq_iff_eq_or_eq_neg.mp (he i hi ie)
    simp only [score, Half, Pi.sub_apply, Pi.add_apply, sum_add_distrib, sum_sub_distrib] at eq hn ⊢
    rcases eq with eq | eq
    · exact (hn (by linarith only [eq])).elim
    · linarith only [eq]

lemma many (h : Scene e m d) (pairs : pairOK) (hz : (∑ x ∈ D, d x) = 0)
    (ex : (diff d).Nonempty) : 3 ≤ (diff d).card := by
  have lo := card_pos.mpr ex
  have neq : (diff d).card ≠ 1 := by
    intro one
    exact one_nonzero (Subset.rfl : D ⊆ D)
      (by rw [inter_eq_right.mpr (supp_in d), one]) hz
  by_contra lt
  obtain ⟨x, y, hn, hxy⟩ := card_eq_two.mp (show (diff d).card = 2 by omega)
  have hx : x ∈ D := supp_in d (by simp [hxy])
  have hy : y ∈ D := supp_in d (by simp [hxy])
  have sub : live m ⊆ {x, y} := by
    apply pairs e x hx y hy hn (live m) (pos_in m)
    intro z hz' i hi ie hic j hj je hjc
    have u := iso_bal h hz hi ie (by rwa [hxy])
    have v := iso_bal h hz hj je (by rwa [hxy])
    refine ⟨bind h hi hj u v hz', ?_⟩
    have u' := restrict_bal h (Subset.rfl : live m ⊆ live m) hi u
    have v' := restrict_bal h (Subset.rfl : live m ⊆ live m) hj v
    have a : r i ∩ live m ⊆ D := inter_subset_left.trans (inside hi)
    have b : r j ∩ live m ⊆ D := inter_subset_left.trans (inside hj)
    refine ⟨fun hd => full h a b u' v' hd hz', ?_⟩
    intro hs
    apply or_iff_not_imp_left.mpr
    intro hxj
    apply vanish h hs b _ hz' (not_not.mp hxj)
    unfold Half at u' v'
    linarith only [u', v']
  have bad := h.size.trans (card_le_card sub)
  rw [card_pair hn] at bad
  omega

set_option maxRecDepth 4096 in
lemma total_zero (h : Scene e m d) {U : Finset ℕ} (hs : live m ⊆ U)
    (vac : ∃ k ∈ I, k ≠ e ∧ Disjoint (r k) U) : (∑ x ∈ D, d x) = 0 := by
  obtain ⟨k, hk, ke, hd⟩ := vac
  have dz : ∑ x ∈ r k, d x = 0 := by
    refine sum_eq_zero (fun x hx => by_contra fun hn => ?_)
    exact disjoint_left.mp hd hx (hs (h.incl (mem_filter.mpr ⟨inside hk hx, hn⟩)))
  have mz : ∑ x ∈ r k, m x = 0 := by
    refine sum_eq_zero (fun x hx => le_antisymm (le_of_not_gt fun hn => ?_) (h.nn x (inside hk hx)))
    exact disjoint_left.mp hd hx (hs (mem_filter.mpr ⟨inside hk hx, hn⟩))
  by_contra hn
  have hh := h.bal k hk ke (by simpa [score, dz] using hn)
  rw [Half, mz, mul_zero] at hh
  exact (mass_pos h).ne hh

lemma recover_bucket (h : Scene e m d) (pairs : pairOK) (sweep : sweepOK)
    {p q : ℕ} (hp : p ∈ parents) (hq : q ∈ parents)
    (vac : ∃ k ∈ I, k ≠ e ∧ Disjoint (r k) (r p ∪ r q))
    (hs : live m ⊆ r p ∪ r q) : ∀ x ∈ D, d x = 0 := by
  intro x hx
  by_contra hn
  have hz := total_zero h hs vac
  have hc := many h pairs hz ⟨x, mem_filter.mpr ⟨hx, hn⟩⟩
  have ha := light_size h hc
  have sub := h.incl.trans hs
  obtain ⟨i, hi, ie, j, hj, je, oi, oj, ds⟩ :=
    sweep p hp q hq (light m d) ((filter_subset ..).trans sub) ha e (expose_light h hz hs)
  have hd : diff d = light m d := by
    refine Subset.antisymm ?_ (filter_subset ..)
    intro y hy
    refine mem_filter.mpr ⟨hy, fun u => ?_⟩
    by_cases iy : y ∈ r i
    · apply no_bright h hz ha hj je oj hy u
      exact fun jy => disjoint_left.mp ds (mem_inter.mpr ⟨iy, sub hy⟩) (mem_inter.mpr ⟨jy, sub hy⟩)
    exact no_bright h hz ha hi ie oi hy u iy
  rw [← hd] at oi oj
  have hh := full h (inter_subset_left.trans (inside hi)) (inter_subset_left.trans (inside hj))
    (restrict_bal h hs hi (iso_bal h hz hi ie oi)) (restrict_bal h hs hj (iso_bal h hz hj je oj)) ds
  have le : diff d ⊆ (r i ∩ diff d) ∪ (r j ∩ diff d) := by
    intro z hz'
    rcases mem_union.mp (hh (h.incl hz')) with hi' | hj'
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hi').1, hz'⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hj').1, hz'⟩)
  have le' := (hc.trans (card_le_card le)).trans (card_union_le _ _)
  omega

end

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma ownerOK : ∀ i ∈ I, owner i ∈ parents ∧ r i ⊆ r (owner i) := by decide +kernel

lemma parentOK : ∀ i ∈ I, ∃ p ∈ parents, r i ⊆ r p :=
  fun i hi => ⟨owner i, ownerOK i hi⟩

def spAPack : ℕ := 0xd0d12120d0d12130d0d0d12140d0d0d0d1a1a1a0d1e1a1a1c170d0d12120d0d12130d0d0d12140d0d0d0d1a1a1a0d201a1a20171212000e12120e0e0a0a0a000a0a0a0e0a00000000000000000e12120e0e12120e0e0e0e0e12140e0e0e0e1a1a1a0e1e1a1a1c0e0d0d12120d0d12130d0d0d12140d0d0d0d1a1a1a0d1f1a1a1c170d0d12120d0d12130d0d0d12150d0d0d0d1a1a1a0d1e1a1a1c1712120e0e12120e0e0e0e0e12140e0e0e0e1a1a1a0e1e1a1a1c0e13130e0e13130e0e0e0e0e13140e0e0e0e1b1b1b0e1e1b1b1d0e0d0d0a0e0d0d0e0e04040909090404090a040404090b040404040d0d0a0e0d0d0e0e04040909090404090a040404090b040404040d0d0a0e0d0d0e0e090905050509090505050505090b05050505121200121212121309090500050909050500000000000000000514140a1414151414090905050509090505050505090b050505050d0d0a0e0d0d0e0e04040909090404090a040404090b040404040d0d0a0e0d0d0e0e04040909090404090a040404090c040404040d0d0e0e0d0d0e0e090905050509090505050505090b050505050d0d0a0e0d0d0e0e0a0a0505050a0a05050505050a0b050505051a1a001a1a1a1a1b0404050005040405050000000000000000011a1a001a1a1a1a1b0404050005040405050000000000000000011a1a001a1a1a1a1b0404050005040405050000000000000000010d0d000e0d0d0e0e09090900090909090a0000000000000000011e20001e1f1e1e1e0b0b0b000b0b0c0b0b0000000000000000011a1a001a1a1a1a1b0404050005040405050000000000000000011a1a001a1a1a1a1b0404050005040405050000000000000000011c20001c1c1c1c1d04040500050404050500000000000000000217170e0e17170e0e040405050504040505010101010101010201
def spBPack : ℕ := 0x12121313121214141a1a1a13151a1a171a1b1b1b1a1f1b1b1d1a12121313121214141a1a1a13151a1a171a1b1b1b1a211b1b211a13130a12131312130e0e0e0a140e0e1c0e1c1c1c0a1e1c1e1c1c13131212131312131a1a1a13151a1a171a1b1b1b1a1f1b1b1d1712121313121214141a1a1a13181a1a171a1b1b1b1a201b1b1d1a12121313121215151a1a1a13181a1a171a1b1b1b1a1f1b1b1d1a14141212141512141a1a1a16151a1a171a1b1b1b1a1f1b1b1d1714141313141514131b1b1b16151b1b171d1d1d1d1b1f1d1e20171a1a0e1a1a1a1a1b09090a0a0a09090b0b1a1a1a0a0c1a1a1c0e1a1a0e1a1a1a1a1b09090a0a0a09090b0b1a1a1a0a0c1a1a1c0e1a1a0e1a1a1a1a1b0a0a0909090a0a090a1a1a1a0a0c1a1a200e13130a13131316160a0a0905090a0a090a050505090b0505051715151415181815150a0a0909090a0a090a1c1c1c0a0c1c1e1c1c1a1a0e1a1a1a1a1b09090a0a0a09090b0b1a1a1a0a101a1a1c0e1a1a0e1a1a1a1a1b09090a0a0a09090c0c1a1a1a0a101a1a1c0e17171c17171717170b0b0909090b0c090b1a1a1a0d0c1a1a1c0e1a1a0e1a1a1a1a1d0b0b0a0a0a0b0c0b0a1a1a1a0d0c1a1a1c0e1b1b1c1b1b1b1b1d1a1a1a051c1a1a1a1a0101010101010102021b1b1c1b1b1b1b1d1a1a1a051c1a1a1a1a0101010101010102021b1b1c1b1b1b1b1d1a1a1a051c1a1a1a1a0101010101010102021a1a0a1a1a1a1a1b0a0a0a090a0a0a0d0d0101010101010102021f211e1f201f1f1f0c0c0c0b0c10100c0c0101010101010102021b1b1c1b1b1b1b1d1a1a1a051c1a1a1a1a0101010101010102021b1b1e1b1b1b1b1e1a1a1a051e1a1a1a1a0101010101010103031d211c1d1d1d1d201c1c20051c1c1c1c1c0202020202020302031a1a1c171a1a17170e0e0e171c0e0e0e0e020202020202030302
def spAAt (p q : ℕ) : ℕ := (spAPack >>> (8 * (p * nP + q))) % 256
def spBAt (p q : ℕ) : ℕ := (spBPack >>> (8 * (p * nP + q))) % 256

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma sparesOK : ∀ p ∈ parents, ∀ q ∈ parents,
    let a := spAAt p q
    let b := spBAt p q
    a ∈ I ∧ b ∈ I ∧ a ≠ b ∧
    Disjoint (r a) (r p) ∧ Disjoint (r a) (r q) ∧
    Disjoint (r b) (r p) ∧ Disjoint (r b) (r q) := by decide +kernel

lemma vacOK (e p q : ℕ) (hp : p ∈ parents) (hq : q ∈ parents) :
    ∃ i ∈ I, i ≠ e ∧ Disjoint (r i) (r p ∪ r q) := by
  obtain ⟨haI, hbI, hab, hap, haq, hbp, hbq⟩ := sparesOK p hp q hq
  by_cases h : spAAt p q = e
  · exact ⟨_, hbI, fun hb => hab (h.trans hb.symm), disjoint_union_right.mpr ⟨hbp, hbq⟩⟩
  · exact ⟨_, haI, h, disjoint_union_right.mpr ⟨hap, haq⟩⟩
end KBScene

open KBScene in
lemma restrictActive (e : ℕ) (w v : ℕ → ℝ) (hw : Good w) (hv : Good v)
    (hg : ∀ i ∈ I, i ≠ e → sc w (r i) ^ 2 = sc v (r i) ^ 2)
    (hn : ¬ ∀ x ∈ D, w x = v x) (pair : pairOK) (sweep : sweepOK) :
    ∀ i ∈ I, i ≠ e → sc (w - v) (r i) ≠ 0 →
    ∀ j ∈ I, j ≠ e → sc (w - v) (r j) ≠ 0 →
    ¬ Disjoint (r i) (r j) ∧ (r i ⊆ r j → sc (w - v) (r i) = sc (w - v) (r j) ∧
      ∀ x ∈ r j, x ∉ r i → (w - v) x = 0) := by
  have h : Scene e (w + v) (w - v) := make_scene hw.1 hv.1 hw.2 (by
    intro k hk ke
    rw [← readout w hk, ← readout v hk]
    exact hg k hk ke)
  intro i hi ie si j hj je sj
  rw [readout (w - v) hi] at si ⊢
  rw [readout (w - v) hj] at sj ⊢
  have left := h.bal i hi ie si
  have right := h.bal j hj je sj
  constructor
  · intro hd
    have hsub := full h (inside hi) (inside hj) left right hd
    obtain ⟨p, hp, hu⟩ := parentOK i hi
    obtain ⟨q, hq, ht⟩ := parentOK j hj
    have hz := recover_bucket h pair sweep hp hq (vacOK e p q hp hq)
      (hsub.trans (union_subset_union hu ht))
    exact hn fun x hx => sub_eq_zero.mp (hz x hx)
  intro hs
  have zero (x : ℕ) (hx : x ∈ r j) (out : x ∉ r i) : (w - v) x = 0 := by
    by_contra nz
    have liveX := h.incl (mem_filter.mpr ⟨inside hj hx, nz⟩)
    exact out (vanish h hs (inside hj) (by
      unfold Half at left right
      linarith only [left, right]) liveX hx)
  have se : ∑ x ∈ r i, (w - v) x = ∑ x ∈ r j, (w - v) x := sum_subset hs zero
  exact ⟨by unfold score; rw [se], zero⟩
end JG13K
