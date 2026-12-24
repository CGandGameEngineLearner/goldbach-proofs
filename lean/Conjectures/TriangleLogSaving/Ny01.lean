import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

namespace NY
open Finset
def D := range 171
def P := range 28
def I (n : ℕ) := range n
def K (n : ℕ) := Ico 28 n
def kids (n : ℕ) (o : ℕ → ℕ) (p : ℕ) := (K n).filter fun i => o i = p
def gap (n : ℕ) (r : ℕ → Finset ℕ) (o : ℕ → ℕ) (p : ℕ) :=
  r p \ ((kids n o p).biUnion r)
def J (n : ℕ) (r : ℕ → Finset ℕ) (x : ℕ) := (K n).filter fun i => x ∈ r i
def T (n : ℕ) (r : ℕ → Finset ℕ) (o : ℕ → ℕ) (x : ℕ) :=
  P.filter fun p => (gap n r o p).card = 1 ∧ x ∉ r p
def S (n : ℕ) (r : ℕ → Finset ℕ) (o : ℕ → ℕ) (x : ℕ) :=
  (T n r o x).biUnion (gap n r o)
def E (n : ℕ) (r : ℕ → Finset ℕ) (o : ℕ → ℕ) (x : ℕ) :=
  (K n).filter fun i => x ∉ r i ∧ ¬ Disjoint (r i) (S n r o x)
def V (n : ℕ) (r : ℕ → Finset ℕ) (o : ℕ → ℕ) (x : ℕ) :=
  (E n r o x).biUnion r \ S n r o x
noncomputable def sc (U : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ i ∈ D, if i ∈ U then -w i else w i
def Good (w : ℕ → ℝ) :=
  (∀ i ∈ D, 0 ≤ w i) ∧ 3 ≤ (D.filter fun i => 0 < w i).card
structure Facts (n : ℕ) (r : ℕ → Finset ℕ) (o : ℕ → ℕ) : Prop where
  hn : 175 ≤ n ∧ n ≤ 179
  sub : ∀ i ∈ I n, r i ⊆ D
  count : ((I n).image r).card = n
  deg : ∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3
  four : ∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)
  size : ∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧
    1 ≤ (gap n r o p).card ∧ (gap n r o p).card ≤ 2
  kid : ∀ i ∈ K n, o i ∈ P ∧ r i ⊆ r (o i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7
  sib : ∀ i ∈ K n, ∀ j ∈ K n, i ≠ j → o i = o j → Disjoint (r i) (r j)
  leak : ∀ i ∈ K n, ¬ Disjoint (r i) (P.biUnion (gap n r o)) → (r i).card = 2
  robust : ∀ U ∈ (I n).image r, ∀ w v : ℕ → ℝ, Good w → Good v →
    (∀ A ∈ ((I n).image r).erase U, (sc A w)^2 = (sc A v)^2) → ∀ i ∈ D, w i = v i
  gaps : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap n r o p) (gap n r o q)
end NY

namespace NY
open Finset
variable {n : ℕ} {r : ℕ → Finset ℕ} {o : ℕ → ℕ} {x y z i j k p q : ℕ}

private theorem sep_inI (hi : i ∈ K n) : i ∈ I n :=
  mem_range.mpr (mem_Ico.mp hi).2

private theorem sep_owner_ne (h : Facts n r o) (hi : i ∈ K n) (hj : j ∈ K n)
    (hxi : x ∈ r i) (hxj : x ∈ r j) (hne : i ≠ j) : o i ≠ o j :=
  fun he => disjoint_left.mp (h.sib i hi j hj hne he) hxi hxj

private theorem sep_owner_eq (h : Facts n r o) (hi : i ∈ K n) (hj : j ∈ K n)
    (hxi : x ∈ r i) (hxj : x ∈ r j) (he : o i = o j) : i = j :=
  Classical.byContradiction fun hne => sep_owner_ne h hi hj hxi hxj hne he

private theorem sep_four (h : Facts n r o) {a b : ℕ}
    (ha : a ∈ P) (hb : b ∈ P) (hp : p ∈ P) (hq : q ∈ P)
    (hab : a ≠ b) (hap : a ≠ p) (hbp : b ≠ p)
    (haq : a ≠ q) (hbq : b ≠ q) (hpq : p ≠ q)
    (xa : x ∈ r a) (xb : x ∈ r b) (xp : x ∈ r p)
    (ya : y ∈ r a) (yb : y ∈ r b) (yq : y ∈ r q)
    (zp : z ∈ r p) (zq : z ∈ r q) : False := by
  let W : Finset ℕ := {a,b,p,q}
  have hw : W ∈ P.powersetCard 4 := by
    rw [mem_powersetCard]
    refine ⟨?_, by simp [W, hab, hap, hbp, haq, hbq, hpq]⟩
    intro u hu
    simp only [W, mem_insert, mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨u, hu, v, hv, _, hdis⟩ := h.four W hw
  simp only [W, mem_insert, mem_singleton] at hu hv
  have hcl : (x ∈ r u ∧ x ∈ r v) ∨ (y ∈ r u ∧ y ∈ r v) ∨ (z ∈ r u ∧ z ∈ r v) := by
    rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;>
      first | exact Or.inl ⟨by assumption, by assumption⟩
            | exact Or.inr (.inl ⟨by assumption, by assumption⟩)
            | exact Or.inr (.inr ⟨by assumption, by assumption⟩)
  rcases hcl with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> exact disjoint_left.mp hdis h₁ h₂

private noncomputable def sepW (x y z : ℕ) (a b : ℝ) (i : ℕ) : ℝ :=
  if i = x then a else if i = y then b else if i = z then 1 else 0

private theorem sep_good (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Good (sepW x y z a b) := by
  constructor
  · intro i _
    unfold sepW
    split_ifs <;> first | exact ha.le | exact hb.le | exact zero_le_one | exact le_rfl
  · have he : ({x,y,z} : Finset ℕ).card = 3 := by simp [xy, xz, yz]
    rw [← he]
    apply card_le_card
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hx, by simp [sepW, ha]⟩
    · exact mem_filter.mpr ⟨hy, by simp [sepW, xy.symm, hb]⟩
    · exact mem_filter.mpr ⟨hz, by simp [sepW, xz.symm, yz.symm]⟩

private theorem sep_sum (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (U : Finset ℕ) (a b : ℝ) :
    sc U (sepW x y z a b) =
    (if x ∈ U then -a else a) + ((if y ∈ U then -b else b) + (if z ∈ U then -1 else 1)) := by
  have hs : ({x,y,z} : Finset ℕ) ⊆ D := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  unfold sc
  rw [← sum_subset hs]
  · simp [sepW, xy, xz, yz, xy.symm, xz.symm, yz.symm]
  · intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp [sepW, hi.1, hi.2.1, hi.2.2]

-- The weights (2,2,1) and (1,3,1) have equal squared scores unless
-- x lies on one side of the row and y,z both lie on the other.
private theorem sep_collision (h : Facts n r o) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (cover : ∀ t ∈ I n, x ∈ r t → y ∈ r t ∨ z ∈ r t)
    (avoid : ∀ t ∈ I n, y ∈ r t → z ∈ r t → x ∈ r t) : False := by
  have hzI : 0 ∈ I n := mem_range.mpr (by have := h.hn.1; omega)
  have heq := h.robust (r 0) (mem_image_of_mem r hzI)
    (sepW x y z 2 2) (sepW x y z 1 3)
    (sep_good hx hy hz xy xz yz (by positivity) (by positivity))
    (sep_good hx hy hz xy xz yz (by positivity) (by positivity))
  have hh : sepW x y z 2 2 x = sepW x y z 1 3 x := by
    refine heq ?_ x hx
    intro U hU
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_erase.mp hU).2
    rw [sep_sum hx hy hz xy xz yz, sep_sum hx hy hz xy xz yz]
    by_cases ax : x ∈ r t <;> by_cases ay : y ∈ r t <;> by_cases az : z ∈ r t
    all_goals first
      | exact False.elim (az ((cover t ht ax).resolve_left ay))
      | exact False.elim (ax (avoid t ht ay az))
      | simp only [ax, ay, az, ite_true, ite_false]; ring
  simp only [sepW, ite_true] at hh
  linarith

private theorem sep_parent (h : Facts n r o) {t : ℕ} (ht : t ∈ I n) :
    ∃ u ∈ P, r t ⊆ r u ∧ (t = u ∨ (t ∈ K n ∧ o t = u)) := by
  by_cases hp : t < 28
  · exact ⟨t, mem_range.mpr hp, Subset.rfl, .inl rfl⟩
  · have hk : t ∈ K n := mem_Ico.mpr ⟨le_of_not_gt hp, mem_range.mp ht⟩
    exact ⟨o t, (h.kid t hk).1, (h.kid t hk).2.1, .inr ⟨hk,rfl⟩⟩

private theorem sep_lift (h : Facts n r o) {t u : ℕ} (hi : i ∈ K n)
    (htu : t = u ∨ (t ∈ K n ∧ o t = u)) (ho : u = o i)
    (hxi : x ∈ r i) (hxt : x ∈ r t) : r i ⊆ r t := by
  rcases htu with rfl | ⟨ht,he⟩
  · rw [ho]
    exact (h.kid i hi).2.1
  · rw [sep_owner_eq h ht hi hxt hxi (he.trans ho)]

private theorem sep_third (h : Facts n r o) (hk : k ∈ K n) (xy : x ≠ y) :
    ∃ z ∈ r (o k), x ≠ z ∧ y ≠ z ∧ (y ∈ r k ∨ z ∈ r k) := by
  by_cases hy : y ∈ r k
  · have hlarge : ¬r (o k) ⊆ ({x,y} : Finset ℕ) := by
      intro hs
      have le := card_le_card hs
      have low := (h.size (o k) (h.kid k hk).1).1
      simp [xy] at le
      omega
    obtain ⟨z, hz, hz'⟩ := not_subset.mp hlarge
    simp only [mem_insert, mem_singleton, not_or] at hz'
    exact ⟨z, hz, Ne.symm hz'.1, Ne.symm hz'.2, .inl hy⟩
  · have hlarge : ¬r k ⊆ ({x} : Finset ℕ) := by
      intro hs
      have le := card_le_card hs
      have low := (h.kid k hk).2.2.1
      simp only [card_singleton] at le
      omega
    obtain ⟨z, hz, hz'⟩ := not_subset.mp hlarge
    exact ⟨z, (h.kid k hk).2.1 hz, Ne.symm (mt mem_singleton.mpr hz'),
      fun eq => hy (eq ▸ hz), .inr hz⟩

private theorem sep_impossible (h : Facts n r o) (hx : x ∈ D)
    (hi : i ∈ K n) (hj : j ∈ K n) (hk : k ∈ K n)
    (xi : x ∈ r i) (xj : x ∈ r j) (xk : x ∈ r k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (xy : x ≠ y) (yi : y ∈ r i) (yj : y ∈ r j) : False := by
  have ab := sep_owner_ne h hi hj xi xj ij
  have ap := sep_owner_ne h hi hk xi xk ik
  have bp := sep_owner_ne h hj hk xj xk jk
  have ha := (h.kid i hi).1
  have hb := (h.kid j hj).1
  have hp := (h.kid k hk).1
  have xa := (h.kid i hi).2.1 xi
  have xb := (h.kid j hj).2.1 xj
  have xp := (h.kid k hk).2.1 xk
  have ya := (h.kid i hi).2.1 yi
  have yb := (h.kid j hj).2.1 yj
  obtain ⟨z, zp, xz, yz, hthird⟩ := sep_third h hk xy
  have hpI : o k ∈ I n :=
    mem_range.mpr (lt_of_lt_of_le (mem_range.mp hp) (by have := h.hn.1; omega : 28 ≤ n))
  have hy := h.sub i (sep_inI hi) yi
  have hz := h.sub (o k) hpI zp
  have hparents : P.filter (fun p => x ∈ r p) = {o i, o j, o k} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨ha,xa⟩
      · exact mem_filter.mpr ⟨hb,xb⟩
      · exact mem_filter.mpr ⟨hp,xp⟩
    · rw [h.deg x hx]
      simp [ab, ap, bp]
  apply sep_collision h hx hy hz xy xz yz
  · intro t ht xt
    obtain ⟨u, hu, sub, htu⟩ := sep_parent h ht
    have hu' : u ∈ P.filter (fun p => x ∈ r p) := mem_filter.mpr ⟨hu,sub xt⟩
    rw [hparents, mem_insert, mem_insert, mem_singleton] at hu'
    rcases hu' with ha'|hb'|hp'
    · exact .inl (sep_lift h hi htu ha' xi xt yi)
    · exact .inl (sep_lift h hj htu hb' xj xt yj)
    · have hs := sep_lift h hk htu hp' xk xt
      exact hthird.imp (fun hy => hs hy) (fun hz => hs hz)
  · intro t ht yt zt
    obtain ⟨q, hq, sub, htq⟩ := sep_parent h ht
    by_cases hqa : q = o i
    · exact sep_lift h hi htq hqa yi yt xi
    by_cases hqb : q = o j
    · exact sep_lift h hj htq hqb yj yt xj
    by_cases hqp : q = o k
    · rcases hthird with yk|zk
      · exact sep_lift h hk htq hqp yk yt xk
      · exact sep_lift h hk htq hqp zk zt xk
    exact False.elim (sep_four h ha hb hp hq ab ap bp (Ne.symm hqa) (Ne.symm hqb) (Ne.symm hqp)
      xa xb xp ya yb (sub yt) zp (sub zt))

theorem separate (h : Facts n r o) (hx : x ∈ D) (hg : x ∉ P.biUnion (gap n r o))
    (hc : (J n r x).card = 3) :
    ∀ i ∈ J n r x, ∀ j ∈ J n r x, i ≠ j → Disjoint ((r i).erase x) ((r j).erase x) := by
  have _ := hg
  intro i hi j hj ij
  obtain ⟨ki,xi⟩ := mem_filter.mp hi
  obtain ⟨kj,xj⟩ := mem_filter.mp hj
  have hlarge : ¬J n r x ⊆ ({i,j} : Finset ℕ) := by
    intro hsub
    have le := card_le_card hsub
    rw [hc] at le
    simp [ij] at le
  obtain ⟨k, hk, nk⟩ := not_subset.mp hlarge
  obtain ⟨kk,xk⟩ := mem_filter.mp hk
  simp only [mem_insert, mem_singleton, not_or] at nk
  apply disjoint_left.mpr
  intro y hyi hyj
  obtain ⟨yx,yi⟩ := mem_erase.mp hyi
  exact sep_impossible h hx ki kj kk xi xj xk ij (Ne.symm nk.1) (Ne.symm nk.2) yx.symm yi
    (mem_erase.mp hyj).2

end NY

namespace NY
open Finset
variable {n : ℕ} {r : ℕ → Finset ℕ} {o : ℕ → ℕ} {x : ℕ}

private theorem degreeSumBound {F Y : Finset ℕ} {d : ℕ}
    (hb : ∀ i ∈ F, (Y ∩ r i).card ≤ d) :
    (∑ y ∈ Y, (F.filter fun i => y ∈ r i).card) ≤ d * F.card := by
  calc
    _ = ∑ i ∈ F, (Y ∩ r i).card := by
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [← card_filter, filter_mem_eq_inter]
    _ ≤ ∑ _ ∈ F, d := sum_le_sum hb
    _ = d * F.card := by simp [mul_comm]

theorem reduceE (h : Facts n r o) (_hx : x ∈ D) (_hg : x ∉ P.biUnion (gap n r o))
    (_hc : (J n r x).card = 3)
    (hbad : (V n r o x).card + (n - 175) < (E n r o x).card) :
    ∃ F ⊆ E n r o x, (F.biUnion r \ S n r o x).card + (n - 175) < F.card ∧
      F.card ≤ 10 ∧ (F.biUnion r ∩ S n r o x).card ≤ 10 := by
  let outside := fun F : Finset ℕ => F.biUnion r \ S n r o x
  let family := (E n r o x).powerset.filter fun F =>
    (outside F).card + (n-175) < F.card
  have init : E n r o x ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (by exact fun _ a => a),hbad⟩
  obtain ⟨F,hF,hmin⟩ := exists_min_image family Finset.card ⟨_,init⟩
  obtain ⟨hsub,hstrict⟩ := mem_filter.mp hF
  have sub := mem_powerset.mp hsub
  have cut {e : ℕ} (he : e ∈ F) :
      (F.erase e).card ≤ (outside (F.erase e)).card + (n-175) := by
    by_contra! smaller
    have hg : F.erase e ∈ family :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset e F).trans sub),smaller⟩
    exact (card_erase_lt_of_mem he).not_ge (hmin _ hg)
  have shrink (e : ℕ) : outside (F.erase e) ⊆ outside F := by
    intro y hy
    obtain ⟨hy,hs⟩ := mem_sdiff.mp hy
    obtain ⟨i,hi,hyi⟩ := mem_biUnion.mp hy
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,(mem_erase.mp hi).2,hyi⟩,hs⟩
  have offset : F.card ≤ (outside F).card + 5 := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < F.card by omega)
    have hcut := cut he
    have := card_le_card (shrink e)
    rw [card_erase_of_mem he] at hcut
    have := h.hn
    omega
  have deg : ∀ y ∈ outside F, 2 ≤ (F.filter fun i => y ∈ r i).card := by
    intro y hy
    obtain ⟨e,he,hye⟩ := mem_biUnion.mp (mem_sdiff.mp hy).1
    have rem : y ∈ outside (F.erase e) := by
      by_contra no
      have ss := (ssubset_iff_of_subset (shrink e)).mpr ⟨y,hy,no⟩
      have := card_lt_card ss
      have hcut := cut he
      rw [card_erase_of_mem he] at hcut
      omega
    obtain ⟨j,hj,hyj⟩ := mem_biUnion.mp (mem_sdiff.mp rem).1
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨hj,hyj⟩,e,mem_filter.mpr ⟨he,hye⟩,hne⟩
  have sz : ∀ i ∈ F, (r i).card = 2 := by
    intro i hi
    obtain ⟨ki,_,nd⟩ := mem_filter.mp (sub hi)
    obtain ⟨y,hy,hs⟩ := not_disjoint_iff.mp nd
    obtain ⟨p,hp,hgp⟩ := mem_biUnion.mp hs
    apply h.leak i ki
    exact not_disjoint_iff.mpr ⟨y,hy,mem_biUnion.mpr ⟨p,(mem_filter.mp hp).1,hgp⟩⟩
  have vd : 2 * (outside F).card ≤ ∑ y ∈ outside F, (F.filter fun i => y ∈ r i).card := by
    simpa only [sum_const, smul_eq_mul, mul_comm] using sum_le_sum deg
  have small : 2 * (outside F).card ≤ 1 * F.card := by
    apply le_trans vd
    apply degreeSumBound
    intro i hi
    obtain ⟨y,hy,hs⟩ := not_disjoint_iff.mp (mem_filter.mp (sub hi)).2.2
    have sb : outside F ∩ r i ⊆ (r i).erase y := by
      intro z hz
      obtain ⟨hzv,hzi⟩ := mem_inter.mp hz
      exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hzv).2 (eq.symm ▸ hs),hzi⟩
    have hle := card_le_card sb
    rw [card_erase_of_mem hy, sz i hi] at hle
    exact hle
  let U := F.biUnion r ∩ S n r o x
  have ud : U.card ≤ ∑ y ∈ U, (F.filter fun i => y ∈ r i).card := by
    have h1 : ∀ y ∈ U, 1 ≤ (F.filter fun i => y ∈ r i).card := by
      intro y hy
      obtain ⟨i,hi,hyi⟩ := mem_biUnion.mp (mem_inter.mp hy).1
      exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hyi⟩⟩
    simpa using sum_le_sum h1
  have both : (∑ y ∈ U ∪ outside F, (F.filter fun i => y ∈ r i).card) ≤ 2 * F.card :=
    degreeSumBound fun i hi => (card_le_card inter_subset_right).trans (sz i hi).le
  have disj : Disjoint U (outside F) :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hv).2 (mem_inter.mp hu).2
  rw [sum_union disj] at both
  refine ⟨F,sub,hstrict,by omega,?_⟩
  change U.card ≤ 10
  omega

end NY

namespace NY
open Finset
variable {n : ℕ} {r : ℕ → Finset ℕ} {o : ℕ → ℕ} {x : ℕ}

private theorem score_as_sum (U : Finset ℕ) (hu : U ⊆ D) (m : ℕ → ℝ) :
    sc U m = (∑ y ∈ D, m y) - 2 * (∑ y ∈ U, m y) := by
  have hf : D.filter (fun y => y ∈ U) = U := by
    ext y
    exact mem_filter.trans ⟨fun hy => hy.2, fun hy => ⟨hu hy, hy⟩⟩
  have hs : (∑ y ∈ D, if y ∈ U then m y else 0) = ∑ y ∈ U, m y := by
    rw [← sum_filter, hf]
  unfold sc
  rw [← hs, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  split <;> ring

private theorem centering (h : Facts n r o) (hx : x ∈ D) (hc : (J n r x).card = 3)
    (hs : ∀ i ∈ J n r x, ∀ j ∈ J n r x, i ≠ j → Disjoint ((r i).erase x) ((r j).erase x)) :
    ∃ m : ℕ → ℝ, (∀ y ∈ D, 0 < m y) ∧ ∀ i ∈ J n r x, sc (r i) m = 0 := by
  let L := J n r x
  let f := fun i => (r i).erase x
  have hmem (i : ℕ) (hi : i ∈ L) : i ∈ K n ∧ x ∈ r i := mem_filter.mp hi
  have hsub (i : ℕ) (hi : i ∈ L) : r i ⊆ D :=
    h.sub i (mem_range.mpr (mem_Ico.mp (hmem i hi).1).2)
  have hpos (i : ℕ) (hi : i ∈ L) : 0 < ((f i).card : ℝ) := by
    apply Nat.cast_pos.mpr
    have hsize := (h.kid i (hmem i hi).1).2.2.1
    dsimp [f]
    rw [card_erase_of_mem (hmem i hi).2]
    omega
  -- Give each of the three disjoint tails mass one.
  let b := fun y => if y ∈ L.biUnion f then
      ∑ i ∈ L, if y ∈ f i then (1 : ℝ) / (f i).card else 0
    else 1
  have hb (i : ℕ) (hi : i ∈ L) (y : ℕ) (hy : y ∈ f i) :
      b y = (1 : ℝ) / (f i).card := by
    dsimp [b]
    rw [ite_eq_left (mem_biUnion.mpr ⟨i, hi, hy⟩), sum_eq_single_of_mem i hi, ite_eq_left hy]
    intro j hj hji
    exact ite_eq_right (fun hz => disjoint_left.mp (hs j hj i hi hji) hz hy)
  have hbpos (y : ℕ) : 0 < b y := by
    by_cases hy : y ∈ L.biUnion f
    · obtain ⟨i, hi, hy⟩ := mem_biUnion.mp hy
      rw [hb i hi y hy]
      exact div_pos one_pos (hpos i hi)
    · dsimp [b]
      rw [ite_eq_right hy]
      exact one_pos
  have hsum (i : ℕ) (hi : i ∈ L) : ∑ y ∈ f i, b y = 1 := by
    rw [sum_congr (s₂ := f i) rfl (hb i hi), sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel (hpos i hi).ne'
  have hdis : (L : Set ℕ).PairwiseDisjoint f := by
    intro i hi j hj hij
    exact hs i hi j hj hij
  have hlt : 2 < ∑ y ∈ D.erase x, b y := by
    have ht : L.biUnion f ⊆ D.erase x :=
      biUnion_subset.mpr (fun i hi => erase_subset_erase x (hsub i hi))
    have hu : (∑ y ∈ L.biUnion f, b y) = 3 := by
      rw [sum_biUnion hdis, sum_congr (s₂ := L) rfl hsum, sum_const, nsmul_eq_mul]
      change ((J n r x).card : ℝ) * 1 = 3
      rw [hc]
      norm_num
    have hl := sum_le_sum_of_subset_of_nonneg (f := b) ht (fun y _ _ => (hbpos y).le)
    linarith
  -- The pivotal coordinate balances the signed sum on every row in L.
  let m := fun y => if y = x then (∑ z ∈ D.erase x, b z) - 2 else b y
  have hmx : m x = (∑ z ∈ D.erase x, b z) - 2 := ite_eq_left rfl
  have hrest (U : Finset ℕ) : ∑ y ∈ U.erase x, m y = ∑ y ∈ U.erase x, b y := by
    apply sum_congr rfl
    exact fun y hy => ite_eq_right (mem_erase.mp hy).1
  refine ⟨m, ?_, ?_⟩
  · intro y _
    by_cases hy : y = x
    · rw [hy, hmx]
      exact sub_pos.mpr hlt
    · simpa [m, hy] using hbpos y
  · intro i hi
    rw [score_as_sum _ (hsub i hi), ← sum_erase_add _ _ hx,
      ← sum_erase_add _ _ (hmem i hi).2, hrest, hrest, hmx]
    change _ - 2 * ((∑ y ∈ f i, b y) + _) = _
    rw [hsum i hi]
    ring

private theorem score_add_scaled (U : Finset ℕ) (t : ℝ) (m d : ℕ → ℝ) :
    sc U (fun y => t * m y + d y) = t * sc U m + sc U d := by
  unfold sc
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  split <;> ring

private theorem score_sub_scaled (U : Finset ℕ) (t : ℝ) (m d : ℕ → ℝ) :
    sc U (fun y => t * m y - d y) = t * sc U m - sc U d := by
  unfold sc
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  split <;> ring

private theorem positive_good (w : ℕ → ℝ) (hw : ∀ y ∈ D, 0 < w y) : Good w := by
  refine ⟨fun y hy => (hw y hy).le, ?_⟩
  rw [filter_eq_self.mpr hw]
  norm_num [D]

private theorem positive_scale (s : Finset ℕ) (m d : ℕ → ℝ)
    (hm : ∀ y ∈ s, 0 < m y) : ∃ t : ℝ, ∀ y ∈ s, |d y| < t * m y := by
  refine ⟨(∑ y ∈ s, |d y| / m y) + 1, ?_⟩
  intro y hy
  have hle := single_le_sum (f := fun z => |d z| / m z)
    (fun z hz => div_nonneg (abs_nonneg _) (hm z hz).le) hy
  exact (div_lt_iff₀ (hm y hy)).mp (lt_of_le_of_lt hle (lt_add_one _))

theorem kill (h : Facts n r o) (hx : x ∈ D) (hc : (J n r x).card = 3)
    (hs : ∀ i ∈ J n r x, ∀ j ∈ J n r x, i ≠ j → Disjoint ((r i).erase x) ((r j).erase x))
    {e : ℕ} (he : e ∈ K n) (_hj : e ∉ J n r x)
    (d : ℕ → ℝ) (hd : ∀ i ∈ I n, i ∉ J n r x → i ≠ e → sc (r i) d = 0) :
    ∀ i ∈ D, d i = 0 := by
  obtain ⟨m, hm, hz⟩ := centering h hx hc hs
  obtain ⟨t, ht⟩ := positive_scale D m d hm
  let w := fun y => t * m y + d y
  let v := fun y => t * m y - d y
  have hw : Good w := by
    apply positive_good
    intro y hy
    have hb := (abs_lt.mp (ht y hy)).1
    dsimp [w]
    linarith
  have hv : Good v := by
    apply positive_good
    exact fun y hy => sub_pos.mpr (abs_lt.mp (ht y hy)).2
  have heI : e ∈ I n := mem_range.mpr (mem_Ico.mp he).2
  have heH : r e ∈ (I n).image r := mem_image_of_mem r heI
  have hsq : ∀ U ∈ ((I n).image r).erase (r e), (sc U w)^2 = (sc U v)^2 := by
    intro U hU
    obtain ⟨hne, hi⟩ := mem_erase.mp hU
    obtain ⟨j, hjI, rfl⟩ := mem_image.mp hi
    dsimp [w, v]
    rw [score_add_scaled, score_sub_scaled]
    by_cases hmem : j ∈ J n r x
    · rw [hz j hmem]
      ring
    · rw [hd j hjI hmem (fun hje => hne (congrArg r hje))]
      ring
  intro y hy
  have hh := h.robust (r e) heH w v hw hv hsq y hy
  dsimp [w, v] at hh
  linarith

end NY

namespace NY
open Finset
variable {n : ℕ} {r : ℕ → Finset ℕ} {o : ℕ → ℕ} {x : ℕ}

theorem cardJ (h : Facts n r o) (hx : x ∈ D) (hg : x ∉ P.biUnion (gap n r o)) :
    (J n r x).card = 3 := by
  rw [← h.deg x hx]
  refine card_bij (fun i _ => o i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hiK, hxi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(h.kid i hiK).1, (h.kid i hiK).2.1 hxi⟩
  · intro i hi j hj hij
    obtain ⟨hiK, hxi⟩ := mem_filter.mp hi
    obtain ⟨hjK, hxj⟩ := mem_filter.mp hj
    by_contra hne
    exact disjoint_left.mp (h.sib i hiK j hjK hne hij) hxi hxj
  · intro p hp
    obtain ⟨hpP, hxp⟩ := mem_filter.mp hp
    have hcov : x ∈ (kids n o p).biUnion r := by
      by_contra hc
      exact hg (mem_biUnion.mpr ⟨p, hpP, mem_sdiff.mpr ⟨hxp, hc⟩⟩)
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hcov
    obtain ⟨hiK, heq⟩ := mem_filter.mp hi
    exact ⟨i, mem_filter.mpr ⟨hiK, hxi⟩, heq⟩

private theorem restrict_incidence (A B : Finset ℕ) (hBA : B ⊆ A) (d : ℕ → ℝ) :
    (∑ z ∈ A, if z ∈ B then d z else 0) = ∑ z ∈ B, d z := by
  have hf : A.filter (fun z => z ∈ B) = B := by
    ext z
    exact mem_filter.trans ⟨fun hz => hz.2, fun hz => ⟨hBA hz, hz⟩⟩
  rw [← sum_filter, hf]

theorem zeroSC (h : Facts n r o) (d : ℕ → ℝ) (hP : ∀ p ∈ P, ∑ z ∈ r p, d z = 0)
    (U : Finset ℕ) (hU : U ⊆ D) (hu : ∑ z ∈ U, d z = 0) : sc U d = 0 := by
  have hsum (p : ℕ) (hp : p ∈ P) :
      (∑ z ∈ D, if z ∈ r p then d z else 0) = 0 := by
    have hsub : r p ⊆ D := h.sub p (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hp)
      (le_trans (by decide : 28 ≤ 175) h.hn.1)))
    rw [restrict_incidence _ _ hsub d, hP p hp]
  have hcol (z : ℕ) (hz : z ∈ D) :
      (∑ p ∈ P, if z ∈ r p then d z else 0) = 3 * d z := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, h.deg z hz]
    norm_num
  have ht : (∑ z ∈ D, d z) = 0 := by
    have he : (∑ p ∈ P, ∑ z ∈ D, if z ∈ r p then d z else 0) = 0 := sum_eq_zero hsum
    rw [sum_comm, sum_congr (s₂ := D) rfl hcol, ← mul_sum] at he
    linarith
  have he : sc U d = (∑ z ∈ D, d z) - 2 * (∑ z ∈ U, d z) := by
    unfold sc
    rw [← restrict_incidence D U hU d, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    split <;> ring
  rw [he, ht, hu]
  ring

end NY

namespace NY
open Finset
variable {n : ℕ} {r : ℕ → Finset ℕ} {o : ℕ → ℕ} {x : ℕ}

private lemma measurements (r : ℕ → Finset ℕ) (L U : Finset ℕ)
    (hh : ∀ d : ℕ → ℝ, (∀ i ∈ L, ∑ j ∈ r i, d j = 0) →
        (∀ j ∈ U, d j = 0) → ∀ j ∈ D, d j = 0) :
    171 ≤ L.card + U.card := by
  let extD (v : ↥D → ℝ) (i : ℕ) := if h : i ∈ D then v ⟨i,h⟩ else 0
  have addD (v w : ↥D → ℝ) (i : ℕ) : extD (v + w) i = extD v i + extD w i := by
    by_cases e : i ∈ D <;> simp [extD, e]
  have smulD (a : ℝ) (v : ↥D → ℝ) (i : ℕ) :
      extD (a • v) i = a • extD v i := by
    by_cases e : i ∈ D <;> simp [extD, e]
  let f : (↥D → ℝ) →ₗ[ℝ] ((↥L → ℝ) × (↥U → ℝ)) :=
    { toFun := fun v => (fun i => ∑ j ∈ r i, extD v j, fun j => extD v j)
      map_add' := by
        intro v w
        apply Prod.ext
        · funext i
          simp only [Prod.fst_add, Pi.add_apply, addD, sum_add_distrib]
        · funext j
          exact addD v w j
      map_smul' := by
        intro a v
        apply Prod.ext
        · funext i
          simp only [Prod.smul_fst, Pi.smul_apply, smulD, smul_sum, RingHom.id_apply]
        · funext j
          exact smulD a v j }
  have hi : Function.Injective f := by
    intro v w e
    have hz : f (v - w) = 0 := by rw [map_sub, e, sub_self]
    have hL (i : ℕ) (h : i ∈ L) : ∑ j ∈ r i, extD (v - w) j = 0 :=
      congrFun (congrArg Prod.fst hz) ⟨i,h⟩
    have hU (j : ℕ) (h : j ∈ U) : extD (v - w) j = 0 :=
      congrFun (congrArg Prod.snd hz) ⟨j,h⟩
    funext j
    have h := hh (extD (v - w)) hL hU j j.property
    simpa [extD, sub_eq_zero] using h
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at h
  exact h
end NY

namespace NY
open Finset
variable {n : ℕ} {r : ℕ → Finset ℕ} {o : ℕ → ℕ} {x : ℕ}

def affected (n : ℕ) (r : ℕ → Finset ℕ) (o : ℕ → ℕ) (x : ℕ) (U : Finset ℕ) :=
  (T n r o x).filter fun p => ¬ Disjoint (gap n r o p) U

private lemma gap_part {U : Finset ℕ} {p : ℕ} (hp : p ∈ affected n r o x U) :
    gap n r o p ⊆ U := by
  obtain ⟨ht, hi⟩ := mem_filter.mp hp
  obtain ⟨z,hz⟩ := card_eq_one.mp (mem_filter.mp ht).2.1
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hi
  rw [hz, mem_singleton] at hy
  rw [hz, ← hy]
  exact singleton_subset_iff.mpr hy'

private lemma affected_count (h : Facts n r o) (x : ℕ) (U : Finset ℕ) :
    (affected n r o x U).card = (U ∩ S n r o x).card := by
  have heq : (affected n r o x U).biUnion (gap n r o) = U ∩ S n r o x := by
    ext y
    constructor
    · intro hy
      obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hy
      exact mem_inter.mpr ⟨gap_part hp hz, mem_biUnion.mpr ⟨p,(mem_filter.mp hp).1,hz⟩⟩
    · intro hy
      obtain ⟨hu,hs⟩ := mem_inter.mp hy
      obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hs
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, not_disjoint_iff.mpr ⟨y,hz,hu⟩⟩,hz⟩
  have hd : (↑(affected n r o x U) : Set ℕ).PairwiseDisjoint (gap n r o) := by
    intro p hp q hq hpq
    exact h.gaps p (mem_filter.mp (mem_filter.mp hp).1).1
      q (mem_filter.mp (mem_filter.mp hq).1).1 hpq
  rw [← heq, card_biUnion hd]
  calc
    _ = ∑ _p ∈ affected n r o x U, 1 := by simp
    _ = _ := sum_congr rfl fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2.1.symm

private lemma spare (h : Facts n r o) (x : ℕ) (hc : (J n r x).card = 3)
    {F R : Finset ℕ} (hF : F.card ≤ 10) (hR : R.card ≤ 10) :
    ∃ e ∈ K n, e ∉ J n r x ∧ e ∉ F ∧ o e ∉ R := by
  by_contra! hn
  have hp : P ⊆ R ∪ (J n r x ∪ F).image o := by
    intro p hp
    have ne : (kids n o p).Nonempty := by
      by_contra he
      have h0 := not_nonempty_iff_eq_empty.mp he
      have hi := (h.size p hp).2.2.2
      simp [gap, h0] at hi
      have := (h.size p hp).1
      omega
    obtain ⟨i,hi⟩ := ne
    obtain ⟨hk,hoi⟩ := mem_filter.mp hi
    by_cases hj : i ∈ J n r x ∪ F
    · exact mem_union_right _ (mem_image.mpr ⟨i,hj,hoi⟩)
    · rw [mem_union, not_or] at hj
      exact mem_union_left _ (hoi ▸ hn i hk hj.1 hj.2)
  have h1 := card_le_card hp
  have h2 := card_union_le R ((J n r x ∪ F).image o)
  have h3 : ((J n r x ∪ F).image o).card ≤ (J n r x ∪ F).card := card_image_le
  have h4 := card_union_le (J n r x) F
  have hp28 : P.card = 28 := card_range 28
  omega
end NY

namespace NY
open Finset
variable {n : ℕ} {r : ℕ → Finset ℕ} {o : ℕ → ℕ} {x : ℕ}

-- Compress a minimal obstructing family by measuring its points directly.
-- Each affected parent is recovered from its children and its one gap.
theorem localBound (h : Facts n r o) (hx : x ∈ D) (hg : x ∉ P.biUnion (gap n r o)) :
    (E n r o x).card ≤ (V n r o x).card + (n-175) := by
  by_contra! hb
  have hc := cardJ h hx hg
  have hs := separate h hx hg hc
  obtain ⟨F,hFE,hlo,hF,hU⟩ := reduceE h hx hg hc hb
  let U := F.biUnion r
  let R := affected n r o x U
  have hR : R.card = (U ∩ S n r o x).card := affected_count h x U
  have hRle : R.card ≤ 10 := hR.trans_le hU
  obtain ⟨e,he,hej,hef,her⟩ := spare h x hc hF hRle
  have hpI : P ⊆ I n := by
    intro p hp
    have := mem_range.mp hp
    exact mem_range.mpr (lt_of_lt_of_le this (le_trans (by decide : 28 ≤ 175) h.hn.1))
  have hkI : K n ⊆ I n := fun _ hk => mem_range.mpr (mem_Ico.mp hk).2
  have hjk : J n r x ⊆ K n := fun _ hj => (mem_filter.mp hj).1
  have hfk : F ⊆ K n := fun _ hf => (mem_filter.mp (hFE hf)).1
  have hrp : R ⊆ P := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have hpn {i : ℕ} (hi : i ∈ P) : i ∉ K n :=
    fun hk => (not_lt_of_ge (mem_Ico.mp hk).1) (mem_range.mp hi)
  have hny {i : ℕ} (hi : i ∈ P) : i ∉ J n r x := fun hj => hpn hi (hjk hj)
  have hnf {i : ℕ} (hi : i ∈ P) : i ∉ F := fun hf => hpn hi (hfk hf)
  have hnr {i : ℕ} (hi : i ∈ K n) : i ∉ R := fun hr => hpn (hrp hr) hi
  let L := (((I n \ J n r x) \ F) \ R).erase e
  have hm : 171 ≤ L.card + U.card := by
    apply measurements r L U
    intro d hd hu
    have basic {i : ℕ} (hi : i ∈ I n) (hj : i ∉ J n r x) (hne : i ≠ e) (hr : i ∉ R) :
        ∑ z ∈ r i, d z = 0 := by
      by_cases hf : i ∈ F
      · exact sum_eq_zero fun z hz => hu z (mem_biUnion.mpr ⟨i,hf,hz⟩)
      · exact hd i (mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨mem_sdiff.mpr
          ⟨mem_sdiff.mpr ⟨hi,hj⟩,hf⟩,hr⟩⟩)
    have parents (p : ℕ) (hp : p ∈ P) : ∑ z ∈ r p, d z = 0 := by
      by_cases hr : p ∈ R
      · have hx' := (mem_filter.mp (mem_filter.mp hr).1).2.2
        have hkids (i : ℕ) (hi : i ∈ kids n o p) : ∑ z ∈ r i, d z = 0 := by
          obtain ⟨hk,ho⟩ := mem_filter.mp hi
          refine basic (hkI hk) ?_ ?_ (hnr hk)
          · intro hj
            have hz := (h.kid i hk).2.1 (mem_filter.mp hj).2
            rw [ho] at hz
            exact hx' hz
          · rintro rfl
            exact her (ho.symm ▸ hr)
        have hbi : (kids n o p).biUnion r ⊆ r p := by
          intro z hz
          obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hz
          obtain ⟨hk,ho⟩ := mem_filter.mp hi
          rw [← ho]
          exact (h.kid i hk).2.1 hi'
        have pair : (↑(kids n o p) : Set ℕ).PairwiseDisjoint r := by
          intro i hi j hj hij
          exact h.sib i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij
            ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
        rw [← sum_sdiff hbi, sum_biUnion pair, sum_eq_zero hkids, add_zero]
        exact sum_eq_zero fun z hz => hu z (gap_part hr hz)
      · exact basic (hpI hp) (hny hp) (fun heq => hpn hp (heq.symm ▸ he)) hr
    apply kill h hx hc hs he hej d
    intro i hi hj hne
    apply zeroSC h d parents (r i) (h.sub i hi)
    by_cases hr : i ∈ R
    · exact parents i (hrp hr)
    · exact basic hi hj hne hr
  have hjI : J n r x ⊆ I n := hjk.trans hkI
  have hfI : F ⊆ I n \ J n r x := by
    intro i hf
    refine mem_sdiff.mpr ⟨hkI (hfk hf), fun hj => ?_⟩
    exact (mem_filter.mp (hFE hf)).2.1 (mem_filter.mp hj).2
  have hrI : R ⊆ (I n \ J n r x) \ F := by
    intro i hr
    have hp := hrp hr
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hpI hp,hny hp⟩,hnf hp⟩
  have hei : e ∈ ((I n \ J n r x) \ F) \ R :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hkI he,hej⟩,hef⟩,hnr he⟩
  have cnt : L.card = n - 3 - F.card - R.card - 1 := by
    dsimp only [L]
    rw [card_erase_of_mem hei, card_sdiff_of_subset hrI, card_sdiff_of_subset hfI,
      card_sdiff_of_subset hjI, hc, I, card_range]
  have tot := card_sdiff_add_card_inter U (S n r o x)
  change (U \ S n r o x).card + (n-175) < F.card at hlo
  have hn := h.hn
  omega
end NY

theorem Conjectures.TriangleLogSaving.Ny01 : (open scoped Classical in
let D := Finset.range 171
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
∀ n ∈ Finset.Icc 175 179, ∀ A ∈ D.powersetCard 80, ∀ B ∈ D.powersetCard 80, A ≠ B →
let I := Finset.range n
let P := Finset.range 28
let K := Finset.Ico 28 n
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let design := fun (r : ℕ → Finset ℕ) (owner : ℕ → ℕ) =>
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ i ∈ I, r i ⊆ D) ∧ (I.image r).card = n ∧
  (∀ x ∈ D, (P.filter fun p => x ∈ r p).card = 3) ∧
  (∀ W ∈ P.powersetCard 4, ∃ i ∈ W, ∃ j ∈ W, i ≠ j ∧ Disjoint (r i) (r j)) ∧
  (∀ p ∈ P, 11 ≤ (r p).card ∧ (r p).card ≤ 26 ∧ 1 ≤ (gap p).card ∧ (gap p).card ≤ 2) ∧
  (∀ i ∈ K, owner i ∈ P ∧ r i ⊆ r (owner i) ∧ 2 ≤ (r i).card ∧ (r i).card ≤ 7) ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → owner i = owner j → Disjoint (r i) (r j)) ∧
  (∀ i ∈ K, ¬ Disjoint (r i) (P.biUnion gap) → (r i).card = 2) ∧
  (∀ i ∈ I, enc (r i)) ∧
  robust D (I.image r)
∀ r owner, design r owner →
  let gap := fun p => r p \ ((K.filter fun i => owner i = p).biUnion r)
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (gap p) (gap q)) →
  let S := fun x => (P.filter fun p => (gap p).card = 1 ∧ x ∉ r p).biUnion gap
  let E := fun x => K.filter fun i => x ∉ r i ∧ ¬ Disjoint (r i) (S x)
  let law := ∀ x ∈ D \ P.biUnion gap, (E x).card ≤ ((E x).biUnion r \ S x).card + (n-175)
  law) := by
  dsimp only
  intro n hn A _ B _ _ r o h hg x hx
  obtain ⟨hs,hc,hd,hf,hp,hk,hi,hl,_,hr⟩ := h
  have hall : NY.Facts n r o :=
    ⟨Finset.mem_Icc.mp hn, hs, hc, hd, hf, hp, hk, hi, hl, hr, hg⟩
  exact NY.localBound (x := x) hall (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
