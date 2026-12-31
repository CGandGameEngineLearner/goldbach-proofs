import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Int.LeastGreatest

open Finset
namespace CrossGC
noncomputable section
variable {A C E D P : Finset ℤ} {h s l : ℤ} {w v : ℤ → ℝ}

def cv (A : Finset ℤ) (w : ℤ → ℝ) (x : ℤ) := ∑ a ∈ A, w (x-a)
def rv (A : Finset ℤ) (h : ℤ) (w : ℤ → ℝ) (x : ℤ) := ∑ a ∈ A, w (x-h+a)
def turn (h : ℤ) (w : ℤ → ℝ) (x : ℤ) := w (h-x)

/- At the leftmost nonzero coefficient only the least translate contributes. -/
private lemma first_term {f : ℤ → ℝ} (ne : A.Nonempty) {m : ℤ}
    (least : ∀ y, f y ≠ 0 → m ≤ y) :
    cv A f (m + A.min' ne) = f m := by
  unfold cv
  rw [sum_eq_single_of_mem _ (min'_mem A ne), add_sub_cancel_right]
  intro b hb hba
  have hle := min'_le A b hb
  by_contra hn
  have := least _ hn
  omega

lemma low {f : ℤ → ℝ} {N : ℤ} (ne : A.Nonempty) (sm : 1000 * A.min' ne ≤ h)
    (bdd : ∃ c, ∀ x, x < c → f x = 0)
    (van : ∀ x, 1000*x ≤ N+h → cv A f x = 0) :
    ∀ x, 1000*x ≤ N → f x = 0 := by
  intro x hx
  by_contra hne
  obtain ⟨c,hc⟩ := bdd
  obtain ⟨m,hm,hmin⟩ := Int.exists_least_of_bdd (P := fun y => f y ≠ 0)
    ⟨c,fun y hy => le_of_not_gt fun h => hy (hc y h)⟩ ⟨x,hne⟩
  have hmx := hmin x hne
  exact hm ((first_term ne hmin).symm.trans (van _ (by omega)))

lemma cancel {f g : ℤ → ℝ} (ne : A.Nonempty)
    (bdd : ∃ c, ∀ x, x < c → f x = g x) (e : cv A f = cv A g) : f = g := by
  obtain ⟨c,hc⟩ := bdd
  funext x
  apply sub_eq_zero.mp
  refine low (f := fun y => f y - g y) (N := 1000*x)
    (h := 1000 * A.min' ne) ne le_rfl ⟨c, fun y hy => sub_eq_zero.mpr (hc y hy)⟩ ?_ x le_rfl
  intro y _
  unfold cv
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun e y)

lemma sep (hC : C.Nonempty) (hc : ∀ x ∈ C, 39*h ≤ 100*x ∧ 100*x ≤ 41*h)
    (hh : 0 < h) {f : ℤ → ℝ} (bdd : ∃ c, ∀ x, x < c → f x = 0)
    (e : rv C h f = cv C f) : f = 0 := by
  obtain ⟨c,hb⟩ := bdd
  funext x
  change f x = 0
  by_contra hne
  obtain ⟨m,hm,hmin⟩ := Int.exists_least_of_bdd (P := fun y => f y ≠ 0)
    ⟨c,fun y hy => le_of_not_gt fun h => hy (hb y h)⟩ ⟨x,hne⟩
  apply hm
  rw [← first_term hC hmin, ← e]
  apply sum_eq_zero
  intro b hb'
  have ha := (hc _ (min'_mem C hC)).2
  have hb0 := (hc b hb').2
  by_contra hn
  have := hmin _ hn
  omega

/- A nonzero positive discrepancy would have a largest index.
   The distance equations propagate it to a strictly larger index. -/
lemma dist_eq (P E : Finset ℤ) (h s : ℤ) (hs : 0 < s) (w : ℤ → ℝ)
    (hw : ∀ x ∉ E, w x = 0) (_e : Disjoint (P ∪ (P.image fun p => p+s)) E) :
    (∀ d : ℤ, 0 < d →
      (∑ p ∈ P, (w (p+d) + w (p-d))) =
      (∑ q ∈ (P.image fun p => p+s), (w (q+d) + w (q-d)))) ↔
      rv P h w = cv P (turn (h+s) w) := by
  let F := fun d : ℤ => ∑ p ∈ P, w (p+d)
  let G := fun d : ℤ => F d - F (s-d)
  have step (d : ℤ) :
      ((∑ p ∈ P, (w (p+d) + w (p-d))) =
       (∑ q ∈ (P.image fun p => p+s), (w (q+d) + w (q-d)))) ↔
      G d = G (s+d) := by
    rw [sum_image (fun _ _ _ _ eq => add_right_cancel eq),sum_add_distrib,sum_add_distrib]
    change (F d + (∑ p ∈ P, w (p-d)) = _ ) ↔ F d - F (s-d) = F (s+d) - F (s-(s+d))
    rw [show s-(s+d) = -d by omega,sub_eq_sub_iff_add_eq_add]
    simp only [F,sub_eq_add_neg,add_assoc]
  have rev (x : ℤ) : rv P h w x = F (x-h) := by
    apply sum_congr rfl
    intro p _
    rw [add_comm]
  have flip (x : ℤ) : cv P (turn (h+s) w) x = F (s-(x-h)) := by
    apply sum_congr rfl
    intro p _
    unfold turn
    congr 1
    omega
  constructor
  · intro heights
    let R := P.biUnion fun p => E.image fun x => x-p
    have vanish (d : ℤ) (out : d ∉ R) : F d = 0 := by
      apply sum_eq_zero
      intro p hp
      apply hw
      intro m
      exact out (mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨p+d,m,by omega⟩⟩)
    let S := (R ∪ R.image (fun x => s-x)).filter fun d => 0 < d ∧ G d ≠ 0
    have mem (d : ℤ) (hd : 0 < d) (n : G d ≠ 0) : d ∈ S := by
      refine mem_filter.mpr ⟨?_,hd,n⟩
      by_cases t : d ∈ R
      · exact mem_union_left _ t
      by_cases q : s-d ∈ R
      · exact mem_union_right _ (mem_image.mpr ⟨s-d,q,by omega⟩)
      exact (n (sub_eq_zero.mpr ((vanish d t).trans (vanish _ q).symm))).elim
    have pos (d : ℤ) (hd : 0 < d) : F d = F (s-d) := by
      by_contra n
      have nn := mem d hd (mt sub_eq_zero.mp n)
      have ne : S.Nonempty := ⟨d,nn⟩
      obtain ⟨_,hm,bad⟩ := mem_filter.mp (S.max'_mem ne)
      have shift := (step _).mp (heights _ hm)
      have bigger := mem (s+S.max' ne) (by omega) (fun z => bad (shift.trans z))
      have := S.le_max' _ bigger
      omega
    funext x
    rw [rev,flip]
    by_cases d : 0 < x-h
    · exact pos _ d
    · rw [pos (s-(x-h)) (by omega),show s-(s-(x-h)) = x-h by omega]
  · intro eq d _
    have zero (j : ℤ) : G j = 0 := by
      have r := congrFun eq (j+h)
      rw [rev,flip,add_sub_cancel_right] at r
      exact sub_eq_zero.mpr r
    exact (step d).mpr ((zero d).trans (zero _).symm)

def bag (A C : Finset ℤ) (h : ℤ) := A ∪ (A.image fun x => h+x) ∪ C

private lemma bag_sum (hh : 0 < h)
    (ha : ∀ a ∈ A, -a ∈ A ∧ 1000*|a| ≤ h)
    (hc : ∀ x ∈ C, 39*h ≤ 100*x ∧ 100*x ≤ 41*h) (f : ℤ → ℝ) :
    (∑ y ∈ bag A C h, f y) =
      (∑ a ∈ A, f a) + (∑ a ∈ A, f (h+a)) + ∑ y ∈ C, f y := by
  have bounds (a : ℤ) (m : a ∈ A) : -h ≤ 1000*a ∧ 1000*a ≤ h := by
    have := (ha a m).2
    have := le_abs_self a
    have := neg_le_abs a
    omega
  have adj : Disjoint A (A.image fun a => h+a) := by
    apply disjoint_left.mpr
    intro y m n
    obtain ⟨a,ma,rfl⟩ := mem_image.mp n
    have := bounds a ma
    have := bounds _ m
    omega
  have mid : Disjoint (A ∪ A.image fun a => h+a) C := by
    apply disjoint_left.mpr
    intro y m n
    have := hc y n
    rcases mem_union.mp m with a|b
    · have := bounds y a
      omega
    · obtain ⟨a,ma,rfl⟩ := mem_image.mp b
      have := bounds _ ma
      omega
  rw [bag,sum_union mid,sum_union adj,sum_image (fun _ _ _ _ e => add_left_cancel e)]

private lemma plusA (ha : ∀ a ∈ A, -a ∈ A ∧ 1000*|a| ≤ h)
    (w : ℤ → ℝ) (x : ℤ) : (∑ a ∈ A, w (x+a)) = cv A w x := by
  unfold cv
  exact sum_nbij' (fun a => -a) (fun a => -a) (fun a m => (ha a m).1)
    (fun a m => (ha a m).1) (fun a _ => neg_neg a) (fun a _ => neg_neg a)
    (fun a _ => by rw [sub_neg_eq_add])

lemma decompC (hh : 0 < h) (ha : ∀ a ∈ A, -a ∈ A ∧ 1000*|a| ≤ h)
    (hc : ∀ x ∈ C, 39*h ≤ 100*x ∧ 100*x ≤ 41*h) (w : ℤ → ℝ) (x : ℤ) :
    cv (bag A C h) w x = cv A w x + cv A w (x-h) + cv C w x := by
  unfold cv
  rw [bag_sum hh ha hc]
  simp only [sub_add_eq_sub_sub]

lemma decompR (hh : 0 < h) (ha : ∀ a ∈ A, -a ∈ A ∧ 1000*|a| ≤ h)
    (hc : ∀ x ∈ C, 39*h ≤ 100*x ∧ 100*x ≤ 41*h) (w : ℤ → ℝ) (x : ℤ) :
    rv (bag A C h) h w x = cv A w x + cv A w (x-h) + rv C h w x := by
  unfold rv
  rw [bag_sum hh ha hc,plusA ha w (x-h)]
  simp only [← add_assoc,sub_add_cancel]
  rw [plusA ha w x,add_comm (cv A w (x-h))]

lemma revA (ha : ∀ a ∈ A, -a ∈ A ∧ 1000*|a| ≤ h) (s : ℤ) (w : ℤ → ℝ) :
    cv A (turn s w) = turn s (cv A w) := by
  funext x
  change cv A (turn s w) x = cv A w (s-x)
  rw [← plusA ha w (s-x)]
  apply sum_congr rfl
  intro a _
  unfold turn
  congr 1
  omega

lemma csub (A : Finset ℤ) (w v : ℤ → ℝ) (x : ℤ) :
    cv A (w - v) x = cv A w x - cv A v x := by
  simp only [cv, Pi.sub_apply, sum_sub_distrib]

lemma rsub (A : Finset ℤ) (h : ℤ) (w v : ℤ → ℝ) (x : ℤ) :
    rv A h (w - v) x = rv A h w x - rv A h v x := by
  simp only [rv, Pi.sub_apply, sum_sub_distrib]

lemma comm (A P : Finset ℤ) (h : ℤ) (w : ℤ → ℝ) :
    cv A (rv P h w) = rv P h (cv A w) := by
  funext x
  simp only [cv,rv]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro a _
  congr 1
  omega

lemma cc (A P : Finset ℤ) (w : ℤ → ℝ) : cv A (cv P w) = cv P (cv A w) := by
  funext x
  simp only [cv]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro a _
  congr 1
  omega

lemma reflect (P : Finset ℤ) (h s : ℤ) (w : ℤ → ℝ) :
    turn (h+s) (cv P w) = rv P h (turn s w) := by
  funext x
  simp only [turn,cv,rv]
  apply sum_congr rfl
  intro p _
  congr 1
  omega

lemma rrCancel {u v : ℤ → ℝ} (ne : P.Nonempty)
    (bdd : ∃ c, ∀ x, x < c → u x = v x)
    (e : rv P h u = rv P h v) : u = v := by
  apply cancel (A := P.image (fun a => h-a)) (ne.image _) bdd
  funext x
  have inj : Set.InjOn (fun a => h-a) ↑P := fun a _ b _ eq => by dsimp only at eq; omega
  simp only [cv,sum_image inj,sub_sub_eq_add_sub]
  simpa only [rv,sub_add_eq_add_sub] using congrFun e x

lemma equallow (hh : 0 < h) (ne : A.Nonempty)
    (ha : ∀ a ∈ A, -a ∈ A ∧ 1000*|a| ≤ h)
    (hc : ∀ x ∈ C, 39*h ≤ 100*x ∧ 100*x ≤ 41*h)
    (g k : ℤ → ℝ) (zg : ∀ x, 1000*x ≤ 295*h → g x = 0)
    (zk : ∀ x, 1000*x ≤ 295*h → k x = 0)
    (e : rv (bag A C h) h g = cv (bag A C h) k) :
    ∀ x, 1000*x ≤ 680*h → g x = k x := by
  have sm : 1000 * A.min' ne ≤ h := by
    have := (ha _ (min'_mem A ne)).2
    have := le_abs_self (A.min' ne)
    omega
  intro x hx
  apply sub_eq_zero.mp
  refine low (f := fun y => g y - k y) (N := 680*h) ne sm ⟨0,?_⟩ ?_ x hx
  · intro y hy
    rw [zg y (by omega),zk y (by omega),sub_zero]
  intro y hy
  have vanish (u : ℤ → ℝ) (zu : ∀ z, 1000*z ≤ 295*h → u z = 0) :
      cv A u (y-h) = 0 := by
    apply sum_eq_zero
    intro a ma
    have := (ha _ ma).2
    have := neg_le_abs a
    exact zu _ (by omega)
  have left : rv C h g y = 0 := by
    apply sum_eq_zero
    intro b mb
    have := (hc _ mb).2
    exact zg _ (by omega)
  have right : cv C k y = 0 := by
    apply sum_eq_zero
    intro b mb
    have := (hc _ mb).1
    exact zk _ (by omega)
  have r := congrFun e y
  rw [decompR hh ha hc,decompC hh ha hc,vanish g zg,vanish k zk,left,right] at r
  simp at r
  unfold cv
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr r

lemma forbidden (hh : 0 < h) (hc : ∀ x ∈ C, 39*h ≤ 100*x ∧ 100*x ≤ 41*h)
    (he : ∀ x ∈ E, -l ≤ x ∧ x ≤ h+s+l)
    (avoid : ∀ t : ℤ, -l ≤ t → 10*t ≤ 3*h → t ∉ D →
      ∃ c ∈ C, (∀ a ∈ A, c+t-a ∉ E) ∧ (∀ b ∈ C, ∀ j ∈ D, c+t+b ≠ h+j))
    (hw : ∀ x, 0 ≤ w x) (off : ∀ x ∉ E, w x = 0)
    (loweq : ∀ x, 10*x ≤ 3*h → w x = turn (h+s) w x)
    (lowcross : ∀ x, 100*x ≤ 71*h →
      cv A w x + rv C h w x = cv A (turn (h+s) w) x + cv C (turn (h+s) w) x) :
    ∀ t, 10*t ≤ 3*h → t ∉ D → w t = 0 := by
  intro t0 ht0 nd0
  by_contra nonzero
  let bad := fun t : ℤ => 10*t ≤ 3*h ∧ t ∉ D ∧ w t ≠ 0
  have lower (t : ℤ) (m : bad t) : -l ≤ t :=
    (he t (by_contra fun n => m.2.2 (off t n))).1
  obtain ⟨t,mt,least⟩ := Int.exists_least_of_bdd (P := bad)
    ⟨-l,lower⟩ ⟨t0,ht0,nd0,nonzero⟩
  obtain ⟨c,mc,empty,skip⟩ := avoid t (lower t mt) mt.1 mt.2.1
  have cut := mt.1
  have upper := (hc c mc).2
  have left : cv A w (c+t) = 0 := sum_eq_zero fun a ma => off _ (empty a ma)
  have rest : rv C h w (c+t) = 0 := by
    apply sum_eq_zero
    intro b mb
    have := (hc b mb).2
    have lt : c+t-h+b < t := by omega
    have n : c+t-h+b ∉ D := fun u => skip b mb _ u (by omega)
    by_contra ne
    exact lt.not_ge (least _ ⟨by omega,n,ne⟩)
  have eq := lowcross (c+t) (by omega)
  apply mt.2.2
  refine le_antisymm ?_ (hw _)
  calc
    w t = turn (h+s) w (c+t-c) := by rw [show c+t-c = t by omega,loweq t cut]
    _ ≤ cv C (turn (h+s) w) (c+t) :=
      single_le_sum (f := fun b => turn (h+s) w (c+t-b)) (fun _ _ => hw _) mc
    _ ≤ cv A (turn (h+s) w) (c+t) + cv C (turn (h+s) w) (c+t) :=
      le_add_of_nonneg_left (sum_nonneg fun _ _ => hw _)
    _ = 0 := by rw [← eq,left,rest,add_zero]

lemma early (hh : 0 < h) (hs : 0 < s) (hl : 0 ≤ l)
    (sl : 100*s ≤ 3*h) (ll : 100*l ≤ 3*h)
    (ne : A.Nonempty) (ha : ∀ a ∈ A, -a ∈ A ∧ 1000*|a| ≤ h)
    (hc : ∀ x ∈ C, 39*h ≤ 100*x ∧ 100*x ≤ 41*h)
    (he : ∀ x ∈ E, -l ≤ x ∧ x ≤ h+s+l) (off : ∀ x ∉ E, w x = 0)
    (e : rv (bag A C h) h w = cv (bag A C h) (turn (h+s) w)) :
    (∀ x, 10*x ≤ 3*h → w x = turn (h+s) w x) ∧
    (∀ x, 100*x ≤ 71*h → cv A w x + rv C h w x =
      cv A (turn (h+s) w) x + cv C (turn (h+s) w) x) ∧
    (∀ x, 100*x ≤ 35*h → cv A w x = cv A (turn (h+s) w) x) := by
  let r := turn (h+s) w
  have vanish (x : ℤ) (hx : x < -l) : w x = 0 ∧ r x = 0 := by
    constructor
    · exact off x (fun hm => (not_le.mpr hx) (he x hm).1)
    · exact off (h+s-x) (fun hm => by have := (he _ hm).2; omega)
  have mid (x : ℤ) (hx : 100*x ≤ 71*h) :
      cv A w x + rv C h w x = cv A r x + cv C r x := by
    have tail : cv A w (x-h) = 0 ∧ cv A r (x-h) = 0 := by
      have bound (a : ℤ) (m : a ∈ A) : x-h-a < -l := by
        have := (ha a m).2
        have := neg_le_abs a
        omega
      exact ⟨sum_eq_zero fun a m => (vanish _ (bound a m)).1,
        sum_eq_zero fun a m => (vanish _ (bound a m)).2⟩
    have ex : rv (bag A C h) h w x = cv (bag A C h) r x := congrFun e x
    rwa [decompR hh ha hc, decompC hh ha hc, tail.1, tail.2, add_zero, add_zero] at ex
  have first (x : ℤ) (hx : 100*x ≤ 35*h) : cv A w x = cv A r x := by
    have hR : rv C h w x = 0 := by
      apply sum_eq_zero
      intro b m
      have := (hc b m).2
      exact (vanish _ (by omega)).1
    have hS : cv C r x = 0 := by
      apply sum_eq_zero
      intro b m
      have := (hc b m).1
      exact (vanish _ (by omega)).2
    have hm := mid x (by omega)
    rwa [hR, hS, add_zero, add_zero] at hm
  refine ⟨?_, mid, first⟩
  have hm : 1000 * A.min' ne ≤ h := by
    have := (ha _ (min'_mem A ne)).2
    have := le_abs_self (A.min' ne)
    omega
  intro x hx
  apply sub_eq_zero.mp
  refine low (N := 300*h) (f := fun y => w y - r y)
    ne hm ⟨-(s+2*l),fun y hy => ?_⟩ ?_ x (by omega)
  · obtain ⟨h₁,h₂⟩ := vanish y (by omega)
    exact sub_eq_zero.mpr (h₁.trans h₂.symm)
  · intro y hy
    unfold cv
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (first y (by omega))

lemma tails (hh : 0 < h) (hs : 0 < s) (sl : 100*s ≤ 3*h)
    (ha : ∀ a ∈ A, -a ∈ A ∧ 1000*|a| ≤ h)
    (hc : ∀ x ∈ C, 39*h ≤ 100*x ∧ 100*x ≤ 41*h)
    (hd : ∀ j ∈ D, -h ≤ 100*j ∧ 100*j ≤ 5*h ∧ s-j ∈ D)
    (off : ∀ x ∉ D, v x = 0)
    (wv : ∀ x, 10*x ≤ 3*h → w x = v x)
    (tv : ∀ x, 10*x ≤ 3*h → turn (h+s) w x = v x)
    (stage : ∀ x, 100*x ≤ 35*h → cv A w x = cv A (turn (h+s) w) x) :
    let g := cv A w - cv (bag A C h) v
    let k := cv A (turn (h+s) w) - rv (bag A C h) h v
    (∀ x, 1000*x ≤ 295*h → g x = 0) ∧
    (∀ x, 1000*x ≤ 295*h → k x = 0) ∧
    (∀ x, 680*h < 1000*x → g x = k x) := by
  have bounds (a : ℤ) (m : a ∈ A) : -h ≤ 1000*a ∧ 1000*a ≤ h := by
    have := (ha a m).2
    have := le_abs_self a
    have := neg_le_abs a
    omega
  have outside (x : ℤ) (hx : 1000*x ≤ 295*h ∨ 680*h < 1000*x) :
      cv C v x = 0 ∧ rv C h v x = 0 := by
    constructor
    · apply sum_eq_zero
      intro b m
      apply off
      intro mb
      have := hc b m
      have := hd _ mb
      omega
    · apply sum_eq_zero
      intro b m
      apply off
      intro mb
      have := hc b m
      have := hd _ mb
      omega
  have shift (x : ℤ) (hx : 1000*x ≤ 295*h) : cv A v (x-h) = 0 := by
    apply sum_eq_zero
    intro a ma
    apply off
    intro m
    have := hd _ m
    have := bounds a ma
    omega
  have front (f : ℤ → ℝ) (hf : ∀ x, 10*x ≤ 3*h → f x = v x)
      (x : ℤ) (hx : 1000*x ≤ 295*h) : cv A f x = cv A v x := by
    apply sum_congr rfl
    intro a ma
    have := bounds a ma
    exact hf _ (by omega)
  intro g k
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change cv A w x - cv (bag A C h) v x = 0
    rw [decompC hh ha hc, (outside x (.inl hx)).1, shift x hx, front w wv x hx]
    simp
  · intro x hx
    change cv A (turn (h+s) w) x - rv (bag A C h) h v x = 0
    rw [decompR hh ha hc, (outside x (.inl hx)).2, shift x hx, front _ tv x hx]
    simp
  · intro x hx
    have late : cv A w x = cv A (turn (h+s) w) x := by
      have adj := stage (h+s-x) (by omega)
      rw [revA ha] at adj ⊢
      simpa only [turn,sub_sub_cancel] using adj.symm
    change cv A w x - cv (bag A C h) v x =
      cv A (turn (h+s) w) x - rv (bag A C h) h v x
    rw [decompC hh ha hc, decompR hh ha hc, (outside x (.inr hx)).1,
      (outside x (.inr hx)).2, late]

lemma back (P : Finset ℤ) (h s : ℤ) (ne : A.Nonempty)
    (ha : ∀ a ∈ A, -a ∈ A ∧ 1000*|a| ≤ h) (off : ∀ x ∉ E, w x = 0)
    (vs : turn s v = v) (e : cv A w = cv P v) :
    rv P h w = cv P (turn (h+s) w) := by
  apply cancel ne
  · let S := insert 0 (P.biUnion fun p => E.biUnion fun y => ({y+h-p, h+s+p-y} : Finset ℤ))
    have hn : S.Nonempty := ⟨0, mem_insert_self _ _⟩
    refine ⟨S.min' hn, ?_⟩
    intro x hx
    have out : x ∉ S := fun m => (not_le.mpr hx) (min'_le S x m)
    apply sum_congr rfl
    intro p hp
    unfold turn
    have l : x-h+p ∉ E := by
      intro hy
      apply out
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr
        ⟨_,hy,mem_insert.mpr (Or.inl (by omega))⟩⟩)
    have r : h+s-(x-p) ∉ E := by
      intro hy
      apply out
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr
        ⟨_,hy,mem_insert.mpr (Or.inr (mem_singleton.mpr (by omega)))⟩⟩)
    exact (off _ l).trans (off _ r).symm
  · rw [comm, cc A P, revA ha, e, reflect P h s, vs, comm P P]

lemma solution (ne : A.Nonempty) (nc : C.Nonempty) (hh : 0 < h) (hs : 0 < s) (sl : 100*s ≤ 3*h)
    (ha : ∀ a ∈ A, -a ∈ A ∧ 1000*|a| ≤ h)
    (hc : ∀ x ∈ C, 39*h ≤ 100*x ∧ 100*x ≤ 41*h)
    (hd : ∀ j ∈ D, -h ≤ 100*j ∧ 100*j ≤ 5*h ∧ s-j ∈ D)
    (off : ∀ x ∉ D, v x = 0)
    (wv : ∀ x, 10*x ≤ 3*h → w x = v x)
    (tv : ∀ x, 10*x ≤ 3*h → turn (h+s) w x = v x)
    (stage : ∀ x, 100*x ≤ 35*h → cv A w x = cv A (turn (h+s) w) x)
    (e : rv (bag A C h) h w = cv (bag A C h) (turn (h+s) w)) :
    cv A w = cv (bag A C h) v ∧ turn s v = v := by
  let P := bag A C h
  let g := cv A w - cv P v
  let k := cv A (turn (h+s) w) - rv P h v
  obtain ⟨zg,zk,big⟩ := tails hh hs sl ha hc hd off wv tv stage
  have link : rv P h g = cv P k := by
    funext x
    dsimp only [g,k]
    rw [rsub,csub,← comm A P,← comm P P]
    change cv A (rv (bag A C h) h w) x - _ = _
    rw [e,cc A]
  have eq : g = k := by
    have small := equallow hh ne ha hc g k zg zk link
    funext x
    exact (le_or_gt (1000*x) (680*h)).elim (small x) (big x)
  have zero : g = 0 := by
    apply sep nc hc hh ⟨0,fun x hx => zg x (by omega)⟩
    rw [← eq] at link
    funext x
    have r := congrFun link x
    dsimp only [P] at r
    rw [decompR hh ha hc, decompC hh ha hc] at r
    exact add_left_cancel r
  have first : cv A w = cv P v := sub_eq_zero.mp zero
  have second : cv A (turn (h+s) w) = rv P h v := sub_eq_zero.mp (eq.symm.trans zero)
  refine ⟨first, ?_⟩
  rw [revA ha, first, reflect P h s] at second
  have p : P.Nonempty := by
    obtain ⟨c,m⟩ := nc
    exact ⟨c,mem_union_right _ m⟩
  apply rrCancel p _ second
  refine ⟨-h, ?_⟩
  intro x hx
  unfold turn
  rw [off (s-x) (fun m => by have := hd _ m; omega),
    off x (fun m => by have := hd _ m; omega)]

end
end CrossGC
open CrossGC

theorem Conjectures.TriangleLogSaving.Gc04 : (open scoped Classical in
∀ h s l : ℤ, 0 < h → 0 < s → 0 ≤ l → 100*s ≤ 3*h → 100*l ≤ 3*h →
∀ A C E D : Finset ℤ, A.Nonempty →
 (∀ a ∈ A, -a ∈ A ∧ 1000*|a| ≤ h) →
 (∀ x ∈ C, 39*h ≤ 100*x ∧ 100*x ≤ 41*h) →
 (∀ x ∈ E, -l ≤ x ∧ x ≤ h+s+l) →
 (∀ j ∈ D, -h ≤ 100*j ∧ 100*j ≤ 5*h ∧ s-j ∈ D) →
 C.Nonempty →
let P := A ∪ (A.image fun x => h+x) ∪ C
let Q := P.image fun p => p+s
Disjoint P Q → Disjoint (P ∪ Q) E →
 (∀ t : ℤ, -l ≤ t → 10*t ≤ 3*h → t ∉ D →
    ∃ c ∈ C, (∀ a ∈ A, c+t-a ∉ E) ∧ (∀ b ∈ C, ∀ j ∈ D, c+t+b ≠ h+j)) →
∀ w : ℤ → ℝ, (∀ x, 0 ≤ w x) → (∀ x ∉ E, w x = 0) →
((∀ d : ℤ, 0 < d →
   (∑ p ∈ P, (w (p+d) + w (p-d))) = (∑ q ∈ Q, (w (q+d) + w (q-d)))) ↔
 ∃ v : ℤ → ℝ, (∀ j ∈ D, 0 ≤ v j ∧ v j = v (s-j)) ∧ (∀ j ∉ D, v j = 0) ∧
  ∀ x : ℤ, (∑ a ∈ A, w (x-a)) = ∑ p ∈ P, v (x-p))) := by
  intro h s l hh hs hl sl ll A C E D ne ha hc he hd nc P Q _ hp avoid w hw off
  refine (dist_eq P E h s hs w off hp).trans ?_
  constructor
  · intro e
    obtain ⟨wl,cross,stage⟩ := early hh hs hl sl ll ne ha hc he off e
    have z := forbidden hh hc he avoid hw off wl cross
    let v := fun x => if x ∈ D then w x else 0
    have vn : ∀ x ∉ D, v x = 0 := fun x hx => ite_eq_right hx
    have wv : ∀ x, 10*x ≤ 3*h → w x = v x := by
      intro x hx
      by_cases h : x ∈ D
      · exact (ite_eq_left h).symm
      · exact (z x hx h).trans (vn x h).symm
    have tv : ∀ x, 10*x ≤ 3*h → turn (h+s) w x = v x :=
      fun x hx => (wl x hx).symm.trans (wv x hx)
    obtain ⟨hit,vs⟩ := solution ne nc hh hs sl ha hc hd vn wv tv stage e
    refine ⟨v,fun j hj => ⟨?_,(congrFun vs j).symm⟩,vn,congrFun hit⟩
    simpa [v,hj] using hw j
  · rintro ⟨v,hv,vn,hit⟩
    refine back P h s ne ha off ?_ (funext hit)
    funext x
    change v (s-x) = v x
    by_cases m : x ∈ D
    · exact (hv x m).2.symm
    · rw [vn x m,vn (s-x) (fun y => m (by simpa using (hd _ y).2.2))]
