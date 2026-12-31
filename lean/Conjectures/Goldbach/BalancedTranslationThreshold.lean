import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Module.Basic

section
open Finset
open scoped Classical

namespace QuotaMoves

variable {ι G : Type*} [AddCommGroup G] {s t : Finset ι}
variable {p : ι → G} {g : ι → ℤ} {i : ι}

structure Atom (p : ι → G) (s : Finset ι) : Prop where
  nonempty : s.Nonempty
  zero : ∑ i ∈ s, p i = 0
  least : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, p i) = 0 → t = s

theorem smaller (h : t ⊆ s) (e : t.Nonempty) : (s \ t).card < s.card := by
  rw [card_sdiff_of_subset h]
  have a := card_le_card h
  have b := card_pos.mpr e
  omega

theorem remove_zero (h : t ⊆ s) (a : ∑ i ∈ s, p i = 0) (b : ∑ i ∈ t, p i = 0) :
    ∑ i ∈ s \ t, p i = 0 := by
  simpa only [a,b,add_zero] using (sum_sdiff (f := p) h)

theorem marked (z : ∑ j ∈ s, p j = 0) (hi : i ∈ s) :
    ∃ t ⊆ s, i ∈ t ∧ Atom p t := by
  let F := s.powerset.filter fun u => i ∈ u ∧ (∑ j ∈ u, p j) = 0
  have mem : ∀ u, u ∈ F ↔ u ⊆ s ∧ i ∈ u ∧ (∑ j ∈ u, p j) = 0 := by
    intro u
    simp only [F,mem_filter,mem_powerset]
  obtain ⟨u,hu,small⟩ := exists_min_image F Finset.card
    ⟨s,(mem s).mpr ⟨Subset.rfl,hi,z⟩⟩
  obtain ⟨h,atI,zu⟩ := (mem u).mp hu
  refine ⟨u,h,atI,⟨i,atI⟩,zu,?_⟩
  intro v hv ne zv
  by_cases inside : i ∈ v
  · exact eq_of_subset_of_card_le hv (small _ ((mem v).mpr ⟨hv.trans h,inside,zv⟩))
  · have hs := small _ ((mem (u \ v)).mpr
      ⟨sdiff_subset.trans h,mem_sdiff.mpr ⟨atI,inside⟩,remove_zero hv zu zv⟩)
    exact ((smaller hv ne).not_ge hs).elim

theorem profitable (z : ∑ j ∈ s, p j = 0) (pos : 0 < ∑ j ∈ s, g j) :
    ∃ t ⊆ s, Atom p t ∧ 0 < ∑ j ∈ t, g j := by
  let F := s.powerset.filter fun u => (∑ j ∈ u, p j) = 0 ∧ 0 < ∑ j ∈ u, g j
  have mem : ∀ u, u ∈ F ↔ u ⊆ s ∧ (∑ j ∈ u, p j) = 0 ∧ 0 < ∑ j ∈ u, g j := by
    intro u
    simp only [F,mem_filter,mem_powerset]
  obtain ⟨u,hu,small⟩ := exists_min_image F Finset.card
    ⟨s,(mem s).mpr ⟨Subset.rfl,z,pos⟩⟩
  obtain ⟨h,zu,hg⟩ := (mem u).mp hu
  have ne : u.Nonempty := by
    rcases u.eq_empty_or_nonempty with e|e
    · simp [e] at hg
    · exact e
  refine ⟨u,h,⟨ne,zu,?_⟩,hg⟩
  intro v hv nv zv
  by_cases good : 0 < ∑ j ∈ v, g j
  · exact eq_of_subset_of_card_le hv (small _ ((mem v).mpr ⟨hv.trans h,zv,good⟩))
  · have add := sum_sdiff (f := g) hv
    have hs := small _ ((mem (u \ v)).mpr
      ⟨sdiff_subset.trans h,remove_zero hv zu zv,by omega⟩)
    exact ((smaller hv nv).not_ge hs).elim

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

namespace Tail

variable {ι G Q : Type} [AddCommGroup G] [AddCommGroup Q]
variable {w : G →+ ℤ} {f : ι → G} {π : G →+ Q} {g : G}
variable {s t u : Finset ι} {c k : ℤ} {d : ℕ}

structure Axis (w : G →+ ℤ) (g : G) (π : G →+ Q) : Prop where
  pos : 0 < w g
  kernel : ∀ z, π z = 0 ↔ ∃ j : ℤ, z = j • g

structure Span (f : ι → G) (s : Finset ι) (g : G) (c : ℤ) : Prop where
  nonneg : 0 ≤ c
  total : (∑ i ∈ s, f i) = c • g
  fill : ∀ j : ℤ, 0 ≤ j → j ≤ c → ∃ t ⊆ s, (∑ i ∈ t, f i) = j • g

theorem Axis.vanish (a : Axis w g π) : π g = 0 :=
  (a.kernel g).mpr ⟨1,(one_zsmul g).symm⟩

theorem Span.weight (h : Span f s g c) (w : G →+ ℤ) :
    ∑ i ∈ s, w (f i) = c*w g := by
  rw [← map_sum,h.total,map_zsmul,zsmul_eq_mul,Int.cast_id]

theorem Span.uniform (h : ∀ i ∈ s, f i = g) : Span f s g s.card := by
  have part (t : Finset ι) (sub : t ⊆ s) : (∑ i ∈ t, f i) = (t.card:ℤ) • g := by
    rw [sum_congr rfl (fun i hi => h i (sub hi)),sum_const,natCast_zsmul]
  refine ⟨by omega,part _ Subset.rfl,?_⟩
  intro j lo hi
  obtain ⟨t,sub,size⟩ := exists_subset_card_eq (show j.toNat ≤ s.card by omega)
  exact ⟨t,sub,by rw [part t sub,size,Int.toNat_of_nonneg lo]⟩

theorem Span.extend (h : Span f s g c) (dis : Disjoint s t) (e : (∑ i ∈ t, f i) = k • g)
    (lo : 0 < k) (hi : k ≤ c+1) : Span f (s ∪ t) g (c+k) := by
  have := h.nonneg
  refine ⟨by omega,by rw [sum_union dis,h.total,e,add_smul],?_⟩
  intro j j0 top
  by_cases small : j ≤ c
  · obtain ⟨u,sub,z⟩ := h.fill j j0 small
    exact ⟨u,sub.trans subset_union_left,z⟩
  obtain ⟨u,sub,z⟩ := h.fill (j-k) (by omega) (by omega)
  refine ⟨u ∪ t,union_subset_union sub Subset.rfl,?_⟩
  rw [sum_union (disjoint_of_subset_left sub dis),z,e,← add_smul,sub_add_cancel]

theorem Axis.coeff (a : Axis w g π) (z : (∑ i ∈ t, π (f i)) = 0)
    (lo : 0 < ∑ i ∈ t, w (f i)) (hi : (∑ i ∈ t, w (f i)) ≤ (c+1)*w g) :
    ∃ k : ℤ, (∑ i ∈ t, f i) = k • g ∧ 0 < k ∧ k ≤ c+1 := by
  rw [← map_sum] at z
  obtain ⟨k,e⟩ := (a.kernel _).mp z
  rw [← map_sum,e,map_zsmul,zsmul_eq_mul,Int.cast_id] at lo hi
  exact ⟨k,e,(mul_pos_iff_of_pos_right a.pos).mp lo,(mul_le_mul_iff_left₀ a.pos).mp hi⟩

theorem Span.forbid (h : Span f t g c) (a : Axis w g π) (atom : Atom f s)
    (sub : t ⊆ s) (out : u ⊆ s \ t) (miss : ¬s \ t ⊆ u)
    (z : (∑ i ∈ u, π (f i)) = 0)
    (lo : -(c*w g) ≤ ∑ i ∈ u, w (f i)) (hi : (∑ i ∈ u, w (f i)) < 0) : False := by
  rw [← map_sum] at z
  obtain ⟨j,e⟩ := (a.kernel _).mp z
  rw [← map_sum,e,map_zsmul,zsmul_eq_mul,Int.cast_id] at lo hi
  have pos := a.pos
  have jl := (mul_le_mul_iff_left₀ pos).mp (show -c*w g ≤ j*w g by rwa [neg_mul])
  have ju : j < 0 := (mul_lt_mul_iff_left₀ pos).mp (by rwa [zero_mul])
  obtain ⟨v,vt,ev⟩ := h.fill (-j) (by omega) (by omega)
  have dis := disjoint_of_subset_right vt (disjoint_of_subset_left out sdiff_disjoint)
  have ne : u.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro empty
    have bad := congrArg w e
    rw [empty,sum_empty,map_zero,map_zsmul,zsmul_eq_mul,Int.cast_id] at bad
    omega
  have full := atom.least (u ∪ v) (union_subset (out.trans sdiff_subset) (vt.trans sub))
    (ne.mono subset_union_left) (by rw [sum_union dis,e,ev,neg_smul,add_neg_cancel])
  apply miss
  intro i hi
  exact (mem_union.mp (show i ∈ u ∪ v by rw [full]; exact (mem_sdiff.mp hi).1)).resolve_right
    (fun hv => (mem_sdiff.mp hi).2 (vt hv))

end Tail

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves.Fiber

noncomputable section

variable {ι G Q : Type} [AddCommGroup G] [AddCommGroup Q]
variable {f : ι → G} {π : G →+ Q} {w : G →+ ℤ}
variable {s r t u v : Finset ι}

def flip (r t : Finset ι) : Finset ι := (r \ t) ∪ (t \ r)

def change (f : ι → G) (r : Finset ι) (i : ι) : G :=
  if i ∈ r then -f i else f i

theorem flip_sub (rs : r ⊆ s) (ts : t ⊆ s) : flip r t ⊆ s :=
  union_subset (sdiff_subset.trans rs) (sdiff_subset.trans ts)

theorem flip_back (r t : Finset ι) : flip r (flip r t) = t := by
  ext i
  simp only [flip,mem_union,mem_sdiff]
  tauto

theorem flip_value (f : ι → G) (r t : Finset ι) :
    (∑ i ∈ flip r t, f i) = (∑ i ∈ r, f i) + ∑ i ∈ t, change f r i := by
  have dis : Disjoint (r \ t) (t \ r) :=
    disjoint_of_subset_right sdiff_subset sdiff_disjoint
  have e : t \ (t ∩ r) = t \ r := by ext; simp only [mem_sdiff,mem_inter]; tauto
  have a : r \ (t ∩ r) = r \ t := by ext; simp only [mem_sdiff,mem_inter]; tauto
  have one := sum_sdiff (f := change f r) (show t ∩ r ⊆ t from inter_subset_left)
  have two := sum_sdiff (f := f) (show t ∩ r ⊆ r from inter_subset_right)
  rw [e] at one
  rw [a] at two
  have pos : (∑ i ∈ t \ r, change f r i) = ∑ i ∈ t \ r, f i :=
    sum_congr rfl (fun i hi => ite_eq_right (mem_sdiff.mp hi).2)
  have neg : (∑ i ∈ t ∩ r, change f r i) = -(∑ i ∈ t ∩ r, f i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun i hi => ite_eq_left (mem_inter.mp hi).2)
  rw [flip,sum_union dis,← one,← two,pos,neg]
  abel

theorem flip_between (f : ι → G) (r t : Finset ι) :
    (∑ i ∈ flip r t, change f r i) = (∑ i ∈ t, f i) - ∑ i ∈ r, f i := by
  have e := flip_value f r (flip r t)
  rw [flip_back] at e
  exact eq_sub_iff_add_eq.mpr (by rw [add_comm,← e])

theorem flip_gain (rs : r ⊆ s) (ts : t ⊆ s)
    (same : π (∑ i ∈ t, f i) = π (∑ i ∈ r, f i))
    (more : w (∑ i ∈ r, f i) < w (∑ i ∈ t, f i)) :
    ∃ u ⊆ s, Atom (fun i => π (change f r i)) u ∧ 0 < w (∑ i ∈ u, change f r i) := by
  have z : (∑ i ∈ flip r t, π (change f r i)) = 0 := by
    rw [← map_sum,flip_between,map_sub,same,sub_self]
  have pos : 0 < ∑ i ∈ flip r t, w (change f r i) := by
    rw [← map_sum,flip_between,map_sub]
    omega
  obtain ⟨u,hu,b,up⟩ := profitable z pos
  rw [← map_sum] at up
  exact ⟨u,hu.trans (flip_sub rs ts),b,up⟩

theorem flip_only (a : Atom (fun i => π (change f r i)) s)
    (rs : r ⊆ s) (ts : t ⊆ s)
    (same : π (∑ i ∈ t, f i) = π (∑ i ∈ r, f i)) :
    t = r ∨ t = flip r s := by
  have z : (∑ i ∈ flip r t, π (change f r i)) = 0 := by
    rw [← map_sum,flip_between,map_sub,same,sub_self]
  rcases (flip r t).eq_empty_or_nonempty with h|h
  · left
    calc
      t = flip r (flip r t) := (flip_back ..).symm
      _ = r := by rw [h]; simp [flip]
  · right
    exact (flip_back r t).symm.trans (congrArg (flip r) (a.least _ (flip_sub rs ts) h z))

theorem change_restrict (f : ι → G) (r s : Finset ι) (sub : u ⊆ s) :
    (∑ i ∈ u, change f (s ∩ r) i) = ∑ i ∈ u, change f r i := by
  exact sum_congr rfl fun i hi => by simp [change,sub hi]

theorem restrict_atom (a : Atom (fun i => π (change f r i)) s) :
    Atom (fun i => π (change f (s ∩ r) i)) s := by
  refine ⟨a.nonempty,?_,?_⟩
  · rw [← map_sum,change_restrict f r s Subset.rfl,map_sum]
    exact a.zero
  intro t ts ne z
  rw [← map_sum,change_restrict f r s ts,map_sum] at z
  exact a.least t ts ne z

end

end QuotaMoves.Fiber
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail

namespace QuotaMoves.Fiber

noncomputable section

variable {ι G Q : Type} [AddCommGroup G] [AddCommGroup Q]
variable {f : ι → G} {π : G →+ Q} {w : G →+ ℤ} {g : G}
variable {s t : Finset ι} {c : ℤ}

def Bound (f : ι → G) (s : Finset ι) (w : G →+ ℤ) (π : G →+ Q) (M : ℤ) : Prop :=
  ∀ t ⊆ s, ∀ r ⊆ t, Atom (fun i => π (change f r i)) t →
    w (∑ i ∈ t, change f r i) ≤ M

def Bridge (f : ι → G) (t : Finset ι) (w : G →+ ℤ) (π : G →+ Q) (g : G) (c : ℤ) : Prop :=
  ∀ u ⊆ t, ∀ v ⊆ t, ∀ y : G, π (∑ i ∈ u, f i) = π y → π (∑ i ∈ v, f i) = π y →
    w (∑ i ∈ u, f i) ≤ w y → w y ≤ w (∑ i ∈ v, f i) + c*w g →
    ∃ b ⊆ t, ∃ j : ℤ, 0 ≤ j ∧ j ≤ c ∧ (∑ i ∈ b, f i) + j • g = y

theorem offset {a b : G} (ax : Axis w g π) (same : π a = π b) (lo : w a ≤ w b) :
    ∃ j : ℤ, 0 ≤ j ∧ a + j • g = b ∧ w a + j*w g = w b := by
  obtain ⟨j,e⟩ := (ax.kernel (b-a)).mp (by rw [map_sub,same,sub_self])
  have h : w a + j*w g = w b := by
    have := congrArg w e
    rw [map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id] at this
    omega
  refine ⟨j,(mul_nonneg_iff_of_pos_right ax.pos).mp (by omega),?_,h⟩
  rw [← e]; abel

theorem Bound.bridge (b : Bound f s w π ((c+1)*w g)) (ax : Axis w g π)
    (ts : t ⊆ s) : Bridge f t w π g c := by
  intro u ut v vt y uy vy ul vh
  let D := t.powerset.filter fun r => π (∑ i ∈ r, f i) = π y ∧ w (∑ i ∈ r, f i) ≤ w y
  have mem (r : Finset ι) : r ∈ D ↔
      r ⊆ t ∧ π (∑ i ∈ r, f i) = π y ∧ w (∑ i ∈ r, f i) ≤ w y := by
    simp only [D,mem_filter,mem_powerset]
  obtain ⟨r,hr,best⟩ := exists_max_image D (fun r => w (∑ i ∈ r, f i))
    ⟨u,(mem u).mpr ⟨ut,uy,ul⟩⟩
  obtain ⟨rt,ry,rl⟩ := (mem r).mp hr
  obtain ⟨j,lo,e,val⟩ := offset ax ry rl
  refine ⟨r,rt,j,lo,?_,e⟩
  by_contra! bad
  have up := mul_le_mul_of_nonneg_right (show c+1 ≤ j by omega) ax.pos.le
  rw [add_mul,one_mul] at up
  have pos := ax.pos
  obtain ⟨a,at',atom,more⟩ := flip_gain rt vt (vy.trans ry.symm)
    (show w (∑ i ∈ r, f i) < w (∑ i ∈ v, f i) by omega)
  have jump := b a (at'.trans ts) (a ∩ r) inter_subset_left (restrict_atom atom)
  rw [change_restrict f r a Subset.rfl,add_mul,one_mul] at jump
  have z := atom.zero
  rw [← map_sum] at z
  have h := best (flip r a) ((mem _).mpr ⟨flip_sub rt at',
    by rw [flip_value,map_add,ry,z,add_zero],by rw [flip_value,map_add]; omega⟩)
  rw [flip_value,map_add] at h
  omega

theorem necessary (ax : Axis w g π) (hc : 0 ≤ c)
    (every : ∀ t ⊆ s, Bridge f t w π g c) : Bound f s w π ((c+1)*w g) := by
  intro t ts r rt atom
  by_contra! big
  let y := (∑ i ∈ r, f i) + (c+1) • g
  have same : π (∑ i ∈ r, f i) = π y := by
    dsimp only [y]
    rw [map_add,map_zsmul,ax.vanish,smul_zero,add_zero]
  have gain : w y = w (∑ i ∈ r, f i) + (c+1)*w g := by
    dsimp only [y]
    rw [map_add,map_zsmul,zsmul_eq_mul,Int.cast_id]
  have zero := atom.zero
  rw [← map_sum] at zero
  have cn := mul_nonneg hc ax.pos.le
  have pos := ax.pos
  rw [add_mul,one_mul] at big gain
  obtain ⟨b,bt,j,j0,le,hit⟩ := every t ts r rt (flip r t) (flip_sub rt Subset.rfl) y
    same (by rw [flip_value,map_add,zero,add_zero,same]) (by omega)
    (by rw [flip_value,map_add w _ (∑ i ∈ t, change f r i)]; omega)
  have proj := congrArg π hit
  rw [map_add,map_zsmul,ax.vanish,smul_zero,add_zero,← same] at proj
  have val := congrArg w hit
  rw [map_add,map_zsmul,zsmul_eq_mul,Int.cast_id] at val
  rcases flip_only atom rt bt proj with e|e
  · rw [e] at val
    have := mul_le_mul_of_nonneg_right le pos.le
    omega
  · rw [e,flip_value,map_add] at val
    have := mul_nonneg j0 pos.le
    omega

theorem bridge_iff (ax : Axis w g π) (hc : 0 ≤ c) :
    (∀ t ⊆ s, Bridge f t w π g c) ↔ Bound f s w π ((c+1)*w g) :=
  ⟨necessary ax hc,fun b _ ts => b.bridge ax ts⟩

end

end QuotaMoves.Fiber
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail

namespace QuotaMoves.Fiber

noncomputable section

variable {ι G Q : Type} [AddCommGroup G] [AddCommGroup Q]
variable {f : ι → G} {π : G →+ Q} {w : G →+ ℤ} {g y : G}
variable {s t b r : Finset ι}

def Hit (f : ι → G) (s : Finset ι) (y : G) : Prop :=
  ∃ t ⊆ s, (∑ i ∈ t, f i) = y

def Below (f : ι → G) (s : Finset ι) (w : G →+ ℤ) (π : G →+ Q) (y : G) : Prop :=
  ∃ t ⊆ s, π (∑ i ∈ t, f i) = π y ∧ w (∑ i ∈ t, f i) ≤ w y

def Full (f : ι → G) (s : Finset ι) (w : G →+ ℤ) (π : G →+ Q) : Prop :=
  ∀ y, Below f s w π y → Below f s w π ((∑ i ∈ s, f i) - y) → Hit f s y

theorem Hit.below (h : Hit f s y) (w : G →+ ℤ) (π : G →+ Q) : Below f s w π y := by
  obtain ⟨u,us,rfl⟩ := h
  exact ⟨u,us,rfl,le_rfl⟩

theorem rest {u : Finset ι} (sub : u ⊆ s) (f : ι → G) :
    (∑ i ∈ s \ u, f i) = (∑ i ∈ s, f i) - ∑ i ∈ u, f i :=
  eq_sub_iff_add_eq.mpr (sum_sdiff sub)

theorem Hit.complement (h : Hit f s y) : Hit f s ((∑ i ∈ s, f i) - y) := by
  obtain ⟨u,us,rfl⟩ := h
  exact ⟨s \ u,sdiff_subset,rest us f⟩

theorem Full.iff (h : Full f s w π) (y : G) :
    Hit f s y ↔ Below f s w π y ∧ Below f s w π ((∑ i ∈ s, f i) - y) :=
  ⟨fun e => ⟨e.below w π,e.complement.below w π⟩,fun e => h _ e.1 e.2⟩

theorem copies_value (same : ∀ i ∈ b, f i = g) :
    (∑ i ∈ b, f i) = (b.card:ℤ) • g := by
  rw [sum_congr rfl (fun i hi => same i hi),sum_const,natCast_zsmul]

theorem Hit.split (h : Hit f (t ∪ b) y) (same : ∀ i ∈ b, f i = g) :
    ∃ u ⊆ t, ∃ j : ℤ, 0 ≤ j ∧ j ≤ b.card ∧ (∑ i ∈ u, f i) + j • g = y := by
  obtain ⟨r,rs,rfl⟩ := h
  have small : r \ b ⊆ t := fun i hi =>
    (mem_union.mp (rs (mem_sdiff.mp hi).1)).resolve_right (mem_sdiff.mp hi).2
  have count := card_le_card (show r ∩ b ⊆ b from inter_subset_right)
  have total := sum_sdiff (f := f) (show r ∩ b ⊆ r from inter_subset_left)
  have eq : r \ (r ∩ b) = r \ b := by ext; simp only [mem_sdiff,mem_inter]; tauto
  rw [eq,copies_value (b := r ∩ b) (fun i hi => same i (mem_inter.mp hi).2)] at total
  exact ⟨_,small,_,by omega,by omega,total⟩

theorem Below.drop (h : Below f (t ∪ b) w π y) (ax : Axis w g π)
    (same : ∀ i ∈ b, f i = g) : Below f t w π y := by
  obtain ⟨r,rs,eq,le⟩ := h
  obtain ⟨u,ut,j,hj,_,e⟩ := Hit.split (show Hit f (t ∪ b) (∑ i ∈ r, f i) from ⟨r,rs,rfl⟩) same
  rw [← e,map_add,map_zsmul,ax.vanish,smul_zero,add_zero] at eq
  rw [← e,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id] at le
  have := mul_nonneg hj ax.pos.le
  exact ⟨u,ut,eq,by omega⟩

theorem Bridge.full (h : Bridge f t w π g b.card) (ax : Axis w g π)
    (same : ∀ i ∈ b, f i = g) (dis : Disjoint t b) : Full f (t ∪ b) w π := by
  intro y lo hi
  obtain ⟨u,ut,uy,low⟩ := lo.drop ax same
  obtain ⟨r,rt,ry,high⟩ := hi.drop ax same
  rw [sum_union dis,copies_value same,map_sub,map_add,map_zsmul,ax.vanish,smul_zero,add_zero] at ry
  rw [sum_union dis,copies_value same,map_sub,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id] at high
  obtain ⟨v,vt,k,hk,top,e⟩ := h u ut (t \ r) sdiff_subset y uy
    (by rw [rest rt,map_sub,ry,sub_sub_cancel]) low (by rw [rest rt,map_sub]; omega)
  obtain ⟨a,ab,ea⟩ := (Span.uniform same).fill k hk top
  exact ⟨v ∪ a,union_subset_union vt ab,by
    rw [sum_union (disjoint_of_subset_left vt (disjoint_of_subset_right ab dis)),ea,e]⟩

theorem Full.bridge (h : Full f (t ∪ b) w π) (ax : Axis w g π)
    (same : ∀ i ∈ b, f i = g) (dis : Disjoint t b) : Bridge f t w π g b.card := by
  intro u ut v vt y uy vy lo hi
  apply Hit.split _ same
  apply h y ⟨u,ut.trans subset_union_left,uy,lo⟩
  refine ⟨t \ v,sdiff_subset.trans subset_union_left,?_,?_⟩
  · rw [rest vt,sum_union dis,copies_value same,map_sub,map_sub,map_add,map_zsmul,
      ax.vanish,smul_zero,add_zero,vy]
  rw [rest vt,sum_union dis,copies_value same,map_sub,map_sub,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id]
  omega

theorem full_iff (ax : Axis w g π) (same : ∀ i ∈ b, f i = g) (dis : Disjoint s b) :
    (∀ t ⊆ s, Full f (t ∪ b) w π) ↔ Bound f s w π (((b.card:ℤ)+1)*w g) := by
  rw [← bridge_iff ax (Int.natCast_nonneg _)]
  exact ⟨fun h t ts => (h t ts).bridge ax same (disjoint_of_subset_left ts dis),
    fun h t ts => (h t ts).full ax same (disjoint_of_subset_left ts dis)⟩

end

end QuotaMoves.Fiber
end

section
open Finset
open scoped Classical
open QuotaMoves.Fiber QuotaMoves.Tail

namespace QuotaMoves.Transfer

noncomputable section

variable {ι G : Type} [AddCommGroup G] {f : ι → G} {s b : Finset ι}
variable {w : G →+ ℤ} {g y : G} {p L c : ℤ}

def Can (f : ι → G) (s : Finset ι) (g : G) (c : ℤ) (y : G) : Prop :=
  ∃ u ⊆ s, ∃ j : ℤ, 0 ≤ j ∧ j ≤ c ∧ (∑ i ∈ u, f i) + j • g = y

def total (f : ι → G) (s : Finset ι) (g : G) (c : ℤ) :=
  (∑ i ∈ s, f i) + c • g

def Allowed (f : ι → G) (s : Finset ι) (w : G →+ ℤ) (p : ℤ) : Prop :=
  ∀ i ∈ s, 0 < w (f i) ∧ w (f i) ≤ p

def Blocked (f : ι → G) (s : Finset ι) (g : G) (c : ℤ) : Prop :=
  ∀ u ⊆ s, ∀ j : ℤ, 0 < j → j ≤ c+1 → (∑ i ∈ u, f i) ≠ j • g

def Limit (w : G →+ ℤ) (p : ℤ) (g : G) (c L : ℤ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (f : ι → G), Allowed f s w p →
    Blocked f s g c → w (∑ i ∈ s, f i) < L + w g

def Stable (w : G →+ ℤ) (p : ℤ) (g : G) (c L : ℤ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (f : ι → G), Allowed f s w p →
    ∀ y : G, w y + L ≤ w (total f s g c) → (Can f s g c y ↔ Can f s g (c+1) y)

theorem hit_iff (same : ∀ i ∈ b, f i = g) (dis : Disjoint s b) :
    Hit f (s ∪ b) y ↔ Can f s g b.card y := by
  refine ⟨fun h => h.split same,?_⟩
  rintro ⟨u,us,j,lo,hi,e⟩
  obtain ⟨v,vb,eq⟩ := (Span.uniform same).fill j lo hi
  exact ⟨u ∪ v,union_subset_union us vb,by
    rw [sum_union (disjoint_of_subset_right vb (disjoint_of_subset_left us dis)),eq,e]⟩

theorem Can.complement (h : Can f s g c y) : Can f s g c (total f s g c - y) := by
  obtain ⟨u,us,j,lo,hi,e⟩ := h
  exact ⟨s \ u,sdiff_subset,c-j,by omega,by omega,by
    rw [rest us,sub_smul,total,← e]; abel⟩

theorem complement_iff : Can f s g c (total f s g c - y) ↔ Can f s g c y :=
  ⟨fun h => by simpa only [sub_sub_cancel] using h.complement,Can.complement⟩

theorem Blocked.not_old (h : Blocked f s g c) : ¬ Can f s g c ((c+1) • g) := by
  rintro ⟨u,us,j,lo,hi,e⟩
  apply h u us (c+1-j) (by omega) (by omega)
  rw [sub_smul,← e,add_sub_cancel_right]

theorem new_hit (hc : 0 ≤ c) : Can f s g (c+1) ((c+1) • g) :=
  ⟨∅,empty_subset _,c+1,by omega,le_rfl,by simp⟩

theorem Limit.stable (h : Limit w p g c L) : Stable w p g c L := by
  intro α t v ok z gap
  constructor
  · rintro ⟨u,ut,j,lo,hi,e⟩
    exact ⟨u,ut,j,lo,by omega,e⟩
  rintro ⟨u,ut,j,lo,hi,e⟩
  by_cases small : j ≤ c
  · exact ⟨u,ut,j,lo,small,e⟩
  have eq : j = c+1 := by omega
  subst j
  have can : ¬ Blocked v (t \ u) g c := by
    intro bad
    have lt := h α _ v (fun i hi => ok i (mem_sdiff.mp hi).1) bad
    rw [rest ut,map_sub] at lt
    rw [← e,total,add_smul,one_smul,map_add,map_add,map_add] at gap
    omega
  unfold Blocked at can
  push Not at can
  obtain ⟨r,ru,k,k0,top,a⟩ := can
  have dis : Disjoint u r := disjoint_of_subset_right ru disjoint_sdiff
  refine ⟨u ∪ r,union_subset ut (ru.trans sdiff_subset),c+1-k,by omega,by omega,?_⟩
  rw [sum_union dis,a,add_assoc,← add_smul,add_sub_cancel,e]

theorem sharp_pair (hc : 0 ≤ c) (pos : 0 < w g) (bad : Blocked f s g c)
    (big : L + w g ≤ w (∑ i ∈ s, f i)) :
    ∃ t y : G, 0 < w t ∧ L ≤ w y ∧ t + y = total f s g c ∧
      ¬ Can f s g c t ∧ ¬ Can f s g c y ∧ Can f s g (c+1) t ∧ Can f s g (c+1) (y+g) := by
  let t := (c+1) • g
  let y := total f s g c - t
  have e : t+y = total f s g c := add_sub_cancel _ _
  have first : 0 < w t := by
    dsimp [t]
    rw [map_zsmul,zsmul_eq_mul,Int.cast_id]
    exact mul_pos (by omega) pos
  have last : L ≤ w y := by
    dsimp [y,t,total]
    rw [add_smul,one_smul,map_sub,map_add,map_add]
    omega
  refine ⟨t,y,first,last,e,bad.not_old,fun k => bad.not_old (complement_iff.mp k),new_hit hc,?_⟩
  have eq : y+g = total f s g (c+1) - t := by
    dsimp [y,total]
    rw [add_smul,one_smul]
    abel
  rw [eq,complement_iff]
  exact new_hit hc

theorem stable_iff (hc : 0 ≤ c) (pos : 0 < w g) :
    Stable w p g c L ↔ Limit w p g c L := by
  refine ⟨?_,Limit.stable⟩
  intro h α s f ok bad
  by_contra! big
  obtain ⟨t,y,_,large,eq,no,_,yes,_⟩ := sharp_pair hc pos bad big
  exact no ((h α s f ok t (by rw [← eq,map_add]; omega)).mpr yes)

end

end QuotaMoves.Transfer
end

section
open Finset
open scoped Classical
open QuotaMoves.Fiber

namespace QuotaMoves.Transfer

noncomputable section

variable {ι κ G : Type} [AddCommGroup G]
variable {f : ι → G} {s : Finset ι} {q : κ → G} {b t : Finset κ}
variable {w : G →+ ℤ} {p c L : ℤ} {y g : G}

def Irred (f : ι → G) (s : Finset ι) (g : G) (c : ℤ) (q : κ → G) (b : Finset κ) : Prop :=
  ∀ t ⊆ b, t.Nonempty → ¬ Can f s g c (∑ i ∈ t, q i)

def Preserves (w : G →+ ℤ) (p : ℤ) (g : G) (c L : ℤ) : Prop :=
  ∀ (ι κ : Type) (s : Finset ι) (f : ι → G) (b : Finset κ) (q : κ → G) (y : G),
    Allowed f s w p → (∀ i ∈ b, 0 < w (q i)) → L ≤ w y →
    (∑ i ∈ b, q i) + y = total f s g c →
    (Irred f s g c q b ↔ Irred f s g (c+1) q b)

theorem Stable.mono (h : Stable w p g c L) (hc : 0 ≤ c) (pos : 0 < w g)
    {a b : ℤ} (more : c ≤ a) (high : L ≤ b) : Stable w p g a b := by
  apply Limit.stable
  intro α u v ok bad
  have old : Blocked v u g c := fun t sub j lo hi => bad t sub j lo (by omega)
  have := (stable_iff hc pos).mp h α u v ok old
  omega

theorem Stable.skip (h : Stable w p g c L) (ok : Allowed f s w p)
    (pos : ∀ i ∈ b, 0 < w (q i)) (large : L ≤ w y)
    (eq : (∑ i ∈ b, q i) + y = total f s g c) (sub : t ⊆ b) :
    Can f s g c (∑ i ∈ t, q i) ↔ Can f s g (c+1) (∑ i ∈ t, q i) := by
  apply h _ _ _ ok
  rw [← eq,map_add,map_sum,map_sum]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => (pos i hi).le)) large

theorem Stable.take (h : Stable w p g c L) (ok : Allowed f s w p)
    (pos : ∀ i ∈ b, 0 < w (q i)) (large : L ≤ w y)
    (eq : (∑ i ∈ b, q i) + y = total f s g c) (sub : t ⊆ b) :
    Can f s g c ((∑ i ∈ t, q i)+y) ↔ Can f s g (c+1) ((∑ i ∈ t, q i)+(y+g)) := by
  have one : total f s g (c+1) = total f s g c + g := by
    rw [total,total,add_smul,one_smul,add_assoc]
  have e : (∑ i ∈ t, q i)+y = total f s g c - ∑ i ∈ b \ t, q i := by
    rw [rest sub,← eq]; abel
  have e' : (∑ i ∈ t, q i)+(y+g) = total f s g (c+1) - ∑ i ∈ b \ t, q i := by
    rw [rest sub,one,← eq]; abel
  rw [e,e',complement_iff,complement_iff]
  exact h.skip ok pos large eq sdiff_subset

theorem Stable.preserves (h : Stable w p g c L) : Preserves w p g c L := by
  intro α β u v B r z ok pos large eq
  exact ⟨fun a t sub live k => a t sub live ((h.skip ok pos large eq sub).mpr k),
    fun a t sub live k => a t sub live ((h.skip ok pos large eq sub).mp k)⟩

theorem preserves_iff (hc : 0 ≤ c) (pos : 0 < w g) :
    Preserves w p g c L ↔ Stable w p g c L := by
  refine ⟨?_,Stable.preserves⟩
  intro keep
  apply Limit.stable
  intro α u v ok bad
  by_contra! large
  obtain ⟨a,z,pa,lz,eq,no,_,yes,_⟩ := sharp_pair hc pos bad large
  let b : Finset ℕ := {0}
  let r : ℕ → G := fun _ => a
  have e : (∑ i ∈ b, r i) = a := sum_singleton _ _
  have old : Irred v u g c r b := by
    rintro t sub ⟨i,hi⟩ hit
    have i0 : i = 0 := mem_singleton.mp (sub hi)
    have same : t = b := Subset.antisymm sub (singleton_subset_iff.mpr (i0 ▸ hi))
    rw [same,e] at hit
    exact no hit
  have new := (keep α ℕ u v b r z ok (fun _ _ => pa) lz (by rwa [e])).mp old
  exact new b Subset.rfl (singleton_nonempty _) (by rwa [e])

end

end QuotaMoves.Transfer
end

theorem Conjectures.Goldbach.BalancedTranslationThreshold :
  (by
  classical
  exact ∀ (G : Type) [AddCommGroup G] (w : G →+ ℤ) (p c L : ℤ) (g : G),
    0 < w g → 0 ≤ c → 0 < L →
    let ok := fun (ι : Type) (s : Finset ι) (f : ι → G) => ∀ i ∈ s, 0 < w (f i) ∧ w (f i) ≤ p
    let can := fun (ι : Type) (s : Finset ι) (f : ι → G) (k : ℤ) (z : G) =>
      ∃ u ⊆ s, ∃ j : ℤ, 0 ≤ j ∧ j ≤ k ∧ (∑ i ∈ u, f i) + j • g = z
    let safe := ∀ (ι : Type) (s : Finset ι) (f : ι → G), ok ι s f →
      (∀ u ⊆ s, ∀ j : ℤ, 0 < j → j ≤ c+1 → (∑ i ∈ u, f i) ≠ j • g) →
      w (∑ i ∈ s, f i) < L + w g
    let holds := ∀ (ι κ : Type) (s : Finset ι) (f : ι → G) (b : Finset κ) (q : κ → G) (y : G),
      ok ι s f → (∀ i ∈ b, 0 < w (q i)) → L ≤ w y →
      (∑ i ∈ b, q i) + y = (∑ i ∈ s, f i) + c • g →
      let minimal := fun k : ℤ => ∀ t ⊆ b, t.Nonempty → ¬ can ι s f k (∑ i ∈ t, q i)
      (minimal c ↔ minimal (c+1))
    (holds ↔ safe) ∧ (safe →
      ∀ (ι κ : Type) (s : Finset ι) (f : ι → G) (b : Finset κ) (q : κ → G) (y : G),
      ok ι s f → (∀ i ∈ b, 0 < w (q i)) → L ≤ w y →
      (∑ i ∈ b, q i) + y = (∑ i ∈ s, f i) + c • g →
      ∀ t ⊆ b, let z := ∑ i ∈ t, q i
               (can ι s f c z ↔ can ι s f (c+1) z) ∧
               (can ι s f c (z+y) ↔ can ι s f (c+1) (z+(y+g)))) ∧
    (¬ safe → ∃ (ι : Type) (s : Finset ι) (f : ι → G) (t y : G), ok ι s f ∧ 0 < w t ∧
      L ≤ w y ∧ t+y = (∑ i ∈ s, f i) + c • g ∧ ¬ can ι s f c t ∧ ¬ can ι s f c y ∧
      can ι s f (c+1) t ∧ can ι s f (c+1) (y+g))) := by
  classical
  intro G _ w p c L g pos hc _ ok can safe holds
  have eq : holds ↔ safe := (QuotaMoves.Transfer.preserves_iff hc pos).trans
    (QuotaMoves.Transfer.stable_iff hc pos)
  refine ⟨eq,?_,?_⟩
  · intro a ι κ s f b q y hf hq hy e t sub
    have st : QuotaMoves.Transfer.Stable w p g c L := QuotaMoves.Transfer.Limit.stable a
    exact ⟨st.skip hf hq hy e sub,st.take hf hq hy e sub⟩
  · intro bad
    unfold safe at bad
    push Not at bad
    obtain ⟨ι,s,f,hf,block,big⟩ := bad
    obtain ⟨t,y,h⟩ := QuotaMoves.Transfer.sharp_pair hc pos
      (show QuotaMoves.Transfer.Blocked f s g c from block) big
    exact ⟨ι,s,f,t,y,hf,h⟩
