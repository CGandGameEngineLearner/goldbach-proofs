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

theorem Conjectures.Goldbach.HereditarySubsetSumFibers :
  (by
  classical
  exact ∀ (ι G Q : Type) [AddCommGroup G] [AddCommGroup Q] (f : ι → G)
    (s b : Finset ι) (w : G →+ ℤ) (π : G →+ Q) (g : G),
    0 < w g → (∀ z, π z = 0 ↔ ∃ j : ℤ, z = j • g) →
    (∀ i ∈ b, f i = g) → Disjoint s b →
    let below := fun (t : Finset ι) (y : G) =>
      ∃ u ⊆ t, π (∑ i ∈ u, f i) = π y ∧ w (∑ i ∈ u, f i) ≤ w y
    (∀ t ⊆ s, ∀ y : G, (∃ u ⊆ t ∪ b, (∑ i ∈ u, f i) = y) ↔
      below (t ∪ b) y ∧ below (t ∪ b) ((∑ i ∈ t ∪ b, f i) - y)) ↔
    ∀ t ⊆ s, ∀ r ⊆ t,
      let h := fun i => if i ∈ r then -f i else f i
      t.Nonempty → (∑ i ∈ t, π (h i)) = 0 →
      (∀ u ⊆ t, u.Nonempty → (∑ i ∈ u, π (h i)) = 0 → u = t) →
      w (∑ i ∈ t, h i) ≤ ((b.card:ℤ)+1)*w g) := by
  classical
  intro ι G Q _ _ f s b w π g pos ker same dis below
  have eq := QuotaMoves.Fiber.full_iff (f := f) (w := w) (π := π) ⟨pos,ker⟩ same dis
  constructor
  · intro H t ts r rt h ne zero least
    exact eq.mp (fun a ha y l u => (H a ha y).mpr ⟨l,u⟩) t ts r rt ⟨ne,zero,least⟩
  · intro H t ts y
    exact (eq.mpr (fun a ha r hr z => H a ha r hr z.nonempty z.zero z.least) t ts).iff y
