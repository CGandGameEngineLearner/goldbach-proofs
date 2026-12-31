import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Conjectures.Goldbach.PrimitivePairGrowthLaws.PartF

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

theorem extract_bag (cap : Cap Q k) (many : k ≤ b.card) (π : G →+ Q) :
    ∃ u ≤ b, u ≠ 0 ∧ π u.sum = 0 := by
  obtain ⟨A,ea⟩ := entries_of b
  rw [← ea,entries_size] at many
  obtain ⟨T,sub,atom⟩ := has_zero cap many (fun i => π i.1)
  rw [← ea]
  exact ⟨entries Prod.fst T,entries_mono sub _,mt entries_zero.mp atom.nonempty.ne_empty,
    by rw [entries_sum,map_sum]; exact atom.zero⟩

theorem Unsplit.covers (no : Unsplit π b) (cap : Cap Q k) (full : b.card = k)
    (live : b ≠ 0) (sur : Function.Surjective π) {z : Q} (ne : z ≠ 0) :
    ∃ u v, b = u+v ∧ u ≠ 0 ∧ v ≠ 0 ∧ π u.sum = z := by
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero live
  obtain ⟨c,eq⟩ := Multiset.exists_cons_of_mem hx
  obtain ⟨y,ey⟩ := sur (-z)
  have size : k ≤ (y ::ₘ c).card := by
    rw [eq,Multiset.card_cons] at full
    rw [Multiset.card_cons,full]
  obtain ⟨u,sub,non,zero⟩ := extract_bag cap size π
  obtain ⟨v,split⟩ := Multiset.le_iff_exists_add.mp sub
  have mem : y ∈ u+v := split ▸ Multiset.mem_cons_self ..
  rcases Multiset.mem_add.mp mem with left | right
  · obtain ⟨a,rfl⟩ := Multiset.exists_cons_of_mem left
    rw [Multiset.cons_add,← Multiset.singleton_add,← Multiset.singleton_add] at split
    have rest := add_left_cancel split
    rw [Multiset.sum_cons,map_add,ey,neg_add_eq_zero] at zero
    refine ⟨a,x ::ₘ v,by rw [eq,rest,Multiset.add_cons],?_,Multiset.cons_ne_zero,zero.symm⟩
    intro null
    rw [null,Multiset.sum_zero,map_zero] at zero
    exact ne zero
  obtain ⟨a,rfl⟩ := Multiset.exists_cons_of_mem right
  rw [Multiset.add_cons,← Multiset.singleton_add,← Multiset.singleton_add] at split
  have rest := add_left_cancel split
  exact (no u (x ::ₘ a) (by rw [eq,rest,Multiset.add_cons]) non Multiset.cons_ne_zero zero).elim

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

variable {M X Y Z : Multiset (ℤ × H)} {V : Finset (ℤ × H)} {t t' : ℤ × H}
variable {N P T : Multiset (ℤ × H)}

theorem Level.no_cut (lev : Level H d p C) (seed : Seed (step H) p C V M)
    (live : V.Nonempty) (sub : Supported V X) (h : Pair (step H) p r (M+X) Y)
    (split : Y = N+P) (left : (C:ℤ)*p ≤ step H N.sum) (right : (C:ℤ)*p ≤ step H P.sum)
    (le : T ≤ M) (val : residue V N.sum = residue V T.sum) : False := by
  obtain ⟨U,eq⟩ := Multiset.le_iff_exists_add.mp le
  have bal := congrArg (residue V) h.eq
  rw [eq,split,Multiset.sum_add,Multiset.sum_add,Multiset.sum_add,map_add,map_add,map_add,
    sub.vanish,add_zero,val] at bal
  have back := lev.high seed right (show U ≤ M by rw [eq]; exact Multiset.le_add_left ..)
    (add_left_cancel bal.symm)
  have guard := (lev.test seed live sub h.eq).mp h.least
  have pos := lev.positive
  rcases guard N P split (lev.high seed left le val) back with a|b
  · rw [a,Multiset.sum_zero,map_zero] at left
    omega
  rw [b,Multiset.sum_zero,map_zero] at right
  omega

theorem Level.same_image (lev : Level H d p C) (seed : Seed (step H) p C V M)
    (live : V.Nonempty) (sub : Supported V X) (big : Above (step H) ((C:ℤ)*p) Y)
    (h : Pair (step H) p r (M+X) (Z+Y)) (cap : Cap (Residues V) Y.card) (non : Y ≠ 0)
    (mz : T ≤ M) (nz : N ≤ Z) : residue V T.sum = residue V N.sum := by
  by_contra ne
  obtain ⟨u,v,eq,one,two,val⟩ :=
    (lev.unsplit seed live sub big h).covers cap rfl non (onto V) (sub_ne_zero.mpr ne)
  obtain ⟨P,ep⟩ := Multiset.le_iff_exists_add.mp nz
  have small := h.right.above.restrict (Multiset.le_add_right ..)
  have a := (big.restrict (show u ≤ Y by rw [eq]; exact Multiset.le_add_right ..)).sum_big
    lev.positive one
  have b := (big.restrict (show v ≤ Y by rw [eq]; exact Multiset.le_add_left ..)).sum_big
    lev.positive two
  have c := (small.restrict nz).nonneg
  have d' := (small.restrict (show P ≤ Z by rw [ep]; exact Multiset.le_add_left ..)).nonneg
  apply lev.no_cut seed live sub h (N := N+u) (P := P+v)
    (by rw [ep,eq]; ac_rfl) (by rw [Multiset.sum_add,map_add]; omega)
    (by rw [Multiset.sum_add,map_add]; omega) mz
  rw [Multiset.sum_add,map_add,val,add_sub_cancel]

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

def Coin (S : Finset G) (z : G) := ∃ a, Supported S a ∧ a.sum = z

def Gaps (S : Finset G) (b : Multiset G) :=
  ∀ u ≤ b, u ≠ 0 → residue S u.sum = 0 ∧ ¬ Coin S u.sum

theorem coin_iff (sub : Supported S a) {z : G} : Coin S z ↔ Extend S a z := by
  constructor
  · rintro ⟨b,supp,rfl⟩
    exact ⟨b,supp,b,Multiset.le_add_left ..,rfl⟩
  rintro ⟨b,supp,c,le,rfl⟩
  exact ⟨c,fun x hx => sub.join supp x (Multiset.mem_of_le le hx),rfl⟩

theorem Gaps.zero (h : Gaps S b) (sub : u ≤ b) : residue S u.sum = 0 := by
  by_cases non : u = 0
  · rw [non,Multiset.sum_zero,map_zero]
  exact (h u sub non).1

omit [AddCommGroup G] in
theorem bag_split (eq : a+b = u+v) :
    ∃ a₁ a₂ b₁ b₂, a = a₁+a₂ ∧ b = b₁+b₂ ∧ u = a₁+b₁ ∧ v = a₂+b₂ := by
  have le : u ≤ a+b := by rw [eq]; exact Multiset.le_add_right ..
  let c := u ∩ a
  have ca : c ≤ a := by rw [show c = u ⊓ a from (Multiset.inf_eq_inter ..).symm]; exact inf_le_right
  have cu : c ≤ u := by rw [show c = u ⊓ a from (Multiset.inf_eq_inter ..).symm]; exact inf_le_left
  obtain ⟨x,ex⟩ := Multiset.le_iff_exists_add.mp ca
  obtain ⟨y,ey⟩ := Multiset.le_iff_exists_add.mp cu
  have yb : y ≤ b := by
    rw [Multiset.le_iff_count]
    intro z
    have sub := Multiset.count_le_of_le z le
    have val := congrArg (Multiset.count z) ey
    rw [Multiset.count_add] at sub val
    unfold c at val
    rw [Multiset.count_inter] at val
    omega
  obtain ⟨t,et⟩ := Multiset.le_iff_exists_add.mp yb
  refine ⟨c,x,y,t,ex,et,ey,?_⟩
  apply add_left_cancel (a := u)
  rw [← eq,ex,et,ey]
  ac_rfl

theorem gaps_guard (supp : Supported S a) (small : Gaps S b)
    (free : Unsplit (residue S) c) : Guard (Extend S a) (b+c) := by
  intro u v eq left right
  obtain ⟨x,y,s,t,eb,ec,eu,ev⟩ := bag_split eq
  have xb : x ≤ b := by rw [eb]; exact Multiset.le_add_right ..
  have yb : y ≤ b := by rw [eb]; exact Multiset.le_add_left ..
  by_cases first : s = 0
  · rw [first,add_zero] at eu
    subst x
    exact Or.inl (Classical.byContradiction fun h => (small _ xb h).2 ((coin_iff supp).mpr left))
  by_cases last : t = 0
  · rw [last,add_zero] at ev
    subst y
    exact Or.inr (Classical.byContradiction fun h => (small _ yb h).2 ((coin_iff supp).mpr right))
  have z := left.zero supp
  rw [eu,Multiset.sum_add,map_add,small.zero xb,zero_add] at z
  exact (free s t ec first last z).elim

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

def Closed (U S : Finset G) := ∀ g ∈ U, residue S g = 0 → g ∈ S

theorem sum_zero_of_rows (ok : ∀ z ∈ a, π z = 0) : π a.sum = 0 := by
  induction a using Multiset.induction_on with
  | empty => rw [Multiset.sum_zero,map_zero]
  | @cons z a ih =>
    rw [Multiset.sum_cons,map_add,ok z (Multiset.mem_cons_self ..),
      ih (fun x hx => ok x (Multiset.mem_cons_of_mem hx)),add_zero]

theorem generated_le (ok : ∀ z ∈ U, residue S z = 0) : generated U ≤ generated S := by
  rintro z ⟨x,y,sx,sy,rfl⟩
  have left := sum_zero_of_rows (π := residue S) (a := x) (fun z hz => ok z (sx z hz))
  have right := sum_zero_of_rows (π := residue S) (a := y) (fun z hz => ok z (sy z hz))
  exact kernel.mp (show residue S (x.sum-y.sum) = 0 by rw [map_sub,left,right,sub_zero])

theorem generated_insert (zero : residue S g = 0) : generated (insert g S) = generated S := by
  apply le_antisymm
  · apply generated_le
    intro z hz
    rcases mem_insert.mp hz with rfl|mem
    · exact zero
    exact residue_zero mem
  exact generated_le fun z hz => residue_zero (mem_insert_of_mem hz)

theorem closed_best (sub : S ⊆ U) (live : S.Nonempty) (eq : rank U = score S) : Closed U S := by
  intro z hz zero
  by_contra out
  have le := score_le (insert_subset hz sub) (insert_nonempty z S)
  have card := card_pos.mpr live
  rw [eq,score,score,card_insert_of_notMem out] at le
  unfold Residues at le
  rw [generated_insert zero] at le
  omega

theorem pure_support (closed : Closed U S) (all' : Supported U a)
    (no : ∀ T ≤ a, residue S T.sum = 0) : Supported S a := by
  intro z hz
  obtain ⟨t,eq⟩ := Multiset.exists_cons_of_mem hz
  have le : ({z} : Multiset G) ≤ a := by
    rw [eq,← Multiset.singleton_add]
    exact Multiset.le_add_right ..
  have zero := no _ le
  rw [Multiset.sum_singleton] at zero
  exact closed z (all' z hz) zero

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

variable {M X Y Z : Multiset (ℤ × H)} {V : Finset (ℤ × H)} {t t' : ℤ × H}
variable {N P T : Multiset (ℤ × H)}

theorem Level.gaps (lev : Level H d p C) (seed : Seed (step H) p C V M)
    (live : V.Nonempty) (sub : Supported V X) (big : Above (step H) ((C:ℤ)*p) Y)
    (h : Pair (step H) p r (M+X) (Z+Y)) (cap : Cap (Residues V) Y.card) (non : Y ≠ 0)
    (pure : Supported V M) : Gaps V Z := by
  intro b bz bn
  have zero := lev.same_image seed live sub big h cap non (Multiset.zero_le M) bz
  rw [Multiset.sum_zero,map_zero] at zero
  refine ⟨zero.symm,?_⟩
  intro coin
  obtain ⟨c,ec⟩ := Multiset.le_iff_exists_add.mp bz
  have split : Z+Y = b+(c+Y) := by rw [ec,add_assoc]
  have lower := (h.right.above.restrict (show c ≤ Z+Y by
    rw [split]; exact (Multiset.le_add_right c Y).trans (Multiset.le_add_left ..))).nonneg
  have high := big.sum_big lev.positive non
  have val : residue V (c+Y).sum = residue V M.sum := by
    have eq := congrArg (residue V) h.eq
    rw [split,Multiset.sum_add,Multiset.sum_add,map_add,map_add,sub.vanish,add_zero,
      ← zero,zero_add] at eq
    exact eq.symm
  have hit := lev.high seed (t := (c+Y).sum) (by rw [Multiset.sum_add,map_add]; omega)
    le_rfl val
  have guard := (lev.test seed live sub h.eq).mp h.least
  have e := (guard b (c+Y) split ((coin_iff pure).mp coin) hit).resolve_left bn
  have size := congrArg Multiset.card e
  rw [Multiset.card_add,Multiset.card_zero] at size
  exact non (Multiset.card_eq_zero.mp (by omega))

theorem Level.extremes (lev : Level H d p C) (seed : Seed (step H) p C V M)
    (live : V.Nonempty) (sub : Supported V X) (big : Above (step H) ((C:ℤ)*p) Y)
    (h : Pair (step H) p r (M+X) (Z+Y)) (cap : Cap (Residues V) Y.card) (non : Y ≠ 0)
    {U : Finset (ℤ × H)} (base : Supported U M) (into : V ⊆ U) (peak : rank U = score V) :
    Supported V M ∧ Gaps V Z ∧ Unsplit (residue V) Y ∧ residue V Y.sum = 0 := by
  have pure : Supported V M := by
    apply pure_support (closed_best into live peak) base
    intro T le
    have eq := lev.same_image seed live sub big h cap non le (Multiset.zero_le Z)
    rwa [Multiset.sum_zero,map_zero] at eq
  have small := lev.gaps seed live sub big h cap non pure
  have eq := congrArg (residue V) h.eq
  rw [Multiset.sum_add,Multiset.sum_add,map_add,map_add,pure.vanish,sub.vanish,small.zero le_rfl,
    zero_add,zero_add] at eq
  exact ⟨pure,small,lev.unsplit seed live sub big h,eq.symm⟩

theorem Level.reverse (lev : Level H d p C) (seed : Seed (step H) p C V M)
    (live : V.Nonempty) (sub : Supported V X) (eq : (M+X).sum = (Z+Y).sum)
    (pure : Supported V M) (small : Gaps V Z) (free : Unsplit (residue V) Y) :
    Minimal (M+X) (Z+Y) :=
  (lev.test seed live sub eq).mpr (gaps_guard pure small free)

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

omit [AddCommGroup G] in
theorem fixed_support (sub : Supported (active U C a) a) (le : a ≤ C • U.val) :
    a = C • (active U C a).val := by
  apply Multiset.ext.mpr
  intro z
  rw [Multiset.count_nsmul]
  by_cases hz : z ∈ active U C a
  · obtain ⟨inside,high⟩ := active_mem.mp hz
    have bound := Multiset.count_le_of_le z le
    rw [Multiset.count_nsmul,Multiset.count_eq_one_of_mem U.nodup inside,mul_one] at bound
    rw [Multiset.count_eq_one_of_mem (active U C a).nodup hz,mul_one]
    omega
  rw [Multiset.count_eq_zero_of_notMem (show z ∉ (active U C a).val from hz),
    Multiset.count_eq_zero_of_notMem (show z ∉ a from fun h => hz (sub z h)),mul_zero]

variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}

theorem Level.top_frame [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (mem : t ∈ piece (step H) U C p ((C:ℤ)*p) j r)
    (live : (active U C j.1).Nonempty) (many : 0 < j.2.2)
    (top : (active U C j.1).card+j.2.2 = rank U+1) :
    let V := active U C j.1
    let Y := upper (step H) ((C:ℤ)*p) t.2
    rank U = score V ∧ Closed U V ∧ j.1 = C • V.val ∧
    Gaps V j.2.1 ∧ j.2.2 = davenport (Residues V) ∧
    Unsplit (residue V) Y ∧ residue V Y.sum = 0 := by
  have hit : j ∈ Census.frames (step H) U C p ((C:ℤ)*p) := ⟨r,t,mem⟩
  have v := valid ok hit
  have le := lev.max_large v live hit
  have into := active_sub U C j.1
  have size := score_le into live
  have len : j.2.2 = davenport (Residues (active U C j.1)) := by
    unfold score at size
    omega
  have best' : rank U = score (active U C j.1) := by unfold score; omega
  obtain ⟨g,hg⟩ := live
  have live' := show (active U C j.1).Nonempty from ⟨_,hg⟩
  have _ := finite_residues hg (show 0 < g.1 from (v.seed.ok g hg).1)
  obtain ⟨x,y,supp,inside,num,eq⟩ := decompose mem
  subst t
  have h : Pair (step H) p r (j.1+x) (j.2.1+y) := mem.1.2
  have cap : Cap (Residues (active U C j.1)) y.card := by rw [num,len]; exact davenport_cap _
  obtain ⟨pure,gaps,unsplit,zero⟩ := lev.extremes v.seed live' supp inside.above h cap
    (Multiset.card_pos.mp (by omega)) v.sub into best'
  refine ⟨best',closed_best into live' best',fixed_support pure v.le,gaps,len,?_⟩
  change Unsplit _ (upper (step H) ((C:ℤ)*p) (j.2.1+y)) ∧ _
  rw [(restore v.low inside).2]
  exact ⟨unsplit,zero⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {P : Multiset Q → Prop} {q i : ℕ} {ρ : ℤ}

def words [Fintype Q] : ℕ → Q → (Multiset Q → Prop) → ℤ
  | 0, a, P => if a = 0 ∧ P 0 then 1 else 0
  | k+1, a, P => ∑ z : Q, words k (a-z) (fun m => P (z ::ₘ m))

def accepts (π : G →+ Q) (P : Multiset Q → Prop) (b : Multiset G) := P (b.map π)

def widths (w : G →+ ℤ) (S : Finset G) (D : ℤ) := ∏ z ∈ S, D / w z

def factor (w : G →+ ℤ) (S : Finset G) (D ρ : ℤ) (i k : ℕ) :=
  widths w S D * ρ^(k-1) * (Nat.stirlingSecond i k:ℤ)

theorem words_one [Fintype Q] (a : Q) (P : Multiset Q → Prop) :
    words 1 a P = if P {a} then 1 else 0 := by
  rw [words,sum_eq_single a]
  · simp [words]
  · intro z _ ne
    simp [words,sub_eq_zero,Ne.symm ne]
  exact fun h => (h (mem_univ _)).elim

theorem no_move {δ : G} (zero : π δ = 0) (P : Multiset Q → Prop) :
    Moves w L (accepts π P) δ := by
  intro a b _ _
  have same : (move δ b).map π = b.map π := by
    rw [move,Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => by rw [Function.comp_apply,map_add,zero,add_zero]
  rw [accepts,accepts,Multiset.map_add,Multiset.map_add,same]

theorem accepts_periodic (div : Stride w S D) (zero : ∀ z ∈ S, π z = 0)
    (P : Multiset Q → Prop) : Periodic w S L D (accepts π P) := by
  intro z hz
  obtain ⟨n,eq⟩ := div z hz
  exact ⟨n,eq,no_move (by rw [map_nsmul,zero z hz,smul_zero]) P⟩

theorem widths_erase (hg : g ∈ S) (pos : 0 < w g) (step : w (q • g) = D) :
    (q:ℤ)*widths w (S.erase g) D = widths w S D := by
  have eq : D / w g = (q:ℤ) := by
    rw [← step,map_nsmul,nsmul_eq_mul,Int.mul_ediv_cancel _ pos.ne']
  unfold widths
  exact eq ▸ mul_prod_erase S (fun z => D / w z) hg

theorem combine (A E : ℤ) (hi : 0 < i) (hk : 0 < k) :
    (k:ℤ)*(A*ρ^(k-1)*(Nat.stirlingSecond i k:ℤ)*E) +
      ρ*(A*ρ^(k-1-1)*(Nat.stirlingSecond i (k-1):ℤ)*E) =
      A*ρ^(k-1)*(Nat.stirlingSecond (i+1) k:ℤ)*E := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.stirlingSecond_succ_succ]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.add_sub_cancel]
    cases k with
    | zero =>
      have empty : Nat.stirlingSecond i 0 = 0 := by
        cases i with
        | zero => omega
        | succ i => exact Nat.stirlingSecond_succ_zero _
      rw [empty,Nat.cast_zero]
      ring
    | succ k =>
      rw [Nat.add_sub_cancel,pow_succ]
      ring

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {P : Multiset Q → Prop} {q i : ℕ} {ρ : ℤ}

def cutoff (w : G →+ ℤ) (g β : G) (r : ℤ) := ((r-w β)/w g+1).toNat

theorem cutoff_iff (pos : 0 < w g) {n : ℕ} :
    n < cutoff w g β r ↔ w (β+n • g) ≤ r := by
  rw [cutoff,Int.lt_toNat,map_add,map_nsmul,nsmul_eq_mul]
  have e := Int.le_ediv_iff_mul_le (a := (n:ℤ)) (b := r-w β) pos
  omega

theorem cutoff_step (pos : 0 < w g) (step : w (q • g) = D)
    (budget : w β-w g ≤ r) : cutoff w g β (r+D) = cutoff w g β r + q := by
  have non : -1 ≤ (r-w β)/w g := by rw [Int.le_ediv_iff_mul_le pos,neg_one_mul]; omega
  unfold cutoff
  rw [show r+D-w β = r-w β+(q:ℤ)*w g by rw [← step,map_nsmul,nsmul_eq_mul]; abel,
    Int.add_mul_ediv_right _ _ pos.ne']
  omega

theorem count_interval (pos : 0 < w g) (zero : π g = 0) (yes : P {π β}) (L r : ℤ) :
    count w {g} L 1 β (accepts π P) r = ((cutoff w g β r - cutoff w g β (L-1):ℕ):ℤ) := by
  rw [count,← Nat.card_Ico,← Set.ncard_coe_finset]
  symm
  apply congrArg (Nat.cast : ℕ → ℤ)
  apply Set.ncard_congr (fun n _ => (Multiset.replicate n g,{β+n • g}))
  · intro n hn
    have bounds := mem_Ico.mp hn
    have hi := (cutoff_iff pos).mp bounds.2
    have lo := mt (cutoff_iff pos).mpr bounds.1.not_gt
    refine ⟨fun _ hz => mem_singleton.mpr (Multiset.eq_of_mem_replicate hz),?_,by simp,?_,?_⟩
    · intro z hz
      rw [Multiset.mem_singleton.mp hz]
      omega
    · change P (({β+n • g} : Multiset G).map π)
      rwa [Multiset.map_singleton,map_add,map_nsmul,zero,smul_zero,add_zero]
    simp
  · intro n k _ _ eq
    have e := congrArg Multiset.card (Prod.mk.inj eq).1
    simpa only [Multiset.card_replicate] using e
  rintro ⟨a,b⟩ ⟨sub,inside,num,_,eq⟩
  change ∀ z ∈ a, z ∈ ({g} : Finset G) at sub
  change Inside w L r b at inside
  change b.card = 1 at num
  change β+a.sum = b.sum at eq
  have ea := Multiset.eq_replicate_of_mem (fun z hz => mem_singleton.mp (sub z hz))
  obtain ⟨z,rfl⟩ := Multiset.card_eq_one.mp num
  rw [ea,Multiset.sum_replicate,Multiset.sum_singleton] at eq
  have val := inside z (Multiset.mem_singleton.mpr rfl)
  rw [← eq] at val
  refine ⟨a.card,mem_Ico.mpr ⟨?_,(cutoff_iff pos).mpr val.2⟩,
    Prod.ext ea.symm (congrArg (fun x => ({x} : Multiset G)) eq)⟩
  exact le_of_not_gt fun h => (show ¬w (β+a.card • g) ≤ L-1 by omega) ((cutoff_iff pos).mp h)

theorem count_blocked (zero : π g = 0) (no : ¬ P {π β}) (w : G →+ ℤ) (L r : ℤ) :
    count w {g} L 1 β (accepts π P) r = 0 := by
  have e : sectionSet w {g} L 1 β (accepts π P) r = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ⟨a,b⟩ ⟨sub,_,num,ok,eq⟩
    change ∀ z ∈ a, z ∈ ({g} : Finset G) at sub
    change b.card = 1 at num
    change β+a.sum = b.sum at eq
    change P (b.map π) at ok
    obtain ⟨z,rfl⟩ := Multiset.card_eq_one.mp num
    rw [Multiset.sum_singleton] at eq
    rw [Multiset.map_singleton,← eq,map_add,sum_zero_of_rows
      (fun z hz => (mem_singleton.mp (sub z hz)).symm ▸ zero),add_zero] at ok
    exact no ok
  rw [count,e,Set.ncard_empty,Nat.cast_zero]

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {P : Multiset Q → Prop} {q i : ℕ} {ρ : ℤ}

theorem first_factor [Fintype Q] (pos : 0 < w g) (zero : π g = 0)
    (step : w (q • g) = D) (top : L-1 ≤ r) (budget : Budget w {g} β r)
    (P : Multiset Q → Prop) (ρ : ℤ) :
    delta D 1 (count w {g} L 1 β (accepts π P)) r =
      factor w {g} D ρ 1 1 * words 1 (π β) P := by
  have bound : w β - w g ≤ r := by simpa only [Budget,sum_singleton] using budget
  have gap : D/w g = q := by rw [← step,map_nsmul,nsmul_eq_mul,Int.mul_ediv_cancel _ pos.ne']
  have small : cutoff w g β (L-1) ≤ cutoff w g β r :=
    Int.toNat_le_toNat (add_le_add_left (Int.ediv_le_ediv pos (by omega : L-1-w β ≤ r-w β)) _)
  rw [delta_succ,delta_zero,delta_zero,factor,widths,prod_singleton,gap,words_one]
  simp only [Nat.sub_self,pow_zero,Nat.stirlingSecond_self,Nat.cast_one,mul_one]
  by_cases yes : P {π β}
  · rw [count_interval pos zero yes,count_interval pos zero yes,cutoff_step pos step bound,
      ite_eq_left yes,mul_one]
    omega
  rw [count_blocked zero yes,count_blocked zero yes,ite_eq_right yes,mul_zero,sub_zero]

theorem zero_factor [Fintype Q] (hl : 1 ≤ L) (positive : 0 ≤ D) (budget : Budget w S β r)
    (hi : 0 < i) (num : S.card+k = i+1) (empty : S = ∅ ∨ k = 0)
    (π : G →+ Q) (P : Multiset Q → Prop) (ρ : ℤ) :
    delta D i (count w S L k β (accepts π P)) r =
      factor w S D ρ i k * words k (π β) P := by
  have done : Vanish r D i (count w S L k β (accepts π P)) := by
    apply constant_vanish positive hi
    intro t ht
    rcases empty with null|no
    · subst S
      have le : w β ≤ r := by simpa only [Budget,sum_empty,sub_zero] using budget
      exact fixed_positives hl k _ (by omega) (le.trans ht)
    subst k
    exact fixed_negatives ..
  have none : Nat.stirlingSecond i k = 0 := by
    rcases empty with null|no
    · rw [null,card_empty] at num
      exact Nat.stirlingSecond_eq_zero_of_lt (by omega)
    subst k
    cases i with
    | zero => omega
    | succ i => exact Nat.stirlingSecond_succ_zero i
  rw [done.delta_eq le_rfl,factor,none,Nat.cast_zero,mul_zero,zero_mul]

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {P : Multiset Q → Prop} {q i : ℕ} {ρ : ℤ}

variable {δ z : G}

def strip (finite : Windows w) (L D : ℤ) :=
  (finite (L+D-1)).toFinset.filter (fun z => L ≤ w z)

theorem mem_strip (finite : Windows w) (hl : 1 ≤ L) :
    z ∈ strip finite L D ↔ L ≤ w z ∧ w z < L+D := by
  rw [strip,mem_filter,Set.Finite.mem_toFinset]
  change ((1 ≤ w z ∧ w z ≤ L+D-1) ∧ L ≤ w z) ↔ _
  omega

def wrap (w : G →+ ℤ) (δ : G) (L : ℤ) (z : G) := z-((w z-L)/w δ) • δ

theorem wrap_mem (finite : Windows w) (hl : 1 ≤ L) (pos : 0 < D) (step : w δ = D) (x : G) :
    wrap w δ L x ∈ strip finite L D := by
  rw [mem_strip finite hl,wrap,map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id,step,mul_comm _ D]
  have := Int.emod_add_mul_ediv (w x-L) D
  have := Int.emod_nonneg (w x-L) pos.ne'
  have := Int.emod_lt_of_pos (w x-L) pos
  omega

theorem wrap_add (w : G →+ ℤ) (L : ℤ) (step : w δ = D) (pos : 0 < D) (x : G) (n : ℤ) :
    wrap w δ L (x+n • δ) = wrap w δ L x := by
  rw [wrap,wrap,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id,step,
    show w x+n*D-L = w x-L+n*D by abel,Int.add_mul_ediv_right _ _ pos.ne',add_smul]
  abel

theorem wrap_self {finite : Windows w} (hl : 1 ≤ L) (step : w δ = D)
    (hz : z ∈ strip finite L D) : wrap w δ L z = z := by
  have val := (mem_strip finite hl).mp hz
  rw [wrap,step,Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_smul,sub_zero]

theorem wrap_back {finite : Windows w} (hl : 1 ≤ L) (pos : 0 < D) (step : w δ = D)
    (hz : z ∈ strip finite L D) (a : G) :
    wrap w δ L (wrap w δ L (z+a)+ -a) = z := by
  rw [show wrap w δ L (z+a)+ -a = z+(-((w (z+a)-L)/w δ)) • δ by
    rw [wrap,neg_smul]; abel,wrap_add w L step pos,wrap_self hl step hz]

theorem strip_shift (finite : Windows w) (hl : 1 ≤ L) (pos : 0 < D) (step : w δ = D)
    (zero : π δ = 0) (a : G) (F : Q → ℤ) :
    ∑ x ∈ strip finite L D, F (π x+π a) = ∑ x ∈ strip finite L D, F (π x) := by
  apply sum_bij' (fun x _ => wrap w δ L (x+a)) (fun x _ => wrap w δ L (x+ -a))
  · exact fun _ _ => wrap_mem finite hl pos step _
  · exact fun _ _ => wrap_mem finite hl pos step _
  · exact fun _ hz => wrap_back hl pos step hz a
  · intro x hx
    simpa only [neg_neg] using wrap_back hl pos step hx (-a)
  intro x _
  rw [wrap,map_sub,map_zsmul,zero,smul_zero,sub_zero,map_add]

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {P : Multiset Q → Prop} {q i : ℕ} {ρ : ℤ}

def lifts (finite : Windows w) (π : G →+ Q) (L D : ℤ) :=
  ∑ y ∈ strip finite L D, if π y = 0 then (1:ℤ) else 0

def Uniform [Fintype Q] (finite : Windows w) (π : G →+ Q) (L D ρ : ℤ) :=
  ∀ F : Q → ℤ, (∑ y ∈ strip finite L D, F (π y)) = ρ * ∑ z, F z

theorem fiber_lifts (finite : Windows w) (hl : 1 ≤ L) (pos : 0 < D)
    {δ : G} (step : w δ = D) (zero : π δ = 0) (onto : Function.Surjective π) (q : Q) :
    (∑ y ∈ strip finite L D, if π y = q then (1:ℤ) else 0) = lifts finite π L D := by
  obtain ⟨a,ea⟩ := onto (-q)
  have e := strip_shift finite hl pos step zero a (fun x => if x = 0 then (1:ℤ) else 0)
  simpa only [ea,← sub_eq_add_neg,sub_eq_zero,lifts] using e

theorem equal_fibers [Fintype Q] (finite : Windows w) (hl : 1 ≤ L) (pos : 0 < D)
    {δ : G} (step : w δ = D) (zero : π δ = 0) (onto : Function.Surjective π) :
    Uniform finite π L D (lifts finite π L D) := by
  intro F
  rw [mul_sum]
  conv => rhs; arg 2; ext q; rw [← fiber_lifts finite hl pos step zero onto q,sum_mul]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro x hx
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem uniform_size [Fintype Q] {finite : Windows w} (uniform : Uniform finite π L D ρ) :
    ((strip finite L D).card:ℤ) = ρ * Fintype.card Q := by
  have e := uniform (fun _ => 1)
  simpa only [sum_const,nsmul_eq_mul,card_univ,mul_one] using e

theorem strip_size (H : Type) [AddCommGroup H] [Fintype H] (hl : 1 ≤ L) (pos : 0 < D) :
    ((strip (step_windows (H := H)) L D).card:ℤ) = D * Fintype.card H := by
  have e : strip (step_windows (H := H)) L D = Ico L (L+D) ×ˢ univ := by
    ext z
    rw [mem_strip _ hl,mem_product,mem_Ico,and_iff_left (mem_univ _),first]
  rw [e,card_product,card_univ,Int.card_Ico,add_sub_cancel_left,Nat.cast_mul,
    Int.toNat_of_nonneg pos.le]

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {P : Multiset Q → Prop} {q i : ℕ} {ρ : ℤ}

variable [Fintype Q]

def Leading (w : G →+ ℤ) (π : G →+ Q) (L D ρ r : ℤ) (i : ℕ) :=
  ∀ (S : Finset G) (k : ℕ) (β : G) (P : Multiset Q → Prop),
    (∀ z ∈ S, 0 < w z) → (∀ z ∈ S, π z = 0) → Stride w S D →
    Budget w S β r → S.card+k = i+1 →
    delta D i (count w S L k β (accepts π P)) r =
      factor w S D ρ i k * words k (π β) P

theorem leading_first (hl : 1 ≤ L) (positive : 0 ≤ D) (top : L-1 ≤ r) (w : G →+ ℤ)
    (π : G →+ Q) (ρ : ℤ) : Leading w π L D ρ r 1 := by
  intro S k β P pos zero div budget num
  by_cases empty : S = ∅ ∨ k = 0
  · exact zero_factor hl positive budget (by omega) num empty π P ρ
  obtain ⟨non,no⟩ := not_or.mp empty
  have size := card_pos.mpr (nonempty_iff_ne_empty.mpr non)
  obtain ⟨g,hg⟩ := card_eq_one.mp (show S.card = 1 by omega)
  subst S
  obtain ⟨q,step⟩ := div g (mem_singleton_self _)
  rw [show k = 1 by omega]
  exact first_factor (pos g (mem_singleton_self _)) (zero g (mem_singleton_self _))
    step top budget P ρ

theorem Leading.rows (ih : Leading w π L D ρ r i) (pos : ∀ z ∈ S, 0 < w z)
    (zero : ∀ z ∈ S, π z = 0) (div : Stride w S D) (budget : Budget w S β r)
    (num : S.card+k = i+2) (hg : g ∈ S) (step : w (q • g) = D) (P : Multiset Q → Prop) :
    (∑ j ∈ range (k*q), delta D i
      (count w (S.erase g) L k (β-k • (q • g)+j • g) (accepts π P)) r) =
      (k:ℤ)*(factor w S D ρ i k * words k (π β) P) := by
  have same (j) (hj : j ∈ range (k*q)) : delta D i
      (count w (S.erase g) L k (β-k • (q • g)+j • g) (accepts π P)) r =
      factor w (S.erase g) D ρ i k * words k (π β) P := by
    rw [ih _ _ _ _ (fun z hz => pos z (mem_erase.mp hz).2)
      (fun z hz => zero z (mem_erase.mp hz).2) (div.restrict (erase_subset ..))
      (budget.erase hg (pos g hg) (mem_range.mp hj)) (by have := card_erase_add_one hg; omega)]
    rw [map_add,map_sub,map_nsmul,map_nsmul,map_nsmul,zero g hg,smul_zero,
      smul_zero,smul_zero,sub_zero,add_zero]
  rw [sum_congr rfl same,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,factor,factor,
    ← widths_erase hg (pos g hg) step]
  ring

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {P : Multiset Q → Prop} {q i : ℕ} {ρ : ℤ}

theorem thin_sum (finite : Windows w) (hl : 1 ≤ L) (hk : 0 < k)
    (F : Multiset G → ℤ)
    (zero : ∀ c ∈ (windows finite L D k).erase 0, 1 < c.card → F c = 0) :
    ∑ c ∈ (windows finite L D k).erase 0, F c = ∑ y ∈ strip finite L D, F {y} := by
  let U := (windows finite L D k).erase 0
  have eq : ∑ c ∈ U.filter (fun c => c.card = 1), F c = ∑ c ∈ U, F c := by
    apply sum_subset (filter_subset ..)
    intro c hc miss
    have ne := Multiset.card_pos.mpr (mem_erase.mp hc).1
    have no : c.card ≠ 1 := fun e => miss (mem_filter.mpr ⟨hc,e⟩)
    exact zero _ hc (by omega)
  rw [← eq]
  symm
  apply sum_bij (fun y _ => ({y} : Multiset G))
  · intro y hy
    have val := (mem_strip finite hl).mp hy
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨by simp,(mem_windows finite hl).mpr
      ⟨?_,by rw [Multiset.card_singleton]; exact hk⟩⟩,Multiset.card_singleton _⟩
    intro z hz
    rw [Multiset.mem_singleton.mp hz]
    omega
  · intro x _ y _ e
    exact Multiset.mem_singleton.mp (show x ∈ ({y} : Multiset G) by rw [← e]; simp)
  · intro c hc
    obtain ⟨mem,one⟩ := mem_filter.mp hc
    obtain ⟨y,rfl⟩ := Multiset.card_eq_one.mp one
    have val := ((mem_windows finite hl).mp (mem_erase.mp mem).2).1 y (by simp)
    exact ⟨y,(mem_strip finite hl).mpr (by omega),rfl⟩
  exact fun _ _ => rfl

theorem cut_zero (finite : Windows w) (pos : ∀ z ∈ S, 0 < w z) (hl : 1 ≤ L)
    (positive : 0 ≤ D) (top : L-1 ≤ r) {test : Multiset G → Prop}
    (per : Periodic w S L D test) (budget : Budget w S β r) (hi : 0 < i)
    (num : S.card+k = i+2) {δ : G} (step : w δ = D)
    (c : Multiset G) (hc : c ∈ (windows finite L D k).erase 0) (many : 1 < c.card) :
    delta D i (cutCount w S L k β test δ c) r = 0 := by
  obtain ⟨low,le⟩ := (mem_windows finite hl).mp (mem_erase.mp hc).2
  have size : S.card+(k-c.card) ≤ i := by omega
  exact (law finite hl positive top hi size pos (per.fix low.above)
    (budget.cut (step.symm ▸ positive) hl low.above k)).delta_eq le_rfl

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {P : Multiset Q → Prop} {q i : ℕ} {ρ : ℤ}

variable [Fintype Q] {δ : G}

theorem Leading.column (ih : Leading w π L D ρ r i) (pos : ∀ z ∈ S, 0 < w z)
    (zero : ∀ z ∈ S, π z = 0) (div : Stride w S D) (budget : Budget w S β r)
    (num : S.card+k = i+2) (hk : 0 < k) (hl : 1 ≤ L) (non : 0 ≤ w δ)
    (null : π δ = 0) (P : Multiset Q → Prop) {y : G} (hy : L ≤ w y) :
    delta D i (cutCount w S L k β (accepts π P) δ {y}) r =
      factor w S D ρ i (k-1) * words (k-1) (π β-π y) (fun m => P (π y ::ₘ m)) := by
  have low : Above w L {y} := fun z hz => (Multiset.mem_singleton.mp hz).symm ▸ hy
  have bound := budget.cut non hl low k
  have test : (fun b => accepts π P ({y}+b)) = accepts π (fun m => P (π y ::ₘ m)) := by
    funext b
    simp only [accepts,Multiset.singleton_add,Multiset.map_cons]
  unfold cutCount
  rw [test,ih _ _ _ _ pos zero div bound (by rw [Multiset.card_singleton]; omega),
    Multiset.card_singleton,Multiset.sum_singleton,map_sub,map_sub,map_nsmul,null,smul_zero,sub_zero]

theorem Leading.columns {finite : Windows w} (ih : Leading w π L D ρ r i)
    (pos : ∀ z ∈ S, 0 < w z) (zero : ∀ z ∈ S, π z = 0) (div : Stride w S D)
    (budget : Budget w S β r) (hi : 0 < i) (num : S.card+k = i+2) (hk : 0 < k)
    (hl : 1 ≤ L) (positive : 0 ≤ D) (top : L-1 ≤ r) (step : w δ = D)
    (null : π δ = 0) (uniform : Uniform finite π L D ρ) (P : Multiset Q → Prop) :
    (∑ c ∈ (windows finite L D k).erase 0, delta D i
      (cutCount w S L k β (accepts π P) δ c) r) =
      ρ*(factor w S D ρ i (k-1) * words k (π β) P) := by
  have per : Periodic w S L D (accepts π P) := accepts_periodic div zero P
  rw [thin_sum finite hl hk _ (cut_zero finite pos hl positive top per budget hi num step)]
  let F := fun z => factor w S D ρ i (k-1) * words (k-1) (π β-z) (fun m => P (z ::ₘ m))
  refine Eq.trans (b := ∑ y ∈ strip finite L D, F (π y)) (sum_congr rfl ?_) ?_
  · intro y hy
    exact ih.column pos zero div budget num hk hl (step.symm ▸ positive) null P
      ((mem_strip finite hl).mp hy).1
  rw [uniform F]
  cases k with
  | zero => omega
  | succ k =>
    unfold F
    rw [Nat.add_sub_cancel,← mul_sum,words]

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {P : Multiset Q → Prop} {q i : ℕ} {ρ : ℤ}

variable [Fintype Q]

theorem leading {finite : Windows w} (hl : 1 ≤ L) (positive : 0 ≤ D)
    (top : L-1 ≤ r) (uniform : Uniform finite π L D ρ) (hi : 0 < i) :
    Leading w π L D ρ r i := by
  induction i, hi using Nat.le_induction with
  | base => exact leading_first hl positive top w π ρ
  | succ i hi ih =>
    intro S k β P pos zero div budget num
    by_cases empty : S = ∅ ∨ k = 0
    · exact zero_factor hl positive budget (by omega) num empty π P ρ
    obtain ⟨non,no⟩ := not_or.mp empty
    obtain ⟨g,hg⟩ := nonempty_iff_ne_empty.mpr non
    obtain ⟨q,step⟩ := div g hg
    have null : π (q • g) = 0 := by rw [map_nsmul,zero g hg,smul_zero]
    have hk : 0 < k := Nat.pos_of_ne_zero no
    rw [delta_recur finite pos hl hg step positive top (no_move null P),
      ih.rows pos zero div budget num hg step P,
      ih.columns pos zero div budget hi num hk hl positive top step null uniform P]
    exact combine _ _ hi hk

theorem top_difference {finite : Windows w} (hl : 1 ≤ L) (positive : 0 ≤ D)
    (top : L-1 ≤ r) (uniform : Uniform finite π L D ρ)
    (pos : ∀ z ∈ S, 0 < w z) (zero : ∀ z ∈ S, π z = 0) (div : Stride w S D)
    (budget : Budget w S β r) (live : S.Nonempty) (hk : 0 < k) (P : Multiset Q → Prop) :
    delta D (S.card+k-1) (count w S L k β (accepts π P)) r =
    (∏ z ∈ S, D/w z) * ρ^(k-1) * (Nat.stirlingSecond (S.card+k-1) k:ℤ) *
      words k (π β) P := by
  have := card_pos.mpr live
  exact leading hl positive top uniform (by omega : 0 < S.card+k-1)
    S k β P pos zero div budget (by omega)

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {P : Multiset Q → Prop} {q i : ℕ} {ρ : ℤ}

def Proper (m : Multiset Q) : Prop :=
  ∀ u v, m = u+v → u ≠ 0 → v ≠ 0 → u.sum ≠ 0

def ordered (Q : Type) [AddCommGroup Q] [Fintype Q] (k : ℕ) : ℤ := words k (0:Q) Proper

theorem lift_part {m : Multiset Q} (sub : m ≤ b.map π) :
    ∃ u ≤ b, u.map π = m := by
  obtain ⟨A,ea⟩ := entries_of b
  have eq : entries (fun i => π i.1) A = b.map π := by
    rw [← ea,entries,entries,Multiset.map_map]
    rfl
  rw [← eq] at sub
  obtain ⟨T,ts,he⟩ := entries_part sub
  exact ⟨entries Prod.fst T,by rw [← ea]; exact entries_mono ts _,by
    rw [entries,Multiset.map_map]; exact he⟩

theorem proper_iff : accepts π Proper b ↔ Unsplit π b := by
  constructor
  · intro test u v eq one two zero
    apply test (u.map π) (v.map π) (by rw [eq,Multiset.map_add])
      (mt Multiset.map_eq_zero.mp one) (mt Multiset.map_eq_zero.mp two)
    rwa [← AddMonoidHom.map_multiset_sum]
  intro no u v eq one two zero
  have le : u ≤ b.map π := by rw [eq]; exact Multiset.le_add_right ..
  obtain ⟨x,sub,ex⟩ := lift_part le
  obtain ⟨y,eb⟩ := Multiset.le_iff_exists_add.mp sub
  rw [eb,Multiset.map_add,ex] at eq
  have ey := add_left_cancel eq
  apply no x y eb (by intro e; rw [e,Multiset.map_zero] at ex; exact one ex.symm)
    (by intro e; rw [e,Multiset.map_zero] at ey; exact two ey.symm)
  rw [AddMonoidHom.map_multiset_sum,ex,zero]

variable {M X Y Z : Multiset (ℤ × H)} {V : Finset (ℤ × H)} {t t' : ℤ × H}

theorem Level.projection (lev : Level H d p C) (seed : Seed (step H) p C V M)
    (pure : Supported V M) (small : Gaps V Z) (low : Above (step H) 1 Z)
    (big : Above (step H) ((C:ℤ)*p) Y) (total : residue V Y.sum = 0) :
    Guard (Extend V M) (Z+Y) ↔ accepts (residue V) Proper Y := by
  rw [proper_iff]
  refine ⟨?_,gaps_guard pure small⟩
  intro guard a b eq one two zero
  have left := (big.restrict (show a ≤ Y by rw [eq]; exact Multiset.le_add_right ..)).sum_big
    lev.positive one
  have right := (big.restrict (show b ≤ Y by rw [eq]; exact Multiset.le_add_left ..)).sum_big
    lev.positive two
  have non := low.nonneg
  rw [eq,Multiset.sum_add,map_add,zero,zero_add] at total
  have la := lev.high seed left (Multiset.zero_le M) (by rw [zero,Multiset.sum_zero,map_zero])
  have rb := lev.high seed (t := (Z+b).sum) (by rw [Multiset.sum_add,map_add]; omega)
    (Multiset.zero_le M) (by rw [Multiset.sum_add,map_add,small.zero le_rfl,total,
      zero_add,Multiset.sum_zero,map_zero])
  have e := (guard a (Z+b) (by rw [eq,add_left_comm]) la rb).resolve_left one
  have size := congrArg Multiset.card e
  rw [Multiset.card_add,Multiset.card_zero] at size
  exact two (Multiset.card_eq_zero.mp (by omega))

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}
variable {V : Finset (ℤ × H)} {i : ℕ}

structure Core (w : G →+ ℤ) (U : Finset G) (C : ℕ) (p L : ℤ) (j : Frame G) : Prop where
  valid : Valid w U C p L j
  live : (active U C j.1).Nonempty
  pure : Supported (active U C j.1) j.1
  gaps : Gaps (active U C j.1) j.2.1

theorem Core.offset_zero {U : Finset G} {j : Frame G} (c : Core w U C p L j) :
    residue (active U C j.1) (offset j) = 0 := by
  rw [offset,map_sub,c.pure.vanish,c.gaps.zero le_rfl,sub_zero]

theorem Level.reduction (lev : Level H d p C)
    (c : Core (step H) U C p ((C:ℤ)*p) j) (lo : (C:ℤ)*p-1 ≤ r) :
    volume (step H) U C p ((C:ℤ)*p) j r =
      count (step H) (active U C j.1) ((C:ℤ)*p) j.2.2 (offset j)
        (accepts (residue (active U C j.1)) Proper) r := by
  rw [lev.bijection c.valid c.live lo,count,count]
  have test (x y) (sx : Supported (active U C j.1) x)
      (inside : Inside (step H) ((C:ℤ)*p) r y) (eq : offset j+x.sum = y.sum) :
      Guard (Extend (active U C j.1) j.1) (j.2.1+y) ↔
        accepts (residue (active U C j.1)) Proper y := by
    apply lev.projection c.valid.seed c.pure c.gaps c.valid.low.above inside.above
    rw [← eq,map_add,c.offset_zero,sx.vanish,zero_add]
  congr 2
  ext t
  constructor
  · rintro ⟨sx,inside,num,good,eq⟩
    exact ⟨sx,inside,num,(test t.1 t.2 sx inside eq).mp good,eq⟩
  rintro ⟨sx,inside,num,good,eq⟩
  exact ⟨sx,inside,num,(test t.1 t.2 sx inside eq).mpr good,eq⟩

theorem proper_packet {m : Multiset Q}
    (least : ∀ u ≤ m, u.sum = 0 → u = 0 ∨ u = m) : Proper m := by
  intro a b eq ha hb zero
  have le : a ≤ m := by rw [eq]; exact Multiset.le_add_right ..
  have same := (least a le zero).resolve_left ha
  exact hb (add_left_cancel (show a+b = a+0 by rw [← eq,same,add_zero]))

theorem Level.core_delta [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 < D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r)
    (c : Core (step H) U C p ((C:ℤ)*p) j)
    (num : j.2.2 = i+1) (len : Attained (Residues (active U C j.1)) (i+1)) :
    0 < delta D ((active U C j.1).card+i)
      (volume (step H) U C p ((C:ℤ)*p) j) r := by
  have top := (max_le_iff.mp lo).1
  rw [delta_congr pos.le (fun s hs => lev.reduction c (top.trans hs)),num]
  obtain ⟨m,size,zero,least⟩ := packet len
  refine projected_many step_windows (fun z hz => (c.valid.seed.ok z hz).1) lev.positive c.live pos
    top (accepts_periodic (div.restrict (active_sub ..)) (fun _ hz => residue_zero hz) _)
    (c.valid.budget ok lo) size (c.offset_zero.trans zero.symm) ?_
  intro b hb
  rw [accepts,hb]
  exact proper_packet least

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}
variable {V : Finset (ℤ × H)} {i : ℕ}

def gapSet (w : G →+ ℤ) (S : Finset G) :=
  {b : Multiset G | Above w 1 b ∧ Gaps S b}

def makeFrame (S : Finset G) (C : ℕ) (b : Multiset G) : Frame G :=
  (C • S.val,b,davenport (Residues S))

omit [AddCommGroup G] in
theorem active_full {U S : Finset G} (sub : S ⊆ U) (hc : 0 < C)
    : active U C (C • S.val) = S :=
  primary_active sub hc 1

theorem Level.gap_bound (lev : Level H d p C) {M Z : Multiset (ℤ × H)}
    (seed : Seed (step H) p C V M) (pure : Supported V M) (gaps : Gaps V Z) :
    step H Z.sum < (C:ℤ)*p := by
  by_cases empty : Z = 0
  · rw [empty,Multiset.sum_zero,map_zero]
    exact lev.positive
  by_contra! large
  have props := gaps Z le_rfl empty
  exact props.2 ((coin_iff pure).mpr (lev.high seed large (Multiset.zero_le M)
    (by rw [props.1,Multiset.sum_zero,map_zero])))

theorem Level.real_base [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (sub : V ⊆ U) (live : V.Nonempty) {Z : Multiset (ℤ × H)} (hit : Z ∈ gapSet (step H) V) :
    Core (step H) U C p ((C:ℤ)*p) (makeFrame V C Z) := by
  obtain ⟨g,hg⟩ := live
  have _ := finite_residues hg (show 0 < g.1 from (ok g (sub hg)).1)
  have size := davenport_pos (Residues V)
  let k := davenport (Residues V)
  have old := primary_valid ok sub lev.hc size ((C:ℤ)*p)
  have seed : Seed (step H) p C V (C • V.val) := by
    have e := old.seed
    rw [primary_active sub lev.hc] at e
    exact e
  have pure : Supported V (C • V.val) := primary_sub V C k
  have small := lev.gap_bound seed pure hit.2
  have same : active U C (makeFrame V C Z).1 = V := primary_active sub lev.hc k
  refine ⟨⟨old.seed,old.sub,old.le,?_,?_⟩,?_,?_,?_⟩
  · intro z hz
    have := part_cost hit.1 le_rfl hz
    exact ⟨hit.1 z hz,by omega⟩
  · change 0 < Z.card+davenport (Residues V)
    omega
  · rw [same]; exact ⟨_,hg⟩
  · rw [same]; exact pure
  rw [same]; exact hit.2

theorem Level.real [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (sub : V ⊆ U) (live : V.Nonempty) {Z : Multiset (ℤ × H)} (hit : Z ∈ gapSet (step H) V) :
    makeFrame V C Z ∈ Census.frames (step H) U C p ((C:ℤ)*p) := by
  have c := lev.real_base ok sub live hit
  obtain ⟨g,hg⟩ := live
  have _ := finite_residues hg (show 0 < g.1 from (ok g (sub hg)).1)
  have size := davenport_pos (Residues V)
  obtain ⟨i,eq⟩ := Nat.exists_eq_succ_of_ne_zero size.ne'
  have len := davenport_attained (Residues V)
  rw [eq] at len
  have pos : ∀ z ∈ U, 0 < step H z := fun z hz => (ok z hz).1
  have big := Int.natCast_pos.mpr (stride_pos pos)
  apply appears big.le
  apply lev.core_delta ok big (stride_ok pos) le_rfl c eq
  change Attained (Residues (active U C (C • V.val))) (i+1)
  rwa [active_full sub lev.hc]

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}
variable {V : Finset (ℤ × H)} {i : ℕ}

def orderedCount (Q : Type) [AddCommGroup Q] (k : ℕ) : ℤ :=
  if h : Finite Q then @ordered Q _ (@Fintype.ofFinite Q h) k else 0

theorem ordered_eq (Q : Type) [AddCommGroup Q] [Fintype Q] (k : ℕ) :
    orderedCount Q k = ordered Q k := by
  rw [orderedCount,dite_eq_left (inferInstance : Finite Q)]
  congr 1
  exact Subsingleton.elim ..

def term (H : Type) [AddCommGroup H] [Fintype H] (D : ℤ) (V : Finset (ℤ × H)) :=
  let Q := Residues V
  let k := davenport Q
  let ρ := D*(Fintype.card H:ℤ)/(Nat.card Q:ℤ)
  factor (step H) V D ρ (score V) k * orderedCount Q k

theorem Level.term [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 < D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r)
    (sub : V ⊆ U) (live : V.Nonempty) {Z : Multiset (ℤ × H)} (hit : Z ∈ gapSet (step H) V) :
    delta D (score V) (volume (step H) U C p ((C:ℤ)*p) (makeFrame V C Z)) r =
      Census.term H D V := by
  have c := lev.real_base ok sub live hit
  have top := (max_le_iff.mp lo).1
  have seed := c.valid.seed
  have budget := c.valid.budget ok lo
  have off := c.offset_zero
  have same : active U C (makeFrame V C Z).1 = V :=
    active_full sub lev.hc
  rw [delta_congr pos.le (fun s hs => lev.reduction c (top.trans hs)),same]
  rw [same] at seed budget off
  obtain ⟨g,hg⟩ := live
  have _ := finite_residues hg (show 0 < g.1 from (ok g (sub hg)).1)
  let _ := Fintype.ofFinite (Residues V)
  obtain ⟨q,step⟩ := div g (sub hg)
  have null : residue V (q • g) = 0 := by rw [map_nsmul,residue_zero hg,smul_zero]
  have unif := equal_fibers step_windows lev.positive pos step null (onto V)
  have size := uniform_size unif
  rw [strip_size H lev.positive pos] at size
  have lift : D*(Fintype.card H:ℤ)/(Nat.card (Residues V):ℤ) =
      lifts step_windows (residue V) ((C:ℤ)*p) D := by
    rw [Nat.card_eq_fintype_card,size,Int.mul_ediv_cancel _ (by
      exact_mod_cast (Fintype.card_pos (α := Residues V)).ne')]
  unfold Census.term
  simp only [lift,ordered_eq,ordered]
  rw [← off]
  exact top_difference lev.positive pos.le top unif (fun z hz => (seed.ok z hz).1)
    (fun _ hz => residue_zero hz) (div.restrict sub) budget ⟨_,hg⟩
    (davenport_pos (Residues V)) Proper

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}
variable {V : Finset (ℤ × H)} {i : ℕ}

def leaders (U : Finset G) := (supports U).filter fun S => rank U = score S

def Peak (U : Finset G) (C : ℕ) (j : Frame G) :=
  (active U C j.1).Nonempty ∧ 0 < j.2.2 ∧ (active U C j.1).card+j.2.2 = rank U+1

def Level.peaks [Fintype H] (lev : Level H d p C) (U : Finset (ℤ × H)) :=
  (lev.frames U ((C:ℤ)*p)).toFinset.filter (Peak U C)

theorem leader_iff {U S : Finset G} :
    S ∈ leaders U ↔ (S ⊆ U ∧ S.Nonempty) ∧ rank U = score S := by
  rw [leaders,mem_filter,support_iff]

theorem rank_positive [Fintype H] (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (live : U.Nonempty) : 0 < rank U := by
  have bound := score_le (Subset.rfl : U ⊆ U) live
  have width := card_pos.mpr live
  obtain ⟨g,hg⟩ := live
  have _ := finite_residues hg (show 0 < g.1 from (ok g hg).1)
  have len := davenport_pos (Residues U)
  unfold score at bound
  omega

theorem Level.off [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p) (live : U.Nonempty)
    (pos : 0 ≤ D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r)
    (hit : j ∈ Census.frames (step H) U C p ((C:ℤ)*p)) (miss : ¬Peak U C j) :
    delta D (rank U) (volume (step H) U C p ((C:ℤ)*p) j) r = 0 := by
  have hi := rank_positive ok live
  have v := valid ok hit
  have top := (max_le_iff.mp lo).1
  apply Vanish.delta_eq _ (le_refl r)
  rcases (active U C j.1).eq_empty_or_nonempty with empty|many
  · apply constant_vanish pos hi
    intro s hs
    rw [volume,volume,Set.Subset.antisymm (fixed_piece v ok empty (lo.trans hs))
      (fixed_piece v ok empty (by omega))]
  have sub := active_sub U C j.1
  have per := lev.stride v.seed v.low.above (div.restrict sub) pos
  have size : (active U C j.1).card+j.2.2 ≤ rank U := by
    have le := score_le sub many
    have bound := lev.max_large v many hit
    have ne : 0 < j.2.2 → (active U C j.1).card+j.2.2 ≠ rank U+1 :=
      fun hk eq => miss ⟨many,hk,eq⟩
    obtain ⟨g,hg⟩ := many
    have _ := finite_residues hg (show 0 < g.1 from (v.seed.ok g hg).1)
    have enough := davenport_pos (Residues (active U C j.1))
    unfold score at le
    omega
  exact (law step_windows lev.positive pos top hi size (fun z hz => (v.seed.ok z hz).1)
    per (v.budget ok lo)).congr pos (fun _ hs => (lev.bijection v many (top.trans hs)).symm)

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}
variable {V : Finset (ℤ × H)} {i : ℕ}

theorem Level.describe [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p) (hj : j ∈ lev.peaks U) :
    active U C j.1 ∈ leaders U ∧ j.2.1 ∈ gapSet (step H) (active U C j.1) ∧
      j = makeFrame (active U C j.1) C j.2.1 := by
  obtain ⟨mem,live,many,eq⟩ := mem_filter.mp hj
  have hit := (Set.Finite.mem_toFinset _).mp mem
  have low := (valid ok hit).low.above
  obtain ⟨r,t,ht⟩ := hit
  obtain ⟨win,_,pure,gaps,len,_⟩ := lev.top_frame ok ht live many eq
  exact ⟨leader_iff.mpr ⟨⟨active_sub ..,live⟩,win⟩,⟨low,gaps⟩,
    Prod.ext pure (Prod.ext rfl len)⟩

theorem Level.make_peak [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (win : V ∈ leaders U) {Z : Multiset (ℤ × H)} (hit : Z ∈ gapSet (step H) V) :
    makeFrame V C Z ∈ lev.peaks U ∧ active U C (makeFrame V C Z).1 = V := by
  obtain ⟨⟨sub,live⟩,eq⟩ := leader_iff.mp win
  have same : active U C (makeFrame V C Z).1 = V := active_full sub lev.hc
  refine ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (lev.real ok sub live hit),?_⟩,same⟩
  rw [Peak,same]
  have size := card_pos.mpr live
  obtain ⟨g,hg⟩ := live
  have _ := finite_residues hg (show 0 < g.1 from (ok g (sub hg)).1)
  have len := davenport_pos (Residues V)
  refine ⟨⟨_,hg⟩,len,?_⟩
  change V.card+davenport (Residues V) = rank U+1
  rw [eq,score]
  omega

theorem Level.gap_count [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p) (win : V ∈ leaders U) :
    (gapSet (step H) V).Finite ∧
      ((lev.peaks U).filter fun j => active U C j.1 = V).card = (gapSet (step H) V).ncard := by
  let F := (lev.peaks U).filter fun j => active U C j.1 = V
  have e : gapSet (step H) V = ↑(F.image (fun j => j.2.1)) := by
    ext Z
    constructor
    · intro h
      have peak := lev.make_peak ok win h
      exact mem_image.mpr ⟨makeFrame V C Z,mem_filter.mpr peak,rfl⟩
    intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨mem,eq⟩ := mem_filter.mp hj
    rw [← eq]
    exact (lev.describe ok mem).2.1
  rw [e,Set.ncard_coe_finset]
  refine ⟨finite_toSet _,(card_image_iff.mpr ?_).symm⟩
  intro a ha b hb eq
  obtain ⟨ma,ea⟩ := mem_filter.mp ha
  obtain ⟨mb,eb⟩ := mem_filter.mp hb
  change a.2.1 = b.2.1 at eq
  have aeq := (lev.describe ok ma).2.2
  have beq := (lev.describe ok mb).2.2
  rw [ea,eq] at aeq
  rw [eb] at beq
  exact aeq.trans beq.symm

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}
variable {V : Finset (ℤ × H)} {i : ℕ}

theorem Level.peak_term [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 < D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r)
    (hj : j ∈ lev.peaks U) :
    delta D (rank U) (volume (step H) U C p ((C:ℤ)*p) j) r =
      Census.term H D (active U C j.1) := by
  obtain ⟨win,small,eq⟩ := lev.describe ok hj
  obtain ⟨⟨sub,live⟩,best⟩ := leader_iff.mp win
  have e := lev.term ok pos div lo sub live small
  rw [← eq,← best] at e
  exact e

theorem Level.whole [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p) (live : U.Nonempty)
    (pos : 0 < D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r) :
    delta D (rank U) (total (step H) U p) r =
      ∑ V ∈ leaders U, ((gapSet (step H) V).ncard:ℤ) * Census.term H D V := by
  let F := fun j => delta D (rank U) (volume (step H) U C p ((C:ℤ)*p) j) r
  have eq : ∑ j ∈ lev.peaks U, F j =
      ∑ j ∈ (lev.frames U ((C:ℤ)*p)).toFinset, F j := by
    apply sum_subset (filter_subset ..)
    intro j mem out
    exact lev.off ok live pos.le div lo ((Set.Finite.mem_toFinset _).mp mem)
      (fun e => out (mem_filter.mpr ⟨mem,e⟩))
  have cover : ∀ j ∈ lev.peaks U, active U C j.1 ∈ leaders U :=
    fun _ hj => (lev.describe ok hj).1
  rw [lev.delta_total _ _ pos.le,← eq,← sum_fiberwise_of_maps_to
    (g := fun j => active U C j.1) cover F]
  apply sum_congr rfl
  intro V win
  have constant (j) (hj : j ∈ (lev.peaks U).filter fun j => active U C j.1 = V) :
      F j = Census.term H D V := by
    obtain ⟨mem,same⟩ := mem_filter.mp hj
    rw [← same]
    exact lev.peak_term ok pos div lo mem
  rw [sum_congr rfl constant,sum_const,nsmul_eq_mul,(lev.gap_count ok win).2]

theorem highest_difference [Fintype H] (hp : 0 < p) (cap : Cap H d)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p) (live : U.Nonempty)
    (lo : threshold U (step H) p d ≤ r) :
    let D : ℤ := stride (step H) U
    delta D (rank U) (total (step H) U p) r =
      ∑ V ∈ leaders U, ((gapSet (step H) V).ncard:ℤ) *
        ((∏ z ∈ V, D / step H z) *
          (D*(Fintype.card H:ℤ)/(Nat.card (Residues V):ℤ))^(davenport (Residues V)-1) *
          (Nat.stirlingSecond (score V) (davenport (Residues V)):ℤ) *
          orderedCount (Residues V) (davenport (Residues V))) := by
  have pos : ∀ z ∈ U, 0 < step H z := fun z hz => (ok z hz).1
  exact (make_level hp cap).whole ok live (Int.natCast_pos.mpr (stride_pos pos)) (stride_ok pos) lo

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}
variable {V : Finset (ℤ × H)} {i : ℕ}

variable {n m : ℕ}

def fixedCount (w : G →+ ℤ) (U : Finset G) (p : ℤ) (n : ℕ) (r : ℤ) : ℤ :=
  ({t ∈ family w U p r | t.2.card = n}.ncard:ℤ)

variable [Fintype H]

def Level.sliceFrames (lev : Level H d p C) (U : Finset (ℤ × H)) (n : ℕ) :=
  (lev.frames U ((C:ℤ)*p)).toFinset.filter fun j => j.2.1.card+j.2.2 = n

theorem Level.slice_mem (lev : Level H d p C) :
    j ∈ lev.sliceFrames U n ↔ j ∈ Census.frames (step H) U C p ((C:ℤ)*p) ∧
      j.2.1.card+j.2.2 = n := by
  rw [sliceFrames,mem_filter,Set.Finite.mem_toFinset]

theorem Level.slice_sum (lev : Level H d p C) (U : Finset (ℤ × H)) (n : ℕ) (r : ℤ) :
    fixedCount (step H) U p n r =
      ∑ j ∈ lev.sliceFrames U n, volume (step H) U C p ((C:ℤ)*p) j r := by
  let L := (C:ℤ)*p
  have finite : {t ∈ family (step H) U p r | t.2.card = n}.Finite :=
    (lev.finite U r).subset fun _ h => h.1
  have cover : ∀ t ∈ {t ∈ family (step H) U p r | t.2.card = n},
      tag (step H) U C L t ∈ lev.sliceFrames U n :=
    fun _ h => lev.slice_mem.mpr ⟨⟨r,_,h.1,rfl⟩,(tag_size (U := U) (C := C)
      (w := step H) (L := L) rfl).symm.trans h.2⟩
  rw [fixedCount,partition finite _ _ cover]
  apply sum_congr rfl
  intro j hj
  have eq := (lev.slice_mem.mp hj).2
  have same : {t ∈ {t ∈ family (step H) U p r | t.2.card = n} | tag (step H) U C L t = j} =
      piece (step H) U C p L j r :=
    Set.ext fun _ => ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(tag_size h.2).trans eq⟩,h.2⟩⟩
  rw [same]
  rfl

theorem Level.delta_slice (lev : Level H d p C) (U : Finset (ℤ × H)) (n r)
    (pos : 0 ≤ D) (i : ℕ) :
    delta D i (fixedCount (step H) U p n) r =
      ∑ j ∈ lev.sliceFrames U n, delta D i (volume (step H) U C p ((C:ℤ)*p) j) r := by
  rw [delta_congr (h' := fun s => ∑ j ∈ lev.sliceFrames U n,
    volume (step H) U C p ((C:ℤ)*p) j s) pos (fun s _ => lev.slice_sum U n s),delta_sum]

theorem Level.slice_positive (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 < D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r)
    (eq : j.2.1.card+j.2.2 = n)
    (yes : 0 < delta D i (volume (step H) U C p ((C:ℤ)*p) j) r) :
    0 < delta D i (fixedCount (step H) U p n) r := by
  rw [lev.delta_slice _ _ _ pos.le]
  exact sum_pos' (fun _ hj => (lev.piece_rank ok pos.le div lo
    (lev.slice_mem.mp hj).1).2 _) ⟨_,lev.slice_mem.mpr ⟨appears pos.le yes,eq⟩,yes⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}
variable {V : Finset (ℤ × H)} {i : ℕ}

variable {n m : ℕ}

variable [Fintype H]

theorem Level.slice_law (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 ≤ D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ R)
    (bound : ∀ j ∈ lev.sliceFrames U n, (active U C j.1).Nonempty → 0 < j.2.2 →
      (active U C j.1).card+j.2.2 ≤ m+1) :
    Vanish R D (m+1) (fixedCount (step H) U p n) := by
  let L := (C:ℤ)*p
  have volumes : Vanish R D (m+1)
      (fun r => ∑ j ∈ lev.sliceFrames U n, volume (step H) U C p L j r) := by
    apply sum_vanish pos
    intro j hj
    have v := valid ok (lev.slice_mem.mp hj).1
    rcases (active U C j.1).eq_empty_or_nonempty with empty|many
    · apply constant_vanish pos (by omega)
      intro s hs
      rw [volume,volume,Set.Subset.antisymm (fixed_piece v ok empty (lo.trans hs))
        (fixed_piece v ok empty (by omega))]
    have top := (max_le_iff.mp lo).1
    refine Vanish.congr (f := count (step H) (active U C j.1) L j.2.2 (offset j)
      (fun b => Guard (Extend (active U C j.1) j.1) (j.2.1+b))) ?_ pos
      (fun _ hs => (lev.bijection v many (top.trans hs)).symm)
    by_cases no : j.2.2 = 0
    · rw [no]
      exact constant_vanish pos (by omega) fun _ _ => fixed_negatives _ _ _ _ _ _ _
    have sub := active_sub U C j.1
    exact law step_windows lev.positive pos top (by omega) (bound j hj many (by omega))
      (fun z hz => (v.seed.ok z hz).1) (lev.stride v.seed v.low.above (div.restrict sub) pos)
      (v.budget ok lo)
  exact volumes.congr pos fun r _ => (lev.slice_sum U n r).symm

theorem Level.slice_nonneg (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 ≤ D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r)
    (n i : ℕ) : 0 ≤ delta D i (fixedCount (step H) U p n) r := by
  rw [lev.delta_slice _ _ _ pos]
  exact sum_nonneg fun _ hj => (lev.piece_rank ok pos div lo (lev.slice_mem.mp hj).1).2 i

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}
variable {V : Finset (ℤ × H)} {i : ℕ}

variable {n m : ℕ}

variable {M X Y Z F : Multiset (ℤ × H)} {z : ℤ × H}

structure Safe (S : Finset G) (Z F : Multiset G) : Prop where
  low : ∀ u ≤ Z, u ≠ 0 → ¬ Coin S u.sum
  high : ∀ u ≤ Z, ∀ v ≤ F, v ≠ 0 → residue S (u+v).sum ≠ 0

theorem Level.extract_safe (lev : Level H d p C) (seed : Seed (step H) p C V M)
    (live : V.Nonempty) (sub : Supported V X) (big : Above (step H) ((C:ℤ)*p) (z ::ₘ F))
    (h : Pair (step H) p r (M+X) (Z+(z ::ₘ F))) : Safe V Z F := by
  have small := h.right.above.restrict (Multiset.le_add_right ..)
  have hZ : ∀ u ≤ Z, 0 ≤ step H u.sum := fun _ le => (small.restrict le).nonneg
  have tall := big.sum_big lev.positive Multiset.cons_ne_zero
  constructor
  · intro u le ne coin
    obtain ⟨v,eq⟩ := Multiset.le_iff_exists_add.mp le
    have wt := hZ v (by rw [eq]; exact Multiset.le_add_left ..)
    have high : (C:ℤ)*p ≤ step H (v+(z ::ₘ F)).sum := by rw [Multiset.sum_add,map_add]; omega
    obtain ⟨a,sa,ea⟩ := coin
    have bal := congrArg (residue V) h.eq
    rw [eq,add_assoc,Multiset.sum_add,Multiset.sum_add,map_add,map_add,sub.vanish,← ea,
      sa.vanish,zero_add,add_zero] at bal
    have left := extend_intro (Multiset.zero_le M) sa (by rw [Multiset.sum_zero,zero_add,ea])
    have right := lev.high seed high (le_refl M) bal.symm
    have guard := (lev.test seed live sub h.eq).mp h.least
    have bad := (guard _ _ (by rw [eq,add_assoc]) left right).resolve_left ne
    rw [bad,Multiset.sum_zero,map_zero] at high
    have := lev.positive
    omega
  intro u hu v hv nv zero
  obtain ⟨x,ex⟩ := Multiset.le_iff_exists_add.mp hu
  obtain ⟨y,ey⟩ := Multiset.le_iff_exists_add.mp hv
  have split : z ::ₘ F = v+(z ::ₘ y) := by rw [ey,Multiset.add_cons]
  have left := (big.restrict (show v ≤ z ::ₘ F by rw [split]; exact Multiset.le_add_right ..)).sum_big
    lev.positive nv
  have right := (big.restrict (show z ::ₘ y ≤ z ::ₘ F by rw [split]; exact Multiset.le_add_left ..)).sum_big
    lev.positive Multiset.cons_ne_zero
  have wx := hZ x (by rw [ex]; exact Multiset.le_add_left ..)
  have wu := hZ u hu
  exact lev.no_cut seed live sub h (N := u+v) (P := x+(z ::ₘ y))
    (by rw [ex,split]; ac_rfl) (by rw [Multiset.sum_add,map_add]; omega)
    (by rw [Multiset.sum_add,map_add]; omega) (Multiset.zero_le M) (by rw [zero,Multiset.sum_zero,map_zero])

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}
variable {V : Finset (ℤ × H)} {i : ℕ}

variable {n m : ℕ}

variable {M X Y Z F : Multiset (ℤ × H)} {z : ℤ × H}

omit [AddCommGroup G] [AddCommGroup Q] in
theorem map_part {f : G → Q} {s : Multiset Q} (le : s ≤ a.map f) :
    ∃ b ≤ a, b.map f = s := by
  induction s using Multiset.induction_on generalizing a with
  | empty => exact ⟨0,Multiset.zero_le _,Multiset.map_zero f⟩
  | @cons z s ih =>
    obtain ⟨t,eq⟩ := Multiset.le_iff_exists_add.mp le
    rw [Multiset.cons_add] at eq
    obtain ⟨x,hx,rfl,val⟩ := (Multiset.map_eq_cons ..).mpr eq
    obtain ⟨b,sub,hb⟩ := ih (show s ≤ (a.erase x).map f by rw [val]; exact Multiset.le_add_right ..)
    refine ⟨x ::ₘ b,?_,by rw [Multiset.map_cons,hb]⟩
    exact (Multiset.cons_le_cons x sub).trans_eq (Multiset.cons_erase hx)

theorem Safe.transfer (safe : Safe S a b) (eq : c.map (residue S) = b.map (residue S)) :
    Safe S a c := by
  refine ⟨safe.low,?_⟩
  intro u hu v hv ne zero
  obtain ⟨t,ht,et⟩ := map_part (show v.map (residue S) ≤ b.map (residue S) by
    rw [← eq]; exact Multiset.map_le_map hv)
  have nt : t ≠ 0 := by
    intro e
    rw [e,Multiset.map_zero] at et
    exact ne (Multiset.map_eq_zero.mp et.symm)
  have same := congrArg Multiset.sum et
  rw [← AddMonoidHom.map_multiset_sum,← AddMonoidHom.map_multiset_sum] at same
  apply safe.high u hu t ht nt
  rw [Multiset.sum_add,map_add,same,← map_add,← Multiset.sum_add]
  exact zero

theorem Safe.pass (safe : Safe S a b) (supp : Supported S c) {q : Residues S}
    {y : Multiset G} (eq : y.map (residue S) = q ::ₘ b.map (residue S)) :
    Guard (Extend S c) (a+y) := by
  obtain ⟨x,hx,_,hx'⟩ := (Multiset.map_eq_cons ..).mpr eq
  have next := safe.transfer hx'
  rw [← Multiset.cons_erase hx,Multiset.add_cons,guard_cons]
  intro u v decomp _ right
  obtain ⟨s,t,f,g,ha,hb,_,hv⟩ := bag_split decomp
  have small : t ≤ a := by rw [ha]; exact Multiset.le_add_left ..
  have large : g ≤ y.erase x := by rw [hb]; exact Multiset.le_add_left ..
  rw [hv] at right ⊢
  by_cases no : g = 0
  · rw [no,add_zero] at right ⊢
    exact Classical.byContradiction fun h => next.low _ small h ((coin_iff supp).mpr right)
  exact (next.high _ small _ large no (right.zero supp)).elim

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}
variable {V : Finset (ℤ × H)} {i : ℕ}

variable {n m : ℕ}

variable {M X Y Z F : Multiset (ℤ × H)} {z : ℤ × H}

def held (V : Finset G) (C : ℕ) (Z F : Multiset G) : Frame G :=
  (C • V.val,Z,F.card+1)

theorem Level.safe_delta [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 < D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r)
    (sub : V ⊆ U) (live : V.Nonempty)
    (low : Inside (step H) 1 ((C:ℤ)*p-1) Z) (safe : Safe V Z F) :
    0 < delta D (V.card+F.card)
      (volume (step H) U C p ((C:ℤ)*p) (held V C Z F)) r := by
  let j := held V C Z F
  have h := primary_valid ok sub lev.hc (Nat.succ_pos F.card) ((C:ℤ)*p)
  have v : Valid (step H) U C p ((C:ℤ)*p) j :=
    ⟨h.seed,h.sub,h.le,low,by change 0 < Z.card+(F.card+1); omega⟩
  have same : active U C j.1 = V := active_full sub lev.hc
  have many : (active U C j.1).Nonempty := same.symm ▸ live
  have seed := v.seed
  have budget := v.budget ok lo
  have supp : Supported V j.1 := primary_sub V C 1
  let a := F.map (residue V)
  let m := (residue V (offset j)-a.sum) ::ₘ a
  rw [lev.delta_volume v many pos.le lo]
  rw [same] at seed budget ⊢
  apply projected_many (m := m) step_windows (fun z hz => (ok z (sub hz)).1)
    lev.positive live pos (max_le_iff.mp lo).1 (lev.stride seed low.above (div.restrict sub) pos.le)
    budget
  · rw [show m = _ ::ₘ a from rfl,Multiset.card_cons,show a = F.map (residue V) from rfl,
      Multiset.card_map]
  · rw [show m = _ ::ₘ a from rfl,Multiset.sum_cons,sub_add_cancel]
  intro b eq
  exact safe.pass supp eq

theorem Level.safe_slice [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 < D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r)
    (sub : V ⊆ U) (live : V.Nonempty)
    (low : Inside (step H) 1 ((C:ℤ)*p-1) Z) (safe : Safe V Z F)
    (size : Z.card+(F.card+1) = n) :
    0 < delta D (V.card+F.card) (fixedCount (step H) U p n) r :=
  lev.slice_positive ok pos div lo size (lev.safe_delta ok pos div lo sub live low safe)

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}
variable {V : Finset (ℤ × H)} {i : ℕ}

variable {n m : ℕ}

variable {M X Y Z F : Multiset (ℤ × H)} {z : ℤ × H}

def Offered (w : G →+ ℤ) (U : Finset G) (L : ℤ) (n m : ℕ) : Prop :=
  ∃ (V : Finset G) (Z F : Multiset G), V ⊆ U ∧ V.Nonempty ∧ Inside w 1 (L-1) Z ∧
    Safe V Z F ∧ Z.card+(F.card+1) = n ∧ V.card+F.card = m

def offers (w : G →+ ℤ) (U : Finset G) (L : ℤ) (n : ℕ) :=
  (range (U.card+n+1)).filter (Offered w U L n)

def fixedRank (w : G →+ ℤ) (U : Finset G) (L : ℤ) (n : ℕ) :=
  (offers w U L n).sup id

theorem Offered.le {U : Finset G} (yes : Offered w U L n m) : m ≤ fixedRank w U L n := by
  have small : m < U.card+n+1 := by
    obtain ⟨V,Z,F,sub,_,_,_,size,eq⟩ := yes
    have := card_le_card sub
    omega
  exact le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr small,yes⟩)

theorem fixedRank_le {U : Finset G} (bound : ∀ i, Offered w U L n i → i ≤ m) :
    fixedRank w U L n ≤ m :=
  Finset.sup_le fun i hi => bound i (mem_filter.mp hi).2

theorem fixedRank_offer {U : Finset G} (pos : 0 < fixedRank w U L n) :
    Offered w U L n (fixedRank w U L n) := by
  have many : (offers w U L n).Nonempty := by
    by_contra! empty
    rw [fixedRank,empty,sup_empty] at pos
    exact (lt_irrefl 0) pos
  obtain ⟨i,hi,eq⟩ := exists_mem_eq_sup _ many id
  rw [fixedRank,eq]
  exact (mem_filter.mp hi).2

theorem Level.offered [Fintype H] (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (hj : j ∈ lev.sliceFrames U n) (live : (active U C j.1).Nonempty) (hk : 0 < j.2.2) :
    Offered (step H) U ((C:ℤ)*p) n ((active U C j.1).card+j.2.2-1) := by
  obtain ⟨hit,num⟩ := lev.slice_mem.mp hj
  have v := valid ok hit
  obtain ⟨s,t,ht⟩ := hit
  obtain ⟨x,y,sub,inside,card,eq⟩ := decompose ht
  obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < y.card))
  obtain ⟨f,ef⟩ := Multiset.exists_cons_of_mem hz
  subst t
  subst y
  rw [Multiset.card_cons] at card
  exact ⟨_,_,_,active_sub U C j.1,live,v.low,lev.extract_safe v.seed live sub inside.above ht.1.2,
    by omega,by omega⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}
variable {U : Finset (ℤ × H)} {j : Frame (ℤ × H)} {t : Multiset (ℤ × H) × Multiset (ℤ × H)}
variable {V : Finset (ℤ × H)} {i : ℕ}

variable {n m : ℕ}

variable {M X Y Z F : Multiset (ℤ × H)} {z : ℤ × H}

variable [Fintype H]

theorem Level.fixed_law (lev : Level H d p C) (n : ℕ)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 ≤ D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ R) :
    Vanish R D (fixedRank (step H) U ((C:ℤ)*p) n+1) (fixedCount (step H) U p n) := by
  apply lev.slice_law ok pos div lo
  intro j hj live hk
  have := (lev.offered ok hj live hk).le
  omega

theorem Level.fixed_exact (lev : Level H d p C) (n : ℕ)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 < D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r) :
    let m := fixedRank (step H) U ((C:ℤ)*p) n
    let f := fixedCount (step H) U p n
    (∀ i, 0 ≤ delta D i f r) ∧ (0 < m → 0 < delta D m f r) ∧ delta D (m+1) f r = 0 := by
  refine ⟨lev.slice_nonneg ok pos.le div lo n,?_,(lev.fixed_law n ok pos.le div lo).delta_eq le_rfl⟩
  intro non
  obtain ⟨V,Z,F,sub,live,low,safe,size,eq⟩ := fixedRank_offer non
  rw [← eq]
  exact lev.safe_slice ok pos div lo sub live low safe size

theorem fixed_exact (n : ℕ) (hp : 0 < p) (cap : Cap H d)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p) (lo : threshold U (step H) p d ≤ r) :
    let D : ℤ := stride (step H) U
    let m := fixedRank (step H) U ((copies p d:ℤ)*p) n
    let f := fixedCount (step H) U p n
    (∀ i, 0 ≤ delta D i f r) ∧ (0 < m → 0 < delta D m f r) ∧ delta D (m+1) f r = 0 := by
  have pos : ∀ z ∈ U, 0 < step H z := fun z hz => (ok z hz).1
  exact (make_level hp cap).fixed_exact n ok (Int.natCast_pos.mpr (stride_pos pos)) (stride_ok pos) lo

theorem fixed_newton (n : ℕ) (hp : 0 < p) (cap : Cap H d)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p) (lo : threshold U (step H) p d ≤ r) (t : ℕ) :
    let D : ℤ := stride (step H) U
    let m := fixedRank (step H) U ((copies p d:ℤ)*p) n
    let f := fixedCount (step H) U p n
    f (r+t*D) = ∑ i ∈ range (m+1), (t.choose i:ℤ) * delta D i f r := by
  have pos : ∀ z ∈ U, 0 < step H z := fun z hz => (ok z hz).1
  have non := Int.natCast_nonneg (stride (step H) U)
  exact ((make_level hp cap).fixed_law n ok non (stride_ok pos) lo).newton non le_rfl t

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

variable {x : G} {q t : Q}

def points (π : G →+ Q) (a : Multiset G) : Finset Q :=
  a.powerset.toFinset.image fun u => π u.sum

theorem points_mem : q ∈ points π a ↔ ∃ u ≤ a, π u.sum = q := by
  simp only [points,mem_image,Multiset.mem_toFinset,Multiset.mem_powerset]

theorem points_zero (π : G →+ Q) (a : Multiset G) : 0 ∈ points π a :=
  points_mem.mpr ⟨0,Multiset.zero_le _,by simp⟩

theorem points_le (le : a ≤ b) : points π a ⊆ points π b := by
  intro z hz
  obtain ⟨u,hu,eq⟩ := points_mem.mp hz
  exact points_mem.mpr ⟨u,hu.trans le,eq⟩

theorem points_add : t ∈ points π (a+b) ↔ ∃ u ∈ points π a, ∃ v ∈ points π b, u+v = t := by
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := points_mem.mp h
    obtain ⟨d,eq⟩ := Multiset.le_iff_exists_add.mp hc
    obtain ⟨u,u',v,v',ha,hb,hc',_⟩ := bag_split eq
    refine ⟨_,points_mem.mpr ⟨u,by rw [ha]; exact Multiset.le_add_right ..,rfl⟩,
      _,points_mem.mpr ⟨v,by rw [hb]; exact Multiset.le_add_right ..,rfl⟩,?_⟩
    rw [hc',Multiset.sum_add,map_add]
  rintro ⟨u,hu,v,hv,rfl⟩
  obtain ⟨c,hc,rfl⟩ := points_mem.mp hu
  obtain ⟨d,hd,rfl⟩ := points_mem.mp hv
  exact points_mem.mpr ⟨c+d,add_le_add hc hd,by rw [Multiset.sum_add,map_add]⟩

def periods (T : Finset Q) : AddSubgroup Q :=
  { add_mem' := by
      intro x y hx hy z
      rw [← add_assoc]
      exact (hx z).trans (hy (z+x))
    carrier := {x | ∀ y, y ∈ T ↔ y+x ∈ T}
    zero_mem' := fun y => by simp
    neg_mem' := by
      intro x hx z
      simpa using (hx (z + -x)).symm
  }

theorem period_of_closed {T : Finset Q} (closed : ∀ x ∈ T, x+q ∈ T) : q ∈ periods T := by
  have sub : T.image (·+q) ⊆ T := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact closed z hz
  have eq := eq_of_subset_of_card_le sub
    (card_image_of_injective T (show Function.Injective (·+q) from fun _ _ e => add_right_cancel e)).ge
  intro x
  refine ⟨closed x,fun hx => ?_⟩
  obtain ⟨y,hy,val⟩ := mem_image.mp (eq.symm ▸ hx : x+q ∈ T.image (·+q))
  exact (add_right_cancel val) ▸ hy

theorem period_mono (sub : a ≤ b) : periods (points π a) ≤ periods (points π b) := by
  obtain ⟨c,rfl⟩ := Multiset.le_iff_exists_add.mp sub
  intro q hq
  apply period_of_closed
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := points_add.mp hz
  exact points_add.mpr ⟨u+q,(hq u).mp hu,v,hv,by ac_rfl⟩

theorem points_grow (no : π x ∉ periods (points π a)) :
    (points π a).card < (points π (x ::ₘ a)).card := by
  rw [← Multiset.singleton_add]
  by_contra! small
  have eq := eq_of_subset_of_card_le (points_le (Multiset.le_add_left ..)) small
  apply no
  apply period_of_closed
  intro t ht
  rw [eq]
  exact points_add.mpr ⟨π x,points_mem.mpr ⟨{x},le_rfl,by simp⟩,t,ht,add_comm ..⟩

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

def tally (π : G →+ Q) (a : Multiset G) := a.filter fun z => π z = 0

theorem tally_le (π : G →+ Q) (a : Multiset G) : tally π a ≤ a := Multiset.filter_le ..

theorem points_size (clean : ∀ z ∈ periods (points π a), z = 0) :
    a.card+1 ≤ (tally π a).card+(points π a).card := by
  induction a using Multiset.induction_on with
  | empty =>
    have := card_pos.mpr (show (points π 0).Nonempty from ⟨_,points_zero ..⟩)
    rw [Multiset.card_zero]
    omega
  | @cons x a ih =>
    have sub : a ≤ x ::ₘ a := by rw [← Multiset.singleton_add]; exact Multiset.le_add_left ..
    have prev := ih (fun _ hz => clean _ (period_mono sub hz))
    rw [Multiset.card_cons]
    unfold tally at prev ⊢
    by_cases zero : π x = 0
    · rw [Multiset.filter_cons_of_pos a (show (fun t => π t = 0) x from zero),Multiset.card_cons]
      have := card_le_card (points_le (π := π) sub)
      omega
    rw [Multiset.filter_cons_of_neg a (show ¬ (fun t => π t = 0) x from zero)]
    have := points_grow (π := π) (a := a) (x := x)
      (fun e => zero (clean _ (period_mono sub e)))
    omega

def AvoidSum (π : G →+ Q) (a b : Multiset G) : Prop :=
  ∀ u ≤ a, ∀ v ≤ b, v ≠ 0 → π (u+v).sum ≠ 0

theorem AvoidSum.grow (sep : AvoidSum π a b) :
    (points π a).card+b.card ≤ (points π (a+b)).card := by
  induction b using Multiset.induction_on with
  | empty => simp
  | @cons x b ih =>
    have sub : b ≤ x ::ₘ b := by rw [← Multiset.singleton_add]; exact Multiset.le_add_left ..
    have prev := ih (fun u hu v hv => sep u hu v (hv.trans sub))
    have no : π x ∉ periods (points π (a+b)) := by
      intro per
      have zero : -π x ∈ points π (a+b) :=
        (per (-π x)).mpr (by rw [neg_add_cancel]; exact points_zero ..)
      obtain ⟨s,hs,t,ht,eq⟩ := points_add.mp zero
      obtain ⟨u,hu,rfl⟩ := points_mem.mp hs
      obtain ⟨v,hv,rfl⟩ := points_mem.mp ht
      apply sep u hu (x ::ₘ v) (Multiset.cons_le_cons x hv) Multiset.cons_ne_zero
      rw [Multiset.sum_add,Multiset.sum_cons,map_add,map_add,add_left_comm,eq,add_neg_cancel]
    have gain := points_grow no
    rw [Multiset.card_cons,Multiset.add_cons]
    omega

theorem AvoidSum.size [Fintype Q] (sep : AvoidSum π a b)
    (clean : ∀ z ∈ periods (points π a), z = 0) :
    a.card+(b.card+1) ≤ (tally π a).card+Fintype.card Q := by
  have := points_size clean
  have := sep.grow
  have := card_le_univ (points π (a+b))
  omega

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

abbrev Reduced (π : G →+ Q) (a : Multiset G) := Q ⧸ periods (points π a)

def reduceMap (π : G →+ Q) (a : Multiset G) : Q →+ Reduced π a :=
  QuotientAddGroup.mk' _

def reduced (π : G →+ Q) (a : Multiset G) : G →+ Reduced π a :=
  (reduceMap π a).comp π

theorem reduced_apply (π : G →+ Q) (a : Multiset G) (x : G) :
    reduced π a x = reduceMap π a (π x) := rfl

theorem reduce_onto (π : G →+ Q) (a : Multiset G) : Function.Surjective (reduceMap π a) :=
  QuotientAddGroup.mk'_surjective _

theorem reduced_onto (onto : Function.Surjective π) (a : Multiset G) :
    Function.Surjective (reduced π a) := (reduce_onto π a).comp onto

theorem points_reduce {x : Q} :
    reduceMap π a x ∈ points (reduced π a) a ↔ x ∈ points π a := by
  constructor
  · intro hx
    obtain ⟨u,hu,eq⟩ := points_mem.mp hx
    have h : x-π u.sum ∈ periods (points π a) := QuotientAddGroup.eq_iff_sub_mem.mp eq.symm
    have hit : π u.sum ∈ points π a := points_mem.mpr ⟨u,hu,rfl⟩
    simpa using (h (π u.sum)).mp hit
  intro hx
  obtain ⟨u,hu,rfl⟩ := points_mem.mp hx
  exact points_mem.mpr ⟨u,hu,rfl⟩

theorem clean_reduced (π : G →+ Q) (a : Multiset G) :
    ∀ z ∈ periods (points (reduced π a) a), z = 0 := by
  intro z hz
  obtain ⟨x,rfl⟩ := reduce_onto π a z
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  intro t
  rw [← points_reduce,← points_reduce (x := t+x),map_add]
  exact hz _

theorem AvoidSum.reduce (sep : AvoidSum π a b) : AvoidSum (reduced π a) a b := by
  intro u hu v hv ne zero
  rw [Multiset.sum_add,map_add,add_eq_zero_iff_eq_neg,reduced_apply,reduced_apply,← map_neg] at zero
  have hit := points_reduce.mp (show reduceMap π a (-π v.sum) ∈ points (reduced π a) a from
    points_mem.mpr ⟨u,hu,zero⟩)
  obtain ⟨t,ht,eq⟩ := points_mem.mp hit
  exact sep t ht v hv ne (by rw [Multiset.sum_add,map_add,eq,neg_add_cancel])

theorem Safe.reduced_bound [Finite (Residues S)] (safe : Safe S a b) :
    a.card+(b.card+1) ≤ (tally (reduced (residue S) a) a).card+
      Nat.card (Reduced (residue S) a) := by
  let _ := Fintype.ofFinite (Reduced (residue S) a)
  rw [Nat.card_eq_fintype_card]
  exact (AvoidSum.reduce (π := residue S) (a := a) (b := b) safe.high).size (clean_reduced (residue S) a)

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

abbrev Plain := ℤ × Unit
abbrev weight := step Unit

variable {V U : Finset Plain} {x z : Plain} {Z F : Multiset Plain}
variable {m n q : ℕ}

def plain (t : ℤ) : Plain := (t,0)

theorem weight_plain (t : ℤ) : weight (plain t) = t := rfl

theorem weight_ext {x y : Plain} (eq : weight x = weight y) : x = y :=
  Prod.ext eq (Subsingleton.elim ..)

theorem plain_one (x : Plain) : x = weight x • plain 1 := by
  apply weight_ext
  rw [map_zsmul,weight_plain,smul_eq_mul,mul_one]

variable {φ : Plain →+ Q}

theorem plain_order (φ : Plain →+ Q) (x : Plain) :
    φ x = 0 ↔ (addOrderOf (φ (plain 1)):ℤ) ∣ weight x := by
  rw [addOrderOf_dvd_iff_zsmul_eq_zero,← map_zsmul,← plain_one]

theorem plain_size [Finite Q] (onto : Function.Surjective φ) :
    Nat.card Q ≤ addOrderOf (φ (plain 1)) := by
  let q := addOrderOf (φ (plain 1))
  have pos : 0 < (q:ℤ) := Int.natCast_pos.mpr (addOrderOf_pos _)
  let f : Fin q → Q := fun i => φ (plain (i.val:ℤ))
  have full : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := onto z
    let t := weight x % q
    have ge : 0 ≤ t := Int.emod_nonneg _ pos.ne'
    have lt : t < q := Int.emod_lt_of_pos _ pos
    refine ⟨⟨t.toNat,by omega⟩,?_⟩
    change φ (plain (t.toNat:ℤ)) = φ x
    rw [Int.toNat_of_nonneg ge,← sub_eq_zero,← map_sub,plain_order,map_sub,weight_plain]
    exact ⟨-(weight x / q),by rw [show t = weight x - q*(weight x / q) from Int.emod_def ..]; ring⟩
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective f full

theorem tally_zero {π : G →+ Q} {t : G} (hit : t ∈ tally π a) : π t = 0 :=
  (Multiset.mem_filter.mp hit).2

theorem plain_reduced [Finite (Residues V)] (safe : Safe V Z F) :
    ∃ (q : ℕ) (B : Multiset Plain), 0 < q ∧ B ≤ Z ∧
      (∀ z ∈ B, (q:ℤ) ∣ weight z) ∧ (∀ z ∈ V, (q:ℤ) ∣ weight z) ∧
      Z.card+(F.card+1) ≤ B.card+q := by
  let φ := reduced (residue V) Z
  have le := plain_size (reduced_onto (onto V) Z)
  refine ⟨_,tally φ Z,addOrderOf_pos (φ (plain 1)),tally_le ..,?_,?_,safe.reduced_bound.trans
    (Nat.add_le_add_left le _)⟩
  · intro z hz
    exact (plain_order φ z).mp (tally_zero hz)
  intro z hz
  apply (plain_order φ z).mp
  rw [show φ = reduced (residue V) Z from rfl,reduced_apply,residue_zero hz,map_zero]

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

variable {V U : Finset Plain} {x z : Plain} {Z F : Multiset Plain}
variable {m n q : ℕ}

variable {B : Multiset Plain}

theorem plain_coin (hx : x ∈ V) (pos : 0 < weight x)
    (ge : 0 ≤ weight z) (div : weight x ∣ weight z) : Coin V z := by
  obtain ⟨k,eq⟩ := div
  have non : 0 ≤ k := nonneg_of_mul_nonneg_right (eq ▸ ge) pos
  refine ⟨Multiset.replicate k.toNat x,fun y hy => (Multiset.mem_replicate.mp hy).2.symm ▸ hx,?_⟩
  apply weight_ext
  rw [Multiset.sum_replicate,map_nsmul,nsmul_eq_mul,Int.toNat_of_nonneg non,eq,mul_comm]

def scaled (q : ℕ) (x : Plain) := weight x / q

theorem scaled_sum (div : ∀ z ∈ B, (q:ℤ) ∣ weight z) :
    weight B.sum = (q:ℤ)*(B.map (scaled q)).sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | @cons z b ih =>
    rw [Multiset.sum_cons,map_add,Multiset.map_cons,Multiset.sum_cons,mul_add,
      ih (fun y hy => div y (Multiset.mem_cons_of_mem hy)),scaled,
      Int.mul_ediv_cancel' (div z (Multiset.mem_cons_self ..))]

theorem plain_small (safe : Safe V Z F) (low : Above weight 1 Z)
    (sub : B ≤ Z) (div : ∀ z ∈ B, (q:ℤ) ∣ weight z) (hx : x ∈ V)
    (pos : 0 < weight x) (eq : weight x = (q:ℤ)*m) (hm : 0 < m) :
    B.card < m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let φ := Int.castAddHom (ZMod m)
  have sep : AvoidSum φ 0 (B.map (scaled q)) := by
    intro u hu v hv ne zero
    obtain ⟨t,ht,et⟩ := map_part hv
    have null : u = 0 := le_antisymm hu (Multiset.zero_le _)
    rw [null,zero_add] at zero
    have dvd : (m:ℤ) ∣ v.sum := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero
    have non : t ≠ 0 := by
      intro e
      rw [e,Multiset.map_zero] at et
      exact ne et.symm
    apply safe.low t (ht.trans sub) non
    apply plain_coin hx pos (low.restrict (ht.trans sub)).nonneg
    rw [eq,scaled_sum (fun z hz => div z (Multiset.mem_of_le ht hz)),et]
    exact mul_dvd_mul_left _ dvd
  have count := sep.grow.trans (card_le_univ _)
  have one := card_pos.mpr (show (points φ 0).Nonempty from ⟨_,points_zero ..⟩)
  rw [Multiset.card_map,ZMod.card] at count
  omega

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

variable {V U : Finset Plain} {x z : Plain} {Z F : Multiset Plain}
variable {m n q : ℕ}

def pool (U : Finset Plain) (n q : ℕ) :=
  U.filter fun x => (q:ℤ) ∣ weight x ∧ (q:ℤ)*((n-q:ℕ):ℤ) < weight x

def choices (U : Finset Plain) (p : ℤ) (n : ℕ) :=
  (Icc 1 p.toNat).filter fun q => (pool U n q).Nonempty

def plainScore (U : Finset Plain) (n q : ℕ) :=
  (pool U n q).card+(min n q-1)

def plainRank (U : Finset Plain) (p : ℤ) (n : ℕ) :=
  (choices U p n).sup (plainScore U n)

theorem pool_mem : x ∈ pool U n q ↔
    x ∈ U ∧ (q:ℤ) ∣ weight x ∧ (q:ℤ)*((n-q:ℕ):ℤ) < weight x := mem_filter

theorem pool_sub (U : Finset Plain) (n q : ℕ) : pool U n q ⊆ U := filter_subset ..

theorem plain_rank_le (ok : ∀ z ∈ U, 1 ≤ weight z ∧ weight z ≤ p) :
    fixedRank weight U L n ≤ plainRank U p n := by
  apply fixedRank_le
  rintro i ⟨V,Z,F,sub,live,low,safe,size,eq⟩
  obtain ⟨x,hx⟩ := live
  have _ := finite_residues hx (show 0 < x.1 from (ok x (sub hx)).1)
  obtain ⟨q,B,hq,bz,db,dv,le⟩ := plain_reduced safe
  have cnt := Multiset.card_le_card bz
  have pos := Int.natCast_pos.mpr hq
  have small := Int.le_of_dvd (show 0 < weight x from (ok x (sub hx)).1) (dv x hx)
  have subset : V ⊆ pool U n q := by
    intro z hz
    refine pool_mem.mpr ⟨sub hz,dv z hz,?_⟩
    have wt : 0 < weight z := (ok z (sub hz)).1
    obtain ⟨a,ea⟩ := dv z hz
    have pa := pos_of_mul_pos_right (show 0 < (q:ℤ)*a by rw [← ea]; exact wt) pos.le
    have val : weight z = (q:ℤ)*a.toNat := by rwa [Int.toNat_of_nonneg pa.le]
    have bound := plain_small safe low.above bz db hz wt val (by omega)
    rw [val]
    exact mul_lt_mul_of_pos_left (by omega) pos
  have hit : q ∈ choices U p n := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,by
    have := (ok x (sub hx)).2
    omega⟩,x,subset hx⟩
  refine le_trans ?_ (le_sup (f := plainScore U n) hit)
  unfold plainScore
  have := card_le_card subset
  omega

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

variable {V U : Finset Plain} {x z : Plain} {Z F : Multiset Plain}
variable {m n q : ℕ}

theorem plain_repeat {a : Multiset Plain} {t : ℤ}
    (h : a ≤ Multiset.replicate m (plain t)) : weight a.sum = t*a.card := by
  have eq := Multiset.eq_replicate_card.mpr (show ∀ z ∈ a, z = plain t from
    fun z hz => (Multiset.mem_replicate.mp (Multiset.mem_of_le h hz)).2)
  conv_lhs => rw [eq]
  rw [Multiset.sum_replicate,map_nsmul,nsmul_eq_mul,weight_plain,mul_comm]

theorem pool_div {a : Multiset Plain} (supp : Supported (pool U n q) a) :
    (q:ℤ) ∣ weight a.sum := by
  induction a using Multiset.induction_on with
  | empty => simp
  | @cons y a ih =>
    rw [Multiset.sum_cons,map_add]
    exact dvd_add (pool_mem.mp (supp y (Multiset.mem_cons_self ..))).2.1
      (ih (fun z hz => supp z (Multiset.mem_cons_of_mem hz)))

theorem pool_mod (zero : residue (pool U n q) x = 0) : (q:ℤ) ∣ weight x := by
  obtain ⟨a,b,sa,sb,eq⟩ := kernel.mp zero
  rw [eq,map_sub]
  exact dvd_sub (pool_div sa) (pool_div sb)

theorem pool_safe (U : Finset Plain) (n : ℕ) (hq : 0 < q) :
    Safe (pool U n q) (Multiset.replicate (n-q) (plain q))
      (Multiset.replicate (min n q-1) (plain 1)) := by
  have pos : 0 < (q:ℤ) := by omega
  have ge : 0 ≤ (q:ℤ)*((n-q:ℕ):ℤ) := mul_nonneg pos.le (Int.natCast_nonneg _)
  constructor
  · rintro u hu ne ⟨a,sa,ea⟩
    have sz := Multiset.card_pos.mpr ne
    have le := Multiset.card_le_card hu
    rw [Multiset.card_replicate] at le
    have wt := plain_repeat hu
    have top := mul_le_mul_of_nonneg_left (show (u.card:ℤ) ≤ (n-q:ℕ) by omega) pos.le
    have live : a ≠ 0 := by
      intro e
      have plus := mul_pos pos (Int.natCast_pos.mpr sz)
      rw [e,Multiset.sum_zero] at ea
      rw [← ea,map_zero] at wt
      omega
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero live
    have above : Above weight 1 a := fun y hy => lt_of_le_of_lt ge (pool_mem.mp (sa y hy)).2.2
    have low := (pool_mem.mp (sa z hz)).2.2
    have bound := part_cost above le_rfl hz
    rw [ea] at bound
    omega
  intro u hu v hv ne zero
  have le := Multiset.card_le_card hv
  rw [Multiset.card_replicate] at le
  have many := Multiset.card_pos.mpr ne
  have div := pool_mod zero
  rw [Multiset.sum_add,map_add,plain_repeat hu,plain_repeat hv,one_mul] at div
  have dvd := (dvd_add_right (dvd_mul_right (q:ℤ) (u.card:ℤ))).mp div
  have := Int.le_of_dvd (Int.natCast_pos.mpr many) dvd
  omega

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census

noncomputable section

open scoped IndexEquality
open QuotaMoves.PacketSum

variable {ι G H Q : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]
variable {f : ι → G} {A B T : Finset ι} {w : G →+ ℤ} {π : G →+ Q}
variable {a b c u v : Multiset G} {S : Finset G}
variable {p L D r R : ℤ} {k d C : ℕ}

variable {U : Finset G} {j : Frame G} {β g : G}

variable {V U : Finset Plain} {x z : Plain} {Z F : Multiset Plain}
variable {m n q : ℕ}

theorem plain_rank_eq (ok : ∀ z ∈ U, 1 ≤ weight z ∧ weight z ≤ p)
    (hl : p ≤ L) (hn : 0 < n) : fixedRank weight U L n = plainRank U p n := by
  refine le_antisymm (plain_rank_le ok) (Finset.sup_le ?_)
  intro q hit
  obtain ⟨bounds,live⟩ := mem_filter.mp hit
  have pos := (mem_Icc.mp bounds).1
  obtain ⟨x,hx⟩ := live
  have hi := (ok x (pool_sub _ _ _ hx)).2
  have large := (pool_mem.mp hx).2.2
  have small : Inside weight 1 (L-1) (Multiset.replicate (n-q) (plain q)) := by
    intro y hy
    obtain ⟨ne,rfl⟩ := Multiset.mem_replicate.mp hy
    have le := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ ((n-q:ℕ):ℤ) by omega) (Int.natCast_nonneg q)
    rw [weight_plain]
    omega
  apply Offered.le
  refine ⟨_,_,_,pool_sub U n q,⟨x,hx⟩,small,pool_safe U n pos,?_,?_⟩
  · rw [Multiset.card_replicate,Multiset.card_replicate]
    omega
  rw [Multiset.card_replicate,plainScore]

theorem plain_exact (hp : 0 < p) (hn : 0 < n)
    (ok : ∀ z ∈ U, 1 ≤ weight z ∧ weight z ≤ p) (lo : threshold U weight p 1 ≤ r) :
    let D : ℤ := stride weight U
    let m := plainRank U p n
    let f := fixedCount weight U p n
    (∀ i, 0 ≤ delta D i f r) ∧ (0 < m → 0 < delta D m f r) ∧ delta D (m+1) f r = 0 := by
  have cap : Cap Unit 1 := cardinal_cap Unit
  have h := fixed_exact n hp cap ok lo
  have one := (make_level hp cap).hc
  have high := mul_le_mul_of_nonneg_right (show 1 ≤ (copies p 1:ℤ) by omega) hp.le
  rw [one_mul] at high
  dsimp only at h
  rw [plain_rank_eq ok high hn] at h
  exact h

end

end QuotaMoves.Census
end
