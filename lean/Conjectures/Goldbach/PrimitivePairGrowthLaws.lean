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
import Conjectures.Goldbach.PrimitivePairGrowthLaws.PartG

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

variable {P : ℕ}

def multiple (q t : ℕ) := plain ((q*t:ℕ):ℤ)

theorem pool_interval (hq : 0 < q) (P n : ℕ) :
    pool (alphabet Unit P) n q = (Icc (n-q+1) (P/q)).image (multiple q) := by
  have pos : 0 < (q:ℤ) := by omega
  ext z
  rw [pool_mem,alphabet_mem,mem_image]
  change (1 ≤ weight z ∧ weight z ≤ (P:ℤ)) ∧ (q:ℤ) ∣ weight z ∧
    (q:ℤ)*((n-q:ℕ):ℤ) < weight z ↔ _
  constructor
  · rintro ⟨⟨plus,hi⟩,⟨a,eq⟩,lt⟩
    rw [eq] at lt hi
    have gt := lt_of_mul_lt_mul_left lt pos.le
    have non : 0 ≤ a := by omega
    have ne : q*a.toNat ≤ P := by
      have h : ((q*a.toNat:ℕ):ℤ) ≤ P := by rw [Nat.cast_mul,Int.toNat_of_nonneg non]; exact hi
      omega
    refine ⟨a.toNat,mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le hq).mpr
      (by rwa [mul_comm])⟩,?_⟩
    apply weight_ext
    rw [multiple,weight_plain,Nat.cast_mul,Int.toNat_of_nonneg non,eq]
  rintro ⟨a,ha,rfl⟩
  obtain ⟨gt,le⟩ := mem_Icc.mp ha
  have hi := (Nat.le_div_iff_mul_le hq).mp le
  rw [mul_comm] at hi
  have yes := Nat.mul_pos hq (show 0 < a by omega)
  rw [multiple,weight_plain]
  refine ⟨⟨by omega,by omega⟩,by rw [Nat.cast_mul]; exact dvd_mul_right ..,?_⟩
  rw [Nat.cast_mul]
  exact mul_lt_mul_of_pos_left (by omega) pos

theorem pool_card (hq : 0 < q) (P n : ℕ) :
    (pool (alphabet Unit P) n q).card = P/q-(n-q) := by
  have inj : Function.Injective (multiple q) := by
    intro x y eq
    have h := congrArg weight eq
    rw [multiple,multiple,weight_plain,weight_plain] at h
    exact Nat.eq_of_mul_eq_mul_left hq (Int.ofNat_inj.mp h)
  rw [pool_interval hq,card_image_of_injective _ inj,Nat.card_Icc]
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

variable {P : ℕ}

def intervalRank (P n : ℕ) := max (P-n+1) (P/n+(n-1))

theorem interval_upper (P n : ℕ) :
    plainRank (alphabet Unit P) P n ≤ intervalRank P n := by
  apply Finset.sup_le
  intro q hit
  obtain ⟨bounds,live⟩ := mem_filter.mp hit
  have pos : 0 < q := (mem_Icc.mp bounds).1
  have large := card_pos.mpr live
  rw [pool_card pos] at large
  rw [plainScore,pool_card pos,intervalRank]
  by_cases le : n ≤ q
  · have ne : 0 < n ∨ n = 0 := by omega
    rcases ne with hn|hn
    · have : P/q ≤ P/n := Nat.div_le_div_left le hn
      exact le_max_of_le_right (by omega)
    subst n
    have h := Nat.div_le_self P q
    omega
  have two : 2 ≤ P/q := by omega
  have grow := Nat.le_mul_of_pos_right (P/q-2) pos
  rw [Nat.sub_mul,two_mul] at grow
  have bound := Nat.div_mul_le_self P q
  have room := Nat.mul_le_mul_right q two
  rw [two_mul] at room
  exact le_max_of_le_left (by omega)

theorem interval_eq (hn : 0 < n) (le : n ≤ P) :
    plainRank (alphabet Unit P) P n = intervalRank P n := by
  refine le_antisymm (interval_upper ..) (max_le ?_ ?_)
  · have h : (pool (alphabet Unit P) n 1).card = P-(n-1) := by
      rw [pool_card Nat.one_pos,Nat.div_one]
    have one : 1 ∈ choices (alphabet Unit P) P n :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,card_pos.mp (by omega)⟩
    refine le_trans ?_ (le_sup (f := plainScore (alphabet Unit P) n) one)
    rw [plainScore,h]
    omega
  have h := pool_card hn P n
  have pos : 1 ≤ P/n := (Nat.le_div_iff_mul_le hn).mpr (by simpa)
  have last : n ∈ choices (alphabet Unit P) P n :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,by omega⟩,card_pos.mp (by omega)⟩
  refine le_trans ?_ (le_sup (f := plainScore (alphabet Unit P) n) last)
  rw [plainScore,h]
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

variable {P : ℕ}

def byLength (P n : ℕ) := fixedCount weight (alphabet Unit P) P n

theorem interval_exact (hn : 0 < n) (le : n ≤ P)
    (lo : beginAt Unit P 1 ≤ r) :
    let D : ℤ := stride weight (alphabet Unit P)
    let m := max (P-n+1) (P/n+(n-1))
    let f := byLength P n
    (∀ i, 0 ≤ delta D i f r) ∧ 0 < delta D m f r ∧ delta D (m+1) f r = 0 := by
  have hp : 0 < (P:ℤ) := by omega
  have h := plain_exact (n := n) (U := alphabet Unit P) (r := r) hp hn
    (fun _ hz => alphabet_mem.mp hz) ((begin_eq hp).le.trans lo)
  dsimp only at h
  rw [interval_eq hn le] at h
  exact ⟨h.1,h.2.1 (by rw [intervalRank]; omega),h.2.2⟩

theorem interval_newton (hn : 0 < n) (le : n ≤ P)
    (lo : beginAt Unit P 1 ≤ r) (t : ℕ) :
    let D : ℤ := stride weight (alphabet Unit P)
    let m := max (P-n+1) (P/n+(n-1))
    let f := byLength P n
    f (r+t*D) = ∑ i ∈ range (m+1), (t.choose i:ℤ) * delta D i f r := by
  have hp : 0 < (P:ℤ) := by omega
  have cap : Cap Unit 1 := cardinal_cap Unit
  have ok : ∀ z ∈ alphabet Unit P, 1 ≤ weight z ∧ weight z ≤ P := fun _ hz => alphabet_mem.mp hz
  have h := fixed_newton n hp cap ok ((begin_eq hp).le.trans lo) t
  have one := (make_level hp cap).hc
  have high := mul_le_mul_of_nonneg_right (show 1 ≤ (copies P 1:ℤ) by omega) hp.le
  rw [one_mul] at high
  dsimp only at h
  rw [plain_rank_eq ok high hn,interval_eq hn le] at h
  exact h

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

def Allowed (S : Finset G) (M Z : Multiset G) (y : Multiset (Residues S)) : Prop :=
  (∀ t ≤ Z, t ≠ 0 → ¬ Extend S M t.sum) ∧
  ∀ a b, y = a+b → a ≠ 0 → b ≠ 0 → ∀ u ≤ Z, ∀ v ≤ M,
    residue S u.sum+a.sum ≠ residue S v.sum

theorem Level.blocked (lev : Level H d p C)
    (seed : Seed (step H) p C V M) (live : V.Nonempty)
    {A B T : Multiset (ℤ × H)} (guard : Guard (Extend V M) T)
    (bal : residue V T.sum = residue V M.sum)
    (eq : T = A+B) (non : A ≠ 0) (high : (C:ℤ)*p ≤ step H B.sum)
    (hit : Extend V M A.sum) : False := by
  obtain ⟨u,le,eu⟩ := lev.image seed live hit
  obtain ⟨v,ev⟩ := Multiset.le_iff_exists_add.mp le
  rw [eq,ev,Multiset.sum_add,Multiset.sum_add,map_add,map_add,eu] at bal
  have right := lev.high seed high (show v ≤ M by rw [ev]; exact Multiset.le_add_left ..)
    (add_left_cancel bal)
  have empty := (guard A B eq hit right).resolve_left non
  have pos := lev.positive
  rw [empty,Multiset.sum_zero,map_zero] at high
  omega

theorem Level.allowed (lev : Level H d p C)
    (seed : Seed (step H) p C V M) (live : V.Nonempty)
    (low : Above (step H) 1 Z) (big : Above (step H) ((C:ℤ)*p) Y) (yes : Y ≠ 0)
    (bal : residue V (Z+Y).sum = residue V M.sum)
    (guard : Guard (Extend V M) (Z+Y)) :
    Allowed V M Z (Y.map (residue V)) := by
  constructor
  · intro t ht nt
    obtain ⟨u,eu⟩ := Multiset.le_iff_exists_add.mp ht
    have a := (low.restrict (show u ≤ Z by rw [eu]; exact Multiset.le_add_left ..)).nonneg
    have b := big.sum_big lev.positive yes
    exact lev.blocked seed live guard bal (B := u+Y) (by rw [eu,add_assoc]) nt
      (by rw [Multiset.sum_add,map_add]; omega)
  intro a b eq ne nb u hu v hv same
  obtain ⟨t,ht,et⟩ := lift_part (show a ≤ Y.map (residue V) by rw [eq]; exact Multiset.le_add_right ..)
  obtain ⟨s,es⟩ := Multiset.le_iff_exists_add.mp ht
  obtain ⟨w,ew⟩ := Multiset.le_iff_exists_add.mp hu
  rw [es,Multiset.map_add,et] at eq
  have eb := add_left_cancel eq
  have nt : t ≠ 0 := fun e => ne (by rw [← et,e,Multiset.map_zero])
  have ns : s ≠ 0 := fun e => nb (by rw [← eb,e,Multiset.map_zero])
  have tw := (big.restrict ht).sum_big lev.positive nt
  have sw := (big.restrict (show s ≤ Y by rw [es]; exact Multiset.le_add_left ..)).sum_big lev.positive ns
  have uw := (low.restrict hu).nonneg
  have ww := (low.restrict (show w ≤ Z by rw [ew]; exact Multiset.le_add_left ..)).nonneg
  apply lev.blocked seed live guard bal (A := u+t) (B := w+s) (by rw [ew,es]; ac_rfl)
    (by intro h; have e := congrArg Multiset.card h
        rw [Multiset.card_add,Multiset.card_zero] at e; exact nt (Multiset.card_eq_zero.mp (by omega)))
    (by rw [Multiset.sum_add,map_add]; omega)
  apply lev.high seed (by rw [Multiset.sum_add,map_add]; omega) hv
  rw [Multiset.sum_add,map_add,AddMonoidHom.map_multiset_sum _ t,et]
  exact same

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

theorem Level.allowed_guard (lev : Level H d p C)
    (seed : Seed (step H) p C V M) (live : V.Nonempty)
    (pass : Allowed V M Z (Y.map (residue V))) : Guard (Extend V M) (Z+Y) := by
  intro a b eq left right
  obtain ⟨u,v,s,t,ez,ey,ea,eb⟩ := bag_split eq
  have lu : u ≤ Z := by rw [ez]; exact Multiset.le_add_right ..
  have lv : v ≤ Z := by rw [ez]; exact Multiset.le_add_left ..
  rw [ea] at left ⊢
  rw [eb] at right ⊢
  by_cases ns : s = 0
  · rw [ns,add_zero] at left ⊢
    exact Or.inl (Classical.byContradiction fun h => pass.1 u lu h left)
  by_cases nt : t = 0
  · rw [nt,add_zero] at right ⊢
    exact Or.inr (Classical.byContradiction fun h => pass.1 v lv h right)
  obtain ⟨x,hx,ex⟩ := lev.image seed live left
  exfalso
  apply pass.2 (s.map (residue V)) (t.map (residue V)) (by rw [ey,Multiset.map_add])
    (mt Multiset.map_eq_zero.mp ns) (mt Multiset.map_eq_zero.mp nt) u lu x hx
  rw [ex,Multiset.sum_add,map_add,AddMonoidHom.map_multiset_sum _ s]

theorem Level.slice_count (lev : Level H d p C)
    (v : Valid (step H) U C p ((C:ℤ)*p) j) (live : (active U C j.1).Nonempty)
    (hk : 0 < j.2.2) (lo : (C:ℤ)*p-1 ≤ r) :
    volume (step H) U C p ((C:ℤ)*p) j r =
      count (step H) (active U C j.1) ((C:ℤ)*p) j.2.2 (offset j)
        (accepts (residue (active U C j.1)) (Allowed (active U C j.1) j.1 j.2.1)) r := by
  rw [lev.bijection v live lo,count,count]
  congr 2
  ext t
  constructor
  · rintro ⟨sx,inside,size,guard,eq⟩
    refine ⟨sx,inside,size,?_,eq⟩
    have ne : t.2 ≠ 0 := Multiset.card_pos.mp (by omega)
    apply lev.allowed v.seed live v.low.above (fun z hz => (inside z hz).1) ne _ guard
    rw [Multiset.sum_add,← eq,offset,map_add,map_add,map_sub]
    have van := Supported.vanish (S := active U C j.1) (a := t.1) sx
    rw [van]
    abel
  rintro ⟨sx,inside,size,pass,eq⟩
  exact ⟨sx,inside,size,lev.allowed_guard v.seed live pass,eq⟩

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

def acceptedWords (S : Finset G) (j : Frame G) :=
  if h : Finite (Residues S) then
    @words (Residues S) _ (@Fintype.ofFinite _ h) j.2.2 (residue S (offset j)) (Allowed S j.1 j.2.1)
  else (0:ℤ)

theorem acceptedWords_eq (S : Finset G) (j : Frame G) [Fintype (Residues S)] :
    acceptedWords S j = words j.2.2 (residue S (offset j)) (Allowed S j.1 j.2.1) := by
  rw [acceptedWords,dite_eq_left (inferInstance : Finite (Residues S))]
  congr 1
  exact Subsingleton.elim ..

variable [Fintype H]

def fixedTerm (H : Type) [AddCommGroup H] [Fintype H] (D : ℤ)
    (V : Finset (ℤ × H)) (j : Frame (ℤ × H)) :=
  factor (step H) V D (D*(Fintype.card H:ℤ)/(Nat.card (Residues V):ℤ))
    (V.card+j.2.2-1) j.2.2 * acceptedWords V j

theorem Level.slice_term (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 < D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r)
    (v : Valid (step H) U C p ((C:ℤ)*p) j) (live : (active U C j.1).Nonempty)
    (hk : 0 < j.2.2) :
    delta D ((active U C j.1).card+j.2.2-1) (volume (step H) U C p ((C:ℤ)*p) j) r =
      fixedTerm H D (active U C j.1) j := by
  have top := (max_le_iff.mp lo).1
  rw [delta_congr pos.le (fun s hs => lev.slice_count v live hk (top.trans hs))]
  let V := active U C j.1
  have sub : V ⊆ U := active_sub U C j.1
  obtain ⟨g,hg⟩ := live
  have _ := finite_residues hg (show 0 < g.1 from (v.seed.ok g hg).1)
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
  unfold fixedTerm
  rw [lift,acceptedWords_eq V j]
  exact top_difference lev.positive pos.le top unif (fun z hz => (v.seed.ok z hz).1)
    (fun _ hz => residue_zero hz) (div.restrict sub) (v.budget ok lo) ⟨_,hg⟩ hk (Allowed V j.1 j.2.1)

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

def Level.tops (lev : Level H d p C) (U : Finset (ℤ × H)) (n : ℕ) :=
  (lev.sliceFrames U n).filter fun j =>
    (active U C j.1).Nonempty ∧ 0 < j.2.2 ∧
      (active U C j.1).card+j.2.2-1 = fixedRank (step H) U ((C:ℤ)*p) n

theorem Level.below (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 ≤ D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r)
    (grow : 0 < fixedRank (step H) U ((C:ℤ)*p) n)
    (hit : j ∈ lev.sliceFrames U n) (miss : j ∉ lev.tops U n) :
    delta D (fixedRank (step H) U ((C:ℤ)*p) n) (volume (step H) U C p ((C:ℤ)*p) j) r = 0 := by
  have v := valid ok (lev.slice_mem.mp hit).1
  have top := (max_le_iff.mp lo).1
  apply Vanish.delta_eq _ (le_refl r)
  rcases (active U C j.1).eq_empty_or_nonempty with empty|many
  · apply constant_vanish pos grow
    intro s hs
    rw [volume,volume,Set.Subset.antisymm (fixed_piece v ok empty (lo.trans hs))
      (fixed_piece v ok empty (by omega))]
  refine Vanish.congr (f := count (step H) (active U C j.1) ((C:ℤ)*p) j.2.2 (offset j)
    (fun b => Guard (Extend (active U C j.1) j.1) (j.2.1+b))) ?_ pos
    (fun _ hs => (lev.bijection v many (top.trans hs)).symm)
  by_cases null : j.2.2 = 0
  · rw [null]
    exact constant_vanish pos grow fun _ _ => fixed_negatives _ _ _ _ _ _ _
  have hk := Nat.pos_of_ne_zero null
  have le := (lev.offered ok hit many hk).le
  have lt := lt_of_le_of_ne le (fun eq => miss (mem_filter.mpr ⟨hit,many,hk,eq⟩))
  have sub := active_sub U C j.1
  exact law step_windows lev.positive pos top grow (by omega)
    (fun z hz => (v.seed.ok z hz).1) (lev.stride v.seed v.low.above (div.restrict sub) pos)
    (v.budget ok lo)

theorem Level.fixed_difference (lev : Level H d p C)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p)
    (pos : 0 < D) (div : Stride (step H) U D) (lo : startAt (step H) U C ((C:ℤ)*p) ≤ r)
    (grow : 0 < fixedRank (step H) U ((C:ℤ)*p) n) :
    delta D (fixedRank (step H) U ((C:ℤ)*p) n) (fixedCount (step H) U p n) r =
      ∑ j ∈ lev.tops U n, fixedTerm H D (active U C j.1) j := by
  rw [lev.delta_slice _ _ _ pos.le]
  have sub : lev.tops U n ⊆ lev.sliceFrames U n := filter_subset ..
  rw [← sum_subset sub (fun _ hit miss => lev.below ok pos.le div lo grow hit miss)]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hit,many,hk,eq⟩ := mem_filter.mp hj
  have v := valid ok (lev.slice_mem.mp hit).1
  rw [← eq]
  exact lev.slice_term ok pos div lo v many hk

theorem fixed_difference (hp : 0 < p) (cap : Cap H d)
    (ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p) (lo : threshold U (step H) p d ≤ r)
    (grow : 0 < fixedRank (step H) U ((copies p d:ℤ)*p) n) :
    let D : ℤ := stride (step H) U
    delta D (fixedRank (step H) U ((copies p d:ℤ)*p) n) (fixedCount (step H) U p n) r =
      ∑ j ∈ (make_level hp cap).tops U n, fixedTerm H D (active U (copies p d) j.1) j := by
  have pos : ∀ z ∈ U, 0 < step H z := fun z hz => (ok z hz).1
  exact (make_level hp cap).fixed_difference ok (Int.natCast_pos.mpr (stride_pos pos)) (stride_ok pos) lo grow

end

end QuotaMoves.Census
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census.Dense

noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {p L : ℤ} {s d C : ℕ}
variable {S V : Finset (ℤ × H)} {Z F X : Multiset (ℤ × H)} {x y z : ℤ × H}

omit [Fintype H] in
theorem take_one (hx : x ∈ S) : Coin S x :=
  ⟨{x}, fun _ hy => (Multiset.mem_singleton.mp hy).symm ▸ hx, Multiset.sum_singleton _⟩

omit [Fintype H] in
theorem take_more (hx : x ∈ S) (hy : Coin S y) : Coin S (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hy
  refine ⟨x ::ₘ a,?_,Multiset.sum_cons ..⟩
  intro v hv
  rcases Multiset.mem_cons.mp hv with h|h
  · rwa [h]
  exact ha v h

theorem within (sub : S ⊆ alphabet H p) (hx : x ∈ S) : 1 ≤ x.1 ∧ x.1 ≤ p :=
  alphabet_mem.mp (sub hx)

omit [Fintype H] in
theorem flip_size (y : ℤ × H) (S : Finset (ℤ × H)) : (S.image (y-·)).card = S.card :=
  card_image_of_injective S (fun _ _ eq => sub_right_injective eq)

theorem next_window (sub : S ⊆ alphabet H p) (many : (alphabet H p).card < 2*S.card)
    (high : p < y.1) (bound : ∀ x ∈ S, y.1 ≤ p+x.1) : Coin S y := by
  by_contra bad
  have sep : Disjoint S (S.image (y-·)) := by
    rw [Finset.disjoint_left]
    intro x hx hit
    obtain ⟨z,hz,eq⟩ := mem_image.mp hit
    apply bad
    rw [← sub_add_cancel y z,eq]
    exact take_more hx (take_one hz)
  have fits : S ∪ S.image (y-·) ⊆ alphabet H p := by
    intro v hv
    rcases mem_union.mp hv with hit|hit
    · exact sub hit
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hit
    have := within sub hx
    have := bound x hx
    apply alphabet_mem.mpr
    change 1 ≤ y.1-x.1 ∧ y.1-x.1 ≤ p
    omega
  have count := card_le_card fits
  rw [card_union_of_disjoint sep,flip_size] at count
  omega

theorem above_window {y : ℤ × H} (sub : S ⊆ alphabet H p) (many : (alphabet H p).card < 2*S.card)
    (high : p < y.1) : Coin S y := by
  by_cases exact_strip : ∀ x ∈ S, y.1 ≤ p+x.1
  · exact next_window sub many high exact_strip
  push Not at exact_strip
  obtain ⟨x,hx,lt⟩ := exact_strip
  have prev := above_window (y := y-x) sub many (by change p < y.1-x.1; omega)
  simpa using take_more hx prev
termination_by (y.1-p).toNat
decreasing_by
  have := within sub hx
  rw [Prod.fst_sub]
  omega

end

end QuotaMoves.Census.Dense
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census.Dense

noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {p L : ℤ} {s d C : ℕ}
variable {S V : Finset (ℤ × H)} {Z F X : Multiset (ℤ × H)} {x y z : ℤ × H}

def core (Z : Multiset (ℤ × H)) := alphabet H (Z.sum.1-1)

def marks (Z : Multiset (ℤ × H)) :=
  (core Z).filter fun x => x+x = Z.sum ∨ ∃ a ≤ Z, a.sum = x

theorem core_mem : x ∈ core Z ↔ 1 ≤ x.1 ∧ x.1 < Z.sum.1 := by
  rw [core,alphabet_mem]
  change 1 ≤ x.1 ∧ x.1 ≤ Z.sum.1-1 ↔ _
  omega

theorem core_flip (h : x ∈ core Z) : Z.sum-x ∈ core Z := by
  have := core_mem.mp h
  rw [core_mem,Prod.fst_sub]
  omega

theorem mark_mem : x ∈ marks Z ↔ x ∈ core Z ∧ (x+x = Z.sum ∨ ∃ a ≤ Z, a.sum = x) :=
  mem_filter

theorem mark_flip (h : x ∈ marks Z) : Z.sum-x ∈ marks Z := by
  obtain ⟨a,fix|⟨v,hv,eq⟩⟩ := mark_mem.mp h
  · rwa [← fix,add_sub_cancel_right]
  obtain ⟨u,e⟩ := Multiset.le_iff_exists_add.mp hv
  refine mark_mem.mpr ⟨core_flip a,Or.inr ⟨u,by rw [e]; exact Multiset.le_add_left ..,?_⟩⟩
  rw [e,Multiset.sum_add,eq,add_sub_cancel_left]

theorem block (safe : Safe S Z F) (hit : x ∈ marks Z) : x ∉ S := by
  obtain ⟨hx,fix|⟨a,ha,eq⟩⟩ := mark_mem.mp hit
  · intro h
    have lo := core_mem.mp hx
    have ne : Z ≠ 0 := by intro e; rw [e,Multiset.sum_zero] at lo; simp at lo; omega
    exact safe.low Z le_rfl ne (fix ▸ take_more h (take_one h))
  intro h
  have ne : a ≠ 0 := by
    intro e
    rw [e,Multiset.sum_zero] at eq
    have := (core_mem.mp hx).1
    rw [← eq] at this
    exact (by decide : ¬ (1:ℤ) ≤ 0) this
  exact safe.low a ha ne (eq.symm ▸ take_one h)

theorem mirror_bound (safe : Safe S Z F) (ne : Z ≠ 0) :
    2*(S ∩ core Z).card+(marks Z).card ≤ (core Z).card := by
  let A := S ∩ core Z
  let B := A.image (Z.sum-·)
  have sep : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u hu h
    obtain ⟨v,hv,eq⟩ := mem_image.mp h
    apply safe.low Z le_rfl ne
    rw [← sub_add_cancel Z.sum v,eq]
    exact take_more (mem_inter.mp hu).1 (take_one (mem_inter.mp hv).1)
  have fits : A ∪ B ⊆ core Z \ marks Z := by
    intro u hu
    rcases mem_union.mp hu with h|h
    · exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun t => block safe t (mem_inter.mp h).1⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    refine mem_sdiff.mpr ⟨core_flip (mem_inter.mp hv).2,fun t => ?_⟩
    have hit := mark_flip t
    rw [sub_sub_cancel] at hit
    exact block safe hit (mem_inter.mp hv).1
  have count := card_le_card fits
  rw [card_union_of_disjoint sep,show B = A.image (Z.sum-·) from rfl,flip_size] at count
  have sizes := card_sdiff_add_card_eq_card (show marks Z ⊆ core Z from filter_subset ..)
  change 2*A.card+_ ≤ _
  omega

end

end QuotaMoves.Census.Dense
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census.Dense

noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {p L : ℤ} {s d C : ℕ}
variable {S V : Finset (ℤ × H)} {Z F X : Multiset (ℤ × H)} {x y z : ℤ × H}

theorem split_bound (sub : S ⊆ alphabet H p)
    (top : 1 ≤ Z.sum.1) (fit : Z.sum.1 ≤ p) (no : Z.sum ∉ S) :
    S.card+(core Z).card+1 ≤ (alphabet H p).card+(S ∩ core Z).card := by
  have dis : Z.sum ∉ S ∪ core Z := by
    intro h
    rcases mem_union.mp h with hit|hit
    · exact no hit
    exact (lt_irrefl _) (core_mem.mp hit).2
  have fits : insert Z.sum (S ∪ core Z) ⊆ alphabet H p := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hit
    · exact alphabet_mem.mpr ⟨top,fit⟩
    rcases mem_union.mp hit with hit|hit
    · exact sub hit
    have h := core_mem.mp hit
    exact alphabet_mem.mpr ⟨h.1,h.2.le.trans fit⟩
  have count := card_le_card fits
  rw [card_insert_of_notMem dis] at count
  have := card_union_add_card_inter S (core Z)
  omega

theorem cost_bound (sub : S ⊆ alphabet H p) (many : (alphabet H p).card < 2*S.card)
    (safe : Safe S Z F) (lo : Above (step H) 1 Z) (ne : Z ≠ 0) :
    2*S.card+(core Z).card+(marks Z).card+2 ≤ 2*(alphabet H p).card := by
  have bad := safe.low Z le_rfl ne
  have top : 1 ≤ Z.sum.1 := lo.sum_big le_rfl ne
  have fit : Z.sum.1 ≤ p := le_of_not_gt (fun h => bad (above_window sub many h))
  have := split_bound sub top fit (fun h => bad (take_one h))
  have := mirror_bound safe ne
  omega

theorem area (lev : Level H d p C) (sub : S ⊆ alphabet H p) (live : S.Nonempty)
    (low : Inside (step H) 1 ((C:ℤ)*p-1) Z) (safe : Safe S Z F) :
    S.card*(F.card+1) ≤ (alphabet H p).card := by
  have ok : ∀ z ∈ alphabet H p, 1 ≤ step H z ∧ step H z ≤ p := fun _ h => alphabet_mem.mp h
  have pos : ∀ z ∈ alphabet H p, 0 < step H z := fun z hz => (ok z hz).1
  have big := Int.natCast_pos.mpr (stride_pos pos)
  have le := lev.area (appears big.le (lev.safe_delta ok big (stride_ok pos) le_rfl sub live low safe))
  change ((active (alphabet H p) C (C • S.val)).card:ℤ)*((F.card+1:ℕ):ℤ) ≤ _ at le
  rw [active_full sub lev.hc] at le
  rw [alphabet_size,degree]
  have hp := lev.hp
  apply Int.ofNat_le.mp
  rw [Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg hp.le]
  exact le

theorem other_bound {a k n : ℕ} (hk : 1 ≤ k) (len : k ≤ s)
    (size : a*(k+1) ≤ n) : 2*(a+k) ≤ max (n+2) (2*(s+1)) := by
  by_cases small : a ≤ 1
  · omega
  have h := Nat.mul_le_mul_left (a-2) hk
  rw [mul_one] at h
  have lead : (a-2)*k + 2*k = a*k := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ a)]
  rw [Nat.mul_add,mul_one] at size
  omega

end

end QuotaMoves.Census.Dense
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census.Dense

noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {p L : ℤ} {s d C : ℕ}
variable {S V : Finset (ℤ × H)} {Z F X : Multiset (ℤ × H)} {x y z : ℤ × H}

omit [Fintype H] in
theorem weight_min (lo : Above (step H) 1 Z) : (Z.card:ℤ) ≤ Z.sum.1 :=
  bag_positive (step H) Z lo

omit [Fintype H] in
theorem exact_part (lo : Above (step H) 1 Z) (eq : Z.sum.1 = (Z.card:ℤ))
    (sub : X ≤ Z) : X.sum.1 = (X.card:ℤ) := by
  have h := weight_min (lo.restrict sub)
  obtain ⟨a,ha⟩ := Multiset.le_iff_exists_add.mp sub
  have := weight_min (lo.restrict (show a ≤ Z by rw [ha]; exact Multiset.le_add_left ..))
  rw [ha,Multiset.sum_add,Multiset.card_add,Prod.fst_add] at eq
  omega

omit [AddCommGroup H] [Fintype H] in
theorem take_size {i : ℕ} (le : i ≤ Z.card) : ∃ a ≤ Z, a.card = i := by
  induction Z using Multiset.induction_on generalizing i with
  | empty => exact ⟨0,le_rfl,by rw [Multiset.card_zero] at *; omega⟩
  | @cons z a ih =>
    rw [Multiset.card_cons] at le
    cases i with
    | zero => exact ⟨0,Multiset.zero_le _,Multiset.card_zero⟩
    | succ j =>
      obtain ⟨b,hb,eq⟩ := ih (show j ≤ a.card by omega)
      exact ⟨_,Multiset.cons_le_cons z hb,by rw [Multiset.card_cons,eq]⟩

theorem marks_count (lo : Above (step H) 1 Z) : Z.card ≤ (marks Z).card+1 := by
  let π := AddMonoidHom.id (ℤ × H)
  have free : AvoidSum π 0 Z := by
    intro a ha b hb ne
    rw [Multiset.le_zero.mp ha,zero_add]
    have ht := weight_min (lo.restrict hb)
    have pos := Multiset.card_pos.mpr ne
    intro eq
    change b.sum = 0 at eq
    rw [eq,Prod.fst_zero] at ht
    omega
  have grow := free.grow
  rw [zero_add] at grow
  have start := Finset.card_pos.mpr (show (points π 0).Nonempty from ⟨_,points_zero ..⟩)
  have sub : points π Z ⊆ insert 0 (insert Z.sum (marks Z)) := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := points_mem.mp hu
    change a.sum ∈ _
    by_cases empty : a = 0
    · rw [empty,Multiset.sum_zero]; exact mem_insert_self ..
    apply mem_insert_of_mem
    obtain ⟨b,eq⟩ := Multiset.le_iff_exists_add.mp ha
    by_cases done : b = 0
    · rw [done,add_zero] at eq
      rw [← eq]
      exact mem_insert_self ..
    have pos := (lo.restrict (show a ≤ Z by rw [eq]; exact Multiset.le_add_right ..)).sum_big le_rfl empty
    have rest := (lo.restrict (show b ≤ Z by rw [eq]; exact Multiset.le_add_left ..)).sum_big le_rfl done
    change 1 ≤ a.sum.1 at pos
    change 1 ≤ b.sum.1 at rest
    refine mem_insert_of_mem (mark_mem.mpr ⟨core_mem.mpr ⟨pos,?_⟩, Or.inr ⟨a,?_,rfl⟩⟩)
    · rw [eq,Multiset.sum_add,Prod.fst_add]; omega
    rw [eq]; exact Multiset.le_add_right ..
  have := card_le_card sub
  have := card_insert_le (0 : ℤ × H) (insert Z.sum (marks Z))
  have := card_insert_le Z.sum (marks Z)
  omega

theorem row_hit (lo : Above (step H) 1 Z) (eq : Z.sum.1 = (Z.card:ℤ))
    {i : ℕ} (low : 1 ≤ i) (high : i < Z.card) :
    ∃ u ∈ marks Z, u.1 = (i:ℤ) := by
  obtain ⟨a,ha,sz⟩ := take_size high.le
  have wt := exact_part lo eq ha
  exact ⟨a.sum,mark_mem.mpr ⟨core_mem.mpr (by omega), Or.inr ⟨a,ha,rfl⟩⟩,by omega⟩

end

end QuotaMoves.Census.Dense
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census.Dense

noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {p L : ℤ} {s d C : ℕ}
variable {S V : Finset (ℤ × H)} {Z F X : Multiset (ℤ × H)} {x y z : ℤ × H}

def kernel (H : Type) [AddCommGroup H] [Fintype H] :=
  (univ : Finset H).filter fun a => a+a = 0

theorem kernel_pos (H : Type) [AddCommGroup H] [Fintype H] :
    0 < (kernel H).card :=
  card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,zero_add _⟩⟩

theorem kernel_bound (H : Type) [AddCommGroup H] [Fintype H] :
    (kernel H).card ≤ Fintype.card H := card_le_univ _

theorem outside (many : 1 < (kernel H).card) : ∃ b : H, ∀ a : H, a+a ≠ b := by
  by_contra! full
  have inj := Finite.injective_iff_surjective.mpr
    (show Function.Surjective (fun a : H => a+a) from full)
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp many
  exact ne (inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))

def row (Z : Multiset (ℤ × H)) (i : ℕ) :=
  (marks Z).filter fun x => x.1.toNat = i

theorem row_count (eq : Z.sum.1 = (Z.card:ℤ)) :
    (marks Z).card = ∑ i ∈ Icc 1 (Z.card-1), (row Z i).card := by
  unfold row
  rw [sum_card_fiberwise_eq_card_filter (marks Z) _ (fun x => x.1.toNat)]
  have h : ∀ x ∈ marks Z, x.1.toNat ∈ Icc 1 (Z.card-1) := by
    intro x hit
    have := core_mem.mp (mark_mem.mp hit).1
    rw [mem_Icc]
    omega
  rw [filter_true_of_mem h]

theorem middle (even : Z.card % 2 = 0) (pos : 0 < Z.card)
    (eq : Z.sum.1 = (Z.card:ℤ)) {b : H} (hb : b+b = Z.sum.2) :
    (kernel H).card ≤ (row Z (Z.card/2)).card := by
  let f : H → ℤ × H := fun a => (↑(Z.card/2),b+a)
  apply card_le_card_of_injOn f
  · intro a ha
    have h : a+a = 0 := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mark_mem.mpr ⟨core_mem.mpr ?_,Or.inl ?_⟩,?_⟩
    · change 1 ≤ ((Z.card/2:ℕ):ℤ) ∧ ((Z.card/2:ℕ):ℤ) < Z.sum.1
      omega
    · apply Prod.ext
      · change ((Z.card/2:ℕ):ℤ)+((Z.card/2:ℕ):ℤ) = Z.sum.1
        omega
      change b+a+(b+a) = Z.sum.2
      rw [add_add_add_comm,h,add_zero,hb]
    exact Int.toNat_natCast _
  intro a _ c _ e
  exact add_left_cancel (congrArg Prod.snd e : b+a = b+c)

theorem with_half (lo : Above (step H) 1 Z) (eq : Z.sum.1 = (Z.card:ℤ))
    (pos : 0 < Z.card) (even : Z.card % 2 = 0) {b : H} (hb : b+b = Z.sum.2) :
    Z.card-1+((kernel H).card-1) ≤ (marks Z).card := by
  let W := Icc 1 (Z.card-1)
  have hi : Z.card/2 ∈ W := mem_Icc.mpr (by omega)
  have low : ∑ _i ∈ W.erase (Z.card/2), 1 ≤ ∑ i ∈ W.erase (Z.card/2), (row Z i).card := by
    apply sum_le_sum
    intro i hi
    have h := mem_Icc.mp (mem_of_mem_erase hi)
    obtain ⟨u,hu,eq⟩ := row_hit lo eq h.1 (by omega)
    exact card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,by rw [eq,Int.toNat_natCast]⟩⟩
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hi] at low
  have len : W.card = Z.card-1 := by unfold W; rw [Nat.card_Icc]; omega
  have sum := add_sum_erase W (fun i => (row Z i).card) hi
  rw [row_count eq]
  have positive := kernel_pos H
  have := middle even pos eq hb
  change _ ≤ ∑ i ∈ W, (row Z i).card
  omega

end

end QuotaMoves.Census.Dense
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census.Dense

noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {p L : ℤ} {s d C : ℕ}
variable {S V : Finset (ℤ × H)} {Z F X : Multiset (ℤ × H)} {x y z : ℤ × H}

omit [Fintype H] in
theorem mixed_pair (even : Z.card % 2 = 0) (pos : 0 < Z.card)
    (no : ∀ b : H, b+b ≠ Z.sum.2) :
    ∃ x y a, x ≠ y ∧ Z = x ::ₘ y ::ₘ a := by
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp pos)
  have ne : ¬ ∀ b ∈ Z, b = x := by
    intro same
    have val := congrArg Multiset.sum (Multiset.eq_replicate_card.mpr same)
    rw [Multiset.sum_replicate] at val
    apply no ((Z.card/2) • x.2)
    rw [val,← add_smul,show Z.card/2+Z.card/2 = Z.card by omega]
    rfl
  push Not at ne
  obtain ⟨y,hy,diff⟩ := ne
  obtain ⟨u,eq⟩ := Multiset.exists_cons_of_mem hx
  rw [eq] at hy
  obtain ⟨a,ha⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hy).resolve_left diff)
  exact ⟨x,y,a,diff.symm,by rw [eq,ha]⟩

theorem two_in_row (lo : Above (step H) 1 Z) (eq : Z.sum.1 = (Z.card:ℤ))
    (mix : ∃ x y a, x ≠ y ∧ Z = x ::ₘ y ::ₘ a)
    {i : ℕ} (low : 1 ≤ i) (high : i < Z.card) : 2 ≤ (row Z i).card := by
  obtain ⟨x,y,a,diff,split⟩ := mix
  have sz := congrArg Multiset.card split
  rw [Multiset.card_cons,Multiset.card_cons] at sz
  obtain ⟨t,ht,len⟩ := take_size (show i-1 ≤ a.card by omega)
  have good (u : ℤ × H) (hu : u ::ₘ t ≤ Z) : u+t.sum ∈ row Z i := by
    have wt := exact_part lo eq hu
    rw [Multiset.sum_cons,Multiset.card_cons] at wt
    refine mem_filter.mpr ⟨mark_mem.mpr ⟨core_mem.mpr (by omega),?_⟩,by omega⟩
    exact Or.inr ⟨_,hu,Multiset.sum_cons ..⟩
  apply one_lt_card.mpr
  refine ⟨_,good x ?_,_,good y ?_,fun e => diff (add_right_cancel e)⟩
  · rw [split]
    exact Multiset.cons_le_cons _ (ht.trans (Multiset.le_cons_self ..))
  rw [split]
  exact (Multiset.cons_le_cons _ ht).trans (Multiset.le_cons_self ..)

theorem without_half (lo : Above (step H) 1 Z) (eq : Z.sum.1 = (Z.card:ℤ))
    (pos : 0 < Z.card) (even : Z.card % 2 = 0)
    (no : ∀ b : H, b+b ≠ Z.sum.2) :
    (Z.card-1)*2 ≤ (marks Z).card := by
  have pair := mixed_pair even pos no
  have le : ∑ _i ∈ Icc 1 (Z.card-1), 2 ≤ ∑ i ∈ Icc 1 (Z.card-1), (row Z i).card := by
    apply sum_le_sum
    intro i hi
    have h := mem_Icc.mp hi
    exact two_in_row lo eq pair h.1 (by omega)
  rw [sum_const,smul_eq_mul,Nat.card_Icc] at le
  rw [row_count eq]
  omega

end

end QuotaMoves.Census.Dense
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census.Dense

noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {p L : ℤ} {s d C : ℕ}
variable {S V : Finset (ℤ × H)} {Z F X : Multiset (ℤ × H)} {x y z : ℤ × H}

def extra (H : Type) [AddCommGroup H] [Fintype H] (s : ℕ) : ℕ :=
  if s % 2 = 0 then min ((kernel H).card-1) (s-1) else 0

def cost (H : Type) [AddCommGroup H] [Fintype H] (s : ℕ) :=
  (s-1)*Fintype.card H+(s-1)+extra H s+2

theorem base_cost (H : Type) [AddCommGroup H] [Fintype H] (s : ℕ) :
    2*s ≤ cost H s ∧ (s-1)*Fintype.card H < cost H s := by
  have h := Nat.mul_le_mul_left (s-1) (show 1 ≤ Fintype.card H from Fintype.card_pos)
  rw [mul_one] at h
  unfold cost
  omega

theorem marks_min (lo : Above (step H) 1 Z) (pos : 0 < Z.card) :
    cost H Z.card ≤ (core Z).card+(marks Z).card+2 := by
  have count := marks_count lo
  have wt := weight_min lo
  rw [core,alphabet_size,degree,cost]
  by_cases eq : Z.sum.1 = (Z.card:ℤ)
  · rw [show (Z.sum.1-1).toNat = Z.card-1 by omega,extra]
    split
    · next even =>
      by_cases half : ∃ b : H, b+b = Z.sum.2
      · obtain ⟨b,hb⟩ := half
        have := with_half lo eq pos even hb
        omega
      push Not at half
      have := without_half lo eq pos even half
      omega
    omega
  have low : Z.card-1+1 ≤ (Z.sum.1-1).toNat := by omega
  have le := Nat.mul_le_mul_right (Fintype.card H) low
  rw [Nat.add_mul,one_mul] at le
  have := kernel_bound H
  unfold extra
  split <;> omega

theorem offered_bound (lev : Level H d p C) (pos : 0 < s)
    (big : cost H s < (alphabet H p).card) {m : ℕ}
    (yes : Offered (step H) (alphabet H p) ((C:ℤ)*p) (s+1) m) :
    m+cost H s/2 ≤ (alphabet H p).card := by
  obtain ⟨V,Z,F,sub,live,lo,safe,len,score⟩ := yes
  by_cases single : F.card = 0
  · have sz : Z.card = s := by omega
    by_cases dense : (alphabet H p).card < 2*V.card
    · have h := cost_bound sub dense safe lo.above (Multiset.card_pos.mp (by omega))
      have v := marks_min lo.above (by omega)
      rw [sz] at v
      omega
    omega
  have le := other_bound (s := s) (by omega) (by omega) (area lev sub live lo safe)
  have := (base_cost H s).1
  omega

theorem upper (lev : Level H d p C) (pos : 0 < s)
    (big : cost H s < (alphabet H p).card) :
    fixedRank (step H) (alphabet H p) ((C:ℤ)*p) (s+1)+cost H s/2 ≤ (alphabet H p).card := by
  have h : fixedRank (step H) (alphabet H p) ((C:ℤ)*p) (s+1) ≤
      (alphabet H p).card-cost H s/2 := by
    apply fixedRank_le
    intro i hi
    have := offered_bound lev pos big hi
    omega
  omega

end

end QuotaMoves.Census.Dense
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census.Dense

noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {p L : ℤ} {s d C : ℕ}
variable {S V : Finset (ℤ × H)} {Z F X : Multiset (ℤ × H)} {x y z : ℤ × H}

omit [Fintype H] in
theorem choose_half (z : ℤ × H) (V : Finset (ℤ × H))
    (stable : ∀ v ∈ V, z-v ∈ V) (free : ∀ v ∈ V, v+v ≠ z) :
    ∃ A ⊆ V, 2*A.card = V.card ∧ (∀ v ∈ A, z.1 ≤ 2*v.1) ∧
      (∀ u ∈ A, ∀ v ∈ A, u+v ≠ z) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with empty|live
    · exact ⟨∅,empty_subset _,by simp [empty],by simp,by simp⟩
    obtain ⟨v,hv,top⟩ := exists_max_image V Prod.fst live
    let u := z-v
    have hu : u ∈ V := stable v hv
    have ne : u ≠ v := fun eq => free v hv (by rw [← sub_add_cancel z v,show z-v = v from eq])
    have rest := mem_erase.mpr ⟨ne,hu⟩
    let B := (V.erase v).erase u
    have fit : B ⊆ V := (erase_subset ..).trans (erase_subset ..)
    have same : ∀ x ∈ B, z-x ∈ B := by
      intro x hx
      obtain ⟨xu,h⟩ := mem_erase.mp hx
      obtain ⟨xv,h⟩ := mem_erase.mp h
      refine mem_erase.mpr ⟨fun eq => xv (sub_right_injective eq),mem_erase.mpr ⟨?_,stable x h⟩⟩
      intro eq
      exact xu (by rw [show u = z-v from rfl,← eq,sub_sub_cancel])
    have smaller : B ⊂ V := lt_trans (erase_ssubset rest) (erase_ssubset hv)
    obtain ⟨A,sub,size,heavy,avoid⟩ := ih B smaller same (fun x h => free x (fit h))
    have absent : v ∉ A := fun h => (mem_erase.mp (mem_of_mem_erase (sub h))).1 rfl
    have forbid (x : ℤ × H) (hx : x ∈ A) : x+v ≠ z := by
      intro eq
      exact (mem_erase.mp (sub hx)).1 (eq_sub_iff_add_eq.mpr eq)
    refine ⟨insert v A,insert_subset hv (sub.trans fit),?_,?_,?_⟩
    · rw [card_insert_of_notMem absent]
      unfold B at size
      rw [card_erase_of_mem rest,card_erase_of_mem hv] at size
      have := Finset.card_pos.mpr (show (V.erase v).Nonempty from ⟨u,rest⟩)
      rw [card_erase_of_mem hv] at this
      omega
    · intro x hx
      rcases mem_insert.mp hx with rfl|h
      · have h : z.1-x.1 ≤ x.1 := top u hu
        omega
      exact heavy x h
    intro x hx y hy
    rcases mem_insert.mp hx with rfl|h
    · rcases mem_insert.mp hy with rfl|hy
      · exact free _ hv
      rw [add_comm]
      exact forbid _ hy
    rcases mem_insert.mp hy with rfl|hy
    · exact forbid _ h
    exact avoid x h y hy

theorem choose_free (Z : Multiset (ℤ × H)) :
    ∃ A ⊆ core Z \ marks Z, 2*A.card+(marks Z).card = (core Z).card ∧
      (∀ v ∈ A, Z.sum.1 ≤ 2*v.1) ∧ (∀ u ∈ A, ∀ v ∈ A, u+v ≠ Z.sum) := by
  have same : ∀ v ∈ core Z \ marks Z, Z.sum-v ∈ core Z \ marks Z := by
    intro v hv
    obtain ⟨h,n⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨core_flip h,fun hit => n (by simpa using mark_flip hit)⟩
  have free : ∀ v ∈ core Z \ marks Z, v+v ≠ Z.sum := by
    intro v hv eq
    obtain ⟨h,n⟩ := mem_sdiff.mp hv
    exact n (mark_mem.mpr ⟨h,Or.inl eq⟩)
  obtain ⟨A,sub,size,big,no⟩ := choose_half _ _ same free
  exact ⟨A,sub,by rw [size,card_sdiff_add_card_eq_card (show marks Z ⊆ core Z from filter_subset ..)],big,no⟩

end

end QuotaMoves.Census.Dense
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census.Dense

noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {p L : ℤ} {s d C : ℕ}
variable {S V : Finset (ℤ × H)} {Z F X : Multiset (ℤ × H)} {x y z : ℤ × H}

def rest (H : Type) [AddCommGroup H] [Fintype H] (p : ℤ) (Z : Multiset (ℤ × H)) :=
  alphabet H p \ insert Z.sum (core Z)

theorem rest_size (pos : 1 ≤ Z.sum.1) (fit : Z.sum.1 ≤ p) :
    (rest H p Z).card+((core Z).card+1) = (alphabet H p).card := by
  have sub : insert Z.sum (core Z) ⊆ alphabet H p := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hit
    · exact alphabet_mem.mpr ⟨pos,fit⟩
    have h := core_mem.mp hit
    exact alphabet_mem.mpr ⟨h.1,h.2.le.trans fit⟩
  have e := card_sdiff_add_card_eq_card sub
  rw [card_insert_of_notMem (show Z.sum ∉ core Z from fun h => (lt_irrefl _) (core_mem.mp h).2)] at e
  exact e

theorem rest_mem (h : x ∈ rest H p Z) : x ∈ alphabet H p ∧ Z.sum.1 ≤ x.1 ∧ x ≠ Z.sum := by
  obtain ⟨hit,no⟩ := mem_sdiff.mp h
  have ht : 1 ≤ x.1 := (alphabet_mem.mp hit).1
  refine ⟨hit,le_of_not_gt (fun lt => no (mem_insert_of_mem (core_mem.mpr ⟨ht,lt⟩))),?_⟩
  intro eq
  exact no (mem_insert.mpr (Or.inl eq))

structure Layout (Z : Multiset (ℤ × H)) (V : Finset (ℤ × H)) : Prop where
  weight : ∀ x ∈ V, Z.sum.1 ≤ 2*x.1
  miss : ∀ x ∈ V, x ≠ Z.sum ∧ x ∉ marks Z
  apart : ∀ x ∈ V, ∀ y ∈ V, x+y ≠ Z.sum

theorem build (pos : 1 ≤ Z.sum.1) (fit : Z.sum.1 ≤ p) :
    ∃ V ⊆ alphabet H p, Layout Z V ∧
      2*V.card+(core Z).card+(marks Z).card+2 = 2*(alphabet H p).card := by
  obtain ⟨A,sub,size,heavy,no⟩ := choose_free Z
  have one : ∀ x ∈ A, x ∈ core Z := fun _ hx => (mem_sdiff.mp (sub hx)).1
  have sep : Disjoint A (rest H p Z) := by
    rw [Finset.disjoint_left]
    exact fun x hx h => (mem_sdiff.mp h).2 (mem_insert_of_mem (one x hx))
  have all : A ∪ rest H p Z ⊆ alphabet H p := by
    intro x hx
    rcases mem_union.mp hx with a|r
    · have h := core_mem.mp (one x a)
      exact alphabet_mem.mpr ⟨h.1,h.2.le.trans fit⟩
    exact (rest_mem r).1
  refine ⟨_,all,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    rcases mem_union.mp hx with a|r
    · exact heavy x a
    have := (rest_mem r).2.1
    omega
  · intro x hx
    rcases mem_union.mp hx with a|r
    · refine ⟨?_,(mem_sdiff.mp (sub a)).2⟩
      intro eq
      have := (core_mem.mp (one x a)).2
      rw [eq] at this
      exact (lt_irrefl _) this
    have h := rest_mem r
    exact ⟨h.2.2,fun hit => (not_lt.mpr h.2.1) (core_mem.mp (mark_mem.mp hit).1).2⟩
  · intro x hx y hy eq
    have xw := (within all hx).1
    have yw := (within all hy).1
    have coord := congrArg Prod.fst eq
    rw [Prod.fst_add] at coord
    apply no x _ y _ eq
    · exact (mem_union.mp hx).resolve_right fun r => by have := (rest_mem r).2.1; omega
    exact (mem_union.mp hy).resolve_right fun r => by have := (rest_mem r).2.1; omega
  rw [card_union_of_disjoint sep]
  have := rest_size pos fit
  omega

end

end QuotaMoves.Census.Dense
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census.Dense

noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {p L : ℤ} {s d C : ℕ}
variable {S V : Finset (ℤ × H)} {Z F X : Multiset (ℤ × H)} {x y z : ℤ × H}

theorem proper_or_all (lo : Above (step H) 1 Z) (le : X ≤ Z) (ne : X ≠ 0) :
    1 ≤ X.sum.1 ∧ (X.sum = Z.sum ∨ (X.sum.1 < Z.sum.1 ∧ X.sum ∈ marks Z)) := by
  have pos : 1 ≤ X.sum.1 := (lo.restrict le).sum_big le_rfl ne
  refine ⟨pos,?_⟩
  obtain ⟨b,eq⟩ := Multiset.le_iff_exists_add.mp le
  by_cases done : b = 0
  · rw [done,add_zero] at eq
    exact Or.inl (by rw [eq])
  have sub : b ≤ Z := by rw [eq]; exact Multiset.le_add_left ..
  have rest : 1 ≤ b.sum.1 := (lo.restrict sub).sum_big le_rfl done
  have lt : X.sum.1 < Z.sum.1 := by rw [eq,Multiset.sum_add,Prod.fst_add]; omega
  exact Or.inr ⟨lt,mark_mem.mpr ⟨core_mem.mpr ⟨pos,lt⟩,Or.inr
    ⟨X,by rw [eq]; exact Multiset.le_add_right ..,rfl⟩⟩⟩

theorem Layout.safe (good : Layout Z V) (sub : V ⊆ alphabet H p)
    (lo : Above (step H) 1 Z) : Safe V Z 0 := by
  constructor
  · intro a ha ne coin
    obtain ⟨pos,part⟩ := proper_or_all lo ha ne
    obtain ⟨b,hb,eq⟩ := coin
    have nb : b ≠ 0 := by
      intro e
      rw [e,Multiset.sum_zero] at eq
      rw [← eq,Prod.fst_zero] at pos
      omega
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero nb
    have vx := hb x hx
    obtain ⟨t,et⟩ := Multiset.exists_cons_of_mem hx
    rw [et,Multiset.sum_cons] at eq
    by_cases done : t = 0
    · rw [done,Multiset.sum_zero,add_zero] at eq
      have miss := good.miss x vx
      rcases part with h|h
      · exact miss.1 (eq.trans h)
      exact miss.2 (eq.symm ▸ h.2)
    obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero done
    have vy := hb y (by rw [et]; exact Multiset.mem_cons_of_mem hy)
    obtain ⟨u,eu⟩ := Multiset.exists_cons_of_mem hy
    have low : Above (step H) 1 u := by
      intro z hz
      exact (within sub (hb z (by rw [et,eu]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz)))).1
    rw [eu,Multiset.sum_cons] at eq
    have coord := congrArg Prod.fst eq
    rw [Prod.fst_add,Prod.fst_add] at coord
    have xw := good.weight x vx
    have yw := good.weight y vy
    have wt := weight_min low
    rcases part with h|h
    · have all := congrArg Prod.fst h
      have empty : u = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [empty,Multiset.sum_zero,add_zero] at eq
      exact good.apart _ vx _ vy (eq.trans h)
    omega
  exact fun _ _ _ le ne => (ne (Multiset.le_zero.mp le)).elim

theorem realize (lo : Inside (step H) 1 (L-1) Z) (pos : 1 ≤ Z.sum.1) (fit : Z.sum.1 ≤ p)
    (small : (core Z).card+(marks Z).card+2 ≤ cost H Z.card)
    (big : cost H Z.card < (alphabet H p).card) :
    (alphabet H p).card ≤ fixedRank (step H) (alphabet H p) L (Z.card+1)+cost H Z.card/2 := by
  obtain ⟨V,sub,good,size⟩ := build pos fit
  have live : V.Nonempty := Finset.card_pos.mp (by omega)
  have hit : Offered (step H) (alphabet H p) L (Z.card+1) V.card :=
    ⟨_,_,_,sub,live,lo,good.safe sub lo.above,by simp,by simp⟩
  have := hit.le
  omega

end

end QuotaMoves.Census.Dense
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census.Dense

noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {p L : ℤ} {s d C : ℕ}
variable {S V : Finset (ℤ × H)} {Z F X : Multiset (ℤ × H)} {x y z : ℤ × H}

def unitStep (b : H) : ℤ × H := (1,b)

def mono (H : Type) [AddCommGroup H] (s : ℕ) := Multiset.replicate s (unitStep (0:H))

omit [Fintype H] in
theorem mono_sum (H : Type) [AddCommGroup H] (s : ℕ) : (mono H s).sum = ((s:ℤ),0) := by
  rw [mono,Multiset.sum_replicate]
  apply Prod.ext
  · change s • (1:ℤ) = (s:ℤ)
    simp
  change s • (0:H) = 0
  simp

omit [Fintype H] in
theorem mono_small (hl : 2 ≤ L) : Inside (step H) 1 (L-1) (mono H s) := by
  intro u hu
  obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp hu
  change (1:ℤ) ≤ 1 ∧ 1 ≤ L-1
  omega

theorem row_mem {i : ℕ} (h : x ∈ row Z i) : x.1 = (i:ℤ) ∧
    (x+x = Z.sum ∨ ∃ a ≤ Z, a.sum = x) := by
  obtain ⟨h,eq⟩ := mem_filter.mp h
  obtain ⟨hit,what⟩ := mark_mem.mp h
  have := core_mem.mp hit
  exact ⟨by omega,what⟩

theorem mono_row (H : Type) [AddCommGroup H] [Fintype H] (s i : ℕ) :
    (row (mono H s) i).card ≤ 1 + (if 2*i = s then (kernel H).card-1 else 0) := by
  have keys : ∀ x ∈ row (mono H s) i, x.1 = (i:ℤ) ∧ (x.2 = 0 ∨ 2*i = s ∧ x.2+x.2 = 0) := by
    intro x hx
    obtain ⟨wt,fix|⟨a,ha,rfl⟩⟩ := row_mem hx
    · rw [mono_sum] at fix
      obtain ⟨ht,tag⟩ := Prod.mk.inj (show (x.1+x.1,x.2+x.2) = ((s:ℤ),0) from fix)
      exact ⟨wt,Or.inr ⟨by omega,tag⟩⟩
    obtain ⟨n,_,eq⟩ := Multiset.le_replicate_iff.mp ha
    exact ⟨wt,Or.inl (by rw [eq]; exact congrArg Prod.snd (mono_sum H n))⟩
  split
  · next same =>
    have := kernel_pos H
    rw [show 1+((kernel H).card-1) = (kernel H).card by omega]
    apply card_le_card_of_injOn Prod.snd
    · intro x hx
      obtain ⟨_,zero|⟨_,tag⟩⟩ := keys x hx
      · exact mem_filter.mpr ⟨mem_univ _,by simp [zero]⟩
      exact mem_filter.mpr ⟨mem_univ _,tag⟩
    exact fun x hx y hy eq => Prod.ext ((keys x hx).1.trans (keys y hy).1.symm) eq
  next diff =>
    rw [add_zero]
    apply card_le_one.mpr
    intro x hx y hy
    have one := keys x hx
    have two := keys y hy
    exact Prod.ext (one.1.trans two.1.symm)
      ((one.2.resolve_right (fun h => diff h.1)).trans (two.2.resolve_right (fun h => diff h.1)).symm)

theorem mono_marks (H : Type) [AddCommGroup H] [Fintype H] (s : ℕ) :
    (marks (mono H s)).card ≤ (s-1)+(if s % 2 = 0 then (kernel H).card-1 else 0) := by
  have eq : (mono H s).sum.1 = ((mono H s).card:ℤ) := by
    rw [mono_sum,mono,Multiset.card_replicate]
  rw [row_count eq,show (mono H s).card = s from Multiset.card_replicate ..]
  refine (sum_le_sum (s := Icc 1 (s-1)) (fun i _ => mono_row H s i)).trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,Nat.card_Icc]
  have alone : ((Icc 1 (s-1)).filter (fun i => 2*i = s)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  rw [← sum_filter,sum_const,smul_eq_mul]
  split
  · have := Nat.mul_le_mul_right ((kernel H).card-1) alone
    rw [one_mul] at this
    omega
  next odd =>
    have empty : ((Icc 1 (s-1)).filter (fun i => 2*i = s)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have := (mem_filter.mp hx).2
      omega
    rw [empty,card_empty,zero_mul]
    omega

end

end QuotaMoves.Census.Dense
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census.Dense

noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {p L : ℤ} {s d C : ℕ}
variable {S V : Finset (ℤ × H)} {Z F X : Multiset (ℤ × H)} {x y z : ℤ × H}

def shift (b : H) (s : ℕ) := unitStep b ::ₘ mono H (s-1)

omit [Fintype H] in
theorem shift_size (b : H) (hs : 0 < s) : (shift b s).card = s := by
  rw [shift,Multiset.card_cons,mono,Multiset.card_replicate]
  omega

omit [Fintype H] in
theorem shift_sum (b : H) (hs : 0 < s) : (shift b s).sum = ((s:ℤ),b) := by
  rw [shift,Multiset.sum_cons,mono_sum,unitStep]
  apply Prod.ext
  · change (1:ℤ)+(↑(s-1:ℕ):ℤ) = (s:ℤ)
    omega
  exact add_zero b

omit [Fintype H] in
theorem shift_small (b : H) (s : ℕ) (hl : 2 ≤ L) : Inside (step H) 1 (L-1) (shift b s) := by
  intro u hu
  rcases Multiset.mem_cons.mp hu with eq|hit
  · rw [eq]
    change (1:ℤ) ≤ 1 ∧ 1 ≤ L-1
    omega
  exact mono_small hl u hit

omit [Fintype H] in
theorem shift_tag {b : H} (sub : X ≤ shift b s) : X.sum.2 = 0 ∨ X.sum.2 = b := by
  obtain ⟨v,eq⟩ := Multiset.le_iff_exists_add.mp sub
  rw [shift,← Multiset.singleton_add] at eq
  obtain ⟨u,c,w,t,one,rep,split,_⟩ := bag_split eq
  have low : u ≤ {unitStep b} := by rw [one]; exact Multiset.le_add_right ..
  have high : w ≤ mono H (s-1) := by rw [rep]; exact Multiset.le_add_right ..
  obtain ⟨n,_,e⟩ := Multiset.le_replicate_iff.mp high
  change w = mono H n at e
  rw [split,Multiset.sum_add,Prod.snd_add,e,mono_sum,add_zero]
  rcases Multiset.le_singleton.mp low with rfl|e
  · exact Or.inl (by simp)
  right
  rw [e,Multiset.sum_singleton]
  rfl

theorem shift_marks {b : H} (hs : 0 < s) (miss : ∀ a : H, a+a ≠ b) :
    (marks (shift b s)).card ≤ (s-1)*2 := by
  have size := shift_size b hs
  have sum := shift_sum b hs
  have eq : (shift b s).sum.1 = ((shift b s).card:ℤ) := by rw [sum,size]
  have small (i : ℕ) : (row (shift b s) i).card ≤ 2 := by
    have sub : row (shift b s) i ⊆ {((i:ℤ),0),((i:ℤ),b)} := by
      intro x hx
      obtain ⟨wt,fix|⟨a,ha,rfl⟩⟩ := row_mem hx
      · rw [sum] at fix
        exact (miss x.2 (congrArg Prod.snd fix)).elim
      rcases shift_tag ha with h|h
      · exact mem_insert.mpr (Or.inl (Prod.ext wt h))
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext wt h)))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by rw [card_singleton]))
  rw [row_count eq,size]
  have le := sum_le_card_nsmul (Icc 1 (s-1)) (fun i => (row (shift b s) i).card) 2 (fun i _ => small i)
  rw [smul_eq_mul,Nat.card_Icc] at le
  omega

end

end QuotaMoves.Census.Dense
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census.Dense

noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {p L : ℤ} {s d C : ℕ}
variable {S V : Finset (ℤ × H)} {Z F X : Multiset (ℤ × H)} {x y z : ℤ × H}

theorem seed (H : Type) [AddCommGroup H] [Fintype H] (hs : 0 < s) (hl : 2 ≤ L) :
    ∃ Z : Multiset (ℤ × H), Inside (step H) 1 (L-1) Z ∧ Z.card = s ∧ Z.sum.1 = (s:ℤ) ∧
      (marks Z).card ≤ (s-1)+extra H s := by
  by_cases use : s % 2 = 0 ∧ s-1 < (kernel H).card-1
  · obtain ⟨b,hb⟩ := outside (show 1 < (kernel H).card by omega)
    refine ⟨shift b s,shift_small b s hl,shift_size b hs,by rw [shift_sum b hs],?_⟩
    simp only [extra,use.1,↓reduceIte,min_eq_right use.2.le]
    have := shift_marks hs hb
    omega
  refine ⟨mono H s,mono_small hl,Multiset.card_replicate ..,by rw [mono_sum],?_⟩
  have := mono_marks H s
  unfold extra
  split <;> split at this <;> omega

theorem lower (hs : 0 < s) (hl : 2 ≤ L)
    (big : cost H s < (alphabet H p).card) :
    (alphabet H p).card ≤ fixedRank (step H) (alphabet H p) L (s+1)+cost H s/2 := by
  obtain ⟨Z,lo,size,wt,marks_bound⟩ := seed H hs hl
  have fit : (s:ℤ) ≤ p := by
    by_contra! hit
    have small := Nat.mul_le_mul_right (Fintype.card H) (show p.toNat ≤ s-1 by omega)
    have := (base_cost H s).2
    rw [alphabet_size,degree] at big
    omega
  have cost_le : (core Z).card+(marks Z).card+2 ≤ cost H Z.card := by
    rw [size,cost,core,alphabet_size,degree,wt,show ((s:ℤ)-1).toNat = s-1 by omega]
    omega
  have pos : 1 ≤ Z.sum.1 := by omega
  have yes := realize lo pos (wt.le.trans fit) cost_le (by rwa [size])
  rwa [size] at yes

theorem rank_eq (lev : Level H d p C) (hs : 0 < s) (hl : 2 ≤ (C:ℤ)*p)
    (big : cost H s < (alphabet H p).card) :
    fixedRank (step H) (alphabet H p) ((C:ℤ)*p) (s+1)+cost H s/2 = (alphabet H p).card :=
  le_antisymm (upper lev hs big) (lower hs hl big)

end

end QuotaMoves.Census.Dense
end

section
open Finset
open scoped Classical
open QuotaMoves.Tail QuotaMoves.Fiber

namespace QuotaMoves.Census.Dense

noncomputable section

variable {H : Type} [AddCommGroup H] [Fintype H]
variable {p L : ℤ} {s d C : ℕ}
variable {S V : Finset (ℤ × H)} {Z F X : Multiset (ℤ × H)} {x y z : ℤ × H}

variable {P : ℕ} {r : ℤ}

def denseRank (H : Type) [AddCommGroup H] [Fintype H] (P s : ℕ) :=
  P*Fintype.card H - cost H s/2

theorem dense_rank (hs : 0 < s) (big : cost H s < P*Fintype.card H) :
    fixedRank (step H) (alphabet H P) ((copies P (Fintype.card H):ℤ)*P) (s+1) = denseRank H P s := by
  have h := (base_cost H s).1
  have hp : 0 < (P:ℤ) := by
    by_contra! bad
    rw [show P = 0 by omega,zero_mul] at big
    omega
  have lev := make_level hp (cardinal_cap H)
  have hi : 2 ≤ (copies P (Fintype.card H):ℤ)*P := by
    have low := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ P by omega)
      (Int.natCast_nonneg (copies P (Fintype.card H)))
    rw [mul_one] at low
    have plenty : 2 ≤ copies P (Fintype.card H) := by
      rw [copies,Int.toNat_natCast]
      omega
    omega
  have size : (alphabet H P).card = P*Fintype.card H := by
    rw [alphabet_size,degree,Int.toNat_natCast]
  have eq := rank_eq lev hs hi (by rwa [size])
  rw [size] at eq
  unfold denseRank
  omega

theorem dense_exact (hs : 0 < s) (big : cost H s < P*Fintype.card H)
    (lo : beginAt H P (Fintype.card H) ≤ r) :
    let D : ℤ := stride (step H) (alphabet H P)
    let m := denseRank H P s
    let f := fixedCount (step H) (alphabet H P) P (s+1)
    (∀ i, 0 ≤ delta D i f r) ∧ 0 < delta D m f r ∧ delta D (m+1) f r = 0 := by
  have hp : 0 < (P:ℤ) := by
    by_contra! bad
    rw [show P = 0 by omega,zero_mul] at big
    omega
  have h := fixed_exact (s+1) hp (cardinal_cap H) (fun _ hz => alphabet_mem.mp hz)
    ((begin_eq hp).le.trans lo)
  dsimp only at h
  rw [dense_rank hs big] at h
  exact ⟨h.1,h.2.1 (by unfold denseRank; omega),h.2.2⟩

theorem dense_newton (hs : 0 < s) (big : cost H s < P*Fintype.card H)
    (lo : beginAt H P (Fintype.card H) ≤ r) (t : ℕ) :
    let D : ℤ := stride (step H) (alphabet H P)
    let f := fixedCount (step H) (alphabet H P) P (s+1)
    f (r+t*D) = ∑ i ∈ range (denseRank H P s+1), (t.choose i:ℤ) * delta D i f r := by
  have hp : 0 < (P:ℤ) := by
    by_contra! bad
    rw [show P = 0 by omega,zero_mul] at big
    omega
  have h := fixed_newton (s+1) hp (cardinal_cap H) (fun _ hz => alphabet_mem.mp hz)
    ((begin_eq hp).le.trans lo) t
  dsimp only at h
  rw [dense_rank hs big] at h
  exact h

end

end QuotaMoves.Census.Dense
end

open QuotaMoves QuotaMoves.Tail QuotaMoves.Census

set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.PrimitivePairGrowthLaws :
  (by
  classical
  exact ∀ (H : Type) [AddCommGroup H] [Fintype H] (P : ℕ), 0 < P →
    let p : ℤ := P
    let h := Fintype.card H
    let C := max 1 (P*h-1)
    let L := (C:ℤ)*p
    let full := Finset.Icc 1 p ×ˢ (Finset.univ : Finset H)
    let supp := fun (V : Finset (ℤ × H)) (a : Multiset (ℤ × H)) => ∀ z ∈ a, z ∈ V
    ∃ K : Finset (ℤ × H) → AddSubgroup (ℤ × H),
    (∀ V z, z ∈ K V ↔ ∃ a b, supp V a ∧ supp V b ∧ z = a.sum-b.sum) ∧
    ∀ U : Finset (ℤ × H), U.Nonempty → U ⊆ full →
    let R := max (L-1) (((C-1:ℕ):ℤ)*(∑ z ∈ U, z.1))
    let D := ((U.lcm (fun z => z.1.toNat) : ℕ) : ℤ)
    let pairs := fun r : ℤ => {t : Multiset (ℤ × H) × Multiset (ℤ × H) |
      supp U t.1 ∧ (∀ z ∈ t.1, 1 ≤ z.1 ∧ z.1 ≤ p) ∧ (∀ z ∈ t.2, 1 ≤ z.1 ∧ z.1 ≤ r) ∧
      t.2 ≠ 0 ∧ t.1.sum = t.2.sum ∧
      ∀ u ≤ t.2, (∃ v ≤ t.1, v.sum = u.sum) → u = 0 ∨ u = t.2}
    let all := fun r => ((pairs r).ncard:ℤ)
    let fixed := fun (n : ℕ) (r : ℤ) => ({t ∈ pairs r | t.2.card = n}.ncard:ℤ)
    let dav := fun (Q : Type) [AddCommGroup Q] => sSup {n : ℕ |
      ∃ (ι : Type) (t : Finset ι) (f : ι → Q), t.Nonempty ∧ (∑ i ∈ t, f i) = 0 ∧
      (∀ u ⊆ t, u.Nonempty → (∑ i ∈ u, f i) = 0 → u = t) ∧ t.card = n}
    let m := (U.powerset.filter Finset.Nonempty).sup
      (fun V => V.card + dav ((ℤ × H) ⧸ K V) - 1)
    let offer := fun (n i : ℕ) =>
      ∃ (V : Finset (ℤ × H)) (Z F : Multiset (ℤ × H)), V ⊆ U ∧ V.Nonempty ∧
        (∀ z ∈ Z, 1 ≤ z.1 ∧ z.1 ≤ L-1) ∧
        (∀ u ≤ Z, u ≠ 0 → ¬ ∃ a, supp V a ∧ a.sum = u.sum) ∧
        (∀ u ≤ Z, ∀ v ≤ F, v ≠ 0 → (u+v).sum ∉ K V) ∧
        Z.card+(F.card+1) = n ∧ V.card+F.card = i
    let deg := fun n => ((Finset.range (U.card+n+1)).filter (offer n)).sup id
    let diff := fun (f : ℤ → ℤ) (r : ℤ) => f (r+D)-f r
    let law := fun (f : ℤ → ℤ) (k : ℕ) => ∀ r ≥ R,
      (∀ i : ℕ, 0 ≤ (diff^[i] f) r) ∧ (0 < k → 0 < (diff^[k] f) r) ∧
      (diff^[k+1] f) r = 0 ∧
      (∀ t : ℕ, f (r+t*D) = ∑ i ∈ Finset.range (k+1), (t.choose i:ℤ)*(diff^[i] f) r) ∧
      (0 < k → ∀ r' ≥ R, (diff^[k] f) r = (diff^[k] f) r')
    law all m ∧ (∀ n, law (fixed n) (deg n)) ∧
      (U = full → (∀ r ≥ R, 0 < (diff^[P*h] all) r ∧ (diff^[P*h+1] all) r = 0) ∧
        ∀ s : ℕ, 0 < s →
        let e := ((Finset.univ : Finset H).filter fun a => a+a = 0).card
        let cost := (s-1)*h+(s-1)+(if s % 2 = 0 then min (e-1) (s-1) else 0)+2
        cost < P*h → deg (s+1) = P*h-cost/2)) := by
  classical
  intro H _ _ P hP p h C L full supp
  refine ⟨generated,fun _ _ => Iff.rfl,?_⟩
  intro U live sub R D pairs all fixed dav m offer deg diff' law
  have hp : 0 < p := Int.natCast_pos.mpr hP
  have cap := cardinal_cap H
  have ok : ∀ z ∈ U, 1 ≤ step H z ∧ step H z ≤ p :=
    fun z hz => alphabet_mem.mp (sub hz)
  have cp : C = copies p h := by simp only [QuotaMoves.Census.copies,p,Int.toNat_natCast,C]
  have rs : R = threshold U (step H) p h := by
    unfold R L
    rw [cp]
    rfl
  have agree (r : ℤ) : pairs r = family (step H) U p r := by
    apply Set.ext
    intro t
    constructor
    · rintro ⟨a,b,c,d,e,f⟩
      exact ⟨a,⟨b,c,d,e,f⟩⟩
    · rintro ⟨a,b⟩
      exact ⟨a,b.left,b.right,b.live,b.eq,b.least⟩
  have ta : all = total (step H) U p := by
    funext r
    dsimp only [all]
    rw [agree]
    rfl
  have tf (n : ℕ) : fixed n = fixedCount (step H) U p n := by
    funext r
    dsimp only [fixed]
    rw [agree]
    rfl
  have daveq (Q : Type) [AddCommGroup Q] : dav Q = davenport Q := by
    apply congrArg (sSup : Set ℕ → ℕ)
    apply Set.ext
    intro n
    constructor
    · rintro ⟨ι,t,f,a,b,c,d⟩
      exact ⟨ι,t,f,⟨a,b,c⟩,d⟩
    · rintro ⟨ι,t,f,a,d⟩
      exact ⟨ι,t,f,a.nonempty,a.zero,a.least,d⟩
  have ma : m = rank U := by
    apply congrArg (fun f : Finset (ℤ × H) → ℕ => (supports U).sup f)
    funext V
    exact congrArg (fun k : ℕ => V.card+k-1) (daveq (Residues V))
  have mf (n : ℕ) : deg n = fixedRank (step H) U ((copies p h:ℤ)*p) n := by
    rw [← cp]
    apply congrArg (fun S : Finset ℕ => S.sup id)
    ext i
    rw [Finset.mem_filter,offers,Finset.mem_filter]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨V,Z,F,a,b,c,d,e,f,g⟩
      exact ⟨V,Z,F,a,b,c,⟨d,fun u hu v hv ne z =>
        e u hu v hv ne (QuotientAddGroup.eq_zero_iff _ |>.mp z)⟩,f,g⟩
    · rintro ⟨V,Z,F,a,b,c,k,f,g⟩
      exact ⟨V,Z,F,a,b,c,k.low,fun u hu v hv ne z =>
        k.high u hu v hv ne ((QuotientAddGroup.eq_zero_iff _).mpr z),f,g⟩
  have bound {r : ℤ} (lo : R ≤ r) : threshold U (step H) p (Fintype.card H) ≤ r :=
    rs.ge.trans lo
  refine ⟨?_,?_,?_⟩
  · rw [ta,ma]
    intro r hr
    obtain ⟨a,b,c⟩ := exact_rank hp cap ok live (bound hr)
    refine ⟨a,fun _ => b,c,rank_newton hp cap ok (bound hr),?_⟩
    intro _ r' hr'
    exact (highest_difference hp cap ok live (bound hr)).trans
      (highest_difference hp cap ok live (bound hr')).symm
  · intro n
    rw [tf,mf]
    intro r hr
    obtain ⟨a,b,c⟩ := fixed_exact n hp cap ok (bound hr)
    refine ⟨a,b,c,fixed_newton n hp cap ok (bound hr),?_⟩
    intro grow r' hr'
    exact (fixed_difference hp cap ok (bound hr) grow).trans
      (fixed_difference hp cap ok (bound hr') grow).symm
  intro filled
  constructor
  · intro r hr
    rw [ta]
    have pos : ∀ z ∈ U, 0 < step H z := fun z hz => (ok z hz).1
    have ds : 0 < D := Int.natCast_pos.mpr (stride_pos pos)
    have common : Common p D := by
      intro z lo hi
      obtain ⟨q,hq⟩ := stride_ok pos (z,(0:H)) (by rw [filled]; exact alphabet_mem.mpr ⟨lo,hi⟩)
      rw [map_nsmul,nsmul_eq_mul] at hq
      exact ⟨q,hq⟩
    have hg : (p,(0:H)) ∈ U := by rw [filled]; exact alphabet_mem.mpr ⟨hp,le_rfl⟩
    have size : U.card = P*h := by
      rw [filled,show full = alphabet H p from rfl,alphabet_size]
      simp only [degree,p,Int.toNat_natCast,h]
    have dim : degree H p = P*h := by simp only [degree,p,Int.toNat_natCast,h]
    have lev := make_level hp cap
    have a := lev.strict ok hg rfl ds common (bound hr)
    have b := (lev.total_law ok ds.le common (bound hr)).delta_eq le_rfl
    rw [size] at a
    rw [dim] at b
    exact ⟨a,b⟩
  intro s hs e cost big
  rw [mf,filled]
  exact Dense.dense_rank hs big
