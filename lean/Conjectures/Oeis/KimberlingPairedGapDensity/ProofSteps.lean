import Mathlib
import Conjectures.Oeis.KimberlingPairedGapDensity.Setup

namespace MatchedGaps

/-! Short gaps in c impose congruence restrictions on long gaps in b.
No assumption about the frequency of any of the gaps is made here. -/
namespace Kimberling

def Touch (c : ℕ → ℕ) (x : ℕ) := InSeq c x ∨ InSeq c (x+1)

/-- Upper bound on the next gap after a b entry. -/
def gapLimit (x : ℕ) :=
  if x % 6 = 0 ∨ x % 6 = 2 then 3
  else if x % 6 = 3 then 6
  else if x % 6 = 4 then 5
  else if x % 6 = 5 then 4 else 8

namespace Triple
variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem bandA (i : ℕ) : 2*b i ≤ a (i+1) ∧ a (i+1) ≤ 2*b i+1 :=
  ⟨(S.first _).1.1,(S.under i).2⟩

theorem pulse {x d : ℕ} (hx : InSeq c x) (hy : InSeq c (x+d))
    (hd : 0 < d) (hd' : d ≤ 3) :
    ∃ i, c (i+1) = x ∧ c (i+1+1) = x+d ∧ b (i+1) = b i+1 := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have h : k < j := S.riseC.lt_iff_lt.mp (by omega)
  have he : j = k+1 := by
    by_contra! hh
    have hstep : c k + 2 ≤ c (k+1) := S.cgap k.lt_succ_self
    have := S.cgap (show k+1 < j by omega)
    omega
  subst j
  cases k with
  | zero =>
    have := S.above 0
    rw [S.hc] at hk
    rw [S.hb] at this
    omega
  | succ i =>
    refine ⟨i,hk,hj,?_⟩
    change c (i+1) = x at hk
    change c (i+1+1) = x+d at hj
    rw [S.total] at hk hj
    have := S.bandA i
    have := S.bandA (i+1)
    have hb : b i < b (i+1) := S.riseB i.lt_succ_self
    have hb' : b (i+1) < b (i+1+1) := S.riseB (i+1).lt_succ_self
    omega

theorem close_source {x : ℕ} (h : Close c x) :
    ∃ i, x = 3*b i+2 ∧ b (i+1) = b i+1 ∧ b (i+1+1) = b i+2 ∧
      InSeq c (2*b i) ∧ ¬ InSeq c (2*(b i+1)) := by
  obtain ⟨i,hx,hy,hd⟩ := S.pulse h.1 h.2 (by decide) (by decide)
  rw [S.total] at hx hy
  have := S.bandA i
  have := S.bandA (i+1)
  have hb' : b (i+1) < b (i+1+1) := S.riseB (i+1).lt_succ_self
  refine ⟨i,by omega,hd,by omega,(S.skip i).mpr (by omega),?_⟩
  rw [← hd,S.skip]
  omega

theorem residue_two {x : ℕ} (h : Close c x) : x % 3 = 2 := by
  obtain ⟨i,hi,_⟩ := S.close_source h
  omega

theorem residue_three {x : ℕ} (h : InSeq c x) (h' : InSeq c (x+3)) :
    x % 3 ≠ 0 := by
  obtain ⟨i,hx,_,hd⟩ := S.pulse h h' (by decide) (by decide)
  rw [S.total] at hx
  have := S.bandA i
  omega

theorem two_touch {x : ℕ} (h : Touch c x) (h' : Touch c (x+2)) : x % 3 ≠ 0 := by
  rcases h with h|h <;> rcases h' with h'|h'
  · have := S.residue_two (x:=x) ⟨h,h'⟩; omega
  · exact S.residue_three h h'
  · have := S.apart h h' (by omega); omega
  · have := S.residue_two (x:=x+1) ⟨h,h'⟩; omega

theorem forced_touch {x : ℕ} (hx : 2 ≤ x) (he : x % 2 = 0) (hb : ¬ InSeq b (x+1)) : Touch c x := by
  have h : ¬ InSeq b (2*(x/2)+1) := by rwa [show 2*(x/2)+1 = x+1 by omega]
  rw [S.odd_b (x/2) (by omega),show 2*(x/2) = x by omega] at h
  unfold Touch
  tauto

theorem eight {x : ℕ} (hx : 4 ≤ x) : ∃ m < 8, InSeq b (x+m) := by
  by_contra! bad
  let t := 2*(x/2)
  have h (j : ℕ) (hj : j < 4) : Touch c (t+2*j) := by
    apply S.forced_touch
    · unfold t; omega
    · unfold t; omega
    · have h' := bad (t+2*j+1-x) (by unfold t; omega)
      rwa [Nat.add_sub_of_le (by unfold t; omega : x ≤ t+2*j+1)] at h'
  have ht := S.two_touch (x:=t) (h 0 (by decide)) (h 1 (by decide))
  have ht' := S.two_touch (x:=t+2) (h 1 (by decide)) (h 2 (by decide))
  have ht'' := S.two_touch (x:=t+4) (h 2 (by decide)) (h 3 (by decide))
  rw [Nat.add_mod] at ht' ht''
  rcases (show t % 3 = 1 ∨ t % 3 = 2 by omega) with he|he
  · rw [he] at ht'; exact ht' (by decide)
  · rw [he] at ht''; exact ht'' (by decide)

theorem limited {i x : ℕ} (h : b i = x) :
    b (i+1) ≤ x + gapLimit x := by
  have hx : 2 ≤ x := by have := S.bmin i; omega
  have hn (m : ℕ) (hm : x ≤ m) (hm' : m+1 < b (i+1)) : ¬ InSeq b (m+1) := by
    rintro ⟨j,hj⟩
    have : i < j := S.riseB.lt_iff_lt.mp (by omega)
    have : i+1 > j := S.riseB.lt_iff_lt.mp (by omega)
    omega
  have hc (m : ℕ) (he : m % 2=0) (hm : x ≤ m) (hm' : m+1 < b (i+1)) :
      Touch c m := S.forced_touch (by omega) he (hn m hm hm')
  have he (hx' : x % 2=0) (hl : x+3 < b (i+1)) : x % 3 = 1 := by
    have h₁ := Or.resolve_left (hc x hx' le_rfl (by omega)) (S.no_bc x ⟨_,h⟩)
    rcases hc (x+2) (by omega) (by omega) hl with h₂|h₂
    · have := S.apart h₁ h₂ (by omega); omega
    · have := S.residue_two (x:=x+1) ⟨h₁,h₂⟩; omega
  have hh (m : ℕ) (hm : x ≤ m) (hp : m % 2=0) (hl : m+3 < b (i+1)) :
      m % 3 ≠ 0 :=
    S.two_touch (hc m hp hm (by omega)) (hc (m+2) (by omega) (by omega) hl)
  have h₁ : x % 2=0 → x+5 < b (i+1) → (x+2) % 3 ≠ 0 :=
    fun _ h' => hh (x+2) (by omega) (by omega) h'
  have h₂ : x % 2=1 → x+4 < b (i+1) → (x+1) % 3 ≠ 0 :=
    fun _ h' => hh (x+1) (by omega) (by omega) h'
  have h₃ : x % 2=1 → x+6 < b (i+1) → (x+3) % 3 ≠ 0 :=
    fun _ h' => hh (x+3) (by omega) (by omega) h'
  have h₄ : x % 2=1 → x+8 < b (i+1) → (x+5) % 3 ≠ 0 :=
    fun _ h' => hh (x+5) (by omega) (by omega) h'
  unfold gapLimit
  split_ifs <;> omega

end Triple
end Kimberling

end MatchedGaps

namespace MatchedGaps

namespace Kimberling
open Patterns

/-- Mark the b value immediately preceding the two differences of interest. -/
def Marked (a b : ℕ → ℕ) (x : ℕ) :=
  ∃ i, b i = x ∧ b (i+1) = b i+6 ∧ a (i+1+1) = a (i+1)+12

/-- A uniform bound along the affine progression, shifted back by j. -/
def capAt (p : Spot) (j : ℕ) :=
  if p.1 % 6 = 0 then gapLimit (p.2-j) else 8

theorem same_residue (p : Spot) (n m j : ℕ) (hq : p.1 % m = 0) (hj : j ≤ p.2) :
    (coord n p - j) % m = (p.2-j) % m := by
  unfold coord
  rw [Nat.add_sub_assoc hj,Nat.add_mod,Nat.mul_mod,hq]
  simp

theorem capAt_spec (p : Spot) (n j : ℕ) (hj : j ≤ p.2) :
    gapLimit (coord n p-j) ≤ capAt p j := by
  unfold capAt
  split
  · rename_i h
    unfold gapLimit
    rw [same_residue p n 6 j h hj]
  · unfold gapLimit; split_ifs <;> decide

namespace Triple
variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem mark_iff {x : ℕ} (i : ℕ) (h : b i = x) :
    Marked a b x ↔ b (i+1) = x+6 ∧ (InSeq c (2*x) ↔ InSeq c (2*x+12)) := by
  have h₀ := S.bandA i
  have h₁ := S.bandA (i+1)
  constructor
  · rintro ⟨j, hj,hb,ha⟩
    have : j=i := S.riseB.injective (hj.trans h.symm)
    subst j
    refine ⟨by omega,?_⟩
    rw [show 2*x+12 = 2*b (i+1) by omega, ← h, S.skip,S.skip]
    omega
  · rintro ⟨hb,he⟩
    rw [show 2*x+12 = 2*b (i+1) by omega, ← h,S.skip,S.skip] at he
    exact ⟨i,h,by omega,by omega⟩

theorem controlled_gap {i u : ℕ} (h : b i = u) :
    ∃ d, 1 ≤ d ∧ d ≤ gapLimit u ∧ b (i+1) = u+d ∧
      ∀ m, 1 ≤ m → m < d → ¬ InSeq b (u+m) := by
  have := S.limited h
  have hb : b i < b (i+1) := S.riseB i.lt_succ_self
  refine ⟨b (i+1)-u,by omega,by omega,by omega,?_⟩
  intro m hm hm' h'
  have := S.follows h m hm h'
  omega

/-- If the previous b lies below u, then even its maximal c output cannot
reach 3u+w. Only the two nearest previous sites need individual checks. -/
theorem local_parent {p : Spot} {w k : ℕ} (n : ℕ) (hu : usable p)
    (hw : 0 < w) (h : w ≤ 3*k+3) (h₁ : capAt p 1+1 < 3+w) (h₂ : capAt p 2+1 < 6+w)
    (hc : InSeq c (3*coord n p+w)) :
    ∃ m ≤ k, InSeq b (coord n p+m) := by
  let u := coord n p
  have ul : 4 ≤ u := by have := hu.2; unfold u coord; omega
  obtain ⟨i,hi⟩ := hc
  change c i = 3*u+w at hi
  cases i with
  | zero => rw [S.hc] at hi; omega
  | succ i =>
    have hprev := S.above i
    have ha := S.bandA i
    change c (i+1) = 3*u+w at hi
    rw [S.total] at hi hprev
    have hb := S.limited (i:=i) rfl
    have hd : gapLimit (b i) ≤ 8 := by unfold gapLimit; split_ifs <;> decide
    have hlow : u ≤ b i := by
      by_contra! h'
      rcases (show b i = u-1 ∨ b i = u-2 by omega) with hy|hy
      · have hc : gapLimit (u-1) ≤ capAt p 1 := capAt_spec p n 1 (by have := hu.2; omega)
        rw [hy] at hb
        omega
      · have hc : gapLimit (u-2) ≤ capAt p 2 := capAt_spec p n 2 (by have := hu.2; omega)
        rw [hy] at hb
        omega
    exact ⟨b i-u,by omega,i,by change b i = u+(b i-u); omega⟩

/-- Either a b entry occurs before the cut, or the next b lies beyond the
entire requested interval. -/
theorem parent_or_late {u w k m : ℕ} (hu : 4 ≤ u) (h : w ≤ 3*k)
    (hm : m ≤ w) (hc : InSeq c (3*u+w)) (hb : InSeq b (u+m)) :
    ∃ j < k, InSeq b (u+j) := by
  obtain ⟨i,hi⟩ := hc
  cases i with
  | zero => rw [S.hc] at hi; omega
  | succ i =>
    have hprev := S.above i
    have ha := S.bandA i
    change c (i+1) = 3*u+w at hi
    rw [S.total] at hi hprev
    have hlow : u ≤ b i := by
      by_contra! h'
      obtain ⟨j,hj⟩ := hb
      have hij : i < j := S.riseB.lt_iff_lt.mp (by omega)
      have hj' : b (i+1) ≤ b j := S.riseB.monotone hij
      omega
    exact ⟨b i-u,by omega,i,by omega⟩

end Triple
end Kimberling

end MatchedGaps

namespace MatchedGaps

namespace Kimberling
open Patterns

namespace Paired

def short (z k e : ℕ) : Row :=
  match z with
  | 1 => interval 0 8
  | 9 => [(.c 0,false),(.c 3,false)]
  | 10 => [(.c 0,false),(.c 2,false),(.c 4,false)]
  | 11 => (.b 0,false) :: (.b 6,false) :: (.dc 0,decide (e=0)) ::
           (.dc 12,decide (e=0)) :: interval 1 5
  | 12 => (.b 0,false) :: interval 1 k
  | _ => localRow z

def allowShort (p : Spot) (z k : ℕ) :=
  (z=3 → p.1 % 3 = 0 ∧ p.2 % 3 ≠ 2) ∧
  (z=9 → p.1 % 3 = 0 ∧ p.2 % 3 = 0) ∧
  (z=12 → capAt p 0 ≤ k)

instance (p : Spot) (z k : ℕ) : Decidable (allowShort p z k) := by
  unfold allowShort
  infer_instance

end Paired
namespace Triple
open Paired
variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

set_option maxHeartbeats 600000 in
theorem paired_short {p : Spot} (hu : usable p) (n z k w e : ℕ)
    (hz : z ≤ 12) (hr : allowShort p z k)
    (hs : ¬ Marked a b (coord n p)) :
    Fits (Patterns.read b c (coord n p) w) (short z k e) := by
  let u := coord n p
  have ul : 4 ≤ u := by have := hu.2; unfold u coord; omega
  have he := S.even_b u (by omega)
  have ho := S.odd_b u (by omega)
  have h3 (h : p.1 % 3 = 0) : u % 3 = p.2 % 3 :=
    same_residue p n 3 0 h (Nat.zero_le _)
  rcases hr with ⟨hr₁,hr₂,hr₃⟩
  change ¬ Marked a b u at hs
  change Fits (Patterns.read b c u w) _
  interval_cases z <;>
    simp only [short,localRow,cons,nil,fits_interval,Patterns.read,Bool.false_eq_true,
      ite_false,ite_true,or_false,Nat.add_zero,Nat.zero_add,decide_eq_true_eq]
  · exact or_iff_not_imp_left.mpr (fun t => S.no_bc _ (not_not.mp t))
  · obtain ⟨m,hm,hb⟩ := S.eight ul
    exact ⟨m,Nat.zero_le _,hm,hb⟩
  · by_contra! hh
    have := S.apart hh.1 hh.2 (by omega)
    omega
  · by_contra! hh
    exact (hr₁ rfl).2 ((h3 (hr₁ rfl).1).symm.trans (S.residue_two hh))
  · clear hr₁ hr₂ hr₃ h3 hs; tauto
  · clear hr₁ hr₂ hr₃ h3 hs; tauto
  · clear hr₁ hr₂ hr₃ h3 hs; tauto
  · clear hr₁ hr₂ hr₃ h3 hs; tauto
  · clear hr₁ hr₂ hr₃ h3 hs; tauto
  · by_contra! hh
    exact S.residue_three hh.1 hh.2 ((h3 (hr₂ rfl).1).trans (hr₂ rfl).2)
  · by_contra! hh
    have := S.residue_two (x:=u) ⟨hh.1,hh.2.1⟩
    have := S.residue_two (x:=u+2) ⟨hh.2.1,hh.2.2⟩
    omega
  · by_contra h
    obtain ⟨hb,h⟩ := not_or.mp h
    obtain ⟨hb',h⟩ := not_or.mp h
    obtain ⟨hc,h⟩ := not_or.mp h
    obtain ⟨hc',hn⟩ := not_or.mp h
    obtain ⟨i,hi⟩ := not_not.mp hb
    have hm := S.follows hi 6 (by decide) (not_not.mp hb')
    have hm' : b (i+1) = u+6 := by
      have hb : b i < b (i+1) := S.riseB i.lt_succ_self
      by_contra! hbad
      exact hn ⟨b (i+1)-u,by omega,by omega,i+1,by omega⟩
    apply hs
    apply (S.mark_iff i hi).mpr
    refine ⟨hm',?_⟩
    clear hr₁ hr₂ hr₃ h3 he ho
    by_cases h : e=0 <;> simp only [h,ite_true,ite_false,not_not] at hc hc' <;> tauto
  · by_contra h
    obtain ⟨hb,hn⟩ := not_or.mp h
    obtain ⟨i,hi⟩ := not_not.mp hb
    obtain ⟨d,hd,hd',hn',_⟩ := S.controlled_gap hi
    have hcap : gapLimit u ≤ capAt p 0 := capAt_spec p n 0 (Nat.zero_le _)
    have := hr₃ rfl
    exact hn ⟨d,hd,by omega,i+1,hn'⟩

theorem paired_order {u v : ℕ} (hv : gapLimit u ≤ v) (z k w e m : ℕ) (h₁ : 3*k < w)
    (h₂ : w ≤ 3*k+3) (he : e ≤ 1)
    (hz : (z = 14 ∧ (w-e = 0 ∨ v < w-e)) ∨ z = 15 ∨
      (z = 16 ∧ 1 ≤ m ∧ m < w-e) ∨ (z = 17 ∧ 1 ≤ w-e)) :
    Fits (Patterns.read b c u w) (orderRow z k w e m) := by
  simp only [orderRow,cons,Patterns.read,Nat.add_zero,decide_eq_true_eq,Bool.false_eq_true,ite_false]
  by_cases hb : InSeq b u
  · right
    by_cases hf : InSeq c (2*u) ↔ e = 1
    · right
      obtain ⟨i,hi⟩ := hb
      obtain ⟨d,hd,hd',hn,first⟩ := S.controlled_gap hi
      have hw : k < d → (InSeq c (3*u+w) ↔ d+e=w) :=
        fun h => S.unique hi hn he hf (by omega) (by omega)
      have hy : ¬(∃ i, 1 ≤ i ∧ i < 1+k ∧ InSeq b (u+i)) → k < d := by
        intro h
        by_contra! h'
        exact h ⟨d,hd,by omega,i+1,hn⟩
      rcases hz with ⟨rfl,h⟩|rfl|⟨rfl,h,h'⟩|⟨rfl,h⟩
      · simp only [cons,fits_interval,Patterns.read,Bool.false_eq_true,ite_false]
        by_contra hh
        have h₃ := not_or.mp hh
        have := (hw (hy h₃.2)).mp (not_not.mp h₃.1)
        omega
      · simp only [cons,fits_interval,Patterns.read,Bool.false_eq_true,ite_false,ite_true]
        by_contra hh
        obtain ⟨hc,hh⟩ := not_or.mp hh
        obtain ⟨hno,hg⟩ := not_or.mp hh
        have := (hw (hy hg)).mp (not_not.mp hc)
        exact hno ⟨i+1,by omega⟩
      · simp only [cons,fits_interval,Patterns.read,Bool.false_eq_true,ite_false]
        by_contra hh
        obtain ⟨hc,hh⟩ := not_or.mp hh
        obtain ⟨hno,hg⟩ := not_or.mp hh
        have := (hw (hy hg)).mp (not_not.mp hc)
        exact first m h (by omega) (not_not.mp hno)
      · simp only [cons,fits_interval,Patterns.read,Bool.false_eq_true,ite_false,ite_true]
        by_contra hh
        obtain ⟨hc,hh⟩ := not_or.mp hh
        obtain ⟨hno,hg⟩ := not_or.mp hh
        have hh' := S.follows hi _ h (not_not.mp hno)
        have hh'' : w-e ≤ d := by
          by_contra! hl
          exact hg ⟨d,hd,by omega,i+1,hn⟩
        exact hc ((hw (by omega)).mpr (by omega))
    · left
      by_cases h : InSeq c (2*u) <;> split <;> first | assumption | exfalso; apply hf; simp [h]; omega
  exact Or.inl hb

end Triple
end Kimberling

end MatchedGaps

namespace MatchedGaps

namespace Kimberling.Paired
open Deduced Patterns

def spec (z k w e m : ℕ) : Row :=
  if z ≤ 12 then short z k e
  else if z = 13 then (.child,false) :: interval 0 (k+1)
  else if z = 18 then [(.child,false),(.b k,true)]
  else if z = 19 then [(.child,false),(.dc (2*e),decide (e=0))]
  else if z = 20 then (.child,false) :: (.b m,false) :: interval 0 k
  else orderRow z k w e m

def permitted (p : Spot) (z k w e m : ℕ) :=
  if z ≤ 12 then allowShort p z k
  else if z = 13 then 0 < w ∧ w ≤ 3*k+3 ∧ capAt p 1+1 < 3+w ∧ capAt p 2+1 < 6+w
  else if z = 18 then w = 2 ∧ k ≤ 2
  else if z = 19 then w = 2 ∧ e ≤ 1
  else if z = 20 then w ≤ 3*k ∧ m ≤ w
  else 3*k < w ∧ w ≤ 3*k+3 ∧ e ≤ 1 ∧
    ((z = 14 ∧ (w-e = 0 ∨ capAt p 0 < w-e)) ∨ z = 15 ∨
     (z = 16 ∧ 1 ≤ m ∧ m < w-e) ∨ (z = 17 ∧ 1 ≤ w-e))

instance (p : Spot) (z k w e m : ℕ) : Decidable (permitted p z k w e m) := by
  unfold permitted
  split_ifs <;> infer_instance

variable {a b c : ℕ → ℕ}

theorem force_three (S : Triple a b c) {u : ℕ}
    (h : InSeq c (3*u+2)) (h' : InSeq c (3*u+4)) :
    (∀ j ≤ 2, InSeq b (u+j)) ∧ InSeq c (2*u) ∧ ¬ InSeq c (2*u+2) := by
  obtain ⟨i,hi,hb,hb',he,he'⟩ := S.close_source (x:=3*u+2) ⟨h,h'⟩
  have hx : u = b i := by omega
  refine ⟨?_,by rwa [hx],by rw [hx, show 2*b i+2 = 2*(b i+1) by omega]; exact he'⟩
  intro j hj
  interval_cases j
  · exact ⟨i,by omega⟩
  · exact ⟨i+1,by omega⟩
  · exact ⟨i+1+1,by omega⟩

theorem spec_ok (S : Triple a b c) {p : Spot} (hu : usable p) (n z k w e m : ℕ)
    (h : permitted p z k w e m) (hn : ¬ Marked a b (coord n p))
    (hx : z = 18 ∨ z = 19 → InSeq c (3*coord n p+4)) :
    Fits (Patterns.read b c (coord n p) w) (spec z k w e m) := by
  unfold permitted at h
  unfold spec
  split
  · rename_i hz
    exact S.paired_short hu n z k w e hz (by rwa [ite_eq_left hz] at h) hn
  · rename_i hz
    rw [ite_eq_right hz] at h
    split
    · rename_i hf
      rw [ite_eq_left hf] at h
      simp only [cons,Patterns.read,fits_interval,Bool.false_eq_true,ite_false,Nat.zero_add]
      refine or_iff_not_imp_left.mpr (fun hc => ?_)
      obtain ⟨v,hv,hb⟩ := S.local_parent n hu h.1 h.2.1 h.2.2.1 h.2.2.2 (not_not.mp hc)
      exact ⟨v,Nat.zero_le _,by omega,hb⟩
    · rename_i hf
      rw [ite_eq_right hf] at h
      split
      · rename_i hg
        rw [ite_eq_left hg] at h
        rw [h.1]
        simp only [cons,nil,Patterns.read,Bool.false_eq_true,ite_false,ite_true,or_false]
        exact or_iff_not_imp_left.mpr fun hc =>
          (force_three S (not_not.mp hc) (hx (.inl hg))).1 _ h.2
      · rename_i hg
        rw [ite_eq_right hg] at h
        split
        · rename_i he
          rw [ite_eq_left he] at h
          rw [h.1]
          simp only [cons,nil,Patterns.read,Bool.false_eq_true,ite_false,or_false]
          refine or_iff_not_imp_left.mpr (fun hc => ?_)
          have v := (force_three S (not_not.mp hc) (hx (.inr he))).2
          have := h.2
          interval_cases e
          · simpa using v.1
          · simpa using v.2
        · rename_i he
          rw [ite_eq_right he] at h
          split
          · rename_i hj
            rw [ite_eq_left hj] at h
            simp only [cons,Patterns.read,fits_interval,Bool.false_eq_true,ite_false,Nat.zero_add]
            refine or_iff_not_imp_left.mpr (fun hc =>
              or_iff_not_imp_left.mpr (fun hb => ?_))
            have hlarge : 4 ≤ coord n p := by have := hu.2; unfold coord; omega
            obtain ⟨v,hv,hb'⟩ := S.parent_or_late hlarge h.1 h.2 (not_not.mp hc) (not_not.mp hb)
            exact ⟨v,Nat.zero_le _,hv,hb'⟩
          · rename_i hj
            rw [ite_eq_right hj] at h
            exact S.paired_order (u:=coord n p) (v:=capAt p 0)
              (capAt_spec p n 0 (Nat.zero_le _)) z k w e m h.1 h.2.1 h.2.2.1 h.2.2.2

/-- The two inverse rules have an additional negative literal at 3u+4. -/
def extra (g : Gate) (pts : ℕ → Spot) :=
  sign pts (g.third+2) (scale (pts g.here) 3 4) true false

def produce (g : Gate) (pts : ℕ → Spot) : Clause :=
  if g.here < 16384 ∧ usable (pts g.here) ∧ permitted (pts g.here) g.z g.k g.w g.e g.m then
    let out := g.sum pts (spec g.z g.k g.w g.e g.m)
    if g.z=18 ∨ g.z=19 then out.union (extra g pts) else out
  else always

theorem sound (S : Triple a b c) {n : ℕ} {pts : ℕ → Spot}
    (h : ∀ i < 16384, usable (pts i) → ¬ Marked a b (coord n (pts i))) (cards : ℕ → Gate) :
    Valid (val b c n pts) (fun i => produce (cards i) pts) := by
  intro i
  dsimp only [produce]
  split
  · rename_i hl
    have good := spec_ok S hl.2.1 n _ _ _ _ _ hl.2.2 (h _ hl.1 hl.2.1)
    split
    · rw [Clause.holds_union]
      by_cases hh : InSeq c (3*coord n (pts (cards i).here)+4)
      · exact Or.inl (Gate.sum_sound (good (fun _ => hh)))
      · right
        apply sign_sound
        simpa only [scaled,Bool.false_eq_true,ite_false,ite_true] using hh
    · rename_i he
      exact Gate.sum_sound (good (fun hc => (he hc).elim))
  · exact holds_always

end Kimberling.Paired

end MatchedGaps

namespace MatchedGaps

/-! A block interpreter for resolution with a read-only certified table.
Commands use an initial address followed by oriented single-pivot cuts.
Only results needed across blocks are written into the shared table.
The data need no well-formedness hypothesis. -/
namespace Deduced.Ribbon

open Kimberling.Patterns

def gather : ℕ → ℕ → Clause
  | 0, _ => ⟨0,0⟩
  | k+1, v => (Clause.single (field v 1 32767) (v &&& 1 == 1)).union (gather k (v >>> 16))

def directory (heads data : ℕ → ℕ) (i : ℕ) : Clause :=
  let w := page heads 24 i
  let k := w &&& 1023
  gather k (field (data (i >>> 5)) ((w >>> 10)*16) ((1 <<< (k*16))-1))

/-- A local reference outside the defined part of a block returns a tautology.
Each shared row can be read only after it has been certified. -/
def link (db : Table) (n : ℕ) (f : Table) (i : ℕ) :=
  if i < 8192 then f i
  else if i-8192 < n then db (i-8192) else always

def chain (f : Table) : ℕ → ℕ → Clause
  | 0, v => f (v &&& 131071)
  | k+1, v =>
    let a := chain f k (v >>> 18)
    let b := f (v &&& 131071)
    if v &&& 131072 == 0 then a.cut b else b.cut a

def emit (heads data : ℕ → ℕ) (f : Table) (i : ℕ) : Clause :=
  let w := page heads 24 i
  let k := w &&& 255
  let v := data (w >>> 18)
  chain f k (field v ((field w 8 1023)*18) ((1 <<< ((k+1)*18))-1))

def tree (db : Table) (n : ℕ) (heads data : ℕ → ℕ) : ℕ → ℕ → Table → Table
  | 0, a, f => fun _ => emit heads data (link db n f) a
  | j+1, a, f =>
    let m := a+(1 <<< j)
    let low := tree db n heads data j a f
    let ext := fun i => if a ≤ i ∧ i < m then low i else f i
    let high := tree db n heads data j m ext
    fun i => if i < m then low i else high i

variable {v : ℕ → Prop} {db : Table} {n : ℕ}

theorem chain_ok {f : Table} (h : Valid v f) (j w : ℕ) :
    (chain f j w).Holds v := by
  induction j generalizing w with
  | zero => exact h _
  | succ j ih =>
    rw [chain]
    split
    · exact Clause.Holds.cut (ih _) (h _)
    · exact Clause.Holds.cut (h _) (ih _)

theorem tree_ok (h : Covered v db n) (heads data : ℕ → ℕ) (j a : ℕ)
    {f : Table} (hf : Valid v f) : Valid v (tree db n heads data j a f) := by
  induction j generalizing a f with
  | zero =>
    intro i
    dsimp only [tree, emit]
    apply chain_ok
    intro k
    unfold link
    split
    · exact hf _
    split
    · exact h _ (by assumption)
    exact holds_always
  | succ j ih =>
    intro i
    rw [tree]
    dsimp only
    split
    · exact ih a hf i
    · refine ih _ ?_ i
      intro r
      dsimp only
      split
      · exact ih a hf r
      · exact hf r

def agree (db rows : Table) (n m : ℕ) :=
  checkAll (fun j => same (rows j) (db (n+j))) m

theorem extend {rows : Table} (h : Covered v db n) (m : ℕ) (hs : Valid v rows)
    (ok : agree db rows n m = true) : Covered v db (n+m) := by
  intro k hk
  by_cases hl : k < n
  · exact h k hl
  have he := checked (f:=fun j => same (rows j) (db (n+j))) (n:=m) ok (k-n) (by omega)
  rw [Nat.add_sub_of_le (le_of_not_gt hl),same,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at he
  have ht : rows (k-n) = db k := by
    cases ha : rows (k-n)
    cases hb : db k
    rw [ha,hb] at he
    exact congrArg₂ Clause.mk he.1 he.2
  rw [← ht]
  exact hs _

theorem seed {p : Table} (m : ℕ) (hp : Valid v p) (h : Covered v db n)
    (ok : agree db (fun j => p (n+j)) n m = true) : Covered v db (n+m) :=
  extend h m (rows:=fun j => p (n+j)) (fun j => hp (n+j)) ok

def publish (db : Table) (n k : ℕ) (heads data ret : ℕ → ℕ) : Table :=
  let f := tree db n heads data k 0 (fun _ => always)
  fun j => f (page ret 16 j)

theorem advance (m k : ℕ) (heads data ret : ℕ → ℕ) (h : Covered v db n)
    (ok : agree db (publish db n k heads data ret) n m = true) :
    Covered v db (n+m) := by
  refine extend h m (rows:=publish db n k heads data ret) ?_ ok
  intro i
  exact tree_ok h heads data k 0 (f:=fun _ => always) (fun _ => holds_always) (page ret 16 i)

end Deduced.Ribbon

end MatchedGaps
