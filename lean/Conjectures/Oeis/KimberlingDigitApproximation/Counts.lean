import Mathlib
import Conjectures.Oeis.KimberlingDigitApproximation.Certificate

/-! Greedy triple and growth certificate. The elementary facts through
Triple.above are shared with the author's earlier proof of
L-oeis-kimberling-third-gap-density. They are included under a distinct
namespace to keep the two results jointly importable. No gap-frequency
result is assumed. The count, residual, replay and growth arguments
are specific to the present analysis. -/

/-! Clark Kimberling's system of three complementary sequences, OEIS
A299634, A299635 and A299636. The initial index is zero throughout. -/

namespace RankTriples

def Used (a b c : ℕ → ℕ) (n x : ℕ) :=
  ∃ i ≤ n, x = a i ∨ x = b i ∨ x = c i

structure Triple (a b c : ℕ → ℕ) : Prop where
  ha : a 0 = 1
  hb : b 0 = 2
  hc : c 0 = 3
  first (n : ℕ) : IsLeast {k | 2*b n ≤ k ∧ ¬ Used a b c n k} (a (n+1))
  second (n : ℕ) :
    IsLeast {k | 1 ≤ k ∧ ¬ Used a b c n k ∧ k ≠ a (n+1)} (b (n+1))
  third (n : ℕ) : c (n+1) = a (n+1) + b (n+1)

namespace Triple
variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem full (n x : ℕ) (hx : 0 < x) (h : x ≤ b n) : Used a b c n x := by
  cases n with
  | zero =>
    rw [S.hb] at h
    exact ⟨0,le_rfl,by rw [S.ha,S.hb]; omega⟩
  | succ n =>
    by_cases hn : Used a b c n x
    · obtain ⟨i,hi,r⟩ := hn
      exact ⟨i,by omega,r⟩
    refine ⟨n+1,le_rfl,?_⟩
    by_cases he : x = a (n+1)
    · exact Or.inl he
    exact Or.inr (Or.inl (le_antisymm h ((S.second n).2 ⟨hx,hn,he⟩)))

theorem riseB : StrictMono b := by
  refine strictMono_nat_of_lt_succ fun n => lt_of_not_ge fun h => ?_
  exact (S.second n).1.2.1 (S.full n _ (S.second n).1.1 h)

theorem bmin (n : ℕ) : 2 + n ≤ b n := by
  induction n with
  | zero => simp [S.hb]
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (S.riseB n.lt_succ_self))

theorem riseA : StrictMono a := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hp : 2*b n ≤ a (n+1) ∧ ¬Used a b c n (a (n+1)) := (S.first n).1
  cases n with
  | zero => have := S.bmin 0; rw [S.ha]; have := hp.1; omega
  | succ n =>
    have hu : ¬ Used a b c n (a (n+1+1)) := by
      rintro ⟨i,hi,h⟩
      exact hp.2 ⟨i,by omega,h⟩
    have hw := (S.first n).2 ⟨le_trans (Nat.mul_le_mul_left 2 (S.riseB n.lt_succ_self).le) hp.1, hu⟩
    rcases hw.eq_or_lt with e|e
    · exact (hp.2 ⟨n+1,le_rfl,Or.inl e.symm⟩).elim
    · exact e

theorem total (n : ℕ) : c n = a n + b n := by
  cases n with
  | zero => rw [S.ha,S.hb,S.hc]
  | succ n => exact S.third n

theorem cgap {i j : ℕ} (h : i < j) : c i + 2 ≤ c j := by
  rw [S.total,S.total]
  have := S.riseA h
  have := S.riseB h
  omega

theorem riseC : StrictMono c := fun _ _ h =>
  lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (S.cgap h)

theorem ap (i : ℕ) : 0 < a i := lt_of_lt_of_le (by rw [S.ha]; decide) (S.riseA.monotone (Nat.zero_le i))

theorem ab : ∀ i j, a i ≠ b j := by
  intro i j he
  rcases lt_or_ge j i with h|h
  · cases i with
    | zero => omega
    | succ k => exact (S.first k).1.2 ⟨j,by omega,Or.inr (Or.inl he)⟩
  · cases j with
    | zero => have : i = 0 := by omega
              rw [this,S.ha,S.hb] at he; omega
    | succ k =>
      rcases h.eq_or_lt with rfl|hi
      · exact (S.second k).1.2.2 he.symm
      · exact (S.second k).1.2.1 ⟨i,by omega,Or.inl he.symm⟩

theorem ac : ∀ i j, a i ≠ c j := by
  intro i j he
  rcases le_or_gt i j with h|h
  · have := S.riseA.monotone h
    have := S.bmin j
    rw [S.total] at he
    omega
  cases i with
  | zero => omega
  | succ k => exact (S.first k).1.2 ⟨j,by omega,Or.inr (Or.inr he)⟩

theorem bc : ∀ i j, b i ≠ c j := by
  intro i j he
  rcases le_or_gt i j with h|h
  · have := S.riseB.monotone h
    have := S.ap j
    rw [S.total] at he
    omega
  cases i with
  | zero => omega
  | succ k => exact (S.second k).1.2.1 ⟨j,by omega,Or.inr (Or.inr he)⟩

/-- At most one obstruction at and just after twice the previous mex. -/
theorem under (n : ℕ) : a n < 2*b n ∧ a (n+1) ≤ 2*b n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have low : a n < 2*b n := by
      cases n with
      | zero => rw [S.ha,S.hb]; omega
      | succ i =>
        have := (ih i i.lt_succ_self).2
        have hh : b i < b (i+1) := S.riseB i.lt_succ_self
        change a (i+1) < 2 * b (i+1)
        omega
    refine ⟨low, ?_⟩
    by_contra! h
    have forced (x : ℕ) (hl : 2*b n ≤ x) (hu : x ≤ 2*b n + 1) :
        ∃ i, x = c i := by
      have hx : Used a b c n x := by
        by_contra hh
        have := (S.first n).2 ⟨hl,hh⟩
        omega
      obtain ⟨i,hi,r⟩ := hx
      have := S.riseA.monotone hi
      have := S.riseB.monotone hi
      have := S.bmin n
      exact ⟨i, by omega⟩
    obtain ⟨i,hi⟩ := forced _ le_rfl (by omega)
    obtain ⟨j,hj⟩ := forced _ (by omega) le_rfl
    rcases lt_or_ge i j with e|e
    · have := S.cgap e; omega
    · have := S.riseC.monotone e; omega

theorem delay (n : ℕ) (h : 2*b n < a (n+1)) : Used a b c n (2*b n) := by
  by_contra hn
  exact h.not_ge ((S.first n).2 ⟨le_rfl,hn⟩)

theorem below (n : ℕ) : c n < 3*b n := by
  rw [S.total]
  have := (S.under n).1
  omega

theorem above (n : ℕ) : 3*b n < c (n+1) := by
  rw [S.total]
  have h₁ : 2*b n ≤ a (n+1) := (S.first n).1.1
  have h₂ : b n < b (n+1) := S.riseB n.lt_succ_self
  omega

end Triple
end RankTriples

namespace RankTriples
noncomputable section
open Finset

/-- Counting function of a positive strictly increasing sequence. -/
def rank (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((range n).filter fun i => f i ≤ n).card

variable {f : ℕ → ℕ}
theorem rank_iff (h : StrictMono f) (h0 : 0 < f 0) (n i : ℕ) :
    f i ≤ n ↔ i < rank f n := by
  constructor
  · intro hi
    have hi' : i < f i := by
      clear hi
      induction i with
      | zero => exact h0
      | succ i ih => exact lt_of_le_of_lt ih (h i.lt_succ_self)
    have hsub : range (i+1) ⊆ (range n).filter (fun j => f j ≤ n) := by
      intro j hj
      have hj' := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), (h.monotone (by omega)).trans hi⟩
    have hh := card_le_card hsub
    rw [card_range] at hh
    exact hh
  · intro hr
    by_contra! hi
    have hsub : (range n).filter (fun j => f j ≤ n) ⊆ range i := by
      intro j hj
      have := (mem_filter.mp hj).2
      exact mem_range.mpr (h.lt_iff_lt.mp (by omega))
    have := card_le_card hsub
    rw [card_range] at this
    exact hr.not_ge this

def values (f : ℕ → ℕ) (n : ℕ) := (range (rank f n)).image f

theorem mem_values {x n : ℕ} (h : StrictMono f) (h0 : 0 < f 0) :
    x ∈ values f n ↔ x ≤ n ∧ ∃ i, x = f i := by
  simp only [values, mem_image, mem_range, ← rank_iff h h0]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hi,i,rfl⟩
  · rintro ⟨hx,i,rfl⟩
    exact ⟨i,hx,rfl⟩

theorem disj {g : ℕ → ℕ} (h : ∀ i j, f i ≠ g j) (n : ℕ) :
    Disjoint (values f n) (values g n) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,hi⟩ := mem_image.mp hx
  obtain ⟨j,_,hj⟩ := mem_image.mp hy
  exact h i j (hi.trans hj.symm)

theorem value_card (h : StrictMono f) (n : ℕ) : (values f n).card = rank f n := by
  unfold values
  rw [card_image_of_injective _ h.injective, card_range]

namespace Triple
variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem ra (n i : ℕ) : a i ≤ n ↔ i < rank a n := rank_iff S.riseA (S.ap 0) n i

theorem rb (n i : ℕ) : b i ≤ n ↔ i < rank b n :=
  rank_iff S.riseB (by rw [S.hb]; decide) n i

theorem rc (n i : ℕ) : c i ≤ n ↔ i < rank c n :=
  rank_iff S.riseC (by rw [S.hc]; decide) n i

theorem counts (n : ℕ) : rank a n + rank b n + rank c n = n := by
  have h : (values a n ∪ values b n) ∪ values c n = Icc 1 n := by
    ext x
    simp only [mem_union, mem_values S.riseA (S.ap 0),
      mem_values S.riseB (by rw [S.hb]; decide),
      mem_values S.riseC (by rw [S.hc]; decide), mem_Icc]
    constructor
    · rintro ((⟨hx,i,rfl⟩|⟨hx,i,rfl⟩)|⟨hx,i,rfl⟩)
      · exact ⟨S.ap i, hx⟩
      · exact ⟨by have := S.bmin i; omega, hx⟩
      · rw [S.total] at *
        exact ⟨by have := S.ap i; omega, hx⟩
    · rintro ⟨h₁,h₂⟩
      obtain ⟨i,_,hh⟩ := S.full n x h₁ (by have := S.bmin n; omega)
      rcases hh with h|h|h
      · exact Or.inl (Or.inl ⟨h₂,i,h⟩)
      · exact Or.inl (Or.inr ⟨h₂,i,h⟩)
      · exact Or.inr ⟨h₂,i,h⟩
  have eq := congrArg Finset.card h
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disj S.ac n,disj S.bc n⟩),
    card_union_of_disjoint (disj S.ab n), value_card S.riseA, value_card S.riseB,
    value_card S.riseC, Nat.card_Icc] at eq
  omega

end Triple
end
end RankTriples

namespace RankTriples
noncomputable section

/-- Integer discrepancy in the counting function, with a fixed centering. -/
def err (b : ℕ → ℕ) (n : ℕ) : ℤ := 6*(n:ℤ) - 11*rank b n - 4

namespace Triple
variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem parts (n : ℕ) :
    rank b (n/2) ≤ rank a n ∧ rank a n ≤ rank b (n/2) + 1 ∧
    rank b (n/3) ≤ rank c n ∧ rank c n ≤ rank b (n/3) + 1 := by
  have ha (i) : n < a i ↔ rank a n ≤ i := by rw [← not_le,S.ra,not_lt]
  have hb (i j) : j < b i ↔ rank b j ≤ i := by rw [← not_le,S.rb,not_lt]
  have hc (i) : n < c i ↔ rank c n ≤ i := by rw [← not_le,S.rc,not_lt]
  refine ⟨(hb _ _).mp ?_, (ha _).mp ?_, (hb _ _).mp ?_, (hc _).mp ?_⟩
  · have := (ha _).mpr le_rfl
    have := (S.under (rank a n)).1
    omega
  · have := (hb _ (n/2)).mpr le_rfl
    have h : 2*b (rank b (n/2)) ≤ a (rank b (n/2)+1) := (S.first _).1.1
    omega
  · have := (hc _).mpr le_rfl
    have := S.below (rank c n)
    omega
  · have := (hb _ (n/3)).mpr le_rfl
    have := S.above (rank b (n/3))
    omega

/-- The two possible one-place delays cannot occur together. -/
theorem delayed (n : ℕ) (hn : 1 ≤ n) (he : rank a n = rank b (n/2)) :
    rank b (n/3) < rank c n := by
  have hn' := (S.ra n 0).mp (by rw [S.ha]; exact hn)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn')
  have hx : 2*b i ≤ n := by
    have := (S.rb (n/2) i).mpr (by omega)
    omega
  have hy : n < a (i+1) := lt_of_not_ge fun h => by
    have := (S.ra _ _).mp h
    omega
  have hh := (S.under i).2
  have hz : 2*b i = n := by omega
  obtain ⟨j,hj,hw⟩ := S.delay i (by omega)
  have hc : c j = n := by
    have := S.riseA.monotone hj
    have := S.riseB.monotone hj
    have := (S.under i).1
    have := S.bmin i
    omega
  have hr := (S.rc n j).mp hc.le
  have hs := S.below j
  have ht : rank b (n/3) ≤ j := by
    by_contra! h
    have := (S.rb (n/3) j).mpr h
    omega
  omega

theorem divide (n : ℕ) (hn : 0 < n) :
    n ≤ rank b n + rank b (n/2) + rank b (n/3) + 2 ∧
    rank b n + rank b (n/2) + rank b (n/3) + 1 ≤ n := by
  have := S.parts n
  have := S.counts n
  by_cases h : rank a n = rank b (n/2)
  · have := S.delayed n hn h
    omega
  · omega

theorem residual (n : ℕ) (hn : 0 < n) :
    let r := 10 - 3*((n % 2:ℕ) : ℤ) - 2*((n % 3:ℕ) : ℤ)
    r - 11 ≤ err b n + err b (n/2) + err b (n/3) ∧
    err b n + err b (n/2) + err b (n/3) ≤ r := by
  have := S.divide n hn
  simp only [err]
  omega

theorem err_bound (n : ℕ) : |err b n + err b (n/2) + err b (n/3)| ≤ 12 := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · norm_num [err,rank]
  · have := S.residual n hn
    rw [abs_le]
    omega

end Triple
end
end RankTriples

/-! Bitset replay of a proposed finite segment. The zero bit is a sentinel,
so each candidate mex is certified by a single residue. -/

namespace RankTriples

def holds (a b c : ℕ → ℕ) (n mask : ℕ) :=
  ∀ x : ℕ, 0 < x → (mask.testBit x ↔ Used a b c n x)

def bump (mask last : ℕ) : ℕ :=
  if mask.testBit (2*last) then 2*last+1 else 2*last

def play (mask last : ℕ) : List ℕ → Bool
  | [] => true
  | k :: tail =>
    let x := bump mask last
    let v := mask ||| 2^x
    decide (0 < k) && (v % (2^(k+1)) == 2^k-1) &&
      play (v ||| 2^k ||| 2^(x+k)) k tail

private theorem bit_low {v k j : ℕ} (h : v % 2^(k+1) = 2^k-1) (hj : j ≤ k) :
    v.testBit j ↔ j < k := by
  have e := congrArg (fun z : ℕ => z.testBit j) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
    decide_eq_true (show j < k+1 by omega), Bool.true_and] at e
  simp [e]

namespace Triple
variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem bump_eq {n m : ℕ} (h : holds a b c n m) : bump m (b n) = a (n+1) := by
  have hl : 2*b n ≤ a (n+1) := (S.first n).1.1
  have h₁ := h (2*b n) (by have := S.bmin n; omega)
  unfold bump
  split
  · rename_i hy
    have he : 2*b n ≠ a (n+1) := by
      intro he
      exact (S.first n).1.2 (he ▸ h₁.mp hy)
    have := (S.under n).2
    omega
  · rename_i hn
    exact le_antisymm hl (le_of_not_gt fun hh => hn (h₁.mpr (S.delay n hh)))

theorem next_value {n m k : ℕ} (h : holds a b c n m) (hk : 0 < k)
    (hr : (m ||| 2^(a (n+1))) % 2^(k+1) = 2^k-1) : b (n+1) = k := by
  have hbit (j) (hj : 0 < j) (hu : j ≤ k) :
      (Used a b c n j ∨ a (n+1) = j) ↔ j < k := by
    simpa only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      h j hj] using bit_low hr hu
  have ht : ¬ (Used a b c n k ∨ a (n+1) = k) := by
    rw [hbit k hk le_rfl]; omega
  have he := (S.second n).2 (show k ∈ {x | 1 ≤ x ∧ ¬ Used a b c n x ∧ x ≠ a (n+1)}
      from ⟨hk,fun h => ht (Or.inl h),fun h => ht (Or.inr h.symm)⟩)
  rcases he.eq_or_lt with hh|hh
  · exact hh
  · have := (hbit _ (S.second n).1.1 he).mpr hh
    exact (this.elim (S.second n).1.2.1 (fun hv => (S.second n).1.2.2 hv.symm)).elim

theorem holds_step {n m : ℕ} (h : holds a b c n m) :
    holds a b c (n+1) (m ||| 2^(a (n+1)) ||| 2^(b (n+1)) ||| 2^(a (n+1)+b (n+1))) := by
  intro x hx
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
    h x hx, ← S.third n]
  constructor
  · rintro (((⟨i,hi,r⟩|e)|e)|e)
    · exact ⟨i,by omega,r⟩
    · exact ⟨n+1,le_rfl,Or.inl e.symm⟩
    · exact ⟨n+1,le_rfl,Or.inr (Or.inl e.symm)⟩
    · exact ⟨n+1,le_rfl,Or.inr (Or.inr e.symm)⟩
  · rintro ⟨i,hi,r⟩
    rcases hi.eq_or_lt with rfl|h'
    · tauto
    · exact Or.inl (Or.inl (Or.inl ⟨i,by omega,r⟩))

theorem play_spec {n m : ℕ} (h : holds a b c n m) (word : List ℕ)
    (ok : play m (b n) word = true) :
    ∀ j k, word[j]? = some k → b (n+j+1) = k := by
  induction word generalizing n m with
  | nil => simp
  | cons z zs ih =>
    simp only [play, S.bump_eq h, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    have he := S.next_value h ok.1.1 ok.1.2
    subst z
    intro j k hj
    cases j with
    | zero => simpa using hj
    | succ j =>
      rw [show n+j.succ+1 = n+1+j+1 by omega]
      exact ih (S.holds_step h) ok.2 j k (by simpa using hj)

theorem initial : holds a b c 0 15 := by
  intro x hx
  have e : 15 = 2^4-1 := rfl
  rw [e, Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true_eq, Used, Nat.le_zero, exists_eq_left, S.ha, S.hb, S.hc]
  omega

theorem prefix_rank (word : List ℕ) (ok : play 15 2 word = true)
    (r j u v : ℕ) (hw : word[j]? = some u ∧ word[j+1]? = some v ∧ u ≤ r ∧ r < v) :
    rank b r = j+2 := by
  have h := S.play_spec S.initial word (by rw [S.hb]; exact ok)
  have h₁ := S.rb r (0+j+1)
  have h₂ := S.rb r (0+(j+1)+1)
  rw [h j _ hw.1] at h₁
  rw [h _ _ hw.2.1] at h₂
  omega

end Triple
end RankTriples

namespace RankTriples

/- Only the b entries are supplied. The checker verifies each of them
against the two least-element conditions, updating all three sequences. -/
def seed : List ℕ :=
  [5,6,7,8,11,13,15,18,20,21,24,25,27,29,31,32,
   33,34,35,38,39,43,44,45,46,47,51,52,53,55,56,59,
   60,63,65,69,71,72,73,75,79,80,81,82,84,85,87,91,
   93,96,98,99,100,105,107,109,111,113,114,116,117,119,122,123,
   124,125,127,128,129,132,134,135,137,140,141,143,145,148,149,151,
   152,153,155,156,159,163,165,167,169,172,173,175,176,177,179,180,
   181,184,185,187,188,189,190,193,194,195,197,199,202,203,204,205,
   206,207,208,211,212,213,216,219,220,221,224,225,227,230,231,233,
   235,236,237,240,242,243,247,251,252,255,259,260,261,262,263,266,
   267,269,271,272,273,276,277,278,279,281,284,285,287,288,289,292,
   293,294,297,300,301,303,305,308,309,311,313,314,315,316,319,320,
   321,322,323,325,327,328,331,332,333,335,337,339,341,342,343,347,
   348,351,355,356,357,359,363,364,365,366,367,372,373,379,381,383,
   384,387,389,392,393,395,396,397,400,401,402,405,409,411,413,417,
   418,419,420,423,425,428,429,430,433,434,435,436,437,441,443,444,
   446,447,449,452,453,456,458,459,461,464,465,468,469,473,475,476,
   477,478,479,482,483,485,487,488,489,490,492,493,495,496,498,499,
   500,501,505,506,507,508,509,512,513,514,515,516,517,523,525,528,
   530,531,535,536,537,540,543,545,548,549,550,551,553,557,560,561,
   564,566,567,571,572,575,577,579,581,582,585,587,590,591,592,595,
   596,597,598,599,603,604,605,608,609,612,614,615,620,621,624,625,
   629,631,633,635,636,639,641,645,647,648,649,652,653,655,657,659,
   660,663,665,668,669,671,672,675,676,677,680,681,683,687]

theorem seed_correct : play 15 2 seed = true := by decide +kernel

end RankTriples

namespace RankTriples
noncomputable section
namespace Triple

def Box (b : ℕ → ℕ) (n : ℕ) (l u : ℤ) := l ≤ err b n ∧ err b n ≤ u

variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

private theorem seed_box (n j u v : ℕ) {l h : ℤ}
    (hw : seed[j]? = some u ∧ seed[j+1]? = some v ∧ u ≤ n ∧ n < v)
    (he : 6*(n:ℤ)-11*((j:ℤ)+2)-4 = l ∧ l = h) : Box b n l h := by
  have h₁ := S.prefix_rank seed seed_correct n j u v hw
  unfold Box err
  omega

private theorem combine (n : ℕ) {a1 a2 b1 b2 l u : ℤ}
    (h₁ : Box b (n/2) a1 a2) (h₂ : Box b (n/3) b1 b2)
    (he : 0 < n ∧
      10 - 3*((n % 2:ℕ) : ℤ) - 2*((n % 3:ℕ) : ℤ) = l + 11 + a2 + b2 ∧
      10 - 3*((n % 2:ℕ) : ℤ) - 2*((n % 3:ℕ) : ℤ) = u + a1 + b1) :
    Box b n l u := by
  have h := S.residual n he.1
  unfold Box at *
  omega

theorem ten_samples : Dilation.test (err b) 24728 ≤ -3837 := by
  have h257 : Box b 257 9 9 := S.seed_box 257 137 255 259 (by decide +kernel) (by decide)
  have h271 : Box b 271 (-6) (-6) := S.seed_box 271 146 271 272 (by decide +kernel) (by decide)
  have h289 : Box b 289 (-30) (-30) := S.seed_box 289 158 289 292 (by decide +kernel) (by decide)
  have h305 : Box b 305 (-22) (-22) := S.seed_box 305 166 305 308 (by decide +kernel) (by decide)
  have h343 : Box b 343 (-58) (-58) := S.seed_box 343 190 343 347 (by decide +kernel) (by decide)
  have h386 : Box b 386 2 2 := S.seed_box 386 208 384 387 (by decide +kernel) (by decide)
  have h407 : Box b 407 7 7 := S.seed_box 407 219 405 409 (by decide +kernel) (by decide)
  have h434 : Box b 434 15 15 := S.seed_box 434 233 434 435 (by decide +kernel) (by decide)
  have h457 : Box b 457 21 21 := S.seed_box 457 245 456 458 (by decide +kernel) (by decide)
  have h515 : Box b 515 (-38) (-38) := S.seed_box 515 282 515 516 (by decide +kernel) (by decide)
  have h579 : Box b 579 27 27 := S.seed_box 579 311 579 581 (by decide +kernel) (by decide)
  have h610 : Box b 610 26 26 := S.seed_box 610 328 609 612 (by decide +kernel) (by decide)
  have h652 : Box b 652 69 69 := S.seed_box 652 347 652 653 (by decide +kernel) (by decide)
  have h686 : Box b 686 86 86 := S.seed_box 686 364 683 687 (by decide +kernel) (by decide)
  have h772 : Box b 772 (-14) (-3) := S.combine 772 h386 h257 (by decide)
  have h814 : Box b 814 (-4) 7 := S.combine 814 h407 h271 (by decide)
  have h869 : Box b 869 7 18 := S.combine 869 h434 h289 (by decide)
  have h915 : Box b 915 (-3) 8 := S.combine 915 h457 h305 (by decide)
  have h1030 : Box b 1030 93 104 := S.combine 1030 h515 h343 (by decide)
  have h1159 : Box b 1159 (-35) (-24) := S.combine 1159 h579 h386 (by decide)
  have h1221 : Box b 1221 (-37) (-26) := S.combine 1221 h610 h407 (by decide)
  have h1304 : Box b 1304 (-89) (-78) := S.combine 1304 h652 h434 (by decide)
  have h1373 : Box b 1373 (-115) (-104) := S.combine 1373 h686 h457 (by decide)
  have h1545 : Box b 1545 37 59 := S.combine 1545 h772 h515 (by decide)
  have h1738 : Box b 1738 (-48) (-26) := S.combine 1738 h869 h579 (by decide)
  have h1831 : Box b 1831 (-40) (-18) := S.combine 1831 h915 h610 (by decide)
  have h2060 : Box b 2060 (-195) (-173) := S.combine 2060 h1030 h686 (by decide)
  have h2318 : Box b 2318 22 55 := S.combine 2318 h1159 h772 (by decide)
  have h2442 : Box b 2442 18 51 := S.combine 2442 h1221 h814 (by decide)
  have h2608 : Box b 2608 57 90 := S.combine 2608 h1304 h869 (by decide)
  have h2747 : Box b 2747 88 121 := S.combine 2747 h1373 h915 (by decide)
  have h3091 : Box b 3091 (-169) (-125) := S.combine 3091 h1545 h1030 (by decide)
  have h3477 : Box b 3477 46 90 := S.combine 3477 h1738 h1159 (by decide)
  have h3663 : Box b 3663 40 84 := S.combine 3663 h1831 h1221 (by decide)
  have h4121 : Box b 4121 269 313 := S.combine 4121 h2060 h1373 (by decide)
  have h4636 : Box b 4636 (-117) (-51) := S.combine 4636 h2318 h1545 (by decide)
  have h5216 : Box b 5216 (-69) (-3) := S.combine 5216 h2608 h1738 (by decide)
  have h5495 : Box b 5495 (-111) (-45) := S.combine 5495 h2747 h1831 (by decide)
  have h6182 : Box b 6182 293 370 := S.combine 6182 h3091 h2060 (by decide)
  have h6954 : Box b 6954 (-146) (-58) := S.combine 6954 h3477 h2318 (by decide)
  have h7326 : Box b 7326 (-136) (-48) := S.combine 7326 h3663 h2442 (by decide)
  have h8242 : Box b 8242 (-437) (-349) := S.combine 8242 h4121 h2747 (by decide)
  have h9273 : Box b 9273 172 293 := S.combine 9273 h4636 h3091 (by decide)
  have h10432 : Box b 10432 (-90) 31 := S.combine 10432 h5216 h3477 (by decide)
  have h10990 : Box b 10990 (-42) 79 := S.combine 10990 h5495 h3663 (by decide)
  have h12364 : Box b 12364 (-686) (-554) := S.combine 12364 h6182 h4121 (by decide)
  have h13909 : Box b 13909 103 268 := S.combine 13909 h6954 h4636 (by decide)
  have h16485 : Box b 16485 390 555 := S.combine 16485 h8242 h5495 (by decide)
  have h18546 : Box b 18546 (-664) (-455) := S.combine 18546 h9273 h6182 (by decide)
  have h20864 : Box b 20864 22 242 := S.combine 20864 h10432 h6954 (by decide)
  have h21980 : Box b 21980 (-36) 184 := S.combine 21980 h10990 h7326 (by decide)
  have h24728 : Box b 24728 898 1129 := S.combine 24728 h12364 h8242 (by decide)
  have h27819 : Box b 27819 (-565) (-268) := S.combine 27819 h13909 h9273 (by decide)
  have h32970 : Box b 32970 (-635) (-338) := S.combine 32970 h16485 h10990 (by decide)
  have h37092 : Box b 37092 1008 1360 := S.combine 37092 h18546 h12364 (by decide)
  have h41728 : Box b 41728 (-513) (-117) := S.combine 41728 h20864 h13909 (by decide)
  have h49456 : Box b 49456 (-1687) (-1280) := S.combine 49456 h24728 h16485 (by decide)
  have h55638 : Box b 55638 722 1239 := S.combine 55638 h27819 h18546 (by decide)
  have h65941 : Box b 65941 148 676 := S.combine 65941 h32970 h21980 (by decide)
  have h74184 : Box b 74184 (-2490) (-1896) := S.combine 74184 h37092 h24728 (by decide)
  have h83457 : Box b 83457 381 1085 := S.combine 83457 h41728 h27819 (by decide)
  have h98912 : Box b 98912 1613 2328 := S.combine 98912 h49456 h32970 (by decide)
  have h111276 : Box b 111276 (-2600) (-1720) := S.combine 111276 h55638 h37092 (by decide)
  have h148368 : Box b 148368 3175 4187 := S.combine 148368 h74184 h49456 (by decide)
  have h166914 : Box b 166914 (-2325) (-1093) := S.combine 166914 h83457 h55638 (by decide)
  have h197824 : Box b 197824 (-3007) (-1753) := S.combine 197824 h98912 h65941 (by decide)
  have h222552 : Box b 222552 3615 5100 := S.combine 222552 h111276 h74184 (by decide)
  have h296736 : Box b 296736 (-6516) (-4778) := S.combine 296736 h148368 h98912 (by decide)
  have h333828 : Box b 333828 2812 4935 := S.combine 333828 h166914 h111276 (by decide)
  have h445104 : Box b 445104 (-9288) (-6780) := S.combine 445104 h222552 h148368 (by decide)
  have h667656 : Box b 667656 (-10036) (-6417) := S.combine 667656 h333828 h222552 (by decide)
  norm_num only [Dilation.test, Dilation.sweep, Nat.reduceMul]
  linarith only [h24728.2, h49456.2, h74184.2, h98912.2, h148368.2, h197824.2, h222552.2, h296736.2, h445104.2, h667656.2]

theorem unbounded : ∀ R : ℤ, ∃ n, R < |err b n| := by
  apply Dilation.escape (by decide : (0:ℤ) < 12) S.err_bound 24728
  have := S.ten_samples
  have := neg_le_abs (Dilation.test (err b) 24728)
  omega

end Triple
end
end RankTriples

/-! The ten samples force power-size discrepancy on every large window. -/
namespace RankTriples
noncomputable section

def gauge (b : ℕ → ℕ) (n : ℕ) : ℤ := if n = 0 then 0 else err b n

namespace Triple
variable {a b c : ℕ → ℕ} (S : Triple a b c)
include S

theorem gauge_bound (n : ℕ) :
    |gauge b n + gauge b (n/2) + gauge b (n/3)| ≤ 10 := by
  by_cases hn : 3 ≤ n
  · have := S.residual n (by omega)
    simp only [gauge, ite_eq_right (show n ≠ 0 by omega), ite_eq_right (show n/2 ≠ 0 by omega),
      ite_eq_right (show n/3 ≠ 0 by omega), abs_le]
    omega
  have b1 := S.bmin 1
  have h₁ : rank b 1 = 0 := by
    have := S.rb 1 0
    rw [S.hb] at this
    omega
  have h₂ : rank b 2 = 1 := by
    have hb := S.rb 2 0
    rw [S.hb] at hb
    have := S.rb 2 1
    omega
  have : n ≤ 2 := by omega
  interval_cases n <;> norm_num [gauge, err, h₁, h₂]

theorem frequent_excursions :
    ∃ s : ℝ, 0 < s ∧ ∀ N : ℕ, 667656 ≤ N →
      ∃ k : ℕ, N/3 ≤ k ∧ k ≤ N ∧ 5 * (k:ℝ)^s < |(err b k : ℝ)| := by
  have ht : Dilation.test (gauge b) 24728 ≤ -3837 := by
    have ha := S.ten_samples
    norm_num [Dilation.test, Dilation.sweep, gauge] at ha ⊢
    exact ha
  have hh : 265*10 < |Dilation.test (gauge b) 24728| := by
    have := neg_le_abs (Dilation.test (gauge b) 24728)
    omega
  obtain ⟨s,hs,h⟩ := Dilation.power_window (g := gauge b) (m := 24728) (d := 10)
    (by decide) (by simp [gauge]) S.gauge_bound (by decide) hh
  refine ⟨s,hs, fun N hN => ?_⟩
  obtain ⟨k,hk,hk',he⟩ := h N (by norm_num; exact hN)
  refine ⟨k,hk,hk',?_⟩
  rw [gauge, ite_eq_right (show k ≠ 0 by omega)] at he
  push_cast at he
  linarith

end Triple
end
end RankTriples
