import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset

namespace ValleyEstimate

-- Remove the largest of a set of distinct positive heights.
lemma correction (s : Finset ℕ) (hp : ∀ a ∈ s, 0 < a) :
    3 * (∏ a ∈ s, (3 * a + 1)) ≤ (3 + s.card) * ∏ a ∈ s, 3 * a := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let b := s.max' hs
      have hb : b ∈ s := s.max'_mem hs
      have hsub : s ⊆ Icc 1 b := by
        intro a ha
        exact mem_Icc.mpr ⟨hp a ha, s.le_max' a ha⟩
      have hsize : s.card ≤ b := by simpa using card_le_card hsub
      have hih := ih (s.erase b) (erase_ssubset hb)
        (fun a ha => hp a (mem_of_mem_erase ha))
      have he := card_erase_add_one hb
      have hc : (3 + (s.erase b).card) * (3*b+1) ≤ (3+s.card) * (3*b) := by
        rw [← he] at hsize ⊢
        have hpos := hp b hb
        nlinarith
      rw [← prod_erase_mul s (fun a => 3*a+1) hb,
          ← prod_erase_mul s (fun a => 3*a) hb]
      calc
        _ = (3 * ∏ a ∈ s.erase b, (3*a+1)) * (3*b+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right (3*b+1) hih
        _ = ((3 + (s.erase b).card) * (3*b+1)) * (∏ a ∈ s.erase b, 3*a) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hc
        _ ≤ _ := by apply le_of_eq; ring
    · simp [not_nonempty_iff_eq_empty.mp hs]

def step (a : ℕ) : ℕ := if a % 2 = 0 then a / 2 else (3*a+1)/2

def count (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((range i).filter fun t => f t % 2 = 1).card

def weight (f : ℕ → ℕ) (n i : ℕ) : ℕ := 3 ^ count f i * 2 ^ (n-i)

lemma weight_pos (f : ℕ → ℕ) (n i : ℕ) : 0 < weight f n i := by
  unfold weight
  positivity

lemma weight_step (f : ℕ → ℕ) {n i : ℕ} (hi : i < n) :
    2 * weight f n (i+1) = weight f n i * (if f i % 2 = 1 then 3 else 1) := by
  have hc : count f (i+1) = count f i + (if f i % 2 = 1 then 1 else 0) := by
    unfold count
    rw [range_add_one, filter_insert]
    split <;> simp_all
  have he : 2 ^ (n - i) = 2 ^ (n-(i+1)) * 2 := by
    rw [← pow_succ, show n-(i+1)+1 = n-i by omega]
  unfold weight
  rw [hc, he, pow_add]
  split <;> ring

lemma step_bounds (f : ℕ → ℕ) (hstep : ∀ i, f (i+1) = step (f i)) {n i : ℕ}
    (hi : i < n) :
    f i * weight f n (i+1) ≤ f (i+1) * weight f n i ∧
    f (i+1) * weight f n i * (3 * f i) ≤
      f i * weight f n (i+1) * (3*f i+1) := by
  have hw := weight_step f hi
  have hs := hstep i
  unfold step at hs
  by_cases ho : f i % 2 = 1
  · rw [ite_eq_left ho] at hw
    rw [ite_eq_right (by omega : ¬ f i % 2 = 0)] at hs
    have e : 2*f (i+1) = 3*f i+1 := by omega
    constructor
    · nlinarith [congrArg (fun x => x * f i) hw, congrArg (fun x => x * weight f n i) e]
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
      calc
        _ = (2*f (i+1)) * weight f n i * (3*f i) := by ring
        _ = f i * (weight f n i * 3) * (3*f i+1) := by rw [e]; ring
        _ ≤ _ := by rw [← hw]; apply le_of_eq; ring
  · rw [ite_eq_right ho, mul_one] at hw
    rw [ite_eq_left (by omega : f i % 2 = 0)] at hs
    have e : 2 * f (i+1) = f i := by omega
    have eq : f i * weight f n (i+1) = f (i+1) * weight f n i := by
      rw [← hw, ← e]; ring
    rw [eq]
    exact ⟨le_rfl, Nat.mul_le_mul_left _ (by omega)⟩

lemma compare (f : ℕ → ℕ) (hp : ∀ i, 0 < f i)
    (hstep : ∀ i, f (i+1) = step (f i)) {n : ℕ}
    (hs : ∀ i j, i < j → j ≤ n → f i ≠ f j)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ n) :
    f i * weight f n j ≤ f j * weight f n i ∧
    3 * f j * weight f n i ≤ (3 + (j-i)) * f i * weight f n j := by
  let Y := weight f n
  have tel : ∀ t, i ≤ t → t ≤ n →
      f i * Y t ≤ f t * Y i ∧
      f t * Y i * (∏ x ∈ Ico i t, 3*f x) ≤
        f i * Y t * (∏ x ∈ Ico i t, (3*f x+1)) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; simp
    | succ t ht ih =>
      intro htn
      obtain ⟨h1,h2⟩ := ih (by omega)
      obtain ⟨h3,h4⟩ := step_bounds f hstep (show t < n by omega)
      change f t * Y (t+1) ≤ f (t+1) * Y t at h3
      change f (t+1) * Y t * (3*f t) ≤ f t * Y (t+1) * (3*f t+1) at h4
      have hy : 0 < Y t := weight_pos f n t
      constructor
      · apply Nat.le_of_mul_le_mul_left _ hy
        calc
          _ = (f i * Y t) * Y (t+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ h1
          _ = (f t * Y (t+1)) * Y i := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ h3
          _ ≤ _ := by apply le_of_eq; ring
      · rw [prod_Ico_succ_top ht, prod_Ico_succ_top ht]
        apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (hp t) hy)
        calc
          _ = (f t * Y i * (∏ x ∈ Ico i t, 3*f x)) *
              (f (t+1) * Y t * (3*f t)) := by ring
          _ ≤ _ := Nat.mul_le_mul h2 h4
          _ ≤ _ := by apply le_of_eq; ring
  obtain ⟨h1,h2⟩ := tel j hi hj
  refine ⟨h1, ?_⟩
  have inj : Set.InjOn f (↑(Ico i j) : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨_,ha'⟩ := mem_Ico.mp ha
    obtain ⟨_,hb'⟩ := mem_Ico.mp hb
    rcases lt_trichotomy a b with h|h|h
    · exact (hs a b h (by omega) hab).elim
    · exact h
    · exact (hs b a h (by omega) hab.symm).elim
  have hc := correction ((Ico i j).image f) (by
    intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact hp b)
  rw [prod_image inj, card_image_iff.mpr inj, Nat.card_Ico, prod_image inj] at hc
  have hprod : 0 < ∏ x ∈ Ico i j, 3*f x := prod_pos (fun x _ => Nat.mul_pos (by decide) (hp x))
  change 3 * f j * Y i ≤ (3 + (j-i)) * f i * Y j
  apply Nat.le_of_mul_le_mul_left _ hprod
  calc
    _ = 3 * (f j * Y i * (∏ x ∈ Ico i j, 3*f x)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 3 h2
    _ = f i * Y j * (3 * ∏ x ∈ Ico i j, (3*f x+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc
    _ ≤ _ := by apply le_of_eq; ring

abbrev valley (f : ℕ → ℕ) (n i : ℕ) : Prop :=
  0 < i ∧ i < n ∧ f (i-1) % 2 = 0 ∧ f i % 2 = 1 ∧
  ∀ j, j ≤ n → 512 * 3 ^ count f i * 2 ^ j ≤ (8 + Nat.dist i j)^3 * 3 ^ count f j * 2 ^ i

lemma site (f : ℕ → ℕ) {i l n : ℕ} (hi : i ≤ n)
    (hmin : ∀ j, j ≤ n → (8+Nat.dist l i)^3 * weight f n i ≤
      (8+Nat.dist l j)^3 * weight f n j) :
    i = 0 ∨ i = n ∨ valley f n i := by
  have key : ∀ j, j ≤ n → 512 * weight f n i ≤ (8+Nat.dist i j)^3 * weight f n j := by
    intro j hj
    have htri : 8*(8+Nat.dist l j) ≤ (8+Nat.dist l i)*(8+Nat.dist i j) := by
      nlinarith [Nat.dist.triangle_inequality l i j]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (8+Nat.dist l i)^3 by positivity)
    calc
      _ = 512*((8+Nat.dist l i)^3 * weight f n i) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 512 (hmin j hj)
      _ = (8*(8+Nat.dist l j))^3 * weight f n j := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left htri 3)
      _ ≤ _ := by apply le_of_eq; ring
  by_cases h0 : i = 0
  · exact Or.inl h0
  by_cases hn : i = n
  · exact Or.inr (Or.inl hn)
  have hpos := weight_pos f n i
  refine Or.inr (Or.inr ⟨by omega, by omega, ?_, ?_, ?_⟩)
  · have h := key (i-1) (by omega)
    rw [show Nat.dist i (i-1) = 1 by rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega] at h
    have hw := weight_step f (show i-1 < n by omega)
    rw [show i-1+1=i by omega] at hw
    split at hw <;> norm_num at h <;> omega
  · have h := key (i+1) (by omega)
    rw [show Nat.dist i (i+1) = 1 by rw [Nat.dist_eq_sub_of_le (by omega)]; omega] at h
    have hw := weight_step f (show i < n by omega)
    split at hw <;> norm_num at h <;> omega
  · intro j hj
    have eq : ∀ t ≤ n, weight f n t * 2^t = 3^count f t * 2^n := by
      intro t ht
      unfold weight
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ht]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^n by positivity)
    calc
      _ = 512 * (3 ^ count f i * 2^n) * 2^j := by ring
      _ = (512 * weight f n i) * (2^i*2^j) := by rw [← eq i hi]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (key j hj)
      _ = (8 + Nat.dist i j)^3 * (weight f n j * 2^j) * 2^i := by ring
      _ ≤ _ := by rw [eq j hj]; apply le_of_eq; ring

lemma near (f : ℕ → ℕ) (hp : ∀ i, 0 < f i)
    (hstep : ∀ i, f (i+1) = step (f i)) {n : ℕ}
    (hs : ∀ i j, i < j → j ≤ n → f i ≠ f j)
    {i l : ℕ} (hi : i ≤ n) (hl : l ≤ n)
    (hmin : (8+Nat.dist l i)^3 * weight f n i ≤ 512 * weight f n l) :
    f i ≤ f l ∧ (8+Nat.dist l i)^2 * f i ≤ 512 * f l := by
  let d := Nat.dist l i
  let Y := weight f n
  have hratio : 3 * f i * Y l ≤ (3+d) * f l * Y i := by
    rcases le_total i l with h|h
    · have hh := (compare f hp hstep hs h hl).1
      change f i * Y l ≤ f l * Y i at hh
      calc
        _ = 3 * (f i * Y l) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 3 hh
        _ ≤ _ := by nlinarith [Nat.zero_le (d * f l * Y i)]
    · dsimp [d]
      rw [Nat.dist_eq_sub_of_le h]
      exact (compare f hp hstep hs h hi).2
  have bound : (8+d)^3 * 3 * f i ≤ 512 * (3+d) * f l := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Y l from weight_pos f n l)
    calc
      _ = (8+d)^3 * (3*f i*Y l) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hratio
      _ = (3+d) * f l * ((8+d)^3 * Y i) := by ring
      _ ≤ _ := Nat.mul_le_mul_left ((3+d)*f l) hmin
      _ ≤ _ := by dsimp [Y, d]; apply le_of_eq; ring
  constructor
  · have hh : 512 * (3+d) ≤ (8+d)^3 * 3 := by nlinarith [Nat.zero_le (d^3)]
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hh).trans bound) (by positivity)
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 3+d by omega)
    have hh : 3+d ≤ (8+d)*3 := by omega
    calc
      _ ≤ _ := Nat.mul_le_mul_right ((8+d)^2 * f i) hh
      _ = (8+d)^3 * 3 * f i := by ring
      _ ≤ _ := bound
      _ ≤ _ := by apply le_of_eq; ring

def window (R k i : ℕ) := Ico (i - R / 4^k) (i + R / 4^k)

lemma window_size (R k i : ℕ) : (window R k i).card ≤ 2 * (R / 4^k) := by
  rw [window, Nat.card_Ico]
  omega

lemma window_mem {i l M k a : ℕ} (ha : 16^k ≤ a)
    (hb : (8+Nat.dist l i)^2 * a ≤ 1024*M) :
    l ∈ window (Nat.sqrt (1024*M)) k i := by
  have h : 8 + Nat.dist l i ≤ Nat.sqrt (1024*M) / 4^k := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    apply Nat.le_sqrt.mpr
    calc
      _ = (8+Nat.dist l i)^2 * (4^k * 4^k) := by ring
      _ = (8+Nat.dist l i)^2 * 16^k := by rw [← mul_pow]; norm_num
      _ ≤ _ := (Nat.mul_le_mul_left _ ha).trans hb
  apply mem_Ico.mpr
  rcases le_total l i with hli|hli
  · rw [Nat.dist_eq_sub_of_le hli] at h; omega
  · rw [Nat.dist_eq_sub_of_le_right hli] at h; omega

lemma layer_size {B k R : ℕ} {s : Finset ℕ} (hc : s.card ≤ B * 8^k) :
    (s.biUnion (window R k)).card ≤ 2*R*B*2^k := by
  calc
    _ ≤ ∑ i ∈ s, (window R k i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ s, 2 * (R / 4^k) := sum_le_sum (fun i _ => window_size R k i)
    _ = s.card * (2 * (R / 4^k)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc
    _ = 2*B*2^k * ((R / 4^k)*4^k) := by
      rw [show (8:ℕ)^k = 2^k * 4^k by rw [← mul_pow]; norm_num]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self R (4^k))
    _ ≤ _ := by apply le_of_eq; ring

lemma layer_sum (K : ℕ) : ∑ k ∈ range (K+1), (2:ℕ)^k ≤ 2*2^K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [sum_range_succ, pow_succ]
    omega

lemma finish {V M B K R : ℕ} (hM : 0 < M) (hR : R * R ≤ 1024*M)
    (hK : 16^K ≤ 2*M) (hV : V ≤ 4*R + 4*R*B*2^K) :
    V^4 ≤ (128+160*B)^4 * M^3 := by
  let P := max 5 (4*2^K)
  have hp : P^4 ≤ 625*M := by
    unfold P
    rcases max_choice 5 (4*2^K) with h|h
    · rw [h]; omega
    · rw [h, mul_pow, ← pow_mul, mul_comm K, pow_mul]
      change 256 * 16^K ≤ 625*M
      omega
  have hscaled : 5*V ≤ R * (4+5*B) * P := by
    have h5 : 5 ≤ P := le_max_left _ _
    have h4 : 4*2^K ≤ P := le_max_right _ _
    calc
      _ ≤ _ := Nat.mul_le_mul_left 5 hV
      _ = 4*R*5 + 5*R*B*(4*2^K) := by ring
      _ ≤ 4*R*P + 5*R*B*P :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h5) (Nat.mul_le_mul_left _ h4)
      _ ≤ _ := by apply le_of_eq; ring
  have hr : R^4 ≤ (1024*M)^2 := by
    calc
      _ = (R*R)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hR 2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (5:ℕ)^4 by decide)
  calc
    _ = (5*V)^4 := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left hscaled 4
    _ = R^4 * (4+5*B)^4 * P^4 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hr) hp
    _ ≤ _ := by apply le_of_eq; ring

open scoped Classical

lemma visit_bound (f : ℕ → ℕ) (n M B : ℕ) (hp : ∀ i, 0 < f i)
    (hstep : ∀ i, f (i+1) = step (f i))
    (hs : ∀ i j, i < j → j ≤ n → f i ≠ f j) (hM : 0 < M)
    (hB : ∀ k : ℕ, 16^k < 2*M →
       ((range (n+1)).filter (fun i => valley f n i ∧ 16^k ≤ f i ∧ f i < 16^(k+1))).card
          ≤ B * 8^k) :
    ((range (n+1)).filter (fun l => M ≤ f l ∧ f l < 2*M)).card ^ 4 ≤
      (128 + 160*B)^4 * M^3 := by
  let R := Nat.sqrt (1024*M)
  let K := Nat.log 16 (2*M-1)
  have hk : 16^K ≤ 2*M-1 := Nat.pow_log_le_self _ (by omega)
  let L := fun k : ℕ => (range (n+1)).filter
    (fun i => valley f n i ∧ 16^k ≤ f i ∧ f i < 16^(k+1))
  let all := (range (K+1)).biUnion (fun k => (L k).biUnion (window R k))
  have hall : all.card ≤ 4*R*B*2^K := by
    calc
      _ ≤ ∑ k ∈ range (K+1), ((L k).biUnion (window R k)).card := card_biUnion_le
      _ ≤ ∑ k ∈ range (K+1), 2*R*B*2^k := by
        apply sum_le_sum
        intro k h
        have hle : k ≤ K := Nat.le_of_lt_succ (mem_range.mp h)
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 16) hle
        exact layer_size (hB k (by omega))
      _ = (2*R*B)*(∑ k ∈ range (K+1), 2^k) := by rw [mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (layer_sum K)
      _ ≤ _ := by apply le_of_eq; ring
  have hc : (range (n+1)).filter (fun l => M ≤ f l ∧ f l < 2*M) ⊆
      ((window R 0 0 ∪ window R 0 n) ∪ all) := by
    intro l hl
    obtain ⟨hl',_,hf⟩ := mem_filter.mp hl
    have hln := Nat.le_of_lt_succ (mem_range.mp hl')
    obtain ⟨i,hi,hmin⟩ := exists_min_image (range (n+1))
      (fun j => (8+Nat.dist l j)^3 * weight f n j) ⟨l,hl'⟩
    have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    have h0 := hmin l hl'
    rw [Nat.dist_self, add_zero] at h0
    obtain ⟨hif,hclose⟩ := near f hp hstep hs hin hln h0
    have hdist : (8+Nat.dist l i)^2 * f i ≤ 1024*M := by omega
    have hbase : l ∈ window R 0 i := window_mem (by rw [pow_zero]; exact Nat.succ_le_of_lt (hp i)) hdist
    rcases site f hin (fun j hj => hmin j (mem_range.mpr (by omega))) with h|h|h
    · subst i; exact mem_union_left _ (mem_union_left _ hbase)
    · subst i; exact mem_union_left _ (mem_union_right _ hbase)
    · let k := Nat.log 16 (f i)
      have hkK : k ≤ K := Nat.log_mono_right (by omega)
      have hlow : 16^k ≤ f i := Nat.pow_log_le_self _ (hp i).ne'
      have hupp : f i < 16^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
      have hiL : i ∈ L k := mem_filter.mpr ⟨hi,h,hlow,hupp⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨k, mem_range.mpr (by omega),
        mem_biUnion.mpr ⟨i, hiL, window_mem hlow hdist⟩⟩)
  apply finish hM (Nat.sqrt_le (1024*M)) (show 16^K ≤ 2*M by omega)
  have he : (window R 0 0 ∪ window R 0 n).card ≤ 4*R := by
    have a := window_size R 0 0
    have b := window_size R 0 n
    simp only [pow_zero, Nat.div_one] at a b
    exact (card_union_le _ _).trans (by omega)
  exact (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add he hall))

end ValleyEstimate

open ValleyEstimate

theorem Conjectures.Collatz.BandValleyTransfer : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun x i => T^[i] x; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → X x i ≠ X x j; let V : ℕ → ℕ → ℕ → ℕ := fun x n M => ((Finset.range (n+1)).filter (fun i => M ≤ X x i ∧ X x i < 2*M)).card; ∀ x n M B : ℕ, 0 < x → 0 < M → S x n → (let W : ℕ → ℕ := fun i => ((Finset.range i).filter (fun t => X x t % 2 = 1)).card; let G : ℕ → Prop := fun i => 0 < i ∧ i < n ∧ X x (i-1) % 2 = 0 ∧ X x i % 2 = 1 ∧ ∀ j : ℕ, j ≤ n → 512 * 3 ^ (W i) * 2 ^ j ≤ (8 + Nat.dist i j) ^ 3 * 3 ^ (W j) * 2 ^ i; (∀ k : ℕ, 16 ^ k < 2 * M → ((Finset.range (n+1)).filter (fun i => G i ∧ 16 ^ k ≤ X x i ∧ X x i < 16 ^ (k+1))).card ≤ B * 8 ^ k) → V x n M ^ 4 ≤ (128 + 160 * B) ^ 4 * M ^ 3))) := by
  classical
  intro T X S V x n M B hx hM hs W G hB
  let f := X x
  have hstep : ∀ i, f (i+1) = step (f i) := by
    intro i
    exact Function.iterate_succ_apply' T i x
  have hp : ∀ i, 0 < f i := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [hstep, step]
      split <;> omega
  exact visit_bound f n M B hp hstep hs hM hB
