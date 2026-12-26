import Mathlib

/- Weighted Sidon selection at a prescribed relative cost.
The integer centers are the classical Erdős–Turán construction. The
cubic branch uses an incident-weight potential, also present in the
accepted proof of L-goldbach-rough-shift-sidon-selection. For quadratic
pools we use narrow affine bins, a second factorial moment for occupancy,
a common draw for size and price, and deletion to the desired size. -/

open Finset
noncomputable section
namespace QuadraticSidon

def Sidon (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a < b → c < d → b - a = d - c → a = c ∧ b = d

variable (g : ℕ → ℕ → ℝ)

def weight (S : Finset ℕ) := ∑ x ∈ S, ∑ y ∈ S, g x y
def degree (S : Finset ℕ) (x : ℕ) := ∑ y ∈ S, (g x y + g y x)
def boundary (P S : Finset ℕ) := ∑ x ∈ S, degree g P x

theorem weight_insert {S : Finset ℕ} {x : ℕ} (hx : x ∉ S) (hd : g x x = 0) :
    weight g (insert x S) = weight g S + degree g S x := by
  simp only [weight, degree, sum_insert hx, hd, sum_add_distrib]
  ring

theorem sum_degree (P S : Finset ℕ) :
    (∑ x ∈ P, degree g S x) = boundary g P S := by
  unfold degree boundary
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => add_comm _ _
  
theorem total_degree (P : Finset ℕ) :
    (∑ x ∈ P, degree g P x) = 2 * weight g P := by
  simp only [degree, sum_add_distrib, weight, two_mul]
  exact congrArg (_ + ·) sum_comm

def potential (P S : Finset ℕ) (r : ℕ) (D : ℝ) : ℝ :=
  D^2 * weight g S + D*r*boundary g P S + r*((r:ℝ)-1)*weight g P

theorem choose_one {P S U : Finset ℕ} (hS : S ⊆ P) (hU : U ⊆ P)
    (hg : ∀ x ∈ P, ∀ y ∈ P, 0 ≤ g x y) (hd : ∀ x, g x x = 0)
    {D : ℝ} (hD : 0 < D) (hu : D ≤ U.card) (hdis : ∀ x ∈ U, x ∉ S) (r : ℕ) :
    ∃ x ∈ U, potential g P (insert x S) r D ≤ potential g P S (r+1) D := by
  let cost := fun x => D * degree g S x + (r:ℝ) * degree g P x
  have hpos (T : Finset ℕ) (ht : T ⊆ P) (x : ℕ) (hx : x ∈ P) : 0 ≤ degree g T x :=
    sum_nonneg fun y hy => by linarith only [hg x hx y (ht hy), hg y (ht hy) x hx]
  have hc (x : ℕ) (hx : x ∈ P) : 0 ≤ cost x :=
    by
      unfold cost
      have := hpos S hS x hx
      have := hpos P Subset.rfl x hx
      positivity
  have hne : U.Nonempty := card_pos.mp (by exact_mod_cast hD.trans_le hu)
  obtain ⟨x,hx,hmin⟩ := exists_min_image U cost hne
  have hn : D * cost x ≤ D * boundary g P S + r * (2 * weight g P) := by
    calc
      _ ≤ U.card * cost x := mul_le_mul_of_nonneg_right hu (hc _ (hU hx))
      _ = ∑ _ ∈ U, cost x := by simp
      _ ≤ ∑ z ∈ U, cost z := sum_le_sum hmin
      _ ≤ ∑ z ∈ P, cost z := sum_le_sum_of_subset_of_nonneg hU (fun z hz _ => hc z hz)
      _ = _ := by simp only [cost, sum_add_distrib, ← mul_sum, total_degree, sum_degree]
  refine ⟨x,hx,?_⟩
  have hb : boundary g P (insert x S) = degree g P x + boundary g P S :=
    sum_insert (hdis x hx)
  unfold potential
  rw [weight_insert _ (hdis x hx) (hd x),hb,Nat.cast_add,Nat.cast_one]
  unfold cost at hn
  linarith only [hn]

theorem sum_no_loops (S : Finset ℕ) (hd : ∀ x, g x x = 0) :
    weight g S = ∑ x ∈ S, ∑ y ∈ S.erase x, g x y := by
  exact sum_congr rfl fun x hx => by rw [← sum_erase_add _ _ hx,hd, add_zero]

/-- Conditional expectation with a uniform lower bound for the number
of allowed extensions of each admissible initial set. -/
theorem greedy {P : Finset ℕ} {k : ℕ} (ok : Finset ℕ → Prop) (empty : ok ∅)
    (hg : ∀ x ∈ P, ∀ y ∈ P, 0 ≤ g x y) (hd : ∀ x, g x x = 0)
    {D : ℝ} (hD : 0 < D)
    (extend : ∀ S ⊆ P, ok S → S.card < k →
      ∃ U ⊆ P, D ≤ (U.card:ℝ) ∧ ∀ x ∈ U, x ∉ S ∧ ok (insert x S)) :
    ∃ A : Finset ℕ, A ⊆ P ∧ A.card = k ∧ ok A ∧
      D^2 * weight g A ≤ k*((k:ℝ)-1)*weight g P := by
  suffices aux : ∀ r : ℕ, ∀ S ⊆ P, ok S → S.card + r = k →
      ∃ A : Finset ℕ, A ⊆ P ∧ A.card = k ∧ ok A ∧
        D^2 * weight g A ≤ potential g P S r D by
    simpa [potential, weight, boundary] using aux k ∅ (empty_subset _) empty (by simp)
  intro r
  induction r with
  | zero =>
    intro S hS hs hr
    exact ⟨S,hS,by simpa using hr,hs,by simp [potential]⟩
  | succ r ih =>
    intro S hS hs hr
    obtain ⟨U,hU,hu,hn⟩ := extend S hS hs (by omega)
    obtain ⟨x,hx,hcost⟩ := choose_one g hS hU hg hd hD hu (fun x hx => (hn x hx).1) r
    obtain ⟨A,hA,hkA,hsA,hwA⟩ := ih (insert x S)
      (insert_subset (hU hx) hS) (hn x hx).2
      (by rw [card_insert_of_notMem (hn x hx).1]; omega)
    exact ⟨A,hA,hkA,hsA,hwA.trans hcost⟩

theorem weight_nonneg {P : Finset ℕ} (hg : ∀ x ∈ P, ∀ y ∈ P, 0 ≤ g x y) :
    0 ≤ weight g P :=
  sum_nonneg fun x hx => sum_nonneg fun y hy => hg x hx y hy

section Centers

private theorem recover_high {a b c d w : ℕ} (hb : b < w) (hd : d < w)
    (h : w*a + b = w*c + d) : a = c := by
  rcases lt_trichotomy a c with h₁|h₁|h₁
  · have hh := Nat.mul_le_mul_left w h₁
    rw [Nat.mul_succ] at hh
    omega
  · exact h₁
  · have hh := Nat.mul_le_mul_left w h₁
    rw [Nat.mul_succ] at hh
    omega

variable {p : ℕ}

def center (i : Fin p) : ℕ := 2*p*i.val + i.val^2 % p

theorem center_lt (i : Fin p) : center i < 2*p^2 := by
  have h₀ := Nat.mod_lt (i.val^2) (Nat.zero_le _ |>.trans_lt i.isLt)
  have h₁ := Nat.mul_le_mul_left (2*p) i.isLt
  rw [Nat.mul_succ] at h₁
  unfold center
  nlinarith

theorem center_injective : Function.Injective (center (p:=p)) := by
  intro a b h
  have hp : 0 < p := (Nat.zero_le _).trans_lt a.isLt
  apply Fin.ext
  exact recover_high (w:=2*p) ((Nat.mod_lt (a.val ^ 2) hp).trans_le (by omega))
    ((Nat.mod_lt (b.val ^ 2) hp).trans_le (by omega)) h

private theorem small_cast_eq {a b q : ℕ} (ha : a < q) (hb : b < q)
    (h : (a:ZMod q) = b) : a = b := by
  rw [← ZMod.val_natCast_of_lt ha, ← ZMod.val_natCast_of_lt hb, h]

private theorem unordered [Fact p.Prime] (hp : 2 < p) (x y z t : ZMod p)
    (h : x+y = z+t) (h₂ : x^2+y^2 = z^2+t^2) : x = z ∨ x = t := by
  have hc : (2:ZMod p) ≠ 0 := by
    intro he
    have h₀ := small_cast_eq hp (by omega : 0 < p) (by simpa using he)
    omega
  have hz : 2 * ((x-z)*(x-t)) = 0 := by
    linear_combination h₂ + (x-y-z-t) * h
  simpa only [mul_eq_zero, sub_eq_zero] using (mul_eq_zero.mp hz).resolve_left hc

theorem center_pair [Fact p.Prime] (hp : 2 < p) (i j u v : Fin p)
    (h : center i + center j = center u + center v) :
    (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  have lows (a b : Fin p) : a.val^2 % p + b.val^2 % p < 2*p := by
    have hp₀ : 0 < p := by omega
    have h₁ := Nat.mod_lt (a.val^2) hp₀
    have h₂ := Nat.mod_lt (b.val^2) hp₀
    omega
  unfold center at h
  rw [add_add_add_comm, add_add_add_comm (2*p*u.val), ← mul_add, ← mul_add] at h
  have hsum := recover_high (lows i j) (lows u v) h
  rw [hsum] at h
  have hsq := Nat.add_left_cancel h
  have h₁ := congrArg (fun a : ℕ => (a : ZMod p)) hsum
  have h₂ := congrArg (fun a : ℕ => (a : ZMod p)) hsq
  simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] at h₁ h₂
  rcases unordered hp _ _ _ _ h₁ h₂ with he|he
  · have hu := small_cast_eq i.isLt u.isLt he
    exact .inl ⟨Fin.ext hu, Fin.ext (by omega)⟩
  · have hv := small_cast_eq i.isLt v.isLt he
    exact .inr ⟨Fin.ext hv, Fin.ext (by omega)⟩

end Centers

section Bins

variable {p q w : ℕ}

/-- Leave an interval of the same length after each occupied interval.
This makes the sum of two offsets too small to cause a carry. -/
def bin (q w : ℕ) (i : Fin p) : Finset (ZMod q) :=
  (range w).image fun r => ((2*w*center i + r : ℕ) : ZMod q)

def bins (p q w : ℕ) : Finset (ZMod q) := univ.biUnion (bin (p:=p) q w)

theorem interval_lt (hsize : 8*p^2*w ≤ q) (i : Fin p) {r : ℕ} (hr : r < w) :
    2 * (2*w*center i + r) < q := by
  have h := Nat.mul_le_mul_left (2*w) (center_lt i)
  rw [Nat.mul_succ] at h
  linarith only [h,hr,hsize]

theorem card_bin (hsize : 8*p^2*w ≤ q) (i : Fin p) : (bin q w i).card = w := by
  unfold bin
  rw [card_image_of_injOn, card_range]
  intro r hr s hs h
  have ha := interval_lt hsize i (mem_range.mp hr)
  have hb := interval_lt hsize i (mem_range.mp hs)
  exact Nat.add_left_cancel (small_cast_eq (by omega) (by omega) h)

theorem bin_uniq (hsize : 8*p^2*w ≤ q) {i j : Fin p} {z : ZMod q}
    (hi : z ∈ bin q w i) (hj : z ∈ bin q w j) : i = j := by
  obtain ⟨r,hr,he⟩ := mem_image.mp hi
  obtain ⟨s,hs,hf⟩ := mem_image.mp hj
  rw [mem_range] at hr hs
  have ha := interval_lt hsize i hr
  have hb := interval_lt hsize j hs
  have hc := small_cast_eq (by omega : 2*w*center i + r < q)
    (by omega : 2*w*center j + s < q) (he.trans hf.symm)
  exact center_injective (recover_high (by omega : r < 2*w) (by omega : s < 2*w) hc)

theorem card_bins (hsize : 8*p^2*w ≤ q) : (bins p q w).card = p*w := by
  unfold bins
  rw [card_biUnion]
  · simp [card_bin hsize]
  · intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj => hij (bin_uniq hsize hi hj)

theorem bin_pair [Fact p.Prime] (hp : 2 < p) (hsize : 8*p^2*w ≤ q)
    {i j u v : Fin p} {a b c d : ZMod q}
    (ha : a ∈ bin q w i) (hb : b ∈ bin q w j)
    (hc : c ∈ bin q w u) (hd : d ∈ bin q w v) (he : a + b = c + d) :
    (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
  rw [mem_range] at hr hs hx hy
  have h₁ := interval_lt hsize i hr
  have h₂ := interval_lt hsize j hs
  have h₃ := interval_lt hsize u hx
  have h₄ := interval_lt hsize v hy
  rw [← Nat.cast_add, ← Nat.cast_add] at he
  have h := small_cast_eq
    (by omega : 2*w*center i + r + (2*w*center j + s) < q)
    (by omega : 2*w*center u + x + (2*w*center v + y) < q) he
  rw [add_add_add_comm, add_add_add_comm (2*w*center u), ← mul_add, ← mul_add] at h
  exact center_pair hp i j u v (recover_high (by omega : r+s < 2*w) (by omega : x+y < 2*w) h)

end Bins

section Samples

variable {q : ℕ} [Fact q.Prime]

abbrev Sample (q : ℕ) := ZMod q × ZMod q

def pos (s : Sample q) (x : ℕ) : ZMod q := s.1 * x + s.2

def mark (U : Finset (ZMod q)) (x : ℕ) (s : Sample q) : ℝ :=
  if pos s x ∈ U then 1 else 0

def sample (P : Finset ℕ) (U : Finset (ZMod q)) (s : Sample q) : Finset ℕ :=
  P.filter fun x => pos s x ∈ U

theorem mark_mean (U : Finset (ZMod q)) (x : ℕ) :
    univ.expect (mark U x) = U.card / (q:ℝ) := by
  let F : Sample q → Sample q := fun s => (s.1, pos s x)
  have h : Function.Injective F := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    simp only [F, pos, Prod.mk.injEq] at he
    rcases he with ⟨rfl,he⟩
    exact Prod.ext rfl (add_left_cancel he)
  rw [expect_eq_sum_div_card,
    Fintype.sum_bijective F (Finite.injective_iff_bijective.mp h) (mark U x)
      (fun s => if s.2 ∈ U then (1:ℝ) else 0) (fun s => rfl), Fintype.sum_prod_type]
  simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_univ, mul_one,
    Sample, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  field_simp

/-- Distinct inputs have independent uniform affine images. -/
theorem pair_mean (U : Finset (ZMod q)) {x y : ℕ} (hx : x < q) (hy : y < q) (hxy : x ≠ y) :
    (univ.expect fun s => mark U x s * mark U y s) = (U.card / (q:ℝ))^2 := by
  have hn : (x:ZMod q) - y ≠ 0 := sub_ne_zero.mpr fun h => hxy (small_cast_eq hx hy h)
  let F : Sample q → Sample q := fun s => (pos s x, pos s y)
  have h : Function.Injective F := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    simp only [F, pos, Prod.mk.injEq] at he
    have ha : a = c := by
      apply mul_right_cancel₀ hn
      linear_combination he.1 - he.2
    subst c
    exact Prod.ext rfl (add_left_cancel he.1)
  rw [expect_eq_sum_div_card,
    Fintype.sum_bijective F (Finite.injective_iff_bijective.mp h) (fun s => mark U x s * mark U y s)
      (fun s => (if s.1 ∈ U then (1:ℝ) else 0) * (if s.2 ∈ U then 1 else 0))
      (fun s => rfl), Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum univ univ (fun x => if x ∈ U then (1:ℝ) else 0)
    (fun x => if x ∈ U then (1:ℝ) else 0)]
  simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_univ,
    mul_one, Sample, Fintype.card_prod, ZMod.card, Nat.cast_mul, pow_two, div_mul_div_comm]

theorem card_sample (P : Finset ℕ) (U : Finset (ZMod q)) (s : Sample q) :
    ((sample P U s).card : ℝ) = ∑ x ∈ P, mark U x s := by
  simp only [sample, mark, sum_boole]

theorem mean_size (P : Finset ℕ) (U : Finset (ZMod q)) :
    (univ.expect fun s => ((sample P U s).card : ℝ)) = P.card * (U.card / (q:ℝ)) := by
  simp only [card_sample, expect_sum_comm, mark_mean, sum_const, nsmul_eq_mul]

theorem exp_weight {P : Finset ℕ} (U : Finset (ZMod q))
    (hP : ∀ x ∈ P, x < q) (hd : ∀ x, g x x = 0) :
    (univ.expect fun s => weight g (sample P U s)) = (U.card / (q:ℝ))^2 * weight g P := by
  have form (s : Sample q) :
      weight g (sample P U s) = ∑ x ∈ P, ∑ y ∈ P, mark U x s * mark U y s * g x y := by
    unfold weight sample
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_filter]
    by_cases h : pos s x ∈ U
    · simp only [h, ite_true, mark, one_mul, ite_mul, zero_mul]
    · simp only [h, ite_false, mark, zero_mul, sum_const_zero]
  simp only [form, expect_sum_comm]
  simp only [weight, mul_sum]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  by_cases hxy : x = y
  · subst y
    simp [hd]
  · rw [← expect_mul, pair_mean U (hP _ hx) (hP _ hy) hxy]

private theorem distinct_weight (P : Finset ℕ) :
    weight (fun x y => if x = y then 0 else 1) P = (P.card:ℝ) * (P.card - 1:ℝ) := by
  unfold weight
  calc
    _ = ∑ _ ∈ P, ((P.card:ℝ) - 1) := by
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_erase_add _ _ hx]
      have h : (∑ y ∈ P.erase x, if x = y then (0:ℝ) else 1) = ∑ _ ∈ P.erase x, (1:ℝ) :=
        sum_congr rfl fun y hy => ite_eq_right (mem_erase.mp hy).1.symm
      rw [h, sum_const, card_erase_of_mem hx]
      simp [Nat.cast_sub (card_pos.mpr ⟨x,hx⟩)]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end Samples

private theorem at_least_avg {Ω : Type} [Fintype Ω] [Nonempty Ω] (a : Ω → ℝ) :
    ∃ s, univ.expect a ≤ a s := by
  obtain ⟨s,_,hs⟩ := exists_max_image univ a univ_nonempty
  exact ⟨s, expect_le univ_nonempty hs⟩

section Occupancy

variable {p q w : ℕ} [Fact q.Prime]

private theorem occupancy_point (T : Finset ℕ) :
    (T.card : ℝ) - T.card * ((T.card : ℝ) - 1) / 2 ≤
      if T.Nonempty then (1 : ℝ) else 0 := by
  split
  · rename_i h
    have ha := card_pos.mpr h
    rcases eq_or_lt_of_le (show 1 ≤ T.card from ha) with h|h
    · norm_num [← h]
    · have hb : (2:ℝ) ≤ T.card := by exact_mod_cast (show 2 ≤ T.card from h)
      nlinarith [mul_nonneg (sub_nonneg.mpr hb)
        (show (0:ℝ) ≤ T.card - (1:ℝ) by linarith)]
  · rename_i h
    simp [not_nonempty_iff_eq_empty.mp h]

/-- An occupied bin counts once even if it contains several elements. The
second factorial moment bounds the number lost by choosing one representative. -/
theorem occupied_prob (U : Finset (ZMod q)) {P : Finset ℕ} (hP : ∀ x ∈ P, x < q)
    (μ : ℝ) (hμ : μ = P.card * (U.card / (q:ℝ))) :
    μ - μ^2 / 2 ≤ univ.expect fun s =>
      if (sample P U s).Nonempty then (1:ℝ) else 0 := by
  have hp := exp_weight (fun x y => if x = y then 0 else 1) U hP (by simp)
  simp only [distinct_weight] at hp
  refine le_trans ?_ (expect_le_expect fun s _ => occupancy_point (sample P U s))
  rw [expect_sub_distrib, mean_size, ← expect_div, hp, hμ]
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) P.card) (sq_nonneg (U.card/(q:ℝ)))]

def hit (P : Finset ℕ) (p w : ℕ) (s : Sample q) : Finset (Fin p) :=
  univ.filter fun i => (sample P (bin q w i) s).Nonempty

theorem expected_hit {P : Finset ℕ} (hP : ∀ x ∈ P, x < q)
    (hsize : 8*p^2*w ≤ q) (μ : ℝ) (hμ : μ = P.card * ((w:ℝ)/q)) :
    (p:ℝ) * (μ - μ^2 / 2) ≤ univ.expect fun s : Sample q => ((hit P p w s).card : ℝ) := by
  simp only [hit, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    expect_sum_comm]
  exact le_trans (by simp [mul_sub]) (sum_le_sum (s := univ) fun i _ =>
    occupied_prob (bin q w i) hP μ (by rw [card_bin hsize]; exact hμ))

end Occupancy

/-- A tangent to the falling factorial, nonpositive below the desired size.
This one inequality captures both the size and the cost requirement. -/
theorem large_draw {Ω : Type} [Fintype Ω] [Nonempty Ω] (D W : Ω → ℝ)
    {k d A B : ℝ} (hk : 2 ≤ k) (hd : 2*k ≤ d) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hw : ∀ s, 0 ≤ W s) (hD : d ≤ univ.expect D)
    (hW : B * univ.expect W ≤ A * (d * (d-1))) :
    ∃ s, k ≤ D s ∧ B * W s ≤ A * (D s * (D s-1)) := by
  by_contra! h
  have tangent (s : Ω) : (2*d-1)*D s - d^2 ≤ D s * (D s-1) := by
    nlinarith [sq_nonneg (D s - d)]
  have bound (s : Ω) : A * ((2*d-1)*D s - d^2) ≤ B * W s := by
    by_cases hs : k ≤ D s
    · exact (mul_le_mul_of_nonneg_left (tangent s) ha).trans (h s hs).le
    · apply le_trans (mul_nonpos_of_nonneg_of_nonpos ha _) (mul_nonneg hb (hw s))
      nlinarith [mul_le_mul_of_nonneg_left (show D s ≤ d/2 by linarith)
        (show 0 ≤ 2*d-1 by linarith)]
  obtain ⟨s,hs⟩ := at_least_avg D
  have strict := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (tangent s) ha)
    (h s (by linarith))
  have hl := expect_lt_expect (s:=univ) (fun a _ => bound a) ⟨s,mem_univ _,strict⟩
  simp only [← mul_expect, expect_sub_distrib, expect_const univ_nonempty] at hl
  have hm : d * (d-1) ≤ (2*d-1) * univ.expect D - d^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*d-1 by linarith)]
  exact hl.not_ge (hW.trans (mul_le_mul_of_nonneg_left hm ha))

/-- Choosing many narrow bins keeps the loss proportional to 1/ℓ. -/
private theorem occupancy_budget {L p K μ : ℝ} (hL : 3 ≤ L) (hK : 2*L ≤ K)
    (hp : 5*L*K ≤ p) (lo : 4 ≤ 9*L*μ) (hi : 2*L*μ ≤ 1) :
    let d := p*(μ-μ^2/2)
    2*K ≤ d ∧ L*(p*μ)^2 ≤ (L+1)*(d*(d-1)) := by
  intro d
  have hl : 0 < L := by linarith
  have hk : 0 < K := by linarith
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hm : 0 < μ := pos_of_mul_pos_right (by linarith : 0 < 9*L*μ) (by positivity)
  let x := p * μ
  have hx : 0 ≤ x := by unfold x; positivity
  have hscale : 20*K ≤ 9*x := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_right hp hm.le, mul_le_mul_of_nonneg_right lo hk.le]
  have hmin : (4*L-1)*x ≤ 4*L*d := by
    unfold d x
    linarith only [mul_le_mul_of_nonneg_left hi hx]
  have hu : d ≤ x := by
    unfold d x
    nlinarith [mul_nonneg hp₀.le (sq_nonneg μ)]
  have hd : 2*K ≤ d := by
    have h : 11*x ≤ 12*d := by
      linarith only [hmin, mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hu)]
    linarith only [hscale,h,hk]
  refine ⟨hd,?_⟩
  have hd₀ : 4*L ≤ d := by linarith
  have h₁ : (4*L-2)*x^2 ≤ 4*L*d^2 := by
    linarith only [mul_le_mul_of_nonneg_right hmin hx, mul_nonneg hl.le (sq_nonneg (d-x))]
  have h₂ : 4*L*d ≤ x^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hd₀ (show 0 ≤ d by linarith)]
  have h₃ : (4*L-3)*x^2 ≤ 4*L*(d*(d-1)) := by linarith only [h₁,h₂]
  change L*x^2 ≤ _
  apply le_of_mul_le_mul_left _ hl
  linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ L+1 by linarith),
    mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg x)]

private theorem sparse_width {L p K N q : ℕ} (hl : 3 ≤ L) (hk : 2 ≤ K)
    (hp : p ≤ 10*L*K) (hn : 400*L*K^2 ≤ N) (hq : 16*L*N < q) :
    ∃ w : ℕ, 8*p^2*w ≤ q ∧
      4 ≤ 9*(L:ℝ)*(N*((w:ℝ)/q)) ∧ 2*(L:ℝ)*(N*((w:ℝ)/q)) ≤ 1 := by
  have lpos : 0 < L := by omega
  have kpos : 0 < K := by omega
  have npos : 0 < N := lt_of_lt_of_le (by positivity) hn
  have den : 0 < 2*L*N := by positivity
  let w := q / (2*L*N)
  have hw : 8 ≤ w := (Nat.le_div_iff_mul_le den).mpr (by linarith only [hq])
  have lower : 2*L*N*w ≤ q := Nat.mul_div_le _ _
  have upper : q < 2*L*N*(w+1) := Nat.lt_mul_div_succ _ den
  have qpos : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  refine ⟨w,?_,?_,?_⟩
  · refine le_trans (Nat.mul_le_mul_right w ?_) lower
    calc
      _ ≤ 8*(10*L*K)^2 := by gcongr
      _ ≤ 2*L*N := by linarith only [Nat.mul_le_mul_left (2*L) hn]
  · rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ qpos]
    exact_mod_cast (show 4*q ≤ 9*L*(N*w) by
      linarith only [upper,Nat.mul_le_mul_left (L*N) hw])
  · rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ qpos, one_mul, ← mul_assoc]
    exact_mod_cast lower


/-- Delete a vertex of maximum incident weight until exactly k remain.
Each deletion preserves or lowers the average over ordered distinct pairs. -/
theorem trim {T : Finset ℕ} {k : ℕ} (hk : 2 ≤ k) (ht : k ≤ T.card)
    (hg : ∀ a ∈ T, ∀ b ∈ T, 0 ≤ g a b) (hd : ∀ x, g x x = 0) :
    ∃ A : Finset ℕ, A ⊆ T ∧ A.card = k ∧
      (T.card:ℝ) * ((T.card:ℝ)-1) * weight g A ≤ (k:ℝ) * ((k:ℝ)-1) * weight g T := by
  induction T using Finset.eraseInduction with
  | _ T ih =>
    rcases ht.eq_or_lt with h|h
    · exact ⟨T,Subset.rfl,h.symm,by rw [h]⟩
    obtain ⟨x,hx,hmax⟩ := exists_max_image T (degree g T) (card_pos.mp (by omega))
    have havg : 2 * weight g T ≤ (T.card:ℝ) * degree g T x := by
      calc
        _ = ∑ y ∈ T, degree g T y := (total_degree g T).symm
        _ ≤ ∑ _ ∈ T, degree g T x := sum_le_sum hmax
        _ = _ := by simp
    have hdegree : degree g (T.erase x) x = degree g T x := by
      unfold degree
      rw [← sum_erase_add T _ hx, hd, zero_add, add_zero]
    have hdel := weight_insert g (notMem_erase x T) (hd x)
    rw [insert_erase hx,hdegree] at hdel
    have hstep : (T.card:ℝ) * weight g (T.erase x) ≤ ((T.card:ℝ)-2) * weight g T := by
      linarith only [havg, congrArg (fun z : ℝ => T.card * z) hdel]
    obtain ⟨A,hA,ha,hw⟩ := ih x hx (by rw [card_erase_of_mem hx]; omega)
      (fun _ hy _ hz => hg _ (mem_of_mem_erase hy) _ (mem_of_mem_erase hz))
    refine ⟨A,hA.trans (erase_subset _ _),ha,?_⟩
    rw [cast_card_erase_of_mem hx] at hw
    have hT : (2:ℝ) < T.card := by exact_mod_cast hk.trans_lt h
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hT)
    linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) T.card),
      mul_le_mul_of_nonneg_left hstep (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr hk₁))]

/-- One representative from each occupied bin forms a Sidon set in the sample. -/
theorem transversal {p q w : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hsize : 8*p^2*w ≤ q) (P : Finset ℕ) (s : Sample q) :
    ∃ A ⊆ sample P (bins p q w) s, Sidon A ∧
      A.card = (univ.filter fun i : Fin p => (sample P (bin q w i) s).Nonempty).card := by
  classical
  let I := univ.filter fun i : Fin p => (sample P (bin q w i) s).Nonempty
  have pick (i : Fin p) : ∃ x, i ∈ I → x ∈ sample P (bin q w i) s := by
    by_cases hi : i ∈ I
    · obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose r hr using pick
  have hmem {i : Fin p} (hi : i ∈ I) : pos s (r i) ∈ bin q w i :=
    (mem_filter.mp (hr i hi)).2
  have hin : Set.InjOn r I := by
    intro i hi j hj he
    have hu := hmem hi
    rw [he] at hu
    exact bin_uniq hsize hu (hmem hj)
  refine ⟨I.image r,?_,?_,card_image_of_injOn hin⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp (hr i hi)).1,mem_biUnion.mpr ⟨i,mem_univ _,hmem hi⟩⟩
  · intro a ha b hb c hc d hd hab hcd he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    have hnat : r i + r v = r j + r u := by omega
    have hpos : pos s (r i) + pos s (r v) = pos s (r j) + pos s (r u) := by
      have hh := congrArg (fun x : ℕ => (x : ZMod q)) hnat
      simp only [Nat.cast_add] at hh
      unfold pos
      linear_combination s.1 * hh
    rcases bin_pair hp hsize (hmem hi) (hmem hv) (hmem hj) (hmem hu) hpos with h|h
    · exact (hab.ne (congrArg r h.1)).elim
    · exact ⟨congrArg r h.1,congrArg r h.2.symm⟩

private theorem weight_mono {T S : Finset ℕ} (h : T ⊆ S)
    (hg : ∀ a ∈ S, ∀ b ∈ S, 0 ≤ g a b) :
    weight g T ≤ weight g S := by
  apply le_trans (sum_le_sum (s := T) fun i hi =>
    sum_le_sum_of_subset_of_nonneg h (fun j hj _ => hg i (h hi) j hj))
  exact sum_le_sum_of_subset_of_nonneg h fun i hi _ => sum_nonneg (hg i hi)

private theorem cost_transfer {B C K R W V : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hc : B * W ≤ C * R) (hw : R * V ≤ K * W) :
    B * V ≤ K * C := by
  apply le_of_mul_le_mul_left _ hR
  linarith only [mul_le_mul_of_nonneg_left hw hB,mul_le_mul_of_nonneg_left hc hK]

theorem price_quadratic (P : Finset ℕ) (k L : ℕ) (hk : 2 ≤ k) (hl : 3 ≤ L)
    (hn : 400*L*(max k (2*L))^2 ≤ P.card)
    (hg : ∀ a ∈ P, ∀ b ∈ P, 0 ≤ g a b) (hd : ∀ x, g x x = 0) :
    ∃ A : Finset ℕ, A ⊆ P ∧ A.card = k ∧ Sidon A ∧
      (L:ℝ)*(P.card:ℝ)^2*weight g A ≤
        ((k:ℝ)*(k-1:ℝ))*(((L:ℝ)+1)*weight g P) := by
  let K := max k (2*L)
  have hkK : k ≤ K := le_max_left _ _
  have hLK : 2*L ≤ K := le_max_right _ _
  have hK : 2 ≤ K := hk.trans hkK
  have hl₀ : 0 < L := by omega
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (5*L*K) (by
    have : 0 < K := by omega
    have : 0 < 5*L*K := by positivity
    omega)
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (16*L*P.card + P.sup id + 1)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hprime⟩
  have hP (x : ℕ) (hx : x ∈ P) : x < q := by
    have hx' : x ≤ P.sup id := le_sup (f:=id) hx
    omega
  obtain ⟨w,hsize,hlo,hhi⟩ := sparse_width (p:=p) (q:=q) hl hK
    (by linarith only [hi]) hn (by omega)
  let μ : ℝ := P.card*((w:ℝ)/q)
  let d : ℝ := p*(μ-μ^2/2)
  obtain ⟨hdK,hbudget⟩ := occupancy_budget (p:=(p:ℝ)) (K:=(K:ℝ)) (μ:=μ)
    (by exact_mod_cast hl) (by exact_mod_cast hLK) (by exact_mod_cast lo.le) hlo hhi
  have hdk : 2*(k:ℝ) ≤ d := le_trans (by exact_mod_cast Nat.mul_le_mul_left 2 hkK) hdK
  let D := fun s : Sample q => ((hit P p w s).card:ℝ)
  let T := fun s : Sample q => sample P (bins p q w) s
  let W := fun s : Sample q => weight g (T s)
  have ht (s : Sample q) : T s ⊆ P := filter_subset _ _
  have hW (s) : 0 ≤ W s := weight_nonneg g (fun _ ha _ hb => hg _ (ht s ha) _ (ht s hb))
  have hE : (L:ℝ)*(P.card:ℝ)^2*univ.expect W ≤
      ((L:ℝ)+1)*weight g P*(d*(d-1)) := by
    unfold W T
    rw [exp_weight g _ hP hd,card_bins hsize,Nat.cast_mul]
    calc
      _ = (L:ℝ)*(p*μ)^2*weight g P := by unfold μ; ring
      _ ≤ _ := by
        rw [mul_right_comm ((L:ℝ)+1)]
        exact mul_le_mul_of_nonneg_right hbudget (weight_nonneg g hg)
  obtain ⟨s,hcard,hcost⟩ := large_draw D W (by exact_mod_cast hk) hdk
    (mul_nonneg (by positivity) (weight_nonneg g hg)) (by positivity) hW
    (expected_hit hP hsize μ rfl) hE
  have hprime2 : 2 < p := by
    have : 5 ≤ 5*L*K := by nlinarith
    omega
  obtain ⟨S,hs,hSid,he⟩ := transversal hprime2 hsize P s
  have heq : (S.card:ℝ) = D s := by unfold D hit; rw [he]
  rw [← heq] at hcard hcost
  have hS : S ⊆ P := hs.trans (ht s)
  obtain ⟨A,ha,ha',hw⟩ := trim g hk (by exact_mod_cast hcard)
    (fun _ hx _ hy => hg _ (hS hx) _ (hS hy)) hd
  have h₁ : (1:ℝ) < k := by exact_mod_cast (show 1 < k from hk)
  have hr : 0 < (S.card:ℝ)*((S.card:ℝ)-1) :=
    mul_pos (by linarith) (sub_pos.mpr (h₁.trans_le hcard))
  have hc : 0 ≤ (k:ℝ)*((k:ℝ)-1) := mul_nonneg (by positivity) (by linarith)
  refine ⟨A,ha.trans hS,ha',fun x hx y hy u hu v hv =>
    hSid x (ha hx) y (ha hy) u (ha hu) v (ha hv),?_⟩
  exact cost_transfer hr (by positivity) hc hcost (hw.trans
    (mul_le_mul_of_nonneg_left (weight_mono g hs (fun _ hx _ hy =>
      hg _ (ht s hx) _ (ht s hy))) hc))

/-- Old elements, translates of old differences and midpoints are the only obstructions. -/
def forbidden (S : Finset ℕ) : Finset ℕ :=
  S ∪ ((S ×ˢ S) ×ˢ S).image (fun t => t.1.1 + t.1.2 - t.2) ∪
    (S ×ˢ S).image (fun t => (t.1 + t.2) / 2)

theorem insert_sidon {S : Finset ℕ} (hs : Sidon S) {x : ℕ} (hx : x ∉ forbidden S) :
    Sidon (insert x S) := by
  have tr {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : x ≠ a+b-c := by
    intro h
    apply hx
    exact mem_union.mpr (.inl (mem_union.mpr (.inr
      (mem_image.mpr ⟨((a,b),c), mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hc⟩,h.symm⟩))))
  have mid {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) : x ≠ (a+b)/2 := by
    intro h
    apply hx
    exact mem_union.mpr (.inr (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,h.symm⟩))
  have cases₂ {a b : ℕ} (ha : a ∈ insert x S) (hb : b ∈ insert x S) (hlt : a < b) :
      (a ∈ S ∧ b ∈ S) ∨ (a = x ∧ b ∈ S) ∨ (a ∈ S ∧ b = x) := by
    rcases mem_insert.mp ha with h|h <;> rcases mem_insert.mp hb with j|j
    · omega
    · exact .inr (.inl ⟨h,j⟩)
    · exact .inr (.inr ⟨h,j⟩)
    · exact .inl ⟨h,j⟩
  intro a ha b hb c hc d hd hab hcd he
  rcases cases₂ ha hb hab with ⟨a₀,b₀⟩ | ⟨ax,b₀⟩ | ⟨a₀,bx⟩ <;>
    rcases cases₂ hc hd hcd with ⟨c₀,d₀⟩ | ⟨cx,d₀⟩ | ⟨c₀,dx⟩
  · exact hs a a₀ b b₀ c c₀ d d₀ hab hcd he
  · exact (tr a₀ d₀ b₀ (by omega)).elim
  · exact (tr b₀ c₀ a₀ (by omega)).elim
  · exact (tr b₀ c₀ d₀ (by omega)).elim
  · omega
  · exact (mid b₀ c₀ (by omega)).elim
  · exact (tr a₀ d₀ c₀ (by omega)).elim
  · exact (mid a₀ d₀ (by omega)).elim
  · omega

/-- Before the kth insertion, the number of forbidden shifts is at most k³.
This bound retains the dependence on k even when the pool is much larger. -/
theorem forbidden_card_le {S : Finset ℕ} {k : ℕ} (hs : S.card < k) :
    (forbidden S).card ≤ k^3 := by
  calc
    _ ≤ S.card + S.card * S.card * S.card + S.card * S.card := by
      unfold forbidden
      refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_image_le.trans ?_) _)) (card_image_le.trans ?_))
      · simp only [card_product, le_refl]
      · simp only [card_product, le_refl]
    _ ≤ (S.card + 1)^3 := by nlinarith
    _ ≤ k^3 := Nat.pow_le_pow_left hs _

theorem price_cubic (P : Finset ℕ) (k L : ℕ) (hk : 2 ≤ k)
    (hn : (2*L+2)*k^3 ≤ P.card)
    (hg : ∀ a ∈ P, ∀ b ∈ P, 0 ≤ g a b) (hd : ∀ x, g x x = 0) :
    ∃ A : Finset ℕ, A ⊆ P ∧ A.card = k ∧ Sidon A ∧
      (L:ℝ)*(P.card:ℝ)^2*weight g A ≤
        ((k:ℝ)*(k-1:ℝ))*(((L:ℝ)+1)*weight g P) := by
  have hp : k^3 < P.card := by
    have : 0 < k := by omega
    linarith only [hn,show 0 < k^3 by positivity,Nat.zero_le (L*k^3)]
  let D := (P.card:ℝ) - (k:ℝ)^3
  have hD : 0 < D := sub_pos.mpr (by exact_mod_cast hp)
  have ext (S : Finset ℕ) (_ : S ⊆ P) (hs : Sidon S) (hlt : S.card < k) :
      ∃ U ⊆ P, D ≤ (U.card:ℝ) ∧ ∀ x ∈ U, x ∉ S ∧ Sidon (insert x S) := by
    refine ⟨P \ forbidden S, sdiff_subset, ?_, fun x hx => ?_⟩
    · apply sub_le_iff_le_add.mpr
      exact_mod_cast (card_le_card_sdiff_add_card (s:=P) (t:=forbidden S)).trans
        (Nat.add_le_add_left (forbidden_card_le hlt) _)
    · have hx₀ := (mem_sdiff.mp hx).2
      exact ⟨fun h => hx₀ (mem_union.mpr (.inl (mem_union.mpr (.inl h)))),
        insert_sidon hs hx₀⟩
  obtain ⟨A,hA,ha,hs,hm⟩ := greedy g Sidon (by simp [Sidon]) hg hd hD ext
  have hm₁ : (2*(L:ℝ)+2)*(k:ℝ)^3 ≤ P.card := by exact_mod_cast hn
  have bound : (L:ℝ)*(P.card:ℝ)^2 ≤ ((L:ℝ)+1) * D^2 := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_right hm₁ (Nat.cast_nonneg (α:=ℝ) P.card),
      show 0 ≤ ((L:ℝ)+1)*((k:ℝ)^3)^2 by positivity]
  have hu := weight_nonneg g (P:=A) fun x hx y hy => hg x (hA hx) y (hA hy)
  refine ⟨A,hA,ha,hs,?_⟩
  linarith only [mul_le_mul_of_nonneg_right bound hu,
    mul_le_mul_of_nonneg_left hm (show 0 ≤ (L:ℝ)+1 by positivity)]

end QuadraticSidon
end

open QuadraticSidon

/-- Directed weighted Sidon extraction with a tunable accuracy parameter.
For fixed L the required pool size is quadratic in the desired cardinality.
For 3 ≤ L ≤ k/2 it suffices to take 400 L k² points. -/
theorem Conjectures.Goldbach.RoughShiftPricedSidon : (by
  classical
  exact ∀ (P : Finset ℕ) (k L : ℕ), 2 ≤ k → 3 ≤ L →
    min ((2 * L + 2) * k ^ 3) (400 * L * (max k (2 * L)) ^ 2) ≤ P.card →
    ∀ f : ℕ → ℕ → ℝ, (∀ a ∈ P, ∀ b ∈ P, 0 ≤ f a b) →
    ∃ A : Finset ℕ, A ⊆ P ∧ A.card = k ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a < b → c < d → b - a = d - c → a = c ∧ b = d) ∧
      (L : ℝ) * (P.card : ℝ) ^ 2 * (∑ a ∈ A, ∑ b ∈ A.erase a, f a b) ≤
        ((L : ℝ) + 1) * (k : ℝ) * ((k : ℝ) - 1) * (∑ a ∈ P, ∑ b ∈ P.erase a, f a b)) := by
  intro P k L hk hl hn f hf
  let g := fun x y => if y = x then (0:ℝ) else f x y
  have hd (x) : g x x = 0 := ite_eq_left rfl
  have hg : ∀ x ∈ P, ∀ y ∈ P, 0 ≤ g x y := by
    intro x hx y hy
    exact ite_nonneg le_rfl (hf x hx y hy)
  have hw (S : Finset ℕ) : weight g S = ∑ x ∈ S, ∑ y ∈ S.erase x, f x y := by
    rw [sum_no_loops g S hd]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ hy => ite_eq_right (mem_erase.mp hy).1

  have h : ∃ A : Finset ℕ, A ⊆ P ∧ A.card = k ∧ Sidon A ∧
      (L:ℝ)*(P.card:ℝ)^2*weight g A ≤
        ((k:ℝ)*(k-1:ℝ))*(((L:ℝ)+1)*weight g P) := by
    rcases min_le_iff.mp hn with h|h
    · exact price_cubic g P k L hk h hg hd
    · exact price_quadratic g P k L hk hl h hg hd
  obtain ⟨A,hA,ha,hs,hcost⟩ := h
  refine ⟨A,hA,ha,hs,?_⟩
  rw [hw,hw] at hcost
  linarith only [hcost]
