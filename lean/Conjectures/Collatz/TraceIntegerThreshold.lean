import Mathlib

/- The color transform and the sampling recurrence are suggested in the round 3
   trace guide. Here the support estimate comes directly from growth on each
   odd step and the exclusion of multiples of three. -/
namespace SparseTrace
open Finset Filter
noncomputable section

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
def V (n : ℕ) := Icc 3 (6 * n + 2)
def E (n : ℕ) := (V n).filter (fun x => T x ≤ 6 * n + 2)
def diff (n : ℕ) (g : Finset ℕ) :=
  (E n).filter (fun x => ¬ (x ∈ g ↔ T x ∈ g))
def H (n r : ℕ) := ((V n).powerset.filter (fun s => (diff n s).card = r)).card
def B (n r : ℕ) := 2 ^ n * Nat.choose (5 * n) r
def I (n : ℕ) := (E n).powerset.filter (fun s => s.image T = s)
def sg (s : Finset ℕ) (x : ℕ) : ℝ := if x ∈ s then -1 else 1
def phase (s : Finset ℕ) (x : ℕ) := sg s x * sg s (T x)
def chi (S R : Finset ℕ) := ∏ x ∈ S, sg R x
def K (U S : Finset ℕ) (r : ℕ) := ∑ R ∈ U.powersetCard r, chi R S

lemma cardV (n : ℕ) : (V n).card = 6*n := by rw [V, Nat.card_Icc]; omega

lemma cardE (n : ℕ) : (E n).card = 5*n := by
  have h : ((V n).filter (fun x => ¬T x ≤ 6*n+2)) =
      (range n).image (fun i => 4*n+3+2*i) := by
    ext x
    rw [mem_filter]
    simp only [V, mem_Icc, T, mem_image, mem_range]
    constructor
    · rintro ⟨h, ht⟩
      refine ⟨(x-(4*n+3))/2, ?_⟩
      split at ht <;> omega
    · rintro ⟨i, hi, rfl⟩
      split <;> omega
  have hc := card_filter_add_card_filter_not (s := V n) (fun x => T x ≤ 6*n+2)
  rw [h, card_image_of_injective _ (by intro i j e; dsimp at e; omega), card_range, cardV] at hc
  unfold E
  omega

lemma sg_sq (s : Finset ℕ) (x : ℕ) : sg s x * sg s x = 1 := by
  unfold sg
  split <;> norm_num

lemma chi_symm (S R : Finset ℕ) : chi S R = chi R S := by
  have h (a b : Finset ℕ) : chi a b = (-1 : ℝ) ^ (a ∩ b).card := by
    have he : a ∩ b = a.filter (fun x => x ∈ b) := by ext; simp
    rw [he, ← prod_const, prod_filter]
    rfl
  rw [h, h, inter_comm]

lemma orth (n : ℕ) (S : Finset ℕ) (hs : S ⊆ V n) :
    (∑ g ∈ (V n).powerset, ∏ x ∈ S, phase g x) =
    if S.image T = S then (2:ℝ) ^ (6*n) else 0 := by
  split
  next he =>
    have hinj : Set.InjOn T (↑S : Set ℕ) := card_image_iff.mp (by rw [he])
    have hg (g : Finset ℕ) : (∏ x ∈ S, phase g x) = 1 := by
      unfold phase
      rw [prod_mul_distrib, ← prod_image hinj, he, ← prod_mul_distrib]
      simp [sg_sq]
    simp [hg, card_powerset, cardV]
  next he =>
    obtain ⟨a, ha, hna⟩ := not_subset.mp (show ¬ S ⊆ S.image T from
      fun hh => he (eq_of_subset_of_card_le hh card_image_le).symm)
    have hv := hs ha
    let W := (V n).erase a
    have ht : V n = insert a W := (insert_erase hv).symm
    have hc (g : Finset ℕ) (hg : g ∈ W.powerset) :
        (∏ x ∈ S, phase (insert a g) x) = - ∏ x ∈ S, phase g x := by
      have hn : a ∉ g := fun h => (mem_erase.mp (mem_powerset.mp hg h)).1 rfl
      have hm (x : ℕ) (hx : x ∈ S) : T x ≠ a := fun eq => hna (mem_image.mpr ⟨x,hx,eq⟩)
      rw [← mul_prod_erase _ _ ha, ← mul_prod_erase S (phase g) ha]
      have hsame : (∏ x ∈ S.erase a, phase (insert a g) x) = ∏ x ∈ S.erase a, phase g x := by
        apply prod_congr rfl
        intro x hx
        obtain ⟨hne, hx⟩ := mem_erase.mp hx
        simp [phase, sg, hne, hm x hx]
      rw [hsame]
      have hf : phase (insert a g) a = - phase g a := by simp [phase, sg, hm a ha, hn]; split <;> norm_num
      rw [hf, neg_mul]
    rw [ht, sum_powerset_insert (show a ∉ W from notMem_erase _ _),
      sum_congr rfl hc, sum_neg_distrib, add_neg_cancel]

lemma expand (n : ℕ) (g R : Finset ℕ) (hr : R ⊆ E n) :
    (∑ S ∈ (E n).powerset, chi R S * ∏ x ∈ S, phase g x) =
     if diff n g = R then (2:ℝ) ^ (5*n) else 0 := by
  have hh (S : Finset ℕ) :
      chi R S * (∏ x ∈ S, phase g x) = ∏ x ∈ S, sg R x * phase g x := by
    rw [chi_symm, chi, prod_mul_distrib]
  rw [sum_congr rfl (fun S _ => hh S), ← prod_one_add]
  have he (x : ℕ) (hx : x ∈ E n) : phase g x = sg (diff n g) x := by
    by_cases h : x ∈ g <;> by_cases ht : T x ∈ g <;> norm_num [phase, sg, diff, hx, h, ht]
  split
  next eq =>
    calc
      _ = ∏ _x ∈ E n, (2:ℝ) := prod_congr rfl (fun x hx => by rw [he x hx, eq, sg_sq]; norm_num)
      _ = _ := by rw [prod_const, cardE]
  next neq =>
    obtain ⟨x,hx⟩ := not_forall.mp (fun h => neq (Finset.ext h))
    have hex : x ∈ E n := by
      by_contra hx'
      exact hx (iff_of_false (fun h => hx' (mem_filter.mp h).1) (fun h => hx' (hr h)))
    apply prod_eq_zero hex
    rw [he _ hex]
    unfold sg
    split_ifs <;> norm_num <;> tauto

lemma transform (n r : ℕ) : (H n r : ℝ) = 2^n * ∑ S ∈ I n, K (E n) S r := by
  have oneR (R : Finset ℕ) (hr : R ∈ (E n).powersetCard r) :
      (∑ g ∈ (V n).powerset, if diff n g = R then (2:ℝ)^(5*n) else 0) =
        (2:ℝ)^(6*n) * ∑ S ∈ I n, chi R S := by
    simp_rw [← expand n _ R (mem_powersetCard.mp hr).1]
    rw [sum_comm, I, sum_filter, mul_sum]
    apply sum_congr rfl
    intro S hs
    have hv : S ⊆ V n := (mem_powerset.mp hs).trans (filter_subset _ _)
    rw [← mul_sum, orth n S hv]
    split <;> ring
  have oneG (g : Finset ℕ) :
      (∑ R ∈ (E n).powersetCard r, if diff n g = R then (2:ℝ)^(5*n) else 0) =
        if (diff n g).card = r then (2:ℝ)^(5*n) else 0 := by
    simp only [sum_ite_eq, mem_powersetCard, and_iff_right (show diff n g ⊆ E n from filter_subset _ _)]
  have ht := sum_congr rfl oneR
  rw [sum_comm, sum_congr rfl (fun g _ => oneG g), ← sum_filter, sum_const, nsmul_eq_mul,
    ← mul_sum, sum_comm] at ht
  apply mul_right_cancel₀ (show (2:ℝ)^(5*n) ≠ 0 by positivity)
  calc
    _ = (2:ℝ)^(6*n) * ∑ S ∈ I n, K (E n) S r := ht
    _ = _ := by rw [show 6*n = n+5*n by omega, pow_add]; ring

lemma sparse {n : ℕ} (hn : 100 ≤ n) {S : Finset ℕ} (hs : S ∈ I n) :
    5*S.card ≤ 12*n := by
  obtain ⟨hsub, eq⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hsub
  have hv (x : ℕ) (hx : x ∈ S) : 3 ≤ x ∧ T x ≤ 6*n+2 :=
    ⟨(mem_Icc.mp (mem_filter.mp (sub hx)).1).1, (mem_filter.mp (sub hx)).2⟩
  have not3 (x : ℕ) (hx : x ∈ S) : x % 3 ≠ 0 := by
    intro he
    obtain ⟨y, hy, hmax⟩ := exists_max_image (S.filter fun z => z % 3 = 0)
      id ⟨x, mem_filter.mpr ⟨hx, he⟩⟩
    obtain ⟨hy, hy3⟩ := mem_filter.mp hy
    obtain ⟨u, hu, hu'⟩ := mem_image.mp (show y ∈ S.image T by rwa [eq])
    have := (hv y hy).1
    unfold T at hu'
    split at hu'
    · have hle : u ≤ y := hmax u (mem_filter.mpr ⟨hu, by omega⟩)
      omega
    · omega
  let W := S.filter (fun x => x % 2 = 1)
  have hw (x : ℕ) (hx : x ∈ W) : x ≤ 4*n+1 ∧ x % 2 = 1 ∧ x % 3 ≠ 0 := by
    obtain ⟨hx, h2⟩ := mem_filter.mp hx
    have h := (hv x hx).2
    simp [T, h2] at h
    exact ⟨by omega, h2, not3 _ hx⟩
  have hwc : W.card ≤ (4*n+1)/3+1 := by
    have hc : W.card ≤ (range ((4*n+1)/3+1)).card := by
      apply card_le_card_of_injOn (fun x => x/3)
      · intro x hx
        have h := hw x hx
        exact mem_range.mpr (by dsimp; omega)
      · intro x hx y hy eq'
        have := hw x hx
        have := hw y hy
        dsimp at eq'
        omega
    simpa using hc
  have hi : Set.InjOn T (↑S : Set ℕ) := card_image_iff.mp (by rw [eq])
  have hp : 0 < ∏ x ∈ S, x^4 := prod_pos fun x hx => pow_pos (by have := (hv x hx).1; omega) _
  have step (x : ℕ) (hx : x ∈ S) :
      2^4 * (T x)^4 ≤ (if x % 2 = 1 then 2^7 else 1) * x^4 := by
    rw [← mul_pow]
    have hlo := (hv x hx).1
    by_cases ho : x % 2 = 1
    · rw [ite_eq_left ho]
      have h0 : 3 * (2 * T x) ≤ 10 * x := by simp [T, ho]; omega
      have h1 := Nat.pow_le_pow_left h0 4
      rw [mul_pow 3, mul_pow 10] at h1
      norm_num at h1 ⊢
      omega
    · rw [ite_eq_right ho, one_mul]
      apply Nat.pow_le_pow_left
      unfold T
      split <;> omega
  have hprod := prod_le_prod step
  have hm : (∏ x ∈ S, (if x % 2 = 1 then 2^7 else 1 : ℕ)) = (2^7)^W.card := by
    rw [← prod_filter, prod_const]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, hm,
    ← prod_image (f := fun x => x^4) hi, eq, ← pow_mul, ← pow_mul] at hprod
  have hx := Nat.le_of_mul_le_mul_right hprod hp
  have he : 4*S.card ≤ 7*W.card := by
    by_contra! he
    exact not_lt.mpr hx (Nat.pow_lt_pow_right (by decide : 1 < 2) he)
  omega

lemma adjacent (U : Finset ℕ) (r : ℕ) (f : Finset ℕ → ℕ → ℝ) :
    (∑ R ∈ U.powersetCard r, ∑ x ∈ U \ R, f (insert x R) x) =
      ∑ W ∈ U.powersetCard (r+1), ∑ x ∈ W, f W x := by
  rw [sum_sigma', sum_sigma']
  apply sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun p => ⟨p.1.erase p.2, p.2⟩)
  · rintro ⟨R, x⟩ h
    obtain ⟨hr,hx⟩ := mem_sigma.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hr
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
    apply mem_sigma.mpr
    exact ⟨mem_powersetCard.mpr ⟨insert_subset hu hs, (card_insert_of_notMem hn).trans
      (by rw [hc])⟩, mem_insert_self _ _⟩
  · rintro ⟨W, x⟩ h
    obtain ⟨hw,hx⟩ := mem_sigma.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hw
    apply mem_sigma.mpr
    exact ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs, by
      dsimp; rw [card_erase_of_mem hx, hc, Nat.add_sub_cancel]⟩, mem_sdiff.mpr ⟨hs hx, notMem_erase _ _⟩⟩
  · rintro ⟨R,x⟩ h
    simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
  · rintro ⟨W,x⟩ h
    simp only [insert_erase (mem_sigma.mp h).2]
  · intros; rfl

def remTerm (U S : Finset ℕ) (r : ℕ) :=
  ∑ R ∈ U.powersetCard r, ∑ x ∈ R, sg S x * chi R S

lemma forward (U S : Finset ℕ) (r : ℕ) :
    ((r:ℝ)+1) * K U S (r+1) + remTerm U S r =
      (∑ x ∈ U, sg S x) * K U S r := by
  have h := adjacent U r (fun W _ => chi W S)
  have h' : (∑ W ∈ U.powersetCard (r+1), ∑ _x ∈ W, chi W S) =
      ((r:ℝ)+1) * K U S (r+1) := by
    rw [K, mul_sum]
    apply sum_congr rfl
    intro W hw
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hw).2]
    push_cast; rfl
  rw [h'] at h
  rw [← h, remTerm, ← sum_add_distrib, K, mul_sum]
  apply sum_congr rfl
  intro R hr
  rw [sum_mul, ← sum_sdiff (mem_powersetCard.mp hr).1 (f := fun x => sg S x * chi R S)]
  congr 1
  exact sum_congr rfl fun x hx => prod_insert (mem_sdiff.mp hx).2

lemma backward {U S : Finset ℕ} {r : ℕ} (hr : r ≤ U.card) :
    remTerm U S (r+1) = ((U.card : ℝ) - r) * K U S r := by
  rw [remTerm, ← adjacent, K, mul_sum]
  apply sum_congr rfl
  intro R hR
  have hc : (U \ R).card = U.card-r := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hR).1, (mem_powersetCard.mp hR).2]
  calc
    _ = ∑ _x ∈ U \ R, chi R S := by
        apply sum_congr rfl
        intro x hx
        rw [chi, prod_insert (mem_sdiff.mp hx).2, ← mul_assoc, sg_sq, one_mul]
        rfl
    _ = _ := by rw [sum_const, nsmul_eq_mul, hc, Nat.cast_sub hr]

lemma sgSum {S U : Finset ℕ} (hs : S ⊆ U) :
    (∑ x ∈ U, sg S x) = (U.card:ℝ) - 2*S.card := by
  have he : (∑ x ∈ U, if x ∈ S then (1:ℝ) else 0) = S.card := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const, nsmul_eq_mul, mul_one]
  calc
    _ = ∑ x ∈ U, ((1:ℝ) - 2*(if x ∈ S then 1 else 0)) := by
      apply sum_congr rfl
      intro x _
      unfold sg
      split <;> norm_num
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, he, sum_const, nsmul_eq_mul, mul_one]

lemma realChoose {r N : ℕ} (hr : r ≤ N) :
    ((r:ℝ)+1) * (N.choose (r+1) : ℝ) = ((N:ℝ)-r)*(N.choose r : ℝ) := by
  rw [mul_comm, mul_comm ((N:ℝ)-r), ← Nat.cast_sub hr]
  exact_mod_cast Nat.choose_succ_right_eq N r

lemma algebra (N d r q : ℝ) (hq : 1/100 ≤ q) (hu : q ≤ 1)
    (hr : 0 ≤ r) (hd : 2*d ≤ (1-q)*(N-101*r)) :
    r ≤ q * ((N-2*d)-q*(N-r)) := by
  have h0 : 0 ≤ q := by linarith
  have h1 : 0 ≤ (1-q) * (100*q-1) * r :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hr
  linarith only [mul_le_mul_of_nonneg_left hd h0, h1]

lemma sampled {U S : Finset ℕ} (hs : S ⊆ U) {q : ℝ} (hq : 1/100 ≤ q) (hu : q ≤ 1)
    (r : ℕ) (hr : r ≤ U.card)
    (hd : 2*(S.card:ℝ) ≤ (1-q)*((U.card:ℝ)-101*r)) :
    q^r * (U.card.choose r : ℝ) ≤ K U S r ∧ q * remTerm U S r ≤ r * K U S r := by
  have hp : 0 < q := by linarith
  induction r with
  | zero => simp [K, chi, remTerm]
  | succ r ih =>
    push_cast at hd
    have hr' : r ≤ U.card := by omega
    have hd' : 2*(S.card:ℝ) ≤ (1-q)*((U.card:ℝ)-101*r) := by nlinarith
    obtain ⟨hk,hrem⟩ := ih hr' hd'
    have hk0 : 0 ≤ K U S r := le_trans (by positivity) hk
    have hf := forward U S r
    rw [sgSum hs] at hf
    have hl : q * ((U.card : ℝ)-r) * K U S r ≤ ((r:ℝ)+1) * K U S (r+1) := by
      have he := algebra U.card S.card r q hq hu (by positivity) hd'
      have hz := hrem.trans (mul_le_mul_of_nonneg_right he hk0)
      apply le_of_mul_le_mul_left _ hp
      linarith only [hz, congrArg (fun z : ℝ => q*z) hf]
    constructor
    · have hpos : (0:ℝ) ≤ (U.card:ℝ)-r := sub_nonneg.mpr (by exact_mod_cast hr')
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < r+1 by positivity)
      calc
        _ = q * ((U.card:ℝ)-r) * (q^r * (U.card.choose r:ℝ)) := by
          rw [pow_succ, mul_left_comm, realChoose hr']
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hk (mul_nonneg hp.le hpos)).trans hl
    · rw [backward hr', Nat.cast_succ, ← mul_assoc]
      exact hl

lemma unitUpper (U S : Finset ℕ) (r : ℕ) :
    K U S r ≤ (U.card.choose r : ℝ) := by
  calc
    _ ≤ ∑ _R ∈ U.powersetCard r, (1:ℝ) := by
      apply sum_le_sum
      intro R _
      have h : chi R S * chi R S = 1 := by
        rw [chi, ← prod_mul_distrib]
        simp [sg_sq]
      nlinarith
    _ = _ := by simp [card_powersetCard]

lemma nonneg {n r : ℕ} (hn : 100 ≤ n) (hr : 1000*r ≤ n) {S : Finset ℕ} (hs : S ∈ I n) :
    0 ≤ K (E n) S r := by
  have hS := sparse hn hs
  have hsub := mem_powerset.mp (mem_filter.mp hs).1
  have hr' : r ≤ (E n).card := by rw [cardE]; omega
  have hd : 2*(S.card:ℝ) ≤ (1-1/100)*(((E n).card:ℝ)-101*r) := by
    rw [cardE]
    push_cast
    have hx : (5:ℝ)*S.card ≤ 12*n := by exact_mod_cast hS
    have hy : (1000:ℝ)*r ≤ n := by exact_mod_cast hr
    linarith
  exact le_trans (by positivity) (sampled hsub (q := 1/100) le_rfl (by norm_num) r hr' hd).1

lemma upper (n r C : ℕ) (hc : (I n).card ≤ C) : H n r ≤ C * B n r := by
  have h : (H n r : ℝ) ≤ C * ((2:ℝ)^n * ((5*n).choose r : ℝ)) := by
    rw [transform, mul_left_comm (C:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ _S ∈ I n, ((5*n).choose r : ℝ) := by
        apply sum_le_sum
        intro S _
        simpa only [cardE] using unitUpper (E n) S r
      _ = ((I n).card:ℝ) * ((5*n).choose r : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  unfold B
  exact_mod_cast h

lemma persist {j n : ℕ} (hj : j ≤ n) : I j ⊆ I n := by
  intro S hs
  obtain ⟨h,e⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, e⟩
  intro x hx
  have hx' := mem_powerset.mp h hx
  simp only [E, V, mem_filter, mem_Icc] at hx' ⊢
  omega

lemma fixed {j n r : ℕ} (hn : 100 ≤ n) (hj : 10*j ≤ n) (hr : 1000*r ≤ n)
    {S : Finset ℕ} (hs : S ∈ I j) :
    (1-5*(j:ℝ)*((r:ℝ)/n)) * ((5*n).choose r : ℝ) ≤ K (E n) S r := by
  have hr' : r ≤ (E n).card := by rw [cardE]; omega
  have hJ : (10:ℝ)*j ≤ n := by exact_mod_cast hj
  have hR : (1000:ℝ)*r ≤ n := by exact_mod_cast hr
  have hN : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let d : ℝ := 5*j/n
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hdu : d ≤ 1/2 := (div_le_iff₀ hN).mpr (by linarith)
  have hd : d * n = 5*j := div_mul_cancel₀ _ hN.ne'
  have hsc : (S.card:ℝ) ≤ 5*j := by
    have hh := card_le_card (mem_powerset.mp (mem_filter.mp hs).1)
    rw [cardE] at hh
    exact_mod_cast hh
  have hsub := mem_powerset.mp (mem_filter.mp (persist (show j ≤ n by omega) hs)).1
  have hb : 2*(S.card:ℝ) ≤ (1-(1-d))*(((E n).card:ℝ)-101*r) := by
    rw [cardE, sub_sub_cancel]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hR hd0]
  have ht := (sampled hsub (q := 1-d) (by linarith) (by linarith) r hr' hb).1
  rw [cardE] at ht
  apply le_trans _ ht
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hw := one_add_mul_le_pow (show -2 ≤ -d by linarith) r
  rw [← sub_eq_add_neg] at hw
  convert hw using 1
  dsimp [d]
  ring

lemma threshold (j C n r : ℕ) (hn : 100 ≤ n) (hj : 10*j ≤ n) (hr : 1000*r ≤ n)
    (h : (C:ℝ) < ((I j).card:ℝ) * (1-5*(j:ℝ)*((r:ℝ)/n))) : C * B n r < H n r := by
  have hp : (0:ℝ) < ((5*n).choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (show r ≤ 5*n by omega)
  have h' : (C:ℝ) * ((2:ℝ)^n * ((5*n).choose r : ℝ)) < (H n r:ℝ) := by
    rw [transform, mul_left_comm (C:ℝ)]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    calc
      _ < ((I j).card:ℝ) * (1-5*(j:ℝ)*((r:ℝ)/n)) * ((5*n).choose r : ℝ) :=
        mul_lt_mul_of_pos_right h hp
      _ = ∑ _S ∈ I j, (1-5*(j:ℝ)*((r:ℝ)/n)) * ((5*n).choose r : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ S ∈ I j, K (E n) S r := sum_le_sum fun _ hs => fixed hn hj hr hs
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (persist (by omega)) (fun _ hs _ => nonneg hn hr hs)
  unfold B
  exact_mod_cast h'

theorem conclusion (u : ℕ → ℕ) (hu : Tendsto (fun n : ℕ => (u n:ℝ)/n) atTop (nhds 0))
    (C : ℕ) : (∀ j, (I j).card ≤ C) ↔ (∀ L, ∃ n, L ≤ n ∧ H n (u n) ≤ C*B n (u n)) := by
  constructor
  · intro hc L
    exact ⟨L, le_rfl, upper L _ C (hc L)⟩
  intro ht j
  by_contra! hc
  have hc' : (C:ℝ) < (I j).card := by exact_mod_cast hc
  have hl : Tendsto (fun n : ℕ => ((I j).card:ℝ) * (1-5*(j:ℝ)*((u n:ℝ)/n))) atTop
      (nhds ((I j).card:ℝ)) := by
    simpa using (tendsto_const_nhds (x := ((I j).card:ℝ))).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := 5*(j:ℝ))).mul hu))
  have hev : ∀ᶠ n in atTop, C*B n (u n) < H n (u n) := by
    filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop (10*j),
      hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000)),
      hl.eventually (lt_mem_nhds hc')] with n hn hj hr h
    apply threshold j C n (u n) hn hj _ h
    have hpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have he := (div_lt_iff₀ hpos).mp (show (u n:ℝ) / n < 1/1000 from hr)
    exact_mod_cast (show (1000:ℝ) * (u n:ℝ) ≤ n by linarith)
  obtain ⟨L,hL⟩ := eventually_atTop.1 hev
  obtain ⟨n,hn,h⟩ := ht L
  exact not_lt.mpr h (hL n hn)

end
end SparseTrace

theorem Conjectures.Collatz.TraceIntegerThreshold : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let h : ℕ → Finset ℕ → ℕ := fun n s => ((E n).filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))).card; let H : ℕ → ℕ → ℕ := fun n r => ((V n).powerset.filter (fun s => h n s = r)).card; let B : ℕ → ℕ → ℕ := fun n r => 2 ^ n * Nat.choose (5 * n) r; let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); ∀ u : ℕ → ℕ, Filter.Tendsto (fun n : ℕ => (u n : ℝ) / (n : ℝ)) Filter.atTop (nhds (0 : ℝ)) → ∀ C : ℕ, ((∀ j : ℕ, (I j).card ≤ C) ↔ (∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ H n (u n) ≤ C * B n (u n))))) := by
  exact SparseTrace.conclusion
