import Mathlib

/- Sign orthogonality and recurrence adapted from my TraceIntegerThreshold.
   The two-class sparsity proof and ratio comparison follow the round 3 trace guide.
   We use an explicit word length and entirely integral cardinality bounds. -/
namespace ShellCt
open Finset Function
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

lemma countSplit {S U : Finset ℕ} (hs : S ⊆ U) (r j : ℕ) (hj : j ≤ r) :
    ((U.powersetCard r).filter (fun R => (R ∩ S).card = j)).card =
      S.card.choose j * (U.card-S.card).choose (r-j) := by
  rw [← card_sdiff_of_subset hs, ← card_powersetCard, ← card_powersetCard, ← card_product]
  have rect (A B : Finset ℕ) (h : (A,B) ∈ S.powersetCard j ×ˢ (U \ S).powersetCard (r-j)) :
      (A ∪ B) ∩ S = A ∧ (A ∪ B) \ S = B := by
    obtain ⟨h1,h2⟩ := mem_product.mp h
    have hA := (mem_powersetCard.mp h1).1
    have hB := (mem_powersetCard.mp h2).1
    constructor <;> ext x <;> simp only [mem_inter, mem_union, mem_sdiff] <;>
      have hh : x ∈ B → x ∉ S := fun hx => (mem_sdiff.mp (hB hx)).2 <;>
      have ha : x ∈ A → x ∈ S := fun hx => hA hx <;> tauto
  apply card_bij' (fun R _ => (R ∩ S,R \ S)) (fun p _ => p.1 ∪ p.2)
  · intro R h
    obtain ⟨hR,hj'⟩ := mem_filter.mp h
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hR
    have := card_inter_add_card_sdiff R S
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hj'⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left _ hsub, by dsimp; omega⟩⟩
  · rintro ⟨A,B⟩ h
    have hr := (rect A B h).1
    obtain ⟨h1,h2⟩ := mem_product.mp h
    obtain ⟨ha,hac⟩ := mem_powersetCard.mp h1
    obtain ⟨hb,hbc⟩ := mem_powersetCard.mp h2
    have hd : Disjoint A B := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hb hy)).2 (ha hx)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (ha.trans hs) (hb.trans sdiff_subset),
      by rw [card_union_of_disjoint hd,hac,hbc]; omega⟩, by rw [hr,hac]⟩
  · intro R _
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · rintro ⟨A,B⟩ h
    exact Prod.ext (rect A B h).1 (rect A B h).2

lemma explicitK {U S : Finset ℕ} (hs : S ⊆ U) (r : ℕ) :
    K U S r = ∑ j ∈ range (r+1), (-1:ℝ)^j * (S.card.choose j:ℝ) *
      ((U.card-S.card).choose (r-j):ℝ) := by
  have hmem (R : Finset ℕ) (h : R ∈ U.powersetCard r) : (R ∩ S).card ∈ range (r+1) := by
    have hr := (mem_powersetCard.mp h).2
    have hh : (R ∩ S).card ≤ R.card := card_le_card inter_subset_left
    exact mem_range.mpr (by omega)
  rw [K, ← sum_fiberwise_of_maps_to hmem]
  apply sum_congr rfl
  intro j hj
  have eq (R : Finset ℕ) (h : R ∈ (U.powersetCard r).filter (fun R => (R ∩ S).card = j)) :
      chi R S = (-1:ℝ)^j := by
    rw [← (mem_filter.mp h).2, ← prod_const,
      show R ∩ S = R.filter (fun x => x ∈ S) by ext; simp, prod_filter]
    rfl
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, countSplit hs r j (by have := mem_range.mp hj; omega)]
  push_cast
  ring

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

lemma algebra (N d r q : ℝ) (hq : 1/4 ≤ q) (hu : q ≤ 1)
    (hr : 0 ≤ r) (hd : 2*d ≤ (1-q)*(N-5*r)) :
    r ≤ q * ((N-2*d)-q*(N-r)) := by
  have h0 : 0 ≤ q := by linarith
  have h1 : 0 ≤ (1-q) * (4*q-1) * r :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hr
  linarith only [mul_le_mul_of_nonneg_left hd h0, h1]

lemma sampled {U S : Finset ℕ} (hs : S ⊆ U) {q : ℝ} (hq : 1/4 ≤ q) (hu : q ≤ 1)
    (r : ℕ) (hr : r ≤ U.card)
    (hd : 2*(S.card:ℝ) ≤ (1-q)*((U.card:ℝ)-5*r)) :
    q^r * (U.card.choose r : ℝ) ≤ K U S r ∧ q * remTerm U S r ≤ r * K U S r := by
  have hp : 0 < q := by linarith
  induction r with
  | zero => simp [K, chi, remTerm]
  | succ r ih =>
    push_cast at hd
    have hr' : r ≤ U.card := by omega
    have hd' : 2*(S.card:ℝ) ≤ (1-q)*((U.card:ℝ)-5*r) := by nlinarith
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


def countOdd : ℕ → ℕ → ℕ
  | 0,_ => 0
  | t+1,x => countOdd t x + T^[t] x % 2

lemma countLe (t x : ℕ) : countOdd t x ≤ t := by
  induction t with
  | zero => simp [countOdd]
  | succ t ih => rw [countOdd]; omega

lemma affine (t x : ℕ) : 2^t * T^[t] x ≤ 3^(countOdd t x)*x + 6^t := by
  induction t with
  | zero => simp [countOdd]
  | succ t ih =>
    rw [countOdd, iterate_succ_apply', pow_succ, pow_succ 6, mul_assoc]
    have h2 := Nat.pow_le_pow_left (show 2 ≤ 6 by decide) t
    rcases Nat.mod_two_eq_zero_or_one (T^[t] x) with h|h
    · rw [h,add_zero]
      have eq : 2 * T (T^[t] x) = T^[t] x := by rw [T, ite_eq_left h]; omega
      rw [eq]
      omega
    · rw [h, pow_succ 3]
      have eq : 2 * T (T^[t] x) = 3*T^[t] x+1 := by rw [T, ite_eq_right (by omega)]; omega
      rw [eq]
      nlinarith only [ih,h2,Nat.zero_le (6^t)]

lemma shift (t x q : ℕ) :
    countOdd t (x+2^t*q) = countOdd t x ∧
      T^[t] (x+2^t*q) = T^[t] x + 3^(countOdd t x)*q := by
  induction t generalizing q with
  | zero => simp [countOdd]
  | succ t ih =>
    rw [pow_succ 2, mul_assoc, countOdd, countOdd,
      iterate_succ_apply', iterate_succ_apply', (ih (2*q)).1, (ih (2*q)).2,
      show 3^countOdd t x * (2*q) = 2*(3^countOdd t x*q) by ring]
    have hmod : (T^[t] x + 2*(3^countOdd t x*q)) % 2 = T^[t] x % 2 := by omega
    rw [hmod]
    refine ⟨rfl,?_⟩
    rcases Nat.mod_two_eq_zero_or_one (T^[t] x) with h|h
    · rw [h,add_zero,T,T]
      split_ifs <;> omega
    · rw [h, pow_succ 3, show 3^countOdd t x * 3 * q = 3 * (3^countOdd t x*q) by ring,T,T]
      split_ifs <;> omega

def mass (t x : ℕ) := 3^countOdd t x * 2^(t-countOdd t x)

lemma massStep (t x : ℕ) :
    mass (t+1) x = mass t x * (2 + T^[t] x % 2) := by
  have ht := countLe t x
  unfold mass
  rw [countOdd]
  rcases Nat.mod_two_eq_zero_or_one (T^[t] x) with h|h
  · rw [h,add_zero,add_zero,show t+1-countOdd t x=t-countOdd t x+1 by omega,pow_succ 2]
    ring
  · rw [h,pow_succ 3,show t+1-(countOdd t x+1)=t-countOdd t x by omega]
    ring

lemma massPair (t x : ℕ) : mass (t+1) x + mass (t+1) (2^t+x) = 5*mass t x := by
  have he := shift t x 1
  rw [mul_one,mul_one,add_comm x] at he
  have h1 : mass t (2^t+x) = mass t x := by rw [mass,mass,he.1]
  have ho : 3^countOdd t x % 2 = 1 :=
    Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow)
  rw [massStep,massStep,h1,he.2,← mul_add]
  rw [show 2+T^[t] x % 2 + (2+(T^[t] x+3^countOdd t x) % 2) = 5 by omega, mul_comm]

lemma massTotal (t : ℕ) : (∑ x ∈ range (2^t), mass t x) = 5^t := by
  induction t with
  | zero => simp [mass,countOdd]
  | succ t ih =>
    rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib,
      sum_congr rfl (fun x _ => massPair t x), ← mul_sum, ih, pow_succ']

lemma massBlocks (t p : ℕ) : (∑ x ∈ range (2^t*p), mass t x) = 5^t*p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ, Nat.mul_succ, sum_range_add, ih, ← massTotal t]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [add_comm, mass, mass, (shift t x p).1]

lemma heavy (x : ℕ) (h : 150 ≤ countOdd 250 x) :
    3^150*2^100 ≤ mass 250 x := by
  have hu := countLe 250 x
  let j := countOdd 250 x - 150
  have eq : countOdd 250 x = 150+j := by dsimp [j]; omega
  have he : 100 = j + (250-countOdd 250 x) := by omega
  unfold mass
  calc
    _ = 3^150 * (2^j * 2^(250-countOdd 250 x)) := by rw [← pow_add, ← he]
    _ ≤ 3^150 * (3^j * 2^(250-countOdd 250 x)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by rw [← mul_assoc, ← pow_add, ← eq]

lemma smallAux (C A n x D y : ℕ) (hc : 200*C ≤ A) (ha : 0 < A)
    (hn : 100*D ≤ n) (hd : 0 < D) (hx : x ≤ 6*n+2) (h : A*y ≤ C*x + D) :
    y < n/12 := by
  have h1 := Nat.mul_le_mul hc (show x ≤ 7*n by omega)
  have h2 := Nat.mul_le_mul (show 1 ≤ A from ha) hn
  have h3 := Nat.mul_le_mul_left A (show 100 ≤ n by omega)
  have hy : 12*(y+1) ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ ha
    linarith only [h, h1, h2, h3, Nat.zero_le (A*n)]
  omega

lemma bigAux (A B D n p z : ℕ) (ha : 0 < A) (hd : 0 < D)
    (hab : 96*B ≤ A*D) (hp : A*p ≤ 8*n) (hz : z*D ≤ B*p) :
    12*z ≤ n := by
  apply Nat.le_of_mul_le_mul_left _ hd
  apply Nat.le_of_mul_le_mul_left _ ha
  linarith only [Nat.mul_le_mul_left A hz,
    Nat.mul_le_mul_left B hp, Nat.mul_le_mul_right n hab]

lemma light {n x : ℕ} (hn : 100*6^250 ≤ n) (hx : x ≤ 6*n+2)
    (h : countOdd 250 x < 150) : T^[250] x < n/12 := by
  have hi := affine 250 x
  have hp := Nat.pow_le_pow_right (show 0 < 3 by decide) h.le
  have hh := hi.trans (Nat.add_le_add_right (Nat.mul_le_mul_right x hp) _)
  exact smallAux (3^150) (2^250) n x (6^250) (T^[250] x) (by norm_num) (by positivity) hn (by positivity) hx hh

lemma support {n : ℕ} (hn : 100*6^250 ≤ n) {S : Finset ℕ} (hs : S ∈ I n) :
    24*S.card ≤ (E n).card := by
  obtain ⟨hs,he⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp hs
  have hv (x : ℕ) (hx : x ∈ S) : x ≤ 6*n+2 := (mem_Icc.mp (mem_filter.mp (hsub hx)).1).2
  have hi : Set.InjOn T (↑S : Set ℕ) := card_image_iff.mp (by rw [he])
  have hf : Set.MapsTo T (↑S : Set ℕ) (↑S : Set ℕ) := by
    intro x hx
    change T x ∈ S
    rw [← he]
    exact mem_image_of_mem T hx
  let L := S.filter (fun x => countOdd 250 x < 150)
  let H' := S.filter (fun x => ¬countOdd 250 x < 150)
  have hl : L.card ≤ n/12 := by
    have h : L.card ≤ (range (n/12)).card := by
      apply card_le_card_of_injOn T^[250]
      · intro x hx
        obtain ⟨hx,hk⟩ := mem_filter.mp hx
        exact mem_range.mpr (light hn (hv _ hx) hk)
      · exact (hi.iterate hf 250).mono (show ↑L ⊆ (↑S : Set ℕ) from fun _ hx => (mem_filter.mp hx).1)
    simpa using h
  let p := (6*n+2)/2^250 + 1
  have h1 : 6*n+2 < 2^250*p := Nat.lt_mul_div_succ _ (by positivity)
  have h2 : 2^250*p ≤ 8*n := by
    have h := Nat.div_mul_le_self (6*n+2) (2^250)
    unfold p
    rw [Nat.mul_succ, mul_comm (2^250)]
    have hl : 100*2^250 ≤ n :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)) hn
    have hpos : 0 < (2:ℕ)^250 := by positivity
    exact le_trans (Nat.add_le_add_right h _) (by omega)
  have hhsub : H' ⊆ range (2^250*p) := by
    intro x hx
    exact mem_range.mpr (lt_of_le_of_lt (hv _ (mem_filter.mp hx).1) h1)
  have hh : H'.card * (3^150*2^100) ≤ 5^250*p := by
    calc
      _ = ∑ _x ∈ H', 3^150*2^100 := by simp
      _ ≤ ∑ x ∈ H', mass 250 x := sum_le_sum fun x hx =>
        heavy x (le_of_not_gt (mem_filter.mp hx).2)
      _ ≤ ∑ x ∈ range (2^250*p), mass 250 x := sum_le_sum_of_subset hhsub
      _ = _ := massBlocks _ _
  have hh' : 12*H'.card ≤ n := by
    exact bigAux (2^250) (5^250) (3^150*2^100) n p H'.card (by positivity) (by positivity) (by norm_num) h2 hh
  have hc : L.card + H'.card = S.card := card_filter_add_card_filter_not _
  rw [cardE]
  omega

lemma sampleCeil {U R : Finset ℕ} (hs : R ⊆ U) (c : ℝ) (hc : 0 ≤ c) (h1 : c ≤ 1)
    (he : (U.card:ℝ) - 2 * R.card = c * U.card)
    (d : ℕ) (hd : d ≤ U.card) (hp : ∀ j ≤ d, 0 ≤ K U R j) :
    K U R d ≤ c^d * (U.card.choose d : ℝ) ∧ d * K U R d ≤ remTerm U R d := by
  induction d with
  | zero => simp [K, chi, remTerm]
  | succ d ih =>
    have hd' : d ≤ U.card := by omega
    have hp0 := hp d (by omega)
    have hp1 : (0:ℝ) ≤ (U.card:ℝ) - d := sub_nonneg.mpr (by exact_mod_cast hd')
    obtain ⟨hk,hrem⟩ := ih hd' (fun j hj => hp j (by omega))
    have hf := forward U R d
    rw [sgSum hs, he] at hf
    have hl : ((d:ℝ)+1)*K U R (d+1) ≤ c * ((U.card:ℝ)-d) * K U R d := by
      have hh := mul_le_mul_of_nonneg_right h1
        (show 0 ≤ (d:ℝ) * K U R d from mul_nonneg (by positivity) hp0)
      linarith only [hf,hrem,hh]
    constructor
    · apply le_of_mul_le_mul_left _ (show (0:ℝ) < d+1 by positivity)
      calc
        _ ≤ _ := hl
        _ ≤ c * ((U.card:ℝ)-d) * (c^d * (U.card.choose d:ℝ)) :=
          mul_le_mul_of_nonneg_left hk (mul_nonneg hc hp1)
        _ = _ := by rw [pow_succ, mul_left_comm ((d:ℝ)+1),realChoose hd']; ring
    · rw [backward hd',Nat.cast_succ]
      exact hl.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp1 h1) hp0)

lemma swap {U R S : Finset ℕ} (hr : R ⊆ U) (hs : S ⊆ U) :
    (U.card.choose S.card : ℝ) * K U S R.card = (U.card.choose R.card : ℝ) * K U R S.card := by
  have e (A : Finset ℕ) (ha : A ⊆ U) (j : ℕ) :
      (U.card.choose A.card:ℝ) * K U A j =
      ∑ X ∈ U.powersetCard A.card, ∑ Y ∈ U.powersetCard j, chi Y X := by
    rw [← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro X hx
    obtain ⟨hsub,he⟩ := mem_powersetCard.mp hx
    change K U A j = K U X j
    rw [explicitK ha, explicitK hsub,he]
  rw [e S hs, e R hr, sum_comm]
  exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ => chi_symm X Y

lemma estimate {U S : Finset ℕ} (hs : S ⊆ U) (hd : 24*S.card ≤ U.card)
    (hU : 0 < U.card) (r : ℕ) (hr : 4*r ≤ U.card)
    (p : ℝ) (ep : p = (r:ℝ)/U.card) :
    (1-3*p)^S.card * (U.card.choose r:ℝ) ≤ K U S r ∧
      K U S r ≤ (1-2*p)^S.card * (U.card.choose r:ℝ) := by
  obtain ⟨R,hR,hc⟩ := exists_subset_card_eq (show r ≤ U.card by omega)
  subst r
  have h0 : (0:ℝ) < U.card := by exact_mod_cast hU
  have hp : 0 ≤ p := by rw [ep]; positivity
  have hp' : p ≤ 1/4 := by
    have h : (4:ℝ)*R.card ≤ U.card := by exact_mod_cast hr
    rw [ep, div_le_iff₀ h0]
    linarith
  have hpU : p*U.card = R.card := by rw [ep, div_mul_cancel₀ _ h0.ne']
  have hmin (j : ℕ) (hj : j ≤ S.card) :
      (1-3*p)^j * (U.card.choose j : ℝ) ≤ K U R j := by
    have hj' : (24:ℝ)*j ≤ U.card := by exact_mod_cast (show 24*j ≤ U.card by omega)
    have hh : 2*(R.card:ℝ) ≤ (1-(1-3*p))*((U.card:ℝ)-5*j) := by
      nlinarith [mul_le_mul_of_nonneg_left hj' hp]
    exact (sampled hR (q := 1-3*p) (by linarith) (by linarith) j (by omega) hh).1
  have hpos (j : ℕ) (hj : j ≤ S.card) : 0 ≤ K U R j :=
    le_trans (mul_nonneg (pow_nonneg (by linarith) _) (by positivity)) (hmin j hj)
  have hmax := (sampleCeil hR (1-2*p) (by linarith) (by linarith)
    (by linarith) S.card (card_le_card hs) hpos).1
  have hchoose : (0:ℝ) < U.card.choose S.card := by
    exact_mod_cast Nat.choose_pos (card_le_card hs)
  have hn : (0:ℝ) ≤ U.card.choose R.card := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hchoose
    rw [swap hR hs]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hmin S.card le_rfl) hn)
    exact le_of_eq (by ring)
  · apply le_of_mul_le_mul_left _ hchoose
    rw [swap hR hs]
    apply le_trans (mul_le_mul_of_nonneg_left hmax hn)
    exact le_of_eq (by ring)

def Z (n : ℕ) (z : ℝ) := ∑ S ∈ I n, z^S.card
def prob (n r : ℕ) : ℝ := r / (5*(n:ℝ))

theorem main : ∃ N : ℕ, 0 < N ∧ ∀ n r : ℕ, N ≤ n → 4*r ≤ 5*n →
    Z n (1-3*prob n r) ≤ (H n r:ℝ) / (B n r:ℝ) ∧
      (H n r:ℝ) / (B n r:ℝ) ≤ Z n (1-2*prob n r) := by
  refine ⟨100*6^250, by positivity, ?_⟩
  intro n r hn hr
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hb : (0:ℝ) < B n r := by
    exact_mod_cast (show 0 < B n r from Nat.mul_pos (by positivity) (Nat.choose_pos (by omega)))
  have ht (S : Finset ℕ) (hs : S ∈ I n) :
      (1-3*prob n r)^S.card * ((5*n).choose r:ℝ) ≤ K (E n) S r ∧
        K (E n) S r ≤ (1-2*prob n r)^S.card * ((5*n).choose r:ℝ) := by
    have he := estimate (mem_powerset.mp (mem_filter.mp hs).1) (support hn hs)
      (by rw [cardE]; omega) r (by rw [cardE]; exact hr) (prob n r) (by simp [cardE,prob])
    rwa [cardE] at he
  rw [le_div_iff₀ hb, div_le_iff₀ hb, transform, B, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · rw [Z, mul_left_comm, sum_mul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum (fun S hs => (ht S hs).1)) (by positivity)
  · rw [Z, mul_left_comm (∑ S ∈ I n, (1-2*prob n r)^S.card), sum_mul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum (fun S hs => (ht S hs).2)) (by positivity)

end
end ShellCt

theorem Conjectures.Collatz.TraceShellSqueeze : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let h : ℕ → Finset ℕ → ℕ := fun n s => ((E n).filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))).card; let H : ℕ → ℕ → ℕ := fun n r => ((V n).powerset.filter (fun s => h n s = r)).card; let B : ℕ → ℕ → ℕ := fun n r => 2 ^ n * Nat.choose (5 * n) r; let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); let Z : ℕ → ℝ → ℝ := fun n z => ∑ s ∈ I n, z ^ s.card; let p : ℕ → ℕ → ℝ := fun n r => (r : ℝ) / (5 * (n : ℝ)); ∃ N : ℕ, 0 < N ∧ ∀ n r : ℕ, N ≤ n → 4 * r ≤ 5 * n → Z n (1 - 3 * p n r) ≤ (H n r : ℝ) / (B n r : ℝ) ∧ (H n r : ℝ) / (B n r : ℝ) ≤ Z n (1 - 2 * p n r))) := by
  exact ShellCt.main
