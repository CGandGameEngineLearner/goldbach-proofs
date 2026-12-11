import Mathlib

namespace BinomialWindow

open Finset

/-- The least positive multiplier which clears the denominator of c/d. -/
def shortage (d c : ℕ) := d / d.gcd c

private theorem shortage_pos {d c : ℕ} (hd : 0 < d) : 0 < shortage d c :=
  Nat.div_pos (Nat.gcd_le_left c hd) (Nat.gcd_pos_of_pos_left c hd)

private theorem shortage_v {d c : ℕ} (hd : 0 < d) (hc : 0 < c) (p : ℕ) :
    (shortage d c).factorization p = d.factorization p - c.factorization p := by
  rw [shortage, Nat.factorization_div (Nat.gcd_dvd_left d c), Nat.factorization_gcd hd.ne' hc.ne',
    Finsupp.tsub_apply, Finsupp.inf_apply]
  omega

/-- If aB=qC, adjoining q to the requested divisor a costs at most gcd(a²,q). -/
theorem shortage_comparison {a q b c : ℕ}
    (ha : 0 < a) (hq : 0 < q) (hb : 0 < b) (hc : 0 < c)
    (hid : a * b = q * c) :
    shortage a b ∣ shortage (a * q) b ∧
    shortage (a * q) b ∣ shortage a b * (a ^ 2).gcd q := by
  have haq := mul_pos ha hq
  constructor
  · apply (Nat.factorization_le_iff_dvd (shortage_pos ha).ne' (shortage_pos haq).ne').mp
    intro p
    rw [shortage_v ha hb, shortage_v haq hb, Nat.factorization_mul ha.ne' hq.ne', Finsupp.add_apply]
    omega
  · have hg := Nat.gcd_pos_of_pos_left q (pow_pos ha 2)
    apply (Nat.factorization_le_iff_dvd (shortage_pos haq).ne' (mul_pos (shortage_pos ha) hg).ne').mp
    intro p
    have he := congrArg (fun x : ℕ => x.factorization p) hid
    simp only [Nat.factorization_mul ha.ne' hb.ne', Nat.factorization_mul hq.ne' hc.ne', Finsupp.add_apply] at he
    rw [Nat.factorization_mul (shortage_pos ha).ne' hg.ne', Finsupp.add_apply, shortage_v ha hb,
      shortage_v haq hb, Nat.factorization_mul ha.ne' hq.ne', Finsupp.add_apply,
      Nat.factorization_gcd (pow_pos ha 2).ne' hq.ne', Finsupp.inf_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    omega

def block (n k : ℕ) : ℕ := ∏ i ∈ range k, (n + i + 1)
def oddBlock (n k : ℕ) : ℕ := ∏ j ∈ range k, (2 * (n + j) + 1)
def numerator (n k : ℕ) : ℕ := 2 ^ k * oddBlock n k

private theorem block_pos (n k : ℕ) : 0 < block n k := prod_pos (fun _ _ => by omega)
private theorem oddBlock_pos (n k : ℕ) : 0 < oddBlock n k := prod_pos (fun _ _ => by omega)
private theorem numerator_pos (n k : ℕ) : 0 < numerator n k := mul_pos (by positivity) (oddBlock_pos _ _)

/-- Changing the central binomial index by k interchanges the two factorial windows. -/
theorem shift_identity (n k : ℕ) :
    block n k * (n + k).centralBinom = numerator n k * n.centralBinom := by
  induction k with
  | zero => simp [block, numerator, oddBlock]
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ (n + k)
    have ha : block n (k+1) = block n k * (n + k + 1) := prod_range_succ _ _
    have hq : numerator n (k+1) = numerator n k * (2 * (2 * (n + k) + 1)) := by
      simp only [numerator, oddBlock, pow_succ, prod_range_succ]
      ring
    rw [ha, hq, show n + (k + 1) = n + k + 1 by omega]
    calc
      _ = block n k * ((n + k + 1) * (n + k + 1).centralBinom) := by ring
      _ = block n k * (2 * (2 * (n + k) + 1) * (n + k).centralBinom) := by rw [h]
      _ = (block n k * (n + k).centralBinom) * (2 * (2 * (n + k) + 1)) := by ring
      _ = _ := by rw [ih]; ring

private def gap (i j : ℕ) := Nat.dist (2 * i + 1) (2 * j)

private theorem gap_pos (i j : ℕ) : 0 < gap i j := by unfold gap Nat.dist; omega

private theorem gcd_dvd_gap (n i j : ℕ) : (n + i + 1).gcd (2 * (n + j) + 1) ∣ gap i j := by
  let g := (n + i + 1).gcd (2 * (n + j) + 1)
  have ha : g ∣ 2 * (n + i + 1) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
  have hb : g ∣ 2 * (n + j) + 1 := Nat.gcd_dvd_right _ _
  unfold gap Nat.dist
  rcases le_total (2 * i + 1) (2 * j) with hj | hi
  · have he : 2 * i + 1 - 2 * j + (2 * j - (2*i+1)) = (2*(n+j)+1) - 2*(n+i+1) := by omega
    rw [he]
    exact Nat.dvd_sub hb ha
  · have he : 2 * i + 1 - 2 * j + (2 * j - (2*i+1)) = 2*(n+i+1) - (2*(n+j)+1) := by omega
    rw [he]
    exact Nat.dvd_sub ha hb

/-- LCM of the products of the odd distances in each row or column.
It depends on the window length only. -/
def gapLcm (k : ℕ) : ℕ :=
  ((range k).lcm fun i => ∏ j ∈ range k, gap i j).lcm
    ((range k).lcm fun j => ∏ i ∈ range k, gap i j)

private theorem gapLcm_pos (k : ℕ) : 0 < gapLcm k := by
  apply Nat.pos_of_ne_zero
  apply Nat.lcm_ne_zero
  · exact Finset.lcm_ne_zero_iff.mpr fun i _ => (prod_pos fun j _ => gap_pos i j).ne'
  · exact Finset.lcm_ne_zero_iff.mpr fun j _ => (prod_pos fun i _ => gap_pos i j).ne'

private theorem valuation_block (k p : ℕ) (f : ℕ → ℕ) (hf : ∀ i, 0 < f i) :
    ((range k).prod f).factorization p = ∑ i ∈ range k, (f i).factorization p := by
  rw [Nat.factorization_prod (fun i _ => (hf i).ne'), Finset.sum_apply']

private theorem gcd_dvd_gapLcm (n k : ℕ) :
    (block n k).gcd (oddBlock n k) ∣ gapLcm k := by
  rcases k with _ | k
  · simp [block, oddBlock]
  let s := range (k + 1)
  let A (i : ℕ) := n + i + 1
  let O (j : ℕ) := 2 * (n+j) + 1
  have hA (i : ℕ) : 0 < A i := by dsimp [A]; omega
  have hO (j : ℕ) : 0 < O j := by dsimp [O]; omega
  have hs : s.Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  apply (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ (block_pos _ _)).ne' (gapLcm_pos _).ne').mp
  intro p
  rw [Nat.factorization_gcd (block_pos _ _).ne' (oddBlock_pos _ _).ne', Finsupp.inf_apply]
  have hmin (i j : ℕ) : min ((A i).factorization p) ((O j).factorization p) ≤ (gap i j).factorization p := by
    have h := (Nat.factorization_le_iff_dvd
      (Nat.gcd_pos_of_pos_left (O j) (hA i)).ne' (gap_pos i j).ne').mpr (gcd_dvd_gap n i j) p
    simpa only [Nat.factorization_gcd (hA i).ne' (hO j).ne', Finsupp.inf_apply] using h
  obtain ⟨i, hi, hmi⟩ := s.exists_max_image (fun i => (A i).factorization p) hs
  obtain ⟨j, hj, hmj⟩ := s.exists_max_image (fun j => (O j).factorization p) hs
  rcases le_total ((O j).factorization p) ((A i).factorization p) with he | he
  · apply le_trans (min_le_right _ _)
    have hrow : (s.prod (fun x => gap i x)) ∣ gapLcm (k+1) :=
      (Finset.dvd_lcm (f := fun i => s.prod (fun x => gap i x)) hi).trans (Nat.dvd_lcm_left _ _)
    calc
      _ = ∑ x ∈ s, (O x).factorization p := valuation_block _ _ O hO
      _ ≤ ∑ x ∈ s, (gap i x).factorization p := Finset.sum_le_sum fun x hx => by
        simpa only [min_eq_right ((hmj x hx).trans he)] using hmin i x
      _ = _ := (valuation_block _ _ (gap i) (gap_pos i)).symm
      _ ≤ _ := (Nat.factorization_le_iff_dvd (prod_pos fun x _ => gap_pos i x).ne' (gapLcm_pos _).ne').mpr hrow p
  · apply le_trans (min_le_left _ _)
    have hcol : (s.prod (fun x => gap x j)) ∣ gapLcm (k+1) :=
      (Finset.dvd_lcm (f := fun j => s.prod (fun x => gap x j)) hj).trans (Nat.dvd_lcm_right _ _)
    calc
      _ = ∑ x ∈ s, (A x).factorization p := valuation_block _ _ A hA
      _ ≤ ∑ x ∈ s, (gap x j).factorization p := Finset.sum_le_sum fun x hx => by
        simpa only [min_eq_left ((hmi x hx).trans he)] using hmin x j
      _ = _ := (valuation_block _ _ (fun x => gap x j) (fun x => gap_pos x j)).symm
      _ ≤ _ := (Nat.factorization_le_iff_dvd (prod_pos fun x _ => gap_pos x j).ne' (gapLcm_pos _).ne').mpr hcol p

/-- Upper bound for the extra multiplier, uniform in the position of the window. -/
def correction (k : ℕ) : ℕ := 2 ^ k * (gapLcm k) ^ 2

private theorem correction_pos (k : ℕ) : 0 < correction k :=
  mul_pos (by positivity) (pow_pos (gapLcm_pos _) 2)

private theorem gcd_dvd_correction (n k : ℕ) :
    ((block n k) ^ 2).gcd (numerator n k) ∣ correction k := by
  have hA := block_pos n k
  have hO := oddBlock_pos n k
  have hQ := numerator_pos n k
  have hL := gapLcm_pos k
  apply (Nat.factorization_le_iff_dvd
    (Nat.gcd_pos_of_pos_left _ (pow_pos hA 2)).ne' (correction_pos _).ne').mp
  intro p
  have hm := (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hA).ne' hL.ne').mpr
    (gcd_dvd_gapLcm n k) p
  rw [Nat.factorization_gcd hA.ne' hO.ne', Finsupp.inf_apply] at hm
  rw [Nat.factorization_gcd (pow_pos hA 2).ne' hQ.ne', Finsupp.inf_apply]
  unfold numerator correction
  simp only [Nat.factorization_mul (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0)) hO.ne',
    Nat.factorization_mul (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0)) (pow_pos hL 2).ne',
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  omega

theorem window_shortages (n k : ℕ) :
    shortage (block n k) (n + k).centralBinom ∣
      shortage (block n k * numerator n k) (n + k).centralBinom ∧
    shortage (block n k * numerator n k) (n + k).centralBinom ∣
      shortage (block n k) (n + k).centralBinom * correction k := by
  have h := shortage_comparison (block_pos n k) (numerator_pos n k)
    (Nat.centralBinom_pos _) (Nat.centralBinom_pos _) (shift_identity n k)
  exact ⟨h.1, h.2.trans (Nat.mul_dvd_mul_left _ (gcd_dvd_correction n k))⟩

private theorem block_factorial (n k : ℕ) :
    n.factorial * block n k = (n+k).factorial := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [show block n (k+1) = block n k * (n+k+1) from prod_range_succ _ _, ← mul_assoc, ih,
      show n+(k+1) = (n+k)+1 by omega, Nat.factorial_succ, mul_comm]

private theorem block_desc (n k : ℕ) : block n k = (n+k).descFactorial k := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n)
  rw [block_factorial]
  simpa only [Nat.add_sub_cancel] using
    (Nat.factorial_mul_descFactorial (show k ≤ n+k by omega)).symm

private theorem central_factorial (n : ℕ) :
    n.factorial ^ 2 * n.centralBinom = (2 * n).factorial := by
  simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul, pow_two, mul_left_comm,
    mul_right_comm, mul_assoc] using Nat.add_choose_mul_factorial_mul_factorial n n

private theorem shortage_dvd_iff {d c t : ℕ} (hd : 0 < d) (hc : 0 < c) (ht : 0 < t) :
    shortage d c ∣ t ↔ d ∣ t * c := by
  rw [← Nat.factorization_le_iff_dvd (shortage_pos hd).ne' ht.ne',
    ← Nat.factorization_le_iff_dvd hd.ne' (mul_pos ht hc).ne']
  constructor
  · intro h p
    have hp := h p
    rw [shortage_v hd hc] at hp
    rw [Nat.factorization_mul ht.ne' hc.ne', Finsupp.add_apply]
    omega
  · intro h p
    have hp := h p
    rw [Nat.factorization_mul ht.ne' hc.ne', Finsupp.add_apply] at hp
    rw [shortage_v hd hc]
    omega

private theorem strong_dvd_iff (n k t : ℕ) (ht : 0 < t) :
    block n k * numerator n k ∣ t * (n+k).centralBinom ↔
      (block n k) ^ 2 ∣ t * n.centralBinom := by
  have hA := block_pos n k
  have hQ := numerator_pos n k
  have hB := Nat.centralBinom_pos (n+k)
  have hC := Nat.centralBinom_pos n
  rw [← Nat.factorization_le_iff_dvd (mul_pos hA hQ).ne' (mul_pos ht hB).ne',
    ← Nat.factorization_le_iff_dvd (pow_pos hA 2).ne' (mul_pos ht hC).ne']
  have hh (p : ℕ) := congrArg (fun z : ℕ => z.factorization p) (shift_identity n k)
  simp only [Nat.factorization_mul hA.ne' hB.ne', Nat.factorization_mul hQ.ne' hC.ne',
    Finsupp.add_apply] at hh
  simp only [Nat.factorization_mul hA.ne' hQ.ne', Nat.factorization_mul ht.ne' hB.ne',
    Nat.factorization_mul ht.ne' hC.ne', Nat.factorization_pow]
  constructor <;> intro h p <;> have hp := h p <;> have he := hh p <;>
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hp ⊢ <;> omega

private theorem factorial_dvd_iff (n k t : ℕ) :
    (n+k).factorial ^ 2 ∣ t * (2*n).factorial ↔ (block n k) ^ 2 ∣ t * n.centralBinom := by
  rw [← block_factorial, mul_pow, ← central_factorial,
    show t * (n.factorial ^ 2 * n.centralBinom) = n.factorial ^ 2 * (t * n.centralBinom) by ring]
  exact Nat.mul_dvd_mul_iff_left (pow_pos (Nat.factorial_pos n) 2)

/-- A factorial-square witness is a descending-product witness at the shifted index.
In the reverse direction a fixed multiplier suffices for every n. -/
theorem pointwise_transfer (n k : ℕ) :
    ((n + k).factorial ^ 2 ∣ (2 * n).factorial →
      (n + k).descFactorial k ∣ (n + k).centralBinom) ∧
    ((n + k).descFactorial k ∣ (n + k).centralBinom →
      (n + k).factorial ^ 2 ∣ correction k * (2 * n).factorial) := by
  have hS := window_shortages n k
  have hA := block_pos n k
  have hQ := numerator_pos n k
  have hB := Nat.centralBinom_pos (n+k)
  rw [← block_desc]
  constructor
  · intro h
    have h' : (block n k)^2 ∣ 1 * n.centralBinom :=
      (factorial_dvd_iff n k 1).mp (by simpa using h)
    have h'' := (strong_dvd_iff n k 1 zero_lt_one).mpr h'
    simpa only [one_mul] using (dvd_mul_right (block n k) (numerator n k)).trans h''
  · intro h
    have hs1 : shortage (block n k) (n+k).centralBinom = 1 :=
      Nat.eq_one_of_dvd_one ((shortage_dvd_iff hA hB zero_lt_one).mpr (by simpa using h))
    rw [hs1, one_mul] at hS
    apply (factorial_dvd_iff n k _).mpr
    apply (strong_dvd_iff n k _ (correction_pos k)).mp
    exact (shortage_dvd_iff (mul_pos hA hQ) hB (correction_pos _)).mp hS.2

end BinomialWindow

namespace BinomialWindow.SharpCarry

open Finset

def carry (q t : ℕ) : ℕ := if q ≤ 2 * (t % q) then 1 else 0

def distance (i j : ℕ) : ℕ := Nat.dist (2*i+1) (2*j)

def column (k j : ℕ) : ℕ := ∏ i ∈ range k, distance i j

private lemma distance_pos (i j : ℕ) : 0 < distance i j := by
  unfold distance Nat.dist
  omega

/-- Reflecting residues about the midpoint preserves the central-binomial carry. -/
theorem carry_complement {q n r : ℕ} (hq : 0 < q) (h : q ∣ 2*(n+r)+1) :
    carry q n = carry q r := by
  have he := (((Nat.mod_modEq n q).add (Nat.mod_modEq r q)).mul_left 2).add_right 1
  obtain ⟨w, hw⟩ := (he.dvd_iff (dvd_refl q)).mpr h
  have hn := Nat.mod_lt n hq
  have hr := Nat.mod_lt r hq
  have hsmall : w < 4 := by
    by_contra! hbig
    have hh := Nat.mul_le_mul_left q hbig
    omega
  have hiff : q ≤ 2*(n%q) ↔ q ≤ 2*(r%q) := by
    interval_cases w <;> simp_all <;> omega
  simp only [carry, hiff]

private lemma dvd_distance {q n i j : ℕ} (ha : q ∣ n+i+1) (ho : q ∣ 2*(n+j)+1) :
    q ∣ distance i j := by
  have h2a : q ∣ 2*(n+i+1) := dvd_mul_of_dvd_right ha 2
  unfold distance Nat.dist
  rcases le_total (2*i+1) (2*j) with hj | hi
  · have h : 2*i+1-2*j + (2*j-(2*i+1)) = (2*(n+j)+1) - 2*(n+i+1) := by omega
    rw [h]
    exact Nat.dvd_sub ho h2a
  · have h : 2*i+1-2*j + (2*j-(2*i+1)) = 2*(n+i+1) - (2*(n+j)+1) := by omega
    rw [h]
    exact Nat.dvd_sub h2a ho

private def count (k q : ℕ) (f : ℕ → ℕ) : ℕ :=
  #{i ∈ range k | q ∣ f i}

private lemma count_pos_of_carry {k j q : ℕ} (hj : j < k) (hq : Odd q)
    (hc : q ≤ 2 * (j % q)) : 0 < count k q (fun i => distance i j) := by
  obtain ⟨d, hd⟩ := hq
  have hm := Nat.mod_le j q
  let i := j - d - 1
  have hi : i < k := by dsimp [i]; omega
  have hv : distance i j = q := by
    dsimp [distance, Nat.dist, i]
    omega
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hi, hv ▸ dvd_refl q⟩⟩

/-- At the odd term with largest valuation the carry correction controls each prime power. -/
private theorem level_bound {n k j p e : ℕ} (hj : j < k) (hp : p.Prime) (ho : Odd p)
    (hmax : ∀ i < k, (n+i+1).factorization p ≤ (2*(n+j)+1).factorization p) :
    2 * count k (p^e) (fun i => n+i+1) + carry (p^e) j ≤
      2 * count k (p^e) (fun i => distance i j) + carry (p^e) n := by
  by_cases hd : p^e ∣ 2*(n+j)+1
  · have hc := carry_complement (pow_pos hp.pos _) hd
    have hle : count k (p^e) (fun i => n+i+1) ≤ count k (p^e) (fun i => distance i j) :=
      Finset.card_le_card (by
        intro i hi
        obtain ⟨hi, hdv⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hi, dvd_distance hdv hd⟩)
    omega
  · have hzero : count k (p^e) (fun i => n+i+1) = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi, hdv⟩ := Finset.mem_filter.mp hi
      exact hd ((hp.pow_dvd_iff_le_factorization (by omega)).mpr
        (((hp.pow_dvd_iff_le_factorization (show n+i+1 ≠ 0 by omega)).mp hdv).trans
          (hmax i (Finset.mem_range.mp hi))))
    by_cases hcarry : p^e ≤ 2 * (j % p^e)
    · have hh := count_pos_of_carry hj (ho.pow (n := e)) hcarry
      simp only [hzero, carry, hcarry, ite_true]
      omega
    · simp [hzero, carry, hcarry]

private theorem valuation_product {k p b : ℕ} (hp : p.Prime) (f : ℕ → ℕ)
    (h0 : ∀ i, 0 < f i) (hb : ∀ i < k, f i < p^b) :
    ((range k).prod f).factorization p = ∑ e ∈ Ico 1 b, count k (p^e) f := by
  rw [Nat.factorization_prod (fun i _ => (h0 i).ne'), Finset.sum_apply']
  unfold count
  calc
    _ = ∑ i ∈ range k, ∑ e ∈ Ico 1 b, if p^e ∣ f i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (h0 i) (hb i (Finset.mem_range.mp hi)),
        Finset.sum_boole, Nat.cast_id]
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_boole, Nat.cast_id]

private theorem valuation_central {p b n : ℕ} (hp : p.Prime) (hb : Nat.log p (2*n) < b) :
    n.centralBinom.factorization p = ∑ e ∈ Ico 1 b, carry (p^e) n := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp
    (by rwa [← two_mul])]
  simp only [carry, two_mul, Finset.sum_boole, Nat.cast_id]

/-- Global bound in the case where an odd term controls every even term in the window. -/
theorem odd_anchor_bound {n k j p : ℕ} (hj : j < k) (hp : p.Prime) (ho : Odd p)
    (hmax : ∀ i < k, (n+i+1).factorization p ≤ (2*(n+j)+1).factorization p) :
    2*(block n k).factorization p + j.centralBinom.factorization p ≤
      2*(column k j).factorization p + n.centralBinom.factorization p := by
  let b := 4*(n+k+1)+1
  have hlarge : 4*(n+k+1) < p^b := (by
    dsimp [b]
    exact (Nat.lt_succ_self _).trans_le (Nat.lt_pow_self hp.one_lt).le)
  have ha (i : ℕ) (hi : i < k) : n+i+1 < p^b := by omega
  have hd (i : ℕ) (hi : i < k) : distance i j < p^b := by
    unfold distance Nat.dist
    omega
  have hn : Nat.log p (2*n) < b := Nat.log_lt_of_lt_pow' (by dsimp [b]; omega) (by omega)
  have hjlog : Nat.log p (2*j) < b := Nat.log_lt_of_lt_pow' (by dsimp [b]; omega) (by omega)
  unfold block column
  rw [valuation_product hp _ (fun i => by omega) ha,
    valuation_product hp _ (fun i => distance_pos i j) hd,
    valuation_central hp hn, valuation_central hp hjlog,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => level_bound hj hp ho hmax

/-- Symmetry of the full central-binomial valuation when the midpoint is an exact prime power. -/
theorem mirror_central {p n j L : ℕ} (hp : p.Prime) (h : 2*(n+j)+1 = p^L) :
    n.centralBinom.factorization p = j.centralBinom.factorization p := by
  have hbound : p^L ≤ p^(L+1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hn : Nat.log p (2*n) < L+1 := Nat.log_lt_of_lt_pow' (by omega) (by omega)
  have hj : Nat.log p (2*j) < L+1 := Nat.log_lt_of_lt_pow' (by omega) (by omega)
  rw [valuation_central hp hn, valuation_central hp hj]
  apply Finset.sum_congr rfl
  intro e he
  apply carry_complement (pow_pos hp.pos _)
  rw [h]
  exact Nat.pow_dvd_pow _ (by have := (Finset.mem_Ico.mp he).2; omega)

private lemma dvd_left_of_dvd_distance {q n i j : ℕ} (hc : q.Coprime 2)
    (hg : q ∣ distance i j) (ho : q ∣ 2*(n+j)+1) : q ∣ n+i+1 := by
  apply hc.dvd_mul_left.mp
  rcases le_total (2*i+1) (2*j) with hj | hi
  · have h : 2*(n+i+1) = 2*(n+j)+1-distance i j := by unfold distance Nat.dist; omega
    rw [h]
    exact Nat.dvd_sub ho hg
  · have h : 2*(n+i+1) = 2*(n+j)+1+distance i j := by unfold distance Nat.dist; omega
    rw [h]
    exact dvd_add ho hg

private lemma mirror_term {p n i j L : ℕ} (hp : p.Prime) (ho : Odd p)
    (h : 2*(n+j)+1 = p^L) (hsmall : distance i j < p^L) :
    (n+i+1).factorization p = (distance i j).factorization p := by
  let v := (distance i j).factorization p
  have vdvd : p^v ∣ distance i j := (hp.pow_dvd_iff_le_factorization (distance_pos i j).ne').mpr le_rfl
  have hv : v < L := (Nat.pow_lt_pow_iff_right hp.one_lt).mp
    ((Nat.le_of_dvd (distance_pos i j) vdvd).trans_lt hsmall)
  have he (e : ℕ) (he : e ≤ L) : p^e ∣ n+i+1 ↔ p^e ∣ distance i j := by
    have hd : p^e ∣ 2*(n+j)+1 := h ▸ Nat.pow_dvd_pow _ he
    exact ⟨fun hx => dvd_distance hx hd,
      fun hx => dvd_left_of_dvd_distance (Nat.coprime_two_right.mpr (ho.pow (n := e))) hx hd⟩
  have hle : v ≤ (n+i+1).factorization p :=
    (hp.pow_dvd_iff_le_factorization (show n+i+1 ≠ 0 by omega)).mp ((he v hv.le).mpr vdvd)
  have hgt : ¬ v+1 ≤ (n+i+1).factorization p := by
    intro hc
    have hh := (hp.pow_dvd_iff_le_factorization (distance_pos i j).ne').mp
      ((he (v+1) (by omega)).mp
        ((hp.pow_dvd_iff_le_factorization (show n+i+1 ≠ 0 by omega)).mpr hc))
    change v+1 ≤ v at hh
    omega
  change (n+i+1).factorization p = v
  omega

theorem mirror_window {p n k j L : ℕ} (hp : p.Prime) (ho : Odd p)
    (h : 2*(n+j)+1 = p^L) (hsmall : ∀ i < k, distance i j < p^L) :
    (block n k).factorization p = (column k j).factorization p := by
  unfold block column
  rw [Nat.factorization_prod (fun i _ => (show n+i+1 ≠ 0 by omega)),
    Nat.factorization_prod (fun i _ => (distance_pos i j).ne'), Finset.sum_apply', Finset.sum_apply']
  exact Finset.sum_congr rfl fun i hi => mirror_term hp ho h (hsmall i (Finset.mem_range.mp hi))

/-- The odd prime exponent supplied by the column indexed by j. -/
def exponent (k j p : ℕ) : ℕ := 2*(column k j).factorization p - j.centralBinom.factorization p

private lemma block_positive (n k : ℕ) : 0 < block n k := prod_pos fun _ _ => by omega
private lemma oddBlock_positive (n k : ℕ) : 0 < oddBlock n k := prod_pos fun _ _ => by omega
private lemma numerator_positive (n k : ℕ) : 0 < numerator n k :=
  mul_pos (by positivity) (oddBlock_positive _ _)

private lemma shortage_valuation {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (shortage a b).factorization p = a.factorization p - b.factorization p := by
  rw [shortage, Nat.factorization_div (Nat.gcd_dvd_left a b), Nat.factorization_gcd ha.ne' hb.ne',
    Finsupp.tsub_apply, Finsupp.inf_apply]
  omega

/-- Each proposed odd prime exponent is attained at an explicit prime-power midpoint. -/
theorem attain_column {k j p : ℕ} (hj : j < k) (hp : p.Prime) (ho : Odd p) :
    ∃ n : ℕ, (shortage (block n k * numerator n k) (n+k).centralBinom).factorization p =
      (shortage (block n k) (n+k).centralBinom).factorization p + exponent k j p := by
  let L := 2*(column k j).factorization p + 4*k + 1
  have hbig : L < p^L := Nat.lt_pow_self hp.one_lt
  obtain ⟨d, hodd⟩ := ho.pow (n := L)
  let n := d-j
  have h : 2*(n+j)+1 = p^L := by dsimp [n, L] at *; omega
  have hsmall (i : ℕ) (hi : i < k) : distance i j < p^L := by
    unfold distance Nat.dist
    dsimp [L] at *
    omega
  have ha := mirror_window hp ho h hsmall
  have hc := mirror_central hp h
  have hq : p^L ∣ numerator n k := by
    have hd : 2*(n+j)+1 ∣ oddBlock n k :=
      Finset.dvd_prod_of_mem (fun x => 2*(n+x)+1) (Finset.mem_range.mpr hj)
    rw [← h]
    exact hd.trans (dvd_mul_left _ _)
  have hle := (hp.pow_dvd_iff_le_factorization (numerator_positive n k).ne').mp hq
  have hshift := congrArg (fun x : ℕ => x.factorization p) (shift_identity n k)
  simp only [Nat.factorization_mul (block_positive n k).ne' (Nat.centralBinom_pos _).ne',
    Nat.factorization_mul (numerator_positive n k).ne' (Nat.centralBinom_pos _).ne',
    Finsupp.add_apply] at hshift
  refine ⟨n, ?_⟩
  rw [shortage_valuation (mul_pos (block_positive n k) (numerator_positive n k)) (Nat.centralBinom_pos _),
    shortage_valuation (block_positive n k) (Nat.centralBinom_pos _),
    Nat.factorization_mul (block_positive n k).ne' (numerator_positive n k).ne', Finsupp.add_apply]
  unfold exponent
  dsimp [L] at hle
  omega

private theorem column_dominates_central {k j p : ℕ} (hj : j < k) (hp : p.Prime) (ho : Odd p) :
    j.centralBinom.factorization p ≤ (column k j).factorization p := by
  let b := 4*(k+1)+1
  have hlarge : 4*(k+1) < p^b := (Nat.lt_succ_self _).trans_le (Nat.lt_pow_self hp.one_lt).le
  have hjlog : Nat.log p (2*j) < b := Nat.log_lt_of_lt_pow' (by dsimp [b]; omega) (by omega)
  have hd (i : ℕ) (hi : i < k) : distance i j < p^b := by unfold distance Nat.dist; omega
  unfold column
  rw [valuation_product hp _ (fun i => distance_pos i j) hd, valuation_central hp hjlog]
  apply Finset.sum_le_sum
  intro e _
  by_cases hc : p^e ≤ 2*(j % p^e)
  · have hpos := count_pos_of_carry hj (ho.pow (n := e)) hc
    simp only [carry, hc, ite_true]
    omega
  · simp [carry, hc]

private theorem numerator_odd {n k p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (numerator n k).factorization p = (oddBlock n k).factorization p := by
  have h2 : (2:ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro hd
    have hle := Nat.le_of_dvd (show 0 < 2 by decide) hd
    have hge := hp.two_le
    obtain ⟨d, hd⟩ := ho
    omega)
  unfold numerator
  simp only [Nat.factorization_mul (pow_ne_zero k (by decide : (2:ℕ) ≠ 0)) (oddBlock_positive _ _).ne',
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h2, mul_zero, zero_add]

private theorem even_anchor_bound {n k i p : ℕ} (hi : i < k) (hp : p.Prime) (ho : Odd p)
    (hmax : ∀ j < k, (2*(n+j)+1).factorization p ≤ (n+i+1).factorization p) :
    (numerator n k).factorization p ≤ (column k (k-1-i)).factorization p := by
  have href : (∏ j ∈ range k, distance i j) = column k (k-1-i) := by
    unfold column
    rw [← Finset.prod_range_reflect (fun x => distance x (k-1-i)) k]
    apply Finset.prod_congr rfl
    intro j hj
    have hj := Finset.mem_range.mp hj
    unfold distance Nat.dist
    omega
  rw [numerator_odd hp ho, ← href]
  unfold oddBlock
  rw [Nat.factorization_prod (fun j _ => (show 2*(n+j)+1 ≠ 0 by omega)),
    Nat.factorization_prod (fun j _ => (distance_pos i j).ne'), Finset.sum_apply', Finset.sum_apply']
  apply Finset.sum_le_sum
  intro j hj
  apply (hp.pow_dvd_iff_le_factorization (distance_pos i j).ne').mp
  apply dvd_distance (n := n)
  · exact (hp.pow_dvd_iff_le_factorization (show n+i+1 ≠ 0 by omega)).mpr
      (hmax j (Finset.mem_range.mp hj))
  · exact (hp.pow_dvd_iff_le_factorization (show 2*(n+j)+1 ≠ 0 by omega)).mpr le_rfl

/-- Maximum of the local exponents over the k odd positions. -/
def oddExponent (k p : ℕ) := (range k).sup (fun j => exponent k j p)

/-- The least uniform loss exponent at an odd prime, with an attaining window position. -/
theorem optimal_odd {k p : ℕ} (hk : 0 < k) (hp : p.Prime) (ho : Odd p) :
    (∀ n : ℕ, (shortage (block n k * numerator n k) (n+k).centralBinom).factorization p ≤
      (shortage (block n k) (n+k).centralBinom).factorization p + oddExponent k p) ∧
    ∃ n : ℕ, (shortage (block n k * numerator n k) (n+k).centralBinom).factorization p =
      (shortage (block n k) (n+k).centralBinom).factorization p + oddExponent k p := by
  have hs : (range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
  constructor
  · intro n
    obtain ⟨i, hi, hmi⟩ := (range k).exists_max_image (fun i => (n+i+1).factorization p) hs
    obtain ⟨j, hj, hmj⟩ := (range k).exists_max_image (fun j => (2*(n+j)+1).factorization p) hs
    rw [shortage_valuation (mul_pos (block_positive n k) (numerator_positive n k)) (Nat.centralBinom_pos _),
      shortage_valuation (block_positive n k) (Nat.centralBinom_pos _),
      Nat.factorization_mul (block_positive n k).ne' (numerator_positive n k).ne', Finsupp.add_apply]
    rcases le_total ((2*(n+j)+1).factorization p) ((n+i+1).factorization p) with h | h
    · have hn := even_anchor_bound (Finset.mem_range.mp hi) hp ho
        (fun u hu => (hmj u (Finset.mem_range.mpr hu)).trans h)
      have ht : k-1-i < k := by omega
      have hc := column_dominates_central ht hp ho
      have hsup : exponent k (k-1-i) p ≤ oddExponent k p := Finset.le_sup (f := fun u => exponent k u p) (Finset.mem_range.mpr ht)
      unfold exponent at hsup
      omega
    · have hn := odd_anchor_bound (Finset.mem_range.mp hj) hp ho
        (fun u hu => (hmi u (Finset.mem_range.mpr hu)).trans h)
      have hsup : exponent k j p ≤ oddExponent k p := Finset.le_sup (f := fun u => exponent k u p) hj
      have he := congrArg (fun x : ℕ => x.factorization p) (shift_identity n k)
      simp only [Nat.factorization_mul (block_positive n k).ne' (Nat.centralBinom_pos _).ne',
        Nat.factorization_mul (numerator_positive n k).ne' (Nat.centralBinom_pos _).ne',
        Finsupp.add_apply] at he
      unfold exponent at hsup
      omega
  · obtain ⟨j, hj, hsup⟩ := (range k).exists_mem_eq_sup hs (fun j => exponent k j p)
    change oddExponent k p = exponent k j p at hsup
    rw [hsup]
    exact attain_column (Finset.mem_range.mp hj) hp ho

private theorem numerator_two (n k : ℕ) : (numerator n k).factorization 2 = k := by
  have hodd : (oddBlock n k).factorization 2 = 0 := by
    unfold oddBlock
    rw [Nat.factorization_prod (fun j _ => (show 2*(n+j)+1 ≠ 0 by omega)), Finset.sum_apply']
    exact Finset.sum_eq_zero (fun j _ => Nat.factorization_eq_zero_of_not_dvd (by omega))
  unfold numerator
  rw [Nat.factorization_mul (pow_ne_zero k (by decide : (2:ℕ) ≠ 0)) (oddBlock_positive _ _).ne',
    Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two, hodd, add_zero]

/-- The least uniform loss exponent at 2 equals the length of the window. -/
theorem optimal_two {k : ℕ} (hk : 0 < k) :
    (∀ n : ℕ, (shortage (block n k * numerator n k) (n+k).centralBinom).factorization 2 ≤
      (shortage (block n k) (n+k).centralBinom).factorization 2 + k) ∧
    ∃ n : ℕ, (shortage (block n k * numerator n k) (n+k).centralBinom).factorization 2 =
      (shortage (block n k) (n+k).centralBinom).factorization 2 + k := by
  have hform (n : ℕ) :
      (shortage (block n k * numerator n k) (n+k).centralBinom).factorization 2 =
        (block n k).factorization 2 + k - (n+k).centralBinom.factorization 2 := by
    rw [shortage_valuation (mul_pos (block_positive n k) (numerator_positive n k)) (Nat.centralBinom_pos _),
      Nat.factorization_mul (block_positive n k).ne' (numerator_positive n k).ne', Finsupp.add_apply,
      numerator_two]
  constructor
  · intro n
    rw [hform, shortage_valuation (block_positive n k) (Nat.centralBinom_pos _)]
    omega
  · let L := k+1
    let n := 2^L-k
    have hbig : L < 2^L := Nat.lt_pow_self (by decide : 1 < 2)
    have hm : n+k = 2^L := by dsimp [n, L] at *; omega
    have hb : (n+k).centralBinom.factorization 2 = 1 := by
      rw [hm, Nat.centralBinom_eq_two_mul_choose, show 2*2^L=2^(L+1) by ring,
        Nat.factorization_choose_prime_pow Nat.prime_two (Nat.pow_le_pow_right (by decide) (by omega))
          (pow_ne_zero _ (by decide)), Nat.factorization_pow_self Nat.prime_two]
      omega
    have hd : 2^L ∣ block n k := by
      have hlast := Finset.dvd_prod_of_mem (fun i => n+i+1)
        (Finset.mem_range.mpr (show k-1 < k by omega))
      rw [← hm, show n+k=n+(k-1)+1 by omega]
      exact hlast
    have ha := (Nat.prime_two.pow_dvd_iff_le_factorization (block_positive n k).ne').mp hd
    refine ⟨n, ?_⟩
    rw [hform, shortage_valuation (block_positive n k) (Nat.centralBinom_pos _), hb]
    dsimp [L] at ha
    omega

/-- A single finite integer whose prime factors encode the extremal values. -/
def bestCorrection (k : ℕ) : ℕ :=
  2^k * (range k).lcm (fun j => shortage ((column k j)^2) j.centralBinom)

private lemma shortage_positive {d c : ℕ} (hd : 0 < d) : 0 < shortage d c :=
  Nat.div_pos (Nat.gcd_le_left c hd) (Nat.gcd_pos_of_pos_left c hd)

private lemma column_positive (k j : ℕ) : 0 < column k j := prod_pos fun i _ => distance_pos i j

private lemma lcm_valuation (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ i, 0 < f i) (p : ℕ) :
    (s.lcm f).factorization p = s.sup (fun j => (f j).factorization p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsn : s.lcm f ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun j _ => (hf j).ne')
    rw [Finset.lcm_insert, Finset.sup_insert]
    change ((f i).lcm (s.lcm f)).factorization p = _
    rw [Nat.factorization_lcm (hf i).ne' hsn, Finsupp.sup_apply, ih]

private theorem coefficient_valuation (k j p : ℕ) :
    (shortage ((column k j)^2) j.centralBinom).factorization p = exponent k j p := by
  rw [shortage_valuation (pow_pos (column_positive k j) 2) (Nat.centralBinom_pos _),
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, exponent]

private theorem best_valuation (k p : ℕ) :
    (bestCorrection k).factorization p = (2^k).factorization p + oddExponent k p := by
  have hnon (j : ℕ) : 0 < shortage ((column k j)^2) j.centralBinom :=
    shortage_positive (pow_pos (column_positive k j) 2)
  have hlcm : (range k).lcm (fun j => shortage ((column k j)^2) j.centralBinom) ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr (fun j _ => (hnon j).ne')
  rw [bestCorrection, Nat.factorization_mul (pow_ne_zero k (by decide : (2:ℕ) ≠ 0)) hlcm,
    Finsupp.add_apply, lcm_valuation _ _ hnon]
  simp only [coefficient_valuation, oddExponent]

private theorem column_two (k j : ℕ) : (column k j).factorization 2 = 0 := by
  unfold column
  rw [Nat.factorization_prod (fun i _ => (distance_pos i j).ne'), Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro i _
  apply Nat.factorization_eq_zero_of_not_dvd
  unfold distance Nat.dist
  omega

theorem best_prime (k p : ℕ) (hp : p.Prime) :
    (bestCorrection k).factorization p = if p=2 then k else oddExponent k p := by
  rw [best_valuation]
  by_cases h : p = 2
  · subst p
    have hex (j : ℕ) : exponent k j 2 = 0 := by simp [exponent, column_two]
    have he : oddExponent k 2 = 0 := (Finset.sup_eq_bot_iff _ _).mpr (fun j _ => hex j)
    rw [Nat.factorization_pow_self Nat.prime_two, he]
    simp
  · have ho := hp.odd_of_ne_two h
    have h2 : (2:ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro hd
      have hle := Nat.le_of_dvd (show 0 < 2 by decide) hd
      have hge := hp.two_le
      omega)
    simp [Nat.factorization_pow, h2, h]

private theorem best_positive (k : ℕ) : 0 < bestCorrection k := by
  unfold bestCorrection
  apply mul_pos (by positivity)
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun j _ => (shortage_positive (pow_pos (column_positive k j) 2)).ne')

private theorem prime_optimal {k p : ℕ} (hk : 0 < k) (hp : p.Prime) :
    (∀ n : ℕ, (shortage (block n k * numerator n k) (n+k).centralBinom).factorization p ≤
      (shortage (block n k) (n+k).centralBinom).factorization p + (bestCorrection k).factorization p) ∧
    ∃ n : ℕ, (shortage (block n k * numerator n k) (n+k).centralBinom).factorization p =
      (shortage (block n k) (n+k).centralBinom).factorization p + (bestCorrection k).factorization p := by
  rw [best_prime k p hp]
  split_ifs with h
  · subst p
    exact optimal_two hk
  · exact optimal_odd hk hp (hp.odd_of_ne_two h)

/-- A multiplier works uniformly in the window position exactly when it is divisible by
the finite integer bestCorrection. The attaining position may depend on the prime. -/
theorem least_correction {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (∀ n : ℕ, shortage (block n k * numerator n k) (n+k).centralBinom ∣
      shortage (block n k) (n+k).centralBinom * t) ↔ bestCorrection k ∣ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have hw (n : ℕ) : 0 < shortage (block n k) (n+k).centralBinom := shortage_positive (block_positive n k)
  have hs (n : ℕ) : 0 < shortage (block n k * numerator n k) (n+k).centralBinom :=
    shortage_positive (mul_pos (block_positive n k) (numerator_positive n k))
  constructor
  · intro h
    apply (Nat.factorization_le_iff_dvd (best_positive k).ne' ht.ne').mp
    intro p
    by_cases hp : p.Prime
    · obtain ⟨n, he⟩ := (prime_optimal hk hp).2
      have hle := (Nat.factorization_le_iff_dvd (hs n).ne' (mul_pos (hw n) ht).ne').mpr (h n) p
      rw [Nat.factorization_mul (hw n).ne' ht.ne', Finsupp.add_apply, he] at hle
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      omega
  · intro h n
    apply (Nat.factorization_le_iff_dvd (hs n).ne' (mul_pos (hw n) ht).ne').mp
    intro p
    by_cases hp : p.Prime
    · have hbound := (prime_optimal hk hp).1 n
      have hle := (Nat.factorization_le_iff_dvd (best_positive k).ne' ht.ne').mpr h p
      rw [Nat.factorization_mul (hw n).ne' ht.ne', Finsupp.add_apply]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      omega

end BinomialWindow.SharpCarry

namespace BinomialWindow.SharpCarry

open Finset Nat

private theorem oddBlock_double (r : ℕ) :
    oddBlock 0 r = (2*r-1).doubleFactorial := by
  induction r with
  | zero => simp [oddBlock]
  | succ r ih =>
    have h : oddBlock 0 (r+1) = oddBlock 0 r * (2*r+1) := by simp [oddBlock, Finset.prod_range_succ]
    rw [h, ih, show 2*(r+1)-1 = 2*r+1 by omega, Nat.doubleFactorial_add_one, mul_comm]

private theorem column_split {k j : ℕ} (hj : j ≤ k) :
    column k j = oddBlock 0 j * oddBlock 0 (k-j) := by
  have hl : (∏ i ∈ range j, distance i j) = oddBlock 0 j := by
    unfold oddBlock
    rw [← Finset.prod_range_reflect (fun i => 2*(0+i)+1) j]
    apply Finset.prod_congr rfl
    intro i hi
    have hi := Finset.mem_range.mp hi
    unfold distance Nat.dist
    omega
  have hr : (∏ i ∈ range (k-j), distance (j+i) j) = oddBlock 0 (k-j) := by
    apply Finset.prod_congr rfl
    intro i _
    unfold distance Nat.dist
    omega
  unfold column
  conv_lhs => rw [show k = j+(k-j) by omega, Finset.prod_range_add]
  rw [hl, hr]

private def entry (k j : ℕ) : ℕ :=
  (2*j+1).doubleFactorial^2 * (2*(k-1-j)).factorial

private theorem entry_pos (k j : ℕ) : 0 < entry k j :=
  mul_pos (pow_pos (Nat.doubleFactorial_pos _) 2) (Nat.factorial_pos _)

private theorem coefficient_entry {k j : ℕ} (hj : j < k) :
    shortage ((column k j)^2) j.centralBinom = ordCompl[2] (entry k (k-1-j)) := by
  apply Nat.eq_of_factorization_eq (shortage_positive (pow_pos (column_positive k j) 2)).ne'
    (Nat.ordCompl_pos 2 (entry_pos _ _).ne').ne'
  intro p
  by_cases hp : p.Prime
  · rw [coefficient_valuation, Nat.factorization_ordCompl]
    by_cases h2 : p = 2
    · subst p
      simp [exponent, column_two]
    · rw [Finsupp.erase_ne h2]
      have ho := hp.odd_of_ne_two h2
      have hblock : block 0 j = j.factorial := by simpa using block_factorial 0 j
      have hshift : j.factorial * j.centralBinom = numerator 0 j := by
        simpa [hblock] using shift_identity 0 j
      have he := congrArg (fun x : ℕ => x.factorization p) hshift
      rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.centralBinom_pos _).ne',
        Finsupp.add_apply, numerator_odd hp ho] at he
      have hc := congrArg (fun x : ℕ => x.factorization p) (central_factorial j)
      rw [Nat.factorization_mul (pow_ne_zero 2 (Nat.factorial_ne_zero _)) (Nat.centralBinom_pos _).ne',
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hc
      have hrefl : entry k (k-1-j) = (oddBlock 0 (k-j))^2 * (2*j).factorial := by
        rw [entry, oddBlock_double, show k-1-(k-1-j) = j by omega,
          show 2*(k-1-j)+1 = 2*(k-j)-1 by omega]
      rw [hrefl, exponent, column_split hj.le,
        Nat.factorization_mul (oddBlock_positive _ _).ne' (oddBlock_positive _ _).ne', Finsupp.add_apply,
        Nat.factorization_mul (pow_ne_zero _ (oddBlock_positive _ _).ne') (Nat.factorial_ne_zero _),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem reflect_lcm (k : ℕ) (f : ℕ → ℕ) :
    (range k).lcm (fun j => f (k-1-j)) = (range k).lcm f := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j hj
    have hj := Finset.mem_range.mp hj
    exact Finset.dvd_lcm (f := f) (Finset.mem_range.mpr (show k-1-j < k by omega))
  · apply Finset.lcm_dvd
    intro j hj
    have hj := Finset.mem_range.mp hj
    have h := Finset.dvd_lcm (f := fun i => f (k-1-i))
      (Finset.mem_range.mpr (show k-1-j < k by omega))
    change f (k-1-(k-1-j)) ∣ _ at h
    rwa [show k-1-(k-1-j) = j by omega] at h

private theorem oddpart_lcm (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ j, 0 < f j) :
    s.lcm (fun j => ordCompl[2] (f j)) = ordCompl[2] (s.lcm f) := by
  have hl : s.lcm f ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun j _ => (hf j).ne'
  have hn (j : ℕ) : 0 < ordCompl[2] (f j) := Nat.ordCompl_pos 2 (hf j).ne'
  apply Nat.eq_of_factorization_eq (Finset.lcm_ne_zero_iff.mpr fun j _ => (hn j).ne')
    (Nat.ordCompl_pos 2 hl).ne'
  intro p
  rw [lcm_valuation _ _ hn, Nat.factorization_ordCompl]
  by_cases h : p = 2
  · subst p
    rw [Finsupp.erase_same]
    apply (Finset.sup_eq_bot_iff _ _).mpr
    intro i _
    rw [Nat.factorization_ordCompl, Finsupp.erase_same]
    rfl
  · rw [Finsupp.erase_ne h, lcm_valuation _ _ hf]
    simp only [Nat.factorization_ordCompl, Finsupp.erase_ne h]

/-- Closed expression with the odd part of one LCM of ordinary factorials and double factorials. -/
def factorialCorrection (k : ℕ) : ℕ :=
  2^k * ordCompl[2] ((range k).lcm (fun j =>
    (2*j+1).doubleFactorial^2 * (2*(k-1-j)).factorial))

theorem best_eq_factorialCorrection (k : ℕ) : bestCorrection k = factorialCorrection k := by
  unfold bestCorrection factorialCorrection
  congr 1
  change (range k).lcm (fun j => shortage ((column k j)^2) j.centralBinom) = ordCompl[2] ((range k).lcm (entry k))
  calc
    _ = (range k).lcm (fun j => ordCompl[2] (entry k (k-1-j))) :=
      Finset.lcm_congr rfl (fun j hj => coefficient_entry (Finset.mem_range.mp hj))
    _ = (range k).lcm (fun j => ordCompl[2] (entry k j)) := reflect_lcm _ (fun j => ordCompl[2] (entry k j))
    _ = _ := oddpart_lcm _ _ (entry_pos k)

theorem factorial_shortage (n k : ℕ) :
    shortage ((n+k).factorial^2) (2*n).factorial = shortage (block n k * numerator n k) (n+k).centralBinom := by
  have h (t : ℕ) (ht : 0 < t) :
      shortage ((n+k).factorial^2) (2*n).factorial ∣ t ↔
        shortage (block n k * numerator n k) (n+k).centralBinom ∣ t := by
    rw [shortage_dvd_iff (pow_pos (Nat.factorial_pos _) 2) (Nat.factorial_pos _) ht,
      shortage_dvd_iff (mul_pos (block_positive n k) (numerator_positive n k)) (Nat.centralBinom_pos _) ht,
      factorial_dvd_iff, strong_dvd_iff n k t ht]
  apply Nat.dvd_antisymm
  · exact (h _ (shortage_positive (mul_pos (block_positive n k) (numerator_positive n k)))).mpr dvd_rfl
  · exact (h _ (shortage_positive (pow_pos (Nat.factorial_pos _) 2))).mp dvd_rfl

/-- Characterization of the uniform multiplier with the exact factorial and descending-factorial
denominators appearing in the two Erdős problems. -/
theorem least_factorial_correction {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (∀ n : ℕ, shortage ((n+k).factorial^2) (2*n).factorial ∣
      shortage ((n+k).descFactorial k) (n+k).centralBinom * t) ↔ factorialCorrection k ∣ t := by
  rw [← best_eq_factorialCorrection, ← least_correction hk]
  simp only [factorial_shortage, ← block_desc]

/-- Above twice the window length the two original denominator multipliers have equal valuation. -/
theorem valuation_equal_above {k p : ℕ} (hk : 0 < k) (hp : p.Prime) (hlarge : 2*k < p) (n : ℕ) :
    (shortage ((n+k).factorial^2) (2*n).factorial).factorization p =
      (shortage ((n+k).descFactorial k) (n+k).centralBinom).factorization p := by
  have he : oddExponent k p = 0 := by
    apply (Finset.sup_eq_bot_iff _ _).mpr
    intro j hj
    have hj := Finset.mem_range.mp hj
    have hcol : (column k j).factorization p = 0 := by
      unfold column
      rw [Nat.factorization_prod (fun i _ => (distance_pos i j).ne'), Finset.sum_apply']
      apply Finset.sum_eq_zero
      intro i hi
      have hi := Finset.mem_range.mp hi
      have hlt : distance i j < p := by unfold distance Nat.dist; omega
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
        (not_le_of_gt hlt) (Nat.le_of_dvd (distance_pos i j) hd))
    simp [exponent, hcol]
  have hle := (optimal_odd hk hp (hp.odd_of_ne_two (by omega))).1 n
  rw [he, add_zero] at hle
  have hge := (Nat.factorization_le_iff_dvd (shortage_positive (block_positive n k)).ne'
    (shortage_positive (mul_pos (block_positive n k) (numerator_positive n k))).ne').mpr
    (window_shortages n k).1 p
  rw [factorial_shortage, ← block_desc]
  exact le_antisymm hle hge

/-- Translation by the window length maps infinitely many factorial-square witnesses
injectively into the terminal-product witnesses. -/
theorem infinite_witness_transfer (k : ℕ)
    (h : Set.Infinite {n : ℕ | (n+k).factorial^2 ∣ (2*n).factorial}) :
    Set.Infinite {m : ℕ | m.descFactorial k ∣ m.centralBinom} :=
  Set.infinite_of_injOn_mapsTo (f := fun n : ℕ => n+k)
    (by intro a _ b _ he; dsimp at he; omega)
    (by intro n hn; exact (pointwise_transfer n k).1 hn) h

theorem erdos727_implies_infinitely_many_396
    (h : ∀ k : ℕ, 2 ≤ k → Set.Infinite {n : ℕ | (n+k).factorial^2 ∣ (2*n).factorial})
    (k : ℕ) : Set.Infinite {m : ℕ | m.descFactorial (k+1) ∣ m.centralBinom} := by
  have hi := infinite_witness_transfer (k+2) (h _ (by omega))
  apply hi.mono
  intro m hm
  change m.descFactorial (k+2) ∣ m.centralBinom at hm
  change m.descFactorial (k+1) ∣ m.centralBinom
  rw [show k+2=(k+1)+1 by omega, Nat.descFactorial_succ] at hm
  exact (dvd_mul_left _ _).trans hm

private theorem pair_mod {u v d e M : ℕ} (hu : M ∣ u+d) (hv : M ∣ v+e) :
    u*v ≡ d*e [MOD M] := by
  have h1 : M ∣ u*v+d*v := by rw [← add_mul]; exact dvd_mul_of_dvd_left hu _
  have h2 : M ∣ d*e+d*v := by rw [← mul_add, add_comm e v]; exact dvd_mul_of_dvd_right hv _
  exact Nat.ModEq.add_right_cancel' (d*v) (h1.modEq_zero_nat.trans h2.zero_modEq_nat)

/-- Modulo each divisor of n+k+1, the doubled window has the fixed value (2k+1)!. -/
theorem window_congruence {n k M : ℕ} (h : M ∣ n+k+1) :
    block n k * numerator n k ≡ (2*k+1).factorial [MOD M] := by
  have hp (i : ℕ) (hi : i ∈ range k) :
      (n+i+1)*(2*(n+i)+1) ≡ (k-i)*(2*(k-i)+1) [MOD M] := by
    have hi := Finset.mem_range.mp hi
    apply pair_mod
    · rwa [show n+i+1+(k-i) = n+k+1 by omega]
    · rw [show 2*(n+i)+1+(2*(k-i)+1) = 2*(n+k+1) by omega]
      exact dvd_mul_of_dvd_right h _
  have hrec (r : ℕ) :
      2^r * (∏ i ∈ range r, (i+1)*(2*(i+1)+1)) = (2*r+1).factorial := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Finset.prod_range_succ,
        show 2*(r+1)+1 = (2*r+1+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ, ← ih]
      ring
  have hcomp : (∏ i ∈ range k, (k-i)*(2*(k-i)+1)) =
      ∏ i ∈ range k, (i+1)*(2*(i+1)+1) := by
    rw [← Finset.prod_range_reflect (fun i => (i+1)*(2*(i+1)+1)) k]
    apply Finset.prod_congr rfl
    intro i hi
    have hi := Finset.mem_range.mp hi
    rw [show k-1-i+1 = k-i by omega]
  have he : block n k * numerator n k = 2^k * ∏ i ∈ range k, (n+i+1)*(2*(n+i)+1) := by
    unfold block numerator oddBlock
    rw [Finset.prod_mul_distrib]
    ring
  rw [he, ← hrec, ← hcomp]
  exact (Nat.ModEq.prod hp).mul_left _

/-- On the residue class m = -1 modulo ((2k+1)!)², where m=n+k, the original
denominator multipliers agree exactly. -/
theorem progression_shortages {n k : ℕ} (hk : 0 < k)
    (hM : (2*k+1).factorial^2 ∣ n+k+1) :
    shortage ((n+k).factorial^2) (2*n).factorial =
      shortage ((n+k).descFactorial k) (n+k).centralBinom := by
  let F := (2*k+1).factorial
  have hF : 0 < F := Nat.factorial_pos _
  have hD := mul_pos (block_positive n k) (numerator_positive n k)
  have hC := Nat.centralBinom_pos (n+k)
  have hfc : F ∣ (n+k).centralBinom :=
    (dvd_pow_self F (by decide : 2 ≠ 0)).trans (hM.trans (Nat.succ_dvd_centralBinom (n+k)))
  have hcong := window_congruence hM
  have hr := (Nat.factorization_le_iff_dvd (shortage_positive (block_positive n k)).ne'
    (shortage_positive hD).ne').mpr (window_shortages n k).1
  rw [← block_desc]
  apply Nat.eq_of_factorization_eq (shortage_positive (pow_pos (Nat.factorial_pos _) 2)).ne'
    (shortage_positive (block_positive n k)).ne'
  intro p
  by_cases hp : p.Prime
  · by_cases hsmall : p ≤ 2*k
    · have hpf : p ∣ F := Nat.dvd_factorial hp.pos (by omega)
      have hge := (hp.dvd_iff_one_le_factorization hF.ne').mp hpf
      have hnext : p^(F.factorization p+1) ∣ F^2 := by
        apply (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hF.ne')).mpr
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        omega
      have hbound : (block n k * numerator n k).factorization p ≤ F.factorization p := by
        by_contra! hgt
        have hd := (hp.pow_dvd_iff_le_factorization hD.ne').mpr hgt
        have hh := (hp.pow_dvd_iff_le_factorization hF.ne').mp ((hcong.dvd_iff hnext).mp hd)
        omega
      have hCbound := (Nat.factorization_le_iff_dvd hF.ne' hC.ne').mpr hfc p
      have hzero : (shortage (block n k * numerator n k) (n+k).centralBinom).factorization p = 0 := by
        rw [shortage_valuation hD hC]
        omega
      have hle := hr p
      rw [factorial_shortage, hzero]
      omega
    · simpa only [block_desc] using valuation_equal_above hk hp (by omega) n
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The two witness tests are pointwise equivalent on the same arithmetic progression. -/
theorem progression_witness_iff {n k : ℕ} (hk : 0 < k)
    (hM : (2*k+1).factorial^2 ∣ n+k+1) :
    (n+k).factorial^2 ∣ (2*n).factorial ↔ (n+k).descFactorial k ∣ (n+k).centralBinom := by
  have hd : 0 < (n+k).descFactorial k := by rw [← block_desc]; exact block_positive n k
  have hs (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : a ∣ b ↔ shortage a b ∣ 1 := by
    simpa using (shortage_dvd_iff ha hb zero_lt_one).symm
  rw [hs _ _ (pow_pos (Nat.factorial_pos _) 2) (Nat.factorial_pos _),
    hs _ _ hd (Nat.centralBinom_pos _), progression_shortages hk hM]

end BinomialWindow.SharpCarry


namespace BinomialWindow.IntervalDigits

open Finset

def high (p d : ℕ) : ℕ := if p ≤ 2*d then 1 else 0

def digits (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1,n => high p (n%p) + digits p r (n/p)

def weight (p r n : ℕ) := 2^(r-digits p r n)

private theorem high_le_one (p d : ℕ) : high p d ≤ 1 := by unfold high; split <;> omega

theorem digits_le (p r n : ℕ) : digits p r n ≤ r := by
  induction r generalizing n with
  | zero => simp [digits]
  | succ r ih =>
    rw [digits]
    have := ih (n/p)
    have := high_le_one p (n%p)
    omega

theorem digits_sum (p r n : ℕ) :
    digits p r n = ∑ e ∈ range r, high p (n / p^e % p) := by
  induction r generalizing n with
  | zero => simp [digits]
  | succ r ih =>
    rw [digits, ih, Finset.sum_range_succ']
    simp [Nat.div_div_eq_div_mul, pow_succ', add_comm]

private theorem digit_mod {p a b r e : ℕ} (he : e < r) (h : a ≡ b [MOD p^r]) :
    a / p^e % p = b / p^e % p := by
  have hm := h.of_dvd (Nat.pow_dvd_pow p (show e+1 ≤ r by omega))
  change a % p^(e+1) = b % p^(e+1) at hm
  rw [pow_succ] at hm
  simpa only [Nat.mod_mul_right_div_self] using congrArg (fun x => x / p^e) hm

theorem digits_mod {p a b r : ℕ} (h : a ≡ b [MOD p^r]) :
    digits p r a = digits p r b := by
  rw [digits_sum, digits_sum]
  exact Finset.sum_congr rfl fun e he => congrArg (high p) (digit_mod (Finset.mem_range.mp he) h)

private theorem high_forces_carry (p e n : ℕ) :
    high p (n / p^e % p) ≤ SharpCarry.carry (p^(e+1)) n := by
  unfold high SharpCarry.carry
  split_ifs with h1 h2 h2
  all_goals try omega
  have h := Nat.mul_le_mul_left (p^e) h1
  rw [Nat.mod_pow_succ, pow_succ] at h2
  exfalso
  apply h2
  calc
    _ ≤ p^e*(2*(n / p^e % p)) := h
    _ = 2*(p^e*(n / p^e % p)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

theorem digits_le_central (p : ℕ) (hp : p.Prime) (r n : ℕ) :
    digits p r n ≤ n.centralBinom.factorization p := by
  let b := max r (Nat.log p (n+n)) + 1
  have hlog : Nat.log p (n+n) < b := by dsimp [b]; omega
  rw [digits_sum, Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  have hc : #{e ∈ Ico 1 b | p^e ≤ n%p^e+n%p^e} =
      ∑ e ∈ Ico 1 b, SharpCarry.carry (p^e) n := by
    simp only [SharpCarry.carry, two_mul, Finset.sum_boole, Nat.cast_id]
  rw [hc]
  calc
    _ ≤ ∑ e ∈ range r, SharpCarry.carry (p^(e+1)) n :=
      Finset.sum_le_sum fun e _ => high_forces_carry p e n
    _ = ∑ e ∈ Ico 1 (r+1), SharpCarry.carry (p^e) n := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp [add_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro e he
      have he := Finset.mem_Ico.mp he
      exact Finset.mem_Ico.mpr ⟨he.1,by dsimp [b]; omega⟩) (fun _ _ _ => Nat.zero_le _)

private theorem weight_succ (p r n : ℕ) :
    weight p (r+1) n = (if p ≤ 2*(n%p) then 1 else 2) * weight p r (n/p) := by
  have hd := digits_le p r (n/p)
  unfold weight
  rw [digits]
  by_cases h : p ≤ 2*(n%p)
  · simp [high, h, show r+1 - (1 + digits p r (n/p)) = r-digits p r (n/p) by omega]
  · simp only [high, ite_eq_right h, zero_add, show r+1-digits p r (n/p)=(r-digits p r (n/p))+1 by omega, pow_succ]
    exact mul_comm _ _

theorem sum_range_blocks (f : ℕ → ℕ) (a q : ℕ) :
    ∑ x ∈ range (a*q), f x = ∑ j ∈ range a, ∑ i ∈ range q, f (j*q+i) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private theorem sum_low_digit_weights (p : ℕ) :
    (∑ d ∈ range p, (if p ≤ 2*d then 1 else 2 : ℕ)) = p+(p+1)/2 := by
  let h := (p+1)/2
  have hh : h ≤ p := by dsimp [h]; omega
  have low : (∑ d ∈ range h, (if p ≤ 2*d then 1 else 2 : ℕ)) = 2*h := by
    calc
      _ = ∑ _ ∈ range h, 2 := by
        apply Finset.sum_congr rfl
        intro u hu
        have hu := Finset.mem_range.mp hu
        have hn : ¬ p ≤ 2*u := by dsimp [h] at hu; omega
        simp [hn]
      _ = _ := by simp [mul_comm]
  have upper : (∑ d ∈ range (p-h), (if p ≤ 2*(h+d) then 1 else 2 : ℕ)) = p-h := by
    calc
      _ = ∑ _ ∈ range (p-h), 1 := by
        apply Finset.sum_congr rfl
        intro u _
        have hn : p ≤ 2*(h+u) := by dsimp [h]; omega
        simp [hn]
      _ = _ := by simp
  have ht := Finset.sum_range_add (fun d => (if p ≤ 2*d then 1 else 2 : ℕ)) h (p-h)
  rw [show h+(p-h)=p by omega, low, upper] at ht
  rw [ht]
  dsimp [h] at *
  omega

/-- The exact weighted count of all strings of low p-adic digits. -/
theorem weight_sum (p r : ℕ) (hp : 0 < p) :
    ∑ x ∈ range (p^r), weight p r x = (p+(p+1)/2)^r := by
  induction r with
  | zero => simp [weight, digits]
  | succ r ih =>
    rw [pow_succ, sum_range_blocks]
    have hs (j : ℕ) : (∑ i ∈ range p, weight p (r+1) (j*p+i)) =
        (p+(p+1)/2) * weight p r j := by
      calc
        _ = ∑ i ∈ range p, (if p ≤ 2*i then 1 else 2) * weight p r j := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi := Finset.mem_range.mp hi
          rw [weight_succ, Nat.mul_comm j p, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mul_add_div hp,
            Nat.div_eq_of_lt hi, add_zero]
        _ = _ := by rw [← Finset.sum_mul, sum_low_digit_weights]
    simp only [hs]
    rw [← Finset.mul_sum, ih, pow_succ, mul_comm]

private theorem sum_full_period (f : ℕ → ℕ) (q : ℕ) (h : ∀ i, f (i+q) = f i) (a : ℕ) :
    (∑ i ∈ range q, f (a+i)) = ∑ i ∈ range q, f i := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := Finset.sum_range_succ (fun i => f (a+i)) q
    have h2 := Finset.sum_range_succ' (fun i => f (a+i)) q
    rw [h a, ih] at h1
    have h3 : (∑ x ∈ range q, f (a+(x+1))) = ∑ x ∈ range q, f (a+1+x) :=
      Finset.sum_congr rfl (fun i _ => by rw [show a+(i+1)=a+1+i by omega])
    rw [h3] at h2
    simp only [add_zero] at h2
    omega

/-- A prefix interval is bounded by whole residue periods, independently of its left endpoint. -/
theorem periodic_interval_bound (f : ℕ → ℕ) {q : ℕ} (hq : 0 < q) (hf : ∀ i, f (i+q) = f i)
    (a H : ℕ) :
    (∑ i ∈ range H, f (a+i)) ≤ (H/q+1) * ∑ i ∈ range q, f i := by
  have htop : H ≤ (H/q+1)*q := by
    have h := Nat.div_add_mod' H q
    have hh := Nat.mod_lt H hq
    rw [add_mul, one_mul]
    omega
  calc
    _ ≤ ∑ i ∈ range ((H/q+1)*q), f (a+i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htop) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ j ∈ range (H/q+1), ∑ i ∈ range q, f ((a+j*q)+i) := by
      rw [sum_range_blocks]
      simp only [Nat.add_assoc]
    _ = _ := by simp only [sum_full_period f q hf, Finset.sum_const, card_range, nsmul_eq_mul, Nat.cast_id]

/-- Markov's elementary counting bound for any interval and any low-carry threshold. -/
theorem few_carries (p : ℕ) (hp : p.Prime) (a H d B : ℕ) :
    #{i ∈ range H | (a+i).centralBinom.factorization p ≤ B} * 2^(d-B) ≤
      (H/p^d+1)*(p+(p+1)/2)^d := by
  let s := (range H).filter fun i => (a+i).centralBinom.factorization p ≤ B
  have hper (i : ℕ) : weight p d (i+p^d) = weight p d i := by
    unfold weight
    rw [digits_mod (show i+p^d ≡ i [MOD p^d] by simp [Nat.ModEq])]
  have hl : s.card * 2^(d-B) ≤ ∑ i ∈ s, weight p d (a+i) := by
    simpa only [nsmul_eq_mul, Nat.cast_id] using Finset.card_nsmul_le_sum s (fun i => weight p d (a+i)) (2^(d-B))
      (fun i hi => Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.sub_le_sub_left ((digits_le_central p hp d (a+i)).trans (Finset.mem_filter.mp hi).2) d))
  have hfull := periodic_interval_bound (weight p d) (pow_pos hp.pos _) hper a H
  rw [weight_sum p d hp.pos] at hfull
  exact hl.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.zero_le _)).trans hfull)

/-- A residue class contributes at most one point per full period plus one. -/
theorem multiples_in_interval (q : ℕ) (hq : 0 < q) (a H : ℕ) :
    #{i ∈ range H | q ∣ a+i} ≤ H/q+1 := by
  let f (i : ℕ) : ℕ := if q ∣ i then 1 else 0
  have hper (i : ℕ) : f (i+q) = f i := by
    have he : q ∣ i+q ↔ q ∣ i := (Nat.dvd_add_iff_left (dvd_refl q)).symm
    simp only [f,he]
  have hset : (range q).filter (fun i => q ∣ i) = {0} := by
    ext i
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hi, hd⟩
      by_contra! h
      exact (not_le_of_gt hi) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)
    · rintro rfl
      exact ⟨hq, dvd_zero _⟩
  have hs := periodic_interval_bound f hq hper a H
  simpa only [f, Finset.sum_boole, Nat.cast_id, hset, card_singleton, mul_one] using hs

end BinomialWindow.IntervalDigits


namespace BinomialWindow.IntervalDensity

open Finset IntervalDigits

private theorem block_upper {n k p : ℕ} (hk : 0 < k) (hp : p.Prime) :
    ∃ i ∈ range k, (block n k).factorization p ≤ (n+i+1).factorization p + k*k.factorial.factorization p := by
  obtain ⟨i, hi, hmax⟩ := (range k).exists_max_image (fun i => (n+i+1).factorization p)
    ⟨0, Finset.mem_range.mpr hk⟩
  refine ⟨i,hi,?_⟩
  have hv (j : ℕ) (hj : j ∈ range k) (hne : j ≠ i) :
      (n+j+1).factorization p ≤ k.factorial.factorization p := by
    let q := p^((n+j+1).factorization p)
    have ha : q ∣ n+j+1 := (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
    have hb : q ∣ n+i+1 := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (hmax j hj)
    have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero k)).mp
    rcases lt_or_gt_of_ne hne with h | h
    · have hd := Nat.dvd_sub hb ha
      rw [show n+i+1-(n+j+1) = i-j by omega] at hd
      exact hd.trans (Nat.dvd_factorial (by omega) (by omega))
    · have hd := Nat.dvd_sub ha hb
      rw [show n+j+1-(n+i+1) = j-i by omega] at hd
      exact hd.trans (Nat.dvd_factorial (by omega) (by omega))
  have hs : (∑ j ∈ range k, (n+j+1).factorization p) ≤
      ∑ j ∈ range k, ((if j=i then (n+i+1).factorization p else 0) + k.factorial.factorization p) := by
    apply Finset.sum_le_sum
    intro j hj
    by_cases h : j=i
    · simp [h]
    · simpa [h] using hv j hj h
  unfold block
  rw [Nat.factorization_prod (fun j _ => (show n+j+1 ≠ 0 by omega)), Finset.sum_apply']
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', hi, ite_true,
    Finset.sum_const, card_range, nsmul_eq_mul, Nat.cast_id] using hs

theorem local_split {k p : ℕ} (hk : 0 < k) (hp : p.Prime) (a H L : ℕ) :
    #{j ∈ range H | (a+j).centralBinom.factorization p < 2*(block (a+j) k).factorization p} ≤
    #{j ∈ range H | (a+j).centralBinom.factorization p ≤ 2*L} +
      k*(H/p^(L - k*k.factorial.factorization p)+1) := by
  let s := (range H).filter fun j => (a+j).centralBinom.factorization p ≤ 2*L
  let q := p^(L-k*k.factorial.factorization p)
  let S (i : ℕ) := (range H).filter fun j => q ∣ (a+i+1)+j
  have hs : (range H).filter (fun j => (a+j).centralBinom.factorization p < 2*(block (a+j) k).factorization p)
      ⊆ s ∪ (range k).biUnion S := by
    intro j hj
    obtain ⟨hj, hx⟩ := Finset.mem_filter.mp hj
    by_cases h : (a+j).centralBinom.factorization p ≤ 2*L
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,h⟩)
    · obtain ⟨i, hi, hv⟩ := block_upper (n := a+j) hk hp
      have hd : q ∣ a+j+i+1 := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
      rw [show a+j+i+1=(a+i+1)+j by omega] at hd
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hj,hd⟩⟩)
  have hq : 0 < q := pow_pos hp.pos _
  have hc : ((range k).biUnion S).card ≤ k*(H/q+1) := by
    calc
      _ ≤ ∑ i ∈ range k, (S i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ range k, (H/q+1) :=
        Finset.sum_le_sum fun i _ => multiples_in_interval q hq (a+i+1) H
      _ = _ := by simp
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hc s.card))

private theorem window_desc (n k : ℕ) : block n k = (n+k).descFactorial k := by
  have hb (j : ℕ) : n.factorial * block n j = (n+j).factorial := by
    induction j with
    | zero => simp [block]
    | succ j ih =>
      rw [show block n (j+1) = block n j * (n+j+1) from prod_range_succ _ _, ← mul_assoc, ih,
        show n+(j+1)=n+j+1 by omega, Nat.factorial_succ, mul_comm]
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n)
  rw [hb]
  simpa only [Nat.add_sub_cancel] using
    (Nat.factorial_mul_descFactorial (show k ≤ n+k by omega)).symm

private theorem denom_pos {d c : ℕ} (hd : 0 < d) : 0 < shortage d c :=
  Nat.div_pos (Nat.gcd_le_left c hd) (Nat.gcd_pos_of_pos_left c hd)

private theorem denom_valuation {d c : ℕ} (hd : 0 < d) (hc : 0 < c) (p : ℕ) :
    (shortage d c).factorization p = d.factorization p - c.factorization p := by
  rw [shortage, Nat.factorization_div (Nat.gcd_dvd_left d c), Nat.factorization_gcd hd.ne' hc.ne',
    Finsupp.tsub_apply, Finsupp.inf_apply]
  omega

def strong (n k : ℕ) := shortage ((n+k).factorial^2) (2*n).factorial
def weak (n k : ℕ) := shortage ((n+k).descFactorial k) (n+k).centralBinom

theorem witness_prime {n k : ℕ} (hk : 0 < k) (hm : strong n k ≠ weak n k) :
    ∃ p ∈ (range (2*k+1)).filter Nat.Prime,
      n.centralBinom.factorization p < 2*(block n k).factorization p := by
  by_contra! hf
  apply hm
  have hA : 0 < block n k := prod_pos fun _ _ => by omega
  have hO : 0 < oddBlock n k := prod_pos fun _ _ => by omega
  have hQ : 0 < numerator n k := mul_pos (by positivity) hO
  have hB := Nat.centralBinom_pos (n+k)
  have hC := Nat.centralBinom_pos n
  have hD : 0 < (n+k).descFactorial k := window_desc n k ▸ hA
  unfold strong weak
  apply Nat.eq_of_factorization_eq (denom_pos (pow_pos (Nat.factorial_pos _) 2)).ne' (denom_pos hD).ne'
  intro p
  by_cases hp : p.Prime
  · by_cases hle : p ≤ 2*k
    · have hx := hf p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩)
      have he := congrArg (fun x : ℕ => x.factorization p) (shift_identity n k)
      simp only [Nat.factorization_mul hA.ne' hB.ne', Nat.factorization_mul hQ.ne' hC.ne', Finsupp.add_apply] at he
      rw [SharpCarry.factorial_shortage, ← window_desc, denom_valuation (mul_pos hA hQ) hB,
        denom_valuation hA hB, Nat.factorization_mul hA.ne' hQ.ne', Finsupp.add_apply]
      omega
    · exact SharpCarry.valuation_equal_above hk hp (by omega) n
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Number of unequal denominator multipliers in the H consecutive arguments a,...,a+H-1. -/
def intervalCount (k a H : ℕ) : ℕ := #{i ∈ range H | strong (a+i) k ≠ weak (a+i) k}

end BinomialWindow.IntervalDensity


namespace BinomialWindow.IntervalDensity

open Finset IntervalDigits

/-- Reciprocal of the twelfth power of the one-digit upper bound on the weighted tail. -/
noncomputable def rateBase : ℝ := 2^10*(3/5:ℝ)^12

private theorem base_limits : 2 ≤ rateBase ∧ rateBase ≤ 3 := by norm_num [rateBase]

private theorem low_scaled_real {p : ℕ} (hp : p.Prime) (a H L : ℕ) (hl : p^(12*L) ≤ H)
    (b : ℝ) (hb : 0 ≤ b) (hbr : b ≤ rateBase) :
    (#{i ∈ range H | (a+i).centralBinom.factorization p ≤ 2*L} : ℝ) * b^L ≤ 2*H := by
  let f := p+(p+1)/2
  let q := p^(12*L)
  let X := #{i ∈ range H | (a+i).centralBinom.factorization p ≤ 2*L}
  have hp2 := hp.two_le
  have hf₀ : 3*f ≤ 5*p := by dsimp [f]; omega
  have hf : (f:ℝ) ≤ (5/3)*(p:ℝ) := by
    have h : 3*(f:ℝ) ≤ 5*(p:ℝ) := by exact_mod_cast hf₀
    linarith
  have hs : (f:ℝ)^12*b ≤ (2:ℝ)^10*(p:ℝ)^12 := by
    calc
      _ ≤ ((5/3:ℝ)*(p:ℝ))^12*rateBase :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hf _) hbr hb (by positivity)
      _ = _ := by unfold rateBase; ring
  have hsp := pow_le_pow_left₀ (by positivity : 0 ≤ (f:ℝ)^12*b) hs L
  simp only [mul_pow, ← pow_mul] at hsp
  have hlow := few_carries p hp a H (12*L) (2*L)
  change X*2^(12*L-2*L) ≤ (H/q+1)*f^(12*L) at hlow
  rw [show 12*L-2*L=10*L by omega] at hlow
  have hcast : (X:ℝ)*(2:ℝ)^(10*L) ≤ ((H/q+1:ℕ):ℝ)*(f:ℝ)^(12*L) := by exact_mod_cast hlow
  have haux : (X:ℝ)*b^L ≤ ((H/q+1:ℕ):ℝ)*(q:ℝ) := by
    apply le_of_mul_le_mul_right (a := (2:ℝ)^(10*L))
    · calc
        _ = ((X:ℝ)*(2:ℝ)^(10*L))*b^L := by ring
        _ ≤ (((H/q+1:ℕ):ℝ)*(f:ℝ)^(12*L))*b^L :=
          mul_le_mul_of_nonneg_right hcast (pow_nonneg hb _)
        _ = ((H/q+1:ℕ):ℝ)*((f:ℝ)^(12*L)*b^L) := by ring
        _ ≤ ((H/q+1:ℕ):ℝ)*((2:ℝ)^(10*L)*(p:ℝ)^(12*L)) :=
          mul_le_mul_of_nonneg_left hsp (by positivity)
        _ = _ := by dsimp [q]; push_cast; ring
    · positivity
  have hquo : (H/q+1)*q ≤ 2*H := by
    have hd := Nat.div_mul_le_self H q
    change q ≤ H at hl
    rw [add_mul,one_mul]
    omega
  exact haux.trans (by exact_mod_cast hquo)

private theorem local_scaled_real {k p : ℕ} (hk : 0 < k) (hp : p.Prime) (a H L : ℕ)
    (hl : p^(12*L) ≤ H) (b : ℝ) (hb : 1 ≤ b) (hbr : b ≤ rateBase) (hbp : b ≤ (p:ℝ)) :
    (#{j ∈ range H | (a+j).centralBinom.factorization p < 2*(block (a+j) k).factorization p} : ℝ)*b^L ≤
      (2+k*((3:ℝ)^(k*k.factorial.factorization p)+1))*H := by
  let c := k*k.factorial.factorization p
  let q := p^(L-c)
  have hb0 : 0 ≤ b := by linarith
  have hbase : b^L ≤ (3:ℝ)^c*(q:ℝ) := by
    calc
      _ ≤ b^(c+(L-c)) := pow_le_pow_right₀ hb (by omega)
      _ = b^c*b^(L-c) := pow_add _ _ _
      _ ≤ (3:ℝ)^c*(p:ℝ)^(L-c) :=
        mul_le_mul (pow_le_pow_left₀ hb0 (hbr.trans base_limits.2) _) (pow_le_pow_left₀ hb0 hbp _)
          (pow_nonneg hb0 _) (by positivity)
      _ = _ := by dsimp [q]; push_cast; rfl
  have hpl : p^L ≤ H := (Nat.pow_le_pow_right hp.pos (by omega : L ≤ 12*L)).trans hl
  have hsmall : b^L ≤ (H:ℝ) := (pow_le_pow_left₀ hb0 hbp _).trans (by exact_mod_cast hpl)
  have hdiv : ((H/q:ℕ):ℝ)*(q:ℝ) ≤ H := by exact_mod_cast Nat.div_mul_le_self H q
  have htail : ((H/q+1:ℕ):ℝ)*b^L ≤ (H:ℝ)*((3:ℝ)^c+1) := by
    push_cast
    calc
      _ = ((H/q:ℕ):ℝ)*b^L+b^L := by ring
      _ ≤ ((H/q:ℕ):ℝ)*((3:ℝ)^c*(q:ℝ))+(H:ℝ) := add_le_add
        (mul_le_mul_of_nonneg_left hbase (by positivity)) hsmall
      _ = (((H/q:ℕ):ℝ)*(q:ℝ))*(3:ℝ)^c+(H:ℝ) := by ring
      _ ≤ (H:ℝ)*(3:ℝ)^c+(H:ℝ) := by gcongr
      _ = _ := by ring
  have hm := local_split hk hp a H L
  let X := #{j ∈ range H | (a+j).centralBinom.factorization p < 2*(block (a+j) k).factorization p}
  let Y := #{i ∈ range H | (a+i).centralBinom.factorization p ≤ 2*L}
  have hc : (X:ℝ) ≤ (Y:ℝ)+(k:ℝ)*((H/q+1:ℕ):ℝ) := by exact_mod_cast hm
  have hlow := low_scaled_real hp a H L hl b hb0 hbr
  change (Y:ℝ)*b^L ≤ 2*(H:ℝ) at hlow
  change (X:ℝ)*b^L ≤ _
  calc
    _ ≤ ((Y:ℝ)+(k:ℝ)*((H/q+1:ℕ):ℝ))*b^L := mul_le_mul_of_nonneg_right hc (pow_nonneg hb0 _)
    _ = (Y:ℝ)*b^L+(k:ℝ)*(((H/q+1:ℕ):ℝ)*b^L) := by ring
    _ ≤ 2*(H:ℝ)+(k:ℝ)*((H:ℝ)*((3:ℝ)^c+1)) := add_le_add hlow (mul_le_mul_of_nonneg_left htail (by positivity))
    _ = _ := by dsimp [c]; ring

private theorem floor_scale (p H : ℕ) (hp : 1 < p) (hH : 0 < H)
    (b e : ℝ) (hb : 1 < b) (he : 0 < e) (hemu : e ≤ Real.log b/(12*Real.log (p:ℝ))) :
    (H:ℝ)^e ≤ b*b^(Nat.log p H/12) := by
  let L := Nat.log p H/12
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hpL : Real.log (p:ℝ) ≠ 0 := (Real.log_pos hp').ne'
  have hb0 : 0 < b := by linarith
  have hbL := Real.log_pos hb
  have hbig : H < p^(12*(L+1)) := Nat.lt_pow_of_log_lt hp (by dsimp [L]; omega)
  have hH' : (H:ℝ) < (p:ℝ)^(12*(L+1)) := by exact_mod_cast hbig
  let g := Real.log b/(12*Real.log (p:ℝ))
  have hg : 0 < g := he.trans_le hemu
  have hbase : (p:ℝ)^(Real.log b / Real.log (p:ℝ)) = b := by
    rw [Real.rpow_def_of_pos hp0, show Real.log (p:ℝ)*(Real.log b/Real.log (p:ℝ))=Real.log b by
      field_simp [hpL], Real.exp_log hb0]
  have hge : ((p:ℝ)^(12*(L+1)))^g = b^(L+1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    have heq : ((12*(L+1):ℕ):ℝ)*g = (Real.log b/Real.log (p:ℝ))*((L+1:ℕ):ℝ) := by
      dsimp [g]
      push_cast
      field_simp [hpL]
    rw [heq, Real.rpow_mul hp0.le, hbase, Real.rpow_natCast]
  calc
    _ ≤ (H:ℝ)^g := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ H by omega)) hemu
    _ ≤ ((p:ℝ)^(12*(L+1)))^g := (Real.rpow_lt_rpow (by positivity) hH' hg).le
    _ = _ := by rw [hge, pow_succ, mul_comm]

/-- Explicit exponent for the full weighted proof. -/
noncomputable def savingExponent (k : ℕ) : ℝ := min (1/12) (Real.log rateBase/(12*Real.log (2*k)))

theorem savingExponent_pos {k : ℕ} (hk : 0 < k) : 0 < savingExponent k := by
  have hb : 1 < rateBase := by have := base_limits.1; linarith
  have h : 1 < 2*(k:ℝ) := by exact_mod_cast (show 1<2*k by omega)
  exact lt_min (by norm_num) (div_pos (Real.log_pos hb) (mul_pos (by norm_num) (Real.log_pos h)))

/-- Uniform power saving for the squared and first-power clearing denominators. -/
theorem uniform_interval_bound (k : ℕ) (hk : 0 < k) (a H : ℕ) (hH : 0 < H) :
    (intervalCount k a H : ℝ) ≤
      (∑ p ∈ (range (2*k+1)).filter Nat.Prime, (3:ℝ)*(2+k*((3:ℝ)^(k*k.factorial.factorization p)+1))) *
        (H:ℝ)^(1-savingExponent k) := by
  let ps := (range (2*k+1)).filter Nat.Prime
  let s (p : ℕ) := (range H).filter fun j =>
    (a+j).centralBinom.factorization p < 2*(block (a+j) k).factorization p
  have hsub : (range H).filter (fun i => strong (a+i) k ≠ weak (a+i) k) ⊆ ps.biUnion s := by
    intro j hj
    obtain ⟨hj, hh⟩ := Finset.mem_filter.mp hj
    obtain ⟨p,hp,hbad⟩ := witness_prime hk hh
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hj,hbad⟩⟩
  have hcard : intervalCount k a H ≤ ∑ p ∈ ps, (s p).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hHR : 0 < (H:ℝ) := by exact_mod_cast hH
  have hpow : (H:ℝ)^(1-savingExponent k)*(H:ℝ)^(savingExponent k) = H := by
    rw [← Real.rpow_add hHR, sub_add_cancel, Real.rpow_one]
  have hlocal (p : ℕ) (hp : p ∈ ps) : ((s p).card:ℝ)*(H:ℝ)^(savingExponent k) ≤
      (3:ℝ)*(2+k*((3:ℝ)^(k*k.factorial.factorization p)+1))*H := by
    obtain ⟨hp',hprime⟩ := Finset.mem_filter.mp hp
    have hpk : p ≤ 2*k := by have := Finset.mem_range.mp hp'; omega
    have hp2 := hprime.two_le
    let L := Nat.log p H/12
    let b : ℝ := if p=2 then 2 else rateBase
    have br : b ≤ rateBase := by dsimp [b]; split <;> first | exact base_limits.1 | rfl
    have b1 : 1 < b := by dsimp [b]; split <;> have := base_limits.1 <;> linarith
    have b3 : b ≤ 3 := br.trans base_limits.2
    have bp : b ≤ (p:ℝ) := by
      dsimp [b]
      split_ifs with he
      · simp [he]
      · have h : 3 ≤ p := by omega
        exact base_limits.2.trans (by exact_mod_cast h)
    have es : savingExponent k ≤ Real.log b/(12*Real.log (p:ℝ)) := by
      by_cases he : p = 2
      · subst p
        have hb : b=2 := by simp [b]
        rw [hb]
        have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
        have ht : Real.log 2/(12*Real.log 2)=1/12 := by field_simp
        change savingExponent k ≤ Real.log 2/(12*Real.log 2)
        rw [ht, savingExponent]
        exact min_le_left _ _
      · have hb : b=rateBase := by simp [b,he]
        rw [hb, savingExponent]
        apply (min_le_right (1/12:ℝ) _).trans
        have hp0 : 1 < (p:ℝ) := by exact_mod_cast hprime.one_lt
        have hpp : (p:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hpk
        refine div_le_div_of_nonneg_left ?_ (mul_pos (by norm_num) (Real.log_pos hp0)) ?_
        · exact Real.log_nonneg (by have := base_limits.1; linarith)
        · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hpp) (by norm_num)
    have hl : p^(12*L) ≤ H := (Nat.pow_le_pow_right hprime.pos
      (show 12*L ≤ Nat.log p H by dsimp [L]; omega)).trans (Nat.pow_log_le_self _ hH.ne')
    have hscale := floor_scale p H hprime.one_lt hH b (savingExponent k) b1 (savingExponent_pos hk) es
    have hcount := local_scaled_real hk hprime a H L hl b b1.le br bp
    change ((s p).card:ℝ)*b^L ≤ _ at hcount
    change (H:ℝ)^(savingExponent k) ≤ b*b^L at hscale
    calc
      _ ≤ ((s p).card:ℝ)*(b*b^L) := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = b*(((s p).card:ℝ)*b^L) := by ring
      _ ≤ 3*((2+k*((3:ℝ)^(k*k.factorial.factorization p)+1))*H) :=
        mul_le_mul b3 hcount (by positivity) (by norm_num)
      _ = _ := by ring
  let C := ∑ p ∈ ps, (3:ℝ)*(2+k*((3:ℝ)^(k*k.factorial.factorization p)+1))
  have hi : (intervalCount k a H:ℝ) ≤ ∑ p ∈ ps, ((s p).card:ℝ) := by exact_mod_cast hcard
  have htot : (intervalCount k a H:ℝ)*(H:ℝ)^(savingExponent k) ≤ C*(H:ℝ) := by
    calc
      _ ≤ (∑ p ∈ ps, ((s p).card:ℝ))*(H:ℝ)^(savingExponent k) :=
        mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hHR.le _)
      _ = _ := Finset.sum_mul _ _ _
      _ ≤ ∑ p ∈ ps, ((3:ℝ)*(2+k*((3:ℝ)^(k*k.factorial.factorization p)+1)))*(H:ℝ) :=
        Finset.sum_le_sum hlocal
      _ = _ := (Finset.sum_mul _ _ _).symm
  apply le_of_mul_le_mul_right (a := (H:ℝ)^(savingExponent k))
  · change _ ≤ (C*(H:ℝ)^(1-savingExponent k))*(H:ℝ)^(savingExponent k)
    rwa [mul_assoc C _ _,hpow]
  · exact Real.rpow_pos_of_pos hHR _

theorem savingExponent_eq (k : ℕ) (hk : 0<k) :
    savingExponent k = min (1/12) ((Real.log (6/5)-Real.log 2/6)/Real.log (2*k)) := by
  have hkl : Real.log (2*(k:ℝ)) ≠ 0 := (Real.log_pos
    (by exact_mod_cast (show 1 < 2*k by omega))).ne'
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl : Real.log rateBase = 12*Real.log (6/5)-2*Real.log 2 := by
    unfold rateBase
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num), h6]
    ring
  rw [savingExponent, hl]
  congr 1
  field_simp [hkl]
  ring

end BinomialWindow.IntervalDensity

namespace BinomialWindow.BinaryDisagreement

open Finset IntervalDensity

private def ones (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private theorem central_ones (n : ℕ) : n.centralBinom.factorization 2 = ones n := by
  have h := congrArg (fun x : ℕ => x.factorization 2) (central_factorial n)
  simp only [Nat.factorization_mul (pow_ne_zero 2 (Nat.factorial_ne_zero _))
    (Nat.centralBinom_pos _).ne', Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul, Nat.factorization_factorial_mul Nat.prime_two] at h
  have hL := Nat.sub_one_mul_factorization_factorial (n:=n) Nat.prime_two
  have hle := Nat.digit_sum_le 2 n
  simp only [Nat.reduceSub, one_mul] at hL
  unfold ones
  omega

private theorem ones_glue {x y r : ℕ} (hx : x < 2^r) (hy : 0 < y) :
    ones (x+2^r*y) = ones x+ones y := by
  let d := (Nat.digits 2 x).length
  have hd : d ≤ r := (Nat.digits_length_le_iff (by decide) x).mpr hx
  have h := Nat.digits_append_zeroes_append_digits (b:=2) (k:=r-d) (m:=y) (n:=x) (by decide) hy
  rw [show (Nat.digits 2 x).length+(r-d)=r by change d+(r-d)=r; omega] at h
  simpa [ones] using (congrArg List.sum h).symm

/-- At 2, the two clearing multipliers differ exactly when the binomial valuation is too small. -/
theorem two_diff_iff {n k : ℕ} (hk : 0<k) :
    (strong n k).factorization 2 ≠ (weak n k).factorization 2 ↔
      (n+k).centralBinom.factorization 2 < (block n k).factorization 2+k := by
  rw [strong, weak, SharpCarry.factorial_shortage, ← block_desc, shortage_v (mul_pos (block_pos _ _)
    (numerator_pos _ _)) (Nat.centralBinom_pos _), shortage_v (block_pos _ _) (Nat.centralBinom_pos _),
    Nat.factorization_mul (block_pos _ _).ne' (numerator_pos _ _).ne', Finsupp.add_apply, SharpCarry.numerator_two]
  omega

private def mark (m : ℕ) : ℕ := if ones m ≤ m.factorization 2 then 1 else 0

private theorem one_iff (n : ℕ) : strong n 1 ≠ weak n 1 ↔ ones (n+1) ≤ (n+1).factorization 2 := by
  have ht := two_diff_iff (n:=n) (k:=1) (by decide)
  rw [central_ones] at ht
  have ha : block n 1=n+1 := by simp [block]
  rw [ha] at ht
  constructor
  · intro h
    by_contra! hbad
    apply h
    apply Nat.eq_of_factorization_eq (shortage_pos (pow_pos (Nat.factorial_pos _) 2)).ne'
      (shortage_pos (show 0<(n+1).descFactorial 1 by simp)).ne'
    intro p
    by_cases h2 : p=2
    · subst p
      by_contra hneq
      have := ht.mp hneq
      omega
    · by_cases hp : p.Prime
      · exact SharpCarry.valuation_equal_above (by decide : 0<1) hp (by have := hp.two_le; omega) n
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro h he
    exact ht.mpr (by omega) (congrArg (fun x : ℕ => x.factorization 2) he)

private theorem mark_zero : mark 0 = 1 := by decide +kernel

private theorem mark_pow {r : ℕ} (hr : 0<r) : mark (2^r) = 1 := by
  have hg := ones_glue (x:=0) (y:=1) (r:=r) (pow_pos (by decide) _) (by decide)
  have h : ones (2^r)=1 := by simpa only [zero_add,mul_one,show ones 0=0 by decide,show ones 1=1 by decide] using hg
  simp only [mark,h,Nat.factorization_pow_self Nat.prime_two,ite_eq_left (by omega : 1≤r)]

private theorem mark_odd (j : ℕ) : mark (2*j+1) = 0 := by
  have h := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.centralBinom_pos (2*j+1)).ne').mp
    (Nat.two_dvd_centralBinom_of_one_le (by omega : 0<2*j+1))
  rw [central_ones] at h
  have hv : (2*j+1).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  simp only [mark,hv,ite_eq_right (by omega : ¬ ones (2*j+1) ≤ 0)]

private theorem val_prefix {r j : ℕ} (a : ℕ) (hj : j<2^r) (hpos : 0<j) :
    (2^r*a+j).factorization 2 = j.factorization 2 := by
  let e := j.factorization 2
  have hd : 2^e ∣ j := (Nat.prime_two.pow_dvd_iff_le_factorization hpos.ne').mpr le_rfl
  have he : e<r := by
    by_contra! h
    exact (not_le_of_gt hj) ((Nat.pow_le_pow_right (by decide : 0<2) h).trans (Nat.le_of_dvd hpos hd))
  have hs : 2^r*a+j ≠ 0 := by omega
  have hpower (t : ℕ) (ht : t ≤ r) : 2^t ∣ 2^r*a := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ht) a
  have hl := (Nat.prime_two.pow_dvd_iff_le_factorization hs).mp (Nat.dvd_add (hpower e he.le) hd)
  apply le_antisymm _ hl
  by_contra! h
  have hd' : 2^(e+1) ∣ 2^r*a+j := (Nat.prime_two.pow_dvd_iff_le_factorization hs).mpr h
  have h' := (Nat.prime_two.pow_dvd_iff_le_factorization hpos.ne').mp
    ((Nat.dvd_add_iff_right (hpower (e+1) (by omega))).mpr hd')
  change e+1≤e at h'
  omega

private theorem mark_upper_even {r j : ℕ} (hj : j<2^r) : mark (2^(r+1)+2*j)=mark j := by
  by_cases hz : j=0
  · simpa only [hz,mul_zero,add_zero,mark_zero] using (mark_pow (show 0<r+1 by omega))
  have hpos : 0<j := Nat.pos_of_ne_zero hz
  have hzero : ones 0=0 := by decide
  have hone : ones 1=1 := by decide
  have hbin := ones_glue (x:=j) (y:=1) (r:=r) hj (by decide)
  have hdouble := ones_glue (x:=0) (r:=1) (y:=2^r+j) (by decide) (by omega)
  rw [mul_one,add_comm j] at hbin
  simp only [zero_add,pow_one,hzero] at hdouble
  have hs : 2^(r+1)+2*j=2*(2^r+j) := by ring
  have hs1 : ones (2^(r+1)+2*j)=ones j+1 := by rw [hs,hdouble,hbin,hone]
  have hv : (2^(r+1)+2*j).factorization 2=1+j.factorization 2 := by
    rw [hs,Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
      Nat.prime_two.factorization_self, show (2^r+j).factorization 2=j.factorization 2 by simpa only [mul_one] using val_prefix 1 hj hpos]
  have hc : ones j+1 ≤ 1+j.factorization 2 ↔ ones j ≤ j.factorization 2 := by omega
  simp only [mark,hs1,hv,hc]

private def count (r : ℕ) := ∑ m ∈ range (2^r), mark m

private theorem count_rec (r : ℕ) : count (r+2)=count (r+1)+count r := by
  unfold count
  rw [show 2^(r+2)=2^(r+1)+2^(r+1) by ring, Finset.sum_range_add]
  apply congrArg (_+·)
  calc
    _ = ∑ j ∈ range (2^r), ∑ i ∈ range 2, mark (2^(r+1)+(j*2+i)) := by
      apply (IntervalDigits.sum_range_blocks (fun j => mark (2^(r+1)+j)) (2^r) 2)
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      simp only [sum_range_succ,sum_range_zero,zero_add,add_zero]
      rw [show 2^(r+1)+(j*2+1) = 2*(2^r+j)+1 by ring,mark_odd,add_zero,
        show j*2=2*j by omega,mark_upper_even (mem_range.mp hj)]

private theorem count_fib (r : ℕ) : count r=Nat.fib (r+1) := by
  induction r using Nat.twoStepInduction with
  | zero => decide +kernel
  | one => decide +kernel
  | more r ih1 ih2 =>
    rw [count_rec, ih1, ih2]
    exact (add_comm _ _).trans (Nat.fib_add_two (n:=r+1)).symm

/-- The exact disagreement count at window length one on every nontrivial dyadic prefix. -/
theorem unit_dyadic_fibonacci (r : ℕ) (hr : 0<r) :
    intervalCount 1 0 (2^r)=Nat.fib (r+1) := by
  have hshift (n : ℕ) : (if strong n 1 ≠ weak n 1 then 1 else 0 : ℕ) = mark (n+1) := by
    simp only [mark,one_iff]
  have he : intervalCount 1 0 (2^r)=∑ n ∈ range (2^r), mark (n+1) := by
    calc
      _ = ∑ n ∈ range (2^r), (if strong n 1 ≠ weak n 1 then 1 else 0 : ℕ) := by
        simp only [intervalCount,Finset.sum_boole,Nat.cast_id,zero_add]
      _ = _ := Finset.sum_congr rfl fun n _ => hshift n
  rw [he, ← count_fib, count]
  have ha := Finset.sum_range_succ mark (2^r)
  have hb := Finset.sum_range_succ' mark (2^r)
  rw [mark_pow hr] at ha
  rw [mark_zero] at hb
  omega

private theorem scaled_disagreement {k l m : ℕ} (hk : 0<k) (hl : k-1<2^l) (hm : 0 < m)
    (hgood : ones m ≤ m.factorization 2) : strong (2^l*m-1) k ≠ weak (2^l*m-1) k := by
  let n := 2^l*m-1
  have hprod : 0<2^l*m := mul_pos (pow_pos (by decide) _) hm
  have he : n+1=2^l*m := by dsimp [n]; omega
  have hd : 2^l*m ∣ block n k := by
    rw [← he]
    simpa only [block,add_zero] using (Finset.dvd_prod_of_mem (fun i => n+i+1) (mem_range.mpr hk : 0∈range k))
  have hv := (Nat.factorization_le_iff_dvd hprod.ne' (block_pos n k).ne').mpr hd 2
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hm.ne', Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two] at hv
  have hx : n+k = (k-1)+2^l*m := by dsimp [n]; omega
  have hsum := ones_glue hl hm
  have hle := Nat.digit_sum_le 2 (k-1)
  change ones (k-1) ≤ k-1 at hle
  have hbad : (n+k).centralBinom.factorization 2 < (block n k).factorization 2+k := by
    rw [central_ones,hx,hsum]
    omega
  intro h
  exact (two_diff_iff hk).mpr hbad (congrArg (fun x : ℕ => x.factorization 2) h)

/-- Every fixed window contains at least Fibonacci many disagreements on its dyadic prefixes. -/
theorem dyadic_fibonacci_lower (k l r : ℕ) (hk : 0<k) (hl : k-1<2^l) (hr : 0<r) :
    Nat.fib (r+1) ≤ intervalCount k 0 (2^(r+l)) := by
  rw [← unit_dyadic_fibonacci r hr]
  unfold intervalCount
  apply Finset.card_le_card_of_injOn (fun n => 2^l*(n+1)-1)
  · intro n hn
    obtain ⟨hn,hbad⟩ := mem_filter.mp hn
    have hj := mem_range.mp hn
    simp only [zero_add] at hbad
    have hprod : 0<2^l*(n+1) := by positivity
    have hle : 2^l*(n+1) ≤ 2^l*2^r := Nat.mul_le_mul_left _ (by omega)
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,?_⟩
    · change 2^l*(n+1)-1 < 2^(r+l)
      rw [pow_add,mul_comm (2^r)]
      omega
    · simpa only [zero_add] using scaled_disagreement hk hl (show 0<n+1 by omega) ((one_iff n).mp hbad)
  · intro n _ j _ h
    have hpos : 0<2^l := by positivity
    have hn : 1 ≤ 2^l*(n+1) := Nat.mul_pos hpos (Nat.succ_pos n)
    have hj : 1 ≤ 2^l*(j+1) := Nat.mul_pos hpos (Nat.succ_pos j)
    change 2^l*(n+1)-1=2^l*(j+1)-1 at h
    have he := congrArg (fun z : ℕ => z+1) h
    change 2^l*(n+1)-1+1=2^l*(j+1)-1+1 at he
    rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hj] at he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hpos he)

private theorem fib_lower (r : ℕ) : Real.goldenRatio^r ≤ (Nat.fib (r+2) : ℝ) := by
  induction r using Nat.twoStepInduction with
  | zero => norm_num [Nat.fib]
  | one => simpa only [pow_one,show Nat.fib (1+2)=2 by decide,Nat.cast_ofNat] using Real.goldenRatio_lt_two.le
  | more r ih1 ih2 =>
    have h := Real.goldenRatio_pow_sub_goldenRatio_pow r
    rw [Nat.fib_add_two (n:=r+2),Nat.cast_add]
    change Real.goldenRatio^(r+2) ≤ (Nat.fib (r+2):ℝ)+(Nat.fib (r+1+2):ℝ)
    linarith

/-- Prefixes of every sufficiently large length have a uniform-in-length lower bound. -/
theorem prefix_power_lower (k l H : ℕ) (hk : 0 < k) (hl : k-1 < 2^l) (hH : 2^(l+1) ≤ H) :
    (H:ℝ)^(Real.log Real.goldenRatio/Real.log 2) ≤
      Real.goldenRatio^(l+2)*(intervalCount k 0 H:ℝ) := by
  let d := Nat.log 2 H
  have hposH : 0<H := (pow_pos (by decide) _).trans_le hH
  have hd : l+1 ≤ d := (Nat.le_log_iff_pow_le (by decide) hposH.ne').mpr hH
  let r := d-l
  have hr : 0<r := by dsimp [r]; omega
  have he : r+l=d := by dsimp [r]; omega
  have hshort : 2^(r+l) ≤ H := by rw [he]; exact Nat.pow_log_le_self _ hposH.ne'
  have hmon : intervalCount k 0 (2^(r+l)) ≤ intervalCount k 0 H :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hshort))
  have hcount : Nat.fib (r+1) ≤ intervalCount k 0 H := (dyadic_fibonacci_lower k l r hk hl hr).trans hmon
  have hg := fib_lower (r-1)
  rw [show r-1+2=r+1 by omega] at hg
  have hbig : H < 2^(d+1) := Nat.lt_pow_of_log_lt (by decide) (by dsimp [d]; omega)
  let A := Real.log Real.goldenRatio/Real.log 2
  have hA : 0<A := div_pos (Real.log_pos Real.one_lt_goldenRatio) (Real.log_pos (by norm_num))
  have h2 : (2:ℝ)^A = Real.goldenRatio := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    dsimp [A]
    rw [show Real.log 2*(Real.log Real.goldenRatio/Real.log 2)=Real.log Real.goldenRatio by
      field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))],Real.exp_log Real.goldenRatio_pos]
  have hpow : ((2:ℝ)^(d+1))^A=Real.goldenRatio^(d+1) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),mul_comm,Real.rpow_mul (by norm_num),h2,Real.rpow_natCast]
  calc
    _ ≤ ((2:ℝ)^(d+1))^A := (Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hbig) hA).le
    _ = Real.goldenRatio^(l+2)*Real.goldenRatio^(r-1) := by
      rw [hpow,← pow_add,show l+2+(r-1)=d+1 by omega]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg.trans (by exact_mod_cast hcount)) (pow_nonneg Real.goldenRatio_pos.le _)

private theorem mark_remainder (m r : ℕ) : mark m ≤ mark (m%2^r) := by
  have hq : 0<2^r := by positivity
  have hj := Nat.mod_lt m hq
  by_cases hz : m%2^r=0
  · rw [hz,mark_zero]
    unfold mark
    split <;> omega
  by_cases hy : m/2^r=0
  · have he := Nat.mod_add_div m (2^r)
    rw [hy,mul_zero,add_zero] at he
    rw [he]
  have hs := ones_glue (r:=r) hj (Nat.pos_of_ne_zero hy)
  rw [Nat.mod_add_div] at hs
  have hv := val_prefix (m/2^r) hj (Nat.pos_of_ne_zero hz)
  rw [add_comm (2^r*(m/2^r)),Nat.mod_add_div] at hv
  unfold mark
  split_ifs <;> omega

private theorem count_as_sum (a H : ℕ) : intervalCount 1 a H=∑ i ∈ range H, mark (a+1+i) := by
  calc
    _ = ∑ i ∈ range H, (if strong (a+i) 1 ≠ weak (a+i) 1 then 1 else 0 : ℕ) := by
      simp only [intervalCount,Finset.sum_boole,Nat.cast_id]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      simp only [mark,one_iff,show a+1+i=a+i+1 by omega]

/-- No translated interval of dyadic length has more disagreements than the initial one for r ≥ 1. -/
theorem unit_dyadic_upper (a r : ℕ) : intervalCount 1 a (2^r) ≤ Nat.fib (r+1) := by
  rw [count_as_sum,← count_fib,count]
  let f (m : ℕ) := mark (m%2^r)
  have hp (i : ℕ) : f (i+2^r)=f i := by simp [f]
  calc
    _ ≤ ∑ i ∈ range (2^r), f (a+1+i) := Finset.sum_le_sum fun i _ => mark_remainder (a+1+i) r
    _ = ∑ i ∈ range (2^r), f i := IntervalDigits.sum_full_period f (2^r) hp (a+1)
    _ = _ := Finset.sum_congr rfl fun i hi => by simp [f,Nat.mod_eq_of_lt (mem_range.mp hi)]

private theorem fib_upper (r : ℕ) : (Nat.fib (r+1) : ℝ) ≤ Real.goldenRatio^r := by
  induction r using Nat.twoStepInduction with
  | zero => norm_num [Nat.fib]
  | one => simpa only [pow_one,show Nat.fib (1+1)=1 by decide,Nat.cast_one] using Real.one_lt_goldenRatio.le
  | more r ih1 ih2 =>
    have h := Real.goldenRatio_pow_sub_goldenRatio_pow r
    rw [show r+2+1=(r+1)+2 by omega,Nat.fib_add_two (n:=r+1),Nat.cast_add]
    linarith

/-- Sharp growth exponent for the maximum unit-window disagreement count over all initial points. -/
theorem unit_interval_power_upper (a H : ℕ) (hH : 0<H) :
    (intervalCount 1 a H:ℝ) ≤ Real.goldenRatio*(H:ℝ)^(Real.log Real.goldenRatio / Real.log 2) := by
  let r := Nat.log 2 H
  have hlt : H<2^(r+1) := Nat.lt_pow_of_log_lt (by decide) (by dsimp [r]; omega)
  have hlow : 2^r ≤ H := Nat.pow_log_le_self 2 hH.ne'
  have hmon : intervalCount 1 a H ≤ intervalCount 1 a (2^(r+1)) :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hlt.le))
  have hcount := hmon.trans (unit_dyadic_upper a (r+1))
  have hf := fib_upper (r+1)
  let A := Real.log Real.goldenRatio/Real.log 2
  have hA : 0<A := div_pos (Real.log_pos Real.one_lt_goldenRatio) (Real.log_pos (by norm_num))
  have h2 : (2:ℝ)^A = Real.goldenRatio := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    dsimp [A]
    rw [show Real.log 2*(Real.log Real.goldenRatio/Real.log 2)=Real.log Real.goldenRatio by
      field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))],Real.exp_log Real.goldenRatio_pos]
  have hpow : Real.goldenRatio^r ≤ (H:ℝ)^A := by
    have hle : ((2:ℝ)^r)^A ≤ (H:ℝ)^A := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlow) hA.le
    rwa [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),mul_comm,Real.rpow_mul (by norm_num),h2,Real.rpow_natCast] at hle
  calc
    _ ≤ (Nat.fib (r+1+1):ℝ) := by exact_mod_cast hcount
    _ ≤ Real.goldenRatio^(r+1) := hf
    _ = Real.goldenRatio*Real.goldenRatio^r := pow_succ' _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow Real.goldenRatio_pos.le

end BinomialWindow.BinaryDisagreement

namespace BinomialWindow.OddPrimeDisagreement

open Finset IntervalDensity SharpCarry

private def digitSum (p n : ℕ) := (Nat.digits p n).sum

private theorem sum_glue {p x r : ℕ} (hp : 1 < p) (hx : x<p^r) (y : ℕ) :
    digitSum p (x+p^r*y)=digitSum p x+digitSum p y := by
  by_cases hy : y=0
  · simp [hy,digitSum]
  let d := (Nat.digits p x).length
  have hd : d ≤ r := (Nat.digits_length_le_iff hp x).mpr hx
  have h := Nat.digits_append_zeroes_append_digits (b:=p) (k:=r-d) (m:=y) (n:=x) hp (Nat.pos_of_ne_zero hy)
  rw [show (Nat.digits p x).length+(r-d)=r by change d+(r-d)=r; omega] at h
  simpa [digitSum] using (congrArg List.sum h).symm

private theorem low_digit_double {p : ℕ} (hp : 1<p) (ds : List ℕ) (hd : ∀ x∈ds, 2*x<p) :
    digitSum p (2*Nat.ofDigits p ds)=2*digitSum p (Nat.ofDigits p ds) := by
  have hrep (D : List ℕ) : 2*Nat.ofDigits p D=Nat.ofDigits p (D.map (2*·)) := by
    induction D with
    | nil => simp [Nat.ofDigits]
    | cons d ds ih => simp only [Nat.ofDigits,List.map_cons,Nat.cast_id]; rw [← ih]; ring
  have hsum (D : List ℕ) : (D.map (2*·)).sum=2*D.sum := by
    induction D with
    | nil => simp
    | cons d ds ih => simp [ih,mul_add]
  have hs (D : List ℕ) (hD : ∀ d∈D,d<p) : digitSum p (Nat.ofDigits p D)=D.sum :=
    Nat.sum_digits_ofDigits_eq_sum (l:=D.length) hp ⟨rfl,hD⟩
  rw [hrep,hs (ds.map (2*·)) (by intro a ha; obtain ⟨d,hd',rfl⟩ := List.mem_map.mp ha; exact hd d hd'),
    hs ds (fun d h => by have := hd d h; omega),hsum]

private theorem central_digits {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p-1)*n.centralBinom.factorization p = digitSum p n+digitSum p n-digitSum p (2*n) := by
  let _ : Fact p.Prime := ⟨hp⟩
  simpa only [digitSum,Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_def _ hp] using
    (sub_one_mul_multiplicity_choose_eq_sub_sum_digits' (p:=p) (n:=n) (k:=n))

private theorem central_glue {p r x y : ℕ} (hp : p.Prime) (hx : 2*x<p^r)
    (hy : digitSum p (2*y)=2*digitSum p y) :
    (x+p^r*y).centralBinom.factorization p=x.centralBinom.factorization p := by
  apply Nat.eq_of_mul_eq_mul_left (show 0<p-1 by have := hp.two_le; omega)
  rw [central_digits hp,central_digits hp,sum_glue hp.one_lt (show x<p^r by omega),
    show 2*(x+p^r*y)=2*x+p^r*(2*y) by ring, sum_glue hp.one_lt hx,hy]
  omega

private theorem val_glue {p r x : ℕ} (hp : p.Prime) (hx : x<p^r) (hpos : 0<x) (y : ℕ) :
    (x+p^r*y).factorization p=x.factorization p := by
  let e := x.factorization p
  have hd : p^e ∣ x := (hp.pow_dvd_iff_le_factorization hpos.ne').mpr le_rfl
  have he : e<r := (Nat.pow_lt_pow_iff_right hp.one_lt).mp ((Nat.le_of_dvd hpos hd).trans_lt hx)
  have hpos' : x+p^r*y≠0 := by omega
  have hpower (t : ℕ) (ht : t≤r) : p^t∣p^r*y := dvd_mul_of_dvd_left (Nat.pow_dvd_pow p ht) y
  have hlo := (hp.pow_dvd_iff_le_factorization hpos').mp (Nat.dvd_add hd (hpower e he.le))
  apply le_antisymm _ hlo
  by_contra! h
  have hdiv : p^(e+1)∣x+p^r*y := (hp.pow_dvd_iff_le_factorization hpos').mpr h
  have hnot := (hp.pow_dvd_iff_le_factorization hpos.ne').mp ((Nat.dvd_add_iff_left (hpower (e+1) (by omega))).mpr hdiv)
  change e+1≤e at hnot
  omega

private theorem stable {p r n k h : ℕ} (hp : p.Prime) (hx : 2*(n+k)<p^r)
    (hy : digitSum p (2*h)=2*digitSum p h) :
    (strong (n+p^r*h) k).factorization p=(strong n k).factorization p ∧
      (weak (n+p^r*h) k).factorization p=(weak n k).factorization p := by
  have ha : (block (n+p^r*h) k).factorization p=(block n k).factorization p := by
    unfold block
    rw [Nat.factorization_prod (fun i _ => (show n+p^r*h+i+1≠0 by omega)),
      Nat.factorization_prod (fun i _ => (show n+i+1≠0 by omega)), Finset.sum_apply', Finset.sum_apply']
    apply Finset.sum_congr rfl
    intro i hi
    have hi := mem_range.mp hi
    rw [show n+p^r*h+i+1=(n+i+1)+p^r*h by ring]
    exact val_glue hp (by omega) (by omega) h
  have ho : (oddBlock (n+p^r*h) k).factorization p=(oddBlock n k).factorization p := by
    unfold oddBlock
    rw [Nat.factorization_prod (fun i _ => (show 2*(n+p^r*h+i)+1≠0 by omega)),
      Nat.factorization_prod (fun i _ => (show 2*(n+i)+1≠0 by omega)), Finset.sum_apply',Finset.sum_apply']
    apply Finset.sum_congr rfl
    intro i hi
    have hi := mem_range.mp hi
    rw [show 2*(n+p^r*h+i)+1=(2*(n+i)+1)+p^r*(2*h) by ring]
    exact val_glue hp (by omega) (by omega) (2*h)
  have hq : (numerator (n+p^r*h) k).factorization p=(numerator n k).factorization p := by
    unfold numerator
    simp only [Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ)≠0)) (oddBlock_pos _ _).ne',Finsupp.add_apply,ho]
  have hc : (n+p^r*h+k).centralBinom.factorization p=(n+k).centralBinom.factorization p := by
    rw [show n+p^r*h+k=(n+k)+p^r*h by ring]
    exact central_glue hp hx hy
  constructor
  · simp only [strong,SharpCarry.factorial_shortage,shortage_v (mul_pos (block_pos _ _) (numerator_pos _ _))
      (Nat.centralBinom_pos _),Nat.factorization_mul (block_pos _ _).ne' (numerator_pos _ _).ne',Finsupp.add_apply,ha,hq,hc]
  · simp only [weak,← block_desc,shortage_v (block_pos _ _) (Nat.centralBinom_pos _),ha,hc]

private theorem initial {p k : ℕ} (hp : p.Prime) (ho : Odd p) (hpk : p<2*k) :
    ∃ n : ℕ, (strong n k).factorization p ≠ (weak n k).factorization p := by
  have hk : 0<k := by omega
  obtain ⟨d,hd⟩ := ho
  have hi : d<k := by omega
  have hdist : distance d 0=p := by unfold distance Nat.dist; omega
  have hdv := Finset.dvd_prod_of_mem (fun i => distance i 0) (mem_range.mpr hi)
  change distance d 0 ∣ column k 0 at hdv
  rw [hdist] at hdv
  have hpos := (hp.dvd_iff_one_le_factorization (column_positive k 0).ne').mp hdv
  obtain ⟨n,hn⟩ := attain_column (j:=0) hk hp ⟨d,hd⟩
  have he : 0<exponent k 0 p := by simp [exponent]; omega
  refine ⟨n,?_⟩
  rw [strong,weak,SharpCarry.factorial_shortage,← block_desc,hn]
  omega

/-- Every odd prime p < 2k supplies ((p+1)/2)^R distinct disagreements on a fixed shifted
sequence of p-adic scales. The same L works for every number of free digits R. -/
theorem prime_power_count_lower (k p : ℕ) (hp : p.Prime) (ho : Odd p) (hpk : p<2*k) :
    ∃ L : ℕ, ∀ R : ℕ, ((p+1)/2)^R ≤ intervalCount k 0 (p^(L+R)) := by
  obtain ⟨n,hn⟩ := initial hp ho hpk
  let L := 2*(n+k)+1
  have hlt : 2*(n+k)<p^L := (show 2*(n+k)<L by dsimp [L]; omega).trans (Nat.lt_pow_self hp.one_lt)
  have hP : 0<p^L := pow_pos hp.pos _
  let b := (p+1)/2
  obtain ⟨d,hd⟩ := ho
  have h2 := hp.two_le
  have hb : 1<b := by dsimp [b]; omega
  have hbp : b≤p := by dsimp [b]; omega
  refine ⟨L,?_⟩
  intro R
  have hmem (D : List ℕ) (hD : D∈List.fixedLengthDigits hb R) : D∈List.fixedLengthDigits hp.one_lt R := by
    obtain ⟨hm,hds⟩ := (List.mem_fixedLengthDigits_iff hb).mp hD
    exact (List.mem_fixedLengthDigits_iff hp.one_lt).mpr ⟨hm,fun x hx => (hds x hx).trans_le hbp⟩
  rw [← List.card_fixedLengthDigits hb R]
  unfold intervalCount
  apply Finset.card_le_card_of_injOn (fun D : List ℕ => n+p^L*Nat.ofDigits p D)
  · intro D hD
    have hh := mem_range.mp ((Nat.bijOn_ofDigits' hp.one_lt R).1 (hmem D hD))
    have hl := (List.mem_fixedLengthDigits_iff hb).mp hD
    have hdouble := low_digit_double hp.one_lt D (fun x h => by have := hl.2 x h; dsimp [b] at this; omega)
    have hstable := stable hp hlt hdouble
    apply mem_filter.mpr
    constructor
    · apply mem_range.mpr
      change n+p^L*Nat.ofDigits p D<p^(L+R)
      rw [pow_add p L R]
      have ha := Nat.mul_le_mul_left (p^L) (show Nat.ofDigits p D+1≤p^R by omega)
      rw [mul_add,mul_one] at ha
      omega
    · simp only [zero_add]
      intro he
      apply hn
      exact hstable.1.symm.trans ((congrArg (fun x : ℕ => x.factorization p) he).trans hstable.2)
  · intro D hD E hE h
    apply (Nat.bijOn_ofDigits' hp.one_lt R).2.1 (hmem D hD) (hmem E hE)
    change n+p^L*Nat.ofDigits p D=n+p^L*Nat.ofDigits p E at h
    exact Nat.eq_of_mul_eq_mul_left hP (Nat.add_left_cancel h)

/-- The base-p low-digit construction gives a real-power lower bound for every long prefix. -/
theorem prime_prefix_power_lower (k p : ℕ) (hp : p.Prime) (ho : Odd p) (hpk : p<2*k) :
    ∃ L : ℕ, ∀ H : ℕ, p^L≤H →
      (H:ℝ)^(Real.log (((p+1)/2:ℕ):ℝ)/Real.log (p:ℝ)) ≤
        (((p+1)/2:ℕ):ℝ)^(L+1)*(intervalCount k 0 H:ℝ) := by
  obtain ⟨L,hL⟩ := prime_power_count_lower k p hp ho hpk
  let b := (p+1)/2
  have hp2 := hp.two_le
  obtain ⟨j,hj⟩ := ho
  have hbn : 1<b := by dsimp [b]; omega
  have hb : 1<(b:ℝ) := by exact_mod_cast hbn
  have hpr : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  have hpl := Real.log_pos hpr
  have hbpos : 0<(b:ℝ) := by linarith
  have hppos : 0<(p:ℝ) := by linarith
  let A := Real.log (b:ℝ)/Real.log (p:ℝ)
  have hA : 0<A := div_pos (Real.log_pos hb) hpl
  have hbase : (p:ℝ)^A=(b:ℝ) := by
    rw [Real.rpow_def_of_pos hppos]
    dsimp [A]
    rw [show Real.log (p:ℝ)*(Real.log (b:ℝ)/Real.log (p:ℝ))=Real.log (b:ℝ) by field_simp [hpl.ne'], Real.exp_log hbpos]
  refine ⟨L,?_⟩
  intro H hH
  let d := Nat.log p H
  let R := d-L
  have hpos : 0<H := (pow_pos hp.pos L).trans_le hH
  have hld : L≤d := (Nat.le_log_iff_pow_le hp.one_lt hpos.ne').mpr hH
  have he : L+R=d := by dsimp [R]; omega
  have hsmall : p^(L+R)≤H := by rw [he]; exact Nat.pow_log_le_self p hpos.ne'
  have hm : intervalCount k 0 (p^(L+R)) ≤ intervalCount k 0 H :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hsmall))
  have hc := (hL R).trans hm
  have hbig : H<p^(d+1) := Nat.lt_pow_of_log_lt hp.one_lt (by dsimp [d]; omega)
  have hreal : ((p:ℝ)^(d+1))^A=(b:ℝ)^(d+1) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hppos.le,mul_comm,Real.rpow_mul hppos.le,hbase,Real.rpow_natCast]
  calc
    _ ≤ ((p:ℝ)^(d+1))^A := (Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hbig) hA).le
    _ = (b:ℝ)^(L+1)*(b:ℝ)^R := by rw [hreal,← pow_add,show L+1+R=d+1 by omega]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (pow_nonneg hbpos.le _)

/-- Uniform upper bounds for the number of discrepancies can save at most O(1/log k) in the
exponent. Here the lower bound holds on every sufficiently long prefix for every k ≥ 3. -/
theorem logarithmic_exponent_lower (k : ℕ) (hk : 3≤k) :
    ∃ C : ℝ, 0<C ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀≤H →
      (H:ℝ)^(1-Real.log 2/Real.log (k:ℝ)) ≤ C*(intervalCount k 0 H:ℝ) := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (k-1) (by omega)
  have hkp : k≤p := by omega
  have hpk : p<2*k := by omega
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨L,hL⟩ := prime_prefix_power_lower k p hp hodd hpk
  let b := (p+1)/2
  have hb' : 1≤b := by dsimp [b]; omega
  have hb : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have hpr : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  have hkr : 1<(k:ℝ) := by exact_mod_cast (show 1<k by omega)
  have hkpr : (k:ℝ)≤(p:ℝ) := by exact_mod_cast hkp
  have hpr0 : 0<(p:ℝ) := by linarith
  have hkr0 : 0<(k:ℝ) := by linarith
  have hlp := Real.log_pos hpr
  have hlk := Real.log_pos hkr
  have hbs : (p:ℝ)≤2*(b:ℝ) := by exact_mod_cast (show p≤2*b by dsimp [b]; omega)
  have hlogs := Real.log_le_log hpr0 hbs
  rw [Real.log_mul (by norm_num) hb.ne'] at hlogs
  have hex : 1-Real.log 2/Real.log (k:ℝ) ≤ Real.log (b:ℝ)/Real.log (p:ℝ) := by
    calc
      _ ≤ 1-Real.log 2/Real.log (p:ℝ) := sub_le_sub_left
        (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hlk (Real.log_le_log hkr0 hkpr)) _
      _ ≤ _ := (le_div_iff₀ hlp).mpr (by rw [sub_mul,one_mul,div_mul_cancel₀ _ hlp.ne']; linarith)
  refine ⟨(b:ℝ)^(L+1),pow_pos hb _,p^L,?_⟩
  intro H hH
  have hpos := (pow_pos hp.pos L).trans_le hH
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤H by omega)) hex).trans (hL H hH)

end BinomialWindow.OddPrimeDisagreement
