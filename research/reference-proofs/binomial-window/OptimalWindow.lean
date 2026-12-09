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
