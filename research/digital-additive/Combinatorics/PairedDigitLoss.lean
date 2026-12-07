import Mathlib

/-!
# First losses of compatible representations

Track ordered pairs from a prime window that sum to the target modulo successive
powers of the base. Losses at successive digit positions are disjoint. Grouping
the children in pairs and rounding their contributions recovers the exact number
of children with no surviving representation.

Selected from the digital central representations proof at commit d572a0651c84.
-/

namespace DigitalCentralArchive.PairedDigitLoss

noncomputable section
open scoped Classical

-- Even moments of a signed digit sum are bounded by those of the full digit sum.
-- This is the orthogonality step used in Cumberbatch, arXiv:2402.07921, §4.
noncomputable def phase (z : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * (z : ℂ) * (x : ℂ) * Complex.I)

-- Average the prime kernel over all translates a/Q before estimating its sign.
-- At scaled offset x only frequencies divisible by Q survive.
noncomputable def packetAverage (Q : ℕ) [NeZero Q] (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ a : ZMod Q, g ((x + a.val) / (Q : ℝ))) / Q

noncomputable def packetCos (z : ℤ) (x : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * (z : ℝ) * x)

private theorem packetCos_eq_re (z : ℤ) (x : ℝ) : packetCos z x = (phase z x).re := by
  rw [phase, show 2 * (Real.pi : ℂ) * (z : ℂ) * (x : ℂ) * Complex.I =
    (((2 * Real.pi * (z : ℝ) * x : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact (Complex.exp_ofReal_mul_I_re _).symm

private theorem packet_character (Q : ℕ) [NeZero Q] (z : ℤ) (x : ℝ) :
    packetAverage Q (packetCos z) x =
      if (Q : ℤ) ∣ z then packetCos (z / Q) x else 0 := by
  classical
  have hQ : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have orth : (∑ a : ZMod Q, ZMod.stdAddChar ((z : ZMod Q) * a)) =
      if (Q : ℤ) ∣ z then (Q : ℂ) else 0 := by
    by_cases hz : (Q : ℤ) ∣ z
    · simp [hz, (ZMod.intCast_zmod_eq_zero_iff_dvd z Q).mpr hz, ZMod.card]
    · rw [ite_eq_right hz]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar Q
        (fun h => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z Q).mp h)))
  have mix (a : ZMod Q) : phase z ((x + a.val) / (Q : ℝ)) =
      phase z (x / Q) * ZMod.stdAddChar ((z : ZMod Q) * a) := by
    have hcast : ((z * (a.val : ℤ) : ℤ) : ZMod Q) = (z : ZMod Q) * a := by
      push_cast
      simp
    rw [← hcast, ZMod.stdAddChar_coe, phase, phase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold packetAverage
  simp_rw [packetCos_eq_re, mix]
  rw [← Complex.re_sum, ← Finset.mul_sum, orth]
  split_ifs with hz
  · have he : (z : ℝ) = (Q : ℝ) * ((z / Q : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_cancel' hz).symm
    have heq : phase z (x / Q) = phase (z / Q) x := by
      unfold phase
      congr 1
      have hc : (z : ℂ) = (Q : ℂ) * ((z / Q : ℤ) : ℂ) := by exact_mod_cast he
      push_cast
      rw [hc]
      field_simp [show (Q : ℂ) ≠ 0 by exact_mod_cast NeZero.ne Q]
    rw [heq]
    simp [Complex.mul_re, hQ]
  · simp

noncomputable def oddWindow (v w : ℕ) : Finset ℕ :=
  (Finset.Icc v (v+w)).filter (fun p => p.Prime ∧ Odd p)

def gapFreq (n : ℕ) (pq : ℕ × ℕ) : ℤ := (pq.1 : ℤ) + pq.2 - n

noncomputable def primeKernel (P : Finset ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ pq ∈ P ×ˢ P, packetCos (gapFreq n pq) x

noncomputable def compatiblePairs (Q : ℕ) (P : Finset ℕ) (n : ℕ) :=
  (P ×ˢ P).filter (fun pq => (Q : ℤ) ∣ gapFreq n pq)

private theorem prime_packet (Q : ℕ) [NeZero Q] (P : Finset ℕ) (n : ℕ) (x : ℝ) :
    packetAverage Q (primeKernel P n) x =
      ∑ pq ∈ compatiblePairs Q P n, packetCos (gapFreq n pq / Q) x := by
  unfold packetAverage primeKernel compatiblePairs
  rw [Finset.sum_comm, Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro pq _
  exact packet_character Q (gapFreq n pq) x

private theorem nonzero_centers (Q : ℕ) [NeZero Q] (P : Finset ℕ) (n : ℕ) :
    (∑ a ∈ (Finset.univ : Finset (ZMod Q)).erase 0, primeKernel P n (a.val/(Q : ℝ))) =
      (Q : ℝ)*((compatiblePairs Q P n).card : ℝ)-(P.card : ℝ)^2 := by
  have hQ : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have h := prime_packet Q P n 0
  simp only [packetAverage, zero_add, packetCos, mul_zero, Real.cos_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one] at h
  have ht := (div_eq_iff hQ).mp h
  have h0 : primeKernel P n 0 = (P.card : ℝ)^2 := by
    simp [primeKernel, packetCos, pow_two]
  have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod Q)))
    (f := fun a : ZMod Q => primeKernel P n (a.val/(Q : ℝ))) (Finset.mem_univ 0)
  simp only [ZMod.val_zero, Nat.cast_zero, zero_div, h0] at hsplit
  linarith

def targetCellStart (L n : ℕ) := 2*L*(n/(4*L))

-- Signed changes of the finite Fourier sum detect the first modulus at
-- which all prime pairs disappear. Positive mass at the child is retained.
noncomputable def digitCenters (b : ℕ) (hb : 0 < b) (j : ℕ) (P : Finset ℕ) (n : ℕ) : ℝ := by
  letI : NeZero (b^j) := ⟨(pow_pos hb j).ne'⟩
  exact ∑ a ∈ (Finset.univ : Finset (ZMod (b^j))).erase 0,
    primeKernel P n (a.val/((b^j : ℕ) : ℝ))

private theorem digitCenters_eq (b : ℕ) (hb : 0 < b) (j : ℕ) (P : Finset ℕ) (n : ℕ) :
    digitCenters b hb j P n =
      (b : ℝ)^j*((compatiblePairs (b^j) P n).card : ℝ) - (P.card : ℝ)^2 := by
  let _ : NeZero (b^j) := ⟨(pow_pos hb j).ne'⟩
  simpa only [digitCenters,Nat.cast_pow] using nonzero_centers (b^j) P n

noncomputable def lostAtDigit (b : ℕ) (hb : 0 < b) (j : ℕ) (P : Finset ℕ) (n : ℕ) : Prop :=
  let m := (b : ℝ)^j*((compatiblePairs (b^j) P n).card : ℝ)
  0 < m ∧ m ≤ digitCenters b hb j P n - digitCenters b hb (j+1) P n

theorem lostAtDigit_iff (b : ℕ) (hb : 0 < b) (j : ℕ) (P : Finset ℕ) (n : ℕ) :
    lostAtDigit b hb j P n ↔
      0 < (compatiblePairs (b^j) P n).card ∧ (compatiblePairs (b^(j+1)) P n).card = 0 := by
  have h₀ : 0 < (b : ℝ)^j := pow_pos (by exact_mod_cast hb) _
  have h₁ : 0 < (b : ℝ)^(j+1) := pow_pos (by exact_mod_cast hb) _
  simp only [lostAtDigit,digitCenters_eq]
  constructor
  · rintro ⟨hm,hl⟩
    constructor
    · by_contra! h
      have hz := Nat.eq_zero_of_le_zero h
      simp [hz] at hm
    · by_contra h
      have hp : 0 < ((compatiblePairs (b^(j+1)) P n).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      linarith only [mul_pos h₁ hp,hl]
  · rintro ⟨hp,hz⟩
    refine ⟨mul_pos h₀ (by exact_mod_cast hp),?_⟩
    rw [hz]
    push_cast
    linarith

private theorem compatible_nested (b j : ℕ) (P : Finset ℕ) (n : ℕ) :
    compatiblePairs (b^(j+1)) P n ⊆ compatiblePairs (b^j) P n := by
  intro pq h
  obtain ⟨hp,hd⟩ := Finset.mem_filter.mp h
  apply Finset.mem_filter.mpr ⟨hp,?_⟩
  apply dvd_trans _ hd
  rw [pow_succ,Nat.cast_mul]
  exact dvd_mul_right _ _

/-- The live targets at depth J and the first losses up to J partition the initially populated targets. -/
theorem count_signed_extinctions (T : Finset ℕ) (P : ℕ → Finset ℕ)
    (b : ℕ) (hb : 0 < b) (J : ℕ) :
    let live := fun j => T.filter (fun n => 0 < (compatiblePairs (b^j) (P n) n).card)
    by
      classical
      exact (live J).card + ∑ j ∈ Finset.range J, (T.filter (fun n => lostAtDigit b hb j (P n) n)).card =
        (T.filter (fun n => (P n).Nonempty)).card := by
  classical
  intro live
  induction J with
  | zero =>
    simp [live,compatiblePairs,Finset.card_pos]
  | succ j ih =>
    have hs : live (j+1) ⊆ live j := by
      intro n hn
      obtain ⟨hT,hp⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hT,hp.trans_le (Finset.card_le_card (compatible_nested b j (P n) n))⟩
    have hd : T.filter (fun n => lostAtDigit b hb j (P n) n) = live j \ live (j+1) := by
      ext n
      by_cases hn : n ∈ T <;> simp [live,hn,lostAtDigit_iff]
    rw [Finset.sum_range_succ,hd,Finset.card_sdiff_of_subset hs]
    have hz := Finset.card_le_card hs
    omega

private theorem compatible_congr (Q : ℕ) (P : Finset ℕ) {n r : ℕ} (h : Nat.ModEq Q n r) :
    compatiblePairs Q P n = compatiblePairs Q P r := by
  ext pq
  have hv (a : ℕ) : (Q : ℤ) ∣ gapFreq a pq ↔ Nat.ModEq Q a (pq.1+pq.2) := by
    rw [Nat.modEq_iff_dvd]; simp [gapFreq]
  simp only [compatiblePairs,Finset.mem_filter,hv]
  exact and_congr_right (fun _ => ⟨fun hn => h.symm.trans hn,fun hr => h.trans hr⟩)

-- An occupied parent pair has exactly one child digit. Counting only the
-- pairs leading to allowed digits keeps the alphabet in the collision bound.
private theorem child_pair_iff (b Q r d : ℕ) (hb : 0 < b) (hQ : 0 < Q) (hr : r < Q)
    (hd : d < b) (P : Finset ℕ) (pq : ℕ × ℕ) :
    pq ∈ compatiblePairs (Q*b) P (r+Q*d) ↔
      pq ∈ compatiblePairs Q P r ∧ (pq.1+pq.2)/Q % b = d := by
  have hchild : r+Q*d < Q*b := calc
    _ < Q+(Q*d) := Nat.add_lt_add_right hr _
    _ = Q*(d+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hd
  have hcong (m n : ℕ) : (m : ℤ) ∣ gapFreq n pq ↔ Nat.ModEq m n (pq.1+pq.2) := by
    rw [Nat.modEq_iff_dvd]; simp [gapFreq]
  have hsplit (s : ℕ) : s % (Q*b) = s % Q + Q*(s/Q % b) := by
    have he := Nat.mod_add_div s Q
    calc
      _ = (s % Q+Q*(s/Q)) % (Q*b) := by rw [he]
      _ = _ := by
        have hu := Nat.mod_add_div (s/Q) b
        have hlt : s % Q + Q*(s/Q % b) < Q*b := calc
          _ < Q+Q*(s/Q % b) := Nat.add_lt_add_right (Nat.mod_lt s hQ) _
          _ = Q*(s/Q % b+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mod_lt _ hb)
        conv_lhs => rw [← hu]
        rw [show s % Q + Q*(s/Q % b+b*(s/Q/b)) = (s % Q+Q*(s/Q % b))+(Q*b)*(s/Q/b) by ring,
          Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
  simp only [compatiblePairs,Finset.mem_filter,hcong,Nat.ModEq,Nat.mod_eq_of_lt hchild,Nat.mod_eq_of_lt hr]
  rw [hsplit]
  constructor
  · rintro ⟨hp,he⟩
    have hlo := congrArg (fun n : ℕ => n % Q) he
    have hhi := congrArg (fun n : ℕ => n / Q) he
    simp [Nat.mod_eq_of_lt hr] at hlo
    simp [Nat.add_mul_div_left _ _ hQ,Nat.div_eq_of_lt hr,Nat.div_eq_of_lt (Nat.mod_lt _ hQ)] at hhi
    exact ⟨⟨hp,hlo⟩,hhi.symm⟩
  · rintro ⟨⟨hp,he⟩,hd'⟩
    exact ⟨hp,by rw [← he,hd']⟩

private theorem child_collision_bound (b j r : ℕ) (hb : 0 < b) (hr : r < b^j)
    (P D : Finset ℕ) (hD : D ⊆ Finset.range b) :
    let Q := b^j
    let A := compatiblePairs Q P r
    let child := fun pq : ℕ × ℕ => (pq.1+pq.2)/Q % b
    let M := A.filter (fun pq => child pq ∈ D)
    let c := fun d => (A.filter (fun pq => child pq = d)).card
    by
      classical
      let E := D.filter (fun d => lostAtDigit b hb j P (r+Q*d))
      exact (M.card : ℝ)^2 + E.card*(∑ d ∈ D, (c d : ℝ)^2) ≤
        D.card*(∑ d ∈ D, (c d : ℝ)^2) := by
  classical
  intro Q A child M c E
  let live := D.filter (fun d => 0 < c d)
  have hs : live ⊆ D := Finset.filter_subset _ _
  have hd (d : ℕ) (hd' : d ∈ E) : c d = 0 := by
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hd'
    have hz := ((lostAtDigit_iff b hb j P (r+Q*d)).mp hl).2
    rw [pow_succ] at hz
    have hset : compatiblePairs (Q*b) P (r+Q*d) = A.filter (fun pq => child pq = d) := by
      ext pq
      rw [Finset.mem_filter]
      exact child_pair_iff b Q r d hb (pow_pos hb _) hr (Finset.mem_range.mp (hD hm)) P pq
    change (compatiblePairs (Q*b) P (r+Q*d)).card = 0 at hz
    rwa [hset] at hz
  have he : E ⊆ D \ live := by
    intro d hd'
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hd').1,
      fun h => (Finset.mem_filter.mp h).2.ne' (hd d hd')⟩
  have hcount : E.card+live.card ≤ D.card := by
    have hh := Finset.card_le_card he
    rw [Finset.card_sdiff_of_subset hs] at hh
    have := Finset.card_le_card hs
    omega
  have hmap : (M : Set (ℕ × ℕ)).MapsTo child live := by
    intro pq hp
    obtain ⟨ha,hc⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hc,Finset.card_pos.mpr ⟨pq,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩⟩
  have hm : M.card = ∑ d ∈ live, c d := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    apply Finset.sum_congr rfl
    intro d h
    apply congrArg Finset.card
    ext pq
    simp only [M,Finset.mem_filter]
    have hD' := (Finset.mem_filter.mp h).1
    constructor
    · rintro ⟨⟨ha,_⟩,he⟩; exact ⟨ha,he⟩
    · rintro ⟨ha,he⟩; exact ⟨⟨ha,he ▸ hD'⟩,he⟩
  let V := ∑ d ∈ D, (c d : ℝ)^2
  have hV : 0 ≤ V := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs : (M.card : ℝ)^2 ≤ live.card*V := by
    rw [hm,Nat.cast_sum]
    exact (sq_sum_le_card_mul_sum_sq (s := live) (f := fun d => (c d : ℝ))).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)) (by positivity))
  have hc : (E.card : ℝ)+live.card ≤ D.card := by exact_mod_cast hcount
  change _ + _*V ≤ _*V
  linarith only [hcs,mul_le_mul_of_nonneg_right hc hV]

noncomputable def primeLifts (b Q a : ℕ) (P : Finset ℕ) : Finset (ZMod b) := by
  classical
  exact (P.filter (fun p => p % Q = a)).image (fun p => ((p/Q : ℕ) : ZMod b))

-- Two complementary parent classes alone may cover many next digits.
-- Translation by the carry preserves the size of their sumset.
open scoped Pointwise in
private theorem carry_sumset_cap (b j a c : ℕ) (hb : 0 < b) (P D : Finset ℕ)
    (hD : D ⊆ Finset.range b) :
    let Q := b^j
    let r := (a+c) % Q
    let A := primeLifts b Q a P
    let B := primeLifts b Q c P
    by
      classical
      exact (D.filter (fun d => lostAtDigit b hb j P (r+Q*d))).card +
        (A+B).card ≤ b := by
  classical
  intro Q r A B
  let _ : NeZero b := ⟨hb.ne'⟩
  let E := D.filter (fun d => lostAtDigit b hb j P (r+Q*d))
  let err := E.image (fun d : ℕ => (d : ZMod b))
  let shift := fun u : ZMod b => (((a+c)/Q : ℕ) : ZMod b)+u
  let S := (A+B).image shift
  have hQ : 0 < Q := pow_pos hb _
  have hinj : Set.InjOn (fun d : ℕ => (d : ZMod b)) (E : Set ℕ) := by
    intro d hd e he h
    have hdl := Finset.mem_range.mp (hD (Finset.mem_filter.mp hd).1)
    have hel := Finset.mem_range.mp (hD (Finset.mem_filter.mp he).1)
    simpa only [Nat.mod_eq_of_lt hdl,Nat.mod_eq_of_lt hel] using (ZMod.natCast_eq_natCast_iff' d e b).mp h
  have hdis : Disjoint err S := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    obtain ⟨d,hd,hdx⟩ := Finset.mem_image.mp hx
    obtain ⟨w,hw,hwx⟩ := Finset.mem_image.mp hs
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hw
    obtain ⟨p,hp,hpu⟩ := Finset.mem_image.mp hu
    obtain ⟨s,hs,hsv⟩ := Finset.mem_image.mp hv
    obtain ⟨hpP,hpa⟩ := Finset.mem_filter.mp hp
    obtain ⟨hsP,hsc⟩ := Finset.mem_filter.mp hs
    obtain ⟨hdD,hlost⟩ := Finset.mem_filter.mp hd
    have hdl := Finset.mem_range.mp (hD hdD)
    have hsum : p+s = (a+c)+Q*(p/Q+s/Q) := by
      have h₁ := Nat.mod_add_div p Q
      have h₂ := Nat.mod_add_div s Q
      rw [hpa] at h₁
      rw [hsc] at h₂
      rw [Nat.mul_add]; omega
    have hres : (p+s) % Q = r := by rw [hsum]; simp [r]
    have hdiv : (p+s)/Q = (a+c)/Q+(p/Q+s/Q) := by rw [hsum,Nat.add_mul_div_left _ _ hQ]
    have hdig : (p+s)/Q % b = d := by
      have he : (((p+s)/Q : ℕ) : ZMod b) = d := by
        rw [hdiv]; push_cast
        simpa only [shift,← hpu,← hsv] using hwx.trans hdx.symm
      simpa only [Nat.mod_eq_of_lt hdl] using (ZMod.natCast_eq_natCast_iff' _ _ b).mp he
    have hparent : (p,s) ∈ compatiblePairs Q P r := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpP,hsP⟩,?_⟩
      have hm : Nat.ModEq Q r (p+s) := by
        change r % Q = (p+s) % Q
        rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hQ),hres]
      simpa [gapFreq] using hm.dvd
    have hf := (child_pair_iff b Q r d hb hQ (Nat.mod_lt _ hQ) hdl P (p,s)).mpr ⟨hparent,hdig⟩
    have hz := ((lostAtDigit_iff b hb j P (r+Q*d)).mp hlost).2
    rw [pow_succ] at hz
    exact (Finset.card_pos.mpr ⟨_,hf⟩).ne' hz
  have ht := Finset.card_le_univ (err ∪ S)
  rw [Finset.card_union_of_disjoint hdis,ZMod.card] at ht
  have hE : err.card = E.card := Finset.card_image_of_injOn hinj
  have hS : S.card = (A+B).card := Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  simpa only [hE,hS] using ht

-- In any cyclic digit group, two fibers whose sizes add to more
-- than b cover every child. Otherwise combine translation with the
-- Cauchy-Davenport bound truncated at the smallest prime factor.
def liftCoverage (b m n : ℕ) : ℕ :=
  if b < m+n then b else max (max m n) (min b.minFac (m+n-1))

open scoped Pointwise in
private theorem lift_coverage_le (b : ℕ) (hb : 0 < b) (A B : Finset (ZMod b))
    (hA : A.Nonempty) (hB : B.Nonempty) : liftCoverage b A.card B.card ≤ (A+B).card := by
  classical
  let _ : NeZero b := ⟨hb.ne'⟩
  by_cases hs : b < A.card+B.card
  · have hfull : A+B = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro r
      by_contra hx
      let R := B.image (fun y => r-y)
      have hd : Disjoint A R := by
        apply Finset.disjoint_left.mpr
        intro x ha hr
        obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hr
        exact hx (Finset.mem_add.mpr ⟨x,ha,y,hy,by linear_combination -he⟩)
      have hh := Finset.card_le_univ (A ∪ R)
      rw [Finset.card_union_of_disjoint hd,show R.card = B.card from Finset.card_image_of_injective _
        (fun _ _ h => sub_right_inj.mp h),ZMod.card] at hh
      omega
    simp [liftCoverage,hs,hfull,ZMod.card]
  · have hb' : b ≠ 1 := by have := hA.card_pos; have := hB.card_pos; omega
    rw [liftCoverage,ite_eq_right hs]
    refine max_le (max_le (Finset.card_le_card_add_right hB) (Finset.card_le_card_add_left hA)) ?_
    simpa only [ZMod.minOrder hb.ne' hb',min_le_iff,Nat.cast_le] using cauchy_davenport_minOrder_add hA hB

-- For a fixed parent, take the strongest carry sumset certificate over
-- its actual prime pairs. The collision bound applies in every base.
noncomputable def coveredNext (b j : ℕ) (P : Finset ℕ) (pq : ℕ × ℕ) : ℕ :=
  let Q := b^j
  liftCoverage b (primeLifts b Q (pq.1 % Q) P).card (primeLifts b Q (pq.2 % Q) P).card

noncomputable def nextLossBound (b j r : ℕ) (P A : Finset ℕ) : ℝ :=
  let Q := b^j
  let B := compatiblePairs Q P r
  let child := fun pq : ℕ × ℕ => (pq.1+pq.2)/Q % b
  let M := B.filter (fun pq => child pq ∈ A)
  let V := ∑ s ∈ A, (((B.filter (fun pq => child pq = s)).card : ℝ)^2)
  let cap := b-B.sup (coveredNext b j P)
  if B.card = 0 then 0 else min ((A.card : ℝ)-(M.card : ℝ)^2/V) cap

open scoped Classical in
private theorem next_loss_bound (b j r : ℕ) (P A : Finset ℕ) (hb : 0 < b) (hr : r < b^j)
    (hA : A ⊆ Finset.range b) :
    ((A.filter (fun d => lostAtDigit b hb j P (r+b^j*d))).card : ℝ) ≤ nextLossBound b j r P A := by
  classical
  let Q := b^j
  let B := compatiblePairs Q P r
  let E := A.filter (fun d => lostAtDigit b hb j P (r+Q*d))
  let c := fun pq : ℕ × ℕ => (pq.1+pq.2)/Q % b
  let M := B.filter (fun pq => c pq ∈ A)
  let V := ∑ s ∈ A, (((B.filter (fun pq => c pq = s)).card : ℝ)^2)
  have hEA : E.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hEb := hEA.trans ((Finset.card_le_card hA).trans_eq (Finset.card_range b))
  have hQ : 0 < Q := pow_pos hb _
  change (E.card : ℝ) ≤ if B.card = 0 then 0 else min ((A.card : ℝ)-(M.card : ℝ)^2/V)
    ((b-B.sup (coveredNext b j P) : ℕ) : ℝ)
  by_cases hz : B.card = 0
  · rw [ite_eq_left hz]
    have he : E = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      have hh := ((lostAtDigit_iff b hb j P _).mp (Finset.mem_filter.mp hd).2).1
      have hmod : Nat.ModEq Q (r+Q*d) r := by simp [Nat.ModEq]
      rw [compatible_congr Q P hmod] at hh
      exact hh.ne' hz
    simp [he]
  rw [ite_eq_right hz]
  apply le_min
  · have hv : 0 ≤ V := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rcases hv.eq_or_lt with he | hp
    · rw [← he,div_zero,sub_zero]; exact_mod_cast hEA
    · have hh := child_collision_bound b j r hb hr P A hA
      change (M.card : ℝ)^2+E.card*V ≤ A.card*V at hh
      apply le_sub_iff_add_le.mpr
      apply (le_of_mul_le_mul_right (a := V) _ hp)
      rw [add_mul,div_mul_cancel₀ _ hp.ne']; linarith only [hh]
  · have hs : B.sup (coveredNext b j P) ≤ b-E.card := by
      apply Finset.sup_le
      intro pq h
      obtain ⟨hP,hd⟩ := Finset.mem_filter.mp h
      obtain ⟨ha,hc⟩ := Finset.mem_product.mp hP
      have hmod : Nat.ModEq Q r (pq.1+pq.2) := Nat.modEq_iff_dvd.mpr (by simpa [gapFreq] using hd)
      have hres : (pq.1 % Q + pq.2 % Q) % Q = r := by
        rw [← Nat.add_mod]; exact Eq.trans (show (pq.1+pq.2) % Q = r % Q from hmod.symm) (Nat.mod_eq_of_lt hr)
      have ha' : (primeLifts b Q (pq.1 % Q) P).Nonempty :=
        ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,rfl⟩)⟩
      have hc' : (primeLifts b Q (pq.2 % Q) P).Nonempty :=
        ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc,rfl⟩)⟩
      have hh := carry_sumset_cap b j (pq.1 % Q) (pq.2 % Q) hb P A hA
      have hcvg := lift_coverage_le b hb _ _ ha' hc'
      have hh' := (Nat.add_le_add_left hcvg _).trans hh
      change (A.filter (fun d => lostAtDigit b hb j P (((pq.1 % Q+pq.2 % Q) % Q)+Q*d))).card+
        coveredNext b j P pq ≤ b at hh'
      rw [hres] at hh'
      change E.card+coveredNext b j P pq ≤ b at hh'
      omega
    exact_mod_cast (show E.card ≤ b-B.sup (coveredNext b j P) by omega)

-- Layer the child digits by their actual numbers of target completions.
-- This keeps parity, edge conditions and fixed high digits in each layer.
private theorem counted_lost_digits (T : Finset ℕ) (f : ℕ → ℕ) (b : ℕ)
    (hf : ∀ n ∈ T, f n < b) (lost : ℕ → Prop) [DecidablePred lost] :
    let count := fun d => (T.filter (fun n => f n = d)).card
    (T.filter (fun n => lost (f n))).card =
      ∑ i ∈ Finset.range T.card, (((Finset.range b).filter (fun d => i < count d)).filter lost).card := by
  classical
  intro count
  have hmap : (T.filter (fun n => lost (f n)) : Set ℕ).MapsTo f ((Finset.range b).filter lost) := by
    intro n hn
    obtain ⟨ht,hl⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hf n ht),hl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ = ∑ d ∈ (Finset.range b).filter lost, count d := by
      apply Finset.sum_congr rfl
      intro d hd
      apply congrArg Finset.card
      ext n
      simp only [Finset.mem_filter]
      have hld := (Finset.mem_filter.mp hd).2
      grind
    _ = ∑ d ∈ (Finset.range b).filter lost, ∑ i ∈ Finset.range T.card, (if i < count d then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro d _
      have hsub : count d ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
      have he : (Finset.range T.card).filter (fun i => i < count d) = Finset.range (count d) := by
        ext i; simp; omega
      rw [← Finset.card_filter,he,Finset.card_range]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.card_filter]
      apply congrArg Finset.card
      ext d
      simp only [Finset.mem_filter]; tauto

private theorem reduce_child_residue (b j n : ℕ) :
    let Q := b^j
    Nat.ModEq (b^(j+1)) n (n % Q + Q*((n/Q) % b)) := by
  intro Q
  rw [pow_succ]
  have he : n = (n % Q + Q*((n/Q) % b))+(Q*b)*(n/Q/b) := calc
    _ = n % Q+Q*(n/Q) := (Nat.mod_add_div n Q).symm
    _ = _ := by
      conv_lhs => rw [← Nat.mod_add_div (n/Q) b]
      ring
  change Nat.ModEq (Q*b) _ _
  conv_lhs => rw [he]
  simp [Nat.ModEq]

private theorem lost_congr_child (b j : ℕ) (hb : 0 < b) (P : Finset ℕ) (n : ℕ) :
    lostAtDigit b hb j P n ↔ lostAtDigit b hb j P (n % b^j+b^j*((n/b^j) % b)) := by
  have hh := reduce_child_residue b j n
  have hr := hh.of_dvd (show b^j ∣ b^(j+1) by rw [pow_succ]; exact dvd_mul_right _ _)
  rw [lostAtDigit_iff,lostAtDigit_iff,compatible_congr _ P hr,compatible_congr _ P hh]

def lossCellKey (b j L n : ℕ) : ℕ × ℕ := (n/(4*L),n % b^j)

-- A common sum over cell, residue and multiplicity layer can be
-- evaluated either on actual first losses or on a collision estimate.
noncomputable def digitLayers (b j L : ℕ) (T : Finset ℕ) (charge : (ℕ × ℕ) → Finset ℕ → ℕ) : ℕ := by
  classical
  let key := lossCellKey b j L
  let f := fun n : ℕ => (n/b^j) % b
  exact ∑ v ∈ T.image key,
    let F := T.filter (fun n => key n = v)
    ∑ i ∈ Finset.range F.card, charge v ((Finset.range b).filter (fun d => i < (F.filter (fun n => f n = d)).card))

private theorem digitLayers_compare (b j L : ℕ) (T : Finset ℕ)
    (f g : (ℕ × ℕ) → Finset ℕ → ℕ)
    (hc : ∀ v ∈ T.image (lossCellKey b j L), ∀ A ⊆ T.image (fun n : ℕ => n/b^j % b), A ⊆ Finset.range b → f v A ≤ g v A) :
    digitLayers b j L T f ≤ digitLayers b j L T g := by
  classical
  apply Finset.sum_le_sum
  intro v hv
  apply Finset.sum_le_sum
  intro i _
  apply hc v hv _ _ (Finset.filter_subset _ _)
  intro d hd
  have hh := (Finset.mem_filter.mp hd).2
  obtain ⟨n,hn⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hh)
  obtain ⟨ht,he⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_image.mpr ⟨n,(Finset.mem_filter.mp ht).1,he⟩

open scoped Classical in
private theorem level_loss_layers (b j L : ℕ) (hb : 0 < b) (T : Finset ℕ) :
    (T.filter (fun n => lostAtDigit b hb j (oddWindow (targetCellStart L n) (2*L-1)) n)).card =
      digitLayers b j L T (fun v A => (A.filter (fun d => lostAtDigit b hb j
        (oddWindow (2*L*v.1) (2*L-1)) (v.2+b^j*d))).card) := by
  classical
  let key := lossCellKey b j L
  let f := fun n : ℕ => (n/b^j) % b
  let lost := fun n => lostAtDigit b hb j (oddWindow (targetCellStart L n) (2*L-1)) n
  let E := T.filter lost
  have hmap : (E : Set ℕ).MapsTo key (T.image key) := by
    intro n hn; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hn).1
  change E.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro v hv
  let F := T.filter (fun n => key n = v)
  let P := oddWindow (2*L*v.1) (2*L-1)
  let absent := fun d => lostAtDigit b hb j P (v.2+b^j*d)
  have hr : v.2 < b^j := by
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hv; exact Nat.mod_lt _ (pow_pos hb _)
  have he (n : ℕ) (hn : key n = v) : lost n ↔ absent (f n) := by
    obtain ⟨ht,hh⟩ := Prod.mk.inj (show (n/(4*L),n % b^j) = (v.1,v.2) from hn)
    dsimp only [lost,absent,f,P]
    rw [lost_congr_child b j hb _ n]
    simp only [targetCellStart,ht,hh]
  have hs : E.filter (fun n => key n = v) = F.filter (fun n => absent (f n)) := by
    ext n
    simp only [E,F,Finset.mem_filter]
    by_cases hn : key n = v <;> simp [hn,he n]
  rw [hs,counted_lost_digits F f b (fun n _ => Nat.mod_lt _ hb) absent]

-- Measure the rounding error in a collision estimate on its live
-- digits. With two positive multiplicities M squared is strictly
-- larger than the sum of squares, however unbalanced they are.
private theorem collision_rounding (A : Finset ℕ) (c : ℕ → ℕ) :
    let S := A.filter (fun d => 0 < c d)
    let M := ∑ d ∈ A, (c d : ℝ)
    let V := ∑ d ∈ A, (c d : ℝ)^2
    let extra := if M^2 ≤ ((S.card : ℝ)-1)*V then S.card-2 else 0
    ⌊(A.card : ℝ)-M^2/V⌋₊ ≤ (A.card-S.card)+extra := by
  classical
  intro S M V extra
  have hs : S ⊆ A := Finset.filter_subset _ _
  have hm : M = ∑ d ∈ S, (c d : ℝ) := by
    symm
    apply Finset.sum_subset hs
    intro d hd hn
    have : c d = 0 := by by_contra! hh; exact hn (Finset.mem_filter.mpr ⟨hd,by omega⟩)
    simp [this]
  have hv : V = ∑ d ∈ S, (c d : ℝ)^2 := by
    symm
    apply Finset.sum_subset hs
    intro d hd hn
    have : c d = 0 := by by_contra! hh; exact hn (Finset.mem_filter.mpr ⟨hd,by omega⟩)
    simp [this]
  have hn := Finset.card_le_card hs
  have hpos (d : ℕ) (hd : d ∈ S) : 0 < (c d : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hd).2
  by_cases hem : S = ∅
  · simp [hm,hv,hem,extra]
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hem
  have hV : 0 < V := hv ▸ Finset.sum_pos (fun d hd => sq_pos_of_pos (hpos d hd)) hne
  have hcast : ((A.card-S.card : ℕ) : ℝ) = A.card-S.card := Nat.cast_sub hn
  by_cases hcrit : M^2 ≤ ((S.card : ℝ)-1)*V
  · rw [show extra = S.card-2 by simp [extra,hcrit]]
    by_cases hone : S.card = 1
    · obtain ⟨d,he⟩ := Finset.card_eq_one.mp hone
      simp only [he,Finset.sum_singleton] at hm hv
      have hp := hpos d (he ▸ Finset.mem_singleton_self _)
      rw [hone,Nat.cast_one,sub_self,zero_mul,hm] at hcrit
      nlinarith
    have htwo : 2 ≤ S.card := by have := hne.card_pos; omega
    have hlt (d : ℕ) (hd : d ∈ S) : (c d : ℝ) < M := by
      have he : (S.erase d).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hd]; omega)
      have hh := Finset.sum_pos (s := S.erase d) (f := fun d => (c d : ℝ))
        (fun x hx => hpos x (Finset.mem_of_mem_erase hx)) he
      rw [hm,← Finset.sum_erase_add _ _ hd]; linarith
    have hstrict : V < M^2 := calc
      _ = ∑ d ∈ S, (c d : ℝ)^2 := hv
      _ < ∑ d ∈ S, (c d : ℝ)*M := Finset.sum_lt_sum_of_nonempty hne
        (fun d hd => by simpa only [sq] using mul_lt_mul_of_pos_left (hlt d hd) (hpos d hd))
      _ = M^2 := by rw [← Finset.sum_mul,← hm,sq]
    have hratio : 1 < M^2/V := (lt_div_iff₀ hV).mpr (by linarith only [hstrict])
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt' (Nat.succ_ne_zero _)).mpr
    rw [Nat.cast_succ,Nat.cast_add,hcast,Nat.cast_sub htwo,Nat.cast_ofNat]
    linarith only [hratio]
  · rw [show extra = 0 by simp [extra,hcrit],Nat.add_zero]
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt' (Nat.succ_ne_zero _)).mpr
    rw [Nat.cast_succ,hcast]
    have hh := (lt_div_iff₀ hV).mpr (lt_of_not_ge hcrit)
    linarith only [hh]

noncomputable def collisionExcess (A : Finset ℕ) (c : ℕ → ℕ) : ℕ := by
  classical
  let s := (A.filter (fun d => 0 < c d)).card
  let M := ∑ d ∈ A, (c d : ℝ)
  let V := ∑ d ∈ A, (c d : ℝ)^2
  exact if M^2 ≤ ((s : ℝ)-1)*V then s-2 else 0

noncomputable def childMultiplicity (b j r : ℕ) (P : Finset ℕ) (d : ℕ) : ℕ :=
  ((compatiblePairs (b^j) P r).filter (fun pq => (pq.1+pq.2)/b^j % b = d)).card

open scoped Classical in
private theorem next_loss_excess (b j r : ℕ) (P A : Finset ℕ) (hb : 0 < b) (hr : r < b^j)
    (hA : A ⊆ Finset.range b) :
    ⌊nextLossBound b j r P A⌋₊ ≤ (A.filter (fun d => lostAtDigit b hb j P (r+b^j*d))).card +
      collisionExcess A (childMultiplicity b j r P) := by
  classical
  let Q := b^j
  let B := compatiblePairs Q P r
  let f := fun pq : ℕ × ℕ => (pq.1+pq.2)/Q % b
  let c := childMultiplicity b j r P
  let M := B.filter (fun pq => f pq ∈ A)
  let S := A.filter (fun d => 0 < c d)
  let E := A.filter (fun d => lostAtDigit b hb j P (r+Q*d))
  by_cases hz : B.card = 0
  · simp only [nextLossBound,show (compatiblePairs (b^j) P r).card = 0 from hz,ite_true,Nat.floor_zero,zero_le]
  have hpar (d : ℕ) : (compatiblePairs Q P (r+Q*d)).card = B.card := by
    rw [compatible_congr Q P (show Nat.ModEq Q (r+Q*d) r by simp [Nat.ModEq])]
  have hchild (d : ℕ) (hd : d ∈ A) : (compatiblePairs (b^(j+1)) P (r+Q*d)).card = c d := by
    rw [pow_succ]
    apply congrArg Finset.card
    ext pq
    rw [Finset.mem_filter]
    exact child_pair_iff b Q r d hb (pow_pos hb _) hr (Finset.mem_range.mp (hA hd)) P pq
  have hE : E = A \ S := by
    ext d
    by_cases hd : d ∈ A
    · simp only [E,S,Finset.mem_filter,Finset.mem_sdiff,hd,true_and,lostAtDigit_iff,hchild d hd]
      change (0 < (compatiblePairs Q P (r+Q*d)).card ∧ c d = 0) ↔ ¬ 0 < c d
      rw [hpar]; omega
    · simp [E,hd]
  have hm : M.card = ∑ d ∈ A, c d := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := A) (fun x hx => (Finset.mem_filter.mp hx).2 : (M : Set (ℕ × ℕ)).MapsTo f A)]
    apply Finset.sum_congr rfl
    intro d hd
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter]
    change (x ∈ M ∧ f x = d) ↔ x ∈ B ∧ f x = d
    simp only [M,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx,_⟩,he⟩; exact ⟨hx,he⟩
    · rintro ⟨hx,he⟩; exact ⟨⟨hx,he ▸ hd⟩,he⟩
  let V := ∑ d ∈ A, (c d : ℝ)^2
  have hraw : nextLossBound b j r P A ≤ (A.card : ℝ)-(M.card : ℝ)^2/V := by
    unfold nextLossBound
    rw [ite_eq_right hz]
    exact min_le_left _ _
  refine (Nat.floor_mono hraw).trans ?_
  change _ ≤ E.card+collisionExcess A c
  rw [hE,Finset.card_sdiff_of_subset (Finset.filter_subset _ _),hm,Nat.cast_sum]
  exact collision_rounding A c

private theorem collisionExcess_two (A : Finset ℕ) (c : ℕ → ℕ) (h : A.card ≤ 2) :
    collisionExcess A c = 0 := by
  have hh := Finset.card_le_card (Finset.filter_subset (fun d => 0 < c d) A)
  dsimp [collisionExcess]
  split <;> omega

-- Split each weighted layer into pairs of digit values before taking
-- its collision bound. The integer charge is then exactly the true
-- loss, even when the original layer had arbitrarily many digits.
noncomputable def pairedCharge (b j r : ℕ) (P A : Finset ℕ) : ℕ :=
  ∑ k ∈ A.image (fun d => d/2), ⌊nextLossBound b j r P (A.filter (fun d => d/2 = k))⌋₊

open scoped Classical in
/-- For a fixed residue, the rounded pair charge counts exactly the next digits that lose all compatible pairs. -/
theorem paired_charge_exact (b j r : ℕ) (hb : 0 < b) (hr : r < b^j)
    (P A : Finset ℕ) (hA : A ⊆ Finset.range b) :
    pairedCharge b j r P A = (A.filter (fun d => lostAtDigit b hb j P (r+b^j*d))).card := by
  classical
  let lost := fun d => lostAtDigit b hb j P (r+b^j*d)
  let E := A.filter lost
  change _ = E.card
  rw [Finset.card_eq_sum_card_fiberwise (f := fun d : ℕ => d/2) (t := A.image (fun d => d/2))
    (fun d hd => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hd).1 : (E : Set ℕ).MapsTo (fun d => d/2) _)]
  apply Finset.sum_congr rfl
  intro k _
  let G := A.filter (fun d => d/2 = k)
  have hg : G ⊆ Finset.range b := (Finset.filter_subset _ _).trans hA
  have htwo : G.card ≤ 2 := by
    have hs : G ⊆ Finset.Ico (2*k) (2*k+2) := by
      intro d hd
      have hh := (Finset.mem_filter.mp hd).2
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    simpa using Finset.card_le_card hs
  have he : E.filter (fun d => d/2=k) = G.filter lost := by
    ext d; simp only [E,G,Finset.mem_filter]; tauto
  rw [he]
  refine le_antisymm ?_ (Nat.le_floor (next_loss_bound b j r P G hb hr hg))
  have hh := next_loss_excess b j r P G hb hr hg
  simpa only [collisionExcess_two _ _ htwo,Nat.add_zero] using hh

open scoped Classical in
/-- Summing the pair charge by digit blocks recovers the exact number of first losses in the layer. -/
theorem paired_level_exact (b j L : ℕ) (hb : 0 < b) (T : Finset ℕ) :
    digitLayers b j L T (fun v A => pairedCharge b j v.2 (oddWindow (2*L*v.1) (2*L-1)) A) =
      (T.filter (fun n => lostAtDigit b hb j (oddWindow (targetCellStart L n) (2*L-1)) n)).card := by
  rw [level_loss_layers _ _ _ hb T]
  apply le_antisymm <;> apply digitLayers_compare <;> intro v hv A _ hA <;>
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hv
  · exact (paired_charge_exact b j _ hb (Nat.mod_lt _ (pow_pos hb _)) _ A hA).le
  · exact (paired_charge_exact b j _ hb (Nat.mod_lt _ (pow_pos hb _)) _ A hA).ge

end
end DigitalCentralArchive.PairedDigitLoss
