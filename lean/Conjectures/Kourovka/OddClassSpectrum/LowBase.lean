import Mathlib

namespace OddSpectrum

def HasCount (t : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ Odd (Nat.card G) ∧
     (∃ x y : G, x*y ≠ y*x) ∧ Nat.card (ConjClasses G) = t

namespace Frobenius

variable {K : Type} [Field K]

structure Aff (D : Subgroup Kˣ) where
  x : K
  a : D

variable (D : Subgroup Kˣ)

instance : Group (Aff D) where
  mul g h := ⟨g.x + g.a.val.val * h.x, g.a * h.a⟩
  one := ⟨0, 1⟩
  inv g := ⟨-(g.a.val.inv * g.x), g.a⁻¹⟩
  mul_assoc g h i := by
    change Aff.mk ((g.x + g.a.val.val * h.x) + (g.a.val.val * h.a.val.val) * i.x)
      (g.a * h.a * i.a) = Aff.mk (g.x + g.a.val.val * (h.x + h.a.val.val * i.x))
      (g.a * (h.a * i.a))
    rw [mul_assoc, mul_assoc, mul_add, add_assoc]
  one_mul g := by
    change Aff.mk (0 + (1 : K) * g.x) (1 * g.a) = g
    rw [one_mul, zero_add, one_mul]
  mul_one g := by
    change Aff.mk (g.x + g.a.val.val * 0) (g.a * 1) = g
    rw [mul_zero, add_zero, mul_one]
  inv_mul_cancel g := by
    change Aff.mk (-(g.a.val.inv * g.x) + g.a.val.inv * g.x) (g.a⁻¹ * g.a) =
      Aff.mk (0 : K) (1 : D)
    rw [neg_add_cancel, inv_mul_cancel]

def coords : Aff D ≃ K × D where
  toFun g := (g.x, g.a)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Line (a b : K) := {p : K × K // a * p.1 = b * p.2}

def lineRight (a b : K) (h : a ≠ 0) : Line a b ≃ K where
  toFun p := p.val.2
  invFun y := ⟨(b*y/a, y), mul_div_cancel₀ (b*y) h⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change b * p.val.2 / a = p.val.1
      rw [← p.property, mul_div_cancel_left₀ _ h]
    · rfl
  right_inv _ := rfl

def lineSwap (a b : K) : Line a b ≃ Line b a where
  toFun p := ⟨(p.val.2, p.val.1), p.property.symm⟩
  invFun p := ⟨(p.val.2, p.val.1), p.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem commute_iff (g h : Aff D) :
    Commute g h ↔ (1-h.a.val.val)*g.x = (1-g.a.val.val)*h.x := by
  rw [sub_mul, sub_mul, one_mul, one_mul, sub_eq_sub_iff_add_eq_add]
  constructor
  · intro e
    exact congrArg Aff.x e
  · intro e
    change Aff.mk (g.x + g.a.val.val * h.x) (g.a * h.a) =
      Aff.mk (h.x + h.a.val.val * g.x) (h.a * g.a)
    rw [e, mul_comm g.a]

def splitPairs :
    {p : Aff D × Aff D // Commute p.1 p.2} ≃
      Σ z : D × D, Line (1-z.2.val.val) (1-z.1.val.val) where
  toFun p := ⟨(p.val.1.a, p.val.2.a), ⟨(p.val.1.x, p.val.2.x),
    (commute_iff D _ _).mp p.property⟩⟩
  invFun p := ⟨(⟨p.2.val.1, p.1.1⟩, ⟨p.2.val.2, p.1.2⟩),
    (commute_iff D _ _).mpr p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem coeff_ne (a : D) (h : a ≠ 1) : 1 - a.val.val ≠ 0 := by
  intro e
  exact h (Subtype.ext (Units.ext (sub_eq_zero.mp e).symm))

open scoped Classical in
theorem slice_card {d e : ℕ} (he : Nat.card K = 1 + d * e) (z : D × D) :
    Nat.card (Line (1-z.2.val.val) (1-z.1.val.val)) =
      Nat.card K + if z = (1,1) then Nat.card K * (d * e) else 0 := by
  by_cases h : z = (1,1)
  · rw [ite_eq_left h]
    subst z
    have hline : Nat.card (Line (1-(1 : K)) (1-1)) = Nat.card (K × K) := by
      apply Nat.card_congr
      exact Equiv.subtypeUnivEquiv (fun p => by simp)
    change Nat.card (Line (1-(1 : K)) (1-1)) = _
    rw [hline, Nat.card_prod, he]
    ring
  rw [ite_eq_right h, add_zero]
  by_cases ha : z.2 = 1
  · have hn : z.1 ≠ 1 := fun hx => h (Prod.ext hx ha)
    exact Nat.card_congr ((lineSwap _ _).trans (lineRight _ _ (coeff_ne D _ hn)))
  exact Nat.card_congr (lineRight _ _ (coeff_ne D _ ha))

theorem aff_card : Nat.card (Aff D) = Nat.card K * Nat.card D :=
  (Nat.card_congr (coords D)).trans (Nat.card_prod _ _)

theorem class_card [Finite K] {d e : ℕ} (hc : Nat.card D = d)
    (he : Nat.card K = 1 + d * e) : Nat.card (ConjClasses (Aff D)) = d + e := by
  classical
  let : Fintype D := Fintype.ofFinite D
  have hn : 0 < Nat.card (Aff D) := by
    rw [aff_card]
    exact Nat.mul_pos Finite.card_pos Finite.card_pos
  apply Nat.eq_of_mul_eq_mul_right hn
  rw [← card_comm_eq_card_conjClasses_mul_card, Nat.card_congr (splitPairs D),
    Nat.card_sigma, aff_card]
  simp_rw [slice_card D he]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ← Nat.card_eq_fintype_card,
    Nat.card_prod, hc]
  ring

theorem noncomm [Finite K] (h : 1 < Nat.card D) :
    ∃ x y : Aff D, x*y ≠ y*x := by
  let : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp h
  obtain ⟨a, ha⟩ := exists_ne (1 : D)
  refine ⟨⟨0,a⟩, ⟨1,1⟩, ?_⟩
  intro e
  have ht := (commute_iff D ⟨0,a⟩ ⟨1,1⟩).mp e
  change (1-(1 : K))*0 = (1-a.val.val)*1 at ht
  rw [mul_zero, mul_one] at ht
  exact coeff_ne D a ha ht.symm

theorem complement (q d e : ℕ) [Fact q.Prime] (he : q = 1 + d * e) :
    ∃ D : Subgroup (ZMod q)ˣ, Nat.card D = d := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  have hv : d ∣ orderOf a := by
    rw [ha, Nat.card_eq_fintype_card, ZMod.card_units]
    exact ⟨e, by omega⟩
  have hz : orderOf a ≠ 0 := by rw [ha]; exact Finite.card_pos.ne'
  refine ⟨Subgroup.zpowers (a ^ (orderOf a / d)), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_orderOf_div hz hv]

end Frobenius

theorem frobenius (q d e : ℕ) (hp : q.Prime) (ho : Odd q) (hd : Odd d)
    (h1 : 1 < d) (he : q = 1 + d * e) : HasCount (d + e) := by
  let : Fact q.Prime := ⟨hp⟩
  obtain ⟨D, hc⟩ := Frobenius.complement q d e he
  have hq : Nat.card (ZMod q) = q := by rw [Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨Frobenius.Aff D, inferInstance, ?_, ?_, ?_, ?_⟩
  · exact Finite.of_equiv (ZMod q × D) (Frobenius.coords D).symm
  · rw [Frobenius.aff_card, hq, hc]
    exact ho.mul hd
  · exact Frobenius.noncomm D (hc.symm ▸ h1)
  · exact Frobenius.class_card D hc (hq.trans he)

theorem HasCount.mul {t s : ℕ} (ht : HasCount t) (hs : Odd s) : HasCount (t*s) := by
  obtain ⟨G, g, hfin, hg, ⟨x, y, ne⟩, rfl⟩ := ht
  let : NeZero s := ⟨hs.pos.ne'⟩
  let H := Multiplicative (ZMod s)
  have hc : Nat.card H = s := by
    change Nat.card (ZMod s) = s
    rw [Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨G × H, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [Nat.card_prod, hc]
    exact hg.mul hs
  · exact ⟨(x,1), (y,1), fun e => ne (congrArg Prod.fst e)⟩
  · have hp := commProb_prod G H
    rw [commProb_eq_one (M := H), mul_one, commProb_def', commProb_def',
      Nat.card_prod, hc, Nat.cast_mul] at hp
    have hpos : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.pos.ne'
    have spos : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.pos.ne'
    rw [div_eq_div_iff (mul_ne_zero hpos spos) hpos] at hp
    rw [mul_comm (Nat.card G : ℚ) (s : ℚ), ← mul_assoc] at hp
    exact_mod_cast mul_right_cancel₀ hpos hp

theorem cover (h9 : HasCount 9) (prime : ∀ p : ℕ, p.Prime → 3 < p → HasCount p)
    (t : ℕ) (ht : 3 < t) (ho : Odd t) : HasCount t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    obtain ⟨p, hp, d⟩ := Nat.exists_prime_and_dvd (n := t) (by omega)
    obtain ⟨m, rfl⟩ := d
    obtain ⟨op, om⟩ := Nat.odd_mul.mp ho
    have h2 := hp.two_le
    have hodd := Nat.odd_iff.mp op
    by_cases h3 : 3 < p
    · exact (prime p hp h3).mul om
    have ep : p = 3 := by omega
    subst p
    by_cases hm : 3 < m
    · rw [mul_comm]
      exact (ih m (by omega) hm om).mul op
    have em : m = 3 := by have := Nat.odd_iff.mp om; omega
    subst m
    exact h9

theorem splice (h9 : HasCount 9)
    (low : ∀ p : ℕ, p.Prime → 3 < p → p < 10^7 → HasCount p)
    (middle : ∀ t : ℕ, Nat.Coprime t 6 → 10^7 ≤ t → t < 10^15 → HasCount t)
    (upper : ∀ t : ℕ, Odd t → 10^15 ≤ t → HasCount t) :
    (by
  classical
  exact
    ∀ t : ℕ, 3 < t → Odd t →
      ∃ (G : Type) (_ : Group G), Finite G ∧ Odd (Nat.card G) ∧
        (∃ x y : G, x*y ≠ y*x) ∧ Nat.card (ConjClasses G) = t) := by
  refine cover h9 (fun p hp h => ?_)
  by_cases hlo : p < 10^7
  · exact low p hp h hlo
  by_cases hhi : p < 10^15
  · apply middle p _ (by omega) hhi
    apply hp.coprime_iff_not_dvd.mpr
    change ¬p ∣ 2 * 3
    exact fun hdiv => (hp.dvd_mul.mp hdiv).elim
      (fun h2 => (not_le.mpr (by omega : 2 < p)) (Nat.le_of_dvd (by decide) h2))
      (fun h3 => (not_le.mpr h) (Nat.le_of_dvd (by decide) h3))
  · exact upper p (hp.odd_of_ne_two (by omega)) (by omega)

private def wheelStep (i w : ℕ) : ℕ :=
  if Nat.gcd (i + 1) w = 1 then w * (i + 1) else w

-- Test the gcd before the next call to keep the kernel stack shallow.
private def wheelScan (n i a : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ w => w)
    (fun _ next j w => if Nat.gcd (j + 1) w = 1 then
      next (j + 1) (w * (j + 1)) else next (j + 1) w) n i a

/-- Product of the distinct primes up to and including M. -/
def wheel (M : ℕ) : ℕ := wheelScan M 0 1

private theorem wheel_step_prime (n : ℕ) :
    wheelStep n (primorial n) = primorial (n + 1) := by
  unfold wheelStep
  have hs : primorial (n + 1) = primorial n * (if (n + 1).Prime then n + 1 else 1) := by
    simp only [primorial, Finset.prod_filter, Finset.prod_range_succ]
  rw [hs]
  by_cases hp : (n + 1).Prime
  · have hg : Nat.gcd (n + 1) (primorial n) = 1 :=
      hp.coprime_iff_not_dvd.mpr fun hd =>
        Nat.not_succ_le_self n (hp.dvd_primorial_iff.mp hd)
    rw [ite_eq_left hp, ite_eq_left hg]
  rw [ite_eq_right hp, mul_one]
  by_cases h1 : n + 1 = 1
  · simp [h1]
  have ha := Nat.minFac_prime h1
  have hle : (n + 1).minFac ≤ n :=
    Nat.le_of_lt_succ ((Nat.not_prime_iff_minFac_lt (by omega)).mp hp)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd (n + 1)) (ha.dvd_primorial_iff.mpr hle)
  refine ite_eq_right fun hg => ?_
  rw [hg] at hd
  exact ha.not_dvd_one hd

private theorem wheel_scan_succ (n i a : ℕ) :
    wheelScan (n + 1) i a = wheelScan n (i + 1) (wheelStep i a) := by
  change (if Nat.gcd (i + 1) a = 1 then wheelScan n (i + 1) (a * (i + 1))
    else wheelScan n (i + 1) a) = _
  unfold wheelStep
  split <;> rfl

private theorem wheel_scan_prime (n i : ℕ) :
    wheelScan n i (primorial i) = primorial (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [wheel_scan_succ, wheel_step_prime, ih, Nat.succ_add, Nat.add_succ]

theorem wheel_eq_primorial (M : ℕ) : wheel M = primorial M := by
  simpa only [wheel, primorial_zero, Nat.zero_add] using wheel_scan_prime M 0

theorem wheel_pass {p M : ℕ} (hp : p.Prime) (h : M < p) :
    Nat.gcd p (wheel M) = 1 := by
  rw [wheel_eq_primorial]
  exact hp.coprime_iff_not_dvd.mpr fun hd => h.not_ge (hp.dvd_primorial_iff.mp hd)

theorem wheel_prime {q M : ℕ} (ho : 1 < q) (hlt : q < M * M)
    (hg : Nat.gcd q (wheel M) = 1) : q.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime ho.ne'
  have hsq := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt ho) hn
  rw [sq] at hsq
  have hle : q.minFac ≤ M := by
    by_contra! h
    exact hlt.not_ge ((Nat.mul_le_mul h.le h.le).trans hsq)
  rw [wheel_eq_primorial] at hg
  have hd := Nat.dvd_gcd (Nat.minFac_dvd q) (hp.dvd_primorial_iff.mpr hle)
  rw [hg] at hd
  exact hp.not_dvd_one hd

theorem affineSplit {p h : ℕ} (hp : Odd p) (hh : 2 ≤ h) (hr : h + 3 ≤ p)
    (hq : (1 + h * (p - h)).Prime) : HasCount p := by
  have h1 := Nat.le_sub_of_add_le (show 2 + h ≤ p by omega)
  have ho : Odd (1 + h * (p - h)) := by
    rw [Nat.odd_iff, Nat.add_mod, Nat.mul_mod]
    rw [Nat.odd_iff] at hp
    have hc : (p - h) % 2 = 0 ∨ h % 2 = 0 := by omega
    rcases hc with hc | hc <;> rw [hc] <;> simp
  have he : h + (p - h) = p := by omega
  by_cases oh : Odd h
  · exact he ▸ frobenius (1 + h * (p - h)) h (p-h) hq ho oh hh rfl
  · have ok : Odd (p - h) := by rw [Nat.odd_iff] at hp oh ⊢; omega
    have he' : p - h + h = p := by omega
    exact he' ▸ frobenius (1 + h * (p - h)) (p-h) h hq ho ok h1 (by rw [mul_comm])

theorem nine : HasCount 9 := frobenius 19 3 6 (by decide) (by decide) (by decide) (by decide) rfl

def early (p : ℕ) : Bool :=
  if 163 < p then p.gcd (wheel 163) == 1
  else if 13 < p then p.gcd (wheel 13) == 1
  else if 4 < p then p.gcd (wheel 4) == 1
  else decide p.Prime

theorem early_ok {p : ℕ} (hp : p.Prime) : early p = true := by
  unfold early
  split
  · exact beq_iff_eq.mpr (wheel_pass hp ‹_›)
  split
  · exact beq_iff_eq.mpr (wheel_pass hp ‹_›)
  split
  · exact beq_iff_eq.mpr (wheel_pass hp ‹_›)
  exact decide_eq_true hp

theorem early_sound {q : ℕ} (ho : 1 < q) (hu : q ≤ 26200)
    (h : early q = true) : q.Prime := by
  unfold early at h
  split at h
  · exact wheel_prime (M := 163) ho (by omega) (beq_iff_eq.mp h)
  split at h
  · exact wheel_prime (M := 13) ho (by omega) (beq_iff_eq.mp h)
  split at h
  · exact wheel_prime (M := 4) ho (by omega) (beq_iff_eq.mp h)
  exact of_decide_eq_true h

def mark (m g p : ℕ) : Bool :=
  bif Nat.blt m p then Nat.beq (Nat.gcd p g) 1 else early p

theorem mark_ok {p m : ℕ} (hp : p.Prime) : mark m (wheel m) p = true := by
  unfold mark
  cases h : Nat.blt m p with
  | false => exact early_ok hp
  | true => exact beq_iff_eq.mpr (wheel_pass hp (Nat.blt_eq.mp h))

theorem mark_sound {q m : ℕ} (hu : m ≤ 26200) (hq : 1 < q) (ht : q < m*m)
    (h : mark m (wheel m) q = true) : q.Prime := by
  unfold mark at h
  cases hs : Nat.blt m q with
  | false =>
    have hle : q ≤ m := le_of_not_gt fun hl => Bool.false_ne_true (hs.symm.trans (Nat.blt_eq.mpr hl))
    rw [hs] at h
    exact early_sound hq (hle.trans hu) h
  | true =>
    rw [hs] at h
    exact wheel_prime hq ht (beq_iff_eq.mp h)

def valid (b p h : ℕ) : Bool :=
  let q := Nat.add 1 (Nat.mul h (Nat.sub p h))
  Nat.ble 2 h && Nat.ble (Nat.add h 3) p && Nat.blt q 686440000 && mark 26200 b q

theorem valid_ok {p h : ℕ} (ho : Odd p) (hv : valid (wheel 26200) p h = true) :
    HasCount p := by
  simp only [valid, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hv
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := hv
  change h + 3 ≤ p at hb
  refine affineSplit ho ha hb (mark_sound (by decide) ?_ hc hd)
  have hh : 0 < h * (p-h) := Nat.mul_pos (by omega) (by omega)
  omega

def readDigit (bits : ℕ) : ℕ :=
  bif Nat.beq (Nat.land bits 7) 7 then
    bif Nat.beq (Nat.land bits 63) 63 then
      Nat.add 16 (Nat.land (Nat.shiftRight bits 6) 63)
    else Nat.add 9 (Nat.land (Nat.shiftRight bits 3) 7)
  else Nat.add 2 (Nat.land bits 7)

def dropDigit (bits : ℕ) : ℕ :=
  bif Nat.beq (Nat.land bits 7) 7 then
    bif Nat.beq (Nat.land bits 63) 63 then Nat.shiftRight bits 12
    else Nat.shiftRight bits 6
  else Nat.shiftRight bits 3

def gridRow (a b n p bits : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ z => Nat.beq z 0)
    (fun _ go r z =>
      bif mark 3163 a r then
        bif valid b r (readDigit z) then go (Nat.add r 210) (dropDigit z) else false
      else go (Nat.add r 210) z) n p bits

private theorem grid_step (a b n p bits : ℕ) :
    gridRow a b (n+1) p bits =
      if mark 3163 a p then
        if valid b p (readDigit bits) then gridRow a b n (p+210) (dropDigit bits) else false
      else gridRow a b n (p+210) bits := by
  change (bif mark 3163 a p then
      bif valid b p (readDigit bits) then gridRow a b n (p+210) (dropDigit bits)
      else false
    else gridRow a b n (p+210) bits) = _
  cases mark 3163 a p <;> cases valid b p (readDigit bits) <;> rfl

def gridCovered (n p : ℕ) : Prop :=
  ∀ i : ℕ, i < n → (p+210*i).Prime → Odd (p+210*i) → HasCount (p+210*i)

theorem grid_row_ok {n p bits : ℕ}
    (hv : gridRow (wheel 3163) (wheel 26200) n p bits = true) : gridCovered n p := by
  induction n generalizing p bits with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [grid_step] at hv
    intro i hi hpr hodd
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero] at hpr hodd ⊢
      rw [ite_eq_left (mark_ok hpr)] at hv
      split at hv
      · exact valid_ok hodd ‹_›
      · contradiction
    | succ j =>
      rw [show p + 210 * (j+1) = p+210+210*j by omega] at hpr hodd ⊢
      split at hv
      · split at hv
        · exact ih hv j (by omega) hpr hodd
        · contradiction
      · exact ih hv j (by omega) hpr hodd

def gridLength (top p : ℕ) : ℕ := (top + 209 - p) / 210

def rowBits (bits : ℕ) : ℕ := (bits / 131072) % (2 ^ (bits % 131072))

def dropRow (bits : ℕ) : ℕ := (bits / 131072) / (2 ^ (bits % 131072))

def grid (a b top n p bits : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ z => z == 0)
    (fun _ go r z =>
      if Nat.gcd r 210 = 1 then
        if gridRow a b (gridLength top r) r (rowBits z) then go (r+1) (dropRow z)
        else false
      else go (r+1) z) n p bits

private theorem grid_succ (a b top n p bits : ℕ) :
    grid a b top (n+1) p bits =
      if Nat.gcd p 210 = 1 then
        if gridRow a b (gridLength top p) p (rowBits bits)
        then grid a b top n (p+1) (dropRow bits) else false
      else grid a b top n (p+1) bits := rfl

private theorem grid_check {top n p bits : ℕ}
    (hv : grid (wheel 3163) (wheel 26200) top n p bits = true) :
    ∀ i : ℕ, i < n → Nat.gcd (p + i) 210 = 1 →
      gridCovered (gridLength top (p+i)) (p+i) := by
  induction n generalizing p bits with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [grid_succ] at hv
    intro i hi hg
    cases i with
    | zero =>
      rw [Nat.add_zero] at hg ⊢
      rw [ite_eq_left hg] at hv
      split at hv
      · exact grid_row_ok ‹_›
      · contradiction
    | succ j =>
      rw [show p + (j+1) = p+1+j by omega] at hg ⊢
      split at hv
      · split at hv
        · exact ih hv j (by omega) hg
        · contradiction
      · exact ih hv j (by omega) hg

def band (lo hi : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → lo ≤ p → p < hi → HasCount p

theorem grid_ok {lo hi bits : ℕ}
    (hv : grid (wheel 3163) (wheel 26200) hi 210 lo bits = true) : band lo hi := by
  intro p hp h7 hlow htop
  let i := (p-lo) % 210
  let j := (p-lo) / 210
  have hi' : i < 210 := Nat.mod_lt _ (by decide)
  have eq : p = lo+i+210*j := by dsimp [i,j]; omega
  have hc : Nat.gcd p 210 = 1 := by
    have h := wheel_pass hp h7
    rwa [show wheel 7 = 210 by decide +kernel] at h
  have hg : Nat.gcd (lo+i) 210 = 1 := by
    have he : Nat.gcd (lo+i) 210 ∣ p := by
      rw [eq]
      exact dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    have hd := Nat.dvd_gcd he (Nat.gcd_dvd_right (lo+i) 210)
    rw [hc] at hd
    exact Nat.dvd_one.mp hd
  have hj : j < gridLength hi (lo+i) := by unfold gridLength; omega
  have hh := grid_check hv i hi' hg j hj
  rw [← eq] at hh
  exact hh hp (hp.odd_of_ne_two (by omega))

theorem band_append {a b c : ℕ} (h : band a b) (k : band b c) : band a c := by
  intro p hp h7 hlow htop
  by_cases hlt : p < b
  · exact h p hp h7 hlow hlt
  exact k p hp h7 (by omega) htop

theorem band_complete {hi : ℕ} (a : band 8 hi)
    (p : ℕ) (hp : p.Prime) (h0 : 3 < p) (h1 : p < hi) : HasCount p := by
  by_cases h7 : 7 < p
  · exact a p hp h7 h7 h1
  have oddp := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h : p = 5 ∨ p = 7 := by omega
  rcases h with rfl | rfl
  · exact frobenius 7 3 2 (by decide) (by decide) (by decide) (by decide) rfl
  exact frobenius 11 5 2 (by decide) (by decide) (by decide) (by decide) rfl



theorem wheel_3163 : wheel 3163 = 0xad01a6ac8ab9b2b4e76ae43772a74df623a255eb522d69f39508b4a283ebba50be70e453bcca5ac7c98b3a8af954872c4a417caece5cd313bc4267fcf06a680ed89eb602ed026cb725518496a05bc0d5a7275fb3d150c9aaf9466127023b1190c4c2723805e826ff70a6d70ca443444b725d44c3ffc08b33fe89a4c4fb361eda34368bc2e14639858ae0b170968852a40107ac5a73d902904a3a15a95e292fbb4f12d4a6337bbafc45b991e9f60acb8dc83e345e114740a9cf944cf438a1bbdf8031d81401a34697aaeb1fe41d92e46dd64e327c9ccd6575447e83a6d16ecb6c716f811f64313929cdcd42f80ab72046ee1571967f855efcaa3d2b43189b88932d1c8cb04e9d2debf5d38f5c08aa92d3efe65084c01d1b9f2609da14cd0cb5ce99ef6a4076ca841a75277ec9930d7dbb48ea509ed91dc73cb3f163be690c012c86c08fc7921b70084ea900fa45e78a19551fb38e9dc032ed8c86b5bd867731f4c08fec74d1bc62e0de8fb13171bcd6e04694e6d6d8dd935d9e4f605c2940e69ca8076dc833ed2b7660439b1640db9e70cf200fe54f1d83ba0287ef5b9ba9b9419f421e2547f37691e842d8a6bdf145393633efdc33aaff2acae68a475bbc5ee93f748dd7d4c8e3120139e36e4ad74fa7b3c8118717b601cfeab7785854768c1e6bbc118293a2cd2cc760fcf61a8b29126f449fa27de02a35c58a859ef3a62748c74f74451540d61fc0cf1d191dc1354d3c5e680ea67af224ea4adf6b4df8afcef4db12975896cc9726a := by
  decide +kernel

theorem wheel_26200 : wheel 26200 = 0x1b0def1cd6427e96d25c3e8ac2c990aae51bc6859c1a3f1d734a44c8ab834518f11c9d2e7803f54ec18db6c4a6fcd036a17754a76d09d30d5d206066d5aa905ab22a6bc70cbb2846b553055648e147771bb06a2fc5dabb4e95a6b9ecc60c9300467b0e91e9c8e911937eaa9b615666f2ec4544ad375365f9db62aa98a8cdfb0f78e64d52aff4cc5decb558d1263a092d82a60f6b9bc2893b8be39244d010779aff3bd07705abdabcbd236c120e3b7c3c5e6ce0d1060f8d25b6d2e7a7a2e3b967fc3ec4fa9acddae32940d18af428fa435c252d6f8f238a52922a461dc99337dcbd13e7c0b84080fb18830c23f0469e3c05358d3d5fc9046cc5c10b488606bd96af33af6f365368e986a6df9f3d22679d7430e5683754efd1deb56348ec05985b784bdd0b90d0d6a36ea3d479d6c038396c9fd9ae27b6a6eb64ab1fe45ed007aaee508871c7f5675ff60ff77abeec12c2c58e4570550638e336ae26e9c09f7fd4cafac24ff9a2f1916be6cb31b116bcb1496602246b9fcf275fa36f36519f26c51c6b3accae26281b76d0b0d6f41f1a619a5ca111b2817d635b921bfae379508737ec10865308b68ac108bb356252f3fa00bff9043470039d307951a449f34961ee5944361d16c9f9e4554e8201705e1e44c3c68c0e7d00c20c4012d6cc8feb78daf7418d879f4e57cc66491c0bb9fe51535e7e8d6016cd705a5a77cc330e2fcb1b36a17d9ce7e15852056705a245782afb8cc02fa88ede55590bfea2470e6a2e5209f12704bd1698b5cbac7b50509a483b214a1a83294319f90413d7731904e1d1ad0d848713e36acd49389fe887e68b3709b0f18052ab0b382dbc5284eae55ab3a23df58aa2d27ae04b81fad2def37d3f4a33aa1ea00a622dc429383d248ca62f91f83a565dfe1acbafdd0fd0d0fe9d02b01ee24fea91cc6b7f6f423b2048038015c0aa6bdaa96c0e1f66fffb1f5aa6617067a39f07b9bfcf405968ea7762b6eac64a58294d4c0271710c0ec8202f3820b81271d35ad81a430e03356c824358936dcea02fcd948374e53933e462924654d245373c34b0153b381a75a5a239624e7e14df6a971232347d02e3978072ee20b5a3a4cf757bb0498e9c0d3f131b795d4a1357c57c022d8a21d4c390b6e991d6f9a9c2ca24f0c39d8d5cfdcefcfe9422ae344e2019cf86fbb92ca286205a1e1570bd7549a6ee445775d05395511fb531ac3b1e0d419bf4f743dd31c6caaa1c8e770bb46e4d20fbcd023912f5c86c74ea13cfdd66ea8944d9ae84b251ac159d1dbfaac9fc5c937f8ca49e19e399801992f328cc3fd2838211a3fd79e84f21efcffe848dd86be42515f4469829e37ce4bfd4940222da09bc448f87af0598bc79eb6c01b626a4355122d1e86264852e404dd6c9950c30118fb662fc723d064fe28b080a0a0edfd7e47a898fa54113d110c6e687d004d6c4d0f048df5049225716662455e78d4d568023b4e8f6d28c72839014a7fcac2a355e33f80a0f0cb9c6d22c2e8f3d80db7b8e54d8d98acb1c47cfaf9d7fdf449a6dceac2c4691b9eb9fdb2a574e31fb4dbe58e4e38efe7e412a70c1d7b8e166c28dcce5852b30c973235e5302c78f70335913bf865db137affd3b4f5f8e092b6cd263b7671275c226947dfaf5c1a1255c80cfe21a79a898a80fd002baba301e5855511c296c1d0ee963baf5a93d56e257490fd51e571494986eee0091153e36eda08577f7e50c8b793aa47b60f47d30adc754a9d2f039c8d44f0324d1a4ade2996b784390fed4d1951878e940fb498b1fa33d1e7fa8e91bbd2ef0a54b81b3f454492c0b9c752c6f704cebefbc9a4b4026c67310f7b9dae9c7ad1214f842cf54c82f0e7baf9617fcc980edbe7597d16e4bad4c6be3e49a35ca540f3fb6b6d99fe980b6df1bd26b79f2cb98776f22964c9be24f2a3d7d07fbaa788653ee0d277485681fcbe6057848941e0622b6a5d8e39954c5e8544737918a1bd57af585378aa2817129185478677ecb964fe1bb4ace609484093b7991646a7877a7ce05ab16f78bfae25dfa89d81705e6b06df0b53352ad5dd085bdc84aceeabf8c0dfccd9a0e94c0246466783613d5da29f3a5cfdf96118e93e523fdff8396b50a60dfa48a7920fbcccbd4ab2505a2a705596fd7eba56afe68eb627725f70698362717e5ad6396f6dfa3b862cd8c8b3d6018c5790379fdeee0eb4b47baf7c395d705c3cf6a2af8716ee6f840977265bcafb7edb281e354fb119d13bad763e6238b440c7c892b1b108d49caa5c59f4b3d3a7174488a2e0d9296e755d93e12e18345aadbdf594da084f4bd9dc7302371a5d9f98840dc2469ed050e67c091b0737b1aab121e58a71590e1c247d2330488ac3a8f6569dcee75d419f4efaa6eb900bb57e919588cba7cc2f0da8accbf8a74287a96de825bda34cad7a48fd2f3892eeff4301177e95e2faa346ea39da85718928ac4dabeb8b6ba7ddaf120b9a865d20956fbb9defca31b2bc37501f32eb99776655556ce4e54f05776cc3a75cd74806945e42d57a2cbbd99b1a173009e4856bcbb9ccac7084be468af8850e0e84eec863756ac5836b08133bb7525d635797970eecbcf769b7b3d698431dbc0bb54772ccf107272bc588a980556a0a36aab984cc3583601f8c03e8ad770dd4d806fae7afbedde4ed7122babc4e1588b2d32bf1e15ce0bd2f4af7fe0c5e693a6e76d0e26eb584ee9faca76bfb0c122cac9eb59658b102b963ae5887d7cb19fe820b36fb512fc2e66d31dc7ef1bf667c9316fc9e7d7638822590ed15b671f0c43b4b5b879c44bd0339bba05edc6a15c6173a35efc74bc25115d3fc306e151d0d2f3033e071f2dfc6a8418c233ac7d20d2fb63b40bf9a4f2beddd3b514fc09521590921ca671d2af58a225d01b4108a7fccc0a1eed3d0e342ecd65c45e3eb0bd849c7c1fe8b843067c0ef19df011eb302d1a192523d9f74b9eb8b3be4fae9329c1c9cc6c94b2fdf4b2ade45b1a0c6a5e8617b64e14a3ccc40d5d87fc143cc9ad500b4d2e215187388023f5de69d91b9b6b9138bf5657512dfd104892820d017162ee43065920445d17cd84e27e7d329a8b023823f370556906e7eb1e48fbbfc9c18f5fe3702f3fcbc38e05336d55c4adb5fab25c7b20f15c55e9d9ac475658e8deed05238e9ba855681033f94c8f9cfb4d310372e9f445c74e46788beadf67cfa3812c86e81eb50d61ca8e10997019b0e8fe2132ed79db0a92332b98698e0446a8c157f6943e26ea3db0dc41bc6eb2b540a94e3a78a4bb764663112e7246e6c641171cc0285ae64dd85583b489791026a1816f3f4351cce7d2f4c88dcc14e98f0dd0fecb8c2f3d3eb2faf3471723c6890a2219c5730ec33f0c453f59270492449aea05e2146cebb79e49da2f0df16e545a287048277926f042590399989132b61e5ef10a8eb3b9ac4263edc1bf3b24b05d05672e209527560b1fbd920ccb1457eaf8b89cc0ac43155506024536f95e4956ea3fc6922027ae11b017aa1887aeaa799c36452cbcbd3c4e7665153e40b6c8f3bcba960931eadf2c07f6beb02e6c478688069b9180abc5624f412648f66029669ba53d76f7f5fb923ab931235bd8d791cd4854e2b55fa679bf92ca78a4b4f6fc361bb748ce2c2fb3d09dcb53bf1c87c8e1e46a6aa91317d9065ddc01e606514ffe5fe4be7c396c380ee393d651ffc3b8acebefb0997fb333b12fd32fedef39e50df208ee379c5786687d12c52cdc0553110070d065b2086c981292b8c42a168707d2ded4d5b6917727f4fb26509b93b99aba4e61193443ae965ad1386f11ba58b53ab8193b0a4079993e86db43dd7317361b428c6ddc5ae6d513c7f9a8a8ce79b92cbc8eb304ba8fb884f28afc19ed50da4b361d5d6387d71bc3c1fbf6a1ec63f8bcc32d2fd7cb5ad21c9e5c1847b8880fe7e7d8fb479175c714fc559425b2af829e07f3df1294fcd46296acfeb9faff42d514cbdd18b4c3f700fb1c99f61ccb87ed3b5b59838677204365367298e1948a5efde9b28a16b1c1d3cf6cd0b39066b652d831a84d54c703cb57b7542348ac4adab1376f4f6663f1f32b492635012122c10de285b45a359ff0784423386be3d52f3fe8b8b5ca308ba2d4e222e4e471ce9b7585da8ccc2267a2374ba35cb0a1704bbf701414608d64d5068f125c9724dffffc89222775e58358154cf752b7c73e13142877206ed52be40ffc002bd87989f371ec8768d3bfaaff4c64b8fc2b99dc136998c8c679eea81f95ef911fbf2076d7ceef8cf12803fc024dc317bd71b0fee6447251a0777f5649abe33476e7b65a0ea08eaef33bc8a24f5c77d64dfc856d30a769038e7252d492d628572ee74c832ab70ac3c041599428c89504388be1e7e97d0d61b4725ddb137cb38b4aec97d2e85369dde46f2228c9db24c931e499af444d995fff981a1f2c3ca65390ee7917d3cef3b93c722da73820c7477a0c4eb0579558d3aa2004d60586773ac06bded9338face27f262e03b133347d441966e42069a759d8aa286640fddebdac3c179e8f4fb855e4a7d92399a07ce4554c0db22a2651a77b99545eb28a76a604f7531d4abea52a4f394d5b31d5caea8d58b152a14ac38b41abf55c1b1d72b032d69c1ef2f236eff1cd01185227e1e41a9626511d9535fd1e08f62b0c74f6d67f7921ac8b1bd9538f6748327cc7d0c035ef610589648046a1c8ac651a6fd9a45b50ce0872b29c748cb91fe612e9cc4d1ba987ce14e32d9c9a59053bf1677ea3c7fa52c502165a6596b955502e029c7304b387b1f3ac2784001fd3d33df7116d57924cb4f6be2dc68aad473eb55d88ad92b92936f697f34f05d36c8e2e8fe572c9bc42ed8b1ccdcdfe79d88ad1ab175b9e9bb9b98171d846285916c7c7d144934b2c785cfab6133dedac50b9f825b8b8921677e0b4a0192c51d686df58ab85a6e158ea99685734dc098353a95ea132a4409ffcfbd6be120013cfdca7c8643ffeff4d12a01a2fc696fc483ec88bd1682bad38183200a7c2b3a9aa952d93dd52b0f364b703298510f245370a6711fd7d0386257dc8ad0489c80faf149c636a88811bb5eb153a4a1d6cc8ef63223442ad07739043115758706c2fbc3f42a03b6de7c1c5afc609cef3e79f511c88f4fc30d4f6f20e72a3dcc67ed0029dd4760af01e23863174bda720d3a498764f0b328cb084eea91907986a86fb5f2618e14b463867e92c2c10c2255765d44c2a730325b97b0bde914ea983e7b08e63ad711d46610c1dce9ae8c5d21b72bb9a6acca049efa636493cf18295abbc98b90b8c2a0efc4e2b696da7965592c62443accee68cb15fa5dd1e39de1d37c762c2cd1be75964db053ff8d5bea9ed9b3bdfb94d4fc05379828945040001a14d073bc7b9372fbcc9c46c35e90180ace3425eca69cef86b1b68f28e257162c4e45a410e351a45de1f5fb8f9ca32a5b0ec55b16f7252fedd0065f529fd59d096908fc0bc91a36c1da7a8f761bb99e16771a317f3797782fe36c2c1f858e8065be17f51a97ab1d8fe5150c87956b253d50b04db40937d15d30780747883bf791f797d4dd85e74c4c57eadc86c61a107ab410b9ba2651c6c1fb8cad4b74c69cece7ca4c83375ab2e37d25dd6346d1c76cf6045d29a20043d1c5394216c26e7229167ec730ae2d5dc31d7b6e9281f718c20864d097f9cd36f011423aad4e38b2eb8fed4eff11414a54a85e8725a7cc3ac376b14a99025868d36152bb0fea64ade89f28904a64f45ad0a2cc47c23b8cbfc5a0f3e3acd2fc383566563312dec84797a07ad16ce8ac3e3763a432ca477c67e772270c8a80a80d8128f174186f07a9e8c8d9bd2e73644a85543fac542306ffb438359e2217698fe0424477dc3374b2826a1fd880b71f3287b5be490529075c93072740e89730a529475ae7c51a054da01d79df930cf086cb0bcb415b1bdac4615ea29de7f06e71fe955987683d3a79c78f423f9c85639857172d403a3ce776b29a28b19b7629fef85e529975ca6ef7a39834b3e500dae481df302799a182df01366ab17334d78b030ccc20f7e560231dcd6364a02ae485792d10497bfc7e43b664224aeadb0f7d9198e3006ab394b528f368996a3d2e2c115caf9e3e4b1ef3cf644dd60473c6071a49e7ece6f286b0271984e2a33613a1e9d27976edaf128104e943d9e774207029bd80d71e284bc19d7b00e1da13d6b067c2c3fa7ee01b2cea0c82c74533e09fc54c70a001d6e6ce0d26f3e4a8678f40184b62c42de28b72e9b59f6f92ef6688ee58f3c47d2fca62c54aeeb04527e9aa615ade9e99fa45fece776b6f31a5dbd236a80b3f0767793d5b06f61f8a5dd55fa5b95a4e961888bec03c46f8ad02ed44937a76780daf845280bdfb44ab702b054c524be83b2d215614397d0d3d3dbef1d0881e50eff6f985744acf9e79272caa92372c9fafc5981789a4eba799bccb5cc7708fc824e3325f81860d7205d270b8ed73cac339fd1b091ca7cc303d09d075bc7021ce8cbb2030ad5d4be94f2c32167b072ae693fd78770bbf3cffe315d0efe0e99a01b3d79032a1f2f5d9a34928ffd6c58a2e5a01bb8b23cbb1df0a3e23f51f4858f32270696666871d821c3f237f35f2eb28d96810581602 := by
  decide +kernel


end OddSpectrum
