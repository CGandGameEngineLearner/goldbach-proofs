import Conjectures.CenterManuscripts.PlaneMazurBound.Orbit
import Conjectures.Erdos.Oai14Beal.CyclicPart01

/- The cyclic estimate is from OpenAI, Beal and primes of order three,
   OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache 2.0.
   We use the Goldbach port Oai14Beal.CyclicPart01. The application to
   a primitive sum estimates an orbit of the ratios -a/b and -b/a.
   For levels at least 211 a second family of triples of multiples,
   with indices i, 3i and 4i, gives a larger average valuation. -/
/-!
A primitive sum bound from the cyclic global inequality. The local contributions use
the certified score and expense estimates of OAI.NumberTheory.Beal.Cyclic.Fiber.
-/

noncomputable section

namespace PlaneSum

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

namespace SumHeight

private def ord (p : Nat.Primes) (a : ℕ) : ℝ := a.factorization p.val

private lemma jet (p : Nat.Primes) {a : ℕ} (ha : 0 < a) :
    JExact (a : PadicAlgCl p.val) (ord p a) (ord p a - 1) := by
  rw [ord, Nat.factorization_def a p.property]
  exact JExact.natCast ha.ne'

private lemma ord_zero (p : Nat.Primes) {a : ℕ} (hu : ¬p.val ∣ a) :
    ord p a = 0 := by
  simp [ord, Nat.factorization_eq_zero_of_not_dvd hu]

private lemma ord_one (p : Nat.Primes) {a : ℕ} (ha : 0 < a) (hd : p.val ∣ a) :
    1 ≤ ord p a := by
  unfold ord
  exact_mod_cast (show 1 ≤ a.factorization p.val from
    p.property.factorization_pos_of_dvd ha.ne' hd)

private lemma jet_unit (p : Nat.Primes) {a : ℕ} (ha : 0 < a) (hu : ¬p.val ∣ a) :
    JExact (a : PadicAlgCl p.val) 0 (0 - 0) := by
  have h := (jet p ha).val
  rw [ord_zero p hu] at h
  rw [sub_zero]
  exact (JBound.natCast a).exact h

private lemma coprime_sum {a b : ℕ} (hc : a.Coprime b) :
    (a*b).Coprime (a+b) :=
  Nat.coprime_mul_iff_left.mpr
    ⟨Nat.coprime_self_add_right.mpr hc, Nat.coprime_add_self_right.mpr hc.symm⟩

private lemma min_zero (p : Nat.Primes) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    min (ord p a) (ord p b) = 0 := by
  unfold ord
  rw [← Nat.cast_min]
  change ((((a.factorization ⊓ b.factorization) : ℕ →₀ ℕ) p.val : ℕ) : ℝ) = 0
  rw [← Nat.factorization_gcd ha.ne' hb.ne', hc.gcd_eq_one]
  simp

private lemma score_lower :
    0.70260 ≤ Shape.score Fiber.three.q (Shape.hex.weightLog true) 1 ((7-1)/7) := by
  have ht : 2 * (0.70260 : ℝ) ≤
      Shape.score Fiber.three.q (Shape.hex.weightLog true) 1 ((7-1)/7) +
      Shape.score Fiber.three.q (Shape.hex.weightLog true) 1 ((7-1)/7) :=
    Fiber.valid_three.tame
  linarith only [ht]

/-- Passing to the endpoint d = 1 increases the certified score. -/
private lemma score_endpoint :
    0.7335 ≤ Shape.score Fiber.three.q (Shape.hex.weightLog true) 1 1 := by
  have hs := score_lower
  rw [Shape.score, Fiber.q] at hs ⊢
  have hq : (0:ℝ) < 15/8-1 := by norm_num
  have hr : sqrt (((7:ℝ)-1)/7 * (2*1 - (7-1)/7)) ≤ 0.98975 :=
    sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hmul := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ exp (-(Shape.hex.weightLog true) / 2) * sqrt (15/8) by positivity)
  rw [show (1:ℝ) * (2*1 - 1) = 1 by norm_num, sqrt_one, mul_one, le_div_iff₀ hq]
  linarith only [(le_div_iff₀ hq).mp hs,hmul]

/-- At primes of order at least two in the sum, use the entire depth minus one.
The shallow case includes the prime 3 at order two. -/
private lemma deep (p : Nat.Primes) {z : PadicAlgCl p.val} {t r : ℝ}
    (h : JBound (z - 1) t (t-1)) (ht : 2 ≤ t) (hr : 1 ≤ r) :
    Shape.hex.Local p Fiber.three.q z
      (0.7335 * (t-r) - Shape.hex.wild p.val / 2) := by
  have elo := Shape.hex.wild_nonneg p.val
  have ehi := Shape.hex.wild_le p.val
  have hm : Shape.hex.vd p.val < t - Shape.hex.wild p.val := by
    simp only [Shape.vd]
    linarith only [ht,ehi]
  let u := Shape.hex.depth p.val true t - 1
  have eu : u = t - 1.5 * Shape.hex.wild p.val - 1 := by
    simp only [u, Shape.depth, Shape.vf, Shape.vd, ite_true]
    ring
  rcases le_total 0 u with hu|hu
  · refine Shape.Local.scaled true u 1 0.7335 h hm hu
      (by norm_num) (by norm_num) (sub_le_self _ (by norm_num))
      (mul_le_of_le_one_right hu le_rfl) score_endpoint ?_
    simp only [Shape.vf, Shape.vd, ite_true]
    linarith only [eu,hr,elo]
  · refine Shape.Local.light true h hm ?_
    rw [min_eq_right hu]
    simp only [Shape.vf, Shape.vd, ite_true]
    linarith only [eu,hr,ht]

private lemma finite (p : Nat.Primes) {a b H : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hH : 0 < H) (cover : p.val ∣ a*b*(a+b) → p.val ∣ H) :
    Shape.hex.Local p Fiber.three.q ((a : PadicAlgCl p.val) / -(b : PadicAlgCl p.val))
      (0.7335 * (ord p (a+b) - ord p H) - Shape.hex.wild p.val / 2) := by
  by_cases hab : p.val ∣ a*b
  · have hr := ord_one p hH (cover (hab.mul_right _))
    have ht : ord p (a+b) = 0 := ord_zero p
      (fun hd => Nat.not_coprime_of_dvd_of_dvd p.property.one_lt hab hd (coprime_sum hc))
    have hxy : 1 ≤ |ord p a - ord p b| := by
      rcases p.property.dvd_mul.mp hab with h|h
      · have hb0 := ord_zero p (a := b)
          (fun hd => Nat.not_coprime_of_dvd_of_dvd p.property.one_lt h hd hc)
        rw [hb0, sub_zero]
        exact (ord_one p ha h).trans (le_abs_self _)
      · have ha0 := ord_zero p (a := a)
          (fun hd => Nat.not_coprime_of_dvd_of_dvd p.property.one_lt hd h hc)
        rw [ha0, zero_sub, abs_neg]
        exact (ord_one p hb h).trans (le_abs_self _)
    refine Shape.Local.inactive ((jet p ha).div_loss (jet p hb).neg) (by norm_num) ?_
    norm_num only [Shape.vd, Shape.n, Nat.cast_ofNat]
    exact le_min (by linarith only [ht,hr]) (by linarith only [ht,hr,hxy])
  have hau : ¬p.val ∣ a := fun h => hab (h.mul_right _)
  have hbu : ¬p.val ∣ b := fun h => hab (h.mul_left _)
  rcases le_or_gt ((a+b).factorization p.val) 1 with hs|hs
  · have htr : ord p (a+b) ≤ ord p H := by
      by_cases h : p.val ∣ a+b
      · exact le_trans (by unfold ord; exact_mod_cast hs) (ord_one p hH (cover (h.mul_left _)))
      · rw [ord_zero p h]
        exact Nat.cast_nonneg _
    refine Shape.Local.inactive ((jet_unit p ha hau).div_loss (jet_unit p hb hbu).neg)
      le_rfl ?_
    simp only [Shape.vd, sub_zero, sub_self, abs_zero, zero_div, add_zero]
    exact le_min (by linarith only [htr]) (by linarith only [htr])
  · have ht : 2 ≤ ord p (a+b) := by
      unfold ord
      exact_mod_cast (show 2 ≤ (a+b).factorization p.val from hs)
    have hd : p.val ∣ a+b := by
      by_contra hn
      rw [ord_zero p hn] at ht
      norm_num at ht
    refine deep p ?_ ht (ord_one p hH (cover (hd.mul_left _)))
    have hbu' := jet p hb
    rw [ord_zero p hbu] at hbu'
    have h := ((jet p (Nat.add_pos_left ha b)).div_loss hbu'.neg).bound
    rw [sub_zero] at h
    rw [div_sub_one (neg_ne_zero.mpr hbu'.val.ne), sub_neg_eq_add, ← Nat.cast_add]
    exact h

private lemma arch (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (σ : Qbar →+* ℂ) :
    log (‖σ a‖ ^ ((2:ℝ)/Shape.hex.n) + ‖σ (-(b:Qbar))‖ ^ ((2:ℝ)/Shape.hex.n)) ≤
      log 2 + (2/3) * log (↑(a+b : ℕ) : ℝ) := by
  have ea : ‖σ a‖ = (a:ℝ) := by simp
  have eb : ‖σ (-(b:Qbar))‖ = (b:ℝ) := by simp
  rw [ea, eb, Shape.n, Nat.cast_ofNat, ← log_rpow (by positivity),
    ← log_mul (by norm_num) (by positivity), two_mul]
  apply log_le_log (by positivity)
  exact add_le_add
    (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_add_right a b)) (by norm_num))
    (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_add_left b a)) (by norm_num))

private lemma envelope (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (w : Qbar) :
    ∃ R : Finset Qbar, (a : Qbar) / -(b : Qbar) ∈ R ∧ R.card ≤ 2 ∧
      inverseStable w R ∧ (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) := by
  classical
  let z := (a : Qbar) / -(b : Qbar)
  have h0 : (a : Qbar) ≠ 0 := by exact_mod_cast ha.ne'
  have h1 : -(b : Qbar) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hb.ne')
  have hz : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 := by
    refine ⟨div_ne_zero h0 h1, ?_, ?_⟩
    · intro he
      have h := (div_eq_iff h1).mp he
      rw [one_mul] at h
      have eq : (↑(a+b : ℕ) : Qbar) = 0 := by rw [Nat.cast_add, h, neg_add_cancel]
      exact (show a+b ≠ 0 by omega) (by exact_mod_cast eq)
    · intro he
      have h := (div_eq_iff h1).mp he
      rw [neg_one_mul, neg_neg] at h
      exact hn (by exact_mod_cast h)
  refine ⟨{z,z⁻¹}, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · intro t ht σ
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> simp [z]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact hz
    · simpa [inv_eq_iff_eq_inv] using hz

private lemma expense (n : ℕ) (hn : 0 < n) (hn' : n ≤ 2) :
    Shape.hex.delta + max 0 (log ((Shape.hex.n:ℝ) * n / 2) + budget Fiber.three.q) +
      log 3 / 2 ≤ 1.586 := by
  refine le_trans ?_ Fiber.expense_three
  rw [Fiber.expense, Fiber.d_three, Nat.cast_one, mul_one]
  change _ ≤ Shape.hex.delta + max 0 (log 3 + budget Fiber.three.q) + log 3 / 2
  rw [Shape.n, Nat.cast_ofNat]
  have h : (n:ℝ) ≤ 2 := by exact_mod_cast hn'
  have hl := log_le_log (show (0:ℝ) < 3*n/2 by positivity)
    (show (3:ℝ)*n/2 ≤ 3 by linarith only [h])
  exact add_le_add (add_le_add le_rfl (max_le_max le_rfl (add_le_add hl le_rfl))) le_rfl

private lemma bound (global : Global Shape.Local) (a b H : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hH : 0 < H) (hne : a ≠ b)
    (cover : ∀ p : ℕ, p.Prime → p ∣ a*b*(a+b) → p ∣ H)
    (big : 9 ≤ log 2 + (2/3) * log (↑(a+b : ℕ) : ℝ)) :
    0.7335 * (log (↑(a+b : ℕ) : ℝ) - log H) ≤
      log 2 + (2/3) * log (↑(a+b : ℕ) : ℝ) + 1.586 := by
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  obtain ⟨R,mem,size,stable,avoid⟩ := envelope a b ha hb hne w
  let g (p : Nat.Primes) := 0.7335 * (ord p (a+b) - ord p H) - Shape.hex.wild p.val / 2
  have net : HasPrimeSum g (0.7335 * (log (↑(a+b : ℕ) : ℝ) - log H) - log 3 / 2) :=
    (((HasPrimeSum.factorization (a+b)).sub (HasPrimeSum.factorization H)).const_mul
      0.7335).sub (HasPrimeSum.three.div_const 2)
  have h := global Shape.hex w R (fun _ : Unit => (a : Qbar)) (fun _ => -(b : Qbar))
    Fiber.three.q _ g _ hw stable avoid (fun _ => mem) Fiber.three.one_lt_q
    net.fin HasPrimeSum.zero.fin (fun _ => arch a b ha hb) (by
      intro p σ
      rw [map_natCast, map_neg, map_natCast]
      have eq : Shape.hex.padMin (a : PadicAlgCl p.val) (-(b : PadicAlgCl p.val)) = 0 := by
        rw [Shape.padMin, (jet p ha).padVal, (jet p hb).neg.padVal, min_zero p ha hb hc, mul_zero]
      exact ⟨fun _ => g p, fun _ => ⟨finite p ha hb hc hH (cover _ p.property), eq.le⟩,
        by simp [eq]⟩) (by rwa [HasPrimeSum.zero.eq, add_zero])
  rw [net.eq] at h
  have ht := expense R.card (Finset.card_pos.mpr ⟨_,mem⟩) size
  linarith only [h,ht]

private lemma six (a b H : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hH : 0 < H)
    (hne : a ≠ b) (cover : ∀ p : ℕ, p.Prime → p ∣ a*b*(a+b) → p ∣ H) : 6 ≤ H := by
  have hprod : a*b ≠ 1 := by
    intro h
    obtain ⟨ha1,hb1⟩ := (mul_eq_one_iff_of_one_le (show 1 ≤ a from ha) (show 1 ≤ b from hb)).mp h
    exact hne (ha1.trans hb1.symm)
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd hprod
  obtain ⟨q,hq,hqc⟩ := Nat.exists_prime_and_dvd (show a+b ≠ 1 by omega)
  have hne' : p ≠ q := by
    rintro rfl
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpa hqc (coprime_sum hc)
  have hd := ((Nat.coprime_primes hp hq).mpr hne').mul_dvd_of_dvd_of_dvd
    (cover p hp (hpa.mul_right _)) (cover q hq (hqc.mul_left _))
  apply le_trans _ (Nat.le_of_dvd hH hd)
  have h2 := hp.two_le
  have h2' := hq.two_le
  rcases lt_or_gt_of_ne hne' with h|h
  · exact Nat.mul_le_mul (show 2 ≤ p from h2) (show 3 ≤ q by omega)
  · exact Nat.mul_le_mul (show 3 ≤ p by omega) (show 2 ≤ q from h2')

private lemma exponent (global : Global Shape.Local) (a b H k : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hH : 1 < H) (hk : k ≠ 0)
    (cover : ∀ p : ℕ, p.Prime → p ∣ a*b*(a+b) → p ∣ H)
    (budget : 6 ≤ H →
      9 ≤ log 2 + (2/3) * (k * log H) ∧
      log 2 + (2/3) * (k * log H) + 1.586 ≤ 0.7335 * (k * log H - log H)) :
    a+b ≤ H^k := by
  by_contra! h
  have hH0 : 0 < H := by omega
  have he : H ≤ H^k := Nat.le_self_pow hk H
  have hne : a ≠ b := by
    rintro rfl
    have ha1 : a = 1 := by simpa using hab
    omega
  obtain ⟨big,small⟩ := budget (six a b H ha hb hab hH0 hne cover)
  have low := log_lt_log (show (0:ℝ) < (H:ℝ)^k by positivity)
    (show (H:ℝ)^k < (↑(a+b : ℕ) : ℝ) by exact_mod_cast h)
  rw [log_pow] at low
  have top := bound global a b H ha hb hab hH0 hne cover
    (by linarith only [low,big])
  linarith only [top,low,small]

end SumHeight

theorem abc12 (global : Global Shape.Local) (a b H : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hH : 2^50 ≤ H)
    (cover : ∀ p : ℕ, p.Prime → p ∣ a*b*(a+b) → p ∣ H) : a+b ≤ H^12 := by
  refine SumHeight.exponent global a b H 12 ha hb hab (by omega) (by decide) cover ?_
  intro _
  have hlog := log_le_log (show (0:ℝ) < 2^50 by positivity)
    (show (2:ℝ)^50 ≤ H by exact_mod_cast hH)
  rw [log_pow, Nat.cast_ofNat] at hlog
  rw [Nat.cast_ofNat]
  constructor <;> linarith only [hlog,log_two_gt_d9]

end PlaneSum
end

namespace PlaneGain
open WardMin PlaneWard PlaneSum

def rank (n k : ℕ) : ℕ :=
  min (Nat.mod k n) (n - Nat.mod k n) - 1

def gain (n i : ℕ) : ℕ :=
  gap (rank n (i+1)) (rank n (3*(i+1))) (rank n (4*(i+1)))

variable {n : ℕ} [Fact n.Prime]

theorem rep_val {u : ZMod n} (hu : u ≠ 0) {k : ℕ} {i : Fin (n/2)}
    (hi : (i.val+1) • u = k • u ∨ (i.val+1) • u = -(k • u)) :
    rank n k = i.val := by
  have hi' : i.val + 1 < n := by omega
  have ht : ((i.val + 1 : ℕ) : ZMod n) = k ∨ ((i.val + 1 : ℕ) : ZMod n) = -(k : ZMod n) := by
    simp only [nsmul_eq_mul,← neg_mul] at hi
    exact hi.imp (fun e => mul_right_cancel₀ hu e) (fun e => mul_right_cancel₀ hu e)
  unfold rank
  rw [show Nat.mod k n = (k : ZMod n).val from (ZMod.val_natCast _ _).symm]
  rcases ht with h | h
  · rw [← h, ZMod.val_natCast_of_lt hi']
    omega
  · rw [show (k : ZMod n) = -((i.val+1 : ℕ) : ZMod n) by rw [h,neg_neg],
        ZMod.neg_val, ite_eq_right (by
          intro e
          have ev := congrArg ZMod.val e
          rw [ZMod.val_natCast_of_lt hi',ZMod.val_zero] at ev
          omega),ZMod.val_natCast_of_lt hi']
    omega

theorem ordered {x : ZMod n → ℤ} (hn : 17 ≤ n) (hs : ∀ i, x (-i) = x i)
    {p d : ℕ} {u : ZMod n} (hu : u ≠ 0)
    (hv : ∀ i j : ℕ, 1 ≤ i → i < j → 2*j < n →
      padicValInt p (x (i • u) - x (j • u)) = (i-1)*d)
    {a b : ℕ} (ha : a • u ≠ 0) (hb : b • u ≠ 0) (hne : x (a • u) ≠ x (b • u)) :
    padicValInt p (x (a • u) - x (b • u)) = min (rank n a) (rank n b) * d := by
  obtain ⟨i,hi⟩ := representatives hu ha
  obtain ⟨j,hj⟩ := representatives hu hb
  have he {i : Fin (n/2)} {l : ℕ} (h : (i.val+1) • u = l • u ∨ (i.val+1) • u = -(l • u)) :
      x (l • u) = x ((i.val+1) • u) := by rcases h with h|h <;> simp [h,hs]
  rw [he hi, he hj] at hne ⊢
  rw [rep_val hu hi,rep_val hu hj]
  have ne : i.val ≠ j.val := fun e => hne (by rw [e])
  rcases lt_or_gt_of_ne ne with h|h
  · rw [min_eq_left h.le, hv _ _ (by omega) (by omega) (upper_half (by omega) j),Nat.add_sub_cancel]
  · rw [min_eq_right h.le, ← neg_sub (x ((j.val+1) • u))]
    simpa only [padicValInt, Int.natAbs_neg, Nat.add_sub_cancel] using
      hv (j.val+1) (i.val+1) (by omega) (by omega) (upper_half (by omega) i)

end PlaneGain
namespace PlaneGain
open WardMin PlaneWard PlaneSum
variable {n : ℕ} [Fact n.Prime]

theorem better {x : ZMod n → ℤ} (hn : 17 ≤ n) (hx : Configuration n x) :
    ∃ H : ℕ, 0 < H ∧ (∏ p ∈ primeSet n, p) ∣ H ∧
      ∃ a b : Fin (n/2) → ℕ, (∀ i, 0 < a i ∧ 0 < b i ∧ Nat.Coprime (a i) (b i)) ∧
        ∀ p : ℕ, p.Prime → ∃ r : Equiv.Perm (Fin (n/2)), ∀ i,
          (a i*b i*(a i+b i)).factorization p = gain n (r i).val * H.factorization p := by
  obtain ⟨hne,hs,ha⟩ := hx
  have hv : (1 : ZMod n) ≠ 0 := one_ne_zero
  have h7 : 7 ≤ n := by omega
  obtain ⟨H,hH,hdv,he⟩ := global_scale h7 hne hs ha hv
  let v (i : Fin (n/2)) : ZMod n := (i.val+1) • (1:ZMod n)
  have hv0 (i) : v i ≠ 0 := Spectrum.smul_ne hv (by omega : 1 ≤ i.val+1) (by omega)
  have distinct (i) {a b : ℕ} (h : 1 ≤ a) (h' : a < b) (h'' : b ≤ 4) :
      x (a • v i) ≠ x (b • v i) :=
    sub_ne_zero.mp (hne _ _ (Spectrum.pair (hv0 i) h h' (by omega)))
  have e13 (i) := distinct i (a := 1) (b := 3) (by decide) (by decide) (by decide)
  have e34 (i) := distinct i (a := 3) (b := 4) (by decide) (by decide) (by decide)
  have e14 (i) := distinct i (a := 1) (b := 4) (by decide) (by decide) (by decide)
  choose a b hab using fun i => triple _ _ _ (e13 i) (e34 i) (e14 i)
  refine ⟨H,hH,hdv,a,b,fun i => ⟨(hab i).1,(hab i).2.1,(hab i).2.2.1⟩,?_⟩
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu,d,hd⟩ := ha p hp
  obtain ⟨r,hr⟩ := reindex h7 hne hs hu hv
  refine ⟨r,?_⟩
  intro i
  let k := (r i).val+1
  have hki : k • u ≠ 0 := Spectrum.smul_ne hu (by unfold k; omega) (by unfold k; omega)
  have eq : k • u = v i ∨ k • u = -(v i) := by
    by_contra! h
    exact hne _ _ ⟨hki,hv0 i,h⟩ (sub_eq_zero.mpr (hr i))
  have eqx (t : ℕ) : x (t • v i) = x ((t*k) • u) := by
    rw [mul_smul]
    rcases eq with h|h <;> simp only [h,smul_neg,hs]
  have ev (t w : ℕ) (ht : 1 ≤ t) (hw : t < w) (hw' : w ≤ 4) :
      padicValInt p (x (t • v i) - x (w • v i)) =
      min (rank n (t*k)) (rank n (w*k)) * d := by
    have hj := distinct i ht hw hw'
    rw [eqx, eqx] at hj ⊢
    refine ordered hn hs hu hd ?_ ?_ hj
    · rw [mul_smul]
      exact Spectrum.smul_ne hki ht (by omega)
    · rw [mul_smul]
      exact Spectrum.smul_ne hki (by omega) (by omega)
  rw [(hab i).2.2.2 p hp,ev 1 3 (by decide) (by decide) (by decide),
    ev 3 4 (by decide) (by decide) (by decide),ev 1 4 (by decide) (by decide) (by decide),
    scale_step h7 hne hs hu hd hv he,one_mul]
  have mm (a b c : ℕ) : min (a*c) (b*c) = min a b * c :=
    (monotone_nat_of_le_succ (f := fun t => t*c) fun t => Nat.mul_le_mul_right c
      (Nat.le_succ _)).map_min.symm
  rw [mm,mm,← add_mul,← add_mul,← mul_assoc,← Nat.sub_mul]
  unfold gain gap
  congr 1
  dsimp only [k]
  omega

end PlaneGain

namespace PlaneGain

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem table : ∀ n ∈ Finset.Ico 211 286, Nat.Prime n →
    36 * (n/2) ≤ ∑ i ∈ Finset.range (n/2), gain n i := by
  decide +kernel

end PlaneGain

namespace PlaneGain

open WardMin PlaneSum

/-- Summing the orders over all indices removes the prime-dependent permutations. -/
private theorem product_by_orders {m H : ℕ} (hH : 0 < H) (v g : Fin m → ℕ)
    (hv : ∀ i, 0 < v i)
    (he : ∀ p : ℕ, p.Prime → ∃ r : Equiv.Perm (Fin m), ∀ i,
      (v i).factorization p = g (r i) * H.factorization p) :
    (∏ i, v i) = H ^ (∑ i, g i) := by
  have hn : ∀ i ∈ (Finset.univ : Finset (Fin m)), v i ≠ 0 := fun i _ => (hv i).ne'
  apply Nat.eq_of_factorization_eq (Finset.prod_ne_zero_iff.mpr hn) (pow_ne_zero _ hH.ne')
  intro p
  by_cases hp : p.Prime
  · obtain ⟨r,hr⟩ := he p hp
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_prod_apply hn, Finset.sum_congr rfl (fun i _ => hr i),
      ← Finset.sum_mul, Equiv.sum_comp r g]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- A mean order at least 36 contradicts the strict bound on each triple. -/
theorem excludeRange {n : ℕ} (hn : 211 ≤ n) (ht : HeightEstimate 12)
    {H : ℕ} (hH : 0 < H) (hd : (∏ p ∈ primeSet n, p) ∣ H)
    (g : Fin (n/2) → ℕ) (hg : 36 * (n/2) ≤ ∑ i, g i)
    (a b : Fin (n/2) → ℕ)
    (hab : ∀ i, 0 < a i ∧ 0 < b i ∧ Nat.Coprime (a i) (b i))
    (he : ∀ p : ℕ, p.Prime → ∃ r : Equiv.Perm (Fin (n/2)), ∀ i,
      (a i*b i*(a i+b i)).factorization p = g (r i) * H.factorization p) : False := by
  let S : Finset ℕ := {43,47,53,59,61,67,71,73,79,83}
  have hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ 83 := by decide +kernel
  have sz : 2^50 ≤ ∏ p ∈ S, p := by decide +kernel
  have sub : S ⊆ primeSet n := by
    intro p hv
    obtain ⟨pp,pl⟩ := hs p hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pp,by omega⟩
  have hd' : (∏ p ∈ S, p) ∣ H := dvd_trans
    (Finset.prod_dvd_prod_of_subset S (primeSet n) (fun p => p) sub) hd
  have hH1 : 2^50 ≤ H := sz.trans (Nat.le_of_dvd hH hd')
  let v (i : Fin (n/2)) := a i * b i * (a i + b i)
  have hv (i) : 0 < v i := by
    obtain ⟨ha,hb,_⟩ := hab i
    unfold v
    positivity
  have upper (i) : v i < H^36 := by
    obtain ⟨ha,hb,hc⟩ := hab i
    have hi := ht (a i) (b i) H ha hb hc hH1 (by
      intro p hp hvp
      obtain ⟨r,hr⟩ := he p hp
      by_contra h
      have hpos := hp.factorization_pos_of_dvd (hv i).ne' hvp
      unfold v at hpos
      rw [hr i, Nat.factorization_eq_zero_of_not_dvd h, mul_zero] at hpos
      exact Nat.lt_irrefl _ hpos)
    have h3 := Nat.pow_le_pow_left hi 3
    rw [← pow_mul] at h3
    refine lt_of_lt_of_le ?_ h3
    rw [pow_succ, sq]
    apply Nat.mul_lt_mul_of_pos_right _ (Nat.add_pos_left ha _)
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right hb) hb).trans_le
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have ne : (Finset.univ : Finset (Fin (n/2))).Nonempty :=
    ⟨⟨0,by omega⟩, Finset.mem_univ _⟩
  have total : (∏ i, v i) < ∏ _ : Fin (n/2), H^36 :=
    Finset.prod_lt_prod_of_nonempty₀ (fun i _ => hv i) (fun i _ => upper i) ne
  rw [product_by_orders hH v g hv he, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul] at total
  exact total.not_ge (Nat.pow_le_pow_right hH hg)

end PlaneGain

/- A refinement only charges the primes of multiplicity one through six.
   The small-order factor is formed from H independently for each triple.
   Counting its occurrences over the entire orbit bounds the product of
   these factors without assuming a common local generator. -/
noncomputable section

namespace PlaneSum

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

namespace SumHeight

/-- At order at least seven the score for d = 6/7 needs no loss from the support.
At p = 3, shortening the scale by two is paid for by the wild contribution. -/
private lemma seven (p : Nat.Primes) {z : PadicAlgCl p.val} {t : ℝ}
    (h : JBound (z - 1) t (t-1)) (ht : 7 ≤ t) :
    Shape.hex.Local p Fiber.three.q z
      (0.70260 * t - Shape.hex.wild p.val / 2) := by
  have elo := Shape.hex.wild_nonneg p.val
  have ehi := Shape.hex.wild_le p.val
  refine Shape.Local.scaled true (t - 2 * Shape.hex.wild p.val) ((7-1)/7) 0.70260
    h ?_ ?_ (by norm_num) (by norm_num) ?_ ?_ score_lower ?_
  all_goals
    try simp only [Shape.depth, Shape.vf, Shape.vd, ite_true]
  all_goals linarith only [ht,elo,ehi]

private lemma shallow_finite (p : Nat.Primes) {a b D : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hD : 0 < D)
    (cover : 0 < (a*b*(a+b)).factorization p.val →
      (a*b*(a+b)).factorization p.val < 7 → p.val ∣ D) :
    Shape.hex.Local p Fiber.three.q ((a : PadicAlgCl p.val) / -(b : PadicAlgCl p.val))
      (0.70260 * (ord p (a+b) - ord p D) - Shape.hex.wild p.val / 2) := by
  have hD0 : 0 ≤ ord p D := Nat.cast_nonneg _
  have hs : ord p (a*b*(a+b)) = ord p a + ord p b + ord p (a+b) := by
    unfold ord
    rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (Nat.add_pos_left ha b).ne',
      Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, Finsupp.add_apply,
      Nat.cast_add, Nat.cast_add]
  have hit (hd : p.val ∣ a*b*(a+b)) :
      1 ≤ ord p D ∨ 7 ≤ ord p (a*b*(a+b)) := by
    rcases lt_or_ge ((a*b*(a+b)).factorization p.val) 7 with lo|hi
    · exact Or.inl (ord_one p hD (cover (p.property.factorization_pos_of_dvd
        (by positivity) hd) lo))
    · right
      unfold ord
      exact_mod_cast hi
  by_cases hab : p.val ∣ a*b
  · have ht : ord p (a+b) = 0 := ord_zero p
      (fun hd => Nat.not_coprime_of_dvd_of_dvd p.property.one_lt hab hd (coprime_sum hc))
    have eq : ord p (a*b*(a+b)) = |ord p a - ord p b| := by
      rw [hs,ht,add_zero]
      rcases p.property.dvd_mul.mp hab with h|h
      · have hb0 := ord_zero p (a := b)
          (fun hd => Nat.not_coprime_of_dvd_of_dvd p.property.one_lt h hd hc)
        rw [hb0, sub_zero, add_zero, abs_of_nonneg (show 0 ≤ ord p a from Nat.cast_nonneg _)]
      · have ha0 := ord_zero p (a := a)
          (fun hd => Nat.not_coprime_of_dvd_of_dvd p.property.one_lt hd h hc)
        rw [ha0, zero_sub, zero_add, abs_neg,
          abs_of_nonneg (show 0 ≤ ord p b from Nat.cast_nonneg _)]
    have hd : p.val ∣ a*b*(a+b) := hab.mul_right _
    have hxy := ord_one p (show 0 < a*b*(a+b) by positivity) hd
    refine Shape.Local.inactive ((jet p ha).div_loss (jet p hb).neg) (by norm_num) ?_
    norm_num only [Shape.vd, Shape.n, Nat.cast_ofNat]
    refine le_min (by linarith only [ht,hD0]) ?_
    rcases hit hd with hr|hr <;> linarith only [ht,hD0,hr,eq,hxy]
  have hau : ¬p.val ∣ a := fun h => hab (h.mul_right _)
  have hbu : ¬p.val ∣ b := fun h => hab (h.mul_left _)
  rw [ord_zero p hau, ord_zero p hbu, zero_add, zero_add] at hs
  rcases le_or_gt ((a+b).factorization p.val) 1 with hsmall|hlarge
  · have htr : ord p (a+b) ≤ ord p D := by
      by_cases h : p.val ∣ a+b
      · have ht : ord p (a+b) ≤ 1 := by unfold ord; exact_mod_cast hsmall
        rcases hit (h.mul_left _) with hr|hr <;> linarith only [hs,ht,hr]
      · rw [ord_zero p h]
        exact hD0
    refine Shape.Local.inactive ((jet_unit p ha hau).div_loss (jet_unit p hb hbu).neg)
      le_rfl ?_
    simp only [Shape.vd, sub_zero, sub_self, abs_zero, zero_div, add_zero]
    exact le_min (by linarith only [htr]) (by linarith only [htr])
  · have ht : 2 ≤ ord p (a+b) := by
      unfold ord
      exact_mod_cast (show 2 ≤ (a+b).factorization p.val from hlarge)
    have hd : p.val ∣ a+b := by
      by_contra hn
      rw [ord_zero p hn] at ht
      norm_num at ht
    have hh : JBound ((a : PadicAlgCl p.val) / -(b : PadicAlgCl p.val) - 1)
        (ord p (a+b)) (ord p (a+b) - 1) := by
      have hbu' := jet p hb
      rw [ord_zero p hbu] at hbu'
      have h := ((jet p (Nat.add_pos_left ha b)).div_loss hbu'.neg).bound
      rw [sub_zero] at h
      rw [div_sub_one (neg_ne_zero.mpr hbu'.val.ne), sub_neg_eq_add, ← Nat.cast_add]
      exact h
    rcases hit (hd.mul_left _) with hr|hr
    · exact (deep p hh ht (le_refl 1)).mono (by linarith only [hr,ht])
    · rw [hs] at hr
      exact (seven p hh hr).mono (by linarith only [hD0])

private lemma shallow_bound (global : Global Shape.Local) (a b H : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hH : 0 < H) (hne : a ≠ b)
    (cover : ∀ p : ℕ, p.Prime → 0 < (a*b*(a+b)).factorization p →
      (a*b*(a+b)).factorization p < 7 → p ∣ H)
    (big : 9 ≤ log 2 + (2/3) * log (↑(a+b : ℕ) : ℝ)) :
    0.70260 * (log (↑(a+b : ℕ) : ℝ) - log H) ≤
      log 2 + (2/3) * log (↑(a+b : ℕ) : ℝ) + 1.586 := by
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  obtain ⟨R,mem,size,stable,avoid⟩ := envelope a b ha hb hne w
  let g (p : Nat.Primes) := 0.70260 * (ord p (a+b) - ord p H) - Shape.hex.wild p.val / 2
  have net : HasPrimeSum g (0.70260 * (log (↑(a+b : ℕ) : ℝ) - log H) - log 3 / 2) :=
    (((HasPrimeSum.factorization (a+b)).sub (HasPrimeSum.factorization H)).const_mul
      0.70260).sub (HasPrimeSum.three.div_const 2)
  have h := global Shape.hex w R (fun _ : Unit => (a : Qbar)) (fun _ => -(b : Qbar))
    Fiber.three.q _ g _ hw stable avoid (fun _ => mem) Fiber.three.one_lt_q
    net.fin HasPrimeSum.zero.fin (fun _ => arch a b ha hb) (by
      intro p σ
      rw [map_natCast, map_neg, map_natCast]
      have eq : Shape.hex.padMin (a : PadicAlgCl p.val) (-(b : PadicAlgCl p.val)) = 0 := by
        rw [Shape.padMin, (jet p ha).padVal, (jet p hb).neg.padVal, min_zero p ha hb hc, mul_zero]
      exact ⟨fun _ => g p, fun _ => ⟨shallow_finite p ha hb hc hH (cover _ p.property), eq.le⟩,
        by simp [eq]⟩) (by rwa [HasPrimeSum.zero.eq, add_zero])
  rw [net.eq] at h
  have ht := expense R.card (Finset.card_pos.mpr ⟨_,mem⟩) size
  linarith only [h,ht]

private lemma low_log (a b D u v : ℕ) (hD : 0 < D) (h : 2^u * D^v < a+b) :
    (u:ℝ)*log 2 + (v:ℝ)*log D < log (↑(a+b : ℕ) : ℝ) := by
  have h1 := pow_pos (show (0:ℝ) < 2 by norm_num) u
  have h2 := pow_pos (Nat.cast_pos.mpr hD : (0:ℝ) < D) v
  have hl := log_lt_log (mul_pos h1 h2)
    (show (2:ℝ)^u*(D:ℝ)^v < (↑(a+b : ℕ) : ℝ) by exact_mod_cast h)
  rw [log_mul h1.ne' h2.ne',log_pow,log_pow] at hl
  exact hl

end SumHeight

/-- Only primes of orders one through six in the product need to divide D. -/
theorem abcShallow (global : Global Shape.Local) (a b D : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hD : 0 < D)
    (cover : ∀ p : ℕ, p.Prime → 0 < (a*b*(a+b)).factorization p →
      (a*b*(a+b)).factorization p < 7 → p ∣ D) : a+b ≤ 2^92 * D^20 := by
  by_contra! h
  have hne : a ≠ b := by
    rintro rfl
    have ha1 : a = 1 := by simpa using hab
    have htwo := Nat.mul_le_mul_left (2^92) (show 1 ≤ D^20 from pow_pos hD _)
    omega
  have hlog := log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast (show 1 ≤ D from hD))
  have low := SumHeight.low_log a b D 92 20 hD h
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at low
  have top := SumHeight.shallow_bound global a b D ha hb hab hD hne cover
    (by linarith only [low,hlog,log_two_gt_d9])
  linarith only [top,low,hlog,log_two_gt_d9]

end PlaneSum
end

namespace PlaneGain

open WardMin PlaneSum

def small (t : ℕ) := if t < 7 then (1:ℕ) else 0

def shallow (H v : ℕ) := ∏ p ∈ H.primeFactors,
  (p ^ H.factorization p) ^ small (v.factorization p)

theorem shallow_pos (H v : ℕ) : 0 < shallow H v := by
  exact Finset.prod_pos fun p hp =>
    pow_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) _

theorem cover_shallow {H v p : ℕ} (hH : 0 < H) (hp : p.Prime)
    (h : 0 < v.factorization p) (hl : v.factorization p < 7)
    {r : ℕ} (he : v.factorization p = r * H.factorization p) : p ∣ shallow H v := by
  have hpos : H.factorization p ≠ 0 := fun e => by rw [he,e,mul_zero] at h; omega
  have hd : p ∣ H := Classical.byContradiction fun hn => hpos (Nat.factorization_eq_zero_of_not_dvd hn)
  have hm : p ∈ H.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,hH.ne'⟩
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun q =>
    (q ^ H.factorization q) ^ small (v.factorization q)) hm)
  rw [small,ite_eq_left hl,pow_one]
  exact dvd_pow_self _ hpos

theorem shallow_prod {m H : ℕ} (hH : 0 < H) (v g : Fin m → ℕ)
    (he : ∀ p : ℕ, p.Prime → ∃ r : Equiv.Perm (Fin m), ∀ i,
      (v i).factorization p = g (r i) * H.factorization p) :
    (∏ i, shallow H (v i)) ≤ H ^ (∑ i, small (g i)) := by
  unfold shallow
  rw [Finset.prod_comm]
  have eq : (∏ p ∈ H.primeFactors, (p ^ H.factorization p) ^ (∑ i, small (g i))) =
      H ^ (∑ i, small (g i)) := by
    rw [Finset.prod_pow]
    exact congrArg (fun b : ℕ => b ^ (∑ i, small (g i))) (Nat.prod_primeFactors_pow_factorization hH.ne').symm
  rw [← eq]
  apply Finset.prod_le_prod
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨r,hr⟩ := he p pp
  have hpos := pp.factorization_pos_of_dvd hH.ne' (Nat.dvd_of_mem_primeFactors hp)
  rw [Finset.prod_pow_eq_pow_sum,← Equiv.sum_comp r (fun i => small (g i))]
  apply Nat.pow_le_pow_right (pow_pos pp.pos _)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hr]
  have hx := Nat.le_mul_of_pos_right (g (r i)) hpos
  unfold small
  split_ifs <;> omega
def ShallowHeight (K : ℕ) : Prop :=
  ∀ a b D : ℕ, 0 < a → 0 < b → a.Coprime b → 0 < D →
    (∀ p : ℕ, p.Prime → 0 < (a*b*(a+b)).factorization p →
      (a*b*(a+b)).factorization p < 7 → p ∣ D) → a+b ≤ 2^K * D^20

theorem remove {n K : ℕ} (hn : 97 ≤ n) (hk : K ≤ 93) (ht : ShallowHeight K)
    {H : ℕ} (hH : 0 < H) (hd : (∏ p ∈ primeSet n, p) ∣ H)
    (g : Fin (n/2) → ℕ) (hg : 5*(n/2) + 60*(∑ i, small (g i)) ≤ ∑ i, g i)
    (a b : Fin (n/2) → ℕ)
    (hab : ∀ i, 0 < a i ∧ 0 < b i ∧ Nat.Coprime (a i) (b i))
    (he : ∀ p : ℕ, p.Prime → ∃ r : Equiv.Perm (Fin (n/2)), ∀ i,
      (a i*b i*(a i+b i)).factorization p = g (r i) * H.factorization p) : False := by
  let S : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}
  have hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ 47 := by decide +kernel
  have sz : 2^56 ≤ ∏ p ∈ S, p := by decide +kernel
  have sub : S ⊆ primeSet n := by
    intro p hv
    obtain ⟨pp,pl⟩ := hs p hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pp,by omega⟩
  have hd' : (∏ p ∈ S, p) ∣ H := dvd_trans
    (Finset.prod_dvd_prod_of_subset S (primeSet n) (fun p => p) sub) hd
  have hH1 : 2^56 ≤ H := sz.trans (Nat.le_of_dvd hH hd')
  have const : (2^K)^3 ≤ H^5 := by
    refine le_trans ?_ (Nat.pow_le_pow_left hH1 5)
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let v (i : Fin (n/2)) := a i * b i * (a i + b i)
  have hv (i) : 0 < v i := by
    obtain ⟨ha,hb,_⟩ := hab i
    unfold v
    positivity
  have upper (i) : v i < H^5 * shallow H (v i)^60 := by
    obtain ⟨ha,hb,hc⟩ := hab i
    have hi := ht (a i) (b i) _ ha hb hc (shallow_pos H (v i)) (by
      intro p hp h1 h2
      obtain ⟨r,hr⟩ := he p hp
      exact cover_shallow hH hp h1 h2 (hr i))
    have h3 := Nat.pow_le_pow_left hi 3
    rw [mul_pow,← pow_mul _ 20 3] at h3
    refine lt_of_lt_of_le ?_ (h3.trans (Nat.mul_le_mul_right _ const))
    rw [pow_succ, sq]
    apply Nat.mul_lt_mul_of_pos_right _ (Nat.add_pos_left ha _)
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right hb) hb).trans_le
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have ne : (Finset.univ : Finset (Fin (n/2))).Nonempty :=
    ⟨⟨0,by omega⟩, Finset.mem_univ _⟩
  have total : (∏ i, v i) < ∏ i, H^5 * shallow H (v i)^60 :=
    Finset.prod_lt_prod_of_nonempty₀ (fun i _ => hv i) (fun i _ => upper i) ne
  rw [product_by_orders hH v g hv he, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_pow, Finset.card_univ,Fintype.card_fin, ← pow_mul] at total
  have fin := total.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (shallow_prod hH v g he) 60))
  rw [← pow_mul,← pow_add,mul_comm _ 60] at fin
  exact fin.not_ge (Nat.pow_le_pow_right hH hg)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem short_table : ∀ n ∈ Finset.Ico 97 211, Nat.Prime n →
    5 * (n/2) + 60 * (∑ i ∈ Finset.range (n/2), small (gain n i)) ≤
      ∑ i ∈ Finset.range (n/2), gain n i := by
  decide +kernel

end PlaneGain

namespace PlaneReduction
open PlaneGain PlaneSum PlaneWard

theorem no_high_level (h : HeightEstimate 12) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (P : E.toAffine.Point) (hp : (addOrderOf P).Prime)
    (hn : 211 ≤ addOrderOf P) : False := by
  let n := addOrderOf P
  let _ : Fact n.Prime := ⟨hp⟩
  have hi : n < 286 := by
    by_contra! ht
    have := bound_of_height h E P hp ht
    unfold n at ht
    omega
  have low : 211 ≤ n := hn
  obtain ⟨x,hx⟩ := configuration (n := n) (by omega) E P rfl
  obtain ⟨H,hH,hd,a,b,hab,he⟩ := better (by omega : 17 ≤ n) hx
  have hg : 36 * (n/2) ≤ ∑ i : Fin (n/2), gain n i.val := by
    rw [Fin.sum_univ_eq_sum_range (gain n)]
    exact table n (Finset.mem_Ico.mpr ⟨low,hi⟩) hp
  exact PlaneGain.excludeRange low h hH hd (fun i => gain n i.val) hg a b hab he

theorem no_medium_level {K : ℕ} (hk : K ≤ 93) (hs : ShallowHeight K)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (hp : (addOrderOf P).Prime) (hn : 97 ≤ addOrderOf P) (hi : addOrderOf P < 211) : False := by
  let n := addOrderOf P
  let _ : Fact n.Prime := ⟨hp⟩
  have low : 97 ≤ n := hn
  obtain ⟨x,hx⟩ := configuration (n := n) (by omega) E P rfl
  obtain ⟨H,hH,hd,a,b,hab,he⟩ := better (by omega : 17 ≤ n) hx
  have hg : 5 * (n/2) + 60 * (∑ i : Fin (n/2), small (gain n i.val)) ≤
      ∑ i : Fin (n/2), gain n i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun i => small (gain n i)),Fin.sum_univ_eq_sum_range (gain n)]
    exact short_table n (Finset.mem_Ico.mpr ⟨low,hi⟩) hp
  exact PlaneGain.remove low hk hs hH hd (fun i => gain n i.val) hg a b hab he

open OAI.NumberTheory.Beal.Cyclic in
theorem below_ninetyseven (global : Global Shape.Local)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (hp : (addOrderOf P).Prime) : addOrderOf P < 97 := by
  have hi := Nat.lt_of_not_ge (no_high_level (abc12 global) E P hp)
  exact Nat.lt_of_not_ge fun h => no_medium_level (K := 92) (by decide)
    (abcShallow global) E P hp h hi

end PlaneReduction

/-!
A weighted primitive sum estimate from OAI.NumberTheory.Beal.Cyclic.
The order is measured on the full product. After order twelve there is
no loss, including at the wild prime.
-/

noncomputable section

namespace PlaneSum

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

def penalty : ℕ → ℕ
  | 1 => 724
  | 2 => 597
  | 3 => 470
  | 4 => 346
  | 5 => 258
  | 6 => 196
  | 7 => 150
  | 8 => 113
  | 9 => 83
  | 10 => 56
  | 11 => 33
  | 12 => 12
  | _ => 0

namespace Weighted

private def ord (p : Nat.Primes) (a : ℕ) : ℝ := a.factorization p.val

private lemma jet (p : Nat.Primes) {a : ℕ} (ha : 0 < a) :
    JExact (a : PadicAlgCl p.val) (ord p a) (ord p a - 1) := by
  rw [ord, Nat.factorization_def a p.property]
  exact JExact.natCast ha.ne'

private lemma ord_zero (p : Nat.Primes) {a : ℕ} (hu : ¬p.val ∣ a) :
    ord p a = 0 := by
  simp [ord, Nat.factorization_eq_zero_of_not_dvd hu]

private lemma ord_one (p : Nat.Primes) {a : ℕ} (ha : 0 < a) (hd : p.val ∣ a) :
    1 ≤ ord p a := by
  unfold ord
  exact_mod_cast (show 1 ≤ a.factorization p.val from
    p.property.factorization_pos_of_dvd ha.ne' hd)

private lemma jet_unit (p : Nat.Primes) {a : ℕ} (ha : 0 < a) (hu : ¬p.val ∣ a) :
    JExact (a : PadicAlgCl p.val) 0 (0 - 0) := by
  have h := (jet p ha).val
  rw [ord_zero p hu] at h
  rw [sub_zero]
  exact (JBound.natCast a).exact h

private lemma coprime_sum {a b : ℕ} (hc : a.Coprime b) :
    (a*b).Coprime (a+b) :=
  Nat.coprime_mul_iff_left.mpr
    ⟨Nat.coprime_self_add_right.mpr hc, Nat.coprime_add_self_right.mpr hc.symm⟩

private lemma min_zero (p : Nat.Primes) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    min (ord p a) (ord p b) = 0 := by
  unfold ord
  rw [← Nat.cast_min]
  change ((((a.factorization ⊓ b.factorization) : ℕ →₀ ℕ) p.val : ℕ) : ℝ) = 0
  rw [← Nat.factorization_gcd ha.ne' hb.ne', hc.gcd_eq_one]
  simp

private lemma score_lower :
    0.70260 ≤ Shape.score Fiber.three.q (Shape.hex.weightLog true) 1 ((7-1)/7) := by
  have ht : 2 * (0.70260 : ℝ) ≤
      Shape.score Fiber.three.q (Shape.hex.weightLog true) 1 ((7-1)/7) +
      Shape.score Fiber.three.q (Shape.hex.weightLog true) 1 ((7-1)/7) :=
    Fiber.valid_three.tame
  linarith only [ht]

/-- Extract a lower bound on the square-root coefficient from the
certified score at order seven. -/
private lemma alpha_lower :
    1.320935 ≤ exp (-(Shape.hex.weightLog true) / 2) * sqrt (15/8) := by
  have hs := score_lower
  rw [Shape.score,Fiber.q] at hs
  have hr : sqrt (((7:ℝ)-1)/7 * (2*1 - (7-1)/7)) ≤ 0.98974332 :=
    sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hmul := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ exp (-(Shape.hex.weightLog true) / 2) * sqrt (15/8) by positivity)
  linarith only [(le_div_iff₀ (by norm_num : (0:ℝ) < 15/8-1)).mp hs,hmul]

private lemma score_check {c d g : ℝ}
    (h : ((c + 7*g/16) / 1.320935)^2 ≤ d*(2*c-d)) :
    g ≤ Shape.score Fiber.three.q (Shape.hex.weightLog true) c d := by
  have hs := (div_le_iff₀ (by norm_num : (0:ℝ) < 1.320935)).mp (le_sqrt_of_sq_le h)
  have ha := mul_le_mul_of_nonneg_right alpha_lower (sqrt_nonneg (d*(2*c-d)))
  rw [Shape.score,Fiber.q,le_div_iff₀ (by norm_num : (0:ℝ) < 15/8-1)]
  linarith only [ha,hs]

private def Target (t : ℕ) : ℝ := 0.724*t - (penalty t:ℝ)/1000

private def Feasible (t : ℕ) : Prop :=
  ∃ c d : ℝ, c ≤ t ∧ d ≤ (t:ℝ)-1 ∧ 0 ≤ d ∧ d ≤ c ∧
    Target t ≤ Shape.score Fiber.three.q (Shape.hex.weightLog true) c d

private lemma small (t : ℕ) (h2 : 2 ≤ t) (h6 : t ≤ 6) : Feasible t := by
  have t2 : 2 ≤ (t:ℝ) := by exact_mod_cast h2
  refine ⟨if t ≤ 3 then 1.372*(t-1:ℝ) else (t:ℝ), (t:ℝ)-1,
    ?_, le_rfl, ?_, ?_, score_check ?_⟩
  · split
    · rename_i h3
      have t3 : (t:ℝ) ≤ 3 := by exact_mod_cast h3
      linarith only [t3]
    · exact le_rfl
  · linarith
  · split <;> linarith
  interval_cases t <;> norm_num [Target,penalty]

private lemma medium (t : ℕ) (h7 : 7 ≤ t) (h12 : t ≤ 12) : Feasible t := by
  have t7 : 7 ≤ (t:ℝ) := by exact_mod_cast h7
  refine ⟨(t:ℝ), (t:ℝ)-1,le_rfl,le_rfl,by linarith,by linarith,score_check ?_⟩
  interval_cases t <;> norm_num [Target,penalty]

private lemma feasible (t : ℕ) (h2 : 2 ≤ t) : Feasible t := by
  rcases le_or_gt t 6 with h6|h7
  · exact small t h2 h6
  rcases le_or_gt t 12 with h12|h13
  · exact medium t h7 h12
  have t13 : 13 ≤ (t:ℝ) := by exact_mod_cast (show 13 ≤ t from h13)
  refine ⟨(t:ℝ), (t:ℝ)*(12/13),le_rfl,by linarith,by positivity,by linarith,?_⟩
  rw [Shape.score_scale_one _ _ _ (Nat.cast_nonneg _)]
  have hs : 0.724 ≤ Shape.score Fiber.three.q (Shape.hex.weightLog true) 1 (12/13) :=
    score_check (by norm_num)
  unfold Target
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg t),Nat.cast_nonneg (α:=ℝ) (penalty t)]

private lemma target_le (t : ℕ) (ht : 2 ≤ t) : Target t ≤ (t:ℝ)-1 := by
  rcases le_or_gt t 3 with h3|h4
  · interval_cases t <;> norm_num [Target,penalty]
  unfold Target
  have t4 : 4 ≤ (t:ℝ) := by exact_mod_cast (show 4 ≤ t from h4)
  linarith only [t4,Nat.cast_nonneg (α:=ℝ) (penalty t)]

/-- Shrinking the scale by the ratio of the two available jet depths
at p = 3 costs at most three halves. -/
private lemma active (p : Nat.Primes) {z : PadicAlgCl p.val} (t : ℕ)
    (h : JBound (z - 1) t (t-1:ℝ)) (ht : 2 ≤ t) :
    Shape.hex.Local p Fiber.three.q z (Target t - Shape.hex.wild p.val / 2) := by
  have t2 : 2 ≤ (t:ℝ) := by exact_mod_cast ht
  have elo := Shape.hex.wild_nonneg p.val
  have ehi := Shape.hex.wild_le p.val
  have hm : Shape.hex.vd p.val < (t:ℝ) - Shape.hex.wild p.val := by
    simp only [Shape.vd]
    linarith only [t2,ehi]
  let u := Shape.hex.depth p.val true t - 1
  have eu : u = (t:ℝ) - 1.5 * Shape.hex.wild p.val - 1 := by
    simp only [u, Shape.depth, Shape.vf, Shape.vd, ite_true]
    ring
  have hv : Target t ≤ (t:ℝ)-1 := target_le t ht
  rcases le_total 0 u with hu|hu
  · obtain ⟨c,d,hc,hd,hd0,hdc,hg⟩ := feasible t ht
    let r := u / ((t:ℝ)-1)
    have h1 : (0:ℝ) < t-1 := by linarith only [t2]
    have hr : 0 ≤ r := div_nonneg hu h1.le
    have hr' : r ≤ 1 := (div_le_one h1).mpr (by linarith only [eu,elo])
    have er : r*((t:ℝ)-1) = u := div_mul_cancel₀ _ h1.ne'
    refine Shape.Local.active true (r*c) (r*d) h hm ?_ ?_ (mul_nonneg hr hd0)
      (mul_le_mul_of_nonneg_left hdc hr) ?_
    · have hu' : Shape.hex.depth p.val true t = u+1 := by unfold u; ring
      linarith only [mul_le_mul_of_nonneg_left hc hr,er,hr',hu']
    · exact (mul_le_mul_of_nonneg_left hd hr).trans er.le
    rw [Shape.score_scale _ _ _ _ hr]
    simp only [Shape.vf, Shape.vd, ite_true]
    linarith only [mul_le_mul_of_nonneg_left hg hr,eu,er,
      mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hr')]
  · refine Shape.Local.light true h hm ?_
    rw [min_eq_right hu]
    simp only [Shape.vf, Shape.vd, ite_true]
    linarith only [eu,hv]

private lemma inactive_charge (t : ℕ) (ht : 1 ≤ t) :
    1 - (t:ℝ)/3 ≤ (penalty t:ℝ)/1000 := by
  rcases lt_or_ge t 3 with h|h
  · interval_cases t <;> norm_num [penalty]
  have h3 : 3 ≤ (t:ℝ) := by exact_mod_cast h
  linarith only [h3,Nat.cast_nonneg (α:=ℝ) (penalty t)]

private lemma finite (p : Nat.Primes) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) :
    Shape.hex.Local p Fiber.three.q ((a : PadicAlgCl p.val) / -(b : PadicAlgCl p.val))
      (0.724 * ord p (a+b) - (penalty ((a*b*(a+b)).factorization p.val):ℝ)/1000 -
        Shape.hex.wild p.val / 2) := by
  have hs : ord p (a*b*(a+b)) = ord p a + ord p b + ord p (a+b) := by
    unfold ord
    rw [Nat.factorization_mul (Nat.mul_pos ha hb).ne' (Nat.add_pos_left ha b).ne',
      Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, Finsupp.add_apply,
      Nat.cast_add, Nat.cast_add]
  by_cases hab : p.val ∣ a*b
  · have ht : ord p (a+b) = 0 := ord_zero p
      (fun hd => Nat.not_coprime_of_dvd_of_dvd p.property.one_lt hab hd (coprime_sum hc))
    have eq : ord p (a*b*(a+b)) = |ord p a - ord p b| := by
      rw [hs,ht,add_zero]
      rcases p.property.dvd_mul.mp hab with h|h
      · have hb0 := ord_zero p (a := b)
          (fun hd => Nat.not_coprime_of_dvd_of_dvd p.property.one_lt h hd hc)
        rw [hb0, sub_zero, add_zero, abs_of_nonneg (show 0 ≤ ord p a from Nat.cast_nonneg _)]
      · have ha0 := ord_zero p (a := a)
          (fun hd => Nat.not_coprime_of_dvd_of_dvd p.property.one_lt hd h hc)
        rw [ha0, zero_sub, zero_add, abs_neg,
          abs_of_nonneg (show 0 ≤ ord p b from Nat.cast_nonneg _)]
    have hd : p.val ∣ a*b*(a+b) := hab.mul_right _
    have hi := inactive_charge _ (p.property.factorization_pos_of_dvd (by positivity) hd)
    have h0 : 0 ≤ (penalty ((a*b*(a+b)).factorization p.val):ℝ) := Nat.cast_nonneg _
    refine Shape.Local.inactive ((jet p ha).div_loss (jet p hb).neg) (by norm_num) ?_
    norm_num only [Shape.vd, Shape.n, Nat.cast_ofNat]
    unfold ord at eq
    unfold ord at ht ⊢
    exact le_min (by linarith only [ht,h0]) (by linarith only [ht,eq,hi])
  have hau : ¬p.val ∣ a := fun h => hab (h.mul_right _)
  have hbu : ¬p.val ∣ b := fun h => hab (h.mul_left _)
  rw [ord_zero p hau, ord_zero p hbu, zero_add, zero_add] at hs
  have hep : (a*b*(a+b)).factorization p.val = (a+b).factorization p.val :=
    Nat.cast_injective (R:=ℝ) hs
  rw [hep]
  rcases le_or_gt ((a+b).factorization p.val) 1 with hsmall|hlarge
  · have htr : 0.724 * ord p (a+b) - (penalty ((a+b).factorization p.val):ℝ)/1000 = 0 := by
      unfold ord
      interval_cases (a+b).factorization p.val <;> norm_num [penalty]
    refine Shape.Local.inactive ((jet_unit p ha hau).div_loss (jet_unit p hb hbu).neg)
      le_rfl ?_
    simp only [Shape.vd, sub_zero, sub_self, abs_zero, zero_div, add_zero]
    exact le_min (by linarith only [htr]) (by linarith only [htr])
  · have hh : JBound ((a : PadicAlgCl p.val) / -(b : PadicAlgCl p.val) - 1)
        (ord p (a+b)) (ord p (a+b) - 1) := by
      have hbu' := jet p hb
      rw [ord_zero p hbu] at hbu'
      have h := ((jet p (Nat.add_pos_left ha b)).div_loss hbu'.neg).bound
      rw [sub_zero] at h
      rw [div_sub_one (neg_ne_zero.mpr hbu'.val.ne), sub_neg_eq_add, ← Nat.cast_add]
      exact h
    exact active p ((a+b).factorization p.val) hh hlarge

private lemma penalty_sum (n : ℕ) :
    HasPrimeSum (fun p => (penalty (n.factorization p.val) : ℝ))
      (∑ p ∈ n.primeFactors, (penalty (n.factorization p) : ℝ) * log p) := by
  constructor
  · exact (n.factorization.hasFiniteSupport.comp (g := fun a : ℕ => (penalty a : ℝ))
      (by simp [penalty])).comp_of_injective (g := fun p : Nat.Primes => p.val)
        Subtype.val_injective
  · refine (finsum_subtype_eq_finsum_cond
      (f := fun p => (penalty (n.factorization p) : ℝ) * log p) Nat.Prime).trans
      (finsum_cond_eq_sum_of_cond_iff _ ?_)
    intro p hp
    have ne : n.factorization p ≠ 0 := by intro h; simp [h,penalty] at hp
    exact iff_of_true (by by_contra h; exact ne (Nat.factorization_eq_zero_of_not_prime n h))
      (Finsupp.mem_support_iff.mpr ne)

private lemma arch (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (σ : Qbar →+* ℂ) :
    log (‖σ a‖ ^ ((2:ℝ)/Shape.hex.n) + ‖σ (-(b:Qbar))‖ ^ ((2:ℝ)/Shape.hex.n)) ≤
      log 2 / 3 + (2/3) * log (↑(a+b : ℕ) : ℝ) := by
  have ea : ‖σ a‖ = (a:ℝ) := by simp
  have eb : ‖σ (-(b:Qbar))‖ = (b:ℝ) := by simp
  rw [ea, eb, Shape.n, Nat.cast_ofNat]
  have hh := (concaveOn_rpow (p := (2:ℝ)/3) (by norm_num) (by norm_num)).2
    (Set.mem_Ici.mpr (Nat.cast_nonneg a)) (Set.mem_Ici.mpr (Nat.cast_nonneg b))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hh
  calc
    _ ≤ log (2 * ((1/2 * (a:ℝ) + 1/2 * (b:ℝ)) ^ ((2:ℝ)/3))) :=
      log_le_log (by positivity) (by linear_combination 2 * hh)
    _ = _ := by
      rw [log_mul (by norm_num) (by positivity), log_rpow (by positivity),
        show 1/2 * (a:ℝ) + 1/2 * (b:ℝ) = ↑(a+b:ℕ)/2 by push_cast; ring,
        log_div (by positivity) (by norm_num)]
      ring

private lemma envelope (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (w : Qbar) :
    ∃ R : Finset Qbar, (a : Qbar) / -(b : Qbar) ∈ R ∧ R.card ≤ 2 ∧
      inverseStable w R ∧ (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) := by
  classical
  let z := (a : Qbar) / -(b : Qbar)
  have h0 : (a : Qbar) ≠ 0 := by exact_mod_cast ha.ne'
  have h1 : -(b : Qbar) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hb.ne')
  have hz : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 := by
    refine ⟨div_ne_zero h0 h1, ?_, ?_⟩
    · intro he
      have h := (div_eq_iff h1).mp he
      rw [one_mul] at h
      have eq : (↑(a+b : ℕ) : Qbar) = 0 := by rw [Nat.cast_add, h, neg_add_cancel]
      exact (show a+b ≠ 0 by omega) (by exact_mod_cast eq)
    · intro he
      have h := (div_eq_iff h1).mp he
      rw [neg_one_mul, neg_neg] at h
      exact hn (by exact_mod_cast h)
  refine ⟨{z,z⁻¹}, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · intro t ht σ
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> simp [z]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact hz
    · simpa [inv_eq_iff_eq_inv] using hz

private lemma expense (n : ℕ) (hn : 0 < n) (hn' : n ≤ 2) :
    Shape.hex.delta + max 0 (log ((Shape.hex.n:ℝ) * n / 2) + budget Fiber.three.q) +
      log 3 / 2 ≤ 1.586 := by
  refine le_trans ?_ Fiber.expense_three
  rw [Fiber.expense, Fiber.d_three, Nat.cast_one, mul_one]
  change _ ≤ Shape.hex.delta + max 0 (log 3 + budget Fiber.three.q) + log 3 / 2
  rw [Shape.n, Nat.cast_ofNat]
  have h : (n:ℝ) ≤ 2 := by exact_mod_cast hn'
  have hl := log_le_log (show (0:ℝ) < 3*n/2 by positivity)
    (show (3:ℝ)*n/2 ≤ 3 by linarith only [h])
  exact add_le_add (add_le_add le_rfl (max_le_max le_rfl (add_le_add hl le_rfl))) le_rfl

end Weighted

open Weighted

/-- An order-sensitive height bound. Only valuations between one and twelve
incur a penalty. -/
theorem abcWeighted (global : Global Shape.Local) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    172 * log (↑(a+b : ℕ) : ℝ) ≤
      3 * (∑ p ∈ (a*b*(a+b)).primeFactors,
        (penalty ((a*b*(a+b)).factorization p) : ℝ) * log p) + 3 * 1820 := by
  rcases le_or_gt (log (↑(a+b : ℕ) : ℝ)) 14 with hl|hl
  · have hp : 0 ≤ ∑ p ∈ (a*b*(a+b)).primeFactors,
          (penalty ((a*b*(a+b)).factorization p):ℝ) * log p := by
      apply Finset.sum_nonneg
      intro p h
      exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_le))
    linarith only [hl,hp]
  have hne : a ≠ b := by
    rintro rfl
    have ha1 : a = 1 := by simpa using hab
    rw [ha1,show (1:ℕ)+1=2 by decide, Nat.cast_ofNat] at hl
    linarith only [hl,log_two_lt_d9]
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  obtain ⟨R,mem,size,stable,avoid⟩ := envelope a b ha hb hne w
  let g (p : Nat.Primes) := 0.724*ord p (a+b) -
    (penalty ((a*b*(a+b)).factorization p.val):ℝ)/1000 - Shape.hex.wild p.val/2
  have net : HasPrimeSum g (0.724 * log (↑(a+b : ℕ) : ℝ) -
      (∑ p ∈ (a*b*(a+b)).primeFactors,
        (penalty ((a*b*(a+b)).factorization p) : ℝ) * log p) / 1000 - log 3 / 2) :=
    (((HasPrimeSum.factorization (a+b)).const_mul 0.724).sub
      ((penalty_sum (a*b*(a+b))).div_const 1000)).sub (HasPrimeSum.three.div_const 2)
  have big : 9 ≤ log 2 / 3 + (2/3) * log (↑(a+b : ℕ) : ℝ) := by
    linarith only [hl,log_two_gt_d9]
  have h := global Shape.hex w R (fun _ : Unit => (a : Qbar)) (fun _ => -(b : Qbar))
    Fiber.three.q _ g _ hw stable avoid (fun _ => mem) Fiber.three.one_lt_q
    net.fin HasPrimeSum.zero.fin (fun _ => arch a b ha hb) (by
      intro p σ
      rw [map_natCast, map_neg, map_natCast]
      have eq : Shape.hex.padMin (a : PadicAlgCl p.val) (-(b : PadicAlgCl p.val)) = 0 := by
        rw [Shape.padMin, (jet p ha).padVal, (jet p hb).neg.padVal, min_zero p ha hb hab, mul_zero]
      exact ⟨fun _ => g p, fun _ => ⟨finite p ha hb hab, eq.le⟩,
        by simp [eq]⟩) (by rwa [HasPrimeSum.zero.eq, add_zero])
  rw [net.eq] at h
  have ht := expense R.card (Finset.card_pos.mpr ⟨_,mem⟩) size
  linarith only [h,ht,log_two_lt_d9]

end PlaneSum
end

namespace PlaneSum
def WeightedEstimate : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    172 * Real.log (↑(a+b : ℕ) : ℝ) ≤
      3 * (∑ p ∈ (a*b*(a+b)).primeFactors,
        (penalty ((a*b*(a+b)).factorization p) : ℝ) * Real.log p) + 3 * 1820

end PlaneSum

namespace PlaneGain
open Real PlaneSum WardMin

theorem penalty_mul (t r : ℕ) (hr : 0 < r) : penalty (t*r) ≤ penalty t*r := by
  have hle : ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 13, i ≤ j → penalty j ≤ penalty i ∨ i = 0 :=
    by decide +kernel
  by_cases ht : t = 0
  · simp [ht,penalty]
  have hlo := Nat.le_mul_of_pos_right t hr
  by_cases hi : t*r < 13
  · exact le_trans ((hle t (Finset.mem_range.mpr (by omega)) _
      (Finset.mem_range.mpr hi) hlo).resolve_right ht) (Nat.le_mul_of_pos_right _ hr)
  have hz (m : ℕ) (h : 13 ≤ m) : penalty m = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm]
    rfl
  rw [hz _ (by omega)]
  exact Nat.zero_le _

theorem log_factors (n : ℕ) :
    log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ)*log p := by
  rw [log_nat_eq_sum_factorization,Finsupp.sum,Nat.support_factorization]

theorem payment {m H : ℕ} (hH : 0 < H) (v g : Fin m → ℕ)
    (he : ∀ p : ℕ, p.Prime → ∃ r : Equiv.Perm (Fin m), ∀ i,
      (v i).factorization p = g (r i) * H.factorization p) :
    (∑ i, ∑ p ∈ (v i).primeFactors, (penalty ((v i).factorization p) : ℝ)*log p) ≤
      (↑(∑ i, penalty (g i)) : ℝ) * log H := by
  have sub (i) : (v i).primeFactors ⊆ H.primeFactors := by
    intro p hp
    obtain ⟨pp,pv,vn⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨r,hr⟩ := he p pp
    refine Nat.mem_primeFactors.mpr ⟨pp,?_,hH.ne'⟩
    by_contra h
    have ht := pp.factorization_pos_of_dvd vn pv
    rw [hr,Nat.factorization_eq_zero_of_not_dvd h,mul_zero] at ht
    omega
  refine le_trans (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (sub i) (f := fun p =>
      (penalty ((v i).factorization p) : ℝ)*log p) ?_)) ?_
  · intro p hp _
    exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
  rw [Finset.sum_comm,log_factors,Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have pp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨r,hr⟩ := he p pp
  have hpos := pp.factorization_pos_of_dvd hH.ne' (Nat.dvd_of_mem_primeFactors hp)
  rw [←Finset.sum_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast pp.one_lt.le))
  rw [←Nat.cast_sum,←Nat.cast_mul]
  apply Nat.cast_le.mpr
  rw [←Equiv.sum_comp r (fun i => penalty (g i)),Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [hr]; exact penalty_mul _ _ hpos

end PlaneGain

namespace PlaneGain
open Real PlaneSum WardMin

theorem vbound (ht : WeightedEstimate) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) : 172 * log (↑(a*b*(a+b) : ℕ) : ℝ) ≤
    9 * (∑ p ∈ (a*b*(a+b)).primeFactors,
        (penalty ((a*b*(a+b)).factorization p) : ℝ)*log p) + 16380 := by
  have he : a*b*(a+b) ≤ (a+b)^3 := by
    rw [pow_succ,sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right a b) (Nat.le_add_left b a))
  have h := log_le_log (by positivity : 0 < (↑(a*b*(a+b) : ℕ) : ℝ))
    (Nat.cast_le (α := ℝ) |>.mpr he)
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at h
  linarith only [h,ht a b ha hb hab]

theorem weighted_contra {m H : ℕ} (hm : 0 < m) (ht : WeightedEstimate)
    (hH : 0 < H) (hl : 25 ≤ log H)
    (g : Fin m → ℕ) (hg : 700*m + 9*(∑ i, penalty (g i)) ≤ 172*(∑ i, g i))
    (a b : Fin m → ℕ) (hab : ∀ i, 0 < a i ∧ 0 < b i ∧ Nat.Coprime (a i) (b i))
    (he : ∀ p : ℕ, p.Prime → ∃ r : Equiv.Perm (Fin m), ∀ i,
      (a i*b i*(a i+b i)).factorization p = g (r i) * H.factorization p) : False := by
  let v (i : Fin m) := a i * b i * (a i + b i)
  have hv (i) : 0 < v i := by
    obtain ⟨ha,hb,_⟩ := hab i
    unfold v
    positivity
  have e : (∑ i, log (↑(v i) : ℝ)) = (↑(∑ i, g i) : ℝ) * log H := by
    rw [←log_prod (fun i _ => Nat.cast_ne_zero.mpr (hv i).ne'),←Nat.cast_prod,
        product_by_orders hH v g hv he,Nat.cast_pow,log_pow]
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    vbound ht (a i) (b i) (hab i).1 (hab i).2.1 (hab i).2.2)
  rw [←Finset.mul_sum,e,Finset.sum_add_distrib,←Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at tot
  have hg' : (700:ℝ)*m + 9*(↑(∑ i, penalty (g i)) : ℝ) ≤
      172*(↑(∑ i, g i) : ℝ) := by exact_mod_cast hg
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  linarith only [tot,payment hH v g he,mul_le_mul_of_nonneg_right hg'
    (show 0 ≤ log H by linarith only [hl]),mul_le_mul_of_nonneg_left hl pm.le,pm]

theorem lower_67 {n H : ℕ} (hn : 67 ≤ n) (hH : 0 < H) (hd : (∏ p ∈ primeSet n, p) ∣ H) :
    25 ≤ log H := by
  let T : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31}
  have hs : ∀ p ∈ T, Nat.Prime p ∧ p ≤ 31 := by decide +kernel
  have sz : 2^37 ≤ ∏ p ∈ T, p := by decide +kernel
  have sub : T ⊆ primeSet n := by
    intro p hv
    obtain ⟨pp,pl⟩ := hs p hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pp,by omega⟩
  have hd' : (∏ p ∈ T, p) ∣ H := dvd_trans
    (Finset.prod_dvd_prod_of_subset T (primeSet n) (fun p => p) sub) hd
  have hH1 : 2^37 ≤ H := sz.trans (Nat.le_of_dvd hH hd')
  have h := log_le_log (by positivity : (0:ℝ) < 2^37)
    (show (2:ℝ)^37 ≤ H by exact_mod_cast hH1)
  rw [log_pow,Nat.cast_ofNat] at h
  linarith only [h,log_two_gt_d9]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem weight_table : ∀ n ∈ Finset.Ico 67 97, Nat.Prime n →
    700*(n/2) + 9*(∑ i ∈ Finset.range (n/2), penalty (gain n i)) ≤
      172*(∑ i ∈ Finset.range (n/2), gain n i) := by
  decide +kernel

end PlaneGain

namespace PlaneReduction
open PlaneGain PlaneWard WardMin PlaneSum

theorem no_weighted (ht : WeightedEstimate) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (P : E.toAffine.Point) (hp : (addOrderOf P).Prime)
    (hn : 67 ≤ addOrderOf P) (hi : addOrderOf P < 97) : False := by
  let n := addOrderOf P
  let _ : Fact n.Prime := ⟨hp⟩
  have low : 67 ≤ n := hn
  obtain ⟨x,hx⟩ := configuration (n := n) (by omega) E P rfl
  obtain ⟨H,hH,hd,a,b,hab,he⟩ := better (by omega : 17 ≤ n) hx
  have hg : 700*(n/2) + 9*(∑ i : Fin (n/2), penalty (gain n i.val)) ≤
      172*(∑ i : Fin (n/2), gain n i.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => penalty (gain n i)),Fin.sum_univ_eq_sum_range (gain n)]
    exact weight_table n (Finset.mem_Ico.mpr ⟨low,hi⟩) hp
  exact weighted_contra (m := n/2) (by omega) ht hH (lower_67 low hH hd)
    (fun i => gain n i.val) hg a b hab he

end PlaneReduction

namespace PlaneReduction
open OAI.NumberTheory.Beal.Cyclic in
theorem below_sixtyseven (global : Global Shape.Local)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (hp : (addOrderOf P).Prime) : addOrderOf P < 67 :=
  Nat.lt_of_not_ge fun h => no_weighted (PlaneSum.abcWeighted global)
    E P hp h (below_ninetyseven global E P hp)
end PlaneReduction
