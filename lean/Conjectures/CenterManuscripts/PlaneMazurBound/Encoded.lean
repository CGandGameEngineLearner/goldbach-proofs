import Conjectures.CenterManuscripts.PlaneMazurBound.Trace19

/- The trace construction uses a second exact check for bivariate
polynomial divisibility. Positive and negative coefficients are separated
before evaluation. Each base exceeds the corresponding coefficient bound,
so digit recovery yields an equality of polynomials. -/

namespace Plane23
open Plane17 Plane17.Bi Polynomial Finset
private theorem sum_digits_eq {b : ℕ} (hb : 0 < b) (p q : ℕ → ℕ)
    (hp : ∀ i, p i < b) (hq : ∀ i, q i < b)
    (n : ℕ) (he : ∑ i ∈ range n, p i * b^i = ∑ i ∈ range n, q i * b^i) :
    ∀ i < n, p i = q i := by
  induction n generalizing p q with
  | zero => simp
  | succ n ih =>
    have h (f : ℕ → ℕ) :
        ∑ i ∈ range (n+1), f i * b^i =
          f 0 + (∑ i ∈ range n, f (i+1) * b^i) * b := by
      rw [sum_range_succ', add_comm, sum_mul, pow_zero, mul_one]
      simp only [pow_succ, mul_assoc]
    rw [h p, h q] at he
    have h0 := congrArg (fun k => k % b) he
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hp 0),
      Nat.mod_eq_of_lt (hq 0)] at h0
    rintro (_ | i) hi
    · exact h0
    rw [h0] at he
    exact ih (fun k => p (k+1)) (fun k => q (k+1)) (fun k => hp _) (fun k => hq _)
      (Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel he)) i (Nat.lt_of_succ_lt_succ hi)

private theorem coeff_bound (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  let n := p.natDegree + i + 1
  rw [eval_eq_sum_range' (n := n) (by unfold n; omega)]
  simp only [one_pow, mul_one]
  exact single_le_sum (f := fun j => p.coeff j) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (show i < n by unfold n; omega))

private theorem poly_unique (p q : ℕ[X]) (b : ℕ)
    (hp : p.eval 1 < b) (hq : q.eval 1 < b) (he : p.eval b = q.eval b) : p = q := by
  ext i
  let n := p.natDegree + q.natDegree + i + 1
  rw [eval_eq_sum_range' (p := p) (n := n) (by unfold n; omega),
    eval_eq_sum_range' (p := q) (n := n) (by unfold n; omega)] at he
  exact sum_digits_eq (lt_of_le_of_lt (Nat.zero_le _) hp) p.coeff q.coeff
    (fun j => lt_of_le_of_lt (coeff_bound p j) hp) (fun j => lt_of_le_of_lt (coeff_bound q j) hq)
    n he i (by unfold n; omega)

noncomputable section
private theorem bi_unique (p q : Polynomial (Polynomial ℕ)) (a b : ℕ)
    (ha : Plane17.measure p 1 1 + Plane17.measure q 1 1 < a) (hb : Plane17.measure p a 1 + Plane17.measure q a 1 < b)
    (he : Plane17.measure p a b = Plane17.measure q a b) : p = q := by
  have h := poly_unique (p.map (evalRingHom a)) (q.map (evalRingHom a)) b
    (lt_of_le_of_lt (Nat.le_add_right _ _) hb)
    (lt_of_le_of_lt (Nat.le_add_left _ _) hb) he
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  have hc := congrArg (fun r : Polynomial ℕ => r.coeff i) h
  simp only [coeff_map, coe_evalRingHom] at hc
  have hc' (w : Polynomial (Polynomial ℕ)) : (w.coeff i).eval 1 ≤ Plane17.measure w 1 1 := by
    have := coeff_bound (w.map (evalRingHom 1)) i
    rw [coeff_map, coe_evalRingHom] at this
    exact this
  exact poly_unique _ _ a (lt_of_le_of_lt (hc' p) (lt_of_le_of_lt (Nat.le_add_right _ _) ha))
    (lt_of_le_of_lt (hc' q) (lt_of_le_of_lt (Nat.le_add_left _ _) ha)) hc

private theorem splitMask (q k d t : ℕ) (hd : d < 2^k)
    (h : q &&& (d + t * 2^k) = q) :
    (q % 2^k) &&& d = q % 2^k ∧ (q / 2^k) &&& t = q / 2^k := by
  have h1 := congrArg (fun x => x % 2^k) h
  simp only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd] at h1
  have h2 := congrArg (fun x => x >>> k) h
  rw [Nat.shiftRight_and_distrib] at h2
  simp only [Nat.shiftRight_eq_div_pow] at h2
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hd, zero_add] at h2
  exact ⟨h1,h2⟩

def stripe (d k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => d + stripe d k n * 2^k

private theorem packRow (q k d m : ℕ) (hd : d < 2^k)
    (h : q &&& stripe d k m = q) :
    ∃ p : ℕ[X], p.eval (2^k) = q ∧ p.eval 1 ≤ m*d := by
  induction m generalizing q with
  | zero =>
    simp [stripe] at h
    exact ⟨0, by simp [← h]⟩
  | succ m ih =>
    obtain ⟨h0,h1⟩ := splitMask q k d (stripe d k m) hd h
    obtain ⟨p,hp,hq⟩ := ih _ h1
    refine ⟨C (q % 2^k) + X*p, ?_, ?_⟩
    · simp only [eval_add,eval_C,eval_mul,eval_X,hp]
      exact Nat.mod_add_div _ _
    · simp only [eval_add,eval_C,eval_mul,eval_X,one_mul]
      rw [Nat.succ_mul, add_comm _ d]
      exact Nat.add_le_add (h0 ▸ Nat.and_le_right) hq

private theorem packBoth (q k l d m n : ℕ) (hd : d < 2^k)
    (hs : stripe d k m < 2^l) (h : q &&& stripe (stripe d k m) l n = q) :
    ∃ p : Polynomial (Polynomial ℕ), Plane17.measure p (2^k) (2^l) = q ∧
      Plane17.measure p 1 1 ≤ n*(m*d) ∧ Plane17.measure p (2^k) 1 ≤ n * stripe d k m := by
  induction n generalizing q with
  | zero =>
    simp [stripe] at h
    exact ⟨0, by simp [Plane17.measure, ← h]⟩
  | succ n ih =>
    obtain ⟨h0,h1⟩ := splitMask q l (stripe d k m) (stripe (stripe d k m) l n) hs h
    obtain ⟨p,hp,hq,hr⟩ := ih _ h1
    obtain ⟨r,he,hf⟩ := packRow _ _ _ _ hd h0
    refine ⟨C r + X*p, ?_, ?_, ?_⟩
    · simp only [Plane17.measure, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_mul,eval_add,eval_C,eval_mul,eval_X,coe_evalRingHom,he]
      rw [show eval (2^l) (p.map (evalRingHom (2^k))) = q / 2^l from hp]
      exact Nat.mod_add_div _ _
    · simp only [Plane17.measure, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_mul,eval_add,eval_C,eval_mul,eval_X,coe_evalRingHom,one_mul]
      rw [Nat.succ_mul,add_comm _ (m*d)]
      exact Nat.add_le_add hf hq
    · simp only [Plane17.measure, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_mul,eval_add,eval_C,eval_mul,eval_X,coe_evalRingHom,he,one_mul]
      rw [Nat.succ_mul,add_comm _ (stripe d k m)]
      exact Nat.add_le_add (h0 ▸ Nat.and_le_right) hr

private theorem measure_plus (f g : Polynomial (Polynomial ℕ)) (a b : ℕ) :
    Plane17.measure (f + g) a b = Plane17.measure f a b + Plane17.measure g a b := by simp [Plane17.measure]
private theorem measure_times (f g : Polynomial (Polynomial ℕ)) (a b : ℕ) :
    Plane17.measure (f * g) a b = Plane17.measure f a b * Plane17.measure g a b := by simp [Plane17.measure]

private abbrev biForm (f : Bi) := split (Polynomial.C X) (X : Polynomial (Polynomial ℕ)) f

private theorem control (f g : Bi) (p q : Polynomial (Polynomial ℕ))
    (a b c l : ℕ) (hp : Plane17.measure p a b ≤ c) (hq : Plane17.measure q a b ≤ c)
    (h : (split a b f).1 + (split a b f).2 +
         ((split a b g).1 + (split a b g).2) * (c+c) < l) :
    Plane17.measure ((biForm f).1 + (biForm g).2 * p + (biForm g).1 * q) a b +
    Plane17.measure ((biForm f).2 + (biForm g).1 * p + (biForm g).2 * q) a b < l := by
  rw [← encode a b f, ← encode a b g] at h
  simp only [measure_plus,measure_times]
  apply lt_of_eq_of_lt _ (lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_left (Plane17.measure (biForm g).1 a b + Plane17.measure (biForm g).2 a b)
       (Nat.add_le_add hp hq)) _) h)
  ring

set_option maxHeartbeats 1000000 in
theorem certifyDiv (f g : Bi) (k l d m n u v : ℕ)
    (hs : d < 2^k ∧ stripe d k m < 2^l)
    (ha : (split 1 1 f).1 + (split 1 1 f).2 +
         ((split 1 1 g).1 + (split 1 1 g).2) * (n*(m*d)+n*(m*d)) < 2^k)
    (hb : (split (2^k) 1 f).1 + (split (2^k) 1 f).2 +
         ((split (2^k) 1 g).1 + (split (2^k) 1 g).2) *
         (n * stripe d k m + n * stripe d k m) < 2^l)
    (he : u &&& stripe (stripe d k m) l n = u ∧ v &&& stripe (stripe d k m) l n = v ∧
      (split (2^k) (2^l) f).1 + (split (2^k) (2^l) g).2 * u + (split (2^k) (2^l) g).1 * v =
      (split (2^k) (2^l) f).2 + (split (2^k) (2^l) g).1 * u + (split (2^k) (2^l) g).2 * v)
    (x y : ℚ) (hg : value x y g = 0) : value x y f = 0 := by
  obtain ⟨hu,hv,he⟩ := he
  obtain ⟨p,hp,hpa,hpb⟩ := packBoth _ _ _ _ _ _ hs.1 hs.2 hu
  obtain ⟨q,hq,hqa,hqb⟩ := packBoth _ _ _ _ _ _ hs.1 hs.2 hv
  have h := bi_unique _ _ (2^k) (2^l) (control f g p q 1 1 _ _ hpa hqa ha)
    (control f g p q (2^k) 1 _ _ hpb hqb hb) (by
      simp only [measure_plus, measure_times, hp, hq]
      rw [← encode (2^k) (2^l) f, ← encode (2^k) (2^l) g] at he
      exact he)
  let φ := (evalRingHom y).comp (mapRingHom (eval₂RingHom (Nat.castRingHom ℚ) x))
  have hx : φ (Polynomial.C X) = x := by simp [φ]
  have hy : φ X = y := by simp [φ]
  have hy' (r : Bi) : value x y r = φ (biForm r).1 - φ (biForm r).2 := by
    have hh := map_split (R := Polynomial (Polynomial ℕ)) (S := ℚ) φ (Polynomial.C X) X r
    rw [hx, hy] at hh
    rw [value_eq, ← hh]
  have e := congrArg φ h
  simp only [map_add, map_mul] at e
  rw [hy',sub_eq_zero] at hg
  rw [hg] at e
  rw [hy',sub_eq_zero]
  exact add_right_cancel (add_right_cancel e)
end
end Plane23
