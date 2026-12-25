import Mathlib
import Conjectures.Bsd.ClosureShaStarEuclidGoalV1
import Conjectures.Bsd.ShaStarEuclideanOfFlatsV1.B04ModularExpand

noncomputable section

namespace Conjectures.Bsd.ShaStarEuclideanOfFlatsV1.Pump

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaStarEuclideanOfFlatsV1.Mod
open Filter
open scoped Classical

-- === EllipticRank/Star/Power/Balance.lean ===






variable {X I : Type} [Fintype I]

structure Balanced (A B r d k : ℕ) (L H : I → ℕ) (z : I → X → ℚ) : Prop where
  kraft : ∑ i, ((2:ℚ) ^ (L i + H i))⁻¹ ≤ 2 ^ r
  high (i x) : Whole (z i x * 2 ^ d / 2 ^ (B * H i))
  low (x) (s : ℕ) (f : ℕ → ℚ) (hf : ∀ l, |f l| ≤ 2 ^ (s + A*l)) :
    |∑ i, f (L i) * z i x| ≤ 2 ^ (s+k)

def tally {J : Type} [Fintype J] (L : I → ℕ) (w : J → I) : ℕ :=
  ∑ j, L (w j)

def message {J : Type} [Fintype J] (z : I → X → ℚ) (w : J → I) (x : J → X) : ℚ :=
  ∏ j, z (w j) (x j)

variable {A B r d k : ℕ} {L H : I → ℕ} {z : I → X → ℚ}

private theorem low_power (h : Balanced A B r d k L H z)
    (n : ℕ) (x : Fin n → X) (s : ℕ) (f : ℕ → ℚ) (hf : ∀ l, |f l| ≤ 2 ^ (s + A*l)) :
    |∑ w, f (tally L w) * message z w x| ≤ 2 ^ (s + k*n) := by
  induction n generalizing s f with
  | zero => simpa [tally, message] using hf 0
  | succ n ih =>
    let y (j : Fin n) := x j.succ
    let g (l : ℕ) := ∑ w, f (l + tally L w) * message z w y
    have hg (l) : |g l| ≤ 2 ^ (s + k*n + A*l) := by
      rw [add_right_comm s]
      exact ih y _ (fun t => f (l+t)) (fun t => by
        simpa only [mul_add, ← add_assoc] using hf (l+t))
    have e : (∑ w, f (tally L w) * message z w x) = ∑ i, g (L i) * z i (x 0) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold g
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [message, tally, Fin.prod_univ_succ, Fin.sum_univ_succ,
        Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, y]
      ring
    rw [e, Nat.mul_succ, ← add_assoc]
    exact h.low (x 0) _ g hg

theorem Balanced.power (h : Balanced A B r d k L H z) (n : ℕ) :
    Balanced A B (r*n) (d*n) (k*n)
      (tally L (J := Fin n)) (tally H) (message z) where
  kraft := by
    simp only [tally, ← Finset.sum_add_distrib, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_inv_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin n) i => ((2:ℚ) ^ (L i + H i))⁻¹)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h.kraft _
  high w x := by
    have g : Whole (∏ j, z (w j) (x j) * 2 ^ d / 2 ^ (B * H (w j))) :=
      Whole.prod fun _ _ => h.high ..
    rwa [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, Finset.prod_pow_eq_pow_sum,
      ← Finset.mul_sum] at g
  low := low_power h n

def keep (L H : I → ℕ) (r : ℕ) : Finset I :=
  Finset.univ.filter fun i => L i ≤ r ∧ H i ≤ r

theorem Balanced.count (h : Balanced A B r d k L H z) :
    (keep L H r).card ≤ 2 ^ (3*r) := by
  have b : ((keep L H r).card : ℚ) * (2 ^ (r+r))⁻¹ ≤ 2 ^ r := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans ?_ h.kraft
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (keep L H r)) (fun _ _ _ => by positivity))
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hl,hg⟩ := (Finset.mem_filter.mp hi).2
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ one_le_two (add_le_add hl hg))
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_add,
    show r+(r+r) = 3*r by omega] at b
  exact_mod_cast b

theorem Balanced.error (h : Balanced A B r d k L H z)
    {b : ℕ} (hA : k+b ≤ A*r) (hB : d+b ≤ B*r) (x : X) :
    Error b ((∑ i, z i x) - ∑ i ∈ keep L H r, z i x) := by
  let s := Finset.univ.filter fun i => L i ≤ r
  let bad := s.filter fun i => ¬ H i ≤ r
  let t := Finset.univ.filter fun i => ¬ L i ≤ r
  have e : ((∑ i, z i x) - ∑ i ∈ keep L H r, z i x) =
      (∑ i ∈ t, z i x) + ∑ i ∈ bad, z i x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => L i ≤ r)]
    change ((∑ i ∈ s, z i x) + _) - _ = _
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => H i ≤ r)]
    have : (s.filter fun i => H i ≤ r) = keep L H r := Finset.filter_filter ..
    rw [this]
    dsimp [bad, t]
    ring
  have high : Whole ((∑ i ∈ bad, z i x) / 2 ^ b) := by
    rw [Finset.sum_div]
    apply Whole.sum
    intro i hi
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (hB.trans (Nat.mul_le_mul_left B
      (le_of_not_ge (Finset.mem_filter.mp hi).2)))
    have g := (h.high i x).mul (Whole.two_pow c)
    have eq : z i x * 2 ^ d / 2 ^ (B * H i) * 2 ^ c = z i x / 2 ^ b := by
      rw [hc, pow_add, pow_add]
      field_simp
    rwa [eq] at g
  let f (l : ℕ) : ℚ := if ¬ l ≤ r then 2 ^ (k+b) else 0
  have hf (l) : |f l| ≤ 2 ^ (0+A*l) := by
    rw [zero_add]
    unfold f
    split
    · rename_i hl
      rw [abs_of_pos (by positivity)]
      exact pow_le_pow_right₀ one_le_two (hA.trans (Nat.mul_le_mul_left _ (le_of_not_ge hl)))
    · rw [abs_zero]; positivity
  have g := h.low x 0 f hf
  simp only [f, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum, zero_add] at g
  change |2 ^ (k+b) * ∑ i ∈ t, z i x| ≤ _ at g
  rw [abs_mul, abs_of_pos (by positivity), pow_add, mul_assoc] at g
  have low : |∑ i ∈ t, z i x| ≤ (2 ^ b)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_iff_right₀ (show (0:ℚ) < 2 ^ k by positivity)).mp (by rw [mul_one]; exact g)
  obtain ⟨a,ha⟩ := high
  rw [div_eq_iff (by positivity), mul_comm] at ha
  exact ⟨a, by rwa [e, ha, add_sub_cancel_right]⟩

structure Train (bits prec : ℕ) (target : X → ℚ) (letter : I → X → ℚ) where
  use (n : ℕ) : Finset (Fin n → I)
  card (n) : (use n).card ≤ 2 ^ (bits * n)
  perm (n) (σ : Equiv.Perm (Fin n)) (w : Fin n → I) :
    w ∘ σ ∈ use n ↔ w ∈ use n
  error (n) (x) : Error (prec*n) (tpow target n x - ∑ w ∈ use n, message letter w x)

def balancedTrain {target : X → ℚ} (e : ∀ x, target x = ∑ i, z i x)
    (h : Balanced A B r d k L H z)
    {b : ℕ} (hA : k+b ≤ A*r) (hB : d+b ≤ B*r) :
    Train (3*r) b target z where
  use n := keep (tally L) (tally H) (r*n)
  card n := by simpa [mul_assoc] using (h.power n).count
  perm n σ w := by
    have g (f) : tally f (w ∘ σ) = tally f w := Equiv.sum_comp σ (fun i => f (w i))
    simp [keep, g]
  error n x := by
    rw [tpow_apply]
    simp_rw [e]
    rw [Fintype.prod_sum]
    exact (h.power n).error (by rw [← add_mul, ← mul_assoc]; gcongr)
      (by rw [← add_mul, ← mul_assoc]; gcongr) x



-- === EllipticRank/Star/Power/Punch.lean ===





open scoped Classical

variable {S X Y : Type}

def Letter (M : Layout S Y) (u : Y → ℤ) (L : Layout S X) (w : X → ℚ) : Prop :=
  ∃ d : ℕ, ∃ z : X → ℤ, (∀ x, w x = z x / (2:ℚ)^d) ∧
    (M.Res u L z ∨ ∃ x : X, ∀ x' ≠ x, z x' = 0)

structure Book (L : Layout S X) (t : X → ℚ)
    (M : Layout S Y) (u : Y → ℤ) (prec : ℕ) where
  I : Type
  [fin : Fintype I]
  w : I → X → ℚ
  bits : ℕ
  train : Train bits prec t w
  valid : ∀ i, Letter M u L (w i)

instance bookFinInst {L : Layout S X} {t : X → ℚ} {M : Layout S Y} {u : Y → ℤ} {prec : ℕ}
    (B : Book L t M u prec) : Fintype B.I := B.fin


variable {L : Layout S X} {M : Layout S Y} {t : X → ℤ} {u : Y → ℤ}

section Slot

variable {I : Type}

private def alphabet (z : I → X → ℤ) (low high : X → ℤ) (d : ℕ) :
    (I ⊕ X ⊕ X) → X → ℚ :=
  fun i x => (Sum.elim (fun j => z j x)
    (Sum.elim (fun y => if x = y then low x else 0)
              (fun y => if x = y then high x else 0)) i : ℤ) / (2:ℚ)^d

private def lo (a : ℕ) : (I ⊕ X ⊕ X) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => a) (fun _ => 0))

private def hi (a : ℕ) : (I ⊕ X ⊕ X) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => a))

private theorem alphabet_valid (z : I → X → ℤ) (low high : X → ℤ) (d : ℕ)
    (hz : ∀ i, M.Res u L (z i)) (i) :
    Letter M u L (alphabet z low high d i) := by
  rcases i with i|(y|y)
  · exact ⟨d, z i, fun _ => rfl, .inl (hz i)⟩
  · exact ⟨d, fun x => if x = y then low x else 0, fun _ => rfl,
      .inr ⟨y, fun x h => ite_eq_right h⟩⟩
  · exact ⟨d, fun x => if x = y then high x else 0, fun _ => rfl,
      .inr ⟨y, fun x h => ite_eq_right h⟩⟩

variable [Fintype X] [Fintype I]
variable {d : ℕ} {z : I → X → ℤ} {low high : X → ℤ}

private theorem tally_test
    (e : ∀ x, 2 ^ d * t x = (∑ i, z i x) + high x + low x)
    (a : ℕ) (f : ℕ → ℚ) (x : X) :
    ∑ i, f (lo a i) * alphabet z low high d i x =
      f 0 * t x + (f a - f 0) * low x / 2 ^ d := by
  have g := congrArg (Int.cast (R := ℚ)) (e x)
  push_cast at g
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [alphabet, lo, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, ← Finset.sum_div,
    apply_ite Int.cast, Int.cast_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp
  rw [mul_assoc (f 0) (2 ^ d), g]
  ring

private theorem alphabet_balanced {a D m A B : ℕ}
    (e : ∀ x, 2 ^ d * t x = (∑ i, z i x) + high x + low x)
    (hc : Fintype.card I ≤ 2 ^ m)
    (hx : Fintype.card X ≤ 2 ^ a)
    (ht : ∀ x, |t x| ≤ 2 ^ a)
    (hl : ∀ x, |low x| ≤ 2 ^ D)
    (hh : ∀ x, (2:ℤ) ^ (B * a) ∣ high x)
    (hd : A*a + D ≤ d) :
    Balanced A B (m+2) d (a+2) (lo a) (hi a) (alphabet z low high d) where
  kraft := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [lo, hi, Sum.elim_inl, Sum.elim_inr, zero_add, add_zero,
      pow_zero, inv_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have h₁ : (Fintype.card X : ℚ) * (2 ^ a)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast hx
    have h₂ : (Fintype.card I : ℚ) ≤ 2 ^ m := by exact_mod_cast hc
    have h₃ : (1:ℚ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    rw [pow_add _ m]
    linarith only [h₁,h₂,h₃]
  high i x := by
    rw [alphabet, div_mul_cancel₀ _ (by positivity)]
    rcases i with i|(y|y)
    · simp only [hi, Sum.elim_inl, mul_zero, pow_zero, div_one]
      exact ⟨_, rfl⟩
    · simp only [hi, Sum.elim_inr, Sum.elim_inl, mul_zero, pow_zero, div_one]
      exact ⟨_, rfl⟩
    · simp only [hi, Sum.elim_inr]
      split
      · obtain ⟨c,g⟩ := hh x
        refine ⟨c, (div_eq_iff (by positivity)).mpr ?_⟩
        rw [mul_comm]
        exact_mod_cast g
      · simpa using Whole.zero
  low x s f hf := by
    rw [tally_test e]
    have h₀ : |f 0| ≤ 2 ^ s := by simpa using hf 0
    have h₁ : |f 0 * t x| ≤ 2 ^ (s+a) := by
      rw [abs_mul, pow_add]
      exact mul_le_mul h₀ (by exact_mod_cast ht x) (abs_nonneg _) (by positivity)
    have h₂ : |f a - f 0| ≤ 2 ^ (s + A*a + 1) := by
      rw [pow_succ, mul_two]
      exact (abs_sub ..).trans (add_le_add (hf _) (h₀.trans
        (pow_le_pow_right₀ one_le_two (by omega))))
    rw [show s + (a+2) = (s+a+1)+1 by omega, pow_succ, mul_two]
    refine (abs_add_le ..).trans (add_le_add (h₁.trans
      (pow_le_pow_right₀ one_le_two (by omega))) ?_)
    rw [abs_div, abs_of_pos (show (0:ℚ) < 2 ^ d by positivity), abs_mul,
      div_le_iff₀ (by positivity)]
    refine (mul_le_mul h₂ (show |(low x : ℚ)| ≤ 2 ^ D by exact_mod_cast hl x)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)

end Slot

private theorem slot [Fintype S] [Fintype X] [Fintype Y]
    {m a A B d prec dep : ℕ}
    (P : Expansion L t M u dep) (hc : Fintype.card P.I ≤ 2 ^ m)
    (hx : Fintype.card X ≤ 2 ^ a) (hy : Fintype.card Y ≤ 2 ^ a)
    (ht : ∀ x, |t x| ≤ 2 ^ a) (hu : ∀ y, |u y| ≤ 2 ^ a)
    (hd : A*a + (a+a+m) ≤ d)
    (hA : a+2 + prec ≤ A * (m+2))
    (hB : d + prec ≤ B * (m+2))
    (hd' : d ≤ dep) (hh : B*a ≤ dep) :
    ∃ Q : Book L (fun x => (t x : ℚ)) M u prec, Q.bits = 3 * (m+2) := by
  obtain ⟨z,high,low,hz,e,hl⟩ := P.clipped hc (P.z_abs hu hy) hd' hh
  let v x := 2 ^ (d+B*a) * high x
  have hh' (x) : 2 ^ (B*a) ∣ v x :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have g (x) : (t x : ℚ) = ∑ i, alphabet z low v d i x := by
    simpa only [one_mul, sub_self, zero_mul, zero_div, add_zero] using
      (tally_test (high := v) e a (fun _ => 1) x).symm
  have hb := alphabet_balanced e hc hx ht hl hh' hd
  exact ⟨{
    I := _
    w := alphabet z low v d
    bits := _
    train := balancedTrain g hb hA hB
    valid := alphabet_valid _ _ _ _ hz
  }, rfl⟩

open Filter

theorem fit [Fintype X] (t : X → ℤ) :
    ∀ᶠ c : ℕ in atTop, ∀ n,
      Fintype.card (Fin n → X) ≤ 2 ^ (c*n) ∧ ∀ x, |tpow t n x| ≤ 2 ^ (c*n) := by
  obtain ⟨b,h⟩ := bound_exists (fun x => (t x : ℚ))
  filter_upwards [eventually_ge_atTop (Fintype.card X), eventually_ge_atTop b] with c hc hb n
  refine ⟨(card_words _ n).trans (pow_le_pow_right₀ one_le_two
    (Nat.mul_le_mul_right n hc)), fun x => ?_⟩
  rw [pow_mul]
  exact tpow_abs (fun i => (show |t i| ≤ 2 ^ b by exact_mod_cast h i).trans
    (pow_le_pow_right₀ one_le_two hb)) n x

theorem punch [Fintype S] [Fintype X] [Fintype Y]
    (cmp : Comparison L (fun x => (t x : ℚ)) M (fun y => (u y : ℚ)))
    (prec rate : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∃ Q :
      Book (L.pow q) (tpow (fun x => (t x : ℚ)) q)
        (M.pow q) (tpow u q) (prec * q),
      rate * Q.bits ≤ q := by
  obtain ⟨c,ht,hu⟩ := ((fit t).and (fit u)).exists
  let r := 6 * (rate + 1)
  have hr : 0 < r := by unfold r; omega
  let A := (c+prec+2)*r
  let D := A*c + (c+c+1)
  let B := (D+prec)*r
  obtain ⟨_,h⟩ := cmp.expansion (D+B*c) hr
  filter_upwards [h, eventually_ge_atTop (2*r)] with q hq hqr
  obtain ⟨P,hc,-⟩ := hq
  rw [← cast_tpow]
  have g : q ≤ r * (q/r + 2) :=
    (Nat.lt_mul_div_succ q hr).le.trans (Nat.mul_le_mul_left _ (by omega))
  have hd : A*(c*q) + (c*q + c*q + q/r) ≤ D*q := by
    unfold D
    rw [add_mul, add_mul, add_mul, mul_assoc A, one_mul]
    gcongr
    exact Nat.div_le_self ..
  have hA : c*q+2+prec*q ≤ A * (q/r+2) := by
    unfold A
    rw [mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left _ g)
    rw [add_mul, add_mul]; omega
  have hB : D*q+prec*q ≤ B * (q/r+2) := by
    unfold B
    rw [mul_assoc, ← add_mul]
    exact Nat.mul_le_mul_left _ g
  obtain ⟨Q,he⟩ := slot P hc (ht q).1 (hu q).1 (ht q).2 (hu q).2 hd hA hB
    (by rw [add_mul D]; omega) (by rw [add_mul, mul_assoc B]; omega)
  have q₂ : 2 ≤ q/r := (Nat.le_div_iff_mul_le hr).mpr hqr
  refine ⟨Q, ?_⟩
  rw [he]
  calc
    _ ≤ (rate+1) * (3 * (2 * (q/r))) := by gcongr <;> omega
    _ = q/r * r := by unfold r; ring
    _ ≤ q := Nat.div_mul_le_self ..



-- === EllipticRank/Star/Power/Keys.lean ===





variable {S X Y : Type} {L : Layout S X} {M : Layout S Y}
variable {u : Y → ℤ} {w : X → ℚ}

private theorem spike {R : Type} [CommSemiring R] [Finite X] [Finite Y]
    {t : Y → R} (y : Y) (r : R) (h : t y * r = 1)
    {z : X → R} (x : X) (hz : ∀ x' ≠ x, z x' = 0) :
    M.Res t L z := by
  classical
  have pure : L.Pure (fun x' => if x' = x then (1:R) else 0) :=
    Layout.pure_eq L.local_id (fun _ _ _ _ => L.refl ..)
  have e : z = fun x' => t y * (r * z x * if x' = x then 1 else 0) := by
    funext x'
    split
    · subst x'; rw [mul_one, ← mul_assoc, h, one_mul]
    · rw [hz _ (by assumption), mul_zero, mul_zero]
  rw [e]
  exact Layout.res_pull_mul t (f := fun _ => y) (fun _ _ _ _ => M.refl ..)
    ((L.pure_const _).mul pure)

theorem Letter.res [Finite X] [Finite Y]
    (p : Letter M u L w) (h : (fun y => (u y : ℚ)) ≠ 0) :
    M.Res (fun y => (u y : ℚ)) L w := by
  obtain ⟨d,z,e,g⟩ := p
  rw [funext e]
  simp only [div_eq_mul_inv]
  refine Layout.Res.trans (U := fun x => (z x : ℚ)) ?_ (Layout.res_mul _ (L.pure_const _))
  rcases g with g | ⟨x,hx⟩
  · exact g.hom (Int.castRingHom ℚ)
  · obtain ⟨y,hy⟩ := Function.ne_iff.mp h
    exact spike y _ (mul_inv_cancel₀ hy) x fun i hi => by simp [hx _ hi]

variable [Fintype S] [Nonempty S] [Finite X]

theorem pure_int {f : X → ℤ} (hf : L.Pure f) :
    ∃ k, Pure k L (fun x => (f x : ℚ)) := by
  obtain ⟨g,hg,e⟩ := hf.factor_all
  obtain ⟨k,hk⟩ := Mod.Small.exists_forall (f := fun p : S × X => (g p.1 p.2 : ℚ))
    (fun _ => ⟨_,rfl⟩)
  exact ⟨k, Mod.Pure.iff.mpr ⟨fun s x => g s x,
    fun s _ _ h => congrArg _ (hg s _ _ h), fun s x => hk (s,x),
    fun x => by rw [e, Int.cast_prod]⟩⟩

private theorem inv_small (d : ℕ) : Small d ((2^d)⁻¹) := by
  refine ⟨?_,?_⟩
  · rw [abs_of_pos (by positivity)]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)).trans (one_le_pow₀ one_le_two)
  · exact ⟨1, by rw [inv_mul_cancel₀ (by positivity), Int.cast_one]⟩

variable [Fintype Y]

theorem Letter.kernel (p : Letter M u L w) (hu : ∃ y, u y = 1) :
    ∃ k, ∃ f : X × Y → ℚ, Pure k (L.prod M) f ∧
      ∀ x, w x = ∑ y, f (x,y) * u y := by
  obtain ⟨d,z,e,hz⟩ := p
  have h : M.Res u L z := by
    rcases hz with g | ⟨x,hx⟩
    · exact g
    · obtain ⟨y,hy⟩ := hu
      exact spike y 1 (by rw [mul_one, hy]) x hx
  obtain ⟨f,hf,g⟩ := (Layout.res_iff ..).mp h
  have hh : (L.prod M).Pure (fun p => f (p.2,p.1)) := hf.pull (f := Prod.swap)
    (fun _ _ _ h => ⟨h.2,h.1⟩)
  obtain ⟨k,hk⟩ := pure_int hh
  refine ⟨_, _, hk.mul (Pure.const _ (inv_small d)), fun x => ?_⟩
  rw [e,g,Int.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Int.cast_mul]
  ring



end Conjectures.Bsd.ShaStarEuclideanOfFlatsV1.Pump