import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace OdiousFactorial

/-- The exponent of p in a factorial. -/
def v (p n : ℕ) : ℕ := (Nat.factorial n).factorization p

lemma vstep (p n : ℕ) : v p (n+1) = v p n + (n+1).factorization p := by
  unfold v
  rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply, add_comm]

lemma plus_factor {p a j : ℕ} (hp : p.Prime) (hj : 0 < j) (ha : j*p ∣ a) :
    (a+j).factorization p = j.factorization p := by
  obtain ⟨k, rfl⟩ := ha
  rw [show j*p*k+j = j*(p*k+1) by ring,
    Nat.factorization_mul hj.ne' (Nat.succ_ne_zero _), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ p ∣ p*k+1 from
      fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right (Nat.dvd_mul_right p k)).mpr h)),
    Nat.add_zero]

lemma minus_factor {p a j : ℕ} (hp : p.Prime) (hj : 0 < j) (ha : j*p ∣ a)
    (hlt : j < a) : (a-j).factorization p = j.factorization p := by
  obtain ⟨k, rfl⟩ := ha
  rw [mul_assoc] at hlt ⊢
  have hpk : 1 < p*k := by
    by_contra! hh
    exact (not_le.mpr hlt) ((Nat.mul_le_mul_left j hh).trans (by simp))
  have hnd : ¬ p ∣ p*k-1 := by
    intro h
    apply hp.not_dvd_one
    apply (Nat.dvd_add_iff_right h).mpr
    rw [Nat.sub_add_cancel hpk.le]
    exact Nat.dvd_mul_right _ _
  rw [show j*(p*k)-j = j*(p*k-1) by rw [Nat.mul_sub, mul_one],
    Nat.factorization_mul hj.ne' (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

/-- A sufficiently divisible starting point makes the next block additive. -/
lemma forward {p a h : ℕ} (hp : p.Prime)
    (ha : ∀ j, 0 < j → j ≤ h → j*p ∣ a) : v p (a+h) = v p a + v p h := by
  induction h with
  | zero => simp [v]
  | succ h ih =>
    rw [← add_assoc, vstep, add_assoc a h 1, plus_factor hp (Nat.succ_pos _) (ha (h+1) (by omega) le_rfl),
      ih (fun j hj hle => ha j hj (by omega)), vstep p h, add_assoc]

/-- The same argument read backwards leaves the endpoint as a free factor. -/
lemma backward {p a h : ℕ} (hp : p.Prime) (hlt : h < a)
    (ha : ∀ j, 0 < j → j ≤ h → j*p ∣ a) :
    v p a = v p (a-(h+1)) + v p h + a.factorization p := by
  have aux : v p (a-1) = v p (a-(h+1)) + v p h := by
    induction h with
    | zero => simp [v]
    | succ h ih =>
      rw [ih (by omega) (fun j hj hle => ha j hj (by omega)), vstep p h]
      have hr : v p (a-(h+1)) = v p (a-(h+1+1)) + (h+1).factorization p := by
        have e := vstep p (a-(h+1+1))
        rw [show a-(h+1+1)+1 = a-(h+1) by omega, minus_factor hp
          (Nat.succ_pos _) (ha (h+1) (by omega) le_rfl) hlt] at e
        exact e
      rw [hr]
      omega
  have hs := vstep p (a-1)
  rw [show a-1+1 = a by omega, aux] at hs
  exact hs

/-- Among all further restrictions to multiples, take one with minimal image.
Its image is closed under translation by each of its elements. -/
lemma stable {G : Type} [AddCommGroup G] [Finite G] (f : ℕ → G)
    (hf : ∀ h, ∃ d : ℕ, 0 < d ∧ ∀ x, d ∣ x → f (x+h) = f x + f h)
    (q : ℕ) (hq : 0 < q) :
    ∃ b : ℕ, 0 < b ∧ q ∣ b ∧ ∃ S : AddSubgroup G, ∀ y, y ∈ S ↔ ∃ x, b ∣ x ∧ f x = y := by
  classical
  let C (b : ℕ) : Set G := {y | ∃ x, b ∣ x ∧ f x = y}
  have hex : ∃ m, ∃ b, 0 < b ∧ q ∣ b ∧ (C b).ncard = m :=
    ⟨_, q, hq, dvd_refl _, rfl⟩
  obtain ⟨b,hb,hqb,hmin⟩ := Nat.find_spec hex
  have hfix (d : ℕ) (hd : 0 < d) : C (b*d) = C b := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro y ⟨x,hx,rfl⟩
      exact ⟨x, dvd_trans (dvd_mul_right b d) hx, rfl⟩
    · rw [hmin]
      exact Nat.find_min' hex ⟨b*d, Nat.mul_pos hb hd,
        dvd_trans hqb (dvd_mul_right b d), rfl⟩
  have hadd : ∀ {y z}, y ∈ C b → z ∈ C b → y+z ∈ C b := by
    rintro y z hy ⟨h,hh,rfl⟩
    obtain ⟨d,hd,hadd⟩ := hf h
    rw [← hfix d hd] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨x+h, dvd_add (dvd_trans (dvd_mul_right b d) hx) hh,
      hadd x (dvd_trans (dvd_mul_left d b) hx)⟩
  have hz : (0:G) ∈ C b := by
    obtain ⟨d,_,hd⟩ := hf 0
    have hzero : f 0 = 0 := add_left_cancel ((hd 0 (dvd_zero _)).symm.trans (add_zero (f 0)).symm)
    exact ⟨0,dvd_zero _,hzero⟩
  have hneg : ∀ {y}, y ∈ C b → -y ∈ C b := by
    intro y hy
    let t : C b → C b := fun z => ⟨z.val+y, hadd z.property hy⟩
    have hi : Function.Injective t := by
      intro z w h
      exact Subtype.ext (add_right_cancel (congrArg Subtype.val h : z.val+y = w.val+y))
    obtain ⟨z,hz'⟩ := Finite.surjective_of_injective hi ⟨0,hz⟩
    have e : z.val+y = 0 := congrArg Subtype.val hz'
    exact (eq_neg_of_add_eq_zero_left e) ▸ z.property
  let S : AddSubgroup G := {carrier := C b, zero_mem' := hz, add_mem' := hadd, neg_mem' := hneg}
  exact ⟨b,hb,hqb,S,fun _ => Iff.rfl⟩

variable {M : ℕ}

/-- A common period sufficient for the first h shifts and all coordinates. -/
def period (P : Fin M → ℕ) (h : ℕ) := Nat.factorial h * ∏ i, P i

lemma period_pos {P : Fin M → ℕ} (hp : ∀ i, (P i).Prime) (h : ℕ) : 0 < period P h :=
  Nat.mul_pos (Nat.factorial_pos h) (Finset.prod_pos fun i _ => (hp i).pos)

lemma period_dvd (P : Fin M → ℕ) (h : ℕ) (i : Fin M) (j : ℕ) (hj : 0 < j) (hle : j ≤ h) :
    j*P i ∣ period P h :=
  Nat.mul_dvd_mul (Nat.dvd_factorial hj hle) (Finset.dvd_prod_of_mem P (Finset.mem_univ _))

lemma period_forward {P : Fin M → ℕ} (hp : ∀ i, (P i).Prime) {h x : ℕ}
    (hx : period P h ∣ x) (i : Fin M) : v (P i) (x+h) = v (P i) x + v (P i) h :=
  forward (hp i) fun j hj hle => dvd_trans (period_dvd P h i j hj hle) hx

/-- Comparing equal-length intervals ending at A and tA isolates the factor t. -/
lemma interval_compare {P : Fin M → ℕ} (hp : ∀ i, (P i).Prime)
    (i : Fin M) {b A t : ℕ} (hb : 0 < b) (ha : b ≤ A) (hd : period P b ∣ A)
    (ht : 0 < t) :
    v (P i) (t*A) + v (P i) (A-b) =
      v (P i) (t*A-b) + v (P i) A + t.factorization (P i) := by
  have h (a : ℕ) (h1 : b ≤ a) (h2 : period P b ∣ a) :
      v (P i) a = v (P i) (a-b) + v (P i) (b-1) + a.factorization (P i) := by
    have e := backward (p := P i) (a := a) (h := b-1) (hp i) (by omega)
      (fun j hj hle => dvd_trans (period_dvd P b i j hj (by omega)) h2)
    rwa [Nat.sub_add_cancel hb] at e
  have e := h (t*A) (ha.trans (Nat.le_mul_of_pos_left _ ht))
    (dvd_trans hd (dvd_mul_left _ _))
  rw [Nat.factorization_mul ht.ne' (by omega), Finsupp.add_apply] at e
  rw [e, h A ha hd]
  omega

/-- Prescribe all exponent residues simultaneously, even on multiples of any q. -/
lemma prescribe {P : Fin M → ℕ} (hp : ∀ i, (P i).Prime) (hin : Function.Injective P)
    (q : ℕ) (hq : 0 < q) (m : ℕ) [NeZero m] (r : Fin M → ℕ) :
    ∃ x, q ∣ x ∧ ∀ i, (v (P i) x : ZMod m) = (r i : ZMod m) := by
  classical
  let f : ℕ → Fin M → ZMod m := fun x i => (v (P i) x : ZMod m)
  have hf : ∀ h, ∃ d : ℕ, 0 < d ∧ ∀ x, d ∣ x → f (x+h) = f x + f h := by
    intro h
    refine ⟨period P h, period_pos hp _, ?_⟩
    intro x hx
    funext i
    simp only [f, Pi.add_apply, period_forward hp hx, Nat.cast_add]
  obtain ⟨b,hb,hqb,S,hS⟩ := stable f hf q hq
  have mem (x : ℕ) (hx : b ∣ x) : f x ∈ S := (hS _).mpr ⟨x,hx,rfl⟩
  let A := b * period P b
  have hA : b ∣ A := dvd_mul_right _ _
  have hle : b ≤ A := Nat.le_mul_of_pos_right _ (period_pos hp b)
  let e : Fin M → Fin M → ZMod m := fun j i => if i = j then 1 else 0
  have he (j : Fin M) : e j ∈ S := by
    have heq : f (P j*A) + f (A-b) = (f (P j*A-b) + f A) + e j := by
      funext i
      have h : (P j).factorization (P i) = if i = j then 1 else 0 := by
        rw [(hp j).factorization, Finsupp.single_apply]
        simp only [hin.eq_iff, eq_comm]
      have eq := interval_compare hp i hb hle (dvd_mul_left _ b) (hp j).pos
      rw [h] at eq
      simp only [Pi.add_apply, f, e]
      simpa only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        using congrArg (fun a : ℕ => (a : ZMod m)) eq
    have ht : b ∣ P j*A := dvd_trans hA (dvd_mul_left _ _)
    have hsum := S.add_mem (mem _ ht) (mem _ (Nat.dvd_sub hA (dvd_refl b)))
    rw [heq] at hsum
    exact (S.add_mem_cancel_left (S.add_mem (mem _ (Nat.dvd_sub ht (dvd_refl b)))
      (mem _ hA))).mp hsum
  have htot : (∑ j, r j • e j) ∈ S :=
    S.sum_mem fun j _ => S.nsmul_mem (he j) _
  obtain ⟨x,hx,hfx⟩ := (hS _).mp htot
  refine ⟨x,dvd_trans hqb hx,fun i => ?_⟩
  have hi := congrFun hfx i
  simp [Finset.sum_apply, e, f, nsmul_eq_mul, mul_ite] at hi
  exact hi

/-- Parity of the number of ones. -/
def wt (n : ℕ) : ZMod 2 := ((Nat.digits 2 n).sum : ZMod 2)

lemma join_wt {l d : ℕ} (hl : l < 2^d) (u : ℕ) :
    wt (l + 2^d*u) = wt l + wt u := by
  by_cases hu : u = 0
  · simp [hu, wt]
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 2) l).mpr hl
  have he := Nat.digits_append_zeroes_append_digits (n := l) (m := u)
    (k := d - (Nat.digits 2 l).length) (by decide : 1 < 2) (Nat.pos_of_ne_zero hu)
  rw [Nat.add_sub_of_le hlen] at he
  simp [wt, ← he, List.sum_append, List.sum_replicate]

lemma join_lt {l d u r : ℕ} (hl : l < 2^d) (hu : u < 2^r) :
    l + 2^d*u < 2^(d+r) := by
  rw [pow_add]
  calc
    _ < 2^d + 2^d*u := Nat.add_lt_add_right hl _
    _ = 2^d * (u+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hu

lemma one_bit (d : ℕ) : wt (2^d) = 1 := by
  have hz : wt 0 = 0 := by simp [wt]
  have ho : wt 1 = 1 := by
    unfold wt
    rw [Nat.digits_of_lt 2 1 (by decide) (by decide)]
    simp
  simpa only [zero_add, mul_one, hz, ho] using join_wt (l := 0) (d := d) (by positivity) 1

/-- Two possible words end at consecutive powers of two after adding c.
They differ by a single set bit before the addition. -/
lemma one_slot {c d : ℕ} (hc : 0 < c) (hd : c ≤ 2^d) (z : ZMod 2) :
    ∃ b : ℕ, b < 2^(d+2) ∧ b+c < 2^(d+2) ∧ wt (b+c) = wt b + z := by
  let b := 2^d-c
  have hb : b < 2^d := Nat.sub_lt (by positivity) hc
  have he : b+c = 2^d := Nat.sub_add_cancel hd
  have he' : b + 2^d + c = 2^(d+1) := by rw [pow_succ]; omega
  have ht : wt (b + 2^d) = wt b + 1 := by
    have hu : wt 1 = 1 := by simpa only [pow_zero] using one_bit 0
    simpa only [mul_one, hu] using join_wt hb 1
  have hlt : 2^(d+1) < 2^(d+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hh : ∀ x : ZMod 2, x = 1 ∨ x + 1 = 1 := by decide +kernel
  rcases hh (wt b + z) with h | h
  · refine ⟨b, by omega, by omega, ?_⟩
    rw [he, one_bit, h]
  · refine ⟨b+2^d, by omega, by omega, ?_⟩
    rw [he', one_bit, ht, add_right_comm, h]

/-- Disjoint words let us request a separate change for every shift. -/
lemma many_slots {c d : ℕ} (hc : 0 < c) (hd : c ≤ 2^d) (n : ℕ) (w : ℕ → ZMod 2) :
    ∃ a : ℕ, a < 2^((d+2)*n) ∧ ∀ i < n,
      a + 2^((d+2)*i)*c < 2^((d+2)*n) ∧
      wt (a + 2^((d+2)*i)*c) = wt a + w i := by
  induction n generalizing w with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨b,hb,hbc,hbw⟩ := one_slot hc hd (w 0)
    obtain ⟨a,ha,haw⟩ := ih (fun i => w (i+1))
    rw [show (d+2)*(n+1) = d+2+(d+2)*n by ring]
    refine ⟨b+2^(d+2)*a, join_lt hb ha, ?_⟩
    rintro (_ | i) hi
    · rw [mul_zero, pow_zero, one_mul, add_right_comm b]
      refine ⟨join_lt hbc ha, ?_⟩
      rw [join_wt hbc, join_wt hb, hbw, add_right_comm]
    · obtain ⟨hl,hw⟩ := haw i (by omega)
      rw [show (d+2)*(i+1) = d+2+(d+2)*i by ring, pow_add (2:ℕ) (d+2) ((d+2)*i),
        mul_assoc, add_assoc, ← mul_add]
      refine ⟨join_lt hb hl, ?_⟩
      rw [join_wt hb, join_wt hb, hw, add_assoc]

/-- Legendre's digit formula gives a uniform bound on the rounding loss. -/
lemma floor_bounds {p h u k : ℕ} (hp : p.Prime) (he : h = (p-1)*u) (hh : h < p^k) :
    v p h ≤ u ∧ u ≤ v p h + k := by
  have hd : (Nat.digits p h).sum ≤ (p-1)*k := by
    have hb := List.sum_le_length_nsmul (Nat.digits p h) (p-1)
      (fun _ hm => Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.one_lt hm))
    rw [smul_eq_mul, mul_comm] at hb
    exact hb.trans (Nat.mul_le_mul_left _ ((Nat.digits_length_le_iff hp.one_lt h).mpr hh))
  have hpos : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have hf : (p-1)*v p h = h - (Nat.digits p h).sum :=
    Nat.sub_one_mul_factorization_factorial hp
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hpos
    rw [hf, ← he]
    exact Nat.sub_le _ _
  · apply Nat.le_of_mul_le_mul_left _ hpos
    rw [← he, mul_add, hf]
    omega

def off (K d i : ℕ) := K+1+(d+2)*i

def shift (K d i : ℕ) := 2^(off K d i) * d

lemma shift_bounds {p K d c i n : ℕ} (hp : p.Prime) (he : d = (p-1)*c)
    (hK : K+1+(d+2)*n+d ≤ 2^K) (hi : i < n) :
    ∃ l, l < 2^(K+1) ∧
      2^K + v p (shift K d i) = l + 2^(K+1)*(2^((d+2)*i)*c) := by
  have hpow : shift K d i < p^(off K d i + d) := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hp.two_le _)
    unfold shift
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)
  have hmul : shift K d i = (p-1) * (2^(K+1)*(2^((d+2)*i)*c)) := by
    unfold shift off
    rw [pow_add, mul_left_comm (p-1), mul_left_comm (p-1), ← he, mul_assoc]
  obtain ⟨h1,h2⟩ := floor_bounds hp hmul hpow
  have ho : off K d i + d ≤ 2^K := by
    unfold off
    have hl := Nat.mul_le_mul_left (d+2) hi.le
    omega
  refine ⟨2^K + v p (shift K d i) - 2^(K+1)*(2^((d+2)*i)*c), ?_, ?_⟩
  · have hh : 0 < 2^K := by positivity
    have hkk : 2^(K+1) = 2^K * 2 := pow_succ _ _
    omega
  · omega

/-- A low word for one prime that realizes every requested parity change.
The initial K+1 bits absorb the errors in the factorial valuations. -/
lemma encode {p K d n : ℕ} (hp : p.Prime) (hd : 0 < d) (hdiv : p-1 ∣ d)
    (hK : K+1+(d+2)*n+d ≤ 2^K) (w : ℕ → ZMod 2) :
    ∃ r : ℕ, r < 2^(K+1+(d+2)*n) ∧ ∀ i < n,
      r + v p (shift K d i) < 2^(K+1+(d+2)*n) ∧
      wt (r + v p (shift K d i)) = wt r + w i := by
  obtain ⟨c,he⟩ := hdiv
  have hc : 0 < c := Nat.pos_of_ne_zero fun h => by simp [h] at he; omega
  have hcd : c ≤ 2^d := by
    have hl := Nat.le_mul_of_pos_left c (Nat.sub_pos_of_lt hp.one_lt)
    exact (hl.trans he.ge).trans Nat.lt_two_pow_self.le
  let l (i : ℕ) := 2^K + v p (shift K d i) - 2^(K+1)*(2^((d+2)*i)*c)
  let z (i : ℕ) := wt (2^K) + w i - wt (l i)
  obtain ⟨a,ha,haw⟩ := many_slots hc hcd n z
  have hbase : 2^K < 2^(K+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨2^K + 2^(K+1)*a, join_lt hbase ha, ?_⟩
  intro i hi
  obtain ⟨u,hu,heq⟩ := shift_bounds hp he hK hi
  have hlu : l i = u := by unfold l; rw [heq, Nat.add_sub_cancel]
  obtain ⟨hb,hw⟩ := haw i hi
  have hc' : 2^K + 2^(K+1)*a + v p (shift K d i) =
      u + 2^(K+1)*(a+2^((d+2)*i)*c) := by
    rw [add_right_comm, heq, mul_add, add_assoc, add_comm (2^(K+1)*(_*c))]
  rw [hc']
  refine ⟨join_lt hu hb, ?_⟩
  rw [join_wt hu, hw, join_wt hbase]
  unfold z
  rw [hlu]
  ring

lemma lift_word {L x r t : ℕ} (he : (x : ZMod (2^L)) = (r : ZMod (2^L)))
    (hlt : r+t < 2^L) (z : ZMod 2) (hw : wt (r+t) = wt r + z) :
    wt (x+t) = wt x + z := by
  have hr : r < 2^L := by omega
  have hm := congrArg ZMod.val he
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr] at hm
  have hh := Nat.mod_add_div x (2^L)
  rw [hm] at hh
  let u := x / 2^L
  have heq : x = r + 2^L*u := hh.symm
  rw [heq, add_right_comm r _ t, join_wt hlt, join_wt hr, hw, add_right_comm]

/-- Enumerate the possible corrections before choosing the base point.
Once it is known, one of the shifts gives exactly the required correction. -/
lemma simultaneous {P : Fin M → ℕ} (hp : ∀ j, (P j).Prime) (hin : Function.Injective P) :
    ∃ y : ℕ, 1 ≤ y ∧ ∀ j, wt (v (P j) (2*y)) = 1 := by
  classical
  let n := Fintype.card (Fin M → ZMod 2)
  let E : (Fin M → ZMod 2) ≃ Fin n := Fintype.equivFin _
  let w (i : ℕ) : Fin M → ZMod 2 := if hi : i < n then E.symm ⟨i,hi⟩ else 0
  let d := ∏ j, (P j - 1)
  have hd : 0 < d := Finset.prod_pos fun j _ => Nat.sub_pos_of_lt (hp j).one_lt
  have hdiv (j : Fin M) : P j - 1 ∣ d :=
    Finset.dvd_prod_of_mem (fun j => P j - 1) (Finset.mem_univ j)
  let T := (d+2)*n + d
  let K := T+1
  have hK : K+1+(d+2)*n+d ≤ 2^K := by
    have hT : T < 2^T := Nat.lt_two_pow_self
    rw [show 2^K = 2^T*2 from pow_succ _ _]
    unfold K T at *
    omega
  let L := K+1+(d+2)*n
  have henc (j : Fin M) := encode (hp j) hd (hdiv j) hK (fun i => w i j)
  let r (j : Fin M) := Classical.choose (henc j)
  let factor (i : Fin n) := period P (shift K d i.val)
  let q := 2 * ∏ i, factor i
  have hq : 0 < q := Nat.mul_pos (by decide) (Finset.prod_pos fun i _ => period_pos hp _)
  obtain ⟨x,hx,hres⟩ := prescribe hp hin q hq (2^L) r
  let z : Fin M → ZMod 2 := fun j => 1 - wt (v (P j) x)
  let i := E z
  have hw : w i.val = z := by
    simp only [w, dite_eq_left i.isLt, Fin.eta]
    exact E.symm_apply_apply _
  let h := shift K d i.val
  have hper : period P h ∣ x := dvd_trans (Finset.dvd_prod_of_mem factor (Finset.mem_univ i))
    (dvd_trans (dvd_mul_left _ 2) hx)
  have hh : 0 < h := Nat.mul_pos (by positivity) hd
  have hdv : 2 ∣ x+h := by
    apply dvd_add (dvd_trans (dvd_mul_right 2 _) hx)
    exact dvd_trans (dvd_pow_self 2 (show off K d i.val ≠ 0 by unfold off; omega))
      (dvd_mul_right _ d)
  have hy := Nat.mul_div_cancel' hdv
  refine ⟨(x+h)/2, by omega, fun j => ?_⟩
  rw [hy, period_forward hp hper]
  have hb : r j + v (P j) h < 2^L ∧ wt (r j + v (P j) h) = wt (r j) + w i.val j :=
    (Classical.choose_spec (henc j)).2 i.val i.isLt
  rw [lift_word (hres j) hb.1 _ hb.2, hw]
  exact add_sub_cancel _ _

lemma odd_of_wt {u : ℕ} (h : wt u = 1) : Odd (Nat.digits 2 u).sum := by
  have he := congrArg ZMod.val h
  rw [wt, ZMod.val_natCast, ZMod.val_one] at he
  exact Nat.odd_iff.mpr he

end OdiousFactorial

theorem Conjectures.Oeis.A240669 : (∀ M : ℕ, ∃ n : ℕ, 1 ≤ n ∧
  ∀ k < M, Odd ((Nat.digits 2 ((Nat.factorial (2 * n)).factorization (Nat.nth Nat.Prime k))).sum)) := by
  intro M
  let P : Fin M → ℕ := fun i => Nat.nth Nat.Prime i.val
  have hp (i : Fin M) : (P i).Prime := Nat.prime_nth_prime _
  have hi : Function.Injective P := by
    intro i j h
    apply Fin.ext
    exact (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).injective h
  obtain ⟨n, hn, h⟩ := OdiousFactorial.simultaneous hp hi
  exact ⟨n, hn, fun k hk => OdiousFactorial.odd_of_wt (h ⟨k,hk⟩)⟩
