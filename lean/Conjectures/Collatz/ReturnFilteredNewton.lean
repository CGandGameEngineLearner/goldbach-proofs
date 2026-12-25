import Mathlib

/- Unit-scale first-entry problem and parity framework from the Goldbach
collatz-return guide, sections 2 and 5, revision 7c9445915fd4044de47845618328794ee011cdc7.
https://github.com/Esythium/goldbach-proofs/blob/7c9445915fd4044de47845618328794ee011cdc7/research/proposals/collatz-recurrence/routes/return.md
This proof treats residue-filtered starts at odd scales and arbitrary
endpoint tests. It proves the cutoff and exact expansion including time zero. -/

/-!
# Discrete growth of dyadic shortcut preimages
The endpoint is fixed and the initial interval expands with the number of steps.
On each progression of a common period we obtain a positive Newton expansion,
valid from index zero. No assumption about eventual cycles is made.
-/

namespace DyadicReturn

open Finset
open scoped Classical

private def stepC (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def runC (n x : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) x (fun _ y => stepC y) n

private lemma run_succ (n x : ℕ) : runC (n+1) x = runC n (stepC x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg stepC ih

/-- An initial segment with d odd steps moves the starting interval into a band
of scale c = 3^d. Keep the image of that segment as a periodic predicate. -/
private noncomputable def preimages (y c : ℕ) (P : ℕ → Prop) (n : ℕ) :=
  (Ico (2^n*c) (2^(n+1)*c)).filter fun x => P x ∧ runC n x = y

private noncomputable def cnt (y c : ℕ) (P : ℕ → Prop) (n : ℕ) :=
  (preimages y c P n).card

private def stable (c : ℕ) (P : ℕ → Prop) :=
  ∀ ⦃x z⦄, x ≡ z [MOD c] → P x → P z

private def shiftE (i : ℕ) (P : ℕ → Prop) (x : ℕ) := P (2^i*x)
private def shiftO (P : ℕ → Prop) (x : ℕ) := ∃ u : ℕ, 3*u+1 = 2*x ∧ P u

private lemma stableE {c P} (h : stable c P) (i : ℕ) : stable c (shiftE i P) :=
  fun _ _ e => h (e.mul_left _)

private lemma stableO {c P} (h : stable c P) : stable (3*c) (shiftO P) := by
  rintro x z e ⟨u,hu,hp⟩
  have a := e.mul_left 2
  have b : 2*x ≡ 2*z [MOD 3] := a.of_dvd (dvd_mul_right _ _)
  change (2*x) % 3 = (2*z) % 3 at b
  obtain ⟨v,hv⟩ : ∃ v, 3*v+1 = 2*z := ⟨(2*z-1)/3,by omega⟩
  rw [←hu,←hv] at a
  exact ⟨v,hv,h (Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) a)) hp⟩

private lemma count_split (y c : ℕ) (P : ℕ → Prop) (n : ℕ) :
    cnt y c P (n+1) = cnt y c (shiftE 1 P) n + cnt y (3*c) (shiftO P) n := by
  have bound : 2^(n+1)*c = 2*(2^n*c) := by ring
  have high : 2^(n+1+1)*c = 4*(2^n*c) := by ring
  have scaled : 2^(n+1)*(3*c) = 6*(2^n*c) := by ring
  have low : 2^n*(3*c) = 3*(2^n*c) := by ring
  unfold cnt
  rw [← card_filter_add_card_filter_not (fun x => x % 2 = 0)]
  congr 1
  · apply card_bij (fun x _ => x/2)
    · intro x hx
      simp only [preimages,mem_filter,mem_Ico,bound,high,shiftE,pow_one] at *
      obtain ⟨⟨⟨l,u⟩,p,t⟩,e⟩ := hx
      rw [run_succ,stepC,ite_eq_left e] at t
      exact ⟨⟨by omega,by omega⟩,by rwa [show 2*(x/2) = x by omega],t⟩
    · intro x hx z hz h
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hz).2
      omega
    · intro z hz
      simp only [preimages,mem_filter,mem_Ico,bound,high,shiftE,pow_one] at *
      obtain ⟨⟨l,u⟩,p,t⟩ := hz
      refine ⟨2*z,⟨⟨⟨by omega,by omega⟩,p,?_⟩,by omega⟩,by omega⟩
      simpa [run_succ,stepC] using t
  · apply card_bij (fun x _ => (3*x+1)/2)
    · intro x hx
      simp only [preimages,mem_filter,mem_Ico,bound,high,scaled,low,shiftO] at *
      obtain ⟨⟨⟨l,u⟩,p,t⟩,e⟩ := hx
      rw [run_succ,stepC,ite_eq_right e] at t
      exact ⟨⟨by omega,by omega⟩,⟨x,by omega,p⟩,t⟩
    · intro x hx z hz h
      omega
    · intro z hz
      simp only [preimages,mem_filter,mem_Ico,bound,high,scaled,low,shiftO] at *
      obtain ⟨⟨l,u⟩,⟨x,e,p⟩,t⟩ := hz
      refine ⟨x,⟨⟨⟨by omega,by omega⟩,p,?_⟩,by omega⟩,by omega⟩
      rwa [run_succ,stepC,ite_eq_right (by omega),e,Nat.mul_div_cancel_left _ (by decide)]

private lemma shift_add (i j : ℕ) (P : ℕ → Prop) :
    shiftE j (shiftE i P) = shiftE (i+j) P := by
  funext x
  simp only [shiftE,pow_add,mul_assoc]

private lemma shift_zero (P : ℕ → Prop) : shiftE 0 P = P := by
  funext x
  simp [shiftE]

private lemma shift_period {c q P} (hp : stable c P) (per : 2^q ≡ 1 [MOD c]) :
    shiftE q P = P := by
  funext x
  have e := per.mul_right x
  rw [one_mul] at e
  exact propext ⟨hp e,hp e.symm⟩

private lemma below_band {y c : ℕ} (lt : y < c) (n) (P) : cnt y c P n = 0 := by
  induction n generalizing c P with
  | zero =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x h
    have l := (mem_Ico.mp (mem_filter.mp h).1).1
    have e : x = y := (mem_filter.mp h).2.2
    simp only [pow_zero,one_mul] at l
    omega
  | succ n ih =>
    rw [count_split,ih lt,ih (show y < 3*c by omega),zero_add]

/-- Newton coefficients are naturals, and the degree is strictly below d. -/
def Expansion (d : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ t, f t = ∑ i ∈ range d, t.choose i * a i

lemma Expansion.zero (d : ℕ) : Expansion d (fun _ => 0) :=
  ⟨fun _ => 0,by simp⟩

lemma Expansion.add {d f g} (hf : Expansion d f) (hg : Expansion d g) :
    Expansion d (fun t => f t + g t) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨fun i => a i + b i,fun t => by simp only [ha,hb,mul_add,sum_add_distrib]⟩

lemma Expansion.accumulate {d f g} (hg : Expansion d g)
    (h : ∀ t, f (t+1) = f t + g t) : Expansion (d+1) f := by
  obtain ⟨a,ha⟩ := hg
  let b : ℕ → ℕ := fun i => Nat.casesOn i (f 0) a
  refine ⟨b,fun t => ?_⟩
  induction t with
  | zero => simp [sum_range_succ',b,Nat.choose_eq_zero_of_lt]
  | succ t ih =>
    rw [h, ih, ha, sum_range_succ', sum_range_succ' (n := d)]
    simp only [Nat.choose_succ_succ, Nat.choose_zero_right, add_mul, sum_add_distrib]
    change _ + _ + _ = (∑ i ∈ range d, t.choose i * a i) + _ + _
    ac_rfl

/-- Unfold the even branch until the original residue constraint returns.
The first odd branch has already spent one degree of growth. -/
private lemma expandCnt (d : ℕ) {y c q : ℕ} (hy : y < c * 3^d)
    (per : ∀ j < d, 2^q ≡ 1 [MOD c * 3^j]) {P : ℕ → Prop} (st : stable c P) (n : ℕ) :
    Expansion d (fun t => cnt y c P (n + t*q)) := by
  induction d generalizing c P n with
  | zero =>
    simp only [pow_zero, mul_one] at hy
    simpa only [below_band hy] using (Expansion.zero 0)
  | succ d ih =>
    have sub : y < 3*c*3^d := by rw [show 3*c*3^d = c*3^(d+1) by ring]; exact hy
    have per' : ∀ j < d, 2^q ≡ 1 [MOD 3*c * 3^j] := by
      intro j hj
      rw [show 3*c*3^j = c*3^(j+1) by ring]
      exact per (j+1) (by omega)
    have peel (r : ℕ) (Q : ℕ → Prop) (hs : stable c Q) :
        ∃ g, Expansion d g ∧ ∀ t, cnt y c Q (n+t*q+r) =
          cnt y c (shiftE r Q) (n+t*q) + g t := by
      induction r generalizing Q with
      | zero => exact ⟨_,Expansion.zero d,by simp [shift_zero]⟩
      | succ r hr =>
        obtain ⟨g,hg,h⟩ := hr (shiftE 1 Q) (stableE hs 1)
        refine ⟨_,hg.add (ih sub per' (stableO hs) (n+r)),fun t => ?_⟩
        rw [← Nat.add_assoc, count_split,h,shift_add,Nat.add_comm 1 r,
          show n+r+t*q = n+t*q+r by omega, Nat.add_assoc]
    obtain ⟨g,hg,h⟩ := peel q P st
    apply hg.accumulate
    intro t
    have e : 2^q ≡ 1 [MOD c] := by simpa using per 0 (by omega)
    simpa only [Nat.add_mul,one_mul,← Nat.add_assoc,shift_period st e] using h t

/-- Dyadic preimages with any periodic starting restriction have an exact
nonnegative Newton expansion on each residue class. -/
theorem endpoint_expansion {y c d q : ℕ} (hy : y < c * 3^(d+1))
    (per : 2^q ≡ 1 [MOD c * 3^d]) {P : ℕ → Prop}
    (st : ∀ ⦃x z : ℕ⦄, x ≡ z [MOD c] → P x → P z) (n : ℕ) :
    Expansion (d+1) (fun t => ((Ico (2^(n+t*q)*c) (2^(n+t*q+1)*c)).filter
      (fun x => P x ∧ runC (n+t*q) x = y)).card) := by
  exact expandCnt (d+1) hy (fun j hj =>
    per.of_dvd (Nat.mul_dvd_mul_left c (pow_dvd_pow 3 (by omega)))) st n

lemma Expansion.sum {α : Type} (S : Finset α) {d : ℕ} {f : α → ℕ → ℕ}
    (h : ∀ x ∈ S, Expansion d (f x)) :
    Expansion d (fun t => ∑ x ∈ S, f x t) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Expansion.zero d)
  | @insert x S hx ih =>
    have add := (h x (mem_insert_self _ _)).add
      (ih fun i hi => h i (mem_insert_of_mem hi))
    simpa only [sum_insert hx] using add

noncomputable def samples (c : ℕ) (P : ℕ → Prop) (n : ℕ) :=
  (Ico (2^n*c) (2^(n+1)*c)).filter P

noncomputable def arrivals (c : ℕ) (P : ℕ → Prop) (F : ℕ → Bool) (n : ℕ) :=
  ((samples c P n).filter (fun x => F (runC n x) = true)).card

/-- A single period and degree work for every test supported below a fixed bound. -/
theorem bounded_test {c d q : ℕ} {P : ℕ → Prop} (st : stable c P)
    (per : 2^q ≡ 1 [MOD c*3^d]) (F : ℕ → Bool)
    (bound : ∀ y, F y = true → y < c*3^(d+1)) (s : ℕ) :
    Expansion (d+1) (fun t => arrivals c P F (s + t*q)) := by
  let S := (range (c*3^(d+1))).filter (fun y => F y = true)
  have eq (n : ℕ) : arrivals c P F n = ∑ y ∈ S, cnt y c P n := by
    have same (x : ℕ) : runC n x ∈ S ↔ F (runC n x) = true :=
      ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_range.mpr (bound _ h),h⟩⟩
    simpa only [arrivals,cnt,preimages,same,samples,filter_filter] using
      (sum_card_fiberwise_eq_card_filter (samples c P n) S (runC n)).symm
  simp_rw [eq]
  apply Expansion.sum S (f := fun y t => cnt y c P (s+t*q))
  intro y hy
  exact endpoint_expansion (mem_range.mp (mem_filter.mp hy).1) per st s

private lemma even_prefix (y c n t : ℕ) (P : ℕ → Prop) :
    cnt y c (shiftE t P) n ≤ cnt y c P (n+t) := by
  induction t generalizing P with
  | zero => simp [shift_zero]
  | succ t ih =>
    rw [← Nat.add_assoc n t 1,count_split]
    apply le_add_right
    simpa only [shift_add,add_comm 1] using ih (shiftE 1 P)

private lemma no_start {c y : ℕ} (hy : 2*c ≤ y) (P : ℕ → Prop) :
    cnt y c P 0 = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x h
  obtain ⟨hi,_,hx⟩ := mem_filter.mp h
  change x = y at hx
  have hlt := (mem_Ico.mp hi).2
  simp only [zero_add,pow_one] at hlt
  omega

/-- One hit at level d forces at least the full number of degree d monomials
in t+1 variables at every subsequent step of this progression. -/
private lemma amplify (d : ℕ) {y c q : ℕ} (hq : 0 < q) (hy : c*3^d ≤ y)
    (per : 2^q ≡ 1 [MOD c*3^d]) {P} (st : stable c P) {n} (hit : 0 < cnt y c P n)
    (t : ℕ) : (t+d).choose d ≤ cnt y c P (n+t*q) := by
  induction d generalizing c n P t with
  | zero =>
    have cyc : shiftE (t*q) P = P := by
      apply shift_period st
      rw [mul_comm, pow_mul]
      simpa using (per.of_dvd (dvd_mul_right c (3^0))).pow t
    simpa only [cyc, Nat.choose_zero_right] using
      le_trans (show 1 ≤ cnt y c (shiftE (t*q) P) n by rwa [cyc]) (even_prefix y c n (t*q) P)
  | succ d ih =>
    have large : 2*c ≤ y := by
      have he : 3 ≤ 3^d.succ := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ d.succ)
      exact (show 2*c ≤ c*3^d.succ by nlinarith).trans hy
    have cyc := per.of_dvd (dvd_mul_right c (3^d.succ))
    rw [show c*3^d.succ = 3*c*3^d by rw [pow_succ]; ring] at hy per
    induction n generalizing P t with
    | zero => rw [no_start large] at hit; omega
    | succ n hn =>
      rw [count_split] at hit
      rcases show 0 < cnt y c (shiftE 1 P) n ∨ 0 < cnt y (3*c) (shiftO P) n by omega with he | ho
      · rw [show n+1+t*q = n+t*q+1 by omega,count_split]
        exact le_add_right (hn (stableE st 1) he t)
      · induction t with
        | zero =>
          simp only [zero_add,Nat.choose_self,zero_mul,add_zero,count_split]
          exact ho.trans_le (Nat.le_add_left _ _)
        | succ t ht =>
          have ev := even_prefix y c (n+1+t*q) (q-1) (shiftE 1 P)
          rw [shift_add,show 1+(q-1) = q by omega,shift_period st cyc,
            show n+1+t*q+(q-1) = n+t.succ*q by rw [Nat.succ_mul]; omega] at ev
          have odd := ih hy per (stableO st) ho t.succ
          rw [show n+1+t.succ*q = n+t.succ*q+1 by omega,count_split,
              show t.succ+d.succ = (t+d.succ).succ by omega, Nat.choose_succ_succ,
              Nat.add_comm ((t+d.succ).choose d)]
          rw [show t.succ+d = t+d.succ by omega] at odd
          exact Nat.add_le_add (ht.trans ev) odd

/-- Polynomial growth with a single constant for this test. -/
def Growth (c : ℕ) (P : ℕ → Prop) (F : ℕ → Bool) (d : ℕ) : Prop :=
  ∃ C : ℕ, ∀ n, arrivals c P F n ≤ C*(n+1)^d

/-- Only values attained at the specified dyadic time are observable. -/
def Cutoff (c : ℕ) (P : ℕ → Prop) (F : ℕ → Bool) (d : ℕ) : Prop :=
  ∀ n x : ℕ, 2^n*c ≤ x → x < 2^(n+1)*c → P x → F (runC n x) = true →
    runC n x < c*3^(d+1)

private lemma lower_obstruction {a d n q C : ℕ} (low : (a+(d+1)).choose (d+1) ≤ C*(n+a*q+1)^d)
    (ha : (d+1).factorial*C*(n+q+1)^d ≤ a) : False := by
  have h := Nat.pow_sub_le_descFactorial (a+(d+1)) (d+1)
  rw [show a+(d+1)+1-(d+1) = a+1 by omega,Nat.descFactorial_eq_factorial_mul_choose] at h
  have z : (a+1)^d * (a+1) ≤ (a+1)^d * a := calc
    _ = (a+1)^(d+1) := (pow_succ _ _).symm
    _ ≤ _ := h
    _ ≤ (d+1).factorial * (C * (n+a*q+1)^d) := Nat.mul_le_mul_left _ low
    _ ≤ (d+1).factorial * (C * ((a+1)*(n+q+1))^d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) d))
    _ = (a+1)^d * ((d+1).factorial*C*(n+q+1)^d) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ ha
  exact (Nat.not_succ_le_self a) (Nat.le_of_mul_le_mul_left z (by positivity))

private lemma period {c : ℕ} (hc : Nat.Coprime 2 c) (d : ℕ) :
    0 < (c*3^d).totient ∧ 2^((c*3^d).totient) ≡ 1 [MOD c*3^d] := by
  have pos : 0 < c := by
    by_contra! le
    simp [Nat.eq_zero_of_le_zero le] at hc
  exact ⟨Nat.totient_pos.mpr (by positivity),
    Nat.ModEq.pow_totient (hc.mul_right ((show Nat.Coprime 2 3 by decide).pow_right _))⟩

theorem Growth.cutoff {c P F d} (hc : Nat.Coprime 2 c) (st : stable c P)
    (h : Growth c P F d) : Cutoff c P F d := by
  obtain ⟨C,hC⟩ := h
  intro n x l u px ok
  by_contra! large
  let y := runC n x
  let q := (c*3^(d+1)).totient
  obtain ⟨hq,per⟩ := period hc (d+1)
  have hit : 0 < cnt y c P n := by
    apply card_pos.mpr
    exact ⟨x,mem_filter.mpr ⟨mem_Ico.mpr ⟨l,u⟩,px,rfl⟩⟩
  have incl (m : ℕ) : cnt y c P m ≤ arrivals c P F m := by
    apply card_le_card
    intro z hz
    obtain ⟨s,pz,e⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨s,pz⟩,by rw [e]; exact ok⟩
  let a := (d+1).factorial*C*(n+q+1)^d
  have low := amplify (d+1) hq large per st hit a
  exact lower_obstruction ((low.trans (incl _)).trans (hC _)) (le_refl a)

theorem Cutoff.expand {c P F d} (st : stable c P) (h : Cutoff c P F d)
    {q : ℕ} (per : 2^q ≡ 1 [MOD c*3^d]) (s : ℕ) :
    Expansion (d+1) (fun t => arrivals c P F (s+t*q)) := by
  let test := fun y => if y < c*3^(d+1) then F y else false
  have eq : arrivals c P F = arrivals c P test := by
    funext n
    apply congrArg Finset.card
    apply filter_congr
    intro x hx
    obtain ⟨hx,px⟩ := mem_filter.mp hx
    obtain ⟨l,u⟩ := mem_Ico.mp hx
    by_cases a : F (runC n x) = true
    · simp [test,h n x l u px a,a]
    · simp [test,a]
  rw [eq]
  exact bounded_test st per test (by intro y; simp [test]; grind) s

/-- Values through index d control every later value. The bound is uniform
even for families of different tests using the same degree and period. -/
lemma Expansion.envelope {d f} (h : Expansion (d+1) f) {M : ℕ} (early : ∀ i ≤ d, f i ≤ M)
    (t : ℕ) : f t ≤ ((d+1)*M) * (t+1)^d := by
  obtain ⟨a,ha⟩ := h
  have coef (i : ℕ) (hi : i ∈ range (d+1)) : a i ≤ M := by
    apply le_trans _ (early i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    rw [ha]
    simpa only [Nat.choose_self,one_mul] using
      (single_le_sum (f := fun j => i.choose j * a j) (fun k _ => Nat.zero_le _) hi)
  rw [ha]
  calc
    _ ≤ ∑ _ ∈ range (d+1), (t+1)^d * M := by
      refine sum_le_sum fun i hi => Nat.mul_le_mul ?_ (coef i hi)
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ t) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hi))))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id]; ring

private lemma uniform_upper {c P} {d q : ℕ} (hq : 0 < q) (F : ℕ → Bool)
    (e : ∀ s < q, Expansion (d+1) (fun t => arrivals c P F (s+t*q))) (n : ℕ) :
    arrivals c P F n ≤ ((d+1)*(2^((d+1)*q)*c)) * (n+1)^d := by
  have early (i : ℕ) (hi : i ≤ d) :
      arrivals c P F (n % q+i*q) ≤ 2^((d+1)*q)*c := by
    apply le_trans (card_filter_le _ _)
    unfold samples
    apply le_trans (card_filter_le _ _)
    rw [Nat.card_Ico]
    apply le_trans (Nat.sub_le _ _)
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_right q hi
    have := Nat.mod_lt n hq
    omega
  have b := (e (n % q) (Nat.mod_lt n hq)).envelope early (n/q)
  rw [Nat.mod_add_div' n q] at b
  exact b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.div_le_self _ _)) _))

/-- The degree bound, a bound on all observed endpoints and an exact
nonnegative progression law are equivalent for every test and filter. -/
theorem cutoff_iff {c P F d q} (hc : Nat.Coprime 2 c) (st : stable c P)
    (hq : 0 < q) (per : 2^q ≡ 1 [MOD c*3^d]) :
    (Growth c P F d ↔ Cutoff c P F d) ∧
    (Cutoff c P F d ↔ ∀ s < q, Expansion (d+1) (fun t => arrivals c P F (s+t*q))) := by
  have back (e : ∀ s < q, Expansion (d+1) (fun t => arrivals c P F (s+t*q))) :
      Growth c P F d := ⟨_,uniform_upper hq F e⟩
  exact ⟨⟨Growth.cutoff hc st,fun h => back fun s _ => h.expand st per s⟩,
    fun h s _ => h.expand st per s,fun e => (back e).cutoff hc st⟩

end DyadicReturn

theorem Conjectures.Collatz.ReturnFilteredNewton : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
         let R : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
         ∀ (c d q : ℕ) (P : ℕ → Prop) (F : ℕ → Bool), Nat.Coprime 2 c →
           (∀ x z : ℕ, Nat.ModEq c x z → (P x ↔ P z)) →
           0 < q → Nat.ModEq (c * 3^d) (2^q) 1 →
           (let A : ℕ → ℕ := fun n =>
              (((Finset.Ico (2^n * c) (2^(n+1) * c)).filter P).filter
                (fun x => F (R n x) = true)).card
            let B : Prop := ∀ n x : ℕ, 2^n * c ≤ x → x < 2^(n+1) * c →
              P x → F (R n x) = true → R n x < c * 3^(d+1)
            ((∃ C : ℕ, ∀ n : ℕ, A n ≤ C * (n+1)^d) ↔ B) ∧
              (B ↔ (∀ s : ℕ, s < q → ∃ a : ℕ → ℕ, ∀ t : ℕ,
                A (s + t*q) = ∑ i ∈ Finset.range (d+1), Nat.choose t i * a i))))) := by
  intro T R c d q P F hc st hq per
  exact DyadicReturn.cutoff_iff (F := F) (d := d) hc
    (show DyadicReturn.stable c P from fun {x z} h => (st x z h).mp) hq per
