import Conjectures.Collatz.ReturnBox
import Conjectures.Collatz.ReturnEndpoint
import Conjectures.Collatz.ReturnWord
import Conjectures.Collatz.ReturnBand
import Conjectures.Collatz.ReturnUnits

/- At depth k at most D the counts are positive sums of delayed
binomial coefficients. Inserting the last odd position gives the
Pascal recurrence after one period. Higher layers only need positivity. -/
open Finset

private def rdWave (q k a n : ℕ) :=
  if a ≤ n then Nat.choose ((n-a)/q + k) k else 0

private def rdDelay (a : ℕ) (f : ℕ → ℕ) (n : ℕ) :=
  if a ≤ n then f (n-a) else 0

private inductive RDSpan (q k : ℕ) : (ℕ → ℕ) → Prop
  | zero : RDSpan q k (fun _ => 0)
  | wave (a : ℕ) : RDSpan q k (rdWave q k a)
  | add {f g} : RDSpan q k f → RDSpan q k g → RDSpan q k (fun n => f n + g n)

private lemma rd_delay {f : ℕ → ℕ} {q k : ℕ} (h : RDSpan q k f) (b : ℕ) :
    RDSpan q k (rdDelay b f) := by
  induction h with
  | zero =>
    have e : rdDelay b (fun _ => 0) = fun _ => 0 := by funext n; simp [rdDelay]
    rw [e]
    exact .zero
  | wave a =>
    have eq : rdDelay b (rdWave q k a) = rdWave q k (a+b) := by
      funext n
      unfold rdDelay rdWave
      split_ifs <;> first | rfl | omega | rw [show n-b-a=n-(a+b) by omega]
    rw [eq]
    exact .wave _
  | @add f g _ _ ih jh =>
    have eq : rdDelay b (fun n => f n + g n) = fun n => rdDelay b f n + rdDelay b g n := by
      funext n
      unfold rdDelay
      split <;> simp
    rw [eq]
    exact .add ih jh

private lemma rd_pascal (q k a n : ℕ) (hq : 0 < q) :
    rdWave q (k+1) a n = rdWave q k a n + rdDelay q (rdWave q (k+1) a) n := by
  by_cases h : a+q ≤ n
  · have dv : (n-a)/q = (n-q-a)/q+1 := by
      rw [show n-a = (n-q-a)+q by omega, Nat.add_div_right _ hq]
    simp only [rdDelay, rdWave, ite_eq_left (show a ≤ n by omega), ite_eq_left (show q ≤ n by omega),
      ite_eq_left (show a ≤ n-q by omega), dv]
    rw [show (n-q-a)/q+1+(k+1)=(n-q-a)/q+(k+1)+1 by omega,
      show (n-q-a)/q+1+k=(n-q-a)/q+(k+1) by omega, Nat.choose_succ_succ]
  · have dv := Nat.div_eq_of_lt (show n-a < q by omega)
    by_cases ha : a ≤ n
    · by_cases hn : q ≤ n
      · simp [rdWave,rdDelay,dv,ha,hn,show ¬a ≤ n-q by omega]
      · simp [rdWave,rdDelay,dv,ha,hn]
    · by_cases hn : q ≤ n
      · simp [rdWave,rdDelay,ha,hn,show ¬a ≤ n-q by omega]
      · simp [rdWave,rdDelay,ha,hn]

private lemma rd_lift {q k : ℕ} {f : ℕ → ℕ} (hq : 0 < q) (h : RDSpan q k f) :
    ∃ g, RDSpan q (k+1) g ∧ ∀ n, g n = f n + rdDelay q g n := by
  induction h with
  | zero => exact ⟨_, .zero, fun n => by simp [rdDelay]⟩
  | wave a => exact ⟨_, .wave a, fun n => rd_pascal q k a n hq⟩
  | @add f g _ _ ih jh =>
    obtain ⟨u,hu,eu⟩ := ih
    obtain ⟨v,hv,ev⟩ := jh
    refine ⟨_,.add hu hv,fun n => ?_⟩
    rw [eu n,ev n]
    unfold rdDelay
    split <;> dsimp only <;> omega

private lemma rd_close {q k : ℕ} {f g : ℕ → ℕ} (hq : 0 < q) (h : RDSpan q k f)
    (hg : ∀ n, g n = f n + rdDelay q g n) : RDSpan q (k+1) g := by
  obtain ⟨u,hu,eu⟩ := rd_lift hq h
  have eq : g = u := by
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [hg n,eu n]
      unfold rdDelay
      split
      · rw [ih (n-q) (by omega)]
      · rfl
  rwa [eq]

private def rdVal (s : Finset ℕ) : ℕ :=
  s.sum fun i => 3 ^ (s.filter fun t => i < t).card * 2 ^ i

private lemma rd_val {s : Finset ℕ} {n : ℕ} (hs : s ⊆ range n) :
    rdVal (insert n s) = 3 * rdVal s + 2 ^ n := by
  have hn : n ∉ s := fun h => (lt_irrefl n) (mem_range.mp (hs h))
  have empty : (insert n s).filter (fun t => n < t) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t h
    obtain ⟨ht,lt⟩ := mem_filter.mp h
    rcases mem_insert.mp ht with rfl | ht
    · omega
    · exact lt_asymm lt (mem_range.mp (hs ht))
  unfold rdVal
  rw [sum_insert hn,empty,card_empty,pow_zero,one_mul,add_comm,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have nn : n ∉ s.filter fun t => i < t := fun h => hn (mem_filter.mp h).1
  rw [filter_insert, ite_eq_left (mem_range.mp (hs hi)),card_insert_of_notMem nn,pow_succ]
  ring

private def rdSkip (P : ℕ → ℕ → Prop) (u n v : ℕ) := P (n+u) v
private def rdTake (P : ℕ → ℕ → Prop) (n v : ℕ) := P (n+1) (3*v + 2^n)

open scoped Classical in
private noncomputable def rdC (P : ℕ → ℕ → Prop) (k n : ℕ) : ℕ :=
  (((range n).powersetCard k).filter fun s => P n (rdVal s)).card

private lemma rd_split (P : ℕ → ℕ → Prop) (k n : ℕ) :
    rdC P (k+1) (n+1) = rdC (rdSkip P 1) (k+1) n + rdC (rdTake P) k n := by
  classical
  have nn (s : Finset ℕ) (h : s ⊆ range n) : n ∉ s :=
    fun e => (lt_irrefl _) (mem_range.mp (h e))
  unfold rdC
  rw [range_add_one, powersetCard_succ_insert (notMem_range_self (n := n)), filter_union,
    card_union_of_disjoint]
  · congr 1
    rw [filter_image,card_image_iff.mpr]
    · congr 1
      apply filter_congr
      intro s hs
      rw [rd_val (mem_powersetCard.mp hs).1]
      rfl
    · intro s hs t ht eq
      have ns := nn s (mem_powersetCard.mp (mem_filter.mp hs).1).1
      have nt := nn t (mem_powersetCard.mp (mem_filter.mp ht).1).1
      simpa only [erase_insert ns,erase_insert nt] using congrArg (fun u : Finset ℕ => u.erase n) eq
  · apply disjoint_left.mpr
    intro s hs ht
    have ns := nn s (mem_powersetCard.mp (mem_filter.mp hs).1).1
    obtain ⟨t,_,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
    exact ns (mem_insert_self _ _)

private def rdGood (k : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  (∀ n v e : ℕ, P (n+e) (2^e*v) ↔ P n v) ∧
  (∀ n v w, Nat.ModEq (3^k) v w → (P n v ↔ P n w))

private lemma rd_skip {k : ℕ} {P : ℕ → ℕ → Prop}
    (h : rdGood k P) (u : ℕ) : rdGood k (rdSkip P u) := by
  constructor
  · intro n v q
    unfold rdSkip
    rw [show n+q+u=n+u+q by omega,h.1]
  · exact fun n => h.2 (n+u)

private lemma rd_take {k : ℕ} {P : ℕ → ℕ → Prop}
    (h : rdGood (k+1) P) : rdGood k (rdTake P) := by
  constructor
  · intro n v q
    unfold rdTake
    rw [show n+q+1=n+1+q by omega,show 3*(2^q*v)+2^(n+q)=2^q*(3*v+2^n) by
      rw [pow_add];ring,h.1]
  · intro n v w hw
    apply h.2
    rw [pow_succ']
    exact (hw.mul_left' 3).add_right _

private lemma rd_zero (P : ℕ → ℕ → Prop) (k : ℕ) : rdC P (k+1) 0 = 0 := by
  classical
  simp [rdC,powersetCard_eq_filter]

private lemma rd_adv (P : ℕ → ℕ → Prop) (k u n : ℕ) :
    rdDelay u (rdC (rdSkip P u) (k+1)) n =
    rdDelay (u+1) (rdC (rdSkip P (u+1)) (k+1)) n +
    rdDelay (u+1) (rdC (rdTake (rdSkip P u)) k) n := by
  have eq : rdSkip (rdSkip P u) 1 = rdSkip P (u+1) := by
    funext n v
    unfold rdSkip
    rw [show n+1+u=n+(u+1) by omega]
  unfold rdDelay
  by_cases h : u+1 ≤ n
  · rw [ite_eq_left (by omega : u ≤ n),ite_eq_left h,ite_eq_left h,
      show n-u = n-(u+1)+1 by omega,rd_split,eq]
  · by_cases he : u = n
    · subst u; simp [rd_zero]
    · simp [h,show ¬ u ≤ n by omega]

private lemma rd_span {q : ℕ} (hq : 0 < q) (k : ℕ) (P : ℕ → ℕ → Prop)
    (h : rdGood k P) (hp : Nat.ModEq (3^k) (2^q) 1) : RDSpan q k (rdC P k) := by
  classical
  induction k generalizing P with
  | zero =>
    have hc (n : ℕ) : P n 0 ↔ P 0 0 := by simpa using h.1 0 0 n
    by_cases he : P 0 0
    · have hh : rdC P 0 = rdWave q 0 0 := by
        funext n
        simp [rdC,rdVal,rdWave,filter_singleton,hc,he]
      rw [hh]
      exact .wave _
    · have hh : rdC P 0 = fun _ => 0 := by
        funext n
        simp [rdC,rdVal,hc,he]
      rw [hh]
      exact .zero
  | succ k ih =>
    have perm : rdSkip P q = P := by
      funext n v
      apply propext
      have u : Nat.ModEq (3^(k+1)) (2^q*v) v := by simpa using hp.mul_right v
      exact (h.2 _ _ _ u).symm.trans (h.1 n v q)
    have aux (u : ℕ) : ∃ f, RDSpan q k f ∧
        ∀ n, rdC P (k+1) n = f n + rdDelay u (rdC (rdSkip P u) (k+1)) n := by
      induction u with
      | zero =>
        have he : rdSkip P 0 = P := rfl
        exact ⟨_, .zero, fun n => by simp [rdDelay,he]⟩
      | succ u ii =>
        obtain ⟨f,hf,ef⟩ := ii
        have hnew := ih _ (rd_take (rd_skip h u)) (hp.of_dvd (pow_dvd_pow 3 (Nat.le_succ k)))
        refine ⟨_,.add hf (rd_delay hnew (u+1)),fun n => ?_⟩
        rw [ef n,rd_adv P k u n]
        ac_rfl
    obtain ⟨f,hf,ef⟩ := aux q
    rw [perm] at ef
    exact rd_close hq hf ef

private lemma rd_ineq {q D : ℕ} (hq : 0 < q) (j n : ℕ) (hn : n ≤ j)
    {f : ℕ → ℕ} (hf : RDSpan q D f) :
    (2*(j/q)+D)^D * f n ≤ (j/q+D)^D * f (n+j) := by
  induction hf with
  | zero => simp
  | wave a =>
    by_cases ha : a ≤ n
    · unfold rdWave
      rw [ite_eq_left ha,ite_eq_left (by omega : a ≤ n+j)]
      have hdiv : (n-a)/q + j/q ≤ (n+j-a)/q := by
        rw [Nat.le_div_iff_mul_le hq, add_mul]
        exact (Nat.add_le_add (Nat.div_mul_le_self (n-a) q)
          (Nat.div_mul_le_self j q)).trans (by omega)
      exact (Conjectures.Collatz.ReturnBox _ _ D
        (Nat.div_le_div_right (by omega : n-a ≤ j))).trans
          (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.add_le_add_right hdiv D)))
    · simp [rdWave,ha]
  | add _ _ ih jh =>
    rw [mul_add,mul_add]
    exact Nat.add_le_add ih jh

private lemma rd_compare {D q : ℕ} (hq : 0 < q) (hp : Nat.ModEq (3^D) (2^q) 1)
    (k j : ℕ) (hk : D ≤ k) (P : ℕ → ℕ → Prop) (h : rdGood k P)
    (n : ℕ) (hn : n ≤ j) :
    (2*(j/q)+D)^D * rdC P k n ≤ (j/q+D)^D * rdC P k (n+j) := by
  induction k, hk using Nat.le_induction generalizing P n with
  | base => exact rd_ineq hq j n hn (rd_span hq D P h hp)
  | succ k _ ih =>
    induction n generalizing P with
    | zero => rw [rd_zero,mul_zero];exact Nat.zero_le _
    | succ n ii =>
      rw [show n+1+j=n+j+1 by omega,rd_split,rd_split P k (n+j),mul_add,mul_add]
      exact Nat.add_le_add (ii _ (rd_skip h 1) (by omega)) (ih _ (rd_take h) n (by omega))

private lemma rd_normal (k y : ℕ) :
    rdGood k (fun n v => Nat.ModEq (3^k) (2^n*y) v) := by
  constructor
  · intro n v e
    dsimp only
    rw [show 2^(n+e)*y = 2^e*(2^n*y) by rw [pow_add];ring]
    have co : Nat.Coprime (3^k) (2^e) := Nat.Coprime.pow k e (by decide)
    exact ⟨fun he => Nat.ModEq.cancel_left_of_coprime co he,fun he => he.mul_left _⟩
  · intro n v w h
    exact ⟨fun he => he.trans h,fun he => he.trans h.symm⟩

theorem Conjectures.Collatz.ReturnDouble : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let N : ℕ → ℕ → ℕ := fun n y : ℕ => ((I n).filter (fun x : ℕ => (Tn n x : ℕ) = y)).card; let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ j D k y : ℕ, 0 < D → D ≤ k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let m := j / (q D); (2 * m + D) ^ D * N j y ≤ (m + D) ^ D * N (2 * j) y)) := by
  classical
  intro T U I N q j D k y hD hk hy lo _ m
  let P (n v : ℕ) := Nat.ModEq (3^k) (2^n*y) v
  have hq : 0 < q D := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hp : Nat.ModEq (3^D) (2^(q D)) 1 := by
    obtain ⟨a,_,ha⟩ := Conjectures.Collatz.ReturnUnits D 1 hD (by decide)
    apply (ha (q D)).mpr
    have eq := (ha 0).mp (by simp [Nat.ModEq])
    change q D % q D = a
    rw [Nat.mod_self]
    simpa only [Nat.zero_mod] using eq
  have kc : 0 < k := by omega
  let W (n x : ℕ) := (range n).filter fun i => U i x % 2 = 1
  have cnt (n : ℕ) : N n y = rdC P k n := by
    have word (s : Finset ℕ) (hs : s ⊆ range n) :
        ∃! x, x ∈ I n ∧ W n x = s := Conjectures.Collatz.ReturnWord n s hs
    have endpt (s : Finset ℕ) (hs : s ⊆ range n) (c : s.card = k) :
        (∃ x, x ∈ I n ∧ W n x = s ∧ U n x = y) ↔ P n (rdVal s) :=
      Conjectures.Collatz.ReturnEndpoint n k y s hs c kc hy lo
    have size (x : ℕ) (hx : x ∈ I n) (e : U n x = y) : (W n x).card = k := by
      have band : ((W n x).card = 0 ∧ U n x = 1) ∨
          (0 < (W n x).card ∧ 3^(W n x).card < U n x ∧
           U n x < 2*3^(W n x).card ∧ U n x % 3 ≠ 0) :=
        Conjectures.Collatz.ReturnBand n x hx
      rcases band with ⟨_,h⟩ | ⟨_,h1,h2,_⟩
      · omega
      rcases lt_trichotomy (W n x).card k with hlt | heq | hgt
      · have w := Nat.pow_le_pow_right (by decide : 0 < 3)
          (show (W n x).card + 1 ≤ k from hlt)
        rw [pow_succ] at w
        omega
      · exact heq
      · have w := Nat.pow_le_pow_right (by decide : 0 < 3)
          (show k+1 ≤ (W n x).card from hgt)
        rw [pow_succ] at w
        omega
    unfold N rdC
    apply card_bij (fun x _ => W n x)
    · intro x hx
      obtain ⟨hi,e⟩ := mem_filter.mp hx
      have hs : W n x ⊆ range n := filter_subset _ _
      have hc := size x hi e
      simp only [mem_filter,mem_powersetCard]
      exact ⟨⟨hs,hc⟩,(endpt _ hs hc).mp ⟨x,hi,rfl,e⟩⟩
    · intro x hx z hz eq
      have hs : W n z ⊆ range n := filter_subset _ _
      exact (word _ hs).unique ⟨(mem_filter.mp hx).1,eq⟩ ⟨(mem_filter.mp hz).1,rfl⟩
    · intro s hs
      simp only [mem_filter,mem_powersetCard] at hs
      obtain ⟨⟨sub,sz⟩,hit⟩ := hs
      obtain ⟨x,hi,eq,e⟩ := (endpt _ sub sz).mpr hit
      exact ⟨x,mem_filter.mpr ⟨hi,e⟩,eq⟩
  rw [cnt,cnt,two_mul j]
  exact rd_compare hq hp k j hk P (rd_normal k y) j le_rfl
