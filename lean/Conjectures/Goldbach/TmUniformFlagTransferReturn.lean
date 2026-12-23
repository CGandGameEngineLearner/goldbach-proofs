import Mathlib

namespace FlagCounter

abbrev Tape := ℕ → Bool
abbrev Tab (k : ℕ) := Fin k → Bool → Option (Bool × Bool × Fin k)
abbrev PState (k : ℕ) := Fin k × ℕ × Tape

def initTape (n : ℕ) (b : Bool) : Tape :=
  fun i => if i = 1 then b else decide (3 ≤ i ∧ i ≤ n)

def finalTape (n : ℕ) (b : Bool) : Tape :=
  fun i => if i = n + 1 then b else decide (3 ≤ i ∧ i ≤ n)

def setBit (a : Tape) (p : ℕ) (w : Bool) : Tape :=
  fun i => if i = p then w else a i

def GoodStep (k : ℕ) (M : Tab k) (n : ℕ) (c d : PState k) : Prop :=
  ∃ w r : Bool, M c.1 (c.2.2 c.2.1) = some (w, r, d.1) ∧
    d.2.1 = (if r then c.2.1 + 1 else c.2.1 - 1) ∧
    d.2.2 = setBit c.2.2 c.2.1 w

def Path (k : ℕ) (M : Tab k) (n : ℕ) (P Q : PState k) (T : ℕ) : Prop :=
  ∃ v : ℕ → PState k, v 0 = P ∧ v T = Q ∧
    ∀ t : ℕ, t < T →
      1 ≤ (v t).2.1 ∧ (v t).2.1 ≤ n + 1 ∧ GoodStep k M n (v t) (v (t + 1))

def S0 : Fin 14 := 0
def S1 : Fin 14 := 1
def S2 : Fin 14 := 2
def S3 : Fin 14 := 3
def S4 : Fin 14 := 4
def S5 : Fin 14 := 5
def S6 : Fin 14 := 6
def S7 : Fin 14 := 7
def S8 : Fin 14 := 8
def S9 : Fin 14 := 9
def S10 : Fin 14 := 10
def S11 : Fin 14 := 11
def S12 : Fin 14 := 12
def S13 : Fin 14 := 13

def M14 (q : Fin 14) (w : Bool) : Option (Bool × Bool × Fin 14) :=
  match q.val, w with
  | 0, true => some (true, false, 1)
  | 0, false => some (false, false, 1)
  | 1, true => some (true, false, 2)
  | 1, false => some (false, true, 6)
  | 2, true => some (true, false, 2)
  | 2, false => some (false, false, 3)
  | 3, true => some (false, true, 4)
  | 3, false => some (false, false, 2)
  | 4, false => some (false, true, 4)
  | 4, true => some (true, true, 5)
  | 5, true => some (true, true, 5)
  | 5, false => some (true, false, 2)
  | 6, true => some (true, true, 7)
  | 6, false => some (false, true, 7)
  | 7, false => some (true, false, 8)
  | 7, true => some (true, false, 8)
  | 8, true => some (true, false, 8)
  | 8, false => some (false, false, 9)
  | 9, true => some (false, false, 8)
  | 9, false => some (false, true, 10)
  | 10, false => some (false, true, 11)
  | 10, true => some (true, true, 11)
  | 11, true => some (true, true, 12)
  | 11, false => some (false, true, 12)
  | 12, true => some (false, false, 13)
  | 12, false => some (false, true, 13)
  | 13, true => some (true, false, 13)
  | 13, false => some (false, false, 13)
  | _, _ => none

end FlagCounter

theorem test_compile : True := trivial

namespace FlagCounter

def Run (k : ℕ) (M : Tab k) (s : Fin k) (n : ℕ) (b : Bool) (T : ℕ) : Prop :=
  ∃ (q : ℕ → Fin k) (h : ℕ → ℕ) (a : ℕ → Tape),
    q 0 = s ∧ h 0 = n ∧ a 0 = initTape n b ∧ h T = 0 ∧
    a T = finalTape n b ∧
    (∀ t : ℕ, t < T →
      1 ≤ h t ∧ h t ≤ n + 1 ∧
      ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t + 1)) ∧
        h (t + 1) = (if r then h t + 1 else h t - 1) ∧
        a (t + 1) = setBit (a t) (h t) w)

lemma path_refl {k : ℕ} {M : Tab k} {n : ℕ} (P : PState k) :
    Path k M n P P 0 := by
  refine ⟨fun _ => P, rfl, rfl, ?_⟩
  intro t ht
  omega

lemma path_single {k : ℕ} {M : Tab k} {n : ℕ} {P Q : PState k}
    (hs : GoodStep k M n P Q) (h1 : 1 ≤ P.2.1) (h2 : P.2.1 ≤ n + 1) :
    Path k M n P Q 1 := by
  rcases hs with ⟨w, r, htr, hh, ha⟩
  refine ⟨fun t => if t = 0 then P else Q, by simp, by simp, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst t
  simp only [if_true]
  exact ⟨h1, h2, w, r, htr, hh, ha⟩

lemma path_trans {k : ℕ} {M : Tab k} {n : ℕ} {P Q R : PState k} {T1 T2 : ℕ}
    (h1 : Path k M n P Q T1) (h2 : Path k M n Q R T2) :
    Path k M n P R (T1 + T2) := by
  rcases h1 with ⟨v1, hv10, hv1T, hv1⟩
  rcases h2 with ⟨v2, hv20, hv2T, hv2⟩
  by_cases hT2 : T2 = 0
  · subst T2
    have hQR : Q = R := by rw [← hv20, hv2T]
    refine ⟨v1, hv10, ?_, ?_⟩
    · rw [Nat.add_zero, hv1T, hQR]
    · intro t ht
      rw [Nat.add_zero] at ht
      exact hv1 t ht
  · have hT2pos : 0 < T2 := by omega
    refine ⟨fun t => if t ≤ T1 then v1 t else v2 (t - T1), ?_, ?_, ?_⟩
    · simp [hv10]
    · have hnot : ¬ (T1 + T2 ≤ T1) := by omega
      simp [hnot, Nat.add_sub_cancel_left, hv2T]
    · intro t ht
      by_cases ht1 : t < T1
      · have hle : t ≤ T1 := by omega
        have hle1 : t + 1 ≤ T1 := by omega
        simp only [if_pos hle, if_pos hle1]
        exact hv1 t ht1
      · by_cases heq : t = T1
        · subst t
          have hle : T1 ≤ T1 := le_rfl
          have hnle : ¬ (T1 + 1 ≤ T1) := by omega
          simp only [if_pos hle, if_neg hnle, Nat.add_sub_cancel_left]
          have hstep := hv2 0 hT2pos
          rw [hv20] at hstep
          rw [hv1T]
          simpa using hstep
        · have hgt : T1 < t := by omega
          have hnle : ¬ (t ≤ T1) := by omega
          have hnle1 : ¬ (t + 1 ≤ T1) := by omega
          simp only [if_neg hnle, if_neg hnle1]
          have hsub : t + 1 - T1 = (t - T1) + 1 := by omega
          rw [hsub]
          have hk : t - T1 < T2 := by omega
          exact hv2 (t - T1) hk

lemma setBit_same {a : Tape} {p : ℕ} {w : Bool} (h : a p = w) :
    setBit a p w = a := by
  funext i
  unfold setBit
  by_cases hi : i = p
  · subst i
    simp [h]
  · simp [hi]

lemma scanLeftTrue {k : ℕ} {M : Tab k} {n : ℕ} (q : Fin k)
    (hrow : M q true = some (true, false, q))
    (a b : ℕ) (hb : 1 ≤ b) (hab : b ≤ a) (ha : a ≤ n + 1)
    (tape : Tape) (htape : ∀ i : ℕ, b < i → i ≤ a → tape i = true) :
    Path k M n (q, a, tape) (q, b, tape) (a - b) := by
  induction a, hab using Nat.le_induction generalizing tape with
  | base =>
    rw [Nat.sub_self]
    exact path_refl (q, b, tape)
  | succ a hba ih =>
    have hlb : 1 ≤ a + 1 := by omega
    have hle : a + 1 ≤ n + 1 := ha
    have htapea : tape (a + 1) = true := htape (a + 1) (by omega) le_rfl
    have hset : setBit tape (a + 1) true = tape := setBit_same htapea
    have hs : GoodStep k M n (q, a + 1, tape) (q, a, tape) := by
      refine ⟨true, false, ?_, ?_, ?_⟩
      · change M q (tape (a + 1)) = some (true, false, q)
        rw [htapea]
        exact hrow
      · change a = (if false then a + 1 + 1 else a + 1 - 1)
        simp
      · change tape = setBit tape (a + 1) true
        exact hset.symm
    have hp1 : Path k M n (q, a + 1, tape) (q, a, tape) 1 :=
      path_single hs hlb hle
    have htail : Path k M n (q, a, tape) (q, b, tape) (a - b) := by
      apply ih (by omega) tape
      intro i hi1 hi2
      apply htape i
      · exact hi1
      · omega
    have := path_trans hp1 htail
    rw [show (a + 1) - b = 1 + (a - b) by omega]
    simpa [Nat.add_comm] using this

lemma scanRightTrue {k : ℕ} {M : Tab k} {n : ℕ} (q : Fin k)
    (hrow : M q true = some (true, true, q))
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n + 1)
    (tape : Tape) (htape : ∀ i : ℕ, a ≤ i → i < b → tape i = true) :
    Path k M n (q, a, tape) (q, b, tape) (b - a) := by
  induction b, hab using Nat.le_induction generalizing tape with
  | base =>
    rw [Nat.sub_self]
    exact path_refl (q, a, tape)
  | succ b hab ih =>
    have htapeb : tape b = true := htape b (by omega) (by omega)
    have hset : setBit tape b true = tape := setBit_same htapeb
    have hs : GoodStep k M n (q, b, tape) (q, b + 1, tape) := by
      refine ⟨true, true, ?_, ?_, ?_⟩
      · change M q (tape b) = some (true, true, q)
        rw [htapeb]
        exact hrow
      · change b + 1 = (if true then b + 1 else b - 1)
        simp
      · change tape = setBit tape b true
        exact hset.symm
    have hp1 : Path k M n (q, b, tape) (q, b + 1, tape) 1 := by
      apply path_single hs
      · dsimp only
        omega
      · dsimp only
        omega
    have hprev : Path k M n (q, a, tape) (q, b, tape) (b - a) := by
      apply ih (by omega) tape
      intro i hi1 hi2
      apply htape i
      · exact hi1
      · omega
    have := path_trans hprev hp1
    rw [show b + 1 - a = (b - a) + 1 by omega]
    exact this

lemma run_of_path {k : ℕ} {M : Tab k} {s : Fin k} {n : ℕ} {b : Bool} {T : ℕ}
    {P Q : PState k}
    (hp : Path k M n P Q T)
    (hPs : P.1 = s) (hPh : P.2.1 = n) (hPa : P.2.2 = initTape n b)
    (hQh : Q.2.1 = 0) (hQa : Q.2.2 = finalTape n b) :
    Run k M s n b T := by
  rcases hp with ⟨v, hv0, hvT, hv⟩
  refine ⟨fun t => (v t).1, fun t => (v t).2.1, fun t => (v t).2.2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (v 0).1 = s
    rw [hv0]
    exact hPs
  · change (v 0).2.1 = n
    rw [hv0]
    exact hPh
  · change (v 0).2.2 = initTape n b
    rw [hv0]
    exact hPa
  · change (v T).2.1 = 0
    have h := congrArg (fun c : PState k => c.2.1) hvT
    rw [h]
    exact hQh
  · change (v T).2.2 = finalTape n b
    have h := congrArg (fun c : PState k => c.2.2) hvT
    rw [h]
    exact hQa
  · intro t ht
    rcases hv t ht with ⟨h1, h2, hstep⟩
    rcases hstep with ⟨w, r, htr, hh, ha⟩
    exact ⟨h1, h2, w, r, htr, hh, ha⟩

lemma keep_step {k : ℕ} {M : Tab k} {n : ℕ} {q q' : Fin k} {p : ℕ} {tape : Tape}
    {w r : Bool}
    (hrow : M q (tape p) = some (w, r, q'))
    (hsame : tape p = w)
    (h1 : 1 ≤ p) (h2 : p ≤ n + 1) :
    GoodStep k M n (q, p, tape) (q', (if r then p + 1 else p - 1), tape) := by
  refine ⟨w, r, hrow, rfl, ?_⟩
  exact (setBit_same hsame).symm

lemma init_false_val (n i : ℕ) :
    initTape n false i = decide (3 ≤ i ∧ i ≤ n) := by
  unfold initTape
  by_cases hi : i = 1
  · subst i
    simp
  · simp [hi]

lemma final_true_val (n i : ℕ) :
    finalTape n true i = if i = n + 1 then true else decide (3 ≤ i ∧ i ≤ n) := by
  unfold finalTape
  by_cases hi : i = n + 1
  · subst i
    simp
  · simp [hi]

lemma final_false_val (n i : ℕ) :
    finalTape n false i = decide (3 ≤ i ∧ i ≤ n) := by
  unfold finalTape
  by_cases hi : i = n + 1
  · subst i
    have hnot : ¬ (3 ≤ n + 1 ∧ n + 1 ≤ n) := by omega
    simp [hnot]
  · simp [hi]

lemma init_true_one (n : ℕ) : initTape n true 1 = true := by
  unfold initTape
  simp

lemma init_true_other (n i : ℕ) (hi : i ≠ 1) :
    initTape n true i = decide (3 ≤ i ∧ i ≤ n) := by
  unfold initTape
  simp [hi]

lemma init_true_n (n : ℕ) (hn : 3 ≤ n) : initTape n true n = true := by
  unfold initTape
  have h1 : n ≠ 1 := by omega
  simp [h1, hn]

lemma init_false_n (n : ℕ) (hn : 3 ≤ n) : initTape n false n = true := by
  rw [init_false_val]
  have : 3 ≤ n ∧ n ≤ n := ⟨hn, le_rfl⟩
  simp [this]

lemma run_n4_false (n : ℕ) (hn : 4 ≤ n) : Run 14 M14 S0 n false n := by
  let tape := initTape n false
  have hval : ∀ i, tape i = decide (3 ≤ i ∧ i ≤ n) := init_false_val n
  have htape_n : tape n = true := init_false_n n (by omega)
  have htape_nm1 : tape (n - 1) = true := by
    rw [hval]
    have : 3 ≤ n - 1 ∧ n - 1 ≤ n := by omega
    simp [this]
  have htape_3 : tape 3 = true := by
    rw [hval]
    have : 3 ≤ 3 ∧ 3 ≤ n := by omega
    simp [this]
  have hrow0 : M14 S0 (tape n) = some (true, false, S1) := by
    rw [htape_n]
    decide
  have hp1 : Path 14 M14 n (S0, n, tape) (S1, n - 1, tape) 1 := by
    apply path_single (Q := (S1, n - 1, tape))
    · exact keep_step hrow0 (by rw [htape_n]) (by omega) (by omega)
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow1 : M14 S1 (tape (n - 1)) = some (true, false, S2) := by
    rw [htape_nm1]
    decide
  have hp2 : Path 14 M14 n (S1, n - 1, tape) (S2, n - 2, tape) 1 := by
    apply path_single (Q := (S2, n - 2, tape))
    · refine ⟨true, false, hrow1, ?_, ?_⟩
      · change n - 2 = (if false then (n - 1) + 1 else (n - 1) - 1)
        simp only [Bool.false_eq_true, if_false]
        omega
      · change tape = setBit tape (n - 1) true
        exact (setBit_same (by rw [htape_nm1])).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hp3 : Path 14 M14 n (S2, n - 2, tape) (S2, 2, tape) (n - 4) := by
    have hscan := scanLeftTrue (M := M14) (n := n) S2 (by decide) (n - 2) 2
      (by omega) (by omega) (by omega) tape (by
        intro i hi1 hi2
        rw [hval]
        have : 3 ≤ i ∧ i ≤ n := by omega
        simp [this])
    convert hscan using 2 <;> omega
  have hrowA2 : M14 S2 (tape 2) = some (false, false, S3) := by
    have h2 : tape 2 = false := by
      rw [hval]
      have : ¬ (3 ≤ 2 ∧ 2 ≤ n) := by omega
      simp [this]
    rw [h2]
    decide
  have hp4 : Path 14 M14 n (S2, 2, tape) (S3, 1, tape) 1 := by
    have h2 : tape 2 = false := by
      rw [hval]
      have : ¬ (3 ≤ 2 ∧ 2 ≤ n) := by omega
      simp [this]
    apply path_single (Q := (S3, 1, tape))
    · refine ⟨false, false, hrowA2, ?_, ?_⟩
      · change 1 = (if false then 2 + 1 else 2 - 1)
        simp
      · change tape = setBit tape 2 false
        exact (setBit_same h2).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrowB1 : M14 S3 (tape 1) = some (false, false, S2) := by
    have h1 : tape 1 = false := by
      rw [hval]
      have : ¬ (3 ≤ 1 ∧ 1 ≤ n) := by omega
      simp
    rw [h1]
    decide
  have hp5 : Path 14 M14 n (S3, 1, tape) (S2, 0, tape) 1 := by
    have h1 : tape 1 = false := by
      rw [hval]
      have : ¬ (3 ≤ 1 ∧ 1 ≤ n) := by omega
      simp
    apply path_single (Q := (S2, 0, tape))
    · refine ⟨false, false, hrowB1, ?_, ?_⟩
      · change 0 = (if false then 1 + 1 else 1 - 1)
        simp
      · change tape = setBit tape 1 false
        exact (setBit_same h1).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hpath := path_trans hp1 (path_trans hp2 (path_trans hp3 (path_trans hp4 hp5)))
  have hT : 1 + (1 + ((n - 4) + (1 + 1))) = n := by omega
  rw [hT] at hpath
  exact run_of_path hpath rfl rfl rfl rfl (by
    funext i
    change tape i = finalTape n false i
    rw [hval i, final_false_val n i])

lemma run_n4_true (n : ℕ) (hn : 4 ≤ n) : Run 14 M14 S0 n true (3 * n) := by
  let ini := initTape n true
  let up1 := setBit ini 1 false
  let up2 := setBit up1 (n + 1) true
  have hini : ini = initTape n true := rfl
  have hup1_1 : up1 1 = false := by
    change setBit ini 1 false 1 = false
    unfold setBit
    simp
  have hup1_other : ∀ i, i ≠ 1 → up1 i = ini i := by
    intro i hi
    change setBit ini 1 false i = ini i
    unfold setBit
    simp [hi]
  have hup2_n1 : up2 (n + 1) = true := by
    change setBit up1 (n + 1) true (n + 1) = true
    unfold setBit
    simp
  have hup2_other : ∀ i, i ≠ n + 1 → up2 i = up1 i := by
    intro i hi
    change setBit up1 (n + 1) true i = up1 i
    unfold setBit
    simp [hi]
  have hup1_2 : up1 2 = false := by
    rw [hup1_other 2 (by omega), hini, init_true_other n 2 (by omega)]
    have : ¬ (3 ≤ 2 ∧ 2 ≤ n) := by omega
    simp [this]
  have hup1_3 : up1 3 = true := by
    rw [hup1_other 3 (by omega), hini, init_true_other n 3 (by omega)]
    have : 3 ≤ 3 ∧ 3 ≤ n := by omega
    simp [this]
  have hup1_n1 : up1 (n + 1) = false := by
    rw [hup1_other (n + 1) (by omega), hini, init_true_other n (n + 1) (by omega)]
    have : ¬ (3 ≤ n + 1 ∧ n + 1 ≤ n) := by omega
    simp [this]
  have hup2_1 : up2 1 = false := by
    rw [hup2_other 1 (by omega), hup1_1]
  have hup2_2 : up2 2 = false := by
    rw [hup2_other 2 (by omega), hup1_2]
  have hrow0 : M14 S0 (ini n) = some (true, false, S1) := by
    rw [hini, init_true_n n (by omega)]
    decide
  have hp1 : Path 14 M14 n (S0, n, ini) (S1, n - 1, ini) 1 := by
    apply path_single (Q := (S1, n - 1, ini))
    · exact keep_step hrow0 (by rw [hini, init_true_n n (by omega)]) (by omega) (by omega)
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow1 : M14 S1 (ini (n - 1)) = some (true, false, S2) := by
    rw [hini, init_true_other n (n - 1) (by omega)]
    have : 3 ≤ n - 1 ∧ n - 1 ≤ n := by omega
    simp [this]
    decide
  have hp2 : Path 14 M14 n (S1, n - 1, ini) (S2, n - 2, ini) 1 := by
    apply path_single (Q := (S2, n - 2, ini))
    · refine ⟨true, false, hrow1, ?_, ?_⟩
      · change n - 2 = (if false then (n - 1) + 1 else (n - 1) - 1)
        simp only [Bool.false_eq_true, if_false]
        omega
      · change ini = setBit ini (n - 1) true
        exact (setBit_same (by
          rw [hini, init_true_other n (n - 1) (by omega)]
          have : 3 ≤ n - 1 ∧ n - 1 ≤ n := by omega
          simp [this])).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hp3 : Path 14 M14 n (S2, n - 2, ini) (S2, 2, ini) (n - 4) := by
    have hscan := scanLeftTrue (M := M14) (n := n) S2 (by decide) (n - 2) 2
      (by omega) (by omega) (by omega) ini (by
        intro i hi1 hi2
        rw [hini, init_true_other n i (by omega)]
        have : 3 ≤ i ∧ i ≤ n := by omega
        simp [this])
    have hlen : n - 2 - 2 = n - 4 := by omega
    rw [hlen] at hscan
    exact hscan
  have hrowA2 : M14 S2 (ini 2) = some (false, false, S3) := by
    have h2 : ini 2 = false := by
      rw [hini, init_true_other n 2 (by omega)]
      have : ¬ (3 ≤ 2 ∧ 2 ≤ n) := by omega
      simp [this]
    rw [h2]
    decide
  have hp4 : Path 14 M14 n (S2, 2, ini) (S3, 1, ini) 1 := by
    have h2 : ini 2 = false := by
      rw [hini, init_true_other n 2 (by omega)]
      have : ¬ (3 ≤ 2 ∧ 2 ≤ n) := by omega
      simp [this]
    apply path_single (Q := (S3, 1, ini))
    · refine ⟨false, false, hrowA2, ?_, ?_⟩
      · change 1 = (if false then 2 + 1 else 2 - 1)
        simp only [Bool.false_eq_true, if_false]
      · change ini = setBit ini 2 false
        exact (setBit_same h2).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrowB1t : M14 S3 (ini 1) = some (false, true, S4) := by
    rw [hini, init_true_one n]
    decide
  have hp5 : Path 14 M14 n (S3, 1, ini) (S4, 2, up1) 1 := by
    apply path_single (Q := (S4, 2, up1))
    · refine ⟨false, true, hrowB1t, ?_, ?_⟩
      · change 2 = (if true then 1 + 1 else 1 - 1)
        simp
      · change up1 = setBit ini 1 false
        rfl
    · dsimp only
      omega
    · dsimp only
      omega
  have hrowC2 : M14 S4 (up1 2) = some (false, true, S4) := by
    rw [hup1_2]
    decide
  have hp6 : Path 14 M14 n (S4, 2, up1) (S4, 3, up1) 1 := by
    apply path_single (Q := (S4, 3, up1))
    · refine ⟨false, true, hrowC2, ?_, ?_⟩
      · change 3 = (if true then 2 + 1 else 2 - 1)
        simp
      · change up1 = setBit up1 2 false
        exact (setBit_same hup1_2).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrowC3 : M14 S4 (up1 3) = some (true, true, S5) := by
    rw [hup1_3]
    decide
  have hp7 : Path 14 M14 n (S4, 3, up1) (S5, 4, up1) 1 := by
    apply path_single (Q := (S5, 4, up1))
    · refine ⟨true, true, hrowC3, ?_, ?_⟩
      · change 4 = (if true then 3 + 1 else 3 - 1)
        simp
      · change up1 = setBit up1 3 true
        exact (setBit_same hup1_3).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hp8 : Path 14 M14 n (S5, 4, up1) (S5, n + 1, up1) (n - 3) := by
    have hscan := scanRightTrue (M := M14) (n := n) S5 (by decide) 4 (n + 1)
      (by omega) (by omega) (by omega) up1 (by
        intro i hi1 hi2
        rw [hup1_other i (by omega), hini, init_true_other n i (by omega)]
        have : 3 ≤ i ∧ i ≤ n := by omega
        simp [this])
    have hlen : n + 1 - 4 = n - 3 := by omega
    rw [hlen] at hscan
    exact hscan
  have hrowDn1 : M14 S5 (up1 (n + 1)) = some (true, false, S2) := by
    rw [hup1_n1]
    decide
  have hp9 : Path 14 M14 n (S5, n + 1, up1) (S2, n, up2) 1 := by
    apply path_single (Q := (S2, n, up2))
    · refine ⟨true, false, hrowDn1, ?_, ?_⟩
      · change n = (if false then (n + 1) + 1 else (n + 1) - 1)
        simp only [Bool.false_eq_true, if_false]
        omega
      · change up2 = setBit up1 (n + 1) true
        rfl
    · dsimp only
      omega
    · dsimp only
      omega
  have hp10 : Path 14 M14 n (S2, n, up2) (S2, 2, up2) (n - 2) := by
    have hscan := scanLeftTrue (M := M14) (n := n) S2 (by decide) n 2
      (by omega) (by omega) (by omega) up2 (by
        intro i hi1 hi2
        rw [hup2_other i (by omega), hup1_other i (by omega), hini,
          init_true_other n i (by omega)]
        have : 3 ≤ i ∧ i ≤ n := by omega
        simp [this])
    exact hscan
  have hrowA2b : M14 S2 (up2 2) = some (false, false, S3) := by
    rw [hup2_2]
    decide
  have hp11 : Path 14 M14 n (S2, 2, up2) (S3, 1, up2) 1 := by
    apply path_single (Q := (S3, 1, up2))
    · refine ⟨false, false, hrowA2b, ?_, ?_⟩
      · change 1 = (if false then 2 + 1 else 2 - 1)
        simp only [Bool.false_eq_true, if_false]
      · change up2 = setBit up2 2 false
        exact (setBit_same hup2_2).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrowB1f : M14 S3 (up2 1) = some (false, false, S2) := by
    rw [hup2_1]
    decide
  have hp12 : Path 14 M14 n (S3, 1, up2) (S2, 0, up2) 1 := by
    apply path_single (Q := (S2, 0, up2))
    · refine ⟨false, false, hrowB1f, ?_, ?_⟩
      · change 0 = (if false then 1 + 1 else 1 - 1)
        simp only [Bool.false_eq_true, if_false]
      · change up2 = setBit up2 1 false
        exact (setBit_same hup2_1).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hpath := path_trans hp1 hp2
  have hpath := path_trans hpath hp3
  have hpath := path_trans hpath hp4
  have hpath := path_trans hpath hp5
  have hpath := path_trans hpath hp6
  have hpath := path_trans hpath hp7
  have hpath := path_trans hpath hp8
  have hpath := path_trans hpath hp9
  have hpath := path_trans hpath hp10
  have hpath := path_trans hpath hp11
  have hpath := path_trans hpath hp12
  have hpath' : Path 14 M14 n (S0, n, ini) (S2, 0, up2) (3 * n) := by
    convert hpath using 1 <;> omega
  exact run_of_path hpath' rfl rfl rfl rfl (by
    funext i
    change up2 i = finalTape n true i
    by_cases hi1 : i = 1
    · subst i
      rw [hup2_1, final_true_val]
      have hne1 : ¬ (1 = n + 1) := by omega
      have hd : decide (3 ≤ 1 ∧ 1 ≤ n) = false := by
        apply decide_eq_false_iff_not.mpr
        omega
      rw [if_neg hne1, hd]
    · by_cases hin : i = n + 1
      · subst i
        rw [hup2_n1, final_true_val, if_pos rfl]
      · rw [hup2_other i hin, hup1_other i hi1, hini, init_true_other n i hi1,
          final_true_val, if_neg hin])

lemma run_n3_true : Run 14 M14 S0 3 true 7 := by
  let ini := initTape 3 true
  let up4 := setBit ini 4 true
  let up15 := setBit up4 1 false
  have hini : ini = initTape 3 true := rfl
  have h1_3 : ini 3 = true := by
    rw [hini, init_true_other 3 3 (by omega)]
    simp
  have h1_2 : ini 2 = false := by
    rw [hini, init_true_other 3 2 (by omega)]
    simp
  have h1_4 : ini 4 = false := by
    rw [hini, init_true_other 3 4 (by omega)]
    simp
  have h1_1 : ini 1 = true := by
    rw [hini]
    exact init_true_one 3
  have hup4 : up4 = setBit ini 4 true := rfl
  have hup4_3 : up4 3 = true := by
    change setBit ini 4 true 3 = true
    unfold setBit
    simp [h1_3]
  have hup4_2 : up4 2 = false := by
    change setBit ini 4 true 2 = false
    unfold setBit
    simp [h1_2]
  have hup4_1 : up4 1 = true := by
    change setBit ini 4 true 1 = true
    unfold setBit
    simp [h1_1]
  have hup15 : up15 = setBit up4 1 false := rfl
  have hrow0 : M14 S0 (ini 3) = some (true, false, S1) := by
    rw [h1_3]
    decide
  have p1 : Path 14 M14 3 (S0, 3, ini) (S1, 2, ini) 1 := by
    apply path_single (Q := (S1, 2, ini))
    · refine ⟨true, false, hrow0, ?_, ?_⟩
      · change 2 = (if false then 3 + 1 else 3 - 1)
        simp only [Bool.false_eq_true, ite_false]
      · change ini = setBit ini 3 true
        exact (setBit_same h1_3).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow1 : M14 S1 (ini 2) = some (false, true, S6) := by
    rw [h1_2]
    decide
  have p2 : Path 14 M14 3 (S1, 2, ini) (S6, 3, ini) 1 := by
    apply path_single (Q := (S6, 3, ini))
    · refine ⟨false, true, hrow1, ?_, ?_⟩
      · change 3 = (if true then 2 + 1 else 2 - 1)
        simp
      · change ini = setBit ini 2 false
        exact (setBit_same h1_2).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow2 : M14 S6 (ini 3) = some (true, true, S7) := by
    rw [h1_3]
    decide
  have p3 : Path 14 M14 3 (S6, 3, ini) (S7, 4, ini) 1 := by
    apply path_single (Q := (S7, 4, ini))
    · refine ⟨true, true, hrow2, ?_, ?_⟩
      · change 4 = (if true then 3 + 1 else 3 - 1)
        simp
      · change ini = setBit ini 3 true
        exact (setBit_same h1_3).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow3 : M14 S7 (ini 4) = some (true, false, S8) := by
    rw [h1_4]
    decide
  have p4 : Path 14 M14 3 (S7, 4, ini) (S8, 3, up4) 1 := by
    apply path_single (Q := (S8, 3, up4))
    · refine ⟨true, false, hrow3, ?_, ?_⟩
      · change 3 = (if false then 4 + 1 else 4 - 1)
        simp only [Bool.false_eq_true, ite_false]
      · change up4 = setBit ini 4 true
        rfl
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow4 : M14 S8 (up4 3) = some (true, false, S8) := by
    rw [hup4_3]
    decide
  have p5 : Path 14 M14 3 (S8, 3, up4) (S8, 2, up4) 1 := by
    apply path_single (Q := (S8, 2, up4))
    · refine ⟨true, false, hrow4, ?_, ?_⟩
      · change 2 = (if false then 3 + 1 else 3 - 1)
        simp only [Bool.false_eq_true, ite_false]
      · change up4 = setBit up4 3 true
        exact (setBit_same hup4_3).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow5 : M14 S8 (up4 2) = some (false, false, S9) := by
    rw [hup4_2]
    decide
  have p6 : Path 14 M14 3 (S8, 2, up4) (S9, 1, up4) 1 := by
    apply path_single (Q := (S9, 1, up4))
    · refine ⟨false, false, hrow5, ?_, ?_⟩
      · change 1 = (if false then 2 + 1 else 2 - 1)
        simp only [Bool.false_eq_true, ite_false]
      · change up4 = setBit up4 2 false
        exact (setBit_same hup4_2).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow6 : M14 S9 (up4 1) = some (false, false, S8) := by
    rw [hup4_1]
    decide
  have p7 : Path 14 M14 3 (S9, 1, up4) (S8, 0, up15) 1 := by
    apply path_single (Q := (S8, 0, up15))
    · refine ⟨false, false, hrow6, ?_, ?_⟩
      · change 0 = (if false then 1 + 1 else 1 - 1)
        simp only [Bool.false_eq_true, ite_false]
      · change up15 = setBit up4 1 false
        rfl
    · dsimp only
      omega
    · dsimp only
      omega
  have hp := path_trans p1 p2
  have hp := path_trans hp p3
  have hp := path_trans hp p4
  have hp := path_trans hp p5
  have hp := path_trans hp p6
  have hp := path_trans hp p7
  have hp' : Path 14 M14 3 (S0, 3, ini) (S8, 0, up15) 7 := by
    convert hp using 1 <;> omega
  exact run_of_path hp' rfl rfl rfl rfl (by
    funext i
    change up15 i = finalTape 3 true i
    by_cases hi1 : i = 1
    · subst i
      change setBit up4 1 false 1 = finalTape 3 true 1
      unfold setBit
      rw [if_pos rfl, final_true_val]
      have hne : ¬ ((1 : ℕ) = 3 + 1) := by omega
      have hd : decide (3 ≤ 1 ∧ 1 ≤ 3) = false := by
        apply decide_eq_false_iff_not.mpr
        omega
      rw [if_neg hne, hd]
    · by_cases hi4 : i = 4
      · subst i
        have hu4 : up15 4 = true := by
          change setBit up4 1 false 4 = true
          unfold setBit
          simp [show (4 : ℕ) ≠ 1 by omega, hup4]
          unfold setBit
          simp [h1_4]
        rw [hu4, final_true_val, if_pos rfl]
      · have hu : up15 i = ini i := by
          change setBit up4 1 false i = ini i
          unfold setBit
          have hne1' : i ≠ 1 := hi1
          rw [if_neg hne1']
          change setBit ini 4 true i = ini i
          unfold setBit
          have hne4' : i ≠ 4 := hi4
          rw [if_neg hne4']
        rw [hu, hini, init_true_other 3 i hi1, final_true_val]
        rw [if_neg (by omega : ¬ (i = 3 + 1))])

lemma run_n3_false : Run 14 M14 S0 3 false 13 := by
  let ini := initTape 3 false
  let up4 := setBit ini 4 true
  let up4f := setBit up4 4 false
  have hini : ini = initTape 3 false := rfl
  have h1_3 : ini 3 = true := by
    rw [hini, init_false_val]
    simp
  have h1_2 : ini 2 = false := by
    rw [hini, init_false_val]
    simp
  have h1_4 : ini 4 = false := by
    rw [hini, init_false_val]
    simp
  have h1_1 : ini 1 = false := by
    rw [hini, init_false_val]
    simp
  have hup4_3 : up4 3 = true := by
    change setBit ini 4 true 3 = true
    unfold setBit
    simp [h1_3]
  have hup4_2 : up4 2 = false := by
    change setBit ini 4 true 2 = false
    unfold setBit
    simp [h1_2]
  have hup4_1 : up4 1 = false := by
    change setBit ini 4 true 1 = false
    unfold setBit
    simp [h1_1]
  have hup4_4 : up4 4 = true := by
    change setBit ini 4 true 4 = true
    unfold setBit
    simp
  have hrow0 : M14 S0 (ini 3) = some (true, false, S1) := by
    rw [h1_3]
    decide
  have p1 : Path 14 M14 3 (S0, 3, ini) (S1, 2, ini) 1 := by
    apply path_single (Q := (S1, 2, ini))
    · refine ⟨true, false, hrow0, ?_, ?_⟩
      · change 2 = (if false then 3 + 1 else 3 - 1)
        simp only [Bool.false_eq_true, ite_false]
      · change ini = setBit ini 3 true
        exact (setBit_same h1_3).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow1 : M14 S1 (ini 2) = some (false, true, S6) := by
    rw [h1_2]
    decide
  have p2 : Path 14 M14 3 (S1, 2, ini) (S6, 3, ini) 1 := by
    apply path_single (Q := (S6, 3, ini))
    · refine ⟨false, true, hrow1, ?_, ?_⟩
      · change 3 = (if true then 2 + 1 else 2 - 1)
        simp
      · change ini = setBit ini 2 false
        exact (setBit_same h1_2).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow2 : M14 S6 (ini 3) = some (true, true, S7) := by
    rw [h1_3]
    decide
  have p3 : Path 14 M14 3 (S6, 3, ini) (S7, 4, ini) 1 := by
    apply path_single (Q := (S7, 4, ini))
    · refine ⟨true, true, hrow2, ?_, ?_⟩
      · change 4 = (if true then 3 + 1 else 3 - 1)
        simp
      · change ini = setBit ini 3 true
        exact (setBit_same h1_3).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow3 : M14 S7 (ini 4) = some (true, false, S8) := by
    rw [h1_4]
    decide
  have p4 : Path 14 M14 3 (S7, 4, ini) (S8, 3, up4) 1 := by
    apply path_single (Q := (S8, 3, up4))
    · refine ⟨true, false, hrow3, ?_, ?_⟩
      · change 3 = (if false then 4 + 1 else 4 - 1)
        simp only [Bool.false_eq_true, ite_false]
      · change up4 = setBit ini 4 true
        rfl
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow4 : M14 S8 (up4 3) = some (true, false, S8) := by
    rw [hup4_3]
    decide
  have p5 : Path 14 M14 3 (S8, 3, up4) (S8, 2, up4) 1 := by
    apply path_single (Q := (S8, 2, up4))
    · refine ⟨true, false, hrow4, ?_, ?_⟩
      · change 2 = (if false then 3 + 1 else 3 - 1)
        simp only [Bool.false_eq_true, ite_false]
      · change up4 = setBit up4 3 true
        exact (setBit_same hup4_3).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow5 : M14 S8 (up4 2) = some (false, false, S9) := by
    rw [hup4_2]
    decide
  have p6 : Path 14 M14 3 (S8, 2, up4) (S9, 1, up4) 1 := by
    apply path_single (Q := (S9, 1, up4))
    · refine ⟨false, false, hrow5, ?_, ?_⟩
      · change 1 = (if false then 2 + 1 else 2 - 1)
        simp only [Bool.false_eq_true, ite_false]
      · change up4 = setBit up4 2 false
        exact (setBit_same hup4_2).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow6 : M14 S9 (up4 1) = some (false, true, S10) := by
    rw [hup4_1]
    decide
  have p7 : Path 14 M14 3 (S9, 1, up4) (S10, 2, up4) 1 := by
    apply path_single (Q := (S10, 2, up4))
    · refine ⟨false, true, hrow6, ?_, ?_⟩
      · change 2 = (if true then 1 + 1 else 1 - 1)
        simp
      · change up4 = setBit up4 1 false
        exact (setBit_same hup4_1).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow7 : M14 S10 (up4 2) = some (false, true, S11) := by
    rw [hup4_2]
    decide
  have p8 : Path 14 M14 3 (S10, 2, up4) (S11, 3, up4) 1 := by
    apply path_single (Q := (S11, 3, up4))
    · refine ⟨false, true, hrow7, ?_, ?_⟩
      · change 3 = (if true then 2 + 1 else 2 - 1)
        simp
      · change up4 = setBit up4 2 false
        exact (setBit_same hup4_2).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow8 : M14 S11 (up4 3) = some (true, true, S12) := by
    rw [hup4_3]
    decide
  have p9 : Path 14 M14 3 (S11, 3, up4) (S12, 4, up4) 1 := by
    apply path_single (Q := (S12, 4, up4))
    · refine ⟨true, true, hrow8, ?_, ?_⟩
      · change 4 = (if true then 3 + 1 else 3 - 1)
        simp
      · change up4 = setBit up4 3 true
        exact (setBit_same hup4_3).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow9 : M14 S12 (up4 4) = some (false, false, S13) := by
    rw [hup4_4]
    decide
  have p10 : Path 14 M14 3 (S12, 4, up4) (S13, 3, up4f) 1 := by
    apply path_single (Q := (S13, 3, up4f))
    · refine ⟨false, false, hrow9, ?_, ?_⟩
      · change 3 = (if false then 4 + 1 else 4 - 1)
        simp only [Bool.false_eq_true, ite_false]
      · change up4f = setBit up4 4 false
        rfl
    · dsimp only
      omega
    · dsimp only
      omega
  have hup4f_3 : up4f 3 = true := by
    change setBit up4 4 false 3 = true
    unfold setBit
    simp [hup4_3]
  have hup4f_2 : up4f 2 = false := by
    change setBit up4 4 false 2 = false
    unfold setBit
    simp [hup4_2]
  have hup4f_1 : up4f 1 = false := by
    change setBit up4 4 false 1 = false
    unfold setBit
    simp [hup4_1]
  have hrow10 : M14 S13 (up4f 3) = some (true, false, S13) := by
    rw [hup4f_3]
    decide
  have p11 : Path 14 M14 3 (S13, 3, up4f) (S13, 2, up4f) 1 := by
    apply path_single (Q := (S13, 2, up4f))
    · refine ⟨true, false, hrow10, ?_, ?_⟩
      · change 2 = (if false then 3 + 1 else 3 - 1)
        simp only [Bool.false_eq_true, ite_false]
      · change up4f = setBit up4f 3 true
        exact (setBit_same hup4f_3).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow11 : M14 S13 (up4f 2) = some (false, false, S13) := by
    rw [hup4f_2]
    decide
  have p12 : Path 14 M14 3 (S13, 2, up4f) (S13, 1, up4f) 1 := by
    apply path_single (Q := (S13, 1, up4f))
    · refine ⟨false, false, hrow11, ?_, ?_⟩
      · change 1 = (if false then 2 + 1 else 2 - 1)
        simp only [Bool.false_eq_true, ite_false]
      · change up4f = setBit up4f 2 false
        exact (setBit_same hup4f_2).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hrow12 : M14 S13 (up4f 1) = some (false, false, S13) := by
    rw [hup4f_1]
    decide
  have p13 : Path 14 M14 3 (S13, 1, up4f) (S13, 0, up4f) 1 := by
    apply path_single (Q := (S13, 0, up4f))
    · refine ⟨false, false, hrow12, ?_, ?_⟩
      · change 0 = (if false then 1 + 1 else 1 - 1)
        simp only [Bool.false_eq_true, ite_false]
      · change up4f = setBit up4f 1 false
        exact (setBit_same hup4f_1).symm
    · dsimp only
      omega
    · dsimp only
      omega
  have hp := path_trans p1 p2
  have hp := path_trans hp p3
  have hp := path_trans hp p4
  have hp := path_trans hp p5
  have hp := path_trans hp p6
  have hp := path_trans hp p7
  have hp := path_trans hp p8
  have hp := path_trans hp p9
  have hp := path_trans hp p10
  have hp := path_trans hp p11
  have hp := path_trans hp p12
  have hp := path_trans hp p13
  have hp' : Path 14 M14 3 (S0, 3, ini) (S13, 0, up4f) 13 := by
    convert hp using 1 <;> omega
  exact run_of_path hp' rfl rfl rfl rfl (by
    funext i
    change up4f i = finalTape 3 false i
    by_cases hi4 : i = 4
    · subst i
      change setBit up4 4 false 4 = finalTape 3 false 4
      unfold setBit
      rw [if_pos rfl, final_false_val]
      simp
    · have hu : up4f i = ini i := by
        change setBit up4 4 false i = ini i
        unfold setBit
        rw [if_neg hi4]
        change setBit ini 4 true i = ini i
        unfold setBit
        rw [if_neg hi4]
      rw [hu, hini, init_false_val, final_false_val])

lemma uniform14 : ∀ n : ℕ, 3 ≤ n → ∀ b : Bool,
    ∃ T : ℕ, Run 14 M14 S0 n b T := by
  intro n hn b
  by_cases hn4 : 4 ≤ n
  · cases b
    · exact ⟨n, run_n4_false n hn4⟩
    · exact ⟨3 * n, run_n4_true n hn4⟩
  · have hn3 : n = 3 := by omega
    subst n
    cases b
    · exact ⟨13, run_n3_false⟩
    · exact ⟨7, run_n3_true⟩

end FlagCounter

def FlagCounterStatement : Prop := by
  exact
    let Tape := ℕ → Bool
    let Tab := fun k : ℕ => Fin k → Bool → Option (Bool × Bool × Fin k)
    let run := fun (k : ℕ) (M : Tab k) (s : Fin k) (n : ℕ) (b : Bool) (T : ℕ) =>
      ∃ (q : ℕ → Fin k) (h : ℕ → ℕ) (a : ℕ → Tape),
        q 0 = s ∧ h 0 = n ∧ a 0 = (fun i => if i = 1 then b else decide (3 ≤ i ∧ i ≤ n)) ∧ h T = 0 ∧
        a T = (fun i => if i = n + 1 then b else decide (3 ≤ i ∧ i ≤ n)) ∧
        (∀ t : ℕ, t < T →
          1 ≤ h t ∧ h t ≤ n + 1 ∧
          ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t+1)) ∧
            h (t+1) = (if r then h t + 1 else h t - 1) ∧
            a (t+1) = (fun i => if i = h t then w else a t i))
    (∃ (M : Tab 4) (s : Fin 4), ∀ n : ℕ, 3 ≤ n → ∀ b : Bool,
      ∃ T : ℕ, T ≤ 3 * n ∧ run 4 M s n b T) ∧
    (∀ (k : ℕ) (M : Tab k) (s : Fin k),
      (∀ n : ℕ, 3 ≤ n → ∀ b : Bool, ∃ T : ℕ, run k M s n b T) →
      4 ≤ k ∧ ∀ n : ℕ, 3 ≤ n → ∀ T : ℕ, run k M s n true T → 3 * n ≤ T)

lemma FlagCounter_not_statement : ¬ FlagCounterStatement := by
  intro h
  have huni : ∀ n : ℕ, 3 ≤ n → ∀ b : Bool,
      ∃ T : ℕ, FlagCounter.Run 14 FlagCounter.M14 FlagCounter.S0 n b T :=
    FlagCounter.uniform14
  have hres := h.2 14 FlagCounter.M14 FlagCounter.S0 huni
  have hlow := hres.2 3 (by omega) 7 FlagCounter.run_n3_true
  omega

theorem Conjectures.Goldbach.TmUniformFlagTransferReturn : ¬ (by
  exact
    let Tape := ℕ → Bool
    let Tab := fun k : ℕ => Fin k → Bool → Option (Bool × Bool × Fin k)
    let run := fun (k : ℕ) (M : Tab k) (s : Fin k) (n : ℕ) (b : Bool) (T : ℕ) =>
      ∃ (q : ℕ → Fin k) (h : ℕ → ℕ) (a : ℕ → Tape),
        q 0 = s ∧ h 0 = n ∧ a 0 = (fun i => if i = 1 then b else decide (3 ≤ i ∧ i ≤ n)) ∧ h T = 0 ∧
        a T = (fun i => if i = n + 1 then b else decide (3 ≤ i ∧ i ≤ n)) ∧
        (∀ t : ℕ, t < T →
          1 ≤ h t ∧ h t ≤ n + 1 ∧
          ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t+1)) ∧
            h (t+1) = (if r then h t + 1 else h t - 1) ∧
            a (t+1) = (fun i => if i = h t then w else a t i))
    (∃ (M : Tab 4) (s : Fin 4), ∀ n : ℕ, 3 ≤ n → ∀ b : Bool,
      ∃ T : ℕ, T ≤ 3 * n ∧ run 4 M s n b T) ∧
    (∀ (k : ℕ) (M : Tab k) (s : Fin k),
      (∀ n : ℕ, 3 ≤ n → ∀ b : Bool, ∃ T : ℕ, run k M s n b T) →
      4 ≤ k ∧ ∀ n : ℕ, 3 ≤ n → ∀ T : ℕ, run k M s n true T → 3 * n ≤ T)) := by
  exact FlagCounter_not_statement
