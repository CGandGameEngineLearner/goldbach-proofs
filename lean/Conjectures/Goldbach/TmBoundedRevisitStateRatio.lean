import Mathlib

namespace Revisit

abbrev Tape := ℕ → Bool

abbrev Tab (k : ℕ) := Fin k → Bool → Option (Bool × Bool × Fin k)

def TmRun (k : ℕ) (M : Tab k) (s : Fin k) (b n : ℕ) (x y : Tape) : Prop :=
  ∃ (T : ℕ) (q : ℕ → Fin k) (h : ℕ → ℕ) (a : ℕ → Tape),
    T ≤ n + 2 * b ∧ q 0 = s ∧ h 0 = n ∧ a 0 = x ∧ h T = 0 ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ n → a T i = y i) ∧
    (∀ t : ℕ, t < T →
      1 ≤ h t ∧ h t ≤ n ∧
      ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t+1)) ∧
        h (t+1) = (if r then h t + 1 else h t - 1) ∧
        a (t+1) = (fun i => if i = h t then w else a t i))

abbrev TmFn := ℕ → Tape → Tape

def TmDoes (F : TmFn) (b k : ℕ) (M : Tab k) (s : Fin k) : Prop :=
  ∀ (n : ℕ) (x : Tape), 0 < n → TmRun k M s b n x (F n x)

def TmSize (F : TmFn) (b k : ℕ) : Prop :=
  ∃ (M : Tab k) (s : Fin k), TmDoes F b k M s

def TmBest (F : TmFn) (b k : ℕ) : Prop :=
  TmSize F b k ∧ ∀ j : ℕ, TmSize F b j → k ≤ j

lemma TmBest_exists (F : TmFn) (b : ℕ) (h : ∃ k : ℕ, TmSize F b k) :
    ∃ k : ℕ, TmBest F b k := by
  classical
  let P : ℕ → Prop := fun k => TmSize F b k
  have hP : ∃ k, P k := h
  refine ⟨Nat.find hP, ?_⟩
  constructor
  · exact Nat.find_spec hP
  · intro j hj
    exact Nat.find_min' hP hj

def qVal (q : ℕ) : ℕ := if q = 0 then 1 else q

inductive State (L : ℕ) : Type
  | scan : Fin (2 * L) → Fin (L + 1) → State L
  | right : Fin (2 * L + 1) → Fin (L + 1) → State L
  | ret : Fin (2 * L + 1) → Fin (L + 1) → Bool → State L
  | fin : State L
  deriving DecidableEq, Fintype

def State.equivSum (L : ℕ) :
    State L ≃
      ((Fin (2 * L) × Fin (L + 1)) ⊕
        ((Fin (2 * L + 1) × Fin (L + 1)) ⊕
          ((Fin (2 * L + 1) × Fin (L + 1) × Bool) ⊕ Unit))) :=
  { toFun := fun s => match s with
      | State.scan d q => Sum.inl (d, q)
      | State.right d q => Sum.inr (Sum.inl (d, q))
      | State.ret d q v => Sum.inr (Sum.inr (Sum.inl (d, q, v)))
      | State.fin => Sum.inr (Sum.inr (Sum.inr ()))
    invFun := fun z => match z with
      | Sum.inl (d, q) => State.scan d q
      | Sum.inr (Sum.inl (d, q)) => State.right d q
      | Sum.inr (Sum.inr (Sum.inl (d, q, v))) => State.ret d q v
      | Sum.inr (Sum.inr (Sum.inr ())) => State.fin
    left_inv := by intro s; cases s <;> rfl
    right_inv := by
      intro z
      rcases z with ⟨d, q⟩ | ⟨⟨d, q⟩ | ⟨⟨d, q, v⟩ | ⟨⟩⟩⟩ <;> rfl }

lemma card_State (L : ℕ) : Fintype.card (State L) =
    (2 * L) * (L + 1) + (2 * L + 1) * (L + 1) * 3 + 1 := by
  rw [Fintype.card_congr (State.equivSum L)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit]
  ring

lemma qVal_pos (q : ℕ) : 1 ≤ qVal q := by
  unfold qVal
  split_ifs <;> omega

lemma qVal_le {L q : ℕ} (hL : 1 ≤ L) (hq : q ≤ L) : qVal q ≤ L := by
  unfold qVal
  split_ifs with h
  · subst h
    omega
  · omega

def stepState (L : ℕ) (hL : 1 ≤ L) (s : State L) (bit : Bool) :
    Bool × Bool × State L :=
  match s with
  | State.scan d q =>
      let dd := d.val
      let qq := q.val
      let q' : Fin (L + 1) :=
        if hcond : L ≤ dd ∧ bit then
          ⟨2 * L - dd, by
            have hd := d.isLt
            have h1 : L ≤ dd := hcond.1
            omega⟩
        else q
      if hnext : dd + 1 < 2 * L then
        (bit, false, State.scan ⟨dd + 1, hnext⟩ q')
      else
        (bit, false, State.right ⟨dd + 1, by
          have hd := d.isLt
          omega⟩ q')
  | State.right d q =>
      let dd := d.val
      let th := L - qVal q.val
      if hgt : th < dd then
        (bit, true, State.right ⟨dd - 1, by
          have hd := d.isLt
          omega⟩ q)
      else if heq : dd = th then
        (bit, false, State.ret ⟨dd + 1, by
          have hd := d.isLt
          have hq := q.isLt
          have hqv : qVal q.val ≤ L := qVal_le hL (by omega)
          omega⟩ q bit)
      else
        (bit, false, State.fin)
  | State.ret d q v =>
      let dd := d.val
      if hlt : dd < 2 * L then
        (bit, false, State.ret ⟨dd + 1, by
          have hd := d.isLt
          omega⟩ q v)
      else
        (v, false, State.fin)
  | State.fin => (bit, false, State.fin)

def startState (L : ℕ) (hL : 1 ≤ L) : State L :=
  State.scan ⟨0, by omega⟩ ⟨0, by omega⟩

noncomputable def stateEquiv (L : ℕ) : State L ≃ Fin (Fintype.card (State L)) :=
  Fintype.equivFin (State L)

noncomputable def machOf (L : ℕ) (hL : 1 ≤ L) :
    Tab (Fintype.card (State L)) :=
  fun q bit =>
    let s := (stateEquiv L).symm q
    let z := stepState L hL s bit
    some (z.1, z.2.1, stateEquiv L z.2.2)

lemma machOf_apply (L : ℕ) (hL : 1 ≤ L) (s : State L) (bit : Bool) :
    machOf L hL (stateEquiv L s) bit =
      some ((stepState L hL s bit).1, (stepState L hL s bit).2.1,
        stateEquiv L (stepState L hL s bit).2.2) := by
  unfold machOf
  simp

def scanF (L n : ℕ) (x : Tape) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if L ≤ t ∧ x (n - t) then 2 * L - t else scanF L n x t

lemma scanF_le_base (L n : ℕ) (x : Tape) :
    ∀ t, t ≤ 2 * L → scanF L n x t ≤ L := by
  intro t
  induction t with
  | zero => intro _; simp [scanF]
  | succ t ih =>
      intro ht
      simp only [scanF]
      by_cases hc : L ≤ t ∧ x (n - t)
      · rw [if_pos hc]
        omega
      · rw [if_neg hc]
        exact ih (by omega)

lemma scanF_le (L n : ℕ) (x : Tape) {t : ℕ} (ht : t ≤ 2 * L) :
    scanF L n x t ≤ L := scanF_le_base L n x t ht

def qStar (L n : ℕ) (x : Tape) : ℕ := qVal (scanF L n x (2 * L))

lemma qStar_bounds {L n : ℕ} (hL : 1 ≤ L) (x : Tape) :
    1 ≤ qStar L n x ∧ qStar L n x ≤ L := by
  unfold qStar
  have hle := scanF_le L n x (t := 2 * L) (le_refl _)
  constructor
  · exact qVal_pos _
  · exact qVal_le hL (by omega)

def FOf (L : ℕ) : TmFn :=
  fun n x =>
    if 2 * L + 1 ≤ n then
      let q := qStar L n x
      fun i => if i = n - 2 * L then x (n - L + q) else x i
    else x

def Rof (L n : ℕ) (x : Tape) : ℕ := L + qStar L n x

def updTape (L n : ℕ) (x : Tape) (v : Bool) : Tape :=
  fun i => if i = n - 2 * L then v else x i

def tcOf (L n : ℕ) (x : Tape) : ℕ := 2 * L + 2 * Rof L n x

def TAt (L n : ℕ) (x : Tape) : ℕ :=
  if 2 * L + 1 ≤ n then n + 2 * Rof L n x else n

def stAt (L : ℕ) (hL : 1 ≤ L) (n : ℕ) (x : Tape) (t : ℕ) : State L :=
  if h0 : t < 2 * L then
    State.scan ⟨t, h0⟩
      ⟨scanF L n x t, by have := scanF_le L n x (t := t) (by omega); omega⟩
  else if h1 : t = 2 * L then
    State.right ⟨2 * L, by omega⟩
      ⟨scanF L n x (2 * L), by
        have := scanF_le L n x (t := 2 * L) (le_refl _); omega⟩
  else if h2 : t ≤ 2 * L + Rof L n x then
    State.right ⟨4 * L - t, by
      have hq := qStar_bounds (L := L) (n := n) hL x
      unfold Rof at *
      omega⟩
      ⟨scanF L n x (2 * L), by
        have := scanF_le L n x (t := 2 * L) (le_refl _); omega⟩
  else if h3 : t ≤ 2 * L + 2 * Rof L n x then
    State.ret ⟨L - qStar L n x + (t - (2 * L + Rof L n x)), by
      have hq := qStar_bounds (L := L) (n := n) hL x
      unfold Rof at *
      omega⟩
      ⟨scanF L n x (2 * L), by
        have := scanF_le L n x (t := 2 * L) (le_refl _); omega⟩
      (x (n - L + qStar L n x))
  else State.fin

def hAt (L n : ℕ) (x : Tape) (t : ℕ) : ℕ :=
  if t ≤ 2 * L then n - t
  else if t ≤ 2 * L + Rof L n x then n + t - 4 * L
  else n + 2 * Rof L n x - t

def aAt (L n : ℕ) (x : Tape) (t : ℕ) : Tape :=
  if 2 * L + 1 ≤ n then
    if tcOf L n x < t then updTape L n x (x (n - L + qStar L n x)) else x
  else x

lemma Rof_bounds {L n : ℕ} (hL : 1 ≤ L) (x : Tape) :
    L + 1 ≤ Rof L n x ∧ Rof L n x ≤ 2 * L := by
  unfold Rof
  have hq := qStar_bounds (L := L) (n := n) hL x
  omega

lemma TAt_le (L n : ℕ) (hL : 1 ≤ L) (x : Tape) :
    TAt L n x ≤ n + 2 * (2 * L) := by
  unfold TAt
  by_cases h : 2 * L + 1 ≤ n
  · rw [if_pos h]
    have hR := Rof_bounds (L := L) (n := n) hL x
    omega
  · rw [if_neg h]
    omega

lemma tcOf_pos (L n : ℕ) (hL : 1 ≤ L) (x : Tape) : 0 < tcOf L n x := by
  unfold tcOf
  have hR := Rof_bounds (L := L) (n := n) hL x
  omega

lemma hAt_zero (L n : ℕ) (x : Tape) : hAt L n x 0 = n := by
  unfold hAt
  simp

lemma hAt_TAt {L n : ℕ} (hL : 1 ≤ L) (hn : 0 < n) (x : Tape) :
    hAt L n x (TAt L n x) = 0 := by
  unfold hAt TAt
  have hR := Rof_bounds (L := L) (n := n) hL x
  by_cases hNT : 2 * L + 1 ≤ n
  · rw [if_pos hNT]
    have hnot1 : ¬ (n + 2 * Rof L n x ≤ 2 * L) := by omega
    have hnot2 : ¬ (n + 2 * Rof L n x ≤ 2 * L + Rof L n x) := by omega
    rw [if_neg hnot1, if_neg hnot2]
    omega
  · rw [if_neg hNT]
    have hle : n ≤ 2 * L := by omega
    rw [if_pos hle]
    omega

lemma aAt_zero (L n : ℕ) (hL : 1 ≤ L) (x : Tape) : aAt L n x 0 = x := by
  unfold aAt
  have hc := tcOf_pos L n hL x
  by_cases h : 2 * L + 1 ≤ n
  · rw [if_pos h]
    have hnot : ¬ tcOf L n x < 0 := by omega
    rw [if_neg hnot]
  · rw [if_neg h]

lemma aAt_final (L n : ℕ) (hL : 1 ≤ L) (x : Tape) :
    ∀ i, 1 ≤ i → i ≤ n → aAt L n x (TAt L n x) i = FOf L n x i := by
  intro i hi1 hin
  have hR := Rof_bounds (L := L) (n := n) hL x
  by_cases h : 2 * L + 1 ≤ n
  · have hT : TAt L n x = n + 2 * Rof L n x := by simp [TAt, h]
    have hgt : tcOf L n x < n + 2 * Rof L n x := by unfold tcOf; omega
    have hF : FOf L n x i =
        if i = n - 2 * L then x (n - L + qStar L n x) else x i := by
      simp [FOf, h]
    rw [hF, hT]
    unfold aAt
    rw [if_pos h, if_pos hgt]
    unfold updTape
    by_cases he : i = n - 2 * L <;> simp [he]
  · have hT : TAt L n x = n := by simp [TAt, h]
    have hF : FOf L n x i = x i := by simp [FOf, h]
    rw [hF, hT]
    unfold aAt
    rw [if_neg h]

lemma scan_step (L n : ℕ) (hL : 1 ≤ L) (x : Tape) {t : ℕ} (ht : t < 2 * L) :
    stepState L hL (stAt L hL n x t) (x (n - t)) =
      (x (n - t), false, stAt L hL n x (t + 1)) := by
  have hst : stAt L hL n x t =
      State.scan ⟨t, ht⟩ ⟨scanF L n x t, by
        have := scanF_le L n x (t := t) (by omega); omega⟩ := by
    simp [stAt, ht]
  rw [hst]
  by_cases hnext : t + 1 < 2 * L
  · have hst1 : stAt L hL n x (t + 1) =
        State.scan ⟨t + 1, hnext⟩ ⟨scanF L n x (t + 1), by
          have := scanF_le L n x (t := t + 1) (by omega); omega⟩ := by
      simp [stAt, hnext]
    rw [hst1]
    simp only [stepState]
    rw [dif_pos hnext]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply congrArg (State.scan ⟨t + 1, hnext⟩)
    apply Fin.ext
    simp only [scanF]
    split_ifs <;> rfl
  · have ht1 : t + 1 = 2 * L := by omega
    have hst1 : stAt L hL n x (t + 1) =
        State.right ⟨2 * L, by omega⟩ ⟨scanF L n x (2 * L), by
          have := scanF_le L n x (t := 2 * L) (le_refl _); omega⟩ := by
      simp [stAt, ht1]
    rw [hst1]
    simp only [stepState]
    rw [dif_neg hnext]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only
    rw [State.right.injEq]
    constructor
    · apply Fin.ext; omega
    · apply Fin.ext
      have hscan2 : scanF L n x (2 * L) = scanF L n x (t + 1) := by rw [ht1]
      simp only [Fin.val_mk]
      by_cases hc : L ≤ t ∧ x (n - t) = true
      · rw [dif_pos hc, hscan2]
        rw [show scanF L n x (t + 1) =
            (if L ≤ t ∧ x (n - t) = true then 2 * L - t else scanF L n x t) by rfl]
        rw [if_pos hc]
      · rw [dif_neg hc, hscan2]
        rw [show scanF L n x (t + 1) =
            (if L ≤ t ∧ x (n - t) = true then 2 * L - t else scanF L n x t) by rfl]
        rw [if_neg hc]

lemma stepState_right_gt (L : ℕ) (hL : 1 ≤ L) {d : Fin (2 * L + 1)}
    {q : Fin (L + 1)} {bit : Bool} (hgt : L - qVal q.val < d.val) :
    stepState L hL (State.right d q) bit =
      (bit, true, State.right ⟨d.val - 1, by have := d.isLt; omega⟩ q) := by
  simp only [stepState]
  rw [dif_pos hgt]

lemma stepState_right_eq (L : ℕ) (hL : 1 ≤ L) {d : Fin (2 * L + 1)}
    {q : Fin (L + 1)} {bit : Bool} (heq : d.val = L - qVal q.val) :
    stepState L hL (State.right d q) bit =
      (bit, false, State.ret ⟨d.val + 1, by
        have hd := d.isLt
        have hq := q.isLt
        have hqv := qVal_le hL (by omega)
        omega⟩ q bit) := by
  have hnot : ¬ (L - qVal q.val < d.val) := by omega
  simp only [stepState]
  rw [dif_neg hnot, dif_pos heq]

lemma stepState_ret_lt (L : ℕ) (hL : 1 ≤ L) {d : Fin (2 * L + 1)}
    {q : Fin (L + 1)} {v bit : Bool} (hlt : d.val < 2 * L) :
    stepState L hL (State.ret d q v) bit =
      (bit, false, State.ret ⟨d.val + 1, by
        have hd := d.isLt; omega⟩ q v) := by
  simp only [stepState]
  rw [dif_pos hlt]

lemma stepState_ret_ge (L : ℕ) (hL : 1 ≤ L) {d : Fin (2 * L + 1)}
    {q : Fin (L + 1)} {v bit : Bool} (hge : ¬ d.val < 2 * L) :
    stepState L hL (State.ret d q v) bit = (v, false, State.fin) := by
  simp only [stepState]
  rw [dif_neg hge]

lemma stepState_fin (L : ℕ) (hL : 1 ≤ L) (bit : Bool) :
    stepState L hL State.fin bit = (bit, false, State.fin) := by
  rfl

lemma aAt_eq_x_of_le_tc {L n : ℕ} (hL : 1 ≤ L) (x : Tape) {t : ℕ}
    (ht : t ≤ tcOf L n x) : aAt L n x t = x := by
  unfold aAt
  by_cases h : 2 * L + 1 ≤ n
  · rw [if_pos h]
    have hnot : ¬ tcOf L n x < t := by omega
    rw [if_neg hnot]
  · rw [if_neg h]

lemma stAt_right_form (L n : ℕ) (hL : 1 ≤ L) (x : Tape) {t : ℕ}
    (hge : 2 * L ≤ t) (hle : t ≤ 2 * L + Rof L n x) :
    stAt L hL n x t =
      State.right ⟨4 * L - t, by
        have hR := Rof_bounds (L := L) (n := n) hL x; omega⟩
      ⟨scanF L n x (2 * L), by
        have := scanF_le L n x (t := 2 * L) (le_refl _); omega⟩ := by
  unfold stAt
  rw [dif_neg (by omega : ¬ t < 2 * L)]
  by_cases heq : t = 2 * L
  · subst t
    rw [dif_pos rfl]
    apply congrArg (fun d : Fin (2 * L + 1) =>
      State.right d ⟨scanF L n x (2 * L), by
        have := scanF_le L n x (t := 2 * L) (le_refl _); omega⟩)
    apply Fin.ext
    dsimp only
    omega
  · rw [dif_neg heq, dif_pos hle]

lemma stAt_ret_form (L n : ℕ) (hL : 1 ≤ L) (x : Tape) {t : ℕ}
    (hgt : 2 * L + Rof L n x < t) (hle : t ≤ 2 * L + 2 * Rof L n x) :
    stAt L hL n x t =
      State.ret ⟨L - qStar L n x + (t - (2 * L + Rof L n x)), by
        have hq := qStar_bounds (L := L) (n := n) hL x
        unfold Rof at *
        omega⟩
      ⟨scanF L n x (2 * L), by
        have := scanF_le L n x (t := 2 * L) (le_refl _); omega⟩
      (x (n - L + qStar L n x)) := by
  unfold stAt
  have hnot_lt : ¬ t < 2 * L := by
    have hR := Rof_bounds (L := L) (n := n) hL x
    omega
  have hnot_eq : ¬ t = 2 * L := by
    have hR := Rof_bounds (L := L) (n := n) hL x
    omega
  have hnot_le : ¬ t ≤ 2 * L + Rof L n x := by omega
  rw [dif_neg hnot_lt, dif_neg hnot_eq, dif_neg hnot_le, dif_pos hle]

lemma stAt_fin_form (L n : ℕ) (hL : 1 ≤ L) (x : Tape) {t : ℕ}
    (hgt : 2 * L + 2 * Rof L n x < t) :
    stAt L hL n x t = State.fin := by
  unfold stAt
  have hnot_lt : ¬ t < 2 * L := by
    have hR := Rof_bounds (L := L) (n := n) hL x; omega
  have hnot_eq : ¬ t = 2 * L := by
    have hR := Rof_bounds (L := L) (n := n) hL x; omega
  have hnot_le : ¬ t ≤ 2 * L + Rof L n x := by omega
  have hnot_le2 : ¬ t ≤ 2 * L + 2 * Rof L n x := by omega
  rw [dif_neg hnot_lt, dif_neg hnot_eq, dif_neg hnot_le, dif_neg hnot_le2]

lemma hAt_right {L n : ℕ} (hL : 1 ≤ L) (x : Tape) {t : ℕ}
    (hge : 2 * L ≤ t) (hle : t ≤ 2 * L + Rof L n x) :
    hAt L n x t = n - (4 * L - t) := by
  unfold hAt
  have hR := Rof_bounds (L := L) (n := n) hL x
  by_cases hcase : t ≤ 2 * L
  · rw [if_pos hcase]
    have ht : t = 2 * L := by omega
    omega
  · rw [if_neg hcase, if_pos hle]
    omega

lemma right_step (L n : ℕ) (hL : 1 ≤ L) (x : Tape) {t : ℕ}
    (hge : 2 * L ≤ t) (hlt : t < 2 * L + Rof L n x)
    (htT : t < TAt L n x) :
    stepState L hL (stAt L hL n x t) (aAt L n x t (hAt L n x t)) =
      (aAt L n x t (hAt L n x t), true, stAt L hL n x (t + 1)) := by
  have hN : 2 * L + 1 ≤ n := by
    unfold TAt at htT
    by_contra h
    rw [if_neg h] at htT
    omega
  have hR := Rof_bounds (L := L) (n := n) hL x
  have hleR : t ≤ 2 * L + Rof L n x := by omega
  have hst := stAt_right_form L n hL x hge hleR
  have hst1 := stAt_right_form L n hL x (t := t + 1)
    (by omega) (by omega)
  have ha : aAt L n x t = x :=
    aAt_eq_x_of_le_tc hL x (by unfold tcOf; omega)
  have hh := hAt_right hL x hge hleR
  have hbit : aAt L n x t (hAt L n x t) = x (n - (4 * L - t)) := by
    rw [ha, hh]
  rw [hst, hbit]
  have hgt : L - qVal (⟨scanF L n x (2 * L), by
        have := scanF_le L n x (t := 2 * L) (le_refl _); omega⟩ : Fin (L + 1)).val <
      (⟨4 * L - t, by
        have hR := Rof_bounds (L := L) (n := n) hL x; omega⟩ : Fin (2 * L + 1)).val := by
    simp only [Fin.val_mk]
    have hq := qStar_bounds (L := L) (n := n) hL x
    have hlt' : t < 3 * L + qStar L n x := by
      unfold Rof at hlt; omega
    change L - qStar L n x < 4 * L - t
    omega
  rw [stepState_right_gt L hL hgt]
  rw [hst1]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  rw [State.right.injEq]
  constructor
  · apply Fin.ext; dsimp only; omega
  · apply Fin.ext; rfl

lemma target_step (L n : ℕ) (hL : 1 ≤ L) (hN : 2 * L + 1 ≤ n) (x : Tape) :
    stepState L hL (stAt L hL n x (2 * L + Rof L n x))
      (aAt L n x (2 * L + Rof L n x) (hAt L n x (2 * L + Rof L n x))) =
    (aAt L n x (2 * L + Rof L n x) (hAt L n x (2 * L + Rof L n x)),
      false, stAt L hL n x (2 * L + Rof L n x + 1)) := by
  have hR := Rof_bounds (L := L) (n := n) hL x
  have hq := qStar_bounds (L := L) (n := n) hL x
  set t0 := 2 * L + Rof L n x with ht0
  have hst := stAt_right_form L n hL x (t := t0) (by omega) (by omega)
  have hst1 := stAt_ret_form L n hL x (t := t0 + 1) (by omega) (by omega)
  have ha : aAt L n x t0 = x :=
    aAt_eq_x_of_le_tc hL x (by unfold tcOf; omega)
  have hh := hAt_right (L := L) (n := n) hL x (t := t0) (by omega) (by omega)
  have hbit : aAt L n x t0 (hAt L n x t0) = x (n - L + qStar L n x) := by
    rw [ha]
    have : hAt L n x t0 = n - L + qStar L n x := by
      rw [hh]
      unfold Rof at *
      omega
    rw [this]
  have heq : (⟨4 * L - t0, by
        have hR := Rof_bounds (L := L) (n := n) hL x; omega⟩ : Fin (2 * L + 1)).val =
      L - qVal (⟨scanF L n x (2 * L), by
        have := scanF_le L n x (t := 2 * L) (le_refl _); omega⟩ : Fin (L + 1)).val := by
    simp only [Fin.val_mk]
    have hRof : Rof L n x = L + qStar L n x := rfl
    have ht0' : t0 = 3 * L + qStar L n x := by rw [ht0, hRof]; omega
    change 4 * L - t0 = L - qStar L n x
    omega
  rw [hst, hbit, stepState_right_eq L hL heq]
  rw [hst1]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  rw [State.ret.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply Fin.ext; dsimp only; unfold Rof at *; omega
  · apply Fin.ext; rfl
  · rfl

lemma ret_step_lt (L n : ℕ) (hL : 1 ≤ L) (x : Tape) {t : ℕ}
    (hgt : 2 * L + Rof L n x < t) (hlt : t < 2 * L + 2 * Rof L n x) :
    stepState L hL (stAt L hL n x t) (aAt L n x t (hAt L n x t)) =
      (aAt L n x t (hAt L n x t), false, stAt L hL n x (t + 1)) := by
  have hR := Rof_bounds (L := L) (n := n) hL x
  have hq := qStar_bounds (L := L) (n := n) hL x
  have hle : t ≤ 2 * L + 2 * Rof L n x := by omega
  have hst := stAt_ret_form L n hL x hgt hle
  have hst1 := stAt_ret_form L n hL x (t := t + 1) (by omega) (by omega)
  have ha : aAt L n x t = x :=
    aAt_eq_x_of_le_tc hL x (by unfold tcOf; omega)
  have hh : hAt L n x t = n - (L - qStar L n x + (t - (2 * L + Rof L n x))) := by
    unfold hAt
    have hnot1 : ¬ t ≤ 2 * L := by omega
    have hnot2 : ¬ t ≤ 2 * L + Rof L n x := by omega
    rw [if_neg hnot1, if_neg hnot2]
    unfold Rof at *
    omega
  have hbit : aAt L n x t (hAt L n x t) =
      x (n - (L - qStar L n x + (t - (2 * L + Rof L n x)))) := by
    rw [ha, hh]
  rw [hst, hbit]
  have hdlt : (⟨L - qStar L n x + (t - (2 * L + Rof L n x)), by
        have hq := qStar_bounds (L := L) (n := n) hL x
        unfold Rof at *
        omega⟩ : Fin (2 * L + 1)).val < 2 * L := by
    simp only [Fin.val_mk]
    unfold Rof at *
    omega
  rw [stepState_ret_lt L hL hdlt]
  rw [hst1]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  rw [State.ret.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply Fin.ext; dsimp only; omega
  · apply Fin.ext; rfl
  · rfl

lemma ret_step_tc (L n : ℕ) (hL : 1 ≤ L) (x : Tape) :
    stepState L hL (stAt L hL n x (2 * L + 2 * Rof L n x))
      (aAt L n x (2 * L + 2 * Rof L n x)
        (hAt L n x (2 * L + 2 * Rof L n x))) =
    (x (n - L + qStar L n x), false,
      stAt L hL n x (2 * L + 2 * Rof L n x + 1)) := by
  have hR := Rof_bounds (L := L) (n := n) hL x
  have hq := qStar_bounds (L := L) (n := n) hL x
  set tc := 2 * L + 2 * Rof L n x with htc
  have hst := stAt_ret_form L n hL x (t := tc) (by omega) (by omega)
  have hst1 := stAt_fin_form L n hL x (t := tc + 1) (by omega)
  have hge : ¬ (⟨L - qStar L n x + (tc - (2 * L + Rof L n x)), by
        have hq := qStar_bounds (L := L) (n := n) hL x
        unfold Rof at *
        omega⟩ : Fin (2 * L + 1)).val < 2 * L := by
    simp only [Fin.val_mk]
    unfold Rof at *
    omega
  rw [hst, stepState_ret_ge L hL hge, hst1]

lemma fin_step (L n : ℕ) (hL : 1 ≤ L) (x : Tape) {t : ℕ}
    (hgt : 2 * L + 2 * Rof L n x < t) :
    stepState L hL (stAt L hL n x t) (aAt L n x t (hAt L n x t)) =
      (aAt L n x t (hAt L n x t), false, stAt L hL n x (t + 1)) := by
  have hst := stAt_fin_form L n hL x (t := t) hgt
  have hst1 := stAt_fin_form L n hL x (t := t + 1) (by omega)
  rw [hst, stepState_fin, hst1]

lemma tape_update_self (a : Tape) (p : ℕ) :
    (fun i => if i = p then a p else a i) = a := by
  funext i
  by_cases h : i = p <;> simp [h]

lemma hAt_bounds (L n : ℕ) (hL : 1 ≤ L) (hn : 0 < n) (x : Tape) {t : ℕ}
    (ht : t < TAt L n x) :
    1 ≤ hAt L n x t ∧ hAt L n x t ≤ n := by
  unfold hAt TAt at *
  by_cases hN : 2 * L + 1 ≤ n
  · rw [if_pos hN] at ht
    have hR := Rof_bounds (L := L) (n := n) hL x
    by_cases h1 : t ≤ 2 * L
    · rw [if_pos h1]
      omega
    · by_cases h2 : t ≤ 2 * L + Rof L n x
      · rw [if_neg h1, if_pos h2]
        omega
      · rw [if_neg h1, if_neg h2]
        omega
  · rw [if_neg hN] at ht
    have h1 : t ≤ 2 * L := by omega
    rw [if_pos h1]
    omega

lemma hAt_scan_succ (L n : ℕ) (hL : 1 ≤ L) (x : Tape) {t : ℕ}
    (ht : t < 2 * L) (htn : t < n) :
    hAt L n x (t + 1) = hAt L n x t - 1 := by
  unfold hAt
  rw [if_pos (by omega : t ≤ 2 * L), if_pos (by omega : t + 1 ≤ 2 * L)]
  omega

lemma hAt_right_succ (L n : ℕ) (hL : 1 ≤ L) (hN : 2 * L + 1 ≤ n)
    (x : Tape) {t : ℕ}
    (hge : 2 * L ≤ t) (hlt : t < 2 * L + Rof L n x) :
    hAt L n x (t + 1) = hAt L n x t + 1 := by
  have hR := Rof_bounds (L := L) (n := n) hL x
  have h1 := hAt_right (L := L) (n := n) hL x (t := t) hge (by omega)
  have h2 := hAt_right (L := L) (n := n) hL x (t := t + 1) (by omega) (by omega)
  rw [h1, h2]
  omega

lemma hAt_after_target_succ (L n : ℕ) (hL : 1 ≤ L) (hN : 2 * L + 1 ≤ n)
    (x : Tape) {t : ℕ} (ht0 : 2 * L + Rof L n x ≤ t) (htT : t < TAt L n x) :
    hAt L n x (t + 1) = hAt L n x t - 1 := by
  have hR := Rof_bounds (L := L) (n := n) hL x
  have hTAt : TAt L n x = n + 2 * Rof L n x := by
    unfold TAt; rw [if_pos hN]
  have ht : t < n + 2 * Rof L n x := by rw [hTAt] at htT; exact htT
  by_cases heq : t = 2 * L + Rof L n x
  · subst t
    have hh := hAt_right (L := L) (n := n) hL x
      (t := 2 * L + Rof L n x) (by omega) (by omega)
    rw [hh]
    unfold hAt
    have hnot1 : ¬ 2 * L + Rof L n x + 1 ≤ 2 * L := by omega
    have hnot2 : ¬ 2 * L + Rof L n x + 1 ≤ 2 * L + Rof L n x := by omega
    rw [if_neg hnot1, if_neg hnot2]
    omega
  · have hgt : 2 * L + Rof L n x < t := by omega
    unfold hAt
    have hnot1 : ¬ t ≤ 2 * L := by omega
    have hnot2 : ¬ t ≤ 2 * L + Rof L n x := by omega
    rw [if_neg hnot1, if_neg hnot2]
    have hnot1' : ¬ t + 1 ≤ 2 * L := by omega
    have hnot2' : ¬ t + 1 ≤ 2 * L + Rof L n x := by omega
    rw [if_neg hnot1', if_neg hnot2']
    omega

lemma stAt_step (L n : ℕ) (hL : 1 ≤ L) (hn : 0 < n) (x : Tape) {t : ℕ}
    (ht : t < TAt L n x) :
    (stepState L hL (stAt L hL n x t) (aAt L n x t (hAt L n x t))).2.2 =
        stAt L hL n x (t + 1) ∧
      hAt L n x (t + 1) =
        (if (stepState L hL (stAt L hL n x t) (aAt L n x t (hAt L n x t))).2.1
         then hAt L n x t + 1 else hAt L n x t - 1) ∧
      aAt L n x (t + 1) =
        (fun i => if i = hAt L n x t then
          (stepState L hL (stAt L hL n x t) (aAt L n x t (hAt L n x t))).1
          else aAt L n x t i) := by
  have htT : t < TAt L n x := ht
  by_cases hN : 2 * L + 1 ≤ n
  · have hTAt : TAt L n x = n + 2 * Rof L n x := by
      unfold TAt; rw [if_pos hN]
    have ht' : t < n + 2 * Rof L n x := by rw [hTAt] at htT; exact htT
    have hR := Rof_bounds (L := L) (n := n) hL x
    by_cases h1 : t < 2 * L
    · have hz := scan_step L n hL x h1
      have ha : aAt L n x t = x :=
        aAt_eq_x_of_le_tc hL x (by unfold tcOf; omega)
      have hh : hAt L n x t = n - t := by
        unfold hAt; rw [if_pos (by omega : t ≤ 2 * L)]
      have hbit : aAt L n x t (hAt L n x t) = x (n - t) := by rw [ha, hh]
      rw [hbit, hz]
      refine ⟨rfl, ?_, ?_⟩
      · simpa using hAt_scan_succ (L := L) (n := n) hL x h1 (by omega)
      · have ha1 : aAt L n x (t + 1) = x :=
          aAt_eq_x_of_le_tc hL x (by unfold tcOf; omega)
        rw [ha1, ha, hh]
        funext i
        by_cases hi : i = n - t <;> simp [hi]
    · have hge : 2 * L ≤ t := by omega
      by_cases h2 : t < 2 * L + Rof L n x
      · have hz := right_step L n hL x hge h2 htT
        have ha : aAt L n x t = x :=
          aAt_eq_x_of_le_tc hL x (by unfold tcOf; omega)
        have hh := hAt_right (L := L) (n := n) hL x (t := t) hge (by omega)
        rw [hz]
        refine ⟨rfl, ?_, ?_⟩
        · simpa using hAt_right_succ (L := L) (n := n) hL hN x hge h2
        · have ha1 : aAt L n x (t + 1) = x :=
            aAt_eq_x_of_le_tc hL x (by unfold tcOf; omega)
          rw [ha1, ha, hh]
          funext i
          by_cases hi : i = n - (4 * L - t) <;> simp [hi]
      · by_cases h3 : t = 2 * L + Rof L n x
        · subst t
          have hz := target_step L n hL hN x
          have ha : aAt L n x (2 * L + Rof L n x) = x :=
            aAt_eq_x_of_le_tc hL x (by unfold tcOf; omega)
          have hh := hAt_right (L := L) (n := n) hL x
            (t := 2 * L + Rof L n x) (by omega) (by omega)
          have hhe : hAt L n x (2 * L + Rof L n x) = n - L + qStar L n x := by
            rw [hh]; unfold Rof at *; omega
          rw [hz]
          refine ⟨rfl, ?_, ?_⟩
          · simpa using hAt_after_target_succ (L := L) (n := n) hL hN x
              (t := 2 * L + Rof L n x) (by omega) htT
          · have ha1 : aAt L n x (2 * L + Rof L n x + 1) = x :=
              aAt_eq_x_of_le_tc hL x (by unfold tcOf; omega)
            rw [ha1, ha, hhe]
            funext i
            by_cases hi : i = n - L + qStar L n x <;> simp [hi]
        · have ht0lt : 2 * L + Rof L n x < t := by omega
          by_cases h4 : t < 2 * L + 2 * Rof L n x
          · have hz := ret_step_lt L n hL x ht0lt h4
            have ha : aAt L n x t = x :=
              aAt_eq_x_of_le_tc hL x (by unfold tcOf; omega)
            have hh : hAt L n x t =
                n - (L - qStar L n x + (t - (2 * L + Rof L n x))) := by
              unfold hAt
              have hn1 : ¬ t ≤ 2 * L := by omega
              have hn2 : ¬ t ≤ 2 * L + Rof L n x := by omega
              rw [if_neg hn1, if_neg hn2]
              unfold Rof at *
              omega
            rw [hz]
            refine ⟨rfl, ?_, ?_⟩
            · simpa using hAt_after_target_succ (L := L) (n := n) hL hN x
                (t := t) (by omega) htT
            · have ha1 : aAt L n x (t + 1) = x :=
                aAt_eq_x_of_le_tc hL x (by unfold tcOf; omega)
              rw [ha1, ha, hh]
              funext i
              by_cases hi : i = n - (L - qStar L n x + (t - (2 * L + Rof L n x))) <;>
                simp [hi]
          · by_cases h5 : t = 2 * L + 2 * Rof L n x
            · subst t
              have hz := ret_step_tc L n hL x
              have hha : hAt L n x (2 * L + 2 * Rof L n x) = n - 2 * L := by
                unfold hAt
                have hn1 : ¬ 2 * L + 2 * Rof L n x ≤ 2 * L := by omega
                have hn2 : ¬ 2 * L + 2 * Rof L n x ≤ 2 * L + Rof L n x := by omega
                rw [if_neg hn1, if_neg hn2]
                omega
              have ha_tc : aAt L n x (2 * L + 2 * Rof L n x) = x :=
                aAt_eq_x_of_le_tc hL x (le_refl _)
              have ha1 : aAt L n x (2 * L + 2 * Rof L n x + 1) =
                  updTape L n x (x (n - L + qStar L n x)) := by
                unfold aAt
                rw [if_pos hN,
                  if_pos (by unfold tcOf; omega :
                    tcOf L n x < 2 * L + 2 * Rof L n x + 1)]
              rw [hz]
              refine ⟨rfl, ?_, ?_⟩
              · simpa using hAt_after_target_succ (L := L) (n := n) hL hN x
                  (t := 2 * L + 2 * Rof L n x) (by omega) htT
              · rw [ha1, ha_tc, hha]
                rfl
            · have htgt : 2 * L + 2 * Rof L n x < t := by omega
              have hz := fin_step L n hL x htgt
              have ha_t : aAt L n x t =
                  updTape L n x (x (n - L + qStar L n x)) := by
                unfold aAt
                rw [if_pos hN,
                  if_pos (by unfold tcOf; omega : tcOf L n x < t)]
              have ha1 : aAt L n x (t + 1) =
                  updTape L n x (x (n - L + qStar L n x)) := by
                unfold aAt
                rw [if_pos hN,
                  if_pos (by unfold tcOf; omega : tcOf L n x < t + 1)]
              rw [hz]
              refine ⟨rfl, ?_, ?_⟩
              · simpa using hAt_after_target_succ (L := L) (n := n) hL hN x
                  (t := t) (by omega) htT
              · rw [ha1, ha_t]
                exact (tape_update_self
                  (updTape L n x (x (n - L + qStar L n x)))
                  (hAt L n x t)).symm
  · have hTAt : TAt L n x = n := by
      unfold TAt; rw [if_neg hN]
    have ht' : t < n := by rw [hTAt] at htT; exact htT
    have h1 : t < 2 * L := by omega
    have hz := scan_step L n hL x h1
    have ha : aAt L n x t = x := by
      unfold aAt; rw [if_neg hN]
    have hh : hAt L n x t = n - t := by
      unfold hAt; rw [if_pos (by omega : t ≤ 2 * L)]
    have hbit : aAt L n x t (hAt L n x t) = x (n - t) := by rw [ha, hh]
    rw [hbit, hz]
    refine ⟨rfl, ?_, ?_⟩
    · simpa using hAt_scan_succ (L := L) (n := n) hL x h1 (by omega)
    · have ha1 : aAt L n x (t + 1) = x := by
        unfold aAt; rw [if_neg hN]
      rw [ha1, ha, hh]
      funext i
      by_cases hi : i = n - t <;> simp [hi]

lemma FOf_does (L : ℕ) (hL : 1 ≤ L) :
    TmDoes (FOf L) (2 * L) (Fintype.card (State L))
      (machOf L hL) (stateEquiv L (startState L hL)) := by
  intro n x hn
  unfold TmRun
  refine ⟨TAt L n x, fun t => stateEquiv L (stAt L hL n x t),
    hAt L n x, aAt L n x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact TAt_le L n hL x
  · show stateEquiv L (stAt L hL n x 0) = stateEquiv L (startState L hL)
    congr 1
    unfold stAt startState
    rw [dif_pos (by omega : 0 < 2 * L)]
    rfl
  · exact hAt_zero L n x
  · exact aAt_zero L n hL x
  · exact hAt_TAt hL hn x
  · exact aAt_final L n hL x
  · intro t ht
    have hb := hAt_bounds L n hL hn x ht
    refine ⟨hb.1, hb.2, ?_⟩
    set z := stepState L hL (stAt L hL n x t) (aAt L n x t (hAt L n x t)) with hz_def
    have hs := stAt_step L n hL hn x ht
    rw [← hz_def] at hs
    refine ⟨z.1, z.2.1, ?_, ?_, ?_⟩
    · have hm := machOf_apply L hL (stAt L hL n x t) (aAt L n x t (hAt L n x t))
      rw [← hz_def] at hm
      rw [hs.1] at hm
      exact hm
    · exact hs.2.1
    · exact hs.2.2

lemma FOf_size (L : ℕ) (hL : 1 ≤ L) :
    TmSize (FOf L) (2 * L) (Fintype.card (State L)) :=
  ⟨machOf L hL, stateEquiv L (startState L hL), FOf_does L hL⟩

lemma b0_shape {k : ℕ} {M : Tab k} {s : Fin k} {N : ℕ} {x y : Tape}
    (h : TmRun k M s 0 N x y) :
    ∃ (q : ℕ → Fin k) (hh : ℕ → ℕ) (a : ℕ → Tape),
      q 0 = s ∧ hh 0 = N ∧ hh N = 0 ∧
      (∀ t ≤ N, hh t = N - t) ∧
      a 0 = x ∧
      (∀ i, 1 ≤ i → i ≤ N → a N i = y i) ∧
      (∀ t < N, ∃ w r : Bool,
        M (q t) (x (N - t)) = some (w, r, q (t + 1)) ∧ r = false ∧
        a (t + 1) = (fun i => if i = N - t then w else a t i)) ∧
      (∀ t ≤ N, ∀ i, (∀ s' < t, hh s' ≠ i) → a t i = x i) := by
  rcases h with ⟨T, q, hh, a, hTle, hq0, hh0, ha0, hhT, hdil, hstep⟩
  have hTleN : T ≤ N := by omega
  have step_down : ∀ t, t < T → hh t ≤ hh (t + 1) + 1 := by
    intro t ht
    rcases (hstep t ht).2.2 with ⟨w, r, hm, hn, ha⟩
    have h1 := (hstep t ht).1
    cases r <;> simp [hn] <;> omega
  have lower : ∀ t ≤ T, N - t ≤ hh t := by
    intro t ht
    induction t with
    | zero => simp [hh0]
    | succ t ih =>
        have htT : t < T := by omega
        have iht := ih (by omega)
        have hs := step_down t htT
        omega
  have hT_eq : T = N := by
    have := lower T le_rfl
    rw [hhT] at this
    omega
  subst T
  have upper_from : ∀ t s, t ≤ s → s ≤ N → hh t ≤ hh s + (s - t) := by
    intro t s hts hsT
    induction s, hts using Nat.le_induction with
    | base => simp
    | succ s hts ih =>
        have ihv := ih (by omega)
        have hs : hh s ≤ hh (s + 1) + 1 := step_down s (by omega)
        omega
  have hshape : ∀ t ≤ N, hh t = N - t := by
    intro t ht
    have hup := upper_from t N ht le_rfl
    have hlow := lower t ht
    rw [hhT, zero_add] at hup
    omega
  have unvis : ∀ t ≤ N, ∀ i, (∀ s' < t, hh s' ≠ i) → a t i = x i := by
    intro t ht i hi
    induction t with
    | zero => exact congrFun ha0 i
    | succ t ih =>
        have htN : t < N := by omega
        have hprev := ih (by omega) (fun s' hs' => hi s' (by omega))
        rcases (hstep t htN).2.2 with ⟨w, r, hm, hn, ha⟩
        have hne : i ≠ hh t := by intro e; exact hi t (by omega) e.symm
        rw [ha]
        simp [hne, hprev]
  refine ⟨q, hh, a, hq0, hh0, hhT, hshape, ha0, hdil, ?_, ?_⟩
  · intro t ht
    rcases (hstep t ht).2.2 with ⟨w, r, hm, hn, ha⟩
    have hs_t := hshape t (le_of_lt ht)
    have hs_t1 := hshape (t + 1) (by omega)
    have hrf : r = false := by
      cases r
      · rfl
      · exfalso; simp at hn; omega
    have hhh := hshape t (le_of_lt ht)
    have hun : a t (hh t) = x (hh t) :=
      unvis t (le_of_lt ht) (hh t) (by
        intro s' hs' e
        have hst := hshape s' (by omega)
        have hstt := hshape t (le_of_lt ht)
        omega)
    have hcell : a t (hh t) = x (N - t) := by rw [hun, hhh]
    have hm' : M (q t) (x (N - t)) = some (w, r, q (t + 1)) := by
      rw [← hcell]; exact hm
    have ha' : a (t + 1) = (fun i => if i = N - t then w else a t i) := by
      rw [← hhh]; exact ha
    exact ⟨w, r, hm', hrf, ha'⟩
  · intro t ht i hi
    exact unvis t ht i hi

lemma b0_prefix_eq {k : ℕ} {M : Tab k} {s : Fin k} {N L : ℕ}
    {x x' : Tape} {q q' : ℕ → Fin k}
    (hq : q 0 = s) (hq' : q' 0 = s)
    (hs : ∀ t < N, ∃ w r : Bool, M (q t) (x (N - t)) = some (w, r, q (t + 1)))
    (hs' : ∀ t < N, ∃ w r : Bool, M (q' t) (x' (N - t)) = some (w, r, q' (t + 1)))
    (hNval : N = 2 * L + 1)
    (hx : ∀ i, L + 2 ≤ i → i ≤ N → x i = x' i) :
    q L = q' L := by
  have main : ∀ t, t ≤ L → q t = q' t := by
    intro t ht
    induction t with
    | zero => rw [hq, hq']
    | succ t ih =>
        have iht := ih (by omega)
        have htN : t < N := by omega
        rcases hs t htN with ⟨w, r, hm⟩
        rcases hs' t htN with ⟨w', r', hm'⟩
        have hbit : x (N - t) = x' (N - t) := hx (N - t) (by omega) (by omega)
        rw [iht, hbit] at hm
        rw [hm] at hm'
        injection hm' with hEq
        have hpair := (Prod.mk.inj hEq).2
        exact (Prod.mk.inj hpair).2
  exact main L le_rfl

lemma b0_tail_eq {k : ℕ} {M : Tab k} {N L : ℕ}
    {x x' y y' : Tape} {q q' : ℕ → Fin k} {a a' : ℕ → Tape}
    (hs : ∀ t < N, ∃ w r : Bool,
        M (q t) (x (N - t)) = some (w, r, q (t + 1)) ∧ r = false ∧
        a (t + 1) = (fun i => if i = N - t then w else a t i))
    (hs' : ∀ t < N, ∃ w r : Bool,
        M (q' t) (x' (N - t)) = some (w, r, q' (t + 1)) ∧ r = false ∧
        a' (t + 1) = (fun i => if i = N - t then w else a' t i))
    (hNval : N = 2 * L + 1)
    (hqL : q L = q' L)
    (hxlow : ∀ i, i ≤ L + 1 → x i = x' i)
    (hout : 1 ≤ N → a N 1 = y 1)
    (hout' : 1 ≤ N → a' N 1 = y' 1) :
    y 1 = y' 1 := by
  have hNpos : 1 ≤ N := by omega
  have main : ∀ t, L ≤ t → t ≤ N → q t = q' t := by
    intro t hLt htN
    induction t, hLt using Nat.le_induction with
    | base => exact hqL
    | succ t hLt ih =>
        have iht := ih (by omega)
        have htNlt : t < N := by omega
        rcases hs t htNlt with ⟨w, r, hm, hrf, ha⟩
        rcases hs' t htNlt with ⟨w', r', hm', hrf', ha'⟩
        have hbit : x (N - t) = x' (N - t) := hxlow (N - t) (by omega)
        rw [iht, hbit] at hm
        rw [hm] at hm'
        injection hm' with hEq
        have hpair := (Prod.mk.inj hEq).2
        exact (Prod.mk.inj hpair).2
  have hqNm1 : q (N - 1) = q' (N - 1) := main (N - 1) (by omega) (by omega)
  have hsN := hs (N - 1) (by omega)
  have hsN' := hs' (N - 1) (by omega)
  rcases hsN with ⟨w, r, hm, hrf, ha⟩
  rcases hsN' with ⟨w', r', hm', hrf', ha'⟩
  have hNsub : N - (N - 1) = 1 := by omega
  have hx1 : x (N - (N - 1)) = x' (N - (N - 1)) := by
    rw [hNsub]; exact hxlow 1 (by omega)
  rw [hqNm1, hx1] at hm
  rw [hm] at hm'
  injection hm' with hEq
  have hw : w = w' := (Prod.mk.inj hEq).1
  have hN1 : (N - 1) + 1 = N := by omega
  have haN : a N 1 = w := by
    rw [← hN1, ha]
    simp [hNsub]
  have haN' : a' N 1 = w' := by
    rw [← hN1, ha']
    simp [hNsub]
  rw [← hout hNpos, ← hout' hNpos, haN, haN', hw]

lemma scanF_single {L n : ℕ} {x : Tape} {q : ℕ}
    (hq1 : 1 ≤ q) (hqL : q ≤ L)
    (hcond : ∀ t, L ≤ t → t < 2 * L →
      (x (n - t) = true ↔ t = 2 * L - q)) :
    scanF L n x (2 * L) = q := by
  have main : ∀ t, t ≤ 2 * L → scanF L n x t =
      (if t ≤ 2 * L - q then 0 else q) := by
    intro t ht
    induction t with
    | zero =>
        simp only [scanF]
        have hle : 0 ≤ 2 * L - q := by omega
        rw [if_pos hle]
    | succ t ih =>
        have iht := ih (by omega)
        have htL : t < 2 * L := by omega
        have hrec : scanF L n x (t + 1) =
            (if L ≤ t ∧ x (n - t) = true then 2 * L - t else scanF L n x t) := rfl
        rw [hrec, iht]
        change (if L ≤ t ∧ x (n - t) = true then 2 * L - t else
          (if t ≤ 2 * L - q then 0 else q)) =
          (if t + 1 ≤ 2 * L - q then 0 else q)
        by_cases hb : L ≤ t ∧ x (n - t) = true
        · rw [if_pos hb]
          have htT : t = 2 * L - q := (hcond t hb.1 htL).mp hb.2
          rw [if_neg (by omega : ¬ t + 1 ≤ 2 * L - q)]
          omega
        · rw [if_neg hb]
          by_cases hle : t ≤ 2 * L - q
          · rw [if_pos hle]
            have hne : t ≠ 2 * L - q := by
              intro e
              have hLt : L ≤ t := by omega
              have hx : x (n - t) = true := (hcond t hLt htL).mpr e
              exact hb ⟨hLt, hx⟩
            rw [if_pos (by omega : t + 1 ≤ 2 * L - q)]
          · rw [if_neg hle]
            rw [if_neg (by omega : ¬ t + 1 ≤ 2 * L - q)]
  have h := main (2 * L) le_rfl
  rw [if_neg (by omega : ¬ 2 * L ≤ 2 * L - q)] at h
  exact h

def inpTape (L : ℕ) (A B : Fin L → Bool) (c : Bool) : Tape :=
  fun i =>
    if i = 1 then c
    else if h : 2 ≤ i ∧ i ≤ L + 1 then B ⟨i - 2, by omega⟩
    else if h : L + 2 ≤ i ∧ i ≤ 2 * L + 1 then
      A ⟨i - (L + 2), by omega⟩
    else false

lemma inpTape_A (L : ℕ) (A B : Fin L → Bool) (c : Bool) (j : Fin L) :
    inpTape L A B c (L + 2 + j.val) = A j := by
  unfold inpTape
  have h1 : L + 2 + j.val ≠ 1 := by omega
  have h2 : ¬ (2 ≤ L + 2 + j.val ∧ L + 2 + j.val ≤ L + 1) := by omega
  have h3 : L + 2 ≤ L + 2 + j.val ∧ L + 2 + j.val ≤ 2 * L + 1 := by
    have := j.isLt; omega
  rw [if_neg h1, dif_neg h2, dif_pos h3]
  congr 1
  apply Fin.ext
  dsimp only
  omega

lemma inpTape_B (L : ℕ) (A B : Fin L → Bool) (c : Bool) (j : Fin L) :
    inpTape L A B c (2 + j.val) = B j := by
  unfold inpTape
  have h1 : 2 + j.val ≠ 1 := by omega
  have h2 : 2 ≤ 2 + j.val ∧ 2 + j.val ≤ L + 1 := by
    have := j.isLt; omega
  rw [if_neg h1, dif_pos h2]
  congr 1
  apply Fin.ext
  dsimp only
  omega

lemma qStar_unit (L : ℕ) (hL : 1 ≤ L) (A : Fin L → Bool) (qi : Fin L) :
    qStar L (2 * L + 1)
      (inpTape L A (fun j => decide (j = qi)) false) = qi.val + 1 := by
  unfold qStar
  have hq1 : 1 ≤ qi.val + 1 := by omega
  have hqL : qi.val + 1 ≤ L := by have := qi.isLt; omega
  have hcond : ∀ t, L ≤ t → t < 2 * L →
      ((inpTape L A (fun j => decide (j = qi)) false) (2 * L + 1 - t) = true ↔
        t = 2 * L - (qi.val + 1)) := by
    intro t htL ht2
    have hcell : (inpTape L A (fun j => decide (j = qi)) false) (2 * L + 1 - t) =
        decide ((⟨2 * L + 1 - t - 2, by omega⟩ : Fin L) = qi) := by
      unfold inpTape
      have h1 : 2 * L + 1 - t ≠ 1 := by omega
      have h2 : 2 ≤ 2 * L + 1 - t ∧ 2 * L + 1 - t ≤ L + 1 := by omega
      rw [if_neg h1, dif_pos h2]
    rw [hcell]
    simp only [decide_eq_true_eq]
    constructor
    · intro e
      have hv := congrArg Fin.val e
      dsimp only at hv
      omega
    · intro e
      apply Fin.ext
      dsimp only
      omega
  rw [scanF_single (L := L) (n := 2 * L + 1)
    (x := inpTape L A (fun j => decide (j = qi)) false) (q := qi.val + 1)
    hq1 hqL hcond]
  unfold qVal
  have hne : qi.val + 1 ≠ 0 := by omega
  rw [if_neg hne]

lemma FOf_unit (L : ℕ) (hL : 1 ≤ L) (A : Fin L → Bool) (qi : Fin L) :
    FOf L (2 * L + 1)
      (inpTape L A (fun j => decide (j = qi)) false) 1 = A qi := by
  unfold FOf
  rw [if_pos (le_refl (2 * L + 1))]
  have hq := qStar_unit L hL A qi
  have hsub : 2 * L + 1 - 2 * L = 1 := by omega
  rw [hsub, if_pos rfl]
  have hcell : 2 * L + 1 - L + qStar L (2 * L + 1)
      (inpTape L A (fun j => decide (j = qi)) false) = L + 2 + qi.val := by
    rw [hq]; omega
  rw [hcell]
  exact inpTape_A L A (fun j => decide (j = qi)) false qi

noncomputable def b0Q {k : ℕ} {M : Tab k} {s : Fin k} {N : ℕ} {x y : Tape}
    (h : TmRun k M s 0 N x y) : ℕ → Fin k :=
  (b0_shape h).choose

lemma b0Q_spec {k : ℕ} {M : Tab k} {s : Fin k} {N : ℕ} {x y : Tape}
    (h : TmRun k M s 0 N x y) :
    ∃ (hh : ℕ → ℕ) (a : ℕ → Tape),
      b0Q h 0 = s ∧ hh 0 = N ∧ hh N = 0 ∧
      (∀ t ≤ N, hh t = N - t) ∧
      a 0 = x ∧
      (∀ i, 1 ≤ i → i ≤ N → a N i = y i) ∧
      (∀ t < N, ∃ w r : Bool,
        M (b0Q h t) (x (N - t)) = some (w, r, b0Q h (t + 1)) ∧ r = false ∧
        a (t + 1) = (fun i => if i = N - t then w else a t i)) ∧
      (∀ t ≤ N, ∀ i, (∀ s' < t, hh s' ≠ i) → a t i = x i) :=
  (b0_shape h).choose_spec

lemma inpTape_ext_A (L : ℕ) (A : Fin L → Bool) (B1 B2 : Fin L → Bool)
    (c1 c2 : Bool) {i : ℕ} (hi : L + 2 ≤ i) :
    inpTape L A B1 c1 i = inpTape L A B2 c2 i := by
  unfold inpTape
  have h1 : i ≠ 1 := by omega
  have h2 : ¬ (2 ≤ i ∧ i ≤ L + 1) := by omega
  rw [if_neg h1, if_neg h1, dif_neg h2, dif_neg h2]

lemma inpTape_ext_B (L : ℕ) (A1 A2 : Fin L → Bool) (B : Fin L → Bool)
    (c : Bool) {i : ℕ} (hi : i ≤ L + 1) :
    inpTape L A1 B c i = inpTape L A2 B c i := by
  unfold inpTape
  have h3 : ¬ (L + 2 ≤ i ∧ i ≤ 2 * L + 1) := by omega
  by_cases hi1 : i = 1
  · subst i; simp
  · rw [if_neg hi1, if_neg hi1]
    by_cases h2 : 2 ≤ i ∧ i ≤ L + 1
    · rw [dif_pos h2, dif_pos h2]
    · rw [dif_neg h2, dif_neg h2, dif_neg h3, dif_neg h3]

lemma FOf_lower_zero (L : ℕ) (hL : 1 ≤ L) :
    ∀ (k0 : ℕ) (M0 : Tab k0) (s0 : Fin k0),
      TmDoes (FOf L) 0 k0 M0 s0 → 2 ^ L ≤ k0 := by
  intro k0 M0 s0 hdoes
  classical
  let N := 2 * L + 1
  have hNpos : 0 < N := by omega
  let xA : (Fin L → Bool) → Tape := fun A =>
    inpTape L A (fun _ => false) false
  let φ : (Fin L → Bool) → Fin k0 := fun A =>
    b0Q (hdoes N (xA A) hNpos) L
  have hinj : Function.Injective φ := by
    intro A A' hEq
    by_contra hne
    have hdiff : ∃ qi : Fin L, A qi ≠ A' qi := by
      by_contra h
      apply hne
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨qi, hneq⟩ := hdiff
    let B : Fin L → Bool := fun j => decide (j = qi)
    let x : Tape := inpTape L A B false
    let x' : Tape := inpTape L A' B false
    let hA := hdoes N (xA A) hNpos
    let hA' := hdoes N (xA A') hNpos
    let hX := hdoes N x hNpos
    let hX' := hdoes N x' hNpos
    rcases b0Q_spec hA with ⟨hhA, aA, hqA0, hhA0, hhAN, hshapeA, haA0, houtA, htrA, hunvisA⟩
    rcases b0Q_spec hA' with ⟨hhA', aA', hqA'0, hhA'0, hhA'N, hshapeA', haA'0, houtA', htrA', hunvisA'⟩
    rcases b0Q_spec hX with ⟨hhX, aX, hqX0, hhX0, hhXN, hshapeX, haX0, houtX, htrX, hunvisX⟩
    rcases b0Q_spec hX' with ⟨hhX', aX', hqX'0, hhX'0, hhX'N, hshapeX', haX'0, houtX', htrX', hunvisX'⟩
    have htrA_s : ∀ t < N, ∃ w r : Bool,
        M0 (b0Q hA t) (xA A (N - t)) = some (w, r, b0Q hA (t + 1)) := by
      intro t ht
      rcases htrA t ht with ⟨w, r, hm, hrf, ha⟩
      exact ⟨w, r, hm⟩
    have htrX_s : ∀ t < N, ∃ w r : Bool,
        M0 (b0Q hX t) (x (N - t)) = some (w, r, b0Q hX (t + 1)) := by
      intro t ht
      rcases htrX t ht with ⟨w, r, hm, hrf, ha⟩
      exact ⟨w, r, hm⟩
    have htrA'_s : ∀ t < N, ∃ w r : Bool,
        M0 (b0Q hA' t) (xA A' (N - t)) = some (w, r, b0Q hA' (t + 1)) := by
      intro t ht
      rcases htrA' t ht with ⟨w, r, hm, hrf, ha⟩
      exact ⟨w, r, hm⟩
    have htrX'_s : ∀ t < N, ∃ w r : Bool,
        M0 (b0Q hX' t) (x' (N - t)) = some (w, r, b0Q hX' (t + 1)) := by
      intro t ht
      rcases htrX' t ht with ⟨w, r, hm, hrf, ha⟩
      exact ⟨w, r, hm⟩
    have hNval : N = 2 * L + 1 := rfl
    have hxAx : ∀ i, L + 2 ≤ i → i ≤ N → xA A i = x i := by
      intro i hi1 hi2
      exact inpTape_ext_A L A (fun _ => false) B false false hi1
    have hxAx' : ∀ i, L + 2 ≤ i → i ≤ N → xA A' i = x' i := by
      intro i hi1 hi2
      exact inpTape_ext_A L A' (fun _ => false) B false false hi1
    have hqA_X : b0Q hA L = b0Q hX L :=
      b0_prefix_eq hqA0 hqX0 htrA_s htrX_s hNval hxAx
    have hqA'_X' : b0Q hA' L = b0Q hX' L :=
      b0_prefix_eq hqA'0 hqX'0 htrA'_s htrX'_s hNval hxAx'
    have hqXX' : b0Q hX L = b0Q hX' L := by
      rw [← hqA_X, ← hqA'_X']
      exact hEq
    have hxlow : ∀ i, i ≤ L + 1 → x i = x' i := by
      intro i hi
      exact inpTape_ext_B L A A' B false hi
    have houtX1 : 1 ≤ N → aX N 1 = (FOf L N x) 1 := by
      intro _
      exact houtX 1 (by omega) (by omega)
    have houtX'1 : 1 ≤ N → aX' N 1 = (FOf L N x') 1 := by
      intro _
      exact houtX' 1 (by omega) (by omega)
    have hyy := b0_tail_eq htrX htrX' hNval hqXX' hxlow houtX1 houtX'1
    have hu1 := FOf_unit L hL A qi
    have hu2 := FOf_unit L hL A' qi
    apply hneq
    rw [← hu1, ← hu2]
    exact hyy
  have hcard := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard

abbrev ZState (L : ℕ) := Fin (2 * L + 2) × (Fin (2 * L) → Bool) × Fin (L + 1)

noncomputable def zEquiv (L : ℕ) :
    ZState L ≃ Fin (Fintype.card (ZState L)) :=
  Fintype.equivFin (ZState L)

def stepZ (L : ℕ) (hL : 1 ≤ L) (s : ZState L) (bit : Bool) :
    Bool × Bool × ZState L :=
  let d := s.1
  let bits := s.2.1
  let qf := s.2.2
  if hlt : d.val < 2 * L then
    let q' : Fin (L + 1) :=
      if hcond : L ≤ d.val ∧ bit then
        ⟨2 * L - d.val, by
          have hd := d.isLt
          have h1 : L ≤ d.val := hcond.1
          omega⟩
      else qf
    let bits' : Fin (2 * L) → Bool :=
      fun j => if j.val = d.val then bit else bits j
    (bit, false,
      (⟨d.val + 1, by have hd := d.isLt; omega⟩, bits', q'))
  else if heq : d.val = 2 * L then
    let idx : Fin (2 * L) :=
      ⟨L - qVal qf.val, by
        have hq := qf.isLt
        have hqv := qVal_le hL (by omega)
        have hqp := qVal_pos qf.val
        omega⟩
    (bits idx, false, (⟨2 * L + 1, by omega⟩, bits, qf))
  else
    (bit, false, (⟨2 * L + 1, by omega⟩, bits, qf))

def startZ (L : ℕ) : ZState L :=
  (⟨0, by omega⟩, (fun _ : Fin (2 * L) => false), ⟨0, by omega⟩)

noncomputable def machZero (L : ℕ) (hL : 1 ≤ L) :
    Tab (Fintype.card (ZState L)) :=
  fun q bit =>
    let s := (zEquiv L).symm q
    let z := stepZ L hL s bit
    some (z.1, z.2.1, zEquiv L z.2.2)

lemma machZero_apply (L : ℕ) (hL : 1 ≤ L) (s : ZState L) (bit : Bool) :
    machZero L hL (zEquiv L s) bit =
      some ((stepZ L hL s bit).1, (stepZ L hL s bit).2.1,
        zEquiv L (stepZ L hL s bit).2.2) := by
  unfold machZero
  simp

def zAt (L n : ℕ) (x : Tape) (t : ℕ) : ZState L :=
  (⟨if t ≤ 2 * L then t else 2 * L + 1, by split_ifs <;> omega⟩,
   (fun j : Fin (2 * L) => if j.val < t then x (n - j.val) else false),
   ⟨scanF L n x (min t (2 * L)), by
     have hm : min t (2 * L) ≤ 2 * L := by omega
     have := scanF_le L n x (t := min t (2 * L)) hm
     omega⟩)

def aZ (L n : ℕ) (x : Tape) (t : ℕ) : Tape :=
  if t ≤ 2 * L then x else updTape L n x (x (n - L + qStar L n x))

lemma zAt_le_form (L n : ℕ) (x : Tape) {t : ℕ} (ht : t ≤ 2 * L) :
    zAt L n x t =
      (⟨t, by omega⟩,
       (fun j : Fin (2 * L) => if j.val < t then x (n - j.val) else false),
       ⟨scanF L n x t, by have := scanF_le L n x ht; omega⟩) := by
  unfold zAt
  have hmin : min t (2 * L) = t := min_eq_left ht
  simp only [ht, if_true, hmin]

lemma zAt_2L_form (L n : ℕ) (x : Tape) :
    zAt L n x (2 * L) =
      (⟨2 * L, by omega⟩,
       (fun j : Fin (2 * L) => x (n - j.val)),
       ⟨scanF L n x (2 * L), by
         have := scanF_le L n x (t := 2 * L) (le_refl _); omega⟩) := by
  have h := zAt_le_form L n x (t := 2 * L) (le_refl _)
  rw [h]
  refine Prod.ext (by apply Fin.ext; rfl) (Prod.ext ?_ (by apply Fin.ext; rfl))
  funext j
  dsimp only
  have hj := j.isLt
  rw [if_pos hj]

lemma zAt_post_form (L n : ℕ) (x : Tape) {t : ℕ} (ht : 2 * L < t) :
    zAt L n x t =
      (⟨2 * L + 1, by omega⟩,
       (fun j : Fin (2 * L) => x (n - j.val)),
       ⟨scanF L n x (2 * L), by
         have := scanF_le L n x (t := 2 * L) (le_refl _); omega⟩) := by
  unfold zAt
  have hnot : ¬ t ≤ 2 * L := by omega
  have hmin : min t (2 * L) = 2 * L := min_eq_right (le_of_lt ht)
  simp only [hnot, if_false, hmin]
  refine Prod.ext (by apply Fin.ext; rfl) (Prod.ext ?_ (by apply Fin.ext; rfl))
  funext j
  dsimp only
  have hj := j.isLt
  rw [if_pos (by omega : j.val < t)]

lemma zAt_zero (L n : ℕ) (x : Tape) :
    zAt L n x 0 = startZ L := by
  unfold zAt startZ
  refine Prod.ext (by apply Fin.ext; rfl) (Prod.ext ?_ (by apply Fin.ext; rfl))
  funext j
  simp

lemma aZ_read (L n : ℕ) (x : Tape) {t : ℕ} (ht : t < n) :
    aZ L n x t (n - t) = x (n - t) := by
  unfold aZ
  by_cases hle : t ≤ 2 * L
  · rw [if_pos hle]
  · rw [if_neg hle]
    unfold updTape
    have hne : n - t ≠ n - 2 * L := by omega
    rw [if_neg hne]

lemma zAt_step (L n : ℕ) (hL : 1 ≤ L) (hn : 0 < n) (x : Tape) {t : ℕ}
    (ht : t < n) :
    (stepZ L hL (zAt L n x t) (aZ L n x t (n - t))).2.2 =
        zAt L n x (t + 1) ∧
      (stepZ L hL (zAt L n x t) (aZ L n x t (n - t))).2.1 = false ∧
      aZ L n x (t + 1) =
        (fun i => if i = n - t then
          (stepZ L hL (zAt L n x t) (aZ L n x t (n - t))).1
          else aZ L n x t i) := by
  have hread := aZ_read L n x ht
  rw [hread]
  by_cases hlt : t < 2 * L
  · have hzt := zAt_le_form L n x (t := t) (by omega)
    have hzt1 := zAt_le_form L n x (t := t + 1) (by omega)
    rw [hzt]
    simp only [stepZ, Fin.val_mk]
    rw [dif_pos hlt]
    refine ⟨?_, rfl, ?_⟩
    · rw [hzt1]
      refine Prod.ext (by apply Fin.ext; rfl) (Prod.ext ?_ ?_)
      · funext j
        dsimp only
        by_cases h1 : j.val = t
        · rw [if_pos h1, if_pos (by omega : j.val < t + 1)]
          congr 1
          omega
        · rw [if_neg h1]
          by_cases h2 : j.val < t
          · rw [if_pos h2, if_pos (by omega : j.val < t + 1)]
          · rw [if_neg h2, if_neg (by omega : ¬ j.val < t + 1)]
      · apply Fin.ext
        dsimp only
        have hscan : scanF L n x (t + 1) =
            (if L ≤ t ∧ x (n - t) = true then 2 * L - t else scanF L n x t) := rfl
        rw [hscan]
        by_cases hc : L ≤ t ∧ x (n - t) = true
        · rw [dif_pos hc, if_pos hc]
        · rw [dif_neg hc, if_neg hc]
    · have ha_cur : aZ L n x t = x := by
        unfold aZ; rw [if_pos (by omega : t ≤ 2 * L)]
      have ha_next : aZ L n x (t + 1) = x := by
        unfold aZ; rw [if_pos (by omega : t + 1 ≤ 2 * L)]
      rw [ha_next, ha_cur]
      funext i
      by_cases hi : i = n - t <;> simp [hi]
  · have hge : 2 * L ≤ t := by omega
    by_cases heq : t = 2 * L
    · subst t
      have hzt := zAt_2L_form L n x
      have hzt1 := zAt_post_form L n x (t := 2 * L + 1) (by omega)
      rw [hzt]
      simp only [stepZ, Fin.val_mk]
      rw [dif_neg (by omega : ¬ 2 * L < 2 * L)]
      rw [dif_pos trivial]
      refine ⟨?_, rfl, ?_⟩
      · rw [hzt1]
      · have hw0 : x (n - (L - qVal (scanF L n x (2 * L)))) =
            x (n - L + qStar L n x) := by
          have hq := qStar_bounds (L := L) (n := n) hL x
          have hqeq : qVal (scanF L n x (2 * L)) = qStar L n x := rfl
          rw [hqeq]
          congr 1
          omega
        have ha_cur : aZ L n x (2 * L) = x := by
          unfold aZ; rw [if_pos le_rfl]
        have ha_next : aZ L n x (2 * L + 1) =
            updTape L n x (x (n - L + qStar L n x)) := by
          unfold aZ; rw [if_neg (by omega : ¬ 2 * L + 1 ≤ 2 * L)]
        rw [ha_next, ha_cur, hw0]
        unfold updTape
        funext i
        by_cases hi : i = n - 2 * L <;> simp [hi]
    · have hgt : 2 * L < t := by omega
      have hzt := zAt_post_form L n x hgt
      have hzt1 := zAt_post_form L n x (t := t + 1) (by omega)
      rw [hzt]
      simp only [stepZ, Fin.val_mk]
      rw [dif_neg (by omega : ¬ 2 * L + 1 < 2 * L)]
      rw [dif_neg (by omega : ¬ 2 * L + 1 = 2 * L)]
      refine ⟨?_, rfl, ?_⟩
      · rw [hzt1]
      · have ha_cur : aZ L n x t =
            updTape L n x (x (n - L + qStar L n x)) := by
          unfold aZ; rw [if_neg (by omega : ¬ t ≤ 2 * L)]
        have ha_next : aZ L n x (t + 1) =
            updTape L n x (x (n - L + qStar L n x)) := by
          unfold aZ; rw [if_neg (by omega : ¬ t + 1 ≤ 2 * L)]
        rw [ha_next, ha_cur]
        funext i
        by_cases hi : i = n - t
        · subst i
          have hne : n - t ≠ n - 2 * L := by omega
          simp [updTape, hne]
        · simp [hi]

lemma aZ_final (L n : ℕ) (hL : 1 ≤ L) (x : Tape) :
    ∀ i, 1 ≤ i → i ≤ n → aZ L n x n i = FOf L n x i := by
  intro i hi1 hin
  unfold aZ FOf
  by_cases h : 2 * L + 1 ≤ n
  · have hgt : ¬ n ≤ 2 * L := by omega
    rw [if_neg hgt, if_pos h]
    rfl
  · have hle : n ≤ 2 * L := by omega
    rw [if_pos hle, if_neg h]

lemma FOf_zero_does (L : ℕ) (hL : 1 ≤ L) :
    TmDoes (FOf L) 0 (Fintype.card (ZState L))
      (machZero L hL) (zEquiv L (startZ L)) := by
  intro n x hn
  unfold TmRun
  refine ⟨n, fun t => zEquiv L (zAt L n x t), fun t => n - t, aZ L n x,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · show zEquiv L (zAt L n x 0) = zEquiv L (startZ L)
    rw [zAt_zero]
  · simp
  · unfold aZ
    rw [if_pos (by omega : 0 ≤ 2 * L)]
  · simp
  · intro i hi1 hin
    exact aZ_final L n hL x i hi1 hin
  · intro t ht
    refine ⟨?_, ?_, ?_⟩
    · show 1 ≤ n - t; omega
    · show n - t ≤ n; omega
    · set z := stepZ L hL (zAt L n x t) (aZ L n x t (n - t)) with hz_def
      have hzs := zAt_step L n hL hn x ht
      rw [← hz_def] at hzs
      refine ⟨z.1, z.2.1, ?_, ?_, ?_⟩
      · have hm := machZero_apply L hL (zAt L n x t) (aZ L n x t (n - t))
        rw [← hz_def] at hm
        rw [hzs.1] at hm
        exact hm
      · have hr : z.2.1 = false := hzs.2.1
        rw [hr]
        simp
        omega
      · exact hzs.2.2

lemma FOf_zero_size (L : ℕ) (hL : 1 ≤ L) :
    ∃ k : ℕ, TmSize (FOf L) 0 k :=
  ⟨Fintype.card (ZState L), machZero L hL, zEquiv L (startZ L),
    FOf_zero_does L hL⟩

lemma state_card_le (t : ℕ) (ht : 1 ≤ t) :
    Fintype.card (State (2 * t)) ≤ 64 * t ^ 2 := by
  rw [card_State]
  nlinarith [Nat.zero_le t]

lemma pow_bound (t : ℕ) (ht : 16 ≤ t) : 64 * t ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
      have ihv := ih
      have hsq : (t + 1) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
      calc
        64 * (t + 1) ^ 2 ≤ 64 * (2 * t ^ 2) := by nlinarith
        _ = 2 * (64 * t ^ 2) := by ring
        _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ihv
        _ = 2 ^ (t + 1) := by rw [pow_succ]; ring

lemma FOf_best_bounds (L : ℕ) (hL : 1 ≤ L) :
    ∃ (j k : ℕ), TmBest (FOf L) 0 j ∧ TmBest (FOf L) (2 * L) k ∧
      2 ^ L ≤ j ∧ k ≤ Fintype.card (State L) := by
  have h0 : ∃ k : ℕ, TmSize (FOf L) 0 k := FOf_zero_size L hL
  have hb : ∃ k : ℕ, TmSize (FOf L) (2 * L) k :=
    ⟨Fintype.card (State L), FOf_size L hL⟩
  obtain ⟨j, hj⟩ := TmBest_exists (FOf L) 0 h0
  obtain ⟨k, hk⟩ := TmBest_exists (FOf L) (2 * L) hb
  refine ⟨j, k, hj, hk, ?_, ?_⟩
  · rcases hj.1 with ⟨M0, s0, hdoes⟩
    exact FOf_lower_zero L hL j M0 s0 hdoes
  · exact hk.2 (Fintype.card (State L)) (FOf_size L hL)

lemma main_result :
    ∃ d : ℕ, 0 < d ∧ ∀ B : ℕ,
      ∃ (b t k j : ℕ) (F : TmFn),
        B < b ∧ b ≤ d * t ∧ TmBest F 0 j ∧ TmBest F b k ∧ 2 ^ t * k ≤ j := by
  refine ⟨8, by decide, ?_⟩
  intro B
  let t := B + 16
  let L := 2 * t
  have ht16 : 16 ≤ t := by omega
  have ht1 : 1 ≤ t := by omega
  have hL1 : 1 ≤ L := by omega
  obtain ⟨j, k, hj, hk, hlow, hkup⟩ := FOf_best_bounds L hL1
  refine ⟨2 * L, t, k, j, FOf L, ?_, ?_, hj, hk, ?_⟩
  · omega
  · omega
  · have hcard : Fintype.card (State L) ≤ 64 * t ^ 2 := by
      have := state_card_le t ht1
      simpa [L, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this
    have hpb := pow_bound t ht16
    have hkle : k ≤ 64 * t ^ 2 := le_trans hkup hcard
    have hkpow : k ≤ 2 ^ t := le_trans hkle hpb
    have hmul : 2 ^ t * k ≤ 2 ^ t * 2 ^ t :=
      Nat.mul_le_mul_left (2 ^ t) hkpow
    have hpow : 2 ^ t * 2 ^ t = 2 ^ L := by
      rw [← pow_add]
      congr 1
      omega
    have hfinal : 2 ^ t * k ≤ j := by
      rw [hpow] at hmul
      exact le_trans hmul hlow
    exact hfinal

end Revisit

theorem Conjectures.Goldbach.TmBoundedRevisitStateRatio : (by
  exact
    let Tape := ℕ → Bool
    let Tab := fun k : ℕ => Fin k → Bool → Option (Bool × Bool × Fin k)
    let run := fun (k : ℕ) (M : Tab k) (s : Fin k) (b n : ℕ) (x y : Tape) =>
      ∃ (T : ℕ) (q : ℕ → Fin k) (h : ℕ → ℕ) (a : ℕ → Tape),
        T ≤ n + 2 * b ∧ q 0 = s ∧ h 0 = n ∧ a 0 = x ∧ h T = 0 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ n → a T i = y i) ∧
        (∀ t : ℕ, t < T →
          1 ≤ h t ∧ h t ≤ n ∧
          ∃ w r : Bool, M (q t) (a t (h t)) = some (w, r, q (t+1)) ∧
            h (t+1) = (if r then h t + 1 else h t - 1) ∧
            a (t+1) = (fun i => if i = h t then w else a t i))
    let Fn := ℕ → Tape → Tape
    let does := fun (F : Fn) (b k : ℕ) (M : Tab k) (s : Fin k) =>
      ∀ (n : ℕ) (x : Tape), 0 < n → run k M s b n x (F n x)
    let size := fun (F : Fn) (b k : ℕ) => ∃ (M : Tab k) (s : Fin k), does F b k M s
    let best := fun (F : Fn) (b k : ℕ) =>
      size F b k ∧ ∀ j : ℕ, size F b j → k ≤ j
    ∃ d : ℕ, 0 < d ∧ ∀ B : ℕ,
      ∃ (b t k j : ℕ) (F : Fn),
        B < b ∧ b ≤ d * t ∧ best F 0 j ∧ best F b k ∧ 2 ^ t * k ≤ j) := by
  dsimp only
  exact Revisit.main_result
