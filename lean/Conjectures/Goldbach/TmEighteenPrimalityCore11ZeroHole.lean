import Mathlib

namespace Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux

abbrev Config := Fin 18 × (ℤ → Bool)
abbrev Move := Bool × Bool × Fin 18
abbrev Row := Option Move × Option Move
abbrev Machine := Fin 18 → Row

def stepPos (M : Machine) (st : Config × ℤ) : Option (Config × ℤ) :=
  let c := st.1
  let pos := st.2
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    ((q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j), pos + displacement)

def runPos (M : Machine) (st : Config × ℤ) (t : ℕ) : Option (Config × ℤ) :=
  Nat.rec (motive := fun _ => Option (Config × ℤ)) (some st)
    (fun _ previous => previous.bind (stepPos M)) t

def M_prim11_ZH : Machine := fun s : Fin 18 =>
  if s.1 = 0 then (some (false, false, (8 : Fin 18)), some (true, false, (0 : Fin 18)))
  else if s.1 = 1 then (some (false, true, (2 : Fin 18)), some (true, false, (7 : Fin 18)))
  else if s.1 = 2 then (some (true, true, (2 : Fin 18)), some (false, true, (3 : Fin 18)))
  else if s.1 = 3 then (some (true, true, (4 : Fin 18)), some (true, true, (3 : Fin 18)))
  else if s.1 = 4 then (some (false, false, (0 : Fin 18)), some (false, false, (5 : Fin 18)))
  else if s.1 = 5 then (some (true, false, (6 : Fin 18)), some (true, false, (5 : Fin 18)))
  else if s.1 = 6 then (some (true, true, (1 : Fin 18)), some (false, false, (6 : Fin 18)))
  else if s.1 = 7 then (some (false, true, (1 : Fin 18)), some (false, false, (7 : Fin 18)))
  else if s.1 = 8 then (some (true, true, (10 : Fin 18)), some (true, false, (9 : Fin 18)))
  else if s.1 = 9 then (some (false, false, (7 : Fin 18)), some (false, false, (9 : Fin 18)))
  else if s.1 = 10 then (some (true, false, (10 : Fin 18)), some (true, false, (11 : Fin 18)))
  else (none, none)

def cleanupTape : ℕ → (ℤ → Bool) → (ℤ → Bool)
  | 0, f => fun i => if i - 1 = 0 then true else f (i - 1)
  | k + 1, f => cleanupTape k (fun i => if i - 1 = 0 then true else f (i - 1))

lemma runPos_add (M : Machine) (st : Config × ℤ) (s t : ℕ) :
    runPos M st (s + t) = (runPos M st s).bind (fun d => runPos M d t) := by
  induction t with
  | zero =>
      change runPos M st s = (runPos M st s).bind some
      cases runPos M st s <;> rfl
  | succ t ih =>
      change (runPos M st (s + t)).bind (stepPos M) =
        (runPos M st s).bind (fun d => (runPos M d t).bind (stepPos M))
      rw [ih, Option.bind_assoc]

def SafeRun11 (lo hi : ℤ) (c1 : Config) (p1 : ℤ) (t : ℕ) (c2 : Config) (p2 : ℤ) : Prop :=
  runPos M_prim11_ZH (c1, p1) t = some (c2, p2) ∧
  ∀ u cfg pos, u < t → runPos M_prim11_ZH (c1, p1) u = some (cfg, pos) →
    cfg.1.1 < 11 ∧ lo ≤ pos ∧ pos ≤ hi

lemma safe11_zero (lo hi : ℤ) (c : Config) (p : ℤ) : SafeRun11 lo hi c p 0 c p :=
  ⟨rfl, fun _ _ _ hu => by omega⟩

lemma safe11_trans {lo hi : ℤ} {c1 c2 c3 : Config} {p1 p2 p3 : ℤ} {s t : ℕ}
    (h1 : SafeRun11 lo hi c1 p1 s c2 p2) (h2 : SafeRun11 lo hi c2 p2 t c3 p3) :
    SafeRun11 lo hi c1 p1 (s + t) c3 p3 := by
  refine ⟨by rw [runPos_add, h1.1]; exact h2.1, ?_⟩
  intro u cfg pos hu hru
  by_cases hus : u < s
  · exact h1.2 u cfg pos hus hru
  · have hu' : u = s + (u - s) := by omega
    rw [hu', runPos_add, h1.1] at hru
    exact h2.2 (u - s) cfg pos (by omega) hru

lemma safe11_cast {lo hi : ℤ} {c1 c2 c2' : Config} {p1 p2 p2' : ℤ} {t t' : ℕ}
    (h : SafeRun11 lo hi c1 p1 t c2 p2) (ht : t = t') (hc : c2 = c2') (hp : p2 = p2') :
    SafeRun11 lo hi c1 p1 t' c2' p2' := by
  subst ht
  subst hc
  subst hp
  exact h

lemma stepPos11_at (s : Fin 18) (f : ℤ → Bool) (p : ℤ) (b bit right : Bool) (q : Fin 18)
    (hb : f 0 = b)
    (hm : (if b then (M_prim11_ZH s).2 else (M_prim11_ZH s).1) = some (bit, right, q)) :
    runPos M_prim11_ZH ((s, f), p) 1 = some ((q, fun i =>
      let j := i + (if right then (1 : ℤ) else -1)
      if j = 0 then bit else f j), p + (if right then (1 : ℤ) else -1)) := by
  change stepPos M_prim11_ZH ((s, f), p) = _
  unfold stepPos
  dsimp only
  simp only [hb, hm]
  rfl

lemma safe11_step_R (lo hi : ℤ) (s : Fin 18) (f : ℤ → Bool) (p : ℤ)
    (b bit : Bool) (q : Fin 18) (hs : s.1 < 11) (hlo : lo ≤ p) (hhi : p ≤ hi)
    (hb : f 0 = b)
    (hm : (if b then (M_prim11_ZH s).2 else (M_prim11_ZH s).1) = some (bit, true, q)) :
    SafeRun11 lo hi (s, f) p 1 (q, fun i => if i + 1 = 0 then bit else f (i + 1)) (p + 1) := by
  refine ⟨by simpa using stepPos11_at s f p b bit true q hb hm, ?_⟩
  intro u cfg pos hu hru
  have hu0 : u = 0 := by omega
  subst hu0
  change some ((s, f), p) = some (cfg, pos) at hru
  injection hru with hpair
  cases hpair
  exact ⟨hs, hlo, hhi⟩

lemma safe11_step_L (lo hi : ℤ) (s : Fin 18) (f : ℤ → Bool) (p : ℤ)
    (b bit : Bool) (q : Fin 18) (hs : s.1 < 11) (hlo : lo ≤ p) (hhi : p ≤ hi)
    (hb : f 0 = b)
    (hm : (if b then (M_prim11_ZH s).2 else (M_prim11_ZH s).1) = some (bit, false, q)) :
    SafeRun11 lo hi (s, f) p 1 (q, fun i => if i - 1 = 0 then bit else f (i - 1)) (p - 1) := by
  refine ⟨by simpa [sub_eq_add_neg] using stepPos11_at s f p b bit false q hb hm, ?_⟩
  intro u cfg pos hu hru
  have hu0 : u = 0 := by omega
  subst hu0
  change some ((s, f), p) = some (cfg, pos) at hru
  injection hru with hpair
  cases hpair
  exact ⟨hs, hlo, hhi⟩

lemma safe11_scan_right (lo hi : ℤ) (s : Fin 18) (b w : Bool) (f : ℤ → Bool)
    (p : ℤ) (n : ℕ) (hs : s.1 < 11) (hlo : lo ≤ p)
    (hhi : p + (n : ℤ) ≤ hi + 1)
    (hm : (if b then (M_prim11_ZH s).2 else (M_prim11_ZH s).1) = some (w, true, s))
    (hf : ∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → f i = b) :
    SafeRun11 lo hi (s, f) p n
      (s, fun i => if -(n : ℤ) ≤ i ∧ i < 0 then w else f (i + (n : ℤ)))
      (p + (n : ℤ)) := by
  induction n generalizing f p with
  | zero =>
      refine safe11_cast (safe11_zero lo hi (s, f) p) rfl ?_ (by omega)
      apply Prod.ext
      · rfl
      · funext i
        simp
  | succ n ih =>
      have h0 : f 0 = b := hf 0 (by omega) (by omega)
      have h1 := safe11_step_R lo hi s f p b w s hs (by omega) (by omega) h0 hm
      let f' : ℤ → Bool := fun i => if i + 1 = 0 then w else f (i + 1)
      have hf' : ∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → f' i = b := by
        intro i hi1 hi2
        have hneq : i + 1 ≠ 0 := by omega
        simp [f', hneq]
        exact hf (i + 1) (by omega) (by omega)
      have h2 := ih f' (p + 1) (by omega) (by omega) hf'
      refine safe11_cast (safe11_trans h1 h2) (by omega) ?_ (by omega)
      apply Prod.ext
      · rfl
      · funext i
        dsimp only [f']
        split_ifs <;> first | rfl | (congr 1; omega)

lemma safe11_scan_left (lo hi : ℤ) (s : Fin 18) (b w : Bool) (f : ℤ → Bool)
    (p : ℤ) (n : ℕ) (hs : s.1 < 11) (hlo : lo + (n : ℤ) ≤ p + 1)
    (hhi : p ≤ hi)
    (hm : (if b then (M_prim11_ZH s).2 else (M_prim11_ZH s).1) = some (w, false, s))
    (hf : ∀ i : ℤ, -(n : ℤ) < i → i ≤ 0 → f i = b) :
    SafeRun11 lo hi (s, f) p n (s, fun i => if 0 < i ∧ i ≤ (n : ℤ) then w else f (i - (n : ℤ)))
      (p - (n : ℤ)) := by
  induction n generalizing f p with
  | zero =>
      refine safe11_cast (safe11_zero lo hi (s, f) p) rfl ?_ (by omega)
      apply Prod.ext
      · rfl
      · funext i
        simp
  | succ n ih =>
      have h0 : f 0 = b := hf 0 (by omega) (by omega)
      have h1 := safe11_step_L lo hi s f p b w s hs (by omega) (by omega) h0 hm
      let f' : ℤ → Bool := fun i => if i - 1 = 0 then w else f (i - 1)
      have hf' : ∀ i : ℤ, -(n : ℤ) < i → i ≤ 0 → f' i = b := by
        intro i hi1 hi2
        dsimp only [f']
        have hneq : i - 1 ≠ 0 := by omega
        simp [hneq]
        exact hf (i - 1) (by omega) (by omega)
      have h2 := ih f' (p - 1) (by omega) (by omega) hf'
      refine safe11_cast (safe11_trans h1 h2) (by omega) ?_ (by omega)
      apply Prod.ext
      · rfl
      · funext i
        dsimp only [f']
        split_ifs <;> first | rfl | (congr 1; omega)

def canonC11 (m d : ℕ) : Config :=
  ((1 : Fin 18), fun i : ℤ => decide (i = (d : ℤ) ∨ ((d : ℤ) + 2 ≤ i ∧ i ≤ (m : ℤ))))

set_option maxRecDepth 100000 in
lemma entryToCanon11_safe (m : ℕ) (hm : 2 ≤ m) :
    SafeRun11 (-(m : ℤ)) 2
      ((8 : Fin 18), fun i : ℤ => decide (-(m : ℤ) + 2 ≤ i ∧ i ≤ 0)) 0
      (m + 1)
      ((1 : Fin 18), fun i : ℤ => decide (i = (m : ℤ) - 1))
      (-(m : ℤ) + 1) := by
  let t0 : ℤ → Bool := fun i => decide (-(m : ℤ) + 2 ≤ i ∧ i ≤ 0)
  let t1 : ℤ → Bool := fun i => if i - 1 = 0 then true else t0 (i - 1)
  have p1 : SafeRun11 (-(m : ℤ)) 2 (8, t0) 0 1 (9, t1) (-1) := by
    refine safe11_step_L (-(m : ℤ)) 2 8 t0 0 true true 9 (by decide) (by omega) (by omega)
      (by simp [t0]; omega) ?_
    simp [M_prim11_ZH]
  set n : ℕ := m - 2 with hn_def
  have hn : n + 2 = m := by dsimp [n] at hn_def; omega
  have hnm : (n : ℤ) + 2 = (m : ℤ) := by exact_mod_cast hn
  have hmrel : (m : ℤ) = (n : ℤ) + 2 := by omega
  have p2 : SafeRun11 (-(m : ℤ)) 2 (9, t1) (-1) n
      (9, fun i : ℤ => if 0 < i ∧ i ≤ (n : ℤ) then false else t1 (i - (n : ℤ)))
      (-1 - (n : ℤ)) := by
    refine safe11_scan_left (-(m : ℤ)) 2 9 true false t1 (-1) n (by decide) ?_ (by omega) ?_
      (by
        intro i hi1 hi2
        simp only [t1]
        by_cases hzero : i - 1 = 0
        · omega
        · simp [hzero]
          simp only [t0]
          rw [show -↑m + 2 = -(n : ℤ) by omega]
          apply decide_eq_true
          constructor <;> omega)
    · push_cast
      omega
    · simp [M_prim11_ZH]
  let t2 : ℤ → Bool := fun i => if 0 < i ∧ i ≤ (n : ℤ) then false else t1 (i - (n : ℤ))
  have ht2 : t2 = fun i : ℤ => decide (i = (m : ℤ) - 1) := by
    funext i
    by_cases hlo : i ≤ 0
    · have hneq : i ≠ (m : ℤ) - 1 := by rw [hmrel]; omega
      simp [t2, t1, t0, hneq]
      omega
    · by_cases hmid : i ≤ (n : ℤ)
      · have hout : 0 < i ∧ i ≤ (n : ℤ) := ⟨by omega, hmid⟩
        have hneq : i ≠ (m : ℤ) - 1 := by rw [hmrel]; omega
        simp [t2, hout, hneq]
      · by_cases heq : i = (n : ℤ) + 1
        · subst i
          have heq : (n : ℤ) + 1 = (m : ℤ) - 1 := by omega
          simp [t2, t1, t0, heq]
          omega
        · have hlarge : (n : ℤ) + 2 ≤ i := by omega
          have hcond : i - (n : ℤ) - 1 ≠ 0 := by omega
          have hneq : i ≠ (m : ℤ) - 1 := by rw [hmrel]; omega
          simp [t2, t1, t0, hcond, hneq]
          omega
  have p3 : SafeRun11 (-(m : ℤ)) 2 (9, t2) (-1 - (n : ℤ)) 1
      (7, fun i : ℤ => if i - 1 = 0 then false else t2 (i - 1))
      (-1 - (n : ℤ) - 1) := by
    refine safe11_step_L (-(m : ℤ)) 2 9 t2 (-1 - (n : ℤ)) false false 7
      (by decide) (by omega) (by omega) ?_ ?_
    · rw [ht2]
      simp
      omega
    · simp [M_prim11_ZH]
  let t3 : ℤ → Bool := fun i : ℤ => if i + 1 = 0 then false else if i = 0 then false else t2 i
  have p4 : SafeRun11 (-(m : ℤ)) 2 (7, fun i : ℤ => if i - 1 = 0 then false else t2 (i - 1))
      (-1 - (n : ℤ) - 1) 1
      (1, t3)
      (-1 - (n : ℤ)) := by
    have hs : SafeRun11 (-(m : ℤ)) 2
        (7, fun i : ℤ => if i - 1 = 0 then false else t2 (i - 1))
        (-1 - (n : ℤ) - 1) 1
        (1, fun i : ℤ => if i + 1 = 0 then false else
          (if i + 1 - 1 = 0 then false else t2 (i + 1 - 1)))
        (-1 - (n : ℤ) - 1 + 1) := by
      refine safe11_step_R (-(m : ℤ)) 2 7
        (fun i : ℤ => if i - 1 = 0 then false else t2 (i - 1))
        (-1 - (n : ℤ) - 1) false false 1 (by decide) (by omega) (by omega) ?_ ?_
      · change t2 (-1) = false
        rw [ht2]
        have hne : (-1 : ℤ) ≠ (m : ℤ) - 1 := by omega
        simp [hne]
      · simp [M_prim11_ZH]
    refine safe11_cast hs rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · funext i
      dsimp [t3]
      split_ifs <;> congr 1 <;> omega
  have hsafe := safe11_trans (safe11_trans (safe11_trans p1 p2) p3) p4
  have ht3 : t3 = fun i : ℤ => decide (i = (m : ℤ) - 1) := by
    funext i
    dsimp [t3]
    by_cases hminus : i = -1
    · subst i
      simp
      omega
    · by_cases hzero : i = 0
      · subst i
        simp
        omega
      · have hcond : i + 1 ≠ 0 := by omega
        simp [hcond, ht2]; omega
  refine safe11_cast hsafe ?_ ?_ ?_
  · omega
  · apply Prod.ext
    · rfl
    · exact ht3
  · omega

def mPrim11 : Machine := M_prim11_ZH

private def stepM (c : Fin 18 × (ℤ → Bool)) : Option (Fin 18 × (ℤ → Bool)) :=
  let row := mPrim11 c.1
  (if c.2 0 then row.2 else row.1).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)

def runM (c : Fin 18 × (ℤ → Bool)) (t : ℕ) : Option (Fin 18 × (ℤ → Bool)) :=
  Nat.rec (motive := fun _ => Option (Fin 18 × (ℤ → Bool))) (some c)
    (fun _ previous => previous.bind stepM) t
lemma runM_add (c d : Fin 18 × (ℤ → Bool)) (t₁ t₂ : ℕ)
    (h₁ : runM c t₁ = some d) :
    runM c (t₁ + t₂) = runM d t₂ := by
  induction t₂ with
  | zero => simpa [runM] using h₁
  | succ t₂ ih =>
    change (runM c (t₁ + t₂)).bind stepM = (runM d t₂).bind stepM
    rw [ih]

lemma stepM_eq {s s' : Fin 18} {f f' : ℤ → Bool} {cur bit right : Bool}
    (hcur : f 0 = cur)
    (hmv : (if cur then (mPrim11 s).2 else (mPrim11 s).1) = some (bit, right, s'))
    (htape : ∀ i : ℤ,
      (if i + (if right then (1 : ℤ) else -1) = 0 then bit
       else f (i + (if right then (1 : ℤ) else -1))) = f' i) :
    stepM (s, f) = some (s', f') := by
  simp only [stepM, hcur, hmv, Option.map_some]
  congr 1
  congr 1
  funext i
  exact htape i

lemma scan_right_zero (s : Fin 18) (w : Bool) (hM : (mPrim11 s).1 = some (w, true, s))
    (f : ℤ → Bool) (m : ℕ)
    (hf : ∀ i : ℤ, 0 ≤ i → i < (m : ℤ) → f i = false) :
    runM (s, f) m = some (s, fun i => if -(m : ℤ) ≤ i ∧ i < 0 then w else f (i + (m : ℤ))) := by
  induction m with
  | zero =>
    change some (s, f) = _
    congr 1
    congr 1
    funext i
    have hnot : ¬ (-((0 : ℕ) : ℤ) ≤ i ∧ i < 0) := by omega
    rw [if_neg hnot]
    simp
  | succ m ih =>
    have hih := ih (fun i hi0 him => hf i hi0 (by omega))
    change (runM (s, f) m).bind stepM = _
    rw [hih, Option.bind_some]
    apply stepM_eq (cur := false) (bit := w) (right := true)
    · have hnot : ¬ (-(m : ℤ) ≤ 0 ∧ (0 : ℤ) < 0) := by omega
      simp only [hnot, ↓reduceIte, Int.zero_add]
      exact hf (m : ℤ) (by omega) (by omega)
    · simpa using hM
    · intro i
      simp only [↓reduceIte]
      by_cases h1 : i + 1 = 0
      · have h2 : -((m + 1 : ℕ) : ℤ) ≤ i ∧ i < 0 := by omega
        rw [if_pos h1, if_pos h2]
      · by_cases h2 : -(m : ℤ) ≤ i + 1 ∧ i + 1 < 0
        · have h3 : -((m + 1 : ℕ) : ℤ) ≤ i ∧ i < 0 := by omega
          rw [if_neg h1, if_pos h2, if_pos h3]
        · have h3 : ¬ (-((m + 1 : ℕ) : ℤ) ≤ i ∧ i < 0) := by omega
          rw [if_neg h1, if_neg h2, if_neg h3]
          congr 1
          omega

lemma scan_right_one_keep (s : Fin 18) (hM : (mPrim11 s).2 = some (true, true, s))
    (f : ℤ → Bool) (m : ℕ)
    (hf : ∀ i : ℤ, 0 ≤ i → i < (m : ℤ) → f i = true) :
    runM (s, f) m = some (s, fun i => f (i + (m : ℤ))) := by
  induction m with
  | zero =>
    change some (s, f) = _
    congr 1
    congr 1
    funext i
    simp
  | succ m ih =>
    have hih := ih (fun i hi0 him => hf i hi0 (by omega))
    change (runM (s, f) m).bind stepM = _
    rw [hih, Option.bind_some]
    apply stepM_eq (cur := true) (bit := true) (right := true)
    · simpa using hf (m : ℤ) (by omega) (by omega)
    · simpa using hM
    · intro i
      simp only [↓reduceIte]
      by_cases h1 : i + 1 = 0
      · simp only [h1, ↓reduceIte]
        have : i + ((m + 1 : ℕ) : ℤ) = (m : ℤ) := by omega
        rw [this]
        exact (hf (m : ℤ) (by omega) (by omega)).symm
      · simp only [h1, ↓reduceIte]
        congr 1
        omega

lemma scan_left_one (s : Fin 18) (w : Bool) (hM : (mPrim11 s).2 = some (w, false, s))
    (f : ℤ → Bool) (m : ℕ)
    (hf : ∀ i : ℤ, -(m : ℤ) < i → i ≤ 0 → f i = true) :
    runM (s, f) m = some (s, fun i => if 0 < i ∧ i ≤ (m : ℤ) then w else f (i - (m : ℤ))) := by
  induction m with
  | zero =>
    change some (s, f) = _
    congr 1
    congr 1
    funext i
    have hnot : ¬ (0 < i ∧ i ≤ ((0 : ℕ) : ℤ)) := by omega
    rw [if_neg hnot]
    simp
  | succ m ih =>
    have hih := ih (fun i him hi0 => hf i (by omega) hi0)
    change (runM (s, f) m).bind stepM = _
    rw [hih, Option.bind_some]
    apply stepM_eq (cur := true) (bit := w) (right := false)
    · have hnot : ¬ ((0 : ℤ) < 0 ∧ (0 : ℤ) ≤ (m : ℤ)) := by omega
      simp only [hnot, ↓reduceIte, Int.zero_sub]
      exact hf (-(m : ℤ)) (by omega) (by omega)
    · simpa using hM
    · intro i
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : i + -1 = 0
      · have h2 : 0 < i ∧ i ≤ ((m + 1 : ℕ) : ℤ) := by omega
        rw [if_pos h1, if_pos h2]
      · by_cases h2 : 0 < i + -1 ∧ i + -1 ≤ (m : ℤ)
        · have h3 : 0 < i ∧ i ≤ ((m + 1 : ℕ) : ℤ) := by omega
          rw [if_neg h1, if_pos h2, if_pos h3]
        · have h3 : ¬ (0 < i ∧ i ≤ ((m + 1 : ℕ) : ℤ)) := by omega
          rw [if_neg h1, if_neg h2, if_neg h3]
          congr 1
          omega

private def invTape (d k r j : ℕ) (i : ℤ) : Bool :=
  decide ((-(j : ℤ) ≤ i ∧ i ≤ -1) ∨
    ((d : ℤ) - (j : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ)) ∨
    ((d : ℤ) + (k : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1 + (r : ℤ) - (j : ℤ)))

lemma iter_step (d k r j : ℕ) (hd : 1 ≤ d) (hr : d ≤ r) (hj : j < d) :
    runM ((1 : Fin 18), invTape d k r j) (2 * d + 2 * k + 5) =
      some ((1 : Fin 18), invTape d k r (j + 1)) := by
  set D : ℤ := (d : ℤ)
  set K : ℤ := (k : ℤ)
  set R : ℤ := (r : ℤ)
  set J : ℤ := (j : ℤ)
  set a : ℕ := d - j - 1
  set A : ℤ := (a : ℤ)
  have hA : A = D - J - 1 := by omega
  let f1 : ℤ → Bool := fun i =>
    decide ((-J - 1 ≤ i ∧ i ≤ -2) ∨ (D - J - 1 ≤ i ∧ i ≤ D + K - 1) ∨
      (D + K + 1 ≤ i ∧ i ≤ D + K + R - J))
  let f2 : ℤ → Bool := fun i =>
    decide ((-D ≤ i ∧ i ≤ -D + J - 1) ∨ (-A ≤ i ∧ i ≤ K + J) ∨
      (K + J + 2 ≤ i ∧ i ≤ K + R + 1))
  let f3 : ℤ → Bool := fun i =>
    decide ((-D - 1 ≤ i ∧ i ≤ -D + J - 2) ∨ (-A - 1 ≤ i ∧ i ≤ -2) ∨
      (0 ≤ i ∧ i ≤ K + J - 1) ∨ (K + J + 1 ≤ i ∧ i ≤ K + R))
  let f4 : ℤ → Bool := fun i =>
    decide ((-D - K - J - 1 ≤ i ∧ i ≤ -D - K - 2) ∨ (-D - K ≤ i ∧ i ≤ -K - J - 2) ∨
      (-K - J ≤ i ∧ i ≤ -1) ∨ (1 ≤ i ∧ i ≤ R - J))
  let f5 : ℤ → Bool := fun i =>
    decide ((-D - K - J - 2 ≤ i ∧ i ≤ -D - K - 3) ∨ (-D - K - 1 ≤ i ∧ i ≤ -K - J - 3) ∨
      (-K - J - 1 ≤ i ∧ i ≤ R - J - 1))
  let f6 : ℤ → Bool := fun i =>
    decide ((-D - K - J - 1 ≤ i ∧ i ≤ -D - K - 2) ∨ (-D - K ≤ i ∧ i ≤ -K - J - 2) ∨
      (-K - J ≤ i ∧ i ≤ 0) ∨ (2 ≤ i ∧ i ≤ R - J))
  let f7 : ℤ → Bool := fun i =>
    decide ((-D ≤ i ∧ i ≤ -D + J - 1) ∨ (-A ≤ i ∧ i ≤ -1) ∨
      (1 ≤ i ∧ i ≤ K + J + 1) ∨ (K + J + 3 ≤ i ∧ i ≤ K + R + 1))
  let f8 : ℤ → Bool := fun i =>
    decide ((-D + 1 ≤ i ∧ i ≤ -D + J) ∨ (-A + 1 ≤ i ∧ i ≤ K + J + 2) ∨
      (K + J + 4 ≤ i ∧ i ≤ K + R + 2))
  let f9 : ℤ → Bool := fun i =>
    decide ((-J ≤ i ∧ i ≤ -1) ∨ (D - J ≤ i ∧ i ≤ D + K + 1) ∨
      (D + K + 3 ≤ i ∧ i ≤ D + K + 1 + R - J))
  have p1 : stepM ((1 : Fin 18), invTape d k r j) = some ((2 : Fin 18), f1) := by
    apply stepM_eq (cur := false) (bit := false) (right := true)
    · simp only [invTape, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [invTape, f1, ↓reduceIte]
      by_cases hi : i + 1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; right; omega
  have p2 : runM ((2 : Fin 18), f1) a = some ((2 : Fin 18), f2) := by
    rw [scan_right_zero (2 : Fin 18) true rfl f1 a (fun i hi0 hia => by
      simp only [f1, decide_eq_false_iff_not]; omega)]
    congr 1
    congr 1
    funext i
    simp only [f1, f2]
    by_cases hmid : -(a : ℤ) ≤ i ∧ i < 0
    · rw [if_pos hmid]; symm; simp only [decide_eq_true_eq]; right; left; omega
    · rw [if_neg hmid]; simp only [decide_eq_decide]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; omega
  have p3 : stepM ((2 : Fin 18), f2) = some ((3 : Fin 18), f3) := by
    apply stepM_eq (cur := true) (bit := false) (right := true)
    · simp only [f2, decide_eq_true_eq]; right; left; omega
    · rfl
    · intro i
      simp only [f2, f3, ↓reduceIte]
      by_cases hi : i + 1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · by_cases hlt : i + 1 ≤ -1
            · right; left; omega
            · right; right; left; omega
          · right; right; right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; left; omega
          · right; right; omega
  have p4 : runM ((3 : Fin 18), f3) (k + j) = some ((3 : Fin 18), f4) := by
    rw [scan_right_one_keep (3 : Fin 18) rfl f3 (k + j) (fun i hi0 hikj => by
      simp only [f3, decide_eq_true_eq]; right; right; left; omega)]
    congr 1
    congr 1
    funext i
    simp only [f3, f4, decide_eq_decide]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; omega
      · right; left; omega
      · right; right; left; omega
      · right; right; right; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; omega
      · right; left; omega
      · right; right; left; omega
      · right; right; right; omega
  have p5 : stepM ((3 : Fin 18), f4) = some ((4 : Fin 18), f5) := by
    apply stepM_eq (cur := false) (bit := true) (right := true)
    · simp only [f4, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f4, f5, ↓reduceIte]
      by_cases hi : i + 1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; right; right; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; right; omega
          · right; right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · by_cases hlt : i + 1 ≤ -1
            · right; right; left; omega
            · right; right; right; omega
  have p6 : stepM ((4 : Fin 18), f5) = some ((5 : Fin 18), f6) := by
    apply stepM_eq (cur := true) (bit := false) (right := false)
    · simp only [f5, decide_eq_true_eq]; right; right; omega
    · rfl
    · intro i
      simp only [f5, f6, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i + -1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · by_cases hle : i ≤ 0
            · right; right; left; omega
            · right; right; right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; right; omega
          · right; right; omega
  have p7 : runM ((5 : Fin 18), f6) (k + j + 1) = some ((5 : Fin 18), f7) := by
    rw [scan_left_one (5 : Fin 18) true rfl f6 (k + j + 1) (fun i hi1 hi2 => by
      simp only [f6, decide_eq_true_eq]; right; right; left; omega)]
    congr 1
    congr 1
    funext i
    simp only [f6, f7]
    by_cases hmid : 0 < i ∧ i ≤ ((k + j + 1 : ℕ) : ℤ)
    · rw [if_pos hmid]; symm; simp only [decide_eq_true_eq]; right; right; left; omega
    · rw [if_neg hmid]; simp only [decide_eq_decide]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega
  have p8 : stepM ((5 : Fin 18), f7) = some ((6 : Fin 18), f8) := by
    apply stepM_eq (cur := false) (bit := true) (right := false)
    · simp only [f7, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f7, f8, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i + -1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; right; left; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; left; omega
          · right; right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · by_cases hlt : i + -1 ≤ -1
            · right; left; omega
            · right; right; left; omega
          · right; right; right; omega
  have p9 : runM ((6 : Fin 18), f8) a = some ((6 : Fin 18), f9) := by
    rw [scan_left_one (6 : Fin 18) false rfl f8 a (fun i hi1 hi2 => by
      simp only [f8, decide_eq_true_eq]; right; left; omega)]
    congr 1
    congr 1
    funext i
    simp only [f8, f9]
    by_cases hmid : 0 < i ∧ i ≤ (a : ℤ)
    · rw [if_pos hmid]; symm; simp only [decide_eq_false_iff_not]; omega
    · rw [if_neg hmid]; simp only [decide_eq_decide]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; left; omega
        · right; right; omega
  have p10 : stepM ((6 : Fin 18), f9) = some ((1 : Fin 18), invTape d k r (j + 1)) := by
    apply stepM_eq (cur := false) (bit := true) (right := true)
    · simp only [f9, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [f9, invTape, ↓reduceIte]
      by_cases hi : i + 1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; left; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; left; omega
          · right; right; omega
  have r1 : runM ((1 : Fin 18), invTape d k r j) (1 + a) = some ((2 : Fin 18), f2) := by
    rw [runM_add _ _ 1 a p1, p2]
  have r2 : runM ((1 : Fin 18), invTape d k r j) (1 + a + 1) = some ((3 : Fin 18), f3) := by
    rw [runM_add _ _ (1 + a) 1 r1]; exact p3
  have r3 : runM ((1 : Fin 18), invTape d k r j) (1 + a + 1 + (k + j)) = some ((3 : Fin 18), f4) := by
    rw [runM_add _ _ (1 + a + 1) (k + j) r2, p4]
  have r4 : runM ((1 : Fin 18), invTape d k r j) (1 + a + 1 + (k + j) + 1) = some ((4 : Fin 18), f5) := by
    rw [runM_add _ _ _ 1 r3]; exact p5
  have r5 : runM ((1 : Fin 18), invTape d k r j) (1 + a + 1 + (k + j) + 1 + 1) = some ((5 : Fin 18), f6) := by
    rw [runM_add _ _ _ 1 r4]; exact p6
  have r6 : runM ((1 : Fin 18), invTape d k r j) (1 + a + 1 + (k + j) + 1 + 1 + (k + j + 1)) =
      some ((5 : Fin 18), f7) := by
    rw [runM_add _ _ _ (k + j + 1) r5, p7]
  have r7 : runM ((1 : Fin 18), invTape d k r j) (1 + a + 1 + (k + j) + 1 + 1 + (k + j + 1) + 1) =
      some ((6 : Fin 18), f8) := by
    rw [runM_add _ _ _ 1 r6]; exact p8
  have r8 : runM ((1 : Fin 18), invTape d k r j) (1 + a + 1 + (k + j) + 1 + 1 + (k + j + 1) + 1 + a) =
      some ((6 : Fin 18), f9) := by
    rw [runM_add _ _ _ a r7, p9]
  have r9 : runM ((1 : Fin 18), invTape d k r j) (1 + a + 1 + (k + j) + 1 + 1 + (k + j + 1) + 1 + a + 1) =
      some ((1 : Fin 18), invTape d k r (j + 1)) := by
    rw [runM_add _ _ _ 1 r8]; exact p10
  have ht : 2 * d + 2 * k + 5 = 1 + a + 1 + (k + j) + 1 + 1 + (k + j + 1) + 1 + a + 1 := by omega
  rw [ht]
  exact r9

lemma iter_loop (d k r m : ℕ) (hd : 1 ≤ d) (hr : d ≤ r) (hm : m ≤ d) :
    runM ((1 : Fin 18), invTape d k r 0) (m * (2 * d + 2 * k + 5)) =
      some ((1 : Fin 18), invTape d k r m) := by
  induction m with
  | zero => simp [runM]
  | succ m ih =>
    have hih := ih (by omega)
    have ht : (m + 1) * (2 * d + 2 * k + 5) = m * (2 * d + 2 * k + 5) + (2 * d + 2 * k + 5) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [ht, runM_add _ _ _ _ hih]
    exact iter_step d k r m hd hr (by omega)

lemma final_reset (d k r : ℕ) (hd : 1 ≤ d) (hr : d ≤ r) :
    runM ((1 : Fin 18), invTape d k r d) (d + 2) =
      some ((1 : Fin 18), fun i : ℤ =>
        decide (((d : ℤ) ≤ i ∧ i ≤ (d : ℤ) + ((k + d : ℕ) : ℤ)) ∨
          ((d : ℤ) + ((k + d : ℕ) : ℤ) + 2 ≤ i ∧
            i ≤ (d : ℤ) + ((k + d : ℕ) : ℤ) + 1 + ((r - d : ℕ) : ℤ)))) := by
  set D : ℤ := (d : ℤ)
  set K : ℤ := (k : ℤ)
  set R : ℤ := (r : ℤ)
  let g1 : ℤ → Bool := fun i =>
    decide ((-D + 1 ≤ i ∧ i ≤ D + K + 1) ∨ (D + K + 3 ≤ i ∧ i ≤ D + K + 2 + R - D))
  let g2 : ℤ → Bool := fun i =>
    decide ((D + 1 ≤ i ∧ i ≤ 2 * D + K + 1) ∨ (2 * D + K + 3 ≤ i ∧ i ≤ 2 * D + K + 2 + R - D))
  have s1 : stepM ((1 : Fin 18), invTape d k r d) = some ((7 : Fin 18), g1) := by
    apply stepM_eq (cur := true) (bit := true) (right := false)
    · simp only [invTape, decide_eq_true_eq]; right; left; omega
    · rfl
    · intro i
      simp only [invTape, g1, Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i + -1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_true_eq]; left; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · left; omega
          · right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · by_cases hlt : i + -1 ≤ -1
            · left; omega
            · right; left; omega
          · right; right; omega
  have s2 : runM ((7 : Fin 18), g1) d = some ((7 : Fin 18), g2) := by
    rw [scan_left_one (7 : Fin 18) false rfl g1 d (fun i hi1 hi2 => by
      simp only [g1, decide_eq_true_eq]; left; omega)]
    congr 1
    congr 1
    funext i
    simp only [g1, g2]
    by_cases hmid : 0 < i ∧ i ≤ (d : ℤ)
    · rw [if_pos hmid]; symm; simp only [decide_eq_false_iff_not]; omega
    · rw [if_neg hmid]; simp only [decide_eq_decide]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; omega
        · right; omega
  have s3 : stepM ((7 : Fin 18), g2) =
      some ((1 : Fin 18), fun i : ℤ =>
        decide ((D ≤ i ∧ i ≤ D + ((k + d : ℕ) : ℤ)) ∨
          (D + ((k + d : ℕ) : ℤ) + 2 ≤ i ∧
            i ≤ D + ((k + d : ℕ) : ℤ) + 1 + ((r - d : ℕ) : ℤ)))) := by
    apply stepM_eq (cur := false) (bit := false) (right := true)
    · simp only [g2, decide_eq_false_iff_not]; omega
    · rfl
    · intro i
      simp only [g2, ↓reduceIte]
      by_cases hi : i + 1 = 0
      · simp only [hi, ↓reduceIte]; symm; simp only [decide_eq_false_iff_not]; omega
      · simp only [hi, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; omega
          · right; omega
  have r1 : runM ((1 : Fin 18), invTape d k r d) (1 + d) = some ((7 : Fin 18), g2) := by
    rw [runM_add _ _ 1 d s1, s2]
  have ht : d + 2 = 1 + d + 1 := by omega
  rw [ht, runM_add _ _ (1 + d) 1 r1]
  exact s3

lemma quotient_step (d k r : ℕ) (hd : 1 ≤ d) (hr : d ≤ r) :
    runM
      ((1 : Fin 18), fun i : ℤ =>
        decide (((d : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ)) ∨
          ((d : ℤ) + (k : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1 + (r : ℤ))))
      (2 * d ^ 2 + 2 * d * k + 6 * d + 2) =
    some ((1 : Fin 18), fun i : ℤ =>
      decide (((d : ℤ) ≤ i ∧ i ≤ (d : ℤ) + ((k + d : ℕ) : ℤ)) ∨
        ((d : ℤ) + ((k + d : ℕ) : ℤ) + 2 ≤ i ∧
          i ≤ (d : ℤ) + ((k + d : ℕ) : ℤ) + 1 + ((r - d : ℕ) : ℤ)))) := by
  have hinit : (fun i : ℤ =>
      decide (((d : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ)) ∨
        ((d : ℤ) + (k : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1 + (r : ℤ)))) = invTape d k r 0 := by
    funext i
    simp only [invTape, decide_eq_decide]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · right; left; omega
      · right; right; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · omega
      · left; omega
      · right; omega
  rw [hinit]
  have ht : 2 * d ^ 2 + 2 * d * k + 6 * d + 2 = d * (2 * d + 2 * k + 5) + (d + 2) := by
    have hsq : d ^ 2 = d * d := Nat.pow_two d
    rw [hsq]
    have h1 : d * (2 * d + 2 * k + 5) = 2 * (d * d) + 2 * (d * k) + 5 * d := by
      simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]
    have h2 : 2 * d * k = 2 * (d * k) := Nat.mul_assoc 2 d k
    omega
  rw [ht, runM_add _ _ _ (d + 2) (iter_loop d k r d hd hr (le_refl d))]
  exact final_reset d k r hd hr




theorem quotientStep11 (d k r : ℕ) (hd : 1 ≤ d) (hr : d ≤ r) :
    runM
      ((1 : Fin 18), fun i : ℤ =>
        decide (((d : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ)) ∨
          ((d : ℤ) + (k : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1 + (r : ℤ))))
      (2 * d ^ 2 + 2 * d * k + 6 * d + 2) =
    some ((1 : Fin 18), fun i : ℤ =>
      decide (((d : ℤ) ≤ i ∧ i ≤ (d : ℤ) + ((k + d : ℕ) : ℤ)) ∨
        ((d : ℤ) + ((k + d : ℕ) : ℤ) + 2 ≤ i ∧
          i ≤ (d : ℤ) + ((k + d : ℤ) + 1) + ((r - d : ℕ) : ℤ)))) := by
  exact quotient_step d k r hd hr

def invTape11 (d k r j : ℕ) : ℤ → Bool := fun i =>
  decide ((-(j : ℤ) ≤ i ∧ i ≤ -1) ∨
    ((d : ℤ) - (j : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ)) ∨
    ((d : ℤ) + (k : ℤ) + 2 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1 + (r : ℤ) - (j : ℤ)))
lemma one_round_safe11 (m d k r j : ℕ) (hm : d + k + 1 + r = m) (hjd : j < d) (hjr : j < r) :
    SafeRun11 (-(m : ℤ)) 2
      ((1 : Fin 18), invTape11 d k r j) ((1 - (m : ℤ)) + (j : ℤ))
      (2 * d + 2 * k + 5)
      ((1 : Fin 18), invTape11 d k r (j + 1)) ((1 - (m : ℤ)) + (j : ℤ) + 1) := by
  have p1 : SafeRun11 (-(m : ℤ)) 2 (1, invTape11 d k r j) ((1 - (m : ℤ)) + (j : ℤ)) 1
      (2, fun i => decide ((-(j : ℤ) - 1 ≤ i ∧ i ≤ -2) ∨
        ((d : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) - 1) ∨
        ((d : ℤ) + (k : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) - (j : ℤ))))
      ((1 - (m : ℤ)) + (j : ℤ) + 1) := by
    refine safe11_cast (safe11_step_R (-(m : ℤ)) 2 1 (invTape11 d k r j) ((1 - (m : ℤ)) + (j : ℤ)) false false 2
      (by decide) (by omega) (by omega) (by simp [invTape11]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [invTape11]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t1 : ℤ → Bool := fun i => decide ((-(j : ℤ) - 1 ≤ i ∧ i ≤ -2) ∨
    ((d : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) - 1) ∨
    ((d : ℤ) + (k : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) - (j : ℤ)))
  have p2 : SafeRun11 (-(m : ℤ)) 2 (2, t1) ((1 - (m : ℤ)) + (j : ℤ) + 1) (d - j - 1)
      (2, fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 1) ∨
        (-((d - j - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (0 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ)) ∨
        ((k : ℤ) + (j : ℤ) + 2 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1)))
      ((1 - (m : ℤ)) + (d : ℤ)) := by
    refine safe11_cast (safe11_scan_right (-(m : ℤ)) 2 2 false true t1 ((1 - (m : ℤ)) + (j : ℤ) + 1) (d - j - 1)
      (by decide) (by omega) (by omega) (by decide) (by intro i hi1 hi2; simp [t1]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t1]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t2 : ℤ → Bool := fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 1) ∨
    (-((d - j - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (0 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ)) ∨
    ((k : ℤ) + (j : ℤ) + 2 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1))
  have p3 : SafeRun11 (-(m : ℤ)) 2 (2, t2) ((1 - (m : ℤ)) + (d : ℤ)) 1
      (3, fun i => decide ((-(d : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 2) ∨
        (-((d - j : ℕ) : ℤ) ≤ i ∧ i ≤ -2) ∨
        (0 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) - 1) ∨
        ((k : ℤ) + (j : ℤ) + 1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ))))
      ((1 - (m : ℤ)) + (d : ℤ) + 1) := by
    refine safe11_cast (safe11_step_R (-(m : ℤ)) 2 2 t2 ((1 - (m : ℤ)) + (d : ℤ)) true false 3
      (by decide) (by omega) (by omega) (by simp [t2]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t2]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t3 : ℤ → Bool := fun i => decide ((-(d : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 2) ∨
    (-((d - j : ℕ) : ℤ) ≤ i ∧ i ≤ -2) ∨
    (0 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) - 1) ∨
    ((k : ℤ) + (j : ℤ) + 1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ)))
  have p4 : SafeRun11 (-(m : ℤ)) 2 (3, t3) ((1 - (m : ℤ)) + (d : ℤ) + 1) (k + j)
      (3, fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
        (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 2) ∨
        (-((k + j : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (1 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ))))
      ((1 - (m : ℤ)) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 1) := by
    refine safe11_cast (safe11_scan_right (-(m : ℤ)) 2 3 true true t3 ((1 - (m : ℤ)) + (d : ℤ) + 1) (k + j)
      (by decide) (by omega) (by omega) (by decide) (by intro i hi1 hi2; simp [t3]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t3]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t4 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
    (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 2) ∨
    (-((k + j : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (1 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ)))
  have p5 : SafeRun11 (-(m : ℤ)) 2 (3, t4) ((1 - (m : ℤ)) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 1) 1
      (4, fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 2 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 3) ∨
        (-(d : ℤ) - (k : ℤ) - 1 ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 3) ∨
        (-((k + j + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (0 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ) - 1)))
      ((1 - (m : ℤ)) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 2) := by
    refine safe11_cast (safe11_step_R (-(m : ℤ)) 2 3 t4 ((1 - (m : ℤ)) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 1) false true 4
      (by decide) (by omega) (by omega) (by simp [t4]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t4]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t5 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 2 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 3) ∨
    (-(d : ℤ) - (k : ℤ) - 1 ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 3) ∨
    (-((k + j + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (0 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ) - 1))
  have p6 : SafeRun11 (-(m : ℤ)) 2 (4, t5) ((1 - (m : ℤ)) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 2) 1
      (5, fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
        (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 2) ∨
        (-((k + j : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∨
        (2 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ))))
      ((1 - (m : ℤ)) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 1) := by
    refine safe11_cast (safe11_step_L (-(m : ℤ)) 2 4 t5 ((1 - (m : ℤ)) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 2) true false 5
      (by decide) (by omega) (by omega) (by simp [t5]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t5]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t6 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (j : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
    (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (j : ℤ) - 2) ∨
    (-((k + j : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∨
    (2 ≤ i ∧ i ≤ (r : ℤ) - (j : ℤ)))
  have p7 : SafeRun11 (-(m : ℤ)) 2 (5, t6) ((1 - (m : ℤ)) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 1) (k + j + 1)
      (5, fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 1) ∨
        (-((d - j - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (1 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) + 1) ∨
        ((k : ℤ) + (j : ℤ) + 3 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1)))
      ((1 - (m : ℤ)) + (d : ℤ)) := by
    refine safe11_cast (safe11_scan_left (-(m : ℤ)) 2 5 true true t6 ((1 - (m : ℤ)) + (d : ℤ) + (k : ℤ) + (j : ℤ) + 1) (k + j + 1)
      (by decide) (by omega) (by omega) (by decide) (by intro i hi1 hi2; simp [t6]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t6]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t7 : ℤ → Bool := fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ) - 1) ∨
    (-((d - j - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (1 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) + 1) ∨
    ((k : ℤ) + (j : ℤ) + 3 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1))
  have p8 : SafeRun11 (-(m : ℤ)) 2 (5, t7) ((1 - (m : ℤ)) + (d : ℤ)) 1
      (6, fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ)) ∨
        (-((d - j - 2 : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∧ 1 ≤ d - j - 1 ∨
        (1 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) + 2) ∨
        ((k : ℤ) + (j : ℤ) + 4 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 2)))
      ((1 - (m : ℤ)) + (d : ℤ) - 1) := by
    refine safe11_cast (safe11_step_L (-(m : ℤ)) 2 5 t7 ((1 - (m : ℤ)) + (d : ℤ)) false true 6
      (by decide) (by omega) (by omega) (by simp [t7]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t7]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t8 : ℤ → Bool := fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ -(d : ℤ) + (j : ℤ)) ∨
    (-((d - j - 2 : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∧ 1 ≤ d - j - 1 ∨
    (1 ≤ i ∧ i ≤ (k : ℤ) + (j : ℤ) + 2) ∨
    ((k : ℤ) + (j : ℤ) + 4 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 2))
  have p9 : SafeRun11 (-(m : ℤ)) 2 (6, t8) ((1 - (m : ℤ)) + (d : ℤ) - 1) (d - j - 1)
      (6, fun i => decide ((-(j : ℤ) ≤ i ∧ i ≤ -1) ∨
        ((d : ℤ) - (j : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1) ∨
        ((d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) - (j : ℤ) + 1)))
      ((1 - (m : ℤ)) + (j : ℤ)) := by
    refine safe11_cast (safe11_scan_left (-(m : ℤ)) 2 6 true false t8 ((1 - (m : ℤ)) + (d : ℤ) - 1) (d - j - 1)
      (by decide) (by omega) (by omega) (by decide) (by intro i hi1 hi2; simp [t8]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t8]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t9 : ℤ → Bool := fun i => decide ((-(j : ℤ) ≤ i ∧ i ≤ -1) ∨
    ((d : ℤ) - (j : ℤ) ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1) ∨
    ((d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + (r : ℤ) - (j : ℤ) + 1))
  have p10 : SafeRun11 (-(m : ℤ)) 2 (6, t9) ((1 - (m : ℤ)) + (j : ℤ)) 1
      (1, invTape11 d k r (j + 1)) ((1 - (m : ℤ)) + (j : ℤ) + 1) := by
    refine safe11_cast (safe11_step_R (-(m : ℤ)) 2 6 t9 ((1 - (m : ℤ)) + (j : ℤ)) false true 1
      (by decide) (by omega) (by omega) (by simp [t9]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t9, invTape11]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  exact safe11_cast (safe11_trans (safe11_trans (safe11_trans (safe11_trans (safe11_trans
    (safe11_trans (safe11_trans (safe11_trans (safe11_trans p1 p2) p3) p4) p5) p6) p7) p8) p9) p10)
    (by omega) rfl rfl

lemma loop_rounds_safe11 (m d k r j : ℕ) (hm : d + k + 1 + r = m)
    (hjd : j ≤ d) (hjr : j ≤ r) :
    SafeRun11 (-(m : ℤ)) 2
      ((1 : Fin 18), invTape11 d k r 0) (1 - (m : ℤ))
      (j * (2 * d + 2 * k + 5))
      ((1 : Fin 18), invTape11 d k r j) (1 - (m : ℤ) + (j : ℤ)) := by
  induction j with
  | zero =>
      exact safe11_cast (safe11_zero _ _ _ _) (by omega) rfl (by omega)
  | succ u ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := one_round_safe11 m d k r u hm (by omega) (by omega)
      exact safe11_cast (safe11_trans h1 h2) (by ring) rfl (by omega)

lemma rewind_safe11 (m d k r : ℕ) (hm : d + k + 1 + r = m) (hd : 1 ≤ d) (hr : d ≤ r) :
    SafeRun11 (-(m : ℤ)) 2
      ((1 : Fin 18), invTape11 d k r d) ((1 - (m : ℤ)) + (d : ℤ))
      (d + 2)
      ((1 : Fin 18), invTape11 d (k + d) (r - d) 0) (1 - (m : ℤ)) := by
  have p1 : SafeRun11 (-(m : ℤ)) 2 (1, invTape11 d k r d) ((1 - (m : ℤ)) + (d : ℤ)) 1
      (7, fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1) ∨
        ((d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 2 + ((r - d : ℕ) : ℤ))))
      ((1 - (m : ℤ)) + (d : ℤ) - 1) := by
    refine safe11_cast (safe11_step_L (-(m : ℤ)) 2 1 (invTape11 d k r d) ((1 - (m : ℤ)) + (d : ℤ)) true true 7
      (by decide) (by omega) (by omega) (by simp [invTape11]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [invTape11]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t1 : ℤ → Bool := fun i => decide ((-(d : ℤ) + 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 1) ∨
    ((d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) + 2 + ((r - d : ℕ) : ℤ)))
  have p2 : SafeRun11 (-(m : ℤ)) 2 (7, t1) ((1 - (m : ℤ)) + (d : ℤ) - 1) d
      (7, fun i => decide (((d : ℤ) + 1 ≤ i ∧ i ≤ 2 * (d : ℤ) + (k : ℤ) + 1) ∨
        (2 * (d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ 2 * (d : ℤ) + (k : ℤ) + 2 + ((r - d : ℕ) : ℤ))))
      (-(m : ℤ)) := by
    refine safe11_cast (safe11_scan_left (-(m : ℤ)) 2 7 true false t1 ((1 - (m : ℤ)) + (d : ℤ) - 1) d
      (by decide) (by omega) (by omega) (by decide) (by intro i hi1 hi2; simp [t1]; omega)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t1]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  set t2 : ℤ → Bool := fun i => decide (((d : ℤ) + 1 ≤ i ∧ i ≤ 2 * (d : ℤ) + (k : ℤ) + 1) ∨
    (2 * (d : ℤ) + (k : ℤ) + 3 ≤ i ∧ i ≤ 2 * (d : ℤ) + (k : ℤ) + 2 + ((r - d : ℕ) : ℤ)))
  have p3 : SafeRun11 (-(m : ℤ)) 2 (7, t2) (-(m : ℤ)) 1
      (1, invTape11 d (k + d) (r - d) 0) (1 - (m : ℤ)) := by
    refine safe11_cast (safe11_step_R (-(m : ℤ)) 2 7 t2 (-(m : ℤ)) false false 1
      (by decide) (by omega) (by omega) (by simp [t2]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext; · rfl
    · funext i; dsimp only [t2, invTape11]; split_ifs
      · simp; omega
      · apply decide_eq_decide.mpr; omega
  exact safe11_cast (safe11_trans (safe11_trans p1 p2) p3) (by omega) rfl (by omega)

lemma reduce_to_rem_safe11 (m d : ℕ) (hd : 1 ≤ d) :
    ∀ (r k : ℕ), d + k + 1 + r = m →
      ∃ (k' r' t : ℕ),
        r' < d ∧ d + k' + 1 + r' = m ∧ Nat.mod r' d = Nat.mod r d ∧
        SafeRun11 (-(m : ℤ)) 2 ((1 : Fin 18), invTape11 d k r 0) (1 - (m : ℤ))
          t ((1 : Fin 18), invTape11 d k' r' 0) (1 - (m : ℤ)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
      intro k hm
      by_cases hr : r < d
      · exact ⟨k, r, 0, hr, hm, rfl, safe11_zero _ _ _ _⟩
      · have hdr : d ≤ r := by omega
        have h1 := loop_rounds_safe11 m d k r d hm le_rfl hdr
        have h2 := rewind_safe11 m d k r hm hd hdr
        have hstep := safe11_trans h1 h2
        obtain ⟨k', r', t2, hr', hm', hmod, hrun⟩ := ih (r - d) (by omega) (k + d) (by omega)
        refine ⟨k', r', _, hr', hm', ?_, safe11_trans hstep hrun⟩
        have hrm : Nat.mod (r - d) d = Nat.mod r d := by
          have hreq : r = (r - d) + d := by omega
          conv_rhs => rw [hreq]
          exact (Nat.add_mod_right (r - d) d).symm
        omega

def state8Tape11 (d k r : ℕ) : ℤ → Bool := fun i => decide (
  ((-(d : ℤ) + 1 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ)) ∨
    ((-((d - r - 2 : ℕ) : ℤ) ≤ i ∧ i ≤ 0) ∧ 1 ≤ d - r - 1) ∨
    (2 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 2)))

lemma rem_to_state8_safe11 (m d k r : ℕ) (hm : d + k + 1 + r = m)
    (hd : 1 ≤ d) (hr : r < d) :
    ∃ t : ℕ, 0 < t ∧
      SafeRun11 (-(m : ℤ)) 2
        ((1 : Fin 18), invTape11 d k r r) (1 - (m : ℤ) + (r : ℤ))
        t ((8 : Fin 18), state8Tape11 d k r) ((d : ℤ) - (m : ℤ)) := by
  have p1 : SafeRun11 (-(m : ℤ)) 2 (1, invTape11 d k r r)
      (1 - (m : ℤ) + (r : ℤ)) 1
      (2, fun i => decide ((-(r : ℤ) - 1 ≤ i ∧ i ≤ -2) ∨
        ((d : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) - 1)))
      (2 - (m : ℤ) + (r : ℤ)) := by
    refine safe11_cast (safe11_step_R (-(m : ℤ)) 2 1 (invTape11 d k r r)
      (1 - (m : ℤ) + (r : ℤ)) false false 2 (by decide) (by omega) (by omega)
      (by simp [invTape11]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · funext i
      dsimp only [invTape11]
      split_ifs <;> first
      | (apply decide_eq_decide.mpr; omega)
      | (symm; apply decide_eq_false; omega)
      | omega
      | omega
  set t1 : ℤ → Bool := fun i => decide ((-(r : ℤ) - 1 ≤ i ∧ i ≤ -2) ∨
    ((d : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ (d : ℤ) + (k : ℤ) - 1))
  have p2 : SafeRun11 (-(m : ℤ)) 2 (2, t1) (2 - (m : ℤ) + (r : ℤ))
      (d - r - 1)
      (2, fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
        (-((d - r - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (0 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ))))
      (1 - (m : ℤ) + (d : ℤ)) := by
    refine safe11_cast (safe11_scan_right (-(m : ℤ)) 2 2 false true t1
      (2 - (m : ℤ) + (r : ℤ)) (d - r - 1) (by decide) (by omega) (by omega)
      (by decide) (by intro i hi1 hi2; simp [t1]; omega)) rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · funext i
      dsimp only [t1]
      split_ifs <;> first
      | (apply decide_eq_decide.mpr; omega)
      | (symm; apply decide_eq_false; omega)
      | omega
      | (symm; apply decide_eq_true; omega)
  set t2 : ℤ → Bool := fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
    (-((d - r - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (0 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ)))
  have p3 : SafeRun11 (-(m : ℤ)) 2 (2, t2) (1 - (m : ℤ) + (d : ℤ)) 1
      (3, fun i => decide ((-(d : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 2) ∨
        (-((d - r : ℕ) : ℤ) ≤ i ∧ i ≤ -2) ∨
        (0 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) - 1)))
      (2 - (m : ℤ) + (d : ℤ)) := by
    refine safe11_cast (safe11_step_R (-(m : ℤ)) 2 2 t2
      (1 - (m : ℤ) + (d : ℤ)) true false 3 (by decide) (by omega) (by omega)
      (by simp [t2]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · funext i
      dsimp only [t2]
      split_ifs <;> first
      | (apply decide_eq_decide.mpr; omega)
      | (symm; apply decide_eq_false; omega)
      | omega
      | (symm; apply decide_eq_true; omega)
  set t3 : ℤ → Bool := fun i => decide ((-(d : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 2) ∨
    (-((d - r : ℕ) : ℤ) ≤ i ∧ i ≤ -2) ∨
    (0 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) - 1))
  have p4 : SafeRun11 (-(m : ℤ)) 2 (3, t3) (2 - (m : ℤ) + (d : ℤ))
      (k + r)
      (3, fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
        (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 2) ∨
        (-((k + r : ℕ) : ℤ) ≤ i ∧ i ≤ -1)))
      1 := by
    refine safe11_cast (safe11_scan_right (-(m : ℤ)) 2 3 true true t3
      (2 - (m : ℤ) + (d : ℤ)) (k + r) (by decide) (by omega) (by omega)
      (by decide) (by intro i hi1 hi2; simp [t3]; omega)) rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · funext i
      dsimp only [t3]
      split_ifs <;> first
      | (apply decide_eq_decide.mpr; omega)
      | (symm; apply decide_eq_false; omega)
      | omega
      | (symm; apply decide_eq_true; omega)
  set t4 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
    (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 2) ∨
    (-((k + r : ℕ) : ℤ) ≤ i ∧ i ≤ -1))
  have p5 : SafeRun11 (-(m : ℤ)) 2 (3, t4) 1 1
      (4, fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 2 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 3) ∨
        (-(d : ℤ) - (k : ℤ) - 1 ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 3) ∨
        (-((k + r + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1)))
      2 := by
    refine safe11_cast (safe11_step_R (-(m : ℤ)) 2 3 t4 1 false true 4
      (by decide) (by omega) (by omega) (by simp [t4]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · funext i
      dsimp only [t4]
      split_ifs <;> first
      | (apply decide_eq_decide.mpr; omega)
      | (symm; apply decide_eq_false; omega)
      | (symm; apply decide_eq_true; omega)
  set t5 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 2 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 3) ∨
    (-(d : ℤ) - (k : ℤ) - 1 ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 3) ∨
    (-((k + r + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1))
  have p6 : SafeRun11 (-(m : ℤ)) 2 (4, t5) 2 1
      (0, fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
        (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 2) ∨
        (-((k + r : ℕ) : ℤ) ≤ i ∧ i ≤ 0)))
      1 := by
    refine safe11_cast (safe11_step_L (-(m : ℤ)) 2 4 t5 2 false false 0
      (by decide) (by omega) (by omega) (by simp [t5]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · funext i
      dsimp only [t5]
      split_ifs <;> first
      | (apply decide_eq_decide.mpr; omega)
      | (symm; apply decide_eq_false; omega)
      | omega
      | (symm; apply decide_eq_true; omega)
  set t6 : ℤ → Bool := fun i => decide ((-(d : ℤ) - (k : ℤ) - (r : ℤ) - 1 ≤ i ∧ i ≤ -(d : ℤ) - (k : ℤ) - 2) ∨
    (-(d : ℤ) - (k : ℤ) ≤ i ∧ i ≤ -(k : ℤ) - (r : ℤ) - 2) ∨
    (-((k + r : ℕ) : ℤ) ≤ i ∧ i ≤ 0))
  have p7 : SafeRun11 (-(m : ℤ)) 2 (0, t6) 1 (k + r + 1)
      (0, fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
        (-((d - r - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
        (1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1)))
      (1 - (m : ℤ) + (d : ℤ)) := by
    refine safe11_cast (safe11_scan_left (-(m : ℤ)) 2 0 true true t6 1 (k + r + 1)
      (by decide) (by omega) (by omega) (by decide)
      (by intro i hi1 hi2; simp [t6]; omega)) rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · funext i
      dsimp only [t6]
      split_ifs <;> first
      | (apply decide_eq_decide.mpr; omega)
      | (symm; apply decide_eq_false; omega)
      | (symm; apply decide_eq_true; omega)
      | (symm; apply decide_eq_true; omega)
  set t7 : ℤ → Bool := fun i => decide ((-(d : ℤ) ≤ i ∧ i ≤ -(d : ℤ) + (r : ℤ) - 1) ∨
    (-((d - r - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) ∨
    (1 ≤ i ∧ i ≤ (k : ℤ) + (r : ℤ) + 1))
  have p8 : SafeRun11 (-(m : ℤ)) 2 (0, t7) (1 - (m : ℤ) + (d : ℤ)) 1
      (8, state8Tape11 d k r) ((d : ℤ) - (m : ℤ)) := by
    refine safe11_cast (safe11_step_L (-(m : ℤ)) 2 0 t7
      (1 - (m : ℤ) + (d : ℤ)) false false 8
      (by decide) (by omega) (by omega) (by simp [t7]; omega) (by decide)) rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · funext i
      dsimp only [t7, state8Tape11]
      split_ifs <;> first
      | (apply decide_eq_decide.mpr; omega)
      | (symm; apply decide_eq_false; omega)
      | omega
      | omega
  have h12 := safe11_trans p1 p2
  have h123 := safe11_trans h12 p3
  have h1234 := safe11_trans h123 p4
  have h12345 := safe11_trans h1234 p5
  have h123456 := safe11_trans h12345 p6
  have h1234567 := safe11_trans h123456 p7
  have htotal := safe11_trans h1234567 p8
  refine ⟨1 + (d - r - 1) + 1 + (k + r) + 1 + 1 + (k + r + 1) + 1, by omega, ?_⟩
  exact safe11_cast htotal (by omega) rfl (by omega)

lemma state8_div_safe11 (m d k r : ℕ) (hreq : r + 1 = d)
    (hm : d + k + 1 + r = m) :
    SafeRun11 (-(m : ℤ)) 2
      ((8 : Fin 18), state8Tape11 d k r) ((d : ℤ) - (m : ℤ))
      3
      ((11 : Fin 18), fun i : ℤ => decide (2 - (d : ℤ) ≤ i ∧ i ≤ (m : ℤ) + 2 - (d : ℤ)))
      ((d : ℤ) - (m : ℤ) - 1) := by
  have hbit0 : state8Tape11 d k r 0 = false := by
    simp [state8Tape11, hreq]
    omega
  have hbit1 : state8Tape11 d k r 1 = false := by
    simp [state8Tape11, hreq]
    omega
  let f1 : ℤ → Bool := fun i =>
    if i + 1 = 0 then true else state8Tape11 d k r (i + 1)
  have p1 : SafeRun11 (-(m : ℤ)) 2 (8, state8Tape11 d k r)
      ((d : ℤ) - (m : ℤ)) 1 (10, f1)
      ((d : ℤ) - (m : ℤ) + 1) := by
    refine safe11_cast (safe11_step_R (-(m : ℤ)) 2 8 (state8Tape11 d k r)
      ((d : ℤ) - (m : ℤ)) false true 10 (by decide) (by omega) (by omega)
      hbit0 (by simp [M_prim11_ZH])) rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · rfl
  have hf10 : f1 0 = false := by
    simp [f1, hbit1]
  let f2 : ℤ → Bool := fun i => if i - 1 = 0 then true else f1 (i - 1)
  have p2 : SafeRun11 (-(m : ℤ)) 2 (10, f1)
      ((d : ℤ) - (m : ℤ) + 1) 1 (10, f2)
      ((d : ℤ) - (m : ℤ)) := by
    refine safe11_cast (safe11_step_L (-(m : ℤ)) 2 10 f1
      ((d : ℤ) - (m : ℤ) + 1) false true 10 (by decide) (by omega) (by omega)
      hf10 (by simp [M_prim11_ZH])) rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · rfl
  have hf20 : f2 0 = true := by
    simp [f2, f1]
  let f3 : ℤ → Bool := fun i => if i - 1 = 0 then true else f2 (i - 1)
  have p3 : SafeRun11 (-(m : ℤ)) 2 (10, f2)
      ((d : ℤ) - (m : ℤ)) 1 (11, f3)
      ((d : ℤ) - (m : ℤ) - 1) := by
    refine safe11_cast (safe11_step_L (-(m : ℤ)) 2 10 f2
      ((d : ℤ) - (m : ℤ)) true true 11 (by decide) (by omega) (by omega)
      hf20 (by simp [M_prim11_ZH])) rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · rfl
  have htape : f3 = fun i : ℤ =>
      decide (2 - (d : ℤ) ≤ i ∧ i ≤ (m : ℤ) + 2 - (d : ℤ)) := by
    funext i
    dsimp only [f3, f2, f1, state8Tape11]
    split_ifs <;> first
      | (apply decide_eq_decide.mpr; omega)
      | (symm; apply decide_eq_true; omega)
  refine safe11_cast (safe11_trans (safe11_trans p1 p2) p3) (by omega) ?_ rfl
  exact Prod.ext rfl htape

lemma state8_ndiv_safe11 (m d k r : ℕ) (hd : 1 ≤ d)
    (hndiv : r + 1 < d) (hm : d + k + 1 + r = m) :
    ∃ t : ℕ, 0 < t ∧
      SafeRun11 (-(m : ℤ)) 2
        ((8 : Fin 18), state8Tape11 d k r) ((d : ℤ) - (m : ℤ))
        t (canonC11 m (d - 1)) (1 - (m : ℤ)) := by
  let n : ℕ := d - r - 2
  have hn : n + r + 2 = d := by
    dsimp [n]
    omega
  have hbit0 : state8Tape11 d k r 0 = true := by
    unfold state8Tape11
    apply decide_eq_true
    omega
  let f1 : ℤ → Bool := fun i =>
    if i - 1 = 0 then true else state8Tape11 d k r (i - 1)
  have p1 : SafeRun11 (-(m : ℤ)) 2 (8, state8Tape11 d k r)
      ((d : ℤ) - (m : ℤ)) 1 (9, f1)
      ((d : ℤ) - (m : ℤ) - 1) := by
    refine safe11_cast (safe11_step_L (-(m : ℤ)) 2 8 (state8Tape11 d k r)
      ((d : ℤ) - (m : ℤ)) true true 9 (by decide) (by omega) (by omega)
      hbit0 (by simp [M_prim11_ZH])) rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · rfl
  let f2 : ℤ → Bool := fun i =>
    if 0 < i ∧ i ≤ (n : ℤ) then false else f1 (i - (n : ℤ))
  have hscan : SafeRun11 (-(m : ℤ)) 2 (9, f1)
      ((d : ℤ) - (m : ℤ) - 1) n (9, f2)
      ((d : ℤ) - (m : ℤ) - 1 - (n : ℤ)) := by
    refine safe11_cast (safe11_scan_left (-(m : ℤ)) 2 9 true false f1
      ((d : ℤ) - (m : ℤ) - 1) n (by decide) (by omega) (by omega) (by decide)
      (by
        intro i hi1 hi2
        dsimp [f1, state8Tape11]
        split_ifs <;> first | rfl | (apply decide_eq_true; omega) | omega)
      )
      rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · funext i
      rfl
  have hzero : f2 0 = false := by
    dsimp [f2, f1, state8Tape11]
    split_ifs <;> first | rfl | (apply decide_eq_false; omega) | omega
  let f3 : ℤ → Bool := fun i => if i - 1 = 0 then false else f2 (i - 1)
  have p2 : SafeRun11 (-(m : ℤ)) 2 (9, f2)
      ((d : ℤ) - (m : ℤ) - 1 - (n : ℤ)) 1 (7, f3)
      ((d : ℤ) - (m : ℤ) - 2 - (n : ℤ)) := by
    refine safe11_cast (safe11_step_L (-(m : ℤ)) 2 9 f2
      ((d : ℤ) - (m : ℤ) - 1 - (n : ℤ)) false false 7 (by decide) (by omega) (by omega)
      hzero (by simp [M_prim11_ZH])) rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · rfl
  let f4 : ℤ → Bool := fun i =>
    if 0 < i ∧ i ≤ (r : ℤ) then false else f3 (i - (r : ℤ))
  have hscan2 : SafeRun11 (-(m : ℤ)) 2 (7, f3)
      ((d : ℤ) - (m : ℤ) - 2 - (n : ℤ)) r (7, f4)
      ((d : ℤ) - (m : ℤ) - 2 - (n : ℤ) - (r : ℤ)) := by
    refine safe11_cast (safe11_scan_left (-(m : ℤ)) 2 7 true false f3
      ((d : ℤ) - (m : ℤ) - 2 - (n : ℤ)) r (by decide) (by omega) (by omega) (by decide)
      (by
        intro i hi1 hi2
        dsimp [f3, f2, f1, state8Tape11]
        split_ifs <;> first | rfl | (apply decide_eq_true; omega) | omega)
      )
      rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · funext i
      rfl
  have hzero2 : f4 0 = false := by
    dsimp [f4, f3, f2, f1, state8Tape11]
    split_ifs <;> first | rfl | (apply decide_eq_false; omega) | omega
  let f5 : ℤ → Bool := fun i => if i + 1 = 0 then false else f4 (i + 1)
  have p3 : SafeRun11 (-(m : ℤ)) 2 (7, f4)
      ((d : ℤ) - (m : ℤ) - 2 - (n : ℤ) - (r : ℤ)) 1 (1, f5)
      (1 - (m : ℤ)) := by
    refine safe11_cast (safe11_step_R (-(m : ℤ)) 2 7 f4
      ((d : ℤ) - (m : ℤ) - 2 - (n : ℤ) - (r : ℤ)) false false 1
      (by decide) (by omega) (by omega) hzero2 (by simp [M_prim11_ZH])) rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · rfl
  have htape : f5 = (canonC11 m (d - 1)).2 := by
    funext i
    dsimp only [f5, f4, f3, f2, f1, state8Tape11, canonC11]
    split_ifs <;> first
      | (apply decide_eq_decide.mpr; omega)
      | (symm; apply decide_eq_false; omega)
      | (symm; apply decide_eq_true; omega)
  have htotal := safe11_trans (safe11_trans (safe11_trans p1 hscan) p2)
    (safe11_trans hscan2 p3)
  refine ⟨1 + n + 1 + r + 1, by omega, ?_⟩
  refine safe11_cast htotal (by omega) ?_ (by omega)
  apply Prod.ext
  · rfl
  · exact htape

lemma divisor_round_safe11 (m d : ℕ) (hd : 1 ≤ d) (hdm : d < m) :
    (¬ (d ∣ m) → ∃ t : ℕ, 0 < t ∧
      SafeRun11 (-(m : ℤ)) 2 (canonC11 m d) (1 - (m : ℤ)) t
        (canonC11 m (d - 1)) (1 - (m : ℤ))) ∧
    (d ∣ m → ∃ t : ℕ, 0 < t ∧
      SafeRun11 (-(m : ℤ)) 2 (canonC11 m d) (1 - (m : ℤ)) t
        ((11 : Fin 18), fun i : ℤ => decide (2 - (d : ℤ) ≤ i ∧
          i ≤ (m : ℤ) + 2 - (d : ℤ)))
        ((d : ℤ) - (m : ℤ) - 1)) := by
  have hinit : canonC11 m d =
      ((1 : Fin 18), invTape11 d 0 (m - d - 1) 0) := by
    apply Prod.ext
    · rfl
    · funext i
      dsimp only [canonC11, invTape11]
      apply decide_eq_decide.mpr
      omega
  obtain ⟨k', r', t1, hr', hm_eq, hmod, hred⟩ :=
    reduce_to_rem_safe11 m d hd (m - d - 1) 0 (by omega)
  have hloop := loop_rounds_safe11 m d k' r' r' hm_eq (by omega) le_rfl
  obtain ⟨t3, ht3, h8⟩ := rem_to_state8_safe11 m d k' r' hm_eq hd hr'
  have hto8 := safe11_trans (safe11_trans hred hloop) h8
  have hdiv_iff : d ∣ m ↔ r' + 1 = d := by
    have hm1 : m = (m - d - 1) + 1 + d := by omega
    have hmod_r' : r' = Nat.mod (m - d - 1) d := by
      rw [← hmod]
      exact (Nat.mod_eq_of_lt hr').symm
    have hmod_add_one :
        Nat.mod (m - d - 1 + 1) d = Nat.mod (r' + 1) d := by
      calc
        Nat.mod (m - d - 1 + 1) d =
            Nat.mod (Nat.mod (m - d - 1) d + Nat.mod 1 d) d :=
          Nat.add_mod (m - d - 1) 1 d
        _ = Nat.mod (r' + Nat.mod 1 d) d :=
          congrArg (fun n : ℕ => Nat.mod n d)
            (congrArg (fun n : ℕ => n + Nat.mod 1 d) hmod_r'.symm)
        _ = Nat.mod (Nat.mod r' d + Nat.mod 1 d) d :=
          congrArg (fun n : ℕ => Nat.mod n d)
            (congrArg (fun n : ℕ => n + Nat.mod 1 d)
              (Nat.mod_eq_of_lt hr').symm)
        _ = Nat.mod (r' + 1) d := (Nat.add_mod r' 1 d).symm
    have hmod_m : Nat.mod m d = Nat.mod (r' + 1) d := by
      calc
        Nat.mod m d = Nat.mod (m - d - 1 + 1 + d) d :=
          congrArg (fun n : ℕ => Nat.mod n d) hm1
        _ = Nat.mod (m - d - 1 + 1) d :=
          Nat.add_mod_right (m - d - 1 + 1) d
        _ = Nat.mod (r' + 1) d := hmod_add_one
    constructor
    · intro hdvd
      have hmod_zero : Nat.mod (r' + 1) d = 0 := by
        calc
          Nat.mod (r' + 1) d = Nat.mod m d := hmod_m.symm
          _ = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
      by_contra hne
      have hlt : r' + 1 < d := by omega
      have hzero : r' + 1 = 0 := by
        calc
          r' + 1 = Nat.mod (r' + 1) d := (Nat.mod_eq_of_lt hlt).symm
          _ = 0 := hmod_zero
      omega
    · intro heq
      apply Nat.dvd_iff_mod_eq_zero.mpr
      calc
        Nat.mod m d = Nat.mod (r' + 1) d := hmod_m
        _ = Nat.mod d d := by rw [heq]
        _ = 0 := Nat.mod_self d
  constructor
  · intro hndiv
    have hlt : r' + 1 < d := by
      have hne : r' + 1 ≠ d := mt hdiv_iff.mpr hndiv
      omega
    obtain ⟨t4, ht4, hend⟩ := state8_ndiv_safe11 m d k' r' hd hlt hm_eq
    refine ⟨t1 + r' * (2 * d + 2 * k' + 5) + t3 + t4, by omega, ?_⟩
    have hto8' : SafeRun11 (-(m : ℤ)) 2 (canonC11 m d)
        (1 - (m : ℤ)) (t1 + r' * (2 * d + 2 * k' + 5) + t3)
        ((8 : Fin 18), state8Tape11 d k' r') ((d : ℤ) - (m : ℤ)) := by
      simpa only [hinit] using hto8
    exact safe11_trans hto8' hend
  · intro hdiv
    have heq : r' + 1 = d := hdiv_iff.mp hdiv
    have hend := state8_div_safe11 m d k' r' heq hm_eq
    refine ⟨t1 + r' * (2 * d + 2 * k' + 5) + t3 + 3, by omega, ?_⟩
    have hto8' : SafeRun11 (-(m : ℤ)) 2 (canonC11 m d)
        (1 - (m : ℤ)) (t1 + r' * (2 * d + 2 * k' + 5) + t3)
        ((8 : Fin 18), state8Tape11 d k' r') ((d : ℤ) - (m : ℤ)) := by
      simpa only [hinit] using hto8
    exact safe11_trans hto8' hend

lemma descend_safe11 (m : ℕ) (hm : 2 ≤ m) :
    ∀ c : ℕ, 1 ≤ c → c < m →
      (∀ k : ℕ, c < k → k < m → ¬ (k ∣ m)) →
      ∃ (d t : ℕ),
        0 < t ∧ 1 ≤ d ∧ d ≤ c ∧ d ∣ m ∧
        (∀ k : ℕ, d < k → k < m → ¬ (k ∣ m)) ∧
        SafeRun11 (-(m : ℤ)) 2 (canonC11 m c) (1 - (m : ℤ)) t
          ((11 : Fin 18), fun i : ℤ => decide (2 - (d : ℤ) ≤ i ∧
            i ≤ (m : ℤ) + 2 - (d : ℤ)))
          ((d : ℤ) - (m : ℤ) - 1) := by
  intro c
  induction c with
  | zero =>
      intro hc
      omega
  | succ u ih =>
      intro hc hcm hmax
      by_cases hdiv : (u + 1) ∣ m
      · obtain ⟨t, ht, hrun⟩ :=
          (divisor_round_safe11 m (u + 1) hc hcm).2 hdiv
        exact ⟨u + 1, t, ht, hc, le_rfl, hdiv, hmax, hrun⟩
      · have hu1 : 1 ≤ u := by
          by_contra hu0
          have heq : u + 1 = 1 := by omega
          rw [heq] at hdiv
          exact hdiv (one_dvd m)
        obtain ⟨t1, ht1, hstep⟩ :=
          (divisor_round_safe11 m (u + 1) hc hcm).1 hdiv
        have hmax' : ∀ k : ℕ, u < k → k < m → ¬ (k ∣ m) := by
          intro k hk1 hk2
          by_cases hkeq : k = u + 1
          · subst k
            exact hdiv
          · exact hmax k (by omega) hk2
        obtain ⟨d, t2, ht2, hd1, hdu, hdvd, hdmax, hrest⟩ :=
          ih hu1 (by omega) hmax'
        have hstep' :
            SafeRun11 (-(m : ℤ)) 2 (canonC11 m (u + 1)) (1 - (m : ℤ))
              t1 (canonC11 m u) (1 - (m : ℤ)) := hstep
        exact ⟨d, t1 + t2, by omega, hd1, by omega, hdvd, hdmax,
          safe11_trans hstep' hrest⟩

lemma M_prim11_ZH_inactive (s : Fin 18) (hs : 11 ≤ s.1) :
    M_prim11_ZH s = (none, none) := by
  have h0 : s.1 ≠ 0 := by omega
  have h1 : s.1 ≠ 1 := by omega
  have h2 : s.1 ≠ 2 := by omega
  have h3 : s.1 ≠ 3 := by omega
  have h4 : s.1 ≠ 4 := by omega
  have h5 : s.1 ≠ 5 := by omega
  have h6 : s.1 ≠ 6 := by omega
  have h7 : s.1 ≠ 7 := by omega
  have h8 : s.1 ≠ 8 := by omega
  have h9 : s.1 ≠ 9 := by omega
  have h10 : s.1 ≠ 10 := by omega
  simp [M_prim11_ZH, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

lemma M_prim11_ZH_exit_row :
    M_prim11_ZH (11 : Fin 18) = (none, none) := by
  exact M_prim11_ZH_inactive 11 (by decide)

lemma M_prim11_ZH_cleanup_step_zero (f : ℤ → Bool) (pos : ℤ) (hf : f 0 = false) :
    stepPos M_prim11_ZH ((10, f), pos) =
      some ((10, fun i : ℤ => if i - 1 = 0 then true else f (i - 1)), pos - 1) := by
  simp [stepPos, M_prim11_ZH, hf, sub_eq_add_neg]

lemma M_prim11_ZH_cleanup_step_one (f : ℤ → Bool) (pos : ℤ) (hf : f 0 = true) :
    stepPos M_prim11_ZH ((10, f), pos) =
      some ((11, fun i : ℤ => if i - 1 = 0 then true else f (i - 1)), pos - 1) := by
  simp [stepPos, M_prim11_ZH, hf, sub_eq_add_neg]

lemma cleanupTape_left_comp (k : ℕ) (f : ℤ → Bool) :
    cleanupTape k (fun i : ℤ => if i - 1 = 0 then true else f (i - 1)) =
      cleanupTape (k + 1) f := by
  rfl

theorem cleanup_sweep (k : ℕ) (f : ℤ → Bool) (pos : ℤ)
    (hzero : ∀ j : ℕ, j < k → f (-(j : ℤ)) = false)
    (hone : f (-(k : ℤ)) = true) :
    runPos M_prim11_ZH ((10, f), pos) (k + 1) =
      some ((11, cleanupTape k f), pos - ((k : ℤ) + 1)) := by
  induction k generalizing f pos with
  | zero =>
      have h0 : f 0 = true := by simpa using hone
      simp [runPos, cleanupTape, stepPos, M_prim11_ZH, h0, sub_eq_add_neg]
  | succ k ih =>
      have h0 : f 0 = false := hzero 0 (by omega)
      let f₁ : ℤ → Bool := fun i => if i - 1 = 0 then true else f (i - 1)
      have hfirst := M_prim11_ZH_cleanup_step_zero f pos h0
      have hz₁ : ∀ j : ℕ, j < k → f₁ (-(j : ℤ)) = false := by
        intro j hj
        have hj' : j + 1 < k + 1 := by omega
        have h := hzero (j + 1) hj'
        have harg : -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
        by_cases hneq : -(j : ℤ) - 1 = 0
        · omega
        · have hval : f (-(j : ℤ) - 1) = false := by rw [harg]; exact h
          simp [f₁, hneq, hval]
      have ho₁ : f₁ (-(k : ℤ)) = true := by
        have harg : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
        by_cases hneq : -(k : ℤ) - 1 = 0
        · simp [f₁, hneq]
        · have hval : f (-(k : ℤ) - 1) = true := by rw [harg]; exact hone
          simp [f₁, hneq, hval]
      have hrest := ih f₁ (pos - 1) hz₁ ho₁
      have htime : k + 1 + 1 = 1 + (k + 1) := by omega
      have hfirstRun : runPos M_prim11_ZH ((10, f), pos) 1 =
          some ((10, f₁), pos - 1) := by
        simpa [runPos, f₁] using hfirst
      rw [htime, runPos_add, hfirstRun]
      simp only [Option.bind_some]
      rw [hrest]
      apply congrArg some
      apply Prod.ext
      · apply Prod.ext
        · rfl
        · change cleanupTape k (fun i : ℤ => if i - 1 = 0 then true else f (i - 1)) =
              cleanupTape (k + 1) f
          rfl
      · push_cast
        omega

end Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux

theorem Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole :
    ∀ (k : ℕ) (f : ℤ → Bool) (pos : ℤ),
      (∀ j : ℕ, j < k → f (-(j : ℤ)) = false) →
      f (-(k : ℤ)) = true →
      Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.runPos
        Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.M_prim11_ZH
        ((10, f), pos) (k + 1) =
        some ((11, Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.cleanupTape k f),
          pos - ((k : ℤ) + 1)) := by
  intro k f pos hzero hone
  exact Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.cleanup_sweep
    k f pos hzero hone

theorem Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHoleCompleteCorrectness :
    ∀ m : ℕ, 2 ≤ m →
      ∃ (d t : ℕ),
        0 < t ∧ 1 ≤ d ∧ d < m ∧ d ∣ m ∧
        (∀ k : ℕ, d < k → k < m → ¬ (k ∣ m)) ∧
        (Nat.Prime m ↔ d = 1) ∧
        (∀ (u : ℕ) (cfg : Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.Config)
            (pos : ℤ),
          u < t →
          Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.runPos
            Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.M_prim11_ZH
            (((8 : Fin 18), fun i : ℤ => decide (-(m : ℤ) + 2 ≤ i ∧ i ≤ 0)), (0 : ℤ)) u =
            some (cfg, pos) →
          cfg.1.1 < 11 ∧ -(m : ℤ) ≤ pos ∧ pos ≤ 2) ∧
        Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.runPos
          Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.M_prim11_ZH
          (((8 : Fin 18), fun i : ℤ => decide (-(m : ℤ) + 2 ≤ i ∧ i ≤ 0)), (0 : ℤ)) t =
          some (((11 : Fin 18), fun i : ℤ =>
            decide (2 - (d : ℤ) ≤ i ∧ i ≤ (m : ℤ) + 2 - (d : ℤ))),
            (d : ℤ) - (m : ℤ) - 1) := by
  classical
  intro m hm
  have hentryRaw :=
    Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.entryToCanon11_safe m hm
  have hentry :
      Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.SafeRun11
        (-(m : ℤ)) 2
        ((8 : Fin 18), fun i : ℤ => decide (-(m : ℤ) + 2 ≤ i ∧ i ≤ 0)) 0
        (m + 1)
        (Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.canonC11 m (m - 1))
        (1 - (m : ℤ)) := by
    refine Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.safe11_cast
      hentryRaw rfl ?_ (by omega)
    apply Prod.ext
    · rfl
    · funext i
      dsimp only [Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.canonC11]
      apply decide_eq_decide.mpr
      omega
  obtain ⟨d, t2, ht2, hd1, hdc, hdvd, hdmax, hdesc⟩ :=
    Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.descend_safe11
      m hm (m - 1) (by omega) (by omega)
      (by intro k hk1 hk2; omega)
  have hall :=
    Conjectures.Goldbach.TmEighteenPrimalityCore11ZeroHole_aux.safe11_trans
      hentry hdesc
  have hprime_iff : Nat.Prime m ↔ d = 1 := by
    constructor
    · intro hp
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
      · exact h1
      · omega
    · intro hd1eq
      rw [Nat.prime_def_lt]
      refine ⟨hm, ?_⟩
      intro k hklt hkdvd
      by_contra hkne1
      have hkgt1 : 1 < k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hkdvd
          omega
        · omega
      exact hdmax k (by omega) hklt hkdvd
  exact ⟨d, (m + 1) + t2, by omega, hd1, by omega, hdvd, hdmax,
    hprime_iff, hall.2, hall.1⟩
