import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.SecFinal

namespace SurfaceGrowthGap

open SurfaceCore SurfaceDigitLength

/-- Sum of the two coordinates other than `i`. -/
def othSum (e : Fin 3 → ℕ) (i : Fin 3) : ℕ :=
  if i = 0 then e 1 + e 2 else if i = 1 then e 0 + e 2 else e 0 + e 1

/-- Calkin-Wilf exponent vector tracking the lower-bound powers of `Ks` along a word. -/
def expVec : List (Fin 3) → (Fin 3 → ℕ)
  | [] => fun _ => 0
  | i :: w =>
    let e := expVec w
    Function.update e i (1 + othSum e i)

lemma expVec_cons_self (i : Fin 3) (w : List (Fin 3)) :
    expVec (i :: w) i = 1 + othSum (expVec w) i := by
  simp [expVec]

lemma expVec_cons_ne (i j : Fin 3) (h : j ≠ i) (w : List (Fin 3)) :
    expVec (i :: w) j = expVec w j := by
  simp [expVec, h]

lemma othSum_cons_self (i : Fin 3) (w : List (Fin 3)) :
    othSum (expVec (i :: w)) i = othSum (expVec w) i := by
  fin_cases i <;> simp [othSum, expVec]

lemma expVec_head_gt (i : Fin 3) (w : List (Fin 3)) :
    ∀ j : Fin 3, j ≠ i → expVec (i :: w) j < expVec (i :: w) i := by
  intro j hji
  rw [expVec_cons_ne i j hji, expVec_cons_self]
  fin_cases i <;> fin_cases j <;> simp [othSum] at hji ⊢ <;> omega

lemma expVec_head_pos (i : Fin 3) (w : List (Fin 3)) : 0 < expVec (i :: w) i := by
  rw [expVec_cons_self]; omega

lemma expVec_le_orb {K a b c : ℤ} {s : Fin 3 → ℤ} (hG : GrowthHyp K a b c s) :
    ∀ (w : List (Fin 3)), Reduced w → ∀ j : Fin 3,
      (Ks K a b c s) ^ (expVec w j) ≤ act K a b c w s j := by
  intro w
  induction w with
  | nil =>
    intro _ j
    change (Ks K a b c s) ^ 0 ≤ s j
    rw [pow_zero]
    exact hG.pos j
  | cons i w ih =>
    intro hred j
    have IH := ih (reduced_tail hred)
    have hinv := forward_growth K a b c s hG (i :: w) hred
    have hinvw := forward_growth K a b c s hG w (reduced_tail hred)
    have hkpos : 0 ≤ Ks K a b c s := by
      have := hG.big
      have := hG.pos 0; have := hG.pos 1; have := hG.pos 2
      simp only [Ks]; linarith
    by_cases hji : j = i
    · subst hji
      rw [expVec_cons_self]
      have hstep := (hinv.2 j w rfl).2.1
      rw [act_cons, oth_vieta] at hstep
      have h0 := IH 0; have h1 := IH 1; have h2 := IH 2
      have p0 := hinvw.1 0; have p1 := hinvw.1 1; have p2 := hinvw.1 2
      have hk0 : 0 ≤ Ks K a b c s ^ expVec w 0 := pow_nonneg hkpos _
      have hk1 : 0 ≤ Ks K a b c s ^ expVec w 1 := pow_nonneg hkpos _
      have hk2 : 0 ≤ Ks K a b c s ^ expVec w 2 := pow_nonneg hkpos _
      have hoth_le : Ks K a b c s ^ othSum (expVec w) j ≤ oth (act K a b c w s) j := by
        fin_cases j
        · change Ks K a b c s ^ (expVec w 1 + expVec w 2) ≤ act K a b c w s 1 * act K a b c w s 2
          rw [pow_add]
          exact mul_le_mul h1 h2 hk2 (by linarith)
        · change Ks K a b c s ^ (expVec w 0 + expVec w 2) ≤ act K a b c w s 0 * act K a b c w s 2
          rw [pow_add]
          exact mul_le_mul h0 h2 hk2 (by linarith)
        · change Ks K a b c s ^ (expVec w 0 + expVec w 1) ≤ act K a b c w s 0 * act K a b c w s 1
          rw [pow_add]
          exact mul_le_mul h0 h1 hk1 (by linarith)
      have hmul : Ks K a b c s * Ks K a b c s ^ othSum (expVec w) j ≤
          Ks K a b c s * oth (act K a b c w s) j :=
        mul_le_mul_of_nonneg_left hoth_le hkpos
      have hpow : Ks K a b c s ^ (1 + othSum (expVec w) j) =
          Ks K a b c s * Ks K a b c s ^ othSum (expVec w) j := by
        rw [add_comm, pow_succ, mul_comm]
      rw [hpow]
      exact hmul.trans hstep
    · rw [expVec_cons_ne i j hji, act_cons, vieta_ne K a b c i j hji]
      exact IH j

theorem expVec_injective :
    ∀ {w1 w2 : List (Fin 3)}, Reduced w1 → Reduced w2 → expVec w1 = expVec w2 → w1 = w2 := by
  intro w1
  induction w1 with
  | nil =>
    intro w2 _ _ heq
    cases w2 with
    | nil => rfl
    | cons j v =>
      have h := congrFun heq j
      have hp := expVec_head_pos j v
      have h0 : expVec [] j = 0 := rfl
      omega
  | cons i u ih =>
    intro w2 hred1 hred2 heq
    cases w2 with
    | nil =>
      have h := congrFun heq i
      have hp := expVec_head_pos i u
      have h0 : expVec [] i = 0 := rfl
      omega
    | cons j v =>
      have hij : i = j := by
        by_contra hne
        have h1 := expVec_head_gt i u j (Ne.symm hne)
        have h2 := expVec_head_gt j v i hne
        have e1 := congrFun heq i
        have e2 := congrFun heq j
        omega
      subst hij
      have hne_eq : ∀ m : Fin 3, m ≠ i → expVec u m = expVec v m := by
        intro m hm
        have := congrFun heq m
        rwa [expVec_cons_ne i m hm, expVec_cons_ne i m hm] at this
      have hi_eq : expVec u i = expVec v i := by
        cases u with
        | nil =>
          cases v with
          | nil => rfl
          | cons l v' =>
            have hli : l ≠ i := by
              have := hred2 0 (by simp)
              exact Ne.symm (by simpa using this)
            have h1 := hne_eq l hli
            have hp := expVec_head_pos l v'
            have h0 : expVec [] l = 0 := rfl
            omega
        | cons k u' =>
          have hki : k ≠ i := by
            have := hred1 0 (by simp)
            exact Ne.symm (by simpa using this)
          cases v with
          | nil =>
            have h1 := hne_eq k hki
            have hp := expVec_head_pos k u'
            have h0 : expVec [] k = 0 := rfl
            omega
          | cons l v' =>
            have hli : l ≠ i := by
              have := hred2 0 (by simp)
              exact Ne.symm (by simpa using this)
            have hkl : k = l := by
              by_contra hne
              have h1 := expVec_head_gt k u' l (Ne.symm hne)
              have h2 := expVec_head_gt l v' k hne
              have e1 := hne_eq k hki
              have e2 := hne_eq l hli
              omega
            subst hkl
            have ek := hne_eq k hki
            rw [expVec_cons_self, expVec_cons_self] at ek
            rw [← othSum_cons_self k u', ← othSum_cons_self k v'] at ek
            have hoth : othSum (expVec (k :: u')) k = othSum (expVec (k :: v')) k := by omega
            fin_cases i <;> fin_cases k
            · exact absurd rfl hki
            · have h2 : expVec (1 :: u') 2 = expVec (1 :: v') 2 := hne_eq 2 (by decide)
              change expVec (1 :: u') 0 + expVec (1 :: u') 2 = expVec (1 :: v') 0 + expVec (1 :: v') 2 at hoth
              change expVec (1 :: u') 0 = expVec (1 :: v') 0
              omega
            · have h1 : expVec (2 :: u') 1 = expVec (2 :: v') 1 := hne_eq 1 (by decide)
              change expVec (2 :: u') 0 + expVec (2 :: u') 1 = expVec (2 :: v') 0 + expVec (2 :: v') 1 at hoth
              change expVec (2 :: u') 0 = expVec (2 :: v') 0
              omega
            · have h2 : expVec (0 :: u') 2 = expVec (0 :: v') 2 := hne_eq 2 (by decide)
              change expVec (0 :: u') 1 + expVec (0 :: u') 2 = expVec (0 :: v') 1 + expVec (0 :: v') 2 at hoth
              change expVec (0 :: u') 1 = expVec (0 :: v') 1
              omega
            · exact absurd rfl hki
            · have h0 : expVec (2 :: u') 0 = expVec (2 :: v') 0 := hne_eq 0 (by decide)
              change expVec (2 :: u') 0 + expVec (2 :: u') 1 = expVec (2 :: v') 0 + expVec (2 :: v') 1 at hoth
              change expVec (2 :: u') 1 = expVec (2 :: v') 1
              omega
            · have h1 : expVec (0 :: u') 1 = expVec (0 :: v') 1 := hne_eq 1 (by decide)
              change expVec (0 :: u') 1 + expVec (0 :: u') 2 = expVec (0 :: v') 1 + expVec (0 :: v') 2 at hoth
              change expVec (0 :: u') 2 = expVec (0 :: v') 2
              omega
            · have h0 : expVec (1 :: u') 0 = expVec (1 :: v') 0 := hne_eq 0 (by decide)
              change expVec (1 :: u') 0 + expVec (1 :: u') 2 = expVec (1 :: v') 0 + expVec (1 :: v') 2 at hoth
              change expVec (1 :: u') 2 = expVec (1 :: v') 2
              omega
            · exact absurd rfl hki
      have huv : expVec u = expVec v := by
        funext m
        by_cases hm : m = i
        · rw [hm]; exact hi_eq
        · exact hne_eq m hm
      rw [ih (reduced_tail hred1) (reduced_tail hred2) huv]

theorem act_injective {K a b c : ℤ} {s : Fin 3 → ℤ} (hG : GrowthHyp K a b c s)
    (hs : ∀ j : Fin 3, s j < Ks K a b c s) :
    ∀ {w1 w2 : List (Fin 3)}, Reduced w1 → Reduced w2 →
      act K a b c w1 s = act K a b c w2 s → w1 = w2 := by
  intro w1
  induction w1 with
  | nil =>
    intro w2 _ hred2 heq
    cases w2 with
    | nil => rfl
    | cons j v =>
      have h1 := act_mem_ge hG (j :: v) hred2 j (by simp)
      have h2 : s j = act K a b c (j :: v) s j := congrFun heq j
      have h3 := hs j
      linarith
  | cons i u ih =>
    intro w2 hred1 hred2 heq
    cases w2 with
    | nil =>
      have h1 := act_mem_ge hG (i :: u) hred1 i (by simp)
      have h2 : act K a b c (i :: u) s i = s i := congrFun heq i
      have h3 := hs i
      linarith
    | cons j v =>
      have hinv1 := forward_growth K a b c s hG (i :: u) hred1
      have hinv2 := forward_growth K a b c s hG (j :: v) hred2
      have hij : i = j := by
        by_contra hne
        have h1 := (hinv1.2 i u rfl).1 j (Ne.symm hne)
        have h2 := (hinv2.2 j v rfl).1 i hne
        have e1 := congrFun heq i
        have e2 := congrFun heq j
        linarith
      subst hij
      have hstep : act K a b c u s = act K a b c v s := by
        have h := congrArg (vieta K a b c i) heq
        rwa [act_cons, act_cons, vieta_vieta, vieta_vieta] at h
      rw [ih (reduced_tail hred1) (reduced_tail hred2) hstep]

private def otherIdx1 (i : Fin 3) : Fin 3 :=
  if i = 0 then 1 else 0

private def otherIdx2 (i : Fin 3) : Fin 3 :=
  if i = 2 then 1 else 2

private lemma expVec_eq_of_others {i : Fin 3} {u v : List (Fin 3)}
    (h1 : expVec (i :: u) (otherIdx1 i) = expVec (i :: v) (otherIdx1 i))
    (h2 : expVec (i :: u) (otherIdx2 i) = expVec (i :: v) (otherIdx2 i)) :
    expVec (i :: u) = expVec (i :: v) := by
  have hoth : othSum (expVec u) i = othSum (expVec v) i := by
    fin_cases i <;> simp [othSum, otherIdx1, otherIdx2, expVec] at h1 h2 ⊢ <;> omega
  funext j
  fin_cases i <;> fin_cases j <;> simp [otherIdx1, otherIdx2, expVec] at h1 h2 hoth ⊢ <;>
    simp [othSum] at hoth ⊢ <;> omega

lemma expVec_le_bound {W : ℕ → Prop} {D : Data} (hD : D.Good W) (X : Aux D)
    {T : ℤ} (B : Big D X T) {H : ℕ} (hH : 2 ≤ H)
    {w : List (Fin 3)} (hred : Reduced w)
    (hb : ∀ j : Fin 3, orbAt D w T j ≤ T ^ X.C3 * (H : ℤ)) :
    ∀ j : Fin 3, expVec w j ≤ X.C3 + Nat.log 2 H := by
  intro j
  have hG := gh hD T
  have h1 := expVec_le_orb hG w hred j
  have hKs : T ≤ Ks (D.K.eval T) (D.a.eval T) (D.b.eval T) (D.c.eval T) (seedAt D T) := by
    rw [Ks_eq]; exact B.Ks
  have hT2 := B.T2
  have h2 : T ^ (expVec w j) ≤ T ^ X.C3 * (H : ℤ) := by
    have hpow := pow_le_pow_left₀ (by omega) hKs (expVec w j)
    exact hpow.trans (h1.trans (hb j))
  by_cases hle : expVec w j ≤ X.C3
  · omega
  · have hsplit : T ^ (expVec w j) = T ^ X.C3 * T ^ (expVec w j - X.C3) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit] at h2
    have hTC3pos : (0 : ℤ) < T ^ X.C3 := pow_pos (by omega) _
    have h3 : T ^ (expVec w j - X.C3) ≤ (H : ℤ) := le_of_mul_le_mul_left h2 hTC3pos
    have h4 : (2 : ℤ) ^ (expVec w j - X.C3) ≤ (H : ℤ) :=
      (pow_le_pow_left₀ (by norm_num) hT2 _).trans h3
    have h4N : 2 ^ (expVec w j - X.C3) ≤ H := by exact_mod_cast h4
    have hlog : expVec w j - X.C3 ≤ Nat.log 2 H := Nat.le_log_of_pow_le (by norm_num) h4N
    omega

theorem card_reduced_words_le {W : ℕ → Prop} {D : Data} (hD : D.Good W) (X : Aux D)
    {T : ℤ} (B : Big D X T) {H : ℕ} (hH : 2 ≤ H) :
    let S := {w : List (Fin 3) // Reduced w ∧ ∀ j : Fin 3, orbAt D w T j ≤ T ^ X.C3 * (H : ℤ)}
    Finite S ∧ Nat.card S ≤ 1 + 3 * (X.C3 + Nat.log 2 H + 1) ^ 2 := by
  intro S
  set L : ℕ := X.C3 + Nat.log 2 H + 1
  let encode : S → Option (Fin 3 × Fin L × Fin L) := fun ⟨w, hred, hb⟩ =>
    match w with
    | [] => none
    | i :: u =>
      some (i,
        ⟨expVec (i :: u) (otherIdx1 i), by
          have := expVec_le_bound hD X B hH hred hb (otherIdx1 i); omega⟩,
        ⟨expVec (i :: u) (otherIdx2 i), by
          have := expVec_le_bound hD X B hH hred hb (otherIdx2 i); omega⟩)
  have hinj : Function.Injective encode := by
    rintro ⟨w1, h1, b1⟩ ⟨w2, h2, b2⟩ heq
    cases w1 with
    | nil =>
      cases w2 with
      | nil => rfl
      | cons j v => simp [encode] at heq
    | cons i u =>
      cases w2 with
      | nil => simp [encode] at heq
      | cons j v =>
        simp only [encode, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at heq
        obtain ⟨rfl, ha, hb'⟩ := heq
        have hev := expVec_eq_of_others ha hb'
        exact Subtype.ext (expVec_injective h1 h2 hev)
  have : Finite S := Finite.of_injective encode hinj
  refine ⟨this, ?_⟩
  have hle := Nat.card_le_card_of_injective encode hinj
  have hcard : Nat.card (Option (Fin 3 × Fin L × Fin L)) = 1 + 3 * L ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    ring
  omega

end SurfaceGrowthGap
