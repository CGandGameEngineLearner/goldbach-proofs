import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterTrichotomy.FixedTransfer

namespace SurfaceFilterTrichotomy
noncomputable section

open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB Polynomial

private lemma nat_le_sum5 (a1 a2 a3 a4 a5 r : ℕ) :
    let s := a1 + a2 + a3 + a4 + a5 + r
    a1 ≤ s ∧ a2 ≤ s ∧ a3 ≤ s ∧ a4 ≤ s ∧ a5 ≤ s := by
  intro s; refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma constSum_five {D : Data} (X : Aux D) (T : ℤ) (e : ℕ) (t : ℤ) :
    (D.K.eval T).natAbs ≤ constSum X T e t ∧
    (D.a.eval T).natAbs ≤ constSum X T e t ∧
    (D.b.eval T).natAbs ≤ constSum X T e t ∧
    (D.c.eval T).natAbs ≤ constSum X T e t ∧
    (D.κ.eval T).natAbs ≤ constSum X T e t := by
  unfold constSum
  have h := nat_le_sum5 (D.K.eval T).natAbs (D.a.eval T).natAbs (D.b.eval T).natAbs (D.c.eval T).natAbs
    (D.κ.eval T).natAbs
    ((D.α.eval T).natAbs + (D.β.eval T).natAbs + (D.cX.eval T).natAbs + (D.cY.eval T).natAbs +
      (X.W0.eval T).natAbs + (X.We.eval T).natAbs + (X.Wx.eval T).natAbs + (X.Wy.eval T).natAbs +
      (X.Wz.eval T).natAbs + (T ^ X.d).natAbs + X.M + e + t.natAbs)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact (by
    try exact h.1
    try exact h.2.1
    try exact h.2.2.1
    try exact h.2.2.2.1
    try exact h.2.2.2.2 : _ ≤ _).trans (by omega)

private lemma constSum_K_le {D : Data} (X : Aux D) (T : ℤ) (e : ℕ) (t : ℤ) :
    (D.K.eval T).natAbs ≤ constSum X T e t := (constSum_five X T e t).1

private lemma constSum_a_le {D : Data} (X : Aux D) (T : ℤ) (e : ℕ) (t : ℤ) :
    (D.a.eval T).natAbs ≤ constSum X T e t := (constSum_five X T e t).2.1

private lemma constSum_b_le {D : Data} (X : Aux D) (T : ℤ) (e : ℕ) (t : ℤ) :
    (D.b.eval T).natAbs ≤ constSum X T e t := (constSum_five X T e t).2.2.1

private lemma constSum_c_le {D : Data} (X : Aux D) (T : ℤ) (e : ℕ) (t : ℤ) :
    (D.c.eval T).natAbs ≤ constSum X T e t := (constSum_five X T e t).2.2.2.1

private lemma constSum_κ_le {D : Data} (X : Aux D) (T : ℤ) (e : ℕ) (t : ℤ) :
    (D.κ.eval T).natAbs ≤ constSum X T e t := (constSum_five X T e t).2.2.2.2

private lemma constSum_lin_le {D : Data} (X : Aux D) (T : ℤ) (e : ℕ) (t : ℤ) (r : I) :
    ((linP D r).eval T).natAbs ≤ constSum X T e t := by
  fin_cases r
  · exact constSum_a_le X T e t
  · exact constSum_b_le X T e t
  · exact constSum_c_le X T e t

/-- Tail word parameterized by left block `a`, alternating pair `(i, j)`, repeat count `q`, right block `b`. -/
def tailWord (a : Word) (i j : I) (q : ℕ) (b : Word) : Word :=
  a ++ alt i j q ++ b

/-- Decompose any reduced word failing `Tall B (w.drop h)` into `a ++ alt i j q ++ b`. -/
lemma not_tall_decomp {w : Word} {h B : ℕ} (hw : Reduced w) (hn : ¬ Tall B (w.drop h)) :
    ∃ (a : Word) (i j : I) (q : ℕ) (b : Word),
      a.length ≤ h ∧ i ≠ j ∧ b.length ≤ B + 1 ∧ w = a ++ alt i j q ++ b := by
  rw [tall_iff] at hn
  push Not at hn
  obtain ⟨k, hk⟩ := hn
  let a := w.take h
  let v := w.drop h
  let q := (v.length - B) / 2
  let b := v.drop (2 * q)
  have hv : Reduced v := (cut_red hw h).2
  have hk' : k ∉ v.take (2 * q) := by
    have hle : 2 * q ≤ v.length - B := by unfold q; omega
    intro hm
    exact hk (List.mem_of_mem_take (by
      rw [List.take_take, min_eq_left hle]; exact hm :
      k ∈ (v.take (v.length - B)).take (2 * q)))
  obtain ⟨i, j, hij, hij'⟩ := even_alt (cut_red hv (2 * q)).1 hk' q (by simp [q]; omega)
  refine ⟨a, i, j, q, b, by simp [a], hij, by simp [b, q]; omega, ?_⟩
  rw [List.append_assoc, ← hij']
  unfold b
  rw [List.take_append_drop]
  exact (List.take_append_drop h w).symm

lemma alt_head? (i j : I) {q : ℕ} (hq : 0 < q) : (alt i j q).head? = some i := by
  cases q with
  | zero => omega
  | succ q => simp [alt]

lemma alt_getLast? (i j : I) {q : ℕ} (hq : 0 < q) : (alt i j q).getLast? = some j := by
  induction q with
  | zero => omega
  | succ q ih =>
    cases q with
    | zero => simp [alt]
    | succ q =>
      change (i :: j :: alt i j (q + 1)).getLast? = some j
      rw [List.getLast?_cons, List.getLast?_cons]
      simp [ih (by omega)]

/-- For `i ≠ j` and `q, q' ≥ 1`, `Reduced (a ++ alt i j q ++ b)` is independent of `q`. -/
lemma reduced_tailWord_iff {a b : Word} {i j : I} (hij : i ≠ j) {q q' : ℕ}
    (hq : 0 < q) (hq' : 0 < q') :
    Reduced (a ++ alt i j q ++ b) ↔ Reduced (a ++ alt i j q' ++ b) := by
  have aux : ∀ n : ℕ, 0 < n → (Reduced (a ++ alt i j n ++ b) ↔
      List.IsChain (· ≠ ·) a ∧ List.IsChain (· ≠ ·) b ∧
      (∀ x ∈ a.getLast?, x ≠ i) ∧ (∀ y ∈ b.head?, j ≠ y)) := by
    intro n hn
    rw [reduced_iff_chain, List.isChain_append, List.isChain_append, alt_head? i j hn]
    have hc : List.IsChain (· ≠ ·) (alt i j n) := alt_chain hij n
    have hlast : (a ++ alt i j n).getLast? = some j := by
      have hne : alt i j n ≠ [] := by cases n with | zero => omega | succ _ => simp [alt]
      rw [List.getLast?_append_of_ne_nil _ hne, alt_getLast? i j hn]
    rw [hlast]
    constructor
    · rintro ⟨⟨ha, -, h1⟩, hb, h2⟩
      exact ⟨ha, hb, fun x hx => h1 x hx i rfl, fun y hy => h2 j rfl y hy⟩
    · rintro ⟨ha, hb, h1, h2⟩
      exact ⟨⟨ha, hc, fun x hx y hy => by cases hy; exact h1 x hx⟩, hb,
        fun x hx y hy => by cases hx; exact h2 y hy⟩
  rw [aux q hq, aux q' hq']

/-- An alternating block in `{i, j}` fixes the third coordinate `k`. -/
lemma alt_fixes (F : E) {i j k : I} (hik : k ≠ i) (hjk : k ≠ j) (q : ℕ) (b : Word) :
    F.v (alt i j q ++ b) k = F.v b k := by
  induction q with
  | zero => simp [alt]
  | succ q ih =>
    change F.v (i :: j :: (alt i j q ++ b)) k = F.v b k
    rw [E.other F _ hik, E.other F _ hjk, ih]

/-- Elementary step bound for doubly-exponential orbit size bound on bounded suffix words `b`. -/
def stepBound {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) : ℕ :=
  2 * ((2 * S.D.K.eval (S.T b e t)).natAbs + (S.D.a.eval (S.T b e t)).natAbs +
    (S.D.b.eval (S.T b e t)).natAbs + (S.D.c.eval (S.T b e t)).natAbs +
    (seedAt S.D (S.T b e t) 0).natAbs + (seedAt S.D (S.T b e t) 1).natAbs +
    (seedAt S.D (S.T b e t) 2).natAbs + 2)

lemma orb_natAbs_le (F : E) (B : ℕ)
    (hB4 : 4 ≤ B)
    (hK : 2 * F.K.natAbs ≤ B)
    (ha : 2 * F.a.natAbs ≤ B) (hb : 2 * F.b.natAbs ≤ B) (hc : 2 * F.c.natAbs ≤ B)
    (hs : ∀ r, (F.s r).natAbs ≤ B) :
    ∀ (w : Word) (r : I), (F.v w r).natAbs ≤ B ^ (2 ^ (w.length + 1) - 1) := by
  intro w
  induction w with
  | nil =>
    intro r
    simpa [E.v, E.turn] using hs r
  | cons i w ih =>
    intro r
    have hE1 : 1 ≤ 2 ^ (w.length + 1) - 1 := by
      have : 2 ≤ 2 ^ (w.length + 1) := by
        have := Nat.one_le_pow w.length 2 (by decide)
        rw [pow_succ]; omega
      omega
    have hexp : 2 ^ (w.length + 1 + 1) - 1 = 2 * (2 ^ (w.length + 1) - 1) + 1 := by
      rw [pow_succ]; omega
    by_cases hri : r = i
    · subst hri
      change (vieta F.K F.a F.b F.c r (F.v w) r).natAbs ≤ _
      rw [vieta_self]
      have hoth : (oth (F.v w) r).natAbs ≤ (B ^ (2 ^ (w.length + 1) - 1)) ^ 2 := by
        fin_cases r
        · simpa [oth, pow_two, Int.natAbs_mul] using Nat.mul_le_mul (ih 1) (ih 2)
        · simpa [oth, pow_two, Int.natAbs_mul] using Nat.mul_le_mul (ih 0) (ih 2)
        · simpa [oth, pow_two, Int.natAbs_mul] using Nat.mul_le_mul (ih 0) (ih 1)
      have hlin : (SurfaceDigitLength.lin F.a F.b F.c r).natAbs * 2 ≤ B := by
        fin_cases r <;> simp [SurfaceDigitLength.lin] <;> omega
      have h1 : (F.K * oth (F.v w) r + SurfaceDigitLength.lin F.a F.b F.c r - F.v w r).natAbs ≤
          F.K.natAbs * (oth (F.v w) r).natAbs + (SurfaceDigitLength.lin F.a F.b F.c r).natAbs +
          (F.v w r).natAbs := by
        have ha1 := Int.natAbs_sub_le (F.K * oth (F.v w) r + SurfaceDigitLength.lin F.a F.b F.c r) (F.v w r)
        have ha2 := Int.natAbs_add_le (F.K * oth (F.v w) r) (SurfaceDigitLength.lin F.a F.b F.c r)
        rw [Int.natAbs_mul] at ha2
        omega
      set X := B ^ (2 ^ (w.length + 1) - 1)
      have hX : 4 ≤ X := hB4.trans (le_self_pow₀ (by omega) (by omega))
      have h2 : F.K.natAbs * (oth (F.v w) r).natAbs ≤ (B / 2) * X ^ 2 :=
        Nat.mul_le_mul (by omega) hoth
      have h3 : (SurfaceDigitLength.lin F.a F.b F.c r).natAbs ≤ B / 2 := by omega
      have h4 : (F.v w r).natAbs ≤ X := ih r
      have h5 : B / 2 + X ≤ (B / 2) * X ^ 2 := by
        have hB2 : 2 ≤ B / 2 := by omega
        have hXsq : 4 * X ≤ X ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right X hX
        have h1' : B / 2 + X ≤ (B / 2) * (1 + X) := by nlinarith
        have h2' : 1 + X ≤ X ^ 2 := by omega
        exact h1'.trans (Nat.mul_le_mul_left (B / 2) h2')
      have h6 : (B / 2) * X ^ 2 + (B / 2 + X) ≤ B * X ^ 2 := by
        have : B / 2 + B / 2 ≤ B := by omega
        calc (B / 2) * X ^ 2 + (B / 2 + X)
            ≤ (B / 2) * X ^ 2 + (B / 2) * X ^ 2 := Nat.add_le_add_left h5 _
          _ = (B / 2 + B / 2) * X ^ 2 := (Nat.add_mul _ _ _).symm
          _ ≤ B * X ^ 2 := Nat.mul_le_mul_right _ this
      have h7 : B * X ^ 2 = B ^ (2 ^ (w.length + 1 + 1) - 1) := by
        calc B * X ^ 2 = B ^ 1 * (B ^ (2 ^ (w.length + 1) - 1)) ^ 2 := by simp [X]
          _ = B ^ (1 + (2 ^ (w.length + 1) - 1) * 2) := by rw [← pow_mul, ← pow_add]
          _ = B ^ (2 ^ (w.length + 1 + 1) - 1) := by congr 1; omega
      simp only [List.length_cons]
      omega
    · rw [E.other F _ hri]
      exact (ih r).trans (Nat.pow_le_pow_right (by omega) (by simp only [List.length_cons]; rw [hexp]; omega))

/-- Base cost budget for fixed-tail sign stability (covers all constants and `F.v b k`). -/
def nTailBase {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) (L : Tests) : ℕ :=
  constSum S.X (S.T b e t) e t + stepBound S b e t + BAt S b e t L + 2

/-- Final `Rep` budget for fixed-tail sign stability. -/
def NTail {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) (L : Tests) : ℕ :=
  nTailBase S b e t L + 8 + 14 * hAt S b e t L + 24

/-- Monomial cap for fixed-tail sign stability. -/
def mTail {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) (L : Tests) : ℕ :=
  cap (NTail S b e t L + mass L + 4)

/-- Repeat threshold `Q0`: for `q ≥ Q0`, all positivity tests along a tail stabilize. -/
def Q0At {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) (L : Tests) : ℕ :=
  mTail S b e t L + 2

lemma suffix_bound_cap {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) (L : Tests)
    {w : Word} (hw : w.length ≤ BAt S b e t L + 1) (r : I) :
    ((env S.D (S.T b e t)).v w r).natAbs ≤ cap (nTailBase S b e t L) := by
  have hB4 : 4 ≤ stepBound S b e t := by unfold stepBound; omega
  have hK : 2 * (env S.D (S.T b e t)).K.natAbs ≤ stepBound S b e t := by
    change 2 * (S.D.K.eval (S.T b e t)).natAbs ≤ _
    have h2 : (2 : ℤ).natAbs = 2 := rfl
    unfold stepBound; rw [Int.natAbs_mul, h2]; omega
  have ha : 2 * (env S.D (S.T b e t)).a.natAbs ≤ stepBound S b e t := by
    change 2 * (S.D.a.eval (S.T b e t)).natAbs ≤ _; unfold stepBound; omega
  have hb : 2 * (env S.D (S.T b e t)).b.natAbs ≤ stepBound S b e t := by
    change 2 * (S.D.b.eval (S.T b e t)).natAbs ≤ _; unfold stepBound; omega
  have hc : 2 * (env S.D (S.T b e t)).c.natAbs ≤ stepBound S b e t := by
    change 2 * (S.D.c.eval (S.T b e t)).natAbs ≤ _; unfold stepBound; omega
  have hs : ∀ r', ((env S.D (S.T b e t)).s r').natAbs ≤ stepBound S b e t := by
    intro r'
    change (seedAt S.D (S.T b e t) r').natAbs ≤ _
    rcases (by decide : ∀ r : I, r = 0 ∨ r = 1 ∨ r = 2) r' with rfl | rfl | rfl <;> (unfold stepBound; omega)
  have h1 := orb_natAbs_le (env S.D (S.T b e t)) (stepBound S b e t) hB4 hK ha hb hc hs w r
  have h2 : (stepBound S b e t) ^ (2 ^ (w.length + 1) - 1) ≤
      (stepBound S b e t) ^ (2 ^ (BAt S b e t L + 2)) :=
    Nat.pow_le_pow_right (by omega)
      (le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (by omega)))
  have h3 : (stepBound S b e t) ^ (2 ^ (BAt S b e t L + 2)) ≤
      cap (stepBound S b e t + (BAt S b e t L + 2)) := by
    unfold cap
    calc (stepBound S b e t) ^ (2 ^ (BAt S b e t L + 2))
        ≤ (2 ^ stepBound S b e t) ^ (2 ^ (BAt S b e t L + 2)) :=
            Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (stepBound S b e t * 2 ^ (BAt S b e t L + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 ^ stepBound S b e t * 2 ^ (BAt S b e t L + 2)) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      _ = 2 ^ (2 ^ (stepBound S b e t + (BAt S b e t L + 2))) := by
            rw [← Nat.pow_add]
  have h4 : stepBound S b e t + (BAt S b e t L + 2) ≤ nTailBase S b e t L := by
    unfold nTailBase; omega
  exact (h1.trans h2).trans (h3.trans (cap_mono h4))

/-- Each Vieta reflection in a left block `a` preserves `Rep Q` with cost increase `+ 14`. -/
lemma rep_turn {D : Data} (X : Aux D) {T : ℤ} {e N : ℕ} {t : ℤ} (Q : Quad N)
    (hn : constSum X T e t ≤ N) (a : Word) {n : ℕ} (hnN : N ≤ n) {p1 p2 : Pt}
    (hp : ∀ r, Rep Q n (p1 r, p2 r)) :
    ∀ r, Rep Q (n + 14 * a.length) ((env D T).turn a p1 r, (env D T).turn a p2 r) := by
  induction a with
  | nil =>
    intro r
    simpa [E.turn, act_nil] using hp r
  | cons i a ih =>
    intro r
    have hK : Rep Q (n + 14 * a.length) (both (D.K.eval T)) :=
      Rep.base (by omega)
        (cost_const_le Q.toArgs (D.K.eval T) ((constSum_K_le X T e t).trans (by omega)))
    have hlin : Rep Q (n + 14 * a.length) (both ((linP D i).eval T)) :=
      Rep.base (by omega)
        (cost_const_le Q.toArgs ((linP D i).eval T) ((constSum_lin_le X T e t i).trans (by omega)))
    change Rep Q _ (vieta (D.K.eval T) (D.a.eval T) (D.b.eval T) (D.c.eval T) i
      ((env D T).turn a p1) r,
      vieta (D.K.eval T) (D.a.eval T) (D.b.eval T) (D.c.eval T) i
      ((env D T).turn a p2) r)
    by_cases hri : r = i
    · subst hri
      rw [vieta_self, vieta_self]
      have hoth : Rep Q (n + 14 * a.length + 4)
          (oth ((env D T).turn a p1) r, oth ((env D T).turn a p2) r) := by
        fin_cases r <;> simp only [oth, ↓reduceIte, Fin.isValue, Fin.reduceEq]
        · exact (ih 1).mul (ih 2)
        · exact (ih 0).mul (ih 2)
        · exact (ih 0).mul (ih 1)
      have h1 := (hK.mono (by omega)).mul hoth
      have h2 := h1.add (hlin.mono (by omega))
      have h3 := h2.sub ((ih r).mono (by omega))
      have h4 := h3.mono (show n + 14 * a.length + 4 + 4 + 2 + 3 ≤ n + 14 * (r :: a).length by simp; omega)
      fin_cases r <;> simpa [both, linP, SurfaceDigitLength.lin] using h4
    · rw [vieta_ne _ _ _ _ _ _ hri, vieta_ne _ _ _ _ _ _ hri]
      exact (ih r).mono (by simp)

/-- One-variable `Args.Ok` using `y` in the `t`-slot and `(y^K, y^(K^2))` in `(x, y)`. -/
lemma one_var_ok {m : ℕ} {y1 y2 : ℤ} (h1 : (m : ℤ) < y1) (h2 : (m : ℤ) < y2)
    (hy1 : 2 ≤ y1) (hy2 : 2 ≤ y2) :
    let K := 2 * m + 2
    (Args.mk (y1, y2) (y1 ^ K, y2 ^ K) (y1 ^ (K * K), y2 ^ (K * K))).Ok m := by
  intro K
  refine ⟨h1, h2, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro a b hab hpos
  by_cases hb : b = 0
  · subst hb
    have ha : 1 ≤ a := by omega
    have hlt : m + 1 < K * a := by unfold K; nlinarith
    have aux {y : ℤ} (hy : 2 ≤ y) : (y ^ (K * K)) ^ 0 * y ^ (m + 1) < (y ^ K) ^ a := by
      rw [pow_zero, one_mul, ← pow_mul]
      exact pow_lt_pow_right₀ (by omega) hlt
    exact Or.inr ⟨aux hy1, aux hy2⟩
  · have hb1 : 1 ≤ b := by omega
    have hlt : K * a + (m + 1) < K * K * b := by unfold K; nlinarith
    have aux {y : ℤ} (hy : 2 ≤ y) : (y ^ K) ^ a * y ^ (m + 1) < (y ^ (K * K)) ^ b := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact pow_lt_pow_right₀ (by omega) hlt
    exact Or.inl ⟨aux hy1, aux hy2⟩

set_option maxHeartbeats 1500000 in
/-- Fixed-tail sign stability: for `q1, q2 ≥ Q0At` with matching residues mod `modulus L`,
`test L` agrees on `tailWord a i j q1 b` and `tailWord a i j q2 b`. -/
lemma tail_via {W : ℕ → Prop} (S : SFB.Setup W) {b0 e : ℕ} {t : ℤ} {L : Tests}
    {a b : Word} {i j : I} {q1 q2 : ℕ} {p q : Pt}
    (ha : a.length ≤ hAt S b0 e t L) (hb : b.length ≤ BAt S b0 e t L + 1)
    (hij : i ≠ j) (hq1 : Q0At S b0 e t L ≤ q1) (hq2 : Q0At S b0 e t L ≤ q2)
    (hr1 : Reduced (tailWord a i j q1 b)) (hr2 : Reduced (tailWord a i j q2 b))
    (hp : link S.X (S.T b0 e t) e (tailWord a i j q1 b) p)
    (hq : link S.X (S.T b0 e t) e (tailWord a i j q2 b) q)
    (hpq : ∀ r, p r ≡ q r [ZMOD modulus L]) :
    test L (extend t p) ↔ test L (extend t q) := by
  obtain ⟨k, hik, hjk⟩ := (by decide : ∀ i j : I, i ≠ j → ∃ k : I, i ≠ k ∧ j ≠ k) i j hij
  set T := S.T b0 e t with hTdef
  set F := env S.D T
  set n0 := nTailBase S b0 e t L
  set m := mTail S b0 e t L
  set K := 2 * m + 2
  have hcs_n0 : constSum S.X T e t ≤ n0 := by
    rw [hTdef]; unfold n0 nTailBase; exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have hq1_pos : 1 ≤ q1 := by unfold Q0At at hq1; omega
  have hq2_pos : 1 ≤ q2 := by unfold Q0At at hq2; omega
  have hred1 : Reduced (alt i j q1 ++ b) :=
    tail_red (u := a) (w := alt i j q1 ++ b) (by simpa [tailWord, List.append_assoc] using hr1)
  have hred2 : Reduced (alt i j q2 ++ b) :=
    tail_red (u := a) (w := alt i j q2 ++ b) (by simpa [tailWord, List.append_assoc] using hr2)
  have halt1 : alt i j q1 ++ b = i :: (j :: (alt i j (q1 - 1) ++ b)) := by
    cases q1 with | zero => omega | succ q1' => simp [alt]
  have halt2 : alt i j q2 ++ b = i :: (j :: (alt i j (q2 - 1) ++ b)) := by
    cases q2 with | zero => omega | succ q2' => simp [alt]
  set s1 := j :: (alt i j (q1 - 1) ++ b)
  set s2 := j :: (alt i j (q2 - 1) ++ b)
  have hfg := S.env_good b0 e t
  set y1 : ℤ := F.v s1 j
  set y2 : ℤ := F.v s2 j
  set y : Z := (y1, y2)
  set d : Args := ⟨y, (y1 ^ K, y2 ^ K), (y1 ^ (K * K), y2 ^ (K * K))⟩
  have hck : F.v s1 k = F.v b k ∧ F.v s2 k = F.v b k := by
    constructor
    · change F.v (j :: (alt i j (q1 - 1) ++ b)) k = F.v b k
      rw [E.other F _ hjk.symm, alt_fixes F hik.symm hjk.symm]
    · change F.v (j :: (alt i j (q2 - 1) ++ b)) k = F.v b k
      rw [E.other F _ hjk.symm, alt_fixes F hik.symm hjk.symm]
  have hN (z : ℤ) (hz : z.natAbs ≤ constSum S.X T e t) : Cost d n0 (both z) :=
    cost_const_le d z (hz.trans hcs_n0)
  have hckC : Cost d n0 (both (F.v b k)) :=
    Cost.const d (F.v b k) (suffix_bound_cap S b0 e t L hb k)
  have hlin (r : I) : Cost d n0 (both ((linP S.D r).eval T)) :=
    hN _ (constSum_lin_le S.X T e t r)
  have hyC : Cost d n0 y := (Cost.vars d n0).1
  set r : Z := (F.v (i :: s1) i, F.v (i :: s2) i)
  set r' : Z := (F.v s1 i, F.v s2 i)
  have hr1' : Reduced (i :: s1) := by rwa [← halt1]
  have hr2' : Reduced (i :: s2) := by rwa [← halt2]
  have hS : Cost d (n0 + 8) (r + r') := by
    have h1 := (((hN (S.D.K.eval T) (constSum_K_le S.X T e t)).mul hckC).mul (hyC.mono (by omega))).add
      ((hlin i).mono (by omega))
    rw [show r + r' = both (S.D.K.eval T) * both (F.v b k) * y + both ((linP S.D i).eval T) by
      ext
      · have hr := (roots hij hik hjk S.D T s1).1
        have hk1 : orbAt S.D s1 T k = F.v b k := hck.1
        simp only [r, r', both, y, y1, Prod.fst_add, Prod.fst_mul] at hr ⊢
        change orbAt S.D (i :: s1) T i + orbAt S.D s1 T i = _
        rw [hr, hk1]; change S.D.K.eval T * (F.v s1 j * F.v b k) + _ = _; ring
      · have hr := (roots hij hik hjk S.D T s2).1
        have hk2 : orbAt S.D s2 T k = F.v b k := hck.2
        simp only [r, r', both, y, y2, Prod.snd_add, Prod.snd_mul] at hr ⊢
        change orbAt S.D (i :: s2) T i + orbAt S.D s2 T i = _
        rw [hr, hk2]; change S.D.K.eval T * (F.v s2 j * F.v b k) + _ = _; ring]
    exact h1.mono (by omega)
  have hP : Cost d (n0 + 8) (r * r') := by
    have h1 := (((hyC.mul hyC).add (hckC.mul hckC)).sub
      (((hlin j).mul hyC).add ((hlin k).mul hckC))).sub
      ((hN (S.D.κ.eval T) (constSum_κ_le S.X T e t)).mono (by omega))
    rw [show r * r' = y * y + both (F.v b k) * both (F.v b k) -
        (both ((linP S.D j).eval T) * y + both ((linP S.D k).eval T) * both (F.v b k)) -
        both (S.D.κ.eval T) by
      ext
      · have hr := (roots hij hik hjk S.D T s1).2
        have hk1 : orbAt S.D s1 T k = F.v b k := hck.1
        simp only [r, r', both, y, y1, Prod.fst_mul, Prod.fst_add, Prod.fst_sub] at hr ⊢
        change orbAt S.D (i :: s1) T i * orbAt S.D s1 T i = _
        rw [hr, hk1]; rfl
      · have hr := (roots hij hik hjk S.D T s2).2
        have hk2 : orbAt S.D s2 T k = F.v b k := hck.2
        simp only [r, r', both, y, y2, Prod.snd_mul, Prod.snd_add, Prod.snd_sub] at hr ⊢
        change orbAt S.D (i :: s2) T i * orbAt S.D s2 T i = _
        rw [hr, hk2]; rfl]
    exact h1.mono (by omega)
  let Q : Quad (n0 + 8) := ⟨d, r, r', hfg.advance hr1', hfg.advance hr2', hS, hP⟩
  have hBase (u : I) : Rep Q (n0 + 8) (F.v (alt i j q1 ++ b) u, F.v (alt i j q2 ++ b) u) := by
    rw [halt1, halt2]
    rcases (by decide : ∀ i j k u : I, i ≠ j → i ≠ k → j ≠ k → u = i ∨ u = j ∨ u = k)
      i j k u hij hik hjk with rfl | rfl | rfl
    · exact Rep.root Q
    · rw [E.other F s1 hij.symm, E.other F s2 hij.symm]
      exact Rep.base le_rfl (hyC.mono (by omega))
    · rw [E.other F s1 hik.symm, E.other F s2 hik.symm, hck.1, hck.2]
      exact Rep.base le_rfl (hckC.mono (by omega))
  have hTurn := rep_turn S.X Q (hcs_n0.trans (Nat.le_add_right n0 8)) a le_rfl hBase
  have hOrb (u : I) : Rep Q (n0 + 8 + 14 * hAt S b0 e t L)
      (orbAt S.D (tailWord a i j q1 b) T u, orbAt S.D (tailWord a i j q2 b) T u) := by
    have h1 := (hTurn u).mono (by omega : n0 + 8 + 14 * a.length ≤ n0 + 8 + 14 * hAt S b0 e t L)
    change Rep Q _ (F.v (tailWord a i j q1 b) u, F.v (tailWord a i j q2 b) u)
    simpa only [tailWord, List.append_assoc, E.app] using h1
  have hExt := rep_link_fixed (t := t) S.X Q (Nat.le_add_right _ _)
    (hcs_n0.trans ((Nat.le_add_right n0 8).trans (Nat.le_add_right _ _))) (S.size b0 e t) hOrb hp hq
  have hy_big : ∀ {q' : ℕ} {s' : Word}, Q0At S b0 e t L ≤ q' →
      s' = j :: (alt i j (q' - 1) ++ b) → Reduced s' → (m : ℤ) < F.v s' j ∧ 2 ≤ F.v s' j := by
    intro q' s' hq' hs' hrs'
    have hpow := ((hfg.inv hrs').2 j (alt i j (q' - 1) ++ b) hs').2.2
    have hlen : q' ≤ s'.length := by
      rw [hs']; simp [alt_length]; unfold Q0At at hq'; omega
    have hk2 : (2 : ℤ) ≤ F.k := by have := hfg.kbig; change 6 < F.k at this; omega
    have h2q : (2 : ℤ) ^ q' ≤ F.v s' j :=
      (pow_le_pow_right₀ (by omega) hlen).trans ((pow_le_pow_left₀ (by omega) hk2 _).trans hpow)
    have hlt : m + 2 < 2 ^ (m + 2) := Nat.lt_two_pow_self
    have hltZ : (m : ℤ) + 2 < (2 : ℤ) ^ (m + 2) := by exact_mod_cast hlt
    have hq'm : (2 : ℤ) ^ (m + 2) ≤ (2 : ℤ) ^ q' :=
      pow_le_pow_right₀ (by omega) (by unfold Q0At at hq'; exact hq')
    omega
  have hy1' := hy_big hq1 rfl (SurfaceCore.reduced_tail hr1')
  have hy2' := hy_big hq2 rfl (SurfaceCore.reduced_tail hr2')
  have hok : Q.toArgs.Ok m := one_var_ok hy1'.1 hy2'.1 hy1'.2 hy2'.2
  apply test_eq hExt hok
  intro r'
  fin_cases r'
  · exact Int.ModEq.refl t
  · exact hpq 0
  · exact hpq 1
  · exact hpq 2

/-- Pure periodicity of `q ↦ modPt M (F.v (tailWord a i j q b))` with period `1 ≤ P ≤ M ^ 3`. -/
lemma tail_period {M : ℕ} [NeZero M] (F : E) (a b : Word) (i j : I) :
    ∃ P : ℕ, 1 ≤ P ∧ P ≤ M ^ 3 ∧
      ∀ q : ℕ, modPt M (F.v (tailWord a i j (q + P) b)) = modPt M (F.v (tailWord a i j q b)) := by
  obtain ⟨P, hP0, hP1, hPloop⟩ := loop F (modPt M (F.v b)) i j 0
  refine ⟨P, by omega, by simpa using hP1, fun q => ?_⟩
  simp only [tailWord, List.append_assoc, E.mod_app, alt_add]
  rw [hPloop]

/-- Single-exponential coordinate bound along an alternating tail `alt i j n ++ b`. -/
lemma alt_single_exp (F : E) (hF : F.Good) {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (b : Word) (hb : Reduced b) :
    ∃ C0 : ℕ, 2 ≤ C0 ∧ ∀ (n : ℕ) (r : I),
      (F.v (alt i j n ++ b) r).natAbs ≤ C0 ^ (n + 1) := by
  set ck := (F.v b k).natAbs
  set M0 := (F.v b 0).natAbs + (F.v b 1).natAbs + (F.v b 2).natAbs + 2
  set L := 2 * F.K.natAbs * (ck + 1) + F.a.natAbs + F.b.natAbs + F.c.natAbs + 4
  set C0 := L * L * M0 + 2
  have hL4 : 4 ≤ L := by unfold L; omega
  have hC0 : 2 ≤ C0 := by omega
  have hLL1 : 1 ≤ L * L := Nat.mul_pos (by omega) (by omega)
  have hM0 : M0 ≤ C0 := by
    have : M0 ≤ L * L * M0 := Nat.le_mul_of_pos_left M0 hLL1
    unfold C0; omega
  have hL : L * L ≤ C0 := by
    have : L * L ≤ L * L * M0 := Nat.le_mul_of_pos_right (L * L) (by unfold M0; omega)
    unfold C0; omega
  have step1 (u : Word) (l : I) (hlk : l ≠ k) (hck_u : F.v u k = F.v b k)
      {X : ℕ} (hX1 : 1 ≤ X) (hX : ∀ r, (F.v u r).natAbs ≤ X) :
      ∀ r, (F.v (l :: u) r).natAbs ≤ L * X := by
    intro r
    by_cases hrl : r = l
    · subst hrl
      change (vieta F.K F.a F.b F.c r (F.v u) r).natAbs ≤ _
      rw [vieta_self]
      have hoth : (oth (F.v u) r).natAbs ≤ ck * X := by
        obtain ⟨m, hrm, hrk, hmk⟩ := (by decide : ∀ r k : I, r ≠ k → ∃ m : I, r ≠ m ∧ r ≠ k ∧ m ≠ k) r k hlk
        rw [E.prod (F.v u) hrm hrk hmk, Int.natAbs_mul, hck_u, mul_comm]
        exact Nat.mul_le_mul_left ck (hX m)
      have h1 := Int.natAbs_sub_le (F.K * oth (F.v u) r + SurfaceDigitLength.lin F.a F.b F.c r) (F.v u r)
      have h2 := Int.natAbs_add_le (F.K * oth (F.v u) r) (SurfaceDigitLength.lin F.a F.b F.c r)
      rw [Int.natAbs_mul] at h2
      have hlin : (SurfaceDigitLength.lin F.a F.b F.c r).natAbs ≤ F.a.natAbs + F.b.natAbs + F.c.natAbs := by
        fin_cases r <;> simp [SurfaceDigitLength.lin] <;> omega
      have h3 : F.K.natAbs * (oth (F.v u) r).natAbs ≤ F.K.natAbs * ck * X := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ hoth
      have h4 := hX r
      have h5 : F.K.natAbs * ck ≤ 2 * F.K.natAbs * (ck + 1) :=
        (Nat.mul_le_mul_right ck (by omega : F.K.natAbs ≤ 2 * F.K.natAbs)).trans
          (Nat.mul_le_mul_left (2 * F.K.natAbs) (Nat.le_succ ck))
      have h5' : F.K.natAbs * ck * X ≤ (2 * F.K.natAbs * (ck + 1)) * X :=
        Nat.mul_le_mul_right X h5
      have h6a : F.a.natAbs + F.b.natAbs + F.c.natAbs ≤ (F.a.natAbs + F.b.natAbs + F.c.natAbs) * X :=
        Nat.le_mul_of_pos_right _ hX1
      have h6 : (F.a.natAbs + F.b.natAbs + F.c.natAbs) + X ≤
          (F.a.natAbs + F.b.natAbs + F.c.natAbs + 1) * X := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_right h6a X
      have hsum : (2 * F.K.natAbs * (ck + 1)) * X + (F.a.natAbs + F.b.natAbs + F.c.natAbs + 1) * X ≤ L * X := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right X (by unfold L; omega)
      omega
    · rw [E.other F _ hrl]
      exact (hX r).trans (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨C0, hC0, fun n => ?_⟩
  induction n with
  | zero =>
    intro r
    simp only [alt, List.nil_append, zero_add, pow_one]
    have : (F.v b r).natAbs ≤ M0 := by fin_cases r <;> simp [M0] <;> omega
    exact this.trans hM0
  | succ n ih =>
    intro r
    have hX1 : 1 ≤ C0 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
    have hck_n : F.v (alt i j n ++ b) k = F.v b k := alt_fixes F hik.symm hjk.symm n b
    have hj := step1 (alt i j n ++ b) j hjk hck_n hX1 ih
    have hck_j : F.v (j :: (alt i j n ++ b)) k = F.v b k := by
      rw [E.other F _ hjk.symm, hck_n]
    have hi := step1 (j :: (alt i j n ++ b)) i hik hck_j (Nat.mul_pos (by omega) hX1) hj r
    change (F.v (i :: j :: (alt i j n ++ b)) r).natAbs ≤ C0 ^ (n + 1 + 1)
    calc (F.v (i :: j :: (alt i j n ++ b)) r).natAbs
        ≤ L * (L * C0 ^ (n + 1)) := hi
      _ = (L * L) * C0 ^ (n + 1) := by ring
      _ ≤ C0 * C0 ^ (n + 1) := Nat.mul_le_mul_right _ hL
      _ = C0 ^ (n + 1 + 1) := (pow_succ' C0 (n + 1)).symm

/-- Case 2 predicate: some bounded tail `(a, i, j, b)` is accepted at some `q ∈ [Q0, Q0 + M^3]`. -/
def case2At {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) (L : Tests) : Prop :=
  ∃ (a : Word) (i j : I) (b' : Word) (q : ℕ),
    a.length ≤ hAt S b e t L ∧ i ≠ j ∧ b'.length ≤ BAt S b e t L + 1 ∧
    Q0At S b e t L ≤ q ∧ q ≤ Q0At S b e t L + MAt S b e t L ^ 3 ∧
    Reduced (tailWord a i j q b') ∧
    S.valid e (S.T b e t) (tailWord a i j q b') ∧
    test L (extend t (point S.X (S.T b e t) e (tailWord a i j q b')))

/-- Case 1 predicate: some bounded-length word witnesses `passAt`. -/
def case1At {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) (L : Tests) : Prop :=
  ∃ w : Word, w.length ≤ hAt S b e t L + span (BAt S b e t L) (MAt S b e t L) ∧
    passAt S b e t L w

/-- If Case 1 fails, NO reduced word of ANY length satisfies `passAt`. -/
lemma not_case1_no_pass {W : ℕ → Prop} (S : SFB.Setup W) {b e : ℕ} {t : ℤ} {L : Tests}
    (h1 : ¬ case1At S b e t L) (w : Word) : ¬ passAt S b e t L w := by
  intro hw
  obtain ⟨y, _, hy, -, hlen, -⟩ := restoreAt S hw []
  exact h1 ⟨y, by simpa using hlen, hy⟩

/-- Linear upper + lower bounds when Case 1 fails and Case 2 holds. -/
lemma tail_bounds {W : ℕ → Prop} (S : SFB.Setup W) {b e : ℕ} {t : ℤ} {L : Tests}
    (h1 : ¬ case1At S b e t L) (h2 : case2At S b e t L) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∃ N : ℕ, ∀ H ≥ N,
      a * Real.log H ≤ (Nat.card (Slice (S.ok b e L t) H) : ℝ) ∧
      (Nat.card (Slice (S.ok b e L t) H) : ℝ) ≤ c * Real.log H := by
  set T := S.T b e t
  set F := env S.D T
  set M := MAt S b e t L
  have : NeZero M := ⟨(period_pos (S.size b e t) (modulus_pos L)).ne'⟩
  have hF := S.env_good b e t
  -- Upper bound: every solution in Slice H decomposes as `a ++ alt i j q ++ b'` with `q ≤ C_T + log 2 H`
  have hup : ∃ c : ℝ, 0 < c ∧ ∃ N1 : ℕ, ∀ H ≥ N1,
      (Nat.card (Slice (S.ok b e L t) H) : ℝ) ≤ c * Real.log H := by
    set h1d := hAt S b e t L
    set B1d := BAt S b e t L + 1
    set CT := Nat.log 2 (T ^ S.X.C3).natAbs + 2
    set Kfin := Nat.card (Cuts h1d × I × I × Cuts B1d)
    refine ⟨(Kfin + 1 : ℝ) * ((CT + 3 : ℝ) + 1 / Real.log 2), by positivity, 3, fun H hH => ?_⟩
    have hmap : ∀ s : Slice (S.ok b e L t) H, ∃ x : (Cuts h1d × I × I × Cuts B1d) × Fin (CT + Nat.log 2 H + 2),
        link S.X T e (tailWord x.1.1.val x.1.2.1 x.1.2.2.1 x.2.val x.1.2.2.2.val) s.1 := by
      intro s
      obtain ⟨w, hred, hlink0⟩ := sol_word S.good S.X (S.size b e t) e (s.1 0) (s.1 1) (s.1 2) s.2.1.1
      have hlink : link S.X (S.T b e t) e w s.1 := hlink0
      have hntall : ¬ Tall (BAt S b e t L) (w.drop h1d) := by
        intro htall
        apply not_case1_no_pass S h1 w
        refine ⟨hred, htall, ?_, ?_⟩
        · unfold Setup.valid; rw [hlink.eq (S.size b e t)]; exact hlink
        · rw [hlink.eq (S.size b e t)]; exact s.2.1.2
      obtain ⟨a0, i0, j0, q0, b0', ha0, hij0, hb0', hweq⟩ := not_tall_decomp hred hntall
      have hqbd : q0 < CT + Nat.log 2 H + 2 := by
        by_cases hq0 : q0 = 0
        · omega
        · cases hw' : w with
          | nil =>
            have := congrArg List.length hweq
            simp [hw', alt_length] at this
            omega
          | cons l0 u0 =>
            have hpow := ((hF.inv hred).2 l0 u0 hw').2.2
            have hlen : 2 * q0 ≤ w.length := by
              have := congrArg List.length hweq; simp [alt_length] at this; omega
            have h2k : (2 : ℤ) ≤ F.k := by have := hF.kbig; change 6 < F.k at this; omega
            have h2q : (2 : ℤ) ^ (2 * q0) ≤ F.v w l0 :=
              (pow_le_pow_right₀ (by omega) hlen).trans ((pow_le_pow_left₀ (by omega) h2k _).trans hpow)
            obtain ⟨-, horb, -⟩ := sol_bounds S.good S.X (S.size b e t) e w hred _ _ _ hlink.1 hlink.2.1 hlink.2.2
            have hzH : s.1 2 ≤ (H : ℤ) := by have := s.2.2 2; omega
            have hTpos : (0 : ℤ) ≤ T ^ S.X.C3 := pow_nonneg (by have := (S.size b e t).T2; omega) _
            have hvl : F.v w l0 ≤ T ^ S.X.C3 * (H : ℤ) :=
              (horb l0).trans (mul_le_mul_of_nonneg_left hzH hTpos)
            have hTlt : (T ^ S.X.C3).natAbs < 2 ^ CT := by
              unfold CT
              exact (Nat.lt_pow_succ_log_self (by decide) _).trans_le
                (Nat.pow_le_pow_right (by decide) (by omega))
            have hHlt : H < 2 ^ (Nat.log 2 H + 1) := Nat.lt_pow_succ_log_self (by decide) H
            have hprod : (T ^ S.X.C3).natAbs * H < 2 ^ (CT + (Nat.log 2 H + 1)) := by
              rw [pow_add]; exact Nat.mul_lt_mul'' hTlt hHlt
            have h2qN : 2 ^ (2 * q0) ≤ (T ^ S.X.C3).natAbs * H := by
              have h1' : (2 : ℤ) ^ (2 * q0) ≤ T ^ S.X.C3 * (H : ℤ) := h2q.trans hvl
              have hTnn : ((T ^ S.X.C3).natAbs : ℤ) = T ^ S.X.C3 := Int.natAbs_of_nonneg hTpos
              rw [← hTnn] at h1'
              exact_mod_cast h1'
            have hlt2 : 2 ^ (2 * q0) < 2 ^ (CT + (Nat.log 2 H + 1)) := h2qN.trans_lt hprod
            have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2
            omega
      have hlink_tw : link S.X T e (tailWord a0 i0 j0 q0 b0') s.1 := by
        simpa [tailWord, ← hweq] using hlink
      exact ⟨((⟨a0, ha0⟩, i0, j0, ⟨b0', hb0'⟩), ⟨q0, hqbd⟩), hlink_tw⟩
    choose f hf using hmap
    have hinj : Function.Injective f := by
      intro x y hxy
      have h1' := hf x
      rw [hxy] at h1'
      have h2' := hf y
      have heq := h1'.eq (S.size b e t)
      have heq' := h2'.eq (S.size b e t)
      exact Subtype.ext (heq.symm.trans heq')
    have hcard : Nat.card (Slice (S.ok b e L t) H) ≤ Kfin * (CT + Nat.log 2 H + 2) := by
      have hc := Nat.card_le_card_of_injective f hinj
      rw [Nat.card_prod] at hc
      have hfin : Nat.card (Fin (CT + Nat.log 2 H + 2)) = CT + Nat.log 2 H + 2 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      rwa [hfin] at hc
    have hcardR : (Nat.card (Slice (S.ok b e L t) H) : ℝ) ≤
        (Kfin : ℝ) * ((CT : ℝ) + (Nat.log 2 H : ℝ) + 2) := by exact_mod_cast hcard
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogH_ge1 : 1 ≤ Real.log H := by
      have h3 : (3 : ℝ) ≤ H := by exact_mod_cast hH
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he
        _ ≤ Real.log H := Real.log_le_log (by norm_num) h3
    have hnatlog : (Nat.log 2 H : ℝ) ≤ (1 / Real.log 2) * Real.log H := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hlog2_pos]
      have hpow : (2 : ℝ) ^ Nat.log 2 H ≤ (H : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : H ≠ 0)
      have hlog := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at hlog
    have hlin : (CT : ℝ) + (Nat.log 2 H : ℝ) + 2 ≤ ((CT + 3 : ℝ) + 1 / Real.log 2) * Real.log H := by
      nlinarith
    nlinarith
  -- Lower bound: iterate the periodic tail witness from `h2`
  obtain ⟨a0, i0, j0, b0', q0, ha0, hij0, hb0', hq0_ge, -, hred0, hval0, htest0⟩ := h2
  obtain ⟨k0, hik0, hjk0⟩ := (by decide : ∀ i j : I, i ≠ j → ∃ k : I, i ≠ k ∧ j ≠ k) i0 j0 hij0
  obtain ⟨P, hP1, -, hPper⟩ := tail_period (M := M) F a0 b0' i0 j0
  have hb0'_red : Reduced b0' :=
    tail_red (u := a0 ++ alt i0 j0 q0) (w := b0') hred0
  obtain ⟨C0, hC0, halt_exp⟩ := alt_single_exp F hF hij0 hik0 hjk0 b0' hb0'_red
  have hB_exp : ∀ (m : ℕ), 0 < m → ∀ r,
      (F.v (alt i0 j0 (q0 + P * m) ++ b0') r).natAbs ≤ (C0 ^ (q0 + P + 1)) ^ m := by
    intro m hm r
    calc (F.v (alt i0 j0 (q0 + P * m) ++ b0') r).natAbs
        ≤ C0 ^ (q0 + P * m + 1) := halt_exp (q0 + P * m) r
      _ ≤ C0 ^ ((q0 + P + 1) * m) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ = (C0 ^ (q0 + P + 1)) ^ m := by rw [pow_mul]
  obtain ⟨C1, hC1, hread⟩ := read_bound (C0 ^ (q0 + P + 1)) S.X T e a0.length
  have hmod_all : ∀ m : ℕ, modPt M (F.v (tailWord a0 i0 j0 (q0 + P * m) b0')) =
      modPt M (F.v (tailWord a0 i0 j0 q0 b0')) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← add_assoc, hPper, ih]
  have hok_m : ∀ m : ℕ,
      let wm := tailWord a0 i0 j0 (q0 + P * m) b0'
      Reduced wm ∧ link S.X T e wm (point S.X T e wm) ∧ S.ok b e L t (point S.X T e wm) ∧
      (0 < m → ∀ r, (point S.X T e wm r).natAbs ≤ C1 ^ m) := by
    intro m
    dsimp only
    have hq0_pos : 0 < q0 := by unfold Q0At at hq0_ge; omega
    have hredm : Reduced (tailWord a0 i0 j0 (q0 + P * m) b0') :=
      (reduced_tailWord_iff hij0 hq0_pos (by omega)).mp hred0
    obtain ⟨qm, hqm, hcong⟩ := link.move hval0 (S.size b e t) (hmod_all m)
    have hpteq : point S.X T e (tailWord a0 i0 j0 (q0 + P * m) b0') = qm := hqm.eq (S.size b e t)
    rw [← hpteq] at hqm hcong
    have htestm : test L (extend t (point S.X T e (tailWord a0 i0 j0 (q0 + P * m) b0'))) :=
      (tail_via S ha0 hb0' hij0 hq0_ge (by omega) hred0 hredm hval0 hqm hcong).mp htest0
    refine ⟨hredm, hqm, ⟨link.ev hqm, htestm⟩, fun hm r => ?_⟩
    have hbd := hread m hm (F.v (alt i0 j0 (q0 + P * m) ++ b0')) (hB_exp m hm) ⟨a0, le_rfl⟩ r
    have hturn_eq : (env S.D T).turn a0 (F.v (alt i0 j0 (q0 + P * m) ++ b0')) =
        orbAt S.D (tailWord a0 i0 j0 (q0 + P * m) b0') T := by
      change F.turn a0 (F.v (alt i0 j0 (q0 + P * m) ++ b0')) = F.v (tailWord a0 i0 j0 (q0 + P * m) b0')
      rw [← E.app]
      simp [tailWord, List.append_assoc]
    rwa [hturn_eq] at hbd
  obtain ⟨c, hc, N1, hup'⟩ := hup
  have hlogC1 : 0 < Real.log C1 := Real.log_pos (by exact_mod_cast (by omega : 1 < C1))
  refine ⟨1 / (2 * Real.log C1), c, by positivity, hc, max N1 (C1 ^ 2), fun H hH =>
    ⟨?_, hup' H ((le_max_left _ _).trans hH)⟩⟩
  have hHC1 : C1 ^ 2 ≤ H := (le_max_right _ _).trans hH
  have hC1sq_pos : 0 < C1 ^ 2 := pow_pos (by omega) 2
  have hHposN : 0 < H := lt_of_lt_of_le hC1sq_pos hHC1
  set n := Nat.log C1 H
  have hn2 : 2 ≤ n := Nat.le_log_of_pow_le (by omega : 1 < C1) hHC1
  have hC1n : C1 ^ n ≤ H := Nat.pow_log_le_self C1 hHposN.ne'
  let g : Fin n → Slice (S.ok b e L t) H := fun k =>
    let wm := tailWord a0 i0 j0 (q0 + P * (k.val + 1)) b0'
    ⟨point S.X T e wm, (hok_m (k.val + 1)).2.2.1, fun r =>
      ((hok_m (k.val + 1)).2.2.2 (by omega) r).trans
        ((Nat.pow_le_pow_right (by omega) (by omega : k.val + 1 ≤ n)).trans hC1n)⟩
  have hginj : Function.Injective g := by
    intro k1 k2 heq
    have hpt : point S.X T e (tailWord a0 i0 j0 (q0 + P * (k1.val + 1)) b0') =
        point S.X T e (tailWord a0 i0 j0 (q0 + P * (k2.val + 1)) b0') :=
      congrArg Subtype.val heq
    have hl1 := (hok_m (k1.val + 1)).2.1
    have hl2 := (hok_m (k2.val + 1)).2.1
    rw [← hpt] at hl2
    have hveq : F.v (tailWord a0 i0 j0 (q0 + P * (k1.val + 1)) b0') =
        F.v (tailWord a0 i0 j0 (q0 + P * (k2.val + 1)) b0') := hl1.det hl2
    have hweq := hF.inj (hok_m (k1.val + 1)).1 (hok_m (k2.val + 1)).1 hveq
    have hlen := congrArg List.length hweq
    simp only [tailWord, List.length_append, alt_length] at hlen
    exact Fin.ext (by nlinarith)
  have hcard : n ≤ Nat.card (Slice (S.ok b e L t) H) := by
    have := Nat.card_le_card_of_injective g hginj
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have hcardR : (n : ℝ) ≤ (Nat.card (Slice (S.ok b e L t) H) : ℝ) := by exact_mod_cast hcard
  have hlogH : Real.log H ≤ ((n : ℝ) + 1) * Real.log C1 := by
    have hlt : (H : ℝ) < (C1 : ℝ) ^ (n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < C1) H
    have hHpos : (0 : ℝ) < H := by exact_mod_cast hHposN
    have hlg := Real.log_lt_log hHpos hlt
    rw [Real.log_pow] at hlg; push_cast at hlg; linarith
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  nlinarith

/-- Word-length upper bound when BOTH Case 1 and Case 2 fail. -/
def finBound {W : ℕ → Prop} (S : SFB.Setup W) (b e : ℕ) (t : ℤ) (L : Tests) : ℕ :=
  hAt S b e t L + 2 * Q0At S b e t L + BAt S b e t L + 1

/-- When both Case 1 and Case 2 fail, every accepted solution comes from a word of length `≤ finBound`. -/
lemma finite_word_bound {W : ℕ → Prop} (S : SFB.Setup W) {b e : ℕ} {t : ℤ} {L : Tests}
    (h1 : ¬ case1At S b e t L) (h2 : ¬ case2At S b e t L) {p : Pt} (hp : S.ok b e L t p) :
    ∃ w : Word, w.length ≤ finBound S b e t L ∧ Reduced w ∧
      S.valid e (S.T b e t) w ∧ test L (extend t (point S.X (S.T b e t) e w)) ∧
      point S.X (S.T b e t) e w = p := by
  set T := S.T b e t
  set F := env S.D T
  set M := MAt S b e t L
  have : NeZero M := ⟨(period_pos (S.size b e t) (modulus_pos L)).ne'⟩
  obtain ⟨w, hred, hlink0⟩ := sol_word S.good S.X (S.size b e t) e (p 0) (p 1) (p 2) hp.1
  have hlink : link S.X (S.T b e t) e w p := hlink0
  have hpeq : point S.X T e w = p := hlink.eq (S.size b e t)
  have hval : S.valid e T w := by unfold Setup.valid; rwa [hpeq]
  have htest : test L (extend t (point S.X T e w)) := by rw [hpeq]; exact hp.2
  have hntall : ¬ Tall (BAt S b e t L) (w.drop (hAt S b e t L)) := fun htall =>
    not_case1_no_pass S h1 w ⟨hred, htall, hval, htest⟩
  obtain ⟨a0, i0, j0, q0, b0', ha0, hij0, hb0', hweq⟩ := not_tall_decomp hred hntall
  have hqlt : q0 < Q0At S b e t L := by
    by_contra! hqge
    obtain ⟨P, hP1, hPle, hPper⟩ := tail_period (M := M) F a0 b0' i0 j0
    set Q0 := Q0At S b e t L
    set q' := Q0 + (q0 - Q0) % P
    have hq'_ge : Q0 ≤ q' := Nat.le_add_right _ _
    have hq'_le : q' ≤ Q0 + M ^ 3 := by
      have := Nat.mod_lt (q0 - Q0) (by omega : 0 < P)
      omega
    have hq0_pos : 0 < q0 := by unfold Q0 Q0At at hqge; omega
    have hq'_pos : 0 < q' := by unfold Q0 Q0At at hq'_ge; omega
    have hred0 : Reduced (tailWord a0 i0 j0 q0 b0') := by rwa [tailWord, ← hweq]
    have hred' : Reduced (tailWord a0 i0 j0 q' b0') :=
      (reduced_tailWord_iff hij0 hq0_pos hq'_pos).mp hred0
    have hmod_eq : modPt M (F.v (tailWord a0 i0 j0 q' b0')) =
        modPt M (F.v (tailWord a0 i0 j0 q0 b0')) := by
      have hdiv : q0 = q' + P * ((q0 - Q0) / P) := by
        have := Nat.div_add_mod (q0 - Q0) P
        omega
      conv_rhs => rw [hdiv]
      generalize (q0 - Q0) / P = m
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, ← add_assoc, hPper, ih]
    have hval0 : link S.X T e (tailWord a0 i0 j0 q0 b0') p := by rwa [tailWord, ← hweq]
    obtain ⟨p', hp', hcong⟩ := link.move hval0 (S.size b e t) hmod_eq
    have hp'eq : point S.X T e (tailWord a0 i0 j0 q' b0') = p' := hp'.eq (S.size b e t)
    rw [← hp'eq] at hp' hcong
    have htest' : test L (extend t (point S.X T e (tailWord a0 i0 j0 q' b0'))) :=
      (tail_via S ha0 hb0' hij0 hqge hq'_ge hred0 hred' hval0 hp' hcong).mp hp.2
    exact h2 ⟨a0, i0, j0, b0', q', ha0, hij0, hb0', hq'_ge, hq'_le, hred', hp', htest'⟩
  refine ⟨w, ?_, hred, hval, htest, hpeq⟩
  have hlen := congrArg List.length hweq
  simp only [List.length_append, alt_length] at hlen
  unfold finBound; omega

end
end SurfaceFilterTrichotomy
