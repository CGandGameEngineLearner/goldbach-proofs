import Mathlib

namespace PrimeQuadraticDecision

abbrev QuadInput := ℕ × List (ℤ × ℕ × ℕ)

def evalY (n : ℕ) (c : ℚ) (x : Fin n → ℚ) (i : ℕ) : ℚ :=
  if i = 0 then c else if h : i - 1 < n then x ⟨i - 1, h⟩ else 0

def quadEval (p : QuadInput) (c : ℚ) (x : Fin p.1 → ℚ) : ℚ :=
  (p.2.map (fun t => (t.1 : ℚ) * evalY p.1 c x t.2.1 * evalY p.1 c x t.2.2)).sum

def quadSplit (p : QuadInput) : Prop :=
  ∃ a b : Fin p.1 → ℚ, (∃ i j, a i * b j ≠ a j * b i) ∧
    ∀ x : Fin p.1 → ℚ, quadEval p 0 x = (∑ i, a i * x i) * (∑ i, b i * x i)

def quadSol (L : Subalgebra ℤ ℚ) (p : QuadInput) : Prop :=
  ∃ x : Fin p.1 → ℚ, (∀ i, x i ∈ L) ∧ quadEval p 1 x = 0

def quadMat (p : QuadInput) (i j : Fin p.1) : ℤ :=
  (p.2.map (fun t =>
    (if t.2.1 = i.1 + 1 ∧ t.2.2 = j.1 + 1 then t.1 else 0) +
    (if t.2.1 = j.1 + 1 ∧ t.2.2 = i.1 + 1 then t.1 else 0))).sum

def quadLin (p : QuadInput) (i : Fin p.1) : ℤ :=
  (p.2.map (fun t =>
    (if t.2.1 = 0 ∧ t.2.2 = i.1 + 1 then t.1 else 0) +
    (if t.2.1 = i.1 + 1 ∧ t.2.2 = 0 then t.1 else 0))).sum

def quadConst (p : QuadInput) : ℤ :=
  (p.2.map (fun t => if t.2.1 = 0 ∧ t.2.2 = 0 then t.1 else 0)).sum

lemma quadMat_symm (p : QuadInput) (i j : Fin p.1) : quadMat p i j = quadMat p j i := by
  unfold quadMat
  congr 1
  apply List.map_congr_left
  intro t _
  ring

private lemma sum_ite_fin (n : ℕ) (u : ℕ) (f : Fin n → ℚ) :
    (∑ i : Fin n, if u = i.1 + 1 then f i else 0) =
      if u = 0 then 0 else if h : u - 1 < n then f ⟨u - 1, h⟩ else 0 := by
  by_cases hu0 : u = 0
  · subst hu0
    simp
  · simp only [hu0, ↓reduceIte]
    by_cases hlt : u - 1 < n
    · simp only [hlt, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨u - 1, hlt⟩]
      · dsimp only
        split_ifs with h
        · rfl
        · omega
      · intro i _ hne
        have : u ≠ i.1 + 1 := by
          intro heq
          apply hne
          exact Fin.ext (by dsimp; omega)
        simp only [this, ↓reduceIte]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · simp only [hlt, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro i _
      have : u ≠ i.1 + 1 := by omega
      simp [this]

private lemma term_quad_expand (n : ℕ) (w : ℤ) (u v : ℕ) (x : Fin n → ℚ) :
    (∑ i : Fin n, ∑ j : Fin n,
      (((if u = i.1 + 1 ∧ v = j.1 + 1 then w else 0) +
        (if u = j.1 + 1 ∧ v = i.1 + 1 then w else 0) : ℤ) : ℚ) * x i * x j) =
      2 * ((w : ℚ) * evalY n 0 x u * evalY n 0 x v) := by
  have h1 : ∀ (a b : ℕ),
      (∑ i : Fin n, ∑ j : Fin n,
        ((if a = i.1 + 1 ∧ b = j.1 + 1 then (w : ℚ) else 0) * x i * x j)) =
        (w : ℚ) * evalY n 0 x a * evalY n 0 x b := by
    intro a b
    have hstep : ∀ i : Fin n,
        (∑ j : Fin n, (if a = i.1 + 1 ∧ b = j.1 + 1 then (w : ℚ) else 0) * x i * x j) =
          if a = i.1 + 1 then (w : ℚ) * x i * evalY n 0 x b else 0 := by
      intro i
      by_cases ha : a = i.1 + 1
      · simp only [ha, true_and, ↓reduceIte]
        trans (∑ j : Fin n, if b = j.1 + 1 then (w : ℚ) * x i * x j else 0)
        · apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> ring
        · rw [sum_ite_fin]
          unfold evalY
          split_ifs <;> ring
      · simp only [ha, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    simp_rw [hstep]
    rw [sum_ite_fin]
    unfold evalY
    split_ifs <;> ring
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n,
        (((if u = i.1 + 1 ∧ v = j.1 + 1 then w else 0) +
          (if u = j.1 + 1 ∧ v = i.1 + 1 then w else 0) : ℤ) : ℚ) * x i * x j) =
      (∑ i : Fin n, ∑ j : Fin n,
        (if u = i.1 + 1 ∧ v = j.1 + 1 then (w : ℚ) else 0) * x i * x j) +
      (∑ i : Fin n, ∑ j : Fin n,
        (if u = j.1 + 1 ∧ v = i.1 + 1 then (w : ℚ) else 0) * x i * x j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    split_ifs <;> ring
  rw [hsplit, h1 u v]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n,
        (if u = j.1 + 1 ∧ v = i.1 + 1 then (w : ℚ) else 0) * x i * x j) =
      (∑ i : Fin n, ∑ j : Fin n,
        (if v = i.1 + 1 ∧ u = j.1 + 1 then (w : ℚ) else 0) * x i * x j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : u = j.1 + 1 ∧ v = i.1 + 1
    · simp [h]
    · have h' : ¬ (v = i.1 + 1 ∧ u = j.1 + 1) := fun hc => h ⟨hc.2, hc.1⟩
      simp [h, h']
  rw [hswap, h1 v u]
  ring

lemma two_mul_quadEval_zero (p : QuadInput) (x : Fin p.1 → ℚ) :
    2 * quadEval p 0 x =
      ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * x i * x j := by
  rcases p with ⟨n, ts⟩
  induction ts with
  | nil => simp [quadEval, quadMat]
  | cons t ts ih =>
    simp only [quadEval, quadMat, List.map_cons, List.sum_cons, Int.cast_add]
    have hadd :
        (∑ i : Fin n, ∑ j : Fin n,
          (((if t.2.1 = i.1 + 1 ∧ t.2.2 = j.1 + 1 then t.1 else 0) +
            (if t.2.1 = j.1 + 1 ∧ t.2.2 = i.1 + 1 then t.1 else 0) : ℤ) +
            (quadMat (n, ts) i j : ℚ)) * x i * x j) =
        (∑ i : Fin n, ∑ j : Fin n,
          (((if t.2.1 = i.1 + 1 ∧ t.2.2 = j.1 + 1 then t.1 else 0) +
            (if t.2.1 = j.1 + 1 ∧ t.2.2 = i.1 + 1 then t.1 else 0) : ℤ) : ℚ) * x i * x j) +
        (∑ i : Fin n, ∑ j : Fin n, (quadMat (n, ts) i j : ℚ) * x i * x j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hcast :
        (∑ i : Fin n, ∑ j : Fin n,
          ((↑(if t.2.1 = i.1 + 1 ∧ t.2.2 = j.1 + 1 then t.1 else 0) +
            ↑(if t.2.1 = j.1 + 1 ∧ t.2.2 = i.1 + 1 then t.1 else 0) +
            (quadMat (n, ts) i j : ℚ)) * x i * x j)) =
        (∑ i : Fin n, ∑ j : Fin n,
          (((if t.2.1 = i.1 + 1 ∧ t.2.2 = j.1 + 1 then t.1 else 0) +
            (if t.2.1 = j.1 + 1 ∧ t.2.2 = i.1 + 1 then t.1 else 0) : ℤ) +
            (quadMat (n, ts) i j : ℚ)) * x i * x j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    change 2 * ((t.1 : ℚ) * evalY n 0 x t.2.1 * evalY n 0 x t.2.2 + quadEval (n, ts) 0 x) = _
    rw [mul_add, ih]
    rw [← term_quad_expand n t.1 t.2.1 t.2.2 x]
    rw [← hadd]
    exact hcast.symm

lemma quadEval_one_eq (p : QuadInput) (x : Fin p.1 → ℚ) :
    quadEval p 1 x =
      quadEval p 0 x + (∑ i : Fin p.1, (quadLin p i : ℚ) * x i) + (quadConst p : ℚ) := by
  rcases p with ⟨n, ts⟩
  induction ts with
  | nil => simp [quadEval, quadLin, quadConst]
  | cons t ts ih =>
    simp only [quadEval, quadLin, quadConst, List.map_cons, List.sum_cons, Int.cast_add]
    have hlin :
        (∑ i : Fin n,
          (((if t.2.1 = 0 ∧ t.2.2 = i.1 + 1 then t.1 else 0) +
            (if t.2.1 = i.1 + 1 ∧ t.2.2 = 0 then t.1 else 0) : ℤ) : ℚ) * x i) =
        (if t.2.1 = 0 then (t.1 : ℚ) * evalY n 0 x t.2.2 else 0) +
        (if t.2.2 = 0 then (t.1 : ℚ) * evalY n 0 x t.2.1 else 0) := by
      have hsp :
          (∑ i : Fin n,
            (((if t.2.1 = 0 ∧ t.2.2 = i.1 + 1 then t.1 else 0) +
              (if t.2.1 = i.1 + 1 ∧ t.2.2 = 0 then t.1 else 0) : ℤ) : ℚ) * x i) =
          (∑ i : Fin n, (if t.2.1 = 0 ∧ t.2.2 = i.1 + 1 then (t.1 : ℚ) * x i else 0)) +
          (∑ i : Fin n, (if t.2.1 = i.1 + 1 ∧ t.2.2 = 0 then (t.1 : ℚ) * x i else 0)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        push_cast
        split_ifs <;> ring
      rw [hsp]
      congr 1
      · by_cases h1 : t.2.1 = 0
        · simp only [h1, true_and, ↓reduceIte]
          rw [sum_ite_fin]
          unfold evalY
          split_ifs <;> ring
        · simp [h1]
      · by_cases h2 : t.2.2 = 0
        · simp only [h2, and_true, ↓reduceIte]
          rw [sum_ite_fin]
          unfold evalY
          split_ifs <;> ring
        · simp [h2]
    have hterm :
        (t.1 : ℚ) * evalY n 1 x t.2.1 * evalY n 1 x t.2.2 =
          (t.1 : ℚ) * evalY n 0 x t.2.1 * evalY n 0 x t.2.2 +
          ((if t.2.1 = 0 then (t.1 : ℚ) * evalY n 0 x t.2.2 else 0) +
           (if t.2.2 = 0 then (t.1 : ℚ) * evalY n 0 x t.2.1 else 0)) +
          ((if t.2.1 = 0 ∧ t.2.2 = 0 then t.1 else 0 : ℤ) : ℚ) := by
      unfold evalY
      by_cases h1 : t.2.1 = 0 <;> by_cases h2 : t.2.2 = 0 <;> simp [h1, h2]
    have hsum :
        (∑ i : Fin n,
          ((↑(if t.2.1 = 0 ∧ t.2.2 = i.1 + 1 then t.1 else 0) +
            ↑(if t.2.1 = i.1 + 1 ∧ t.2.2 = 0 then t.1 else 0) +
            (quadLin (n, ts) i : ℚ)) * x i)) =
        (∑ i : Fin n,
          (((if t.2.1 = 0 ∧ t.2.2 = i.1 + 1 then t.1 else 0) +
            (if t.2.1 = i.1 + 1 ∧ t.2.2 = 0 then t.1 else 0) : ℤ) : ℚ) * x i) +
        (∑ i : Fin n, (quadLin (n, ts) i : ℚ) * x i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    change (t.1 : ℚ) * evalY n 1 x t.2.1 * evalY n 1 x t.2.2 + quadEval (n, ts) 1 x = _
    rw [ih, hterm]
    change _ = (t.1 : ℚ) * evalY n 0 x t.2.1 * evalY n 0 x t.2.2 + quadEval (n, ts) 0 x +
      (∑ i : Fin n,
        ((↑(if t.2.1 = 0 ∧ t.2.2 = i.1 + 1 then t.1 else 0) +
          ↑(if t.2.1 = i.1 + 1 ∧ t.2.2 = 0 then t.1 else 0) +
          (quadLin (n, ts) i : ℚ)) * x i)) +
      (↑(if t.2.1 = 0 ∧ t.2.2 = 0 then t.1 else 0) + (quadConst (n, ts) : ℚ))
    rw [hsum, hlin]
    ring

lemma quadMat_eq_of_split {p : QuadInput} {a b : Fin p.1 → ℚ}
    (h : ∀ x : Fin p.1 → ℚ, quadEval p 0 x = (∑ i, a i * x i) * (∑ i, b i * x i))
    (k l : Fin p.1) :
    (quadMat p k l : ℚ) = a k * b l + a l * b k := by
  have heval : ∀ x : Fin p.1 → ℚ,
      (∑ i, ∑ j, (quadMat p i j : ℚ) * x i * x j) =
        2 * ((∑ i, a i * x i) * (∑ i, b i * x i)) := by
    intro x
    rw [← two_mul_quadEval_zero, h x]
  let ek : Fin p.1 → ℚ := fun i => if i = k then 1 else 0
  let el : Fin p.1 → ℚ := fun i => if i = l then 1 else 0
  have hsum_e : ∀ (v : Fin p.1 → ℚ) (r : Fin p.1),
      (∑ i, v i * (if i = r then (1 : ℚ) else 0)) = v r := by
    intro v r
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hne
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hdiag : ∀ r : Fin p.1, (quadMat p r r : ℚ) = 2 * a r * b r := by
    intro r
    have h1 := heval (fun i => if i = r then 1 else 0)
    have hL : (∑ i, ∑ j, (quadMat p i j : ℚ) *
        (if i = r then (1 : ℚ) else 0) * (if j = r then (1 : ℚ) else 0)) =
        (quadMat p r r : ℚ) := by
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hne
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · intro i _ hne
        apply Finset.sum_eq_zero
        intro j _
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hL, hsum_e, hsum_e] at h1
    linarith
  by_cases hkl : k = l
  · subst hkl
    rw [hdiag]
    ring
  · have h1 := heval (fun i => ek i + el i)
    have hsum_add : ∀ v : Fin p.1 → ℚ,
        (∑ i, v i * (ek i + el i)) = v k + v l := by
      intro v
      have : (∑ i, v i * (ek i + el i)) =
          (∑ i, v i * ek i) + (∑ i, v i * el i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [this, hsum_e v k, hsum_e v l]
    have hL : (∑ i, ∑ j, (quadMat p i j : ℚ) * (ek i + el i) * (ek j + el j)) =
        (quadMat p k k : ℚ) + (quadMat p k l : ℚ) + (quadMat p l k : ℚ) + (quadMat p l l : ℚ) := by
      have hinner : ∀ i : Fin p.1,
          (∑ j, (quadMat p i j : ℚ) * (ek i + el i) * (ek j + el j)) =
            (quadMat p i k : ℚ) * (ek i + el i) + (quadMat p i l : ℚ) * (ek i + el i) := by
        intro i
        have := hsum_add (fun j => (quadMat p i j : ℚ) * (ek i + el i))
        simpa [mul_assoc] using this
      simp_rw [hinner]
      rw [Finset.sum_add_distrib]
      have hA := hsum_add (fun i => (quadMat p i k : ℚ))
      have hB := hsum_add (fun i => (quadMat p i l : ℚ))
      rw [hA, hB]
      ring
    rw [hL, hsum_add a, hsum_add b, quadMat_symm p l k, hdiag k, hdiag l] at h1
    linarith

def splitWitness (p : QuadInput) (i j : Fin p.1) : ℤ × (Fin p.1 → ℤ) × (Fin p.1 → ℤ) :=
  let α := quadMat p i i
  let β := quadMat p i j
  let γ := quadMat p j j
  let Δ := β * β - α * γ
  let s : ℤ := (Nat.sqrt Δ.toNat : ℤ)
  if α ≠ 0 then
    (-2 * α * s * s,
     fun k => (β + s) * quadMat p i k - α * quadMat p j k,
     fun k => (β - s) * quadMat p i k - α * quadMat p j k)
  else
    (β, fun k => quadMat p i k, fun k => quadMat p j k)

def isSplitAt (p : QuadInput) (i j : Fin p.1) : Bool :=
  let α := quadMat p i i
  let β := quadMat p i j
  let γ := quadMat p j j
  let Δ := β * β - α * γ
  let s : ℤ := (Nat.sqrt Δ.toNat : ℤ)
  let w := splitWitness p i j
  let D := w.1
  let A := w.2.1
  let B := w.2.2
  decide (0 < Δ) && decide (s * s = Δ) && decide (α ≠ 0 ∨ γ = 0) && decide (D ≠ 0) &&
    (List.finRange p.1).all (fun k =>
      (List.finRange p.1).all (fun l =>
        decide (D * quadMat p k l = A k * B l + A l * B k)))

def decideSplit (p : QuadInput) : Bool :=
  (List.finRange p.1).any (fun i =>
    (List.finRange p.1).any (fun j => isSplitAt p i j))

lemma quadSplit_of_isSplitAt {p : QuadInput} {i j : Fin p.1} (h : isSplitAt p i j = true) :
    let w := splitWitness p i j
    w.1 ≠ 0 ∧ (w.2.1 i * w.2.2 j ≠ w.2.1 j * w.2.2 i) ∧
    (∀ k l : Fin p.1, w.1 * quadMat p k l = w.2.1 k * w.2.2 l + w.2.1 l * w.2.2 k) ∧
    (∀ x : Fin p.1 → ℚ, (w.1 : ℚ) * quadEval p 0 x =
      (∑ k, (w.2.1 k : ℚ) * x k) * (∑ k, (w.2.2 k : ℚ) * x k)) := by
  unfold isSplitAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_true_left] at h
  rcases h with ⟨⟨⟨⟨hΔ, hs⟩, hαγ⟩, hD⟩, hmat⟩
  set α := quadMat p i i
  set β := quadMat p i j
  set γ := quadMat p j j
  set Δ := β * β - α * γ
  set s : ℤ := (Nat.sqrt Δ.toNat : ℤ)
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    omega
  have hind : (splitWitness p i j).2.1 i * (splitWitness p i j).2.2 j ≠
      (splitWitness p i j).2.1 j * (splitWitness p i j).2.2 i := by
    unfold splitWitness
    dsimp only
    split_ifs with hα
    · have hdiff :
          ((β + s) * quadMat p i i - α * quadMat p j i) *
            ((β - s) * quadMat p i j - α * quadMat p j j) -
          ((β + s) * quadMat p i j - α * quadMat p j j) *
            ((β - s) * quadMat p i i - α * quadMat p j i) =
          2 * α * s * s * s := by
        rw [quadMat_symm p j i]
        change ((β + s) * α - α * β) * ((β - s) * β - α * γ) -
          ((β + s) * β - α * γ) * ((β - s) * α - α * β) = 2 * α * s * s * s
        have hβγ : β * β - α * γ = s * s := hs.symm
        linear_combination 2 * α * s * hβγ
      intro heq
      have h0 : 2 * α * s * s * s = 0 := by linarith
      have hne : 2 * α * s * s * s ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hα) hs0) hs0) hs0
      exact hne h0
    · have hα0 : α = 0 := not_not.mp hα
      have hγ0 : γ = 0 := hαγ.resolve_left hα
      dsimp only
      rw [quadMat_symm p j i]
      change α * γ ≠ β * β
      rw [hα0, hγ0]
      have hβ0 : β * β ≠ 0 := by
        have : β * β = Δ := by
          dsimp [Δ]
          rw [hα0]
          ring
        omega
      intro heq
      exact hβ0 heq.symm
  refine ⟨hD, hind, hmat, ?_⟩
  intro x
  have h2 : (2 : ℚ) * ((splitWitness p i j).1 : ℚ) * quadEval p 0 x =
      2 * ((∑ k, ((splitWitness p i j).2.1 k : ℚ) * x k) *
           (∑ k, ((splitWitness p i j).2.2 k : ℚ) * x k)) := by
    rw [mul_comm (2 : ℚ), mul_assoc, two_mul_quadEval_zero]
    rw [Finset.mul_sum]
    have hL :
        (∑ k : Fin p.1, ((splitWitness p i j).1 : ℚ) *
          ∑ l : Fin p.1, (quadMat p k l : ℚ) * x k * x l) =
        (∑ k : Fin p.1, ∑ l : Fin p.1,
          (((splitWitness p i j).2.1 k : ℚ) * ((splitWitness p i j).2.2 l : ℚ) +
           ((splitWitness p i j).2.1 l : ℚ) * ((splitWitness p i j).2.2 k : ℚ)) * x k * x l) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      have hm : (((splitWitness p i j).1 * quadMat p k l : ℤ) : ℚ) =
          (((splitWitness p i j).2.1 k * (splitWitness p i j).2.2 l +
            (splitWitness p i j).2.1 l * (splitWitness p i j).2.2 k : ℤ) : ℚ) := by
        exact_mod_cast hmat k l
      push_cast at hm
      linear_combination hm * (x k * x l)
    rw [hL]
    have hR :
        (∑ k : Fin p.1, ((splitWitness p i j).2.1 k : ℚ) * x k) *
        (∑ l : Fin p.1, ((splitWitness p i j).2.2 l : ℚ) * x l) =
        ∑ k : Fin p.1, ∑ l : Fin p.1,
          ((splitWitness p i j).2.1 k : ℚ) * ((splitWitness p i j).2.2 l : ℚ) * x k * x l := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    have hR2 :
        (∑ k : Fin p.1, ∑ l : Fin p.1,
          ((splitWitness p i j).2.1 l : ℚ) * ((splitWitness p i j).2.2 k : ℚ) * x k * x l) =
        ∑ k : Fin p.1, ∑ l : Fin p.1,
          ((splitWitness p i j).2.1 k : ℚ) * ((splitWitness p i j).2.2 l : ℚ) * x k * x l := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    have hsp :
        (∑ k : Fin p.1, ∑ l : Fin p.1,
          (((splitWitness p i j).2.1 k : ℚ) * ((splitWitness p i j).2.2 l : ℚ) +
           ((splitWitness p i j).2.1 l : ℚ) * ((splitWitness p i j).2.2 k : ℚ)) * x k * x l) =
        (∑ k : Fin p.1, ∑ l : Fin p.1,
          ((splitWitness p i j).2.1 k : ℚ) * ((splitWitness p i j).2.2 l : ℚ) * x k * x l) +
        (∑ k : Fin p.1, ∑ l : Fin p.1,
          ((splitWitness p i j).2.1 l : ℚ) * ((splitWitness p i j).2.2 k : ℚ) * x k * x l) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hsp, hR2, ← hR]
    ring
  linarith

private lemma int_is_sq_of_rat_sq {n : ℤ} {r : ℚ} (h : (n : ℚ) = r ^ 2) :
    0 ≤ n ∧ ((Nat.sqrt n.toNat : ℤ) * (Nat.sqrt n.toNat : ℤ) = n) := by
  have hn0 : 0 ≤ n := by
    have : (0 : ℚ) ≤ (n : ℚ) := by rw [h]; exact sq_nonneg r
    exact_mod_cast this
  have hnum : (r.num : ℚ) ^ 2 = (n : ℚ) * (r.den : ℚ) ^ 2 := by
    have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    rw [hr, div_pow] at h
    have := (eq_div_iff (pow_ne_zero 2 hden)).mp h
    linarith
  have hnumZ : r.num ^ 2 = n * (r.den : ℤ) ^ 2 := by exact_mod_cast hnum
  have hcop : IsCoprime (r.num : ℤ) (r.den : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr r.reduced
  have hdvd : (r.den : ℤ) ∣ r.num ^ 2 := ⟨n * r.den, by linarith⟩
  have hden1 : r.den = 1 := by
    have hunit : IsUnit (r.den : ℤ) := by
      have hc2 : IsCoprime (r.num ^ 2) (r.den : ℤ) := hcop.pow_left
      exact hc2.isUnit_of_dvd' hdvd (dvd_refl _)
    have hnat : (r.den : ℤ) = 1 ∨ (r.den : ℤ) = -1 := Int.isUnit_iff.mp hunit
    rcases hnat with h1 | h1
    · omega
    · omega
  rw [hden1, Nat.cast_one, one_pow, mul_one, sq] at hnumZ
  have hnat : n.toNat = r.num.natAbs * r.num.natAbs := by
    have h1 : (n.toNat : ℤ) = r.num * r.num := by
      rw [Int.toNat_of_nonneg hn0]
      exact hnumZ.symm
    have h2 : (n.toNat : ℤ) = (r.num.natAbs : ℤ) * (r.num.natAbs : ℤ) := by
      rw [h1]
      have := Int.natAbs_mul_self (a := r.num)
      omega
    exact_mod_cast h2
  refine ⟨hn0, ?_⟩
  have hsqrt : Nat.sqrt n.toNat = r.num.natAbs := by
    rw [hnat, Nat.sqrt_eq]
  rw [hsqrt]
  have h3 : (r.num.natAbs : ℤ) * (r.num.natAbs : ℤ) = (n.toNat : ℤ) := by exact_mod_cast hnat.symm
  rw [Int.toNat_of_nonneg hn0] at h3
  exact h3

lemma decideSplit_iff (p : QuadInput) : decideSplit p = true ↔ quadSplit p := by
  constructor
  · intro h
    unfold decideSplit at h
    simp only [List.any_eq_true, List.mem_finRange, true_and] at h
    obtain ⟨i, j, hij⟩ := h
    have hw := quadSplit_of_isSplitAt hij
    rcases hw with ⟨hD, hind, _, heval⟩
    set w := splitWitness p i j
    refine ⟨fun k => (w.2.1 k : ℚ) / (w.1 : ℚ), fun k => (w.2.2 k : ℚ), ?_, ?_⟩
    · refine ⟨i, j, ?_⟩
      have hDq : (w.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
      intro heq
      have h1 : (w.2.1 i : ℚ) * (w.2.2 j : ℚ) = (w.2.1 j : ℚ) * (w.2.2 i : ℚ) := by
        field_simp [hDq] at heq
        exact heq
      exact hind (by exact_mod_cast h1)
    · intro x
      have hDq : (w.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
      have hx := heval x
      have hsum : (∑ k, ((w.2.1 k : ℚ) / (w.1 : ℚ)) * x k) =
          (∑ k, (w.2.1 k : ℚ) * x k) / (w.1 : ℚ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hsum, div_mul_eq_mul_div, eq_div_iff hDq, mul_comm]
      exact hx
  · rintro ⟨a, b, ⟨i0, j0, hij0⟩, hq⟩
    have hM : ∀ k l : Fin p.1, (quadMat p k l : ℚ) = a k * b l + a l * b k :=
      quadMat_eq_of_split hq
    have hex : ∃ i j : Fin p.1, a i * b j ≠ a j * b i ∧
        (quadMat p i i ≠ 0 ∨ quadMat p j j = 0) := by
      by_cases h1 : quadMat p i0 i0 ≠ 0 ∨ quadMat p j0 j0 = 0
      · exact ⟨i0, j0, hij0, h1⟩
      · push Not at h1
        exact ⟨j0, i0, fun h => hij0 h.symm, Or.inl h1.2⟩
    obtain ⟨i, j, hij, hαγ⟩ := hex
    unfold decideSplit
    simp only [List.any_eq_true, List.mem_finRange, true_and]
    refine ⟨i, j, ?_⟩
    unfold isSplitAt
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      forall_true_left]
    set α := quadMat p i i
    set β := quadMat p i j
    set γ := quadMat p j j
    set Δ := β * β - α * γ
    set s : ℤ := (Nat.sqrt Δ.toNat : ℤ)
    have hΔQ : (Δ : ℚ) = (a i * b j - a j * b i) ^ 2 := by
      have hαQ : (α : ℚ) = 2 * a i * b i := by rw [hM i i]; ring
      have hβQ : (β : ℚ) = a i * b j + a j * b i := hM i j
      have hγQ : (γ : ℚ) = 2 * a j * b j := by rw [hM j j]; ring
      dsimp [Δ]
      push_cast
      rw [hαQ, hβQ, hγQ]
      ring
    have hΔpos : 0 < Δ := by
      have hne : a i * b j - a j * b i ≠ 0 := sub_ne_zero.mpr hij
      have hposQ : (0 : ℚ) < (Δ : ℚ) := by
        rw [hΔQ]
        exact sq_pos_of_ne_zero hne
      exact_mod_cast hposQ
    have hsq : s * s = Δ := (int_is_sq_of_rat_sq hΔQ).2
    have hsne : s ≠ 0 := by
      intro h0
      rw [h0] at hsq
      omega
    have hsQ : (s : ℚ) = a i * b j - a j * b i ∨ (s : ℚ) = -(a i * b j - a j * b i) := by
      have : (s : ℚ) ^ 2 = (a i * b j - a j * b i) ^ 2 := by
        rw [← hΔQ, sq]
        exact_mod_cast hsq
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    refine ⟨⟨⟨⟨hΔpos, hsq⟩, hαγ⟩, ?_⟩, ?_⟩
    · unfold splitWitness
      dsimp only
      split_ifs with hα
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hα) hsne) hsne
      · have hα0 : α = 0 := not_not.mp hα
        intro hβ0
        have hβ0' : β = 0 := hβ0
        have : Δ = 0 := by dsimp [Δ]; rw [hα0, hβ0']; ring
        omega
    · intro k l
      apply Int.cast_injective (α := ℚ)
      unfold splitWitness
      dsimp only
      split_ifs with hα
      · push_cast
        have hαQ : (α : ℚ) = 2 * a i * b i := by rw [hM i i]; ring
        have hβQ : (β : ℚ) = a i * b j + a j * b i := hM i j
        rw [hM k l, hM i k, hM j k, hM i l, hM j l]
        change (-2 * (α : ℚ) * (s : ℚ) * (s : ℚ)) * (a k * b l + a l * b k) =
          (((β : ℚ) + (s : ℚ)) * (a i * b k + a k * b i) - (α : ℚ) * (a j * b k + a k * b j)) *
            (((β : ℚ) - (s : ℚ)) * (a i * b l + a l * b i) - (α : ℚ) * (a j * b l + a l * b j)) +
          (((β : ℚ) + (s : ℚ)) * (a i * b l + a l * b i) - (α : ℚ) * (a j * b l + a l * b j)) *
            (((β : ℚ) - (s : ℚ)) * (a i * b k + a k * b i) - (α : ℚ) * (a j * b k + a k * b j))
        rw [hαQ, hβQ]
        rcases hsQ with hs1 | hs1 <;> rw [hs1] <;> ring
      · have hα0 : α = 0 := not_not.mp hα
        have hγ0 : γ = 0 := hαγ.resolve_left hα
        have hαQ : (2 : ℚ) * a i * b i = 0 := by
          have : (α : ℚ) = 2 * a i * b i := by rw [hM i i]; ring
          rw [hα0] at this
          simpa using this.symm
        have hγQ : (2 : ℚ) * a j * b j = 0 := by
          have : (γ : ℚ) = 2 * a j * b j := by rw [hM j j]; ring
          rw [hγ0] at this
          simpa using this.symm
        have habi : a i = 0 ∨ b i = 0 := by
          have : a i * b i = 0 := by linarith
          exact mul_eq_zero.mp this
        have habj : a j = 0 ∨ b j = 0 := by
          have : a j * b j = 0 := by linarith
          exact mul_eq_zero.mp this
        push_cast
        rw [hM k l, hM i k, hM j k, hM i l, hM j l]
        change (β : ℚ) * (a k * b l + a l * b k) = _
        have hβQ : (β : ℚ) = a i * b j + a j * b i := hM i j
        rw [hβQ]
        rcases habi with hai | hbi
        · rcases habj with haj | hbj
          · simp [hai, haj] at hij
          · simp [hai, hbj]; ring
        · rcases habj with haj | hbj
          · simp [hbi, haj]; ring
          · simp [hbi, hbj] at hij

end PrimeQuadraticDecision
