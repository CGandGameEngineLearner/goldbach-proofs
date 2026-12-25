import Mathlib
import Conjectures.Bsd.ClosureUpperAirSqvfV1

namespace Conjectures.Bsd.UpperAirSqVfV1.VfForge.FourPf

open Classical

variable {K S : Type*} [Field K] [Fintype S] [DecidableEq S]

theorem dot_neg (M : RowHtModel K S) {A : Matrix S S K} (a : Dot M A) : Dot M (-A) :=
  ⟨M.integral_neg _ a.1, by rw [M.rowHt_neg]; exact a.2⟩

theorem dot_one (M : RowHtModel K S) : Dot M (1 : Matrix S S K) :=
  ⟨M.integral_one, M.rowHt_one.le⟩

theorem gate (M : RowHtModel K S) (P D E X : Matrix S S K)
    (p : M.Integral P) (d : Dot M D) (e : Dot M E) (x : Dot M X)
    (unit : X * X = 1) (off : E * X * D = 0) :
    M.Integral (D * P * E + X) ∧ M.rowHt (D * P * E + X) ≤ M.rowHt P + 1 ∧
      ∃ B, M.Integral B ∧ B * (D * P * E + X) = 1 := by
  have v : M.Integral (D * P * E) := M.integral_mul _ _ (M.integral_mul _ _ d.1 p) e.1
  refine ⟨M.integral_add _ _ v x.1, (M.rowHt_add _ _).trans (add_le_add_left (max_le ?_ ?_) _),
    X + -(X * (D * P * E) * X),
    M.integral_add _ _ x.1 (M.integral_neg _
      (M.integral_mul _ _ (M.integral_mul _ _ x.1 v) x.1)), ?_⟩
  · linarith [M.rowHt_mul D P, M.rowHt_mul (D*P) E, d.2, e.2]
  · exact x.2.trans (M.rowHt_nonneg _)
  · have t : (D * P * E) * X * (D * P * E) = 0 := by
      calc
        _ = (D * P) * (E * X * D) * (P * E) := by simp [mul_assoc]
        _ = _ := by simp [off]
    generalize D * P * E = R at *
    rw [add_mul, mul_add, neg_mul, mul_add, mul_assoc (X*R) X X, unit, mul_one,
      mul_assoc X R X, mul_assoc X (R*X), t]
    simp [add_comm]

theorem bits (he : Even (Nat.card S)) :
    ∃ (b : S → Bool) (f : S → S), (∀ i, f (f i) = i) ∧ ∀ i, b (f i) = !b i := by
  obtain ⟨m, e⟩ := he
  let g : S ≃ (Bool × Fin m) := Fintype.equivOfCardEq (by
    rw [Nat.card_eq_fintype_card] at e
    simp [e, two_mul])
  exact ⟨fun i => (g i).1, fun i => g.symm (!(g i).1, (g i).2), by simp, by simp⟩

theorem halves (M : RowHtModel K S) (he : Even (Nat.card S)) :
    ∃ D E X : Matrix S S K, Dot M D ∧ Dot M E ∧ Dot M X ∧ D + E = 1 ∧ X * X = 1 ∧
      D * E = 0 ∧ E * D = 0 ∧ D * X * D = 0 ∧ E * X * E = 0 := by
  obtain ⟨b, f, ff, bf⟩ := bits (S := S) he
  let D (j : Bool) : Matrix S S K := Matrix.diagonal (fun i => if b i = j then 1 else 0)
  let X : Matrix S S K := Matrix.of fun i j => if f i = j then 1 else 0
  have hd : ∀ j : Bool, ∀ i, (if b i = j then (1 : K) else 0) = 0 ∨
      (if b i = j then (1 : K) else 0) = 1 := by
    intro j i; split_ifs <;> simp
  have dot : ∀ j, Dot M (D j) := fun j => ⟨M.integral_diag _ (hd j), M.rowHt_diag01 _ (hd j)⟩
  have swap : ∀ j, D j * X * D j = 0 := by
    intro j
    ext i k
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, X,
      Matrix.of_apply, Matrix.zero_apply]
    by_cases h : f i = k
    · subst k; rw [bf]; cases b i <;> cases j <;> simp
    · simp [h]
  refine ⟨D true, D false, X, dot _, dot _, ⟨M.integral_perm f, M.rowHt_perm f⟩,
    ?_, ?_, ?_, ?_, swap _, swap _⟩
  · ext i k; cases h : b i <;> simp [D, h, Matrix.diagonal_apply, Matrix.one_apply]
  · ext i k; rw [Matrix.mul_apply, Finset.sum_eq_single (f i)]
    · simp [X, ff, Matrix.one_apply]
    · intro j _ h; simp [X, Ne.symm h]
    · simp
  all_goals
    ext i k; cases h : b i <;> simp [D, Matrix.diagonal_apply, h]
    rintro g rfl; simp_all

theorem four (M : RowHtModel K S) (he : Even (Nat.card S)) (P : Matrix S S K)
    (p : M.Integral P) :
    ∃ a b c d, (M.Integral a ∧ M.rowHt a ≤ M.rowHt P + 1 ∧ ∃ B, M.Integral B ∧ B * a = 1) ∧
      (M.Integral b ∧ M.rowHt b ≤ M.rowHt P + 1 ∧ ∃ B, M.Integral B ∧ B * b = 1) ∧
      (M.Integral c ∧ M.rowHt c ≤ M.rowHt P + 1 ∧ ∃ B, M.Integral B ∧ B * c = 1) ∧
      (M.Integral d ∧ M.rowHt d ≤ M.rowHt P + 1 ∧ ∃ B, M.Integral B ∧ B * d = 1) ∧
      P = (a + b) + (c + d) := by
  obtain ⟨D, E, X, d, e, x, one, xx, de, ed, ds, es⟩ := halves M he
  refine ⟨_, _, _, _,
    gate M P D D X p d d x xx ds,
    gate M P E E (-X) p e e (dot_neg M x) (by simp [xx]) (by simp [es]),
    gate M P D E 1 p d e (dot_one M) (by simp) (by simp [ed]),
    gate M P E D (-1) p e d (dot_neg M (dot_one M)) (by simp) (by simp [de]), ?_⟩
  conv_lhs => rw [← one_mul P, ← mul_one ((1 : Matrix S S K)*P), ← one]
  rw [add_mul, add_mul, mul_add, mul_add]
  abel

end Conjectures.Bsd.UpperAirSqVfV1.VfForge.FourPf

theorem Conjectures.Bsd.UpperSvVfForgeFour : (Conjectures.Bsd.UpperAirSqVfV1.VfForge.SvVfForgeFour) := by
  intro K S _ _ _ M he
  exact ⟨Conjectures.Bsd.UpperAirSqVfV1.VfForge.FourPf.halves M he,
    fun P D E X p d e x u o => Conjectures.Bsd.UpperAirSqVfV1.VfForge.FourPf.gate M P D E X p d e x u o,
    fun P p => Conjectures.Bsd.UpperAirSqVfV1.VfForge.FourPf.four M he P p⟩
