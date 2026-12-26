import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.Orders

/-!
# Lowest-degree blocks of a centred substitution

Multiplication adds the lowest possible total degrees. At that degree
only the lowest homogeneous parts contribute. This makes the diagonal of
an arbitrary product depend just on the scalar weights at the origin and
the Jacobian matrices.
-/

noncomputable section
open scoped Classical BigOperators Kronecker
open MvPolynomial Finset TgfqtShortProof

namespace RootTransfer

variable {σ I R : Type} [CommRing R] {N r s : ℕ}

theorem degree_one {d : Idx σ} (h : d.degree = 1) :
    ∃ i, d = Finsupp.single i 1 := by
  induction d using Finsupp.induction with
  | zero => simp at h
  | single_add i a f _ ha _ =>
    rw [map_add,Finsupp.degree_single] at h
    rw [(Finsupp.degree_eq_zero_iff f).mp (by omega),add_zero,show a=1 by omega]
    exact ⟨i,rfl⟩

def leading (r : ℕ) (P Q : MvPolynomial σ R) : Prop :=
  ∀ d : Idx σ, d.degree ≤ r → P.coeff d = Q.coeff d ∧ (d.degree < r → P.coeff d = 0)

namespace leading

variable {P Q U V : MvPolynomial σ R}

theorem at_const (P : MvPolynomial σ R) : leading 0 P (C (constantCoeff P)) := by
  intro d h
  rw [(Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero h)]
  simp [constantCoeff_eq]

theorem one : leading 0 (1 : MvPolynomial σ R) 1 := fun _ _ => ⟨rfl,by omega⟩

theorem mul (h : leading r P Q) (g : leading s U V) : leading (r+s) (P*U) (Q*V) := by
  intro d hd
  have ht (x : Idx σ × Idx σ) (hx : x ∈ HasAntidiagonal.antidiagonal d) :
      P.coeff x.1 * U.coeff x.2 = Q.coeff x.1 * V.coeff x.2 ∧
      (d.degree < r+s → P.coeff x.1 * U.coeff x.2 = 0) := by
    have he : x.1.degree + x.2.degree = d.degree := by
      rw [← map_add,HasAntidiagonal.mem_antidiagonal.mp hx]
    by_cases hl : x.1.degree < r
    · obtain ⟨heq,hz⟩ := h x.1 hl.le
      rw [← heq,hz hl,zero_mul,zero_mul]
      simp
    by_cases hr : x.2.degree < s
    · obtain ⟨heq,hz⟩ := g x.2 hr.le
      rw [← heq,hz hr,mul_zero,mul_zero]
      simp
    rw [(h x.1 (by omega)).1,(g x.2 (by omega)).1]
    exact ⟨rfl,fun hlt => by omega⟩
  rw [coeff_mul,coeff_mul]
  exact ⟨sum_congr rfl fun x hx => (ht x hx).1,fun hlt => sum_eq_zero fun x hx => (ht x hx).2 hlt⟩

theorem pow (h : leading r P Q) (k : ℕ) : leading (k*r) (P^k) (Q^k) := by
  induction k with
  | zero => rw [zero_mul,pow_zero,pow_zero]; exact one
  | succ k ih => rw [Nat.succ_mul,pow_succ,pow_succ]; exact ih.mul h

theorem prod {f g : I → MvPolynomial σ R} {w : I → ℕ} {A : Finset I}
    (h : ∀ i ∈ A, leading (w i) (f i) (g i)) :
    leading (∑ i ∈ A, w i) (∏ i ∈ A, f i) (∏ i ∈ A, g i) := by
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty,prod_empty]; exact one
  | @insert a A ha ih =>
    rw [prod_insert ha,prod_insert ha,sum_insert ha]
    exact (h _ (mem_insert_self _ _)).mul (ih fun i hi => h _ (mem_insert_of_mem hi))

theorem mon {H G : σ → MvPolynomial σ R} (h : ∀ a, leading 1 (H a) (G a)) (d : Idx σ) :
    leading d.degree (mono H d) (mono G d) := by
  rw [Finsupp.degree_apply,mono,mono]
  apply leading.prod
  intro a _
  simpa using (h a).pow (d a)

end leading

variable [Fintype σ]

def linear (M : Matrix σ σ R) (i : σ) : MvPolynomial σ R :=
  ∑ j, C (M i j) * X j

def jac (H : σ → MvPolynomial σ R) : Matrix σ σ R :=
  .of fun i j => (H i).coeff (Finsupp.single j 1)

theorem linear_zero (M : Matrix σ σ R) (i : σ) : constantCoeff (linear M i) = 0 := by
  simp [linear]

theorem linear_coeff (M : Matrix σ σ R) (i j : σ) :
    (linear M i).coeff (Finsupp.single j 1) = M i j := by
  simp [linear,coeff_C_mul,coeff_X,Finsupp.single_eq_single_iff]

theorem leading_linear {H : σ → MvPolynomial σ R} (h : ∀ i, constantCoeff (H i) = 0) (i : σ) :
    leading 1 (H i) (linear (jac H) i) := by
  intro d hd
  rcases eq_or_lt_of_le hd with he|hl
  · obtain ⟨j,rfl⟩ := degree_one he
    exact ⟨(linear_coeff (jac H) i j).symm,fun h => by omega⟩
  rw [(Finsupp.degree_eq_zero_iff _).mp (by omega : d.degree = 0),← constantCoeff_eq,
    ← constantCoeff_eq,h,linear_zero]
  simp

theorem linear_deg [Nontrivial R] (M : Matrix σ σ R) (i : σ) : (linear M i).totalDegree ≤ 1 := by
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

theorem linear_comp (M A : Matrix σ σ R) (i : σ) :
    bind₁ (linear A) (linear M i) = linear (M*A) i := by
  simp only [linear,map_sum,map_mul,bind₁_C_right,bind₁_X_right,Matrix.mul_apply,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem subst_linear [Nontrivial R] (M A : Matrix σ σ R) :
    subst N (linear M) * subst N (linear A) = subst N (linear (M*A)) := by
  rw [subst_mul (linear_deg M)]
  exact congrArg (subst N) (funext (linear_comp M A))

section Triangular

variable {L : Type} {w : L → ℕ}

def aligned (w : L → ℕ) (A B : Matrix L L R) : Prop :=
  ∀ i j, w j ≤ w i → A i j = B i j ∧ (w j < w i → A i j = 0)

namespace aligned

variable {A B D E : Matrix L L R} [Fintype L]

theorem mul (ha : aligned w A B) (hd : aligned w D E) : aligned w (A*D) (B*E) := by
  intro i j h
  have ht (a) : A i a * D a j = B i a * E a j ∧
      (w j < w i → A i a * D a j = 0) := by
    by_cases hl : w a < w i
    · obtain ⟨eq,hz⟩ := ha i a hl.le
      rw [← eq,hz hl,zero_mul,zero_mul]
      simp
    by_cases hr : w j < w a
    · obtain ⟨eq,hz⟩ := hd a j hr.le
      rw [← eq,hz hr,mul_zero,mul_zero]
      simp
    rw [(ha i a (by omega)).1,(hd a j (by omega)).1]
    exact ⟨rfl,fun _ => by omega⟩
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact ⟨sum_congr rfl fun a _ => (ht a).1,fun hlt => sum_eq_zero fun a _ => (ht a).2 hlt⟩

theorem trace (h : aligned w A B) : A.trace = B.trace :=
  Finset.sum_congr rfl fun i _ => (h i i le_rfl).1

theorem iterate [DecidableEq L] {F G : ℕ → Matrix L L R} (h : ∀ b, aligned w (F b) (G b))
    {m : ℕ} (hm : 0 < m) : aligned w (forward F m) (forward G m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl|hm'
    · simpa only [forward,mul_one] using h 0
    · exact (h m).mul (ih hm')

end aligned

end Triangular

def grade (x : I × Cut σ N) : ℕ := x.2.val.degree

theorem block_aligned {H : σ → MvPolynomial σ R} (h : ∀ a, constantCoeff (H a) = 0)
    (W : Matrix I I (MvPolynomial σ R)) :
    aligned grade (block N H W) (W.map constantCoeff ⊗ₖ subst N (linear (jac H))) := by
  intro i j hij
  have he := (leading.at_const (W i.1 j.1)).mul
    (leading.mon (leading_linear h) i.2.val)
  rw [zero_add] at he
  have ha := he j.2.val hij
  rw [coeff_C_mul] at ha
  exact ha

variable {p : ℕ} [Fact p.Prime] [DecidableEq σ] [Fintype I] [DecidableEq I]

theorem forward_linear (F : ℕ → Matrix σ σ ℂ_[p]) {m : ℕ} (hm : 0 < m) :
    forward (fun b => subst N (linear (F b))) m = subst N (linear (forward F m)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl|hm'
    · simp [forward]
    · rw [forward,forward,ih hm',subst_linear]

theorem trace_centred (N : ℕ) {H : ℕ → σ → Pol σ p}
    (h : ∀ b a, constantCoeff (H b a) = 0) (W : ℕ → Matrix I I (Pol σ p))
    {m : ℕ} (hm : 0 < m) :
    (forward (fun b => block N (H b) (W b)) m).trace =
      (forward (fun b => (W b).map constantCoeff) m).trace *
      (subst N (linear (forward (fun b => jac (H b)) m))).trace := by
  rw [(aligned.iterate (fun b => block_aligned (N:=N) (h b) (W b)) hm).trace,
    forward_kron,forward_linear _ hm,Matrix.trace_kronecker]

end RootTransfer
