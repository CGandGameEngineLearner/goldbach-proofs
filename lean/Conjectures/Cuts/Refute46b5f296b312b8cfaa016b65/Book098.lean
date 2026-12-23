import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book093
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book094
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section
universe u

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open scoped Classical
variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  [CharZero K] [IsAlgClosed F] [IsAlgClosed K] {n : ℕ}

theorem isolated_jet (hn : 0 < n)
    {ι : Type*} {w : ι → ℝ} {S : Finset ι} {A : ι → Verifier F n} {c : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hc : ∀ i ∈ S, (A i).cost c)
    (gap : Gap w (fun i => (A i).accept) Correct S)
    {X : PairIndex n → K} (hx : AlgebraicIndependent F X) :
    ∃ q d : ℕ, (q : ℝ) ≤ 2 * c ∧ d ≤ n * n ∧ n * n ≤ S.card * (n * n - d) ∧
      ∃ (σ : Type) (_ : Fintype σ) (J : Jet F (PairIndex n) σ q d)
        (m : Fin d → K) (y : σ → K) (pos : Pos n n → σ),
          y ∘ pos = beta X ∧ Isolated y (Ideal.span (Set.range (J.system X m))) := by
  obtain ⟨l, hl, hs, p, hp, he⟩ := specialization hn hw hc gap hx
  obtain ⟨i, d, hd, hr, b, y, H, h⟩ := path_cut hl p X (beta X) he
  obtain ⟨J, m, hJ⟩ := (p i).jet X b (beta X) y H h
  have size : ((p i).equations.length : ℝ) ≤ 2 * (p i).code.length := by
    exact_mod_cast (p i).equations_length
  exact ⟨_, d, size.trans (mul_le_mul_of_nonneg_left (hp i) (by norm_num)), hd,
    hr.trans (Nat.mul_le_mul_right _ hs), (p i).Unk, inferInstance, J, m, _, Sum.inl, rfl, hJ⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Filter
variable (F : Type*) [Field F]

def SupportPossible (ρ v : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (A : ι → Verifier F n),
      (Fintype.card ι : ℝ) ≤ (n : ℝ) ^ (ρ + ε) ∧ (∀ i, 0 ≤ w i) ∧ HasSum w 1 ∧
      (∀ i, (A i).cost ((n : ℝ) ^ (v + ε))) ∧ Accurate w (fun i => (A i).accept) Correct

def EntropyPossible (η v : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ (ι : Type) (_ : Countable ι) (w : ι → ℝ) (A : ι → Verifier F n),
      (∃ E, HasSum (fun i => -w i * Real.log (w i)) E ∧ E ≤ (η + ε) * Real.log n) ∧
      (∀ i, 0 ≤ w i) ∧ HasSum w 1 ∧ (∀ i, (A i).cost ((n : ℝ) ^ (v + ε))) ∧
      Accurate w (fun i => (A i).accept) Correct

def supportExponent (ρ : ℝ) := sInf {v : ℝ | SupportPossible F ρ v}
def entropyExponent (η : ℝ) := sInf {v : ℝ | EntropyPossible F η v}

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

open Filter Finset
open scoped Classical
variable {ι X J : Type*} {w : ι → ℝ} {accept : ι → X → Prop} {good : X → Prop}
  (hw : ∀ i, 0 ≤ w i) (hs : HasSum w 1) (ha : Accurate w accept good)

include hw hs ha in

private theorem detect [Fintype J] (x : X) (y : J → X) (hx : good x) (hy : ∀ j, ¬good (y j))
    (C : ℝ) (hc : ∀ i, accept i x → ((univ.filter (fun j => ¬accept i (y j))).card : ℝ) ≤ C) :
    (Fintype.card J : ℝ) ≤ 3 * C := by
  have hC : 0 ≤ C := by
    by_contra! h
    have hn (i) : ¬accept i x := fun hi =>
      h.not_ge ((Nat.cast_nonneg _).trans (hc i hi))
    have := ha x
    simp only [hx, iff_true, hn, ite_false, tsum_zero] at this
    norm_num at this
  let δ i j := (if accept i x then w i else 0) - (if accept i (y j) then w i else 0)
  have ht (i : ι) : ∑ j, δ i j ≤ C * w i := by
    by_cases hi : accept i x
    · have he (j) : δ i j = if ¬accept i (y j) then w i else 0 := by
        by_cases h : accept i (y j) <;> simp [δ, hi, h]
      simp_rw [he]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hc i hi) (hw i)
    · apply le_trans _ (mul_nonneg hC (hw i))
      apply sum_nonpos
      intro j _
      by_cases h : accept i (y j) <;> simp [δ, hi, h, hw]
  have bound (S : Finset ι) : (Fintype.card J : ℝ) * ((∑ i ∈ S, w i) - 2 / 3) ≤ C := by
    calc
      _ = ∑ _j : J, ((∑ i ∈ S, w i) - 2 / 3) := by simp only [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ j, ∑ i ∈ S, δ i j := by
        apply sum_le_sum
        intro j _
        simpa only [δ, sum_sub_distrib] using retained_gap hw hs ha S hx (hy j)
      _ = ∑ i ∈ S, ∑ j, δ i j := sum_comm
      _ ≤ ∑ i ∈ S, C * w i := sum_le_sum (fun i _ => ht i)
      _ ≤ C := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right hC (sum_le_hasSum S (fun i _ => hw i) hs)
  have htend : Tendsto (fun S : Finset ι => ∑ i ∈ S, w i) atTop (nhds 1) := hs
  have := le_of_tendsto ((htend.sub_const (2 / 3)).const_mul (Fintype.card J : ℝ))
    (Eventually.of_forall bound)
  linarith

variable {F : Type*} [Field F] {n : ℕ}

private def wrong (p : Rectangle.Pos n n) (i : Index n) : F :=
  if i = (2, p) then 1 else 0

private theorem wrong_not_correct (p : Rectangle.Pos n n) : ¬ Correct (wrong (F := F) p) := by
  intro h
  have := h p.1 p.2
  simp [wrong, Prod.ext_iff] at this

include hw hs in

theorem read_bound (A : ι → Verifier F n) {c : ℝ} (hc : ∀ i, (A i).cost c)
    (ha : Accurate w (fun i => (A i).accept) Correct) : (n : ℝ) ^ 2 ≤ 9 * c := by
  let z : Index n → F := fun _ => 0
  have hz : Correct z := by simp [Correct, z]
  have h : (Fintype.card (Rectangle.Pos n n) : ℝ) ≤ 3 * (3 * c) := by
    apply detect hw hs ha z wrong hz wrong_not_correct (3 * c)
    intro i hi
    obtain ⟨W, hW, hread⟩ := (A i).read (hc i) hi
    apply le_trans _ hW
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun p => (2, p))
    · intro p hp
      by_contra hn
      apply (mem_filter.mp hp).2
      apply hread
      intro j hj
      have : j ≠ (2, p) := by rintro rfl; exact hn hj
      simp [wrong, z, this]
    · exact fun _ _ _ _ he => congrArg Prod.snd he
  simp only [Rectangle.Pos, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  linarith

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

open scoped Classical
variable {F : Type*} {n t : ℕ}

private def Instruction.raise : Instruction F n t → Instruction F n (t + 1)
  | .eq a b => .eq a.raise b.raise
  | .ne a b => .ne a.raise b.raise
  | .op f a b c => .op f a.raise b.raise c.raise
  | .div a b c => .div a.raise b.raise c.raise

namespace Tree

variable [Field F]
private abbrev Code (F : Type*) (n t : ℕ) := List (Instruction F n t)

private def paths {t : ℕ} : Tree F n t → Code F n t → Verifier F n
  | .yes, p => [⟨t, p⟩]
  | .no, _ => []
  | .test a b u v, p => paths u (.eq a b :: p) ++ paths v (.ne a b :: p)
  | .op f a b u, p => paths u (.op f a.raise b.raise (.aux (Fin.last t)) :: p.map Instruction.raise)
  | .divide a b u v, p => paths v (.eq b (.scalar 0) :: p) ++
      paths u (.div a.raise b.raise (.aux (Fin.last t)) :: p.map Instruction.raise)

private theorem paths_length (u : Tree F n t) (p : Code F n t) (q : Path F n)
    (h : q ∈ paths u p) : q.code.length ≤ p.length + u.depth := by
  induction u with
  | yes =>
    simp only [paths, List.mem_singleton] at h
    subst q
    simp [depth]
  | no => simp [paths] at h
  | test _ _ _ _ hu hv =>
    rcases List.mem_append.mp h with hl|hr
    · have := hu _ hl
      simp only [depth, List.length_cons] at *
      omega
    · have := hv _ hr
      simp only [depth, List.length_cons] at *
      omega
  | op _ _ _ _ hu =>
    have := hu _ h
    simp only [depth, List.length_cons, List.length_map] at *
    omega
  | divide _ _ _ _ hu hv =>
    rcases List.mem_append.mp h with hl|hr
    · have := hv _ hl
      simp only [depth, List.length_cons] at *
      omega
    · have := hu _ hr
      simp only [depth, List.length_cons, List.length_map] at *
      omega

private def valid (p : Code F n t) (x : Index n → F) (w : Fin t → F) :=
  ∀ i ∈ p, i.holds x w

private theorem valid_cons (p : Code F n t) (i : Instruction F n t) (x w) :
    valid (i::p) x w ↔ i.holds x w ∧ valid p x w := by
  simp [valid]

private theorem valid_raise (p : Code F n t) (x w) :
    valid (p.map Instruction.raise) x w ↔ valid p x (Fin.init w) := by
  have h (i : Instruction F n t) : i.raise.holds x w ↔ i.holds x (Fin.init w) := by
    cases i <;> simp [Instruction.raise, Instruction.holds]
  simp only [valid, List.forall_mem_map, h]

private theorem append (A B : Verifier F n) (x) :
    (A++B).accept x ↔ A.accept x ∨ B.accept x := by
  simp only [Verifier.accept, List.mem_append, or_and_right, exists_or]

omit [Field F] in
private theorem exists_snoc (P : (Fin (t + 1) → F) → Prop) :
    (∃ w, P w) ↔ ∃ w : Fin t → F, ∃ y, P (Fin.snoc w y) := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨Fin.init w, w (Fin.last t), by rwa [Fin.snoc_init_self]⟩
  · rintro ⟨w, y, hy⟩
    exact ⟨_, hy⟩

private theorem branch {α : Type*} (P C U V : α → Prop) :
    (∃ w, (P w ∧ C w) ∧ U w) ∨ (∃ w, (¬P w ∧ C w) ∧ V w) ↔
      ∃ w, C w ∧ (if P w then U w else V w) := by
  rw [← exists_or]
  apply exists_congr
  intro w
  by_cases h : P w <;> simp [h]

private theorem paths_accept (u : Tree F n t) (p : Code F n t) (x : Index n → F) :
    (paths u p).accept x ↔ ∃ w, valid p x w ∧ u.run x w := by
  induction u with
  | yes => simp [paths, Verifier.accept, Path.accept, valid, run]
  | no => simp [paths, Verifier.accept, run]
  | test a b u v hu hv =>
    simp only [paths, append, hu, hv, valid_cons, Instruction.holds, run]
    exact branch _ _ _ _
  | op f a b u hu =>
    rw [paths, hu, exists_snoc]
    simp only [valid_cons, valid_raise, Instruction.holds, Operand.eval_raise, Operand.eval.eq_3,
      Fin.init_snoc, Fin.snoc_last, and_assoc, exists_eq_left', run]
  | divide a b u v hu hv =>
    rw [paths, append, hu, hv, exists_snoc]
    simp only [valid_cons, valid_raise, Instruction.holds, Operand.eval_raise, Operand.eval.eq_1, Operand.eval.eq_3,
      Fin.init_snoc, Fin.snoc_last, and_assoc, exists_and_left, exists_eq_left', run]
    simpa only [and_assoc] using branch (fun w => b.eval x w = 0) (valid p x)
      (v.run x) (fun w => u.run x (Fin.snoc w (a.eval x w / b.eval x w)))

theorem simulate (u : Tree F n t) : ∃ A : Verifier F n, A.cost u.depth ∧ A.accept = u.accept := by
  refine ⟨paths u [], ?_, funext fun x => propext ?_⟩
  · intro q h
    have hh := paths_length u [] q h
    simp only [List.length_nil, zero_add] at hh
    exact_mod_cast hh
  · simp [paths_accept, accept, valid]

end Tree
end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

open scoped Classical
variable {F : Type*} [Field F] {n m : ℕ} {T : Set (Poly F n)}

private def Implements (m : ℕ) (T : Set (Poly F n)) : Prop :=
  ∃ w : (Index n → F) → Fin m → F,
    (∀ a ∈ T, ∃ b : Operand F n m, ∀ x, b.eval x (w x) = MvPolynomial.eval x a) ∧
    ∀ next : Tree F n m, ∃ v : Tree F n 0,
      v.depth = m + next.depth ∧ ∀ x, v.accept x ↔ next.run x (w x)

private theorem Implements.step (h : Implements m T) (f : Op)
    {a b : Poly F n} (ha : a ∈ T) (hb : b ∈ T) : Implements (m + 1) (insert (f.eval a b) T) := by
  obtain ⟨w, read, attach⟩ := h
  obtain ⟨u, hu⟩ := read _ ha
  obtain ⟨v, hv⟩ := read _ hb
  let val x := f.eval (u.eval x (w x)) (v.eval x (w x))
  let reg (x : Index n → F) : Fin (m + 1) → F := Fin.snoc (w x) (val x)
  refine ⟨reg, ?_, ?_⟩
  · rintro q (rfl | hq)
    · refine ⟨.aux (Fin.last m), fun x => ?_⟩
      change reg x (Fin.last m) = _
      simp only [reg, Fin.snoc_last, val, hu, hv]
      cases f <;> simp [Op.eval]
    · obtain ⟨s, hs⟩ := read _ hq
      exact ⟨s.raise, fun x => by simp [reg, hs]⟩
  · intro next
    obtain ⟨t, ht, he⟩ := attach (.op f u v next)
    exact ⟨t, by rw [ht, Tree.depth]; omega, he⟩

private theorem implements (h : Integral.Build (inputs F n) m T) : Implements m T := by
  induction h with
  | nil =>
    refine ⟨fun _ => Fin.elim0, ?_, ?_⟩
    · rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨.scalar a, by simp [Operand.eval]⟩
      · exact ⟨.input i, by simp [Operand.eval]⟩
    · intro next
      refine ⟨next, by simp, fun x => ?_⟩
      exact ⟨fun ⟨w, hw⟩ => Subsingleton.elim w Fin.elim0 ▸ hw, fun h => ⟨_, h⟩⟩
  | add _ ha hb ih => exact ih.step .add ha hb
  | sub _ ha hb ih => exact ih.step .sub ha hb
  | mul _ ha hb ih => exact ih.step .mul ha hb

private theorem tests {j : ℕ} (l r : Fin j → Operand F n m) :
    ∃ v : Tree F n m, v.depth = j ∧ ∀ x w, v.run x w ↔ ∀ i, (l i).eval x w = (r i).eval x w := by
  induction j with
  | zero => exact ⟨.yes, rfl, by simp [Tree.run]⟩
  | succ j ih =>
    obtain ⟨v, hv, he⟩ := ih (l ∘ Fin.succ) (r ∘ Fin.succ)
    refine ⟨.test (l 0) (r 0) v .no, by simp [Tree.depth, hv], fun x w => ?_⟩
    rw [Fin.forall_fin_succ]
    by_cases h : (l 0).eval x w = (r 0).eval x w <;> simp [Tree.run, h, he]

theorem Test.tree (A : Test F n) {c : ℝ} (hc : A.cost c) :
    ∃ v : Tree F n 0, (v.depth : ℝ) ≤ c ∧ v.accept = A.accept := by
  obtain ⟨m, T, hb, ha, hc⟩ := hc
  obtain ⟨w, read, attach⟩ := implements hb
  choose l left using fun i => read _ (ha i).1
  choose r right using fun i => read _ (ha i).2
  obtain ⟨t, ht, he⟩ := tests l r
  obtain ⟨v, hv, hv'⟩ := attach t
  refine ⟨v, by simpa only [hv, ht, Nat.cast_add] using hc, funext fun x => propext ?_⟩
  simp only [hv', he, left, right, Test.accept]

theorem Test.simulate (A : Test F n) {c : ℝ} (hc : A.cost c) :
    ∃ V : Verifier F n, V.cost c ∧ V.accept = A.accept := by
  obtain ⟨t, ht, e⟩ := A.tree hc
  obtain ⟨v, hv, e'⟩ := t.simulate
  exact ⟨v, fun i hi => (hv i hi).trans ht, e'.trans e⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

def projection {F : Type*} [Field F] {n : ℕ} (P : Matrix (Pos n n) (Pos n n) F) :
    Coordinates n n n → F :=
  fun (x, y, z) => if x.2 = y.1 then P z (x.1, y.2) else 0

def Projected (F : Type*) [Field F] (n q r : ℕ) : Prop :=
  ∃ P : Matrix (Pos n n) (Pos n n) F, q ≤ P.rank ∧
    ZClosure (rankSet F n n n r) (projection P)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Finset
open scoped Classical

variable {F : Type*} [Field F] {I : Type} [Fintype I]

theorem pivots (v : I → ℕ) (P : Matrix I I F) {q : ℕ} (hq : q ≤ P.rank) :
    ∃ (S : Finset I) (A : Matrix I I F), S.card = q ∧
      (∀ i, (A * P) i i = if i ∈ S then 1 else 0) ∧
      ∀ i j, v j < v i → (A * P) i j = 0 := by
  let V := Submodule.span F (Set.range P.row)
  let t : Finset I := {i | ∃ w ∈ V, w i ≠ 0 ∧ ∀ j, v j < v i → w j = 0}
  let f : V →ₗ[F] (t → F) :=
    { toFun := fun w i => w.val i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro w hw
    have hz : f w = 0 := hw
    change w = 0
    apply Subtype.ext
    funext i
    change w.val i = 0
    by_contra h
    let U : Finset I := {j | w.val j ≠ 0}
    obtain ⟨j, hj, hmin⟩ := U.exists_min_image v ⟨i, by simp [U, h]⟩
    have hj' : w.val j ≠ 0 := (mem_filter.mp hj).2
    have hlead : j ∈ t := by
      refine mem_filter.mpr ⟨mem_univ _, w.val, w.property, hj', fun l hl => ?_⟩
      by_contra hn
      exact hl.not_ge (hmin l (by simp [U, hn]))
    exact hj' (congrFun hz ⟨j, hlead⟩)
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Matrix.rank_eq_finrank_span_row] at hq
  obtain ⟨S, hS, he⟩ := exists_subset_card_eq (show q ≤ t.card by simpa using hq.trans hdim)
  have hl (i : I) : ∃ w ∈ V, (w i = if i ∈ S then 1 else 0) ∧ ∀ j, v j < v i → w j = 0 := by
    by_cases hi : i ∈ S
    · obtain ⟨w, hw, hi', hj⟩ := (mem_filter.mp (hS hi)).2
      exact ⟨(w i)⁻¹ • w, V.smul_mem _ hw, by simp [hi, hi'], fun j h => by simp [hj j h]⟩
    · exact ⟨0, V.zero_mem, by simp [hi], fun _ _ => rfl⟩
  choose w hw hdiag htri using hl
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun _).mp (hw i)
  let A : Matrix I I F := c
  have heq (i j) : (A * P) i j = w i j := by
    rw [Matrix.mul_apply]
    simpa only [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row] using congrFun (hc i) j
  exact ⟨S, A, he, by simpa only [heq] using hdiag, by simpa only [heq] using htri⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Finset
open scoped Classical

variable {F : Type*} [Field F] {n q r : ℕ}

private def transform (a b : Fin n → F) (P : Matrix (Pos n n) (Pos n n) F)
    (v : Coordinates n n n → F) : Coordinates n n n → F :=
  fun (x, y, z) => a x.1 * b y.2 * ∑ o, P z o * v (x, y, o)

private theorem transform_rank (a b : Fin n → F) (P : Matrix (Pos n n) (Pos n n) F)
    {v : Coordinates n n n → F} (h : v ∈ rankSet F n n n r) :
    transform a b P v ∈ rankSet F n n n r := by
  obtain ⟨A, B, C, h⟩ := h
  refine ⟨fun i x => a x.1 * A i x, fun i y => b y.2 * B i y, fun i z => ∑ o, P z o * C i o, ?_⟩
  intro x y z
  simp only [transform, ← h, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

open MvPolynomial in
private theorem transform_closure (a b : Fin n → F) (P : Matrix (Pos n n) (Pos n n) F)
    {v : Coordinates n n n → F} (h : ZClosure (rankSet F n n n r) v) :
    ZClosure (rankSet F n n n r) (transform a b P v) := by
  intro p hp
  let f : Coordinates n n n → MvPolynomial (Coordinates n n n) F :=
    fun (x, y, z) => C (a x.1 * b y.2) * ∑ o, C (P z o) * X (x, y, o)
  have he (u : Coordinates n n n → F) : eval u (eval₂ C f p) = eval (transform a b P u) p := by
    rw [hom_eval₂, show (eval u).comp C = RingHom.id F by ext; simp]
    have hh : (fun i => eval u (f i)) = transform a b P u := by
      funext ⟨x, y, z⟩
      simp [transform, f]
    rw [hh]
    rfl
  rw [← he]
  exact h _ fun u hu => (he u).trans (hp _ (transform_rank _ _ _ hu))

private def degree (i : Pos n n) := (finProdFinEquiv i).val

theorem Projected.cells [Infinite F] (h : Projected F n q r) :
    ∃ S : Finset (Pos n n), S.card = q ∧
      ZClosure (rankSet F n n n r) (coefficients (mask (ordinary F n n n) S)) := by
  obtain ⟨P, hq, hP⟩ := h
  obtain ⟨S, A, he, hd, ht⟩ := pivots degree P hq
  let path : Coordinates n n n → Polynomial F := fun (x, y, z) =>
    Polynomial.C (projection (A * P) (x, y, z)) * Polynomial.X ^ (degree (x.1, y.2) - degree z)
  have hs (t : F) (hne : t ≠ 0) : ZClosure (rankSet F n n n r) (fun i => (path i).eval t) := by
    let a (i : Fin n) := t ^ (n * i.val)
    let b (j : Fin n) := t ^ j.val
    let L : Matrix (Pos n n) (Pos n n) F := fun z o => (t ^ degree z)⁻¹ * A z o
    convert transform_closure a b L hP using 1
    funext ⟨x, y, z⟩
    simp only [path, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      transform, projection]
    by_cases hh : x.2 = y.1
    · simp only [ite_eq_left hh, L, mul_assoc, ← mul_sum]
      rw [← Matrix.mul_apply]
      by_cases hlt : degree (x.1, y.2) < degree z
      · simp [ht z (x.1, y.2) hlt]
      · rw [pow_sub₀ t hne (le_of_not_gt hlt)]
        change _ * (t ^ (y.2.val + n * x.1.val) * _) = _
        rw [pow_add]
        unfold a b
        ring
    · simp [hh]
  have hzero : (fun i => (path i).eval 0) = coefficients (mask (ordinary F n n n) S) := by
    funext ⟨x, y, z⟩
    simp only [path, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      projection, coefficients, mask, ordinary]
    by_cases hxy : x.2 = y.1
    · by_cases he : (x.1, y.2) = z
      · subst z
        simp [hd, hxy]
      · have he' : degree (x.1, y.2) ≠ degree z := fun h => he (finProdFinEquiv.injective (Fin.ext h))
        have hn : ¬ (x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2) := fun h => he (Prod.ext h.1 h.2.2)
        rw [ite_eq_right hn, ite_eq_left hxy]
        rcases lt_or_gt_of_ne he' with hl | hl
        · rw [ht _ _ hl, zero_mul]
        · rw [zero_pow (by omega), mul_zero]
    · simp [hxy]
  refine ⟨S, he, ?_⟩
  rw [← hzero]
  have hc := Speedup.path_closure (A := {v | ZClosure (rankSet F n n n r) v})
    path Polynomial.X Polynomial.X_ne_zero (fun t h => hs t (by simpa using h))
  exact fun p hp => hc p (fun _ h => h p hp)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Finset MvPolynomial
open scoped Classical

variable {F K E : Type*} [Field F] [Field K] [Field E] {n q r : ℕ}

theorem rank_minor {I : Type} [Fintype I] [DecidableEq I] (S : Finset I) (P : Matrix I I F)
    (h : ∀ i ∈ S, ∀ j ∈ S, P i j = if i = j then 1 else 0) : S.card ≤ P.rank := by
  let f : ↥S → I := Subtype.val
  have he : P.submatrix f f = 1 := by
    ext i j
    simp [Matrix.submatrix_apply, h _ i.property _ j.property, f, Matrix.one_apply]
  simpa only [he, Matrix.rank_one, Fintype.card_coe] using P.rank_submatrix_le f f

theorem Projected.descend [Infinite F] (f : F →+* K) (h : Projected K n q r) : Projected F n q r := by
  have : Infinite K := Infinite.of_injective f f.injective
  obtain ⟨S, he, hS⟩ := h.cells
  let P : Matrix (Pos n n) (Pos n n) F := fun i j => if i = j ∧ j ∈ S then 1 else 0
  have hr : S.card ≤ P.rank := rank_minor S P (fun _ _ _ hj => by simp [P, hj])
  refine ⟨P, he ▸ hr, ?_⟩
  have hc : f ∘ projection P = coefficients (mask (ordinary K n n n) S) := by
    funext ⟨x, y, z⟩
    simp only [Function.comp_apply, projection, P, apply_ite f, map_one, map_zero, coefficients, mask, ordinary,
      ← ite_and, Prod.ext_iff]
    congr 1
    exact propext (by grind)
  intro p hp
  apply f.injective
  rw [map_zero, eval₂_comp, hc, ← eval_map]
  exact hS _ (fun z hz => by rw [eval_map]; exact Border.identity_of_rank hp f hz)

theorem specialize_rank [Infinite K] [Algebra K E] (A : Subalgebra K E) (ρ : A →ₐ[K] K)
    (T : Coordinates n n n → A) (h : (fun z => (T z : E)) ∈ rankSet E n n n r) :
    ZClosure (rankSet K n n n r) (ρ ∘ T) := by
  intro p hp
  have he := Border.identity_of_rank hp (algebraMap K E) h
  have hA : eval₂ (algebraMap K A) T p = 0 := by
    apply Subtype.val_injective
    change A.val.toRingHom _ = A.val.toRingHom 0
    rw [map_zero, hom_eval₂]
    exact he
  have hh := congrArg ρ.toRingHom hA
  rw [hom_eval₂, show ρ.toRingHom.comp (algebraMap K A) = RingHom.id K by ext; simp, map_zero] at hh
  exact hh

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Finset

variable {F K E : Type*} [Field F] [Infinite F] [Field K] [Algebra F K] [Field E] [Algebra K E]

theorem specialize_projection (A : Subalgebra K E) (hA : ∀ x : E, x ∈ A ∨ x⁻¹ ∈ A)
    (ρ : A →ₐ[K] K) {n r d : ℕ} (T : Pos n n → Pos n n → Pos n n → A)
    (hT : ∀ x y z, ρ (T x y z) = coefficients (ordinary K n n n) (x, y, z))
    (a b c : Fin r → Pos n n → E) (v : Fin d → Pos n n → Pos n n → E) (w : Fin d → Pos n n → E)
    (he : ∀ x y z, (T x y z : E) = (∑ i, a i x * b i y * c i z) + ∑ i, v i x y * w i z) :
    Projected F n (n * n - d) r := by
  classical
  have : Infinite K := Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  obtain ⟨S, P, hs, hP, hkill⟩ := eliminate A hA w
  let g := A.val.toRingHom
  let Q : Matrix (Pos n n) (Pos n n) K := fun i j => ρ (P i j)
  let v' : Coordinates n n n → A := fun (x, y, z) => ∑ o, P z o * T x y o
  have hq : S.card ≤ Q.rank := rank_minor S Q (fun i hi j hj => by simp [Q, hP i hi j hj])
  have hh : (fun z => (v' z : E)) ∈ rankSet E n n n r := by
    refine ⟨a, b, fun i z => ∑ o, (P z o : E) * c i o, fun x y z => ?_⟩
    have hz : (∑ o, (P z o : E) * (∑ i, v i x y * w i o)) = 0 := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_eq_zero
      intro i _
      simp_rw [mul_left_comm _ (v i x y), ← mul_sum, hkill, mul_zero]
    change _ = g (∑ o, P z o * T x y o)
    rw [map_sum]
    simp_rw [map_mul]
    change _ = ∑ o, (P z o : E) * (T x y o : E)
    simp only [he, mul_add, sum_add_distrib, hz, add_zero]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  have heq : ρ ∘ v' = projection Q := by
    funext ⟨x, y, z⟩
    simp only [v', projection, Function.comp_apply, map_sum, map_mul, hT, coefficients, ordinary]
    by_cases hxy : x.2 = y.1
    · have hj (o : Pos n n) : (x.1 = o.1 ∧ x.2 = y.1 ∧ y.2 = o.2) ↔ (x.1, y.2) = o := by
        simp [Prod.ext_iff, hxy]
      simp_rw [hj]
      simp [hxy, Q, mul_ite]
    · simp [hxy]
  have hl := specialize_rank A ρ v' hh
  rw [heq] at hl
  apply Projected.descend (algebraMap F K)
  exact ⟨Q, by simpa [Pos] using hs.trans hq, hl⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Finset Matrix
open scoped Matrix

variable {F K E : Type*} [Field F] [Infinite F] [Field K] [Algebra F K] [Field E] [Algebra K E]

theorem linearized_projection (A : Subalgebra K E) (hA : ∀ x : E, x ∈ A ∨ x⁻¹ ∈ A)
    (ρ : A →ₐ[K] K) {σ : Type} [Fintype σ] [DecidableEq σ] {n q d : ℕ}
    (pos : Pos n n → σ) (T : Pos n n → Pos n n → σ → A)
    (hT : ∀ x y z, ρ (T x y (pos z)) = coefficients (ordinary K n n n) (x, y, z))
    (J : Matrix σ σ E) (hJ : IsUnit J) (l₁ l₂ r₁ r₂ : Fin q → Pos n n → E)
    (c : Matrix σ (Fin q) E) (f : Matrix σ (Fin d) E) (m : Fin d → Pos n n → Pos n n → E)
    (he : ∀ x y i, (∑ t, J i t * (T x y t : E)) +
      (∑ j, c i j * (l₁ j x * r₂ j y + r₁ j x * l₂ j y)) = ∑ j, f i j * m j x y) :
    Projected F n (n * n - d) (2 * q) := by
  let B : Matrix σ σ E := ↑(hJ.unit⁻¹)
  have hi : B * J = 1 := by simpa [B] using hJ.unit.inv_mul
  let g (j : Fin q) (z : Pos n n) := -(B * c) (pos z) j
  rw [two_mul]
  apply specialize_projection A hA ρ (fun x y z => T x y (pos z)) hT
    (Fin.append l₁ r₁) (Fin.append r₂ l₂) (Fin.append g g) m (fun i z => (B * f) (pos z) i)
  intro x y z
  let X i := (T x y i : E)
  let Y j := l₁ j x * r₂ j y + r₁ j x * l₂ j y
  let Z j := m j x y
  have h : J *ᵥ X + c *ᵥ Y = f *ᵥ Z := funext (he x y)
  have hh := congrArg B.mulVec h
  rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hi, one_mulVec] at hh
  have hz := congrFun hh (pos z)
  change (T x y (pos z) : E) + ∑ j, (B * c) (pos z) j * Y j = ∑ j, (B * f) (pos z) j * m j x y at hz
  rw [eq_sub_of_add_eq hz, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, g, Y, mul_add, sum_add_distrib, mul_neg, sum_neg_distrib]
  simp only [mul_comm]
  abel

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
variable {F L E : Type u} [Field F] [Field L] [Algebra F L] {n : ℕ}

private theorem mixed_beta (X : PairIndex n → L) (x y z : Pos n n)
    (D D' : Derivation F L L)
    (h : ∀ i, D (X i) = if i = (0, x) then 1 else 0)
    (h' : ∀ i, D' (X i) = if i = (1, y) then 1 else 0) :
    D' (D (beta X z)) = coefficients (ordinary L n n n) (x, y, z) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  by_cases hz : z.1 = a
  · have first : D (beta X z) = X (1, b, z.2) := by
      simp [beta, map_sum, D.leibniz, smul_eq_mul, h, hz]
    rw [first, h']
    simp [coefficients, ordinary, hz, eq_comm]
  · have first : D (beta X z) = 0 := by
      simp [beta, map_sum, D.leibniz, smul_eq_mul, h, hz]
    simp [first, coefficients, Ne.symm hz]

variable [Infinite F] [CharZero L] [Field E] [Algebra L E] [Algebra F E] [IsScalarTower F L E]
    {σ : Type} [Fintype σ] [DecidableEq σ] {q d : ℕ}

theorem Jet.project (J : Jet F (PairIndex n) σ q d) (X : PairIndex n → L)
    (m : Fin d → L) {t : E} (b : Branch L E t) (Y : σ → b.ring) (pos : Pos n n → σ) (c : σ → L)
    (ht : Transcendental L t)
    (hy : ∀ j, b.res (Y (pos j)) = beta X j)
    (heq : ∀ i, aeval (fun j => (Y j : E)) (J.system X m i) = t * algebraMap L E (c i))
    (hinv : IsUnit (jacobian (J.system X m) (fun j => (Y j : E))))
    (hd : ∀ j : PairIndex n, ∃ D : Derivation F L L,
      (∀ i, D (X i) = if i = j then 1 else 0) ∧ ∀ i, D (c i) = 0) :
    Projected F n (n * n - d) (2 * q) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  choose D hX hc using hd
  choose H ext fixed using fun i => exists_derivation_extension ht (D i)
  let lift i := b.lift (H i) (D i) (ext i) (fixed i)
  let T (x y : Pos n n) (s : σ) := lift (1, y) (lift (0, x) (Y s))
  have sample (x y z : Pos n n) : b.res (T x y (pos z)) = coefficients (ordinary L n n n) (x, y, z) := by
    unfold T lift
    rw [b.specialize, b.specialize, hy]
    exact mixed_beta X x y z _ _ (hX (0, x)) (hX (1, y))
  let a (j : σ) : E := Y j
  let left (i : Fin 2) (j : Fin q) (x : Pos n n) := H (i, x) (aeval a ((J.left j).specialize X))
  let right (i : Fin 2) (j : Fin q) (x : Pos n n) := H (i, x) (aeval a ((J.right j).specialize X))
  refine linearized_projection b.ring b.val b.res pos T sample _ hinv
    (left 0) (left 1) (right 0) (right 1)
    (fun i j => algebraMap F E (J.c i j)) (fun i j => algebraMap F E (J.f i j))
    (fun j x y => H (1, y) (H (0, x) (algebraMap L E (m j)))) ?_
  intro x y i
  apply J.mixed X m a (H (0, x)) (H (1, y)) i
  · rw [heq, Derivation.leibniz, fixed, ext, hc, map_zero, smul_zero, smul_zero, add_zero, map_zero]
  · intro j
    rw [ext, hX]
    split_ifs <;> simp

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
variable {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [CharZero K] {n : ℕ}

theorem Jet.project_isolated {σ : Type} [Fintype σ] {q d : ℕ}
    (J : Jet F (PairIndex n) σ q d) (X : PairIndex n → K) (hx : AlgebraicIndependent F X)
    (m : Fin d → K) (y : σ → K) (pos : Pos n n → σ)
    (hy : y ∘ pos = beta X) (isolated : Isolated y (Ideal.span (Set.range (J.system X m)))) :
    Projected F n (n * n - d) (2 * q) := by
  classical
  have : Infinite F := Infinite.of_injective (fun n : ℕ => (n : F)) Nat.cast_injective
  let L := Free K σ
  let c := Free.point K σ
  let Y := algebraMap K L ∘ X
  let m' := algebraMap K L ∘ m
  have eq : MvPolynomial.map (algebraMap K L) ∘ J.system X m = J.system Y m' :=
    funext (J.map_system X m)
  have h := simple_lift (J.system X m) y isolated c (Free.independent K σ)
  dsimp only at h
  rw [eq] at h
  obtain ⟨E, field, alg, t, b, z, ht, hz, heq, hinv⟩ := h
  let _ : Algebra F E := ((algebraMap L E).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq' rfl
  refine J.project Y m' b z pos c ht ?_ heq hinv ?_
  · intro i
    have hi : y (pos i) = beta X i := congrFun hy i
    rw [hz, hi]
    simp only [beta, Y, L, Function.comp_apply, map_sum, map_mul]
  · intro j
    obtain ⟨D, hD⟩ := derivation_of_independent hx (fun i => if i = j then (1 : K) else 0)
    obtain ⟨d, hd, hc⟩ := Free.derivation σ D
    refine ⟨d, fun i => ?_, hc⟩
    change d (algebraMap K L (X i)) = _
    rw [hd, hD]
    split <;> simp

theorem gap_projection [IsAlgClosed F] (hn : 0 < n) {ι : Type*}
    {w : ι → ℝ} {S : Finset ι} {A : ι → Verifier F n} {c : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hc : ∀ i ∈ S, (A i).cost c)
    (gap : Gap w (fun i => (A i).accept) Correct S) :
    ∃ q r : ℕ, (r : ℝ) ≤ 4 * c ∧ n * n ≤ S.card * q ∧ Projected F n q r := by
  let X := Free.point F (PairIndex n)
  have hx := Free.independent F (PairIndex n)
  obtain ⟨q, d, hs, _, hd, σ, finite, J, m, y, pos, hy, hi⟩ := isolated_jet hn hw hc gap hx
  refine ⟨n * n - d, 2 * q, ?_, hd, J.project_isolated X hx m y pos hy hi⟩
  push_cast
  linarith

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

open Filter Finset
open scoped Classical
variable {ι X : Type*} {w : ι → ℝ} {E : ℝ}

theorem entropy_mass (hw : ∀ i, 0 ≤ w i) (hs : HasSum w 1)
    (he : HasSum (fun i => -w i * Real.log (w i)) E) (L : ℝ) :
    ∃ S : Finset ι, (∀ i ∈ S, 0 < w i) ∧ (S.card : ℝ) ≤ Real.exp L ∧
      (1 - ∑ i ∈ S, w i) * L ≤ E := by
  have hf := hs.summable.tendsto_cofinite_zero.eventually_lt_const (Real.exp_pos (-L))
  let S := (eventually_cofinite.mp hf).toFinset
  have hS (i) : i ∈ S ↔ Real.exp (-L) ≤ w i := by simp [S]
  have hm (T : Finset ι) : ∑ i ∈ T, w i ≤ 1 := sum_le_hasSum T (fun i _ => hw i) hs
  refine ⟨S, fun i hi => (Real.exp_pos _).trans_le ((hS i).mp hi), ?_, ?_⟩
  · have ht : ∑ _ ∈ S, Real.exp (-L) ≤ (1 : ℝ) :=
      (sum_le_sum (fun i hi => (hS i).mp hi)).trans (hm S)
    rw [sum_const, nsmul_eq_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos L)] at ht
    exact ht
  · have hr : HasSum (fun i => if i ∈ S then w i else 0) (∑ i ∈ S, w i) := by
      convert hasSum_sum_of_ne_finset_zero (L := .unconditional ι) (s := S) (f := fun i => if i ∈ S then w i else 0)
        (fun i hi => ite_eq_right hi) using 1
      simp
    apply hasSum_le _ ((hs.sub hr).mul_right L) he
    intro i
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, sub_self, zero_mul]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hw i))
        (Real.log_nonpos (hw i) (by simpa using hm {i}))
    · rw [ite_eq_right hi, sub_zero]
      rcases (hw i).eq_or_lt with hz | hp
      · simp [← hz]
      · have hh := Real.log_le_log hp (le_of_not_ge (mt (hS i).mpr hi))
        rw [Real.log_exp] at hh
        nlinarith only [hh, hp]

theorem entropy_gap {accept : ι → X → Prop} {good : X → Prop} {n : ℕ} {η ε : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : HasSum w 1) (ha : Accurate w accept good)
    (he : HasSum (fun i => -w i * Real.log (w i)) E) (hn : 2 ≤ n) (hη : 0 ≤ η)
    (hε : 0 < ε) (hb : E ≤ (η + ε / 4) * Real.log n) :
    ∃ S : Finset ι, S.Nonempty ∧ (S.card : ℝ) ≤ (n : ℝ) ^ (3 * η + ε) ∧ Gap w accept good S := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hl := Real.log_pos hn'
  obtain ⟨S, _, hc, hm⟩ := entropy_mass hw hs he (Real.log n * (3 * η + ε))
  have hmass : 2 / 3 < ∑ i ∈ S, w i := by
    by_contra! h
    have hx := mul_le_mul_of_nonneg_right (by linarith : 1 / 3 ≤ 1 - ∑ i ∈ S, w i)
      (by positivity : 0 ≤ Real.log n * (3 * η + ε))
    nlinarith only [hb, hm, hx, mul_pos hl hε]
  refine ⟨S, ?_, ?_, mass_gap hw hs ha S hmass⟩
  · exact nonempty_of_ne_empty (by rintro rfl; norm_num at hmass)
  · rwa [Real.rpow_def_of_pos (by linarith)]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Filter Finset
open scoped Classical
variable {F : Type*} [Field F] {n : ℕ}

private def constant (n : ℕ) (a : F) : Test F n :=
  ⟨1, fun _ => MvPolynomial.C a, fun _ => MvPolynomial.C 0⟩

private theorem const_accept (x : Index n → F) (a : F) :
    (constant n a).accept x ↔ a = 0 := by simp [Test.accept, constant]

private theorem const_cost (a : F) {c : ℝ} (h : 1 ≤ c) : (constant n a).cost c :=
  ⟨0, _, .nil, fun _ => ⟨.inl ⟨_, rfl⟩, .inl ⟨_, rfl⟩⟩, by simpa [constant] using h⟩

private def overhead (q : ℝ) :=
  -((2 / 3 - q) * Real.log (2 / 3 - q) + (1 / 3) * Real.log (1 / 3) + q * Real.log q)

private theorem mix {s c p q : ℝ} (h : Uniform F n s c p) (hc : 1 ≤ c)
    (hq : 0 < q) (hq' : q ≤ 2 / 3) (hg : 1 / 3 ≤ q - p * q) :
    ∃ (L : ℕ) (A : Fin L → Test F n) (w : Fin L → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ -(∑ i, w i * Real.log (w i)) ≤ overhead q + q * Real.log s ∧
      (∀ i, (A i).cost c) ∧
      ∀ x, (∑ i, if (A i).accept x ↔ Correct x then w i else 0) ≥ 2 / 3 := by
  obtain ⟨L, T, hL, hLs, hcost, on, off⟩ := h
  let A : Fin (L + 1 + 1) → Test F n := Fin.cons (constant n 0) (Fin.cons (constant n 1) T)
  let u := q / (L : ℝ)
  let w : Fin (L + 1 + 1) → ℝ := Fin.cons (2 / 3 - q) (Fin.cons (1 / 3) (fun _ => u))
  have pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hu : 0 ≤ u := (div_pos hq pos).le
  have hu' : (L : ℝ) * u = q := mul_div_cancel₀ q pos.ne'
  have mass : (∑ _ : Fin L, u) = q := by simp [hu']
  refine ⟨_, A, w, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.cases (sub_nonneg.mpr hq') (Fin.cases (by norm_num [w]) (fun _ => hu))
  · simp only [w, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mass]
    ring
  · simp only [w, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.sum_mul, mass]
    rw [show Real.log u = Real.log q - Real.log L from Real.log_div hq.ne' pos.ne']
    unfold overhead
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_log pos hLs) hq.le]
  · exact Fin.cases (const_cost 0 hc) (Fin.cases (const_cost 1 hc) hcost)
  · intro x
    simp only [A, w, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, const_accept, one_ne_zero]
    by_cases hx : Correct x
    · simp only [hx, on x hx, iff_true, ite_true, ite_false, mass]
      linarith
    · have loss : (∑ i, if (T i).accept x then u else 0) ≤ p * q := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        simpa only [mul_assoc, hu'] using mul_le_mul_of_nonneg_right (off x hx) hu
      have both : (∑ i, if ¬ (T i).accept x then u else 0) +
          (∑ i, if (T i).accept x then u else 0) = q := by
        rw [← mass, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : (T i).accept x <;> simp [hi]
      simp only [hx, iff_false, not_true_eq_false, ite_false, ite_true]
      linarith

theorem Support.entropy {ρ v η : ℝ} (h : Support F ρ v) (hρ : 0 ≤ ρ) (hv : 0 ≤ v)
    (hη : ρ / 3 ≤ η) : Entropy F η v := by
  intro ε hε
  let p := min (1 / 6 : ℝ) (ε / (4 * (ρ + 1)))
  have hp : 0 < p := by dsimp [p]; positivity
  have hp' : p ≤ 1 / 6 := min_le_left ..
  have hpρ : p * (4 * (ρ + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let q := 1 / 3 + p
  have hq : 0 < q := by dsimp [q]; linarith
  have hq' : q ≤ 1 / 2 := by dsimp [q]; linarith
  have hg : 1 / 3 ≤ q - p * q := by
    have := mul_le_mul_of_nonneg_left hq' hp.le
    dsimp [q] at this ⊢
    linarith
  have hrate : q * (ρ + ε) ≤ η + 3 * ε / 4 := by
    have := mul_le_mul_of_nonneg_right hq' hε.le
    dsimp [q] at this ⊢
    linarith
  have grow := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h ε hε p hp, eventually_ge_atTop 1, grow.eventually_ge_atTop (overhead q / (ε / 4))]
    with n hs hn he
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  obtain ⟨L, A, w, h₀, h₁, h₂, h₃, h₄⟩ := mix hs (Real.one_le_rpow hn' (by linarith)) hq (by linarith) hg
  refine ⟨L, A, w, h₀, h₁, h₂.trans ?_, h₃, h₄⟩
  have hc : overhead q ≤ Real.log n * (ε / 4) := (div_le_iff₀ (by positivity)).mp he
  rw [Real.log_rpow (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hrate (Real.log_nonneg hn')]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Finset
open scoped Classical

variable {A : Type*} [CommRing A] {n U R : ℕ}

def pad (f : Fin n → A) (i : Pos R U) : A :=
  if h : (finProdFinEquiv i).val < n then f ⟨(finProdFinEquiv i).val, h⟩ else 0

def row (x : Index n → A) (i : Fin R) (p : Pos U n) := pad (fun a => x (0, a, p.2)) (i, p.1)
def col (x : Index n → A) (j : Fin R) (p : Pos n U) := pad (fun b => x (1, p.1, b)) (j, p.2)
def block (x : Index n → A) (s : Pos R R) (p : Pos U U) :=
  pad (fun a => pad (fun b => x (2, a, b)) (s.2, p.2)) (s.1, p.1)

def left (R : ℕ) (x : Index n → A) (t : A) (p : Pos U n) :=
  ∑ i : Fin R, t ^ (R * i.val) * row x i p

def right (R : ℕ) (x : Index n → A) (t : A) (p : Pos n U) :=
  ∑ j : Fin R, t ^ j.val * col x j p

def claimed (R : ℕ) (x : Index n → A) (t : A) (p : Pos U U) :=
  ∑ s : Pos R R, t ^ (finProdFinEquiv s).val * block x s p

def residual (x : Index n → A) (p : Pos U U) (s : Pos R R) :=
  mm (row x s.1) (col x s.2) p - block x s p

theorem expand (x : Index n → A) (t : A) (p : Pos U U) :
    mm (left R x t) (right R x t) p - claimed R x t p =
      ∑ s : Pos R R, t ^ (finProdFinEquiv s).val * residual x p s := by
  simp only [residual, mul_sub, sum_sub_distrib, claimed]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [mm, left, right, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  change _ = t ^ (j.val + R * i.val) * _
  rw [pow_add]
  ring

variable {F : Type*} [Field F]

theorem complete {x : Index n → F} (h : Correct x) (p : Pos U U) (s : Pos R R) :
    residual x p s = 0 := by
  unfold residual mm row col block pad
  by_cases hi : (finProdFinEquiv (s.1, p.1)).val < n
  · by_cases hj : (finProdFinEquiv (s.2, p.2)).val < n
    · simp only [dite_eq_left hi, dite_eq_left hj]
      exact sub_eq_zero.mpr (h ⟨_, hi⟩ ⟨_, hj⟩)
    · simp only [dite_eq_left hi, dite_eq_right hj, mul_zero, sum_const_zero, sub_zero]
  · simp only [dite_eq_right hi, zero_mul, sum_const_zero, sub_zero]

private theorem reconstruct (hn : n ≤ R * U) {x : Index n → F}
    (h : ∀ (p : Pos U U) (s : Pos R R), residual x p s = 0) : Correct x := by
  let e (i : Fin n) : Pos R U := finProdFinEquiv.symm (Fin.castLE hn i)
  have he (f : Fin n → F) (i) : pad f (e i) = f i := by
    simp only [pad, e, Equiv.apply_symm_apply, Fin.val_castLE, dite_eq_left i.isLt, Fin.eta]
  intro i j
  have hh := h ((e i).2, (e j).2) ((e i).1, (e j).1)
  simpa only [residual, mm, row, col, block, Prod.mk.eta, he, sub_eq_zero] using hh

theorem sound (hn : n ≤ R * U) {L : ℕ} (v : Fin L ↪ F) (x : Index n → F) (hx : ¬ Correct x) :
    #{i | ∀ p : Pos U U, mm (left R x (v i)) (right R x (v i)) p = claimed R x (v i) p} < R * R := by
  by_contra! he
  let S : Finset (Fin L) := {i | ∀ p : Pos U U,
    mm (left R x (v i)) (right R x (v i)) p = claimed R x (v i) p}
  let e : Fin (R * R) ↪ ↥S := (Fin.castLEEmb (show R * R ≤ Fintype.card ↥S by
    rwa [Fintype.card_coe])).trans (Fintype.equivFin S).symm.toEmbedding
  apply hx
  apply reconstruct hn
  intro p s
  let c (i : Fin (R * R)) := residual x p (finProdFinEquiv.symm i)
  have hinj : Function.Injective (fun i => v (e i).val) :=
    v.injective.comp (Subtype.val_injective.comp e.injective)
  have hc : c = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hinj
    intro j
    rw [← finProdFinEquiv.sum_comp]
    simp only [c, Equiv.symm_apply_apply]
    rw [← expand, (mem_filter.mp (e j).property).2 p, sub_self]
  simpa only [c, Equiv.symm_apply_apply, Pi.zero_apply] using congrFun hc (finProdFinEquiv s)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Finset MvPolynomial
open scoped Classical

variable {F : Type*} [Field F] {n R U : ℕ}

def sketch (n R U : ℕ) (t : F) : Test F n :=
  ⟨U * U, fun i => mm (left R X (C t)) (right R X (C t)) (finProdFinEquiv.symm i),
    fun i => claimed R X (C t) (finProdFinEquiv.symm i)⟩

private theorem eval_pad (x : Index n → F) (z : Pos R U) (f : Fin n → Poly F n) :
    eval x (pad f z) = pad (fun i => eval x (f i)) z := by
  unfold pad; split <;> simp_all

theorem sketch_accept (x : Index n → F) (t : F) :
    (sketch n R U t).accept x ↔
      ∀ p : Pos U U, mm (left R x t) (right R x t) p = claimed R x t p := by
  unfold sketch Test.accept
  simp only [mm, left, right, claimed, row, col, block, map_sum, map_mul, map_pow, eval_C, eval_pad, eval_X]
  constructor
  · intro h p
    simpa only [Equiv.symm_apply_apply] using h (finProdFinEquiv p)
  · exact fun h i => h (finProdFinEquiv.symm i)

private theorem substitute {m : ℕ} (h : Integral.Computes F U U n m) {S : Set (Poly F n)}
    (A : Pos U n → Poly F n) (B : Pos n U → Poly F n)
    (hS : inputs F n ⊆ S) (hA : Set.range A ⊆ S) (hB : Set.range B ⊆ S) :
    CanMake S m (Set.range (mm A B)) := by
  let f := eval₂Hom (C : F →+* Poly F n) (Sum.elim A B)
  obtain ⟨V, hV, hout⟩ := h
  obtain ⟨W, hW, hm⟩ := hV.map (U := S) f (by
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · simpa [f] using hS (show C x ∈ inputs F n from Or.inl ⟨x, rfl⟩)
    · rcases x with x | x
      · simpa [f, Integral.input] using hA ⟨x, rfl⟩
      · simpa [f, Integral.input] using hB ⟨x, rfl⟩)
  refine ⟨m, le_rfl, W, hW, ?_⟩
  rintro _ ⟨p, rfl⟩
  simpa [mm, Integral.output, Integral.input, f] using hm _ (hout p)

private theorem pad_mem (z : Pos R U) (f : Fin n → Poly F n) (h : ∀ i, f i ∈ inputs F n) :
    pad f z ∈ inputs F n := by
  unfold pad
  split
  · exact h _
  · exact Or.inl ⟨0, map_zero _⟩

private theorem prepare {I J : Type} [Fintype I] [Fintype J]
    (t : F) (a : I → ℕ) (f : I → J → Poly F n) (h : ∀ i j, f i j ∈ inputs F n) :
    CanMake (inputs F n) (Fintype.card J * (Fintype.card I * 2))
      (Set.range (fun j => ∑ i, (C t) ^ (a i) * f i j)) := by
  apply CanMake.range
  intro j
  exact CanMake.linear (Or.inl ⟨0, map_zero _⟩) (fun i => Or.inl ⟨_, map_pow _ _ _⟩) (fun i => h i j)

theorem sketch_cost {m : ℕ} (h : Integral.Computes F U U n m) (t : F) :
    (sketch n R U t).cost (m + 4 * (R : ℝ) * U * n + 2 * ((R : ℝ) * U) ^ 2 + (U : ℝ) ^ 2) := by
  let A : Pos U n → Poly F n := left R X (C t)
  let B : Pos n U → Poly F n := right R X (C t)
  let E : Pos U U → Poly F n := claimed R X (C t)
  have hX (i) : X i ∈ inputs F n := Or.inr ⟨i, rfl⟩
  have hA : CanMake (inputs F n) (U * n * (R * 2)) (Set.range A) := by
    unfold A left
    simpa only [Pos, Fintype.card_prod, Fintype.card_fin] using
      prepare t (fun i : Fin R => R * i.val) (row (U := U) X) (fun _ _ => pad_mem _ _ (fun _ => hX _))
  have hB : CanMake (inputs F n) (n * U * (R * 2)) (Set.range B) := by
    unfold B right
    simpa only [Pos, Fintype.card_prod, Fintype.card_fin] using
      prepare t (fun i : Fin R => i.val) (col (U := U) X) (fun _ _ => pad_mem _ _ (fun _ => hX _))
  have hE : CanMake (inputs F n) (U * U * (R * R * 2)) (Set.range E) := by
    unfold E claimed
    simpa only [Pos, Fintype.card_prod, Fintype.card_fin] using
      prepare t (fun i : Pos R R => (finProdFinEquiv i).val) (block (U := U) X)
        (fun _ _ => pad_mem _ _ (fun _ => pad_mem _ _ (fun _ => hX _)))
  have hp := (hA.union hB).keep.trans (substitute h A B Set.subset_union_left
    (fun _ hx => Or.inr (Or.inl hx)) (fun _ hx => Or.inr (Or.inr hx)))
  obtain ⟨l, hl, V, hV, hv⟩ := hp.union hE
  refine ⟨l, V, hV, fun i => ⟨hv (Or.inl ⟨_, rfl⟩), hv (Or.inr ⟨_, rfl⟩)⟩, ?_⟩
  have hh := (Nat.cast_le (α := ℝ)).mpr hl
  change (l : ℝ) + (U * U : ℕ) ≤ _
  push_cast at hh ⊢
  linarith only [hh]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

open Filter Finset
open scoped Classical
variable {F : Type*} [Field F] {ρ η v : ℝ}

theorem Support.tree_possible (h : Support F ρ v) : TreeSupportPossible F ρ v := by
  intro ε hε
  filter_upwards [h ε hε (1 / 3) (by norm_num)] with n hn
  obtain ⟨L, A, hL, size, cost, on, off⟩ := hn
  choose V hv he using fun i => (A i).tree (cost i)
  have pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let u := (L : ℝ)⁻¹
  have mass : (∑ _ : Fin L, u) = 1 := by simp [u, pos.ne']
  refine ⟨Fin L, inferInstance, fun _ => u, fun _ => 0, V, by simpa using size, fun _ => (inv_pos.mpr pos).le,
    mass ▸ hasSum_fintype _, hv, ?_⟩
  intro x
  simp only [tsum_fintype, he]
  by_cases hx : Correct x
  · simp only [hx, on x hx, ite_true, mass]
    norm_num
  · simp only [hx, iff_false, ite_not]
    have loss : (∑ i, if (A i).accept x then u else 0) ≤ 1 / 3 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact (div_le_iff₀ pos).mpr (off x hx)
    have eq (i) : (if (A i).accept x then 0 else u) =
        u - (if (A i).accept x then u else 0) := by split <;> simp
    simp_rw [eq]
    rw [sum_sub_distrib, mass]
    linarith

theorem Entropy.tree_possible (h : Entropy F η v) : TreeEntropyPossible F η v := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  obtain ⟨L, A, w, hw, mass, budget, cost, correct⟩ := hn
  choose V hv he using fun i => (A i).tree (cost i)
  refine ⟨Fin L, inferInstance, w, fun _ => 0, V, ⟨_, hasSum_fintype _, ?_⟩, hw, mass ▸ hasSum_fintype w, hv, ?_⟩
  · simpa only [neg_mul, sum_neg_distrib] using budget
  · intro x
    simpa only [tsum_fintype, he] using correct x

private theorem paths {n : ℕ} {ι : Type} {w : ι → ℝ} {t : ι → ℕ} (A : ∀ i, Tree F n (t i))
    {c : ℝ} (hc : ∀ i, ((A i).depth : ℝ) ≤ c) (ha : Accurate w (fun i => (A i).accept) Correct) :
    ∃ V : ι → Verifier F n, (∀ i, (V i).cost c) ∧ Accurate w (fun i => (V i).accept) Correct := by
  choose V hv he using fun i => (A i).simulate
  refine ⟨V, fun i p hp => (hv i p hp).trans (hc i), ?_⟩
  simpa only [he] using ha

theorem TreeSupportPossible.possible (h : TreeSupportPossible F ρ v) : SupportPossible F ρ v := by
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨ι, _, w, t, A, hb, hw, hs, hc, ha⟩ := hn
  obtain ⟨V, hv, ha⟩ := paths A hc ha
  exact ⟨ι, inferInstance, w, V, hb, hw, hs, hv, ha⟩

theorem TreeEntropyPossible.possible (h : TreeEntropyPossible F η v) : EntropyPossible F η v := by
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨ι, _, w, t, A, hb, hw, hs, hc, ha⟩ := hn
  obtain ⟨V, hv, ha⟩ := paths A hc ha
  exact ⟨ι, inferInstance, w, V, hb, hw, hs, hv, ha⟩

theorem Support.possible (h : Support F ρ v) : SupportPossible F ρ v := h.tree_possible.possible

theorem Entropy.possible (h : Entropy F η v) : EntropyPossible F η v := h.tree_possible.possible

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

variable {F : Type*} [Field F]

theorem shape {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) : U k k 1 = (1 + k / 2) ^ 2 := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · norm_num [U, benchmark]
  rcases eq_or_lt_of_le hk' with rfl | hk'
  · norm_num [U, benchmark]
  rw [U, min_self, ite_eq_right hk'.not_ge, ite_eq_left le_rfl, benchmark, max_eq_left (by nlinarith)]
  field_simp
  ring

theorem support_formula (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2) :
    max 2 (exponent F (1 - ρ / 2) (1 - ρ / 2) 1) = max 2 ((3 / 2 - ρ / 4) ^ 2) := by
  have hk : 0 ≤ 1 - ρ / 2 := by linarith
  rw [all_shapes hr hs hk hk zero_le_one, shape hk (by linarith)]
  congr 1
  ring

theorem entropy_formula (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    {η : ℝ} (hη : 0 ≤ η) :
    let ρ := min (3 * η) 2
    max 2 (exponent F (1 - ρ / 2) (1 - ρ / 2) 1) = max 2 ((3 / 2 - ρ / 4) ^ 2) :=
  support_formula hr hs (le_min (by positivity) (by norm_num)) (min_le_right _ _)

private theorem critical_mem : 6 - 4 * Real.sqrt 2 ∈ Set.Icc (0 : ℝ) 2 := by
  have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem support_threshold {ρ : ℝ} (hρ : ρ ≤ 2) :
    max 2 ((3 / 2 - ρ / 4) ^ 2) = 2 ↔ 6 - 4 * Real.sqrt 2 ≤ ρ := by
  rw [max_eq_left_iff, ← Real.le_sqrt (by linarith) (by norm_num)]
  constructor <;> intro h <;> linarith

theorem entropy_threshold (η : ℝ) :
    max 2 ((3 / 2 - min (3 * η) 2 / 4) ^ 2) = 2 ↔ (6 - 4 * Real.sqrt 2) / 3 ≤ η := by
  rw [support_threshold (min_le_right _ _), le_min_iff, and_iff_left critical_mem.2]
  constructor <;> intro h <;> linarith

theorem least_support (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4) :
    IsLeast {ρ ∈ Set.Icc 0 2 | max 2 (exponent F (1 - ρ / 2) (1 - ρ / 2) 1) = 2}
      (6 - 4 * Real.sqrt 2) := by
  have he (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 2) :
      max 2 (exponent F (1 - ρ / 2) (1 - ρ / 2) 1) = 2 ↔ 6 - 4 * Real.sqrt 2 ≤ ρ := by
    rw [support_formula hr hs hρ.1 hρ.2, support_threshold hρ.2]
  exact ⟨⟨critical_mem, (he _ critical_mem).mpr le_rfl⟩, fun ρ h => (he ρ h.1).mp h.2⟩

theorem least_entropy (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4) :
    IsLeast {η : ℝ | 0 ≤ η ∧ max 2 (exponent F (1 - min (3 * η) 2 / 2) (1 - min (3 * η) 2 / 2) 1) = 2}
      ((6 - 4 * Real.sqrt 2) / 3) := by
  have he (η : ℝ) (hη : 0 ≤ η) :
      max 2 (exponent F (1 - min (3 * η) 2 / 2) (1 - min (3 * η) 2 / 2) 1) = 2 ↔
      (6 - 4 * Real.sqrt 2) / 3 ≤ η := by
    rw [entropy_formula hr hs hη, entropy_threshold]
  have h : 0 ≤ (6 - 4 * Real.sqrt 2) / 3 := div_nonneg critical_mem.1 (by norm_num)
  exact ⟨⟨h, (he _ h).mpr le_rfl⟩, fun η hη => (he η hη.1).mp hη.2⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Finset Filter
open scoped Classical

variable {F : Type*} [Field F] [Infinite F]

private theorem uniform {n U R m L : ℕ} {s c p : ℝ}
    (h : Integral.Computes F U U n m) (hn : n ≤ R * U) (hL : 0 < L) (hs : (L : ℝ) ≤ s)
    (hc : m + 4 * (R : ℝ) * U * n + 2 * ((R : ℝ) * U) ^ 2 + (U : ℝ) ^ 2 ≤ c) (hp : (R : ℝ) * R ≤ p * L) :
    Uniform F n s c p := by
  let v : Fin L ↪ F := Fin.valEmbedding.trans (Infinite.natEmbedding F)
  refine ⟨L, fun i => sketch n R U (v i), hL, hs, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨k, V, hV, hout, hk⟩ := sketch_cost h (R := R) (v i)
    exact ⟨k, V, hV, hout, hk.trans hc⟩
  · intro x hx i
    apply (sketch_accept x _).mpr
    intro z
    rw [← sub_eq_zero, expand]
    simp only [complete hx, mul_zero, sum_const_zero]
  · intro x hx
    simp only [sketch_accept]
    apply le_trans _ hp
    exact_mod_cast (sound hn v x hx).le

private theorem dimensions {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2) {n : ℕ} (hn : 0 < n) :
    let R := side n (ρ / 2)
    let U := side n (1 - ρ / 2)
    n ≤ R * U ∧ (R : ℝ) * R ≤ 4 * (n : ℝ) ^ ρ ∧
      4 * (R : ℝ) * U * n + 2 * ((R : ℝ) * U) ^ 2 + (U : ℝ) ^ 2 ≤ 64 * (n : ℝ) ^ 2 := by
  let R := side n (ρ / 2)
  let U := side n (1 - ρ / 2)
  have hn' : 0 < (n : ℝ) := by positivity
  have hr : (R : ℝ) ≤ 2 * (n : ℝ) ^ (ρ / 2) := side_le hn (by linarith)
  have hu : (U : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ρ / 2) := side_le hn (by linarith)
  have he : (n : ℝ) ^ (ρ / 2) * (n : ℝ) ^ (1 - ρ / 2) = n := by rw [← Real.rpow_add hn', add_sub_cancel, Real.rpow_one]
  have hm : (R : ℝ) * U ≤ 4 * n := by
    have hh := mul_le_mul hr hu (by positivity) (by positivity)
    linarith only [he, hh]
  have hbound : (U : ℝ) ≤ 4 * n :=
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast side_pos hn (ρ / 2))).trans hm
  refine ⟨?_, ?_, ?_⟩
  · have hh : (n : ℝ) ≤ (R : ℝ) * U := he.ge.trans
      (mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity))
    exact_mod_cast hh
  · calc
      _ ≤ (2 * (n : ℝ) ^ (ρ / 2)) ^ 2 := by rw [pow_two]; gcongr
      _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast hn'.le]; norm_num
  · calc
      _ = 4 * ((R : ℝ) * U) * n + 2 * ((R : ℝ) * U) ^ 2 + (U : ℝ) ^ 2 := by ring
      _ ≤ 4 * (4 * (n : ℝ)) * n + 2 * (4 * (n : ℝ)) ^ 2 + (4 * (n : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring

theorem support_of_rectangles {ρ v : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2)
    (h : Integral.Admissible F (1 - ρ / 2) (1 - ρ / 2) 1 v) : Support F ρ (max 2 v) := by
  intro ε hε p hp
  obtain ⟨C, hC, hm⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / p)
  have hj : 0 < J := Nat.cast_pos.mp ((by positivity : 0 < 1 / p).trans hJ)
  have hp' : 1 ≤ p * J := by rw [mul_comm]; exact (div_le_iff₀ hp).mp hJ.le
  have grow (e : ℝ) (he : 0 < e) := (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, (grow ε hε).eventually_ge_atTop (4 * J),
    (grow (ε / 2) (half_pos hε)).eventually_ge_atTop (C + 64)] with n hn hs hc
  let R := side n (ρ / 2)
  let U := side n (1 - ρ / 2)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < R := side_pos hn _
  obtain ⟨hlo, hsize, hcost⟩ := dimensions hρ hρ' hn
  obtain ⟨m, hcomp, hb⟩ := hm n hn
  rw [show Integral.side n 1 = n from side_one n] at hcomp
  refine uniform (L := J * (R * R)) hcomp hlo (by positivity) ?_ ?_ ?_
  · rw [Nat.cast_mul, Nat.cast_mul, Real.rpow_add (by positivity)]
    calc
      _ ≤ J * (4 * (n : ℝ) ^ ρ) := mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = (n : ℝ) ^ ρ * (4 * J) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  · calc
      _ ≤ C * (n : ℝ) ^ (v + ε / 2) + 64 * (n : ℝ) ^ 2 := by linarith
      _ ≤ C * (n : ℝ) ^ (max 2 v + ε / 2) + 64 * (n : ℝ) ^ (max 2 v + ε / 2) := by
        rw [← Real.rpow_two]
        gcongr <;> linarith [le_max_left 2 v, le_max_right 2 v]
      _ = (C + 64) * (n : ℝ) ^ (max 2 v + ε / 2) := by ring
      _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (max 2 v + ε / 2) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  · rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hp'

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Filter

variable {F : Type*} [Field F] {n q r : ℕ}

theorem Projected.size (h : Projected F n q r) : q ≤ n * n := by
  obtain ⟨P, hq, _⟩ := h
  simpa [Pos] using hq.trans P.rank_le_card_width

private theorem log_size (h : Projected F n q r) (hn : 0 < n) (hq : 0 < q) :
    Real.log q / 2 ≤ Real.log n := by
  have he := Real.log_le_log (Nat.cast_pos.mpr hq) (show (q : ℝ) ≤ (n : ℝ) * n by exact_mod_cast h.size)
  rw [Real.log_mul (by positivity) (by positivity)] at he
  linarith

variable [Infinite F]

theorem Projected.lower (h : Projected F n q r) (hn : 0 < n) (hq : 0 < q) :
    Real.exp (exponent F (Real.log q / 2) (Real.log q / 2) (Real.log n)) ≤ r := by
  obtain ⟨S, he, hcut⟩ := h.cells
  have hS : S.Nonempty := Finset.card_pos.mp (he.symm ▸ hq)
  have hv (x y z) : mask (ordinary F n n n) S x y z ≠ 0 ↔ (x, y) ∈ S := by simp [mask, ordinary]
  have hh := hcut.cells hS hv hn hn hn
  rw [he, short, min_self, min_eq_right (log_size h hn hq),
    show Real.log (q : ℝ) - Real.log q / 2 = Real.log q / 2 by ring] at hh
  exact hh

private theorem finite_rate (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    {L : ℕ} {ρ v ε : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2) (hε : 0 < ε)
    (hn : 2 ≤ n) (hL : (L : ℝ) ≤ (n : ℝ) ^ (ρ + ε)) (hv : (r : ℝ) ≤ (n : ℝ) ^ (v + ε))
    (harea : n * n ≤ L * q) (hp : Projected F n q r) : (3 / 2 - ρ / 4) ^ 2 ≤ v + 2 * ε := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hq : 0 < q := (Nat.pos_of_mul_pos_left ((Nat.mul_pos (by omega) (by omega)).trans_le harea))
  let t := Real.log (n : ℝ)
  have ht : 0 < t := Real.log_pos hn'
  let k := (Real.log (q : ℝ) / 2) / t
  have hk : 0 ≤ k := div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hq)) (by norm_num)) ht.le
  have hk' : k ≤ 1 := (div_le_one ht).mpr (log_size hp (by omega) hq)
  have he : t * k = Real.log (q : ℝ) / 2 := mul_div_cancel₀ _ ht.ne'
  have lower : 1 - ρ / 2 - ε / 2 ≤ k := by
    have hb := (show (n : ℝ) * n ≤ (L : ℝ) * q by exact_mod_cast harea).trans
      (mul_le_mul_of_nonneg_right hL (by positivity))
    have hh := Real.log_le_log (by positivity) hb
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity)] at hh
    apply le_of_mul_le_mul_left _ ht
    rw [he]
    unfold t
    linarith only [hh]
  have upper : (1 + k / 2) ^ 2 ≤ v + ε := by
    have h := (hp.lower (by omega) hq).trans hv
    rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp] at h
    have e := homogeneous F hk hk zero_le_one ht.le
    rw [he, mul_one, all_shapes hr hs hk hk zero_le_one, shape hk hk'] at e
    exact le_of_mul_le_mul_left (e.ge.trans h) ht
  let x := 3 / 2 - ρ / 4
  let y := 1 + k / 2
  have hxy : 0 ≤ x + y ∧ x + y ≤ 3 := by unfold x y; constructor <;> linarith
  have hsub : x - y ≤ ε / 4 := by unfold x y; linarith
  have hh := mul_le_mul hsub hxy.2 hxy.1 (show 0 ≤ ε / 4 by positivity)
  change y ^ 2 ≤ v + ε at upper
  change x ^ 2 ≤ v + 2 * ε
  linarith only [hh, upper, hε]

theorem profile_lower (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    {ρ v : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2) (hv : 2 ≤ v)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ L q r : ℕ, (L : ℝ) ≤ (n : ℝ) ^ (ρ + ε) ∧
      (r : ℝ) ≤ (n : ℝ) ^ (v + ε) ∧ n * n ≤ L * q ∧ Projected F n q r) :
    max 2 ((3 / 2 - ρ / 4) ^ 2) ≤ v := by
  refine max_le hv (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, hn, L, q, r, hL, hv', ha, hp⟩ := ((eventually_ge_atTop 2).and (h (ε / 2) (half_pos hε))).exists
  linarith only [finite_rate hr hs hρ hρ' (half_pos hε) hn hL hv' ha hp]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Filter Finset
open scoped Classical

variable {F : Type*} [Field F] {ρ η v : ℝ}

private def Retained (F : Type*) [Field F] (ρ v : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ (ι : Type) (w : ι → ℝ) (A : ι → Verifier F n) (S : Finset ι),
      (S.card : ℝ) ≤ (n : ℝ) ^ (ρ + ε) ∧ (∀ i, 0 ≤ w i) ∧ HasSum w 1 ∧
        (∀ i, (A i).cost ((n : ℝ) ^ (v + ε))) ∧ Accurate w (fun i => (A i).accept) Correct ∧
        Gap w (fun i => (A i).accept) Correct S

private theorem of_support (h : SupportPossible F ρ v) : Retained F ρ v := by
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨ι, _, w, A, hsize, hw, hs, hc, ha⟩ := hn
  exact ⟨ι, w, A, univ, hsize, hw, hs, hc, ha, finite_gap hw hs ha⟩

private theorem of_entropy (h : EntropyPossible F η v) (hη : 0 ≤ η) : Retained F (3 * η) v := by
  intro ε he
  filter_upwards [h (ε / 4) (by positivity), eventually_ge_atTop 2] with n hn h₂
  obtain ⟨ι, _, w, A, ⟨E, hE, hb⟩, hw, hs, hc, ha⟩ := hn
  obtain ⟨S, _, hcard, hgap⟩ := entropy_gap hw hs ha hE h₂ hη he hb
  refine ⟨ι, w, A, S, hcard, hw, hs, ?_, ha, hgap⟩
  intro i p hp
  exact (hc i p hp).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith))

private theorem absorb (v c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (v + ε / 2) < (n : ℝ) ^ (v + ε) := by
  have h := (tendsto_rpow_atTop (half_pos he)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_gt_atTop c, eventually_gt_atTop 0] with n hn hp
  have nh : 0 < (n : ℝ) := Nat.cast_pos.mpr hp
  calc
    _ < (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (v + ε / 2) := mul_lt_mul_of_pos_right hn (by positivity)
    _ = _ := by rw [← Real.rpow_add nh]; congr 1; ring

private theorem quadratic (h : Retained F ρ v) : 2 ≤ v := by
  by_contra! hv
  have hp : 0 < 2 - v := sub_pos.mpr hv
  obtain ⟨n, ⟨ι, w, A, _, _, hw, hs, hc, ha, _⟩, hn⟩ := ((h _ (half_pos hp)).and (absorb v 9 hp)).exists
  rw [show v + (2 - v) = 2 by ring, Real.rpow_two] at hn
  exact hn.not_ge (read_bound hw hs A hc ha)

variable [IsAlgClosed F] [CharZero F]

private theorem gap_lower (h : Retained F ρ v) (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    (hρ : 0 ≤ ρ) (ht : ρ ≤ 2) : max 2 ((3 / 2 - ρ / 4) ^ 2) ≤ v := by
  apply profile_lower hr hs hρ ht (quadratic h)
  intro ε he
  filter_upwards [h _ (half_pos he), absorb v 4 he, eventually_ge_atTop 1] with n hn hp h₁
  obtain ⟨ι, w, A, S, hcard, hw, _, hc, _, hg⟩ := hn
  obtain ⟨q, r, hcost, hsize, hrank⟩ := gap_projection (show 0 < n by omega) (fun i _ => hw i) (fun i _ => hc i) hg
  refine ⟨S.card, q, r, ?_, hcost.trans hp.le, hsize, hrank⟩
  exact hcard.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h₁) (by linarith))

theorem SupportPossible.lower (h : SupportPossible F ρ v) (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    (hρ : 0 ≤ ρ) (ht : ρ ≤ 2) : max 2 ((3 / 2 - ρ / 4) ^ 2) ≤ v :=
  gap_lower (of_support h) hr hs hρ ht

theorem EntropyPossible.lower (h : EntropyPossible F η v) (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4)
    (hη : 0 ≤ η) : max 2 ((3 / 2 - min (3 * η) 2 / 4) ^ 2) ≤ v := by
  have he := of_entropy h hη
  by_cases ht : 3 * η ≤ 2
  · rw [min_eq_left ht]
    exact gap_lower he hr hs (by positivity) ht
  · rw [min_eq_right (le_of_not_ge ht)]
    norm_num
    exact quadratic he

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end
end
