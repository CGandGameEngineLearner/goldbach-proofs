import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BrHyp
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
Bridge B5: T2 implies T3 (Skolem reduction to equations of total degree at most
two). Every polynomial is computed by a straight line program whose steps are
additions and multiplications by one variable; each multiplication gets a new
unknown.
-/

namespace DprmCore

open MvPolynomial

/-- A quadratic representation of `p`: auxiliary unknowns `Fin n`, quadratic
equations `Es` and a linear output `L` such that, whenever the equations hold,
`L` evaluates to `p`, and the equations are always solvable. -/
def QuadRep {σ : Type} (p : MvPolynomial σ ℤ) : Prop :=
  ∃ (n : ℕ) (Es : List (MvPolynomial (σ ⊕ Fin n) ℤ)) (L : MvPolynomial (σ ⊕ Fin n) ℤ),
    (∀ q ∈ Es, q.totalDegree ≤ 2) ∧ L.totalDegree ≤ 1 ∧
    (∀ (x : σ → ℤ) (y : Fin n → ℤ), (∀ q ∈ Es, eval (Sum.elim x y) q = 0) →
      eval (Sum.elim x y) L = eval x p) ∧
    (∀ x : σ → ℤ, ∃ y : Fin n → ℤ, ∀ q ∈ Es, eval (Sum.elim x y) q = 0)

theorem quadRep_C {σ : Type} (a : ℤ) : QuadRep (C a : MvPolynomial σ ℤ) := by
  refine ⟨0, [], C a, by simp, (le_of_eq (totalDegree_C a)).trans zero_le_one, fun x y _ => by simp, fun x => ⟨Fin.elim0, by simp⟩⟩

theorem quadRep_add {σ : Type} {p q : MvPolynomial σ ℤ} (hp : QuadRep p) (hq : QuadRep q) :
    QuadRep (p + q) := by
  obtain ⟨n1, E1, L1, hE1, hL1, hs1, hc1⟩ := hp
  obtain ⟨n2, E2, L2, hE2, hL2, hs2, hc2⟩ := hq
  let f1 : σ ⊕ Fin n1 → σ ⊕ Fin (n1 + n2) := Sum.map id (Fin.castAdd n2)
  let f2 : σ ⊕ Fin n2 → σ ⊕ Fin (n1 + n2) := Sum.map id (Fin.natAdd n1)
  have k1 : ∀ (x : σ → ℤ) (y : Fin (n1 + n2) → ℤ),
      Sum.elim x y ∘ f1 = Sum.elim x (fun j => y (Fin.castAdd n2 j)) := by
    intro x y; funext s; rcases s with a | b <;> rfl
  have k2 : ∀ (x : σ → ℤ) (y : Fin (n1 + n2) → ℤ),
      Sum.elim x y ∘ f2 = Sum.elim x (fun j => y (Fin.natAdd n1 j)) := by
    intro x y; funext s; rcases s with a | b <;> rfl
  have hall : ∀ (x : σ → ℤ) (y : Fin (n1 + n2) → ℤ),
      (∀ r ∈ E1.map (rename f1) ++ E2.map (rename f2), eval (Sum.elim x y) r = 0) ↔
      (∀ r ∈ E1, eval (Sum.elim x (fun j => y (Fin.castAdd n2 j))) r = 0) ∧
      (∀ r ∈ E2, eval (Sum.elim x (fun j => y (Fin.natAdd n1 j))) r = 0) := by
    intro x y
    simp only [List.mem_append, List.mem_map]
    constructor
    · intro h
      refine ⟨fun r hr => ?_, fun r hr => ?_⟩
      · have := h _ (Or.inl ⟨r, hr, rfl⟩)
        rwa [eval_rename, k1] at this
      · have := h _ (Or.inr ⟨r, hr, rfl⟩)
        rwa [eval_rename, k2] at this
    · rintro ⟨h1, h2⟩ r (⟨r0, hr0, rfl⟩ | ⟨r0, hr0, rfl⟩)
      · rw [eval_rename, k1]; exact h1 r0 hr0
      · rw [eval_rename, k2]; exact h2 r0 hr0
  refine ⟨n1 + n2, E1.map (rename f1) ++ E2.map (rename f2), rename f1 L1 + rename f2 L2,
    ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_append, List.mem_map] at hr
    rcases hr with ⟨r0, hr0, rfl⟩ | ⟨r0, hr0, rfl⟩
    · exact (totalDegree_rename_le _ _).trans (hE1 r0 hr0)
    · exact (totalDegree_rename_le _ _).trans (hE2 r0 hr0)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_rename_le _ _).trans hL1
    · exact (totalDegree_rename_le _ _).trans hL2
  · intro x y hy
    obtain ⟨h1, h2⟩ := (hall x y).1 hy
    rw [map_add, eval_rename, eval_rename, k1, k2, hs1 x _ h1, hs2 x _ h2, map_add]
  · intro x
    obtain ⟨y1, hy1⟩ := hc1 x
    obtain ⟨y2, hy2⟩ := hc2 x
    refine ⟨Fin.append y1 y2, (hall x _).2 ⟨?_, ?_⟩⟩
    · simpa only [Fin.append_left] using hy1
    · simpa only [Fin.append_right] using hy2

theorem quadRep_mul_X {σ : Type} {p : MvPolynomial σ ℤ} (i : σ) (hp : QuadRep p) :
    QuadRep (p * X i) := by
  obtain ⟨n, E, L, hE, hL, hs, hc⟩ := hp
  let f : σ ⊕ Fin n → σ ⊕ Fin (n + 1) := Sum.map id Fin.castSucc
  have k : ∀ (x : σ → ℤ) (y : Fin (n + 1) → ℤ),
      Sum.elim x y ∘ f = Sum.elim x (fun j => y (Fin.castSucc j)) := by
    intro x y; funext s; rcases s with a | b <;> rfl
  let new : MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
    X (Sum.inr (Fin.last n)) - rename f L * X (Sum.inl i)
  have hall : ∀ (x : σ → ℤ) (y : Fin (n + 1) → ℤ),
      (∀ r ∈ E.map (rename f) ++ [new], eval (Sum.elim x y) r = 0) ↔
      (∀ r ∈ E, eval (Sum.elim x (fun j => y (Fin.castSucc j))) r = 0) ∧
      eval (Sum.elim x y) new = 0 := by
    intro x y
    simp only [List.mem_append, List.mem_map, List.mem_singleton]
    constructor
    · intro h
      refine ⟨fun r hr => ?_, h _ (Or.inr rfl)⟩
      have := h _ (Or.inl ⟨r, hr, rfl⟩)
      rwa [eval_rename, k] at this
    · rintro ⟨h1, h2⟩ r (⟨r0, hr0, rfl⟩ | rfl)
      · rw [eval_rename, k]; exact h1 r0 hr0
      · exact h2
  have hnew : ∀ (x : σ → ℤ) (y : Fin (n + 1) → ℤ), eval (Sum.elim x y) new =
      y (Fin.last n) - eval (Sum.elim x (fun j => y (Fin.castSucc j))) L * x i := by
    intro x y
    simp only [new, map_sub, map_mul, eval_X, eval_rename, k, Sum.elim_inr, Sum.elim_inl]
  refine ⟨n + 1, E.map (rename f) ++ [new], X (Sum.inr (Fin.last n)), ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hr
    rcases hr with ⟨r0, hr0, rfl⟩ | rfl
    · exact (totalDegree_rename_le _ _).trans (hE r0 hr0)
    · have h1 : (rename f L).totalDegree ≤ 1 := (totalDegree_rename_le f L).trans hL
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [totalDegree_X]; omega
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]; omega
  · rw [totalDegree_X]
  · intro x y hy
    obtain ⟨h1, h2⟩ := (hall x y).1 hy
    rw [hnew, hs x _ h1, sub_eq_zero] at h2
    simp only [eval_X, Sum.elim_inr, map_mul]
    exact h2
  · intro x
    obtain ⟨y0, hy0⟩ := hc x
    refine ⟨Fin.snoc (α := fun _ => ℤ) y0 (eval x p * x i), (hall x _).2 ⟨?_, ?_⟩⟩
    · simpa only [Fin.snoc_castSucc] using hy0
    · rw [hnew]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hs x y0 hy0, sub_self]

theorem quadRep_all {σ : Type} (p : MvPolynomial σ ℤ) : QuadRep p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact quadRep_C a
  | add p q hp hq => exact quadRep_add hp hq
  | mul_X p i hp => exact quadRep_mul_X i hp

/-- T3 from T2. -/
theorem dprmQuad_of_int (h : DPRMInt) : DPRMQuadSystem := by
  intro k V hV
  obtain ⟨m, Q, hQ⟩ := h k V hV
  obtain ⟨n, Es, L, hE, hL, hs, hc⟩ := quadRep_all Q
  let g : (Fin k ⊕ Fin m) ⊕ Fin n → Fin k ⊕ Fin (m + n) :=
    Sum.elim (Sum.map id (Fin.castAdd n)) (fun l => Sum.inr (Fin.natAdd m l))
  have kg : ∀ (v : Fin k → ℕ) (T : Fin (m + n) → ℤ),
      Sum.elim (fun i => (v i : ℤ)) T ∘ g =
        Sum.elim (Sum.elim (fun i => (v i : ℤ)) (fun j => T (Fin.castAdd n j)))
          (fun l => T (Fin.natAdd m l)) := by
    intro v T; funext s; rcases s with (a | b) | c <;> rfl
  have hall : ∀ (v : Fin k → ℕ) (T : Fin (m + n) → ℤ),
      (∀ q ∈ (Es ++ [L]).map (rename g), eval (Sum.elim (fun i => (v i : ℤ)) T) q = 0) ↔
      (∀ q ∈ Es ++ [L], eval (Sum.elim (Sum.elim (fun i => (v i : ℤ))
          (fun j => T (Fin.castAdd n j))) (fun l => T (Fin.natAdd m l))) q = 0) := by
    intro v T
    simp only [List.forall_mem_map, eval_rename, kg]
  refine ⟨m + n, (Es ++ [L]).map (rename g), ?_, fun v => ?_⟩
  · intro q hq
    simp only [List.mem_map, List.mem_append, List.mem_singleton] at hq
    obtain ⟨q0, hq0, rfl⟩ := hq
    refine (totalDegree_rename_le _ _).trans ?_
    rcases hq0 with h0 | rfl
    · exact hE q0 h0
    · omega
  rw [hQ v]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨y, hy⟩ := hc (Sum.elim (fun i => (v i : ℤ)) t)
    refine ⟨Fin.append t y, (hall v _).2 ?_⟩
    simp only [Fin.append_left, Fin.append_right]
    intro q hq
    rcases List.mem_append.1 hq with h0 | h0
    · exact hy q h0
    · rw [List.mem_singleton] at h0
      rw [h0, hs _ y hy, ht]
  · rintro ⟨T, hT⟩
    have h2 := (hall v T).1 hT
    refine ⟨fun j => T (Fin.castAdd n j), ?_⟩
    have hEs : ∀ q ∈ Es, eval (Sum.elim (Sum.elim (fun i => (v i : ℤ))
        (fun j => T (Fin.castAdd n j))) (fun l => T (Fin.natAdd m l))) q = 0 :=
      fun q hq => h2 q (List.mem_append_left _ hq)
    have hLz := h2 L (List.mem_append_right _ (List.mem_singleton_self L))
    rw [hs _ _ hEs] at hLz
    exact hLz

end DprmCore
