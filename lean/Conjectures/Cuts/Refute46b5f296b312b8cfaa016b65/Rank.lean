import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book002
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Fourier
-- SPDX-License-Identifier: Apache-2.0

/-! # Rank under a change of index types -/

namespace DoubleProduct
noncomputable section
open OAI.LinearAlgebra.MatrixExponent

variable {F : Type} [Field F]

theorem of_rank {s r : ℕ} (h : RankLE F s r) : Formula (Fin s) (Fin r) F := by
  obtain ⟨a,b,c,e⟩ := h
  refine ⟨fun i p q => a i (p,q), fun i q t => b i (q,t),
    fun i p t => c i (p,t), ?_⟩
  intro p q q' t p' t'
  by_cases h : p = p' ∧ q = q' ∧ t = t' <;> simpa only [h, ite_true, ite_false] using e (p,q) (q',t) (p',t')

theorem rank_of_formula {S I : Type} [Fintype S] [Fintype I]
    {s r : ℕ} (hs : Fintype.card S = s) (hr : Fintype.card I = r)
    (h : Formula S I F) : RankLE F s r := by
  classical
  obtain ⟨a,b,c,e⟩ := h
  let f := (Fintype.equivFinOfCardEq hs).symm
  let g := (Fintype.equivFinOfCardEq hr).symm
  refine ⟨fun i p => a (g i) (f p.1) (f p.2), fun i p => b (g i) (f p.1) (f p.2),
    fun i p => c (g i) (f p.1) (f p.2), ?_⟩
  intro x y z
  refine (Fintype.sum_equiv g _ (fun i => a i (f x.1) (f x.2) * b i (f y.1) (f y.2) *
    c i (f z.1) (f z.2)) (fun _ => rfl)).trans ?_
  rw [e]
  simp only [f.injective.eq_iff]

theorem rank_product {G : Type} [AddCommGroup G] [Fintype G] [Algebra ℂ F]
    {s l r : ℕ} (d : Encoding (Fin r) (Fin l) G) (h : RankLE F s r) :
    RankLE F (s*l) (Fintype.card G) :=
  rank_of_formula (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
    AddChar.card_eq ((of_rank h).expand d)

end
end DoubleProduct
