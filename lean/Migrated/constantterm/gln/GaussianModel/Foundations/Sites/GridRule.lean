-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace GaussianFoundations
open Finset Lin.Sub

section lattice
variable {α β γ P P' : Type*} [Lattice γ] [OrderBot γ] [RankLattice γ] [PartialOrder P] [PartialOrder P']

structure IsGrid (Q : P → γ) (w : P → ℝ) : Prop where
  antitone : Antitone Q
  rk_sup {U : Finset P} : IsUpperSet (U : Set P) → rk (U.sup Q) = ∑ p ∈ U, w p

namespace IsGrid
variable {Q : P → γ} {w : P → ℝ} (g : IsGrid Q w) {U V : Finset P}
include g

theorem sup_inter [DecidableEq P] (hU : IsUpperSet (U : Set P)) (hV : IsUpperSet (V : Set P)) : (U ∩ V).sup Q = U.sup Q ⊓ V.sup Q := by
  refine eq_of_le_of_rk_le (le_inf (sup_mono inter_subset_left) (sup_mono inter_subset_right)) ?_
  have := rk_sup_add_inf (U.sup Q) (V.sup Q)
  rw [← sup_union, g.rk_sup hU, g.rk_sup hV, g.rk_sup (by simpa using hU.union hV), ← sum_union_inter] at this
  rw [g.rk_sup (by simpa using hU.inter hV)]; linarith

theorem comp (e : P' ≃ P) (he : ∀ p q, e p ≤ e q ↔ p ≤ q) {Q' w'} (hQ : ∀ p, Q (e p) = Q' p) (hw : ∀ p, w (e p) = w' p) : IsGrid Q' w' where
  antitone p q h := by simpa only [hQ] using g.antitone ((he p q).2 h)
  rk_sup {U} hU := by
    simpa [Function.comp_def, hQ, hw] using g.rk_sup (U := U.map e.toEmbedding) fun p q l h =>
      mem_map_equiv.2 (hU ((he ..).1 (by simpa)) (mem_map_equiv.1 h))

variable [Fintype P]

theorem sup_ge [DecidableLE P] (p : P) : ({q | p ≤ q} : Finset P).sup Q = Q p :=
  le_antisymm (Finset.sup_le fun _ h => g.antitone (by simpa using h)) (le_sup (by simp))

theorem rk_eq [DecidableLE P] (p : P) : rk (Q p) = ∑ q with p ≤ q, w q := by
  rw [← g.sup_ge, g.rk_sup (by simp; exact isUpperSet_Ici p)]

theorem weight_eq [DecidableLT P] (p : P) : w p = rk (Q p) - rk (({q | p < q} : Finset P).sup Q) := by
  classical
  rw [g.rk_eq, g.rk_sup (by simp; exact isUpperSet_Ioi p), eq_sub_iff_add_eq, ← sum_insert (by simp)]
  congr 1; ext; simp [le_iff_eq_or_lt, eq_comm]

theorem nonneg (p : P) : 0 ≤ w p := by
  classical
  rw [g.weight_eq, sub_nonneg]; exact rk_mono (Finset.sup_le fun q h => g.antitone (mem_filter.1 h).2.le)

theorem inf_sup [DecidableLT P] (hU : IsUpperSet (U : Set P)) {p : P} (hp : p ∉ U) (h : ∀ q, p < q → q ∈ U) :
    Q p ⊓ U.sup Q = ({q | p < q} : Finset P).sup Q := by
  classical
  rw [← g.sup_ge, ← g.sup_inter (by simp; exact isUpperSet_Ici p) hU]; congr 1; ext q
  simpa using ⟨fun k => k.1.lt_of_ne fun e => hp (e ▸ k.2), fun l => ⟨l.le, h q l⟩⟩

end IsGrid

namespace IsProduct
variable [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] [Fintype P] [Fintype P']
  {I : α → β → Prop} {t : α → β → γ} (m : IsProduct I t) {Q : P → β} {w : P → ℝ} {F G : P → α} {U : Finset P}
include m

variable (g : IsGrid Q w)
include g

omit g in
theorem grid_sup (h : ∀ p, I (F p) (Q p)) (k : ∀ p, I (G p) (Q p)) :
    (U.sup fun p => t (F p ⊔ G p) (Q p)) = (U.sup fun p => t (F p) (Q p)) ⊔ U.sup fun p => t (G p) (Q p) := by
  simp only [m.sup (h _) (k _)]; exact sup_sup

section
variable (hF : Monotone F) (hG : Monotone G) (h : ∀ p q, I (F p) (Q q)) (k : ∀ p q, I (G p) (Q q)) (hU : IsUpperSet (U : Set P))
include hF hG h k hU

end

end IsProduct
end lattice

variable {L : Lin} [Tensor L] {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → Type} [∀ a, PartialOrder (P a)] [∀ a, Fintype (P a)]
  {C : ∀ a, P a → L.Sub Unit} {w : ∀ a, P a → ℝ}

end GaussianFoundations
