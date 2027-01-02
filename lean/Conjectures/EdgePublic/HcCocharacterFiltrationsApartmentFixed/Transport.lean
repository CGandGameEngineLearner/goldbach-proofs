import Conjectures.EdgePublic.HcFactorizationLimitCoordinateVanishing
import Conjectures.EdgePublic.HcFiltrationCoordinateCharacterization
import Conjectures.EdgePublic.HcChiDirectionFiltrationTransport

open Filter Topology Conjectures.EdgePublic

namespace HCF

theorem fil_eq (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    (r n : ℕ) (χ : Fin n → Fin r → ℤ)
    (π : F) (hp : 0 < ‖π‖) (hp1 : ‖π‖ < 1)
    (A : (Matrix (Fin n) (Fin n) F)ˣ) (w : Fin n → ℤ)
    (R : Set (Matrix (Fin n) (Fin n) F)ˣ) (hR : IsCompact R)
    (left right : ℕ → (Matrix (Fin n) (Fin n) F)ˣ) (lam : ℕ → Fin r → ℤ)
    (σ : ℕ → ℕ) (hs : StrictMono σ) (i : (Matrix (Fin n) (Fin n) F)ˣ)
    (hleft : Tendsto (fun k => left (σ k)) atTop (𝓝 i))
    (heq : ∀ k, right (σ k) ∈ R ∧
      A.val * Matrix.diagonal (fun j => (π ^ (-(σ k : ℤ))) ^ w j) * A.inv =
      (left (σ k)).val * Matrix.diagonal (fun u => π ^ (∑ j, χ u j * lam (σ k) j)) *
        (right (σ k)).val)
    (d : Fin r → ℤ)
    (hd : Tendsto (fun k => fun j => (lam (σ k) j : ℝ) / (σ k : ℝ))
      atTop (𝓝 (fun j => -(d j : ℝ))))
    (e : Equiv.Perm (Fin n)) (he : ∀ u, ∑ j, χ u j * d j = w (e u)) :
    ∀ k : ℤ, Submodule.span F {x : Fin n → F | ∃ u, k ≤ ∑ j, χ u j * d j ∧
      x = fun j => i.val j u} =
      Submodule.span F {x : Fin n → F | ∃ u, k ≤ w u ∧ x = fun j => A.val j u} := by
  have bound (b : Fin n × Fin n) : ∃ C : ℝ, ∀ g ∈ R, ‖(A.inv * g.inv) b.1 b.2‖ ≤ C := by
    have hc : Continuous (fun g : (Matrix (Fin n) (Fin n) F)ˣ =>
        ‖(A.inv * g.inv) b.1 b.2‖) :=
      ((continuous_const.mul Units.continuous_coe_inv).matrix_elem b.1 b.2).norm
    obtain ⟨C,hC⟩ := (hR.image hc).bddAbove
    exact ⟨C, fun g hg => hC ⟨g,hg,rfl⟩⟩
  choose c hc using bound
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  have hχ (u : Fin n) : Tendsto
      (fun k => ((∑ j, χ u j * lam (σ k) j : ℤ) : ℝ) / (σ k : ℝ))
      atTop (𝓝 (-((∑ j, χ u j * d j : ℤ) : ℝ))) := by
    have f : Continuous (fun x : Fin r → ℝ => ∑ j, (χ u j : ℝ) * x j) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    simpa only [Function.comp_def, Int.cast_sum, Int.cast_mul, Finset.sum_div,
      mul_div_assoc, mul_neg, Finset.sum_neg_distrib] using (f.tendsto _).comp hd
  have hv := HcFactorizationLimitCoordinateVanishing F n π hp hp1 A i w
    (fun u => ∑ j, χ u j * d j) (fun k => left (σ k)) (fun k => right (σ k))
    (fun k u => ∑ j, χ u j * lam (σ k) j) σ hs.tendsto_atTop
    ((Units.continuous_val.tendsto _).comp hleft) (fun k => (heq k).2)
    ⟨C, fun k p u => (hc (p,u) _ (heq k).1).trans (hC ⟨(p,u), rfl⟩)⟩ hχ
  apply HcChiDirectionFiltrationTransport F r n χ A i w d _ ⟨e,he⟩
  intro u
  exact (HcFiltrationCoordinateCharacterization F n A w _ _).mpr
    (fun p hp => hv p u hp)

end HCF
