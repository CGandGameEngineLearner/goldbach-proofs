-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.RichFields.Hall
import GaussianModel.MaassForms.RichFields.SiteRelations
import GaussianModel.MaassForms.Variety.Hull.Product

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Hulls
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {N A N' A' P K : Ω.Sub Unit} {R S T : Set Site} {ε δ u μ : ℝ}

theorem exists_spanning (r : k.Rich) (t : T.Countable) (c : R.Countable) (d : Disjoint R T) (kp : k P) (kn : k N) (kk : k K) (p : On R P) (n : On T N)
    (o : On (R ∪ T) K) (u0 : 0 ≤ u) (d0 : 0 < δ) : ∃ P' U, k P' ∧ k U ∧ P' ≤ P ∧ U ≤ N ∧ rk U = min u (rk N) ∧ On Rᶜ U ∧ (∀ S, On S P → On (S ∪ T) K → On S P') ∧
      u * exc P P' + exc (P' ⊓ N) K ≤ exc (P ⊓ N) K ∧ exc (P' ⊓ N) (P' ⊓ U ⊔ K) ≤ δ := by
  obtain l | l := le_total (rk N) u
  · exact ⟨P, N, kp, kn, le_rfl, le_rfl, by simpa, by sites, fun _ h _ => h, by simp, (excess_eq_zero₂.2 le_sup_left).trans_le d0.le⟩
  have e (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext x; simp
  obtain ⟨Q, U, C, ku, ru, q, h, j⟩ := exists_isHall (J := fun _ : Unit => K) r t c kn n u0 l (half_pos d0) fun _ => le_baseConstantPart kk
  obtain ⟨-, J, j, near⟩ := j ()
  have := h.on_sites
  have le : hallSub T N u P K ≤ P := hallSub_le
  have on (S) (p : On S P) (o : On (S ∪ T) K) : On S (hallSub T N u P K) := hallSub_on n p (by sites)
  have := on R p o
  refine ⟨_, U, hallSub_mem kn kp kk, ku, le, h.le, by simp [ru, l], by sites, on, ?_, ?_⟩
  · simpa [hallRank, e, excess_of_ge₂ le] using hallRank_le (X := P) (J := K) n (by sites) l (by sites) le_rfl
  have a := h.near (X := P) (by sites) j K
  have b := excess_inf_pow_le_of_le le (le_refl U) (by sites) (by sites) K
  simp only [hallRank, e, ru] at a b
  rw [sup_comm, exc_sup_eq_sub_of_le (inf_le_inf_left _ h.le)]
  nlinarith [rk_le_one P]

theorem rankModulo_le_of_spanned {W J U : Ω.Sub Unit} (w : On R W) (n : On R N) (j : On R J) (u : On Rᶜ U) (i : Indep W (N ⊓ N')) (i' : Indep W (N ⊓ U)) (i'' : Indep W K := by sites) :
    exc (W ⊓ N ⊓ N') (J ⊓ U ⊔ W ⊓ K) ≤ rk U * exc (W ⊓ N) J + rk W * exc (N ⊓ N') (N ⊓ U ⊔ K) := by
  have a := isProduct_inf.flip.excess_tensor_eq i (show Indep W (N ⊓ U ⊔ K) by sites)
  have b := isProduct_inf.excess_tensor_eq (show Indep (W ⊓ N) U by sites) (On.indep_compl j u)
  rw [Indep.inf_sup (by sites) (by sites), ← inf_assoc, ← inf_assoc] at a
  linarith [excess_triangle₄ (W ⊓ N ⊓ N') (W ⊓ N ⊓ U ⊔ W ⊓ K) (J ⊓ U ⊔ W ⊓ K), excess_sup_right_le (W ⊓ N ⊓ U) (J ⊓ U) (W ⊓ K)]

end Maass
