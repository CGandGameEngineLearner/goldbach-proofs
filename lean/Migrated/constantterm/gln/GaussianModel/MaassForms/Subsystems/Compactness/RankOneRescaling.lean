-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.Subsystems.Compactness.Subsystems
import GaussianModel.MaassForms.RichFields.Cancellation
namespace Maass.Ladder.Compact
open GaussianFoundations GaussianFoundations.Galois Lin.Sub
variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {ι κ : Type} [Finite ι] [Finite κ] {Λ : ℝ}

theorem excess_image_eq_excess_preimage₂ (f : Ω.Map ι κ) (N K) : exc (f.image N) K = exc N (f.preimage K) := by
  refine le_antisymm (le_trans ?_ (f.excess_image_le₄ _ _)) (le_trans ?_ (f.excess_preimage_le₄ _ _))
  · gcongr; exact f.gc.l_u_le _
  · gcongr; exact f.gc.le_u_l _

theorem unnormalisedHull_image {f : Ω.Map ι κ} (h : k.toClass.HasMap f) (l : 0 ≤ Λ) (N A) : rawHull k Λ (f.image N) A = rawHull k Λ N (f.preimage A) := by
  refine le_antisymm (le_rawHull fun K c => ?_) (le_rawHull fun K c => ?_)
  · grw [rawHull_le l (h.image c), f.excess_image_le₄, excess_image_eq_excess_preimage₂]
  · grw [rawHull_le l (h.preimage c), f.excess_preimage_le₄, excess_image_eq_excess_preimage₂]

theorem rawHull_pow (l : 0 ≤ Λ) (N A : Ω.Sub Unit) (n : ℕ) : rawHull k Λ (N.pow (Fin n)) (A.pow (Fin n)) = n * rawHull k Λ N A := by
  apply le_antisymm
  · rw [rawHull.eq_1 k Λ N, Real.mul_iInf_of_nonneg n.cast_nonneg]
    have : Nonempty {K : Ω.Sub Unit // k K} := ⟨⊤, by simp⟩
    refine le_ciInf fun K => (rawHull_le l (k.toClass.pow K.2)).trans (le_of_eq ?_)
    simp only [exc, ← pow_sup, rk_pow, Nat.card_fin]; ring
  induction n with
  | zero => simpa using unnormalisedHull_nonneg l
  | succ n ih =>
    refine le_rawHull fun K c => ?_
    let f : Ω.Map (Fin (n + 1)) (Fin n) := .ofMat (.pull Fin.succ)
    let g : Ω.Map (Fin (n + 1)) Unit := .ofMat (.pull fun _ => 0)
    have mf : k.toClass.HasMap f := .ofMat _
    have mg : k.toClass.HasMap g := .ofMat _
    have z : k f.ker := mf.preimage (by simp)
    grw [← rawHull_le l c, ← unnormalisedHull_inf_add_quot z l, Nat.cast_succ, add_mul, one_mul, add_comm, ih]
    refine add_le_add (le_trans ?_ ((unnormalisedHull_image mg l _ A).trans_le (unnormalisedHull_mono l le_rfl le_rfl ?_)))
      (le_trans ?_ ((unnormalisedHull_image mf l _ (A.pow _)).trans_le (unnormalisedHull_mono l le_rfl le_rfl (sup_le ?_ (f.preimage_mono bot_le)))))
    · refine unnormalisedHull_mono l le_rfl (fun x m => Lin.Map.mem_image.2 ⟨Fin.cons (x ()) 0, ?_, by simp [g]⟩) le_rfl
      simpa [f, Fin.forall_fin_succ] using And.intro m (rfl : (fun _ : Fin n => (0 : Ω.M)) = 0)
    · intro x m; simp_all [g]
    · refine unnormalisedHull_mono l le_rfl (fun x m => Lin.Map.mem_image.2 ⟨Fin.cons 0 x, ?_, by simp [f]⟩) le_rfl
      simpa [Fin.forall_fin_succ] using mem_pow.1 m
    · intro x m; simp_all [f]

variable [Complete Ω] {S : Set Site} {E' E N A : Ω.Sub Unit} {P Q : Sys Ω}

theorem rawHull_down (r : k.Rich) {c : Cancel S E' E} (h : c.In k.toClass) (e : k E') (l : 0 ≤ Λ) (n : k N) (hi : N ≤ E) (lo : E' ≤ A)
    (o : On c.newᶜ N) (o' : On c.newᶜ A) : rawHull k Λ (c.down N) (c.down A) = rawHull k Λ N A / (rk E - rk E') := by
  have d (X : Ω.Sub Unit) : c.down X = c.ψ.preimage ((X ⊔ E').pow _) := by ext y; simp only [c.mem_down, Lin.Map.mem_preimage, mem_pow, pow_unit]
  have z : k (E'.pow (Fin c.n)) := k.toClass.pow e
  have q := c.on_Q
  have b := c.off_new c.on_bot
  have : (E' ⊔ E ⊓ c.Q) ⊓ (N ⊔ E') = N ⊓ c.Q ⊔ E' := by
    rw [sup_inf_assoc_of_le _ le_sup_right, inf_right_comm, inf_eq_right.2 (sup_le hi c.le), Indep.sup_inf (by sites) (by sites)]
    order
  rw [d A, ← unnormalisedHull_image h.1 l, sup_eq_left.2 lo, ← unnormalisedHull_sup_of_le z l (pow_mono lo), d, Lin.Map.image_preimage, sup_comm,
    ← sup_inf_assoc_of_le _ (pow_mono le_sup_right), sup_comm, c.range, ← pow_inf, this, rawHull_pow l, unnormalisedHull_sup_of_le e l lo,
    unnormalisedHull_inf_const r l n h.2 o o' (by simpa), eq_div_iff c.pos.ne']
  linear_combination rawHull k Λ N A * c.scale

end Maass.Ladder.Compact
