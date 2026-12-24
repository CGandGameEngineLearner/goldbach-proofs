import Mathlib
import Conjectures.CenterManuscripts.FieldPrimeNonsquare.PrimeChoice
import Conjectures.CenterManuscripts.FieldPrimeNonsquare.Coeff
import Conjectures.CenterManuscripts.FieldPrimeNonsquare.Trace

namespace FieldBound
open Polynomial Algebra Module Finset

def radius (l : List ℚ) := 2 * (den l * (size l+1))+1
def limitD (l : List ℚ) := ((radius l ^ 2)^l.length)^l.length
def answer (l : List ℚ) := bigger (limitD l)

theorem computable_answer : Computable answer := by
  have hden : Primrec den := fac_prim.comp size_prim
  have hr : Primrec radius := Primrec.succ.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp hden (Primrec.succ.comp size_prim)))
  have hl : Primrec limitD := pow_prim (pow_prim (pow_prim hr (Primrec.const 2))
    Primrec.list_length) Primrec.list_length
  exact (bigger_prim.comp hl).to_comp

variable {K : Type} [Field K] [NumberField K]

theorem det_bound (l : List ℚ) (pb : PowerBasis ℚ K) (hn : pb.dim ≤ l.length)
    (hr : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ pb.gen‖ ≤ (den l:ℝ)*((size l:ℝ)+1)) :
    ‖algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)‖ ≤ (limitD l:ℝ) := by
  classical
  let e := Fintype.equivOfCardEq (α:=Fin pb.dim) (β:=K →ₐ[ℚ] ℂ)
    (by rw [Fintype.card_fin,AlgHom.card,pb.finrank])
  rw [Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e,norm_prod]
  unfold limitD
  push_cast
  have hr1 : (1:ℝ) ≤ radius l := by unfold radius;push_cast; exact le_add_of_nonneg_left (by positivity)
  have hr2 : (1:ℝ) ≤ (radius l:ℝ)^2 := one_le_pow₀ hr1
  have hdiff (i j : Fin pb.dim) : ‖e j pb.gen - e i pb.gen‖ ≤ (radius l:ℝ) := by
    apply (norm_sub_le _ _).trans
    unfold radius;push_cast
    linarith [hr (e j),hr (e i)]
  refine le_trans (b:=∏ _ : Fin pb.dim, ((radius l:ℝ)^2)^l.length) ?_ ?_
  · apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    rw [norm_prod]
    refine le_trans (b:=∏ _j ∈ Ioi i, (radius l:ℝ)^2) ?_ ?_
    · apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hdiff i j) _
    · rw [Finset.prod_const]
      apply pow_le_pow_right₀ hr2
      exact le_trans (Finset.card_le_univ _) (by simpa using hn)
  · rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact pow_le_pow_right₀ (one_le_pow₀ hr2) hn

theorem choose_prime (a : K) (l : List ℚ) (h : minpoly ℚ a = pol l ∧
    Algebra.adjoin ℚ ({a} : Set K) = ⊤) : (answer l).Prime ∧ ¬ IsSquare (answer l:K) := by
  obtain ⟨hp,hlt⟩ := bigger_spec (limitD l)
  refine ⟨hp,?_⟩
  have hm : (pol l).Monic := h.1 ▸ minpoly.monic (IsIntegral.of_finite ℚ a)
  have ha : aeval a (pol l) = 0 := by rw [← h.1,minpoly.aeval]
  let b := (den l:K)*a
  have hb : IsIntegral ℤ b := root_integral hm ha
  have ht : Algebra.adjoin ℚ ({b} : Set K) = ⊤ := by
    apply top_unique
    rw [← h.2]
    apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    have hd : (den l:K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (size l)).ne'
    have hb' : b ∈ Algebra.adjoin ℚ ({b} : Set K) := Algebra.subset_adjoin (Set.mem_singleton _)
    have hs := (Algebra.adjoin ℚ ({b} : Set K)).smul_mem hb' (den l:ℚ)⁻¹
    rw [Algebra.smul_def,map_inv₀,map_natCast,show b = (den l:K)*a from rfl,
      inv_mul_cancel_left₀ hd] at hs
    exact hs
  let pb := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ b) ht
  have he : pb.gen = b := PowerBasis.ofAdjoinEqTop_gen _ _
  have hn : pb.dim ≤ l.length := by
    let pa := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ a) h.2
    rw [← pb.finrank,pa.finrank]
    unfold pa
    rw [PowerBasis.ofAdjoinEqTop_dim,h.1]
    exact deg_le l
  have hr (σ : K →ₐ[ℚ] ℂ) : ‖σ pb.gen‖ ≤ (den l:ℝ)*((size l:ℝ)+1) := by
    rw [he,show b = (den l:K)*a from rfl,map_mul,map_natCast,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (root_bound hm ha σ) (by positivity)
  exact no_square pb (he.symm ▸ hb) hp ((det_bound l pb hn hr).trans_lt (by exact_mod_cast hlt))
end FieldBound
