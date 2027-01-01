import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockBase
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.GateSafe
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.SoloDisc
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Scalar

noncomputable section
namespace FTOD.FixedClock.Spin
open Finset CD
open scoped Classical Topology

open Lee Gate

variable {Ω K I J : Type} [Fintype Ω] [Fintype K] [Fintype I] [Fintype J]
  {w : Ω → ℝ} {z : Ω → K → Bool} {t : ℝ}

structure Good (w : Ω → ℝ) (z : Ω → K → Bool) (t : ℝ) : Prop where
  ht : 0 < t
  small : t ≤ 1
  nn : ∀ u, 0 ≤ w u
  sum : ∑ u, w u = 1
  ok : ∀ b : K → ℂ, (∀ k, ‖b k‖ < Real.exp t) →
    (∑ u, (w u:ℂ) * ∏ k, Lee.tag (b k) (z u k)) ≠ 0

lemma Good.sub (h : Good w z t) {f : I → K} (hf : Function.Injective f) :
    Good w (fun u i => z u (f i)) t := by
  refine ⟨h.ht,h.small,h.nn,h.sum,?_⟩
  intro b hb
  let R := {x : K // x ∉ Set.range f}
  let c : I ⊕ R ≃ K := (Equiv.sumCongr (Equiv.ofInjective _ hf) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range f))
  let a (k : K) := Sum.elim b (fun _ => 1) (c.symm k)
  have ha (k : K) : ‖a k‖ < Real.exp t := by
    obtain ⟨i,rfl⟩ := c.surjective k
    dsimp only [a]
    rw [Equiv.symm_apply_apply]
    rcases i with i|i
    · exact hb _
    exact (norm_one (α:=ℂ)).trans_lt (Real.one_lt_exp_iff.mpr h.ht)
  have he (u : Ω) : (∏ k, Lee.tag (a k) (z u k)) = ∏ i, Lee.tag (b i) (z u (f i)) := by
    rw [← c.prod_comp, Fintype.prod_sum_type]
    simp only [a,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,tag,ite_self,
      prod_const_one,mul_one]
    rfl
  simpa only [he] using h.ok a ha

lemma Good.safe {q : Ω → J → I → Bool}
    (h : Good w (fun u (p : J × I) => q u p.1 p.2) t) (hn : 2 ≤ Fintype.card I) :
    Safe w q (fun u j => up univ (q u j)) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  intro s b ha
  let r : ℂ := Real.exp (-t)
  have hr : ‖r‖ < 1 := by simp [r,Complex.norm_exp,Real.exp_lt_one_iff,h.ht]
  have hr0 : r ≠ 0 := by simp [r]
  let f (u : Ω) := (w u:ℂ) / ∏ j, left r (q u j)
  have hl (u : Ω) : ∏ j, left r (q u j) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j _
    apply prod_ne_zero_iff.mpr
    intro i _
    cases q u j i <;> simp [tag,hr0]
  have h0 (x y : J → I → ℂ) (hx : ∀ j, Lee.Small (x j)) (hy : ∀ j, Lee.Small (y j)) :
      (∑ u, f u * ∏ j, wires univ (x j) (y j) (q u j) (q u j)) ≠ 0 := by
    let a (k : J × I) := x k.1 k.2 * y k.1 k.2 / r
    have hh (k : J × I) : ‖a k‖ < Real.exp t := by
      dsimp only [a]
      rw [norm_div,norm_mul,div_lt_iff₀ (norm_pos_iff.mpr hr0)]
      rw [show r = _ from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
        ← Real.exp_add,add_neg_cancel,Real.exp_zero]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hy k.1 k.2).le).trans_lt (hx _ _)
    refine ne_of_eq_of_ne ?_ (h.ok a hh)
    refine sum_congr rfl fun u _ => ?_
    dsimp only [f]
    rw [div_mul_eq_mul_div, mul_comm (↑(w u):ℂ),mul_div_right_comm,
      Fintype.prod_prod_type,← prod_div_distrib,mul_comm]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [wires,left,← prod_div_distrib]
    exact prod_congr rfl fun i _ => by cases q u j i <;> simp [a,Press.Disc.wire,Lee.tag]
  have hh := fold_ne f q q
    (fun j u v => left r u * kernel none (s j) (b j) u v)
    h0 (fun j g hg => local_ne hg none hr (ha j))
  refine ne_of_eq_of_ne ?_ hh
  rw [Read]
  refine sum_congr rfl fun u _ => ?_
  simp only [f,k_none,ite_true,prod_mul_distrib,← mul_assoc,div_mul_cancel₀ _ (hl u)]

end FTOD.FixedClock.Spin
