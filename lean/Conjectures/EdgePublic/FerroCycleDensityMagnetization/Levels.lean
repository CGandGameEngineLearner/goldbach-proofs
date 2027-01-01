import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Solo
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Operators

noncomputable section
namespace FTOD.CD
open Finset Press Filter
open scoped Classical Topology
variable {I J Ω : Type} [Fintype I] [Fintype J] [Fintype Ω] {l : ℕ} {β t ε : ℝ}

def pattern (e : J → I → X l) (u : Col l) (j : J) := up univ (fun i => u (e j i))

def UnitCost (I : Type) [Fintype I] (ε d : ℝ) : Prop :=
  ∀ {l : ℕ} {β t : ℝ} {J : Type} [Fintype J] (e : J → I → X l),
    Function.Injective (Function.uncurry e) → 0 < β → 0 < t → t ≤ 1 →
    Calm (diagLaw l β t) (pattern e) ε (d*t)

lemma shrink {w : Ω → ℝ} (hw : ∀ u, 0 ≤ w u) (hw1 : (∑ u, w u) = 1)
    {f : Ω → J → ℝ} {d v : ℝ} (hc : Calm w f ε d) (hv : 0 ≤ v) (hvd : v ≤ d) :
    Calm w f ε v := by
  intro c h
  let g u := ∑ j, c j * (f u j - mu w f j)
  let F (x : ℝ) := ∑ u, w u * Real.exp (x * (g u - ε*Fintype.card J))
  have eq (x : ℝ) : F x ≤ 1 ↔
      (∑ u, w u * Real.exp (x*g u)) ≤ Real.exp (ε*x*Fintype.card J) := by
    have hF : F x = (∑ u, w u * Real.exp (x*g u)) / Real.exp (ε*x*Fintype.card J) := by
      rw [Finset.sum_div]
      exact sum_congr rfl fun u _ => by
        rw [show x*(g u-ε*Fintype.card J) = x*g u-ε*x*Fintype.card J by ring,Real.exp_sub,
          mul_div_assoc]
    rw [hF,div_le_one (Real.exp_pos _)]
  apply (eq v).mp
  have hF : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul,F,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro u _
    rw [mul_left_comm a, mul_left_comm b,← mul_add,add_mul,mul_assoc a,mul_assoc b]
    exact mul_le_mul_of_nonneg_left
      (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab) (hw u)
  exact (hF.le_max_of_mem_Icc (Set.mem_univ 0) (Set.mem_univ d) ⟨hv,hvd⟩).trans
    (max_le (by simp [F,hw1]) ((eq d).mpr (hc c h)))

lemma below_unit {d : ℝ} (hd : 0 < d) (h : UnitCost I ε d) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), UnitCost I ε v := by
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hd)] with v hv h'
  intro l β t J inst e he hb ht ht'
  exact shrink (Disc.mass_nonneg hb t) (Disc.mass_one _ hb _) (h e he hb ht ht')
    (mul_nonneg (le_of_lt hv) ht.le) (mul_le_mul_of_nonneg_right (le_of_lt h') ht.le)

lemma single_base (hc : Fintype.card I ≤ 1) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ UnitCost I ε d := by
  let d := min (1/4) (ε/16)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  refine ⟨d,hd,?_⟩
  intro l β t J inst e hi hb ht _ c h
  cases isEmpty_or_nonempty I with
  | inl hem =>
    simp only [mu,pattern,up,IsEmpty.forall_iff,ite_true,mul_one,Disc.mass_one l hb,
      sub_self,mul_zero,sum_const_zero,Real.exp_zero]
    exact Real.one_le_exp_iff.mpr (by positivity)
  | inr hne =>
    let i := Classical.choice hne
    have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hc
    let g (j : J) := e j i
    have hg : Function.Injective g := by
      intro a b h
      exact congrArg Prod.fst (hi (a₁:=(a,i)) (a₂:=(b,i)) h)
    have hp (u : Col l) (j : J) : pattern e u j = spinValue (u (g j)) + 1/2 := by
      have iff : (∀ k ∈ (univ : Finset I), u (e j k) = true) ↔ u (g j) = true :=
        ⟨fun h' => h' i (mem_univ _), fun h' k _ => by rw [Subsingleton.elim k i];exact h'⟩
      simp only [pattern,up,iff]
      cases u (g j) <;> norm_num [spinValue]
    have hμ (j : J) : mu (diagLaw l β t) (pattern e) j =
        Axis.mean l β t (spinZ (0:X l)) + 1/2 := by
      simp only [mu,hp,mul_add,sum_add_distrib,← sum_mul,Disc.mean_site,Disc.mass_one l hb,one_mul]
    simp only [hμ,hp,add_sub_add_right_eq_sub]
    refine (Solo.solo_cost hg hb ht c h (by positivity : 0 ≤ d*t) ?_).trans ?_
    · linarith only [mul_le_mul_of_nonneg_right
        (show d ≤ 1/4 from min_le_left _ _) ht.le]
    · rw [Real.exp_le_exp, div_le_iff₀ ht]
      have hu : 16*d ≤ ε := by linarith only [show d ≤ ε/16 from min_le_right _ _]
      linarith only [mul_le_mul_of_nonneg_right hu
        (by positivity : 0 ≤ d*t^2*Fintype.card J)]


end FTOD.CD
