import Conjectures.TriangleLogSaving.Gh08.Kernel
import Conjectures.TriangleLogSaving.Gh08.Sum
import Conjectures.TriangleLogSaving.Gh08.Curve

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AreaH

open scoped Topology

theorem models : ∀ ε:ℝ, 0<ε → ∀ᶠ x : ℕ in atTop, ∀ hi j : Bool, ∀ η : ℝ, |η| ≤ margin x → |model x (leftE hi) (rightE hi) η j - (∫ a in (leftE hi)..(rightE hi), (1/a)*curve j a)| ≤ ε := by
  intro ε he
  let δ := ε/200
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [small, kernel δ hd, bound_layers, inner_curve δ hd, outer_curve δ hd]
    with x hx hk hb hi' ho hi j η hη
  have hh := hη.trans hx.2
  have hs := (abs_le.mp hh).1
  have hm := hb (leftE hi+η) (rightE hi-η)
    (by cases hi <;> norm_num [leftE] <;> linarith)
    (by cases hi <;> norm_num [rightE] <;> linarith)
  rw [model_eq]
  have peri (p : ℕ) (hp : p ∈ layer x (leftE hi+η) (rightE hi-η)) :
      |(∑ r ∈ mults x p η j, 1/(r:ℝ)*kern x (p*r)) - curve j (lv x p)| ≤ 11*δ := by
    obtain ⟨hp',ha,hu⟩ := outside hh hp
    cases j
    · simp only [mults, Bool.false_eq_true, ↓reduceIte, sum_singleton, Nat.cast_one, mul_one,
        div_one, one_mul, curve]
      exact (hk p hp' (by linarith [ha.2])).trans (by linarith)
    · have hs' : ∑ r ∈ splitP x p η, 1/(r:ℝ) ≤ 10 :=
        hb _ _ (by linarith) (by linarith [ha.1])
      have hs'' := approx_sum hd hs' (fun r => kern x (p*r)) (fun r => 1/(1-lv x p-lv x r))
        (by
          intro r hr
          obtain ⟨hpr,heq,hl⟩ := inside hh hp' ha hr
          simpa only [heq, ← sub_sub] using hk _ hpr hl)
      have hg := hi' p η hη ha hu
      change |(∑ r ∈ splitP x p η, 1/(r:ℝ)*kern x (p*r)) - curve true (lv x p)| ≤ 11*δ
      exact (abs_sub_le _ _ _).trans ((add_le_add hs'' hg).trans (by linarith))
  have hsum := approx_sum (show 0 < 11*δ by positivity) hm
    (fun p => ∑ r ∈ mults x p η j, 1/(r:ℝ)*kern x (p*r)) (fun p => curve j (lv x p)) peri
  exact (abs_sub_le _ _ _).trans ((add_le_add hsum (ho hi j η hη)).trans (by unfold δ; linarith))
end AreaH
