import Conjectures.TriangleLogSaving.Dc05.Edges
import Conjectures.TriangleLogSaving.Dc05.Mesh
import Conjectures.TriangleLogSaving.Dc05.Tone

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Wdg

open scoped Topology

def Price (Z N D : ℕ) (X V d δ ρ : ℝ) : Prop :=
    0 < rate X V d ∧ ∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ δ → 0 ≤ c → c ≤ δ →
    |((stripe Z N D V d a b c).card:ℝ)*rate X V d -
       sg N*X*((exp (-a)-exp (-b))*(exp c-1))| ≤ ρ*δ^2*(sg N*X)

theorem cost (ε : ℝ) (he : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧
    ∀ {Z N D : ℕ} {X V d δ : ℝ}, Geo Z N D X V d δ → Price Z N D X V d δ ρ →
    ∀ u : ℝ, 0 ≤ u → u ≤ δ →
    let n := (endpoint N D V u).card
    |(n:ℝ)*log V*log d*log X-sg N*X*(u+exp (-u)-1)| ≤ ε*sg N*X*δ^2 := by
  obtain ⟨ρ,hρ,hm⟩ := mesh ε he
  refine ⟨ρ,hρ,?_⟩
  intro Z N D X V d δ g hp u hu hu'
  have hs : 0 < sg N * X := mul_pos (lt_of_lt_of_le zero_lt_one (tone g)) (cap g).2.2
  let f := fun t => ((endpoint N D V t).card:ℝ)*rate X V d / (sg N*X)
  have hz : f 0 = 0 := by simp [f,initCount g]
  specialize hm δ f g.pos g.tiny hz
  have h : |f u - (u + exp (-u) - 1)| ≤ ε*δ^2 := by
    refine hm ?_ u hu hu'
    intro a b ha hab hb
    obtain ⟨hl,hr⟩ := edges g ha hab hb
    dsimp only [f]
    rw [← sub_div, ← sub_mul]
    constructor
    · apply (le_div_iff₀ hs).mpr
      apply le_trans _ (mul_le_mul_of_nonneg_right hl hp.1.le)
      linarith only [(abs_le.mp (hp.2 a b a ha hab hb ha (hab.trans hb))).1]
    · apply (div_le_iff₀ hs).mpr
      apply le_trans (mul_le_mul_of_nonneg_right hr hp.1.le)
      linarith only [(abs_le.mp (hp.2 a b b ha hab hb (ha.trans hab) hb)).2]
  dsimp only [f] at h
  rw [div_sub' hs.ne',abs_div,abs_of_pos hs,div_le_iff₀ hs] at h
  dsimp only
  unfold rate at h
  convert h using 1 <;> ring_nf

end Wdg
