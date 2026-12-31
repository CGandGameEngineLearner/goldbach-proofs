import Conjectures.TriangleLogSaving.Eg05.TrayMass
import Conjectures.TriangleLogSaving.Eg05.TrayRange
import Conjectures.TriangleLogSaving.Eg05.SiteMoments

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05
open EG05.Fourier EG05.Local EG05.Uniform

def yieldAt (B : ℕ) (c : ℝ) :=
  price firstConstant (10000*B)^2 / (4*stackCost c (countCost B) rhoCost)

lemma yieldAt_pos (B : ℕ) (c : ℝ) : 0 < yieldAt B c :=
  div_pos (pow_pos (price_pos firstConstant_pos _) _) (mul_pos (by norm_num) (stackCost_pos ..))

namespace Site
variable {C B A F D E : ℕ} {V : Oct Segment} {c : ℝ} (s : Site C B)

def kept (V : Oct Segment) (w : Walk) :=
  w.1 ∈ s.mods ∧ w.2 ∈ (color V).points ∧ s.menu.works w

lemma sample (tr : Transfers C) (ha : AmpBudget c)
    (g : Shape V s.M s.W A F D E) (v : A*F*D*E = s.K*s.T^16)
    (hr : ∀ o : Seat, Ready (o.turn V.box) s.M s.W)
    (hv : Fits (color V) s.M) (hi : ∀ x ∈ (color V).points, immersed s.M x) :
    ∃ R : Finset Walk, (∀ w ∈ R, s.kept V w) ∧ tagsApart R ∧
      yieldAt B c * (s.T:ℝ)^32 ≤ EG05.height s.M^4*R.card := by
  have he : volume A F D E = (s.K:ℝ)*s.T^16 := by unfold volume; exact_mod_cast v
  let R₀ := chosen s.menu s.M V s.mods
  have h₀ (w : Walk) (hw : w ∈ R₀) : s.kept V w := chosen_mem hw
  have h₁ (w : Walk) (hw : w ∈ R₀) : Promising V.box s.mods s.negSide s.negSide w := by
    obtain ⟨hk,hv,hm⟩ := h₀ _ hw
    exact Menu.promising hm hk hv
  have hp := g.first s.bounded tr s.level s.cw s.wc hv hi
    (fun _ hk => s.setup hk) (fun _ hk => (s.mod_size hk).2.1)
    s.moduli.small s.massMods.1 s.kp firstConstant_pos s.cost s.menu_profit
  have h₂ := s.regime.sieve s.Ppow
  obtain ⟨R,hR,ht,hu⟩ := g.extract s.level (s.budget ha) hr h₂ h₂ (by rw [he]; exact s.loss)
    h₁ (price_pos firstConstant_pos _) hp
  refine ⟨R,fun _ hw => h₀ _ (hR hw),ht,?_⟩
  rw [he] at hu
  have hh := stackCost_pos c (countCost B) rhoCost
  rw [yieldAt,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hk := s.kp
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (s.K:ℝ)^2)
  exact le_trans (le_of_eq (by ring)) (hu.trans_eq (by ring))

end Site
end EG05
end
