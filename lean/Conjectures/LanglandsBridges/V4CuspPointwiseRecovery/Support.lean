import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection
open HFD.Cyclic
namespace CPR

variable {A B : Type} [Group A]

theorem charProp (Δ : Subgroup A) (χ : Δ → ℂ) (f : A → ℂ)
    (hf : ∀ δ : Δ, ∀ x, f (δ.val*x) = χ δ * f x) (g) (hg : g ∈ Z f) :
    ∀ δ : Δ, ∀ x, g (δ.val*x) = χ δ * g x := by
  intro δ x
  induction hg using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    simp only [T,mul_assoc,hf]
  | zero => simp
  | add u v _ _ hu hv => simp only [Pi.add_apply,hu,hv,mul_add]
  | smul c u _ hu => simp only [Pi.smul_apply,smul_eq_mul,hu]; exact mul_left_comm _ _ _

theorem support (Δ J : Subgroup A) (shell : Finset A)
    (C : Subring ℂ) (χ : Δ →* Cˣ) (rad : B → A → Prop)
    (S : B → Finset A → Finset A) (f : A → ℂ)
    (hf : ∀ δ : Δ, ∀ x, f (δ.val*x) = ((χ δ).val : ℂ) * f x)
    (hs : ∀ b W, (S b W).Nonempty ∧ ∀ a∈S b W, rad b a)
    (hv : ∀ b (W : Finset A), ∀ x∈W, ∀ y, rad b y → (∑ a∈S b W, f (a*y*x)) = 0)
    (red : ∀ x, (∃ δ : Δ, ∃ y∈shell, ∃ j∈J, x = δ.val*y*j) ∨
      ∃ b : B, ∀ u, rad b u → ∃ δ : Δ, χ δ = 1 ∧ ∃ j∈J, u*x = δ.val*x*j)
    (g) (hg : g ∈ Z f) (fix : ∀ j∈J, T j g = g) (x : A) (hx : g x ≠ 0) :
    ∃ δ : Δ, ∃ y∈shell, ∃ j∈J, x = δ.val*y*j := by
  rcases red x with h|⟨b,hb⟩
  · exact h
  exfalso
  have ch := charProp Δ (fun δ => ((χ δ).val : ℂ)) f hf g hg
  obtain ⟨y,hy⟩ := (hs b ∅).1
  obtain ⟨W,hn,hr,hw⟩ := HFD.vanish f (rad b) (S b) (hs b) (hv b) g hg (y⁻¹*x)
  have same (a : A) (ha : a ∈ W) : g (a*y*(y⁻¹*x)) = g x := by
    obtain ⟨δ,hδ,j,hj,eq⟩ := hb a (hr a ha)
    rw [mul_assoc,mul_inv_cancel_left,eq,show g (δ.val*x*j) = g (δ.val*x) from congrFun (fix j hj) _, ch,hδ]
    simp
  have h := hw y ((hs b ∅).2 y hy)
  rw [Finset.sum_congr rfl same, Finset.sum_const,nsmul_eq_mul] at h
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hn).ne') hx) h

end CPR