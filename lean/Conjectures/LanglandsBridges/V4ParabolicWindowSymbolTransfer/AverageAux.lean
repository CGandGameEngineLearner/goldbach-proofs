import Mathlib

private theorem shiftFixed {A : Type} [Group A] {W : Type} [AddCommMonoid W] (D J : Subgroup A)
    (f : A → W) (g : A) (r : Finset A)
    (hf : ∀ a ∈ D, ∀ x, f (x*a) = f x)
    (hr : (∀ a ∈ r, a ∈ J) ∧ ∀ h ∈ J, ∃! a : ↥r, (a.val*g)⁻¹*(h*g) ∈ D)
    (x : A) (k : J) :
    (∑ a ∈ r, f (x*k.val*a*g)) = ∑ a ∈ r, f (x*a*g) := by
  classical
  choose b hb using fun a : ↥r => (hr.2 _ (J.mul_mem k.property (hr.1 _ a.property))).exists
  have hinj : Function.Injective b := by
    intro a c he
    have ha := hb a
    rw [he] at ha
    have hd := D.mul_mem (D.inv_mem ha) (hb c)
    have hd' : (a.val*g)⁻¹ * (c.val*g) ∈ D := by
      convert hd using 1
      group
    exact (hr.2 c.val (hr.1 _ c.property)).unique hd' (by rw [inv_mul_cancel]; exact D.one_mem)
  rw [← Finset.sum_attach r (fun a => f (x*k.val*a*g)),
      ← Finset.sum_attach r (fun a => f (x*a*g))]
  apply Fintype.sum_bijective b ⟨hinj, Finite.surjective_of_injective hinj⟩
  intro a
  have h := hf _ (hb a) (x * (b a).val * g)
  convert h using 2
  group


theorem PWS.average {A W Ω : Type} [Group A] [AddCommMonoid W] (Δ D J : Subgroup A)
    (lab : A → Ω) (δ : A → W) (r : A → Finset A)
    (hl : ∀ x y, lab x = lab y ↔ ∃ γ∈Δ, ∃ a∈J, y = γ*x*a)
    (hd : ∀ γ∈Δ, ∀ a∈D, ∀ x, δ (γ*x*a) = δ x)
    (hr : ∀ g, (∀ a∈r g, a∈J) ∧ ∀ h∈J, ∃! a : ↥(r g), (a.val*g)⁻¹*(h*g)∈D) :
    ∀ x y, lab x = lab y → ∀ g, (∑ a∈r g, δ (x*a*g)) = ∑ a∈r g, δ (y*a*g) := by
  intro x y h g
  obtain ⟨γ,hγ,k,hk,rfl⟩ := (hl x y).mp h
  have fix : ∀ a∈D, ∀ x, δ (x*a) = δ x := by
    intro a ha t
    simpa using hd 1 Δ.one_mem a ha t
  rw [shiftFixed D J δ g (r g) fix (hr g) (γ*x) ⟨k,hk⟩]
  apply Finset.sum_congr rfl
  intro a _
  simpa only [mul_one,mul_assoc] using (hd γ hγ 1 D.one_mem (x*a*g)).symm
