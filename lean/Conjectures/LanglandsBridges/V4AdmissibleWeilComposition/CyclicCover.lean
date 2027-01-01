import Mathlib

namespace AC

set_option maxHeartbeats 400000 in
theorem cyclicCover (p : ℕ) (F : Type) [Field F] :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let c := fun x : B => ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x
    let geom := {g : Γ | ∀ x, c x → g x = x}
    let W := {g : Γ | ∃ d : ℕ, (∀ x, c x → g x = x ^ (p ^ d)) ∨
      (∀ x, c x → (g⁻¹) x = x ^ (p ^ d))}
    ∀ (N : Subgroup Γ), (∀ g ∈ N, g ∈ W) →
      ∃ φ : N, ∀ g : N, ∃ y : N, y.val ∈ geom ∧ y⁻¹ * g ∈ Subgroup.zpowers φ := by
  classical
  intro B Γ c geom W N hN
  let Q := fun d : ℕ => fun g : N => ∀ x, c x → g.val x = x ^ (p ^ d)
  have step : ∃ φ : N, ∀ m : ℕ, 0 < m → ∀ g : N, Q m g →
      ∃ e : ℕ, e < m ∧ Q e (φ⁻¹ * g) ∧ Q e (g * φ⁻¹) := by
    by_cases h : ∃ d : ℕ, 0 < d ∧ ∃ s : N, Q d s
    · let d := Nat.find h
      obtain ⟨hd,φ,hφ⟩ := (show 0 < d ∧ ∃ s : N, Q d s from Nat.find_spec h)
      refine ⟨φ,fun m hm g hg => ?_⟩
      have le : d ≤ m := Nat.find_min' h ⟨hm,g,hg⟩
      have ep : p ^ m = p ^ d * p ^ (m - d) := by rw [← pow_add, Nat.add_sub_of_le le]
      refine ⟨m - d, by omega, ?_, ?_⟩
      · intro x hx
        change φ.val⁻¹ (g.val x) = _
        rw [hg x hx, ep, pow_mul, ← hφ x hx, map_pow]
        exact congrArg (fun z : B => z ^ (p ^ (m - d))) (φ.val.symm_apply_apply x)
      · intro x hx
        have hc : c (φ.val⁻¹ x) := by
          obtain ⟨i,hi,he⟩ := hx
          exact ⟨i,hi,by rw [← map_pow,he]⟩
        change g.val (φ.val⁻¹ x) = _
        rw [hg _ hc, ep, pow_mul, ← hφ _ hc]
        exact congrArg (fun z : B => z ^ (p ^ (m - d))) (φ.val.apply_symm_apply x)
    · exact ⟨1,fun m hm g hg => False.elim (h ⟨m,hm,g,hg⟩)⟩
  obtain ⟨φ,hφ⟩ := step
  let K := Subgroup.zpowers φ
  have hk : φ ∈ K := Subgroup.mem_zpowers φ
  let good := fun g : N => ∃ y : N, y.val ∈ geom ∧ y⁻¹ * g ∈ K
  have cover (m : ℕ) : ∀ g : N, Q m g → good g ∧ good g⁻¹ := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro g hg
      by_cases hm : m = 0
      · subst m
        have hf : g.val ∈ geom := fun x hx => by simpa using hg x hx
        refine ⟨⟨g,hf,by simp⟩,⟨g⁻¹,?_,by simp⟩⟩
        intro x hx
        apply g.val.injective
        exact (AlgEquiv.apply_symm_apply g.val x).trans (hf x hx).symm
      obtain ⟨e,he,hl,hr⟩ := hφ m (Nat.pos_of_ne_zero hm) g hg
      obtain ⟨y,hy,hgy⟩ := (ih e he _ hr).1
      obtain ⟨z,hz,hgz⟩ := (ih e he _ hl).2
      refine ⟨⟨y,hy,?_⟩,⟨z,hz,?_⟩⟩
      · simpa only [mul_assoc,inv_mul_cancel,mul_one] using K.mul_mem hgy hk
      · simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel,mul_one] using
          K.mul_mem hgz (K.inv_mem hk)
  refine ⟨φ,?_⟩
  intro g
  obtain ⟨m,hg|hg⟩ := hN g.val g.property
  · exact (cover m g hg).1
  · have hi := (cover m g⁻¹ hg).2
    rwa [inv_inv] at hi

end AC
