import Mathlib
namespace V1Assembly.TraceRoute
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
theorem openSection (P L : Subgroup G) (τ : Representation ℂ (↥P) V)
    (v : V) (a : ↥P →* ℂ)
    (fix : ∀ p : ↥P, p.val ∈ L → a p = 1 ∧ τ p v = v) :
    ∃ F : G → V, F 1 = v ∧
      (∀ p : ↥P, ∀ g, F (p.val*g) = a p • τ p (F g)) ∧
      (∀ g, ∀ k ∈ L, F (g*k) = F g) := by
  classical
  let mem := fun g : G => ∃ p : ↥P, p.val⁻¹*g ∈ L
  let F := fun g => if h : mem g then a h.choose • τ h.choose v else 0
  have val (p : ↥P) (g : G) (hp : p.val⁻¹*g ∈ L) : F g = a p • τ p v := by
    have e : mem g := ⟨p,hp⟩
    dsimp only [F]
    rw [dite_eq_left e]
    have m : (p⁻¹ * e.choose).val ∈ L := by
      simpa [mul_assoc] using L.mul_mem hp (L.inv_mem e.choose_spec)
    obtain ⟨u,w⟩ := fix _ m
    calc
      _ = a (p*(p⁻¹*e.choose)) • τ (p*(p⁻¹*e.choose)) v := by rw [mul_inv_cancel_left]
      _ = _ := by rw [map_mul a,map_mul τ,mul_apply_eq_comp,u,w,mul_one]
  refine ⟨F,?_,?_,?_⟩
  · simpa using val 1 1 (by simp)
  · intro p g
    by_cases h : mem g
    · obtain ⟨q,hq⟩ := h
      rw [val q g hq,val (p*q) _ (by simpa [mul_inv_rev,mul_assoc] using hq),
        map_mul,map_mul,mul_apply_eq_comp,map_smul,mul_smul,smul_comm]
    have hn : ¬mem (p.val*g) := by
      rintro ⟨q,hq⟩
      exact h ⟨p⁻¹*q,by simpa [mul_inv_rev,mul_assoc] using hq⟩
    simp [F,hn,h]
  intro g k hk
  by_cases h : mem g
  · obtain ⟨q,hq⟩ := h
    rw [val q g hq,val q _ (by rw [← mul_assoc];exact L.mul_mem hq hk)]
  have hn : ¬mem (g*k) := by
    rintro ⟨q,hq⟩
    exact h ⟨q,by simpa [mul_assoc] using L.mul_mem hq (L.inv_mem hk)⟩
  simp [F,hn,h]

theorem flatSection (P L : Subgroup G) (τ : Representation ℂ (↥P) V)
    (v : V) {N : ℕ} (h : ↥P →* Multiplicative (Fin N → ℤ))
    {O : Type} [CommRing O] [Algebra ℂ O]
    (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (pt ev : O →ₐ[ℂ] ℂ)
    (fix : ∀ p : ↥P, p.val ∈ L → h p = 1 ∧ τ p v = v) :
    let mon := fun p : ↥P => e (AddMonoidAlgebra.single (h p).toAdd 1)
    ∃ F : G → V, F 1 = v ∧
      (∀ p : ↥P, ∀ g, F (p.val*g) = (ev (mon p) / pt (mon p)) • τ p (F g)) ∧
      (∀ g, ∀ k ∈ L, F (g*k) = F g) := by
  intro mon
  have unit (p) (hp : h p = 1) : mon p = 1 := by
    unfold mon
    rw [hp]
    exact map_one e
  let b : ↥P →* ℂ := {
    toFun := fun p => ev (mon p) / pt (mon p)
    map_one' := by rw [unit _ (map_one _),map_one,map_one,div_one]
    map_mul' := by
      intro p q
      have m : mon (p*q) = mon p * mon q := by
        unfold mon
        rw [← map_mul,AddMonoidAlgebra.single_mul_single,one_mul,map_mul h]
        rfl
      rw [m,map_mul,map_mul,div_mul_div_comm] }
  exact openSection P L τ v b fun p hp =>
    ⟨by change ev (mon p) / pt (mon p) = 1; rw [unit _ (fix p hp).1,map_one,map_one,div_one],(fix p hp).2⟩
#print axioms flatSection
end V1Assembly.TraceRoute
