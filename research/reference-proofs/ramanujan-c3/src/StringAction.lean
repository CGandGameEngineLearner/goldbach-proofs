import InvariantBlock
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
open scoped Matrix
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (E H F : End ℂ V)
    (ef : ∀ v, E (F v) = F (E v) + H v)
    (eh : ∀ v, E (H v) = H (E v) - (2 : ℂ) • E v)
    (hf : ∀ v, H (F v) = F (H v) - (2 : ℂ) • F v)
    (n : ℕ) (ρ : SL →* End ℂ V)
    (hu : ∀ t, ρ (upper t) = truncated n E t)
    (hl : ∀ t, ρ (lower t) = truncated n F t)

include ef hf hu hl in
theorem string_action [Module.Finite ℂ V] (g : SL) (x : StringPoint E H n) :
    ρ g (curve F x) = curve F (g • x) := by
  have hs : g ∈ Submonoid.closure (Set.range roots) := by rw [generate];trivial
  induction hs using Submonoid.closure_induction generalizing x with
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul,mul_apply_eq_comp,hb,ha,mul_smul]
  | mem a ha =>
    obtain ⟨⟨b,t⟩,rfl⟩ := ha
    obtain ⟨he,hup,hd,hlo⟩ := stringRules E H F ef hf x.v x.m x.primitive x.wt
    let P := fun a b : ℂ => ∑ i ∈ Finset.range (x.m+1),
      (a^(x.m-i) * b^i) • dividedString F x.v i
    cases b
    · change ρ (lower t) (P (x.u 0) (x.u 1)) = P ((lower t • x.u) 0) ((lower t • x.u) 1)
      rw [hl,(lowerAct t x.u).1,(lowerAct t x.u).2]
      exact Conjectures.GeneralizedRamanujan.LowerStringExponential V F x.m n (dividedString F x.v)
        x.bound hd hlo t (x.u 0) (x.u 1)
    · change ρ (upper t) (P (x.u 0) (x.u 1)) = P ((upper t • x.u) 0) ((upper t • x.u) 1)
      rw [hu,(upperAct t x.u).1,(upperAct t x.u).2]
      exact Conjectures.GeneralizedRamanujan.UpperStringExponential V E x.m n (dividedString F x.v)
        x.bound he hup t (x.u 0) (x.u 1)

theorem string_axis (x : StringPoint E H n) (h : x.u 1 = 0) :
    curve F x = x.u 0 ^ x.m • x.v := by
  unfold curve
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp [dividedString]
  · intro i _ hi
    simp [h,zero_pow hi]

include ef hf hu hl in
theorem string_diagonal [Module.Finite ℂ V] (z : ℂˣ) (v : V) (m : ℕ)
    (hb : m < n) (he : E v = 0) (hh : H v = (m : ℂ) • v) :
    ρ (diagonal z) v = (z : ℂ)^m • v := by
  let x : StringPoint E H n := ⟨m,v,hb,he,hh,![1,0]⟩
  have hx : curve F x = v := by
    rw [string_axis E H F n x rfl]
    change (1 : ℂ)^m • v = v
    simp
  have hd : (diagonal z • x).u 0 = (z : ℂ) ∧ (diagonal z • x).u 1 = 0 := by
    change (((Matrix.SpecialLinearGroup.diag2 (z : ℂ) z.ne_zero).val *ᵥ ![1,0]) 0 = _) ∧ (((Matrix.SpecialLinearGroup.diag2 (z : ℂ) z.ne_zero).val *ᵥ ![1,0]) 1 = _)
    simp [Matrix.SpecialLinearGroup.diag2_coe,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  have e := string_action E H F ef hf n ρ hu hl (diagonal z) x
  rw [hx,string_axis E H F n _ hd.2,hd.1] at e
  exact e
