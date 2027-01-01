import Separate125
namespace ResearchSupport.Defs.Ramanujan.C3.DegreeRoot
open Polynomial Topology Filter
noncomputable section
variable {K : Type} [NormedField K] [IsAlgClosed K]

@[instance_reducible] def units_divisible : DivisibleBy (Additive Kˣ) ℤ := by
  let _ : DivisibleBy (Additive Kˣ) ℕ := by
    apply divisibleByOfSMulRightSurj
    intro n hn x
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : K) (Nat.pos_of_ne_zero hn)
    have he : a ≠ 0 := by
      intro h
      rw [h,zero_pow hn] at ha
      exact x.toMul.ne_zero ha.symm
    refine ⟨Additive.ofMul (Units.mk0 a he),?_⟩
    apply Additive.toMul.injective
    simp only [toMul_nsmul]
    exact Units.ext ((Units.val_pow_eq_pow_val _ _).trans ha)
  exact AddGroup.divisibleByIntOfDivisibleByNat _

theorem extend_root {d : ℕ} (S : Subgroup Kˣ)
    (h : ∀ x ∈ S, x^d = 1 → x = 1) :
    ∃ f : Kˣ →* Kˣ, ∀ x ∈ S, f (x^d) = x := by
  let _ : DivisibleBy (Additive Kˣ) ℤ := units_divisible
  let p : S →* Kˣ := S.subtype ^ d
  have hp : Function.Injective p.toAdditive := fun _ _ e =>
    congrArg Additive.ofMul (pow_injective S h (congrArg Additive.toMul e))
  obtain ⟨u,hu⟩ := (Module.Baer.of_divisible (Additive Kˣ)).extension_property_addMonoidHom
    p.toAdditive hp S.subtype.toAdditive
  exact ⟨u.toMultiplicative,fun x hx =>
    congrArg Additive.toMul (DFunLike.congr_fun hu (Additive.ofMul (⟨x,hx⟩ : S)))⟩

#print axioms extend_root
