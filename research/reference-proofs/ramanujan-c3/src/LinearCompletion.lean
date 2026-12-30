import LabelTwist
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}

abbrev fullGL (V : Type) [AddCommGroup V] [Module ℂ V] :=
  (⊤ : Subgroup (End ℂ V)ˣ)

def linearWeil (P : LocalWD D B) : W →* fullGL V :=
  (Subgroup.inclusion (show B.G ≤ fullGL V from le_top)).comp P.r

omit [FiniteDimensional ℂ V] in
theorem spectral_intertwiner {S T : End ℂ V} (u : (End ℂ V)ˣ) (e : u.val * S = T * u.val)
    (h : UnitRoots T) : UnitRoots S := by
  intro x hx z hz
  have hu : u.val x ≠ 0 := by
    intro ha
    apply hx
    have hb := congrArg (fun f : End ℂ V => f x) u.inv_val
    change u.inv (u.val x) = x at hb
    rw [ha,map_zero] at hb
    exact hb.symm
  exact h _ hu z (by rw [← mul_apply_eq_comp,← e,mul_apply_eq_comp,hz,map_smul])

theorem pure_of_linear_completion (P : LocalWD D B) (ψ : W × SL →* B.G) (h : Completes P ψ)
    (χ : W × SL →* fullGL V) (hr : RealizesWD (linearWeil P) D.half P.N χ)
    (hs : UnitRoots (wdValue χ (D.frob,1))) : PureZero P := by
  let ψ' := (Subgroup.inclusion (show B.G ≤ fullGL V from le_top)).comp ψ
  have hp : RealizesWD (linearWeil P) D.half P.N ψ' :=
    ⟨fun a => congrArg (Subgroup.inclusion (show B.G ≤ fullGL V from le_top)) (h.1.1 a),h.1.2⟩
  have ht : Tangent (fullGL V) P.N := fun p hv =>
    P.tangent p (fun u _ => hv u (Subgroup.mem_top _))
  obtain ⟨u,_,_,_,e⟩ := wdUnique (fullGL V) le_rfl (fun _ _ => Subgroup.mem_top _)
    (fun _ _ _ _ => Subgroup.mem_top _) _ _ _ ht χ ψ' hr hp
  refine (pure_iff_roots P).mpr ⟨ψ,h,spectral_intertwiner u.val ?_ hs⟩
  exact congrArg (fun g : fullGL V => g.val.val)
    (mul_inv_eq_iff_eq_mul.mp (e (D.frob,1)))

theorem pure_iff_linear_completion (P : LocalWD D B) :
    PureZero P ↔ (∃ ψ, Completes P ψ) ∧
      ∃ χ : W × SL →* fullGL V, RealizesWD (linearWeil P) D.half P.N χ ∧
        UnitRoots (wdValue χ (D.frob,1)) := by
  constructor
  · intro hp
    obtain ⟨ψ,h,hs⟩ := (pure_iff_roots P).mp hp
    exact ⟨⟨ψ,h⟩,(Subgroup.inclusion (show B.G ≤ fullGL V from le_top)).comp ψ,
      ⟨fun a => congrArg (Subgroup.inclusion (show B.G ≤ fullGL V from le_top)) (h.1.1 a),h.1.2⟩,hs⟩
  rintro ⟨⟨ψ,h⟩,χ,hr,hs⟩
  exact pure_of_linear_completion P ψ h χ hr hs
