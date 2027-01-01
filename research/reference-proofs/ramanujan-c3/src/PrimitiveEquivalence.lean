import CompletionGrade
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (ψ : W × SL →* B.G)



theorem primitive_iff_root (hp : Completes P ψ) (a : ℂ) :
    PrimitiveValue P ⊤ a ↔ ∃ y : V, y ≠ 0 ∧ (ψ (D.frob,1)).val.val y = a • y := by
  obtain ⟨hc,hd⟩ := completion_grade P ψ hp
  constructor
  · rintro ⟨j,x,_,hx,hm,hn,he⟩
    apply eigen_of_quotient _ _ (range_invariant _ _ hc (j+1)) _ x hn
    let c := (D.half D.frob : ℂ)^j
    have hne : c ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
    have h := (LinearMap.range (P.N^(j+1))).sub_mem he (hd x j hx hm)
    rw [sub_sub_sub_cancel_left,mul_comm a,← smul_smul,← smul_sub] at h
    exact (Submodule.smul_mem_iff _ hne).mp h
  · rintro ⟨x,hx,he⟩
    apply detects_grade P ⊤ _ (fun _ _ => Submodule.mem_top) _ a x Submodule.mem_top hx he
    refine ⟨hc,?_⟩
    intro y j b hy hm hb
    have e := hd y j hy hm
    rw [hb,smul_smul,mul_comm _ b] at e
    exact e

theorem primitive_pure_iff : PureZero P ↔
    (∃ ψ, Completes P ψ) ∧ ∀ a : ℂ, PrimitiveValue P ⊤ a → ‖a‖ = 1 := by
  rw [pure_iff_roots]
  constructor
  · rintro ⟨φ,hφ,h⟩
    refine ⟨⟨φ,hφ⟩,?_⟩
    intro a ha
    obtain ⟨x,hx,he⟩ := (primitive_iff_root P φ hφ a).mp ha
    exact h x hx a he
  · rintro ⟨⟨φ,hφ⟩,h⟩
    exact ⟨φ,hφ,fun x hx a he => h a ((primitive_iff_root P φ hφ a).mpr ⟨x,hx,he⟩)⟩
