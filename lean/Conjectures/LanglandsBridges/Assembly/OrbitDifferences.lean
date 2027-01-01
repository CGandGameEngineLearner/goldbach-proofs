import Conjectures.LanglandsBridges.Assembly.RationalPeriod
import Conjectures.LanglandsBridges.Assembly.PeriodLaw
open LiuSynthesis LiuAssembly
namespace V1Assembly
set_option maxHeartbeats 2800000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Γ : Subgroup G}

theorem orbitKernel (d : Period Γ) (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ)
    (T : Module.End ℂ (G → ℂ))
    (comm : ∀ x u, rightTranslate G x (T u) = T (rightTranslate G x u))
    (vanish : T (d.term f) = 0) :
    ∀ y ∈ Submodule.span ℂ (Set.range fun x => rightTranslate G x f), T (d.term y) = 0 := by
  intro y hy
  suffices y ∈ locallyConstantQuotient Γ ∧ T (d.term y) = 0 from this.2
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨x,rfl⟩ := h
    refine ⟨⟨?_,hf.2.comp_continuous (continuous_id.mul (continuous_const (y:=x)))⟩,?_⟩
    · intro γ hγ a
      change f (γ*a*x) = f (a*x)
      rw [mul_assoc,hf.1 γ hγ]
    · have eq : d.term (rightTranslate G x f) = rightTranslate G x (d.term f) :=
        funext fun a => d.term_right f a x
      rw [eq,← comm,vanish,map_zero]
  | zero =>
    have e : d.term 0 = 0 := funext fun a => map_zero (d.termMap a)
    exact ⟨Submodule.zero_mem _,by rw [e,map_zero]⟩
  | add u v _ _ hu hv =>
    have e : d.term (u+v) = d.term u + d.term v :=
      funext fun a => map_add (d.termMap a) ⟨u,hu.1⟩ ⟨v,hv.1⟩
    exact ⟨Submodule.add_mem _ hu.1 hv.1,by rw [e,map_add,hu.2,hv.2,add_zero]⟩
  | smul c u _ hu =>
    have e : d.term (c • u) = c • d.term u :=
      by
        funext a
        exact map_smul (d.termMap a) c ⟨u,hu.1⟩
    exact ⟨Submodule.smul_mem _ _ hu.1,by rw [e,map_smul,hu.2,smul_zero]⟩

theorem orbitDifferences (d : Period Γ) (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ)
    {Z : Type} [Group Z] (δ : Z →* ℝ) (z : Z →* G) {b : ℕ} (χ : Fin b → (Z →* ℂˣ))
    (a : Fin b → Z) :
    let T := (List.ofFn fun i => normalizedLeft δ z (a i) -
        (χ i (a i) : ℂ) • (1 : Module.End ℂ (G → ℂ))).prod
    T (d.term f) = 0 → ∀ y ∈ Submodule.span ℂ (Set.range fun x => rightTranslate G x f),
      T (d.term y) = 0 := by
  intro T
  apply orbitKernel d f hf T
  intro x u
  let A := fun i => normalizedLeft δ z (a i) - (χ i (a i) : ℂ) • (1 : Module.End ℂ (G → ℂ))
  have h (i) (g) : rightTranslate G x (A i g) = A i (rightTranslate G x g) := by
    funext w
    change (Real.sqrt (δ (a i)) : ℂ)⁻¹ * g (z (a i) * (w*x)) - (χ i (a i) : ℂ) * g (w*x) =
      (Real.sqrt (δ (a i)) : ℂ)⁻¹ * g (z (a i) * w*x) - (χ i (a i) : ℂ) * g (w*x)
    rw [mul_assoc]
  have e := pullWord (rightTranslate G x) A A h (List.ofFn id) u
  simp only [List.map_ofFn,Function.comp_id] at e
  exact e
#print axioms orbitDifferences
end V1Assembly
