import Conjectures.LanglandsBridges.Assembly.Core.SourceHecke
noncomputable section
namespace LiuSynthesis

theorem quotientEigen {A X H : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup X]
    [Module ℂ X] [Group H] {τ : Representation ℂ H A} {π : Representation ℂ H X}
    {y : A} {x : X} (ker : ∀ a, τ.asAlgebraHom a y = 0 → π.asAlgebraHom a x = 0)
    {n : ℕ} (b : Fin n → H) (c : ℂ) (h : ∑ j, τ (b j) y = c • y) :
    ∑ j, π (b j) x = c • x := by
  have k := ker ((∑ j, MonoidAlgebra.of ℂ H (b j)) - c • (1 : MonoidAlgebra ℂ H))
  simpa only [map_sub,map_sum,map_smul,map_one,LinearMap.sub_apply,LinearMap.sum_apply,
    Representation.asAlgebraHom_of,LinearMap.smul_apply,one_apply_eq_self,sub_eq_zero] using
    k (by simp only [map_sub,map_sum,map_smul,map_one,LinearMap.sub_apply,LinearMap.sum_apply,
      Representation.asAlgebraHom_of,LinearMap.smul_apply,one_apply_eq_self,sub_eq_zero,h])

variable {I X A C M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup C] [Module ℂ C] [Group M]
  {G : I → Type} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)} [DecidableEq I]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  {π : Representation ℂ (Adeles G K) X} {τ : Representation ℂ (Adeles G K) A}
  {P : Subgroup (Adeles G K)} {m : P →* M} {σ : Representation ℂ M C}

def Inducing.MatchesSource (D : Inducing τ P m σ) (π : Representation ℂ (Adeles G K) X)
    (U : Set I) (x : X) : Prop :=
  ∀ (v : U) (a : G v.val) (n : ℕ) (b : Fin n → G v.val), Reps (K v.val) a n b →
    ∃ p : Fin n → P, (∀ j i, i ∉ U → (p j).val i = 1) ∧
      (∀ j, (p j).val⁻¹ * RestrictedProduct.mulSingle K v.val (b j) ∈ level G K U) ∧
      ∀ c : ℂ, (∀ u : C, (∀ r : P, r.val ∈ level G K U → σ (m r) u = u) →
        ∑ j, Complex.exp (D.height (p j)) • σ (m (p j)) u = c • u) →
          ∑ j, π (RestrictedProduct.mulSingle K v.val (b j)) x = c • x

theorem Inducing.source (D : Inducing τ P m σ) (h : Occurs τ π)
    (simple : CyclicSimple π) (smooth : ∀ y, IsLocallyConstant (fun g => τ g y))
    (hK : ∀ i, IsCompact (K i : Set (G i))) {x₀ : X} (hne : x₀ ≠ 0)
    (U : Set I) (sub : U ⊆ sourcePlaces G K π) (pk : LocalPK G K P U) :
    ∃ (x : X) (u : C), x ≠ 0 ∧ u ≠ 0 ∧
      (∀ a ∈ level G K U, π a x = x) ∧
      (∀ p : P, p.val ∈ level G K U → σ (m p) u = u) ∧ D.MatchesSource π U x := by
  obtain ⟨_,x,y,hx,hy,fix,ker⟩ := sourceJoint G K h simple smooth hK hne
  have le : level G K U ≤ level G K (sourcePlaces G K π) := by
    intro a ha
    refine ⟨fun i hi => ?_,fun i hi => ha.2 i (fun hu => hi (sub hu))⟩
    by_cases hu : i ∈ U
    · exact ha.1 i hu
    · rw [ha.2 i hu];exact (K i).one_mem
  have fy := fun a ha => (fix a (le ha)).2
  obtain ⟨g,_,hu,inv⟩ := D.leviVector U pk hK y hy fy
  refine ⟨x,D.ev y g,hx,hu,fun a ha => (fix a (le ha)).1,inv,?_⟩
  intro v a n b hb
  obtain ⟨p,hp,part⟩ := parabolicReps pk v b
  refine ⟨p,hp,part,fun c hc => quotientEigen ker _ c ?_⟩
  exact D.eigen pk fy (repsGood (v := v) hb) p hp part c hc hK
end LiuSynthesis
#print axioms LiuSynthesis.Inducing.source
