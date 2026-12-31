import Conjectures.LanglandsBridges.Assembly.Core.RegularJet
import Conjectures.LanglandsBridges.Assembly.Core.Radical

open LiuSynthesis LiuAssembly
namespace LiuEisenstein
noncomputable section
variable {n : ℕ} {D : Chart n} {J : Jet D}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ M : Subgroup G} {E : D.Ω → G → ℂ} {f : G → ℂ}

theorem Jet.lifts.congr {u v : D.Ω → ℂ} {a : ℂ}
    (h : J.lifts u a) (e : ∀ x, u x = v x) : J.lifts v a := (funext e) ▸ h

theorem Jet.lifts.period (d : RadicalData Γ) (ho : IsOpen (M : Set G))
    (h : ∀ g, J.lifts (fun x => E x g) (f g))
    (hE : ∀ x, E x ∈ locallyConstantQuotient Γ)
    (he : ∀ x, ∀ u ∈ M, ∀ g, E x (g*u) = E x g)
    (hf : f ∈ locallyConstantQuotient Γ) (hm : ∀ u ∈ M, ∀ g, f (g*u) = f g) (g : G) :
    J.lifts (fun x => d.period.term (E x) g) (d.period.term f g) := by
  let := d.indexType M g ho
  rw [← d.average_eq M ho f hf hm]
  simp only [← d.average_eq M ho _ (hE _) (he _)]
  unfold RadicalData.average
  simp only [div_eq_inv_mul]
  apply Jet.lifts.scale
  exact Jet.lifts.sum _ _ _ (fun i => h _)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem Jet.lifts.translations (h : ∀ g, J.lifts (fun x => E x g) (f g))
    {k : ℕ} (b : Fin k → G) (r : TorusRing n)
    (he : ∀ x g, ∑ i, E x (g * b i) = D.ev x r * E x g) (g : G) :
    ∑ i, f (g * b i) = atOne n r * f g := by
  have hs := Jet.lifts.sum Finset.univ _ _ (fun i => h (g * b i))
  exact hs.unique (((h g).mul r).congr (fun x => (he x g).symm))

theorem atLevel (ho : IsOpen (M : Set G))
    (h : ∀ g, J.lifts (fun x => E x g) (f g))
    (hE : ∀ x, E x ∈ locallyConstantQuotient Γ)
    (he : ∀ x, ∀ u ∈ M, ∀ g, E x (g*u) = E x g) :
    f ∈ locallyConstantQuotient Γ ∧ ∀ u ∈ M, ∀ g, f (g*u) = f g := by
  have hm (u : G) (hu : u ∈ M) (g : G) : f (g*u) = f g :=
    ((h _).congr (fun x => he x u hu g)).unique (h g)
  refine ⟨⟨fun γ hγ g => ((h _).congr (fun x => (hE x).1 γ hγ g)).unique (h g),?_⟩,hm⟩
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro a
  refine ⟨(fun b => a⁻¹ * b) ⁻¹' (M : Set G),
    ho.preimage (continuous_const.mul continuous_id),show a⁻¹ * a ∈ M by simp,?_⟩
  intro b hb
  simpa only [mul_inv_cancel_left] using hm _ hb a

end
end LiuEisenstein
#print axioms LiuEisenstein.Jet.lifts.period
#print axioms LiuEisenstein.Jet.lifts.translations
#print axioms LiuEisenstein.atLevel
