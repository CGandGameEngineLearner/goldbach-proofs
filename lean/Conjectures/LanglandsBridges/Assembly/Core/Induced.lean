import Conjectures.LanglandsBridges.Assembly.Core.Section
import Conjectures.LanglandsBridges.Assembly.Core.Series
import Conjectures.LanglandsBridges.Assembly.Core.Forms
import Conjectures.LanglandsBridges.Assembly.Core.Transfer

open LiuSynthesis LiuAssembly
namespace LiuEisenstein
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ M : Subgroup G} {P : Type} {n : ℕ} {D : Chart n}
    {A : Directions Γ P}

/-- Data on the open convergence region. The common denominator, the
nonvanishing point, and the order of the leading coefficient are outputs.
The specified period recurrences must hold uniformly over this chart. -/
structure Family (A : Directions Γ P) (D : Chart n) (M Q : Subgroup G) where
  inducing : LeviSection D Γ M Q
  converges : ∀ x g, Summable (fun y : Cosets Γ Q => inducing.induce x (y.out.val⁻¹*g))
  expansion : Expansion D Γ Q inducing.induce
  regularity : Regularity D (fun x => series Γ Q (inducing.induce x))
  w : A.Coeff (TorusRing n)
  recurrence : ∀ x, A.recurs (fun p z i => D.ev x (w p z i)) (series Γ Q (inducing.induce x))

namespace Family
variable {Q : Subgroup G} (B : Family A D M Q)

def s := B.inducing.induce

def center : A.Coeff ℂ := fun p z i => atOne n (B.w p z i)

theorem specialize (ho : IsOpen (M : Set G)) :
    ∃ f : A.forms B.center, f ≠ 0 ∧ (∀ u ∈ M, A.action B.center u f = f) ∧
    ∀ (k : ℕ) (b : Fin k → G) (r : TorusRing n),
      (∀ x g, ∑ i, B.s x (g*b i) = D.ev x r * B.s x g) →
      ∑ i, A.action B.center (b i) f = atOne n r • f := by
  let E (x : D.Ω) := series Γ Q (B.s x)
  obtain ⟨J,f,hf,h⟩ := leading B.regularity (expansion_nonzero B.expansion B.inducing.nonzero)
  have hE (x : D.Ω) : E x ∈ locallyConstantQuotient Γ :=
    series_loc ho (B.inducing.invariant_left x) (B.inducing.invariant_right x)
  have he (x : D.Ω) : ∀ u ∈ M, ∀ g, E x (g*u) = E x g :=
    series_right Q (B.s x) (B.inducing.invariant_right x)
  obtain ⟨ha,hm⟩ := atLevel ho h hE he
  have ht (p : P) (g : G) : J.lifts (fun x => (A.D p).period.term (E x) g)
      ((A.D p).period.term f g) := Jet.lifts.period _ ho h hE he ha hm g
  have hr : A.recurs B.center f := by
    intro p z g
    have hw := Jet.lifts.sum Finset.univ _ _ (fun i =>
      (ht p ((A.t p i).val*g)).mul (B.w p z i))
    exact (ht p (z.val*g)).unique (hw.congr (fun x => (B.recurrence x p z g).symm))
  let v : A.forms B.center := ⟨f,ha,⟨M,ho,hm⟩,hr⟩
  refine ⟨v,fun e => hf (congrArg Subtype.val e),fun u hu => Subtype.ext (funext (hm u hu)),?_⟩
  intro k b r hs
  apply Subtype.ext
  funext g
  simp only [Submodule.coe_sum,Finset.sum_apply]
  exact Jet.lifts.translations h b r
    (fun x => series_hecke Q (B.s x) Γ (B.converges x) b _ (hs x)) g

end Family
end
end LiuEisenstein
#print axioms LiuEisenstein.Family.specialize
