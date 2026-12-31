import Conjectures.LanglandsBridges.Assembly.Core.Series
open LiuSynthesis LiuAssembly
namespace LiuEisenstein
set_option maxHeartbeats 2300000

/-- v3 Proposition 3.7, single-family specialization. The constant term
expansion and regularization are inputs. No automorphy assertion is made. -/
theorem v3SingleFamily {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ Q K : Subgroup G} {n : ℕ} {D : Chart n} {s : D.Ω → G → ℂ}
    (ho : IsOpen (K : Set G))
    (left : ∀ x, ∀ u ∈ Γ, u ∈ Q → ∀ g, s x (u*g) = s x g)
    (right : ∀ x, ∀ u ∈ K, ∀ g, s x (g*u) = s x g)
    (nz : ∀ x, s x ≠ 0)
    (conv : ∀ x g, Summable (fun y : Cosets Γ Q => s x (y.out.val⁻¹*g)))
    (exp : Expansion D Γ Q s)
    (reg : Regularity D (fun x => series Γ Q (s x))) :
    ∃ (J : Jet D) (f : G → ℂ), f ≠ 0 ∧
      (∀ g, J.lifts (fun x => series Γ Q (s x) g) (f g)) ∧
      f ∈ locallyConstantQuotient Γ ∧ (∀ u ∈ K, ∀ g, f (g*u) = f g) ∧
      ∀ (k : ℕ) (b : Fin k → G) (r : TorusRing n),
        (∀ x g, ∑ i, s x (g*b i) = D.ev x r * s x g) →
        ∀ g, ∑ i, f (g*b i) = atOne n r * f g := by
  obtain ⟨J,f,hf,h⟩ := leading reg (expansion_nonzero exp nz)
  obtain ⟨ha,hm⟩ := atLevel ho h (fun x => series_loc ho (left x) (right x))
    (fun x => series_right Q (s x) (right x))
  exact ⟨J,f,hf,h,ha,hm,fun _ b r hs => Jet.lifts.translations h b r
    (fun x => series_hecke Q (s x) Γ (conv x) b _ (hs x))⟩
#print axioms v3SingleFamily
end LiuEisenstein
