import Conjectures.LanglandsBridges.Assembly.V3Growth
namespace LiuEisenstein
open LiuAssembly LiuSynthesis

theorem reduceRows {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Finite P] {Γ J : Subgroup G} {d : P → RadicalData Γ} {Z : P → Subgroup G}
    {H : G → ℝ} (red : V3Reduction d Z H)
    (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G))
    {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (F : G → M) (C : P → G → M)
    (eq : ∀ x y, x ∈ DoubleCoset.doubleCoset y Γ J → F x = F y)
    (period : ∀ p g x, (∀ u : (d p).N, u.val * g ∈ DoubleCoset.doubleCoset x Γ J) →
      C p g = F x)
    (fin : ∀ p b, (Submodule.span R (Set.range fun z : ↥(Z p) => C p (z.val*b))).FG)
    [IsNoetherianRing R] : (Submodule.span R (Set.range F)).FG := by
  obtain ⟨B,_,_,_,cover⟩ := red.2.2 J ho hc
  let A := Submodule.span R (Set.range fun b : ↥B => F b.val)
  let T := fun i : P × ↥B => Submodule.span R
    (Set.range fun z : ↥(Z i.1) => C i.1 (z.val * i.2.val))
  have fgA : A.FG := Submodule.fg_span (Set.finite_range _)
  have fgT : (⨆ i, T i).FG := Submodule.fg_iSup T (fun i => fin i.1 i.2.val)
  apply (fgA.sup fgT).of_le
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  rcases cover x with ⟨b,hb,h⟩ | ⟨p,b,hb,l,_,_,h⟩
  · rw [eq x b h]
    exact (le_sup_left : A ≤ A ⊔ ⨆ i, T i) (Submodule.subset_span ⟨⟨b,hb⟩,rfl⟩)
  · rw [← period p _ x h]
    exact ((le_iSup T (p,⟨b,hb⟩)).trans (le_sup_right : (⨆ i, T i) ≤ A ⊔ ⨆ i, T i))
      (Submodule.subset_span ⟨l.prod,rfl⟩)

#print axioms reduceRows
end LiuEisenstein
