import Conjectures.LanglandsBridges.V4HeckeSymbolPointwiseSolvability.Basic
import Conjectures.LanglandsBridges.V4HeckeSymbolPointwiseSolvability.Average
import Conjectures.LanglandsBridges.V4HeckeSymbolPointwiseSolvability.DenseSpan


set_option maxHeartbeats 400000 in
theorem HSS.Density.dense (A : Type) [Group A] (Z V : Submodule ℂ (A → ℂ)) (h : A → ℂ)
    (hh : h ∈ Z) (hV : V ≤ Z) [FiniteDimensional ℂ V]
    (hs : ∀ g∈Z, ∀ a : A, (fun x => g (x*a)) ∈ Z)
    (hir : ∀ g∈Z, g ≠ 0 → Submodule.span ℂ (Set.range fun a : A => fun x : A => g (x*a)) = Z)
    (hne : h ≠ 0) (D : Subgroup A) (hD : ∀ a∈D, (fun x => h (x*a)) = h)
    (U : Submodule ℂ (A → ℂ)) [FiniteDimensional ℂ U]
    (hu : ∀ g∈Z, (∀ a∈D, (fun x => g (x*a)) = g) → g∈U) :
    ∃ (m : ℕ) (b : Fin m → A) (z : A → Fin m → ℂ), ∀ i x : A, ∀ g∈V,
      (∑ j, z i j * g (x*b j)) = g i * h x := by
  classical
  let ρ : A →* Module.End ℂ Z :=
    { toFun := fun a =>
        { toFun := fun g => ⟨fun x => g.val (x*a), hs g.val g.property a⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by ext g x; change g.val (x*1) = g.val x; rw [mul_one]
      map_mul' := by
        intro a b
        ext g x
        change g.val (x*(a*b)) = g.val (x*a*b)
        rw [mul_assoc] }
  let v : Z := ⟨h,hh⟩
  let U' := U.comap Z.subtype
  letI : FiniteDimensional ℂ U' :=
    Module.Finite.of_injective
      ((Z.subtype.comp U'.subtype).codRestrict U (fun x => x.property))
      (fun x y he => Subtype.ext (Subtype.ext (congrArg (fun z : U => z.val) he)))
  have he : ∀ e : Module.End ℂ Z, (∀ a w, ρ a (e w) = e (ρ a w)) → e v ∈ U' := by
    intro e he
    apply hu _ (e v).property
    intro a ha
    exact congrArg Subtype.val ((he a v).trans (congrArg e (Subtype.ext (hD a ha))))
  have hi : ∀ g : Z, g ≠ 0 → ∀ w : Z, w ∈ Submodule.span ℂ (Set.range fun a => ρ a g) := by
    intro g hg w
    suffices w.val ∈ (Submodule.span ℂ (Set.range fun a => ρ a g)).map Z.subtype by
      obtain ⟨u,hu,heu⟩ := this
      exact (show u = w from Subtype.ext heu) ▸ hu
    rw [Submodule.map_span, ← Set.range_comp]
    change w.val ∈ Submodule.span ℂ (Set.range fun a : A => fun x : A => g.val (x*a))
    rw [hir _ g.property (fun e => hg (Subtype.ext e))]
    exact w.property
  let j := Submodule.inclusion hV
  obtain ⟨m,b,hb⟩ := HSS.Density.denseSpan ρ v (fun eq => hne (congrArg Subtype.val eq))
    U' he hi j (Submodule.inclusion_injective hV)
  let ev := fun i => (LinearMap.proj i : (A → ℂ) →ₗ[ℂ] ℂ).comp V.subtype
  choose z hz using fun i => hb (ev i)
  refine ⟨m,b,z,fun i x g hg => ?_⟩
  have eq := congrArg (fun u : Z => u.val x) (hz i ⟨g,hg⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply] at eq
  exact eq

namespace HSS
theorem recover {A Ω : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (D : Subgroup A) (ho : IsOpen (D : Set A)) (hc : IsCompact (D : Set A))
    (r : ℕ → A → Finset A) (pt : ℕ → Ω → A)
    (hr : ∀ g, (∀ a∈r 0 g, a∈D) ∧ ∀ h∈D, ∃! a : ↥(r 0 g), (a.val*g)⁻¹*(h*g)∈D)
    (h : A → ℂ) (hn : h ≠ 0) (hf : ∀ a∈D, T a h = h)
    (hfin : ∀ t, FiniteDimensional ℂ (col (r t) h))
    (hir : ∀ g∈Z h, g ≠ 0 → Z g = Z h) :
    ∃ (m : ℕ → Ω → ℕ) (b : ∀ t i, Fin (m t i) → A)
      (z : ∀ t i, Fin (m t i) → ℂ),
      ∀ t i x g, (∑ j, z t i j * av (r t) h g (x*b t i j)) = av (r t) h g (pt t i) * h x := by
  have hx (t : ℕ) :
      ∃ (m : ℕ) (b : Fin m → A) (z : A → Fin m → ℂ), ∀ i x : A, ∀ g∈col (r t) h,
        (∑ j, z i j * g (x*b j)) = g i * h x := by
    haveI := hfin t
    haveI := hfin 0
    exact HSS.Density.dense A (Z h) (col (r t) h) h (memZ h) (col_le _ _) (stable h) hir hn D hf
      (col (r 0) h) fun g hg hgD => avgSpan D D h (r 0) ho hc
        (fun a ha x => congrFun (hf a ha) x) hr g hg (fun a ha x => congrFun (hgD a ha) x)
  choose m b z hz using hx
  exact ⟨fun t _ => m t,fun t _ => b t,fun t i => z t (pt t i),
    fun t i x g => hz t (pt t i) x _ (Submodule.subset_span ⟨g,rfl⟩)⟩
end HSS