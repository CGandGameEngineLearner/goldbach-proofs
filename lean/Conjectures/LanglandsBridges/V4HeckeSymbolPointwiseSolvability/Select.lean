import Conjectures.LanglandsBridges.V4HeckeSymbolPointwiseSolvability.Basic
import Conjectures.LanglandsBridges.V4HeckeSymbolPointwiseSolvability.Average
namespace HSS

variable {A V R : Type} [Group A] [CommRing R] [AddCommGroup V] [Module ℂ V] [Module R V]
  [Algebra ℂ R] [IsScalarTower ℂ R V]
def solutions (δ : A → V) (ev : R →ₐ[ℂ] ℂ) : Submodule ℂ (A → ℂ) :=
  Submodule.ofLinearComb {f | ∃ e : Module.Dual ℂ V, (∀ p : R, ∀ v : V, e (p • v) = ev p * e v) ∧
      f = e ∘ δ} ⟨0,0,fun _ _ => by simp,rfl⟩ (by
    rintro _ ⟨e,he,rfl⟩ _ ⟨k,hk,rfl⟩ a b
    refine ⟨a • e + b • k,fun p v => ?_,rfl⟩
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,he,hk]
    ring)

theorem avg_mem (δ : A → V) (ev : R →ₐ[ℂ] ℂ) (r : A → Finset A)
    (ht : ∀ g, ∃ L : V →ₗ[R] V, ∀ x, L (δ x) = ∑ a∈r g, δ (x*a*g))
    (f : A → ℂ) (hf : f ∈ solutions δ ev) : col r f ≤ solutions δ ev := by
  obtain ⟨e,he,rfl⟩ := hf
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  obtain ⟨L,hL⟩ := ht g
  refine ⟨e.comp (L.restrictScalars ℂ),fun p v => ?_,?_⟩
  · change e (L (p • v)) = ev p * e (L v)
    rw [map_smul,he]
  · funext x
    change (∑ a∈r g, e (δ (x*a*g))) = e (L (δ x))
    rw [hL,map_sum]

theorem nonzero (δ : A → V) (ev : R →ₐ[ℂ] ℂ) (hd : Submodule.span ℂ (Set.range δ) = ⊤)
    (e : Module.Dual ℂ V) (he : e ≠ 0)
    (hs : ∀ p : R, ∀ v : V, e (p • v) = ev p * e v) :
    ∃ f : A → ℂ, f ∈ solutions δ ev ∧ f ≠ 0 := by
  refine ⟨e ∘ δ,⟨e,hs,rfl⟩,?_⟩
  intro h
  apply he
  have hk : Submodule.span ℂ (Set.range δ) ≤ LinearMap.ker e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (congrFun h x)
  rw [hd] at hk
  exact LinearMap.ext fun v => LinearMap.mem_ker.mp (hk trivial)

theorem optimal [TopologicalSpace A] [IsTopologicalGroup A]
    (D : Subgroup A) (ho : IsOpen (D : Set A)) (hc : IsCompact (D : Set A))
    (r : A → Finset A)
    (hr : ∀ g, (∀ a∈r g, a∈D) ∧ ∀ h∈D, ∃! a : ↥(r g), (a.val*g)⁻¹*(h*g)∈D)
    (U : Submodule ℂ (A → ℂ)) (ex : ∃ f, f ∈ U ∧ f ≠ 0)
    (hf : ∀ f∈U, ∀ a∈D, T a f = f)
    (hfin : ∀ f∈U, FiniteDimensional ℂ (col r f)) (ell : Prop)
    (hs : ell → ∀ f∈U, col r f ≤ U)
    (det : ell → ∀ f∈U, f ≠ 0 → ∀ h∈Z f, h ≠ 0 → ∃ y ∈ fixed D h, y ≠ 0) :
    ∃ f ∈ U, (∃ x, f x = 1) ∧ (ell → ∀ h∈Z f, h ≠ 0 → Z h = Z f) := by
  classical
  have norm (w : A → ℂ) (hw : w ∈ U) (hn : w ≠ 0) :
      ∃ f ∈ U, (∃ x, f x = 1) ∧ f ∈ Z w := by
    obtain ⟨x,hx⟩ : ∃ x, w x ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    exact ⟨(w x)⁻¹ • w,U.smul_mem _ hw,⟨x,inv_mul_cancel₀ hx⟩,(Z w).smul_mem _ (memZ w)⟩
  have h0 : ∃ f : A → ℂ, f ∈ U ∧ ∃ x, f x = 1 := by
    obtain ⟨w,hw,hn⟩ := ex
    obtain ⟨f,hf,hx,_⟩ := norm w hw hn
    exact ⟨f,hf,hx⟩
  obtain ⟨f,⟨hfu,hx⟩,hmin⟩ := exists_minimalFor_of_wellFoundedLT _
    (fun f => Module.finrank ℂ (fixed D f)) h0
  refine ⟨f,hfu,hx,?_⟩
  intro hell h hh hn
  have hfn : f ≠ 0 := by
    obtain ⟨x,hx⟩ := hx
    intro eq
    rw [eq] at hx
    exact zero_ne_one hx
  obtain ⟨y,⟨hy,hyD⟩,hyn⟩ := det hell f hfu hfn h hh hn
  have avg : fixed D f ≤ col r f :=
    fun z hz => avgSpan D D f r ho hc (fun a ha x => congrFun (hf f hfu a ha) x) hr z hz.1
      (fun a ha x => congrFun (hz.2 a ha) x)
  obtain ⟨u,hu,hux,huZ⟩ := norm y (hs hell f hfu (avg ⟨Zle hh hy,hyD⟩)) hyn
  have hle : Z u ≤ Z h := Zle (Zle hy huZ)
  have hfl : fixed D u ≤ fixed D f := inf_le_inf (hle.trans (Zle hh)) le_rfl
  haveI := hfin f hfu
  haveI : FiniteDimensional ℂ (fixed D f) := Submodule.finiteDimensional_of_le avg
  have he := Submodule.eq_of_le_of_finrank_le hfl (hmin ⟨hu,hux⟩ (Submodule.finrank_mono hfl))
  have hfm : f ∈ fixed D f := ⟨memZ f,hf f hfu⟩
  rw [← he] at hfm
  exact le_antisymm (Zle hh) (Zle (hle hfm.1))

end HSS