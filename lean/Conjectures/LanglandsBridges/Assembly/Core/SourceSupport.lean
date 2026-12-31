import Conjectures.LanglandsBridges.Assembly.Synthesis
import Conjectures.LanglandsBridges.Assembly.Core.SourceSelect

namespace LiuSynthesis
variable {G E X : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
  {ρ : Representation ℂ G E} {π : Representation ℂ G X}

theorem Occurs.kernelPair (h : Occurs ρ π) (x : X) :
    ∃ f : E, ∀ a : MonoidAlgebra ℂ G, ρ.asAlgebraHom a f = 0 → π.asAlgebraHom a x = 0 := by
  obtain ⟨B,hB,q,sur,eq⟩ := h.1
  obtain ⟨f,rfl⟩ := sur x
  have lift (a : MonoidAlgebra ℂ G) :
      ∃ y : B, y.val = ρ.asAlgebraHom a f.val ∧ q y = π.asAlgebraHom a (q f) := by
    apply a.induction_on
    · intro g
      rw [Representation.asAlgebraHom_of,Representation.asAlgebraHom_of]
      exact ⟨⟨_,hB g f.val f.property⟩,rfl,eq g f _ rfl⟩
    · rintro a b ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
      exact ⟨u+v,by simp [hu,hv],by simp [eu,ev]⟩
    · rintro c a ⟨u,hu,eu⟩
      exact ⟨c • u,by simp [hu],by simp [eu]⟩
  refine ⟨f.val,fun a ha => ?_⟩
  obtain ⟨y,hy,e⟩ := lift a
  rw [← e,show y = 0 from Subtype.ext (hy.trans ha),map_zero]

omit [TopologicalSpace G] in
theorem CyclicSimple.generate (h : CyclicSimple π) (x : X) (hx : x ≠ 0) (z : X) :
    ∃ a : MonoidAlgebra ℂ G, π.asAlgebraHom a x = z := by
  have hz : z ∈ Submodule.span ℂ (Set.range (fun g => π g x)) := by rw [h x hx]; trivial
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g,rfl⟩ := hy
    exact ⟨MonoidAlgebra.of ℂ G g,by rw [Representation.asAlgebraHom_of]⟩
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨a+b,by simp⟩
  | smul c _ _ ha =>
    obtain ⟨a,rfl⟩ := ha
    exact ⟨c • a,by simp⟩

theorem Occurs.selectSupport (h : Occurs ρ π) (simple : CyclicSimple π)
    {x : X} (hx : x ≠ 0) {n : ℕ} {I : Fin n → Type} {Y : ∀ p, I p → Type}
    [∀ p i, AddCommGroup (Y p i)] [∀ p i, Module ℂ (Y p i)]
    (ct : ∀ p i, ℕ → E →ₗ[ℂ] Y p i) (τ : ∀ p i, Representation ℂ G (Y p i)) :
    let low := fun p (f : E) => ∀ a, a < p → ∀ i m, ct a i m f = 0
    let top := fun p d (f : E) => ∀ i m, d < m → ct p i m f = 0
    (∀ f, (∀ p i m, ct p i m f = 0) → f = 0) →
    (∀ p f, low p f → ∃ d : ℕ, ∃ S : Finset (I p), top p d f ∧
      ∀ i m, i ∉ S → ct p i m f = 0) →
    (∀ p f d, low p f → top p d f → ∀ g : G,
      low p (ρ g f) ∧ top p d (ρ g f) ∧ ∀ i, ct p i d (ρ g f) = τ p i g (ct p i d f)) →
    ∃ p i, Occurs (τ p i) π := by
  intro low top detect finite act
  obtain ⟨f,hf⟩ := h.kernelPair x
  have action (p) (u : E) (d) (hl : low p u) (ht : top p d u) (a : MonoidAlgebra ℂ G) :
      low p (ρ.asAlgebraHom a u) ∧ top p d (ρ.asAlgebraHom a u) ∧
        ∀ i, ct p i d (ρ.asAlgebraHom a u) = (τ p i).asAlgebraHom a (ct p i d u) := by
    apply a.induction_on
    · intro g
      simp only [Representation.asAlgebraHom_of]
      exact act p u d hl ht g
    · rintro a b ⟨la,ta,ea⟩ ⟨lb,tb,eb⟩
      exact ⟨fun j hj i m => by simp [la j hj i m,lb j hj i m],
        fun i m hm => by simp [ta i m hm,tb i m hm],fun i => by simp [ea,eb]⟩
    · rintro c a ⟨la,ta,ea⟩
      exact ⟨fun j hj i m => by simp [la j hj i m],
        fun i m hm => by simp [ta i m hm],fun i => by simp [ea]⟩
  obtain ⟨p,i,y,z,hz,hker⟩ := SingleSupport.select ρ.asAlgebraHom π.asAlgebraHom ct
    (fun p i => (τ p i).asAlgebraHom) detect finite action ⟨f,x,hx,hf⟩
  obtain ⟨B,q,_,sur,inter⟩ := SingleSupport.quotient (τ p i).asAlgebraHom
    π.asAlgebraHom y z hker (simple.generate z hz)
  have sub (g : G) (u : B) : ∃ w : B, w.val = τ p i g u.val ∧ q w = π g (q u) := by
    simpa only [Representation.asAlgebraHom_of] using inter (MonoidAlgebra.of ℂ G g) u
  refine ⟨p,i,⟨B,?_,q,sur,?_⟩,h.2⟩
  · intro g a ha
    obtain ⟨w,e,_⟩ := sub g ⟨a,ha⟩
    exact e ▸ w.property
  · intro g u w hw
    obtain ⟨v,e,ev⟩ := sub g u
    rwa [show w = v from Subtype.ext (hw.trans e.symm)]
end LiuSynthesis
#print axioms LiuSynthesis.Occurs.selectSupport
