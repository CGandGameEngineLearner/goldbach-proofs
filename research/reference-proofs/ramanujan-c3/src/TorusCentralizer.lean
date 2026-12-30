import ConjugateSplit
namespace ResearchSupport.Defs.Ramanujan.C3.TorusSpectrum
open Module
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {n r : ℕ} {H : Subgroup (GLPoints n K)}

theorem central_conjugate (T : TorusChart r H) (x : H)
    (hc : ∀ t, x.val * T.t t = T.t t * x.val) :
    ∃ (g : H) (t : SplitPoints r K), g * x * g⁻¹ = ⟨T.t t,T.inside ⟨t,rfl⟩⟩ := by
  obtain ⟨t,ht⟩ := T.maximal _ x.property hc
  exact ⟨1,t,by rw [one_mul,inv_one,mul_one]; exact Subtype.ext ht.symm⟩

theorem full_positive [TopologicalSpace K] (S : StandardLevi H r)
    (h : S.G.group.geom ≤ S.L.geom) (a b : Weight r)
    (ha : SimpleWeight S.torus S.G.borel.geom a) (_ : CorootOf S.torus a b) :
    Positive S.torus S.L.geom a := by
  obtain ⟨u,h₁,h₂,h₃,h₄,h₅⟩ := ha.1
  exact ⟨u,h₁,h₂,h₃,fun t => h (S.inGroup (S.standard (h₄ t))),h₅⟩

theorem full_of_trivial_torus [TopologicalSpace K] (S : StandardLevi H r)
    (h : ∀ t, S.torus.t t = 1) : S.G.group.geom ≤ S.L.geom := by
  intro x hx
  apply S.contained
  exact S.torus.maximal _ hx (by intro t; rw [h,mul_one,one_mul])
