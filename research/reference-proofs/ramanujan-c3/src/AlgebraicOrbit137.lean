import AmbientClosed137
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

structure Kind (m : ℕ) where
  f : SL →* (End ℂ (Fin m → ℂ))ˣ
  N : (End ℂ (Fin m → ℂ))
  exp : ∃ n : ℕ, 2 ≤ n ∧ N ^ n = 0 ∧
    ∀ t, (f (upper t)).val = truncated n N t
  regular : ∀ (v : (Fin m → ℂ)) (l : Dual ℂ (Fin m → ℂ)), ∃ p : Poly, ∀ s,
    l ((f s).val v) = MvPolynomial.eval (entries s) p

variable (k : Kind m) (u : (End ℂ (Fin m → ℂ))ˣ)
def orbitMap : SL →* (End ℂ (Fin m → ℂ))ˣ := (MulAut.conj u).toMonoidHom.comp k.f

theorem orbit_exp : ∃ n : ℕ, 2 ≤ n ∧ (conjMap u k.N) ^ n = 0 ∧
    ∀ t, (orbitMap k u (upper t)).val = truncated n (conjMap u k.N) t := by
  obtain ⟨n,hn,hz,h⟩ := k.exp
  refine ⟨n,hn,by rw [← conjugate_power,hz,map_zero],fun t => ?_⟩
  change conjMap u (k.f (upper t)).val = _
  rw [h,conjugate_truncated]

theorem orbit_regular (v : (Fin m → ℂ)) (l : Dual ℂ (Fin m → ℂ)) : ∃ p : Poly, ∀ s,
    l ((orbitMap k u s).val v) = MvPolynomial.eval (entries s) p :=
  k.regular ((u⁻¹).val v) (l.comp u.val)

theorem orbit_tangent (J : Subgroup (End ℂ (Fin m → ℂ))ˣ) (h : ∀ s, orbitMap k u s ∈ J) :
    Tangent J (conjMap u k.N) := by
  obtain ⟨n,hn,hz,e⟩ := orbit_exp k u
  apply UniCurve.velocity_tangent (fun t => orbitMap k u (upper t)) (fun t => h _)
  · rw [e,truncated_zero_time n hn]
  simp_rw [e]
  exact truncVelocity _ _ hz

#print axioms orbit_tangent
#print axioms orbit_regular
