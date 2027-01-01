import DetTwist125
namespace ResearchSupport.Defs.Ramanujan.C3
open Field DegreeRoot
noncomputable section
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
    (δ : absoluteGaloisGroup F →* ℂ)

open IsLocalRing
theorem inertia_fixes_constants {v : Ramanujan.Place F} (p : PlaceLift v)
    (a : p.frame.degree.ker) : FixesConstants (p.toGlobal a.val) := by
  obtain ⟨g,hg⟩ := (Set.ext_iff.mp p.inertiaRange a.val).mpr a.property
  rw [← hg]
  intro q n _ hn x hx
  let z : p.A := ⟨x,periodic_mem p.A x _ hn hx⟩
  let y := g.val • z
  have e : residue p.A y = residue p.A z := by
    have h : residueAction F p.A g.val = 1 := g.property
    exact DFunLike.congr_fun h (residue p.A z)
  apply sub_eq_zero.mp
  apply periodic_zero p.A (y-z) (q^n) hn
  · change (galAct g.val.val x - x)^(q^n) = _
    rw [sub_pow_expChar_pow,← map_pow,hx]
    rfl
  · rw [map_sub,e,sub_self]

theorem compact_norm_unit {A K : Type} [Group A] [TopologicalSpace A] [CompactSpace A]
    [NormedField K] (f : A →* K) (hc : Continuous f) (a : A) : ‖f a‖ = 1 := by
  obtain ⟨M,hM⟩ := (isCompact_range hc.norm).bddAbove
  have h (g : A) : ‖f g‖ ≤ 1 := by
    by_contra! hg
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M hg
    exact hn.not_ge (by rw [← norm_pow,← map_pow];exact hM ⟨_,rfl⟩)
  apply le_antisymm (h a)
  have e : f a⁻¹ * f a = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  have he := congrArg norm e
  rw [norm_mul,norm_one] at he
  exact he ▸ mul_le_of_le_one_left (norm_nonneg _) (h a⁻¹)

#print axioms inertia_fixes_constants
#print axioms compact_norm_unit
