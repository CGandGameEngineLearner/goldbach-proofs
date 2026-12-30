import LocalPurityAgreement125
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def CompactSpectrum (T : End ℂ V) : Prop :=
  ∃ (S : (End ℂ V)ˣ) (d : ℕ), 0 < d ∧ (T^d).charpoly = S.val.charpoly ∧
    ∀ x : V, ∀ l : V →ₗ[ℂ] ℂ, IsCompact (closure (Set.range fun n : ℤ => l ((S^n).val x)))

theorem compact_spectrum_roots {T : End ℂ V} (h : CompactSpectrum T) : UnitRoots T := by
  obtain ⟨S,d,hd,he,hc⟩ := h
  let ρ : Multiplicative ℤ →* End ℂ V := (Units.coeHom _).comp (zpowersHom _ S)
  have hb : UniformEntries ρ := by
    intro x l
    obtain ⟨C,hC⟩ := ((hc x l).image continuous_norm).bddAbove
    exact ⟨C,fun w => hC ⟨_,subset_closure ⟨w.toAdd,rfl⟩,rfl⟩⟩
  intro x hx z hz
  have hp (n : ℕ) : (T^n) x = z^n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_apply_eq_comp,hz,map_smul,ih,smul_smul,mul_comm,pow_succ]
  have ev : (T^d).HasEigenvalue (z^d) := End.hasEigenvalue_of_hasEigenvector
    (show (T^d).HasEigenvector (z^d) x from ⟨End.mem_eigenspace_iff.mpr (hp d),hx⟩)
  rw [End.hasEigenvalue_iff_isRoot_charpoly,he,← End.hasEigenvalue_iff_isRoot_charpoly] at ev
  obtain ⟨y,hy,ny⟩ := ev.exists_hasEigenvector
  have hg : ρ (Multiplicative.ofAdd 1) = S.val := congrArg Units.val (zpow_one S)
  have u := eigen_norm_eq ρ hb (Multiplicative.ofAdd 1) ny
    (by rw [hg]; exact End.mem_eigenspace_iff.mp hy : ρ _ y = z^d • y)
  rw [norm_pow] at u
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hd.ne').mp (by rw [u,one_pow])

#print axioms compact_spectrum_roots
