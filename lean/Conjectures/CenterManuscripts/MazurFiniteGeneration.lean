import Mathlib

theorem Conjectures.CenterManuscripts.MazurFiniteGeneration : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], let G := E.toAffine.Point; let T := {P : G | ∃ n : ℕ, 0 < n ∧ n • P = 0}; Module.Finite ℤ G → T.Finite) := by
  classical
  intro E _ G T hfg
  have hfg' : AddGroup.FG G := by
    obtain ⟨s, hs⟩ := hfg.fg_top
    refine AddGroup.fg_iff.mpr ⟨(s : Set G), ?_, s.finite_toSet⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span ℤ (s : Set G) := by rw [hs]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy; exact AddSubgroup.subset_closure hy
    · exact AddSubgroup.zero_mem _
    · intro y z _ _ hy hz; exact AddSubgroup.add_mem _ hy hz
    · intro a y _ hy; exact AddSubgroup.zsmul_mem _ hy a
  have : AddGroup.FG G := hfg'
  obtain ⟨r, ι, hι, p, hp, k, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let : Fintype ι := hι
  have : ∀ i : ι, NeZero (p i ^ k i) := fun i => ⟨(pow_pos (hp i).pos (k i)).ne'⟩
  have hfin_ds : Finite (DirectSum ι (fun i => ZMod (p i ^ k i))) :=
    Finite.of_equiv (∀ i : ι, ZMod (p i ^ k i)) (DFinsupp.equivFunOnFintype).symm
  have hfin_prod : Set.Finite (({0} : Set (Fin r →₀ ℤ)) ×ˢ (Set.univ : Set (DirectSum ι (fun i => ZMod (p i ^ k i))))) :=
    (Set.finite_singleton 0).prod Set.finite_univ
  refine (hfin_prod.image e.symm).subset ?_
  rintro P ⟨m, hm_pos, hmP⟩
  refine ⟨e P, ⟨?_, trivial⟩, e.symm_apply_apply P⟩
  simp only [Set.mem_singleton_iff]
  have hm_eq : m • e P = 0 := by rw [← map_nsmul, hmP, map_zero]
  ext i
  have h1 : (m : ℤ) * (e P).1 i = 0 := by
    have := congr_arg (fun f : Fin r →₀ ℤ => f i) (congr_arg Prod.fst hm_eq)
    simpa [nsmul_eq_mul] using this
  exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hm_pos.ne')
