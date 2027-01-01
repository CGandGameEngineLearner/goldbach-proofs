import ConstantDegree
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field
variable {F : Type} [Field F] {v u : Ramanujan.Place F}
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem unit_det {A : End ℂ V} (h : UnitRoots A) : ‖LinearMap.det A‖ = 1 := by
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits A.charpoly)]
  have ones : ∀ z ∈ A.charpoly.roots, ‖z‖ = 1 := by
    intro z hz
    obtain ⟨x,hx,nx⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly A z).mpr
      ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz)).exists_hasEigenvector
    exact h x nx z (End.mem_eigenspace_iff.mp hx)
  generalize A.charpoly.roots = s at *
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.prod_cons,norm_mul,ones z (Multiset.mem_cons_self _ _),one_mul]
    exact ih (fun a ha => ones a (Multiset.mem_cons_of_mem ha))

theorem geometric_norm (δ : absoluteGaloisGroup F →* ℂ)
    (h : Set.Finite (δ '' {g | FixesConstants g}))
    (g : absoluteGaloisGroup F) (hg : FixesConstants g) : ‖δ g‖ = 1 := by
  have hp (a : ℕ) : FixesConstants (g^a) := by
    intro q n _ hn x hx
    induction a with
    | zero => rw [pow_zero];rfl
    | succ a ih =>
      rw [pow_succ]
      change galAct (g^a) (galAct g x) = x
      rw [hg q n hn x hx,ih]
  have hf : (Set.range (fun a : ℕ => δ (g^a))).Finite := by
    apply h.subset
    rintro _ ⟨n,rfl⟩
    exact ⟨_,hp n,rfl⟩
  have : Finite (Set.range (fun a : ℕ => δ (g^a))) := hf
  obtain ⟨a,b,he,hn⟩ := Finite.exists_ne_map_eq_of_infinite
    (Set.rangeFactorization (fun a : ℕ => δ (g^a)))
  have hne := congrArg (fun x => ‖x.val‖) hn
  change ‖δ (g^a)‖ = ‖δ (g^b)‖ at hne
  rw [map_pow,map_pow,norm_pow,norm_pow] at hne
  have hpos : 0 < ‖δ g‖ := norm_pos_iff.mpr ((Group.isUnit g).map δ).ne_zero
  rcases lt_trichotomy ‖δ g‖ 1 with hlt|eq|hgt
  · exact (he ((pow_right_strictAnti₀ hpos hlt).injective hne)).elim
  · exact eq
  · exact (he ((pow_right_strictMono₀ hgt).injective hne)).elim

theorem character_places (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (δ : absoluteGaloisGroup F →* ℂ) (h : Set.Finite (δ '' {g | FixesConstants g}))
    (p : PlaceLift v) (a : PlaceLift u) (hu : ‖δ (a.toGlobal a.frame.frob)‖ = 1) :
    ‖δ (p.toGlobal p.frame.frob)‖ = 1 := by
  have e := geometric_norm δ h _ (degree_difference k p a)
  have hi : ‖δ (a.toGlobal a.frame.frob)⁻¹‖ = 1 := by
    have eq := congrArg norm (show δ (a.toGlobal a.frame.frob)⁻¹ * δ (a.toGlobal a.frame.frob) = 1 by
      rw [← map_mul,inv_mul_cancel,map_one])
    rwa [norm_mul,hu,mul_one,norm_one] at eq
  rw [map_mul,map_pow,map_pow,norm_mul,norm_pow,norm_pow,hi,one_pow,mul_one] at e
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    (positive_degree k u).ne').mp (by simpa using e)
