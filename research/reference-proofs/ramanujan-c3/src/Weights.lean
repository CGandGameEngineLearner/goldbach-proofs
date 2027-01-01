import Axis
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : ℂˣ →* End ℂ V)
theorem axis_vec_sum (h : ∀ x : V, ∀ l : V →ₗ[ℂ] ℂ, (fun t => l (ρ t x)) ∈ chars) (x : V) :
    ∃ (s : Finset AxisChar) (v : AxisChar → V),
      ∀ t, ρ t x = ∑ a ∈ s, a t • v a := by
  classical
  let b := finBasis ℂ V
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp
    (h x (b.coord i))
  let s := Finset.univ.biUnion fun i => (c i).support
  refine ⟨s,fun a => ∑ i, (c i) a • b i,fun t => ?_⟩
  conv_lhs => rw [← b.sum_repr (ρ t x)]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_congr rfl
  intro i hi
  have he := congrFun (hc i) t
  change b.coord i _ • _ = _
  rw [← he]
  simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_smul,smul_smul]
  rw [← Finset.sum_subset (show (c i).support ⊆ s from Finset.subset_biUnion_of_mem (fun j => (c j).support) hi)
    (f := fun a => (a t * (c i) a) • b i) (by
      intro a _ ha
      simp [Finsupp.notMem_support_iff.mp ha])]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

omit [FiniteDimensional ℂ V] in
theorem shift_vec_eigen (T : End ℂ V) (x : V) (z : ℂ) (t : ℂˣ)
    (ht : ∀ u, T (ρ u x) = z • ρ (t*u) x) {s : Finset AxisChar} {v : AxisChar → V}
    (he : ∀ t, ρ t x = ∑ a ∈ s, a t • v a)
    (a : AxisChar) (ha : a ∈ s) :
    T (v a) = (z * a t) • v a := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  have hi := (linearIndependent_monoidHom ℂˣ ℂ)
  apply linearIndependent_iff'.mp hi s (fun b =>
    l (T (v b) - (z * b t) • v b)) _ a ha
  funext u
  have h := congrArg l (ht u)
  rw [he,he] at h
  simp only [map_sum,map_smul,smul_eq_mul,map_mul,Finset.mul_sum] at h
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    map_sub,map_smul,sub_mul,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  refine Eq.trans (Finset.sum_congr rfl ?_) (h.trans (Finset.sum_congr rfl ?_))
  · intro i _;ring
  · intro i _;ring
