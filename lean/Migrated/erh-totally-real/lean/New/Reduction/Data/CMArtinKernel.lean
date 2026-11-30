import New.Reduction.Data.CMPrincipalSeparation

/-! # The Artin kernel modulo diagonal field units

In a CM field the kernel of Artin on finite idele classes is uniquely
divisible (Milne, Complex Multiplication, Lemma 9.6). Existence of roots
uses compactness of integral ideles and Dirichlet's finite unit quotient.
Uniqueness uses the congruence theorem for CM units. -/

noncomputable section
open NumberField Set QuotientGroup
open scoped Classical

namespace New
variable (E : Type) [Field E] [NumberField E]

private theorem exists_pow_in_principal_closure {a : (𝔸f E)ˣ}
    (ha : a ∈ principalIdele.range.topologicalClosure) (n : ℕ) [NeZero n] :
    ∃ b ∈ principalIdele.range.topologicalClosure, a / b^n ∈ principalIdele.range := by
  let P := (principalIdele (K := E)).range
  let U := idelesUnitOff (K := E) ∅
  let S : Set (FinPlace E) := ∅
  let f := (principalIdele (K := E)).comp (S.unit E).subtype
  let A := f.range.topologicalClosure
  have hU : U.IsOpen := isOpen_idelesUnitOff S
  have hfU : f.range ≤ U := by
    rintro _ ⟨x,rfl⟩
    exact principalIdele_mem_idelesUnitOff.mpr x.prop
  have hfP : f.range ≤ P := by rintro _ ⟨x,rfl⟩; exact ⟨x.val,rfl⟩
  have hA : IsCompact (A : Set (𝔸f E)ˣ) :=
    isCompact_idelesUnitOff_empty.of_isClosed_subset f.range.isClosed_topologicalClosure
      (f.range.topologicalClosure_minimal hfU (U.isClosed_of_isOpen hU))
  let B := A.map (powMonoidHom n)
  have hB : IsClosed (B : Set (𝔸f E)ˣ) := (hA.image (continuous_id.pow n)).isClosed
  let N : Subgroup (S.unit E) := (powMonoidHom n).range
  obtain ⟨hfg : Module.Finite ℤ (Additive (S.unit E)),_⟩ := SUnit.dirichlet_unit_theorem (K := E) finite_empty
  have hindex : N.index ≠ 0 :=
    (index_range_pow_eq (Y := S.unit E) (n := n) (mod_cast cokerKerIndex_eq_pow_finrank)).1
  have : N.FiniteIndex := N.finiteIndex_iff.mpr hindex
  let W (c : S.unit E ⧸ N) := {b : (𝔸f E)ˣ | b / f c.out ∈ B}
  have hc : IsClosed (⋃ c, W c) := isClosed_iUnion_of_finite fun c ↦
    hB.preimage (show Continuous (fun b : (𝔸f E)ˣ ↦ b / f c.out) by fun_prop)
  have hcover : (A : Set (𝔸f E)ˣ) ⊆ ⋃ c, W c := by
    apply closure_minimal _ hc
    rintro _ ⟨x,rfl⟩
    obtain ⟨⟨_,y,rfl⟩,he⟩ := mk_out_eq_mul N x
    refine mem_iUnion.mpr ⟨mk x,?_⟩
    change f x / f ((mk x : S.unit E ⧸ N).out) ∈ B
    have he' : (mk x : S.unit E ⧸ N).out = x * y^n := he
    rw [he',map_mul,map_pow]
    refine ⟨f (y⁻¹),f.range.le_topologicalClosure ⟨_,rfl⟩,?_⟩
    simp [map_inv]
  obtain ⟨_,⟨x,rfl⟩,v,hv,hx⟩ := Subgroup.mem_sup_of_normal_right.mp
    ((mem_closure_iff_forall_ray E P a).mp ha 1 one_ne_zero)
  have hv' : v ∈ P.topologicalClosure := by
    have he : v = a / principalIdele x := by rw [← hx]; simp
    rw [he]
    exact P.topologicalClosure.div_mem ha (P.le_topologicalClosure ⟨x,rfl⟩)
  have hvU : v ∈ U := mem_idelesUnitOff.mpr fun w _ ↦ (hv w).1
  have hvA : v ∈ A := by
    apply closure_mono _ (hU.inter_closure ⟨hvU,hv'⟩)
    rintro _ ⟨hb,⟨y,rfl⟩⟩
    exact ⟨⟨y,principalIdele_mem_idelesUnitOff.mp hb⟩,rfl⟩
  obtain ⟨c,b,hb,he⟩ := mem_iUnion.mp (hcover hvA)
  refine ⟨b,Subgroup.topologicalClosure_mono hfP hb,x * c.out.val,?_⟩
  change b^n = v / f c.out at he
  rw [← hx,he,map_mul]
  change _ = (principalIdele x * v) / (v / principalIdele c.out.val)
  simp [div_eq_mul_inv,mul_left_comm,mul_comm]

variable [IsCMField E] [Algebra E Ω]

/-- Artin has precisely the closure of the principal ideles as kernel over a
CM field. -/
theorem artin_ker_eq_principal_closure :
    (artinMap Gal(Ω/E)).ker = (principalIdele (K := E)).range.topologicalClosure := by
  let P := (principalIdele (K := E)).range
  refine le_antisymm (artin_ker_le_principal_closure E) (P.topologicalClosure_minimal ?_ ?_)
  · rintro _ ⟨x,rfl⟩
    exact artinMap_principalIdele_eq_one_of_isTotallyPositive (Cohomology.isTotallyPositive_of_isTotallyComplex x.val)
  · exact isClosed_singleton.preimage continuous_artinMap

/-- The kernel of global Artin on finite ideles modulo the field scalars. -/
abbrev CMArtinKernel := (artinMap Gal(Ω/E)).ker ⧸
    (principalIdele (K := E)).range.subgroupOf (artinMap Gal(Ω/E)).ker

/-- Every kernel class has exactly one n-th root for every positive n. -/
theorem bijective_pow_CMArtinKernel (n : ℕ) [NeZero n] :
    Function.Bijective (fun a : CMArtinKernel E ↦ a^n) := by
  let H := (artinMap Gal(Ω/E)).ker
  let D := (principalIdele (K := E)).range.subgroupOf H
  have hH := artin_ker_eq_principal_closure E
  constructor
  · intro a b hab
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective b
    apply QuotientGroup.eq_iff_div_mem.mpr
    have hp : (x/y)^n ∈ D := by
      rw [div_pow]
      exact QuotientGroup.eq_iff_div_mem.mp (by simpa only [QuotientGroup.mk_pow] using hab :
        (QuotientGroup.mk (x^n) : H ⧸ D) = QuotientGroup.mk (y^n))
    exact principal_of_pow_mem_principal E (hH ▸ (H.div_mem x.prop y.prop)) n hp
  · intro a
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective a
    have hy : y.val ∈ principalIdele.range.topologicalClosure := by rw [← hH]; exact y.prop
    obtain ⟨b,hb,hd⟩ := exists_pow_in_principal_closure E hy n
    let z : H := ⟨b,by change b ∈ (artinMap Gal(Ω/E)).ker; rwa [hH]⟩
    refine ⟨QuotientGroup.mk z,Eq.symm ?_⟩
    change (QuotientGroup.mk y : H ⧸ D) = (QuotientGroup.mk z)^n
    rw [← QuotientGroup.mk_pow]
    exact QuotientGroup.eq_iff_div_mem.mpr hd

/-- Complex conjugation acts trivially modulo actual field scalars on the
kernel of Artin, the second assertion of Milne 9.6. -/
theorem div_star_mem_principal_of_artin_one {a : (𝔸f E)ˣ}
    (ha : artinMap Gal(Ω/E) a = 1) : a / star a ∈ principalIdele.range := by
  have hcl : a ∈ principalIdele.range.topologicalClosure := by rw [← artin_ker_eq_principal_closure E]; exact ha
  obtain ⟨x,hx⟩ := exists_real_rep_in_principal_closure E hcl
  have hfix : star (a / principalIdele x) = a / principalIdele x := Units.ext hx
  have he (u : Eˣ) : star (principalIdele u) = principalIdele (star u) := Units.ext (star_algebraMap_finAdele u.val)
  rw [star_div,he] at hfix
  refine ⟨x / star x,?_⟩
  rw [map_div]
  exact (div_eq_div_iff_div_eq_div.mp hfix.symm).symm

/-- Given an Artin lift and an adelic polarization factor agreeing under
Artin, correct the lift by an element of its kernel to realize the factor
modulo the actual field scalars (Milne 10.6, kernel correction). -/
theorem exists_same_artin_polarized (f κ : (𝔸f E)ˣ)
    (h : artinMap Gal(Ω/E) (f * star f) = artinMap Gal(Ω/E) κ) :
    ∃ b : (𝔸f E)ˣ, artinMap Gal(Ω/E) b = artinMap Gal(Ω/E) f ∧
      (b * star b) / κ ∈ principalIdele.range := by
  let a := f * star f / κ
  have hA : a ∈ principalIdele.range.topologicalClosure := by
    rw [← artin_ker_eq_principal_closure E,MonoidHom.mem_ker]
    simp [a,map_div,h]
  obtain ⟨y,hy,hp⟩ := exists_pow_in_principal_closure E hA 2
  have hy1 : artinMap Gal(Ω/E) y = 1 := by rw [← artin_ker_eq_principal_closure E] at hy; exact hy
  refine ⟨f/y,by rw [map_div,hy1,div_one],?_⟩
  have hstar := div_star_mem_principal_of_artin_one E hy1
  convert principalIdele.range.mul_mem hp hstar using 1
  rw [star_div,div_mul_div_comm]
  calc f * star f / (y * star y) / κ = a / (y * star y) := div_right_comm ..
       _ = a / y / y * (y / star y) := by rw [div_mul_div_cancel,div_div a y (star y)]
       _ = a / y^2 * (y / star y) := by rw [pow_two,div_div a y y]

/-- Equality of Artin symbols and of the polarized norms modulo principals
uniquely determines the CM idele modulo one field element. -/
theorem principal_of_same_artin_and_polarization (f b : (𝔸f E)ˣ)
    (h : artinMap Gal(Ω/E) f = artinMap Gal(Ω/E) b)
    (hn : (f * star f) / (b * star b) ∈ principalIdele.range) :
    f / b ∈ principalIdele.range := by
  have hcl : f / b ∈ principalIdele.range.topologicalClosure := by
    rw [← artin_ker_eq_principal_closure E,MonoidHom.mem_ker,map_div,h,div_self']
  obtain ⟨x,hx⟩ := hn
  apply principal_of_forall_ray_of_mul_star E ((mem_closure_iff_forall_ray E _ _).mp hcl) (t := x)
  have he : (f/b) * star (f/b) = principalIdele x := by
    rw [star_div,div_mul_div_comm,hx]
  exact congrArg Units.val he

end New
