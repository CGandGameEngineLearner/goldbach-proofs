import Part08

section SourceMirrorCurve
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

variable (T₀ : TorusChart r (neutral B))

open scoped ComplexConjugate
variable {t : ℂ → SplitPoints r ℂ}

variable (ht : ∀ i, DifferentiableAt ℂ (fun z => (t z i : ℂ)) 0)

include ht in
theorem mirror_deriv (a : Weight r) :
    HasDerivAt (fun z => weightCharacter ℂ a (mirror t z))
      (conj (deriv (fun z => weightCharacter ℂ a (t z)) 0)) 0 := by
  simp only [mirror_weight]
  simpa only [Function.comp_def,map_zero] using (weight_diff ht a).hasDerivAt.conj_conj

include ht in
theorem mirror_entry (i j : Fin m) :
    DifferentiableAt ℂ (fun z => (T₀.t (mirror t z)).val i j) 0 := by
  obtain ⟨s,c,e⟩ := T₀.regular i j
  simp_rw [e]
  apply DifferentiableAt.fun_sum
  exact fun a _ => (mirror_deriv ht a).differentiableAt.const_mul _

omit [FiniteDimensional ℂ V] in
include ht in
theorem mirror_curve (h0 : t 0 = 1) (hi : ∀ z, (t z)⁻¹ = t (-z)) :
    ∃ Y ∈ lieSpace (neutral B), ∀ (d : Square m →ₗ[ℂ] Module.End ℂ V), SingleDiff ρ d →
      Velocity (fun z => ρ (torusInside T₀ (mirror t z))) (d Y) := by
  let u := fun z => T₀.t (mirror t z)
  have hu (z) : u z ∈ neutral B := T₀.inside ⟨_,rfl⟩
  have hzero : u 0 = 1 := by
    have e : mirror t 0 = 1 := by funext i;simp [mirror,h0]
    rw [show u 0 = T₀.t (mirror t 0) from rfl,e,map_one]
  have hinv (z) : (u z)⁻¹ = u (-z) := by
    unfold u
    rw [← map_inv]
    apply congrArg
    funext i
    simp only [Pi.inv_apply,mirror,map_neg,← hi, map_inv]
  let Z : Square m := Matrix.of fun i j => deriv (fun z => (u z).val i j) 0
  have he : HasDerivAt (fun z => (u z).val) Z 0 := by
    change HasDerivAt (fun z i j => (u z).val i j)
      (fun i j => deriv (fun z => (u z).val i j) 0) 0
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      (mirror_entry T₀ ht i j).hasDerivAt
  exact ⟨Z,curve_lie _ u hu hzero hinv Z he,fun d hd => hd u hu hzero hinv _ he⟩


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMirrorCurve


section SourceMirrorTrace
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

variable (T₀ : TorusChart r (neutral B))

open scoped ComplexConjugate
variable {t : ℂ → SplitPoints r ℂ}

variable (ht : ∀ i, DifferentiableAt ℂ (fun z => (t z i : ℂ)) 0)

omit [FiniteDimensional ℂ V] in
theorem eigen_deriv {x : V} {f : ℂ → Module.End ℂ V} {z : Module.End ℂ V} {a : ℂ → ℂ}
    {c : ℂ} (hv : Velocity f z) (h : ∀ w, f w x = a w • x)
    (ha : HasDerivAt a c 0) : z x = c • x := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  have he := hv (endRead (x,l))
  change HasDerivAt (fun w => l (f w x)) (l (z x)) 0 at he
  simp_rw [h,map_smul,smul_eq_mul] at he
  rw [map_sub,map_smul,smul_eq_mul,he.unique (ha.mul_const (l x)),sub_self]

omit [FiniteDimensional ℂ V] in
theorem mirror_trace {ι : Type} [Fintype ι] (b : Basis ι ℂ V) (c : ι → ℂ)
    (P Q : Module.End ℂ V) (hp : ∀ i, P (b i) = c i • b i)
    (hq : ∀ i, Q (b i) = conj (c i) • b i)
    (h : LinearMap.trace ℂ V (P*Q) = 0) : P = 0 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace] at h
  have he (i : ι) : (LinearMap.toMatrix b b (P*Q)).diag i = (Complex.normSq (c i) : ℂ) := by
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply,mul_apply_eq_comp,hq,map_smul,hp,
      map_smul,map_smul,Basis.repr_self,Finsupp.smul_apply,Finsupp.smul_apply,
      Finsupp.single_eq_same,smul_eq_mul,smul_eq_mul,mul_one,mul_comm,Complex.mul_conj]
  simp_rw [he] at h
  have hz : ∑ i, Complex.normSq (c i) = 0 := by exact_mod_cast h
  have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (c i))).mp hz
  apply b.ext
  intro i
  rw [hp,Complex.normSq_eq_zero.mp (hs i (Finset.mem_univ _)),zero_smul,LinearMap.zero_apply]

theorem SingleDiff.fixed_null (h : RationalSingle ρ) (hd : SingleDiff ρ d)
    (hx : X ∈ traceNull d B) (hf : ∀ s, actMatrix (T₀.t s) X = X) : d X = 0 := by
  obtain ⟨t,ht,h0,hi⟩ := torus_lift T₀ hx.1 hf
  have hdiff := torus_param_diff T₀ ht
  obtain ⟨Z,hZ,hz⟩ := mirror_curve (ρ := ρ) T₀ hdiff h0 hi
  obtain ⟨ι,fin,b,a,he⟩ := torus_eigenbasis T₀ h
  let := Fintype.ofFinite ι
  let c := fun i => deriv (fun z => weightCharacter ℂ (a i) (t z)) 0
  apply mirror_trace b c _ (d Z) _ _ (hx.2 Z hZ)
  · intro i
    apply eigen_deriv (hd.exp hx.1) _ (weight_diff hdiff (a i)).hasDerivAt
    intro z
    have e : expInside hx.1 z = torusInside T₀ (t z) :=
      congrArg (fromNeutral B) (Subtype.ext (ht z).symm)
    rw [e,he]
  · intro i
    exact eigen_deriv (hz d hd) (fun z => he i (mirror t z)) (mirror_deriv hdiff (a i))


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMirrorTrace


section SourceReductiveSplitting
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Integration Module
open scoped Matrix.Norms.Operator
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {m n r : ℕ} {B : MatrixFrame F m} {T : TorusChart r (neutral B)}
  {G : QuasiSplitModel F n} {D : BasedDual G B r}
  {ρ : inside B.G B.J →* Module.End ℂ V}

variable {d : Square m →ₗ[ℂ] Module.End ℂ V} {X Y : Square m}

variable {K L : Submodule ℂ (Square m)}

variable (T₀ : TorusChart r (neutral B))

open scoped ComplexConjugate
variable {t : ℂ → SplitPoints r ℂ}

variable (ht : ∀ i, DifferentiableAt ℂ (fun z => (t z i : ℂ)) 0)

include T₀ in
theorem SingleDiff.trace_faithful (h : RationalSingle ρ) (hd : SingleDiff ρ d)
    (hr : GeomReductive (neutral B)) (hx : X ∈ traceNull d B) : d X = 0 := by
  have e := hd.radical_stable.into hd.kernel_stable hr (fun _ hz => hz.1)
    (T := T₀) (fun Z hz hf => ⟨hz.1,LinearMap.mem_ker.mpr (hd.fixed_null T₀ h hz hf)⟩)
  exact LinearMap.mem_ker.mp (e hx).2

theorem based_single_trace (D : BasedDual G B r) : SingleTraceLaw B.G B.J := by
  intro U _ _ _ σ h
  obtain ⟨δ,hδ⟩ := single_derivative h
  by_cases e : (lieSpace (neutral B)).map δ = ⊥
  · exact Or.inl (hδ.trivial h D.red e)
  right
  refine ⟨_,e,hδ.image_stable,?_,?_⟩
  · rintro _ ⟨Z,hZ,rfl⟩ hz
    exact hδ.trace_faithful D.target h D.red ⟨hZ,fun Y hY => hz _ ⟨Y,hY,rfl⟩⟩
  · rintro _ ⟨Z,hZ,rfl⟩
    exact hδ.in_span hZ

theorem based_split (D : BasedDual G B r) (k : ℕ) : SplitFiniteTranslations B.G B.J k :=
  (based_single_trace D).pair.split k


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReductiveSplitting


section SourceNeutralDomain
namespace ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
noncomputable section
open Reynolds MvPolynomial
variable {F : Type} [Field F] {m : ℕ} (B : MatrixFrame F m)

theorem neutral_domain (hi : ZIrreducible (neutral B)) : IsDomain (regularTuples B.J 1) := by
  have : NoZeroDivisors (regularTuples B.J 1) := by
    constructor
    intro f g he
    by_contra! hn
    obtain ⟨p,hp,ep⟩ := neutral_nonzero B f hn.1
    obtain ⟨q,hq,eq⟩ := neutral_nonzero B g hn.2
    obtain ⟨a,ha,h₁,h₂⟩ := hi p q hp hq
    rw [ep a ha] at h₁
    rw [eq a ha] at h₂
    exact mul_ne_zero h₁ h₂
      (congrArg (fun z : regularTuples B.J 1 => z.val (fun _ => ⟨asGL m a,ha⟩)) he)
  exact NoZeroDivisors.to_isDomain _


end
end ResearchSupport.Defs.Ramanujan.C3.WeilRigidity
end SourceNeutralDomain
