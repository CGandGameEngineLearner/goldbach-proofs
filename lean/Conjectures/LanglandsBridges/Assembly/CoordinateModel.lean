import Conjectures.LanglandsBridges.Assembly.IntegralPresentation
namespace V1Assembly
open MvPolynomial
noncomputable section
variable {k B I : Type} [Field k] [CommRing B] [Algebra (PowerSeries k) B]

theorem primeReduction (c : I → B) (sur : Function.Surjective (aeval (R:=PowerSeries k) c))
    (hp : (Ideal.span {algebraMap (PowerSeries k) B PowerSeries.X}).IsPrime) :
    (Ideal.map (MvPolynomial.map PowerSeries.constantCoeff) (RingHom.ker (aeval (R:=PowerSeries k) c))).IsPrime := by
  let h := aeval (R:=PowerSeries k) c
  let t : MvPolynomial I (PowerSeries k) →+* MvPolynomial I k := MvPolynomial.map PowerSeries.constantCoeff
  have st : Function.Surjective t := MvPolynomial.map_surjective _ (fun x =>
    ⟨PowerSeries.C x,by simp⟩)
  have he : Ideal.map h (RingHom.ker t) = Ideal.span {algebraMap (PowerSeries k) B PowerSeries.X} := by
    have hx : RingHom.ker (PowerSeries.constantCoeff (R:=k)) =
        Ideal.span {PowerSeries.X} := by
      ext x
      rw [RingHom.mem_ker,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
    unfold t
    rw [ker_map,hx,Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton]
    simp [h]
  have sp : (RingHom.ker t ⊔ RingHom.ker h).IsPrime := by
    have hd : (Ideal.map h (RingHom.ker t)).IsPrime := he.symm ▸ hp
    have hh := Ideal.comap_isPrime h (Ideal.map h (RingHom.ker t))
    rw [Ideal.comap_map_of_surjective h sur] at hh
    exact hh
  have hs := Ideal.map_isPrime_of_surjective st (I := RingHom.ker t ⊔ RingHom.ker h) le_sup_left
  rw [Ideal.map_sup,(Ideal.map_eq_bot_iff_le_ker t).mpr le_rfl,bot_sup_eq] at hs
  exact hs

theorem equationsFromGenerators (c : I → B) (sur : Function.Surjective (aeval (R:=PowerSeries k) c))
    (v : I → PowerSeries k) :
    (∀ f ∈ RingHom.ker (aeval (R:=PowerSeries k) c), eval v f = 0) ↔
      ∃ x : B →ₐ[PowerSeries k] PowerSeries k, ∀ i, x (c i) = v i := by
  let h := aeval (R:=PowerSeries k) c
  constructor
  · intro hv
    let e := Ideal.quotientKerAlgEquivOfSurjective (f:=h) sur
    let l := Ideal.Quotient.liftₐ (RingHom.ker h) (aeval (R:=PowerSeries k) v) hv
    refine ⟨l.comp e.symm.toAlgHom,fun i => ?_⟩
    have he : e.symm (c i) = Ideal.Quotient.mk (RingHom.ker h) (X i) := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      exact (aeval_X _ _).symm
    change l (e.symm (c i)) = _
    rw [he]
    exact aeval_X _ _
  · rintro ⟨x,hx⟩ f hf
    have eq : x.comp h = aeval v := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [h,hx]
    change aeval (R:=PowerSeries k) v f = _
    rw [← eq,AlgHom.comp_apply,show h f = 0 from hf,map_zero]

variable (k : Type) [Field k] {K : Type} [Group K] (s : K →* K) (q : ℕ)
def CoordinateData : Prop :=
  let O := PowerSeries k
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : Algebra.FormallySmooth O B)
    (m : ℕ) (c : Fin m × Fin m → B) (pt : K ≃ (B →ₐ[O] O)) (σ : k →+* k),
    Algebra.adjoin O (Set.range c) = ⊤ ∧
    (Ideal.span {algebraMap O B PowerSeries.X}).IsPrime ∧
    (∀ i j, pt 1 (c (i,j)) = if i = j then 1 else 0) ∧
    (∀ x y i j, pt (x*y) (c (i,j)) = ∑ a, pt x (c (i,a)) * pt y (c (a,j))) ∧
    (∀ x i, pt (s x) (c i) = PowerSeries.map σ (pt x (c i))) ∧
    ∀ a, σ a = a^q

theorem presentCoordinates (data : CoordinateData k s q) : IntegralPresentation k s q := by
  obtain ⟨B,_,_,_,m,c,pt,σ,gen,prime,unit,mul,fr,pow⟩ := data
  let O := PowerSeries k
  let h := aeval (R:=O) c
  have sur : Function.Surjective h := by
    rw [← aeval_range] at gen
    intro x
    change x ∈ (aeval (R:=O) c).range
    rw [gen]
    trivial
  let b : K →* Matrix (Fin m) (Fin m) O :=
    { toFun := fun x => Matrix.of fun i j => pt x (c (i,j))
      map_one' := by apply Matrix.ext; intro i j; rw [Matrix.one_apply]; exact unit i j
      map_mul' := by intro x y; apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; exact mul x y i j }
  let P := (RingHom.ker h : Set (MvPolynomial (Fin m × Fin m) O))
  have hs : Ideal.span P = RingHom.ker h := Ideal.span_eq _
  refine ⟨m,σ,P,b,?_,?_,?_,?_,fun x i j => fr x (i,j),pow⟩
  · unfold eqRing
    rw [hs]
    exact Algebra.FormallySmooth.of_equiv (Ideal.quotientKerAlgEquivOfSurjective sur).symm
  · unfold fibreIdeal
    rw [← Ideal.map_span,hs]
    exact primeReduction c sur prime
  · intro x y eq
    apply pt.injective
    have he : (pt x).comp h = (pt y).comp h := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply,h,aeval_X]
      exact congrArg (fun M => M i.1 i.2) eq
    apply AlgHom.ext
    intro t
    obtain ⟨f,rfl⟩ := sur t
    exact DFunLike.congr_fun he f
  · intro A
    refine (equationsFromGenerators c sur (fun a => A a.1 a.2)).trans ?_
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,rfl⟩ := pt.surjective x
      exact ⟨y,by apply Matrix.ext; intro i j; exact hx (i,j)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨pt y,fun _ => rfl⟩
#print axioms presentCoordinates
end
end V1Assembly
