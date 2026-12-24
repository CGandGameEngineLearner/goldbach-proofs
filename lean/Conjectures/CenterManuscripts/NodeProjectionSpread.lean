import Mathlib

/-! A generic presentation by one generator specializes away from a single divisor.
We work with arbitrary test algebras, including rings of germs. -/
namespace ProjectionSpread
open MvPolynomial

section Generic

variable {F A : Type} [Field F] [CommRing A] [Algebra F A]

abbrev Plane (F : Type) [CommRing F] := MvPolynomial (Fin 2) F

theorem generic (J : Ideal (Plane F)) (c : F) (P : Polynomial F)
    (h : let t := Ideal.Quotient.mk J (X 0 + C c * X 1)
         Algebra.adjoin F ({t} : Set (Plane F ⧸ J)) = ⊤ ∧
           ∀ g : Polynomial F, Polynomial.aeval t g = 0 ↔ P ∣ g) :
    Set.BijOn (fun u : A × A => u.1 + algebraMap F A c * u.2)
      {u | ∀ f ∈ J, aeval ![u.1,u.2] f = 0}
      {z | Polynomial.aeval z P = 0} := by
  let D := Plane F ⧸ J
  let π := Ideal.Quotient.mkₐ F J
  let t : D := π (X 0 + C c * X 1)
  have surj : Function.Surjective (Polynomial.aeval (R := F) t) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval]
    exact h.1
  let pt := fun α : D →ₐ[F] A => (α (π (X 0)),α (π (X 1)))
  let proj := fun u : A × A => u.1 + algebraMap F A c * u.2
  have app (α : D →ₐ[F] A) : proj (pt α) = α t := by
    dsimp only [proj,pt,t]
    rw [map_add, map_mul, map_add, map_mul]
    have ec : π (C c) = algebraMap F D c := π.commutes _
    rw [ec, α.commutes]
  have make (u : A × A) (hu : ∀ f ∈ J, aeval ![u.1,u.2] f = 0) :
      ∃ α : D →ₐ[F] A, pt α = u := by
    refine ⟨Ideal.Quotient.liftₐ J (aeval ![u.1,u.2]) hu,?_⟩
    change (aeval ![u.1,u.2] (X 0 : Plane F),aeval ![u.1,u.2] (X 1 : Plane F)) = u
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨α,rfl⟩ := make u hu
    change Polynomial.aeval (proj (pt α)) P = 0
    rw [app, Polynomial.aeval_algHom_apply, (show Polynomial.aeval t P = 0 from
      (h.2 P).mpr dvd_rfl), map_zero]
  · intro u hu w hw eq
    obtain ⟨α,rfl⟩ := make u hu
    obtain ⟨β,rfl⟩ := make w hw
    change proj (pt α) = proj (pt β) at eq
    rw [app,app] at eq
    have ab : α = β := by
      ext v
      obtain ⟨g,rfl⟩ := surj v
      rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,eq]
    exact congrArg pt ab
  · intro z hz
    change Polynomial.aeval z P = 0 at hz
    have ker : RingHom.ker (Polynomial.aeval (R := F) t).toRingHom ≤
        RingHom.ker (Polynomial.aeval (R := F) z).toRingHom := by
      intro f hf
      change Polynomial.aeval z f = 0
      obtain ⟨g,rfl⟩ := (h.2 f).mp hf
      rw [map_mul,hz,zero_mul]
    let α := AlgHom.liftOfSurjective _ surj (Polynomial.aeval z) ker
    refine ⟨pt α, ?_, ?_⟩
    · have alg : (aeval ![(pt α).1,(pt α).2] : Plane F →ₐ[F] A) = α.comp π := by
        ext i
        rw [aeval_X]
        fin_cases i <;> rfl
      intro f hf
      rw [alg, AlgHom.comp_apply, show π f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hf,
        map_zero]
    · change proj (pt α) = z
      rw [app]
      have aux := AlgHom.liftOfSurjective_apply _ surj (Polynomial.aeval z) ker Polynomial.X
      rw [Polynomial.aeval_X, Polynomial.aeval_X] at aux
      exact aux

end Generic

open Filter

variable {R : Type} [CommRing R] [IsDomain R]
variable {K : Type} [Field K]
variable {ι : Type}

/-- A uniform exceptional polynomial, independent of the chosen witnesses. -/
def away (ρ : ι → R →+* K) : Filter ι where
  sets := {U | ∃ b : R, b ≠ 0 ∧ ∀ i, ρ i b ≠ 0 → i ∈ U}
  univ_sets := ⟨1,one_ne_zero,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro U V ⟨b,hb,hU⟩ h
    exact ⟨b,hb,fun i hi => h (hU i hi)⟩
  inter_sets := by
    rintro U V ⟨b,hb,hU⟩ ⟨d,hd,hV⟩
    refine ⟨b*d,mul_ne_zero hb hd,fun i h => ?_⟩
    rw [map_mul] at h
    exact ⟨hU i (left_ne_zero_of_mul h),hV i (right_ne_zero_of_mul h)⟩

noncomputable def coord (ρ : ι → R →+* K) : R →+* Germ (away ρ) K :=
  (Germ.coeRingHom (away ρ)).comp (RingHom.pi ρ)

theorem units (ρ : ι → R →+* K) (y : nonZeroDivisors R) :
    IsUnit (coord ρ (y : R)) := by
  apply IsUnit.of_mul_eq_one (Germ.coeRingHom (away ρ) (fun i => (ρ i y)⁻¹))
  change (↑(fun i => ρ i y) : Germ (away ρ) K) * ↑(fun i => (ρ i y)⁻¹) = 1
  rw [← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
  exact ⟨y, nonZeroDivisors.coe_ne_zero y,fun i hi => mul_inv_cancel₀ hi⟩

def zeros {A : Type} [CommRing A] (φ : R →+* A)
    (T : Finset (Plane R)) : Set (A × A) :=
  {u | ∀ f ∈ T, eval₂Hom φ ![u.1,u.2] f = 0}

def rootSet {A : Type} [CommRing A] (φ : R →+* A) (P : Polynomial R) : Set A :=
  {z | P.eval₂ φ z = 0}

def line {A : Type} [CommRing A] (φ : R →+* A) (c : R) (u : A × A) :=
  u.1 + φ c * u.2

def Universal (T : Finset (Plane R)) (c : R) (P : Polynomial R) : Prop :=
  ∀ (A : Type) [CommRing A] (ψ : FractionRing R →+* A),
    let φ := ψ.comp (algebraMap R (FractionRing R))
    Set.BijOn (line φ c) (zeros φ T) (rootSet φ P)

theorem to_universal (T : Finset (Plane R)) (c : R) (P : Polynomial R)
    (h : let F := FractionRing R
         let J := Ideal.span ((MvPolynomial.map (algebraMap R F)) '' (↑T : Set (Plane R)))
         let t := Ideal.Quotient.mk J (X 0 + C (algebraMap R F c) * X 1)
         Algebra.adjoin F ({t} : Set (Plane F ⧸ J)) = ⊤ ∧
           ∀ g : Polynomial F, Polynomial.aeval t g = 0 ↔ P.map (algebraMap R F) ∣ g) :
    Universal T c P := by
  intro A _ ψ
  let F := FractionRing R
  let σ := algebraMap R F
  let J := Ideal.span ((MvPolynomial.map σ) '' (↑T : Set (Plane R)))
  let : Algebra F A := ψ.toAlgebra
  have pt : zeros (ψ.comp σ) T =
      {u : A × A | ∀ f ∈ J, aeval ![u.1,u.2] f = 0} := by
    ext u
    have eq (f : Plane R) :
        aeval ![u.1,u.2] (MvPolynomial.map σ f) =
        eval₂Hom (ψ.comp σ) ![u.1,u.2] f :=
      eval₂_map σ _ ψ f
    constructor
    · intro hu
      have le : J ≤ RingHom.ker (aeval ![u.1,u.2] : Plane F →ₐ[F] A).toRingHom := by
        apply Ideal.span_le.mpr
        rintro _ ⟨f,hf,rfl⟩
        exact (eq f).trans (hu f hf)
      exact fun _ hmem => le hmem
    · intro hu f hf
      exact (eq f).symm.trans (hu _ (Ideal.subset_span (Set.mem_image_of_mem _ hf)))
  have rt : rootSet (ψ.comp σ) P = {z : A | Polynomial.aeval z (P.map σ) = 0} := by
    ext z
    exact eq_iff_eq_cancel_right.mpr (Polynomial.eval₂_map σ ψ z).symm
  change Set.BijOn (line (ψ.comp σ) c) (zeros (ψ.comp σ) T) (rootSet (ψ.comp σ) P)
  rw [pt,rt]
  exact generic J (σ c) (P.map σ) h

variable {T : Finset (Plane R)} {P : Polynomial R} {c : R}

theorem on_germs (h : Universal T c P) (ρ : ι → R →+* K) :
    Set.BijOn (line (coord ρ) c) (zeros (coord ρ) T) (rootSet (coord ρ) P) := by
  let ψ := IsLocalization.lift (S := FractionRing R) (units ρ)
  have eq : ψ.comp (algebraMap R (FractionRing R)) = coord ρ :=
    RingHom.ext (fun r => IsLocalization.lift_eq (S := FractionRing R) (units ρ) r)
  rw [← eq]
  exact h _ ψ

noncomputable def pair (ρ : ι → R →+* K) (u : ι → K × K) :
    Germ (away ρ) K × Germ (away ρ) K :=
  (↑(fun i => (u i).1),↑(fun i => (u i).2))

theorem zero_iff (ρ : ι → R →+* K) (u : ι → K × K) :
    pair ρ u ∈ zeros (coord ρ) T ↔ ∀ᶠ i in away ρ, u i ∈ zeros (ρ i) T := by
  let d := Germ.coeRingHom (R := K) (away ρ)
  let e := fun i => eval₂Hom (ρ i) ![(u i).1,(u i).2]
  have eq : eval₂Hom (coord ρ) ![(pair ρ u).1,(pair ρ u).2] = d.comp (RingHom.pi e) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [eval₂Hom_C]
      exact congrArg d (funext fun i => (eval₂Hom_C (ρ i) ![(u i).1,(u i).2] r).symm)
    · intro j
      rw [eval₂Hom_X']
      have eqj : ![(pair ρ u).1,(pair ρ u).2] j =
          d (fun i => ![(u i).1,(u i).2] j) := by fin_cases j <;> rfl
      rw [eqj]
      exact congrArg d (funext fun i => (eval₂Hom_X' (ρ i) ![(u i).1,(u i).2] j).symm)
  simp only [zeros, Set.mem_ofPred_eq, eventually_all_finset, eq]
  refine forall_congr' fun f => forall_congr' fun _ => ?_
  exact Germ.coe_eq (f := fun i => e i f) (g := 0) (l := away ρ)

theorem root_iff (ρ : ι → R →+* K) (z : ι → K) :
    (↑z : Germ (away ρ) K) ∈ rootSet (coord ρ) P ↔
      ∀ᶠ i in away ρ, z i ∈ rootSet (ρ i) P := by
  have pi : P.eval₂ (RingHom.pi ρ) z = fun i => P.eval₂ (ρ i) (z i) := by
    funext i
    exact Polynomial.hom_eval₂ P (RingHom.pi ρ) (Pi.evalRingHom (fun _ => K) i) z
  change P.eval₂ (coord ρ) (Germ.coeRingHom (away ρ) z) = 0 ↔ _
  rw [coord, ← Polynomial.hom_eval₂, pi]
  exact Germ.coe_eq (f := fun i => P.eval₂ (ρ i) (z i)) (g := 0) (l := away ρ)

theorem line_pair (ρ : ι → R →+* K) (u : ι → K × K) :
    line (coord ρ) c (pair ρ u) = ↑(fun i => line (ρ i) c (u i)) := rfl

omit [Field K] in
theorem reps (l : Filter ι) (w : Germ l K) : ∃ f : ι → K, (↑f : Germ l K) = w :=
  Germ.inductionOn w (fun f => ⟨f,rfl⟩)

/-- The same nonzero denominator works across all test points. -/
theorem spread (h : Universal T c P) (ρ : ι → R →+* K) :
    ∀ᶠ i in away ρ, Set.BijOn (line (ρ i) c) (zeros (ρ i) T) (rootSet (ρ i) P) := by
  have maps : ∀ᶠ i in away ρ, Set.MapsTo (line (ρ i) c) (zeros (ρ i) T) (rootSet (ρ i) P) := by
    let I := {w : ι × (K × K) // w.2 ∈ zeros (ρ w.1) T}
    let σ : I → R →+* K := fun w => ρ w.val.1
    let u : I → K × K := fun w => w.val.2
    have hu : pair σ u ∈ zeros (coord σ) T :=
      (zero_iff σ u).mpr (Eventually.of_forall (fun w => w.property))
    have he := (on_germs h σ).mapsTo hu
    rw [line_pair,root_iff] at he
    obtain ⟨b,hb,hg⟩ := he
    exact ⟨b,hb,fun i hi a ha => hg ⟨(i,a),ha⟩ hi⟩
  have inj : ∀ᶠ i in away ρ, Set.InjOn (line (ρ i) c) (zeros (ρ i) T) := by
    let I := {w : ι × (K × K) × (K × K) //
      w.2.1 ∈ zeros (ρ w.1) T ∧ w.2.2 ∈ zeros (ρ w.1) T ∧
        line (ρ w.1) c w.2.1 = line (ρ w.1) c w.2.2}
    let σ : I → R →+* K := fun w => ρ w.val.1
    let u : I → K × K := fun w => w.val.2.1
    let v : I → K × K := fun w => w.val.2.2
    have hu : pair σ u ∈ zeros (coord σ) T :=
      (zero_iff σ u).mpr (Eventually.of_forall (fun w => w.property.1))
    have hv : pair σ v ∈ zeros (coord σ) T :=
      (zero_iff σ v).mpr (Eventually.of_forall (fun w => w.property.2.1))
    have he := (on_germs h σ).injOn hu hv (by
      rw [line_pair,line_pair]
      exact Germ.coe_eq.mpr (Eventually.of_forall (fun w => w.property.2.2)))
    have eq : ∀ᶠ w in away σ, u w = v w := by
      have e1 : (fun w => (u w).1) =ᶠ[away σ] (fun w => (v w).1) :=
        Germ.coe_eq.mp (congrArg Prod.fst he)
      have e2 : (fun w => (u w).2) =ᶠ[away σ] (fun w => (v w).2) :=
        Germ.coe_eq.mp (congrArg Prod.snd he)
      exact (e1.and e2).mono (fun _ g => Prod.ext g.1 g.2)
    obtain ⟨b,hb,hg⟩ := eq
    exact ⟨b,hb,fun i hi a ha d hd e => hg ⟨(i,a,d),ha,hd,e⟩ hi⟩
  have sur : ∀ᶠ i in away ρ, Set.SurjOn (line (ρ i) c) (zeros (ρ i) T) (rootSet (ρ i) P) := by
    let I := {w : ι × K // w.2 ∈ rootSet (ρ w.1) P}
    let σ : I → R →+* K := fun w => ρ w.val.1
    let z : I → K := fun w => w.val.2
    have hz : (↑z : Germ (away σ) K) ∈ rootSet (coord σ) P :=
      (root_iff σ z).mpr (Eventually.of_forall (fun w => w.property))
    obtain ⟨⟨a,d⟩,ha,ea⟩ := (on_germs h σ).surjOn hz
    obtain ⟨f,rfl⟩ := reps _ a
    obtain ⟨g,rfl⟩ := reps _ d
    let u : I → K × K := fun w => (f w,g w)
    have hu : ∀ᶠ w in away σ, u w ∈ zeros (σ w) T := (zero_iff σ u).mp ha
    have he : ∀ᶠ w in away σ, line (σ w) c (u w) = z w :=
      Germ.coe_eq.mp ((line_pair σ u).symm.trans ea)
    obtain ⟨b,hb,hg⟩ := hu.and he
    exact ⟨b,hb,fun i hi a ha => ⟨u ⟨(i,a),ha⟩,hg ⟨(i,a),ha⟩ hi⟩⟩
  exact maps.and (inj.and sur)

end ProjectionSpread

open ProjectionSpread

theorem Conjectures.CenterManuscripts.NodeProjectionSpread : (by
  classical
  exact ∀ m : ℕ, let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∀ T : Finset (MvPolynomial (Fin 2) R), let J := Ideal.span ((MvPolynomial.map (algebraMap R F)) '' (↑T : Set (MvPolynomial (Fin 2) R))); let D := MvPolynomial (Fin 2) F ⧸ J; ∀ (c : ℚ) (P : Polynomial R), let t : D := Ideal.Quotient.mk J ((MvPolynomial.X 0 : MvPolynomial (Fin 2) F) + MvPolynomial.C (algebraMap ℚ F c) * MvPolynomial.X 1); (Algebra.adjoin F ({t} : Set D) = ⊤ ∧ ∀ g : Polynomial F, (Polynomial.aeval t g = 0 ↔ P.map (algebraMap R F) ∣ g)) → let K := AlgebraicClosure ℚ; let V := fun x : Fin m → ℚ => {u : K × K | ∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (MvPolynomial.eval x) f) = 0}; ∃ b : R, b ≠ 0 ∧ ∀ x : Fin m → ℚ, MvPolynomial.eval x b ≠ 0 → Set.BijOn (fun u : K × K => u.1 + (c : K)*u.2) (V x) {z : K | Polynomial.aeval z (P.map (MvPolynomial.eval x)) = 0}) := by
  classical
  intro m R F T J D c P t h K V
  let a : R := MvPolynomial.C c
  have hc : algebraMap R F a = algebraMap ℚ F c := by
    exact (IsScalarTower.algebraMap_apply ℚ R F c).symm
  have hu : Universal T a P := by
    apply to_universal
    dsimp only
    rw [hc]
    exact h
  let ρ : (Fin m → ℚ) → R →+* K :=
    fun x => (algebraMap ℚ K).comp (MvPolynomial.eval x)
  obtain ⟨b,hb,good⟩ := spread hu ρ
  refine ⟨b,hb,fun x hx => ?_⟩
  have hi : ρ x b ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hx
  have eq : V x = zeros (ρ x) T := by
    ext u
    refine forall_congr' fun f => forall_congr' fun _ => ?_
    exact eq_iff_eq_cancel_right.mpr
      (MvPolynomial.eval₂_map (MvPolynomial.eval x) ![u.1,u.2] (algebraMap ℚ K) f)
  have rt : {z : K | Polynomial.aeval z (P.map (MvPolynomial.eval x)) = 0} =
      rootSet (ρ x) P := by
    ext z
    exact eq_iff_eq_cancel_right.mpr
      (Polynomial.eval₂_map (p := P) (MvPolynomial.eval x) (algebraMap ℚ K) z)
  have ac : ρ x a = (c : K) := by
    change algebraMap ℚ K (MvPolynomial.eval x (MvPolynomial.C c)) = _
    rw [MvPolynomial.eval_C]
    simp
  have pr := good x hi
  rw [eq,rt,← ac]
  exact pr
