import Mathlib
import Conjectures.CenterManuscripts.NodeProjectionSpread

/- At a point not defined over the base, at most one rational slope can
   give a value in the base. Take the product of the minimal polynomials
   of all projected values, without any separability or reducedness test. -/
noncomputable section
namespace NoRationalProjection
open MvPolynomial ProjectionSpread
variable {F L : Type} [Field F] [Algebra ℚ F] [Field L] [Algebra F L]
def proj (F : Type) [Field F] [Algebra ℚ F] [Algebra F L] (c : ℚ) (u : L × L) :=
  u.1 + algebraMap F L (algebraMap ℚ F c) * u.2
def bad (F : Type) [Field F] [Algebra ℚ F] [Algebra F L] (u : L × L) :=
  {c : ℚ | ∃ y : F, algebraMap F L y = proj F c u}

lemma atMostOne (u : L × L) (h : ¬ ∃ x y : F,
    algebraMap F L x = u.1 ∧ algebraMap F L y = u.2) : (bad F u).Subsingleton := by
  rintro c ⟨x,hx⟩ d ⟨y,hy⟩
  by_contra ne
  let v := (x-y)/(algebraMap ℚ F c - algebraMap ℚ F d)
  have dn : algebraMap F L (algebraMap ℚ F c) - algebraMap F L (algebraMap ℚ F d) ≠ 0 :=
    sub_ne_zero.mpr (fun he => ne ((algebraMap ℚ F).injective ((algebraMap F L).injective he)))
  have ev : algebraMap F L v = u.2 := by
    unfold v
    rw [map_div₀,map_sub,map_sub,hx,hy,div_eq_iff dn]
    unfold proj
    ring
  refine h ⟨x-algebraMap ℚ F c*v,v,?_,ev⟩
  rw [map_sub,map_mul,hx,ev,proj];ring

lemma slope (T : Set (Plane F)) (W : Set (L × L))
    (hw : W.Finite) (hz : ∀ u ∈ W, ∀ f ∈ T, aeval ![u.1,u.2] f = 0)
    (hn : ∀ u : F × F, ¬ ∀ f ∈ T, aeval ![u.1,u.2] f = 0) :
    ∃ c : ℚ, ∀ u ∈ W, c ∉ bad F u := by
  have fin : (⋃ u ∈ W, bad F u).Finite := by
    refine hw.biUnion fun u hu => (atMostOne u ?_).finite
    rintro ⟨x,y,ex,ey⟩
    apply hn (x,y)
    intro f hf
    have eq : (algebraMap F L) ∘ ![x,y] = ![u.1,u.2] := by
      funext i;fin_cases i <;> simp [ex,ey]
    apply (algebraMap F L).injective
    rw [← aeval_algebraMap_apply,eq,hz u hu f hf,map_zero]
  obtain ⟨c,hc⟩ := fin.exists_notMem
  exact ⟨c,fun u hu h => hc (Set.mem_biUnion hu h)⟩

open scoped nonZeroDivisors
lemma polynomial {R : Type} [CommRing R] [IsDomain R] [Algebra R F] [IsFractionRing R F]
    [Algebra.IsAlgebraic F L] (W : Set (L × L)) (hw : W.Finite)
    (c : ℚ) (hc : ∀ u ∈ W, c ∉ bad F u) :
    ∃ P : Polynomial R,
      (∀ y : F, (P.map (algebraMap R F)).eval y ≠ 0) ∧
      ∀ u ∈ W, Polynomial.aeval (proj F c u) (P.map (algebraMap R F)) = 0 := by
  classical
  let p := ∏ u ∈ hw.toFinset, minpoly F (proj F c u)
  let P := IsLocalization.integerNormalization (nonZeroDivisors R) p
  obtain ⟨a,ha,(he : P.map _ = _)⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at he
  refine ⟨P,fun y => ?_,fun u hu => ?_⟩
  · rw [he,Polynomial.eval_mul,Polynomial.eval_C]
    refine mul_ne_zero (IsLocalization.map_units F (⟨a,ha⟩ : nonZeroDivisors R)).ne_zero ?_
    unfold p
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro u hu h
    exact hc u (hw.mem_toFinset.mp hu)
      ⟨y,minpoly.root (Algebra.IsIntegral.isIntegral (proj F c u)) h⟩
  · rw [he,map_mul]
    apply mul_eq_zero_of_right
    unfold p
    rw [map_prod]
    exact Finset.prod_eq_zero (hw.mem_toFinset.mpr hu) (minpoly.aeval F (proj F c u))
end NoRationalProjection
end

noncomputable section
namespace NoRationalProjection
open MvPolynomial ProjectionSpread Filter
variable {R : Type} [CommRing R] [IsDomain R]

def planeProj {F : Type} [Field F] (c : F) : Plane F := X 0 + C c * X 1
lemma evaluate {F A : Type} [Field F] [CommRing A] [Algebra F A]
    (w : Fin 2 → A) (c : F) (P : Polynomial F) :
    aeval w (Polynomial.aeval (planeProj c) P) =
      Polynomial.aeval (w 0 + algebraMap F A c * w 1) P := by
  rw [← Polynomial.aeval_algHom_apply,planeProj,map_add,map_mul,aeval_X,aeval_C,aeval_X]

lemma power {F L : Type} [Field F] [Field L] [Algebra F L] [IsAlgClosed L]
    (T : Set (Plane F)) (c : F) (P : Polynomial F)
    (van : ∀ u : L × L, (∀ f ∈ T, aeval ![u.1,u.2] f = 0) →
      Polynomial.aeval (u.1 + algebraMap F L c * u.2) P = 0) :
    ∃ e : ℕ, Polynomial.aeval (planeProj c) (P ^ e) ∈ Ideal.span T := by
  have mem : Polynomial.aeval (planeProj c) P ∈ vanishingIdeal F (zeroLocus L (Ideal.span T)) := by
    apply mem_vanishingIdeal_iff.mpr
    intro w hw
    rw [zeroLocus_span] at hw
    rw [evaluate]
    refine van (w 0,w 1) ?_
    change ∀ f ∈ T, aeval ![w 0,w 1] f = 0
    have he : ![w 0,w 1] = w := by funext i;fin_cases i <;> rfl
    rw [he];exact hw
  rw [vanishingIdeal_zeroLocus_eq_radical] at mem
  obtain ⟨e,he⟩ := mem
  exact ⟨e,by rw [map_pow];exact he⟩

lemma everyRing (T : Finset (Plane R)) (c : R) (P : Polynomial R)
    (h : let σ := algebraMap R (FractionRing R)
         Polynomial.aeval (planeProj (σ c)) (P.map σ) ∈
           Ideal.span ((MvPolynomial.map σ) '' (↑T : Set (Plane R))))
    (A : Type) [CommRing A] (ψ : FractionRing R →+* A) :
    let φ := ψ.comp (algebraMap R (FractionRing R))
    Set.MapsTo (line φ c) (zeros φ T) (rootSet φ P) := by
  let F := FractionRing R
  let σ := algebraMap R F
  let : Algebra F A := ψ.toAlgebra
  intro φ u hu
  let w := ![u.1,u.2]
  let J := Ideal.span ((MvPolynomial.map σ) '' (↑T : Set (Plane R)))
  have le : J ≤ RingHom.ker (aeval w : Plane F →ₐ[F] A).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    have eq : aeval w (MvPolynomial.map σ f) = eval₂Hom φ w f :=
      eval₂_map σ w ψ f
    exact eq.trans (hu f hf)
  have ev : aeval w (Polynomial.aeval (planeProj (σ c)) (P.map σ)) = 0 := le h
  rw [evaluate] at ev
  exact (Polynomial.eval₂_map σ ψ (line φ c u) (p:=P)).symm.trans ev

/- Use the ring of germs and the specialization lemmas of
   NodeProjectionSpread by carl-joseph-lee, now just for forward inclusion. -/
lemma push (T : Finset (Plane R)) (c : R) (P : Polynomial R)
    (h : let σ := algebraMap R (FractionRing R)
         Polynomial.aeval (planeProj (σ c)) (P.map σ) ∈
           Ideal.span ((MvPolynomial.map σ) '' (↑T : Set (Plane R))))
    {K ι : Type} [Field K] (ρ : ι → R →+* K) :
    ∀ᶠ i in away ρ, Set.MapsTo (line (ρ i) c) (zeros (ρ i) T) (rootSet (ρ i) P) := by
  let I := {w : ι × (K × K) // w.2 ∈ zeros (ρ w.1) T}
  let σ : I → R →+* K := fun w => ρ w.val.1
  let u : I → K × K := fun w => w.val.2
  have hu : pair σ u ∈ zeros (coord σ) T :=
    (zero_iff σ u).mpr (Eventually.of_forall (fun w => w.property))
  let ψ := IsLocalization.lift (S := FractionRing R) (units σ)
  have eq : ψ.comp (algebraMap R (FractionRing R)) = coord σ :=
    RingHom.ext (fun r => IsLocalization.lift_eq (S := FractionRing R) (units σ) r)
  have hm : Set.MapsTo (line (coord σ) c) (zeros (coord σ) T) (rootSet (coord σ) P) := by
    rw [← eq]
    exact everyRing T c P h _ ψ
  have he := hm hu
  rw [line_pair,root_iff] at he
  obtain ⟨b,hb,hg⟩ := he
  exact ⟨b,hb,fun i hi a ha => hg ⟨(i,a),ha⟩ hi⟩
end NoRationalProjection
end

open ProjectionSpread NoRationalProjection

theorem Conjectures.CenterManuscripts.NodeEliminant : (by
  classical
  exact ∀ m : ℕ, let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∀ T : Finset (MvPolynomial (Fin 2) R), let L := AlgebraicClosure F; let W := {u : L × L | ∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (algebraMap R F) f) = 0}; W.Finite → (∀ u : F × F, ¬ (∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (algebraMap R F) f) = 0)) → ∃ (P : Polynomial R) (b : R) (c : ℚ), b ≠ 0 ∧ (∀ t : F, (P.map (algebraMap R F)).eval t ≠ 0) ∧ ∀ x : Fin m → ℚ, MvPolynomial.eval x b ≠ 0 → ∀ u : ℚ × ℚ, (∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (MvPolynomial.eval x) f) = 0) → (P.map (MvPolynomial.eval x)).eval (u.1 + c * u.2) = 0) := by
  classical
  intro m R F T L W hw hn
  let σ := algebraMap R F
  let S := (MvPolynomial.map σ) '' (↑T : Set (Plane R))
  have zero (u : L × L) (hu : u ∈ W) : ∀ f ∈ S, MvPolynomial.aeval ![u.1,u.2] f = 0 := by
    rintro _ ⟨f,hf,rfl⟩
    exact hu f hf
  have none (u : F × F) : ¬ ∀ f ∈ S, MvPolynomial.aeval ![u.1,u.2] f = 0 := by
    intro h
    exact hn u (fun f hf => h _ ⟨f,hf,rfl⟩)
  obtain ⟨c,hc⟩ := slope S W hw zero none
  obtain ⟨P,hP,hW⟩ := polynomial (R:=R) W hw c hc
  let a : R := MvPolynomial.C c
  have ca : σ a = algebraMap ℚ F c := (IsScalarTower.algebraMap_apply ℚ R F c).symm
  obtain ⟨e,he⟩ := power (L:=L) S (algebraMap ℚ F c) (P.map σ)
    (fun u hu => hW u (fun f hf => hu _ ⟨f,hf,rfl⟩))
  let ρ : (Fin m → ℚ) → R →+* ℚ := MvPolynomial.eval
  have mem : Polynomial.aeval (planeProj (σ a)) ((P^e).map σ) ∈ Ideal.span S := by
    rw [ca,Polynomial.map_pow]
    exact he
  obtain ⟨b,hb,good⟩ := push T a (P^e) mem ρ
  refine ⟨P^e,b,c,hb,fun t => ?_,fun x hx u hu => ?_⟩
  · rw [Polynomial.map_pow,Polynomial.eval_pow]
    exact pow_ne_zero e (hP t)
  · have hz : u ∈ zeros (ρ x) T := by
      intro f hf
      have eq : MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (ρ x) f) =
          MvPolynomial.eval₂Hom (ρ x) ![u.1,u.2] f :=
        MvPolynomial.eval₂_map (ρ x) ![u.1,u.2] (algebraMap ℚ ℚ) f
      exact eq.symm.trans (hu f hf)
    have hp : (P^e).eval₂ (ρ x) (line (ρ x) a u) = 0 := good x hx hz
    have ec : ρ x a = c := by
      change MvPolynomial.eval x (MvPolynomial.C c) = c
      rw [MvPolynomial.eval_C]
    rw [line,ec] at hp
    rw [Polynomial.eval_map]
    exact hp
