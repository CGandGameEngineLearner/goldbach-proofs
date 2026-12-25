import Mathlib
import Conjectures.CenterManuscripts.QuarticLaurentNormalization

open Polynomial IntermediateField

namespace KernelCurve

variable {E : Type} [Field E] [CharZero E]

lemma degree (y : RatFunc E) (h : y = (RatFunc.X-2)^4/RatFunc.X) :
    Transcendental E y ∧ 4 ≤ Module.finrank E⟮y⟯ (RatFunc E) := by
  let f := (X-C 2 : Polynomial E)^4
  have fd : f.natDegree = 4 := by simp [f,natDegree_pow]
  have eq : y = algebraMap (Polynomial E) (RatFunc E) f / algebraMap (Polynomial E) (RatFunc E) X := by
    simpa [f,map_ofNat] using h
  have ny : y ≠ 0 := by
    rw [eq]
    exact div_ne_zero (RatFunc.algebraMap_ne_zero (fun z => by simp [z] at fd))
      (RatFunc.algebraMap_ne_zero X_ne_zero)
  have cv : y.num * X = f*y.denom := by
    apply RatFunc.algebraMap_injective E
    rw [map_mul,map_mul]
    exact (div_eq_div_iff (RatFunc.algebraMap_ne_zero y.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero X_ne_zero)).mp (y.num_div_denom.trans eq)
  have co : IsCoprime f X := by
    unfold f
    apply IsCoprime.pow_left
    refine ⟨-C ((2:E)⁻¹),C ((2:E)⁻¹),?_⟩
    rw [neg_mul,mul_sub,← map_mul,inv_mul_cancel₀ (by norm_num : (2:E) ≠ 0),map_one];ring
  have d : f ∣ y.num := co.dvd_of_dvd_mul_right ⟨y.denom,cv⟩
  have l : 4 ≤ y.num.natDegree := fd ▸ natDegree_le_of_dvd d (RatFunc.num_ne_zero ny)
  refine ⟨y.transcendental_of_ne_C ?_,?_⟩
  · rw [RatFunc.eq_C_iff];omega
  rw [RatFunc.finrank_eq_max_natDegree]
  exact l.trans (le_max_left _ _)

omit [CharZero E] in
lemma bound {y x : RatFunc E} (h : 4 ≤ Module.finrank E⟮y⟯ (RatFunc E))
    (hx : RatFunc.X ∈ (E⟮y⟯)⟮x⟯) :
    4 ≤ (minpoly E⟮y⟯ x).natDegree := by
  let _ : Module.Finite E⟮y⟯ (RatFunc E) := Module.finite_of_finrank_pos (by omega)
  have he : (E⟮y⟯)⟮x⟯ = ⊤ := by
    apply top_unique
    rw [← RatFunc.IntermediateField.adjoin_X E⟮y⟯]
    exact adjoin_simple_le_iff.mpr hx
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite _ _),he,finrank_top']
  exact h

end KernelCurve

namespace KernelCurve

section Division
variable {D K F : Type} [CommRing D] [IsDomain D] [Field K] [Field F] [Algebra K F]

omit [IsDomain D] in
lemma vanishing (β : D →+* K) (hβ : Function.Injective β) {x : F}
    (d : 4 ≤ (minpoly K x).natDegree) (P Q : Polynomial D)
    (hm : P.Monic) (h4 : P.natDegree = 4)
    (hP : P.eval₂ ((algebraMap K F).comp β) x = 0)
    (hQ : Q.eval₂ ((algebraMap K F).comp β) x = 0) : P ∣ Q := by
  rw [← modByMonic_eq_zero_iff_dvd hm]
  by_contra z
  have n : P ≠ 1 := fun h => by simp [h] at h4
  have lt := natDegree_modByMonic_lt Q hm n
  have dvd : minpoly K x ∣ (Q %ₘ P).map β := by
    apply minpoly.dvd
    rw [aeval_def,eval₂_map,modByMonic_eq_sub_mul_div,eval₂_sub,eval₂_mul,hQ,hP,zero_mul,sub_zero]
  have ne : (Q %ₘ P).map β ≠ 0 := fun e => z (map_injective β hβ (e.trans (Polynomial.map_zero _).symm))
  have l := natDegree_le_of_dvd dvd ne
  rw [natDegree_map_eq_of_injective hβ] at l
  omega

noncomputable def quart (a b c d : D) : Polynomial D :=
  X^4+(C a*X^3+C b*X^2+C c*X+C d)

lemma shape (a b c d : D) : (quart a b c d).Monic ∧ (quart a b c d).natDegree = 4 := by
  have l : (C a*X^3+C b*X^2+C c*X+C d).degree < (X^4 : Polynomial D).degree := by
    rw [degree_X_pow]
    compute_degree!
  exact ⟨(monic_X_pow 4).add_of_left l,by
    rw [quart,natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt l),natDegree_X_pow]⟩

lemma criterion {R : Type} [CommRing R] [IsDomain R]
    (e : R ≃+* Polynomial D) (φ : R →+* F)
    (β : D →+* K) (hβ : Function.Injective β) (x : F)
    (h : ∀ r, φ r = (e r).eval₂ ((algebraMap K F).comp β) x)
    (d : 4 ≤ (minpoly K x).natDegree)
    (f : R) (h0 : φ f = 0)
    (a b c d' s : D) (hs : IsUnit s)
    (he : e f = C s * quart a b c d') :
    RingHom.ker φ = Ideal.span ({f}:Set R) ∧ Irreducible f := by
  obtain ⟨m,t⟩ := shape a b c d'
  have ns : C s ≠ (0:Polynomial D) := (hs.map C).ne_zero
  have nf : f ≠ 0 := by
    intro q
    rw [q,map_zero] at he
    exact mul_ne_zero ns m.ne_zero he.symm
  have hf := h f
  rw [he,eval₂_mul,eval₂_C,h0] at hf
  have r := (mul_eq_zero.mp hf.symm).resolve_left ((hs.map ((algebraMap K F).comp β)).ne_zero)
  have eq : RingHom.ker φ = Ideal.span ({f}:Set R) := by
    apply le_antisymm
    · intro z hz
      rw [Ideal.mem_span_singleton]
      obtain ⟨l,hl⟩ := vanishing β hβ d _ (e z) m t r
        (by rw [← h];exact RingHom.mem_ker.mp hz)
      have w : e f ∣ e z := by
        rw [he,hl,mul_comm _ (quart _ _ _ _)]
        exact mul_dvd_mul_left _ ((hs.map C).dvd)
      obtain ⟨u,hu⟩ := w
      exact ⟨e.symm u,e.injective (by rw [map_mul,e.apply_symm_apply,hu])⟩
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr h0))
  exact ⟨eq,((Ideal.span_singleton_prime nf).mp (eq ▸ RingHom.ker_isPrime φ)).irreducible⟩

end Division

end KernelCurve

namespace KernelCurve
open MvPolynomial

abbrev R (K I : Type) [Field K] := MvPolynomial I K
abbrev B (K I : Type) [Field K] := MvPolynomial (Option I) K
abbrev F (K I : Type) [Field K] := FractionRing (B K I)
abbrev E (K I : Type) [Field K] := FractionRing (R K I)

theorem extension (K I : Type) [Field K] :
    let inc := algebraMap (B K I) (F K I)
    let ρ := algebraMap (R K I) (E K I)
    ∃ j : F K I →+* RatFunc (E K I),
      j (inc (MvPolynomial.X none)) = RatFunc.X ∧
      (∀ i, j (inc (MvPolynomial.X (some i))) = RatFunc.C (ρ (MvPolynomial.X i))) ∧
      ∀ k : K, j (algebraMap K (F K I) k) = RatFunc.C (ρ (MvPolynomial.C k)) := by
  intro inc ρ
  let i := optionEquivLeft K I
  let ψ := (algebraMap (Polynomial (E K I)) (RatFunc (E K I))).comp
    ((Polynomial.mapRingHom ρ).comp i.toRingEquiv.toRingHom)
  have h : Function.Injective ψ :=
    (RatFunc.algebraMap_injective _).comp
      ((Polynomial.map_injective ρ (IsFractionRing.injective _ _)).comp i.injective)
  let j : F K I →+* RatFunc (E K I) := IsFractionRing.lift h
  have lift (p : B K I) : j (inc p) = ψ p := IsFractionRing.lift_algebraMap h p
  refine ⟨j,?_,?_,?_⟩
  · rw [lift];simp [ψ,i]
  · intro a;rw [lift];simp [ψ,i]
  intro k
  rw [IsScalarTower.algebraMap_apply K (B K I) (F K I)]
  change j (inc (MvPolynomial.C k)) = _
  rw [lift];simp [ψ,i]

theorem coefficients (K I : Type) [Field K] (y : RatFunc (E K I))
    (ht : Transcendental (E K I) y) :
    let ρ := algebraMap (R K I) (E K I)
    let L := (E K I)⟮y⟯
    ∃ β : B K I →+* L, Function.Injective β ∧
      (algebraMap L _ (β (MvPolynomial.X none))) = y ∧
      (∀ i, algebraMap L (RatFunc (E K I)) (β (MvPolynomial.X (some i))) =
        RatFunc.C (ρ (MvPolynomial.X i))) ∧
      ∀ k : K, algebraMap L (RatFunc (E K I)) (β (MvPolynomial.C k)) =
        RatFunc.C (ρ (MvPolynomial.C k)) := by
  intro ρ L
  let v : L := ⟨y,mem_adjoin_simple_self _ _⟩
  let i := optionEquivLeft K I
  let b := (Polynomial.aeval v : Polynomial (E K I) →ₐ[E K I] L)
  have bi : Function.Injective b := by
    intro p q e
    by_contra z
    apply ht
    refine ⟨p-q,sub_ne_zero.mpr z,?_⟩
    have eq : algebraMap L (RatFunc (E K I)) (Polynomial.aeval v (p-q)) = 0 := by
      change algebraMap L (RatFunc (E K I)) (b (p-q)) = 0
      rw [map_sub,e,sub_self,map_zero]
    rw [← Polynomial.aeval_algebraMap_apply] at eq
    exact eq
  let β := b.toRingHom.comp ((Polynomial.mapRingHom ρ).comp i.toRingEquiv.toRingHom)
  have h : Function.Injective β :=
    bi.comp ((Polynomial.map_injective ρ (IsFractionRing.injective _ _)).comp i.injective)
  refine ⟨β,h,?_,?_,?_⟩
  · simp [β,i,b,v]
  · intro a
    simp [β,i,b,L,RatFunc.algebraMap_eq_C]
  intro k
  simp [β,i,b,L,RatFunc.algebraMap_eq_C]

end KernelCurve


namespace KernelCurve

lemma generation {K E F I : Type} [Field K] [Field E] [Field F] [Algebra K F]
    (x y : F) (z : I → F) (u : F)
    (A : Subalgebra K F) (ha : A = Algebra.adjoin K (insert x (insert y (Set.range z))))
    (h : IsFractionRing A F) (j : F →+* RatFunc E) (ju : j u = RatFunc.X)
    (jz : ∀ i, ∃ a, j (z i) = RatFunc.C a)
    (jc : ∀ k : K, ∃ a, j (algebraMap K F k) = RatFunc.C a) :
    RatFunc.X ∈ (E⟮j y⟯)⟮j x⟯ := by
  let L := E⟮j y⟯
  let M := L⟮j x⟯
  have con (a : E) : RatFunc.C a ∈ M :=
    M.algebraMap_mem ⟨_,L.algebraMap_mem a⟩
  have mem (w : F) (hw : w ∈ A) : j w ∈ M := by
    rw [ha] at hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      rcases hw with rfl|rfl|⟨i,rfl⟩
      · exact mem_adjoin_simple_self _ _
      · exact M.algebraMap_mem ⟨_,mem_adjoin_simple_self _ _⟩
      obtain ⟨a,e⟩ := jz i
      rw [e];exact con a
    | algebraMap k =>
      obtain ⟨a,e⟩ := jc k
      rw [e];exact con a
    | add _ _ _ _ a b => rw [map_add];exact M.add_mem a b
    | mul _ _ _ _ a b => rw [map_mul];exact M.mul_mem a b
  obtain ⟨f,g,_,e⟩ := IsFractionRing.div_surjective A u
  rw [← ju,← e,map_div₀]
  exact M.div_mem (mem _ f.property) (mem _ g.property)

lemma relation {F : Type} [Field F] (u c : F) (hu : u ≠ 0) :
    let t := u-2
    let x := t^2*(1+c*t)/u
    let y := t^4/u
    16*x^4+(8*c-4)*x^3*y-16*x^2*y+(12*c-32*c^2)*x*y^2+(4*c^3-8*c^4)*y^3+4*y^2=0 := by
  dsimp
  field_simp
  ring

lemma lead {D : Type} [CommRing D] (a y s : D) (hs : 16*s=1) :
    16*X^4+(8*C a-4)*X^3*C y-16*X^2*C y+(12*C a-32*(C a)^2)*X*(C y)^2+
      (4*(C a)^3-8*(C a)^4)*(C y)^3+4*(C y)^2 =
      C 16 * quart (s*(8*a-4)*y) (-y) (s*(12*a-32*a^2)*y^2)
        (s*((4*a^3-8*a^4)*y^3+4*y^2)) := by
  have z : 16*C s=(1:Polynomial D) := by simpa [map_ofNat] using congrArg C hs
  simp only [quart,map_mul,map_add,map_pow,map_sub,map_neg,map_ofNat]
  linear_combination -((8*C a-4)*X^3*C y+(12*C a-32*(C a)^2)*X*(C y)^2+
    (4*(C a)^3-8*(C a)^4)*(C y)^3+4*(C y)^2)*z

end KernelCurve

theorem Conjectures.CenterManuscripts.QuarticParametricKernel : (by
  classical
  exact ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (i e r : ℕ), r = 1 ∨ r = 2 → let inc := algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K)); let u := inc (MvPolynomial.X none); let z := fun j : Fin r => inc (MvPolynomial.X (some j)); let t := u-2; let w := ∑ j, (z j)^2; let c := 73*(5*((i+((e+w)^2+e))^2+i)+3); let x := t^2*(1+c*t)/u; let y := t^4/u; let X : MvPolynomial (Option (Option (Fin r))) K := MvPolynomial.X none; let Y : MvPolynomial (Option (Option (Fin r))) K := MvPolynomial.X (some none); let v : Fin r → MvPolynomial (Option (Option (Fin r))) K := fun j => MvPolynomial.X (some (some j)); let h := ∑ j, (v j)^2; let a := 73*(5*((i+((e+h)^2+e))^2+i)+3); let f := 16*X^4+(8*a-4)*X^3*Y-16*X^2*Y+(12*a-32*a^2)*X*Y^2+(4*a^3-8*a^4)*Y^3+4*Y^2; let φ : MvPolynomial (Option (Option (Fin r))) K →ₐ[K] FractionRing (MvPolynomial (Option (Fin r)) K) := MvPolynomial.aeval (fun j => j.elim x (fun k => k.elim y z)); RingHom.ker φ.toRingHom = Ideal.span ({f} : Set (MvPolynomial (Option (Option (Fin r))) K)) ∧ Irreducible f) := by
  intro K _ _ _ i e r hr inc u z t w c x y X Y v h a f φ
  let I := Fin r
  let D := KernelCurve.B K I
  let E := KernelCurve.E K I
  let F := KernelCurve.F K I
  let ρ := algebraMap (KernelCurve.R K I) E
  let A := Algebra.adjoin K (insert x (insert y (Set.range z)))
  have frac : IsFractionRing A F :=
    (Conjectures.CenterManuscripts.QuarticLaurentNormalization K i e r hr).2.1
  obtain ⟨j,ju,jz,jc⟩ := KernelCurve.extension K I
  have gx : RatFunc.X ∈ (E⟮j y⟯)⟮j x⟯ :=
    KernelCurve.generation x y z u A rfl frac j ju (fun l => ⟨_,jz l⟩) (fun k => ⟨_,jc k⟩)
  have yh : j y = (RatFunc.X-2)^4/RatFunc.X := by
    change j ((u-2)^4/u) = _
    change j u = RatFunc.X at ju
    rw [map_div₀,map_pow,map_sub,map_ofNat,ju]
  obtain ⟨tr,deg⟩ := KernelCurve.degree (j y) yh
  have bnd := KernelCurve.bound deg gx
  obtain ⟨β,inj,by₀,bz,bc⟩ := KernelCurve.coefficients K I (j y) tr
  let L := E⟮j y⟯
  let α := (algebraMap L (RatFunc E)).comp β
  let d := (MvPolynomial.optionEquivLeft K (Option I)).toRingEquiv
  let ψ := j.comp φ.toRingHom
  have ev (p) : ψ p = (d p).eval₂ α (j x) := by
    suffices eq : ψ = (eval₂RingHom α (j x)).comp d.toRingHom by
      rw [eq];rfl
    apply MvPolynomial.ringHom_ext
    · intro k
      simp [ψ,d,φ,α]
      exact (jc k).trans (bc k).symm
    rintro (_|(_|l))
    · simp [ψ,d,φ]
    · simp [ψ,d,φ,α]
      exact by₀.symm
    · simp [ψ,d,φ,α]
      exact (jz l).trans (bz l).symm
  have un : u ≠ 0 := fun e => RatFunc.X_ne_zero (K:=E) (ju.symm.trans (by rw [show inc (MvPolynomial.X none) = 0 from e,map_zero]))
  have f0 : φ f = 0 := by
    have ax : φ X = x := by simp [φ,X]
    have ay : φ Y = y := by simp [φ,Y]
    have ac : φ a = c := by simp [a,h,v,c,w,φ,map_ofNat]
    simp only [f,map_add,map_sub,map_mul,map_pow,map_ofNat,ax,ay,ac]
    exact KernelCurve.relation u c un
  let V : I → D := fun l => MvPolynomial.X (some l)
  let H := ∑ l, (V l)^2
  let a' := 73*(5*((i+((e+H)^2+e))^2+i)+3)
  let Y' := (MvPolynomial.X none : D)
  have da : d a = C a' := by
    simp [d,a,h,v,V,H,a',map_ofNat]
    rfl
  have dx : d X = Polynomial.X := by simp [d,X]
  have dy : d Y = C Y' := by simp [d,Y,Y']
  let s : D := MvPolynomial.C ((16:K)⁻¹)
  have inv : (16:D)*s=1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (MvPolynomial.C : K →+* D)
      (mul_inv_cancel₀ (show (16:K) ≠ 0 by norm_num))
  have eq := KernelCurve.lead a' Y' s inv
  have hf : ψ f = 0 := by simp [ψ,f0]
  have hu : IsUnit (16:D) := isUnit_iff_exists_inv.mpr ⟨s,inv⟩
  have ker : RingHom.ker ψ = RingHom.ker φ.toRingHom := by
    ext p
    simp [RingHom.mem_ker,ψ]
  rw [← ker]
  exact KernelCurve.criterion d ψ β inj (j x) ev bnd f hf _ _ _ _ 16 hu (by
    simp only [f,map_add,map_sub,map_mul,map_pow,map_ofNat,dx,dy,da]
    exact eq)
