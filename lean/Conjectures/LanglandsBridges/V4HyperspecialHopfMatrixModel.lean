import Mathlib
import Conjectures.LanglandsBridges.BridgeV1IntegralCoalgebraMatrixGenerators
open scoped TensorProduct
open IsLocalRing
namespace HopfD
noncomputable section
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

section et
open Polynomial
variable {S : Type} [CommRing S] [Algebra S A]

lemma hensLift [HenselianLocalRing R] [Algebra.IsStandardEtale S A]
    (ρ : A →+* ResidueField R) (f : S →+* R)
    (hf : (residue R).comp f = ρ.comp (algebraMap S A)) :
    ∃ F : A →+* R, ∀ x : S, F (algebraMap S A x) = f x := by
  letI : Algebra S R := f.toAlgebra
  letI : Algebra S (ResidueField R) := ((residue R).comp f).toAlgebra
  let q : A →ₐ[S] ResidueField R := ⟨ρ,fun x => (DFunLike.congr_fun hf x).symm⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (StandardEtalePresentation S A))
  let y := q P.x
  have h : P.P.HasMap y := P.hasMap.map q
  have h₁ : (P.f.map f).eval₂ (residue R) y = 0 := by rw [eval₂_map];exact h.1
  have h₂ : (P.f.map f).derivative.eval₂ (residue R) y ≠ 0 := by
    rw [derivative_map,eval₂_map];exact (h.isUnit_derivative_f _).ne_zero
  obtain ⟨x,hx,e⟩ := ((HenselianLocalRing.TFAE R).out 1 3 rfl rfl (by decide) (by decide)).mp (inferInstance : HenselianLocalRing R)
    (residue R) residue_surjective _ (P.monic_f.map f) y h₁ h₂
  have hh : P.P.HasMap x := by
    constructor
    · rw [IsRoot.def,eval_map] at hx
      exact hx
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [aeval_def, f.algebraMap_toAlgebra, ←eval_map,←eval₂_at_apply,e,eval₂_map]
    exact h.2.ne_zero
  let F := (P.P.lift x hh).comp P.equivRing.toAlgHom
  exact ⟨F.toRingHom,fun z => F.commutes z⟩

lemma detects [IsDomain S] [IsDomain A] [Algebra.IsStandardEtale S A] {x : A} (hx : x ≠ 0) :
    ∃ s : S, s ≠ 0 ∧ x ∣ algebraMap S A s := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (StandardEtalePresentation S A))
  obtain ⟨p,n,hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x x
  have hi : IsIntegral S P.x := ⟨P.f,P.monic_f,P.hasMap.1⟩
  have hp' : IsIntegral S (aeval P.x p) := by
    clear hp
    induction p using Polynomial.induction_on' with
    | add p q h g => rw [map_add];exact h.add g
    | monomial n r => rw [aeval_monomial];exact (isIntegral_algebraMap).mul (hi.pow n)
  have hz := hp'.isAlgebraic
  rw [←hp] at hz
  obtain ⟨s,hs,hd⟩ := hz.exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hx (pow_ne_zero n P.hasMap.2.ne_zero)))
  exact ⟨s,hs,dvd_trans (dvd_mul_right _ _) hd⟩
end et


section den
variable [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R] [IsDomain A]
open MvPolynomial

lemma fiberInf (c : ResidueField R) : {x : R | residue R x = c}.Infinite := by
  haveI : Infinite R := not_finite_iff_infinite.mp fun h =>
    IsDiscreteValuationRing.not_isField R (Finite.isField_of_domain R)
  obtain ⟨x,rfl⟩ := residue_surjective c
  obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  have e : residue R p = 0 := not_ne_iff.mp fun h => hp.not_isUnit ((residue_ne_zero_iff_isUnit _).mp h)
  have hi : Function.Injective (fun y => x + p * y) := fun _ _ h => mul_left_cancel₀ hp.ne_zero (add_left_cancel h)
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨y,rfl⟩
  simp [e]

lemma denseChart {n : ℕ} [Algebra (MvPolynomial (Fin n) R) A]
    [IsScalarTower R (MvPolynomial (Fin n) R) A] [Algebra.IsStandardEtale (MvPolynomial (Fin n) R) A]
    (ρ : A →+* ResidueField R) (hρ : ∀ x : R, ρ (algebraMap R A x) = residue R x)
    (x : A) (h : ∀ f : A →ₐ[R] R, f x = 0) : x = 0 := by
  let S := MvPolynomial (Fin n) R
  by_contra hx
  obtain ⟨p,hp,u,hu⟩ := detects (S:=S) hx
  let a := ρ.comp (algebraMap S A)
  apply hp
  apply funext_set (fun i => {z : R | residue R z = a (X i)}) (fun _ => fiberInf _)
  intro b hb
  have he : (residue R).comp (eval b) = a := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · rw [RingHom.comp_apply,eval_C,←hρ,IsScalarTower.algebraMap_apply R S A]
      rfl
    · rw [RingHom.comp_apply,eval_X]
      exact hb i (Set.mem_univ _)
  obtain ⟨F,hF⟩ := hensLift ρ _ he
  let f : A →ₐ[R] R := ⟨F,fun r => by
    change F (algebraMap R A r) = r
    rw [IsScalarTower.algebraMap_apply R S A,hF]
    change eval b (C r) = r; simp⟩
  rw [map_zero,←hF,hu,map_mul,show F x = 0 from h f,zero_mul]

lemma dense [Algebra.Smooth R A] (ε : A →ₐ[R] R) (x : A) (h : ∀ f : A →ₐ[R] R, f x = 0) :
    x = 0 := by
  let q := (residue R).comp ε.toRingHom
  haveI := RingHom.ker_isPrime q
  obtain ⟨s,hs,n,alg,tower,std⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R:=R) (p:=RingHom.ker q)
  have sn : q s ≠ 0 := hs
  have ne : s ≠ 0 := fun e => sn (e ▸ map_zero q)
  let B := Localization.Away s
  haveI : IsDomain B := IsLocalization.Away.isDomain B ne
  let ρ : B →+* ResidueField R := IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr sn)
  have hρ (r : R) : ρ (algebraMap R B r) = residue R r := by
    rw [IsScalarTower.algebraMap_apply R A B]
    unfold ρ
    rw [IsLocalization.Away.lift_eq]
    simp [q]
  apply IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors ne)
  rw [map_zero]
  exact denseChart (n:=n) ρ hρ _ fun f => h (f.comp (IsScalarTower.toAlgHom R A B))
end den


section fr
lemma countgen (R : Type) [CommRing R] (A : Type) [CommRing A] [Algebra R A] [Algebra.FiniteType R A] :
    ∃ b : ℕ → A, Submodule.span R (Set.range b) = ⊤ := by
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType R A)
  let b := MvPolynomial.basisMonomials (Fin n) R
  obtain ⟨g,hg⟩ := exists_surjective_nat (Fin n →₀ ℕ)
  refine ⟨(f.toLinearMap ∘ b) ∘ g,?_⟩
  rw [hg.range_comp,Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hf

variable {M : Type} [AddCommGroup M] [Module R M]
abbrev Dual (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] := M →ₗ[R] R
lemma restrictions [IsNoetherianRing R] (b : ℕ → M) (n : ℕ) :
    ∃ F : Finset (Dual R M), ∀ f : Dual R M, ∃ g ∈ Submodule.span R (F : Set (Dual R M)),
      ∀ i : Fin n, g (b i.val) = f (b i.val) := by
  classical
  let p : Dual R M →ₗ[R] (Fin n → R) :=
    { toFun := fun f i => f (b i.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨S,e⟩ := IsNoetherian.noetherian p.range
  choose v hv using fun i : S =>
    (show ∃ x, p x = i.val by exact (show i.val ∈ p.range from e ▸ Submodule.subset_span i.property))
  refine ⟨Finset.univ.image v,fun f => ?_⟩
  have mem : p f ∈ Submodule.map p (Submodule.span R ((Finset.univ.image v : Finset (Dual R M)) : Set _)) := by
    rw [Submodule.map_span]
    have incl : (S : Set (Fin n → R)) ⊆ p '' (↑(Finset.univ.image v) : Set _) := by
      intro z hz
      exact ⟨v ⟨z,hz⟩,Finset.mem_image.mpr ⟨⟨z,hz⟩,Finset.mem_univ _,rfl⟩,hv ⟨z,hz⟩⟩
    exact Submodule.span_mono incl (by rw [e];exact LinearMap.mem_range_self p f)
  obtain ⟨g,hg,h⟩ := mem
  exact ⟨g,hg,fun i => congrFun h i⟩


lemma finiteRecord {ι : Type} [Countable ι] (G : ι → Dual R M)
    (hf : ∀ x : M, (Function.support fun i => G i x).Finite)
    (hi : ∀ x : M, (∀ i, G i x = 0) → x = 0) [IsDomain R] [IsPrincipalIdealRing R] :
    Module.Free R M := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat ι
  let V (n : ℕ) : Submodule R M :=
    ⟨⟨⟨{x | ∀ i, n ≤ e i → G i x = 0},
      fun {_ _} h k i hi => by rw [map_add,h i hi,k i hi,add_zero]⟩,
      fun i _ => map_zero _⟩,
      fun r _ h i hi => by rw [map_smul,h i hi,smul_zero]⟩
  have pivot (i : ι) : ∃ u ∈ V (e i+1), ∀ x ∈ V (e i+1), ∃ r : R, G i x = r * G i u := by
    let I : Ideal R := (V (e i+1)).map (G i)
    obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal I
    obtain ⟨u,hu,hg⟩ := (show a ∈ I by rw [ha];exact Submodule.subset_span rfl)
    refine ⟨u,hu,fun x hx => ?_⟩
    have h : G i x ∈ I := ⟨x,hx,rfl⟩
    rw [ha] at h
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (hg.symm ▸ h)
    exact ⟨r,hr.symm⟩
  choose u hu hmul using pivot
  let J := {i // G i (u i) ≠ 0}
  let v : J → M := fun j => u j.val
  have li : LinearIndependent R v := by
    apply linearIndependent_iff'.mpr
    intro s g h i hsi
    by_contra hg
    obtain ⟨j,hj,mx⟩ := Finset.exists_max_image (s.filter (fun l => g l ≠ 0))
      (fun l : J => e l.val) ⟨i,Finset.mem_filter.mpr ⟨hsi,hg⟩⟩
    obtain ⟨js,nz⟩ := Finset.mem_filter.mp hj
    have hh := congrArg (G j.val) h
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem j js] at hh
    · rw [map_smul,smul_eq_mul] at hh
      exact mul_ne_zero nz j.property hh
    intro l hsl hlj
    rw [map_smul]
    by_cases z : g l = 0
    · rw [z,zero_smul]
    have lt := lt_of_le_of_ne (mx l (Finset.mem_filter.mpr ⟨hsl,z⟩)) (fun eq => hlj (Subtype.ext (he eq)))
    exact (congrArg (fun y => g l • y) (hu l.val j.val lt)).trans (smul_zero _)
  let W := Submodule.span R (Set.range v)
  have big (n : ℕ) : V n ≤ W := by
    induction n with
    | zero =>
      intro x hx
      rw [hi x fun i => hx i (Nat.zero_le _)]
      exact W.zero_mem
    | succ n ih =>
      intro x hx
      by_cases hn : ∃ i, e i = n
      · obtain ⟨i,rfl⟩ := hn
        obtain ⟨r,hr⟩ := hmul i x hx
        have aux (z : M) (hz : z ∈ V (e i+1)) (h : G i z = 0) : z ∈ W :=
          ih fun l hl => by
            rcases hl.eq_or_lt with eq|lt
            · rw [←he eq];exact h
            · exact hz l lt
        by_cases h : G i (u i) = 0
        · exact aux x hx (by rw [hr,h,mul_zero])
        have hv : u i ∈ W := Submodule.subset_span ⟨⟨i,h⟩,rfl⟩
        exact (W.sub_mem_iff_left (W.smul_mem r hv)).mp <| aux _ ((V _).sub_mem hx ((V _).smul_mem _ (hu i)))
          (by rw [map_sub,map_smul,smul_eq_mul,hr,sub_self])
      · exact ih fun i h => hx i (lt_of_le_of_ne h (fun u => hn ⟨i,u.symm⟩))
  refine Module.Free.of_basis (Module.Basis.mk li fun x _ => ?_)
  obtain ⟨n,hn⟩ := ((hf x).image e).bddAbove
  apply big (n+1)
  intro i h
  by_contra hnz
  exact (not_lt.mpr (hn ⟨i,hnz,rfl⟩)) h


lemma freeSep [IsDomain R] [IsPrincipalIdealRing R]
    (b : ℕ → M) (hb : Submodule.span R (Set.range b) = ⊤)
    (sep : ∀ x, (∀ f : Dual R M, f x = 0) → x = 0) : Module.Free R M := by
  classical
  choose F g hg he using restrictions (R:=R) b
  let J := Σ n, ↥(F n)
  let G : J → Dual R M := fun i => if i.1 = 0 then i.2.val else i.2.val - g (i.1-1) i.2.val
  have exhaust (x : M) : ∃ N, ∀ n : ℕ, N ≤ n → ∀ f : Dual R M, g n f x = f x := by
    have h : x ∈ Submodule.span R (Set.range b) := hb.symm ▸ Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨i+1,fun n hn f => he n f ⟨i,hn⟩⟩
    | zero => exact ⟨0,fun _ _ _ => by simp⟩
    | add x y _ _ a b =>
      obtain ⟨n,hn⟩ := a
      obtain ⟨m,hm⟩ := b
      exact ⟨max n m,fun k h f => by
        rw [map_add,map_add, hn _ (le_trans (le_max_left _ _) h),hm _ (le_trans (le_max_right _ _) h)]⟩
    | smul r x _ a =>
      obtain ⟨n,hn⟩ := a
      exact ⟨n,fun k h f => by rw [map_smul,map_smul,hn _ h]⟩
  refine finiteRecord G (fun x => ?_) (fun x h => ?_)
  · obtain ⟨N,hn⟩ := exhaust x
    apply (Set.Finite.biUnion (s:=Set.Iic N) (Set.finite_Iic N)
      (t:=fun n => Set.range (fun i : F n => (⟨n,i⟩ : J))) (fun _ _ => Set.finite_range _)).subset
    rintro ⟨n,i⟩ hx
    have h : n ≤ N := by
      by_contra h
      exact hx (by simp [G,show n ≠ 0 by omega,hn (n-1) (by omega)])
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨h,i,rfl⟩⟩
  · have z (n : ℕ) : ∀ f ∈ Submodule.span R (F n : Set (Dual R M)), f x = 0 := by
      induction n with
      | zero =>
        intro f hf
        apply (show Submodule.span R (F 0 : Set (Dual R M)) ≤ LinearMap.ker (Module.Dual.eval R M x) from
          Submodule.span_le.mpr fun i hi => by simpa [G,LinearMap.mem_ker] using h ⟨0,⟨i,hi⟩⟩) hf
      | succ n ih =>
        intro f hf
        have inc : Submodule.span R (F (n+1) : Set (Dual R M)) ≤ LinearMap.ker (Module.Dual.eval R M x) := by
          apply Submodule.span_le.mpr
          intro i hi
          have hh := h ⟨n+1,⟨i,hi⟩⟩
          change i x = 0
          simpa [G,ih _ (hg n i)] using hh
        exact inc hf
    obtain ⟨N,hn⟩ := exhaust x
    exact sep x fun f => (hn _ le_rfl f).symm.trans (z N _ (hg N f))

lemma freeHopf [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsDomain A] [Algebra.Smooth R A] (ε : A →ₐ[R] R) : Module.Free R A := by
  obtain ⟨b,hb⟩ := countgen R A
  exact freeSep b hb fun x h => dense ε x fun f => h f.toLinearMap
end fr


abbrev Z (m : ℕ) := Bool × Fin m × Fin m
abbrev Mat (m : ℕ) (C : Type) := Matrix (Fin m) (Fin m) C
variable {m n : ℕ} {C : Type} [CommRing C]
def pt (x : (Mat m C)ˣ) (i : Z m) := if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
lemma ptInj {x y : (Mat m C)ˣ} (h : ∀ i, pt x i = pt y i) : x = y := by
  apply Units.ext
  ext i j
  exact h (true,i,j)
open MvPolynomial
section rep
variable {R A : Type} [CommRing R] [CommRing A] [HopfAlgebra R A]
abbrev Points (R A C : Type) [CommRing R] [CommRing A] [Algebra R A] [CommRing C] [Algebra R C] :=
  WithConv (A →ₐ[R] C)
def ev (U : (Mat m A)ˣ) [Algebra R C] (x : Points R A C) : Mat m C :=
  Matrix.of fun i j => x.ofConv (U.val i j)
def law (R : Type) [CommRing R] {A : Type} [CommRing A] [HopfAlgebra R A] (U : (Mat m A)ˣ) :=
  ∀ (C : Type) [CommRing C] [Algebra R C], ev U (1 : Points R A C) = 1 ∧
  ∀ x y : Points R A C, ev U (x*y) = ev U x * ev U y

lemma findU [IsDomain R] [IsPrincipalIdealRing R] [IsDomain A] [Module.Free R A] [Algebra.FiniteType R A] :
    ∃ (m : ℕ) (U : (Mat m A)ˣ), 0 < m ∧
    Function.Surjective (aeval (pt U) : MvPolynomial (Z m) R →ₐ[R] A) ∧ law R U := by
  classical
  obtain ⟨m,b,c,_,hs,_,h1,h2,hg,_⟩ :=
    Conjectures.LanglandsBridges.BridgeV1IntegralCoalgebraMatrixGenerators R A {1}
  have pos : 0 < m := by
    by_contra! hm
    have h := hs 1 (Finset.mem_singleton_self _)
    haveI : IsEmpty (Fin m) := Fin.isEmpty_iff.mpr (by omega)
    rw [Set.range_eq_empty,Submodule.span_empty,Submodule.mem_bot] at h
    exact one_ne_zero h
  let T := fun (C : Type) [CommRing C] [Algebra R C] (x : Points R A C) =>
    Matrix.of fun i j => x.ofConv (c (i,j))
  have l (C : Type) [CommRing C] [Algebra R C] : T C 1 = 1 ∧ ∀ x y, T C (x*y) = T C x * T C y := by
    constructor
    · ext i j
      simp only [T,Matrix.of_apply,AlgHom.convOne_apply,h1,Matrix.one_apply]
      split <;> simp
    intro x y
    ext i j
    simp only [T,Matrix.of_apply,Matrix.mul_apply,AlgHom.convMul_apply,h2,map_sum,
      Algebra.TensorProduct.lift_tmul]
  let f : Points R A A →* Mat m A := { toFun := T A, map_one' := (l A).1, map_mul' := (l A).2 }
  let U := f.toHomUnits (WithConv.toConv (AlgHom.id R A))
  refine ⟨m,U,pos,?_,fun C _ _ => l C⟩
  rw [←AlgHom.range_eq_top,aeval_range]
  apply top_unique
  rw [←hg]
  apply Algebra.adjoin_mono
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact ⟨(true,i,j),rfl⟩


variable (U : (Mat m A)ˣ) (h : law R U)
variable (C : Type) [CommRing C] [Algebra R C]

def toMat : Points R A C →* (Mat m C)ˣ where
  toFun x := Units.map (RingHom.mapMatrix (m:=Fin m) (WithConv.ofConv x).toRingHom).toMonoidHom U
  map_one' := by apply Units.ext;exact (h C).1
  map_mul' x y := by apply Units.ext;exact (h C).2 x y

lemma evalAt (x : Points R A C) (i : Z m) :
    pt (toMat U h C x) i = x.ofConv (pt U i) := by
  rcases i with ⟨b,i,j⟩
  cases b <;> rfl
lemma unitP (x : Points R A C) : IsUnit x := by
  let F : Points R A A →* Points R A C :=
    { toFun := fun y => WithConv.toConv (x.ofConv.comp y.ofConv)
      map_one' := WithConv.ext (AlgHom.ext fun a => x.ofConv.commutes _)
      map_mul' := fun y z => WithConv.ext (AlgHom.comp_convMul_distrib _ _ _) }
  exact (Group.isUnit (WithConv.toConv (AlgHom.id R A))).map F

lemma injP (hg : Function.Surjective (aeval (pt U) : MvPolynomial (Z m) R →ₐ[R] A)) :
    Function.Injective (toMat U h C) := by
  intro x y eq
  rw [←AlgHom.range_eq_top,aeval_range] at hg
  apply WithConv.ext
  apply AlgHom.ext_of_adjoin_eq_top hg
  rintro _ ⟨i,rfl⟩
  rw [←evalAt U h C,←evalAt U h C,eq]
end rep


section ge
variable {ι : Type} (v : ι → A) (hg : Function.Surjective (aeval v : MvPolynomial ι R →ₐ[R] A))
variable {k : Type} [CommRing k] [Algebra R k]
def rel (R : Type) [CommRing R] {A : Type} [CommRing A] [Algebra R A] (v : ι → A) :=
  RingHom.ker (aeval v : MvPolynomial ι R →ₐ[R] A).toRingHom
lemma compAe [Algebra R C] (f : A →ₐ[R] C) (p : MvPolynomial ι R) :
    aeval (f ∘ v) p = f (aeval v p) := by
  have e : (aeval (f ∘ v) : MvPolynomial ι R →ₐ[R] C) = f.comp (aeval v) :=
    MvPolynomial.algHom_ext fun i => by simp
  rw [e];rfl

include hg in
lemma liftGe [Algebra R C] (w : ι → C) (h : ∀ p ∈ rel R v, aeval w p = 0) :
    ∃ f : A →ₐ[R] C, ∀ i, f (v i) = w i := by
  let f := AlgHom.liftOfSurjective (aeval v) hg (aeval w) (fun p hp => h p hp)
  refine ⟨f,fun i => ?_⟩
  have e : f ((aeval v : MvPolynomial ι R →ₐ[R] A) (X i)) = aeval w (X i : MvPolynomial ι R) :=
    AlgHom.liftOfSurjective_apply _ _ _ _ _
  simpa only [aeval_X] using e

include hg in
lemma literal (w : ι → k) :
    (∃ f : A →ₐ[R] k, ∀ i, f (v i) = w i) ↔
    ∀ p ∈ Ideal.map (MvPolynomial.map (algebraMap R k)) (rel R v), eval w p = 0 := by
  constructor
  · rintro ⟨f,hf⟩
    have inc : Ideal.map (MvPolynomial.map (algebraMap R k)) (rel R v) ≤ RingHom.ker (eval w) := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro p hp
      rw [Ideal.mem_comap,RingHom.mem_ker,eval_map,←aeval_def,show w = f ∘ v from (funext hf).symm,compAe]
      rw [show aeval v p = 0 from hp,map_zero]
    exact fun _ hp => inc hp
  · intro h
    apply liftGe v hg
    intro p hp
    have e := h _ (Ideal.mem_map_of_mem _ hp)
    rwa [eval_map,←aeval_def] at e

include hg in
lemma fibPrime (k : Type) [CommRing k] [Algebra R k] [IsDomain (k ⊗[R] A)] :
    (Ideal.map (MvPolynomial.map (algebraMap R k)) (rel R v)).IsPrime := by
  let I := Ideal.map (MvPolynomial.map (algebraMap R k)) (rel R v)
  let Q := MvPolynomial ι k ⧸ I
  let q := Ideal.Quotient.mkₐ k I
  let T := k ⊗[R] A
  let j : A →ₐ[R] T := Algebra.TensorProduct.includeRight
  let F : MvPolynomial ι k →ₐ[k] T := aeval (j ∘ v)
  have inc : I ≤ RingHom.ker F.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    have e : F.toRingHom.comp (MvPolynomial.map (algebraMap R k)) = (j.comp (aeval v)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change F (MvPolynomial.map (algebraMap R k) (MvPolynomial.C r)) = j (aeval v (MvPolynomial.C r : MvPolynomial ι R))
        rw [map_C,aeval_C,aeval_C,j.commutes,IsScalarTower.algebraMap_apply R k T]
      · intro i
        change F (MvPolynomial.map (algebraMap R k) (X i)) = j (aeval v (X i : MvPolynomial ι R))
        rw [map_X,aeval_X,aeval_X];rfl
    rw [Ideal.mem_comap,RingHom.mem_ker,←RingHom.comp_apply,e]
    change j (aeval v p) = 0
    rw [show aeval v p = 0 from hp,map_zero]
  let w := fun i : ι => q (X i)
  have h (p : MvPolynomial ι R) (hp : p ∈ rel R v) : aeval w p = 0 := by
    have e : (aeval w : MvPolynomial ι R →ₐ[R] Q).toRingHom =
        q.toRingHom.comp (MvPolynomial.map (algebraMap R k)) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change aeval w (MvPolynomial.C r : MvPolynomial ι R) = q (MvPolynomial.map (algebraMap R k) (MvPolynomial.C r))
        rw [aeval_C,map_C,IsScalarTower.algebraMap_apply R k Q]
        exact (q.commutes _).symm
      · intro i
        change aeval w (X i : MvPolynomial ι R) = q (MvPolynomial.map (algebraMap R k) (X i))
        rw [aeval_X,map_X]
    change (aeval w : MvPolynomial ι R →ₐ[R] Q).toRingHom p = 0
    rw [e]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hp)
  obtain ⟨g,hg'⟩ := liftGe v hg w h
  let U : T →ₐ[k] Q := Algebra.TensorProduct.lift (Algebra.ofId k Q) g (fun _ _ => Commute.all _ _)
  have fac : U.comp F = q := by
    apply MvPolynomial.algHom_ext
    intro i
    change U (aeval (j ∘ v) (X i : MvPolynomial ι k)) = w i
    rw [aeval_X,Function.comp_apply]
    have e : (U.restrictScalars R).comp j = g :=
      Algebra.TensorProduct.lift_comp_includeRight (Algebra.ofId k Q) g (fun _ _ => Commute.all _ _)
    exact (DFunLike.congr_fun e (v i)).trans (hg' i)
  have eq : I = RingHom.ker F.toRingHom := by
    refine le_antisymm inc (fun p hp => Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    change q p = 0
    rw [←fac,AlgHom.comp_apply,show F p = 0 from hp,map_zero]
  rw [show Ideal.map _ (rel R v) = _ from eq]
  exact RingHom.ker_isPrime _
end ge


section image
variable {k : Type} [Field k]
lemma nilOrder (hm : 0 < m) (hp : Nat.Prime (ringChar k)) (x : (Mat m k)ˣ)
    (hn : (x.val - 1)^m = 0) : x ^ (ringChar k ^ m) = 1 := by
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : Fact (ringChar k).Prime := ⟨hp⟩
  have h := pow_eq_zero_of_le (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp.two_le m)) hn
  rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _),one_pow,sub_eq_zero] at h
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact h
lemma noNormal {G : Type} [Group G] (hm : 0 < m) (hp : Nat.Prime (ringChar k))
    (S : Subgroup (Mat m k)ˣ) (e : G ≃* S)
    (red : ∀ N : Subgroup G, N.Normal → (∀ x ∈ N, ∃ r : ℕ, x ^ (ringChar k ^ r) = 1) → N = ⊥)
    (N : Subgroup S) (hn : N.Normal) (h : ∀ x ∈ N, (x.val.val-1)^m = 0) : N = ⊥ := by
  have q := red (N.comap e.toMonoidHom) (Subgroup.normal_comap _) fun x hx => by
    refine ⟨m,e.injective ?_⟩
    rw [map_pow,map_one]
    apply Subtype.ext
    rw [Subgroup.coe_pow,Subgroup.coe_one]
    exact nilOrder hm hp _ (h (e x) hx)
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [(Subgroup.eq_bot_iff_forall _).mp q x hy,map_one]

lemma charp (K : Type) [Field K] [Finite K] : Nat.Prime (ringChar (AlgebraicClosure K)) := by
  haveI : CharP (AlgebraicClosure K) (ringChar K) := charP_of_injective_algebraMap' K _
  rw [ringChar.eq _ (ringChar K)]
  exact CharP.char_is_prime K _

variable {R A : Type} [CommRing R] [CommRing A] [HopfAlgebra R A] [Algebra R k]
lemma imageU (U : (Mat m A)ˣ) (h : law R U)
    (hg : Function.Surjective (aeval (pt U) : MvPolynomial (Z m) R →ₐ[R] A)) :
    ∃ (S : Subgroup (Mat m k)ˣ) (e : (Points R A k)ˣ ≃* S),
      (∀ x i, pt (e x).val i = x.val.ofConv (pt U i)) ∧
      ∀ y, y ∈ S ↔ ∀ f ∈ Ideal.map (MvPolynomial.map (algebraMap R k)) (rel R (pt U)), eval (pt y) f = 0 := by
  let F := (toMat U h k).comp (Units.coeHom (Points R A k))
  have hin : Function.Injective F := (injP U h k hg).comp Units.val_injective
  refine ⟨F.range,MonoidHom.ofInjective hin,fun x => evalAt U h k x.val,fun y => ?_⟩
  rw [←literal (pt U) hg]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val.ofConv,fun i => (evalAt U h k x.val i).symm⟩
  rintro ⟨x,hx⟩
  obtain ⟨u,hu⟩ := unitP k (WithConv.toConv x)
  refine ⟨u,ptInj fun i => ?_⟩
  change pt (toMat U h k u.val) i = _
  rw [evalAt,hu]
  exact hx i
end image


section mat
variable {ι D E : Type} [CommRing D] [CommRing E] [Algebra R D] (v : ι → A)
lemma integralCoords (hg : Function.Surjective (aeval v : MvPolynomial ι R →ₐ[R] A))
    (hi : Function.Injective (algebraMap R D)) (x : A →ₐ[R] D)
    (w : ι → R) (hw : ∀ i, algebraMap R D (w i) = x (v i)) :
    ∃ f : A →ₐ[R] R, ∀ a, x a = algebraMap R D (f a) := by
  have hx (p : MvPolynomial ι R) (hp : p ∈ rel R v) : aeval w p = 0 := by
    apply hi
    rw [map_zero]
    have q := compAe w (Algebra.ofId R D) p
    rw [show ((Algebra.ofId R D) ∘ w) = x ∘ v from funext hw,compAe,show aeval v p = 0 from hp,map_zero] at q
    exact q.symm
  obtain ⟨f,hf⟩ := liftGe v hg w hx
  refine ⟨f,?_⟩
  have eq : x = (Algebra.ofId R D).comp f := by
    rw [←AlgHom.range_eq_top,aeval_range] at hg
    apply AlgHom.ext_of_adjoin_eq_top hg
    rintro _ ⟨i,rfl⟩
    rw [AlgHom.comp_apply,hf];exact (hw i).symm
  exact DFunLike.congr_fun eq

lemma evMap (j : D →+* E) (x : A →ₐ[R] D) (p : MvPolynomial ι R) :
    j (x (aeval v p)) = eval (fun i => j (x (v i))) (MvPolynomial.map (j.comp (algebraMap R D)) p) := by
  rw [←compAe,eval_map]
  exact MvPolynomial.map_eval₂Hom (algebraMap R D) (x ∘ v) j p
end mat


end
end HopfD
open HopfD

set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4HyperspecialHopfMatrixModel : (by
  classical
  exact
    ∀ (D E : Type) [Field D] [Field E] (j : D →+* E)
      (O : ValuationSubring D) [IsDiscreteValuationRing O],
    let κ := IsLocalRing.ResidueField O
    let k := AlgebraicClosure κ
    let red := (algebraMap κ k).comp (IsLocalRing.residue O)
    letI : Algebra (↥O) k := red.toAlgebra
    letI : Algebra (↥O) D := O.subtype.toAlgebra
    let Z := fun m : ℕ => Bool × Fin m × Fin m
    let M := fun (m : ℕ) (C : Type) => Matrix (Fin m) (Fin m) C
    let pt := fun {C : Type} [CommRing C] {m : ℕ} (x : (M m C)ˣ) (i : Z m) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    ∀ (A : Type) [CommRing A] [HopfAlgebra (↥O) A],
    let P := WithConv (A →ₐ[O] k)
    let Q := WithConv (A →ₐ[O] D)
    HenselianLocalRing O → Finite κ → Algebra.Smooth (↥O) A → IsDomain A →
    IsDomain (TensorProduct (↥O) k A) →
    (∀ N : Subgroup Pˣ, N.Normal →
      (∀ x ∈ N, ∃ r : ℕ, x ^ (ringChar k ^ r) = 1) → N = ⊥) →
    ∀ (n : ℕ) (H : Subgroup (M n E)ˣ) (K' : Subgroup H) (e : H ≃* Q),
    let val := fun (x : H) (a : A) => (e x).ofConv a
    (∀ a : A, ∃ f : MvPolynomial (Z n) E,
      ∀ x : H, j (val x a) = MvPolynomial.eval (pt x.val) f) →
    (∀ i : Z n, ∃ (d : ℕ) (c : Fin d → E) (a : Fin d → A),
      ∀ x : H, pt x.val i = ∑ t, c t * j (val x (a t))) →
    (∀ x : H, x ∈ K' ↔ (∃ y : A →ₐ[O] O, ∀ a, val x a = O.subtype (y a))) →
    (∀ a : A, (∀ x : H, val x a = 0) → a = 0) ∧
    ∃ (m : ℕ) (U : (M m A)ˣ) (ρ : H →* (M m D)ˣ)
      (J : Ideal (MvPolynomial (Z m) O)) (R : Subgroup (M m k)ˣ),
    let fiber := Ideal.map (MvPolynomial.map red) J
    let emb := fun (x : H) (i : Z m) => j (pt (ρ x) i)
    let gen := (MvPolynomial.aeval (pt U) : MvPolynomial (Z m) O →ₐ[O] A)
    0 < m ∧ Function.Surjective gen ∧ J = RingHom.ker gen.toRingHom ∧
    (∀ (C : Type) [CommRing C] [Algebra (↥O) C],
      let ev := fun x : WithConv (A →ₐ[O] C) =>
        Matrix.of fun i h => x.ofConv (U.val i h)
      ev 1 = 1 ∧ ∀ x y, ev (x*y) = ev x * ev y) ∧
    (∀ x : H, ∀ i, pt (ρ x) i = val x (pt U i)) ∧
    (∃ u : Pˣ ≃* ↥R, ∀ x i, pt (u x).val i = x.val.ofConv (pt U i)) ∧
    (∀ i : Z m, ∃ f : MvPolynomial (Z n) E,
      ∀ x : H, emb x i = MvPolynomial.eval (pt x.val) f) ∧
    (∀ i : Z n, ∃ f : MvPolynomial (Z m) E,
      ∀ x : H, pt x.val i = MvPolynomial.eval (emb x) f) ∧
    (∀ f, f ∈ J ↔ ∀ x : H, MvPolynomial.eval₂ O.subtype (pt (ρ x)) f = 0) ∧
    fiber.IsPrime ∧
    (∀ y, y ∈ R ↔ ∀ f ∈ fiber, MvPolynomial.eval (pt y) f = 0) ∧
    (∀ N : Subgroup R, N.Normal → (∀ x ∈ N, (x.val.val - 1)^m = 0) → N = ⊥) ∧
    (∀ x : H, x ∈ K' ↔ ∀ i : Z m, pt (ρ x) i ∈ O)) := by
  classical
  intro D E _ _ j O _ κ k red Z M pt A _ _ P Q hh fk sa da dt np n H K e val ha hb hk
  letI : Algebra (↥O) k := red.toAlgebra
  letI : Algebra (↥O) D := O.subtype.toAlgebra
  let ε := Bialgebra.counitAlgHom (↥O) A
  have hi : Function.Injective (algebraMap (↥O) D) := fun _ _ h => Subtype.ext h
  have den (a : A) (h : ∀ x : H, val x a = 0) : a = 0 := by
    apply dense ε a
    intro f
    obtain ⟨x,hx⟩ := e.surjective (WithConv.toConv ((Algebra.ofId (↥O) D).comp f))
    have hu := h x
    unfold val at hu
    rw [hx] at hu
    apply hi
    rw [map_zero]
    exact hu
  haveI := freeHopf ε
  obtain ⟨m,U,pos,hg,law⟩ := findU (R:=↥O) (A:=A)
  let ρ := (toMat U law D).comp e.toMonoidHom
  obtain ⟨S,u,hu,hs⟩ := imageU (k:=k) U law hg
  let J := rel (↥O) (HopfD.pt U)
  have he (x : H) (i : Z m) : pt (ρ x) i = val x (pt U i) := evalAt U law D (e x) i
  refine ⟨den,m,U,ρ,J,S,pos,hg,rfl,law,he,⟨u,hu⟩,?_,?_,?_,
    fibPrime (HopfD.pt U) hg k,hs,noNormal pos (charp κ) S u np,?_⟩
  · intro i
    obtain ⟨f,hf⟩ := ha (pt U i)
    refine ⟨f,fun x => ?_⟩
    dsimp only
    rw [he,hf]
  · intro i
    obtain ⟨d,c,a,hc⟩ := hb i
    choose f hf using fun t => hg (a t)
    let map₀ := MvPolynomial.map (σ:=Z m) (j.comp O.subtype)
    refine ⟨∑ t, MvPolynomial.C (c t) * map₀ (f t), fun x => ?_⟩
    rw [hc,map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [map_mul,MvPolynomial.eval_C,←hf]
    apply congrArg (fun y => c t*y)
    refine (evMap (HopfD.pt U) j (e x).ofConv (f t)).trans ?_
    have eq : (fun i => j ((e x).ofConv (HopfD.pt U i))) = fun i => j (pt (ρ x) i) :=
      funext fun i => congrArg j (he x i).symm
    rw [eq];rfl
  · intro p
    have atx (x : H) : MvPolynomial.eval₂ O.subtype (pt (ρ x)) p =
        val x (MvPolynomial.aeval (pt U) p) := by
      rw [show pt (ρ x) = val x ∘ pt U from funext (he x)]
      exact compAe (HopfD.pt U) (e x).ofConv p
    simp only [atx]
    constructor
    · intro h x
      rw [show MvPolynomial.aeval (pt U) p = 0 from h]
      exact map_zero (e x).ofConv
    exact den _
  · intro x
    rw [hk]
    constructor
    · rintro ⟨y,hy⟩ i
      rw [he,hy]
      exact (y _).property
    intro h
    let w := fun i : Z m => (⟨pt (ρ x) i,h i⟩ : O)
    exact integralCoords (HopfD.pt U) hg hi (e x).ofConv w (he x)
