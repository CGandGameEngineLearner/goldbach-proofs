import Mathlib
open MvPolynomial

namespace InverseChart

variable {K F : Type} [Field K] [Field F] [Algebra K F]

lemma fraction (A : Subalgebra K F) (h : ∀ w : F, w ∈ Subfield.closure (A : Set F)) :
    IsFractionRing A F := by
  apply IsFractionRing.of_field
  intro w
  obtain ⟨u,hu,v,hv,e⟩ := Subfield.mem_closure_iff.mp (h w)
  have le : Subring.closure (A:Set F) ≤ A.toSubring := Subring.closure_le.mpr (fun _ b => b)
  exact ⟨⟨u,le hu⟩,⟨v,le hv⟩,e.symm⟩

lemma root_integral (A : Subalgebra K F) {u y : F}
    (hy : y ∈ A) (he : (u-2)^4 = y*u) : IsIntegral A u := by
  let f : Polynomial A := (Polynomial.X-2)^4-Polynomial.C (⟨y,hy⟩ : A)*Polynomial.X
  have hf : f.Monic := by
    have m : Polynomial.Monic (Polynomial.X-2 : Polynomial A) := by
      simpa only [map_ofNat] using Polynomial.monic_X_sub_C (2:A)
    apply (m.pow 4).sub_of_left
    apply lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _)
    rw [Polynomial.degree_pow,show (Polynomial.X-2 : Polynomial A).degree = 1 by
      simpa only [map_ofNat] using Polynomial.degree_X_sub_C (2:A)]
    norm_num [nsmul_eq_mul]
  exact ⟨f,hf,by simpa [f,map_ofNat] using sub_eq_zero.mpr he⟩

lemma integral_mem (A : Subalgebra K F) {z : F} (hz : z ∈ A) : IsIntegral A z :=
  isIntegral_algebraMap (x:= (⟨z,hz⟩ : A))

lemma inv_integral [CharZero K] (A : Subalgebra K F) {u y : F}
    (hy : y ∈ A) (hu : u ≠ 0) (he : (u-2)^4 = y*u) : IsIntegral A u⁻¹ := by
  have i := root_integral A hy he
  have j := integral_mem A hy
  have k (n : ℕ) : IsIntegral A (n:F) := integral_mem A (A.natCast_mem n)
  let _ : CharZero F := ⟨fun a b h => Nat.cast_injective (R:=K)
    ((algebraMap K F).injective (by simpa using h))⟩
  have l : IsIntegral A (16:F)⁻¹ := integral_mem A (by
    simpa [map_ofNat] using A.algebraMap_mem ((16:K)⁻¹))
  rw [show u⁻¹ = (y-u^3+8*u^2-24*u+32)*(16:F)⁻¹ by
    field_simp;linear_combination he]
  exact (((((j.sub (i.pow 3)).add ((show IsIntegral A (8:F) by simpa using k 8).mul
    (i.pow 2))).sub ((show IsIntegral A (24:F) by simpa using k 24).mul i)).add
    (by simpa using k 32)).mul l)

lemma recover (t c x y : F) (e : t^4=y*(t+2))
    (a : t^2*(1+c*t)=x*(t+2)) (nz : t+2 ≠ 0) (ny : y ≠ 0) :
    (x^3-c^3*y^2-2*c*x*y)*t = c^2*y^2+x*y-2*x^3 := by
  have j : x*t^2=c*y*t+y := by
    apply mul_right_cancel₀ nz
    linear_combination (1+c*t)*e-t^2*a
  apply mul_left_cancel₀ ny
  linear_combination (x^2*t^2+c*x*y*t+c^2*y^2+x*y)*j - x^3*e

end InverseChart


namespace InverseChart
variable {K F I : Type} [Field K] [Field F] [Algebra K F]

theorem denominators (B : Subalgebra K F) (φ : MvPolynomial (Option I) K →+* F)
    (hφ : Function.Injective φ) (hmap : ∀ k : K, φ (C k)=algebraMap K F k)
    (hB : B = Algebra.adjoin K (insert (φ (X none))
      (insert (φ (X none))⁻¹ (Set.range fun j => φ (X (some j)))))) :
    ∀ a ∈ B, ∃ (n : ℕ) (p : MvPolynomial (Option I) K), a*φ (X none)^n=φ p := by
  have hu : φ (X none) ≠ 0 := fun h => prime_X.ne_zero (hφ (h.trans (map_zero φ).symm))
  rw [hB]
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a h =>
    rcases h with rfl|rfl|⟨j,rfl⟩
    · exact ⟨0,X none,by simp⟩
    · exact ⟨1,1,by simp [hu]⟩
    · exact ⟨0,X (some j),by simp⟩
  | algebraMap c => exact ⟨0,C c,by simp [hmap]⟩
  | add x y _ _ a b =>
    obtain ⟨n,p,hp⟩ := a
    obtain ⟨m,q,hq⟩ := b
    exact ⟨n+m,p*X none^m+q*X none^n,by
      rw [map_add,map_mul,map_mul,← hp,← hq,map_pow,map_pow,pow_add];ring⟩
  | mul x y _ _ a b =>
    obtain ⟨n,p,hp⟩ := a
    obtain ⟨m,q,hq⟩ := b
    exact ⟨n+m,p*q,by rw [map_mul,← hp,← hq,pow_add];ring⟩

lemma closed {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (φ : R →+* F) (inj : Function.Injective φ) (B : Subalgebra K F) (x : R) (nx : x ≠ 0)
    (inc : ∀ r, φ r ∈ B) (hinv : (φ x)⁻¹ ∈ B)
    (h : ∀ a ∈ B, ∃ (n : ℕ) (p : R), a*φ x^n=φ p) : IsIntegrallyClosed B := by
  let ψ := φ.codRestrict B.toSubring inc
  let _ := ψ.toAlgebra
  have u : IsUnit (algebraMap R B x) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨_,hinv⟩,Subtype.ext ?_⟩
    exact mul_inv_cancel₀ (fun e => nx (inj (e.trans (map_zero φ).symm)))
  let _ : IsLocalization.Away x B := IsLocalization.Away.mk x u (by
    intro b
    obtain ⟨n,r,hr⟩ := h b.val b.property
    exact ⟨n,r,Subtype.ext (by rw [Subalgebra.coe_mul,Subalgebra.coe_pow];exact hr)⟩)
    (fun a b e => ⟨0,by rw [inj (show φ a = φ b from congrArg Subtype.val e)]⟩)
  apply isIntegrallyClosed_of_isLocalization B (Submonoid.powers x)
  rintro _ ⟨n,rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n nx)

omit [Algebra K F] in
lemma test [CharZero K] (D : MvPolynomial (Option I) K)
    (k : ℕ) (e : eval (fun _ => 0) D = (k:K))
    (φ : MvPolynomial (Option I) K →+* F) (inj : Function.Injective φ)
    (x y : F)
    (hx : (φ (X none)-2)^2*(1+φ D*(φ (X none)-2))=x*φ (X none))
    (hy : (φ (X none)-2)^4=y*φ (X none)) :
    x^3-(φ D)^3*y^2-2*φ D*x*y ≠ 0 := by
  intro h
  let u : MvPolynomial (Option I) K := X none
  let a := (u-2)^2*(1+D*(u-2))
  let b := (u-2)^4
  have eq : a^3-D^3*b^2*u-2*D*a*b*u=0 := by
    apply inj
    simp only [a,b,u,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,map_zero,hx,hy]
    linear_combination φ (X none)^3*h
  have j := congrArg (eval (fun _ => (0:K))) eq
  have nz : 1+(k:K)*(0-2) ≠ 0 := by
    intro q
    have r : (1:K) = (k:K)*2 := by linear_combination q
    have : 1 = k*2 := by exact_mod_cast r
    omega
  simp only [a,b,u,map_sub,map_add,map_mul,map_pow,map_zero,map_one,map_ofNat,eval_X,e,
    mul_zero,sub_zero] at j
  exact pow_ne_zero 3 (mul_ne_zero (pow_ne_zero 2 (by norm_num)) nz) j

end InverseChart

open InverseChart

theorem Conjectures.CenterManuscripts.QuarticLaurentNormalization : (by
  classical
  exact ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (i e r : ℕ), r = 1 ∨ r = 2 → let inc := algebraMap (MvPolynomial (Option (Fin r)) K) (FractionRing (MvPolynomial (Option (Fin r)) K)); let u := inc (MvPolynomial.X none); let z := fun j : Fin r => inc (MvPolynomial.X (some j)); let t := u-2; let w := ∑ j, (z j)^2; let c := 73*(5*((i+((e+w)^2+e))^2+i)+3); let x := t^2*(1+c*t)/u; let y := t^4/u; let A := Algebra.adjoin K (insert x (insert y (Set.range z))); let B := Algebra.adjoin K (insert u (insert u⁻¹ (Set.range z))); A ≤ B ∧ IsFractionRing A (FractionRing (MvPolynomial (Option (Fin r)) K)) ∧ (∀ b : FractionRing (MvPolynomial (Option (Fin r)) K), IsIntegral A b ↔ b ∈ B)) := by
  intro K _ _ _ i e r _ inc u z t w c x y A B
  let R := MvPolynomial (Option (Fin r)) K
  let F := FractionRing R
  have inj : Function.Injective inc := IsFractionRing.injective _ _
  have hu : u ≠ 0 := fun h => prime_X.ne_zero (inj (h.trans (map_zero inc).symm))
  have ht : t ≠ 0 := by
    intro h
    have eq : X none = (2:R) := inj (by rw [map_ofNat]; exact sub_eq_zero.mp h)
    have j := congrArg (MvPolynomial.eval (fun _ => (0:K))) eq
    simp [map_ofNat] at j
  have ay : y ≠ 0 := div_ne_zero (pow_ne_zero 4 ht) hu
  have ax : x ∈ A := Algebra.subset_adjoin (Set.mem_insert _ _)
  have yz : y ∈ A := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have zz (j) : z j ∈ A := Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j,rfl⟩))
  have cc : c ∈ A := by
    have h : w ∈ A := A.sum_mem (fun j _ => A.pow_mem (zz j) 2)
    unfold c
    exact A.mul_mem (by simp) (A.add_mem (A.mul_mem (by simp) (A.add_mem
      (A.pow_mem (A.add_mem (A.natCast_mem _) (A.add_mem
        (A.pow_mem (A.add_mem (A.natCast_mem _) h) _) (A.natCast_mem _))) _) (A.natCast_mem _)))
        (by simp))
  have eq : (u-2)^4 = y*u := (div_mul_cancel₀ _ hu).symm
  have eqx : (u-2)^2*(1+c*(u-2)) = x*u := (div_mul_cancel₀ _ hu).symm
  have BU : u ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have BI : u⁻¹ ∈ B := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have bz (j) : z j ∈ B := Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j,rfl⟩))
  have mapC (k : K) : inc (C k) = algebraMap K F k :=
    (IsScalarTower.algebraMap_apply K R F k).symm
  have bm (p : R) : inc p ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C k => rw [mapC]; exact B.algebraMap_mem _
    | add f g a b => rw [map_add];exact B.add_mem a b
    | mul_X f j a =>
      rw [map_mul]
      apply B.mul_mem a
      cases j with
      | none => exact BU
      | some j => exact bz j
  have pC : ∃ p : R, inc p = c ∧ ∃ n : ℕ, eval (fun _ => 0) p = (n:K) := by
    let W : R := ∑ j : Fin r, X (some j)^2
    refine ⟨73*(5*((i+((e+W)^2+e))^2+i)+3),by simp [W,w,z,c,map_ofNat],
      73*(5*((i+((e+0)^2+e))^2+i)+3),?_⟩
    simp [W,map_ofNat]
  obtain ⟨p,hp,n,en⟩ := pC
  have le : A ≤ B := by
    apply Algebra.adjoin_le
    rintro a (rfl|rfl|⟨j,rfl⟩)
    · have bt : t ∈ B := B.sub_mem BU (by simp)
      have bc : c ∈ B := hp ▸ bm p
      exact B.mul_mem (B.mul_mem (B.pow_mem bt _) (B.add_mem B.one_mem (B.mul_mem bc bt))) BI
    · exact B.mul_mem (B.pow_mem (B.sub_mem BU (by simp)) _) BI
    · exact bz j
  have D : x^3-c^3*y^2-2*c*x*y ≠ 0 := by
    have h := test p n en inc inj x y (by rw [hp];exact eqx) eq
    rwa [hp] at h
  have v : t+2=u := sub_add_cancel _ _
  have h := recover t c x y (by rw [v];exact eq) (by rw [v];exact eqx) (by rwa [v]) ay
  let H := Subfield.closure (A:Set F)
  have ca : ∀ a ∈ A, a ∈ H := fun _ e => Subfield.subset_closure e
  have cx := ca x ax
  have cy := ca y yz
  have c' := ca c cc
  have two : (2:F) ∈ H := by simp
  have uH : u ∈ H := by
    rw [← v,show t = (c^2*y^2+x*y-2*x^3)/(x^3-c^3*y^2-2*c*x*y) from
      (eq_div_iff D).mpr ((mul_comm _ _).trans h)]
    apply H.add_mem _ two
    apply H.div_mem
    · exact H.sub_mem (H.add_mem (H.mul_mem (pow_mem c' _) (pow_mem cy _)) (H.mul_mem cx cy))
        (H.mul_mem two (pow_mem cx _))
    · exact H.sub_mem (H.sub_mem (pow_mem cx _) (H.mul_mem (pow_mem c' _) (pow_mem cy _)))
        (H.mul_mem (H.mul_mem (H.mul_mem two c') cx) cy)
  have ma (p : R) : inc p ∈ H := by
    induction p using MvPolynomial.induction_on with
    | C k => rw [mapC];exact ca _ (A.algebraMap_mem _)
    | add f g a b => rw [map_add];exact H.add_mem a b
    | mul_X f j a =>
      rw [map_mul]
      apply H.mul_mem a
      cases j with
      | none => exact uH
      | some j => exact ca _ (zz j)
  have fa : IsFractionRing A F := by
    apply fraction
    intro a
    obtain ⟨f,g,_,rfl⟩ := IsFractionRing.div_surjective R a
    exact H.div_mem (ma f) (ma g)
  have fb : IsFractionRing B F := by
    apply fraction
    intro a
    obtain ⟨f,g,_,rfl⟩ := IsFractionRing.div_surjective R a
    exact div_mem (Subfield.subset_closure (bm f)) (Subfield.subset_closure (bm g))
  have cl : IsIntegrallyClosed B := closed inc inj B (X none) prime_X.ne_zero bm BI
    (denominators B inc inj mapC rfl)
  refine ⟨le,fa,fun b => ⟨?_,?_⟩⟩
  · intro hi
    let _ := (Subalgebra.inclusion le).toRingHom.toAlgebra
    let _ : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨w,rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R:=B)).mp hi.tower_top
    exact w.property
  · intro hb
    induction hb using Algebra.adjoin_induction with
    | mem a h =>
      rcases h with rfl|rfl|⟨j,rfl⟩
      · exact root_integral A yz eq
      · exact inv_integral A yz hu eq
      · exact integral_mem A (zz j)
    | algebraMap k => exact integral_mem A (A.algebraMap_mem k)
    | add _ _ _ _ h k => exact h.add k
    | mul _ _ _ _ h k => exact h.mul k
