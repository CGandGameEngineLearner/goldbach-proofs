import Lib.GroupScheme.Raynaud.FiniteTorsionCharacters
import Lib.Shimura.AbelianScheme.TangentCoordinates

/-! # Evaluating the Cartier tower on infinitesimal points

The character on finite flat kernels gives a single natural character on
p-power torsion over *every* test algebra, including nonreduced algebras.
Over a base on which a power of p vanishes, the formal completion of a
smooth commutative group takes values in this torsion functor.
-/

noncomputable section

namespace New.Raynaud.CartierTorsionTower

open CategoryTheory AlgebraicGeometry New.Variety
open scoped TensorProduct

variable {K : Type} [Field K] {O : ValuationSubring K}
  {S : Type} [CommRing S] {A : Over (Spec (CommRingCat.of O))} [AddObj A] [ModuleObj S A]
  {p : ℕ} {Ψ : AddChar (specOver O K ⟶ A) K} (T : CartierTorsionTower (S := S) O A p Ψ)
  {C D : Type} [CommRing C] [Algebra O C] [CommRing D] [Algebra O D]

private theorem exists_level_map {n : ℕ} {x : specOver O C ⟶ A} (h : p ^ n • x = 0) :
    ∃ f : T.ring n →ₐ[O] C, specOver.map f ≫ T.inclusion n = x := by
  obtain ⟨i,hi⟩ := (T.kernel n).exists_comp_eq x (by
    rw [ModuleObj.comp_smul,Category.comp_id,← Nat.cast_pow,Nat.cast_smul_eq_nsmul]
    exact h)
  obtain ⟨f,rfl⟩ := specOver.map_bijective.surjective i
  exact ⟨f,hi⟩

/-- The value of the level-n character on a test-algebra point killed by pⁿ. -/
def valueAt {n : ℕ} (x : specOver O C ⟶ A) (h : p ^ n • x = 0) : C :=
  (T.exists_level_map h).choose (T.character n)

theorem valueAt_of_factor {n : ℕ} {x : specOver O C ⟶ A} (h : p ^ n • x = 0)
    (f : T.ring n →ₐ[O] C) (hf : specOver.map f ≫ T.inclusion n = x) :
    T.valueAt x h = f (T.character n) := by
  let := (T.kernel n).isClosedImmersion
  let := Over.mono_of_mono_left (T.inclusion n)
  have eq := (cancel_mono _).mp ((T.exists_level_map h).choose_spec.trans hf.symm)
  exact congrArg (fun g : T.ring n →ₐ[O] C ↦ g (T.character n)) (specOver.map_bijective.injective eq)

private theorem succ_kills {X : Type} [AddCommGroup X] {x : X} {n : ℕ} (h : p ^ n • x = 0) :
    p ^ (n+1) • x = 0 := by rw [pow_succ',mul_smul,h,smul_zero]

private theorem valueAt_succ {n : ℕ} (x : specOver O C ⟶ A) (h : p ^ n • x = 0) :
    T.valueAt x (succ_kills h) = T.valueAt x h := by
  obtain ⟨f,hf⟩ := T.exists_level_map h
  rw [T.valueAt_of_factor h f hf, T.valueAt_of_factor _ (f.comp (T.transition n))
    (by rw [← specOver.map_comp, Category.assoc,T.inclusion_comp,hf])]
  exact congrArg f (T.restriction n)

theorem valueAt_eq_of_le {n m : ℕ} (le : n ≤ m) (x : specOver O C ⟶ A)
    (h : p ^ n • x = 0) (k : p ^ m • x = 0) : T.valueAt x k = T.valueAt x h := by
  induction m, le using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
    have ht : p ^ (n+d) • x = 0 := by rw [pow_add,mul_comm,mul_smul,h,smul_zero]
    exact (T.valueAt_succ x ht).trans (ih ht)

/-- The same value on every level containing a point. -/
def value (x : specOver O C ⟶ A) (h : ∃ n : ℕ, p ^ n • x = 0) : C :=
  T.valueAt x h.choose_spec

theorem value_eq_at {x : specOver O C ⟶ A} {n : ℕ} (h : p ^ n • x = 0) :
    T.value x ⟨n,h⟩ = T.valueAt x h := by
  let ex : ∃ m : ℕ, p ^ m • x = 0 := ⟨n,h⟩
  rcases le_total n ex.choose with l | l
  · exact T.valueAt_eq_of_le l x h ex.choose_spec
  · exact (T.valueAt_eq_of_le l x ex.choose_spec h).symm

theorem map_value {x : specOver O C ⟶ A} (h : ∃ n : ℕ, p ^ n • x = 0) (f : C →ₐ[O] D) :
    f (T.value x h) = T.value (specOver.map f ≫ x)
      (h.imp fun n hn ↦ by rw [← comp_nsmul, hn, comp_zero]) := by
  obtain ⟨n,hn⟩ := h
  have hd : p ^ n • (specOver.map f ≫ x) = 0 := by rw [← comp_nsmul, hn, comp_zero]
  obtain ⟨g,hg⟩ := T.exists_level_map hn
  rw [T.value_eq_at hn,T.value_eq_at hd,T.valueAt_of_factor hn g hg,
    T.valueAt_of_factor hd (f.comp g) (by rw [← specOver.map_comp,Category.assoc,hg])]
  rfl

theorem valueAt_add {n : ℕ} {x z : specOver O C ⟶ A}
    (hx : p ^ n • x = 0) (hz : p ^ n • z = 0) :
    T.valueAt (x+z) (by rw [smul_add,hx,hz,zero_add]) = T.valueAt x hx * T.valueAt z hz := by
  let := T.group n
  let := T.additive n
  let := affineHopfAlgebra O (T.ring n)
  obtain ⟨f,hf⟩ := T.exists_level_map hx
  obtain ⟨g,hg⟩ := T.exists_level_map hz
  let e := affinePointEquiv O (T.ring n) C
  let a := e.symm (WithConv.toConv f)
  let b := e.symm (WithConv.toConv g)
  have fa : a.toAdd = specOver.map f := rfl
  have fb : b.toAdd = specOver.map g := rfl
  have ab := congrArg Multiplicative.toAdd (e.symm_apply_apply (a*b))
  rw [T.valueAt_of_factor hx f hf,T.valueAt_of_factor hz g hg,
    T.valueAt_of_factor _ (e (a*b)).ofConv (by
      rw [show specOver.map (e (a*b)).ofConv = a.toAdd + b.toAdd from ab,add_comp,fa,fb,hf,hg])]
  rw [map_mul,e.apply_symm_apply,e.apply_symm_apply]
  change ((WithConv.toConv f * WithConv.toConv g) (T.character n)) = _
  rw [AlgHom.convMul_apply]
  have eq : Coalgebra.comul (R := O) (T.character n) = T.character n ⊗ₜ[O] T.character n :=
    (T.groupLike n).2
  rw [eq,Algebra.TensorProduct.lift_tmul]

/-- Multiplication of character values on arbitrary p-power torsion points.
The two summands may first occur at different levels. -/
theorem value_add {x z : specOver O C ⟶ A} (hx : ∃ n : ℕ, p ^ n • x = 0)
    (hz : ∃ n : ℕ, p ^ n • z = 0) :
    ∃ h : ∃ n : ℕ, p ^ n • (x + z) = 0, T.value (x+z) h = T.value x hx * T.value z hz := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hz
  have ha : p ^ (n+m) • x = 0 := by rw [pow_add,mul_comm,mul_smul,hn,smul_zero]
  have hb : p ^ (n+m) • z = 0 := by rw [pow_add,mul_smul,hm,smul_zero]
  have hc : p ^ (n+m) • (x+z) = 0 := by rw [smul_add,ha,hb,zero_add]
  exact ⟨⟨_,hc⟩,by rw [T.value_eq_at hc,T.value_eq_at ha,T.value_eq_at hb,T.valueAt_add]⟩

/-- Square the infinitesimal ideal after multiplying by the characteristic.
This proof applies the actual Lie chart on the intervening square-zero
extension of test algebras. -/
private theorem reduction_square {g a : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    (hp : (p : C) ^ a = 0) (I : Ideal C) (x : specOver O C ⟶ A)
    (hx : specOver.map (Ideal.Quotient.mkₐ O I) ≫ x = 0) :
    specOver.map (Ideal.Quotient.mkₐ O (I*I)) ≫ (p ^ a • x) = 0 := by
  let t := Ideal.Quotient.factorₐ O (Ideal.mul_le_right (I := I) (J := I))
  let step := CommRingCat.ofHom t.toRingHom
  let : IsSqZeroExt step := by
    refine ⟨Ideal.Quotient.factor_surjective (Ideal.mul_le_right (I := I) (J := I)),fun {a b} ↦ ?_⟩
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk I a = 0 → Ideal.Quotient.mk I b = 0 → _
    intro ha hb
    exact (map_mul (Ideal.Quotient.mk (I*I)) a b).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp ha)
        (Ideal.Quotient.eq_zero_iff_mem.mp hb)))
  let y := specOver.map (Ideal.Quotient.mkₐ O (I*I)) ≫ x
  have red : specOver.map t ≫ y = 0 := by
    rw [show specOver.map t ≫ y = specOver.map (t.comp (Ideal.Quotient.mkₐ O (I*I))) ≫ x by
      rw [← specOver.map_comp,Category.assoc]]
    exact hx
  have inf : IsInfinitesimal step y := by
    obtain ⟨l,hl⟩ := (eq_zero_iff_factors_zero_section (f := specOver.map t ≫ y)).mp red
    exact eq_zero_iff_factors_zero_section.mpr ⟨l,hl⟩
  let := ValuationRing.isLocalRing O
  have vanish : p ^ a • y = 0 := inf.nsmul_eq_zero dim (s := 𝟙 _) (Over.homMk (specOver O (C ⧸ I*I)).hom (by simp)) (by
    simpa using congrArg (Ideal.Quotient.mk (I*I)) hp)
  simpa only [comp_nsmul, y] using vanish

/-- A point of a smooth group in a nilpotent neighbourhood of zero over a
p-nilpotent test algebra lies in some finite p-power torsion subgroup. -/
theorem exists_pow_kills_formalPoint {g a : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    (hp : (p : C) ^ a = 0) (I : Ideal C) (nil : IsNilpotent I) (x : specOver O C ⟶ A)
    (hx : specOver.map (Ideal.Quotient.mkₐ O I) ≫ x = 0) : ∃ n : ℕ, p ^ n • x = 0 := by
  obtain ⟨m,hm⟩ := nil
  have bound (n : ℕ) (J : Ideal C) (hJ : J ^ (2 ^ n) = 0) (y : specOver O C ⟶ A)
      (hy : specOver.map (Ideal.Quotient.mkₐ O J) ≫ y = 0) : ∃ k : ℕ, p ^ k • y = 0 := by
    induction n generalizing J y with
    | zero =>
      have e : J = ⊥ := by simpa using hJ
      subst J
      let back : C ⧸ (⊥ : Ideal C) →ₐ[O] C := Ideal.Quotient.liftₐ _ (AlgHom.id O C) (by simp)
      have eq : back.comp (Ideal.Quotient.mkₐ O (⊥ : Ideal C)) = AlgHom.id O C := by ext; rfl
      refine ⟨0,?_⟩
      simpa [← Category.assoc,specOver.map_comp,eq] using congrArg (specOver.map back ≫ ·) hy
    | succ n ih =>
      have nil' : (J*J) ^ (2 ^ n) = 0 := by rwa [← sq,← pow_mul,← pow_succ']
      obtain ⟨k,hk⟩ := ih (J*J) nil' _ (reduction_square dim hp J y hy)
      exact ⟨k+a,by rwa [pow_add,mul_smul]⟩
  exact bound m I (pow_eq_zero_of_le (Nat.lt_two_pow_self.le) hm) x hx

/-- Points in an infinitesimal neighbourhood of the identity. -/
def formalPoints (O : ValuationSubring K) (A : Over (Spec (CommRingCat.of O))) [AddObj A]
    {C : Type} [CommRing C] [Algebra O C] (I : Ideal C) : AddSubgroup (specOver O C ⟶ A) :=
  AddMonoidHom.ker
    { toFun := (specOver.map (Ideal.Quotient.mkₐ O I) ≫ ·)
      map_zero' := comp_zero _
      map_add' := fun _ _ ↦ comp_add .. }

/-- Restriction to the formal completion on p-nilpotent test algebras.
The finite-level characters give a multiplicative unit on every point of
this group. The value is independent of a choice of killing power. -/
def formalCharacter {g a : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    (hp : (p : C) ^ a = 0) (I : Ideal C) (nil : IsNilpotent I) :
    AddChar (formalPoints O A I) C where
  toFun x := T.value x.val (exists_pow_kills_formalPoint dim hp I nil x.val x.property)
  map_zero_eq_one' := by
    have h : p ^ 0 • (0 : specOver O C ⟶ A) = 0 := smul_zero _
    obtain ⟨f,hf⟩ := T.exists_level_map h
    have one : T.character 0 = 1 := by simpa using T.root 0
    change T.value (0 : specOver O C ⟶ A) _ = 1
    rw [T.value_eq_at h,T.valueAt_of_factor h f hf,one,map_one]
  map_add_eq_mul' x y := (T.value_add
    (exists_pow_kills_formalPoint dim hp I nil x.val x.property)
    (exists_pow_kills_formalPoint dim hp I nil y.val y.property)).choose_spec

/-- On an infinitesimal point of a finite kernel the formal character reads
the original coordinate function of that kernel, also in mixed
characteristic and over nonreduced rings. -/
theorem formalCharacter_of_factor {g a n : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    (hp : (p : C) ^ a = 0) {I : Ideal C} (nil : IsNilpotent I) (x : formalPoints O A I)
    (f : T.ring n →ₐ[O] C) (hf : specOver.map f ≫ T.inclusion n = x.val) :
    T.formalCharacter dim hp I nil x = f (T.character n) := by
  have killed : (p : S) ^ n • T.inclusion n = 0 := by simpa using (T.kernel n).comp_eq_zero
  have hx : p ^ n • x.val = 0 := by
    rw [← hf,← Nat.cast_smul_eq_nsmul S,Nat.cast_pow,← ModuleObj.comp_smul,killed,comp_zero]
  exact (T.value_eq_at hx).trans (T.valueAt_of_factor hx f hf)

/-- Pullback of the formal character, allowing different nilpotent ideals
and different characteristic exponents in the two test algebras. -/
theorem map_formalCharacter {g a b : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    (hc : (p : C) ^ a = 0) (hd : (p : D) ^ b = 0) {I : Ideal C} {J : Ideal D}
    (hI : IsNilpotent I) (hJ : IsNilpotent J) (f : C →ₐ[O] D)
    (x : formalPoints O A I) (y : formalPoints O A J) (hy : y.val = specOver.map f ≫ x.val) :
    f (T.formalCharacter dim hc I hI x) = T.formalCharacter dim hd J hJ y := by
  unfold formalCharacter
  change f (T.value x.val _) = T.value y.val _
  simpa only [hy] using T.map_value (exists_pow_kills_formalPoint dim hc I hI x.val x.property) f

end New.Raynaud.CartierTorsionTower
