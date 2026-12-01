import Lib.Shimura.AbelianScheme.CMGeometricDivision

/-! # Congruence of the geometric actions at successive division levels -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace New.Variety

private theorem pow_apply_of_fixes_difference {A : Type} [AddCommGroup A] (f : AddMonoid.End A)
    (x : A) (h : f (f x - x) = f x - x) (n : ℕ) :
    (f ^ n) x = x + n • (f x - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change f ((f ^ n) x) = _
    rw [ih, map_add, map_nsmul, h, succ_nsmul]
    abel

/-- If an additive operator fixes all points killed by ℓ, a power of the
operator of ℓ-power degree fixes every point killed by any given power of ℓ. -/
theorem pow_fixes_primePower_torsion {A : Type} [AddCommGroup A] (f : AddMonoid.End A) (ℓ : ℕ)
    (h : ∀ x : A, ℓ • x = 0 → f x = x) (n : ℕ) :
    ∀ x : A, ℓ ^ (n+1) • x = 0 → (f ^ (ℓ ^ n)) x = x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro x hx
    let g := f ^ (ℓ ^ n)
    have diff : ℓ • (g x - x) = 0 := by
      rw [smul_sub, ← map_nsmul, sub_eq_zero]
      exact ih _ (by rwa [← mul_smul, ← pow_succ])
    have all (t : ℕ) : (f ^ t) (g x - x) = g x - x := by
      induction t with
      | zero => rfl
      | succ t ht =>
        rw [pow_succ']
        change f ((f ^ t) _) = _
        rw [ht, h _ diff]
    rw [pow_succ ℓ n, pow_mul, pow_apply_of_fixes_difference g x (all _) ℓ, diff, add_zero]

variable {K L O : Type} [Field K] [Field L] [Algebra K L] [CommRing O]
variable (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj O X]

private def pointGalois (g : Gal(L/K)) : AddMonoid.End (Over.mk (specMap (algebraMap K L)) ⟶ X) :=
  let t : Over.mk (specMap (algebraMap K L)) ⟶ Over.mk (specMap (algebraMap K L)) :=
    Over.homMk (specMap g.toRingHom) (ModelDescent.spMap_algHom_comp g.toAlgHom)
  { toFun := fun x ↦ t ≫ x, map_zero' := comp_zero _, map_add' := fun _ _ ↦ comp_add .. }

private theorem divisionGalois_pow_val (g : Gal(L/K)) (m t : ℕ)
    (x : divisionPoints (O := O) X L m) :
    ((divisionGalois X m g ^ t) x).1 = (pointGalois X g ^ t) x.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', pow_succ' (pointGalois X g)]
    exact congrArg (pointGalois X g) ih

/-- For the scheme action itself, fixing the first level supplies a
uniform prime-power exponent on each higher level. -/
theorem divisionGalois_pow_eq_one {g : Gal(L/K)} {ℓ : ℕ}
    (first : divisionGalois (O := O) X ℓ g = 1) (n : ℕ) :
    divisionGalois (O := O) X (ℓ ^ (n+1)) g ^ (ℓ ^ n) = 1 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [divisionGalois_pow_val]
  refine pow_fixes_primePower_torsion (pointGalois X g) ℓ ?_ n x.1 ?_
  · intro z hz
    let y : divisionPoints (O := O) X L ℓ := ⟨z, by
      change (ℓ : O) • z = 0
      rwa [Nat.cast_smul_eq_nsmul]⟩
    exact congrArg Subtype.val (LinearMap.congr_fun first y)
  · have hx : ((ℓ ^ (n+1) : ℕ) : O) • x.1 = 0 := x.property
    rwa [Nat.cast_smul_eq_nsmul] at hx

/-- Equality of two Galois actions at a multiple of the level implies
equality on the smaller division module. -/
theorem divisionGalois_eq_of_dvd {g h : Gal(L/K)} {m n : ℕ} (d : m ∣ n)
    (eqn : divisionGalois (O := O) X n g = divisionGalois X n h) :
    divisionGalois (O := O) X m g = divisionGalois X m h := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,ha⟩ := d
  have hx : (m : O) • x.1 = 0 := x.property
  let y : divisionPoints (O := O) X L n := ⟨x.1, by
    change (n : O) • x.1 = 0
    rw [ha, Nat.cast_mul, mul_comm, mul_smul, hx, smul_zero]⟩
  exact Subtype.ext (congrArg (fun z : divisionPoints (O := O) X L n ↦ z.1) (LinearMap.congr_fun eqn y))

end New.Variety
