import Mathlib

namespace BR
theorem exponent {I : Type} {n : ℕ} (x : Multiplicative (I →₀ ZMod n)) : x^n=1 := by
  apply Multiplicative.toAdd.injective
  change n • x.toAdd = 0
  ext i
  rw [Finsupp.smul_apply,Finsupp.zero_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem lift {k I : Type} [Field k] {n : ℕ} (z : I → kˣ) (hz : ∀ i, z i ^ n = 1) :
    ∃ χ : Multiplicative (I →₀ ZMod n) →* kˣ,
      ∀ i, χ (Multiplicative.ofAdd (Finsupp.single i (1 : ZMod n))) = z i := by
  let p : I → {f : ℤ →+ Additive kˣ // f n = 0} := fun i =>
    ⟨zmultiplesHom _ (Additive.ofMul (z i)), by
      apply Additive.toMul.injective
      change (z i) ^ (n : ℤ) = 1
      rw [zpow_natCast,hz]⟩
  let u := fun i => ZMod.lift n (p i)
  let d := Finsupp.liftAddHom u
  refine ⟨AddMonoidHom.toMultiplicative d,fun i => ?_⟩
  apply Additive.ofMul.injective
  change d (Finsupp.single i 1) = Additive.ofMul (z i)
  unfold d
  rw [Finsupp.liftAddHom_apply_single]
  unfold u
  rw [← Int.cast_one (R:=ZMod n), ZMod.lift_coe]
  change (1 : ℤ) • Additive.ofMul (z i) = _
  rw [one_zsmul]

theorem forward {I k D : Type} [Field k] [CommGroup D] {n : ℕ}
    (wt : FreeGroup I →* D) (χ : D →* kˣ) :
    let M := Matrix (Fin n) (Fin n) k
    ∀ (p : Mˣ) (a b : FreeGroup I →* Mˣ),
      (∀ i, p.val * (a (FreeGroup.of i)).val =
        (χ (wt (FreeGroup.of i)) : k) • ((b (FreeGroup.of i)).val * p.val)) →
      ∀ w : List (FreeGroup I), (w.map wt).prod = 1 →
        (w.map fun g => (a g).val.trace).prod = (w.map fun g => (b g).val.trace).prod := by
  intro M p a b h
  let f : FreeGroup I →* M :=
    { toFun := fun g => p.val * (a g).val * (p⁻¹).val
      map_one' := by simp
      map_mul' := by
        intro g h
        simp only [map_mul,Units.val_mul,mul_assoc]
        rw [← mul_assoc (p⁻¹).val p.val,Units.inv_mul,one_mul] }
  let t : FreeGroup I →* M :=
    { toFun := fun g => (χ (wt g) : k) • (b g).val
      map_one' := by simp
      map_mul' := by
        intro g h
        simp only [map_mul,Units.val_mul,mul_smul]
        rw [smul_mul_assoc,mul_smul_comm] }
  have eq : f = t := by
    apply FreeGroup.ext_hom
    intro i
    unfold f t
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [h, Matrix.smul_mul,mul_assoc,Units.mul_inv,mul_one]
  have tr (g : FreeGroup I) : (a g).val.trace = (χ (wt g) : k) * (b g).val.trace := by
    have hg : p.val * (a g).val * (p⁻¹).val = (χ (wt g) : k) • (b g).val :=
      DFunLike.congr_fun eq g
    have ht := congrArg Matrix.trace hg
    rwa [Matrix.trace_mul_cycle,Units.inv_mul,one_mul,Matrix.trace_smul,smul_eq_mul] at ht
  intro w hw
  have aux (l : List (FreeGroup I)) :
      (l.map fun g => (a g).val.trace).prod =
      (χ (l.map wt).prod : k) * (l.map fun g => (b g).val.trace).prod := by
    induction l with
    | nil => simp
    | cons g l ih =>
      simp only [List.map_cons,List.prod_cons,ih,map_mul,Units.val_mul]
      rw [tr g]
      ring
  rw [aux,hw,map_one,Units.val_one,one_mul]
end BR