import Conjectures.LanglandsBridges.Assembly.LiuV4.AdelicTransport
namespace LiuGlobalTransfer.Extension
open TMA EnvB
set_option maxHeartbeats 5000000
variable {F P I K : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {σ : G F →* Equiv.Perm I} {τ : G F →* Equiv.Perm K}
  {S : Set (MvPolynomial (ICv.Z I) ℤ)} {T : Set (MvPolynomial (ICv.Z K) ℤ)}
  {H : Subgroup (U I (B F))} {Q : Subgroup (U K (B F))}
  {E : P → Type} [∀ v, Field (E v)] (e : ∀ v, B F →+* E v)
def RatChart (d : G F → H) (σ : G F →* Equiv.Perm I)
    (j x : ∀ v, U I (E v)) :=
  ∃ y, fixM (fun g => (d g).val) σ y ∧
    ∀ v, (x v).val = (j v).val * (e v).mapMatrix y * (j v).inv

theorem ratChart_iff (hH : ∀ x, x ∈ H ↔ ICv.good S x) (d : G F → H)
    (j x : ∀ v, U I (E v)) (hj : ∀ v, ICv.good S (j v)) (hx : ∀ v, ICv.good S (x v)) :
    RatChart e d σ j x ↔ ∃ a : H, fixM (fun g => (d g).val) σ a.val.val ∧
      ∀ v, x v = j v * ICv.mp (e v) a.val * (j v)⁻¹ := by
  constructor
  · rintro ⟨y,hy,he⟩
    cases isEmpty_or_nonempty P with
    | inl h => exact ⟨1,fone _ _,fun v => isEmptyElim v⟩
    | inr h =>
      obtain ⟨v⟩ := h
      let z := (j v)⁻¹ * x v * j v
      have hz : z.val = (e v).mapMatrix y := by
        change (j v).inv * (x v).val * (j v).val = _
        rw [he,← mul_assoc,← mul_assoc,Units.inv_val,one_mul,mul_assoc,Units.inv_val,mul_one]
      have hu : IsUnit y := by
        rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
        apply (minv (e v) y _).1
        rw [← hz]
        exact ((Matrix.isUnit_iff_isUnit_det _).mp z.isUnit).ne_zero
      have hz' : ICv.mp (e v) hu.unit = z := Units.ext hz.symm
      let := (e v).toAlgebra
      obtain ⟨R,hr⟩ := ICv.groupE (e v) S H hH
      have hm : z ∈ R := R.mul_mem (R.mul_mem (R.inv_mem ((hr _).mpr (hj v))) ((hr _).mpr (hx v)))
        ((hr _).mpr (hj v))
      have ha : hu.unit ∈ H := (hH _).mpr (by
        intro f hf
        apply (e v).injective
        rw [ICv.evmap,hz',map_zero]
        exact (hr z).mp hm f hf)
      exact ⟨⟨hu.unit,ha⟩,hy,fun w => Units.ext (he w)⟩
  · rintro ⟨a,ha,he⟩
    exact ⟨a.val.val,ha,fun v => congrArg Units.val (he v)⟩
#print axioms ratChart_iff
end LiuGlobalTransfer.Extension
