import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.UnitIndex
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.ModTwo

namespace X13
open NumberField Polynomial
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {θ i : 𝓞 K}

private def nameElt (θ : 𝓞 K) : Option (Fin 7) → 𝓞 K
  | none => 0
  | some n => θ ^ n.val

private theorem label_inj (hd : Module.finrank ℚ K = 6) (hi : i^2 = -1)
    (ht : θ^3+θ^2-2*θ-1+2*i*θ*(θ+1)=0) :
    Function.Injective (fun n => Ideal.Quotient.mk (J i) (nameElt θ n)) := by
  haveI := J_max hd hi ht
  letI : Field (𝓞 K ⧸ J i) := Ideal.Quotient.field _
  let q := Ideal.Quotient.mk (J i)
  have ht2 : (2 : 𝓞 K ⧸ J i) = 0 := by
    simpa only [map_ofNat] using (show q 2 = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (two_mem_J hi))
  have hc := cubic_map q ht2 ht
  have ho := cubic_order ht2 hc
  have hx : q θ ≠ 0 := by
    intro h
    rw [h] at hc
    norm_num at hc
  intro u v he
  change q (nameElt θ u) = q (nameElt θ v) at he
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some k =>
      simp only [nameElt, map_zero, map_pow] at he
      exact ((pow_ne_zero _ hx) he.symm).elim
  | some j =>
    cases v with
    | none =>
      simp only [nameElt, map_zero, map_pow] at he
      exact ((pow_ne_zero _ hx) he).elim
    | some k =>
      simp only [nameElt, map_pow] at he
      have hj : j.val ∈ Set.Iio (orderOf (q θ)) := by rw [ho]; exact j.isLt
      have hk : k.val ∈ Set.Iio (orderOf (q θ)) := by rw [ho]; exact k.isLt
      exact congrArg some (Fin.ext (pow_injOn_Iio_orderOf hj hk he))

private theorem class_eq_red (hd : Module.finrank ℚ K = 6) (hi : i^2 = -1)
    (ht : θ^3+θ^2-2*θ-1+2*i*θ*(θ+1)=0) (x y : (𝓞 K)ˣ)
    (h : (x : Units.modPow (𝓞 K) 2) = (y : Units.modPow (𝓞 K) 2)) :
    cell2 (x : 𝓞 K)^7 = cell2 (y : 𝓞 K)^7 := by
  obtain ⟨z,hz⟩ := QuotientGroup.eq.mp h
  change z^2 = x⁻¹*y at hz
  have hy : y = x*z^2 := by rw [hz, mul_inv_cancel_left]
  rw [hy, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
    mul_pow, ← pow_mul, show 2*7 = 14 by decide, unit_fourteen hd hi ht z, mul_one]

/-- The residue after taking seventh powers detects the square class of a unit. -/
theorem square_of_residue (hm : minpoly ℚ (θ : K) = F) (hd : Module.finrank ℚ K = 6)
    (hi : i^2 = -1) (ht : θ^3+θ^2-2*θ-1+2*i*θ*(θ+1)=0)
    (hl : ∀ n : ℕ, ∃ e : (𝓞 K)ˣ,
        cell2 (e : 𝓞 K)^7 = 1 + cell2 (1+i) * cell2 (θ^n))
    (ε : (𝓞 K)ˣ) (hε : cell2 (ε : 𝓞 K)^7 = 1) :
    ∃ b : (𝓞 K)ˣ, b^2 = ε := by
  classical
  choose g hg using hl
  let e : Option (Fin 7) → (𝓞 K)ˣ := fun n => n.elim 1 (fun a => g a.val)
  have he : ∀ n, cell2 (e n : 𝓞 K)^7 = 1 + cell2 (1+i)*cell2 (nameElt θ n) := by
    intro n
    cases n with
    | none => simp [e, nameElt]
    | some n => exact hg n.val
  let f : Option (Fin 7) → Units.modPow (𝓞 K) 2 := fun n => ↑(e n)
  have hinj : Function.Injective f := by
    intro m n h
    have heq := class_eq_red hd hi ht (e m) (e n) h
    rw [he, he] at heq
    exact label_inj hd hi ht (red2_cancel hi (add_left_cancel heq))
  haveI : Finite (Units.modPow (𝓞 K) 2) :=
    Nat.finite_of_card_ne_zero (by rw [sqIndex hm hd]; decide)
  letI : Fintype (Units.modPow (𝓞 K) 2) := Fintype.ofFinite _
  have hbij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    exact ⟨hinj, by rw [← Nat.card_eq_fintype_card (α := Units.modPow (𝓞 K) 2),
      sqIndex hm hd]; simp⟩
  obtain ⟨n,hn⟩ := hbij.2 (ε : Units.modPow (𝓞 K) 2)
  have hs : cell2 (e n : 𝓞 K)^7 = cell2 (e none : 𝓞 K)^7 := by
    rw [class_eq_red hd hi ht (e n) ε hn, hε]
    simp [e]
  rw [he, he] at hs
  have hnone : n = none := label_inj hd hi ht (red2_cancel hi (add_left_cancel hs))
  rw [hnone] at hn
  have hone : (ε : Units.modPow (𝓞 K) 2) = 1 := hn.symm
  exact (QuotientGroup.eq_one_iff ε).mp hone

end
end X13
