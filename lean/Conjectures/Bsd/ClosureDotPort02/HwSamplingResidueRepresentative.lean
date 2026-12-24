import Conjectures.Bsd.ClosureDotPort02.HwScalarNumDen
import Conjectures.Bsd.ClosureDotPort02.HwRowHtCompat

-- Actual inhomogeneous approximation via accepted CompleteApprox
-- b4ab314c02ea4da8e0e32a76ac35f219c2346e62, theorem at L2351.
-- This supplies the residue representative used in original
-- SQ/Sampling/Window 7e9837cfd86f3a1029e98af4835aa0d12b1dc362
-- (openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0)
-- with adelic cost instead of an integral-basis house bound.
noncomputable section

namespace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux

open Conjectures.Bsd.SeedPlace Real Filter

variable {K : Type} [Field K] [NumberField K]

theorem residue_representative (x : K) (hx : IsIntegral ℤ x)
    (N : ℕ) (hN : 0<N) :
    ∃ y : K, y ≠ 0 ∧ IsIntegral ℤ y ∧ IsIntegral ℤ ((y-x)/(N:K)) ∧
      ∀ σ : Arch K, ‖σ y‖ ≤ exp (adelicCost K+log (N:ℝ)) := by
  classical
  let a : Conjectures.Bsd.SeedPlace.Divisor K :=
    Divisor.arch (adelicCost K)+Divisor.prin (N:K)
  let b (v : Place K) : K := if v.abs (N:K) < 1 then x else 0
  have ha : adelicCost K ≤ a.deg := by
    rw [show a = Divisor.arch (adelicCost K) + Divisor.prin (N:K) from rfl,Divisor.deg_add,Divisor.deg_arch,Divisor.deg_prin,add_zero] <;> exact le_rfl
  have hb : ∀ᶠ v in cofinite, b v = 0 := by
    rw [cofinite_place,cofinite_finPlace]
    filter_upwards [cofinite_nat_unit hN.ne'] with p hp
    intro v
    simp [b,Place.fin_abs,map_natCast,hp]
  have hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w := by
    intro v w h
    simp [b,h]
  obtain ⟨y,hy,h⟩ := Conjectures.Goldbach.BsdClosurePlaceCompleteApprox a ha b hb hb'
  have hf (p : Nat.Primes) (v : FinEmb K p) :
      ‖v (y-x)‖ ≤ ‖(N:Cp p)‖ := by
    have hNp : 0 < ‖(N:Cp p)‖ :=
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hN.ne')
    have hNle : ‖(N:Cp p)‖ ≤ 1 := by
      rw [cp_norm_nat]
      simpa using Padic.norm_int_le_one (p := p.val) N
    have ha' : a (.fin ⟨p,v⟩) = log ‖(N:Cp p)‖ := by
      rw [show a = Divisor.arch (adelicCost K) + Divisor.prin (N:K) from rfl,Divisor.add_apply,Divisor.arch_fin,Divisor.prin_apply,Place.fin_abs,
        map_natCast,zero_add]
    have he := h (.fin ⟨p,v⟩)
    rw [ha',Real.exp_log hNp,Place.fin_abs] at he
    by_cases hl : ‖(N:Cp p)‖ < 1
    · simpa [b,Place.fin_abs,map_natCast,hl] using he
    · have hN1 : ‖(N:Cp p)‖ = 1 := le_antisymm hNle (le_of_not_gt hl)
      have hy' : ‖v y‖ ≤ 1 := by
        simpa [b,Place.fin_abs,map_natCast,hl,hN1] using he
      have hx' : ‖v x‖ ≤ 1 := finEmb_norm_le_one v (⟨x,hx⟩ : NumberField.RingOfIntegers K)
      rw [hN1,map_sub,sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le hy' (by simpa only [norm_neg] using hx'))
  have hd : IsIntegral ℤ ((y-x)/(N:K)) := by
    apply integral_of_fin
    intro p v
    rw [map_div₀,norm_div,map_natCast]
    have hp : 0 < ‖(N:Cp p)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hN.ne')
    apply (div_le_iff₀ hp).mpr
    simpa only [one_mul] using hf p v
  have hNK : (N:K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hI_N : IsIntegral ℤ (N:K) := by
    simpa only [map_natCast] using
      (isIntegral_algebraMap (R := ℤ) (A := K) (x := (N:ℤ)))
  have hey : y = x + (N:K)*((y-x)/(N:K)) := by
    field_simp [hNK] <;> ring
  have hI_y : IsIntegral ℤ y := by
    rw [hey]
    exact hx.add (hI_N.mul hd)
  refine ⟨y,hy,hI_y,hd,?_⟩
  intro σ
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast (show (1:ℕ) ≤ N from hN)
  have hba : b (.arch σ) = 0 := by
    simp [b,Place.arch_abs,map_natCast,Complex.norm_natCast,not_lt_of_ge hN1]
  have haa : a (.arch σ) = adelicCost K+log (N:ℝ) := by
    rw [show a = Divisor.arch (adelicCost K) + Divisor.prin (N:K) from rfl,Divisor.add_apply,Divisor.arch_arch,Divisor.prin_apply,Place.arch_abs,
      map_natCast,Complex.norm_natCast]
  have he := h (.arch σ)
  rwa [hba,sub_zero,haa,Place.arch_abs] at he

end Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux

namespace OAI.NumberTheory.RankCircuits.Square.RowCostCompat

open Real
variable {K : Type} [Field K] [NumberField K]

theorem residue_representative_house (x : K) (hx : IsIntegral ℤ x)
    (N : ℕ) (hN : 0<N) :
    ∃ y : K, y ≠ 0 ∧ IsIntegral ℤ y ∧ IsIntegral ℤ ((y-x)/(N:K)) ∧
      house y ≤ Conjectures.Bsd.SeedPlace.adelicCost K + log (N:ℝ) := by
  obtain ⟨y,hy,hi,hd,hh⟩ :=
    Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.residue_representative x hx N hN
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast (show (1:ℕ) ≤ N from hN)
  refine ⟨y,hy,hi,hd,house_le.mpr ⟨add_nonneg
    (Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.scalar_adelicCost_nonneg K)
    (log_nonneg hN1),hh⟩⟩

end OAI.NumberTheory.RankCircuits.Square.RowCostCompat
