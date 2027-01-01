import Conjectures.EdgePublic.FerroTrueOrbitDensity.Basic

/- SPDX-License-Identifier: Apache-2.0
   The fibre enumeration and invariant colouring argument adapt FSM.orbCount
   and FSM.colorCount from Conjectures.EdgePublic.FerroStripMaximumTail.
   We retain the field weights separately on every orbit.
-/
noncomputable section
namespace FTOD
open Function Equiv Fintype
open scoped Classical

def spinValue (b : Bool) : ℝ := if b then 1 / 2 else -1 / 2

variable {A : Type}

private theorem orbit_surj (σ : Perm A) : Surjective (FSM.orb σ) := by
  intro y
  obtain ⟨x,hx⟩ := y.property
  exact ⟨x,Subtype.ext hx⟩

variable [Fintype A]

def spinSum (u : A → Bool) : ℝ := ∑ x, spinValue (u x)

variable [DecidableEq A]

private theorem spin_orbit_factor (σ : Perm A) (h : ℝ) (y : Set.range (periodicOrbit σ)) :
    (∏ t : {r // FSM.orb σ r = y},
      (2 * Real.cosh (h * (minimalPeriod σ t.val : ℝ) / 2)) ^
        ((1:ℝ) / minimalPeriod σ t.val)) =
    ∑ b : Bool, Real.exp (h * ∑ _t : {r // FSM.orb σ r = y}, spinValue b) := by
  obtain ⟨x,rfl⟩ := orbit_surj σ y
  have hp := σ.injective.mem_periodicPts x
  have hn := minimalPeriod_pos_of_mem_periodicPts hp
  let e : Fin (minimalPeriod σ x) → {r // FSM.orb σ r = FSM.orb σ x} :=
    fun i => ⟨(σ : A → A)^[i.val] x, ((FSM.orbEq _ _ _).mpr ⟨_,rfl⟩).symm⟩
  have hi : Injective e := fun i j h => Fin.ext
    (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (congrArg Subtype.val h))
  have hu : Surjective e := by
    rintro ⟨r,hr⟩
    obtain ⟨i,rfl⟩ := (FSM.orbEq _ _ _).mp hr.symm
    exact ⟨⟨_,Nat.mod_lt i hn⟩,Subtype.ext iterate_mod_minimalPeriod_eq⟩
  let E := Equiv.ofBijective e ⟨hi,hu⟩
  rw [← E.prod_comp]
  change (∏ i : Fin (minimalPeriod σ x),
    (2 * Real.cosh (h * (minimalPeriod σ ((σ : A → A)^[i.val] x) : ℝ) / 2)) ^
      ((1:ℝ) / minimalPeriod σ ((σ : A → A)^[i.val] x))) = _
  simp only [minimalPeriod_apply_iterate hp,Finset.prod_const,Finset.card_univ,card_fin]
  rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),Real.rpow_one]
  simp only [Fintype.sum_bool, Finset.sum_const,Finset.card_univ,
    ← Fintype.card_congr E, card_fin, nsmul_eq_mul, Real.cosh_eq, spinValue]
  norm_num
  ring_nf


private theorem lift_sum (σ : Perm A) (g : (A → Bool) → ℝ)
    [Fintype (Set.range (periodicOrbit σ))] :
    (∑ f : Set.range (periodicOrbit σ) → Bool, g (f ∘ FSM.orb σ)) =
      ∑ u : A → Bool, if u ∘ σ = u then g u else 0 := by
  let e : (Set.range (periodicOrbit σ) → Bool) → {u : A → Bool // u ∘ σ = u} := fun f =>
    ⟨f ∘ FSM.orb σ,funext fun x => congrArg f ((FSM.orbEq _ _ _).mpr ⟨1,rfl⟩).symm⟩
  have hi : Injective e := by
    intro f g he
    funext y
    obtain ⟨x,rfl⟩ := orbit_surj σ y
    exact congrFun (congrArg Subtype.val he) x
  have hu : Surjective e := by
    rintro ⟨u,hu⟩
    choose r hr using orbit_surj σ
    refine ⟨fun y => u (r y),Subtype.ext (funext fun x => ?_)⟩
    change u (r (FSM.orb σ x)) = u x
    obtain ⟨i,hi⟩ := (FSM.orbEq _ _ _).mp (hr (FSM.orb σ x)).symm
    rw [← hi]
    clear hi
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',show ∀ z, u (σ z) = u z from congrFun hu,ih]
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p:=fun u : A → Bool => u ∘ σ = u)
    (fun u => by simp)]
  exact Fintype.sum_equiv (Equiv.ofBijective e ⟨hi,hu⟩) _ _ fun _ => rfl

theorem weight_color (h : ℝ) (σ : Perm A) :
    weight h σ =
      ∑ u : A → Bool, if u ∘ σ = u then Real.exp (h * spinSum u) else 0 := by
  let _ := Fintype.ofFinite (Set.range (periodicOrbit σ))
  rw [weight, ← Fintype.prod_fiberwise (FSM.orb σ),
    ← lift_sum σ (fun u => Real.exp (h * spinSum u))]
  simp_rw [spin_orbit_factor]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Real.exp_sum, ← Finset.mul_sum, spinSum,
    ← Fintype.sum_fiberwise (FSM.orb σ) (fun x => spinValue ((f ∘ FSM.orb σ) x))]
  refine congrArg (fun z => Real.exp (h * z)) ?_
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Function.comp_apply,t.property]

end FTOD

end

noncomputable section
namespace FTOD
open Matrix NormedSpace
open scoped Classical

def spinM (A : Type) [Fintype A] : FSM.Mat (A → Bool) := diagonal spinSum

def spinH (l : ℕ) (β : ℝ) : FSM.Mat (X l → Bool) :=
  (β / 2) • ∑ i, FSM.T (tau l i)

variable {A : Type} [Fintype A]

theorem spinSum_perm (u : A → Bool) (σ : Equiv.Perm A) :
    spinSum (u ∘ σ) = spinSum u :=
  Equiv.sum_comp σ (fun x => spinValue (u x))

variable [DecidableEq A]

theorem spin_commute (σ : Equiv.Perm A) : Commute (FSM.T σ) (spinM A) := by
  show FSM.T σ * spinM A = spinM A * FSM.T σ
  ext u v
  rw [spinM, mul_diagonal, diagonal_mul, FSM.T]
  by_cases h : v = u ∘ σ
  · rw [ite_eq_left h,one_mul,mul_one,h,spinSum_perm]
  · rw [ite_eq_right h, zero_mul,mul_zero]

theorem spin_sum_commute {I : Type} [Fintype I] (τ : I → Equiv.Perm A) (g : ℝ) :
    Commute (g • ∑ i, FSM.T (τ i)) (spinM A) := by
  exact (Commute.sum_left Finset.univ (fun i => FSM.T (τ i)) (spinM A)
    (fun i _ => spin_commute (τ i))).smul_left g

theorem spinH_commute (l : ℕ) (β : ℝ) : Commute (spinH l β) (spinM (X l)) :=
  spin_sum_commute (tau l) (β / 2)

theorem spin_exp_diag (A : Type) [Fintype A] [DecidableEq A] (h : ℝ) :
    exp (h • spinM A) = diagonal (fun u : A → Bool => Real.exp (h * spinSum u)) := by
  rw [spinM, ← diagonal_smul, exp_diagonal]
  congr 1
  funext u
  simp [Pi.coe_exp, Real.exp_eq_exp_ℝ]

theorem weight_trace (h : ℝ) (σ : Equiv.Perm A) :
    weight h σ = trace (exp (h • spinM A) * FSM.T σ) := by
  rw [weight_color, spin_exp_diag, FSM.trace_MT]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [diagonal_apply,spinSum_perm]

theorem part_trace (l : ℕ) (β h : ℝ) :
    part l β h = trace (exp (spinH l β) * exp (h • spinM (X l))) := by
  rw [trace_mul_comm, spinH, FSM.trace_exp, part, total, FSM.tot_eq]
  exact Finset.sum_congr rfl fun σ _ => by rw [weight_trace]

theorem part_trace_exp (l : ℕ) (β h : ℝ) :
    part l β h = trace (exp (spinH l β + h • spinM (X l))) := by
  rw [Matrix.exp_add_of_commute _ _ ((spinH_commute l β).smul_right h), part_trace]

theorem part_zero_trace (l : ℕ) (β : ℝ) :
    part l β 0 = trace (exp (spinH l β)) := by
  rw [part_trace_exp, zero_smul, add_zero]

end FTOD

end
