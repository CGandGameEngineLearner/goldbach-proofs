module

public import EHP.IntervalRolle
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section

open Polynomial Set Real

namespace EHP

/-- A continuous phase traversing multiples of pi forces distinct roots.
No monotonicity of the phase is assumed. -/
theorem real_root_count_of_phase (p : ℝ[X]) (hp : p ≠ 0)
    (φ : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b))
    (hroot : ∀ x ∈ Icc a b, Real.sin (φ x)=0 → p.eval x=0) :
    φ a-φ b ≤ Real.pi*((realRootCountIn p (Icc a b):ℝ)+1) := by
  classical
  let S := Finset.Ioc ⌊φ b/Real.pi⌋ ⌊φ a/Real.pi⌋
  let R := p.roots.toFinset.filter (fun x => x ∈ Icc a b)
  have he (j : ℤ) (hj : j ∈ S) :
      ∃ x ∈ Icc a b, φ x=(j:ℝ)*Real.pi := by
    obtain ⟨hjlo,hjhi⟩ := Finset.mem_Ioc.mp hj
    have hlow : φ b/Real.pi < (j:ℝ) := Int.floor_lt.mp hjlo
    have hhigh : (j:ℝ) ≤ φ a/Real.pi := Int.le_floor.mp hjhi
    have hmem : (j:ℝ)*Real.pi ∈ Icc (φ b) (φ a) :=
      ⟨(div_lt_iff₀ Real.pi_pos).mp hlow |>.le,
        (le_div_iff₀ Real.pi_pos).mp hhigh⟩
    exact intermediate_value_Icc' hab hφ hmem
  choose f hfi hfv using he
  let g : S → R := fun j => ⟨f j j.property,by
    apply Finset.mem_filter.mpr
    refine ⟨?_,hfi j j.property⟩
    rw [Multiset.mem_toFinset,mem_roots hp,IsRoot]
    apply hroot _ (hfi j j.property)
    rw [hfv j j.property]
    exact Real.sin_int_mul_pi j⟩
  have hinj : Function.Injective g := by
    intro i j hij
    have hx : f i i.property=f j j.property := congrArg Subtype.val hij
    have hh : (i:ℝ)*Real.pi=(j:ℝ)*Real.pi :=
      (hfv i i.property).symm.trans ((congrArg φ hx).trans (hfv j j.property))
    apply Subtype.ext
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hh
  have hc : S.card ≤ realRootCountIn p (Icc a b) := by
    have hR : R.card = realRootCountIn p (Icc a b) := by
      unfold realRootCountIn
      congr 1
      ext x
      simp only [R,Finset.mem_filter]
    rw [← hR]
    exact Finset.card_le_card_of_injective (f:=g) hinj
  have hfloor : (⌊φ a/Real.pi⌋:ℝ)-(⌊φ b/Real.pi⌋:ℝ) ≤ (S.card:ℝ) := by
    have hh : ⌊φ a/Real.pi⌋-⌊φ b/Real.pi⌋ ≤
        ((⌊φ a/Real.pi⌋-⌊φ b/Real.pi⌋).toNat:ℤ) := by omega
    dsimp [S]
    rw [Int.card_Ioc]
    exact_mod_cast hh
  have hcR : (S.card:ℝ) ≤ realRootCountIn p (Icc a b) := by exact_mod_cast hc
  have hA := Int.lt_floor_add_one (φ a/Real.pi)
  have hB := Int.floor_le (φ b/Real.pi)
  have hratio : (φ a-φ b)/Real.pi ≤ (realRootCountIn p (Icc a b):ℝ)+1 := by
    rw [sub_div]
    linarith
  have hh := (div_le_iff₀ Real.pi_pos).mp hratio
  simpa only [mul_comm] using hh

end EHP
