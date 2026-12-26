import Conjectures.TriangleLogSaving.Oh04.Recovery

/-!
The linear map given by at most 170 cuts has a nonzero kernel on the
171 coordinates. A positive multiple of the balanced signal absorbs both
signs of a kernel element without destroying strict positivity.
-/
namespace OI
open OE Finset

namespace Dim
noncomputable section

private lemma sum_add (U : Finset ℕ) (m d : ℕ → ℝ) :
    lin U (m + d) = lin U m + lin U d := by
  simp only [lin,Pi.add_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> ring

private lemma sum_smul (U : Finset ℕ) (a : ℝ) (m : ℕ → ℝ) :
    lin U (a • m) = a * lin U m := by
  simp only [lin,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  split <;> ring

private def extend (x : D → ℝ) (i : ℕ) :=
  if h : i ∈ D then x ⟨i,h⟩ else 0

private def readings (S : Finset (Finset ℕ)) : (D → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun x U := lin U.val (extend x)
  map_add' x y := by
    funext U
    have h : extend (x+y) = extend x + extend y := by
      funext i
      simp only [extend,Pi.add_apply]
      split <;> simp
    change lin U.val (extend (x+y)) = _
    rw [h,sum_add]
    rfl
  map_smul' a x := by
    funext U
    have h : extend (a • x) = a • extend x := by
      funext i
      simp only [extend,Pi.smul_apply]
      split <;> simp
    change lin U.val (extend (a • x)) = _
    rw [h,sum_smul]
    rfl

lemma kernel {S : Finset (Finset ℕ)} (hs : S.card ≤ 170) :
    ∃ d : ℕ → ℝ, (∀ U ∈ S, lin U d = 0) ∧ ¬∀ i ∈ D, d i = 0 := by
  have hl : Module.finrank ℝ (S → ℝ) < Module.finrank ℝ (D → ℝ) := by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,Fintype.card_coe,D,card_range]
    omega
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := readings S) hl)
  have he := LinearMap.mem_ker.mp hx
  refine ⟨extend x,fun U hu => congrFun he ⟨U,hu⟩,fun h => hn ?_⟩
  funext i
  simpa only [extend,dite_eq_left i.property,Pi.zero_apply] using h i.val i.property

private lemma positive {w : ℕ → ℝ} (h : ∀ i ∈ D, 0 < w i) : ok w := by
  refine ⟨fun i hi => (h i hi).le,?_⟩
  rw [filter_true_of_mem h,D,card_range]
  decide

set_option maxRecDepth 8192 in
lemma contradiction {H F : Finset (Finset ℕ)} (h : Recover H)
    {d m : ℕ → ℝ} (hn : ¬∀ i ∈ D, d i = 0) (hp : ∀ i ∈ D, 0 < m i)
    (hz : ∀ R ∈ F, lin R m = 0) {E : Finset ℕ} (hE : E ∈ H)
    (ho : ∀ R ∈ H.erase E, R ∉ F → lin R d = 0) : False := by
  let c := (∑ i ∈ D, |d i| / m i) + 1
  have hc (i : ℕ) (hi : i ∈ D) : |d i| < c * m i := by
    rw [← div_lt_iff₀ (hp i hi)]
    exact lt_of_le_of_lt
      (Finset.single_le_sum (s := D) (f := fun j => |d j| / m j)
        (fun j hj => div_nonneg (abs_nonneg _) (hp j hj).le) hi)
      (lt_add_one _)
  let w := c • m + d
  let v := c • m + (-1:ℝ) • d
  have hw : ok w := positive fun i hi => by
    change 0 < c * m i + d i
    linarith only [(abs_lt.mp (hc i hi)).1]
  have hv : ok v := positive fun i hi => by
    change 0 < c * m i + (-1:ℝ) * d i
    linarith only [(abs_lt.mp (hc i hi)).2]
  have he : ∀ U ∈ H.erase E, (lin U w)^2 = (lin U v)^2 := by
    intro U hu
    unfold w v
    rw [sum_add,sum_add,sum_smul,sum_smul]
    by_cases hU : U ∈ F
    · rw [hz U hU]
      ring
    rw [ho U hu hU]
    ring
  apply hn
  intro i hi
  have e := h _ hE w v hw hv he i hi
  change c * m i + d i = c * m i + (-1:ℝ) * d i at e
  linarith

end
end Dim

theorem obstruction {H F S : Finset (Finset ℕ)} (h : Recover H)
    (hs : S.card ≤ 170) (_hf : F ⊆ H)
    (he : ∃ E ∈ H, ∀ R ∈ H.erase E, R ∉ F → ∀ d, (∀ T ∈ S, lin T d = 0) → lin R d = 0)
    (hm : ∃ m, (∀ i ∈ OE.D, 0 < m i) ∧ ∀ R ∈ F, lin R m = 0) : False := by
  obtain ⟨d,hd,hn⟩ := Dim.kernel hs
  obtain ⟨E,hE,he⟩ := he
  obtain ⟨m,hp,hz⟩ := hm
  exact Dim.contradiction h hn hp hz hE (fun R hr hF => he R hr hF d hd)

end OI
