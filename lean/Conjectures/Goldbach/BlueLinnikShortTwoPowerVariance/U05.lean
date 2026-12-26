import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U04
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SievePair
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger005 for the common LinnikFiveUnconditional environment.

/- SkewEnergy -/
section
namespace Linnik2.Skew
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open Filter Real
noncomputable section

/- Adapted from the last two estimates of BlueLinnikSubpowerTripleVariance.EnergyRange.
The factor V can now be longer than X^0.2857. -/
theorem free_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Q V H U : ℕ} {z : ℝ} {a : ℤ},
      3 ≤ X → Q ≤ X → 1 ≤ V → 256*V ≤ Q → 1 ≤ H → H ≤ U → U ≤ V →
      256 ≤ U → a ≠ 0 → a.natAbs ≤ X → (a.natAbs:ℝ)*(H:ℝ)^2 ≤ (U:ℝ)^2 →
      0 ≤ z → z ≤ 1 → price U H ≤ z^2*V →
      price U H*(U:ℝ)^2 ≤ z^2*Q*V → price U H * extra Q U V ≤ z^2*Q*V →
      (H:ℝ) ≤ z*U →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) →
        energy a Q V H U α ≤ C * (X:ℝ)^ε * z * Q * V * (U:ℝ)^2 := by
  obtain ⟨C,hC,hc⟩ := block_bound ε hε
  refine ⟨400*C, by positivity, ?_⟩
  intro X Q V H U z a hX hQX hV hQV hH hHU hUV hQU ha haX hsl hz hz' hz₁ hz₂ hz₄ hz₃ α hα
  have hh : H ≤ U := hHU
  have hu : 0 < (U:ℝ) := by exact_mod_cast hH.trans hh
  let B := max 1 ((a.natAbs:ℝ)*H/U)
  have hB : 1 ≤ B := le_max_left _ _
  have h₁ : (a.natAbs:ℝ)*H ≤ B*U := (div_le_iff₀ hu).mp (le_max_right _ _)
  have h₂ : B*H ≤ (U:ℝ) := by
    unfold B
    rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg H), one_mul]
    refine max_le (by exact_mod_cast hh) ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hu, mul_assoc, ← sq, ← sq]
    exact hsl
  have hb := hc hX hQX hV hQV hH hHU hUV hQU hB h₂ ha haX hz hz' hz₁ hz₂ hz₄ hz₃
  exact (remove_phase (lt_of_lt_of_le zero_lt_one hB) h₁ hb α hα).trans_eq (by ring)

theorem savings :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ {Q V H U g : ℕ} {a : ℤ},
      1 ≤ Q → 1 ≤ V → 1 ≤ H → 1 ≤ U → 1 ≤ g → U ≤ V →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5714:ℝ) →
      (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ) →
      (H:ℝ)*X ≤ 2*(X:ℝ)^(0.000001:ℝ)*Q*U*V*g →
      a ≠ 0 → a.natAbs ≤ X →
      (a.natAbs:ℝ)*((Q:ℝ)*V*g)^2 ≤ 16*(X:ℝ)^(1.9996:ℝ) →
      (U:ℝ)*(V:ℝ)^2*g ≤ 8*(X:ℝ)^(0.9998:ℝ) →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) →
      Dwork.Tau.Mean.energy a Q V H U α ≤
        C * (X:ℝ)^(-(0.00003:ℝ)) * Q * V * (U:ℝ)^2 := by
  obtain ⟨C,hC,hc⟩ := free_bound 0.00001 (by norm_num)
  refine ⟨C,hC,?_⟩
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, ht.eventually (eventually_ge_atTop
    (1000000*log 256))] with X hX hx'
  intro Q V H U g a hQ hV hH hU hg hUV hq hu hh ha haX hs hv α hα
  have hx : log 256 ≤ 0.000001 * log (X:ℝ) := by
    change 1000000 * log 256 ≤ log (X:ℝ) at hx'
    linarith
  have x₁ : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have x₀ := zero_lt_one.trans_le x₁
  have a₀ := Int.natAbs_pos.mpr ha
  obtain ⟨hqX,hQV,hQU,hhU,haH,hz,hz₁,hz₂,hz₄,hz₃⟩ :=
    mixed_range x₁ hx (by positivity) (by positivity) (by exact_mod_cast hH)
      (by positivity) (by exact_mod_cast hg) (by exact_mod_cast a₀) (by exact_mod_cast hUV)
      hq hu hh hs hv
  refine (hc hX (by exact_mod_cast hqX) hV (by exact_mod_cast hQV)
    hH (by exact_mod_cast hhU) hUV (by exact_mod_cast hQU) ha haX
    haH (by positivity) hz hz₁ hz₂ hz₄ hz₃ α hα).trans_eq ?_
  rw [mul_assoc C, ← Real.rpow_add x₀, show (0.00001:ℝ) + -0.00004 = -0.00003 by norm_num]

end
end Linnik2.Skew

end

/- SkewLines -/
section
namespace Linnik2.Skew
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
theorem unbalanced_lines :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {Q V U g : ℕ} {a : ℤ},
      1 ≤ Q → 1 ≤ V → 1 ≤ U → 1 ≤ g → U ≤ V →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5714:ℝ) →
      (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ) →
      a ≠ 0 → a.natAbs ≤ X →
      (a.natAbs:ℝ)*((Q:ℝ)*V*g)^2 ≤ 16*(X:ℝ)^(1.9996:ℝ) →
      (U:ℝ)*(V:ℝ)^2*g ≤ 8*(X:ℝ)^(0.9998:ℝ) →
      LinesBound a Q V (truncation X g Q V U) U
        (C * (X:ℝ)^(-(0.000015:ℝ)) * Q * V * U) := by
  obtain ⟨C,hC,hc⟩ := savings
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 1] with X h hX
  intro Q V U g a hQ hV hU hg hUV hq hu ha ha' hs hv
  let H := truncation X g Q V U
  have hx : (0:ℝ) < X := by positivity
  refine lines_of_energy (by positivity) ?_
  intro f hf
  by_cases hh : 1 ≤ H
  · have hsize : (H:ℝ)*X ≤ 2*(X:ℝ)^(0.000001:ℝ)*Q*U*V*g := by
      calc
        _ ≤ (X:ℝ)^(0.000001:ℝ)*Q*V*U*g := truncation_le hX
        _ ≤ 2*((X:ℝ)^(0.000001:ℝ)*Q*V*U*g) :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = _ := by ring
    rw [mul_pow, Real.sq_sqrt hC.le, sq ((X:ℝ)^(-(0.000015:ℝ))), ← Real.rpow_add hx,
      show -(0.000015:ℝ) + -0.000015 = -0.00003 by norm_num]
    exact h hQ hV hh hU hg hUV hq hu hsize ha ha' hs hv f hf
  · have hz : truncation X g Q V U = 0 := Nat.eq_zero_of_not_pos hh
    simp only [hz, energy, show Icc 1 0 = (∅:Finset ℕ) from by simp, sum_empty,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    positivity


end
end Linnik2.Skew

end

/- SkewBox -/
section
namespace Linnik2.Skew
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
private theorem quotient_shift {g : ℕ} {h : ℤ}
    (hg : 1 ≤ g) (hh : h ≠ 0)
    (hgh : (g:ℤ) ∣ h) :
    h/g ≠ 0 ∧ (h/g).natAbs ≤ h.natAbs := by
  have he := Int.mul_ediv_cancel' hgh
  have he' : h.natAbs = g * (h/g).natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs he.symm
  refine ⟨fun hz => hh (by rw [← he, hz, mul_zero]), ?_⟩
  exact_mod_cast (show (h/g).natAbs ≤ h.natAbs by rw [he']; exact Nat.le_mul_of_pos_left _ hg)

private theorem combine_real {X C D K : ℝ} (hX : 1 ≤ X) (hD : 1 ≤ D) :
    8*D + 264*C*X^(0.000001:ℝ)*(K*X^(-(0.000015:ℝ)))*X +
      264*C*X^(0.000001:ℝ)*(K*X^(-(0.000015:ℝ)))*X ≤
      (8*D + 528*C*K)*X^(0.999986:ℝ) := by
  have hp : 0 < X := by linarith
  have he : X^(0.000001:ℝ)*X^(-(0.000015:ℝ))*X = X^(0.999986:ℝ) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add_one hp.ne',
      show (0.000001:ℝ) + -0.000015 + 1 = 0.999986 by norm_num]
  have hh : 8*D ≤ 8*D*X^(0.999986:ℝ) := le_mul_of_one_le_right
    (by linarith) (Real.one_le_rpow hX (by norm_num))
  calc
    _ = 8*D + (528*C*K)*(X^(0.000001:ℝ)*X^(-(0.000015:ℝ))*X) := by ring
    _ ≤ _ := by rw [he, add_mul]; exact add_le_add_left hh _

private theorem triangle {x y z : ℂ} :
    ‖x‖ ≤ ‖x-y-z‖ + ‖y‖ + ‖z‖ := by
  calc
    _ = ‖(x-y-z)+y+z‖ := by congr 1; abel
    _ ≤ ‖(x-y-z)+y‖ + ‖z‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_left (norm_add_le _ _) _

theorem ordered_box (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {g Q V U : ℕ},
      h ≠ 0 → h.natAbs ≤ X → (g:ℤ) ∣ h →
      1 ≤ g → 1 ≤ Q → 1 ≤ V → 1 ≤ U → U ≤ V →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5714:ℝ) →
      (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ) →
      (h.natAbs:ℝ)*((Q:ℝ)*V*g)^2 ≤ 16*(X:ℝ)^(1.9996:ℝ) →
      (U:ℝ)*(V:ℝ)^2*g ≤ 8*(X:ℝ)^(0.9998:ℝ) →
      Blocked (err w X h) g Q V U (C * (X:ℝ)^(0.999986:ℝ)) := by
  obtain ⟨C,hC,hamp⟩ := amp_bound w
  obtain ⟨D,hD,herr⟩ := block_compare w
  obtain ⟨K,hK,hk⟩ := unbalanced_lines
  have hc : 0 < C := by linarith
  have hd : 0 < D := by linarith
  refine ⟨8*D + 528*C*K, by positivity, ?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X hlin hX
  intro h g Q V U hh hhs hgh hg hQ hV hU hUV hq hu hsl hv α β γ hα hβ hγ
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hs : |(h:ℝ)/X| ≤ 1 := by
    rw [abs_div,Nat.abs_cast,div_le_one (by positivity)]
    have he : |(h:ℝ)| = (h.natAbs:ℝ) := by
      rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs]
    exact he.le.trans (by exact_mod_cast hhs)
  obtain ⟨ha,han⟩ := quotient_shift hg hh hgh
  have hqsl : ((h/g).natAbs:ℝ)*((Q:ℝ)*V*g)^2 ≤ 16*(X:ℝ)^(1.9996:ℝ) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr han) (sq_nonneg _)).trans hsl
  have ep := hlin hQ hV hU hg hUV hq hu ha (han.trans hhs) hqsl hv
  have em := hlin hQ hV hU hg hUV hq hu (neg_ne_zero.mpr ha)
    (by simpa only [Int.natAbs_neg] using han.trans hhs)
    (by simpa only [Int.natAbs_neg] using hqsl) hv
  have ht : 1 ≤ (X:ℝ)^(0.000001:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hH := truncation_le (Q := Q) (V := V) (U := U) (g := g) hX
  obtain ⟨hf,hl⟩ := hamp _ hs
  have hpos := shell_tone_bound hg hQ hV hU ht hH (by positivity) ep
    α β γ hα hβ hγ hC _ hf hl
  have hneg := shell_tone_bound hg hQ hV hU ht hH (by positivity) em
    α β γ hα hβ hγ hC (fun t => amp w ((h:ℝ)/X) (-t)) (fun _ => hf _)
    (fun s t => by simpa only [neg_sub_neg, abs_sub_comm t s] using hl (-s) (-t))
  have hc' := herr hX hg hQ hV hU hgh (volume_bound hX hq hu hg) α β γ hα hβ hγ
  exact (triangle.trans (add_le_add (add_le_add hc' hpos) hneg)).trans (combine_real hx hD)

theorem swap_box {F : ℕ → ℕ → ℂ} {g Q V U : ℕ} {Y : ℝ}
    (h : Blocked F g Q U V Y) : Blocked F g Q V U Y := by
  intro α β γ hα hβ hγ
  refine le_trans (le_of_eq ?_) (h α γ β hα hγ hβ)
  congr 1
  unfold block
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  rw [mul_comm d b]
  ring


end
end Linnik2.Skew

end

/- SkewGcd -/
section
namespace Linnik2.Skew
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap
open Dwork.Tau.Recip
noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
def rect (F : ℕ → ℕ → ℂ) (L R S : ℕ) (α β γ : ℕ → ℂ) : ℂ :=
  ∑ q ∈ Icc 1 L, ∑ a ∈ Icc 1 R, ∑ l ∈ Icc 1 S,
    α q * β a * γ l * F q (a*l)

def RectBound (F : ℕ → ℕ → ℂ) (L R S : ℕ) (Y : ℝ) : Prop :=
  ∀ α β γ : ℕ → ℂ,
    (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
    ‖rect F L R S α β γ‖ ≤ Y
private def grid (L R S : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Icc 1 L ×ˢ (Icc 1 R ×ˢ Icc 1 S)

private def entries (L R S g t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((grid L R S).filter fun x => x.1.gcd (x.2.1*x.2.2) = g).filter fun x => g.gcd x.2.1 = t

private def reduced (L R S g t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (grid (L/g) (R/t) (S/(g/t))).filter (fun x =>
    x.2.1.Coprime x.1 ∧ x.2.2.Coprime x.1 ∧ x.2.1.Coprime (g/t))

private def rebuild (g t : ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (g*x.1,t*x.2.1,(g/t)*x.2.2)

private theorem mem_entries {q a l L R S g t : ℕ} :
    (q,a,l) ∈ entries L R S g t ↔
      ((1 ≤ q ∧ q ≤ L) ∧ (1 ≤ a ∧ a ≤ R) ∧ (1 ≤ l ∧ l ≤ S)) ∧
      q.gcd (a*l) = g ∧ g.gcd a = t := by
  simp only [entries, grid, mem_filter, mem_product, mem_Icc, and_assoc]

private theorem mem_reduced {c d b L R S g t : ℕ} :
    (c,d,b) ∈ reduced L R S g t ↔
      ((1 ≤ c ∧ c ≤ L/g) ∧ (1 ≤ d ∧ d ≤ R/t) ∧ (1 ≤ b ∧ b ≤ S/(g/t))) ∧
      d.Coprime c ∧ b.Coprime c ∧ d.Coprime (g/t) := by
  simp only [reduced, grid, mem_filter, mem_product, mem_Icc]

private theorem scaled_range (k m N : ℕ) (hk : 0 < k) :
    (1 ≤ k*m ∧ k*m ≤ N) ↔ (1 ≤ m ∧ m ≤ N/k) := by
  rw [Nat.le_div_iff_mul_le hk, mul_comm m k]
  exact and_congr (show 0 < k*m ↔ 0 < m from
    ⟨fun he => Nat.pos_of_mul_pos_left he, fun he => Nat.mul_pos hk he⟩) Iff.rfl

private theorem factor_one {k : ℕ} (hk : 0 < k) (m : ℕ) :
    k*m = k ↔ m = 1 := by
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hk (h.trans (Nat.mul_one k).symm),
    fun h => by rw [h,mul_one]⟩

private theorem rebuild_product {g t : ℕ} (ht : t ∣ g) (d b : ℕ) :
    t*d*((g/t)*b) = g*(d*b) := by
  calc
    _ = (t*(g/t))*(d*b) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' ht]

private theorem rebuild_mem {L R S g t : ℕ} (hg : 0 < g) (ht : t ∈ g.divisors)
    (c d b : ℕ) : rebuild g t (c,d,b) ∈ entries L R S g t ↔ (c,d,b) ∈ reduced L R S g t := by
  have ht0 := Nat.pos_of_mem_divisors ht
  have ht1 := Nat.dvd_of_mem_divisors ht
  have hs0 : 0 < g/t := Nat.div_pos (Nat.le_of_dvd hg ht1) ht0
  have hgc : Nat.gcd (g*c) (t*d*((g/t)*b)) = g ↔ d.Coprime c ∧ b.Coprime c := by
    rw [rebuild_product ht1, Nat.gcd_mul_left, factor_one hg, Nat.gcd_comm]
    exact Nat.coprime_mul_iff_left
  have hgt : Nat.gcd g (t*d) = t ↔ d.Coprime (g/t) := by
    have he : (t*d).gcd g = t * d.gcd (g/t) := by
      rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' ht1]
    rw [Nat.gcd_comm, he, factor_one ht0]
  change (g*c,t*d,(g/t)*b) ∈ entries L R S g t ↔ _
  rw [mem_entries, mem_reduced, scaled_range g c L hg, scaled_range t d R ht0,
    scaled_range (g/t) b S hs0, hgc, hgt]
  exact and_congr Iff.rfl and_assoc

private theorem rebuild_inj {g t : ℕ} (hg : 0 < g) (ht : t ∈ g.divisors) :
    Function.Injective (rebuild g t) := by
  have ht0 := Nat.pos_of_mem_divisors ht
  have hs0 : 0 < g/t := Nat.div_pos (Nat.le_of_dvd hg (Nat.dvd_of_mem_divisors ht)) ht0
  rintro ⟨c,d,b⟩ ⟨c',d',b'⟩ he
  simp only [rebuild, Prod.mk.injEq] at he ⊢
  exact ⟨Nat.eq_of_mul_eq_mul_left hg he.1, Nat.eq_of_mul_eq_mul_left ht0 he.2.1,
    Nat.eq_of_mul_eq_mul_left hs0 he.2.2⟩

private theorem rebuild_surj {L R S g t : ℕ} (hg : 0 < g) (ht : t ∈ g.divisors)
    (x : ℕ × ℕ × ℕ) (hx : x ∈ entries L R S g t) :
    ∃ y, ∃ _ : y ∈ reduced L R S g t, rebuild g t y = x := by
  rcases x with ⟨q,a,l⟩
  obtain ⟨_, hga, hgt⟩ := mem_entries.mp hx
  have hgq : g ∣ q := hga ▸ Nat.gcd_dvd_left q (a*l)
  have hgal : g ∣ a*l := hga ▸ Nat.gcd_dvd_right q (a*l)
  have hta : t ∣ a := hgt ▸ Nat.gcd_dvd_right g a
  have htg := Nat.dvd_of_mem_divisors ht
  have hco : (g/t).Coprime (a/t) := by
    simpa only [hgt] using Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left a hg)
  have hsl : g/t ∣ l := by
    apply hco.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_mem_divisors ht)
    rw [Nat.mul_div_cancel' htg, ← mul_assoc, Nat.mul_div_cancel' hta]
    exact hgal
  have he : rebuild g t (q/g,a/t,l/(g/t)) = (q,a,l) := by
    simp only [rebuild,Nat.mul_div_cancel' hgq,Nat.mul_div_cancel' hta,Nat.mul_div_cancel' hsl]
  refine ⟨_, (rebuild_mem hg ht _ _ _).mp ?_, he⟩
  rwa [he]

private theorem rebuild_sum {L R S g t : ℕ} (hg : 0 < g) (ht : t ∈ g.divisors)
    (f : ℕ × ℕ × ℕ → ℂ) :
    ∑ x ∈ entries L R S g t, f x = ∑ y ∈ reduced L R S g t, f (rebuild g t y) := by
  symm
  exact sum_bij (fun y _ => rebuild g t y)
    (fun ⟨c,d,b⟩ hy => (rebuild_mem hg ht c d b).mpr hy)
    (fun _ _ _ _ he => rebuild_inj hg ht he) (rebuild_surj hg ht) (fun _ _ => rfl)

private def rawTerm (F : ℕ → ℕ → ℂ) (α β γ : ℕ → ℂ) (x : ℕ × ℕ × ℕ) : ℂ :=
  α x.1 * β x.2.1 * γ x.2.2 * F x.1 (x.2.1 * x.2.2)

private theorem units_zero (m n : ℕ) :
    Recip.units m 0 n = (Icc 1 n).filter (fun i => i.Coprime m) := by
  ext i
  simp only [Recip.units, mem_filter, mem_Icc, mem_Ioc]
  rfl

private theorem rebuild_cut {L R S g t : ℕ} (hg : 0 < g) (ht : t ∈ g.divisors)
    (F : ℕ → ℕ → ℂ) (α β γ : ℕ → ℂ) :
    ∑ x ∈ entries L R S g t, rawTerm F α β γ x =
      cut F g (L/g) (R/t) (S/(g/t)) (fun c => α (g*c))
        (fun d => if d.Coprime (g/t) then β (t*d) else 0) (fun b => γ ((g/t)*b)) := by
  rw [rebuild_sum hg ht, reduced, sum_filter]
  simp only [grid, sum_product, rebuild, cut, units_zero, sum_filter, rawTerm,
    rebuild_product (Nat.dvd_of_mem_divisors ht)]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  by_cases hd : d.Coprime c
  · rw [ite_eq_left hd]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b.Coprime c
    · rw [ite_eq_left hb]
      by_cases hs : d.Coprime (g/t)
      · rw [ite_eq_left hs, ite_eq_left (And.intro hd (And.intro hb hs))]
      · rw [ite_eq_right hs, ite_eq_right (fun he => hs he.2.2), mul_zero, zero_mul, zero_mul]
    · rw [ite_eq_right hb, ite_eq_right (fun he => hb he.2.1)]
  · simp [hd]

private theorem partition_sum {ι : Type} (s : Finset ι) (r : Finset ℕ)
    (g : ι → ℕ) (f : ι → ℂ) (hs : ∀ x ∈ s, g x ∉ r → f x = 0) :
    ∑ x ∈ s, f x = ∑ i ∈ r, ∑ x ∈ s.filter (fun x => g x = i), f x := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_ite_eq]
  split
  · rfl
  · exact hs x hx ‹_›

private theorem total_split {F : ℕ → ℕ → ℂ} {h : ℤ} (hh : h ≠ 0)
    (hz : ∀ q v : ℕ, 1 ≤ q → 1 ≤ v → ¬ (q.gcd v : ℤ) ∣ h → F q v = 0)
    (L R S : ℕ) (α β γ : ℕ → ℂ) :
    rect F L R S α β γ = ∑ g ∈ h.natAbs.divisors, ∑ t ∈ g.divisors,
      ∑ x ∈ entries L R S g t, rawTerm F α β γ x := by
  have he : rect F L R S α β γ = ∑ x ∈ grid L R S, rawTerm F α β γ x := by
    simp only [grid, rect, sum_product, rawTerm]
  rw [he]
  refine (partition_sum _ h.natAbs.divisors (fun x => x.1.gcd (x.2.1*x.2.2)) _ ?_).trans ?_
  · rintro ⟨q,a,l⟩ hx hbad
    simp only [grid,mem_product,mem_Icc] at hx
    have hnd : ¬ (q.gcd (a*l) : ℤ) ∣ h := by
      intro hd
      exact hbad (Nat.mem_divisors.mpr
        ⟨by simpa using Int.natAbs_dvd_natAbs.mpr hd, Int.natAbs_ne_zero.mpr hh⟩)
    simp only [rawTerm, hz q (a*l) hx.1.1 (Nat.mul_pos hx.2.1.1 hx.2.2.1) hnd, mul_zero]
  · refine sum_congr rfl fun g hg => ?_
    exact partition_sum _ g.divisors (fun x : ℕ × ℕ × ℕ => g.gcd x.2.1) _ fun x _ hbad =>
      False.elim (hbad (Nat.mem_divisors.mpr
        ⟨Nat.gcd_dvd_left _ _, (Nat.pos_of_mem_divisors hg).ne'⟩))

theorem gcd_rect {F : ℕ → ℕ → ℂ} {h : ℤ} {L R S : ℕ} {Y : ℝ}
    (hh : h ≠ 0) (hy : 0 ≤ Y)
    (hz : ∀ q v : ℕ, 1 ≤ q → 1 ≤ v → ¬ (q.gcd v : ℤ) ∣ h → F q v = 0)
    (hb : ∀ g ∈ h.natAbs.divisors, ∀ t ∈ g.divisors,
      CutBound F g (L/g) (R/t) (S/(g/t)) Y) :
    RectBound F L R S ((h.natAbs.divisors.card:ℝ)^2 * Y) := by
  intro α β γ hα hβ hγ
  rw [total_split hh hz]
  have hsub (g : ℕ) (hg : g ∈ h.natAbs.divisors) :
      ‖∑ t ∈ g.divisors, ∑ x ∈ entries L R S g t, rawTerm F α β γ x‖ ≤
        (h.natAbs.divisors.card:ℝ) * Y := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _t ∈ g.divisors, Y := by
        refine sum_le_sum fun t ht => ?_
        rw [rebuild_cut (Nat.pos_of_mem_divisors hg) ht]
        apply hb g hg t ht
        · exact fun _ => hα _
        · intro d
          split
          · exact hβ _
          · simp
        · exact fun _ => hγ _
      _ = (g.divisors.card:ℝ)*Y := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (Nat.divisors_subset_of_dvd (Int.natAbs_ne_zero.mpr hh)
          (Nat.dvd_of_mem_divisors hg)))) hy
  refine (norm_sum_le _ _).trans ((sum_le_sum hsub).trans ?_)
  rw [sum_const,nsmul_eq_mul,sq,mul_assoc]

end
end Linnik2.Skew

end

/- FlatSeed -/
section
namespace Linnik2.Skew.UnitHeight
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
noncomputable section

/-- Use the geometric overlap estimate at height one, with the zero mode retained.
The constant is uniform over the nonzero frequency multiplier a. -/
theorem first_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X H U : ℕ} {a : ℤ}, U ≤ X → 1 ≤ H → H ≤ U → a ≠ 0 →
      ∀ (α : ℕ → ℕ → ℂ), (∀ k l, ‖α k l‖ ≤ 1) →
      (∑ r ∈ rows U, (dot r (seed r (fullTrig a U H α r) β₀)
        (seed r (fullTrig a U H α r) β₀)).re) ≤
        C * (X:ℝ)^ε * 1 * (U:ℝ)^4 * (H:ℝ)^2 := by
  obtain ⟨K,hK,hk⟩ := dot_seed_bound
  obtain ⟨M,hM,hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow (ε/4) (by positivity)
  refine ⟨K * (2*M^2),by positivity,?_⟩
  intro X H U a hUX hH hHU ha α hα
  have hU := hH.trans hHU
  have hu : (1:ℝ) ≤ X := by exact_mod_cast hU.trans hUX
  let D := M * (X:ℝ)^(ε/2)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hM (Real.one_le_rpow hu (by positivity))
  have hd (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ U^2) : (n.divisors.card:ℝ) ≤ D := by
    refine (hτ n hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hm : (n:ℝ) ≤ (X:ℝ)^2 := by exact_mod_cast hn'.trans (Nat.pow_le_pow_left hUX 2)
    refine (Real.rpow_le_rpow (by positivity) hm (by positivity : 0 ≤ ε/4)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    congr 1
    push_cast
    ring
  let s := insert 0 (ns a U H)
  have he := (Collisions.moments ha hU hHU hα hD hd s).2.1
  have hb (r : ℕ) (hr : r ∈ rows U) :
      (dot r (seed r (fullTrig a U H α r) β₀) (seed r (fullTrig a U H α r) β₀)).re ≤
        K*(U:ℝ)^2 * ∑ n ∈ s, ‖cSum a U H α r n‖^2 := by
    obtain ⟨hp,hl⟩ := mem_Icc.mp (mem_filter.mp hr).1
    refine (hk r hp β₀_good _ (trig_continuous s _).measurable ⟨_,trig_bound _ _⟩).trans ?_
    rw [trig_parseval]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hl) hK.le) (by positivity)
  refine (sum_le_sum hb).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  unfold D
  have hp : (X:ℝ)^ε = ((X:ℝ)^(ε/2))^2 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  rw [hp]
  ring


end
end Linnik2.Skew.UnitHeight

end

/- FlatIndex -/
section
namespace Linnik2.Skew.UnitHeight
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
noncomputable section

variable {r m : ℕ}

abbrev Sheets (r m : ℕ) := (Γ r) ⧸ ((Γ (r*m)).subgroupOf (Γ r))

private def coord (m : ℕ) (g : Γ r) : ZMod m × ZMod m :=
  (g.val 0 0, (g.val 1 0 / (r:ℤ) : ℤ))

private theorem same {g h : Γ r} (hr : 0 < r) (hh : coord m g = coord m h) :
    (g : Sheets r m) = (h : Sheets r m) := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_Γ]
  have hx := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp
    (show (g.val 0 0 : ZMod m) = (h.val 0 0 : ZMod m) from congrArg Prod.fst hh)
  have hy := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp
    (show ((g.val 1 0 / (r:ℤ) : ℤ) : ZMod m) = ((h.val 1 0 / (r:ℤ) : ℤ) : ZMod m)
      from congrArg Prod.snd hh)
  obtain ⟨c,hc⟩ := mem_Γ.mp g.property
  obtain ⟨d,hd⟩ := mem_Γ.mp h.property
  rw [hc,hd,Int.mul_ediv_cancel_left _ (by positivity : (r:ℤ) ≠ 0),
    Int.mul_ediv_cancel_left _ (by positivity : (r:ℤ) ≠ 0)] at hy
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  change ((↑(r*m):ℤ)) ∣ ((g.val⁻¹ : SLZ).val * h.val.val) 1 0
  rw [(Matrix.two_mul_expl _ _).2.2.1, Matrix.SpecialLinearGroup.SL2_inv_expl]
  change (↑(r*m):ℤ) ∣ -g.val 1 0 * h.val 0 0 + g.val 0 0 * h.val 1 0
  refine ⟨g.val 0 0 * v - c*u,?_⟩
  rw [hc,hd,show h.val 0 0 = _ from (sub_eq_iff_eq_add.mp hu),
    show d = _ from sub_eq_iff_eq_add.mp hv,Nat.cast_mul]
  ring

theorem sheet_count (hr : 0 < r) (hm : 0 < m) :
    ∃ _ : Fintype (Sheets r m), Fintype.card (Sheets r m) ≤ m^2 := by
  let : NeZero m := ⟨hm.ne'⟩
  let f : Sheets r m → ZMod m × ZMod m := fun x => coord m x.out
  have hf : Function.Injective f := by
    intro x y he
    have h : (x.out : Sheets r m) = (y.out : Sheets r m) := same hr he
    exact (Quotient.out_eq' x).symm.trans (h.trans (Quotient.out_eq' y))
  let := Fintype.ofInjective f hf
  exact ⟨this,by simpa [ZMod.card,pow_two] using Fintype.card_le_of_injective _ hf⟩

theorem embed_level (r m : ℕ) : Γ (r*m) ≤ Γ r := by
  intro x hx
  rw [mem_Γ] at hx ⊢
  exact dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) hx

def upper (r m : ℕ) := Subgroup.inclusion (embed_level r m)

def unpack (x : Sheets r m × Γ (r*m)) : Γ r := x.1.out * upper r m x.2

theorem unpack_bijective (r m : ℕ) :
    Function.Bijective (unpack (r:=r) (m:=m)) := by
  have hs (x : Sheets r m) (y : Γ (r*m)) : (unpack (x,y) : Sheets r m) = x :=
    (QuotientGroup.mk_mul_of_mem x.out
      (show upper r m y ∈ (Γ (r*m)).subgroupOf (Γ r) from y.property)).trans
      (Quotient.out_eq' x)
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩ he
    obtain rfl : x = y := (hs x a).symm.trans ((congrArg QuotientGroup.mk he).trans (hs y b))
    have h : upper r m a = upper r m b := mul_left_cancel he
    exact Prod.ext rfl (Subtype.ext (congrArg (fun g : Γ r => g.val) h))
  · intro g
    let x : Sheets r m := g
    have hg : x.out⁻¹ * g ∈ (Γ (r*m)).subgroupOf (Γ r) :=
      QuotientGroup.eq.mp (Quotient.out_eq' x)
    refine ⟨(x,⟨(x.out⁻¹*g).val,hg⟩),?_⟩
    change x.out*(x.out⁻¹*g) = g
    exact mul_inv_cancel_left _ _


end
end Linnik2.Skew.UnitHeight

end

/- FlatTrace -/
section
namespace Linnik2.Skew.UnitHeight
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
noncomputable section

open scoped ComplexConjugate

variable {r m : ℕ} {F G : Point → ℂ}

private theorem sum_test {ι : Type} (s : Finset ι) (f : ι → Point → ℂ)
    (hf : ∀ i, MatTest (f i)) (hF : MatTest F) :
    MatTest (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [one_mul, sub_self, sum_empty] using hF.sub_mul hF 1
  | @insert i s hi ih =>
    simpa only [sum_insert hi, neg_one_mul, sub_neg_eq_add] using (hf i).sub_mul ih (-1)

variable [Fintype (Sheets r m)]

def liftTest (r m : ℕ) [Fintype (Sheets r m)] (F : Point → ℂ) (w : Point) : ℂ :=
  ∑ x : Sheets r m, F (act (realSL x.out.val) w)

theorem lift_test (hF : MatTest F) : MatTest (liftTest r m F) :=
  sum_test univ (fun x : Sheets r m => F ∘ act (realSL x.out.val))
    (fun _ => hF.translate _) hF

private theorem orbit_lift (hF : MatTest F) (hG : MatTest G) :
    ∀ᵐ w ∂μ, G w ≠ 0 → orbit (r*m) (liftTest r m F) w = orbit r F w := by
  have hall : ∀ᵐ w ∂μ, ∀ y : Γ (r*m), ∀ x : Sheets r m,
      act (realSL (unpack (x,y)).val) w =
        act (realSL x.out.val) (act (realSL y.val) w) := by
    refine ae_all_iff.mpr fun y => ae_all_iff.mpr fun x => ?_
    change ∀ᵐ w ∂μ, act (realSL (x.out.val * y.val)) w = _
    rw [map_mul]
    exact act_mul_ae _ _
  obtain ⟨s,hs⟩ := hG.overlap r hF
  filter_upwards [hall] with w hw
  intro hg
  let f := fun z : Γ r => F (act (realSL z.val) w)
  have hf : Summable f := summable_of_ne_finset_zero (s:=s)
    (fun z hz => by_contra fun h => hz (hs w hg z h))
  let e : Γ (r*m) × Sheets r m ≃ Γ r :=
    (Equiv.prodComm _ _).trans (Equiv.ofBijective _ (unpack_bijective r m))
  have he : Summable (fun z => f (e z)) := hf.comp_injective e.injective
  change _ = ∑' z, f z
  rw [← e.tsum_eq f, he.tsum_prod]
  apply tsum_congr
  intro y
  rw [tsum_fintype]
  refine sum_congr rfl fun x _ => ?_
  change _ = F (act (realSL (unpack (x,y)).val) w)
  rw [hw y x]

theorem dot_lift (hF : MatTest F) (hG : MatTest G) :
    dot (r*m) G (liftTest r m F) = dot r G F := by
  apply integral_congr_ae
  filter_upwards [orbit_lift (r:=r) (m:=m) hF hG] with w hw
  by_cases h : G w = 0
  · simp [h]
  · rw [hw h]


end
end Linnik2.Skew.UnitHeight

end

/- FlatLift -/
section
namespace Linnik2.Skew.UnitHeight
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
noncomputable section

open scoped ComplexConjugate
variable {r m : ℕ} {F : Point → ℂ}

private theorem dot_trans (hF : MatTest F) (x : Γ r) :
    dot r (F ∘ act (realSL x.val)) F = dot r F F := by
  unfold dot
  rw [← integral_act (hF.integrable_dot r hF) (realSL x.val)]
  apply integral_congr_ae
  filter_upwards [orbit_act_ae r F x] with w hw
  rw [hw]
  rfl

private theorem dot_sum [Fintype (Sheets r m)] (hF : MatTest F) :
    dot r (liftTest r m F) F = Fintype.card (Sheets r m) * dot r F F := by
  unfold dot liftTest
  simp_rw [sum_mul]
  rw [integral_finsetSum _ fun i _ => (hF.translate (realSL i.out.val)).integrable_dot r hF]
  change (∑ i : Sheets r m, dot r (F ∘ act (realSL i.out.val)) F) = _
  simp_rw [dot_trans hF]
  rw [sum_const,card_univ,nsmul_eq_mul]
  rfl

theorem lift_bound (hr : 0 < r) (hm : 0 < m) (hF : MatTest F) :
    (dot r F F).re ≤ (m:ℝ)^2 * (dot (r*m) F F).re := by
  obtain ⟨inst,hc⟩ := sheet_count hr hm
  have hL := lift_test (r:=r) (m:=m) hF
  have h := hF.norm_dot_sq_le (r*m) hL
  rw [dot_lift hF hF,dot_lift hF hL, dot_sum hF,Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero] at h
  have h1 := hF.dot_nonneg r
  have h2 := hF.dot_nonneg (r*m)
  rcases h1.eq_or_lt with he|hp
  · rw [← he]
    exact mul_nonneg (sq_nonneg _) h2
  refine le_of_mul_le_mul_right ?_ hp
  calc
    _ = (dot r F F).re ^ 2 := (sq _).symm
    _ ≤ ‖dot r F F‖ ^ 2 := pow_le_pow_left₀ h1 (Complex.re_le_norm _) _
    _ ≤ _ := h
    _ = (Fintype.card (Sheets r m) : ℝ) * (dot (r*m) F F).re * (dot r F F).re := by ring
    _ ≤ _ := by gcongr; exact_mod_cast hc


end
end Linnik2.Skew.UnitHeight

end

/- FlatRows -/
section
namespace Linnik2.Skew.UnitHeight
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
noncomputable section

variable {U V Q : ℕ}

theorem lift_parameter (hU : 0 < U) (hV : 0 < V) (hQ : U^2*V < Q)
    (hQV : 4*Q ≤ V^3) :
    ∃ w : ℕ, 0 < w ∧ U*w ≤ V ∧ Q ≤ (U*w)^2*V ∧ (U*w)^2*V ≤ 4*Q := by
  have hp : 0 < Q := by omega
  have hex : ∃ w, Q ≤ (U*w)^2*V := by
    refine ⟨Q,?_⟩
    have ht : Q ≤ U*Q := Nat.le_mul_of_pos_left _ hU
    exact (ht.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans (Nat.le_mul_of_pos_right _ hV)
  let w := Nat.find hex
  have hw : Q ≤ (U*w)^2*V := Nat.find_spec hex
  have hw0 : 0 < w := Nat.pos_of_ne_zero (by intro h; simp [h,hp.ne'] at hw)
  have hw1 : 1 < w := lt_of_le_of_ne hw0 (by intro h; rw [← h,mul_one] at hw; omega)
  have hb : (U*w)^2*V ≤ 4*Q := by
    have hx : (U*(w-1))^2*V < Q :=
      lt_of_not_ge (Nat.find_min hex (show w-1 < w by omega))
    calc
      _ ≤ (U*(2*(w-1)))^2*V := by gcongr; omega
      _ = 4*((U*(w-1))^2*V) := by ring
      _ ≤ _ := by gcongr
  refine ⟨w,hw0,?_,hw,hb⟩
  by_contra! hn
  have : V^2*V < (U*w)^2*V := by gcongr
  exact (not_lt_of_ge (hb.trans hQV)) (by simpa [pow_succ] using this)

theorem rows_lift {F : Point → ℂ} (hF : ChartTest F) {w : ℕ} (hw : 0 < w) :
    (∑ r ∈ rows U, (dot r F F).re) ≤ (w:ℝ)^4 * ∑ r ∈ rows (U*w), (dot r F F).re := by
  have hin : Set.InjOn (fun r : ℕ => r*w^2) ↑(rows U) := by
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < w^2) h
  have hsub : (rows U).image (fun r => r*w^2) ⊆ rows (U*w) := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨ht,hs⟩ := mem_filter.mp hr
    obtain ⟨ha,hb⟩ := mem_Icc.mp ht
    rw [rows,mem_filter,mem_Icc,mul_pow,← mul_assoc]
    exact ⟨⟨by exact Nat.mul_pos ha (pow_pos hw _),Nat.mul_le_mul_right _ hb⟩,Nat.mul_le_mul_right _ hs⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => dot_nonneg r hF))
      (by positivity : 0 ≤ (w:ℝ)^4))
  rw [sum_image hin,mul_sum]
  refine sum_le_sum fun r hr => ?_
  have h := lift_bound (mem_Icc.mp (mem_filter.mp hr).1).1 (by positivity : 0 < w^2) hF.mat
  rw [Nat.cast_pow,← pow_mul] at h
  exact h


end
end Linnik2.Skew.UnitHeight

end

/- FlatSecond -/
section
namespace Linnik2.Skew.UnitHeight
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
noncomputable section

def spread (Q U V : ℝ) : ℝ :=
  if Q ≤ U^2*V then Q else Q * (Q / (U^2*V))^2

theorem second_bound (ε : ℝ) (hε : 0 < ε) :
  ∃ K : ℝ, 0 < K ∧ ∀ {Q V U : ℕ} {B:ℝ},
    1 ≤ V → 256 * V ≤ Q → 256 ≤ U → U ≤ V → 4*Q ≤ V^3 → 1 ≤ B → B ≤ Q →
    (∑ r ∈ rows U, (dot r (seed ((Q:ℝ)^2/B) (fc ((Q:ℝ)/(4*V))) β₀)
      (seed ((Q:ℝ)^2/B) (fc ((Q:ℝ)/(4*V))) β₀)).re) ≤
    K * (Q:ℝ)^ε * ((Q:ℝ)*V/B) * ((U:ℝ)^2 + spread Q U V) := by
  obtain ⟨C,hC,hc⟩ := second_energy ε hε
  refine ⟨80*C,by positivity,?_⟩
  intro Q V U B hV hQV hU hUV hcube hB hBQ
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hQ : 0 < (Q:ℝ) := hb.trans_le hBQ
  unfold spread
  split
  next h =>
    refine (hc hV hQV (by omega : 1 ≤ U) hUV (by exact_mod_cast h) hB hBQ).trans ?_
    gcongr
    linarith
  next h =>
    have hx : U^2 * V < Q := by exact_mod_cast not_le.mp h
    obtain ⟨w,hw,hwv,hqw,hwp⟩ := lift_parameter (by omega : 0 < U) hV hx hcube
    have hv : (1:ℝ) ≤ V := by exact_mod_cast hV
    have hm : 32 ≤ (Q:ℝ)/(4*V) := by
      apply (le_div_iff₀ (by positivity : (0:ℝ) < 4*V)).mpr
      linarith only [show (256:ℝ)*V ≤ Q by exact_mod_cast hQV,hv]
    have ht : 1 ≤ (Q:ℝ)^2/B := by
      rw [le_div_iff₀ hb]
      nlinarith only [hB,hBQ]
    have hh := chart_fc hm ht β₀_good
    have hs := hc hV hQV (Nat.mul_pos (by omega : 0 < U) hw) hwv hqw hB hBQ
    refine (rows_lift hh hw).trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
    have hi : ((U:ℝ)*w)^2*V ≤ 4*Q := by exact_mod_cast hwp
    have hr : (w:ℝ)^2 ≤ 4*((Q:ℝ)/((U:ℝ)^2*V)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (U:ℝ)^2*V)]
      linarith only [hi]
    have hl : ((U:ℝ)*w)^2 + Q ≤ 5*Q := by
      linarith only [hi,le_mul_of_one_le_right (sq_nonneg ((U:ℝ)*w)) hv]
    rw [Nat.cast_mul,show (w:ℝ)^4 = ((w:ℝ)^2)^2 by ring]
    calc
      _ ≤ (4*((Q:ℝ)/((U:ℝ)^2*V)))^2 *
          (C * (Q:ℝ)^ε * ((Q:ℝ)*V/B) * (5*Q)) := by gcongr
      _ = 80*C * (Q:ℝ)^ε * ((Q:ℝ)*V/B) * (Q * ((Q:ℝ)/((U:ℝ)^2*V))^2) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (sq_nonneg _)


end
end Linnik2.Skew.UnitHeight

end

/- FlatBlock -/
section
namespace Linnik2.Skew.UnitHeight
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory
noncomputable section

/- The Fricke pairing and pole term are from
BlueLinnikSubpowerTripleVariance.EnergyRange. Both self-energies have changed. -/
private theorem paired_sq {Q B M : ℝ} {U : ℕ} (hQ : 0 < Q) (hB : 0 < B)
    (hM : 32 ≤ M) (hU : 256 ≤ U^2) (s : Finset ℤ) (b : ℕ → ℤ → ℂ) :
    let F := fun r : ℕ => seed (r * B) (trig s (b r)) β₀
    let G := seed (Q^2/B) (fc M) β₀
    0 ≤ (∑ r ∈ rows U, (dot r G G).re) ∧
    (∑ r ∈ rows U, ‖scaledCross r Q B (trig s (b r)) (fc M)‖)^2 ≤
      (∑ r ∈ rows U, (dot r (F r) (F r)).re) * ∑ r ∈ rows U, (dot r G G).re := by
  have hf : Measurable (fc M) := Complex.measurable_ofReal.comp (f_measurable M)
  have hb (x : ℝ) : ‖fc M x‖ ≤ 2 := by
    rw [fc, Complex.norm_real, Real.norm_eq_abs]
    exact f_bound (by linarith) x
  have hp : Function.Periodic (fc M) 1 := fun x => congrArg Complex.ofReal (f_periodic M x)
  have hG := chartTest_seed (T := Q^2/B) (by positivity) β₀_good hf ⟨2,hb⟩
  have hF (r : ℕ) (hr : r ∈ rows U) :
      ChartTest (seed (r*B) (trig s (b r)) β₀) := by
    have hr₀ := (mem_Icc.mp (mem_filter.mp hr).1).1
    exact chartTest_seed (by positivity) β₀_good (trig_continuous _ _).measurable ⟨_,trig_bound _ _⟩
  refine ⟨sum_nonneg fun r _ => dot_nonneg r hG,
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun r hr => dot_nonneg r (hF r hr))
      (fun r _ => dot_nonneg r hG) ?_⟩
  intro r hr
  have h₂ : 2 ≤ r := by have := (mem_filter.mp hr).2; omega
  have hI : ∃ K : ℝ, ∀ x, ‖trig s (b r) x‖ ≤ K ∧ ‖fc M x‖ ≤ K :=
    ⟨max (∑ n ∈ s, ‖b r n‖) 2, fun x => ⟨(trig_bound s (b r) x).trans (le_max_left _ _),
      (hb x).trans (le_max_right _ _)⟩⟩
  rw [← scaled_fricke h₂ hQ hB (trig_continuous _ _).measurable hf hI (trig_periodic _ _) hp]
  exact fricke_norm_dot_sq_le r (hF r hr) hG

theorem block_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Q V H U : ℕ} {B z : ℝ} {a : ℤ},
      3 ≤ X → Q ≤ X → 1 ≤ V → 256*V ≤ Q → 1 ≤ H → H ≤ U → U ≤ V →
      256 ≤ U → 4*Q ≤ V^3 → B = 1 → a ≠ 0 → a.natAbs ≤ X →
      0 ≤ z → z ≤ 1 → (H:ℝ)^2 ≤ z^2*V →
      (H:ℝ)^2*(U:ℝ)^2 ≤ z^2*Q*V → (H:ℝ)^2 * spread Q U V ≤ z^2*Q*V →
      (H:ℝ) ≤ z*U →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) →
        blockIntegral a Q V H U B α ≤ C * (X:ℝ)^ε * z * Q * V * (U:ℝ)^2 := by
  obtain ⟨C,hC,hf⟩ := first_bound ε hε
  obtain ⟨D,hD,hg⟩ := second_bound ε hε
  obtain ⟨E,hE,he⟩ := center_bound ε hε
  refine ⟨2*E + Real.sqrt (2*C*D), by positivity, ?_⟩
  intro X Q V H U B z a hX hQX hV hQV hH hHU hUV hQU hcube hbone ha haX hz hz' hz₁ hz₂ hz₄ hz₃ α hα
  subst B
  let B : ℝ := 1
  have hB : 1 ≤ B := le_rfl
  have hBU : B*H ≤ (U:ℝ) := by simpa [B] using (show (H:ℝ) ≤ U by exact_mod_cast hHU)
  have hHU' : H ≤ U := hHU
  have hU := hH.trans hHU'
  have hUQ : U ≤ Q := by omega
  have hQ : 0 < Q := by omega
  have hQ' : 0 < (Q:ℝ) := by positivity
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hBQ : B ≤ (Q:ℝ) :=
    (le_mul_of_one_le_right hB'.le (by exact_mod_cast hH : 1 ≤ (H:ℝ))).trans
      (hBU.trans (by exact_mod_cast hUQ))
  have hU₂ : 256 ≤ U^2 := hQU.trans (Nat.le_self_pow (by decide : 2 ≠ 0) U)
  let M := (Q:ℝ)/(4*V)
  have hM : 32 ≤ M := by
    apply (le_div_iff₀ (by positivity : 0 < (4:ℝ)*V)).mpr
    linarith only [show (256:ℝ)*V ≤ Q by exact_mod_cast hQV, Nat.cast_nonneg (α := ℝ) V]
  let P := fun r => scaledCross r Q B (fullTrig a U H α r) (gc M)
  let R := fun r => scaledCross r Q B (fullTrig a U H α r) (fc M)
  have h₁ := hf (hUQ.trans hQX) hH hHU ha α hα
  have h₂ := hg hV hQV hQU hUV hcube hB hBQ
  have h₃ := he hX hQX hV hQV hH hHU' hUV hB hBQ ha haX α hα
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg Q) (by exact_mod_cast hQX : (Q:ℝ) ≤ X) hε.le
  obtain ⟨hpos,hcross⟩ := paired_sq hQ' hB' hM hU₂ (insert 0 (ns a U H)) (cSum a U H α)
  have hc : (∑ r ∈ rows U, ‖R r‖) ≤
      Real.sqrt (2*C*D)*(X:ℝ)^ε*z*Q*V*(U:ℝ)^2 := by
    have hP : 0 ≤ (H:ℝ)^2 := sq_nonneg _
    have hW : 0 ≤ spread Q U V := by unfold spread; split <;> positivity
    simp only [show B = 1 from rfl, mul_one] at hcross
    exact cross_cost hC hD (by positivity) hB' hQ'.le (by positivity) hz hP hz₄ hz₂
      h₁ (h₂.trans (by gcongr)) hpos hcross
  have hd : (∑ r ∈ rows U, ‖P r - R r‖) ≤
      2*E*(X:ℝ)^ε*z*Q*V*(U:ℝ)^2 :=
    h₃.trans (error_cost hE (by positivity) hQ'.le (by positivity)
      (by positivity) hz hz' hz₁ hz₃)
  calc
    _ ≤ ∑ r ∈ rows U, (P r).re := mixed_lower a hV hQV hU hB hBQ α
    _ ≤ ∑ r ∈ rows U, (‖P r - R r‖ + ‖R r‖) := by
      refine sum_le_sum fun r _ => (Complex.re_le_norm _).trans ?_
      exact norm_le_norm_sub_add _ _
    _ ≤ _ := by rw [sum_add_distrib]; exact (add_le_add hd hc).trans_eq (by ring)

end
end Linnik2.Skew.UnitHeight

end

/- FlatRange -/
section
namespace Linnik2.Skew.UnitHeight
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open MeasureTheory Real Filter
noncomputable section

/-- Sufficient conditions before the geometric pairing. The lifting branch uses
5 log Q + 3 log G ≤ (3 − δ) log X and H ≥ 1. -/
theorem mixed_range {X Q V H U G A : ℝ}
    (hX : 1 ≤ X) (hx : log 256 ≤ 0.000001 * log X)
    (hQ : 0 < Q) (hV : 0 < V) (hH : 1 ≤ H) (hU : 0 < U) (hG : 1 ≤ G)
    (ha : 1 ≤ A) (huv : U ≤ V)
    (hq : Q*G ≤ 2*X^(0.5999:ℝ))
    (hh : H*X ≤ 2*X^(0.000001:ℝ)*Q*U*V*G)
    (hs : A*(Q*V*G) ≤ 4*X^(0.9998:ℝ))
    (hv : U*V^2*G ≤ 8*X^(0.9998:ℝ))
    (hc : Q^2*U^2*V*G^2 ≤ 32*X^(1.9998:ℝ))
    (hd : Q*U^4*V*G^2 ≤ 64*X^(1.9998:ℝ)) :
    let z := X^(-(0.00004:ℝ))
    Q ≤ X ∧ 256*V ≤ Q ∧ 256 ≤ U ∧ 4*Q ≤ V^3 ∧ H ≤ U ∧ A*H ≤ U ∧
      z ≤ 1 ∧ H^2 ≤ z^2*V ∧ H^2 * U^2 ≤ z^2*Q*V ∧
      H^2 * spread Q U V ≤ z^2*Q*V ∧ H ≤ z*U := by
  have x := log_nonneg hX
  have t := log_nonneg hH
  have g := log_nonneg hG
  have p := log_nonneg ha
  have uv := log_le_log hU huv
  have m : log 2 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 256)).trans hx
  have n : log 4 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) ≤ 256)).trans hx
  have i : log 8 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 8) (by norm_num : (8:ℝ) ≤ 256)).trans hx
  have j : log 32 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 32) (by norm_num : (32:ℝ) ≤ 256)).trans hx
  have k : log 64 ≤ 0.000001 * log X :=
    (log_le_log (by norm_num : (0:ℝ) < 64) (by norm_num : (64:ℝ) ≤ 256)).trans hx
  have q := log_le_log (by positivity) hq
  have h := log_le_log (by positivity) hh
  have s := log_le_log (by positivity) hs
  have v := log_le_log (by positivity) hv
  have c := log_le_log (by positivity) hc
  have d := log_le_log (by positivity) hd
  simp (disch := positivity) only [log_mul, log_rpow, log_pow, Nat.cast_ofNat] at q h s v c d
  have b : log H - log U ≤ -(0.00019:ℝ) * log X := by
    linarith only [x,m,h,s,n,p]
  have u : 0 ≤ log U := by linarith only [x,t,b]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_10 =>
    unfold spread
    split
    all_goals
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      simp (disch := positivity) only [log_mul,log_div,log_pow,log_rpow,Nat.cast_ofNat]
    · linarith only [x,h,m,c,j]
    · linarith only [x,h,m,q,t,u,g]
  all_goals
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    try simp (disch := positivity) only [log_mul, log_pow, log_rpow, log_one, Nat.cast_ofNat]
  · linarith only [x,q,g,m]
  · linarith only [x,t,v,i,h,m,hx]
  · linarith only [x,t,b,hx]
  · linarith only [x,t,q,g,m,n,h,uv]
  · linarith only [x,b]
  · linarith only [x,s,n,h,m]
  · linarith only [x]
  · linarith only [x,h,m,c,j]
  · linarith only [x,h,m,d,k]
  · linarith only [x,b]


end
end Linnik2.Skew.UnitHeight

end

/- FlatEnergy -/
section
namespace Linnik2.Skew.UnitHeight
open Finset Dwork.Tau Dwork.Tau.Mean Dwork.Tau.Mean.Geom GBLin.SplitGeo
open Filter Real
noncomputable section

/- Adapted from the last two estimates of BlueLinnikSubpowerTripleVariance.EnergyRange.
The factor V can now be longer than X^0.2857. -/
theorem free_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Q V H U : ℕ} {z : ℝ} {a : ℤ},
      3 ≤ X → Q ≤ X → 1 ≤ V → 256*V ≤ Q → 1 ≤ H → H ≤ U → U ≤ V →
      256 ≤ U → 4*Q ≤ V^3 → a ≠ 0 → a.natAbs ≤ X → (a.natAbs:ℝ)*H ≤ U →
      0 ≤ z → z ≤ 1 → (H:ℝ)^2 ≤ z^2*V →
      (H:ℝ)^2*(U:ℝ)^2 ≤ z^2*Q*V → (H:ℝ)^2 * spread Q U V ≤ z^2*Q*V →
      (H:ℝ) ≤ z*U →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) →
        energy a Q V H U α ≤ C * (X:ℝ)^ε * z * Q * V * (U:ℝ)^2 := by
  obtain ⟨C,hC,hc⟩ := block_bound ε hε
  refine ⟨400*C, by positivity, ?_⟩
  intro X Q V H U z a hX hQX hV hQV hH hHU hUV hQU hcube ha haX hsl hz hz' hz₁ hz₂ hz₄ hz₃ α hα
  have h₁ : (a.natAbs:ℝ)*H ≤ 1*(U:ℝ) := by simpa using hsl
  have hb := hc hX hQX hV hQV hH hHU hUV hQU hcube (rfl : (1:ℝ) = 1) ha haX hz hz' hz₁ hz₂ hz₄ hz₃
  exact (remove_phase zero_lt_one h₁ hb α hα).trans_eq (by ring)

theorem savings :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ {Q V H U g : ℕ} {a : ℤ},
      1 ≤ Q → 1 ≤ V → 1 ≤ H → 1 ≤ U → 1 ≤ g → U ≤ V →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5999:ℝ) →
      (H:ℝ)*X ≤ 2*(X:ℝ)^(0.000001:ℝ)*Q*U*V*g →
      a ≠ 0 → a.natAbs ≤ X →
      (a.natAbs:ℝ)*((Q:ℝ)*V*g) ≤ 4*(X:ℝ)^(0.9998:ℝ) →
      (U:ℝ)*(V:ℝ)^2*g ≤ 8*(X:ℝ)^(0.9998:ℝ) →
      (Q:ℝ)^2*(U:ℝ)^2*V*(g:ℝ)^2 ≤ 32*(X:ℝ)^(1.9998:ℝ) →
      (Q:ℝ)*(U:ℝ)^4*V*(g:ℝ)^2 ≤ 64*(X:ℝ)^(1.9998:ℝ) →
      ∀ α : ℕ → ℕ → ℂ, (∀ k l, ‖α k l‖ ≤ 1) →
      Dwork.Tau.Mean.energy a Q V H U α ≤
        C * (X:ℝ)^(-(0.00003:ℝ)) * Q * V * (U:ℝ)^2 := by
  obtain ⟨C,hC,hc⟩ := free_bound 0.00001 (by norm_num)
  refine ⟨C,hC,?_⟩
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, ht.eventually (eventually_ge_atTop
    (1000000*log 256))] with X hX hx'
  intro Q V H U g a hQ hV hH hU hg hUV hq hh ha haX hs hv hc₁ hc₂ α hα
  have hx : log 256 ≤ 0.000001 * log (X:ℝ) := by
    change 1000000 * log 256 ≤ log (X:ℝ) at hx'
    linarith
  have x₁ : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have x₀ := zero_lt_one.trans_le x₁
  have a₀ := Int.natAbs_pos.mpr ha
  obtain ⟨hqX,hQV,hQU,hcube,hhU,haH,hz,hz₁,hz₂,hz₄,hz₃⟩ :=
    mixed_range x₁ hx (by positivity) (by positivity) (by exact_mod_cast hH)
      (by positivity) (by exact_mod_cast hg) (by exact_mod_cast a₀) (by exact_mod_cast hUV)
      hq hh hs hv hc₁ hc₂
  refine (hc hX (by exact_mod_cast hqX) hV (by exact_mod_cast hQV)
    hH (by exact_mod_cast hhU) hUV (by exact_mod_cast hQU) (by exact_mod_cast hcube) ha haX
    haH (by positivity) hz hz₁ hz₂ hz₄ hz₃ α hα).trans_eq ?_
  rw [mul_assoc C, ← Real.rpow_add x₀, show (0.00001:ℝ) + -0.00004 = -0.00003 by norm_num]

end
end Linnik2.Skew.UnitHeight

end

/- FlatLines -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
theorem unbalanced_lines :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {Q V U g : ℕ} {a : ℤ},
      1 ≤ Q → 1 ≤ V → 1 ≤ U → 1 ≤ g → U ≤ V →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5999:ℝ) →
      a ≠ 0 → a.natAbs ≤ X →
      (a.natAbs:ℝ)*((Q:ℝ)*V*g) ≤ 4*(X:ℝ)^(0.9998:ℝ) →
      (U:ℝ)*(V:ℝ)^2*g ≤ 8*(X:ℝ)^(0.9998:ℝ) →
      (Q:ℝ)^2*(U:ℝ)^2*V*(g:ℝ)^2 ≤ 32*(X:ℝ)^(1.9998:ℝ) →
      (Q:ℝ)*(U:ℝ)^4*V*(g:ℝ)^2 ≤ 64*(X:ℝ)^(1.9998:ℝ) →
      LinesBound a Q V (truncation X g Q V U) U
        (C * (X:ℝ)^(-(0.000015:ℝ)) * Q * V * U) := by
  obtain ⟨C,hC,hc⟩ := savings
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 1] with X h hX
  intro Q V U g a hQ hV hU hg hUV hq ha ha' hs hv hcc hdd
  let H := truncation X g Q V U
  have hx : (0:ℝ) < X := by positivity
  refine lines_of_energy (by positivity) ?_
  intro f hf
  by_cases hh : 1 ≤ H
  · have hsize : (H:ℝ)*X ≤ 2*(X:ℝ)^(0.000001:ℝ)*Q*U*V*g := by
      calc
        _ ≤ (X:ℝ)^(0.000001:ℝ)*Q*V*U*g := truncation_le hX
        _ ≤ 2*((X:ℝ)^(0.000001:ℝ)*Q*V*U*g) :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = _ := by ring
    rw [mul_pow, Real.sq_sqrt hC.le, sq ((X:ℝ)^(-(0.000015:ℝ))), ← Real.rpow_add hx,
      show -(0.000015:ℝ) + -0.000015 = -0.00003 by norm_num]
    exact h hQ hV hh hU hg hUV hq hsize ha ha' hs hv hcc hdd f hf
  · have hz : truncation X g Q V U = 0 := Nat.eq_zero_of_not_pos hh
    simp only [hz, energy, show Icc 1 0 = (∅:Finset ℕ) from by simp, sum_empty,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    positivity


end
end Linnik2.Skew.UnitHeight

end

/- FlatBox -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
private theorem quotient_shift {g : ℕ} {h : ℤ}
    (hg : 1 ≤ g) (hh : h ≠ 0)
    (hgh : (g:ℤ) ∣ h) :
    h/g ≠ 0 ∧ (h/g).natAbs ≤ h.natAbs := by
  have he := Int.mul_ediv_cancel' hgh
  have he' : h.natAbs = g * (h/g).natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs he.symm
  refine ⟨fun hz => hh (by rw [← he, hz, mul_zero]), ?_⟩
  exact_mod_cast (show (h/g).natAbs ≤ h.natAbs by rw [he']; exact Nat.le_mul_of_pos_left _ hg)

private theorem combine_real {X C D K : ℝ} (hX : 1 ≤ X) (hD : 1 ≤ D) :
    8*D + 264*C*X^(0.000001:ℝ)*(K*X^(-(0.000015:ℝ)))*X +
      264*C*X^(0.000001:ℝ)*(K*X^(-(0.000015:ℝ)))*X ≤
      (8*D + 528*C*K)*X^(0.999986:ℝ) := by
  have hp : 0 < X := by linarith
  have he : X^(0.000001:ℝ)*X^(-(0.000015:ℝ))*X = X^(0.999986:ℝ) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add_one hp.ne',
      show (0.000001:ℝ) + -0.000015 + 1 = 0.999986 by norm_num]
  have hh : 8*D ≤ 8*D*X^(0.999986:ℝ) := le_mul_of_one_le_right
    (by linarith) (Real.one_le_rpow hX (by norm_num))
  calc
    _ = 8*D + (528*C*K)*(X^(0.000001:ℝ)*X^(-(0.000015:ℝ))*X) := by ring
    _ ≤ _ := by rw [he, add_mul]; exact add_le_add_left hh _

private theorem triangle {x y z : ℂ} :
    ‖x‖ ≤ ‖x-y-z‖ + ‖y‖ + ‖z‖ := by
  calc
    _ = ‖(x-y-z)+y+z‖ := by congr 1; abel
    _ ≤ ‖(x-y-z)+y‖ + ‖z‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_left (norm_add_le _ _) _

private theorem volume_all {X g Q V U : ℕ} (hX : 1 ≤ X)
    (hq : (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5999:ℝ))
    (hu : (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5999:ℝ)) (hg : 1 ≤ g) :
    (g:ℝ)*Q*V*U ≤ 8*(X:ℝ)^2 := by
  have hxp : (X:ℝ)^(0.5999:ℝ) ≤ X :=
    Real.rpow_le_self_of_one_le (by exact_mod_cast hX) (by norm_num)
  calc
    _ = (Q:ℝ)*g * (U*V*1) := by ring
    _ ≤ (Q:ℝ)*g * (U*V*g) := by gcongr; exact_mod_cast hg
    _ ≤ (2*(X:ℝ)^(0.5999:ℝ)) * (4*(X:ℝ)^(0.5999:ℝ)) := by gcongr
    _ ≤ (2*(X:ℝ))*(4*X) := by gcongr
    _ = _ := by ring

theorem ordered_box (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {g Q V U : ℕ},
      h ≠ 0 → h.natAbs ≤ X → (g:ℤ) ∣ h →
      1 ≤ g → 1 ≤ Q → 1 ≤ V → 1 ≤ U → U ≤ V →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5999:ℝ) →
      (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5999:ℝ) →
      (h.natAbs:ℝ)*((Q:ℝ)*V*g) ≤ 4*(X:ℝ)^(0.9998:ℝ) →
      (U:ℝ)*(V:ℝ)^2*g ≤ 8*(X:ℝ)^(0.9998:ℝ) →
      (Q:ℝ)^2*(U:ℝ)^2*V*(g:ℝ)^2 ≤ 32*(X:ℝ)^(1.9998:ℝ) →
      (Q:ℝ)*(U:ℝ)^4*V*(g:ℝ)^2 ≤ 64*(X:ℝ)^(1.9998:ℝ) →
      Blocked (err w X h) g Q V U (C * (X:ℝ)^(0.999986:ℝ)) := by
  obtain ⟨C,hC,hamp⟩ := amp_bound w
  obtain ⟨D,hD,herr⟩ := block_compare w
  obtain ⟨K,hK,hk⟩ := unbalanced_lines
  have hc : 0 < C := by linarith
  have hd : 0 < D := by linarith
  refine ⟨8*D + 528*C*K, by positivity, ?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X hlin hX
  intro h g Q V U hh hhs hgh hg hQ hV hU hUV hq hu hsl hv hcc hdd α β γ hα hβ hγ
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hs : |(h:ℝ)/X| ≤ 1 := by
    rw [abs_div,Nat.abs_cast,div_le_one (by positivity)]
    have he : |(h:ℝ)| = (h.natAbs:ℝ) := by
      rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs]
    exact he.le.trans (by exact_mod_cast hhs)
  obtain ⟨ha,han⟩ := quotient_shift hg hh hgh
  have hqsl : ((h/g).natAbs:ℝ)*((Q:ℝ)*V*g) ≤ 4*(X:ℝ)^(0.9998:ℝ) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr han) (by positivity)).trans hsl
  have ep := hlin hQ hV hU hg hUV hq ha (han.trans hhs) hqsl hv hcc hdd
  have em := hlin hQ hV hU hg hUV hq (neg_ne_zero.mpr ha)
    (by simpa only [Int.natAbs_neg] using han.trans hhs)
    (by simpa only [Int.natAbs_neg] using hqsl) hv hcc hdd
  have ht : 1 ≤ (X:ℝ)^(0.000001:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hH := truncation_le (Q := Q) (V := V) (U := U) (g := g) hX
  obtain ⟨hf,hl⟩ := hamp _ hs
  have hpos := shell_tone_bound hg hQ hV hU ht hH (by positivity) ep
    α β γ hα hβ hγ hC _ hf hl
  have hneg := shell_tone_bound hg hQ hV hU ht hH (by positivity) em
    α β γ hα hβ hγ hC (fun t => amp w ((h:ℝ)/X) (-t)) (fun _ => hf _)
    (fun s t => by simpa only [neg_sub_neg, abs_sub_comm t s] using hl (-s) (-t))
  have hc' := herr hX hg hQ hV hU hgh (volume_all hX hq hu hg) α β γ hα hβ hγ
  exact (triangle.trans (add_le_add (add_le_add hc' hpos) hneg)).trans (combine_real hx hD)

theorem swap_box {F : ℕ → ℕ → ℂ} {g Q V U : ℕ} {Y : ℝ}
    (h : Blocked F g Q U V Y) : Blocked F g Q V U Y := by
  intro α β γ hα hβ hγ
  refine le_trans (le_of_eq ?_) (h α γ β hα hγ hβ)
  congr 1
  unfold block
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  rw [mul_comm d b]
  ring


end
end Linnik2.Skew.UnitHeight

end

/- FlatBands -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
structure Range (X : ℕ) (h : ℤ) (L R S : ℕ) : Prop where
  pos : h ≠ 0
  shift : h.natAbs ≤ X
  left : L ≤ X
  right : R ≤ X
  short : S ≤ R
  level : (L:ℝ) ≤ (X:ℝ)^(0.5999:ℝ)
  area : (S:ℝ)*R ≤ (X:ℝ)^(0.5999:ℝ)
  slope : (h.natAbs:ℝ)*((L:ℝ)*R) ≤ (X:ℝ)^(0.9998:ℝ)
  square : (L:ℝ)^2*(S:ℝ)^2*R ≤ (X:ℝ)^(1.9998:ℝ)
  fourth : (L:ℝ)*(S:ℝ)^4*R ≤ (X:ℝ)^(1.9998:ℝ)
  volume : (S:ℝ)*(R:ℝ)^2 ≤ (X:ℝ)^(0.9998:ℝ)
  face : (S:ℝ)*L ≤ (X:ℝ)^(0.9998:ℝ)


private theorem div_band {u v n : ℕ} (hu : u ≤ 2*(n/v)) : u*v ≤ 2*n := by
  calc
    _ ≤ 2*(n/v)*v := Nat.mul_le_mul_right _ hu
    _ = 2*(v*(n/v)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le n v)

lemma bands {X L R S g t Q U V : ℕ} {h : ℤ}
    (r : Range X h L R S) (ht : t ∣ g)
    (hq : Q ≤ 2*(L/g)) (hv : V ≤ 2*(R/t)) (hu : U ≤ 2*(S/(g/t))) :
    (Q:ℝ)*g ≤ 2*(L:ℝ) ∧ (U:ℝ)*V*g ≤ 4*(S:ℝ)*R ∧
    (U:ℝ) ≤ 2*(R:ℝ) ∧ (V:ℝ) ≤ 2*(R:ℝ) := by
  have u : U ≤ 2*R := hu.trans
    (Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans r.short))
  have v : V ≤ 2*R := hv.trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
  have p : U*V*g ≤ 4*S*R := by
    calc
      _ = U*V*(g/t*t) := by rw [Nat.div_mul_cancel ht]
      _ = U*(g/t)*(V*t) := by ring
      _ ≤ (2*S)*(2*R) := Nat.mul_le_mul (div_band hu) (div_band hv)
      _ = _ := by ring
  exact ⟨by exact_mod_cast div_band hq, by exact_mod_cast p,
    by exact_mod_cast u, by exact_mod_cast v⟩

lemma Range.costs {X L R S g Q U V : ℕ} {h : ℤ}
    (r : Range X h L R S)
    (hq : (Q:ℝ)*g ≤ 2*(L:ℝ)) (hp : (U:ℝ)*V*g ≤ 4*(S:ℝ)*R)
    (hu : (U:ℝ) ≤ 2*(S:ℝ)) (hv : (V:ℝ) ≤ 2*(R:ℝ)) :
    (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5999:ℝ) ∧
    (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5999:ℝ) ∧
    (h.natAbs:ℝ)*((Q:ℝ)*V*g) ≤ 4*(X:ℝ)^(0.9998:ℝ) ∧
    (U:ℝ)*(V:ℝ)^2*g ≤ 8*(X:ℝ)^(0.9998:ℝ) ∧
    (Q:ℝ)^2*(U:ℝ)^2*V*(g:ℝ)^2 ≤ 32*(X:ℝ)^(1.9998:ℝ) ∧
    (Q:ℝ)*(U:ℝ)^4*V*(g:ℝ)^2 ≤ 64*(X:ℝ)^(1.9998:ℝ) := by
  refine ⟨hq.trans (mul_le_mul_of_nonneg_left r.level (by norm_num)),?_,?_,?_,?_,?_⟩
  · rw [mul_assoc (4:ℝ)] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left r.area (by norm_num))
  · have hm : (Q:ℝ)*V*g ≤ 4*((L:ℝ)*R) :=
      (by rw [mul_right_comm]; exact
        (mul_le_mul hq hv (by positivity) (by positivity)).trans_eq (by ring))
    refine (mul_le_mul_of_nonneg_left hm
      (by positivity : (0:ℝ) ≤ h.natAbs)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left r.slope (by norm_num))
  · have hpv := mul_le_mul hp hv (by positivity) (by positivity)
    rw [show (U:ℝ)*(V:ℝ)^2*g = (U:ℝ)*V*g*V by ring]
    exact hpv.trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left r.volume (by norm_num)))
  · calc
      _ = ((Q:ℝ)*g)^2*(U:ℝ)^2*V := by ring
      _ ≤ (2*(L:ℝ))^2*(2*(S:ℝ))^2*(2*(R:ℝ)) := by gcongr
      _ = 32*((L:ℝ)^2*(S:ℝ)^2*R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left r.square (by norm_num)
  · calc
      _ = ((Q:ℝ)*g)*((U:ℝ)*V*g)*(U:ℝ)^3 := by ring
      _ ≤ (2*(L:ℝ))*(4*(S:ℝ)*R)*(2*(S:ℝ))^3 := by gcongr
      _ = 64*((L:ℝ)*(S:ℝ)^4*R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left r.fourth (by norm_num)

end
end Linnik2.Skew.UnitHeight

end

/- FlatRect -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap
open MeasureTheory
noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
private theorem log_loss :
    ∀ᶠ X : ℕ in atTop, ((Nat.log 2 X : ℝ)+2)^3 ≤ 64 * (X:ℝ)^(0.000002:ℝ) := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 0.000002)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hl.eventually_ge_atTop 1,
    hh.eventually_lt_const zero_lt_one] with X hX hlog hlim
  simp only [Function.comp_apply, Real.rpow_natCast] at hlim
  have hu : Real.log X ^ 3 ≤ (X:ℝ)^(0.000002:ℝ) :=
    ((div_lt_one (by positivity)).mp hlim).le
  have hb : (2:ℝ)^Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hp := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at hp
  have hn : (Nat.log 2 X:ℝ)+2 ≤ 4*Real.log X := by
    have hm := mul_le_mul_of_nonneg_left
      (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (Nat.log 2 X))
    change 1 ≤ Real.log X at hlog
    linarith only [hp,hm,hlog]
  calc
    _ ≤ (4*Real.log X)^3 := pow_le_pow_left₀ (by positivity) hn _
    _ = 64*Real.log X^3 := by ring
    _ ≤ _ := by gcongr

private theorem exponent_cost {X n : ℕ} {C D : ℝ} (hX : 1 ≤ X) (hC : 0 < C) (hD : 0 < D)
    (ht : (n:ℝ) ≤ D*(X:ℝ)^(0.000001:ℝ))
    (hl : ((Nat.log 2 X : ℝ)+2)^3 ≤ 64 * (X:ℝ)^(0.000002:ℝ)) :
    (n:ℝ)^2 * (((Nat.log 2 X : ℝ)+2)^3 * (C * (X:ℝ)^(0.999986:ℝ))) ≤
      D^2 * 64 * C * (X:ℝ)^(0.99999:ℝ) := by
  have hx : (0:ℝ) < X := by positivity
  calc
    _ ≤ (D*(X:ℝ)^(0.000001:ℝ))^2 * (64*(X:ℝ)^(0.000002:ℝ) * (C*(X:ℝ)^(0.999986:ℝ))) := by
      gcongr
    _ = D^2 * 64 * C * (((X:ℝ)^(0.000001:ℝ))^2 * (X:ℝ)^(0.000002:ℝ) *
      (X:ℝ)^(0.999986:ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx,
        show (0.000001:ℝ)*((2:ℕ):ℝ)+0.000002+0.999986 = 0.99999 by norm_num]

theorem rect_bound (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R S : ℕ},
      Range X h L R S → RectBound (err w X h) L R S (C * (X:ℝ)^(0.99999:ℝ)) := by
  obtain ⟨C,hC,hbox⟩ := ordered_box w
  obtain ⟨D,hD,hd⟩ := InverseCompletion.farey_divisors_card_le_rpow 0.000001 (by norm_num)
  have hD0 : 0 < D := by linarith
  refine ⟨D^2*64*C, by positivity, ?_⟩
  filter_upwards [hbox,log_loss,eventually_ge_atTop 1] with X he hlog hX
  intro h L R S r
  have hv : (h.natAbs.divisors.card:ℝ) ≤ D*(X:ℝ)^(0.000001:ℝ) := by
    refine (hd h.natAbs (Int.natAbs_pos.mpr r.pos)).trans ?_
    have hh := r.shift
    gcongr
  have hc := exponent_cost hX hC hD0 hv hlog
  intro α β γ hα hβ hγ
  refine le_trans ?_ hc
  refine gcd_rect (F := err w X h) (L := L) (R := R) (S := S) r.pos (by positivity)
    (fun q v _ _ => err_vanish w X h q v) ?_ α β γ hα hβ hγ
  intro g hg t ht
  have hgh : (g:ℤ) ∣ h := Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_of_mem_divisors hg)
  refine dyadic_cut ((Nat.div_le_self ..).trans r.left) ((Nat.div_le_self ..).trans r.right)
    ((Nat.div_le_self ..).trans (r.short.trans r.right)) (by positivity) ?_
  intro Q V U hQ hV hU hq hv hu
  obtain ⟨cq,cp,cu,cv⟩ := bands r (Nat.dvd_of_mem_divisors ht) hq hv hu
  have cs : (U:ℝ) ≤ 2*(S:ℝ) := by
    exact_mod_cast hu.trans (Nat.mul_le_mul_left _ (Nat.div_le_self ..))
  rcases le_total U V with hUV|hVU
  · obtain ⟨q,p,s,b,c,d⟩ := r.costs cq cp cs cv
    exact he r.pos r.shift hgh (Nat.pos_of_mem_divisors hg) hQ hV hU hUV q p s b c d
  · rw [mul_comm (U:ℝ)] at cp
    obtain ⟨q,p,s,b,c,d⟩ := r.costs cq cp ((Nat.cast_le.mpr hVU).trans cs) cu
    exact swap_box (he r.pos r.shift hgh (Nat.pos_of_mem_divisors hg) hQ hU hV hVU q p s b c d)


end
end Linnik2.Skew.UnitHeight

end

/- SkewMobius -/
section
namespace Linnik2.Skew
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap
open ArithmeticFunction
noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
def masked (F : ℕ → ℕ → ℂ) (L R S : ℕ) (α β γ : ℕ → ℂ) : ℂ :=
  ∑ q ∈ Icc 1 L, ∑ a ∈ Icc 1 R, ∑ l ∈ Icc 1 S,
    if a.Coprime l then α q * β a * γ l * F q (a*l) else 0

def restCost (F : ℕ → ℕ → ℂ) (L R S J : ℕ) : ℝ :=
  ∑ j ∈ Ioc J S, ∑ q ∈ Icc 1 L,
    ∑ a ∈ (Icc 1 R).filter (j ∣ ·), ∑ l ∈ (Icc 1 S).filter (j ∣ ·), ‖F q (a*l)‖

private def mask (j : ℕ) (β : ℕ → ℂ) (n : ℕ) : ℂ := if j ∣ n then β n else 0

private theorem mask_bound (j : ℕ) {β : ℕ → ℂ} (hb : ∀ n, ‖β n‖ ≤ 1) (n : ℕ) :
    ‖mask j β n‖ ≤ 1 := by
  unfold mask
  split
  · exact hb n
  · simp

private theorem divisor_expansion {R a l : ℕ} (ha : l ∈ Icc 1 R)
    (A B : ℂ) (β γ : ℕ → ℂ) :
    (∑ j ∈ Icc 1 R, (moebius j : ℂ) * (A * mask j β a * mask j γ l * B)) =
      if a.Coprime l then A * β a * γ l * B else 0 := by
  obtain ⟨ha1, haR⟩ := mem_Icc.mp ha
  have hpos : 0 < a.gcd l := Nat.gcd_pos_of_pos_right a ha1
  have hset : (Icc 1 R).filter (fun j => j ∣ a ∧ j ∣ l) = (a.gcd l).divisors := by
    ext j
    rw [mem_filter, mem_Icc, Nat.mem_divisors, and_iff_left hpos.ne', Nat.dvd_gcd_iff]
    exact ⟨fun h => h.2, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.2 ha1,
      (Nat.le_of_dvd ha1 h.2).trans haR⟩, h⟩⟩
  have hsum : (∑ j ∈ (a.gcd l).divisors, moebius j) = if a.Coprime l then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  calc
    _ = ((∑ j ∈ (a.gcd l).divisors, moebius j : ℤ) : ℂ) * (A * β a * γ l * B) := by
      rw [← hset, Int.cast_sum, sum_mul, sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : j ∣ a <;> by_cases h' : j ∣ l <;> simp [mask, h, h']
    _ = _ := by rw [hsum]; split <;> simp

private theorem restricted_eq (F : ℕ → ℕ → ℂ) (L R S : ℕ) (α β γ : ℕ → ℂ) :
    masked F L R S α β γ =
      ∑ j ∈ Icc 1 S, (moebius j : ℂ) * rect F L R S α (mask j β) (mask j γ) := by
  unfold masked rect
  simp_rw [mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l hl => divisor_expansion hl (α q) (F q (a*l)) β γ

private theorem norm_moebius_mul (j : ℕ) (z : ℂ) : ‖(moebius j : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast abs_moebius_le_one)

private theorem norm_masked (F : ℕ → ℕ → ℂ) (L R S j : ℕ)
    (α β γ : ℕ → ℂ) (ha : ∀ n, ‖α n‖ ≤ 1)
    (hb : ∀ n, ‖β n‖ ≤ 1) (hc : ∀ n, ‖γ n‖ ≤ 1) :
    ‖rect F L R S α (mask j β) (mask j γ)‖ ≤
      ∑ q ∈ Icc 1 L, ∑ a ∈ (Icc 1 R).filter (j ∣ ·),
        ∑ l ∈ (Icc 1 S).filter (j ∣ ·), ‖F q (a*l)‖ := by
  unfold rect
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
  rw [sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  by_cases h : j ∣ a
  · rw [ite_eq_left h, sum_filter]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
    by_cases h' : j ∣ l
    · simp only [mask, h, h', ite_true, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      exact (mul_le_of_le_one_right (by positivity) (hc _)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans (ha _))
    · simp [mask, h']
  · simp [mask, h]

theorem masked_bound {F : ℕ → ℕ → ℂ} {L R S J : ℕ} {Y : ℝ}
    (hy : 0 ≤ Y) (hf : RectBound F L R S Y)
    (α β γ : ℕ → ℂ) (ha : ∀ n, ‖α n‖ ≤ 1)
    (hb : ∀ n, ‖β n‖ ≤ 1) (hc : ∀ n, ‖γ n‖ ≤ 1) :
    ‖masked F L R S α β γ‖ ≤ J * Y + restCost F L R S J := by
  have hs : Icc 1 S = Icc 1 (min J S) ∪ Ioc J S := by
    ext j
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 (min J S)) (Ioc J S) := by
    rw [disjoint_left]
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [restricted_eq, hs, sum_union hd]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Icc 1 (min J S), Y := by
        exact sum_le_sum fun j _ => (norm_moebius_mul j _).trans
          (hf α _ _ ha (mask_bound j hb) (mask_bound j hc))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left _ _) hy
  · exact (norm_sum_le _ _).trans (sum_le_sum fun j _ =>
      (norm_moebius_mul j _).trans (norm_masked F L R S j α β γ ha hb hc))

end
end Linnik2.Skew

end

/- FlatTail -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap
open MeasureTheory
noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
private theorem tail_budget {X L R S : ℕ} {h : ℤ} (hX : 1 ≤ X) (r : Range X h L R S) :
    ∑ j ∈ Ioc ⌊(X:ℝ)^(0.000004:ℝ)⌋₊ S,
      ((L:ℝ) + (R:ℝ)^2 + (1 + 6*X*(1/(j:ℝ)^2))) ≤
      15*(X:ℝ)^(0.999996:ℝ) := by
  let J := ⌊(X:ℝ)^(0.000004:ℝ)⌋₊
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := zero_lt_one.trans_le hx
  have hJ : 0 < J := Nat.floor_pos.mpr (Real.one_le_rpow hx (by norm_num))
  have hsr := (reciprocal_tail (R:=S) hJ).trans (scale_reciprocal hX)
  have hsize : ((Ioc J S).card:ℝ) ≤ S := by
    rw [Nat.card_Ioc]
    exact Nat.cast_le.mpr (Nat.sub_le S J)
  have hs : (S:ℝ) ≤ (X:ℝ)^(0.9998:ℝ) := by
    by_cases hS : S = 0
    · rw [hS, Nat.cast_zero]
      positivity
    have hr : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from (Nat.one_le_iff_ne_zero.mpr hS).trans r.short)
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)).trans r.volume
  have hdiag : ((Ioc J S).card:ℝ) * ((L:ℝ) + (R:ℝ)^2 + 1) ≤ 3*(X:ℝ)^(0.999996:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hsize (by positivity)).trans ?_
    have hj := Real.rpow_le_rpow_of_exponent_le hx (show (0.9998:ℝ) ≤ 0.999996 by norm_num)
    linarith only [hs,r.volume,r.face,hj]
  have hmain : 6*(X:ℝ)*(∑ j ∈ Ioc J S, (1:ℝ)/(j:ℝ)^2) ≤ 12*(X:ℝ)^(0.999996:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hsr (by positivity : (0:ℝ) ≤ 6*X)).trans_eq ?_
    rw [← mul_div_assoc, div_eq_iff (by positivity), mul_assoc (12:ℝ),
      ← Real.rpow_add hx0]
    norm_num
    ring
  rw [sum_add_distrib, sum_const, sum_add_distrib, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, ← Finset.mul_sum]
  change ((Ioc J S).card:ℝ) * _ + (((Ioc J S).card:ℝ) * 1 +
    6 * X * (∑ j ∈ Ioc J S, (1:ℝ)/(j:ℝ)^2)) ≤ _
  linarith only [hdiag, hmain]


lemma tail_piece (F : ℕ → ℕ → ℂ) (L R S j : ℕ) (h : S ≤ R) :
    ∑ q ∈ Icc 1 L, ∑ a ∈ (Icc 1 R).filter (j ∣ ·),
      ∑ l ∈ (Icc 1 S).filter (j ∣ ·), ‖F q (a*l)‖ ≤
    ∑ q ∈ Icc 1 L, ∑ a ∈ (Icc 1 R).filter (j ∣ ·),
      ∑ l ∈ (Icc 1 R).filter (j ∣ ·), ‖F q (a*l)‖ := by
  refine sum_le_sum fun q _ => sum_le_sum fun a _ => ?_
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Icc_subset_Icc le_rfl h)) (fun _ _ _ => norm_nonneg _)

theorem tail_actual (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R S : ℕ},
      Range X h L R S →
      restCost (actual w X h) L R S ⌊(X:ℝ)^(0.000004:ℝ)⌋₊ ≤
        C * (X:ℝ)^(0.999997:ℝ) := by
  let B := (SchwartzMap.seminorm ℝ 0 0) w + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (apply_nonneg _ _) zero_lt_one
  have hb (t : ℝ) : ‖w t‖ ≤ B :=
    (SchwartzMap.norm_le_seminorm ℝ w t).trans (le_add_of_nonneg_right zero_le_one)
  let ε := (0.000001:ℝ) / 3
  have he : 0 < ε := by norm_num [ε]
  obtain ⟨M, hM, hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow ε he
  let K := M * (3:ℝ)^ε
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hM
    (Real.one_le_rpow (by norm_num) he.le)
  have hK' := zero_lt_one.trans_le hK
  refine ⟨B * 15 * K^3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with X hX
  intro h L R S r
  let D := K * (X:ℝ)^ε
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hx he.le)
  have hd' := zero_lt_one.trans_le hd
  have hD (u : ℕ) (hu : 1 ≤ u) (hu' : u ≤ 3*X) : (u.divisors.card:ℝ) ≤ D := by
    refine (hdiv u hu).trans ?_
    unfold D K
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) hx0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu') he.le) (zero_le_one.trans hM)
  unfold restCost
  refine (sum_le_sum (fun j hj => (tail_piece _ _ _ _ j r.short).trans
    (Actual.block_bound w hw hb hd hX hD r.pos r.shift L R
      ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1)))).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (tail_budget hX r)
    (by positivity : 0 ≤ D^3)) hB.le).trans_eq ?_
  unfold D
  rw [mul_pow, ← Real.rpow_mul_natCast hx0.le,
    show (0.999997:ℝ) = 0.999996 + ε*(↑(3:ℕ):ℝ) by norm_num [ε],
    Real.rpow_add hx0]
  ring

end
end Linnik2.Skew.UnitHeight

end

/- FlatShift -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap
open MeasureTheory
noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
private lemma tail_expand (F : ℕ → ℕ → ℂ) {L R S J : ℕ} (h : S ≤ R) :
    restCost F L R S J ≤ tail F L R J := by
  unfold restCost tail
  refine le_trans (sum_le_sum fun j _ => tail_piece F L R S j h) ?_
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl h)
    (fun _ _ _ => by positivity)

private theorem tail_err (w : 𝓢(ℝ, ℂ)) (X : ℕ) (h : ℤ) (L R S J : ℕ) :
    restCost (err w X h) L R S J ≤ restCost (actual w X h) L R S J +
      (X:ℝ) * ‖∫ t : ℝ, w t‖ * restCost (fun q v => (density h q v : ℂ)) L R S J := by
  unfold restCost
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun q _ => sum_le_sum fun a _ =>
    sum_le_sum fun l _ => ?_
  unfold GBLin.ShiftSum.err
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  exact le_of_eq (by ring)

private theorem combine {X A B C M : ℝ} (hx : 1 ≤ X)
    (ha : 0 < A) {J : ℕ} (hj : (J:ℝ) ≤ X^(0.000004:ℝ)) :
    J*(A * X^(0.99999:ℝ)) + (B * X^(0.999997:ℝ) + X*M*(C*X^(-(0.000003:ℝ)))) ≤
      (A+B+M*C)*X^(0.999997:ℝ) := by
  have hp : 0 < X := by linarith
  have hd : X*M*(C*X^(-(0.000003:ℝ))) = M*C*X^(0.999997:ℝ) := by
    rw [show (0.999997:ℝ) = -0.000003 + 1 by norm_num,Real.rpow_add_one hp.ne']
    ring
  rw [hd,add_mul,add_mul,add_assoc]
  refine add_le_add_left ?_ _
  calc
    _ ≤ X^(0.000004:ℝ) * (A * X^(0.99999:ℝ)) := by gcongr
    _ = A * X^(0.999994:ℝ) := by
      rw [mul_left_comm,← Real.rpow_add hp]
      norm_num
    _ ≤ A * X^(0.999997:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) ha.le

theorem uniform_masked (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R S : ℕ},
      Range X h L R S → ∀ α β γ : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      ‖masked (err w X h) L R S α β γ‖ ≤ K * (X:ℝ)^(0.999997:ℝ) := by
  obtain ⟨A,hA,hf⟩ := rect_bound w
  obtain ⟨B,hB,ht⟩ := Linnik2.Skew.UnitHeight.tail_actual w hw
  obtain ⟨C,hC,hd⟩ := tail_density
  refine ⟨A+B+‖∫ t : ℝ, w t‖*C, by positivity, ?_⟩
  filter_upwards [hf,ht,hd,eventually_ge_atTop 1] with X hF hT hD hX
  intro h L R S r α β γ hα hβ hγ
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  let J := ⌊(X:ℝ)^(0.000004:ℝ)⌋₊
  refine (masked_bound (J := J) (by positivity) (hF r) α β γ hα hβ hγ).trans ?_
  have hc := (tail_expand (S := S) _ r.short).trans (hD r.pos r.shift r.left r.right)
  have htail := (tail_err w X h L R S J).trans (add_le_add (hT r)
    (mul_le_mul_of_nonneg_left hc (by positivity)))
  exact (add_le_add_right htail _).trans (combine hx hA (Nat.floor_le (by positivity)))

private theorem factor_norm {A : ℝ} (ha : 0 ≤ A) {s : Finset ℕ} {f : ℕ → ℂ}
    (hf : ∀ n ∈ s, ‖f n‖ ≤ A) :
    ∃ f' : ℕ → ℂ, (∀ n, ‖f' n‖ ≤ 1) ∧ ∀ n ∈ s, f n = (A:ℂ) * f' n := by
  rcases ha.eq_or_lt with ha|ha
  · subst A
    refine ⟨fun _ => 0, fun _ => by simp, fun n hn => ?_⟩
    simpa using norm_le_zero_iff.mp (hf n hn)
  refine ⟨fun n => if n ∈ s then f n / A else 0, ?_, ?_⟩
  · intro n
    dsimp only
    split
    · rename_i hn
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      exact (div_le_one ha).mpr (hf n hn)
    · simp
  · intro n hn
    simp only [hn,↓reduceIte]; rw [mul_div_cancel₀ _ (by exact_mod_cast ha.ne')]

theorem rescale {F : ℕ → ℕ → ℂ} {L R S : ℕ} {Y : ℝ}
    (hf : ∀ α β γ : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      ‖masked F L R S α β γ‖ ≤ Y)
    {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (α β γ : ℕ → ℂ) (hα : ∀ q ∈ Icc 1 L, ‖α q‖ ≤ A)
    (hβ : ∀ a ∈ Icc 1 R, ‖β a‖ ≤ B) (hγ : ∀ b ∈ Icc 1 S, ‖γ b‖ ≤ C) :
    ‖masked F L R S α β γ‖ ≤ A*B*C*Y := by
  obtain ⟨α',ha',hea⟩ := factor_norm ha hα
  obtain ⟨β',hb',heb⟩ := factor_norm hb hβ
  obtain ⟨γ',hc',hec⟩ := factor_norm hc hγ
  have eq : masked F L R S α β γ =
      ((A:ℂ)*B*C)*masked F L R S α' β' γ' := by
    unfold masked
    simp only [mul_sum]
    refine sum_congr rfl fun q hq => sum_congr rfl fun a h₁ => sum_congr rfl fun l h₂ => ?_
    rw [hea q hq,heb a h₁,hec l h₂]
    split <;> ring
  rw [eq,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hf _ _ _ ha' hb' hc') (by positivity)


/-- Uniform two-factor correlation bound with two different sieve lengths. -/
theorem shifted (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R S : ℕ},
      Range X h L R S →
      ∀ {A B C : ℝ}, 0 ≤ A → 0 ≤ B → 0 ≤ C →
      ∀ α β γ : ℕ → ℂ, (∀ q ∈ Icc 1 L, ‖α q‖ ≤ A) →
      (∀ a ∈ Icc 1 R, ‖β a‖ ≤ B) → (∀ l ∈ Icc 1 S, ‖γ l‖ ≤ C) →
      ‖masked (err w X h) L R S α β γ‖ ≤ A*B*C*(K * (X:ℝ)^(0.999997:ℝ)) := by
  obtain ⟨K,hK,hk⟩ := uniform_masked w hw
  refine ⟨K,hK,?_⟩
  filter_upwards [hk] with X hx
  intro h L R S r A B C ha hb hc
  exact rescale (hx r) ha hb hc


end
end Linnik2.Skew.UnitHeight

end

/- SkewBands -/
section
namespace Linnik2.Skew
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
structure Range (X : ℕ) (h : ℤ) (L R S : ℕ) : Prop where
  pos : h ≠ 0
  shift : h.natAbs ≤ X
  left : L ≤ X
  right : R ≤ X
  short : S ≤ R
  level : (L:ℝ) ≤ (X:ℝ)^(0.5714:ℝ)
  area : (S:ℝ)*R ≤ (X:ℝ)^(0.5714:ℝ)
  slope : (h.natAbs:ℝ)*((L:ℝ)*R)^2 ≤ (X:ℝ)^(1.9996:ℝ)
  volume : (S:ℝ)*(R:ℝ)^2 ≤ (X:ℝ)^(0.9998:ℝ)
  face : (S:ℝ)*L ≤ (X:ℝ)^(0.9998:ℝ)


private theorem div_band {u v n : ℕ} (hu : u ≤ 2*(n/v)) : u*v ≤ 2*n := by
  calc
    _ ≤ 2*(n/v)*v := Nat.mul_le_mul_right _ hu
    _ = 2*(v*(n/v)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le n v)

lemma bands {X L R S g t Q U V : ℕ} {h : ℤ}
    (r : Range X h L R S) (ht : t ∣ g)
    (hq : Q ≤ 2*(L/g)) (hv : V ≤ 2*(R/t)) (hu : U ≤ 2*(S/(g/t))) :
    (Q:ℝ)*g ≤ 2*(L:ℝ) ∧ (U:ℝ)*V*g ≤ 4*(S:ℝ)*R ∧
    (U:ℝ) ≤ 2*(R:ℝ) ∧ (V:ℝ) ≤ 2*(R:ℝ) := by
  have u : U ≤ 2*R := hu.trans
    (Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans r.short))
  have v : V ≤ 2*R := hv.trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
  have p : U*V*g ≤ 4*S*R := by
    calc
      _ = U*V*(g/t*t) := by rw [Nat.div_mul_cancel ht]
      _ = U*(g/t)*(V*t) := by ring
      _ ≤ (2*S)*(2*R) := Nat.mul_le_mul (div_band hu) (div_band hv)
      _ = _ := by ring
  exact ⟨by exact_mod_cast div_band hq, by exact_mod_cast p,
    by exact_mod_cast u, by exact_mod_cast v⟩

lemma Range.costs {X L R S g Q U V : ℕ} {h : ℤ}
    (r : Range X h L R S)
    (hq : (Q:ℝ)*g ≤ 2*(L:ℝ)) (hp : (U:ℝ)*V*g ≤ 4*(S:ℝ)*R)
    (hv : (V:ℝ) ≤ 2*(R:ℝ)) :
    (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5714:ℝ) ∧
    (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ) ∧
    (h.natAbs:ℝ)*((Q:ℝ)*V*g)^2 ≤ 16*(X:ℝ)^(1.9996:ℝ) ∧
    (U:ℝ)*(V:ℝ)^2*g ≤ 8*(X:ℝ)^(0.9998:ℝ) := by
  refine ⟨hq.trans (mul_le_mul_of_nonneg_left r.level (by norm_num)),?_,?_,?_⟩
  · rw [mul_assoc (4:ℝ)] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left r.area (by norm_num))
  · have hm : (Q:ℝ)*V*g ≤ 4*((L:ℝ)*R) :=
      (by rw [mul_right_comm]; exact
        (mul_le_mul hq hv (by positivity) (by positivity)).trans_eq (by ring))
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2)
      (by positivity : (0:ℝ) ≤ h.natAbs)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left r.slope (by norm_num))
  · have hpv := mul_le_mul hp hv (by positivity) (by positivity)
    rw [show (U:ℝ)*(V:ℝ)^2*g = (U:ℝ)*V*g*V by ring]
    exact hpv.trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left r.volume (by norm_num)))

end
end Linnik2.Skew

end

/- SkewRect -/
section
namespace Linnik2.Skew
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap
open MeasureTheory
noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
private theorem log_loss :
    ∀ᶠ X : ℕ in atTop, ((Nat.log 2 X : ℝ)+2)^3 ≤ 64 * (X:ℝ)^(0.000002:ℝ) := by
  have hh := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 0.000002)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hl.eventually_ge_atTop 1,
    hh.eventually_lt_const zero_lt_one] with X hX hlog hlim
  simp only [Function.comp_apply, Real.rpow_natCast] at hlim
  have hu : Real.log X ^ 3 ≤ (X:ℝ)^(0.000002:ℝ) :=
    ((div_lt_one (by positivity)).mp hlim).le
  have hb : (2:ℝ)^Nat.log 2 X ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hp := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at hp
  have hn : (Nat.log 2 X:ℝ)+2 ≤ 4*Real.log X := by
    have hm := mul_le_mul_of_nonneg_left
      (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (Nat.log 2 X))
    change 1 ≤ Real.log X at hlog
    linarith only [hp,hm,hlog]
  calc
    _ ≤ (4*Real.log X)^3 := pow_le_pow_left₀ (by positivity) hn _
    _ = 64*Real.log X^3 := by ring
    _ ≤ _ := by gcongr

private theorem exponent_cost {X n : ℕ} {C D : ℝ} (hX : 1 ≤ X) (hC : 0 < C) (hD : 0 < D)
    (ht : (n:ℝ) ≤ D*(X:ℝ)^(0.000001:ℝ))
    (hl : ((Nat.log 2 X : ℝ)+2)^3 ≤ 64 * (X:ℝ)^(0.000002:ℝ)) :
    (n:ℝ)^2 * (((Nat.log 2 X : ℝ)+2)^3 * (C * (X:ℝ)^(0.999986:ℝ))) ≤
      D^2 * 64 * C * (X:ℝ)^(0.99999:ℝ) := by
  have hx : (0:ℝ) < X := by positivity
  calc
    _ ≤ (D*(X:ℝ)^(0.000001:ℝ))^2 * (64*(X:ℝ)^(0.000002:ℝ) * (C*(X:ℝ)^(0.999986:ℝ))) := by
      gcongr
    _ = D^2 * 64 * C * (((X:ℝ)^(0.000001:ℝ))^2 * (X:ℝ)^(0.000002:ℝ) *
      (X:ℝ)^(0.999986:ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx,
        show (0.000001:ℝ)*((2:ℕ):ℝ)+0.000002+0.999986 = 0.99999 by norm_num]

theorem rect_bound (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R S : ℕ},
      Range X h L R S → RectBound (err w X h) L R S (C * (X:ℝ)^(0.99999:ℝ)) := by
  obtain ⟨C,hC,hbox⟩ := ordered_box w
  obtain ⟨D,hD,hd⟩ := InverseCompletion.farey_divisors_card_le_rpow 0.000001 (by norm_num)
  have hD0 : 0 < D := by linarith
  refine ⟨D^2*64*C, by positivity, ?_⟩
  filter_upwards [hbox,log_loss,eventually_ge_atTop 1] with X he hlog hX
  intro h L R S r
  have hv : (h.natAbs.divisors.card:ℝ) ≤ D*(X:ℝ)^(0.000001:ℝ) := by
    refine (hd h.natAbs (Int.natAbs_pos.mpr r.pos)).trans ?_
    have hh := r.shift
    gcongr
  have hc := exponent_cost hX hC hD0 hv hlog
  intro α β γ hα hβ hγ
  refine le_trans ?_ hc
  refine gcd_rect (F := err w X h) (L := L) (R := R) (S := S) r.pos (by positivity)
    (fun q v _ _ => err_vanish w X h q v) ?_ α β γ hα hβ hγ
  intro g hg t ht
  have hgh : (g:ℤ) ∣ h := Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_of_mem_divisors hg)
  refine dyadic_cut ((Nat.div_le_self ..).trans r.left) ((Nat.div_le_self ..).trans r.right)
    ((Nat.div_le_self ..).trans (r.short.trans r.right)) (by positivity) ?_
  intro Q V U hQ hV hU hq hv hu
  obtain ⟨cq,cp,cu,cv⟩ := bands r (Nat.dvd_of_mem_divisors ht) hq hv hu
  rcases le_total U V with hUV|hVU
  · obtain ⟨q,p,s,b⟩ := r.costs cq cp cv
    exact he r.pos r.shift hgh (Nat.pos_of_mem_divisors hg) hQ hV hU hUV q p s b
  · rw [mul_comm (U:ℝ)] at cp
    obtain ⟨q,p,s,b⟩ := r.costs cq cp cu
    exact swap_box (he r.pos r.shift hgh (Nat.pos_of_mem_divisors hg) hQ hU hV hVU q p s b)


end
end Linnik2.Skew

end

/- SkewTail -/
section
namespace Linnik2.Skew
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap
open MeasureTheory
noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
private theorem tail_budget {X L R S : ℕ} {h : ℤ} (hX : 1 ≤ X) (r : Range X h L R S) :
    ∑ j ∈ Ioc ⌊(X:ℝ)^(0.000004:ℝ)⌋₊ S,
      ((L:ℝ) + (R:ℝ)^2 + (1 + 6*X*(1/(j:ℝ)^2))) ≤
      15*(X:ℝ)^(0.999996:ℝ) := by
  let J := ⌊(X:ℝ)^(0.000004:ℝ)⌋₊
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := zero_lt_one.trans_le hx
  have hJ : 0 < J := Nat.floor_pos.mpr (Real.one_le_rpow hx (by norm_num))
  have hsr := (reciprocal_tail (R:=S) hJ).trans (scale_reciprocal hX)
  have hsize : ((Ioc J S).card:ℝ) ≤ S := by
    rw [Nat.card_Ioc]
    exact Nat.cast_le.mpr (Nat.sub_le S J)
  have hs : (S:ℝ) ≤ (X:ℝ)^(0.9998:ℝ) := by
    by_cases hS : S = 0
    · rw [hS, Nat.cast_zero]
      positivity
    have hr : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from (Nat.one_le_iff_ne_zero.mpr hS).trans r.short)
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)).trans r.volume
  have hdiag : ((Ioc J S).card:ℝ) * ((L:ℝ) + (R:ℝ)^2 + 1) ≤ 3*(X:ℝ)^(0.999996:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hsize (by positivity)).trans ?_
    have hj := Real.rpow_le_rpow_of_exponent_le hx (show (0.9998:ℝ) ≤ 0.999996 by norm_num)
    linarith only [hs,r.volume,r.face,hj]
  have hmain : 6*(X:ℝ)*(∑ j ∈ Ioc J S, (1:ℝ)/(j:ℝ)^2) ≤ 12*(X:ℝ)^(0.999996:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hsr (by positivity : (0:ℝ) ≤ 6*X)).trans_eq ?_
    rw [← mul_div_assoc, div_eq_iff (by positivity), mul_assoc (12:ℝ),
      ← Real.rpow_add hx0]
    norm_num
    ring
  rw [sum_add_distrib, sum_const, sum_add_distrib, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, ← Finset.mul_sum]
  change ((Ioc J S).card:ℝ) * _ + (((Ioc J S).card:ℝ) * 1 +
    6 * X * (∑ j ∈ Ioc J S, (1:ℝ)/(j:ℝ)^2)) ≤ _
  linarith only [hdiag, hmain]


lemma tail_piece (F : ℕ → ℕ → ℂ) (L R S j : ℕ) (h : S ≤ R) :
    ∑ q ∈ Icc 1 L, ∑ a ∈ (Icc 1 R).filter (j ∣ ·),
      ∑ l ∈ (Icc 1 S).filter (j ∣ ·), ‖F q (a*l)‖ ≤
    ∑ q ∈ Icc 1 L, ∑ a ∈ (Icc 1 R).filter (j ∣ ·),
      ∑ l ∈ (Icc 1 R).filter (j ∣ ·), ‖F q (a*l)‖ := by
  refine sum_le_sum fun q _ => sum_le_sum fun a _ => ?_
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Icc_subset_Icc le_rfl h)) (fun _ _ _ => norm_nonneg _)

theorem tail_actual (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R S : ℕ},
      Range X h L R S →
      restCost (actual w X h) L R S ⌊(X:ℝ)^(0.000004:ℝ)⌋₊ ≤
        C * (X:ℝ)^(0.999997:ℝ) := by
  let B := (SchwartzMap.seminorm ℝ 0 0) w + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (apply_nonneg _ _) zero_lt_one
  have hb (t : ℝ) : ‖w t‖ ≤ B :=
    (SchwartzMap.norm_le_seminorm ℝ w t).trans (le_add_of_nonneg_right zero_le_one)
  let ε := (0.000001:ℝ) / 3
  have he : 0 < ε := by norm_num [ε]
  obtain ⟨M, hM, hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow ε he
  let K := M * (3:ℝ)^ε
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hM
    (Real.one_le_rpow (by norm_num) he.le)
  have hK' := zero_lt_one.trans_le hK
  refine ⟨B * 15 * K^3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with X hX
  intro h L R S r
  let D := K * (X:ℝ)^ε
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hx he.le)
  have hd' := zero_lt_one.trans_le hd
  have hD (u : ℕ) (hu : 1 ≤ u) (hu' : u ≤ 3*X) : (u.divisors.card:ℝ) ≤ D := by
    refine (hdiv u hu).trans ?_
    unfold D K
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) hx0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu') he.le) (zero_le_one.trans hM)
  unfold restCost
  refine (sum_le_sum (fun j hj => (tail_piece _ _ _ _ j r.short).trans
    (Actual.block_bound w hw hb hd hX hD r.pos r.shift L R
      ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1)))).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (tail_budget hX r)
    (by positivity : 0 ≤ D^3)) hB.le).trans_eq ?_
  unfold D
  rw [mul_pow, ← Real.rpow_mul_natCast hx0.le,
    show (0.999997:ℝ) = 0.999996 + ε*(↑(3:ℕ):ℝ) by norm_num [ε],
    Real.rpow_add hx0]
  ring

end
end Linnik2.Skew

end

/- SkewShift -/
section
namespace Linnik2.Skew
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap
open MeasureTheory
noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms for two independent cutoffs. -/
private lemma tail_expand (F : ℕ → ℕ → ℂ) {L R S J : ℕ} (h : S ≤ R) :
    restCost F L R S J ≤ tail F L R J := by
  unfold restCost tail
  refine le_trans (sum_le_sum fun j _ => tail_piece F L R S j h) ?_
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl h)
    (fun _ _ _ => by positivity)

private theorem tail_err (w : 𝓢(ℝ, ℂ)) (X : ℕ) (h : ℤ) (L R S J : ℕ) :
    restCost (err w X h) L R S J ≤ restCost (actual w X h) L R S J +
      (X:ℝ) * ‖∫ t : ℝ, w t‖ * restCost (fun q v => (density h q v : ℂ)) L R S J := by
  unfold restCost
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun q _ => sum_le_sum fun a _ =>
    sum_le_sum fun l _ => ?_
  unfold GBLin.ShiftSum.err
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  exact le_of_eq (by ring)

private theorem combine {X A B C M : ℝ} (hx : 1 ≤ X)
    (ha : 0 < A) {J : ℕ} (hj : (J:ℝ) ≤ X^(0.000004:ℝ)) :
    J*(A * X^(0.99999:ℝ)) + (B * X^(0.999997:ℝ) + X*M*(C*X^(-(0.000003:ℝ)))) ≤
      (A+B+M*C)*X^(0.999997:ℝ) := by
  have hp : 0 < X := by linarith
  have hd : X*M*(C*X^(-(0.000003:ℝ))) = M*C*X^(0.999997:ℝ) := by
    rw [show (0.999997:ℝ) = -0.000003 + 1 by norm_num,Real.rpow_add_one hp.ne']
    ring
  rw [hd,add_mul,add_mul,add_assoc]
  refine add_le_add_left ?_ _
  calc
    _ ≤ X^(0.000004:ℝ) * (A * X^(0.99999:ℝ)) := by gcongr
    _ = A * X^(0.999994:ℝ) := by
      rw [mul_left_comm,← Real.rpow_add hp]
      norm_num
    _ ≤ A * X^(0.999997:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) ha.le

theorem uniform_masked (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R S : ℕ},
      Range X h L R S → ∀ α β γ : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      ‖masked (err w X h) L R S α β γ‖ ≤ K * (X:ℝ)^(0.999997:ℝ) := by
  obtain ⟨A,hA,hf⟩ := rect_bound w
  obtain ⟨B,hB,ht⟩ := Linnik2.Skew.tail_actual w hw
  obtain ⟨C,hC,hd⟩ := tail_density
  refine ⟨A+B+‖∫ t : ℝ, w t‖*C, by positivity, ?_⟩
  filter_upwards [hf,ht,hd,eventually_ge_atTop 1] with X hF hT hD hX
  intro h L R S r α β γ hα hβ hγ
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  let J := ⌊(X:ℝ)^(0.000004:ℝ)⌋₊
  refine (masked_bound (J := J) (by positivity) (hF r) α β γ hα hβ hγ).trans ?_
  have hc := (tail_expand (S := S) _ r.short).trans (hD r.pos r.shift r.left r.right)
  have htail := (tail_err w X h L R S J).trans (add_le_add (hT r)
    (mul_le_mul_of_nonneg_left hc (by positivity)))
  exact (add_le_add_right htail _).trans (combine hx hA (Nat.floor_le (by positivity)))

private theorem factor_norm {A : ℝ} (ha : 0 ≤ A) {s : Finset ℕ} {f : ℕ → ℂ}
    (hf : ∀ n ∈ s, ‖f n‖ ≤ A) :
    ∃ f' : ℕ → ℂ, (∀ n, ‖f' n‖ ≤ 1) ∧ ∀ n ∈ s, f n = (A:ℂ) * f' n := by
  rcases ha.eq_or_lt with ha|ha
  · subst A
    refine ⟨fun _ => 0, fun _ => by simp, fun n hn => ?_⟩
    simpa using norm_le_zero_iff.mp (hf n hn)
  refine ⟨fun n => if n ∈ s then f n / A else 0, ?_, ?_⟩
  · intro n
    dsimp only
    split
    · rename_i hn
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      exact (div_le_one ha).mpr (hf n hn)
    · simp
  · intro n hn
    simp only [hn,↓reduceIte]; rw [mul_div_cancel₀ _ (by exact_mod_cast ha.ne')]

theorem rescale {F : ℕ → ℕ → ℂ} {L R S : ℕ} {Y : ℝ}
    (hf : ∀ α β γ : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      ‖masked F L R S α β γ‖ ≤ Y)
    {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (α β γ : ℕ → ℂ) (hα : ∀ q ∈ Icc 1 L, ‖α q‖ ≤ A)
    (hβ : ∀ a ∈ Icc 1 R, ‖β a‖ ≤ B) (hγ : ∀ b ∈ Icc 1 S, ‖γ b‖ ≤ C) :
    ‖masked F L R S α β γ‖ ≤ A*B*C*Y := by
  obtain ⟨α',ha',hea⟩ := factor_norm ha hα
  obtain ⟨β',hb',heb⟩ := factor_norm hb hβ
  obtain ⟨γ',hc',hec⟩ := factor_norm hc hγ
  have eq : masked F L R S α β γ =
      ((A:ℂ)*B*C)*masked F L R S α' β' γ' := by
    unfold masked
    simp only [mul_sum]
    refine sum_congr rfl fun q hq => sum_congr rfl fun a h₁ => sum_congr rfl fun l h₂ => ?_
    rw [hea q hq,heb a h₁,hec l h₂]
    split <;> ring
  rw [eq,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hf _ _ _ ha' hb' hc') (by positivity)


/-- Uniform two-factor correlation bound with two different sieve lengths. -/
theorem shifted (w : 𝓢(ℝ, ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {L R S : ℕ},
      Range X h L R S →
      ∀ {A B C : ℝ}, 0 ≤ A → 0 ≤ B → 0 ≤ C →
      ∀ α β γ : ℕ → ℂ, (∀ q ∈ Icc 1 L, ‖α q‖ ≤ A) →
      (∀ a ∈ Icc 1 R, ‖β a‖ ≤ B) → (∀ l ∈ Icc 1 S, ‖γ l‖ ≤ C) →
      ‖masked (err w X h) L R S α β γ‖ ≤ A*B*C*(K * (X:ℝ)^(0.999997:ℝ)) := by
  obtain ⟨K,hK,hk⟩ := uniform_masked w hw
  refine ⟨K,hK,?_⟩
  filter_upwards [hk] with X hx
  intro h L R S r A B C ha hb hc
  exact rescale (hx r) ha hb hc


end
end Linnik2.Skew

end

/- SkewTensor -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
def prodCoef (R S : ℕ) (f g : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 S, if a.lcm b = q then f a * g b else 0

private theorem lcm_pairing {K : Type} [Semiring K] (R S : ℕ) (f g P : ℕ → K) :
    (∑ v ∈ Icc 1 (R*S),
      (∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 S,
        if a.lcm b = v then f a * g b else 0) * P v) =
      ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 S, f a * g b * P (a.lcm b) := by
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨ha, ha'⟩ := mem_Icc.mp ha
  obtain ⟨hb, hb'⟩ := mem_Icc.mp hb
  have hm : a.lcm b ∈ Icc 1 (R*S) := mem_Icc.mpr
    ⟨Nat.lcm_pos ha hb, (Nat.lcm_le_mul ha hb).trans (Nat.mul_le_mul ha' hb')⟩
  rw [sum_ite_eq, ite_eq_left hm]

theorem prod_series (R S : ℕ) (f g : ℕ → ℝ) (n : ℤ) :
    series (R*S) (prodCoef R S f g) n = series R f n * series S g n := by
  calc
    _ = ∑ v ∈ Icc 1 (R*S), prodCoef R S f g v * (if (v:ℤ) ∣ n then (1:ℝ) else 0) := by
      simp only [series, mul_ite, mul_one, mul_zero]
    _ = _ := by
      unfold prodCoef
      rw [lcm_pairing, series, series, sum_mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp only [Int.natCast_dvd, Nat.lcm_dvd_iff]
      by_cases ha : a ∣ n.natAbs <;> by_cases hb : b ∣ n.natAbs <;> simp [ha, hb]

private theorem gcd_recover {a g l : ℕ} (hg : g ∈ a.divisors) (hc : a.Coprime l) :
    (g*l).gcd a = g := by
  rw [Nat.Coprime.gcd_mul_right_cancel _ hc.symm, Nat.gcd_eq_left (Nat.mem_divisors.mp hg).1]

private theorem lcm_recover {a b : ℕ} (ha : 0 < a) :
    a.lcm b = a * (b / b.gcd a) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right b ha)
  rw [Nat.gcd_comm b a, Nat.gcd_mul_lcm, mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

private theorem reindex_row {a R : ℕ} (ha : 0 < a) (c : ℂ) (f P : ℕ → ℂ)
    (hz : ∀ d : ℕ, R < d → f d = 0)
    (hs : ∀ d : ℕ, ¬ Squarefree d → f d = 0) :
    (∑ b ∈ Icc 1 R, c * f b * P (a.lcm b)) =
      ∑ l ∈ Icc 1 R, if a.Coprime l then c * (∑ g ∈ a.divisors, f (g*l)) * P (a*l)
        else 0 := by
  rw [← sum_filter]
  simp only [mul_sum, sum_mul]
  rw [← sum_product']
  refine sum_bij_ne_zero (fun b _ _ => (b / b.gcd a, b.gcd a)) ?_ ?_ ?_ ?_
  · intro b hb hne
    obtain ⟨hb, hb'⟩ := mem_Icc.mp hb
    have hsf : Squarefree b := by
      by_contra h
      exact hne (by rw [hs b h, mul_zero, zero_mul])
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.div_pos (Nat.gcd_le_left a hb) (Nat.gcd_pos_of_pos_right b ha),
        (Nat.div_le_self _ _).trans hb'⟩, (Nat.coprime_div_gcd_of_squarefree hsf).symm⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, ha.ne'⟩⟩
  · intro b _ _ b' _ _ heq
    have h := congrArg (fun p : ℕ × ℕ => p.2*p.1) heq
    simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] using h
  · rintro ⟨l,g⟩ hlg hne
    obtain ⟨hl, hg⟩ := mem_product.mp hlg
    obtain ⟨hl, hc⟩ := mem_filter.mp hl
    have hgc := gcd_recover hg hc
    have hgl : g * l ∈ Icc 1 R := by
      refine mem_Icc.mpr ⟨Nat.mul_pos (Nat.pos_of_mem_divisors hg) (mem_Icc.mp hl).1, ?_⟩
      by_contra! h
      exact hne (by simp only [hz _ h, mul_zero, zero_mul])
    refine ⟨g*l, hgl, ?_, ?_⟩
    · rw [lcm_recover ha, hgc, Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors hg)]
      exact hne
    · rw [hgc, Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors hg)]
  · intro b _ _
    simp only [lcm_recover ha, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]


theorem prod_reindex (R S : ℕ) (f g : ℕ → ℝ)
    (hz : ∀ d : ℕ, S < d → g d = 0)
    (hs : ∀ d : ℕ, ¬ Squarefree d → g d = 0) (P : ℕ → ℂ) :
    (∑ v ∈ Icc 1 (R*S), (prodCoef R S f g v:ℂ) * P v) =
      ∑ a ∈ Icc 1 R, ∑ l ∈ Icc 1 S,
        if a.Coprime l then
          (f a:ℂ) * (∑ d ∈ a.divisors, (g (d*l):ℂ)) * P (a*l)
        else 0 := by
  simp only [prodCoef, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero,
    Complex.ofReal_mul]
  rw [lcm_pairing]
  refine sum_congr rfl fun a ha => reindex_row (R := S) (mem_Icc.mp ha).1 (f a : ℂ)
      (fun d => (g d:ℂ)) P ?_ ?_
  · intro d hd
    rw [hz d hd, Complex.ofReal_zero]
  · intro d hd
    rw [hs d hd, Complex.ofReal_zero]


end
end Linnik2.Skew

end

/- SkewPhase -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
def lhs (f : ℕ → ℝ) (R s : ℕ) (t : ℝ) (a : ℕ) : ℂ :=
  (f a:ℂ) * ∑ g ∈ a.divisors, right R s t g

private theorem ee_mul (s t : ℝ) : ee (s+t) = ee s * ee t := by
  unfold ee
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

private theorem phase_decomp {g l s : ℕ} (hg : 0 < g) (hl : 0 < l) (hs : 0 < s)
    (R : ℕ) (t : ℝ) :
    ee (t * (log ((g:ℝ)*l*s) / log R)) =
      ee (t * (log s / log R)) * ee (t * (log g / log R)) * ee (t * (log l / log R)) := by
  rw [← ee_mul,← ee_mul,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
  congr 1
  ring

private def active (R s g l : ℕ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  if s.Coprime g ∧ s.Coprime l then
    (divwt g:ℂ) * divwt l * (ψ t * ee (t * (log ((g:ℝ)*l*s) / log R)))
  else 0

private theorem active_int {ψ : ℝ → ℂ} (hp : Integrable ψ) (R s g l : ℕ) :
    Integrable (active R s g l ψ) := by
  unfold active
  split_ifs with h
  · apply Integrable.const_mul
    apply hp.mul_bdd (c := 1)
    · exact Continuous.aestronglyMeasurable (by unfold ee; fun_prop)
    · exact Filter.Eventually.of_forall (fun _ => (ee_norm _).le)
  · exact integrable_zero _ _ _

private theorem active_inverse {u : ℝ → ℝ} {ψ : ℝ → ℂ}
    (hi : ∀ x : ℝ, (u x : ℂ) = ∫ t : ℝ, ψ t * ee (t*x)) (R s g l : ℕ) :
    (∫ t, active R s g l ψ t) = (divwt g:ℂ)*divwt l *
      (if s.Coprime g ∧ s.Coprime l then (u (log ((g:ℝ)*l*s) / log R):ℂ) else 0) := by
  unfold active
  split_ifs with h
  · rw [hi,integral_const_mul]
  · simp

def joined (f : ℕ → ℝ) (R s a l : ℕ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  (ψ t * ee (t * (log s / log R))) * (lhs f R s t a * right R s t l)

private theorem joined_eq (f : ℕ → ℝ) (R a : ℕ) {s l : ℕ} (ψ : ℝ → ℂ)
    (hs : 0 < s) (hl : 0 < l) (t : ℝ) :
    joined f R s a l ψ t = (f a:ℂ) * ∑ g ∈ a.divisors, active R s g l ψ t := by
  unfold joined lhs right
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun g hg => ?_
  unfold active
  rw [phase_decomp (Nat.pos_of_mem_divisors hg) hl hs]
  split_ifs <;> first | ring1 | tauto

theorem joined_integrable (f : ℕ → ℝ) (R a : ℕ) {s l : ℕ} {ψ : ℝ → ℂ}
    (hp : Integrable ψ) (hs : 0 < s) (hl : 0 < l) :
    Integrable (joined f R s a l ψ) := by
  rw [show joined f R s a l ψ = _ from funext (joined_eq f R a ψ hs hl)]
  exact (integrable_finsetSum _ (fun g _ => active_int hp R s g l)).const_mul _

theorem joined_inverse (f : ℕ → ℝ) {u : ℝ → ℝ} {ψ : ℝ → ℂ}
    (hp : Integrable ψ) (hi : ∀ x : ℝ, (u x : ℂ) = ∫ t : ℝ, ψ t * ee (t*x))
    (R : ℕ) {a l : ℕ} (hl : 0 < l) (hc : a.Coprime l) :
    (∑ s ∈ Icc 1 R, (factor s:ℂ) * ∫ t, joined f R s a l ψ t) =
      (f a:ℂ) * ∑ g ∈ a.divisors, (coef u R (g*l):ℂ) := by
  calc
    _ = ∑ s ∈ Icc 1 R, ∑ g ∈ a.divisors,
          (f a:ℂ) * ((factor s:ℂ) * ∫ t, active R s g l ψ t) := by
      refine sum_congr rfl fun s hs => ?_
      have hs' : 0 < s := (mem_Icc.mp hs).1
      simp only [joined_eq f R a ψ hs' hl,integral_const_mul]
      rw [integral_finsetSum _ (fun g _ => active_int hp R s g l)]
      simp only [mul_sum]
      exact sum_congr rfl fun g _ => by ring
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun g hg => ?_
      rw [coef_mul u R (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_divisors hg) hc)]
      push_cast
      simp only [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [active_inverse hi]
      split <;> push_cast <;> ring


end
end Linnik2.Skew

end

/- SkewWeights -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
theorem mu_le (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

theorem totient_le_cost {n : ℕ} (hn : 0 < n) :
    (n:ℝ) / n.totient ≤ (n.divisors.card:ℝ) := by
  have ht := Nat.totient_pos.mpr hn
  rw [div_le_iff₀ (by positivity)]
  have h : n ≤ n.divisors.card * n.totient := calc
    _ = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      exact sum_le_sum fun d hd =>
        Nat.le_of_dvd ht (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by rw [sum_const, smul_eq_mul]
  exact_mod_cast h

theorem cost_divwt {n : ℕ} (hn : 0 < n) :
    |divwt n| ≤ (n.divisors.card:ℝ) := by
  rw [divwt, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast]
  exact (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (mu_le n)) (by positivity)).trans
      (totient_le_cost hn)

theorem cost_factor {n : ℕ} (hn : 0 < n) :
    |factor n| ≤ (n.divisors.card:ℝ) * (1 / (n:ℝ)) := by
  rw [factor, abs_div, abs_pow, Nat.abs_cast]
  have hm := pow_le_one₀ (abs_nonneg _) (mu_le n) (n := 2)
  calc
    _ ≤ (1:ℝ) / n.totient := div_le_div_of_nonneg_right hm (by positivity)
    _ = (n:ℝ) / n.totient * (1/n) := by
      have ht := Nat.totient_pos.mpr hn
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (totient_le_cost hn) (by positivity)

theorem cost_phase (R s : ℕ) (t : ℝ) {l : ℕ} (hl : 0 < l) :
    ‖right R s t l‖ ≤ (l.divisors.card:ℝ) := by
  unfold right
  split
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖ee (t * (log l / log R))‖ = 1 from
        Dwork.Tau.Mean.Geom.norm_expo _, mul_one]
    exact cost_divwt hl
  · rw [norm_zero]
    positivity

structure Budget (R : ℕ) (B : ℝ) : Prop where
  one : 1 ≤ B
  div : ∀ n ∈ Icc 1 (R^2), (n.divisors.card : ℝ) ≤ B
  harmonic : (∑ n ∈ Icc 1 R, 1/(n:ℝ)) ≤ B

theorem Budget.short {R : ℕ} {B : ℝ} (H : Budget R B)
    {n : ℕ} (hn : n ∈ Icc 1 R) : (n.divisors.card : ℝ) ≤ B :=
  H.div n (mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans (Nat.le_self_pow
    (by decide : 2 ≠ 0) R)⟩)

theorem Budget.mass {R : ℕ} {B : ℝ} (H : Budget R B) :
    (∑ s ∈ Icc 1 R, |factor s|) ≤ B^2 := by
  have hB := zero_le_one.trans H.one
  calc
    _ ≤ ∑ s ∈ Icc 1 R, B * (1/(s:ℝ)) := by
      refine sum_le_sum fun s hs => (cost_factor (mem_Icc.mp hs).1).trans ?_
      exact mul_le_mul_of_nonneg_right (H.short hs) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sq]
      exact mul_le_mul_of_nonneg_left H.harmonic hB

theorem Budget.coefficient {R : ℕ} {B : ℝ} (H : Budget R B)
    {u : ℝ → ℝ} (hu : ∀ x, |u x| ≤ 1) {n : ℕ} (hn : n ∈ Icc 1 R) :
    |coef u R n| ≤ B^3 := by
  have hB := zero_le_one.trans H.one
  rw [coef, abs_mul, pow_succ']
  apply mul_le_mul ((cost_divwt (mem_Icc.mp hn).1).trans (H.short hn)) _
    (abs_nonneg _) hB
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ H.mass)
  refine sum_le_sum fun s _ => ?_
  split
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu _)
  · rw [abs_zero]
    exact abs_nonneg _

theorem Budget.left_cost {R : ℕ} {B : ℝ} (H : Budget R B)
    {u : ℝ → ℝ} (hu : ∀ x, |u x| ≤ 1) (S s : ℕ) (t : ℝ) {a : ℕ} (ha : a ∈ Icc 1 R) :
    ‖lhs (coef u R) S s t a‖ ≤ B^5 := by
  have hB := zero_le_one.trans H.one
  have he : (∑ g ∈ a.divisors, ‖right S s t g‖) ≤ B^2 := calc
    _ ≤ ∑ _g ∈ a.divisors, B := by
      apply sum_le_sum
      intro g hg
      have hd := Nat.dvd_of_mem_divisors hg
      have hp := (mem_Icc.mp ha).1
      have hg' := Nat.pos_of_dvd_of_pos hd hp
      exact (cost_phase _ _ _ hg').trans
        (H.short (mem_Icc.mpr ⟨hg', (Nat.le_of_dvd hp hd).trans (mem_Icc.mp ha).2⟩))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, sq]
      exact mul_le_mul_of_nonneg_right (H.short ha) hB
  change ‖(coef u R a : ℂ) * ∑ g ∈ a.divisors, right S s t g‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show (5:ℕ) = 3+2 from rfl, pow_add]
  exact mul_le_mul (H.coefficient hu ha) ((norm_sum_le _ _).trans he)
    (norm_nonneg _) (by positivity)


theorem budget_exists (η : ℝ) (hη : 0 < η) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ R : ℕ, 2 ≤ R → Budget R (M * (R:ℝ)^η) := by
  obtain ⟨D, hD, hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow (η / 2)
    (by positivity)
  let M := max D (1 + η⁻¹)
  have hM : 1 ≤ M := hD.trans (le_max_left _ _)
  refine ⟨M, hM, ?_⟩
  intro R hR
  have h₁ : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have h₂ := Real.one_le_rpow h₁ hη.le
  refine ⟨one_le_mul_of_one_le_of_one_le hM h₂, ?_, ?_⟩
  · intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    refine (hdiv n hn₁).trans (mul_le_mul (le_max_left _ _) ?_ (by positivity)
      (zero_le_one.trans hM))
    have hn' : (n:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast hn₂
    refine (Real.rpow_le_rpow (by positivity) hn' (by positivity : 0 ≤ η / 2)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity), show ((2 : ℕ):ℝ) * (η / 2) = η by
      push_cast; ring]
  have hh := harmonic_le_one_add_log R
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  simp only [one_div]
  refine hh.trans ?_
  calc
    _ ≤ (1 + η⁻¹) * (R:ℝ)^η :=
      (add_le_add h₂ (Real.log_le_rpow_div (Nat.cast_nonneg R) hη)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end
end Linnik2.Skew

end

/- SkewCost -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
theorem Budget.tensor_cost {R S : ℕ} {B : ℝ} (H : Budget R B)
    (K : Budget S B) (hs : S ≤ R)
    {u v : ℝ → ℝ} (hv : ∀ x, |v x| ≤ 1) (hu : ∀ x, |u x| ≤ 1) {q : ℕ} (hq : q ∈ Icc 1 (R*S)) :
    |prodCoef R S (coef u R) (coef v S) q| ≤ B^8 := by
  have hB := zero_le_one.trans H.one
  let f (a : ℕ) : ℝ := if a ∣ q then B^3 else 0
  have hf (a : ℕ) : 0 ≤ f a := by unfold f; split <;> positivity
  have hsum : (∑ a ∈ Icc 1 R, f a) ≤ B^4 := by
    have hs' : (Icc 1 R).filter (· ∣ q) ⊆ q.divisors := fun _ h =>
      Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, (show 0 < q from (mem_Icc.mp hq).1).ne'⟩
    have hc : (((Icc 1 R).filter (· ∣ q)).card:ℝ) ≤ B :=
      (Nat.cast_le.mpr (card_le_card hs')).trans (H.div _ (Icc_subset_Icc le_rfl (by rw [sq]; exact Nat.mul_le_mul_left R hs) hq))
    unfold f
    rw [← sum_filter, sum_const, nsmul_eq_mul, pow_succ' B 3]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  unfold prodCoef
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 S, f a * f b := by
      refine sum_le_sum fun a ha => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun b hb => ?_)
      split
      next he =>
        have h₁ := he ▸ Nat.dvd_lcm_left a b
        have h₂ := he ▸ Nat.dvd_lcm_right a b
        rw [abs_mul]
        simp only [f, h₁, h₂, ite_true]
        exact mul_le_mul (H.coefficient hu ha) (K.coefficient hv hb)
          (abs_nonneg _) (by positivity)
      next => rw [abs_zero]; exact mul_nonneg (hf a) (hf b)
    _ ≤ _ := by
      simp_rw [← mul_sum, ← sum_mul]
      rw [show (8:ℕ) = 4+4 from rfl, pow_add]
      have hshort : ∑ b ∈ Icc 1 S, f b ≤ B^4 :=
        (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hs)
          (fun i _ _ => hf i)).trans hsum
      exact mul_le_mul hsum hshort (sum_nonneg fun a _ => hf a) (by positivity)

lemma Budget.smaller {R S : ℕ} {B : ℝ} (H : Budget R B) (hS : S ≤ R) : Budget S B := by
  refine ⟨H.one,fun n hn => H.div n
    (Icc_subset_Icc le_rfl (Nat.pow_le_pow_left hS 2) hn),?_⟩
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hS)
    (fun _ _ _ => by positivity)).trans H.harmonic

theorem costs (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u v : ℝ → ℝ) (R S : ℕ), 2 ≤ R → S ≤ R →
      (∀ x : ℝ, |u x| ≤ 1) → (∀ x : ℝ, |v x| ≤ 1) →
      (∀ q ∈ Icc 1 (R*S), |prodCoef R S (coef u R) (coef v S) q| ≤ C*(R:ℝ)^ε) ∧
      (∀ (s : ℕ) (t : ℝ), ∀ a ∈ Icc 1 R, ‖lhs (coef u R) S s t a‖ ≤ C*(R:ℝ)^ε) ∧
      (∀ (s : ℕ) (t : ℝ), ∀ l ∈ Icc 1 S, ‖right S s t l‖ ≤ C*(R:ℝ)^ε) ∧
      (∑ s ∈ Icc 1 S, |factor s|) ≤ C*(R:ℝ)^ε := by
  obtain ⟨M,hM,hm⟩ := budget_exists (ε/8) (by positivity)
  refine ⟨M^8, one_le_pow₀ hM, ?_⟩
  intro u v R S hR hS hu hv
  let B := M * (R:ℝ)^(ε/8)
  have H : Budget R B := hm R hR
  have K := H.smaller hS
  have he : B^8 = M^8 * (R:ℝ)^ε := by
    unfold B
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
      show ε / 8 * ((8:ℕ):ℝ) = ε by push_cast; ring]
  rw [← he]
  refine ⟨fun _ hq => H.tensor_cost K hS hv hu hq, ?_, ?_, ?_⟩
  · exact fun s t _ ha => (H.left_cost hu S s t ha).trans
      (pow_le_pow_right₀ H.one (by decide))
  · exact fun s t _ hl => (cost_phase S s t (mem_Icc.mp hl).1).trans
      ((K.short hl).trans (le_self_pow₀ H.one (by decide)))
  · exact K.mass.trans (pow_le_pow_right₀ H.one (by decide))


end
end Linnik2.Skew

end

/- SkewSplit -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
private def triples (R S : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Icc 1 (R*S) ×ˢ Icc 1 R ×ˢ Icc 1 S

private def weight (α : ℕ → ℝ) (P : ℕ → ℕ → ℂ) (z : ℕ × ℕ × ℕ) : ℂ :=
  if z.2.1.Coprime z.2.2 then (α z.1:ℂ) * P z.1 (z.2.1*z.2.2) else 0

private theorem reindex_test (f : ℕ → ℝ) (u : ℝ → ℝ) {R S : ℕ} (hS : 2 ≤ S)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (α : ℕ → ℝ) (P : ℕ → ℕ → ℂ) :
    bilinear (R*S) α (prodCoef R S f (coef u S)) P =
      ∑ z ∈ triples R S, weight α P z *
        ((f z.2.1:ℂ) * ∑ g ∈ z.2.1.divisors, (coef u S (g*z.2.2):ℂ)) := by
  unfold bilinear triples weight
  simp only [sum_product]
  refine sum_congr rfl fun q _ => ?_
  simp only [mul_assoc (α q:ℂ), ← mul_sum]
  rw [prod_reindex R S f (coef u S) (fun _ hd => coef_zero u hS hu hd)
    (fun _ hd => coef_of_not_squarefree u S hd) (P q)]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  split <;> ring

def partForm (f : ℕ → ℝ) (R S s : ℕ) (ψ : ℝ → ℂ) (α : ℕ → ℝ)
    (P : ℕ → ℕ → ℂ) (t : ℝ) : ℂ :=
  ψ t * ee (t * (log s / log S)) *
    masked P (R*S) R S (fun q => (α q:ℂ)) (lhs f S s t) (right S s t)

private theorem separate_integral (f : ℕ → ℝ) (R S : ℕ) {s : ℕ}
    (hs : 0 < s) {ψ : ℝ → ℂ} (hp : Integrable ψ)
    (α : ℕ → ℝ) (P : ℕ → ℕ → ℂ) :
    (∫ t, partForm f R S s ψ α P t) =
      ∑ z ∈ triples R S, weight α P z * ∫ t, joined f S s z.2.1 z.2.2 ψ t := by
  have hf (z) (hz : z ∈ triples R S) :
      Integrable (fun t => weight α P z * joined f S s z.2.1 z.2.2 ψ t) := by
    have hl := (mem_Icc.mp (mem_product.mp (mem_product.mp hz).2).2).1
    exact (joined_integrable f S z.2.1 hp hs hl).const_mul _
  rw [← show (∫ t, ∑ z ∈ triples R S, weight α P z * joined f S s z.2.1 z.2.2 ψ t) =
      ∑ z ∈ triples R S, weight α P z * ∫ t, joined f S s z.2.1 z.2.2 ψ t by
    rw [integral_finsetSum _ hf]
    exact sum_congr rfl fun _ _ => integral_const_mul _ _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  unfold triples weight joined partForm masked
  simp only [sum_product,mul_sum]
  refine sum_congr rfl fun q _ => sum_congr rfl fun a _ => sum_congr rfl fun l _ => ?_
  split <;> ring

theorem split_test (f : ℕ → ℝ) {u : ℝ → ℝ} {R S : ℕ} (hR : 2 ≤ S)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0)
    {ψ : ℝ → ℂ} (hp : Integrable ψ)
    (hi : ∀ x : ℝ, (u x : ℂ) = ∫ t : ℝ, ψ t * ee (t*x))
    (α : ℕ → ℝ) (P : ℕ → ℕ → ℂ) :
    bilinear (R*S) α (prodCoef R S f (coef u S)) P =
      ∑ s ∈ Icc 1 S, (factor s:ℂ) * ∫ t, partForm f R S s ψ α P t := by
  rw [reindex_test f u hR hu]
  calc
    _ = ∑ z ∈ triples R S, ∑ s ∈ Icc 1 S,
        (factor s:ℂ) * (weight α P z * ∫ t, joined f S s z.2.1 z.2.2 ψ t) := by
      refine sum_congr rfl fun z hz => ?_
      by_cases h : z.2.1.Coprime z.2.2
      · have hl := (mem_Icc.mp (mem_product.mp (mem_product.mp hz).2).2).1
        rw [← joined_inverse f hp hi S hl h,mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      · have hw : weight α P z = 0 := by simp [weight,h]
        simp only [hw,zero_mul,mul_zero,sum_const_zero]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun s hs => ?_
      rw [separate_integral f R S (mem_Icc.mp hs).1 hp,mul_sum]


end
end Linnik2.Skew

end

/- SkewTransfer -/
section
namespace Linnik2.Skew
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
theorem transfer (f : ℕ → ℝ) {u : ℝ → ℝ} {R S : ℕ} (hR : 2 ≤ S)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0)
    {ψ : ℝ → ℂ} (hp : Integrable ψ)
    (hi : ∀ x : ℝ, (u x : ℂ) = ∫ t : ℝ, ψ t * ee (t*x))
    {α : ℕ → ℝ} {P : ℕ → ℕ → ℂ} {D Y : ℝ} (hd : 0 ≤ D) (hy : 0 ≤ Y)
    (hα : ∀ q ∈ Icc 1 (R*S), |α q| ≤ D)
    (hl : ∀ (s : ℕ) (t : ℝ), ∀ a ∈ Icc 1 R, ‖lhs f S s t a‖ ≤ D)
    (hr : ∀ (s : ℕ) (t : ℝ), ∀ l ∈ Icc 1 S, ‖right S s t l‖ ≤ D)
    (hf : (∑ s ∈ Icc 1 S, |factor s|) ≤ D)
    (hs : ∀ α β γ : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      ‖masked P (R*S) R S α β γ‖ ≤ Y) :
    ‖bilinear (R*S) α (prodCoef R S f (coef u S)) P‖ ≤ (∫ t, ‖ψ t‖) * D^4 * Y := by
  have hα' (q : ℕ) (hq : q ∈ Icc 1 (R*S)) : ‖(α q:ℂ)‖ ≤ D := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hα q hq
  have step (s : ℕ) : ‖∫ t, partForm f R S s ψ α P t‖ ≤
      (∫ t, ‖ψ t‖) * (D*D*D*Y) := by
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hp.norm.mul_const _)
    refine Eventually.of_forall fun t => ?_
    rw [partForm,norm_mul,norm_mul,ee_norm,mul_one]
    exact mul_le_mul_of_nonneg_left
      (rescale hs hd hd hd _ _ _ hα' (hl s t) (hr s t)) (norm_nonneg _)
  rw [split_test f hR hu hp hi]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ Icc 1 S, |factor s| * ((∫ t, ‖ψ t‖) * (D*D*D*Y)) := by
      refine sum_le_sum fun s _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (step s) (abs_nonneg _)
    _ ≤ D * ((∫ t, ‖ψ t‖) * (D*D*D*Y)) := by
      rw [← sum_mul]
      have h : 0 ≤ ∫ t, ‖ψ t‖ := integral_nonneg (fun _ => norm_nonneg _)
      exact mul_le_mul_of_nonneg_right hf (by positivity)
    _ = _ := by ring

end
end Linnik2.Skew

end

/- FlatSelberg -/
section
namespace Linnik2.Skew.UnitHeight
open Filter Finset Real MeasureTheory GBLin GBLin.ShiftSel GBLin.ShiftDisp
open scoped SchwartzMap ContDiff

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
def mixed (u v : ℝ → ℝ) (R S n : ℕ) : ℝ := Bsum u R n * Bsum v S n

theorem raw_identity (u v : ℝ → ℝ) (hu : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (hv : ∀ x : ℝ, 1 ≤ x → v x = 0)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    {X R S T : ℕ} (hX : 1 ≤ X) (hR : 2 ≤ R) (hS : 2 ≤ S) (hT : 1 ≤ T)
    (hm : ∀ d ∈ Icc 1 (R*S), d ∣ T) (h : ℤ) :
    bilinear (R*S) (prodCoef R S (coef u R) (coef v S))
        (prodCoef R S (coef u R) (coef v S)) (ShiftSum.err w X h) =
      (∑' n : ℤ, w ((n:ℝ)/X) * (mixed u v R S n.natAbs:ℂ) *
        (mixed u v R S (n+h).natAbs:ℂ)) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        mixed u v R S j * mixed u v R S ((j:ℤ)+h).natAbs:ℝ) / T : ℝ) := by
  rw [lift w hw hX hT hm]
  simp only [mixed,prod_series,← bsum_series u hR hu,← bsum_series v hS hv,Int.natAbs_natCast]

private theorem powers {M D K X R : ℝ}
    (hm : 0 ≤ M) (hd : 1 ≤ D) (hk : 0 < K) (hx : 1 ≤ X) (hr : 0 ≤ R)
    (hr' : R ≤ X) :
    M * (D * R^(0.00000025:ℝ))^4 * (K * X^(0.999997:ℝ)) ≤
      ((M+1)*D^4*K)*X^(0.999998:ℝ) := by
  have hxp : 0 < X := by linarith
  have hp : R^(0.00000025:ℝ) ≤ X^(0.00000025:ℝ) :=
    Real.rpow_le_rpow hr hr' (by norm_num)
  have hpow : (X^(0.00000025:ℝ))^4 * X^(0.999997:ℝ) = X^(0.999998:ℝ) := by
    rw [← Real.rpow_mul_natCast hxp.le, ← Real.rpow_add hxp]
    norm_num
  calc
    _ ≤ (M+1) * (D * X^(0.00000025:ℝ))^4 * (K * X^(0.999997:ℝ)) := by
      gcongr
      linarith
    _ = ((M+1)*D^4*K)*((X^(0.00000025:ℝ))^4 * X^(0.999997:ℝ)) := by ring
    _ = _ := by rw [hpow]


/-- Asymmetric Selberg pair. Only the short second factor needs a smooth cutoff. -/
theorem raw_shifted (u v : ℝ → ℝ) (hs : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hv : ∀ x : ℝ, 1 ≤ x → v x = 0)
    (hu' : ∀ x : ℝ, |u x| ≤ 1) (hv' : ∀ x : ℝ, |v x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S T : ℕ},
      Range X h (R*S) R S → 2 ≤ S →
      1 ≤ T → (∀ d ∈ Icc 1 (R*S), d ∣ T) →
      ‖(∑' n : ℤ, w ((n:ℝ)/X) * (mixed u v R S n.natAbs:ℂ) *
        (mixed u v R S (n+h).natAbs:ℂ)) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        mixed u v R S j * mixed u v R S ((j:ℤ)+h).natAbs:ℝ) / T : ℝ)‖ ≤
        C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨ψ,hψ,hp,hi⟩ := pieceC v hs hc
  have hint : Integrable ψ := (integrable_norm_iff hψ.aestronglyMeasurable).mp
    (by simpa using hp 0)
  obtain ⟨D,hD,hd⟩ := costs 0.00000025 (by norm_num)
  obtain ⟨K,hK,hk⟩ := uniform_masked w hw
  have hd' := zero_lt_one.trans_le hD
  have hm : 0 ≤ ∫ t, ‖ψ t‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨((∫ t, ‖ψ t‖)+1)*D^4*K,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X hb hX
  intro h R S T r hS hT hmul
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hR := hS.trans r.short
  obtain ⟨hα,hl,hr,hf⟩ := hd u v R S hR r.short hu' hv'
  rw [← raw_identity u v hu hv w hw hX hR hS hT hmul]
  have hc' := transfer (coef u R) hS hv hint hi (by positivity) (by positivity)
    hα hl hr hf (hb r)
  exact hc'.trans (powers hm hD hK hx (by positivity) (by exact_mod_cast r.right))


end
end Linnik2.Skew.UnitHeight

end

/- FlatLengths -/
section
namespace Linnik2.Skew.UnitHeight
open Real
open scoped SchwartzMap

noncomputable section

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
/-- The complete area and slope conditions imply the rectangular bound and
permit different smooth sieve lengths. -/
theorem lengths {X R S : ℕ} {h : ℤ} {r s η : ℝ}
    (hX : 1 ≤ X) (hh : h ≠ 0) (hS : S ≤ R)
    (hs : 0 ≤ s) (he : 0 ≤ η) (he' : η ≤ 1)
    (hR : (R:ℝ) ≤ (X:ℝ)^r) (hT : (S:ℝ) ≤ (X:ℝ)^s)
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^η)
    (hp : r+s ≤ 0.5999) (hc : 2*r+s+η ≤ 0.9998)
    (hq : 3*r+4*s ≤ 1.9998) (hd : 2*r+5*s ≤ 1.9998) :
    Range X h (R*S) R S := by
  have x : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have y : 0 < (X:ℝ) := by positivity
  have m : ((R*S:ℕ):ℝ) ≤ (X:ℝ)^(r+s) := by
    rw [Nat.cast_mul, Real.rpow_add y]
    exact mul_le_mul hR hT (by positivity) (by positivity)
  have n : ((R*S:ℕ):ℝ)*R ≤ (X:ℝ)^(r+s+r) := by
    rw [Real.rpow_add y]
    exact mul_le_mul m hR (by positivity) (by positivity)
  have l := m.trans (Real.rpow_le_rpow_of_exponent_le x hp)
  have v := n.trans (Real.rpow_le_rpow_of_exponent_le x
    (show r+s+r ≤ 0.9998 by linarith))
  refine ⟨hh,?_,?_,?_,hS,l,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast ha.trans (Real.rpow_le_self_of_one_le x he')
  · exact_mod_cast l.trans (Real.rpow_le_self_of_one_le x (by norm_num))
  · have hle : r ≤ 1 := by linarith
    exact_mod_cast hR.trans (Real.rpow_le_self_of_one_le x hle)
  · rw [mul_comm, ← Nat.cast_mul]
    exact l
  · refine (mul_le_mul ha n (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add y]
    apply Real.rpow_le_rpow_of_exponent_le x
    linarith
  · calc
      _ ≤ ((X:ℝ)^(r+s))^2*((X:ℝ)^s)^2*((X:ℝ)^r) := by gcongr
      _ ≤ _ := by
        simp only [← Real.rpow_mul_natCast y.le, ← Real.rpow_add y]
        apply Real.rpow_le_rpow_of_exponent_le x
        push_cast
        linarith
  · calc
      _ ≤ ((X:ℝ)^(r+s))*((X:ℝ)^s)^4*((X:ℝ)^r) := by gcongr
      _ ≤ _ := by
        simp only [← Real.rpow_mul_natCast y.le, ← Real.rpow_add y]
        apply Real.rpow_le_rpow_of_exponent_le x
        push_cast
        linarith
  · rw [Nat.cast_mul] at v
    exact le_trans (le_of_eq (by ring)) v
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS)
      (Nat.cast_nonneg (R*S))).trans v

theorem short {X R S : ℕ} {h : ℤ}
    (hX : 1 ≤ X) (hh : h ≠ 0) (hS : S ≤ R)
    (hR : (R:ℝ) ≤ (X:ℝ)^(0.3998:ℝ)) (hT : (S:ℝ) ≤ (X:ℝ)^(0.2:ℝ))
    (ha : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0001:ℝ)) :
    Range X h (R*S) R S :=
  lengths hX hh hS (by norm_num) (by norm_num) (by norm_num) hR hT ha
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


end
end Linnik2.Skew.UnitHeight

end
