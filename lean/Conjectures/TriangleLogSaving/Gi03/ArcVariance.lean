import Conjectures.TriangleLogSaving.Fb11.Coef
import Conjectures.TriangleLogSaving.Gi03.HAssembly

/- Adapted under Apache-2.0 from goldbach-proofs, Fb11/Variance and
   Fb11/Coef, revision 3ce03507647e. The local estimate now applies
   to every interval at an integer translate of a reduced fraction. -/
noncomputable section
namespace GIB.Arc
open Filter Finset MeasureTheory FB11
open scoped Classical

private lemma e_shift (t : ℝ) (m : ℕ) (z : ℤ) :
    e (m * (t + z)) = e (m * t) := by
  have h : ((2 * Real.pi * ((m:ℝ) * (t + z)) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * ((m:ℝ) * t) : ℝ) : ℂ) * Complex.I +
      ((m * z : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  unfold e
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem model_shift (W : ℝ → ℝ) (Y q : ℕ) (t : ℝ) (z : ℤ) :
    M W Y q (t + z) = M W Y q t := by
  unfold M
  simp only [e_shift]

private theorem prime_shift (W : ℝ → ℝ) (Y : ℕ) (t : ℝ) (z : ℤ) :
    P W Y (t + z) = P W Y t := by
  unfold P
  simp only [e_shift]

private theorem variance_period (W : ℝ → ℝ) (Y : ℕ) (β : ℝ) :
    P W Y (1+β) = P W Y β := by
  simpa only [Int.cast_one, add_comm] using prime_shift W Y β 1

private theorem variance_repr (W : ℝ → ℝ) (Y : ℕ) {a q : ℕ}
    (ha : a ≤ q) (hac : Nat.Coprime a q) :
    ∃ b ∈ (Icc 1 q).filter (fun j => Nat.Coprime j q), ∀ β : ℝ,
      P W Y ((a:ℝ)/q+β) = P W Y ((b:ℝ)/q+β) := by
  by_cases ha0 : a = 0
  · subst a
    have hq1 : q = 1 := by simpa only [Nat.coprime_zero_left] using hac
    subst q
    refine ⟨1, by simp, fun β => ?_⟩
    simpa only [Nat.cast_zero,Nat.cast_one,zero_div,div_one,zero_add] using
      (variance_period W Y β).symm
  exact ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero ha0,ha⟩,hac⟩,fun _ => rfl⟩

private def variance_part (W : ℝ → ℝ) (Y q b : ℕ) (β : ℝ) : ℝ :=
  ‖P W Y ((b:ℝ)/q+β) - M W Y q β‖^2

private theorem variance_cont (W : ℝ → ℝ) (Y q b : ℕ) :
    Continuous (variance_part W Y q b) := by
  have he : Continuous e := by unfold e; fun_prop
  have hp : Continuous (P W Y) := by
    unfold P
    refine continuous_finsetSum _ fun m _ => continuous_const.mul ?_
    exact he.comp (continuous_const.mul continuous_id')
  have hm : Continuous (M W Y q) := by
    unfold M
    refine continuous_const.mul (continuous_finsetSum _ fun m _ => continuous_const.mul ?_)
    exact he.comp (continuous_const.mul continuous_id')
  exact ((hp.comp (continuous_const.add continuous_id')).sub hm).norm.pow 2

private theorem variance_restrict (W : ℝ → ℝ) (Y : ℕ) {a q : ℕ} {z : ℤ}
    (ha : a ≤ q) (hac : Nat.Coprime a q) {l u Δ : ℝ} (hlu : l ≤ u)
    (hβ : ∀ t ∈ Set.Icc l u, |t - ((a:ℝ)/q + z)| ≤ Δ) :
    (∫ t in l..u, ‖P W Y t - M W Y q (t - (a:ℝ)/q)‖^2) ≤
      ∫ β in -Δ..Δ, ∑ b ∈ (Icc 1 q).filter (fun j => Nat.Coprime j q),
        variance_part W Y q b β := by
  obtain ⟨b,hb,hrep⟩ := variance_repr W Y ha hac
  let R := (Icc 1 q).filter (fun j => Nat.Coprime j q)
  let Z := variance_part W Y q
  let s : ℝ := (a:ℝ)/q + z
  have hc : Continuous (Z b) := variance_cont W Y q b
  have hc' : Continuous (fun β => ∑ j ∈ R, Z j β) :=
    continuous_finsetSum _ (fun j _ => variance_cont W Y q j)
  have h₁ : -Δ ≤ l - s := (abs_le.mp (hβ l ⟨le_rfl,hlu⟩)).1
  have h₂ : u - s ≤ Δ := (abs_le.mp (hβ u ⟨hlu,le_rfl⟩)).2
  have h₃ : l - s ≤ u - s := by linarith only [hlu]
  calc
    _ = ∫ t in l..u, Z b (t - s) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [Z, variance_part]
      have h₄ : P W Y t = P W Y ((a:ℝ)/q + (t-s)) := by
        rw [← prime_shift W Y ((a:ℝ)/q + (t-s)) z]
        congr 1
        unfold s
        ring
      have h₅ : M W Y q (t - (a:ℝ)/q) = M W Y q (t-s) := by
        rw [← model_shift W Y q (t-s) z]
        congr 1
        unfold s
        ring
      rw [← hrep, h₄, h₅]
    _ = ∫ β in l - s..u - s, Z b β :=
      intervalIntegral.integral_comp_sub_right _ _
    _ ≤ ∫ β in -Δ..Δ, Z b β := by
      exact intervalIntegral.integral_mono_interval h₁ h₃ h₂
        (Eventually.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable _ _)
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on (h₁.trans (h₃.trans h₂))
        (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)
      exact fun β _ => single_le_sum (f := fun j => Z j β) (fun _ _ => sq_nonneg _) hb

private theorem variance_radii {X Y q : ℕ} (hv : valid X Y) (hk : 4 ≤ K X)
    (hp : 1 ≤ q) (hq : q ≤ K X) :
    1 / (Y:ℝ) ≤ 2 / ((q:ℝ) * K X) ∧
      2 / ((q:ℝ) * K X) ≤ 1 / (2 * (q:ℝ)) ∧
      2 / ((q:ℝ) * K X) ≤ 1 / 2 := by
  have hqp : (1:ℝ) ≤ q := by exact_mod_cast hp
  have hkp : (4:ℝ) ≤ K X := by exact_mod_cast hk
  have hqkp : (0:ℝ) < (q:ℝ)*K X := by positivity
  have hqh : q * K X ≤ H X := (Nat.mul_le_mul_right _ hq).trans (Nat.sqrt_le _)
  obtain ⟨hX,hY⟩ := hv
  have hqy : (q:ℝ) * K X ≤ Y := by exact_mod_cast (show q*K X ≤ Y by omega)
  have h₁ : 1 / (Y:ℝ) ≤ 2 / ((q:ℝ) * K X) :=
    (one_div_le_one_div_of_le hqkp hqy).trans
      (div_le_div_of_nonneg_right (by norm_num) hqkp.le)
  have h₂ : 2 / ((q:ℝ) * K X) ≤ 1 / (2 * (q:ℝ)) := by
    rw [div_le_div_iff₀ hqkp (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hkp (Nat.cast_nonneg q)]
  exact ⟨h₁, h₂, h₂.trans (one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) hqp))⟩

private theorem variance_cost {C : ℝ} {X Y q : ℕ} (hc : 0 < C) (hv : valid X Y)
    (hx : 2 ≤ X) (hk : 4 ≤ K X) (hq : 1 ≤ q) :
    C * (q:ℝ) * (2 / ((q:ℝ) * K X)) * (Y:ℝ) * (Real.log Y)^2 ≤
      16*C * (X:ℝ) * (L X)^2 / K X := by
  obtain ⟨hX,hY⟩ := hv
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hy' : (1:ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hy : (Y:ℝ) ≤ 2 * X := by exact_mod_cast (show Y ≤ 2*X by omega)
  have hl : Real.log Y ≤ 2 * L X := by
    refine (Real.log_le_log (by positivity) hy).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), L, two_mul]
    exact add_le_add_left (Real.log_le_log (by norm_num) hx') _
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hk' : (0:ℝ) < K X := by exact_mod_cast (show 0 < K X by omega)
  calc
    _ ≤ C * q * (2 / ((q:ℝ)*K X)) * (2 * (X:ℝ)) * (2 * L X)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hy (by positivity))
        (pow_le_pow_left₀ (Real.log_nonneg hy') hl 2) (sq_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

def LocalBound (W : ℝ → ℝ) (X Y : ℕ) (C : ℝ) : Prop :=
  ∀ (q a : ℕ) (z : ℤ) (l u : ℝ), 1 ≤ q → q ≤ K X → a ≤ q → Nat.Coprime a q →
    l ≤ u → (∀ t ∈ Set.Icc l u, |t - ((a:ℝ)/q + z)| ≤ 2 / ((q:ℝ) * K X)) →
    (∫ t in l..u, ‖P W Y t - M W Y q (t - (a:ℝ)/q)‖^2) ≤ C * X * (L X)^2 / K X

theorem local_bound (hg : Grh) (W : ℝ → ℝ) (hW : Regular W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y → LocalBound W X Y C := by
  obtain ⟨C,hc,N₀,_,hgal⟩ :=
    GIB.Harmonic.majorMean hg W hW.1 hW.2.1 hW.2.2.1
  refine ⟨16*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),coef_K,eventually_ge_atTop N₀] with X hx h hn
  intro Y hv q a z l u hq hkq ha hac hlu hβ
  obtain ⟨hlo,hhi,_⟩ := variance_radii hv h.1 hq hkq
  have hq4 : q ^ 4 ≤ Y := (Nat.pow_le_pow_left hkq 4).trans (h.2.trans hv.1)
  exact (variance_restrict W Y ha hac hlu hβ).trans
    ((hgal Y q _ (hn.trans hv.1) hq hq4 hlo hhi).trans (variance_cost hc hv hx h.1 hq))

end GIB.Arc
end
