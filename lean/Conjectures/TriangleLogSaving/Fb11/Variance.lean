import Conjectures.TriangleLogSaving.Fb11.Coef
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh

noncomputable section
namespace FB11
open Filter Finset MeasureTheory
open scoped Classical

private theorem variance_dirichlet {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ q a : ℕ, 1 ≤ q ∧ q ≤ k ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |x - (a:ℝ)/q| ≤ 1 / ((q:ℝ)*k) := by
  obtain ⟨r,hr,hkr⟩ := Real.exists_rat_abs_sub_le_and_den_le x hk
  rw [Rat.cast_def, mul_comm] at hr
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hkr' : (0:ℝ) < k := by exact_mod_cast hk
  have hr' := hr.trans_lt (one_div_lt_one_div_of_lt hd
    (show (r.den:ℝ) < (r.den:ℝ)*(k+1) by nlinarith only [mul_pos hd hkr']))
  obtain ⟨hl,hu⟩ := abs_lt.mp hr'
  have hnum : 0 ≤ r.num := by
    have hm : (-1:ℝ) / r.den < (r.num:ℝ) / r.den := by
      rw [neg_div]
      linarith only [hu,hx]
    have hi : (-1:ℤ) < r.num := by exact_mod_cast (div_lt_div_iff_of_pos_right hd).mp hm
    omega
  have hden : r.num ≤ (r.den:ℤ) := by
    have hm : (r.num:ℝ) / r.den < ((r.den:ℝ)+1) / r.den := by
      rw [add_div, div_self hd.ne']
      linarith only [hl,h1]
    have hi : r.num < (r.den:ℤ)+1 := by exact_mod_cast (div_lt_div_iff_of_pos_right hd).mp hm
    omega
  refine ⟨r.den, r.num.natAbs, r.den_pos, hkr, by omega, r.reduced, ?_⟩
  have ha : (r.num.natAbs:ℝ) = (r.num:ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum]
  rw [ha]
  exact hr.trans (one_div_le_one_div_of_le (mul_pos hd hkr')
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le))

private theorem variance_mesh_le (h i : ℕ) : mesh h i ≤ mesh h (i+1) := by
  unfold mesh
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) (Nat.cast_nonneg _)

private theorem variance_mesh {i h k : ℕ} (hk : 4 ≤ k) (hkh : k*k ≤ h) (hi : i < h) :
    ∃ q a : ℕ, 1 ≤ q ∧ q ≤ k ∧ a ≤ q ∧ Nat.Coprime a q ∧
      ∀ t ∈ Set.Icc (mesh h i) (mesh h (i+1)), |t - (a:ℝ)/q| ≤ 2 / ((q:ℝ)*k) := by
  have hhp : (0:ℝ) < h := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have hk0 : 0 < k := by omega
  have hm : 0 ≤ mesh h i := div_nonneg (Nat.cast_nonneg _) hhp.le
  have h1 : mesh h i ≤ 1 := (div_le_one hhp).mpr (Nat.cast_le.mpr hi.le)
  obtain ⟨q,a,hq,hqk,ha,hcop,herr⟩ := variance_dirichlet hk0 hm h1
  have hqh : (q:ℝ) * k ≤ h := by exact_mod_cast (Nat.mul_le_mul_right k hqk).trans hkh
  have hqk0 : (0:ℝ) < (q:ℝ)*k := by exact_mod_cast Nat.mul_pos hq hk0
  refine ⟨q,a,hq,hqk,ha,hcop,?_⟩
  intro t ht
  have hw : |t - mesh h i| ≤ 1 / ((q:ℝ) * k) := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    refine le_trans ?_ (one_div_le_one_div_of_le hqk0 hqh)
    have hw : mesh h (i+1) = mesh h i + 1 / (h:ℝ) := by
      simp only [mesh, Nat.cast_add, Nat.cast_one, add_div]
    linarith only [ht.2,hw]
  refine le_trans (abs_sub_le t (mesh h i) ((a:ℝ)/q)) (le_trans (add_le_add hw herr) ?_)
  rw [← add_div, one_add_one_eq_two]

private theorem variance_period (W : ℝ → ℝ) (Y : ℕ) (β : ℝ) :
    P W Y (1+β) = P W Y β := by
  refine sum_congr rfl fun m _ => ?_
  have h : e (m*(1+β)) = e (m*β) := by
    unfold e
    rw [show ((2 * Real.pi * ((m:ℝ)*(1+β)) : ℝ):ℂ) * Complex.I =
      (m:ℂ) * (2 * Real.pi * Complex.I) +
      ((2 * Real.pi * ((m:ℝ)*β) : ℝ):ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  rw [h]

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

private theorem variance_restrict (W : ℝ → ℝ) (Y : ℕ) {a q : ℕ}
    (ha : a ≤ q) (hac : Nat.Coprime a q) {l u Δ : ℝ} (hlu : l ≤ u)
    (hβ : ∀ t ∈ Set.Icc l u, |t - (a:ℝ)/q| ≤ Δ) :
    (∫ t in l..u, ‖P W Y t - M W Y q (t - (a:ℝ)/q)‖^2) ≤
      ∫ β in -Δ..Δ, ∑ b ∈ (Icc 1 q).filter (fun j => Nat.Coprime j q),
        variance_part W Y q b β := by
  obtain ⟨b,hb,hrep⟩ := variance_repr W Y ha hac
  let R := (Icc 1 q).filter (fun j => Nat.Coprime j q)
  let Z := variance_part W Y q
  have hc : Continuous (Z b) := variance_cont W Y q b
  have hc' : Continuous (fun β => ∑ j ∈ R, Z j β) :=
    continuous_finsetSum _ (fun j _ => variance_cont W Y q j)
  have h₁ := (abs_le.mp (hβ l ⟨le_rfl,hlu⟩)).1
  have h₂ := (abs_le.mp (hβ u ⟨hlu,le_rfl⟩)).2
  have h₃ : l - (a:ℝ)/q ≤ u - (a:ℝ)/q := by linarith only [hlu]
  calc
    _ = ∫ t in l..u, Z b (t - (a:ℝ)/q) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [Z, variance_part]
      rw [← hrep, add_sub_cancel]
    _ = ∫ β in l - (a:ℝ)/q..u - (a:ℝ)/q, Z b β :=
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

private theorem variance_apply {C : ℝ} {X Y : ℕ} (W : ℝ → ℝ)
    (hc : 0 < C) (hv : valid X Y) (hx : 2 ≤ X) (hk : 4 ≤ K X) (hk4 : K X ^ 4 ≤ X)
    (hgal : ∀ (q : ℕ) (Δ : ℝ), 1 ≤ q → q ^ 4 ≤ Y → 1 / (Y : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
      (∫ β in -Δ..Δ, ∑ b ∈ (Icc 1 q).filter (fun j => Nat.Coprime j q),
        variance_part W Y q b β) ≤ C * (q : ℝ) * Δ * (Y:ℝ) * (Real.log Y)^2) :
    ∀ i ∈ Finset.range (H X), ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ K X ∧
      (∀ t ∈ Set.Icc (mesh (H X) i) (mesh (H X) (i+1)),
        |t - (a:ℝ)/q| ≤ 1/2) ∧
      (∫ t in mesh (H X) i..mesh (H X) (i+1),
        ‖P W Y t - M W Y q (t - (a:ℝ)/q)‖^2) ≤ 16*C * X * (L X)^2 / K X := by
  intro i hi
  obtain ⟨q,a,hq,hkq,ha,hac,hβ⟩ :=
    variance_mesh hk (Nat.sqrt_le (H X)) (mem_range.mp hi)
  obtain ⟨hlo,hhi,hh⟩ := variance_radii hv hk hq hkq
  have hq4 : q ^ 4 ≤ Y := (Nat.pow_le_pow_left hkq 4).trans (hk4.trans hv.1)
  refine ⟨q, (a:ℤ), hq, hkq, ?_, ?_⟩
  · intro t ht
    rw [Int.cast_natCast]
    exact (hβ t ht).trans hh
  · simp only [Int.cast_natCast]
    exact (variance_restrict W Y ha hac (variance_mesh_le (H X) i) hβ).trans
      ((hgal q _ hq hq4 hlo hhi).trans (variance_cost hc hv hx hk hq))

theorem block_variance (hg : Grh) (W : ℝ → ℝ) (hW : Regular W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y →
    ∀ i ∈ Finset.range (H X), ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ K X ∧
      (∀ t ∈ Set.Icc (mesh (H X) i) (mesh (H X) (i+1)),
        |t - (a:ℝ)/q| ≤ 1/2) ∧
      (∫ t in mesh (H X) i..mesh (H X) (i+1),
        ‖P W Y t - M W Y q (t - (a:ℝ)/q)‖^2) ≤ C * X * (L X)^2 / K X := by
  obtain ⟨C,hc,N₀,_,hgal⟩ :=
    Conjectures.Goldbach.SingleNGallagherMajorArcGrh hg W hW.1 hW.2.1 hW.2.2.1
  refine ⟨16*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),coef_K,eventually_ge_atTop N₀] with X hx h hn
  intro Y hv
  refine variance_apply W hc hv hx h.1 h.2 ?_
  intro q Δ hq hq4 hlo hhi
  exact hgal Y q Δ (hn.trans hv.1) hq hq4 hlo hhi

end FB11
end
