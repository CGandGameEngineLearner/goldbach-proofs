import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.FiniteMoments
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.BlockLaws
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Core
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Counting

noncomputable section
open scoped Classical
open Finset
namespace BH01

theorem lim_av_exists {B : Blocks} {s : Finset ℕ} {f : (ℕ → ℕ) → ℝ} {C : ℝ}
    (h : av B s f ≤ C) : ∃ z, Valid B z ∧ f z ≤ C := by
  have hpos : ∃ z : Sample B s, 0 < pw B s z := by
    by_contra! hzero
    have hsum := pw_sum B s
    have hbad : (∑ z : Sample B s, pw B s z) ≤ 0 := sum_nonpos (fun z _ => hzero z)
    rw [hsum] at hbad
    exact one_pos.not_ge hbad
  by_contra! hbad
  obtain ⟨z,hz⟩ := hpos
  have hlt : (∑ u : Sample B s, pw B s u * C) < av B s f := by
    unfold av
    refine sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_left
      (hbad _ (draw_valid B s u)).le (pw_nonneg B s u)) ?_
    exact ⟨z,mem_univ _,mul_lt_mul_of_pos_left (hbad _ (draw_valid B s z)) hz⟩
  rw [← sum_mul,pw_sum,one_mul] at hlt
  exact hlt.not_ge h

end BH01
end

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace BH01

theorem lim_y_summable (B : Blocks) :
    Summable (fun j => 1 / (B.y j : ℝ)) := by
  simpa only [one_div,Real.rpow_neg_one] using
    cells_summable B (a := 1) (by norm_num [β])

theorem lim_bias_bounds (B : Blocks) (j : ℕ) :
    0 ≤ bias B j ∧ bias B j ≤ 1 / (B.y j : ℝ) := by
  unfold bias
  refine ⟨sum_nonneg (fun p _ => div_nonneg (prob_nonneg B j p) (Nat.cast_nonneg _)), ?_⟩
  calc
    _ ≤ ∑ p ∈ cell B j, prob B j p / (B.y j:ℝ) := by
      apply sum_le_sum
      intro p hp
      exact div_le_div_of_nonneg_left (prob_nonneg B j p) (cell_pos B j)
        (by exact_mod_cast (mem_cell.mp hp).1.1)
    _ = _ := by rw [← sum_div,prob_mass]

theorem lim_coord_bounds {B : Blocks} {z : ℕ → ℕ} (hz : Valid B z) (j : ℕ) :
    0 ≤ 1 / (z j:ℝ) ∧ 1 / (z j:ℝ) ≤ 1 / (B.y j:ℝ) := by
  refine ⟨by positivity, one_div_le_one_div_of_le (cell_pos B j) ?_⟩
  exact_mod_cast (mem_cell.mp (hz j)).1.1

private lemma lim_y_le_one (B : Blocks) (j : ℕ) : 1 / (B.y j:ℝ) ≤ 1 := by
  have hy : 1 ≤ (B.y j:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
    (show B.y j ≠ 0 from (lt_of_lt_of_le (by decide : 0 < 2) (B.low j)).ne'))
  exact (div_le_iff₀ (cell_pos B j)).mpr (by rwa [one_mul])

theorem lim_product_bounds {B : Blocks} {u : ℕ → ℝ}
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1 / (B.y j:ℝ)) :
    0 ≤ ∏' j, (1-u j) ∧ (∏' j, (1-u j)) ≤ 1 := by
  have hl : ∀ j, 0 ≤ 1 - u j := fun j =>
    sub_nonneg.mpr ((hu j).2.trans (lim_y_le_one B j))
  have hs : Summable u :=
    (lim_y_summable B).of_nonneg_of_le (fun j => (hu j).1) (fun j => (hu j).2)
  have ht := (multipliable_one_sub_of_summable hs.norm).hasProd.tendsto_prod_nat
  refine ⟨tprod_nonneg hl, le_of_tendsto ht ?_⟩
  exact Eventually.of_forall fun _ => Finset.prod_le_one₀ (fun j _ => hl j)
    (fun j _ => sub_le_self _ (hu j).1)

theorem lim_slope_bounds (B : Blocks) (I : Finset ℕ) :
    0 ≤ slope B I ∧ slope B I ≤ 1 := by
  let u := fun j => if j ∈ I then (0:ℝ) else bias B j
  have hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1 / (B.y j:ℝ) := by
    intro j
    unfold u
    split
    · exact ⟨le_rfl,by positivity⟩
    · exact lim_bias_bounds B j
  have he : slope B I = ∏' j, (1 - u j) := by
    apply tprod_congr
    intro j
    unfold u
    split <;> simp
  rw [he]
  exact lim_product_bounds (B := B) hu

theorem lim_slope_range (B : Blocks) :
    Tendsto (fun N => slope B (range (N+1))) atTop (𝓝 1) := by
  let f := fun (N j : ℕ) => if j ∈ range (N+1) then (0:ℝ) else -bias B j
  have hp : ∀ j, Tendsto (fun N => f N j) atTop (𝓝 0) := by
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with N hN
    exact (ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hN))).symm
  have hb : ∀ᶠ N : ℕ in atTop, ∀ j, ‖f N j‖ ≤ 1 / (B.y j:ℝ) := by
    refine Eventually.of_forall fun N j => ?_
    unfold f
    split
    · rw [norm_zero]; positivity
    · rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg (lim_bias_bounds B j).1]
      exact (lim_bias_bounds B j).2
  have h := tendsto_tprod_one_add_of_dominated_convergence (g := fun _ => (0:ℝ))
    (f := f) (lim_y_summable B) hp hb
  simp only [add_zero,tprod_one] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  apply tprod_congr
  intro j
  unfold f
  split <;> simp [sub_eq_add_neg]

theorem lim_density_prod {B : Blocks} {Z : ℕ → ℕ → ℕ} {z : ℕ → ℕ}
    (hZ : ∀ N, Valid B (Z N)) {φ : ℕ → ℕ} (hm : StrictMono φ)
    (hs : ∀ j, ∀ᶠ N in atTop, Z (φ N) j = z j) :
    Tendsto (fun N => ∏ j ∈ range (φ N+1), (1 - 1 / (Z (φ N) j:ℝ)))
      atTop (𝓝 (dens z)) := by
  let f := fun N j => if j ∈ range (φ N+1) then -(1 / (Z (φ N) j:ℝ)) else 0
  have ht : ∀ j, Tendsto (fun N => f N j) atTop (𝓝 (-(1 / (z j:ℝ)))) := by
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs j,hm.tendsto_atTop.eventually (eventually_ge_atTop j)] with N hN hge
    unfold f
    rw [ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hge)),hN]
  have hb : ∀ᶠ N : ℕ in atTop, ∀ j, ‖f N j‖ ≤ 1 / (B.y j:ℝ) := by
    refine Eventually.of_forall fun N j => ?_
    unfold f
    split
    · rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (Z (φ N) j:ℝ))]
      exact (lim_coord_bounds (hZ _) j).2
    · rw [norm_zero]; positivity
  have h := tendsto_tprod_one_add_of_dominated_convergence
    (g := fun j => -(1 / (z j:ℝ))) (f := f) (lim_y_summable B) ht hb
  unfold dens
  simp only [sub_eq_add_neg]
  refine h.congr' (Eventually.of_forall fun N => ?_)
  rw [tprod_eq_prod (s := range (φ N+1)) (fun j hj => by simp only [f,ite_eq_right hj,add_zero])]
  exact prod_congr rfl (fun j hj => by simp only [f,ite_eq_left hj])

end BH01
end

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace BH01

private def limRoot (n : ℕ) := 1 / Real.sqrt (n:ℝ)

private lemma lim_root_le_one {n : ℕ} (hn : 1 ≤ n) : limRoot n ≤ 1 := by
  have h : 1 ≤ Real.sqrt (n:ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast hn)
  exact (div_le_iff₀ (zero_lt_one.trans_le h)).mpr (by rwa [one_mul])

private lemma lim_root_mono {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (limRoot n - limRoot (n+1))/2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  exact div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp)
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)))) (by norm_num)

private lemma lim_q_small {B : Blocks} {j p : ℕ} (hp : p ∈ cell B j) :
    q p * Real.sqrt p ≤ 1/64 := by
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast (mem_cell.mp hp).2.one_lt.le
  have h0 := zero_lt_one.trans_le h1
  have hpow : (p:ℝ)^(-(θ/2)) ≤ 1/2 := by
    refine le_trans ?_ (B.big j)
    exact Real.rpow_le_rpow_of_nonpos (cell_pos B j)
      (by exact_mod_cast (mem_cell.mp hp).1.1) (by norm_num [θ])
  calc
    q p * Real.sqrt p = (p:ℝ)^(-lam + 1/2) := by
      rw [q,Real.sqrt_eq_rpow,Real.rpow_add h0]
    _ ≤ (p:ℝ)^(-(θ/2)*(6:ℕ)) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [lam,θ])
    _ = ((p:ℝ)^(-(θ/2)))^6 := Real.rpow_mul_natCast h0.le _ _
    _ ≤ ((1:ℝ)/2)^6 := pow_le_pow_left₀ (by positivity) hpow _
    _ = 1/64 := by norm_num

private lemma lim_point_charge {B : Blocks} {j p : ℕ} (hp : p ∈ cell B j) :
    2 * q p / p ≤ (limRoot p - limRoot (p+1))/2 := by
  let s := Real.sqrt (p:ℝ)
  let t := Real.sqrt ((p+1 : ℕ):ℝ)
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (mem_cell.mp hp).2.one_lt.le
  have hp0 := zero_lt_one.trans_le hp1
  have hs : 0 < s := Real.sqrt_pos.mpr hp0
  have hst : s ≤ t := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ p)
  have ht := hs.trans_le hst
  have hs2 : s*s = p := Real.mul_self_sqrt hp0.le
  have ht2 : t*t = (p:ℝ)+1 := by
    unfold t
    rw [Real.mul_self_sqrt (by positivity),Nat.cast_add,Nat.cast_one]
  have hden : (s+t)*t ≤ 4*(p:ℝ) := by
    rw [add_mul]
    linarith only [hp1,ht2,mul_le_mul_of_nonneg_right hst ht.le]
  have hid : (1/s-1/t)*(s*t*(s+t)) = 1 := by
    rw [one_div,one_div,← mul_assoc,sub_mul,inv_mul_cancel_left₀ hs.ne',
      mul_comm s t,inv_mul_cancel_left₀ ht.ne']
    nlinarith only [hs2,ht2]
  change 2 * q p / (p:ℝ) ≤ (1/s - 1/t)/2
  rw [div_le_div_iff₀ hp0 (by norm_num : (0:ℝ) < 2)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < s*t*(s+t))
  calc
    _ = 4 * (q p*s) * ((s+t)*t) := by ring
    _ ≤ 4 * (1/64:ℝ) * (4*p) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (lim_q_small hp) (by norm_num)) hden
        (by positivity) (by norm_num)
    _ ≤ (p:ℝ) := by linarith only [hp0]
    _ = (1/s-1/t) * p * (s*t*(s+t)) := by rw [mul_right_comm,hid,one_mul]

private lemma lim_charge_cell (B : Blocks) (j : ℕ) :
    1 / (B.y j:ℝ) ≤ (limRoot (B.y j) - limRoot (B.y (j+1)))/2 := by
  have hy := cell_pos B j
  have hy' : B.y j ≤ B.y (j+1) := (B.mono (Nat.lt_succ_self j)).le
  calc
    _ ≤ (∑ p ∈ cell B j, q p) * (1/(B.y j:ℝ)) :=
      le_mul_of_one_le_left (by positivity) (B.mass_lo j)
    _ ≤ ∑ p ∈ cell B j, (limRoot p - limRoot (p+1))/2 := by
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro p hp
      refine le_trans ?_ (lim_point_charge hp)
      have hp0 : (0:ℝ) < p := by exact_mod_cast (mem_cell.mp hp).2.pos
      have hp' : (p:ℝ) ≤ 2 * B.y j :=
        (by exact_mod_cast (mem_cell.mp hp).1.2.le : (p:ℝ) ≤ B.y (j+1)).trans (B.ratio j)
      rw [← mul_div_assoc, mul_one,div_le_div_iff₀ hy hp0]
      calc
        _ ≤ q p * (2 * B.y j) := mul_le_mul_of_nonneg_left hp' (by unfold q; positivity)
        _ = _ := by ring
    _ ≤ ∑ p ∈ Ico (B.y j) (B.y (j+1)), (limRoot p - limRoot (p+1))/2 := by
      refine sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).1) ?_
      exact fun _ hp _ => lim_root_mono ((le_trans (by decide : 1 ≤ 2) (B.low j)).trans
        (mem_Ico.mp hp).1)
    _ = _ := by
      rw [← Finset.sum_div,Finset.sum_Ico_eq_sub _ hy',Finset.sum_range_sub',
        Finset.sum_range_sub']
      ring

theorem lim_inv_sum (B : Blocks) (N : ℕ) :
    (∑ j ∈ range N, 1 / (B.y j:ℝ)) ≤ 1/2 := by
  refine le_trans (sum_le_sum (fun j _ => lim_charge_cell B j)) ?_
  rw [← Finset.sum_div, Finset.sum_range_sub' (fun j => limRoot (B.y j))]
  have hl : 0 ≤ limRoot (B.y N) := by unfold limRoot; positivity
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ hl).trans (lim_root_le_one (le_trans (by decide : 1 ≤ 2) (B.low 0))))
    (by norm_num)

private lemma lim_prod_lower {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) (N : ℕ) :
    1 - (∑ j ∈ range N, u j) ≤ ∏ j ∈ range N, (1-u j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,prod_range_succ]
    have hs : 0 ≤ ∑ j ∈ range N, u j := sum_nonneg fun _ _ => (hu _).1
    calc
      _ ≤ (1 - ∑ j ∈ range N, u j) * (1-u N) := by
        nlinarith only [mul_nonneg hs (hu N).1]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hu N).2)

theorem lim_dens_bounds {B : Blocks} {z : ℕ → ℕ} (hz : Valid B z) :
    1/2 ≤ dens z ∧ dens z ≤ 1 := by
  have h := lim_coord_bounds hz
  refine ⟨?_,(lim_product_bounds (B := B) h).2⟩
  have hs : Summable (fun j => 1 / (z j:ℝ)) :=
    (lim_y_summable B).of_nonneg_of_le (fun j => (h j).1) (fun j => (h j).2)
  have ht := (multipliable_one_sub_of_summable hs.norm).hasProd.tendsto_prod_nat
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun N => ?_
  have hu : ∀ j, 0 ≤ 1 / (z j:ℝ) ∧ 1 / (z j:ℝ) ≤ 1 := by
    intro j
    have hj : (1:ℝ) ≤ z j := by exact_mod_cast (mem_cell.mp (hz j)).2.one_lt.le
    exact ⟨(h j).1,(div_le_iff₀ (zero_lt_one.trans_le hj)).mpr (by rwa [one_mul])⟩
  have hc := (sum_le_sum (s := range N) (fun j _ => (h j).2)).trans (lim_inv_sum B N)
  exact le_trans (by linarith only [hc]) (lim_prod_lower hu N)

end BH01
end

noncomputable section
open scoped Classical Topology
open Finset Filter
namespace BH01

private lemma lim_valid_subseq (B : Blocks) (Z : ℕ → ℕ → ℕ) (hZ : ∀ k, Valid B (Z k)) :
    ∃ (z : ℕ → ℕ) (φ : ℕ → ℕ), Valid B z ∧ StrictMono φ ∧
      ∀ j, ∀ᶠ k in atTop, Z (φ k) j = z j := by
  let S : ℕ → Set ℕ := fun j => ↑(cell B j)
  have hc : IsCompact (Set.univ.pi S) :=
    isCompact_univ_pi (fun j => (cell B j).finite_toSet.isCompact)
  have hmem : ∀ k, Z k ∈ Set.univ.pi S := fun k j _ => hZ k j
  obtain ⟨z,hz,φ,hm,ht⟩ := hc.tendsto_subseq hmem
  refine ⟨z,φ,fun j => hz j (Set.mem_univ j),hm,?_⟩
  intro j
  have hj : ∀ᶠ r : ℕ in 𝓝 (z j), r = z j := by
    rw [nhds_discrete]
    exact eventually_pure.mpr rfl
  exact (tendsto_pi_nhds.mp ht j).eventually hj

private lemma lim_cmean_one (B : Blocks) {n N : ℕ} (h : n ≤ N) :
    cmean B (range (N+1)) n = 1 := by
  have hs : range (n+1) ⊆ range (N+1) := range_mono (Nat.succ_le_succ h)
  rw [cmean, sdiff_eq_empty_iff_subset.mpr hs, prod_empty]

private lemma lim_local_count {B : Blocks} {z u : ℕ → ℕ}
    (hz : Valid B z) (hu : Valid B u) {m N : ℕ} (hm : 1 ≤ m) (hN : m ≤ N)
    (he : ∀ j ∈ range (m+1), u j = z j) :
    cmean B (range (N+1)) m * (∏ j ∈ range (N+1), if u j ∣ m then (0:ℝ) else 1) =
      (count (deletion z) m:ℝ) := by
  rw [count_deletion_prod hz m hm, lim_cmean_one B hN, one_mul]
  symm
  calc
    _ = ∏ j ∈ range (m+1), if u j ∣ m then (0:ℝ) else 1 := by
      apply prod_congr rfl
      intro j hj
      rw [he j hj]
    _ = _ := by
      refine prod_subset (range_mono (Nat.succ_le_succ hN)) ?_
      intro j _ hn
      apply ite_eq_right
      intro hd
      have hj : j ≤ u j := (B.mono.id_le j).trans (mem_cell.mp (hu j)).1.1
      exact hn (mem_range.mpr (Nat.lt_succ_of_le (hj.trans (Nat.le_of_dvd hm hd))))

private lemma lim_cond_eq {B : Blocks} {z u : ℕ → ℕ}
    (hz : Valid B z) (hu : Valid B u) {n N : ℕ} (hN : n ≤ N)
    (he : ∀ j ∈ range (n+1), u j = z j) :
    condE B (range (N+1)) u n = total (deletion z) n -
      (slope B (range (N+1)) * ∏ i ∈ range (N+1), (1 - 1/(u i:ℝ))) * n := by
  unfold condE total
  apply congrArg (fun x : ℝ => x - _)
  apply sum_congr rfl
  intro m hm
  rw [Nat.floor_natCast] at hm
  obtain ⟨hm1,hmn⟩ := mem_Icc.mp hm
  exact lim_local_count hz hu hm1 (hmn.trans hN)
    (fun j hj => he j (range_mono (Nat.succ_le_succ hmn) hj))

theorem lim_integer_choice (B : Blocks) (hf : FiniteChoice B) :
    ∃ z, Valid B z ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |total (deletion z) n - dens z * n| ≤ C * (n:ℝ)^θ := by
  obtain ⟨C,hC,hf⟩ := hf
  choose Z hZ hbound using fun N => hf N (range (N+1))
  obtain ⟨z,φ,hz,hφ,hstable⟩ := lim_valid_subseq B Z hZ
  refine ⟨z,hz,C,hC,?_⟩
  have hprod : Tendsto
      (fun k => slope B (range (φ k+1)) * ∏ i ∈ range (φ k+1), (1 - 1/(Z (φ k) i:ℝ)))
      atTop (𝓝 (dens z)) := by
    simpa only [Function.comp_apply,one_mul] using
      ((lim_slope_range B).comp hφ.tendsto_atTop).mul (lim_density_prod hZ hφ hstable)
  intro n hn
  have he : ∀ᶠ k in atTop, ∀ i ∈ range (n+1), Z (φ k) i = z i :=
    (eventually_all_finset _).mpr (fun i _ => hstable i)
  have ht := (tendsto_const_nhds (x := total (deletion z) n) |>.sub
    (hprod.mul_const (n:ℝ))).abs
  apply le_of_tendsto ht
  filter_upwards [he,hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk hge
  have hlim : n ≤ 2 ^ φ k := hge.trans (Nat.lt_pow_self (by decide : 1 < 2)).le
  have Hk := hbound (φ k) n hn hlim
  rw [lim_cond_eq hz (hZ (φ k)) hge hk] at Hk
  exact Hk

theorem lim_integer_to_real (P : ℕ → Bool) {d C : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hC : 0 < C) (hb : ∀ n : ℕ, 1 ≤ n → |total P n - d * n| ≤ C * (n:ℝ)^θ) :
    ∀ x : ℝ, 1 ≤ x → |total P x - d * x| ≤ (C+1)*x^θ := by
  intro x hx
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hl : (n:ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
  have hu : x - (n:ℝ) ≤ 1 := by linarith only [Nat.lt_floor_add_one x,show n = ⌊x⌋₊ from rfl]
  have hv : total P x = total P n := by
    rw [total,total,Nat.floor_natCast]
  have hdiff : |d * n - d * x| ≤ 1 := by
    rw [abs_sub_comm,← mul_sub,abs_of_nonneg (mul_nonneg hd0 (sub_nonneg.mpr hl))]
    exact (mul_le_mul_of_nonneg_left hu hd0).trans (by rwa [mul_one])
  have hθ : 0 ≤ θ := by norm_num [θ]
  calc
    _ = |total P n - d * x| := by rw [hv]
    _ ≤ |total P n - d * n| + |d * n - d * x| := abs_sub_le _ _ _
    _ ≤ C * (n:ℝ)^θ + 1 := add_le_add (hb n hn) hdiff
    _ ≤ C * x^θ + x^θ := add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hl hθ) hC.le)
      (Real.one_le_rpow hx hθ)
    _ = _ := by rw [add_mul, one_mul]

theorem limit_choose (B : Blocks) (hf : FiniteChoice B) :
    ∃ z, Valid B z ∧ 1/2 ≤ dens z ∧ dens z ≤ 1 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → |total (deletion z) x - dens z * x| ≤ C*x^θ := by
  obtain ⟨z,hz,C,hC,hb⟩ := lim_integer_choice B hf
  obtain ⟨hd0,hd1⟩ := lim_dens_bounds hz
  exact ⟨z,hz,hd0,hd1,C+1,by positivity,
    lim_integer_to_real _ (le_trans (by norm_num) hd0) hd1 hC hb⟩

end BH01
end
