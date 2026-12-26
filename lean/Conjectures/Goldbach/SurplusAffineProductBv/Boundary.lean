import Conjectures.Goldbach.SurplusAffineProductBv.Grid
import Conjectures.Goldbach.SurplusAffineProductBv.Rectangle

/-!
The indicator and the pair count agree off the two ends of the interval.
Each end occupies at most two times its length divided by the modulus,
since the length dominates every modulus under consideration.
-/
noncomputable section
open Finset Filter
open scoped Classical
namespace SAPB

private def candidates (N d : ℕ) (c : ℝ) :=
  (X N).filter (fun x => d ∣ N-x ∧ B N c x = 1)

private def predicted (N d : ℕ) (c : ℝ) :=
  (vals N c).filter (fun x => x ≡ N [MOD d])

private lemma candidates_count (N d : ℕ) (c : ℝ) :
    (∑ x ∈ X N, if d ∣ N-x then B N c x else 0) = ((candidates N d c).card:ℝ) := by
  unfold candidates
  rw [← sum_boole]
  apply sum_congr rfl
  intro x _
  unfold B
  split_ifs <;> simp_all

private lemma predicted_count {c : ℝ} {N : ℕ}
    (hinj : Set.InjOn (fun z : ℕ × ℕ => z.1*z.2) ↑(pairs N c)) (d : ℕ) :
    hits (pairs N c) (fun x => x ≡ N [MOD d]) = ((predicted N d c).card:ℝ) := by
  let f := fun z : ℕ × ℕ => z.1*z.2
  let T := (pairs N c).filter (fun z => f z ≡ N [MOD d])
  have h : predicted N d c = T.image f := by
    ext x
    simp only [predicted,vals,mem_filter,mem_image,T,f]
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,ha⟩
      exact ⟨z,⟨hz,ha⟩,rfl⟩
    · rintro ⟨z,⟨hz,h⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,h⟩
  have hi : Set.InjOn f ↑T := hinj.mono (fun _ hz => (mem_filter.mp hz).1)
  rw [h,card_image_of_injOn hi]
  rfl

private def ends (N d : ℕ) (H : ℝ) :=
  (Icc 1 N).filter (fun x => x ≡ N [MOD d] ∧ ((x:ℝ) ≤ H ∨ ((N-x:ℕ):ℝ) ≤ H))

private lemma short_card {H : ℝ} {d : ℕ} (hd : 1 ≤ d) (hdH : (d:ℝ) ≤ H)
    (S : Finset ℕ) (f : ℕ → ℕ) (a : ℕ) (hf : Set.InjOn f ↑S)
    (h : ∀ x ∈ S, (f x:ℝ) ≤ H ∧ f x ≡ a [MOD d]) :
    (S.card:ℝ) ≤ 2 * (H/d) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hdiv : 1 ≤ H/d := (one_le_div hd0).mpr hdH
  have hcard := card_le_card_of_injOn (s := S) (t := range (⌊H/d⌋₊+1))
    (fun x => f x / d) (by
      intro x hx
      refine mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
      rw [le_div_iff₀ hd0, ← Nat.cast_mul]
      exact (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans (h x hx).1) (by
      intro x hx y hy he
      apply hf hx hy
      have he' : f x % d = f y % d := (h x hx).2.trans (h y hy).2.symm
      change f x / d = f y / d at he
      calc
        f x = f x % d + d*(f x/d) := (Nat.mod_add_div _ _).symm
        _ = f y % d + d*(f y/d) := by rw [he,he']
        _ = f y := Nat.mod_add_div _ _)
  rw [card_range] at hcard
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le (show 0 ≤ H/d by linarith)]

private lemma ends_card (N : ℕ) {H : ℝ} {d : ℕ} (hd : 1 ≤ d) (hdH : (d:ℝ) ≤ H) :
    ((ends N d H).card:ℝ) ≤ 4 * (H/d) := by
  let S := (ends N d H).filter fun (x : ℕ) => (x:ℝ) ≤ H
  let T := (ends N d H).filter fun x => ((N-x:ℕ):ℝ) ≤ H
  have hs : ends N d H ⊆ S ∪ T := by
    intro x hx
    exact mem_union.mpr ((mem_filter.mp hx).2.2.imp
      (fun h => mem_filter.mpr ⟨hx,h⟩) (fun h => mem_filter.mpr ⟨hx,h⟩))
  have hs' := short_card hd hdH S id N (Set.injOn_id _) (fun _ hx =>
    ⟨(mem_filter.mp hx).2,(mem_filter.mp (mem_filter.mp hx).1).2.1⟩)
  have ht' := short_card hd hdH T (fun x => N-x) 0 (by
    intro x hx y hy he
    have hh (z : ℕ) (hz : z ∈ T) : z ≤ N :=
      (mem_Icc.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
    change N-x = N-y at he
    have h1 := hh x hx
    have h2 := hh y hy
    omega) (by
    intro x hx
    obtain ⟨hz,h⟩ := mem_filter.mp hx
    obtain ⟨hx',hm,_⟩ := mem_filter.mp hz
    exact ⟨h,Nat.modEq_zero_iff_dvd.mpr ((Nat.modEq_iff_dvd' (mem_Icc.mp hx').2).mp hm)⟩)
  refine (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  linarith

private lemma compare_ends {N d : ℕ} {c H : ℝ} (hH : 2 ≤ H) (hlo : lo N ≤ H)
    (hv : ∀ x ∈ vals N c, 1 ≤ x ∧ x ≤ N ∧ x.Coprime N)
    (hi : ∀ x ∈ X N, (x:ℝ) ≤ (N:ℝ) - H → B N c x = if x ∈ vals N c then 1 else 0) :
    |((candidates N d c).card:ℝ) - (predicted N d c).card| ≤ (ends N d H).card := by
  have he (x : ℕ) (hx : x ∈ Icc 1 N) (ha : x ≡ N [MOD d])
      (hc : x.Coprime N) (he : x ∉ ends N d H) :
      x ∈ candidates N d c ↔ x ∈ predicted N d c := by
    have h1 : H < (x:ℝ) := lt_of_not_ge fun h =>
      he (mem_filter.mpr ⟨hx,ha,Or.inl h⟩)
    have h2 : H < ((N-x:ℕ):ℝ) := lt_of_not_ge fun h =>
      he (mem_filter.mpr ⟨hx,ha,Or.inr h⟩)
    have hxN := (mem_Icc.mp hx).2
    have hx' : x ∈ X N := by
      have hxl : 2 ≤ x := by exact_mod_cast hH.trans h1.le
      have hxr : 2 ≤ N-x := by exact_mod_cast hH.trans h2.le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hxl,by omega⟩,hc,hlo.trans h1.le,hlo.trans h2.le⟩
    rw [Nat.cast_sub hxN] at h2
    have hd := (Nat.modEq_iff_dvd' hxN).mp ha
    have hh := hi x hx' (by linarith)
    simp only [candidates,predicted,mem_filter,hx',hd,hh,ha,true_and,and_true]
    split_ifs <;> simp_all
  have hs : candidates N d c ⊆ predicted N d c ∪ ends N d H := by
    intro x hx
    by_cases hend : x ∈ ends N d H
    · exact mem_union_right _ hend
    obtain ⟨hx',hd,_⟩ := mem_filter.mp hx
    obtain ⟨hx',hc,_⟩ := mem_filter.mp hx'
    obtain ⟨hl,hr⟩ := mem_Icc.mp hx'
    have hxN : x ≤ N := by omega
    exact mem_union_left _ ((he x (mem_Icc.mpr ⟨by omega,hxN⟩)
      ((Nat.modEq_iff_dvd' hxN).mpr hd) hc hend).mp hx)
  have ht : predicted N d c ⊆ candidates N d c ∪ ends N d H := by
    intro x hx
    by_cases hend : x ∈ ends N d H
    · exact mem_union_right _ hend
    obtain ⟨hx',ha⟩ := mem_filter.mp hx
    obtain ⟨hl,hr,hc⟩ := hv x hx'
    exact mem_union_left _ ((he x (mem_Icc.mpr ⟨hl,hr⟩) ha hc hend).mpr hx)
  have hs' := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))
  have ht' := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card ht).trans (card_union_le _ _))
  rw [Nat.cast_add] at hs' ht'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private def width (N : ℕ) : ℝ := 3*(N:ℝ) / L N ^ 8

private lemma boundary_scale : ∀ᶠ N : ℕ in atTop,
    1 ≤ N ∧ 2 ≤ width N ∧ Real.sqrt N ≤ width N ∧ lo N ≤ width N ∧
      4 * width N * (1 + L N) ≤ (N:ℝ) / L N ^ 4 := by
  have hlog : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := (isLittleO_log_rpow_rpow_atTop (8:ℝ) (show (0:ℝ) < 1/2 by norm_num)).eventuallyLE
  filter_upwards [hlog.eventually_ge_atTop 4,tendsto_natCast_atTop_atTop.eventually hp,
    eventually_ge_atTop (4:ℕ)] with N hl h hn
  change ‖L N ^ (8:ℝ)‖ ≤ ‖(N:ℝ)^((1:ℝ)/2)‖ at h
  have hl0 : 0 < L N := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at h
  have hs : Real.sqrt N ≤ width N := by
    unfold width
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
      _ = (N:ℝ) := Real.mul_self_sqrt (by positivity)
      _ ≤ _ := by linarith
  have h2 : (2:ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hn
  refine ⟨by omega,h2.trans hs,hs,?_,?_⟩
  · unfold lo width
    exact div_le_div₀ (by positivity) (by linarith only [show (0:ℝ) ≤ N by positivity]) (by positivity)
      (pow_le_pow_right₀ (by linarith only [hl]) (by decide))
  · unfold width
    rw [show (L N)^8 = (L N)^4 * (L N)^4 by ring]
    have hL : 12 * (1 + L N) ≤ L N ^ 4 := by
      have hL3 : 64 ≤ L N ^ 3 := by
        exact (by norm_num : (64:ℝ) = 4^3).le.trans (pow_le_pow_left₀ (by norm_num) hl _)
      nlinarith [mul_le_mul_of_nonneg_right hL3 hl0.le]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg N)]

theorem boundary (c : ℝ) : ∀ᶠ N : ℕ in atTop,
    (Set.InjOn (fun z : ℕ × ℕ => z.1*z.2) ↑(pairs N c)) ∧
    (∀ x ∈ vals N c, 1 ≤ x ∧ x ≤ N ∧ x.Coprime N) ∧
    (∀ x ∈ X N, (x:ℝ) ≤ (N:ℝ) - 3*N/L N ^ 8 →
      B N c x = if x ∈ vals N c then 1 else 0) →
    ∑ d ∈ F N, |(∑ x ∈ X N, if d ∣ N-x then B N c x else 0) -
      hits (pairs N c) (fun x => x ≡ N [MOD d])| ≤ (N:ℝ)/L N^4 := by
  filter_upwards [boundary_scale] with N h
  obtain ⟨hn,h2,hs,hlo,hscale⟩ := h
  rintro ⟨hinj,hv,hi⟩
  have hf : F N ⊆ Icc 1 N := fun _ hd => (mem_filter.mp hd).1
  have hsum : ∑ d ∈ F N, (1:ℝ)/d ≤ 1 + L N :=
    (sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => by positivity)).trans
      (ExceptionalModuli.sum_inv_nat_le_one_add_log N hn)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 4 * width N by linarith)).trans hscale)
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨hdN,hd',_⟩ := mem_filter.mp hd
  have hd0 := (mem_Icc.mp hdN).1
  have hdw : (d:ℝ) ≤ width N := by
    refine hd'.trans (le_trans ?_ hs)
    unfold Y
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
  rw [candidates_count,predicted_count hinj]
  exact (compare_ends h2 hlo hv hi).trans ((ends_card N hd0 hdw).trans_eq (by ring))

end SAPB
