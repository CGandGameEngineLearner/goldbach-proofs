import Conjectures.TriangleLogSaving.Fb08.Foundation

noncomputable section
namespace FB08
open Finset
open scoped Classical

theorem order_fiber_card {N : ℕ} [NeZero N] (s : Finset (ZMod N)) {d : ℕ} (hd : 0 < d) :
    (s.filter fun x => addOrderOf x = d).card ≤ d := by
  have h : (s.filter fun x => addOrderOf x = d) ⊆
      Finset.univ.filter (fun x : ZMod N => d • x = 0) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← (mem_filter.mp hx).2, addOrderOf_nsmul_eq_zero]
  exact (card_le_card h).trans (IsAddCyclic.card_nsmul_eq_zero_le hd)

theorem rats_card (N D : ℕ) [NeZero N] : (rats N D).card ≤ D^2 := by
  have h : ∀ r ∈ rats N D, addOrderOf r ∈ Icc 1 D :=
    fun r hr => mem_Icc.mpr ⟨addOrderOf_pos r, mem_rats.mp hr⟩
  have h' := card_le_mul_card_image_of_maps_to h D (fun d hd =>
    (order_fiber_card _ (mem_Icc.mp hd).1).trans (mem_Icc.mp hd).2)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel, pow_two] using h'

theorem farey_harmonic (n : ℕ) :
    (∑ d ∈ Icc 1 n, (d:ℝ)⁻¹) ≤ 1 + Real.log n := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_le_one_add_log n

theorem rats_order_sum (N D : ℕ) [NeZero N] :
    (∑ r ∈ rats N D, ((addOrderOf r : ℝ)⁻¹)^2) ≤ 1 + Real.log D := by
  have h : ∀ r ∈ rats N D, addOrderOf r ∈ Icc 1 D :=
    fun r hr => mem_Icc.mpr ⟨addOrderOf_pos r, mem_rats.mp hr⟩
  rw [← sum_fiberwise_of_maps_to h]
  refine le_trans (sum_le_sum ?_) (farey_harmonic D)
  intro d hd
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hr : (0:ℝ) < d := by exact_mod_cast hd0
  let s := (rats N D).filter fun x => addOrderOf x = d
  have hc : (s.card : ℝ) ≤ d := by exact_mod_cast order_fiber_card (rats N D) hd0
  calc
    _ = ∑ _r ∈ s, ((d:ℝ)⁻¹)^2 := by
      refine sum_congr rfl fun r hr' => ?_
      rw [(mem_filter.mp hr').2]
    _ = (s.card:ℝ) * ((d:ℝ)⁻¹)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (d:ℝ) * ((d:ℝ)⁻¹)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = (d:ℝ)⁻¹ := by rw [sq, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

theorem rats_sub_order {N D : ℕ} [NeZero N] {x y : ZMod N}
    (hx : x ∈ rats N D) (hy : y ∈ rats N D) : addOrderOf (x - y) ≤ D^2 := by
  have hz : addOrderOf (x - y) ∣ addOrderOf x * addOrderOf y := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [smul_sub, mul_smul, smul_comm, addOrderOf_nsmul_eq_zero, smul_zero,
      mul_smul, addOrderOf_nsmul_eq_zero, smul_zero, sub_zero]
  rw [pow_two]
  exact (Nat.le_of_dvd (Nat.mul_pos (addOrderOf_pos x) (addOrderOf_pos y)) hz).trans
    (Nat.mul_le_mul (mem_rats.mp hx) (mem_rats.mp hy))

theorem mult_support {N D : ℕ} [NeZero N] {z : ZMod N} (hz : mult N D z ≠ 0) :
    z ∈ rats N (D^2) := by
  obtain ⟨⟨x,y⟩,h⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨hxy,hs⟩ := mem_filter.mp h
  rw [← hs, mem_rats]
  exact rats_sub_order (mem_product.mp hxy).1 (mem_product.mp hxy).2

end FB08
end

noncomputable section
namespace FB08
open Finset
open scoped Classical

-- The divisor convolution step adapts the local FB03 collision bound.

private def fTau (n : ℕ) : ℝ := n.divisors.card
private theorem fTau_mul (m n : ℕ) : fTau (m*n) ≤ fTau m * fTau n := by
  have hsub : (m*n).divisors ⊆
      (m.divisors ×ˢ n.divisors).image (fun p => p.1*p.2) := by
    intro x hx
    obtain ⟨hx, hn⟩ := Nat.mem_divisors.mp hx
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
    obtain ⟨hm,hn⟩ := not_or.mp (mt mul_eq_zero.mpr hn)
    exact mem_image.mpr ⟨(a,b), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha,hm⟩, Nat.mem_divisors.mpr ⟨hb,hn⟩⟩, rfl⟩
  have hs := (card_le_card hsub).trans card_image_le
  rw [card_product] at hs
  rw [fTau, fTau, fTau, ← Nat.cast_mul]
  exact Nat.cast_le.mpr hs

private theorem fTau_expand (n : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ Icc 1 n, fTau x * f x) =
      ∑ d ∈ Icc 1 n, ∑ m ∈ Icc 1 (n/d), f (d*m) := by
  have he : Ioc 0 n = Icc 1 n := by ext; simp only [mem_Ioc, mem_Icc]; omega
  let U := Icc 1 n ×ˢ Icc 1 n
  calc
    _ = ∑ x ∈ Icc 1 n, ∑ p ∈ U with p.1*p.2 = x, f (p.1*p.2) := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hx,hxn⟩ := mem_Icc.mp hx
      have hx' : x.divisorsAntidiagonal = U.filter (fun p => p.1*p.2 = x) := by
        rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (Nat.ne_of_gt hx) hxn, he]
      rw [← hx', Nat.sum_divisorsAntidiagonal (fun d m => f (d*m))]
      calc
        _ = ∑ _d ∈ x.divisors, f x := by rw [sum_const, nsmul_eq_mul, fTau]
        _ = _ := sum_congr rfl fun d hd => by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _ = ∑ p ∈ U with p.1*p.2 ∈ Icc 1 n, f (p.1*p.2) :=
      sum_fiberwise_eq_sum_filter U _ (fun p => p.1*p.2) (fun p => f (p.1*p.2))
    _ = _ := by
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun d hd => ?_
      have hd' : 0 < d := (mem_Icc.mp hd).1
      have hf : (Icc 1 n).filter (fun m => d*m ∈ Icc 1 n) = Icc 1 (n/d) := by
        ext m
        rw [mem_filter, mem_Icc, mem_Icc, mem_Icc, Nat.le_div_iff_mul_le hd', mul_comm m d]
        exact ⟨fun h => ⟨h.1.1,h.2.2⟩, fun h =>
          ⟨⟨h.1,(Nat.le_mul_of_pos_left _ hd').trans h.2⟩, Nat.mul_pos hd' h.1, h.2⟩⟩
      change (∑ m ∈ Icc 1 n, if d*m ∈ Icc 1 n then f (d*m) else 0) = _
      rw [← sum_filter, hf]

private theorem fTau_moment (n k : ℕ) :
    (∑ d ∈ Icc 1 n, (fTau d)^k * (d:ℝ)⁻¹) ≤ (1 + Real.log n)^(2^k : ℕ) := by
  induction k with
  | zero =>
    simpa only [pow_zero, one_mul, pow_one] using farey_harmonic n
  | succ k ih =>
    rw [pow_succ 2 k, pow_mul]
    simp_rw [pow_succ' (fTau _), mul_assoc]
    rw [fTau_expand n (fun d => (fTau d)^k * (d:ℝ)⁻¹)]
    refine le_trans ?_ (pow_le_pow_left₀
      (by unfold fTau; exact sum_nonneg fun _ _ => by positivity) ih 2)
    rw [sq, sum_mul_sum]
    refine sum_le_sum fun d _ => ?_
    calc
      _ ≤ ∑ m ∈ Icc 1 (n/d), (fTau d ^ k * (d:ℝ)⁻¹) * (fTau m ^ k * (m:ℝ)⁻¹) := by
        refine sum_le_sum fun m _ => ?_
        rw [Nat.cast_mul, mul_inv, mul_mul_mul_comm (fTau d ^ k), ← mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (fTau_mul d m) k) (by positivity)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self n d))
        fun m _ _ => by unfold fTau; positivity


private theorem farey_ratio {N : ℕ} [NeZero N] (x y : ZMod N) :
    addOrderOf x / Nat.gcd (addOrderOf x) (addOrderOf y) ∣ addOrderOf (x - y) := by
  rw [← addOrderOf_nsmul]
  have h : addOrderOf y • (x - y) = addOrderOf y • x := by
    rw [smul_sub, addOrderOf_nsmul_eq_zero, sub_zero]
  rw [← h]
  apply addOrderOf_dvd_of_nsmul_eq_zero
  rw [smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]

private def fPairG {N : ℕ} [NeZero N] (p : ZMod N × ZMod N) : ℕ :=
  Nat.gcd (addOrderOf p.1) (addOrderOf p.2)

private def fRatios {N : ℕ} [NeZero N] (p : ZMod N × ZMod N) : ℕ × ℕ :=
  (addOrderOf p.1 / fPairG p, addOrderOf p.2 / fPairG p)

private theorem ratios_mem {N : ℕ} [NeZero N] {p : ZMod N × ZMod N} {z : ZMod N}
    (hz : p.1 - p.2 = z) :
    fRatios p ∈ (addOrderOf z).divisors ×ˢ (addOrderOf z).divisors := by
  rw [← hz]
  have h := farey_ratio p.2 p.1
  rw [Nat.gcd_comm, ← neg_sub p.1 p.2, addOrderOf_neg] at h
  have hpos := (addOrderOf_pos (p.1 - p.2)).ne'
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨farey_ratio _ _, hpos⟩,
    Nat.mem_divisors.mpr ⟨h,hpos⟩⟩

private theorem ratios_mul {N a b : ℕ} [NeZero N] {p : ZMod N × ZMod N}
    (hr : fRatios p = (a,b)) :
    fPairG p * a = addOrderOf p.1 ∧ fPairG p * b = addOrderOf p.2 := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hr
  exact ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)⟩

private theorem farey_kill {N a b : ℕ} [NeZero N] {p : ZMod N × ZMod N}
    {z : ZMod N} (hz : p.1 - p.2 = z) (hr : fRatios p = (a,b)) :
    addOrderOf z ∣ fPairG p * a * b := by
  obtain ⟨ha,hb⟩ := ratios_mul hr
  rw [← hz, addOrderOf_dvd_iff_nsmul_eq_zero, smul_sub]
  have h₁ : (fPairG p * a * b) • p.1 = 0 := by
    rw [ha, mul_comm, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero]
  have h₂ : (fPairG p * a * b) • p.2 = 0 := by
    rw [mul_right_comm, hb, mul_comm, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero]
  rw [h₁,h₂,sub_zero]

private theorem pair_order_count {N m n : ℕ} [NeZero N] (s : Finset (ZMod N × ZMod N))
    (z : ZMod N) (hm : 0 < m)
    (hs : ∀ p ∈ s, p.1 - p.2 = z ∧ addOrderOf p.1 = m ∧ addOrderOf p.2 = n) :
    s.card ≤ Nat.gcd m n := by
  rcases s.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · rw [h,card_empty]; exact Nat.zero_le _
  obtain ⟨hpz,hp₁,hp₂⟩ := hs p hp
  have ht := IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod N) (Nat.gcd_pos_of_pos_left n hm)
  refine le_trans (card_le_card_of_injOn (fun q => q.1 - p.1) ?_ ?_) ht
  · intro q hq
    obtain ⟨hqz,hq₁,hq₂⟩ := hs q hq
    refine mem_filter.mpr ⟨mem_univ _, addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_gcd ?_ ?_)⟩
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_sub]
      have a : m • p.1 = 0 := by rw [← hp₁, addOrderOf_nsmul_eq_zero]
      have b : m • q.1 = 0 := by rw [← hq₁, addOrderOf_nsmul_eq_zero]
      rw [a,b,sub_zero]
    · have e : q.1 - p.1 = q.2 - p.2 := by linear_combination hqz - hpz
      rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      change n • (q.1 - p.1) = 0
      rw [e, smul_sub]
      have a : n • p.2 = 0 := by rw [← hp₂, addOrderOf_nsmul_eq_zero]
      have b : n • q.2 = 0 := by rw [← hq₂, addOrderOf_nsmul_eq_zero]
      rw [a,b,sub_zero]
  · intro q hq t ht' he
    change q.1 - p.1 = t.1 - p.1 at he
    have e₁ : q.1 = t.1 := by linear_combination he
    have e := (hs q hq).1.trans (hs t ht').1.symm
    rw [e₁] at e
    exact Prod.ext e₁ (by linear_combination -e)

private theorem farey_ratio_count {N D a b : ℕ} [NeZero N] (z : ZMod N)
    (s : Finset (ZMod N × ZMod N)) (ha : 0 < a) (hb : 0 < b)
    (hs : ∀ p ∈ s, p.1 - p.2 = z ∧ fRatios p = (a,b) ∧
      addOrderOf p.1 ≤ D ∧ addOrderOf p.2 ≤ D) :
    s.card ≤ D^2 / addOrderOf z := by
  let h := addOrderOf z
  have hpos : 0 < h := addOrderOf_pos z
  let k := fun p : ZMod N × ZMod N => fPairG p * a * b / h
  have hk (p) (hp : p ∈ s) : k p * h = fPairG p * a * b := by
    exact Nat.div_mul_cancel (farey_kill (hs p hp).1 (hs p hp).2.1)
  have hm : ∀ p ∈ s, k p ∈ Icc 1 (D*b/h) := by
    intro p hp
    obtain ⟨_,hr,hx,_⟩ := hs p hp
    have hh : k p * h = addOrderOf p.1 * b := by rw [hk p hp, (ratios_mul hr).1]
    refine mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hpos).mpr ?_⟩
    · have ht : 0 < k p * h := hh.symm ▸ Nat.mul_pos (addOrderOf_pos p.1) hb
      exact Nat.pos_of_mul_pos_right ht
    · rw [hh]
      exact Nat.mul_le_mul_right _ hx
  have hc (j) (_ : j ∈ Icc 1 (D*b/h)) : (s.filter fun p => k p = j).card ≤ D / b := by
    let T := s.filter fun p => k p = j
    change T.card ≤ _
    rcases T.eq_empty_or_nonempty with e | ⟨p,hp⟩
    · rw [e,card_empty]; exact Nat.zero_le _
    obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
    obtain ⟨_,hr,_,hy⟩ := hs p hp₁
    have hle : fPairG p ≤ D / b := by
      rw [Nat.le_div_iff_mul_le hb, (ratios_mul hr).2]
      exact hy
    refine le_trans (pair_order_count T z (addOrderOf_pos p.1) ?_) hle
    intro q hq
    obtain ⟨hq₁,hq₂⟩ := mem_filter.mp hq
    obtain ⟨hz,hr',_,_⟩ := hs q hq₁
    have he : fPairG q = fPairG p := by
      apply Nat.mul_right_cancel ha
      apply Nat.mul_right_cancel hb
      rw [← hk _ hq₁, ← hk _ hp₁, hq₂, hp₂]
    obtain ⟨h₁,h₂⟩ := ratios_mul hr'
    rw [he] at h₁ h₂
    exact ⟨hz,h₁.symm.trans (ratios_mul hr).1,h₂.symm.trans (ratios_mul hr).2⟩
  have ht := card_le_mul_card_image_of_maps_to hm (D/b) hc
  rw [Nat.card_Icc, Nat.add_sub_cancel] at ht
  refine ht.trans ((Nat.le_div_iff_mul_le hpos).mpr ?_)
  calc
    _ = (D/b) * (D*b/h*h) := by rw [mul_assoc]
    _ ≤ (D/b) * (D*b) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = D * (D/b*b) := by ring
    _ ≤ D^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem mult_count (N D : ℕ) [NeZero N] (z : ZMod N) :
    mult N D z ≤ (D^2 / addOrderOf z) * (addOrderOf z).divisors.card^2 := by
  let s := (rats N D ×ˢ rats N D).filter fun t => t.1 - t.2 = z
  let T := (addOrderOf z).divisors
  have h : ∀ p ∈ s, fRatios p ∈ T ×ˢ T := fun _ hp => ratios_mem (mem_filter.mp hp).2
  change s.card ≤ _ * T.card^2
  rw [sq T.card, ← card_product]
  refine card_le_mul_card_image_of_maps_to h _ ?_
  rintro ⟨a,b⟩ hab
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  refine farey_ratio_count z _ (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb) ?_
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
  obtain ⟨hp₃,hp₄⟩ := mem_filter.mp hp₁
  exact ⟨hp₄,hp₂,mem_rats.mp (mem_product.mp hp₃).1,mem_rats.mp (mem_product.mp hp₃).2⟩

private theorem farey_energy_level (N D : ℕ) [NeZero N] {h : ℕ} (hh : 0 < h) :
    (∑ z ∈ (rats N (D^2)).filter (fun z => addOrderOf z = h),
      (mult N D z : ℝ)^2) ≤ (D:ℝ)^4 * (fTau h ^ 4 * (h:ℝ)⁻¹) := by
  let S := (rats N (D^2)).filter fun z => addOrderOf z = h
  have hsum : (S.card : ℝ) ≤ h := by exact_mod_cast order_fiber_card (rats N (D^2)) hh
  have hpos : (0:ℝ) < h := by exact_mod_cast hh
  have hm (z) (hz : z ∈ S) : (mult N D z : ℝ) ≤ (D:ℝ)^2 / h * (fTau h)^2 := by
    have ht := mult_count N D z
    rw [(mem_filter.mp hz).2] at ht
    have hcast : ((D^2 / h : ℕ):ℝ) ≤ (D:ℝ)^2 / h := by
      rw [← Nat.cast_pow]
      exact Nat.cast_div_le
    have hu : (mult N D z : ℝ) ≤ ((D^2 / h : ℕ):ℝ) * (fTau h)^2 := by
      unfold fTau
      exact_mod_cast ht
    exact hu.trans (mul_le_mul_of_nonneg_right hcast (sq_nonneg _))
  calc
    _ ≤ ∑ _z ∈ S, ((D:ℝ)^2 / h * (fTau h)^2)^2 :=
      sum_le_sum fun z hz => pow_le_pow_left₀ (Nat.cast_nonneg _) (hm z hz) _
    _ ≤ (h:ℝ) * ((D:ℝ)^2 / h * (fTau h)^2)^2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
    _ = _ := by field_simp

theorem mult_energy (N D : ℕ) [NeZero N] :
    (∑ z : ZMod N, (mult N D z : ℝ)^2) ≤
        (D:ℝ)^4 * (1 + Real.log ((D:ℝ)^2))^16 := by
  have h : ∀ z ∈ rats N (D^2), addOrderOf z ∈ Icc 1 (D^2) :=
    fun z hz => mem_Icc.mpr ⟨addOrderOf_pos z, mem_rats.mp hz⟩
  have hm := fTau_moment (D^2) 4
  rw [Nat.cast_pow] at hm
  calc
    _ = ∑ z ∈ rats N (D^2), (mult N D z : ℝ)^2 := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro z _ hz
      have hzero : mult N D z = 0 := by
        by_contra hn
        exact hz (mult_support hn)
      simp [hzero]
    _ ≤ ∑ d ∈ Icc 1 (D^2), (D:ℝ)^4 * ((fTau d)^4 * (d:ℝ)⁻¹) := by
      rw [← sum_fiberwise_of_maps_to h]
      exact sum_le_sum fun d hd => farey_energy_level N D (mem_Icc.mp hd).1
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hm (by positivity)

end FB08
end
