import Mathlib

namespace BohmanPengCoprimeAux

noncomputable def rho (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

lemma fract_nat_div (k q : ℕ) (hq : 0 < q) :
    Int.fract ((k : ℝ) / (q : ℝ)) = ((k % q : ℕ) : ℝ) / (q : ℝ) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdiv : (k : ℝ) = (q : ℝ) * ((k / q : ℕ) : ℝ) + ((k % q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k q).symm
  have hrat : (k : ℝ) / (q : ℝ) = ((k / q : ℕ) : ℝ) + ((k % q : ℕ) : ℝ) / (q : ℝ) := by
    rw [hdiv, add_div, mul_div_cancel_left₀ _ hq0.ne']
  have hlt : ((k % q : ℕ) : ℝ) / (q : ℝ) < 1 := by
    rw [div_lt_one hq0]
    exact_mod_cast Nat.mod_lt k hq
  have hnn : (0 : ℝ) ≤ ((k % q : ℕ) : ℝ) / (q : ℝ) := by positivity
  rw [hrat, show ((k / q : ℕ) : ℝ) = ((k / q : ℤ) : ℝ) by norm_cast,
    Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hnn, hlt⟩]

lemma rho_nat_div_ge (k q d : ℕ) (hq : 0 < q) (hlo : d ≤ k % q) (hhi : k % q + d ≤ q) :
    (d : ℝ) / (q : ℝ) ≤ rho ((k : ℝ) / (q : ℝ)) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  unfold rho
  rw [fract_nat_div k q hq]
  apply le_min
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) hq0.le
  · rw [one_sub_div hq0.ne']
    apply div_le_div_of_nonneg_right _ hq0.le
    have h1 : ((k % q : ℕ) : ℝ) + (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast hhi
    linarith

lemma t_of_coprime_sum {W : Finset ℕ} {M N x y : ℕ}
    (hW : ∀ w ∈ W, 1 ≤ w ∧ w ≤ M)
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hxW : x ∉ W) (hyW : y ∉ W)
    (hcop : Nat.Coprime x y) (hlo : M < x + y) (hhi : x + y ≤ 2 * N) :
    ∃ t : ℝ, 0 < t ∧ ∀ w ∈ W, 1 / (N : ℝ) ≤ rho ((w : ℝ) * t) := by
  set q := x + y
  have hq2 : 2 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have hN0 : 0 < N := by omega
  have hcop_xq : Nat.Coprime x q := by
    exact Nat.coprime_self_add_right.mpr hcop
  have : NeZero q := ⟨hq0.ne'⟩
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime x hcop_xq
  let a : ℕ := (u⁻¹ : (ZMod q)ˣ).val.val
  have ha_lt : a < q := ZMod.val_lt _
  have hax_zmod : (a : ZMod q) * (x : ZMod q) = 1 := by
    have h1 : (a : ZMod q) = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := ZMod.natCast_zmod_val _
    have h2 : (x : ZMod q) = (u : ZMod q) := rfl
    rw [h1, h2]
    exact_mod_cast Units.inv_mul u
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, Nat.cast_zero, zero_mul] at hax_zmod
    have h01 : (0 : ZMod q) = 1 := hax_zmod
    have hne : (0 : ZMod q) ≠ 1 := by
      have : Fact (1 < q) := ⟨by omega⟩
      exact zero_ne_one
    exact hne h01
  have hcop_aq : Nat.Coprime a q := by
    have h1 : (a : ZMod q) = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := ZMod.natCast_zmod_val _
    have hu : IsUnit (a : ZMod q) := by rw [h1]; exact Units.isUnit _
    exact (ZMod.isUnit_iff_coprime a q).mp hu
  refine ⟨(a : ℝ) / (q : ℝ), by positivity, fun w hw => ?_⟩
  have hw1 : 1 ≤ w := (hW w hw).1
  have hwM : w ≤ M := (hW w hw).2
  have hwq : w < q := by omega
  have hmul : (w : ℝ) * ((a : ℝ) / (q : ℝ)) = ((a * w : ℕ) : ℝ) / (q : ℝ) := by
    push_cast; ring
  rw [hmul]
  set r := (a * w) % q
  have hr_lt : r < q := Nat.mod_lt _ hq0
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    have hdvd : q ∣ a * w := Nat.dvd_of_mod_eq_zero hr0
    have hdvdw : q ∣ w := (hcop_aq.symm).dvd_of_dvd_mul_left hdvd
    have hle := Nat.le_of_dvd (by omega) hdvdw
    omega
  have hr_ne1 : r ≠ 1 := by
    intro hr1
    have hmod : ((a * w : ℕ) : ZMod q) = 1 := by
      rw [← ZMod.natCast_mod, show (a * w) % q = 1 from hr1, Nat.cast_one]
    have h1 : (a : ZMod q) * (w : ZMod q) = (a : ZMod q) * (x : ZMod q) := by
      rw [← Nat.cast_mul, hmod, hax_zmod]
    have h2 : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (w : ZMod q) =
        ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (x : ZMod q) := by
      have ha_eq : (a : ZMod q) = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := ZMod.natCast_zmod_val _
      rwa [← ha_eq]
    have hwx_z : (w : ZMod q) = (x : ZMod q) := Units.mul_right_inj (u⁻¹) |>.mp h2
    have hwx : w = x := by
      have h3 := congrArg ZMod.val hwx_z
      rw [ZMod.val_natCast_of_lt hwq, ZMod.val_natCast_of_lt (by omega : x < q)] at h3
      exact h3
    exact hxW (hwx ▸ hw)
  have hr_neq1 : r ≠ q - 1 := by
    intro hrq1
    have hmod : ((a * w : ℕ) : ZMod q) + 1 = 0 := by
      rw [← ZMod.natCast_mod, show (a * w) % q = q - 1 from hrq1]
      have hcast : ((q - 1 : ℕ) : ZMod q) + 1 = (q : ZMod q) := by
        calc ((q - 1 : ℕ) : ZMod q) + 1 = ((q - 1 + 1 : ℕ) : ZMod q) := by push_cast; rfl
          _ = (q : ZMod q) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
      rw [hcast, ZMod.natCast_self]
    have hay : (a : ZMod q) * (y : ZMod q) + 1 = 0 := by
      have hxy : (x : ZMod q) + (y : ZMod q) = 0 := by
        rw [← Nat.cast_add]; exact ZMod.natCast_self q
      calc (a : ZMod q) * (y : ZMod q) + 1
          = (a : ZMod q) * (y : ZMod q) + (a : ZMod q) * (x : ZMod q) := by rw [hax_zmod]
        _ = (a : ZMod q) * ((x : ZMod q) + (y : ZMod q)) := by ring
        _ = 0 := by rw [hxy, mul_zero]
    have h1 : (a : ZMod q) * (w : ZMod q) = (a : ZMod q) * (y : ZMod q) := by
      have h0 : ((a * w : ℕ) : ZMod q) + 1 = (a : ZMod q) * (y : ZMod q) + 1 := hmod.trans hay.symm
      rw [Nat.cast_mul] at h0
      exact add_right_cancel h0
    have h2 : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (w : ZMod q) =
        ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (y : ZMod q) := by
      have ha_eq : (a : ZMod q) = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := ZMod.natCast_zmod_val _
      rwa [← ha_eq]
    have hwy_z : (w : ZMod q) = (y : ZMod q) := Units.mul_right_inj (u⁻¹) |>.mp h2
    have hwy : w = y := by
      have h3 := congrArg ZMod.val hwy_z
      rw [ZMod.val_natCast_of_lt hwq, ZMod.val_natCast_of_lt (by omega : y < q)] at h3
      exact h3
    exact hyW (hwy ▸ hw)
  have hge := rho_nat_div_ge (a * w) q 2 hq0 (by omega) (by omega)
  have h2q : (1 : ℝ) / (N : ℝ) ≤ (2 : ℝ) / (q : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hN0) (Nat.cast_pos.mpr hq0)]
    have hqle : (q : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hhi
    linarith
  exact h2q.trans hge

lemma t_of_large_missing {W : Finset ℕ} {M N x : ℕ}
    (hW : ∀ w ∈ W, 1 ≤ w ∧ w ≤ M)
    (hx_lo : M < 2 * x) (hx_hi : x ≤ N) (hxW : x ∉ W) :
    ∃ t : ℝ, 0 < t ∧ ∀ w ∈ W, 1 / (N : ℝ) ≤ rho ((w : ℝ) * t) := by
  have hx0 : 0 < x := by omega
  have hN0 : 0 < N := by omega
  refine ⟨1 / (x : ℝ), by positivity, fun w hw => ?_⟩
  have hw1 : 1 ≤ w := (hW w hw).1
  have hwM : w ≤ M := (hW w hw).2
  have hmul : (w : ℝ) * (1 / (x : ℝ)) = (w : ℝ) / (x : ℝ) := by ring
  rw [hmul]
  have hmod_ne0 : w % x ≠ 0 := by
    intro h0
    have hdvd : x ∣ w := Nat.dvd_of_mod_eq_zero h0
    obtain ⟨k, hk⟩ := hdvd
    have hk1 : k = 1 := by
      have : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; omega
      have : k < 2 := by
        by_contra hge; push_neg at hge
        have : 2 * x ≤ x * k := by nlinarith
        omega
      omega
    rw [hk1, mul_one] at hk
    exact hxW (hk ▸ hw)
  have hlt := Nat.mod_lt w hx0
  have hge := rho_nat_div_ge w x 1 hx0 (by omega) (by omega)
  have h1x : (1 : ℝ) / (N : ℝ) ≤ (1 : ℝ) / (x : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hx0) (by exact_mod_cast hx_hi)
  simpa using h1x.trans hge

lemma t_of_small_missing {W : Finset ℕ} {M₀ N x : ℕ}
    (hW : ∀ w ∈ W, 1 ≤ w ∧ w ≤ 2 * N - M₀)
    (hM₀ : M₀ < 2 * N)
    (hx1 : 1 ≤ x) (hx_hi : 2 * x ≤ M₀) (hxW : x ∉ W) :
    ∃ t : ℝ, 0 < t ∧ ∀ w ∈ W, 1 / (N : ℝ) ≤ rho ((w : ℝ) * t) := by
  set r := (2 * N - 1) % x
  have hr_lt : r < x := Nat.mod_lt _ (by omega)
  set q := 2 * N - r
  set y := q - x
  have hq_le : q ≤ 2 * N := Nat.sub_le _ _
  have hy_gt : 2 * N - M₀ < y := by omega
  have hy1 : 1 ≤ y := by omega
  have hxy : x + y = q := by omega
  have hyW : y ∉ W := by
    intro hyw
    have := (hW y hyw).2
    omega
  have hxdvd : x ∣ q - 1 := by
    have hd := Nat.div_add_mod (2 * N - 1) x
    have hq1 : q - 1 = x * ((2 * N - 1) / x) := by omega
    exact ⟨(2 * N - 1) / x, hq1⟩
  have hcop_xq : Nat.Coprime x q := by
    obtain ⟨k, hk⟩ := hxdvd
    have hqk : q = 1 + x * k := by omega
    rw [hqk, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
    have hmod : (1 + x * k) % x = 1 % x := Nat.add_mul_mod_self_left 1 x k
    rw [hmod]
    by_cases hx1' : x = 1
    · subst hx1'; simp
    · rw [Nat.mod_eq_of_lt (by omega : 1 < x)]; exact Nat.gcd_one_left x
  have hcop_xy : Nat.Coprime x y := by
    have h1 : Nat.Coprime x (x + y) := hxy ▸ hcop_xq
    have h2 := (Nat.coprime_self_add_right (m := x) (n := y)).mp h1
    exact h2
  exact t_of_coprime_sum hW hx1 hy1 hxW hyW hcop_xy (by omega) (by omega)

-- Arithmetic progression of step 2 and length m starting at a
def ap2 (a m : ℕ) : Finset ℕ :=
  (Finset.range m).image (fun i => a + 2 * i)

lemma card_ap2 (a m : ℕ) : (ap2 a m).card = m := by
  unfold ap2
  rw [Finset.card_image_of_injective _ (fun i j h => by omega), Finset.card_range]

lemma mem_ap2_iff (a m x : ℕ) :
    x ∈ ap2 a m ↔ ∃ i < m, x = a + 2 * i := by
  unfold ap2
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

-- Partition an interval [a, a + 2m) into even and odd step-2 progressions
lemma interval_split_ap2 (a m : ℕ) :
    Finset.Ico a (a + 2 * m) = ap2 a m ∪ ap2 (a + 1) m ∧
    Disjoint (ap2 a m) (ap2 (a + 1) m) := by
  constructor
  · ext x
    simp only [Finset.mem_Ico, Finset.mem_union, mem_ap2_iff]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hp : (x - a) % 2 = 0
      · left; exact ⟨(x - a) / 2, by omega, by omega⟩
      · right; exact ⟨(x - a - 1) / 2, by omega, by omega⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_ap2_iff] at hx1 hx2
    rcases hx1 with ⟨i, _, rfl⟩
    rcases hx2 with ⟨j, _, h⟩
    omega

-- Pigeonhole reduction to a pair of step-2 APs of equal length m ∈ [m₀, 2*m₀)
lemma pigeonhole_ap_pair {W : Finset ℕ} {N M₀ m₀ : ℕ}
    (hW : ∀ w ∈ W, 1 ≤ w ∧ w ≤ 2 * N - M₀)
    (hWcard : W.card = N - 1)
    (hpar : N % 2 = M₀ % 2)
    (hm₀ : 0 < m₀)
    (hM₀_lo : 4 * m₀ ≤ M₀ / 2)
    (hM₀_hi : M₀ + 2 * m₀ ≤ N) :
    (∃ t : ℝ, 0 < t ∧ ∀ w ∈ W, 1 / (N : ℝ) ≤ rho ((w : ℝ) * t)) ∨
    ∃ (m a b : ℕ) (S T : Finset ℕ),
      m₀ ≤ m ∧ m < 2 * m₀ ∧
      S ⊆ ap2 a m ∧ T ⊆ ap2 b m ∧
      S.Nonempty ∧ T.Nonempty ∧ m + 1 ≤ S.card + T.card ∧
      (∀ s ∈ S, s % 2 = 1) ∧
      (∀ s ∈ S, 1 ≤ s ∧ s ≤ 2 * N ∧ s ∉ W) ∧
      (∀ t ∈ T, 1 ≤ t ∧ t ≤ 2 * N ∧ t ∉ W) ∧
      (∀ s ∈ S, ∀ t ∈ T, 2 * N - M₀ < s + t ∧ s + t ≤ 2 * N) := by
  classical
  set M := 2 * N - M₀
  -- Check small missing elements [1, M₀ / 2]
  by_cases hsm : ∃ x ∈ Finset.Icc 1 (M₀ / 2), x ∉ W
  · obtain ⟨x, hx, hxW⟩ := hsm
    rw [Finset.mem_Icc] at hx
    exact Or.inl (t_of_small_missing hW (by omega) hx.1 (by omega) hxW)
  push_neg at hsm
  -- Check large missing elements (M / 2, N]
  by_cases hlg : ∃ x ∈ Finset.Icc (M / 2 + 1) N, x ∉ W
  · obtain ⟨x, hx, hxW⟩ := hlg
    rw [Finset.mem_Icc] at hx
    exact Or.inl (t_of_large_missing hW (by omega) hx.2 hxW)
  push_neg at hlg
  -- Define V = [1, M] \ W, A = [M₀/2 + 1, M/2], B = [N + 1, M]
  right
  set V := Finset.Icc 1 M \ W
  set D := N - M₀
  have hD_even : D % 2 = 0 := by omega
  have hD_ge : 2 * m₀ ≤ D := by omega
  have hV_card : V.card = D + 1 := by
    have hsub : W ⊆ Finset.Icc 1 M := fun w hw => Finset.mem_Icc.mpr (hW w hw)
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Icc]
    omega
  set A := Finset.Ico (M₀ / 2 + 1) (M₀ / 2 + 1 + D)
  set B := Finset.Ico (N + 1) (N + 1 + D)
  have hA_eq : A = Finset.Icc (M₀ / 2 + 1) (M / 2) := by
    ext x; simp only [A, Finset.mem_Ico, Finset.mem_Icc]; omega
  have hB_eq : B = Finset.Icc (N + 1) M := by
    ext x; simp only [B, Finset.mem_Ico, Finset.mem_Icc]; omega
  have hV_sub : V ⊆ A ∪ B := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hx
    rw [Finset.mem_union, hA_eq, hB_eq, Finset.mem_Icc, Finset.mem_Icc]
    by_cases hx1 : x ≤ M₀ / 2
    · exact absurd (hsm x (Finset.mem_Icc.mpr ⟨hx.1.1, hx1⟩)) hx.2
    · by_cases hx2 : x ≤ M / 2
      · left; omega
      · by_cases hx3 : x ≤ N
        · exact absurd (hlg x (Finset.mem_Icc.mpr ⟨by omega, hx3⟩)) hx.2
        · right; omega
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_Ico] at hxA hxB; omega
  have hVAB : (V ∩ A).card + (V ∩ B).card = D + 1 := by
    rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAB_disj),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hV_sub, hV_card]
  -- Partition {0, ..., D-1} into K blocks of even lengths L_k ∈ [2*m₀, 4*m₀)
  set K := D / (2 * m₀)
  have hK_pos : 1 ≤ K := Nat.div_pos hD_ge (by omega)
  let bStart : ℕ → ℕ := fun k => k * (2 * m₀)
  let bLen : ℕ → ℕ := fun k => if k + 1 < K then 2 * m₀ else D - k * (2 * m₀)
  have hbLen_even : ∀ k < K, bLen k % 2 = 0 := by
    intro k hk; dsimp only [bLen]; split_ifs
    · omega
    · have h2k : (k * (2 * m₀)) % 2 = 0 := by
        have : k * (2 * m₀) = 2 * (k * m₀) := by ring
        omega
      omega
  have hbLen_lo : ∀ k < K, 2 * m₀ ≤ bLen k := by
    intro k hk; dsimp only [bLen]; split_ifs with hlt
    · exact le_refl _
    · have hk_eq : k = K - 1 := by omega
      have hmul : K * (2 * m₀) ≤ D := Nat.div_mul_le_self D (2 * m₀)
      have hkm : k * (2 * m₀) + 2 * m₀ = K * (2 * m₀) := by
        calc k * (2 * m₀) + 2 * m₀ = (k + 1) * (2 * m₀) := by ring
          _ = K * (2 * m₀) := by rw [hk_eq, Nat.sub_add_cancel hK_pos]
      omega
  have hbLen_hi : ∀ k < K, bLen k < 4 * m₀ := by
    intro k hk; dsimp only [bLen]; split_ifs with hlt
    · omega
    · have hk_eq : k = K - 1 := by omega
      have hdiv : K * (2 * m₀) + D % (2 * m₀) = D := by rw [mul_comm]; exact Nat.div_add_mod D (2 * m₀)
      have hmod := Nat.mod_lt D (show 0 < 2 * m₀ by omega)
      have hkm : k * (2 * m₀) + 2 * m₀ = K * (2 * m₀) := by
        calc k * (2 * m₀) + 2 * m₀ = (k + 1) * (2 * m₀) := by ring
          _ = K * (2 * m₀) := by rw [hk_eq, Nat.sub_add_cancel hK_pos]
      omega
  let Ik : ℕ → Finset ℕ := fun k =>
    Finset.Ico (M₀ / 2 + 1 + bStart k) (M₀ / 2 + 1 + bStart k + bLen k)
  let Jk : ℕ → Finset ℕ := fun k =>
    Finset.Ico (M + 1 - bStart k - bLen k) (M + 1 - bStart k)
  have hbEnd_le : ∀ k < K, bStart k + bLen k ≤ D := by
    intro k hk; dsimp only [bStart, bLen]; split_ifs with hlt
    · have hmul : K * (2 * m₀) ≤ D := Nat.div_mul_le_self D (2 * m₀)
      have : (k + 1) * (2 * m₀) ≤ K * (2 * m₀) := Nat.mul_le_mul_right _ (by omega)
      linarith
    · have hmul : k * (2 * m₀) ≤ K * (2 * m₀) := Nat.mul_le_mul_right _ (by omega)
      have hmul2 : K * (2 * m₀) ≤ D := Nat.div_mul_le_self D (2 * m₀)
      omega
  have hSumLen : ∑ k ∈ Finset.range K, bLen k = D := by
    have hrec : ∀ j ≤ K, ∑ k ∈ Finset.range j, bLen k =
        if j < K then j * (2 * m₀) else D := by
      intro j
      induction j with
      | zero => intro _; simp [show (0 : ℕ) < K by omega]
      | succ j ih =>
        intro hj
        rw [Finset.sum_range_succ, ih (by omega)]
        rw [if_pos (by omega : j < K)]
        dsimp only [bLen]
        split_ifs with hlt
        · ring
        · have hmul : j * (2 * m₀) ≤ D :=
            (Nat.mul_le_mul_right _ (by omega : j ≤ K)).trans (Nat.div_mul_le_self D (2 * m₀))
          omega
    simpa using hrec K (le_refl K)
  have hA_cov : A ⊆ (Finset.range K).biUnion Ik := by
    intro x hx
    simp only [A, Finset.mem_Ico] at hx
    set s := x - (M₀ / 2 + 1)
    have hs : s < D := by omega
    set k := min (s / (2 * m₀)) (K - 1)
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [Ik, bStart, bLen, Finset.mem_Ico]
    by_cases hlt : s / (2 * m₀) < K - 1
    · have hk : k = s / (2 * m₀) := min_eq_left (by omega)
      rw [hk, if_pos (by omega)]
      have hdiv : (s / (2 * m₀)) * (2 * m₀) + s % (2 * m₀) = s := by
        rw [mul_comm]; exact Nat.div_add_mod s (2 * m₀)
      have hmod := Nat.mod_lt s (show 0 < 2 * m₀ by omega)
      omega
    · have hk : k = K - 1 := min_eq_right (by omega)
      rw [hk, if_neg (by omega)]
      have hge : (K - 1) * (2 * m₀) ≤ s :=
        (Nat.mul_le_mul_right _ (by omega : K - 1 ≤ s / (2 * m₀))).trans (Nat.div_mul_le_self s (2 * m₀))
      omega
  have hB_cov : B ⊆ (Finset.range K).biUnion Jk := by
    intro y hy
    simp only [B, Finset.mem_Ico] at hy
    set s := M - y
    have hs : s < D := by omega
    set k := min (s / (2 * m₀)) (K - 1)
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [Jk, bStart, bLen, Finset.mem_Ico]
    by_cases hlt : s / (2 * m₀) < K - 1
    · have hk : k = s / (2 * m₀) := min_eq_left (by omega)
      rw [hk, if_pos (by omega)]
      have hdiv : (s / (2 * m₀)) * (2 * m₀) + s % (2 * m₀) = s := by
        rw [mul_comm]; exact Nat.div_add_mod s (2 * m₀)
      have hmod := Nat.mod_lt s (show 0 < 2 * m₀ by omega)
      omega
    · have hk : k = K - 1 := min_eq_right (by omega)
      rw [hk, if_neg (by omega)]
      have hge : (K - 1) * (2 * m₀) ≤ s :=
        (Nat.mul_le_mul_right _ (by omega : K - 1 ≤ s / (2 * m₀))).trans (Nat.div_mul_le_self s (2 * m₀))
      omega
  have hSumVA : (V ∩ A).card ≤ ∑ k ∈ Finset.range K, (V ∩ Ik k).card := by
    calc (V ∩ A).card ≤ ((Finset.range K).biUnion (fun k => V ∩ Ik k)).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_inter] at hx
          have := hA_cov hx.2
          rw [Finset.mem_biUnion] at this ⊢
          obtain ⟨k, hk, hxk⟩ := this
          exact ⟨k, hk, Finset.mem_inter.mpr ⟨hx.1, hxk⟩⟩
      _ ≤ ∑ k ∈ Finset.range K, (V ∩ Ik k).card := Finset.card_biUnion_le
  have hSumVB : (V ∩ B).card ≤ ∑ k ∈ Finset.range K, (V ∩ Jk k).card := by
    calc (V ∩ B).card ≤ ((Finset.range K).biUnion (fun k => V ∩ Jk k)).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_inter] at hx
          have := hB_cov hx.2
          rw [Finset.mem_biUnion] at this ⊢
          obtain ⟨k, hk, hxk⟩ := this
          exact ⟨k, hk, Finset.mem_inter.mpr ⟨hx.1, hxk⟩⟩
      _ ≤ ∑ k ∈ Finset.range K, (V ∩ Jk k).card := Finset.card_biUnion_le
  have hSumBoth : ∑ k ∈ Finset.range K, bLen k <
      ∑ k ∈ Finset.range K, ((V ∩ Ik k).card + (V ∩ Jk k).card) := by
    rw [Finset.sum_add_distrib, hSumLen]; omega
  obtain ⟨k, hk, hgt⟩ := Finset.exists_lt_of_sum_lt hSumBoth
  rw [Finset.mem_range] at hk
  set m := bLen k / 2
  have hm_eq : bLen k = 2 * m := by have := hbLen_even k hk; omega
  have hm_lo : m₀ ≤ m := by have := hbLen_lo k hk; omega
  have hm_hi : m < 2 * m₀ := by have := hbLen_hi k hk; omega
  set a0 := M₀ / 2 + 1 + bStart k
  set b0 := M + 1 - bStart k - 2 * m
  have hIk_eq : Ik k = Finset.Ico a0 (a0 + 2 * m) := by simp [Ik, a0, hm_eq]
  have hJk_eq : Jk k = Finset.Ico b0 (b0 + 2 * m) := by
    have hle := hbEnd_le k hk
    have h1 : b0 + 2 * m = M + 1 - bStart k := by omega
    simp [Jk, b0, hm_eq, h1]
  -- Check sum bounds for any x ∈ Ik k and y ∈ Jk k
  have hsum_bd : ∀ x ∈ Ik k, ∀ y ∈ Jk k, M < x + y ∧ x + y ≤ 2 * N := by
    intro x hx y hy
    rw [hIk_eq, Finset.mem_Ico] at hx
    rw [hJk_eq, Finset.mem_Ico] at hy
    have hle := hbEnd_le k hk
    omega
  -- Split Ik k and Jk k by parity into odd and even step-2 APs
  obtain ⟨hI_un, hI_disj⟩ := interval_split_ap2 a0 m
  obtain ⟨hJ_un, hJ_disj⟩ := interval_split_ap2 b0 m
  let I_odd := if a0 % 2 = 1 then ap2 a0 m else ap2 (a0 + 1) m
  let I_even := if a0 % 2 = 1 then ap2 (a0 + 1) m else ap2 a0 m
  let J_odd := if b0 % 2 = 1 then ap2 b0 m else ap2 (b0 + 1) m
  let J_even := if b0 % 2 = 1 then ap2 (b0 + 1) m else ap2 b0 m
  have hI_split : Ik k = I_odd ∪ I_even ∧ Disjoint I_odd I_even := by
    rw [hIk_eq]
    by_cases hp : a0 % 2 = 1
    · simp [I_odd, I_even, hp, hI_un, hI_disj]
    · simp only [I_odd, I_even, hp, ↓reduceIte]
      exact ⟨by rw [Finset.union_comm]; exact hI_un, hI_disj.symm⟩
  have hJ_split : Jk k = J_odd ∪ J_even ∧ Disjoint J_odd J_even := by
    rw [hJk_eq]
    by_cases hp : b0 % 2 = 1
    · simp [J_odd, J_even, hp, hJ_un, hJ_disj]
    · simp only [J_odd, J_even, hp, ↓reduceIte]
      exact ⟨by rw [Finset.union_comm]; exact hJ_un, hJ_disj.symm⟩
  have hI_card : (V ∩ Ik k).card = (V ∩ I_odd).card + (V ∩ I_even).card := by
    rw [hI_split.1, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hI_split.2)]
  have hJ_card : (V ∩ Jk k).card = (V ∩ J_odd).card + (V ∩ J_even).card := by
    rw [hJ_split.1, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hJ_split.2)]
  have hIodd_par : ∀ x ∈ I_odd, x % 2 = 1 := by
    intro x hx; dsimp only [I_odd] at hx; split_ifs at hx with hp <;>
    · rw [mem_ap2_iff] at hx; obtain ⟨i, _, rfl⟩ := hx; omega
  have hJodd_par : ∀ y ∈ J_odd, y % 2 = 1 := by
    intro y hy; dsimp only [J_odd] at hy; split_ifs at hy with hp <;>
    · rw [mem_ap2_iff] at hy; obtain ⟨i, _, rfl⟩ := hy; omega
  have hIodd_card : I_odd.card = m := by
    dsimp only [I_odd]; split_ifs <;> exact card_ap2 _ m
  have hIeven_card : I_even.card = m := by
    dsimp only [I_even]; split_ifs <;> exact card_ap2 _ m
  have hJodd_card : J_odd.card = m := by
    dsimp only [J_odd]; split_ifs <;> exact card_ap2 _ m
  have hJeven_card : J_even.card = m := by
    dsimp only [J_even]; split_ifs <;> exact card_ap2 _ m
  -- Either (V ∩ I_odd) + (V ∩ J_even) >= m + 1 OR (V ∩ J_odd) + (V ∩ I_even) >= m + 1
  by_cases hcase : m + 1 ≤ (V ∩ I_odd).card + (V ∩ J_even).card
  · refine ⟨m, if a0 % 2 = 1 then a0 else a0 + 1, if b0 % 2 = 1 then b0 + 1 else b0,
      V ∩ I_odd, V ∩ J_even, hm_lo, hm_hi, ?_, ?_, ?_, ?_, hcase, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact (Finset.mem_inter.mp hx).2 |> fun h => by
        dsimp only [I_odd] at h; split_ifs at h ⊢ <;> exact h
    · intro y hy; exact (Finset.mem_inter.mp hy).2 |> fun h => by
        dsimp only [J_even] at h; split_ifs at h ⊢ <;> exact h
    · rw [Finset.nonempty_iff_ne_empty]
      intro hem
      have h1 : (V ∩ J_even).card ≤ m :=
        (Finset.card_le_card Finset.inter_subset_right).trans hJeven_card.le
      rw [hem, Finset.card_empty] at hcase; omega
    · rw [Finset.nonempty_iff_ne_empty]
      intro hem
      have h1 : (V ∩ I_odd).card ≤ m :=
        (Finset.card_le_card Finset.inter_subset_right).trans hIodd_card.le
      rw [hem, Finset.card_empty] at hcase; omega
    · intro s hs; exact hIodd_par s (Finset.mem_inter.mp hs).2
    · intro s hs
      have hV' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hs).1
      have hI' := Finset.mem_Icc.mp hV'.1
      exact ⟨hI'.1, by omega, hV'.2⟩
    · intro t ht
      have hV' := Finset.mem_sdiff.mp (Finset.mem_inter.mp ht).1
      have hI' := Finset.mem_Icc.mp hV'.1
      exact ⟨hI'.1, by omega, hV'.2⟩
    · intro s hs t ht
      have hsI : s ∈ Ik k := by rw [hI_split.1]; exact Finset.mem_union_left _ (Finset.mem_inter.mp hs).2
      have htJ : t ∈ Jk k := by rw [hJ_split.1]; exact Finset.mem_union_right _ (Finset.mem_inter.mp ht).2
      exact hsum_bd s hsI t htJ
  · have hcase2 : m + 1 ≤ (V ∩ J_odd).card + (V ∩ I_even).card := by omega
    refine ⟨m, if b0 % 2 = 1 then b0 else b0 + 1, if a0 % 2 = 1 then a0 + 1 else a0,
      V ∩ J_odd, V ∩ I_even, hm_lo, hm_hi, ?_, ?_, ?_, ?_, hcase2, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact (Finset.mem_inter.mp hx).2 |> fun h => by
        dsimp only [J_odd] at h; split_ifs at h ⊢ <;> exact h
    · intro y hy; exact (Finset.mem_inter.mp hy).2 |> fun h => by
        dsimp only [I_even] at h; split_ifs at h ⊢ <;> exact h
    · rw [Finset.nonempty_iff_ne_empty]
      intro hem
      have h1 : (V ∩ I_even).card ≤ m :=
        (Finset.card_le_card Finset.inter_subset_right).trans hIeven_card.le
      rw [hem, Finset.card_empty] at hcase2; omega
    · rw [Finset.nonempty_iff_ne_empty]
      intro hem
      have h1 : (V ∩ J_odd).card ≤ m :=
        (Finset.card_le_card Finset.inter_subset_right).trans hJodd_card.le
      rw [hem, Finset.card_empty] at hcase2; omega
    · intro s hs; exact hJodd_par s (Finset.mem_inter.mp hs).2
    · intro s hs
      have hV' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hs).1
      have hI' := Finset.mem_Icc.mp hV'.1
      exact ⟨hI'.1, by omega, hV'.2⟩
    · intro t ht
      have hV' := Finset.mem_sdiff.mp (Finset.mem_inter.mp ht).1
      have hI' := Finset.mem_Icc.mp hV'.1
      exact ⟨hI'.1, by omega, hV'.2⟩
    · intro s hs t ht
      have hsJ : s ∈ Jk k := by rw [hJ_split.1]; exact Finset.mem_union_left _ (Finset.mem_inter.mp hs).2
      have htI : t ∈ Ik k := by rw [hI_split.1]; exact Finset.mem_union_right _ (Finset.mem_inter.mp ht).2
      have hbd := hsum_bd t htI s hsJ
      omega

-- ============================================================
-- SECTION 2: Cross-intersecting product measure bound
-- ============================================================

def boolWeight {r : ℕ} (q : Fin r → ℝ) (v : Fin r → Bool) : ℝ :=
  ∏ i : Fin r, if v i then q i else 1 - q i

def boolMeas {r : ℕ} (q : Fin r → ℝ) (A : Finset (Fin r → Bool)) : ℝ :=
  ∑ v ∈ A, boolWeight q v

lemma boolWeight_nonneg {r : ℕ} {q : Fin r → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (v : Fin r → Bool) :
    0 ≤ boolWeight q v := by
  apply Finset.prod_nonneg
  intro i _; split_ifs
  · exact (hq i).1
  · linarith [(hq i).2]

lemma boolMeas_univ (r : ℕ) (q : Fin r → ℝ) :
    boolMeas q Finset.univ = 1 := by
  induction r with
  | zero =>
    unfold boolMeas boolWeight
    simp
  | succ r ih =>
    let q' : Fin r → ℝ := fun i => q i.castSucc
    have hsplit : boolMeas q Finset.univ =
        (1 - q (Fin.last r)) * boolMeas q' Finset.univ +
        q (Fin.last r) * boolMeas q' Finset.univ := by
      unfold boolMeas
      let e : (Fin (r + 1) → Bool) ≃ (Fin r → Bool) × Bool :=
        { toFun := fun v => (fun i => v i.castSucc, v (Fin.last r))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun v => by
            ext i; refine Fin.lastCases ?_ ?_ i <;> simp
          right_inv := fun ⟨u, b⟩ => by
            ext i <;> simp }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right, Fintype.sum_bool]
      have hT : ∑ u : Fin r → Bool, boolWeight q (e.symm (u, true)) =
          q (Fin.last r) * ∑ u : Fin r → Bool, boolWeight q' u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        unfold boolWeight
        rw [Fin.prod_univ_castSucc]
        simp [e, q', mul_comm]
      have hF : ∑ u : Fin r → Bool, boolWeight q (e.symm (u, false)) =
          (1 - q (Fin.last r)) * ∑ u : Fin r → Bool, boolWeight q' u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        unfold boolWeight
        rw [Fin.prod_univ_castSucc]
        simp [e, q', mul_comm]
      rw [hT, hF]; ring
    rw [hsplit, ih q']; ring

lemma boolMeas_le_one {r : ℕ} {q : Fin r → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (A : Finset (Fin r → Bool)) :
    boolMeas q A ≤ 1 := by
  rw [← boolMeas_univ r q]
  exact Finset.sum_le_univ_sum_of_nonneg (fun v => boolWeight_nonneg hq v)

lemma boolMeas_of_zero_not_mem {r : ℕ} {q : Fin r → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) {A : Finset (Fin r → Bool)}
    (h0 : (fun _ => false) ∉ A) :
    boolMeas q A ≤ 1 - ∏ i : Fin r, (1 - q i) := by
  have hsub : A ⊆ Finset.univ.erase (fun _ => false) := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨fun h => h0 (h ▸ hv), Finset.mem_univ v⟩
  have h1 : boolMeas q A ≤ boolMeas q (Finset.univ.erase (fun _ => false)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => boolWeight_nonneg hq v)
  have h2 : boolMeas q (Finset.univ.erase (fun _ => false)) +
      boolWeight q (fun _ => false) = boolMeas q Finset.univ :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have h3 : boolWeight q (fun _ => false) = ∏ i : Fin r, (1 - q i) := by
    unfold boolWeight; simp
  rw [boolMeas_univ, h3] at h2
  linarith

lemma boolMeas_succ_split {r : ℕ} (q : Fin (r + 1) → ℝ)
    (A : Finset (Fin (r + 1) → Bool)) :
    let q' : Fin r → ℝ := fun i => q i.castSucc
    let A0 : Finset (Fin r → Bool) := Finset.univ.filter (fun u => Fin.snoc u false ∈ A)
    let A1 : Finset (Fin r → Bool) := Finset.univ.filter (fun u => Fin.snoc u true ∈ A)
    boolMeas q A = (1 - q (Fin.last r)) * boolMeas q' A0 + q (Fin.last r) * boolMeas q' A1 := by
  intro q' A0 A1
  unfold boolMeas
  let e : (Fin (r + 1) → Bool) ≃ (Fin r → Bool) × Bool :=
    { toFun := fun v => (fun i => v i.castSucc, v (Fin.last r))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun v => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      right_inv := fun ⟨u, b⟩ => by ext i <;> simp }
  have hsum : ∑ v ∈ A, boolWeight q v =
      ∑ v : Fin (r + 1) → Bool, if v ∈ A then boolWeight q v else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right, Fintype.sum_bool]
  have hT : ∑ u : Fin r → Bool, (if e.symm (u, true) ∈ A then boolWeight q (e.symm (u, true)) else 0) =
      q (Fin.last r) * ∑ u ∈ A1, boolWeight q' u := by
    rw [Finset.mul_sum]
    have h1 : ∀ u : Fin r → Bool,
        (if e.symm (u, true) ∈ A then boolWeight q (e.symm (u, true)) else 0) =
        if u ∈ A1 then q (Fin.last r) * boolWeight q' u else 0 := by
      intro u
      by_cases hm : e.symm (u, true) ∈ A
      · have hm1 : u ∈ A1 := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hm⟩
        rw [if_pos hm, if_pos hm1]; unfold boolWeight; rw [Fin.prod_univ_castSucc]; simp [e, q', mul_comm]
      · have hm1 : u ∉ A1 := fun h => hm (Finset.mem_filter.mp h).2
        rw [if_neg hm, if_neg hm1]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  have hF : ∑ u : Fin r → Bool, (if e.symm (u, false) ∈ A then boolWeight q (e.symm (u, false)) else 0) =
      (1 - q (Fin.last r)) * ∑ u ∈ A0, boolWeight q' u := by
    rw [Finset.mul_sum]
    have h1 : ∀ u : Fin r → Bool,
        (if e.symm (u, false) ∈ A then boolWeight q (e.symm (u, false)) else 0) =
        if u ∈ A0 then (1 - q (Fin.last r)) * boolWeight q' u else 0 := by
      intro u
      by_cases hm : e.symm (u, false) ∈ A
      · have hm0 : u ∈ A0 := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hm⟩
        rw [if_pos hm, if_pos hm0]; unfold boolWeight; rw [Fin.prod_univ_castSucc]; simp [e, q', mul_comm]
      · have hm0 : u ∉ A0 := fun h => hm (Finset.mem_filter.mp h).2
        rw [if_neg hm, if_neg hm0]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hT, hF]; ring

lemma cross_intersecting_measure_le :
    ∀ (r : ℕ), 1 ≤ r → ∀ (q : Fin r → ℝ),
      (∀ i, 0 ≤ q i ∧ q i ≤ 1 / 3) →
      ∀ (A B : Finset (Fin r → Bool)),
        A.Nonempty → B.Nonempty →
        (∀ a ∈ A, ∀ b ∈ B, ∃ i : Fin r, a i = true ∧ b i = true) →
        boolMeas q A + boolMeas q B ≤ 1 - (1 / 2 : ℝ) * ∏ i : Fin r, (1 - q i) := by
  intro r
  induction r with
  | zero => intro h0; omega
  | succ r ih =>
    intro _ q hq A B hAne hBne hcross
    have hq01 : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := fun i => ⟨(hq i).1, (hq i).2.trans (by norm_num)⟩
    cases r with
    | zero =>
      -- Base case r = 1: every a ∈ A and b ∈ B must satisfy a 0 = true and b 0 = true
      have hAsub : A ⊆ {fun _ => true} := by
        intro a ha
        obtain ⟨b, hb⟩ := hBne
        obtain ⟨i, hi, _⟩ := hcross a ha b hb
        rw [Finset.mem_singleton]; ext j
        have hj : j = 0 := Fin.eq_zero j
        have hi0 : i = 0 := Fin.eq_zero i
        rw [hj, ← hi0, hi]
      have hBsub : B ⊆ {fun _ => true} := by
        intro b hb
        obtain ⟨a, ha⟩ := hAne
        obtain ⟨i, _, hi⟩ := hcross a ha b hb
        rw [Finset.mem_singleton]; ext j
        have hj : j = 0 := Fin.eq_zero j
        have hi0 : i = 0 := Fin.eq_zero i
        rw [hj, ← hi0, hi]
      have hA : boolMeas q A ≤ q 0 := by
        calc boolMeas q A ≤ boolMeas q {fun _ => true} :=
              Finset.sum_le_sum_of_subset_of_nonneg hAsub (fun v _ _ => boolWeight_nonneg hq01 v)
          _ = q 0 := by unfold boolMeas boolWeight; simp
      have hB : boolMeas q B ≤ q 0 := by
        calc boolMeas q B ≤ boolMeas q {fun _ => true} :=
              Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun v _ _ => boolWeight_nonneg hq01 v)
          _ = q 0 := by unfold boolMeas boolWeight; simp
      have hprod : ∏ i : Fin 1, (1 - q i) = 1 - q 0 := by simp
      rw [hprod]
      linarith [(hq 0).2]
    | succ r' =>
      let q' : Fin (r' + 1) → ℝ := fun i => q i.castSucc
      have hq' : ∀ i, 0 ≤ q' i ∧ q' i ≤ 1 / 3 := fun i => hq i.castSucc
      have hq'01 : ∀ i, 0 ≤ q' i ∧ q' i ≤ 1 := fun i => ⟨(hq' i).1, (hq' i).2.trans (by norm_num)⟩
      let A0 : Finset (Fin (r' + 1) → Bool) := Finset.univ.filter (fun u => Fin.snoc u false ∈ A)
      let A1 : Finset (Fin (r' + 1) → Bool) := Finset.univ.filter (fun u => Fin.snoc u true ∈ A)
      let B0 : Finset (Fin (r' + 1) → Bool) := Finset.univ.filter (fun u => Fin.snoc u false ∈ B)
      let B1 : Finset (Fin (r' + 1) → Bool) := Finset.univ.filter (fun u => Fin.snoc u true ∈ B)
      have hAeq := boolMeas_succ_split q A
      have hBeq := boolMeas_succ_split q B
      dsimp only at hAeq hBeq
      set qr := q (Fin.last (r' + 1))
      have hqr0 : 0 ≤ qr := (hq (Fin.last (r' + 1))).1
      have hqr3 : qr ≤ 1 / 3 := (hq (Fin.last (r' + 1))).2
      set P' := ∏ i : Fin (r' + 1), (1 - q' i)
      have hP_eq : ∏ i : Fin (r' + 1 + 1), (1 - q i) = (1 - qr) * P' := by
        rw [Fin.prod_univ_castSucc, mul_comm]
      have hP'_nn : 0 ≤ P' := Finset.prod_nonneg (fun i _ => by linarith [(hq' i).2])
      have hP'_le : P' ≤ 1 := by
        have hind : ∀ s : Finset (Fin (r' + 1)), ∏ i ∈ s, (1 - q' i) ≤ 1 := fun s =>
          Finset.induction_on s (by simp) (fun a s ha ihs => by
            rw [Finset.prod_insert ha]
            exact mul_le_one₀ (by linarith [(hq' a).1])
              (Finset.prod_nonneg (fun i _ => by linarith [(hq' i).2])) ihs)
        exact hind Finset.univ
      -- Cross-intersection properties on Fin (r' + 1)
      have hc00 : ∀ u ∈ A0, ∀ v ∈ B0, ∃ i : Fin (r' + 1), u i = true ∧ v i = true := by
        intro u hu v hv
        rw [Finset.mem_filter] at hu hv
        obtain ⟨i, hi1, hi2⟩ := hcross _ hu.2 _ hv.2
        refine Fin.lastCases ?_ (fun j hj1 hj2 => ⟨j, by simpa using hj1, by simpa using hj2⟩) i hi1 hi2
        intro h1 _; simp at h1
      have hc01 : ∀ u ∈ A0, ∀ v ∈ B1, ∃ i : Fin (r' + 1), u i = true ∧ v i = true := by
        intro u hu v hv
        rw [Finset.mem_filter] at hu hv
        obtain ⟨i, hi1, hi2⟩ := hcross _ hu.2 _ hv.2
        refine Fin.lastCases ?_ (fun j hj1 hj2 => ⟨j, by simpa using hj1, by simpa using hj2⟩) i hi1 hi2
        intro h1 _; simp at h1
      have hc10 : ∀ u ∈ A1, ∀ v ∈ B0, ∃ i : Fin (r' + 1), u i = true ∧ v i = true := by
        intro u hu v hv
        rw [Finset.mem_filter] at hu hv
        obtain ⟨i, hi1, hi2⟩ := hcross _ hu.2 _ hv.2
        refine Fin.lastCases ?_ (fun j hj1 hj2 => ⟨j, by simpa using hj1, by simpa using hj2⟩) i hi1 hi2
        intro _ h2; simp at h2
      have hA_ne : A0.Nonempty ∨ A1.Nonempty := by
        obtain ⟨a, ha⟩ := hAne
        let u : Fin (r' + 1) → Bool := fun i => a i.castSucc
        have heq : Fin.snoc u (a (Fin.last (r' + 1))) = a := by
          ext i; refine Fin.lastCases ?_ ?_ i <;> simp [u]
        cases hb : a (Fin.last (r' + 1))
        · left; refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [← hb, heq]; exact ha
        · right; refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [← hb, heq]; exact ha
      have hB_ne : B0.Nonempty ∨ B1.Nonempty := by
        obtain ⟨b, hb⟩ := hBne
        let v : Fin (r' + 1) → Bool := fun i => b i.castSucc
        have heq : Fin.snoc v (b (Fin.last (r' + 1))) = b := by
          ext i; refine Fin.lastCases ?_ ?_ i <;> simp [v]
        cases hbl : b (Fin.last (r' + 1))
        · left; refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [← hbl, heq]; exact hb
        · right; refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [← hbl, heq]; exact hb
      have hn : 1 ≤ r' + 1 := Nat.succ_pos r'
      rw [hAeq, hBeq, hP_eq]
      by_cases hA0 : A0.Nonempty <;> by_cases hB0 : B0.Nonempty
      · -- Case 4: both A0 and B0 nonempty
        have h00 : boolMeas q' A0 + boolMeas q' B0 ≤ 1 - (1 / 2 : ℝ) * P' :=
          ih hn q' hq' A0 B0 hA0 hB0 hc00
        have h01 : boolMeas q' A0 + boolMeas q' B1 ≤ 1 - (1 / 2 : ℝ) * P' := by
          by_cases hB1 : B1.Nonempty
          · exact ih hn q' hq' A0 B1 hA0 hB1 hc01
          · rw [Finset.not_nonempty_iff_eq_empty.mp hB1]
            have h0not : (fun _ => false) ∉ A0 := by
              intro hmem; obtain ⟨v, hv⟩ := hB0; obtain ⟨i, hi, _⟩ := hc00 _ hmem v hv; simp at hi
            have hA0le : boolMeas q' A0 ≤ 1 - P' := boolMeas_of_zero_not_mem hq'01 h0not
            have hB1e : boolMeas q' ∅ = 0 := by simp [boolMeas]
            rw [hB1e, add_zero]
            linarith
        have h10 : boolMeas q' A1 + boolMeas q' B0 ≤ 1 - (1 / 2 : ℝ) * P' := by
          by_cases hA1 : A1.Nonempty
          · exact ih hn q' hq' A1 B0 hA1 hB0 hc10
          · rw [Finset.not_nonempty_iff_eq_empty.mp hA1]
            have h0not : (fun _ => false) ∉ B0 := by
              intro hmem; obtain ⟨u, hu⟩ := hA0; obtain ⟨i, _, hi⟩ := hc00 u hu _ hmem; simp at hi
            have hB0le : boolMeas q' B0 ≤ 1 - P' := boolMeas_of_zero_not_mem hq'01 h0not
            have hA1e : boolMeas q' ∅ = 0 := by simp [boolMeas]
            rw [hA1e, zero_add]
            linarith
        have hcomb :
            ((1 - qr) * boolMeas q' A0 + qr * boolMeas q' A1) +
            ((1 - qr) * boolMeas q' B0 + qr * boolMeas q' B1) =
            (1 - 2 * qr) * (boolMeas q' A0 + boolMeas q' B0) +
            qr * (boolMeas q' A0 + boolMeas q' B1) +
            qr * (boolMeas q' A1 + boolMeas q' B0) := by ring
        rw [hcomb]
        nlinarith
      · -- Case 3: A0 nonempty, B0 empty => B1 nonempty
        have hB0e : B0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB0
        have hB1 : B1.Nonempty := hB_ne.resolve_left hB0
        have h01 : boolMeas q' A0 + boolMeas q' B1 ≤ 1 - (1 / 2 : ℝ) * P' :=
          ih hn q' hq' A0 B1 hA0 hB1 hc01
        have h0not : (fun _ => false) ∉ A0 := by
          intro hmem; obtain ⟨v, hv⟩ := hB1; obtain ⟨i, hi, _⟩ := hc01 _ hmem v hv; simp at hi
        have hA0le := boolMeas_of_zero_not_mem hq'01 h0not
        have hA1le := boolMeas_le_one hq'01 A1
        have hB0m : boolMeas q' B0 = 0 := by rw [hB0e]; simp [boolMeas]
        rw [hB0m]
        nlinarith
      · -- Case 2: A0 empty, B0 nonempty => A1 nonempty
        have hA0e : A0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA0
        have hA1 : A1.Nonempty := hA_ne.resolve_left hA0
        have h10 : boolMeas q' A1 + boolMeas q' B0 ≤ 1 - (1 / 2 : ℝ) * P' :=
          ih hn q' hq' A1 B0 hA1 hB0 hc10
        have h0not : (fun _ => false) ∉ B0 := by
          intro hmem; obtain ⟨u, hu⟩ := hA1; obtain ⟨i, _, hi⟩ := hc10 u hu _ hmem; simp at hi
        have hB0le := boolMeas_of_zero_not_mem hq'01 h0not
        have hB1le := boolMeas_le_one hq'01 B1
        have hA0m : boolMeas q' A0 = 0 := by rw [hA0e]; simp [boolMeas]
        rw [hA0m]
        nlinarith
      · -- Case 1: both A0 and B0 empty
        have hA0e : A0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA0
        have hB0e : B0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB0
        have hA0m : boolMeas q' A0 = 0 := by rw [hA0e]; simp [boolMeas]
        have hB0m : boolMeas q' B0 = 0 := by rw [hB0e]; simp [boolMeas]
        rw [hA0m, hB0m]
        have hA1le := boolMeas_le_one hq'01 A1
        have hB1le := boolMeas_le_one hq'01 B1
        nlinarith

-- Exact fiber count of residue classes mod Q = ∏ ps i with given divisibility signature
lemma card_fiber_prod_primes :
    ∀ (r : ℕ) (ps : Fin r → ℕ),
      (∀ i, Nat.Prime (ps i)) → Function.Injective ps →
      ∀ (v : Fin r → Bool),
        (((Finset.range (∏ i : Fin r, ps i)).filter
          (fun x => ∀ i : Fin r, (decide (ps i ∣ x)) = v i)).card : ℝ) =
        ((∏ i : Fin r, ps i : ℕ) : ℝ) * boolWeight (fun i => 1 / (ps i : ℝ)) v := by
  intro r
  induction r with
  | zero =>
    intro ps _ _ v
    unfold boolWeight
    simp
  | succ r ih =>
    intro ps hpr hinj v
    let ps' : Fin r → ℕ := fun i => ps i.castSucc
    let Q' : ℕ := ∏ i : Fin r, ps' i
    let p : ℕ := ps (Fin.last r)
    have hp : Nat.Prime p := hpr (Fin.last r)
    have hcop : Nat.Coprime p Q' := by
      apply Nat.Coprime.prod_right
      intro i _
      have hne : p ≠ ps' i := fun h => by
        have := hinj h
        exact (Fin.castSucc_lt_last i).ne' this
      exact (Nat.coprime_primes hp (hpr i.castSucc)).mpr hne
    have hQeq : (∏ i : Fin (r + 1), ps i) = Q' * p := by
      rw [Fin.prod_univ_castSucc]
    have hQ'pos : 0 < Q' := Finset.prod_pos (fun i _ => (hpr i.castSucc).pos)
    have hppos : 0 < p := hp.pos
    haveI : NeZero Q' := ⟨hQ'pos.ne'⟩
    haveI : NeZero p := ⟨hppos.ne'⟩
    haveI : NeZero (Q' * p) := ⟨(Nat.mul_pos hQ'pos hppos).ne'⟩
    let v' : Fin r → Bool := fun i => v i.castSucc
    let S_full := (Finset.range (Q' * p)).filter (fun x => ∀ i : Fin (r + 1), decide (ps i ∣ x) = v i)
    let S' := (Finset.range Q').filter (fun x => ∀ i : Fin r, decide (ps' i ∣ x) = v' i)
    let Sp := (Finset.range p).filter (fun x => decide (p ∣ x) = v (Fin.last r))
    have hcard_eq : S_full.card = S'.card * Sp.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun x _ => (x % Q', x % p)) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_range] at hx
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
        refine ⟨⟨Nat.mod_lt x hQ'pos, fun i => ?_⟩, ⟨Nat.mod_lt x hppos, ?_⟩⟩
        · have hd : ps' i ∣ Q' := Finset.dvd_prod_of_mem ps' (Finset.mem_univ i)
          have hiff : ps' i ∣ x % Q' ↔ ps' i ∣ x := Nat.dvd_mod_iff hd
          simp only [decide_eq_decide.mpr hiff]
          exact hx.2 i.castSucc
        · have hiff : p ∣ x % p ↔ p ∣ x := Nat.dvd_mod_iff (dvd_refl p)
          simp only [decide_eq_decide.mpr hiff]
          exact hx.2 (Fin.last r)
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
        have h1 : x₁ % Q' = x₂ % Q' := congrArg Prod.fst heq
        have h2 : x₁ % p = x₂ % p := congrArg Prod.snd heq
        have hz1 : (x₁ : ZMod Q') = (x₂ : ZMod Q') := by
          rw [← ZMod.natCast_mod x₁ Q', ← ZMod.natCast_mod x₂ Q', h1]
        have hz2 : (x₁ : ZMod p) = (x₂ : ZMod p) := by
          rw [← ZMod.natCast_mod x₁ p, ← ZMod.natCast_mod x₂ p, h2]
        let e := ZMod.chineseRemainder hcop.symm
        have heq_z : (x₁ : ZMod (Q' * p)) = (x₂ : ZMod (Q' * p)) := by
          apply e.injective
          ext
          · simpa [e] using hz1
          · simpa [e] using hz2
        have hv := congrArg ZMod.val heq_z
        rw [ZMod.val_natCast_of_lt hx₁.1, ZMod.val_natCast_of_lt hx₂.1] at hv
        exact hv
      · intro ab hab
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hab
        let e := ZMod.chineseRemainder hcop.symm
        let z : ZMod (Q' * p) := e.symm ((ab.1 : ZMod Q'), (ab.2 : ZMod p))
        let x : ℕ := z.val
        have hx_lt : x < Q' * p := ZMod.val_lt z
        have hx1 : x % Q' = ab.1 := by
          have hcast : (x : ZMod Q') = (ab.1 : ZMod Q') := by
            have hz : (x : ZMod (Q' * p)) = z := ZMod.natCast_zmod_val z
            have hmap := congrArg (fun t => (e t).1) hz
            simpa [e, z] using hmap
          have hv := congrArg ZMod.val hcast
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hab.1.1] at hv
          exact hv
        have hx2 : x % p = ab.2 := by
          have hcast : (x : ZMod p) = (ab.2 : ZMod p) := by
            have hz : (x : ZMod (Q' * p)) = z := ZMod.natCast_zmod_val z
            have hmap := congrArg (fun t => (e t).2) hz
            simpa [e, z] using hmap
          have hv := congrArg ZMod.val hcast
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hab.2.1] at hv
          exact hv
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, fun i => ?_⟩, Prod.ext hx1 hx2⟩
        refine Fin.lastCases ?_ ?_ i
        · have hiff : p ∣ x ↔ p ∣ ab.2 := by
            rw [← hx2]; exact (Nat.dvd_mod_iff (dvd_refl p)).symm
          rw [decide_eq_decide.mpr hiff]; exact hab.2.2
        · intro j
          have hd : ps' j ∣ Q' := Finset.dvd_prod_of_mem ps' (Finset.mem_univ j)
          have hiff : ps' j ∣ x ↔ ps' j ∣ ab.1 := by
            rw [← hx1]; exact (Nat.dvd_mod_iff hd).symm
          rw [decide_eq_decide.mpr hiff]; exact hab.1.2 j
    have hSp : (Sp.card : ℝ) = (p : ℝ) * (if v (Fin.last r) then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)) := by
      have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hppos).ne'
      cases hb : v (Fin.last r)
      · have hfilt : Sp = (Finset.range p).erase 0 := by
          ext x
          simp only [Sp, Finset.mem_filter, Finset.mem_range, Finset.mem_erase, hb, decide_eq_false_iff_not]
          constructor
          · rintro ⟨hx, hnd⟩
            exact ⟨fun h0 => hnd (h0 ▸ dvd_zero p), hx⟩
          · rintro ⟨hne, hx⟩
            refine ⟨hx, fun hd => ?_⟩
            have := Nat.le_of_dvd (by omega) hd; omega
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_range.mpr hppos), Finset.card_range]
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        simp only [Bool.false_eq_true, ↓reduceIte]
        field_simp [hp0]
      · have hfilt : Sp = {0} := by
          ext x
          simp only [Sp, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hb, decide_eq_true_eq]
          constructor
          · rintro ⟨hx, hd⟩
            by_contra hne
            have := Nat.le_of_dvd (by omega) hd; omega
          · rintro rfl; exact ⟨hppos, dvd_zero p⟩
        rw [hfilt, Finset.card_singleton, Nat.cast_one]
        simp only [↓reduceIte]
        field_simp [hp0]
    have hIH := ih ps' (fun i => hpr i.castSucc) (fun i j h => Fin.castSucc_injective _ (hinj h)) v'
    have hfull_eq : ((Finset.range (∏ i : Fin (r + 1), ps i)).filter
        (fun x => ∀ i : Fin (r + 1), decide (ps i ∣ x) = v i)).card = S_full.card := by
      simp [S_full, hQeq]
    rw [hfull_eq, hcard_eq, Nat.cast_mul, hIH, hSp, hQeq, Nat.cast_mul]
    unfold boolWeight
    rw [Fin.prod_univ_castSucc]
    dsimp only [Q', ps', p, v']
    ring

-- ============================================================
-- SECTION 3: Elementary Prime Bounds (Primorial & Mertens Upper Bound)
-- ============================================================

lemma prod_primes_Ioc_dvd_central_binom (m : ℕ) :
    ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p ∣ Nat.choose (2 * m + 1) m := by
  apply Finset.prod_primes_dvd
  · intro p hp; exact (Finset.mem_filter.mp hp).2.prime
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpr := hp.2
    have h1 : p ∣ (2 * m + 1).factorial := hpr.dvd_factorial.mpr hp.1.2
    have h2 : ¬ p ∣ m.factorial := by
      rw [hpr.dvd_factorial]; omega
    have h3 : ¬ p ∣ (m + 1).factorial := by
      rw [hpr.dvd_factorial]; omega
    have hbin : Nat.choose (2 * m + 1) m * m.factorial * (m + 1).factorial = (2 * m + 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
      simpa [show 2 * m + 1 - m = m + 1 by omega] using this
    rw [← hbin] at h1
    rcases hpr.dvd_mul.mp h1 with h12 | h3'
    · rcases hpr.dvd_mul.mp h12 with hch | h2'
      · exact hch
      · exact absurd h2' h2
    · exact absurd h3' h3

lemma central_binom_le_four_pow (m : ℕ) :
    Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    simpa [show 2 * m + 1 - m = m + 1 by omega] using this.symm
  have hsum : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
      ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k := by
    have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
      intro x hx; simp at hx; rw [Finset.mem_range]; omega
    have hle := Finset.sum_le_sum_of_subset (f := fun k => Nat.choose (2 * m + 1) k) hsub
    rw [Finset.sum_pair (by omega : m ≠ m + 1)] at hle
    exact hle
  rw [Nat.sum_range_choose, ← hsym] at hsum
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]; ring
  omega

lemma primorial_le_four_pow :
    ∀ n : ℕ, ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ≤ 4 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn2 : n ≤ 2
    · interval_cases n
      · simp
      · decide
      · decide
    · by_cases hev : n % 2 = 0
      · -- Even n >= 4 is not prime, so primorial(n) = primorial(n - 1)
        have hnp : ¬ Nat.Prime n := by
          intro hp
          have h2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero hev
          rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
        have heq : (Finset.Icc 1 n).filter Nat.Prime = (Finset.Icc 1 (n - 1)).filter Nat.Prime := by
          ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hgt
            have hpn : p = n := by omega
            exact hnp (hpn ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1, by omega⟩, hp⟩
        rw [heq]
        calc ∏ p ∈ (Finset.Icc 1 (n - 1)).filter Nat.Prime, p
            ≤ 4 ^ (n - 1) := ih (n - 1) (by omega)
          _ ≤ 4 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      · -- Odd n = 2*m + 1 with m >= 1
        set m := n / 2
        have hn_eq : n = 2 * m + 1 := by omega
        have hsplit : (Finset.Icc 1 n).filter Nat.Prime =
            (Finset.Icc 1 (m + 1)).filter Nat.Prime ∪ (Finset.Ioc (m + 1) n).filter Nat.Prime := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩; by_cases hm : p ≤ m + 1 <;> [left; right] <;> exact ⟨⟨by omega, by omega⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
            ((Finset.Ioc (m + 1) n).filter Nat.Prime) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hsplit, Finset.prod_union hdisj]
        have h1 : ∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p ≤ 4 ^ (m + 1) := ih (m + 1) (by omega)
        have h2 : ∏ p ∈ (Finset.Ioc (m + 1) n).filter Nat.Prime, p ≤ 4 ^ m := by
          rw [hn_eq]
          have hdvd := prod_primes_Ioc_dvd_central_binom m
          have hpos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega)
          exact (Nat.le_of_dvd hpos hdvd).trans (central_binom_le_four_pow m)
        calc (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) *
              (∏ p ∈ (Finset.Ioc (m + 1) n).filter Nat.Prime, p)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul h1 h2
          _ = 4 ^ n := by rw [← pow_add, show m + 1 + m = n by omega]

lemma prime_pow_div_dvd_factorial (p n : ℕ) (hp : Nat.Prime p) :
    p ^ (n / p) ∣ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ]
    by_cases hd : p ∣ n + 1
    · have hdiv : (n + 1) / p = n / p + 1 := by
        obtain ⟨k, hk⟩ := hd
        have hk1 : 1 ≤ k := by
          by_contra h0; push_neg at h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hk; omega
        have h1 : (n + 1) / p = k := by rw [hk, Nat.mul_div_cancel_left _ hp.pos]
        have h2 : n = p * (k - 1) + (p - 1) := by
          have hp1 : 1 ≤ p := hp.one_le
          have hpk : p * (k - 1) + p = p * k := by
            calc p * (k - 1) + p = p * ((k - 1) + 1) := by ring
              _ = p * k := by rw [Nat.sub_add_cancel hk1]
          omega
        have h3 : n / p = k - 1 := by
          have hlt : p - 1 < p := Nat.sub_lt hp.pos (by omega)
          rw [h2, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt, add_zero]
        omega
      rw [hdiv, pow_succ']
      exact mul_dvd_mul hd ih
    · have hdiv : (n + 1) / p = n / p := by
        have hrem : (n + 1) % p ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
        have h1 := Nat.div_add_mod (n + 1) p
        have h2 := Nat.mod_lt (n + 1) hp.pos
        have h3 : n = p * ((n + 1) / p) + ((n + 1) % p - 1) := by omega
        have hlt : (n + 1) % p - 1 < p := by omega
        have h4 : n / p = (n + 1) / p := by
          calc n / p = (p * ((n + 1) / p) + ((n + 1) % p - 1)) / p := by rw [← h3]
            _ = (n + 1) / p + ((n + 1) % p - 1) / p := Nat.mul_add_div hp.pos _ _
            _ = (n + 1) / p := by rw [Nat.div_eq_of_lt hlt, add_zero]
        exact h4.symm
      rw [hdiv]
      exact dvd_mul_of_dvd_right ih (n + 1)

lemma sum_log_div_prime_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (n : ℝ) + Real.log 4 := by
  set P := (Finset.Icc 1 n).filter Nat.Prime
  have hdvd : ∏ p ∈ P, p ^ (n / p) ∣ n.factorial := by
    have hind : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∏ p ∈ S, p ^ (n / p) ∣ n.factorial := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hprS
        rw [Finset.prod_insert ha]
        have ha_pr : Nat.Prime a := hprS a (Finset.mem_insert_self a s)
        have hcop : Nat.Coprime (a ^ (n / a)) (∏ p ∈ s, p ^ (n / p)) := by
          apply Nat.Coprime.prod_right
          intro p hp
          have hp_pr : Nat.Prime p := hprS p (Finset.mem_insert_of_mem hp)
          have hne : a ≠ p := fun h => ha (h ▸ hp)
          exact ((Nat.coprime_primes ha_pr hp_pr).mpr hne).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd (prime_pow_div_dvd_factorial a n ha_pr)
          (ih (fun p hp => hprS p (Finset.mem_insert_of_mem hp)))
    exact hind P (fun p hp => (Finset.mem_filter.mp hp).2)
  have hle_fac : ∏ p ∈ P, p ^ (n / p) ≤ n ^ n :=
    (Nat.le_of_dvd (Nat.factorial_pos n) hdvd).trans (Nat.factorial_le_pow n)
  have hpos_prod : (0 : ℝ) < ((∏ p ∈ P, p ^ (n / p) : ℕ) : ℝ) := by
    have hnat : 0 < ∏ p ∈ P, p ^ (n / p) :=
      Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos (n / p))
    exact_mod_cast hnat
  have hlog1 : Real.log ((∏ p ∈ P, p ^ (n / p) : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    calc Real.log ((∏ p ∈ P, p ^ (n / p) : ℕ) : ℝ)
        ≤ Real.log ((n ^ n : ℕ) : ℝ) := Real.log_le_log hpos_prod (by exact_mod_cast hle_fac)
      _ = (n : ℝ) * Real.log (n : ℝ) := by rw [Nat.cast_pow, Real.log_pow]
  have hlog_lhs : Real.log ((∏ p ∈ P, p ^ (n / p) : ℕ) : ℝ) =
      ∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl (fun p _ => by rw [Nat.cast_pow, Real.log_pow])
    · intro p hp
      have hnat : 0 < p ^ (n / p) := pow_pos (Finset.mem_filter.mp hp).2.pos (n / p)
      exact_mod_cast hnat.ne'
  have hlog_prim : ∑ p ∈ P, Real.log (p : ℝ) ≤ (n : ℝ) * Real.log 4 := by
    have hprim := primorial_le_four_pow n
    have hpos_p : (0 : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ) := by
      have hnat : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
      exact_mod_cast hnat
    have h1 : Real.log ((∏ p ∈ P, p : ℕ) : ℝ) ≤ Real.log ((4 ^ n : ℕ) : ℝ) :=
      Real.log_le_log hpos_p (by exact_mod_cast hprim)
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.pos.ne'),
      Nat.cast_pow, Real.log_pow] at h1
    simpa using h1
  have hfloor : ∀ p ∈ P, (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
    intro p hp
    have hp0 : 0 < p := (Finset.mem_filter.mp hp).2.pos
    have h1 := Nat.div_add_mod n p
    have h2 := Nat.mod_lt n hp0
    have h3 : (n : ℝ) ≤ (p : ℝ) * ((n / p : ℕ) : ℝ) + (p : ℝ) := by exact_mod_cast (by omega : n ≤ p * (n / p) + p)
    rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr hp0)]
    linarith
  have hsum_ge : (n : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) - ∑ p ∈ P, Real.log (p : ℝ) ≤
      ∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
    have h := mul_le_mul_of_nonneg_right (hfloor p hp) hlog_nn
    linarith [show (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
      ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) by ring]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcomb : (n : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤
      (n : ℝ) * (Real.log (n : ℝ) + Real.log 4) := by linarith
  exact le_of_mul_le_mul_left hcomb hn_pos

lemma log_log_succ_sub_ge (k : ℕ) (hk : 3 ≤ k) :
    1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
  -- log(1 + x) >= x / (1 + x) for x >= 0, from log(1 - u) <= -u with u = x / (1 + x)
  have hlog_step : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
    rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
    have h2 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = -Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_div hk1_pos.ne' hk_pos.ne']; ring
    have h3 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hk1_pos.ne']; ring
    linarith
  have hlog2_step :
      (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) ≤
      Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
    rw [← Real.log_div hlogk1_pos.ne' hlogk_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) by positivity)
    have h2 : Real.log (Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ)) =
        -Real.log (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ)) := by
      rw [Real.log_div hlogk_pos.ne' hlogk1_pos.ne', Real.log_div hlogk1_pos.ne' hlogk_pos.ne']; ring
    have h3 : Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) - 1 =
        -((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ)) := by
      field_simp [hlogk1_pos.ne']; ring
    linarith
  have hdiv := div_le_div_of_nonneg_right hlog_step hlogk1_pos.le
  rw [div_div] at hdiv
  exact hdiv.trans hlog2_step

lemma sum_inv_odd_primes_le (z : ℕ) (hz : 3 ≤ z) :
    ∑ p ∈ (Finset.Icc 3 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (z : ℝ)) + 6 := by
  let A : ℕ → ℝ := fun k =>
    ∑ p ∈ (Finset.Icc 3 k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  have hA_le : ∀ k : ℕ, 1 ≤ k → A k ≤ Real.log (k : ℝ) + Real.log 4 := by
    intro k hk
    have hsub : (Finset.Icc 3 k).filter Nat.Prime ⊆ (Finset.Icc 1 k).filter Nat.Prime := by
      intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    calc A k ≤ ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
            div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg _))
      _ ≤ Real.log (k : ℝ) + Real.log 4 := sum_log_div_prime_le k hk
  have hA_step : ∀ k : ℕ, 3 ≤ k →
      A k - A (k - 1) = if Nat.Prime k then Real.log (k : ℝ) / (k : ℝ) else 0 := by
    intro k hk
    have hdisj : Disjoint ((Finset.Icc 3 (k - 1)).filter Nat.Prime)
        (if Nat.Prime k then {k} else ∅) := by
      split_ifs
      · rw [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_Icc]; omega
      · exact Finset.disjoint_empty_right _
    have hun : (Finset.Icc 3 k).filter Nat.Prime =
        (Finset.Icc 3 (k - 1)).filter Nat.Prime ∪ (if Nat.Prime k then {k} else ∅) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      split_ifs with hp
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, hpr⟩
          by_cases hpk : p = k
          · right; exact hpk
          · left; exact ⟨⟨h1, by omega⟩, hpr⟩
        · rintro (⟨⟨h1, h2⟩, hpr⟩ | hpk)
          · exact ⟨⟨h1, by omega⟩, hpr⟩
          · rw [hpk]; exact ⟨⟨hk, le_refl k⟩, hp⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨⟨h1, h2⟩, hpr⟩
          refine ⟨⟨h1, ?_⟩, hpr⟩
          by_contra hgt
          have hpk : p = k := by omega
          exact hp (hpk ▸ hpr)
        · rintro ⟨⟨h1, h2⟩, hpr⟩; exact ⟨⟨h1, by omega⟩, hpr⟩
    dsimp only [A]
    rw [hun, Finset.sum_union hdisj]
    split_ifs <;> simp
  -- Express sum of 1/p via A(k) - A(k-1)
  have hsum_eq : ∑ p ∈ (Finset.Icc 3 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Icc 3 z, (A k - A (k - 1)) / Real.log (k : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [hA_step k hk3]
    have hlog_ne : Real.log (k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
    split_ifs
    · field_simp [hlog_ne]
    · simp
  -- Summation by parts
  have hA2 : A 2 = 0 := by
    dsimp only [A]; have : Finset.Icc 3 2 = ∅ := by decide
    rw [this]; simp
  have hab : ∀ m : ℕ, 3 ≤ m →
      ∑ k ∈ Finset.Icc 3 m, (A k - A (k - 1)) / Real.log (k : ℝ) =
      A m / Real.log (m : ℝ) +
        ∑ k ∈ Finset.Ico 3 m, A k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm3 : m < 3
      · have hm2 : m = 2 := by omega
        subst hm2
        rw [show Finset.Icc 3 3 = {3} by decide, show Finset.Ico 3 3 = ∅ by decide]
        simp [hA2]
      · push_neg at hm3
        have hIcc : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIco : Finset.Ico 3 (m + 1) = insert m (Finset.Ico 3 m) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih hm3,
          hIco, Finset.sum_insert (by simp)]
        simp only [Nat.add_sub_cancel]
        ring
  rw [hsum_eq, hab z hz]
  -- Bound each term using A k <= log k + log 4
  have hlog3_gt1 : (1 : ℝ) < Real.log (3 : ℝ) := by
    have h1 : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h1
  have hlog4_le2 : Real.log (4 : ℝ) ≤ 2 := by
    have h1 : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 := Real.add_one_le_exp (1 : ℝ)
      have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h1
      _ = 2 := Real.log_exp 2
  have hlogz_gt1 : (1 : ℝ) < Real.log (z : ℝ) :=
    hlog3_gt1.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hz))
  have hterm1 : A z / Real.log (z : ℝ) ≤ 3 := by
    have h1 := hA_le z (by omega)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hdiff_nn : ∀ k ∈ Finset.Ico 3 z,
      0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
    have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast (by omega : k ≤ k + 1))
    linarith [one_div_le_one_div_of_le hlk hle]
  have hsum2 : ∑ k ∈ Finset.Ico 3 z, A k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.Ico 3 z, Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
      Real.log 4 * ∑ k ∈ Finset.Ico 3 z, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
    have h1 := mul_le_mul_of_nonneg_right (hA_le k (by omega)) (hdiff_nn k hk)
    linarith
  have htel_inv : ∑ k ∈ Finset.Ico 3 z, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
    have htel : ∀ m : ℕ, 3 ≤ m →
        ∑ k ∈ Finset.Ico 3 m, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        1 / Real.log (3 : ℝ) - 1 / Real.log (m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm3 : m < 3
        · have : m = 2 := by omega
          subst this; simp
        · push_neg at hm3
          have hIco : Finset.Ico 3 (m + 1) = insert m (Finset.Ico 3 m) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ih hm3]; ring
    rw [htel z hz]
    have h1 : 1 / Real.log (3 : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2 : 0 ≤ 1 / Real.log (z : ℝ) := by positivity
    linarith
  have hsum_main : ∑ k ∈ Finset.Ico 3 z,
      Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log (z : ℝ)) + 1 := by
    have hpt : ∀ k ∈ Finset.Ico 3 z,
        Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
        (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
      intro k hk
      have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
      have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hlk1_gt1 : 1 < Real.log ((k + 1 : ℕ) : ℝ) :=
        hlog3_gt1.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ k + 1)))
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrew : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) := by
        field_simp [hlk_pos.ne', (by linarith : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0)]
      have hlog_ub : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ) by positivity)
        have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
          push_cast; field_simp [hk_pos.ne']; ring
        linarith
      have hsplit : (1 / (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) =
          1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) +
          (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) := by
        have hne_l : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 := by linarith
        field_simp [hk_pos.ne', hk1_pos.ne', hne_l]; ring
      have hdiff_inv_nn : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        linarith [one_div_le_one_div_of_le hk_pos (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ k)]
      have hdiv_le : (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) ≤
          1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) :=
        div_le_self hdiff_inv_nn hlk1_gt1.le
      have h1 : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) ≤
          (1 / (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hlog_ub (by linarith)
      have hll := log_log_succ_sub_ge k hk3
      linarith
    have hsum_le := (Finset.sum_le_sum hpt).trans (by rw [Finset.sum_add_distrib])
    have htel1 : ∀ m : ℕ, 3 ≤ m →
        ∑ k ∈ Finset.Ico 3 m, (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
        Real.log (Real.log (m : ℝ)) - Real.log (Real.log (3 : ℝ)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm3 : m < 3
        · have hm2 : m = 2 := by omega
          subst hm2; simp
        · push_neg at hm3
          have hIco : Finset.Ico 3 (m + 1) = insert m (Finset.Ico 3 m) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ih hm3]; ring
    have htel2 : ∀ m : ℕ, 3 ≤ m →
        ∑ k ∈ Finset.Ico 3 m, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
        1 / (3 : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm3 : m < 3
        · have hm2 : m = 2 := by omega
          subst hm2; simp
        · push_neg at hm3
          have hIco : Finset.Ico 3 (m + 1) = insert m (Finset.Ico 3 m) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ih hm3]; ring
    rw [htel1 z hz, htel2 z hz] at hsum_le
    have hll3_nn : 0 ≤ Real.log (Real.log (3 : ℝ)) := Real.log_nonneg hlog3_gt1.le
    have hzinv_nn : 0 ≤ 1 / (z : ℝ) := by positivity
    linarith
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  nlinarith

lemma prod_one_sub_inv_odd_primes_ge {z : ℕ} (hz : 3 ≤ z) {P : Finset ℕ}
    (hP : P ⊆ (Finset.Icc 3 z).filter Nat.Prime) :
    Real.exp (-7) / Real.log (z : ℝ) ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  have hpt : ∀ p ∈ P, Real.exp (-(1 / (p : ℝ)) - 2 / ((p : ℝ) ^ 2)) ≤ 1 - 1 / (p : ℝ) := by
    intro p hp
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hP hp)).1).1
    have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hpos : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp_r
      linarith
    rw [← Real.log_le_log_iff (Real.exp_pos _) hpos, Real.log_exp]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 - 1 / (p : ℝ)) by positivity)
    have h2 : Real.log (1 / (1 - 1 / (p : ℝ))) = -Real.log (1 - 1 / (p : ℝ)) := by
      rw [one_div, Real.log_inv]
    have h3 : 1 / (1 - 1 / (p : ℝ)) - 1 ≤ 1 / (p : ℝ) + 2 / ((p : ℝ) ^ 2) := by
      have hpne : (p : ℝ) ≠ 0 := by linarith
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hrew : 1 / (1 - 1 / (p : ℝ)) - 1 = 1 / ((p : ℝ) - 1) := by
        field_simp [hpne, hpm1]; ring
      rw [hrew]
      have hdiff : (1 / (p : ℝ) + 2 / ((p : ℝ) ^ 2)) - 1 / ((p : ℝ) - 1) =
          ((p : ℝ) - 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
        field_simp [hpne, hpm1]; ring
      have hnn : 0 ≤ ((p : ℝ) - 2) / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
        apply div_nonneg <;> nlinarith
      linarith
    linarith
  have hprod_ge : Real.exp (-(∑ p ∈ P, (1 : ℝ) / (p : ℝ)) - 2 * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) ≤
      ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    have heq : Real.exp (-(∑ p ∈ P, (1 : ℝ) / (p : ℝ)) - 2 * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) =
        ∏ p ∈ P, Real.exp (-(1 / (p : ℝ)) - 2 / ((p : ℝ) ^ 2)) := by
      rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
      congr 2; refine Finset.sum_congr rfl (fun p _ => by ring)
    rw [heq]
    have hind : ∀ S : Finset ℕ, (∀ p ∈ S, Real.exp (-(1 / (p : ℝ)) - 2 / ((p : ℝ) ^ 2)) ≤ 1 - 1 / (p : ℝ)) →
        ∏ p ∈ S, Real.exp (-(1 / (p : ℝ)) - 2 / ((p : ℝ) ^ 2)) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hS
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hS a (Finset.mem_insert_self a s))
          (ih (fun p hp => hS p (Finset.mem_insert_of_mem hp)))
          (Finset.prod_nonneg (fun p _ => (Real.exp_pos _).le))
          ((Real.exp_pos _).le.trans (hS a (Finset.mem_insert_self a s)))
    exact hind P hpt
  have hS1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (z : ℝ)) + 6 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => by positivity)).trans (sum_inv_odd_primes_le z hz)
  have hS2 : 2 * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
    have hsub : P ⊆ Finset.Icc 3 z := fun p hp => (Finset.mem_filter.mp (hP hp)).1
    have hhalf : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 2 := by
      calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.Icc 3 z, (1 : ℝ) / ((k : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ ∑ k ∈ Finset.Icc 3 z, (1 / (((k - 1 : ℕ) : ℝ)) - 1 / (k : ℝ)) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            have hkm1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            rw [hcast]
            have hrew : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
              field_simp [hk0.ne', (by linarith [hcast] : (k : ℝ) - 1 ≠ 0)]; ring
            rw [hrew]
            exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        _ ≤ 1 / 2 := by
            have htel : ∀ m : ℕ, 3 ≤ m →
                ∑ k ∈ Finset.Icc 3 m, (1 / (((k - 1 : ℕ) : ℝ)) - 1 / (k : ℝ)) =
                1 / (2 : ℝ) - 1 / (m : ℝ) := by
              intro m hm
              induction m with
              | zero => omega
              | succ m ih =>
                by_cases hm3 : m < 3
                · have hm2 : m = 2 := by omega
                  subst hm2
                  rw [show Finset.Icc 3 3 = {3} by decide]; norm_num
                · push_neg at hm3
                  have hIcc : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hIcc, Finset.sum_insert (by simp), ih hm3]
                  simp only [Nat.add_sub_cancel]; ring
            rw [htel z hz]
            have : 0 ≤ 1 / (z : ℝ) := by positivity
            linarith
    linarith
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  calc Real.exp (-7) / Real.log (z : ℝ)
      = Real.exp (-Real.log (Real.log (z : ℝ)) - 7) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log (Real.log (z : ℝ))),
          Real.exp_log hlogz_pos, div_eq_mul_inv, mul_comm]
    _ ≤ Real.exp (-(∑ p ∈ P, (1 : ℝ) / (p : ℝ)) - 2 * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := hprod_ge

-- ============================================================
-- SECTION 4: AP Divisibility Counting & Brun's Pure Sieve
-- ============================================================

lemma card_range_mod_eq (m d r : ℕ) (hd : 0 < d) (hr : r < d) :
    m / d ≤ ((Finset.range m).filter (fun i => i % d = r)).card ∧
    ((Finset.range m).filter (fun i => i % d = r)).card ≤ m / d + 1 := by
  have h1 : (Finset.range (m / d)).image (fun k => k * d + r) ⊆
      (Finset.range m).filter (fun i => i % d = r) := by
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    have hmul : (m / d) * d ≤ m := Nat.div_mul_le_self m d
    have hlt : k * d + r < m := by nlinarith
    exact ⟨hlt, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]⟩
  have h2 : (Finset.range m).filter (fun i => i % d = r) ⊆
      (Finset.range (m / d + 1)).image (fun k => k * d + r) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_image]
    refine ⟨i / d, Finset.mem_range.mpr ?_, ?_⟩
    · have hle : i / d ≤ m / d := Nat.div_le_div_right hi.1.le
      exact Nat.lt_succ_of_le hle
    · have := Nat.div_add_mod i d; rw [hi.2, mul_comm] at this; exact this
  have hinj : Function.Injective (fun k => k * d + r) := by
    intro k₁ k₂ h; dsimp only at h
    have : k₁ * d = k₂ * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd this
  constructor
  · calc m / d = ((Finset.range (m / d)).image (fun k => k * d + r)).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      _ ≤ _ := Finset.card_le_card h1
  · calc _ ≤ ((Finset.range (m / d + 1)).image (fun k => k * d + r)).card := Finset.card_le_card h2
      _ = m / d + 1 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

lemma card_ap2_mod_eq (a m d r : ℕ) (hd : 0 < d) (hcop : Nat.Coprime 2 d) (hr : r < d) :
    m / d ≤ ((ap2 a m).filter (fun x => x % d = r)).card ∧
    ((ap2 a m).filter (fun x => x % d = r)).card ≤ m / d + 1 := by
  haveI : NeZero d := ⟨hd.ne'⟩
  let u2 : (ZMod d)ˣ := ZMod.unitOfCoprime 2 hcop
  let r₀ : ℕ := ((u2⁻¹ : (ZMod d)ˣ).val * ((r : ZMod d) - (a : ZMod d))).val
  have hr₀_lt : r₀ < d := ZMod.val_lt _
  have hiff : ∀ i : ℕ, (a + 2 * i) % d = r ↔ i % d = r₀ := by
    intro i
    constructor
    · intro h
      have hz : ((a + 2 * i : ℕ) : ZMod d) = (r : ZMod d) := by
        rw [← ZMod.natCast_mod, h]
      have h2i : (u2 : ZMod d) * (i : ZMod d) = (r : ZMod d) - (a : ZMod d) := by
        have : (a : ZMod d) + (2 : ZMod d) * (i : ZMod d) = (r : ZMod d) := by
          simpa [Nat.cast_add, Nat.cast_mul] using hz
        exact eq_sub_of_add_eq' this
      have hi : (i : ZMod d) = (u2⁻¹ : (ZMod d)ˣ).val * ((r : ZMod d) - (a : ZMod d)) := by
        rw [← h2i, ← mul_assoc]
        have : (u2⁻¹ : (ZMod d)ˣ).val * (u2 : ZMod d) = 1 := by exact_mod_cast Units.inv_mul u2
        rw [this, one_mul]
      have hv := congrArg ZMod.val hi
      rw [ZMod.val_natCast] at hv
      exact hv
    · intro h
      have hi : (i : ZMod d) = (u2⁻¹ : (ZMod d)ˣ).val * ((r : ZMod d) - (a : ZMod d)) := by
        rw [← ZMod.natCast_mod, h, ZMod.natCast_zmod_val]
      have h2i : (2 : ZMod d) * (i : ZMod d) = (r : ZMod d) - (a : ZMod d) := by
        change (u2 : ZMod d) * (i : ZMod d) = _
        rw [hi, ← mul_assoc]
        have : (u2 : ZMod d) * (u2⁻¹ : (ZMod d)ˣ).val = 1 := by exact_mod_cast Units.mul_inv u2
        rw [this, one_mul]
      have hz : ((a + 2 * i : ℕ) : ZMod d) = (r : ZMod d) := by
        push_cast; rw [h2i]; ring
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hr] at hv
      exact hv
  have hbij : ((ap2 a m).filter (fun x => x % d = r)).card =
      ((Finset.range m).filter (fun i => i % d = r₀)).card := by
    refine Finset.card_bij (fun x _ => (x - a) / 2) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, mem_ap2_iff] at hx
      obtain ⟨⟨i, hi, rfl⟩, hmod⟩ := hx
      rw [Finset.mem_filter, Finset.mem_range]
      have hsub : (a + 2 * i - a) / 2 = i := by omega
      rw [hsub]
      exact ⟨hi, (hiff i).mp hmod⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_filter, mem_ap2_iff] at hx₁ hx₂
      obtain ⟨⟨i₁, _, rfl⟩, _⟩ := hx₁
      obtain ⟨⟨i₂, _, rfl⟩, _⟩ := hx₂
      omega
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨a + 2 * i, Finset.mem_filter.mpr ⟨(mem_ap2_iff a m _).mpr ⟨i, hi.1, rfl⟩, (hiff i).mpr hi.2⟩, by omega⟩
  rw [hbij]
  exact card_range_mod_eq m d r₀ hd hr₀_lt

lemma card_ap2_dvd (a m d : ℕ) (hd : 0 < d) (hcop : Nat.Coprime 2 d) :
    m / d ≤ ((ap2 a m).filter (fun x => d ∣ x)).card ∧
    ((ap2 a m).filter (fun x => d ∣ x)).card ≤ m / d + 1 := by
  have heq : (ap2 a m).filter (fun x => d ∣ x) = (ap2 a m).filter (fun x => x % d = 0) := by
    ext x; simp [Nat.dvd_iff_mod_eq_zero]
  rw [heq]
  exact card_ap2_mod_eq a m d 0 hd hcop hd

lemma card_ap2_mod_and_dvd (a m Q r p : ℕ)
    (hQ : 0 < Q) (hp : 0 < p) (hcop2Q : Nat.Coprime 2 Q)
    (hcop2p : Nat.Coprime 2 p) (hcopQp : Nat.Coprime Q p) (hr : r < Q) :
    ((ap2 a m).filter (fun x => x % Q = r ∧ p ∣ x)).card ≤ m / (Q * p) + 1 := by
  haveI : NeZero Q := ⟨hQ.ne'⟩
  haveI : NeZero p := ⟨hp.ne'⟩
  haveI : NeZero (Q * p) := ⟨(Nat.mul_pos hQ hp).ne'⟩
  let e := ZMod.chineseRemainder hcopQp
  let r' : ℕ := (e.symm ((r : ZMod Q), (0 : ZMod p))).val
  have hr'_lt : r' < Q * p := ZMod.val_lt _
  have hsub : (ap2 a m).filter (fun x => x % Q = r ∧ p ∣ x) ⊆
      (ap2 a m).filter (fun x => x % (Q * p) = r') := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hzQ : (x : ZMod Q) = (r : ZMod Q) := by rw [← ZMod.natCast_mod, hx.2.1]
    have hzp : (x : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x p).mpr hx.2.2
    have hzx : (x : ZMod (Q * p)) = e.symm ((r : ZMod Q), (0 : ZMod p)) := by
      apply e.injective
      ext
      · simpa [e] using hzQ
      · simpa [e] using hzp
    have hv := congrArg ZMod.val hzx
    rw [ZMod.val_natCast] at hv
    exact hv
  have hcop2 : Nat.Coprime 2 (Q * p) := hcop2Q.mul_right hcop2p
  exact (Finset.card_le_card hsub).trans (card_ap2_mod_eq a m (Q * p) r' (Nat.mul_pos hQ hp) hcop2 hr'_lt).2

lemma card_prime_divisors_le_log (s : ℕ) (hs : 1 ≤ s) :
    (((Finset.Icc 1 s).filter (fun p => Nat.Prime p ∧ p ∣ s)).card : ℝ) ≤
      2 * Real.log (s : ℝ) + 1 := by
  set D := (Finset.Icc 1 s).filter (fun p => Nat.Prime p ∧ p ∣ s)
  have hdvd : ∏ p ∈ D, p ∣ s := by
    apply Finset.prod_primes_dvd
    · intro p hp; exact (Finset.mem_filter.mp hp).2.1.prime
    · intro p hp; exact (Finset.mem_filter.mp hp).2.2
  have h2pow : 2 ^ D.card ≤ s := by
    calc 2 ^ D.card = ∏ _p ∈ D, 2 := by simp
      _ ≤ ∏ p ∈ D, p := Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp hp).2.1.two_le)
      _ ≤ s := Nat.le_of_dvd (by omega) hdvd
  have hlog : (D.card : ℝ) * Real.log 2 ≤ Real.log (s : ℝ) := by
    have h2r : ((2 ^ D.card : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast h2pow
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ D.card : ℕ) : ℝ)) h2r
    rw [Nat.cast_pow, Real.log_pow] at h1
    simpa using h1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9; linarith
  nlinarith

-- Pascal alternating sum identity for Brun's pure sieve
lemma alternating_choose_sum_odd (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) =
      -(Nat.choose (n - 1) (2 * k - 1) : ℝ) := by
  have hgen : ∀ m : ℕ, 1 ≤ m →
      ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) =
      (-1 : ℝ) ^ (m - 1) * (Nat.choose (n - 1) (m - 1) : ℝ) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _
      cases m with
      | zero => simp
      | succ m =>
        rw [Finset.sum_range_succ, ih (by omega)]
        simp only [Nat.add_sub_cancel]
        have hpas : Nat.choose n (m + 1) = Nat.choose (n - 1) m + Nat.choose (n - 1) (m + 1) := by
          have := Nat.choose_succ_succ (n - 1) m
          rwa [show (n - 1).succ = n by omega] at this
        rw [hpas, Nat.cast_add, pow_succ]
        ring
  rw [hgen (2 * k) (by omega)]
  have hodd : (-1 : ℝ) ^ (2 * k - 1) = -1 := by
    have : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    rw [this, pow_succ, pow_mul]; norm_num
  rw [hodd]; ring

-- Subset-product sum bound: j! * ∑_{|F|=j} ∏ f ≤ (∑ f)^j
lemma factorial_mul_sum_powersetCard_le {α : Type*} [DecidableEq α]
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (P : Finset α) :
    ∀ j : ℕ, (j.factorial : ℝ) * ∑ F ∈ P.powersetCard j, ∏ a ∈ F, f a ≤ (∑ a ∈ P, f a) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : ((j + 1 : ℕ) : ℝ) * ∑ F ∈ P.powersetCard (j + 1), ∏ a ∈ F, f a ≤
        (∑ a ∈ P, f a) * ∑ G ∈ P.powersetCard j, ∏ b ∈ G, f b := by
      have h1 : ((j + 1 : ℕ) : ℝ) * ∑ F ∈ P.powersetCard (j + 1), ∏ a ∈ F, f a =
          ∑ F ∈ P.powersetCard (j + 1), ∑ a ∈ F, ∏ b ∈ F, f b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun F hF => ?_)
        rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hF).2]
      have h2 : ∑ F ∈ P.powersetCard (j + 1), ∑ a ∈ F, ∏ b ∈ F, f b =
          ∑ F ∈ P.powersetCard (j + 1), ∑ a ∈ F, f a * ∏ b ∈ F.erase a, f b := by
        refine Finset.sum_congr rfl (fun F _ => Finset.sum_congr rfl (fun a ha => ?_))
        rw [Finset.mul_prod_erase F f ha]
      have h3 : (∑ a ∈ P, f a) * ∑ G ∈ P.powersetCard j, ∏ b ∈ G, f b =
          ∑ p ∈ P ×ˢ P.powersetCard j, f p.1 * ∏ b ∈ p.2, f b := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => by rw [Finset.mul_sum])
      rw [h1, h2, h3]
      -- Rewrite LHS as sum over image, inject into P ×ˢ P.powersetCard j
      have h4 : ∑ F ∈ P.powersetCard (j + 1), ∑ a ∈ F, f a * ∏ b ∈ F.erase a, f b =
          ∑ p ∈ (P.powersetCard (j + 1)).biUnion (fun F => F.image (fun a => (a, F.erase a))),
            f p.1 * ∏ b ∈ p.2, f b := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl (fun F _ => ?_)
          rw [Finset.sum_image]
          intro a₁ _ a₂ _ h; exact congrArg Prod.fst h
        · intro F₁ hF₁ F₂ hF₂ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_image] at hp1 hp2
          obtain ⟨a₁, ha₁, rfl⟩ := hp1
          obtain ⟨a₂, ha₂, heq⟩ := hp2
          have ha : a₂ = a₁ := congrArg Prod.fst heq
          have hE : F₂.erase a₂ = F₁.erase a₁ := congrArg Prod.snd heq
          apply hne
          rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, hE, ha]
      rw [h4]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [Finset.mem_biUnion] at hp
        obtain ⟨F, hF, hpF⟩ := hp
        rw [Finset.mem_image] at hpF
        obtain ⟨a, ha, rfl⟩ := hpF
        rw [Finset.mem_powersetCard] at hF
        rw [Finset.mem_product, Finset.mem_powersetCard]
        exact ⟨hF.1 ha, (Finset.erase_subset a F).trans hF.1,
          by rw [Finset.card_erase_of_mem ha, hF.2]; omega⟩
      · intro p _ _
        exact mul_nonneg (hf p.1) (Finset.prod_nonneg (fun b _ => hf b))
    have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, pow_succ']
    calc ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) * ∑ F ∈ P.powersetCard (j + 1), ∏ a ∈ F, f a
        = (j.factorial : ℝ) * (((j + 1 : ℕ) : ℝ) * ∑ F ∈ P.powersetCard (j + 1), ∏ a ∈ F, f a) := by ring
      _ ≤ (j.factorial : ℝ) * ((∑ a ∈ P, f a) * ∑ G ∈ P.powersetCard j, ∏ b ∈ G, f b) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ a ∈ P, f a) * ((j.factorial : ℝ) * ∑ G ∈ P.powersetCard j, ∏ b ∈ G, f b) := by ring
      _ ≤ (∑ a ∈ P, f a) * (∑ a ∈ P, f a) ^ j :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg (fun a _ => hf a))

lemma pow_div_factorial_le_exp_pow (x : ℝ) (hx : 0 ≤ x) (j : ℕ) (hj : 1 ≤ j) :
    x ^ j / (j.factorial : ℝ) ≤ (Real.exp 1 * x / (j : ℝ)) ^ j := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hterm : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (j : ℝ) := by
    have h1 := Real.sum_le_exp_of_nonneg hjpos.le (j + 1)
    have h2 : (j : ℝ) ^ j / (j.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (j + 1), (j : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (j : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self j))
    exact h2.trans h1
  have hexp_j : Real.exp (j : ℝ) = (Real.exp 1) ^ j := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_j] at hterm
  have hmul : x ^ j / (j.factorial : ℝ) = ((j : ℝ) ^ j / (j.factorial : ℝ)) * (x / (j : ℝ)) ^ j := by
    rw [div_pow]; field_simp [hjpos.ne', hfac_pos.ne']
  rw [hmul, mul_div_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right hterm (by positivity)

-- Brun's pure sieve lower bound on a step-2 AP
lemma brun_pure_sieve_ap2 (a m k : ℕ) (hk : 1 ≤ k) (P₁ : Finset ℕ)
    (hP₁ : ∀ p ∈ P₁, Nat.Prime p ∧ 3 ≤ p)
    (h2k : 2 * Real.exp 1 * (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) ≤ (2 * k : ℝ)) :
    (m : ℝ) * (∏ p ∈ P₁, (1 - 1 / (p : ℝ)) - 2 * (1 / 2 : ℝ) ^ (2 * k)) -
      ((P₁.card + 1 : ℝ) ^ (2 * k)) ≤
    (((ap2 a m).filter (fun x => ∀ p ∈ P₁, ¬ p ∣ x)).card : ℝ) := by
  let S_trunc := P₁.powerset.filter (fun F => F.card < 2 * k)
  -- Pointwise lower bound: 1_{coprime} >= ∑_{F ⊆ P₁, |F| < 2k} (-1)^|F| 1_{∏F | x}
  have hpt : ∀ x ∈ ap2 a m,
      (∑ F ∈ S_trunc, if (∏ p ∈ F, p) ∣ x then (-1 : ℝ) ^ F.card else 0) ≤
      if (∀ p ∈ P₁, ¬ p ∣ x) then (1 : ℝ) else 0 := by
    intro x _
    let Dx := P₁.filter (fun p => p ∣ x)
    have hdvd_iff : ∀ F ∈ P₁.powerset, (∏ p ∈ F, p) ∣ x ↔ F ⊆ Dx := by
      intro F hF
      have hFP : F ⊆ P₁ := Finset.mem_powerset.mp hF
      constructor
      · intro hd p hp
        exact Finset.mem_filter.mpr ⟨hFP hp, (Finset.dvd_prod_of_mem _ hp).trans hd⟩
      · intro hsub
        apply Finset.prod_primes_dvd
        · intro p hp; exact (hP₁ p (hFP hp)).1.prime
        · intro p hp; exact (Finset.mem_filter.mp (hsub hp)).2
    have hrew : ∑ F ∈ S_trunc, (if (∏ p ∈ F, p) ∣ x then (-1 : ℝ) ^ F.card else 0) =
        ∑ F ∈ Dx.powerset.filter (fun F => F.card < 2 * k), (-1 : ℝ) ^ F.card := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext F
      simp only [S_trunc, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hFP, hlt⟩, hd⟩
        exact ⟨(hdvd_iff F (Finset.mem_powerset.mpr hFP)).mp hd, hlt⟩
      · rintro ⟨hFD, hlt⟩
        have hFP : F ⊆ P₁ := hFD.trans (Finset.filter_subset _ _)
        exact ⟨⟨hFP, hlt⟩, (hdvd_iff F (Finset.mem_powerset.mpr hFP)).mpr hFD⟩
    rw [hrew]
    by_cases hDx : Dx = ∅
    · have hnone : ∀ p ∈ P₁, ¬ p ∣ x := by
        intro p hp hd; have : p ∈ Dx := Finset.mem_filter.mpr ⟨hp, hd⟩
        rw [hDx] at this; exact Finset.notMem_empty p this
      rw [if_pos hnone, hDx]
      have hfilt : (∅ : Finset ℕ).powerset.filter (fun F => F.card < 2 * k) = {∅} := by
        ext F; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl; exact ⟨rfl, by simp; omega⟩
      rw [hfilt]; simp
    · have hnot : ¬ (∀ p ∈ P₁, ¬ p ∣ x) := by
        intro hall
        apply hDx; ext p; simp only [Dx, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hp => hall p hp
      rw [if_neg hnot]
      have hcard_pos : 1 ≤ Dx.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hDx)
      -- Group by cardinality j < 2k
      have hgrp : ∑ F ∈ Dx.powerset.filter (fun F => F.card < 2 * k), (-1 : ℝ) ^ F.card =
          ∑ j ∈ Finset.range (2 * k), (-1 : ℝ) ^ j * (Nat.choose Dx.card j : ℝ) := by
        have hbiu : Dx.powerset.filter (fun F => F.card < 2 * k) =
            (Finset.range (2 * k)).biUnion (fun j => Dx.powersetCard j) := by
          ext F; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
            Finset.mem_range, Finset.mem_powersetCard]
          exact ⟨fun ⟨h1, h2⟩ => ⟨F.card, h2, h1, rfl⟩, fun ⟨_, hj, h1, h2⟩ => ⟨h1, h2 ▸ hj⟩⟩
        rw [hbiu, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl (fun j _ => ?_)
          calc ∑ F ∈ Dx.powersetCard j, (-1 : ℝ) ^ F.card
              = ∑ _F ∈ Dx.powersetCard j, (-1 : ℝ) ^ j :=
                Finset.sum_congr rfl (fun F hF => by rw [(Finset.mem_powersetCard.mp hF).2])
            _ = (Dx.powersetCard j).card • (-1 : ℝ) ^ j := Finset.sum_const _
            _ = (-1 : ℝ) ^ j * (Nat.choose Dx.card j : ℝ) := by
                rw [Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
        · intro i _ j _ hij
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro F hFi hFj
          exact hij ((Finset.mem_powersetCard.mp hFi).2.symm.trans (Finset.mem_powersetCard.mp hFj).2)
      rw [hgrp, alternating_choose_sum_odd Dx.card k hcard_pos hk]
      have : (0 : ℝ) ≤ (Nat.choose (Dx.card - 1) (2 * k - 1) : ℝ) := Nat.cast_nonneg _
      linarith
  -- Sum over x ∈ ap2 a m
  have hsum_x := Finset.sum_le_sum hpt
  have hrhs_eq : ∑ x ∈ ap2 a m, (if (∀ p ∈ P₁, ¬ p ∣ x) then (1 : ℝ) else 0) =
      (((ap2 a m).filter (fun x => ∀ p ∈ P₁, ¬ p ∣ x)).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hrhs_eq, Finset.sum_comm] at hsum_x
  -- Evaluate inner sum for each F ∈ S_trunc using card_ap2_dvd
  have hinner : ∀ F ∈ S_trunc,
      (m : ℝ) * ((-1 : ℝ) ^ F.card / ((∏ p ∈ F, p : ℕ) : ℝ)) - 1 ≤
      ∑ x ∈ ap2 a m, (if (∏ p ∈ F, p) ∣ x then (-1 : ℝ) ^ F.card else 0) := by
    intro F hF
    have hFP : F ⊆ P₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    set d := ∏ p ∈ F, p
    have hd_pos : 0 < d := Finset.prod_pos (fun p hp => (hP₁ p (hFP hp)).1.pos)
    have hcop2 : Nat.Coprime 2 d := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hpr := (hP₁ p (hFP hp)).1
      have hp3 := (hP₁ p (hFP hp)).2
      exact (Nat.coprime_primes Nat.prime_two hpr).mpr (by omega)
    have hcnt := card_ap2_dvd a m d hd_pos hcop2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hdiv_lo : (m : ℝ) / (d : ℝ) - 1 ≤ ((m / d : ℕ) : ℝ) := by
      have h1 := Nat.div_add_mod m d
      have h2 := Nat.mod_lt m hd_pos
      have h3 : (m : ℝ) ≤ (d : ℝ) * ((m / d : ℕ) : ℝ) + (d : ℝ) := by
        exact_mod_cast (by omega : m ≤ d * (m / d) + d)
      rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr hd_pos)]; linarith
    have hdiv_hi : ((m / d + 1 : ℕ) : ℝ) ≤ (m : ℝ) / (d : ℝ) + 1 := by
      have h1 : ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hd_pos)]
        exact_mod_cast Nat.div_mul_le_self m d
      push_cast; linarith
    have hcnt_lo : (m : ℝ) / (d : ℝ) - 1 ≤ (((ap2 a m).filter (fun x => d ∣ x)).card : ℝ) :=
      hdiv_lo.trans (by exact_mod_cast hcnt.1)
    have hcnt_hi : (((ap2 a m).filter (fun x => d ∣ x)).card : ℝ) ≤ (m : ℝ) / (d : ℝ) + 1 :=
      (by exact_mod_cast hcnt.2 : (((ap2 a m).filter (fun x => d ∣ x)).card : ℝ) ≤ ((m / d + 1 : ℕ) : ℝ)).trans hdiv_hi
    rcases Nat.even_or_odd F.card with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hsign : (-1 : ℝ) ^ F.card = 1 := by rw [ht, show t + t = 2 * t by ring, pow_mul]; norm_num
      rw [hsign]; linarith [show (m : ℝ) * (1 / (d : ℝ)) = (m : ℝ) / (d : ℝ) by ring]
    · have hsign : (-1 : ℝ) ^ F.card = -1 := by rw [ht, pow_succ, pow_mul]; norm_num
      rw [hsign]; linarith [show (m : ℝ) * (-1 / (d : ℝ)) = -((m : ℝ) / (d : ℝ)) by ring]
  have hsum_F := (Finset.sum_le_sum hinner).trans hsum_x
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_F
  -- Bound S_trunc.card <= (P₁.card + 1)^(2k)
  have hcard_trunc : (S_trunc.card : ℝ) ≤ ((P₁.card + 1 : ℝ) ^ (2 * k)) := by
    have hbiu : S_trunc = (Finset.range (2 * k)).biUnion (fun j => P₁.powersetCard j) := by
      ext F; simp only [S_trunc, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun ⟨h1, h2⟩ => ⟨F.card, h2, h1, rfl⟩, fun ⟨_, hj, h1, h2⟩ => ⟨h1, h2 ▸ hj⟩⟩
    have hnat : S_trunc.card ≤ (P₁.card + 1) ^ (2 * k) := by
      calc S_trunc.card ≤ ∑ j ∈ Finset.range (2 * k), (P₁.powersetCard j).card := by
            rw [hbiu]; exact Finset.card_biUnion_le
        _ = ∑ j ∈ Finset.range (2 * k), Nat.choose P₁.card j := by
            refine Finset.sum_congr rfl (fun j _ => Finset.card_powersetCard j P₁)
        _ ≤ ∑ j ∈ Finset.range (2 * k), P₁.card ^ j := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            calc Nat.choose P₁.card j ≤ Nat.descFactorial P₁.card j := Nat.choose_le_descFactorial _ _
              _ ≤ P₁.card ^ j := Nat.descFactorial_le_pow _ _
        _ ≤ ∑ j ∈ Finset.range (2 * k), Nat.choose (2 * k) j * P₁.card ^ j := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hjlt : j < 2 * k := Finset.mem_range.mp hj
            have hch : 1 ≤ Nat.choose (2 * k) j := Nat.choose_pos hjlt.le
            exact Nat.le_mul_of_pos_left _ hch
        _ ≤ ∑ j ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) j * P₁.card ^ j :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ _))
        _ = (P₁.card + 1) ^ (2 * k) := by
            rw [add_pow]; refine Finset.sum_congr rfl (fun j _ => by simp [mul_comm])
    exact_mod_cast hnat
  -- Split full product into S_trunc + tail (|F| >= 2k)
  have hprod_expand : ∏ p ∈ P₁, (1 - 1 / (p : ℝ)) =
      ∑ F ∈ P₁.powerset, (-1 : ℝ) ^ F.card / ((∏ p ∈ F, p : ℕ) : ℝ) := by
    have h1 : ∏ p ∈ P₁, (1 + (-((1 : ℝ) / (p : ℝ)))) =
        ∑ F ∈ P₁.powerset, ∏ p ∈ F, (-((1 : ℝ) / (p : ℝ))) := Finset.prod_one_add _
    have h2 : ∏ p ∈ P₁, (1 - 1 / (p : ℝ)) = ∏ p ∈ P₁, (1 + (-((1 : ℝ) / (p : ℝ)))) := by
      refine Finset.prod_congr rfl (fun p _ => by ring)
    rw [h2, h1]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    rw [show (fun p : ℕ => -((1 : ℝ) / (p : ℝ))) = (fun p : ℕ => (-1 : ℝ) * (1 / (p : ℝ))) by ext p; ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_div_distrib, Finset.prod_const_one,
      Nat.cast_prod, mul_one_div]
  let S_tail := P₁.powerset.filter (fun F => ¬ F.card < 2 * k)
  have hsplit : ∑ F ∈ P₁.powerset, (-1 : ℝ) ^ F.card / ((∏ p ∈ F, p : ℕ) : ℝ) =
      (∑ F ∈ S_trunc, (-1 : ℝ) ^ F.card / ((∏ p ∈ F, p : ℕ) : ℝ)) +
      (∑ F ∈ S_tail, (-1 : ℝ) ^ F.card / ((∏ p ∈ F, p : ℕ) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Bound tail <= 2 * (1/2)^(2k)
  have htail : ∑ F ∈ S_tail, (-1 : ℝ) ^ F.card / ((∏ p ∈ F, p : ℕ) : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (2 * k) := by
    calc ∑ F ∈ S_tail, (-1 : ℝ) ^ F.card / ((∏ p ∈ F, p : ℕ) : ℝ)
        ≤ ∑ F ∈ S_tail, 1 / ((∏ p ∈ F, p : ℕ) : ℝ) := by
          refine Finset.sum_le_sum (fun F _ => ?_)
          have h1 : (-1 : ℝ) ^ F.card ≤ 1 := by
            rcases Nat.even_or_odd F.card with ⟨t, ht⟩ | ⟨t, ht⟩
            · rw [ht, show t + t = 2 * t by ring, pow_mul]; norm_num
            · rw [ht, pow_succ, pow_mul]; norm_num
          exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = ∑ j ∈ Finset.Ico (2 * k) (P₁.card + 1),
            ∑ F ∈ P₁.powersetCard j, ∏ p ∈ F, (1 : ℝ) / (p : ℝ) := by
          have hbiu : S_tail = (Finset.Ico (2 * k) (P₁.card + 1)).biUnion (fun j => P₁.powersetCard j) := by
            ext F; simp only [S_tail, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
              Finset.mem_Ico, Finset.mem_powersetCard]
            constructor
            · rintro ⟨hFP, hge⟩
              exact ⟨F.card, ⟨by omega, Nat.lt_succ_of_le (Finset.card_le_card hFP)⟩, hFP, rfl⟩
            · rintro ⟨j, ⟨hj, _⟩, hFP, rfl⟩; exact ⟨hFP, by omega⟩
          rw [hbiu, Finset.sum_biUnion]
          · refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun F _ => ?_))
            rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
          · intro i _ j _ hij
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro F hFi hFj
            exact hij ((Finset.mem_powersetCard.mp hFi).2.symm.trans (Finset.mem_powersetCard.mp hFj).2)
      _ ≤ ∑ j ∈ Finset.Ico (2 * k) (P₁.card + 1), (1 / 2 : ℝ) ^ j := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hj_ge : 2 * k ≤ j := (Finset.mem_Ico.mp hj).1
          have hj_pos : 1 ≤ j := by omega
          have hfac := factorial_mul_sum_powersetCard_le (fun p : ℕ => (1 : ℝ) / (p : ℝ))
            (fun _ => by positivity) P₁ j
          have hdiv := (le_div_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos j))).mpr hfac
          have hexp := pow_div_factorial_le_exp_pow (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ))
            (Finset.sum_nonneg (fun _ _ => by positivity)) j hj_pos
          have hhalf : Real.exp 1 * (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) / (j : ℝ) ≤ 1 / 2 := by
            rw [div_le_iff₀ (Nat.cast_pos.mpr hj_pos)]
            have hjr : (2 * k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge
            linarith
          exact hdiv.trans (hexp.trans (pow_le_pow_left₀ (by positivity) hhalf j))
      _ ≤ 2 * (1 / 2 : ℝ) ^ (2 * k) := by
          have hgeom : ∀ M : ℕ, ∑ j ∈ Finset.Ico (2 * k) (2 * k + M), (1 / 2 : ℝ) ^ j ≤
              2 * (1 / 2 : ℝ) ^ (2 * k) := by
            intro M
            have hsum_eq : ∑ j ∈ Finset.Ico (2 * k) (2 * k + M), (1 / 2 : ℝ) ^ j =
                (1 / 2 : ℝ) ^ (2 * k) * ∑ t ∈ Finset.range M, (1 / 2 : ℝ) ^ t := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun j _ => j - 2 * k) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
              · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
              · intro t ht; rw [Finset.mem_range] at ht
                exact ⟨2 * k + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro j hj; rw [Finset.mem_Ico] at hj
                rw [← pow_add, Nat.add_sub_cancel' hj.1]
            rw [hsum_eq, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have h1 : ((1 / 2 : ℝ) ^ M - 1) / ((1 / 2 : ℝ) - 1) ≤ 2 := by
              have : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
              linarith [show ((1 / 2 : ℝ) ^ M - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M by ring]
            nlinarith [show 0 ≤ (1 / 2 : ℝ) ^ (2 * k) by positivity]
          by_cases hlt : P₁.card + 1 ≤ 2 * k
          · have : Finset.Ico (2 * k) (P₁.card + 1) = ∅ := Finset.Ico_eq_empty (by omega)
            rw [this, Finset.sum_empty]; positivity
          · have heq : P₁.card + 1 = 2 * k + (P₁.card + 1 - 2 * k) := by omega
            rw [heq]; exact hgeom (P₁.card + 1 - 2 * k)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmain_ge : ∏ p ∈ P₁, (1 - 1 / (p : ℝ)) - 2 * (1 / 2 : ℝ) ^ (2 * k) ≤
      ∑ F ∈ S_trunc, (-1 : ℝ) ^ F.card / ((∏ p ∈ F, p : ℕ) : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hmain_ge hm_nn
  linarith

-- ============================================================
-- SECTION 5: 2-Coprime Pair Theorem (Case 1 + Case 2)
-- ============================================================


end BohmanPengCoprimeAux
