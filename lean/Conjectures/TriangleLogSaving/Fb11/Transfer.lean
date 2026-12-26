import Conjectures.TriangleLogSaving.Fb11.Basic

noncomputable section
namespace FB11
open Filter Finset
open scoped Classical

-- Use the harmonic series and the totient divisor sum to choose one fixed modulus.
private lemma tr_harmonic (k : ℕ) :
    let m := k.factorial * k.factorial
    (m.totient : ℝ) * (∑ i ∈ range k, (1 : ℝ) / (i+1)) ≤ m := by
  let m := k.factorial * k.factorial
  have hm : 0 < m := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k)
  have dmul : ∀ i ∈ range k, i+1 ∣ k.factorial := by
    intro i hi
    exact Nat.dvd_factorial (Nat.succ_pos i) (mem_range.mp hi)
  have dm : ∀ i ∈ range k, i+1 ∣ m :=
    fun i hi => (dmul i hi).trans (Nat.dvd_mul_right _ _)
  let s := (range k).image (fun i => i+1)
  have hs : s ⊆ m.divisors := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨dm i hi, hm.ne'⟩
  change (m.totient : ℝ) * _ ≤ m
  calc
    _ = ∑ d ∈ s, ((m/d).totient : ℝ) := by
      have hinj : Function.Injective (fun i : ℕ => i+1) := Nat.succ_injective
      unfold s
      rw [mul_sum, sum_image hinj.injOn]
      apply sum_congr rfl
      intro i hi
      have hdd : i+1 ∣ m / (i+1) :=
        (Nat.dvd_div_iff_mul_dvd (dm i hi)).mpr (mul_dvd_mul (dmul i hi) (dmul i hi))
      have ht := Nat.totient_mul_of_dvd hdd
      rw [Nat.mul_div_cancel' (dm i hi)] at ht
      rw [ht, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    _ ≤ ∑ d ∈ m.divisors, ((m/d).totient : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)
    _ = (m:ℝ) := by
      rw [← Nat.cast_sum, Nat.sum_div_divisors, Nat.sum_totient]

private lemma tr_modulus (δ : ℝ) (hd : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ 3 * (m.totient : ℝ) ≤ δ * m := by
  obtain ⟨k,hk⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop (3/δ))).exists
  let m := k.factorial * k.factorial
  let s := ∑ i ∈ range k, (1 : ℝ) / (i+1)
  have h3 : 3 ≤ s * δ := (div_le_iff₀ hd).mp hk
  refine ⟨m, Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k), ?_⟩
  calc
    3 * (m.totient:ℝ) ≤ s * δ * m.totient :=
      mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
    _ = δ * ((m.totient:ℝ) * s) := by ring
    _ ≤ δ * m := mul_le_mul_of_nonneg_left (tr_harmonic k) hd.le

private lemma tr_quotients {m : ℕ} (hm : 0 < m) (a b h : ℕ) (hab : a ≤ b)
    (hba : b < a+h) : b/m ∈ Icc (a/m) (a/m + h/m + 1) := by
  refine mem_Icc.mpr ⟨Nat.div_le_div_right hab,?_⟩
  have h1 : a < (a/m+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
  have h2 : h < (h/m+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
  have h3 : b < (a/m + h/m + 1 + 1)*m := by
    rw [show a/m + h/m + 1 + 1 = (a/m+1) + (h/m+1) by omega, Nat.add_mul]
    exact hba.trans (Nat.add_lt_add h1 h2)
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr h3)

-- Large primes map injectively to their quotient and a unit residue.
private lemma tr_count {m Y l x : ℕ} (hm : 0 < m) (hY : 2*m < Y) (hx : x ≤ Y/2)
    (s : Finset ℕ) (hs : ∀ n ∈ s, Y ≤ n ∧ n < Y+l ∧ Nat.Prime (n-x)) :
    s.card ≤ (l/m+2) * m.totient := by
  let I := Icc ((Y-x)/m) ((Y-x)/m + l/m + 1)
  let U := (range m).filter (fun v => m.Coprime v)
  let f : ℕ → ℕ × ℕ := fun n => ((n-x)/m,(n-x) % m)
  have hf : Set.MapsTo f ↑s (↑(I ×ˢ U) : Set (ℕ × ℕ)) := by
    intro n hn
    obtain ⟨hlo,hhi,hp⟩ := hs n hn
    have hq : m < n-x := by omega
    have hco : (n-x).Coprime m :=
      hp.coprime_iff_not_dvd.mpr (fun hd => hq.not_ge (Nat.le_of_dvd hm hd))
    refine mem_product.mpr ⟨tr_quotients hm (Y-x) (n-x) l (by omega) (by omega),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),?_⟩⟩
    change Nat.Coprime m ((n-x) % m)
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
    exact hco.symm.gcd_eq_one
  have hi : Set.InjOn f ↑s := by
    intro a ha b hb he
    have h1 : (a-x)/m = (b-x)/m := congrArg Prod.fst he
    have h2 : (a-x) % m = (b-x) % m := congrArg Prod.snd he
    have h3 : a-x = b-x := by
      calc
        _ = (a-x) % m + m * ((a-x)/m) := (Nat.mod_add_div _ _).symm
        _ = (b-x) % m + m * ((b-x)/m) := by rw [h1,h2]
        _ = _ := Nat.mod_add_div _ _
    have ha' := (hs a ha).1
    have hb' := (hs b hb).1
    omega
  have hc := card_le_card_of_injOn f hf hi
  have hu : U.card = m.totient := (Nat.totient_eq_card_coprime m).symm
  have hj : I.card = l/m+2 := by
    unfold I
    rw [Nat.card_Icc]
    exact Nat.add_sub_cancel_left ((Y-x)/m) (l/m+2)
  rw [card_product,hj,hu] at hc
  exact hc

private lemma tr_estimate {m l : ℕ} {δ : ℝ} (hd : 0 < δ)
    (hm : 3 * (m.totient:ℝ) ≤ δ * m) (hml : m ≤ l) :
    (((l/m+2) * m.totient : ℕ) : ℝ) ≤ δ * l := by
  have hb : ((l/m : ℕ) + 2) * m ≤ 3*l := by
    rw [Nat.add_mul]
    have hq := Nat.div_mul_le_self l m
    omega
  have hb' : (((l/m+2 : ℕ) : ℝ) * m) ≤ 3 * (l:ℝ) := by exact_mod_cast hb
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 3)
  calc
    _ = ((l/m+2 : ℕ) : ℝ) * (3 * (m.totient:ℝ)) := by ring
    _ ≤ ((l/m+2 : ℕ) : ℝ) * (δ * m) :=
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
    _ = δ * (((l/m+2 : ℕ) : ℝ) * m) := by ring
    _ ≤ δ * (3 * l) := mul_le_mul_of_nonneg_left hb' hd.le
    _ = 3 * (δ * l) := by ring

private lemma tr_height : Tendsto H atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_nat_ceil_atTop.comp ((tendsto_pow_atTop (by decide : 10 ≠ 0)).comp hlog)

theorem transfer_sparse (δ : ℝ) (hd : 0 < δ) :
  ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y →
  ∀ v : ℕ → ℝ, (∀ x ∈ box Y, 0 ≤ v x) →
  (∑ n ∈ J X Y, ∑ x ∈ box Y, if Nat.Prime (n-x) then v x else 0) ≤
    δ * H X * ∑ x ∈ box Y, v x := by
  obtain ⟨m,hm,hφ⟩ := tr_modulus δ hd
  filter_upwards [eventually_gt_atTop (2*m), tr_height.eventually (eventually_ge_atTop m)]
    with X hX hH
  intro Y hY v hv
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro x hx
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hv x hx)
  have hc := tr_count hm (hX.trans_le hY.1) (mem_Ioc.mp hx).2
    ((J X Y).filter fun n => Nat.Prime (n-x))
    (l := H X) (by
      intro n hn
      obtain ⟨hn',hp⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hn').1
      exact ⟨hl,hu,hp⟩)
  exact (Nat.cast_le.mpr hc).trans (tr_estimate hd hφ hH)

end FB11
end
