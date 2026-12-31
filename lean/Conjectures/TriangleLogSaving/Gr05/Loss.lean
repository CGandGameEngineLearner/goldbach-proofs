import Conjectures.TriangleLogSaving.Gr05.Model

/- Both extra-shift estimates specialize tiphereth-a's Gc07 two-scale
   sieve, based on kamyururi's Gf05 and BinaryShiftShortMixedEnergy. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

theorem clean_weak {N n z : ℕ} (hle : n ≤ 23*N) (hz : 2 ≤ z) (h : clean N z) :
    Real.sqrt (level n) < Real.log z.minFac := by
  have hp := Nat.minFac_prime (show z ≠ 1 by omega)
  have hgt : Y N < z.minFac := lt_of_not_ge fun he =>
    h z.minFac (Nat.mem_primesLE.mpr ⟨he,hp⟩) (Nat.minFac_dvd z)
  have H : exp (sqrt (log (23*N : ℝ))) < z.minFac :=
    (Nat.floor_lt (exp_pos _).le).mp hgt
  have hm : level n ≤ log (23*N : ℝ) := by
    by_cases hn : n = 0
    · simp only [level,hn,Nat.cast_zero,log_zero]
      by_cases hN : N = 0
      · simp [hN]
      exact log_nonneg (by exact_mod_cast (show 1 ≤ 23*N by omega))
    exact log_le_log (by positivity) (by exact_mod_cast hle)
  exact (sqrt_le_sqrt hm).trans_lt ((lt_log_iff_exp_lt (by exact_mod_cast hp.pos)).mpr H)

private lemma shrink {N : ℕ} {δ x a b : ℝ} (hd : 0 < δ) (hx : 0 ≤ x)
    (hl : 1 ≤ level N) (ha : 0 ≤ a) (hb : a + 1/4 ≤ b)
    (hr : 16/δ ≤ (level N)^(1/4:ℝ))
    (h : x * (log ((16*N : ℕ):ℝ))^b ≤ ((16*N : ℕ):ℝ)) :
    x * (level N)^a ≤ δ*N := by
  have hN : N ≠ 0 := by
    rintro rfl
    norm_num [level] at hl
  have H : level N ≤ log ((16*N : ℕ):ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast (show N ≤ 16*N by omega))
  have h0 := zero_lt_one.trans_le hl
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 16/δ)
  calc
    _ ≤ x * (level N)^a * (level N)^(1/4:ℝ) := by gcongr
    _ = x * (level N)^(a+1/4) := by rw [mul_assoc, Real.rpow_add h0]
    _ ≤ x * (log ((16*N : ℕ):ℝ))^b := by
      apply mul_le_mul_of_nonneg_left _ hx
      exact (Real.rpow_le_rpow_of_exponent_le hl hb).trans
        (Real.rpow_le_rpow h0.le H (by linarith))
    _ ≤ _ := h.trans_eq (by push_cast; field_simp)

theorem loss (δ : ℝ) (hd : 0 < δ) : ∀ᶠ N : ℕ in atTop, ∀ n ∈ targ N, ∀ u ∈ off N,
    ∀ v ∈ off N, good N u v → ∀ t : ℤ, |t| ≤ 32*(N:ℤ) → t ∉ form N n u v →
    (∀ S : Finset ℕ, S ⊆ rows N n u v →
      (∀ z ∈ S, Real.sqrt (level n) < Real.log (((z:ℤ)+t).natAbs.minFac)) →
      (S.card:ℝ)*(level N)^6*root N ≤ δ*N) ∧
    (∀ S : Finset ℕ, S ⊆ score N n u v →
      (∀ z ∈ S, 4*N ≤ ((z:ℤ)+t).natAbs ∧ ((z:ℤ)+t).natAbs.Prime) →
      (S.card:ℝ)*(level N)^7 ≤ δ*N) := by
  have lim : Tendsto level atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have grow : Tendsto (fun N : ℕ => 16*N) atTop atTop :=
    tendsto_atTop_mono (fun N => show N ≤ 16*N by omega) tendsto_id
  have rt := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp lim
  filter_upwards [eventually_ge_atTop 1, lim.eventually_ge_atTop 1, rt.eventually_ge_atTop (16/δ),
    grow.eventually (DualSieve319.uniform 6 2 (by decide) (1/4) (by norm_num)),
    grow.eventually (DualSieve319.uniform 8 0 (by decide) (1/4) (by norm_num))]
    with N hN hl hr h6 h8
  intro n hn u hu v hv g t ht hnot
  obtain ⟨hs,hz⟩ := seven hN hn hu hv g
  let A := insert t (form N n u v)
  have hc : A.card = 8 := by
    rw [show A = insert t (form N n u v) by rfl, card_insert_of_notMem hnot,form,
      card_insert_of_notMem hz, hs]
  have ha : ∀ a ∈ A, |a| ≤ 2*((16*N : ℕ):ℤ) := by
    intro a h
    simp only [A,form,tips,mem_insert,mem_singleton] at h
    simp only [targ,off,mem_Icc] at hn hu hv
    rw [abs_le] at ht ⊢
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have m (z) (h : z ∈ rows N n u v) : 13*N ≤ z ∧ z ≤ 16*N := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp h).1
    omega
  have st (z) (h : z ∈ rows N n u v) : ∀ a ∈ tips N n u v,
      DualSieve319.strong (16*N) ((z:ℤ)+a) := by
    intro a h'
    obtain ⟨hb,hp⟩ := armed hn h a h'
    exact ⟨hp,by omega⟩
  constructor
  · intro S hS h
    have hsub : tips N n u v ⊆ A := fun _ h' => mem_insert_of_mem (mem_insert_of_mem h')
    have H := h6 A _ hsub hc hs ha S (by
      intro z hz'
      have hrow := hS hz'
      obtain ⟨hlo,hhi⟩ := m z hrow
      refine ⟨hhi,?_,st z hrow⟩
      intro a he
      simp only [A,form,mem_insert] at he
      rcases he with rfl|rfl|he
      · have htarg := (mem_Icc.mp hn).1
        have hh : log ((16*N : ℕ):ℝ) ≤ level n :=
          log_le_log (by positivity) (by exact_mod_cast (show 16*N ≤ n by omega))
        exact Or.inr ((sqrt_le_sqrt hh).trans_lt (h z hz'))
      · right
        rw [add_zero]
        unfold DualSieve319.weak
        rw [Int.natAbs_natCast]
        exact clean_weak (by omega) (by omega) (mem_filter.mp hrow).2.2.2
      · exact Or.inl (st z hrow a he))
    have he := shrink (a:=6+1/2) hd (Nat.cast_nonneg S.card) hl (by norm_num)
      (by norm_num) hr H
    rw [Real.rpow_add (zero_lt_one.trans_le hl), ← Real.sqrt_eq_rpow, ← mul_assoc,
      show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast] at he
    exact he
  · intro S hS h
    have H := h8 A A (Subset.refl _) hc hc ha S (by
      intro z hz'
      obtain ⟨hrow,hprime⟩ := mem_filter.mp (hS hz')
      obtain ⟨hlo,hhi⟩ := m z hrow
      have hall : ∀ a ∈ A, DualSieve319.strong (16*N) ((z:ℤ)+a) := by
        intro a he
        simp only [A,form,mem_insert] at he
        rcases he with rfl|rfl|he
        · obtain ⟨hb,hp⟩ := h z hz'
          exact ⟨hp,by omega⟩
        · rw [add_zero]
          unfold DualSieve319.strong
          rw [Int.natAbs_natCast]
          exact ⟨hprime,by omega⟩
        · exact st z hrow a he
      exact ⟨hhi,fun a hm => Or.inl (hall a hm),hall⟩)
    have he := shrink (a:=7) hd (Nat.cast_nonneg S.card) hl (by norm_num)
      (by norm_num) hr H
    rw [show (7:ℝ) = ((7:ℕ):ℝ) by norm_num, Real.rpow_natCast] at he
    exact he

end Crown
