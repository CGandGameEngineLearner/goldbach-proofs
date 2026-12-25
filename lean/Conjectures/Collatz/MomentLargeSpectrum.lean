import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Collatz.MomentLargeSpectrum : (by
  classical
  exact ∀ (C : ℕ → ℝ) (W K : ℕ → ℕ → ℝ) (L σ B c : ℝ),
      1 < L → 0 < c → (∀ n, L ^ n ≤ C n) →
      Filter.Tendsto (fun n : ℕ => Real.log (C n) / (n : ℝ)) Filter.atTop (nhds (Real.log L)) →
      0 < σ → σ < 1 → 0 < B →
      (∀ h k : ℕ, 0 < h → k < 3 ^ h → 0 ≤ W h k ∧ W h k ≤ B * σ ^ h) →
      (∀ h : ℕ, 0 < h → (∑ k ∈ Finset.range (3 ^ h), W h k) ≤ C h) →
      (∀ h k : ℕ, 0 < h → k < 3 ^ h → 0 ≤ K h k ∧ K h k ≤ 1) →
      (∀ h : ℕ, 0 < h → c * L ^ h ≤ ∑ k ∈ Finset.range (3 ^ h), W h k * K h k) →
      (∀ z : ℝ, 0 < z → z < 1 → ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
        c / (2 * B) * (L / σ) ^ h ≤
          (((Finset.range (3 ^ h)).filter (fun k => z ^ h ≤ K h k)).card : ℝ)) ∧
      ∀ p r : ℝ, 1 ≤ p → 1 < r → r < L / σ → ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
        r ^ h ≤ ∑ k ∈ Finset.range (3 ^ h), (K h k) ^ p) := by
  classical
  intro C W K L σ B c hL hc hCl hlim hs hs1 hB hW hWC hK hmain
  have hLp : 0<L := by linarith
  have hCp (h : ℕ) : 0<C h := (pow_pos hLp h).trans_le (hCl h)
  have hcount (z : ℝ) (hz : 0<z) (hz1 : z<1) :
      ∃ H : ℕ, ∀ h : ℕ, H≤h →
        0<h ∧ c / (2*B)*(L/σ)^h ≤
          (((Finset.range (3^h)).filter (fun k => z^h≤K h k)).card:ℝ) := by
    have hlz : Real.log z<0 := Real.log_neg hz hz1
    have hlog : Real.log L<Real.log L-Real.log z/2 := by linarith
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 _ hlog)
    obtain ⟨N',hN'⟩ := exists_nat_gt ((-Real.log (c/2))/(-Real.log z/2))
    refine ⟨max 1 (max N N'),?_⟩
    intro h hh
    have hM : max N N'≤h := (le_max_right _ _).trans hh
    have hp : 0<h := by omega
    have hpR : (0:ℝ)<h := by exact_mod_cast hp
    have hb : N≤h := (le_max_left _ _).trans hM
    have hb' : N'≤h := (le_max_right _ _).trans hM
    have hbR : (N':ℝ)≤h := by exact_mod_cast hb'
    have ht : (-Real.log (c/2))/(-Real.log z/2) < (h:ℝ) := hN'.trans_le hbR
    have ht' := (div_lt_iff₀ (by linarith : 0< -Real.log z/2)).mp ht
    have hlimh := (div_lt_iff₀ hpR).mp (hN h hb)
    have hsmall : z^h*C h ≤ (c/2)*L^h := by
      apply (Real.log_le_log_iff (mul_pos (pow_pos hz h) (hCp h))
        (by positivity : 0<(c/2)*L^h)).mp
      rw [Real.log_mul (ne_of_gt (pow_pos hz h)) (hCp h).ne',
          Real.log_mul (by positivity : c/2≠0) (ne_of_gt (pow_pos hLp h)),
          Real.log_pow,Real.log_pow]
      linarith
    let I := Finset.range (3^h)
    let A := I.filter (fun k=>z^h≤K h k)
    let D := I.filter (fun k=>¬z^h≤K h k)
    have hlow : (∑ k∈D,W h k*K h k)≤z^h*C h := by
      calc
        _ ≤ ∑ k∈D,W h k*z^h := by
          apply Finset.sum_le_sum
          intro k hk
          obtain ⟨hkI,hkz⟩ := Finset.mem_filter.mp hk
          exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hkz))
            (hW h k hp (Finset.mem_range.mp hkI)).1
        _ = z^h*(∑ k∈D,W h k) := by rw [← Finset.sum_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k hk _ =>
            (hW h k hp (Finset.mem_range.mp hk)).1)).trans (hWC h hp)) (by positivity)
    have hhigh : (∑ k∈A,W h k*K h k)≤(A.card:ℝ)*(B*σ^h) := by
      calc
        _ ≤ ∑ _k∈A,B*σ^h := by
          apply Finset.sum_le_sum
          intro k hk
          have hki := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          have h1 := hW h k hp hki
          have h2 := hK h k hp hki
          calc
            _ ≤ W h k*1 := mul_le_mul_of_nonneg_left h2.2 h1.1
            _ ≤ _ := by simpa using h1.2
        _ = _ := by simp
    have hparts : (∑ k∈A,W h k*K h k)+(∑ k∈D,W h k*K h k) =
        ∑ k∈I,W h k*K h k :=
      Finset.sum_filter_add_sum_filter_not I (fun k=>z^h≤K h k) (fun k=>W h k*K h k)
    have hmain' : c*L^h≤∑ k∈I,W h k*K h k := hmain h hp
    have hcap : (c/2)*L^h≤(A.card:ℝ)*(B*σ^h) := by linarith
    refine ⟨hp,?_⟩
    change c/(2*B)*(L/σ)^h≤(A.card:ℝ)
    calc
      _ = ((c/2)*L^h)/(B*σ^h) := by rw [div_pow]; ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr hcap
  refine ⟨?_,?_⟩
  · intro z hz hz1
    obtain ⟨H,hH⟩ := hcount z hz hz1
    exact ⟨H,fun h hh => (hH h hh).2⟩
  · intro p r hp hr hra
    have hp' : 0<p := by linarith
    have hrp : 0<r := by linarith
    have hApos : 0<L/σ := div_pos hLp hs
    let u := r/(L/σ)
    have hu : 0<u := div_pos hrp hApos
    have hu1 : u<1 := (div_lt_one hApos).mpr hra
    let z0 := u^(1/p)
    have hz0 : 0<z0 := Real.rpow_pos_of_pos hu _
    have hz01 : z0<1 := Real.rpow_lt_one hu.le hu1 (by positivity)
    let z := (z0+1)/2
    have hz : 0<z := by dsimp [z]; linarith
    have hz1 : z<1 := by dsimp [z]; linarith
    have hzgt : z0<z := by dsimp [z]; linarith
    have hzp : u<z^p := by
      calc
        u = z0^p := by
          dsimp [z0]
          rw [← Real.rpow_mul hu.le,div_mul_cancel₀ _ hp'.ne',Real.rpow_one]
        _ < _ := Real.rpow_lt_rpow hz0.le hzgt hp'
    let A := (L/σ)*z^p
    have hAr : r<A := by
      have hh := (div_lt_iff₀ hApos).mp hzp
      dsimp [u,A] at *
      linarith
    have hratio : 1<A/r := (one_lt_div hrp).mpr hAr
    have hcp : 0<c/(2*B) := by positivity
    obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/(c/(2*B))) hratio
    obtain ⟨H,hH⟩ := hcount z hz hz1
    refine ⟨max H N,?_⟩
    intro h hh
    have hHN : H≤h := (le_max_left _ _).trans hh
    have hNn : N≤h := (le_max_right _ _).trans hh
    obtain ⟨hhp,hcard⟩ := hH h hHN
    have hpow : (z^h)^p=(z^p)^h := by
      rw [← Real.rpow_natCast z h,← Real.rpow_mul hz.le,
        ← Real.rpow_natCast (z^p) h,← Real.rpow_mul hz.le]
      congr 1
      ring
    have hratioh := hN.le.trans (pow_le_pow_right₀ hratio.le hNn)
    have hrat : r^h≤c/(2*B)*A^h := by
      have htmp := (div_le_iff₀ hcp).mp hratioh
      rw [div_pow] at htmp
      have heq : A^h/r^h*(c/(2*B))=(c/(2*B)*A^h)/r^h := by ring
      rw [heq] at htmp
      simpa using (le_div_iff₀ (pow_pos hrp h)).mp htmp
    calc
      r^h ≤ c/(2*B)*A^h := hrat
      _ = (c/(2*B)*(L/σ)^h)*(z^p)^h := by dsimp [A]; rw [mul_pow]; ring
      _ ≤ (((Finset.range (3^h)).filter (fun k=>z^h≤K h k)).card:ℝ)*(z^p)^h :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _k∈(Finset.range (3^h)).filter (fun k=>z^h≤K h k),(z^h)^p := by simp [hpow]
      _ ≤ ∑ k∈(Finset.range (3^h)).filter (fun k=>z^h≤K h k),(K h k)^p := by
        apply Finset.sum_le_sum
        intro k hk
        exact Real.rpow_le_rpow (by positivity) (Finset.mem_filter.mp hk).2 hp'.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ =>
        Real.rpow_nonneg (hK h k hhp (Finset.mem_range.mp hk)).1 _
