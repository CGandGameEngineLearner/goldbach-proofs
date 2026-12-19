import Conjectures.Goldbach.PoleLong.PoleBridge
import Conjectures.Goldbach.PoleLong.MidCurve

/-! Apply adaptive integer differences before squaring normalized tau.
The distance here identifies opposite signs, as do all even modes. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Jacobi

structure Data (v : ℕ → ℝ) (S : Finset ℕ) : Prop where
  bound : ∀ p ∈ S, |v p| ≤ 1
  height : ∀ p ∈ S, ∃ z : ℤ, z ≠ 0 ∧ 2*|v p| * (p:ℝ)^(11/2:ℝ) = |(z:ℝ)|

def distAbs (v : ℕ → ℝ) (p q : ℕ) := |(|v p| - |v q|)|
def around (v : ℕ → ℝ) (S : Finset ℕ) (p : ℕ) (B : ℝ) := S.filter fun q => B * distAbs v p q ≤ 1
def scaleAt (n K : ℕ) := 2^27 * (K:ℝ)^6 * (n:ℝ)^(11/2:ℝ)

theorem height_eq {p : ℕ} (hp : 0 < p) :
    2 * |value p| * (p:ℝ)^(11/2:ℝ) = |(coeffTau p:ℝ)| := by
  rw [value,abs_div,abs_of_pos (by positivity : 0 < 2*(p:ℝ)^(11/2:ℝ))]
  field_simp

theorem actual_data {n : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) :
    Data value (samples n a) := by
  refine ⟨fun _ hp => prime_value_bound ((sample_proper ha).1 _ hp),?_⟩
  intro p hp
  obtain ⟨hpr,_,hm⟩ := pool_mem (sample_subset ha hp)
  exact ⟨coeffTau p,prime_nonzero hpr hm,height_eq hpr.pos⟩

theorem around_bound {v : ℕ → ℝ} {n D K p : ℕ} (hn : 0 < n) (hd : 0 < D) (hk : (8*D)^64 ≤ K)
    (hs : (8192*K^6)^2 ≤ n) {a : Fin 30} (ha : a.val.Coprime 30)
    (hv : Data v (samples n a)) (hp : p ∈ samples n a) :
    D*(around v (samples n a) p (scaleAt n K)).card ≤ n := by
  obtain ⟨zp,hzp,hv₁⟩ := hv.height p hp
  have hpn := (pool_mem (sample_subset ha hp)).2.1
  have ht : 0 < 2 * |v p| := by
    have : 0 < 2 * |v p| * (p:ℝ)^(11/2:ℝ) := hv₁.symm ▸
      abs_pos.mpr (show (zp:ℝ) ≠ 0 by exact_mod_cast hzp)
    exact pos_of_mul_pos_left this (by positivity)
  have ht' : 2 * |v p| ≤ 2 := by linarith [hv.bound p hp]
  have hu : 1 ≤ 2 * |v p| * (n:ℝ)^(11/2:ℝ) := by
    have h : (1:ℝ) ≤ |(zp:ℝ)| := by exact_mod_cast Int.one_le_abs hzp
    rw [← hv₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpn) (by norm_num)) ht.le)
  refine Mid.curve_sparse hn hd hk hs ht ht' hu ?_
  intro q hq
  obtain ⟨hi,he⟩ := mem_filter.mp hq
  obtain ⟨hl,_,hqr,_,_⟩ := sample_info ha hi
  obtain ⟨z,_,hz⟩ := hv.height q hi
  have hqn := (pool_mem (sample_subset ha hi)).2.1
  refine ⟨hqr.pos,hqn,(div_le_iff₀ (by norm_num)).mpr
    (by exact_mod_cast (show n ≤ q*3 by omega)),|z|,?_⟩
  have hk' : 0 < K := lt_of_lt_of_le (by positivity) hk
  have hq' := hqr.pos
  rw [Int.cast_abs,← hz,← sub_mul,← mul_sub,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by positivity : 0 < (q:ℝ)^(11/2:ℝ)),
    Mid.error,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2 * |(|v p| - |v q|)| * (n:ℝ)^(11/2:ℝ) * (2^26*(K:ℝ)^6) := by gcongr
    _ = scaleAt n K * distAbs v p q := by unfold scaleAt distAbs; ring
    _ ≤ _ := he

end HeckeShadow.Pole
