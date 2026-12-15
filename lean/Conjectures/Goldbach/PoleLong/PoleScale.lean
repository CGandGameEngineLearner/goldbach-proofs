import Conjectures.Goldbach.PoleLong.PoleCover
import Conjectures.Goldbach.PoleLong.PoleResidue

/-! A failure forces excess trace at every admissible scale.
The pointwise limit alone does not give the rate in n. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset Filter HeckeSparseMoments Jacobi
open scoped Topology

theorem half {r a : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (ha : 4*r*Real.sin a^2 ≤ (1-r)^2) : 1/2 ≤ point r a := by
  have hl : 1/2 ≤ lens r a := by
    rw [lens,le_div_iff₀ (den_pos hr hu _)]
    linarith only [ha]
  rw [point]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+r by positivity),hu]

theorem close_kernel {n p q : ℕ} {r : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (ht : 64 ≤ cutoff n * (1-r)^2)
    (hp : p.Prime) (hq : q.Prime) (h : |value q - value p| < 8 / cutoff n) :
    1/4 ≤ kernel r (angle p) (angle q) := by
  have hc : 0 < cutoff n := Real.exp_pos _
  have hd : 4*r*|Real.sin (angle p-angle q) * Real.sin (angle p+angle q)| ≤ (1-r)^2 := by
    rw [sin_prod,cos_value hp,cos_value hq,sq_sub_sq,abs_mul, mul_comm |value q + value p|]
    have ha := (abs_add_le (value q) (value p)).trans
      (add_le_add (prime_value_bound hq) (prime_value_bound hp))
    calc
      _ ≤ 4*1 * (8 / cutoff n * (1+1)) := by gcongr
      _ = 64 / cutoff n := by ring
      _ ≤ _ := by rw [div_le_iff₀ hc,mul_comm]; exact ht
  rw [abs_mul] at hd
  unfold kernel
  rcases le_total |Real.sin (angle p-angle q)| |Real.sin (angle p+angle q)| with ha|ha
  · have hb := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) (show 0 ≤ 4*r by positivity)).trans hd
    rw [← sq,sq_abs] at hb
    linarith only [half hr hu hb,point_nn hr hu (angle p+angle q)]
  · have hb := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (show 0 ≤ 4*r by positivity)).trans hd
    rw [← sq,sq_abs] at hb
    linarith only [half hr hu hb,point_nn hr hu (angle p-angle q)]

def off (S : Finset ℕ) (r : ℝ) :=
  ∑ p ∈ S, ∑ q ∈ S, if p = q then 0 else kernel r (angle p) (angle q)

theorem off_limit (n : ℕ) {a : Fin 30} (ha : a.val.Coprime 30) :
    Tendsto (off (samples n a)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  let S := samples n a
  have hz : ∑ _p ∈ S, ∑ _q ∈ S, (0:ℝ) = 0 := by simp
  rw [← hz]
  unfold off
  refine tendsto_finsetSum (s:=S) fun p hp => tendsto_finsetSum (s:=S) fun q hq => ?_
  by_cases he : p=q
  · simp only [he,ite_true]; exact tendsto_const_nhds
  · simp only [ite_eq_right he]
    simpa only [ite_eq_right he] using kernel_limit ha hp hq

theorem trace_le {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (S : Finset ℕ) :
    trace S r ≤ S.card + off S r := by
  have hdiag (a : ℝ) : kernel r a a ≤ 1 := by
    have hl : lens r (a+a) ≤ 1 := by
      rw [lens,div_le_iff₀ (den_pos hr hu _),one_mul]
      exact le_add_of_nonneg_right (by positivity)
    rw [kernel,sub_self,point_zero hu,point]
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+r by positivity)]
  have he : (S.card:ℝ) = ∑ p ∈ S, ∑ q ∈ S, if p=q then (1:ℝ) else 0 := by
    symm
    calc
      _ = ∑ _p ∈ S, (1:ℝ) := sum_congr rfl fun p hp => by simp [hp]
      _ = _ := by simp
  rw [he,off,trace,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  by_cases h : p=q
  · subst q; simpa using hdiag (angle p)
  · simp [h]

theorem failure_off : ∀ᶠ n : ℕ in atTop, Even n → ¬ GoalAt n →
    ∃ a : Fin 30, a.val.Coprime 30 ∧
      let S := samples n a
      0 < S.card ∧ ∀ r : ℝ, 0 ≤ r → r < 1 → 64 ≤ cutoff n * (1-r)^2 →
        (S.card:ℝ)^2 ≤ 32 * deg n * off S r := by
  filter_upwards [obstruction] with n hf
  intro he hn
  obtain ⟨a,ha,hp,hm,hc⟩ := hf he hn
  let S := samples n a
  have hs := sample_proper (Y:=n) ha
  refine ⟨a,ha,hp,?_⟩
  intro r hr hu ht
  have h : 1/4 * near n S ≤ trace S r :=
    near_test (fun p q => kernel r (angle p) (angle q)) (fun _ _ => kernel_nn hr hu _ _)
      (fun _ hi _ hj hd => close_kernel hr hu ht (hs.1 _ hi) (hs.1 _ hj) hd)
  have hd : 64 * (deg n:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast hm
  have hs' := mul_le_mul_of_nonneg_left (h.trans (trace_le hr hu S)) (Nat.cast_nonneg (α:=ℝ) (deg n))
  change (S.card:ℝ)^2 ≤ 4 * deg n * near n S at hc
  change (S.card:ℝ)^2 ≤ 32 * deg n * off S r
  linarith only [hc,hs',mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) S.card),
    sq_nonneg (S.card:ℝ)]

def Saving : Prop := ∀ᶠ n : ℕ in atTop, Even n →
  ∀ a : Fin 30, a.val.Coprime 30 → ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ 64 ≤ cutoff n * (1-r)^2 ∧
    32 * deg n * off (samples n a) r < ((samples n a).card:ℝ)^2

theorem from_off (h : Saving) : ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  apply eventually_atTop.mp
  filter_upwards [failure_off,h] with n hf hs
  intro he
  by_contra hn
  obtain ⟨a,ha,_,hb⟩ := hf he hn
  obtain ⟨r,hr,hu,ht,hc⟩ := hs he a ha
  exact hc.not_ge (hb r hr hu ht)

end HeckeShadow.Pole
