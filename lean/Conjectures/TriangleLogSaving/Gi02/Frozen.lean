import Conjectures.TriangleLogSaving.Gi02.Max
import Conjectures.TriangleLogSaving.Gi02.Change
import Conjectures.TriangleLogSaving.Gi02.Convert

-- Uses our DC04 Fourier estimates through the maximal inequality.
open Finset Filter Real DR
open scoped Topology Classical
noncomputable section
namespace PhaseWin

private theorem grouped (D : Finset ℕ) (e : ℕ → ℕ) (F : ℕ → ℝ) (C : ℝ)
    (h : ∀ j ∈ D.image e, (∑ n ∈ D with e n = j, F n)^2 ≤
      ((D.filter fun n => e n = j).card:ℝ)*C) :
    (∑ n ∈ D, F n)^2 ≤ (D.image e).card * ((D.card:ℝ)*C) := by
  have he : ∀ n ∈ D, e n ∈ D.image e := fun _ hn => mem_image_of_mem e hn
  have hc := sum_fiberwise_of_maps_to he (fun _ => C)
  simp only [sum_const, nsmul_eq_mul] at hc
  have cs := sum_mul_sq_le_sq_mul_sq (D.image e) (fun _ => (1:ℝ))
    (fun j => ∑ n ∈ D with e n = j, F n)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one,
    sum_fiberwise_of_maps_to he F] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left ((sum_le_sum h).trans_eq hc) (by positivity))

private theorem normalizeSum {t B P d x q s y : ℝ} (ht : 0 < t) (hb : 0 < B)
    (hp : 0 < P) (hd : 0 ≤ d) (hx : 0 ≤ x) (hq : 0 ≤ q)
    (hs : s ≤ 4*t^4) (h : q*t^8 ≤ P*x)
    (hy : y^2 ≤ s * (d * (10000*(2*B*x/t^16)^2*q))) :
    y*t^18 ≤ 1000*B*(1+P)*x*Real.sqrt (d*x) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow y, mul_pow _ (Real.sqrt _), Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (4*t^4 * (d * (10000*(2*B*x/t^16)^2*q))) * (t^18)^2 :=
      mul_le_mul_of_nonneg_right (hy.trans (mul_le_mul_of_nonneg_right hs
        (by positivity))) (sq_nonneg _)
    _ = (B^2*x^2*d)*(160000*(q*t^8)) := by field_simp; ring
    _ ≤ (B^2*x^2*d)*(160000*(P*x)) := by gcongr
    _ = (B^2*x^3*d)*(160000*P) := by ring
    _ ≤ (B^2*x^3*d)*(1000000*(1+P)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_nonneg P]
    _ = _ := by ring

theorem frozen {D : Finset ℕ} {x : ℕ} {t θ c B P : ℝ} {a : ℕ → ℝ}
    (hx : 1024 ≤ x) (ht : 1 ≤ t) (hl : t^8 = log x)
    (hD : D ⊆ Ico x (2*x)) (ha : ∀ n ∈ D, |a n-θ| * x ≤ 1)
    (e : ℕ → ℕ) (he : pause x D e) (hs : ((D.image e).card:ℝ) ≤ 4*t^4)
    (p : 0 < P) (hp : ((primes x).card:ℝ)*log x ≤ P*x)
    (S T : ℕ → Finset (ℕ × ℕ)) (hS : order x S) (hT : order x T)
    (hb : 0 < B) (hw : ∀ n ∈ Ico x (2*x), Even n → ∀ z : ℝ,
      ‖mass (S n) z - (c:ℂ)*mass (T n) z‖*(log n)^2 ≤ B*n) :
    (∑ n ∈ D, ‖mass (gate (S (e n)) n) (a n) -
      (c:ℂ)*mass (gate (T (e n)) n) (a n)‖)*t^18 ≤
      1000*B*(1+P)*x*Real.sqrt ((D.card:ℝ)*x) := by
  have tp : 0 < t := by linarith
  have xp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  rw [← hl] at hp
  refine normalizeSum tp hb p (by positivity) xp.le (by positivity) hs hp ?_
  apply grouped
  intro j hj
  have hj' : j ∈ Ico x (2*x) ∧ Even j := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hj
    exact ⟨(he n hn).1, (he n hn).2.1⟩
  obtain ⟨hjx, hu⟩ := mem_Ico.mp hj'.1
  have hf (z : ℝ) : ‖mass (S j) z - (c:ℂ)*mass (T j) z‖ ≤ 2*B*x/t^16 := by
    apply (le_div_iff₀ (by positivity : 0 < t^16)).mpr
    have hlog : t^8 ≤ log j := hl.trans_le (Real.log_le_log xp (Nat.cast_le.mpr hjx))
    have hz : t^16 ≤ (log j)^2 := by
      rw [show 16 = 8*2 by decide, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hlog 2
    refine (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans
      ((hw j hj'.1 hj'.2 z).trans ?_)
    have hju : (j:ℝ) < 2*x := by exact_mod_cast hu
    nlinarith
  obtain ⟨f, htr, hconv⟩ := convertMass x (S j) (T j) c _ (hS.1 j hj'.1) (hT.1 j hj'.1) hf
  let L := D.filter fun n => e n = j
  have hd : L ⊆ D := filter_subset _ _
  have hh : L ⊆ range (2*x) := fun _ hn => mem_range.mpr (mem_Ico.mp (hD (hd hn))).2
  have eq : (∑ n ∈ L, ‖mass (gate (S (e n)) n) (a n) -
      (c:ℂ)*mass (gate (T (e n)) n) (a n)‖) =
      ∑ n ∈ L, ‖corr (2*x) f (pr (a n)) n‖ := by
    refine sum_congr rfl fun n hn => ?_
    rw [(mem_filter.mp hn).2]
    exact hconv n (hD (hd hn)) _
  rw [eq]
  exact (maximal x (by omega) f _ htr L hh θ a (fun n hn => ha n (hd hn))).trans_eq
    (by ring)

end PhaseWin
