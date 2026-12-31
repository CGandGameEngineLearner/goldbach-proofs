import Conjectures.TriangleLogSaving.Gr05.Bank

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Crown

open scoped Topology


theorem sieveBox {N k : ℕ} (g : Bank N k) {l h d b : ℕ} (hh : h ≤ 15*N)
    (hd : 0 < d) (hb : (d:ℝ) ≤ (rack N)^501)
    (α : ℝ) (Z : ℂ) (D : ℝ) (hz : ‖Z‖ ≤ 20*N) (hD : 0 ≤ D)
    (est : ∀ t a : ℕ, 0 < t → (t:ℝ) ≤ rack N →
       ‖(∑ z ∈ box l h (d*t) a, wave α z) - Z/((d*t:ℕ):ℂ)‖ ≤ D) :
    ‖(∑ z ∈ (box l h d b).filter (clean N), wave α z) -
        (if ok N d b then Z/d*(den (ban N d):ℂ) else 0)‖ ≤
      (N:ℝ)/((d:ℝ)*(level N)^250) + rack N*D := by
  have hl := g.lp
  have hr := g.rp
  by_cases ho : ok N d b
  swap
  · rw [ite_eq_right ho, box_bad ho, sum_empty, sub_zero,norm_zero]
    positivity
  rw [ite_eq_left ho, box_cut ho]
  have hP : ban N d ⊆ (Y N).primesLE := filter_subset _ _
  have hA : ‖Z/(d:ℂ)‖ ≤ 20*(N:ℝ)/d := by
    rw [norm_div, Complex.norm_natCast]
    gcongr
  have sav := sieve (box l h d b) (ban N d) (fun z p => p ∣ z) k g.pos (wave α)
    (Z/d) (20*(N:ℝ)/d) 0 D hA le_rfl hD
  specialize sav (by
    intro s hs
    obtain ⟨ht,ht',_⟩ := g.shrunk hP hs
    obtain ⟨a,he⟩ := pairBox (l:=l) (h:=h) (b:=b) (mem_powerset.mp (mem_filter.mp hs).1)
    intro J
    have he' : J = box l h (d*qr s) a := by
      rw [← he]; ext z; simp only [J,mem_filter]
    rw [he', div_div, zero_div, zero_add]
    have hm : d*qr s ≤ N := by
      have : ((d*qr s:ℕ):ℝ) ≤ N := by
        rw [Nat.cast_mul]
        refine (mul_le_mul hb ht' (by positivity) (by positivity)).trans ?_
        rw [← pow_succ]
        exact g.budget (by decide)
      exact_mod_cast this
    constructor
    · simpa [div_div, Nat.cast_mul] using est (qr s) a ht ht'
    · simp only [norm_wave,sum_const,nsmul_eq_mul,mul_one]
      have h := box_size (l:=l) (b:=a) hh (Nat.mul_pos hd ht) hm
      rw [Nat.cast_mul, ← div_div] at h
      exact h.trans (le_add_of_nonneg_right hD))
  refine le_trans ?_ (le_trans sav ?_)
  · apply le_of_eq
    congr 3
    ext z
    simp only [mem_filter]
  · refine add_le_add ?_ (mul_le_mul_of_nonneg_right (g.bill hP) hD)
    rw [zero_add]
    refine (mul_le_mul_of_nonneg_left (g.cost _ hP) (by positivity :
      0 ≤ 2*(20*(N:ℝ)/d)/2^k)).trans ?_
    calc
      _ ≤ 2*(20*(N:ℝ)/d)/(level N)^300*(level N)^2 := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) g.cut) (by positivity)
      _ = (N:ℝ)/((d:ℝ)*(level N)^250)*(40/(level N)^48) := by
        field_simp
        ring
      _ ≤ _ := by
        apply mul_le_of_le_one_right (by positivity)
        rw [div_le_iff₀ (by positivity), one_mul]
        exact le_trans (by linarith only [g.lg]) (le_self_pow₀ g.l (by decide : (48:ℕ) ≠ 0))

end Crown
