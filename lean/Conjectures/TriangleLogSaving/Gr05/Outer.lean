import Conjectures.TriangleLogSaving.Gr05.Gather

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

private lemma outerNorm {N k z : ℕ} (g : Bank N k) (hz : z ≤ 15*N) (α : ℝ) :
    ‖(delta N z:ℂ)*wave α z‖ ≤ (level N)^2 := by
  have hl := g.lg
  have hp : 0 < (N:ℝ) := by exact_mod_cast g.np
  have h1 : |cash N * rough N z| ≤ level N := by
    unfold rough
    split
    · rw [mul_one,abs_of_pos g.price.1]
      exact g.price.2
    · rw [mul_zero,abs_zero]
      exact g.lp.le
  have h2 : |pw z| ≤ 2*level N := by
    unfold pw
    split
    next h =>
      have h3 : (1:ℝ) ≤ z := by exact_mod_cast h.one_le
      rw [abs_of_nonneg (log_nonneg h3)]
      have h4 := log_le_log (show (0:ℝ)<z by linarith)
        (show (z:ℝ) ≤ 15*N by exact_mod_cast hz)
      rw [log_mul (by norm_num) hp.ne'] at h4
      unfold level at *
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 15)]
    next => rw [abs_zero]; linarith
  rw [norm_mul,norm_wave,mul_one,Complex.norm_real,Real.norm_eq_abs,delta]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
  nlinarith

private lemma outerBudget {N k : ℕ} (g : Bank N k) :
    (((N:ℝ)/(level N)^100 + 2*(20*N*(level N)^2)/2^k)*(level N)^2 +
      rack N*(rack N)^9990) * (level N)^30 ≤ N := by
  have hl := g.lp
  have hr := g.rp
  have a : (N:ℝ)/(level N)^100*(level N)^2*(level N)^30 ≤ (N:ℝ)/3 := by
    have h : 3 ≤ (level N)^68 :=
      le_trans (by linarith only [g.lg]) (le_self_pow₀ g.l (by decide))
    calc
      _ = (N:ℝ)/(level N)^68 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) h
  have b : 2*(20*N*(level N)^2)/2^k*(level N)^2*(level N)^30 ≤ (N:ℝ)/3 := by
    have h : 120 ≤ (level N)^266 :=
      le_trans (by nlinarith only [g.lg] : 120 ≤ (level N)^2)
        (pow_le_pow_right₀ g.l (by decide))
    calc
      _ ≤ 2*(20*N*(level N)^2)/(level N)^300*(level N)^2*(level N)^30 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) (by positivity) g.cut) (by positivity)) (by positivity)
      _ = 40*N/(level N)^266 := by field_simp; ring
      _ ≤ 40*N/(120:ℝ) := div_le_div_of_nonneg_left (by positivity) (by norm_num) h
      _ = _ := by ring
  have d : rack N*(rack N)^9990*(level N)^30 ≤ (N:ℝ)/3 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<3)]
    have h : (level N)^30 * 3 ≤ rack N := by
      have hh : 3 ≤ level N := by linarith only [g.lg]
      refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hl.le 30)).trans ?_
      rw [← pow_succ]
      exact (pow_le_pow_right₀ g.l (by decide)).trans g.room
    rw [mul_assoc,← pow_succ']
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by
      rw [← pow_succ]
      exact g.budget (by decide))
  simp only [add_mul]
  linarith only [a,b,d]

theorem outer : ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, Bank N k →
   (∀ (l h : ℕ), 13*N ≤ l → h ≤ 15*N → ∀ (α : ℝ) (d : ℕ) (b : ℤ), 0 < d → (d:ℝ) ≤ rack N → (∀ p ∈ d.primeFactors, p ≤ Y N) →
      ‖∑ z ∈ strip l h d b, (delta N z:ℂ)*wave α z‖ ≤
        ((N:ℝ)/(level N)^100)/d + (rack N)^9990) → Uniform N := by
  apply Eventually.of_forall
  intro N k g est b hb l h hl hh α
  have hL := g.lp
  have hR := g.rp
  let P := (Y N).primesLE
  let f := fun z => (delta N z:ℂ)*wave α z
  let bad := fun z p : ℕ => p ∣ ((z:ℤ)+b).toNat
  have he : (∑ z ∈ Icc l h, (compare N b z : ℂ)*wave α z) =
      ∑ z ∈ (Icc l h).filter (fun z => ∀ p ∈ P, ¬bad z p), f z := by
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split
    next hs =>
      have hc : clean N ((z:ℤ)+b).toNat := hs
      rw [compare,show rough N ((z:ℤ)+b).toNat = 1 from ite_eq_left hc,mul_one]
      rfl
    next hs =>
      have hc : ¬clean N ((z:ℤ)+b).toNat := hs
      rw [compare,show rough N ((z:ℤ)+b).toNat = 0 from ite_eq_right hc,mul_zero,Complex.ofReal_zero,zero_mul]
  rw [he]
  have sub : P ⊆ (Y N).primesLE := Subset.rfl
  have hsieve := sieve (Icc l h) P bad k g.pos f 0 (20*N*(level N)^2)
    ((N:ℝ)/(level N)^100) ((rack N)^9990)
    (by rw [norm_zero]; positivity) (by positivity) (by positivity)
  specialize hsieve (by
    intro s hs J
    obtain ⟨hd,hd',hsub⟩ := g.shrunk sub hs
    have hpr (p : ℕ) (hp : p ∈ s) : p.Prime := Nat.prime_of_mem_primesLE (hsub hp)
    have eq : J = strip l h (qr s) b := by
      ext z
      simp only [J,strip,mem_filter]
      apply and_congr_right
      intro hz
      have hz' := (mem_Icc.mp hz).1
      have := (abs_le.mp hb).1
      have hpos : 0 ≤ (z:ℤ)+b := by omega
      rw [qr_div hpr]
      simp only [bad,← Int.natCast_dvd_natCast,Int.toNat_of_nonneg hpos]
    rw [eq,zero_div,sub_zero]
    constructor
    · apply est l h hl hh α _ b hd hd'
      rw [qr,Nat.primeFactors_prod hpr]
      exact fun p hp => (Nat.mem_primesLE.mp (hsub hp)).1
    · have hle : qr s ≤ N := by
        have hh : rack N ≤ (N:ℝ) := by simpa using (g.budget (i := 1) (by decide))
        exact_mod_cast hd'.trans hh
      refine le_trans (sum_le_sum (fun z hz => outerNorm g
        ((mem_Icc.mp (mem_filter.mp hz).1).2.trans hh) α)) ?_
      rw [sum_const,nsmul_eq_mul,strip_eq hd]
      refine (mul_le_mul_of_nonneg_right (box_size hh hd hle) (sq_nonneg _)).trans ?_
      rw [div_mul_eq_mul_div]
      exact le_add_of_nonneg_right (by positivity))
  rw [zero_mul,sub_zero] at hsieve
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hsieve (pow_nonneg hL.le 30)).trans ?_)
  · apply le_of_eq
    congr 3
    ext z
    simp only [mem_filter]
  refine le_trans ?_ (outerBudget g)
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (g.cost P sub) (by positivity))
    (mul_le_mul_of_nonneg_right (g.bill sub) (by positivity))) (by positivity)

end Crown
