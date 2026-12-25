import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Kernel
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Smooth
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Frequency
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Aggregation

noncomputable section
open Finset SunD
namespace SunLow

def discrepancy (B : Finset Pt) (w : Pt → ℝ) (N r : ℕ) : ℝ :=
  (∑ x ∈ B, if F x.1 x.2 % r = N % r then w x else 0) - density N r * ∑ x ∈ B, w x

variable {r : ℕ} {z : ℂ}

lemma orthogonal (hz : IsPrimitiveRoot z r) (hr : 0 < r) (a b : ℕ) :
    ∑ i ∈ range r, (z^i)^a * ((z⁻¹)^i)^b =
      if a % r = b % r then (r:ℂ) else 0 := by
  have he (i : ℕ) : (z^i)^a * ((z⁻¹)^i)^b = (z^a / z^b)^i := by
    rw [div_pow,div_eq_mul_inv,inv_pow,inv_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      Nat.mul_comm i a,Nat.mul_comm i b]
  simp_rw [he]
  split
  next h =>
    rw [peq hz.pow_eq_one (show a ≡ b [MOD r] from h), div_self (pow_ne_zero _ (hz.ne_zero hr.ne'))]
    simp
  next h =>
    have hn : z^a/z^b ≠ 1 := by
      intro hc
      apply h
      apply hz.pow_inj (Nat.mod_lt _ hr) (Nat.mod_lt _ hr)
      rw [pmod hz.pow_eq_one,pmod hz.pow_eq_one]
      exact (div_eq_one_iff_eq (pow_ne_zero _ (hz.ne_zero hr.ne'))).mp hc
    refine (mul_eq_zero.mp (show (∑ i ∈ range r, (z^a / z^b)^i) * (z^a/z^b-1) = 0 from ?_)).resolve_right (sub_ne_zero.mpr hn)
    rw [geom_sum_mul,div_pow,← pow_mul,← pow_mul,Nat.mul_comm a,Nat.mul_comm b,
      pow_mul,pow_mul,hz.pow_eq_one,one_pow,one_pow,div_one,sub_self]

lemma orthogonal_pair (hz : IsPrimitiveRoot z r) (hr : 0 < r) (x y : Pt) :
    ∑ i ∈ range r, ∑ j ∈ range r,
      ((z^i)^x.1 * (z^j)^x.2) * wave z⁻¹ i j y =
      if red r x = red r y then (r:ℂ)^2 else 0 := by
  calc
    _ = (∑ i ∈ range r, (z^i)^x.1 * ((z⁻¹)^i)^y.1) *
        ∑ j ∈ range r, (z^j)^x.2 * ((z⁻¹)^j)^y.2 := by
      rw [sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      unfold wave
      rw [pow_add,pow_mul,pow_mul]
      ring
    _ = _ := by
      rw [orthogonal hz hr,orthogonal hz hr]
      simp only [red,Prod.mk.injEq]
      by_cases h : x.1 % r = y.1 % r <;> by_cases k : x.2 % r = y.2 % r <;> simp [h,k,sq]

lemma red_mem (r N : ℕ) (hr : 0 < r) (x : Pt) :
    red r x ∈ sol r N ↔ F x.1 x.2 % r = N % r := by
  have h1 := Nat.mod_modEq x.1 r
  have h2 := Nat.mod_modEq x.2 r
  have he : F (x.1 % r) (x.2 % r) % r = F x.1 x.2 % r :=
    (h1.pow 4).add ((h2.mul (h1.add (h2.mul_left 6))).pow 2)
  simp only [mem_sol,red,Nat.ModEq,Nat.mod_lt _ hr,true_and,he]

def spectral (B : Finset Pt) (w : Pt → ℝ) (N r : ℕ) (z : ℂ) (i j : ℕ) :=
  transform B w (z^i) (z^j) * kernel r N z⁻¹ i j

lemma complete (hz : IsPrimitiveRoot z r) (hr : 0 < r) (B : Finset Pt) (w : Pt → ℝ) (N : ℕ) :
    ∑ i ∈ range r, ∑ j ∈ range r, spectral B w N r z i j =
      (r:ℂ)^2 * ↑(∑ x ∈ B, if F x.1 x.2 % r = N % r then w x else (0:ℝ)) := by
  let A := range r ×ˢ range r
  let g := fun t : Pt => fun xy : Pt × Pt =>
    (w xy.1 : ℂ) * (((z^t.1)^xy.1.1 * (z^t.2)^xy.1.2) * wave z⁻¹ t.1 t.2 xy.2)
  calc
    _ = ∑ t ∈ A, ∑ xy ∈ B ×ˢ sol r N, g t xy := by
      rw [sum_product]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [spectral,transform,kernel,sum_mul_sum,sum_product]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_assoc _ _ _
    _ = _ := by
      rw [sum_comm,sum_product,Complex.ofReal_sum,mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have he (y : Pt) (hy : y ∈ sol r N) :
          ∑ t ∈ A, g t (x,y) = (w x:ℂ) * (if red r x = y then (r:ℂ)^2 else 0) := by
        unfold A g
        rw [sum_product]
        dsimp only
        simp_rw [← mul_sum]
        rw [orthogonal_pair hz hr,red_id hy]
      rw [sum_congr rfl he,← mul_sum,sum_ite_eq]
      simp only [red_mem _ _ hr]
      split <;> simp [mul_comm]

def centered (B : Finset Pt) (w : Pt → ℝ) (N r : ℕ) (z : ℂ) (i j : ℕ) :=
  if i = 0 ∧ j = 0 then 0 else spectral B w N r z i j

lemma centered_eq (hz : IsPrimitiveRoot z r) (hr : 0 < r) (B : Finset Pt) (w : Pt → ℝ) (N : ℕ) :
    ∑ i ∈ range r, ∑ j ∈ range r, centered B w N r z i j =
      (r:ℂ)^2 * (discrepancy B w N r : ℂ) := by
  let f := spectral B w N r z
  have he (i j : ℕ) : centered B w N r z i j =
      f i j - (if i = 0 then (if j = 0 then f 0 0 else 0) else 0) := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [centered,f,hi,hj]
  have h0 : f 0 0 = (∑ x ∈ B, (w x:ℂ)) * (sol r N).card := by
    simp [f,spectral,transform,kernel,wave]
  simp_rw [he,sum_sub_distrib]
  rw [show ∑ i ∈ range r, ∑ j ∈ range r,
        (if i = 0 then (if j = 0 then f 0 0 else 0) else 0) = f 0 0 by
        have aux (i : ℕ) : ∑ j ∈ range r, (if i = 0 then (if j = 0 then f 0 0 else 0) else 0) =
            (if i = 0 then f 0 0 else 0) := by by_cases hi : i = 0 <;> simp [hi,hr]
        simp_rw [aux];simp [hr], h0]
  unfold f
  rw [complete hz hr,discrepancy,density,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_natCast]
  push_cast
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_sub,← mul_assoc _ _ (∑ x ∈ B, (w x:ℂ)),mul_div_cancel₀ _ (pow_ne_zero 2 hr'),mul_comm (↑(sol r N).card : ℂ)]

lemma single_term {N i j l : ℕ} {C D : ℝ} (hr : 0 < r)
    (hz : IsPrimitiveRoot z r) (he : z^L = standard r)
    (B : Finset Pt) (w : Pt → ℝ)
    (hd : Majorizes r N D)
    (ht : ‖1-(z^l)^L‖^2 * ‖transform B w (z^i) (z^j)‖ ≤ C)
    (hl : l = i ∨ l = j) (hlt : l < r) (hl0 : 0 < edge r l) :
    ‖centered B w N r z i j‖ ≤ C * D * (r:ℝ)^2 * (l.gcd r:ℝ) / (edge r l:ℝ)^2 := by
  have hn : ¬ (i = 0 ∧ j = 0) := by unfold edge at hl0; omega
  have hker := hd _ hz.inv i j l hl
  have h1 : (edge r l : ℝ) / r ≤ ‖1-(z^l)^L‖ := by
    rw [← pow_mul,mul_comm l,pow_mul,he]
    exact phase_lower hr hlt
  have h2 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2)
    (norm_nonneg _)).trans ht
  rw [div_pow,div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
  rw [centered,ite_eq_right hn,spectral,norm_mul,le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul h2 hker (norm_nonneg _) ((by positivity :
      0 ≤ (edge r l:ℝ)^2 * ‖transform B w (z^i) (z^j)‖).trans h2)).trans_eq (by ring))

lemma completion_bound {W : Plane → ℝ} (hw : ContDiff ℝ ⊤ W) (hs : Supported W) :
    ∃ C : ℝ, 0 < C ∧ ∀ P a b r N : ℕ, 0 < P → 0 < r → r.Coprime L →
      ∀ D : ℝ, 0 ≤ D → Majorizes r N D →
      |discrepancy (box P a b) (sample W P) N r| ≤ 16*C*D*(tau r*logM r 0) := by
  obtain ⟨C,hC,h⟩ := two_axes hw hs
  refine ⟨C,hC,?_⟩
  intro P a b q N hp hq hc D hD hd
  obtain ⟨ζ,hζ,he⟩ := choose_root hq hc
  have hn (i : ℕ) : ‖ζ^i‖ = 1 := by rw [norm_pow,hζ.norm'_eq_one hq.ne',one_pow]
  have ht := tri_both (C:=C*D*(q:ℝ)^2) (by positivity) hq
    (centered (box P a b) (sample W P) N q ζ) (by simp [centered])
    (fun i hi j _ hi' => single_term hq hζ he _ _ hd
      (h P a b hp _ _ (hn i) (hn j) _ (Or.inl rfl)) (Or.inl rfl) hi hi')
    (fun i _ j hj hj' => single_term hq hζ he _ _ hd
      (h P a b hp _ _ (hn i) (hn j) _ (Or.inr rfl)) (Or.inr rfl) hj hj')
  rw [centered_eq hζ hq,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at ht
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (q:ℝ)^2)
  exact ht.trans_eq (by ring)

theorem local_estimates (hp : PrimeBound) {W : Plane → ℝ} (hw : ContDiff ℝ ⊤ W)
    (hs : Supported W) :
    ∃ K : ℝ, 0 < K ∧ ∃ j : ℕ, ∀ P a b r N : ℕ, 0 < P → 0 < r → r.Coprime L →
      LocalEstimate N r (discrepancy (box P a b) (sample W P) N r) (Cost r K j) := by
  obtain ⟨C,hC,h⟩ := completion_bound hw hs
  obtain ⟨j,hj⟩ := full_kernel hp
  refine ⟨16*C,by positivity,j+1,?_⟩
  intro P a b r N hP hr hc
  obtain ⟨m,A,B,c,he,hd,hm⟩ := hj r N hr hc
  have hn := mul_nonneg (mul_nonneg (mass_nn 0 m) (mass_nn 0 A)) (mass_nn 0 B)
  have hh := h P a b r N hP hr hc _ (mul_nonneg (pow_nonneg (tau_nonneg r) j)
    (mul_nonneg (by positivity) hn)) hm
  have hl : 1 ≤ logM r 0 := by
    simp only [logM,pow_zero,pow_one]
    exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hr))
  have ht := tau_nonneg r
  refine ⟨m,A,B,c,he,hd,hh.trans ?_⟩
  unfold Cost
  rw [pow_succ]
  have hsq : logM r 0 ≤ logM r 0 ^ 2 := by nlinarith
  have hmain := mul_le_mul_of_nonneg_left hsq (show 0 ≤
    16*C*(tau r^j*tau r)*Real.sqrt r*r*(mass 0 m * mass 0 A * mass 0 B) from
    mul_nonneg (by positivity) hn)
  exact le_trans (le_of_eq (by ring)) (hmain.trans_eq (by ring))

end SunLow
