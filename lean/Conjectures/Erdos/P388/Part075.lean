import Conjectures.Erdos.P388.Part000
import Conjectures.Erdos.P388.Part057
import Conjectures.Erdos.P388.Part073

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.DetectFixedSum
section FileDetectFixedSum
section
namespace Consecutive.Detect

open Polynomial Finset Consecutive.Elim

variable {F : Type*} [Field F] {m D n k : ℕ}

@[simp] theorem shiftX_shiftX (a b : F) (B : Polynomial F[X]) :
    shiftX a (shiftX b B) = shiftX (a+b) B := by
  apply Polynomial.ext
  intro j
  rw [coeff_shiftX, coeff_shiftX, coeff_shiftX, taylor_taylor]

@[simp] theorem shiftX_map_C (a : F) (P : F[X]) :
    shiftX a (P.map C) = P.map C := by
  apply Polynomial.ext
  intro j
  rw [coeff_shiftX, coeff_map, taylor_C]

theorem monic_pad {p : F[X]} (hp : p.Monic) (hdeg : p.natDegree ≤ m) :
    ∃ V : F[X], V.natDegree ≤ m-1 ∧ (m = 0 → V = 0) ∧
      X ^ m + V = p * X ^ (m - p.natDegree) := by
  let f := p * X ^ (m-p.natDegree)
  have hf : f.natDegree = m := by
    rw [show f = _ from rfl, natDegree_mul_X_pow _ hp.ne_zero, Nat.add_sub_of_le hdeg]
  have hmono : f.Monic := hp.mul (monic_X_pow _)
  have hc (i : ℕ) (hi : m ≤ i) : (f - X^m).coeff i = 0 := by
    rw [coeff_sub, coeff_X_pow]
    rcases hi.eq_or_lt with rfl|hlt
    · simp only [ite_true]
      exact sub_eq_zero.mpr (hf ▸ hmono.coeff_natDegree)
    · simp [hlt.ne', coeff_eq_zero_of_natDegree_lt (hf.trans_lt hlt)]
  exact ⟨f-X^m, natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => hc i (by omega)),
    fun hm => Polynomial.ext fun i => by rw [hc i (by omega), coeff_zero], add_sub_cancel ..⟩

theorem transport_elimination {B : Polynomial F[X]} {PX PY : F[X]} {Q : Fin (m+1) → F[X]}
    (heq : C PX * PY.map C = ∑ j, C (Q j) * shiftX (j.val : F) B) (a : F) :
    C (taylor a PX) * PY.map C = ∑ j, C (taylor a (Q j)) * shiftX (a + j.val) B := by
  have h := congrArg (shiftX a) heq
  have hmul (p : F[X]) (q : Polynomial F[X]) :
      shiftX a (C p * q) = C (taylor a p) * shiftX a q := by
    rw [shiftX, Polynomial.map_mul, map_C]; rfl
  have hsum (p : Fin (m+1) → Polynomial F[X]) :
      shiftX a (∑ j, p j) = ∑ j, shiftX a (p j) := Polynomial.map_sum _ _ _
  simpa only [hsum, hmul, shiftX_map_C, shiftX_shiftX] using h

theorem aggregate_shift {ι : Type*} [Fintype ι] (B : Polynomial F[X]) (g : ι → Fin n)
    (R : ι → F[X]) (hd : ∀ i, (R i).natDegree ≤ D) (d : ℕ) :
    ∃ W : Fin n → F[X], (∀ j, (W j).natDegree ≤ D) ∧
      (∑ i, C (R i) * X^d * shiftX ((g i).val : F) B) =
        ∑ j, C (W j) * X^d * shiftX (j.val : F) B := by
  refine ⟨fun j => ∑ i ∈ univ with g i = j, R i,
    fun j => natDegree_sum_le_of_forall_le _ _ (fun i _ => hd i), ?_⟩
  rw [← Finset.sum_fiberwise univ g]
  apply sum_congr rfl
  intro j _
  rw [map_sum, sum_mul, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem fixed_sum (B : Polynomial F[X]) (hB : B ≠ 0)
    (hX : ∀ j, (B.coeff j).natDegree ≤ D) (hY : B.natDegree ≤ m)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : F)))
    (hk : 0 < k) (hinj : Function.Injective (fun i : Fin k => (i.val : F)))
    (hn : (m+1)*D + k ≤ n) (t : F[X]) (ht : t.natDegree ≤ n) :
    ∃ VX VY : F[X], ∃ d : ℕ, ∃ R : Fin (k+m) → F[X],
      VX.natDegree ≤ n-k ∧ VY.natDegree ≤ m-1 ∧ (m = 0 → VY = 0) ∧ d ≤ m ∧
      (∀ j, (R j).natDegree ≤ n+k + m*D) ∧
      C (t+VX) * (X^m + VY).map C =
        ∑ j, C (R j) * X^d * shiftX (j.val : F) B := by
  obtain ⟨PX,PY,Q,hPX,hPY,hdx,hdy,hQ,heq⟩ := fixed B hB hX hY hchar
  obtain ⟨u,hu,hdet⟩ := laurent hk (m := PX.natDegree) (by omega) ht hinj
  let VX := (∑ i, u i * taylor (i.val : F) PX) - t
  have hex : t + VX = ∑ i, u i * taylor (i.val : F) PX := add_sub_cancel ..
  obtain ⟨VY,hy,hy0,hey⟩ := monic_pad hPY hdy
  let d := m - PY.natDegree
  let g (a : Fin k × Fin (m+1)) : Fin (k+m) := ⟨a.1.val + a.2.val, by omega⟩
  let W (a : Fin k × Fin (m+1)) := u a.1 * taylor (a.1.val : F) (Q a.2)
  have hW (a : Fin k × Fin (m+1)) : (W a).natDegree ≤ n+k + m*D :=
    natDegree_mul_le_of_le (hu _) ((natDegree_taylor ..).le.trans (hQ _))
  obtain ⟨R,hR,hag⟩ := aggregate_shift B g W hW d
  refine ⟨VX,VY,d,R,hdet PX hPX rfl,hy,hy0,Nat.sub_le ..,hR,?_⟩
  rw [hex, hey, Polynomial.map_mul, Polynomial.map_pow, map_X, map_sum, sum_mul,
    ← hag, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  have hi := transport_elimination heq (i.val : F)
  calc
    _ = C (u i) * X^d * (C (taylor (i.val : F) PX) * PY.map C) := by
      rw [map_mul]
      dsimp [d]
      ring
    _ = _ := by
      rw [hi, Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp only [g,W]
      rw [Nat.cast_add, map_mul]
      ring

end Consecutive.Detect
end
end FileDetectFixedSum

-- Runs.DetectFixedHeight
section FileDetectFixedHeight
section
namespace Consecutive.Detect

open Real Consecutive.Ratio

variable {x X y n k h a b : ℕ}

theorem P_eq_factorial_binom (x n : ℕ) :
    P x n = n.factorial * binom x n := by rw [factorial_mul_binom, P_eq_ascFactorial]

theorem log_binom (x n : ℕ) :
    log (binom x n) = log (P x n) - log n.factorial := by
  rw [P_eq_factorial_binom, log_nat_mul (Nat.factorial_pos _) (binom_pos ..)]
  ring

theorem log_strip (ha : 0 < a) (hb : 0 < b) :
    log a - log b ≤ log (strip a b) ∧ log (strip a b) ≤ log a := by
  have hm := log_nat_mul (strip_pos ha b) (Nat.gcd_pos_of_pos_left b ha)
  rw [strip_mul] at hm
  have hu := log_mono_nat (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b))
  exact ⟨by linarith, by linarith [log_nat_nonneg (a.gcd b)]⟩

theorem log_binom_lower (x n : ℕ) :
    n * (log x - log n) ≤ log (binom x n) := by
  rw [log_binom]
  have hf := log_mono_nat (Nat.factorial_le_pow n)
  rw [log_nat_pow] at hf
  have hp := mul_le_mul_of_nonneg_left (log_mono_nat (Nat.le_succ x)) (Nat.cast_nonneg (α := ℝ) n)
  linarith [le_log_P x n]

theorem log_binom_upper (x n : ℕ) :
    log (binom x n) ≤ n * (log ↑(x+n) - log n + 1) := by
  rw [log_binom]
  linarith [log_P_le x n, log_factorial_lower n]

theorem log_D (hk : 0 < k) (hx : k ≤ x) (hb : 0 < b) :
    let D := strip (binom x k) b
    k * (log x - log k) - log b ≤ log D ∧
      log D ≤ k * (log x - log k + 2) := by
  have hr := log_strip (binom_pos x k) hb
  refine ⟨(sub_le_sub_right ?_ _).trans hr.1, hr.2.trans ((log_binom_upper ..).trans ?_)⟩
  · exact log_binom_lower x k
  · have hl := log_mono_nat (show x+k ≤ 2*x by omega)
    rw [log_nat_mul (by omega) (by omega), Nat.cast_ofNat] at hl
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem log_binomCore_lower {A : ℕ} (hA : 0 < A) (hk : 0 < k)
    (hn : n ≤ A * k) (hh : 2 * h ≤ n) :
    ((n:ℝ)-2*h) * (log x - log k) - n * (log A + 14) ≤ log (binomCore x n h) := by
  have hr := (log_strip (binom_pos (x+h) (n-2*h)) (Nat.pow_pos (Nat.lcmUpto_pos n) (n:=2))).1
  rw [log_nat_pow, Nat.cast_ofNat] at hr
  apply le_trans _ hr
  have hq := log_mono_nat (show n-2*h ≤ A*k by omega)
  rw [log_nat_mul hA hk] at hq
  have hh' : 0 ≤ (n:ℝ) - 2*h := sub_nonneg.mpr (by exact_mod_cast hh)
  have hm := mul_le_mul_of_nonneg_left
    (show log x - (log A + log k) ≤ log ↑(x+h) - log ↑(n-2*h) by
       linarith [log_mono_nat (Nat.le_add_right x h)]) hh'
  have hl := log_binom_lower (x+h) (n-2*h)
  rw [Nat.cast_sub hh, Nat.cast_mul, Nat.cast_ofNat] at hl
  rw [Nat.cast_sub hh, Nat.cast_mul, Nat.cast_ofNat] at hm
  have hL := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) n)
  rw [Chebyshev.psi_eq_log_lcmUpto] at hL
  have h₄ := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4))
    (Nat.cast_nonneg (α:=ℝ) n)
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (log_nat_nonneg A)]

theorem log_binom_target_upper {A : ℕ} (hk : 0 < k) (hx : k ≤ x)
    (hn : k ≤ n) (hn' : n ≤ A * k) (hX : X ≤ x+n) :
    log (binom X n) ≤ n * (log x - log k + (log ↑(2*A+1) + 1)) := by
  apply (log_binom_upper ..).trans
  have hx' := Nat.mul_le_mul_left A hx
  have h₁ : X+n ≤ (2*A+1)*x := by nlinarith
  have hs := log_mono_nat h₁
  rw [log_nat_mul (by omega) (by omega)] at hs
  exact mul_le_mul_of_nonneg_left (by linarith [log_mono_nat hn]) (Nat.cast_nonneg _)

theorem normalized_target_and_core {A d B m : ℕ} (hA : 0 < A)
    (hd : 0 < d) (hB : 0 < B) (hy : 0 < y) (hk : 0 < k) (hx : k ≤ x)
    (hn : k ≤ n) (hn' : n ≤ A*k) (hh : 2*h ≤ n)
    (hX₁ : X ≤ x+h) (hX₂ : x ≤ X+h) :
    let t := B * binom X n * y^m
    let c := binomCore x n h * y^m
    let g := log x - log k
    let τM := n*g + m*log y
    d * c ∣ d * t ∧ 0 < t ∧ 0 < c ∧
      log t ≤ τM + log B + n*(log ↑(2*A+1)+1) ∧
      log d + τM - 2*h*g - n*(log A+14) ≤ log ↑(d*c) := by
  have ht := Nat.mul_pos (Nat.mul_pos hB (binom_pos X n)) (Nat.pow_pos hy (n:=m))
  have hc := Nat.mul_pos (binomCore_pos x n h) (Nat.pow_pos hy (n:=m))
  refine ⟨binomCore_target hh hX₁ hX₂ d y m B, ht, hc, ?_, ?_⟩
  · rw [log_nat_mul (Nat.mul_pos hB (binom_pos ..)) (Nat.pow_pos hy),
      log_nat_mul hB (binom_pos ..), log_nat_pow]
    linarith [log_binom_target_upper hk hx hn hn' (by omega : X ≤ x+n)]
  · rw [log_nat_mul hd hc, log_nat_mul (binomCore_pos ..) (Nat.pow_pos hy), log_nat_pow]
    linarith [log_binomCore_lower (x:=x) hA hk hn' hh]

theorem ratio_to_binom (a b x y k l : ℕ) (eq : a * P x k = b * P y l) :
    binom x k ∣ b * P y l := by
  rw [← eq, P_eq_factorial_binom]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem normalized_centers {B z : ℕ} (hB : 0 < B) (hz : 0 < z)
    (hx : 3*k+1 ≤ x) (h : binom x k ∣ b*z) :
    let D := strip (binom x k) b
    let L := (4*k+1).lcmUpto ^ 2
    0 < D ∧ ∃ S > 0, L * z = D * S ∧
      ∀ X : ℕ, X ≤ x+k → x ≤ X+k →
        ∃ R > 0, L * (B * binom (X-(2*k+1)) (4*k+1)) = D * R := by
  dsimp only
  have hL := Nat.pow_pos (Nat.lcmUpto_pos (4*k+1)) (n:=2)
  obtain ⟨_,hd⟩ := normalized_center_both (X:=x) (by omega) (by omega) (by omega) h B
  obtain ⟨S,hs⟩ := hd
  refine ⟨strip_pos (binom_pos ..) _, S, Nat.pos_of_mul_pos_left (hs ▸ Nat.mul_pos hL hz), hs, ?_⟩
  intro X hX hX'
  obtain ⟨R,hr⟩ := (normalized_center_both hX hX' (by omega) h B).1
  exact ⟨R, Nat.pos_of_mul_pos_left (hr ▸ Nat.mul_pos hL (Nat.mul_pos hB (binom_pos ..))), hr⟩

end Consecutive.Detect
end
end FileDetectFixedHeight
