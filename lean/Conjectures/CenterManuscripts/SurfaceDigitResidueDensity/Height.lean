import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Shear

/-!
Combine the orbit and shear estimates, then compare the parameter substitution with its
leading term.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}

open Real
variable {X : Aux D} {W : ℕ → Prop}

def offset (X : Aux D) : ℝ := (X.d:ℝ) - D.cX.natDegree - D.K.natDegree

lemma log_z (hg : D.Good W) (hL : LiftHyp D) (hb : SIO.Budget D X) (e : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℤ in atTop, Big D X T → (env D T).Good →
      ∀ w : Word, Reduced w → w.head? = some 0 → ∀ p, link X T e w p →
      (T:ℝ)*|log (p 2) - ((wt w (start D) 0:ℝ) + offset X) * log T| ≤
        C * ((wt w (start D) 0:ℝ)+1) := by
  obtain ⟨A,hA,ha⟩ := orbit_log hg
  obtain ⟨B,hB,hb'⟩ := monic_near D.cX (by rw [hL.cX_eq]; exact hg.S_monic.mul hL.FX_monic)
  obtain ⟨C,T₀,hC,hc⟩ := shear_near hg hb e
  refine ⟨4*(A:ℝ)+2*B+2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*A),eventually_ge_atTop (2*B),
    eventually_ge_atTop (2*C),eventually_ge_atTop T₀] with T ha1 hb1 hc1 hT
  intro hbig hf w hr hw p hl
  obtain _|⟨i,w⟩ := w
  · contradiction
  simp at hw;subst i
  have ht : 0 < T := by have := hbig.T2;omega
  have hx := hbig.pX;have hy := hbig.pY;have hw := hbig.pZ
  have hz : 0 < p 2 := (core_at hg X hbig e _ hr _ _ _ hl.1 hl.2.1 hl.2.2).2.2.1
  have hu : 0 < orbAt D (0::w) T 0 := (hf.inv hr).1 0
  have hor := ha T ht ha1 hf _ hr 0
  have hcx := log_pow_near (hb' T ht) hx ht hb1
  have h0 := hc T hT hbig hf w hr p hl
  simp only [SIO.pden, Polynomial.eval_mul] at h0
  have hsh := h0.log_le (by positivity) (by positivity) ht hc1
  simp only [Int.cast_mul,Int.cast_pow] at hsh
  repeat rw [log_mul (by positivity) (by positivity)] at hsh
  rw [log_pow] at hsh
  have he : (env D T).v (0::w) 0 = orbAt D (0::w) T 0 := rfl
  rw [he] at hor
  have hab (a : ℝ) : (T:ℝ)*|a| = |(T:ℝ)*a| := by rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<T)]
  simp only [hab,abs_le] at hor hcx hsh ⊢
  unfold offset
  have hn : (0:ℝ) ≤ wt (0::w) (start D) 0 := by positivity
  have hn1 : (0:ℝ) ≤ A := by positivity
  have hn2 : (0:ℝ) ≤ B := by positivity
  have hn3 : (0:ℝ) ≤ C := by positivity
  constructor <;> nlinarith [hor.1,hor.2,hcx.1,hcx.2,hsh.1,hsh.2]

lemma tv_err (C A b e : ℕ) (hC : 1 ≤ C) (hA : 1 ≤ A) (t : ℤ) (ht : 1 ≤ t) :
    t ≤ Tv C A e b t ∧
    (t:ℝ) * |log (Tv C A e b t) - (log C + 2*A*log t)| ≤ b + (A:ℝ)*(1+e) := by
  let r := 1+(e:ℤ)+t^2
  let V := (C:ℤ)*r^A
  have ht' : 0 < t := ht
  have h1 : t ≤ r := by unfold r; nlinarith
  have h2 : t ≤ V := by
    apply h1.trans
    have h3 : 1 ≤ r := ht.trans h1
    exact (le_self_pow₀ h3 (by omega : A ≠ 0)).trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hC))
  have h3 : 0 < V := by omega
  have h4 : 0 < r := by omega
  have h5 : Tv C A e b t = b+V := rfl
  have h6 : t ≤ Tv C A e b t := by omega
  have h7 : (0:ℝ) < V := by positivity
  have h8 : (0:ℝ) < t := by positivity
  have h9 : (0:ℝ) < r := by positivity
  have h10 : (0:ℝ) < Tv C A e b t := by exact_mod_cast ht'.trans_le h6
  refine ⟨h6,?_⟩
  have aux (x y a : ℝ) (hy : 0 < y) (hty : t ≤ y) (ha : 0 ≤ a) (he : x = y+a) :
      0 ≤ log x - log y ∧ (t:ℝ) * (log x-log y) ≤ a := by
    have hx : 0 < x := by linarith
    have h := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne',le_sub_iff_add_le,le_div_iff₀ hy] at h
    have hl := sub_nonneg.mpr (log_le_log hy (show y ≤ x by linarith))
    exact ⟨hl,by nlinarith⟩
  have h11 := aux (Tv C A e b t) V b h7 (by exact_mod_cast h2) (by positivity) (by rw [h5];push_cast;ring)
  have h12 := aux r ((t:ℝ)^2) (1+e) (by positivity) (by exact_mod_cast (show t ≤ t^2 by nlinarith))
    (by positivity) (by unfold r;push_cast;ring)
  rw [log_pow] at h12
  norm_num only [Nat.cast_ofNat] at h12
  have hv : log (V:ℝ) = log C + A*log r := by
    simp only [V,Int.cast_mul,Int.cast_natCast,Int.cast_pow]
    rw [log_mul (by positivity) (by positivity),log_pow]
  have he : log (Tv C A e b t) - (log C + 2*A*log t) =
      log (Tv C A e b t) - log V + (A:ℝ)*(log r - 2*log t) := by rw [hv];ring
  rw [he,abs_of_nonneg (add_nonneg h11.1 (mul_nonneg (by positivity) h12.1)),mul_add]
  apply add_le_add h11.2
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h12.2 (by positivity)

end
end SDR
