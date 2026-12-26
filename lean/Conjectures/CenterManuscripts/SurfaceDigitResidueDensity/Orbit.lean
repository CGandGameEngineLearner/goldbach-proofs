import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Log

/-!
Induction on a reduced word bounds the accumulated logarithmic error by a constant times the
shifted weight divided by T.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}

open Real
def start (D : Data) : Vec := fun i => (D.seed i).natDegree + D.K.natDegree

lemma start_pos {W : ℕ → Prop} (hg : D.Good W) (i : I) : 1 ≤ start D i := by
  have := hg.gap_K;unfold start;omega

lemma upper_step {T : ℤ} {i : I} (hf : (env D T).Good) (hr : Reduced (i::w)) :
    (env D T).v (i::w) i ≤ (D.K.eval T + L1 D T) * oth ((env D T).v w) i := by
  let G := env D T
  have h := (hf.inv (SurfaceCore.reduced_tail hr)).1
  have h1 := oth_ge_one _ h i
  have h2 : |SurfaceDigitLength.lin G.a G.b G.c i| ≤ L1 D T := by
    unfold L1
    have := lin_abs_le G.a G.b G.c i
    unfold G env at this ⊢;dsimp at this ⊢; linarith
  change vieta G.K G.a G.b G.c i (G.v w) i ≤ (G.K + L1 D T) * oth (G.v w) i
  rw [vieta_self,add_mul]
  have h3 := abs_nonneg (SurfaceDigitLength.lin G.a G.b G.c i)
  have h4 := le_mul_of_one_le_right (h3.trans h2) h1
  linarith [h i,le_abs_self (SurfaceDigitLength.lin G.a G.b G.c i)]

lemma log_pow_near {C T p : ℤ} {n : ℕ} (h : Near C T p (T^n)) (hp : 0 < p)
    (ht : 0 < T) (hc : 2*C ≤ T) :
    (T:ℝ) * |log (p:ℝ) - n*log T| ≤ 2*C := by
  simpa only [Int.cast_pow,Real.log_pow] using h.log_le hp (by positivity) ht hc

lemma log_step {C T : ℤ} {i : I} (hf : (env D T).Good) (hr : Reduced (i::w))
    (ht : 0 < T) (hc : 2*C ≤ T)
    (h : Near C T (KS D T) (T^D.K.natDegree) ∧
      Near C T (D.K.eval T + L1 D T) (T^D.K.natDegree)) :
    let p := (env D T).v w
    (T:ℝ) * |log ((env D T).v (i::w) i) - D.K.natDegree * log T -
      log (p (i+1)) - log (p (i+2))| ≤ 2*C := by
  let G := env D T
  let p := G.v w
  have hh : G.k = KS D T := Ks_eq _
  have h0 := (hf.bounds hr).1
  rw [show (env D T).k = KS D T from hh] at h0
  have h1 := upper_step hf hr
  have ho : 0 < oth p i := oth_ge_one _ (hf.inv (SurfaceCore.reduced_tail hr)).1 i
  have hp : 0 < G.v (i::w) i := (hf.inv hr).1 i
  have hb : Near C T (G.v (i::w) i) (T^D.K.natDegree * oth p i) := by
    have hz {x : ℤ} (hx : Near C T x (T^D.K.natDegree)) :
        Near C T (x * oth p i) (T^D.K.natDegree * oth p i) := by
      unfold Near
      rw [← sub_mul,abs_mul,abs_of_pos ho,← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hx ho.le
    have h2 := hz h.1;have h3 := hz h.2
    change KS D T * oth p i ≤ G.v (i::w) i at h0
    change G.v (i::w) i ≤ _ * oth p i at h1
    have h4 (x : ℤ) : T*|x| = |T*x| := by rw [abs_mul,abs_of_pos ht]
    simp only [Near,h4,abs_le] at h2 h3 ⊢
    constructor <;> nlinarith [h2.1,h3.2]
  have he := hb.log_le hp (by positivity) ht hc
  have hd (j : I) : 0 < (p j:ℝ) := Int.cast_pos.mpr ((hf.inv (SurfaceCore.reduced_tail hr)).1 j)
  obtain ⟨h4,h5,h6,_⟩ := sides i
  rw [E.prod p h4 h5 h6,Int.cast_mul,Int.cast_mul,Int.cast_pow,
    log_mul (by positivity) (mul_pos (hd _) (hd _)).ne',log_pow,log_mul (hd _).ne' (hd _).ne'] at he
  dsimp only
  rw [sub_sub,sub_sub]; exact he

lemma err3 {T C a b c d x y : ℝ} (ht : 0 ≤ T) (h : T*|a| ≤ C)
    (h1 : T*|b| ≤ C*(2*x-1)) (h2 : T*|c| ≤ C*(2*y-1)) (he : d = a + b + c) :
    T*|d| ≤ C * (2*(x+y)-1) := by
  rw [he]
  have hh := (abs_add_le (a+b) c).trans (add_le_add_left (abs_add_le a b) _)
  nlinarith [mul_le_mul_of_nonneg_left hh ht]

lemma orbit_log {W : ℕ → Prop} (hg : D.Good W) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ T : ℤ, 0 < T → 2*C ≤ T → (env D T).Good →
      ∀ w : Word, Reduced w → ∀ i : I, (T:ℝ) *
        |log ((env D T).v w i) - ((wt w (start D) i:ℝ)-D.K.natDegree) * log T| ≤
        2*(C:ℝ)*(2*wt w (start D) i - 1) := by
  have hm (i : I) : (D.seed i).Monic := by
    fin_cases i
    · exact hg.α_monic
    · exact hg.β_monic
    · exact hg.γS_monic
  choose B hB hb using fun i => monic_near _ (hm i)
  obtain ⟨A,hA,ha⟩ := Ks_near hg
  let C := max A (univ.sup' univ_nonempty B)
  have hac : A ≤ C := le_max_left _ _
  have hbc (i : I) : B i ≤ C := (le_sup' B (mem_univ i)).trans (le_max_right _ _)
  refine ⟨C,hA.trans hac,?_⟩
  intro T ht hc hf w hw i
  induction w generalizing i with
  | nil =>
    have h0 : 0 < (D.seed i).eval T := (hf.inv hw).1 i
    have hh := log_pow_near ((hb i T ht).mono (hbc i) (by positivity)) h0 ht hc
    have hs : (1:ℝ) ≤ start D i := by exact_mod_cast start_pos hg i
    have hh' : (0:ℝ) ≤ C := by exact_mod_cast hA.trans hac
    have hz : (env D T).v [] i = (D.seed i).eval T := rfl
    rw [hz,wt]
    apply le_trans _ (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2*C)
      (show 1 ≤ 2*(start D i:ℝ)-1 by linarith))
    simpa [start] using hh
  | cons j w ih =>
    by_cases h : i = j
    · subst j
      have h1 := log_step hf hw ht (show 2*A ≤ T by omega) (ha _ ht)
      have h2 : (2:ℝ)*A ≤ 2*(C:ℝ) := by gcongr
      have h3 := SurfaceCore.reduced_tail hw
      rw [change_self,Nat.cast_add]
      apply err3 (by positivity) (le_trans h1 h2) (ih h3 (i+1)) (ih h3 (i+2))
      ring
    rw [E.other _ _ h,change_other _ _ h]
    exact ih (SurfaceCore.reduced_tail hw) i

end
end SDR
