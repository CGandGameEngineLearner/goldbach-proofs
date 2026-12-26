import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Block
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Select

/-!
The normalized linear and constant coefficients stay bounded as the middle words vary. This
permits a single sequence argument for uniform digit selection at each layer.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}

def coef (x : Vec) (w : Word) := wt w (slope x) 1
def mid (x : Vec) (w : Word) := wt w (slope x) 0 + 2*coef x w + 2*wt w (off x) 1
def low (x : Vec) (w : Word) := wt w (off x) 0 + 2*wt w (off x) 1
lemma coef_bounds {x : Vec} (hx : 1 ≤ x 1) (hw : Ends 1 1 w) :
    1 ≤ coef x w ∧ w.length ≤ coef x w ∧
    mid x w ≤ (3 + 2*(x 2+2*x 1))*coef x w ∧ low x w ≤ (3*(x 2+2*x 1))*coef x w := by
  let K := x 2 + 2*x 1
  have h1 (i : I) : 1 ≤ slope x i := by fin_cases i <;> simp [slope] <;> omega
  have h2 (i : I) : off x i ≤ K*slope x i := by
    apply le_trans _ (Nat.le_mul_of_pos_right K (h1 i))
    fin_cases i <;> simp [off,K] <;> omega
  have h3 := wt_mono w K h2
  have h4 (i : I) : wt w (slope x) i ≤ coef x w := by
    cases w with
    | nil => simp [Ends] at hw
    | cons j w =>
      have h := hw.2.1; simp at h;subst j;exact wt_max _ _ _ _
  have h5 (i : I) := (h3 i).trans (Nat.mul_le_mul_left _ (h4 i))
  refine ⟨wt_min w h1 1,?_,?_,?_⟩
  · cases w with
    | nil => simp
    | cons j w =>
      have h := hw.2.1;simp at h;subst j; exact wt_length _ _ h1 _ hw.1
  · unfold mid;unfold K at h5;nlinarith [h4 0,h5 1]
  · unfold low;unfold K at h5;nlinarith [h5 0,h5 1]

lemma preselect (M : ℕ) (hM : 0 < M) (s : ℤ) (d δ lam : ℝ) (hp : 0 < lam) {x : Vec} (hx : 1 ≤ x 1)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {k : ℕ} (w : ℕ → Word)
    (hw : ∀ n, (w n).length = 8*m n + k ∧ Ends 1 1 (w n)) :
    ∃ (φ q : ℕ → ℕ) (t : ℕ → ℤ), Tendsto φ atTop atTop ∧ Tendsto q atTop atTop ∧
      Tendsto (fun n => (t n : ℝ)) atTop atTop ∧
      let u := fun n => lam * ((wt (block (w (φ n)) (q n)) x 0:ℝ) + δ)
      Tendsto (fun n => u n / t n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (M:ℤ) ∣ t n-s ∧ (t n:ℝ) ≤ 240^m (φ n) ∧
        1/8 < (t n:ℝ) - u n * (d+Real.log (t n)) ∧ (t n:ℝ) - u n * (d+Real.log (t n)) < 7/8 := by
  let z (n : ℕ) := (coef x (w n):ℝ)
  let a (n : ℕ) := lam * (2*z n)
  let b (n : ℕ) := (mid x (w n):ℝ)/(2*z n)
  let c (n : ℕ) := ((low x (w n):ℝ)+δ)/(2*z n)
  let K := x 2 + 2*x 1
  have hb (n) := coef_bounds hx (hw n).2
  have hz (n) : 1 ≤ z n := by unfold z;exact_mod_cast (hb n).1
  have ha : Tendsto a atTop atTop := by
    apply Tendsto.const_mul_atTop hp
    apply Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<2)
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.comp hm)
    intro n
    change (m n:ℝ) ≤ (coef x (w n):ℝ)
    exact_mod_cast (show m n ≤ coef x (w n) by have := (hb n).2.1;have := (hw n).1;omega)
  have hB : ∃ C, ∀ n, |b n| ≤ C := by
    refine ⟨(↑(3+2*K:ℕ):ℝ),?_⟩
    intro n
    have h1 : (mid x (w n):ℝ) ≤ (↑(3+2*K:ℕ):ℝ)*z n := by unfold z;exact_mod_cast (hb n).2.2.1
    unfold b;rw [abs_div,abs_of_pos (show 0 < 2*z n by linarith [hz n]),abs_of_nonneg (Nat.cast_nonneg _)]
    apply (div_le_iff₀ (by linarith [hz n])).mpr;linarith [Nat.cast_nonneg (α:=ℝ) (mid x (w n))]
  have hC : ∃ C, ∀ n, |c n| ≤ C := by
    refine ⟨(↑(3*K:ℕ):ℝ)+|δ|,?_⟩
    intro n
    have h1 : (low x (w n):ℝ) ≤ (↑(3*K:ℕ):ℝ)*z n := by unfold z;exact_mod_cast (hb n).2.2.2
    unfold c;rw [abs_div,abs_of_pos (show 0 < 2*z n by linarith [hz n])]
    apply (div_le_iff₀ (by linarith [hz n])).mpr
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith [hz n,abs_nonneg δ,Nat.cast_nonneg (α:=ℝ) (low x (w n))]
  obtain ⟨C,hC'⟩ := wt_rate (slope x) k
  have hu : ∀ᶠ n in atTop, a n ≤ 56^m n := by
    filter_upwards [hm.eventually (exp_smaller (lam * (2*C)) (a:=55) (b:=56) (by norm_num) (by norm_num)),
      hm.eventually (eventually_ge_atTop 1)] with n hn hn1
    have hc : z n ≤ (C:ℝ)*55^m n := by unfold z coef;exact_mod_cast hC' _ _ (hw n).1 1
    unfold a
    apply le_trans _ hn.le
    calc
      _ ≤ lam * (2*((C:ℝ)*55^m n)) := by gcongr
      _ = lam * (2*C) * 1 * 55^m n := by ring
      _ ≤ _ := by gcongr;exact_mod_cast hn1
  have he (n q : ℕ) : amount (a n) (b n) (c n) q =
      lam * ((wt (block (w n) q) x 0:ℝ)+δ) := by
    rw [show wt (block (w n) q) x 0 = 2*coef x (w n)*q^2+mid x (w n)*q+low x (w n) from
      wblock x q (hw n).2]
    have h1 : z n ≠ 0 := by linarith [hz n]
    unfold amount a b c
    push_cast
    change _ = lam * (2*z n* _ + _ + _ + δ)
    field_simp;ring
  obtain ⟨φ,q,t,hφ,hq,ht,h1⟩ := selection M hM s d ha hB hC hm hu
  exact ⟨φ,q,t,hφ,hq,ht,by simpa only [he] using h1⟩

end
end SDR
