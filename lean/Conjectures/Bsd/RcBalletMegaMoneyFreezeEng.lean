import Mathlib
import Conjectures.Bsd.ClosureExportRcBalletMega

open Conjectures.Bsd.RcBalletMega
open Conjectures.Bsd.RcBalletMega.NSA
open Conjectures.Bsd.RcBalletMega.Ballet
open Conjectures.Bsd.RcBalletMega.Assembly
open Conjectures.Bsd.RcBalletMega.Square

open Conjectures.Bsd.RcBalletMega.FreezeMoney
open Conjectures.Bsd.RcBalletMega.SqMoney
open Conjectures.Bsd.RcBalletMega.RampAccounts
open Filter

set_option maxHeartbeats 2300000 in
theorem Conjectures.Bsd.RcBalletMegaMoneyFreezeEng : (
Conjectures.Bsd.RcBalletMega.Targets.MoneyFreezeAndEngSoundness
) := by
  refine ⟨?_,?_,?_⟩
  · intro g V E c x y z hr hz hx hy hclose
    let u := E.seg x y (1/2)
    have bound {r s t A B δ w : ℝ} (hA : 0 < A) (hB : 0 < B) (hd : 0 < δ)
        (hr : |r| ≤ A * |w|) (hs : |s| ≤ B * |w|)
        (ht : |t| ≤ δ / (A+B) * |w⁻¹|) : (r+s)*t ≤ δ := by
      have hu := (abs_add_le r s).trans (add_le_add hr hs)
      rw [← add_mul] at hu
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_mul hu ht (abs_nonneg _) (by positivity)).trans ?_
      by_cases hw : w = 0
      · simpa [hw] using hd.le
      rw [abs_inv]
      exact le_of_eq (by field_simp)
    have near (δ : ℝ) (hd : 0 < δ) : ∀ᶠ n in atTop, |E.D u n - E.D z n| ≤ δ := by
      obtain ⟨A,hA,i,hi⟩ := hr u
      obtain ⟨B,hB,j,hj⟩ := hr z
      obtain ⟨k,hk⟩ := hclose (δ/(A+B)) (by positivity)
      filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j,eventually_ge_atTop k] with n ni nj nk
      exact (E.lip u z n).trans (bound hA hB hd (hi n ni) (hj n nj) (hk n nk))
    have squeeze (δ : ℝ) (hd : 0 < δ) : ∀ᶠ n in atTop,
        c n ≤ E.D x n + 5*δ ∧
        (E.dist (E.proj x) (E.proj y) n - E.dist x y n)^2 ≤ 24*δ := by
      filter_upwards [near δ hd,eventually_atTop.mpr (hx.2 δ hd),
        eventually_atTop.mpr (hy.2 δ hd), eventually_atTop.mpr (hz.2.2 δ hd)] with n h h₁ h₂ h₃
      have h₄ := E.gain x y n
      have h₅ := (abs_le.mp h).1
      dsimp [u] at h₅
      simp only [std,abs_one,mul_one] at h₁ h₂ h₃
      exact ⟨by linarith only [h₁,h₂,h₃,h₄,h₅,
        sq_nonneg (E.dist (E.proj x) (E.proj y) n - E.dist x y n)],
        by linarith only [h₁,h₂,h₃,h₄,h₅]⟩
    have dist (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
        |E.dist (E.proj x) (E.proj y) n - E.dist x y n| ≤ ε := by
      filter_upwards [squeeze (ε^2/24) (by positivity)] with n h
      exact le_of_sq_le_sq (by rw [sq_abs];linarith only [h.2]) hε.le
    refine ⟨⟨hx.1,hx.2,?_⟩,?_,?_⟩
    · intro ε hε
      apply eventually_atTop.mp
      filter_upwards [squeeze (ε/5) (by positivity)] with n h
      simp only [std,abs_one,mul_one]
      linarith only [h.1]
    · intro ε hε
      apply eventually_atTop.mp
      filter_upwards [dist ε hε] with n h
      simp only [std,abs_one,mul_one]
      linarith only [(abs_le.mp h).2]
    · intro ε hε
      apply eventually_atTop.mp
      filter_upwards [dist ε hε] with n h
      simp only [std,abs_one,mul_one]
      linarith only [(abs_le.mp h).1]
  · have approx {a x y : HReal} (h : Leeway a x y) (δ : ℝ) (hd : 0 < δ) :
        ∀ᶠ n in atTop, x n - y n ≤ δ * |a n| := by
      rcases h with h|h
      · exact Eventually.of_forall fun n => (sub_nonpos.mpr (h n)).trans (by positivity)
      · exact eventually_atTop.mpr (h δ hd)
    have close {a x y : HReal} (h : Nearby a x y) (δ : ℝ) (hd : 0 < δ) :
        ∀ᶠ n in atTop, |x n - y n| ≤ δ * |a n| := by
      rcases h with rfl|h
      · exact Eventually.of_forall fun n => by rw [sub_self,abs_zero]; positivity
      · exact eventually_atTop.mpr (h δ hd)
    refine ⟨?_,?_,?_⟩
    · intro a I
      refine ⟨⟨.inl (fun _ => le_rfl),?_⟩,⟨.inl rfl,?_⟩⟩
      · intro x y z t h k
        right
        intro ε he
        apply eventually_atTop.mp
        filter_upwards [approx h (ε/2) (by positivity), approx k (ε/2) (by positivity)] with n hx hz
        simp only [hadd]
        linarith only [hx,hz]
      · intro x y z t h k
        right
        intro ε he
        apply eventually_atTop.mp
        filter_upwards [close h (ε/2) (by positivity), close k (ε/2) (by positivity)] with n hx hz
        simp only [hadd]
        rw [add_sub_add_comm]
        exact (abs_add_le _ _).trans (by linarith only [hx,hz])
    · intro a x y z h k
      right
      intro ε he
      apply eventually_atTop.mp
      filter_upwards [approx h (ε/2) (by positivity), approx k (ε/2) (by positivity)] with n hx hz
      linarith only [hx,hz]
    · intro a x y h
      constructor
      · right
        intro ε he
        apply eventually_atTop.mp
        filter_upwards [close h ε he] with n hn
        exact (abs_le.mp hn).2
      · right
        intro ε he
        apply eventually_atTop.mp
        filter_upwards [close h ε he] with n hn
        linarith only [(abs_le.mp hn).1]
  · intro dp n p q z h
    have H : |stroke dp p q n z - (p-q)^2| ≤ (p-q)^2 / dp.U^65 + 1 :=
      abs_le.mpr ⟨by linarith only [h.lower],by linarith only [h.upper]⟩
    exact ⟨H,by rwa [← h.comm, sub_sq_comm q p]⟩
