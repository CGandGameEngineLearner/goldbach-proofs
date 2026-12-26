import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Phase

/-!
Take a pointwise limit on the circle before choosing the displacement j. Density of this
single limiting sequence suffices even when all lower order differences drift.
-/

namespace SDR
noncomputable section
open Filter Topology Finset

lemma del_lim {f : ℕ → ℕ → Tor} {g : ℕ → Tor} (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 (g j)))
    (k j : ℕ) : Tendsto (fun n => del^[k] (f n) j) atTop (𝓝 (del^[k] g j)) := by
  induction k generalizing j with
  | zero => exact h j
  | succ k ih =>
    simp only [del_comm]
    exact (ih (j+1)).sub (ih j)

lemma del_shift (a M : ℝ) (u : ℕ → ℝ) (k j : ℕ) :
    del^[k+1] (fun l => (((u l-a)/M:ℝ):Tor)) j = ↑(del^[k+1] u j / M) := by
  induction k generalizing j with
  | zero =>
    change (((u (j+1)-a)/M:ℝ):Tor) - ↑((u j-a)/M) = ↑((u (j+1)-u j)/M)
    rw [← AddCircle.coe_sub,← sub_div,sub_sub_sub_cancel_right]
  | succ k ih =>
    rw [del_comm (k+1),del_comm (k+1) u]
    simp only [del,ih,← AddCircle.coe_sub,← sub_div]

def Close (M : ℕ) (a : ℤ) (r : ℝ) := ∃ t : ℤ, (M:ℤ) ∣ t-a ∧ 1/4 < (t:ℝ)-r ∧ (t:ℝ)-r < 3/4

lemma frequently_close (M : ℕ) (hM : 0 < M) (a : ℤ) (r : ℕ → ℕ → ℝ)
    {k : ℕ} {x : ℝ} (hx : Irrational x)
    (h : ∀ j, Tendsto (fun n => del^[k+1] (r n) j) atTop (𝓝 x)) :
    ∃ j, ∃ᶠ n in atTop, Close M a (r n j) := by
  let f (n j : ℕ) : Tor := ↑((r n j - ((a:ℝ)-1/2))/(M:ℝ))
  obtain ⟨g,φ,hφ,hg⟩ := CompactSpace.tendsto_subseq f
  have hm : (0:ℝ) < M := by positivity
  have h1 (j : ℕ) : del^[k+1] g j = ↑(x/(M:ℝ)) := by
    have hc : Continuous (fun y : ℝ => (y:Tor)) := AddCircle.continuous_mk' _
    have hh := ((hc.tendsto _).comp ((h j).div_const (M:ℝ))).comp hφ.tendsto_atTop
    have h2 := del_lim (f:=f ∘ φ) (tendsto_pi_nhds.mp hg) (k+1) j
    apply tendsto_nhds_unique h2
    simpa only [Function.comp_def,f,del_shift] using hh
  have h2 : Free (↑(x/(M:ℝ)):Tor) := by
    intro n hn hh
    rw [← AddCircle.coe_nsmul,AddCircle.coe_eq_zero_iff] at hh
    obtain ⟨z,hz⟩ := hh
    exact ((hx.div_natCast hM.ne').natCast_mul hn.ne').ne_int z
      (by simpa [nsmul_eq_mul,zsmul_eq_mul] using hz.symm)
  let U := (fun y : ℝ => (y:Tor)) '' Set.Ioo (-(1/(4*M:ℝ))) (1/(4*M:ℝ))
  have ho : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨j,hj⟩ := hits h1 h2 (ho.mem_nhds ⟨0,⟨by simp;positivity,by positivity⟩,by simp⟩)
  refine ⟨j,?_⟩
  intro hn
  obtain ⟨i,hi,hni⟩ := ((tendsto_pi_nhds.mp hg j |>.eventually (ho.mem_nhds hj)).and
    (hφ.tendsto_atTop.eventually hn)).exists
  apply hni
  obtain ⟨y,⟨hl,hu⟩,hy⟩ := hi
  change (y:Tor) = ↑((r (φ i) j - ((a:ℝ)-1/2))/(M:ℝ)) at hy
  have hh := sub_eq_zero.mpr hy.symm
  rw [← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff] at hh
  obtain ⟨z,hz⟩ := hh
  rw [zsmul_eq_mul,mul_one] at hz
  have hh' := (div_eq_iff hm.ne').mp (show (r (φ i) j - ((a:ℝ)-1/2))/M = z+y by linarith)
  have h3 := (lt_div_iff₀ (by positivity : 0 < (4:ℝ)*M)).mp hu
  have h4 := (lt_div_iff₀ (by positivity : 0 < (4:ℝ)*M)).mp (neg_lt.mp hl)
  refine ⟨a+M*z,by simp,?_⟩
  push_cast; constructor <;> linarith

end
end SDR
