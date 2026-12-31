import ResearchSupport.DeltaGln.DeltaModes
import ResearchSupport.DeltaGln.DeltaBudget
import ResearchSupport.DeltaGln.AngleBounds
import ResearchSupport.DeltaGln.GParent

/-! From a uniform bound for positive-degree moments to all four frozen goals. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
namespace GoldbachGL

theorem ap_primeLog_bound (h a : ℕ) {y n : ℕ} (hy : y ≤ n) :
    |ap primeLog h a y| ≤ (n:ℝ) * Real.log n := by
  have sub : (Icc 1 y).filter (fun p => p % h = a) ⊆ Icc 1 n := by
    intro p hp
    have hi := mem_Icc.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨hi.1,hi.2.trans hy⟩
  unfold ap
  rw [abs_of_nonneg (sum_nonneg (fun p _ => primeLog_nonneg p))]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => primeLog_nonneg p)).trans ?_
  calc
    _ ≤ ∑ _p ∈ Icc 1 n, Real.log n := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp,hpn⟩ := mem_Icc.mp hp
      unfold primeLog
      split
      · exact Real.log_le_log (by exact_mod_cast hp : 0 < (p:ℝ)) (by exact_mod_cast hpn)
      · exact Real.log_natCast_nonneg _
    _ = _ := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

theorem Modes.weigh {θ : ℕ → ℝ} (hθ : SignAngles θ) {M h a y : ℕ} {B : ℝ}
    (hm : Modes θ M h a y B) (hB : 0 ≤ B) (hM : 2 ≤ M) :
    |ap w h a y| ≤ signCost M B |ap primeLog h a y| := by
  obtain ⟨c,d,hcd,hc₀,hc₂,hd₀,hd₂,hf⟩ := sign_cos_bounds M hM
  have hc := hm.polynomial hB hM c (fun i hi => (hcd i hi).1) hc₀ hc₂
  have hd := hm.polynomial hB hM d (fun i hi => (hcd i hi).2) hd₀ hd₂
  have hlim := hθ.sandwich (M:=M) c d (fun p =>
    hf (θ p) (hθ.nonneg p) (hθ.le_pi p)) h a y
  exact abs_le.mpr ⟨(abs_le.mp hc).1.trans hlim.1,hlim.2.trans (abs_le.mp hd).2⟩

def UniformModes (θ : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ h ∈ J n,
    ∀ a < h, Nat.Coprime a h → ∀ y ≤ n, Modes θ (degreeCut n) h a y (modeCost C n)

theorem input_of_modes {θ : ℕ → ℝ} (hθ : SignAngles θ) (h : UniformModes θ) : AnalyticInput := by
  obtain ⟨C,hC,H⟩ := h
  filter_upwards [signCost_eventually hC,degreeCut_eventually,H] with n hb hM hm
  intro q hq a ha hcop y hy
  have hw := Modes.weigh hθ (hm q hq a ha hcop y hy) (modeCost_nonneg hC n) hM
  exact hw.trans ((signCost_mono _ (ap_primeLog_bound q a hy)).trans hb)

theorem four_of_modes {θ : ℕ → ℝ} (hθ : SignAngles θ) (h : UniformModes θ) :
    TH8009 ∧ TH8007 ∧ TH8008 ∧ Parent :=
  four_tasks (input_of_modes hθ h)

end GoldbachGL
