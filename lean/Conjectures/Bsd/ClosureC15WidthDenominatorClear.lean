import Mathlib
import Conjectures.Goldbach.BsdClosureExportTowerV2

namespace QuickWD

open Conjectures.Bsd.SeedEcTower Filter
open scoped Quaternion

variable {ι κ : Type} {c : ι → Color} {d : κ → Color} {g : Prop}

theorem denom_sum_mem (K : QSubring) (D : Submonoid ℕ) {x y : ℍ}
    (hx : ∃ n ∈ D, n • x ∈ K) (hy : ∃ n ∈ D, n • y ∈ K) : ∃ n ∈ D, n • (x + y) ∈ K := by
  obtain ⟨m,hm,hx⟩ := hx
  obtain ⟨n,hn,hy⟩ := hy
  refine ⟨m*n, mul_mem hm hn, ?_⟩
  rw [smul_add]
  refine add_mem ?_ ?_
  · rw [mul_comm, mul_smul]; exact nsmul_mem hx _
  · rw [mul_smul]; exact nsmul_mem hy _

def denom (K : QSubring) (D : Submonoid ℕ) : QSubring :=
  { carrier := {x | ∃ n ∈ D, n • x ∈ K},
    zero_mem' := ⟨1, one_mem _, by simp⟩,
    one_mem' := ⟨1, one_mem _, by simp⟩, add_mem' := fun hx hy => denom_sum_mem K D hx hy,
    neg_mem' := by
      rintro x ⟨n,hn,hx⟩
      exact ⟨n,hn,by rw [smul_neg]; exact neg_mem hx⟩,
    star_mem' := by
      rintro x ⟨n,hn,hx⟩
      exact ⟨n,hn,by rw [← star_nsmul]; exact star_mem hx⟩,
    mul_mem' := by
      rintro x y ⟨m,hm,hx⟩ ⟨n,hn,hy⟩
      refine ⟨m*n, mul_mem hm hn, ?_⟩
      rw [mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
      exact mul_mem hx hy }

theorem le_denom (K : QSubring) (D : Submonoid ℕ) : K ≤ denom K D :=
  fun _ hx => ⟨1,one_mem _,by rwa [one_smul]⟩

theorem common_denom {D : Submonoid ℕ} {α : Type*} (s : Finset α) (x : α → ℍ) (K : α → QSubring)
    (h : ∀ i ∈ s, x i ∈ denom (K i) D) : ∃ n ∈ D, ∀ i ∈ s, n • x i ∈ K i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_mem _,by simp⟩
  | insert i s hi ih =>
      obtain ⟨m,hm,hx⟩ := h i (Finset.mem_insert_self ..)
      obtain ⟨n,hn,hx'⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
      refine ⟨m*n,mul_mem hm hn, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [mul_comm,mul_smul]; exact nsmul_mem hx _
      · rw [mul_smul]; exact nsmul_mem (hx' j hj) _

theorem ratCast_mem_denom {D : Submonoid ℕ} (K : QSubring) (q : ℚ) (hq : q.den ∈ D) :
    (q : ℍ) ∈ denom K D := by
  refine ⟨q.den,hq,?_⟩
  have : q.den • (q:ℍ) = q.num := by
    simpa only [nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast]
      using congrArg (fun r : ℚ => (r:ℍ)) (Rat.den_mul_eq_num q)
  rw [this]
  exact intCast_mem _ _

theorem qRat_subset_denom (K : QSubring) :
    (qRat : Set ℍ) ⊆ denom K (nonZeroDivisors ℕ) := by
  intro x hx
  obtain ⟨q,rfl⟩ := mem_qRat.mp hx
  exact ratCast_mem_denom _ q (mem_nonZeroDivisors_iff_ne_zero.mpr q.den_ne_zero)

theorem qRatI_subset_denom :
    (qRatI : Set ℍ) ⊆ denom qIntI (nonZeroDivisors ℕ) := by
  intro x hx
  obtain ⟨a,b,rfl⟩ := mem_qRatI.mp hx
  exact add_mem (qRat_subset_denom _ (mem_qRat.mpr ⟨_,rfl⟩))
    (mul_mem (qRat_subset_denom _ (mem_qRat.mpr ⟨_,rfl⟩)) (le_denom _ _ qi_mem_qIntI))

theorem coeff_subset_denom (a : Color) :
    (a.coeff : Set ℍ) ⊆ denom (Color.intCoeff True a) (nonZeroDivisors ℕ) := by
  cases a
  · exact qRat_subset_denom _
  · rw [Color.intCoeff_true_M]
    exact qRatI_subset_denom

theorem clear_denom {D : Submonoid ℕ} {C : Type} {K : C → QSubring} {c : ι → C} {d : κ → C}
    {A : QMat ι κ}
    (h : A.Graded (fun a => denom (K a) D) c d) :
    ∃ n ∈ D, (n • A).Graded K c d := by
  obtain ⟨s,t,hst⟩ := A.isFinite
  obtain ⟨n,hn,he⟩ := common_denom (D := D) (s ×ˢ t)
    (fun ij => A ij.1 ij.2) (fun ij => K (c ij.1)) (fun _ _ => h.mem _ _)
  refine ⟨n,hn,(h.nsmul n).color,fun i j => ?_⟩
  by_cases hz : A i j = 0
  · simp [hz]
  · simpa using he (i,j) (Finset.mem_product.mpr (hst hz))

theorem eventually_clear {C : Type} {K : C → QSubring} {c : ι → C} {d : κ → C}
    {A : QMat ι κ}
    (h : A.Graded (fun a => denom (K a) (nonZeroDivisors ℕ)) c d) :
    ∀ᶠ n in divFilter, (n • A).Graded K c d := by
  obtain ⟨m,hm,hA⟩ := clear_denom h
  refine eventually_divFilter.mpr
    ⟨m, Nat.pos_of_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hm), ?_⟩
  rintro n _ ⟨k,rfl⟩
  rw [mul_comm,← smul_smul]
  exact hA.nsmul _

theorem hm_eventually_integral {A : HMat ι} (h : A.Graded Color.coeff c) :
    ∀ᶠ n in divFilter, (n • A).Integral True c :=
  eventually_clear (h.mat.mono coeff_subset_denom)

theorem hm_graded_qRat {A : HMat ι} (h : A.Graded Color.coeff c) (hr : A.EntriesIn qReal) :
    A.Graded (fun _ => qRat) c := by
  refine ⟨h.color,fun i j => ?_⟩
  rw [eq_qRatH_inf]
  exact ⟨qRatI_le_qRatH (Color.coeff_le_qRatI _ (h.mem i j)), hr i j⟩

theorem hm_eventually_integral_real {A : HMat ι} (h : A.Graded Color.coeff c)
    (hr : A.EntriesIn qReal) :
    ∀ᶠ n in divFilter, (n • A).Integral False c :=
  eventually_clear ((hm_graded_qRat h hr).mat.mono fun _ => qRat_subset_denom _)

theorem doubled_nsmul {A : HMat ι} (h : A.Doubled g c) (n : ℕ) : (n • A).Doubled g c :=
  ⟨by rw [smul_comm]; exact h.half.nsmul _⟩

theorem doubled_integral {A : HMat ι} (h : A.Doubled g c) : A.Integral g c := by
  have h' := h.half.add h.half
  rw [← add_smul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul] at h'
  exact h'

theorem doubled_standard {A : HMat ι} (h : A.Doubled g c) : A.Standard g c :=
  ⟨doubled_integral h, fun i j _ => h.half.mem i j⟩

theorem doubled_two_smul_iff {A : HMat ι} : ((2:ℕ) • A).Doubled g c ↔ A.Integral g c := by
  have e : (2:ℝ)⁻¹ • ((2:ℕ) • A) = A := by
    rw [two_smul ℕ, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  exact ⟨fun h => (e ▸ h.half : A.Integral g c), fun h => ⟨by rwa [e]⟩⟩

theorem eventually_doubled_of_eventually_integral {A : HMat ι}
    (h : ∀ᶠ n in divFilter, (n • A).Integral g c) :
    ∀ᶠ n in divFilter, (n • A).Doubled g c := by
  obtain ⟨n,hn,ha⟩ := eventually_divFilter.mp h
  filter_upwards [divFilter.eventually_dvd (show 0 < 2*n by omega)]
    with m hm
  obtain ⟨k,rfl⟩ := hm
  rw [Nat.mul_comm _ k, mul_smul, mul_smul]
  exact doubled_nsmul (doubled_two_smul_iff.mpr (ha n hn (dvd_refl n))) _

theorem eventually_doubled {A : HMat ι} (h : A.Graded Color.coeff c) :
    ∀ᶠ n in divFilter, (n • A).Doubled True c :=
  eventually_doubled_of_eventually_integral (hm_eventually_integral h)

theorem eventually_doubled_real {A : HMat ι} (h : A.Graded Color.coeff c)
    (hr : A.EntriesIn qReal) :
    ∀ᶠ n in divFilter, (n • A).Doubled False c :=
  eventually_doubled_of_eventually_integral (hm_eventually_integral_real h hr)

theorem eventually_doubled_sq {A : HMat ι} (h : A.Graded Color.coeff c) :
    ∀ᶠ n in divFilter, ((n ^ 2) • A).Doubled True c := by
  filter_upwards [eventually_doubled h] with n hn
  rw [pow_two,mul_smul]
  exact doubled_nsmul hn _

theorem graded_of_nsmul {A : HMat ι} {n : ℕ} (hn : 0 < n)
    (h : (n • A).Graded Color.coeff c) :
    A.Graded Color.coeff c := by
  have h' := h.rat_smul (n:ℚ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul] at h'

end QuickWD

theorem Conjectures.Bsd.ClosureC15WidthDenominatorClear : (∀ (ι : Type) (c : ι → Conjectures.Bsd.SeedEcTower.Color) (W : Conjectures.Bsd.SeedEcTower.HMat ι), (∀ (g : Prop), ((2 : ℕ) • W).Doubled g c ↔ W.Integral g c) ∧ (∀ (g : Prop), W.Doubled g c → W.Standard g c) ∧ (W.Graded Conjectures.Bsd.SeedEcTower.Color.coeff c → Filter.Eventually (fun n : ℕ => (n • W).Doubled True c ∧ ((n ^ 2) • W).Doubled True c) Conjectures.Bsd.SeedEcTower.divFilter) ∧ (W.Graded Conjectures.Bsd.SeedEcTower.Color.coeff c → W.EntriesIn Conjectures.Bsd.SeedEcTower.qReal → Filter.Eventually (fun n : ℕ => (n • W).Doubled False c) Conjectures.Bsd.SeedEcTower.divFilter) ∧ (∀ (g : Prop) (n : ℕ), 0 < n → (n • W).Standard g c → W.Graded Conjectures.Bsd.SeedEcTower.Color.coeff c)) :=
  fun _ _ _ => ⟨fun _ => QuickWD.doubled_two_smul_iff, fun _ h => QuickWD.doubled_standard h,
    fun h => (QuickWD.eventually_doubled h).and (QuickWD.eventually_doubled_sq h),
    fun h hr => QuickWD.eventually_doubled_real h hr,
    fun _ _ hn h => QuickWD.graded_of_nsmul hn h.integral.coeff⟩
