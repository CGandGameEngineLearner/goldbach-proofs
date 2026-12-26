import Conjectures.TriangleLogSaving.Br01.Z06Phase
import Conjectures.TriangleLogSaving.Br01.Z03Cube

section PartUnit
noncomputable section
namespace Osc
open Filter Topology Complex
open PrimeRows (X angle)
variable {K : ℕ} {G : ℂ → ℂ} {h c : ℝ}

def chart (h c : ℝ) (z : ℂ) : ℂ := (c:ℂ) + z / h
def unwind (h c : ℝ) (w : ℂ) : ℂ := (w-c)*h

lemma chart_re (h c : ℝ) (z : ℂ) : (chart h c z).re = c + z.re / h := by simp [chart]
lemma chart_im (h c : ℝ) (z : ℂ) : (chart h c z).im = z.im / h := by simp [chart]
lemma unwind_re (h c : ℝ) (z : ℂ) : (unwind h c z).re = (z.re-c)*h := by simp [unwind]
lemma unwind_im (h c : ℝ) (z : ℂ) : (unwind h c z).im = z.im*h := by simp [unwind]

lemma chart_unwind (hh : 0 < h) (w : ℂ) : chart h c (unwind h c w) = w := by
  rw [chart,unwind,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hh.ne'),add_sub_cancel]

lemma unwind_chart (hh : 0 < h) (z : ℂ) : unwind h c (chart h c z) = z := by
  rw [unwind,chart,add_sub_cancel_left,div_mul_cancel₀ _ (ofReal_ne_zero.mpr hh.ne')]

lemma chart_an (h c : ℝ) (z : ℂ) : AnalyticAt ℂ (chart h c) z := by
  unfold chart; fun_prop

lemma chart_der (h c : ℝ) (z : ℂ) : HasDerivAt (chart h c) (1/h) z :=
  ((hasDerivAt_id' z).div_const (h:ℂ)).const_add (c:ℂ)

lemma chart_ord (hh : 0 < h) (g : ℂ → ℂ) (z : ℂ) :
    analyticOrderNatAt (g ∘ chart h c) z = analyticOrderNatAt g (chart h c z) := by
  have hd : deriv (chart h c) z ≠ 0 := by
    rw [(chart_der _ _ _).deriv]
    exact div_ne_zero one_ne_zero (ofReal_ne_zero.mpr hh.ne')
  rw [analyticOrderNatAt,analyticOrderNatAt,analyticOrderAt_comp_of_deriv_ne_zero
    (chart_an _ _ _) hd]

def localF (G : ℂ → ℂ) (K : ℕ) (d : ℕ → ℝ) (h c : ℝ) (x : X K) :=
  rnd G K d x ∘ chart h c

lemma localF_der (hg : Rsv.IsLogGamma G) (d : ℕ → ℝ) (x : X K) {z : ℂ}
    (hz : Zone K (chart h c z)) : deriv (localF G K d h c x) z =
      (deriv (rnd G K d x) (chart h c z)) * (1/(h:ℂ)) :=
  ((show DifferentiableAt ℂ (rnd G K d x) (chart h c z) from
    (hz.field_an hg _).differentiableAt).hasDerivAt.comp z (chart_der h c z)).deriv

lemma localF_an (hg : Rsv.IsLogGamma G) (d : ℕ → ℝ) (x : X K) {z : ℂ}
    (hz : Zone K (chart h c z)) : AnalyticAt ℂ (localF G K d h c x) z :=
  (hz.field_an hg _).comp (chart_an _ _ _)

lemma localF_finite (hg : Rsv.IsLogGamma G) (d : ℕ → ℝ) (x : X K) (hh : 0 < h)
    {D : Set ℂ} (hc : IsCompact D) (hz : ∀ z ∈ D, Zone K (chart h c z)) :
    {z | z ∈ D ∧ localF G K d h c x z = 0}.Finite := by
  have hch : Continuous (chart h c) := continuous_iff_continuousAt.mpr
    fun z => (chart_an h c z).continuousAt
  have hfin := finite_field hg (angle 2 x + d) (hc.image hch) (K := K)
    (by rintro _ ⟨z,hz',rfl⟩; exact hz z hz')
  refine (hfin.image (unwind h c)).subset fun z hs =>
    ⟨chart h c z, ⟨⟨z,hs.1,rfl⟩,hs.2⟩,unwind_chart hh z⟩
end Osc
end
end PartUnit

section PartRows
noncomputable section
namespace Osc
open Finset
open PrimeRows (X angle coord rough smooth)

def odds (K : ℕ) := (Icc 1 K).filter Odd
def axes (K : ℕ) := (odds K).erase 1
def powers (K r : ℕ) := (range (K+1)).filter fun a => r*2^a ≤ K
def val2 (n : ℕ) := n.factorization 2
def ix (K r : ℕ) := Fin.ofNat (K+1) r

variable {K r a n : ℕ}

lemma odds_mem : r ∈ odds K ↔ 1 ≤ r ∧ r ≤ K ∧ Odd r := by simp [odds,and_assoc]
lemma axes_mem : r ∈ axes K ↔ 1 < r ∧ r ≤ K ∧ Odd r := by
  rw [axes,mem_erase,odds_mem]
  exact ⟨fun h => ⟨by omega,h.2.2⟩,fun h => ⟨by omega,by omega,h.2⟩⟩
lemma axes_sub : axes K ⊆ odds K := erase_subset _ _
lemma axes_ne (hr : r ∈ axes K) : r ≠ 1 := (mem_erase.mp hr).1

lemma powers_mem (hr : 0 < r) : a ∈ powers K r ↔ r*2^a ≤ K := by
  have hh := Nat.lt_two_pow_self (n := a)
  have ht := Nat.mul_le_mul_right (2^a) (show 1 ≤ r from hr)
  simp only [one_mul] at ht
  simp only [powers,mem_filter,mem_range]
  omega

lemma ix_inj : Set.InjOn (ix K) (odds K : Set ℕ) := by
  intro i hi j hj h
  have he := congrArg Fin.val h
  unfold ix at he
  rwa [num_eq (odds_mem.mp hi).2.1,num_eq (odds_mem.mp hj).2.1] at he

lemma odd_decomp (hn : 0 < n) :
    rough 2 n * 2 ^ val2 n = n ∧ Odd (rough 2 n) := by
  constructor
  · have hh := Nat.div_mul_cancel (PrimeRows.s_dvd 2 hn)
    simpa [rough,smooth,p_two,val2] using hh
  have hh : ¬2 ∣ rough 2 n := fun h => lt_irrefl 2
    (PrimeRows.r_free 2 hn 2 Nat.prime_two h)
  rw [Nat.odd_iff];omega

lemma val_odd (hr : Odd r) (a : ℕ) : val2 (r*2^a) = a := by
  have hn : r ≠ 0 := by rw [Nat.odd_iff] at hr;omega
  simp [val2, Nat.factorization_mul hn (by positivity : 2^a ≠ 0),
    Nat.factorization_pow,Nat.prime_two.factorization, Nat.factorization_eq_zero_of_not_dvd hr.not_two_dvd_nat]

lemma rough_odd (hr : Odd r) (a : ℕ) : rough 2 (r*2^a) = r := by
  rw [rough,show smooth 2 (r*2^a) = 2^a by simp [smooth,p_two, ← show ∀ n, val2 n = n.factorization 2 from fun _ => rfl,val_odd hr]]
  exact Nat.mul_div_cancel _ (by positivity)

lemma decompose (K : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Icc 1 K, f n) = ∑ r ∈ odds K, ∑ a ∈ powers K r, f (r*2^a) := by
  let F := fun p : Σ _ : ℕ, ℕ => f (p.1*2^p.2)
  refine Eq.trans ?_ (sum_sigma (odds K) (powers K) F)
  refine sum_bij' (fun n _ => ⟨rough 2 n,val2 n⟩) (fun p _ => p.1*2^p.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hp,hk⟩ := mem_Icc.mp hn
    have hr := PrimeRows.r_pos 2 hp
    obtain ⟨he,ho⟩ := odd_decomp hp
    exact mem_sigma.mpr ⟨odds_mem.mpr ⟨hr,(PrimeRows.r_le _ _).trans hk,ho⟩,
      (powers_mem hr).mpr (he.trans_le hk)⟩
  · intro p hp
    obtain ⟨hr,ha⟩ := mem_sigma.mp hp
    have hh : 0 < p.1 := (odds_mem.mp hr).1
    exact mem_Icc.mpr ⟨by change 0 < _; positivity,(powers_mem hh).mp ha⟩
  · intro n hn; exact (odd_decomp (mem_Icc.mp hn).1).1
  · rintro ⟨r,a⟩ hp
    have hr := (odds_mem.mp (mem_sigma.mp hp).1).2.2
    simp [rough_odd hr,val_odd hr]
  intro n hn
  unfold F
  simp [(odd_decomp (mem_Icc.mp hn).1).1]

lemma angle_odd (x : X K) (hr : Odd r) (a : ℕ) :
    angle 2 x (r*2^a) =
      2*Real.pi*((a:ℝ)*coord x 2 + if r=1 then 0 else coord x r) := by
  rw [angle,p_two,sum_singleton,rough_odd hr,show (r*2^a).factorization 2 = a from val_odd hr a]
end Osc
end
end PartRows
