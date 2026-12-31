import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.Pillar.Geometric
-- SPDX-License-Identifier: Apache-2.0

/-! ### SmallTest -/

/-! A shifted test on the logarithmic scale with explicit transform budget. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  DIBilinear BesselTransform Filter DoubleHeight Finset WattSpec
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate Topology ContDiff

variable {r s m n : ℕ} {X K Y : ℝ} {φ : ℝ → ℂ}

structure Test6 (φ : ℝ → ℂ) (K : ℝ) : Prop extends Jet φ 6 K where
  zero : ∀ t ∉ Set.Icc (-8:ℝ) 8, φ t = 0

theorem linear6 : ∃ D : ℝ, 0 < D ∧ ∀ ξ : ℝ, Test6 (linear ξ) (D*(1+|ξ|)^6) := by
  obtain ⟨D,hD,h⟩ := jet_cut (g:=id) (h:=fun _ => 1) contDiff_id contDiff_const hasDerivAt_id 6
  refine ⟨D,hD,fun ξ => ⟨h ξ,fun t ht => ?_⟩⟩
  rw [linear,cut_zero ht,zero_mul]

def Small (X : ℝ) := X * Real.exp 8 ≤ 1/100

lemma Small.one (h : Small X) (hx : 0 < X) : 1 ≤ 1/X := by
  apply (one_le_div hx).mpr
  exact (le_mul_of_one_le_right hx.le (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 8))).trans
    (h.trans (by norm_num))

namespace Test6

lemma toTest (h : Test6 φ K) : Test φ K :=
  ⟨h.nn,h.smooth,fun u hu => by_contra fun hn => hu (h.zero u hn),
    fun u hu j hj => h.bound j (hj.trans (by norm_num)) u hu⟩

lemma cutoff (h : Test6 φ K) {u : ℝ} (ht : φ (u - Real.log X) ≠ 0) :
    -8 ≤ u - Real.log X ∧ u - Real.log X ≤ 8 :=
  by_contra fun hn => ht (h.zero _ hn)

def shifted (h : Test6 φ K) (hx : 0 < X) (hs : Small X) : LogTest (1/X) where
  profile u := φ (u - Real.log X)
  smooth := h.smooth.comp (contDiff_id.sub contDiff_const)
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K:=Set.Icc (Real.log X-8) (Real.log X+8)) isCompact_Icc
    intro u hu
    obtain ⟨hl,hr⟩ := h.cutoff (X:=X) (u:=u) hu
    constructor <;> linarith
  window := by
    intro u hu
    obtain ⟨hl,hr⟩ := h.cutoff (X:=X) (u:=u) hu
    have he : 1/X * Real.exp u = Real.exp (u-Real.log X) := by
      rw [Real.exp_sub,Real.exp_log hx]; ring
    rw [he]
    refine ⟨Real.exp_le_exp.mpr (by linarith),Real.exp_le_exp.mpr (by linarith),?_⟩
    refine (Real.exp_le_exp.mpr (show u ≤ Real.log X + 8 by linarith)).trans ?_
    rw [Real.exp_add,Real.exp_log hx]
    exact hs

lemma integral (h : Test6 φ K) {j : ℕ} (hj : j ≤ 6) :
    (∫ u : ℝ, ‖iteratedDeriv j φ u‖) ≤ 16*K := by
  have hh : ∀ t ∉ Set.Icc (-8:ℝ) 8, ‖iteratedDeriv j φ t‖ = 0 := by
    intro t ht
    have he : φ =ᶠ[𝓝 t] 0 :=
      (isClosed_Icc.isOpen_compl.eventually_mem ht).mono fun y hy => h.zero y hy
    rw [he.iteratedDeriv_eq,iteratedDeriv_const_zero,norm_zero]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hh]
  refine (Real.le_norm_self _).trans ?_
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
    (fun u hu => (norm_norm _).le.trans (h.bound j hj u hu))).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by norm_num)]
  ring

lemma budget (h : Test6 φ K) (hx : 0 < X) (hs : Small X) :
    derivativeBudget (h.shifted hx hs) ≤ 112*K := by
  refine (sum_le_sum (s:=range 7) (g:=fun _ => 16*K) ?_).trans_eq ?_
  · intro j hj
    change (∫ u : ℝ, ‖iteratedDeriv j (fun t => φ (t-Real.log X)) u‖) ≤ _
    rw [iteratedDeriv_comp_sub_const,integral_sub_right_eq_self
      (fun u => ‖iteratedDeriv j φ u‖) (Real.log X)]
    exact h.integral (Nat.le_of_lt_succ (mem_range.mp hj))
  · rw [sum_const,card_range,nsmul_eq_mul]
    norm_num
    <;> ring

lemma phys (h : Test6 φ K) (hx : 0 < X) (hs : Small X)
    (hr : 0 < r) (hS : 0 < s) (hm : 0 < m) (hn : 0 < n) (ε : ℤ) :
    geom r s ε (h.shifted hx hs).physical m n =
      geom r s ε (fun w => φ (Real.log (w/X))) m n := by
  unfold geom
  apply tsum_congr
  intro c
  unfold geomTerm
  split
  next hq =>
    dsimp only
    have hp : 0 < 4*Real.pi*Real.sqrt ((m:ℝ)*n) / ((↑(s*c:ℕ):ℝ)*Real.sqrt r) :=
      div_pos (by positivity) (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hq.2) (by positivity))
    rw [LogTest.physical,ite_eq_left hp,Real.log_div hp.ne' hx.ne']
    rfl
  · rfl

end Test6

end WattMean
end

/-! ### Compare -/

/-! A comparison between the cost in the interval mean and the cost
in the fixed-level trace bound. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open BesselTransform Finset DIBilinear WattSpec
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate

variable {q r s M N : ℕ} {I J : Finset ℕ} {X K A B δ : ℝ} {φ : ℝ → ℂ}

def fee (δ : ℝ) (q M : ℕ) := ((M:ℝ)*q)^δ

lemma fee_one (hq : 0 < q) (hM : 0 < M) (hd : 0 ≤ δ) : 1 ≤ fee δ q M :=
  Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M*q from Nat.mul_pos hM hq)) hd

lemma fee_nn (δ : ℝ) (q M : ℕ) : 0 ≤ fee δ q M := by unfold fee; positivity

lemma face_norm (ε : ℤ) (a : ℕ → ℂ) (n : ℕ) : ‖face ε a n‖ = ‖a n‖ := by
  unfold face
  split <;> simp

lemma fee_lower (hq : 0 < q) (hI : Slot I M) (hA : 0 < A)
    (ε : ℤ) (a : ℕ → ℂ) (δ : ℝ) :
    WattSpec.cost δ q M I a ≤ fee δ q M * price hq M A I (face ε a) hI.pos := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hI.one
  have h := price_ge hq hm hA I (face ε a) hI.pos
  simp only [face_norm] at h
  rw [WattSpec.cost,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (fee_nn ..)

def fixedC := Real.exp 301000 + 100000000
lemma fixedC_pos : 0 < fixedC := by unfold fixedC; positivity

lemma slot_bound (hI : Slot I M) : ∀ n ∈ I, (n:ℝ) ≤ 2*M :=
  fun n hn => by exact_mod_cast (mem_Icc.mp (hI.incl hn)).2

lemma fixed (hq : 0 < q) (hI : Slot I M) (a : ℕ → ℂ) :
    price hq M (height q M) I a hI.pos ≤ fixedC * ((1+(M:ℝ)/q) * coeffSq I a) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hI.one
  have h := fixed_surface_mass_bound hq (natCarrier I) (natCoefficient a) hm
    (natCarrier_nonzero I hI.pos) (natCarrier_length I (slot_bound hI))
  rw [natCoefficient_energy] at h
  unfold price WattMean.cost height fixedC coeffSq
  rw [natCoefficient_energy]
  exact (add_le_add le_rfl h).trans_eq (by ring)

lemma fixed_sqrt (hq : 0 < q) (hI : Slot I M) (a : ℕ → ℂ) (hd : 0 ≤ δ) :
    Real.sqrt (price hq M (height q M) I (fun n => conj (a n)) hI.pos) ≤
      Real.sqrt fixedC * Real.sqrt (WattSpec.cost δ q M I a) := by
  have h := fixed hq hI (fun n => conj (a n))
  have he : coeffSq I (fun n => conj (a n)) = coeffSq I a := by simp [coeffSq]
  rw [he] at h
  rw [←Real.sqrt_mul fixedC_pos.le,WattSpec.cost,mul_assoc _ (1+_)]
  exact Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (mul_nonneg (by positivity) (coeffSq_nonneg _ _))
      (fee_one hq hI.one hd)) fixedC_pos.le))

def front (X : ℝ) := (1+|Real.log X|)*(1+X)^4

lemma front_nn (X : ℝ) : 0 ≤ front X := by unfold front; positivity

def testC : ℝ := 112 * (400 + 8 * Real.exp 200)
lemma testC_pos : 0 < testC := by unfold testC; positivity

lemma barrier_le (ht : Test6 φ K) (hx : 0 < X) (hs : Small X) (A B : ℝ) :
    barrier (ht.shifted hx hs) A B ≤ K * testC * front X * loss (1/X) A B := by
  have hd := derivativeBudget_nonneg (ht.shifted hx hs)
  have he := ht.budget hx hs
  have hl := loss_one (1/X) A B
  have hl' : 1 + Real.log (2 * (1/X)) ≤ 2*front X := by
    have hh : 1 + |Real.log X| ≤ front X :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    rw [Real.log_mul (by norm_num) (by positivity),one_div,Real.log_inv]
    linarith only [neg_le_abs (Real.log X),abs_nonneg (Real.log X),hh,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hF : 1 ≤ front X := one_le_mul_of_one_le_of_one_le
    (by linarith [abs_nonneg (Real.log X)]) (one_le_pow₀ (by linarith))
  have hk := ht.nn
  have hf := front_nn X
  unfold barrier arch
  calc
    _ ≤ 400*(112*K)*front X*loss (1/X) A B +
        2*(2*(Real.exp 200 * (2*front X) * (112*K)) * loss (1/X) A B) := by
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 400)).trans
          ((le_mul_of_one_le_right (by positivity) hF).trans
            (le_mul_of_one_le_right (by positivity) hl))
      · gcongr
    _ = _ := by unfold testC; ring

end WattMean
end

/-! ### UniformTrace -/

/-! Uniform validity at all argument sizes. At large arguments the
ordinary Deshouillers–Iwaniec bound absorbs the entire exceptional loss. -/

noncomputable section
namespace WattSpec
open Finset Bfi47Scs
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate

variable {δ θ : ℝ}

theorem Spectrum.matrix_bound (hg : Spectrum θ) (hθ : 0 ≤ θ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r s : ℕ}, 0 < r → 0 < s → r.Coprime s →
    ∀ {ε : ℤ}, |ε| = 1 → ∀ {X : ℝ}, 0 < X →
    ∀ {M N : ℕ} {S T : Finset ℕ}, Slot S M → Slot T N →
    ∀ (c d : ℕ → ℂ) {φ : ℝ → ℂ} {K : ℝ}, Test φ K →
    ‖trace r s ε X φ S T c d‖ ≤ K * C * WattMean.front X *
      excess (r*s) M N X ^ θ * Real.sqrt (cost δ (r*s) M S c) *
        Real.sqrt (cost δ (r*s) N T d) := by
  obtain ⟨A,hA,h⟩ := hg
  obtain ⟨C,hC,hreg⟩ := regular_sieve hδ hδ'
  obtain ⟨D,hD,hexc⟩ := exc_sieve hδ
  have h₀ : 0 < A := one_pos.trans_le hA
  have hk := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1024) r7_kernel_constant
  refine ⟨r7KernelConstant*A*(2*C+D),by positivity,?_⟩
  intro r s hr hs hrs ε he X hX M N S T hS hT c d φ K ht
  let _ : NeZero (r*s) := ⟨(Nat.mul_pos hr hs).ne'⟩
  obtain ⟨P,hp⟩ := h r s hr hs hrs ε he
  have h₁ := mult_nn X h₀.le ht.nn
  have h₂ := Real.one_le_rpow (excess_one (r*s) M N X) hθ
  have h₃ := one_pos.trans_le h₂
  let Z := P.exceptional X φ S T c d
  calc
    _ ≤ ‖trace r s ε X φ S T c d - Z‖ + ‖Z‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add (P.regular_bound hS hT ht h₀.le hX he hC hreg c d)
        (P.exceptional_bound hS hT ht h₀.le hX he hD hexc hp c d)
    _ ≤ mult A K X * excess (r*s) M N X ^ θ * (2*C+D) *
        Real.sqrt (cost δ (r*s) M S c) * Real.sqrt (cost δ (r*s) N T d) := by
      linarith only [mul_nonneg (sub_nonneg.mpr h₂)
        (show 0 ≤ 2 * mult A K X * C * Real.sqrt (cost δ (r*s) M S c) *
          Real.sqrt (cost δ (r*s) N T d) by positivity)]

    _ = _ := by unfold mult WattMean.front; ring

end WattSpec

namespace WattMean
open Erdos287 Erdos287.ClassicalDI DIBilinear BesselTransform Finset WattSpec
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate

variable {q r s M N : ℕ} {I J : Finset ℕ} {X K A B C δ : ℝ} {φ : ℝ → ℂ}
  {ε : ℤ} {c d : ℕ → ℂ}

def threshold := 1 + (4*Real.pi*(100*Real.exp 8))^2
lemma threshold_one : 1 ≤ threshold := le_add_of_nonneg_right (sq_nonneg _)

lemma excess_le (hx : 0 < X) (hs : ¬Small X) (q M N : ℕ) :
    excess q M N X ^ ((1:ℝ)/4) ≤ threshold := by
  have hx' : 1/X ≤ 100 * Real.exp 8 := by
    unfold Small at hs
    apply (div_le_iff₀ hx).mpr
    linarith
  have h : excess q M N X ≤ threshold := by
    refine max_le threshold_one ((div_le_self (zero_le_one.trans (depth_one X))
      (one_le_mul_of_one_le_of_one_le (height_one ..) (height_one ..))).trans ?_)
    refine max_le threshold_one (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
    rw [div_eq_mul_one_div]
    gcongr
  exact (Real.rpow_le_rpow_of_exponent_le (excess_one q M N X)
    (by norm_num : (1:ℝ)/4 ≤ 1)).trans (by rwa [Real.rpow_one])

def bill (δ : ℝ) (hq : 0 < q) (A : ℝ) (hI : Slot I M) (ε : ℤ) (c : ℕ → ℂ) :=
  fee δ q M * price hq M A I (face ε c) hI.pos

lemma bill_nn (δ : ℝ) (hq : 0 < q) (ha : 0 < A) (hI : Slot I M) (ε : ℤ) (c : ℕ → ℂ) :
    0 ≤ bill δ hq A hI ε c :=
  mul_nonneg (fee_nn ..) (price_nn hq (by exact_mod_cast hI.one) ha _ _ _)

def weight (δ : ℝ) (hq : 0 < q) (A X : ℝ) (hI : Slot I M) (hJ : Slot J N)
    (ε : ℤ) (c d : ℕ → ℂ) :=
  front X * loss (1/X) A (height q N) * Real.sqrt (bill δ hq A hI ε c) *
    Real.sqrt (WattSpec.cost δ q N J d)

lemma weight_nn (δ : ℝ) (hq : 0 < q) (A X : ℝ) (hI : Slot I M) (hJ : Slot J N)
    (ε : ℤ) (c d : ℕ → ℂ) :
    0 ≤ weight δ hq A X hI hJ ε c d :=
  mul_nonneg (mul_nonneg (mul_nonneg (front_nn _) (zero_le_one.trans (loss_one ..)))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

set_option maxHeartbeats 800000 in
theorem small_bound (hd : 0 ≤ δ) (hr : 0 < r) (hs : 0 < s) (hrs : r.Coprime s)
    (he : |ε| = 1) (hx : 0 < X) (hx' : Small X) (ha : 0 < A)
    (hI : Slot I M) (hJ : Slot J N) (c d : ℕ → ℂ) (ht : Test6 φ K) :
    ‖trace r s ε X φ I J c d‖ ≤ K * (testC * Real.sqrt fixedC) *
      weight δ (Nat.mul_pos hr hs) A X hI hJ ε c d := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hI.one
  have hn : 0 < (N:ℝ) := by exact_mod_cast hJ.one
  have hq := Nat.mul_pos hr hs
  let g := ht.shifted hx hx'
  have hb := height_pos (r*s) N
  have hh := raw_bound hr hs hrs he hm hn ha hb c d hI.pos hJ.pos
    (slot_bound hI) (slot_bound hJ) g (hx'.one hx)
  have eq : trace r s ε X φ I J c d = raw r s ε g.physical I J c d := by
    apply sum_congr rfl
    intro m hm'
    apply sum_congr rfl
    intro n hn'
    rw [show g = ht.shifted hx hx' from rfl,ht.phys hx hx' hr hs (hI.pos _ hm') (hJ.pos _ hn')]
  rw [eq]
  have hleft : price hq M A I (face ε c) hI.pos ≤ bill δ hq A hI ε c :=
    le_mul_of_one_le_left (price_nn hq hm ha _ _ _) (fee_one hq hI.one hd)
  have hb' := barrier_le ht hx hx' A (height (r*s) N)
  have hu := barrier_nn g (hx'.one hx) A (height (r*s) N)
  have hv := fixed_sqrt hq hJ d hd
  refine hh.trans (le_trans (mul_le_mul (mul_le_mul hb' (Real.sqrt_le_sqrt hleft)
    (Real.sqrt_nonneg _) (hu.trans hb')) hv (Real.sqrt_nonneg _)
    (mul_nonneg (hu.trans hb') (Real.sqrt_nonneg _))) ?_)
  unfold weight
  exact le_of_eq (by ring)

def Uniform (δ C : ℝ) : Prop :=
  ∀ {r s : ℕ} (hr : 0 < r) (hs : 0 < s), r.Coprime s →
    ∀ {ε : ℤ}, |ε| = 1 → ∀ {X A : ℝ}, 0 < X → 0 < A →
    ∀ {M N : ℕ} {I J : Finset ℕ} (hI : Slot I M) (hJ : Slot J N),
    ∀ (c d : ℕ → ℂ) {φ : ℝ → ℂ} {K : ℝ}, Test6 φ K →
    ‖trace r s ε X φ I J c d‖ ≤ K * C * weight δ (Nat.mul_pos hr hs) A X hI hJ ε c d

theorem uniform_bound (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ Uniform δ C := by
  obtain ⟨C,hC,h⟩ := WattSpec.selberg.matrix_bound (by norm_num) hd hd'
  let K₀ := testC * Real.sqrt fixedC
  have hk₀ : 0 < K₀ := mul_pos testC_pos (Real.sqrt_pos.mpr fixedC_pos)
  refine ⟨max K₀ (C*threshold),hk₀.trans_le (le_max_left ..),?_⟩
  intro r s hr hs hrs ε he X A hx ha M N I J hI hJ c d φ K ht
  have hq := Nat.mul_pos hr hs
  have hw := weight_nn δ hq A X hI hJ ε c d
  by_cases hx' : Small X
  · exact (small_bound hd.le hr hs hrs he hx hx' ha hI hJ c d ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.nn) hw)
  refine (h hr hs hrs he hx hI hJ c d ht.toTest).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.nn) hw))
  have hk := ht.nn
  have hf := front_nn X
  have hl := loss_one (1/X) A (height (r*s) N)
  have hb := fee_lower hq hI ha ε c δ
  have ho := one_pos.trans_le threshold_one
  calc
    _ ≤ K*C*front X*threshold*Real.sqrt (bill δ hq A hI ε c) *
        Real.sqrt (WattSpec.cost δ (r*s) N J d) := by
      have hb' : WattSpec.cost δ (r*s) M I c ≤ bill δ hq A hI ε c := hb
      have he' := excess_le hx hx' (r*s) M N
      gcongr
    _ ≤ _ := (le_mul_of_one_le_right (by positivity) hl).trans_eq (by unfold weight; ring)

end WattMean
end

/-! ### MeanEntry -/

/-! Entry estimate for the Deshouillers–Iwaniec level recursion with the
divisor and logarithmic factors kept explicit. The initial rectangle
argument adapts TwinPrimes.RedTeamSplitSwitchUpper.DIMean02 and DIMean03,
based on Erdos287 (copyright the Erdos287 contributors, Apache-2.0). -/

noncomputable section
namespace WattMean
open Finset WattEnergy Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.IntervalMean
open Erdos287.SpectralProbe

variable {P Y L X T Z : ℝ}

def reserve (X : ℝ) := 5*(2000000 * X^2)^2

structure Budget (X T : ℝ) : Prop where
  lo : 1 ≤ X
  grant : Allowance (reserve X) T

namespace Budget

variable (h : Budget X T)

include h

lemma one : 1 ≤ T := h.grant.one
lemma pos : 0 < T := h.grant.pos

lemma div {K : ℕ} (hk : (K:ℝ) ≤ reserve X) :
    (divisorMaximum K : ℝ) ≤ T := by
  have h' : divisorMaximum K ≤ ⌊T⌋₊ := by
    apply Finset.sup_le
    intro n hn
    exact Nat.le_floor (h.grant.divisors n (mem_Icc.mp hn).1
      ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hk))
  exact (Nat.cast_le.mpr h').trans (Nat.floor_le h.pos.le)

lemma log {K : ℕ} (hp : 0 < K) (hk : (K:ℝ) ≤ reserve X) :
    1 + Real.log K ≤ T := by rw [add_comm]; exact h.grant.logarithms _ hp hk

lemma room : 2000000*X^2 ≤ reserve X := by
  have h' : 1 ≤ 2000000*X^2 := by linarith only [one_le_pow₀ (n:=2) h.lo]
  unfold reserve
  linarith only [le_self_pow₀ h' (by decide : (2:ℕ) ≠ 0),h']

lemma log_Y (hY : 1 ≤ Y) (hy : Y ≤ X^2) : 1 + Real.log (2*Y) ≤ T := by
  have hp : 0 < 2*Y := by linarith
  have hh : (⌈2*Y⌉₊:ℝ) ≤ reserve X :=
    le_trans (by linarith only [Nat.ceil_lt_add_one hp.le,hY,hy]) h.room
  exact (add_le_add le_rfl (Real.log_le_log hp (Nat.le_ceil _))).trans
    (h.log (Nat.ceil_pos.mpr hp) hh)

lemma rectangle (hp : 1 ≤ P) (hy : 1 ≤ Y) (hu : P*Y ≤ X^2)
    {M : ℕ} (hM : (M:ℝ) ≤ 2*P) :
    rectangleBudget (initialModulus P Y) M M ≤
      8000000*T^4 * P * (P+Y) := by
  let K := initialModulus P Y
  have hK : 0 < K := initialModulus_pos hp hy
  have hk : (K:ℝ) ≤ 2000000*X^2 := (initialModulus_bound hp hy).trans
    (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hd := h.div (hk.trans h.room)
  have hd' : (divisorMaximum (5*K^2):ℝ) ≤ T := by
    apply h.div
    push_cast
    unfold reserve
    gcongr
  have hlog := h.log hK (hk.trans h.room)
  have hl := Real.log_nonneg (show 1 ≤ (K:ℝ) by exact_mod_cast hK)
  have hr : (M:ℝ)*M+K ≤ 2000000*P*(P+Y) := initial_rectangle_size_bound hp hy hM
  have ht := h.pos
  refine (rectangleBudget_bound hK M M).trans ?_
  calc
    _ ≤ 4*T*T*(2000000*P*(P+Y))*T^2 := by gcongr
    _ = _ := by ring

end Budget

def init := 16*(1000000000000000*Real.exp 301200*2+(10:ℝ)^15*8000000)

lemma init_pos : 0 < init := by unfold init; positivity

lemma source_bound (h : Budget X T) (hL : 1 ≤ L) (hp : 1 ≤ P) (hy : 1 ≤ Y)
    (hu : P*Y ≤ X^2)
    {I : Finset ℤ} (hI : IsInterval I) (hIP : InWindow I P) (hn : ∀ n∈I,0<n) :
    ‖sourceGeometry hy L I (fun _=>1) (fun n hnI => (hn n hnI).ne')‖ ≤
      (10:ℝ)^15*(8000000*T^4*P*(P+Y)) := by
  obtain ⟨a,b,rfl⟩ := hI
  by_cases hab : a ≤ b
  · let M := (Icc a b).card
    let K := initialModulus P Y
    have hK : 0 < K := initialModulus_pos hp hy
    have hbox := Icc_rectangle_dyadic (one_pos.trans_le hp) hab hIP
    have hm := complete_smooth_rectangle_mean (one_pos.trans_le hy) hK hbox.1 hbox.1 M M hbox.2 hbox.2
    have hg := norm_sourceGeometry_le_product_divisors (one_pos.trans_le hL)
      (one_pos.trans_le hp) hy (Icc a b) hn hIP
    simp only [physicalRectangle_Icc_eq_smoothRectangle] at hg
    have hM : (M:ℝ) ≤ 2*P := interval_card_le hp ⟨a,b,rfl⟩ hIP
    exact (hg.trans hm).trans (mul_le_mul_of_nonneg_left (h.rectangle hp hy hu hM) (by positivity))
  · have hz : sourceGeometry hy L (Icc a b) (fun _=>1) (fun n hnI => (hn n hnI).ne') = 0 := by
      unfold sourceGeometry physicalBilinear
      apply sum_eq_zero
      intro l _
      apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro n _
      have hh := mem_Icc.mp n.property
      omega
    rw [hz,norm_zero]
    positivity

lemma entry (h : Budget X T) (hL : 1 ≤ L) (hp : 1 ≤ P) (hy : 1 ≤ Y)
    (hu : P*Y ≤ X^2) :
    intervalSup L Y P (one_pos.trans_le hy) ≤ init * T^4 * P * (L+P+Y) := by
  apply intervalSup_le L Y _ (one_pos.trans_le hp)
  intro I hI hIP
  let A := ExchangeBudget.coefficientMass I (fun _=>1)
  have ha : 0 ≤ A := ExchangeBudget.coefficientMass_nonneg I _
  have ham : A ≤ 2*P := interval_coefficientMass_le hp hI hIP
  have hn (n : ℤ) (hnI : n ∈ I) : 0 < n := by exact_mod_cast (one_pos.trans_le hp).trans_le (hIP n hnI).1
  have hnP (n : ℤ) (hnI : n ∈ I) : (n.natAbs:ℝ) ≤ 2*P := by
    rw [Nat.cast_natAbs,abs_of_nonneg (by exact_mod_cast (hn n hnI).le)]
    exact (hIP n hnI).2
  have hgeo := h.log_Y hy ((le_mul_of_one_le_left (by linarith) hp).trans hu)
  have hT := h.pos
  have hT' := hgeo.trans (le_self_pow₀ h.one (by decide : (4:ℕ) ≠ 0))
  refine (mean_le_source_geometry (one_pos.trans_le hL) (one_pos.trans_le hp) hy I hn hnP).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (source_bound h hL hp hy hu hI hIP hn))
    (by norm_num : (0:ℝ) ≤ 16)).trans ?_
  calc
    _ ≤ 16*(1000000000000000*Real.exp 301200*T^4*(L+P+Y)*(2*P)
        + (10:ℝ)^15*(8000000*T^4*P*(L+P+Y))) := by
      change 16*(_ * _ * (L+P) * A + _) ≤ _
      have h₁ : L+P ≤ L+P+Y := by linarith
      have h₂ : P+Y ≤ L+P+Y := by linarith
      have h₃ := Real.log_nonneg (show 1 ≤ 2*Y by linarith)
      gcongr
    _ = _ := by unfold init; ring

end WattMean
end

/-! ### ShortTerm -/

/-! Weil on a short block. We keep the gcd inside the quadratic form. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open BesselTransform Finset DIBilinear WattSpec WattEnergy
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate

variable {q r s m n c M N : ℕ} {I J : Finset ℕ} {X K Y T Z : ℝ}

lemma test_size : ∃ K : ℝ, 0 < K ∧
    ∀ {Y : ℝ} (hy : 1 ≤ Y) (x : ℝ), ‖(Tests.logTest Y hy).physical x‖ ≤ K := by
  obtain ⟨B,hB⟩ := Tests.density_hasCompactSupport.exists_bound_of_continuousOn
    Tests.density_contDiff.continuous.continuousOn
  refine ⟨max 1 B,one_pos.trans_le (le_max_left _ _),?_⟩
  intro Y hy x
  rw [Tests.logTest_physical,Complex.norm_real,Tests.phi]
  split
  · rename_i hx
    by_cases he : Tests.density (Real.log x + Real.log (1000 * Y)) = 0
    · rw [he,norm_zero]
      exact zero_le_one.trans (le_max_left _ _)
    exact (hB _ (subset_tsupport _ he)).trans (le_max_right _ _)
  · rw [norm_zero]
    exact zero_le_one.trans (le_max_left _ _)

def reach : ℝ := Real.exp 10 * (8 * Real.pi)

lemma reach_one : 1 ≤ reach :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num))
    (by linarith [Real.pi_gt_three])

lemma test_range (hy : 1 ≤ Y) (hm : (M:ℝ) ≤ m) (hn : (M:ℝ) ≤ n)
    (hm' : (m:ℝ) ≤ 2*M) (hn' : (n:ℝ) ≤ 2*M) (hq : 0 < q)
    (hu : (Tests.logTest Y hy).physical (4*Real.pi*Real.sqrt ((m:ℝ)*n)/q) ≠ 0) :
    Y*M ≤ Real.exp 10*q ∧ (q:ℝ) ≤ reach*(Y*M) := by
  rw [Tests.logTest_physical] at hu
  have hh := Tests.phi_support_bounds hy (fun h => hu (by rw [h,Complex.ofReal_zero]))
  have hqp : (0:ℝ) < q := by positivity
  have hyleft := hh.2.2.1
  have hyright := hh.2.2.2
  rw [←mul_div_assoc,Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) hqp,
    one_mul] at hyleft
  rw [←mul_div_assoc,div_le_iff₀ hqp] at hyright
  have hl : (M:ℝ) ≤ Real.sqrt ((m:ℝ)*n) := by
    rw [Real.le_sqrt (by positivity) (by positivity),sq]
    gcongr
  have hr : Real.sqrt ((m:ℝ)*n) ≤ 2*M := by
    rw [Real.sqrt_le_iff, sq]
    exact ⟨by positivity,by gcongr⟩
  have hy0 : 0 < Y := by linarith
  constructor
  · refine le_trans ?_ hyright
    exact mul_le_mul_of_nonneg_left
      (hl.trans (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three]))) hy0.le
  · refine hyleft.trans ?_
    unfold reach
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hr (by positivity)) hy0.le) (Real.exp_pos _).le).trans_eq (by ring)

lemma basic_weil (s c : ℕ) (hs : 0 < s) [NeZero (s*c)] (m n : ℕ) :
    ‖geomTerm 1 s c 1 (fun _ => 1) m n‖ ≤ tau (s*c) * Real.sqrt (gfac (s*c) m) / Real.sqrt (s*c:ℕ) := by
  have h := ordinary_term (⟨(s*c),NeZero.pos (s*c),dvd_mul_right s c⟩ : MaassPoincare.Modulus s)
    (abs_one : |(1:ℤ)| = 1) m n (fun _ => 1)
  simp only [Nat.mul_div_cancel_left c hs,one_mul] at h
  rw [←h,norm_mul,Complex.norm_conj,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    norm_one,mul_one,Kloosterman.sum_intCast]
  have hh := Kloosterman.completeKloosterman_weil_zmod (s*c) (n : ZMod (s*c)) (m:ℤ)
  simp only [Int.cast_natCast,Int.natAbs_natCast] at *
  have hg : (s*c).gcd ((n:ZMod (s*c)).val.gcd m) ≤ (s*c).gcd m :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (NeZero.pos (s*c)))
      (Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.gcd_dvd_right _ _))
  have hq : (0:ℝ) < (s*c:ℕ) := by exact_mod_cast NeZero.pos (s*c)
  calc
    _ ≤ tau (s*c) * Real.sqrt (gfac (s*c) m) * Real.sqrt (s*c:ℕ) * (1/((s*c:ℕ):ℝ)) := by
      refine mul_le_mul_of_nonneg_right (hh.trans ?_) (by positivity)
      unfold gfac tau
      gcongr
    _ = _ := by
      have he := Real.sq_sqrt hq.le
      field_simp
      rw [he]

lemma term_factor (q c m n : ℕ) (φ : ℝ → ℂ) :
    geomTerm 1 q c 1 φ m n = φ (4*Real.pi*Real.sqrt ((m:ℝ)*n)/(↑(q*c:ℕ):ℝ)) *
      geomTerm 1 q c 1 (fun _ => 1) m n := by
  unfold geomTerm
  simp only [mul_one]
  split
  · simp only [Nat.cast_one,Real.sqrt_one,mul_one,one_mul,mul_div_assoc]
  · exact (mul_zero _).symm

lemma term_outside (hq : 0 < q) (hy : 1 ≤ Y) (hI : Slot I M)
    (hm : m ∈ I) (hn : n ∈ I)
    (hc : c ∉ Icc 1 ⌊reach*(Y*M)/q⌋₊) :
    geomTerm 1 q c 1 (Tests.logTest Y hy).physical m n = 0 := by
  by_cases hcz : c = 0
  · simp [hcz,geomTerm]
  rw [term_factor]
  apply mul_eq_zero_of_left
  by_contra h
  have hu := (test_range (M:=M) hy
    (by exact_mod_cast (mem_Icc.mp (hI.incl hm)).1)
    (by exact_mod_cast (mem_Icc.mp (hI.incl hn)).1)
    (slot_bound hI _ hm) (slot_bound hI _ hn) (Nat.mul_pos hq (Nat.pos_of_ne_zero hcz)) h).2
  rw [Nat.cast_mul,mul_comm] at hu
  exact hc (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hcz,
    Nat.le_floor ((le_div_iff₀ (by positivity)).mpr hu)⟩)

def sizeCost (K T Z : ℝ) := K * T * Real.sqrt (Real.exp 10) / Real.sqrt Z

lemma sizeCost_nn (hk : 0 ≤ K) (ht : 0 ≤ T) (Z : ℝ) : 0 ≤ sizeCost K T Z := by
  unfold sizeCost
  positivity

set_option maxHeartbeats 800000 in
lemma term_small (hq : 0 < q) (hy : 1 ≤ Y) (hI : Slot I M)
    (hm : m ∈ I) (hn : n ∈ I) (hk : 0 < K)
    (hK : ∀ x, ‖(Tests.logTest Y hy).physical x‖ ≤ K)
    (ht : Allowance (reach * (Y*M)) T) (hc : c ∈ Icc 1 ⌊reach*(Y*M)/q⌋₊) :
    ‖geomTerm 1 q c 1 (Tests.logTest Y hy).physical m n‖ ≤
      sizeCost K T (Y*M) * Real.sqrt (gfac (q*c) m) := by
  have hc0 : 0 < c := (mem_Icc.mp hc).1
  have hr := Nat.mul_pos hq hc0
  let _ : NeZero (q*c) := ⟨hr.ne'⟩
  have ht0 := ht.pos
  rw [term_factor,norm_mul]
  let arg := 4*Real.pi*Real.sqrt ((m:ℝ)*n)/(↑(q*c:ℕ):ℝ)
  by_cases hz : (Tests.logTest Y hy).physical arg = 0
  · rw [show (Tests.logTest Y hy).physical _ = 0 from hz,norm_zero,zero_mul]
    exact mul_nonneg (sizeCost_nn hk.le ht0.le _) (by positivity)
  obtain ⟨hl,hu⟩ := test_range (M:=M) hy
    (by exact_mod_cast (mem_Icc.mp (hI.incl hm)).1)
    (by exact_mod_cast (mem_Icc.mp (hI.incl hn)).1)
    (slot_bound hI _ hm) (slot_bound hI _ hn) hr hz
  have hh := ht.divisors (q*c) hr hu
  have hm0 := hI.one
  have hy0 := zero_lt_one.trans_le hy
  have hy' : 0 < Y*M := by positivity
  have he : 1 / Real.sqrt (↑(q*c:ℕ):ℝ) ≤ Real.sqrt (Real.exp 10) / Real.sqrt (Y*M) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ←Real.sqrt_mul (Real.exp_pos 10).le]
    exact Real.sqrt_le_sqrt hl
  refine (mul_le_mul (hK _) (basic_weil q c hq m n) (by positivity) hk.le).trans ?_
  rw [div_eq_mul_one_div]
  unfold sizeCost
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)) he
      (by positivity) (by positivity)) hk.le).trans_eq (by ring)

end WattMean
end

/-! ### ShortBlock -/

/-! The Weil bound summed over a complete block. -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open BesselTransform Finset DIBilinear WattSpec WattEnergy
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate

variable {q r s m n c M N : ℕ} {I J : Finset ℕ} {X K Y T Z : ℝ}

lemma short_cs (hI : Slot I M) (a : ℕ → ℂ) (hq : 0 < q)
    (hτ : tau q ≤ T) (ht : 1 ≤ T) :
    (∑ m ∈ I, ‖a m‖ * Real.sqrt (gfac q m)) * (∑ n ∈ I, ‖a n‖) ≤
      2*T*M * coeffSq I a := by
  have hi : I ⊆ Icc 1 ⌊2*(M:ℝ)⌋₊ := fun n hn =>
    mem_Icc.mpr ⟨hI.pos _ hn,Nat.le_floor (slot_bound hI _ hn)⟩
  have h' := sum_mul_sq_le_sq_mul_sq I (fun m => ‖a m‖) (fun m => Real.sqrt (gfac q m))
  simp only [Real.sq_sqrt (gcd_nn _ _)] at h'
  have ht0 := one_pos.trans_le ht
  have ha := coeffSq_nonneg I a
  have hx : (∑ m ∈ I, ‖a m‖ * Real.sqrt (gfac q m))^2 ≤ coeffSq I a * (T*(2*M)) :=
    h'.trans (mul_le_mul_of_nonneg_left (gcd_sum hq hτ (Nat.cast_nonneg _) hi) ha)
  have h'' := sum_mul_sq_le_sq_mul_sq I (fun m => ‖a m‖) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at h''
  have hy : (∑ m ∈ I, ‖a m‖)^2 ≤ coeffSq I a * (T*(2*M)) :=
    h''.trans (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr hI.card).trans ((by linarith : (M:ℝ) ≤ 2*M).trans
        (le_mul_of_one_le_left (by positivity) ht))) ha)
  nlinarith only [hx,hy,sq_nonneg ((∑ m ∈ I, ‖a m‖ * Real.sqrt (gfac q m)) -
    (∑ n ∈ I, ‖a n‖))]

lemma short_at (hq : 0 < q) (hy : 1 ≤ Y) (hI : Slot I M)
    (a : ℕ → ℂ) (hk : 0 < K) (hK : ∀ x, ‖(Tests.logTest Y hy).physical x‖ ≤ K)
    (ht : Allowance (reach * (Y*M)) T) (hc : c ∈ Icc 1 ⌊reach*(Y*M)/q⌋₊) :
    ‖∑ m ∈ I, ∑ n ∈ I, conj (a m) * a n *
      geomTerm 1 q c 1 (Tests.logTest Y hy).physical m n‖ ≤
      sizeCost K T (Y*M) * (2*T*M * coeffSq I a) := by
  have hc0 : 0 < c := (mem_Icc.mp hc).1
  have hr := Nat.mul_pos hq hc0
  have ht0 := ht.pos
  have hR := zero_lt_one.trans_le reach_one
  have hy' := zero_lt_one.trans_le hy
  have hc' := (Nat.le_floor_iff (by positivity : 0 ≤ reach*(Y*M)/q)).mp (mem_Icc.mp hc).2
  rw [le_div_iff₀ (by positivity),mul_comm (c:ℝ),←Nat.cast_mul] at hc'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (short_cs hI a hr (ht.divisors (q*c) hr hc') ht.one) (sizeCost_nn hk.le ht0.le _))
  rw [sum_mul,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [mul_sum,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_left (term_small hq hy hI hm hn hk hK ht hc)
    (by positivity)).trans_eq (by ring)

def shortC (K : ℝ) := 2 * reach * K * Real.sqrt (Real.exp 10)

lemma shortC_pos (hk : 0 < K) : 0 < shortC K := by
  have := one_pos.trans_le reach_one
  unfold shortC
  positivity

lemma short_raw (hq : 0 < q) (hy : 1 ≤ Y) (hI : Slot I M)
    (a : ℕ → ℂ) (hk : 0 < K) (hK : ∀ x, ‖(Tests.logTest Y hy).physical x‖ ≤ K)
    (ht : Allowance (reach * (Y*M)) T)
    (hs : Y*M^3 ≤ (q:ℝ)^2) :
    ‖raw 1 q 1 (Tests.logTest Y hy).physical I I a a‖ ≤
      shortC K * T^2 * coeffSq I a := by
  let F := Icc 1 ⌊reach*(Y*M)/q⌋₊
  let φ := (Tests.logTest Y hy).physical
  have eq : raw 1 q 1 φ I I a a =
      ∑ c ∈ F, ∑ m ∈ I, ∑ n ∈ I, conj (a m)*a n * geomTerm 1 q c 1 φ m n := by
    rw [raw,sum_comm (s:=F)]
    apply sum_congr rfl
    intro m hm
    rw [sum_comm (s:=F)]
    apply sum_congr rfl
    intro n hn
    rw [geom,←mul_sum,tsum_eq_sum (s:=F) (fun c hc => term_outside hq hy hI hm hn hc)]
  rw [eq]
  have hR := one_pos.trans_le reach_one
  have hy0 := one_pos.trans_le hy
  have hm0 := hI.one
  have ht0 := ht.pos
  have ha := coeffSq_nonneg I a
  have hcard : (F.card:ℝ) ≤ reach*(Y*M)/q := range_card (by positivity) (Subset.refl _)
  have hv : Real.sqrt (Y*M)*M ≤ (q:ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact le_trans (le_of_eq (by ring)) hs
  calc
    _ ≤ (F.card:ℝ) * (sizeCost K T (Y*M) * (2*T*M * coeffSq I a)) := by
      simpa only [sum_const,nsmul_eq_mul] using ((norm_sum_le _ _).trans
        (sum_le_sum (s:=F) (fun c hc => short_at hq hy hI a hk hK ht hc)))
    _ ≤ reach*(Y*M)/q * (sizeCost K T (Y*M) * (2*T*M * coeffSq I a)) := by
      exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (sizeCost_nn hk.le ht0.le _) (by positivity))
    _ = shortC K * T^2 * coeffSq I a * (Real.sqrt (Y*M)*M/q) := by
      unfold shortC sizeCost
      have hpos : 0 < Y*M := by positivity
      field_simp
      rw [Real.sq_sqrt hpos.le]
    _ ≤ _ := mul_le_of_le_one_right (by have := shortC_pos hk; positivity)
      ((div_le_one (by positivity)).mpr hv)

end WattMean
end

/-! ### Single -/

/-! Coercivity at a single level, adapting the band partition of Erdos287
(red team DIMean03, Erdos287 contributors, Apache-2.0). -/

noncomputable section
namespace WattMean
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open BesselTransform Finset DIBilinear WattSpec WattEnergy
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ComplexConjugate

variable {q r s m n c M N : ℕ} {I J : Finset ℕ} {X K Y T Z : ℝ}

open IntervalMean SpectralProbe MaassPoincare KuznetsovRadial ExchangeBudget Filter
open scoped Topology

def panel (Y P Q A : ℝ) :=
  2 * Real.exp 301200 * (1 + Real.log (2*Y)) * 10000000000000 * (1+P/Q) * A

set_option maxHeartbeats 1200000 in
theorem one_level (l : ℕ+) {P : ℝ} (hp : 0 < P) (hy : 1 ≤ Y)
    (J : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ m ∈ J, 0 < m)
    (hnP : ∀ m ∈ J, (m.natAbs:ℝ) ≤ 2*P) (hn0 : ∀ m ∈ J, m ≠ 0) :
    surfaceMass l.pos Y J a hn0 ≤ 16 * (panel Y P (l:ℕ) (coefficientMass J a) +
      ‖physicalBilinear (Tests.logTest Y hy) (one_pos.trans_le hy) l J
        (fun n => conj (a n)) (fun n => conj (a n)) hn0‖) := by
  let b := fun n => conj (a n)
  let g := Tests.logTest Y hy
  let F := fun j : ℕ => bandTracePairing g hy l j J b b hn0
  let G := physicalBilinear g (one_pos.trans_le hy) l J b b hn0
  let B := panel Y P (l:ℕ) (coefficientMass J a)
  have ht : Tendsto F atTop (𝓝 G) := bandTracePairing_tendsto g hy l J b b hn hn0
  have hl : Tendsto (fun j => 16*(B+(F j).re)) atTop (𝓝 (16*(B+G.re))) :=
    (tendsto_const_nhds.add ((Complex.continuous_re.tendsto _).comp ht)).const_mul 16
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Complex.re_le_norm G)) (by norm_num))
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
  have hj' : 1/4 ≤ (j:ℝ) := by
    have hj'' : (1:ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hc := surfaceMass_le_source_pairing l.pos j hj' Y hy J a hn0
  have ha := coefficientMass_nonneg J a
  have hcl : coefficientMass J b = coefficientMass J a := coefficientMass_conj J a
  have hs := Ordinary.norm_spectralError_le g hy l j J b b hp hn hnP ha hcl hcl
  have hE : (ExchangeBudget.Signed.spectralError g hy l j J b b hn0).re ≤ B := by
    refine (Complex.re_le_norm _).trans (hs.trans ?_)
    have hw := Real.log_nonneg (show 1 ≤ 2*Y by linarith)
    have hq : 0 < (l.val:ℝ) := by exact_mod_cast l.pos
    unfold B panel
    gcongr
    exact Tests.logTest_derivativeBudget Y hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hE le_rfl) (by norm_num))
  dsimp only [F]
  rw [bandTracePairing_partition g hy l j hj']
  simp only [Complex.sub_re,Complex.neg_re,b,Complex.conj_conj]
  unfold g
  convert hc using 1
  ring

lemma raw_formula (hq : 0 < q) (hy : 1 ≤ Y)
    (a : ℕ → ℂ) (hi : ∀ n ∈ I, 0 < n) :
    physicalBilinear (Tests.logTest Y hy) (one_pos.trans_le hy) ⟨q,hq⟩ (natCarrier I)
      (fun n => conj (natCoefficient a n)) (fun n => conj (natCoefficient a n))
        (natCarrier_nonzero I hi) =
    raw 1 q 1 (Tests.logTest Y hy).physical I I (fun n => conj (a n)) (fun n => conj (a n)) := by
  let b := fun n => conj (natCoefficient a n)
  let g := Tests.logTest Y hy
  let f := fun (n m : ℤ) => star (b m) * b n * geom 1 q 1 g.physical m.natAbs n.natAbs
  calc
    _ = ∑ n : natCarrier I, ∑ m : natCarrier I, f n m := by
      apply sum_congr rfl
      intro n _
      apply sum_congr rfl
      intro m _
      dsimp only [f,b]
      congr 1
      have hn := positive_at hi n n.property
      have hm := positive_at hi m m.property
      have hh := physical_ordinary hq (abs_one : |(1:ℤ)| = 1)
        (show (n.val.natAbs:ℤ) ≠ 0 by rw [abs_pos_coe hn]; exact hn.ne')
        (show (1:ℤ)*(m.val.natAbs:ℤ) ≠ 0 by rw [one_mul,abs_pos_coe hm]; exact hm.ne')
        g (zero_lt_one.trans_le hy)
      simp only [one_mul,abs_pos_coe hn,abs_pos_coe hm] at hh
      exact hh
    _ = _ := by
      rw [sum_attach (natCarrier I) (natCarrier I) f,sum_comm,natCarrier_sum,raw]
      apply sum_congr rfl
      intro n hn
      rw [natCarrier_sum]
      simp only [f,b,g,natCoefficient,Int.toNat_natCast,Int.natAbs_natCast,starRingEnd_apply]

end WattMean
end
