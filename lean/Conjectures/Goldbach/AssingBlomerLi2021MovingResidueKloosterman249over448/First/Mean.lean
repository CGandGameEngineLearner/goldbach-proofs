import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Geometry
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

/-! ### Exchange -/

/-! Finite descent for the level average. Use height (L/A)^2 / P in the
exchange, with A fixed throughout the induction. The cost of rescaling
to L^2/P cancels the change in the size of each new level interval. -/

noncomputable section
namespace WattMean
open Erdos287.ClassicalDI.IntervalMean

variable {L P U A B T X : ℝ}

def relief (L P : ℝ) (hL : 0 < L) (hP : 0 < P) :=
  intervalSup L (L^2/P) P (by positivity)

lemma height_ge (hP : 1 ≤ P) (h : P ≤ L) : 1 ≤ L^2/P := by
  have hp := one_pos.trans_le hP
  exact (one_le_div hp).mpr (h.trans (le_self_pow₀ (hP.trans h) (by decide : (2:ℕ) ≠ 0)))

lemma change_height (hP : 0 < P) (hU : 0 < U) (h : U ≤ L) (M : ℝ) :
    intervalSup M (L^2/P) P (by have := hU.trans_le h; positivity) ≤
      L/U * intervalSup M (U^2/P) P (by positivity) := by
  have hL := hU.trans_le h
  have h' : U^2/P ≤ L^2/P := by gcongr
  refine (intervalSup_scale_of_le M hP (by positivity) h').trans_eq ?_
  rw [← Real.sqrt_eq_rpow, show L^2/P/(U^2/P) = (L/U)^2 by field_simp,
    Real.sqrt_sq (by positivity)]

lemma fallback (h : Budget X T) (ha : 1 ≤ A) (hp : 1 ≤ P) (hpl : P ≤ L)
    (hlx : L ≤ X) (hl : L ≤ A^2*P) :
    relief L P (one_pos.trans_le (hp.trans hpl)) (one_pos.trans_le hp) ≤
      3*init*A^2*T^4 * L * P := by
  have hL := hp.trans hpl
  have hY := height_ge hp hpl
  have h₁ : P*(L^2/P) ≤ X^2 := by rw [mul_div_cancel₀ _ (by positivity)]; gcongr
  have h₂ : L^2/P ≤ A^2*L := by
    rw [div_le_iff₀ (by positivity),sq L]
    exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ L)).trans_eq (by ring)
  have h₃ : L+P+L^2/P ≤ 3*(A^2*L) := by
    linarith only [le_mul_of_one_le_left (show 0 ≤ L by positivity) (one_le_pow₀ ha (n:=2)),h₂,hpl]
  refine (entry h hL hp hY h₁).trans ?_
  have := init_pos
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ init*T^4*P)).trans_eq (by ring)

lemma new_levels (ha : (2:ℝ)^17 ≤ A) (hp : 1 ≤ P) (hl : A^2*P ≤ L)
    (hL : 0 < L) (i : Fin 18) :
    P ≤ (2:ℝ)^i.val*(P*((L/A)^2/P)/L) ∧ (2:ℝ)^i.val*(P*((L/A)^2/P)/L) ≤ L/A := by
  have ha' : 0 < A := by positivity
  have h₁ : (2:ℝ)^i.val ≤ A :=
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (by omega : i.val ≤ 17)).trans ha
  have h₂ : P*((L/A)^2/P)/L = L/A^2 := by field_simp
  rw [h₂]
  exact ⟨((le_div_iff₀' (by positivity)).mpr hl).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))),
    (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ L/A^2)).trans_eq (by field_simp)⟩

lemma one_new_level (hp : 0 < P) (hu : 0 < U) (hu' : U ≤ L) (h : relief U P hu hp ≤ B*U*P) :
    intervalSup U (L^2/P) P (by have := hu.trans_le hu'; positivity) ≤ B*L*P := by
  have h₁ := hu.trans_le hu'
  refine (change_height hp hu hu' U).trans ?_
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ L/U)).trans_eq (by field_simp)

lemma step (h : Budget X T) (ha : (2:ℝ)^17 ≤ A) (hp : 1 ≤ P) (hpl : P ≤ L)
    (hlx : L ≤ X) (hl : A^2*P ≤ L) (hb : A ≤ B)
    (ih : ∀ U : ℝ, P ≤ U → U ≤ L/A → ∀ hu : 0 < U,
      relief U P hu (one_pos.trans_le hp) ≤ B*U*P) :
    relief L P (one_pos.trans_le (hp.trans hpl)) (one_pos.trans_le hp) ≤
      (1+4*exchangeConstant)*T*B*L*P := by
  have hL := hp.trans hpl
  have hp' := one_pos.trans_le hp
  have hL' := one_pos.trans_le hL
  have ha₁ : 1 ≤ A := (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))).trans ha
  have ha' := one_pos.trans_le ha₁
  have hl' : P ≤ L/A :=
    (le_div_iff₀' ha').mpr ((mul_le_mul_of_nonneg_right (le_self_pow₀ ha₁
      (by decide : (2:ℕ) ≠ 0)) hp'.le).trans hl)
  have hli := div_le_self hL'.le ha₁
  let Y := (L/A)^2/P
  have hy : 1 ≤ Y := height_ge hp hl'
  have hy' := one_pos.trans_le hy
  have hY : Y ≤ X^2 := (div_le_self (sq_nonneg _) hp).trans
    (pow_le_pow_left₀ (by positivity) (hli.trans hlx) 2)
  have hx : exchangeIntervalSup (P*Y/L) Y P hy' ≤ B*(L/A)*P := by
    apply exchangeIntervalSup_le
    intro i
    obtain ⟨h₁,h₂⟩ := new_levels ha hp hl hL' i
    exact one_new_level hp' (hp'.trans_le h₁) h₂ (ih _ h₁ h₂ (hp'.trans_le h₁))
  have hpay : (L+P+P*Y/L)*P ≤ 3*(L*P) := by
    have hm : P*Y/L ≤ L := by
      unfold Y
      rw [mul_div_cancel₀ _ hp'.ne',div_le_iff₀ hL',←sq]
      exact pow_le_pow_left₀ (by positivity) hli 2
    linarith only [mul_le_mul_of_nonneg_right hm hp'.le,mul_le_mul_of_nonneg_right hpl hp'.le]
  have h₀ := exchangeConstant_pos
  have h₁ := h.pos
  have h₂ := ha'.trans_le hb
  have he : relief L P hL' hp' ≤ A*intervalSup L Y P hy' := by
    refine (change_height hp' (by positivity) hli L).trans_eq ?_
    rw [show L/(L/A) = A by field_simp]
  have h₃ := Real.log_nonneg (show 1 ≤ 2*Y by linarith)
  have h₄ : 0 ≤ exchangeIntervalSup (P*Y/L) Y P hy' := exchangeIntervalSup_nonneg ..
  refine (he.trans (mul_le_mul_of_nonneg_left (interval_once_exchange hL hp hy) ha'.le)).trans ?_
  calc
    _ ≤ A*(exchangeConstant*T*(3*(L*P)+B*(L/A)*P)) := by
      have := h.log_Y hy hY
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left this h₀.le) (add_le_add hpay hx) (by positivity) (by positivity)) ha'.le
    _ = exchangeConstant*T*(3*A+B)*L*P := by field_simp
    _ ≤ exchangeConstant*T*(4*B)*L*P := by gcongr; linarith
    _ ≤ _ := by
      linarith only [show 0 ≤ T*B*L*P by positivity]

def capital (T A : ℝ) (n : ℕ) :=
  (1+3*init)*A^2*T^4 * ((1+4*exchangeConstant)*T)^n

lemma rate (ht : 1 ≤ T) : 1 ≤ (1+4*exchangeConstant)*T :=
  one_le_mul_of_one_le_of_one_le (by linarith only [exchangeConstant_pos]) ht

lemma capital_ge (ht : 1 ≤ T) (ha : 1 ≤ A) (n : ℕ) :
    (1+3*init)*A^2 ≤ capital T A n := by
  have := init_pos
  exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (rate ht)))

lemma capital_base (ht : 1 ≤ T) (A : ℝ) (n : ℕ) :
    3*init*A^2*T^4 ≤ capital T A n := by
  have := init_pos
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ (1+3*init)*A^2*T^4)
    (one_le_pow₀ (rate ht) (n:=n)))
  gcongr
  linarith

theorem descent (h : Budget X T) (ha : (2:ℝ)^17 ≤ A) (hp : 1 ≤ P) (n : ℕ)
    (hpl : P ≤ L) (hlx : L ≤ X) (hl : L ≤ A^n) :
    relief L P (one_pos.trans_le (hp.trans hpl)) (one_pos.trans_le hp) ≤
      capital T A n * L * P := by
  have ha' : 1 ≤ A := (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))).trans ha
  have hbase (n : ℕ) (hb : L ≤ A^2*P) :
      relief L P (one_pos.trans_le (hp.trans hpl)) (one_pos.trans_le hp) ≤
        capital T A n * L * P := by
    have hL := hp.trans hpl
    exact (fallback h ha' hp hpl hlx hb).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (capital_base h.one A n) (by positivity)) (by positivity))
  induction n generalizing L with
  | zero => exact hbase 0 ((hl.trans_eq (pow_zero _)).trans
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha') hp))
  | succ n ih =>
    rcases le_or_gt L (A^2*P) with hb|hb
    · exact hbase _ hb
    have hb' : A ≤ capital T A n :=
      ((le_self_pow₀ ha' (by decide : (2:ℕ) ≠ 0)).trans
        (le_mul_of_one_le_left (sq_nonneg _) (show 1 ≤ 1+3*init by linarith only [init_pos]))).trans
        (capital_ge h.one ha' n)
    have hL := hp.trans hpl
    have he : ∀ U : ℝ, P ≤ U → U ≤ L/A → ∀ hu : 0 < U,
        relief U P hu (one_pos.trans_le hp) ≤ capital T A n * U * P := by
      intro U hu hu' _
      have hU := hp.trans hu
      have hUx := (hu'.trans (div_le_self (by positivity) ha')).trans hlx
      have hUn : U ≤ A^n := hu'.trans ((div_le_iff₀ (by positivity)).mpr (hl.trans_eq (pow_succ A n)))
      exact ih hu hUx hUn (fun _ hn =>
        (fallback h ha' hp hu hUx hn).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (capital_base h.one A _) (by positivity)) (by positivity)))
    refine (step h ha hp hpl hlx hb.le hb' he).trans_eq ?_
    unfold capital
    ring

end WattMean
end

/-! ### Mean -/

/-! The Deshouillers–Iwaniec interval estimate with arbitrary epsilon, for
all frequency and level scales. -/

noncomputable section
namespace WattMean
open WattEnergy Erdos287.ClassicalDI.IntervalMean

variable {L P X Y T ε : ℝ}

lemma grants (he : 0 < ε) (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
    ∃ T : ℝ, Budget X T ∧ T^n ≤ C * X^ε := by
  let β := ε/(4*n)
  have hb : 0 < β := by unfold β; positivity
  obtain ⟨C,hC,h⟩ := allowance_exists hb
  let W := (5:ℝ)*2000000^2/4
  have hW : 1 ≤ W := by unfold W; norm_num
  refine ⟨(C*W^β)^n,by positivity,fun X hx => ?_⟩
  have hx' := one_pos.trans_le hx
  obtain ⟨T,hT,hk⟩ := h (W*X^4) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ hx))
  rw [show 4*(W*X^4) = reserve X by unfold W reserve; ring] at hT
  refine ⟨T,⟨hx,hT⟩,?_⟩
  refine (pow_le_pow_right₀ hT.one (show n ≤ 4*n by omega)).trans_eq ?_
  rw [pow_mul,hk,Real.mul_rpow (by positivity) (by positivity),←mul_assoc,mul_pow,
    ←Real.rpow_natCast_mul hx'.le,←Real.rpow_mul_natCast hx'.le]
  congr 2
  unfold β
  push_cast
  field_simp

lemma large_frequency (h : Budget X T) (hL : 1 ≤ L) (hp : 1 ≤ P) (hxp : P ≤ X)
    (hy : 0 < Y) (hy' : Y ≤ P) :
    intervalSup L Y P hy ≤ 2*init*T^4 * (L+P)*P := by
  have hp' := one_pos.trans_le hp
  refine (intervalSup_scale L hp' hp' hy).trans ?_
  rw [max_eq_left ((div_le_one hp').mpr hy'),Real.one_rpow,one_mul]
  have h₁ : P*P ≤ X^2 := by rw [←sq]; gcongr
  refine (entry h hL hp hp h₁).trans ?_
  have := init_pos
  refine (mul_le_mul_of_nonneg_left (show L+P+P ≤ 2*(L+P) by linarith)
    (by positivity : 0 ≤ init*T^4*P)).trans_eq (by ring)

lemma capped (h : Budget X T) {A : ℝ} (ha : (2:ℝ)^17 ≤ A) (n : ℕ) (hX : X ≤ A^n)
    (hL : 1 ≤ L) (hlx : L ≤ X) (hp : 1 ≤ P) (hpx : P ≤ X)
    (hy : 0 < Y) (hy' : Y ≤ max P (L^2/P)) :
    intervalSup L Y P hy ≤ capital T A n * (L+P)*P := by
  have h₁ := one_pos.trans_le hp
  have h₂ := one_pos.trans_le hL
  have h₃ := init_pos
  have ha₁ : 1 ≤ A := (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))).trans ha
  have hb : 0 ≤ capital T A n :=
    le_trans (by positivity) (capital_ge h.one ha₁ n)
  rcases le_or_gt P L with hl|hl
  · have hz : 0 < L^2/P := by positivity
    have hY : Y ≤ L^2/P := hy'.trans (max_le ((le_div_iff₀ h₁).mpr
      (by rw [sq]; gcongr)) le_rfl)
    refine (intervalSup_scale L h₁ hz hy).trans ?_
    rw [max_eq_left ((div_le_one hz).mpr hY),Real.one_rpow,one_mul]
    exact (descent h ha hp n hl hlx (hlx.trans hX)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right h₁.le) hb) h₁.le)
  · have hY : Y ≤ P := hy'.trans (max_le le_rfl
      ((div_le_iff₀ h₁).mpr (by rw [sq]; gcongr)))
    refine (large_frequency h hL hp hpx hy hY).trans ?_
    have hh : 2*init*T^4 ≤ capital T A n := by
      refine le_trans ?_ (capital_base h.one _ _)
      have hh : 2*init ≤ 3*init*A^2 :=
        (show 2*init ≤ 3*init by linarith).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha₁))
      gcongr
    gcongr

theorem uniform (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X L P Y : ℝ, 1 ≤ L → L ≤ X → 1 ≤ P → P ≤ X →
      ∀ hy : 0 < Y, Y ≤ max P (L^2/P) →
      intervalSup L Y P hy ≤ C*X^ε * (L+P)*P := by
  let n := ⌈4/ε⌉₊
  obtain ⟨K,hK,h⟩ := grants (by positivity : 0 < ε/2) (4+n) (by omega)
  let J := (1+3*init)*(((2:ℝ)^17)^2) * (1+4*exchangeConstant)^n
  have hj : 0 < J := by have := init_pos; have := exchangeConstant_pos; unfold J; positivity
  refine ⟨J*K,by positivity,fun X L P Y hL hlx hp hpx hy hy' => ?_⟩
  have hx := hL.trans hlx
  have hx' := one_pos.trans_le hx
  obtain ⟨T,hT,ht⟩ := h X hx
  let A := 2^17*X^(ε/4)
  have ha : (2:ℝ)^17 ≤ A := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx (by positivity))
  have hX : X ≤ A^n := by
    have hn : 1 ≤ (ε/4)*(n:ℝ) := by
      have h' := (div_le_iff₀ he).mp (Nat.le_ceil (4/ε))
      unfold n
      linarith
    have h₁ : X ≤ (X^(ε/4))^n := by
      rw [←Real.rpow_mul_natCast hx'.le]
      exact Real.self_le_rpow_of_one_le hx hn
    exact h₁.trans (pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) n)
  refine (capped hT ha n hX hL hlx hp hpx hy hy').trans ?_
  have hc : capital T A n ≤ J*K*X^ε := by
    calc
      _ = J*(X^(ε/2)*T^(4+n)) := by
        unfold capital A J
        rw [mul_pow _ T n]
        rw [mul_pow _ (X^_),←Real.rpow_mul_natCast hx'.le,
          show ε/4*(↑(2:ℕ):ℝ) = ε/2 by push_cast; ring]
        ring
      _ ≤ J*(X^(ε/2)*(K*X^(ε/2))) := by gcongr
      _ = _ := by
        rw [mul_left_comm (X^_) K,←Real.rpow_add hx',add_halves]
        ring
  gcongr

theorem interval (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L P Y : ℝ, 1 ≤ L → 1 ≤ P → ∀ hy : 0 < Y,
      Y ≤ max P (L^2/P) → intervalSup L Y P hy ≤ C*(L*P)^ε * (L+P)*P := by
  obtain ⟨C,hC,h⟩ := uniform he
  exact ⟨C,hC,fun L P Y hl hp => h (L*P) L P Y hl (le_mul_of_one_le_right
    (by positivity) hp) hp (le_mul_of_one_le_left (by positivity) hl)⟩

end WattMean
end

/-! ### Partial -/

/-! A quadratic summation by parts inequality. The right hand side is
a fixed combination of interval masses, independent of the modulation. -/

noncomputable section
namespace WattMean
open Finset Erdos287 Erdos287.ClassicalDI.IntervalMean WattSpec
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {L M : ℕ} {K : ℝ}

theorem abel (hm : 0 < M) (hl : L ≤ M) (hk : 0 ≤ K)
    (c : ℕ → ℂ) (v : ℕ → E) (hc : ∀ i, ‖c i‖ ≤ K)
    (hd : ∀ i, ‖c (i+1) - c i‖ ≤ K/M) :
    ‖∑ i ∈ range L, c i • v i‖^2 ≤
      2*K^2 * (‖∑ i ∈ range L, v i‖^2 +
        (∑ j ∈ range (L-1), ‖∑ i ∈ range (j+1), v i‖^2) / M) := by
  let S := range (L-1)
  let f (j : ℕ) := ‖∑ i ∈ range (j+1), v i‖
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  have ht : (∑ i ∈ S, f i)^2 ≤ M * ∑ i ∈ S, f i ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
    have hc : (S.card:ℝ) ≤ M :=
      by exact_mod_cast (show S.card ≤ M by rw [show S.card = L-1 by exact card_range _]; omega)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => sq_nonneg _))
  have h₁ : ‖∑ j ∈ S, (c (j+1)-c j) • ∑ i ∈ range (j+1), v i‖ ≤ K/M * ∑ j ∈ S, f j := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro j hj
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _)
  have h₂ : (K/M * ∑ j ∈ S, f j)^2 ≤ K^2 * ((∑ j ∈ S, f j ^ 2) / M) := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left ht (sq_nonneg (K/(M:ℝ)))).trans_eq (by field_simp)
  have h₃ : ‖c (L-1) • ∑ i ∈ range L, v i‖ ≤ K * ‖∑ i ∈ range L, v i‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)
  rw [sum_range_by_parts]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h₃ h₁)) _).trans ?_
  change _ ≤ 2*K^2 * (‖∑ i ∈ range L, v i‖^2 + (∑ j ∈ S, f j ^ 2) / M)
  linarith only [h₂,sq_nonneg (K*‖∑ i ∈ range L, v i‖ - K/M * ∑ j ∈ S, f j)]

def phase (M : ℕ) (ξ : ℝ) (m : ℕ) := wave (ξ*shift M m)

lemma phase_norm (M : ℕ) (ξ : ℝ) (m : ℕ) : ‖phase M ξ m‖ = 1 := norm_wave _

lemma phase_eq (M : ℕ) (ξ : ℝ) (m : ℕ) :
    phase M ξ m = logPhase (Real.pi*ξ) ((m:ℝ)/M) := by
  rw [phase,shift,Real.log_sqrt (by positivity),wave,logPhase,unitPhase]
  apply congrArg Complex.exp
  push_cast
  ring

lemma phase_sub {m : ℕ} (hm : 0 < M) (h : M ≤ m) (ξ : ℝ) :
    ‖phase M ξ (m+1) - phase M ξ m‖ ≤ 4*(1+|ξ|)/M := by
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm.trans_le h
  have hx : 0 < (m:ℝ)/M := by positivity
  rw [phase_eq,phase_eq,Nat.cast_add,Nat.cast_one]
  refine (norm_logPhase_sub_le _ hx (by gcongr; linarith)).trans ?_
  rw [abs_mul,abs_of_pos Real.pi_pos,Real.log_div (by positivity) hm'.ne',
    Real.log_div hp.ne' hm'.ne',sub_sub_sub_cancel_right,
    ←Real.log_div (by positivity) hp.ne',div_eq_mul_one_div (4*_)]
  have hr : Real.log (((m:ℝ)+1)/m) ≤ 1/(M:ℝ) := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_div,div_self hp.ne']
    simpa using (one_div_le_one_div_of_le hm' (show (M:ℝ) ≤ m by exact_mod_cast h))
  exact mul_le_mul (mul_le_mul Real.pi_le_four (by linarith : |ξ| ≤ 1+|ξ|)
    (abs_nonneg _) (by norm_num)) hr
    (Real.log_nonneg ((one_le_div hp).mpr (by linarith))) (by positivity)

lemma face_sub (ε : ℤ) (a : ℕ → ℂ) (i j : ℕ) :
    ‖face ε a i - face ε a j‖ = ‖a i - a j‖ := by
  unfold face
  split
  · rw [←map_sub,Complex.norm_conj]
  · rfl

end WattMean
end

/-! ### Pieces -/

/-! Removing the continuous frequency before averaging over levels. -/

noncomputable section
namespace WattMean
open Finset Erdos287 Erdos287.ClassicalDI.IntervalMean Erdos287.DIBilinear WattSpec
open scoped ComplexConjugate

def piece (M L : ℕ) := Ico M (M+L)

variable {q M L N : ℕ} {A P : ℝ}

lemma piece_pos (hm : 0 < M) (L : ℕ) : ∀ m ∈ piece M L, 0 < m :=
  fun _ h => hm.trans_le (mem_Ico.mp h).1

lemma piece_slot (hm : 0 < M) (hl : L ≤ M) : Slot (piece M L) M :=
  ⟨hm,Ico_subset_Ico le_rfl (by omega)⟩

lemma piece_interval (M L : ℕ) : IsInterval (natCarrier (piece M L)) := by
  refine ⟨M,(M:ℤ)+L-1,?_⟩
  ext i
  rw [natCarrier,piece,mem_image,mem_Icc]
  constructor
  · rintro ⟨n,hn,rfl⟩
    rw [mem_Ico] at hn
    change (M:ℤ) ≤ (n:ℤ) ∧ (n:ℤ) ≤ (M:ℤ)+L-1
    omega
  · intro hi
    exact ⟨i.toNat,mem_Ico.mpr (by omega),by change (i.toNat:ℤ) = i; omega⟩

lemma piece_window (hl : L ≤ M) : InWindow (natCarrier (piece M L)) M := by
  intro n hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
  change (M:ℝ) ≤ ((m:ℤ):ℝ) ∧ ((m:ℤ):ℝ) ≤ 2*M
  exact_mod_cast (show M ≤ m ∧ m ≤ 2*M from ⟨h₁,by omega⟩)

def amount (hq : 0 < q) (hm : 0 < M) (A : ℝ) (L : ℕ) :=
  surfaceMass hq A (natCarrier (piece M L)) (fun _ => 1)
    (natCarrier_nonzero _ (piece_pos hm L))

lemma amount_nn (hq : 0 < q) (hm : 0 < M) (ha : 0 < A) (L : ℕ) :
    0 ≤ amount hq hm A L := surfaceMass_nonneg hq ha.le _ _ _

lemma growth_piece (hq : 0 < q) (hm : 0 < M) (ha : 0 < A) (L : ℕ) (c : ℕ → ℂ) :
    surfaceMass hq A (natCarrier (piece M L)) (natCoefficient c)
      (natCarrier_nonzero _ (piece_pos hm L)) =
      ‖∑ i ∈ range L, star (c (M+i)) • growthColumn hq A ha ((M+i:ℕ):ℤ)‖^2 := by
  rw [←growthVector_norm_sq hq A ha,growthVector_eq_sum,natCarrier_sum,
    piece,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  simp only [natCoefficient,Int.toNat_natCast]

lemma growth_one (hq : 0 < q) (hm : 0 < M) (ha : 0 < A) (L : ℕ) :
    ‖∑ i ∈ range L, growthColumn hq A ha ((M+i:ℕ):ℤ)‖^2 = amount hq hm A L := by
  simpa only [star_one,one_smul,show natCoefficient (fun _ => 1) = fun _ => 1 from rfl,amount] using
    (growth_piece hq hm ha L (fun _ => 1)).symm

def mix (hq : 0 < q) (hm : 0 < M) (A : ℝ) (L : ℕ) :=
  amount hq hm A L + (∑ j ∈ range (L-1), amount hq hm A (j+1)) / M

lemma mix_nn (hq : 0 < q) (hm : 0 < M) (ha : 0 < A) (L : ℕ) :
    0 ≤ mix hq hm A L := add_nonneg (amount_nn hq hm ha _) (div_nonneg
    (sum_nonneg fun _ _ => amount_nn hq hm ha _) (Nat.cast_nonneg _))

lemma phase_cost (hq : 0 < q) (hm : 0 < M) (ha : 0 < A) (hl : L ≤ M)
    (ε : ℤ) (ξ : ℝ) :
    surfaceMass hq A (natCarrier (piece M L)) (natCoefficient (face ε (phase M ξ)))
      (natCarrier_nonzero _ (piece_pos hm L)) ≤ 32*(1+|ξ|)^2 * mix hq hm A L := by
  let c := face ε (phase M ξ)
  have hc (i : ℕ) : ‖star (c (M+i))‖ ≤ 4*(1+|ξ|) := by
    unfold c
    rw [norm_star,face_norm,phase_norm]; linarith [abs_nonneg ξ]
  have hd (i : ℕ) : ‖star (c (M+(i+1))) - star (c (M+i))‖ ≤ 4*(1+|ξ|)/M := by
    unfold c
    rw [←star_sub,norm_star,face_sub,←Nat.add_assoc]
    exact phase_sub hm (Nat.le_add_right _ _) _
  have h := abel hm hl (by positivity : 0 ≤ 4*(1+|ξ|))
    (fun i => star (c (M+i))) (fun i => growthColumn hq A ha ((M+i:ℕ):ℤ)) hc hd
  simp_rw [growth_one hq hm ha] at h
  rw [growth_piece hq hm ha]
  refine h.trans_eq ?_
  unfold mix
  ring

def base (q M : ℕ) := (1+(M:ℝ)/q)*M
def intervalRate (hq : 0 < q) (hm : 0 < M) (A : ℝ) (L : ℕ) :=
  Real.exp 301000 * base q M + mix hq hm A L

lemma base_nn (q M : ℕ) : 0 ≤ base q M := by unfold base; positivity

lemma intervalRate_nn (hq : 0 < q) (hm : 0 < M) (ha : 0 < A) (L : ℕ) :
    0 ≤ intervalRate hq hm A L := add_nonneg (mul_nonneg (Real.exp_pos _).le (base_nn ..)) (mix_nn hq hm ha _)

lemma phase_price (hq : 0 < q) (hm : 0 < M) (ha : 0 < A) (hl : L ≤ M)
    (ε : ℤ) (ξ : ℝ) :
    price hq M A (piece M L) (face ε (phase M ξ)) (piece_pos hm L) ≤
      32*(1+|ξ|)^2 * intervalRate hq hm A L := by
  rw [price,cost,natCoefficient_energy,intervalRate,mul_add (32*_) ]
  refine add_le_add ?_ (phase_cost hq hm ha hl ε ξ)
  simp only [face_norm,phase_norm,one_pow,sum_const,nsmul_eq_mul,mul_one]
  have hh : ((piece M L).card:ℝ) ≤ M := by exact_mod_cast (piece_slot hm hl).card
  have ht : 1 ≤ 32*(1+|ξ|)^2 := one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (by linarith [abs_nonneg ξ]))
  refine le_trans ?_ (le_mul_of_one_le_left
    (mul_nonneg (Real.exp_pos _).le (base_nn _ _)) ht)
  rw [base,←mul_assoc]; gcongr

end WattMean
end

/-! ### Windows -/

/-! The interval average extended to the full range of product levels,
including the lower endpoints from integer parts. -/

noncomputable section
namespace WattMean
open Finset Erdos287 Erdos287.ClassicalDI.IntervalMean Erdos287.DIBilinear

variable {q M L : ℕ} {A P C X δ D U W : ℝ}

def bottom (U : ℝ) := max 1 (U/9)
def elevation (U : ℝ) (M : ℕ) := max (M:ℝ) ((bottom U)^2/M)

lemma elevation_pos (U : ℝ) (hm : 0 < M) : 0 < elevation U M :=
  (Nat.cast_pos.mpr hm).trans_le (le_max_left ..)

lemma bottom_one (U : ℝ) : 1 ≤ bottom U := le_max_left ..
lemma bottom_pos (U : ℝ) : 0 < bottom U := one_pos.trans_le (bottom_one _)
lemma bottom_le (hu : 1 ≤ U) : bottom U ≤ U := max_le hu (by linarith)

lemma partition (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) (hu : 0 < U)
    (k : ℕ) (hd : ∀ w, U ≤ w → w ≤ 2^k*U → ∑ q ∈ levelWindow w, f q ≤ D)
    (S : Finset ℕ) (hS : ∀ q ∈ S, 0 < q ∧ U ≤ (q:ℝ) ∧ (q:ℝ) < 2^k*U) :
    ∑ q ∈ S, f q ≤ k*D := by
  induction k generalizing U S with
  | zero =>
    have hs : S = ∅ := eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨_,h₁,h₂⟩ := hS q hq
      simp only [pow_zero,one_mul] at h₂
      exact h₂.not_ge h₁
    simp [hs]
  | succ k ih =>
    let p := fun q : ℕ => (q:ℝ) < 2*U
    have h₁ : ∑ q ∈ S.filter p, f q ≤ D := by
      refine (sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => hf q)).trans
        (hd U le_rfl (le_mul_of_one_le_left hu.le (one_le_pow₀ (by norm_num))))
      intro q hq
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
      obtain ⟨hq,hl,_⟩ := hS q h₁
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,Nat.le_floor (le_of_lt h₂)⟩,hl,h₂⟩
    have he : (2:ℝ)^k*(2*U) = 2^(k+1)*U := by ring
    have h₂ : ∑ q ∈ S.filter (fun q => ¬p q), f q ≤ k*D := by
      refine ih (by positivity : 0 < 2*U) (fun w hw hw' => hd w (by linarith) (hw'.trans_eq he))
        _ (fun q hq => ?_)
      obtain ⟨h,h'⟩ := mem_filter.mp hq
      exact ⟨(hS q h).1,le_of_not_gt h',(hS q h).2.2.trans_eq he.symm⟩
    rw [←sum_filter_add_sum_filter_not S p]
    exact (add_le_add h₁ h₂).trans_eq (by push_cast; ring)

def amountAt (hm : 0 < M) (A : ℝ) (L q : ℕ) :=
  if hq : 0 < q then amount hq hm A L else 0

lemma amountAt_nn (hm : 0 < M) (ha : 0 < A) (L q : ℕ) :
    0 ≤ amountAt hm A L q := by
  unfold amountAt
  split
  · exact amount_nn _ _ ha _
  · exact le_rfl

lemma sum_window (hm : 0 < M) (hl : L ≤ M) (ha : 0 < A) (U : ℝ) :
    ∑ q ∈ levelWindow U, amountAt hm A L q ≤ intervalSup U A M ha := by
  rw [←sum_coe_sort]
  have he := intervalMean_le_sup U A ha (piece_interval M L) (piece_window hl)
    (natCarrier_nonzero _ (piece_pos hm L))
  refine le_trans (le_of_eq ?_) he
  unfold mean
  refine sum_congr rfl fun q _ => ?_
  rw [amountAt,dite_eq_left (levelWindow_pos q.property)]
  rfl

def Standard (δ C : ℝ) :=
  ∀ X L P Y : ℝ, 1 ≤ L → L ≤ X → 1 ≤ P → P ≤ X →
    ∀ hy : 0 < Y, Y ≤ max P (L^2/P) → intervalSup L Y P hy ≤ C*X^δ * (L+P)*P

lemma sum_single (hC : 0 < C) (h : Standard δ C)
    (hm : 0 < M) (hl : L ≤ M) (hu : 1 ≤ U)
    (hwu : 64*U ≤ W) (hwm : (M:ℝ) ≤ W)
    (S : Finset ℕ) (hS : ∀ q ∈ S, bottom U ≤ (q:ℝ) ∧ (q:ℝ) ≤ 4*U) :
    ∑ q ∈ S, amountAt hm (elevation U M) L q ≤
      384*C*W^δ * (U+M)*M := by
  have ha := elevation_pos U hm
  have hb := bottom_one U
  have h₀ : 0 < W := (Nat.cast_pos.mpr hm).trans_le hwm
  let D := C*W^δ * (64*(U+M))*M
  have hd (w : ℝ) (hw : bottom U ≤ w) (hw' : w ≤ 2^6*bottom U) :
      ∑ q ∈ levelWindow w, amountAt hm (elevation U M) L q ≤ D := by
    have hwu' : w ≤ 64*U := by linarith only [hw',bottom_le hu]
    have he : elevation U M ≤ max (M:ℝ) (w^2/M) := by
      unfold elevation
      gcongr
    refine (sum_window hm hl ha w).trans ((h W w M _ (hb.trans hw)
      (hwu'.trans hwu) (by exact_mod_cast hm) hwm ha he).trans ?_)
    unfold D
    gcongr
    linarith only [hwu',Nat.cast_nonneg (α:=ℝ) M]
  refine (partition _ (amountAt_nn hm ha L) (bottom_pos U) 6 hd S ?_).trans_eq ?_
  · intro q hq
    obtain ⟨h₁,h₂⟩ := hS q hq
    exact ⟨Nat.cast_pos.mp ((bottom_pos _).trans_le h₁),h₁,by
      linarith only [h₂,show U/9 ≤ bottom U from le_max_right ..,hb]⟩
  · unfold D
    push_cast
    ring

end WattMean
end

/-! ### Normalized -/

/-! Factoring out the fixed-level size of a block. -/

noncomputable section
namespace WattMean
open Finset WattSpec

variable {q M L : ℕ} {A C W U δ : ℝ}

def share (hm : 0 < M) (U : ℝ) (L q : ℕ) :=
  let A := elevation U M
  amountAt hm A L q + (∑ j ∈ range (L-1), amountAt hm A (j+1) q) / M

lemma share_nn (hm : 0 < M) (U : ℝ) (L q : ℕ) : 0 ≤ share hm U L q := add_nonneg (amountAt_nn hm (elevation_pos _ hm) _ _) (div_nonneg
    (sum_nonneg fun _ _ => amountAt_nn hm (elevation_pos _ hm) _ _) (Nat.cast_nonneg _))

lemma share_eq (hm : 0 < M) (U : ℝ) (L : ℕ) (hq : 0 < q) :
    share hm U L q = mix hq hm (elevation U M) L := by
  simp only [share,mix,amountAt,dite_eq_left hq]

def debit (hm : 0 < M) (U : ℝ) (L q : ℕ) :=
  Real.exp 301000 + 4*U/((U+M)*M) * share hm U L q

lemma debit_nn (hm : 0 < M) (hU : 0 < U) (L q : ℕ) : 0 ≤ debit hm U L q := add_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (share_nn ..))

lemma debit_ge (hm : 0 < M) (hU : 0 < U) (L : ℕ) (hq : 0 < q) (hu : (q:ℝ) ≤ 4*U) :
    intervalRate hq hm (elevation U M) L ≤ debit hm U L q * base q M := by
  rw [intervalRate,debit,add_mul,share_eq _ _ _ hq]
  refine add_le_add le_rfl ?_
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have h : 1 ≤ 4*U/((U+M)*M)*base q M := by
    unfold base
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) M)]
  exact (le_mul_of_one_le_left (mix_nn hq hm (elevation_pos _ hm) _) h).trans_eq (by ring)

lemma debit_sqrt (hm : 0 < M) (hU : 0 < U) (hl : L ≤ M) (hq : 0 < q) (hu : (q:ℝ) ≤ 4*U)
    (ε : ℤ) (ξ δ : ℝ) :
    Real.sqrt (bill δ hq (elevation U M) (piece_slot hm hl) ε (phase M ξ)) ≤
      6*(1+|ξ|)*Real.sqrt (debit hm U L q) * size δ q M := by
  have hd := debit_nn hm hU L q
  have hf := fee_nn δ q M
  have hb := base_nn q M
  have hp := phase_price hq hm (elevation_pos U hm) hl ε ξ
  have he := debit_ge hm hU L hq hu
  have hs : size δ q M = Real.sqrt (fee δ q M * base q M) := by
    rw [size,fee,base,mul_assoc]
  rw [hs]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt hd,Real.sq_sqrt (mul_nonneg hf hb)]
  calc
    _ ≤ fee δ q M * (32*(1+|ξ|)^2 * (debit hm U L q * base q M)) :=
      mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left he (by positivity))) hf
    _ ≤ fee δ q M * (36*(1+|ξ|)^2 * (debit hm U L q * base q M)) := by gcongr; norm_num
    _ = _ := by ring

lemma sum_share (hC : 0 < C) (h : Standard δ C)
    (hm : 0 < M) (hl : L ≤ M) (hu : 1 ≤ U)
    (hwu : 64*U ≤ W) (hwm : (M:ℝ) ≤ W)
    (S : Finset ℕ) (hS : ∀ q ∈ S, bottom U ≤ (q:ℝ) ∧ (q:ℝ) ≤ 4*U) :
    ∑ q ∈ S, share hm U L q ≤ 768*C*W^δ * (U+M)*M := by
  have h₀ : 0 < W := (Nat.cast_pos.mpr hm).trans_le hwm
  have hu' := one_pos.trans_le hu
  let D := 384*C*W^δ * (U+M)*M
  have hd : 0 ≤ D := by unfold D; positivity
  have hh : ∀ k ≤ M, ∑ q ∈ S, amountAt hm (elevation U M) k q ≤ D :=
    fun k hk => sum_single hC h hm hk hu hwu hwm S hS
  simp only [share,sum_add_distrib,←sum_div]
  rw [sum_comm (s := S) (t := range (L-1))]
  refine (add_le_add (hh L hl) (show _ ≤ D from (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr ?_)).trans_eq
    (by unfold D; ring)
  refine (sum_le_card_nsmul _ _ D (fun i hi => hh _ (by have := mem_range.mp hi; omega))).trans ?_
  rw [nsmul_eq_mul,card_range,mul_comm D]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show L-1 ≤ M by omega)) hd

def levelC (C : ℝ) := 4*Real.exp 301000 + 3072*C
lemma levelC_pos (hc : 0 < C) : 0 < levelC C := by unfold levelC; positivity

theorem sum_debit (hC : 0 < C) (h : Standard δ C) (hd : 0 ≤ δ)
    (hm : 0 < M) (hl : L ≤ M) (hu : 1 ≤ U)
    (hwu : 64*U ≤ W) (hwm : (M:ℝ) ≤ W)
    (S : Finset ℕ) (hS : ∀ q ∈ S, bottom U ≤ (q:ℝ) ∧ (q:ℝ) ≤ 4*U) :
    ∑ q ∈ S, debit hm U L q ≤ levelC C * W^δ * U := by
  have hu' := one_pos.trans_le hu
  have hw : 1 ≤ W := by linarith
  have hs : (S.card:ℝ) ≤ 4*U := by
    apply WattEnergy.range_card (by positivity)
    intro q hq
    obtain ⟨h₁,h₂⟩ := hS q hq
    exact mem_Icc.mpr ⟨by exact_mod_cast ((bottom_one _).trans h₁),Nat.le_floor h₂⟩
  simp only [debit,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  calc
    _ ≤ 4*U * Real.exp 301000 * W^δ +
        4*U/((U+M)*M) * (768*C*W^δ*(U+M)*M) := add_le_add ((mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hw hd)))
        (mul_le_mul_of_nonneg_left (sum_share hC h hm hl hu hwu hwm S hS) (by positivity))
    _ = _ := by unfold levelC; field_simp; ring

end WattMean
end

/-! ### Block -/

/-! The geometric trace bound for one sign and one pair of dyadic intervals. -/

noncomputable section
namespace WattSum
open Finset MeasureTheory WattEnergy WattSpec
open scoped ContDiff

variable {B : ℕ → ℝ} {M N m n r s : ℕ} {S T : Finset ℕ} {σ : ℤ}
variable {δ θ V L R A K H η : ℝ}

namespace Box
variable (p : Box)

def block (a : Data B) (σ : ℤ) (r s : ℕ) (S T : Finset ℕ) (d : ℕ → ℂ) :=
  ∑ m ∈ S, ∑ n ∈ T, d n * p.column a (σ*m) n r s

lemma block_eq (a : Data B) (hr : 0 < r) (hσ : |σ| = 1) (s : ℕ)
    (S T : Finset ℕ) (d : ℕ → ℂ) :
    p.block a σ r s S T d = ((p.D*Real.sqrt r:ℝ):ℂ) *
      ∫ y in ys, logSum r s p.C (σ*a.sign) S T d (p.rightWave a r s y) (p.leftWave σ s y) := by
  let f := fun m n c y => d n * WattSpec.kernel r s c (σ*a.sign) m n *
    p.leftWave σ s y m (-coord p.C c) * p.rightWave a r s y n (coord p.C c)
  have hi (m n c : ℕ) : IntegrableOn (f m n c) ys := by
    have hh := p.wave_continuous a σ r s m n (coord p.C c)
    simp only [f,mul_assoc (d n * WattSpec.kernel r s c (σ*a.sign) m n)]
    exact (continuous_const.mul hh).integrableOn_Icc
  have h₁ (m n : ℕ) : IntegrableOn (fun y => ∑ c ∈ spanC p.C, f m n c y) ys :=
    integrable_finsetSum _ fun c _ => hi m n c
  have h₂ (m : ℕ) : IntegrableOn (fun y => ∑ n ∈ T, ∑ c ∈ spanC p.C, f m n c y) ys :=
    integrable_finsetSum _ fun n _ => h₁ m n
  change _ = _ * ∫ y in ys, ∑ m ∈ S, ∑ n ∈ T, ∑ c ∈ spanC p.C, f m n c y
  rw [integral_finsetSum S (fun m _ => h₂ m),mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum T (fun n _ => h₁ m n),mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum (spanC p.C) (fun c _ => hi m n c),mul_sum,p.col_span,mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [p.term_exact a hr (mem_Icc.mp hc).1 hσ]
  simp only [f,mul_assoc (d n * WattSpec.kernel r s c (σ*a.sign) m n),integral_const_mul]
  ring

lemma tone_le (hs : s ∈ band p.S) (hσ : |σ| = 1)
    (hm : (m:ℝ) ≤ p.window η) {y : ℝ} (hy : y ∈ ys) :
    |p.tone σ s m y| ≤ 45 * p.X ^ η := by
  have hs' := (band_range p.sp hs).1
  have hy' : |y| ≤ 5/2 := abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
  have hc := p.cp
  have hd := p.dp
  have hsp : (0:ℝ) < s := by linarith [p.sp]
  have hwp := p.window_pos η
  have hx := p.xp
  have hs₁ := p.sp
  rw [tone,abs_div,abs_mul,abs_mul,abs_neg,abs_mul,abs_mul,←Int.cast_abs,hσ,Int.cast_one,
    one_mul,abs_of_pos hsp,abs_of_pos hc,abs_of_pos hd,abs_of_nonneg (Nat.cast_nonneg m)]
  calc
    _ ≤ p.window η * p.D * (5/2) / (p.S/3 * p.C) := by gcongr
    _ = _ := by unfold window H; field_simp; ring

lemma slot_bound (a : Data B)
    (hR : 0 < R) (h : TraceBound δ θ R)
    (hH : 0 < H) (ht : ∀ ξ, WattSpec.Test (linear ξ) (H*cap ξ))
    (hK : 0 < K) (hf : ∀ (r s : ℕ) (x y : ℝ), Envelope (a.zLog r s x y) K)
    (hA : 0 < A) (hg : ∀ L ξ, |ξ| ≤ L → Envelope (twist ξ) (A*(1+L)^6))
    (hr : 0 < r) (hs : s ∈ band p.S) (hrs : r.Coprime s) (hσ : |σ| = 1)
    (hS : Slot S M) (hT : Slot T N) (hw : ∀ m ∈ S, (m:ℝ) ≤ p.window η)
    {d : ℕ → ℂ} (hv : 0 ≤ V) (hd : ∀ n ∈ T, ‖d n‖ ≤ V) :
    ‖p.block a σ r s S T d‖ ≤ p.D * Real.sqrt r *
      (H * R * V * profile δ θ (scale r s p.C M N) (r*s) M N *
        tax (A*(1+45*p.X^η)^6) * tax K * 2) := by
  have hs' : 0 < s := (mem_Icc.mp (band_sub _ hs)).1
  have he : |σ*a.sign| = 1 := by rw [abs_mul,hσ,one_mul]; rcases a.hs with h'|h' <;> simp [h']
  rw [p.block_eq a hr hσ,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg p.dp.le (Real.sqrt_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg p.dp.le (Real.sqrt_nonneg _))
  rw [show (2:ℝ) = volume.real ys by rw [ys,Real.volume_real_Icc]; norm_num]
  refine norm_setIntegral_le_of_norm_le_const (by rw [ys,Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_
  intro y hy
  exact log_bound hR h hH ht hr hs' hrs he p.cp hS hT _ _ _
    (fun _ _ _ hh => a.zLog_active _ _ _ _ hh) hK.le (by positivity)
    (fun n _ => hf _ _ _ _) (fun m hm => hg _ _ (p.tone_le hs hσ (hw m hm) hy)) hv hd

end Box
end WattSum
end

/-! ### Density -/

/-! Increasing the dyadic lengths while keeping track of the exceptional height. -/

noncomputable section
namespace WattSpec

variable {t u a χ x : ℝ} {q r s M N : ℕ} {C : ℝ}

lemma pay_excess (ht : 0 < t) (hu : t ≤ u) (hx : 1 ≤ x) (hc : 1 ≤ χ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (he : t*x ≤ u*χ) :
    t*x^a ≤ u*χ^a := by
  have h₀ := ht.trans_le hu
  have h₁ := one_pos.trans_le hx
  have h₂ := one_pos.trans_le hc
  have h₃ : t^(1-a) ≤ u^(1-a) := Real.rpow_le_rpow ht.le hu (sub_nonneg.mpr ha')
  have h₄ := Real.rpow_le_rpow (mul_nonneg ht.le h₁.le) he ha
  rw [Real.mul_rpow ht.le h₁.le,Real.mul_rpow h₀.le h₂.le] at h₄
  have h := mul_le_mul h₃ h₄ (by positivity) (by positivity)
  rwa [←mul_assoc,←Real.rpow_add ht,←mul_assoc,←Real.rpow_add h₀,sub_add_cancel,Real.rpow_one,
    Real.rpow_one] at h

lemma height_sum (q M : ℕ) (hM : 0 < M) :
    (q:ℝ)+M ≤ 2*(M*height q M) := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hq : (q:ℝ) ≤ M*height q M :=
    (div_le_iff₀' hM').mp (le_max_right ..)
  linarith only [hq,le_mul_of_one_le_right hM'.le (height_one q M)]

lemma scale_inv_sq (hr : 0 < r) (hs : 0 < s) (hC : 0 < C) (hm : 0 < M) (hn : 0 < N) :
    ((4*Real.pi/scale r s C M N)^2) * ((M:ℝ)*N) = s^2*C^2*r := by
  unfold scale
  rw [div_div_eq_mul_div,mul_div_mul_left _ _ (by positivity : 4*Real.pi ≠ 0),div_pow,
    Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity),mul_pow,mul_pow,
    Real.sq_sqrt (by positivity)]

def area (q M N : ℕ) : ℝ := ((q:ℝ)+M)*(q+N)
lemma area_pos (q : ℕ) (hm : 0 < M) (hn : 0 < N) : 0 < area q M N := by
  unfold area
  positivity

lemma excess_area (hr : 0 < r) (hs : 0 < s) (hC : 0 < C) (hm : 0 < M) (hn : 0 < N)
    (hu : area q M N ≤ u) (hc : 1 ≤ χ) (he : 4*(s:ℝ)^2*C^2*r ≤ u*χ) :
    area q M N * excess q M N (scale r s C M N) ≤ u*χ := by
  have hp := area_pos q hm hn
  have hm' := height_pos q M
  have hn' := height_pos q N
  have htu : area q M N ≤ u*χ := hu.trans (le_mul_of_one_le_right (hp.le.trans hu) hc)
  let X := scale r s C M N
  have hd : 0 < (M:ℝ)*N := by positivity
  unfold excess
  rw [mul_max_of_nonneg _ _ hp.le,mul_one]
  apply max_le htu
  rw [←mul_div_assoc, div_le_iff₀ (by positivity),depth,mul_max_of_nonneg _ _ hp.le,mul_one]
  apply max_le (htu.trans (le_mul_of_one_le_right (hp.le.trans htu)
    (one_le_mul_of_one_le_of_one_le (height_one ..) (height_one ..))))
  calc
    _ ≤ (2*(M*height q M) * (2*(N*height q N))) * (4*Real.pi/X)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (height_sum q M hm) (height_sum q N hn)
        (by positivity) (by positivity)) (sq_nonneg _)
    _ = 4*((4*Real.pi/X)^2 * ((M:ℝ)*N))*(height q M*height q N) := by ring
    _ = (4*s^2*C^2*r)*(height q M*height q N) := by
      rw [show (4*Real.pi/X)^2 * ((M:ℝ)*N) = s^2*C^2*r from scale_inv_sq hr hs hC hm hn]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

lemma size_sq (δ : ℝ) {q : ℕ} (hq : 0 < q) (M : ℕ) :
    size δ q M ^ 2 = ((M:ℝ)*q)^δ * (M/q) * (q+M) := by
  unfold size
  rw [Real.sq_sqrt (by positivity)]
  field_simp

def power (δ θ X : ℝ) (q M N : ℕ) :=
  excess q M N X ^ θ * size δ q M * size δ q N

lemma power_nn (δ θ X : ℝ) (q M N : ℕ) : 0 ≤ power δ θ X q M N := by
  have := excess_pos q M N X
  unfold power size
  positivity

lemma power_sq (δ θ X : ℝ) {q : ℕ} (hq : 0 < q) (M N : ℕ) :
    power δ θ X q M N ^ 2 =
      (((M:ℝ)*q)^δ*((N:ℝ)*q)^δ) * ((M:ℝ)*N/q^2) *
      (area q M N * excess q M N X ^ (2*θ)) := by
  rw [power,mul_pow,mul_pow,size_sq δ hq,size_sq δ hq,
    two_mul,Real.rpow_add (excess_pos ..),area]
  field_simp

end WattSpec
end
