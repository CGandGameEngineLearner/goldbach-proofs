import Conjectures.BenGreen.InverseSieveExceptions.SievePart007

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- FreqRoom
/-!
For every fixed polynomial bound on frequency height the cost at each internal split is eventually at most one power of the base.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter

def freqSet (N : ℕ) := (transferFrequencyRange N).erase 0

lemma freqSet_mem {N : ℕ} {s : ℤ} : s ∈ freqSet N ↔ s ≠ 0 ∧ s.natAbs ≤ N := by
  rw [freqSet,mem_erase,mem_transferFrequencyRange]

lemma freqSet_card (N : ℕ) : #(freqSet N) = 2*N := by
  rw [freqSet,card_erase_of_mem ((mem_transferFrequencyRange N 0).mpr (by simp)),
    card_transferFrequencyRange];omega

lemma charge_room (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ B : ℝ in atTop, ∃ D : ℝ, ∀ N : ℕ, (N:ℝ) ≤ Real.exp (C*B) →
      FreqBudget (freqSet N) N D ∧ 8*D^4*(1+Real.log N)^3 ≤ Real.exp B := by
  filter_upwards [frequency_budget_subexponential C 1 hC one_pos] with B h
  obtain ⟨D,hd,ht,hg⟩ := h
  refine ⟨D,fun N hn => ⟨⟨(fun _ hs => freqSet_mem.mp hs),hd,?_⟩,by simpa using hg N hn⟩⟩
  intro q hq hu
  apply ht q hq
  calc
    _ ≤ (N:ℝ)^2 := by exact_mod_cast hu
    _ ≤ Real.exp (C*B)^2 := by gcongr
    _ = _ := by rw [sq,←Real.exp_add];congr 1;ring

lemma charge_power {B D : ℝ} {N V : ℕ} (n : ℕ) (hb : 1 ≤ B)
    (hu : FreqBudget (freqSet N) N D)
    (h₁ : 8*D^4*(1+Real.log N)^3 ≤ Real.exp B)
    (hV : (V:ℝ) ≤ Real.exp (101*B)) :
    (∑ s, ∑ t, freqCharge (freqSet N) D V n s t) ≤ Real.exp (205*(2:ℝ)^n*B) := by
  have hp : 0 ≤ Real.log (N:ℝ) := Real.log_natCast_nonneg N
  have he : 2*(V:ℝ) ≤ Real.exp (102*B) := by
    rw [show 102*B=B+101*B by ring,Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp B]) hV (by positivity) (Real.exp_pos _).le
  refine (charge_total hu V n).trans ?_
  calc
    _ ≤ (Real.exp B)^(2^n-1)*(Real.exp (102*B))^(2*2^n) := by gcongr
    _ ≤ (Real.exp B)^(2^n)*(Real.exp (102*B))^(2*2^n) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (Real.one_le_exp_iff.mpr (by linarith)) (Nat.sub_le (2^n) 1)) (by positivity)
    _ = _ := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]
      push_cast; congr 1;ring

end
end Inverse47

-- FrequencyCost
/-!
A uniform bound on the total ideal frequency contribution. The modulus, nonbulk data and outside inputs may depend on the two histories.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter

def idealFrequency (S : Finset ℤ) (V n m Q : ℕ) [NeZero Q]
    (s t : FrequencyTree S n) (a b : Forks Factors n) (x y : ℤ) :=
  (Fintype.card (Slots n m → (ZMod Q)ˣ):ℝ)⁻¹ *
    ∑ z, flag (testTree Q S V n s a x y (blocks n m z) ∧
      testTree Q S V n t b x y (blocks n m z))

theorem frequencyCost (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ B : ℝ in atTop, ∀ N V n m : ℕ, (N:ℝ) ≤ Real.exp (C*B) →
      (V:ℝ) ≤ Real.exp (101*B) → 0 < m →
      ∃ w : FrequencyTree (freqSet N) n → FrequencyTree (freqSet N) n → ℝ,
      (∀ s t, 0 ≤ w s t) ∧ (∑ s, ∑ t, w s t) ≤ Real.exp (205*(2:ℝ)^n*B) ∧
      ∀ s t, let Q := treeModulus (freqSet N) n s t
             0 < Q ∧ Q ≤ N^((2^(n+1)-1)*2*(n+1)) ∧
             (∀ p, p.Prime → N < p → p.Coprime Q) ∧
             ∀ [NeZero Q] (a b : Forks Factors n) (x y : ℤ),
               idealFrequency (freqSet N) V n m Q s t a b x y ≤ w s t := by
  filter_upwards [charge_room C hC,eventually_ge_atTop (1:ℝ)] with B h hb N V n m hn hv hm
  obtain ⟨D,hD⟩ := h
  obtain ⟨hf,hg⟩ := hD N hn
  refine ⟨freqCharge _ D V n,(fun _ _ => charge_nonneg ..),charge_power n hb hf hg hv,?_⟩
  intro s t Q
  exact ⟨pow_pos (pairBase_pos hf s t) _,treeModulus_le hf s t,
    fun _ hp hu => tree_coprime hf hp hu s t,fun a b x y => block_joint hf hm s t a b x y⟩

end
end Inverse47

-- IntegratedGain
/-!
Averaging the first input does not use up the spectator saving. The bounds are uniform for all first-input residues and for arbitrary fixed second inputs.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {n m Q N t R V : ℕ} {D c : ℝ} {C T P : Finset ℕ}
    {u v : Assignment S n m} {y : ℤ} {A : MasksFamily}

variable [∀ p : P, Fact p.val.Prime] [NeZero (massOf P)]

lemma integrated_spectators {W : ℝ}
    (hh : ∀ x, ‖uavg (crossProbe (P:=P) u v A C x y)‖ ≤ W) :
    ‖uavg (averagedSpectators (P:=P) u v A C y)‖ ≤ W := by
  unfold averagedSpectators
  rw [uavg_swap (fun z x => spectatorPart u v A C y x z)]
  refine norm_uavg_le fun x => ?_
  rw [show (fun z => spectatorPart u v A C y x z) =
    (fun z => (flag (inputNZ P x.val):ℂ) * crossProbe (P:=P) u v A C x.val y z) from rfl,
    uavg_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (flag_nn _)]
  exact (mul_le_mul (flag_le _) (hh _) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

lemma integrated_small (h : Masks T A) (hq : ∀ q ∈ P, Calm A c q)
    (ha : Compatible N t C P u v) (hm : 0 < m) :
    ‖uavg (averagedSpectators (P:=P) u v A C y)‖ ≤ 32^P.card :=
  integrated_spectators
    (fun _ => crossProbe_small h hq ha.one ha.two ha.fst ha.snd hm)

lemma integrated_gain (h : Masks T A) (hq : ∀ q ∈ P, Calm A c q) (hc : 0 ≤ c) (hc' : 40*c ≤ 1)
    (ha : Compatible N t C P u v) (hm : 0 < m) (hr : ¬Straight (relative u v)) :
    ‖uavg (averagedSpectators (P:=P) u v A C y)‖ ≤ 32^P.card * (40*c)^t :=
  integrated_spectators
    (fun _ => crossProbe_gain h hq hc hc' ha.one ha.two ha.fst ha.snd hm hr)

section
variable [NeZero Q]

lemma averagedFreq_scale (x : Slots n m → (ZMod Q)ˣ) :
    0 ≤ averagedFreq u v V y x ∧ averagedFreq u v V y x ≤ 1 :=
  ⟨uavg_nonneg (fun _ => flag_nn _),uavg_le (fun _ => flag_le _)⟩

lemma integrated_charge (B : FreqBudget S N D) (hm : 0 < m) (h : u.relabel = v.relabel) :
    uavg (averagedFreq (Q:=Q) u v V y) ≤ freqCharge S D V n u.freq v.freq := by
  unfold averagedFreq
  rw [uavg_swap (fun z x => freqPair u v V x y z)]
  exact uavg_le fun x => freqPair_charge B hm h x y

end

end
end Inverse47

-- BulkResidue
/-!
Combine the independent bulk residue coordinates using the registered Ostmann unit equivalence.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

def bulkQ (Q : ℕ) (P : Finset ℕ) :=
  ∏ i, bulkResidueModuli Q (fun p : P => p.val) i

def BulkCRT (Q : ℕ) (P : Finset ℕ) :=
  let r := bulkResidueModuli Q (fun p : P => p.val)
  Pairwise fun i j => (r i).Coprime (r j)

lemma bulkQ_eq (Q : ℕ) (P : Finset ℕ) : bulkQ Q P = Q*massOf P := by
  simp only [bulkQ,Fintype.prod_sum_type,bulkResidueModuli,Fintype.prod_unique]
  rw [massOf,←prod_attach P];rfl

variable {P : Finset ℕ} {Q N : ℕ}

lemma bulk_crt (hw : Wide Q N) (hp : primeList P) (hn : ∀ p ∈ P, N < p) :
    BulkCRT Q P := by
  rintro (i|i) (j|j) he
  · exact (he (congrArg Sum.inl (Subsingleton.elim i j))).elim
  · exact (hw _ (hp _ j.property) (hn _ j.property)).symm
  · exact hw _ (hp _ i.property) (hn _ i.property)
  · exact (Nat.coprime_primes (hp _ i.property) (hp _ j.property)).mpr
      (fun e => he (congrArg Sum.inr (Subtype.ext e)))

def splitUnits (J : Type) (hc : BulkCRT Q P) :
    (J → (ZMod (bulkQ Q P))ˣ) ≃ (J → (ZMod Q)ˣ) × PrimeSample P J :=
  bulkResidueEquiv Q (fun p : P => p.val) hc

variable {J : Type} (hc : BulkCRT Q P) (value : J → ℕ) (z : J → (ZMod (bulkQ Q P))ˣ)
    (hz : ∀ j, (value j:ZMod (bulkQ Q P)) = ↑(z j))

include hz in
lemma splitUnits_freq (i : J) : (((value i:ℤ):ZMod Q)) = ↑((splitUnits J hc z).1 i) := by
  rw [Int.cast_natCast]
  exact bulkResidueEquiv_frequency_lift Q (fun p : P => p.val) hc value z hz i

include hz in
lemma splitUnits_spect [∀ p : P, Fact p.val.Prime] :
    toSample P (fun i => (value i:ℤ)) = (splitUnits J hc z).2 := by
  funext p i
  apply zunit_of_eq
  rw [Int.cast_natCast]
  exact bulkResidueEquiv_spectator_lift Q (fun p : P => p.val) hc value z hz p i

end
end Inverse47

-- UniformBulk
/-!
The joint uniform unit model. It retains the joint frequency charge on a common assignment and the spectator power saving on a mixing permutation.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {S : Finset ℤ} {n m Q N t V : ℕ} {D c : ℝ} {C T P : Finset ℕ}
    {u v : Assignment S n m} {y : ℤ} {A : MasksFamily}
    [NeZero Q] [∀ p : P, Fact p.val.Prime] [NeZero (massOf P)]

def bulkKernel (u v : Assignment S n m) (V : ℕ) (A : MasksFamily) (C : Finset ℕ)
    (y : ℤ) (hc : BulkCRT Q P) (z : Slots n m → (ZMod (bulkQ Q P))ˣ) :=
  (averagedFreq u v V y (splitUnits _ hc z).1:ℂ) *
    averagedSpectators u v A C y (splitUnits _ hc z).2

variable [NeZero (bulkQ Q P)] (hc : BulkCRT Q P)

lemma kernel_avg :
    uavg (bulkKernel u v V A C y hc) =
      ((uavg (averagedFreq (Q:=Q) u v V y):ℝ):ℂ) *
      uavg (averagedSpectators (P:=P) u v A C y) := by
  let f := fun z : Slots n m → (ZMod Q)ˣ => (averagedFreq u v V y z:ℂ)
  let g := averagedSpectators (P:=P) u v A C y
  have he : uavg (bulkKernel u v V A C y hc) =
      uavg (fun z : (Slots n m → (ZMod Q)ˣ) × PrimeSample P (Slots n m) => f z.1*g z.2) :=
    uavg_transfer (splitUnits _ hc) fun _ => rfl
  rw [he,uavg_mul_sep f g]
  unfold f
  rw [uavg_ofReal]

lemma kernel_norm_avg :
    ‖uavg (bulkKernel u v V A C y hc)‖ =
      uavg (averagedFreq (Q:=Q) u v V y) *
      ‖uavg (averagedSpectators (P:=P) u v A C y)‖ := by
  rw [kernel_avg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (uavg_nonneg (fun z => (averagedFreq_scale z).1))]

theorem kernel_common (B : FreqBudget S N D) (h : Masks T A) (hq : ∀ q ∈ P, Calm A c q)
    (ha : Compatible N t C P u v) (hm : 0 < m) (hr : u.relabel = v.relabel) :
    ‖uavg (bulkKernel u v V A C y hc)‖ ≤ freqCharge S D V n u.freq v.freq * 32^P.card := by
  rw [kernel_norm_avg]
  exact mul_le_mul (integrated_charge B hm hr) (integrated_small h hq ha hm)
    (norm_nonneg _) (charge_nonneg ..)

theorem kernel_unmatched (h : Masks T A) (hq : ∀ q ∈ P, Calm A c q)
    (hc₀ : 0 ≤ c) (hc₁ : 40*c ≤ 1) (ha : Compatible N t C P u v)
    (hm : 0 < m) (hr : ¬Straight (relative u v)) :
    ‖uavg (bulkKernel u v V A C y hc)‖ ≤ 32^P.card * (40*c)^t := by
  rw [kernel_norm_avg]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (uavg_le (fun z => (averagedFreq_scale z).2))).trans (integrated_gain h hq hc₀ hc₁ ha hm hr)

end
end Inverse47

-- KernelSup
/-!
Pointwise control when taking a small error term through the joint kernel.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

lemma locPair_sup {q : ℕ} [Fact q.Prime] {U : Finset (ZMod q)}
    (hq : 3 ≤ q) (hU : U.card = (q+1)/2) (x y : ZMod q) :
    ‖locPair (spectrum U) x y‖ ≤ 2*(q:ℝ) := by
  have b (a : ZMod q) : ‖spectrum U a‖^2 ≤ 2*(q:ℝ) :=
    (single_le_sum (f:=fun i => ‖spectrum U i‖^2) (fun _ _ => sq_nonneg _)
      (mem_univ a)).trans (spectrum_bound hq hU)
  rw [locPair,norm_mul,RCLike.norm_conj]
  nlinarith only [b (x/(y-1)+x),b (x/(y-1)),
    sq_nonneg (‖spectrum U (x/(y-1)+x)‖-‖spectrum U (x/(y-1))‖)]

def oneSup (P : Finset ℕ) : ℝ := 2^P.card * massOf P
lemma oneSup_nn (P : Finset ℕ) : 0 ≤ oneSup P := by unfold oneSup; positivity

variable {I : Type} [Fintype I] {P T : Finset ℕ} {A : MasksFamily} {m : ℕ}
  [∀ p : P, Fact p.val.Prime]

lemma spectator_sup (h : Masks T A) (hp : ∀ p ∈ P, 3 ≤ p)
    (v : Views I) (x : PrimeSample P (I × Fin m)) :
    ‖spectator A v x‖ ≤ oneSup P := by
  rw [spectator,norm_prod]
  calc
    _ ≤ ∏ p : P, 2*(p.val:ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro p _
      rw [LocalView.sample,LocalView.value,oriented_norm]
      exact locPair_sup (hp _ p.property) (h _ (Fact.out : p.val.Prime)).2 _ _
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,oneSup,massOf,
        Nat.cast_prod,←prod_attach P (fun i => (i:ℝ))]
      rfl

variable {S : Finset ℤ} {n Q V : ℕ} {C : Finset ℕ}
    {u v : Assignment S n m} {y : ℤ}

lemma spectatorPart_sup (h : Masks T A) (hp : ∀ p ∈ P, 3 ≤ p)
    (x : ZMod (massOf P)) (z : PrimeSample P (Slots n m)) :
    ‖spectatorPart u v A C y x z‖ ≤ oneSup P ^ 2 := by
  rw [spectatorPart,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (flag_nn _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (flag_le _)).trans ?_
  rw [crossProbe,norm_mul,RCLike.norm_conj,sq]
  exact mul_le_mul (spectator_sup h hp _ _) (spectator_sup h hp _ _)
    (norm_nonneg _) (oneSup_nn _)

lemma kernel_sup [NeZero (massOf P)] [NeZero Q] (hc : BulkCRT Q P) (h : Masks T A)
    (hp : ∀ p ∈ P, 3 ≤ p) (z : Slots n m → (ZMod (bulkQ Q P))ˣ) :
    ‖bulkKernel u v V A C y hc z‖ ≤ oneSup P ^ 2 := by
  rw [bulkKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (averagedFreq_scale _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (averagedFreq_scale _).2).trans
    (norm_uavg_le fun x => spectatorPart_sup h hp x _)

end
end Inverse47

-- LawMap
/-!
Taking the image distribution of each independent draw preserves independence.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


namespace Law
variable {α β I : Type*} [Fintype α] [Fintype β] [Fintype I] [DecidableEq I]

lemma ext {μ ν : Law α} (h : ∀ a, μ.wt a = ν.wt a) : μ = ν := by
  cases μ
  cases ν
  cases funext h
  rfl

def image (μ : Law α) (g : α → β) : Law β where
  wt b := ∑ a, if g a = b then μ.wt a else 0
  nn b := sum_nonneg fun a _ => by split; exact μ.nn _; exact le_rfl
  total := by
    rw [sum_comm]
    simpa using μ.total

lemma integral_image (μ : Law α) (g : α → β) (f : β → ℂ) :
    (μ.image g).integral f = μ.integral (fun a => f (g a)) := by
  simp only [integral,image,Complex.ofReal_sum,sum_mul,apply_ite Complex.ofReal,
    Complex.ofReal_zero,ite_mul,zero_mul]
  rw [sum_comm]
  simp

lemma iid_image (μ : Law α) (g : α → β) :
    iid I (μ.image g) = (iid I μ).image (fun x => g ∘ x) := by
  refine Law.ext fun x => ?_
  simp only [image,iid,pi]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_ite_zero]
  simp only [mem_univ,forall_const]
  exact if_congr funext_iff.symm rfl rfl

lemma iid_integral_image (μ : Law α) (g : α → β) (f : (I → β) → ℂ) :
    (iid I (μ.image g)).integral f = (iid I μ).integral (fun a => f (g ∘ a)) := by
  rw [iid_image,integral_image]

end Law

end
end Inverse47

-- LawDistance
/-!
A linear bound for the change in a joint average under perturbation of the one-dimensional distributions.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


namespace Law
variable {α I : Type*} [Fintype α] [Fintype I] [DecidableEq I]

def gap (μ ν : Law α) := ∑ a, |μ.wt a - ν.wt a|

lemma gap_triangle (μ ν ρ : Law α) : μ.gap ρ ≤ μ.gap ν + ν.gap ρ := by
  unfold gap
  rw [←sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

lemma gap_nonneg (μ ν : Law α) : 0 ≤ μ.gap ν :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma integral_gap (μ ν : Law α) (f : α → ℂ) {B : ℝ} (h : ∀ a, ‖f a‖ ≤ B) :
    ‖μ.integral f - ν.integral f‖ ≤ μ.gap ν * B := by
  rw [integral,integral,gap,←sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [←sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

lemma gap_single {μ ν : I → Law α} (i : I) (h : ∀ j, j ≠ i → μ j = ν j) :
    (pi μ).gap (pi ν) = (μ i).gap (ν i) := by
  let g := fun j a => if j = i then |(μ j).wt a - (ν j).wt a| else (μ j).wt a
  calc
    _ = ∑ x : I → α, ∏ j, g j (x j) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [pi]
      rw [←mul_prod_erase _ (fun j => (μ j).wt (x j)) (mem_univ i),
        ←mul_prod_erase _ (fun j => (ν j).wt (x j)) (mem_univ i),
        ←mul_prod_erase _ (fun j => g j (x j)) (mem_univ i)]
      have hn : ∏ j ∈ univ.erase i, (ν j).wt (x j) =
          ∏ j ∈ univ.erase i, (μ j).wt (x j) :=
        prod_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]
      have hg : ∏ j ∈ univ.erase i, g j (x j) =
          ∏ j ∈ univ.erase i, (μ j).wt (x j) :=
        prod_congr rfl fun _ hj => ite_eq_right (mem_erase.mp hj).1
      rw [hn,hg,←sub_mul,abs_mul,abs_of_nonneg (prod_nonneg
        fun j (_ : j ∈ univ.erase i) => (μ j).nn (x j))]
      simp [g]
    _ = _ := by
      rw [←Fintype.prod_sum,←mul_prod_erase _ _ (mem_univ i)]
      have he : ∏ j ∈ univ.erase i, ∑ a, g j a = 1 := by
        refine prod_eq_one fun j hj => ?_
        simp only [g,ite_eq_right (mem_erase.mp hj).1,(μ j).total]
      rw [he,mul_one]
      simp [g,gap]

lemma gap_iid (μ ν : Law α) :
    (iid I μ).gap (iid I ν) ≤ Fintype.card I * μ.gap ν := by
  let l := fun (J : Finset I) (i : I) => if i ∈ J then ν else μ
  have step (J : Finset I) : (iid I μ).gap (pi (l J)) ≤ J.card * μ.gap ν := by
    induction J using Finset.induction_on with
    | empty => simp [l,iid,gap]
    | @insert i J hi ih =>
      have he : ∀ j, j ≠ i → l J j = l (insert i J) j := fun j hj => by simp [l,hj]
      refine (gap_triangle _ (pi (l J)) _).trans ?_
      rw [gap_single i he,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add ih (by simp [l,hi])
  simpa [l,iid] using step univ

end Law

end
end Inverse47

-- LawUniform
/-!
Adjoining an independent uniform finite variable to an arbitrary prior.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


namespace Law
variable {α β G I : Type*} [Fintype α] [Fintype β] [Fintype G] [Nonempty G]
    [Fintype I] [DecidableEq I]

def withUniform (μ : Law α) (G : Type*) [Fintype G] [Nonempty G] : Law (α × G) where
  wt x := μ.wt x.1 * (Fintype.card G:ℝ)⁻¹
  nn x := mul_nonneg (μ.nn _) (by positivity)
  total := by
    rw [Fintype.sum_prod_type]
    have h : (Fintype.card G:ℝ) ≠ 0 := by positivity
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_left_comm (Fintype.card G:ℝ),
      mul_inv_cancel₀ h,mul_one,μ.total]

lemma iid_uniform (μ : Law α) (f : (I → α) → (I → G) → ℂ) :
    (iid I (μ.withUniform G)).integral (fun x => f (Prod.fst ∘ x) (Prod.snd ∘ x)) =
      (iid I μ).integral (fun a => uavg (f a)) := by
  let g := fun x : (I → α) × (I → G) =>
    (((iid I μ).wt x.1:ℂ) * (Fintype.card (I → G):ℂ)⁻¹) * f x.1 x.2
  calc
    _ = ∑ x, g x := by
      unfold integral
      refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow I (fun _ => α) (fun _ => G))
        _ _ fun a => ?_
      simp only [g,iid,pi,withUniform,Equiv.arrowProdEquivProdArrow_apply,
        prod_mul_distrib,prod_const,card_univ,Complex.ofReal_mul,Complex.ofReal_pow,
        Complex.ofReal_inv,Complex.ofReal_natCast,Fintype.card_fun,Nat.cast_pow,inv_pow]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [integral,g,uavg,←mul_sum,mul_assoc]

lemma cell_uniform (μ : Law α) (c : α → β) (W : (I → β) → ℂ)
    (f : (I → G) → ℂ) :
    (iid I ((μ.image c).withUniform G)).integral (fun x => W (Prod.fst ∘ x) * f (Prod.snd ∘ x)) =
      (iid I μ).integral (fun x => W (c ∘ x)) * uavg f := by
  rw [iid_uniform (μ.image c) (fun a b => W a * f b), iid_integral_image]
  simp only [uavg_const_mul,integral,sum_mul,mul_assoc]

end Law

end
end Inverse47

-- CellReplacement
/-!
Finite replacement of a labelled prime sample by independent uniform residues, with an arbitrary bounded test of the cells.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


namespace Law
variable {α β G I : Type*} [Fintype α] [Fintype β] [Fintype G] [Nonempty G]
    [Fintype I] [DecidableEq I]

def defect (μ : Law α) (c : α → β) (r : α → G) :=
  (μ.image (fun a => (c a,r a))).gap ((μ.image c).withUniform G)

lemma cell_change (μ : Law α) (c : α → β) (r : α → G) (W : (I → β) → ℂ) (f : (I → G) → ℂ)
    {B D : ℝ} (hw : ∀ a, ‖W a‖ ≤ B) (hB : 0 ≤ B) (hf : ∀ z, ‖f z‖ ≤ D) (hD : 0 ≤ D) :
    ‖(iid I μ).integral (fun a => W (c ∘ a) * f (r ∘ a)) -
      (iid I μ).integral (fun a => W (c ∘ a)) * uavg f‖ ≤
        Fintype.card I * μ.defect c r * (B * D) := by
  let g := fun a => (c a,r a)
  let t := fun x : I → β × G => W (Prod.fst ∘ x) * f (Prod.snd ∘ x)
  rw [←cell_uniform μ c W f]
  have ht (x) : ‖t x‖ ≤ B*D := by
    rw [show t x = _ * _ from rfl,norm_mul]
    exact mul_le_mul (hw _) (hf _) (norm_nonneg _) hB
  have he := integral_gap (iid I (μ.image g)) (iid I ((μ.image c).withUniform G)) t ht
  rw [iid_integral_image] at he
  exact he.trans (mul_le_mul_of_nonneg_right (gap_iid _ _) (mul_nonneg hB hD))

lemma integral_sub_le (μ : Law α) {f g : α → ℂ} {B : ℝ} (h : ∀ a, ‖f a-g a‖ ≤ B) :
    ‖μ.integral f - μ.integral g‖ ≤ B := by
  have he : μ.integral f - μ.integral g = μ.integral (fun a => f a-g a) := by
    simp only [integral,mul_sub,sum_sub_distrib]
  rw [he]
  exact (norm_integral _ _).trans (μ.avg_le h)

omit [Fintype β] in
lemma approximate {c : α → β} {W : (I → α) → ℂ} {B δ : ℝ}
    (h : ∀ a b, c ∘ a = c ∘ b → ‖W a-W b‖ ≤ δ)
    (hw : ∀ a, ‖W a‖ ≤ B) (hB : 0 ≤ B) :
    ∃ T : (I → β) → ℂ, (∀ x, ‖T x‖ ≤ B) ∧ ∀ a, ‖W a - T (c ∘ a)‖ ≤ δ := by
  have ex (x : I → β) : ∃ t : ℂ, ‖t‖ ≤ B ∧ ∀ a, c ∘ a = x → ‖W a-t‖ ≤ δ := by
    by_cases he : ∃ a, c ∘ a = x
    · obtain ⟨a,rfl⟩ := he
      exact ⟨W a,hw a,fun b => h b a⟩
    · exact ⟨0,by simpa using hB,fun a ha => (he ⟨a,ha⟩).elim⟩
  choose T hT hT' using ex
  exact ⟨T,hT,fun a => hT' _ a rfl⟩


lemma cell_bound (μ : Law α) (c : α → β) (r : α → G)
    {W : (I → α) → ℂ} {f : (I → G) → ℂ}
    {B D δ : ℝ} (h : ∀ a b, c ∘ a = c ∘ b → ‖W a-W b‖ ≤ δ)
    (hw : ∀ a, ‖W a‖ ≤ B) (hB : 0 ≤ B) (hf : ∀ z, ‖f z‖ ≤ D) (hD : 0 ≤ D) :
    ‖(iid I μ).integral (fun a => W a * f (r ∘ a))‖ ≤
        B * ‖uavg f‖ + (δ + Fintype.card I * μ.defect c r * B) * D := by
  obtain ⟨T,ht,ht'⟩ := approximate h hw hB
  have hd := cell_change μ c r T f ht hB hf hD
  have he : ‖(iid I μ).integral (fun a => W a * f (r ∘ a)) -
      (iid I μ).integral (fun a => T (c ∘ a) * f (r ∘ a))‖ ≤ δ * D := by
    refine integral_sub_le _ (fun a => ?_)
    rw [←sub_mul,norm_mul]
    exact mul_le_mul (ht' _) (hf _) (norm_nonneg _) ((norm_nonneg _).trans (ht' a))
  have hj : ‖(iid I μ).integral (fun a => T (c ∘ a)) * uavg f‖ ≤ B * ‖uavg f‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_integral _ _).trans (avg_le _ (fun _ => ht _)))
      (norm_nonneg _)
  have aux (p q r : ℂ) : ‖p‖ ≤ ‖p-q‖ + ‖q-r‖ + ‖r‖ :=
    (norm_le_norm_sub_add p r).trans (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub p q r) _)
  exact (aux _ _ _).trans ((add_le_add (add_le_add he hd) hj).trans_eq (by ring))

end Law

end
end Inverse47

-- HarmonicLaw
/-!
Normalized reciprocal weights on a finite set of natural numbers.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


def harmonicLaw (P : Finset ℕ) (h : 0 < harmonic P) : Law P where
  wt p := ((p.val:ℝ)⁻¹) / harmonic P
  nn _ := by positivity
  total := by
    rw [←sum_div,←div_self h.ne']
    congr 1
    rw [harmonic,←sum_attach P]
    rfl

lemma harmonic_atom {P : Finset ℕ} (h : 0 < harmonic P) {m : ℕ} (hm : 0 < m)
    (hb : ∀ p ∈ P, (m:ℝ) ≤ p*harmonic P) (x : P) :
    (harmonicLaw P h).wt x ≤ (m:ℝ)⁻¹ := by
  change ((x.val:ℝ)⁻¹)/harmonic P ≤ _
  rw [div_eq_mul_inv,←mul_inv]
  simpa only [one_div] using one_div_le_one_div_of_le (Nat.cast_pos.mpr hm) (hb _ x.property)

lemma harmonic_integral {P : Finset ℕ} (h : 0 < harmonic P) (f : ℕ → ℂ) :
    (harmonicLaw P h).integral (fun p => f p) =
      (harmonic P:ℂ)⁻¹ * ∑ p ∈ P, (p:ℂ)⁻¹ * f p := by
  rw [Law.integral,←sum_attach P (fun p => (p:ℂ)⁻¹*f p),mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [harmonicLaw,Complex.ofReal_div,Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

lemma harmonic_avg {P : Finset ℕ} (h : 0 < harmonic P) (f : ℕ → ℝ) :
    (harmonicLaw P h).avg (fun p => f p) =
      (harmonic P)⁻¹ * ∑ p ∈ P, (p:ℝ)⁻¹ * f p := by
  rw [Law.avg,←sum_attach P (fun p => (p:ℝ)⁻¹*f p),mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [harmonicLaw]
  ring

end
end Inverse47

-- ResiduePrefix
/-!
The normalized nonprincipal character expansion controls discrepancy on a unit residue.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open DirichletCharacter

variable {q : ℕ} [NeZero q]
def classError (a : (ZMod q)ˣ) (p : ℕ) : ℝ :=
  (if (a:ZMod q) = p then 1 else 0) - (Fintype.card (ZMod q)ˣ:ℝ)⁻¹

def zeroMain (a : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ = 1 then 0 else χ ((a:ZMod q)⁻¹)

lemma error_transform (a : (ZMod q)ˣ) (p : ℕ) (hp : p.Coprime q) :
    (classError a p:ℂ) = uavg (fun χ : DirichletCharacter ℂ q =>
      zeroMain a χ * χ (p:ZMod q)) := by
  have hu : IsUnit ((a:ZMod q)⁻¹) := by
    rw [ZMod.inv_coe_unit];exact Units.isUnit _
  have he :
      ∑ χ : DirichletCharacter ℂ q, zeroMain a χ * χ (p:ZMod q) =
        (if (a:ZMod q) = p then (q.totient : ℂ) else 0) - 1 := by
    rw [←sum_char_inv_mul_char_eq ℂ a.isUnit,
      ←add_sum_erase _ (fun χ : DirichletCharacter ℂ q => χ ((a:ZMod q)⁻¹) * χ (p:ZMod q))
        (mem_univ 1),←add_sum_erase _ (fun χ => zeroMain a χ * χ (p:ZMod q)) (mem_univ 1),
      MulChar.one_apply hu,MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).mpr hp),
      one_mul,show zeroMain a 1 = 0 by simp [zeroMain],zero_mul,zero_add,add_sub_cancel_left]
    exact sum_congr rfl fun χ hχ => by rw [zeroMain,ite_eq_right (mem_erase.mp hχ).1]
  have hq : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [uavg,he,←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity,
    classError,ZMod.card_units_eq_totient,Complex.ofReal_sub,Complex.ofReal_inv,
    Complex.ofReal_natCast,mul_sub]
  split <;> simp [hq]

lemma error_sum (a : (ZMod q)ˣ) (U : Finset ℕ) (hU : ∀ p ∈ U, p.Coprime q)
    {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖∑ p ∈ U, χ (p:ZMod q)‖ ≤ H) :
    |∑ p ∈ U, classError a p| ≤ H := by
  have he : ((∑ p ∈ U, classError a p : ℝ):ℂ) = uavg (fun χ =>
      zeroMain a χ * ∑ p ∈ U, χ (p:ZMod q)) := by
    rw [Complex.ofReal_sum]
    simp only [uavg,mul_sum]
    rw [sum_comm (s:=univ) (t:=U)]
    refine sum_congr rfl fun p hp => ?_
    rw [error_transform a p (hU p hp),uavg,mul_sum]
  rw [←Real.norm_eq_abs,←Complex.norm_real,he]
  refine norm_uavg_le fun χ => ?_
  by_cases e : χ = 1
  · simpa [zeroMain,e] using hH
  · rw [zeroMain,ite_eq_right e,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (h χ e)

end
end Inverse47

-- AbsAbel
/-!
Two-sided reciprocal weighted Abel summation.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


lemma abs_abel (f : ℕ → ℝ) {a b : ℕ} {H : ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hH : 0 ≤ H)
    (h : ∀ n : ℕ, a ≤ n → n ≤ b → |∑ i ∈ Icc a n, f i| ≤ H * Real.sqrt n) :
    |∑ i ∈ Icc a b, f i / i| ≤ 2*H/Real.sqrt a := by
  refine abs_le.mpr ⟨neg_le.mp ?_,harmonicAbel f hab ha hH fun n hn hk =>
    (abs_le.mp (h n hn hk)).2⟩
  have aux := harmonicAbel (fun n => -f n) hab ha hH (fun n hn hk => by
    rw [sum_neg_distrib]
    exact neg_le.mp (abs_le.mp (h n hn hk)).1)
  simpa only [neg_div,sum_neg_distrib] using aux

end
end Inverse47

-- ResidueBands
/-!
Uniform reciprocal-prime mass estimates over all large intervals and all unit classes. Uses the registered twisted prime sum bound.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open GoldbachPowers113.Twist

lemma class_prefix : ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (a n X : ℕ),
    3 ≤ a → a ≤ n → 1 ≤ Real.log a → n ≤ X → q < a →
    |∑ p ∈ primeBand a n, classError u p| ≤ C*(Real.log X)^3*Real.sqrt n := by
  obtain ⟨C,hC,h⟩ := prime_twist_interval
  refine ⟨243*C,by positivity,?_⟩
  intro q hq u a n X ha han hl hn hqa
  have h0 : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hn1 := Real.log_le_log h0 (Nat.cast_le.mpr han)
  have hn2 := Real.log_le_log (h0.trans_le (Nat.cast_le.mpr han)) (Nat.cast_le.mpr hn)
  have hq' : q ≤ 4*X^5 := by
    have : X ≤ X^5 := Nat.le_self_pow (by decide) _
    omega
  have hr := log_modulus hq' (NeZero.pos q) (by omega) hn (by omega)
  have hu : 0 < Real.log X := by linarith
  refine error_sum u _ ?_ (by positivity) ?_
  · intro p hp
    obtain ⟨hpa,_,hp⟩ := primeBand_mem.mp hp
    exact (Nat.coprime_of_lt_prime (NeZero.ne q) (hqa.trans_le hpa) hp)
  intro χ hχ
  have h' := h χ 0 a n hχ ha han hl
  simp only [Complex.ofReal_zero,mul_zero,Complex.cpow_zero,mul_one,abs_zero,zero_add,one_mul] at h'
  calc
    _ ≤ _ := h'
    _ ≤ (3*Real.log X)*(C*Real.sqrt n*(9*Real.log X)^2) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr.1 hr.2 2) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

def ClassControl (C : ℝ) :=
    ∀ {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (a b X : ℕ),
      3 ≤ a → a ≤ b → 1 ≤ Real.log a → b ≤ X → q < a →
      |∑ p ∈ primeBand a b, classError u p / p| ≤ C*(Real.log X)^3/Real.sqrt a

theorem actualClassControl : ∃ C : ℝ, 0 < C ∧ ClassControl C := by
  obtain ⟨C,hC,h⟩ := class_prefix
  refine ⟨2*C,by positivity,?_⟩
  intro q hq u a b X ha hab hl hb hqa
  have hX := Real.log_pos (show 1 < (X:ℝ) by exact_mod_cast (show 1 < X by omega))
  have h' := abs_abel (fun p => if p.Prime then classError u p else 0) hab (by omega)
    (show 0 ≤ C*(Real.log X)^3 by positivity)
    (fun n hn hk => by rw [← sum_filter]; exact h u a n X ha hn hl (hk.trans hb) hqa)
  rw [primeBand,sum_filter,mul_assoc]
  simpa only [ite_div,zero_div] using h'

end
end Inverse47

-- CellDefect
/-!
Reduction of total residue error to the signed errors on individual cells.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {q : ℕ} [NeZero q] {P : Finset ℕ} {β : Type*} [Fintype β] [DecidableEq β]

lemma cell_diff (h : 0 < harmonic P) (c : ℕ → β) (r : P → (ZMod q)ˣ)
    (hr : ∀ p : P, (r p : ZMod q) = p.val) (b : β) (u : (ZMod q)ˣ) :
    ((harmonicLaw P h).image (fun p => (c p.val,r p))).wt (b,u) -
    (((harmonicLaw P h).image (fun p => c p.val)).withUniform (ZMod q)ˣ).wt (b,u) =
      (∑ p ∈ P with c p = b, classError u p / p) / harmonic P := by
  simp only [Law.image,Law.withUniform,harmonicLaw]
  rw [sum_mul,←sum_sub_distrib,sum_filter,←sum_attach P, sum_div]
  refine sum_congr rfl fun p _ => ?_
  have he : (u:ZMod q) = p.val ↔ r p = u := by rw [←hr,eq_comm,Units.ext_iff]
  simp only [Prod.mk.injEq,classError,he]
  by_cases hj : c p.val = b
  · by_cases hu : r p = u
    · simp [hj,hu]; ring
    · simp [hj,hu]; ring
  · simp [hj]

lemma defect_bound (h : 0 < harmonic P) (c : ℕ → β) (r : P → (ZMod q)ˣ)
    (hr : ∀ p : P, (r p : ZMod q) = p.val) {D : ℝ}
    (hd : ∀ b u, |∑ p ∈ P with c p = b, classError (q:=q) u p / p| ≤ D) :
    (harmonicLaw P h).defect (fun p => c p.val) r ≤
       Fintype.card β * (Fintype.card (ZMod q)ˣ : ℝ) * (D / harmonic P) := by
  rw [Law.defect,Law.gap,Fintype.sum_prod_type,mul_assoc]
  refine (sum_le_sum (g:=fun _ => ∑ _ : (ZMod q)ˣ, D/harmonic P)
    (fun b _ => sum_le_sum fun u _ => ?_)).trans_eq ?_
  · rw [cell_diff h c r hr,abs_div,abs_of_pos h]
    exact div_le_div_of_nonneg_right (hd b u) h.le
  · simp

end
end Inverse47

-- CellIntervals
/-!
Monotone cell coordinates cut the bulk prime band into intervals, including empty cells.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {a b X q : ℕ} [NeZero q] {β : Type*} [LinearOrder β] {c : ℕ → β}
    {C : ℝ}

lemma cell_interval (hc : MonotoneOn c (primeBand a b : Set ℕ)) (k : β)
    (h : ((primeBand a b).filter (fun p => c p = k)).Nonempty) :
    ∃ i j, a ≤ i ∧ i ≤ j ∧ j ≤ b ∧
      ((primeBand a b).filter (fun p => c p = k)) = primeBand i j := by
  let U := (primeBand a b).filter (fun p => c p = k)
  let i := U.min' h
  let j := U.max' h
  have hi : i ∈ U := min'_mem _ _
  have hj : j ∈ U := max'_mem _ _
  obtain ⟨hi',hi''⟩ := mem_filter.mp hi
  obtain ⟨hj',hj''⟩ := mem_filter.mp hj
  have hai := (primeBand_mem.mp hi').1
  have hjb := (primeBand_mem.mp hj').2.1
  refine ⟨i,j,hai,le_max' _ _ hi,hjb,?_⟩
  ext p
  constructor
  · intro hp
    exact primeBand_mem.mpr ⟨min'_le _ _ hp,le_max' _ _ hp,
      (primeBand_mem.mp (mem_filter.mp hp).1).2.2⟩
  intro hp
  obtain ⟨hip,hpj,hp'⟩ := primeBand_mem.mp hp
  have hb := primeBand_mem.mpr ⟨hai.trans hip,hpj.trans hjb,hp'⟩
  exact mem_filter.mpr ⟨hb,le_antisymm ((hc hb hj' hpj).trans_eq hj'')
    (hi''.symm.trans_le (hc hi' hb hip))⟩

lemma cell_error (hc : MonotoneOn c (primeBand a b : Set ℕ))
    (h : ClassControl C) (hC : 0 < C) (ha : 3 ≤ a) (hl : 1 ≤ Real.log a) (hb : b ≤ X)
    (hX : 2 ≤ X) (hq : q < a) (k : β) (u : (ZMod q)ˣ) :
    |∑ p ∈ primeBand a b with c p = k, classError u p / p| ≤
      C*(Real.log X)^3 / Real.sqrt a := by
  have hx : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases he : ((primeBand a b).filter (fun p => c p = k)).Nonempty
  · obtain ⟨i,j,hai,hij,hjb,he⟩ := cell_interval hc k he
    rw [he]
    have ha0 : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hl' := hl.trans (Real.log_le_log ha0 (Nat.cast_le.mpr hai))
    exact (h u i j X (ha.trans hai) hij hl' (hjb.trans hb) (hq.trans_le hai)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr hai)))
  · rw [not_nonempty_iff_eq_empty.mp he,sum_empty,abs_zero]
    positivity

def bandUnit (h : q < a) (p : primeBand a b) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime p.val (Nat.coprime_of_lt_prime (NeZero.ne q)
    (h.trans_le (primeBand_mem.mp p.property).1) (primeBand_mem.mp p.property).2.2)

lemma bandUnit_coe (h : q < a) (p : primeBand a b) :
    (bandUnit h p : ZMod q) = p.val := ZMod.coe_unitOfCoprime _ _

end
end Inverse47

-- LogCells
/-!
A fixed mesh in the logarithm, used only in the estimates. The original probability law is unchanged.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


abbrev Cells (b : ℕ) (T : ℝ) := Fin (⌊T * Real.log b⌋₊ + 1)
def logCell (b : ℕ) (T : ℝ) (p : ℕ) : Cells b T :=
  ⟨min ⌊T*Real.log p⌋₊ ⌊T*Real.log b⌋₊,Nat.lt_succ_of_le (min_le_right _ _)⟩

variable {a b q p s : ℕ} {T C : ℝ}

lemma logCell_mono (h : 0 < T) : MonotoneOn (logCell b T) (primeBand a b : Set ℕ) := by
  intro p hp r _ hpr
  have hp' := (primeBand_mem.mp hp).2.2.pos
  exact min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hp') (by exact_mod_cast hpr)) h.le)) le_rfl

lemma logCell_val (h : 0 < T) (hp : p ∈ primeBand a b) :
    (logCell b T p).val = ⌊T * Real.log p⌋₊ :=
  min_eq_left (Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log
    (Nat.cast_pos.mpr (primeBand_mem.mp hp).2.2.pos)
    (Nat.cast_le.mpr (primeBand_mem.mp hp).2.1)) h.le))

lemma logCell_close (h : 0 < T) (hp : p ∈ primeBand a b) (hs : s ∈ primeBand a b)
    (he : logCell b T p = logCell b T s) :
    |Real.log p - Real.log s| ≤ T⁻¹ := by
  have hj := congrArg Fin.val he
  rw [logCell_val h hp,logCell_val h hs] at hj
  have he' (r : ℕ) (hr : r ∈ primeBand a b) : 0 ≤ T * Real.log r :=
    mul_nonneg h.le (Real.log_nonneg (by exact_mod_cast (primeBand_mem.mp hr).2.2.pos))
  have hi := Nat.floor_le (he' p hp)
  have hl := Nat.lt_floor_add_one (T * Real.log p)
  rw [hj] at hi hl
  have hk := Nat.floor_le (he' s hs)
  have hu := Nat.lt_floor_add_one (T * Real.log s)
  rw [←one_div,le_div_iff₀ h,mul_comm,←abs_of_pos h,←abs_mul,mul_sub]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma logCell_count (h : 0 < T) (hb : 1 ≤ b) :
    (Fintype.card (Cells b T):ℝ) ≤ T * Real.log b + 1 := by
  unfold Cells
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  gcongr
  exact Nat.floor_le (mul_nonneg h.le (Real.log_nonneg (by exact_mod_cast hb)))

end
end Inverse47

-- PrimeReplace
/-!
An explicit deterministic error term for replacing bulk primes in an arbitrary signed weighted sample.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {I : Type*} [Fintype I] [DecidableEq I] {a b q : ℕ} [NeZero q] {C T : ℝ}

def cellCost (a b q : ℕ) (C T : ℝ) :=
  (T * Real.log b + 1) * q * (C*(Real.log b)^3/Real.sqrt a)

def BulkRange (a b : ℕ) : Prop :=
  3 ≤ a ∧ a ≤ b ∧ 1 ≤ Real.log a ∧ 1 ≤ harmonic (primeBand a b)

lemma BulkRange.pos (ha : BulkRange a b) : 0 < harmonic (primeBand a b) :=
  zero_lt_one.trans_le ha.2.2.2

def bulkLaw (ha : BulkRange a b) := harmonicLaw (primeBand a b) ha.pos

lemma cell_defect (h : ClassControl C) (hC : 0 < C) (ht : 0 < T)
    (ha : BulkRange a b) (hq : q < a) :
    (bulkLaw ha).defect (fun p => logCell b T p.val) (bandUnit hq) ≤
      cellCost a b q C T := by
  have hb := ha.1.trans ha.2.1
  have hu : 2 ≤ b := by omega
  have hl := Real.log_pos (show 1 < (b:ℝ) by exact_mod_cast hu)
  refine (defect_bound ha.pos _ _ (bandUnit_coe hq)
    (cell_error (logCell_mono ht) h hC ha.1 ha.2.2.1 le_rfl hu hq)).trans ?_
  rw [ZMod.card_units_eq_totient,cellCost]
  apply mul_le_mul _ (div_le_self (by positivity) ha.2.2.2) (by have := ha.pos;positivity)
    (by positivity)
  exact mul_le_mul (logCell_count ht (by omega)) (Nat.cast_le.mpr (Nat.totient_le q))
    (by positivity) (by positivity)

def OnCells (W : (I → primeBand a b) → ℂ) (T δ : ℝ) :=
  ∀ x y, (∀ i, |Real.log (x i).val - Real.log (y i).val| ≤ T⁻¹) → ‖W x - W y‖ ≤ δ

theorem replace_primes (h : ClassControl C) (hC : 0 < C) (ht : 0 < T) (ha : BulkRange a b)
    (hq : q < a) {W : (I → primeBand a b) → ℂ} {f : (I → (ZMod q)ˣ) → ℂ}
    {B D δ : ℝ} (hw : OnCells W T δ) (hW : ∀ x, ‖W x‖ ≤ B) (hB : 0 ≤ B)
    (hf : ∀ z, ‖f z‖ ≤ D) (hD : 0 ≤ D) :
    ‖(Law.iid I (bulkLaw ha)).integral (fun x => W x * f (bandUnit hq ∘ x))‖ ≤
        B * ‖uavg f‖ + (δ + Fintype.card I * cellCost a b q C T * B) * D := by
  have he (x y : I → primeBand a b)
      (he : (fun p : primeBand a b => logCell b T p.val) ∘ x =
        (fun p : primeBand a b => logCell b T p.val) ∘ y) : ‖W x-W y‖ ≤ δ :=
    hw x y (fun i => logCell_close ht (x i).property (y i).property (congrFun he i))
  refine (Law.cell_bound (bulkLaw ha) _ (bandUnit hq) he hW hB hf hD).trans ?_
  gcongr
  exact cell_defect h hC ht ha hq

end
end Inverse47

-- BulkIntegers
/-!
Realization of the independent prime prior by integers and reduction at the larger pivot primes.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {a b q : ℕ} {I : Type} {P : Finset ℕ}

abbrev bulkInt (p : primeBand a b) : ℤ := p.val
def bulkValues [Fintype I] (x : I → primeBand a b) := univ.image fun i => (x i).val

lemma bulkValues_sub [Fintype I] (x : I → primeBand a b) : bulkValues x ⊆ primeBand a b := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact (x i).property

lemma bulkValues_card [Fintype I] (x : I → primeBand a b) :
    (bulkValues x).card ≤ Fintype.card I := card_image_le.trans_eq (card_univ)

lemma bulkInt_nonzero (h : ∀ q ∈ P, b < q) : bulkNZ P (@bulkInt a b) := by
  intro q hq p
  dsimp only [bulkInt]
  rw [Int.cast_natCast]
  have hi := primeBand_mem.mp p.property
  have hl := hi.2.1.trans_lt (h q hq)
  exact (ZMod.val_ne_zero _).mp (by rw [ZMod.val_cast_of_lt hl];exact hi.2.2.ne_zero)

lemma bulkInt_injective (h : b < q) :
    Function.Injective (fun p : primeBand a b => (bulkInt p:ZMod q)) := by
  intro p s he
  simp only [bulkInt,Int.cast_natCast] at he
  have he' := congrArg ZMod.val he
  rw [ZMod.val_cast_of_lt ((primeBand_mem.mp p.property).2.1.trans_lt h),
    ZMod.val_cast_of_lt ((primeBand_mem.mp s.property).2.1.trans_lt h)] at he'
  exact Subtype.ext he'

lemma bulk_atom (ha : BulkRange a b) (p : primeBand a b) :
    (bulkLaw ha).wt p ≤ (a:ℝ)⁻¹ :=
  harmonic_atom ha.pos (show 0 < a from lt_of_lt_of_le (by decide : 0 < 3) ha.1)
    (fun s hs => (Nat.cast_le.mpr (primeBand_mem.mp hs).1).trans
      (le_mul_of_one_le_right (by positivity) ha.2.2.2)) _

end
end Inverse47

-- LawIndependence
/-!
Independent draws. A union bound for all label collisions.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


namespace Law
variable {α I : Type*} [Fintype α] [Fintype I] [DecidableEq I]
lemma pi_avg_prod (μ : I → Law α) (f : I → α → ℝ) :
    (pi μ).avg (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).avg (f i) := by
  simp only [avg,pi,←prod_mul_distrib]
  rw [Fintype.prod_sum]

lemma pi_avg_pair (μ : I → Law α) {i j : I} (h : i ≠ j) (f g : α → ℝ) :
    (pi μ).avg (fun x => f (x i)*g (x j)) = (μ i).avg f * (μ j).avg g := by
  let k := fun r a => (if r = i then f a else 1)*(if r = j then g a else 1)
  have he (x : I → α) : ∏ r, k r (x r) = f (x i)*g (x j) := by
    simp only [k,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]
  have hf (r) : (μ r).avg (k r) =
      (if r=i then (μ r).avg f else 1) * (if r=j then (μ r).avg g else 1) := by
    by_cases hi : r=i
    · subst r;simp [k,h]
    by_cases hj : r=j
    · subst r;simp [k,h.symm]
    simp [k,hi,hj,avg_const]
  have hp := pi_avg_prod μ k
  simpa only [he,hf,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true] using hp

lemma pi_eq_prob (μ : I → Law α) {i j : I} (h : i ≠ j) :
    (pi μ).avg (fun x => flag (x i = x j)) = ∑ a, (μ i).wt a * (μ j).wt a := by
  let f := fun a b : α => if a=b then (1:ℝ) else 0
  have hs (x : I → α) : flag (x i=x j) = ∑ a, f a (x i)*f a (x j) := by
    simp [f,flag,eq_comm]
  have he (a : α) (ν : Law α) : ν.avg (f a) = ν.wt a := by
    simp [f,avg]
  simp only [hs]
  rw [avg_sum (pi μ) (fun a x => f a (x i)*f a (x j))]
  exact sum_congr rfl fun a _ => by rw [pi_avg_pair μ h,he,he]

lemma pi_eq_bound (μ : I → Law α) {B : ℝ} (h : ∀ i a, (μ i).wt a ≤ B)
    {i j : I} (hne : i ≠ j) :
    (pi μ).avg (fun x => flag (x i = x j)) ≤ B := by
  rw [pi_eq_prob μ hne]
  exact (sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (h i a) ((μ j).nn a))).trans_eq
    (by rw [←mul_sum,total,mul_one])

end Law

end
end Inverse47

-- LawClash
/-!
Cost of restoring prime lists with repeated labels during a signed average.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


namespace Law
variable {α I : Type*} [Fintype α] [Fintype I] [DecidableEq I]

lemma pi_clash (μ : I → Law α) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i a, (μ i).wt a ≤ B) :
    (pi μ).avg (fun x => flag (¬ Function.Injective x)) ≤ (Fintype.card I:ℝ)^2 * B := by
  let f := fun (p : I × I) (x : I → α) => flag (p.1 ≠ p.2 ∧ x p.1 = x p.2)
  have he (p : I × I) : (pi μ).avg (f p) ≤ B := by
    by_cases hp : p.1 = p.2
    · simpa [f,hp,flag,avg_const] using hb
    simpa [f,hp] using pi_eq_bound μ h hp
  refine ((pi μ).avg_mono (g:=fun x => ∑ p, f p x) fun x => ?_).trans
    (((pi μ).avg_sum_le f he).trans_eq (by rw [Fintype.card_prod,Nat.cast_mul,sq]))
  by_cases hx : Function.Injective x
  · simp only [flag,hx,not_true_eq_false,ite_false]
    exact sum_nonneg fun _ _ => flag_nn _
  have hb' := hx
  unfold Function.Injective at hb'
  push Not at hb'
  obtain ⟨i,j,he,hne⟩ := hb'
  exact (show flag (¬Function.Injective x) ≤ f (i,j) x by simp [f,hx,he,hne]).trans
    (single_le_sum (f:=fun p => f p x) (fun _ _ => flag_nn _) (mem_univ _))

lemma norm_integral_gap (μ : Law α) {f g : α → ℂ} {w : α → ℝ}
    (h : ∀ x, ‖f x - g x‖ ≤ w x) :
    ‖μ.integral f - μ.integral g‖ ≤ μ.avg w := by
  rw [show μ.integral f - μ.integral g = μ.integral (fun x => f x - g x) by
    simp only [integral,mul_sub,sum_sub_distrib]]
  exact (norm_integral _ _).trans (μ.avg_mono h)

lemma pi_remove_clash (μ : I → Law α) {B D δ : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D) (he : 0 ≤ δ)
    (h : ∀ i a, (μ i).wt a ≤ B) {f g : (I → α) → ℂ} (hg : ∀ x, ‖g x‖ ≤ D)
    (hf : ∀ x, ¬ Function.Injective x → f x = 0)
    (hm : ∀ x, Function.Injective x → ‖f x-g x‖ ≤ δ) :
    ‖(pi μ).integral f - (pi μ).integral g‖ ≤ δ + (Fintype.card I:ℝ)^2 * B * D := by
  have hu (x) : ‖f x-g x‖ ≤ δ + flag (¬Function.Injective x) * D := by
    by_cases hx : Function.Injective x
    · exact (hm _ hx).trans (le_add_of_nonneg_right (mul_nonneg (flag_nn _) hd))
    · simp only [hf x hx,zero_sub,norm_neg,flag,ite_eq_left hx,one_mul]
      exact (hg _).trans (le_add_of_nonneg_left he)
  refine (norm_integral_gap (pi μ) hu).trans ?_
  rw [avg_add,avg_const,show (pi μ).avg (fun x => flag (¬Function.Injective x)*D) =
    (pi μ).avg (fun x => flag (¬Function.Injective x))*D by simp only [avg,sum_mul,mul_assoc]]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (pi_clash μ hb h) hd) _

end Law

end
end Inverse47

-- EnergyStability
/-!
Pointwise stability of the active energy across the bulk band.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


lemma near_product {α : Type*} (P : Finset α) (f : α → ℝ)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 2) (h : ∀ i ∈ P, |f i - 1| ≤ δ) :
    |(∏ i ∈ P, f i) - 1| ≤ 4^P.card * δ := by
  induction P using Finset.induction_on with
  | empty => simpa using hd
  | @insert i P hi ih =>
    have hx := h i (mem_insert_self _ _)
    have hu := ih (fun _ hj => h _ (mem_insert_of_mem hj))
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ]
    have hf : |f i| ≤ 3 := abs_le.mpr (by constructor <;> linarith only [hd',(abs_le.mp hx).1,
      (abs_le.mp hx).2])
    calc
      _ = |f i * ((∏ j ∈ P, f j)-1) + (f i-1)| := by congr 1; ring
      _ ≤ |f i| * |(∏ j ∈ P, f j)-1| + |f i-1| := by rw [←abs_mul];exact abs_add_le _ _
      _ ≤ 3*(4^P.card*δ) + 4^P.card*δ := add_le_add
        (mul_le_mul hf hu (abs_nonneg _) (by norm_num))
        (hx.trans (le_mul_of_one_le_left hd (one_le_pow₀ (by norm_num))))
      _ = _ := by ring

variable {T C E G : Finset ℕ} {A : MasksFamily} {a b : ℕ}

lemma activeMean_bound (h : Masks T A) (G : Finset ℕ) {q : ℕ} (hq : q.Prime) (hp : 3 ≤ q) :
    |activeMean A G q| ≤ 3 := by
  have := Fact.mk hq
  have he := abs_le.mp (active_bound h G hp)
  have hu : 4/(q:ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [show (3:ℝ) ≤ q by exact_mod_cast hp]
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,hu]

lemma meanPart_bound (h : Masks T A) (G : Finset ℕ) (hp : primeList E) (he : ∀ q ∈ E, 3 ≤ q) :
    |meanPart A G E| ≤ 3^E.card := by
  rw [meanPart,abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun q hq =>
    activeMean_bound h G (hp q hq) (he q hq))).trans_eq (prod_const _)

lemma meanPart_close (h : Masks T A) (G : Finset ℕ) (ha : BulkRange a b)
    (he : E ⊆ primeBand a b) :
    |meanPart A G E - 1| ≤ 4^E.card * (4/(a:ℝ)) := by
  have hl := ha.1
  refine near_product E _ (by positivity) ?_ ?_
  · have hv : (3:ℝ) ≤ a := by exact_mod_cast hl
    rw [div_le_iff₀ (by linarith only [hv])]
    linarith only [hv]
  intro q hq
  obtain ⟨hqa,_,hp⟩ := primeBand_mem.mp (he hq)
  have := Fact.mk hp
  exact (active_bound h G (hl.trans hqa)).trans
    (div_le_div_of_nonneg_left (by norm_num)
      (by exact_mod_cast (show 0 < a by omega)) (Nat.cast_le.mpr hqa))

end
end Inverse47

-- BulkPerturb
/-!
Remove bulk energy, repeated labels and pivot factors while retaining an arbitrary bounded complex multiplier.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {a b n m N t : ℕ} {S : Finset ℤ} {D : ℝ} {C P T : Finset ℕ}
    {u v : Assignment S n m} {y : ℤ} {A : MasksFamily}

abbrev bulkDraws (I : Type) [Fintype I] [DecidableEq I] (ha : BulkRange a b) :=
  Law.iid I (bulkLaw ha)

def changeCost (u v : Assignment S n m) (a : ℕ) : ℝ :=
  (4:ℝ)^Fintype.card (Slots n m) * (4/a) +
    (Fintype.card (Slots n m):ℝ)^2 * (a:ℝ)⁻¹ +
    ∑ q ∈ pivotSet u v, allowance u v a q

lemma pivot_contract (B : FreqBudget S N D) (huv : Compatible N t C P u v)
    (hy : inputNZ (pivotSet u v) y) (ha : BulkRange a b) (hb : ∀ q ∈ pivotSet u v, b < q)
    {f : (Slots n m → primeBand a b) → ℂ} {R : ℝ}
    (hr : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) :
    ‖(bulkDraws _ ha).integral (fun x => (pivotRatio u v y (bulkInt ∘ x):ℂ)*f x)‖ ≤
      ‖(bulkDraws _ ha).integral f‖ + R * ∑ q ∈ pivotSet u v, allowance u v a q := by
  have hp := pivot_replacement B huv.one huv.two hy (fun _ => bulkLaw ha)
    (show 0 < a from lt_of_lt_of_le (by decide : 0 < 3) ha.1) (fun _ => bulk_atom ha)
    bulkInt (bulkInt_nonzero hb) (fun q hq => bulkInt_injective (hb q hq)) f hr hf
  rw [add_comm]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add hp ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (pivotSymbol_bound _ _)

lemma band_mean_close (h : Masks T A) (ha : BulkRange a b) (G : Finset ℕ)
    (x : Slots n m → primeBand a b) :
    |meanPart A G (bulkValues x)-1| ≤ (4:ℝ)^Fintype.card (Slots n m) * (4/a) :=
  (meanPart_close h G ha (bulkValues_sub x)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (bulkValues_card x))
      (by positivity))

theorem bulk_perturb (B : FreqBudget S N D) (huv : Compatible N t C P u v)
    (hy : inputNZ (pivotSet u v) y) (ha : BulkRange a b) (hb : ∀ q ∈ pivotSet u v, b < q)
    (h : Masks T A) (G : (Slots n m → primeBand a b) → Finset ℕ)
    {f g : (Slots n m → primeBand a b) → ℂ} {R : ℝ}
    (hr : 0 ≤ R) (hf : ∀ x, ‖f x‖ ≤ R) (hg : ∀ x, ¬ Function.Injective x → g x = 0)
    (he : ∀ x, Function.Injective x → g x =
      (meanPart A (G x) (bulkValues x):ℂ) * ((pivotRatio u v y (bulkInt ∘ x):ℂ)*f x)) :
    ‖(bulkDraws _ ha).integral g‖ ≤ ‖(bulkDraws _ ha).integral f‖ + changeCost u v a * R := by
  let j := fun x => (pivotRatio u v y (bulkInt ∘ x):ℂ)*f x
  have hj (x) : ‖j x‖ ≤ R := by
    unfold j
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pivotRatio_bound B huv.one huv.two hy
      (fun q hq i => bulkInt_nonzero hb q hq (x i)))).trans (hf x)
  have hd (x) (hx : Function.Injective x) : ‖g x - j x‖ ≤
      ((4:ℝ)^Fintype.card (Slots n m)*(4/a))*R := by
    rw [he x hx,show (pivotRatio u v y (bulkInt ∘ x):ℂ)*f x = j x from rfl,
      ←sub_one_mul,←Complex.ofReal_one,←Complex.ofReal_sub,norm_mul,Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul (band_mean_close h ha _ x) (hj _) (norm_nonneg _) (by positivity)
  have hc := Law.pi_remove_clash (fun _ => bulkLaw ha) (by positivity) hr (by positivity)
    (fun _ => bulk_atom ha) hj hg hd
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hc
    (pivot_contract B huv hy ha hb hr hf)).trans_eq ?_)
  unfold changeCost
  ring

end
end Inverse47

-- BulkEstimate
/-!
A single signed estimate carrying the two histories, compensation primes and actual reciprocal bulk priors.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {a b n m N t Q V : ℕ} {S : Finset ℤ} {D L T δ R : ℝ} {C P U : Finset ℕ}
    {u v : Assignment S n m} {y : ℤ} {A : MasksFamily}
    [NeZero Q] [∀ p : P, Fact p.val.Prime] [NeZero (massOf P)] [NeZero (bulkQ Q P)]

def jointCost (u v : Assignment S n m) (a b Q : ℕ) (P : Finset ℕ) (L T δ R : ℝ) :=
  (δ + Fintype.card (Slots n m) * cellCost a b (bulkQ Q P) L T * R +
    changeCost u v a * R) * oneSup P ^ 2

def primeModel (u v : Assignment S n m) (V : ℕ) (A : MasksFamily) (C : Finset ℕ)
    (y : ℤ) (hc : BulkCRT Q P) (hq : bulkQ Q P < a)
    (W : (Slots n m → primeBand a b) → ℂ) (x : Slots n m → primeBand a b) :=
  W x * bulkKernel u v V A C y hc (bandUnit hq ∘ x)

def BulkFormula (u v : Assignment S n m) (V : ℕ) (A : MasksFamily) (C : Finset ℕ)
    (y : ℤ) (hc : BulkCRT Q P) (hq : bulkQ Q P < a)
    (G : (Slots n m → primeBand a b) → Finset ℕ)
    (W g : (Slots n m → primeBand a b) → ℂ) :=
  (∀ x, ¬ Function.Injective x → g x = 0) ∧
  (∀ x, Function.Injective x → g x =
    (meanPart A (G x) (bulkValues x):ℂ) * ((pivotRatio u v y (bulkInt ∘ x):ℂ) *
      primeModel u v V A C y hc hq W x))

theorem bulk_estimate (B : FreqBudget S N D) (huv : Compatible N t C P u v)
    (hy : inputNZ (pivotSet u v) y) (ha : BulkRange a b) (hb : ∀ q ∈ pivotSet u v, b < q)
    (h : Masks U A) (hp : ∀ p ∈ P, 3 ≤ p)
    (hc : BulkCRT Q P) (hq : bulkQ Q P < a)
    (hl : ClassControl L) (hL : 0 < L) (hT : 0 < T)
    {W g : (Slots n m → primeBand a b) → ℂ} {G : (Slots n m → primeBand a b) → Finset ℕ}
    (hw : OnCells W T δ) (hW : ∀ x, ‖W x‖ ≤ R) (hr : 0 ≤ R)
    (he : BulkFormula u v V A C y hc hq G W g) :
    ‖(bulkDraws _ ha).integral g‖ ≤
      R * ‖uavg (bulkKernel u v V A C y hc)‖ + jointCost u v a b Q P L T δ R := by
  have hf (x) : ‖primeModel u v V A C y hc hq W x‖ ≤ R * oneSup P ^ 2 := by
    rw [primeModel,norm_mul]
    exact mul_le_mul (hW x) (kernel_sup hc h hp _) (norm_nonneg _) hr
  refine (bulk_perturb B huv hy ha hb h G (mul_nonneg hr (sq_nonneg _)) hf
    he.1 he.2).trans ?_
  have hh := replace_primes hl hL hT ha hq (f:=bulkKernel u v V A C y hc) hw hW hr
    (kernel_sup hc h hp) (sq_nonneg _)
  exact (add_le_add_left hh _).trans_eq (by unfold jointCost;ring)

end
end Inverse47

-- BulkMain
/-!
The normalized main term after averaging the periodic arithmetic part over the first integer argument.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {a b n m Q V : ℕ} {S : Finset ℤ} {C P U E G : Finset ℕ}
    {u v : Assignment S n m} {y : ℤ} {A : MasksFamily}
    [NeZero Q] [∀ p : P, Fact p.val.Prime] [NeZero (massOf P)] [NeZero (bulkQ Q P)]

def primeUnits (hc : BulkCRT Q P) (hq : bulkQ Q P < a)
    (x : Slots n m → primeBand a b) := (splitUnits _ hc (bandUnit hq ∘ x)).1

omit [NeZero Q] [∀ p : P, Fact p.val.Prime] [NeZero (massOf P)] in
lemma prime_units_val (hc : BulkCRT Q P) (hq : bulkQ Q P < a)
    (x : Slots n m → primeBand a b) (i : Slots n m) :
    (bulkInt (x i):ZMod Q) = ↑(primeUnits hc hq x i) :=
  splitUnits_freq hc (fun j => (x j).val) (bandUnit hq ∘ x)
    (fun j => (bandUnit_coe hq (x j)).symm) i

def reducedPair (u v : Assignment S n m) (V : ℕ) (A : MasksFamily) (C G E : Finset ℕ)
    (y : ℤ) (hc : BulkCRT Q P) (hq : bulkQ Q P < a) (x : Slots n m → primeBand a b) :=
  (meanPart A G E:ℂ) * ((pivotRatio u v y (bulkInt ∘ x):ℂ) *
    bulkKernel u v V A C y hc (bandUnit hq ∘ x))

lemma reduced_pair [∀ p : pivotSet u v, Fact p.val.Prime] [∀ p : E, Fact p.val.Prime]
    [NeZero (totalMod Q (pivotSet u v) P E)] (hc : BulkCRT Q P) (hq : bulkQ Q P < a)
    (x : Slots n m → primeBand a b) (h : Masks U A)
    {d : PrimeResidues E} (hd : ∀ p, d p ≠ 0) (hcrt : CRTok Q (pivotSet u v) P E) :
    (massOf (pivotSet u v):ℂ) *
      uavg (periodicPair V A C G u v y (bulkInt ∘ x) (primeUnits hc hq x) d hcrt) =
    reducedPair u v V A C G E y hc hq x := by
  have hs : toSample P (bulkInt ∘ x) = (splitUnits _ hc (bandUnit hq ∘ x)).2 :=
    splitUnits_spect hc (fun j => (x j).val) (bandUnit hq ∘ x)
      (fun j => (bandUnit_coe hq (x j)).symm)
  rw [arithmetic_mean h _ hd,hs,reducedPair,bulkKernel,primeUnits]
  ring

def distinctMean (u v : Assignment S n m) (V : ℕ) (A : MasksFamily) (C : Finset ℕ)
    (y : ℤ) (hc : BulkCRT Q P) (hq : bulkQ Q P < a)
    (G : (Slots n m → primeBand a b) → Finset ℕ) (W : (Slots n m → primeBand a b) → ℂ)
    (x : Slots n m → primeBand a b) :=
  if Function.Injective x then
    W x * reducedPair u v V A C (G x) (bulkValues x) y hc hq x else 0

lemma distinct_formula (hc : BulkCRT Q P) (hq : bulkQ Q P < a)
    (G : (Slots n m → primeBand a b) → Finset ℕ) (W : (Slots n m → primeBand a b) → ℂ) :
    BulkFormula u v V A C y hc hq G W (distinctMean u v V A C y hc hq G W) := by
  refine ⟨fun _ hx => ite_eq_right hx,fun x hx => ?_⟩
  rw [distinctMean,ite_eq_left hx,reducedPair,primeModel]
  ring

end
end Inverse47

-- BulkOutcome
/-!
Two complementary bounds for the full mean. Equal labellings use the charge, while arbitrary labellings pay the spectator saving outside straight permutations.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {a b n m N t Q V : ℕ} {S : Finset ℤ} {c D L T δ R : ℝ} {C P U : Finset ℕ}
    {u v : Assignment S n m} {y : ℤ} {A : MasksFamily}
    [NeZero Q] [∀ p : P, Fact p.val.Prime] [NeZero (massOf P)] [NeZero (bulkQ Q P)]

def relabelFactor (u v : Assignment S n m) (c : ℝ) (t : ℕ) :=
  if Straight (relative u v) then (1:ℝ) else (40*c)^t

lemma kernel_arbitrary (h : Masks U A) (hq : ∀ q ∈ P, Calm A c q)
    (hc₀ : 0 ≤ c) (hc₁ : 40*c ≤ 1) (ha : Compatible N t C P u v)
    (hm : 0 < m) (hc : BulkCRT Q P) :
    ‖uavg (bulkKernel u v V A C y hc)‖ ≤ 32^P.card * relabelFactor u v c t := by
  rw [relabelFactor]
  split
  · rw [mul_one,kernel_norm_avg]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (uavg_le (fun z => (averagedFreq_scale z).2))).trans (integrated_small h hq ha hm)
  · exact kernel_unmatched hc h hq hc₀ hc₁ ha hm ‹_›

theorem joint_common (B : FreqBudget S N D) (huv : Compatible N t C P u v)
    (hy : inputNZ (pivotSet u v) y) (ha : BulkRange a b) (hb : ∀ q ∈ pivotSet u v, b < q)
    (h : Masks U A) (hp : ∀ p ∈ P, Calm A c p) (hm : 0 < m)
    (hc : BulkCRT Q P) (hq : bulkQ Q P < a)
    (hl : ClassControl L) (hL : 0 < L) (hT : 0 < T)
    {W : (Slots n m → primeBand a b) → ℂ} (G : (Slots n m → primeBand a b) → Finset ℕ)
    (hw : OnCells W T δ) (hW : ∀ x, ‖W x‖ ≤ R) (hr : 0 ≤ R)
    (he : u.relabel = v.relabel) :
    ‖(bulkDraws _ ha).integral (distinctMean u v V A C y hc hq G W)‖ ≤
      R * (freqCharge S D V n u.freq v.freq * 32^P.card) + jointCost u v a b Q P L T δ R := by
  refine (bulk_estimate B huv hy ha hb h (fun _ hq' => (hp _ hq').odd_size)
    hc hq hl hL hT hw hW hr (distinct_formula (V:=V) hc hq G W)).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left (kernel_common hc B h hp huv hm he) hr) _

theorem joint_permuted (B : FreqBudget S N D) (huv : Compatible N t C P u v)
    (hy : inputNZ (pivotSet u v) y) (ha : BulkRange a b) (hb : ∀ q ∈ pivotSet u v, b < q)
    (h : Masks U A) (hp : ∀ p ∈ P, Calm A c p) (hm : 0 < m)
    (hc : BulkCRT Q P) (hq : bulkQ Q P < a)
    (hl : ClassControl L) (hL : 0 < L) (hT : 0 < T)
    {W : (Slots n m → primeBand a b) → ℂ} (G : (Slots n m → primeBand a b) → Finset ℕ)
    (hw : OnCells W T δ) (hW : ∀ x, ‖W x‖ ≤ R) (hr : 0 ≤ R)
    (hc₀ : 0 ≤ c) (hc₁ : 40*c ≤ 1) :
    ‖(bulkDraws _ ha).integral (distinctMean u v V A C y hc hq G W)‖ ≤
      R * (32^P.card * relabelFactor u v c t) + jointCost u v a b Q P L T δ R := by
  refine (bulk_estimate B huv hy ha hb h (fun _ hq' => (hp _ hq').odd_size)
    hc hq hl hL hT hw hW hr (distinct_formula (V:=V) hc hq G W)).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left (kernel_arbitrary h hp hc₀ hc₁ huv hm hc) hr) _

end
end Inverse47

-- SampleLeaves
/-!
Distinct labelled prime samples provide the exact leaf and input coprimality conditions.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {a b n m N : ℕ} {S : Finset ℤ} {C : Finset ℕ}
    {x : Slots n m → primeBand a b} {z : ℤ} {D : ℝ}

lemma prime_coprime_int {p : ℕ} (hp : p.Prime) :
    IsCoprime (p:ℤ) z ↔ (z:ZMod p) ≠ 0 := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,nz_iff_coprime hp]

lemma fresh_sample (u : Assignment S n m) (h : inputNZ (C ∪ bulkValues x) z) :
    Fresh C (u.leaf (bulkInt ∘ x)) z := by
  refine ⟨h.mono subset_union_left,fun i => ?_⟩
  rw [Assignment.leaf,bulkBlockProduct]
  refine IsCoprime.prod_right fun j _ => ?_
  let l := u.relabel (i,j)
  exact ((prime_coprime_int (primeBand_mem.mp (x l).property).2.2).mpr
    (h _ (mem_union_right _ (mem_image.mpr ⟨l,mem_univ _,rfl⟩)))).symm

lemma sample_clear (u : Assignment S n m) {y : ℤ} (h : inputNZ (C ∪ bulkValues x) z)
    (h' : inputNZ (C ∪ bulkValues x) y) (hz : IsCoprime z y) :
    ClearPair C (u.leaf (bulkInt ∘ x)) z y :=
  ⟨hz,fresh_sample u h,fresh_sample u h'⟩

lemma sample_nz (hc : primeList C) (hd : Disjoint C (primeBand a b)) :
    bulkNZ C (bulkInt ∘ x) := by
  intro q hq i
  have he : q ≠ (x i).val := by
    rintro rfl;exact disjoint_left.mp hd hq (x i).property
  rw [Function.comp_apply,bulkInt,nz_iff_coprime (hc q hq),Int.natAbs_natCast]
  exact (Nat.coprime_primes (hc q hq) (primeBand_mem.mp (x i).property).2.2).mpr he

lemma sample_ok (u : Assignment S n m) (B : FreqBudget S N D) (hN : N < a)
    (hc : primeList C) (hd : Disjoint C (primeBand a b)) (hx : Function.Injective x) :
    LeafOK S C (u.leaf (bulkInt ∘ x)) := by
  constructor
  · intro q hq i
    have := Fact.mk (hc _ hq)
    rw [Assignment.leaf,bulkBlockProduct,Int.cast_prod]
    exact prod_ne_zero_iff.mpr fun _ _ => sample_nz (x:=x) hc hd _ hq _
  · intro i s
    rw [Assignment.leaf,bulkBlockProduct]
    refine IsCoprime.prod_left fun j _ => ?_
    let l := u.relabel (i,j)
    have hp := primeBand_mem.mp (x l).property
    change IsCoprime (bulkInt (x l)) _
    rw [bulkInt,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact Nat.coprime_of_lt_prime (Int.natAbs_ne_zero.mpr (B.size s s.property).1)
      ((B.size s s.property).2.trans_lt (hN.trans_le hp.1)) hp.2.2
  · intro i j hij
    simp only [Assignment.leaf,bulkBlockProduct]
    refine IsCoprime.prod_left fun k _ => IsCoprime.prod_right fun l _ => ?_
    let r := u.relabel (i,k)
    let s := u.relabel (j,l)
    change IsCoprime (bulkInt (x r)) (bulkInt (x s))
    rw [bulkInt,bulkInt,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.coprime_primes (primeBand_mem.mp (x r).property).2.2
      (primeBand_mem.mp (x s).property).2.2).mpr
      (fun e => hij (congrArg Prod.fst (u.relabel.injective (hx (Subtype.ext e)))))

end
end Inverse47

-- PeriodicPartial
/-!
From uniform bounds on consecutive progressions to initial sums tested against an arbitrary bounded periodic factor.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {m : ℕ} {D B : ℝ} {s : ℕ → ℂ} {c : ℂ} {f : ZMod m → ℂ}

def Along (m : ℕ) (s : ℕ → ℂ) (c : ℂ) (D : ℝ) :=
  ∀ a N : ℕ, ‖(∑ i ∈ range N, s (a+m*i)) - N*c‖ ≤ D

lemma Along.single (h : Along m s c D) (i : ℕ) : ‖s i‖ ≤ D + ‖c‖ := by
  have hs : ‖s i - c‖ ≤ D := by simpa using h i 1
  exact (norm_le_norm_sub_add _ c).trans (add_le_add_left hs _)

lemma split_progressions (s : ℕ → ℂ) (f : ZMod m → ℂ) (N : ℕ) :
    ∑ i ∈ range (m*N), s i*f i =
      ∑ a ∈ range m, (∑ j ∈ range N, s (a+m*j))*f a := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ,add_mul,sum_add_distrib,Nat.cast_add,Nat.cast_mul,
      ZMod.natCast_self,zero_mul,zero_add]
    simp only [add_comm (m*n)]

variable [NeZero m]

lemma full_period (f : ZMod m → ℂ) (c : ℂ) (N : ℕ) :
    ∑ _ ∈ range (m*N), c*uavg f = ∑ a ∈ range m, N*c*f a := by
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,←mul_sum,zmod_range f,uavg,ZMod.card]
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp

lemma along_multiple (h : Along m s c D)
    (hf : ∀ x, ‖f x‖ ≤ B) (N : ℕ) :
    ‖∑ i ∈ range (m*N), (s i*f i - c*uavg f)‖ ≤ m * (D*B) := by
  rw [sum_sub_distrib,split_progressions,full_period,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => D*B) ?_).trans_eq (by simp))
  intro i _
  rw [←sub_mul,norm_mul]
  exact mul_le_mul (h i N) (hf _) (norm_nonneg _) ((norm_nonneg _).trans (h i N))

lemma along_partial (h : Along m s c D) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (hf : ∀ x, ‖f x‖ ≤ B) (N : ℕ) :
    ‖∑ i ∈ range N, (s i*f i - c*uavg f)‖ ≤ 2*m*(D+‖c‖)*B := by
  have htail (i : ℕ) : ‖s i*f i - c*uavg f‖ ≤ (D + 2*‖c‖)*B := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul (h.single _) (hf _) (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (norm_uavg_le hf) (norm_nonneg c))).trans_eq (by ring)
  have hh := Nat.div_add_mod N m
  rw [←hh,sum_range_add]
  refine (norm_add_le _ _).trans ((add_le_add (along_multiple h hf (N/m))
    ((norm_sum_le _ _).trans (sum_le_sum (fun i _ => htail _)))).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  have ht : ((N % m:ℕ):ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt N (NeZero.pos m)).le
  exact (add_le_add_right (mul_le_mul_of_nonneg_right ht (by positivity :
    0 ≤ (D+2*‖c‖)*B)) _).trans_eq (by ring)

end
end Inverse47

-- WeightAbel
/-!
Discrete Abel summation. Keeping a finite main term avoids any discretization of the real integral.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


def varCost (W : ℕ → ℂ) (N : ℕ) :=
  ‖W N‖ + ∑ i ∈ range N, ‖W i - W (i+1)‖

lemma varCost_nn (W : ℕ → ℂ) (N : ℕ) : 0 ≤ varCost W N := by
  exact add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

lemma abel_identity (W f : ℕ → ℂ) (N : ℕ) :
    ∑ k ∈ range N, W k * f k =
      W N * (∑ k ∈ range N, f k) +
        ∑ i ∈ range N, (W i - W (i+1)) * ∑ k ∈ range (i+1), f k := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ,sum_range_succ (f:=fun i =>
      (W i - W (i+1))*∑ k ∈ range (i+1), f k),sum_range_succ]
    ring

lemma abel_norm (W f : ℕ → ℂ) {B : ℝ} (h : ∀ n, ‖∑ i ∈ range n, f i‖ ≤ B) (N : ℕ) :
    ‖∑ i ∈ range N, W i * f i‖ ≤ varCost W N * B := by
  rw [abel_identity,varCost,add_mul,sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_
    ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

theorem along_weight {m : ℕ} [NeZero m] {s : ℕ → ℂ} {D B : ℝ} {f : ZMod m → ℂ}
    {c : ℂ} (h : Along m s c D) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (hf : ∀ x, ‖f x‖ ≤ B) (W : ℕ → ℂ) (N : ℕ) :
    ‖(∑ i ∈ range N, W i * (s i*f i)) - (∑ i ∈ range N, W i) * (c*uavg f)‖ ≤
      varCost W N * (2*m*(D+‖c‖)*B) := by
  rw [sum_mul,←sum_sub_distrib]
  simp only [←mul_sub]
  exact abel_norm W _ (along_partial h hd hb hf) N

lemma var_bound {W : ℕ → ℂ} {N : ℕ} {R J : ℝ} (h : ‖W N‖ ≤ R)
    (hW : ∀ i < N, ‖W i - W (i+1)‖ ≤ J) : varCost W N ≤ R + N*J := by
  exact add_le_add h ((sum_le_sum fun i hi => hW i (mem_range.mp hi)).trans_eq (by simp))

end
end Inverse47

-- GiantAlong
/-!
The integer argument at the top of the tree, weighted by the retained giant energy.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {A : MasksFamily} {U : Finset ℕ} {w : Giant} {δ D : ℝ} {j : ℤ} {l m : ℕ}

def giantEnergy (A : MasksFamily) (w : Giant) (δ : ℝ) (j : ℤ) (l i : ℕ) : ℂ :=
  (w.size:ℂ) * (spread A w δ ((j:ZMod w.size)*(l:ZMod w.size)⁻¹) i : ℂ)

lemma giant_energy_unit (h : Masks U A) (w : Giant) (δ : ℝ) (j : ℤ) (l i : ℕ)
    (hu : IsUnit ((j:ZMod w.size)*(l:ZMod w.size)⁻¹)) :
    giantEnergy A w δ j l i = if IsUnit (i:ZMod w.size) then
        (w.size:ℂ) * (‖kept A w δ ((j:ZMod w.size)*(l:ZMod w.size)⁻¹*(i:ZMod w.size)⁻¹)‖^2:ℝ)
      else 0 := by
  rw [giantEnergy,spread_apply h w δ hu]
  split <;> simp

lemma retained_le (h : Masks U A) (w : Giant) (δ : ℝ) :
    ‖(retainedMass A w δ:ℂ)‖ ≤ 4 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ retainedMass A w δ from sum_nonneg fun _ _ => sq_nonneg _)]
  exact kept_energy h w δ

lemma giant_along (h : ∀ a N, progError A w δ j l m a N ≤ D) :
    Along m (giantEnergy A w δ j l) (retainedMass A w δ:ℂ) (w.size*D) := by
  intro a N
  let r := fun i : ℕ => spread A w δ ((j:ZMod w.size)*(l:ZMod w.size)⁻¹)
      ((a:ZMod w.size)+(m:ZMod w.size)*i)
  have he : (∑ i ∈ range N, giantEnergy A w δ j l (a+m*i)) -
      (N:ℂ)*retainedMass A w δ = (w.size:ℂ) *
      (((∑ i ∈ range N, r i) - (N:ℝ)/w.size * retainedMass A w δ:ℝ):ℂ) := by
    have hn : (w.size:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos w.pprime.pos w.dprime.pos).ne'
    simp only [giantEnergy,Nat.cast_add,Nat.cast_mul,r,←mul_sum,Complex.ofReal_sub,
      Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast]
    rw [Nat.cast_mul] at hn
    have hp : (w.p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr w.pprime.ne_zero
    have hd : (w.d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr w.dprime.ne_zero
    field_simp
  rw [he,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h a N) (by positivity)

theorem giant_weighted [NeZero m] {B : ℝ} {f : ZMod m → ℂ}
    (h : ∀ a N, progError A w δ j l m a N ≤ D) (hd : 0 ≤ D) (hm : Masks U A)
    (hb : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B) (W : ℕ → ℂ) (N : ℕ) :
    ‖(∑ i ∈ range N, W i * (giantEnergy A w δ j l i * f i)) -
      (∑ i ∈ range N, W i) * ((retainedMass A w δ:ℂ)*uavg f)‖ ≤
      varCost W N * (2*m*(w.size*D+4)*B) := by
  refine (along_weight (giant_along h) (by positivity) hb hf W N).trans ?_
  have hh := varCost_nn W N
  gcongr
  exact retained_le hm w δ

end
end Inverse47

-- PeriodicSup
/-!
A pointwise estimate for the periodic factor, separate from the normalized complete average.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {C G E U P : Finset ℕ} {A : MasksFamily}

lemma active_sup (h : Masks U A) (G : Finset ℕ) {q : ℕ} [Fact q.Prime]
    (hq : 3 ≤ q) (d x : ZMod q) : |activeEnergy A G d x| ≤ 2*q := by
  rw [activeEnergy]
  split
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact (single_le_sum (f:=fun i => ‖spectrum (A q) i‖^2) (fun _ _ => sq_nonneg _)
      (mem_univ _)).trans (spectrum_bound hq (h _ Fact.out).2)
  · rw [abs_of_nonneg (flag_nn _)]
    exact (flag_le _).trans (by linarith only [show (3:ℝ) ≤ q by exact_mod_cast hq])

variable [∀ p : E, Fact p.val.Prime]

lemma energyPart_sup (h : Masks U A) (G : Finset ℕ) (he : ∀ q ∈ E, 3 ≤ q)
    (d x : PrimeResidues E) : |energyPart A G d x| ≤ oneSup E := by
  rw [energyPart,abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun p _ =>
    active_sup h G (he _ p.property) _ _)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,oneSup,massOf,
    Nat.cast_prod,←prod_attach E (fun i => (i:ℝ))]
  rfl

variable {S : Finset ℤ} {n m Q V : ℕ} {u v : Assignment S n m} {y : ℤ}
    {Z : Slots n m → ℤ} [∀ p : P, Fact p.val.Prime]

lemma periodic_sup (h : Masks U A) (hp : ∀ q ∈ P, 3 ≤ q) (he : ∀ q ∈ E, 3 ≤ q)
    (z : Slots n m → (ZMod Q)ˣ) (d : PrimeResidues E) (hc : CRTok Q (pivotSet u v) P E)
    (r : ZMod (totalMod Q (pivotSet u v) P E)) :
    ‖periodicPair V A C G u v y Z z d hc r‖ ≤ oneSup P ^ 2 * oneSup E := by
  rw [periodicPair,periodicFour,fourPart,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (abs_nonneg _)) ?_).trans ?_
  · simp only [freqPair,←flag_and,abs_of_nonneg (flag_nn _)]
    exact flag_le _
  exact mul_le_mul (spectatorPart_sup h hp _ _) (energyPart_sup h G he _ _)
    (abs_nonneg _) (sq_nonneg _)

end
end Inverse47

-- GiantResidue
/-!
The CRT formula holds on the full integer range. The three types of nonunit input are killed respectively by the retained giant, the active energy and the root validity test.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {a b n m Q R V N t : ℕ} {S : Finset ℤ} {D δ : ℝ} {C P U E G : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {Z : Slots n m → ℤ}
    [∀ p : P, Fact p.val.Prime] [NeZero (massOf P)] [∀ p : E, Fact p.val.Prime]

lemma periodic_nonunit (h : Masks U A) {i y : ℤ} (hn : ¬ inputNZ (P ∪ E) i)
    (hc : CRTok Q (pivotSet u v) P E) (z : Slots n m → (ZMod Q)ˣ) (d : PrimeResidues E) :
    periodicPair V A C G u v y Z z d hc i = 0 := by
  rw [periodicPair,periodicFour_cast,spectatorPart_int]
  by_cases he : inputNZ E i
  · have hp : ¬inputNZ P i := fun hx => hn (hx.union he)
    simp [flag,hp]
  · rw [energyPart_zero h G d he,Complex.ofReal_zero,mul_zero]

omit [∀ p : P, Fact p.val.Prime] [NeZero (massOf P)] in
lemma term_nonunit (h : Masks U A) {i y : ℤ} (ho : P ⊆ C)
    (hn : ¬ inputNZ (P ∪ E) i) (d : PrimeResidues E) :
    pairTerm u v V A C i y Z * energyPart A G d (fun p => (i:ZMod p.val)) = (0:ℂ) := by
  by_cases he : inputNZ E i
  · have hp : ¬ProperTree S V n u.freq u.parts C (u.leaf Z) i y :=
      fun ht => hn ((ht.clear.left.small.mono ho).union he)
    rw [pairTerm,Assignment.term,ite_eq_right hp,zero_mul,zero_mul]
  · rw [energyPart_zero h G d he,Complex.ofReal_zero,mul_zero]

variable [NeZero Q] [NeZero (bulkQ Q P)] {w : Giant} {j : ℤ} {l : ℕ}

theorem giant_pair (B : FreqBudget S N D) (h : Masks U A)
    (ha : Compatible N t C P u v) (hw : Wide Q N)
    (du : historyFrequencyProduct S n u.freq ∣ R) (dv : historyFrequencyProduct S n v.freq ∣ R)
    (hp : R^(n+1) ∣ Q) (hc : BulkCRT Q P) (hq : bulkQ Q P < a)
    (x : Slots n m → primeBand a b) (he : P ∪ E = C ∪ bulkValues x)
    (hu : LeafOK S (C ∪ pivots n u.parts) (u.leaf (bulkInt ∘ x)))
    (hv : LeafOK S (C ∪ pivots n v.parts) (v.leaf (bulkInt ∘ x)))
    (hz : bulkNZ P (bulkInt ∘ x)) (hy : inputNZ (C ∪ bulkValues x) w.size)
    (hd : IsUnit ((j:ZMod w.size)*(l:ZMod w.size)⁻¹))
    (d : PrimeResidues E) (hcrt : CRTok Q (pivotSet u v) P E) (i : ℕ) :
    giantEnergy A w δ j l i *
      periodicPair V A C G u v w.size (bulkInt ∘ x) (primeUnits hc hq x) d hcrt i =
    giantEnergy A w δ j l i * (pairTerm u v V A C i w.size (bulkInt ∘ x) *
      energyPart A G d (fun p => (i:ZMod p.val))) := by
  by_cases hi : IsUnit (i:ZMod w.size)
  · simp only [←Int.cast_natCast (R:=ZMod (totalMod Q (pivotSet u v) P E)) i,
      ←Int.cast_natCast (R:=ZMod _) i]
    by_cases hn : inputNZ (P ∪ E) i
    · rw [he] at hn
      have hij : IsCoprime (i:ℤ) (w.size:ℤ) := by
        rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
        exact (ZMod.isUnit_iff_coprime i w.size).mp hi
      rw [periodic_pair_cast B h ha hw hu hv (sample_clear u hn hy hij)
        (sample_clear v hn hy hij) du dv hp hz (prime_units_val hc hq x)]
    · rw [periodic_nonunit h hn,term_nonunit h ha.inside hn]
  · rw [giant_energy_unit h w δ j l i hd,ite_eq_right hi,zero_mul,zero_mul]

end
end Inverse47

-- IntegerAverage
/-!
Average over the whole first integer window. Both the input and the main term use the same finite arithmetic mean.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
def rangeMean (L : ℕ) (f : ℕ → ℂ) : ℂ := (L:ℂ)⁻¹ * ∑ i ∈ range L, f i

lemma norm_rangeMean {L : ℕ} {f : ℕ → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i < L, ‖f i‖ ≤ B) : ‖rangeMean L f‖ ≤ B := by
  by_cases hl : L = 0
  · simpa [hl,rangeMean] using hb
  rw [rangeMean,norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun i hi => h i (mem_range.mp hi))) (by positivity)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

lemma scale_window {L M : ℕ} {f g : ℕ → ℂ} {z r : ℂ} {B : ℝ}
    (h : ‖(∑ i ∈ range L, f i) - (∑ i ∈ range L, g i)*z‖ ≤ B) (he : M*z = r) :
    ‖(M:ℂ)*rangeMean L f - rangeMean L g * r‖ ≤ (M:ℝ)*(L:ℝ)⁻¹*B := by
  rw [←he,rangeMean,rangeMean]
  rw [show (M:ℂ)*((L:ℂ)⁻¹ * ∑ i ∈ range L, f i) -
      (L:ℂ)⁻¹ * (∑ i ∈ range L, g i) * (M*z) =
      (M:ℂ)*(L:ℂ)⁻¹*((∑ i ∈ range L, f i) - (∑ i ∈ range L, g i)*z) by ring,
    norm_mul,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left h (by positivity)

variable {a b n m Q R V N t : ℕ} {S : Finset ℤ} {D δ H : ℝ} {C P U E G : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {w : Giant} {j : ℤ} {l : ℕ}
    [NeZero Q] [NeZero (bulkQ Q P)]
    [∀ p : P, Fact p.val.Prime] [NeZero (massOf P)] [∀ p : E, Fact p.val.Prime]
    [∀ p : pivotSet u v, Fact p.val.Prime] [NeZero (totalMod Q (pivotSet u v) P E)]

def windowCost (L Q : ℕ) (B P E : Finset ℕ) (w : Giant) (H J : ℝ) :=
  (massOf B:ℝ)*(L:ℝ)⁻¹*(J*(2*totalMod Q B P E*(w.size*H+4)*(oneSup P ^ 2 * oneSup E)))

theorem integer_average (B : FreqBudget S N D) (h : Masks U A)
    (ha : Compatible N t C P u v) (hw : Wide Q N)
    (du : historyFrequencyProduct S n u.freq ∣ R) (dv : historyFrequencyProduct S n v.freq ∣ R)
    (hp : R^(n+1) ∣ Q) (hc : BulkCRT Q P) (hq : bulkQ Q P < a)
    (x : Slots n m → primeBand a b) (he : P ∪ E = C ∪ bulkValues x)
    (hu : LeafOK S (C ∪ pivots n u.parts) (u.leaf (bulkInt ∘ x)))
    (hv : LeafOK S (C ∪ pivots n v.parts) (v.leaf (bulkInt ∘ x)))
    (hz : bulkNZ P (bulkInt ∘ x)) (hy : inputNZ (C ∪ bulkValues x) w.size)
    (hd : IsUnit ((j:ZMod w.size)*(l:ZMod w.size)⁻¹))
    {d : PrimeResidues E} (hs : ∀ p, d p ≠ 0)
    (hcrt : CRTok Q (pivotSet u v) P E) (hP : ∀ q ∈ P, 3 ≤ q) (hE : ∀ q ∈ E, 3 ≤ q)
    (hh : ∀ i r, progError A w δ j l (totalMod Q (pivotSet u v) P E) i r ≤ H) (hH : 0 ≤ H)
    (W : ℕ → ℂ) (L : ℕ) :
    ‖(massOf (pivotSet u v):ℂ)*rangeMean L (fun i => W i * (giantEnergy A w δ j l i *
        (pairTerm u v V A C i w.size (bulkInt ∘ x) *
          energyPart A G d (fun p => (i:ZMod p.val))))) -
      rangeMean L W * ((retainedMass A w δ:ℂ)*reducedPair u v V A C G E w.size hc hq x)‖ ≤
      windowCost L Q (pivotSet u v) P E w H (varCost W L) := by
  let f := periodicPair V A C G u v w.size (bulkInt ∘ x) (primeUnits hc hq x) d hcrt
  have hf : ∀ i, ‖f i‖ ≤ oneSup P^2 * oneSup E :=
    periodic_sup h hP hE _ _ hcrt
  have heq (i : ℕ) : giantEnergy A w δ j l i * f i =
      giantEnergy A w δ j l i * (pairTerm u v V A C i w.size (bulkInt ∘ x) *
        energyPart A G d (fun p => (i:ZMod p.val))) :=
    giant_pair B h ha hw du dv hp hc hq x he hu hv hz hy hd d hcrt i
  simp only [←heq]
  refine scale_window (giant_weighted hh hH h
    (mul_nonneg (sq_nonneg _) (oneSup_nn _)) hf W L) ?_
  rw [mul_left_comm]
  exact congrArg _ (reduced_pair hc hq x h hs hcrt)

end
end Inverse47

