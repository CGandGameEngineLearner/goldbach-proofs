import Conjectures.BenGreen.InverseSieveExceptions.SievePart009

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- GramRegion
/-!
The common sampling rectangle for the diagonal terms and the terminal bound.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

abbrev Bulk (a b n m : ℕ) := Slots n m → primeBand a b
abbrev Rect (Γ : Finset Giant) (a b n m L : ℕ) := Γ × Bulk a b n m × Fin L

def rectWt (ν : Law Γ) (ha : BulkRange a b) (ψ : ℕ → ℝ) (z : Rect Γ a b n m L) :=
  ν.wt z.1 * (bulkDraws _ ha).wt z.2.1 * ((L:ℝ)⁻¹ * ψ z.2.2)

lemma rectWt_nn (ν : Law Γ) (ha : BulkRange a b) (hp : ∀ i, 0 ≤ ψ i)
    (z : Rect Γ a b n m L) : 0 ≤ rectWt ν ha ψ z :=
  mul_nonneg (mul_nonneg (ν.nn _) (Law.nn _ _)) (mul_nonneg (by positivity) (hp _))

lemma gram_rect (ν : Law Γ) (ha : BulkRange a b) (ψ : ℕ → ℝ)
    (f g : Γ → Bulk a b n m → ℕ → ℂ) :
    gram (rectWt (L:=L) (n:=n) (m:=m) ν ha ψ)
      (fun z => f z.1 z.2.1 z.2.2) (fun z => g z.1 z.2.1 z.2.2) =
      ν.integral fun y => (bulkDraws _ ha).integral fun x =>
        rangeMean L fun i => (ψ i:ℂ) * (f y x i * conj (g y x i)) := by
  simp only [gram,rectWt,Fintype.sum_prod_type,Law.integral,rangeMean,←Fin.sum_univ_eq_sum_range,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,mul_sum,mul_assoc]

lemma energy_rect (ν : Law Γ) (ha : BulkRange a b) (ψ : ℕ → ℝ)
    (f : Γ → Bulk a b n m → ℕ → ℂ) :
    energy (rectWt (L:=L) ν ha ψ) (fun z => f z.1 z.2.1 z.2.2) =
      ν.avg fun y => (bulkDraws _ ha).avg fun x =>
        (L:ℝ)⁻¹ * ∑ i ∈ range L, ψ i * ‖f y x i‖^2 := by
  simp only [energy,rectWt,Fintype.sum_prod_type,Law.avg,←Fin.sum_univ_eq_sum_range,
    mul_sum,mul_assoc]

end
end Inverse47

-- GramFactor
/-!
The surviving transform in a mixed moment can be evaluated on its unit support thanks to the proper-tree condition.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {x : Bulk a b n m} {w : Giant} {δ : ℝ} {i : ℕ}

lemma fresh_values (u : Assignment S n m) {z : ℤ}
    (h : Fresh C (u.leaf (bulkInt ∘ x)) z) : inputNZ (C ∪ bulkValues x) z := by
  refine h.small.union ?_
  intro q hq
  obtain ⟨k,_,rfl⟩ := mem_image.mp hq
  obtain ⟨⟨l,j⟩,rfl⟩ := u.relabel.surjective k
  have he := h.bulk l
  rw [Assignment.leaf,bulkBlockProduct] at he
  exact (prime_coprime_int (primeBand_mem.mp (x (u.relabel (l,j))).property).2.2).mp
    (he.of_prod_right j (mem_univ _)).symm

lemma support_term (h : u.term V A C i w.size (bulkInt ∘ x) ≠ 0) :
    IsUnit (i:ZMod w.size) ∧ inputNZ (C ∪ bulkValues x) i := by
  unfold Assignment.term at h
  split at h
  · rename_i ht
    have hc := ht.clear
    refine ⟨?_,fresh_values u hc.left⟩
    rw [ZMod.isUnit_iff_coprime]
    simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using hc.xy
  · contradiction

lemma TopSetup.block_energy (h : TopSetup D N t a b H C P u v) (hh : High w H)
    (hj : j ∈ S) (hm : Masks U A) (hg : Disjoint P G)
    (hi : u.term V A C i w.size (bulkInt ∘ x) ≠ 0) :
    ((‖blockFT A δ w (C ∪ bulkValues x) G i j‖^2:ℝ):ℂ) =
      giantEnergy A w δ j (massOf (C ∪ bulkValues x)) i *
        topEnergy A P (exposed C P x) G j w i := by
  obtain ⟨hi₁,hi₂⟩ := support_term hi
  have hp := height_prime hh
  have hx := h.top_bound x
  have hu := giant_unit w (massOf_pos (h.all_prime x)) (hx.trans_lt hp.1) (hx.trans_lt hp.2)
  rw [blockFT,norm_mul,mul_pow,Complex.ofReal_mul,giantFT_energy hm hu (h.top_unit hh hj x) hi₁]
  rw [←h.exposed_eq x,smallFT_energy (h.exposed_disj x) h.compat.prime
    (h.crt x).pE hg (hi₂.mono (h.exposed_sub x))]

lemma rest_block {F E B : Finset ℕ} (hd : Disjoint F (B ∪ E)) (he : Disjoint B E)
    (hp : primeList B) (hg : Disjoint B G) :
    restFT A δ w E F G j (i*massOf B) = blockFT A δ w (F ∪ (B ∪ E)) G i j := by
  rw [restFT_eq hd he hp hg,blockFT]

lemma full_block {w' : Giant} :
    fullFT A δ w w' C G j = giantFT A δ w (w'.size * massOf C) j *
      blockFT A δ w' C G w.size j := by
  rw [fullFT,blockFT,mul_comm (massOf C),mul_comm w'.size w.size]

end
end Inverse47

-- GramMode
/-!
Identification of the exact off-diagonal Gram entries with the fixed comparison averages.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

abbrev Win (Γ : Finset Giant) (a b n m : ℕ) := Γ → Bulk a b n m → ℕ → ℂ

def payload (A : MasksFamily) (V : ℕ) (C : Finset ℕ) (u : Assignment S n m)
    (W : Win Γ a b n m) : Win Γ a b n m := fun w x i =>
  if Function.Injective x then
    W w x i * u.term V A C i w.val.size (bulkInt ∘ x)
  else 0

def modeTerm (A : MasksFamily) (X V : ℕ) (C G : Finset ℕ) (j : ℤ) (u : Assignment S n m)
    (W : Win Γ a b n m) : Win Γ a b n m := fun w x i =>
  blockFT A (lightCut X) w.val (C ∪ bulkValues x) G i j * payload A V C u W w x i

def pairWin (ψ : ℕ → ℝ) (W W' : Win Γ a b n m) : Win Γ a b n m := fun w x i =>
  (ψ i:ℂ) * (W w x i * conj (W' w x i))

def rectFun (f : Win Γ a b n m) (z : Rect Γ a b n m L) := f z.1 z.2.1 z.2.2

lemma TopSetup.wpair (h : TopSetup D N t a b H C P u v)
    (w : Γ) (hh : High w.val H) (hj : j ∈ S) (hm : Masks U A)
    (hg : Disjoint P G) (W W' : Win Γ a b n m) (x : Bulk a b n m) :
    (rangeMean L fun i => (ψ i:ℂ) *
      (modeTerm A X V C G j u W w x i * conj (modeTerm A X V C G j v W' w x i))) =
      selectPair u v V A C P G j w.val (lightCut X) L (pairWin ψ W W' w) x := by
  rw [selectPair]
  split
  · rename_i hx
    rw [windowPair]
    apply congrArg (rangeMean L)
    funext i
    simp only [modeTerm,payload,ite_eq_left hx,pairWin,pairTerm,map_mul]
    by_cases ht : u.term V A C i w.val.size (bulkInt ∘ x) = 0
    · simp only [ht,mul_zero,zero_mul]
    have he := h.block_energy (δ:=lightCut X) hh hj hm hg ht
    rw [Complex.ofReal_pow,← Complex.mul_conj'] at he
    linear_combination (norm:=ring) (ψ i:ℂ) * W w x i * conj (W' w x i) *
      u.term V A C i w.val.size (bulkInt ∘ x) *
      conj (v.term V A C i w.val.size (bulkInt ∘ x)) * he
  · rename_i hx
    simp [modeTerm,payload,hx,rangeMean]

lemma TopSetup.gram_eq (h : TopSetup D N t a b H C P u v)
    (hh : WindowMix ν A X H L) (hj : j ∈ S) (hm : Masks U A)
    (hg : Disjoint P G) (W W' : Win Γ a b n m) :
    gram (rectWt (L:=L) ν h.band ψ)
      (rectFun (modeTerm A X V C G j u W)) (rectFun (modeTerm A X V C G j v W')) =
    outerMoment ν h.band u v V A C P G j X L (pairWin ψ W W') := by
  unfold rectFun
  rw [gram_rect ν h.band ψ (modeTerm A X V C G j u W) (modeTerm A X V C G j v W')]
  unfold outerMoment jointMoment
  exact congrArg ν.integral (funext fun w => congrArg _ (funext fun x => h.wpair w (hh.high w) hj hm hg W W' x))

end
end Inverse47

-- GramGain
/-!
A straight relative permutation can cost the whole norm bound. Every other permutation is tested with a signed estimate.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped ComplexConjugate
variable {Ω I α β : Type*} [Fintype Ω] [Fintype I] [Fintype α] [Fintype β] 
    {μ : Ω → ℝ} {B : ℝ}

lemma gram_uavg (μ : Ω → ℝ) (f : α → Ω → ℂ) :
    gram μ (fun w => uavg fun i => f i w) (fun w => uavg fun i => f i w) =
      uavg (fun i => uavg fun j => gram μ (f i) (f j)) := by
  let p := fun _ : α => (Fintype.card α:ℝ)⁻¹
  have he (g : α → ℂ) : uavg g = ∑ i, (p i:ℂ)*g i := by
    simp only [p,uavg,Complex.ofReal_inv,Complex.ofReal_natCast,mul_sum]
  simp_rw [he]
  rw [gram_sum_left μ p f]
  simp_rw [gram_sum_right μ p _ f]

lemma gram_gain [Nonempty α] (hp : ∀ w, 0 ≤ μ w) (f : α → Ω → ℂ) {C E : ℝ}
    (hB : 0 ≤ B) (hE : 0 ≤ E) (R : α → α → Prop)
    (hc : ∀ i, ((univ.filter (R i)).card:ℝ) ≤ C * Fintype.card α)
    (hn : ∀ i, energy μ (f i) ≤ B)
    (he : ∀ i j, ¬ R i j → ‖gram μ (f i) (f j)‖ ≤ E) :
    energy μ (fun w => uavg fun i => f i w) ≤ C * B + E := by
  rw [←norm_gram_self hp,gram_uavg]
  refine norm_uavg_le fun i => (norm_uavg _).trans ?_
  refine (uavg_mono (g := fun j => (if R i j then B else 0) + E) ?_).trans ?_
  · intro j
    split
    · exact (gram_le hp _ _ (hn i) (hn j)).trans (le_add_of_nonneg_right hE)
    · rename_i h;rw [zero_add];exact he i j h
  rw [uavg,inv_mul_le_iff₀ (by positivity),sum_add_distrib,←sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,mul_add]
  exact add_le_add_left ((mul_le_mul_of_nonneg_right (hc i) hB).trans_eq (by ring)) _

variable {m : ℕ} [DecidableEq I]
def straightRate (r m : ℕ) : ℝ :=
  (r:ℝ)^r * (m:ℝ)^(r*m) / (Nat.factorial (r*m):ℝ)

lemma shifted_count (hm : 0 < m) (i : Equiv.Perm (I × Fin m)) :
    ((univ.filter fun j : Equiv.Perm (I × Fin m) => Straight (j.trans i.symm)).card:ℝ) ≤
      straightRate (Fintype.card I) m * Fintype.card (Equiv.Perm (I × Fin m)) := by
  let u := fun j : Equiv.Perm (I × Fin m) => j.trans i.symm
  have hu : Function.Injective u := fun x y h => Equiv.ext fun a =>
    i.symm.injective (Equiv.congr_fun h a)
  have h := count_straight hm (univ.image u)
  rw [filter_image,card_image_of_injective _ hu] at h
  rw [straightRate,Fintype.card_perm,Fintype.card_prod,Fintype.card_fin,div_mul_cancel₀
    _ (by positivity)]
  exact_mod_cast h

theorem permutation_gain (hp : ∀ w, 0 ≤ μ w) (hm : 0 < m)
    (f : Equiv.Perm (I × Fin m) → Ω → ℂ) {E : ℝ}
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hn : ∀ i, energy μ (f i) ≤ B)
    (he : ∀ i j, ¬ Straight (j.trans i.symm) → ‖gram μ (f i) (f j)‖ ≤ E) :
    energy μ (fun w => uavg fun i => f i w) ≤ straightRate (Fintype.card I) m * B + E :=
  gram_gain hp f hB hE (fun i j => Straight (j.trans i.symm)) (shifted_count hm) hn he

end
end Inverse47

-- GramKey
/-!
Group by the outer frequency before squaring. This avoids paying for the number of outer frequencies in the norm estimate.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped ComplexConjugate
variable {Ω I α β : Type*} [Fintype Ω] [Fintype I] [Fintype α] [Fintype β] 
    {μ : Ω → ℝ} {B : ℝ}

variable {J : Type*} [Fintype J]

def fibre (j : J) (f : Ω → ℂ) (w : J × Ω) := if j = w.1 then f w.2 else 0

lemma gram_fibre (μ : Ω → ℝ) (i j : J) (f g : Ω → ℂ) :
    gram (fun w : J × Ω => μ w.2) (fibre i f) (fibre j g) =
      if i = j then gram μ f g else 0 := by
  rw [gram,Fintype.sum_prod_type,sum_eq_single i]
  · by_cases h : i = j
    · subst j;simp [fibre,gram]
    · simp [fibre,h,Ne.symm h]
  · intro b _ hb;simp [fibre,hb.symm]
  · simp

def collectKey (ρ : Law α) (key : β → J) (f : α → β → Ω → ℂ) (w : J × Ω) :=
  ρ.integral fun a => ∑ s, fibre (key s) (f a s) w

omit [Fintype Ω] [Fintype J] in
lemma collectKey_sum (ρ : Law α) (key : β → J) (f : α → β → Ω → ℂ) (w : J × Ω) :
    collectKey ρ key f w =
      ∑ i : α × β, (ρ.wt i.1:ℂ) * fibre (key i.2) (f i.1 i.2) w := by
  rw [Fintype.sum_prod_type,collectKey,Law.integral]
  simp only [mul_sum]

lemma separate_cost (ρ : Law α) (θ : α → α → ℝ) (K : β → β → ℝ) :
    (∑ i : α × β, ρ.wt i.1 * ∑ j : α × β, ρ.wt j.1 * (θ i.1 j.1 * K i.2 j.2)) =
    ρ.avg (fun a => ρ.avg (θ a)) * ∑ s, ∑ t, K s t := by
  simp only [Fintype.sum_prod_type,Law.avg,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [sum_mul,mul_assoc]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

theorem gram_collect (μ : Ω → ℝ) (ρ : Law α) (key : β → J) (f g : α → β → Ω → ℂ)
    {θ : α → α → ℝ} {K : β → β → ℝ} (hθ : ∀ a b, 0 ≤ θ a b) (hk : ∀ s t, 0 ≤ K s t)
    (h : ∀ a b s t, key s = key t → ‖gram μ (f a s) (g b t)‖ ≤ θ a b * K s t) :
    ‖gram (fun w : J × Ω => μ w.2) (collectKey ρ key f) (collectKey ρ key g)‖ ≤
      ρ.avg (fun a => ρ.avg (θ a)) * ∑ s, ∑ t, K s t := by
  rw [←separate_cost]
  simp_rw [funext (collectKey_sum ρ key f),funext (collectKey_sum ρ key g)]
  refine gram_sum_bound _ (p:=fun i : α × β => ρ.wt i.1) (fun _ => ρ.nn _) 
    (fun i => fibre (key i.2) (f i.1 i.2)) (fun i => fibre (key i.2) (g i.1 i.2)) ?_
  intro i j
  rw [gram_fibre]
  split
  · exact h _ _ _ _ ‹_›
  · rw [norm_zero];exact mul_nonneg (hθ _ _) (hk _ _)

end
end Inverse47

-- MomentSetup
/-!
Parameters shared by the successive finite transfers and costs of the two pair estimates.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

structure Survey (S : Finset ℤ) (Γ : Finset Giant) (a b m : ℕ) where
  A : MasksFamily
  X : ℕ
  N : ℕ
  V : ℕ
  H : ℕ
  t : ℕ
  L : ℕ
  ν : Law Γ
  ψ : ℕ → ℝ
  D : ℝ
  c : ℝ
  K : ℝ
  R : ℝ
  T : ℝ
  η : ℝ
  J : ℝ
  err : ℝ
  band : BulkRange a b
  mask : ∃ U, Masks U A
  mix : WindowMix ν A X H L
  freq : FreqBudget S N D
  many : 0 < m
  cls : ClassControl K
  Kpos : 0 < K
  Rnn : 0 ≤ R
  cnn : 0 ≤ c
  calm : 40*c ≤ 1
  pos : ∀ i, 0 ≤ ψ i
  enn : 0 ≤ err

namespace Survey
variable (d : Survey S Γ a b m)

def rates (C P : Finset ℕ) := (4:ℝ)*3^C.card*d.R*32^P.card

def normal (C P : Finset ℕ) (s t : FrequencyTree S n) :=
  d.err + d.rates C P * freqCharge S d.D d.V n s t

def signed (C P : Finset ℕ) := d.err + d.rates C P * (40*d.c)^d.t

def normLimit (n : ℕ) (C P : Finset ℕ) := ∑ s : FrequencyTree S n, ∑ t, d.normal C P s t

def signedLimit (n : ℕ) (C P : Finset ℕ) :=
  (Fintype.card (FrequencyTree S n):ℝ)^2 * d.signed C P

def momentLimit (n : ℕ) (C P : Finset ℕ) :=
  straightRate (Fintype.card (TreeLeafIndex n)) m * d.normLimit n C P + d.signedLimit n C P

lemma rates_nn (C P : Finset ℕ) : 0 ≤ d.rates C P := by
  have := d.Rnn
  unfold rates;positivity

lemma normal_nn (C P : Finset ℕ) (s t : FrequencyTree S n) : 0 ≤ d.normal C P s t := by
  exact add_nonneg d.enn (mul_nonneg (d.rates_nn C P) (charge_nonneg ..))

lemma signed_nn (C P : Finset ℕ) : 0 ≤ d.signed C P := by
  exact add_nonneg d.enn (mul_nonneg (d.rates_nn C P)
    (pow_nonneg (mul_nonneg (by norm_num) d.cnn) _))

lemma norm_nn (n : ℕ) (C P : Finset ℕ) : 0 ≤ d.normLimit n C P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => d.normal_nn _ _ _ _

lemma cross_nn (n : ℕ) (C P : Finset ℕ) : 0 ≤ d.signedLimit n C P :=
  mul_nonneg (sq_nonneg _) (d.signed_nn C P)

lemma moment_nn (n : ℕ) (C P : Finset ℕ) : 0 ≤ d.momentLimit n C P := by
  exact add_nonneg (mul_nonneg (by unfold straightRate;positivity) (d.norm_nn _ _ _))
    (d.cross_nn _ _ _)

def comparisonOK (C P : Finset ℕ) (u v : Assignment S n m) :=
  TopSetup d.D d.N d.t a b d.H C P u v ∧
    expectedCost d.X d.L d.H d.J +
      4*3^C.card*jointCost u v a b (pairQ u v) P d.K d.T d.η d.R ≤ d.err

def admissible (P G : Finset ℕ) :=
  Disjoint P G ∧ ∀ p ∈ P, Calm d.A d.c p

def regular (W W' : Win Γ a b n m) :=
  ∀ w, WindowRegular (pairWin d.ψ W W' w) d.L d.R d.T d.η d.J

def rectangle (n : ℕ) : Rect Γ a b n m d.L → ℝ := rectWt d.ν d.band d.ψ

def shape (C G : Finset ℕ) (u : Assignment S n m) (W : Win Γ a b n m) :
    Rect Γ a b n m d.L → ℂ :=
  rectFun (modeTerm d.A d.X d.V C G (frequencyRoot n u.freq).val u W)

end Survey

end
end Inverse47

-- MomentEntry
/-!
The cost of a single Gram entry in both cases, including the contribution of each distinct pivot prime.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

namespace Survey
variable {d : Survey S Γ a b m} {W W' : Win Γ a b n m}

def price (d : Survey S Γ a b m) (C P : Finset ℕ) (s t : FrequencyTree S n) (same : Bool) :=
  if same then d.normal C P s t else d.signed C P

lemma price_nn (d : Survey S Γ a b m) (C P : Finset ℕ) (s t : FrequencyTree S n) (same : Bool) :
    0 ≤ d.price C P s t same := by
  unfold price
  split
  · exact d.normal_nn .. 
  · exact d.signed_nn ..

lemma entry (h : d.comparisonOK C P u v) (hp : d.admissible P G) (hr : d.regular W W')
    (hj : frequencyRoot n u.freq = frequencyRoot n v.freq) (same : Bool)
    (hs : same → u.relabel = v.relabel) (hd : same = false → ¬ Straight (relative u v)) :
    ‖(massOf (pivotSet u v):ℂ) *
      gram (d.rectangle n) (d.shape C G u W) (d.shape C G v W')‖ ≤
      d.price C P u.freq v.freq same := by
  obtain ⟨U,hm⟩ := d.mask
  let j := frequencyRoot n u.freq
  have hh := fixed_comparison (G:=G) (V:=d.V) h.1 d.mix j.property hm hr hp.2 d.cnn d.calm d.many
    d.cls d.Kpos same hs
  unfold shape rectangle
  rw [←hj,h.1.gram_eq d.mix j.property hm hp.1]
  refine hh.trans ?_
  rw [comparisonCost,mul_add,add_comm (_ * _ * _) (_ * _ * _),←add_assoc]
  refine (add_le_add_left h.2 _).trans_eq ?_
  cases same
  · simp only [price,Bool.false_eq_true,↓reduceIte,kernelLimit,relabelFactor,
      ite_eq_right (hd rfl),signed,rates]
    ring
  · simp only [price,↓reduceIte,kernelLimit,normal,rates]
    ring

lemma scale_entry {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (f g : Ω → ℂ) (p q r : ℕ)
    (hr : 0 < r) {B : ℝ} (h : ‖(r:ℂ)*gram μ f g‖ ≤ B) :
    ‖gram μ (fun w => (p:ℂ)*f w) (fun w => (q:ℂ)*g w)‖ ≤
      ((p:ℝ)*q/r)*B := by
  have he : gram μ (fun w => (p:ℂ)*f w) (fun w => (q:ℂ)*g w) = (p:ℂ)*q*gram μ f g := by
    simp only [gram,map_mul,map_natCast,mul_sum]
    exact sum_congr rfl fun w _ => by ring
  rw [he,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  rw [norm_mul,Complex.norm_natCast] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ p*q/r by positivity))
  rw [←mul_assoc,div_mul_cancel₀ _ (by positivity)]

end Survey

end
end Inverse47

-- MomentPacket
/-!
One family of histories at fixed outer nonbulk data.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {h k : α} {e f : Equiv.Perm (Slots n m)}

/-- The law of the internal compensation choices, their labelled product,
and the remaining real-variable weights for each choice and frequency tree. -/
structure Packet (S : Finset ℤ) (a b n m : ℕ) (α : Type) [Fintype α] where
  draw : Law α
  parts : α → SplitTree n
  scale : α → ℕ
  weight : α → FrequencyTree S n → Bulk a b n m → ℕ → ℕ → ℂ

namespace Packet
variable (F : Packet S a b n m α)

def active (h : α) := ∃ s x i y, F.weight h s x i y ≠ 0

def setup (h : α) (s : FrequencyTree S n) (e : Equiv.Perm (Slots n m)) :
    Assignment S n m := ⟨s,F.parts h,e⟩

def two (h k : α) := pivots n (F.parts h) ∪ pivots n (F.parts k)

def ratio (h k : α) : ℝ := (F.scale h:ℝ)*F.scale k/massOf (F.two h k)

def bill := F.draw.avg fun h => F.draw.avg (F.ratio h)

def win (h : α) (s : FrequencyTree S n) (e : Equiv.Perm (Slots n m)) :
    Win Γ a b n m := fun w x i => F.weight h s (x ∘ e) i w.val.size

def signal (d : Survey S Γ a b m) (C G : Finset ℕ) (e : Equiv.Perm (Slots n m))
    (h : α) (s : FrequencyTree S n) (z : Rect Γ a b n m d.L) :=
  (F.scale h:ℂ) * d.shape C G (F.setup h s e) (F.win h s e) z

def vector (d : Survey S Γ a b m) (C G : Finset ℕ) (e : Equiv.Perm (Slots n m)) :=
  collectKey F.draw (frequencyRoot n) (F.signal d C G e)

structure Sound (d : Survey S Γ a b m) (C P G : Finset ℕ) : Prop where
  calm : d.admissible P G
  valid : ∀ h k, F.active h → F.active k → ∀ s r e f,
    d.comparisonOK C P (F.setup h s e) (F.setup k r f)
  smooth : ∀ h k, F.active h → F.active k → ∀ s r e f,
    d.regular (F.win h s e) (F.win k r f)

lemma ratio_nn (h k : α) : 0 ≤ F.ratio h k := by unfold ratio;positivity

lemma bill_nn : 0 ≤ F.bill :=
  sum_nonneg fun h _ => mul_nonneg (F.draw.nn h) (sum_nonneg fun k _ =>
    mul_nonneg (F.draw.nn k) (F.ratio_nn h k))

variable {F}
lemma inactive (ha : ¬ F.active h) (z : Rect Γ a b n m d.L) :
    F.signal d C G e h s z = 0 := by
  have he : ∀ s x i y, F.weight h s x i y = 0 := by
    unfold active at ha;push Not at ha;exact ha
  simp [signal,Survey.shape,rectFun,modeTerm,payload,win,he]

end Packet

end
end Inverse47

-- MomentSum
/-!
Combined bound on the symmetrized transforms, after summation over all frequencies and all compensation choices.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {h k : α} {e f : Equiv.Perm (Slots n m)}

namespace Packet
variable {F : Packet S a b n m α}

lemma Sound.signal_bound (ha : F.Sound d C P G) (e f : Equiv.Perm (Slots n m))
    (same : Bool) (hs : same → e = f) (hd : same = false → ¬ Straight (f.trans e.symm))
    (h k : α) (s r : FrequencyTree S n) (hj : frequencyRoot n s = frequencyRoot n r) :
    ‖gram (d.rectangle n) (F.signal d C G e h s) (F.signal d C G f k r)‖ ≤
      F.ratio h k * d.price C P s r same := by
  have hn := mul_nonneg (F.ratio_nn h k) (d.price_nn C P s r same)
  by_cases hh : F.active h
  · by_cases hk : F.active k
    · have hv := ha.valid h k hh hk s r e f
      have hb := Survey.entry hv ha.calm (ha.smooth h k hh hk s r e f) hj same hs hd
      exact Survey.scale_entry _ _ _ _ _ _ (massOf_pos hv.1.restored) hb
    · simpa only [gram,inactive hk,map_zero,mul_zero,sum_const_zero,norm_zero] using hn
  · simpa only [gram,inactive hh,zero_mul,mul_zero,sum_const_zero,norm_zero] using hn

lemma Sound.vector_bound (ha : F.Sound d C P G) (e f : Equiv.Perm (Slots n m))
    (same : Bool) (hs : same → e = f) (hd : same = false → ¬ Straight (f.trans e.symm)) :
    ‖gram (fun w : S × Rect Γ a b n m d.L => d.rectangle n w.2)
        (F.vector d C G e) (F.vector d C G f)‖ ≤
      F.bill * (∑ s : FrequencyTree S n, ∑ r, d.price C P s r same) :=
  gram_collect _ _ _ _ _ F.ratio_nn (fun s r => d.price_nn C P s r same)
    (ha.signal_bound e f same hs hd)

lemma signed_sum (d : Survey S Γ a b m) :
    (∑ s : FrequencyTree S n, ∑ r, d.price C P s r false) = d.signedLimit n C P := by
  simp only [Survey.price,Bool.false_eq_true,↓reduceIte,sum_const,card_univ,
    nsmul_eq_mul,Survey.signedLimit]
  ring

lemma Sound.norm_bound (ha : F.Sound d C P G) (e : Equiv.Perm (Slots n m)) :
    energy (fun w : S × Rect Γ a b n m d.L => d.rectangle n w.2)
        (F.vector d C G e) ≤ F.bill * d.normLimit n C P := by
  have hp : ∀ w : S × Rect Γ a b n m d.L, 0 ≤ d.rectangle n w.2 :=
    fun w => rectWt_nn d.ν d.band d.pos w.2
  rw [←norm_gram_self hp]
  exact ha.vector_bound e e true (fun _ => rfl) (by simp)

lemma Sound.cross_bound (ha : F.Sound d C P G) (e f : Equiv.Perm (Slots n m))
    (hl : ¬ Straight (f.trans e.symm)) :
    ‖gram (fun w : S × Rect Γ a b n m d.L => d.rectangle n w.2)
        (F.vector d C G e) (F.vector d C G f)‖ ≤ F.bill * d.signedLimit n C P := by
  refine (ha.vector_bound e f false (by simp) (fun _ => hl)).trans_eq ?_
  rw [signed_sum]

theorem Sound.energy_bound (ha : F.Sound d C P G) :
    energy (fun w : S × Rect Γ a b n m d.L => d.rectangle n w.2)
      (fun w => uavg fun e => F.vector d C G e w) ≤ F.bill * d.momentLimit n C P := by
  have hp : ∀ w : S × Rect Γ a b n m d.L, 0 ≤ d.rectangle n w.2 :=
    fun w => rectWt_nn d.ν d.band d.pos w.2
  have h := permutation_gain hp d.many (F.vector d C G)
    (mul_nonneg F.bill_nn (d.norm_nn n C P)) (mul_nonneg F.bill_nn (d.cross_nn n C P))
  refine (h ha.norm_bound ha.cross_bound).trans_eq ?_
  rw [Survey.momentLimit,mul_add,mul_left_comm F.bill]

end Packet

end
end Inverse47

-- MomentCoeff
/-!
Coefficients as a sum of labelled histories. Permuting the bulk inputs recovers exactly the vector in the Gram estimate.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {h k : α} {e f : Equiv.Perm (Slots n m)}


lemma perm_injective {I Z : Type*} (x : I → Z) (e : Equiv.Perm I) :
    Function.Injective (x ∘ e) ↔ Function.Injective x := by
  refine ⟨fun h i j hij => ?_,fun h => h.comp e.injective⟩
  have he : e.symm i = e.symm j := h (by simp only [Function.comp_apply,e.apply_symm_apply,hij])
  exact e.symm.injective he

lemma perm_values {I : Type} [Fintype I] (x : I → primeBand a b) (e : Equiv.Perm I) :
    bulkValues (x ∘ e) = bulkValues x := by
  ext p
  simp only [bulkValues,mem_image,mem_univ,true_and,Function.comp_apply]
  exact (e.surjective.exists (p:=fun i => (x i).val = p)).symm

namespace Packet
variable {F : Packet S a b n m α}

variable (F d)

def summand (C : Finset ℕ) (h : α) (s : FrequencyTree S n) (x : Bulk a b n m) (i y : ℕ) :=
  if Function.Injective x then
    (F.scale h:ℂ) * (F.weight h s x i y *
      (F.setup h s (Equiv.refl _)).term d.V d.A C i y (bulkInt ∘ x))
  else 0

def coeffAt (C : Finset ℕ) (j : S) (x : Bulk a b n m) (i y : ℕ) :=
  F.draw.integral fun h => ∑ s : FrequencyTree S n,
    if frequencyRoot n s = j then F.summand d C h s x i y else 0

def residual (C G : Finset ℕ) (j : S) (w : Γ) (x : Bulk a b n m) (i : ℕ) :=
  blockFT d.A (lightCut d.X) w.val (C ∪ bulkValues x) G i j.val *
    F.coeffAt d C j x i w.val.size

lemma vector_eq (C G : Finset ℕ) (j : S) (w : Γ) (x : Bulk a b n m) (i : Fin d.L)
    (e : Equiv.Perm (Slots n m)) :
    F.vector d C G e (j,w,x,i) = F.residual d C G j w (x ∘ e) i := by
  rw [vector,collectKey,residual,perm_values,coeffAt,Law.integral_mul_left]
  refine congrArg F.draw.integral (funext fun h => ?_)
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  by_cases he : frequencyRoot n s = j
  · simp only [fibre,signal,Survey.shape,rectFun,modeTerm,payload,win,summand,setup,he,↓reduceIte,perm_injective]
    split
    · rw [mul_left_comm]
      rfl
    · simp
  · simp only [fibre,ite_eq_right he,mul_zero]

end Packet

end
end Inverse47

-- MomentWindow
/-!
Return from the abstract Gram space to the integer and prime sampling window.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {h k : α} {e f : Equiv.Perm (Slots n m)}

namespace Packet
variable {F : Packet S a b n m α}

def averaged (F : Packet S a b n m α) (d : Survey S Γ a b m) (C G : Finset ℕ)
    (j : S) (w : Γ) (x : Bulk a b n m) (i : ℕ) :=
  uavg fun e : Equiv.Perm (Slots n m) => F.residual d C G j w (x ∘ e) i

def window (F : Packet S a b n m α) (d : Survey S Γ a b m) (C G : Finset ℕ) :=
  ∑ j : S, d.ν.avg fun w => (bulkDraws _ d.band).avg fun x =>
    (d.L:ℝ)⁻¹ * ∑ i ∈ range d.L, d.ψ i * ‖F.averaged d C G j w x i‖^2

lemma window_eq (F : Packet S a b n m α) (d : Survey S Γ a b m) (C G : Finset ℕ) :
    F.window d C G =
      energy (fun w : S × Rect Γ a b n m d.L => d.rectangle n w.2)
        (fun w => uavg fun e => F.vector d C G e w) := by
  rw [window,energy,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [←energy_rect d.ν d.band d.ψ (F.averaged d C G j)]
  refine sum_congr rfl ?_
  rintro ⟨w,x,i⟩ _
  simp only [Survey.rectangle,vector_eq,averaged]

end Packet

end
end Inverse47

-- MomentSupport
/-!
Support conditions of the complete coefficient, inherited from one surviving history.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {h k : α} {e f : Equiv.Perm (Slots n m)}

namespace Packet
variable {F : Packet S a b n m α}

variable {x : Bulk a b n m} {i y : ℕ} {l : S}

lemma choose_term (hz : F.coeffAt d C l x i y ≠ 0) :
    ∃ h s, F.summand d C h s x i y ≠ 0 ∧ frequencyRoot n s = l := by
  unfold coeffAt Law.integral at hz
  obtain ⟨h,_,hh⟩ := exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨s,_,hs⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hh)
  split at hs
  · exact ⟨h,s,hs,‹_›⟩
  · contradiction

lemma live_term (hz : F.summand d C h s x i y ≠ 0) :
    Function.Injective x ∧ F.weight h s x i y ≠ 0 ∧
    ProperTree S d.V n s (F.parts h) C
      ((F.setup h s (Equiv.refl _)).leaf (bulkInt ∘ x)) i y := by
  unfold summand Assignment.term at hz
  split at hz
  · have hv := right_ne_zero_of_mul hz
    refine ⟨‹_›,left_ne_zero_of_mul hv,?_⟩
    have ht := right_ne_zero_of_mul hv
    split at ht
    next htest => exact htest
    · contradiction
  · contradiction

lemma support_coeff (hz : F.coeffAt d C l x i y ≠ 0) :
    Function.Injective x ∧ Nat.Coprime i y ∧ inputNZ (C ∪ bulkValues x) i ∧
    inputNZ (C ∪ bulkValues x) y ∧ IsCoprime (i:ℤ) l.val ∧ IsCoprime (y:ℤ) l.val := by
  obtain ⟨h,s,ht,rfl⟩ := choose_term hz
  obtain ⟨hi,_,hv⟩ := live_term ht
  have hc := hv.clear
  refine ⟨hi,?_,fresh_values _ hc.left,fresh_values _ hc.right,hv.integer.head⟩
  simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using hc.xy

lemma Sound.primes (ha : F.Sound d C P G) (hz : F.coeffAt d C l x i y ≠ 0) :
    primeList (C ∪ bulkValues x) := by
  obtain ⟨h,s,ht,_⟩ := choose_term hz
  have hh : F.active h := ⟨s,x,i,y,(live_term ht).2.1⟩
  exact (ha.valid h h hh hh s s (Equiv.refl _) (Equiv.refl _)).1.all_prime x

lemma Sound.window_bound (ha : F.Sound d C P G) :
    F.window d C G ≤ F.bill * d.momentLimit n C P := by
  rw [window_eq];exact ha.energy_bound

end Packet

end
end Inverse47

-- BulkPermute
/-!
The unchanged bulk prior permits a free average over all allocations to leaves.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {I Z : Type*}

def preLabel (e : Equiv.Perm I) : Equiv.Perm (I → Z) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by ext; simp
  right_inv x := by ext; simp

variable [Fintype I] [DecidableEq I] [Fintype Z]

lemma iid_invariant (μ : Law Z) (x : I → Z) (e : Equiv.Perm I) :
    (Law.iid I μ).wt (x ∘ e) = (Law.iid I μ).wt x :=
  Equiv.prod_comp e (fun i => μ.wt (x i))

lemma iid_permute (μ : Law Z) (f : (I → Z) → ℂ) (e : Equiv.Perm I) :
    (Law.iid I μ).integral (fun x => f (x ∘ e)) = (Law.iid I μ).integral f := by
  refine Fintype.sum_equiv (preLabel e) _ _ fun x => ?_
  simp only [preLabel,Equiv.coe_fn_mk,iid_invariant]

lemma iid_sym (μ : Law Z) (f : (I → Z) → ℂ) :
    (Law.iid I μ).integral f =
      (Law.iid I μ).integral fun x => uavg fun e : Equiv.Perm I => f (x ∘ e) := by
  rw [←uavg_integral (Law.iid I μ) (fun (e : Equiv.Perm I) x => f (x ∘ e))]
  simp only [iid_permute,uavg_const]

end
end Inverse47

-- TerminalGain
/-!
The first factor of terminal Cauchy–Schwarz. A common short cell for the two large moduli gives injectivity after reduction.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {d : Survey S Γ a b m} {B : ℝ}

def gate (A : MasksFamily) (δ : ℝ) (x y : Giant) (z : ℕ) (j : ℤ) :=
  if (y.size*z).Coprime x.size ∧ IsCoprime (x.size:ℤ) j then
    giantFT A δ x (y.size*z) j
  else 0

structure Cover (d : Survey S Γ a b m) (B : ℝ) : Prop where
  nn : 0 ≤ B
  pos : 0 < d.L
  short : ∀ w : Γ, w.val.size < d.L
  inject : Function.Injective (fun w : Γ => w.val.size)
  residue : ∀ x : Γ, Function.Injective (fun w : Γ => (w.val.size:ZMod x.val.size))
  atom : ∀ w : Γ, d.ν.wt w * d.L ≤ B
  smooth : ∀ w : Γ, d.ν.wt w * d.L ≤ B * d.ψ w.val.size

lemma terminal_inj {p a b z : ℕ} (ha : (a*z).Coprime p) (hb : (b*z).Coprime p)
    (hj : IsCoprime (p:ℤ) j) (he : fracClass p j (a*z) = fracClass p j (b*z)) :
    (a:ZMod p) = (b:ZMod p) := by
  have h := (frac_cross ha hb).mp he
  have hz : IsCoprime (p:ℤ) z := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.coprime_mul_iff_left.mp ha).2.symm
  have ht : (p:ℤ) ∣ (b:ℤ)-a := (hj.mul_right hz).dvd_of_dvd_mul_left (by
    convert h using 1;push_cast;ring)
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    sub_eq_zero] at ht
  exact ht.symm

lemma Cover.terminal (hd : Cover d B) (x : Γ) (z : ℕ) (j : ℤ) :
    d.ν.avg (fun y => ‖gate d.A (lightCut d.X) x.val y.val z j‖^2) ≤ B*4 := by
  obtain ⟨U,h⟩ := d.mask
  let key := fun y : Γ => fracClass x.val.size j (y.val.size*z)
  let ok := fun y : Γ => (y.val.size*z).Coprime x.val.size ∧ IsCoprime (x.val.size:ℤ) j
  let M := univ.filter ok
  let f := fun t => ‖kept d.A x.val (lightCut d.X) t‖^2
  have hkey : Set.InjOn key M := by
    intro y hy w hw he
    obtain ⟨ha,hj⟩ := (mem_filter.mp hy).2
    exact hd.residue x (terminal_inj ha (mem_filter.mp hw).2.1 hj he)
  have hs : ∑ y ∈ M, f (key y) ≤ 4 := by
    rw [←sum_image hkey]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
    exact kept_energy h _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hd.nn)
  unfold M
  rw [Law.avg,mul_sum,sum_filter]
  refine sum_le_sum fun y _ => ?_
  unfold gate
  change _ ≤ if ok y then _ else _
  by_cases hy : ok y
  · rw [ite_eq_left hy,ite_eq_left hy,giantFT,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,Real.sq_sqrt (Nat.cast_nonneg _),←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hd.short x).le) (d.ν.nn y)).trans
        (hd.atom y)) (sq_nonneg _)
  · rw [ite_eq_right hy,ite_eq_right hy,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]

end
end Inverse47

-- TerminalCauchy
/-!
Cauchy–Schwarz followed by enlargement of the remaining giant prior.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {d : Survey S Γ a b m} {B : ℝ}

variable {I : Type*} [Fintype I]

lemma Cover.enlarge (h : Cover d B) (f : ℕ → ℂ) :
    d.ν.avg (fun x => ‖f x.val.size‖^2) ≤
      B*((d.L:ℝ)⁻¹ * ∑ i ∈ range d.L, d.ψ i * ‖f i‖^2) := by
  have hb := sum_embed _ h.inject h.short (F:=fun i => d.ψ i * ‖f i‖^2)
    (fun i => mul_nonneg (d.pos i) (sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by positivity)) h.nn)
  rw [Law.avg,mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hh := (le_div_iff₀ (Nat.cast_pos.mpr h.pos)).mpr (h.smooth x)
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (by ring)

lemma Cover.swap (h : Cover d B) (μ : Law I) (f : Γ → I → ℕ → ℂ) :
    d.ν.avg (fun x => μ.avg fun z => d.ν.avg fun y => ‖f y z x.val.size‖^2) ≤
      B * d.ν.avg (fun y => μ.avg fun z =>
        (d.L:ℝ)⁻¹ * ∑ i ∈ range d.L, d.ψ i * ‖f y z i‖^2) := by
  rw [Law.avg_comm d.ν μ (fun x z => d.ν.avg fun y => ‖f y z x.val.size‖^2),
    Law.avg_comm d.ν μ (fun y z => (d.L:ℝ)⁻¹ * ∑ i ∈ range d.L, d.ψ i * ‖f y z i‖^2),
    ←μ.avg_mul_const]
  refine μ.avg_mono fun z => ?_
  rw [Law.avg_comm d.ν d.ν (fun x y => ‖f y z x.val.size‖^2),←d.ν.avg_mul_const]
  exact d.ν.avg_mono fun y => h.enlarge (f y z)

lemma Cover.terminal_cauchy (h : Cover d B) (μ : Law I) (f : Γ → I → ℕ → ℂ)
    (q : I → ℕ) (j : ℤ) :
    ‖d.ν.integral (fun x => μ.integral fun z => d.ν.integral fun y =>
      gate d.A (lightCut d.X) x.val y.val (q z) j * f y z x.val.size)‖^2 ≤
      (B*4*B)*d.ν.avg (fun y => μ.avg fun z =>
        (d.L:ℝ)⁻¹ * ∑ i ∈ range d.L, d.ψ i * ‖f y z i‖^2) := by
  have hp := mul_nonneg h.nn (show (0:ℝ) ≤ 4 by norm_num)
  rw [mul_assoc (B*4)]
  refine (d.ν.jensen _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (h.swap μ f) hp))
  rw [← d.ν.avg_mul_const]
  refine d.ν.avg_mono fun x => (μ.jensen _).trans ?_
  rw [← μ.avg_mul_const]
  refine μ.avg_mono fun z => (d.ν.cauchy
    (fun y => gate d.A (lightCut d.X) x.val y.val (q z) j)
    (fun y => f y z x.val.size)).trans ?_
  exact mul_le_mul_of_nonneg_right (h.terminal x _ _)
    (sum_nonneg fun i _ => mul_nonneg (d.ν.nn i) (sq_nonneg _))

end
end Inverse47

-- TerminalBound
/-!
A complete terminal bound for a sound family of histories at fixed outer nonbulk data.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {h k : α} {e f : Equiv.Perm (Slots n m)}

namespace Packet
variable {F : Packet S a b n m α}

variable {B : ℝ}

def mode (F : Packet S a b n m α) (d : Survey S Γ a b m) (C G : Finset ℕ)
    (j : S) (x : Γ) (z : Bulk a b n m) (y : Γ) :=
  fullFT d.A (lightCut d.X) x.val y.val (C ∪ bulkValues z) G j.val *
    F.coeffAt d C j z x.val.size y.val.size

def oneFreq (F : Packet S a b n m α) (d : Survey S Γ a b m) (C G : Finset ℕ) (j : S) :=
  d.ν.integral fun x => (bulkDraws _ d.band).integral fun z =>
    d.ν.integral (F.mode d C G j x z)

def eta (F : Packet S a b n m α) (d : Survey S Γ a b m) (C G : Finset ℕ) :=
  ∑ j : S, F.oneFreq d C G j

lemma Sound.mode_eq (h : F.Sound d C P G) (j : S) (x : Γ) (z : Bulk a b n m) (y : Γ) :
    F.mode d C G j x z y =
      gate d.A (lightCut d.X) x.val y.val (massOf (C ∪ bulkValues z)) j *
        F.residual d C G j y z x.val.size := by
  rw [mode,residual,full_block,mul_assoc,gate]
  by_cases hc : F.coeffAt d C j z x.val.size y.val.size = 0
  · simp only [hc,mul_zero]
  obtain ⟨_,hxy,hx,_,hj,_⟩ := support_coeff hc
  have hk := (inputNZ_iff (h.primes hc)).mp hx
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast] at hk
  rw [ite_eq_left (And.intro (hxy.symm.mul_left hk) hj)]

lemma Sound.one_eq (h : F.Sound d C P G) (j : S) :
    F.oneFreq d C G j =
    d.ν.integral fun x => (bulkDraws _ d.band).integral fun z =>
      d.ν.integral fun y =>
        gate d.A (lightCut d.X) x.val y.val (massOf (C ∪ bulkValues z)) j *
          F.averaged d C G j y z x.val.size := by
  unfold oneFreq bulkDraws
  refine congrArg d.ν.integral (funext fun x => ?_)
  rw [iid_sym (bulkLaw d.band) (fun z => d.ν.integral (F.mode d C G j x z))]
  refine congrArg (bulkDraws _ d.band).integral (funext fun z => ?_)
  rw [uavg_integral d.ν (fun (e : Equiv.Perm (Slots n m)) y => F.mode d C G j x (z ∘ e) y)]
  refine congrArg d.ν.integral (funext fun y => ?_)
  simp only [h.mode_eq,perm_values,uavg_const_mul,averaged]

theorem Sound.terminal_bound (h : F.Sound d C P G) (hB : Cover d B) :
    ‖F.eta d C G‖^2 ≤ S.card * (B*4*B) * (F.bill * d.momentLimit n C P) := by
  have hc := weighted_jensen univ (fun _ : S => 1) (fun _ _ => zero_le_one)
    (F.oneFreq d C G)
  simp only [Complex.ofReal_one,one_mul,sum_const,card_univ,Fintype.card_coe,
    nsmul_eq_mul,mul_one] at hc
  rw [mul_assoc (S.card:ℝ)]
  refine hc.trans (mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_left h.window_bound (by have := hB.nn;positivity))) (by positivity))
  rw [window,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [h.one_eq]
  exact hB.terminal_cauchy _ (F.averaged d C G j) (fun z => massOf (C ∪ bulkValues z)) j

end Packet

end
end Inverse47

-- SweepData
/-!
Data of a Cauchy step. The fixed choice contains the held spectator group and compensation primes. Each item comprises all the free choices, including the remaining large modulus.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {h k : α} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

structure Sweep (S : Finset ℤ) (a b n m : ℕ) (α I E : Type)
    [Fintype α] [Fintype I] [Fintype E] where
  fixed : Law I
  free : Law E
  held : I → Finset ℕ
  pivot : I → Finset ℕ
  rest : E → Finset ℕ
  sleep : E → Finset ℕ
  F : I → E → Packet S a b n m α

namespace Sweep
abbrev Item (Γ : Finset Giant) (a b n m : ℕ) (S : Finset ℤ) (E : Type) :=
  E × S × Γ × Bulk a b n m

variable (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)

def C (l : I) (z : E) := Z.held l ∪ (Z.pivot l ∪ Z.rest z)
def G (l : I) (z : E) := (Z.C l z ∪ primeBand a b) \ Z.sleep z
def partialG (l : I) (z : E) := Z.G l z \ Z.pivot l
def mass (l : I) := massOf (Z.pivot l)

def eta (d : Survey S Γ a b m) :=
  Z.fixed.integral fun l => Z.free.integral fun z =>
    (Z.F l z).eta d (Z.C l z) (Z.G l z)

def freq (r : Item Γ a b n m S E) := r.2.1.val
def pieces (r : Item Γ a b n m S E) := Z.rest r.1 ∪ bulkValues r.2.2.2
def size (r : Item Γ a b n m S E) := blockSize r.2.2.1.val (Z.pieces r)
def wt (r : Item Γ a b n m S E) :=
  Z.free.wt r.1 * (d.ν.wt r.2.2.1 * (bulkDraws _ d.band).wt r.2.2.2)
def coeff (l : I) (i : ℕ) (r : Item Γ a b n m S E) :=
  (Z.F l r.1).coeffAt d (Z.C l r.1) r.2.1 r.2.2.2 i r.2.2.1.val.size
def amp (l : I) (i : ℕ) (r : Item Γ a b n m S E) :=
  restFT d.A (lightCut d.X) r.2.2.1.val (Z.pieces r) (Z.held l) (Z.G l r.1)
    (freq r) (i*Z.mass l) * Z.coeff d l i r
def weighted (l : I) (i : ℕ) (r : Item Γ a b n m S E) :=
  (Z.wt d r:ℂ)*Z.amp d l i r
def piece (l : I) (x : Γ) (r : Item Γ a b n m S E) :=
  (Z.F l r.1).mode d (Z.C l r.1) (Z.G l r.1) r.2.1 x r.2.2.2 r.2.2.1
def partialSum (l : I) (x : Γ) :=
  ∑ r, (Z.wt d r:ℂ)*Z.piece d l x r

lemma wt_nn (r : Item Γ a b n m S E) : 0 ≤ Z.wt d r :=
  mul_nonneg (Law.nn _ _) (mul_nonneg (Law.nn _ _) (Law.nn _ _))

def diagonal :=
  realWindow Z.fixed d.L d.ψ Z.mass (equalSquare freq Z.size (Z.weighted d))

def cross :=
  signedWindow Z.fixed d.L d.ψ Z.mass (crossMove Z.mass freq Z.size (Z.weighted d))

end Sweep

end
end Inverse47

-- SweepReady
/-!
A nonzero coefficient enforces both the structural prime separation and all local unit input conditions.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {h k : α} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

structure Ready (Z : Sweep S a b n m α I E) (d : Survey S Γ a b m) : Prop where
  sound : ∀ l z, (Z.F l z).Sound d (Z.C l z) (Z.sleep z) (Z.G l z)
  asleep : ∀ z, Z.sleep z ⊆ Z.rest z
  separate : ∀ l z, (∃ k, (Z.F l z).active k) →
    Disjoint (Z.held l) (Z.pivot l ∪ Z.rest z) ∧ Disjoint (Z.pivot l) (Z.rest z)

variable {r : Item Γ a b n m S E}

lemma Ready.alt (h : Z.Ready d) (l : I) (z : E) :
    (Z.F l z).Sound d (Z.C l z) (Z.sleep z) (Z.partialG l z) :=
  let h' := h.sound l z
  ⟨⟨h'.calm.1.mono_right sdiff_subset,h'.calm.2⟩,h'.valid,h'.smooth⟩

def total (Z : Sweep S a b n m α I E) (l : I) (r : Item Γ a b n m S E) :=
  Z.C l r.1 ∪ bulkValues r.2.2.2

lemma total_eq (Z : Sweep S a b n m α I E) (l : I) (r : Item Γ a b n m S E) :
    Z.total l r = Z.held l ∪ (Z.pivot l ∪ Z.pieces r) := by
  simp only [total,C,pieces,union_assoc]

structure Good (Z : Sweep S a b n m α I E) (d : Survey S Γ a b m)
    (l : I) (r : Item Γ a b n m S E) (i : ℕ) : Prop where
  held : Disjoint (Z.held l) (Z.pivot l ∪ Z.pieces r)
  sep : Disjoint (Z.pivot l) (Z.pieces r)
  prime : primeList (Z.total l r)
  large : ∀ p ∈ Z.total l r, d.N < p
  N : 2 ≤ d.N
  cap : massOf (Z.total l r) ≤ d.H
  xy : Nat.Coprime i r.2.2.1.val.size
  left : inputNZ (Z.total l r) i
  right : inputNZ (Z.total l r) r.2.2.1.val.size
  freq : IsCoprime (r.2.2.1.val.size:ℤ) (freq r)
  inj : Function.Injective r.2.2.2

lemma Ready.good (h : Z.Ready d) (hn : Z.coeff d l i r ≠ 0) : Z.Good d l r i := by
  obtain ⟨k,s,ht,_⟩ := Packet.choose_term hn
  have hx : (Z.F l r.1).active k := ⟨s,_,_,_,(Packet.live_term ht).2.1⟩
  have hv := ((h.sound _ _).valid k k hx hx s s (Equiv.refl _) (Equiv.refl _)).1
  have hf := hv.bulkValues_free r.2.2.2
  obtain ⟨h₁,h₂⟩ := h.separate _ _ ⟨k,hx⟩
  obtain ⟨hi,hxy,hx,hy,_,hj⟩ := Packet.support_coeff hn
  rw [C,disjoint_union_left,disjoint_union_left] at hf
  refine ⟨?_,?_,hv.all_prime _,fun _ hp => hv.small_bound _ hp,hv.height,hv.top_bound _,
    hxy,hx,hy,hj,hi⟩
  · rw [pieces,←union_assoc]
    exact disjoint_union_right.mpr ⟨h₁,hf.1⟩
  · exact disjoint_union_right.mpr ⟨h₂,hf.2.1⟩

end Sweep

end
end Inverse47

-- SweepUnits
/-!
Arithmetic consequences of the surviving terms. All denominators satisfy the required primitive conditions.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

lemma input_coprime {F : Finset ℕ} (hp : primeList F) (hx : inputNZ F i) :
    (massOf F).Coprime i := by
  simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using (inputNZ_iff hp).mp hx

lemma apart {F J : Finset ℕ} (hp : primeList F) (hp' : primeList J) (he : Disjoint F J) :
    (massOf F).Coprime (massOf J) := by
  simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using disjoint_coprime hp hp' he

variable {r : Item Γ a b n m S E}

namespace Good
variable (h : Z.Good d l r i)
include h

lemma split :
    primeList (Z.held l) ∧ primeList (Z.pivot l) ∧ primeList (Z.pieces r) := by
  have hp := h.prime
  rw [total_eq] at hp
  exact ⟨hp.mono subset_union_left,(hp.mono subset_union_right).mono subset_union_left,
    (hp.mono subset_union_right).mono subset_union_right⟩

lemma left_split :
    inputNZ (Z.held l) i ∧ inputNZ (Z.pivot l) i ∧ inputNZ (Z.pieces r) i := by
  simpa only [total_eq,inputNZ_union_iff] using h.left

lemma right_split :
    inputNZ (Z.held l) r.2.2.1.val.size ∧ inputNZ (Z.pivot l) r.2.2.1.val.size ∧
      inputNZ (Z.pieces r) r.2.2.1.val.size := by
  simpa only [total_eq,inputNZ_union_iff] using h.right

lemma large_split :
    (∀ p ∈ Z.pivot l, d.N < p) ∧ (∀ p ∈ Z.pieces r, d.N < p) :=
  ⟨fun p hp => h.large p (by rw [total_eq];exact mem_union_right _ (mem_union_left _ hp)),
   fun p hp => h.large p (by rw [total_eq];exact mem_union_right _ (mem_union_right _ hp))⟩

lemma size_pos : 0 < Z.size r := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _))
  (massOf_pos h.split.2.2)

lemma size_coprime : (Z.size r).Coprime (i*Z.mass l) :=
  (h.xy.symm.mul_right (input_coprime h.split.2.1 h.right_split.2.1).symm).mul_left
    ((input_coprime h.split.2.2 h.left_split.2.2).mul_right
      (apart h.split.2.2 h.split.2.1 h.sep.symm))

lemma size_freq : IsCoprime (Z.size r:ℤ) (Sweep.freq r) := by
  rw [size,blockSize,Int.natCast_mul]
  exact h.freq.mul_left (coprime_freq d.freq h.split.2.2 h.large_split.2 r.2.1)

lemma held_coprime : (massOf (Z.held l)).Coprime (i*Z.mass l) :=
  (input_coprime h.split.1 h.left_split.1).mul_right
    (apart h.split.1 h.split.2.1 (disjoint_union_right.mp h.held).1)

lemma held_other : (massOf (Z.held l)).Coprime (Z.size r) :=
  (input_coprime h.split.1 h.right_split.1).mul_right
    (apart h.split.1 h.split.2.2 (disjoint_union_right.mp h.held).2)

end Good

lemma Ready.weighted_ok (h : Z.Ready d) (hn : Z.weighted d l i r ≠ 0) :
    (Z.size r).Coprime (i*Z.mass l) ∧ IsCoprime (Z.size r:ℤ) (Sweep.freq r) ∧ 0 < Z.size r :=
  have hg := h.good (right_ne_zero_of_mul (right_ne_zero_of_mul hn))
  ⟨hg.size_coprime,hg.size_freq,hg.size_pos⟩

end Sweep

end
end Inverse47

-- SweepSum
/-!
Permuting the order of the initial sums at a Cauchy step.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {h k : α} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

lemma Law.integral_sum {U V : Type*} [Fintype U] [Fintype V] (μ : Law U) (f : V → U → ℂ) :
    μ.integral (fun x => ∑ v, f v x) = ∑ v, μ.integral (f v) := by
  simp only [Law.integral,mul_sum];rw [sum_comm]

namespace Sweep
variable (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)

lemma item_sum (f : Item Γ a b n m S E → ℂ) :
    (∑ r, (Z.wt d r:ℂ)*f r) =
      Z.free.integral fun z => ∑ j : S, d.ν.integral fun y =>
        (bulkDraws _ d.band).integral fun x => f (z,j,y,x) := by
  simp only [Law.integral,Fintype.sum_prod_type,wt,Complex.ofReal_mul,mul_sum,mul_assoc]

lemma item_avg (f : Item Γ a b n m S E → ℝ) :
    (∑ r, Z.wt d r*f r) =
      Z.free.avg fun z => ∑ j : S, d.ν.avg fun y =>
        (bulkDraws _ d.band).avg fun x => f (z,j,y,x) := by
  simp only [Law.avg,Fintype.sum_prod_type,wt,mul_sum,mul_assoc]

lemma partial_eq (l : I) (x : Γ) :
    Z.partialSum d l x =
      Z.free.integral fun z => ∑ j : S, (bulkDraws _ d.band).integral fun t =>
        d.ν.integral ((Z.F l z).mode d (Z.C l z) (Z.G l z) j x t) := by
  rw [partialSum,item_sum]
  refine congrArg Z.free.integral (funext fun z => sum_congr rfl fun j _ => ?_)
  exact (Law.integral_comm (bulkDraws _ d.band) _ _).symm

lemma eta_eq :
    Z.eta d = Z.fixed.integral fun l => d.ν.integral (Z.partialSum d l) := by
  rw [eta]
  refine congrArg Z.fixed.integral (funext fun l => ?_)
  simp_rw [funext (Z.partial_eq d l)]
  rw [Law.integral_comm d.ν Z.free]
  refine congrArg Z.free.integral (funext fun z => ?_)
  exact (d.ν.integral_sum (fun j x => (bulkDraws _ d.band).integral fun t =>
    d.ν.integral ((Z.F l z).mode d (Z.C l z) (Z.G l z) j x t))).symm

end Sweep

end
end Inverse47

-- SweepKey
/-!
Full residue-class decomposition with a common factor supported on the fixed prime block.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r : Item Γ a b n m S E}

lemma Ready.pivot_active (h : Z.Ready d) (hg : Z.Good d l r i) :
    Z.pivot l ⊆ Z.G l r.1 := by
  intro p hp
  exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ (mem_union_left _ hp)),
    fun hs => disjoint_left.mp hg.sep hp (mem_union_left _ (h.asleep _ hs))⟩

lemma Ready.held_active (h : Z.Ready d) (hg : Z.Good d l r i) :
    Z.held l ⊆ Z.G l r.1 := by
  intro p hp
  exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _ hp),
    fun hs => disjoint_left.mp hg.held hp (mem_union_right _ (mem_union_left _ (h.asleep _ hs)))⟩

def keyFT (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E) (l : I) (x : Γ)
    (t : ZMod (x.val.size * Z.mass l)) :=
  blockFT d.A (lightCut d.X) x.val (Z.pivot l) (Z.pivot l) (massOf (Z.held l)) t.val

lemma Ready.piece_eq (h : Z.Ready d) (x : Γ) (l : I)
    [NeZero (x.val.size * Z.mass l)] (r : Item Γ a b n m S E) :
    Z.piece d l x r =
      Z.keyFT d l x (fracClass (x.val.size * Z.mass l) (freq r) (Z.size r)) *
        Z.amp d l x.val.size r := by
  have hp : Z.piece d l x r =
      fullFT d.A (lightCut d.X) x.val r.2.2.1.val (Z.total l r) (Z.G l r.1) (freq r) *
      Z.coeff d l x.val.size r := rfl
  rw [hp,amp]
  by_cases hc : Z.coeff d l x.val.size r = 0
  · simp only [hc,mul_zero]
  have hg := h.good hc
  have : NeZero (blockSize x.val (Z.pivot l)) := ‹NeZero (x.val.size * Z.mass l)›
  have hw := (input_coprime hg.split.2.1 hg.left_split.2.1).symm
  have he := full_key (A:=d.A) (δ:=lightCut d.X) (w':=r.2.2.1.val)
    (G:=Z.G l r.1) (j:=freq r) hg.held hg.sep hg.split.2.1 hw hg.size_coprime hg.held_coprime
  rw [total_eq,he,block_active_congr (G':=Z.pivot l)
    (fun p hp => iff_of_true (h.pivot_active hg hp) hp),mul_assoc]
  rfl

lemma Ready.partial_eq (h : Z.Ready d) (x : Γ) (l : I) [NeZero (x.val.size * Z.mass l)] :
    Z.partialSum d l x = ∑ r, Z.keyFT d l x (fracClass (x.val.size * Z.mass l)
      (freq r) (Z.size r)) * Z.weighted d l x.val.size r := by
  refine sum_congr rfl fun r _ => ?_
  rw [h.piece_eq,weighted,mul_left_comm]

end Sweep

end
end Inverse47

-- SweepCauchy
/-!
The one-step inequality including all labels, transforms and prior masses.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {K₀ : ℕ}

lemma Ready.partial_bound (h : Z.Ready d) (hc : ∀ l, (Z.pivot l).card ≤ K₀)
    (l : I) (x : Γ) :
    ‖Z.partialSum d l x‖^2 ≤ (4*2^K₀ * ((x.val.size*Z.mass l:ℕ):ℝ)) *
      classSquare Z.mass freq Z.size (Z.weighted d) l x.val.size := by
  by_cases hz : Z.partialSum d l x = 0
  · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (groupSquare_nonneg _ _)
  obtain ⟨r,_,hr⟩ := exists_ne_zero_of_sum_ne_zero hz
  have he : Z.coeff d l x.val.size r ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hr)
  have hg := h.good he
  have hn : NeZero (x.val.size*Z.mass l) :=
    ⟨Nat.mul_ne_zero (NeZero.ne _) (massOf_pos hg.split.2.1).ne'⟩
  have : NeZero (blockSize x.val (Z.pivot l)) := hn
  obtain ⟨S,hm⟩ := d.mask
  have hs : ∀ p ∈ Z.pivot l, 3 ≤ p :=
    fun p hp => Nat.lt_of_le_of_lt hg.N (hg.large_split.1 p hp)
  have hw := (input_coprime hg.split.2.1 hg.left_split.2.1).symm
  rw [h.partial_eq]
  refine residue_cauchy freq Z.size (Z.weighted d l x.val.size) (Z.keyFT d l x) ?_
  refine (blockFT_cauchy (G:=Z.pivot l) (δ:=lightCut d.X) hm hg.split.2.1 hs hw
    hg.held_coprime).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (hc l)) (by norm_num)) (Nat.cast_nonneg _)

theorem Ready.step (h : Z.Ready d) (hb : Cover d B) (hc : ∀ l, (Z.pivot l).card ≤ K₀) :
    ‖Z.eta d‖^2 ≤ 4*2^K₀*B*(Z.diagonal d + ‖Z.cross d‖) := by
  rw [Z.eta_eq]
  exact rational_step Z.fixed d.ν _ hb.inject hb.short (by positivity) hb.nn d.pos
    (fun y => (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hb.short y).le)
      (d.ν.nn y)).trans (hb.smooth y))
    Z.mass freq Z.size (Z.weighted d) (fun _ _ _ _ hn => h.weighted_ok hn)
    (Z.partialSum d) (h.partial_bound hc)

end Sweep

end
end Inverse47

-- SweepPerm
/-!
Symmetrization inside the equal-product diagonal. Every compensation factor that was eliminated by Cauchy remains inactive.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r : Item Γ a b n m S E}

def reindex (e : Equiv.Perm (Slots n m)) : Equiv.Perm (Item Γ a b n m S E) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (preLabel e)))

def pairKey (Z : Sweep S a b n m α I E) (r : Item Γ a b n m S E) := (freq r,Z.size r)

lemma key_invariant (Z : Sweep S a b n m α I E) (e : Equiv.Perm (Slots n m))
    (r : Item Γ a b n m S E) :
    Z.pairKey (reindex e r) = Z.pairKey r := by
  change (freq r,blockSize r.2.2.1.val (Z.rest r.1 ∪ bulkValues (r.2.2.2 ∘ e))) = _
  rw [perm_values];rfl

lemma wt_invariant (Z : Sweep S a b n m α I E) (d : Survey S Γ a b m)
    (e : Equiv.Perm (Slots n m)) (r : Item Γ a b n m S E) :
    Z.wt d (reindex e r) = Z.wt d r := by
  change Z.free.wt r.1 * (d.ν.wt r.2.2.1 *
    (bulkDraws _ d.band).wt (r.2.2.2 ∘ e)) = _
  rw [iid_invariant];rfl

lemma sdiff_active {L R F : Finset ℕ} (h : Disjoint L R) :
    ∀ p ∈ L, p ∈ F ↔ p ∈ F \ R := by
  intro p hp
  rw [mem_sdiff,and_iff_left (disjoint_left.mp h hp)]

lemma Ready.amp_eq (h : Z.Ready d) (l : I) (i : ℕ) (r : Item Γ a b n m S E) :
    Z.amp d l i r = (Z.F l r.1).residual d (Z.C l r.1) (Z.partialG l r.1)
      r.2.1 r.2.2.1 r.2.2.2 i := by
  rw [amp,Packet.residual]
  change _ = blockFT _ _ _ (Z.total l r) _ _ _ * Z.coeff d l i r
  by_cases hn : Z.coeff d l i r = 0
  · rw [hn,mul_zero,mul_zero]
  have hg := h.good hn
  rw [restFT,block_active_congr (sdiff_active hg.sep.symm),
    active_congr (sdiff_active (disjoint_union_right.mp hg.held).1),total_eq]
  exact congrArg (· * Z.coeff d l i r)
    (rest_block hg.held hg.sep hg.split.2.1 disjoint_sdiff_self_right)

lemma Ready.amp_perm (h : Z.Ready d) (l : I) (i : ℕ) (r : Item Γ a b n m S E) :
    uavg (fun e => Z.amp d l i (reindex e r)) =
      (Z.F l r.1).averaged d (Z.C l r.1) (Z.partialG l r.1) r.2.1 r.2.2.1 r.2.2.2 i := by
  simp_rw [h.amp_eq]
  rfl

end Sweep

end
end Inverse47

-- SweepFibres
/-!
Weighted diagonal at fixed held data, with a uniform cap on each nonempty equal-product fibre.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

def validItems (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E) (l : I) :=
  univ.filter fun r : Item Γ a b n m S E =>
    ∃ i e, Z.coeff d l i (reindex e r) ≠ 0

def meanSquare (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E) (l : I) (i : ℕ) :=
  ∑ r, Z.wt d r * ‖uavg (fun e => Z.amp d l i (reindex e r))‖^2

lemma square_nn (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E) (l : I) (i : ℕ) :
    0 ≤ Z.meanSquare d l i :=
  sum_nonneg fun r _ => mul_nonneg (Z.wt_nn d r) (sq_nonneg _)

lemma square_cap (hc : FiberCap Z.pairKey (Z.wt d) (Z.validItems d l) B) (hb : 0 ≤ B) (i : ℕ) :
    equalSquare freq Z.size (Z.weighted d) l i ≤ B * Z.meanSquare d l i := by
  refine symmetry_bound Z.pairKey (Z.wt d) (Z.wt_nn d) (Z.amp d l i)
    reindex Z.key_invariant (Z.wt_invariant d) ?_ hb hc
  intro r hr e
  have hv : Z.coeff d l i (reindex e r) = 0 := by
    by_contra hn;exact hr (mem_filter.mpr ⟨mem_univ _,i,e,hn⟩)
  rw [amp,hv,mul_zero]

lemma change_order {J : Type} [Fintype J] (p : J → ℝ) (f : ℕ → J → ℝ)
    (L : ℕ) (ψ : ℕ → ℝ) :
    (L:ℝ)⁻¹ * (∑ i ∈ range L, ψ i * ∑ r, p r * f i r) =
      ∑ r, p r*((L:ℝ)⁻¹ * ∑ i ∈ range L, ψ i * f i r) := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun i _ => by ring

def localGain (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E) (l : I) :=
  Z.free.avg fun z => (Z.F l z).window d (Z.C l z) (Z.partialG l z)

lemma Ready.square_eq (h : Z.Ready d) (l : I) :
    (d.L:ℝ)⁻¹ * (∑ i ∈ range d.L, d.ψ i * Z.meanSquare d l i) = Z.localGain d l := by
  unfold meanSquare
  rw [change_order (Z.wt d) (fun i r => ‖uavg (fun e => Z.amp d l i (reindex e r))‖^2),
    item_avg]
  simp_rw [h.amp_perm]
  rfl

lemma Ready.local_bound (h : Z.Ready d) (l : I) :
    Z.localGain d l ≤ Z.free.avg fun z =>
      (Z.F l z).bill * d.momentLimit n (Z.C l z) (Z.sleep z) :=
  Z.free.avg_mono fun z => (h.alt l z).window_bound

end Sweep

end
end Inverse47

-- SweepDiagonal
/-!
Combining Cauchy, the fibre cap and the packet moment bound. The remaining term is the exact signed difference sum.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {Δ M : ℝ} {K₀ : ℕ}

def FiberLoss (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E) (Δ : ℝ) :=
  ∀ l, ∃ b : ℝ, 0 ≤ b ∧ FiberCap Z.pairKey (Z.wt d) (Z.validItems d l) b ∧
    (Z.mass l:ℝ)*b*d.L ≤ Δ

lemma Ready.diag_bound (h : Z.Ready d) (hc : FiberLoss d Z Δ) (hb : 0 < d.L)
    (hm : ∀ l z, (Z.F l z).bill * d.momentLimit n (Z.C l z) (Z.sleep z) ≤ M) :
    Z.diagonal d ≤ Δ*M := by
  rw [diagonal,realWindow]
  refine Z.fixed.avg_le fun l => ?_
  obtain ⟨b,hb',hv,hl⟩ := hc l
  have hg : Z.localGain d l ≤ M := (h.local_bound l).trans (Z.free.avg_le (hm l))
  have hs := show 0 ≤ Z.localGain d l by
    rw [←h.square_eq l]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ =>
      mul_nonneg (d.pos i) (square_nn d Z l i))
  refine le_trans ?_ (mul_le_mul hl hg hs
    ((mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hb') (Nat.cast_nonneg _)).trans hl))
  rw [←h.square_eq l,mul_assoc _ (d.L:ℝ),mul_inv_cancel_left₀
    (Nat.cast_ne_zero.mpr hb.ne'),mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (square_cap hv hb' i)
    (Nat.cast_nonneg _)) (d.pos i)).trans_eq ?_
  ring

lemma Ready.cross_bound (h : Z.Ready d) (hb : Cover d B)
    (hc : ∀ l, (Z.pivot l).card ≤ K₀) (hf : FiberLoss d Z Δ)
    (hm : ∀ l z, (Z.F l z).bill * d.momentLimit n (Z.C l z) (Z.sleep z) ≤ M) :
    ‖Z.eta d‖^2 ≤ 4*2^K₀*B*(Δ*M + ‖Z.cross d‖) :=
  (h.step hb hc).trans (mul_le_mul_of_nonneg_left (add_le_add_left (h.diag_bound hf hb.pos hm) _)
    (mul_nonneg (by positivity) hb.nn))

variable {J : Type} [Fintype J] [DecidableEq J]
    {p : Item Γ a b n m S E → J → ℕ}

lemma label_loss (hL : 0 < d.L) (hu : ∀ l, 0 < Z.mass l)
    (hp : ∀ r, ∀ j, (p r j).Prime)
    (he : ∀ l, ∀ r ∈ Z.validItems d l, ∏ j, p r j = Z.size r)
    (hi : ∀ r s, freq r = freq s → p r = p s → r = s)
    (hb : 0 ≤ B) (hw : ∀ l, ∀ r ∈ Z.validItems d l, Z.mass l * Z.wt d r * d.L ≤ B) :
    FiberLoss d Z ((Fintype.card J:ℝ)^Fintype.card J * B) := by
  intro l
  have hn := hu l
  have h := label_cap (k:=Z.pairKey) (s:=Z.validItems d l) (p:=p) (fun r _ => hp r)
    (fun r hr r' hr' hh => by rw [he _ r hr,he _ r' hr'];exact congrArg Prod.snd hh)
    (fun r _ s _ hh => hi r s (congrArg Prod.fst hh)) (Z.wt d)
    (B:=B/(Z.mass l*d.L)) (by positivity) (fun r hr => by
      rw [le_div_iff₀ (by positivity)]; rw [← mul_assoc,mul_comm (Z.wt d r)]; exact hw _ _ hr)
  refine ⟨_,?_,h,?_⟩
  · positivity
  apply le_of_eq
  field_simp

end Sweep

end
end Inverse47

-- SweepLabels
/-!
Prime labels for the equal-product fibre. The two factors of the large entry are labelled separately.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {J : Type} [Fintype J] [DecidableEq J] {p : E → J → ℕ}

abbrev Labels (J : Type) (n m : ℕ) := Option (Option (J ⊕ Slots n m))

def tag (p : E → J → ℕ) (r : Item Γ a b n m S E) : Labels J n m → ℕ
  | none => r.2.2.1.val.p
  | some none => r.2.2.1.val.d
  | some (some (.inl i)) => p r.1 i
  | some (some (.inr i)) => (r.2.2.2 i).val

omit [Fintype E] [Fintype J] [DecidableEq J] in
lemma tag_prime (hp : ∀ z j, (p z j).Prime) (r : Item Γ a b n m S E) :
    ∀ i, (tag p r i).Prime := by
  rintro (_|(_|i|i))
  · exact r.2.2.1.val.pprime
  · exact r.2.2.1.val.dprime
  · exact hp _ _
  · exact (primeBand_mem.mp (r.2.2.2 i).property).2.2

omit [Fintype E] [Fintype J] [DecidableEq J] in
lemma tag_inj (hp : Function.Injective p) (hc : Cover d B)
    (r s : Item Γ a b n m S E) (h : freq r = freq s) (he : tag p r = tag p s) : r = s := by
  refine Prod.ext (hp (funext fun i => congrFun he (some (some (.inl i)))))
    (Prod.ext (Subtype.ext h) (Prod.ext (hc.inject ?_)
      (funext fun i => Subtype.ext (congrFun he (some (some (.inr i)))))))
  exact congrArg₂ Nat.mul (congrFun he none) (congrFun he (some none))

lemma mass_values {T : Type} [Fintype T] {x : T → primeBand a b} (hx : Function.Injective x) :
    massOf (bulkValues x) = ∏ i, (x i).val := by
  rw [massOf,bulkValues,prod_image (fun i _ j _ he => hx (Subtype.ext he))]

omit [DecidableEq J] in
lemma tag_eq (ha : Z.Ready d) (hf : ∀ z, Disjoint (Z.rest z) (primeBand a b))
    (hw : ∀ l, ∀ r ∈ Z.validItems d l, ∏ j, p r.1 j = massOf (Z.rest r.1))
    (l : I) (r : Item Γ a b n m S E) (hr : r ∈ Z.validItems d l) :
    ∏ j, tag p r j = Z.size r := by
  obtain ⟨i,e,he⟩ := (mem_filter.mp hr).2
  have hx := (perm_injective r.2.2.2 e).mp (ha.good he).inj
  have hd := (hf r.1).mono_right (bulkValues_sub r.2.2.2)
  rw [size,pieces,blockSize,massOf_union hd,mass_values hx,Fintype.prod_option,
    Fintype.prod_option,Fintype.prod_sum_type,←hw l r hr,mul_assoc]
  rfl

end Sweep

end
end Inverse47

-- SweepCash
/-!
The prior of an ordering multiplied by its free product. This is where the full reciprocal mass of the bulk range enters.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {J : Type} [Fintype J] [DecidableEq J] {p : E → J → ℕ}

def bulkRate (a b n m : ℕ) :=
  (harmonic (primeBand a b))⁻¹ ^ Fintype.card (Slots n m)

lemma bulkRate_nn (ha : BulkRange a b) (n m : ℕ) : 0 ≤ bulkRate a b n m :=
  pow_nonneg (inv_nonneg.mpr (ha.pos.le)) _

lemma bulk_cash (ha : BulkRange a b) (z : Bulk a b n m) (hz : Function.Injective z) :
    (bulkDraws _ ha).wt z * massOf (bulkValues z) = bulkRate a b n m := by
  rw [mass_values hz,Nat.cast_prod,bulkRate]
  change (∏ i, (bulkLaw ha).wt (z i)) * _ = _
  rw [← prod_mul_distrib,←card_univ,←prod_const]
  refine prod_congr rfl fun i _ => ?_
  have hp := (primeBand_mem.mp (z i).property).2.2.ne_zero
  change (↑(z i).val:ℝ)⁻¹ / harmonic (primeBand a b) * (z i).val = _
  rw [div_eq_mul_inv,mul_right_comm,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp),one_mul]

lemma Ready.cash (h : Z.Ready d) (hb : Cover d B)
    (hf : ∀ z, Disjoint (Z.rest z) (primeBand a b))
    (hw : ∀ z, Z.free.wt z * massOf (Z.rest z) ≤ K)
    (r : Item Γ a b n m S E) (hr : r ∈ Z.validItems d l) :
    Z.wt d r * Z.size r ≤ K * (B * bulkRate a b n m) := by
  obtain ⟨i,e,he⟩ := (mem_filter.mp hr).2
  have hx := (perm_injective r.2.2.2 e).mp (h.good he).inj
  have hd := (hf r.1).mono_right (bulkValues_sub r.2.2.2)
  let hy := r.2.2.1
  have hl : d.ν.wt hy * hy.val.size ≤ B :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hb.short hy).le) (d.ν.nn hy)).trans (hb.atom hy)
  rw [size,blockSize,pieces,massOf_union hd,wt,Nat.cast_mul,Nat.cast_mul]
  have hk := (mul_nonneg (Z.free.nn r.1) (Nat.cast_nonneg _)).trans (hw r.1)
  refine le_trans ?_ (mul_le_mul (hw r.1) (mul_le_mul_of_nonneg_right hl
    (bulkRate_nn d.band n m)) (mul_nonneg (mul_nonneg (d.ν.nn _) (Nat.cast_nonneg _))
      (bulkRate_nn d.band n m)) hk)
  rw [←bulk_cash d.band _ hx]
  unfold hy;simp only [Nat.cast_mul];exact le_of_eq (by ring)

lemma by_balance {w u L K R H : ℝ} (h : w*H ≤ R) (hl : K*(u*L) ≤ H)
    (hk : 0 < K) (hw : 0 ≤ w) : u*w*L ≤ R/K := by
  rw [le_div_iff₀ hk]
  exact (show u*w*L*K = w*(K*(u*L)) by ring).trans_le
    ((mul_le_mul_of_nonneg_left hl hw).trans h)

end Sweep

end
end Inverse47

-- SweepLoss
/-!
Explicit diagonal loss as a function of the logarithmic balance ratio and the nonbulk prior cap.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {J : Type} [Fintype J] [DecidableEq J] {p : E → J → ℕ}

def labelNumber (q n m : ℕ) := q + 2^n*m + 1 + 1

def loss (a b n m q : ℕ) (K B R : ℝ) :=
  let H := labelNumber q n m
  (H:ℝ)^H * (K*(B*bulkRate a b n m)/R)

lemma Ready.fibre_loss (h : Z.Ready d) (hc : Cover d B)
    (hu : ∀ l, 0 < Z.mass l)
    (hp : ∀ z j, (p z j).Prime) (hi : Function.Injective p)
    (hf : ∀ z, Disjoint (Z.rest z) (primeBand a b))
    (he : ∀ l, ∀ r ∈ Z.validItems d l, ∏ j, p r.1 j = massOf (Z.rest r.1))
    (hk : 0 ≤ K) (hw : ∀ z, Z.free.wt z * massOf (Z.rest z) ≤ K)
    (hr : 0 < R)
    (hl : ∀ l, ∀ r ∈ Z.validItems d l, R*((Z.mass l:ℝ)*d.L) ≤ Z.size r) :
    FiberLoss d Z (loss a b n m (Fintype.card J) K B R) := by
  have hn : 0 ≤ K * (B * bulkRate a b n m)/R :=
    div_nonneg (mul_nonneg hk (mul_nonneg hc.nn (bulkRate_nn d.band n m))) hr.le
  have hx := label_loss hc.pos hu (tag_prime hp) (tag_eq h hf he) (tag_inj hi hc) hn
    (fun l r hr' => by_balance (h.cash hc hf hw r hr') (hl l r hr') hr (Z.wt_nn d r))
  have hcard : Fintype.card (Labels J n m) = labelNumber (Fintype.card J) n m := by
    simp only [Labels,Slots,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_fin,card_treeLeafIndex,labelNumber]
  rw [hcard] at hx
  exact hx

end Sweep

end
end Inverse47

-- CrossTerms
/-!
The signed difference as an integral over two independent lists.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {a b n m N t H L V X : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m} {A : MasksFamily} {U G : Finset ℕ}
    {Γ : Finset Giant} {ν : Law Γ} {j : ℤ} {R T η K c J : ℝ}
    {ψ : ℕ → ℝ}

variable {α : Type} [Fintype α] {d : Survey S Γ a b m}
    {s r : FrequencyTree S n} {e f : Equiv.Perm (Slots n m)}

variable {I E : Type} [Fintype I] [Fintype E] {B : ℝ}

namespace Sweep
variable {Z : Sweep S a b n m α I E} {l : I} {z : E} {i : ℕ}
    {r₁ r₂ : Item Γ a b n m S E}

variable {r r' : Item Γ a b n m S E}

def diff (Z : Sweep S a b n m α I E) (r r' : Item Γ a b n m S E) :=
  freq r * Z.size r' - freq r' * Z.size r

def jump (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (l : I) (r r' : Item Γ a b n m S E) (i : ℕ) :=
  (d.ψ i:ℂ) * (Z.mass l * (Z.amp d l i r * conj (Z.amp d l i r')))

def moves (d : Survey S Γ a b m) (Z : Sweep S a b n m α I E)
    (l : I) (r r' : Item Γ a b n m S E) (i : ℕ) :=
  if ((i*Z.mass l:ℕ):ℤ) ∣ Z.diff r r' ∧ Z.diff r r' ≠ 0 then Z.jump d l r r' i else 0

lemma moves_sum (Z : Sweep S a b n m α I E) (d : Survey S Γ a b m) (l : I) (i : ℕ) :
    (d.ψ i:ℂ) * (Z.mass l * crossMove Z.mass freq Z.size (Z.weighted d) l i) =
      ∑ r, ∑ r', (Z.wt d r:ℂ)*Z.wt d r' * Z.moves d l r r' i := by
  simp only [crossMove,unequal,mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
  rw [moves,diff]
  split
  · rw [jump,weighted,weighted,map_mul,Complex.conj_ofReal]
    ring
  · simp

lemma cross_eq (Z : Sweep S a b n m α I E) (d : Survey S Γ a b m) :
    Z.cross d =
      Z.fixed.integral fun l => ∑ r, ∑ r', (Z.wt d r:ℂ)*Z.wt d r' *
        ∑ i ∈ range d.L, Z.moves d l r r' i := by
  unfold cross signedWindow
  refine congrArg Z.fixed.integral (funext fun l => ?_)
  simp_rw [Z.moves_sum d]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  simp only [mul_sum]

lemma jump_ne (ht : Z.jump d l r r' i ≠ 0) :
    d.ψ i ≠ 0 ∧ Z.coeff d l i r ≠ 0 ∧ Z.coeff d l i r' ≠ 0 := by
  unfold jump amp at ht
  simp only [ne_eq,mul_eq_zero,map_eq_zero,Complex.ofReal_eq_zero,not_or] at ht
  exact ⟨ht.1,ht.2.2.1.2,ht.2.2.2.2⟩

end Sweep

end
end Inverse47

