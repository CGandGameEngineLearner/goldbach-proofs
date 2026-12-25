import Conjectures.BenGreen.InverseSieveExceptions.SievePart002

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- RotationNorm
/-!
The energy of a local Fourier pair is bounded by the product of the two local energies, with a factor of two for restriction to a square class.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

def pairEnvelope (A : Finset (ZMod p)) (a : ZMod p) :=
  2*∑ b : ZMod p, ‖spectrum A b‖^2 * ‖spectrum A (b-a)‖^2

lemma pair_norm_sum (f : ZMod p → ℂ) {a : ZMod p} (ha : a ≠ 0) :
    ∑ u, ‖locPair f a u‖^2 = ∑ b, ‖f b‖^2 * ‖f (b-a)‖^2 := by
  refine Fintype.sum_equiv (pairIndexChange ha) _ _ fun u => ?_
  rw [pairIndexChange_apply,add_sub_cancel_right,locPair,norm_mul,RCLike.norm_conj,mul_pow]

lemma rotate_pair_norm {A : Finset (ZMod p)} (hc : A.card < p)
    {a : ZMod p} (ha : a ≠ 0) (K : (ZMod p)ˣ) :
    ∑ z : (ZMod p)ˣ, ‖locPair (spectrum A) a ↑(K*z^2)‖^2 ≤ pairEnvelope A a := by
  refine (sum_square_coset_le_twice K (fun u => ‖locPair (spectrum A) a ↑u‖^2)
    (fun _ => sq_nonneg _)).trans_eq ?_
  rw [sum_units_eq_sum_of_zero (fun u => ‖locPair (spectrum A) a u‖^2)
    (by simp [locPair_zero (spectrum_zero hc)]),pair_norm_sum _ ha]
  rfl

lemma pairEnvelope_nn (A : Finset (ZMod p)) (a : ZMod p) :
    0 ≤ pairEnvelope A a :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by positivity)

lemma sum_shift_product (f : ZMod p → ℝ) :
    (∑ a, ∑ b, f b * f (b-a)) = (∑ a, f a)^2 := by
  rw [sq,sum_comm,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [←mul_sum]
  exact congrArg (f b * ·) ((Equiv.subLeft b).sum_comp f)

lemma envelope_sum (A : Finset (ZMod p)) :
    ∑ a, pairEnvelope A a = 2 * (∑ a, ‖spectrum A a‖^2)^2 := by
  unfold pairEnvelope
  rw [←mul_sum]
  exact congrArg (2 * ·) (sum_shift_product (fun a => ‖spectrum A a‖^2))

lemma envelope_bound {A : Finset (ZMod p)} (hp : 3 ≤ p) (hc : A.card = (p+1)/2) :
    ∑ a : (ZMod p)ˣ, pairEnvelope A a ≤ 8*(p:ℝ)^2 := by
  have hu : ∑ a : (ZMod p)ˣ, pairEnvelope A a ≤ ∑ a, pairEnvelope A a :=
    sum_le_sum_of_injOn (fun a : (ZMod p)ˣ => (a:ZMod p)) (fun _ _ _ _ h => Units.ext h)
      (subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => pairEnvelope_nn ..)
  rw [envelope_sum] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => sq_nonneg _) (spectrum_bound hp hc) 2) (by norm_num)).trans_eq ?_)
  ring

end
end Inverse47

-- OrbitLaw
/-!
A pair of assignments can be tested by a group of permutations of the bulk residue samples. One product changes while the products on the opposite side stay fixed.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

lemma unit_card_half (hp : 3 ≤ p) :
    (p:ℝ) ≤ 2*(Fintype.card (ZMod p)ˣ:ℝ) := by
  rw [ZMod.card_units]
  exact_mod_cast (show p ≤ 2*(p-1) by omega)

lemma perm_average {M : Type*} [AddCommMonoid M] (τ : (ZMod p)ˣ → Equiv.Perm ι)
    (f : ι → M) :
    ∑ i, ∑ z : (ZMod p)ˣ, f (τ z i) = Fintype.card (ZMod p)ˣ • (∑ i, f i) := by
  rw [sum_comm]
  simp only [Equiv.sum_comp, sum_const, card_univ]

lemma uniform_orbit {G : Type*} [Group G] [Fintype G] (a : ι → G)
    (σ : G → Equiv.Perm ι) (ha : ∀ i z, a (σ z i) = z*a i) (f : G → ℝ) :
    (Fintype.card G:ℝ) * (∑ i, f (a i)) = (Fintype.card ι:ℝ) * (∑ z, f z) := by
  calc
    _ = ∑ z, ∑ i, f (a (σ z i)) := by
      simp only [(fun z => Equiv.sum_comp (σ z) (fun i => f (a i))),sum_const,card_univ,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      have h (i : ι) : (∑ z, f (a (σ z i))) = ∑ z, f z := by
        simp_rw [ha]
        exact Equiv.sum_comp (Equiv.mulRight (a i)) f
      simp only [h,sum_const,card_univ,nsmul_eq_mul]

def oriented (b : Bool) (x : ℂ) := if b then conj x else x

lemma oriented_norm (b : Bool) (x : ℂ) : ‖oriented b x‖ = ‖x‖ := by
  cases b <;> simp [oriented]

lemma oriented_sum (b : Bool) (f : ι → ℂ) :
    ∑ i, oriented b (f i) = oriented b (∑ i, f i) := by
  cases b <;> simp [oriented]

structure PairOrbit (A : Finset (ZMod p)) (h : ι → ℂ) where
  diff : ι → (ZMod p)ˣ
  scale : (ZMod p)ˣ → Equiv.Perm ι
  uniform : ∀ i z, diff (scale z i) = z*diff i
  turn : (ZMod p)ˣ → Equiv.Perm ι
  ratio : ι → (ZMod p)ˣ
  flip : ι → Bool
  pair : ∀ i z, h (turn z i) = oriented (flip i)
    (locPair (spectrum A) (diff i) ↑(ratio i*z^2))

variable {A : Finset (ZMod p)} {h : ι → ℂ}

lemma orbit_energy (o : PairOrbit A h) (hp : 3 ≤ p) (hc : A.card = (p+1)/2) :
    ∑ i, ‖h i‖^2 ≤ 32*(Fintype.card ι:ℝ) := by
  let U := (Fintype.card (ZMod p)ˣ:ℝ)
  let T := (Fintype.card ι:ℝ)
  have hu : 0 < U := by unfold U;positivity
  have ht : 0 ≤ T := by unfold T;positivity
  have hf : U * (∑ i, ‖h i‖^2) ≤ ∑ i, pairEnvelope A (o.diff i) := by
    have e := perm_average o.turn (fun i => ‖h i‖^2)
    rw [nsmul_eq_mul] at e
    refine e.symm.trans_le (sum_le_sum fun i _ => ?_)
    simp only [o.pair,oriented_norm]
    exact rotate_pair_norm (by omega) (o.diff i).ne_zero _
  refine le_of_mul_le_mul_left (a:=U*U) ?_ (mul_pos hu hu)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hf hu.le).trans ?_
  have hi := uniform_orbit o.diff o.scale o.uniform (fun a => pairEnvelope A a)
  refine hi.trans_le ((mul_le_mul_of_nonneg_left (envelope_bound hp hc) ht).trans ?_)
  calc
    _ ≤ T * (8*(2*U)^2) := by gcongr;exact unit_card_half hp
    _ = _ := by unfold T U; ring

end
end Inverse47

-- OrbitGain
/-!
At an unmatched node a product-preserving rotation fixes the opposite pair. Its correlation therefore gains a factor proportional to the quadratic bias.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {A : Finset (ZMod p)} {h g : ι → ℂ} {c : ℝ}

lemma orbit_rotate_energy (o : PairOrbit A h) (hp : 3 ≤ p) (hc : A.card = (p+1)/2)
    (hq : Quiet A c) (hs : 8/(p:ℝ) ≤ c) :
    ∑ i, rotateBound A (o.diff i)^2 ≤ (Fintype.card ι:ℝ)*(12*c^2) := by
  refine le_of_mul_le_mul_left (a:=(Fintype.card (ZMod p)ˣ:ℝ)) ?_ (by positivity)
  refine (uniform_orbit o.diff o.scale o.uniform (fun a => rotateBound A a^2)).trans_le ?_
  calc
    _ ≤ (Fintype.card ι:ℝ)*((p:ℝ)*(6*c^2)) :=
      mul_le_mul_of_nonneg_left (rotate_unit_energy hp hc hq hs) (by positivity)
    _ ≤ (Fintype.card ι:ℝ)*(2*(Fintype.card (ZMod p)ˣ:ℝ)*(6*c^2)) := by
      gcongr;exact unit_card_half hp
    _ = _ := by ring

lemma orbit_reduce (o : PairOrbit A h) (hp : 3 ≤ p) (hc : A.card = (p+1)/2)
    (fix : ∀ i z, g (o.turn z i) = g i) :
    ‖∑ i, h i * conj (g i)‖ ≤ 2*∑ i, rotateBound A (o.diff i)*‖g i‖ := by
  have hu : 0 < (Fintype.card (ZMod p)ˣ:ℝ) := by positivity
  have de := perm_average o.turn (fun i => h i * conj (g i))
  rw [nsmul_eq_mul] at de
  apply le_of_mul_le_mul_left _ hu
  rw [←Complex.norm_natCast,←norm_mul,←de,Complex.norm_natCast,←mul_assoc,mul_comm _ (2:ℝ)]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [fix,o.pair,←sum_mul,norm_mul,RCLike.norm_conj]
  rw [oriented_sum (o.flip i) (fun z : (ZMod p)ˣ =>
    locPair (spectrum A) (o.diff i) ↑(o.ratio i*z^2)),oriented_norm,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ((rotate_bound hp hc (o.diff i).ne_zero _).trans ?_)
    (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (unit_card_half hp) (by unfold rotateBound;positivity)

lemma orbit_cauchy {f : ι → ℝ} (h₁ : ∑ i, f i^2 ≤ (Fintype.card ι:ℝ)*(12*c^2))
    (h₂ : ∑ i, ‖g i‖^2 ≤ 32*(Fintype.card ι:ℝ)) (hc : 0 ≤ c) :
    ∑ i, f i * ‖g i‖ ≤ 20*c*(Fintype.card ι:ℝ) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq univ f (fun i => ‖g i‖)).trans
    ((mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_)
  nlinarith only [mul_nonneg (sq_nonneg c) (sq_nonneg (Fintype.card ι:ℝ))]

theorem orbit_gain (o : PairOrbit A h) (o' : PairOrbit A g)
    (hp : 3 ≤ p) (hc : A.card = (p+1)/2) (hq : Quiet A c) (hs : 8/(p:ℝ) ≤ c)
    (fix : ∀ i z, g (o.turn z i) = g i) :
    ‖∑ i, h i * conj (g i)‖ ≤ 40*c*(Fintype.card ι:ℝ) := by
  refine (orbit_reduce o hp hc fix).trans ?_
  have hrot := orbit_rotate_energy o hp hc hq hs
  refine (mul_le_mul_of_nonneg_left (orbit_cauchy hrot (orbit_energy o' hp hc)
    (le_trans (by positivity) hs)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

end
end Inverse47

-- Cluster
/-!
One-set adaptation of the registered E432 QuadMid argument using the
OpenAI Ostmann quadratic centre and signed kernel estimates.
-/
namespace Inverse47
open OAI.Ostmann Filter
open scoped ComplexConjugate FourierTransform SchwartzMap Classical
noncomputable section

def Cluster (L c : ℝ) (S : Finset ℤ) : Prop :=
  ∃ (U : Finset ℤ) (f : ℤ → ℤ) (r : ℤ → ℕ) (m : ℕ) (h : ℤ),
    U ⊆ S ∧ (S.card : ℝ) * c / 2 ≤ U.card ∧
    0 < m ∧ (m : ℝ) ≤ Real.exp (1/10 * L) ∧ h.natAbs.Coprime m ∧
    (h.natAbs : ℝ) ≤ Real.exp (2*L) ∧
    ((U.image f).card : ℝ) ≤ Real.exp (3 * (1/1000) * L) ∧
    ∀ x ∈ U, 0 < r x ∧ Squarefree (f x).natAbs ∧
      f x * (r x : ℤ)^2 = (m : ℤ) * x - h ∧
      (((m : ℤ)*x-h).natAbs : ℝ) ≤ Real.exp (2*L)

lemma cluster_center (sieve : PublishedQuadraticLargeSieve)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, ∀ (L J : ℝ) (P : Finset ℕ) (k Z M m : ℕ)
        (h : ℤ) (ε : ℕ → ℝ) (t : ℕ → ℤ) (S : Finset ℤ),
        T ^ (3 / 2 : ℝ) ≤ L → L ≤ 2 * T ^ 2 →
        2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
        0 < J → Real.exp T ≤ Cpop * T * J →
        J * Real.exp (-T / (k - 1 : ℕ)) ≤ P.card →
        Real.exp (3 * T / 5) ≤ P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
        1 ≤ Z → 1 ≤ M → M ≤ Z ^ k → ((Z : ℝ) ^ k) ≤ Real.exp (2 * L) →
        ∀ hP : ∀ p ∈ P, p.Prime,
        (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
        (∀ p ∈ P, ε p = 1 ∨ ε p = -1) →
        (∀ p ∈ P, T ≤ Real.log (p : ℝ)) → (∀ p ∈ P, m < p) →
        (∀ (p : ℕ) (hp : p ∈ P), let _ : Fact p.Prime := ⟨hP p hp⟩
          (t p : ZMod p) = (h : ZMod p) / (m : ZMod p)) →
        0 < m → (m : ℝ) ≤ Real.exp (1/10 * L) → h.natAbs.Coprime m →
        |h| ≤ M → (∀ x ∈ S, |(m : ℤ) * x - h| ≤ M) →
        (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ x ∈ S, orientedQuadraticValue ε t x p) →
        Cluster L c S := by
  filter_upwards [eventual_affine_kernel_count sieve Cpop hCpop (1 / 1000) (c / 2)
    (by positivity) (by positivity), eventual_center_divisor_budget c hc] with T hb hd
  intro L J P k Z M m h ε t S hTL hLT hk hk' hJ hJ' hJP hPbig hZ hZ₀ hM₀ hM
    hZk hP hodd hpZ hε hlog hmp ht hm hm' hcop hh hS hε'
  have hcp : 0 < P.card := by exact_mod_cast (Real.exp_pos _).trans_le hPbig
  have hbudget : 4 * L ≤ c / 2 / 2 * P.card * T := by
    rw [show c / 2 / 2 = c / 4 by ring]
    exact hd L P.card hLT hPbig
  obtain ⟨S', hss, hs', hs⟩ :=
    commonCenter_biased_population P hP S ε t m h c hc.le hm hcp hε hmp ht hε'
  obtain ⟨f, r, hf, hf'⟩ := hb L J P k Z M m h (commonCenterOrientation ε m) S'
    hTL hk hk' hJ hJ' hJP hPbig hZ hZ₀ hM₀ hM hZk hP hodd hpZ
    (fun p hp => commonCenterOrientation_norm ε m p (hε p hp)) hlog hbudget
    (fun x hx => hS x (hss hx)) hs

  have hbd (x : ℤ) (hx : |x| ≤ M) : (x.natAbs : ℝ) ≤ Real.exp (2*L) := by
    have aux : x.natAbs ≤ M := by
      rw [← Int.natCast_natAbs] at hx
      exact_mod_cast hx
    exact (Nat.cast_le.mpr (aux.trans hM)).trans (by simpa using hZk)
  refine ⟨S',f,r,m,h,hss,hs',hm,hm',hcop,hbd h hh,hf,?_⟩
  intro x hx
  obtain ⟨_,hr,hsf,he,_⟩ := hf' x hx
  exact ⟨hr,hsf,he,hbd _ (hS x (hss hx))⟩

end
end Inverse47

-- ClusterSeed
/-!
Pigeonholing the signed squarefree kernels. A loss of X^0.003 leaves enough room for any fixed logarithmic loss.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open Filter

def castSet (S : Finset ℕ) := S.image (fun x : ℕ => (x:ℤ))

@[simp] lemma castSet_card (S : Finset ℕ) : (castSet S).card = S.card :=
  card_image_of_injective _ Int.ofNat_injective

lemma clusterSize (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop,
      Real.exp (3 * (1/1000) * Real.log X) * seedSize X ≤ threshold X * c / 2 := by
  have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventual_exp_wins 100 (2/c) (7/1000) (by norm_num))
  filter_upwards [h,eventually_gt_atTop (1:ℕ)] with X hb hX
  have hp : 0 < X := by omega
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  let L := Real.log X
  change 2/c * L ^ 100 ≤ Real.exp (7/1000 * L) at hb
  rw [threshold, log_sqrt_exp hp,seedSize,←Real.exp_add]
  change Real.exp (3*(1/1000)*L + 49/100*L) ≤ Real.exp (L/2)/L^100*c/2
  calc
    _ = Real.exp (3*(1/1000)*L + 49/100*L) * (2/c * L^100) / L^100 * c/2 := by
      have : 0 < L := hl
      field_simp
    _ ≤ Real.exp (3*(1/1000)*L + 49/100*L) * Real.exp (7/1000*L) / L^100 * c/2 := by
      have : 0 < L := hl
      gcongr
    _ = _ := by rw [←Real.exp_add]; congr 4;ring

lemma kernelFiber {U : Finset ℤ} {Y K : ℝ} (hY : 0 < Y)
    (hU : U.Nonempty) (f : ℤ → ℤ) (hK : ((U.image f).card : ℝ) ≤ K)
    (h : K*Y ≤ U.card) :
    ∃ D ∈ U.image f, Y ≤ ((U.filter (fun x => f x = D)).card : ℝ) := by
  have hp : (U.image f).card • Y ≤ ∑ _x ∈ U, (1:ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (mul_le_mul_of_nonneg_right hK hY.le).trans h
  obtain ⟨D,hd,hg⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (f := f) (fun x hx => mem_image_of_mem f hx) (hU.image f) hp
  exact ⟨D,hd,by simpa using hg⟩

lemma bindFit {m X : ℕ} {h D : ℤ} {S : Finset ℕ} {U : Finset ℤ}
    (hU : U ⊆ castSet S) (r : ℤ → ℕ) (f : ℤ → ℤ)
    (he : ∀ x ∈ U, f x * (r x : ℤ)^2 = (m:ℤ)*x-h)
    (hy : seedSize X ≤ ((U.filter fun x => f x = D).card : ℝ)) :
    seedSize X ≤ ((population S m (-h) D).card : ℝ) := by
  have hsub : (U.filter fun x => f x = D) ⊆ castSet (population S m (-h) D) := by
    intro x hx
    obtain ⟨hu,hf⟩ := mem_filter.mp hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp (hU hu)
    refine mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,?_⟩,rfl⟩
    refine ⟨D * (r n : ℤ),?_⟩
    rw [value,← sub_eq_add_neg,←he _ hu,hf]
    ring
  rw [←castSet_card (population S m (-h) D)]
  exact hy.trans (Nat.cast_le.mpr (card_le_card hsub))

lemma clusterSeed (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, threshold X ≤ (S.card : ℝ) →
      Cluster (Real.log X) c (castSet S) → ∃ m J D, Seed S X m J D := by
  filter_upwards [clusterSize c hc,eventually_gt_atTop (0:ℕ)] with X hb hX S hs h
  obtain ⟨U,f,r,m,H,hU,hn,hm,hml,hcop,hH,hf,he⟩ := h
  rw [castSet_card] at hn
  have hw := hb.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs hc.le) (by norm_num : (0:ℝ) ≤ 2)).trans hn)
  have hy : 0 < seedSize X := Real.exp_pos _
  have hne := card_pos.mp (show 0 < U.card by exact_mod_cast (mul_pos (Real.exp_pos _) hy).trans_le hw)
  obtain ⟨D,hD,hbig⟩ := kernelFiber hy hne f hf hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hD
  obtain ⟨hr,hsf,heq,hht⟩ := he x hx
  have hp : 0 < (X:ℝ) := by positivity
  have hpow : Real.exp (2 * Real.log X) = (X^2:ℕ) := by
    rw [two_mul,Real.exp_add, Real.exp_log hp,sq]; norm_cast
  rw [hpow] at hH hht
  refine ⟨m,-H,f x,hm,?_,?_,?_,hsf,?_,bindFit hU r f (fun y hy => (he y hy).2.2.1) hbig⟩
  · have hg := pow_le_pow_left₀ (Nat.cast_nonneg _) hml 10
    rw [←Real.exp_nat_mul,show ((10:ℕ):ℝ)*(1/10*Real.log X) = Real.log X by push_cast;ring,
      Real.exp_log hp] at hg
    exact_mod_cast hg
  · simpa using hcop.symm
  · rw [Int.natAbs_neg]
    exact_mod_cast hH
  · rw [←heq,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hht
    exact (Nat.le_mul_of_pos_right _ (pow_pos hr 2)).trans (by exact_mod_cast hht)

end
end Inverse47

-- WideAmplification
/-!
Adapted from the registered Ostmann proofs in HarmonicInitialStatistic, OriginalAmplifiedMoment, SelectedFinalPairDecay.
Original OpenAI sources at https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann
We permit a loss of T^200 and moments down to half the square root of T.
-/
namespace Inverse47
open OAI.Ostmann Filter Asymptotics
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform
noncomputable section

theorem wide_eventual_amplification_log_loss (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ k K : ℝ,
      0 ≤ k → k ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ K →
      C * (1 + k) + 200 * Real.log T ≤ ε * K := by
  let D := 3 * C + 200
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hl := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 3 / 5 by norm_num)).bound zero_lt_one
  have hp := (tendsto_rpow_atTop
    (show (0 : ℝ) < 9999999 / 10000000 - 3 / 5 by norm_num)).eventually_ge_atTop
    (1000 * D / ε)
  filter_upwards [hl, hp, eventually_ge_atTop (1 : ℝ)] with T hlog hpow hT k K hk hkU hK
  have hTpos : 0 < T := by linarith
  have hlog' : Real.log T ≤ T ^ (3 / 5 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hT),
      abs_of_nonneg (Real.rpow_nonneg hTpos.le _), one_mul] using hlog
  have h1 : (1 : ℝ) ≤ T ^ (3 / 5 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have hb : C * (1 + k) + 200 * Real.log T ≤ D * T ^ (3 / 5 : ℝ) := by
    have hc := mul_le_mul_of_nonneg_left h1 hC
    have hkc := mul_le_mul_of_nonneg_left hkU hC
    dsimp [D]
    nlinarith only [hc, hkc, hlog']
  have hp' := (div_le_iff₀ hε).mp hpow
  have hh := mul_le_mul_of_nonneg_right hp' (Real.rpow_nonneg hTpos.le (3 / 5 : ℝ))
  have he : (T ^ (9999999 / 10000000 - 3 / 5 : ℝ) * ε) * T ^ (3 / 5 : ℝ) =
      ε * T ^ (9999999 / 10000000 : ℝ) := by
    rw [mul_right_comm, ← Real.rpow_add hTpos]
    norm_num
    ring
  rw [he] at hh
  have hK' := mul_le_mul_of_nonneg_left hK hε.le
  have hb' : D * T ^ (3 / 5 : ℝ) ≤ ε * K := by nlinarith only [hh, hK']
  exact hb.trans hb'

theorem wide_eventual_physical_amplification_factor (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, ∀ (k : ℕ) (K : ℝ),
      (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ K →
      Real.exp ((2 / 125 : ℝ) * K) ≤ a * Real.exp (K / 50) * c ^ k / T ^ 200 := by
  let C := |Real.log a| + |Real.log c|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [wide_eventual_amplification_log_loss C (1 / 250) hC (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with T hbudget hT k K hk hK
  have hTpos : 0 < T := by linarith
  have hb := hbudget k K (Nat.cast_nonneg _) hk hK
  have hl : -(K / 250) ≤ Real.log a + (k : ℝ) * Real.log c - 200 * Real.log T := by
    have ha' := neg_abs_le (Real.log a)
    have hc' := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log c)) (Nat.cast_nonneg k)
    have hka := mul_nonneg (abs_nonneg (Real.log a)) (Nat.cast_nonneg (α := ℝ) k)
    dsimp [C] at hb
    nlinarith only [hb, ha', hc', hka, abs_nonneg (Real.log c)]
  have he := Real.exp_le_exp.mpr hl
  have hid : Real.exp (Real.log a + (k : ℝ) * Real.log c - 200 * Real.log T) =
      a * c ^ k / T ^ 200 := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_log ha, Real.exp_nat_mul,
      Real.exp_log hc]
    have hden : Real.exp (200 * Real.log T) = T ^ 200 := by
      simpa only [Nat.cast_ofNat, Real.exp_log hTpos] using Real.exp_nat_mul (Real.log T) 200
    rw [hden]
  rw [hid] at he
  have hm := mul_le_mul_of_nonneg_left he (Real.exp_nonneg (K / 50))
  have hleft : Real.exp (K / 50) * Real.exp (-(K / 250)) =
      Real.exp ((2 / 125 : ℝ) * K) := by rw [← Real.exp_add]; congr 1; ring
  rw [hleft] at hm
  convert hm using 1
  ring

theorem wide_eventual_physical_amplification_lower (cψ a c : ℝ)
    (hcψ : 0 < cψ) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q P : Finset ℕ) (_hQ : ∀ p ∈ Q, p.Prime),
      0 < P.card → ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ),
      0 < X → (∀ x, 0 ≤ (ψ x).re) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re) →
      ∀ (S : Finset ℤ), (∀ n ∈ S, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ X) →
      a * Real.sqrt X / T ^ 200 ≤ (S.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε : ℕ → ℝ) (t : ℕ → ℤ), (∀ p ∈ P, ε p = 1 ∨ ε p = -1) →
      (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      ∀ k : ℕ, Even k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      Real.sqrt X * Real.exp ((2 / 125 : ℝ) * Q.card) ≤
        ∑' n : ℤ, physicalWeight Q D ψ X n *
          ternaryMean (fun p : P => orientedQuadraticValue ε t n p) ^ k := by
  filter_upwards [wide_eventual_physical_amplification_factor (cψ * a) c (mul_pos hcψ ha) hc,
    eventually_ge_atTop (1 : ℝ)] with T hf hT
  intro Q P hQ hP D ψ X hX hψ0 hψ1 S hS hcard hD hSD ε t hε hbias k heven hk hK
  have hm := physical_moment_from_tail_bias Q P hQ hP D ψ X cψ c hX hcψ.le hc.le
    hψ0 hψ1 S hS hD hSD ε t hε hbias k heven
  have hnum := mul_le_mul_of_nonneg_left (hf k Q.card hk hK) (Real.sqrt_nonneg X)
  calc
    _ ≤ Real.sqrt X * ((cψ * a) * Real.exp ((Q.card : ℝ) / 50) * c ^ k / T ^ 200) := hnum
    _ = (cψ * Real.exp ((Q.card : ℝ) / 50)) * (a * Real.sqrt X / T ^ 200) * c ^ k := by ring
    _ ≤ (cψ * Real.exp ((Q.card : ℝ) / 50)) * S.card * c ^ k := by gcongr
    _ ≤ _ := hm

theorem wide_eventual_original_distinct_moment (cψ a c C : ℝ)
    (hcψ : 0 < cψ) (ha : 0 < a) (hc : 0 < c) (hC : 1 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q P : Finset ℕ) (_hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ),
      0 < X → (∀ x, 0 ≤ (ψ x).re) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re) →
      H < X / Q.toList.prod → (∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) →
      (𝓕 ψ 0).re ≤ C →
      ∀ (S : Finset ℤ), (∀ n ∈ S, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ X) →
      a * Real.sqrt X / T ^ 200 ≤ (S.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε : ℕ → ℝ) (t : ℕ → ℤ), (∀ p ∈ P, ε p = 1 ∨ ε p = -1) →
      (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      ∀ k : ℕ, 0 < k → Even k → k ≤ P.card →
      (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      Real.exp T ≤ C * T * P.card → X ≤ Real.exp ((k : ℝ) * T) →
      Real.sqrt X * Real.exp ((2 / 125 : ℝ) * Q.card) / 2 ≤
        ∑' n : ℤ, physicalWeight Q D ψ X n *
          ternaryDistinctMean (fun p : P => orientedQuadraticValue ε t n p) k := by
  filter_upwards [wide_eventual_physical_amplification_lower cψ a c hcψ ha hc,
    eventual_amplified_repeat_removal C hC] with T hamp hrep
  intro Q P hQ D ψ X H hX hψ0 hψ1 hH hsupp hCψ S hS hcard hD hSD
    ε t hε hbias k hk heven hkP hkU hK hpop hXk
  have hP : 0 < P.card := lt_of_lt_of_le hk hkP
  have hm := hamp Q P hQ hP D ψ X hX hψ0 hψ1 S hS hcard hD hSD ε t hε hbias k heven hkU hK
  have hweight : (∑' n, physicalWeight Q D ψ X n) ≤ C * X := by
    rw [amplification_total_weight Q hQ D ψ X H hX hH hsupp]
    nlinarith only [mul_le_mul_of_nonneg_left hCψ hX.le]
  have hd := hrep (physicalWeight Q D ψ X)
    (fun n (p : P) => orientedQuadraticValue ε t n p) k Q.card X
    (physicalWeight_nonneg Q hQ D ψ hψ0 X)
    (fun n p => orientedQuadraticValue_ternary ε t n p (hε p p.property))
    (physicalWeight_summable Q hQ D ψ X hX) hk heven (by simpa using hkP)
    hkU hK hX (by simpa using hpop) hXk hweight hm
  exact (div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 2)).trans hd

theorem wide_eventual_original_positive_mean (cψ a c C : ℝ)
    (hcψ : 0 < cψ) (ha : 0 < a) (hc : 0 < c) (hC : 1 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q P : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (_hP : ∀ p ∈ P, p.Prime) (_hodd : ∀ p ∈ P, Odd p)
      (D : ∀ p : ℕ, Finset (ZMod p)) (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ),
      0 < X → 0 ≤ H → (∀ x, conj (ψ x) = ψ x) → (∀ x, 0 ≤ (ψ x).re) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re) →
      H < X / Q.toList.prod → (∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) →
      (𝓕 ψ 0).re ≤ C → ∀ (S : Finset ℤ),
      (∀ n ∈ S, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ X) →
      a * Real.sqrt X / T ^ 200 ≤ (S.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε : ℕ → ℝ) (t : ℕ → ℤ), (∀ p ∈ P, ε p = 1 ∨ ε p = -1) →
      (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      ∀ k N : ℕ, 0 < k → Even k → k ≤ P.card →
      (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      3000 ≤ (Q.card : ℝ) → Real.exp T ≤ C * T * P.card → X ≤ Real.exp ((k : ℝ) * T) →
      (∀ M ∈ primeSubsetProducts P k, Q.toList.prod.Coprime M) →
      (∀ M ∈ primeSubsetProducts P k, H * ((M : ℝ) / X) * Q.toList.prod ≤ N) →
      ∃ τ : ℕ → ℤ, ∃ h₀ : ℕ → ℕ,
        (∀ M ∈ primeSubsetProducts P k,
          0 ≤ τ M ∧ τ M < M ∧ h₀ M < Q.toList.prod ∧
          (Q.toList.prod : ℤ) ∣ τ M + (M : ℤ) * h₀ M ∧
          ∀ p ∈ M.primeFactors, (τ M : ZMod p) = (t p : ZMod p)) ∧
        Real.exp ((3 / 200 : ℝ) * Q.card) ≤
          (P.card.choose k : ℝ)⁻¹ * ∑ m ∈ primeSubsetProducts P k,
            originalPrimeProductStatistic Q hQ D N τ h₀ ψ X m := by
  filter_upwards [wide_eventual_original_distinct_moment cψ a c C hcψ ha hc hC] with T hm
  intro Q P hQ hP hodd D ψ X H hX hH0 hreal hψ0 hψ1 hH hsupp hCψ S hS hcard hD hSD
    ε t hε hbias k N hk heven hkP hkU hK hK3000 hpop hXk hcop hcut
  apply exists_positive_first_mean Q P hQ hP hodd D ψ hreal hψ0 X H hX hH0 ε hε t
    k N hk hkP hK3000 hcop hcut
  · intro x hx
    exact hsupp x (by rwa [abs_of_nonneg (hH0.trans hx.le)])
  · exact hm Q P hQ D ψ X H hX hψ0 hψ1 hH hsupp hCψ S hS hcard hD hSD
      ε t hε hbias k hk heven hkP hkU hK hpop hXk

end
end Inverse47

-- WideBudget
/-!
Adapted from the registered Ostmann proofs in PrimeProductParameterBudget, CharacterFullPrimeCells, OuterKernelFamily, SmallKernelMoment.
Original OpenAI sources at https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann
We permit a loss of T^200 and moments down to half the square root of T.
-/
namespace Inverse47
open OAI.Ostmann Filter Asymptotics
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform
noncomputable section

theorem wide_eventual_prime_product_error_budget (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ k l : ℝ,
      T ^ (1 / 2 : ℝ) / 2 ≤ k →
      1 ≤ l → l ≤ T ^ (1 / 1000000 : ℝ) →
      C * T + C * l + 2 * C * l * T + k * (C + 3 * Real.log T - T) ≤
        -20 * l * T := by
  let μ : ℝ := 1 / 1000000
  let D := 4 * C + 20
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 / 12 by norm_num)
  have hpower := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 - μ by norm_num [μ])).eventually_ge_atTop
    (4 * D)
  filter_upwards [hlog, hpower, eventually_ge_atTop (4 * C),
    eventually_ge_atTop (1 : ℝ)] with T hl hp hCT hT k l hk hl1 hlU
  have hT0 : 0 < T := by linarith
  have hk0 : 0 ≤ k := le_trans (by positivity) hk
  have hl0 : 0 ≤ l := by linarith
  have hlog' : Real.log T ≤ T / 12 := by
    simpa only [Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hT), abs_of_nonneg hT0.le, one_div_mul_eq_div] using hl
  have hnegative : C + 3 * Real.log T - T ≤ -T / 2 := by linarith
  have hkl : D * l ≤ k / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hT0.le μ)
    have hpowers : T ^ (1 / 2 - μ) * T ^ μ = T ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hT0]
      congr 1
      ring
    rw [hpowers] at hmul
    have hDl := mul_le_mul_of_nonneg_left hlU hD
    nlinarith only [hmul, hDl, hk]
  have hCT' : C * T ≤ C * l * T :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hl1) hT0.le
  have hCl : C * l ≤ C * l * T := by
    exact le_mul_of_one_le_right (mul_nonneg hC hl0) hT
  have hkn := mul_le_mul_of_nonneg_left hnegative hk0
  have hklT := mul_le_mul_of_nonneg_right hkl hT0.le
  dsimp [D] at hklT
  nlinarith only [hCT', hCl, hkn, hklT]

theorem wide_eventual_prime_moment_factors (C ε : ℝ) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ J Z k l I U : ℕ, ∀ A : ℝ,
      0 < J → 1 ≤ Z → Real.exp T ≤ C * T * J →
      (Z : ℝ) ≤ Real.exp (T + 1) →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (I : ℝ) ≤ Real.exp (C * T) → (U : ℝ) ≤ Real.exp (C * T) →
      0 ≤ A → A ≤ Real.exp (C * T) →
      ((2 * (k.factorial : ℝ) / (J : ℝ) ^ k) *
        ((I : ℝ) * (2 : ℝ) ^ (2 * l)) * ((Z ^ k + 1 : ℕ) : ℝ) ≤
        (Real.exp (ε * T ^ (9999999 / 10000000 : ℝ))) ^ (2 * l)) ∧
      ((2 * (k.factorial : ℝ) / (J : ℝ) ^ k) *
        ((I : ℝ) * (2 : ℝ) ^ (2 * l)) *
        ((8 * (U : ℝ) ^ (2 * l)) * A ^ (2 * l)) ≤
        (Real.exp (-10 * T)) ^ (2 * l)) := by
  let D := 4 * C + 10
  have hC0 : 0 ≤ C := by linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  filter_upwards [eventual_prime_product_parameter_budget D (2 * ε) hD (by positivity),
    wide_eventual_prime_product_error_budget D hD, eventually_ge_atTop (1 : ℝ)] with T hs he hT
  intro J Z k l I U A hJ hZ1 hpop hZ hkL hkU hl1 hlL hlU hI hU hA hmass
  have hT0 : 0 ≤ T := by linarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hratio := prime_moment_sampling_ratio C T J k hC0 hT hpop hkU
  have hratio' : (k : ℝ) ≤ Real.exp ((2 * C + 1 + 3 * Real.log T) - (T + 1)) * J := by
    have heq : (2 * C + 1 + 3 * Real.log T) - (T + 1) = 2 * C + 3 * Real.log T - T := by ring
    simpa only [heq] using hratio
  constructor
  · apply (prime_moment_square_factor_bound J Z k l I (2 * C + 1 + 3 * Real.log T)
      (T + 1) (C * T) hJ hratio' hZ hZ1 hI).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hb := hs k l hk0 hkU hlL hlU
    have hconst : 2 + C * T ≤ D * T := by dsimp [D]; nlinarith
    have hlconst : 2 * (l : ℝ) ≤ D * l := by dsimp [D]; nlinarith
    have hkconst : (k : ℝ) * (2 * C + 1 + 3 * Real.log T) ≤
        k * (D + 3 * Real.log T) := by dsimp [D]; nlinarith
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    nlinarith only [hb, hconst, hlconst, hkconst]
  · apply (prime_moment_nonsquare_factor_bound J k l I U (2 * C + 3 * Real.log T)
      T (C * T) A (C * T) hJ hratio hI hU hA hmass).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hb := he k l hkL hl1' hlU
    have hconst : 4 + C * T ≤ D * T := by dsimp [D]; nlinarith
    have hlconst : 2 * (l : ℝ) ≤ D * l := by dsimp [D]; nlinarith
    have hlT : 4 * (l : ℝ) * (C * T) ≤ 2 * D * l * T := by
      have hh : 4 * C ≤ 2 * D := by dsimp [D]; linarith
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hl0) hT0
      nlinarith only [hmul]
    have hkconst : (k : ℝ) * (2 * C + 3 * Real.log T - T) ≤
        k * (D + 3 * Real.log T - T) := by dsimp [D]; nlinarith
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    nlinarith only [hb, hconst, hlconst, hlT, hkconst]

theorem wide_eventual_uniform_prime_product_moment (hB : PublishedBonamiBound)
    (C ε : ℝ) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ {I : Type*} [Fintype I]
      (P S R : Finset ℕ) (U Z k l : ℕ),
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s.primeFactors ⊆ R) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
      (∀ s ∈ S, s ≤ U) → (∀ p ∈ P, p ≤ Z) →
      1 ≤ Z → Real.exp T ≤ C * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (Fintype.card I : ℝ) ≤ Real.exp (C * T) → (U : ℝ) ≤ Real.exp (C * T) →
      ∀ (b : I → S → ℂ) (pick : ℕ → I) (E A : ℝ),
      0 ≤ E → 0 ≤ A → A ≤ Real.exp (C * T) →
      (∀ i, (∑ s : S, ((2 * l : ℕ) : ℝ) ^ s.val.primeFactors.card * ‖b i s‖ ^ 2) ≤ E) →
      (∀ i, (∑ s : S, ‖b i s‖) ≤ A) →
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖∑ s : S, b (pick m) s * (realJacobi s.val m : ℂ)‖ ^ (2 * l)) ≤
        (Real.exp (ε * T ^ (9999999 / 10000000 : ℝ)) * Real.sqrt E +
          Real.exp (-10 * T)) ^ (2 * l) := by
  filter_upwards [wide_eventual_prime_moment_factors C ε hC hε] with T hfactor
  intro I _ P S R U Z k l hS hR hP hodd hU hZ hZ1 hpop hZU hk hsize hkL hkU
    hl hlL hlU hI hUU b pick E A hE hA hAA henergy hmass
  have hJ : 0 < P.card := by nlinarith
  obtain ⟨hsquare, hnonsquare⟩ := hfactor P.card Z k l (Fintype.card I) U A
    hJ hZ1 hpop hZU hkL hkU hl hlL hlU hI hUU hA hAA
  have henergy' (i : I) :
      (∑ s : S, ((2 * l - 1 : ℕ) : ℝ) ^ s.val.primeFactors.card * ‖b i s‖ ^ 2) ≤ E := by
    apply le_trans (Finset.sum_le_sum (fun s _ => ?_)) (henergy i)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le (2 * l) 1)) _)
      (sq_nonneg _)
  exact prime_product_family_norm_transfer hB P S R hS hR hP hodd U Z k l hU hZ
    (by omega) hk hsize b pick E A _ _ hE (Real.exp_nonneg _) (Real.exp_nonneg _)
    henergy' hmass hsquare hnonsquare

theorem wide_eventual_fixed_coefficient_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H η : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H) (hη : 0 < η)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (J : Finset QuadraticFamilyIndex)
      (P S R : Finset ℕ) (U Z k l : ℕ) (α : ℝ),
      J ⊆ quadraticFamilyParameters T Q.toList.prod →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s.primeFactors ⊆ R) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
      (∀ s ∈ S, s ≤ U) → (∀ p ∈ P, p ≤ Z) → (S.card : ℝ) ≤ Real.exp (14 * T) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (U : ℝ) ≤ Real.exp (500 * T) →
      (∀ i ∈ J, Real.sqrt (∑ s ∈ S, (((2 * l : ℕ) : ℝ) ^ s.primeFactors.card / (s : ℝ)) *
        ‖fixedQuadraticCoefficient T Q hQ D Φ i s‖ ^ 2) ≤ Real.exp (α * Q.card)) →
      ∀ pick : ℕ → J,
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖∑ s : S, rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ (pick m)) s *
            (realJacobi s.val m : ℂ)‖ ^ (2 * l)) ≤
        (Real.exp ((α + η) * Q.card) + Real.exp (-10 * T)) ^ (2 * l) := by
  filter_upwards [wide_eventual_uniform_prime_product_moment hB Cpop (η / 1000)
      (by linarith) (by positivity),
    eventual_quadraticFamilyParameters_card,
    eventual_fixed_quadratic_family_mass H Φ hH hΦ,
    eventually_ge_atTop (0 : ℝ)] with T hm hcard hmass hT
  intro Q hQ D J P S R U Z k l α hJ hK hQT hlarge hL hS hSR hP hodd hSU hPZ hScard
    hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU hnorm pick
  have hJcard : (Fintype.card J : ℝ) ≤ Real.exp (Cpop * T) := by
    have hc : (J.card : ℝ) ≤ ((quadraticFamilyParameters T Q.toList.prod).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hJ)
    rw [Fintype.card_coe]
    exact (hc.trans (hcard Q.toList.prod hL)).trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hCpop) hT]))
  have hSpos : ∀ s ∈ S, 0 < s := fun s hs => Nat.pos_of_ne_zero (hS s hs).ne_zero
  have hmass' (i : J) : (∑ s : S,
      ‖rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ i) s‖) ≤ Real.exp (16 * T) :=
    hmass Q hQ D S hQT hlarge hL hSpos hScard i (hJ i.property)
  have he (i : J) :
      (∑ s : S, ((2 * l : ℕ) : ℝ) ^ s.val.primeFactors.card *
        ‖rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ i) s‖ ^ 2) ≤
        Real.exp (2 * (α * Q.card)) := by
    rw [rootNormalizedCoefficient_energy]
    have hh := (Real.sqrt_le_iff.mp (hnorm i i.property)).2
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using hh
  have hh := hm P S R U Z k l hS hSR hP hodd hSU hPZ hZ hpop hZU hk hsize hkL hkU hl
    hlL hlU hJcard (hU.trans (Real.exp_le_exp.mpr (by nlinarith))) (fun i s => rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ i) s)
    pick (Real.exp (2 * (α * Q.card))) (Real.exp (16 * T)) (Real.exp_nonneg _) (Real.exp_nonneg _)
    (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hCpop) hT])) he hmass'
  apply hh.trans
  apply pow_le_pow_left₀ (by positivity)
  apply add_le_add_left
  rw [← Real.exp_half, show 2 * (α * Q.card) / 2 = α * Q.card by ring, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hkη := mul_le_mul_of_nonneg_left hK hη.le
  nlinarith

theorem wide_eventual_large_kernel_prime_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P S R : Finset ℕ) (U Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s.primeFactors ⊆ R) →
      (∀ s ∈ S, 4 * Q.toList.prod ^ 2 ≤ s ∧ Q.toList.prod.Coprime s) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
      (∀ s ∈ S, s ≤ U) → (∀ p ∈ P, p ≤ Z) → (S.card : ℝ) ≤ Real.exp (14 * T) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (U : ℝ) ≤ Real.exp (14 * T) →
      ∀ pick : ℕ → principalQuadraticParameters T Q.toList.prod,
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖∑ s : S, rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ (pick m)) s *
            (realJacobi s.val m : ℂ)‖ ^ (2 * l)) ≤
        (Real.exp ((9 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T)) ^ (2 * l) := by
  filter_upwards [wide_eventual_fixed_coefficient_moment hB Cpop hCpop H (1 / 1000) Φ hH (by norm_num) hΦ,
    eventual_large_kernel_family_norm 14 H (1 / 1000) Φ (by norm_num) hH (by norm_num) hΦ,
    eventually_ge_atTop (0 : ℝ)] with T hm hn hT
  intro Q hQ D P S R U Z k l hK hQT hlarge hL hS hSR hrange hP hodd hSU hPZ hScard
    hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU pick
  have hU500 : (U : ℝ) ≤ Real.exp (500 * T) :=
    hU.trans (Real.exp_le_exp.mpr (by linarith))
  have huU : ((2 * l : ℕ) : ℝ) ≤ 2 * T ^ (1 / 1000000 : ℝ) := by push_cast; linarith
  have he (i : QuadraticFamilyIndex) (hi : i ∈ principalQuadraticParameters T Q.toList.prod) :
      Real.sqrt (∑ s ∈ S, (((2 * l : ℕ) : ℝ) ^ s.primeFactors.card / (s : ℝ)) *
        ‖fixedQuadraticCoefficient T Q hQ D Φ i s‖ ^ 2) ≤ Real.exp ((8 / 1000 : ℝ) * Q.card) := by
    have hh := hn Q hQ U S ((2 * l : ℕ) : ℝ) hK hlarge hU hS
      (fun s hs => ⟨(hrange s hs).1, hSU s hs⟩) (fun s hs => (hrange s hs).2)
      (by exact_mod_cast (show 2 ≤ 2 * l by omega)) huU D i hi
    norm_num only at hh ⊢
    exact hh
  have hh := hm Q hQ D (principalQuadraticParameters T Q.toList.prod) P S R U Z k l (8 / 1000)
    (principalQuadraticParameters_subset _ _) hK hQT hlarge hL hS hSR hP hodd hSU hPZ
    hScard hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU500 he pick
  norm_num only at hh ⊢
  exact hh

theorem wide_eventual_off_witness_prime_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P S R : Finset ℕ) (U Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s.primeFactors ⊆ R) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
      (∀ s ∈ S, s ≤ U) → (∀ p ∈ P, p ≤ Z) → (S.card : ℝ) ≤ Real.exp (14 * T) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (U : ℝ) ≤ Real.exp (14 * T) →
      ∀ pick : ℕ → offWitnessParameters T Q hQ D Φ S,
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖∑ s : S, rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ (pick m)) s *
            (realJacobi s.val m : ℂ)‖ ^ (2 * l)) ≤
        (Real.exp ((-797 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T)) ^ (2 * l) := by
  filter_upwards [wide_eventual_fixed_coefficient_moment hB Cpop hCpop H (1 / 1000) Φ hH (by norm_num) hΦ,
    eventual_off_witness_family_norm 14 (1 / 1000) (by norm_num) (by norm_num),
    eventually_ge_atTop (0 : ℝ)] with T hm hn hT
  intro Q hQ D P S R U Z k l hK hQT hlarge hL hS hSR hP hodd hSU hPZ hScard
    hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU pick
  have hsub : offWitnessParameters T Q hQ D Φ S ⊆ quadraticFamilyParameters T Q.toList.prod :=
    fun i hi => smallKernelParameters_subset T Q.toList.prod ((Finset.mem_filter.mp hi).1)
  have hU500 : (U : ℝ) ≤ Real.exp (500 * T) :=
    hU.trans (Real.exp_le_exp.mpr (by linarith))
  have huU : ((2 * l : ℕ) : ℝ) ≤ 2 * T ^ (1 / 1000000 : ℝ) := by
    push_cast
    linarith
  have he (i : QuadraticFamilyIndex) (hi : i ∈ offWitnessParameters T Q hQ D Φ S) :
      Real.sqrt (∑ s ∈ S, (((2 * l : ℕ) : ℝ) ^ s.primeFactors.card / (s : ℝ)) *
        ‖fixedQuadraticCoefficient T Q hQ D Φ i s‖ ^ 2) ≤ Real.exp ((-399 / 500 : ℝ) * Q.card) := by
    have hh := hn Q hQ U S ((2 * l : ℕ) : ℝ) hK hlarge hU
      (fun s hs => ⟨hS s hs, hSU s hs⟩) (Nat.cast_nonneg _) huU D Φ i hi
    norm_num only [show (-799 / 1000 + 1 / 1000 : ℝ) = -399 / 500 by norm_num] at hh
    simpa only [neg_div] using hh
  have hh := hm Q hQ D (offWitnessParameters T Q hQ D Φ S) P S R U Z k l (-399 / 500)
    hsub hK hQT hlarge hL hS hSR hP hodd hSU hPZ hScard hZ hpop hZU hk hsize hkL hkU
    hl hlL hlU hU500 he pick
  norm_num only [show (-399 / 500 + 1 / 1000 : ℝ) = -797 / 1000 by norm_num] at hh
  simpa only [neg_div] using hh

theorem wide_eventual_outer_kernel_prime_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P S R : Finset ℕ) (U Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s.primeFactors ⊆ R) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
      (∀ s ∈ S, s ≤ U) → (∀ p ∈ P, p ≤ Z) → (S.card : ℝ) ≤ Real.exp (14 * T) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (U : ℝ) ≤ Real.exp (14 * T) →
      ∀ pick : ℕ → outerQuadraticParameters T Q.toList.prod,
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖∑ s : S, rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ (pick m)) s *
            (realJacobi s.val m : ℂ)‖ ^ (2 * l)) ≤
        (Real.exp ((-799 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T)) ^ (2 * l) := by
  filter_upwards [wide_eventual_fixed_coefficient_moment hB Cpop hCpop H (1 / 1000) Φ hH (by norm_num) hΦ,
    eventual_outer_kernel_family_norm 14 H Φ hH hΦ,
    eventually_ge_atTop (1 : ℝ)] with T hm hn hT
  intro Q hQ D P S R U Z k l hK hKU hlarge hL hS hSR hP hodd hSU hPZ hScard
    hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU pick
  have hQT : (Q.card : ℝ) ≤ T := hKU.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT
      (show (9999999 / 10000000 : ℝ) ≤ 1 by norm_num))
  have hU500 : (U : ℝ) ≤ Real.exp (500 * T) :=
    hU.trans (Real.exp_le_exp.mpr (by linarith))
  have huU : ((2 * l : ℕ) : ℝ) ≤ 2 * T ^ (1 / 1000000 : ℝ) := by push_cast; linarith
  have he (i : QuadraticFamilyIndex) (hi : i ∈ outerQuadraticParameters T Q.toList.prod) :
      Real.sqrt (∑ s ∈ S, (((2 * l : ℕ) : ℝ) ^ s.primeFactors.card / (s : ℝ)) *
        ‖fixedQuadraticCoefficient T Q hQ D Φ i s‖ ^ 2) ≤ Real.exp ((-4 / 5 : ℝ) * Q.card) := by
    apply (hn Q hQ U S ((2 * l : ℕ) : ℝ) hKU hlarge hU hL
      (fun s hs => ⟨hS s hs, hSU s hs⟩) (Nat.cast_nonneg _) huU D i hi).trans
    apply Real.exp_le_exp.mpr
    linarith
  have hh := hm Q hQ D (outerQuadraticParameters T Q.toList.prod) P S R U Z k l (-4 / 5)
    (outerQuadraticParameters_subset _ _) hK hQT hlarge hL hS hSR hP hodd hSU hPZ
    hScard hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU500 he pick
  norm_num only at hh ⊢
  simpa only [neg_div] using hh

theorem wide_eventual_off_witness_prime_mean (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P S R : Finset ℕ) (U Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s.primeFactors ⊆ R) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
      (∀ s ∈ S, s ≤ U) → (∀ p ∈ P, p ≤ Z) → (S.card : ℝ) ≤ Real.exp (14 * T) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (U : ℝ) ≤ Real.exp (14 * T) →
      ∀ pick : ℕ → offWitnessParameters T Q hQ D Φ S,
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖∑ s : S, rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ (pick m)) s *
            (realJacobi s.val m : ℂ)‖) ≤
        Real.exp ((-797 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T) := by
  filter_upwards [wide_eventual_off_witness_prime_moment hB Cpop hCpop H Φ hH hΦ] with T hm
  intro Q hQ D P S R U Z k l hK hQT hlarge hL hS hSR hP hodd hSU hPZ hScard
    hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU pick
  have hh := hm Q hQ D P S R U Z k l hK hQT hlarge hL hS hSR hP hodd hSU hPZ hScard
    hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU pick
  exact quadraticArrayStatistic_mean_of_moment P S k l
    (fun i : offWitnessParameters T Q hQ D Φ S => fixedQuadraticCoefficient T Q hQ D Φ i)
    pick _ hP hl (by positivity) hh

theorem wide_eventual_small_kernel_prime_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P S R : Finset ℕ) (U Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s.primeFactors ⊆ R) →
      (∀ s ∈ S, s ≤ Q.toList.prod ^ 4) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
      (∀ s ∈ S, s ≤ U) → (∀ p ∈ P, p ≤ Z) → (S.card : ℝ) ≤ Real.exp (14 * T) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (U : ℝ) ≤ Real.exp (14 * T) →
      ∀ pick : ℕ → smallKernelParameters T Q.toList.prod,
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m))‖ ^ (2 * l)) ≤
        (Real.exp ((103 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T)) ^ (2 * l) := by
  filter_upwards [wide_eventual_fixed_coefficient_moment hB Cpop hCpop H (1 / 1000) Φ hH (by norm_num) hΦ,
    eventual_small_kernel_family_norm 14 H (1 / 1000) Φ (by norm_num) hH (by norm_num) hΦ,
    eventually_ge_atTop (0 : ℝ)] with T hm hn hT
  intro Q hQ D P S R U Z k l hK hQT hlarge hL hS hSR hrange hP hodd hSU hPZ hScard
    hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU pick
  have hU500 : (U : ℝ) ≤ Real.exp (500 * T) :=
    hU.trans (Real.exp_le_exp.mpr (by linarith))
  have huU : ((2 * l : ℕ) : ℝ) ≤ 2 * T ^ (1 / 1000000 : ℝ) := by push_cast; linarith
  have he (i : QuadraticFamilyIndex) (hi : i ∈ smallKernelParameters T Q.toList.prod) :
      Real.sqrt (∑ s ∈ S, (((2 * l : ℕ) : ℝ) ^ s.primeFactors.card / (s : ℝ)) *
        ‖fixedQuadraticCoefficient T Q hQ D Φ i s‖ ^ 2) ≤ Real.exp ((102 / 1000 : ℝ) * Q.card) := by
    have hh := hn Q hQ U S ((2 * l : ℕ) : ℝ) hK hlarge hU
      (fun s hs => ⟨hS s hs, hSU s hs, hrange s hs⟩) (Nat.cast_nonneg _) huU D i hi
    norm_num only at hh ⊢
    exact hh
  have hh := hm Q hQ D (smallKernelParameters T Q.toList.prod) P S R U Z k l (102 / 1000)
    (smallKernelParameters_subset _ _) hK hQT hlarge hL hS hSR hP hodd hSU hPZ
    hScard hZ hpop hZU hk hsize hkL hkU hl hlL hlU hU500 he pick
  norm_num only at hh ⊢
  exact hh

end
end Inverse47

-- WideMoment
/-!
Adapted from the registered Ostmann proofs in SelectedNonanchorProductDecay, SelectedNonanchorWitness.
Original OpenAI sources at https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann
We permit a loss of T^200 and moments down to half the square root of T.
-/
namespace Inverse47
open OAI.Ostmann Filter Asymptotics
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform
noncomputable section

theorem wide_eventual_original_large_first_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P : Finset ℕ) (N Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) → 2 ≤ Q.toList.prod →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (N : ℝ) ≤ Real.exp (14 * T) →
      ∀ (h₀ : ℕ → ℕ) (θ R : ℕ → ℝ),
      (∀ m ∈ primeSubsetProducts P k,
        h₀ m < Q.toList.prod ∧ 0 ≤ θ m ∧ θ m ≤ 1 ∧ 1 ≤ R m ∧
        R m ≤ Real.exp (14 * T) ∧
        (Q.toList.prod : ℝ) ^ 6 + Real.exp (-200 * T) ≤ R m) →
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖principalLargeFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ‖) ≤
        Real.exp ((9 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T) + Real.exp (-113 * T) := by
  filter_upwards [eventual_principalFourier_grid H Φ hH hΦ,
    wide_eventual_large_kernel_prime_moment hB Cpop hCpop H Φ hH hΦ,
    eventually_ge_atTop (0 : ℝ)] with T hgrid hm hT
  intro Q hQ D P N Z k l hK hQT hlarge hL hL2 hP hodd hPZ hZ hpop hZU hk hsize
    hkL hkU hl hlL hlU hN h₀ θ R hrange
  let S := largeSquarefreeKernels Q.toList.prod N
  let B := Real.exp ((9 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T)
  have hLe : (Q.toList.prod : ℝ) ≤ Real.exp T :=
    hL.trans (Real.exp_le_exp.mpr (by linarith))
  have hcard : (S.card : ℝ) ≤ Real.exp (14 * T) :=
    (Nat.cast_le.mpr (filteredKernel_card_le Q.toList.prod N _)).trans hN
  have hspec (s : ℕ) (hs : s ∈ S) := largeSquarefreeKernels_spec Q.toList.prod N s hL2 hs
  have hprodOdd (m : ℕ) (hm : m ∈ primeSubsetProducts P k) : Odd m :=
    (Finset.mem_filter.mp (primeSubsetProducts_mem_range P k Z hP hodd hPZ hm)).2.1
  have hcover (m : ℕ) (hmem : m ∈ primeSubsetProducts P k) :
      ∃ i : smallKernelParameters T Q.toList.prod,
        ‖principalLargeFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
          quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤
            Real.exp (-113 * T) := by
    obtain ⟨hh, hθ0, hθ1, hR, hRU, hmargin⟩ := hrange m hmem
    obtain ⟨i, hi, _, he⟩ := hgrid Q hQ D m N (h₀ m) (θ m) (R m) hQT hlarge hLe
      (hprodOdd m hmem) hh hθ0 hθ1 hR hRU hmargin hN
    exact ⟨⟨i, hi⟩, he⟩
  have hkP : k ≤ P.card := by nlinarith
  have hne : (primeSubsetProducts P k).Nonempty := by
    apply Finset.card_pos.mp
    rw [primeSubsetProducts_card P k hP]
    exact Nat.choose_pos hkP
  obtain ⟨m₀, hm₀⟩ := hne
  obtain ⟨i₀, _⟩ := hcover m₀ hm₀
  have hex (m : ℕ) : ∃ i : smallKernelParameters T Q.toList.prod,
      m ∈ primeSubsetProducts P k →
        ‖principalLargeFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
          quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤
            Real.exp (-113 * T) := by
    by_cases hh : m ∈ primeSubsetProducts P k
    · obtain ⟨i, hi⟩ := hcover m hh
      exact ⟨i, fun _ => hi⟩
    · exact ⟨i₀, fun h => (hh h).elim⟩
  choose pick hpick using hex
  let SR := S.biUnion Nat.primeFactors
  have hmoment := hm Q hQ D P S SR N Z k l hK hQT hlarge hL
    (fun s hs => (hspec s hs).2.2.1)
    (fun s hs => Finset.subset_biUnion_of_mem Nat.primeFactors hs)
    (fun s hs => ⟨(hspec s hs).2.2.2.2, (hspec s hs).2.2.2.1.symm⟩) hP hodd
    (fun s hs => (hspec s hs).2.1) hPZ hcard hZ hpop hZU hk hsize hkL hkU hl hlL hlU hN
    (fun m => ⟨(pick m).val, smallKernelParameters_principal T Q.toList.prod (pick m).property⟩)
  have hmean := quadraticArrayStatistic_mean_of_moment P S k l
    (fun i : smallKernelParameters T Q.toList.prod => fixedQuadraticCoefficient T Q hQ D Φ i)
    pick B hP hl (by positivity) (by simpa only [quadraticArrayStatistic] using hmoment)
  rw [← primeSubsetProducts_card P k hP]
  rw [← primeSubsetProducts_card P k hP] at hmean
  apply finite_mean_pointwise_le_add _ _ _ (Real.exp (-113 * T)) B (Real.exp_nonneg _) _ hmean
  intro m hmem
  have hp := hpick m hmem
  have hh := norm_add_le
    (principalLargeFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
      quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m)))
    (quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m)))
  simp only [sub_add_cancel] at hh
  linarith

theorem wide_eventual_original_outer_first_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P : Finset ℕ) (N Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
      (∀ p ∈ P, Real.exp T ≤ (p : ℝ)) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (N : ℝ) ≤ Real.exp (14 * T) →
      ∀ (h₀ : ℕ → ℕ) (θ R : ℕ → ℝ),
      (∀ m ∈ primeSubsetProducts P k,
        h₀ m < Q.toList.prod ∧ 0 ≤ θ m ∧ θ m ≤ 1 ∧ 1 ≤ R m ∧
        R m ≤ Real.exp (14 * T) ∧ H * R m * Q.toList.prod ≤ N) →
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k, ∑ d ∈ m.divisors.erase 1,
          ‖quadraticArrayStatistic (squarefreeKernelSupport Q.toList.prod N) m
            (arithmeticQuadraticCoefficient Q hQ D Φ (R m) d m (h₀ m) (θ m))‖) ≤
        (2 : ℝ) ^ k * (Real.exp ((-799 / 1000 : ℝ) * Q.card) +
          Real.exp (-10 * T) + Real.exp (-113 * T)) := by
  classical
  filter_upwards [eventual_fixed_quadratic_family_covers H Φ hH hΦ,
    wide_eventual_outer_kernel_prime_moment hB Cpop hCpop H Φ hH hΦ,
    eventually_ge_atTop (1 : ℝ)] with T hgrid hm hT
  intro Q hQ D P N Z k l hK hKU hlarge hL hP hodd hPZ hmin hZ hpop hZU hk hsize
    hkL hkU hl hlL hlU hN h₀ θ R hrange
  let A := primeSubsetProducts P k
  let S := squarefreeKernelSupport Q.toList.prod N
  let active (m : ℕ) := (m.divisors.erase 1).filter (fun d => d ^ 2 ≤ N)
  let f (m d : ℕ) := ‖quadraticArrayStatistic S m
    (arithmeticQuadraticCoefficient Q hQ D Φ (R m) d m (h₀ m) (θ m))‖
  let g (m : ℕ) (i : outerQuadraticParameters T Q.toList.prod) :=
    ‖quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖
  let B := Real.exp ((-799 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T)
  have hQT : (Q.card : ℝ) ≤ T := hKU.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT
      (show (9999999 / 10000000 : ℝ) ≤ 1 by norm_num))
  have hLe : (Q.toList.prod : ℝ) ≤ Real.exp T :=
    hL.trans (Real.exp_le_exp.mpr (by linarith))
  have hspec (s : ℕ) (hs : s ∈ S) := (mem_squarefreeKernelSupport Q.toList.prod N s).mp hs
  have hcard : (S.card : ℝ) ≤ Real.exp (14 * T) :=
    (Nat.cast_le.mpr (squarefreeKernelSupport_card_le Q.toList.prod N)).trans hN
  have hcover (m : ℕ) (hmem : m ∈ A) (d : ℕ) (hd : d ∈ active m) :
      ∃ i : outerQuadraticParameters T Q.toList.prod, f m d ≤ g m i + Real.exp (-113 * T) := by
    obtain ⟨hdM, hdN⟩ := Finset.mem_filter.mp hd
    obtain ⟨hh, hθ0, hθ1, hR, hRU, _⟩ := hrange m hmem
    have hd0 : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hdM)
    have hdU := outerDivisor_upper T N d hN hdN
    have hmOdd : Odd m :=
      (Finset.mem_filter.mp (primeSubsetProducts_mem_range P k Z hP hodd hPZ hmem)).2.1
    obtain ⟨i, hi, hid, _, he⟩ := hgrid Q hQ D m (h₀ m) d (θ m) (R m)
      hQT hlarge hLe hmOdd hh hd0 hdU hθ0 hθ1 hR hRU
    have hiO : i ∈ outerQuadraticParameters T Q.toList.prod :=
      Finset.mem_filter.mpr ⟨hi, hid ▸ primeProduct_divisor_lower P hP k m d
        (Real.exp T) hmin hmem hdM⟩
    have herr : ‖quadraticArrayStatistic S m
        (arithmeticQuadraticCoefficient Q hQ D Φ (R m) d m (h₀ m) (θ m)) -
        quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤
        Real.exp (-113 * T) := by
      apply quadraticArrayStatistic_grid_error
      · exact fun s hs => (hspec s hs).1
      · exact hcard
      · exact fun s hs => he s (hspec s hs).1 ((Nat.cast_le.mpr (hspec s hs).2.1).trans hN)
    refine ⟨⟨i, hiO⟩, ?_⟩
    have hh := norm_add_le
      (quadraticArrayStatistic S m (arithmeticQuadraticCoefficient Q hQ D Φ (R m) d m (h₀ m) (θ m)) -
        quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i))
      (quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i))
    simp only [sub_add_cancel] at hh
    change _ ≤ _ + _
    exact hh.trans (by linarith)
  have hmean (pick : ℕ → outerQuadraticParameters T Q.toList.prod) :
      (A.card : ℝ)⁻¹ * (∑ m ∈ A, g m (pick m)) ≤ B := by
    let SR := S.biUnion Nat.primeFactors
    have hmoment := hm Q hQ D P S SR N Z k l hK hKU hlarge hL
      (fun s hs => (hspec s hs).2.2.1)
      (fun s hs => Finset.subset_biUnion_of_mem Nat.primeFactors hs) hP hodd
      (fun s hs => (hspec s hs).2.1) hPZ hcard hZ hpop hZU hk hsize hkL hkU hl hlL hlU hN pick
    have hh := quadraticArrayStatistic_mean_of_moment P S k l
      (fun i : outerQuadraticParameters T Q.toList.prod => fixedQuadraticCoefficient T Q hQ D Φ i)
      pick B hP hl (by positivity) (by simpa only [quadraticArrayStatistic] using hmoment)
    simpa only [A, g, primeSubsetProducts_card P k hP] using hh
  have htrim (m : ℕ) (hmem : m ∈ A) :
      (∑ d ∈ m.divisors.erase 1, f m d) = ∑ d ∈ active m, f m d := by
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hn : d ^ 2 ≤ N
    · simp only [hn, ite_true]
    · simp only [hn, ite_false]
      symm
      change ‖quadraticArrayStatistic S m _‖ = 0
      rw [quadraticArrayStatistic_zero_outer Q hQ D m N d (h₀ m) (θ m) (R m) H Φ S
        (by have hh := (hrange m hmem).2.2.2.1; linarith) hH
        (fun s hs => (hspec s hs).1) (hrange m hmem).2.2.2.2.2 (Nat.lt_of_not_ge hn) hΦ,
        norm_zero]
  rw [← primeSubsetProducts_card P k hP]
  change (A.card : ℝ)⁻¹ * (∑ m ∈ A, ∑ d ∈ m.divisors.erase 1, f m d) ≤ _
  rw [Finset.sum_congr rfl htrim]
  apply finite_inner_sum_mean_le A active f g ((2 : ℝ) ^ k) (Real.exp (-113 * T)) B
    (by positivity) (by positivity) (by positivity)
    (fun _ _ _ _ => norm_nonneg _) (fun _ _ _ => norm_nonneg _) _ hcover hmean
  intro m hm
  have hc : (active m).card ≤ m.divisors.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (Finset.card_le_card (Finset.erase_subset _ _))
  have he := primeProduct_divisors_card P hP k m hm
  exact_mod_cast hc.trans_eq he

theorem wide_eventual_original_small_second_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P : Finset ℕ) (N Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (N : ℝ) ≤ Real.exp (14 * T) →
      ∀ (h₀ : ℕ → ℕ) (θ R : ℕ → ℝ),
      (∀ m ∈ primeSubsetProducts P k,
        h₀ m < Q.toList.prod ∧ 0 ≤ θ m ∧ θ m ≤ 1 ∧ 1 ≤ R m ∧
        R m ≤ Real.exp (14 * T) ∧
        (Q.toList.prod : ℝ) ^ 6 + Real.exp (-200 * T) ≤ R m) →
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ‖ ^ 2) ≤
        (Real.exp ((103 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T) +
          Real.exp (-113 * T)) ^ 2 := by
  filter_upwards [eventual_principalFourier_grid H Φ hH hΦ,
    wide_eventual_small_kernel_prime_moment hB Cpop hCpop H Φ hH hΦ,
    eventually_ge_atTop (0 : ℝ)] with T hgrid hm hT
  intro Q hQ D P N Z k l hK hQT hlarge hL hP hodd hPZ hZ hpop hZU hk hsize
    hkL hkU hl hlL hlU hN h₀ θ R hrange
  let S := smallSquarefreeKernels Q.toList.prod N
  let B := Real.exp ((103 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T)
  have hLe : (Q.toList.prod : ℝ) ≤ Real.exp T :=
    hL.trans (Real.exp_le_exp.mpr (by linarith))
  have hcard : (S.card : ℝ) ≤ Real.exp (14 * T) :=
    (Nat.cast_le.mpr (filteredKernel_card_le Q.toList.prod N _)).trans hN
  have hspec (s : ℕ) (hs : s ∈ S) := smallSquarefreeKernels_spec Q.toList.prod N s hs
  have hprodOdd (m : ℕ) (hm : m ∈ primeSubsetProducts P k) : Odd m :=
    (Finset.mem_filter.mp (primeSubsetProducts_mem_range P k Z hP hodd hPZ hm)).2.1
  have hcover (m : ℕ) (hmem : m ∈ primeSubsetProducts P k) :
      ∃ i : smallKernelParameters T Q.toList.prod,
        ‖principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
          quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤
            Real.exp (-113 * T) := by
    obtain ⟨hh, hθ0, hθ1, hR, hRU, hmargin⟩ := hrange m hmem
    obtain ⟨i, hi, he, _⟩ := hgrid Q hQ D m N (h₀ m) (θ m) (R m) hQT hlarge hLe
      (hprodOdd m hmem) hh hθ0 hθ1 hR hRU hmargin hN
    exact ⟨⟨i, hi⟩, he⟩
  have hkP : k ≤ P.card := by nlinarith
  have hne : (primeSubsetProducts P k).Nonempty := by
    apply Finset.card_pos.mp
    rw [primeSubsetProducts_card P k hP]
    exact Nat.choose_pos hkP
  obtain ⟨m₀, hm₀⟩ := hne
  obtain ⟨i₀, _⟩ := hcover m₀ hm₀
  have hex (m : ℕ) : ∃ i : smallKernelParameters T Q.toList.prod,
      m ∈ primeSubsetProducts P k →
        ‖principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
          quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤
            Real.exp (-113 * T) := by
    by_cases hh : m ∈ primeSubsetProducts P k
    · obtain ⟨i, hi⟩ := hcover m hh
      exact ⟨i, fun _ => hi⟩
    · exact ⟨i₀, fun h => (hh h).elim⟩
  choose pick hpick using hex
  let SR := S.biUnion Nat.primeFactors
  have hmoment := hm Q hQ D P S SR N Z k l hK hQT hlarge hL
    (fun s hs => (hspec s hs).2.2.1)
    (fun s hs => Finset.subset_biUnion_of_mem Nat.primeFactors hs)
    (fun s hs => (hspec s hs).2.2.2.2) hP hodd
    (fun s hs => (hspec s hs).2.1) hPZ hcard hZ hpop hZU hk hsize hkL hkU hl hlL hlU hN pick
  have hsecond := finite_second_mean_le_of_even_moment (primeSubsetProducts P k)
    (fun m => ‖quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m))‖)
    B l hl (by simpa only [primeSubsetProducts_card P k hP, quadraticArrayStatistic] using hmoment)
  rw [← primeSubsetProducts_card P k hP]
  apply finite_second_moment_pointwise_le_add _ _ _ (Real.exp (-113 * T)) B
    (Real.exp_nonneg _) (by positivity) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) _ hsecond
  intro m hmem
  have hp := hpick m hmem
  have hh := norm_add_le
    (principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
      quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m)))
    (quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m)))
  simp only [sub_add_cancel] at hh
  linarith

theorem wide_eventual_original_off_witness_mean (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P : Finset ℕ) (N Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      1 ≤ Q.card → (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (N : ℝ) ≤ Real.exp (14 * T) →
      ∀ (h₀ : ℕ → ℕ) (θ R : ℕ → ℝ),
      (∀ m ∈ primeSubsetProducts P k,
        h₀ m < Q.toList.prod ∧ 0 ≤ θ m ∧ θ m ≤ 1 ∧ 1 ≤ R m ∧
        R m ≤ Real.exp (14 * T) ∧
        (Q.toList.prod : ℝ) ^ 6 + Real.exp (-200 * T) ≤ R m) →
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ (primeSubsetProducts P k).filter
          (fun m => ¬principalSmallWitness Q hQ D m N (h₀ m) (θ m) (R m) Φ),
          ‖principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ‖) ≤
        Real.exp ((-797 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T) + Real.exp (-113 * T) := by
  filter_upwards [eventual_off_witness_family_covers H Φ hH hΦ,
    wide_eventual_off_witness_prime_mean hB Cpop hCpop H Φ hH hΦ,
    eventually_ge_atTop (0 : ℝ)] with T hgrid hm hT
  intro Q hQ D P N Z k l hK hK1 hQT hlarge hL hP hodd hPZ hZ hpop hZU hk hsize
    hkL hkU hl hlL hlU hN h₀ θ R hrange
  let S := smallSquarefreeKernels Q.toList.prod N
  let E := (primeSubsetProducts P k).filter
    (fun m => ¬principalSmallWitness Q hQ D m N (h₀ m) (θ m) (R m) Φ)
  have hES : E ⊆ primeSubsetProducts P k := Finset.filter_subset _ _
  by_cases hE : E.Nonempty
  · have hLe : (Q.toList.prod : ℝ) ≤ Real.exp T :=
      hL.trans (Real.exp_le_exp.mpr (by linarith))
    have hcard : (S.card : ℝ) ≤ Real.exp (14 * T) :=
      (Nat.cast_le.mpr (filteredKernel_card_le Q.toList.prod N _)).trans hN
    have hspec (s : ℕ) (hs : s ∈ S) := smallSquarefreeKernels_spec Q.toList.prod N s hs
    have hprodOdd (m : ℕ) (hm : m ∈ primeSubsetProducts P k) : Odd m :=
      (Finset.mem_filter.mp (primeSubsetProducts_mem_range P k Z hP hodd hPZ hm)).2.1
    have hcover (m : ℕ) (hmem : m ∈ E) :
        ∃ i : offWitnessParameters T Q hQ D Φ S,
          ‖principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
            quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤
              Real.exp (-113 * T) := by
      have hmemP := hES hmem
      obtain ⟨hh, hθ0, hθ1, hR, hRU, hmargin⟩ := hrange m hmemP
      have hfail (s : ℕ) (hs : s ∈ S) (V : Finset ℕ) (hV : V ∈ Q.powerset)
          (U : Finset ℕ) (hU : U ∈ Q.powerset) :
          ‖primeDivisorPositive Q hQ D (divisorQuadraticScalar (quadraticInverseResidue m) V)
            (fun _ => (h₀ m : ℝ) + θ m) Φ (R m) V.toList.prod U s‖ ≤
              Real.exp (-(Q.card : ℝ)) * (Real.sqrt 2) ^ U.card := by
        apply le_of_not_gt
        intro hbad
        exact (Finset.mem_filter.mp hmem).2 ⟨s, hs, V, hV, U, hU, hbad⟩
      obtain ⟨i, hi, he⟩ := hgrid Q hQ D m (h₀ m) (θ m) (R m) S hK1 hQT hlarge hLe
        (hprodOdd m hmemP) hh (fun s hs => ⟨(hspec s hs).1,
          (Nat.cast_le.mpr (hspec s hs).2.1).trans hN⟩)
        hθ0 hθ1 hR hRU hmargin hfail
      refine ⟨⟨i, hi⟩, ?_⟩
      exact quadraticArrayStatistic_grid_error T S m _ _
        (fun s hs => (hspec s hs).1) hcard he
    obtain ⟨m₀, hm₀⟩ := hE
    obtain ⟨i₀, _⟩ := hcover m₀ hm₀
    have hex (m : ℕ) : ∃ i : offWitnessParameters T Q hQ D Φ S, m ∈ E →
        ‖principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
          quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ i)‖ ≤
            Real.exp (-113 * T) := by
      by_cases hh : m ∈ E
      · obtain ⟨i, hi⟩ := hcover m hh
        exact ⟨i, fun _ => hi⟩
      · exact ⟨i₀, fun h => (hh h).elim⟩
    choose pick hpick using hex
    let SR := S.biUnion Nat.primeFactors
    have hmean := hm Q hQ D P S SR N Z k l hK hQT hlarge hL
      (fun s hs => (hspec s hs).2.2.1)
      (fun s hs => Finset.subset_biUnion_of_mem Nat.primeFactors hs)
      hP hodd (fun s hs => (hspec s hs).2.1) hPZ hcard hZ hpop hZU hk hsize hkL hkU hl hlL hlU hN pick
    change (P.card.choose k : ℝ)⁻¹ * (∑ m ∈ primeSubsetProducts P k,
      ‖quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m))‖) ≤
      Real.exp ((-797 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T) at hmean
    rw [← primeSubsetProducts_card P k hP] at hmean ⊢
    apply finite_restricted_mean_pointwise_le_add _ E hES _ _ (Real.exp (-113 * T)) _
      (Real.exp_nonneg _) (fun _ _ => norm_nonneg _) _ hmean
    intro m hmem
    have hp := hpick m hmem
    have hh := norm_add_le
      (principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ -
        quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m)))
      (quadraticArrayStatistic S m (fixedQuadraticCoefficient T Q hQ D Φ (pick m)))
    simp only [sub_add_cancel] at hh
    linarith
  · have he : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    change _ * (∑ m ∈ E, _) ≤ _
    rw [he, Finset.sum_empty, mul_zero]
    positivity

theorem wide_eventual_original_witness_probability (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P : Finset ℕ) (N Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      3000 ≤ Q.card → (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      2 ≤ Q.toList.prod →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
      (∀ p ∈ P, Real.exp T ≤ (p : ℝ)) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (1 / 2 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      1 ≤ N → (N : ℝ) ≤ Real.exp (14 * T) →
      ∀ (h₀ : ℕ → ℕ) (θ R : ℕ → ℝ),
      (∀ m ∈ primeSubsetProducts P k,
        h₀ m < Q.toList.prod ∧ 0 ≤ θ m ∧ θ m ≤ 1 ∧ 1 ≤ R m ∧
        R m ≤ Real.exp (14 * T) ∧
        (Q.toList.prod : ℝ) ^ 6 + Real.exp (-200 * T) ≤ R m) →
      (∀ m ∈ primeSubsetProducts P k, H * R m * Q.toList.prod ≤ N) →
      Real.exp ((3 / 200 : ℝ) * Q.card) ≤ (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖originalPositiveFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ‖) →
      Real.exp (-(Q.card : ℝ) / 5) ≤ (P.card.choose k : ℝ)⁻¹ *
        ((primeSubsetProducts P k).filter (fun m =>
          principalSmallWitness Q hQ D m N (h₀ m) (θ m) (R m) Φ)).card := by
  classical
  filter_upwards [wide_eventual_original_small_second_moment hB Cpop hCpop H Φ hH hΦ,
    wide_eventual_original_large_first_moment hB Cpop hCpop H Φ hH hΦ,
    wide_eventual_original_off_witness_mean hB Cpop hCpop H Φ hH hΦ,
    wide_eventual_original_outer_first_moment hB Cpop hCpop H Φ hH hΦ,
    eventual_two_pow_moment_budget, eventually_ge_atTop (1 : ℝ)] with T hs hl ho hr hp hT
  intro Q hQ D P N Z k l hK hK3 hKU hlarge hL hL2 hP hodd hPZ hmin hZ hpop hZU hk hsize
    hkL hkU hll hlL hlU hN1 hN h₀ θ R hrange hcut hfirst
  have hQT : (Q.card : ℝ) ≤ T := hKU.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT
      (show (9999999 / 10000000 : ℝ) ≤ 1 by norm_num))
  have hK3' : (3000 : ℝ) ≤ Q.card := by exact_mod_cast hK3
  have hK1 : 1 ≤ Q.card := by omega
  have hsecond := hs Q hQ D P N Z k l hK hQT hlarge hL hP hodd hPZ hZ hpop hZU
    hk hsize hkL hkU hll hlL hlU hN h₀ θ R hrange
  have hlargeMean := hl Q hQ D P N Z k l hK hQT hlarge hL hL2 hP hodd hPZ hZ hpop hZU
    hk hsize hkL hkU hll hlL hlU hN h₀ θ R hrange
  have hfail := ho Q hQ D P N Z k l hK hK1 hQT hlarge hL hP hodd hPZ hZ hpop hZU
    hk hsize hkL hkU hll hlL hlU hN h₀ θ R hrange
  have houter := hr Q hQ D P N Z k l hK hKU hlarge hL hP hodd hPZ hmin hZ hpop hZU
    hk hsize hkL hkU hll hlL hlU hN h₀ θ R (fun m hm =>
      ⟨(hrange m hm).1, (hrange m hm).2.1, (hrange m hm).2.2.1,
        (hrange m hm).2.2.2.1, (hrange m hm).2.2.2.2.1, hcut m hm⟩)
  have houterOne := houter.trans (original_outer_moment_budget T Q.card k hK3' hQT
    (hp k Q.card hk hkU hK))
  rw [← primeSubsetProducts_card P k hP] at hfirst hsecond hlargeMean hfail houterOne ⊢
  apply original_moment_witness_probability (primeSubsetProducts P k)
    (fun m => principalSmallWitness Q hQ D m N (h₀ m) (θ m) (R m) Φ)
    (fun m => ‖originalPositiveFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ‖)
    (fun m => ‖principalSmallFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ‖)
    (fun m => ‖principalLargeFourier Q hQ D m N (h₀ m) (θ m) (R m) Φ‖)
    (fun m => ∑ d ∈ m.divisors.erase 1, ‖quadraticArrayStatistic
      (squarefreeKernelSupport Q.toList.prod N) m
      (arithmeticQuadraticCoefficient Q hQ D Φ (R m) d m (h₀ m) (θ m))‖)
    T Q.card hK3' hQT _ hfirst hsecond hlargeMean houterOne hfail
  intro m hm
  have hmpos : 0 < m := by
    have hh := primeSubsetProducts_mem_range P k Z hP hodd hPZ hm
    have hh' := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
    omega
  let : NeZero m := ⟨hmpos.ne'⟩
  exact originalPositiveFourier_norm_le_kernels Q hQ D m N (h₀ m) (θ m) (R m) H Φ
    (by have hh := (hrange m hm).2.2.2.1; linarith) hH hN1 (hcut m hm) hΦ

end
end Inverse47

