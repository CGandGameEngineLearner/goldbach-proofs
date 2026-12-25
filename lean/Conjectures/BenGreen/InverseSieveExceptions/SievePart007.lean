import Conjectures.BenGreen.InverseSieveExceptions.SievePart006

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- MeanAlgebra
/-!
Finite uniform averages for the CRT and exchange of independent coordinates.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {I J K : Type*} [Fintype I] [Fintype J] [Semifield K]

lemma uavg_mul_const (f : I → K) (a : K) : uavg (fun i => f i * a) = uavg f * a := by
  rw [uavg,uavg,←sum_mul,mul_assoc]

lemma uavg_const_mul (a : K) (f : I → K) : uavg (fun i => a * f i) = a * uavg f := by
  rw [uavg,uavg,←mul_sum,mul_left_comm]

lemma uavg_swap (f : I → J → K) :
    uavg (fun i => uavg (f i)) = uavg (fun j => uavg (fun i => f i j)) := by
  simp only [uavg,←mul_sum]
  rw [sum_comm,mul_left_comm]

lemma uavg_prod (f : I × J → K) :
    uavg f = uavg (fun i => uavg (fun j => f (i,j))) := by
  simp only [uavg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←mul_sum,
    mul_inv,mul_assoc]

lemma uavg_mul_sep (f : I → K) (g : J → K) :
    uavg (fun x : I × J => f x.1 * g x.2) = uavg f * uavg g := by
  rw [uavg_prod]
  simp_rw [uavg_const_mul,uavg_mul_const]

lemma uavg_ofReal (f : I → ℝ) : uavg (fun i => (f i:ℂ)) = ((uavg f:ℝ):ℂ) := by
  rw [uavg,uavg,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum]

lemma uavg_nonneg {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ uavg f :=
  mul_nonneg (by positivity) (sum_nonneg fun i _ => hf i)

lemma uavg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : uavg f ≤ uavg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

lemma uavg_le [Nonempty I] {f : I → ℝ} {r : ℝ} (h : ∀ i, f i ≤ r) : uavg f ≤ r :=
  (uavg_mono (g:=fun _ => r) h).trans_eq (uavg_const _)

lemma norm_uavg (f : I → ℂ) : ‖uavg f‖ ≤ uavg (fun i => ‖f i‖) := by
  rw [uavg,norm_mul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

lemma norm_uavg_le [Nonempty I] {f : I → ℂ} {r : ℝ} (h : ∀ i, ‖f i‖ ≤ r) :
    ‖uavg f‖ ≤ r := (norm_uavg f).trans (uavg_le h)

lemma uavg_integral (μ : Law J) (f : I → J → ℂ) :
    uavg (fun i => μ.integral (f i)) = μ.integral (fun j => uavg (fun i => f i j)) := by
  unfold Law.integral uavg
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun j _ => by rw [←mul_sum,mul_left_comm]

end
end Inverse47

-- ActiveMean
/-!
Active prime energies over all classes, with the pure unit restriction at primes already removed by Cauchy–Schwarz.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {q : ℕ} [Fact q.Prime] {A : MasksFamily} {T : Finset ℕ}

def activeEnergy (A : MasksFamily) (G : Finset ℕ) (d x : ZMod q) : ℝ :=
  if q ∈ G then ‖spectrum (A q) (d/x)‖^2 else flag (x ≠ 0)

def activeMean (A : MasksFamily) (G : Finset ℕ) (q : ℕ) : ℝ :=
  if q ∈ G then ratio (A q) else 1 - 1/(q:ℝ)

lemma active_zero (h : Masks T A) (G : Finset ℕ) (d : ZMod q) :
    activeEnergy A G d 0 = 0 := by
  have hc := masks_card h (Fact.out : q.Prime)
  simp [activeEnergy,spectrum_zero hc,flag]

lemma mean_unit :
    uavg (fun x : ZMod q => flag (x ≠ 0)) = 1 - 1/(q:ℝ) := by
  have he (x : ZMod q) : flag (x ≠ 0) = 1 - (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0 <;> simp [flag,hx]
  simp only [uavg,he,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    sum_ite_eq',mem_univ,ite_true,ZMod.card]
  have hn := (Fact.out : q.Prime).pos
  field_simp

lemma active_avg (h : Masks T A) (G : Finset ℕ) {d : ZMod q} (hd : d ≠ 0) :
    uavg (activeEnergy A G d) = activeMean A G q := by
  by_cases he : q ∈ G
  · have hf : activeEnergy A G d = fun x => ‖spectrum (A q) (d/x)‖^2 := by
      funext x; rw [activeEnergy,ite_eq_left he]
    have hu : ∑ x, ‖spectrum (A q) (d/x)‖^2 = ∑ x, ‖spectrum (A q) x‖^2 :=
      Equiv.sum_comp (Equiv.divLeft₀ d hd) (fun x => ‖spectrum (A q) x‖^2)
    have hn := (Fact.out : q.Prime).pos
    rw [hf,uavg,hu,spectrum_energy (masks_card h (Fact.out : q.Prime)),ZMod.card,
      inv_mul_cancel_left₀ (by positivity),activeMean,ite_eq_left he]
  · have hf : activeEnergy A G d = fun x => flag (x ≠ 0) := by
      funext x;rw [activeEnergy,ite_eq_right he]
    rw [hf,mean_unit,activeMean,ite_eq_right he]

lemma active_bound (h : Masks T A) (G : Finset ℕ) (hp : 3 ≤ q) :
    |activeMean A G q - 1| ≤ 4/(q:ℝ) := by
  unfold activeMean
  split
  · rw [abs_sub_comm]
    exact ratio_near hp (h q Fact.out).2
  · rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 1/(q:ℝ))]
    gcongr
    norm_num

end
end Inverse47

-- EnergyPart
/-!
The active-prime CRT contribution with arbitrary nonzero scales. Its mean is independent of the scales.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {P E T : Finset ℕ} {A : MasksFamily} [∀ p : E, Fact p.val.Prime]

def energyPart (A : MasksFamily) (G : Finset ℕ) (d x : PrimeResidues E) :=
  ∏ p : E, activeEnergy A G (d p) (x p)

def meanPart (A : MasksFamily) (G E : Finset ℕ) :=
  ∏ p ∈ E, activeMean A G p

lemma energyPart_avg (h : Masks T A) (G : Finset ℕ) {d : PrimeResidues E} (hd : ∀ p, d p ≠ 0) :
    uavg (energyPart A G d) = meanPart A G E := by
  unfold energyPart
  rw [uavg_pi (T:=fun p : E => ZMod p.val) (fun p => activeEnergy A G (d p)),meanPart,
    ←prod_attach E (activeMean A G)]
  exact prod_congr rfl fun p _ => active_avg h G (hd p)

lemma energyPart_zero (h : Masks T A) (G : Finset ℕ) (d : PrimeResidues E) {x : ℤ}
    (hx : ¬inputNZ E x) :
    energyPart A G d (fun p => (x:ZMod p.val)) = 0 := by
  unfold inputNZ at hx;push Not at hx
  obtain ⟨p,hp,he⟩ := hx
  refine prod_eq_zero (mem_univ (⟨p,hp⟩:E)) ?_
  change activeEnergy A G (d ⟨p,hp⟩) (x:ZMod p) = 0
  rw [he]
  exact active_zero h G _

def energyScale (P E : Finset ℕ) (s y : ℤ) [∀ p : E, Fact p.val.Prime] : PrimeResidues E :=
  fun p => (s:ZMod p.val) / (cof p.val (P ∪ E) * y)

lemma energyScale_ne (h : primeList (P ∪ E)) {s y : ℤ}
    (hs : inputNZ E s) (hy : inputNZ E y) (p : E) :
    energyScale P E s y p ≠ 0 :=
  div_ne_zero (hs _ p.property) (mul_ne_zero (cof_nz h) (hy _ p.property))

lemma energyPart_int (G : Finset ℕ) (s x y : ℤ) :
    energyPart A G (energyScale P E s y) (fun p => (x:ZMod p.val)) =
    ∏ p : E, if p.val ∈ G then
      ‖spectrum (A p.val) (s / (cof p.val (P ∪ E)*y*(x:ZMod p.val)))‖^2
    else flag ((x:ZMod p.val) ≠ 0) := by
  simp only [energyPart,energyScale,activeEnergy,div_div]

end
end Inverse47

-- ReadProduct
/-!
Multiplication over the three disjoint parts of the dormant prime set gives the product recursion for one history.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {I : Type} [Fintype I] {q N : ℕ} {x y p : ℤ} {s : NodeFrequencies}
    {b : Pieces} {M : I ⊕ I → ℤ}

def combined (s : NodeFrequencies) (b : Pieces) (L : Finset ℕ) (f g : Lenses I) :=
  forkLens b.D L (ratioTop s b) (ratioL s b) (ratioR s b) f g

lemma step_leaf [Fact q.Prime] (hm : ∀ i, (M i:ZMod q) ≠ 0)
    (he : numerator s b.factors x y (leftMass M) (rightMass M) = s.root * (b.factors.pivot*p)) :
    ResidueStep s b (p:ZMod q) x y (leafMul (leafUnits M q ∘ Sum.inl))
      (leafMul (leafUnits M q ∘ Sum.inr)) := by
  have hL : leafMul (leafUnits M q ∘ Sum.inl) = ((leftMass M:ℤ):ZMod q) :=
    leafUnits_prod (M:=M ∘ Sum.inl) (fun i => hm (.inl i))
  have hR : leafMul (leafUnits M q ∘ Sum.inr) = ((rightMass M:ℤ):ZMod q) :=
    leafUnits_prod (M:=M ∘ Sum.inr) (fun i => hm (.inr i))
  rw [hL,hR]
  exact residueStep_of_eq he

lemma read_product {A : MasksFamily} {S : Finset ℕ} {L R : Finset ℕ}
    (f g : Lenses I) (h : SafeParts N b) (hl : L ⊆ b.L) (hr : R ⊆ b.R)
    (ha : Masks S A) (hf : ∀ q ∈ b.parent, NodeAt q s)
    (hx : inputNZ (b.D ∪ (L ∪ R)) x) (hy : inputNZ (b.D ∪ (L ∪ R)) y)
    (hm : bulkNZ (b.D ∪ (L ∪ R)) M)
    (he : numerator s b.factors x y (leftMass M) (rightMass M) = s.root * (b.factors.pivot*p)) :
    (∏ q ∈ b.D ∪ (L ∪ R), reading A s.root b.parent (combined s b L f g) x y M q) =
      (∏ q ∈ b.D, heldAt A s b p x y (leftMass M) (rightMass M) q) *
      ((∏ q ∈ L, reading A s.left b.sonL f p x (M ∘ Sum.inl) q) *
      conj (∏ q ∈ R, reading A s.right b.sonR g p y (M ∘ Sum.inr) q)) := by
  have hd := h.d.mono_right (union_subset_union hl hr)
  have hlr := h.lr.mono hl hr
  rw [prod_union hd,prod_union hlr,map_prod]
  refine congrArg₂ (· * ·) (prod_congr rfl ?_) (congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_))
  · intro q hq
    have hp := h.primesD _ hq
    have : Fact q.Prime := ⟨hp⟩
    have hc := (ha _ hp).2
    have h' := mem_union_left (L ∪ R) hq
    rw [reading_eq,heldAt_eq,combined,forkLens,ite_eq_left hq]
    have hz := read_root (A:=A q) (z:=leafUnits M q) h (hf _ (inD hq)) (hx _ h') (hy _ h') (step_leaf (M:=M) (b:=b) (s:=s) (p:=p) (x:=x) (y:=y) (hm _ h') he)
      (by have := hp.two_le;omega) hq
    rw [hz]
    have h1 : leafMul (leafUnits M q ∘ Sum.inl) = ((leftMass M:ℤ):ZMod q) :=
      leafUnits_prod (M:=M ∘ Sum.inl) (fun i => hm _ h' (.inl i))
    have h2 : leafMul (leafUnits M q ∘ Sum.inr) = ((rightMass M:ℤ):ZMod q) :=
      leafUnits_prod (M:=M ∘ Sum.inr) (fun i => hm _ h' (.inr i))
    rw [h1,h2]
  · intro q hq
    have : Fact q.Prime := ⟨h.primesL _ (hl hq)⟩
    have h' := mem_union_right b.D (mem_union_left R hq)
    rw [reading_eq,reading_eq,combined,forkLens,ite_eq_right (h.l_excl (hl hq)).1,ite_eq_left hq]
    exact read_left (A:=A q) (z:=leafUnits M q) h (hf _ (inL (hl hq))) (hy _ h') (step_leaf (M:=M) (b:=b) (s:=s) (p:=p) (x:=x) (y:=y) (hm _ h') he) (hl hq) _
  · intro q hq
    have : Fact q.Prime := ⟨h.primesR _ (hr hq)⟩
    have h' := mem_union_right b.D (mem_union_right L hq)
    rw [reading_eq,reading_eq,combined,forkLens,ite_eq_right (h.r_excl (hr hq)).1,
      ite_eq_right (disjoint_right.mp hlr hq)]
    exact read_right (A:=A q) (z:=leafUnits M q) h (hf _ (inR (hr hq))) (hx _ h') (step_leaf (M:=M) (b:=b) (s:=s) (p:=p) (x:=x) (y:=y) (hm _ h') he) (hr hq) _

end
end Inverse47

-- SlotCount
/-!
A permutation preserving the partition into leaves has few possible encodings.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {I : Type*} {m : ℕ}

def Straight (π : Equiv.Perm (I × Fin m)) : Prop :=
  ∀ a b, a.1 = b.1 → (π a).1 = (π b).1

def codeSlots (hm : 0 < m) (π : Equiv.Perm (I × Fin m)) :
    (I → I) × (I × Fin m → Fin m) := (fun i => (π (i,⟨0,hm⟩)).1, fun a => (π a).2)

lemma slots_inj (hm : 0 < m)
    {π σ : Equiv.Perm (I × Fin m)} (hπ : Straight π) (hσ : Straight σ)
    (he : codeSlots hm π = codeSlots hm σ) : π = σ := by
  ext a
  · rw [hπ a (a.1,⟨0,hm⟩) rfl,hσ a (a.1,⟨0,hm⟩) rfl]
    exact congrFun (congrArg Prod.fst he) a.1
  · exact congrArg Fin.val (congrFun (congrArg Prod.snd he) a)

lemma count_straight [Fintype I] (hm : 0 < m) (s : Finset (Equiv.Perm (I × Fin m))) :
    (s.filter Straight).card ≤
      Fintype.card I ^ Fintype.card I * m ^ (Fintype.card I * m) := by
  have hinj : Set.InjOn (codeSlots (I:=I) hm) (↑(s.filter Straight)) :=
    fun _ h₁ _ h₂ e => slots_inj hm (mem_filter.mp h₁).2 (mem_filter.mp h₂).2 e
  rw [←card_image_of_injOn hinj]
  refine card_le_univ _ |>.trans_eq ?_
  simp

end
end Inverse47

-- PrimeAverage
/-!
Bound the normalized local correlation and improve it at every prime separating two slots.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {I : Type} [Fintype I] {q m : ℕ} [Fact q.Prime]
  {A : MasksFamily} {c : ℝ} {S : Finset ℕ} {v w : LocalView I q}

def pairMean (A : MasksFamily) (v w : LocalView I q)
    (π : Equiv.Perm (I × Fin m)) : ℂ :=
  uavg fun x => v.sample (A q) m x * conj (w.sample (A q) m (x ∘ π))

lemma pairMean_small (hv : v.active) (hw : w.active)
    (hm : 0 < m) (π : Equiv.Perm (I × Fin m)) :
    Masks S A → Calm A c q → ‖pairMean A v w π‖ ≤ 32 := by
  intro h hq
  have hc := (h q hq.prime).2
  refine uavg_cross_le ?_ (relabeled_energy hw hq.odd_size hc hm π)
  exact relabeled_energy hv hq.odd_size hc hm (Equiv.refl _)

lemma pairMean_smaller (hw : w.active)
    (π : Equiv.Perm (I × Fin m)) {a b : I × Fin m} (ha : a.1 = b.1)
    (hv : v.splits (π a).1 (π b).1 ∨ v.splits (π b).1 (π a).1) :
    Masks S A → Calm A c q → ‖pairMean A v w π‖ ≤ 40*c := by
  intro h hq
  have hc := (h q hq.prime).2
  apply uavg_norm_le
  rcases hv with hv | hv
  · exact slot_decay hw π hv ha hq.odd_size hc hq.quiet hq.fine
  · exact slot_decay hw π hv ha.symm hq.odd_size hc hq.quiet hq.fine

variable {P T : Finset ℕ} {d : ℝ} {t : ℕ}

lemma many_small (hT : T ⊆ P) (ht : t ≤ T.card) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (f : P → ℂ) (h : ∀ p, ‖f p‖ ≤ 32) (hs : ∀ p, p.val ∈ T → ‖f p‖ ≤ d) :
    ‖∏ p, f p‖ ≤ 32^P.card*d^t := by
  let B := univ.filter fun p : P => p.val ∈ T
  have hb : t ≤ B.card := by
    calc
      t ≤ T.card := ht
      _ ≤ B.card := by
        have he : T ⊆ B.image Subtype.val := by
          intro p hp
          exact mem_image.mpr ⟨⟨p,hT hp⟩,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
        exact (card_le_card he).trans card_image_le
  rw [norm_prod]
  calc
    _ ≤ ∏ p : P, 32 * if p.val ∈ T then d else 1 := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro p _
      split
      next he => linarith [hs p he]
      next => simpa using h p
    _ = 32^P.card*d^B.card := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,← prod_filter,prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd hd' hb) (by positivity)

end
end Inverse47

-- SpectatorGain
/-!
Independence across primes upgrades the local orbit estimate to a power saving for any permutation mixing the leaves.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

abbrev PrimeSample (P : Finset ℕ) (J : Type) := ∀ q : P, J → (ZMod q.val)ˣ

variable {I : Type} [Fintype I] {P : Finset ℕ} [∀ p : P, Fact (Nat.Prime p.val)]
  {S : Finset ℕ} {A : MasksFamily} {c : ℝ} {t m : ℕ} {v w : Views I}

def spectator (A : MasksFamily) (v : Views I) (x : PrimeSample P (I × Fin m)) : ℂ :=
  ∏ p : P, (v p.val).sample (A p.val) m (x p)

def averagePair (P : Finset ℕ) [∀ p : P, Fact (Nat.Prime p.val)] (A : MasksFamily)
    (v w : Views I) (π : Equiv.Perm (I × Fin m)) : ℂ :=
  uavg fun x : PrimeSample P (I × Fin m) =>
    spectator A v x * conj (spectator A w (fun p => x p ∘ π : PrimeSample P (I × Fin m)))

lemma averagePair_eq (π : Equiv.Perm (I × Fin m)) :
    averagePair P A v w π = ∏ p : P, pairMean A (v p.val) (w p.val) π := by
  exact uavg_pi_cross (T:=fun p : P => I × Fin m → (ZMod p.val)ˣ)
    (fun p x => (v p.val).sample (A p.val) m x)
    (fun p x => (w p.val).sample (A p.val) m (x ∘ π))

lemma spectator_small (h : Masks S A) (hq : ∀ q ∈ P, Calm A c q) (hv : Spread P t v)
    (hw : Spread P t w) (hm : 0 < m) (π : Equiv.Perm (I × Fin m)) :
    ‖averagePair P A v w π‖ ≤ 32^P.card := by
  rw [averagePair_eq,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (g:=fun _ => (32:ℝ)) ?_).trans_eq ?_
  · intro p _
    exact pairMean_small (hv.active _ p.property) (hw.active _ p.property) hm π h (hq _ p.property)
  · simp

theorem spectator_gain (h : Masks S A) (hq : ∀ q ∈ P, Calm A c q) (hc : 0 ≤ c)
    (hc' : 40*c ≤ 1) (hv : Spread P t v) (hw : Spread P t w) (hm : 0 < m)
    {π : Equiv.Perm (I × Fin m)} (hπ : ¬Straight π) :
    ‖averagePair P A v w π‖ ≤ 32^P.card*(40*c)^t := by
  unfold Straight at hπ
  push Not at hπ
  obtain ⟨a,b,hab,hne⟩ := hπ
  obtain ⟨T,hT,ht,hsep⟩ := hv.separate _ _ hne
  rw [averagePair_eq]
  refine many_small hT ht (by positivity) hc' _ ?_ ?_
  · intro p
    exact pairMean_small (hv.active _ p.property) (hw.active _ p.property) hm π h (hq _ p.property)
  · intro p hp
    exact pairMean_smaller (hw.active _ p.property) π hab (hsep _ hp) h (hq _ p.property)

end
end Inverse47

-- AnchoredView
/-!
The parent argument is determined by the current inputs and the product of all leaf residues.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {I : Type} [Fintype I] {q n m : ℕ} {C : Finset ℕ} {x y u : ℤ}

def anchor (u : ℤ) (C : Finset ℕ) (x y : ℤ) : Coord :=
  fun q => iz u q / (zunit q (cof q C) * iz x q * iz y q)

def frame (u : ℤ) (C : Finset ℕ) (f : Lenses I) (x y : ℤ) : Views I :=
  atInputs f (iz x) (iz y) (anchor u C x y)

lemma frame_value [Fact q.Prime] (A : MasksFamily) (f : Lenses I) (hc : primeList C)
    (hu : (u:ZMod q) ≠ 0) (hx : (x:ZMod q) ≠ 0) (hy : (y:ZMod q) ≠ 0) (M : I → ℤ) :
    (frame u C f x y q).value (A q) (leafUnits M q) = reading A u C f x y M q := by
  rw [reading_eq,readAt,LocalView.value]
  change locPair (spectrum (A q)) ((↑(anchor u C x y q / ∏ i, leafUnits M q i)):ZMod q)
    ↑(f q (iz x q) (iz y q) (leafUnits M q)) = _
  rw [anchor,Units.val_div_eq_div_val,Units.val_div_eq_div_val,Units.val_mul,Units.val_mul,
    iz_val hu,iz_val hx,iz_val hy,zunit_val (cof_nz hc),div_div]
  rfl

omit [Fintype I] in
lemma leafUnits_blocks [Fact q.Prime] {m : ℕ} {B : I × Fin m → ℤ}
    (hb : ∀ i, (B i:ZMod q) ≠ 0) :
    bulkBlockProduct (leafUnits B q) = leafUnits (bulkBlockProduct B) q := by
  funext i
  apply Units.ext
  have hi : ((bulkBlockProduct B i:ℤ):ZMod q) ≠ 0 := by
    rw [bulkBlockProduct,Int.cast_prod]
    exact prod_ne_zero_iff.mpr fun j _ => hb (i,j)
  rw [leafUnits,iz_val hi,bulkBlockProduct,bulkBlockProduct,Units.coe_prod,Int.cast_prod]
  exact prod_congr rfl fun j _ => iz_val (hb (i,j))

end
end Inverse47

-- ViewRec
/-!
Exact recurrence for the entire inactive product on the integral support, together with the vanishing rule for primes dividing the restored input.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {S : Finset ℤ} {N t n : ℕ} {C T : Finset ℕ}
    {x y p : ℤ} {D : ℝ} {A : MasksFamily}

def heldProd (A : MasksFamily) (s : NodeFrequencies) (b : Pieces) (p x y l r : ℤ) :=
  ∏ q ∈ b.D, heldAt A s b p x y l r q

lemma heldProd_zero (h : Masks T A) {b : Pieces} (hb : primeList b.D)
    (s : NodeFrequencies) (l r : ℤ) (hp : ¬inputNZ b.D p) :
    heldProd A s b p x y l r = 0 := by
  unfold inputNZ at hp;push Not at hp
  obtain ⟨q,hq,hp⟩ := hp
  refine prod_eq_zero hq ?_
  have ha := (h _ (hb _ hq)).2
  have : Fact q.Prime := ⟨hb _ hq⟩
  rw [heldAt_eq,hp,held_zero (by have := (hb _ hq).two_le;omega)]

lemma viewProd_zero (s : FrequencyTree S 0) (a : SplitTree 0) (M : TreeLeafIndex 0 → ℤ) :
    viewProd A 0 s a C x y M = 1 := by rw [viewProd,dormant,prod_empty]

lemma viewProd_succ (B : FreqBudget S N D) (h : Masks T A) (s : FrequencyTree S (n+1))
    (a : SplitTree (n+1)) (M : TreeLeafIndex (n+1) → ℤ)
    (ha : Arranged N t (n+1) C a)
    (hx : inputNZ (dormant (n+1) a) x) (hy : inputNZ (dormant (n+1) a) y)
    (hm : bulkNZ (dormant (n+1) a) M)
    (he : numerator (rootTriple S n s) a.1.factors x y (leftMass (I:=TreeLeafIndex n) M)
      (rightMass (I:=TreeLeafIndex n) M) = s.1.val * (a.1.factors.pivot*p)) :
    viewProd A (n+1) s a C x y M =
      heldProd A (rootTriple S n s) a.1 p x y
        (leftMass (I:=TreeLeafIndex n) M) (rightMass (I:=TreeLeafIndex n) M) *
      (viewProd A n s.2.1 a.2.1 a.1.sonL p x (M ∘ Sum.inl) *
      conj (viewProd A n s.2.2 a.2.2 a.1.sonR p y (M ∘ Sum.inr))) := by
  rw [Arranged] at ha
  obtain ⟨rfl,hb,_,hl,hr,_⟩ := ha
  have hf (q : ℕ) (hq : q ∈ a.1.parent) : NodeAt q (rootTriple S n s) := by
    have : Fact q.Prime := ⟨hb.primesP _ hq⟩
    exact triple_at B (hb.large _ (inParent hq)) s
  simp only [viewProd,viewPrime,heldProd,dormant,observers]
  exact read_product (I:=TreeLeafIndex n) (s:=rootTriple S n s) (b:=a.1)
    (L:=dormant n a.2.1) (R:=dormant n a.2.2) (x:=x) (y:=y) (p:=p) (M:=M) (observers S n s.2.1 a.2.1)
    (observers S n s.2.2 a.2.2) hb hl hr h hf hx hy hm he

end
end Inverse47

-- FreshSons
/-!
Disjoint children force the restored entry and the compensation primes to be coprime to both sides.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {I : Type} [Fintype I] {S : Finset ℤ} {D : ℝ} {N : ℕ}
    {C P U : Finset ℕ} {M : I → ℤ} {x y p : ℤ} {b : Pieces}

lemma fresh_son (hc : primeList C) (hu : primeList U) (hx : Fresh (P ∪ C) M x)
    (hp : IsCoprime p (partSize C M x)) (hU : IsCoprime (massOf U:ℤ) (partSize C M x))
    (h₁ : inputNZ P p) (h₂ : inputNZ U p) :
    ClearPair (P ∪ (U ∪ C)) M p x := by
  obtain ⟨hpx,hp'⟩ := part_fresh hp hc
  have hxU := (inputNZ_iff hu).mpr (part_fresh hU hc).1
  obtain ⟨hxP,hxC⟩ := inputNZ_union_iff.mp hx.small
  exact ⟨hpx,⟨h₁.union (h₂.union hp'.small),hp'.bulk⟩,
    ⟨hxP.union (hxU.union hxC),hx.bulk⟩⟩

lemma parts_disjoint (hb : SafeParts N b) {M : I ⊕ I → ℤ}
    (h : ClearPair b.parent M x y) (hm : LeafOK S b.parent M) :
    IsCoprime (partSize b.L (M ∘ Sum.inl) x) (partSize b.R (M ∘ Sum.inr) y) :=
  part_pair hb.primesL hb.primesR hb.lr h.xy
    (h.left.restrict (fun _ hq => inR hq) _) (h.right.restrict (fun _ hq => inL hq) _)
    ((hm.nonzero.mono (fun _ hq => inR hq)).restrict _)
    ((hm.nonzero.mono (fun _ hq => inL hq)).restrict _)
    (fun i j => hm.sep (.inl i) (.inr j) (by simp))

lemma clear_children (B : FreqBudget S N D) (hb : SafeParts N b) {M : I ⊕ I → ℤ}
    (h : ClearPair b.parent M x y) (hm : LeafOK S b.parent M)
    (s v w : S) (hv : IsCoprime x v.val) (hw : IsCoprime y w.val)
    (he : v.val * partSize b.R (M ∘ Sum.inr) y - w.val * partSize b.L (M ∘ Sum.inl) x =
      s.val * massOf b.U * p)
    (hp : inputNZ b.D p) (hu : inputNZ b.U p) :
    ClearPair b.sonL (M ∘ Sum.inl) p x ∧ ClearPair b.sonR (M ∘ Sum.inr) p y := by
  have hz := parts_disjoint hb h hm
  have hl : LeafOK S b.parent (M ∘ Sum.inl) := hm.restrict (Subset.refl _) Sum.inl_injective
  have hr : LeafOK S b.parent (M ∘ Sum.inr) := hm.restrict (Subset.refl _) Sum.inr_injective
  have hv' := part_freq B hl v hv hb.primesL (fun _ hq => hb.large _ (inParent (inL hq)))
  have hw' := part_freq B hr w hw hb.primesR (fun _ hq => hb.large _ (inParent (inR hq)))
  obtain ⟨h₁,h₂⟩ := reversal_inherited_coprime _ _ _ _ _ _ _ hz hv' hw' he
  exact ⟨fresh_son hb.primesL hb.primesU
    (h.left.restrict (union_subset_union (Subset.refl _) subset_union_left) _)
    h₁.of_mul_right_left h₂.of_mul_right_left hp hu,
    fresh_son hb.primesR hb.primesU
    (h.right.restrict (union_subset_union (Subset.refl _) subset_union_right) _)
    h₁.of_mul_right_right h₂.of_mul_right_right hp hu⟩

end
end Inverse47

-- ProperTree
/-!
The integral extension of each history. Both inputs must be coprime to each other and all small entries at every node.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

def ProperTree (S : Finset ℤ) (V : ℕ) : (n : ℕ) → FrequencyTree S n → SplitTree n →
    Finset ℕ → (TreeLeafIndex n → ℤ) → ℤ → ℤ → Prop
  | 0, s, a, C, M, x, y => ClearPair C M x y ∧ IntegerTree S V 0 s a M x y
  | n+1, s, a, C, M, x, y =>
    ClearPair C M x y ∧ (IsCoprime y s.1.val ∧ IsCoprime x s.1.val) ∧
    ∃ p, Reverses s a M x y p ∧
      ProperTree S V n s.2.1 a.2.1 a.1.sonL (M ∘ Sum.inl) p x ∧
      ProperTree S V n s.2.2 a.2.2 a.1.sonR (M ∘ Sum.inr) p y

variable {S : Finset ℤ} {n V : ℕ} {C : Finset ℕ} {s : FrequencyTree S n}
  {a : SplitTree n} {M : TreeLeafIndex n → ℤ} {p x y : ℤ}

lemma ProperTree.clear (h : ProperTree S V n s a C M x y) : ClearPair C M x y := by
  cases n <;> rw [ProperTree] at h <;> exact h.1

lemma ProperTree.integer (h : ProperTree S V n s a C M x y) : IntegerTree S V n s a M x y := by
  induction n generalizing C x y with
  | zero => rw [ProperTree] at h;exact h.2
  | succ n ih =>
    rw [ProperTree] at h
    obtain ⟨_,hc,p,he,hl,hr⟩ := h
    have hp := hl.clear.left.small.mono
      (show a.1.U ⊆ a.1.sonL from fun _ hq => mem_union_right _ (mem_union_left _ hq))
    rw [IntegerTree]
    exact ⟨hc,p,he,hp,ih hl,ih hr⟩

variable {s : FrequencyTree S (n+1)} {a : SplitTree (n+1)} {M : TreeLeafIndex (n+1) → ℤ}

lemma Reverses.sides (he : Reverses s a M x y p) :
    (frequencyRoot n s.2.1).val * partSize a.1.R (M ∘ Sum.inr) y -
      (frequencyRoot n s.2.2).val * partSize a.1.L (M ∘ Sum.inl) x =
        s.1.val * massOf a.1.U * p := by
  rw [mul_assoc,partSize,partSize,←mul_assoc (frequencyRoot n s.2.1).val,
    ←mul_assoc (frequencyRoot n s.2.2).val]
  exact he

lemma LeafOK.left {a : SplitTree (n+1)}
    (h : LeafOK S (a.1.parent ∪ pivots (n+1) a) M) :
    LeafOK S (a.1.sonL ∪ pivots n a.2.1) (M ∘ Sum.inl) := by
  refine h.restrict ?_ Sum.inl_injective
  rw [pivots]
  exact union_subset ((sonL_sub _).trans (union_subset (subset_union_left.trans
    subset_union_right) subset_union_left))
    (subset_union_left.trans (subset_union_right.trans subset_union_right))

lemma LeafOK.right {a : SplitTree (n+1)}
    (h : LeafOK S (a.1.parent ∪ pivots (n+1) a) M) :
    LeafOK S (a.1.sonR ∪ pivots n a.2.2) (M ∘ Sum.inr) := by
  refine h.restrict ?_ Sum.inr_injective
  rw [pivots]
  exact union_subset ((sonR_sub _).trans (union_subset (subset_union_left.trans
    subset_union_right) subset_union_left))
    (subset_union_right.trans (subset_union_right.trans subset_union_right))

end
end Inverse47

-- FullSupport
/-!
Every integral history with a nonzero spectator factor has all the original coprimalities. The local obstructions therefore factor without discarding any contribution.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {S : Finset ℤ} {n V N t : ℕ} {C T : Finset ℕ} {s : FrequencyTree S n}
    {a : SplitTree n} {M : TreeLeafIndex n → ℤ} {x y : ℤ}
    {D : ℝ} {A : MasksFamily}

lemma LeafOK.weaken {I : Type} {L : I → ℤ} {F P : Finset ℕ} (h : LeafOK S F L) (hs : P ⊆ F) :
    LeafOK S P L := ⟨h.nonzero.mono hs,h.freq,h.sep⟩

theorem proper_of_view (B : FreqBudget S N D) (h : Masks T A)
    (ha : Arranged N t n C a) (hm : LeafOK S (C ∪ pivots n a) M)
    (hc : ClearPair C M x y) (hi : IntegerTree S V n s a M x y)
    (hv : viewProd A n s a C x y M ≠ 0) : ProperTree S V n s a C M x y := by
  induction n generalizing C x y with
  | zero => rw [ProperTree];exact ⟨hc,hi⟩
  | succ n ih =>
    rw [IntegerTree] at hi
    obtain ⟨hxy,p,he,hu,il,ir⟩ := hi
    have hd := ha.dormant_sub
    have hv' := viewProd_succ B h s a M ha (hc.left.small.mono hd)
      (hc.right.small.mono hd) (hm.nonzero.mono (hd.trans subset_union_left)) (p:=p) he
    rw [hv'] at hv
    rw [Arranged] at ha
    obtain ⟨rfl,hb,_,_,_,hl,hr⟩ := ha
    have hp : inputNZ a.1.D p := by
      by_contra hh
      rw [heldProd_zero h hb.primesD _ _ _ hh,zero_mul] at hv
      exact hv rfl
    obtain ⟨hL,hR⟩ := clear_children B hb (M:=M) hc (hm.weaken subset_union_left)
      s.1 (frequencyRoot n s.2.1) (frequencyRoot n s.2.2)
      il.head.2 ir.head.2 he.sides hp hu
    have vl : viewProd A n s.2.1 a.2.1 a.1.sonL p x (M ∘ Sum.inl) ≠ 0 :=
      fun he => hv (by rw [he,zero_mul,mul_zero])
    have vr : viewProd A n s.2.2 a.2.2 a.1.sonR p y (M ∘ Sum.inr) ≠ 0 :=
      fun he => hv (by rw [he,map_zero,mul_zero,mul_zero])
    rw [ProperTree]
    exact ⟨hc,hxy,p,he,ih hl hm.left hL il vl,ih hr hm.right hR ir vr⟩

theorem support_view {Q R : ℕ} [NeZero Q] {z : UnitBlock Q n}
    (B : FreqBudget S N D) (h : Masks T A)
    (ha : Arranged N t n C a) (hr : Reserved n C a) (hw : Wide Q N)
    (hm : LeafOK S (C ∪ pivots n a) M) (hc : ClearPair C M x y)
    (hd : historyFrequencyProduct S n s ∣ R) (hp : R^(n+1) ∣ Q) (hz : Realizes z M) :
    (if ProperTree S V n s a C M x y then viewProd A n s a C x y M else 0) =
      if BothTests Q V s a M z x y then viewProd A n s a C x y M else 0 := by
  rw [integral_iff B ha hr hw hd hp hz]
  by_cases hv : viewProd A n s a C x y M = 0
  · simp only [hv,ite_self]
  have he : ProperTree S V n s a C M x y ↔ IntegerTree S V n s a M x y :=
    ⟨ProperTree.integer,fun hi => proper_of_view B h ha hm hc hi hv⟩
  rw [he]

end
end Inverse47

-- RowMap
/-!
Specializing the tree of numerators commutes with every coefficient homomorphism, including reduction and evaluation.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {I : Type} [Fintype I] {K H : Type*} [CommRing K] [CommRing H]

lemma headRow_map (σ : K →+* H) (s : NodeFrequencies) (b : Pieces) (M : I ⊕ I → K) :
    (headRow s b M).map σ = headRow s b (σ ∘ M) := by
  simp only [Row.map,headRow,map_mul,map_neg,map_prod,map_intCast,map_natCast,Function.comp_apply]

lemma treeRows_map (σ : K →+* H) (S : Finset ℤ) (n : ℕ) (s : FrequencyTree S n)
    (a : SplitTree n) (M : TreeLeafIndex n → K) (j : Junction n) :
    (treeRows S n s a M j).map σ = treeRows S n s a (σ ∘ M) j := by
  induction n with
  | zero => exact Empty.elim j
  | succ n ih =>
    change Option (Junction n ⊕ Junction n) at j
    rcases j with _|i
    · exact headRow_map (I:=TreeLeafIndex n) _ _ _ _
    rcases i with i|i
    · simp only [treeRows,Row.map_pullL,map_intCast,ih]
      rw [headRow_map (I:=TreeLeafIndex n) σ (rootTriple S n s) a.1 M]
      rfl
    · simp only [treeRows,Row.map_pullR,map_intCast,ih]
      rw [headRow_map (I:=TreeLeafIndex n) σ (rootTriple S n s) a.1 M]
      rfl

end
end Inverse47

-- RootLoss
/-!
Bound failures of polynomial nonvanishing tests in a finite distribution by weighted Schwartz–Zippel.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open MvPolynomial
variable {I α J K : Type*} [Fintype I] [DecidableEq I] [Fintype α] [Fintype J]
    [CommRing K] [IsDomain K] [DecidableEq K] {m d : ℕ}

lemma Law.avg_sum (μ : Law α) (f : J → α → ℝ) :
    μ.avg (fun x => ∑ j, f j x) = ∑ j, μ.avg (f j) := by
  simp only [Law.avg,mul_sum];rw [sum_comm]

lemma Law.avg_add_le (μ : Law α) {f g : α → ℝ} {a b : ℝ}
    (h : μ.avg f ≤ a) (h' : μ.avg g ≤ b) :
    μ.avg (fun x => f x + g x) ≤ a + b := by rw [μ.avg_add];exact add_le_add h h'

lemma Law.avg_sum_le (μ : Law α) (f : J → α → ℝ) {a : ℝ} (h : ∀ j, μ.avg (f j) ≤ a) :
    μ.avg (fun x => ∑ j, f j x) ≤ Fintype.card J * a := by
  rw [μ.avg_sum]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) fun j _ => h j

def rootLoss (p : MvPolynomial I K) (x : I → K) := flag (p ≠ 0 ∧ eval x p = 0)

omit [Fintype I] [DecidableEq I] [IsDomain K] [DecidableEq K] in
lemma rootLoss_nn (p : MvPolynomial I K) (x : I → K) : 0 ≤ rootLoss p x := flag_nn _

lemma expected_loss (μ : I → Law α) (hm : 0 < m) (h : ∀ i a, (μ i).wt a ≤ (m:ℝ)⁻¹)
    (z : I → α → K) (hz : ∀ i, Function.Injective (z i))
    {p : MvPolynomial I K} (hd : p.totalDegree ≤ d) :
    (Law.pi μ).avg (fun x => rootLoss p (fun i => z i (x i))) ≤
      (Fintype.card I:ℝ) * d / m := by
  by_cases hp : p = 0
  · simp only [rootLoss,flag,hp,ne_eq,not_true_eq_false,false_and,ite_false,Law.avg_const]
    positivity
  · have hw := weighted_roots hp μ hm h z hz
    simp only [rootLoss,flag,ne_eq,hp,not_false_eq_true,true_and]
    exact hw.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity)) (by positivity))

omit [Fintype I] [DecidableEq I] [IsDomain K] [DecidableEq K] in
lemma rootLoss_one {p : MvPolynomial I K} {x : I → K} (hp : p ≠ 0) (he : eval x p = 0) :
    rootLoss p x = 1 := ite_eq_left ⟨hp,he⟩

omit [Fintype I] [DecidableEq I] [IsDomain K] [DecidableEq K] in
lemma family_loss (p : J → MvPolynomial I K) (x : I → K)
    (h : ∑ j, rootLoss (p j) x < 1) (j : J) : eval x (p j) = 0 ↔ p j = 0 := by
  constructor
  · intro he
    by_contra hp
    have hu := single_le_sum (s:=univ) (f:=fun j => rootLoss (p j) x)
      (fun _ _ => rootLoss_nn _ _) (mem_univ j)
    exact h.not_ge ((rootLoss_one hp he).symm.le.trans hu)
  · intro he;rw [he,map_zero]

end
end Inverse47

-- MinorLoss
/-!
Count the leading coefficients and pairwise minors whose nonvanishing may change under specialization of the bulk variables.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open MvPolynomial

variable {I J K : Type*} [CommRing K] {d : ℕ}

def checks (R : J → Row K) : J ⊕ (J × J) → K
  | .inl i => (R i).a
  | .inr (i,j) => (R i).minor (R j)

def rowDegree (R : Row (MvPolynomial I K)) (d : ℕ) :=
  R.a.totalDegree ≤ d ∧ R.b.totalDegree ≤ d

lemma checks_deg {R : J → Row (MvPolynomial I K)}
    (h : ∀ j, rowDegree (R j) d) (i : J ⊕ (J × J)) :
    (checks R i).totalDegree ≤ 2*d := by
  rcases i with i|⟨i,j⟩
  · exact (h i).1.trans (by omega)
  · rw [checks,Row.minor,two_mul]
    exact (totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans (Nat.add_le_add (h i).1 (h j).2))
      ((totalDegree_mul _ _).trans (Nat.add_le_add (h i).2 (h j).1)))

lemma check_map {H : Type*} [CommRing H] (σ : K →+* H) (R : J → Row K) (i) :
    checks (fun j => (R j).map σ) i = σ (checks R i) := by
  rcases i with i|⟨i,j⟩
  · rfl
  · exact (Row.map_minor σ _ _).symm

lemma align_transfer {H : Type*} [CommRing H] {R : J → Row K} {T : J → Row H}
    (h : ∀ i, checks T i = 0 ↔ checks R i = 0) :
    Aligned T ↔ Aligned R := by
  exact and_congr (forall_congr' (fun i => not_congr (h (.inl i))))
    (forall_congr' fun i => forall_congr' fun j => h (.inr (i,j)))

lemma flag_diff (P Q : Prop) : |flag P - flag Q| ≤ 1 :=
  abs_le.mpr ⟨by linarith [flag_nn P,flag_le Q],by linarith [flag_nn Q,flag_le P]⟩

variable [Fintype J]

lemma align_cost (R : J → Row (MvPolynomial I K)) (x : I → K) :
    |flag (Aligned (fun j => (R j).map (eval x))) - flag (Aligned R)| ≤
      ∑ i, rootLoss (checks R i) x := by
  by_cases h : 1 ≤ ∑ i, rootLoss (checks R i) x
  · exact (flag_diff _ _).trans h
  have ht : Aligned (fun j => (R j).map (eval x)) ↔ Aligned R := by
    refine align_transfer ?_
    intro i;rw [check_map]
    exact family_loss _ _ (lt_of_not_ge h) i
  rw [ht,sub_self,abs_zero]
  exact sum_nonneg fun _ _ => rootLoss_nn _ _

end
end Inverse47

-- RowDegree
/-!
A path collects only the bulk variables on the opposite subtrees. The row degree never exceeds the total number of labelled slots.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann MvPolynomial
variable {I : Type} [Fintype I] {J K : Type*} [CommRing K] {d m : ℕ}

lemma deg_int_const (z : ℤ) : (z : MvPolynomial J K).totalDegree = 0 := by
  rw [←map_intCast (C : K →+* MvPolynomial J K),totalDegree_C]

lemma deg_nat_const (z : ℕ) : (z : MvPolynomial J K).totalDegree = 0 := by
  rw [←map_natCast (C : K →+* MvPolynomial J K),totalDegree_C]

lemma deg_prod_le {M : I → MvPolynomial J K} (h : ∀ i, (M i).totalDegree ≤ m) :
    (∏ i, M i).totalDegree ≤ Fintype.card I * m := by
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum (s:=univ) fun i _ => h i

lemma deg_head (s : NodeFrequencies) (b : Pieces) {M : I ⊕ I → MvPolynomial J K}
    (h : ∀ i, (M i).totalDegree ≤ m) : rowDegree (headRow s b M) (Fintype.card I * m) := by
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    have hu : (-(s.right:MvPolynomial J K) * massOf b.L).totalDegree ≤ 0 :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_neg,deg_int_const,deg_nat_const,zero_add])
    simpa only [zero_add] using Nat.add_le_add hu
      (deg_prod_le (M:=fun i => M (.inl i)) (fun i => h _))
  · refine (totalDegree_mul _ _).trans ?_
    have hu : ((s.left:MvPolynomial J K) * massOf b.R).totalDegree ≤ 0 :=
      (totalDegree_mul _ _).trans (by rw [deg_int_const,deg_nat_const,zero_add])
    simpa only [zero_add] using Nat.add_le_add hu
      (deg_prod_le (M:=fun i => M (.inr i)) (fun i => h _))

lemma deg_pull {v r : Row (MvPolynomial J K)} (hv : rowDegree v d) (hr : rowDegree r d)
    (z : ℤ) : rowDegree (v.pullL z r) (d+d) ∧ rowDegree (v.pullR z r) (d+d) := by
  have h₁ := (totalDegree_mul _ _).trans (Nat.add_le_add hr.1 hv.1)
  have h₂ := (totalDegree_mul _ _).trans (Nat.add_le_add hr.1 hv.2)
  have h₃ : (r.b * (z:MvPolynomial J K)).totalDegree ≤ d+d :=
    (totalDegree_mul _ _).trans (Nat.add_le_add hr.2 (by rw [deg_int_const];omega))
  exact ⟨⟨(totalDegree_add _ _).trans (max_le h₁ h₃),h₂⟩,
    ⟨h₁,(totalDegree_add _ _).trans (max_le h₂ h₃)⟩⟩

theorem degree_rows {S : Finset ℤ} (n : ℕ) (s : FrequencyTree S n) (a : SplitTree n)
    (M : TreeLeafIndex n → MvPolynomial J K) (h : ∀ i, (M i).totalDegree ≤ m)
    (j : Junction n) : rowDegree (treeRows S n s a M j) (2^n*m) := by
  induction n with
  | zero => exact Empty.elim j
  | succ n ih =>
    have hh := deg_head (I:=TreeLeafIndex n) (M:=M) (rootTriple S n s) a.1 h
    rw [card_treeLeafIndex] at hh
    rw [pow_succ,mul_two,add_mul]
    change Option (Junction n ⊕ Junction n) at j
    rcases j with _ | i
    · exact ⟨hh.1.trans (Nat.le_add_right _ _),hh.2.trans (Nat.le_add_right _ _)⟩
    rcases i with i|i
    · exact (deg_pull hh (ih s.2.1 a.2.1 (M ∘ Sum.inl) (fun i => h _) i) _).1
    · exact (deg_pull hh (ih s.2.2 a.2.2 (M ∘ Sum.inr) (fun i => h _) i) _).2

end
end Inverse47

-- Assignment
/-!
An assignment places the common labelled bulk variables in the leaves of one history. Define its linear congruences uniformly over any coefficient ring.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann MvPolynomial

structure Assignment (S : Finset ℤ) (n m : ℕ) where
  freq : FrequencyTree S n
  parts : SplitTree n
  relabel : Equiv.Perm (Slots n m)

namespace Assignment
variable {S : Finset ℤ} {n m q N t : ℕ} {D : ℝ}
    {K H : Type*} [CommRing K] [CommRing H]

def leaf (u : Assignment S n m) (Z : Slots n m → K) : TreeLeafIndex n → K :=
  bulkBlockProduct (Z ∘ u.relabel)

def rows (u : Assignment S n m) (Z : Slots n m → K) :=
  treeRows S n u.freq u.parts (u.leaf Z)

def present (u : Assignment S n m) (q : ℕ) (j : Junction n) :=
  q ∈ (pieceAt n u.parts j).U

def regular (u : Assignment S n m) (N t : ℕ) (C : Finset ℕ) :=
  Arranged N t n C u.parts ∧ Reserved n C u.parts

lemma leaf_map (u : Assignment S n m) (σ : K →+* H) (Z : Slots n m → K) :
    σ ∘ u.leaf Z = u.leaf (σ ∘ Z) := by
  funext i; simp only [Function.comp_apply,leaf,bulkBlockProduct,map_prod]

lemma rows_map (u : Assignment S n m) (σ : K →+* H) (Z : Slots n m → K) (j : Junction n) :
    (u.rows Z j).map σ = u.rows (σ ∘ Z) j := by
  rw [rows,treeRows_map,u.leaf_map];rfl

lemma row_degree [Nontrivial K] (u : Assignment S n m) (j : Junction n) :
    rowDegree (u.rows (X : Slots n m → MvPolynomial (Slots n m) K) j) (2^n*m) := by
  refine degree_rows _ _ _ _ (fun i => ?_) _
  rw [leaf,bulkBlockProduct]
  refine (totalDegree_finsetProd _ _).trans ?_
  simp only [Function.comp_apply,totalDegree_X,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  exact le_rfl

lemma rows_valid [Fact q.Prime] (B : FreqBudget S N D) {u : Assignment S n m}
    {C : Finset ℕ} (hu : u.regular N t C)
    {Z : Slots n m → ZMod q} (hZ : ∀ i, Z i ≠ 0) {j : Junction n} (hj : u.present q j) :
    (u.rows Z j).valid := by
  refine treeRows_valid B u.freq hu.1 hu.2 _ (fun i => ?_) _ hj
  rw [leaf,bulkBlockProduct]
  apply prod_ne_zero_iff.mpr
  exact fun k _ => hZ (u.relabel (i,k))

lemma has_occurrence (u : Assignment S n m) (q : ℕ) :
    q ∈ pivots n u.parts ↔ ∃ j, u.present q j := pivot_mem

end Assignment

end
end Inverse47

-- PivotRelative
/-!
After extracting the reciprocal of a compensation prime, replace the exact lift factor in mean by an indicator independent of the sampled bulk values.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open MvPolynomial OAI.Ostmann

variable {I α J K : Type*} [Fintype I] [DecidableEq I] [Fintype α] [Fintype J]
    [CommRing K] [IsDomain K] [DecidableEq K] {m d q : ℕ}

def evalRows (R : J → Row (MvPolynomial I K)) (x : I → K) :=
  fun j => (R j).map (eval x)

def failBudget (h n d m : ℕ) : ℝ := ((h:ℝ) + h*h) * ((n:ℝ)*(2*d)/m)

lemma expected_alignment (μ : I → Law α) (hm : 0 < m) (h : ∀ i a, (μ i).wt a ≤ (m:ℝ)⁻¹)
    (z : I → α → K) (hz : ∀ i, Function.Injective (z i))
    {R : J → Row (MvPolynomial I K)} (hd : ∀ j, rowDegree (R j) d) :
    (Law.pi μ).avg (fun x =>
      |flag (Aligned (evalRows R (fun i => z i (x i)))) - flag (Aligned R)|) ≤
      failBudget (Fintype.card J) (Fintype.card I) d m := by
  refine ((Law.pi μ).avg_mono (fun x => align_cost R (fun i => z i (x i)))).trans ?_
  have hu := (Law.pi μ).avg_sum_le
    (fun j x => rootLoss (checks R j) (fun i => z i (x i)))
    (fun j => expected_loss μ hm h z hz (checks_deg hd j))
  simpa only [Fintype.card_sum,Fintype.card_prod,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    failBudget] using hu

def pivotBudget (q h n d m : ℕ) := (h:ℝ)/q + failBudget h n d m

variable [Fact q.Prime] [Nonempty J]

theorem pivot_relative (μ : I → Law α) (hm : 0 < m) (h : ∀ i a, (μ i).wt a ≤ (m:ℝ)⁻¹)
    (z : I → α → ZMod q) (hz : ∀ i, Function.Injective (z i))
    {R : J → Row (MvPolynomial I (ZMod q))} (hd : ∀ j, rowDegree (R j) d)
    {y : SqRing q} (hy : squareReduction q y ≠ 0)
    (T : (I → α) → J → Row (SqRing q)) (ht : ∀ x j, (rowMod (T x) j).valid)
    (he : ∀ x, rowMod (T x) = evalRows R (fun i => z i (x i))) :
    (Law.pi μ).avg (fun x => |liftFactor (T x) y - flag (Aligned R)|) ≤
      pivotBudget q (Fintype.card J) (Fintype.card I) d m := by
  have hh (x) : |liftFactor (T x) y - flag (Aligned R)| ≤
      (Fintype.card J:ℝ)/q +
        |flag (Aligned (evalRows R (fun i => z i (x i)))) - flag (Aligned R)| := by
    rw [←he]
    exact (abs_sub_le _ _ _).trans (add_le_add (lift_gap (ht x) hy) le_rfl)
  refine ((Law.pi μ).avg_mono hh).trans ?_
  exact (Law.pi μ).avg_add_le ((Law.pi μ).avg_const _).le
    (expected_alignment μ hm h z hz hd)

end
end Inverse47

-- PivotProduct
/-!
Several compensation factors can share the same bulk sample. The total error is at most the sum of the separate estimates.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {I α : Type*} [Fintype α]

lemma prod_abs_contract (P : Finset I) (v : I → ℝ) (h : ∀ i ∈ P, |v i| ≤ 1) :
    |∏ i ∈ P, v i| ≤ 1 := by
  rw [abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) h).trans_eq (prod_const_one)

lemma prod_abs_change (P : Finset I) (f g : I → ℝ) (hf : ∀ i ∈ P, |f i| ≤ 1)
    (hg : ∀ i ∈ P, |g i| ≤ 1) :
    |(∏ i ∈ P, f i) - ∏ i ∈ P, g i| ≤ ∑ i ∈ P, |f i - g i| := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    have h1 := hf _ (mem_insert_self _ _)
    have h2 := prod_abs_contract P g (fun _ h => hg _ (mem_insert_of_mem h))
    have h3 := ih (fun _ h => hf _ (mem_insert_of_mem h)) (fun _ h => hg _ (mem_insert_of_mem h))
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    calc
      _ = |(f i-g i) * (∏ j ∈ P, g j) + f i * ((∏ j ∈ P, f j) - ∏ j ∈ P, g j)| := by
        congr 1;ring
      _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) h2)
          ((mul_le_of_le_one_left (abs_nonneg _) h1).trans h3)

lemma Law.avg_sum_set (μ : Law α) (P : Finset I) (f : I → α → ℝ) :
    μ.avg (fun x => ∑ i ∈ P, f i x) = ∑ i ∈ P, μ.avg (f i) := by
  simp only [Law.avg,mul_sum];rw [sum_comm]

lemma Law.avg_prod_replace (μ : Law α) (P : Finset I) (f : I → α → ℝ) (g e : I → ℝ)
    (hf : ∀ i ∈ P, ∀ x, |f i x| ≤ 1) (hg : ∀ i ∈ P, |g i| ≤ 1)
    (h : ∀ i ∈ P, μ.avg (fun x => |f i x - g i|) ≤ e i) :
    μ.avg (fun x => |(∏ i ∈ P, f i x) - ∏ i ∈ P, g i|) ≤ ∑ i ∈ P, e i := by
  refine (μ.avg_mono (fun x => prod_abs_change P _ g (fun i hi => hf i hi x) hg)).trans ?_
  rw [μ.avg_sum_set P (fun i x => |f i x - g i|)]
  exact sum_le_sum h

lemma Law.integral_replace (μ : Law α) (f : α → ℂ) (w : α → ℝ) {B E c : ℝ}
    (hb : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B) (h : μ.avg (fun x => |w x - c|) ≤ E) :
    ‖μ.integral (fun x => (w x:ℂ)*f x) - (c:ℂ) * μ.integral f‖ ≤ B * E := by
  have he : μ.integral (fun x => (w x:ℂ)*f x) - (c:ℂ)*μ.integral f =
      μ.integral (fun x => ((w x-c:ℝ):ℂ) * f x) := by
    rw [integral,integral,integral,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rw [Complex.ofReal_sub];ring
  rw [he]
  refine (μ.norm_integral _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h hb))
  rw [avg,avg,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm B,mul_comm B]
  gcongr
  · exact μ.nn x
  · exact hf x

end
end Inverse47

-- BothRows
/-!
Collect occurrences of one prime in both assignments. The polynomial rows specialize to the reductions of the actual integral rows.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann MvPolynomial
variable {S : Finset ℤ} {n m q N t : ℕ} {D : ℝ}
  {K H : Type*} [CommRing K] [CommRing H]

abbrev Occurrence (u v : Assignment S n m) (q : ℕ) :=
  {j // u.present q j} ⊕ {j // v.present q j}

def pivotSet (u v : Assignment S n m) := pivots n u.parts ∪ pivots n v.parts

def bothRows (u v : Assignment S n m) (q : ℕ) (Z : Slots n m → K) :
    Occurrence u v q → Row K := Sum.elim (fun j => u.rows Z j.val) (fun j => v.rows Z j.val)

variable (u v : Assignment S n m)

lemma occurs_iff : q ∈ pivotSet u v ↔ Nonempty (Occurrence u v q) := by
  rw [pivotSet,mem_union,u.has_occurrence,v.has_occurrence]
  constructor
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · exact ⟨.inl ⟨i,hi⟩⟩
    · exact ⟨.inr ⟨i,hi⟩⟩
  · rintro ⟨i⟩
    rcases i with i|i
    · exact .inl ⟨i.val,i.property⟩
    · exact .inr ⟨i.val,i.property⟩

lemma occurrence_card (q : ℕ) : Fintype.card (Occurrence u v q) ≤ 2*2^n := by
  rw [Fintype.card_sum,two_mul]
  have hh := junction_card n
  exact Nat.add_le_add ((Fintype.card_subtype_le (u.present q)).trans (by omega))
    ((Fintype.card_subtype_le (v.present q)).trans (by omega))

lemma both_map (q : ℕ) (σ : K →+* H) (Z : Slots n m → K) (j : Occurrence u v q) :
    (bothRows u v q Z j).map σ = bothRows u v q (σ ∘ Z) j := by
  cases j with
  | inl i => exact u.rows_map σ Z i.val
  | inr i => exact v.rows_map σ Z i.val

variable [Fact q.Prime]

def symRows (u v : Assignment S n m) (q : ℕ) :=
  bothRows u v q (X : Slots n m → MvPolynomial (Slots n m) (ZMod q))

lemma sym_degree (j : Occurrence u v q) : rowDegree (symRows u v q j) (2^n*m) := by
  cases j with
  | inl i => exact u.row_degree i.val
  | inr i => exact v.row_degree i.val

lemma rows_specialize (Z : Slots n m → ℤ) :
    rowMod (bothRows u v q (fun i => (Z i:SqRing q))) =
      evalRows (symRows u v q) (fun i => (Z i:ZMod q)) := by
  funext j
  rw [rowMod,evalRows,symRows,both_map,both_map]
  simp only [Function.comp_def,map_intCast,eval_X]

lemma both_valid (B : FreqBudget S N D) {C : Finset ℕ}
    (hu : u.regular N t C) (hv : v.regular N t C)
    {Z : Slots n m → ℤ} (hz : ∀ i, (Z i:ZMod q) ≠ 0) (j : Occurrence u v q) :
    (rowMod (bothRows u v q (fun i => (Z i:SqRing q))) j).valid := by
  rw [rowMod,both_map]
  simp only [Function.comp_def,map_intCast]
  cases j with
  | inl i => exact Assignment.rows_valid B hu hz i.property
  | inr i => exact Assignment.rows_valid B hv hz i.property

end
end Inverse47

-- PivotAssembly
/-!
Group the integral divisibility tests of both histories by prime, including all repeated occurrences.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {S : Finset ℤ} {n m q : ℕ} (u v : Assignment S n m)
    (Z : Slots n m → ℤ) (x y : ℤ)

def actualRows (q : ℕ) := bothRows u v q (fun i => (Z i:SqRing q))

lemma row_at_actual (j : Occurrence u v q) :
    (actualRows u v Z q j).atXY x y =
      (((bothRows u v q Z j).atXY x y:ℤ):SqRing q) := by
  have hm := Row.map_at (Int.castRingHom (SqRing q)) (bothRows u v q Z j) x y
  rw [both_map] at hm
  exact hm.symm

lemma rows_test_iff (q : ℕ) [Fact q.Prime] :
    rowTest (actualRows u v Z q) x y ↔
      ∀ i : Occurrence u v q, once q ((bothRows u v q Z i).atXY x y) := by
  simp only [rowTest,row_at_actual,once,map_intCast]

def pivotAt (q : ℕ) :=
  if h : q.Prime then
    letI := Fact.mk h
    rowTest (actualRows u v Z q) x y
  else False

lemma pivotAt_iff {q : ℕ} (hq : q.Prime) :
    pivotAt u v Z x y q ↔ ∀ i : Occurrence u v q, once q ((bothRows u v q Z i).atXY x y) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [pivotAt,dite_eq_left hq]
  exact rows_test_iff _ _ _ _ _ _

lemma pivot_assembly (hp : primeList (pivotSet u v)) :
    (∀ q ∈ pivotSet u v, pivotAt u v Z x y q) ↔
      pivotTests u.freq u.parts (u.leaf Z) x y ∧ pivotTests v.freq v.parts (v.leaf Z) x y := by
  have ht : (∀ q ∈ pivotSet u v, pivotAt u v Z x y q) ↔
      (∀ q ∈ pivotSet u v, ∀ j, once q ((bothRows u v q Z j).atXY x y)) := by
    exact forall_congr' fun q => forall_congr' fun h => pivotAt_iff _ _ _ _ _ (hp _ h)
  rw [ht]
  constructor
  · intro h
    constructor
    · intro i q hq
      exact h q (mem_union_left _ ((u.has_occurrence q).mpr ⟨i,hq⟩)) (.inl ⟨i,hq⟩)
    · intro i q hq
      exact h q (mem_union_right _ ((v.has_occurrence q).mpr ⟨i,hq⟩)) (.inr ⟨i,hq⟩)
  · rintro ⟨h,h'⟩ q _ j
    cases j with
    | inl i => exact h _ _ i.property
    | inr i => exact h' _ _ i.property

end
end Inverse47

-- PairLift
/-!
Replace the compensation factor at one prime in a pair of genuine histories. The only randomness in this estimate is the labelled bulk sample.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {S : Finset ℤ} {n m t q N M : ℕ} {D : ℝ} {C : Finset ℕ}
    {u v : Assignment S n m} {α : Type*} [Fintype α] {y : ℤ}

lemma pivotSet_prime (hu : u.regular N t C) (hv : v.regular N t C) :
    primeList (pivotSet u v) := by
  intro q hq
  rcases mem_union.mp hq with hq|hq
  · exact (hu.1.pivots_ok hq).1
  · exact (hv.1.pivots_ok hq).1

def phaseMass (u v : Assignment S n m) (y : ℤ) (Z : Slots n m → ℤ) (q : ℕ) :=
  if h : q.Prime then
    letI := Fact.mk h
    liftFactor (actualRows u v Z q) y
  else 0

def symbolicMass (u v : Assignment S n m) (q : ℕ) :=
  flag (Aligned (symRows u v q))

def allowance (u v : Assignment S n m) (M q : ℕ) :=
  pivotBudget q (Fintype.card (Occurrence u v q)) (Fintype.card (Slots n m)) (2^n*m) M

lemma phaseMass_le (B : FreqBudget S N D) (hu : u.regular N t C) (hv : v.regular N t C)
    (hq : q ∈ pivotSet u v) (hy : (y:ZMod q) ≠ 0)
    {Z : Slots n m → ℤ} (hz : ∀ i, (Z i:ZMod q) ≠ 0) :
    |phaseMass u v y Z q| ≤ 1 := by
  have hp := pivotSet_prime hu hv _ hq
  have : Fact q.Prime := ⟨hp⟩
  have : Nonempty (Occurrence u v q) := (occurs_iff _ _).mp hq
  rw [phaseMass,dite_eq_left hp,abs_of_nonneg (liftFactor_nn _ _)]
  exact lift_le (both_valid u v B hu hv hz) (by rw [map_intCast];exact hy)

lemma phaseMass_avg (B : FreqBudget S N D) (hu : u.regular N t C) (hv : v.regular N t C)
    (hq : q ∈ pivotSet u v) (hy : (y:ZMod q) ≠ 0)
    (μ : Slots n m → Law α) (hm : 0 < M) (hμ : ∀ i a, (μ i).wt a ≤ (M:ℝ)⁻¹)
    (b : α → ℤ) (hb : ∀ a, (b a:ZMod q) ≠ 0)
    (hinj : Function.Injective (fun a => (b a:ZMod q))) :
    (Law.pi μ).avg (fun x => |phaseMass u v y (b ∘ x) q - symbolicMass u v q|) ≤
      allowance u v M q := by
  have hp := pivotSet_prime hu hv _ hq
  have : Fact q.Prime := ⟨hp⟩
  have : Nonempty (Occurrence u v q) := (occurs_iff _ _).mp hq
  simp only [phaseMass,dite_eq_left hp]
  exact pivot_relative μ hm hμ (fun _ a => (b a:ZMod q)) (fun _ => hinj) (sym_degree u v)
    (y:=(y:SqRing q)) (by rw [map_intCast];exact hy)
    (fun x => actualRows u v (b ∘ x) q)
    (fun x => both_valid u v B hu hv (Z:=b ∘ x) (fun _ => hb _))
    (fun x => rows_specialize u v (b ∘ x))

end
end Inverse47

-- PivotReplacement
/-!
A signed average over independent labelled bulk variables can replace the entire compensation-prime product by the polynomial indicator at a controlled cost.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {S : Finset ℤ} {n m t q N M : ℕ} {D : ℝ} {C : Finset ℕ}
    {u v : Assignment S n m} {α : Type} [Fintype α] {y : ℤ}

def pivotRatio (u v : Assignment S n m) (y : ℤ) (Z : Slots n m → ℤ) :=
  ∏ q ∈ pivotSet u v, phaseMass u v y Z q

def pivotSymbol (u v : Assignment S n m) :=
  ∏ q ∈ pivotSet u v, symbolicMass u v q

lemma pivotSymbol_bound (u v : Assignment S n m) : |pivotSymbol u v| ≤ 1 :=
  prod_abs_contract _ _ fun _ _ => by
    rw [symbolicMass,abs_of_nonneg (flag_nn _)]
    exact flag_le _

lemma pivotRatio_bound (B : FreqBudget S N D) (hu : u.regular N t C) (hv : v.regular N t C)
    (hy : inputNZ (pivotSet u v) y) {Z : Slots n m → ℤ} (hz : bulkNZ (pivotSet u v) Z) :
    |pivotRatio u v y Z| ≤ 1 :=
  prod_abs_contract _ _ fun _ hq => phaseMass_le B hu hv hq (hy _ hq) (hz _ hq)

lemma pivot_change (B : FreqBudget S N D) (hu : u.regular N t C) (hv : v.regular N t C)
    (hy : inputNZ (pivotSet u v) y)
    (μ : Slots n m → Law α) (hm : 0 < M) (hμ : ∀ i a, (μ i).wt a ≤ (M:ℝ)⁻¹)
    (b : α → ℤ) (hb : bulkNZ (pivotSet u v) b)
    (hinj : ∀ q ∈ pivotSet u v, Function.Injective (fun a => (b a:ZMod q))) :
    (Law.pi μ).avg (fun x => |pivotRatio u v y (b ∘ x) - pivotSymbol u v|) ≤
      ∑ q ∈ pivotSet u v, allowance u v M q := by
  refine (Law.pi μ).avg_prod_replace _ (fun q x => phaseMass u v y (b ∘ x) q)
    (symbolicMass u v) (allowance u v M) ?_ ?_ ?_
  · intro q hq x
    exact phaseMass_le B hu hv hq (hy _ hq) (fun i => hb _ hq (x i))
  · intro q _
    rw [symbolicMass,abs_of_nonneg (flag_nn _)]
    exact flag_le _
  · exact fun q hq => phaseMass_avg B hu hv hq (hy _ hq) μ hm hμ b (hb _ hq) (hinj _ hq)

theorem pivot_replacement (B : FreqBudget S N D) (hu : u.regular N t C)
    (hv : v.regular N t C) (hy : inputNZ (pivotSet u v) y)
    (μ : Slots n m → Law α) (hm : 0 < M) (hμ : ∀ i a, (μ i).wt a ≤ (M:ℝ)⁻¹)
    (b : α → ℤ) (hb : bulkNZ (pivotSet u v) b)
    (hinj : ∀ q ∈ pivotSet u v, Function.Injective (fun a => (b a:ZMod q)))
    (f : (Slots n m → α) → ℂ) {W : ℝ} (hw : 0 ≤ W) (hf : ∀ x, ‖f x‖ ≤ W) :
    ‖(Law.pi μ).integral (fun x => (pivotRatio u v y (b ∘ x):ℂ) * f x) -
      (pivotSymbol u v:ℂ)*(Law.pi μ).integral f‖ ≤
      W * ∑ q ∈ pivotSet u v, allowance u v M q :=
  (Law.pi μ).integral_replace f _ hw hf (pivot_change B hu hv hy μ hm hμ b hb hinj)

end
end Inverse47

-- PivotGrid
/-!
The Chinese remainder coordinates at prime squares contribute precisely the reciprocal of the distinct-prime product times the normalized ratio.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {S : Finset ℤ} {n m : ℕ}
    (u v : Assignment S n m) (y : ℤ) (Z : Slots n m → ℤ)

abbrev PivotSample (P : Finset ℕ) := ∀ p : P, SqRing p.val

def testsAt (x : PivotSample (pivotSet u v)) :=
  ∀ p : pivotSet u v, ∀ i, once p.val
    ((bothRows u v p.val Z i).atXY (x p).val y)

lemma once_reduce {q : ℕ} [Fact q.Prime] (x : SqRing q) (r : Row ℤ) :
    once q (r.atXY x.val y) ↔
      squareReduction q ((r.map (Int.castRingHom (SqRing q))).atXY x y) = 0 ∧
        (r.map (Int.castRingHom (SqRing q))).atXY x y ≠ 0 := by
  have he : (r.map (Int.castRingHom (SqRing q))).atXY x y =
      ((r.atXY x.val y : ℤ):SqRing q) := by
    have hm := Row.map_at (Int.castRingHom (SqRing q)) r x.val y
    simpa only [Int.coe_castRingHom,Int.cast_natCast,ZMod.natCast_zmod_val] using hm.symm
  rw [he,map_intCast,once]

lemma testsAt_eq [∀ p : pivotSet u v, Fact p.val.Prime] (x : PivotSample (pivotSet u v)) :
    flag (testsAt u v y Z x) =
    ∏ p : pivotSet u v, flag (rowTest (actualRows u v Z p.val) (x p) y) := by
  have he : testsAt u v y Z x ↔ ∀ p, rowTest (actualRows u v Z p.val) (x p) y := by
    refine forall_congr' fun p => forall_congr' fun i => ?_
    rw [once_reduce,both_map]
    rfl
  simp only [he,flag,Fintype.prod_ite_zero,prod_const_one]

lemma pivot_grid [∀ p : pivotSet u v, Fact p.val.Prime] :
    (massOf (pivotSet u v):ℝ) * uavg (fun x => flag (testsAt u v y Z x)) =
      pivotRatio u v y Z := by
  let g (p : pivotSet u v) (a : SqRing p.val) :=
    flag (rowTest (actualRows u v Z p.val) a y)
  have h : uavg (fun x => flag (testsAt u v y Z x)) =
      ∏ p : pivotSet u v, uavg (g p) := by
    simp_rw [testsAt_eq]
    exact uavg_pi g
  rw [h,massOf,Nat.cast_prod,←prod_attach,pivotRatio,←prod_attach _ (phaseMass u v y Z)]
  change (∏ p : pivotSet u v, (p.val:ℝ)) * _ = _
  rw [←prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  rw [phaseMass,dite_eq_left (Fact.out : p.val.Prime)]
  rfl

lemma testsAt_cast (hp : primeList (pivotSet u v)) (x : ℤ) :
    testsAt u v y Z (fun p => (x:SqRing p.val)) ↔
      pivotTests u.freq u.parts (u.leaf Z) x y ∧ pivotTests v.freq v.parts (v.leaf Z) x y := by
  have : ∀ p : pivotSet u v, Fact p.val.Prime := fun p => ⟨hp _ p.property⟩
  rw [←pivot_assembly u v Z x y hp]
  have ht : testsAt u v y Z (fun p => (x:SqRing p.val)) ↔
      ∀ p : pivotSet u v, rowTest (actualRows u v Z p.val) x y := by
    refine forall_congr' fun p => forall_congr' fun i => ?_
    rw [once_reduce,both_map];rfl
  rw [ht]
  constructor
  · intro h q hq
    rw [pivotAt,dite_eq_left (hp _ hq)]
    exact h ⟨q,hq⟩
  · intro h p
    have hu := h p.val p.property
    rw [pivotAt,dite_eq_left (hp _ p.property)] at hu
    exact hu

variable {t N M : ℕ} {D : ℝ} {C : Finset ℕ} {α : Type} [Fintype α]

theorem pivot_uniform_replacement [∀ p : pivotSet u v, Fact p.val.Prime]
    (B : FreqBudget S N D) (hu : u.regular N t C)
    (hv : v.regular N t C) (hy : inputNZ (pivotSet u v) y)
    (μ : Slots n m → Law α) (hm : 0 < M) (hμ : ∀ i a, (μ i).wt a ≤ (M:ℝ)⁻¹)
    (b : α → ℤ) (hb : bulkNZ (pivotSet u v) b)
    (hinj : ∀ q ∈ pivotSet u v, Function.Injective (fun a => (b a:ZMod q)))
    (f : (Slots n m → α) → ℂ) {W : ℝ} (hw : 0 ≤ W) (hf : ∀ x, ‖f x‖ ≤ W) :
    ‖(Law.pi μ).integral (fun x =>
      (((massOf (pivotSet u v):ℝ) *
        uavg (fun z => flag (testsAt u v y (b ∘ x) z)):ℝ):ℂ) * f x) -
      (pivotSymbol u v:ℂ)*(Law.pi μ).integral f‖ ≤
      W * ∑ q ∈ pivotSet u v, allowance u v M q := by
  simp only [pivot_grid]
  exact pivot_replacement B hu hv hy μ hm hμ b hb hinj f hw hf

end
end Inverse47

-- ViewSample
/-!
Represent the Fourier product on integral data by a separated family of views of the labelled bulk samples.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {S : Finset ℤ} {N t n m : ℕ} {C P : Finset ℕ}
    {x y : ℤ} {D : ℝ} {A : MasksFamily} {a : SplitTree n} {s : FrequencyTree S n}

def treeFrame (s : FrequencyTree S n) (a : SplitTree n) (C : Finset ℕ) (x y : ℤ) :=
  frame (frequencyRoot n s).val C (observers S n s a) x y

lemma tree_spread (ha : Arranged N t n C a) (hp : dormant n a = P) :
    Spread P t (treeFrame s a C x y) := by
  rw [←hp]
  exact (ha.detects s).spread _ _ _

def toSample {I : Type} (P : Finset ℕ) (B : I → ℤ) : PrimeSample P I :=
  fun q => leafUnits B q.val

lemma view_sample [∀ p : P, Fact (Nat.Prime p.val)]
    (B : FreqBudget S N D) (ha : Arranged N t n C a) (hp : dormant n a = P)
    (hx : inputNZ P x) (hy : inputNZ P y)
    {Z : Slots n m → ℤ} (hz : bulkNZ P Z) :
    viewProd A n s a C x y (bulkBlockProduct Z) =
      spectator A (treeFrame s a C x y) (toSample P Z) := by
  rw [viewProd,hp,←prod_attach,spectator]
  refine prod_congr rfl ?_
  intro q _
  have hs : q.val ∈ C := ha.dormant_sub (hp.symm ▸ q.property)
  have h₁ := ha.primes
  have hu := root_nz B (h₁.2 _ hs) (frequencyRoot n s)
  rw [LocalView.sample,toSample,leafUnits_blocks (hz _ q.property)]
  exact (frame_value (A:=A) (observers S n s a) h₁.1 hu (hx _ q.property)
    (hy _ q.property) (bulkBlockProduct Z)).symm

lemma avg_unequal [∀ p : P, Fact (Nat.Prime p.val)]
    {T : Finset ℕ} {c : ℝ} (h : Masks T A) (hq : ∀ q ∈ P, Calm A c q)
    (hc : 0 ≤ c) (hc' : 40*c ≤ 1) (hm : 0 < m)
    {a' : SplitTree n} {s' : FrequencyTree S n}
    (ha : Arranged N t n C a) (hp : dormant n a = P)
    (ha' : Arranged N t n C a') (hp' : dormant n a' = P)
    {π : Equiv.Perm (Slots n m)} (hπ : ¬Straight π) :
    ‖averagePair P A (treeFrame s a C x y) (treeFrame s' a' C x y) π‖ ≤ 32^P.card*(40*c)^t :=
  spectator_gain h hq hc hc' (tree_spread ha hp) (tree_spread ha' hp') hm hπ

end
end Inverse47

-- ArithmeticRead
/-!
Separate a history into its frequency test, its compensation-prime tests, and the evaluation of its spectator function on the labelled residue sample.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
namespace Assignment

variable {S : Finset ℤ} {n m Q N t R V : ℕ} {D : ℝ} {C T P : Finset ℕ}
    {u : Assignment S n m} {x y : ℤ} {Z : Slots n m → ℤ} {A : MasksFamily}

def term (u : Assignment S n m) (V : ℕ) (A : MasksFamily) (C : Finset ℕ)
    (x y : ℤ) (Z : Slots n m → ℤ) :=
  if ProperTree S V n u.freq u.parts C (u.leaf Z) x y then
    viewProd A n u.freq u.parts C x y (u.leaf Z) else 0

def freqPass (u : Assignment S n m) (V : ℕ) (x y : ℤ) (z : Slots n m → (ZMod Q)ˣ) :=
  testTree Q S V n u.freq (profiles n u.parts) x y (blocks n m (z ∘ u.relabel))

def pivotPass (u : Assignment S n m) (x y : ℤ) (Z : Slots n m → ℤ) :=
  pivotTests u.freq u.parts (u.leaf Z) x y

def activeFrame (u : Assignment S n m) (C : Finset ℕ) (x y : ℤ) :=
  treeFrame u.freq u.parts C x y

def probe [∀ p : P, Fact p.val.Prime] (u : Assignment S n m) (A : MasksFamily)
    (C : Finset ℕ) (x y : ℤ) (z : PrimeSample P (Slots n m)) :=
  spectator A (u.activeFrame C x y) (fun p => z p ∘ u.relabel : PrimeSample P (Slots n m))

lemma probe_eq [∀ p : P, Fact p.val.Prime] (B : FreqBudget S N D) (hu : u.regular N t C)
    (hP : dormant n u.parts = P) (hx : inputNZ P x) (hy : inputNZ P y) (hz : bulkNZ P Z) :
    viewProd A n u.freq u.parts C x y (u.leaf Z) =
      u.probe A C x y (toSample P Z) := by
  exact view_sample B hu.1 hP hx hy (hz.restrict u.relabel)

lemma unpack [NeZero Q] [∀ p : P, Fact p.val.Prime] (B : FreqBudget S N D) (h : Masks T A)
    (hu : u.regular N t C) (hP : dormant n u.parts = P) (hw : Wide Q N)
    (hm : LeafOK S (C ∪ pivots n u.parts) (u.leaf Z)) (hc : ClearPair C (u.leaf Z) x y)
    (hd : historyFrequencyProduct S n u.freq ∣ R) (hp : R^(n+1) ∣ Q) (hz : bulkNZ P Z)
    {z : Slots n m → (ZMod Q)ˣ} (he : ∀ i, (Z i:ZMod Q) = ↑(z i)) :
    u.term V A C x y Z =
      (flag (u.freqPass V x y z):ℂ) * (flag (u.pivotPass x y Z):ℂ) *
        u.probe A C x y (toSample P Z) := by
  have hsub : P ⊆ C := hP ▸ hu.1.dormant_sub
  have h₁ : Realizes (blocks n m (z ∘ u.relabel)) (u.leaf Z) :=
    realizes_blocks (Z:=Z ∘ u.relabel) (fun i => he (u.relabel i))
  rw [term,support_view B h hu.1 hu.2 hw hm hc hd hp h₁,probe_eq B hu hP
    (hc.left.small.mono hsub) (hc.right.small.mono hsub) hz,←Complex.ofReal_mul,←flag_and]
  split
  next ht => rw [flag,ite_eq_left (show u.freqPass V x y z ∧ u.pivotPass x y Z from ht),Complex.ofReal_one,one_mul]
  next ht => rw [flag,ite_eq_right (show ¬(u.freqPass V x y z ∧ u.pivotPass x y Z) from ht),Complex.ofReal_zero,zero_mul]

end Assignment

end
end Inverse47

-- RelabelMean
/-!
Normalize a pair of assignments by making the first labelling the identity. The relative permutation controls the spectator saving.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate
variable {S : Finset ℤ} {n m N t Q V : ℕ} {T P C : Finset ℕ}
    {u v : Assignment S n m} {x y : ℤ} {A : MasksFamily} {D c : ℝ}

def relative (u v : Assignment S n m) := v.relabel.trans u.relabel.symm

lemma relative_eq (u v : Assignment S n m) (a : Slots n m) :
    u.relabel (relative u v a) = v.relabel a := u.relabel.apply_symm_apply _

lemma uavg_perm {α K : Type*} [Fintype α] [Semifield K] (e : Equiv.Perm α) (f : α → K) :
    uavg (fun x => f (e x)) = uavg f := by rw [uavg,uavg,Equiv.sum_comp]

lemma uavg_transfer {α β : Type*} [Fintype α] [Fintype β] {K : Type*} [Semifield K]
    (e : α ≃ β) {f : α → K} {g : β → K} (h : ∀ x, f x = g (e x)) :
    uavg f = uavg g := by
  rw [uavg,uavg,Fintype.card_congr e,Fintype.sum_equiv e f g h]

variable [∀ p : P, Fact p.val.Prime]

def along (P : Finset ℕ) (u : Assignment S n m) :
    Equiv.Perm (PrimeSample P (Slots n m)) :=
  Equiv.piCongrRight fun p : P => samplePerm (G:=(ZMod p.val)ˣ) u.relabel

def crossProbe (u v : Assignment S n m) (A : MasksFamily) (C : Finset ℕ) (x y : ℤ)
    (z : PrimeSample P (Slots n m)) :=
  u.probe A C x y z * conj (v.probe A C x y z)

lemma crossProbe_avg :
    uavg (crossProbe (P:=P) u v A C x y) =
      averagePair P A (u.activeFrame C x y) (v.activeFrame C x y) (relative u v) := by
  let g (z : PrimeSample P (Slots n m)) :=
    spectator A (u.activeFrame C x y) z *
      conj (spectator A (v.activeFrame C x y)
        (fun p => z p ∘ relative u v : PrimeSample P (Slots n m)))
  have he (z : PrimeSample P (Slots n m)) :
      crossProbe u v A C x y z = g (along P u z) := by
    have h : (fun p => along P u z p ∘ relative u v : PrimeSample P (Slots n m)) =
        (fun p => z p ∘ v.relabel : PrimeSample P (Slots n m)) := by
      funext p i
      change z p (u.relabel (relative u v i)) = z p (v.relabel i)
      rw [relative_eq]
    unfold g
    rw [h];rfl
  have hs := Fintype.sum_equiv (along P u) (crossProbe u v A C x y) g he
  unfold averagePair uavg
  simp only [Fintype.card_eq_nat_card,finite_univ_canonical] at hs ⊢
  exact congrArg (_ * ·) hs

theorem crossProbe_small (h : Masks T A) (hq : ∀ q ∈ P, Calm A c q)
    (hu : u.regular N t C) (hv : v.regular N t C) (hu' : dormant n u.parts = P)
    (hv' : dormant n v.parts = P) (hm : 0 < m) :
    ‖uavg (crossProbe (P:=P) u v A C x y)‖ ≤ 32^P.card := by
  rw [crossProbe_avg]
  exact spectator_small h hq (tree_spread hu.1 hu') (tree_spread hv.1 hv') hm _

theorem crossProbe_gain (h : Masks T A) (hq : ∀ q ∈ P, Calm A c q)
    (hc : 0 ≤ c) (hc' : 40*c ≤ 1)
    (hu : u.regular N t C) (hv : v.regular N t C) (hu' : dormant n u.parts = P)
    (hv' : dormant n v.parts = P) (hm : 0 < m) (hr : ¬Straight (relative u v)) :
    ‖uavg (crossProbe (P:=P) u v A C x y)‖ ≤ 32^P.card * (40*c)^t := by
  rw [crossProbe_avg]
  exact spectator_gain h hq hc hc' (tree_spread hu.1 hu') (tree_spread hv.1 hv') hm hr

end
end Inverse47

-- MeanCRT
/-!
The uniform average of a periodic test on the large input is the product of the four normalized means.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {Q : ℕ} {B P E : Finset ℕ}
    [NeZero Q] [∀ p : B, Fact p.val.Prime] [NeZero (massOf P)]
    [∀ p : E, Fact p.val.Prime] [NeZero (totalMod Q B P E)]

def fourPart (F : ZMod Q → ℝ) (L : PivotSample B → ℝ)
    (H : ZMod (massOf P) → ℂ) (G : PrimeResidues E → ℝ) (x : JointResidues Q B P E) : ℂ :=
  ((F x.1.1 * L x.1.2:ℝ):ℂ) * (H x.2.1 * G x.2.2)

def periodicFour (h : CRTok Q B P E) (F : ZMod Q → ℝ) (L : PivotSample B → ℝ)
    (H : ZMod (massOf P) → ℂ) (G : PrimeResidues E → ℝ) (x : ZMod (totalMod Q B P E)) :=
  fourPart F L H G (h.crt x)

omit [NeZero Q] [∀ p : B, Fact p.val.Prime] [NeZero (massOf P)]
    [NeZero (totalMod Q B P E)] in
lemma periodicFour_cast (h : CRTok Q B P E) (F : ZMod Q → ℝ) (L : PivotSample B → ℝ)
    (H : ZMod (massOf P) → ℂ) (G : PrimeResidues E → ℝ) (x : ℤ) :
    periodicFour h F L H G x =
      (F x:ℂ)*L (fun p => (x:SqRing p.val))*H x*G (fun p => (x:ZMod p.val)) := by
  rw [periodicFour,h.crt_int,fourPart,Complex.ofReal_mul]
  simp only [mul_assoc]

lemma periodicFour_avg (h : CRTok Q B P E) (F : ZMod Q → ℝ) (L : PivotSample B → ℝ)
    (H : ZMod (massOf P) → ℂ) (G : PrimeResidues E → ℝ) :
    uavg (periodicFour h F L H G) =
      ((uavg F:ℝ):ℂ) * ((uavg L:ℝ):ℂ) * uavg H * ((uavg G:ℝ):ℂ) := by
  have ht : uavg (periodicFour h F L H G) = uavg (fourPart F L H G) :=
    uavg_transfer h.crt.toEquiv (fun _ => rfl)
  have hh := uavg_mul_sep
    (fun x : ZMod Q × PivotSample B => ((F x.1 * L x.2:ℝ):ℂ))
    (fun x : ZMod (massOf P) × PrimeResidues E => H x.1 * G x.2)
  refine ht.trans (hh.trans ?_)
  rw [uavg_ofReal,uavg_mul_sep F L,Complex.ofReal_mul,
    uavg_mul_sep H (fun p => (G p:ℂ)),uavg_ofReal,mul_assoc _ (uavg H)]

end
end Inverse47

-- FreqPairMean
/-!
The frequency factor descends to the large residue class. Histories with the same labelling satisfy the joint charge bound after relabelling the unit samples.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {S : Finset ℤ} {n m Q N R V : ℕ} {D : ℝ} [NeZero Q]
  {u v : Assignment S n m} {x x' y : ℤ} {z : Slots n m → (ZMod Q)ˣ}

omit [NeZero Q] in
lemma Assignment.freqPass_congr (B : FreqBudget S N D)
    (hd : historyFrequencyProduct S n u.freq ∣ R) (hp : R^(n+1) ∣ Q)
    (hx : (x:ZMod Q) = x') :
    u.freqPass V x y z ↔ u.freqPass V x' y z := by
  exact test_congr B hd _ (Precise.start hp ((ZMod.intCast_eq_intCast_iff ..).mp hx))
    (Precise.start hp (Int.ModEq.refl _)) _

def freqPair (u v : Assignment S n m) (V : ℕ) (x : ZMod Q) (y : ℤ)
    (z : Slots n m → (ZMod Q)ˣ) :=
  flag (u.freqPass V x.val y z ∧ v.freqPass V x.val y z)

lemma freqPair_int (B : FreqBudget S N D)
    (hu : historyFrequencyProduct S n u.freq ∣ R) (hv : historyFrequencyProduct S n v.freq ∣ R)
    (hp : R^(n+1) ∣ Q) :
    freqPair u v V (x:ZMod Q) y z = flag (u.freqPass V x y z ∧ v.freqPass V x y z) := by
  have ht : ((((x:ZMod Q).val:ℕ):ℤ):ZMod Q) = x := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [freqPair,Assignment.freqPass_congr (z:=z) B hu hp ht,
    Assignment.freqPass_congr (z:=z) B hv hp ht]

lemma freqPair_charge (B : FreqBudget S N D) (hm : 0 < m)
    (h : u.relabel = v.relabel) (x : ZMod Q) (y : ℤ) :
    uavg (freqPair u v V x y) ≤ freqCharge S D V n u.freq v.freq := by
  let f : (Slots n m → (ZMod Q)ˣ) → ℝ := fun z =>
    flag (testTree Q S V n u.freq (profiles n u.parts) x.val y (blocks n m z) ∧
      testTree Q S V n v.freq (profiles n v.parts) x.val y (blocks n m z))
  have he : freqPair u v V x y = fun z => f (samplePerm u.relabel z) := by
    funext z
    unfold freqPair Assignment.freqPass
    rw [h]
    rfl
  rw [he,uavg_perm]
  exact block_joint B hm _ _ _ _ _ _

end
end Inverse47

-- ProbeCongr
/-!
The inactive-prime product depends only on the first input modulo the product of the inactive primes.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {S : Finset ℤ} {n m : ℕ} {P C : Finset ℕ} {A : MasksFamily} {x x' y : ℤ}
  {u v : Assignment S n m}

lemma iz_congr {q : ℕ} (h : (x:ZMod q) = x') : iz x q = iz x' q := by
  rw [iz,iz,h]

lemma cast_mod_lower {q d : ℕ} (hd : q ∣ d) (h : (x:ZMod d) = x') :
    (x:ZMod q) = x' := by
  simpa only [map_intCast] using congrArg (ZMod.castHom hd (ZMod q)) h

lemma inputNZ_congr (h : (x:ZMod (massOf P)) = x') : inputNZ P x ↔ inputNZ P x' := by
  unfold inputNZ
  exact forall_congr' fun q => forall_congr' fun hq =>
    not_congr (congrArg (· = 0) (cast_mod_lower (massOf_dvd hq) h) |> eq_iff_iff.mp)

lemma frame_congr {q : ℕ} (h : (x:ZMod q) = x') :
    u.activeFrame C x y q = u.activeFrame C x' y q := by
  simp only [Assignment.activeFrame,treeFrame,frame,atInputs,anchor,iz_congr h]

variable [∀ p : P, Fact p.val.Prime]

lemma probe_congr (h : (x:ZMod (massOf P)) = x') (z : PrimeSample P (Slots n m)) :
    u.probe A C x y z = u.probe A C x' y z := by
  unfold Assignment.probe spectator
  refine prod_congr rfl fun p _ => ?_
  rw [frame_congr (cast_mod_lower (massOf_dvd p.property) h)]

def spectatorPart (u v : Assignment S n m) (A : MasksFamily) (C : Finset ℕ) (y : ℤ)
    (x : ZMod (massOf P)) (z : PrimeSample P (Slots n m)) :=
  (flag (inputNZ P x.val):ℂ) * crossProbe u v A C x.val y z

lemma spectatorPart_int [NeZero (massOf P)] (z : PrimeSample P (Slots n m)) :
    spectatorPart u v A C y (x:ZMod (massOf P)) z =
      (flag (inputNZ P x):ℂ) * crossProbe u v A C x y z := by
  have h : ((((x:ZMod (massOf P)).val:ℕ):ℤ):ZMod (massOf P)) = x := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [spectatorPart,inputNZ_congr h,crossProbe,crossProbe,probe_congr h,probe_congr h]

end
end Inverse47

-- ArithmeticPair
/-!
Factor the signed product of two integral histories into the three families of residue tests, with precisely one variable per distinct compensation prime.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {S : Finset ℤ} {n m Q N t R V : ℕ} {D : ℝ} {C T P : Finset ℕ}
    {u v : Assignment S n m} {x y : ℤ} {Z : Slots n m → ℤ} {A : MasksFamily}

structure Compatible (N t : ℕ) (C P : Finset ℕ) (u v : Assignment S n m) : Prop where
  one : u.regular N t C
  two : v.regular N t C
  fst : dormant n u.parts = P
  snd : dormant n v.parts = P

lemma Compatible.inside (h : Compatible N t C P u v) : P ⊆ C :=
  h.fst ▸ h.one.1.dormant_sub

lemma Compatible.prime (h : Compatible N t C P u v) : primeList P :=
  h.one.1.primes.1.mono h.inside

lemma join_markers (P₁ P₂ Q₁ Q₂ : Prop) (a b : ℂ) :
    ((flag P₁:ℂ)*flag Q₁*a)*conj ((flag P₂:ℂ)*flag Q₂*b) =
      (flag (P₁ ∧ P₂):ℂ)*flag (Q₁ ∧ Q₂)*(a * conj b) := by
  rw [map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,flag_and,flag_and,
    Complex.ofReal_mul,Complex.ofReal_mul]
  ring

def pairTerm (u v : Assignment S n m) (V : ℕ) (A : MasksFamily) (C : Finset ℕ)
    (x y : ℤ) (Z : Slots n m → ℤ) :=
  u.term V A C x y Z * conj (v.term V A C x y Z)

variable [NeZero Q] [∀ p : P, Fact p.val.Prime] [NeZero (massOf P)]

def jointPart (u v : Assignment S n m) (V : ℕ) (A : MasksFamily) (C : Finset ℕ) (y : ℤ)
    (Z : Slots n m → ℤ) (z : Slots n m → (ZMod Q)ˣ)
    (samp : PrimeSample P (Slots n m)) (xf : ZMod Q)
    (xb : PivotSample (pivotSet u v)) (xp : ZMod (massOf P)) :=
  (freqPair u v V xf y z:ℂ) * flag (testsAt u v y Z xb) *
    spectatorPart u v A C y xp samp

theorem arithmetic_pair (B : FreqBudget S N D) (h : Masks T A)
    (ha : Compatible N t C P u v) (hw : Wide Q N)
    (hu : LeafOK S (C ∪ pivots n u.parts) (u.leaf Z))
    (hv : LeafOK S (C ∪ pivots n v.parts) (v.leaf Z))
    (cu : ClearPair C (u.leaf Z) x y) (cv : ClearPair C (v.leaf Z) x y)
    (du : historyFrequencyProduct S n u.freq ∣ R) (dv : historyFrequencyProduct S n v.freq ∣ R)
    (hp : R^(n+1) ∣ Q) (hz : bulkNZ P Z)
    {z : Slots n m → (ZMod Q)ˣ} (he : ∀ i, (Z i:ZMod Q) = ↑(z i)) :
    pairTerm u v V A C x y Z = jointPart u v V A C y Z z (toSample P Z)
      x (fun p => (x:SqRing p.val)) x := by
  have hP := pivotSet_prime ha.one ha.two
  have hx : flag (inputNZ P x) = 1 := ite_eq_left (cu.left.small.mono ha.inside)
  rw [pairTerm,Assignment.unpack B h ha.one ha.fst hw hu cu du hp hz he,
    Assignment.unpack B h ha.two ha.snd hw hv cv dv hp hz he,join_markers,jointPart,
    freqPair_int B du dv hp,spectatorPart_int,hx,Complex.ofReal_one,one_mul,testsAt_cast _ _ _ _ hP]
  rfl

end
end Inverse47

-- ArithmeticMean
/-!
The complete periodic factor for two histories. Its normalized mean splits off the compensation probability and both active and inactive prime averages.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {S : Finset ℤ} {n m Q N t R V : ℕ} {D : ℝ} {C T P E G : Finset ℕ}
    {u v : Assignment S n m} {x y : ℤ} {Z : Slots n m → ℤ} {A : MasksFamily}
    [NeZero Q] [∀ p : P, Fact p.val.Prime] [NeZero (massOf P)] [∀ p : E, Fact p.val.Prime]

def periodicPair (V : ℕ) (A : MasksFamily) (C G : Finset ℕ)
    (u v : Assignment S n m) (y : ℤ) (Z : Slots n m → ℤ)
    (z : Slots n m → (ZMod Q)ˣ) (d : PrimeResidues E)
    (hcrt : CRTok Q (pivotSet u v) P E) :=
  periodicFour hcrt (fun a => freqPair u v V a y z)
    (fun b => flag (testsAt u v y Z b))
    (fun p => spectatorPart u v A C y p (toSample P Z)) (energyPart A G d)

lemma periodic_pair_cast (B : FreqBudget S N D) (h : Masks T A)
    (ha : Compatible N t C P u v) (hw : Wide Q N)
    (hu : LeafOK S (C ∪ pivots n u.parts) (u.leaf Z))
    (hv : LeafOK S (C ∪ pivots n v.parts) (v.leaf Z))
    (cu : ClearPair C (u.leaf Z) x y) (cv : ClearPair C (v.leaf Z) x y)
    (du : historyFrequencyProduct S n u.freq ∣ R) (dv : historyFrequencyProduct S n v.freq ∣ R)
    (hp : R^(n+1) ∣ Q) (hz : bulkNZ P Z)
    {z : Slots n m → (ZMod Q)ˣ} (he : ∀ i, (Z i:ZMod Q) = ↑(z i))
    (d : PrimeResidues E) (hcrt : CRTok Q (pivotSet u v) P E) :
    periodicPair V A C G u v y Z z d hcrt x =
      pairTerm u v V A C x y Z * energyPart A G d (fun p => (x:ZMod p.val)) := by
  rw [periodicPair,periodicFour_cast,arithmetic_pair B h ha hw hu hv cu cv du dv hp hz he]
  rfl

def averagedFreq (u v : Assignment S n m) (V : ℕ) (y : ℤ) (z : Slots n m → (ZMod Q)ˣ) :=
  uavg fun x => freqPair u v V x y z

def averagedSpectators (u v : Assignment S n m) (A : MasksFamily) (C : Finset ℕ) (y : ℤ)
    (z : PrimeSample P (Slots n m)) :=
  uavg fun x => spectatorPart u v A C y x z

variable [∀ p : pivotSet u v, Fact p.val.Prime]
    [NeZero (totalMod Q (pivotSet u v) P E)]

theorem arithmetic_mean (h : Masks T A)
    (z : Slots n m → (ZMod Q)ˣ) {d : PrimeResidues E} (hd : ∀ p, d p ≠ 0)
    (hcrt : CRTok Q (pivotSet u v) P E) :
    (massOf (pivotSet u v):ℂ) * uavg (periodicPair V A C G u v y Z z d hcrt) =
    (averagedFreq u v V y z:ℂ) * (pivotRatio u v y Z:ℂ) *
      averagedSpectators u v A C y (toSample P Z) * (meanPart A G E:ℂ) := by
  rw [periodicPair,periodicFour_avg,energyPart_avg h _ hd,←pivot_grid u v y Z,
    Complex.ofReal_mul,Complex.ofReal_natCast]
  unfold averagedFreq averagedSpectators
  ring

end
end Inverse47

