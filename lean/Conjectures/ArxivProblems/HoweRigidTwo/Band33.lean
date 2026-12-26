import Conjectures.ArxivProblems.HoweRigidTwo.Band32

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Adapted from Variants.Common in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace RigidTwo.Variants

open Filter SieveBridge SieveDyadic NeighbourProduct NeighbourFullNeighbours

set_option maxHeartbeats 2400000 in
theorem primeMass : BoxClosure.PrimeMass := by
  have hs : MinorCase.Supply := by
    intro d
    obtain ⟨κ, hκ, hk, hc⟩ := MinorAccuracy.accuracy d
    have he := MinorNetwork.energy
      (MinorTwoForms.step (MinorRowsClosure.rows d) (GramFinish.gram d))
    exact ⟨κ, hκ, hk, MinorModel.freq d, hc, MinorModel.small d he⟩
  have hm := MinorMoment.estimate (MinorCase.bound hs)
  have ht := MinorTarget.bound (MinorFixed.need (by decide) hm)
  have ha := MinorGoal.minor ht ⟨4000, rfl⟩ (by decide)
  have hb := GramClosure.reduce (SignedGoal.reduce MomentClosure.slot ha)
  have hc := ArcClosure.reduce (ArcConclusion.reduce (SignalClosure.reduce hb))
  have hd := MarkClosure.reduce (TagClosure.reduce (PairClosure.reduce hc))
  have he := FreezeClosure.exchange (MarginClosure.reduce (StairClosure.reduce hd))
  exact MassClosure.prime_mass (SlotClosure.supply TerminalClosure.terminal he)

set_option maxHeartbeats 2400000 in
theorem package (B : ℕ) :
    ∃ v j P : ℕ, B ≤ lo v ∧ 13 ≤ lo v ∧ Law.{0} v j P ∧
      Nonempty (SieveClosure.Package v j P) := by
  obtain ⟨c, hc, hp⟩ := primeMass
  obtain ⟨d₀, hd₀⟩ := BoxRate.small c hc
  have hn := NumberTests.numerical JointClosure.budget
  obtain ⟨d, ⟨K, hK⟩, hd⟩ := (hn.and_eventually (eventually_ge_atTop d₀)).exists
  obtain ⟨s₀, hs₀⟩ := hd₀ d hd K
  obtain ⟨s, ⟨params, hδ⟩, hm, hs⟩ :=
    (hK.and_eventually (hp.and (eventually_ge_atTop s₀))).exists
  have hs' : 100 ≤ s := by
    have := params.big
    have := params.wide
    omega
  obtain ⟨A, D, D₀, ε, hA, hD, hε, hw⟩ := hδ _ (BoxPrime.eta_pos hs' hc)
  obtain ⟨J, hJ, hmenu⟩ := CutoffMenu.exists_menu A D hε
  obtain ⟨t, hu⟩ := hw J hJ
  obtain ⟨menu, hmin, hrare⟩ := hmenu t
  obtain ⟨j, hj⟩ := hu menu hmin
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((SieveBridge.supply.{0} hD j).and (SieveBridgeCount.count.and (eventually_ge_atTop 13)))
  obtain ⟨m, hl, hr, ⟨v, hv, ⟨f⟩⟩, hmb⟩ :=
    (hm.and_eventually ((BoxPrime.eventual params hc (hs₀ s hs)).and
      (hj.and (eventually_ge_atTop (max M B))))).exists
  obtain ⟨b⟩ := BoxClosure.input f (hr hl)
  obtain ⟨⟨P, hP, _, law⟩, ht, h13⟩ := hM v (((le_max_left M B).trans hmb).trans hv)
  have hv1 : 1 ≤ v := by omega
  have hv8 : v ≤ v ^ 8 := le_self_pow₀ hv1 (by decide : (8 : ℕ) ≠ 0)
  have hB : B ≤ lo v :=
    (((le_max_right M B).trans hmb).trans hv).trans
      (hv8.trans (Nat.lt_two_pow_self (n := v ^ 8)).le)
  have he : 4 ≤ v ^ 8 := (by omega : 4 ≤ v).trans hv8
  exact ⟨v, j, P, hB,
    (by decide : 13 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) he),
    law, CleanClosure.package b hA hD hJ hε.le hrare (by omega) ht P hP⟩

section Master

open MasterCrt MasterBernoulli MasterAverage MasterEnergy JointBernoulli
open WordRange WordLabels TestSpectrum MixSuccess CutSample

variable {ι β κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {M : Finset β} {d : ℕ} [NeZero d] {l : Labels M} {P : Population ι l d}
    {T : Finset ℕ} {R : ℕ → ℕ} [∀ b, NeZero (R b)]
    {r : ∀ b, ℕ → (ZMod (R b))ˣ} {m J L H : ℕ}
    {U : MixSuccess.Input P r T m J} {A : κ → Band P}

set_option maxHeartbeats 2400000 in
theorem product_of_plan (G : CutExperiment.Plan U A L H) :
    ∃ a ∈ T, ∃ A₀ : Finset ℕ, ∃ target Q : ℕ, ProductWitness A₀ {a} target d Q := by
  let good := masters l.S G.q (CutExperiment.event G) G.K G.θ
  let moduli := good.image modulus
  let w := MasterLaw.weight l.S G.p
  have hgood : good ⊆ l.S.powerset := Finset.filter_subset _ _
  have primeGood (S : Finset ℕ) (hS : S ∈ good) : Primes S :=
    fun _ hp => l.prime _ (Finset.mem_powerset.mp (hgood hS) hp)
  have properties (W : ℕ) (hW : W ∈ moduli) :
      W.primeFactors ∈ good ∧ Squarefree W := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hW
    exact ⟨by rw [show (modulus S).primeFactors = S from
                Nat.primeFactors_prod (primeGood S hS)]
              exact hS,
      MasterLaw.squarefree (primeGood S hS)⟩
  have factors (W : ℕ) (hW : W ∈ moduli) : W.primeFactors ⊆ l.S :=
    Finset.mem_powerset.mp (hgood (properties W hW).1)
  have cop (W : ↥moduli) (i : ↥G.F) : i.val.Coprime W.val := by
    have h := MasterLaw.coprime_product (primeGood _ (properties W W.property).1)
      (G.primes _ i.property)
      (fun hi => Finset.disjoint_left.mp G.disj i.property (factors W W.property hi))
    rwa [show modulus W.val.primeFactors = W.val from
      Nat.prod_primeFactors_of_squarefree (properties W W.property).2] at h
  have hpos (W : ℕ) (hW : W ∈ moduli) : 0 ≤ w W :=
    MasterBernoulli.positive G.bounds _ (hgood (properties W hW).1)
  have hinc (W : ℕ) (hW : W ∈ moduli) : w W ≤ ∏ p ∈ W.primeFactors, G.p p :=
    MasterLaw.inclusion G.p G.bounds W (factors W hW)
  have hsize (W : ℕ) (hW : W ∈ moduli) : W.primeFactors.card ≤ G.K :=
    (Finset.mem_filter.mp (properties W hW).1).2.1
  have hp (W : ℕ) (hW : W ∈ moduli) (p : ℕ) (hp : p ∈ W.primeFactors) :
      P.w ≤ p ∧ p ≤ P.X ∧ 0 ≤ G.p p ∧ G.p p * (p : ℝ) ≤ G.a := by
    have h := factors W hW hp
    exact ⟨(P.hs p h).1, (P.hs p h).2, (G.bounds p h).1, G.hp p h⟩
  have hmassEq : (∑ W ∈ moduli, w W) = ∑ S ∈ good, bernoulliWeight l.S G.p S :=
    MasterLaw.image_mass l.prime G.p good hgood
  have htotal : ∑ W ∈ moduli, w W ≤ 1 := by
    rw [hmassEq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hgood
      (fun S hS _ => MasterBernoulli.positive G.bounds S hS)).trans_eq
        (MasterBernoulli.total l.S G.p)
  have hmass : 1 ≤ (G.Z : ℝ) * (∑ W ∈ moduli.attach, w W.val) := by
    rw [Finset.sum_attach moduli w, hmassEq, mul_comm]
    have hZ : (0 : ℝ) < G.Z := by exact_mod_cast G.hZ
    exact (div_le_iff₀ hZ).mp (MasterAverage.good_mass l.S G.p G.q
      (CutExperiment.event G) G.K G.hθ G.bounds
      (fun p hp => ⟨(G.thin p hp).1, (G.thin p hp).2.trans G.hrate1⟩)
      (CutExperiment.success G))
  letI : Nonempty ↥G.F := G.nonempty.to_subtype
  letI : ∀ W : ↥moduli, NeZero W.val := fun W => ⟨(properties W W.property).2.ne_zero⟩
  obtain ⟨W, _, hshort⟩ := MasterModulus.exists_modulus moduli (fun i : ↥G.F => i.val)
    w G.p moduli.attach Subtype.val_injective
    (fun i => G.primes _ i.property) (fun i => G.size _ i.property)
    (Nat.zero_lt_of_lt P.hX) G.hw G.hpow
    (fun W hW => (properties W hW).2) hsize cop G.ha hp hpos hinc htotal hmass G.diag G.gap
  rcases W with ⟨W, hW⟩
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hW
  have hSsub : S ⊆ l.S := Finset.mem_powerset.mp (hgood hS)
  have hSprime : Primes S := primeGood S hS
  have hchance : G.θ ≤ chance S G.q (CutExperiment.event G) :=
    (Finset.mem_filter.mp hS).2.2
  have copS (i : ℕ) (hi : i ∈ G.F) : i.Coprime (modulus S) :=
    MasterLaw.coprime_product hSprime (G.primes _ hi)
      (fun hh => Finset.disjoint_left.mp G.disj hi (hSsub hh))
  let b (i : ℕ) : (ZMod (modulus S))ˣ :=
    if hi : i ∈ G.F then ZMod.unitOfCoprime i (copS i hi) else 1
  have hb (i : ℕ) (hi : i ∈ G.F) : (b i : ZMod (modulus S)) = i := by
    rw [show b i = ZMod.unitOfCoprime i (copS i hi) from dif_pos hi, ZMod.coe_unitOfCoprime]
  have hb' :
      (fun i : ↥G.F => b i.val) =
        (fun i : ↥G.F => ZMod.unitOfCoprime i.val
          (cop ⟨modulus S, Finset.mem_image.mpr ⟨S, hS, rfl⟩⟩ i)) := by
    funext i
    exact Units.ext ((hb i.val i.property).trans (ZMod.coe_unitOfCoprime _ _).symm)
  letI : NeZero (modulus S) := ⟨(MasterLaw.squarefree hSprime).ne_zero⟩
  letI : NeZero (modulus (∅ : Finset ℕ)) := ⟨by simp [modulus]⟩
  have hprice : Fintype.card (NeighbourClass.Char d ×
      NeighbourClass.Char (modulus (∅ : Finset ℕ))) * G.Y ^ G.s ≤ d * 1 * G.Y ^ G.s := by
    have h1 : Fintype.card (NeighbourClass.Char (modulus (∅ : Finset ℕ))) ≤ 1 :=
      (MasterDraw.char_bound (modulus (∅ : Finset ℕ))).trans_eq (by simp [modulus])
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (MasterDraw.char_bound d) h1)
  have hthin (i : ℕ) (hi : i ∈ S) : 0 ≤ G.q i ∧ G.q i ≤ G.rate :=
    G.thin i (hSsub hi)
  have hlaw := MasterAverage.restrict_law (S := S) (p := G.q)
    (fun i hi => ⟨(hthin i hi).1, (hthin i hi).2.trans G.hrate1⟩)
    (CutExperiment.event G)
  have hlower := G.lower.trans_le
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hchance _) G.hq)
  refine MasterDeletion.product_of_sparse (W := modulus S)
    (B := G.B) (D := P.k) (m := G.g) (h := G.h) (s := G.s)
    (t := G.t) (A := G.Y) (e := G.e) (l := G.step) (N := G.N) (k := G.k)
    (ρ := G.rate) (q₀ := G.quota)
    G.F b P.v CutSample.emptyUnit r (includeAt hSprime)
    ((NeZero.pos (R 0)).trans_le (G.hR 0))
    (fun a => (MasterDraw.char_bound (R a)).trans (G.hR a))
    G.hB G.hD G.hbin G.hsmall
    S (S.powerset.filter (CutExperiment.event G)) T id G.q (bernoulliWeight S G.q)
    G.hrate G.hrate1 G.hq hthin hlaw hlower G.need ?_ ?_
  · rw [hb']
    exact (Nat.mul_le_mul_right _ hprice).trans_lt hshort
  · intro sel hsel X hX hdel
    obtain ⟨hselS, hgood⟩ := Finset.mem_filter.mp hsel
    obtain ⟨a, ha, hbase, htests, rfl⟩ := hgood
    obtain ⟨c, ⟨o⟩⟩ := G.supply a ha hbase X hX hdel
    exact CutSample.ready_of_old hSprime b hb o htests (Finset.mem_powerset.mp hselS)

end Master

set_option maxHeartbeats 2400000 in
theorem product_of_package {v j P : ℕ} (law : Law.{0} v j P) (hlo : 13 ≤ lo v)
    (p : SieveClosure.Package v j P) :
    ∃ a ∈ primes v, ∃ A : Finset ℕ, ∃ target Q : ℕ, ProductWitness A {a} target p.d Q := by
  letI := p.fi
  letI := p.fk
  letI := p.hd
  letI : Nonempty p.ι := p.D.nonempty.to_subtype.map Subtype.val
  letI : ∀ a, NeZero (SieveRough.R (primes v) p.z a) := SieveRough.nonzero _ _
  have ht (a : ℕ) (ha : a ∈ primes v) : 13 < a ∧ a ≤ hi v ∧ p.G.X < a := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1
    exact ⟨hlo.trans_lt hl, hu, p.needs.hX.trans_lt hl⟩
  have hc : (primes v).card ≤ hi v :=
    (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
  obtain ⟨U, hu, hf⟩ := SieveMixBuild.build p.C p.limits
    (fun a ha => ⟨(by decide : 1 < 13).trans (ht a ha).1, (ht a ha).2.1⟩) hc p.loss
  have hs := (law p.G 1 p.D.hd p.needs).trans
    (SieveSample.chance_ready p.s p.needs.disj p.two p.wide p.energy p.hz3 ht
      (fun Q hQ hk => p.budget.reduce le_rfl
        (Nat.mul_le_mul_left _ (SieveBridge.index_le p.needs Q hQ hk)) le_rfl))
  obtain ⟨plan⟩ := HitPlan.plan p.s p.rates p.C U p.A p.M
    ⟨p.cover, p.pureRoom, hu, p.cutRoom, p.pureFee, hf, hs⟩
  exact product_of_plan plan

set_option maxHeartbeats 2400000 in
theorem rigid_with_large_prime_divisor (B : ℕ) :
    ∃ N a : ℕ, B < a ∧ 1 < a ∧ a < N ∧ a.Prime ∧ a ∣ N ∧ RigidWitness N := by
  obtain ⟨v, j, P, hB, hlo, law, ⟨p⟩⟩ := package B
  obtain ⟨a, ha, A, target, Q, h⟩ := product_of_package law hlo p
  have haS : a ∈ A ∪ {a} := Finset.mem_union_right _ (Finset.mem_singleton_self a)
  have haPrime := (h.primes a haS).1
  have hal : lo v < a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1
  have haA : a ∉ A := fun hA =>
    Finset.disjoint_left.mp h.disjoint hA (Finset.mem_singleton_self a)
  have hA : A.Nonempty := by
    by_contra hEmpty
    have he := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    have hc := h.two_le_card
    rw [he, Finset.empty_union, Finset.card_singleton] at hc
    omega
  obtain ⟨r, hr⟩ := hA
  have hprodPos : 0 < ∏ i ∈ A, i :=
    Finset.prod_pos fun i hi => (h.primes i (Finset.mem_union_left _ hi)).1.pos
  have hrPrime := (h.primes r (Finset.mem_union_left _ hr)).1
  have hprod : 1 < ∏ i ∈ A, i :=
    hrPrime.one_lt.trans_le (Nat.le_of_dvd hprodPos (Finset.dvd_prod_of_mem id hr))
  have heq : A ∪ {a} = insert a A := by ext i; simp
  have haN : a < candidate A {a} := by
    rw [candidate, heq, Finset.prod_insert haA]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hprod haPrime.pos
  exact ⟨candidate A {a}, a, hB.trans_lt hal, haPrime.one_lt, haN, haPrime,
    Finset.dvd_prod_of_mem id haS, rigid_of_product h⟩

end RigidTwo.Variants
end
