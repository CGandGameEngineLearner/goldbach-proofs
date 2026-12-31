import Conjectures.Bsd.ClosureHwCellshortClear.Proof.S5
import Conjectures.Bsd.ClosureHwCellshortClear.Proof.S4
import Conjectures.Bsd.PortErStripZeroFree.L118






/- Site binding candidate. Requires the L118 environment. -/

-- LiftSeries29.lean
section
/- Site binding, pending verification in the precompiled L118 environment.
Transport of the Tate module follows L106, Elliptic.of_prime, from
https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Apache-2.0. -/
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Set hiding unit
open Filter Topology Matrix NumberField IsDedekindDomain Module
open Systems hiding frobAt
open scoped Classical
open FlipHarm.Conductor


def rationalTheta (E : WeierstrassCurve ℚ) (p : ℕ) : ℝ :=
  if hp : p.Prime then EllipticCurves.angle E (Elliptic.toPrime.symm ⟨p,hp⟩) else 0

lemma rational_place {k : IntermediateField ℚ Qbar} [NumberField k]
    (t : HeightOneSpectrum (𝓞 ℚ) ≃ HeightOneSpectrum (𝓞 k))
    (hn : ∀ P, normOf (t P) = P.asIdeal.absNorm) (p : Nat.Primes) :
    idealsOver k p.val = {t (Elliptic.toPrime.symm p)} ∧
    degOf (t (Elliptic.toPrime.symm p)) = 1 ∧
    (p.val : 𝓞 k) ∈ (t (Elliptic.toPrime.symm p)).asIdeal := by
  let e := Elliptic.toPrime.symm.trans t
  have h (q : Nat.Primes) : primeOf (e q) ^ degOf (e q) = q.val := by
    rw [← Ideals.normOf_eq]
    exact (hn (Elliptic.toPrime.symm q)).trans
      (Elliptic.first_at (𝔭 := Elliptic.toPrime.symm q) (p := q.val)
        (congrArg Subtype.val (Elliptic.toPrime.apply_symm_apply q))).1
  obtain ⟨hs,hd,hb⟩ := LiftFacts.place e primeOf degOf (idealsOver k)
    Ideals.prime_primeOf (fun {_ _} => Ideals.mem_idealsOver) h p
  exact ⟨hs,hd,(Ideals.natCast_mem p.prop).mpr hb⟩

namespace Lift
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (𝒢 : Lift G) [𝒢.IsDense] [𝒢.Analytic]

structure Series (θ : ℕ → ℝ) (ψ : ℕ → G → ℂ) (a : ℕ → ℝ → ℂ) : Prop where
  unitary : ∀ n, IsUnitary ⊤ (ψ n) (n+1)
  zeroOdd : ∀ n : ℕ, Odd n → mult ⊤ (ψ n) 1 = 0
  obeys : ∀ n, Zeros.Zeta.Obeys (a n) ‖ψ n 1‖ (mult ⊤ (ψ n) 1) (𝒢.zeros (ψ n))
  values : ∀ n, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g, IsConj (𝒢.frob p) g →
    ψ n g = (tr n (θ p) : ℂ)
  powers : ∀ n, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j →
    a n (j*Real.log p) = (tr n (j*θ p) : ℂ)

theorem assemble {θ : ℕ → ℝ} (ψ : ℕ → G → ℂ)
    (hc : ∀ n, IsChar ⊤ (ψ n) ∧ Continuous (ψ n))
    (hd : ∀ n, ψ n 1 = ((n+1:ℕ):ℂ))
    (hz : ∀ n : ℕ, Odd n → mult ⊤ (ψ n) 1 = 0)
    (hp : ∀ n, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ,
      ψ n (𝒢.frob p ^ j) = (tr n (j*θ p) : ℂ)) :
    ∃ a, 𝒢.Series θ ψ a := by
  have hv (n) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g, IsConj (𝒢.frob p) g →
      ψ n g = (tr n (θ p) : ℂ) := by
    exact LiftFacts.classes (fun x => (hc n).1.mem_classes.2 x trivial) (hp n)
  have hu (n) : IsUnitary ⊤ (ψ n) (n+1) :=
    ⟨(hc n).1,(hc n).2,hd n,Nat.succ_pos _,
      LiftFacts.norm (IsDense.out (𝒢 := 𝒢)) (hc n).2 (hv n)⟩
  let law (n : ℕ) := fun a z => Zeros.Zeta.Obeys a ‖ψ n 1‖ (mult ⊤ (ψ n) 1) z
  have hf (n : ℕ) : ∃ z a, law n a z ∧
      (∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j → a (j*Real.log p) = ψ n (𝒢.frob p ^ j)) ∧
      𝒢.zeros (ψ n) = z := by
    obtain ⟨z,hz'⟩ := 𝒢.exists_formula (hc n)
    have he := hz'.zeros_eq
    obtain ⟨a,ha,hp'⟩ := hz'
    exact ⟨z,a,ha,hp',he⟩
  obtain ⟨a,ha,he⟩ := LiftFacts.chooseAtoms 𝒢.frob ψ θ law (fun n => 𝒢.zeros (ψ n)) hf hp
  exact ⟨a,hu,hz,ha,hv,he⟩

set_option maxHeartbeats 1800000 in
theorem rationalSeries [Weights] [∀ ℓ [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ), 𝒢.Carries ι]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] {k : IntermediateField ℚ Qbar}
    [NumberField k] (e : ℚ ≃+* k) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ ψ a, 𝒢.Series (rationalTheta E) ψ a := by
  obtain ⟨t,ht⟩ := Elliptic.exists_transport E e
  choose norm mem good trE using ht
  obtain ⟨ρ,hρ⟩ : ∃ ρ : _ →ₜ* Matrix _ _ ℚ_[ℓ], ∀ {P}, EllipticCurves.IsGood E P →
      (ℓ : 𝓞 ℚ) ∉ P.asIdeal → Elliptic.HasTrace ρ (t P) (EllipticCurves.trace E P) := by
    obtain ⟨-,ρ,-,h⟩ := Elliptic.exists_tate (E.map e.toRingHom) ℓ
    exact ⟨_,fun {P} g n => trE P g ▸ Elliptic.hasTrace (h _ · ((good P).2 g) ((mem ..).not.2 n))⟩
  have A : Elliptic.HasAngles ρ fun P => EllipticCurves.angle E (t.symm P) := by
    filter_upwards [Elliptic.eventually_good (E.map e.toRingHom),Elliptic.eventually_notMem k ℓ] with P
    obtain ⟨P,rfl⟩ := t.surjective P
    rw [good,mem,normOf,norm,t.symm_apply_apply]
    exact fun g n => ⟨_,hρ g n,Elliptic.trace_eq_cos g⟩
  obtain ⟨ι⟩ : Nonempty (ℚ_[ℓ] →+* ℂ) := inferInstance
  obtain ⟨period,_,_,sys⟩ := A.exists_type ι Fourth.consequences.choices Fourth.purity Fourth.sato_tate.1
  choose S r poles anglesE mean using sys
  choose φ hφ using fun n => 𝒢.exists_has_system ι (S n)
  let ψ := fun n => induce (𝒢.pre k.fixingSubgroup) ⊤ (φ n)
  refine ⟨ψ,𝒢.assemble ψ (fun n => (hφ n).induced) ?_ ?_ ?_⟩
  · intro n
    have hr : finrank ℚ k = 1 := e.toRatAlgEquiv.toLinearEquiv.finrank_eq.symm.trans (by simp)
    simpa [ψ,hr,r] using (hφ n).induce_one
  · intro n hn
    have nd := LiftFacts.periodOdd hn period
    change mult ⊤ (induce (𝒢.pre k.fixingSubgroup) ⊤ (φ n)) 1 = 0
    rw [Products.mult_induce (hφ n).1 le_top
      (by simpa using isIrr_unit (H := (⊤ : Subgroup G))),
      show φ n * dual 1 = φ n from mul_one _,(hφ n).fixed,poles,ite_eq_right nd]
  intro n
  filter_upwards [(hφ n).eq,eventually_over.mp (anglesE n)] with p H J prime j
  obtain ⟨single,deg,m⟩ := rational_place t norm ⟨p,prime⟩
  change idealsOver k p = _ at single
  have he := J prime _ m
  rw [t.symm_apply_apply] at he
  rw [rationalTheta,dif_pos prime]
  refine (H prime j).trans ?_
  exact LiftFacts.atPlace (d := degOf) (n := n)
    (A := fun Q => GaussianFoundations.SlidingFunctions.Consequences.angles (((S n).ρ (frobAt Q)).map ι))
    (θ := EllipticCurves.angle E (Elliptic.toPrime.symm ⟨p,prime⟩)) single deg he j

end Lift

theorem with_shared_lift (P : Prop)
    (run : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (𝒢 : Lift G) [𝒢.IsDense] [𝒢.Analytic],
      (∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ ψ a, 𝒢.Series (rationalTheta E) ψ a) → P) : P := by
  obtain ⟨L,_,_,_,Θ,F,H⟩ := exists_ground
  haveI := H.sections.2.2
  obtain ⟨_,E,_⟩ := H.exists_of_finally H.finally_packets
  letI 𝒢 := lift (H.tower E)
  apply run 𝒢
  intro W hW
  let e := (IsAlgClosed.lift : ℚ →ₐ[ℚ] Qbar).equivFieldRange.toRingEquiv
  have := NumberField.of_ringEquiv _ _ e
  exact 𝒢.rationalSeries W e 2
end GaussianFoundations.SlidingFunctions.Consequences
end
end

-- ArchSite28.lean
section
noncomputable section
namespace Arch28
open Complex MeasureTheory Set

theorem bound (k : ℂ → ℝ → ℂ)
    (hk : ∀ {ξ δ : ℝ} {s : ℂ}, 0 < ξ → δ ≤ s.re → ‖k s ξ‖ ≤ (1+ξ)*Real.exp (-δ*ξ))
    (d : ℝ) (a : ℝ → ℂ) (ha : ∀ ξ, ‖a ξ‖ ≤ d) (z : ℂ) (hz : 1/2 ≤ z.re) :
    ‖∫ ξ in Ioi (0:ℝ), a ξ * k z ξ‖ ≤ 16 * d := by
  have h : (-(1/4) : ℝ) < 0 := by norm_num
  refine (norm_integral_le_of_norm_le (((integrableOn_exp_mul_Ioi h 0).const_mul 4).const_mul d)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ => norm_mul_le_of_le (ha ξ) ?_)).trans ?_
  · refine (hk hξ hz).trans ?_
    have he : 1+ξ ≤ 4*Real.exp (ξ/4) := by linarith only [Real.add_one_le_exp (ξ/4)]
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  · rw [integral_const_mul,integral_const_mul,integral_exp_mul_Ioi h]
    simp
    <;> exact le_of_eq (by ring)

end Arch28
end


namespace GaussianFoundations.Zeros.LFun

theorem arch_k2_half (d : ℝ) (a : ℝ → ℂ) (ha : ∀ ξ, ‖a ξ‖ ≤ d)
    (z : ℂ) (hz : 1/2 ≤ z.re) : ‖arch k2 a z‖ ≤ 16 * d :=
  Arch28.bound k2 (fun hξ hs => norm_k2_le hξ hs) d a ha z hz

theorem arch_k2_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 ≤ d → ∀ a : ℝ → ℂ, Measurable a →
      (∀ ξ, ‖a ξ‖ ≤ d) → ∀ z : ℂ, 1/2 ≤ z.re → ‖arch k2 a z‖ ≤ C*d :=
  ⟨16, by norm_num, fun d _ a _ ha z hz => arch_k2_half d a ha z hz⟩

end GaussianFoundations.Zeros.LFun
end

-- SiteFixed28.lean
section
section

namespace OddSite28
open GaussianFoundations.EllipticCurves
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ)

theorem odd_of_holds (h : Holds E) (ho : Odd n) :
    ∃ F, IsLFunction (symmetricFactor E · n) (n+1) 0 F := by
  obtain ⟨m, hm⟩ := ho
  rcases h.satoTate with t | t | t
  · have hn : ¬ 0 ∣ n := by omega
    simpa only [if_neg hn] using t.powers n
  · have hn : ¬ 2 ∣ n := by omega
    simpa only [if_neg hn] using t.powers n
  · have hn : ¬ 4 ∣ n := by omega
    simpa only [if_neg hn] using t.powers n

theorem odd_of_theorems (h : Theorems.{0}) (ho : Odd n) :
    ∃ F, (∀ s : ℂ, 1 < s.re → HasProd (fun p => symmetricFactor E p n s) (F s)) ∧
      DifferentiableOn ℂ F {s | 0 < s.re} ∧
      ∀ s : ℂ, 1/2 < s.re → F s ≠ 0 := by
  obtain ⟨F, hf⟩ := odd_of_holds E n (h ℚ E) ho
  refine ⟨F, fun s hs => ?_, hf.holomorphic, fun s hs hz => ?_⟩
  · simpa only [pow_zero, div_one] using hf.hasProd s hs
  · exact (ne_of_gt hs) (hf.riemann s (by linarith) hz)

end OddSite28
end

section
namespace OddSite28
noncomputable section
open GaussianFoundations.EllipticCurves GaussianFoundations.Motives.Series
open GaussianFoundations.SlidingFunctions.Elliptic (exists_residue count_equiv)
open WeierstrassCurve NumberField IsDedekindDomain


abbrev spec : Nat.Primes ≃ HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm

def residueEq (p : Nat.Primes) : 𝓞 ℚ ⧸ (spec p).asIdeal ≃+* ZMod p.val := by
  let P := spec p
  have e : 𝓞 ℚ ⧸ P.asIdeal ≃+* ZMod p.val := by
    have ep : (Rat.HeightOneSpectrum.primesEquiv P).val = p.val :=
      congrArg Subtype.val (spec.symm_apply_apply p)
    refine RingEquiv.trans ?_ (ZMod.ringEquivCongr ep)
    have := Fact.mk (Rat.HeightOneSpectrum.primesEquiv P).2
    exact (exists_residue P).choose.trans <| (IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv P).toRingEquiv).trans PadicInt.residueField
  exact e

theorem norm_spec (p : Nat.Primes) : (spec p).asIdeal.absNorm = p.val :=
  (Ideal.absNorm_eq_natCard _).trans
    ((Nat.card_congr (residueEq p).toEquiv).trans (Nat.card_zmod _))

theorem local_trace (W : WeierstrassCurve ℤ) (h : Holds (W.baseChange ℚ)) (p : Nat.Primes)
    (hg : (W.map (Int.castRingHom (ZMod p.val))).Δ ≠ 0) :
    (spec p).asIdeal.absNorm = p.val ∧ IsGood (W.baseChange ℚ) (spec p) ∧
      trace (W.baseChange ℚ) (spec p) =
      (p.val : ℤ) + 1 - Nat.card ((W.map (Int.castRingHom (ZMod p.val))).toAffine.Point) := by
  let P := spec p
  let e := residueEq p
  have n : P.asIdeal.absNorm = p.val := norm_spec p
  let V := W.baseChange (𝓞 ℚ)
  have he : ((V.map (Ideal.Quotient.mk P.asIdeal)).map e.toRingHom) =
      W.map (Int.castRingHom (ZMod p.val)) := by
    unfold V baseChange
    rw [map_map,map_map]
    congr 1
    exact Subsingleton.elim _ _
  have hm : IsModel (W.baseChange ℚ) P V := by
    refine ⟨fun m => hg ?_,1,?_⟩
    · rw [← he,map_Δ,map_Δ,Ideal.Quotient.eq_zero_iff_mem.2 m,map_zero]
    · rw [one_smul]
      unfold V baseChange
      rw [map_map]
      congr 1
  refine ⟨n,h.good_iff.mpr ⟨V,hm⟩,?_⟩
  have hc : count (V.map (Ideal.Quotient.mk P.asIdeal)) =
      (P.asIdeal.absNorm : ℤ) - trace (W.baseChange ℚ) P := h.solutions hm
  rw [← count_equiv _ e,he,n] at hc
  rw [card_point _ hg,Nat.cast_add,Nat.cast_one]
  change trace _ P = _
  omega

theorem eigen_eq (θ : ℝ) (n j : ℕ) (hj : j ≤ n) :
    Complex.exp (((n:ℂ) - 2 * j) * θ * Complex.I) =
      Complex.exp (((-θ:ℝ):ℂ) * Complex.I)^j *
      Complex.exp ((θ:ℂ) * Complex.I)^(n-j) := by
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add, Nat.cast_sub hj,
    Complex.ofReal_neg]
  congr 1
  ring
end
end OddSite28
end

noncomputable section
namespace OddSite28
open Conjectures.Bsd.SeedEc (Env curveTrace)
open ShortPhase.PrimePair.OddEuler
open GaussianFoundations.EllipticCurves (Holds IsGood symmetricFactor)
open Finset
namespace EC
abbrev E (e : Env) := (ShortFrob.curve e true).baseChange ℚ
abbrev t (e : Env) (p : Nat.Primes) :=
  GaussianFoundations.EllipticCurves.angle (E e) (spec p)
open Classical in
def D (e : Env) (n : ℕ) (p : Nat.Primes) (s : ℂ) :=
  if IsGood (E e) (spec p) then locDen p (phase (t e p)) (phase (-t e p)) n s else 1

theorem regular (e : Env) (n : ℕ) (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    D e n p s ≠ 0 ∧ DifferentiableAt ℂ (D e n p) s := by
  classical
  change _ ∧ DifferentiableAt ℂ (fun u => D e n p u) s
  by_cases h : IsGood (E e) (spec p)
  · have hh : ‖phase (t e p)‖ = 1 ∧ ‖phase (-t e p)‖ = 1 := by
      simp only [phase,Complex.norm_exp_ofReal_mul_I,and_self]
    simp only [D, h, ↓reduceIte]
    exact ⟨loc_ne p _ _ hh n hs,(dprod p (eigen _ _ n) (range (n+1)) s
      (fun j _ => loc_abs p _ _ hh n j hs)).differentiableAt⟩
  · simp only [D,h,↓reduceIte]
    exact ⟨one_ne_zero,differentiableAt_const _⟩

theorem inv_factor (e : Env) (n : ℕ) (p : Nat.Primes) (s : ℂ) :
    symmetricFactor (E e) (spec p) n s = (D e n p s)⁻¹ := by
  classical
  unfold symmetricFactor D
  by_cases h : IsGood (E e) (spec p)
  · simp only [h,↓reduceIte,norm_spec p]
    unfold locDen
    rw [← prod_range_reflect (fun j => 1 - eigen (phase (t e p)) (phase (-t e p)) n j *
      (p.val:ℂ)^(-s)) (n+1)]
    congr 1
    apply prod_congr rfl
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [eigen_eq _ n j hj',eigen,Nat.add_sub_cancel,Nat.sub_sub_self hj']
    unfold phase t
    rw [mul_comm (Complex.exp _ ^ j)]
  · simp [h]

theorem good (e : Env) (h : Holds (E e)) (n : ℕ) (p : Good e) (s : ℂ) :
    D e n p.val s = canon e n p s := by
  obtain ⟨hn,hg,ht⟩ := local_trace _ h p.val (SymRep.twisted_good e p)
  have ha : t e p.val = angle e p.val := by
    unfold t GaussianFoundations.EllipticCurves.angle E
    rw [ht,hn]
    change Real.arccos ((curveTrace _ p.val:ℝ) / _) = _
    rw [← angle_eq e _ p.property,mul_div_cancel_left₀ _ (by
      have := p.val.property.pos
      positivity)]
    exact Real.arccos_cos (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  simp only [D, E,hg,↓reduceIte,ha,canon]

end EC
end OddSite28
end

section
noncomputable section
namespace OddSite28.EC
open Conjectures.Bsd.SeedEc (Env)
open ShortPhase.PrimePair.OddEuler
open GaussianFoundations.EllipticCurves (Theorems IsGood symmetricFactor)
open Finset FlipHarm.Walsh.Fine FlipReduction Metric Real

def RawGrowth (e : Env) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ n : ℕ, Odd n → Required N n →
    ∀ F : ℂ → ℂ, (∀ z : ℂ, 1 < z.re → HasProd (fun p => symmetricFactor (E e) p n z) (F z)) →
    DifferentiableOn ℂ F {s | 0 < s.re} →
    ∀ c : ℂ, c.re = 2 → |c.im| ≤ (N:ℝ)^3 →
    ∀ y ∈ ball c (3/2-margin N),
      ‖F y‖ ≤ ‖F c‖ * exp (C*((n:ℝ)+1)^3*(1+log N)^3)

theorem windows29 (h : Theorems.{0}) (e : Env) (hG : RawGrowth e) : Windows e := by
  obtain ⟨C,hC,hG⟩ := hG
  have hb := mul_nonneg (Nat.cast_nonneg (α := ℝ) e.bad.card) (log_nonneg (by norm_num : (1:ℝ) ≤ 8))
  refine ⟨4*(C+e.bad.card*log 8),mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hC hb),?_⟩
  intro N hN n hn req
  let : (E e).IsElliptic := SymRep.twisted_Q e
  obtain ⟨F,hp,hd,hz⟩ := odd_of_theorems (E e) n h hn
  have hD : ∀ p ∈ e.bad, D e n p = (fun _ => 1) ∨ ∃ x, D e n p = FlipHarm.Barrier.denom n p x := by
    intro p _
    by_cases hg : IsGood (E e) (spec p)
    · right
      refine ⟨t e p,?_⟩
      funext z
      simp only [D,hg,if_true,FlipHarm.Barrier.denom]
    · left
      funext z
      simp only [D,hg,if_false]
  refine ⟨fun z => F z * ∏ p ∈ e.bad, D e n p z,?_,?_,?_,
    window_remove hn req hC.le e.bad (D e n) hD (hG N hN n hn req F hp hd)⟩
  · apply DifferentiableOn.mul (hd.mono (show right (1/2) ⊆ _ from fun ⦃z⦄ (ha : 1/2 < z.re) => show 0 < z.re by linarith))
    simpa only [Finset.prod_fn] using DifferentiableOn.finsetProd (u := e.bad) (f := D e n)
      (s := right (1/2)) (fun p _ z (ha : 1/2 < z.re) =>
        (regular e n p (s := z) (by linarith)).2.differentiableWithinAt)
  · intro z ha
    change 1/2 < z.re at ha
    exact mul_ne_zero (hz z ha) (prod_ne_zero_iff.mpr fun p _ =>
      (regular e n p (s := z) (by linarith)).1)
  intro z ha
  obtain ⟨d,hd,hd'⟩ := exists_between ha
  have hc : HasProd (fun p : Good e => D e n p.val z) (globalDen e n z) :=
    ((uniform e n hd).multipliable (show z ∈ right d from hd')).hasProd.congr_fun
      (fun p => good e (h ℚ (E e)) n p z)
  have ht := (e.bad.hasProd (fun p => D e n p z)).mul_compl hc
  have hh := (spec.hasProd_iff.mpr (hp z ha)).mul ht
  rw [mul_assoc]
  apply hh.unique
  apply hasProd_one.congr_fun
  intro p
  simp only [Function.comp_apply,inv_factor,inv_mul_cancel₀ (regular e n p (s := z) (by linarith)).1]

theorem pair29 (rh : RiemannHypothesis) (h : Theorems.{0})
    (g : ShortPhase.Symmetric.Restricted RawGrowth) : FlipGoal ∧ ClearGoal :=
  ShortPhase.PrimePair.both_windows rh fun e a b c => windows29 h e (g e a b c)
end OddSite28.EC
end
end

section
namespace OddSite28
open GaussianFoundations.Zeros.LFun GaussianFoundations.EllipticCurves
open NumberField IsDedekindDomain ComplexConjugate
noncomputable section

abbrev Factors := HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ

lemma over_prime (f : Factors) (p : Nat.Primes) (z : ℂ) :
    factorsOver f p.val z = f (spec p) z := by
  have hp (P : HeightOneSpectrum (𝓞 ℚ)) : (p.val : 𝓞 ℚ) ∈ P.asIdeal ↔ P = spec p := by
    obtain ⟨q,rfl⟩ := spec.surjective P
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← (residueEq q).injective.eq_iff,
      map_zero,map_natCast,map_natCast,ZMod.natCast_eq_zero_iff,
      Nat.prime_dvd_prime_iff_eq q.property p.property,spec.injective.eq_iff]
    exact Subtype.ext_iff.symm
  unfold factorsOver
  rw [finprod_eq_single _ (spec p)]
  · simp [hp]
  · intro P h
    simp [hp,h]

end
end OddSite28
end

noncomputable section
namespace OddSite28
open GaussianFoundations.EllipticCurves
open Conjectures.Bsd.SeedEc (Env)
open FlipHarm.Barrier


lemma local_log {a : ℝ → ℂ} {d : ℝ} (ha : ∀ ξ, ‖a ξ‖ ≤ d)
    (p : Nat.Primes) {z : ℂ} (hz : 1/2 < z.re) :
    |Real.log ‖factorAt a p.val z‖| ≤ 3*d := by
  have hd := (norm_nonneg _).trans (ha 1)
  let f (j : ℕ) := a (j * Real.log p.val) / (j:ℂ) * (p.val:ℂ)^(-(j:ℂ)*z)
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hv : (p.val:ℝ)^(-z.re) ≤ 3/4 := by
    rw [Real.rpow_neg (by positivity)]
    apply (inv_le_comm₀ (by positivity) (by norm_num)).mpr
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ p.val) hz.le)
    rw [←Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have gj := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_left (d*(3/4))
  rw [factorAt,Complex.norm_exp,Real.log_exp]
  refine (Complex.abs_re_le_norm _).trans ?_
  change ‖∑' j : ℕ+, f j‖ ≤ _
  rw [tsum_pnat_eq_tsum_succ (f := f)]
  refine (tsum_of_norm_bounded gj ?_).trans (by norm_num; linarith)
  intro j
  change ‖f (j+1)‖ ≤ d*(3/4)*(3/4)^j
  rw [mul_right_comm d,mul_assoc,← pow_succ]
  unfold f
  refine norm_mul_le_of_le ?_ ?_
  · rw [norm_div,Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) (by simp)).trans (ha _)
  · apply le_trans _ (pow_le_pow_left₀ (by positivity) hv (j+1))
    rw [Complex.norm_natCast_cpow_of_pos p.property.pos, ← Real.rpow_mul_natCast (by positivity)]
    simp [Complex.mul_re,mul_comm]
    exact le_of_eq (by congr 1;ring)

namespace EC

lemma D_type (e : Env) (n : ℕ) (p : Nat.Primes) :
    D e n p = (fun _ => 1) ∨ ∃ x, D e n p = denom n p x := by
  classical
  by_cases h : IsGood (E e) (spec p)
  · right; exact ⟨t e p, by funext; simp [D,h,denom]⟩
  · left; funext; simp [D,h]

abbrev f (e : Env) (n : ℕ) : Factors := (symmetricFactor (E e) · n)

lemma ratio (e : Env) (n : ℕ) (p : Nat.Primes) {z : ℂ}
    (a : ℝ → ℂ) :
    factorAt a p.val z / factorsOver (f e n) p.val z = factorAt a p.val z * D e n p z := by
  rw [over_prime, f, inv_factor,div_inv_eq_mul]

lemma cost (e : Env) (n : ℕ) (p : Nat.Primes) {z y : ℂ} (hz : 1/2 < z.re)
    (hy : 1/2 < y.re) {a : ℝ → ℂ} (ha : ∀ ξ, ‖a ξ‖ ≤ (n:ℝ)+1) :
    ‖factorAt a p.val z / factorsOver (f e n) p.val z‖ ≤
      ‖factorAt a p.val y / factorsOver (f e n) p.val y‖ *
      Real.exp ((6 + Real.log 8) * ((n:ℝ)+1)) := by
  have hb := bad_cost hz hy {p} (D e n) (fun q _ => D_type e n q)
  simp only [Finset.prod_singleton,Finset.card_singleton,Nat.cast_one,one_mul] at hb
  have hb' : ‖factorAt a p.val z‖ ≤ ‖factorAt a p.val y‖ * Real.exp (6*((n:ℝ)+1)) := by
    have a1 := (abs_le.mp (local_log ha p hz)).2
    have a2 := (abs_le.mp (local_log ha p hy)).1
    simp only [factorAt,Complex.norm_exp,Real.log_exp] at a1 a2 ⊢
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  rw [ratio e n p,ratio e n p,norm_mul,norm_mul,add_mul,Real.exp_add,
    mul_mul_mul_comm ‖factorAt a p.val y‖]
  exact mul_le_mul hb' hb (norm_nonneg _) (by positivity)
end EC
end OddSite28
end

noncomputable section
namespace OddSite28.EC
open GaussianFoundations.EllipticCurves GaussianFoundations.Zeros.LFun
open Conjectures.Bsd.SeedEc (Env)


def V (e : Env) (n : ℕ) (a : ℝ → ℂ) (B : Finset Nat.Primes) (s : ℂ) :=
  ∏ p ∈ B, (factorAt a p.val s * D e n p s)

def G (e : Env) (n : ℕ) (a : ℝ → ℂ) (B : Finset Nat.Primes) (F : ℂ → ℂ) (s : ℂ) :=
  F s * V e n a B s

variable {e : Env} {n : ℕ} {a : ℝ → ℂ} {B : Finset Nat.Primes} {F : ℂ → ℂ}

lemma G_diff (e : Env) (hf : DifferentiableOn ℂ F {s | 0 < s.re})
    (ha : ∀ ξ, ‖a ξ‖ ≤ (n:ℝ)+1) (B : Finset Nat.Primes) :
    DifferentiableOn ℂ (G e n a B F) {s | 1/2 < s.re} := by
  have inc : {s : ℂ | 1/2 < s.re} ⊆ {s : ℂ | 0 < s.re} :=
    fun ⦃s⦄ (hs : 1/2 < s.re) => show 0 < s.re by linarith
  apply DifferentiableOn.mul (hf.mono inc)
  let w (p : Nat.Primes) (s : ℂ) := factorAt a p.val s * D e n p s
  have hw (p : Nat.Primes) (_ : p ∈ B) : DifferentiableOn ℂ (w p) {s | 0 < s.re} := by
    apply DifferentiableOn.mul
    · exact (differentiableOn_loc (b := fun j => a (j*Real.log p.val))
        p.property (fun _ _ => ha _)).cexp
    · exact fun s hs => (regular e n p hs).2.differentiableWithinAt
  change DifferentiableOn ℂ (fun s => ∏ p ∈ B, w p s) {s | 1/2 < s.re}
  simpa only [Finset.prod_fn] using (DifferentiableOn.finsetProd (u := B) (f := w) hw).mono inc

lemma G_eq (hf : ∀ s : ℂ, 1 < s.re → HasProd (fun p => f e n p s) (F s)) (ha : ∀ ξ, ‖a ξ‖ ≤ (n:ℝ)+1)
    (hB : ∀ p : Nat.Primes, p ∉ B → ∀ s : ℂ, 1 < s.re → factorAt a p.val s = f e n (spec p) s)
    (s : ℂ) (hs : 1 < s.re) :
    G e n a B F s = Complex.exp (LSeries (logCoeff a) s) := by
  classical
  have hp := spec.hasProd_iff.mpr (hf s hs)
  let w := fun p : Nat.Primes => if p ∈ B then factorAt a p.val s * D e n p s else 1
  have hw : HasProd w (V e n a B s) := by
    rw [show V e n a B s = ∏ p ∈ B, w p from
      Finset.prod_congr rfl fun p h => (ite_eq_left h).symm]
    exact hasProd_prod_of_ne_finset_one (by intro p h; simp [w,h])
  apply (hp.mul hw).unique
  apply (hasSum_loc ha hs).cexp.congr_fun
  intro p
  change f e n (spec p) s * w p = factorAt a p.val s
  by_cases h : p ∈ B
  · rw [show w p = _ from ite_eq_left h,f,inv_factor]
    have hn := (regular e n p (s := s) (by linarith)).1
    field_simp
  · simp [w,h,hB p h s hs]

lemma remove_V (ha : ∀ ξ, ‖a ξ‖ ≤ (n:ℝ)+1)
    {c y : ℂ} (hc : 1/2 < c.re) (hy : 1/2 < y.re) {K : ℝ}
    (h : ‖G e n a B F y‖ ≤ ‖G e n a B F c‖ * Real.exp K) :
    ‖F y‖ ≤ ‖F c‖ * Real.exp (K+B.card*((6+Real.log 8)*((n:ℝ)+1))) := by
  have hp : 0 < ‖V e n a B y‖ := by
    apply norm_pos_iff.mpr
    exact Finset.prod_ne_zero_iff.mpr fun p _ => mul_ne_zero (Complex.exp_ne_zero _)
      (regular e n p (s := y) (by linarith)).1
  have hv : ‖V e n a B c‖ ≤ ‖V e n a B y‖ * Real.exp (B.card*((6+Real.log 8)*((n:ℝ)+1))) := by
    rw [V,V,norm_prod,norm_prod,Real.exp_nat_mul,← Finset.prod_const,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro p _
    simpa only [ratio] using cost e n p hc hy ha
  rw [G,G,norm_mul,norm_mul] at h
  apply le_of_mul_le_mul_right _ hp
  rw [Real.exp_add]
  exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    (Real.exp_pos K).le).trans_eq (by ring))

lemma coeff_bound (ha : ∀ ξ, ‖a ξ‖ ≤ (n:ℝ)+1) (k : ℕ) :
    ‖logCoeff a k‖ ≤ (n:ℝ)+1 := by
  rw [←one_mul ((n:ℝ)+1)]
  refine norm_mul_le_of_le ?_ (ha (Real.log k))
  rw [Complex.norm_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
  exact div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log (by positivity)
end OddSite28.EC
end

noncomputable section
namespace OddSite28.EC
open Conjectures.Bsd.SeedEc (Env)
open ShortPhase.PrimePair.OddEuler
open GaussianFoundations.EllipticCurves (factorAt)
open GaussianFoundations.Zeros.LFun (logCoeff)
open Metric


def PrimitiveGrowth (a : ℕ → ℝ → ℂ) (K : ℝ) :=
  ∀ n : ℕ, Odd n → ∀ L : ℂ → ℂ,
    DifferentiableOn ℂ L {s | 1/2 < s.re} →
    (∀ z : ℂ, 1 < z.re → L z = Complex.exp (LSeries (logCoeff (a n)) z)) →
    ∀ N : ℕ, 2 ≤ N → ∀ c : ℂ, c.re = 2 → |c.im| ≤ (N:ℝ)^3 →
    ∀ y ∈ ball c (3/2), ‖L y‖ ≤ ‖L c‖ * Real.exp (K*((n:ℝ)+1)^3*(1+Real.log N)^3)

theorem to_raw (e : Env) (a : ℕ → ℝ → ℂ) (B : Finset Nat.Primes)
    (ha : ∀ n : ℕ, Odd n → ∀ ξ, ‖a n ξ‖ ≤ (n:ℝ)+1)
    (hB : ∀ p : Nat.Primes, p ∉ B → ∀ n : ℕ, Odd n → ∀ s : ℂ, 1 < s.re →
      factorAt (a n) p.val s = f e n (spec p) s)
    {K : ℝ} (hk : 0 ≤ K) (h : PrimitiveGrowth a K) : RawGrowth e := by
  let T := (B.card:ℝ)*(6+Real.log 8)
  have ht : 0 ≤ T := by unfold T; positivity
  refine ⟨K+T+1,by linarith,?_⟩
  intro N hN n hn _ F hp hd c hc hi y hy
  have hm : 0 ≤ margin N := by
    unfold margin
    have h1 : (2:ℝ) ≤ N := by exact_mod_cast hN
    have h2 := Real.log_nonneg (show 1 ≤ 2*(N:ℝ) by linarith)
    positivity
  have hb : y ∈ ball c (3/2) := mem_ball.mpr ((mem_ball.mp hy).trans_le (sub_le_self _ hm))
  have hy' : 1/2 < y.re := by
    have hr := mem_ball.mp hb
    rw [dist_eq_norm] at hr
    have ht' := (abs_le.mp (Complex.abs_re_le_norm (y-c))).1
    rw [Complex.sub_re] at ht'
    linarith
  have u := h n hn (G e n (a n) B F) (G_diff e hd (ha n hn) B)
    (G_eq hp (ha n hn) (fun p hw => hB p hw n hn)) N hN c hc hi y hb
  apply (remove_V (ha n hn) (show 1/2 < c.re by linarith) hy' u).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp,add_mul,add_mul,add_mul,add_mul]
  have h₁ : (n:ℝ)+1 ≤ ((n:ℝ)+1)^3 := le_self_pow₀ (by simp) (by decide)
  have h₂ : (1:ℝ) ≤ (1+Real.log N)^3 := one_le_pow₀
    (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have h₃ := (mul_le_mul_of_nonneg_left h₁ ht).trans
    (le_mul_of_one_le_right (by positivity) h₂)
  unfold T at *
  nlinarith [show 0 ≤ ((n:ℝ)+1)^3 * (1+Real.log N)^3 by positivity]
end OddSite28.EC
end

noncomputable section
namespace OddSite28.EC
open GaussianFoundations.EllipticCurves
open Conjectures.Bsd.SeedEc (Env)
open FlipHarm.Conductor Finset Filter ShortPhase.PrimePair.OddEuler


def weights (n : ℕ) (x : ℝ) : Multiset ℂ :=
  (range (n+1)).val.map fun j : ℕ => Complex.exp (((n:ℂ)-2*j) * x * Complex.I)

lemma tr_weights (n j : ℕ) (x : ℝ) :
    (tr n (j*x) : ℂ) = ((weights n x).map (· ^ j)).sum := by
  exact (FlipHarm.Conductor.angles n j x).symm

lemma weights_norm (n : ℕ) (x : ℝ) : ∀ z ∈ weights n x, ‖z‖ ≤ 1 := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
  simp [Complex.norm_exp, Complex.mul_re,Complex.mul_im]

lemma uniform_factors (e : Env) (a : ℕ → ℝ → ℂ) (θ : ℕ → ℝ)
    (ht : ∀ p : Nat.Primes, p ∉ e.bad → θ p.val = t e p)
    (h : Holds (E e))
    (hu : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j → ∀ n : ℕ,
      a n (j*Real.log p) = (tr n (j*θ p) : ℂ)) :
    ∃ B : Finset Nat.Primes, ∀ p : Nat.Primes, p ∉ B → ∀ n : ℕ, Odd n →
      ∀ s : ℂ, 1 < s.re → factorAt (a n) p.val s = f e n (spec p) s := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hu
  have fin : {p : Nat.Primes | p.val < N}.Finite :=
    (Set.finite_Iio N).preimage (f := Subtype.val) Subtype.val_injective.injOn
  refine ⟨e.bad ∪ fin.toFinset,fun p hp n _ s hs => ?_⟩
  rw [Finset.mem_union,Set.Finite.mem_toFinset] at hp
  have hg : p ∉ e.bad := fun m => hp (Or.inl m)
  have hl : N ≤ p.val := le_of_not_gt fun m => hp (Or.inr m)
  obtain ⟨hn,hg',_⟩ := local_trace _ h p (SymRep.twisted_good e ⟨p,hg⟩)
  have hw (j : ℕ+) : a n ((j:ℕ)*Real.log p.val) =
      ((weights n (t e p)).map (· ^ (j:ℕ))).sum := by
    rw [hN p.val hl p.property j j.property n,ht p hg,tr_weights]
  have v := GaussianFoundations.Zeros.factorAt_roots p.property (weights_norm n (t e p)) hw
    (s := s) (by linarith)
  rw [f,symmetricFactor,ite_eq_left hg',hn]
  rw [weights,Multiset.map_map] at v
  exact v

theorem fixed_raw (e : Env) (a : ℕ → ℝ → ℂ) (θ : ℕ → ℝ)
    (ht : ∀ p : Nat.Primes, p ∉ e.bad → θ p.val = t e p)
    (h : Holds (E e))
    (hu : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j → ∀ n : ℕ,
      a n (j*Real.log p) = (tr n (j*θ p) : ℂ))
    (ha : ∀ n : ℕ, Odd n → ∀ ξ, ‖a n ξ‖ ≤ (n:ℝ)+1)
    {K : ℝ} (hk : 0 ≤ K) (hg : PrimitiveGrowth a K) : RawGrowth e := by
  obtain ⟨B,hB⟩ := uniform_factors e a θ ht h hu
  exact to_raw e a B ha hB hk hg
end OddSite28.EC
end

noncomputable section
namespace OddSite28.EC
open Conjectures.Bsd.SeedEc (Env)
open FlipHarm.Conductor Filter FlipReduction

/-- Choose a total extension of the canonical angle, used only on primes. -/
def theta (e : Env) (p : ℕ) : ℝ :=
  if hp : p.Prime then t e ⟨p,hp⟩ else 0

lemma theta_eq (e : Env) (p : Nat.Primes) : theta e p.val = t e p := by
  rcases p with ⟨p,hp⟩
  exact dif_pos hp

def ArithmeticInput (e : Env) : Prop :=
  ∃ (a : ℕ → ℝ → ℂ) (K : ℝ), 0 ≤ K ∧
    (∀ n : ℕ, Odd n → ∀ ξ, ‖a n ξ‖ ≤ (n:ℝ)+1) ∧
    (∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j → ∀ n : ℕ,
      a n (j*Real.log p) = (tr n (j*theta e p) : ℂ)) ∧
    PrimitiveGrowth a K

theorem raw_of_arithmetic (e : Env) (h : GaussianFoundations.EllipticCurves.Holds (E e))
    (g : ArithmeticInput e) : RawGrowth e := by
  obtain ⟨a,K,hk,ha,hu,hg⟩ := g
  exact fixed_raw e a (theta e) (fun p _ => theta_eq e p) h hu ha hk hg

theorem pair_of_arithmetic (rh : RiemannHypothesis) (h : GaussianFoundations.EllipticCurves.Theorems.{0})
    (g : ShortPhase.Symmetric.Restricted ArithmeticInput) : FlipGoal ∧ ClearGoal := by
  apply pair29 rh h
  intro e hr hs hu
  let : (E e).IsElliptic := ShortPhase.PrimePair.OddEuler.SymRep.twisted_Q e
  exact raw_of_arithmetic e (h ℚ (E e)) (g e hr hs hu)
end OddSite28.EC
end

theorem OddSite28.EC.pair_site (rh : RiemannHypothesis)
    (g : ShortPhase.Symmetric.Restricted OddSite28.EC.ArithmeticInput) :
    FlipReduction.FlipGoal ∧ FlipReduction.ClearGoal :=
  OddSite28.EC.pair_of_arithmetic rh GaussianFoundations.Fourth.elliptic_curves g
end

-- ConductorBridge30.lean
section
noncomputable section
namespace FlipHarm.Conductor
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
open Conjectures.Bsd.SeedEc (Env)
open OddSite28.EC (theta ArithmeticInput)

structure LiftInput (θ : ℕ → ℝ) (G : Type) [One G] [TopologicalSpace G] where
  μ : Measure ℝ
  small : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 → μ K < ⊤
  atoms : ∀ k : ℕ, k ≠ 0 → μ {Real.log k} = ENNReal.ofReal (ArithmeticFunction.vonMangoldt k)
  ψ : ℕ → G → ℂ
  a : ℕ → ℝ → ℂ
  r : ℕ → ℂ
  z : ℕ → ℝ → ℕ
  hu : ∀ n g, ‖ψ n g‖ ≤ ((n+1 : ℕ) : ℝ)
  one : ∀ n, ψ n 1 = ((n+1 : ℕ) : ℂ)
  hψ : ∀ j, Continuous (ψ j)
  ha : ∀ n, Measurable (a n)
  hbnd : ∀ n y, ‖a n y‖ ≤ ‖ψ n 1‖
  mx : ∀ n, Maximum (fun i => ψ (powers n i)) (fun i => z (powers n i))
  eq : ∀ n, ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ Ioi 0 →
      HasSum (fun t => (z n t : ℂ) * transform (fun y => (b y : ℂ)) t) (packet μ (a n) (r n) b)
  frob : ℕ → G
  R : G → G → Prop
  dense : ∀ N : ℕ, Dense {g | ∃ p ≥ N, p.Prime ∧ R (frob p) g}
  hs : ∀ n, ∀ᶠ p in atTop, p.Prime → ∀ g, R (frob p) g → ψ n g = (tr n (θ p) : ℂ)
  hb : ∀ n : ℕ, n ≤ 2 → ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j →
      (a n (j*Real.log p)).re = tr n (j*θ p)
  η : ℝ → ℝ
  q : ℝ → ℝ
  hc : ∀ c t, ContDiff ℝ ∞ (wave η c t) ∧ HasCompactSupport (wave η c t)
  cont : Continuous η
  hk : HasCompactSupport η
  he : ∀ y, 0 ≤ η y
  hf : ∀ c t γ, (transform (wave η c t) γ).re = q (γ-t)*c
  hq : ∀ y, 0 ≤ q y
  hw : ∀ {y}, |y| ≤ 1 → 1 ≤ q y
  z₀ : ℝ → ℕ
  four : ∀ n, Maximum ![(fun _ : G => (1:ℂ)),(fun _ => 1),ψ 1,ψ n] ![z₀,z₀,z 1,z n]
  hz : ∀ n t, Summable fun γ => (z n γ : ℝ) * q (γ-t)
  hD : ∃ d : ℝ, ∀ t, atHeight q z₀ t ≤ d * Real.log (2+|t|)
  H : ℕ → ℂ → ℂ
  D : ℕ → ℂ → ℂ
  E : ℕ → ℂ → ℂ
  st : ∀ n u, Summable fun γ => (z n γ : ℂ)*term γ u
  sd : ∀ n u, Summable fun γ => (z n γ : ℂ)*tangent γ u
  dl : ∀ n, ∀ u : ℂ, u.im ≠ 0 → HasDerivAt (natLog (z n)) (natPole (z n) u) u
  dh : ∀ n, ∀ s : ℂ, 0 < s.re → HasDerivAt (H n) (D n s) s
  dd : ∀ n, ∀ s : ℂ, 0 < s.re → HasDerivAt (D n) (E n s) s
  de : ∀ n, ∀ s : ℂ, 1/2 ≤ s.re → ‖E n s‖ ≤ 16*((n:ℝ)+1)
  formula : ∀ n, Odd n → ∃ B A : ℂ, ∀ s : ℂ, 1 < s.re →
      natLog (z n) (up s) = LSeries (coeff (a n)) s + H n s + B*s + A

set_option maxHeartbeats 2500000 in
theorem arithmetic {e : Env} {G : Type} [One G] [TopologicalSpace G]
    (l : LiftInput (theta e) G) : ArithmeticInput e := by
  obtain ⟨d,hd⟩ := l.hD
  have hK := (cost_pos (atHeight l.q (l.z 1) 0 + 8*capCost l.η) 0 d).le
  have hpr : 0 ≤ eulerPrice := by unfold eulerPrice;linarith [eulerCost_nonneg]
  have hbound (n : ℕ) (y : ℝ) : ‖l.a n y‖ ≤ (n:ℝ)+1 := by
    simpa using (l.hbnd n y).trans (l.hu n 1)
  refine ⟨l.a,_,windowCost_nonneg hK hpr,fun n _ => hbound n,
    uniform_atoms l.μ l.small l.atoms l.ψ l.a l.r l.z l.hu l.hψ l.ha l.hbnd l.mx l.eq
      l.frob l.R l.dense _ l.hs l.hb,?_⟩
  intro n hn L hg hv N hN c hc hi y hy
  have hp : 1 ≤ n := by obtain ⟨k,hk⟩ := hn;omega
  have h := direct_count (φ:=l.ψ 1) (ψ:=l.ψ n) l.η l.q l.hc l.cont l.hk l.he l.hf
    l.hq l.hw n hp (fun g => by have hx := l.hu 1 g; norm_num at hx; exact hx)
    (fun g => by simpa using l.hu n g) (by norm_num [l.one]) (by simp [l.one])
    (l.hψ 1) (l.hψ n) l.frob l.R l.dense (by
      filter_upwards [l.hs 1,l.hs n] with p h₁ h₂ hprime g hconj
      exact ⟨theta e p,by rw [h₁ hprime g hconj,Complex.ofReal_re,tr_one];ring,
        by rw [h₂ hprime g hconj,Complex.ofReal_re]⟩)
    _ _ _ (l.four n) (l.hz n) hd
  obtain ⟨B,A,form⟩ := l.formula n hn
  exact native_growth hK (hbound n) h (l.st n) (l.sd n) (l.dl n) (l.dh n)
    (l.dd n) (l.de n) form hg hv hN c hc hi y hy

def HasInput (e : Env) : Prop :=
  ∃ (G : Type) (u : One G) (v : TopologicalSpace G), Nonempty (@LiftInput (theta e) G u v)

theorem pair_from_input (rh : RiemannHypothesis) (site : GaussianFoundations.EllipticCurves.Theorems.{0})
    (h : ShortPhase.Symmetric.Restricted HasInput) :
    FlipReduction.FlipGoal ∧ FlipReduction.ClearGoal := by
  apply OddSite28.EC.pair_of_arithmetic rh site
  intro e hr hs hn
  obtain ⟨G,u,v,⟨l⟩⟩ := h e hr hs hn
  exact arithmetic l

end FlipHarm.Conductor
end
end

-- ConductorProject30.lean
section
/- Alternative site projection. Requires the declarations of ConductorBridge30
after importing SiteFixed28 in place of VerifySite29, plus LiftSeries29 and ArchSite28. -/
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences.Lift
open Set hiding unit
open Systems hiding frobAt
open Filter Topology MeasureTheory Zeros FlipHarm.Conductor
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (𝒢 : Lift G) [𝒢.Analytic]

theorem maximum_fixed {ι : Type} [Fintype ι] (φ : ι → G → ℂ)
    (hφ : ∀ i, IsChar ⊤ (φ i) ∧ Continuous (φ i)) :
    FlipHarm.Conductor.Maximum φ (fun i => 𝒢.zeros (φ i)) := by
  obtain ⟨z,form,mx⟩ := Analytic.out (𝒢:=𝒢) φ hφ
  have hz : z = (fun i => 𝒢.zeros (φ i)) := funext fun i => (form i).zeros_eq.symm
  rw [hz] at mx
  exact mx

set_option maxHeartbeats 2500000 in
theorem as_input [𝒢.IsDense] {θ : ℕ → ℝ} {ψ : ℕ → G → ℂ} {a : ℕ → ℝ → ℂ}
    (s : 𝒢.Series θ ψ a) : Nonempty (LiftInput θ G) := by
  obtain ⟨η,w⟩ := exists_window
  have one : IsUnitary ⊤ (1 : G → ℂ) 1 := by
    simpa only [unit_top] using (isUnitary_unit (H := (⊤ : Subgroup G)) isOpen_univ)
  have formula {ρ : G → ℂ} {m : ℕ} (u : IsUnitary ⊤ ρ m) :
      𝒢.HasFormula ρ (𝒢.zeros ρ) := Classical.epsilon_spec (𝒢.exists_formula ⟨u.1,u.2⟩)
  have o := s.obeys
  have u := s.unitary
  have b (n : ℕ) : ∀ y, ‖a n y‖ ≤ (n:ℝ)+1 := by
    intro y
    simpa using ((o n).bound y).trans ((u n).le 1)
  refine ⟨{
    μ := primeMeasure
    small := fun K => primeMeasure_lt_top
    atoms := fun k => primeMeasure_log
    ψ := ψ
    a := a
    r := fun n => mult ⊤ (ψ n) 1
    z := fun n => 𝒢.zeros (ψ n)
    hu := fun n => (u n).le
    one := fun n => (u n).one
    hψ := fun n => (u n).continuous
    ha := fun n => (o n).measurable
    hbnd := fun n => (o n).bound
    mx := fun n => 𝒢.maximum_fixed (fun i => ψ (powers n i))
      (fun i => ⟨(u (powers n i)).1,(u (powers n i)).2⟩)
    eq := fun i _ h₁ h₂ h₃ => (o i).eq h₁ h₂ h₃
    frob := 𝒢.frob
    R := IsConj
    dense := IsDense.out (𝒢:=𝒢)
    hs := s.values
    hb := by
      intro n _
      filter_upwards [s.powers n] with p hp h j hj
      rw [hp h j hj,Complex.ofReal_re]
    η := η
    q := cosine η
    hc := contDiff_and_hasCompactSupport_wave w
    cont := w.smooth.continuous
    hk := w.compact
    he := w.nonneg
    hf := transform_truncatedCharacter w
    hq := w.cosine_nonneg
    hw := w.one_le
    z₀ := 𝒢.zeros 1
    four := by
      intro n
      let ρ := ![(1:G → ℂ),1,ψ 1,ψ n]
      have v : ∀ i, IsUnitary ⊤ (ρ i) (![1,1,2,n+1] i) :=
        Fin.forall_fin_succ.2 ⟨one,Fin.forall_fin_succ.2 ⟨one,Fin.forall_fin_two.2 ⟨u 1,u n⟩⟩⟩
      have H := 𝒢.maximum_fixed ρ (fun i => ⟨(v i).1,(v i).2⟩)
      have ez : (fun i => 𝒢.zeros (ρ i)) = ![𝒢.zeros 1,𝒢.zeros 1,𝒢.zeros (ψ 1),𝒢.zeros (ψ n)] := by
        funext i;fin_cases i <;> rfl
      rw [ez] at H
      exact H
    hz := fun n t => ((near_le w (o n)).choose_spec t).1
    hD := by
      obtain ⟨D,hd⟩ := near_le w (formula one).choose_spec.1
      exact ⟨D,fun t => (hd t).2⟩
    H := fun n => LFun.arch LFun.k0 (a n)
    D := fun n => LFun.arch LFun.k1 (a n)
    E := fun n => LFun.arch LFun.k2 (a n)
    st := fun n => (o n).formula.sparse.summable_mul LFun.small_logElem
    sd := fun n => (o n).formula.sparse.summable_mul LFun.small_pole
    dl := fun n _ hu => (o n).formula.sparse.hasDerivAt_logProd hu
    dh := fun n _ hs => LFun.hasDerivAt_archimedean_k0 (o n).measurable (b n) hs
    dd := fun n _ hs => LFun.hasDerivAt_archimedean_k1 (o n).measurable (b n) hs
    de := fun n => LFun.arch_k2_half _ (a n) (b n)
    formula := by
      intro n hn
      obtain ⟨B,A,F⟩ := (o n).formula.second
      simp only [s.zeroOdd n hn,Nat.cast_zero,zero_mul,zero_add] at F
      exact ⟨B,A,F⟩
  }⟩
end GaussianFoundations.SlidingFunctions.Consequences.Lift
end

noncomputable section
namespace OddSite28.EC
open GaussianFoundations.SlidingFunctions.Consequences
open Conjectures.Bsd.SeedEc (Env)
open ShortPhase.PrimePair.OddEuler
open FlipHarm.Conductor

theorem input_of_lift (e : Env) : HasInput e := by
  letI : (E e).IsElliptic := SymRep.twisted_Q e
  apply with_shared_lift
  intro G _ _ _ 𝒢 _ _ systems
  obtain ⟨ψ,a,sys⟩ := systems (E e) inferInstance
  exact ⟨G,inferInstance,inferInstance,𝒢.as_input sys⟩

theorem raw_of_lift (e : Env) : RawGrowth e := by
  letI : (E e).IsElliptic := SymRep.twisted_Q e
  obtain ⟨G,u,v,⟨l⟩⟩ := input_of_lift e
  exact raw_of_arithmetic e (GaussianFoundations.Fourth.elliptic_curves ℚ (E e)) (arithmetic l)

end OddSite28.EC
end
end




/- Site-only candidate. Requires checking all upstream bindings. -/
theorem OddSite28.EC.pair29_site : FlipReduction.FlipGoal ∧ FlipReduction.ClearGoal :=
  OddSite28.EC.pair29 GaussianFoundations.Main.riemann GaussianFoundations.Fourth.elliptic_curves
    (fun e _ _ _ => OddSite28.EC.raw_of_lift e)
