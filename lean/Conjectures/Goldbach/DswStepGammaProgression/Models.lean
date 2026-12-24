import Conjectures.Goldbach.DswStepGammaProgression.WeakField
import Conjectures.Goldbach.DswStepGammaProgression.Assembly

/- MobiusStep -/
section
noncomputable section
open Finset Polynomial GammaBezoutAux GammaDwork GammaProg.RH
open scoped Classical
namespace GammaProg.Orbit

variable {K : Type} [Field K] [Fintype K] {n d : ℕ}

lemma vectors (n : ℕ) (W : K[X] → ℤ) :
    ∑ A : M K n, W A.val = ∑ v : Fin n → K, W (stdMon v) := by
  rw [sum_monic,sum_mon_vec]

lemma signed_zero (W : K[X] → ℤ) : signed 0 W = W 1 := by
  rw [signed,vectors 0 (fun z => imob K z * W z)]
  simp [stdMon,stdLow,imob]

def extend (n : ℕ) (W : K[X] → ℤ) (z : K[X]) :=
  ∑ v : Fin n → K, W (z * stdMon v)

lemma weighted [DecidableEq K] (hd : d ≤ n) (W : K[X] → ℤ) :
    signed d (extend (n-d) W) = ∑ y ∈ mon n, (∑ t ∈ (mon d).filter (fun t => t ∣ y),
      imob K t) * W y := by
  simp_rw [sum_mul,sum_filter]
  rw [sum_comm,signed,sum_monic d (fun t => imob K t * extend (n-d) W t)]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hm,hd'⟩ := mem_mon_iff.mp ht
  rw [← sum_filter,extend,← sum_mon_vec (n-d) (fun b => W (t*b)),mul_sum]
  apply sum_bij (fun b _ => t*b)
  · intro b hb
    obtain ⟨hb,hbd⟩ := mem_mon_iff.mp hb
    rw [mem_filter,mem_mon_iff]
    refine ⟨⟨hm.mul hb,?_⟩,dvd_mul_right t b⟩
    rw [natDegree_mul hm.ne_zero hb.ne_zero,hd',hbd,Nat.add_sub_of_le hd]
  · exact fun _ _ _ _ he => mul_left_cancel₀ hm.ne_zero he
  · intro y hy
    rw [mem_filter,mem_mon_iff] at hy
    obtain ⟨⟨hy,hn⟩,b,rfl⟩ := hy
    have hb := hm.of_mul_monic_left hy
    rw [natDegree_mul hm.ne_zero hb.ne_zero,hd'] at hn
    exact ⟨b,mem_mon_iff.mpr ⟨hb,by omega⟩,rfl⟩
  · exact fun _ _ => rfl

lemma signed_recurrence (hn : 0 < n) (W : K[X] → ℤ) :
    signed n W = -∑ i ∈ range n, signed i (extend (n-i) W) := by
  have hh : (∑ i ∈ range (n+1), signed i (extend (n-i) W)) = 0 := by
    rw [sum_congr rfl (fun i hi => weighted (Nat.le_of_lt_succ (mem_range.mp hi)) W),sum_comm]
    refine sum_eq_zero fun y hy => ?_
    obtain ⟨hm,he⟩ := mem_mon_iff.mp hy
    have ho : y ≠ 1 := by rintro rfl; simp at he; omega
    rw [← sum_mul,← he]
    apply mul_eq_zero_of_left
    apply Int.cast_injective (α:=ℂ)
    simpa only [mu_eq,imob,Int.cast_sum,Int.cast_zero,ite_eq_right ho] using cancel_mu hm
  have hu : extend 0 W = W := by
    funext z
    simp [extend,stdMon,stdLow]
  rw [sum_range_succ,Nat.sub_self,hu,add_comm] at hh
  exact eq_neg_of_add_eq_zero_left hh
end Orbit
end GammaProg
end
end

/- Orbit -/
section
-- Adapted from DswStepPerturbedSawinSum/Cancellation by @xiao-qiu-qiu 10423e4295.

/- Orbit -/
section
open GammaDwork Finset Function Polynomial GammaProg.RH
open scoped Classical
noncomputable section
namespace GammaProg.Orbit

variable {K L : Type} [Field K] [Field L] [Fintype L] {I : Type} [Fintype I]

lemma agree {A : Type} {u v : Fintype A} :
    @Finset.univ A u = @Finset.univ A v := by
  rw [Subsingleton.elim u v]

def test (f : K →+* L) (g a : K[X]) (W : Polynomial (MvPolynomial I K)) (z : L[X]) : ℤ :=
  ∑ u : I → L, if g.map f ∣ z * W.map (MvPolynomial.eval₂Hom f u) - a.map f
    then (1:ℤ) else 0

def addFactor (j : ℕ) (W : Polynomial (MvPolynomial I K)) :
    Polynomial (MvPolynomial (Fin j ⊕ I) K) :=
  stdMon (n:=j) (fun i => MvPolynomial.X (Sum.inl i)) *
    W.map (MvPolynomial.rename (R:=K) Sum.inr).toRingHom

lemma test_add (f : K →+* L) (g a : K[X]) (j : ℕ) (W : Polynomial (MvPolynomial I K)) :
    extend j (test f g a W) = test f g a (addFactor j W) := by
  funext z
  unfold extend test
  rw [← Fintype.sum_prod_type']
  symm
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin j) I L)]
  apply Finset.sum_congr agree
  intro u _
  have hc : (MvPolynomial.eval₂Hom f u).comp
      (MvPolynomial.rename (R:=K) (@Sum.inr (Fin j) I)).toRingHom =
      MvPolynomial.eval₂Hom f (u ∘ Sum.inr) :=
    RingHom.ext (fun x => MvPolynomial.eval₂Hom_rename _ _ _ _)
  rw [addFactor,Polynomial.map_mul,map_stdMon,Polynomial.map_map,hc]
  simp only [MvPolynomial.eval₂Hom_X',← mul_assoc]
  rfl

def equations (g a : K[X]) (W : Polynomial (MvPolynomial I K)) (i : ℕ) :=
  (Polynomial.modByMonic (W - a.map MvPolynomial.C) (g.map MvPolynomial.C)).coeff i

lemma test_one (f : K →+* L) {g : K[X]} (hg : g.Monic) (a : K[X])
    (W : Polynomial (MvPolynomial I K)) :
    test f g a W 1 = (Nat.card (solutionSet f (equations g a W)) : ℤ) := by
  have h (u : I → L) :
      (∀ i, MvPolynomial.eval₂Hom f u (equations g a W i) = 0) ↔
      g.map f ∣ W.map (MvPolynomial.eval₂Hom f u) - a.map f := by
    have hf : (MvPolynomial.eval₂Hom f u).comp MvPolynomial.C = f :=
      RingHom.ext fun x => MvPolynomial.eval₂Hom_C f u x
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd (hg.map f),Polynomial.ext_iff]
    simp only [equations,← Polynomial.coeff_map,
      Polynomial.map_modByMonic _ (hg.map MvPolynomial.C),Polynomial.map_sub,
      Polynomial.map_map,hf,Polynomial.coeff_zero]
  rw [Nat.card_eq_fintype_card]
  unfold solutionSet
  rw [Fintype.card_subtype]
  simp only [test,one_mul,Finset.sum_boole,h]

variable {p b j : ℕ} [Fact p.Prime]

lemma dilated {A : Type} (P : A → MvPolynomial I (FExt p b 1)) (hb : 1 ≤ b)
    (hj : 1 ≤ j) : integerOrbits (fun s => geoCount P (j*s)) := by
  let V (s : ℕ) := univ.image (toGeometric P (j*s))
  apply orbits_of_fixed ((geoFrob P hb)^[j]) V
  · intro s hs x
    unfold IsPeriodicPt
    rw [← Function.iterate_mul]
    change _ ↔ IsPeriodicPt (geoFrob P hb) (j*s) x
    rw [← periodic_iff P hb (Nat.mul_pos hj hs)]
    simp [V,Set.mem_range]
  intro s _
  have h : Injective (toGeometric P (j*s)) :=
    pushPoint_injective (f:=fqSubfieldIncl p b (j*s)) (P:=P)
      (FqSubfield p b (j*s)).subtype rfl
  dsimp only [V,geoCount]
  rw [Finset.card_image_of_injective _ h,card_univ,Nat.card_eq_fintype_card]

def push (e : K ≃+* FExt p b 1) (g a : K[X]) (n : ℕ) (W : Polynomial (MvPolynomial I K))
    (s : ℕ) : ℤ :=
  signed n (test ((fqSubfieldIncl p b s).comp e.toRingHom) g a W)

lemma integral_push (e : K ≃+* FExt p b 1) (hb : 1 ≤ b) (hj : 1 ≤ j)
    {g : K[X]} (hg : g.Monic) (a : K[X]) (n : ℕ) (W : Polynomial (MvPolynomial I K)) :
    IntegralTrace (fun s => push e g a n W (j*s)) := by
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      let P := equations g a W
      refine (show IntegralTrace (fun s => geoCount (fun i => (P i).map e.toRingHom) (j*s))
        from integral_zeta (dilated _ hb hj)).congr ?_
      intro s _
      rw [push,signed_zero,test_one _ hg]
      exact (geoCount_congr (s:=j*s) P e.toRingHom
        ((fqSubfieldIncl p b (j*s)).comp e.toRingHom) (RingEquiv.refl _) rfl).symm
    have h := IntegralTrace.sum (range n) (fun i s => push e g a i (addFactor (n-i) W) (j*s))
      (fun i hi => ih i (mem_range.mp hi) _)
    refine h.neg.congr ?_
    intro s _
    simp only [push,signed_recurrence (Nat.pos_of_ne_zero hn),test_add]

lemma push_one [Fintype K] (e : K ≃+* FExt p b 1) {g : K[X]} (hg : g.Monic)
    (a : K[X]) (n : ℕ) (W : Polynomial (MvPolynomial I K)) :
    push e g a n W 1 = signed n (test (RingHom.id K) g a W) := by
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      let P := equations g a W
      rw [push,signed_zero,signed_zero,test_one _ hg,test_one _ hg]
      rw [← geoCount_congr (s:=1) P e.toRingHom
        ((fqSubfieldIncl p b 1).comp e.toRingHom) (RingEquiv.refl _) rfl]
      exact geoCount_congr P e.toRingHom (RingHom.id K) e rfl
    rw [push,signed_recurrence (Nat.pos_of_ne_zero hn),signed_recurrence
      (Nat.pos_of_ne_zero hn) (test (RingHom.id K) g a W)]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [test_add,test_add]
    exact ih i (mem_range.mp hi) _

def sequence (e : K ≃+* FExt p b 1) (r d : ℕ) (g a : K[X]) : ℕ → ℤ :=
  push e g a (r-d) (stdMon (n:=d) (MvPolynomial.X (R:=K)))

theorem integral (e : K ≃+* FExt p b 1) (hb : 1 ≤ b) (hj : 1 ≤ j)
    {g : K[X]} (hg : g.Monic) (a : K[X]) (r d : ℕ) :
    IntegralTrace (fun s => sequence e r d g a (j*s)) :=
  integral_push e hb hj hg a _ _

theorem value (e : K ≃+* FExt p b 1) (r d : ℕ) (g a : K[X]) (s : ℕ) :
    sequence e r d g a s =
      let f := (fqSubfieldIncl p b s).comp e.toRingHom
      signedClass r d (g.map f) (a.map f) := by
  unfold sequence push signedClass test
  simp only [map_stdMon,MvPolynomial.eval₂Hom_X']
  apply congrArg (signed (r-d))
  funext z
  let φ := (fqSubfieldIncl p b s).comp e.toRingHom
  rw [vectors d (fun D => if g.map φ ∣ z * D - a.map φ then (1:ℤ) else 0)]
  exact sum_congr agree fun _ _ => rfl

theorem base [Fintype K] (e : K ≃+* FExt p b 1) {g : K[X]} (hg : g.Monic)
    (a : K[X]) (r d : ℕ) :
    sequence e r d g a 1 = signedClass r d g a := by
  rw [sequence,push_one _ hg]
  unfold signedClass test
  simp only [map_stdMon,MvPolynomial.eval₂Hom_X',Polynomial.map_id]
  apply congrArg (signed (r-d))
  funext z
  rw [vectors d (fun D => if g ∣ z * D - a then (1:ℤ) else 0)]
  exact sum_congr agree fun _ _ => rfl

end GammaProg.Orbit
end
end
end

/- Tower -/
section
/- Extension argument adapted from the Growth section of DswStepPerturbedSawinSum.Cancellation
   by @xiao-qiu-qiu, 10423e4295, now using uniformity in every characteristic. -/
noncomputable section
open Finset Polynomial GammaDwork GammaBezoutAux GammaProg.RH
open scoped Classical
namespace GammaProg.Orbit

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {g a : K[X]} {p b m s d : ℕ} [Fact p.Prime]

def Growth (S : ℝ) (s : ℕ) (T : ℕ → ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 1 ≤ n → |(T n:ℝ)| ≤ C*(S^(s+1))^n

theorem growth (e : K ≃+* FExt p b 1) (hb : 1 ≤ b)
    (hm : 2 ≤ m) (hd : d < m)
    (hg : g ∈ mon m) (hs : Squarefree g) (ha : IsCoprime a g) :
    Growth (Real.sqrt (Fintype.card K)) s (sequence e (m+s) d g a) := by
  obtain ⟨B,hB,h⟩ := Fiber.all_fields p hm hd s
  refine ⟨B,hB,?_⟩
  intro j hj
  let L := FExt p b j
  let f : K →+* L := (fqSubfieldIncl p b j).comp e.toRingHom
  have hk : Fintype.card K = p^b := by
    simpa only [mul_one] using (Fintype.card_congr e.toEquiv).trans
      (card_fqSubfield p b 1 hb le_rfl)
  have hcard : Fintype.card L = Fintype.card K ^ j := by
    rw [hk,← pow_mul]
    exact card_fqSubfield p b j hb hj
  have hq : Real.sqrt (Fintype.card L) = Real.sqrt (Fintype.card K) ^ j := by
    rw [hcard,Nat.cast_pow,PhasePath.sqrt_pow _ _ (by positivity)]
  obtain ⟨hmon,hdeg⟩ := mem_mon_iff.mp hg
  have hgL : g.map f ∈ mon m :=
    mem_mon_iff.mpr ⟨hmon.map f,by rw [natDegree_map,hdeg]⟩
  have hsL : Squarefree (g.map f) :=
    PerfectField.separable_iff_squarefree.mp (PerfectField.separable_iff_squarefree.mpr hs).map
  have hw := h L _ hgL hsL (a.map f) (ha.map (mapRingHom f))
  rw [hq,← pow_mul,Nat.mul_comm j,pow_mul] at hw
  rw [value]
  change |(signedClass (m+s) d (g.map f) (a.map f):ℝ)| ≤ _
  rwa [actual (show d ≤ m+s by omega)]

lemma growth_power {S : ℝ} {T : ℕ → ℤ} {j : ℕ} (hj : 1 ≤ j) (h : Growth S s T) :
    Growth (S^j) s (fun n => T (j*n)) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun n hn => ?_⟩
  have hb := h _ (Nat.mul_pos hj hn)
  simp only [← pow_mul] at hb ⊢
  rw [Nat.mul_assoc, Nat.mul_left_comm j]
  exact hb
end Orbit
end GammaProg
end
end

/- PowerData -/
section
-- Adapted from DswStepPerturbedSawinSum/Cancellation by @xiao-qiu-qiu 10423e4295.
/- FinitePowers -/
section
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GammaProg.Freq

variable {p : ℕ} [Fact p.Prime] {T : ℕ → ℤ} {n : ℕ}

lemma raw_powers {F : PS ℚ} {P Q : Polynomial ℚ}
    (h : IsZeta (fun n => (T n:ℚ)) F) (hQ : Q.coeff 0 = 1)
    (hF : (Q : PS ℚ)*F = (P : PS ℚ)) :
    ∃ (r s : ℕ) (α : Fin r → ℂ_[p]) (β : Fin s → ℂ_[p]),
      ∀ k, 1 ≤ k → (T k:ℂ_[p]) = (∑ i, α i ^ k) - ∑ i, β i ^ k := by
  let f := algebraMap ℚ ℂ
  have hc := h.map f
  have he (A : Polynomial ℚ) : PowerSeries.map f (A : PS ℚ) = (A.map f : PS ℂ) := by
    ext n
    rw [PowerSeries.coeff_map,Polynomial.coeff_coe,Polynomial.coeff_coe,Polynomial.coeff_map]
  have hm := congrArg (PowerSeries.map f) hF
  rw [map_mul,he,he] at hm
  have hq : (Q.map f).coeff 0 = 1 := by rw [Polynomial.coeff_map,hQ,map_one]
  have hp : (P.map f).coeff 0 = 1 := by
    have hv := congrArg PowerSeries.constantCoeff hm
    rw [map_mul,hc.1,mul_one,← PowerSeries.coeff_zero_eq_constantCoeff,Polynomial.coeff_coe,
      Polynomial.coeff_coe,hq] at hv
    exact hv.symm
  obtain ⟨r,α,_,ha⟩ := polynomial_zeta hq
  obtain ⟨s,β,_,hb⟩ := polynomial_zeta hp
  have hx := ha.mul hc
  rw [hm] at hx
  obtain ⟨e⟩ := PhasePath.cp_equiv p
  refine ⟨r,s,e.symm ∘ α,e.symm ∘ β,?_⟩
  intro k hk
  have hu := hx.same hb hk
  simp only [powers,sum_neg_distrib,map_intCast] at hu
  apply e.injective
  simp only [map_intCast,map_sub,map_sum,map_pow,Function.comp_apply,RingEquiv.apply_symm_apply]
  linear_combination hu

def count {I : Type} [Fintype I] (f : I → ℂ_[p]) (x : ℂ_[p]) := (univ.filter fun i => f i=x).card

def sums (s : Finset ℂ_[p]) (a : ℂ_[p] → ℕ) (n : ℕ) :=
  ∑ z ∈ s, (a z : ℂ_[p]) * z^n

lemma collect {I : Type} [Fintype I] (f : I → ℂ_[p]) (s : Finset ℂ_[p])
    (hs : ∀ i, f i ≠ 0 → f i ∈ s) (hn : 1 ≤ n) :
    sums s (count f) n = ∑ i, f i ^ n := by
  calc
    _ = ∑ z ∈ s, ∑ i : I, if f i = z then z^n else 0 := by
      apply sum_congr rfl
      intro z _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases hi : f i = 0
      · have hz : ∀ z : ℂ_[p], (if f i=z then z^n else 0) = 0 := by
          intro z
          split
          · subst z
            rw [hi,zero_pow (by omega : n ≠ 0)]
          · rfl
        rw [sum_eq_zero (fun z _ => hz z),hi,zero_pow (by omega : n ≠ 0)]
      rw [sum_eq_single_of_mem (f i) (hs i hi)]
      · simp
      exact fun z _ hz => ite_eq_right (Ne.symm hz)

def PowerData (T : ℕ → ℤ) (s : Finset ℂ_[p]) (a b : ℂ_[p] → ℕ) :=
  0 ∉ s ∧ (∀ z, a z = 0 ∨ b z = 0) ∧
    ∀ n, 1 ≤ n → (T n:ℂ_[p]) = sums s a n - sums s b n


theorem of_rational {F : PS ℚ} {P Q : Polynomial ℚ}
    (hz : IsZeta (fun n => (T n:ℚ)) F) (hQ : Q.coeff 0 = 1)
    (hF : (Q : PS ℚ)*F = (P : PS ℚ)) :
    ∃ (s : Finset ℂ_[p]) (a b : ℂ_[p] → ℕ), PowerData T s a b := by
  obtain ⟨r,k,α,β,he⟩ := raw_powers (p:=p) hz hQ hF
  let s := (univ.image α ∪ univ.image β).erase 0
  let a := count α
  let b := count β
  refine ⟨s,fun z => a z-b z,fun z => b z-a z,notMem_erase _ _,?_,?_⟩
  · intro z
    dsimp only
    omega
  intro n hn
  have hx := collect α s (fun i hi => mem_erase.mpr ⟨hi,
    mem_union_left _ (mem_image_of_mem α (mem_univ i))⟩) hn
  have hy := collect β s (fun i hi => mem_erase.mpr ⟨hi,
    mem_union_right _ (mem_image_of_mem β (mem_univ i))⟩) hn
  rw [he n hn,← hx,← hy]
  unfold sums
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  change (a z:ℂ_[p])*z^n - (b z:ℂ_[p])*z^n = _
  dsimp only
  rcases le_total (a z) (b z) with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
    ring

def factor (s : Finset ℂ_[p]) (a : ℂ_[p] → ℕ) :=
  ∏ z ∈ s, oneSubInvX z⁻¹ ^ a z

lemma linear_log (z : ℂ_[p]) : IsZeta (fun k => -z^k) (oneSubInvX z⁻¹) := by
  refine ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff,coeff_oneSubInvX_zero],?_⟩
  rw [mul_comm (logs _)]
  ext k
  rw [euler_derivative]
  rcases k with _|_|k
  · rw [coeff_oneSubInvX_mul_zero,logs_coeff,ite_eq_left rfl,Nat.cast_zero,zero_mul]
  · rw [coeff_oneSubInvX_mul_succ,logs_coeff,logs_coeff,coeff_oneSubInvX_one]
    simp
  · rw [coeff_oneSubInvX_mul_succ,logs_coeff,logs_coeff,inv_inv,
      coeff_oneSubInvX_of_two_le _ (by omega),mul_zero]
    simp only [Nat.succ_ne_zero,ite_false,pow_succ]
    ring

lemma power_log (z : ℂ_[p]) (n : ℕ) :
    IsZeta (fun k => -((n:ℂ_[p])*z^k)) (oneSubInvX z⁻¹ ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine IsZeta.of_coeff (by simp) ?_
    intro k
    by_cases hk : k = 0 <;> simp [PowerSeries.coeff_one,hk]
  | succ n ih =>
    rw [pow_succ]
    simpa only [Nat.cast_succ,add_mul,one_mul,neg_add] using ih.mul (linear_log z)

lemma factor_log (s : Finset ℂ_[p]) (a : ℂ_[p] → ℕ) :
    IsZeta (fun k => -sums s a k) (factor s a) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [factor,prod_empty,sums,sum_empty,pow_zero,Nat.cast_zero,zero_mul] using
      power_log (0:ℂ_[p]) 0
  | @insert z s hz ih =>
    simpa only [factor,prod_insert hz,sums,sum_insert hz,neg_add] using (power_log z (a z)).mul ih

end GammaProg.Freq
end
end

/- OrderData -/
section
open Finset Filter GammaDwork GammaProg.RH
open scoped Classical
noncomputable section
namespace GammaProg.Freq

variable {p : ℕ} [Fact p.Prime] {z x : ℂ_[p]} {m n : ℕ} {F G : PS ℂ_[p]}

def AtOrder (F : PS ℂ_[p]) (z : ℂ_[p]) (m : ℕ) : Prop :=
  ∃ h : ℕ → ℂ_[p], IsPadicEntire p h ∧ evalEntire h z ≠ 0 ∧
    F = oneSubInvX z ^ m * PowerSeries.mk h

lemma reassemble (F : PS ℂ_[p]) : PowerSeries.mk (fun n => PowerSeries.coeff n F) = F := by
  ext n
  rw [PowerSeries.coeff_mk]

theorem AtOrder.unique (hz : z ≠ 0) (h : AtOrder F z m) (h' : AtOrder F z n) : m = n := by
  obtain ⟨f,hf,ha,hb⟩ := h
  obtain ⟨g,hg,hc,hd⟩ := h'
  exact vanishingOrder_unique hf hg hz ha hc ((reassemble F).trans hb) ((reassemble F).trans hd)

theorem AtOrder.mul (hf : AtOrder F z m) (hg : AtOrder G z n) : AtOrder (F*G) z (m+n) := by
  obtain ⟨f,hu,hu',rfl⟩ := hf
  obtain ⟨g,hv,hv',rfl⟩ := hg
  refine ⟨_,hu.mul hv,?_,?_⟩
  · rw [evalEntire_mul hu hv]
    exact mul_ne_zero hu' hv'
  · rw [reassemble,pow_add,mul_mul_mul_comm]

lemma AtOrder.zero (hf : IsPadicEntire p (fun i => PowerSeries.coeff i F))
    (hz : evalEntire (fun i => PowerSeries.coeff i F) z ≠ 0) : AtOrder F z 0 :=
  ⟨_,hf,hz,by rw [reassemble,pow_zero,one_mul]⟩

lemma one_entire : IsPadicEntire p (fun n => PowerSeries.coeff n (1 : PS ℂ_[p])) := by
  simpa only [pow_zero] using isPadicEntire_coeff_oneSubInvX_pow (0:ℂ_[p]) 0

lemma one_ne (z : ℂ_[p]) :
    evalEntire (fun n => PowerSeries.coeff n (1 : PS ℂ_[p])) z ≠ 0 := by
  rw [evalEntire_def,tsum_eq_single 0]
  · simp
  intro n hn
  simp [PowerSeries.coeff_one,hn]

lemma AtOrder.one (z : ℂ_[p]) : AtOrder 1 z 0 := AtOrder.zero one_entire (one_ne z)

lemma AtOrder.pow (h : AtOrder F z m) (k : ℕ) : AtOrder (F^k) z (m*k) := by
  induction k with
  | zero => rw [pow_zero,Nat.mul_zero]; exact AtOrder.one z
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

lemma self_order (z : ℂ_[p]) (m : ℕ) : AtOrder (oneSubInvX z ^ m) z m :=
  ⟨_,one_entire,one_ne z,by rw [reassemble,mul_one]⟩

lemma other_order (hz : z ≠ 0) (hx : x ≠ z) : AtOrder (oneSubInvX x⁻¹) z⁻¹ 0 := by
  apply AtOrder.zero (isPadicEntire_coeff_oneSubInvX _)
  have hs : ∀ n : ℕ, n ∉ ({0,1} : Finset ℕ) →
      PowerSeries.coeff n (oneSubInvX x⁻¹) * (z⁻¹)^n = 0 := by
    intro n hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    rw [coeff_oneSubInvX_of_two_le _ (by omega),zero_mul]
  rw [evalEntire_def,tsum_eq_sum hs]
  simp only [sum_insert (by simp : (0:ℕ) ∉ ({1}:Finset ℕ)),sum_singleton,
    coeff_oneSubInvX_zero,coeff_oneSubInvX_one,inv_inv,pow_one,pow_zero,mul_one,neg_mul,
    ← sub_eq_add_neg]
  exact sub_ne_zero.mpr fun he => hx (by
    have h := congrArg (fun t => t*z) he
    simpa only [one_mul,mul_assoc,inv_mul_cancel₀ hz,mul_one] using h.symm)

lemma other_factors {s : Finset ℂ_[p]} (a : ℂ_[p] → ℕ) (hz : z ≠ 0) (hs : z ∉ s) :
    AtOrder (factor s a) z⁻¹ 0 := by
  induction s using Finset.induction_on with
  | empty => simpa only [factor,prod_empty] using AtOrder.one z⁻¹
  | @insert x s hx ih =>
    rw [mem_insert,not_or] at hs
    simpa only [factor,prod_insert hx,Nat.zero_mul,Nat.zero_add] using
      ((other_order hz (Ne.symm hs.1)).pow (a x)).mul (ih hs.2)

theorem factor_order {s : Finset ℂ_[p]} (a : ℂ_[p] → ℕ) (hz : z ≠ 0) (hs : z ∈ s) :
    AtOrder (factor s a) z⁻¹ (a z) := by
  have h := (self_order z⁻¹ (a z)).mul (other_factors a hz (notMem_erase z s))
  rw [factor,← mul_prod_erase _ _ hs]
  exact h

variable {U V : ℕ → ℂ_[p]} {T : ℕ → ℤ} {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ}

lemma zeta_eq (hf : IsZeta U F) (hg : IsZeta V G) (h : ∀ i, 1 ≤ i → U i = V i) :
    F = G := by
  have he : logs U = logs V := by
    ext i
    rw [logs_coeff,logs_coeff]
    split
    · rfl
    · exact h i (by omega)
  apply fredholm_eq_of_X_mul_derivative_eq hf.1 hg.1 hf.2
  rw [he,hg.2]

theorem match_orders (hf : IsZeta (fun k => -U k) F) (hg : IsZeta (fun k => -V k) G)
    (ht : ∀ i, 1 ≤ i → (T i:ℂ_[p]) = U i - V i) (hd : PowerData T s a b)
    (hs : z ∈ s) (hm : AtOrder F z⁻¹ m) (hn : AtOrder G z⁻¹ n) :
    a z = m-n ∧ b z = n-m := by
  have hz : z ≠ 0 := by rintro rfl; exact hd.1 hs
  have he : F * factor s b = G * factor s a := by
    apply zeta_eq (hf.mul (factor_log _ _)) (hg.mul (factor_log _ _))
    intro i hi
    have h := (ht i hi).symm.trans (hd.2.2 i hi)
    linear_combination -h
  have h₁ := hm.mul (factor_order b hz hs)
  rw [he] at h₁
  have h₂ := h₁.unique (inv_ne_zero hz) (hn.mul (factor_order a hz hs))
  rcases hd.2.1 z with h|h <;> omega
end Freq
end GammaProg
end
end
end

/- NuclearOrders -/
section
-- Adapted from DswStepPerturbedSawinSum/Traces and Spectral by @xiao-qiu-qiu 10423e4295.
/- NuclearFitting -/
section
open Module GammaDwork
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear

variable {K X Y : Type} [NontriviallyNormedField K]
variable [NormedAddCommGroup X] [NormedSpace K X]
variable [NormedAddCommGroup Y] [NormedSpace K Y]

def FixedKernel (S : X →L[K] X) (n : ℕ) : Prop :=
  ∀ x, (S^(n+1)) x = 0 → (S^n) x = 0

def Root (T : X →L[K] X) (z : K) (x : X) : Prop :=
  ∃ n : ℕ, ((1-z • T)^n) x = 0

lemma power_zero {S : X →L[K] X} {n m : ℕ} {x : X}
    (hn : (S^n) x = 0) (hm : n ≤ m) : (S^m) x = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm,pow_add,mul_apply_eq_comp,hn,map_zero]

lemma FixedKernel.lower {S : X →L[K] X} {n : ℕ} (h : FixedKernel S n)
    {m : ℕ} {x : X} (hx : (S^m) x = 0) : (S^n) x = 0 := by
  induction m generalizing x with
  | zero => exact power_zero hx (Nat.zero_le _)
  | succ m ih =>
    rw [pow_succ,mul_apply_eq_comp] at hx
    apply h
    rw [pow_succ,mul_apply_eq_comp]
    exact ih hx

lemma small_sub [CompleteSpace X] {A : X →L[K] X} (ha : ‖A‖ < 1) :
    Function.Bijective (1-A : X →L[K] X) := by
  rcases subsingleton_or_nontrivial X with hs | hn
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun x => ⟨x,Subsingleton.elim _ _⟩⟩
  have h := spectrum.mem_resolventSet_of_norm_lt
    (show ‖A‖ < ‖(1 : K)‖ by rwa [norm_one])
  rw [spectrum.mem_resolventSet_iff, map_one,
    ContinuousLinearMap.isUnit_iff_bijective] at h
  exact h

/- Solve the equation on the finite space containing the error. -/
lemma finite_perturbation (V : Submodule K X) [FiniteDimensional K V]
    (F : X →ₗ[K] X) (hi : Function.Injective F) (he : ∀ x, x - F x ∈ V) :
    Function.Surjective F := by
  have hv : ∀ x ∈ V, F x ∈ V := by
    intro x hx
    simpa using V.sub_mem hx (he x)
  have hh : Function.Injective (F.restrict hv) :=
    fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  intro x
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hh ⟨x-F x,he x⟩
  have hev : F v = x - F x := congrArg Subtype.val hv
  exact ⟨x + v,by rw [map_add,hev]; abel⟩

/- Factor out an invertible tail before using finite dimensionality. -/
lemma perturbation_bijective (V : Submodule K X) [FiniteDimensional K V]
    (S L : X →ₗ[K] X) (hl : Function.Bijective L) (hi : Function.Injective S)
    (he : ∀ x, L x - S x ∈ V) : Function.Bijective S := by
  let e := LinearEquiv.ofBijective L hl
  have hh := finite_perturbation V (S.comp e.symm.toLinearMap)
    (hi.comp e.symm.injective) (fun x => by
      have h := he (e.symm x)
      change e (e.symm x) - S (e.symm x) ∈ V at h
      rw [e.apply_symm_apply] at h
      exact h)
  refine ⟨hi,fun x => ?_⟩
  obtain ⟨y,hy⟩ := hh x
  exact ⟨e.symm y,hy⟩

variable {T : X →L[K] X} {V : Y →L[K] Y} {f : X →ₗ[K] Y} {z : K}

def roots (T : X →L[K] X) (z : K) : Submodule K X := by
  refine ⟨⟨⟨{x | Root T z x},?_⟩,?_⟩,?_⟩
  · rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨m+n,by rw [map_add,power_zero hm (Nat.le_add_right m n),
      power_zero hn (Nat.le_add_left n m),zero_add]⟩
  · exact ⟨0,map_zero _⟩
  · rintro c x ⟨n,hn⟩
    exact ⟨n,by rw [map_smul,hn,smul_zero]⟩

lemma FixedKernel.roots_eq {n : ℕ} (h : FixedKernel (1-z • T) n) :
    roots T z = ((1-z • T)^n).ker :=
  le_antisymm (fun _ ⟨_,hx⟩ => h.lower hx) (fun _ hx => ⟨n,hx⟩)

/- The map P may be taken continuous.  Its error factors through
   arbitrarily high powers of the shift. -/
def Resolved (T : X →L[K] X) (z : K) : Prop :=
  FiniteDimensional K (roots T z) ∧
  ∃ n, FixedKernel (1-z • T) n ∧ ∀ k : ℕ, ∃ P : X →L[K] X,
    ∀ x, Root T z (P x) ∧ ∃ w, x - P x = ((1-z • T)^k) w

section Nuclear
variable {p : ℕ} [Fact p.Prime] {I : Type} {w : I → PosReal}
variable {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}

lemma finite_rows (w : I → PosReal) (s : Finset I) :
    FiniteDimensional ℂ_[p] (truncProj (p := p) (w := w) s).range := by
  let V := (truncProj (p := p) (w := w) s).range
  let f : V →ₗ[ℂ_[p]] (s → ℂ_[p]) :=
    LinearMap.pi (fun i => (WeightedC0.coordCLM i.val).toLinearMap.comp V.subtype)
  refine FiniteDimensional.of_injective f ?_
  intro x y h
  apply Subtype.ext
  apply WeightedC0.ext
  intro i
  by_cases hi : i ∈ s
  · exact congrFun h ⟨i,hi⟩
  have hz (v : V) : v.val i = 0 := by
    obtain ⟨a,ha⟩ := v.property
    change truncProj s a = v.val at ha
    rw [← ha,truncProj_apply,ite_eq_right hi]
  rw [hz,hz]

theorem nuclear_bijective (hu : IsNuclear u) (hi : Function.Injective (1-u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)) :
    Function.Bijective (1-u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) := by
  obtain ⟨s,hs⟩ := hu.exists_finset_rowSup_le (show (0:ℝ) < 1/2 by norm_num)
  let A := (truncProj s).comp u
  have hsmall : ‖u - A‖ < 1 :=
    (norm_sub_truncProj_comp_le s u (by norm_num : (0:ℝ) ≤ 1/2) hs).trans_lt (by norm_num)
  letI := finite_rows (p := p) w s
  refine perturbation_bijective (truncProj (p := p) (w := w) s).range
    (1-u).toLinearMap (1-(u-A)).toLinearMap (small_sub hsmall) hi ?_
  intro x
  change x - (u x - A x) - (x - u x) ∈ _
  rw [show x - (u x - A x) - (x - u x) = A x by abel]
  exact ⟨u x,rfl⟩

lemma nuclear_power_error (hu : IsNuclear u) (k : ℕ) : IsNuclear (1 - (1-u)^k) := by
  induction k with
  | zero =>
    rw [pow_zero,sub_self]
    exact IsNuclear.zero
  | succ k ih =>
    have he : 1 - (1-u)^(k+1) = 1 - (1-u)^k + u * (1-u)^k := by
      rw [pow_succ',sub_mul,one_mul]
      abel
    rw [he]
    exact ih.add (hu.comp_right ((1-u)^k))

set_option maxHeartbeats 1200000 in
theorem resolved_of_fixed (hu : IsNuclear u) {z : ℂ_[p]} {m : ℕ}
    (hf : FiniteDimensional ℂ_[p] (genEigenspace u z m))
    (hm : FixedKernel (1-z • u) m) : Resolved u z := by
  let S := 1-z • u
  let E := genEigenspace u z m
  have hE : roots u z = E := hm.roots_eq
  refine ⟨by rw [hE]; exact hf, m,hm,fun k => ?_⟩
  obtain ⟨P,_,_,hp,_,_,_,hr,hid⟩ := exists_nuclear_proj E
  let n := m+k
  let A := S^n + P
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change (S^n) x + P x = 0 at hx
    have hxn : (S^n) x = -P x := eq_neg_of_add_eq_zero_left hx
    have hxE : x ∈ E := by
      have hmem : (S^n) x ∈ E := hxn.symm ▸ E.neg_mem (hr x)
      change (S^m) ((S^n) x) = 0 at hmem
      rw [← mul_apply_eq_comp,← pow_add] at hmem
      exact hm.lower hmem
    have hzero : (S^n) x = 0 :=
      power_zero (show (S^m) x = 0 from hxE) (Nat.le_add_right _ _)
    rwa [hzero,zero_add,hid x hxE] at hx
  have hb : Function.Bijective A := by
    have hnu : IsNuclear (1 - A) := by
      unfold A
      rw [← sub_sub]
      exact (nuclear_power_error (hu.smul z) n).sub hp
    have he : 1 - (1 - A) = A := sub_sub_cancel _ _
    rw [← he] at hi ⊢
    exact nuclear_bijective hnu hi
  obtain ⟨e,he⟩ := ContinuousLinearMap.isUnit_iff_bijective.mpr hb
  let U := (↑e⁻¹ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
  have hu' : A * U = 1 := by rw [← he]; exact e.mul_inv
  refine ⟨P.comp U,fun x => ⟨⟨m,hr (U x)⟩, (S^m) (U x),?_⟩⟩
  have ha : (S^n) (U x) + P (U x) = x := by
    change (A * U) x = x
    rw [hu',one_apply_eq_self]
  change x - P (U x) = (S^k) ((S^m) (U x))
  have hpow : (S^k) ((S^m) (U x)) = (S^n) (U x) := by
    rw [← mul_apply_eq_comp,← pow_add,Nat.add_comm k m]
  rw [hpow]
  exact sub_eq_of_eq_add ha.symm

theorem resolved_nuclear (hu : IsNuclear u) {z : ℂ_[p]} (hz : z ≠ 0) :
    Resolved u z := by
  obtain ⟨m,h,hh,_,hne,hdet⟩ := exists_vanishingOrder hu.isPadicEntire_fredholmCoeff
    (fredholmCoeff_zero u) hz
  have hmk : PowerSeries.mk (fredholmCoeff u) = fredholmDet u := by
    ext n
    rw [PowerSeries.coeff_mk,coeff_fredholmDet]
  rw [hmk] at hdet
  obtain ⟨hf,_,hstab⟩ := finrank_genEigenspace_eq_vanishingOrder hu hz hh hne hdet
  apply resolved_of_fixed hu hf
  intro x hx
  change x ∈ genEigenspace u z m
  rw [← hstab (m+1) (Nat.le_succ _)]
  exact hx

theorem roots_multiplicity [DecidableEq I] (hu : IsNuclear u) {z : ℂ_[p]}
    (hz : z ≠ 0) {m : ℕ} {h : ℕ → ℂ_[p]} (hh : IsPadicEntire p h)
    (hne : evalEntire h z ≠ 0)
    (he : fredholmDet u = oneSubInvX z ^ m * PowerSeries.mk h) :
    finrank ℂ_[p] (roots u z) = m := by
  obtain ⟨_,hf,hstab⟩ := finrank_genEigenspace_eq_vanishingOrder hu hz hh hne he
  have hm : FixedKernel (1-z • u) m := by
    intro x hx
    change x ∈ genEigenspace u z m
    rw [← hstab (m+1) (Nat.le_succ _)]
    exact hx
  rw [hm.roots_eq]
  exact hf

end Nuclear

end GpFruit.Nuclear
end
end

/- SpectralModel -/
section
open Finset Filter GammaDwork GammaProg.RH
open scoped Classical
noncomputable section
namespace GpFruit.Spectrum
open GammaProg.Freq

variable {p : ℕ} [Fact p.Prime] {R B : ℝ}
variable {I J : Type} {w : I → PosReal} {v : J → PosReal}

abbrev Operator (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) :=
  WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w

def mult (U : Operator p w) (z : ℂ_[p]) := Module.finrank ℂ_[p] (Nuclear.roots U z)

def Charge (R B : ℝ) (U : Operator p w) (V : Operator p v) :=
  ∀ s : Finset ℂ_[p], (∀ z ∈ s, z ≠ 0 ∧ 1 < ‖z⁻¹‖*R) →
    (∏ z ∈ s, (‖z⁻¹‖*R) ^ (mult U z - mult V z)) ≤ B

def Model (p : ℕ) [Fact p.Prime] (R B : ℝ) (T : ℕ → ℤ) : Prop :=
  ∃ (I J : Type) (w : I → PosReal) (v : J → PosReal)
    (U : Operator p w) (V : Operator p v), IsNuclear U ∧ IsNuclear V ∧
    (∀ k, 1 ≤ k → (T k:ℂ_[p]) = nuclearTrace (U^k) - nuclearTrace (V^k)) ∧
    Charge R B U V ∧ Charge R B V U

variable {U : Operator p w} {V : Operator p v} {T : ℕ → ℤ}

lemma fredholm_log [DecidableEq I] (h : IsNuclear U) :
    IsZeta (fun n => -nuclearTrace (U^n)) (fredholmDet U) := by
  refine ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff,coeff_fredholmDet,fredholmCoeff_zero],?_⟩
  rw [X_mul_derivative_fredholmDet h]
  congr 1
  ext k
  rw [map_neg,PowerSeries.coeff_mk,logs_coeff]
  split <;> simp

end GpFruit.Spectrum
end
end
section
open GammaDwork Finset Module
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear

variable {p : ℕ} [Fact p.Prime]

/- Blocks can have different index types and weights. -/
structure Block (p : ℕ) [Fact p.Prime] where
  index : Type
  weight : index → PosReal
  op : WeightedC0 p index weight →L[ℂ_[p]] WeightedC0 p index weight
  nuc : IsNuclear op

abbrev Block.space (F : Block p) := WeightedC0 p F.index F.weight

def Block.dim (F : Block p) (z : ℂ_[p]) : ℕ := finrank ℂ_[p] (roots F.op z)

def Block.trace (F : Block p) (n : ℕ) : ℂ_[p] := nuclearTrace (F.op^n)
namespace Block

variable {U V A C : Block p}

lemma local_order (U : Block p) {z : ℂ_[p]} (hz : z ≠ 0) :
    GammaProg.Freq.AtOrder (fredholmDet U.op) z (U.dim z) := by
  obtain ⟨m,h,hh,_,he,hd⟩ := exists_vanishingOrder U.nuc.isPadicEntire_fredholmCoeff
    (fredholmCoeff_zero U.op) hz
  change fredholmDet U.op = oneSubInvX z ^ m * PowerSeries.mk h at hd
  have hm : U.dim z = m := roots_multiplicity U.nuc hz hh he hd
  rw [hm]
  exact ⟨h,hh,he,hd⟩

end Block
end GpFruit.Nuclear
end
end
end

/- Rational -/
section
noncomputable section
open Finset GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime] {T : ℕ → ℤ} {U V : Block p}

def Signed (T : ℕ → ℤ) (U V : Block p) : Prop :=
  ∀ n, 1 ≤ n → (T n:ℂ_[p]) = U.trace n - V.trace n

lemma Signed.padic (h : Signed T U V) {a : ℕ → ℤ}
    (ha : IsZeta (fun n => (T n : ℚ)) (PowerSeries.mk (fun n => (a n:ℚ)))) :
    PowerSeries.mk (fun n => (a n:ℂ_[p])) * fredholmDet U.op = fredholmDet V.op := by
  have hz : IsZeta (fun i => (T i : ℂ_[p])) (PowerSeries.mk (fun k => (a k : ℂ_[p]))) := by
    have hi := ha.map (algebraMap ℚ ℂ_[p])
    have hx : PowerSeries.map (algebraMap ℚ ℂ_[p]) (PowerSeries.mk (fun n => (a n : ℚ))) =
        PowerSeries.mk (fun n => (a n : ℂ_[p])) := by
      ext n
      rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk,map_intCast]
    simpa only [hx,map_intCast] using hi
  apply zeta_eq (hz.mul (GpFruit.Spectrum.fredholm_log U.nuc))
    (GpFruit.Spectrum.fredholm_log V.nuc)
  intro i hi
  rw [h i hi]
  unfold Block.trace
  ring

lemma pure_growth {S : ℝ} {s : ℕ} (hs : 1 ≤ S) (hg : Orbit.Growth S s T) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n, 1 ≤ n → |(T n:ℝ)| ≤ B ^ n := by
  obtain ⟨C,hC,h⟩ := hg
  have hx : 1 ≤ max 1 C := le_max_left _ _
  refine ⟨max 1 C * S^(s+1),one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hs),fun n hn => ?_⟩
  rw [mul_pow]
  exact (h n hn).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
    (le_self_pow₀ hx (Nat.ne_of_gt hn))) (pow_nonneg (pow_nonneg (zero_le_one.trans hs) _) _))

theorem Signed.finite {S : ℝ} {s : ℕ} (h : Signed T U V)
    (hi : IntegralTrace T) (hs : 1 ≤ S) (hg : Orbit.Growth S s T) :
    ∃ (r : Finset ℂ_[p]) (a b : ℂ_[p] → ℕ), PowerData T r a b := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨C,hC,hg⟩ := pure_growth hs hg
  have hc (n : ℕ) : |(x n : ℝ)| ≤ C^n := by
    simpa only [PowerSeries.coeff_mk,Rat.cast_intCast] using arch_zeta hx hg n
  obtain ⟨_,_,hQ,hF⟩ := borel_dwork_rational x C hC hc (fredholmCoeff V.op)
    (fredholmCoeff U.op) V.nuc.isPadicEntire_fredholmCoeff U.nuc.isPadicEntire_fredholmCoeff
    (fredholmCoeff_zero U.op) (h.padic hx)
  exact of_rational hx hQ hF

theorem Signed.orders {r : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} (h : Signed T U V)
    (hd : PowerData T r a b) {z : ℂ_[p]} (hz : z ∈ r) :
    a z = U.dim z⁻¹ - V.dim z⁻¹ ∧ b z = V.dim z⁻¹ - U.dim z⁻¹ := by
  have h0 : z ≠ 0 := by rintro rfl; exact hd.1 hz
  exact match_orders (GpFruit.Spectrum.fredholm_log U.nuc)
    (GpFruit.Spectrum.fredholm_log V.nuc) h hd hz (U.local_order (inv_ne_zero h0))
    (V.local_order (inv_ne_zero h0))
end Freq
end GammaProg
end
end

/- Annulus -/
section
noncomputable section
open Finset GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime] {T : ℕ → ℤ} {U V : Block p}

variable {I : Type} {w : I → ℝ} {c : I → ℕ} {q : ℝ} {L : ℕ}

def Band (q : ℝ) (w : I → ℝ) (s : Finset I) (c : I → ℕ) (L : ℕ) : Prop :=
  ∀ t ⊆ s, ∀ r : ℝ, (∀ i ∈ t, w i ≤ r ∧ r < q * w i) → (∑ i ∈ t, c i) ≤ L

theorem mass (s : Finset I) (c : I → ℕ) (w : I → ℝ) {R : ℝ} (_hr : 0 ≤ R)
    (hw : ∀ i ∈ s, c i ≠ 0 → w i ≤ R) :
    ∑ i ∈ s, c i * w i ≤ (∑ i ∈ s, c i : ℕ) * R := by
  rw [Nat.cast_sum,Finset.sum_mul]
  refine sum_le_sum fun i hi => ?_
  by_cases hc : c i = 0
  · simp [hc]
  exact mul_le_mul_of_nonneg_left (hw i hi hc) (Nat.cast_nonneg _)

theorem Band.bound (hq : 10 ≤ q) {s : Finset I} (h : Band q w s c L)
    (hp : ∀ i ∈ s, 0 < w i) {R : ℝ} (hr : 0 ≤ R)
    (hw : ∀ i ∈ s, c i ≠ 0 → w i ≤ R) :
    ∑ i ∈ s, c i * w i ≤ L * (10/9 * R) := by
  induction s using Finset.strongInductionOn generalizing R with
  | _ s ih =>
    by_cases hh : ∀ i ∈ s, c i = 0
    · rw [sum_eq_zero fun i hi => by simp [hh i hi]]
      positivity
    push Not at hh
    let u := s.filter fun i => c i ≠ 0
    have hu : u.Nonempty := ⟨hh.choose,mem_filter.mpr hh.choose_spec⟩
    obtain ⟨m,hm,hmax⟩ := u.exists_max_image w hu
    have hm' := mem_filter.mp hm
    have hm0 := hp m hm'.1
    have hq' : 0 < q := by linarith
    let a := s.filter fun i => w i ≤ w m ∧ w m < q * w i
    have ha : a ⊆ s := filter_subset _ _
    have hl := h a ha (w m) (fun i hi => (mem_filter.mp hi).2)
    have hma : m ∈ a := mem_filter.mpr ⟨hm'.1,le_rfl,
      lt_mul_of_one_lt_left hm0 (by linarith)⟩
    have hb : s \ a ⊂ s := ⟨sdiff_subset,fun he => (mem_sdiff.mp (he hm'.1)).2 hma⟩
    have hf (i) (hi : i ∈ s \ a) (hc : c i ≠ 0) : w i ≤ w m / q := by
      obtain ⟨his,hia⟩ := mem_sdiff.mp hi
      rw [le_div_iff₀ hq',mul_comm]
      exact le_of_not_gt fun h' => hia (mem_filter.mpr
        ⟨his,hmax i (mem_filter.mpr ⟨his,hc⟩),h'⟩)
    have htail := ih _ hb (fun t ht => h _ (ht.trans hb.1)) (fun i hi => hp i (hb.1 hi))
      (div_nonneg hm0.le hq'.le) hf
    have htop := (mass a c w hm0.le (fun i hi _ => (mem_filter.mp hi).2.1)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hm0.le)
    have hmR := hw _ hm'.1 hm'.2
    have hs : w m / q ≤ R / 10 := div_le_div₀ hr hmR (by norm_num) hq
    rw [← sum_sdiff ha]
    refine (add_le_add htail htop).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
end Freq
end GammaProg
end
end

/- Poles -/
section
noncomputable section
open Finset GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime] {T : ℕ → ℤ} {U V : Block p}

variable {r : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ}
variable (ι : ℂ_[p] ≃+* ℂ)

theorem PowerData.formula (h : PowerData T r a b) {n : ℕ} (hn : 1 ≤ n) :
    (T n : ℂ) = ∑ x ∈ r, ((a x:ℂ) - b x) * ι x ^ n := by
  have hf := congrArg ι (h.2.2 n hn)
  simpa only [sums,map_intCast,map_natCast,map_sum,map_sub,map_mul,map_pow,sub_mul,
    sum_sub_distrib] using hf

theorem PowerData.poles (h : PowerData T r a b) {S : ℝ} {s : ℕ}
    (hs : 0 < S) (hg : Orbit.Growth S s T) {z : ℂ_[p]} (hz : z ∈ r)
    (h₀ : a z ≠ 0 ∨ b z ≠ 0) : ‖ι z‖ ≤ S^(s+1) := by
  let e := (Fintype.equivFin ↥r).symm
  let y := fun j => (e j).val
  let v := fun j => ι (y j)
  let w := fun j => (a (y j):ℂ) - b (y j)
  have hi : Function.Injective v :=
    ι.injective.comp (Subtype.val_injective.comp e.injective)
  have h0 (j) : v j ≠ 0 := by
    refine (map_ne_zero_iff ι ι.injective).mpr fun hj => ?_
    exact h.1 (hj ▸ (e j).property : (0:ℂ_[p]) ∈ r)
  obtain ⟨C,hC,hg⟩ := hg
  have hw (n : ℕ) (hn : 1 ≤ n) : ‖∑ j, w j * v j ^ n‖ ≤ C*(S^(s+1))^n := by
    have he : (∑ j, w j * v j ^ n) = (T n : ℂ) :=
      (Equiv.sum_comp e (fun x => ((a x.val:ℂ)-b x.val)*ι x.val^n)).trans
        ((Finset.sum_attach r (fun x => ((a x:ℂ)-b x)*ι x^n)).trans (h.formula ι hn).symm)
    rw [he,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    exact hg n hn
  have hp := (GammaProg.FqtPoleDecoupling _ v w _ C _ hi h0 hC (pow_pos hs _) le_rfl hw).1
  obtain ⟨j,hj⟩ := e.surjective ⟨z,hz⟩
  have hy : y j = z := congrArg Subtype.val hj
  change ‖ι z‖ ≤ _
  rw [← hy]
  apply hp j
  unfold w
  rw [hy,sub_ne_zero,Ne,Nat.cast_inj]
  rcases h.2.1 z with ha|hb <;> omega

theorem PowerData.at_one (h : PowerData T r a b) :
    |(T 1:ℝ)| ≤ (∑ z ∈ r, (a z:ℝ) * ‖ι z‖) + ∑ z ∈ r, (b z:ℝ) * ‖ι z‖ := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_intCast,h.formula ι le_rfl]
  simp only [pow_one,sub_mul,sum_sub_distrib]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [norm_mul,Complex.norm_natCast] using
      norm_sum_le r (fun z => (a z:ℂ) * ι z)
  · simpa only [norm_mul,Complex.norm_natCast] using
      norm_sum_le r (fun z => (b z:ℂ) * ι z)
end Freq
end GammaProg
end
end

/- Shape -/
section
noncomputable section
open Finset GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime] {T : ℕ → ℤ} {U V : Block p}

open GammaProg.Ranks GammaProg.Small
variable {t d s : ℕ} {q : ℝ} {ι : ℂ_[p] ≃+* ℂ}

def excess (U V : Block p) (x : ℂ_[p]) : ℕ := U.dim x⁻¹ - V.dim x⁻¹

def Thin (ι : ℂ_[p] ≃+* ℂ) (q : ℝ) (r : Finset ℂ_[p]) :=
  ∃ R : ℝ, ∀ x ∈ r, ‖ι x‖ ≤ R ∧ R < q * ‖ι x‖

structure Shape (ι : ℂ_[p] ≃+* ℂ) (q : ℝ) (t d s : ℕ) (U V : Block p) : Prop where
  positive : ∀ r : Finset ℂ_[p], 0 ∉ r → (∑ x ∈ r, excess U V x) ≤ row (t+1) d s
  weight : ∀ x : ℂ_[p], x ≠ 0 → excess U V x ≠ 0 → ‖ι x‖ ≤ Real.sqrt q ^ s
  negative : ∀ r : Finset ℂ_[p], 0 ∉ r → Thin ι q r →
    (∑ x ∈ r, excess V U x) ≤ t.choose d * B t s

theorem Shape.positive_bound (h : Shape ι q t d s U V) {r : Finset ℂ_[p]}
    {a b : ℂ_[p] → ℕ} (he : Signed T U V) (hD : PowerData T r a b) :
    (∑ x ∈ r, (a x:ℝ) * ‖ι x‖) ≤ ((t+1).choose d:ℝ) * A t s * Real.sqrt q^s := by
  have hw (x : ℂ_[p]) (hx : x ∈ r) (ha : a x ≠ 0) : ‖ι x‖ ≤ Real.sqrt q^s :=
    h.weight x (by rintro rfl; exact hD.1 hx) (by unfold excess; rwa [← (he.orders hD hx).1])
  refine (mass r a (fun x => ‖ι x‖) (by positivity) hw).trans ?_
  have hr := (h.positive _ hD.1).trans (row_upper (by omega) d s)
  rw [show 2*(t+1)-2=2*t by omega] at hr
  have ha : (∑ x ∈ r, a x) = ∑ x ∈ r, excess U V x :=
    sum_congr rfl fun x hx => (he.orders hD hx).1
  rw [ha]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)

theorem Shape.negative_bound (h : Shape ι q t d s U V) {r : Finset ℂ_[p]}
    {a b : ℂ_[p] → ℕ} (he : Signed T U V) (hD : PowerData T r a b)
    (hq : 10 ≤ q) (hg : Orbit.Growth (Real.sqrt q) s T) :
    (∑ x ∈ r, (b x:ℝ) * ‖ι x‖) ≤ (t.choose d:ℝ) * B t s * (10/9 * Real.sqrt q^(s+1)) := by
  have hn : Band q (fun x => ‖ι x‖) r b (t.choose d * B t s) := by
    intro u hu R hR
    refine le_trans (le_of_eq ?_) (h.negative u (fun h0 => hD.1 (hu h0)) ⟨R,hR⟩)
    exact sum_congr rfl fun x hx => (he.orders hD (hu hx)).2
  have h0 : 0 < Real.sqrt q := Real.sqrt_pos.2 (by linarith)
  have hi (x : ℂ_[p]) (hx : x ∈ r) : 0 < ‖ι x‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff ι ι.injective).mpr (by rintro rfl;exact hD.1 hx))
  rw [← Nat.cast_mul]
  exact hn.bound hq hi (pow_pos h0 _).le (fun _ hx hb => hD.poles ι h0 hg hx (.inr hb))

theorem Shape.estimate (h : Shape ι q t d s U V) (he : Signed T U V)
    (hq : 10 ≤ q) (hi : IntegralTrace T) (hg : Orbit.Growth (Real.sqrt q) s T) :
    |(T 1 : ℝ)| ≤ Small.limit q t s d := by
  obtain ⟨r,a,b,hD⟩ := he.finite hi (Real.one_le_sqrt.mpr (by linarith)) hg
  have hp := h.positive_bound he hD
  have hn := h.negative_bound he hD hq hg
  refine (hD.at_one ι).trans ((add_le_add hp hn).trans ?_)
  rw [Small.limit]
  have h0 : 0 ≤ (t.choose d : ℝ) * B t s * Real.sqrt q^(s+1) := by positivity
  have h1 : 0 ≤ ((t+1).choose d : ℝ) * A t s * Real.sqrt q^s := by positivity
  linarith only [h0,h1]
end Freq
end GammaProg
end
end

/- Interpolate -/
section
noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH GammaProg.Word
open GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}

structure Regular (b : ℕ) (π : Perm (Fin m)) (α β : Fin m → Bar p) : Prop where
  distinct : Function.Injective α
  roots : Descent.invariant π (p^b) α
  values : Descent.invariant π (p^b) β
  units : ∀ i, β i ≠ 0

variable {K : Type} [Field K] [Fintype K]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

include hq in
theorem Regular.interpolate (h : Regular b π α β) (n : ℕ) :
    ∃ a : K[X], ∀ i, eval (α i) (a.map f) = (-1:Bar p)^n * β i := by
  let F := iterateFrobenius (Bar p) p b
  let v := fun i => (-1:Bar p)^n * β i
  let P := Lagrange.interpolate univ α v
  have hi : Set.InjOn α ↑(univ : Finset (Fin m)) := h.distinct.injOn
  have hr i : eval (α i) P = v i := Lagrange.eval_interpolate_at_node v hi (mem_univ i)
  have hm : P.map F = P := by
    apply Lagrange.eq_interpolate_of_eval_eq v hi
    · exact lt_of_le_of_lt degree_map_le (Lagrange.degree_interpolate_lt v hi)
    intro i _
    obtain ⟨u,rfl⟩ := π.surjective i
    have hu : α (π u) = F (α u) := h.roots u
    have hv : β (π u) = F (β u) := h.values u
    rw [hu,eval_map_apply,hr]
    simp only [v,map_mul,map_pow,map_neg,map_one,hv]
  have hp : P ∈ lifts f := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    apply (fixed_bar f hq _).mp
    change F (P.coeff i) = _
    rw [← coeff_map,hm]
  obtain ⟨a,ha⟩ := (mem_lifts _).mp hp
  exact ⟨a,fun i => by rw [ha]; exact hr i⟩

include hq in
theorem Regular.polys [NeZero b] [DecidableEq K] (h : Regular b π α β) (n : ℕ) :
    ∃ g ∈ mon (F:=K) m, Squarefree g ∧ g.map f = rootPoly α ∧
      ∃ a : K[X], IsCoprime a g ∧ target f n a ∘ α = β := by
  obtain ⟨g,hg⟩ := exists_monic f hq (σ:=π) ⟨α,h.roots⟩
  change g.val.map f = rootPoly α at hg
  have hs : Squarefree g.val := (roots_nodup f g.property.1.ne_zero).mp (by
    rw [hg,rootPoly_roots,bag_nodup];exact h.distinct)
  obtain ⟨a,ha⟩ := h.interpolate f hq n
  refine ⟨g.val,mem_mon_iff.mpr g.property,hs,hg,a,?_,?_⟩
  · rw [← Polynomial.isCoprime_map f,hg,isCoprime_comm,rootPoly,IsCoprime.prod_left_iff]
    intro i _
    rw [(irreducible_X_sub_C (α i)).coprime_iff_not_dvd,dvd_iff_isRoot,IsRoot,ha]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (h.units i)
  · funext i
    rw [Function.comp_apply,target,ha,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
end Labels
end GammaProg
end
end

/- Signal -/
section
noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}

theorem invariant_pow (h : Descent.invariant π (p^b) α) (j : ℕ) :
    Descent.invariant (π^j) (p^(b*j)) α := by
  intro i
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Perm.mul_apply,h,ih,← pow_mul,Nat.mul_succ b j,pow_add]

theorem Regular.power (h : Regular b π α β) (j : ℕ) :
    Regular (b*j) (π^j) α β :=
  ⟨h.distinct,invariant_pow h.roots j,invariant_pow h.values j,h.units⟩

variable [NeZero b]

def signal (b n d : ℕ) [NeZero b] (π : Perm (Fin m)) (α β : Fin m → Bar p) (j : ℕ) : ℤ :=
  if hj : j = 0 then 0 else by
    let _ : NeZero j := ⟨hj⟩
    exact measured (b*j) n d (π^j) α β

lemma signal_pos [NeZero j] :
    signal b n d π α β j = measured (b*j) n d (π^j) α β := by
  rw [signal,dite_eq_right (NeZero.ne j)]

lemma signal_one : signal b n d π α β 1 = measured b n d π α β := by
  rw [signal_pos,pow_one]
  congr 1
  exact mul_one _

lemma signal_power [NeZero j] (k : ℕ) :
    signal (b*j) n d (π^j) α β k = signal b n d π α β (j*k) := by
  by_cases hk : k = 0
  · simp [hk,signal]
  let _ : NeZero k := ⟨hk⟩
  rw [signal_pos,signal_pos,← pow_mul]
  congr 1
  exact mul_assoc _ _ _

abbrev base (p b : ℕ) [Fact p.Prime] := (FqSubfield p b 1).subtype

theorem signal_eq {g a : (FExt p b 1)[X]} (hg : Squarefree g) (hd : d ≤ n)
    (hr : g.map (base p b) = rootPoly α) (hv : target (base p b) n a ∘ α = β)
    (π : Perm (Fin m)) (hj : 1 ≤ j) :
    signal b n d π α β j =
      (-1:ℤ)^m * (-1:ℤ)^d * ((Perm.sign π:ℤ)^j *
        Orbit.sequence (RingEquiv.refl _) n d g a j) := by
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  let ι := fqSubfieldIncl p b j
  let f := (FqSubfield p b j).subtype
  have he (P : (FExt p b 1)[X]) : (P.map ι).map f = P.map (base p b) := by
    rw [Polynomial.map_map];rfl
  have hv' : β = target f n (a.map ι) ∘ α := by
    rw [← hv]
    funext i
    simp only [Function.comp_apply,target,he]
  have hn (z : Bar p) : z ∈ ((g.map ι).map f).roots ↔ ∃ i, α i = z := by
    rw [he,hr,rootPoly_roots,bag,Multiset.mem_map]
    simp
  have hs : Squarefree (g.map ι) :=
    PerfectField.separable_iff_squarefree.mp (PerfectField.separable_iff_squarefree.mpr hg).map
  rw [signal_pos,hv',measured_eq f (card_fqSubfield p b j (NeZero.pos b) hj) hd hs _ _ _ hn,
    Orbit.value]
  change twist (π^j) * _ * signedClass _ _ (g.map ι) (a.map ι) =
    _ * ((Perm.sign π:ℤ)^j * signedClass _ _ (g.map ι) (a.map ι))
  have hp : ((Perm.sign π ^ j : ℤˣ) : ℤ) = (Perm.sign π:ℤ)^j :=
    map_pow (Units.coeHom ℤ) _ _
  rw [twist,Fintype.card_fin,map_pow,hp]
  ring
end Labels
end GammaProg
end
end

/- Models -/
section
noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}

open GpFruit.Nuclear GammaProg.Freq
variable [NeZero b]

lemma integral_unit {T : ℕ → ℤ} (hi : IntegralTrace T) (n : ℕ) :
    IntegralTrace (fun j => (-1:ℤ)^n * T j) := by
  induction n with
  | zero => simpa
  | succ n ih => simpa only [pow_succ',neg_one_mul,neg_mul,one_mul] using ih.neg

lemma base_card (p b : ℕ) [Fact p.Prime] [NeZero b] :
    Fintype.card (FExt p b 1) = p^b := by
  simpa only [mul_one] using card_fqSubfield p b 1 (NeZero.pos b) le_rfl

theorem Regular.integral (h : Regular b π α β) (hd : d ≤ n) :
    IntegralTrace (signal b n d π α β) := by
  obtain ⟨g,hg,hs,hr,a,ha,hv⟩ := h.polys (base p b) (base_card p b) n
  have hi : IntegralTrace (Orbit.sequence (RingEquiv.refl _) n d g a) := by
    simpa only [one_mul] using Orbit.integral (RingEquiv.refl _) (NeZero.pos b) (j:=1)
      le_rfl (mem_mon_iff.mp hg).1 a n d
  apply (integral_unit (integral_unit (hi.twist (Perm.sign π)) d) m).congr
  intro j hj
  rw [signal_eq hs hd hr hv π hj,mul_assoc]

theorem Regular.growth (h : Regular b π α β) (hm : 2 ≤ m) (hd : d < m) (s : ℕ) :
    Orbit.Growth (Real.sqrt (p^b:ℕ)) s (signal b (m+s) d π α β) := by
  obtain ⟨g,hg,hs,hr,a,ha,hv⟩ := h.polys (base p b) (base_card p b) (m+s)
  have hw := Orbit.growth (s:=s) (RingEquiv.refl _) (NeZero.pos b) hm hd hg hs ha
  rw [base_card p b] at hw
  obtain ⟨C,hC,hw⟩ := hw
  refine ⟨C,hC,fun j hj => ?_⟩
  rw [signal_eq hs (show d ≤ m+s by omega) hr hv π hj]
  rcases Int.units_eq_one_or (Perm.sign π) with hπ|hπ <;>
    simpa [hπ,abs_mul,abs_pow] using hw j hj

def Models : Prop :=
  ∀ (p b t s d : ℕ) [Fact p.Prime] [NeZero b], Middle ((p^b:ℕ):ℝ) t s d →
  ∀ (π : Perm (Fin (t+1))) (α β : Fin (t+1) → Bar p), Regular b π α β →
  ∃ (ι : ℂ_[p] ≃+* ℂ) (U V : Block p), Signed (signal b (t+1+s) d π α β) U V ∧
    Shape ι (p^b:ℕ) t d s U V

theorem within (h : Models) : Within := by
  intro p b t s d hp hb hm π α β hf hα hβ hu
  have hR : Regular b π α β := ⟨hf,hα,hβ,hu⟩
  obtain ⟨ι,U,V,he,hs⟩ := h _ _ _ _ _ hm _ _ _ hR
  have ht := hm.pos
  have hd := hm.deg
  rw [← signal_one]
  exact hs.estimate he hm.big (hR.integral (by omega)) (hR.growth (by omega) (by omega) s)
end Labels
end GammaProg
end
end
