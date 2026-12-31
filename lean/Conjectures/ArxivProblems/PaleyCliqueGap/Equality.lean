import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.Density
import Conjectures.ArxivProblems.PaleyCliqueGap.Rows
import Conjectures.ArxivProblems.PaleyCliqueGap.Correspondence

/-!
# Extending an affine correspondence on a strict majority

Equal interpolation weights imply equality of the two residual point sets.
For an involution at the marked points, an unmatched pair would transpose two
distinct points. This is impossible when the preserved exponent is odd.
-/

namespace PaleyLine

open Polynomial Finset Lagrange PowerDifferences

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
variable {s t : Finset ι} {x y : ι → K} {d : ℕ}

/-- Two lists with equal interpolation weights and enough pointwise agreements
have the same image, without matching the remaining points individually. -/
theorem same_image (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hw : ∀ i ∈ s, nodalWeight s x i = nodalWeight s y i)
    (ht : t ⊆ s) (hsize : s.card < 2 * t.card)
    (hag : ∀ i ∈ t, x i = y i) (i : ι) (hi : i ∈ s) :
    ∃ j ∈ s, x i = y j := by
  by_cases hit : i ∈ t
  · exact ⟨i, hi, hag i hit⟩
  let b := s \ t
  have hbi : i ∈ b := mem_sdiff.mpr ⟨hi,hit⟩
  let P := nodal (b.erase i) x * nodal b y
  have hb : b.card = s.card - t.card := card_sdiff_of_subset ht
  have hcard := card_le_card ht
  have hpos := card_pos.mpr ⟨i,hi⟩
  have hP : P.natDegree ≤ s.card - 1 := natDegree_mul_le.trans (by
    rw [natDegree_nodal, natDegree_nodal, card_erase_of_mem hbi]
    omega)
  have h := (top_sum hx (show s.card = s.card - 1 + 1 by omega) P hP).trans
    (top_sum hy (show s.card = s.card - 1 + 1 by omega) P hP).symm
  have he : ∑ j ∈ s, (nodalWeight s x j * P.eval (x j) -
      nodalWeight s y j * P.eval (y j)) = 0 := by
    rw [sum_sub_distrib, h, sub_self]
  rw [sum_eq_single_of_mem i hi] at he
  · have h0 : P.eval (y i) = 0 := by
      dsimp only [P]
      rw [eval_mul, eval_nodal_at_node hbi, mul_zero]
    rw [h0, mul_zero, sub_zero] at he
    have hxi := (mul_eq_zero.mp he).resolve_left (nodalWeight_ne_zero hx hi)
    by_contra! hno
    apply (show P.eval (x i) ≠ 0 from ?_) hxi
    dsimp only [P]
    rw [eval_mul]
    refine mul_ne_zero (eval_nodal_not_at_node ?_) (eval_nodal_not_at_node ?_)
    · intro j hj
      exact hx.ne hi (sdiff_subset (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
    · exact fun j hj => hno j (sdiff_subset hj)
  · intro j hj hji
    by_cases hjt : j ∈ t
    · rw [hag j hjt, hw j hj, sub_self]
    have hjb : j ∈ b := mem_sdiff.mpr ⟨hj,hjt⟩
    dsimp only [P]
    rw [eval_mul, eval_nodal_at_node (mem_erase.mpr ⟨hji,hjb⟩), zero_mul,
      eval_mul, eval_nodal_at_node hjb, mul_zero, mul_zero, mul_zero, sub_self]

/-- Involutions cannot move a remaining pair without reversing the sign. -/
theorem majority (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hs : s.card = d+1) (hd : Odd d) (hb : ∀ j ≤ d, (d.choose j : K) ≠ 0)
    (hp : ∀ i ∈ s, ∀ j ∈ s, (y i - y j)^d = (x i - x j)^d)
    (h2 : (2:K) ≠ 0) (σ : K →+* K)
    (hσ : ∀ i ∈ s, σ (x i) = y i) (hσ' : ∀ i ∈ s, σ (y i) = x i)
    (ht : t ⊆ s) (hcard : 1 < t.card) (hsize : s.card < 2 * t.card)
    {a b : K} (hag : ∀ i ∈ t, y i = a * x i + b) :
    a ^ d = 1 ∧ ∀ i ∈ s, y i = a * x i + b := by
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp hcard
  have hne := sub_ne_zero.mpr (hx.ne (ht hu) (ht hv) huv)
  have ha : a^d = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero d hne)
    rw [← mul_pow, mul_sub, one_mul, ← hp u (ht hu) v (ht hv), hag u hu,
      hag v hv, add_sub_add_right_eq_sub]
  have ha₀ : a ≠ 0 := fun e => by
    rw [e, zero_pow hd.pos.ne'] at ha
    exact zero_ne_one ha
  have fixed (i : ι) (hi : i ∈ t) : σ a * (a * x i + b) + σ b = x i := by
    rw [← hag i hi, ← hσ i (ht hi), ← map_mul, ← map_add, ← hag i hi, hσ' i (ht hi)]
  have hnorm : σ a * a = 1 := by
    apply mul_right_cancel₀ hne
    linear_combination fixed u hu - fixed v hv
  have hcomp (z : K) : σ a * (a * z + b) + σ b = z := by
    linear_combination fixed u hu + (z - x u) * hnorm
  let z := fun i => a * x i + b
  have hz : Set.InjOn z ↑s :=
    fun _ hi _ hj e => hx hi hj (mul_left_cancel₀ ha₀ (add_right_cancel e))
  have hpow (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      (z i - z j)^d = (y i - y j)^d := by
    dsimp only [z]
    rw [add_sub_add_right_eq_sub, ← mul_sub, mul_pow, ha, one_mul, hp i hi j hj]
  have hw := weights_preserved hy hz hs hb hpow
  refine ⟨ha, fun i hi => ?_⟩
  obtain ⟨j,hj,he⟩ := same_image hy hz hw ht hsize hag i hi
  have hji : y j = z i := by
    apply mul_left_cancel₀ (show σ a ≠ 0 from by simpa only [map_zero] using σ.injective.ne ha₀)
    refine add_right_cancel (b := σ b) ?_
    change _ = σ a * (a * x i + b) + σ b
    rw [hcomp, ← hσ j hj, ← map_mul, ← map_add, ← hσ' i hi, he]
  have hm := hpow i hi j hj
  rw [← hji, ← he, ← neg_sub (y i), hd.neg_pow] at hm
  have hh : (y i - y j)^d = 0 := by
    apply mul_left_cancel₀ h2
    rw [mul_zero]
    linear_combination -hm
  have hij := hy hi hj (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hh))
  subst j
  exact he

/-- Inverting at one good point turns a bilinear equation into an affine one.
The omitted index is represented by zero in both reciprocal charts. -/
theorem bilinear (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hs : s.card = d+1) (hd : Odd d) (hb : ∀ j ≤ d, (d.choose j : K) ≠ 0)
    (hp : ∀ i ∈ s, ∀ j ∈ s, (y i - y j)^d = (x i - x j)^d)
    (h2 : (2:K) ≠ 0) (σ : K →+* K)
    (hσ : ∀ i ∈ s, σ (x i) = y i) (hσ' : ∀ i ∈ s, σ (y i) = x i)
    (ht : t ⊆ s) (hcard : 2 < t.card) (hsize : s.card + 2 < 2 * t.card)
    {A B C D : K} (hn : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0)
    (hmark : ∀ i ∈ t, A * x i * y i + B * x i + C * y i + D = 0) :
    ∃ a b : K, a^d = 1 ∧ ∀ i ∈ s, y i = a * x i + b := by
  obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < t.card)
  have her := card_erase_of_mem hr
  let U := A * y r + B
  let V := A * x r + C
  have hv (i : ι) (hi : i ∈ t.erase r) :
      A + U * (y i - y r)⁻¹ + V * (x i - x r)⁻¹ = 0 := by
    obtain ⟨hni,hi⟩ := mem_erase.mp hi
    have hn₁ := sub_ne_zero.mpr (hx.ne (ht hi) (ht hr) hni)
    have hn₂ := sub_ne_zero.mpr (hy.ne (ht hi) (ht hr) hni)
    dsimp only [U,V]
    field_simp
    linear_combination hmark i hi - hmark r hr
  have hnU : U ≠ 0 := by
    intro hu
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < (t.erase r).card by omega)
    have e1 := hv i hi
    have e2 := hv j hj
    rw [hu, zero_mul, add_zero] at e1 e2
    have he : V * ((x i - x r)⁻¹ - (x j - x r)⁻¹) = 0 := by
      linear_combination e1 - e2
    have hv0 : V = 0 := (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr
      ((reciprocal_inj hx r).ne (ht (mem_erase.mp hi).2) (ht (mem_erase.mp hj).2) hij))
    rw [hv0, zero_mul, add_zero] at e1
    dsimp only [V] at hv0
    dsimp only [U] at hu
    simp only [e1, zero_mul, zero_add] at hv0 hu
    have hD := hmark r hr
    simp only [e1, hu, hv0, zero_mul, zero_add] at hD
    exact hn.elim (· e1) (fun m => m.elim (· hu) (fun n => n.elim (· hv0) (· hD)))
  have he (i : ι) (hi : i ∈ t.erase r) :
      (y i - y r)⁻¹ = -V / U * (x i - x r)⁻¹ + -A / U := by
    field_simp
    linear_combination hv i hi
  have h₁ (i : ι) (hi : i ∈ s) : σ ((x i - x r)⁻¹) = (y i - y r)⁻¹ := by
    rw [map_inv₀, map_sub, hσ i hi, hσ r (ht hr)]
  have h₂ (i : ι) (hi : i ∈ s) : σ ((y i - y r)⁻¹) = (x i - x r)⁻¹ := by
    rw [map_inv₀, map_sub, hσ' i hi, hσ' r (ht hr)]
  obtain ⟨ha,hagree⟩ := majority (reciprocal_inj hx r) (reciprocal_inj hy r)
    hs hd hb (reciprocal_power hx hy hp (ht hr)) h2 σ h₁ h₂
    (erase_subset r t |>.trans ht) (by omega) (by omega) he
  have hzero := hagree r (ht hr)
  rw [sub_self, sub_self, inv_zero, mul_zero, zero_add] at hzero
  refine ⟨(-V / U)⁻¹, y r - (-V / U)⁻¹ * x r, by rw [inv_pow, ha, inv_one], ?_⟩
  intro i hi
  have hh := hagree i hi
  rw [← hzero, add_zero] at hh
  have hn := congrArg Inv.inv hh
  rw [inv_inv, mul_inv, inv_inv] at hn
  linear_combination hn

open Polynomial.Bivariate PairedCharts PaleyCurve

/-- A bilinear relation on a sufficiently large subset forces affine agreement
on the whole set. There is no irreducibility requirement on the relation. -/
theorem of_linear_curve (hx : Set.InjOn x ↑s) (hy : Set.InjOn y ↑s)
    (hs : s.card = d+1) (hd : Odd d) (hb : ∀ j ≤ d, (d.choose j : K) ≠ 0)
    (hp : ∀ i ∈ s, ∀ j ∈ s, (y i - y j)^d = (x i - x j)^d)
    (h2 : (2:K) ≠ 0) (σ : K →+* K)
    (hσ : ∀ i ∈ s, σ (x i) = y i) (hσ' : ∀ i ∈ s, σ (y i) = x i)
    (ht : t ⊆ s) (hcard : 2 < t.card) (hsize : s.card + 2 < 2 * t.card)
    {F : K[X][Y]} (hne : F ≠ 0) (hfx : xdeg F ≤ 1) (hfy : F.natDegree ≤ 1)
    (hmark : ∀ i ∈ t, F.evalEval (x i) (y i) = 0) :
    ∃ a b : K, a^d = 1 ∧ ∀ i ∈ s, y i = a * x i + b := by
  obtain ⟨a,c,hac⟩ := exists_eq_X_add_C_of_natDegree_le_one ((coeff_bound F 1).trans hfx)
  obtain ⟨b,d',hbd⟩ := exists_eq_X_add_C_of_natDegree_le_one ((coeff_bound F 0).trans hfx)
  have hform := eq_X_add_C_of_natDegree_le_one hfy
  rw [hac, hbd] at hform
  refine bilinear hx hy hs hd hb hp h2 σ hσ hσ' ht hcard hsize (A := a)
    (B := b) (C := c) (D := d') ?_ ?_
  · by_contra! he
    exact hne (by simpa [he.1, he.2.1, he.2.2.1, he.2.2.2] using hform)
  · intro i hi
    have hm := hmark i hi
    rw [hform] at hm
    simp only [evalEval_add, evalEval_mul, evalEval_C, evalEval_X, eval_add, eval_mul,
      eval_C, eval_X] at hm
    linear_combination hm

end PaleyLine

/-!
# From a pole dependence to a low-bidegree equation

We retain one extra factor in the shift variable so that the distinguished
node belongs to the zero set as well.
-/

noncomputable section
namespace PaleyPair

open Polynomial Polynomial.Bivariate Finset PairedCharts PaleyCurve

variable {K : Type*} [Field K] {J s : ℕ}

def block (z : K) (f : Fin J → Fin s → K) (b : Fin s) : K[X] :=
  ∑ j : Fin J, C (f j b) * (C z - X) ^ (J - j.val)

def shifted (z : K) (f : Fin J → Fin s → K) : K[X][Y] :=
  ∑ b : Fin s, C (block z f b) * Y ^ b.val

lemma block_bound (z : K) (f : Fin J → Fin s → K) (b : Fin s) :
    (block z f b).natDegree ≤ J := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow]
  have h : (C z - X).natDegree ≤ 1 :=
    natDegree_sub_le _ _ |>.trans (by simp)
  simpa using (Nat.mul_le_mul (Nat.sub_le J i.val) h)

lemma shifted_bound (z : K) (f : Fin J → Fin s → K) :
    xdeg (shifted z f) ≤ J ∧ (shifted z f).natDegree ≤ s - 1 := by
  constructor
  · rw [xdeg, shifted, map_sum]
    apply natDegree_sum_le_of_forall_le
    intro b _
    rw [map_mul, swap_C, map_pow, swap_Y, ← C_pow]
    exact natDegree_mul_le.trans (by
      rw [natDegree_C, Nat.add_zero]
      exact natDegree_map_le.trans (block_bound z f b))
  · apply natDegree_sum_le_of_forall_le
    intro b _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

lemma shifted_injective (z : K) (f : Fin J → Fin s → K)
    (h : shifted z f = 0) : f = 0 := by
  funext j b
  have hb : block z f b = 0 := by
    have he := congrArg (fun P : K[X][Y] => P.coeff b.val) h
    dsimp only [shifted] at he
    rw [finsetSum_coeff, sum_eq_single b] at he
    · simpa only [coeff_C_mul_X_pow, ite_true, coeff_zero] using he
    · intro c _ hne
      simp [Ne.symm (Fin.val_ne_of_ne hne)]
    · simp
  have he := congrArg (fun Q : K[X] => (Q.comp (C z - X)).coeff (J - j.val)) hb
  dsimp only [block] at he
  rw [Polynomial.sum_comp, zero_comp, coeff_zero, finsetSum_coeff, sum_eq_single j] at he
  · simpa [mul_comp, C_comp, pow_comp, sub_comp, X_comp] using he
  · intro i _ hne
    have h₁ : J - i.val ≠ J - j.val := by omega
    simp [mul_comp, C_comp, pow_comp, sub_comp, X_comp, h₁.symm]
  · simp

lemma shifted_zero (p : ℕ) (z w : K) (f : Fin J → Fin s → K)
    (h : w ≠ z → ∑ j : Fin J, ∑ b : Fin s,
      f j b * ((z - w)⁻¹ ^ j.val * (w ^ p) ^ b.val) = 0) :
    (shifted z f).evalEval w (w^p) = 0 := by
  by_cases he : w = z
  · subst w
    have hz (b : Fin s) : (block z f b).eval z = 0 := by
      rw [block, eval_finsetSum]
      apply sum_eq_zero
      intro j _
      simp [Nat.sub_ne_zero_of_lt j.isLt]
    rw [shifted, evalEval_finsetSum]
    exact sum_eq_zero (fun i _ => by rw [evalEval_mul, evalEval_C, hz, zero_mul])
  have hn := sub_ne_zero.mpr (Ne.symm he)
  have hv := congrArg (fun v : K => (z-w)^J * v) (h he)
  rw [mul_zero] at hv
  simp_rw [Finset.mul_sum] at hv
  rw [sum_comm] at hv
  rw [shifted, evalEval_finsetSum]
  refine Eq.trans (sum_congr rfl ?_) hv
  intro b _
  rw [evalEval_mul, evalEval_C, evalEval_pow, evalEval_X, block, eval_finsetSum,
    Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_sub, eval_C, eval_X,
    pow_sub₀ _ hn j.isLt.le, inv_pow]
  ring

theorem independent_of_no_curve {p : ℕ} {S : Finset K}
    (h : ∀ F : K[X][Y], xdeg F ≤ J → F.natDegree ≤ s - 1 →
      (∀ w ∈ S, F.evalEval w (w ^ p) = 0) → F = 0) :
    PoleIndependent S p J s := by
  intro z _ f hf
  obtain ⟨hx, hy⟩ := shifted_bound z f
  exact shifted_injective z f (h _ hx hy fun w hw => shifted_zero p z w f (hf w hw))

end PaleyPair
end

noncomputable section
namespace PaleyLarge

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K] {p d h : ℕ} [CharP K p] [Fact p.Prime] {s : Finset K}

omit [Fact p.Prime] in
lemma binom (hd : 2*d = p+1) (hp : p.Prime) : ∀ j ≤ d, (d.choose j : K) ≠ 0 := by
  intro j hj
  rw [Ne, CharP.cast_eq_zero_iff K p]
  intro hdv
  have hfac : p ∣ d.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hj]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdv _) _
  have h1 := hp.one_lt
  have := hp.dvd_factorial.mp hfac
  omega

theorem independent (hd : 2*d = p+1) (hh : 2*h+1 = p)
    (hp : 100000 ≤ p) (ho : Odd d) (hs : s.card = d+1)
    (hc : ∀ z ∈ s, (z^p)^p = z)
    (he : ∀ z ∈ s, ∀ w ∈ s, (z-w)^d = (z^p - w^p)^d)
    (hcomp : PaleyDense.Envelope p h s id (fun z => z^p))
    (hna : ¬ ∃ a b : K, a^d = 1 ∧ ∀ z ∈ s, z^p = a*z+b) :
    PaleyPair.PoleIndependent s p 100 25 := by
  classical
  apply PaleyPair.independent_of_no_curve
  intro F hX hY hm
  by_contra hne
  let σ := frobenius K p
  have hx : Set.InjOn (id : K → K) ↑s := Function.injective_id.injOn
  obtain ⟨D,t,ht,hD,hDx,hDy,hsize,hmark⟩ := PaleyDense.majority_curve
    hh hp (by omega : p+3 = 2*s.card) hx σ (fun _ _ => rfl) hc hcomp hne hX hY hm
  have h2 : (2:K) ≠ 0 := by
    have h' : (↑(2:ℕ):K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa only [Nat.cast_ofNat] using h'
  have hb := binom (K := K) hd (Fact.out : p.Prime)
  exact hna (PaleyLine.of_linear_curve hx σ.injective.injOn hs ho hb
    (fun z hz w hw => (he z hz w hw).symm) h2 σ (fun _ _ => rfl) hc
    ht (by omega) hsize hD hDx.le hDy.le hmark)

end PaleyLarge
end

namespace PaleyLarge

open SquareFields Finset

/-- Leaf version of the prime theorem. The geometric hypothesis concerns
the algebraic closure only, with no further assumptions on that field. -/
theorem prime_reduction {E K : Type*} [Field E] [Field K] [Fintype E] {p h d : ℕ}
    [Fact p.Prime] [CharP K p] (φ : E →+* K)
    (hsize : Fintype.card E = p^2) (hP : 100000 ≤ p)
    (hd : 2*d = p+1) (hh : 2*h+1 = p) (ho : Odd d)
    (hgeom : ∀ s : Finset K, (∀ z ∈ s, (z^p)^p = z) →
      (∀ z ∈ s, ∀ w ∈ s, (z-w)^d = (z^p-w^p)^d) →
      PaleyDense.Envelope p h s id (fun z => z^p)) :
    Gap E p := by
  classical
  by_contra hbad
  have hp : p.Prime := Fact.out
  obtain ⟨s,hs,_,hc,he,hna⟩ := exceptional φ hsize hp.isPrimePow hd hbad
  have hb := binom (K := K) hd hp
  let σ := frobenius K p
  have hcf := (Conjectures.ArxivProblems.PowerDifferenceRigidity d (by omega) hb s σ
    (by omega) (fun z hz w hw => (he z hz w hw).symm)).resolve_left hna
  have hi := independent hd hh hP ho hcf.1 hc he (hgeom s hc he) hna
  have hr := PaleyMove.moving_relation hp hP hd rfl hcf.1
    (fun z hz w hw => he w hw z hz)
  exact PaleyPole.prime_contradiction hp hP hd rfl hcf.1 hr hi

end PaleyLarge
