import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.DigitShifts
import Conjectures.ArxivProblems.PaleyCliqueGap.Specialization
import Conjectures.ArxivProblems.PaleyCliqueGap.Norm

noncomputable section

namespace PaleyCurve.Fibre

open Polynomial Polynomial.Bivariate Finset Module

variable {K : Type*} [Field K]

private def ev (x : K) : K[X] →ₗ[K] K where
  toFun := eval x
  map_add' := fun _ _ => eval_add
  map_smul' := by intro c f; rw [eval_smul]; rfl

section Contact

variable {I V W : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

/-- A specialization of high nullity contributes the corresponding order
to the polynomial determinant. -/
theorem det_nullity (a : K) (M : Matrix I I K[X]) (L : V →ₗ[K] W)
    (b : Basis I K V) (c : Basis I K W)
    (hM : M.map (evalRingHom a) = L.toMatrix b c) :
    (X - C a) ^ finrank K (LinearMap.ker L) ∣ M.det := by
  let T := b.constr K (fun j i => M i j)
  have he : formMatrix b T = M := by
    ext i j : 1
    simp only [formMatrix, Matrix.of_apply, T, Basis.constr_basis]
  have hT (i : I) : (ev a).comp ((LinearMap.proj i).comp T) = (c.coord i).comp L := by
    apply b.ext
    intro j
    simp only [LinearMap.comp_apply, T, Basis.constr_basis, LinearMap.proj_apply,
      Basis.coord_apply]
    exact (congrArg (fun A : Matrix I I K => A i j) hM).trans (LinearMap.toMatrix_apply ..)
  let d := finBasis K (LinearMap.ker L)
  have hi := d.linearIndependent.map' (LinearMap.ker L).subtype
    (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))
  rw [← he]
  have hd : ∀ i j, X - C a ∣ T ((LinearMap.ker L).subtype (d j)) i := by
    intro i j
    rw [dvd_iff_isRoot, IsRoot.def]
    change ((ev a).comp ((LinearMap.proj i).comp T)) (d j).val = 0
    rw [hT, LinearMap.comp_apply, (LinearMap.mem_ker.mp (d j).property), map_zero]
  simpa using det_contact b T hi (X-C a) 1 (fun i j => by simpa using hd i j)

end Contact

section Sylvester

variable {m n : ℕ} {f g : K[X]}

private lemma syzygy_small (hf : f.natDegree = m) (hg : g.natDegree ≤ n) (hf₀ : f ≠ 0)
    (u : K[X]_m) (q : K[X]) (hq : g*u.val = f*q) :
    -q ∈ degreeLT K n := by
  rw [mem_degreeLT, degree_neg]
  by_cases h : q = 0
  · simp [h]
  have h₀ : g * u.val ≠ 0 := hq.symm ▸ mul_ne_zero hf₀ h
  have hu : u.val ≠ 0 := right_ne_zero_of_mul h₀
  have hd := natDegree_mul_le (p := g) (q := u.val)
  rw [hq, natDegree_mul hf₀ h, hf] at hd
  have hu' : u.val.natDegree < m :=
    (natDegree_lt_iff_degree_lt hu).mpr (mem_degreeLT.mp u.property)
  rw [← natDegree_lt_iff_degree_lt h]
  omega

/-- If every common root except possibly one has been accounted for, a
single extra linear factor yields at least m-1 independent syzygies. -/
private lemma nullity (hf : f.natDegree = m) (hg : g.natDegree ≤ n) (hm : 0 < m)
    (A : K[X]_m →ₗ[K] K) (hd : ∀ u : K[X]_m, A u = 0 → f ∣ g*u.val) :
    m - finrank K (LinearMap.range A) ≤ finrank K (LinearMap.ker (sylvesterMap f g hf.le hg)) := by
  let π : K[X]_m × K[X]_n →ₗ[K] K[X]_m := LinearMap.fst K _ _
  let L := sylvesterMap f g hf.le hg
  have hf₀ : f ≠ 0 := by
    intro h
    simp [h] at hf
    omega
  have hker : LinearMap.ker A ≤ (LinearMap.ker L).map π := by
    intro u hu
    obtain ⟨q,hq⟩ := hd u hu
    refine ⟨(u,⟨-q,syzygy_small hf hg hf₀ u q hq⟩), ?_, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change f * (-q) + g*u.val = 0
    rw [hq, mul_neg, neg_add_cancel]
  have hA := A.finrank_range_add_finrank_ker
  rw [finrank_eq_card_basis (degreeLT.basis K m), Fintype.card_fin] at hA
  refine le_trans ?_ ((Submodule.finrank_mono hker).trans (Submodule.finrank_map_le _ _))
  omega

end Sylvester

section Points

variable [IsAlgClosed K]

/-- Repetitions on a specialized fiber are harmless after multiplication
by the fiber derivative. This avoids a separate discriminant estimate. -/
lemma dvd_derivative_mul (f P : K[X]) (h : ∀ z, f.eval z = 0 → P.eval z = 0) :
    f ∣ f.derivative * P := by
  by_cases hd : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd, derivative_C, zero_mul]
    exact dvd_zero _
  have hf₀ : f ≠ 0 := by rintro rfl; exact hd natDegree_zero
  have hdeg : f.degree ≠ 0 := by rw [degree_eq_natDegree hf₀]; exact_mod_cast hd
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f hdeg
  have hP : X-C z ∣ P := dvd_iff_isRoot.mpr (h z hz)
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr hz
  have hg₀ : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hf₀)
  have hsmall : g.natDegree < f.natDegree := by
    rw [hg, natDegree_mul (X_sub_C_ne_zero _) hg₀, natDegree_X_sub_C]
    omega
  have hgP : ∀ t, g.eval t = 0 → P.eval t = 0 := by
    intro t ht
    exact h _ (by rw [hg, eval_mul, ht, mul_zero])
  have hi := dvd_derivative_mul g P hgP
  rw [hg, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
    one_mul, add_mul, mul_assoc]
  exact dvd_add (by rw [mul_comm g P]; exact mul_dvd_mul hP dvd_rfl) (mul_dvd_mul_left _ hi)
termination_by f.natDegree

/-- The loss of at most one root at each mark is measured by Sylvester
nullity, including all multiplicities. -/
private theorem fibre_order (F J : K[X][Y]) (y x : K) (δ : ℕ)
    (hm : 0 < F.natDegree) (hlead : F.leadingCoeff.eval y ≠ 0)
    (h : ∀ z, δ = 0 ∨ z ≠ x → F.evalEval y z = 0 → J.evalEval y z = 0) :
    (X - C y) ^ (F.natDegree-δ) ∣ resultant F (F.derivative*J) := by
  let ρ := evalRingHom y
  let f := F.map ρ
  let g := (F.derivative * J).map ρ
  have hf : f.natDegree = F.natDegree := natDegree_map_of_leadingCoeff_ne_zero ρ hlead
  have hg : g.natDegree ≤ (F.derivative * J).natDegree := natDegree_map_le
  let A : K[X]_(F.natDegree) →ₗ[K] K :=
    if δ = 0 then 0 else (ev x).comp (degreeLT K F.natDegree).subtype
  have hdim : finrank K (LinearMap.range A) ≤ δ := by
    by_cases hδ : δ = 0
    · simp [A, hδ]
    · have hle : finrank K (LinearMap.range A) ≤ 1 := by
        simpa using (LinearMap.range A).finrank_le
      omega
  have hd (u : K[X]_(F.natDegree)) (hu : A u = 0) : f ∣ g * u.val := by
    have haux : ∀ z, f.eval z = 0 → (J.map ρ * u.val).eval z = 0 := by
      intro z hz
      rw [eval_mul]
      by_cases he : δ = 0 ∨ z ≠ x
      · change (F.map (evalRingHom y)).eval z = 0 at hz
        rw [map_evalRingHom_eval] at hz
        rw [show ρ = evalRingHom y by rfl, map_evalRingHom_eval, h z he hz, zero_mul]
      push Not at he
      rw [he.2, show u.val.eval x = 0 by simpa [A, he.1, ev] using hu, mul_zero]
    have hdiv := dvd_derivative_mul f _ haux
    simpa only [f, g, Polynomial.map_mul, derivative_map, mul_assoc] using hdiv
  have hle := (Nat.sub_le_sub_left hdim F.natDegree).trans (nullity hf hg hm A hd)
  refine (pow_dvd_pow _ hle).trans ?_
  apply det_nullity y _ _ (degreeLT.basisProd K _ _) (degreeLT.basis K _)
  rw [degreeLT.basisProd, toMatrix_sylvesterMap']
  exact (sylvester_map_map F (F.derivative*J) _ _ ρ).symm

/-- A separable polynomial of outer degree m has close to m roots per
fiber, with multiplicities accounted for by the single resultant. -/
theorem fibre_bound_count {ι : Type*} [Fintype ι] {F J : K[X][Y]} {δ : ℕ} (hδ : δ ≤ 1)
    (hF : Irreducible F) (hm : 0 < F.natDegree) (hder : F.derivative ≠ 0)
    (hJ : ¬ F ∣ J) (x y : ι → K) (hy : Function.Injective y)
    (h : ∀ i z, δ = 0 ∨ z ≠ x i → F.evalEval (y i) z = 0 → J.evalEval (y i) z = 0) :
    F.natDegree * Fintype.card ι ≤ δ * Fintype.card ι + J.natDegree * xdeg F +
      xdeg J * F.natDegree + 3 * xdeg F * F.natDegree := by
  classical
  let bad := univ.filter (fun i => F.leadingCoeff.eval (y i) = 0)
  let good := univ \ bad
  have hbad : bad.card ≤ xdeg F := by
    by_contra! hmany
    apply leadingCoeff_ne_zero.mpr hF.ne_zero
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (hy.injOn (s := ↑bad)).injective
      (fun i => (mem_filter.mp i.property).2) ?_
    simpa using (coeff_bound F F.natDegree).trans_lt hmany
  have hcard : Fintype.card ι ≤ good.card + xdeg F := by
    rw [show good = univ \ bad by rfl, card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  have hdiv : (∏ i ∈ good, (X - C (y i)) ^ (F.natDegree-δ)) ∣
      resultant F (F.derivative * J) := by
    apply Finset.prod_dvd_of_coprime (fun i _ j _ hij => (pairwise_coprime_X_sub_C hy hij).pow)
    intro i hi
    exact fibre_order F J _ (x i) δ hm (fun hz =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, hz⟩)) (h i)
  have hd := natDegree_derivative_lt hm.ne'
  have hnd : ¬ F ∣ F.derivative * J := fun h' =>
    hd.not_ge (natDegree_le_of_dvd ((hF.prime.dvd_or_dvd h').resolve_right hJ) hder)
  have hresult := PaleyClass.res_ne hF hm.ne' hnd
  have hdeg := (natDegree_le_of_dvd hdiv hresult).trans (elimination_bound F _)
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (y i)).pow _)] at hdeg
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, smul_eq_mul] at hdeg
  have hx : xdeg (F.derivative * J) ≤ xdeg F + xdeg J := by
    rw [xdeg, map_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add (xdeg_derivative_le F) le_rfl)
  have hn : (F.derivative * J).natDegree ≤ F.natDegree + J.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add hd.le le_rfl)
  have hm' : good.card * (F.natDegree-δ+δ) = good.card * F.natDegree := by
    rw [Nat.sub_add_cancel (by omega)]
  nlinarith only [Nat.mul_le_mul_left F.natDegree hcard, hdeg, hm', Nat.mul_le_mul_left δ (card_le_univ good),
    Nat.mul_le_mul_left F.natDegree hx, Nat.mul_le_mul_right (xdeg F) hn]

theorem fibre_contact (F J : K[X][Y]) (y x : K)
    (hm : 0 < F.natDegree) (hlead : F.leadingCoeff.eval y ≠ 0)
    (h : ∀ z, z ≠ x → F.evalEval y z = 0 → J.evalEval y z = 0) :
    (X - C y) ^ (F.natDegree-1) ∣ resultant F (F.derivative*J) := by
  exact fibre_order F J y x 1 hm hlead (fun z hz => h z (hz.resolve_left one_ne_zero))

theorem fibre_bound {ι : Type*} [Fintype ι] {F J : K[X][Y]}
    (hF : Irreducible F) (hm : 0 < F.natDegree) (hder : F.derivative ≠ 0)
    (hJ : ¬ F ∣ J) (x y : ι → K) (hy : Function.Injective y)
    (h : ∀ i z, z ≠ x i → F.evalEval (y i) z = 0 → J.evalEval (y i) z = 0) :
    F.natDegree * Fintype.card ι ≤ Fintype.card ι + J.natDegree * xdeg F +
      xdeg J * F.natDegree + 3 * xdeg F * F.natDegree := by
  simpa only [one_mul] using fibre_bound_count (δ := 1) le_rfl hF hm hder hJ x y hy
    (fun i z hz => h i z (hz.resolve_left one_ne_zero))

end Points

end PaleyCurve.Fibre

end

noncomputable section

namespace PaleyCurve.Fibre

open Polynomial Polynomial.Bivariate Finset Module

variable {K : Type*} [Field K]

section Euler

variable {F P : K[X][Y]}

/-- If P is constant in the horizontal derivative, divisibility by
a horizontally separable factor automatically implies divisibility twice,
and hence divisibility of the vertical derivative. -/
lemma derivative_dvd (hF : Irreducible F) (hfx : 0 < xdeg F)
    (hsep : (swap F).derivative ≠ 0)
    (hP : (swap P).derivative = 0) (hd : F ∣ P) :
    F ∣ P.derivative := by
  obtain ⟨R, rfl⟩ := hd
  rw [map_mul, derivative_mul] at hP
  have he := congrArg (swap (R := K)) hP
  rw [map_add, map_mul, map_mul, map_zero, swap_swap_apply, swap_swap_apply] at he
  have h₁ : F ∣ swap (swap F).derivative * R := by
    refine ⟨-(swap (swap R).derivative), ?_⟩
    rw [eq_neg_of_add_eq_zero_left he]
    ring
  have h₂ : F ∣ R := (hF.prime.dvd_or_dvd h₁).resolve_left (by
    intro h
    have hs := map_dvd (swap (R := K)) h
    rw [swap_swap_apply] at hs
    exact (natDegree_derivative_lt hfx.ne').not_ge (natDegree_le_of_dvd hs hsep))
  rw [derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_right h₂ _) (dvd_mul_right _ _)

private lemma euler (A : K[X][Y]) (hA : A.derivative = 0) (m : ℕ) :
    Y * (A * Y ^ m).derivative = (m : K[X][Y]) * (A * Y ^ m) := by
  rw [derivative_mul, hA, zero_mul, zero_add, derivative_X_pow, C_eq_natCast]
  cases m with
  | zero => simp
  | succ m =>
      rw [Nat.succ_sub_one, pow_succ]
      ring

private lemma cast_ne {p a b : ℕ} [CharP K p] (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    (a : K) ≠ (b : K) := by
  have hlt {u v : ℕ} (huv : u < v) (hv : v < p) : (u : K) ≠ (v : K) := by
    intro h
    have hz : ((v-u : ℕ) : K) = 0 := by rw [Nat.cast_sub huv.le, h, sub_self]
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt huv) (by omega)
      ((CharP.cast_eq_zero_iff K p _).mp hz)
  exact (lt_or_gt_of_ne hne).elim (fun h => hlt h hb) (fun h => (hlt h ha).symm)

/-- Distinct small vertical powers remain independent modulo F over
elements with both derivatives zero. Eliminate one weight at a time by
the Euler operator, so no function-field construction is needed. -/
theorem extract {ι : Type*} {p : ℕ} [CharP K p]
    (hF : Irreducible F) (hfx : 0 < xdeg F) (hsep : (swap F).derivative ≠ 0)
    (m : ι → ℕ) (hm : Function.Injective m) (hmp : ∀ j, m j < p)
    (s : Finset ι) (A : ι → K[X][Y]) (hx : ∀ j, (swap (A j)).derivative = 0)
    (hy : ∀ j, (A j).derivative = 0)
    (hd : F ∣ ∑ j ∈ s, A j * Y ^ m j) (i : ι) (hi : i ∈ s) : F ∣ A i := by
  classical
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    by_cases hs : ∃ j ∈ s, j ≠ i
    · obtain ⟨j,hj,hji⟩ := hs
      let B := fun k => ((m k : K[X][Y]) - m j) * A k
      have hBx (k : ι) : (swap (B k)).derivative = 0 := by
        simp only [B, map_mul, map_sub, map_natCast, derivative_mul,
          derivative_natCast, hx, sub_zero, zero_mul, mul_zero, zero_add]
      have hBy (k : ι) : (B k).derivative = 0 := by
        simp only [B, derivative_mul, derivative_sub, derivative_natCast, hy, sub_zero,
          zero_mul, mul_zero, zero_add]
      have hd₀ : (swap (∑ k ∈ s, A k * Y ^ m k)).derivative = 0 := by
        simp only [map_sum, map_mul, map_pow, swap_Y, derivative_mul, hx, zero_mul,
          derivative_pow, derivative_C, mul_zero, zero_add, sum_const_zero]
      have hE := derivative_dvd hF hfx hsep hd₀ hd
      have hdB : F ∣ ∑ k ∈ s.erase j, B k * Y ^ m k := by
        have hsum := sum_erase_add s (fun k => B k * Y ^ m k) hj
        simp only [show B j = 0 by simp [B], zero_mul, add_zero] at hsum
        rw [hsum]
        convert dvd_sub (dvd_mul_of_dvd_right hE Y)
            (dvd_mul_of_dvd_right hd (m j : K[X][Y])) using 1
        rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [euler _ (hy k)]
        dsimp only [B]
        ring
      have hBi := ih (s.erase j) (erase_ssubset hj) B hBx hBy hdB (mem_erase.mpr ⟨hji.symm,hi⟩)
      have hunit : IsUnit ((m i : K[X][Y]) - m j) := by
        have hne : (m i : K) - m j ≠ 0 :=
          sub_ne_zero.mpr (cast_ne (hmp i) (hmp j) (hm.ne hji.symm))
        simpa only [map_sub, map_natCast] using isUnit_C.mpr (isUnit_C.mpr hne.isUnit)
      exact hunit.dvd_mul_left.mp hBi
    · have hsing : s = {i} := by
        ext j
        rw [mem_singleton]
        exact ⟨fun hj => by_contra fun hji => hs ⟨j,hj,hji⟩, fun h => h ▸ hi⟩
      rw [hsing, sum_singleton] at hd
      apply (hF.prime.dvd_or_dvd hd).resolve_right
      intro h
      have hs := map_dvd (swap (R := K)) (hF.prime.dvd_of_dvd_pow h)
      rw [swap_Y] at hs
      have hle := natDegree_le_of_dvd hs (C_ne_zero.mpr X_ne_zero)
      rw [natDegree_C] at hle
      exact hfx.not_ge hle

end Euler

section Kernel

variable {t p H a : ℕ} {h : Fin t → K[X][Y]}

private def weight (K : Type*) [Field K] {t : ℕ} (j : Fin t) : K :=
  (-1 : K) ^ (t-1-j.val) * ((t-1).choose j.val : K)

private lemma weight_ne_zero [CharP K p] [Fact p.Prime] (ht : t-1 < p) (j : Fin t) :
    weight K j ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  intro h
  have hd := (CharP.cast_eq_zero_iff K p _).mp h
  have hfact : p ∣ (t-1).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show j.val ≤ t-1 by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact ht.not_ge ((Fact.out : p.Prime).dvd_factorial.mp hfact)

def kernelForm (p : ℕ) (h : Fin t → K[X][Y]) : K[X][Y] :=
  ∑ j, (CC (weight K j) * h j)^p * Y^(t-1-j.val)

lemma kernel_eval [CharP K p] [Fact p.Prime] (h : Fin t → K[X][Y]) (z u : K) :
    (kernelForm p h).evalEval z (u^p) =
      (∑ j : Fin t, ((X-C u)^(t-1)).coeff j.val * (h j).evalEval z (u^p))^p := by
  rw [kernelForm, evalEval_finsetSum, sum_pow_char]
  refine sum_congr rfl fun j _ => ?_
  have hp : (u ^ p) ^ (t-1-j.val) = (u ^ (t-1-j.val)) ^ p := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [evalEval_mul, evalEval_pow, evalEval_mul, evalEval_CC, evalEval_pow,
    evalEval_X, hp, ← mul_pow, sub_eq_add_neg, ← map_neg, coeff_X_add_C_pow]
  unfold weight
  rw [show -u = (-1 : K)*u by ring, mul_pow (-1)]
  congr 1
  ring

private lemma pow_zero_derivative [CharP K p] (A : K[X][Y]) :
    (A^p).derivative = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero K[X] p, map_zero, zero_mul, zero_mul]

lemma kernel_nonzero [CharP K p] [Fact p.Prime] {F : K[X][Y]}
    (ht : t-1 < p) (hF : Irreducible F) (hfx : 0 < xdeg F)
    (hsep : (swap F).derivative ≠ 0) (hnz : ∃ i, ¬ F ∣ h i) :
    ¬ F ∣ kernelForm p h := by
  intro hd
  obtain ⟨i,hi⟩ := hnz
  let m := fun j : Fin t => t-1-j.val
  have hm : Function.Injective m := by
    intro j k he
    simp only [m] at he
    exact Fin.ext (by omega)
  have hmp (j : Fin t) : m j < p := lt_of_le_of_lt (Nat.sub_le _ _) ht
  have hh := extract hF hfx hsep m hm hmp univ (fun j => (CC (weight K j) * h j)^p)
    (fun j => by rw [map_pow, pow_zero_derivative]) (fun j => pow_zero_derivative _)
    hd i (mem_univ _)
  have hunit : IsUnit (CC (weight K i)) :=
    isUnit_C.mpr (isUnit_C.mpr (weight_ne_zero ht i).isUnit)
  exact hi (hunit.dvd_mul_left.mp (hF.prime.dvd_of_dvd_pow hh))

lemma kernel_xdeg (p : ℕ) (hh : ∀ i, xdeg (h i) ≤ H) :
    xdeg (kernelForm p h) ≤ p*H := by
  rw [xdeg, kernelForm, map_sum]
  apply natDegree_sum_le_of_forall_le
  intro j _
  rw [map_mul, map_pow, map_mul, map_pow, swap_C_C, swap_Y]
  have h₁ : (CC (weight K j) * swap (h j)).natDegree ≤ H := by
    apply natDegree_mul_le.trans
    rw [CC, natDegree_C, zero_add]
    exact hh j
  apply natDegree_mul_le.trans
  rw [← map_pow, natDegree_C, add_zero]
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ h₁)

lemma kernel_ydeg (p : ℕ) (hh : ∀ i, (h i).natDegree ≤ a) :
    (kernelForm p h).natDegree ≤ p*a+(t-1) := by
  rw [kernelForm]
  apply natDegree_sum_le_of_forall_le
  intro j _
  have h₁ : (CC (weight K j) * h j).natDegree ≤ a := by
    apply natDegree_mul_le.trans
    rw [CC, natDegree_C, zero_add]
    exact hh j
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  exact Nat.add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left _ h₁)) (Nat.sub_le _ _)

end Kernel

end PaleyCurve.Fibre

end

noncomputable section

namespace PaleyCurve.Fibre

open Polynomial Polynomial.Bivariate Finset Module

variable {K : Type*} [Field K]

lemma eval_swap (F : K[X][Y]) (a b : K) :
    (swap F).evalEval a b = F.evalEval b a := by
  simpa only [coe_aevalAeval_eq_evalEval] using aevalAeval_swap a b F

/-- The separable right-kernel estimate for the last spectral pencil.
The bound is stated without taking a quotient by its numerical denominator. -/
theorem kernelEstimateCount (K ι : Type*) [Field K] [IsAlgClosed K] [Fintype ι]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {δ : ℕ} (hδ : δ ≤ 1)
    {t a H : ℕ} {x u : ι → K} {F : K[X][Y]} {h : Fin t → K[X][Y]}
    (hp : 3 ≤ p) (ht : 2*t = p+1) (_hx : Function.Injective x) (hu : Function.Injective u)
    (hF : Irreducible F) (hfx : 0 < xdeg F) (_hfy : 0 < F.natDegree)
    (hsep : derivative (swap F) ≠ 0)
    (hnz : ∃ j, ¬ F ∣ h j)
    (hH : ∀ j, xdeg (h j) ≤ H) (ha : ∀ j, (h j).natDegree ≤ a)
    (hpoint : ∀ i z, δ = 0 ∨ z ≠ x i → F.evalEval z ((u i)^p) = 0 →
      ∑ j : Fin t, ((X-C (u i))^(t-1)).coeff j.val * (h j).evalEval z ((u i)^p) = 0) :
    xdeg F * Fintype.card ι ≤ δ * Fintype.card ι + p*H*F.natDegree +
      (3*F.natDegree + p*a + (t-1)) * xdeg F := by
  let y := fun i => (u i)^p
  have hy : Function.Injective y := by
    intro i j hij
    apply hu
    apply (frobenius K p).injective
    exact hij
  let J := kernelForm p h
  have hJ : ¬swap F ∣ swap J := by
    intro hd
    have hs := map_dvd (swap (R := K)) hd
    rw [swap_swap_apply, swap_swap_apply] at hs
    exact kernel_nonzero (p := p) (by omega) hF hfx hsep hnz hs
  have hzero : ∀ i z, δ = 0 ∨ z ≠ x i → (swap F).evalEval (y i) z = 0 →
      (swap J).evalEval (y i) z = 0 := by
    intro i z hz hP
    rw [eval_swap] at hP ⊢
    dsimp only [J,y]
    rw [kernel_eval, hpoint i z hz hP, zero_pow (by omega)]
  have hb := fibre_bound_count hδ (hF.map (swap (R := K))) hfx hsep hJ x y hy hzero
  have hJx : (swap J).natDegree ≤ p*H := kernel_xdeg p hH
  have hJy : xdeg (swap J) ≤ p*a+(t-1) := by
    rw [xdeg, swap_swap_apply]
    exact kernel_ydeg p ha
  rw [show xdeg (swap F) = F.natDegree by rw [xdeg, swap_swap_apply]] at hb
  change (swap F).natDegree * _ ≤ _ + _ +
    (3*F.natDegree + p*a + (t-1)) * (swap F).natDegree
  nlinarith only [hb, Nat.mul_le_mul_right F.natDegree hJx,
    Nat.mul_le_mul_right (swap F).natDegree hJy]

theorem kernelEstimate (K ι : Type*) [Field K] [IsAlgClosed K] [Fintype ι]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {t a H : ℕ} {x u : ι → K} {F : K[X][Y]} {h : Fin t → K[X][Y]}
    (hp : 3 ≤ p) (ht : 2*t = p+1) (_hx : Function.Injective x) (hu : Function.Injective u)
    (hF : Irreducible F) (hfx : 0 < xdeg F) (_hfy : 0 < F.natDegree)
    (hsep : derivative (swap F) ≠ 0)
    (hnz : ∃ j, ¬ F ∣ h j)
    (hH : ∀ j, xdeg (h j) ≤ H) (ha : ∀ j, (h j).natDegree ≤ a)
    (hpoint : ∀ i z, z ≠ x i → F.evalEval z ((u i)^p) = 0 →
      ∑ j : Fin t, ((X-C (u i))^(t-1)).coeff j.val * (h j).evalEval z ((u i)^p) = 0) :
    xdeg F * Fintype.card ι ≤ Fintype.card ι + p*H*F.natDegree +
      (3*F.natDegree + p*a + (t-1)) * xdeg F := by
  simpa only [one_mul] using kernelEstimateCount K ι p (δ := 1) le_rfl hp ht _hx hu
    hF hfx _hfy hsep hnz hH ha (fun i z hz => hpoint i z (hz.resolve_left one_ne_zero))

end PaleyCurve.Fibre

end

/-! Descent in the inner variable when its derivative vanishes. -/

noncomputable section

namespace PaleyShift

open Polynomial Polynomial.Bivariate PaleyRows Finset

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
  {F G : K[X][Y]}

omit [Fact p.Prime] [CharP K p] in
lemma coeff_deriv_zero (h : derivative (swap F) = 0) (j : ℕ) :
    derivative (F.coeff j) = 0 := by
  ext i
  have hh := congrArg (fun R : K[X][Y] => (R.coeff i).coeff j) h
  rw [coeff_derivative, ← map_natCast C, ← map_one C, ← map_add C, coeff_mul_C,
    swap_coeff_coeff, coeff_zero, coeff_zero] at hh
  rw [coeff_derivative, coeff_zero]
  exact hh

lemma frobenius_descent [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (h : derivative (swap F) = 0) :
    ∃ G : K[X][Y], G.map (frobenius K[X] p) = F := by
  have point (j : ℕ) : ∃ g : K[X], frobenius K[X] p g = F.coeff j := by
    have he := expand_contract p (coeff_deriv_zero h j) (Fact.out : p.Prime).ne_zero
    rw [polynomial_expand_eq] at he
    exact ⟨_,he⟩
  choose g hg using point
  refine ⟨∑ j ∈ F.support, monomial j (g j),?_⟩
  rw [Polynomial.map_sum]
  simp only [map_monomial,hg]
  exact sum_monomial_eq F

lemma unit_of_frobenius (h : IsUnit (G.map (frobenius K[X] p))) : IsUnit G := by
  have hd := natDegree_eq_zero_of_isUnit h
  rw [natDegree_map_eq_of_injective (frobenius_inj K[X] p)] at hd
  have he := eq_C_of_natDegree_eq_zero hd
  rw [he, Polynomial.map_C, isUnit_C] at h
  rw [he,isUnit_C]
  exact (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp h

lemma irreducible_of_frobenius (h : Irreducible (G.map (frobenius K[X] p))) :
    Irreducible G := by
  rw [irreducible_iff] at h ⊢
  refine ⟨fun hu => h.1 (hu.map (mapRingHom (frobenius K[X] p))),?_⟩
  intro A B he
  have hab := h.2 (congrArg (Polynomial.map (frobenius K[X] p)) he |>.trans
    (Polynomial.map_mul _))
  exact hab.imp unit_of_frobenius unit_of_frobenius

lemma xdeg_frobenius (p : ℕ) [Fact p.Prime] [CharP K p] (G : K[X][Y]) :
    xdeg (G.map (frobenius K[X] p)) = xdeg G * p := by
  apply le_antisymm
  · apply xdeg_le_iff.mpr
    intro j
    rw [coeff_map, frobenius_def, natDegree_pow,Nat.mul_comm p]
    exact Nat.mul_le_mul_right _ (xdeg_le_iff.mp (le_refl (xdeg G)) j)
  · rw [← Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos]
    apply xdeg_le_iff.mpr
    intro j
    rw [Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos]
    have h := xdeg_le_iff.mp (le_refl (xdeg (G.map (frobenius K[X] p)))) j
    rwa [coeff_map, frobenius_def, natDegree_pow,Nat.mul_comm p] at h

lemma frobenius_zero {x u : K} (h : (G.map (frobenius K[X] p)).evalEval x (u^p) = 0) :
    G.evalEval x u = 0 := by
  change eval x (eval (C (u^p)) (G.map (frobenius K[X] p))) = 0 at h
  rw [map_pow] at h
  change eval x (eval (frobenius K[X] p (C u)) (G.map (frobenius K[X] p))) = 0 at h
  rw [eval_map_apply,frobenius_def,eval_pow] at h
  exact (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp h

end PaleyShift

/-! Inseparable factors give a pure specialization at every marked fibre
after applying the inverse of Frobenius once to each coefficient. -/

noncomputable section

namespace PaleyShift

open Polynomial Polynomial.Bivariate PaleyRows PaleyDigits PaleyMixed Finset

variable {K ι : Type*} [Field K] {p e d t c a Q : ℕ} {x ε : ι → K}
  {F : K[X][Y]} {s : Finset ι}

lemma eval_substituted (z : K) (Q : ℕ) (R : K[X][Y]) :
    R.evalEval z (z^Q) = eval z (eval (X^Q) R) := by
  induction R using Polynomial.induction_on' with
  | add R S hR hS => rw [evalEval_add,eval_add,eval_add,hR,hS]
  | monomial j f =>
    change eval z (eval (C (z^Q)) (monomial j f)) = _
    simp [eval_monomial]

variable [Fact p.Prime] [CharP K p] [IsAlgClosed K]

theorem inseparable_cost (hF : Irreducible F) (hu : 0 < xdeg F)
    (hv : 0 < F.natDegree) (hv' : F.natDegree ≤ t) (hd : derivative (swap F) = 0)
    (hx : Function.Injective x) (hcap : s.card ≤ Q*p) (ha : a ≤ c)
    (hmark : ∀ i ∈ s, F.evalEval (x i) ((x i^Q)^p) = 0)
    (hpt : ∀ i, ∃ R : K[X][Y], xdeg R ≤ a ∧ R.natDegree ≤ p ∧
      (∀ z, R.evalEval (x z) (x z^Q) = 0) ∧
      eval (C (x i^Q)) R = -((X-C (x i))^a))
    (hban : ∀ G : K[X][Y], 0 < xdeg G → xdeg G < Q → G.natDegree ≤ t →
        (∀ i, eval (C (x i^Q)) G ∣ (X-C (x i))^a) → False) :
    s.card ≤ xdeg F + c*F.natDegree := by
  by_contra! hmany
  obtain ⟨G,rfl⟩ := frobenius_descent p hd
  have hG := irreducible_of_frobenius hF
  rw [xdeg_frobenius] at hu hmany
  have he : (G.map (frobenius K[X] p)).natDegree = G.natDegree :=
    natDegree_map_eq_of_injective (frobenius_inj K[X] p) G
  rw [he] at hv hv' hmany
  have hlow : xdeg G < Q := by
    by_contra! hn
    have := Nat.mul_le_mul_right p hn
    omega
  refine hban G (Nat.pos_of_mul_pos_right hu) hlow hv' ?_
  intro i
  obtain ⟨R,hr,hr',hz,hsp⟩ := hpt i
  have hdiv : G ∣ R := by
    refine PaleyCurve.divides_of_many (s := s) (y := fun i => x i^Q) hG
      hv.ne' hx.injOn (fun i hi => frobenius_zero (hmark i hi)) (fun i _ => hz i) ?_
    change G.natDegree * xdeg R + R.natDegree * xdeg G < s.card
    have h1 := Nat.mul_le_mul_left G.natDegree (hr.trans ha)
    have h2 := Nat.mul_le_mul_right (xdeg G) hr'
    rw [Nat.mul_comm _ c] at h1
    rw [Nat.mul_comm p] at h2
    omega
  have hdv : eval (C (x i^Q)) G ∣ eval (C (x i^Q)) R := eval_dvd hdiv
  rwa [hsp,dvd_neg] at hdv

variable [Fintype ι] {A B : I p d → K[X]}

theorem last_inseparable
    (hp : 3 ≤ p) (he : 2 ≤ e) (ht : 2*t=p+1) (hd : 2*d=p^e+1)
    (hx : Function.Injective x) (hs : d < Fintype.card ι) (hN : Fintype.card ι ≤ p^e)
    (hfix : ∀ i, x i^(p^(e+e)) = x i)
    (hxy : ∀ i j, (x i-x j)^d = ε i * ε j * (x i^(p^e)-x j^(p^e))^d)
    (hA : ∀ i, (A i).support ⊆ J p d) (hB : ∀ i, (B i).support ⊆ J p d)
    (ha : ∀ i z, (A i).eval (x z) = ε z * (x z^(p^e))^i.val)
    (hab : ∀ i z, (B i).eval (x z) = x z^(p^e) * (A i).eval (x z))
    (hc : (p^(e-1)+1)/2 ≤ c)
    (hsize : t*t + p*p + t < Fintype.card ι)
    (hsize' : t*p^(e-2)+1+t < Fintype.card ι)
    (hnm : ∀ T : Finset ι, Fintype.card ι ≤ T.card+t →
      ¬ HasMobius (fun i : T => x i.val) (p^e))
    (hF : Irreducible F) (hu : 0 < xdeg F) (hv : 0 < F.natDegree)
    (hv' : F.natDegree ≤ t) (hder : derivative (swap F) = 0)
    (hmark : ∀ i ∈ s, F.evalEval (x i) (x i^(p^e)) = 0) :
    s.card ≤ xdeg F + c*F.natDegree := by
  have hj : 1 ≤ e-1 := by omega
  have hje : e-1 ≤ e := by omega
  have h1 : e-(e-1)=1 := by omega
  have hq : p^(e-1)*p = p^e := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  refine inseparable_cost (Q := p^(e-1)) hF hu hv hv' hder hx ?_ hc ?_ ?_ ?_
  · rw [hq]
    exact (Finset.card_le_univ _).trans hN
  · intro i hi
    rw [← pow_mul,hq]
    exact hmark i hi
  · intro i
    obtain ⟨L,_,_,_,hz,hx',hy',hs'⟩ := pointed_factors hp hd hj hje hx hs hxy hA hB ha hab i
    refine ⟨_,hx',?_,fun z => (eval_substituted _ _ _).trans (hz z),hs'⟩
    exact hy'.trans (by rw [h1,pow_one])
  · intro G hpos hlow hu' hdv
    obtain ⟨T,ht',hm⟩ := pure_forces_mobius hje hx hfix hpos hlow hu' hdv
      (by rw [h1,pow_succ,pow_one]; nlinarith)
      (by rwa [h1,pow_one]) (by rwa [Nat.sub_sub])
    exact hnm T ht' hm

end PaleyShift

/-! A right kernel modulo an irreducible factor imposes a vanishing
condition at all other points of any marked fibre. -/

noncomputable section

namespace PaleyShift

open Polynomial Polynomial.Bivariate Finset

variable {K κ : Type*} [Field K] {p t a : ℕ}

def dotRow (p : ℕ) (h : Fin t → K[X][Y]) (R : K[X][Y]) : K[X][Y] :=
  ∑ j : Fin t, (C (-R.coeff j.val) - Y*C (R.coeff (p+j.val))) * h j

lemma dot_span {R : κ → K[X][Y]} {P F : K[X][Y]} {h : Fin t → K[X][Y]}
    (hker : ∀ i, F ∣ dotRow p h (R i))
    (hP : P ∈ Submodule.span K[X] (Set.range R)) : F ∣ dotRow p h P := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨i,rfl⟩ := hP
    exact hker i
  | zero => simp [dotRow]
  | add A B _ _ hA hB =>
    have he : dotRow p h (A+B) = dotRow p h A + dotRow p h B := by
      unfold dotRow
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp only [coeff_add,map_add,map_neg]
      ring
    rw [he]
    exact dvd_add hA hB
  | smul c A _ hA =>
    have he : dotRow p h (c • A) = C c * dotRow p h A := by
      unfold dotRow
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [smul_eq_C_mul,coeff_C_mul,map_mul,map_neg]
      ring
    rw [he]
    exact dvd_mul_of_dvd_right hA _

def pointForm (p t a : ℕ) (x u v : K) (L : K[X][Y]) : K[X][Y] :=
  (Y^p-C (C v))*L - C ((X-C x)^a) * (((X-C u)^(t-1)).map C)

lemma point_high {x u v : K} {L : K[X][Y]} (ht : t ≤ p) (hL : L.natDegree < t)
    (i : Fin t) : (pointForm p t a x u v L).coeff (p+i.val) = L.coeff i.val := by
  have hlo : L.coeff (p+i.val) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hhi : ((X-C u)^(t-1)).coeff (p+i.val) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_pow,natDegree_X_sub_C]
    omega
  rw [pointForm,sub_mul,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_map,
    hhi,hlo,Nat.add_comm,coeff_X_pow_mul]
  simp

lemma point_low {x u v : K} {L : K[X][Y]} (ht : t ≤ p)
    (i : Fin t) : (pointForm p t a x u v L).coeff i.val =
    -(C v * L.coeff i.val) - (X-C x)^a * C (((X-C u)^(t-1)).coeff i.val) := by
  rw [pointForm,sub_mul,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_map,
    coeff_X_pow_mul', ite_eq_right (show ¬ p ≤ i.val by omega),zero_sub]

theorem dot_off_center {R : κ → K[X][Y]} {F : K[X][Y]} {h : Fin t → K[X][Y]}
    (hker : ∀ i, F ∣ dotRow p h (R i))
    {x u v z : K} {L : K[X][Y]} (ht : t ≤ p) (hL : L.natDegree < t)
    (hP : pointForm p t a x u v L ∈ Submodule.span K[X] (Set.range R))
    (hz : z ≠ x) (hF : F.evalEval z v = 0) :
    ∑ j : Fin t, ((X-C u)^(t-1)).coeff j.val * (h j).evalEval z v = 0 := by
  obtain ⟨G,hG⟩ := dot_span hker hP
  have hh : (dotRow p h (pointForm p t a x u v L)).evalEval z v = 0 := by
    rw [hG,evalEval_mul,hF,zero_mul]
  rw [dotRow,evalEval_finsetSum] at hh
  apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero a (sub_ne_zero.mpr hz))
  rw [mul_sum]
  refine Eq.trans ?_ hh
  apply sum_congr rfl
  intro i _
  rw [point_high ht hL,point_low ht]
  simp only [evalEval_mul,evalEval_sub,evalEval_C,evalEval_X,eval_neg,eval_mul,eval_sub,
    eval_pow,eval_X,eval_C]
  ring

end PaleyShift

/-! The pointed row supplies the specialization in the separable factor
estimate, with no restriction on the choice of row basis. -/

noncomputable section

namespace PaleyShift

open Polynomial Polynomial.Bivariate Finset PaleyRows PaleyDigits PaleyMixed

variable {K ι κ : Type*} [Field K] {p e d t : ℕ} [Fact p.Prime] [CharP K p]

lemma pointed_as_form (ht : 2*t=p+1) (x : K) (a b : ℕ) (L : K[X]) :
    (Y-C (C (x^b)))^((p-1)/2) * innerRow b a ((p-1)/2) x L =
      pointForm p t a x (x^b) ((x^b)^p) (blocks b L) := by
  have he : (p-1)/2+( (p-1)/2+1) = p := by omega
  rw [innerRow, mul_sub, ← mul_assoc, ← pow_add,he,sub_pow_char, ← map_pow,
    ← map_pow,pointForm,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C, show t-1=(p-1)/2 by omega,mul_comm _ (C ((X-C x)^a))]

variable [Fintype ι] {x ε : ι → K} {A B : I p d → K[X]}

theorem last_off_center {R : κ → K[X][Y]} {F : K[X][Y]} {h : Fin t → K[X][Y]}
    (hp : 3 ≤ p) (he : 2 ≤ e) (ht : 2*t=p+1) (hd : 2*d=p^e+1)
    (hx : Function.Injective x) (hs : d < Fintype.card ι)
    (hxy : ∀ i j, (x i-x j)^d = ε i * ε j * (x i^(p^e)-x j^(p^e))^d)
    (hA : ∀ i, (A i).support ⊆ J p d) (hB : ∀ i, (B i).support ⊆ J p d)
    (ha : ∀ i z, (A i).eval (x z) = ε z * (x z^(p^e))^i.val)
    (hab : ∀ i z, (B i).eval (x z) = x z^(p^e) * (A i).eval (x z))
    (hspan : Submodule.span K[X] (Set.range R) =
      rowModule (stage (pairs (p^e) A B) p (e-1)))
    (hker : ∀ i, F ∣ dotRow p h (R i))
    (i : ι) (z : K) (hz : z ≠ x i) (hF : F.evalEval z ((x i^(p^(e-1)))^p) = 0) :
    ∑ j : Fin t, ((X-C (x i^(p^(e-1))))^(t-1)).coeff j.val *
      (h j).evalEval z ((x i^(p^(e-1)))^p) = 0 := by
  have hj : 1 ≤ e-1 := by omega
  have hje : e-1 ≤ e := by omega
  have h1 : e-(e-1)=1 := by omega
  obtain ⟨L,hL,_,hr,_,_,_,_⟩ := pointed_factors hp hd hj hje hx hs hxy hA hB ha hab i
  have hb : (blocks (p^(e-1)) L).natDegree < t := by
    apply lt_of_le_of_lt (ydeg_blocks_le
      (fun k hk => J_le (J_high hp hd (hL hk) hj hje)))
    rw [h1,pow_one]
    omega
  refine dot_off_center hker (a := (p^(e-1)+1)/2) (by omega) hb ?_ hz hF
  rw [h1,pow_one,pointed_as_form ht] at hr
  rw [hspan]
  apply Submodule.subset_span
  have hm := mem_shifts hr (Nat.zero_le (budget p (e-1)))
  rw [mulX_zero,LinearMap.id_apply] at hm
  exact hm

end PaleyShift
