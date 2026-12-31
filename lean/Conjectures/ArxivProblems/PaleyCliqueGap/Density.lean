import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.Charts

/-!
# Locating a dense curve of equal bidegrees

For any involution on a set of marked pairs, compare each unbalanced
component with its conjugate transpose. The loss is charged to the two
coordinate degrees separately.
-/

noncomputable section
namespace PaleyDense

open Polynomial Polynomial.Bivariate Finset PairedCharts PaleyCurve

variable {K : Type*} [Field K] {ι : Type*}
variable {s : Finset ι} {x y : ι → K} {F : K[X][Y]}

lemma swap_map (σ : K →+* K) (F : K[X][Y]) :
    swap (F.map (mapRingHom σ)) = (swap F).map (mapRingHom σ) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, hp, hq, map_add, Polynomial.map_add]
  | monomial a q =>
    induction q using Polynomial.induction_on' with
    | add u v hu hv => rw [map_add, Polynomial.map_add, map_add, hu, hv, map_add, Polynomial.map_add]
    | monomial b c => simp only [map_monomial, coe_mapRingHom, swap_monomial_monomial]

lemma transpose_eval (σ : K →+* K) (u v : K) (F : K[X][Y]) :
    (swap (F.map (mapRingHom σ))).evalEval (σ v) (σ u) = σ (F.evalEval u v) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, evalEval_add, hp, hq, evalEval_add, map_add]
  | monomial a q =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul, map_C, map_X, Polynomial.map_pow, map_mul, map_pow, swap_C,
      swap_Y, evalEval_mul, evalEval_map_C, evalEval_pow, evalEval_C, evalEval_X, eval_X,
      coe_mapRingHom, eval_map_apply]

lemma balanced (hx : Set.InjOn x ↑s) (σ : K →+* K)
    (hσ : ∀ i ∈ s, σ (x i) = y i) (hσ' : ∀ i ∈ s, σ (y i) = x i)
    (hF : Irreducible F) (hm : ∀ i ∈ s, F.evalEval (x i) (y i) = 0)
    (hsize : xdeg F ^ 2 + F.natDegree ^ 2 < s.card) :
    xdeg F = F.natDegree ∧ 0 < F.natDegree := by
  have hdx : xdeg F < s.card := by nlinarith
  have hfy : F.natDegree ≠ 0 := by
    intro hf
    have hc := eq_C_of_natDegree_eq_zero hf
    have he : F.coeff 0 = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx.injective ?_ ?_
      · intro i
        have h := hm i i.property
        rwa [hc, evalEval_C] at h
      · simpa using (coeff_bound F 0).trans_lt hdx
    exact hF.ne_zero (hc.trans (by rw [he, map_zero]))
  let G := swap (F.map (mapRingHom σ))
  have hσi : Function.Injective (mapRingHom σ) := map_injective σ σ.injective
  have hG : G ≠ 0 := by
    intro hg
    apply hF.ne_zero
    apply map_injective _ hσi
    apply swap.injective
    simpa [G] using hg
  have gx : xdeg G = F.natDegree := by
    dsimp only [G, xdeg]
    rw [swap_swap_apply, natDegree_map_eq_of_injective hσi]
  have gy : G.natDegree = xdeg F := by
    dsimp only [G, xdeg]
    rw [swap_map, natDegree_map_eq_of_injective hσi]
  have hgm (i : ι) (hi : i ∈ s) : G.evalEval (x i) (y i) = 0 := by
    simpa only [hσ' i hi, hσ i hi, hm i hi, map_zero] using
      transpose_eval σ (x i) (y i) F
  have hd : F ∣ G := divides_of_many hF hfy hx hm hgm (by
    rw [gx, gy, add_comm, ← pow_two, ← pow_two]
    exact hsize)
  refine ⟨le_antisymm ?_ ?_, Nat.pos_of_ne_zero hfy⟩
  · rw [← gx]
    have he : swap F ∣ swap G := by
      obtain ⟨P,hP⟩ := hd
      exact ⟨swap P, by rw [hP, map_mul]⟩
    exact natDegree_le_of_dvd he (by simpa using hG)
  · rw [← gy]
    exact natDegree_le_of_dvd hd hG

/-- Extract a balanced irreducible curve containing more than r times
its coordinate degree in marked pairs. -/
theorem rich (hx : Set.InjOn x ↑s) (σ : K →+* K)
    (hσ : ∀ i ∈ s, σ (x i) = y i) (hσ' : ∀ i ∈ s, σ (y i) = x i)
    {b c r : ℕ} (hcr : c ≤ r) (F : K[X][Y]) (hF : F ≠ 0)
    (hX : xdeg F ≤ b) (hY : F.natDegree ≤ c)
    (hm : ∀ i ∈ s, F.evalEval (x i) (y i) = 0)
    (hsize : b * xdeg F + r * F.natDegree < s.card) :
    ∃ (D : K[X][Y]) (t : Finset ι), t ⊆ s ∧ Irreducible D ∧
      xdeg D = D.natDegree ∧ 0 < D.natDegree ∧ D.natDegree ≤ c ∧
      r * D.natDegree < t.card ∧ ∀ i ∈ t, D.evalEval (x i) (y i) = 0 := by
  classical
  induction F using WfDvdMonoid.induction_on_irreducible generalizing s with
  | zero => exact False.elim (hF rfl)
  | unit g h =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hsize)
    exact False.elim ((h.map (evalEvalRingHom (x i) (y i))).ne_zero (hm i hi))
  | mul g D hg hD ih =>
    have he : xdeg (D * g) = xdeg D + xdeg g := by
      rw [xdeg, map_mul, natDegree_mul (by simpa using hD.ne_zero) (by simpa using hg)]
      rfl
    rw [he] at hX
    rw [natDegree_mul hD.ne_zero hg] at hY
    let t := s.filter fun i => D.evalEval (x i) (y i) = 0
    have hts : t ⊆ s := filter_subset _ _
    have ht : ∀ i ∈ t, D.evalEval (x i) (y i) = 0 := fun _ hi => (mem_filter.mp hi).2
    by_cases hn : b * xdeg D + r * D.natDegree < t.card
    · have hx' : Set.InjOn x ↑t := hx.mono (by simpa using hts)
      have hlt : xdeg D ^ 2 + D.natDegree ^ 2 < t.card := by
        refine lt_of_le_of_lt ?_ hn
        rw [pow_two, pow_two]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
          (Nat.mul_le_mul_right _ (by omega))
      obtain ⟨hbal,hpos⟩ := balanced hx' σ (fun i hi => hσ i (hts hi))
        (fun i hi => hσ' i (hts hi)) hD ht hlt
      exact ⟨D,t,hts,hD,hbal,hpos,by omega,by omega,ht⟩
    have ho : s \ t ⊆ s := sdiff_subset
    have hz (i : ι) (hi : i ∈ s \ t) : g.evalEval (x i) (y i) = 0 := by
      obtain ⟨his,hit⟩ := mem_sdiff.mp hi
      have he' := hm i his
      rw [evalEval_mul] at he'
      exact (mul_eq_zero.mp he').resolve_left fun e => hit (mem_filter.mpr ⟨his,e⟩)
    rw [he, natDegree_mul hD.ne_zero hg, Nat.mul_add, Nat.mul_add] at hsize
    obtain ⟨P,u,hu,h⟩ := ih (hx.mono (Finset.coe_subset.mpr ho))
      (fun i hi => hσ i (ho hi)) (fun i hi => hσ' i (ho hi))
      hg (by omega) (by omega) hz (by rw [card_sdiff_of_subset hts]; omega)
    exact ⟨P,u,hu.trans ho,h⟩

/-- The precise numerical comparison needed from a moving determinant. -/
def Envelope (p h : ℕ) (s : Finset ι) (x y : ι → K) : Prop :=
  ∀ {F D : K[X][Y]} {I J : Finset ι} {k j f e : ℕ},
  I ⊆ s → J ⊆ s → Irreducible F → Irreducible D →
  xdeg F = f → F.natDegree = f → xdeg D = e → D.natDegree = e →
  0 < f → 0 < e → f < p → e < p →
  (∀ i ∈ I, F.evalEval (x i) (y i) = 0) →
  (∀ i ∈ J, D.evalEval (x i) (y i) = 0) →
  j + e ≤ k → 0 < j → 2 * e * (2 * k + 1) < J.card →
  2 * f * h * (e * (2 * k + 2 - e)) <
    (I.card - 2 * f ^ 2) * (j * (e * (2 * (k - j) + 2 - e))) →
  Associated F D ∧ f = 1 ∧ e = 1

lemma dense_count {f e h p M k j l u : ℕ} (he : 0 < e) (hhalf : 2 * h + 1 = p)
    (hl : l ≤ 2 * (k-j) + 2 - e) (hu : 2*k + 2 - e ≤ u)
    (hgap : p * f * u < (M - 2 * f ^ 2) * (j * l)) :
    2 * f * h * (e * (2 * k + 2 - e)) <
    (M - 2 * f ^ 2) * (j * (e * (2 * (k-j) + 2 - e))) := by
  calc
    _ = e * (2 * h * f * (2 * k + 2 - e)) := by ring
    _ ≤ e * (p * f * u) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul_right f (by omega)) hu)
    _ < e * ((M - 2 * f ^ 2) * (j * l)) := Nat.mul_lt_mul_of_pos_left hgap he
    _ ≤ e * ((M - 2 * f ^ 2) * (j * (2 * (k-j) + 2 - e))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl))
    _ = _ := by ring

lemma first_compare {p h f e m n : ℕ} (ph : 2*h+1=p) (hp : 100000 ≤ p)
    (_hf : 0 < f) (hf' : f ≤ 24) (he : 0 < e) (he' : e ≤ 24)
    (hm : p / 70 * f < m) (hn : p / 70 * e < n) :
    2 * e * (2 * 330 + 1) < n ∧
    2 * f * h * (e * (2 * 330 + 2 - e)) <
    (m - 2 * f ^ 2) * (165 * (e * (2 * (330-165) + 2 - e))) := by
  constructor
  · apply lt_of_le_of_lt _ hn
    rw [show 2 * e * (2 * 330 + 1) = 1322 * e by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  · refine dense_count he ph (l:=308) (u:=662) (by omega) (by omega) ?_
    have h₁ := Nat.mul_le_mul_right f (show p ≤ 70 * (p/70) + 69 by omega)
    have h₂ := Nat.mul_le_mul_right f (show 100000 ≤ p from hp)
    have h₃ := Nat.mul_le_mul_right f hf'
    rw [Nat.add_mul, mul_assoc] at h₁
    rw [← pow_two] at h₃
    omega

lemma next_compare {p h e m n : ℕ} (ph : 2*h+1=p) (hp : 100000 ≤ p)
    (he : 0 < e) (he' : e ≤ 24)
    (hm : p < 18*m) (hn : 402 * e < n) :
    2 * e * (2 * 100 + 1) < n ∧
    2 * 1 * h * (e * (2 * 100 + 2 - e)) <
      (m - 2 * 1 ^ 2) * (50 * (e * (2 * (100-50) + 2 - e))) := by
  refine ⟨by omega, dense_count he ph (l:=78) (u:=202) (by omega) (by omega) ?_⟩
  omega

/-- If the comparison is valid then the presence of a small relation forces
a strict majority on a single bilinear curve, with two points to spare. -/
theorem majority_curve {p h : ℕ} (ph : 2*h+1=p) (hp : 100000 ≤ p)
    (hs : p+3 = 2 * s.card) (hx : Set.InjOn x ↑s) (σ : K →+* K)
    (hσ : ∀ i ∈ s, σ (x i) = y i) (hσ' : ∀ i ∈ s, σ (y i) = x i)
    (hcomp : Envelope p h s x y) (hF : F ≠ 0)
    (hX : xdeg F ≤ 100) (hY : F.natDegree ≤ 24)
    (hm : ∀ i ∈ s, F.evalEval (x i) (y i) = 0) :
    ∃ (D : K[X][Y]) (t : Finset ι), t ⊆ s ∧ D ≠ 0 ∧ xdeg D = 1 ∧
      D.natDegree = 1 ∧ s.card + 2 < 2 * t.card ∧
      ∀ i ∈ t, D.evalEval (x i) (y i) = 0 := by
  classical
  have first {I : Finset ι} (hi : I ⊆ s)
      (hi' : 10000 + p / 70 * 24 < I.card) :
      ∃ (D : K[X][Y]) (t : Finset ι), t ⊆ I ∧ Irreducible D ∧
        xdeg D = D.natDegree ∧ 0 < D.natDegree ∧ D.natDegree ≤ 24 ∧
        p / 70 * D.natDegree < t.card ∧ ∀ i ∈ t, D.evalEval (x i) (y i) = 0 :=
    rich (hx.mono (Finset.coe_subset.mpr hi)) σ
      (fun i h => hσ i (hi h)) (fun i h => hσ' i (hi h))
      (by omega) F hF hX hY (fun i h => hm i (hi h))
      (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ hX)
        (Nat.mul_le_mul_left _ hY)) hi')
  obtain ⟨D,t,ht,hD,hd,hd0,hd1,hd',hdm⟩ := first (Finset.Subset.refl s) (by omega)

  let u := s.filter fun i => D.evalEval (x i) (y i) = 0
  have hu : u ⊆ s := filter_subset _ _
  have hum : ∀ i ∈ u, D.evalEval (x i) (y i) = 0 := fun _ hi => (mem_filter.mp hi).2
  have heq : D.natDegree = 1 := by
    obtain ⟨hn,hden⟩ := first_compare ph hp hd0 hd1 hd0 hd1 hd' hd'
    exact (hcomp ht ht hD hD hd rfl hd rfl hd0 hd0 (by omega) (by omega)
      hdm hdm (k := 330) (j := 165) (by omega) (by decide) hn hden).2.1
  refine ⟨D,u,hu,hD.ne_zero,hd.trans heq,heq,?_,hum⟩
  let v := s \ u
  have hv : v ⊆ s := sdiff_subset
  have hsv : v.card = s.card - u.card := card_sdiff_of_subset hu
  have avoid {E : K[X][Y]} {w : Finset ι} (hw : w ⊆ v)
      (hpos : 0 < w.card) (he : ∀ i ∈ w, E.evalEval (x i) (y i) = 0)
      (hassoc : Associated D E) : False := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
    have hh : E ∣ D := hassoc.symm.dvd
    have hz := evalEval_dvd (x i) (y i) hh
    rw [he i hi, zero_dvd_iff] at hz
    exact (mem_sdiff.mp (hw hi)).2 (mem_filter.mpr ⟨hv (hw hi),hz⟩)
  have hu' : p < 18*u.card := by
    by_contra! hlo
    obtain ⟨E,w,hw,hE,Ee,E₀,E₁,E',Em⟩ := first hv (by omega)
    obtain ⟨hn,hden⟩ := first_compare ph hp hd0 hd1 E₀ E₁ hd' E'
    exact avoid hw (by omega) Em
      (hcomp ht (hw.trans hv) hD hE hd rfl Ee rfl hd0 E₀ (by omega) (by omega)
        hdm Em (k:=330) (j:=165) (by omega) (by decide) hn hden).1

  by_contra! hsmall
  obtain ⟨E,w,hw,hE,Ee,E₀,E₁,E',Em⟩ :=
    rich (hx.mono (Finset.coe_subset.mpr hv)) σ (fun i h => hσ i (hv h))
      (fun i h => hσ' i (hv h)) (r:=402) (by decide) F hF hX hY
      (fun i h => hm i (hv h)) (by omega)
  obtain ⟨hn,hden⟩ := next_compare ph hp E₀ E₁ hu' E'
  exact avoid hw (by omega) Em
    (hcomp hu (hw.trans hv) hD hE (hd.trans heq) heq Ee rfl (by decide) E₀
      (by omega) (by omega) hum Em (k:=100) (j:=50) (by omega) (by decide) hn hden).1

end PaleyDense
end
