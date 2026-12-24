import Mathlib
import Conjectures.CenterManuscripts.ModelProjectionEquation.LinearDisjoint

/- SPDX-License-Identifier: Apache-2.0 -/

noncomputable section

namespace Conjectures.CenterManuscripts.ModelProjectionEquation

open MvPolynomial

lemma totalDegree_map {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (p : MvPolynomial σ A) : (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  rw [totalDegree, totalDegree]
  exact Finset.sup_mono (MvPolynomial.support_map_subset φ p)

lemma coeff_zero {σ A : Type*} [CommSemiring A] (d : σ →₀ ℕ) :
    (0 : MvPolynomial σ A).coeff d = 0 := by
  simp

def degBox (d : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  ((Finset.range (d + 1)) ×ˢ (Finset.range (d + 1))).filter (fun p => p.1 + p.2 ≤ d)
    |>.image (fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2)

lemma mem_degBox {d : ℕ} {α : Fin 2 →₀ ℕ} : α ∈ degBox d ↔ α 0 + α 1 ≤ d := by
  simp only [degBox, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨_, _⟩, hab⟩, rfl⟩
    simpa using hab
  · intro h
    refine ⟨(α 0, α 1), ⟨⟨by omega, by omega⟩, h⟩, ?_⟩
    ext i
    fin_cases i <;> simp

lemma support_subset_degBox {A : Type*} [CommRing A] {p : MvPolynomial (Fin 2) A}
    {d : ℕ} (hd : p.totalDegree ≤ d) : p.support ⊆ degBox d := by
  intro α hα
  rw [mem_degBox]
  have h1 : α.sum (fun _ e => e) ≤ p.totalDegree := le_totalDegree hα
  have h2 : α.sum (fun _ e => e) = α 0 + α 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega

lemma totalDegree_le_of_support_subset_degBox {A : Type*} [CommRing A]
    {p : MvPolynomial (Fin 2) A} {d : ℕ} (hs : p.support ⊆ degBox d) :
    p.totalDegree ≤ d := by
  rw [totalDegree]
  apply Finset.sup_le
  intro α hα
  have h1 : α 0 + α 1 ≤ d := mem_degBox.mp (hs hα)
  have h2 : α.sum (fun _ e => e) = α 0 + α 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega

lemma coeff_mul_degBox {A : Type*} [CommRing A] {d₁ d₂ : ℕ}
    {u v : MvPolynomial (Fin 2) A} (hu : u.totalDegree ≤ d₁) (hv : v.totalDegree ≤ d₂)
    (γ : Fin 2 →₀ ℕ) :
    (u * v).coeff γ =
      ∑ p ∈ ((degBox d₁).attach ×ˢ (degBox d₂).attach).filter (fun p => p.1.1 + p.2.1 = γ),
        u.coeff p.1.1 * v.coeff p.2.1 := by
  classical
  have hu_sum : u = ∑ α ∈ (degBox d₁).attach, monomial α.1 (u.coeff α.1) := by
    rw [Finset.sum_attach (degBox d₁) (fun α => monomial α (u.coeff α))]
    conv_lhs => rw [u.as_sum]
    refine Finset.sum_subset (support_subset_degBox hu) ?_
    intro α _ hna
    rw [MvPolynomial.notMem_support_iff.mp hna, map_zero]
  have hv_sum : v = ∑ β ∈ (degBox d₂).attach, monomial β.1 (v.coeff β.1) := by
    rw [Finset.sum_attach (degBox d₂) (fun β => monomial β (v.coeff β))]
    conv_lhs => rw [v.as_sum]
    refine Finset.sum_subset (support_subset_degBox hv) ?_
    intro β _ hnb
    rw [MvPolynomial.notMem_support_iff.mp hnb, map_zero]
  conv_lhs => rw [hu_sum, hv_sum, Finset.sum_mul_sum]
  rw [← Finset.sum_product', MvPolynomial.coeff_sum]
  simp only [monomial_mul, MvPolynomial.coeff_monomial, Finset.sum_filter]

lemma clear_denom_mvPoly_frac {σ R : Type*} [CommRing R] [IsDomain R]
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (p : MvPolynomial σ F) :
    ∃ (c : R) (q : MvPolynomial σ R), c ≠ 0 ∧
      MvPolynomial.map (algebraMap R F) q = C (algebraMap R F c) * p := by
  classical
  have h1 (d : σ →₀ ℕ) : ∃ (a b : R), b ≠ 0 ∧ algebraMap R F b * p.coeff d = algebraMap R F a := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (p.coeff d)
    exact ⟨a, b.1, mem_nonZeroDivisors_iff_ne_zero.mp b.2, by simpa [mul_comm] using hab⟩
  choose a b hb hab using h1
  let c : R := ∏ d ∈ p.support, b d
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d _ => hb d
  let q : MvPolynomial σ R := ∑ d ∈ p.support, monomial d ((∏ e ∈ p.support.erase d, b e) * a d)
  refine ⟨c, q, hc, ?_⟩
  ext d
  simp only [q, map_sum, map_monomial, coeff_sum, coeff_monomial, coeff_C_mul]
  rw [Finset.sum_ite_eq']
  split_ifs with hd
  · rw [map_mul, ← hab d, ← mul_assoc, ← map_mul, Finset.prod_erase_mul p.support b hd]
  · rw [MvPolynomial.notMem_support_iff.mp hd, mul_zero]

lemma clear_denom_mvPoly_finset {ι σ R : Type*} [CommRing R] [IsDomain R]
    {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (s : Finset ι) (f : ι → MvPolynomial σ F) :
    ∃ (c : R) (g : ι → MvPolynomial σ R), c ≠ 0 ∧
      ∀ i ∈ s, MvPolynomial.map (algebraMap R F) (g i) = C (algebraMap R F c) * f i := by
  classical
  choose c q hc hq using fun i => clear_denom_mvPoly_frac (R := R) (F := F) (f i)
  let Ctot : R := ∏ i ∈ s, c i
  have hCtot : Ctot ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc i
  refine ⟨Ctot, fun i => C (∏ j ∈ s.erase i, c j) * q i, hCtot, fun i hi => ?_⟩
  rw [map_mul, map_C, hq i, ← mul_assoc, ← map_mul, ← map_mul, Finset.prod_erase_mul s c hi]

lemma factor_obstruction_single {m n d₁ d₂ : ℕ}
    (h1 : 1 ≤ d₁) (h2 : 1 ≤ d₂) (hsum : d₁ + d₂ = n)
    (g : MvPolynomial (Fin 2) (MvPolynomial (Fin m) ℚ))
    (hg_deg : (MvPolynomial.map (algebraMap (MvPolynomial (Fin m) ℚ)
      (FractionRing (MvPolynomial (Fin m) ℚ))) g).totalDegree = n)
    (hg_irr : Irreducible (MvPolynomial.map (algebraMap (MvPolynomial (Fin m) ℚ)
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin m) ℚ)))) g)) :
    let R := MvPolynomial (Fin m) ℚ
    let K := AlgebraicClosure ℚ
    ∃ b : R, b ≠ 0 ∧ ∀ x : Fin m → ℚ, MvPolynomial.eval x b ≠ 0 →
      let gx : MvPolynomial (Fin 2) K :=
        MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.map (MvPolynomial.eval x) g)
      ∀ u v : MvPolynomial (Fin 2) K, u.totalDegree ≤ d₁ → v.totalDegree ≤ d₂ → gx ≠ u * v := by
  classical
  let R := MvPolynomial (Fin m) ℚ
  let F := FractionRing R
  let L := AlgebraicClosure F
  let K := AlgebraicClosure ℚ
  let σ := (degBox d₁) ⊕ (degBox d₂)
  haveI : Fintype σ := inferInstance
  let E : (Fin 2 →₀ ℕ) → MvPolynomial σ R := fun γ =>
    (∑ p ∈ ((degBox d₁).attach ×ˢ (degBox d₂).attach).filter (fun p => p.1.1 + p.2.1 = γ),
      (X (Sum.inl p.1) : MvPolynomial σ R) * X (Sum.inr p.2)) - C (g.coeff γ)
  let EL : degBox n → MvPolynomial σ L := fun γ => MvPolynomial.map (algebraMap R L) (E γ.1)
  let gF : MvPolynomial (Fin 2) F := MvPolynomial.map (algebraMap R F) g
  let gL : MvPolynomial (Fin 2) L := MvPolynomial.map (algebraMap R L) g
  have hgL_deg : gL.totalDegree = n := by
    have hcomp : algebraMap R L = (algebraMap F L).comp (algebraMap R F) :=
      IsScalarTower.algebraMap_eq R F L
    have h1' : gL = MvPolynomial.map (algebraMap F L) gF := by
      simp only [gL, gF, hcomp, MvPolynomial.map_map]
    rw [h1', totalDegree, support_map_of_injective gF (algebraMap F L).injective]
    exact hg_deg
  have hzero_empty : zeroLocus L (Ideal.span (Set.range EL)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro w hw
    rw [zeroLocus_span] at hw
    let u : MvPolynomial (Fin 2) L := ∑ α ∈ (degBox d₁).attach, monomial α.1 (w (Sum.inl α))
    let v : MvPolynomial (Fin 2) L := ∑ β ∈ (degBox d₂).attach, monomial β.1 (w (Sum.inr β))
    have hu_coeff (α : Fin 2 →₀ ℕ) :
        u.coeff α = if h : α ∈ degBox d₁ then w (Sum.inl ⟨α, h⟩) else 0 := by
      simp only [u, coeff_sum, coeff_monomial]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨α, h⟩]
        · simp
        · intro x _ hne
          have : x.1 ≠ α := fun heq => hne (Subtype.ext heq)
          simp [this]
        · intro hna
          exact (hna (Finset.mem_attach _ _)).elim
      · apply Finset.sum_eq_zero
        intro x _
        have : x.1 ≠ α := fun heq => h (heq ▸ x.2)
        simp [this]
    have hv_coeff (β : Fin 2 →₀ ℕ) :
        v.coeff β = if h : β ∈ degBox d₂ then w (Sum.inr ⟨β, h⟩) else 0 := by
      simp only [v, coeff_sum, coeff_monomial]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨β, h⟩]
        · simp
        · intro x _ hne
          have : x.1 ≠ β := fun heq => hne (Subtype.ext heq)
          simp [this]
        · intro hna
          exact (hna (Finset.mem_attach _ _)).elim
      · apply Finset.sum_eq_zero
        intro x _
        have : x.1 ≠ β := fun heq => h (heq ▸ x.2)
        simp [this]
    have hu_deg : u.totalDegree ≤ d₁ := by
      apply totalDegree_le_of_support_subset_degBox
      intro α hα
      by_contra hna
      have h0 : u.coeff α = 0 := by rw [hu_coeff, dite_eq_right (fun h => (hna h).elim)]
      exact (mem_support_iff.mp hα) h0
    have hv_deg : v.totalDegree ≤ d₂ := by
      apply totalDegree_le_of_support_subset_degBox
      intro β hβ
      by_contra hnb
      have h0 : v.coeff β = 0 := by rw [hv_coeff, dite_eq_right (fun h => (hnb h).elim)]
      exact (mem_support_iff.mp hβ) h0
    have huv_eq : u * v = gL := by
      ext γ
      by_cases hγ : γ ∈ degBox n
      · have hE0 := hw (EL ⟨γ, hγ⟩) ⟨⟨γ, hγ⟩, rfl⟩
        change aeval w (MvPolynomial.map (algebraMap R L) (E γ)) = 0 at hE0
        simp only [E, map_sub, map_sum, map_mul, map_X, map_C, aeval_X, aeval_C,
          Algebra.algebraMap_self_apply] at hE0
        have hsum_eq : (u * v).coeff γ =
            ∑ p ∈ ((degBox d₁).attach ×ˢ (degBox d₂).attach).filter (fun p => p.1.1 + p.2.1 = γ),
              w (Sum.inl p.1) * w (Sum.inr p.2) := by
          rw [coeff_mul_degBox hu_deg hv_deg]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hu_coeff, dite_eq_left p.1.2, hv_coeff, dite_eq_left p.2.2]
        have hcoeff_gL : gL.coeff γ = algebraMap R L (g.coeff γ) := coeff_map _ _ _
        rw [hsum_eq, hcoeff_gL]
        exact sub_eq_zero.mp hE0
      · have h1' : (u * v).coeff γ = 0 := by
          by_contra hne
          have hmem : γ ∈ (u * v).support := mem_support_iff.mpr hne
          have hle : (u * v).totalDegree ≤ n := (totalDegree_mul u v).trans (by omega)
          exact hγ (support_subset_degBox hle hmem)
        have h2' : gL.coeff γ = 0 := by
          by_contra hne
          exact hγ (support_subset_degBox hgL_deg.le (mem_support_iff.mpr hne))
        rw [h1', h2']
    have hnu : ¬ IsUnit u := by
      intro hu
      obtain ⟨_, hu0⟩ := isUnit_mvPoly_iff_totalDegree_zero.mp hu
      have hd : gL.totalDegree ≤ d₂ := by
        rw [← huv_eq]
        exact (totalDegree_mul u v).trans (by omega)
      omega
    have hnv : ¬ IsUnit v := by
      intro hv
      obtain ⟨_, hv0⟩ := isUnit_mvPoly_iff_totalDegree_zero.mp hv
      have hd : gL.totalDegree ≤ d₁ := by
        rw [← huv_eq]
        exact (totalDegree_mul u v).trans (by omega)
      omega
    exact (hg_irr.isUnit_or_isUnit huv_eq.symm).elim hnu hnv
  have h1_mem_L : (1 : MvPolynomial σ L) ∈ Ideal.span (Set.range EL) := by
    have hrad : (1 : MvPolynomial σ L) ∈ (Ideal.span (Set.range EL)).radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := L), hzero_empty]
      rw [mem_vanishingIdeal_iff]
      intro x hx
      exact hx.elim
    obtain ⟨k, hk⟩ := hrad
    simpa using hk
  rw [Submodule.mem_span_range_iff_exists_fun] at h1_mem_L
  obtain ⟨hL, hhL⟩ := h1_mem_L
  have hsumL : ∑ γ : degBox n, hL γ * MvPolynomial.map (algebraMap R L) (E γ.1) = 1 := by
    simpa only [smul_eq_mul, EL] using hhL
  obtain ⟨π, hπ⟩ := exists_linearMap_apply_eq_one (E₁ := F) (E₂ := L) (one_ne_zero)
  have hsumF : ∑ γ : degBox n, mapLin π (hL γ) * MvPolynomial.map (algebraMap R F) (E γ.1) = 1 := by
    have h1' := congrArg (mapLin π) hsumL
    rw [map_sum, mapLin_one π hπ] at h1'
    rw [← h1']
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hcomp : algebraMap R L = (algebraMap F L).comp (algebraMap R F) :=
      IsScalarTower.algebraMap_eq R F L
    rw [hcomp, ← MvPolynomial.map_map, mapLin_mul_map]
  obtain ⟨b, H, hb_ne, hH⟩ :=
    clear_denom_mvPoly_finset (R := R) (F := F) (Finset.univ : Finset (degBox n))
      (fun γ => mapLin π (hL γ))
  have hsumR : ∑ γ : degBox n, H γ * E γ.1 = C b := by
    apply MvPolynomial.map_injective (algebraMap R F) (IsFractionRing.injective R F)
    rw [map_sum, map_C]
    calc
      ∑ γ : degBox n, MvPolynomial.map (algebraMap R F) (H γ * E γ.1)
          = ∑ γ : degBox n, C (algebraMap R F b) * (mapLin π (hL γ) * MvPolynomial.map (algebraMap R F) (E γ.1)) := by
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [map_mul, hH γ (Finset.mem_univ γ), mul_assoc]
      _ = C (algebraMap R F b) * ∑ γ : degBox n, mapLin π (hL γ) * MvPolynomial.map (algebraMap R F) (E γ.1) := by
            rw [Finset.mul_sum]
      _ = C (algebraMap R F b) := by rw [hsumF, mul_one]
  refine ⟨b, hb_ne, ?_⟩
  intro x hbx gx u v hu_deg hv_deg heq
  let w : σ → K := fun s =>
    match s with
    | Sum.inl α => u.coeff α.1
    | Sum.inr β => v.coeff β.1
  let φ : R →+* K := (algebraMap ℚ K).comp (MvPolynomial.eval x)
  let ev : MvPolynomial σ R →+* K := MvPolynomial.eval₂Hom φ w
  have hevE (γ : degBox n) : ev (E γ.1) = 0 := by
    simp only [ev, E, map_sub, map_sum, map_mul, eval₂Hom_X', eval₂Hom_C]
    have hprod_sum :
        (∑ p ∈ ((degBox d₁).attach ×ˢ (degBox d₂).attach).filter (fun p => p.1.1 + p.2.1 = γ.1),
          w (Sum.inl p.1) * w (Sum.inr p.2)) = (u * v).coeff γ.1 :=
      (coeff_mul_degBox hu_deg hv_deg γ.1).symm
    have hgcoeff : φ (g.coeff γ.1) = gx.coeff γ.1 := by
      simp only [φ, gx, RingHom.comp_apply, coeff_map]
      rfl
    rw [hprod_sum, hgcoeff, ← heq, sub_self]
  have hev_sum := congrArg ev hsumR
  rw [map_sum] at hev_sum
  have hlhs : ∑ γ : degBox n, ev (H γ * E γ.1) = 0 := by
    apply Finset.sum_eq_zero
    intro γ _
    rw [map_mul, hevE γ, mul_zero]
  rw [hlhs] at hev_sum
  have hrhs : ev (C b) = algebraMap ℚ K (MvPolynomial.eval x b) := by
    simp [ev, φ]
  rw [hrhs] at hev_sum
  exact hbx ((algebraMap ℚ K).injective (hev_sum.symm.trans (map_zero _).symm))

theorem open_abs_irred {m n : ℕ} (hn : 1 ≤ n)
    (g : MvPolynomial (Fin 2) (MvPolynomial (Fin m) ℚ))
    (hg_deg : (MvPolynomial.map (algebraMap (MvPolynomial (Fin m) ℚ)
      (FractionRing (MvPolynomial (Fin m) ℚ))) g).totalDegree = n)
    (hg_irr : Irreducible (MvPolynomial.map (algebraMap (MvPolynomial (Fin m) ℚ)
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin m) ℚ)))) g)) :
    let R := MvPolynomial (Fin m) ℚ
    let K := AlgebraicClosure ℚ
    ∃ b : R, b ≠ 0 ∧ ∀ x : Fin m → ℚ, MvPolynomial.eval x b ≠ 0 →
      (MvPolynomial.map (MvPolynomial.eval x) g).totalDegree = n ∧
      Irreducible (MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.map (MvPolynomial.eval x) g)) := by
  classical
  let R := MvPolynomial (Fin m) ℚ
  let F := FractionRing R
  let K := AlgebraicClosure ℚ
  have hgR_deg : g.totalDegree = n := by
    have h1 : (MvPolynomial.map (algebraMap R F) g).totalDegree = g.totalDegree := by
      simp only [totalDegree, support_map_of_injective g (IsFractionRing.injective R F)]
    exact h1.symm.trans hg_deg
  have hgR_ne : g ≠ 0 := by
    intro h0
    rw [h0, totalDegree_zero] at hgR_deg
    omega
  obtain ⟨α₀, hα₀_mem, hα₀_eq⟩ :=
    Finset.exists_mem_eq_sup g.support (MvPolynomial.support_nonempty.mpr hgR_ne) (fun s => s.sum fun _ e => e)
  have hα₀_sum : α₀.sum (fun _ e => e) = n := hα₀_eq.symm.trans hgR_deg
  let bDeg : R := g.coeff α₀
  have hbDeg_ne : bDeg ≠ 0 := mem_support_iff.mp hα₀_mem
  have hobs (d₁ : ℕ) (hd₁ : d₁ ∈ Finset.Ico 1 n) :
      ∃ b : R, b ≠ 0 ∧ ∀ x : Fin m → ℚ, MvPolynomial.eval x b ≠ 0 →
        let gx : MvPolynomial (Fin 2) K :=
          MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.map (MvPolynomial.eval x) g)
        ∀ u v : MvPolynomial (Fin 2) K, u.totalDegree ≤ d₁ → v.totalDegree ≤ n - d₁ → gx ≠ u * v := by
    have hmem := Finset.mem_Ico.mp hd₁
    exact factor_obstruction_single hmem.1 (by omega) (by omega) g hg_deg hg_irr
  choose bObs hbObs_ne hbObs using fun d₁ : Finset.Ico 1 n => hobs d₁.1 d₁.2
  let b : R := bDeg * ∏ d₁ ∈ (Finset.Ico 1 n).attach, bObs d₁
  have hb_ne : b ≠ 0 :=
    mul_ne_zero hbDeg_ne (Finset.prod_ne_zero_iff.mpr fun d₁ _ => hbObs_ne d₁)
  refine ⟨b, hb_ne, fun x hbx => ?_⟩
  have hbx_deg : MvPolynomial.eval x bDeg ≠ 0 := by
    intro h0
    apply hbx
    simp [b, map_mul, h0]
  have hbx_obs (d₁ : Finset.Ico 1 n) : MvPolynomial.eval x (bObs d₁) ≠ 0 := by
    intro h0
    apply hbx
    simp only [b, map_mul, map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_attach _ d₁) h0, mul_zero]
  let gxQ : MvPolynomial (Fin 2) ℚ := MvPolynomial.map (MvPolynomial.eval x) g
  have hgxQ_deg : gxQ.totalDegree = n := by
    apply le_antisymm
    · rw [← hgR_deg]
      exact totalDegree_map _ g
    · have hcoeff : gxQ.coeff α₀ ≠ 0 := by
        rw [coeff_map]
        exact hbx_deg
      rw [← hα₀_sum]
      exact le_totalDegree (mem_support_iff.mpr hcoeff)
  refine ⟨hgxQ_deg, ?_⟩
  let gxK : MvPolynomial (Fin 2) K := MvPolynomial.map (algebraMap ℚ K) gxQ
  have hgxK_deg : gxK.totalDegree = n := by
    simp only [gxK, totalDegree, support_map_of_injective gxQ (algebraMap ℚ K).injective]
    exact hgxQ_deg
  have hgxK_ne : gxK ≠ 0 := by
    intro h0
    rw [h0, totalDegree_zero] at hgxK_deg
    omega
  have hnotu : ¬ IsUnit gxK := by
    intro hu
    obtain ⟨_, h0⟩ := isUnit_mvPoly_iff_totalDegree_zero.mp hu
    omega
  refine ⟨hnotu, ?_⟩
  intro u v huv
  change gxK = u * v at huv
  by_contra hboth
  push Not at hboth
  obtain ⟨hnu, hnv⟩ := hboth
  have hu_ne : u ≠ 0 := left_ne_zero_of_mul (huv ▸ hgxK_ne)
  have hv_ne : v ≠ 0 := right_ne_zero_of_mul (huv ▸ hgxK_ne)
  have hu_pos : 1 ≤ u.totalDegree := by
    by_contra h0
    have h0' : u.totalDegree = 0 := by omega
    exact hnu (isUnit_mvPoly_iff_totalDegree_zero.mpr ⟨hu_ne, h0'⟩)
  have hv_pos : 1 ≤ v.totalDegree := by
    by_contra h0
    have h0' : v.totalDegree = 0 := by omega
    exact hnv (isUnit_mvPoly_iff_totalDegree_zero.mpr ⟨hv_ne, h0'⟩)
  have hsum_deg : u.totalDegree + v.totalDegree = n := by
    rw [← totalDegree_mul_of_isDomain hu_ne hv_ne, ← huv, hgxK_deg]
  have hmem_ico : u.totalDegree ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hu_pos, by omega⟩
  exact hbObs ⟨u.totalDegree, hmem_ico⟩ x (hbx_obs ⟨u.totalDegree, hmem_ico⟩) u v le_rfl
    (show v.totalDegree ≤ n - u.totalDegree by omega) huv

theorem exists_nonzero_rat_of_mvPoly_K {m : ℕ}
    (P : MvPolynomial (Fin m) (AlgebraicClosure ℚ)) (hP : P ≠ 0) :
    ∃ b : MvPolynomial (Fin m) ℚ, b ≠ 0 ∧
      ∀ x : Fin m → ℚ, MvPolynomial.eval x b ≠ 0 →
        MvPolynomial.eval (fun i => algebraMap ℚ (AlgebraicClosure ℚ) (x i)) P ≠ 0 := by
  classical
  let K := AlgebraicClosure ℚ
  obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hP
  have hc0 : P.coeff α₀ ≠ 0 := mem_support_iff.mp hα₀
  obtain ⟨π, hπ⟩ := exists_linearMap_apply_eq_one (E₁ := ℚ) (E₂ := K) hc0
  let b : MvPolynomial (Fin m) ℚ := mapLin π P
  have hb_ne : b ≠ 0 := by
    intro h0
    have hc : b.coeff α₀ = 0 := by rw [h0, coeff_zero]
    rw [coeff_mapLin, hπ] at hc
    exact one_ne_zero hc
  refine ⟨b, hb_ne, fun x hbx hPx => hbx ?_⟩
  have heval : MvPolynomial.eval x b = π (MvPolynomial.eval (fun i => algebraMap ℚ K (x i)) P) := by
    conv_rhs => rw [P.as_sum, map_sum, map_sum]
    conv_lhs => rw [b.as_sum, map_sum]
    have hlhs : ∑ d ∈ b.support, MvPolynomial.eval x (monomial d (b.coeff d)) =
        ∑ d ∈ P.support, MvPolynomial.eval x (monomial d (b.coeff d)) := by
      apply Finset.sum_subset
      · intro d hd
        by_contra hna
        have h0 : b.coeff d = 0 := by
          rw [coeff_mapLin, MvPolynomial.notMem_support_iff.mp hna, map_zero]
        exact (mem_support_iff.mp hd) h0
      · intro d _ hna
        rw [MvPolynomial.notMem_support_iff.mp hna, map_zero, map_zero]
    rw [hlhs]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [eval_monomial, eval_monomial, coeff_mapLin]
    have hprod : (d.prod fun i e => algebraMap ℚ K (x i) ^ e) =
        algebraMap ℚ K (d.prod fun i e => x i ^ e) := by
      rw [Finsupp.prod, Finsupp.prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => (map_pow _ _ _).symm
    rw [hprod, mul_comm (P.coeff d), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rw [heval, hPx, map_zero]

end Conjectures.CenterManuscripts.ModelProjectionEquation
