import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.ZeroCycle
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Interpolation

noncomputable section
open Polynomial Finset GoldbachDesk.Hayes Function Module
open scoped Classical
namespace SunLow

section PowerSeriesTrunc

variable {k : Type} [Field k]

lemma order_ge_iff_coeff_zero {s : PowerSeries k} {m : ℕ} :
    (m : ℕ∞) ≤ s.order ↔ ∀ j < m, PowerSeries.coeff j s = 0 :=
  PowerSeries.nat_le_order_iff

lemma coeff_lt_eq_zero_iff_X_pow_dvd {s : PowerSeries k} {m : ℕ} :
    (∀ j < m, PowerSeries.coeff j s = 0) ↔ PowerSeries.X ^ m ∣ s :=
  PowerSeries.X_pow_dvd_iff.symm

lemma coeff_lt_mul_unit_iff {u s : PowerSeries k} {m : ℕ} (hu : IsUnit u) :
    (∀ j < m, PowerSeries.coeff j (u * s) = 0) ↔ (∀ j < m, PowerSeries.coeff j s = 0) := by
  rw [coeff_lt_eq_zero_iff_X_pow_dvd, coeff_lt_eq_zero_iff_X_pow_dvd]
  exact hu.dvd_mul_left

end PowerSeriesTrunc

section CloInterpolation

variable {q : ℕ} [Fact q.Prime]

abbrev Slot {G : (ZMod q)[X]} {b : ZMod q} (D : Multiset (Point G b)) :=
  Σ P : {P : Point G b // P ∈ D.toFinset}, Fin (D.count P.val)

lemma card_slot {G : (ZMod q)[X]} {b : ZMod q} (D : Multiset (Point G b)) :
    Fintype.card (Slot D) = D.card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Finset.sum_coe_sort D.toFinset (fun P => D.count P)]
  exact Multiset.toFinset_sum_count_eq D

lemma finrank_slot {G : (ZMod q)[X]} {b : ZMod q} (D : Multiset (Point G b)) :
    Module.finrank (Clo q) (Slot D → Clo q) = D.card := by
  rw [Module.finrank_pi, card_slot]

def evalSlot (G : (ZMod q)[X]) (b : ZMod q) (D : Multiset (Point G b)) :
    (Fin 4 → (Clo q)[X]) →ₗ[Clo q] (Slot D → Clo q) where
  toFun u s :=
    PowerSeries.coeff s.2.val
      (∑ m : Fin 4, branchTranslate s.1.val.val.1 (u m) *
        (qBranch (curveF G b) s.1.val.val.1 s.1.val.val.2) ^ m.val)
  map_add' u₁ u₂ := by
    ext s
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Polynomial.smul_eq_C_mul,
      map_mul, branchTranslate_C, mul_assoc, ← Finset.mul_sum, PowerSeries.coeff_C_mul]

def mulXOp {G : (ZMod q)[X]} {b : ZMod q} (D : Multiset (Point G b)) :
    (Slot D → Clo q) →ₗ[Clo q] (Slot D → Clo q) where
  toFun w s :=
    s.1.val.val.1 * w s +
      if h : 0 < s.2.val then
        w ⟨s.1, ⟨s.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.2.isLt⟩⟩
      else 0
  map_add' w₁ w₂ := by
    ext s
    dsimp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c w := by
    ext s
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

lemma coeff_X_mul_eq {k : Type} [Field k] (n : ℕ) (s : PowerSeries k) :
    PowerSeries.coeff n (PowerSeries.X * s) =
      if 0 < n then PowerSeries.coeff (n - 1) s else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    simp [PowerSeries.coeff_succ_X_mul]

lemma evalSlot_mul_X (G : (ZMod q)[X]) (b : ZMod q) (D : Multiset (Point G b))
    (u : Fin 4 → (Clo q)[X]) :
    evalSlot G b D (fun m => X * u m) = mulXOp D (evalSlot G b D u) := by
  ext s
  simp only [evalSlot, mulXOp, LinearMap.coe_mk, AddHom.coe_mk]
  have hsum : (∑ m : Fin 4, branchTranslate s.1.val.val.1 (X * u m) *
      (qBranch (curveF G b) s.1.val.val.1 s.1.val.val.2) ^ m.val) =
      (PowerSeries.C s.1.val.val.1 + PowerSeries.X) *
        (∑ m : Fin 4, branchTranslate s.1.val.val.1 (u m) *
          (qBranch (curveF G b) s.1.val.val.1 s.1.val.val.2) ^ m.val) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [map_mul, branchTranslate_X, mul_assoc]
  rw [hsum, add_mul, map_add, PowerSeries.coeff_C_mul, coeff_X_mul_eq]
  split_ifs with h <;> rfl

def boxMap (k : ℕ) : (Fin 4 → Fin k → Clo q) →ₗ[Clo q] (Fin 4 → (Clo q)[X]) where
  toFun w m := ∑ i : Fin k, C (w m i) * X ^ i.val
  map_add' w₁ w₂ := by
    ext m n
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c w := by
    ext m n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Polynomial.smul_eq_C_mul,
      map_mul, mul_assoc, ← Finset.mul_sum]

lemma boxMap_coeff (k : ℕ) (w : Fin 4 → Fin k → Clo q) (m : Fin 4) (i : ℕ) :
    (boxMap k w m).coeff i = if h : i < k then w m ⟨i, h⟩ else 0 := by
  have hsum_coeff : ∀ (s : Finset (Fin k)) (g : Fin k → (Clo q)[X]),
      (∑ j ∈ s, g j).coeff i = ∑ j ∈ s, (g j).coeff i := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [sum_insert ha, coeff_add, ih, sum_insert ha]
  simp only [boxMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hsum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro j _ hne
      have hne' : i ≠ j.val := fun heq => hne (Fin.ext heq.symm)
      simp [hne']
    · intro hnot; exact absurd (mem_univ _) hnot
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hne : i ≠ j.val := fun heq => h (heq ▸ j.isLt)
    simp [hne]

lemma boxMap_injective (k : ℕ) : Function.Injective (boxMap (q := q) k) := by
  intro w₁ w₂ heq
  ext m i
  have hc := congrArg (fun u : Fin 4 → (Clo q)[X] => (u m).coeff i.val) heq
  rw [boxMap_coeff, boxMap_coeff, dite_eq_left i.isLt, dite_eq_left i.isLt] at hc
  exact hc

lemma boxMap_natDegree_le (k : ℕ) (w : Fin 4 → Fin k → Clo q) (m : Fin 4) :
    (boxMap k w m).natDegree ≤ k := by
  simp only [boxMap, LinearMap.coe_mk, AddHom.coe_mk]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (by omega))

lemma boxMap_rowPoly {d : ℕ} (w : BoxCoeffs (Clo q) d) :
    boxMap (d + 59) w = rowPoly w := by
  ext m n
  rfl

def uSub (G : (ZMod q)[X]) (b : ZMod q) (D : Multiset (Point G b)) :
    Submodule (Clo q) (Slot D → Clo q) :=
  LinearMap.range ((evalSlot G b D).comp (boxMap 1))

lemma levels_eq_range_boxMap (G : (ZMod q)[X]) (b : ZMod q) (D : Multiset (Point G b)) (k : ℕ) :
    levels (uSub G b D) (mulXOp D) k = LinearMap.range ((evalSlot G b D).comp (boxMap k)) := by
  induction k with
  | zero =>
    rw [levels]
    symm
    rw [Submodule.eq_bot_iff]
    rintro y ⟨w, rfl⟩
    have hw : w = 0 := by ext m i; exact Fin.elim0 i
    simp [hw]
  | succ k ih =>
    rw [levels, ih]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rintro y ⟨w, rfl⟩
        let w' : Fin 4 → Fin (k + 1) → Clo q :=
          fun m i => if i.val = 0 then w m ⟨0, by decide⟩ else 0
        refine ⟨w', ?_⟩
        change evalSlot G b D (boxMap (k + 1) w') = evalSlot G b D (boxMap 1 w)
        congr 1
        ext m n
        rw [boxMap_coeff, boxMap_coeff]
        by_cases hn0 : n = 0
        · subst hn0; simp [w']
        · by_cases hnk : n < k + 1
          · rw [dite_eq_left hnk, dite_eq_right (by omega)]; simp [w', hn0]
          · rw [dite_eq_right hnk, dite_eq_right (by omega)]
      · rintro y ⟨z, ⟨w, rfl⟩, rfl⟩
        let w' : Fin 4 → Fin (k + 1) → Clo q :=
          fun m i => if h : 0 < i.val then w m ⟨i.val - 1, by omega⟩ else 0
        refine ⟨w', ?_⟩
        change evalSlot G b D (boxMap (k + 1) w') = mulXOp D (evalSlot G b D (boxMap k w))
        rw [← evalSlot_mul_X]
        congr 1
        ext m n
        rw [boxMap_coeff]
        cases n with
        | zero => simp [w']
        | succ n =>
          rw [coeff_X_mul, boxMap_coeff]
          by_cases hnk : n < k
          · rw [dite_eq_left (by omega), dite_eq_left hnk]
            dsimp only [w']
            rw [dite_eq_left (Nat.succ_pos n)]
            simp
          · rw [dite_eq_right (by omega), dite_eq_right hnk]
    · rintro y ⟨w, rfl⟩
      let w0 : Fin 4 → Fin 1 → Clo q := fun m _ => w m ⟨0, by omega⟩
      let w1 : Fin 4 → Fin k → Clo q := fun m i => w m ⟨i.val + 1, by omega⟩
      have hdecomp : boxMap (k + 1) w = boxMap 1 w0 + fun m => X * boxMap k w1 m := by
        ext m n
        rw [Pi.add_apply, coeff_add, boxMap_coeff, boxMap_coeff]
        cases n with
        | zero =>
          simp [w0]
        | succ n =>
          rw [dite_eq_right (show ¬ n + 1 < 1 by omega), zero_add, coeff_X_mul, boxMap_coeff]
          by_cases hnk : n < k
          · rw [dite_eq_left (by omega), dite_eq_left hnk]
          · rw [dite_eq_right (by omega), dite_eq_right hnk]
      change evalSlot G b D (boxMap (k + 1) w) ∈ _
      rw [hdecomp, map_add, evalSlot_mul_X]
      exact Submodule.add_mem_sup ⟨w0, rfl⟩ ⟨evalSlot G b D (boxMap k w1), ⟨w1, rfl⟩, rfl⟩

lemma model_resultant_cubic_ne_zero {f : (Clo q)[X]} (hs : f.Separable) (hd : 0 < f.natDegree)
    {u : Fin 4 → (Clo q)[X]} (hu : u ≠ 0) :
    (model f).resultant (cubicPoly (u 0) (u 1) (u 2) (u 3)) ≠ 0 := by
  let Q := cubicPoly (u 0) (u 1) (u 2) (u 3)
  have hQ_coeff : ∀ m : Fin 4, Q.coeff m.val = u m := by
    intro m
    fin_cases m <;> simp [Q, cubicPoly, coeff_C, coeff_X]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hu
    ext m n
    have := hQ_coeff m
    rw [h0, coeff_zero] at this
    simp [← this]
  have hQ_deg : Q.natDegree ≤ 3 := by
    unfold Q cubicPoly
    have h0 : (C (u 0) : Polynomial (Clo q)[X]).natDegree ≤ 3 := by rw [natDegree_C]; omega
    have h1 : (C (u 1) * X : Polynomial (Clo q)[X]).natDegree ≤ 3 :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)
    have h2 : (C (u 2) * X ^ 2 : Polynomial (Clo q)[X]).natDegree ≤ 3 :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
    have h3 : (C (u 3) * X ^ 3 : Polynomial (Clo q)[X]).natDegree ≤ 3 :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h0 h1)) h2)) h3)
  intro hres0
  let K := FractionRing (Clo q)[X]
  let L := AlgebraicClosure K
  let ιK : (Clo q)[X] →+* K := algebraMap (Clo q)[X] K
  let ιL : K →+* L := algebraMap K L
  let φ : (Clo q)[X] →+* L := ιL.comp ιK
  have hιK : Function.Injective ιK := IsFractionRing.injective (Clo q)[X] K
  have hφ : Function.Injective φ := (RingHom.injective ιL).comp hιK
  have hirr_base : Irreducible (model f) := model_irred hs hd
  have hirr_K : Irreducible ((model f).map ιK) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      (model_monic f).isPrimitive).mp hirr_base
  have hdeg4 : (X ^ 4 - C (φ f) : L[X]).degree ≠ 0 := by
    rw [degree_X_pow_sub_C (by norm_num : 0 < 4)]; decide
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ 4 - C (φ f) : L[X]) hdeg4
  have hy4 : y ^ 4 = φ f := by
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy; exact hy
  have hdeg2 : (X ^ 2 + 1 : L[X]).degree ≠ 0 := by
    have hnd : (X ^ 2 + 1 : L[X]).natDegree = 2 := by compute_degree!
    rw [degree_eq_natDegree (by intro h; simp [h] at hnd), hnd]; decide
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_root (X ^ 2 + 1 : L[X]) hdeg2
  have hi2 : i ^ 2 = -1 := by
    rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one, add_eq_zero_iff_eq_neg] at hi; exact hi
  have hnorm0 : normPoly f (u 0) (u 1) (u 2) (u 3) = 0 := by
    rw [← model_resultant_cubic]; exact hres0
  have hprod0 :
      (Q.map φ).eval y * (Q.map φ).eval (-y) *
        ((Q.map φ).eval (i * y) * (Q.map φ).eval (-(i * y))) = 0 := by
    have hq := quartic_norm_factor (φ (u 0)) (φ (u 1)) (φ (u 2)) (φ (u 3)) y i hi2
    dsimp only at hq
    have hev : ∀ z : L, (Q.map φ).eval z =
        φ (u 0) + φ (u 1) * z + φ (u 2) * z ^ 2 + φ (u 3) * z ^ 3 := fun z => by
      simp [Q, cubicPoly]
    rw [hev, hev, hev, hev, hq, hy4]
    have h2 : φ 2 = 2 := by rw [show (2 : (Clo q)[X]) = 1 + 1 by ring, map_add, map_one]; ring
    have hm := congrArg φ hnorm0
    simpa [normPoly, evenPart, oddPart, h2] using hm
  have hex : ∃ r : L, r ^ 4 = φ f ∧ (Q.map φ).eval r = 0 := by
    have hi4 : i ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hi2]; ring
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact ⟨y, hy4, h1a⟩
      · exact ⟨-y, by rw [show (-y) ^ 4 = y ^ 4 by ring, hy4], h1b⟩
    · rcases mul_eq_zero.mp h2 with h2a | h2b
      · exact ⟨i * y, by rw [mul_pow, hi4, one_mul, hy4], h2a⟩
      · exact ⟨-(i * y), by rw [show (-(i * y)) ^ 4 = i ^ 4 * y ^ 4 by ring, hi4, one_mul, hy4], h2b⟩
  obtain ⟨r, hr4, hQr⟩ := hex
  have hMr : aeval r ((model f).map ιK) = 0 := by
    rw [aeval_def, eval₂_map]
    change eval₂ φ r (model f) = 0
    rw [← eval_map]
    simp [model, hr4]
  have hQr' : aeval r (Q.map ιK) = 0 := by
    rw [aeval_def, eval₂_map]
    change eval₂ φ r Q = 0
    rw [← eval_map]
    exact hQr
  have hint : IsIntegral K r :=
    ⟨(model f).map ιK, (model_monic f).map ιK, hMr⟩
  have hdvdM : minpoly K r ∣ (model f).map ιK := minpoly.dvd K r hMr
  have hdvdQ : minpoly K r ∣ Q.map ιK := minpoly.dvd K r hQr'
  obtain ⟨vM, hvM⟩ := hdvdM
  have hvM_unit : IsUnit vM := by
    rcases hirr_K.isUnit_or_isUnit hvM with h1 | h2
    · exact absurd h1 (minpoly.irreducible hint).not_isUnit
    · exact h2
  obtain ⟨uvM, huvM⟩ := hvM_unit
  have hM_dvd_min : (model f).map ιK ∣ minpoly K r := by
    refine ⟨((uvM⁻¹ : K[X]ˣ) : K[X]), ?_⟩
    rw [hvM, mul_assoc, ← huvM, Units.mul_inv, mul_one]
  have hM_dvd_Q : (model f).map ιK ∣ Q.map ιK := hM_dvd_min.trans hdvdQ
  have hQK_ne : Q.map ιK ≠ 0 := (Polynomial.map_ne_zero_iff hιK).mpr hQ_ne
  have hle := Polynomial.natDegree_le_of_dvd hM_dvd_Q hQK_ne
  rw [natDegree_map_eq_of_injective hιK, natDegree_map_eq_of_injective hιK, model_degree] at hle
  omega

lemma boxMap_evalSlot_injective {G : (ZMod q)[X]} {b : ZMod q}
    (h3 : 3 < q) (hl : 3 ≤ G.natDegree) (hu : G.natDegree ≤ 4)
    (hs : G.Separable) (hb : b ≠ 0) (D : Multiset (Point G b))
    {k : ℕ} (hk : 4 * (k + 4) < D.card) :
    Function.Injective ((evalSlot G b D).comp (boxMap k)) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  by_contra hwne
  let u := boxMap k w
  have hu_ne : u ≠ 0 := fun h0 => hwne (boxMap_injective k (by simpa [u] using h0))
  let f := curveF G b
  have hf_deg : f.natDegree = G.natDegree := curveF_natDegree hb
  have hf_sep : f.Separable := by
    have hbase : (baseF G b).Separable := by
      unfold baseF Separable
      rw [derivative_mul, derivative_C, zero_mul, zero_add]
      obtain ⟨u, w, huw⟩ := hs
      refine ⟨C b * u, C b * w, ?_⟩
      calc
        C b * u * (C b⁻¹ * G) + C b * w * (C b⁻¹ * Polynomial.derivative G)
            = C (b * b⁻¹) * (u * G + w * Polynomial.derivative G) := by
              rw [map_mul]; ring
        _ = 1 := by rw [mul_inv_cancel₀ hb, map_one, huw, mul_one]
    exact hbase.map
  let Q := cubicPoly (u 0) (u 1) (u 2) (u 3)
  have hres_ne : (model f).resultant Q ≠ 0 :=
    model_resultant_cubic_ne_zero hf_sep (by omega) hu_ne
  let R := normPoly f (u 0) (u 1) (u 2) (u 3)
  have hR_eq : (model f).resultant Q = R := model_resultant_cubic f (u 0) (u 1) (u 2) (u 3)
  have hR_ne : R ≠ 0 := hR_eq ▸ hres_ne
  have h2deg : (2 : (Clo q)[X]).natDegree = 0 := natDegree_ofNat 2
  have hu_deg : ∀ m : Fin 4, (u m).natDegree ≤ k := boxMap_natDegree_le k w
  have hE_deg : (evenPart f (u 0) (u 1) (u 2) (u 3)).natDegree ≤ 2 * k + 4 := by
    unfold evenPart
    have h1 : (u 0 ^ 2).natDegree ≤ 2 * k := (natDegree_pow_le).trans (by have := hu_deg 0; omega)
    have h2 : (u 2 ^ 2).natDegree ≤ 2 * k := (natDegree_pow_le).trans (by have := hu_deg 2; omega)
    have h3' : (2 * u 1 * u 3).natDegree ≤ 2 * k := by
      refine (natDegree_mul_le).trans ?_
      have := (natDegree_mul_le (p := (2 : (Clo q)[X])) (q := u 1))
      have := hu_deg 1; have := hu_deg 3; omega
    have h4 : (f * (u 2 ^ 2 - 2 * u 1 * u 3)).natDegree ≤ 2 * k + 4 :=
      (natDegree_mul_le).trans (by have := (natDegree_sub_le (u 2 ^ 2) (2 * u 1 * u 3)); omega)
    exact (natDegree_add_le _ _).trans (max_le (by omega) h4)
  have hO_deg : (oddPart f (u 0) (u 1) (u 2) (u 3)).natDegree ≤ 2 * k + 4 := by
    unfold oddPart
    have h1 : (2 * u 0 * u 2).natDegree ≤ 2 * k := by
      refine (natDegree_mul_le).trans ?_
      have := (natDegree_mul_le (p := (2 : (Clo q)[X])) (q := u 0))
      have := hu_deg 0; have := hu_deg 2; omega
    have h2 : (u 1 ^ 2).natDegree ≤ 2 * k := (natDegree_pow_le).trans (by have := hu_deg 1; omega)
    have h3' : (f * u 3 ^ 2).natDegree ≤ 2 * k + 4 :=
      (natDegree_mul_le).trans (by have := natDegree_pow_le (p := u 3) (n := 2); have := hu_deg 3; omega)
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le (by omega) (by omega))) h3')
  have hR_deg : R.natDegree ≤ 4 * (k + 4) := by
    unfold R normPoly
    have h1 : (evenPart f (u 0) (u 1) (u 2) (u 3) ^ 2).natDegree ≤ 4 * k + 8 :=
      (natDegree_pow_le).trans (by omega)
    have h2 : (f * oddPart f (u 0) (u 1) (u 2) (u 3) ^ 2).natDegree ≤ 4 * k + 12 :=
      (natDegree_mul_le).trans (by have := natDegree_pow_le (p := oddPart f (u 0) (u 1) (u 2) (u 3)) (n := 2); omega)
    exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
  have hord_le : ∀ P ∈ D.toFinset, D.count P ≤ ptOrd Q P := by
    intro P hP
    have hcoe : (D.count P : ℕ∞) ≤ (ptOrd Q P : ℕ∞) := by
      rw [ptOrd_coe h3 hb Q hres_ne P, order_ge_iff_coeff_zero]
      intro j hj
      have h0 := congrFun hw ⟨⟨P, hP⟩, ⟨j, hj⟩⟩
      simp only [LinearMap.comp_apply, evalSlot, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
      have hev : (Q.map (branchTranslate P.val.1)).eval (qBranch f P.val.1 P.val.2) =
          ∑ m : Fin 4, branchTranslate P.val.1 (u m) * (qBranch f P.val.1 P.val.2) ^ m.val := by
        rw [Fin.sum_univ_four]
        simp [Q, cubicPoly, f]
      rw [hev]
      exact h0
    exact Nat.cast_le.mp hcoe
  let Xpts : Finset (Clo q) := D.toFinset.image (fun P => P.val.1)
  have hfibre_le : ∀ a ∈ Xpts,
      ∑ P ∈ D.toFinset.filter (fun P => P.val.1 = a), D.count P ≤ R.rootMultiplicity a := by
    intro a haX
    obtain ⟨P₀, hP₀, rfl⟩ := mem_image.mp haX
    have ha : f.eval P₀.val.1 ≠ 0 := point_eval_ne_zero hb P₀
    have h1 : ∑ P ∈ D.toFinset.filter (fun P => P.val.1 = P₀.val.1), D.count P ≤
        ∑ P ∈ D.toFinset.filter (fun P => P.val.1 = P₀.val.1), ptOrd Q P :=
      sum_le_sum fun P hP => hord_le P (mem_filter.mp hP).1
    have h2 : ∑ P ∈ D.toFinset.filter (fun P => P.val.1 = P₀.val.1), ptOrd Q P ≤
        ∑ y ∈ (fibreRoots f P₀.val.1).attach, ptOrd Q (mkPoint hb ha y.property) := by
      let emb : {P // P ∈ D.toFinset.filter (fun P => P.val.1 = P₀.val.1)} →
          {y // y ∈ fibreRoots f P₀.val.1} := fun P =>
        ⟨P.val.val.2, by
          have hmem := point_mem_fibreRoots hb P.val
          rw [(mem_filter.mp P.property).2] at hmem
          exact hmem⟩
      have hinj : Function.Injective emb := by
        intro P₁ P₂ heq
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · exact (mem_filter.mp P₁.property).2.trans (mem_filter.mp P₂.property).2.symm
        · exact congrArg Subtype.val heq
      calc
        ∑ P ∈ D.toFinset.filter (fun P => P.val.1 = P₀.val.1), ptOrd Q P
            = ∑ P ∈ (D.toFinset.filter (fun P => P.val.1 = P₀.val.1)).attach,
                ptOrd Q (mkPoint hb ha (emb P).property) := by
              rw [← sum_attach (D.toFinset.filter (fun P => P.val.1 = P₀.val.1))]
              refine sum_congr rfl fun P _ => ?_
              congr 1
              apply Subtype.ext
              exact Prod.ext (mem_filter.mp P.property).2 rfl
        _ = ∑ y ∈ (D.toFinset.filter (fun P => P.val.1 = P₀.val.1)).attach.image emb,
              ptOrd Q (mkPoint hb ha y.property) := by
              rw [sum_image (fun x _ y _ h => hinj h)]
        _ ≤ ∑ y ∈ (fibreRoots f P₀.val.1).attach, ptOrd Q (mkPoint hb ha y.property) :=
              sum_le_sum_of_subset (fun y _ => mem_attach _ y)
    have h3'' := ptOrd_sum_fibre h3 hb Q hres_ne ha
    rw [hR_eq] at h3''
    exact (h1.trans h2).trans_eq h3''
  have hXsub : Xpts ⊆ R.roots.toFinset := by
    intro a haX
    obtain ⟨P₀, hP₀, rfl⟩ := mem_image.mp haX
    have hpos : 0 < D.count P₀ := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP₀)
    have hle1 : D.count P₀ ≤ ∑ P ∈ D.toFinset.filter (fun P => P.val.1 = P₀.val.1), D.count P :=
      single_le_sum (f := fun P => D.count P) (fun _ _ => Nat.zero_le _)
        (mem_filter.mpr ⟨hP₀, rfl⟩)
    have hrm_pos : 0 < R.rootMultiplicity P₀.val.1 :=
      lt_of_lt_of_le hpos (hle1.trans (hfibre_le P₀.val.1 haX))
    rw [← Polynomial.count_roots] at hrm_pos
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hrm_pos)
  have hD_le_R : D.card ≤ R.natDegree := by
    calc
      D.card = ∑ P ∈ D.toFinset, D.count P := (Multiset.toFinset_sum_count_eq D).symm
      _ = ∑ a ∈ Xpts, ∑ P ∈ D.toFinset.filter (fun P => P.val.1 = a), D.count P :=
            (Finset.sum_fiberwise_of_maps_to (fun P hP => mem_image_of_mem _ hP)
              (fun P => D.count P)).symm
      _ ≤ ∑ a ∈ Xpts, R.rootMultiplicity a := sum_le_sum hfibre_le
      _ ≤ ∑ a ∈ R.roots.toFinset, R.rootMultiplicity a := sum_le_sum_of_subset hXsub
      _ = ∑ a ∈ R.roots.toFinset, R.roots.count a :=
            sum_congr rfl fun a _ => (Polynomial.count_roots _).symm
      _ = R.roots.card := Multiset.toFinset_sum_count_eq R.roots
      _ ≤ R.natDegree := card_roots' R
  omega

lemma evalSlot_surjective {G : (ZMod q)[X]} {b : ZMod q}
    (h3 : 3 < q) (hb : b ≠ 0) (D : Multiset (Point G b)) :
    Function.Surjective (evalSlot G b D) := by
  have hhit : ∀ s₀ : Slot D, ∃ u : Fin 4 → (Clo q)[X],
      evalSlot G b D u = Pi.single s₀ (1 : Clo q) := by
    intro s₀
    let f := curveF G b
    let P₀ : Point G b := s₀.1.val
    let a₀ : Clo q := P₀.val.1
    let b₀ : Clo q := P₀.val.2
    let j₀ : ℕ := s₀.2.val
    let M : ℕ := D.card + 1
    have hj₀ : j₀ < M := by
      have h1 : j₀ < D.count s₀.1.val := s₀.2.isLt
      have h2 : D.count s₀.1.val ≤ D.card := Multiset.count_le_card s₀.1.val D
      dsimp only [M]
      omega
    have h4 : (4 : Clo q) ≠ 0 := clo_four_ne_zero h3
    have ha₀ : f.eval a₀ ≠ 0 := point_eval_ne_zero hb P₀
    have hb₀ : b₀ ∈ fibreRoots f a₀ := point_mem_fibreRoots hb P₀
    let Xother : Finset (Clo q) := (D.toFinset.image (fun P => P.val.1)).erase a₀
    let Pother : (Clo q)[X] := ∏ a ∈ Xother, (X - C a) ^ M
    have hPother_a₀ : Pother.eval a₀ ≠ 0 := by
      rw [eval_prod]
      refine prod_ne_zero_iff.mpr fun a ha => ?_
      have hne : a₀ ≠ a := (mem_erase.mp ha).1.symm
      rw [eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero M (sub_ne_zero.mpr hne)
    have hPother_dvd : ∀ P ∈ D.toFinset, P.val.1 ≠ a₀ →
        PowerSeries.X ^ M ∣ branchTranslate P.val.1 Pother := by
      intro P hP hne
      have hmem : P.val.1 ∈ Xother := mem_erase.mpr ⟨hne, mem_image_of_mem _ hP⟩
      have hdvd : (X - C P.val.1) ^ M ∣ Pother := Finset.dvd_prod_of_mem _ hmem
      have hmap := map_dvd (branchTranslate P.val.1) hdvd
      rw [map_pow, branchTranslate_X_sub_C] at hmap
      exact hmap
    let Ly : Polynomial (Clo q)[X] :=
      (∏ c ∈ (fibreRoots f a₀).erase b₀, (X - C (C c))) ^ M
    let Qy : Polynomial (Clo q)[X] := Ly %ₘ model f
    have hQy_deg : Qy.degree < (model f).degree :=
      degree_modByMonic_lt Ly (model_monic f)
    have hQy_nd : Qy.natDegree < 4 := by
      by_cases h0 : Qy = 0
      · rw [h0, natDegree_zero]; decide
      · rw [degree_eq_natDegree h0, degree_eq_natDegree (model_monic f).ne_zero, model_degree] at hQy_deg
        exact_mod_cast hQy_deg
    let qRow : Fin 4 → (Clo q)[X] := fun m => Qy.coeff m.val
    have hQy_cubic : cubicPoly (qRow 0) (qRow 1) (qRow 2) (qRow 3) = Qy := by
      refine Polynomial.ext_iff.mpr fun n => ?_
      by_cases hn : n < 4
      · interval_cases n <;> simp [cubicPoly, qRow, coeff_C, coeff_X]
      · have h1 : (cubicPoly (qRow 0) (qRow 1) (qRow 2) (qRow 3)).coeff n = 0 := by
          have h0 : n ≠ 0 := by omega
          have h1' : 1 ≠ n := by omega
          have h2 : n ≠ 2 := by omega
          have h3' : n ≠ 3 := by omega
          simp [cubicPoly, coeff_C, coeff_X, h0, h1', h2, h3']
        rw [h1]
        symm
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hQy_eval : ∀ c ∈ fibreRoots f a₀,
        ∑ m : Fin 4, branchTranslate a₀ (qRow m) * (qBranch f a₀ c) ^ m.val =
          (∏ r ∈ (fibreRoots f a₀).erase b₀, (qBranch f a₀ c - PowerSeries.C r)) ^ M := by
      intro c hc
      have hsum : ∑ m : Fin 4, branchTranslate a₀ (qRow m) * (qBranch f a₀ c) ^ m.val =
          (Qy.map (branchTranslate a₀)).eval (qBranch f a₀ c) := by
        rw [← hQy_cubic, Fin.sum_univ_four]
        simp [cubicPoly]
      rw [hsum]
      have hdiv := Polynomial.modByMonic_add_div Ly (model f)
      have hev := congrArg (fun p : Polynomial (Clo q)[X] =>
        (p.map (branchTranslate a₀)).eval (qBranch f a₀ c)) hdiv
      simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul,
        qBranch_eval_model h4 ha₀ hc, zero_mul, add_zero] at hev
      rw [hev]
      simp [Ly, Polynomial.map_pow, Polynomial.map_prod, eval_pow, eval_prod, branchTranslate_C]
    have hQy_other : ∀ c ∈ fibreRoots f a₀, c ≠ b₀ →
        PowerSeries.X ^ M ∣
          ∑ m : Fin 4, branchTranslate a₀ (qRow m) * (qBranch f a₀ c) ^ m.val := by
      intro c hc hne
      rw [hQy_eval c hc]
      have hmem : c ∈ (fibreRoots f a₀).erase b₀ := mem_erase.mpr ⟨hne, hc⟩
      have hdvd1 : qBranch f a₀ c - PowerSeries.C c ∣
          ∏ r ∈ (fibreRoots f a₀).erase b₀, (qBranch f a₀ c - PowerSeries.C r) :=
        Finset.dvd_prod_of_mem _ hmem
      have hX_dvd : PowerSeries.X ∣ qBranch f a₀ c - PowerSeries.C c := by
        rw [show PowerSeries.X = PowerSeries.X ^ 1 by simp, PowerSeries.X_pow_dvd_iff]
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, qBranch_constantCoeff h4 ha₀ hc,
          PowerSeries.constantCoeff_C, sub_self]
      exact pow_dvd_pow_of_dvd (hX_dvd.trans hdvd1) M
    let u₀ : PowerSeries (Clo q) :=
      ∑ m : Fin 4, branchTranslate a₀ (qRow m) * (qBranch f a₀ b₀) ^ m.val
    have hu₀_unit : IsUnit u₀ := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      dsimp only [u₀]
      rw [hQy_eval b₀ hb₀, map_pow, map_prod]
      refine pow_ne_zero M (prod_ne_zero_iff.mpr fun r hr => ?_)
      rw [map_sub, qBranch_constantCoeff h4 ha₀ hb₀, PowerSeries.constantCoeff_C]
      exact sub_ne_zero.mpr (mem_erase.mp hr).1.symm
    have hPother_unit : IsUnit (branchTranslate a₀ Pother) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_branchTranslate, isUnit_iff_ne_zero]
      exact hPother_a₀
    obtain ⟨su, hsu⟩ := hPother_unit.mul hu₀_unit
    let sInv : PowerSeries (Clo q) := ↑su⁻¹
    let g : (Clo q)[X] := ∑ i ∈ range M, C (PowerSeries.coeff i sInv) * (X - C a₀) ^ i
    have hg_diff : PowerSeries.X ^ M ∣ branchTranslate a₀ g - sInv := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro i hi
      rw [map_sub, sub_eq_zero]
      have hbt : branchTranslate a₀ g =
          ∑ r ∈ range M, PowerSeries.C (PowerSeries.coeff r sInv) * PowerSeries.X ^ r := by
        simp [g, map_sum, map_mul, map_pow, branchTranslate_C, branchTranslate_X_sub_C]
      rw [hbt, map_sum]
      rw [Finset.sum_eq_single i]
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one]
      · intro r _ hne
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hne.symm, mul_zero]
      · intro hnot; exact absurd (mem_range.mpr hi) hnot
    have hg_mul : PowerSeries.X ^ M ∣
        branchTranslate a₀ g * (branchTranslate a₀ Pother * u₀) - 1 := by
      have heq : branchTranslate a₀ g * (branchTranslate a₀ Pother * u₀) - 1 =
          (branchTranslate a₀ g - sInv) * (su : PowerSeries (Clo q)) := by
        rw [← hsu, sub_mul]
        have h1 : sInv * (su : PowerSeries (Clo q)) = 1 := Units.inv_mul su
        rw [h1]
      rw [heq]
      exact dvd_mul_of_dvd_left hg_diff _
    let uFinal : Fin 4 → (Clo q)[X] := fun m => (X - C a₀) ^ j₀ * g * Pother * qRow m
    refine ⟨uFinal, ?_⟩
    ext s
    have hs_lt : s.2.val < M := lt_trans s.2.isLt (by
      have := Multiset.count_le_card s.1.val D; omega)
    by_cases hs_eq : s = s₀
    · subst hs_eq
      rw [Pi.single_eq_same]
      simp only [evalSlot, LinearMap.coe_mk, AddHom.coe_mk]
      have hsum_eq : ∑ m : Fin 4, branchTranslate a₀ (uFinal m) * (qBranch f a₀ b₀) ^ m.val =
          PowerSeries.X ^ j₀ +
            PowerSeries.X ^ j₀ *
              (branchTranslate a₀ g * (branchTranslate a₀ Pother * u₀) - 1) := by
        have hpull : ∑ m : Fin 4, branchTranslate a₀ (uFinal m) * (qBranch f a₀ b₀) ^ m.val =
            PowerSeries.X ^ j₀ * (branchTranslate a₀ g * (branchTranslate a₀ Pother * u₀)) := by
          have hterm : ∀ m : Fin 4,
              branchTranslate a₀ (uFinal m) * (qBranch f a₀ b₀) ^ m.val =
                PowerSeries.X ^ j₀ * (branchTranslate a₀ g *
                  (branchTranslate a₀ Pother * (branchTranslate a₀ (qRow m) * (qBranch f a₀ b₀) ^ m.val))) := by
            intro m
            have hu_eq : uFinal m = (X - C a₀) ^ j₀ * g * Pother * qRow m := rfl
            rw [hu_eq, map_mul, map_mul, map_mul, map_pow, branchTranslate_X_sub_C]
            ring
          simp_rw [hterm]
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hpull]; ring
      rw [hsum_eq, map_add]
      have hrem0 : PowerSeries.coeff j₀
          (PowerSeries.X ^ j₀ * (branchTranslate a₀ g * (branchTranslate a₀ Pother * u₀) - 1)) = 0 :=
        (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hg_mul _)) j₀ hj₀
      rw [hrem0, add_zero, PowerSeries.coeff_X_pow, ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne hs_eq]
      simp only [evalSlot, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hxa : s.1.val.val.1 = a₀
      · by_cases hyb : s.1.val.val.2 = b₀
        · have hPeq : s.1 = s₀.1 := Subtype.ext (Subtype.ext (Prod.ext hxa hyb))
          have hjne : s.2.val ≠ j₀ := by
            intro hjeq
            apply hs_eq
            cases s with | mk sp sj =>
            cases s₀ with | mk sp0 sj0 =>
            dsimp only at hPeq hjeq
            subst hPeq
            congr
            exact Fin.ext hjeq
          have hsum_eq : ∑ m : Fin 4, branchTranslate s.1.val.val.1 (uFinal m) *
              (qBranch f s.1.val.val.1 s.1.val.val.2) ^ m.val =
              PowerSeries.X ^ j₀ +
                PowerSeries.X ^ j₀ *
                  (branchTranslate a₀ g * (branchTranslate a₀ Pother * u₀) - 1) := by
            rw [hxa, hyb]
            have hpull : ∑ m : Fin 4, branchTranslate a₀ (uFinal m) * (qBranch f a₀ b₀) ^ m.val =
                PowerSeries.X ^ j₀ * (branchTranslate a₀ g * (branchTranslate a₀ Pother * u₀)) := by
              have hterm : ∀ m : Fin 4,
                  branchTranslate a₀ (uFinal m) * (qBranch f a₀ b₀) ^ m.val =
                    PowerSeries.X ^ j₀ * (branchTranslate a₀ g *
                      (branchTranslate a₀ Pother * (branchTranslate a₀ (qRow m) * (qBranch f a₀ b₀) ^ m.val))) := by
                intro m
                have hu_eq : uFinal m = (X - C a₀) ^ j₀ * g * Pother * qRow m := rfl
                rw [hu_eq, map_mul, map_mul, map_mul, map_pow, branchTranslate_X_sub_C]
                ring
              simp_rw [hterm]
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
            rw [hpull]; ring
          rw [hsum_eq, map_add]
          have hrem0 : PowerSeries.coeff s.2.val
              (PowerSeries.X ^ j₀ * (branchTranslate a₀ g * (branchTranslate a₀ Pother * u₀) - 1)) = 0 :=
            (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hg_mul _)) s.2.val hs_lt
          rw [hrem0, add_zero, PowerSeries.coeff_X_pow, ite_eq_right hjne]
        · have hmemc : s.1.val.val.2 ∈ fibreRoots f a₀ := by
            have := point_mem_fibreRoots hb s.1.val
            rwa [hxa] at this
          have hpull : ∑ m : Fin 4, branchTranslate s.1.val.val.1 (uFinal m) *
              (qBranch f s.1.val.val.1 s.1.val.val.2) ^ m.val =
              branchTranslate a₀ ((X - C a₀) ^ j₀ * g * Pother) *
                (∑ m : Fin 4, branchTranslate a₀ (qRow m) * (qBranch f a₀ s.1.val.val.2) ^ m.val) := by
            rw [hxa, Finset.mul_sum]
            refine sum_congr rfl fun m _ => ?_
            simp only [uFinal, map_mul, mul_assoc]
          rw [hpull]
          exact (PowerSeries.X_pow_dvd_iff.mp
            (dvd_mul_of_dvd_right (hQy_other s.1.val.val.2 hmemc hyb) _)) s.2.val hs_lt
      · have hdvdP := hPother_dvd s.1.val s.1.property hxa
        have hpull : ∑ m : Fin 4, branchTranslate s.1.val.val.1 (uFinal m) *
            (qBranch f s.1.val.val.1 s.1.val.val.2) ^ m.val =
            branchTranslate s.1.val.val.1 Pother *
              (∑ m : Fin 4, branchTranslate s.1.val.val.1 ((X - C a₀) ^ j₀ * g * qRow m) *
                (qBranch f s.1.val.val.1 s.1.val.val.2) ^ m.val) := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun m _ => ?_
          simp only [uFinal, map_mul]
          ring
        rw [hpull]
        exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hdvdP _)) s.2.val hs_lt
  intro w
  choose u hu using hhit
  refine ⟨∑ s : Slot D, w s • u s, ?_⟩
  rw [map_sum]
  ext t
  simp only [LinearMap.map_smul, hu, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
  · intro hnot; exact absurd (mem_univ t) hnot

theorem clo_box_surjective {G : (ZMod q)[X]} {b : ZMod q}
    (h3 : 3 < q) (hl : 3 ≤ G.natDegree) (hu : G.natDegree ≤ 4)
    (hs : G.Separable) (hb : b ≠ 0) (D : Multiset (Point G b))
    {d : ℕ} (hroom : D.card + 100 ≤ 4 * (d + 59)) :
    Function.Surjective ((evalSlot G b D).comp (boxMap (d + 59))) := by
  rw [← LinearMap.range_eq_top, ← levels_eq_range_boxMap G b D (d + 59)]
  refine interpolation (uSub G b D) (mulXOp D) 4 (d + 59) (by decide) le_rfl ?_ ?_ ?_
  · intro k hk
    rw [finrank_slot] at hk
    rw [levels_eq_range_boxMap]
    have hinj := boxMap_evalSlot_injective h3 hl hu hs hb D hk
    have hfr := LinearMap.finrank_range_of_inj hinj
    rw [hfr, Module.finrank_pi_fintype]
    simp [Fintype.card_fin]
  · have hsurj := evalSlot_surjective h3 hb D
    choose u hu using fun s : Slot D => hsurj (Pi.single s 1)
    let L : ℕ := 1 + Finset.univ.sup (fun p : Slot D × Fin 4 => (u p.1 p.2).natDegree)
    refine ⟨L, ?_⟩
    rw [levels_eq_range_boxMap, eq_top_iff]
    intro w _
    have hhit : ∀ s : Slot D, Pi.single s (1 : Clo q) ∈
        LinearMap.range ((evalSlot G b D).comp (boxMap L)) := by
      intro s
      refine ⟨fun m i => (u s m).coeff i.val, ?_⟩
      change evalSlot G b D (boxMap L (fun m i => (u s m).coeff i.val)) = Pi.single s 1
      have hbm : boxMap L (fun m i => (u s m).coeff i.val) = u s := by
        ext m n
        rw [boxMap_coeff]
        split_ifs with hlt
        · rfl
        · symm
          apply coeff_eq_zero_of_natDegree_lt
          have hle : (u s m).natDegree ≤
              Finset.univ.sup (fun p : Slot D × Fin 4 => (u p.1 p.2).natDegree) :=
            Finset.le_sup (f := fun p : Slot D × Fin 4 => (u p.1 p.2).natDegree) (mem_univ (s, m))
          omega
      rw [hbm, hu s]
    have hw_sum : w = ∑ s : Slot D, w s • Pi.single s (1 : Clo q) := by
      ext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro hnot; exact absurd (mem_univ t) hnot
    rw [hw_sum]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hhit s)
  · rw [finrank_slot]; exact hroom

end CloInterpolation

end SunLow
