import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M10PktWorld
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M17bPatchProof

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Layer 5/5 (part 1): Words, column_projector/avoid, binomial factors, and Row/rowForm.

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open MvPowerSeries

namespace MarkLin

/-! ### Words for homogeneous monomials (`MX.RI.Words`) -/

lemma exists_word {ι : Type*} (R : Type*) [CommSemiring R] {n : ℕ} {d : ι →₀ ℕ} (hd : d.degree = n) :
    ∃ w : Fin n → ι, MvPolynomial.monomial d (1 : R) = ∏ i, MvPolynomial.X (w i) := by
  classical
  let e : Fin n ≃ (Σ j : d.support, Fin (d j)) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_sigma]
      simp only [Fintype.card_fin, Finset.sum_coe_sort]
      simpa [Finsupp.degree_apply] using hd.symm)
  refine ⟨fun i => (e i).1, ?_⟩
  rw [MvPolynomial.monomial_eq, map_one, one_mul]
  symm
  refine (e.prod_comp (fun j => MvPolynomial.X (j.1 : ι))).trans ?_
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.prod_coe_sort d.support (fun j => MvPolynomial.X j ^ d j)

lemma exists_words {ι R : Type*} [CommSemiring R] [Fintype ι] {n : ℕ} {f : MvPolynomial ι R}
    (P : R → Prop) (h0 : P 0) (h : f.IsHomogeneous n) (hc : ∀ d, P (f.coeff d)) :
    ∃ c : (Fin n → ι) → R, (∀ w, P (c w)) ∧ f = ∑ w, c w • ∏ i, MvPolynomial.X (w i) := by
  classical
  cases subsingleton_or_nontrivial R
  · exact ⟨fun _ => 0, fun _ => h0, Subsingleton.elim _ _⟩
  have hd (d : f.support) : Finsupp.degree d.1 = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (MvPolynomial.mem_support_iff.mp d.2)
  choose W hW using fun d => exists_word R (hd d)
  have hi : Function.Injective W := by
    intro d d' he
    refine Subtype.ext (MvPolynomial.monomial_left_injective (one_ne_zero (α := R)) ?_)
    dsimp only
    rw [hW, hW, he]
  let c := Function.extend W (fun d => f.coeff d) (fun _ => 0)
  have cW (d) : c (W d) = f.coeff d := hi.extend_apply _ _ _
  have cz (w) (hw : w ∉ Set.range W) : c w = 0 := Function.extend_apply' _ _ _ hw
  refine ⟨c, fun w => ?_, f.as_sum.trans ?_⟩
  · by_cases hw : w ∈ Set.range W
    · obtain ⟨d, rfl⟩ := hw; rw [cW]; exact hc _
    · rw [cz w hw]; exact h0
  · rw [← Finset.sum_coe_sort]
    refine Fintype.sum_of_injective W hi _ _ (fun w hw => ?_) (fun d => ?_)
    · rw [cz w hw, zero_smul]
    · rw [cW, ← hW, ← map_smul, smul_eq_mul, mul_one]

/-! ### Covariant integral solutions of linear equations (`Mark.Linear`) -/

theorem column_projector {F I E : Type*} [Field F] [Fintype I] [AddCommGroup E] [Module F E]
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (L : (I → F) →ₗ[F] E) :
    ∃ P : (I → F) →ₗ[F] I → F,
      (∀ x, L (P x) = L x) ∧
      (∀ x, (∀ i, v (x i) ≤ 1) → ∀ i, v (P x i) ≤ 1) ∧
      (∀ x y, L y = L x → (∀ i, P x i = 0 → y i = 0) → y = P x) := by
  classical
  have hex : ∃ n, ∃ (s : Finset I) (P : (I → F) →ₗ[F] I → F), s.card = n ∧
      (∀ x, L (P x) = L x) ∧
      (∀ x, (∀ i, v (x i) ≤ 1) → ∀ i, v (P x i) ≤ 1) ∧
      (∀ x i, i ∉ s → P x i = 0) :=
    ⟨_, Finset.univ, LinearMap.id, rfl, fun _ => rfl, fun _ h => h, by simp⟩
  obtain ⟨s, P, hmin, hP, hsmall, hsupp⟩ := Nat.find_spec hex
  refine ⟨P, hP, hsmall, ?_⟩
  intro x y hy hy0
  by_contra hne
  let d := y - P x
  have hd : L d = 0 := by simp [d, hy, hP]
  have hd0 (i : I) (hi : i ∉ s) : d i = 0 := by
    have h := hsupp x i hi
    simp [d, h, hy0 i h]
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := Function.ne_iff.mp (sub_ne_zero.mpr hne)
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => v (d i)) ⟨j, Finset.mem_univ _⟩
  have hk' : 0 < v (d k) := (v.pos hj).trans_le (hk j (Finset.mem_univ _))
  have hk0 : d k ≠ 0 := fun h0 => by simp [h0] at hk'
  have hkS : k ∈ s := not_not.mp fun hks => hk0 (hd0 k hks)
  let Q : (I → F) →ₗ[F] I → F := { toFun := fun z => P z - (P z k / d k) • d, map_add' := by simp [add_div, add_smul, add_sub_add_comm], map_smul' := by simp [smul_sub, smul_smul, mul_div_assoc] }
  apply (Finset.card_erase_lt_of_mem hkS).not_ge
  apply hmin.le.trans
  apply Nat.find_min' hex
  refine ⟨_, Q, rfl, by simp [Q, hd, hP], ?_, ?_⟩
  · intro z hz i
    change v (P z i - P z k / d k * d i) ≤ 1
    rw [sub_eq_add_neg]
    refine (hv _ _).trans (max_le (hsmall z hz i) ?_)
    rw [v.map_neg, map_mul, map_div₀, div_mul_eq_mul_div, div_le_iff₀ hk']
    exact mul_le_mul (hsmall z hz k) (hk i (Finset.mem_univ _)) (v.nonneg _) zero_le_one
  · intro z i hi
    change P z i - P z k / d k * d i = 0
    by_cases hik : i = k
    · simp [hik, hk0]
    · have : i ∉ s := fun h => hi (Finset.mem_erase.mpr ⟨hik, h⟩)
      simp [hd0 i this, hsupp z i this]

theorem avoid {F I E D : Type*} [Field F] [Fintype I] [AddCommGroup E] [Module F E]
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v)
    (L : (I → F) →ₗ[F] E) (b : D → E) (bad : (D → I → F) → Prop) (G : Set (F ≃+* F))
    (π : F) (hπ : v π < 1) (hπ0 : π ≠ 0)
    (hsolve : ∀ i, ∃ x, L x = b i ∧ ∀ j, v (x j) ≤ 1)
    (hgal : ∀ σ ∈ G, ∀ i x, L x = b i → L (σ ∘ x) = b i)
    (hgeneric : ∀ (r : D → I → F) (T : (I → F) →ₗ[F] I → F), Function.Surjective T →
      ∃ c : D → I → F, (∀ i j, v (c i j) ≤ 1) ∧ (∀ σ ∈ G, ∀ i, σ ∘ c i = c i) ∧
        ∀ c' : D → I → F, (∀ i j, v (c' i j - c i j) < 1) → ¬ bad (fun i => r i + T (c' i))) :
    ∃ t : D → I → F, (∀ i j, v (t i j) ≤ 1) ∧ (∀ σ ∈ G, ∀ i, σ ∘ t i = t i) ∧
      (∀ i, L (t i) = b i) ∧
      ∀ u w : (I → F) →ₗ[F] F,
        (∀ x, (∀ j, v (x j) ≤ 1) → v (u x) ≤ 1 ∧ v (w x) ≤ 1) →
        (∃ x, (∀ j, v (x j) ≤ 1) ∧ L x = 0 ∧ u x = 1 ∧ w x = 0) →
        (∃ x, (∀ j, v (x j) ≤ 1) ∧ L x = 0 ∧ u x = 0 ∧ w x = 1) →
        (∀ s, (∀ i, u (s i) = 0 ∧ w (s i) = 0) → bad s) →
        ¬ (∀ i, v (u (t i)) < 1 ∧ v (w (t i)) < 1) := by
  obtain ⟨P, hP, hsmall, huniq⟩ := column_projector v hv L
  have hzero (x) (hx : L x = 0) : P x = 0 :=
    (huniq x 0 (by rw [hx, map_zero]) (fun _ _ => rfl)).symm
  have hidem (x) : P (P x) = P x := by
    rw [← sub_eq_zero, ← map_sub]
    exact hzero _ (by rw [map_sub, hP, sub_self])
  choose s hs hs1 using hsolve
  let T : (I → F) →ₗ[F] I → F := { toFun := fun x => x - P x + π • P x, map_add' := by intros; simp only [map_add, smul_add]; abel, map_smul' := by intros; simp only [map_smul, RingHom.id_apply, smul_add, smul_sub, smul_comm π] }
  have hsur : Function.Surjective T := by
    intro y
    let x := y - P y + π⁻¹ • P y
    have : P x = π⁻¹ • P y := by simp [x, hidem]
    exact ⟨x, show x - P x + π • P x = y by
      rw [this, smul_smul, mul_inv_cancel₀ hπ0, one_smul]; dsimp [x]; abel⟩
  obtain ⟨c, hc1, hcG, hgen⟩ := hgeneric (fun i => P (s i)) T hsur
  let t (i : D) := c i + P (s i - c i)
  have ht (i : D) : L (t i) = b i := by simp [t, hP, hs]
  refine ⟨t, ?_, ?_, ht, ?_⟩
  · intro i j
    refine (hv (c i j) (P (s i - c i) j)).trans (max_le (hc1 i j) (hsmall _ ?_ j))
    intro k
    simp only [Pi.sub_apply, sub_eq_add_neg]
    exact (hv _ _).trans (max_le (hs1 i k) ((v.map_neg _).le.trans (hc1 i k)))
  · intro σ hσ i
    rw [show t i = c i + P (s i - c i) from rfl]
    change σ ∘ t i = _
    rw [add_comm, ← sub_eq_iff_eq_add]
    refine huniq _ _ ?_ ?_
    · rw [map_sub, hgal σ hσ i _ (ht i), map_sub, hs]
    · intro j hj
      change σ (c i j + P (s i - c i) j) - c i j = 0
      rw [hj, add_zero, sub_eq_zero]
      exact congrFun (hcG σ hσ i) j
  let t' (i : D) := P (s i) + T (c i)
  have ht' (i : D) : t' i = t i + π • P (c i) := by
    simp only [t', t, T, LinearMap.coe_mk, AddHom.coe_mk, map_sub]; abel
  rintro u w hbound ⟨x, hx, hLx, hux, hwx⟩ ⟨y, hy, hLy, huy, hwy⟩ hbad hlt
  have prod_lt (a b : F) (ha : v a < 1) (hb : v b ≤ 1) : v (a * b) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_right (v.nonneg _) hb).trans_lt ha
  have hlt' (i : D) : v (u (t' i)) < 1 ∧ v (w (t' i)) < 1 := by
    obtain ⟨bu, bw⟩ := hbound _ (hsmall _ (hc1 i))
    simp only [ht', map_add, map_smul, smul_eq_mul]
    exact ⟨(hv _ _).trans_lt (max_lt (hlt i).1 (prod_lt _ _ hπ bu)),
           (hv _ _).trans_lt (max_lt (hlt i).2 (prod_lt _ _ hπ bw))⟩
  let adj (i : D) := u (t' i) • x + w (t' i) • y
  have hadj (i : D) : T (adj i) = adj i := by
    have : P (adj i) = 0 := hzero _ (by simp [adj, hLx, hLy])
    simp [T, this]
  refine hgen (fun i => c i - adj i) ?_ (hbad _ ?_)
  · intro i j
    rw [Pi.sub_apply, sub_right_comm, sub_self, zero_sub, v.map_neg]
    exact (hv _ _).trans_lt (max_lt (prod_lt _ _ (hlt' i).1 (hx j)) (prod_lt _ _ (hlt' i).2 (hy j)))
  · intro i
    rw [map_sub, hadj, ← add_sub_assoc]
    change u (t' i - adj i) = 0 ∧ w (t' i - adj i) = 0
    simp [adj, hux, hwx, huy, hwy]

/-! ### Exponent multipliers and binomial targets (`Seed.Inner.Factor`) -/

def factor [NNData] (X : SAV.AV) (i : Fin (SAV.AV.g X)) : ℕ :=
  if i.val + 1 = SAV.AV.g X then avE X else 1

lemma factor_pos [NNData] (X : SAV.AV) (i : Fin (SAV.AV.g X)) : 0 < factor X i := by
  unfold factor; split_ifs; exact (NNData.data X).e_pos; exact Nat.one_pos

lemma factor_le [NNData] (X : SAV.AV) (i : Fin (SAV.AV.g X)) : factor X i ≤ avE X := by
  unfold factor; split_ifs; exact le_rfl; exact (NNData.data X).e_pos

lemma factor_mul_wt [NNData] (X : SAV.AV) (i : Fin (SAV.AV.g X)) : factor X i * avWt X i = avE X := by
  unfold factor avWt; split_ifs <;> simp

lemma factor_prod [NNData] (X : SAV.AV) (hg : 0 < SAV.AV.g X) : ∏ i, factor X i = avE X := by
  let j : Fin (SAV.AV.g X) := ⟨SAV.AV.g X - 1, by omega⟩
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · exact if_pos (by dsimp [j]; omega)
  · intro i _ h
    exact if_neg fun he => h (Fin.ext (by dsimp [j]; omega))

lemma coeff_binomial_int {ι : Type*} (w : World) [Ultra w.v] {c : ℂ} (hc : w.v c ≤ 1)
    (i : ι) (n : ℕ) (α : ι →₀ ℕ) : w.v (coeff α (binomial i n c)) ≤ 1 := by
  classical
  rw [binomial, map_sub, coeff_X_pow, coeff_C]
  refine (PktWorld.ultra_sub _ _).trans (max_le ?_ ?_)
  · split_ifs <;> simp
  · split_ifs <;> [exact hc; simp]

lemma coeff_binomial_mem {ι : Type*} {K : Amb} {c : ℂ} (hc : c ∈ K)
    (i : ι) (n : ℕ) (α : ι →₀ ℕ) : coeff α (binomial i n c) ∈ K := by
  classical
  rw [binomial, map_sub, coeff_X_pow, coeff_C]
  apply K.sub_mem <;> split_ifs <;> simp [hc]

/-! ### Ordered word parametrization of sections (`Mark.Columns`) -/

abbrev Row (X : SAV.AV) (L : ℕ) := (Fin L → X.ι) → ℂ

lemma word_mem (X : SAV.AV) (L : ℕ) (d : Fin L → X.ι) : (∏ i, X.toPV.var (d i)) ∈ X.toPV.forms L := by
  classical
  have aux (s : Finset (Fin L)) : (∏ i ∈ s, X.toPV.var (d i)) ∈ X.toPV.forms s.card := by
    induction s using Finset.induction_on with
    | empty => simpa using SAV.PV.one_mem X.toPV
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, add_comm]
      exact SAV.PV.mul_mem X.toPV (SAV.PV.var_mem X.toPV _) ih
  simpa using aux Finset.univ

def rowForm (X : SAV.AV) (L : ℕ) : Row X L →ₗ[ℂ] X.toPV.forms L where
  toFun a := ⟨∑ d, a d • (∏ i, X.toPV.var (d i)),
    (X.toPV.forms L).sum_mem fun d _ => (X.toPV.forms L).smul_mem _ (word_mem X L d)⟩
  map_add' a b := Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
  map_smul' c a := Subtype.ext (by simp [smul_smul, Finset.smul_sum])

lemma rowForm_apply (X : SAV.AV) (L : ℕ) (a : Row X L) (x : X.pts) :
    (rowForm X L a).val x = ∑ d, a d * ∏ i, X.coord x (d i) := by
  simp [rowForm, Finset.prod_apply]

lemma rowForm_act (X : SAV.AV) (L : ℕ) {g : AutC} (hg : X.toPV.Stable g) (a : Row X L) (x : X.pts) :
    (rowForm X L (g ∘ a)).val (X.toPV.act g x) = g ((rowForm X L a).val x) := by
  simp [rowForm_apply, hg.coord_act]

lemma rowForm_cov {X : SAV.AV} {L : ℕ} {K : Amb} (h : X.Defined K) {a : Row X L}
    (ha : ∀ g, Fixes g K → g ∘ a = a) : Covariant X.toPV.act K (rowForm X L a).val := by
  intro g hg x
  simpa only [ha g hg] using rowForm_act X L (h hg).toStable a x

lemma rowForm_word (X : SAV.AV) (L : ℕ) (x : X.pts) : ∃ a, (rowForm X L a).val x ≠ 0 := by
  classical
  obtain ⟨i, hi, -⟩ := X.normalized x
  refine ⟨Pi.single (fun _ => i) 1, ?_⟩
  simp [rowForm_apply, Pi.single_apply, hi]

lemma rowForm_ev {X : SAV.AV} {L : ℕ} {w : World} {f : MvPolynomial X.ι ℂ}
    (hf : f.IsHomogeneous L) (hc : ∀ d, w.v (f.coeff d) ≤ 1) :
    ∃ a, (∀ i, w.v (a i) ≤ 1) ∧ (rowForm X L a).val = X.toPV.ev f := by
  letI := X.fin
  obtain ⟨a, ha, rfl⟩ := exists_words (fun c => w.v c ≤ 1) (by simp) hf hc
  refine ⟨a, ha, ?_⟩
  funext x
  simp [rowForm_apply, Finset.prod_apply, PVH.ev_X]

lemma rowForm_fee {X : SAV.AV} {L : ℕ} [X.Standard] [X.Algebraic] [SAV.MetricKit]
    {w : World} [Ultra w.v] (hs : X.slack.toFun w = 1) {a : Row X L}
    (ha : ∀ i, w.v (a i) ≤ 1) (x : X.pts) : fee X 1 L w (rowForm X L a).val x ≤ 1 := by
  letI := X.add
  change w.v ((rowForm X L a).val x) * X.weight w ((1 : ℕ) • x) ^ L ≤ 1
  rw [one_smul, rowForm_apply, PktWorld.weight_eq X hs x, inv_pow, ← div_eq_mul_inv,
      div_le_one (pow_pos (PktWorld.size_pos X.toPV w x) _)]
  simpa only [PktWorld.loss_ultra, one_mul] using
    PktWorld.v_sum w Finset.univ (fun d => a d * ∏ i, X.coord x (d i))
      (pow_nonneg (PktWorld.size_pos X.toPV w x).le L) fun d _ => by
        rw [map_mul]
        refine (mul_le_of_le_one_left (w.v.nonneg _) (ha d)).trans ?_
        rw [map_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ => w.v.nonneg _)
          (fun i _ => PktWorld.le_size X.toPV w x (d i))).trans (by simp)

lemma fee_add_le {X : SAV.AV} [X.Standard] [X.Algebraic] [SAV.MetricKit]
    (n l : ℕ) {p : Nat.Primes} (e : Pad p) (f g : X.pts → ℂ) (x : X.pts) :
    fee X n l (.fin e) (f + g) x ≤ max (fee X n l (.fin e) f x) (fee X n l (.fin e) g x) := by
  change (World.fin e).v (f x + g x) * meter X n l (.fin e) x ≤ _
  have hm : 0 ≤ meter X n l (.fin e) x := pow_nonneg (PktWorld.weight_pos X (.fin e) _).le _
  calc (World.fin e).v (f x + g x) * meter X n l (.fin e) x
      ≤ max ((World.fin e).v (f x)) ((World.fin e).v (g x)) * meter X n l (.fin e) x :=
          mul_le_mul_of_nonneg_right (PktWorld.ultra_add _ _) hm
    _ = max ((World.fin e).v (f x) * meter X n l (.fin e) x)
            ((World.fin e).v (g x) * meter X n l (.fin e) x) := max_mul_of_nonneg _ _ hm

end MarkLin
end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
