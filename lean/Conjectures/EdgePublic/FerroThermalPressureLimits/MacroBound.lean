import Mathlib
import Conjectures.EdgePublic.FerroThermalTraceUniformBound.ClebschGordan
import Conjectures.EdgePublic.FerroThermalTraceUniformBound.DyadicBound
import Conjectures.EdgePublic.FerroThermalPressureLimits.SpinDict
import Conjectures.EdgePublic.FerroThermalPressureLimits.LowerBoundGlobal

namespace Conjectures.EdgePublic.FerroThermalPressureLimits

open scoped Classical BigOperators
open Conjectures.EdgePublic.FerroThermalTraceUniformBound

/-! ### Part 5: Highest-Weight Spin-Chain ONB & Macro-Tree Splitting Bound -/

/-- Given any orthonormal basis of `EuclideanSpace ℝ (B → Bool)` organized into `SpinChain`s,
the top (`k = 0`) vectors form an orthonormal basis of `hwAllSub B = ker (sPlus B)`. -/
noncomputable def hwAllSubONB {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (B : Finset α) (m : ι → ℕ) (chains : ∀ i : ι, SpinChain B (m i))
    (horth : ∀ (i₁ i₂ : ι) (k₁ : Fin (m i₁ + 1)) (k₂ : Fin (m i₂ + 1)),
      dotProduct ((chains i₁).vec k₁) ((chains i₂).vec k₂) =
        if (⟨i₁, k₁⟩ : Σ i, Fin (m i + 1)) = ⟨i₂, k₂⟩ then 1 else 0)
    (hcard : Fintype.card (Σ i : ι, Fin (m i + 1)) = Fintype.card (B → Bool)) :
    OrthonormalBasis ι ℝ (hwAllSub B) := by
  let b_full : OrthonormalBasis (Σ i : ι, Fin (m i + 1)) ℝ (EuclideanSpace ℝ (B → Bool)) :=
    mkONB (fun p => WithLp.toLp 2 ((chains p.1).vec p.2))
      (by
        rw [orthonormal_iff_ite]; intro p₁ p₂
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simpa [star_trivial, dotProduct_comm] using horth p₁.1 p₂.1 p₁.2 p₂.2)
      (by rw [hcard, finrank_euclideanSpace])
  let u : ι → hwAllSub B := fun i =>
    ⟨WithLp.toLp 2 ((chains i).vec 0), (chains i).sPlus_zero⟩
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro i₁ i₂
    change inner ℝ (WithLp.toLp 2 ((chains i₁).vec 0)) (WithLp.toLp 2 ((chains i₂).vec 0)) = _
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct_comm]
    have h := horth i₁ i₂ 0 0
    by_cases heq : i₁ = i₂
    · subst heq; simpa using h
    · rw [ite_eq_right (fun hs => heq (congr_arg Sigma.fst hs))] at h
      simpa [heq] using h
  refine OrthonormalBasis.mk hu_orth ?_
  intro ⟨v, hv⟩ _
  have hv_exp : v = ∑ p : Σ i : ι, Fin (m i + 1), inner ℝ (b_full p) v • b_full p :=
    (b_full.sum_repr' v).symm
  have hkill : ∀ (i : ι) (k : Fin (m i + 1)), k.val ≠ 0 → inner ℝ (b_full ⟨i, k⟩) v = 0 := by
    intro i k hk
    rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨r, hr⟩
    have hr1 : r + 1 ≤ m i := by have := k.isLt; omega
    have hkeq : k = ⟨r + 1, by omega⟩ := Fin.ext hr
    have hsm : (chains i).vec k =
        (Real.sqrt (((r + 1) * (m i - r) : ℕ) : ℝ))⁻¹ • sMinus B ((chains i).vec ⟨r, by omega⟩) := by
      have h1 := (chains i).sMinus_lt r (by omega)
      have h2 : (chains i).vec ⟨r + 1, by omega⟩ =
          (Real.sqrt (((r + 1) * (m i - r) : ℕ) : ℝ))⁻¹ • sMinus B ((chains i).vec ⟨r, by omega⟩) := by
        rw [h1, smul_smul,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos r) (by omega)))).ne',
          one_smul]
      rwa [← hkeq] at h2
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, b_full, mkONB_apply]
    rw [hsm, dotProduct_smul, smul_eq_mul, dotProduct_comm v.ofLp, ← dotProduct_sPlus_eq_sMinus, hv, dotProduct_zero, mul_zero]
  have hv_eq : (⟨v, hv⟩ : hwAllSub B) = ∑ i : ι, inner ℝ (b_full ⟨i, 0⟩) v • u i := by
    apply Subtype.ext
    change v = (∑ i : ι, inner ℝ (b_full ⟨i, 0⟩) v • u i).1
    conv_lhs => rw [hv_exp]
    rw [Fintype.sum_sigma]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (0 : Fin (m i + 1))]
    · simp only [b_full, mkONB_apply, u]
    · intro k _ hk0; rw [hkill i k (fun h => hk0 (Fin.ext h)), zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hv_eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Binary tree of nonempty disjoint boxes whose leaves are boxes `B_i`. -/
inductive BoxTree (α : Type*) : Type _
  | leaf (B : Finset α) (hB : B.Nonempty) : BoxTree α
  | node (L R : BoxTree α) : BoxTree α

namespace BoxTree

def leaves {α : Type*} [DecidableEq α] : BoxTree α → Finset α
  | .leaf B _ => B
  | .node L R => L.leaves ∪ R.leaves

lemma leaves_nonempty {α : Type*} [DecidableEq α] : ∀ T : BoxTree α, T.leaves.Nonempty
  | .leaf _ hB => hB
  | .node L _ => (leaves_nonempty L).mono Finset.subset_union_left

def Valid {α : Type*} [DecidableEq α] : BoxTree α → Prop
  | .leaf _ _ => True
  | .node L R => L.Valid ∧ R.Valid ∧ Disjoint L.leaves R.leaves

/-- Product of leaf highest-weight traces `∏_{leaf B ∈ T} F_B(0, s)`. -/
noncomputable def leafFProd {α : Type*} [DecidableEq α]
    (E_box : (B : Finset α) → Finset (B × B)) (s : ℝ) : BoxTree α → ℝ
  | .leaf B _ =>
    ∑ p ∈ Finset.range (B.card / 2 + 1),
      subTrace (graphHB B (E_box B)) (graphHB_isHermitian B (E_box B))
        (hwSub B p) (fun _ => graphHB_preserves_hwSub B (E_box B) p) s
  | .node L R => leafFProd E_box s L * leafFProd E_box s R

/-- Product of geometric series bounds over all internal merge nodes of `T`. -/
noncomputable def geomProd {α : Type*} (w : BoxTree α → ℝ) : BoxTree α → ℝ
  | .leaf _ _ => 1
  | .node L R => geomProd w L * geomProd w R * (1 / (1 - Real.exp (-w (.node L R))))

lemma geomProd_pos {α : Type*} (w : BoxTree α → ℝ) (hw : ∀ S, 0 < w S) :
    ∀ T : BoxTree α, 0 < geomProd w T
  | .leaf _ _ => by simp [geomProd]
  | .node L R => by
    simp only [geomProd]
    have h1 : Real.exp (-w (.node L R)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hw _))
    exact mul_pos (mul_pos (geomProd_pos w hw L) (geomProd_pos w hw R)) (div_pos one_pos (by linarith))

end BoxTree

private lemma card_hw_sum_eq_pow {α : Type*} [DecidableEq α] (B : Finset α) (E_B : Finset (B × B)) :
    ∑ p ∈ Finset.range (B.card / 2 + 1), Module.finrank ℝ (hwSub B p) * (B.card - 2 * p + 1) =
      2 ^ B.card := by
  have hsec_dim : ∀ q ≤ B.card, Module.finrank ℝ (secSub B q) = B.card.choose q := fun q _ => by
    let S_q := Finset.univ.filter fun η : B → Bool => downCount B η = q
    let v_q : S_q → secSub B q := fun η => ⟨singleVec η.1, fun ζ hζ => by
      have hne : ζ ≠ η.1 := fun h => hζ (h ▸ (Finset.mem_filter.mp η.2).2)
      simp [singleVec_apply, hne]⟩
    have hv_orth : Orthonormal ℝ v_q := by
      rw [orthonormal_iff_ite]; intro η₁ η₂
      change inner ℝ (singleVec η₁.1) (singleVec η₂.1) = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      by_cases hη : η₁ = η₂
      · subst hη; simp [singleVec_apply]
      · simp [singleVec_apply, hη]
    have hbasis : OrthonormalBasis S_q ℝ (secSub B q) := OrthonormalBasis.mk hv_orth (by
      intro ⟨w, hw⟩ _
      have heq : (⟨w, hw⟩ : secSub B q) = ∑ η : S_q, w.ofLp η.1 • v_q η := by
        apply Subtype.ext; ext ζ
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum, WithLp.ofLp_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v_q, singleVec_apply]
        by_cases hζ : downCount B ζ = q
        · rw [Finset.sum_eq_single ⟨ζ, Finset.mem_filter.mpr ⟨Finset.mem_univ ζ, hζ⟩⟩]
          · simp
          · intro η _ hne; have : ζ ≠ η.1 := fun h => hne (Subtype.ext h.symm); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [hw ζ hζ]; symm; refine Finset.sum_eq_zero fun η _ => ?_
          have : ζ ≠ η.1 := fun h => hζ (h ▸ (Finset.mem_filter.mp η.2).2); simp [this]
      rw [heq]; exact Submodule.sum_mem _ fun η _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨η, rfl⟩))
    rw [Module.finrank_eq_card_basis hbasis.toBasis, Fintype.card_coe]
    let e_ch : S_q ≃ (Finset.univ : Finset B).powersetCard q :=
      { toFun := fun η => ⟨Finset.univ.filter fun x : B => η.1 x = false,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp η.2).2⟩⟩
        invFun := fun s => ⟨fun x => !decide (x ∈ s.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have : (Finset.univ.filter fun x : B => (!decide (x ∈ s.1)) = false) = s.1 := by ext x; simp
          unfold downCount; rw [this]; exact (Finset.mem_powersetCard.mp s.2).2⟩⟩
        left_inv := fun η => Subtype.ext (funext fun x => by cases h : η.1 x <;> simp [h])
        right_inv := fun s => Subtype.ext (by ext x; simp) }
    rw [← Fintype.card_coe, Fintype.card_congr e_ch, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_coe]
  have htr0 : ∀ (U : Submodule ℝ (EuclideanSpace ℝ (B → Bool)))
      (hinv : ∀ v ∈ U, WithLp.toLp 2 ((graphHB B E_B).mulVec v.ofLp) ∈ U),
      subTrace (graphHB B E_B) (graphHB_isHermitian B E_B) U hinv 0 = (Module.finrank ℝ U : ℝ) := by
    intro U hinv; simp [subTrace]
  have hdim_hw : ∀ p ≤ B.card / 2, Module.finrank ℝ (hwSub B p) =
      B.card.choose p - (if p = 0 then 0 else B.card.choose (p - 1)) := by
    intro p hp
    have hsub_eq := subTrace_secSub_eq_sum_hwSub B E_B (show p ≤ B.card by omega) 0
    rw [htr0] at hsub_eq; simp_rw [htr0] at hsub_eq
    have hrec : (Module.finrank ℝ (secSub B p) : ℝ) =
        (Module.finrank ℝ (hwSub B p) : ℝ) + (if p = 0 then 0 else (Module.finrank ℝ (secSub B (p - 1)) : ℝ)) := by
      cases p with
      | zero => simp at hsub_eq ⊢; exact hsub_eq
      | succ r =>
        have hsub_r := subTrace_secSub_eq_sum_hwSub B E_B (show r ≤ B.card by omega) 0
        simp_rw [htr0] at hsub_r
        have hm1 : min (r + 1) (B.card - (r + 1)) = r + 1 := min_eq_left (by omega)
        have hm2 : min r (B.card - r) = r := min_eq_left (by omega)
        rw [hm1, Finset.sum_range_succ] at hsub_eq
        rw [hm2] at hsub_r
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [show r + 1 - 1 = r by omega]; linarith
    rw [hsec_dim p (by omega)] at hrec
    cases p with
    | zero => simp at hrec ⊢; exact_mod_cast hrec.symm
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrec ⊢
      rw [show r + 1 - 1 = r by omega, hsec_dim r (by omega)] at hrec
      have hle : B.card.choose r ≤ B.card.choose (r + 1) := by
        exact_mod_cast (show (B.card.choose r : ℝ) ≤ (B.card.choose (r + 1) : ℝ) by
          linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (hwSub B (r + 1)))])
      have : (Module.finrank ℝ (hwSub B (r + 1)) : ℝ) = ((B.card.choose (r + 1) - B.card.choose r : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle]; linarith
      exact_mod_cast this
  have hgen : ∀ n : ℕ, n ≤ B.card / 2 →
      ∑ p ∈ Finset.range (n + 1), (B.card.choose p - (if p = 0 then 0 else B.card.choose (p - 1))) * (B.card - 2 * p + 1) =
      2 * (∑ p ∈ Finset.range n, B.card.choose p) + B.card.choose n * (B.card - 2 * n + 1) := by
    intro n hn; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ (n := n)]
      have hle : B.card.choose n ≤ B.card.choose (n + 1) :=
        Nat.choose_le_succ_of_lt_half_left (r := n) (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      zify [hle, show 2 * n ≤ B.card by omega, show 2 * (n + 1) ≤ B.card by omega]; ring
  rw [Finset.sum_congr rfl fun p hp => by rw [hdim_hw p (by have := Finset.mem_range.mp hp; omega)],
      hgen (B.card / 2) le_rfl]
  have hhalf : ∑ p ∈ Finset.range (B.card + 1), B.card.choose p =
      2 * (∑ p ∈ Finset.range (B.card / 2), B.card.choose p) +
      B.card.choose (B.card / 2) * (B.card - 2 * (B.card / 2) + 1) := by
    rcases Nat.even_or_odd B.card with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hr2 : B.card / 2 = r := by omega
      rw [hr2, show B.card - 2 * r + 1 = 1 by omega, mul_one,
        show B.card + 1 = r + 1 + r by omega, Finset.sum_range_add, Finset.sum_range_succ]
      have htail : ∑ x ∈ Finset.range r, B.card.choose (r + 1 + x) = ∑ x ∈ Finset.range r, B.card.choose x := by
        rw [← Finset.sum_range_reflect (fun x => B.card.choose x) r]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' := Finset.mem_range.mp hx
        rw [← Nat.choose_symm (show r - 1 - x ≤ B.card by omega)]; congr 1; omega
      rw [htail]; ring
    · have hr2 : B.card / 2 = r := by omega
      rw [hr2, show B.card - 2 * r + 1 = 2 by omega,
        show B.card + 1 = (r + 1) + (r + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ]
      have htail : ∑ x ∈ Finset.range (r + 1), B.card.choose (r + 1 + x) = ∑ x ∈ Finset.range (r + 1), B.card.choose x := by
        rw [← Finset.sum_range_reflect (fun x => B.card.choose x) (r + 1)]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' := Finset.mem_range.mp hx
        rw [← Nat.choose_symm (show r + 1 - 1 - x ≤ B.card by omega)]; congr 1; omega
      rw [htail, Finset.sum_range_succ]; ring
  rw [← hhalf, Nat.sum_range_choose]

/-- Subspace Hamiltonian on `B` acting on a subset `S ⊆ B`. -/
noncomputable def liftMatOp {α : Type*} [DecidableEq α] {S B : Finset α} (hSB : S ⊆ B)
    (M : Matrix (S → Bool) (S → Bool) ℝ) (f : (B → Bool) → ℝ) : (B → Bool) → ℝ :=
  fun η => M.mulVec (fun θ => f (fun x => if hx : x.1 ∈ S then θ ⟨x.1, hx⟩ else η x)) (fun x => η ⟨x.1, hSB x.2⟩)

lemma liftMatOp_add {α : Type*} [DecidableEq α] {S B : Finset α} (hSB : S ⊆ B)
    (M : Matrix (S → Bool) (S → Bool) ℝ) (f g : (B → Bool) → ℝ) :
    liftMatOp hSB M (f + g) = liftMatOp hSB M f + liftMatOp hSB M g := by
  ext η; simp only [liftMatOp, Pi.add_apply]
  change M.mulVec ((fun θ => f (fun x => if hx : x.1 ∈ S then θ ⟨x.1, hx⟩ else η x)) +
      (fun θ => g (fun x => if hx : x.1 ∈ S then θ ⟨x.1, hx⟩ else η x))) _ = _
  rw [Matrix.mulVec_add]; rfl

lemma liftMatOp_smul {α : Type*} [DecidableEq α] {S B : Finset α} (hSB : S ⊆ B)
    (M : Matrix (S → Bool) (S → Bool) ℝ) (r : ℝ) (f : (B → Bool) → ℝ) :
    liftMatOp hSB M (r • f) = r • liftMatOp hSB M f := by
  ext η; simp only [liftMatOp, Pi.smul_apply, smul_eq_mul]
  change M.mulVec (r • fun θ => f (fun x => if hx : x.1 ∈ S then θ ⟨x.1, hx⟩ else η x)) _ = _
  rw [Matrix.mulVec_smul]; rfl

lemma liftMatOp_tensVec_left {α : Type*} [DecidableEq α] {S B₁ B₂ : Finset α}
    (hdisj : Disjoint B₁ B₂) (hSB₁ : S ⊆ B₁) (M : Matrix (S → Bool) (S → Bool) ℝ)
    (u : (B₁ → Bool) → ℝ) (w : (B₂ → Bool) → ℝ) :
    liftMatOp (hSB₁.trans Finset.subset_union_left) M (tensVec u w) =
      tensVec (liftMatOp hSB₁ M u) w := by
  ext η; simp only [liftMatOp, tensVec, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have hw_eq : (fun x : B₂ => if hx : x.1 ∈ S then θ ⟨x.1, hx⟩ else η ⟨x.1, Finset.mem_union_right B₁ x.2⟩) =
      (fun x : B₂ => η ⟨x.1, Finset.mem_union_right B₁ x.2⟩) := funext fun x =>
    dite_eq_right fun hx => Finset.disjoint_left.mp hdisj (hSB₁ hx) x.2
  rw [hw_eq]; ring

lemma liftMatOp_tensVec_right {α : Type*} [DecidableEq α] {S B₁ B₂ : Finset α}
    (hdisj : Disjoint B₁ B₂) (hSB₂ : S ⊆ B₂) (M : Matrix (S → Bool) (S → Bool) ℝ)
    (u : (B₁ → Bool) → ℝ) (w : (B₂ → Bool) → ℝ) :
    liftMatOp (hSB₂.trans Finset.subset_union_right) M (tensVec u w) =
      tensVec u (liftMatOp hSB₂ M w) := by
  ext η; simp only [liftMatOp, tensVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have hu_eq : (fun x : B₁ => if hx : x.1 ∈ S then θ ⟨x.1, hx⟩ else η ⟨x.1, Finset.mem_union_left B₂ x.2⟩) =
      (fun x : B₁ => η ⟨x.1, Finset.mem_union_left B₂ x.2⟩) := funext fun x =>
    dite_eq_right fun hx => Finset.disjoint_right.mp hdisj (hSB₂ hx) x.2
  rw [hu_eq]; ring

lemma liftMatOp_edgeHB_quad {α : Type*} [DecidableEq α] {S B : Finset α} (hSB : S ⊆ B)
    (x y : S) (f : (B → Bool) → ℝ) :
    dotProduct f (liftMatOp hSB (edgeHB S x y) f) =
      dotProduct f ((edgeHB B ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩).mulVec f) := by
  have hact : liftMatOp hSB (edgeHB S x y) f = (edgeHB B ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩).mulVec f := by
    ext η
    have hstep : ∀ {T : Finset α} (a b : T) (g : (T → Bool) → ℝ) (ζ : T → Bool),
        (edgeHB T a b).mulVec g ζ = (1 / 2 : ℝ) * (g ζ - g (ζ ∘ Equiv.swap a b)) := fun a b g ζ => by
      dsimp only [edgeHB]
      rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      congr 2; simp only [Matrix.mulVec, dotProduct, permMatB, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single (ζ ∘ Equiv.swap a b)]
      · have hinv : ζ = (ζ ∘ ⇑(Equiv.swap a b)) ∘ ⇑(Equiv.swap a b) := funext fun z => by simp [Function.comp]
        rw [ite_eq_left hinv]
      · intro i _ hne; rw [ite_eq_right]; intro he; apply hne
        rw [he]; funext z; simp [Function.comp]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [liftMatOp]
    rw [hstep x y, hstep ⟨x.1, hSB x.2⟩ ⟨y.1, hSB y.2⟩]
    congr 1; congr 1
    · apply congr_arg f; ext z; by_cases hz : z.1 ∈ S <;> simp [hz]
    · apply congr_arg f; ext z
      by_cases hz : z.1 ∈ S
      · simp only [dite_eq_left hz, Function.comp, Equiv.swap_apply_def]
        by_cases h1 : z.1 = x.1
        · have hx'' : z = ⟨x.1, hSB x.2⟩ := Subtype.ext h1
          simp [hx'']
        · by_cases h2 : z.1 = y.1
          · have hy'' : z = ⟨y.1, hSB y.2⟩ := Subtype.ext h2
            simp only [hy'']
            by_cases hyx : y = x
            · subst hyx; simp
            · have hxy : (⟨y.1, hSB y.2⟩ : B) ≠ ⟨x.1, hSB x.2⟩ := fun h =>
                hyx (Subtype.ext (congr_arg (fun u : B => u.1) h))
              simp [hyx, hxy]
          · have h1' : (⟨z.1, hz⟩ : S) ≠ x := fun h => h1 (congr_arg Subtype.val h)
            have h2' : (⟨z.1, hz⟩ : S) ≠ y := fun h => h2 (congr_arg Subtype.val h)
            have h1'' : z ≠ ⟨x.1, hSB x.2⟩ := fun h => h1 (congr_arg Subtype.val h)
            have h2'' : z ≠ ⟨y.1, hSB y.2⟩ := fun h => h2 (congr_arg Subtype.val h)
            simp [h1', h2', h1'', h2'']
      · simp only [dite_eq_right hz, Function.comp, Equiv.swap_apply_def]
        have h1 : z ≠ ⟨x.1, hSB x.2⟩ := fun h => hz (h ▸ x.2)
        have h2 : z ≠ ⟨y.1, hSB y.2⟩ := fun h => hz (h ▸ y.2)
        simp [h1, h2]
  rw [hact]

lemma liftMatOp_graphHB_quad {α : Type*} [DecidableEq α] {S B : Finset α} (hSB : S ⊆ B)
    (E : Finset (S × S)) (f : (B → Bool) → ℝ) :
    dotProduct f (liftMatOp hSB (graphHB S E) f) =
      ∑ e ∈ E, dotProduct f ((edgeHB B ⟨e.1.1, hSB e.1.2⟩ ⟨e.2.1, hSB e.2.2⟩).mulVec f) := by
  have hsum : ∀ (s : Finset (S × S)),
      liftMatOp hSB (∑ e ∈ s, edgeHB S e.1 e.2) f = ∑ e ∈ s, liftMatOp hSB (edgeHB S e.1 e.2) f := by
    intro s; induction s using Finset.cons_induction with
    | empty => ext η; simp [liftMatOp]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]; ext η; simp [liftMatOp, Matrix.add_mulVec]
  rw [graphHB, hsum, dotProduct_sum]
  exact Finset.sum_congr rfl fun e _ => liftMatOp_edgeHB_quad hSB e.1 e.2 f

noncomputable def blkLocalH {α : Type*} [DecidableEq α]
    (E_box : (B : Finset α) → Finset (B × B)) :
    (T : BoxTree α) → {B : Finset α} → (T.leaves ⊆ B) → ((B → Bool) → ℝ) → ((B → Bool) → ℝ)
  | .leaf S _, _, hB, f => liftMatOp hB (graphHB S (E_box S)) f
  | .node L R, _, hB, f =>
    blkLocalH E_box L (Finset.subset_union_left.trans hB) f +
    blkLocalH E_box R (Finset.subset_union_right.trans hB) f

lemma blkLocalH_add {α : Type*} [DecidableEq α] (E_box : (B : Finset α) → Finset (B × B)) :
    ∀ (T : BoxTree α) {B : Finset α} (hB : T.leaves ⊆ B) (f g : (B → Bool) → ℝ),
      blkLocalH E_box T hB (f + g) = blkLocalH E_box T hB f + blkLocalH E_box T hB g
  | .leaf _ _, _, hB, f, g => liftMatOp_add hB _ f g
  | .node L R, _, hB, f, g => by
    simp only [blkLocalH, blkLocalH_add E_box L, blkLocalH_add E_box R]; abel

lemma blkLocalH_smul {α : Type*} [DecidableEq α] (E_box : (B : Finset α) → Finset (B × B)) :
    ∀ (T : BoxTree α) {B : Finset α} (hB : T.leaves ⊆ B) (r : ℝ) (f : (B → Bool) → ℝ),
      blkLocalH E_box T hB (r • f) = r • blkLocalH E_box T hB f
  | .leaf _ _, _, hB, r, f => liftMatOp_smul hB _ r f
  | .node L R, _, hB, r, f => by
    simp only [blkLocalH, blkLocalH_smul E_box L, blkLocalH_smul E_box R, smul_add]

lemma blkLocalH_tensVec_left {α : Type*} [DecidableEq α] (E_box : (B : Finset α) → Finset (B × B)) :
    ∀ (T : BoxTree α) {B₁ B₂ : Finset α} (hdisj : Disjoint B₁ B₂) (hT : T.leaves ⊆ B₁)
      (u : (B₁ → Bool) → ℝ) (w : (B₂ → Bool) → ℝ),
      blkLocalH E_box T (hT.trans Finset.subset_union_left) (tensVec u w) =
        tensVec (blkLocalH E_box T hT u) w
  | .leaf _ _, _, _, hdisj, hT, u, w => liftMatOp_tensVec_left hdisj hT _ u w
  | .node L R, _, _, hdisj, hT, u, w => by
    simp only [blkLocalH, blkLocalH_tensVec_left E_box L hdisj (Finset.subset_union_left.trans hT),
      blkLocalH_tensVec_left E_box R hdisj (Finset.subset_union_right.trans hT)]
    ext η; simp [tensVec, add_mul]

lemma blkLocalH_tensVec_right {α : Type*} [DecidableEq α] (E_box : (B : Finset α) → Finset (B × B)) :
    ∀ (T : BoxTree α) {B₁ B₂ : Finset α} (hdisj : Disjoint B₁ B₂) (hT : T.leaves ⊆ B₂)
      (u : (B₁ → Bool) → ℝ) (w : (B₂ → Bool) → ℝ),
      blkLocalH E_box T (hT.trans Finset.subset_union_right) (tensVec u w) =
        tensVec u (blkLocalH E_box T hT w)
  | .leaf _ _, _, _, hdisj, hT, u, w => liftMatOp_tensVec_right hdisj hT _ u w
  | .node L R, _, _, hdisj, hT, u, w => by
    simp only [blkLocalH, blkLocalH_tensVec_right E_box L hdisj (Finset.subset_union_left.trans hT),
      blkLocalH_tensVec_right E_box R hdisj (Finset.subset_union_right.trans hT)]
    ext η; simp [tensVec, mul_add]

noncomputable def blkWeightedCasimir {α : Type*} [DecidableEq α] (c : BoxTree α → ℝ) :
    (T : BoxTree α) → {B : Finset α} → (T.leaves ⊆ B) → ((B → Bool) → ℝ) → ((B → Bool) → ℝ)
  | .leaf _ _, _, _, _ => 0
  | .node L R, _, hB, f =>
    (c (.node L R) * (4 / ((L.leaves ∪ R.leaves).card : ℝ))) • casimirSub hB f +
    blkWeightedCasimir c L (Finset.subset_union_left.trans hB) f +
    blkWeightedCasimir c R (Finset.subset_union_right.trans hB) f

lemma blkWeightedCasimir_add {α : Type*} [DecidableEq α] (c : BoxTree α → ℝ) :
    ∀ (T : BoxTree α) {B : Finset α} (hB : T.leaves ⊆ B) (f g : (B → Bool) → ℝ),
      blkWeightedCasimir c T hB (f + g) = blkWeightedCasimir c T hB f + blkWeightedCasimir c T hB g
  | .leaf _ _, _, _, _, _ => by simp [blkWeightedCasimir]
  | .node L R, _, hB, f, g => by
    simp only [blkWeightedCasimir, casimirSub_add, smul_add,
      blkWeightedCasimir_add c L, blkWeightedCasimir_add c R]; abel

lemma blkWeightedCasimir_smul {α : Type*} [DecidableEq α] (c : BoxTree α → ℝ) :
    ∀ (T : BoxTree α) {B : Finset α} (hB : T.leaves ⊆ B) (r : ℝ) (f : (B → Bool) → ℝ),
      blkWeightedCasimir c T hB (r • f) = r • blkWeightedCasimir c T hB f
  | .leaf _ _, _, _, _, _ => by simp [blkWeightedCasimir]
  | .node L R, _, hB, r, f => by
    simp only [blkWeightedCasimir, casimirSub_smul, smul_add,
      blkWeightedCasimir_smul c L, blkWeightedCasimir_smul c R, smul_comm r]

lemma blkWeightedCasimir_tensVec_left {α : Type*} [DecidableEq α] (c : BoxTree α → ℝ) :
    ∀ (T : BoxTree α) {B₁ B₂ : Finset α} (hdisj : Disjoint B₁ B₂) (hT : T.leaves ⊆ B₁)
      (u : (B₁ → Bool) → ℝ) (w : (B₂ → Bool) → ℝ),
      blkWeightedCasimir c T (hT.trans Finset.subset_union_left) (tensVec u w) =
        tensVec (blkWeightedCasimir c T hT u) w
  | .leaf _ _, _, _, _, _, _, _ => by ext η; simp [blkWeightedCasimir, tensVec]
  | .node L R, _, _, hdisj, hT, u, w => by
    simp only [blkWeightedCasimir, casimirSub_tensVec_left hdisj hT,
      blkWeightedCasimir_tensVec_left c L hdisj (Finset.subset_union_left.trans hT),
      blkWeightedCasimir_tensVec_left c R hdisj (Finset.subset_union_right.trans hT)]
    ext η; simp [tensVec, add_mul, mul_assoc]

lemma blkWeightedCasimir_tensVec_right {α : Type*} [DecidableEq α] (c : BoxTree α → ℝ) :
    ∀ (T : BoxTree α) {B₁ B₂ : Finset α} (hdisj : Disjoint B₁ B₂) (hT : T.leaves ⊆ B₂)
      (u : (B₁ → Bool) → ℝ) (w : (B₂ → Bool) → ℝ),
      blkWeightedCasimir c T (hT.trans Finset.subset_union_right) (tensVec u w) =
        tensVec u (blkWeightedCasimir c T hT w)
  | .leaf _ _, _, _, _, _, _, _ => by ext η; simp [blkWeightedCasimir, tensVec]
  | .node L R, _, _, hdisj, hT, u, w => by
    simp only [blkWeightedCasimir, casimirSub_tensVec_right hdisj hT,
      blkWeightedCasimir_tensVec_right c L hdisj (Finset.subset_union_left.trans hT),
      blkWeightedCasimir_tensVec_right c R hdisj (Finset.subset_union_right.trans hT)]
    ext η; simp [tensVec, mul_add, mul_left_comm]

private lemma lin_on_cg {α : Type*} [DecidableEq α] {B₁ B₂ : Finset α}
    (hdisj : Disjoint B₁ B₂) {m₁ m₂ : ℕ} (C₁ : SpinChain B₁ m₁) (C₂ : SpinChain B₂ m₂)
    (d : ℕ) (hd : d ≤ min m₁ m₂)
    (L : (((B₁ ∪ B₂ : Finset α) → Bool) → ℝ) →ₗ[ℝ] (((B₁ ∪ B₂ : Finset α) → Bool) → ℝ))
    (μ : ℝ)
    (hgen : ∀ (a : Fin (m₁ + 1)) (b : Fin (m₂ + 1)),
      L (tensVec (C₁.vec a) (C₂.vec b)) = μ • tensVec (C₁.vec a) (C₂.vec b))
    (k : Fin (m₁ + m₂ - 2 * d + 1)) :
    L ((clebschGordanChain hdisj C₁ C₂ d hd).vec k) =
      μ • (clebschGordanChain hdisj C₁ C₂ d hd).vec k :=
  Submodule.span_induction (p := fun x _ => L x = μ • x)
    (by rintro _ ⟨⟨a, b⟩, rfl⟩; exact hgen a b)
    (by simp)
    (fun _ _ _ _ ih1 ih2 => by rw [map_add, ih1, ih2, smul_add])
    (fun r _ _ ih => by rw [map_smul, ih, smul_comm])
    (clebschGordanChain_mem_span hdisj C₁ C₂ d hd k)

lemma blkWeightedCasimir_node_eq {α : Type*} [DecidableEq α] (c : BoxTree α → ℝ)
    (L R : BoxTree α) {B : Finset α} (hB : (L.node R).leaves ⊆ B) (f : (B → Bool) → ℝ) :
    blkWeightedCasimir c (.node L R) hB f =
      (c (.node L R) * (4 / ((L.leaves ∪ R.leaves).card : ℝ))) •
        casimirSub (S := L.leaves ∪ R.leaves) (B := B) hB f +
      (blkWeightedCasimir c L (Finset.subset_union_left.trans hB) f +
       blkWeightedCasimir c R (Finset.subset_union_right.trans hB) f) := by
  rw [blkWeightedCasimir]; exact add_assoc (G := (B → Bool) → ℝ) _ _ _

private lemma blk_tree_leaf_step {α : Type*} [DecidableEq α]
    (E_box : (B : Finset α) → Finset (B × B))
    (w : BoxTree α → ℝ) (B : Finset α) (hB : B.Nonempty) :
    ∃ (N : ℕ) (m : Fin N → ℕ) (D : Fin N → ℕ) (_hDm : ∀ a, 2 * D a + m a = (BoxTree.leaf B hB : BoxTree α).leaves.card)
      (chain : ∀ a : Fin N, SpinChain (BoxTree.leaf B hB : BoxTree α).leaves (m a))
      (lam_loc lam_cas lam_def : Fin N → ℝ),
      (∀ (a₁ a₂ : Fin N) (k₁ : Fin (m a₁ + 1)) (k₂ : Fin (m a₂ + 1)),
        dotProduct ((chain a₁).vec k₁) ((chain a₂).vec k₂) =
          if (⟨a₁, k₁⟩ : Σ a, Fin (m a + 1)) = ⟨a₂, k₂⟩ then 1 else 0) ∧
      Fintype.card (Σ a : Fin N, Fin (m a + 1)) = Fintype.card ((BoxTree.leaf B hB : BoxTree α).leaves → Bool) ∧
      (∀ a, lam_def a ≤ lam_cas a) ∧
      (∀ (a : Fin N) (k : Fin (m a + 1)),
        blkLocalH E_box (.leaf B hB) (Finset.Subset.refl _) ((chain a).vec k) = lam_loc a • (chain a).vec k) ∧
      (∀ (a : Fin N) (k : Fin (m a + 1)),
        blkWeightedCasimir w (.leaf B hB) (Finset.Subset.refl _) ((chain a).vec k) = lam_cas a • (chain a).vec k) ∧
      (∀ s : ℝ, ∑ a : Fin N, Real.exp (-s * lam_loc a - lam_def a) ≤
        BoxTree.leafFProd E_box s (.leaf B hB) * BoxTree.geomProd w (.leaf B hB)) := by
    let idxType := Σ p : Fin (B.card / 2 + 1), Fin (Module.finrank ℝ (hwSub B p.val))
    let N := Fintype.card idxType
    let eIdx : Fin N ≃ idxType := (Fintype.equivFinOfCardEq rfl).symm
    let hTs (p : Fin (B.card / 2 + 1)) :=
      restrictMat_isSymmetric (graphHB_isHermitian B (E_box B)) (hwSub B p.val) (fun _ => graphHB_preserves_hwSub B (E_box B) p.val)
    let b (p : Fin (B.card / 2 + 1)) := (hTs p).eigenvectorBasis rfl
    let lam (p : Fin (B.card / 2 + 1)) := (hTs p).eigenvalues rfl
    let m : Fin N → ℕ := fun a => B.card - 2 * (eIdx a).1.val
    let D : Fin N → ℕ := fun a => (eIdx a).1.val
    have hDm : ∀ a, 2 * D a + m a = B.card := fun a => by
      have hp : (eIdx a).1.val ≤ B.card / 2 := Nat.le_of_lt_succ (eIdx a).1.isLt
      dsimp [D, m]; omega
    let ψ0 : ∀ a : Fin N, (B → Bool) → ℝ := fun a => (b (eIdx a).1 (eIdx a).2).1.ofLp
    have hnorm0 : ∀ a, dotProduct (ψ0 a) (ψ0 a) = 1 := fun a => by
      have h1 := (b (eIdx a).1).orthonormal.1 (eIdx a).2
      have h2 : inner ℝ (b (eIdx a).1 (eIdx a).2) (b (eIdx a).1 (eIdx a).2) = 1 := by
        rw [real_inner_self_eq_norm_sq, h1, one_pow]
      change inner ℝ (b (eIdx a).1 (eIdx a).2).1 (b (eIdx a).1 (eIdx a).2).1 = 1 at h2
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
      simpa [ψ0, star_trivial] using h2
    have hplus0 : ∀ a, sPlus B (ψ0 a) = 0 := fun a => (b (eIdx a).1 (eIdx a).2).2.2
    have hz0 : ∀ a, sZ B (ψ0 a) = ((m a : ℝ) / 2) • ψ0 a := fun a => by
      ext η; simp only [sZ, Pi.smul_apply, smul_eq_mul]
      by_cases hη : downCount B η = (eIdx a).1.val
      · have hdc : (Finset.univ.filter fun x : B => η x = false).card = (eIdx a).1.val := hη
        rw [hdc]; congr 1
        have hr : (B.card : ℝ) = 2 * ((eIdx a).1.val : ℝ) + (m a : ℝ) := by exact_mod_cast (hDm a).symm
        linarith
      · have h0 : ψ0 a η = 0 := (b (eIdx a).1 (eIdx a).2).2.1 η hη
        simp [h0]
    let chain : ∀ a : Fin N, SpinChain B (m a) := fun a => buildSpinChain (ψ0 a) (hnorm0 a) (hplus0 a) (hz0 a)
    have hH_eig : ∀ (a : Fin N) (k : Fin (m a + 1)),
        (graphHB B (E_box B)).mulVec ((chain a).vec k) = lam (eIdx a).1 (eIdx a).2 • (chain a).vec k := by
      intro a ⟨k, hk⟩
      induction k with
      | zero =>
        have h0 : (chain a).vec ⟨0, hk⟩ = ψ0 a := rfl
        rw [h0]
        exact congr_arg WithLp.ofLp (congr_arg Subtype.val ((hTs (eIdx a).1).apply_eigenvectorBasis rfl (eIdx a).2))
      | succ r ih =>
        have hpos : (0 : ℝ) < Real.sqrt (((r + 1) * (m a - r) : ℕ) : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos r) (by omega)))
        have hvec : (chain a).vec ⟨r + 1, hk⟩ =
            (Real.sqrt (((r + 1) * (m a - r) : ℕ) : ℝ))⁻¹ • sMinus B ((chain a).vec ⟨r, by omega⟩) := by
          rw [(chain a).sMinus_lt r (by omega), smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        rw [hvec, Matrix.mulVec_smul, ← graphHB_comm_sMinus, ih (by omega), sMinus_smul, smul_comm]
    have horth_top : ∀ a₁ a₂ : Fin N, dotProduct (ψ0 a₁) (ψ0 a₂) = if a₁ = a₂ then 1 else 0 := by
      intro a₁ a₂; by_cases heq : a₁ = a₂
      · subst heq; rw [ite_eq_left rfl]; exact hnorm0 a₁
      · rw [ite_eq_right heq]
        by_cases hp : (eIdx a₁).1 = (eIdx a₂).1
        · cases h1 : eIdx a₁ with | mk p₁ j₁ =>
          cases h2 : eIdx a₂ with | mk p₂ j₂ =>
          simp only [h1, h2] at hp; subst hp
          have hne_j : j₁ ≠ j₂ := fun hj => heq (eIdx.injective (by rw [h1, h2, hj]))
          have hinner := orthonormal_iff_ite.mp (b p₁).orthonormal j₁ j₂
          rw [ite_eq_right hne_j] at hinner
          change inner ℝ (b p₁ j₁).1 (b p₁ j₂).1 = 0 at hinner
          rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
          simp only [star_trivial] at hinner
          rw [dotProduct_comm] at hinner
          dsimp only [ψ0]; rw [h1, h2]; exact hinner
        · refine Finset.sum_eq_zero fun η _ => ?_
          by_cases hdc : downCount B η = (eIdx a₁).1.val
          · have h0 : ψ0 a₂ η = 0 := (b (eIdx a₂).1 (eIdx a₂).2).2.1 η (by rw [hdc]; exact fun h => hp (Fin.ext h))
            rw [h0, mul_zero]
          · have h0 : ψ0 a₁ η = 0 := (b (eIdx a₁).1 (eIdx a₁).2).2.1 η hdc
            rw [h0, zero_mul]
    have horth : ∀ (a₁ a₂ : Fin N) (k₁ : Fin (m a₁ + 1)) (k₂ : Fin (m a₂ + 1)),
        dotProduct ((chain a₁).vec k₁) ((chain a₂).vec k₂) =
          if (⟨a₁, k₁⟩ : Σ a, Fin (m a + 1)) = ⟨a₂, k₂⟩ then 1 else 0 := by
      intro a₁ a₂ k₁ k₂; by_cases ha : a₁ = a₂
      · subst ha; simpa [Sigma.mk.inj_iff] using (chain a₁).orth k₁ k₂
      · rw [ite_eq_right fun hs => ha (congr_arg Sigma.fst hs)]
        rcases k₁ with ⟨r₁, hr₁⟩; rcases k₂ with ⟨r₂, hr₂⟩
        induction r₁ generalizing r₂ with
        | zero =>
          cases r₂ with
          | zero => have h := horth_top a₁ a₂; rw [ite_eq_right ha] at h; exact h
          | succ r =>
            have hpos : (0 : ℝ) < Real.sqrt (((r + 1) * (m a₂ - r) : ℕ) : ℝ) :=
              Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos r) (by omega)))
            have hvec : (chain a₂).vec ⟨r + 1, hr₂⟩ =
                (Real.sqrt (((r + 1) * (m a₂ - r) : ℕ) : ℝ))⁻¹ • sMinus B ((chain a₂).vec ⟨r, by omega⟩) := by
              rw [(chain a₂).sMinus_lt r (by omega), smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
            rw [hvec, dotProduct_smul, smul_eq_mul, dotProduct_comm ((chain a₁).vec _), ← dotProduct_sPlus_eq_sMinus,
                show (⟨0, hr₁⟩ : Fin (m a₁ + 1)) = 0 from rfl, (chain a₁).sPlus_zero, dotProduct_zero, mul_zero]
        | succ r₁ ih =>
          have hpos₁ : (0 : ℝ) < Real.sqrt (((r₁ + 1) * (m a₁ - r₁) : ℕ) : ℝ) :=
            Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos r₁) (by omega)))
          have hvec₁ : (chain a₁).vec ⟨r₁ + 1, hr₁⟩ =
              (Real.sqrt (((r₁ + 1) * (m a₁ - r₁) : ℕ) : ℝ))⁻¹ • sMinus B ((chain a₁).vec ⟨r₁, by omega⟩) := by
            rw [(chain a₁).sMinus_lt r₁ (by omega), smul_smul, inv_mul_cancel₀ hpos₁.ne', one_smul]
          rw [hvec₁, smul_dotProduct, smul_eq_mul, ← dotProduct_sPlus_eq_sMinus]
          cases r₂ with
          | zero => rw [show (⟨0, hr₂⟩ : Fin (m a₂ + 1)) = 0 from rfl, (chain a₂).sPlus_zero, dotProduct_zero, mul_zero]
          | succ r₂ =>
            rw [(chain a₂).sPlus_succ r₂ (by omega), dotProduct_smul, smul_eq_mul, ih (by omega) r₂ (by omega), mul_zero, mul_zero]
    have hcard_eq : Fintype.card (Σ a : Fin N, Fin (m a + 1)) = Fintype.card (B → Bool) := by
      rw [Fintype.card_sigma]
      have hrew : ∑ a : Fin N, Fintype.card (Fin (m a + 1)) = ∑ a : Fin N, (B.card - 2 * (eIdx a).1.val + 1) :=
        Finset.sum_congr rfl fun _ _ => Fintype.card_fin _
      rw [hrew, Fintype.sum_equiv eIdx _ (fun q => B.card - 2 * q.1.val + 1) fun _ => rfl,
          Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun p => Module.finrank ℝ (hwSub B p) * (B.card - 2 * p + 1)),
          card_hw_sum_eq_pow B (E_box B), Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    refine ⟨N, m, D, hDm, chain, fun a => lam (eIdx a).1 (eIdx a).2, fun _ => 0, fun _ => 0,
      horth, hcard_eq, fun _ => le_rfl, ?_, ?_, ?_⟩
    · intro a k; ext η
      dsimp only [blkLocalH, BoxTree.leaves, liftMatOp]
      have heq : (fun θ : B → Bool => (chain a).vec k (fun x => if hx : x.1 ∈ B then θ ⟨x.1, hx⟩ else η x)) =
          (chain a).vec k := funext fun θ => congr_arg ((chain a).vec k) (funext fun x => by simp [x.2])
      rw [heq]; exact congr_fun (hH_eig a k) η
    · intro _ _; simp [blkWeightedCasimir]
    · intro s; simp only [sub_zero, BoxTree.leafFProd, BoxTree.geomProd, mul_one]
      rw [Fintype.sum_equiv eIdx _ (fun q => Real.exp (-s * lam q.1 q.2)) fun _ => rfl, Fintype.sum_sigma,
          Fin.sum_univ_eq_sum_range (fun p => ∑ j : Fin (Module.finrank ℝ (hwSub B p)),
            Real.exp (-s * (restrictMat_isSymmetric (graphHB_isHermitian B (E_box B)) (hwSub B p) (fun _ => graphHB_preserves_hwSub B (E_box B) p)).eigenvalues rfl j))]
      exact le_of_eq (Finset.sum_congr rfl fun p _ => by simp [subTrace])
private lemma blk_tree_node_step {α : Type*} [DecidableEq α]
    (E_box : (B : Finset α) → Finset (B × B))
    (w : BoxTree α → ℝ) (hw : ∀ S, 0 < w S)
    (L R : BoxTree α) (hdisj : Disjoint L.leaves R.leaves)
    (hL_ih : ∃ (N : ℕ) (m : Fin N → ℕ) (D : Fin N → ℕ) (_hDm : ∀ a, 2 * D a + m a = L.leaves.card)
      (chain : ∀ a : Fin N, SpinChain L.leaves (m a))
      (lam_loc lam_cas lam_def : Fin N → ℝ),
      (∀ (a₁ a₂ : Fin N) (k₁ : Fin (m a₁ + 1)) (k₂ : Fin (m a₂ + 1)),
        dotProduct ((chain a₁).vec k₁) ((chain a₂).vec k₂) =
          if (⟨a₁, k₁⟩ : Σ a, Fin (m a + 1)) = ⟨a₂, k₂⟩ then 1 else 0) ∧
      Fintype.card (Σ a : Fin N, Fin (m a + 1)) = Fintype.card (L.leaves → Bool) ∧
      (∀ a, lam_def a ≤ lam_cas a) ∧
      (∀ (a : Fin N) (k : Fin (m a + 1)),
        blkLocalH E_box L (Finset.Subset.refl _) ((chain a).vec k) = lam_loc a • (chain a).vec k) ∧
      (∀ (a : Fin N) (k : Fin (m a + 1)),
        blkWeightedCasimir w L (Finset.Subset.refl _) ((chain a).vec k) = lam_cas a • (chain a).vec k) ∧
      (∀ s : ℝ, ∑ a : Fin N, Real.exp (-s * lam_loc a - lam_def a) ≤
        BoxTree.leafFProd E_box s L * BoxTree.geomProd w L))
    (hR_ih : ∃ (N : ℕ) (m : Fin N → ℕ) (D : Fin N → ℕ) (_hDm : ∀ a, 2 * D a + m a = R.leaves.card)
      (chain : ∀ a : Fin N, SpinChain R.leaves (m a))
      (lam_loc lam_cas lam_def : Fin N → ℝ),
      (∀ (a₁ a₂ : Fin N) (k₁ : Fin (m a₁ + 1)) (k₂ : Fin (m a₂ + 1)),
        dotProduct ((chain a₁).vec k₁) ((chain a₂).vec k₂) =
          if (⟨a₁, k₁⟩ : Σ a, Fin (m a + 1)) = ⟨a₂, k₂⟩ then 1 else 0) ∧
      Fintype.card (Σ a : Fin N, Fin (m a + 1)) = Fintype.card (R.leaves → Bool) ∧
      (∀ a, lam_def a ≤ lam_cas a) ∧
      (∀ (a : Fin N) (k : Fin (m a + 1)),
        blkLocalH E_box R (Finset.Subset.refl _) ((chain a).vec k) = lam_loc a • (chain a).vec k) ∧
      (∀ (a : Fin N) (k : Fin (m a + 1)),
        blkWeightedCasimir w R (Finset.Subset.refl _) ((chain a).vec k) = lam_cas a • (chain a).vec k) ∧
      (∀ s : ℝ, ∑ a : Fin N, Real.exp (-s * lam_loc a - lam_def a) ≤
        BoxTree.leafFProd E_box s R * BoxTree.geomProd w R)) :
    ∃ (N : ℕ) (m : Fin N → ℕ) (D : Fin N → ℕ) (_hDm : ∀ a, 2 * D a + m a = (BoxTree.node L R).leaves.card)
      (chain : ∀ a : Fin N, SpinChain (BoxTree.node L R).leaves (m a))
      (lam_loc lam_cas lam_def : Fin N → ℝ),
      (∀ (a₁ a₂ : Fin N) (k₁ : Fin (m a₁ + 1)) (k₂ : Fin (m a₂ + 1)),
        dotProduct ((chain a₁).vec k₁) ((chain a₂).vec k₂) =
          if (⟨a₁, k₁⟩ : Σ a, Fin (m a + 1)) = ⟨a₂, k₂⟩ then 1 else 0) ∧
      Fintype.card (Σ a : Fin N, Fin (m a + 1)) = Fintype.card ((BoxTree.node L R).leaves → Bool) ∧
      (∀ a, lam_def a ≤ lam_cas a) ∧
      (∀ (a : Fin N) (k : Fin (m a + 1)),
        blkLocalH E_box (.node L R) (Finset.Subset.refl _) ((chain a).vec k) = lam_loc a • (chain a).vec k) ∧
      (∀ (a : Fin N) (k : Fin (m a + 1)),
        blkWeightedCasimir w (.node L R) (Finset.Subset.refl _) ((chain a).vec k) = lam_cas a • (chain a).vec k) ∧
      (∀ s : ℝ, ∑ a : Fin N, Real.exp (-s * lam_loc a - lam_def a) ≤
        BoxTree.leafFProd E_box s (.node L R) * BoxTree.geomProd w (.node L R)) := by
    obtain ⟨NL, mL, DL, hDmL, chainL, locL, casL, defL, orthL, cardL, hleL, hlocL, hcasL, hexpL⟩ := hL_ih
    obtain ⟨NR, mR, DR, hDmR, chainR, locR, casR, defR, orthR, cardR, hleR, hlocR, hcasR, hexpR⟩ := hR_ih
    let idxType := Σ p : Fin NL × Fin NR, Fin (min (mL p.1) (mR p.2) + 1)
    let N := Fintype.card idxType
    let eIdx : Fin N ≃ idxType := (Fintype.equivFinOfCardEq rfl).symm
    let m : Fin N → ℕ := fun a => mL (eIdx a).1.1 + mR (eIdx a).1.2 - 2 * (eIdx a).2.val
    let D : Fin N → ℕ := fun a => DL (eIdx a).1.1 + DR (eIdx a).1.2 + (eIdx a).2.val
    have hDm : ∀ a, 2 * D a + m a = (L.leaves ∪ R.leaves).card := fun a => by
      have hd : (eIdx a).2.val ≤ min (mL (eIdx a).1.1) (mR (eIdx a).1.2) := Nat.le_of_lt_succ (eIdx a).2.isLt
      have h1 := hDmL (eIdx a).1.1; have h2 := hDmR (eIdx a).1.2
      rw [Finset.card_union_of_disjoint hdisj]; dsimp [D, m]; omega
    let chain : ∀ a : Fin N, SpinChain (L.leaves ∪ R.leaves) (m a) := fun a =>
      clebschGordanChain hdisj (chainL (eIdx a).1.1) (chainR (eIdx a).1.2) (eIdx a).2.val (Nat.le_of_lt_succ (eIdx a).2.isLt)
    let n := (L.leaves ∪ R.leaves).card
    let lam_loc : Fin N → ℝ := fun a => locL (eIdx a).1.1 + locR (eIdx a).1.2
    let lam_cas : Fin N → ℝ := fun a =>
      w (.node L R) * (4 / (n : ℝ)) * ((1 / 2 : ℝ) * (D a : ℝ) * ((n : ℝ) + 1 - (D a : ℝ))) +
      casL (eIdx a).1.1 + casR (eIdx a).1.2
    let lam_def : Fin N → ℝ := fun a =>
      defL (eIdx a).1.1 + defR (eIdx a).1.2 + w (.node L R) * ((eIdx a).2.val : ℝ)
    have hle : ∀ a, lam_def a ≤ lam_cas a := fun a => by
      have h1 := hleL (eIdx a).1.1; have h2 := hleR (eIdx a).1.2
      have h2D : 2 * D a ≤ n := by have := hDm a; omega
      have hd_le_D : (eIdx a).2.val ≤ D a := by dsimp [D]; omega
      have hterm : w (.node L R) * ((eIdx a).2.val : ℝ) ≤
          w (.node L R) * (4 / (n : ℝ)) * ((1 / 2 : ℝ) * (D a : ℝ) * ((n : ℝ) + 1 - (D a : ℝ))) := by
        by_cases hn0 : n = 0
        · have hD0 : D a = 0 := by omega
          have hd0 : (eIdx a).2.val = 0 := by omega
          simp [hD0, hd0]
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have h2Dr : 2 * (D a : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2D
          have hmid : (D a : ℝ) ≤ (4 / (n : ℝ)) * ((1 / 2 : ℝ) * (D a : ℝ) * ((n : ℝ) + 1 - (D a : ℝ))) := by
            rw [show (4 / (n : ℝ)) * ((1 / 2 : ℝ) * (D a : ℝ) * ((n : ℝ) + 1 - (D a : ℝ))) =
              (2 * (D a : ℝ) * ((n : ℝ) + 1 - (D a : ℝ))) / (n : ℝ) by ring, le_div_iff₀ hn_pos]
            nlinarith [Nat.cast_nonneg (α := ℝ) (D a)]
          have hstep : w (.node L R) * ((eIdx a).2.val : ℝ) ≤ w (.node L R) * (D a : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hd_le_D) (hw _).le
          exact hstep.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmid (hw _).le)
      dsimp only [lam_def, lam_cas]; linarith
    have horth : ∀ (a₁ a₂ : Fin N) (k₁ : Fin (m a₁ + 1)) (k₂ : Fin (m a₂ + 1)),
        dotProduct ((chain a₁).vec k₁) ((chain a₂).vec k₂) =
          if (⟨a₁, k₁⟩ : Σ a, Fin (m a + 1)) = ⟨a₂, k₂⟩ then 1 else 0 := by
      intro a₁ a₂ k₁ k₂; by_cases ha : a₁ = a₂
      · subst ha; simpa [Sigma.mk.inj_iff] using (chain a₁).orth k₁ k₂
      · rw [ite_eq_right fun hs => ha (congr_arg Sigma.fst hs)]
        by_cases hp : (eIdx a₁).1 = (eIdx a₂).1
        · have hd_ne : (eIdx a₁).2.val ≠ (eIdx a₂).2.val := fun h => ha (eIdx.injective (Sigma.ext hp (by
            generalize h1 : eIdx a₁ = q₁ at hp h; generalize h2 : eIdx a₂ = q₂ at hp h
            cases q₁ with | mk p₁ d₁ =>
            cases q₂ with | mk p₂ d₂ =>
            dsimp only at hp h; subst hp; exact heq_of_eq (Fin.ext h))))
          have hD_ne : D a₁ ≠ D a₂ := by
            have h1 : DL (eIdx a₁).1.1 = DL (eIdx a₂).1.1 := congr_arg (fun p => DL p.1) hp
            have h2 : DR (eIdx a₁).1.2 = DR (eIdx a₂).1.2 := congr_arg (fun p => DR p.2) hp
            change DL (eIdx a₁).1.1 + DR (eIdx a₁).1.2 + (eIdx a₁).2.val ≠
              DL (eIdx a₂).1.1 + DR (eIdx a₂).1.2 + (eIdx a₂).2.val
            omega
          have hc1 := casimirB_on_spinChain (hDm a₁) (chain a₁) k₁
          have hc2 := casimirB_on_spinChain (hDm a₂) (chain a₂) k₂
          have hsym := casimirB_symm (L.leaves ∪ R.leaves) ((chain a₁).vec k₁) ((chain a₂).vec k₂)
          rw [hc1, hc2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hsym
          have heig_ne : (1 / 2 : ℝ) * (D a₁ : ℝ) * ((n : ℝ) + 1 - (D a₁ : ℝ)) ≠
              (1 / 2 : ℝ) * (D a₂ : ℝ) * ((n : ℝ) + 1 - (D a₂ : ℝ)) := by
            intro h
            have hfac : ((D a₁ : ℝ) - (D a₂ : ℝ)) * ((n : ℝ) + 1 - (D a₁ : ℝ) - (D a₂ : ℝ)) = 0 := by linarith
            have h21 : 2 * D a₁ ≤ n := by have := hDm a₁; omega
            have h22 : 2 * D a₂ ≤ n := by have := hDm a₂; omega
            have hpos : (0 : ℝ) < (n : ℝ) + 1 - (D a₁ : ℝ) - (D a₂ : ℝ) := by
              have : (D a₁ : ℝ) + (D a₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : D a₁ + D a₂ ≤ n)
              linarith
            rcases mul_eq_zero.mp hfac with h0 | h0
            · exact hD_ne (by exact_mod_cast sub_eq_zero.mp h0)
            · linarith
          have h0 : ((1 / 2 : ℝ) * (D a₁ : ℝ) * ((n : ℝ) + 1 - (D a₁ : ℝ)) -
              (1 / 2 : ℝ) * (D a₂ : ℝ) * ((n : ℝ) + 1 - (D a₂ : ℝ))) *
              dotProduct ((chain a₁).vec k₁) ((chain a₂).vec k₂) = 0 := by linarith
          exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr heig_ne)
        · have hspan1 := clebschGordanChain_mem_span hdisj (chainL (eIdx a₁).1.1) (chainR (eIdx a₁).1.2)
            (eIdx a₁).2.val (Nat.le_of_lt_succ (eIdx a₁).2.isLt) k₁
          have hspan2 := clebschGordanChain_mem_span hdisj (chainL (eIdx a₂).1.1) (chainR (eIdx a₂).1.2)
            (eIdx a₂).2.val (Nat.le_of_lt_succ (eIdx a₂).2.isLt) k₂
          refine Submodule.span_induction (p := fun u _ => dotProduct u ((chain a₂).vec k₂) = 0) ?_
            (by simp) (fun _ _ _ _ h1 h2 => by rw [add_dotProduct, h1, h2, add_zero])
            (fun r _ _ h => by rw [smul_dotProduct, h, smul_eq_mul, mul_zero]) hspan1
          rintro _ ⟨⟨jL1, jR1⟩, rfl⟩
          refine Submodule.span_induction (p := fun v _ =>
            dotProduct (tensVec ((chainL (eIdx a₁).1.1).vec jL1) ((chainR (eIdx a₁).1.2).vec jR1)) v = 0) ?_
            (by simp) (fun _ _ _ _ h1 h2 => by rw [dotProduct_add, h1, h2, add_zero])
            (fun r _ _ h => by rw [dotProduct_smul, h, smul_eq_mul, mul_zero]) hspan2
          rintro _ ⟨⟨jL2, jR2⟩, rfl⟩
          rw [dotProduct_tensVec hdisj, orthL, orthR]
          by_cases hL_eq : (eIdx a₁).1.1 = (eIdx a₂).1.1
          · have hR_ne : (eIdx a₁).1.2 ≠ (eIdx a₂).1.2 := fun hR_eq => hp (Prod.ext hL_eq hR_eq)
            have h2 : (⟨(eIdx a₁).1.2, jR1⟩ : Σ a, Fin (mR a + 1)) ≠ ⟨(eIdx a₂).1.2, jR2⟩ :=
              fun hs => hR_ne (congr_arg Sigma.fst hs)
            rw [ite_eq_right h2, mul_zero]
          · have h1 : (⟨(eIdx a₁).1.1, jL1⟩ : Σ a, Fin (mL a + 1)) ≠ ⟨(eIdx a₂).1.1, jL2⟩ :=
              fun hs => hL_eq (congr_arg Sigma.fst hs)
            rw [ite_eq_right h1, zero_mul]
    have hcard_eq : Fintype.card (Σ a : Fin N, Fin (m a + 1)) = Fintype.card ((L.leaves ∪ R.leaves : Finset α) → Bool) := by
      rw [Fintype.card_sigma]
      have hrew : ∑ a : Fin N, Fintype.card (Fin (m a + 1)) =
          ∑ a : Fin N, (mL (eIdx a).1.1 + mR (eIdx a).1.2 - 2 * (eIdx a).2.val + 1) :=
        Finset.sum_congr rfl fun _ _ => Fintype.card_fin _
      rw [hrew, Fintype.sum_equiv eIdx _ (fun q => mL q.1.1 + mR q.1.2 - 2 * q.2.val + 1) fun _ => rfl,
          Fintype.sum_sigma]
      have hcg_aux : ∀ (k a b : ℕ), min a b = k →
          ∑ d ∈ Finset.range (k + 1), (a + b - 2 * d + 1) = (a + 1) * (b + 1) := by
        intro k; induction k with
        | zero =>
          intro a b hm; simp only [zero_add, Finset.range_one, Finset.sum_singleton, mul_zero, Nat.sub_zero]
          rcases min_eq_iff.mp hm with ⟨ha, _⟩ | ⟨hb, _⟩ <;> subst_vars <;> ring
        | succ k ih =>
          intro a b hm
          have ha : 1 ≤ a := by omega
          have hb : 1 ≤ b := by omega
          rw [Finset.sum_range_succ']
          have hsub : ∑ d ∈ Finset.range (k + 1), (a + b - 2 * (d + 1) + 1) =
              ∑ d ∈ Finset.range (k + 1), ((a - 1) + (b - 1) - 2 * d + 1) :=
            Finset.sum_congr rfl fun d _ => by omega
          rw [hsub, ih (a - 1) (b - 1) (by omega), show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega]
          simp only [mul_zero, Nat.sub_zero]; nlinarith
      have hcg : ∀ p : Fin NL × Fin NR,
          ∑ d : Fin (min (mL p.1) (mR p.2) + 1), (mL p.1 + mR p.2 - 2 * d.val + 1) =
            (mL p.1 + 1) * (mR p.2 + 1) := fun p => by
        rw [Fin.sum_univ_eq_sum_range (fun d => mL p.1 + mR p.2 - 2 * d + 1)]
        exact hcg_aux _ _ _ rfl
      simp_rw [hcg, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      have h1 : ∑ aL : Fin NL, (mL aL + 1) = Fintype.card (L.leaves → Bool) := by
        rw [Fintype.card_sigma] at cardL; simpa [Fintype.card_fin] using cardL
      have h2 : ∑ aR : Fin NR, (mR aR + 1) = Fintype.card (R.leaves → Bool) := by
        rw [Fintype.card_sigma] at cardR; simpa [Fintype.card_fin] using cardR
      rw [h1, h2, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Finset.card_union_of_disjoint hdisj, pow_add]
    have hloc_eig : ∀ (a : Fin N) (k : Fin (m a + 1)),
        blkLocalH E_box (.node L R) (Finset.Subset.refl _) ((chain a).vec k) = lam_loc a • (chain a).vec k := by
      intro a k
      let lin : (((L.leaves ∪ R.leaves : Finset α) → Bool) → ℝ) →ₗ[ℝ] (((L.leaves ∪ R.leaves : Finset α) → Bool) → ℝ) :=
        { toFun := blkLocalH E_box (.node L R) (Finset.Subset.refl _)
          map_add' := blkLocalH_add E_box _ _
          map_smul' := blkLocalH_smul E_box _ _ }
      refine lin_on_cg hdisj (chainL (eIdx a).1.1) (chainR (eIdx a).1.2) (eIdx a).2.val
        (Nat.le_of_lt_succ (eIdx a).2.isLt) lin (lam_loc a) (fun jL jR => ?_) k
      dsimp only [lin, LinearMap.coe_mk, AddHom.coe_mk, lam_loc]
      change blkLocalH E_box L (Finset.subset_union_left.trans (Finset.Subset.refl _)) _ +
          blkLocalH E_box R (Finset.subset_union_right.trans (Finset.Subset.refl _)) _ = _
      rw [blkLocalH_tensVec_left E_box L hdisj (Finset.Subset.refl _),
          blkLocalH_tensVec_right E_box R hdisj (Finset.Subset.refl _), hlocL, hlocR]
      ext η; simp [tensVec, add_mul]; ring
    have hcas_eig : ∀ (a : Fin N) (k : Fin (m a + 1)),
        blkWeightedCasimir w (.node L R) (Finset.Subset.refl (L.leaves ∪ R.leaves)) ((chain a).vec k) = lam_cas a • (chain a).vec k := by
      intro a k
      have hc_top : casimirSub (Finset.Subset.refl (L.leaves ∪ R.leaves)) ((chain a).vec k) =
          ((1 / 2 : ℝ) * (D a : ℝ) * ((n : ℝ) + 1 - (D a : ℝ))) • (chain a).vec k :=
        casimirB_on_spinChain (hDm a) (chain a) k
      have hsub_eig : (blkWeightedCasimir w L Finset.subset_union_left ((chain a).vec k) +
          blkWeightedCasimir w R Finset.subset_union_right ((chain a).vec k)) =
          (casL (eIdx a).1.1 + casR (eIdx a).1.2) • (chain a).vec k := by
        let lin2 : (((L.leaves ∪ R.leaves : Finset α) → Bool) → ℝ) →ₗ[ℝ] (((L.leaves ∪ R.leaves : Finset α) → Bool) → ℝ) :=
          { toFun := fun f => blkWeightedCasimir w L Finset.subset_union_left f +
              blkWeightedCasimir w R Finset.subset_union_right f
            map_add' := fun f g => by simp only [blkWeightedCasimir_add]; abel
            map_smul' := fun r f => by simp only [blkWeightedCasimir_smul, smul_add, RingHom.id_apply] }
        refine lin_on_cg hdisj (chainL (eIdx a).1.1) (chainR (eIdx a).1.2) (eIdx a).2.val
          (Nat.le_of_lt_succ (eIdx a).2.isLt) lin2 (casL (eIdx a).1.1 + casR (eIdx a).1.2) (fun jL jR => ?_) k
        dsimp only [lin2, LinearMap.coe_mk, AddHom.coe_mk]
        rw [blkWeightedCasimir_tensVec_left w L hdisj (Finset.Subset.refl _),
            blkWeightedCasimir_tensVec_right w R hdisj (Finset.Subset.refl _), hcasL, hcasR]
        funext η; dsimp only [tensVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hnode := blkWeightedCasimir_node_eq w L R (B := L.leaves ∪ R.leaves) (Finset.Subset.refl _) ((chain a).vec k)
      refine hnode.trans ?_
      rw [hc_top, hsub_eig, smul_smul, ← add_smul]
      exact congrArg (· • (chain a).vec k) (by dsimp only [lam_cas, n]; ring)
    have hexp_le : ∀ s : ℝ, ∑ a : Fin N, Real.exp (-s * lam_loc a - lam_def a) ≤
        BoxTree.leafFProd E_box s (.node L R) * BoxTree.geomProd w (.node L R) := fun s => by
      let r : ℝ := Real.exp (-w (.node L R))
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hw (.node L R)))
      have hgeom : ∀ M : ℕ, ∑ d : Fin (M + 1), Real.exp (-(w (.node L R) * (d.val : ℝ))) ≤
          1 / (1 - r) := fun M => by
        rw [Fin.sum_univ_eq_sum_range (fun d => Real.exp (-(w (.node L R) * (d : ℝ))))]
        have hpow : ∑ d ∈ Finset.range (M + 1), Real.exp (-(w (.node L R) * (d : ℝ))) = ∑ d ∈ Finset.range (M + 1), r ^ d :=
          Finset.sum_congr rfl fun d _ => by dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hpow, geom_sum_eq hr1.ne, one_div, div_eq_mul_inv,
            show (r ^ (M + 1) - 1) * (r - 1)⁻¹ = (1 - r ^ (M + 1)) * (1 - r)⁻¹ by
              field_simp [sub_ne_zero.mpr hr1.ne, sub_ne_zero.mpr hr1.ne']; ring]
        nlinarith [pow_nonneg hr0 (M + 1), inv_nonneg.mpr (by linarith : 0 ≤ 1 - r)]
      calc ∑ a : Fin N, Real.exp (-s * lam_loc a - lam_def a)
          = ∑ q : idxType, Real.exp (-s * (locL q.1.1 + locR q.1.2) - (defL q.1.1 + defR q.1.2 + w (.node L R) * (q.2.val : ℝ))) :=
            Fintype.sum_equiv eIdx _ _ fun _ => rfl
        _ = ∑ p : Fin NL × Fin NR, ∑ d : Fin (min (mL p.1) (mR p.2) + 1),
              Real.exp (-s * (locL p.1 + locR p.2) - (defL p.1 + defR p.2 + w (.node L R) * (d.val : ℝ))) :=
            Fintype.sum_sigma _
        _ = ∑ p : Fin NL × Fin NR, (Real.exp (-s * locL p.1 - defL p.1) * Real.exp (-s * locR p.2 - defR p.2)) *
              ∑ d : Fin (min (mL p.1) (mR p.2) + 1), Real.exp (-(w (.node L R) * (d.val : ℝ))) :=
            Finset.sum_congr rfl fun p _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ ∑ p : Fin NL × Fin NR, (Real.exp (-s * locL p.1 - defL p.1) * Real.exp (-s * locR p.2 - defR p.2)) *
              (1 / (1 - r)) :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hgeom _) (by positivity)
        _ = (∑ aL : Fin NL, Real.exp (-s * locL aL - defL aL)) *
            (∑ aR : Fin NR, Real.exp (-s * locR aR - defR aR)) *
            (1 / (1 - r)) := by
            rw [← Finset.sum_mul, Fintype.sum_prod_type]
            congr 1
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun aL _ =>
              (Finset.mul_sum Finset.univ (fun aR : Fin NR => Real.exp (-s * locR aR - defR aR))
                (Real.exp (-s * locL aL - defL aL))).symm
        _ ≤ (BoxTree.leafFProd E_box s L * BoxTree.geomProd w L) *
            (BoxTree.leafFProd E_box s R * BoxTree.geomProd w R) *
            (1 / (1 - r)) := by
            have hLnn : 0 ≤ BoxTree.leafFProd E_box s L * BoxTree.geomProd w L :=
              (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hexpL s)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hexpL s) (hexpR s) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hLnn)
              (div_nonneg zero_le_one (by linarith))
        _ = BoxTree.leafFProd E_box s (.node L R) * BoxTree.geomProd w (.node L R) := by
            simp only [BoxTree.leafFProd, BoxTree.geomProd]; ring
    exact ⟨N, m, D, hDm, chain, lam_loc, lam_cas, lam_def, horth, hcard_eq, hle, hloc_eig, hcas_eig, hexp_le⟩

/-- Full recursive Clebsch-Gordan decomposition of a `BoxTree` over `E_box` (with `w = c`)! -/
theorem blk_tree_decomp {α : Type*} [DecidableEq α]
    (E_box : (B : Finset α) → Finset (B × B))
    (w : BoxTree α → ℝ) (hw : ∀ S, 0 < w S)
    (T : BoxTree α) (hT : T.Valid) :
    ∃ (N : ℕ) (m : Fin N → ℕ) (D : Fin N → ℕ) (_hDm : ∀ a, 2 * D a + m a = T.leaves.card)
      (chain : ∀ a : Fin N, SpinChain T.leaves (m a))
      (lam_loc lam_cas lam_def : Fin N → ℝ),
      (∀ (a₁ a₂ : Fin N) (k₁ : Fin (m a₁ + 1)) (k₂ : Fin (m a₂ + 1)),
        dotProduct ((chain a₁).vec k₁) ((chain a₂).vec k₂) =
          if (⟨a₁, k₁⟩ : Σ a, Fin (m a + 1)) = ⟨a₂, k₂⟩ then 1 else 0) ∧
      Fintype.card (Σ a : Fin N, Fin (m a + 1)) = Fintype.card (T.leaves → Bool) ∧
      (∀ a, lam_def a ≤ lam_cas a) ∧
      (∀ (a : Fin N) (k : Fin (m a + 1)),
        blkLocalH E_box T (Finset.Subset.refl _) ((chain a).vec k) = lam_loc a • (chain a).vec k) ∧
      (∀ (a : Fin N) (k : Fin (m a + 1)),
        blkWeightedCasimir w T (Finset.Subset.refl _) ((chain a).vec k) = lam_cas a • (chain a).vec k) ∧
      (∀ s : ℝ, ∑ a : Fin N, Real.exp (-s * lam_loc a - lam_def a) ≤
        BoxTree.leafFProd E_box s T * BoxTree.geomProd w T) := by
  induction T with
  | leaf B hB => exact blk_tree_leaf_step E_box w B hB
  | node L R ihL ihR =>
    rcases hT with ⟨hL, hR, hdisj⟩
    exact blk_tree_node_step E_box w hw L R hdisj (ihL hL) (ihR hR)

end Conjectures.EdgePublic.FerroThermalPressureLimits
